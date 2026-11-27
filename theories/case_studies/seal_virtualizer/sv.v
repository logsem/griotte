From iris.algebra Require Import frac.
From iris.proofmode Require Import proofmode.
From griotte Require Import rules proofmode.
From griotte Require Import fetch assert switcher malloc.

Section SV_Main.
  Context `{MP: MachineParameters}.

  (* Inlined macro to allocate memory;
     ct1 must contain the size to allocate;
     modifies ct0-ct4, and puts the resulting capability in ct1.

     The offset indicate the distance between the start
     of a code block, and the malloc routine. 
   *)
  Definition malloc (offset : Z): list Word :=
    encodeInstrsW [
        Mov ct0 PC;
        Lea ct0 offset; (* sets ct0 to point toward malloc *)
        Jalr ct0 ct0; (* calls the malloc subroutine *)
        Mov ct0 0%Z (* cleanup *)
      ].
  
  Definition malloc_length :=
    Eval cbv in (length (malloc 0)).
  
  (* Inlined macro to get (in r) a capability pointing to the import with offset Z
     offset = 1 -> main seal
     offset = 2 -> virtual seals bank
   *)
  Definition load_import (offset: Z) (r: RegName): list Word :=
    encodeInstrsW [
        Mov r PC;
        GetA ct3 r;
        GetB ct4 r;
        Sub ct3 ct4 ct3; (* get r.b - r.a *)
        Lea r ct3; (* points at the import table *)
        Lea r offset (* point at the import of interest *)
      ].
  
  Definition load_import_length :=
    Eval cbv in (length (load_import 0 ct1)).

  (* returns in ca0 a fresh virtual (un)sealing capability. *)
  Definition fun_fresh_key : list Word :=
    (load_import 2%Z ct1) (* gets the virtual seal bank *)
    ++ encodeInstrsW [
      Load ct0 ct1; (* ct0 <- current state of the bank *)
      Mov ca0 ct0;
      GetA ct2 ca0; (* ct2 <- bank.a *)
      Add ct3 ct2 1%Z; (* ct3 <- bank.a +1 *)
      Subseg ca0 ct2 ct3; (* restricts the virtual seal *)
      Lea ct0 1%Z; (* increments bank.a *)
      Store ct1 ct0; (* update the bank *)
      Jalr cnull cra (* returns *)
    ].

  Definition fun_fresh_key_length :=
    Eval cbv in (length fun_fresh_key).
 
  (* on input (k, size):
     returns in ca0 a sealed capability pointing to a structure with:
     - an header containing the otype of k,
     - a number of addresses, indicated by 'size',
     and in ca1, a capability toward the structure without the header. *)  
  Definition fun_virtual_seal (offset : Z) : list Word :=
    encodeInstrsW [Add ct1 ca1 1%Z] (* adds one to the space to allocate to insert the header *)
    ++ (malloc (offset - 1)%Z) (* allocates space for the seal in ct1 *)
    ++ (load_import 1%Z ct5 ++ encodeInstrsW [Load ct5 ct5]) (* gets the main seal *)
    ++ encodeInstrsW [
      GetP ct2 ca0;
      Sub ct2 ct2 (encodeSealPerms (true, true)); (* TODO: account for seal-only later *)
      Jnz 2 ct2; (* tests for the key's permission *)
      Jmp 2; (* success*)
      Fail; (* failure -> wrong permissions *)
      
      GetB ca0 ca0; (* gets the key's otype *)
      Store ct1 ca0; (* inserts the otype as the header *)
      
      (* Prepare the return value for ca1 *)
      GetA ct2 ct1;
      Add ct2 ct2 1%Z; (* future ca1.b *)
      GetE ct3 ct1;
      Mov ca1 ct1;
      Subseg ca1 ct2 ct3; (* restricts ca1 to remove the header *)
      
      (* Prepare the return value for ca0 *)
      Seal ca0 ct5 ct1; (* seals the capability *)
      Jalr cnull cra (* returns *)
    ].

  Definition fun_virtual_seal_length :=
    Eval cbv in (length (fun_virtual_seal 0)).

  (* on input (k, c):
     returns :
     - in ca0, the content of the virtual seal c, if its id is the same as k
   *)  
  Definition fun_virtual_unseal : list Word :=
    (load_import 1%Z ct5 ++ encodeInstrsW [Load ct5 ct5]) (* gets the main seal *)
    ++ encodeInstrsW [
        GetP ct2 ca0;
        Sub ct2 ct2 (encodeSealPerms (true, true)); (* TODO: account for unseal-only later *)
        Jnz 2 ct2; (* tests for the key's permission *)
        Jmp 2; (* success*)
        Fail; (* fails if they're wrong *)
        
        UnSeal ca1 ct5 ca1; (* gets the sealed structure *)
        Load ct1 ca1; (* fetches its otype in its header *)
        GetB ct2 ca0; (* fetches the key's virtual otype *)
        Sub ct1 ct1 ct2;
        
        Jnz 2 ct1; (* tests for otype equality *)
        Jmp 2; (* success*)
        Fail; (* failure -> they're different *)
        
        (* Prepare the return value for ca0 *)
        GetA ct1 ca1;
        Add ct1 ct1 1%Z; (* future ca0.b *)
        GetE ct2 ca1;
        Mov ca0 ca1;
        Subseg ca0 ct1 ct2; (* restricts ca0 to remove the header *)
        Mov ca1 0%Z; (* cleanup *)
        Jalr cnull cra (* returns *)
      ].
  
  Definition fun_virtual_unseal_length :=
    Eval cbv in (length fun_virtual_unseal).

  
  (* Expect:
     pc := (RX, Global, b_main, e_main, b_main_code )

     b_main + 0 : WSentry XSRW_ b_switcher e_switcher a_cc_switcher
     b_main + 1 : seal_virtualizer_unsealing_key SV_MAIN_OTYPE
     b_main + 2 : seal_virtualizer_virtual_seals_bank SV_B_OTYPE SV_E_OTYPE
   *)

  Definition sv_main_code : list Word :=
    (fun_fresh_key) ++
      (fun_virtual_seal (fun_virtual_seal_length + fun_virtual_unseal_length)) ++
      (fun_virtual_unseal) ++
      malloc_subroutine_instrs
  .

  Definition seal_virtualizer_unsealing_key (SV_MAIN_OTYPE : OType) :=
    WSealRange (true, true) Global SV_MAIN_OTYPE (SV_MAIN_OTYPE^+1)%ot SV_MAIN_OTYPE.

  Definition seal_virtualizer_virtual_seals_bank (SV_B_OTYPE SV_E_OTYPE : OType) :=
    WSealRange (true, true) Global SV_B_OTYPE SV_E_OTYPE SV_B_OTYPE.

  Definition sv_imports (b_switcher e_switcher a_cc_switcher : Addr)
    (ot_switcher : OType) (SV_MAIN_OTYPE : OType) (SV_B_OTYPE SV_E_OTYPE : OType)
    : list Word :=
    [
      WSentry XSRW_ Local b_switcher e_switcher a_cc_switcher;
      (seal_virtualizer_unsealing_key SV_MAIN_OTYPE);
      seal_virtualizer_virtual_seals_bank SV_B_OTYPE SV_E_OTYPE
    ].

  Definition sv_imports_length := length (sv_imports za za za za_ot za_ot za_ot za_ot).

  (* We assume some initialization loaded allocation capability and the virtual seal bank in memory *)
  Definition SIZE_MAP := 16.
  Definition sv_data_length := Eval cbv in (SIZE_MAP + 1).
  Definition sv_data (b_m: Addr) :=
    (WCap RW Global b_m (b_m ^+ sv_data_length ^+ 1)%a (b_m ^+ 2)%a) :: (* Pointing at empty space for allocation *)
      replicate SIZE_MAP (WInt 0).

  (* Meta information about fresh_key entry point *)
  Definition sv_fresh_key_nargs : nat := 0.
  Definition sv_fresh_key_pcc_off := (sv_imports_length).
  Definition sv_exp_tbl_entry_fresh_key := WInt (encode_entry_point sv_fresh_key_nargs sv_fresh_key_pcc_off).

  (* Meta information about virtual_seal entry point *)
  Definition sv_virtual_seal_nargs : nat := 2.
  Definition sv_virtual_seal_pcc_off := sv_fresh_key_pcc_off + fun_fresh_key_length.
  Definition sv_exp_tbl_entry_virtual_seal := WInt (encode_entry_point sv_virtual_seal_nargs sv_virtual_seal_pcc_off).
  
  (* Meta information about virtual_unseal entry point *)
  Definition sv_virtual_unseal_nargs : nat := 2.
  Definition sv_virtual_unseal_pcc_off := sv_virtual_seal_pcc_off + fun_virtual_seal_length.
  Definition sv_exp_tbl_entry_virtual_unseal := WInt (encode_entry_point sv_virtual_unseal_nargs sv_virtual_unseal_pcc_off).
         
  Definition sv_export_table_entries : list Word :=
    [
      sv_exp_tbl_entry_fresh_key;
      sv_exp_tbl_entry_virtual_seal;
      sv_exp_tbl_entry_virtual_unseal
    ].

End SV_Main.
