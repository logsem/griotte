From iris.proofmode Require Import proofmode.
From griotte Require Import logrel rules monotone interp_weakening.
From griotte Require Import fetch_spec assert_spec switcher_spec_call cmdc.
From griotte Require Import world_ghost_theory world_interp_stack.
From griotte Require Import proofmode register_tactics.

From iris.algebra Require Import frac.

(* A very simple bump malloc implementation *)
(* Largely identical to the one in cerise, with some changes for the griotte setting. *)

(* The routine is initially provided a capability to a contiguous range of
   memory. It implements a bump-pointer allocator, where all memory before the
   pointer of the capability has been allocated, and all memory after is free.
   Allocating corresponds to increasing the pointer and returning the
   corresponding sub-slice.

   There is no free: when all the available memory has been allocated, the
   routine cannot allocate new memory and will fail instead.

   This is obviously not very realistic, but is good enough for our simple case
   studies. *)

Section SimpleMalloc.
  Context  
    {Σ:gFunctors}
    {ceriseg:ceriseG Σ} {sealsg: sealStoreG Σ}
    {Cname : CmptNameG}
    {stsg : STSG Addr region_type OType Word Σ} {relg : relGS Σ}
    {cstackg : CSTACKG Σ}
    `{MP: MachineParameters}
  .

  (* Assumes
     - ct1 contains the number of words to allocate
     - cgp points to the capability pointing to memory
     - ct0 is the return capability *)
  Definition malloc_subroutine_instrs :=
    encodeInstrsW [
     (* checks that size > 0 *)
     Lt ct3 0 ct1;
     Jnz 2 ct3;
     Fail;
     (* change compared to cerise - ct2 |-> (RW, b_m, e_m, a_m) obtained through cgp and not PC *)
     Load ct2 cgp;
     (* rest of the program *)
     GetA ct3 ct2;
     Lea ct2 ct1;
     GetA ct1 ct2;
     Mov ct4 ct2;
     Subseg ct4 ct3 ct1;
     Sub ct3 ct3 ct1;
     Lea ct4 ct3;
     Mov ct3 ct2;
     Sub ct1 0%Z ct1;
     Lea ct3 ct1;
     GetB ct1 ct3;
     Lea ct3 ct1;
     Store ct3 ct2;
     Mov ct1 ct4;
     Mov ct2 0%Z;
     Mov ct3 0%Z;
     Mov ct4 0%Z;
     Jalr cnull ct0].

  Definition malloc_subroutine_instrs_length : Z :=
    Eval cbv in (length malloc_subroutine_instrs).
  
  Definition malloc_inv (b b_m e_m: Addr) : iProp Σ :=
    (∃ a_m,
       codefrag b malloc_subroutine_instrs
     ∗ b_m ↦ₐ (WCap RW Global b_m e_m a_m)
     ∗ [[a_m, e_m]] ↦ₐ [[ region_addrs_zeroes a_m e_m ]]
     ∗ ⌜(b_m < a_m)%a ∧ (a_m <= e_m)%a⌝)%I.


  (* We assume the allocator starts with the entire data section, but a starting offset could easily be added. *)
  Lemma simple_malloc_subroutine_spec (wsize: Word) (cont: Word) N b a e b_m e_m rmap φ :
    dom rmap = all_registers_s ∖ {[ PC; ct0; ct1; cgp]} →
    (b <= a)%a →
    (a ^+ length malloc_subroutine_instrs <= e)%a →
    (  na_inv cerise_nais N (malloc_inv a b_m e_m)
     ∗ na_own cerise_nais ⊤
     ∗ ([∗ map] r↦w ∈ rmap, r ↦ᵣ w)
     ∗ ct0 ↦ᵣ cont
     ∗ PC ↦ᵣ WCap RX Global b e a
     ∗ ct1 ↦ᵣ wsize
     ∗ cgp ↦ᵣ WCap RW Global b_m e_m b_m
     ∗ ▷ ((na_own cerise_nais ⊤
          ∗ [∗ map] r↦w ∈ <[cnull := WInt 0%Z]>
                         (<[ct2 := WInt 0%Z]>
                         (<[ct3 := WInt 0%Z]>
                         (<[ct4 := WInt 0%Z]>
                          rmap))), r ↦ᵣ w)
          ∗ ct0 ↦ᵣ cont
          ∗ PC ↦ᵣ updatePcPerm cont
          ∗ (∃ (ba ea : Addr) size,
            ⌜wsize = WInt size⌝
            ∗ ⌜(ba + size)%a = Some ea⌝
            ∗ ct1 ↦ᵣ WCap RW Global ba ea ba
            ∗ cgp ↦ᵣ WCap RW Global b_m e_m b_m
            ∗ [[ba, ea]] ↦ₐ [[region_addrs_zeroes ba ea]])
          -∗ WP Seq (Instr Executable) {{ φ }}))
    ⊢ WP Seq (Instr Executable) {{ λ v, φ v ∨ ⌜v = FailedV⌝ }}%I.
  Proof.
    iIntros (Hrmap_dom Hba Hae) "(#Hinv & Hna & Hrmap & Hr0 & HPC & Hr1 & Hcgp & Hφ)".
    iMod (na_inv_acc with "Hinv Hna") as "(>Hmalloc & Hna & Hinv_close)"; auto.
    rewrite /malloc_inv.
    iDestruct "Hmalloc" as (a_m) "(Hprog & Hmemptr & Hmem & %Hbounds)".
    destruct Hbounds as [Hbm_am Ham_e].
    (* Get some registers *)
    assert (is_Some (rmap !! ct2)) as [r2w Hr2w].
    { rewrite -elem_of_dom Hrmap_dom. set_solver. }
    assert (is_Some (rmap !! ct3)) as [r3w Hr3w].
    { rewrite -elem_of_dom Hrmap_dom. set_solver. }
    assert (is_Some (rmap !! ct4)) as [r4w Hr4w].
    { rewrite -elem_of_dom Hrmap_dom. set_solver. }
    assert (is_Some (rmap !! cnull)) as [r0w Hr0w].
    { rewrite -elem_of_dom Hrmap_dom. set_solver. }
    iDestruct (big_sepM_delete _ _ ct2 with "Hrmap") as "[Hr2 Hrmap]".
    1: eassumption.
    iDestruct (big_sepM_delete _ _ ct3 with "Hrmap") as "[Hr3 Hrmap]".
    1: by rewrite lookup_delete_ne //.
    iDestruct (big_sepM_delete _ _ ct4 with "Hrmap") as "[Hr4 Hrmap]".
    1: by rewrite !lookup_delete_ne //.
    iDestruct (big_sepM_delete _ _ cnull with "Hrmap") as "[Hcnull Hrmap]".
    1: by rewrite !lookup_delete_ne //.

    codefrag_facts "Hprog".
    rewrite {2}/malloc_subroutine_instrs.
    assert (SubBounds b e a (a ^+ length malloc_subroutine_instrs)%a) by solve_addr.
    destruct wsize as [size | [ | ] | |].
    2,3,4,5: iInstr "Hprog"; wp_end; eauto.
    do 1 iInstr "Hprog".

    (* we need to destruct on the cases for the size *)
    destruct (decide (0 < size)%Z) as [Hsize | Hsize].
    2: { (* the program will not jump, and go to the fail instruction *)
      rewrite (_: Z.b2z (0%nat <? size)%Z = 0); cycle 1.
      { apply Z.ltb_nlt in Hsize. rewrite Hsize //. }
      iInstr "Hprog". iInstr "Hprog". wp_end. eauto. }

    (* otherwise we continue malloc *)
    iInstr "Hprog". { apply Z.ltb_lt in Hsize. rewrite Hsize. auto. }
    iInstr "Hprog". 1:split; auto; solve_pure_addr.
    iInstr "Hprog".
    (* Lea ct1 ct2 might fail. *)
    destruct (a_m + size)%a as [a_m'|] eqn:Ha_m'; cycle 1.
    { (* Failure case: no registered rule for that yet; do it the manual way *)
      iInstr_lookup "Hprog" as "Hi" "Hcont".
      iAssert ([∗ map] k↦x ∈ (∅:gmap RegName Word), k ↦ᵣ x)%I as "-#Hregs".
      1: by rewrite big_sepM_empty.
      iDestruct (big_sepM_insert with "[$Hregs $HPC]") as "-#Hregs".
      1: by apply lookup_empty.
      iDestruct (big_sepM_insert with "[$Hregs $Hr1]") as "-#Hregs".
      1: by rewrite lookup_insert_ne // lookup_empty.
      iDestruct (big_sepM_insert with "[$Hregs $Hr2]") as "-#Hregs".
      1: by rewrite !lookup_insert_ne // lookup_empty.
      wp_instr.
      iApply (wp_lea with "[$Hregs $Hi]"); [ | |done|..]; try solve_pure.
      { rewrite /regs_of /regs_of_argument !dom_insert_L dom_empty_L. set_solver-. }
      iNext. iIntros (regs' retv) "(Hspec & ? & ?)". iDestruct "Hspec" as %Hspec.
      destruct Hspec as [| | Hfail].
      { exfalso. simplify_map_eq. unfold load_word in H1. inversion H1. subst. congruence. }
      { exfalso. simplify_map_eq. }
      { cbn. iApply wp_pure_step_later; auto.
        iNext;iIntros "_".
        iApply wp_value. auto. } }

    do 3 iInstr "Hprog".
    (* Subseg ct4 ct3 ct1 might fail. *)
    destruct (isWithin a_m a_m' b_m e_m) eqn:Ha_m'_within; cycle 1.
    { (* Failure case: manual mode. *)
      iInstr_lookup "Hprog" as "Hi" "Hcont".
      iAssert ([∗ map] k↦x ∈ (∅:gmap RegName Word), k ↦ᵣ x)%I as "-#Hregs".
      1: by rewrite big_sepM_empty.
      iDestruct (big_sepM_insert with "[$Hregs $HPC]") as "-#Hregs".
      1: by apply lookup_empty.
      iDestruct (big_sepM_insert with "[$Hregs $Hr1]") as "-#Hregs".
      1: by rewrite lookup_insert_ne // lookup_empty.
      iDestruct (big_sepM_insert with "[$Hregs $Hr3]") as "-#Hregs".
      1: by rewrite !lookup_insert_ne // lookup_empty.
      iDestruct (big_sepM_insert with "[$Hregs $Hr4]") as "-#Hregs".
      1: by rewrite !lookup_insert_ne // lookup_empty.
      wp_instr.
      iApply (wp_Subseg with "[$Hregs $Hi]"); [ | |done|..]; try solve_pure.
      { rewrite /regs_of /regs_of_argument !dom_insert_L dom_empty_L. set_solver-. }
      iNext. iIntros (regs' retv) "(Hspec & ? & ?)". iDestruct "Hspec" as %Hspec.
      destruct Hspec as [ | | Hfail].
      { exfalso. unfold addr_of_argument in *. simplify_map_eq. *
        repeat match goal with H:_ |- _ => apply finz_of_z_eq_inv in H end; subst.
        congruence. }
      { exfalso. simplify_map_eq. }
      { cbn. wp_pure. wp_end. auto. } }
    do 3 iInstr "Hprog". { transitivity (Some a_m); eauto. solve_addr. }
    do 3 iInstr "Hprog". { transitivity (Some 0%a); eauto. solve_addr. }
    do 2 iInstr "Hprog". { transitivity (Some b_m); eauto. solve_addr. }
    
    (* Manual STORE rule application *)
    iInstr_lookup "Hprog" as "Hi" "Hcont". wp_instr.
    iApply (wp_store_success_reg with "[$HPC $Hi $Hr2 $Hr3 $Hmemptr]"); try solve_pure.
    { solve_addr. }
    iModIntro. iIntros "(HPC & Hi & Hr2 & Hr3 & Hmemptr)".
    iInstr_close "Hprog". wp_pure. (* todo : ask what this does. *)

    iGo "Hprog".
    (* continuation *)
    rewrite (region_addrs_zeroes_split _ a_m') //; [| solve_addr].
    iDestruct (region_pointsto_split _ _ a_m' with "Hmem") as "[Hmem_fresh Hmem]".
    { solve_addr. }
    { by rewrite length_replicate //. }
    iDestruct ("Hinv_close" with "[Hprog Hmemptr Hmem $Hna]") as ">Hna".
    { iNext. iExists a_m'. iFrame. iSplitR; iPureIntro; solve_addr. }
    iApply (wp_wand with "[-]").
    { iApply "Hφ". iFrame.
      iDestruct (big_sepM_insert with "[$Hrmap $Hcnull]") as "Hrmap".
      1: by rewrite lookup_delete_eq. rewrite insert_delete_eq.
      iDestruct (big_sepM_insert with "[$Hrmap $Hr4]") as "Hrmap".
      1: by rewrite lookup_insert_ne // lookup_delete_eq //.
      iDestruct (big_sepM_insert with "[$Hrmap $Hr3]") as "Hrmap".
      1: rewrite !lookup_insert_ne // delete_delete // lookup_delete_eq //.
      iDestruct (big_sepM_insert with "[$Hrmap $Hr2]") as "Hrmap".
      1: rewrite !lookup_insert_ne //; do 2 rewrite lookup_delete_ne //; rewrite lookup_delete_eq //.
      rewrite !(insert_insert_ne _ ct4 _) // insert_delete_eq.
      rewrite !(insert_insert_ne _ ct3 _) // insert_delete_eq.
      rewrite !(insert_insert_ne _ ct2 _) // insert_delete_eq.
      iFrame.
      iExists size. auto. }
    { auto. }
  Qed.

(*
  Todo: adapt this cerise lemma.
 *)
(*
  Lemma simple_malloc_subroutine_valid N b b_m e_m :
    na_inv cerise_nais N (malloc_inv b b_m e_m) -∗
    interp (WSentry _ Global b (b ^+ malloc_subroutine_instrs_length)%a b).
  Proof.
*)

End SimpleMalloc.
