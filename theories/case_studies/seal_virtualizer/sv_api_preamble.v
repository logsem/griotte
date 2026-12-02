From iris.algebra Require Import frac.
From iris.proofmode Require Import proofmode.
From griotte Require Import logrel.
From griotte Require Import rules proofmode.
From griotte Require Import fetch assert switcher malloc.
From griotte Require Import sv sv_spec_fresh_key_local sv_spec_virtual_seal_local sv_spec_virtual_unseal_local.

Section SV_API_preamble.
  Context
    {Σ:gFunctors}
    {ceriseg:ceriseG Σ} {sealsg: sealStoreG Σ}
    {Cname : CmptNameG}
    {stsg : STSG Addr region_type OType Word Σ} {relg : relGS Σ}
    {cstackg : CSTACKG Σ}
    `{MP: MachineParameters}
    {swlayout : switcherLayout}  {svlayout : sealVirtualizerLayout}
  .
  Context
    {E : coPset}
    {sv_incl : ↑N_sv ⊆ E}
    {malloc_incl : ↑N_malloc ⊆ E ∖ ↑N_sv}
  .
 (*
   We descripe here specifications for the SV's function with respect to its layout and invariants.
   We do not yet provide end-to-end lemma for calls through the switcher.
  {sv_incl : ↑N_sv ⊆ E}
    {malloc_incl : ↑N_malloc ⊆ E ∖ ↑N_sv}
  
  *)

  Lemma fresh_key_precursor_spec ra φ :
    (  na_own cerise_nais E
     ∗ sv_inv
     ∗ sv_malloc_inv
     ∗ PC ↦ᵣ WCap RWX Global sv_pcc_b sv_pcc_e sv_pcc_b'
     ∗ ct0 ↦ᵣ -
     ∗ ct1 ↦ᵣ -
     ∗ ct2 ↦ᵣ -
     ∗ ct3 ↦ᵣ -
     ∗ ct4 ↦ᵣ -
     ∗ ca0 ↦ᵣ -
     ∗ cra ↦ᵣ ra
     ∗ cnull ↦ᵣ WInt 0
     ∗ ▷ (( na_own cerise_nais E
           ∗ sv_inv
           ∗ sv_malloc_inv
           ∗ PC ↦ᵣ updatePcPerm ra
           ∗ ct0 ↦ᵣ -
           ∗ ct1 ↦ᵣ -
           ∗ ct2 ↦ᵣ -
           ∗ ct3 ↦ᵣ -
           ∗ ct4 ↦ᵣ -
           ∗ cra ↦ᵣ ra
           ∗ cnull ↦ᵣ WInt 0
           ∗ (∃ oa oai, ⌜ (oa + 1)%ot = Some oai ⌝
           ∗ ca0 ↦ᵣ WSealRange (true, true) Global oa oai oa))
           -∗ WP Seq (Instr Executable) {{ φ }})
         ⊢ WP Seq (Instr Executable) {{ λ v, φ v ∨ ⌜v = FailedV⌝ }})%I.
  Proof.
    iIntros "(Hna & #Hinv & #Hmalloc_inv & HPC & [%w0 Hct0] & [%w1 Hct1] & [%w2 Hct2]
    & [%w3 Hct3] & [%w4 Hct4] & [%wca0 Hca0] & Hcra & Hcnull & Hφ)".

    (* opens invariant *)
    iMod (na_inv_acc with "Hinv Hna") as "(>Hsv & Hna & Hinv_close)"; auto.
    iDestruct "Hsv" as "(Hprog & (%sv_a_otype & %Hbounds & Himports & Hbank))".
    destruct Hbounds as [Hba_ot Hae_ot].

    (* extracts the function code *)
    rewrite /sv_main_code_partial.
    focus_block_0 "Hprog" as "Hprog" "Hcont".

    (* extracts the main seal from the Himports *)
    rewrite /sv_imports.
    iPoseProof (region_pointsto_cons with "Himports") as "(Hi1 & Himports)".
    { pose proof sv_eq0. transitivity (Some (sv_pcc_b ^+ 1)%a); solve_addr. }
    { pose proof sv_eq0. unfold sv_imports_length in *. solve_addr. }
    iPoseProof (region_pointsto_cons with "Himports") as "(Hi2 & Himports)".
    { pose proof sv_eq0. transitivity (Some (sv_pcc_b ^+ 2)%a); solve_addr. }
    { pose proof sv_eq0. unfold sv_imports_length in *. solve_addr. }
    iPoseProof (region_pointsto_cons with "Himports") as "(Hi3 & Himports)".
    { pose proof sv_eq0. transitivity (Some (sv_pcc_b ^+ 3)%a); solve_addr. }
    { pose proof sv_eq0. unfold sv_imports_length in *. solve_addr. }

    (* applies the local lemma *)
    iApply fresh_key_local_spec.
    6: iFrame.
    4-5: now auto.
    { pose proof sv_eq0. solve_addr. }
    { pose proof sv_eq1. pose proof sv_eq2.
      rewrite /fun_fresh_key_length. simpl in *. solve_addr. }
    { pose proof sv_eq0. solve_addr. }

    iModIntro.
    iIntros "(Hprog & ? & ? & ? & ? & ? & ? & ? & ? & (%oai & %Hoai & %Hoaie & ? & Hi3) )".

    (* closes the function code *)
    unfocus_block "Hprog" "Hcont" as "Hprog".

    (* closes invariant and the imports *)
    rewrite (finz_seq_between_cons).
    2: { solve_addr. }
    rewrite big_sepL_cons.
    iDestruct "Hbank" as "(Hseal_oa & Hbank)".
    
    iDestruct ("Hinv_close" with "[Hprog Himports Hi1 Hi2 Hi3 Hna Hbank]") as ">Hna".
    { iFrame. iModIntro.
      iSplitR.
      { iPureIntro. split; solve_addr. }
      pose proof sv_eq0 as ineqbb'. unfold sv_imports_length in ineqbb'.
      unfold region_pointsto.
      rewrite (finz_seq_between_cons sv_pcc_b); [| solve_addr].
      rewrite (finz_seq_between_cons (sv_pcc_b ^+ 1)%a); [| solve_addr].
      rewrite (finz_seq_between_cons ((sv_pcc_b ^+ 1) ^+ 1)%a); [| solve_addr].
      rewrite !big_sepL2_cons.
      rewrite incr_addr_opt_add_twice // (_: (1 + 1 = 2)%Z) //.
      rewrite /seal_virtualizer_virtual_seals_bank (_ : (sv_a_otype ^+ 1)%ot = oai).
      2: { solve_addr. }
      rewrite incr_addr_opt_add_twice // (_: (2 + 1 = 3)%Z) //.
      iFrame. }
    
    (* apply the continuation *)
    iApply "Hφ".
    iFrame.
    iFrame "#".
    by iPureIntro.
  Qed.

  
  Lemma virtual_seal_precursor_spec ob oe oa size ra φ :
    (  na_own cerise_nais E
     ∗ sv_inv
     ∗ sv_malloc_inv
     ∗ PC ↦ᵣ WCap RWX Global sv_pcc_b sv_pcc_e (sv_pcc_b' ^+ fun_fresh_key_length)%a
     ∗ cgp ↦ᵣ WCap RW Global sv_cgp_b sv_cgp_e sv_cgp_b
     ∗ ct0 ↦ᵣ -
     ∗ ct1 ↦ᵣ -
     ∗ ct2 ↦ᵣ -
     ∗ ct3 ↦ᵣ -
     ∗ ct4 ↦ᵣ -
     ∗ ct5 ↦ᵣ -
     ∗ ca0 ↦ᵣ WSealRange (true, true) Global ob oe oa
     ∗ ca1 ↦ᵣ WInt size
     ∗ cra ↦ᵣ ra
     ∗ cnull ↦ᵣ WInt 0
     ∗ ▷ ((  na_own cerise_nais E
           ∗ sv_inv
           ∗ sv_malloc_inv
           ∗ PC ↦ᵣ updatePcPerm ra
           ∗ cgp ↦ᵣ WCap RW Global sv_cgp_b sv_cgp_e sv_cgp_b
           ∗ ct0 ↦ᵣ -
           ∗ ct1 ↦ᵣ -
           ∗ ct2 ↦ᵣ -
           ∗ ct3 ↦ᵣ -
           ∗ ct4 ↦ᵣ -
           ∗ ct5 ↦ᵣ -
           ∗ cra ↦ᵣ ra
           ∗ cnull ↦ᵣ WInt 0
           ∗ (∃ (bp ep: Addr),
             ⌜(bp ^+ size + 1)%a = Some ep⌝
           ∗ bp ↦ₐ WInt ob
           ∗ [[(bp ^+ 1)%a, ep]] ↦ₐ [[region_addrs_zeroes (bp ^+ 1)%a ep]]
           ∗ ca0 ↦ᵣ WSealed sv_main_otype (SCap RW Global bp ep bp)
           ∗ ca1 ↦ᵣ WCap RW Global (bp ^+ 1)%a ep bp))
          -∗ WP Seq (Instr Executable) {{ φ }})
         ⊢ WP Seq (Instr Executable) {{ λ v, φ v ∨ ⌜v = FailedV⌝ }})%I.
  Proof.    
    iIntros "(Hna & #Hinv & #Hmalloc_inv & HPC & Hcgp & [%w0 Hct0] & [%w1 Hct1] & [%w2 Hct2]
    & [%w3 Hct3] & [%w4 Hct4] & [%wct5 Hct5] & Hca0 & Hca1 & Hcra & Hcnull & Hφ)".

    (* opens invariant *)
    iMod (na_inv_acc with "Hinv Hna") as "(>Hsv & Hna & Hinv_close)"; auto.
    iDestruct "Hsv" as "(Hprog & (%sv_a_otype & %Hbounds & Himports & Hbank))".
    destruct Hbounds as [Hba_ot Hae_ot].

    (* extracts the function code *)
    rewrite /sv_main_code_partial.
    pose proof sv_eq1.
    rewrite /fun_fresh_key_length.
    focus_block 1 "Hprog" as a_loc Ha_loc "Hprog" "Hcont".

    (* extracts the main seal from the Himports *)
    rewrite /sv_imports.
    iPoseProof (region_pointsto_cons with "Himports") as "(Hi1 & Himports)".
    { pose proof sv_eq0. transitivity (Some (sv_pcc_b ^+ 1)%a); solve_addr. }
    { pose proof sv_eq0. unfold sv_imports_length in *. solve_addr. }
    iPoseProof (region_pointsto_cons with "Himports") as "(Hi2 & Himports)".
    { pose proof sv_eq0. transitivity (Some (sv_pcc_b ^+ 2)%a); solve_addr. }
    { pose proof sv_eq0. unfold sv_imports_length in *. solve_addr. }
    iPoseProof (region_pointsto_cons with "Himports") as "(Hi3 & Himports)".
    { pose proof sv_eq0. transitivity (Some (sv_pcc_b ^+ 3)%a); solve_addr. }
    { pose proof sv_eq0. unfold sv_imports_length in *. solve_addr. }

    (* applies the local lemma *)
    iApply virtual_seal_local_spec.
    9: iFrame.
    { exact malloc_incl. }
    { pose proof sv_eq0. solve_addr. }
    { now cbv. }
    { pose proof sv_eq1. pose proof sv_eq2. unfold fun_virtual_seal_length in *.
      solve_addr. }
    { pose proof sv_eq1. pose proof sv_eq2.
      unfold fun_virtual_seal_length, fun_virtual_unseal_length, malloc_subroutine_instrs in *.
      solve_addr. }
    { pose proof sv_eq0. solve_addr. }
    { pose proof sv_eq1. pose proof sv_eq2.
      unfold fun_virtual_seal_length, fun_virtual_unseal_length, malloc_subroutine_instrs in *.
      simpl in *. transitivity (Some (a_loc ^+ (26%nat + 26%nat))%a); auto.
      solve_addr. }
    { exact sv_main_validity. }
    iSplitR.
    { unfold sv_malloc_inv.
      rewrite (_: (a_loc ^+ (26%nat + 26%nat))%a = sv_pcc_malloc) //.
      solve_addr. }
    
    iModIntro.
    iIntros "(Hna & Hprog & ? & ? & ? & ? & ? & ? & ? & ? & ? & Hi2 & ? & (%bp & %ep & %Hbpep & ? & ? & ? & ?) )".

    (* closes the function code *)
    unfocus_block "Hprog" "Hcont" as "Hprog".

    (* closes invariant and the imports *)
    
    iDestruct ("Hinv_close" with "[Hprog Himports Hi1 Hi2 Hi3 Hna Hbank]") as ">Hna".
    { iFrame. iModIntro.
      iSplitR.
      { iPureIntro. split; solve_addr. }
      pose proof sv_eq0 as ineqbb'. unfold sv_imports_length in ineqbb'.
      unfold region_pointsto.
      rewrite (finz_seq_between_cons sv_pcc_b); [| solve_addr].
      rewrite (finz_seq_between_cons (sv_pcc_b ^+ 1)%a); [| solve_addr].
      rewrite (finz_seq_between_cons ((sv_pcc_b ^+ 1) ^+ 1)%a); [| solve_addr].
      rewrite !big_sepL2_cons.
      rewrite incr_addr_opt_add_twice // (_: (1 + 1 = 2)%Z) //.
      rewrite incr_addr_opt_add_twice // (_: (2 + 1 = 3)%Z) //.
      iFrame. }
    
    (* apply the continuation *)
    iApply "Hφ".
    iFrame.
    iFrame "#".
    by iPureIntro.
  Qed.
  

  Lemma virtual_unseal_precursor_spec bp ep oa ob oe ra φ :
    withinBounds bp ep bp ->
    (  na_own cerise_nais E
     ∗ sv_inv
     ∗ PC ↦ᵣ WCap RWX Global sv_pcc_b sv_pcc_e (sv_pcc_b' ^+ fun_fresh_key_length ^+ fun_virtual_unseal_length)%a
     ∗ cgp ↦ᵣ WCap RW Global sv_cgp_b sv_cgp_e sv_cgp_b
     ∗ ct1 ↦ᵣ -
     ∗ ct2 ↦ᵣ -
     ∗ ct3 ↦ᵣ -
     ∗ ct4 ↦ᵣ -
     ∗ ct5 ↦ᵣ -
     ∗ ca0 ↦ᵣ WSealRange (true, true) Global ob oe oa
     ∗ ca1 ↦ᵣ WSealed sv_main_otype (SCap RW Global bp ep bp) 
     ∗ cra ↦ᵣ ra
     ∗ cnull ↦ᵣ WInt 0
     ∗ bp ↦ₐ WInt ob
     ∗ ▷ ((  na_own cerise_nais E
           ∗ sv_inv
           ∗ PC ↦ᵣ updatePcPerm ra
           ∗ cgp ↦ᵣ WCap RW Global sv_cgp_b sv_cgp_e sv_cgp_b
           ∗ ct1 ↦ᵣ -
           ∗ ct2 ↦ᵣ -
           ∗ ct3 ↦ᵣ -
           ∗ ct4 ↦ᵣ -
           ∗ ct5 ↦ᵣ -
           ∗ cra ↦ᵣ ra
           ∗ cnull ↦ᵣ WInt 0
           ∗ bp ↦ₐ WInt ob
           ∗ ca0 ↦ᵣ WCap RW Global (bp ^+ 1)%a ep bp
           ∗ ca1 ↦ᵣ WInt 0)
           -∗ WP Seq (Instr Executable) {{ φ }})
     ⊢ WP Seq (Instr Executable) {{ λ v, φ v ∨ ⌜v = FailedV⌝ }})%I.
  Proof.
    intros Hbp. iIntros "(Hna & #Hinv & HPC & Hcgp & [%w1 Hct1] & [%w2 Hct2]
    & [%w3 Hct3] & [%w4 Hct4] & [%wct5 Hct5] & Hca0 & Hca1 & Hcra & Hcnull & Hbp & Hφ)".

    (* opens invariant *)
    iMod (na_inv_acc with "Hinv Hna") as "(>Hsv & Hna & Hinv_close)"; auto.
    iDestruct "Hsv" as "(Hprog & (%sv_a_otype & %Hbounds & Himports & Hbank))".
    destruct Hbounds as [Hba_ot Hae_ot].

    (* extracts the function code *)
    rewrite /sv_main_code_partial.
    pose proof sv_eq1.
    rewrite /fun_fresh_key_length /fun_virtual_unseal_length.
    
    rewrite incr_addr_opt_add_twice // (_ : (14%nat + 26%nat)%Z = 40) //.
    focus_block 2 "Hprog" as a_loc Ha_loc "Hprog" "Hcont".

    (* extracts the main seal from the Himports *)
    rewrite /sv_imports.
    iPoseProof (region_pointsto_cons with "Himports") as "(Hi1 & Himports)".
    { pose proof sv_eq0. transitivity (Some (sv_pcc_b ^+ 1)%a); solve_addr. }
    { pose proof sv_eq0. unfold sv_imports_length in *. solve_addr. }
    iPoseProof (region_pointsto_cons with "Himports") as "(Hi2 & Himports)".
    { pose proof sv_eq0. transitivity (Some (sv_pcc_b ^+ 2)%a); solve_addr. }
    { pose proof sv_eq0. unfold sv_imports_length in *. solve_addr. }
    iPoseProof (region_pointsto_cons with "Himports") as "(Hi3 & Himports)".
    { pose proof sv_eq0. transitivity (Some (sv_pcc_b ^+ 3)%a); solve_addr. }
    { pose proof sv_eq0. unfold sv_imports_length in *. solve_addr. }

    (* applies the local lemma *)
    iApply virtual_unseal_local_spec.
    6: iFrame.
    { pose proof sv_eq0. solve_addr. }
    { pose proof sv_eq2. unfold fun_virtual_unseal_length in *.
      solve_addr. }
    { pose proof sv_eq0. solve_addr. }
    { exact sv_main_validity. }
    { assumption. }
    
    iModIntro.
    iIntros "(Hprog & ? & ? & ? & ? & ? & ? & ? & ? & Hi2 & ? & ? & ? & ? & ?)".

    (* closes the function code *)
    unfocus_block "Hprog" "Hcont" as "Hprog".

    (* closes invariant and the imports *)
    
    iDestruct ("Hinv_close" with "[Hprog Himports Hi1 Hi2 Hi3 Hna Hbank]") as ">Hna".
    { iFrame. iModIntro.
      iSplitR.
      { iPureIntro. split; solve_addr. }
      pose proof sv_eq0 as ineqbb'. unfold sv_imports_length in ineqbb'.
      unfold region_pointsto.
      rewrite (finz_seq_between_cons sv_pcc_b); [| solve_addr].
      rewrite (finz_seq_between_cons (sv_pcc_b ^+ 1)%a); [| solve_addr].
      rewrite (finz_seq_between_cons ((sv_pcc_b ^+ 1) ^+ 1)%a); [| solve_addr].
      rewrite !big_sepL2_cons.
      rewrite incr_addr_opt_add_twice // (_: (1 + 1 = 2)%Z) //.
      rewrite incr_addr_opt_add_twice // (_: (2 + 1 = 3)%Z) //.
      iFrame. }
    
    (* apply the continuation *)
    iApply "Hφ".
    iFrame.
    iFrame "#".
  Qed.

  
End SV_API_preamble.
