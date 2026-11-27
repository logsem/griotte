From iris.algebra Require Import frac.
From iris.proofmode Require Import proofmode.
From griotte Require Import rules proofmode.
From griotte Require Import switcher malloc sv sv_spec_load_import_block sv_spec_malloc_block.

From griotte Require Import switcher_spec_call.

Section SV_Virtual_Unseal_Local_Block.
  Context
    {Σ:gFunctors}
    {ceriseg:ceriseG Σ} {sealsg: sealStoreG Σ}
    {Cname : CmptNameG}
    {stsg : STSG Addr region_type OType Word Σ} {relg : relGS Σ}
    {cstackg : CSTACKG Σ}
    `{MP: MachineParameters}
  .
  
  
  Lemma virtual_unseal_local_spec b a e addr_seal b_m e_m bp ep oa ob oe ra om φ :
    (b <= a)%a →
    (a ^+ fun_virtual_unseal_length <= e)%a →
    (b + 1%nat)%a = Some addr_seal →
    withinBounds 0%ot hardwareOTypeThreshold om →
    withinBounds bp ep bp →
    (  na_own cerise_nais ⊤
     ∗ codefrag a (fun_virtual_unseal)
     ∗ PC ↦ᵣ WCap RWX Global b e a
     ∗ cgp ↦ᵣ WCap RW Global b_m e_m b_m
     ∗ ct1 ↦ᵣ -
     ∗ ct2 ↦ᵣ -
     ∗ ct3 ↦ᵣ -
     ∗ ct4 ↦ᵣ -
     ∗ ct5 ↦ᵣ -
     ∗ ca0 ↦ᵣ WSealRange (true, true) Global ob oe oa
     ∗ ca1 ↦ᵣ WSealed om (SCap RW Global bp ep bp) 
     ∗ cra ↦ᵣ ra
     ∗ cnull ↦ᵣ WInt 0
     ∗ addr_seal ↦ₐ seal_virtualizer_unsealing_key om
     ∗ bp ↦ₐ WInt ob 
     ∗ ▷ ((
           na_own cerise_nais ⊤
          ∗ codefrag a (fun_virtual_unseal)
          ∗ PC ↦ᵣ updatePcPerm ra
          ∗ cgp ↦ᵣ WCap RW Global b_m e_m b_m
          ∗ ct1 ↦ᵣ -
          ∗ ct2 ↦ᵣ -
          ∗ ct3 ↦ᵣ -
          ∗ ct4 ↦ᵣ -
          ∗ ct5 ↦ᵣ -
          ∗ cra ↦ᵣ ra
          ∗ addr_seal ↦ₐ seal_virtualizer_unsealing_key om
          ∗ cnull ↦ᵣ WInt 0
          ∗ bp ↦ₐ WInt ob
          ∗ ca0 ↦ᵣ WCap RW Global (bp ^+ 1)%a ep bp
          ∗ ca1 ↦ᵣ WInt 0
          -∗ WP Seq (Instr Executable) {{ φ }}))
    ⊢ WP Seq (Instr Executable) {{ λ v, φ v ∨ ⌜v = FailedV⌝ }})%I.
    Proof.      
      iIntros (Hba Hae Haddr_seal How Hbp) "(Hna & Hprog & HPC & Hcgp & [%w1 Hct1] & [%w2 Hct2] & [%w3 Hct3] & [%w4 Hct4] & [%w5 Hct5] & Hca0 & Hca1 & Hcra & Hcnull & Hseal & Hbp & Hφ)".
      (* Preliminary assertions *)
      codefrag_facts "Hprog".
      assert (Hbounds: SubBounds b e a (a ^+ fun_virtual_unseal_length)%a) by solve_addr.
      assert (Hsealbound: withinBounds b e addr_seal = true).
      { unfold fun_virtual_unseal_length in *.
        assert (b <= addr_seal < e)%a by (split; solve_addr). solve_addr. }
      
      (* Execute the macro *)
      unfold fun_virtual_unseal.
      focus_block_0 "Hprog" as "Hcode" "Hcont".
      focus_block_0 "Hcode" as "Hcode" "Hcont'".
      iApply ((load_import_block_spec _ _ _ 1) with "[- $Hcode $HPC $Hct3 $Hct4 $Hct5]").
      1-5: unfold load_import_length in *; try solve_addr.
      { eassumption. }
      iModIntro. iIntros "(Hcode & HPC & Hct4 & Hct3 & Hct5 )".
      unfocus_block "Hcode" "Hcont'" as "Hprog".

      (* single Load block *)
      iInstr "Hprog".
      unfocus_block "Hprog" "Hcont" as "Hprog".

      do 2 iInstr "Hprog".
      rewrite Z.sub_diag.
      remember How as Howalt. clear HeqHowalt.
      unfold withinBounds in How.
      rewrite andb_True in How.
      unfold finz.leb, finz.ltb in How.
      rewrite !Is_true_true Z.leb_le Z.ltb_lt in How.
      assert (HomBounds: withinBounds om (om ^+ 1)%ot om).
      { unfold withinBounds. apply andb_prop_intro; split.
        { rewrite (proj1 (reflect_iff _ _ (leb_finz_spec om om))) //. }
        unfold finz.ltb. rewrite (proj2 (Z.ltb_lt _ _)) //.
        solve_addr. }

      do 2 iInstr "Hprog".
      
      (* Manual UNSEAL rule application *)
      iInstr_lookup "Hprog" as "Hi" "Hcont". wp_instr.
      iApply (wp_unseal_r2 with "[$HPC $Hi $Hca1 $Hct5]"); try solve_pure; auto.
      1-2: solve_addr.
      iModIntro. iIntros "(HPC & Hi & Hca1 & Hct5)".
      iInstr_close "Hprog". wp_pure.
      
      iInstr "Hprog".
      { split; auto. rewrite -Is_true_true //. }

      do 2 iInstr "Hprog".
      rewrite Z.sub_diag.
      iGo "Hprog".
      { apply finz_of_z_Some_spec.
        symmetry. apply incr_addr_of_z.
        transitivity (Some (bp ^+ 1)%a); [|reflexivity].
        rewrite Is_true_true withinBounds_true_iff in Hbp. 
        solve_addr. }
      { solve_addr. }

      iGo "Hprog".
      
      iApply (wp_wand with "[-]"); [iApply "Hφ" | auto].
      iFrame.
    Qed.
End SV_Virtual_Unseal_Local_Block.
