From iris.algebra Require Import frac.
From iris.proofmode Require Import proofmode.
From griotte Require Import rules proofmode.
From griotte Require Import switcher malloc sv sv_spec_load_import_block sv_spec_malloc_block.

From griotte Require Import switcher_spec_call.

Section SV_Virtual_Seal_Local_Block.
  Context
    {Σ:gFunctors}
    {ceriseg:ceriseG Σ} {sealsg: sealStoreG Σ}
    {Cname : CmptNameG}
    {stsg : STSG Addr region_type OType Word Σ} {relg : relGS Σ}
    {cstackg : CSTACKG Σ}
    `{MP: MachineParameters}
    .

  
  Lemma virtual_seal_local_spec N b a e (offset:Z) aoff addr_seal b_m e_m oa ob oe size ra om φ :
    (b <= a)%a →
    (fun_virtual_seal_length < offset)%Z →
    (a ^+ fun_virtual_seal_length <= e)%a →
    (a ^+ (offset + (length malloc_subroutine_instrs)) <= e)%a →
    (b + 1%nat)%a = Some addr_seal →
    (a + offset)%a = Some aoff →
    withinBounds 0%ot hardwareOTypeThreshold om →
    (  na_own cerise_nais ⊤
     ∗ na_inv cerise_nais N (malloc_inv aoff b_m e_m)
     ∗ codefrag a (fun_virtual_seal offset)
     ∗ PC ↦ᵣ WCap RWX Global b e a
     ∗ cgp ↦ᵣ WCap RW Global b_m e_m b_m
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
     ∗ addr_seal ↦ₐ seal_virtualizer_unsealing_key om
     ∗ ▷ ((
           na_own cerise_nais ⊤
          ∗ codefrag a (fun_virtual_seal offset)
          ∗ PC ↦ᵣ updatePcPerm ra
          ∗ cgp ↦ᵣ WCap RW Global b_m e_m b_m
          ∗ ct0 ↦ᵣ -
          ∗ ct1 ↦ᵣ -
          ∗ ct2 ↦ᵣ -
          ∗ ct3 ↦ᵣ -
          ∗ ct4 ↦ᵣ -
          ∗ ct5 ↦ᵣ -
          ∗ cra ↦ᵣ ra
          ∗ addr_seal ↦ₐ seal_virtualizer_unsealing_key om
          ∗ cnull ↦ᵣ WInt 0
          ∗ (∃ (bp ep: Addr),
              ⌜(bp ^+ size + 1)%a = Some ep⌝
            ∗ bp ↦ₐ WInt ob
            ∗ [[(bp ^+ 1)%a, ep]] ↦ₐ [[region_addrs_zeroes (bp ^+ 1)%a ep]]
            ∗ ca0 ↦ᵣ WSealed om (SCap RW Global bp ep bp)
            ∗ ca1 ↦ᵣ WCap RW Global (bp ^+ 1)%a ep bp)
          -∗ WP Seq (Instr Executable) {{ φ }}))
    ⊢ WP Seq (Instr Executable) {{ λ v, φ v ∨ ⌜v = FailedV⌝ }})%I.
    Proof.      
      iIntros (Hba Hoff Hae1 Hae2 Haddr_seal Haoff How) "(Hna & #Hinv & Hprog & HPC & Hcgp & [%w0 Hct0] & [%w1 Hct1] & [%w2 Hct2] & [%w3 Hct3] & [%w4 Hct4] & [%w5 Hct5] & Hca0 & Hca1 & Hcra & Hcnull & Hbank & Hφ)".
      (* Preliminary assertions *)
      codefrag_facts "Hprog".
      assert (Hbounds: SubBounds b e a (a ^+ fun_virtual_seal_length)%a) by solve_addr.
      assert (Hbankbound: withinBounds b e addr_seal = true).
      { assert (b <= addr_seal < e)%a by (split; solve_addr). solve_addr. }

      (* single Add block *)
      iInstr "Hprog".
      
      (* Execute the macros *)
      unfold fun_virtual_seal.
      focus_block 1 "Hprog" as a_malloc Ha_malloc "Hcode" "Hcont".
      iApply ((malloc_block_spec _ b a_malloc e (offset - 1))
               with "[- $Hinv $Hna $Hcode $HPC $Hcgp $Hct1 $Hct0 $Hct2 $Hct3 $Hct4 $Hcnull]").
      1-5: unfold fun_virtual_seal_length, malloc_length, malloc_subroutine_instrs in *;
      simpl in *; try solve_addr.
      { transitivity (Some (a_malloc ^+ 4)%a); solve_addr. }
      iModIntro.
      iIntros "(Hna & Hcode & (%bp & %ep & %size0 & %size0pos & %size_eq & %ep_eq & bpregion
      & Hct1 & Hct0 &Hct2 & Hct3 & Hct4 & Hcnull & HPC) & Hcgp)".
      unfocus_block "Hcode" "Hcont" as "Hprog".
      
      focus_block 2 "Hprog" as a_load Ha_load "Hcode" "Hcont".
      focus_block_0 "Hcode" as "Hcode" "Hcont'".
      iApply ((load_import_block_spec _ _ _ 1) with "[- $Hcode $HPC $Hct3 $Hct4 $Hct5]").
      1-5: unfold load_import_length in *; try solve_addr.
      { eassumption. }
      iModIntro. iIntros "(Hcode & HPC & Hct4 & Hct3 & Hct5 )".
      unfocus_block "Hcode" "Hcont'" as "Hprog".

      (* single Load block *)
      iInstr "Hprog".
      unfocus_block "Hprog" "Hcont" as "Hprog".

      (* PC cleanup *)
      simpl in Ha_load.
      assert ((a ^+ 5)%a = a_load) by solve_addr.
      subst a_load. clear Ha_load.
      rewrite (_: (((a ^+ 5) ^+ 7)%a = (a ^+ 12)%a)).
      2: { solve_addr. }
      
      do 2 iInstr "Hprog".
      rewrite Z.sub_diag.
      iGo "Hprog".
      inversion size_eq. subst size0. clear size_eq.

      (* extract the header from the allocated memory region *)
      iAssert ([[bp,ep]]↦ₐ[[region_addrs_zeroes bp ep]] -∗ ((bp ↦ₐ WInt 0) ∗ [[(bp ^+ 1)%a,ep]]↦ₐ[[region_addrs_zeroes (bp ^+ 1)%a ep]]))%I as "Himp".
      { iIntros "Hbp".
        rewrite (_: region_addrs_zeroes bp ep = (WInt 0) :: (region_addrs_zeroes (bp ^+ 1)%a ep)).
        - iApply region_pointsto_cons; solve_addr.
        - rewrite (region_addrs_zeroes_split bp (bp ^+ 1)%a); simpl; try solve_addr.
          etransitivity; [|etransitivity; [symmetry; apply cons_middle|apply app_nil_l] ].
          etransitivity; [|symmetry; apply app_nil_l]. f_equal; auto.
          unfold region_addrs_zeroes.
          transitivity (replicate 1 (WInt 0)); auto. f_equal.
          eapply proj2. apply finz_incr_iff_dist. solve_addr. }
      iSpecialize ("Himp" with "bpregion").
      iDestruct "Himp" as "(Hbp & Hregion)".
      
      (* Manual STORE rule application *)
      iInstr_lookup "Hprog" as "Hi" "Hcont". wp_instr.
      iApply (wp_store_success_reg with "[$HPC $Hi $Hca0 $Hct1 $Hbp]"); try solve_pure; auto.
      { solve_addr. }
      iModIntro. iIntros "(HPC & Hi & Hca0 & Hct1 & Hp)".
      iInstr_close "Hprog". wp_pure.

      assert (is_Some (bp + 1)%a) as [bpi Hbpi].
      { solve_addr. }
      assert (Hbpbound: isWithin bpi ep bp ep = true).
      { solve_addr. }
      
      iGo "Hprog".
      { etransitivity; [| exact Hbpi]. solve_addr. }
      { auto. }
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

      iInstr "Hprog"; auto.
      1,2: rewrite -Is_true_true //.

      iGo "Hprog".

      iApply "Hφ".
      iFrame.
      iSplitR.
      { iPureIntro. solve_addr. }
      rewrite (_: (bp ^+ 1)%a = bpi) //.
      solve_addr.
    Qed.   
End SV_Virtual_Seal_Local_Block.
