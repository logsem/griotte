From iris.algebra Require Import frac.
From iris.proofmode Require Import proofmode.
From griotte Require Import rules proofmode.
From griotte Require Import fetch assert switcher malloc sv sv_spec_load_import_block.

From griotte Require Import fetch_spec switcher_spec_call.

Section SV_Fresh_Key_Local_Block.
  Context
    {Σ:gFunctors}
    {ceriseg:ceriseG Σ} {sealsg: sealStoreG Σ}
    {Cname : CmptNameG}
    {stsg : STSG Addr region_type OType Word Σ} {relg : relGS Σ}
    {cstackg : CSTACKG Σ}
    `{MP: MachineParameters}
    .

  
  Lemma fresh_key_local_spec b a e bank ra ob oe oa φ :
    (b <= a)%a →
    (a ^+ fun_fresh_key_length <= e)%a →
    (b + 2%nat)%a = Some bank →
    (ob <= oa < oe)%a →
    (  na_own cerise_nais ⊤
     ∗ codefrag a fun_fresh_key
     ∗ PC ↦ᵣ WCap RWX Global b e a
     ∗ ct0 ↦ᵣ -
     ∗ ct1 ↦ᵣ -
     ∗ ct2 ↦ᵣ -
     ∗ ct3 ↦ᵣ -
     ∗ ct4 ↦ᵣ -
     ∗ ca0 ↦ᵣ -
     ∗ cra ↦ᵣ ra
     ∗ cnull ↦ᵣ WInt 0
     ∗ bank ↦ₐ WSealRange (false, true) Global ob oe oa
     ∗ ▷ ((
           na_own cerise_nais ⊤
          ∗ codefrag a fun_fresh_key
          ∗ PC ↦ᵣ updatePcPerm ra
          ∗ ct0 ↦ᵣ -
          ∗ ct1 ↦ᵣ -
          ∗ ct2 ↦ᵣ -
          ∗ ct3 ↦ᵣ -
          ∗ ct4 ↦ᵣ -
          ∗ cra ↦ᵣ ra
          ∗ cnull ↦ᵣ WInt 0
          ∗ (∃ oai, ⌜ (oa + 1)%ot = Some oai ⌝
          ∗ ca0 ↦ᵣ WSealRange (false, true) Global oa oai oa
          ∗ bank ↦ₐ WSealRange (false, true) Global ob oe oai))
          -∗ WP Seq (Instr Executable) {{ φ }})
    ⊢ WP Seq (Instr Executable) {{ λ v, φ v ∨ ⌜v = FailedV⌝ }})%I.
    Proof.      
      iIntros (Hba Hae Hbank [Hoba Hoae]) "(Hna & Hprog & HPC & [%w0 Hct0] & [%w1 Hct1] & [%w2 Hct2] & [%w3 Hct3] & [%w4 Hct4] & [%wa0 Hca0] & Hcra & Hcnull & Hbank & Hφ)".
            
      (* Execute the macro *)
      codefrag_facts "Hprog".
      focus_block_0 "Hprog" as "Hcode" "Hcont".
      iApply ((load_import_block_spec _ _ _ 2) with "[$Hcode $HPC $Hct3 $Hct4 $Hct1 Hna Hcont Hca0 Hct0 Hct2 Hcra Hcnull Hbank Hφ]").
      1-5: unfold load_import_length, fun_fresh_key_length in *; try solve_addr.
      { eassumption. }
      iModIntro. iIntros "(Hcode & HPC & Hct4 & Hct3 & Hct1 )".
      unfocus_block "Hcode" "Hcont" as "Hprog".

      assert (Hbounds: SubBounds b e a (a ^+ fun_fresh_key_length)%a) by solve_addr.
      unfold fun_fresh_key_length, load_import_length in *.
      assert (Hbankbound: withinBounds b e bank = true).
      { assert (b <= bank < e)%a by (split; solve_addr). solve_addr. }

      iInstr "Hprog"; auto.
      do 3 iInstr "Hprog".

      remember (oa ^+ 1 <=? oe)%a as cond.
      destruct cond.
      (* Failure case: no more virtual seals. *)
      2: {
        iInstr_lookup "Hprog" as "Hi" "Hcont". wp_instr.
        unfold load_word; simpl.
        iApply (wp_subseg_fail_not_iswithin_cap_sr with "[$HPC $Hi $Hca0 $Hct2 $Hct3]"); try solve_pure.
        1: solve_addr.
        1: { unfold isWithin. apply andb_false_intro2. symmetry. exact Heqcond. }
        cbn. iNext;iIntros "_".
        iClear  "Hna Hcra Hφ Hct4 Hct1 Hct0 Hbank Hcont". clear.
        cbn. iApply wp_pure_step_later; auto.
        iNext;iIntros "_".
        iApply wp_value. auto. }

      (* a few assertions needed to execute the rest of the function *)
      assert( is_Some (oa + 1)%ot) as [oai Hoai].
      { eapply (addr_next_le oa oe). auto. }
      assert (Hoai': z_to_otype (oa + 1) = Some oai).
      { rewrite -Hoai. unfold z_to_otype, finz.incr.
        remember (Z.lt_dec (oa + 1)%Z ONum) as tmp1. rewrite -Heqtmp1.
        destruct tmp1; simpl; auto.
        all: remember (Z.le_dec 0%Z (oa + 1)%Z) as tmp2; try rewrite -Heqtmp2; destruct tmp2; simpl; auto. }
      
      assert (Hoaibound: isWithin oa oai ob oe = true).
      { assert (ob <= oai)%ot.
        { transitivity oa; auto. apply Z.lt_le_incl. apply (next_lt _ _ Hoai). }
        assert (oai <= oe)%ot.
        { transitivity (oa ^+ 1)%ot.
          - unfold finz.le. apply Z.eq_le_incl.
            now rewrite - (@finz_incr_eq _ _ 1 _ Hoai).
          - now rewrite (reflect_iff _ _ (leb_finz_spec _ _)). }
        unfold isWithin. apply andb_true_intro.
        split; rewrite - ((reflect_iff _ _ (leb_finz_spec _ _))) //. }
      
      iInstr "Hprog"; eauto.
      iGo "Hprog".
      
      (* Manual STORE rule application *)
      iInstr_lookup "Hprog" as "Hi" "Hcont". wp_instr.
      iApply (wp_store_success_reg with "[$HPC $Hi $Hct0 $Hct1 $Hbank]"); try solve_pure.
      { solve_addr. }
      iModIntro. iIntros "(HPC & Hi & Hct0 & Hct1 & Hbank)".
      iInstr_close "Hprog". wp_pure.

      iGo "Hinstr".
      iInstr "Hprog".
      
      iApply (wp_wand with "[-]"); [iApply "Hφ" | auto].
      iFrame.
      auto.
    Qed.   
End SV_Fresh_Key_Local_Block.
