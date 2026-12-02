From iris.algebra Require Import frac.
From iris.proofmode Require Import proofmode.
From griotte Require Import rules proofmode.
From griotte Require Import fetch switcher sv malloc.

From griotte Require Import fetch_spec switcher_spec_call.

Section SV_Malloc_Block.
  Context
    {Σ:gFunctors}
    {ceriseg:ceriseG Σ} {sealsg: sealStoreG Σ}
    {Cname : CmptNameG}
    {stsg : STSG Addr region_type OType Word Σ} {relg : relGS Σ}
    {cstackg : CSTACKG Σ}
    `{MP: MachineParameters}
    .

  
  Lemma malloc_block_spec N E b a e (offset:Z) aoff anext b_m e_m wsize w0 w2 w3 w4 φ :
    ↑N ⊆ E →
    (b <= a)%a →
    (0 < offset)%Z →
    (a ^+ (offset + (length malloc_subroutine_instrs)) <= e)%a →
    (a + offset)%a = Some aoff →
    (a + malloc_length)%a = Some anext →
    (  na_inv cerise_nais N (malloc_inv aoff b_m e_m)
     ∗ na_own cerise_nais E
     ∗ codefrag a (malloc offset)
     ∗ PC ↦ᵣ WCap RWX Global b e a
     ∗ cgp ↦ᵣ WCap RW Global b_m e_m b_m
     ∗ ct1 ↦ᵣ wsize
     ∗ ct0 ↦ᵣ w0
     ∗ ct2 ↦ᵣ w2
     ∗ ct3 ↦ᵣ w3
     ∗ ct4 ↦ᵣ w4
     ∗ cnull ↦ᵣ WInt 0%Z
     ∗ ▷ ((na_own cerise_nais E
          ∗ codefrag a (malloc offset)
          ∗ (∃ (bp ep: Addr) size,
              ⌜(0 < size)%Z⌝
            ∗ ⌜wsize = WInt size⌝
            ∗ ⌜(bp + size)%a = Some ep⌝
            ∗ [[bp, ep]] ↦ₐ [[region_addrs_zeroes bp ep]]
            ∗ ct1 ↦ᵣ WCap RW Global bp ep bp
            ∗ ct0 ↦ᵣ WInt 0%Z
            ∗ ct2 ↦ᵣ WInt 0%Z
            ∗ ct3 ↦ᵣ WInt 0%Z
            ∗ ct4 ↦ᵣ WInt 0%Z
            ∗ cnull ↦ᵣ WInt 0%Z
            ∗ PC ↦ᵣ WCap RWX Global b e anext)
          ∗ cgp ↦ᵣ WCap RW Global b_m e_m b_m)
          -∗ WP Seq (Instr Executable) {{ φ }}))
    ⊢ WP Seq (Instr Executable) {{ λ v, φ v ∨ ⌜v = FailedV⌝ }}%I.
    Proof.      
      iIntros (HNE off_pos Hba Hae Haoff Hanext) "(#Hinv & Hna & Hprog & HPC & Hcgp & Hr1 & Hr0 & Hr2 & Hr3 & Hr4 & Hcnull & Hφ)".
      rewrite /malloc /malloc_length /malloc_subroutine_instrs.
      (* Execute the macro *)
      codefrag_facts "Hprog".
      assert (SubBounds b e a (a ^+ 4)%a) by solve_addr.
      assert (SubBounds b e a (a ^+ (offset + (length malloc_subroutine_instrs)))%a) by solve_addr.
      iGo "Hprog".
      (* Execute bump malloc *)
      iApply (simple_malloc_subroutine_spec with "[$Hinv $Hna $HPC $Hcgp $Hr0 $Hr1 $Hr2 $Hr3 $Hr4 $Hcnull Hφ Hprog]"); auto.
      { transitivity a; solve_addr. }
      { solve_addr. }
      iModIntro.
      iIntros "(Hna & Hr0 & Hr2 & Hr3 & Hr4 & Hcnull & HPC & (%ba & %ea & %size & %eq0 & %eq1 & %eq2 & Hr1 & Hcgp & Hmem))".
      (* cleanup *)
      iSimpl in "HPC".
      iInstr "Hprog".
      (* Apply the continuation *)
      iApply "Hφ".
      iFrame.
      iExists size.
      iSplit; auto.
      unfold malloc_length in *.
      rewrite (_: anext = (a ^+ 4)%a); try solve_addr.
      iFrame.
      auto.
    Qed.   
End SV_Malloc_Block.
