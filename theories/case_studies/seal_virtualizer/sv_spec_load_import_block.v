From iris.algebra Require Import frac.
From iris.proofmode Require Import proofmode.
From griotte Require Import rules proofmode.
From griotte Require Import fetch switcher sv malloc.

From griotte Require Import fetch_spec switcher_spec_call.

Section SV_Load_Import_Block.
  Context
    {Σ:gFunctors}
    {ceriseg:ceriseG Σ} {sealsg: sealStoreG Σ}
    {Cname : CmptNameG}
    {stsg : STSG Addr region_type OType Word Σ} {relg : relGS Σ}
    {cstackg : CSTACKG Σ}
    `{MP: MachineParameters}
    .

  
  Lemma load_import_block_spec b a e offset boff r wo3 wo4 wor φ :
(*    r ∉ {[PC; ct3; ct4]} → *)
    (b <= a)%a →
    (0 < offset) →
    (b + offset)%a = Some boff →
    (a ^+ (load_import_length) < e)%a →
     r ≠ cnull →
    (  codefrag a (load_import offset r)
     ∗ PC ↦ᵣ WCap RWX Global b e a
     ∗ ct3 ↦ᵣ wo3
     ∗ ct4 ↦ᵣ wo4
     ∗ r ↦ᵣ wor
     ∗ ▷ (codefrag a (load_import offset r)
          ∗ PC ↦ᵣ WCap RWX Global b e (a ^+ (load_import_length))%a
          ∗ ct4 ↦ᵣ WInt b
          ∗ ct3 ↦ᵣ WInt ((finz.to_z b) - (finz.to_z a))%Z
          ∗ r ↦ᵣ WCap RWX Global b e boff
          -∗ WP Seq (Instr Executable) {{ φ }})
    ⊢ WP Seq (Instr Executable) {{ λ v, φ v }}%I).
    Proof.
      iIntros (Hba Hoff Hboff Hae Hr) "(Hprog & HPC & Hct3 & Hct4 & Hr & Hφ)".
      
      unfold load_import, load_import_length in *.
      assert (SubBounds b e a (a ^+ 6)%a) by solve_addr.
      iInstr "Hprog".
      { constructor; auto. solve_addr. }
      { transitivity (Some (a ^+ 1)%a); solve_addr. }
      iInstr "Hprog".
      { constructor; auto. solve_addr. }
      { transitivity (Some (a ^+ 2)%a); solve_addr. }
      iInstr "Hprog".
      { constructor; auto. solve_addr. }
      { transitivity (Some (a ^+ 3)%a); solve_addr. }
      iInstr "Hprog".
      { transitivity (Some (a ^+ 4)%a); solve_addr. }
      { constructor; auto. solve_addr. }
      iInstr "Hprog".
      { constructor; auto. solve_addr. }
      { transitivity (Some (a ^+ 5)%a); solve_addr. }
      { transitivity (Some b); solve_addr. }
      iInstr "Hprog".
      { constructor; auto. solve_addr. }
      { transitivity (Some (a ^+ 6)%a); solve_addr. }

      iApply "Hφ".
      iFrame.
    Qed.   
End SV_Load_Import_Block.
