module

public import PaperLib.Computability.ProofComplexity.ExtendedFrege.Schemas

/-!
# Merge Resolution to `QBF-eFrege` Simulation Schemas

This module defines and verifies the constant-size propositional Frege proof schemas used in the
polynomial simulation of QBF Merge Resolution by `QBF-eFrege` (Chew and Slivovsky, 2024): the
conditional branch formula schema and four kernel-verified closed schemas for positive branch
equivalence, negative branch equivalence, branch implication monotonicity, and universal-elimination
case splitting, all proved under standard Lean axioms.

## Main definitions

* `PaperLib.Computability.ProofComplexity.ExtendedFrege.schemaBranchFormula`: schematic
  conditional branch formula `(x ∧ b) ∨ (¬x ∧ a)` matching `MergeMap.eval` polarity
  (`false ↦ a`, `true ↦ b`).
* `PaperLib.Computability.ProofComplexity.ExtendedFrege.schemaBranchTrue`: closed schema for
  `x → (((x ∧ b) ∨ (¬x ∧ a)) ↔ b)`.
* `PaperLib.Computability.ProofComplexity.ExtendedFrege.schemaBranchFalse`: closed schema for
  `¬x → (((x ∧ b) ∨ (¬x ∧ a)) ↔ a)`.
* `PaperLib.Computability.ProofComplexity.ExtendedFrege.schemaBranchImp`: closed schema for
  `(a₁ → a₂) → (b₁ → b₂) → (((x ∧ b₁) ∨ (¬x ∧ a₁)) → ((x ∧ b₂) ∨ (¬x ∧ a₂)))`.
* `PaperLib.Computability.ProofComplexity.ExtendedFrege.schemaUnivElim`: closed schema for
  `¬(⊤ ↔ a) → ¬(⊥ ↔ a) → ⊥`.

## Main results

* `PaperLib.Computability.ProofComplexity.ExtendedFrege.inst_schemaBranchFormula`: instantiation
  lemma for `schemaBranchFormula`.
* `PaperLib.Computability.ProofComplexity.ExtendedFrege.checkSchemaB_schemaBranchTrue`:
  verification of `schemaBranchTrue`.
* `PaperLib.Computability.ProofComplexity.ExtendedFrege.checkSchemaB_schemaBranchFalse`:
  verification of `schemaBranchFalse`.
* `PaperLib.Computability.ProofComplexity.ExtendedFrege.checkSchemaB_schemaBranchImp`:
  verification of `schemaBranchImp`.
* `PaperLib.Computability.ProofComplexity.ExtendedFrege.checkSchemaB_schemaUnivElim`:
  verification of `schemaUnivElim`.

## References

* L. Chew and F. Slivovsky, "Towards Uniform Certification in QBF",
  *Logical Methods in Computer Science* 20(1):14:1–14:23, 2024,
  doi:10.46298/lmcs-20(1:14)2024.
-/

public section

namespace PaperLib
namespace Computability.ProofComplexity.ExtendedFrege

open Cslib.Logic.PL Cslib.Logic.PL.Frege Cslib.Logic.PL.Frege.Formula PrenexQBF

/-! ### Conditional branch formula schema -/

/-- Schematic conditional branch formula `(x ∧ b) ∨ (¬x ∧ a)`, matching `MergeMap.eval` polarity
(`false ↦ a`, `true ↦ b`). -/
@[expose] def schemaBranchFormula {k : ℕ} (x a b : SchemaFormula k) : SchemaFormula k :=
  .or (.and x b) (.and x.neg a)

/-- Instantiating `schemaBranchFormula` distributes directly over its connectives. -/
@[simp] theorem inst_schemaBranchFormula {k : ℕ} (env : Fin k → Formula ℕ)
    (x a b : SchemaFormula k) :
    (schemaBranchFormula x a b).inst env =
      .or (.and (x.inst env) (b.inst env)) (.and (Proposition.neg (x.inst env)) (a.inst env)) :=
  rfl

/-! ### Private symbolic raw-proof combinators -/

private theorem validRaw_nil {k : ℕ} {Γ : List (SchemaFormula k)} : ValidRaw Γ [] :=
  fun _ h ↦ absurd h (Nat.not_lt_zero _)

private theorem provesRaw_rAx_nil {k : ℕ} {Γ : List (SchemaFormula k)} (t : SchemaAxiom k) :
    ProvesRaw Γ (rAx [] t).1 t.formula :=
  provesRaw_of_has (validRaw_rAx validRaw_nil) rawHas_rAx_new

private def rAxMp {k : ℕ} (st : RawProof k) (t : SchemaAxiom k) (i : ℕ) : RawProof k × ℕ :=
  let p := rAx st t
  rMp p.1 i p.2

private theorem rAxMp_spec {k : ℕ} {Γ : List (SchemaFormula k)} {st : RawProof k}
    (t : SchemaAxiom k) {i : ℕ} {A B : SchemaFormula k}
    (hv : ValidRaw Γ st) (hA : RawHas st i A) (ht : t.formula = .imp A B) :
    ValidRaw Γ (rAxMp st t i).1 ∧ RawHas (rAxMp st t i).1 (rAxMp st t i).2 B ∧
      (rAxMp st t i).2 = (rAxMp st t i).1.length - 1 ∧
      ∀ r χ, RawHas st r χ → RawHas (rAxMp st t i).1 r χ := by
  unfold rAxMp
  have hax : RawHas (rAx st t).1 (rAx st t).2 (.imp A B) := ht ▸ rawHas_rAx_new
  exact ⟨validRaw_rMp (validRaw_rAx hv) (rawHas_append_left hA) hax,
    rawHas_rMp_new hax, rMp_snd_eq,
    fun _ _ hr ↦ rawHas_append_left (rawHas_append_left hr)⟩

private def rAxMp2 {k : ℕ} (st : RawProof k) (t : SchemaAxiom k) (i j : ℕ) : RawProof k × ℕ :=
  let p1 := rAxMp st t i
  rMp p1.1 j p1.2

private theorem rAxMp2_spec {k : ℕ} {Γ : List (SchemaFormula k)} {st : RawProof k}
    (t : SchemaAxiom k) {i j : ℕ} {A B C : SchemaFormula k}
    (hv : ValidRaw Γ st) (hA : RawHas st i A) (hB : RawHas st j B)
    (ht : t.formula = .imp A (.imp B C)) :
    ValidRaw Γ (rAxMp2 st t i j).1 ∧ RawHas (rAxMp2 st t i j).1 (rAxMp2 st t i j).2 C ∧
      (rAxMp2 st t i j).2 = (rAxMp2 st t i j).1.length - 1 ∧
      ∀ r χ, RawHas st r χ → RawHas (rAxMp2 st t i j).1 r χ := by
  unfold rAxMp2
  obtain ⟨hv1, h1, _, hkeep1⟩ := rAxMp_spec t hv hA ht
  exact ⟨validRaw_rMp hv1 (hkeep1 _ _ hB) h1, rawHas_rMp_new h1, rMp_snd_eq,
    fun _ _ hr ↦ rawHas_append_left (hkeep1 _ _ hr)⟩

private def rawIffCombine {k : ℕ} (A B : SchemaFormula k) (fwd bwd : RawProof k) : RawProof k :=
  let st := fwd ++ shiftRaw fwd.length bwd
  rawAndIntroLast (.imp A B) (.imp B A) (fwd.length - 1) (st.length - 1) st

private theorem provesRaw_rawIffCombine {k : ℕ} {Γ : List (SchemaFormula k)}
    {A B : SchemaFormula k} {fwd bwd : RawProof k}
    (hFwd : ProvesRaw Γ fwd (.imp A B)) (hBwd : ProvesRaw Γ bwd (.imp B A)) :
    ProvesRaw Γ (rawIffCombine A B fwd bwd) (SchemaFormula.iff A B) :=
  provesRaw_andIntro_last (validRaw_append_shift hFwd.1 hBwd.1)
    (rawHas_append_left (provesRaw_last_has hFwd)) (rawHas_append_shift_last hBwd)

/-! ### Positive branch equivalence schema -/

private def rawBranchTrueSub : RawProof 3 :=
  let x : SchemaFormula 3 := .var 0
  let a : SchemaFormula 3 := .var 1
  let b : SchemaFormula 3 := .var 2
  let p1 := rHyp [] x
  let p2 := rHyp p1.1 (.and x.neg a)
  let p3 := rAxMp p2.1 (.andElimL x.neg a) p2.2
  let p4 := rMp p3.1 p1.2 p3.2
  let p5 := rBotElim p4.1 b
  (rMp p5.1 p4.2 p5.2).1

private theorem provesRaw_rawBranchTrueSub :
    ProvesRaw [.and (SchemaFormula.neg (.var 0)) (.var 1), .var 0] rawBranchTrueSub (.var 2) := by
  unfold rawBranchTrueSub
  set x : SchemaFormula 3 := .var 0
  set a : SchemaFormula 3 := .var 1
  set b : SchemaFormula 3 := .var 2
  set p1 := rHyp [] x
  have hv1 : ValidRaw [.and x.neg a, x] p1.1 :=
    validRaw_rHyp (List.mem_cons_of_mem _ List.mem_cons_self) validRaw_nil
  have h1 : RawHas p1.1 p1.2 x := rawHas_rHyp_new
  set p2 := rHyp p1.1 (.and x.neg a)
  have hv2 : ValidRaw [.and x.neg a, x] p2.1 := validRaw_rHyp List.mem_cons_self hv1
  have h2 : RawHas p2.1 p2.2 (.and x.neg a) := rawHas_rHyp_new
  set p3 := rAxMp p2.1 (.andElimL x.neg a) p2.2
  obtain ⟨hv3, h3, _, hk3⟩ := rAxMp_spec (.andElimL x.neg a) hv2 h2 rfl
  set p4 := rMp p3.1 p1.2 p3.2
  have hv4 : ValidRaw [.and x.neg a, x] p4.1 :=
    validRaw_rMp hv3 (hk3 _ _ (rawHas_append_left h1)) h3
  have h4 : RawHas p4.1 p4.2 .falsum := rawHas_rMp_new h3
  set p5 := rBotElim p4.1 b
  obtain ⟨hv5, h5, hk5⟩ := rBotElim_spec (φ := b) hv4
  exact provesRaw_of_has (validRaw_rMp hv5 (hk5 _ _ h4) h5)
    (rMp_snd_eq ▸ rawHas_rMp_new (i := p4.2) h5)

private def rawBranchTrueBwd : RawProof 3 :=
  let x : SchemaFormula 3 := .var 0
  let a : SchemaFormula 3 := .var 1
  let b : SchemaFormula 3 := .var 2
  let p1 := rHyp [] x
  let p2 := rHyp p1.1 b
  let p3 := rAxMp2 p2.1 (.andIntro x b) p1.2 p2.2
  (rAxMp p3.1 (.orIntroL (.and x b) (.and x.neg a)) p3.2).1

private theorem provesRaw_rawBranchTrueBwd :
    ProvesRaw [.var 2, .var 0] rawBranchTrueBwd
      (schemaBranchFormula (.var 0) (.var 1) (.var 2)) := by
  unfold rawBranchTrueBwd
  set x : SchemaFormula 3 := .var 0
  set a : SchemaFormula 3 := .var 1
  set b : SchemaFormula 3 := .var 2
  set p1 := rHyp [] x
  have hv1 : ValidRaw [b, x] p1.1 :=
    validRaw_rHyp (List.mem_cons_of_mem _ List.mem_cons_self) validRaw_nil
  have h1 : RawHas p1.1 p1.2 x := rawHas_rHyp_new
  set p2 := rHyp p1.1 b
  have hv2 : ValidRaw [b, x] p2.1 := validRaw_rHyp List.mem_cons_self hv1
  have h2 : RawHas p2.1 p2.2 b := rawHas_rHyp_new
  set p3 := rAxMp2 p2.1 (.andIntro x b) p1.2 p2.2
  obtain ⟨hv3, h3, _, _⟩ := rAxMp2_spec (.andIntro x b) hv2 (rawHas_append_left h1) h2 rfl
  obtain ⟨hv4, h4, heq4, _⟩ := rAxMp_spec (.orIntroL (.and x b) (.and x.neg a)) hv3 h3 rfl
  exact provesRaw_of_has hv4 (heq4 ▸ h4)

private def rawBranchTrueBody : RawProof 3 :=
  let x : SchemaFormula 3 := .var 0
  let a : SchemaFormula 3 := .var 1
  let b : SchemaFormula 3 := .var 2
  let br := schemaBranchFormula x a b
  rawIffCombine br b
    (rawOrElimAppend (.and x b) (.and x.neg a) b
      (rAx [] (.andElimR x b)).1 (rDeduct (.and x.neg a) rawBranchTrueSub))
    (rDeduct b rawBranchTrueBwd)

private theorem provesRaw_rawBranchTrueBody :
    ProvesRaw [.var 0] rawBranchTrueBody
      (SchemaFormula.iff (schemaBranchFormula (.var 0) (.var 1) (.var 2)) (.var 2)) :=
  provesRaw_rawIffCombine
    (provesRaw_orElim_append
      (provesRaw_rAx_nil (.andElimR (.var 0) (.var 2)))
      (provesRaw_rDeduct provesRaw_rawBranchTrueSub))
    (provesRaw_rDeduct provesRaw_rawBranchTrueBwd)

/-- Verified schema for positive branch equivalence `x → (((x ∧ b) ∨ (¬x ∧ a)) ↔ b)`. -/
def schemaBranchTrue : List (SchemaFormula 3 × SchemaStep 3) :=
  finalizeRaw (rDeduct (.var 0) rawBranchTrueBody)

/-- Verification of `schemaBranchTrue`. -/
theorem checkSchemaB_schemaBranchTrue :
    checkSchemaB schemaBranchTrue
      (.imp (.var 0)
        (SchemaFormula.iff (schemaBranchFormula (.var 0) (.var 1) (.var 2)) (.var 2))) = true :=
  checkSchemaB_finalizeRaw (provesRaw_rDeduct provesRaw_rawBranchTrueBody)

/-! ### Negative branch equivalence schema -/

private def rawBranchFalseSub : RawProof 3 :=
  let x : SchemaFormula 3 := .var 0
  let a : SchemaFormula 3 := .var 1
  let b : SchemaFormula 3 := .var 2
  let p1 := rHyp [] x.neg
  let p2 := rHyp p1.1 (.and x b)
  let p3 := rAxMp p2.1 (.andElimL x b) p2.2
  let p4 := rMp p3.1 p3.2 p1.2
  let p5 := rBotElim p4.1 a
  (rMp p5.1 p4.2 p5.2).1

private theorem provesRaw_rawBranchFalseSub :
    ProvesRaw [.and (.var 0) (.var 2), SchemaFormula.neg (.var 0)] rawBranchFalseSub (.var 1) := by
  unfold rawBranchFalseSub
  set x : SchemaFormula 3 := .var 0
  set a : SchemaFormula 3 := .var 1
  set b : SchemaFormula 3 := .var 2
  set p1 := rHyp [] x.neg
  have hv1 : ValidRaw [.and x b, x.neg] p1.1 :=
    validRaw_rHyp (List.mem_cons_of_mem _ List.mem_cons_self) validRaw_nil
  have h1 : RawHas p1.1 p1.2 x.neg := rawHas_rHyp_new
  set p2 := rHyp p1.1 (.and x b)
  have hv2 : ValidRaw [.and x b, x.neg] p2.1 := validRaw_rHyp List.mem_cons_self hv1
  have h2 : RawHas p2.1 p2.2 (.and x b) := rawHas_rHyp_new
  set p3 := rAxMp p2.1 (.andElimL x b) p2.2
  obtain ⟨hv3, h3, _, hk3⟩ := rAxMp_spec (.andElimL x b) hv2 h2 rfl
  have h1' : RawHas p3.1 p1.2 x.neg := hk3 _ _ (rawHas_append_left h1)
  set p4 := rMp p3.1 p3.2 p1.2
  have hv4 : ValidRaw [.and x b, x.neg] p4.1 := validRaw_rMp hv3 h3 h1'
  have h4 : RawHas p4.1 p4.2 .falsum := rawHas_rMp_new h1'
  set p5 := rBotElim p4.1 a
  obtain ⟨hv5, h5, hk5⟩ := rBotElim_spec (φ := a) hv4
  exact provesRaw_of_has (validRaw_rMp hv5 (hk5 _ _ h4) h5)
    (rMp_snd_eq ▸ rawHas_rMp_new (i := p4.2) h5)

private def rawBranchFalseBwd : RawProof 3 :=
  let x : SchemaFormula 3 := .var 0
  let a : SchemaFormula 3 := .var 1
  let b : SchemaFormula 3 := .var 2
  let p1 := rHyp [] x.neg
  let p2 := rHyp p1.1 a
  let p3 := rAxMp2 p2.1 (.andIntro x.neg a) p1.2 p2.2
  (rAxMp p3.1 (.orIntroR (.and x b) (.and x.neg a)) p3.2).1

private theorem provesRaw_rawBranchFalseBwd :
    ProvesRaw [.var 1, SchemaFormula.neg (.var 0)] rawBranchFalseBwd
      (schemaBranchFormula (.var 0) (.var 1) (.var 2)) := by
  unfold rawBranchFalseBwd
  set x : SchemaFormula 3 := .var 0
  set a : SchemaFormula 3 := .var 1
  set b : SchemaFormula 3 := .var 2
  set p1 := rHyp [] x.neg
  have hv1 : ValidRaw [a, x.neg] p1.1 :=
    validRaw_rHyp (List.mem_cons_of_mem _ List.mem_cons_self) validRaw_nil
  have h1 : RawHas p1.1 p1.2 x.neg := rawHas_rHyp_new
  set p2 := rHyp p1.1 a
  have hv2 : ValidRaw [a, x.neg] p2.1 := validRaw_rHyp List.mem_cons_self hv1
  have h2 : RawHas p2.1 p2.2 a := rawHas_rHyp_new
  set p3 := rAxMp2 p2.1 (.andIntro x.neg a) p1.2 p2.2
  obtain ⟨hv3, h3, _, _⟩ := rAxMp2_spec (.andIntro x.neg a) hv2 (rawHas_append_left h1) h2 rfl
  obtain ⟨hv4, h4, heq4, _⟩ := rAxMp_spec (.orIntroR (.and x b) (.and x.neg a)) hv3 h3 rfl
  exact provesRaw_of_has hv4 (heq4 ▸ h4)

private def rawBranchFalseBody : RawProof 3 :=
  let x : SchemaFormula 3 := .var 0
  let a : SchemaFormula 3 := .var 1
  let b : SchemaFormula 3 := .var 2
  let br := schemaBranchFormula x a b
  rawIffCombine br a
    (rawOrElimAppend (.and x b) (.and x.neg a) a
      (rDeduct (.and x b) rawBranchFalseSub) (rAx [] (.andElimR x.neg a)).1)
    (rDeduct a rawBranchFalseBwd)

private theorem provesRaw_rawBranchFalseBody :
    ProvesRaw [SchemaFormula.neg (.var 0)] rawBranchFalseBody
      (SchemaFormula.iff (schemaBranchFormula (.var 0) (.var 1) (.var 2)) (.var 1)) :=
  provesRaw_rawIffCombine
    (provesRaw_orElim_append
      (provesRaw_rDeduct provesRaw_rawBranchFalseSub)
      (provesRaw_rAx_nil (.andElimR (SchemaFormula.neg (.var 0)) (.var 1))))
    (provesRaw_rDeduct provesRaw_rawBranchFalseBwd)

/-- Verified schema for negative branch equivalence `¬x → (((x ∧ b) ∨ (¬x ∧ a)) ↔ a)`. -/
def schemaBranchFalse : List (SchemaFormula 3 × SchemaStep 3) :=
  finalizeRaw (rDeduct (SchemaFormula.neg (.var 0)) rawBranchFalseBody)

/-- Verification of `schemaBranchFalse`. -/
theorem checkSchemaB_schemaBranchFalse :
    checkSchemaB schemaBranchFalse
      (.imp (SchemaFormula.neg (.var 0))
        (SchemaFormula.iff (schemaBranchFormula (.var 0) (.var 1) (.var 2)) (.var 1))) = true :=
  checkSchemaB_finalizeRaw (provesRaw_rDeduct provesRaw_rawBranchFalseBody)

/-! ### Branch implication monotonicity schema -/

private def rawBranchImpL : RawProof 5 :=
  let x : SchemaFormula 5 := .var 0
  let b₁ : SchemaFormula 5 := .var 2
  let a₂ : SchemaFormula 5 := .var 3
  let b₂ : SchemaFormula 5 := .var 4
  let p1 := rHyp [] (.and x b₁)
  let p2 := rHyp p1.1 (.imp b₁ b₂)
  let p3 := rAxMp p2.1 (.andElimL x b₁) p1.2
  let p4 := rAxMp p3.1 (.andElimR x b₁) p1.2
  let p5 := rMp p4.1 p4.2 p2.2
  let p6 := rAxMp2 p5.1 (.andIntro x b₂) p3.2 p5.2
  (rAxMp p6.1 (.orIntroL (.and x b₂) (.and x.neg a₂)) p6.2).1

private theorem provesRaw_rawBranchImpL :
    ProvesRaw [.and (.var 0) (.var 2), .imp (.var 2) (.var 4), .imp (.var 1) (.var 3)]
      rawBranchImpL (schemaBranchFormula (.var 0) (.var 3) (.var 4)) := by
  unfold rawBranchImpL
  set x : SchemaFormula 5 := .var 0
  set a₁ : SchemaFormula 5 := .var 1
  set b₁ : SchemaFormula 5 := .var 2
  set a₂ : SchemaFormula 5 := .var 3
  set b₂ : SchemaFormula 5 := .var 4
  let Γ : List (SchemaFormula 5) := [.and x b₁, .imp b₁ b₂, .imp a₁ a₂]
  set p1 := rHyp [] (.and x b₁)
  have hv1 : ValidRaw Γ p1.1 := validRaw_rHyp List.mem_cons_self validRaw_nil
  have h1 : RawHas p1.1 p1.2 (.and x b₁) := rawHas_rHyp_new
  set p2 := rHyp p1.1 (.imp b₁ b₂)
  have hv2 : ValidRaw Γ p2.1 :=
    validRaw_rHyp (List.mem_cons_of_mem _ List.mem_cons_self) hv1
  have h2 : RawHas p2.1 p2.2 (.imp b₁ b₂) := rawHas_rHyp_new
  set p3 := rAxMp p2.1 (.andElimL x b₁) p1.2
  obtain ⟨hv3, h3, _, hk3⟩ := rAxMp_spec (.andElimL x b₁) hv2 (rawHas_append_left h1) rfl
  set p4 := rAxMp p3.1 (.andElimR x b₁) p1.2
  obtain ⟨hv4, h4, _, hk4⟩ :=
    rAxMp_spec (.andElimR x b₁) hv3 (hk3 _ _ (rawHas_append_left h1)) rfl
  have h2' : RawHas p4.1 p2.2 (.imp b₁ b₂) := hk4 _ _ (hk3 _ _ h2)
  set p5 := rMp p4.1 p4.2 p2.2
  have hv5 : ValidRaw Γ p5.1 := validRaw_rMp hv4 h4 h2'
  have h5 : RawHas p5.1 p5.2 b₂ := rawHas_rMp_new h2'
  set p6 := rAxMp2 p5.1 (.andIntro x b₂) p3.2 p5.2
  obtain ⟨hv6, h6, _, _⟩ :=
    rAxMp2_spec (.andIntro x b₂) hv5 (rawHas_append_left (hk4 _ _ h3)) h5 rfl
  obtain ⟨hv7, h7, heq7, _⟩ := rAxMp_spec (.orIntroL (.and x b₂) (.and x.neg a₂)) hv6 h6 rfl
  exact provesRaw_of_has hv7 (heq7 ▸ h7)

private def rawBranchImpR : RawProof 5 :=
  let x : SchemaFormula 5 := .var 0
  let a₁ : SchemaFormula 5 := .var 1
  let a₂ : SchemaFormula 5 := .var 3
  let b₂ : SchemaFormula 5 := .var 4
  let p1 := rHyp [] (.and x.neg a₁)
  let p2 := rHyp p1.1 (.imp a₁ a₂)
  let p3 := rAxMp p2.1 (.andElimL x.neg a₁) p1.2
  let p4 := rAxMp p3.1 (.andElimR x.neg a₁) p1.2
  let p5 := rMp p4.1 p4.2 p2.2
  let p6 := rAxMp2 p5.1 (.andIntro x.neg a₂) p3.2 p5.2
  (rAxMp p6.1 (.orIntroR (.and x b₂) (.and x.neg a₂)) p6.2).1

private theorem provesRaw_rawBranchImpR :
    ProvesRaw [.and (SchemaFormula.neg (.var 0)) (.var 1), .imp (.var 2) (.var 4),
        .imp (.var 1) (.var 3)]
      rawBranchImpR (schemaBranchFormula (.var 0) (.var 3) (.var 4)) := by
  unfold rawBranchImpR
  set x : SchemaFormula 5 := .var 0
  set a₁ : SchemaFormula 5 := .var 1
  set b₁ : SchemaFormula 5 := .var 2
  set a₂ : SchemaFormula 5 := .var 3
  set b₂ : SchemaFormula 5 := .var 4
  let Γ : List (SchemaFormula 5) := [.and x.neg a₁, .imp b₁ b₂, .imp a₁ a₂]
  set p1 := rHyp [] (.and x.neg a₁)
  have hv1 : ValidRaw Γ p1.1 := validRaw_rHyp List.mem_cons_self validRaw_nil
  have h1 : RawHas p1.1 p1.2 (.and x.neg a₁) := rawHas_rHyp_new
  set p2 := rHyp p1.1 (.imp a₁ a₂)
  have hv2 : ValidRaw Γ p2.1 :=
    validRaw_rHyp (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)) hv1
  have h2 : RawHas p2.1 p2.2 (.imp a₁ a₂) := rawHas_rHyp_new
  set p3 := rAxMp p2.1 (.andElimL x.neg a₁) p1.2
  obtain ⟨hv3, h3, _, hk3⟩ := rAxMp_spec (.andElimL x.neg a₁) hv2 (rawHas_append_left h1) rfl
  set p4 := rAxMp p3.1 (.andElimR x.neg a₁) p1.2
  obtain ⟨hv4, h4, _, hk4⟩ :=
    rAxMp_spec (.andElimR x.neg a₁) hv3 (hk3 _ _ (rawHas_append_left h1)) rfl
  have h2' : RawHas p4.1 p2.2 (.imp a₁ a₂) := hk4 _ _ (hk3 _ _ h2)
  set p5 := rMp p4.1 p4.2 p2.2
  have hv5 : ValidRaw Γ p5.1 := validRaw_rMp hv4 h4 h2'
  have h5 : RawHas p5.1 p5.2 a₂ := rawHas_rMp_new h2'
  set p6 := rAxMp2 p5.1 (.andIntro x.neg a₂) p3.2 p5.2
  obtain ⟨hv6, h6, _, _⟩ :=
    rAxMp2_spec (.andIntro x.neg a₂) hv5 (rawHas_append_left (hk4 _ _ h3)) h5 rfl
  obtain ⟨hv7, h7, heq7, _⟩ := rAxMp_spec (.orIntroR (.and x b₂) (.and x.neg a₂)) hv6 h6 rfl
  exact provesRaw_of_has hv7 (heq7 ▸ h7)

private def rawBranchImpBody : RawProof 5 :=
  let x : SchemaFormula 5 := .var 0
  let a₁ : SchemaFormula 5 := .var 1
  let b₁ : SchemaFormula 5 := .var 2
  let a₂ : SchemaFormula 5 := .var 3
  let b₂ : SchemaFormula 5 := .var 4
  rawOrElimAppend (.and x b₁) (.and x.neg a₁) (schemaBranchFormula x a₂ b₂)
    (rDeduct (.and x b₁) rawBranchImpL)
    (rDeduct (.and x.neg a₁) rawBranchImpR)

private theorem provesRaw_rawBranchImpBody :
    ProvesRaw [.imp (.var 2) (.var 4), .imp (.var 1) (.var 3)] rawBranchImpBody
      (.imp (schemaBranchFormula (.var 0) (.var 1) (.var 2))
        (schemaBranchFormula (.var 0) (.var 3) (.var 4))) :=
  provesRaw_orElim_append
    (provesRaw_rDeduct provesRaw_rawBranchImpL)
    (provesRaw_rDeduct provesRaw_rawBranchImpR)

/-- Verified schema for branch implication monotonicity:
`(a₁ → a₂) → (b₁ → b₂) → (((x ∧ b₁) ∨ (¬x ∧ a₁)) → ((x ∧ b₂) ∨ (¬x ∧ a₂)))`. -/
def schemaBranchImp : List (SchemaFormula 5 × SchemaStep 5) :=
  finalizeRaw (rDeduct (.imp (.var 1) (.var 3))
    (rDeduct (.imp (.var 2) (.var 4)) rawBranchImpBody))

/-- Verification of `schemaBranchImp`. -/
theorem checkSchemaB_schemaBranchImp :
    checkSchemaB schemaBranchImp
      (.imp (.imp (.var 1) (.var 3))
        (.imp (.imp (.var 2) (.var 4))
          (.imp (schemaBranchFormula (.var 0) (.var 1) (.var 2))
            (schemaBranchFormula (.var 0) (.var 3) (.var 4))))) = true :=
  checkSchemaB_finalizeRaw (provesRaw_rDeduct (provesRaw_rDeduct provesRaw_rawBranchImpBody))

/-! ### Universal-elimination case-split schema -/

private def rawUnivElimNegA : RawProof 1 :=
  let a : SchemaFormula 1 := .var 0
  let p1 := rHyp [] (SchemaFormula.neg (SchemaFormula.iff SchemaFormula.verum a))
  let p2 := rHyp p1.1 a
  let p3 := rAxMp p2.1 (.k a SchemaFormula.verum) p2.2
  let p4 := rBotElim p3.1 .falsum
  let p5 := rAxMp p4.1 (.k SchemaFormula.verum a) p4.2
  let p6 :=
    rAxMp2 p5.1 (.andIntro (.imp SchemaFormula.verum a) (.imp a SchemaFormula.verum)) p3.2 p5.2
  (rMp p6.1 p6.2 p1.2).1

private theorem provesRaw_rawUnivElimNegA :
    ProvesRaw
      [.var 0, SchemaFormula.neg (SchemaFormula.iff .falsum (.var 0)),
        SchemaFormula.neg (SchemaFormula.iff SchemaFormula.verum (.var 0))]
      rawUnivElimNegA .falsum := by
  unfold rawUnivElimNegA
  set a : SchemaFormula 1 := .var 0
  let h1 : SchemaFormula 1 := SchemaFormula.neg (SchemaFormula.iff SchemaFormula.verum a)
  let h2 : SchemaFormula 1 := SchemaFormula.neg (SchemaFormula.iff .falsum a)
  let Γ : List (SchemaFormula 1) := [a, h2, h1]
  set p1 := rHyp [] h1
  have hv1 : ValidRaw Γ p1.1 :=
    validRaw_rHyp (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)) validRaw_nil
  have h1' : RawHas p1.1 p1.2 h1 := rawHas_rHyp_new
  set p2 := rHyp p1.1 a
  have hv2 : ValidRaw Γ p2.1 := validRaw_rHyp List.mem_cons_self hv1
  have h2' : RawHas p2.1 p2.2 a := rawHas_rHyp_new
  set p3 := rAxMp p2.1 (.k a SchemaFormula.verum) p2.2
  obtain ⟨hv3, h3, _, hk3⟩ := rAxMp_spec (.k a SchemaFormula.verum) hv2 h2' rfl
  set p4 := rBotElim p3.1 .falsum
  obtain ⟨hv4, h4, hk4⟩ := rBotElim_spec (φ := .falsum) hv3
  set p5 := rAxMp p4.1 (.k SchemaFormula.verum a) p4.2
  obtain ⟨hv5, h5, _, hk5⟩ := rAxMp_spec (.k SchemaFormula.verum a) hv4 h4 rfl
  set p6 :=
    rAxMp2 p5.1 (.andIntro (.imp SchemaFormula.verum a) (.imp a SchemaFormula.verum)) p3.2 p5.2
  obtain ⟨hv6, h6, _, hk6⟩ :=
    rAxMp2_spec (.andIntro (.imp SchemaFormula.verum a) (.imp a SchemaFormula.verum))
      hv5 (hk5 _ _ (hk4 _ _ h3)) h5 rfl
  have h1'' : RawHas p6.1 p1.2 h1 := hk6 _ _ (hk5 _ _ (hk4 _ _ (hk3 _ _ (rawHas_append_left h1'))))
  exact provesRaw_of_has (validRaw_rMp hv6 h6 h1'')
    (rMp_snd_eq ▸ rawHas_rMp_new (i := p6.2) h1'')

private def rawUnivElimClose (st1 : RawProof 1) : RawProof 1 :=
  let a : SchemaFormula 1 := .var 0
  let pB := rBotElim st1 a
  let stIff := rawAndIntroLast (.imp .falsum a) (.imp a .falsum) pB.2 (st1.length - 1) pB.1
  let pH := rHyp stIff (SchemaFormula.neg (SchemaFormula.iff .falsum a))
  (rMp pH.1 (stIff.length - 1) pH.2).1

private theorem provesRaw_rawUnivElimClose {Γ : List (SchemaFormula 1)} {st1 : RawProof 1}
    (hmem : SchemaFormula.neg (SchemaFormula.iff .falsum (.var 0)) ∈ Γ)
    (hNegA : ProvesRaw Γ st1 (.imp (.var 0) .falsum)) :
    ProvesRaw Γ (rawUnivElimClose st1) .falsum := by
  unfold rawUnivElimClose
  set a : SchemaFormula 1 := .var 0
  let h2 : SchemaFormula 1 := SchemaFormula.neg (SchemaFormula.iff .falsum a)
  set pB := rBotElim st1 a
  obtain ⟨hvB, hfa, hkeep⟩ := rBotElim_spec (φ := a) hNegA.1
  have haf : RawHas pB.1 (st1.length - 1) (.imp a .falsum) :=
    hkeep _ _ (provesRaw_last_has hNegA)
  set stIff := rawAndIntroLast (.imp .falsum a) (.imp a .falsum) pB.2 (st1.length - 1) pB.1
  have hIff : ProvesRaw Γ stIff (SchemaFormula.iff .falsum a) :=
    provesRaw_andIntro_last hvB hfa haf
  set pH := rHyp stIff h2
  have hvH : ValidRaw Γ pH.1 := validRaw_rHyp hmem hIff.1
  have hIffHas : RawHas pH.1 (stIff.length - 1) (SchemaFormula.iff .falsum a) :=
    rawHas_append_left (provesRaw_last_has hIff)
  have hh2 : RawHas pH.1 pH.2 h2 := rawHas_rHyp_new
  exact provesRaw_of_has (validRaw_rMp hvH hIffHas hh2)
    (rMp_snd_eq ▸ rawHas_rMp_new (i := stIff.length - 1) hh2)

private def rawUnivElimBody : RawProof 1 :=
  rawUnivElimClose (rDeduct (.var 0) rawUnivElimNegA)

private theorem provesRaw_rawUnivElimBody :
    ProvesRaw
      [SchemaFormula.neg (SchemaFormula.iff .falsum (.var 0)),
        SchemaFormula.neg (SchemaFormula.iff SchemaFormula.verum (.var 0))]
      rawUnivElimBody .falsum :=
  provesRaw_rawUnivElimClose List.mem_cons_self (provesRaw_rDeduct provesRaw_rawUnivElimNegA)

/-- Verified schema for universal-elimination case splitting:
`¬(⊤ ↔ a) → ¬(⊥ ↔ a) → ⊥`. -/
def schemaUnivElim : List (SchemaFormula 1 × SchemaStep 1) :=
  finalizeRaw (rDeduct (SchemaFormula.neg (SchemaFormula.iff SchemaFormula.verum (.var 0)))
    (rDeduct (SchemaFormula.neg (SchemaFormula.iff .falsum (.var 0))) rawUnivElimBody))

/-- Verification of `schemaUnivElim`. -/
theorem checkSchemaB_schemaUnivElim :
    checkSchemaB schemaUnivElim
      (.imp (SchemaFormula.neg (SchemaFormula.iff SchemaFormula.verum (.var 0)))
        (.imp (SchemaFormula.neg (SchemaFormula.iff .falsum (.var 0))) .falsum)) = true :=
  checkSchemaB_finalizeRaw (provesRaw_rDeduct (provesRaw_rDeduct provesRaw_rawUnivElimBody))

end Computability.ProofComplexity.ExtendedFrege
end PaperLib
