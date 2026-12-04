module

public import PaperLib.KnotTheory.BraidWord.Planarity
public import PaperLib.KnotTheory.Braid.HalfTwist
public import PaperLib.KnotTheory.TristramLevine.Basic
public import PaperLib.KnotTheory.TristramLevine.Nullity
public import TauCeti.KnotTheory.Markov.TristramLevine

import PaperLib.KnotTheory.BraidWord.SeifertEquivalence

/-!
# Closed-Braid Tristram--Levine Invariants and Markov-Quotient Descent

This module lifts the defect-repaired Tristram--Levine nullity, reduced nullity, clockwise and
counterclockwise one-sided signature limits, signature jumps, and averaged Tristram--Levine
signatures to closed Artin braids (`TauCeti.MarkovBraid`), proves word independence and full Markov
invariance, and descends all six invariants together with `tristramLevineSignature` to the
Markov-equivalence quotient `TauCeti.MarkovQuotient`.

## Main declarations

* `TauCeti.BraidWord.tristramLevineNullity_seifertMatrix_add_unused_eq_of_toBraid_eq`: word
  independence of the defect-repaired Seifert-matrix nullity away from `ω = 1`.
* `TauCeti.MarkovBraid.tristramLevineNullity`, `TauCeti.MarkovBraid.reducedTristramLevineNullity`,
  `TauCeti.MarkovBraid.tristramLevineLeftLim`, `TauCeti.MarkovBraid.tristramLevineRightLim`,
  `TauCeti.MarkovBraid.tristramLevineJump`, `TauCeti.MarkovBraid.averagedTristramLevineSignature`:
  closed-braid Tristram--Levine invariants on `MarkovBraid`, with `_def`, word-evaluation,
  eventually-constant evaluation, conjugation, and circle-inversion lemmas.
* `TauCeti.MarkovEquiv.tristramLevineNullity_eq`, `TauCeti.MarkovEquiv.tristramLevineLeftLim_eq`,
  `TauCeti.MarkovEquiv.tristramLevineRightLim_eq`, `TauCeti.MarkovEquiv.tristramLevineJump_eq`,
  `TauCeti.MarkovEquiv.averagedTristramLevineSignature_eq`: Markov invariance theorems.
* `TauCeti.MarkovQuotient.tristramLevineSignature`, `TauCeti.MarkovQuotient.tristramLevineNullity`,
  `TauCeti.MarkovQuotient.tristramLevineLeftLim`, `TauCeti.MarkovQuotient.tristramLevineRightLim`,
  `TauCeti.MarkovQuotient.tristramLevineJump`,
  `TauCeti.MarkovQuotient.averagedTristramLevineSignature`: quotient invariants on `MarkovQuotient`.
-/

@[expose] public section

open Filter Topology Function
open scoped Finset ComplexConjugate
namespace TauCeti

open PaperLib

/-! ### 1. Closed-braid nullity, one-sided limits, jump, averaged signature, and Markov descent -/

namespace BraidWord
open BraidGroup KnotTheory

private lemma nullity_seifertMatrix_eq_integral {n : ℕ} (w : BraidWord n) (ω : ℂ) :
    tristramLevineNullity (w.seifertMatrix.map ((↑) : ℤ → ℝ)) ω =
      tristramLevineNullity (w.integralSeifertMatrix.2.map ((↑) : ℤ → ℝ)) ω := by
  rw [integralSeifertMatrix_def, ← Matrix.submatrix_map]
  simpa using (tristramLevineNullity_submatrix_equiv_self w.seifertLoopsFinEquiv.symm
    (w.seifertMatrix.map ((↑) : ℤ → ℝ)) ω).symm

private lemma nullity_add_unused_insert {n : ℕ} (u v : BraidWord n) (i : Fin (n - 1)) (ε : ℤˣ)
    {ω : ℂ} (hω : ω ≠ 1) :
    tristramLevineNullity ((u ++ (i, ε) :: (i, -ε) :: v).seifertMatrix.map ((↑) : ℤ → ℝ)) ω +
      ((n - 1) - #(u ++ (i, ε) :: (i, -ε) :: v).usedLevels) =
    tristramLevineNullity ((u ++ v).seifertMatrix.map ((↑) : ℤ → ℝ)) ω +
      ((n - 1) - #(u ++ v).usedLevels) := by
  have hu : (u ++ (i, ε) :: (i, -ε) :: v).usedLevels = insert i (u ++ v).usedLevels := by
    ext x
    simp only [usedLevels_append, usedLevels_cons, Finset.mem_union, Finset.mem_insert]
    tauto
  by_cases hi : i ∈ (u ++ v).usedLevels
  · rw [nullity_seifertMatrix_eq_integral, nullity_seifertMatrix_eq_integral (u ++ v),
      (sEquivalent_integralSeifertMatrix_insert_of_mem_usedLevels u v ε
        hi).tristramLevineNullity_eq hω, hu, Finset.insert_eq_of_mem hi]
  · obtain ⟨ι, hι⟩ := exists_seifertMatrix_insert_eq_fromBlocks u v i ε (by rwa [← mem_usedLevels])
    have hc := congrArg (fun M ↦ tristramLevineNullity (M.map ((↑) : ℤ → ℝ)) ω) hι
    simp only [Matrix.fromBlocks_map, Matrix.map_zero _ Int.cast_zero, ← Matrix.submatrix_map,
      tristramLevineNullity_fromBlocks_zero, tristramLevineNullity_zero_matrix,
      Fintype.card_unit] at hc
    rw [← ι.symm_symm, tristramLevineNullity_submatrix_equiv_self] at hc
    have hlt := Finset.card_le_univ (insert i (u ++ v).usedLevels)
    rw [Finset.card_insert_of_notMem hi, Fintype.card_fin] at hlt
    rw [hc, hu, Finset.card_insert_of_notMem hi]; omega

/-- **Word independence of defect-repaired Tristram--Levine nullity** away from `ω = 1`. -/
theorem tristramLevineNullity_seifertMatrix_add_unused_eq_of_toBraid_eq {n : ℕ}
    {w w' : BraidWord (n + 1)} (h : w.toBraid = w'.toBraid) {ω : ℂ} (hω : ω ≠ 1) :
    tristramLevineNullity (w.seifertMatrix.map ((↑) : ℤ → ℝ)) ω + (n - #w.usedLevels) =
      tristramLevineNullity (w'.seifertMatrix.map ((↑) : ℤ → ℝ)) ω + (n - #w'.usedLevels) := by
  refine (toBraid_eq_iff_wordEquiv.mp h).induction
    (motive := fun u v ↦ tristramLevineNullity (u.seifertMatrix.map ((↑) : ℤ → ℝ)) ω +
      (n - #u.usedLevels) = tristramLevineNullity (v.seifertMatrix.map ((↑) : ℤ → ℝ)) ω +
      (n - #v.usedLevels)) ?_ ?_ (fun _ ↦ rfl) (fun _ ih ↦ ih.symm) (fun _ _ a b ↦ a.trans b)
  · intro u v hs
    have hl : u.usedLevels = v.usedLevels := by
      cases hs <;> (ext x; simp only [usedLevels_append, usedLevels_cons, Finset.mem_union,
        Finset.mem_insert]; tauto)
    rw [hl, nullity_seifertMatrix_eq_integral, nullity_seifertMatrix_eq_integral,
      hs.sEquivalent_integralSeifertMatrix.tristramLevineNullity_eq hω]
  · intro u v hs; cases hs with
    | insert pre suf i ε =>
      rw [show (pre ++ [(i, ε), (i, -ε)] ++ suf : BraidWord (n + 1)) =
        pre ++ (i, ε) :: (i, -ε) :: suf by simp]
      exact (nullity_add_unused_insert pre suf i ε hω).symm
    | delete pre suf i ε =>
      rw [show (pre ++ [(i, ε), (i, -ε)] ++ suf : BraidWord (n + 1)) =
        pre ++ (i, ε) :: (i, -ε) :: suf by simp]
      exact nullity_add_unused_insert pre suf i ε hω

end BraidWord

namespace MarkovBraid
open BraidGroup BraidWord KnotTheory

/-- The **closed-braid Tristram--Levine nullity** `η_ω(β)` (`0` at `ω = 1`, defect-repaired for
`ω ≠ 1`). -/
noncomputable def tristramLevineNullity (β : MarkovBraid) (ω : ℂ) : ℕ := by
  classical exact if ω = 1 then 0 else liftWord (fun {n} w ↦
    KnotTheory.tristramLevineNullity (w.seifertMatrix.map ((↑) : ℤ → ℝ)) ω + (n - #w.usedLevels)) β

/-- Defining equation for `MarkovBraid.tristramLevineNullity`. -/
theorem tristramLevineNullity_def {ω : ℂ} [Decidable (ω = 1)] (β : MarkovBraid) :
    β.tristramLevineNullity ω = if ω = 1 then 0 else liftWord (fun {n} w ↦
      KnotTheory.tristramLevineNullity (w.seifertMatrix.map ((↑) : ℤ → ℝ)) ω +
        (n - #w.usedLevels)) β := by rw [tristramLevineNullity]; congr!

/-- At `ω = 1`, the closed-braid Tristram--Levine nullity vanishes. -/
@[simp, grind =] theorem tristramLevineNullity_one (β : MarkovBraid) :
    β.tristramLevineNullity 1 = 0 := by classical simp [tristramLevineNullity_def]

/-- Word evaluation for `tristramLevineNullity` at `ω ≠ 1`. -/
theorem tristramLevineNullity_eq_of_toBraid_eq {β : MarkovBraid}
    {w : BraidWord (β.predStrands + 1)} (hw : w.toBraid = β.braid) {ω : ℂ} (hω : ω ≠ 1) :
    β.tristramLevineNullity ω =
      KnotTheory.tristramLevineNullity (w.seifertMatrix.map ((↑) : ℤ → ℝ)) ω +
        (β.predStrands - #w.usedLevels) := by
  classical rw [tristramLevineNullity_def, ite_eq_right hω]
  exact liftWord_eq_of_toBraid_eq _
    (fun h ↦ tristramLevineNullity_seifertMatrix_add_unused_eq_of_toBraid_eq h hω) hw

/-- Evaluating `tristramLevineNullity` on `⟨n, w.toBraid⟩` at `ω ≠ 1`. -/
@[simp] theorem tristramLevineNullity_mk {n : ℕ} (w : BraidWord (n + 1)) {ω : ℂ} (hω : ω ≠ 1) :
    tristramLevineNullity ⟨n, w.toBraid⟩ ω =
      KnotTheory.tristramLevineNullity (w.seifertMatrix.map ((↑) : ℤ → ℝ)) ω +
        (n - #w.usedLevels) :=
  tristramLevineNullity_eq_of_toBraid_eq (β := ⟨n, w.toBraid⟩) rfl hω

/-- When `w` uses all `n` generator levels, `tristramLevineNullity ⟨n, w.toBraid⟩ ω` equals the
matrix nullity of `w.seifertMatrix` for every `ω ≠ 1`. -/
theorem tristramLevineNullity_mk_of_usesAllLevels {n : ℕ} {w : BraidWord (n + 1)}
    (hw : w.UsesAllLevels) {ω : ℂ} (hω : ω ≠ 1) :
    tristramLevineNullity ⟨n, w.toBraid⟩ ω =
      KnotTheory.tristramLevineNullity (w.seifertMatrix.map ((↑) : ℤ → ℝ)) ω := by
  have heq : w.usedLevels = Finset.univ := (usesAllLevels_def w) ▸ hw
  rw [tristramLevineNullity_mk w hω, heq, Finset.card_univ, Fintype.card_fin]; omega

/-- The **reduced closed-braid Tristram--Levine nullity** `n_ω(β) = η_ω(β) + 1`. -/
noncomputable def reducedTristramLevineNullity (β : MarkovBraid) (ω : ℂ) : ℕ :=
  β.tristramLevineNullity ω + 1

/-- Defining equation for `MarkovBraid.reducedTristramLevineNullity`. -/
theorem reducedTristramLevineNullity_def (β : MarkovBraid) (ω : ℂ) :
    β.reducedTristramLevineNullity ω = β.tristramLevineNullity ω + 1 := rfl

/-- At `ω = 1`, the reduced closed-braid Tristram--Levine nullity equals `1`. -/
@[simp, grind =] theorem reducedTristramLevineNullity_one (β : MarkovBraid) :
    β.reducedTristramLevineNullity 1 = 1 := by simp [reducedTristramLevineNullity_def]

/-- The **clockwise one-sided limit** `σ_z^-(β)` of `β.tristramLevineSignature` at `z : Circle`. -/
noncomputable def tristramLevineLeftLim (β : MarkovBraid) (z : Circle) : ℤ :=
  leftLim (fun t : ℝ ↦ β.tristramLevineSignature ↑(z * Circle.exp t)) 0

/-- Defining equation for `MarkovBraid.tristramLevineLeftLim`. -/
theorem tristramLevineLeftLim_def (β : MarkovBraid) (z : Circle) :
    β.tristramLevineLeftLim z =
      leftLim (fun t : ℝ ↦ β.tristramLevineSignature ↑(z * Circle.exp t)) 0 := rfl

/-- The **counterclockwise one-sided limit** `σ_z^+(β)` of `β.tristramLevineSignature` at `z`. -/
noncomputable def tristramLevineRightLim (β : MarkovBraid) (z : Circle) : ℤ :=
  rightLim (fun t : ℝ ↦ β.tristramLevineSignature ↑(z * Circle.exp t)) 0

/-- Defining equation for `MarkovBraid.tristramLevineRightLim`. -/
theorem tristramLevineRightLim_def (β : MarkovBraid) (z : Circle) :
    β.tristramLevineRightLim z =
      rightLim (fun t : ℝ ↦ β.tristramLevineSignature ↑(z * Circle.exp t)) 0 := rfl

/-- The **signature jump** `j_z(β) = σ_z^+(β) - σ_z^-(β)` of a closed braid at `z : Circle`. -/
noncomputable def tristramLevineJump (β : MarkovBraid) (z : Circle) : ℤ :=
  β.tristramLevineRightLim z - β.tristramLevineLeftLim z

/-- Defining equation for `MarkovBraid.tristramLevineJump`. -/
theorem tristramLevineJump_def (β : MarkovBraid) (z : Circle) :
    β.tristramLevineJump z = β.tristramLevineRightLim z - β.tristramLevineLeftLim z := rfl

/-- The **averaged Tristram--Levine signature** `σ_z^avg(β) = (σ_z^-(β) + σ_z^+(β)) / 2 ∈ ℚ`. -/
noncomputable def averagedTristramLevineSignature (β : MarkovBraid) (z : Circle) : ℚ :=
  (((β.tristramLevineLeftLim z : ℤ) : ℚ) + ((β.tristramLevineRightLim z : ℤ) : ℚ)) / 2

/-- Defining equation for `MarkovBraid.averagedTristramLevineSignature`. -/
theorem averagedTristramLevineSignature_def (β : MarkovBraid) (z : Circle) :
    β.averagedTristramLevineSignature z =
      (((β.tristramLevineLeftLim z : ℤ) : ℚ) + ((β.tristramLevineRightLim z : ℤ) : ℚ)) / 2 := rfl

/-- Word evaluation for `averagedTristramLevineSignature`. -/
theorem averagedTristramLevineSignature_eq_of_toBraid_eq {β : MarkovBraid}
    {w : BraidWord (β.predStrands + 1)} (hw : w.toBraid = β.braid) (z : Circle) :
    β.averagedTristramLevineSignature z =
      KnotTheory.averagedTristramLevineSignature (w.seifertMatrix.map ((↑) : ℤ → ℝ)) z := by
  simp only [averagedTristramLevineSignature_def, KnotTheory.averagedTristramLevineSignature_def,
    tristramLevineLeftLim_def, tristramLevineRightLim_def,
    tristramLevineSignature_eq_of_toBraid_eq hw]

/-- Evaluating `averagedTristramLevineSignature` on `⟨n, w.toBraid⟩` via `w.seifertMatrix`. -/
@[simp] theorem averagedTristramLevineSignature_mk {n : ℕ} (w : BraidWord (n + 1)) (z : Circle) :
    averagedTristramLevineSignature ⟨n, w.toBraid⟩ z =
      KnotTheory.averagedTristramLevineSignature (w.seifertMatrix.map ((↑) : ℤ → ℝ)) z :=
  averagedTristramLevineSignature_eq_of_toBraid_eq (β := ⟨n, w.toBraid⟩) rfl z

/-- Evaluating `tristramLevineLeftLim` when eventually constant for `t < 0`. -/
theorem tristramLevineLeftLim_eq_of_eventually {β : MarkovBraid} {z : Circle} {a : ℤ}
    (ha : ∀ᶠ t in 𝓝[<] (0 : ℝ), β.tristramLevineSignature ↑(z * Circle.exp t) = a) :
    β.tristramLevineLeftLim z = a := by
  rw [tristramLevineLeftLim_def,
    leftLim_eq_of_tendsto (tendsto_const_nhds.congr' (ha.mono fun _ h ↦ h.symm))]

/-- Evaluating `tristramLevineRightLim` when eventually constant for `0 < t`. -/
theorem tristramLevineRightLim_eq_of_eventually {β : MarkovBraid} {z : Circle} {b : ℤ}
    (hb : ∀ᶠ t in 𝓝[>] (0 : ℝ), β.tristramLevineSignature ↑(z * Circle.exp t) = b) :
    β.tristramLevineRightLim z = b := by
  rw [tristramLevineRightLim_def,
    rightLim_eq_of_tendsto (tendsto_const_nhds.congr' (hb.mono fun _ h ↦ h.symm))]

/-- Evaluating `tristramLevineJump` from one-sided eventually constant values. -/
theorem tristramLevineJump_eq_of_eventually {β : MarkovBraid} {z : Circle} {a b : ℤ}
    (ha : ∀ᶠ t in 𝓝[<] (0 : ℝ), β.tristramLevineSignature ↑(z * Circle.exp t) = a)
    (hb : ∀ᶠ t in 𝓝[>] (0 : ℝ), β.tristramLevineSignature ↑(z * Circle.exp t) = b) :
    β.tristramLevineJump z = b - a := by
  rw [tristramLevineJump_def, tristramLevineLeftLim_eq_of_eventually ha,
    tristramLevineRightLim_eq_of_eventually hb]

/-- Complex conjugation of the parameter preserves `MarkovBraid.tristramLevineNullity`. -/
@[simp] theorem tristramLevineNullity_conj (β : MarkovBraid) (ω : ℂ) :
    β.tristramLevineNullity (conj ω) = β.tristramLevineNullity ω := by
  by_cases hω : ω = 1
  · subst hω; simp
  · obtain ⟨w, hw⟩ := toBraid_surjective β.braid
    rw [tristramLevineNullity_eq_of_toBraid_eq hw (fun h ↦ hω (by simpa using congrArg conj h)),
      tristramLevineNullity_eq_of_toBraid_eq hw hω, KnotTheory.tristramLevineNullity_conj]

/-- Circle inversion `z ↦ z⁻¹` converts the clockwise limit into the counterclockwise limit. -/
@[simp] theorem tristramLevineLeftLim_inv (β : MarkovBraid) (z : Circle) :
    β.tristramLevineLeftLim z⁻¹ = β.tristramLevineRightLim z := by
  obtain ⟨w, hw⟩ := toBraid_surjective β.braid
  have hfun : (fun t : ℝ ↦ β.tristramLevineSignature ↑(z⁻¹ * Circle.exp t)) =
      fun t : ℝ ↦ β.tristramLevineSignature ↑(z * Circle.exp (-t)) := by
    simp_rw [tristramLevineSignature_eq_of_toBraid_eq hw]
    exact TauCeti.KnotTheory.tristramLevineSignature_inv_mul_exp _ z
  rw [tristramLevineLeftLim_def, tristramLevineRightLim_def, hfun]
  simpa only [neg_zero] using
    TauCeti.leftLim_comp_neg (f := fun t : ℝ ↦ β.tristramLevineSignature ↑(z * Circle.exp t)) 0

/-- Circle inversion `z ↦ z⁻¹` converts the counterclockwise limit into the clockwise limit. -/
@[simp] theorem tristramLevineRightLim_inv (β : MarkovBraid) (z : Circle) :
    β.tristramLevineRightLim z⁻¹ = β.tristramLevineLeftLim z := by
  simpa using (tristramLevineLeftLim_inv β z⁻¹).symm

/-- Circle inversion `z ↦ z⁻¹` negates `MarkovBraid.tristramLevineJump`. -/
@[simp] theorem tristramLevineJump_inv (β : MarkovBraid) (z : Circle) :
    β.tristramLevineJump z⁻¹ = -β.tristramLevineJump z := by
  rw [tristramLevineJump_def, tristramLevineJump_def, tristramLevineRightLim_inv,
    tristramLevineLeftLim_inv]; omega

/-- Circle inversion `z ↦ z⁻¹` preserves `MarkovBraid.averagedTristramLevineSignature`. -/
@[simp] theorem averagedTristramLevineSignature_inv (β : MarkovBraid) (z : Circle) :
    β.averagedTristramLevineSignature z⁻¹ = β.averagedTristramLevineSignature z := by
  obtain ⟨w, hw⟩ := toBraid_surjective β.braid
  rw [averagedTristramLevineSignature_eq_of_toBraid_eq hw,
    averagedTristramLevineSignature_eq_of_toBraid_eq hw,
    KnotTheory.averagedTristramLevineSignature_inv]

end MarkovBraid

/-- **Markov invariance of closed-braid Tristram--Levine nullity.** -/
theorem MarkovEquiv.tristramLevineNullity_eq {β γ : MarkovBraid} (h : MarkovEquiv β γ) (ω : ℂ) :
    β.tristramLevineNullity ω = γ.tristramLevineNullity ω := by
  by_cases hω : ω = 1
  · subst hω; simp
  · rcases β with ⟨n, b₁⟩; rcases γ with ⟨m, b₂⟩
    obtain ⟨w₁, rfl, hw₁⟩ := BraidWord.exists_toBraid_eq_and_usesAllLevels b₁
    obtain ⟨w₂, rfl, hw₂⟩ := BraidWord.exists_toBraid_eq_and_usesAllLevels b₂
    rw [MarkovBraid.tristramLevineNullity_mk_of_usesAllLevels hw₁ hω,
      MarkovBraid.tristramLevineNullity_mk_of_usesAllLevels hw₂ hω,
      BraidWord.nullity_seifertMatrix_eq_integral, BraidWord.nullity_seifertMatrix_eq_integral]
    exact (h.sEquivalent_integralSeifertMatrix hw₁ hw₂).tristramLevineNullity_eq hω

/-- **Markov invariance of the clockwise signature limit.** -/
theorem MarkovEquiv.tristramLevineLeftLim_eq {β γ : MarkovBraid} (h : MarkovEquiv β γ)
    (z : Circle) : β.tristramLevineLeftLim z = γ.tristramLevineLeftLim z := by
  simp only [MarkovBraid.tristramLevineLeftLim_def, h.tristramLevineSignature_eq]

/-- **Markov invariance of the counterclockwise signature limit.** -/
theorem MarkovEquiv.tristramLevineRightLim_eq {β γ : MarkovBraid} (h : MarkovEquiv β γ)
    (z : Circle) : β.tristramLevineRightLim z = γ.tristramLevineRightLim z := by
  simp only [MarkovBraid.tristramLevineRightLim_def, h.tristramLevineSignature_eq]

/-- **Markov invariance of the Tristram--Levine signature jump.** -/
theorem MarkovEquiv.tristramLevineJump_eq {β γ : MarkovBraid} (h : MarkovEquiv β γ) (z : Circle) :
    β.tristramLevineJump z = γ.tristramLevineJump z := by
  simp only [MarkovBraid.tristramLevineJump_def, h.tristramLevineRightLim_eq z,
    h.tristramLevineLeftLim_eq z]

/-- **Markov invariance of the averaged Tristram--Levine signature.** -/
theorem MarkovEquiv.averagedTristramLevineSignature_eq {β γ : MarkovBraid} (h : MarkovEquiv β γ)
    (z : Circle) :
    β.averagedTristramLevineSignature z = γ.averagedTristramLevineSignature z := by
  simp only [MarkovBraid.averagedTristramLevineSignature_def, h.tristramLevineLeftLim_eq z,
    h.tristramLevineRightLim_eq z]

namespace MarkovQuotient

open PaperLib.MarkovQuotient
open PaperLib.MarkovBraid (toMarkovQuotient)

/-- Closed-braid Tristram--Levine signature descended to `MarkovQuotient`. -/
noncomputable def tristramLevineSignature (x : MarkovQuotient) (ω : ℂ) : ℤ :=
  Quotient.lift (s := MarkovBraid.markovSetoid) (fun β : MarkovBraid ↦ β.tristramLevineSignature ω)
    (fun _ _ h ↦ MarkovEquiv.tristramLevineSignature_eq h ω) x

/-- Defining equation for `MarkovQuotient.tristramLevineSignature`. -/
theorem tristramLevineSignature_def (x : MarkovQuotient) (ω : ℂ) :
    tristramLevineSignature x ω =
      Quotient.lift (s := MarkovBraid.markovSetoid)
        (fun β : MarkovBraid ↦ β.tristramLevineSignature ω)
        (fun _ _ h ↦ MarkovEquiv.tristramLevineSignature_eq h ω) x := rfl

/-- Evaluation of `MarkovQuotient.tristramLevineSignature` on `toMarkovQuotient β`. -/
@[simp, grind =] theorem tristramLevineSignature_toMarkovQuotient (β : MarkovBraid) (ω : ℂ) :
    tristramLevineSignature (toMarkovQuotient β) ω = β.tristramLevineSignature ω := rfl

/-- Closed-braid Tristram--Levine nullity descended to `MarkovQuotient`. -/
noncomputable def tristramLevineNullity (x : MarkovQuotient) (ω : ℂ) : ℕ :=
  Quotient.lift (s := MarkovBraid.markovSetoid) (fun β : MarkovBraid ↦ β.tristramLevineNullity ω)
    (fun _ _ h ↦ MarkovEquiv.tristramLevineNullity_eq h ω) x

/-- Defining equation for `MarkovQuotient.tristramLevineNullity`. -/
theorem tristramLevineNullity_def (x : MarkovQuotient) (ω : ℂ) :
    tristramLevineNullity x ω =
      Quotient.lift (s := MarkovBraid.markovSetoid)
        (fun β : MarkovBraid ↦ β.tristramLevineNullity ω)
        (fun _ _ h ↦ MarkovEquiv.tristramLevineNullity_eq h ω) x := rfl

/-- Evaluation of `MarkovQuotient.tristramLevineNullity` on `toMarkovQuotient β`. -/
@[simp, grind =] theorem tristramLevineNullity_toMarkovQuotient (β : MarkovBraid) (ω : ℂ) :
    tristramLevineNullity (toMarkovQuotient β) ω = β.tristramLevineNullity ω := rfl

/-- Clockwise one-sided Tristram--Levine signature limit descended to `MarkovQuotient`. -/
noncomputable def tristramLevineLeftLim (x : MarkovQuotient) (z : Circle) : ℤ :=
  Quotient.lift (s := MarkovBraid.markovSetoid) (fun β : MarkovBraid ↦ β.tristramLevineLeftLim z)
    (fun _ _ h ↦ MarkovEquiv.tristramLevineLeftLim_eq h z) x

/-- Defining equation for `MarkovQuotient.tristramLevineLeftLim`. -/
theorem tristramLevineLeftLim_def (x : MarkovQuotient) (z : Circle) :
    tristramLevineLeftLim x z =
      Quotient.lift (s := MarkovBraid.markovSetoid)
        (fun β : MarkovBraid ↦ β.tristramLevineLeftLim z)
        (fun _ _ h ↦ MarkovEquiv.tristramLevineLeftLim_eq h z) x := rfl

/-- Evaluation of `MarkovQuotient.tristramLevineLeftLim` on `toMarkovQuotient β`. -/
@[simp, grind =] theorem tristramLevineLeftLim_toMarkovQuotient (β : MarkovBraid) (z : Circle) :
    tristramLevineLeftLim (toMarkovQuotient β) z = β.tristramLevineLeftLim z := rfl

/-- Counterclockwise one-sided Tristram--Levine signature limit descended to `MarkovQuotient`. -/
noncomputable def tristramLevineRightLim (x : MarkovQuotient) (z : Circle) : ℤ :=
  Quotient.lift (s := MarkovBraid.markovSetoid) (fun β : MarkovBraid ↦ β.tristramLevineRightLim z)
    (fun _ _ h ↦ MarkovEquiv.tristramLevineRightLim_eq h z) x

/-- Defining equation for `MarkovQuotient.tristramLevineRightLim`. -/
theorem tristramLevineRightLim_def (x : MarkovQuotient) (z : Circle) :
    tristramLevineRightLim x z =
      Quotient.lift (s := MarkovBraid.markovSetoid)
        (fun β : MarkovBraid ↦ β.tristramLevineRightLim z)
        (fun _ _ h ↦ MarkovEquiv.tristramLevineRightLim_eq h z) x := rfl

/-- Evaluation of `MarkovQuotient.tristramLevineRightLim` on `toMarkovQuotient β`. -/
@[simp, grind =] theorem tristramLevineRightLim_toMarkovQuotient (β : MarkovBraid) (z : Circle) :
    tristramLevineRightLim (toMarkovQuotient β) z = β.tristramLevineRightLim z := rfl

/-- Closed-braid Tristram--Levine signature jump descended to `MarkovQuotient`. -/
noncomputable def tristramLevineJump (x : MarkovQuotient) (z : Circle) : ℤ :=
  Quotient.lift (s := MarkovBraid.markovSetoid) (fun β : MarkovBraid ↦ β.tristramLevineJump z)
    (fun _ _ h ↦ MarkovEquiv.tristramLevineJump_eq h z) x

/-- Defining equation for `MarkovQuotient.tristramLevineJump`. -/
theorem tristramLevineJump_def (x : MarkovQuotient) (z : Circle) :
    tristramLevineJump x z =
      Quotient.lift (s := MarkovBraid.markovSetoid)
        (fun β : MarkovBraid ↦ β.tristramLevineJump z)
        (fun _ _ h ↦ MarkovEquiv.tristramLevineJump_eq h z) x := rfl

/-- Evaluation of `MarkovQuotient.tristramLevineJump` on `toMarkovQuotient β`. -/
@[simp, grind =] theorem tristramLevineJump_toMarkovQuotient (β : MarkovBraid) (z : Circle) :
    tristramLevineJump (toMarkovQuotient β) z = β.tristramLevineJump z := rfl

/-- Closed-braid averaged Tristram--Levine signature descended to `MarkovQuotient`. -/
noncomputable def averagedTristramLevineSignature (x : MarkovQuotient) (z : Circle) : ℚ :=
  Quotient.lift (s := MarkovBraid.markovSetoid)
    (fun β : MarkovBraid ↦ β.averagedTristramLevineSignature z)
    (fun _ _ h ↦ MarkovEquiv.averagedTristramLevineSignature_eq h z) x

/-- Defining equation for `MarkovQuotient.averagedTristramLevineSignature`. -/
theorem averagedTristramLevineSignature_def (x : MarkovQuotient) (z : Circle) :
    averagedTristramLevineSignature x z =
      Quotient.lift (s := MarkovBraid.markovSetoid)
        (fun β : MarkovBraid ↦ β.averagedTristramLevineSignature z)
        (fun _ _ h ↦ MarkovEquiv.averagedTristramLevineSignature_eq h z) x := rfl

/-- Evaluation of `MarkovQuotient.averagedTristramLevineSignature` on `toMarkovQuotient β`. -/
@[simp, grind =] theorem averagedTristramLevineSignature_toMarkovQuotient (β : MarkovBraid)
    (z : Circle) :
    averagedTristramLevineSignature (toMarkovQuotient β) z =
      β.averagedTristramLevineSignature z :=
  rfl

end MarkovQuotient
end TauCeti
