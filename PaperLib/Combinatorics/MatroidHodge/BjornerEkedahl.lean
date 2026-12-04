module

public import PaperLib.AlgebraicGeometry.Analytification.Projective
public import PaperLib.AlgebraicGeometry.Variety.Basic
public import PaperLib.Combinatorics.MatroidHodge.BinomialShift
public import PaperLib.Combinatorics.MatroidHodge.FreeCoextension
public import PaperLib.Combinatorics.MatroidHodge.OrlikSolomon
public import PaperLib.Combinatorics.MatroidHodge.SchubertVariety
public import PaperLib.Combinatorics.MatroidHodge.Stratification
public import PaperLib.Combinatorics.MatroidHodge.WhitneyPolynomial

import Mathlib.Analysis.Normed.Field.ProperSpace
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic.FinCases
import PaperLib.AlgebraicTopology.Sphere.ProjectiveLine
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.SymmetricBaseChange
import TauCeti.AlgebraicTopology.Cellular.ComplexProjective.Cohomology
import TauCeti.AlgebraicTopology.Cohomology.HomotopyInvariance

/-!
# Cellular Rational Cohomology, Cohomological Lefschetz Modules, and Base Cases

Develops cellular rational cohomology (`HasCellularRationalCohomology`), abstract stratum
Lefschetz modules (`HasStratumLefschetzModule`) and their equivalence with `IsTopHeavyFin`, and
cohomological Hard Lefschetz (`CohomologicalLefschetzModule`) on `TopCat.singularCohomology`.

Proves unconditional base cases under standard Lean axioms for: dense `0`-strata on arbitrary
spaces; complex projective varieties (`IsAlgebraicProjectiveStratification`) in dimension `0` and
`ℙ¹_ℂ`; multiprojective `0`-strata, `ℙ¹(ℂ)`, and rank `≤ 1` matroid Schubert varieties; and
sharpness counterexamples.

## Main declarations

- `PaperLib.AffineStratification.HasCellularRationalCohomology`, `HasStratumLefschetzModule`,
  `hasStratumLefschetzModule_of_isTopHeavyFin`, `hasStratumLefschetzModule_iff_isTopHeavyFin`.
- `PaperLib.CohomologicalLefschetzModule`, `.rationalCohomologyBetti_le`, `.strataCount_le`,
  `.hasStratumLefschetzModule`, `.ofHomeomorph`.
- `PaperLib.IsAlgebraicProjectiveStratification`, `analytificationProjectiveLineHomeomorphOnePoint`,
  `projectivePointStratification`, `projectiveLineStratification`, `PaperLib.Submodule.*`,
  `p1ReindexedStratification`, `p1UnionPointStratification`, `affineLineProdP1Stratification`.
-/

public section

open Set Topology CategoryTheory

namespace PaperLib

/-! ### 1. Cellular Rational Cohomology, Stratum Lefschetz, and Cohomological Lefschetz -/

namespace AffineStratification

section CellularAndStratumLefschetz

universe u v

/-- An `AffineStratification` `S` of formal complex dimension `d` on `X : Type u` has **cellular
rational cohomology** if `H^i(X; ℚ)` is finite-dimensional in every degree `i`, vanishes in all
odd degrees (`b_{2k+1}(X) = 0`), and satisfies `b_{2k}(X) = S.strataCount k`. -/
@[expose]
def HasCellularRationalCohomology {X : Type u} [TopologicalSpace X] {d : ℕ}
    (S : _root_.AffineStratification.{u, v} X d) : Prop :=
  (∀ i : ℕ, Module.Finite (ULift.{u} ℚ) ((TopCat.of X).singularCohomology
      (ModuleCat.of (ULift.{u} ℚ) (ULift.{u} ℚ)) (ULift.{u} ℚ)
      (ModuleCat.of (ULift.{u} ℚ) (ULift.{u} ℚ)) i)) ∧
  (∀ k : ℕ, rationalCohomologyBetti X (2 * k + 1) = 0) ∧
  (∀ k : ℕ, rationalCohomologyBetti X (2 * k) = S.strataCount k)

/-- Definitional unfolding of `PaperLib.AffineStratification.HasCellularRationalCohomology`. -/
theorem hasCellularRationalCohomology_def {X : Type u} [TopologicalSpace X] {d : ℕ}
    (S : _root_.AffineStratification.{u, v} X d) :
    HasCellularRationalCohomology S =
      ((∀ i, Module.Finite (ULift.{u} ℚ) ((TopCat.of X).singularCohomology
          (ModuleCat.of (ULift.{u} ℚ) (ULift.{u} ℚ)) (ULift.{u} ℚ)
          (ModuleCat.of (ULift.{u} ℚ) (ULift.{u} ℚ)) i)) ∧
       (∀ k, rationalCohomologyBetti X (2 * k + 1) = 0) ∧
       (∀ k, rationalCohomologyBetti X (2 * k) = S.strataCount k)) := rfl

/-- Unfolding equivalence for `PaperLib.AffineStratification.HasCellularRationalCohomology`. -/
@[grind =]
theorem hasCellularRationalCohomology_iff {X : Type u} [TopologicalSpace X] {d : ℕ}
    (S : _root_.AffineStratification.{u, v} X d) :
    HasCellularRationalCohomology S ↔
      (∀ i, Module.Finite (ULift.{u} ℚ) ((TopCat.of X).singularCohomology
          (ModuleCat.of (ULift.{u} ℚ) (ULift.{u} ℚ)) (ULift.{u} ℚ)
          (ModuleCat.of (ULift.{u} ℚ) (ULift.{u} ℚ)) i)) ∧
      (∀ k, rationalCohomologyBetti X (2 * k + 1) = 0) ∧
      (∀ k, rationalCohomologyBetti X (2 * k) = S.strataCount k) := Iff.rfl

/-- An `AffineStratification` `S` of formal complex dimension `d` admits an abstract **stratum
Lefschetz module** if `S.StrataSpace k` embeds linearly into a graded real vector space
`⨁_{k=0}^d ℝ^{b_k}` (`b_k = 0` for `k > d`, `b_i = b_{d-i}` for `i ≤ d`) carrying functorial
Hard Lefschetz operators `ℓ_{i,j}` bijective for `j = d - i` (`2i ≤ d`) and preserving stratum
images. This abstract condition purely on `S.StrataSpace k` is linearly equivalent to
`IsTopHeavyFin` on `S.strataCount` (`hasStratumLefschetzModule_iff_isTopHeavyFin`); for genuine
cohomological Hard Lefschetz tied to `TopCat.singularCohomology`, see
`PaperLib.CohomologicalLefschetzModule`. -/
@[expose]
def HasStratumLefschetzModule {X : Type u} [TopologicalSpace X] {d : ℕ}
    (S : _root_.AffineStratification.{u, v} X d) : Prop :=
  ∃ (ihDim : ℕ → ℕ)
    (embed : ∀ k : ℕ, S.StrataSpace k →ₗ[ℝ] (Fin (ihDim k) → ℝ))
    (lefschetz : ∀ i j : ℕ, (Fin (ihDim i) → ℝ) →ₗ[ℝ] (Fin (ihDim j) → ℝ)),
    (∀ k : ℕ, d < k → ihDim k = 0) ∧
    (∀ i : ℕ, i ≤ d → ihDim i = ihDim (d - i)) ∧
    (∀ k : ℕ, Function.Injective (embed k)) ∧
    (∀ i : ℕ, i ≤ d → lefschetz i i = LinearMap.id) ∧
    (∀ i j k : ℕ, i ≤ j → j ≤ k → k ≤ d →
      (lefschetz j k).comp (lefschetz i j) = lefschetz i k) ∧
    (∀ i : ℕ, 2 * i ≤ d → Function.Bijective (lefschetz i (d - i))) ∧
    (∀ i j : ℕ, i ≤ j → j ≤ d →
      LinearMap.range ((lefschetz i j).comp (embed i)) ≤ LinearMap.range (embed j)) ∧
    (∀ i j : ℕ, ¬ (i ≤ j ∧ j ≤ d) → lefschetz i j = 0)

/-- Definitional unfolding of `PaperLib.AffineStratification.HasStratumLefschetzModule`. -/
theorem hasStratumLefschetzModule_def {X : Type u} [TopologicalSpace X] {d : ℕ}
    (S : _root_.AffineStratification.{u, v} X d) :
    HasStratumLefschetzModule S =
      (∃ (ihDim : ℕ → ℕ) (embed : ∀ k : ℕ, S.StrataSpace k →ₗ[ℝ] (Fin (ihDim k) → ℝ))
        (lefschetz : ∀ i j : ℕ, (Fin (ihDim i) → ℝ) →ₗ[ℝ] (Fin (ihDim j) → ℝ)),
        (∀ k, d < k → ihDim k = 0) ∧ (∀ i, i ≤ d → ihDim i = ihDim (d - i)) ∧
        (∀ k, Function.Injective (embed k)) ∧ (∀ i, i ≤ d → lefschetz i i = LinearMap.id) ∧
        (∀ i j k, i ≤ j → j ≤ k → k ≤ d → (lefschetz j k).comp (lefschetz i j) = lefschetz i k) ∧
        (∀ i, 2 * i ≤ d → Function.Bijective (lefschetz i (d - i))) ∧
        (∀ i j, i ≤ j → j ≤ d →
          LinearMap.range ((lefschetz i j).comp (embed i)) ≤ LinearMap.range (embed j)) ∧
        (∀ i j, ¬ (i ≤ j ∧ j ≤ d) → lefschetz i j = 0)) := rfl

/-- Unfolding equivalence for `PaperLib.AffineStratification.HasStratumLefschetzModule`. -/
@[grind =]
theorem hasStratumLefschetzModule_iff {X : Type u} [TopologicalSpace X] {d : ℕ}
    (S : _root_.AffineStratification.{u, v} X d) :
    HasStratumLefschetzModule S ↔
      ∃ (ihDim : ℕ → ℕ) (embed : ∀ k : ℕ, S.StrataSpace k →ₗ[ℝ] (Fin (ihDim k) → ℝ))
        (lefschetz : ∀ i j : ℕ, (Fin (ihDim i) → ℝ) →ₗ[ℝ] (Fin (ihDim j) → ℝ)),
        (∀ k, d < k → ihDim k = 0) ∧ (∀ i, i ≤ d → ihDim i = ihDim (d - i)) ∧
        (∀ k, Function.Injective (embed k)) ∧ (∀ i, i ≤ d → lefschetz i i = LinearMap.id) ∧
        (∀ i j k, i ≤ j → j ≤ k → k ≤ d → (lefschetz j k).comp (lefschetz i j) = lefschetz i k) ∧
        (∀ i, 2 * i ≤ d → Function.Bijective (lefschetz i (d - i))) ∧
        (∀ i j, i ≤ j → j ≤ d →
          LinearMap.range ((lefschetz i j).comp (embed i)) ≤ LinearMap.range (embed j)) ∧
        (∀ i j, ¬ (i ≤ j ∧ j ≤ d) → lefschetz i j = 0) := Iff.rfl

/-- Stratum-count monotonicity from an abstract stratum Lefschetz module:
`S.strataCount i ≤ S.strataCount j` whenever `i ≤ j ≤ d - i`. -/
theorem HasStratumLefschetzModule.strataCount_le {X : Type u} [TopologicalSpace X]
    {d : ℕ} {S : _root_.AffineStratification.{u, v} X d} (hIH : HasStratumLefschetzModule S)
    {i j : ℕ} (hij : i ≤ j) (hjd : j ≤ d - i) :
    S.strataCount i ≤ S.strataCount j := by
  obtain ⟨_, embed, lefschetz, _, _, hinj_emb, _, hcomp_lef, hbij_lef, hrange, _⟩ := hIH
  have hcomp : (lefschetz j (d - i)).comp (lefschetz i j) = lefschetz i (d - i) :=
    hcomp_lef i j (d - i) hij hjd (by omega)
  have hinj_lef : Function.Injective (lefschetz i j) := by
    have hbij : Function.Bijective (lefschetz j (d - i) ∘ lefschetz i j) := by
      rw [← LinearMap.coe_comp, hcomp]; exact hbij_lef i (by omega)
    exact hbij.1.of_comp
  have hinj_comp : Function.Injective ((lefschetz i j).comp (embed i)) :=
    hinj_lef.comp (hinj_emb i)
  have hdim_i : Module.finrank ℝ (LinearMap.range ((lefschetz i j).comp (embed i))) =
      S.strataCount i := by
    rw [← (LinearEquiv.ofInjective _ hinj_comp).finrank_eq, S.finrank_strataSpace i]
  have hdim_j : Module.finrank ℝ (LinearMap.range (embed j)) = S.strataCount j := by
    rw [← (LinearEquiv.ofInjective _ (hinj_emb j)).finrank_eq, S.finrank_strataSpace j]
  rw [← hdim_i, ← hdim_j]; exact Submodule.finrank_mono (hrange i j hij (by omega))

/-- Prefix-sum inequality from an abstract stratum Lefschetz module. -/
theorem HasStratumLefschetzModule.sum_strataCount_le {X : Type u} [TopologicalSpace X]
    {d : ℕ} {S : _root_.AffineStratification.{u, v} X d} (hIH : HasStratumLefschetzModule S)
    {k : ℕ} (hk : 2 * k ≤ d) :
    (∑ q ∈ Finset.range (k + 1), S.strataCount q) ≤
      ∑ q ∈ Finset.range (k + 1), S.strataCount (d - q) :=
  Finset.sum_le_sum fun q hq ↦
    hIH.strataCount_le (by have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hq); omega) le_rfl

/-- Top-heaviness from an abstract stratum Lefschetz module. -/
theorem HasStratumLefschetzModule.isTopHeavyFin_strataCount {X : Type u}
    [TopologicalSpace X] {d : ℕ} {S : _root_.AffineStratification.{u, v} X d}
    (hIH : HasStratumLefschetzModule S) :
    IsTopHeavyFin (fun i : Fin (d + 1) ↦ S.strataCount i.1) :=
  fun _ _ hij hjd ↦ hIH.strataCount_le hij hjd

section ConverseStratumLefschetz

private def slLeftCap (b : ℕ → ℕ) (r : ℕ) : ℕ := if r = 0 then b 0 else b r - b (r - 1)

private def slLayerCap (d : ℕ) (b : ℕ → ℕ) (r : ℕ) : ℕ :=
  if 2 * r ≤ d then slLeftCap b r + (if r = d - r then 0 else b (d - r) - b r) else 0

private lemma slLeftCap_sum_eq {d : ℕ} {b : ℕ → ℕ}
    (htop : ∀ i j, i ≤ j → j ≤ d - i → b i ≤ b j) :
    ∀ k : ℕ, 2 * k ≤ d → (∑ r ∈ Finset.range (k + 1), slLeftCap b r) = b k
  | 0, _ => by simp [slLeftCap]
  | k + 1, hk => by
    have hk_le : b k ≤ b (k + 1) := htop k (k + 1) (Nat.le_succ k) (by omega)
    rw [Finset.sum_range_succ, slLeftCap_sum_eq htop k (by omega)]
    simp only [slLeftCap, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
      Nat.add_sub_cancel]; omega

private def slIdx (d : ℕ) (b : ℕ → ℕ) (k : ℕ) : Type :=
  Σ r : { r : Fin (d + 1) // r.1 ≤ k ∧ k ≤ d - r.1 }, Fin (slLayerCap d b r.1.1)

private noncomputable instance instFintypeSlIdx (d : ℕ) (b : ℕ → ℕ) (k : ℕ) :
    Fintype (slIdx d b k) := by classical exact Sigma.instFintype

private def slSelPred (d : ℕ) (b : ℕ → ℕ) (k : ℕ) (q : slIdx d b k) : Prop :=
  (d < 2 * k ∧ q.1.1.1 = d - k) ∨ q.2.1 < slLeftCap b q.1.1.1

private lemma slIdx_symm_iff (d : ℕ) {i : ℕ} (hi : i ≤ d) (r : Fin (d + 1)) :
    (r.1 ≤ i ∧ i ≤ d - r.1) ↔ (r.1 ≤ d - i ∧ d - i ≤ d - r.1) := by
  have := Nat.le_of_lt_succ r.2; omega

private def slIdxSymmEquiv (d : ℕ) (b : ℕ → ℕ) {i : ℕ} (hi : i ≤ d) :
    slIdx d b i ≃ slIdx d b (d - i) where
  toFun q := ⟨⟨q.1.1, (slIdx_symm_iff d hi q.1.1).mp q.1.2⟩, q.2⟩
  invFun q := ⟨⟨q.1.1, (slIdx_symm_iff d hi q.1.1).mpr q.1.2⟩, q.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

private lemma card_slSelPred_eq {d : ℕ} {b : ℕ → ℕ}
    (htop : ∀ i j, i ≤ j → j ≤ d - i → b i ≤ b j) {k : ℕ} (hk : k ≤ d)
    [DecidablePred (slSelPred d b k)] :
    Fintype.card { q : slIdx d b k // slSelPred d b k q } = b k := by
  classical
  let cap (r : ℕ) : ℕ := if d < 2 * k ∧ r = d - k then slLayerCap d b r else slLeftCap b r
  have hcap_le : ∀ r : { r : Fin (d + 1) // r.1 ≤ k ∧ k ≤ d - r.1 },
      cap r.1.1 ≤ slLayerCap d b r.1.1 := fun r ↦ by
    have h2 : 2 * r.1.1 ≤ d := by have := r.2.1; have := r.2.2; omega
    dsimp only [cap]; split_ifs
    · exact le_rfl
    · simp only [slLayerCap, h2, ↓reduceIte]; exact Nat.le_add_right _ _
  let eqv : { q : slIdx d b k // slSelPred d b k q } ≃
      Σ r : { r : Fin (d + 1) // r.1 ≤ k ∧ k ≤ d - r.1 }, Fin (cap r.1.1) :=
    ⟨fun q ↦ ⟨q.1.1, ⟨q.1.2.1, by
        dsimp only [cap]; split_ifs with h <;> [exact q.1.2.2; exact q.2.resolve_left h]⟩⟩,
      fun p ↦ ⟨⟨p.1, ⟨p.2.1, lt_of_lt_of_le p.2.2 (hcap_le p.1)⟩⟩, by
        by_cases h : d < 2 * k ∧ p.1.1.1 = d - k
        · exact Or.inl h
        · exact Or.inr (by simpa [cap, h] using p.2.2)⟩,
      fun _ ↦ Subtype.ext (Sigma.ext rfl (heq_of_eq (Fin.ext rfl))),
      fun _ ↦ Sigma.ext rfl (heq_of_eq (Fin.ext rfl))⟩
  rw [Fintype.card_congr eqv, Fintype.card_sigma]
  let idxEquiv : { r : Fin (d + 1) // r.1 ≤ k ∧ k ≤ d - r.1 } ≃ Fin (min k (d - k) + 1) :=
    ⟨fun r ↦ ⟨r.1.1, Nat.lt_succ_of_le (le_min r.2.1 (by have := r.2.2; omega))⟩,
      fun r ↦
        have h1 : r.1 ≤ k := (le_min_iff.mp (Nat.lt_succ_iff.mp r.2)).1
        have h2 : r.1 ≤ d - k := (le_min_iff.mp (Nat.lt_succ_iff.mp r.2)).2
        ⟨⟨r.1, Nat.lt_succ_of_le (h2.trans (Nat.sub_le d k))⟩, h1,
          by change k ≤ d - r.1; omega⟩,
      fun _ ↦ Subtype.ext (Fin.ext rfl), fun _ ↦ Fin.ext rfl⟩
  have hsum : (∑ r : { r : Fin (d + 1) // r.1 ≤ k ∧ k ≤ d - r.1 },
      Fintype.card (Fin (cap r.1.1))) = ∑ r ∈ Finset.range (min k (d - k) + 1), cap r := by
    simp only [Fintype.card_fin]
    have h1 := Fintype.sum_equiv idxEquiv (fun r ↦ cap r.1.1) (fun j ↦ cap j.1) (fun _ ↦ rfl)
    rw [h1, Finset.sum_fin_eq_sum_range]
    exact Finset.sum_congr rfl fun j hj ↦ by simp [Finset.mem_range.mp hj]
  rw [hsum]
  by_cases hlt : d < 2 * k
  · have hlayer : slLayerCap d b (d - k) = slLeftCap b (d - k) + (b k - b (d - k)) := by
      simp [slLayerCap, show 2 * (d - k) ≤ d by omega, show d - (d - k) = k by omega,
        show d - k ≠ k by omega]
    have hsum_range : (∑ r ∈ Finset.range (d - k + 1), cap r) =
        (∑ r ∈ Finset.range (d - k + 1), slLeftCap b r) + (b k - b (d - k)) := by
      rw [Finset.sum_range_succ, Finset.sum_range_succ, add_assoc]; congr 1
      · exact Finset.sum_congr rfl fun r hr ↦ by simp [cap, (Finset.mem_range.mp hr).ne]
      · simp [cap, hlt, hlayer]
    have hble : b (d - k) ≤ b k := htop (d - k) k (by omega) (by omega)
    rw [min_eq_right (by omega), hsum_range, slLeftCap_sum_eq htop (d - k) (by omega)]; omega
  · have hcongr : (∑ r ∈ Finset.range (k + 1), cap r) = ∑ r ∈ Finset.range (k + 1), slLeftCap b r :=
      Finset.sum_congr rfl fun r _ ↦ by simp [cap, hlt]
    rw [min_eq_left (by omega), hcongr, slLeftCap_sum_eq htop k (by omega)]

private noncomputable def slLefschetzCore (d : ℕ) (b : ℕ → ℕ) (i j : ℕ) :
    (slIdx d b i → ℝ) →ₗ[ℝ] (slIdx d b j → ℝ) :=
  if _ : i ≤ j ∧ j ≤ d then
    { toFun := fun f q ↦
        if hqi : q.1.1.1 ≤ i ∧ i ≤ d - q.1.1.1 then f ⟨⟨q.1.1, hqi⟩, q.2⟩ else 0
      map_add' := fun _ _ ↦ funext fun q ↦ by
        by_cases hq : q.1.1.1 ≤ i ∧ i ≤ d - q.1.1.1 <;> [(simp [hq]; rfl); simp [hq]]
      map_smul' := fun _ _ ↦ funext fun q ↦ by
        by_cases hq : q.1.1.1 ≤ i ∧ i ≤ d - q.1.1.1 <;> [(simp [hq]; rfl); simp [hq]] }
  else 0

/-- Converse to `HasStratumLefschetzModule.isTopHeavyFin_strataCount`: top-heaviness of
`S.strataCount` implies `HasStratumLefschetzModule S`. -/
theorem hasStratumLefschetzModule_of_isTopHeavyFin {X : Type u} [TopologicalSpace X] {d : ℕ}
    (S : _root_.AffineStratification.{u, v} X d)
    (htop : IsTopHeavyFin (fun i : Fin (d + 1) ↦ S.strataCount i.1)) :
    HasStratumLefschetzModule S := by
  classical
  let _ : Fintype S.Index := Fintype.ofFinite S.Index
  let b : ℕ → ℕ := S.strataCount
  have htop_nat : ∀ i j : ℕ, i ≤ j → j ≤ d - i → b i ≤ b j := fun i j hij hjd ↦ htop i j hij hjd
  let ihDim (k : ℕ) : ℕ := Fintype.card (slIdx d b k)
  let φ (k : ℕ) : (slIdx d b k → ℝ) ≃ₗ[ℝ] (Fin (ihDim k) → ℝ) :=
    LinearEquiv.funCongrLeft ℝ ℝ (Fintype.equivFin (slIdx d b k)).symm
  let equivOfLe (k : ℕ) (hk : k ≤ d) : S.strataOfDim k ≃ { q : slIdx d b k // slSelPred d b k q } :=
    Fintype.equivOfCardEq <| by
      rw [card_slSelPred_eq htop_nat hk]
      change Fintype.card (S.strataOfDim k) = S.strataCount k
      rw [S.strataCount_def, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
  let embedCore (k : ℕ) : S.StrataSpace k →ₗ[ℝ] (slIdx d b k → ℝ) :=
    if hk : k ≤ d then
      { toFun := fun f q ↦ if hq : slSelPred d b k q then f ((equivOfLe k hk).symm ⟨q, hq⟩) else 0
        map_add' := fun _ _ ↦ funext fun q ↦ by by_cases hq : slSelPred d b k q <;> simp [hq]
        map_smul' := fun _ _ ↦ funext fun q ↦ by by_cases hq : slSelPred d b k q <;> simp [hq] }
    else 0
  have hinj_core : ∀ k : ℕ, Function.Injective (embedCore k) := fun k f g hfg ↦ by
    by_cases hk : k ≤ d
    · ext α; simpa [embedCore, hk, (equivOfLe k hk α).2] using congr_fun hfg (equivOfLe k hk α).1
    · ext ⟨α, hα⟩; rw [_root_.AffineStratification.mem_strataOfDim] at hα
      have := S.stratDim_le α; omega
  have hrange_core : ∀ k : ℕ, ∀ f : slIdx d b k → ℝ,
      f ∈ LinearMap.range (embedCore k) ↔ ∀ q : slIdx d b k, ¬ slSelPred d b k q → f q = 0 :=
    fun k f ↦ by
      by_cases hk : k ≤ d
      · refine ⟨fun ⟨_, h⟩ q hq ↦ by subst h; simp [embedCore, hk, hq],
          fun hf ↦ ⟨fun α ↦ f (equivOfLe k hk α).1, funext fun q ↦ ?_⟩⟩
        by_cases hq : slSelPred d b k q <;> simp [embedCore, hk, hq, hf]
      · refine ⟨fun ⟨_, h⟩ _ _ ↦ by subst h; simp [embedCore, hk],
          fun _ ↦ ⟨0, funext fun q ↦ ?_⟩⟩; have := q.1.2.1; have := q.1.2.2; omega
  let embed (k : ℕ) : S.StrataSpace k →ₗ[ℝ] (Fin (ihDim k) → ℝ) :=
    (φ k).toLinearMap.comp (embedCore k)
  let lefschetz (i j : ℕ) : (Fin (ihDim i) → ℝ) →ₗ[ℝ] (Fin (ihDim j) → ℝ) :=
    ((φ j).toLinearMap.comp (slLefschetzCore d b i j)).comp (φ i).symm.toLinearMap
  refine ⟨ihDim, embed, lefschetz, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k hk
    have : IsEmpty (slIdx d b k) := ⟨fun q ↦ by have := q.1.2.1; have := q.1.2.2; omega⟩
    exact Fintype.card_eq_zero
  · exact fun i hi ↦ Fintype.card_congr (slIdxSymmEquiv d b hi)
  · exact fun k ↦ (φ k).injective.comp (hinj_core k)
  · intro i hi
    have : slLefschetzCore d b i i = LinearMap.id := LinearMap.ext fun f ↦ funext fun p ↦ by
      simp [slLefschetzCore, hi, p.1.2.1, p.1.2.2]; rfl
    simp [lefschetz, this]
  · intro i j k hij hjk hkd
    have hcomp : (slLefschetzCore d b j k).comp (slLefschetzCore d b i j) =
        slLefschetzCore d b i k := LinearMap.ext fun f ↦ funext fun p ↦ by
      have hp1 := p.1.2.1; have hp2 := p.1.2.2; have hpd := Nat.le_of_lt_succ p.1.1.2
      simp only [LinearMap.comp_apply, slLefschetzCore, hij, hjk, hkd, hij.trans hjk,
        hjk.trans hkd, and_self, ↓reduceDIte, LinearMap.coe_mk, AddHom.coe_mk]
      by_cases hqi : p.1.1.1 ≤ i ∧ i ≤ d - p.1.1.1
      · have hqj : p.1.1.1 ≤ j ∧ j ≤ d - p.1.1.1 := ⟨hqi.1.trans hij, by omega⟩; simp [hqi, hqj]
      · by_cases hqj : p.1.1.1 ≤ j ∧ j ≤ d - p.1.1.1 <;> simp [hqi, hqj]
    refine LinearMap.ext fun v ↦ congrArg (φ k) ?_
    change (slLefschetzCore d b j k) ((φ j).symm ((φ j) ((slLefschetzCore d b i j)
      ((φ i).symm v)))) = (slLefschetzCore d b i k) ((φ i).symm v)
    rw [(φ j).symm_apply_apply, ← LinearMap.comp_apply, hcomp]
  · intro i hi
    let eqv := (slIdxSymmEquiv d b (show i ≤ d by omega)).symm
    have hbij_core : Function.Bijective (slLefschetzCore d b i (d - i)) := by
      have hfun : (slLefschetzCore d b i (d - i) :
            (slIdx d b i → ℝ) → (slIdx d b (d - i) → ℝ)) = fun f q ↦ f (eqv q) := by
        funext f q
        have hqi : q.1.1.1 ≤ i ∧ i ≤ d - q.1.1.1 := (slIdx_symm_iff d (by omega) q.1.1).mpr q.1.2
        simp [slLefschetzCore, show i ≤ d - i by omega, Nat.sub_le d i, hqi, eqv, slIdxSymmEquiv]
        rfl
      rw [hfun]; exact (eqv.arrowCongr (Equiv.refl ℝ)).symm.bijective
    exact (φ (d - i)).bijective.comp (hbij_core.comp (φ i).symm.bijective)
  · intro i j hij hjd; rintro _ ⟨x, rfl⟩
    have hmem : slLefschetzCore d b i j (embedCore i x) ∈ LinearMap.range (embedCore j) := by
      rw [hrange_core j]; intro q hq
      simp only [slLefschetzCore, hij, hjd, and_self, ↓reduceDIte, LinearMap.coe_mk, AddHom.coe_mk]
      split_ifs with hqi
      · refine (hrange_core i (embedCore i x)).mp ⟨x, rfl⟩ ⟨⟨q.1.1, hqi⟩, q.2⟩ fun hsel ↦ hq ?_
        rcases eq_or_lt_of_le hij with rfl | hij_lt
        · exact hsel
        · rcases hsel with ⟨_, heq⟩ | hlt
          · dsimp only at heq; have := q.1.2.2; have := hqi.1; have := hqi.2; omega
          · exact Or.inr hlt
      · rfl
    obtain ⟨z, hz⟩ := hmem; exact ⟨z, by simp [embed, lefschetz, hz]⟩
  · intro i j hnot
    have : slLefschetzCore d b i j = 0 := by simp [slLefschetzCore, hnot]
    simp [lefschetz, this]

/-- Equivalence between `HasStratumLefschetzModule S` and top-heaviness of `S.strataCount`. -/
theorem hasStratumLefschetzModule_iff_isTopHeavyFin {X : Type u} [TopologicalSpace X] {d : ℕ}
    (S : _root_.AffineStratification.{u, v} X d) :
    HasStratumLefschetzModule S ↔ IsTopHeavyFin (fun i : Fin (d + 1) ↦ S.strataCount i.1) :=
  ⟨HasStratumLefschetzModule.isTopHeavyFin_strataCount,
    hasStratumLefschetzModule_of_isTopHeavyFin S⟩

end ConverseStratumLefschetz
end CellularAndStratumLefschetz
end AffineStratification

section CohomologicalLefschetz

universe u v w

/-- A **cohomological Hard Lefschetz module** over `X : Type u` in complex dimension `d` couples a
graded `ULift.{u} ℚ`-module family `ihSpace k` directly to even rational singular cohomology
`(TopCat.of X).singularCohomology ... (2 * k)` via injective linear embeddings `embed k` and
functorial Hard Lefschetz operators `lefschetz i j`. -/
structure CohomologicalLefschetzModule (X : Type u) [TopologicalSpace X] (d : ℕ) where
  /-- Graded intersection-cohomology target spaces `IH^{2k}(X; ℚ)`. -/
  ihSpace : ℕ → ModuleCat.{w} (ULift.{u} ℚ)
  /-- Finite-dimensionality of `ihSpace k` over `ULift.{u} ℚ`. -/
  finite : ∀ k : ℕ, Module.Finite (ULift.{u} ℚ) (ihSpace k)
  /-- Vanishing above formal complex dimension `d`. -/
  vanish_gt : ∀ k : ℕ, d < k → Subsingleton (ihSpace k)
  /-- Poincaré duality symmetry `dim IH^{2i}(X; ℚ) = dim IH^{2(d-i)}(X; ℚ)` for `i ≤ d`. -/
  poincare_duality : ∀ i : ℕ, i ≤ d →
    Module.finrank (ULift.{u} ℚ) (ihSpace i) = Module.finrank (ULift.{u} ℚ) (ihSpace (d - i))
  /-- Canonical linear injection `H^{2k}(X; ℚ) ↪ IH^{2k}(X; ℚ)`. -/
  embed : ∀ k : ℕ, ((TopCat.of X).singularCohomology (ModuleCat.of (ULift.{u} ℚ) (ULift.{u} ℚ))
      (ULift.{u} ℚ) (ModuleCat.of (ULift.{u} ℚ) (ULift.{u} ℚ)) (2 * k)) →ₗ[ULift.{u} ℚ] ihSpace k
  /-- Injectivity of `embed k` in every even degree `2 * k`. -/
  injective_embed : ∀ k : ℕ, Function.Injective (embed k)
  /-- Graded Hard Lefschetz operators `ℓ_{i,j} : IH^{2i}(X; ℚ) → IH^{2j}(X; ℚ)`. -/
  lefschetz : ∀ i j : ℕ, ihSpace i →ₗ[ULift.{u} ℚ] ihSpace j
  /-- Identity at `i = j ≤ d`. -/
  lefschetz_self : ∀ i : ℕ, i ≤ d → lefschetz i i = LinearMap.id
  /-- Multiplicative composition `ℓ_{j,k} ∘ ℓ_{i,j} = ℓ_{i,k}` for `0 ≤ i ≤ j ≤ k ≤ d`. -/
  lefschetz_comp : ∀ i j k : ℕ, i ≤ j → j ≤ k → k ≤ d →
    (lefschetz j k).comp (lefschetz i j) = lefschetz i k
  /-- Hard Lefschetz isomorphism: `ℓ_{i, d - i}` is bijective for `2 * i ≤ d`. -/
  bijective_lefschetz : ∀ i : ℕ, 2 * i ≤ d → Function.Bijective (lefschetz i (d - i))
  /-- Compatibility with `H^{2*}(X; ℚ) ↪ IH^{2*}(X; ℚ)`: `ℓ_{i,j}(im embed_i) ≤ im embed_j`. -/
  range_comp_le : ∀ i j : ℕ, i ≤ j → j ≤ d →
    LinearMap.range ((lefschetz i j).comp (embed i)) ≤ LinearMap.range (embed j)
  /-- Vanishing of `lefschetz i j` outside `0 ≤ i ≤ j ≤ d`. -/
  lefschetz_eq_zero_of_not_le : ∀ i j : ℕ, ¬ (i ≤ j ∧ j ≤ d) → lefschetz i j = 0

namespace CohomologicalLefschetzModule

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] {d : ℕ}

/-- Even rational cohomology `H^{2k}(X; ℚ)` is finite-dimensional. -/
theorem finite_evenCohomology (M : CohomologicalLefschetzModule.{u, w} X d) (k : ℕ) :
    Module.Finite (ULift.{u} ℚ) ((TopCat.of X).singularCohomology
      (ModuleCat.of (ULift.{u} ℚ) (ULift.{u} ℚ)) (ULift.{u} ℚ)
      (ModuleCat.of (ULift.{u} ℚ) (ULift.{u} ℚ)) (2 * k)) :=
  have _ := M.finite k
  Module.Finite.equiv (LinearEquiv.ofInjective (M.embed k) (M.injective_embed k)).symm

/-- Above formal dimension `d`, even rational Betti numbers vanish. -/
theorem rationalCohomologyBetti_eq_zero_of_gt (M : CohomologicalLefschetzModule.{u, w} X d)
    {k : ℕ} (hk : d < k) : rationalCohomologyBetti X (2 * k) = 0 := by
  have _ := M.vanish_gt k hk
  have _ : Subsingleton ((TopCat.of X).singularCohomology
      (ModuleCat.of (ULift.{u} ℚ) (ULift.{u} ℚ)) (ULift.{u} ℚ)
      (ModuleCat.of (ULift.{u} ℚ) (ULift.{u} ℚ)) (2 * k)) := (M.injective_embed k).subsingleton
  rw [rationalCohomologyBetti_def]; exact Module.finrank_zero_of_subsingleton

/-- **Weber–Björner–Ekedahl Cohomological Betti Inequality**: `b_{2i}(X) ≤ b_{2j}(X)` for
`i ≤ j ≤ d - i`. -/
theorem rationalCohomologyBetti_le (M : CohomologicalLefschetzModule.{u, w} X d)
    {i j : ℕ} (hij : i ≤ j) (hjd : j ≤ d - i) :
    rationalCohomologyBetti X (2 * i) ≤ rationalCohomologyBetti X (2 * j) := by
  have hcomp := M.lefschetz_comp i j (d - i) hij hjd (by omega)
  have hinj_lef : Function.Injective (M.lefschetz i j) :=
    (show Function.Bijective (M.lefschetz j (d - i) ∘ M.lefschetz i j) by
      rw [← LinearMap.coe_comp, hcomp]; exact M.bijective_lefschetz i (by omega)).1.of_comp
  have hinj_comp : Function.Injective ((M.lefschetz i j).comp (M.embed i)) :=
    hinj_lef.comp (M.injective_embed i)
  have hdim_i :
      Module.finrank (ULift.{u} ℚ) (LinearMap.range ((M.lefschetz i j).comp (M.embed i))) =
        rationalCohomologyBetti X (2 * i) := by
    rw [← (LinearEquiv.ofInjective _ hinj_comp).finrank_eq, rationalCohomologyBetti_def]
  have hdim_j : Module.finrank (ULift.{u} ℚ) (LinearMap.range (M.embed j)) =
      rationalCohomologyBetti X (2 * j) := by
    rw [← (LinearEquiv.ofInjective _ (M.injective_embed j)).finrank_eq, rationalCohomologyBetti_def]
  have _ := M.finite j; rw [← hdim_i, ← hdim_j]
  exact Submodule.finrank_mono (M.range_comp_le i j hij (by omega))

/-- Prefix-sum dominance for even rational Betti numbers under `CohomologicalLefschetzModule`. -/
theorem sum_rationalCohomologyBetti_le (M : CohomologicalLefschetzModule.{u, w} X d)
    {k : ℕ} (hk : 2 * k ≤ d) :
    (∑ q ∈ Finset.range (k + 1), rationalCohomologyBetti X (2 * q)) ≤
      ∑ q ∈ Finset.range (k + 1), rationalCohomologyBetti X (2 * (d - q)) :=
  Finset.sum_le_sum fun q hq ↦ M.rationalCohomologyBetti_le
    (by have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hq); omega) le_rfl

/-- Top-heaviness of even rational Betti numbers under `CohomologicalLefschetzModule`. -/
theorem isTopHeavyFin_rationalCohomologyBetti (M : CohomologicalLefschetzModule.{u, w} X d) :
    IsTopHeavyFin (fun i : Fin (d + 1) ↦ rationalCohomologyBetti X (2 * i.1)) :=
  fun _ _ hij hjd ↦ M.rationalCohomologyBetti_le hij hjd

/-- Stratum-count inequalities from `CohomologicalLefschetzModule` + cellular cohomology. -/
theorem strataCount_le (M : CohomologicalLefschetzModule.{u, w} X d)
    {S : _root_.AffineStratification.{u, v} X d}
    (hcell : AffineStratification.HasCellularRationalCohomology S)
    {i j : ℕ} (hij : i ≤ j) (hjd : j ≤ d - i) : S.strataCount i ≤ S.strataCount j := by
  rw [← hcell.2.2 i, ← hcell.2.2 j]; exact M.rationalCohomologyBetti_le hij hjd

/-- Prefix-sum dominance for `S.strataCount` from `CohomologicalLefschetzModule`. -/
theorem sum_strataCount_le (M : CohomologicalLefschetzModule.{u, w} X d)
    {S : _root_.AffineStratification.{u, v} X d}
    (hcell : AffineStratification.HasCellularRationalCohomology S) {k : ℕ} (hk : 2 * k ≤ d) :
    (∑ q ∈ Finset.range (k + 1), S.strataCount q) ≤
      ∑ q ∈ Finset.range (k + 1), S.strataCount (d - q) :=
  Finset.sum_le_sum fun q hq ↦ M.strataCount_le hcell
    (by have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hq); omega) le_rfl

/-- Top-heaviness of `S.strataCount` from `CohomologicalLefschetzModule`. -/
theorem isTopHeavyFin_strataCount (M : CohomologicalLefschetzModule.{u, w} X d)
    {S : _root_.AffineStratification.{u, v} X d}
    (hcell : AffineStratification.HasCellularRationalCohomology S) :
    IsTopHeavyFin (fun i : Fin (d + 1) ↦ S.strataCount i.1) :=
  fun _ _ hij hjd ↦ M.strataCount_le hcell hij hjd

/-- Any cellular-cohomology stratification on a space with `CohomologicalLefschetzModule`
admits `AffineStratification.HasStratumLefschetzModule`. -/
theorem hasStratumLefschetzModule (M : CohomologicalLefschetzModule.{u, w} X d)
    {S : _root_.AffineStratification.{u, v} X d}
    (hcell : AffineStratification.HasCellularRationalCohomology S) :
    AffineStratification.HasStratumLefschetzModule S :=
  AffineStratification.hasStratumLefschetzModule_of_isTopHeavyFin S
    (M.isTopHeavyFin_strataCount hcell)

private noncomputable def homeomorphCohomologyLinearEquiv (e : X ≃ₜ Y) (n : ℕ) :
    ((TopCat.of X).singularCohomology
        (ModuleCat.of (ULift.{u} ℚ) (ULift.{u} ℚ)) (ULift.{u} ℚ)
        (ModuleCat.of (ULift.{u} ℚ) (ULift.{u} ℚ)) n) ≃ₗ[ULift.{u} ℚ]
      ((TopCat.of Y).singularCohomology
        (ModuleCat.of (ULift.{u} ℚ) (ULift.{u} ℚ)) (ULift.{u} ℚ)
        (ModuleCat.of (ULift.{u} ℚ) (ULift.{u} ℚ)) n) :=
  have _ := e.toHomotopyEquiv.isIso_singularCohomologyMap
    (ModuleCat.of (ULift.{u} ℚ) (ULift.{u} ℚ)) (ULift.{u} ℚ)
    (ModuleCat.of (ULift.{u} ℚ) (ULift.{u} ℚ)) n
  (asIso (TopCat.singularCohomologyMap
    (R := ModuleCat.of (ULift.{u} ℚ) (ULift.{u} ℚ)) (k := ULift.{u} ℚ)
    (M := ModuleCat.of (ULift.{u} ℚ) (ULift.{u} ℚ))
    (TopCat.ofHom e.toHomotopyEquiv.toFun) n)).symm.toLinearEquiv

/-- Topological transport of a `CohomologicalLefschetzModule` along a homeomorphism `X ≃ₜ Y`. -/
noncomputable def ofHomeomorph (e : X ≃ₜ Y) (M : CohomologicalLefschetzModule.{u, w} Y d) :
    CohomologicalLefschetzModule.{u, w} X d where
  ihSpace := M.ihSpace; finite := M.finite; vanish_gt := M.vanish_gt
  poincare_duality := M.poincare_duality
  embed k := (M.embed k).comp (homeomorphCohomologyLinearEquiv e (2 * k)).toLinearMap
  injective_embed k :=
    (M.injective_embed k).comp (homeomorphCohomologyLinearEquiv e (2 * k)).injective
  lefschetz := M.lefschetz; lefschetz_self := M.lefschetz_self
  lefschetz_comp := M.lefschetz_comp; bijective_lefschetz := M.bijective_lefschetz
  range_comp_le i j hij hjd := by
    rintro _ ⟨x, rfl⟩
    obtain ⟨y, hy⟩ := M.range_comp_le i j hij hjd
      ⟨homeomorphCohomologyLinearEquiv e (2 * i) x, rfl⟩
    exact ⟨(homeomorphCohomologyLinearEquiv e (2 * j)).symm y, by simpa using hy⟩
  lefschetz_eq_zero_of_not_le := M.lefschetz_eq_zero_of_not_le

end CohomologicalLefschetzModule
end CohomologicalLefschetz

/-! ### 2. General Complex Projective Stratifications and Low-Dimensional Base Cases -/

section ProjectiveAndDenseBaseCases

open AlgebraicGeometry

universe u v

/-- An `AffineStratification` `S` on `X.Analytification ℂ` is **algebraic projective** of
formal dimension `d` if `X` is a projective variety over `ℂ`, `S` has a dense `d`-stratum, and
each stratum closure is a `toScheme`-preimage of a Zariski-closed subset of `X`. -/
@[expose]
def IsAlgebraicProjectiveStratification (X : Scheme.{0}) [X.Over (Spec (.of ℂ))] (d : ℕ)
    (S : _root_.AffineStratification.{0, v} (X.Analytification ℂ) d) : Prop :=
  X.IsVarietyOver ℂ ∧ Scheme.IsProjectiveOver ℂ (X := X) ∧
  (∃ α₀ : S.Index, S.stratDim α₀ = d ∧ closure (S.strata α₀) = Set.univ) ∧
  (∀ α : S.Index, ∃ Z : Set X, IsClosed Z ∧
    closure (S.strata α) = Scheme.Analytification.toScheme ⁻¹' Z)

/-- Definitional unfolding of `PaperLib.IsAlgebraicProjectiveStratification`. -/
theorem isAlgebraicProjectiveStratification_def (X : Scheme.{0}) [X.Over (Spec (.of ℂ))]
    (d : ℕ) (S : _root_.AffineStratification.{0, v} (X.Analytification ℂ) d) :
    IsAlgebraicProjectiveStratification X d S =
      (X.IsVarietyOver ℂ ∧ Scheme.IsProjectiveOver ℂ (X := X) ∧
       (∃ α₀ : S.Index, S.stratDim α₀ = d ∧ closure (S.strata α₀) = Set.univ) ∧
       (∀ α : S.Index, ∃ Z : Set X, IsClosed Z ∧
         closure (S.strata α) = Scheme.Analytification.toScheme ⁻¹' Z)) := rfl

/-- Logical characterization of `PaperLib.IsAlgebraicProjectiveStratification`. -/
@[grind =]
theorem isAlgebraicProjectiveStratification_iff (X : Scheme.{0}) [X.Over (Spec (.of ℂ))]
    (d : ℕ) (S : _root_.AffineStratification.{0, v} (X.Analytification ℂ) d) :
    IsAlgebraicProjectiveStratification X d S ↔
      X.IsVarietyOver ℂ ∧ Scheme.IsProjectiveOver ℂ (X := X) ∧
      (∃ α₀ : S.Index, S.stratDim α₀ = d ∧ closure (S.strata α₀) = Set.univ) ∧
      (∀ α : S.Index, ∃ Z : Set X, IsClosed Z ∧
        closure (S.strata α) = Scheme.Analytification.toScheme ⁻¹' Z) := Iff.rfl

namespace IsAlgebraicProjectiveStratification

variable {X : Scheme.{0}} [X.Over (Spec (.of ℂ))] {d : ℕ}
  {S : _root_.AffineStratification.{0, v} (X.Analytification ℂ) d}

/-- `X` is a complex variety from `IsAlgebraicProjectiveStratification`. -/
theorem isVarietyOver (h : IsAlgebraicProjectiveStratification X d S) : X.IsVarietyOver ℂ := h.1

/-- `X` is projective over `ℂ` from `IsAlgebraicProjectiveStratification`. -/
theorem isProjectiveOver (h : IsAlgebraicProjectiveStratification X d S) :
    Scheme.IsProjectiveOver ℂ (X := X) := h.2.1

/-- Existence of a dense top-dimensional stratum from `IsAlgebraicProjectiveStratification`. -/
theorem exists_dense_top_stratum (h : IsAlgebraicProjectiveStratification X d S) :
    ∃ α₀ : S.Index, S.stratDim α₀ = d ∧ closure (S.strata α₀) = Set.univ := h.2.2.1

/-- Existence and uniqueness of the dense top-dimensional stratum. -/
theorem exists_unique_top_stratum (h : IsAlgebraicProjectiveStratification X d S) :
    ∃! α₀ : S.Index, S.stratDim α₀ = d ∧ closure (S.strata α₀) = Set.univ :=
  have _ := h.isProjectiveOver
  have _ : T2Space (X.Analytification ℂ) := Scheme.Analytification.t2Space_of_isProjectiveOver
  let ⟨α₀, hdim, hcl⟩ := h.exists_dense_top_stratum
  ⟨α₀, ⟨hdim, hcl⟩, fun _ ⟨_, hβ⟩ ↦ S.eq_of_closure_eq_univ hβ hcl⟩

/-- Zariski-closedness in `X` of each stratum closure's defining locus. -/
theorem exists_zariskiClosed_closure (h : IsAlgebraicProjectiveStratification X d S)
    (α : S.Index) :
    ∃ Z : Set X, IsClosed Z ∧ closure (S.strata α) = Scheme.Analytification.toScheme ⁻¹' Z :=
  h.2.2.2 α

end IsAlgebraicProjectiveStratification

private lemma dim_zero_unique_point_and_index_of_dense {X : Type u} [TopologicalSpace X]
    (S : _root_.AffineStratification.{u, v} X 0)
    (hdense : ∃ α₀ : S.Index, S.stratDim α₀ = 0 ∧ closure (S.strata α₀) = Set.univ) :
    ∃ (x₀ : X) (α₀ : S.Index),
      S.stratDim α₀ = 0 ∧ (∀ x : X, x = x₀) ∧ (∀ α : S.Index, α = α₀) := by
  obtain ⟨α₀, hα₀_dim, hα₀_cl⟩ := hdense; obtain ⟨e⟩ := S.homeomorph_affine α₀
  have hsub_cell : Subsingleton (Fin (S.stratDim α₀) → ℂ) :=
    ⟨fun _ _ ↦ funext fun i ↦ Fin.elim0 (hα₀_dim ▸ i)⟩
  let x₀ : X := (e.symm 0).1
  have hstrat_eq : S.strata α₀ = {x₀} := by
    ext x; refine ⟨fun hx ↦ ?_, fun hx ↦ mem_singleton_iff.mp hx ▸ (e.symm 0).2⟩
    exact mem_singleton_iff.mpr
      (congrArg Subtype.val (e.injective (hsub_cell.elim (e ⟨x, hx⟩) (e (e.symm 0)))))
  have hfront : closure (S.strata α₀) \ S.strata α₀ = ∅ := by
    have hsub := S.frontier α₀
    rw [show (⋃ (β : S.Index) (_ : S.stratDim β < S.stratDim α₀), S.strata β) = ∅ by
      simp [hα₀_dim]] at hsub; exact eq_empty_of_subset_empty hsub
  have hx_eq : ∀ x : X, x = x₀ := fun x ↦ by
    by_contra hxnot
    exact Set.notMem_empty x
      (hfront ▸ Set.mem_sdiff_of_mem (hα₀_cl ▸ mem_univ x) (hstrat_eq.symm ▸ hxnot))
  refine ⟨x₀, α₀, hα₀_dim, hx_eq, fun α ↦ by_contra fun hne ↦ ?_⟩
  obtain ⟨y, hy⟩ := S.strata_nonempty α
  exact Set.disjoint_left.mp (S.pairwiseDisjoint hne)
    (hx_eq y ▸ hy) (hstrat_eq.symm ▸ mem_singleton x₀)

/-- **Unconditional Dense Dimension-`0` Base Case (Cellular Cohomology)**. -/
theorem hasCellularRationalCohomology_of_dense_dim_zero {X : Type u} [TopologicalSpace X]
    (S : _root_.AffineStratification.{u, v} X 0)
    (hdense : ∃ α₀ : S.Index, S.stratDim α₀ = 0 ∧ closure (S.strata α₀) = Set.univ) :
    AffineStratification.HasCellularRationalCohomology S := by
  obtain ⟨x₀, α₀, hα₀_dim, hx_eq, hα_eq⟩ := dim_zero_unique_point_and_index_of_dense S hdense
  have _ : Unique X := ⟨⟨x₀⟩, hx_eq⟩
  have hcnt0 : S.strataCount 0 = 1 := by
    rw [_root_.AffineStratification.strataCount_def, show S.strataOfDim 0 = {α₀} from by
      ext α; simp [_root_.AffineStratification.mem_strataOfDim, hα_eq α, hα₀_dim],
      Set.ncard_singleton]
  refine ⟨fun i ↦ finite_rationalSingularCohomology_of_contractibleSpace X i, fun k ↦ ?_,
    fun k ↦ ?_⟩
  · rw [rationalCohomologyBetti_of_contractibleSpace]; simp
  · rw [rationalCohomologyBetti_of_contractibleSpace]
    rcases k with _ | _ <;> [simp [hcnt0]; (rw [S.strataCount_eq_zero_of_gt (by omega)]; simp)]

/-- **Unconditional Dense Dimension-`0` Base Case (Cohomological Hard Lefschetz)**. -/
theorem nonempty_cohomologicalLefschetzModule_of_dense_dim_zero {X : Type u} [TopologicalSpace X]
    (S : _root_.AffineStratification.{u, v} X 0)
    (hdense : ∃ α₀ : S.Index, S.stratDim α₀ = 0 ∧ closure (S.strata α₀) = Set.univ) :
    Nonempty (CohomologicalLefschetzModule.{u, u} X 0) := by
  obtain ⟨x₀, _, _, hx_eq, _⟩ := dim_zero_unique_point_and_index_of_dense S hdense
  have _ : Unique X := ⟨⟨x₀⟩, hx_eq⟩
  let H (k : ℕ) := (TopCat.of X).singularCohomology
    (ModuleCat.of (ULift.{u} ℚ) (ULift.{u} ℚ)) (ULift.{u} ℚ)
    (ModuleCat.of (ULift.{u} ℚ) (ULift.{u} ℚ)) (2 * k)
  let lef : ∀ i j : ℕ, H i →ₗ[ULift.{u} ℚ] H j | 0, 0 => LinearMap.id | _, _ => 0
  refine ⟨{
    ihSpace := H, finite := fun k ↦ finite_rationalSingularCohomology_of_contractibleSpace X (2 * k)
    vanish_gt := fun k hk ↦ by
      have _ := finite_rationalSingularCohomology_of_contractibleSpace X (2 * k)
      exact (Module.finrank_zero_iff (R := ULift.{u} ℚ)).mp (by
        rw [← rationalCohomologyBetti_def, rationalCohomologyBetti_of_contractibleSpace]
        simp [show 2 * k ≠ 0 by omega])
    poincare_duality := fun i hi ↦ by obtain rfl : i = 0 := (by omega); rfl
    embed := fun _ ↦ LinearMap.id, injective_embed := fun _ ↦ Function.injective_id
    lefschetz := lef, lefschetz_self := fun i hi ↦ by obtain rfl : i = 0 := (by omega); rfl
    lefschetz_comp := fun i j k hij hjk hkd ↦ by
      obtain ⟨rfl, rfl, rfl⟩ : i = 0 ∧ j = 0 ∧ k = 0 := by omega
      dsimp [lef]; simp
    bijective_lefschetz := fun i hi ↦ by
      obtain rfl : i = 0 := (by omega); dsimp [lef]; exact Function.bijective_id
    range_comp_le := fun _ _ _ _ ↦ by dsimp [lef]; simp
    lefschetz_eq_zero_of_not_le := fun i j hnot ↦ by
      match i, j with
      | 0, 0 => exact absurd ⟨le_rfl, le_rfl⟩ hnot
      | 0, _ + 1 | _ + 1, _ => rfl }⟩

/-- **Unconditional Dense Dimension-`0` Base Case (Stratum Lefschetz)**. -/
theorem hasStratumLefschetzModule_of_dense_dim_zero {X : Type u} [TopologicalSpace X]
    (S : _root_.AffineStratification.{u, v} X 0)
    (hdense : ∃ α₀ : S.Index, S.stratDim α₀ = 0 ∧ closure (S.strata α₀) = Set.univ) :
    AffineStratification.HasStratumLefschetzModule S :=
  let ⟨M⟩ := nonempty_cohomologicalLefschetzModule_of_dense_dim_zero S hdense
  M.hasStratumLefschetzModule (hasCellularRationalCohomology_of_dense_dim_zero S hdense)

/-- **Unconditional Dimension-`0` Complex Projective Variety Base Case (Cellular Cohomology)**. -/
theorem IsAlgebraicProjectiveStratification.hasCellularRationalCohomology_of_dim_zero
    {X : Scheme.{0}} [X.Over (Spec (.of ℂ))]
    {S : _root_.AffineStratification.{0, v} (X.Analytification ℂ) 0}
    (halg : IsAlgebraicProjectiveStratification X 0 S) :
    AffineStratification.HasCellularRationalCohomology S :=
  hasCellularRationalCohomology_of_dense_dim_zero S halg.exists_dense_top_stratum

/-- **Unconditional Dimension-`0` Complex Projective Variety Base Case (Hard Lefschetz)**. -/
theorem IsAlgebraicProjectiveStratification.nonempty_cohomologicalLefschetzModule_of_dim_zero
    {X : Scheme.{0}} [X.Over (Spec (.of ℂ))]
    {S : _root_.AffineStratification.{0, v} (X.Analytification ℂ) 0}
    (halg : IsAlgebraicProjectiveStratification X 0 S) :
    Nonempty (CohomologicalLefschetzModule.{0, 0} (X.Analytification ℂ) 0) :=
  nonempty_cohomologicalLefschetzModule_of_dense_dim_zero S halg.exists_dense_top_stratum

/-- **Unconditional Dimension-`0` Complex Projective Variety Base Case (Stratum Lefschetz)**. -/
theorem IsAlgebraicProjectiveStratification.hasStratumLefschetzModule_of_dim_zero
    {X : Scheme.{0}} [X.Over (Spec (.of ℂ))]
    {S : _root_.AffineStratification.{0, v} (X.Analytification ℂ) 0}
    (halg : IsAlgebraicProjectiveStratification X 0 S) :
    AffineStratification.HasStratumLefschetzModule S :=
  hasStratumLefschetzModule_of_dense_dim_zero S halg.exists_dense_top_stratum

private lemma isIntegral_projectiveSpace (n : ℕ) : IsIntegral (projectiveSpace ℂ n) :=
  IsIntegral.of_isIso
    (projSymmetricAlgebraIsoProjectiveSpace (Pi.basisFun ℂ (Fin (n + 1)))).hom

private lemma isVarietyOver_projectiveSpace (n : ℕ) : (projectiveSpace ℂ n).IsVarietyOver ℂ :=
  have _ := isIntegral_projectiveSpace n; (Scheme.IsProperVarietyOver.of_isProper ℂ).toIsVarietyOver

/-- Trivial `1`-cell algebraic projective stratification of
`(projectiveSpace ℂ 0).Analytification ℂ`. -/
@[expose]
noncomputable def projectivePointStratification :
    _root_.AffineStratification.{0, 0} ((projectiveSpace ℂ 0).Analytification ℂ) 0 where
  Index := Fin 1; finiteIndex := inferInstance
  strata _ := Set.univ; stratDim _ := 0; stratDim_le _ := le_rfl
  pairwiseDisjoint α β hne := by fin_cases α; fin_cases β; exact absurd rfl hne
  iUnion_strata := by ext _; simp
  homeomorph_affine _ := ⟨⟨⟨fun _ i ↦ Fin.elim0 i, fun _ ↦ ⟨default, mem_univ _⟩,
    fun x ↦ Subtype.ext (Subsingleton.elim x.1 default).symm, fun _ ↦ funext fun i ↦ Fin.elim0 i⟩,
    continuous_pi fun i ↦ Fin.elim0 i, continuous_const⟩⟩
  frontier _ := by rw [closure_univ, Set.sdiff_self]; exact empty_subset _

/-- `projectivePointStratification` is an `IsAlgebraicProjectiveStratification` of
`projectiveSpace ℂ 0`. -/
theorem isAlgebraicProjectiveStratification_projectivePoint :
    IsAlgebraicProjectiveStratification (projectiveSpace ℂ 0) 0 projectivePointStratification := by
  refine ⟨isVarietyOver_projectiveSpace 0, inferInstance, ⟨(0 : Fin 1), rfl, ?_⟩, fun _ ↦ ?_⟩
  · change closure (Set.univ : Set ((projectiveSpace ℂ 0).Analytification ℂ)) = Set.univ
    exact closure_univ
  · exact ⟨Set.univ, isClosed_univ, by rw [show projectivePointStratification.strata _ = Set.univ
      from rfl, closure_univ, preimage_univ]⟩

/-- Witness: `projectivePointStratification` satisfies cellular rational cohomology. -/
theorem hasCellularRationalCohomology_projectivePoint :
    AffineStratification.HasCellularRationalCohomology projectivePointStratification :=
  isAlgebraicProjectiveStratification_projectivePoint.hasCellularRationalCohomology_of_dim_zero

/-- Witness: `(projectiveSpace ℂ 0).Analytification ℂ` admits a `CohomologicalLefschetzModule`. -/
theorem nonempty_cohomologicalLefschetzModule_projectivePoint :
    Nonempty (CohomologicalLefschetzModule.{0, 0} ((projectiveSpace ℂ 0).Analytification ℂ) 0) :=
  IsAlgebraicProjectiveStratification.nonempty_cohomologicalLefschetzModule_of_dim_zero
    isAlgebraicProjectiveStratification_projectivePoint

/-- Witness: `projectivePointStratification` admits a `HasStratumLefschetzModule`. -/
theorem hasStratumLefschetzModule_projectivePoint :
    AffineStratification.HasStratumLefschetzModule projectivePointStratification :=
  isAlgebraicProjectiveStratification_projectivePoint.hasStratumLefschetzModule_of_dim_zero

/-- Canonical homeomorphism `(projectiveSpace ℂ 1).Analytification ℂ ≃ₜ OnePoint ℂ` identifying
the complex analytification of `ℙ¹_ℂ` with the Riemann sphere `ℂ ∪ {∞}`. -/
noncomputable def analytificationProjectiveLineHomeomorphOnePoint :
    (projectiveSpace ℂ 1).Analytification ℂ ≃ₜ OnePoint ℂ :=
  (complexProjectiveSpaceAnalytificationHomeomorph 1).trans
    TauCeti.ComplexProjectiveSpace.homeomorphOnePoint

private lemma projectiveLineStratumZero_eq_singleton :
    {p : (projectiveSpace ℂ 1).Analytification ℂ |
        p.toScheme ∉ (projectiveSpaceBasicOpen ℂ 1 0 : Set (projectiveSpace ℂ 1))} =
      {projectiveSpaceChartEmbedding ℂ 1 1 0} := by
  ext p
  have hmem : p ∈ ⋃ i : Fin 2, Set.range (projectiveSpaceChartEmbedding ℂ 1 i) := by
    rw [iUnion_range_projectiveSpaceChartEmbedding]; exact Set.mem_univ p
  have h0_iff : p.toScheme ∈ (projectiveSpaceBasicOpen ℂ 1 0 : Set (projectiveSpace ℂ 1)) ↔
      p ∈ Set.range (projectiveSpaceChartEmbedding ℂ 1 0) := by
    rw [range_projectiveSpaceChartEmbedding]; rfl
  constructor
  · intro hp; rw [mem_ofPred_eq, h0_iff] at hp
    rcases Set.mem_iUnion.mp hmem with ⟨i, hi⟩; fin_cases i
    · exact absurd hi hp
    · obtain ⟨w, rfl⟩ := hi
      have hw0 : w 0 = 0 := by_contra fun hne ↦
        hp ((projectiveSpaceChartEmbedding_mem_range_iff 1 0 w).mpr (by simpa using hne))
      rw [show w = 0 from funext fun j ↦ by rw [Fin.eq_zero j]; exact hw0]; exact mem_singleton _
  · rintro rfl; rw [mem_ofPred_eq, h0_iff, projectiveSpaceChartEmbedding_mem_range_iff]; simp

private lemma projectiveLineStratumOne_eq_range :
    {p : (projectiveSpace ℂ 1).Analytification ℂ |
        p.toScheme ∈ (projectiveSpaceBasicOpen ℂ 1 0 : Set (projectiveSpace ℂ 1))} =
      Set.range (projectiveSpaceChartEmbedding ℂ 1 0) := by
  ext p; rw [range_projectiveSpaceChartEmbedding]; rfl

/-- Standard `2`-cell algebraic projective stratification of
`(projectiveSpace ℂ 1).Analytification ℂ`. -/
@[expose]
noncomputable def projectiveLineStratification :
    _root_.AffineStratification.{0, 0} ((projectiveSpace ℂ 1).Analytification ℂ) 1 where
  Index := Fin 2; finiteIndex := inferInstance
  strata
    | 0 => {p | p.toScheme ∉ (projectiveSpaceBasicOpen ℂ 1 0 : Set (projectiveSpace ℂ 1))}
    | 1 => {p | p.toScheme ∈ (projectiveSpaceBasicOpen ℂ 1 0 : Set (projectiveSpace ℂ 1))}
  stratDim α := α.val; stratDim_le α := Nat.le_of_lt_succ α.isLt
  pairwiseDisjoint α β hne := by
    fin_cases α <;> fin_cases β <;>
      first | exact absurd rfl hne | exact Set.disjoint_left.mpr fun _ h0 h1 ↦ by simp_all
  iUnion_strata := by
    ext p; simp only [mem_iUnion, mem_univ, iff_true]
    exact (em (p.toScheme ∈ (projectiveSpaceBasicOpen ℂ 1 0 :
      Set (projectiveSpace ℂ 1)))).elim (fun h ↦ ⟨1, h⟩) (fun h ↦ ⟨0, h⟩)
  homeomorph_affine α := by
    fin_cases α
    · exact ⟨⟨⟨fun _ i ↦ Fin.elim0 i, fun _ ↦ ⟨projectiveSpaceChartEmbedding ℂ 1 1 0,
        projectiveLineStratumZero_eq_singleton ▸ mem_singleton _⟩, fun p ↦ Subtype.ext
        (mem_singleton_iff.mp (projectiveLineStratumZero_eq_singleton ▸ p.2)).symm,
        fun _ ↦ funext fun i ↦ Fin.elim0 i⟩, continuous_pi fun i ↦ Fin.elim0 i, continuous_const⟩⟩
    · exact ⟨(Homeomorph.setCongr projectiveLineStratumOne_eq_range).trans
        (isOpenEmbedding_projectiveSpaceChartEmbedding ℂ 1 0).toIsEmbedding.toHomeomorph.symm⟩
  frontier α := by
    fin_cases α
    · have hcl : IsClosed {p : (projectiveSpace ℂ 1).Analytification ℂ |
          p.toScheme ∉ (projectiveSpaceBasicOpen ℂ 1 0 : Set (projectiveSpace ℂ 1))} := by
        rw [projectiveLineStratumZero_eq_singleton]; exact isClosed_singleton
      rw [hcl.closure_eq, Set.sdiff_self]; exact empty_subset _
    · rintro p ⟨_, hp1⟩; exact mem_iUnion₂.mpr ⟨(0 : Fin 2), Nat.zero_lt_one, hp1⟩

/-- Complex dimension of each stratum of `projectiveLineStratification`. -/
@[simp, grind =]
theorem projectiveLineStratification_stratDim (α : Fin 2) :
    projectiveLineStratification.stratDim α = α.val := rfl

/-- Stratum counts of `projectiveLineStratification`: `b_0 = b_1 = 1` and `b_k = 0` for `k > 1`. -/
theorem projectiveLineStratification_strataCount (k : ℕ) :
    projectiveLineStratification.strataCount k = if k ≤ 1 then 1 else 0 := by
  change ({α : Fin 2 | projectiveLineStratification.stratDim α = k} : Set (Fin 2)).ncard = _
  rcases eq_or_ne k 0 with rfl | hk0
  · rw [show ({α : Fin 2 | projectiveLineStratification.stratDim α = 0} : Set (Fin 2)) =
      {(0 : Fin 2)} from by ext α; fin_cases α <;> simp [projectiveLineStratification],
      Set.ncard_singleton]; simp
  · rcases eq_or_ne k 1 with rfl | hk1
    · rw [show ({α : Fin 2 | projectiveLineStratification.stratDim α = 1} : Set (Fin 2)) =
        {(1 : Fin 2)} from by ext α; fin_cases α <;> simp [projectiveLineStratification],
        Set.ncard_singleton]; simp
    · rw [show ({α : Fin 2 | projectiveLineStratification.stratDim α = k} : Set (Fin 2)) =
        ∅ from by ext α; fin_cases α <;> simp [projectiveLineStratification, hk0.symm, hk1.symm],
        Set.ncard_empty]; simp [show ¬ (k ≤ 1) by omega]

private lemma closure_projectiveLineStratumOne_eq_univ :
    closure {p : (projectiveSpace ℂ 1).Analytification ℂ |
        p.toScheme ∈ (projectiveSpaceBasicOpen ℂ 1 0 : Set (projectiveSpace ℂ 1))} = Set.univ := by
  let he := analytificationProjectiveLineHomeomorphOnePoint
  have himg : he '' {p : (projectiveSpace ℂ 1).Analytification ℂ |
      p.toScheme ∈ (projectiveSpaceBasicOpen ℂ 1 0 : Set (projectiveSpace ℂ 1))} =
      Set.range ((↑) : ℂ → OnePoint ℂ) := by
    ext x; constructor
    · rintro ⟨p, hp, rfl⟩
      have h0 : p ∈ Set.range (projectiveSpaceChartEmbedding ℂ 1 0) := by
        rw [range_projectiveSpaceChartEmbedding]; exact hp
      obtain ⟨w, rfl⟩ := h0
      exact ⟨w 0, by simp [he, analytificationProjectiveLineHomeomorphOnePoint]⟩
    · rintro ⟨z, rfl⟩
      refine ⟨projectiveSpaceChartEmbedding ℂ 1 0 (fun _ ↦ z), ?_, ?_⟩
      · change (projectiveSpaceChartEmbedding ℂ 1 0 (fun _ ↦ z)).toScheme ∈
          (projectiveSpaceBasicOpen ℂ 1 0 : Set (projectiveSpace ℂ 1))
        rw [Set.mem_ofPred_eq]
        have hmem : projectiveSpaceChartEmbedding ℂ 1 0 (fun _ ↦ z) ∈
            Set.range (projectiveSpaceChartEmbedding ℂ 1 0) := ⟨_, rfl⟩
        rwa [range_projectiveSpaceChartEmbedding] at hmem
      · simp [he, analytificationProjectiveLineHomeomorphOnePoint]
  ext p; refine ⟨fun _ ↦ mem_univ p, fun _ ↦ ?_⟩
  have hp : he p ∈ closure (he '' {p : (projectiveSpace ℂ 1).Analytification ℂ |
      p.toScheme ∈ (projectiveSpaceBasicOpen ℂ 1 0 : Set (projectiveSpace ℂ 1))}) := by
    rw [himg, OnePoint.denseRange_coe.closure_eq]; exact mem_univ _
  rw [← he.image_closure] at hp; rcases hp with ⟨q, hq, hqp⟩; exact he.injective hqp ▸ hq

/-- `projectiveLineStratification` is an `IsAlgebraicProjectiveStratification` of
`projectiveSpace ℂ 1`. -/
theorem isAlgebraicProjectiveStratification_projectiveLine :
    IsAlgebraicProjectiveStratification (projectiveSpace ℂ 1) 1 projectiveLineStratification := by
  refine ⟨isVarietyOver_projectiveSpace 1, inferInstance,
    ⟨(1 : Fin 2), rfl, closure_projectiveLineStratumOne_eq_univ⟩, fun (α : Fin 2) ↦ ?_⟩
  fin_cases α
  · refine ⟨(projectiveSpaceBasicOpen ℂ 1 0 : Set (projectiveSpace ℂ 1))ᶜ,
      (projectiveSpaceBasicOpen ℂ 1 0).isOpen.isClosed_compl, ?_⟩
    have hcl : IsClosed {p : (projectiveSpace ℂ 1).Analytification ℂ |
        p.toScheme ∉ (projectiveSpaceBasicOpen ℂ 1 0 : Set (projectiveSpace ℂ 1))} := by
      rw [projectiveLineStratumZero_eq_singleton]; exact isClosed_singleton
    dsimp [projectiveLineStratification]; rw [hcl.closure_eq]; rfl
  · refine ⟨Set.univ, isClosed_univ, ?_⟩
    dsimp [projectiveLineStratification]; rw [closure_projectiveLineStratumOne_eq_univ]

private lemma finrank_singularCohomology_eq_of_homeomorph {X Y : Type} [TopologicalSpace X]
    [TopologicalSpace Y] (e : X ≃ₜ Y) (K : Type) [CommRing K] (i : ℕ) :
    Module.finrank K ((TopCat.of X).singularCohomology
        (ModuleCat.of K K) K (ModuleCat.of K K) i) =
      Module.finrank K ((TopCat.of Y).singularCohomology
        (ModuleCat.of K K) K (ModuleCat.of K K) i) := by
  have _ := e.toHomotopyEquiv.isIso_singularCohomologyMap (ModuleCat.of K K) K (ModuleCat.of K K) i
  exact (asIso (TopCat.singularCohomologyMap (R := ModuleCat.of K K) (k := K)
    (M := ModuleCat.of K K) (TopCat.ofHom e.toHomotopyEquiv.toFun) i)).toLinearEquiv.finrank_eq.symm

private noncomputable def onePointHomeomorphCP1 :
    OnePoint ℂ ≃ₜ TauCeti.ComplexProjectiveSpace 1 :=
  TauCeti.ComplexProjectiveSpace.homeomorphOnePoint.symm

/-- Rational singular cohomology of `OnePoint ℂ` is finite-dimensional in every degree. -/
theorem finite_rationalSingularCohomology_onePoint (i : ℕ) :
    Module.Finite (ULift.{0} ℚ) ((TopCat.of (OnePoint ℂ)).singularCohomology
      (ModuleCat.of (ULift.{0} ℚ) (ULift.{0} ℚ)) (ULift.{0} ℚ)
      (ModuleCat.of (ULift.{0} ℚ) (ULift.{0} ℚ)) i) := by
  let R := ModuleCat.of (ULift.{0} ℚ) (ULift.{0} ℚ)
  rw [onePointHomeomorphCP1.finite_rationalSingularCohomology_iff i]
  by_cases h : Even i ∧ i ≤ 2
  · obtain ⟨⟨j, rfl⟩, hj⟩ := h; rw [← two_mul] at hj ⊢
    exact (TauCeti.ComplexProjectiveSpace.singularCohomologyEquivSelf (ULift.{0} ℚ)
      R (n := 1) (i := j) (by omega)).symm.finiteDimensional
  · rw [not_and_or, Nat.not_even_iff_odd, not_le] at h
    have := ModuleCat.subsingleton_of_isZero <| h.elim
      (TauCeti.ComplexProjectiveSpace.isZero_singularCohomology_of_odd (n := 1) R R)
      (TauCeti.ComplexProjectiveSpace.isZero_singularCohomology_of_lt (n := 1) R R)
    infer_instance

/-- Odd rational singular cohomology Betti numbers of `OnePoint ℂ` vanish. -/
theorem rationalCohomologyBetti_onePoint_odd (k : ℕ) :
    rationalCohomologyBetti (OnePoint ℂ) (2 * k + 1) = 0 := by
  rw [onePointHomeomorphCP1.rationalCohomologyBetti_eq (2 * k + 1), rationalCohomologyBetti_def,
    TauCeti.ComplexProjectiveSpace.finrank_singularCohomology (ULift.{0} ℚ) (n := 1) (2 * k + 1)]
  simp [show ¬ Even (2 * k + 1) by rw [Nat.not_even_iff_odd]; exact ⟨k, rfl⟩]

/-- Even rational singular cohomology Betti numbers of `OnePoint ℂ` equal `1` for `k ≤ 1` and
`0` for `k > 1`. -/
theorem rationalCohomologyBetti_onePoint_even (k : ℕ) :
    rationalCohomologyBetti (OnePoint ℂ) (2 * k) = if k ≤ 1 then 1 else 0 := by
  rw [onePointHomeomorphCP1.rationalCohomologyBetti_eq (2 * k), rationalCohomologyBetti_def,
    TauCeti.ComplexProjectiveSpace.finrank_singularCohomology (ULift.{0} ℚ) (n := 1) (2 * k)]
  rcases le_or_gt k 1 with hk | hk <;>
    [simp [hk]; simp [show ¬ k ≤ 1 by omega, show ¬ (2 * k ≤ 2 * 1) by omega]]

private lemma hasCellularRationalCohomology_of_homeomorph_onePoint {X : Type}
    [TopologicalSpace X] (S : _root_.AffineStratification.{0, v} X 1) (e : X ≃ₜ OnePoint ℂ)
    (hcnt : ∀ k : ℕ, S.strataCount k = if k ≤ 1 then 1 else 0) :
    AffineStratification.HasCellularRationalCohomology S :=
  ⟨fun i ↦ (e.finite_rationalSingularCohomology_iff i).mpr
      (finite_rationalSingularCohomology_onePoint i),
    fun k ↦ (e.rationalCohomologyBetti_eq (2 * k + 1)).trans
      (rationalCohomologyBetti_onePoint_odd k),
    fun k ↦ by
      rw [e.rationalCohomologyBetti_eq (2 * k), rationalCohomologyBetti_onePoint_even, hcnt k]⟩

/-- Rational singular cohomology of `(projectiveSpace ℂ 1).Analytification ℂ` is
finite-dimensional in every degree. -/
theorem finite_rationalSingularCohomology_analytification_projectiveLine (i : ℕ) :
    Module.Finite (ULift.{0} ℚ)
      ((TopCat.of ((projectiveSpace ℂ 1).Analytification ℂ)).singularCohomology
        (ModuleCat.of (ULift.{0} ℚ) (ULift.{0} ℚ)) (ULift.{0} ℚ)
        (ModuleCat.of (ULift.{0} ℚ) (ULift.{0} ℚ)) i) :=
  (analytificationProjectiveLineHomeomorphOnePoint.finite_rationalSingularCohomology_iff i).mpr
    (finite_rationalSingularCohomology_onePoint i)

/-- Odd rational Betti numbers of `(projectiveSpace ℂ 1).Analytification ℂ` vanish. -/
theorem rationalCohomologyBetti_analytification_projectiveLine_odd (k : ℕ) :
    rationalCohomologyBetti ((projectiveSpace ℂ 1).Analytification ℂ) (2 * k + 1) = 0 :=
  (analytificationProjectiveLineHomeomorphOnePoint.rationalCohomologyBetti_eq (2 * k + 1)).trans
    (rationalCohomologyBetti_onePoint_odd k)

/-- Even rational Betti numbers of `(projectiveSpace ℂ 1).Analytification ℂ` equal `1` for `k ≤ 1`
and `0` for `k > 1`. -/
theorem rationalCohomologyBetti_analytification_projectiveLine_even (k : ℕ) :
    rationalCohomologyBetti ((projectiveSpace ℂ 1).Analytification ℂ) (2 * k) =
      if k ≤ 1 then 1 else 0 :=
  (analytificationProjectiveLineHomeomorphOnePoint.rationalCohomologyBetti_eq (2 * k)).trans
    (rationalCohomologyBetti_onePoint_even k)

/-- Stratum counts of `projectiveLineStratification` match the even singular Betti numbers of
`(projectiveSpace ℂ 1).Analytification ℂ` over every nontrivial commutative ring `K`. -/
theorem projectiveLineStratification_strataCount_eq_finrank_singularCohomology
    (K : Type) [CommRing K] [Nontrivial K] (k : ℕ) :
    projectiveLineStratification.strataCount k =
      Module.finrank K ((TopCat.of ((projectiveSpace ℂ 1).Analytification ℂ)).singularCohomology
        (ModuleCat.of K K) K (ModuleCat.of K K) (2 * k)) := by
  have he := complexProjectiveSpaceAnalytificationHomeomorph 1
  rw [finrank_singularCohomology_eq_of_homeomorph he K (2 * k),
    projectiveLineStratification_strataCount,
    TauCeti.ComplexProjectiveSpace.finrank_singularCohomology K (n := 1) (2 * k)]
  rcases le_or_gt k 1 with hk | hk <;>
    [simp [hk]; simp [show ¬ k ≤ 1 by omega, show ¬ (2 * k ≤ 2 * 1) by omega]]

/-- **Unconditional `ℙ¹_ℂ` Base Case (Cellular Cohomology)**. -/
theorem hasCellularRationalCohomology_projectiveLine :
    AffineStratification.HasCellularRationalCohomology projectiveLineStratification :=
  hasCellularRationalCohomology_of_homeomorph_onePoint projectiveLineStratification
    analytificationProjectiveLineHomeomorphOnePoint projectiveLineStratification_strataCount

/-- **Unconditional `OnePoint ℂ` Base Case (Cohomological Hard Lefschetz)**. -/
theorem nonempty_cohomologicalLefschetzModule_onePoint :
    Nonempty (CohomologicalLefschetzModule.{0, 0} (OnePoint ℂ) 1) := by
  have _ := finite_rationalSingularCohomology_onePoint 0
  have _ := finite_rationalSingularCohomology_onePoint 2
  let H (k : ℕ) := (TopCat.of (OnePoint ℂ)).singularCohomology
    (ModuleCat.of (ULift.{0} ℚ) (ULift.{0} ℚ)) (ULift.{0} ℚ)
    (ModuleCat.of (ULift.{0} ℚ) (ULift.{0} ℚ)) (2 * k)
  have h02 : Module.finrank (ULift.{0} ℚ) (H 0) = Module.finrank (ULift.{0} ℚ) (H 1) := by
    rw [← rationalCohomologyBetti_def, ← rationalCohomologyBetti_def,
      rationalCohomologyBetti_onePoint_even 0, rationalCohomologyBetti_onePoint_even 1]; simp
  let e01 := LinearEquiv.ofFinrankEq _ _ h02
  let lef : ∀ i j : ℕ, H i →ₗ[ULift.{0} ℚ] H j
    | 0, 0 | 1, 1 => LinearMap.id | 0, 1 => e01.toLinearMap | _, _ => 0
  refine ⟨⟨H, fun k ↦ finite_rationalSingularCohomology_onePoint (2 * k), fun k hk ↦ by
      have _ := finite_rationalSingularCohomology_onePoint (2 * k)
      exact (Module.finrank_zero_iff (R := ULift.{0} ℚ)).mp (by
        rw [← rationalCohomologyBetti_def, rationalCohomologyBetti_onePoint_even]
        simp [show ¬ (k ≤ 1) by omega]),
    fun i hi ↦ by rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> [exact h02; exact h02.symm],
    fun _ ↦ LinearMap.id, fun _ ↦ Function.injective_id, lef,
    fun i hi ↦ by rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> rfl,
    fun i j k hij hjk hkd ↦ by
      obtain ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ :
          (i = 0 ∧ j = 0 ∧ k = 0) ∨ (i = 0 ∧ j = 0 ∧ k = 1) ∨
          (i = 0 ∧ j = 1 ∧ k = 1) ∨ (i = 1 ∧ j = 1 ∧ k = 1) := by omega
      all_goals dsimp [lef]; simp,
    fun i hi ↦ by obtain rfl : i = 0 := (by omega); dsimp [lef]; exact e01.bijective,
    fun _ _ _ _ ↦ by dsimp [lef]; simp,
    fun i j hnot ↦ by
      match i, j with
      | 0, 0 | 0, 1 | 1, 1 => exact absurd ⟨by omega, by omega⟩ hnot
      | 1, 0 | 0, _ + 2 | 1, _ + 2 | _ + 2, _ => rfl⟩⟩

/-- **Unconditional `ℙ¹_ℂ` Base Case (Cohomological Hard Lefschetz)**. -/
theorem nonempty_cohomologicalLefschetzModule_projectiveLine :
    Nonempty (CohomologicalLefschetzModule.{0, 0} ((projectiveSpace ℂ 1).Analytification ℂ) 1) :=
  let ⟨M⟩ := nonempty_cohomologicalLefschetzModule_onePoint
  ⟨CohomologicalLefschetzModule.ofHomeomorph analytificationProjectiveLineHomeomorphOnePoint M⟩

/-- **Unconditional `ℙ¹_ℂ` Base Case (Stratum Lefschetz)**. -/
theorem hasStratumLefschetzModule_projectiveLine :
    AffineStratification.HasStratumLefschetzModule projectiveLineStratification :=
  let ⟨M⟩ := nonempty_cohomologicalLefschetzModule_projectiveLine
  M.hasStratumLefschetzModule hasCellularRationalCohomology_projectiveLine

end ProjectiveAndDenseBaseCases

/-! ### 3. Multiprojective, Rank ≤ 1 Matroid Schubert, and Sharpness Counterexamples -/

section MultiprojectiveAndSchubert

universe u v

/-- **Unconditional Multiprojective Dimension-`0` Base Case (Cellular Cohomology)**. -/
theorem hasCellularRationalCohomology_of_dim_zero {E : Type u}
    {X : Set (E → OnePoint ℂ)} (S : _root_.AffineStratification.{u, v} X 0)
    (halg : IsAlgebraicAffineStratification X 0 S) :
    AffineStratification.HasCellularRationalCohomology S :=
  hasCellularRationalCohomology_of_dense_dim_zero S halg.exists_dense_top_stratum

/-- **Unconditional Multiprojective Dimension-`0` Base Case (Cohomological Hard Lefschetz)**. -/
theorem nonempty_cohomologicalLefschetzModule_of_dim_zero {E : Type u}
    {X : Set (E → OnePoint ℂ)} (S : _root_.AffineStratification.{u, v} X 0)
    (halg : IsAlgebraicAffineStratification X 0 S) :
    Nonempty (CohomologicalLefschetzModule.{u, u} X 0) :=
  nonempty_cohomologicalLefschetzModule_of_dense_dim_zero S halg.exists_dense_top_stratum

/-- **Unconditional Multiprojective Dimension-`0` Base Case (Stratum Lefschetz)**. -/
theorem hasStratumLefschetzModule_of_dim_zero {E : Type u}
    {X : Set (E → OnePoint ℂ)} (S : _root_.AffineStratification.{u, v} X 0)
    (halg : IsAlgebraicAffineStratification X 0 S) :
    AffineStratification.HasStratumLefschetzModule S :=
  hasStratumLefschetzModule_of_dense_dim_zero S halg.exists_dense_top_stratum

private noncomputable def univFinOneHomeomorphOnePoint :
    (Set.univ : Set (Fin 1 → OnePoint ℂ)) ≃ₜ OnePoint ℂ :=
  (Homeomorph.Set.univ (Fin 1 → OnePoint ℂ)).trans (Homeomorph.funUnique (Fin 1) (OnePoint ℂ))

/-- Stratum counts of `p1AffineStratification` match the even singular Betti numbers of
`(Set.univ : Set (Fin 1 → OnePoint ℂ))` over every nontrivial commutative ring `K`. -/
theorem p1AffineStratification_strataCount_eq_finrank_singularCohomology
    (K : Type) [CommRing K] [Nontrivial K] (k : ℕ) :
    p1AffineStratification.strataCount k =
      Module.finrank K
        ((TopCat.of (Set.univ : Set (Fin 1 → OnePoint ℂ))).singularCohomology
          (ModuleCat.of K K) K (ModuleCat.of K K) (2 * k)) := by
  let e := univFinOneHomeomorphOnePoint.trans onePointHomeomorphCP1
  rw [finrank_singularCohomology_eq_of_homeomorph e K (2 * k),
    p1AffineStratification_strataCount,
    TauCeti.ComplexProjectiveSpace.finrank_singularCohomology K (n := 1) (2 * k)]
  by_cases hk : k ≤ 1
  · simp [hk]
  · simp [hk, show ¬ (2 * k ≤ 2 * 1) by omega]

/-- **Unconditional `ℙ¹(ℂ)` Multiprojective Base Case (Cellular Cohomology)**. -/
theorem hasCellularRationalCohomology_p1 :
    AffineStratification.HasCellularRationalCohomology p1AffineStratification :=
  hasCellularRationalCohomology_of_homeomorph_onePoint p1AffineStratification
    univFinOneHomeomorphOnePoint p1AffineStratification_strataCount

/-- **Unconditional `ℙ¹(ℂ)` Multiprojective Base Case (Cohomological Hard Lefschetz)**. -/
theorem nonempty_cohomologicalLefschetzModule_p1 :
    Nonempty (CohomologicalLefschetzModule.{0, 0} (Set.univ : Set (Fin 1 → OnePoint ℂ)) 1) :=
  let ⟨M⟩ := nonempty_cohomologicalLefschetzModule_onePoint
  ⟨CohomologicalLefschetzModule.ofHomeomorph univFinOneHomeomorphOnePoint M⟩

/-- **Unconditional `ℙ¹(ℂ)` Multiprojective Base Case (Stratum Lefschetz)**. -/
theorem hasStratumLefschetzModule_p1 :
    AffineStratification.HasStratumLefschetzModule p1AffineStratification :=
  let ⟨M⟩ := nonempty_cohomologicalLefschetzModule_p1
  M.hasStratumLefschetzModule hasCellularRationalCohomology_p1

private lemma castStrat_exists_dense {X : Type u} [TopologicalSpace X] {d₁ d₂ : ℕ}
    (hd : d₁ = d₂) (S : _root_.AffineStratification.{u, v} X d₁)
    (h : ∃ α₀ : S.Index, S.stratDim α₀ = d₁ ∧ closure (S.strata α₀) = Set.univ) :
    ∃ α₀ : (hd ▸ S).Index,
      (hd ▸ S).stratDim α₀ = d₂ ∧ closure ((hd ▸ S).strata α₀) = Set.univ := by subst hd; exact h

private lemma castStrat_strataCount {X : Type u} [TopologicalSpace X] {d₁ d₂ : ℕ}
    (hd : d₁ = d₂) (S : _root_.AffineStratification.{u, v} X d₁) (k : ℕ) :
    (hd ▸ S).strataCount k = S.strataCount k := by subst hd; rfl

namespace Submodule

section RankLeOneSchubert

/-- **Unconditional Rank-`0` Matroid Schubert Cellular Cohomology**. -/
theorem hasCellularRationalCohomology_matroidSchubert_of_rank_eq_zero {E : Type u} [Finite E]
    (L : _root_.Submodule ℂ (E → ℂ)) (hr : L.realizedMatroid.rank = 0) :
    AffineStratification.HasCellularRationalCohomology
      (hr ▸ L.matroidSchubertStratification) :=
  hasCellularRationalCohomology_of_dense_dim_zero (hr ▸ L.matroidSchubertStratification)
    (castStrat_exists_dense hr L.matroidSchubertStratification
      L.isAlgebraicAffineStratification_matroidSchubert.exists_dense_top_stratum)

/-- **Unconditional Rank-`0` Matroid Schubert Cohomological Hard Lefschetz**. -/
theorem nonempty_cohomologicalLefschetzModule_matroidSchubert_of_rank_eq_zero {E : Type u}
    [Finite E] (L : _root_.Submodule ℂ (E → ℂ)) (hr : L.realizedMatroid.rank = 0) :
    Nonempty (CohomologicalLefschetzModule.{u, u} L.matroidSchubertVariety 0) :=
  nonempty_cohomologicalLefschetzModule_of_dense_dim_zero (hr ▸ L.matroidSchubertStratification)
    (castStrat_exists_dense hr L.matroidSchubertStratification
      L.isAlgebraicAffineStratification_matroidSchubert.exists_dense_top_stratum)

/-- **Unconditional Rank-`0` Matroid Schubert Stratum Lefschetz**. -/
theorem hasStratumLefschetzModule_matroidSchubert_of_rank_eq_zero {E : Type u} [Finite E]
    (L : _root_.Submodule ℂ (E → ℂ)) (hr : L.realizedMatroid.rank = 0) :
    AffineStratification.HasStratumLefschetzModule (hr ▸ L.matroidSchubertStratification) :=
  let ⟨M⟩ := nonempty_cohomologicalLefschetzModule_matroidSchubert_of_rank_eq_zero L hr
  M.hasStratumLefschetzModule (hasCellularRationalCohomology_matroidSchubert_of_rank_eq_zero L hr)

private lemma exists_basisVec_of_rank_eq_one {E : Type*} [Finite E]
    (L : _root_.Submodule ℂ (E → ℂ)) (hr : L.realizedMatroid.rank = 1) :
    ∃ v₀ ∈ L, v₀ ≠ 0 ∧ ∀ v ∈ L, ∃ c : ℂ, v = c • v₀ := by
  have hfin : Module.finrank ℂ L = 1 := by rw [← L.realizedMatroid_rank_eq_finrank, hr]
  obtain ⟨x, hx0⟩ := Module.finrank_pos_iff_exists_ne_zero.mp (by rw [hfin]; exact Nat.one_pos)
  obtain ⟨v, hv⟩ := (finrank_le_one_iff (K := ℂ) (V := L)).mp hfin.le
  obtain ⟨c₀, hc₀⟩ := hv x
  have hc₀0 : c₀ ≠ 0 := by rintro rfl; exact hx0 (by simpa using hc₀.symm)
  refine ⟨x.1, x.2, fun h ↦ hx0 (Subtype.ext h), fun w hw ↦ ?_⟩
  obtain ⟨c, hc⟩ := hv ⟨w, hw⟩
  exact ⟨c * c₀⁻¹, congrArg Subtype.val
    (show (c * c₀⁻¹) • x = ⟨w, hw⟩ by rw [mul_smul, ← hc₀, inv_smul_smul₀ hc₀0, hc]).symm⟩

private lemma rank_one_flat_classification {E : Type*} [Finite E]
    (L : _root_.Submodule ℂ (E → ℂ)) {v₀ : E → ℂ} (hv₀L : v₀ ∈ L)
    (hspan : ∀ v ∈ L, ∃ c : ℂ, v = c • v₀) (F : L.realizedMatroid.Flat) :
    (F : Set E) = {e : E | v₀ e = 0} ∨ (F : Set E) = Set.univ := by
  by_cases hzero : ∀ i ∈ (F : Set E), v₀ i = 0
  · left; ext e; rw [← F.closure_coe, L.mem_realizedMatroid_closure_iff]
    refine ⟨fun he ↦ he v₀ hv₀L hzero, fun he v hv _ ↦ ?_⟩
    rw [mem_ofPred_eq] at he; obtain ⟨c, rfl⟩ := hspan v hv; simp [he]
  · right; push Not at hzero; obtain ⟨i₀, hi₀F, hi₀ne⟩ := hzero
    ext e; rw [← F.closure_coe, L.mem_realizedMatroid_closure_iff]
    refine ⟨fun _ ↦ mem_univ e, fun _ v hv hvan ↦ ?_⟩
    obtain ⟨c, rfl⟩ := hspan v hv; rcases mul_eq_zero.mp (hvan i₀ hi₀F) with rfl | h0 <;> simp_all

private lemma closure_empty_eq_zeroSet {E : Type*} [Finite E] (L : _root_.Submodule ℂ (E → ℂ))
    {v₀ : E → ℂ} (hv₀L : v₀ ∈ L) (hspan : ∀ v ∈ L, ∃ c : ℂ, v = c • v₀) :
    L.realizedMatroid.closure ∅ = {e : E | v₀ e = 0} := by
  ext e; rw [L.mem_realizedMatroid_closure_iff]
  simp only [mem_empty_iff_false, false_implies, implies_true, true_implies, mem_ofPred_eq]
  exact ⟨fun h ↦ h v₀ hv₀L, fun he v hv ↦ by obtain ⟨c, rfl⟩ := hspan v hv; simp [he]⟩

/-- Whitney numbers of the second kind of a rank-`1` complex-realized matroid equal `1` in
degrees `0, 1` and `0` in degrees `≥ 2`. -/
theorem whitneySecond_matroidSchubert_of_rank_eq_one {E : Type u} [Finite E]
    (L : _root_.Submodule ℂ (E → ℂ)) (hr : L.realizedMatroid.rank = 1) (k : ℕ) :
    L.realizedMatroid.whitneySecond k = if k ≤ 1 then 1 else 0 := by
  rcases eq_or_ne k 0 with rfl | hk0
  · simp [Matroid.whitneySecond_zero]
  · rcases eq_or_ne k 1 with rfl | hk1
    · have h1 : L.realizedMatroid.whitneySecond 1 = 1 := by
        simpa [hr] using Matroid.whitneySecond_rank L.realizedMatroid
      simp [h1]
    · rw [Matroid.whitneySecond_eq_zero_of_gt_rank (M := L.realizedMatroid) (by omega)]
      simp [show ¬ (k ≤ 1) by omega]

/-- Explicit homeomorphism `OnePoint ℂ ≃ₜ L.matroidSchubertVariety` for any rank-`1` complex
subspace `L ≤ (E → ℂ)`. -/
theorem nonempty_homeomorph_onePoint_matroidSchubert_of_rank_eq_one {E : Type} [Finite E]
    (L : _root_.Submodule ℂ (E → ℂ)) (hr : L.realizedMatroid.rank = 1) :
    Nonempty (OnePoint ℂ ≃ₜ L.matroidSchubertVariety) := by
  obtain ⟨v₀, hv₀L, hv₀ne, hspan⟩ := exists_basisVec_of_rank_eq_one L hr
  have he₀ : ∃ e₀ : E, v₀ e₀ ≠ 0 := by by_contra h; push Not at h; exact hv₀ne (funext h)
  obtain ⟨e₀, he₀_ne⟩ := he₀
  let yInf : E → OnePoint ℂ :=
    fun e ↦ if v₀ e = 0 then ((0 : ℂ) : OnePoint ℂ) else OnePoint.infty
  have hyInf_mem : yInf ∈ L.matroidSchubertVariety := by
    rw [L.mem_matroidSchubertVariety_iff]
    have hfin : {e : E | yInf e ≠ OnePoint.infty} = {e : E | v₀ e = 0} := by
      ext e; by_cases hv : v₀ e = 0 <;> simp [yInf, hv]
    rw [hfin, ← closure_empty_eq_zeroSet L hv₀L hspan, ← Matroid.loops, ← Matroid.Flat.coe_bot]
    refine ⟨(⊥ : L.realizedMatroid.Flat).isFlat, 0, L.zero_mem, fun e he ↦ ?_⟩
    by_cases hv : v₀ e = 0 <;> simp_all [yInf]
  let invFun (y : L.matroidSchubertVariety) : OnePoint ℂ := y.1 e₀
  let toFun : OnePoint ℂ → L.matroidSchubertVariety
    | OnePoint.infty => ⟨yInf, hyInf_mem⟩
    | (w : ℂ) => ⟨fun e ↦ ((w / v₀ e₀ * v₀ e : ℂ) : OnePoint ℂ), by
        simpa [Pi.smul_apply, smul_eq_mul] using
          L.mem_matroidSchubertVariety_of_mem (L.smul_mem (w / v₀ e₀) hv₀L)⟩
  have hclass : ∀ y : L.matroidSchubertVariety,
      y.1 = yInf ∨ ∃ c : ℂ, ∀ e : E, y.1 e = ((c * v₀ e : ℂ) : OnePoint ℂ) := by
    intro y; obtain ⟨hflat, v, hvL, hv⟩ := (L.mem_matroidSchubertVariety_iff y.1).mp y.2
    rcases rank_one_flat_classification L hv₀L hspan ⟨_, hflat⟩ with hF0 | hFuniv
    · left; ext e
      by_cases hve : v₀ e = 0
      · obtain ⟨c, rfl⟩ := hspan v hvL
        rw [← hv e ((Set.ext_iff.mp hF0 e).mpr hve)]; simp [yInf, hve]
      · have hnot : y.1 e = OnePoint.infty :=
          by_contra fun hne ↦ hve ((Set.ext_iff.mp hF0 e).mp hne)
        simp [yInf, hve, hnot]
    · right; obtain ⟨c, rfl⟩ := hspan v hvL
      exact ⟨c, fun e ↦ (hv e ((Set.ext_iff.mp hFuniv e).mpr (mem_univ e))).symm⟩
  have hbij_inv : Function.Bijective invFun := ⟨fun y₁ y₂ heq ↦ by
    rcases hclass y₁ with h₁ | ⟨c₁, h₁⟩ <;> rcases hclass y₂ with h₂ | ⟨c₂, h₂⟩
    · exact Subtype.ext (h₁.trans h₂.symm)
    · have hy₁e : y₁.1 e₀ = OnePoint.infty := by rw [h₁]; simp [yInf, he₀_ne]
      exact absurd (hy₁e.symm.trans (heq.trans (h₂ e₀))) (OnePoint.infty_ne_coe _)
    · have hy₂e : y₂.1 e₀ = OnePoint.infty := by rw [h₂]; simp [yInf, he₀_ne]
      exact absurd ((h₁ e₀).symm.trans (heq.trans hy₂e)) (OnePoint.coe_ne_infty _)
    · have hcoe := OnePoint.coe_eq_coe.mp ((h₁ e₀).symm.trans (heq.trans (h₂ e₀)))
      exact Subtype.ext (funext fun e ↦ by rw [h₁ e, h₂ e, mul_right_cancel₀ he₀_ne hcoe]),
    fun p ↦ ⟨toFun p, by cases p <;> simp [invFun, toFun, yInf, he₀_ne]⟩⟩
  have _ : CompactSpace L.matroidSchubertVariety :=
    isCompact_iff_compactSpace.mp isClosed_closure.isCompact
  exact ⟨((continuous_apply e₀).comp continuous_subtype_val |>.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective _ hbij_inv)).symm⟩

/-- **Unconditional Rank-`1` Matroid Schubert Cellular Cohomology**. -/
theorem hasCellularRationalCohomology_matroidSchubert_of_rank_eq_one {E : Type} [Finite E]
    (L : _root_.Submodule ℂ (E → ℂ)) (hr : L.realizedMatroid.rank = 1) :
    AffineStratification.HasCellularRationalCohomology
      (hr ▸ L.matroidSchubertStratification) := by
  obtain ⟨e⟩ := nonempty_homeomorph_onePoint_matroidSchubert_of_rank_eq_one L hr
  refine hasCellularRationalCohomology_of_homeomorph_onePoint
    (hr ▸ L.matroidSchubertStratification) e.symm fun k ↦ ?_
  rw [castStrat_strataCount hr, L.strataCount_matroidSchubert_eq_whitneySecond,
    whitneySecond_matroidSchubert_of_rank_eq_one L hr k]

/-- **Unconditional Rank-`1` Matroid Schubert Cohomological Hard Lefschetz**. -/
theorem nonempty_cohomologicalLefschetzModule_matroidSchubert_of_rank_eq_one {E : Type} [Finite E]
    (L : _root_.Submodule ℂ (E → ℂ)) (hr : L.realizedMatroid.rank = 1) :
    Nonempty (CohomologicalLefschetzModule.{0, 0} L.matroidSchubertVariety 1) :=
  let ⟨e⟩ := nonempty_homeomorph_onePoint_matroidSchubert_of_rank_eq_one L hr
  let ⟨M⟩ := nonempty_cohomologicalLefschetzModule_onePoint
  ⟨CohomologicalLefschetzModule.ofHomeomorph e.symm M⟩

/-- **Unconditional Rank-`1` Matroid Schubert Stratum Lefschetz**. -/
theorem hasStratumLefschetzModule_matroidSchubert_of_rank_eq_one {E : Type} [Finite E]
    (L : _root_.Submodule ℂ (E → ℂ)) (hr : L.realizedMatroid.rank = 1) :
    AffineStratification.HasStratumLefschetzModule (hr ▸ L.matroidSchubertStratification) :=
  let ⟨M⟩ := nonempty_cohomologicalLefschetzModule_matroidSchubert_of_rank_eq_one L hr
  M.hasStratumLefschetzModule (hasCellularRationalCohomology_matroidSchubert_of_rank_eq_one L hr)

/-- **Unconditional Huh–Wang Top-Heaviness in Rank `≤ 1`**: for finite `E` and
`L.realizedMatroid.rank ≤ 1`, `(W_0, …, W_r)` satisfies `IsTopHeavyFin`. -/
theorem isTopHeavyFin_whitneySecond_of_rank_le_one {E : Type u} [Finite E]
    (L : _root_.Submodule ℂ (E → ℂ)) (hr : L.realizedMatroid.rank ≤ 1) :
    IsTopHeavyFin (fun i : Fin (L.realizedMatroid.rank + 1) ↦
      L.realizedMatroid.whitneySecond i.1) := by
  intro i j hij hjd; dsimp only
  rcases eq_or_ne L.realizedMatroid.rank 0 with hr0 | hr_ne
  · have : i = 0 := (by omega); have : j = 0 := (by omega); subst_vars; exact le_rfl
  · have hr1 : L.realizedMatroid.rank = 1 := by omega
    rw [whitneySecond_matroidSchubert_of_rank_eq_one L hr1 i,
      whitneySecond_matroidSchubert_of_rank_eq_one L hr1 j]
    simp [show i ≤ 1 by omega, show j ≤ 1 by omega]

end RankLeOneSchubert
end Submodule

section Sharpness

/-- Re-indexing `p1AffineStratification` to formal dimension `2` (dropping dense top stratum). -/
@[expose]
def p1ReindexedStratification :
    _root_.AffineStratification.{0, 0} (Set.univ : Set (Fin 1 → OnePoint ℂ)) 2 where
  Index := p1AffineStratification.Index; finiteIndex := p1AffineStratification.finiteIndex
  strata := p1AffineStratification.strata; stratDim := p1AffineStratification.stratDim
  stratDim_le α := (p1AffineStratification.stratDim_le α).trans (by decide)
  pairwiseDisjoint := p1AffineStratification.pairwiseDisjoint
  iUnion_strata := p1AffineStratification.iUnion_strata
  homeomorph_affine := p1AffineStratification.homeomorph_affine
  frontier := p1AffineStratification.frontier

/-- **Sharpness Counterexample (Dropping Dense Top Stratum)**: `p1ReindexedStratification` fails
`HasStratumLefschetzModule`. -/
theorem not_hasStratumLefschetzModule_reindexed_p1 :
    ¬ AffineStratification.HasStratumLefschetzModule p1ReindexedStratification := fun hIH ↦ by
  have hle := hIH.strataCount_le (i := 0) (j := 2) (by decide) le_rfl
  change p1AffineStratification.strataCount 0 ≤ p1AffineStratification.strataCount 2 at hle
  rw [p1AffineStratification_strataCount, p1AffineStratification_strataCount] at hle
  norm_num at hle

/-- **Sharpness Counterexample (Cohomological Dimension Mismatch)**: `ℙ¹(ℂ)` fails
`CohomologicalLefschetzModule` at formal dimension `d = 2`. -/
theorem not_nonempty_cohomologicalLefschetzModule_reindexed_p1 :
    ¬ Nonempty (CohomologicalLefschetzModule.{0, 0}
      (Set.univ : Set (Fin 1 → OnePoint ℂ)) 2) := by
  rintro ⟨M⟩
  have hle := M.rationalCohomologyBetti_le (i := 0) (j := 2) (by decide) le_rfl
  rw [hasCellularRationalCohomology_p1.2.2 0, hasCellularRationalCohomology_p1.2.2 2,
    p1AffineStratification_strataCount, p1AffineStratification_strataCount] at hle; norm_num at hle

/-- Reducible Zariski-closed subvariety `(ℙ¹(ℂ) × {∞}) ∪ {(0, 0)} ⊆ (ℙ¹(ℂ))²`. -/
@[expose]
def p1UnionPoint : Set (Fin 2 → OnePoint ℂ) :=
  {y | y 1 = OnePoint.infty} ∪ {![((0 : ℂ) : OnePoint ℂ), ((0 : ℂ) : OnePoint ℂ)]}

/-- `1`-dimensional affine stratification of the reducible subvariety `p1UnionPoint`. -/
@[expose]
def p1UnionPointStratification : _root_.AffineStratification.{0, 0} p1UnionPoint 1 where
  Index := Fin 3; finiteIndex := inferInstance
  strata
    | 0 => {x | x.1 = ![OnePoint.infty, OnePoint.infty]}
    | 1 => {x | x.1 = ![((0 : ℂ) : OnePoint ℂ), ((0 : ℂ) : OnePoint ℂ)]}
    | 2 => {x | x.1 0 ≠ OnePoint.infty ∧ x.1 1 = OnePoint.infty}
  stratDim | 0 | 1 => 0 | 2 => 1; stratDim_le α := by fin_cases α <;> decide
  pairwiseDisjoint α β hne := by
    fin_cases α <;> fin_cases β <;> first
      | exact absurd rfl hne
      | exact Set.disjoint_left.mpr fun x h₁ h₂ ↦
          OnePoint.infty_ne_coe 0 ((congr_fun h₁ 0).symm.trans (congr_fun h₂ 0))
      | exact Set.disjoint_left.mpr fun x h₁ h₂ ↦
          OnePoint.coe_ne_infty 0 ((congr_fun h₁ 0).symm.trans (congr_fun h₂ 0))
      | exact Set.disjoint_left.mpr fun x h₁ h₂ ↦ h₂.1 (by simpa using congr_fun h₁ 0)
      | exact Set.disjoint_left.mpr fun x h₁ h₂ ↦ h₁.1 (by simpa using congr_fun h₂ 0)
      | exact Set.disjoint_left.mpr fun x h₁ h₂ ↦
          OnePoint.coe_ne_infty 0 ((congr_fun h₁ 1).symm.trans h₂.2)
      | exact Set.disjoint_left.mpr fun x h₁ h₂ ↦
          OnePoint.coe_ne_infty 0 ((congr_fun h₂ 1).symm.trans h₁.2)
  iUnion_strata := by
    ext x; simp only [mem_iUnion, mem_univ, iff_true]; rcases x.2 with h1 | hpt
    · by_cases h0 : x.1 0 = OnePoint.infty
      · exact ⟨0, funext fun i ↦ by fin_cases i <;> simpa using (by assumption)⟩
      · exact ⟨2, ⟨h0, h1⟩⟩
    · exact ⟨1, hpt⟩
  homeomorph_affine α := by
    fin_cases α
    · exact ⟨⟨⟨fun _ i ↦ Fin.elim0 i, fun _ ↦ ⟨⟨![OnePoint.infty, OnePoint.infty], Or.inl rfl⟩,
        rfl⟩, fun x ↦ Subtype.ext (Subtype.ext x.2.symm), fun _ ↦ funext fun i ↦ Fin.elim0 i⟩,
        continuous_pi fun i ↦ Fin.elim0 i, continuous_const⟩⟩
    · exact ⟨⟨⟨fun _ i ↦ Fin.elim0 i, fun _ ↦ ⟨⟨![((0 : ℂ) : OnePoint ℂ),
        ((0 : ℂ) : OnePoint ℂ)], Or.inr rfl⟩, rfl⟩,
        fun x ↦ Subtype.ext (Subtype.ext x.2.symm), fun _ ↦ funext fun i ↦ Fin.elim0 i⟩,
        continuous_pi fun i ↦ Fin.elim0 i, continuous_const⟩⟩
    · exact ⟨⟨⟨fun x _ ↦ onePointToComplex (x.1.1 0),
        fun z ↦ ⟨⟨![(z 0 : OnePoint ℂ), OnePoint.infty], Or.inl rfl⟩,
          ⟨OnePoint.coe_ne_infty (z 0), rfl⟩⟩,
        fun x ↦ Subtype.ext <| Subtype.ext <| funext fun i ↦ by
          fin_cases i
          · cases h : x.1.1 0 with | infty => exact absurd h x.2.1 | coe _ => simp [h]
          · simp [x.2.2],
        fun _ ↦ funext fun i ↦ by rw [Fin.eq_zero i]; rfl⟩,
        continuous_pi fun _ ↦ continuous_iff_continuousAt.mpr fun x ↦
          ContinuousAt.comp (g := onePointToComplex) (continuousAt_onePointToComplex x.2.1)
            (((continuous_apply (0 : Fin 2)).comp continuous_subtype_val).comp
              continuous_subtype_val).continuousAt,
        Continuous.subtype_mk (Continuous.subtype_mk (continuous_pi fun i ↦ by
          fin_cases i
          · exact OnePoint.continuous_coe.comp (continuous_apply 0)
          · exact continuous_const) _) _⟩⟩
  frontier α := by
    fin_cases α
    · rw [(isClosed_eq continuous_subtype_val continuous_const).closure_eq, Set.sdiff_self]
      exact empty_subset _
    · rw [(isClosed_eq continuous_subtype_val continuous_const).closure_eq, Set.sdiff_self]
      exact empty_subset _
    · rintro x ⟨_, hx2⟩; rcases x.2 with h1 | hpt
      · have h0 : x.1 0 = OnePoint.infty := by_contra fun hne ↦ hx2 ⟨hne, h1⟩
        exact mem_iUnion₂.mpr ⟨(0 : Fin 3), Nat.zero_lt_one,
          funext fun i ↦ by fin_cases i <;> simpa using (by assumption)⟩
      · exact mem_iUnion₂.mpr ⟨(1 : Fin 3), Nat.zero_lt_one, hpt⟩

/-- **Sharpness Counterexample (Dropping Irreducibility)**: on `p1UnionPoint`,
`p1UnionPointStratification` fails `HasStratumLefschetzModule`. -/
theorem not_hasStratumLefschetzModule_reducible :
    ¬ AffineStratification.HasStratumLefschetzModule p1UnionPointStratification := fun hIH ↦ by
  have hle := hIH.strataCount_le (i := 0) (j := 1) (by decide) (by decide)
  have hc0 : p1UnionPointStratification.strataCount 0 = 2 := by
    change ({α : Fin 3 | p1UnionPointStratification.stratDim α = 0} : Set (Fin 3)).ncard = 2
    rw [show ({α : Fin 3 | p1UnionPointStratification.stratDim α = 0} : Set (Fin 3)) =
      {(0 : Fin 3), (1 : Fin 3)} from by
        ext α; fin_cases α <;> simp [p1UnionPointStratification], Set.ncard_pair (by decide)]
  have hc1 : p1UnionPointStratification.strataCount 1 = 1 := by
    change ({α : Fin 3 | p1UnionPointStratification.stratDim α = 1} : Set (Fin 3)).ncard = 1
    rw [show ({α : Fin 3 | p1UnionPointStratification.stratDim α = 1} : Set (Fin 3)) =
      {(2 : Fin 3)} from by ext α; fin_cases α <;> simp [p1UnionPointStratification],
      Set.ncard_singleton]
  omega

/-- Standard `2`-cell affine stratification of the non-compact surface `ℂ × ℙ¹(ℂ)`. -/
@[expose]
def affineLineProdP1Stratification :
    _root_.AffineStratification.{0, 0} (ℂ × (Set.univ : Set (Fin 1 → OnePoint ℂ))) 2 where
  Index := Fin 2; finiteIndex := inferInstance
  strata | 0 => {p | p.2.1 0 = OnePoint.infty} | 1 => {p | p.2.1 0 ≠ OnePoint.infty}
  stratDim | 0 => 1 | 1 => 2; stratDim_le α := by fin_cases α <;> decide
  pairwiseDisjoint α β hne := by
    fin_cases α <;> fin_cases β <;>
      first | exact absurd rfl hne | exact Set.disjoint_left.mpr fun _ h0 h1 ↦ by simp_all
  iUnion_strata := by
    ext p; simp only [mem_iUnion, mem_univ, iff_true]
    exact (em (p.2.1 0 = OnePoint.infty)).elim (fun h ↦ ⟨0, h⟩) (fun h ↦ ⟨1, h⟩)
  homeomorph_affine α := by
    fin_cases α
    · exact ⟨⟨⟨fun p _ ↦ p.1.1, fun z ↦ ⟨(z 0, ⟨fun _ ↦ OnePoint.infty, mem_univ _⟩), rfl⟩,
        fun p ↦ Subtype.ext <| Prod.ext rfl <| Subtype.ext <| funext fun i ↦ by
          rw [Fin.eq_zero i]; exact p.2.symm,
        fun _ ↦ funext fun i ↦ by rw [Fin.eq_zero i]⟩,
        continuous_pi fun _ ↦ continuous_fst.comp continuous_subtype_val,
        Continuous.subtype_mk ((continuous_apply 0).prodMk continuous_const) _⟩⟩
    · exact ⟨⟨⟨fun p ↦ ![p.1.1, onePointToComplex (p.1.2.1 0)],
        fun z ↦ ⟨(z 0, ⟨fun _ ↦ (z 1 : OnePoint ℂ), mem_univ _⟩), OnePoint.coe_ne_infty (z 1)⟩,
        fun p ↦ Subtype.ext <| Prod.ext rfl <| Subtype.ext <| funext fun i ↦ by
          rw [Fin.eq_zero i]
          cases h : p.1.2.1 0 with | infty => exact absurd h p.2 | coe _ => simp [h],
        fun z ↦ funext fun i ↦ by fin_cases i <;> rfl⟩,
        continuous_pi fun i ↦ by
          fin_cases i
          · exact continuous_fst.comp continuous_subtype_val
          · refine continuous_iff_continuousAt.mpr fun p ↦
              ContinuousAt.comp (g := onePointToComplex) (continuousAt_onePointToComplex p.2)
                (((continuous_apply (0 : Fin 1)).comp continuous_subtype_val).comp
                  (continuous_snd.comp continuous_subtype_val)).continuousAt,
        Continuous.subtype_mk ((continuous_apply 0).prodMk
          (Continuous.subtype_mk (continuous_pi fun _ ↦
            OnePoint.continuous_coe.comp (continuous_apply 1)) _)) _⟩⟩
  frontier α := by
    fin_cases α
    · have hcl : IsClosed {p : ℂ × (Set.univ : Set (Fin 1 → OnePoint ℂ)) |
          p.2.1 0 = OnePoint.infty} :=
        isClosed_eq (((continuous_apply 0).comp continuous_subtype_val).comp continuous_snd)
          continuous_const
      rw [hcl.closure_eq, Set.sdiff_self]; exact empty_subset _
    · rintro p ⟨_, hp1⟩; exact mem_iUnion₂.mpr ⟨(0 : Fin 2), by decide, not_ne_iff.mp hp1⟩

/-- **Negative Witness for `HasCellularRationalCohomology`** (under standard Lean axioms). -/
theorem not_hasCellularRationalCohomology_affineLineProdP1 :
    ¬ AffineStratification.HasCellularRationalCohomology affineLineProdP1Stratification := by
  intro hcell
  let heq : ContinuousMap.HomotopyEquiv (ℂ × (Set.univ : Set (Fin 1 → OnePoint ℂ)))
      (Set.univ : Set (Fin 1 → OnePoint ℂ)) :=
    ⟨⟨Prod.snd, continuous_snd⟩, ⟨fun y ↦ (0, y), continuous_const.prodMk continuous_id⟩,
      ⟨⟨⟨fun q ↦ (((q.1 : ℝ) : ℂ) * q.2.1, q.2.2),
        ((Complex.continuous_ofReal.comp (continuous_subtype_val.comp continuous_fst)).mul
          (continuous_fst.comp continuous_snd)).prodMk (continuous_snd.comp continuous_snd)⟩,
        fun _ ↦ by simp, fun _ ↦ by simp⟩⟩,
      ⟨ContinuousMap.Homotopy.refl _⟩⟩
  have hb0 : rationalCohomologyBetti (ℂ × (Set.univ : Set (Fin 1 → OnePoint ℂ))) 0 = 1 := by
    rw [heq.rationalCohomologyBetti_eq 0, hasCellularRationalCohomology_p1.2.2 0,
      p1AffineStratification_strataCount]; simp
  have hc0 : affineLineProdP1Stratification.strataCount 0 = 0 := by
    change ({α : Fin 2 | affineLineProdP1Stratification.stratDim α = 0} : Set (Fin 2)).ncard = 0
    rw [show ({α : Fin 2 | affineLineProdP1Stratification.stratDim α = 0} : Set (Fin 2)) = ∅ from by
        ext α; fin_cases α <;> simp [affineLineProdP1Stratification], Set.ncard_empty]
  have h0 := hcell.2.2 0; rw [hb0, hc0] at h0; exact one_ne_zero h0

/-- Negative nontrivial witness for `AffineStratification.HasCellularRationalCohomology`. -/
theorem exists_nontrivial_not_hasCellularRationalCohomology :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : Nontrivial X) (d : ℕ)
      (S : _root_.AffineStratification.{0, 0} X d) (_ : Nontrivial S.Index),
      ¬ AffineStratification.HasCellularRationalCohomology S :=
  ⟨ℂ × (Set.univ : Set (Fin 1 → OnePoint ℂ)), inferInstance,
    ⟨(0, ⟨fun _ ↦ OnePoint.infty, mem_univ _⟩), (1, ⟨fun _ ↦ OnePoint.infty, mem_univ _⟩),
      fun h ↦ zero_ne_one (congrArg Prod.fst h)⟩,
    2, affineLineProdP1Stratification, (⟨0, 1, by decide⟩ : Nontrivial (Fin 2)),
    not_hasCellularRationalCohomology_affineLineProdP1⟩

end Sharpness
end MultiprojectiveAndSchubert
end PaperLib
