module

public import PaperLib.Probability.Copula.Multivariate.Density
public import PaperLib.Probability.Distributions.BernsteinMixture

import Mathlib.Analysis.SpecialFunctions.Bernstein

/-!
# Multivariate Bernstein–Kantorovich Copula Sieve and Uniform Density Approximation

This module formalizes the multivariate Bernstein–Kantorovich copula density sieve under standard
Lean axioms: the constrained weight simplex `ProbabilityTheory.IsBernsteinCopulaWeights`, the
smooth Bernstein–Beta mixture density `ProbabilityTheory.bernsteinKantorovichPDF` and its bundled
`MultivariateCopulaDensity d` constructor `ProbabilityTheory.bernsteinKantorovichCopulaDensity`,
canonical specializations recovering the independence and bivariate Farlie–Gumbel–Morgenstern (FGM)
copula densities, hyperrectangle grid cell weights `ProbabilityTheory.copulaGridHyperrectWeights`
from any `d`-copula (`d ≥ 1`), the tensor-product Bernstein operator
`ProbabilityTheory.bernsteinKantorovichApprox`, and uniform convergence on `[0, 1]ᵈ` for both the
tensor-product Bernstein approximation and the Bernstein–Kantorovich copula density sieve of any
continuous copula density.

## Main declarations

* `ProbabilityTheory.IsBernsteinCopulaWeights`,
  `ProbabilityTheory.isBernsteinCopulaWeights_indep`,
  `ProbabilityTheory.IsBernsteinCopulaWeights.mix`: Bernstein–Kantorovich weight simplex with
  uniform `(d - 1)`-dimensional marginal slice constraints, independence weights, and convexity.
* `ProbabilityTheory.bernsteinKantorovichPDF`,
  `ProbabilityTheory.bernsteinKantorovichCopulaDensity`,
  `ProbabilityTheory.isMultivariateCopulaDensity_bernsteinKantorovichPDF`,
  `ProbabilityTheory.bernsteinKantorovichCopulaDensity_indep`,
  `ProbabilityTheory.bernsteinKantorovichCopulaDensity_two_eq_fgm`: Bernstein–Kantorovich copula
  density, `C^∞` smoothness, `[0, Jᵈ]` and interior positivity bounds, copula density verification,
  and exact realizations of independence and bivariate FGM densities.
* `ProbabilityTheory.copulaGridHyperrectWeights`,
  `ProbabilityTheory.isBernsteinCopulaWeights_copulaGridHyperrectWeights`: hyperrectangle cell
  weights extracted from a `MultivariateCopula d` (`d ≥ 1`) and verification of the Bernstein
  copula weight constraints via `C.measure`.
* `ProbabilityTheory.bernsteinKantorovichApprox`,
  `ProbabilityTheory.tendstoUniformlyOn_bernsteinKantorovichApprox`,
  `ProbabilityTheory.tendstoUniformlyOn_bernsteinKantorovichPDF`: multivariate tensor-product
  Bernstein approximation and uniform convergence of the Bernstein–Kantorovich density sieve on
  `copulaUnitCube (Fin d)` (`d ≥ 1`) for continuous copula densities.
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology unitInterval

namespace ProbabilityTheory

/-! ### Private Combinatorial and Integration Helpers -/

private lemma sum_univ_splitInsert {d : ℕ} {α : Type*} [Fintype α] (ℓ : Fin d)
    (f : (Fin d → α) → ℝ) :
    ∑ v : Fin d → α, f v =
      ∑ k : α, ∑ w : {j : Fin d // j ≠ ℓ} → α, f (splitInsert ℓ k w) := by
  classical
  let e : α × ({j : Fin d // j ≠ ℓ} → α) ≃ (Fin d → α) :=
    (Equiv.piSplitAt ℓ (fun _ : Fin d ↦ α)).symm
  rw [← Fintype.sum_equiv e (fun p ↦ f (splitInsert ℓ p.1 p.2)) f (fun p ↦ by
      simp only [e, splitInsert_eq_piSplitAt_symm]),
    Fintype.sum_prod_type]

private lemma prod_splitInsert_fun {d : ℕ} {α : Type*} (ℓ : Fin d) (t : α)
    (w : {j : Fin d // j ≠ ℓ} → α) (φ : Fin d → α → ℝ) :
    (∏ i : Fin d, φ i (splitInsert ℓ t w i)) =
      φ ℓ t * ∏ j : {j : Fin d // j ≠ ℓ}, φ j.1 (w j) := by
  rw [← Finset.mul_prod_erase Finset.univ (fun i : Fin d ↦ φ i (splitInsert ℓ t w i))
    (Finset.mem_univ ℓ), splitInsert_self]
  congr 1
  refine Finset.prod_bij
    (fun (i : Fin d) hi ↦ (⟨i, (Finset.mem_erase.mp hi).1⟩ : {j : Fin d // j ≠ ℓ}))
    ?_ ?_ ?_ ?_
  · intro _ _; exact Finset.mem_univ _
  · intro a₁ _ a₂ _ h; simpa [Subtype.ext_iff] using h
  · intro b _; exact ⟨b.1, Finset.mem_erase.mpr ⟨b.2, Finset.mem_univ _⟩, rfl⟩
  · intro i hi; simp [splitInsert_of_ne ℓ t w (Finset.mem_erase.mp hi).1]

private lemma sum_univ_bernsteinBetaPDFReal_fin (J : ℕ) [NeZero J] (t : ℝ) :
    ∑ k : Fin J, bernsteinBetaPDFReal (J - 1) (k : ℕ) t = (J : ℝ) := by
  have h := sum_range_bernsteinBetaPDFReal (J - 1) t
  rw [Nat.sub_add_cancel (NeZero.pos J), Nat.cast_pred (NeZero.pos J)] at h
  rw [Fin.sum_univ_eq_sum_range (fun k ↦ bernsteinBetaPDFReal (J - 1) k t)]
  linarith

private lemma fin_coe_add_one_pred {J : ℕ} [NeZero J] : ((J - 1 : ℕ) : ℝ) + 1 = (J : ℝ) := by
  rw [Nat.cast_pred (NeZero.pos J)]
  ring

private lemma fin2_cases (i : Fin 2) : i = 0 ∨ i = 1 := by
  fin_cases i
  · exact Or.inl rfl
  · exact Or.inr rfl

private lemma sum_fin2_fun {α : Type*} [Fintype α] (g : (Fin 2 → α) → ℝ) :
    ∑ v : Fin 2 → α, g v =
      ∑ a : α, ∑ b : α, g (fun i : Fin 2 ↦ if i = 0 then a else b) := by
  let e : α × α ≃ (Fin 2 → α) :=
    { toFun := fun p i ↦ if i = 0 then p.1 else p.2
      invFun := fun v ↦ (v 0, v 1)
      left_inv := fun ⟨a, b⟩ ↦ by ext <;> simp
      right_inv := fun v ↦ by
        ext i
        rcases fin2_cases i with rfl | rfl <;> simp }
  rw [← Fintype.sum_equiv e (fun p ↦ g (e p)) g (fun _ ↦ rfl), Fintype.sum_prod_type]
  rfl

private lemma integrable_and_integral_finset_sum_real {α ι : Type*} [MeasurableSpace α]
    {μ : Measure α} (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ ∧ ∫ x, (∑ i ∈ s, f i x) ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    obtain ⟨ht_int, ht_eq⟩ := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have ha_int := hf a (Finset.mem_insert_self a t)
    simp only [Finset.sum_insert ha]
    exact ⟨ha_int.add ht_int, by rw [integral_add ha_int ht_int, ht_eq]⟩

private lemma integral_finset_sum_real {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, (∑ i ∈ s, f i x) ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ :=
  (integrable_and_integral_finset_sum_real s hf).2

/-! ### 1. Bernstein–Kantorovich Weight Simplex and Marginal Constraints -/

section Weights

/-- Predicate asserting that `ω : (Fin d → Fin J) → ℝ` is a valid **Bernstein–Kantorovich copula
weight array**: nonnegative, summing to `1`, and having uniform `(d - 1)`-dimensional marginal
sums equal to `J⁻¹` along every coordinate `ℓ` and level `k`. -/
def IsBernsteinCopulaWeights (d J : ℕ) (ω : (Fin d → Fin J) → ℝ) : Prop :=
  (∀ v, 0 ≤ ω v) ∧ (∑ v : Fin d → Fin J, ω v = 1) ∧
    ∀ (ℓ : Fin d) (k : Fin J),
      ∑ w : {j : Fin d // j ≠ ℓ} → Fin J, ω (splitInsert ℓ k w) = (J : ℝ)⁻¹

/-- Definitional unfolding of `ProbabilityTheory.IsBernsteinCopulaWeights`. -/
theorem isBernsteinCopulaWeights_def (d J : ℕ) (ω : (Fin d → Fin J) → ℝ) :
    IsBernsteinCopulaWeights d J ω =
      ((∀ v, 0 ≤ ω v) ∧ (∑ v : Fin d → Fin J, ω v = 1) ∧
        ∀ (ℓ : Fin d) (k : Fin J),
          ∑ w : {j : Fin d // j ≠ ℓ} → Fin J, ω (splitInsert ℓ k w) = (J : ℝ)⁻¹) :=
  (rfl)

/-- Characterization equivalence for `ProbabilityTheory.IsBernsteinCopulaWeights`. -/
@[simp, grind =]
theorem isBernsteinCopulaWeights_iff {d J : ℕ} {ω : (Fin d → Fin J) → ℝ} :
    IsBernsteinCopulaWeights d J ω ↔
      (∀ v, 0 ≤ ω v) ∧ (∑ v : Fin d → Fin J, ω v = 1) ∧
        ∀ (ℓ : Fin d) (k : Fin J),
          ∑ w : {j : Fin d // j ≠ ℓ} → Fin J, ω (splitInsert ℓ k w) = (J : ℝ)⁻¹ :=
  Iff.rfl

namespace IsBernsteinCopulaWeights

/-- Every weight in a Bernstein–Kantorovich copula weight array is nonnegative. -/
theorem nonneg {d J : ℕ} {ω : (Fin d → Fin J) → ℝ} (hω : IsBernsteinCopulaWeights d J ω)
    (v : Fin d → Fin J) : 0 ≤ ω v :=
  hω.1 v

/-- The weights in a Bernstein–Kantorovich copula weight array sum to `1`. -/
theorem sum_eq_one {d J : ℕ} {ω : (Fin d → Fin J) → ℝ} (hω : IsBernsteinCopulaWeights d J ω) :
    ∑ v : Fin d → Fin J, ω v = 1 :=
  hω.2.1

/-- Summing a Bernstein–Kantorovich weight array over all complementary coordinates `{j ≠ ℓ}`
at fixed level `k : Fin J` yields `(J : ℝ)⁻¹`. -/
theorem marginal_sum {d J : ℕ} {ω : (Fin d → Fin J) → ℝ} (hω : IsBernsteinCopulaWeights d J ω)
    (ℓ : Fin d) (k : Fin J) :
    ∑ w : {j : Fin d // j ≠ ℓ} → Fin J, ω (splitInsert ℓ k w) = (J : ℝ)⁻¹ :=
  hω.2.2 ℓ k

/-- Every weight in a Bernstein–Kantorovich copula weight array is at most `1`. -/
theorem le_one {d J : ℕ} {ω : (Fin d → Fin J) → ℝ} (hω : IsBernsteinCopulaWeights d J ω)
    (v : Fin d → Fin J) : ω v ≤ 1 :=
  hω.sum_eq_one ▸ Finset.single_le_sum (fun u _ ↦ hω.nonneg u) (Finset.mem_univ v)

/-- Every Bernstein–Kantorovich copula weight array is a finite probability distribution on
`Fin d → Fin J`. -/
theorem isProbDist {d J : ℕ} {ω : (Fin d → Fin J) → ℝ} (hω : IsBernsteinCopulaWeights d J ω) :
    IsProbDist ω :=
  ⟨hω.nonneg, hω.sum_eq_one⟩

/-- Convex combinations `(1 - t) ω₁ + t ω₂` (`t ∈ unitInterval`) preserve
`IsBernsteinCopulaWeights`. -/
theorem mix {d J : ℕ} {t : unitInterval} {ω₁ ω₂ : (Fin d → Fin J) → ℝ}
    (h₁ : IsBernsteinCopulaWeights d J ω₁) (h₂ : IsBernsteinCopulaWeights d J ω₂) :
    IsBernsteinCopulaWeights d J (fun v ↦ (1 - (t : ℝ)) * ω₁ v + (t : ℝ) * ω₂ v) := by
  refine ⟨fun v ↦ add_nonneg (mul_nonneg (unitInterval.one_sub_nonneg t) (h₁.nonneg v))
      (mul_nonneg (unitInterval.nonneg t) (h₂.nonneg v)), ?_, fun ℓ k ↦ ?_⟩
  · simp only [Finset.sum_add_distrib, ← Finset.mul_sum, h₁.sum_eq_one, h₂.sum_eq_one]
    ring
  · simp only [Finset.sum_add_distrib, ← Finset.mul_sum, h₁.marginal_sum ℓ k, h₂.marginal_sum ℓ k]
    ring

end IsBernsteinCopulaWeights

/-- The uniform **independence weights** `ω v = J⁻ᵈ` satisfy `IsBernsteinCopulaWeights d J` for
every `d : ℕ` and `J ≥ 1` (`[NeZero J]`). -/
theorem isBernsteinCopulaWeights_indep (d J : ℕ) [NeZero J] :
    IsBernsteinCopulaWeights d J (fun _ : Fin d → Fin J ↦ ((J : ℝ) ^ d)⁻¹) := by
  have hJ_pos : (0 : ℝ) < (J : ℝ) := Nat.cast_pos.mpr (NeZero.pos J)
  refine ⟨fun _ ↦ by positivity, ?_, fun ℓ k ↦ ?_⟩
  · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_pow]
    exact mul_inv_cancel₀ (pow_ne_zero d hJ_pos.ne')
  · have hcard : Fintype.card {j : Fin d // j ≠ ℓ} = d - 1 := by simp
    have hd1 : 1 ≤ d := Nat.pos_of_ne_zero fun h ↦ by subst h; exact Fin.elim0 ℓ
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, hcard,
      nsmul_eq_mul, Nat.cast_pow]
    rw [← Nat.sub_add_cancel hd1, pow_succ, Nat.add_sub_cancel]
    field_simp [hJ_pos.ne']

end Weights

/-! ### 2. Bernstein–Kantorovich Copula Density Sieve and Canonical Examples -/

section BernsteinKantorovichDensity

/-- The **Bernstein–Kantorovich copula density** associated to weight array
`ω : (Fin d → Fin J) → ℝ`:
`∑ v, ω v * ∏ ℓ, bernsteinBetaPDFReal (J - 1) (v ℓ) (u ℓ)`. -/
def bernsteinKantorovichPDF {d J : ℕ} (ω : (Fin d → Fin J) → ℝ) (u : Fin d → ℝ) : ℝ :=
  ∑ v : Fin d → Fin J, ω v * ∏ ℓ : Fin d, bernsteinBetaPDFReal (J - 1) (v ℓ : ℕ) (u ℓ)

/-- Definitional unfolding of `ProbabilityTheory.bernsteinKantorovichPDF`. -/
theorem bernsteinKantorovichPDF_def {d J : ℕ} (ω : (Fin d → Fin J) → ℝ) :
    bernsteinKantorovichPDF ω = fun u : Fin d → ℝ ↦
      ∑ v : Fin d → Fin J, ω v * ∏ ℓ : Fin d, bernsteinBetaPDFReal (J - 1) (v ℓ : ℕ) (u ℓ) :=
  (rfl)

/-- Pointwise evaluation of `ProbabilityTheory.bernsteinKantorovichPDF`. -/
@[simp, grind =]
theorem bernsteinKantorovichPDF_apply {d J : ℕ} (ω : (Fin d → Fin J) → ℝ) (u : Fin d → ℝ) :
    bernsteinKantorovichPDF ω u =
      ∑ v : Fin d → Fin J, ω v * ∏ ℓ : Fin d, bernsteinBetaPDFReal (J - 1) (v ℓ : ℕ) (u ℓ) :=
  (rfl)

/-- Explicit factored polynomial form of `bernsteinKantorovichPDF` for `J ≥ 1` (`[NeZero J]`):
`Jᵈ * ∑ v, ω v * ∏ ℓ, choose (J - 1) (v ℓ) * (u ℓ)^(v ℓ) * (1 - u ℓ)^(J - 1 - v ℓ)`. -/
theorem bernsteinKantorovichPDF_eq_pow_mul_sum {d J : ℕ} [NeZero J] (ω : (Fin d → Fin J) → ℝ)
    (u : Fin d → ℝ) :
    bernsteinKantorovichPDF ω u =
      (J : ℝ) ^ d * ∑ v : Fin d → Fin J,
        ω v * ∏ ℓ : Fin d,
          ((J - 1).choose (v ℓ : ℕ) : ℝ) * (u ℓ) ^ (v ℓ : ℕ) *
            (1 - u ℓ) ^ (J - 1 - (v ℓ : ℕ)) := by
  rw [bernsteinKantorovichPDF_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  have hprod :
      (∏ ℓ : Fin d, bernsteinBetaPDFReal (J - 1) (v ℓ : ℕ) (u ℓ)) =
        (J : ℝ) ^ d * ∏ ℓ : Fin d,
          ((J - 1).choose (v ℓ : ℕ) : ℝ) * (u ℓ) ^ (v ℓ : ℕ) *
            (1 - u ℓ) ^ (J - 1 - (v ℓ : ℕ)) := by
    have hterm (ℓ : Fin d) :
        bernsteinBetaPDFReal (J - 1) (v ℓ : ℕ) (u ℓ) =
          (J : ℝ) *
            (((J - 1).choose (v ℓ : ℕ) : ℝ) * (u ℓ) ^ (v ℓ : ℕ) *
              (1 - u ℓ) ^ (J - 1 - (v ℓ : ℕ))) := by
      rw [bernsteinBetaPDFReal_apply, fin_coe_add_one_pred]
      ring
    simp_rw [hterm, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [hprod]
  ring

/-- `bernsteinKantorovichPDF ω` is `C^n` smooth (including `C^∞` and analytic `ω`) on `Fin d → ℝ`
for every `n : WithTop ℕ∞`. -/
theorem contDiff_bernsteinKantorovichPDF {d J : ℕ} (ω : (Fin d → Fin J) → ℝ) (n : WithTop ℕ∞) :
    ContDiff ℝ n (bernsteinKantorovichPDF ω) := by
  rw [bernsteinKantorovichPDF_def]
  refine ContDiff.sum fun v _ ↦ contDiff_const.mul ?_
  have hprod (s : Finset (Fin d)) :
      ContDiff ℝ n (fun u : Fin d → ℝ ↦ ∏ ℓ ∈ s, bernsteinBetaPDFReal (J - 1) (v ℓ : ℕ) (u ℓ)) := by
    induction s using Finset.induction_on with
    | empty => simp [contDiff_const]
    | @insert ℓ t hℓ ih =>
      simp_rw [Finset.prod_insert hℓ]
      exact ((contDiff_bernsteinBetaPDFReal (J - 1) (v ℓ : ℕ) n).comp
        (ContinuousLinearMap.proj ℓ).contDiff).mul ih
  exact hprod Finset.univ

/-- `bernsteinKantorovichPDF ω` is continuous everywhere on `Fin d → ℝ`. -/
theorem continuous_bernsteinKantorovichPDF {d J : ℕ} (ω : (Fin d → Fin J) → ℝ) :
    Continuous (bernsteinKantorovichPDF ω) :=
  (contDiff_bernsteinKantorovichPDF ω 0).continuous

/-- Nonnegativity of `bernsteinKantorovichPDF ω` on `copulaUnitCube (Fin d)` for nonnegative
weights. -/
theorem bernsteinKantorovichPDF_nonneg_of_mem_copulaUnitCube {d J : ℕ}
    {ω : (Fin d → Fin J) → ℝ} (hω : ∀ v, 0 ≤ ω v) {u : Fin d → ℝ}
    (hu : u ∈ copulaUnitCube (Fin d)) :
    0 ≤ bernsteinKantorovichPDF ω u := by
  rw [bernsteinKantorovichPDF_apply]
  refine Finset.sum_nonneg fun v _ ↦ mul_nonneg (hω v) (Finset.prod_nonneg fun ℓ _ ↦ ?_)
  exact bernsteinBetaPDFReal_nonneg (J - 1) (v ℓ : ℕ) (mem_copulaUnitCube_iff.mp hu ℓ)

/-- Uniform upper bound `bernsteinKantorovichPDF ω u ≤ Jᵈ` on `copulaUnitCube (Fin d)` for any
probability distribution `ω` on `Fin d → Fin J`. -/
theorem bernsteinKantorovichPDF_le_of_mem_copulaUnitCube {d J : ℕ}
    {ω : (Fin d → Fin J) → ℝ} (hω : IsProbDist ω) {u : Fin d → ℝ}
    (hu : u ∈ copulaUnitCube (Fin d)) :
    bernsteinKantorovichPDF ω u ≤ (J : ℝ) ^ d := by
  by_cases hJ : J = 0
  · subst hJ
    rcases d with _ | d
    · rw [bernsteinKantorovichPDF_apply]
      simpa using hω.sum_eq_one.le
    · have hemp : IsEmpty (Fin (d + 1) → Fin 0) :=
        ⟨fun f ↦ Fin.elim0 (f ⟨0, Nat.succ_pos d⟩)⟩
      have h0 : ∑ v : Fin (d + 1) → Fin 0, ω v = 0 := by simp
      linarith [hω.sum_eq_one]
  · let _ : NeZero J := ⟨hJ⟩
    rw [bernsteinKantorovichPDF_apply]
    have hprod_le (v : Fin d → Fin J) :
        (∏ ℓ : Fin d, bernsteinBetaPDFReal (J - 1) (v ℓ : ℕ) (u ℓ)) ≤ (J : ℝ) ^ d := by
      calc (∏ ℓ : Fin d, bernsteinBetaPDFReal (J - 1) (v ℓ : ℕ) (u ℓ))
          ≤ ∏ _ℓ : Fin d, (J : ℝ) :=
            Finset.prod_le_prod₀
              (fun ℓ _ ↦ bernsteinBetaPDFReal_nonneg (J - 1) (v ℓ : ℕ)
                (mem_copulaUnitCube_iff.mp hu ℓ))
              fun ℓ _ ↦ (bernsteinBetaPDFReal_le (J - 1) (v ℓ : ℕ)
                (mem_copulaUnitCube_iff.mp hu ℓ)).trans_eq fin_coe_add_one_pred
        _ = (J : ℝ) ^ d := by simp
    calc ∑ v : Fin d → Fin J, ω v * ∏ ℓ : Fin d, bernsteinBetaPDFReal (J - 1) (v ℓ : ℕ) (u ℓ)
        ≤ ∑ v : Fin d → Fin J, ω v * (J : ℝ) ^ d :=
          Finset.sum_le_sum fun v _ ↦ mul_le_mul_of_nonneg_left (hprod_le v) (hω.nonneg v)
      _ = (J : ℝ) ^ d := by rw [← Finset.sum_mul, hω.sum_eq_one, one_mul]

/-- Strict interior positivity `0 < bernsteinKantorovichPDF ω u` on `copulaOpenCube (Fin d)`
when `ω` is a probability distribution on `Fin d → Fin J`. -/
theorem bernsteinKantorovichPDF_pos_of_mem_copulaOpenCube {d J : ℕ}
    {ω : (Fin d → Fin J) → ℝ} (hω : IsProbDist ω) {u : Fin d → ℝ}
    (hu : u ∈ copulaOpenCube (Fin d)) :
    0 < bernsteinKantorovichPDF ω u := by
  obtain ⟨v₀, hv₀⟩ := hω.exists_pos
  have hu_icc := mem_copulaUnitCube_iff.mp (copulaOpenCube_subset_copulaUnitCube (Fin d) hu)
  have hu_ioo := mem_copulaOpenCube_iff.mp hu
  rw [bernsteinKantorovichPDF_apply]
  refine Finset.sum_pos' (fun v _ ↦ mul_nonneg (hω.nonneg v) (Finset.prod_nonneg fun ℓ _ ↦
      bernsteinBetaPDFReal_nonneg (J - 1) (v ℓ : ℕ) (hu_icc ℓ))) ?_
  refine ⟨v₀, Finset.mem_univ v₀, mul_pos hv₀ (Finset.prod_pos fun ℓ _ ↦ ?_)⟩
  exact bernsteinBetaPDFReal_pos (Nat.le_pred_of_lt (v₀ ℓ).isLt) (hu_ioo ℓ)

/-- Marginal slice integral identity for `bernsteinKantorovichPDF`: integrating out the
`(d - 1)` coordinates `{j ≠ ℓ}` against `unitCubeMeasure` yields the `ℓ`-th marginal
Bernstein–Beta mixture density at every `t : ℝ`. -/
theorem integral_bernsteinKantorovichPDF_splitInsert {d J : ℕ}
    (ω : (Fin d → Fin J) → ℝ) (ℓ : Fin d) (t : ℝ) :
    ∫ w, bernsteinKantorovichPDF ω (splitInsert ℓ t w)
        ∂unitCubeMeasure {j : Fin d // j ≠ ℓ} =
      ∑ k : Fin J,
        (∑ w : {j : Fin d // j ≠ ℓ} → Fin J, ω (splitInsert ℓ k w)) *
          bernsteinBetaPDFReal (J - 1) (k : ℕ) t := by
  simp_rw [bernsteinKantorovichPDF_apply]
  have hint (v : Fin d → Fin J) :
      Integrable
        (fun w : {j : Fin d // j ≠ ℓ} → ℝ ↦
          ω v * ∏ i : Fin d, bernsteinBetaPDFReal (J - 1) (v i : ℕ) (splitInsert ℓ t w i))
        (unitCubeMeasure {j : Fin d // j ≠ ℓ}) := by
    have heq :
        (fun w : {j : Fin d // j ≠ ℓ} → ℝ ↦
            ω v * ∏ i : Fin d, bernsteinBetaPDFReal (J - 1) (v i : ℕ) (splitInsert ℓ t w i)) =
          fun w ↦
            (ω v * bernsteinBetaPDFReal (J - 1) (v ℓ : ℕ) t) *
              ∏ j : {j : Fin d // j ≠ ℓ}, bernsteinBetaPDFReal (J - 1) (v j.1 : ℕ) (w j) := by
      ext w
      rw [prod_splitInsert_fun ℓ t w (fun i s ↦ bernsteinBetaPDFReal (J - 1) (v i : ℕ) s)]
      ring
    rw [heq]
    refine Integrable.const_mul (integrable_prod_unitCubeMeasure fun j ↦ ?_) _
    exact (contDiff_bernsteinBetaPDFReal (J - 1) (v j.1 : ℕ) 0).continuous.continuousOn
      |>.integrableOn_Icc
  rw [integral_finset_sum_real Finset.univ fun v _ ↦ hint v]
  have hterm (v : Fin d → Fin J) :
      ∫ w : {j : Fin d // j ≠ ℓ} → ℝ,
          ω v * ∏ i : Fin d, bernsteinBetaPDFReal (J - 1) (v i : ℕ) (splitInsert ℓ t w i)
          ∂unitCubeMeasure {j : Fin d // j ≠ ℓ} =
        ω v * bernsteinBetaPDFReal (J - 1) (v ℓ : ℕ) t := by
    have heq :
        (fun w : {j : Fin d // j ≠ ℓ} → ℝ ↦
            ∏ i : Fin d, bernsteinBetaPDFReal (J - 1) (v i : ℕ) (splitInsert ℓ t w i)) =
          fun w ↦
            bernsteinBetaPDFReal (J - 1) (v ℓ : ℕ) t *
              ∏ j : {j : Fin d // j ≠ ℓ}, bernsteinBetaPDFReal (J - 1) (v j.1 : ℕ) (w j) := by
      ext w
      exact prod_splitInsert_fun ℓ t w (fun i s ↦ bernsteinBetaPDFReal (J - 1) (v i : ℕ) s)
    rw [integral_const_mul, heq, integral_const_mul,
      integral_prod_unitCubeMeasure
        (g := fun (j : {j : Fin d // j ≠ ℓ}) (s : ℝ) ↦
          bernsteinBetaPDFReal (J - 1) (v j.1 : ℕ) s)]
    have hprod1 :
        ∏ j : {j : Fin d // j ≠ ℓ},
            ∫ s in (0 : ℝ)..1, bernsteinBetaPDFReal (J - 1) (v j.1 : ℕ) s = 1 :=
      Finset.prod_eq_one fun j _ ↦
        integral_bernsteinBetaPDFReal_eq_one (Nat.le_pred_of_lt (v j.1).isLt)
    rw [hprod1, mul_one]
  simp_rw [hterm]
  rw [sum_univ_splitInsert ℓ (fun v ↦ ω v * bernsteinBetaPDFReal (J - 1) (v ℓ : ℕ) t)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [splitInsert_self, ← Finset.sum_mul]

/-- For valid Bernstein–Kantorovich copula weights `hω`, every marginal slice integral of
`bernsteinKantorovichPDF ω` equals `1` pointwise for all `t : ℝ`. -/
theorem integral_bernsteinKantorovichPDF_splitInsert_eq_one {d J : ℕ} [NeZero J]
    {ω : (Fin d → Fin J) → ℝ} (hω : IsBernsteinCopulaWeights d J ω) (ℓ : Fin d) (t : ℝ) :
    ∫ w, bernsteinKantorovichPDF ω (splitInsert ℓ t w)
        ∂unitCubeMeasure {j : Fin d // j ≠ ℓ} = 1 := by
  rw [integral_bernsteinKantorovichPDF_splitInsert]
  simp_rw [hω.marginal_sum ℓ]
  rw [← Finset.mul_sum, sum_univ_bernsteinBetaPDFReal_fin]
  exact inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (NeZero.ne J))

/-- Total integral of `bernsteinKantorovichPDF ω` over `unitCubeMeasure (Fin d)` equals
`∑ v, ω v`. -/
theorem integral_bernsteinKantorovichPDF {d J : ℕ} (ω : (Fin d → Fin J) → ℝ) :
    ∫ u, bernsteinKantorovichPDF ω u ∂unitCubeMeasure (Fin d) = ∑ v : Fin d → Fin J, ω v := by
  simp_rw [bernsteinKantorovichPDF_apply]
  have hint (v : Fin d → Fin J) :
      Integrable
        (fun u : Fin d → ℝ ↦ ω v * ∏ ℓ : Fin d, bernsteinBetaPDFReal (J - 1) (v ℓ : ℕ) (u ℓ))
        (unitCubeMeasure (Fin d)) :=
    (integrable_prod_unitCubeMeasure fun ℓ ↦
      (contDiff_bernsteinBetaPDFReal (J - 1) (v ℓ : ℕ) 0).continuous.continuousOn
        |>.integrableOn_Icc).const_mul _
  rw [integral_finset_sum_real Finset.univ fun v _ ↦ hint v]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [integral_const_mul,
    integral_prod_unitCubeMeasure (g := fun ℓ s ↦ bernsteinBetaPDFReal (J - 1) (v ℓ : ℕ) s)]
  have hprod1 : ∏ ℓ : Fin d, ∫ s in (0 : ℝ)..1, bernsteinBetaPDFReal (J - 1) (v ℓ : ℕ) s = 1 :=
    Finset.prod_eq_one fun ℓ _ ↦
      integral_bernsteinBetaPDFReal_eq_one (Nat.le_pred_of_lt (v ℓ).isLt)
  rw [hprod1, mul_one]

/-- Every Bernstein–Kantorovich weight array `ω` (`J ≥ 1`) induces a valid `d`-dimensional copula
density `bernsteinKantorovichPDF ω` for all `d : ℕ`. -/
theorem isMultivariateCopulaDensity_bernsteinKantorovichPDF {d J : ℕ} [NeZero J]
    {ω : (Fin d → Fin J) → ℝ} (hω : IsBernsteinCopulaWeights d J ω) :
    IsMultivariateCopulaDensity d (bernsteinKantorovichPDF ω) := by
  have hint : Integrable (bernsteinKantorovichPDF ω) (unitCubeMeasure (Fin d)) := by
    rw [unitCubeMeasure_eq_restrict_copulaUnitCube]
    exact (continuous_bernsteinKantorovichPDF ω).continuousOn.integrableOn_compact
      (isCompact_copulaUnitCube (Fin d))
  have hnn : 0 ≤ᵐ[unitCubeMeasure (Fin d)] bernsteinKantorovichPDF ω := by
    filter_upwards [ae_mem_copulaUnitCube (Fin d)] with u hu
    exact bernsteinKantorovichPDF_nonneg_of_mem_copulaUnitCube hω.nonneg hu
  have htot : ∫ u, bernsteinKantorovichPDF ω u ∂unitCubeMeasure (Fin d) = 1 := by
    rw [integral_bernsteinKantorovichPDF, hω.sum_eq_one]
  refine (isMultivariateCopulaDensity_iff d (bernsteinKantorovichPDF ω)).mpr
    ⟨hint, hnn, htot, fun ℓ ↦ ?_⟩
  exact Filter.Eventually.of_forall fun t ↦
    integral_bernsteinKantorovichPDF_splitInsert_eq_one hω ℓ t

/-- Bundled `MultivariateCopulaDensity d` constructed from a valid Bernstein–Kantorovich weight
array `ω` (`[NeZero J]`). -/
def bernsteinKantorovichCopulaDensity {d J : ℕ} [NeZero J] (ω : (Fin d → Fin J) → ℝ)
    (hω : IsBernsteinCopulaWeights d J ω) : MultivariateCopulaDensity d :=
  MultivariateCopulaDensity.ofIsMultivariateCopulaDensity (bernsteinKantorovichPDF ω)
    (isMultivariateCopulaDensity_bernsteinKantorovichPDF hω)

/-- Definitional unfolding of `ProbabilityTheory.bernsteinKantorovichCopulaDensity`. -/
theorem bernsteinKantorovichCopulaDensity_def {d J : ℕ} [NeZero J] (ω : (Fin d → Fin J) → ℝ)
    (hω : IsBernsteinCopulaWeights d J ω) :
    bernsteinKantorovichCopulaDensity ω hω =
      MultivariateCopulaDensity.ofIsMultivariateCopulaDensity (bernsteinKantorovichPDF ω)
        (isMultivariateCopulaDensity_bernsteinKantorovichPDF hω) :=
  (rfl)

/-- Pointwise evaluation of `ProbabilityTheory.bernsteinKantorovichCopulaDensity`. -/
@[simp, grind =]
theorem bernsteinKantorovichCopulaDensity_apply {d J : ℕ} [NeZero J] (ω : (Fin d → Fin J) → ℝ)
    (hω : IsBernsteinCopulaWeights d J ω) (u : Fin d → ℝ) :
    bernsteinKantorovichCopulaDensity ω hω u = bernsteinKantorovichPDF ω u :=
  MultivariateCopulaDensity.ofIsMultivariateCopulaDensity_apply _ _ u

/-- Uniform weights `ω v = J⁻ᵈ` recover `MultivariateCopulaDensity.indep d` for every `d` and
`J ≥ 1` (`[NeZero J]`). -/
theorem bernsteinKantorovichCopulaDensity_indep (d J : ℕ) [NeZero J] :
    bernsteinKantorovichCopulaDensity (fun _ : Fin d → Fin J ↦ ((J : ℝ) ^ d)⁻¹)
        (isBernsteinCopulaWeights_indep d J) =
      MultivariateCopulaDensity.indep d := by
  ext u
  rw [MultivariateCopulaDensity.toFun_eq_coe, MultivariateCopulaDensity.toFun_eq_coe,
    bernsteinKantorovichCopulaDensity_apply, bernsteinKantorovichPDF_apply,
    MultivariateCopulaDensity.indep_apply, ← Finset.mul_sum,
    ← Fintype.prod_sum (fun (ℓ : Fin d) (k : Fin J) ↦ bernsteinBetaPDFReal (J - 1) (k : ℕ) (u ℓ))]
  simp_rw [sum_univ_bernsteinBetaPDFReal_fin, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]
  exact inv_mul_cancel₀ (pow_ne_zero d (Nat.cast_ne_zero.mpr (NeZero.ne J)))

/-- The bivariate `2 × 2` FGM weight array `ω(v) = (1 + (-1)^(v 0 + v 1) * θ) / 4` satisfies
`IsBernsteinCopulaWeights 2 2` whenever `θ ∈ [-1, 1]`. -/
theorem isBernsteinCopulaWeights_fgm {θ : ℝ} (hθ : θ ∈ Set.Icc (-1 : ℝ) 1) :
    IsBernsteinCopulaWeights 2 2
      (fun v : Fin 2 → Fin 2 ↦ (1 + (-1 : ℝ) ^ ((v 0 : ℕ) + (v 1 : ℕ)) * θ) / 4) := by
  refine ⟨fun v ↦ ?_, ?_, fun ℓ k ↦ ?_⟩
  · have hv0 : (v 0 : ℕ) = 0 ∨ (v 0 : ℕ) = 1 := by omega
    have hv1 : (v 1 : ℕ) = 0 ∨ (v 1 : ℕ) = 1 := by omega
    rcases hv0 with h0 | h0 <;> rcases hv1 with h1 | h1 <;>
      simp only [h0, h1] <;> linarith [hθ.1, hθ.2]
  · rw [sum_fin2_fun (fun v : Fin 2 → Fin 2 ↦
      (1 + (-1 : ℝ) ^ ((v 0 : ℕ) + (v 1 : ℕ)) * θ) / 4)]
    simp only [Fin.sum_univ_two, Fin.val_zero, Fin.val_one, ↓reduceIte, Fin.one_eq_zero_iff,
      Nat.succ_ne_self]
    norm_num
    ring
  · dsimp only
    rcases fin2_cases ℓ with rfl | rfl
    · let j₁ : {j : Fin 2 // j ≠ 0} := ⟨1, by decide⟩
      have hj : ∀ j : {j : Fin 2 // j ≠ 0}, j = j₁ := fun ⟨j, hj⟩ ↦ by
        rcases fin2_cases j with rfl | rfl
        · exact (hj rfl).elim
        · rfl
      let _ : Unique {j : Fin 2 // j ≠ 0} := ⟨⟨j₁⟩, hj⟩
      simp only [splitInsert_self, splitInsert_of_ne 0 k _ (by decide : (1 : Fin 2) ≠ 0)]
      let e₁ : Fin 2 ≃ ({j : Fin 2 // j ≠ 0} → Fin 2) :=
        (Equiv.funUnique {j : Fin 2 // j ≠ 0} (Fin 2)).symm
      rw [← Fintype.sum_equiv e₁
        (fun c : Fin 2 ↦ (1 + (-1 : ℝ) ^ ((k : ℕ) + (c : ℕ)) * θ) / 4)
        (fun w : {j : Fin 2 // j ≠ 0} → Fin 2 ↦
          (1 + (-1 : ℝ) ^ ((k : ℕ) + (w ⟨1, by decide⟩ : ℕ)) * θ) / 4)
        (fun _ ↦ rfl), Fin.sum_univ_two]
      rcases fin2_cases k with rfl | rfl <;> norm_num <;> ring
    · let j₀ : {j : Fin 2 // j ≠ 1} := ⟨0, by decide⟩
      have hj : ∀ j : {j : Fin 2 // j ≠ 1}, j = j₀ := fun ⟨j, hj⟩ ↦ by
        rcases fin2_cases j with rfl | rfl
        · rfl
        · exact (hj rfl).elim
      let _ : Unique {j : Fin 2 // j ≠ 1} := ⟨⟨j₀⟩, hj⟩
      simp only [splitInsert_self, splitInsert_of_ne 1 k _ (by decide : (0 : Fin 2) ≠ 1)]
      let e₀ : Fin 2 ≃ ({j : Fin 2 // j ≠ 1} → Fin 2) :=
        (Equiv.funUnique {j : Fin 2 // j ≠ 1} (Fin 2)).symm
      rw [← Fintype.sum_equiv e₀
        (fun c : Fin 2 ↦ (1 + (-1 : ℝ) ^ ((c : ℕ) + (k : ℕ)) * θ) / 4)
        (fun w : {j : Fin 2 // j ≠ 1} → Fin 2 ↦
          (1 + (-1 : ℝ) ^ ((w ⟨0, by decide⟩ : ℕ) + (k : ℕ)) * θ) / 4)
        (fun _ ↦ rfl), Fin.sum_univ_two]
      rcases fin2_cases k with rfl | rfl <;> norm_num <;> ring

/-- For `d = 2`, `J = 2`, and the FGM weights `(1 + (-1)^(v 0 + v 1) * θ) / 4`,
`bernsteinKantorovichCopulaDensity` coincides pointwise with
`MultivariateCopulaDensity.fgm θ hθ`. -/
theorem bernsteinKantorovichCopulaDensity_two_eq_fgm {θ : ℝ} (hθ : θ ∈ Set.Icc (-1 : ℝ) 1) :
    bernsteinKantorovichCopulaDensity
        (fun v : Fin 2 → Fin 2 ↦ (1 + (-1 : ℝ) ^ ((v 0 : ℕ) + (v 1 : ℕ)) * θ) / 4)
        (isBernsteinCopulaWeights_fgm hθ) =
      MultivariateCopulaDensity.fgm (d := 2) θ hθ := by
  ext u
  rw [MultivariateCopulaDensity.toFun_eq_coe, MultivariateCopulaDensity.toFun_eq_coe,
    bernsteinKantorovichCopulaDensity_apply, bernsteinKantorovichPDF_apply,
    MultivariateCopulaDensity.fgm_apply,
    sum_fin2_fun (fun v : Fin 2 → Fin 2 ↦
      ((1 + (-1 : ℝ) ^ ((v 0 : ℕ) + (v 1 : ℕ)) * θ) / 4) *
        ∏ ℓ : Fin 2, bernsteinBetaPDFReal (2 - 1) (v ℓ : ℕ) (u ℓ))]
  simp only [Fin.sum_univ_two, Fin.prod_univ_two, Fin.val_zero, Fin.val_one, ↓reduceIte,
    Fin.one_eq_zero_iff, Nat.succ_ne_self, bernsteinBetaPDFReal_apply]
  norm_num
  ring

end BernsteinKantorovichDensity

/-! ### 3. Hyperrectangle Grid Cell Weights and Uniform Convergence -/

section GridWeightsAndConvergence

/-- The **hyperrectangle grid cell weight** of a multivariate `d`-copula `C` on the grid box
`∏ ℓ, [v ℓ / J, (v ℓ + 1) / J]`. -/
def copulaGridHyperrectWeights {d : ℕ} (C : MultivariateCopula d) (J : ℕ)
    (v : Fin d → Fin J) : ℝ :=
  hyperrectVol C
    (fun ℓ ↦ ⟨(v ℓ : ℝ) / (J : ℝ),
      div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _),
      div_le_one_of_le₀ (by exact_mod_cast (v ℓ).isLt.le) (Nat.cast_nonneg _)⟩)
    (fun ℓ ↦ ⟨((v ℓ : ℝ) + 1) / (J : ℝ),
      div_nonneg (by positivity) (Nat.cast_nonneg _),
      div_le_one_of_le₀ (by exact_mod_cast Nat.succ_le_of_lt (v ℓ).isLt) (Nat.cast_nonneg _)⟩)

/-- Definitional unfolding of `ProbabilityTheory.copulaGridHyperrectWeights`. -/
theorem copulaGridHyperrectWeights_def {d : ℕ} (C : MultivariateCopula d) (J : ℕ) :
    copulaGridHyperrectWeights C J = fun v : Fin d → Fin J ↦
      hyperrectVol C
        (fun ℓ ↦ ⟨(v ℓ : ℝ) / (J : ℝ),
          div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _),
          div_le_one_of_le₀ (by exact_mod_cast (v ℓ).isLt.le) (Nat.cast_nonneg _)⟩)
        (fun ℓ ↦ ⟨((v ℓ : ℝ) + 1) / (J : ℝ),
          div_nonneg (by positivity) (Nat.cast_nonneg _),
          div_le_one_of_le₀ (by exact_mod_cast Nat.succ_le_of_lt (v ℓ).isLt)
            (Nat.cast_nonneg _)⟩) :=
  (rfl)

/-- Pointwise evaluation of `ProbabilityTheory.copulaGridHyperrectWeights`. -/
@[simp, grind =]
theorem copulaGridHyperrectWeights_apply {d : ℕ} (C : MultivariateCopula d) (J : ℕ)
    (v : Fin d → Fin J) :
    copulaGridHyperrectWeights C J v =
      hyperrectVol C
        (fun ℓ ↦ ⟨(v ℓ : ℝ) / (J : ℝ),
          div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _),
          div_le_one_of_le₀ (by exact_mod_cast (v ℓ).isLt.le) (Nat.cast_nonneg _)⟩)
        (fun ℓ ↦ ⟨((v ℓ : ℝ) + 1) / (J : ℝ),
          div_nonneg (by positivity) (Nat.cast_nonneg _),
          div_le_one_of_le₀ (by exact_mod_cast Nat.succ_le_of_lt (v ℓ).isLt)
            (Nat.cast_nonneg _)⟩) :=
  (rfl)

/-- Every hyperrectangle grid cell weight of a `d`-copula is nonnegative. -/
theorem copulaGridHyperrectWeights_nonneg {d : ℕ} (C : MultivariateCopula d) (J : ℕ)
    (v : Fin d → Fin J) : 0 ≤ copulaGridHyperrectWeights C J v := by
  rw [copulaGridHyperrectWeights_apply]
  refine C.hyperrectVol_nonneg fun ℓ ↦ ?_
  rw [← Subtype.coe_le_coe]
  exact div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg _)

/-- For `d ≥ 1` (`[NeZero d]`), the hyperrectangle grid cell weight equals the
`C.measure`-probability of the half-open box `∏ ℓ, (v ℓ / J, (v ℓ + 1) / J]`. -/
theorem copulaGridHyperrectWeights_eq_measureReal {d : ℕ} [NeZero d] (C : MultivariateCopula d)
    (J : ℕ) (v : Fin d → Fin J) :
    copulaGridHyperrectWeights C J v =
      C.measure.real
        (Set.univ.pi fun ℓ ↦ Set.Ioc ((v ℓ : ℝ) / (J : ℝ)) (((v ℓ : ℝ) + 1) / (J : ℝ))) := by
  let a : Fin d → unitInterval := fun ℓ ↦ ⟨(v ℓ : ℝ) / (J : ℝ),
    div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _),
    div_le_one_of_le₀ (by exact_mod_cast (v ℓ).isLt.le) (Nat.cast_nonneg _)⟩
  let b : Fin d → unitInterval := fun ℓ ↦ ⟨((v ℓ : ℝ) + 1) / (J : ℝ),
    div_nonneg (by positivity) (Nat.cast_nonneg _),
    div_le_one_of_le₀ (by exact_mod_cast Nat.succ_le_of_lt (v ℓ).isLt) (Nat.cast_nonneg _)⟩
  have hab : a ≤ b := fun ℓ ↦ by
    rw [← Subtype.coe_le_coe]
    exact div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
  have hC : (C : (Fin d → unitInterval) → ℝ) =
      fun u ↦ C.measure.real {x : Fin d → ℝ | ∀ ℓ : Fin d, x ℓ ≤ (u ℓ : ℝ)} :=
    funext fun u ↦ (C.measureReal_forall_le u).symm
  change hyperrectVol (C : (Fin d → unitInterval) → ℝ) a b = _
  rw [hC, hyperrectVol_measureReal_sublevel C.measure (fun ℓ x ↦ x ℓ)
    (fun ℓ ↦ measurable_pi_apply ℓ) hab]
  congr 1; ext x; simp [a, b]

private def gridCellSet {d J : ℕ} (v : Fin d → Fin J) : Set (Fin d → ℝ) :=
  Set.univ.pi fun ℓ ↦ Set.Ioc ((v ℓ : ℝ) / (J : ℝ)) (((v ℓ : ℝ) + 1) / (J : ℝ))

private lemma measurableSet_gridCellSet {d J : ℕ} (v : Fin d → Fin J) :
    MeasurableSet (gridCellSet v) :=
  MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioc

private lemma gridCellSet_subset_copulaUnitCube {d J : ℕ} (v : Fin d → Fin J) :
    gridCellSet v ⊆ copulaUnitCube (Fin d) := by
  intro x hx
  rw [mem_copulaUnitCube_iff]
  intro ℓ
  have hℓ := (Set.mem_univ_pi.mp hx) ℓ
  have h0 : 0 ≤ (v ℓ : ℝ) / (J : ℝ) := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have h1 : ((v ℓ : ℝ) + 1) / (J : ℝ) ≤ 1 :=
    div_le_one_of_le₀ (by exact_mod_cast Nat.succ_le_of_lt (v ℓ).isLt) (Nat.cast_nonneg _)
  exact ⟨h0.trans hℓ.1.le, hℓ.2.trans h1⟩

private lemma pairwiseDisjoint_gridCellSet {d J : ℕ} :
    ((Finset.univ : Finset (Fin d → Fin J)) : Set (Fin d → Fin J)).PairwiseDisjoint
      gridCellSet := by
  intro v₁ _ v₂ _ hne
  rw [Function.onFun, Set.disjoint_left]
  intro x hx₁ hx₂
  obtain ⟨ℓ, hℓ⟩ := Function.ne_iff.mp hne
  have hJ_nn : (0 : ℝ) ≤ (J : ℝ) := Nat.cast_nonneg _
  rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hℓ) with hlt | hlt
  · have h1 : ((v₁ ℓ : ℝ) + 1) / (J : ℝ) ≤ (v₂ ℓ : ℝ) / (J : ℝ) :=
      div_le_div_of_nonneg_right (by exact_mod_cast Nat.succ_le_of_lt hlt) hJ_nn
    have h₁ := (Set.mem_univ_pi.mp hx₁) ℓ
    have h₂ := (Set.mem_univ_pi.mp hx₂) ℓ
    linarith [h₁.2, h₂.1]
  · have h1 : ((v₂ ℓ : ℝ) + 1) / (J : ℝ) ≤ (v₁ ℓ : ℝ) / (J : ℝ) :=
      div_le_div_of_nonneg_right (by exact_mod_cast Nat.succ_le_of_lt hlt) hJ_nn
    have h₁ := (Set.mem_univ_pi.mp hx₁) ℓ
    have h₂ := (Set.mem_univ_pi.mp hx₂) ℓ
    linarith [h₁.1, h₂.2]

private lemma mem_Ioc_zero_one_iff_exists_fin {J : ℕ} [NeZero J] (x : ℝ) :
    x ∈ Set.Ioc (0 : ℝ) 1 ↔
      ∃ k : Fin J, x ∈ Set.Ioc ((k : ℝ) / (J : ℝ)) (((k : ℝ) + 1) / (J : ℝ)) := by
  have hJ_pos : (0 : ℝ) < (J : ℝ) := Nat.cast_pos.mpr (NeZero.pos J)
  refine ⟨fun ⟨hx0, hx1⟩ ↦ ?_, fun ⟨k, hkx⟩ ↦ ?_⟩
  · have hpos : 0 < x * (J : ℝ) := mul_pos hx0 hJ_pos
    have hleJ : x * (J : ℝ) ≤ (J : ℝ) := mul_le_of_le_one_left hJ_pos.le hx1
    have hceil_pos : 0 < Nat.ceil (x * (J : ℝ)) := Nat.ceil_pos.mpr hpos
    have hceil_le : Nat.ceil (x * (J : ℝ)) ≤ J := Nat.ceil_le.mpr hleJ
    let k : Fin J := ⟨Nat.ceil (x * (J : ℝ)) - 1, by omega⟩
    refine ⟨k, ?_, ?_⟩
    · rw [div_lt_iff₀ hJ_pos]
      calc (k : ℝ) = ((Nat.ceil (x * (J : ℝ)) - 1 : ℕ) : ℝ) := rfl
        _ = (Nat.ceil (x * (J : ℝ)) : ℝ) - 1 := by rw [Nat.cast_sub hceil_pos, Nat.cast_one]
        _ < x * (J : ℝ) := by linarith [Nat.ceil_lt_add_one hpos.le]
    · rw [le_div_iff₀ hJ_pos]
      calc x * (J : ℝ) ≤ (Nat.ceil (x * (J : ℝ)) : ℝ) := Nat.le_ceil _
        _ = (k : ℝ) + 1 := by
            change _ = ((Nat.ceil (x * (J : ℝ)) - 1 : ℕ) : ℝ) + 1
            rw [Nat.cast_sub hceil_pos, Nat.cast_one]
            ring
  · have h0 : 0 ≤ (k : ℝ) / (J : ℝ) := div_nonneg (Nat.cast_nonneg _) hJ_pos.le
    have h1 : ((k : ℝ) + 1) / (J : ℝ) ≤ 1 :=
      div_le_one_of_le₀ (by exact_mod_cast Nat.succ_le_of_lt k.isLt) hJ_pos.le
    exact ⟨h0.trans_lt hkx.1, hkx.2.trans h1⟩

/-- For any `d`-copula `C` (`[NeZero d]`) and grid size `J` (`[NeZero J]`), the hyperrectangle
grid cell weights `copulaGridHyperrectWeights C J` satisfy `IsBernsteinCopulaWeights d J`. -/
theorem isBernsteinCopulaWeights_copulaGridHyperrectWeights {d : ℕ} [NeZero d]
    (C : MultivariateCopula d) (J : ℕ) [NeZero J] :
    IsBernsteinCopulaWeights d J (copulaGridHyperrectWeights C J) := by
  have hJ_pos : (0 : ℝ) < (J : ℝ) := Nat.cast_pos.mpr (NeZero.pos J)
  refine ⟨copulaGridHyperrectWeights_nonneg C J, ?_, fun ℓ k ↦ ?_⟩
  · simp_rw [copulaGridHyperrectWeights_eq_measureReal]
    change ∑ v ∈ Finset.univ, C.measure.real (gridCellSet v) = 1
    rw [← measureReal_biUnion_finset pairwiseDisjoint_gridCellSet
      (fun v _ ↦ measurableSet_gridCellSet v)]
    have hunion : (⋃ v ∈ (Finset.univ : Finset (Fin d → Fin J)), gridCellSet v) =
        Set.univ.pi fun _ : Fin d ↦ Set.Ioc (0 : ℝ) 1 := by
      ext x
      simp only [Set.mem_iUnion, Finset.mem_univ, exists_true_left, Set.mem_univ_pi, gridCellSet]
      refine ⟨fun ⟨v, hv⟩ i ↦ (mem_Ioc_zero_one_iff_exists_fin (J := J) (x i)).mpr ⟨v i, hv i⟩,
        fun hx ↦ ?_⟩
      choose v hv using fun i ↦ (mem_Ioc_zero_one_iff_exists_fin (J := J) (x i)).mp (hx i)
      exact ⟨v, hv⟩
    rw [hunion]
    have hae : (Set.univ.pi fun _ : Fin d ↦ Set.Ioc (0 : ℝ) 1 : Set (Fin d → ℝ)) =ᵐ[C.measure]
        Set.univ := by
      filter_upwards [C.ae_mem_Ioo_measure] with x hx
      refine ⟨fun _ ↦ Set.mem_univ x, fun _ i _ ↦ ?_⟩
      exact Set.Ioo_subset_Ioc_self (hx i)
    rw [measureReal_congr hae, probReal_univ]
  · simp_rw [copulaGridHyperrectWeights_eq_measureReal]
    change ∑ w ∈ Finset.univ, C.measure.real (gridCellSet (splitInsert ℓ k w)) = (J : ℝ)⁻¹
    have hdisj :
        ((Finset.univ : Finset ({j : Fin d // j ≠ ℓ} → Fin J)) :
            Set ({j : Fin d // j ≠ ℓ} → Fin J)).PairwiseDisjoint
          (fun w ↦ gridCellSet (splitInsert ℓ k w)) := by
      intro w₁ _ w₂ _ hne
      refine pairwiseDisjoint_gridCellSet (Finset.mem_coe.mpr (Finset.mem_univ _))
        (Finset.mem_coe.mpr (Finset.mem_univ _)) fun heq ↦ hne (funext fun j ↦ ?_)
      have h := congrFun heq j.1
      simpa [splitInsert_of_ne ℓ k _ j.2] using h
    rw [← measureReal_biUnion_finset hdisj (fun w _ ↦ measurableSet_gridCellSet _)]
    have hae :
        (⋃ w ∈ (Finset.univ : Finset ({j : Fin d // j ≠ ℓ} → Fin J)),
            gridCellSet (splitInsert ℓ k w)) =ᵐ[C.measure]
          ((fun x : Fin d → ℝ ↦ x ℓ) ⁻¹'
            Set.Ioc ((k : ℝ) / (J : ℝ)) (((k : ℝ) + 1) / (J : ℝ))) := by
      filter_upwards [C.ae_mem_Ioo_measure] with x hx
      refine ⟨fun hx_u ↦ ?_, fun hx_ℓ ↦ ?_⟩
      · simp only [Set.mem_iUnion, Finset.mem_univ, exists_true_left, gridCellSet,
          Set.mem_univ_pi] at hx_u
        obtain ⟨w, hw⟩ := hx_u
        simpa [splitInsert_self] using hw ℓ
      · have hrest : ∀ j : {j : Fin d // j ≠ ℓ},
            ∃ c : Fin J, x j.1 ∈ Set.Ioc ((c : ℝ) / (J : ℝ)) (((c : ℝ) + 1) / (J : ℝ)) :=
          fun j ↦ (mem_Ioc_zero_one_iff_exists_fin (J := J) (x j.1)).mp
            (Set.Ioo_subset_Ioc_self (hx j.1))
        choose w hw using hrest
        simp only [Set.mem_iUnion, Finset.mem_univ, exists_true_left, gridCellSet,
          Set.mem_univ_pi]
        refine ⟨w, fun i ↦ ?_⟩
        rcases eq_or_ne i ℓ with rfl | hi
        · simpa [splitInsert_self] using hx_ℓ
        · simpa [splitInsert_of_ne ℓ k w hi] using hw ⟨i, hi⟩
    rw [measureReal_congr hae,
      ← map_measureReal_apply (measurable_pi_apply ℓ) measurableSet_Ioc,
      C.map_eval_measure ℓ, unitUniformMeasure_def,
      measureReal_restrict_apply measurableSet_Ioc]
    have hsub : Set.Ioc ((k : ℝ) / (J : ℝ)) (((k : ℝ) + 1) / (J : ℝ)) ∩ Set.Icc (0 : ℝ) 1 =
        Set.Ioc ((k : ℝ) / (J : ℝ)) (((k : ℝ) + 1) / (J : ℝ)) := by
      refine Set.inter_eq_left.mpr fun t ht ↦ ?_
      have h0 : 0 ≤ (k : ℝ) / (J : ℝ) := div_nonneg (Nat.cast_nonneg _) hJ_pos.le
      have h1 : ((k : ℝ) + 1) / (J : ℝ) ≤ 1 :=
        div_le_one_of_le₀ (by exact_mod_cast Nat.succ_le_of_lt k.isLt) hJ_pos.le
      exact ⟨h0.trans ht.1.le, ht.2.trans h1⟩
    rw [hsub, Real.volume_real_Ioc_of_le (div_le_div_of_nonneg_right (by linarith) hJ_pos.le)]
    field_simp [hJ_pos.ne']
    ring

/-- The **tensor-product multivariate Bernstein approximation** of `f : (Fin d → unitInterval) → E`
of coordinate degree `m`:
`∑ v : Fin d → Fin (m + 1), (∏ ℓ, bernstein m (v ℓ) (u ℓ)) • f (fun ℓ ↦ bernstein.z (v ℓ))`. -/
def bernsteinKantorovichApprox {d m : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    (f : (Fin d → unitInterval) → E) (u : Fin d → unitInterval) : E :=
  ∑ v : Fin d → Fin (m + 1),
    (∏ ℓ : Fin d, bernstein m (v ℓ) (u ℓ)) • f (fun ℓ ↦ bernstein.z (v ℓ))

/-- Definitional unfolding of `ProbabilityTheory.bernsteinKantorovichApprox`. -/
theorem bernsteinKantorovichApprox_def {d m : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    (f : (Fin d → unitInterval) → E) :
    bernsteinKantorovichApprox (d := d) (m := m) f = fun u : Fin d → unitInterval ↦
      ∑ v : Fin d → Fin (m + 1),
        (∏ ℓ : Fin d, bernstein m (v ℓ) (u ℓ)) • f (fun ℓ ↦ bernstein.z (v ℓ)) :=
  (rfl)

/-- Pointwise evaluation of `ProbabilityTheory.bernsteinKantorovichApprox`. -/
@[simp, grind =]
theorem bernsteinKantorovichApprox_apply {d m : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    (f : (Fin d → unitInterval) → E) (u : Fin d → unitInterval) :
    bernsteinKantorovichApprox (d := d) (m := m) f u =
      ∑ v : Fin d → Fin (m + 1),
        (∏ ℓ : Fin d, bernstein m (v ℓ) (u ℓ)) • f (fun ℓ ↦ bernstein.z (v ℓ)) :=
  (rfl)

private lemma sum_prod_bernstein_eq_one (d m : ℕ) (u : Fin d → unitInterval) :
    ∑ v : Fin d → Fin (m + 1), (∏ ℓ : Fin d, bernstein m (v ℓ) (u ℓ)) = 1 := by
  rw [← Fintype.prod_sum (fun (ℓ : Fin d) (k : Fin (m + 1)) ↦ bernstein m k (u ℓ))]
  simp [bernstein.probability]

private lemma sum_sq_sub_mul_prod_bernstein {d m : ℕ} (hm : m ≠ 0) (u : Fin d → unitInterval)
    (ℓ : Fin d) :
    ∑ v : Fin d → Fin (m + 1),
        ((u ℓ : ℝ) - (bernstein.z (v ℓ) : ℝ)) ^ 2 * (∏ j : Fin d, bernstein m (v j) (u j)) =
      (u ℓ : ℝ) * (1 - (u ℓ : ℝ)) / (m : ℝ) := by
  rw [sum_univ_splitInsert (α := Fin (m + 1)) ℓ]
  have hinner (k : Fin (m + 1)) :
      ∑ w : {j : Fin d // j ≠ ℓ} → Fin (m + 1),
          ((u ℓ : ℝ) - (bernstein.z (splitInsert ℓ k w ℓ) : ℝ)) ^ 2 *
            (∏ j : Fin d, bernstein m (splitInsert ℓ k w j : Fin (m + 1)) (u j)) =
        ((u ℓ : ℝ) - (bernstein.z k : ℝ)) ^ 2 * bernstein m k (u ℓ) := by
    have heq (w : {j : Fin d // j ≠ ℓ} → Fin (m + 1)) :
        ((u ℓ : ℝ) - (bernstein.z (splitInsert ℓ k w ℓ) : ℝ)) ^ 2 *
            (∏ j : Fin d, bernstein m (splitInsert ℓ k w j : Fin (m + 1)) (u j)) =
          (((u ℓ : ℝ) - (bernstein.z k : ℝ)) ^ 2 * bernstein m k (u ℓ)) *
            ∏ j : {j : Fin d // j ≠ ℓ}, bernstein m (w j) (u j.1) := by
      rw [splitInsert_self,
        prod_splitInsert_fun ℓ k w (fun (j : Fin d) (r : Fin (m + 1)) ↦ bernstein m r (u j))]
      ring
    simp_rw [heq, ← Finset.mul_sum,
      ← Fintype.prod_sum
        (fun (j : {j : Fin d // j ≠ ℓ}) (r : Fin (m + 1)) ↦ bernstein m r (u j.1))]
    simp [bernstein.probability (n := m)]
  simp_rw [hinner]
  exact bernstein.variance hm (u ℓ)

/-- **Uniform convergence of multivariate tensor-product Bernstein approximations**: for any
continuous function `f : C(Fin d → unitInterval, E)` into a normed space `E`,
`bernsteinKantorovichApprox (m := m) f` converges uniformly on `Set.univ` to `f` as `m → ∞`. -/
theorem tendstoUniformlyOn_bernsteinKantorovichApprox {d : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (f : C(Fin d → unitInterval, E)) :
    TendstoUniformlyOn (fun m : ℕ ↦ bernsteinKantorovichApprox (d := d) (m := m) f)
      f atTop Set.univ := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  obtain ⟨C, hC⟩ : ∃ C : ℝ, ∀ x y : Fin d → unitInterval, ‖f x - f y‖ ≤ C := by
    have hcont : Continuous fun p : (Fin d → unitInterval) × (Fin d → unitInterval) ↦
        ‖f p.1 - f p.2‖ := by fun_prop
    obtain ⟨C, hC⟩ := (isCompact_range hcont).bddAbove
    exact ⟨C, fun x y ↦ hC ⟨(x, y), rfl⟩⟩
  have hC0 : 0 ≤ C := (norm_nonneg (f 0 - f 0)).trans (hC 0 0)
  obtain ⟨δ, hδ0, hδ⟩ :
      ∃ δ > 0, ∀ x y : Fin d → unitInterval, dist x y < δ → ‖f x - f y‖ < ε / 2 := by
    simpa only [dist_eq_norm, norm_sub_rev] using
      Metric.uniformContinuous_iff.mp (CompactSpace.uniformContinuous_of_continuous f.continuous)
        (ε / 2) (half_pos hε)
  have hlim : Tendsto (fun m : ℕ ↦ (C * (d : ℝ) / δ ^ 2) / (m : ℝ)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun m : ℕ ↦ (C * (d : ℝ) / δ ^ 2) * ((m : ℝ)⁻¹)) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := C * (d : ℝ) / δ ^ 2)).mul
        (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
    simpa only [div_eq_mul_inv] using h1
  filter_upwards [hlim.eventually_lt_const (half_pos hε), eventually_ne_atTop 0]
    with m hm hm0 u _
  rw [dist_comm, dist_eq_norm]
  let S : Finset (Fin d → Fin (m + 1)) :=
    Finset.univ.filter fun v ↦ dist (fun ℓ ↦ bernstein.z (v ℓ)) u < δ
  have hw_nn (v : Fin d → Fin (m + 1)) :
      0 ≤ ∏ ℓ : Fin d, bernstein m (v ℓ) (u ℓ) :=
    Finset.prod_nonneg fun ℓ _ ↦ bernstein_nonneg
  have hdiff_eq :
      bernsteinKantorovichApprox (d := d) (m := m) f u - f u =
        ∑ v : Fin d → Fin (m + 1),
          (∏ ℓ : Fin d, bernstein m (v ℓ) (u ℓ)) • (f (fun ℓ ↦ bernstein.z (v ℓ)) - f u) := by
    rw [bernsteinKantorovichApprox_apply]
    simp_rw [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul,
      sum_prod_bernstein_eq_one, one_smul]
  have hS :
      ∑ v ∈ S, (∏ ℓ : Fin d, bernstein m (v ℓ) (u ℓ)) *
          ‖f (fun ℓ ↦ bernstein.z (v ℓ)) - f u‖ ≤
        ε / 2 := by
    calc ∑ v ∈ S, (∏ ℓ : Fin d, bernstein m (v ℓ) (u ℓ)) *
            ‖f (fun ℓ ↦ bernstein.z (v ℓ)) - f u‖
        ≤ ∑ v ∈ S, (∏ ℓ : Fin d, bernstein m (v ℓ) (u ℓ)) * (ε / 2) := by
          refine Finset.sum_le_sum fun v hv ↦ mul_le_mul_of_nonneg_left ?_ (hw_nn v)
          exact (hδ _ _ (Finset.mem_filter.mp hv).2).le
      _ = (∑ v ∈ S, ∏ ℓ : Fin d, bernstein m (v ℓ) (u ℓ)) * (ε / 2) := by rw [Finset.sum_mul]
      _ ≤ (∑ v : Fin d → Fin (m + 1), ∏ ℓ : Fin d, bernstein m (v ℓ) (u ℓ)) * (ε / 2) := by
          refine mul_le_mul_of_nonneg_right (Finset.sum_le_univ_sum_of_nonneg hw_nn)
            (half_pos hε).le
      _ = ε / 2 := by rw [sum_prod_bernstein_eq_one, one_mul]
  have hSc :
      ∑ v ∈ Sᶜ, (∏ ℓ : Fin d, bernstein m (v ℓ) (u ℓ)) *
          ‖f (fun ℓ ↦ bernstein.z (v ℓ)) - f u‖ <
        ε / 2 := by
    have hone_le (v : Fin d → Fin (m + 1)) (hv : v ∈ Sᶜ) :
        1 ≤ ∑ ℓ : Fin d, ((u ℓ : ℝ) - (bernstein.z (v ℓ) : ℝ)) ^ 2 / δ ^ 2 := by
      have hnot : ¬ dist (fun ℓ ↦ bernstein.z (v ℓ)) u < δ := by
        simpa [S] using hv
      rw [dist_pi_lt_iff hδ0] at hnot
      push Not at hnot
      obtain ⟨ℓ₀, hℓ₀⟩ := hnot
      have hsq : 1 ≤ ((u ℓ₀ : ℝ) - (bernstein.z (v ℓ₀) : ℝ)) ^ 2 / δ ^ 2 := by
        rw [one_le_div (sq_pos_of_pos hδ0), sq_le_sq, abs_of_pos hδ0]
        simpa only [Subtype.dist_eq, Real.dist_eq, abs_sub_comm] using hℓ₀
      exact hsq.trans (Finset.single_le_sum
        (f := fun ℓ : Fin d ↦ ((u ℓ : ℝ) - (bernstein.z (v ℓ) : ℝ)) ^ 2 / δ ^ 2)
        (fun ℓ _ ↦ div_nonneg (sq_nonneg _) (sq_nonneg δ)) (Finset.mem_univ ℓ₀))
    have hswap :
        C * ∑ v : Fin d → Fin (m + 1),
            (∑ ℓ : Fin d, ((u ℓ : ℝ) - (bernstein.z (v ℓ) : ℝ)) ^ 2 / δ ^ 2) *
              (∏ j : Fin d, bernstein m (v j) (u j)) =
          (C / δ ^ 2) * ∑ ℓ : Fin d, ∑ v : Fin d → Fin (m + 1),
            ((u ℓ : ℝ) - (bernstein.z (v ℓ) : ℝ)) ^ 2 *
              (∏ j : Fin d, bernstein m (v j) (u j)) := by
      have h1 :
          ∑ v : Fin d → Fin (m + 1),
              (∑ ℓ : Fin d, ((u ℓ : ℝ) - (bernstein.z (v ℓ) : ℝ)) ^ 2 / δ ^ 2) *
                (∏ j : Fin d, bernstein m (v j) (u j)) =
            (∑ ℓ : Fin d, ∑ v : Fin d → Fin (m + 1),
              ((u ℓ : ℝ) - (bernstein.z (v ℓ) : ℝ)) ^ 2 *
                (∏ j : Fin d, bernstein m (v j) (u j))) / δ ^ 2 := by
        simp_rw [Finset.sum_mul, div_mul_eq_mul_div, ← Finset.sum_div]
        rw [Finset.sum_comm]
      rw [h1]
      ring
    calc ∑ v ∈ Sᶜ, (∏ ℓ : Fin d, bernstein m (v ℓ) (u ℓ)) *
            ‖f (fun ℓ ↦ bernstein.z (v ℓ)) - f u‖
        ≤ ∑ v ∈ Sᶜ, C * (∏ ℓ : Fin d, bernstein m (v ℓ) (u ℓ)) := by
          refine Finset.sum_le_sum fun v _ ↦ ?_
          rw [mul_comm C]
          exact mul_le_mul_of_nonneg_left (hC _ _) (hw_nn v)
      _ = C * ∑ v ∈ Sᶜ, ∏ ℓ : Fin d, bernstein m (v ℓ) (u ℓ) := by rw [← Finset.mul_sum]
      _ ≤ C * ∑ v ∈ Sᶜ, (∑ ℓ : Fin d, ((u ℓ : ℝ) - (bernstein.z (v ℓ) : ℝ)) ^ 2 / δ ^ 2) *
            (∏ j : Fin d, bernstein m (v j) (u j)) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun v hv ↦ ?_) hC0
          conv_lhs => rw [← one_mul (∏ j : Fin d, bernstein m (v j) (u j))]
          exact mul_le_mul_of_nonneg_right (hone_le v hv) (hw_nn v)
      _ ≤ C * ∑ v : Fin d → Fin (m + 1),
            (∑ ℓ : Fin d, ((u ℓ : ℝ) - (bernstein.z (v ℓ) : ℝ)) ^ 2 / δ ^ 2) *
              (∏ j : Fin d, bernstein m (v j) (u j)) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_univ_sum_of_nonneg fun v ↦
            mul_nonneg (Finset.sum_nonneg fun _ _ ↦ div_nonneg (sq_nonneg _) (sq_nonneg δ))
              (hw_nn v)) hC0
      _ = (C / δ ^ 2) * ∑ ℓ : Fin d, ∑ v : Fin d → Fin (m + 1),
            ((u ℓ : ℝ) - (bernstein.z (v ℓ) : ℝ)) ^ 2 *
              (∏ j : Fin d, bernstein m (v j) (u j)) := hswap
      _ = (C / δ ^ 2) * ∑ ℓ : Fin d, (u ℓ : ℝ) * (1 - (u ℓ : ℝ)) / (m : ℝ) := by
          congr 1; exact Finset.sum_congr rfl fun ℓ _ ↦ sum_sq_sub_mul_prod_bernstein hm0 u ℓ
      _ ≤ (C / δ ^ 2) * ∑ _ℓ : Fin d, (1 : ℝ) / (m : ℝ) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ℓ _ ↦
            div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg m))
            (div_nonneg hC0 (sq_nonneg δ))
          nlinarith [unitInterval.nonneg (u ℓ), unitInterval.le_one (u ℓ)]
      _ = (C * (d : ℝ) / δ ^ 2) / (m : ℝ) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
      _ < ε / 2 := hm
  calc ‖bernsteinKantorovichApprox (d := d) (m := m) f u - f u‖
      ≤ ∑ v : Fin d → Fin (m + 1),
          ‖(∏ ℓ : Fin d, bernstein m (v ℓ) (u ℓ)) •
            (f (fun ℓ ↦ bernstein.z (v ℓ)) - f u)‖ := by
        rw [hdiff_eq]; exact norm_sum_le _ _
    _ = ∑ v : Fin d → Fin (m + 1),
          (∏ ℓ : Fin d, bernstein m (v ℓ) (u ℓ)) *
            ‖f (fun ℓ ↦ bernstein.z (v ℓ)) - f u‖ := by
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        rw [norm_smul, Real.norm_of_nonneg (hw_nn v)]
    _ = (∑ v ∈ S, (∏ ℓ : Fin d, bernstein m (v ℓ) (u ℓ)) *
            ‖f (fun ℓ ↦ bernstein.z (v ℓ)) - f u‖) +
          (∑ v ∈ Sᶜ, (∏ ℓ : Fin d, bernstein m (v ℓ) (u ℓ)) *
            ‖f (fun ℓ ↦ bernstein.z (v ℓ)) - f u‖) := (Finset.sum_add_sum_compl S _).symm
    _ < ε / 2 + ε / 2 := add_lt_add_of_le_of_lt hS hSc
    _ = ε := add_halves ε

/-- **Uniform convergence of the Bernstein–Kantorovich copula density sieve**: for `d ≥ 1`
(`[NeZero d]`), if `c` is a `d`-dimensional copula density (`IsMultivariateCopulaDensity d c`)
that is continuous on `copulaUnitCube (Fin d)`, then
`bernsteinKantorovichPDF (copulaGridHyperrectWeights hc.copula J)` converges uniformly on
`copulaUnitCube (Fin d)` to `c` as `J → ∞`. -/
theorem tendstoUniformlyOn_bernsteinKantorovichPDF {d : ℕ} [NeZero d]
    {c : (Fin d → ℝ) → ℝ} (hc : IsMultivariateCopulaDensity d c)
    (hc_cont : ContinuousOn c (copulaUnitCube (Fin d))) :
    TendstoUniformlyOn
      (fun J : ℕ ↦ bernsteinKantorovichPDF (copulaGridHyperrectWeights hc.copula J))
      c atTop (copulaUnitCube (Fin d)) := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  let f : C(Fin d → unitInterval, ℝ) :=
    ⟨fun u ↦ c (fun ℓ ↦ (u ℓ : ℝ)),
      hc_cont.comp_continuous
        (continuous_pi fun ℓ ↦ continuous_subtype_val.comp (continuous_apply ℓ))
        fun u ↦ mem_copulaUnitCube_iff.mpr fun ℓ ↦ (u ℓ).2⟩
  have hf_approx := Metric.tendstoUniformlyOn_iff.mp
    (tendstoUniformlyOn_bernsteinKantorovichApprox f) (ε / 2) (half_pos hε)
  rw [eventually_atTop] at hf_approx
  obtain ⟨M, hM⟩ := hf_approx
  have huc : UniformContinuousOn c (copulaUnitCube (Fin d)) :=
    (isCompact_copulaUnitCube (Fin d)).uniformContinuousOn_of_continuous hc_cont
  obtain ⟨δ, hδ0, hδ⟩ := Metric.uniformContinuousOn_iff.mp huc (ε / 3) (by positivity)
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ0
  refine eventually_atTop.mpr ⟨max (M + 1) (max (N + 1) 2), fun J hJ u hu ↦ ?_⟩
  have hJ_ge2 : 2 ≤ J := (le_max_right _ _).trans ((le_max_right _ _).trans hJ)
  have hJ_ne0 : J ≠ 0 := by omega
  let _ : NeZero J := ⟨hJ_ne0⟩
  have hm_geM : M ≤ J - 1 := by
    have hM1 : M + 1 ≤ J := (le_max_left _ _).trans hJ
    omega
  have hJ_gtN : N + 1 ≤ J := (le_max_left _ _).trans ((le_max_right _ _).trans hJ)
  have hJ_pos : (0 : ℝ) < (J : ℝ) := Nat.cast_pos.mpr (NeZero.pos J)
  have hinv_lt_δ : 1 / (J : ℝ) < δ := by
    have hNle : (N : ℝ) + 1 ≤ (J : ℝ) := by exact_mod_cast hJ_gtN
    exact (one_div_le_one_div_of_le (by positivity) hNle).trans_lt hN
  let m : ℕ := J - 1
  have hm_add : m + 1 = J := Nat.sub_add_cancel (NeZero.pos J)
  let castEquiv : Fin (m + 1) ≃ Fin J :=
    { toFun := Fin.cast hm_add
      invFun := Fin.cast hm_add.symm
      left_inv := fun k ↦ by ext; simp
      right_inv := fun k ↦ by ext; simp }
  let piCastEquiv : (Fin d → Fin (m + 1)) ≃ (Fin d → Fin J) :=
    Equiv.piCongrRight fun _ ↦ castEquiv
  let uI : Fin d → unitInterval := fun ℓ ↦ ⟨u ℓ, mem_copulaUnitCube_iff.mp hu ℓ⟩
  have hpdf_eq :
      bernsteinKantorovichPDF (copulaGridHyperrectWeights hc.copula J) u =
        ∑ v' : Fin d → Fin (m + 1),
          ((J : ℝ) ^ d * copulaGridHyperrectWeights hc.copula J (piCastEquiv v')) *
            ∏ ℓ : Fin d, bernstein m (v' ℓ) (uI ℓ) := by
    rw [bernsteinKantorovichPDF_eq_pow_mul_sum,
      ← Fintype.sum_equiv piCastEquiv
        (fun v' ↦ copulaGridHyperrectWeights hc.copula J (piCastEquiv v') *
          ∏ ℓ : Fin d,
            (m.choose (v' ℓ : ℕ) : ℝ) * (u ℓ) ^ (v' ℓ : ℕ) *
              (1 - u ℓ) ^ (m - (v' ℓ : ℕ)))
        (fun v ↦ copulaGridHyperrectWeights hc.copula J v *
          ∏ ℓ : Fin d,
            ((J - 1).choose (v ℓ : ℕ) : ℝ) * (u ℓ) ^ (v ℓ : ℕ) *
              (1 - u ℓ) ^ (J - 1 - (v ℓ : ℕ)))
        (fun v' ↦ by simp [piCastEquiv, castEquiv, m]),
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun v' _ ↦ ?_
    have hprod :
        (∏ ℓ : Fin d,
            (m.choose (v' ℓ : ℕ) : ℝ) * (u ℓ) ^ (v' ℓ : ℕ) * (1 - u ℓ) ^ (m - (v' ℓ : ℕ))) =
          ∏ ℓ : Fin d, bernstein m (v' ℓ) (uI ℓ) := by
      refine Finset.prod_congr rfl fun ℓ _ ↦ ?_
      rw [bernstein_apply]
    rw [hprod]
    ring
  have hcell_bound (v' : Fin d → Fin (m + 1)) :
      |(J : ℝ) ^ d * copulaGridHyperrectWeights hc.copula J (piCastEquiv v') -
          f (fun ℓ ↦ bernstein.z (v' ℓ))| ≤
        ε / 3 := by
    let v : Fin d → Fin J := piCastEquiv v'
    let zPt : Fin d → ℝ := fun ℓ ↦ (bernstein.z (v' ℓ) : ℝ)
    have hz_mem : zPt ∈ copulaUnitCube (Fin d) :=
      mem_copulaUnitCube_iff.mpr fun ℓ ↦ (bernstein.z (v' ℓ)).2
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    have hz_in_cell (ℓ : Fin d) :
        (v ℓ : ℝ) / (J : ℝ) ≤ zPt ℓ ∧ zPt ℓ ≤ ((v ℓ : ℝ) + 1) / (J : ℝ) := by
      have hvℓ_eq : (v ℓ : ℕ) = (v' ℓ : ℕ) := by simp [v, piCastEquiv, castEquiv]
      have hz_eq : zPt ℓ = (v ℓ : ℝ) / (m : ℝ) := by
        simp [zPt, bernstein.z, hvℓ_eq]
      rw [hz_eq]
      refine ⟨div_le_div_of_nonneg_left (Nat.cast_nonneg _) hm_pos
          (by exact_mod_cast (by omega : m ≤ J)), ?_⟩
      rw [div_le_div_iff₀ hm_pos hJ_pos]
      have hv_le : (v ℓ : ℕ) ≤ m := by omega
      have hmul : (v ℓ : ℕ) * J ≤ ((v ℓ : ℕ) + 1) * m := by nlinarith
      exact_mod_cast hmul
    have hvol_cell : volume.real (gridCellSet v) = ((J : ℝ) ^ d)⁻¹ := by
      rw [measureReal_def, gridCellSet, volume_pi, Measure.pi_pi, ENNReal.toReal_prod]
      have hfac (ℓ : Fin d) :
          (volume (Set.Ioc ((v ℓ : ℝ) / (J : ℝ)) (((v ℓ : ℝ) + 1) / (J : ℝ)))).toReal =
            (J : ℝ)⁻¹ := by
        rw [Real.volume_Ioc, ENNReal.toReal_ofReal (sub_nonneg.mpr
          (div_le_div_of_nonneg_right (by linarith) hJ_pos.le))]
        field_simp [hJ_pos.ne']
        ring
      simp_rw [hfac, Finset.prod_const, Finset.card_univ, Fintype.card_fin, inv_pow]
    have hweight_int :
        copulaGridHyperrectWeights hc.copula J v = ∫ x in gridCellSet v, c x := by
      rw [copulaGridHyperrectWeights_eq_measureReal, hc.measure_copula_eq,
        IsMultivariateCopulaDensity.measure_def]
      change ((unitCubeMeasure (Fin d)).withDensity (fun x ↦ ENNReal.ofReal (c x))).real
        (gridCellSet v) = _
      rw [TauCeti.Probability.measureReal_withDensity_ofReal (ae_restrict_of_ae hc.ae_nonneg)
          (measurableSet_gridCellSet v) hc.integrable.aemeasurable.restrict,
        unitCubeMeasure_eq_restrict_copulaUnitCube,
        Measure.restrict_restrict (measurableSet_gridCellSet v),
        Set.inter_eq_left.mpr (gridCellSet_subset_copulaUnitCube v)]
    have hc_int_cell : IntegrableOn c (gridCellSet v) volume := by
      have hint_cube : IntegrableOn c (copulaUnitCube (Fin d)) volume := by
        have h := hc.integrable
        rwa [unitCubeMeasure_eq_restrict_copulaUnitCube] at h
      exact hint_cube.mono_set (gridCellSet_subset_copulaUnitCube v)
    have hfin_cell : volume (gridCellSet v) < ⊤ := by
      rw [gridCellSet, volume_pi, Measure.pi_pi]
      refine ENNReal.prod_lt_top fun ℓ _ ↦ ?_
      rw [Real.volume_Ioc]
      exact ENNReal.ofReal_lt_top
    have hconst_int : IntegrableOn (fun _ ↦ c zPt) (gridCellSet v) volume :=
      integrableOn_const hfin_cell.ne
    have hf_eq_int :
        f (fun ℓ ↦ bernstein.z (v' ℓ)) = (J : ℝ) ^ d * ∫ _x in gridCellSet v, c zPt := by
      change c zPt = _
      rw [setIntegral_const, smul_eq_mul, hvol_cell]
      have hJd_ne : (J : ℝ) ^ d ≠ 0 := pow_ne_zero d hJ_pos.ne'
      field_simp [hJd_ne]
    rw [hweight_int, hf_eq_int, ← mul_sub, ← integral_sub hc_int_cell hconst_int, abs_mul,
      abs_of_nonneg (pow_nonneg hJ_pos.le d)]
    have habs_int :
        |∫ x in gridCellSet v, (c x - c zPt)| ≤ ∫ x in gridCellSet v, (ε / 3) := by
      refine abs_integral_le_integral_abs.trans ?_
      refine setIntegral_mono_on (hc_int_cell.sub hconst_int).abs
        (integrableOn_const hfin_cell.ne) (measurableSet_gridCellSet v) fun x hx ↦ ?_
      have hdist : dist x zPt < δ := by
        let rJ : ℝ≥0 := Real.toNNReal (1 / (J : ℝ))
        have hrJ : (rJ : ℝ) = 1 / (J : ℝ) := Real.coe_toNNReal _ (by positivity)
        have hnn : nndist x zPt ≤ rJ := by
          refine nndist_pi_le_iff.mpr fun ℓ ↦ ?_
          rw [← NNReal.coe_le_coe, coe_nndist, hrJ, Real.dist_eq, abs_sub_le_iff]
          have hℓ := (Set.mem_univ_pi.mp hx) ℓ
          have hzℓ := hz_in_cell ℓ
          have hwidth : ((v ℓ : ℝ) + 1) / (J : ℝ) - (v ℓ : ℝ) / (J : ℝ) = 1 / (J : ℝ) := by ring
          constructor <;> linarith [hℓ.1, hℓ.2, hzℓ.1, hzℓ.2, hwidth]
        exact ((NNReal.coe_le_coe.mpr hnn).trans_eq hrJ).trans_lt hinv_lt_δ
      exact (hδ x (gridCellSet_subset_copulaUnitCube v hx) zPt hz_mem hdist).le
    calc (J : ℝ) ^ d * |∫ x in gridCellSet v, (c x - c zPt)|
        ≤ (J : ℝ) ^ d * ∫ _x in gridCellSet v, (ε / 3) :=
          mul_le_mul_of_nonneg_left habs_int (pow_nonneg hJ_pos.le d)
      _ = (J : ℝ) ^ d * (((J : ℝ) ^ d)⁻¹ * (ε / 3)) := by
          rw [setIntegral_const, smul_eq_mul, hvol_cell]
      _ = ε / 3 := by
          have hJd_ne : (J : ℝ) ^ d ≠ 0 := pow_ne_zero d hJ_pos.ne'
          field_simp [hJd_ne]
  have hstep1 :
      |bernsteinKantorovichPDF (copulaGridHyperrectWeights hc.copula J) u -
          bernsteinKantorovichApprox (d := d) (m := m) f uI| ≤
        ε / 3 := by
    rw [hpdf_eq, bernsteinKantorovichApprox_apply]
    simp_rw [smul_eq_mul, mul_comm (∏ ℓ : Fin d, bernstein m _ _), ← Finset.sum_sub_distrib,
      ← sub_mul]
    calc |∑ v' : Fin d → Fin (m + 1),
            ((J : ℝ) ^ d * copulaGridHyperrectWeights hc.copula J (piCastEquiv v') -
              f (fun ℓ ↦ bernstein.z (v' ℓ))) *
              ∏ ℓ : Fin d, bernstein m (v' ℓ) (uI ℓ)|
        ≤ ∑ v' : Fin d → Fin (m + 1),
            |((J : ℝ) ^ d * copulaGridHyperrectWeights hc.copula J (piCastEquiv v') -
                f (fun ℓ ↦ bernstein.z (v' ℓ))) *
              ∏ ℓ : Fin d, bernstein m (v' ℓ) (uI ℓ)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ v' : Fin d → Fin (m + 1),
            (ε / 3) * (∏ ℓ : Fin d, bernstein m (v' ℓ) (uI ℓ)) := by
          refine Finset.sum_le_sum fun v' _ ↦ ?_
          rw [abs_mul, abs_of_nonneg (Finset.prod_nonneg fun ℓ _ ↦ bernstein_nonneg)]
          exact mul_le_mul_of_nonneg_right (hcell_bound v')
            (Finset.prod_nonneg fun ℓ _ ↦ bernstein_nonneg)
      _ = ε / 3 := by
          rw [← Finset.mul_sum, sum_prod_bernstein_eq_one, mul_one]
  have hstep2 : |bernsteinKantorovichApprox (d := d) (m := m) f uI - c u| < ε / 2 := by
    have h2 := hM m hm_geM uI (Set.mem_univ uI)
    rw [dist_comm, Real.dist_eq] at h2
    exact h2
  rw [dist_comm, Real.dist_eq]
  calc |bernsteinKantorovichPDF (copulaGridHyperrectWeights hc.copula J) u - c u|
      ≤ |bernsteinKantorovichPDF (copulaGridHyperrectWeights hc.copula J) u -
            bernsteinKantorovichApprox (d := d) (m := m) f uI| +
          |bernsteinKantorovichApprox (d := d) (m := m) f uI - c u| := abs_sub_le _ _ _
    _ < ε / 3 + ε / 2 := add_lt_add_of_le_of_lt hstep1 hstep2
    _ < ε := by linarith

end GridWeightsAndConvergence

end ProbabilityTheory
