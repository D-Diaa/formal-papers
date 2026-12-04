module

public import PaperLib.Probability.ParabolicSPDE.HeatFlowBounds
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.PDE.HeatKernel.CauchyPotential

/-!
# Single-Mode Rademacher Trotter Dual: Core Construction and `L²`/`L⁴` Bounds

This module defines the discrete-time single-mode Rademacher Trotter dual `dualIterate` for the
Mytnik–Xiong random-environment super-Brownian motion martingale problem:
* Finite-type uniform averages `finAvg`, Fubini/peeling identities, and commutation with Bochner
  integration and `heatSemigroupApply`;
* Analytic helpers (`isBoundedC2_mul`, `pow4_heatSemigroupApply_le`,
  `norm_fderiv_heatSemigroupApply_pow4_le`, `sq_laplacian_heatSemigroupApply_le`,
  `sq_measurePairing_mul_le`, `measurePairing_mono`);
* Logistic branching map `branchMap` and single-mode Rademacher factor `modeFactor` on
  `ModeStep N := Fin (N + 1) × Bool` with exact mean `1` and exact covariance `δ ∑_i h_i(x) h_i(y)`;
* `dualStep` and `dualIterate` preserving nonnegativity and `IsBoundedC2`, together with uniform
  pointwise `L²` and `L⁴` bounds independent of `N` and mode regularization.
-/

@[expose] public section

open MeasureTheory Set Filter Topology InnerProductSpace Laplacian Gradient TauCeti
open scoped NNReal ENNReal RealInnerProductSpace

namespace ProbabilityTheory

section FiniteAverage

/-- Rademacher sign `±1` indexed by `Bool`. -/
def rademacherSign (s : Bool) : ℝ := if s then 1 else -1

/-- `rademacherSign true = 1`. -/
@[simp] lemma rademacherSign_true : rademacherSign true = 1 := rfl

/-- `rademacherSign false = -1`. -/
@[simp] lemma rademacherSign_false : rademacherSign false = -1 := rfl

/-- Squaring a Rademacher sign gives `1`. -/
@[simp] lemma sq_rademacherSign (s : Bool) : (rademacherSign s) ^ 2 = 1 := by
  cases s <;> norm_num

/-- Absolute value of a Rademacher sign is `1`. -/
@[simp] lemma abs_rademacherSign (s : Bool) : |rademacherSign s| = 1 := by
  cases s <;> norm_num

/-- Uniform average of a real-valued function over a finite index type. -/
noncomputable def finAvg {α : Type*} [Fintype α] (f : α → ℝ) : ℝ :=
  (∑ a : α, f a) / (Fintype.card α : ℝ)

/-- Definitional unfolding of `finAvg`. -/
lemma finAvg_def {α : Type*} [Fintype α] (f : α → ℝ) :
    finAvg f = (∑ a : α, f a) / (Fintype.card α : ℝ) := rfl

/-- Iterated finite uniform averages commute. -/
lemma finAvg_comm {α β : Type*} [Fintype α] [Fintype β] (f : α → β → ℝ) :
    finAvg (fun a ↦ finAvg (fun b ↦ f a b)) = finAvg (fun b ↦ finAvg (fun a ↦ f a b)) := by
  simp_rw [finAvg_def, Finset.sum_div]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Finite uniform averages preserve measurability. -/
lemma measurable_finAvg {α X : Type*} [Fintype α] [MeasurableSpace X]
    {f : α → X → ℝ} (hf : ∀ a, Measurable (f a)) :
    Measurable (fun x ↦ finAvg (fun a ↦ f a x)) := by
  simp only [finAvg_def]
  exact (Finset.measurable_sum _ fun a _ ↦ hf a).div_const _

/-- Uniform average of a constant function over a nonempty finite type. -/
@[simp] lemma finAvg_const {α : Type*} [Fintype α] [Nonempty α] (c : ℝ) :
    finAvg (fun _ : α ↦ c) = c := by
  simp only [finAvg, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hpos : (0 : ℝ) < (Fintype.card α : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  exact mul_div_cancel_left₀ c hpos.ne'

/-- Uniform average of `0` is `0`. -/
@[simp] lemma finAvg_zero {α : Type*} [Fintype α] : finAvg (fun _ : α ↦ (0 : ℝ)) = 0 := by
  simp [finAvg]

/-- Uniform average is additive. -/
lemma finAvg_add {α : Type*} [Fintype α] (f g : α → ℝ) :
    finAvg (fun a ↦ f a + g a) = finAvg f + finAvg g := by
  simp only [finAvg, Finset.sum_add_distrib, add_div]

/-- Uniform average preserves subtraction. -/
lemma finAvg_sub {α : Type*} [Fintype α] (f g : α → ℝ) :
    finAvg (fun a ↦ f a - g a) = finAvg f - finAvg g := by
  simp only [finAvg, Finset.sum_sub_distrib, sub_div]

/-- Uniform average pulls out left scalar multiplication. -/
lemma finAvg_const_mul {α : Type*} [Fintype α] (c : ℝ) (f : α → ℝ) :
    finAvg (fun a ↦ c * f a) = c * finAvg f := by
  simp only [finAvg, ← Finset.mul_sum, mul_div_assoc]

/-- Uniform average pulls out right scalar multiplication. -/
lemma finAvg_mul_const {α : Type*} [Fintype α] (f : α → ℝ) (c : ℝ) :
    finAvg (fun a ↦ f a * c) = finAvg f * c := by
  simp only [finAvg, ← Finset.sum_mul, mul_div_right_comm]

/-- Uniform average is nonnegative for nonnegative functions. -/
lemma finAvg_nonneg {α : Type*} [Fintype α] {f : α → ℝ} (hf : ∀ a, 0 ≤ f a) :
    0 ≤ finAvg f :=
  div_nonneg (Finset.sum_nonneg fun a _ ↦ hf a) (Nat.cast_nonneg _)

/-- Uniform average is monotone. -/
lemma finAvg_mono {α : Type*} [Fintype α] {f g : α → ℝ} (hfg : ∀ a, f a ≤ g a) :
    finAvg f ≤ finAvg g :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum fun a _ ↦ hfg a) (Nat.cast_nonneg _)

/-- Triangle inequality for `finAvg`. -/
lemma abs_finAvg_le {α : Type*} [Fintype α] (f : α → ℝ) :
    |finAvg f| ≤ finAvg (fun a ↦ |f a|) := by
  rw [finAvg, finAvg, abs_div, abs_of_nonneg (a := (Fintype.card α : ℝ)) (Nat.cast_nonneg _)]
  exact div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs f Finset.univ) (Nat.cast_nonneg _)

/-- `finAvg` commutes with finite sums. -/
lemma finAvg_sum {α ι : Type*} [Fintype α] (s : Finset ι) (f : ι → α → ℝ) :
    finAvg (fun a ↦ ∑ i ∈ s, f i a) = ∑ i ∈ s, finAvg (f i) := by
  simp only [finAvg, Finset.sum_div]
  rw [Finset.sum_comm]

/-- `finAvg` over `Bool` is the midpoint of `true` and `false`. -/
lemma finAvg_bool (f : Bool → ℝ) : finAvg f = (f true + f false) / 2 := by
  simp [finAvg, add_comm]

/-- Fubini theorem for `finAvg` over a product type. -/
lemma finAvg_prod {α β : Type*} [Fintype α] [Fintype β] (f : α × β → ℝ) :
    finAvg f = finAvg (fun a ↦ finAvg (fun b ↦ f (a, b))) := by
  simp only [finAvg, Fintype.card_prod, Nat.cast_mul, ← Finset.sum_div, div_div]
  rw [Fintype.sum_prod_type, mul_comm (Fintype.card β : ℝ)]

/-- Peeling off the first coordinate of `Fin (k + 1) → α` in `finAvg`. -/
lemma finAvg_fin_succ {α : Type*} [Fintype α] (k : ℕ) (f : (Fin (k + 1) → α) → ℝ) :
    finAvg f = finAvg (fun a : α ↦ finAvg (fun ξ : Fin k → α ↦ f (Fin.cons a ξ))) := by
  rw [← finAvg_prod (f := fun p : α × (Fin k → α) ↦ f (Fin.cons p.1 p.2))]
  simp only [finAvg, Fintype.card_pi, Fintype.card_prod, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, pow_succ', Nat.cast_mul]
  congr 1
  exact (Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (k + 1) ↦ α))
    (fun p : α × (Fin k → α) ↦ f (Fin.cons p.1 p.2)) f (fun _ ↦ rfl)).symm

/-- `finAvg` commutes with Bochner integration. -/
lemma finAvg_integral {α X : Type*} [Fintype α] [MeasurableSpace X] {ν : Measure X}
    {f : α → X → ℝ} (hint : ∀ a, Integrable (f a) ν) :
    finAvg (fun a ↦ ∫ x, f a x ∂ν) = ∫ x, finAvg (fun a ↦ f a x) ∂ν := by
  simp only [finAvg]
  rw [← integral_finsetSum Finset.univ (fun a _ ↦ hint a), ← integral_div]

/-- `finAvg` commutes with `measurePairing` for bounded measurable families. -/
lemma finAvg_measurePairing {α X : Type*} [Fintype α] [MeasurableSpace X]
    {ν : Measure X} [IsFiniteMeasure ν] {f : α → X → ℝ}
    (hmeas : ∀ a, Measurable (f a)) (hbdd : ∀ a, ∃ C, ∀ x, |f a x| ≤ C) :
    finAvg (fun a ↦ measurePairing (f a) ν) =
      measurePairing (fun x ↦ finAvg (fun a ↦ f a x)) ν :=
  finAvg_integral fun a ↦ by
    obtain ⟨C, hC⟩ := hbdd a
    exact (integrable_const C).mono' (hmeas a).aestronglyMeasurable
      (ae_of_all _ fun x ↦ by simpa only [Real.norm_eq_abs] using hC x)

/-- `finAvg` commutes with `heatSemigroupApply` for bounded measurable families. -/
lemma finAvg_heatSemigroupApply {d : ℕ} {α : Type*} [Fintype α]
    {f : α → EuclideanSpace ℝ (Fin d) → ℝ}
    (hmeas : ∀ a, Measurable (f a)) (hbdd : ∀ a, ∃ C, ∀ x, |f a x| ≤ C)
    (t : ℝ≥0) (x : EuclideanSpace ℝ (Fin d)) :
    finAvg (fun a ↦ heatSemigroupApply t (f a) x) =
      heatSemigroupApply t (fun y ↦ finAvg (fun a ↦ f a y)) x := by
  by_cases ht : 0 < t
  · simp_rw [heatSemigroupApply_of_pos ht]
    rw [finAvg_integral fun a ↦ by
      obtain ⟨C, hC⟩ := hbdd a
      exact integrable_heatKernel_mul_of_bdd ht (hmeas a) hC x]
    congr 1; ext y; rw [finAvg_const_mul]
  · have ht0 : t = 0 := nonpos_iff_eq_zero.mp (not_lt.mp ht)
    subst ht0; simp

/-- Cauchy–Schwarz inequality for `finAvg`. -/
lemma finAvg_mul_le_sqrt_mul_sqrt {α : Type*} [Fintype α] (f g : α → ℝ) :
    finAvg (fun a ↦ |f a| * |g a|) ≤
      Real.sqrt (finAvg (fun a ↦ (f a) ^ 2)) * Real.sqrt (finAvg (fun a ↦ (g a) ^ 2)) := by
  by_cases hα : Nonempty α
  · have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset α)
      (fun a ↦ |f a|) (fun a ↦ |g a|)
    simp_rw [sq_abs] at hcs
    have hsq : (finAvg (fun a ↦ |f a| * |g a|)) ^ 2 ≤
        finAvg (fun a ↦ (f a) ^ 2) * finAvg (fun a ↦ (g a) ^ 2) := by
      simp only [finAvg, div_pow, div_mul_div_comm, ← sq]
      exact div_le_div_of_nonneg_right hcs (sq_nonneg _)
    have hlhs : 0 ≤ finAvg (fun a ↦ |f a| * |g a|) :=
      finAvg_nonneg fun a ↦ mul_nonneg (abs_nonneg _) (abs_nonneg _)
    rw [← Real.sqrt_sq hlhs, ← Real.sqrt_mul (finAvg_nonneg fun _ ↦ sq_nonneg _)]
    exact Real.sqrt_le_sqrt hsq
  · have hemp : IsEmpty α := not_nonempty_iff.mp hα
    simp [finAvg]

/-- Third absolute moment bound via Cauchy–Schwarz:
`finAvg (|f|^3) ≤ √(finAvg (f^2)) √(finAvg (f^4))`. -/
lemma finAvg_abs_cube_le {α : Type*} [Fintype α] (f : α → ℝ) :
    finAvg (fun a ↦ |f a| ^ 3) ≤
      Real.sqrt (finAvg (fun a ↦ (f a) ^ 2)) * Real.sqrt (finAvg (fun a ↦ (f a) ^ 4)) := by
  have h1 := finAvg_mul_le_sqrt_mul_sqrt f (fun a ↦ (f a) ^ 2)
  have heq1 : (fun a ↦ |f a| ^ 3) = fun a ↦ |f a| * |(f a) ^ 2| := by
    ext a; rw [abs_pow, pow_succ']
  have heq2 : (fun a ↦ ((f a) ^ 2) ^ 2) = fun a ↦ (f a) ^ 4 := by ext a; ring
  rw [heq1, ← heq2]; exact h1

end FiniteAverage

section AnalyticHelpers

variable {d : ℕ}

/-- Monotonicity of `measurePairing` for bounded measurable functions on a finite measure. -/
lemma measurePairing_mono {X : Type*} [MeasurableSpace X]
    {ν : Measure X} [IsFiniteMeasure ν] {f g : X → ℝ}
    (hf : Measurable f) (hf_bdd : ∃ C, ∀ x, |f x| ≤ C)
    (hg : Measurable g) (hg_bdd : ∃ C, ∀ x, |g x| ≤ C) (hfg : ∀ x, f x ≤ g x) :
    measurePairing f ν ≤ measurePairing g ν := by
  obtain ⟨Cf, hCf⟩ := hf_bdd
  obtain ⟨Cg, hCg⟩ := hg_bdd
  exact integral_mono
    ((integrable_const Cf).mono' hf.aestronglyMeasurable
      (ae_of_all _ fun x ↦ by simpa only [Real.norm_eq_abs] using hCf x))
    ((integrable_const Cg).mono' hg.aestronglyMeasurable
      (ae_of_all _ fun x ↦ by simpa only [Real.norm_eq_abs] using hCg x))
    hfg

/-- Pointwise product of two `IsBoundedC2` functions is `IsBoundedC2`. -/
theorem isBoundedC2_mul {f g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : IsBoundedC2 f) (hg : IsBoundedC2 g) :
    IsBoundedC2 (fun x ↦ f x * g x) := by
  obtain ⟨M₀, hM₀⟩ := hf.2.1
  obtain ⟨M₁, hM₁⟩ := hf.2.2.1
  obtain ⟨M₂, hM₂⟩ := hf.2.2.2
  obtain ⟨N₀, hN₀⟩ := hg.2.1
  obtain ⟨N₁, hN₁⟩ := hg.2.2.1
  obtain ⟨N₂, hN₂⟩ := hg.2.2.2
  have hM₀_nn : 0 ≤ M₀ := (abs_nonneg (f 0)).trans (hM₀ 0)
  have hN₀_nn : 0 ≤ N₀ := (abs_nonneg (g 0)).trans (hN₀ 0)
  have hM₁_nn : 0 ≤ M₁ := (norm_nonneg _).trans (hM₁ 0)
  have hN₁_nn : 0 ≤ N₁ := (norm_nonneg _).trans (hN₁ 0)
  refine ⟨hf.1.mul hg.1, ⟨M₀ * N₀, fun x ↦ ?_⟩, ⟨M₀ * N₁ + N₀ * M₁, fun x ↦ ?_⟩,
    ⟨M₀ * N₂ + 2 * M₁ * N₁ + N₀ * M₂, fun x ↦ ?_⟩⟩
  · rw [abs_mul]; exact mul_le_mul (hM₀ x) (hN₀ x) (abs_nonneg _) hM₀_nn
  · have hfd : fderiv ℝ (fun y ↦ f y * g y) x =
        f x • fderiv ℝ g x + g x • fderiv ℝ f x :=
      fderiv_mul (hf.1.differentiable (by norm_num) x) (hg.1.differentiable (by norm_num) x)
    rw [hfd]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_smul, Real.norm_eq_abs]; exact mul_le_mul (hM₀ x) (hN₁ x) (norm_nonneg _) hM₀_nn
    · rw [norm_smul, Real.norm_eq_abs]; exact mul_le_mul (hN₀ x) (hM₁ x) (norm_nonneg _) hN₀_nn
  · rw [hf.1.contDiffAt.laplacian_fun_mul hg.1.contDiffAt]
    have hg1 : ‖∇ f x‖ = ‖fderiv ℝ f x‖ := LinearIsometryEquiv.norm_map _ _
    have hg2 : ‖∇ g x‖ = ‖fderiv ℝ g x‖ := LinearIsometryEquiv.norm_map _ _
    have h1 : |f x * Δ g x| ≤ M₀ * N₂ := by
      rw [abs_mul]; exact mul_le_mul (hM₀ x) (hN₂ x) (abs_nonneg _) hM₀_nn
    have h2 : |2 * ⟪∇ f x, ∇ g x⟫_ℝ| ≤ 2 * M₁ * N₁ := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      have hin : |⟪∇ f x, ∇ g x⟫_ℝ| ≤ M₁ * N₁ :=
        (abs_real_inner_le_norm (∇ f x) (∇ g x)).trans
          (by rw [hg1, hg2]; exact mul_le_mul (hM₁ x) (hN₁ x) (norm_nonneg _) hM₁_nn)
      linarith
    have h3 : |g x * Δ f x| ≤ N₀ * M₂ := by
      rw [abs_mul]; exact mul_le_mul (hN₀ x) (hM₂ x) (abs_nonneg _) hN₀_nn
    linarith [abs_add_le (f x * Δ g x + 2 * ⟪∇ f x, ∇ g x⟫_ℝ) (g x * Δ f x),
      abs_add_le (f x * Δ g x) (2 * ⟪∇ f x, ∇ g x⟫_ℝ)]

/-- Pointwise fourth-power Jensen inequality for `heatSemigroupApply`. -/
theorem pow4_heatSemigroupApply_le {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : Measurable f) (hM : ∃ C, ∀ y, |f y| ≤ C)
    (t : ℝ≥0) (x : EuclideanSpace ℝ (Fin d)) :
    (heatSemigroupApply t f x) ^ 4 ≤ heatSemigroupApply t (fun y ↦ (f y) ^ 4) x := by
  obtain ⟨C, hC⟩ := hM
  have hsq1 : (heatSemigroupApply t f x) ^ 2 ≤ heatSemigroupApply t (fun y ↦ (f y) ^ 2) x :=
    sq_heatSemigroupApply_le hf ⟨C, hC⟩ t x
  have hsq2 : (heatSemigroupApply t (fun y ↦ (f y) ^ 2) x) ^ 2 ≤
      heatSemigroupApply t (fun y ↦ ((f y) ^ 2) ^ 2) x :=
    sq_heatSemigroupApply_le (hf.pow_const 2)
      ⟨C ^ 2, fun y ↦ by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hC y) 2⟩ t x
  have h4 : (heatSemigroupApply t f x) ^ 4 = ((heatSemigroupApply t f x) ^ 2) ^ 2 := by ring
  have hfun : (fun y ↦ ((f y) ^ 2) ^ 2) = fun y ↦ (f y) ^ 4 := by ext y; ring
  rw [h4, ← hfun]
  exact (pow_le_pow_left₀ (sq_nonneg _) hsq1 2).trans hsq2

/-- Pointwise gradient norm contraction for the heat semigroup:
`‖fderiv (P_t f) x‖ ≤ P_t (‖fderiv f‖) x`. -/
theorem norm_fderiv_heatSemigroupApply_le_heat {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ContDiff ℝ 1 f) {M₁ : ℝ} (hM₁ : ∀ y, ‖fderiv ℝ f y‖ ≤ M₁)
    (t : ℝ≥0) (x : EuclideanSpace ℝ (Fin d)) :
    ‖fderiv ℝ (heatSemigroupApply t f) x‖ ≤
      heatSemigroupApply t (fun y ↦ ‖fderiv ℝ f y‖) x := by
  have heq : heatSemigroupApply t f = TauCeti.heatCauchyPotential f (t : ℝ) := by
    ext y; exact heatSemigroupApply_eq_heatCauchyPotential t f y
  rw [heq, TauCeti.fderiv_heatCauchyPotential hf hM₁ (t : ℝ),
    heatSemigroupApply_eq_heatCauchyPotential, TauCeti.heatCauchyPotential_def,
    TauCeti.heatCauchyPotential_def]
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  congr 1; ext y
  rw [norm_smul, Real.norm_of_nonneg (TauCeti.heatKernel_pos one_pos y).le, smul_eq_mul]

/-- Pointwise fourth-power gradient contraction for `heatSemigroupApply`. -/
theorem norm_fderiv_heatSemigroupApply_pow4_le {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : IsBoundedC2 f) (t : ℝ≥0) (x : EuclideanSpace ℝ (Fin d)) :
    ‖fderiv ℝ (heatSemigroupApply t f) x‖ ^ 4 ≤
      heatSemigroupApply t (fun y ↦ ‖fderiv ℝ f y‖ ^ 4) x := by
  obtain ⟨M₁, hM₁⟩ := hf.2.2.1
  have h1 := norm_fderiv_heatSemigroupApply_le_heat (hf.1.of_le one_le_two) hM₁ t x
  have hcont : Continuous (fun y ↦ ‖fderiv ℝ f y‖) :=
    continuous_norm.comp (hf.1.continuous_fderiv (by norm_num))
  have h2 := pow4_heatSemigroupApply_le hcont.measurable
    ⟨M₁, fun y ↦ by rw [abs_of_nonneg (norm_nonneg _)]; exact hM₁ y⟩ t x
  exact (pow_le_pow_left₀ (norm_nonneg _) h1 4).trans h2

/-- Pointwise squared Laplacian contraction for `heatSemigroupApply`. -/
theorem sq_laplacian_heatSemigroupApply_le {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : IsBoundedC2 f) (t : ℝ≥0) (x : EuclideanSpace ℝ (Fin d)) :
    (Δ (heatSemigroupApply t f) x) ^ 2 ≤
      heatSemigroupApply t (fun y ↦ (Δ f y) ^ 2) x := by
  rw [laplacian_heatSemigroupApply_of_isBoundedC2 hf t]
  exact sq_heatSemigroupApply_le hf.1.continuous_laplacian.measurable hf.2.2.2 t x

/-- Cauchy–Schwarz inequality for `measurePairing` on a finite measure. -/
lemma sq_measurePairing_mul_le {ν : Measure (EuclideanSpace ℝ (Fin d))} [IsFiniteMeasure ν]
    {f g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : Measurable f) (hf_bdd : ∃ C, ∀ x, |f x| ≤ C)
    (hg : Measurable g) (hg_bdd : ∃ C, ∀ x, |g x| ≤ C) :
    (measurePairing (fun x ↦ f x * g x) ν) ^ 2 ≤
      measurePairing (fun x ↦ (f x) ^ 2) ν * measurePairing (fun x ↦ (g x) ^ 2) ν := by
  obtain ⟨Cf, hCf⟩ := hf_bdd
  obtain ⟨Cg, hCg⟩ := hg_bdd
  have hMf : MemLp f 2 ν :=
    (memLp_const Cf).mono' hf.aestronglyMeasurable
      (ae_of_all _ fun x ↦ by simpa only [Real.norm_eq_abs] using hCf x)
  have hMg : MemLp g 2 ν :=
    (memLp_const Cg).mono' hg.aestronglyMeasurable
      (ae_of_all _ fun x ↦ by simpa only [Real.norm_eq_abs] using hCg x)
  have habs : |measurePairing (fun x ↦ f x * g x) ν| ≤
      Real.sqrt (∫ x, (f x) ^ 2 ∂ν) * Real.sqrt (∫ x, (g x) ^ 2 ∂ν) := by
    rw [measurePairing_apply]
    refine abs_integral_le_integral_abs.trans ?_
    simp_rw [abs_mul]
    simpa only [Pi.abs_apply, sq_abs] using integral_mul_le_sqrt_mul_sqrt hMf.abs hMg.abs
  have hsq := pow_le_pow_left₀ (abs_nonneg _) habs 2
  rw [sq_abs, mul_pow, Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _),
    Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)] at hsq
  simpa only [measurePairing_apply] using hsq

/-- Cauchy–Schwarz for `measurePairing f ν` against `1`:
`⟨f, ν⟩^2 ≤ ν.real Set.univ * ⟨f^2, ν⟩`. -/
lemma sq_measurePairing_le {ν : Measure (EuclideanSpace ℝ (Fin d))} [IsFiniteMeasure ν]
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Measurable f) (hf_bdd : ∃ C, ∀ x, |f x| ≤ C) :
    (measurePairing f ν) ^ 2 ≤ ν.real Set.univ * measurePairing (fun x ↦ (f x) ^ 2) ν := by
  have h := sq_measurePairing_mul_le (ν := ν) (f := fun _ ↦ (1 : ℝ)) measurable_const
    ⟨1, fun _ ↦ by norm_num⟩ hf hf_bdd
  simpa only [one_mul, one_pow, measurePairing_const_one] using h

end AnalyticHelpers

section BranchingAndModeFactor

variable {d : ℕ}

/-- Exact logistic branching step `y ↦ y / (1 + (δ / 2) * y)`. -/
noncomputable def branchMap (δ : ℝ≥0) (y : ℝ) : ℝ := y / (1 + ((δ : ℝ) / 2) * y)

/-- At step size `0`, `branchMap` is the identity. -/
@[simp] lemma branchMap_zero (y : ℝ) : branchMap 0 y = y := by
  simp [branchMap]

/-- `branchMap δ` fixes `0`. -/
@[simp] lemma branchMap_apply_zero (δ : ℝ≥0) : branchMap δ 0 = 0 := by
  simp [branchMap]

/-- Denominator of `branchMap δ y` is at least `1` for `y ≥ 0`. -/
lemma one_le_branchDenom (δ : ℝ≥0) {y : ℝ} (hy : 0 ≤ y) :
    1 ≤ 1 + ((δ : ℝ) / 2) * y := by
  have : 0 ≤ ((δ : ℝ) / 2) * y := mul_nonneg (div_nonneg δ.coe_nonneg (by norm_num)) hy
  linarith

/-- `branchMap δ y` is nonnegative and at most `y` for `y ≥ 0`. -/
lemma branchMap_nonneg_and_le (δ : ℝ≥0) {y : ℝ} (hy : 0 ≤ y) :
    0 ≤ branchMap δ y ∧ branchMap δ y ≤ y := by
  have hD : 1 ≤ 1 + ((δ : ℝ) / 2) * y := one_le_branchDenom δ hy
  exact ⟨div_nonneg hy (by linarith), div_le_self hy hD⟩

/-- Exact expansion and remainder bounds for `y - branchMap δ y` on `y ≥ 0`. -/
lemma branchMap_sub_bounds (δ : ℝ≥0) {y : ℝ} (hy : 0 ≤ y) :
    0 ≤ y - branchMap δ y ∧
      y - branchMap δ y ≤ ((δ : ℝ) / 2) * y ^ 2 ∧
      0 ≤ ((δ : ℝ) / 2) * y ^ 2 - (y - branchMap δ y) ∧
      ((δ : ℝ) / 2) * y ^ 2 - (y - branchMap δ y) ≤ ((δ : ℝ) / 2) ^ 2 * (1 + y ^ 4) := by
  have hD : 1 ≤ 1 + ((δ : ℝ) / 2) * y := one_le_branchDenom δ hy
  have hDpos : 0 < 1 + ((δ : ℝ) / 2) * y := by linarith
  have hdiff : y - branchMap δ y = ((δ : ℝ) / 2) * y ^ 2 / (1 + ((δ : ℝ) / 2) * y) := by
    rw [branchMap]; field_simp [hDpos.ne']; ring
  have hrem : ((δ : ℝ) / 2) * y ^ 2 - (y - branchMap δ y) =
      ((δ : ℝ) / 2) ^ 2 * y ^ 3 / (1 + ((δ : ℝ) / 2) * y) := by
    rw [hdiff]; field_simp [hDpos.ne']; ring
  have hδ2 : 0 ≤ (δ : ℝ) / 2 := div_nonneg δ.coe_nonneg (by norm_num)
  have hy3 : y ^ 3 ≤ 1 + y ^ 4 := by
    by_cases h1 : y ≤ 1
    · have hy2 : y ^ 2 ≤ 1 := by nlinarith
      have : y ^ 3 ≤ 1 := by nlinarith [sq_nonneg y]
      linarith [pow_nonneg hy 4]
    · push Not at h1
      have : y ^ 3 ≤ y ^ 4 := by
        have hpos : 0 ≤ y ^ 3 := pow_nonneg hy 3
        nlinarith [show y ^ 4 = y ^ 3 * y by ring]
      linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hdiff]; exact div_nonneg (mul_nonneg hδ2 (sq_nonneg y)) hDpos.le
  · rw [hdiff]; exact div_le_self (mul_nonneg hδ2 (sq_nonneg y)) hD
  · rw [hrem]; exact div_nonneg (mul_nonneg (sq_nonneg _) (pow_nonneg hy 3)) hDpos.le
  · rw [hrem]
    exact (div_le_self (mul_nonneg (sq_nonneg _) (pow_nonneg hy 3)) hD).trans
      (mul_le_mul_of_nonneg_left hy3 (sq_nonneg _))

/-- Smoothness and first/second derivative formulas for `branchMap δ` at `y ≥ 0`. -/
lemma branchMap_deriv_props (δ : ℝ≥0) {y : ℝ} (hy : 0 ≤ y) :
    ContDiffAt ℝ 2 (branchMap δ) y ∧
      deriv (branchMap δ) y = 1 / (1 + ((δ : ℝ) / 2) * y) ^ 2 ∧
      deriv (deriv (branchMap δ)) y = -(δ : ℝ) / (1 + ((δ : ℝ) / 2) * y) ^ 3 := by
  have hD : 1 ≤ 1 + ((δ : ℝ) / 2) * y := one_le_branchDenom δ hy
  have hDne : 1 + ((δ : ℝ) / 2) * y ≠ 0 := by linarith
  have hcd : ContDiffAt ℝ 2 (branchMap δ) y :=
    contDiffAt_id.div (contDiffAt_const.add (contDiffAt_const.mul contDiffAt_id)) hDne
  have hden_at : ∀ z, HasDerivAt (fun w ↦ 1 + ((δ : ℝ) / 2) * w) ((δ : ℝ) / 2) z := fun z ↦ by
    have h1 := ((hasDerivAt_id' z).const_mul ((δ : ℝ) / 2)).const_add 1
    simpa only [mul_one] using h1
  have hderiv_at : ∀ z, 1 + ((δ : ℝ) / 2) * z ≠ 0 →
      HasDerivAt (branchMap δ) (1 / (1 + ((δ : ℝ) / 2) * z) ^ 2) z := fun z hz ↦ by
    have hq := (hasDerivAt_id z).div (hden_at z) hz
    have hfun : (fun w ↦ id w / (1 + ((δ : ℝ) / 2) * w)) = branchMap δ := by ext w; rfl
    have hval : (1 * (1 + ((δ : ℝ) / 2) * z) - z * ((δ : ℝ) / 2)) /
        (1 + ((δ : ℝ) / 2) * z) ^ 2 = 1 / (1 + ((δ : ℝ) / 2) * z) ^ 2 := by
      field_simp [hz]; ring
    rw [← hfun, ← hval]
    exact hq
  have hd1 : deriv (branchMap δ) y = 1 / (1 + ((δ : ℝ) / 2) * y) ^ 2 :=
    (hderiv_at y hDne).deriv
  have hev : deriv (branchMap δ) =ᶠ[𝓝 y] fun z ↦ 1 / (1 + ((δ : ℝ) / 2) * z) ^ 2 := by
    have hopen : IsOpen {z : ℝ | 1 + ((δ : ℝ) / 2) * z ≠ 0} :=
      isOpen_ne.preimage (continuous_const.add (continuous_const.mul continuous_id))
    filter_upwards [hopen.mem_nhds hDne] with z hz
    exact (hderiv_at z hz).deriv
  have hd2_aux : HasDerivAt (fun z ↦ 1 / (1 + ((δ : ℝ) / 2) * z) ^ 2)
      (-(δ : ℝ) / (1 + ((δ : ℝ) / 2) * y) ^ 3) y := by
    have hinv := (hasDerivAt_const y (1 : ℝ)).div ((hden_at y).pow 2) (pow_ne_zero 2 hDne)
    have hval : (0 * (1 + ((δ : ℝ) / 2) * y) ^ 2 -
        1 * ((2 : ℕ) * (1 + ((δ : ℝ) / 2) * y) ^ (2 - 1) * ((δ : ℝ) / 2))) /
        ((1 + ((δ : ℝ) / 2) * y) ^ 2) ^ 2 =
        -(δ : ℝ) / (1 + ((δ : ℝ) / 2) * y) ^ 3 := by
      field_simp [hDne]; ring
    rw [← hval]
    exact hinv
  exact ⟨hcd, hd1, (hev.deriv_eq).trans hd2_aux.deriv⟩

/-- Composition of `branchMap δ` with a nonnegative `IsBoundedC2` function preserves `IsBoundedC2`,
contracts gradients, and controls the Laplacian. -/
theorem branchMap_comp_props (δ : ℝ≥0) {v : EuclideanSpace ℝ (Fin d) → ℝ}
    (hv : IsBoundedC2 v) (hv_nn : ∀ x, 0 ≤ v x) :
    IsBoundedC2 (fun x ↦ branchMap δ (v x)) ∧
      (∀ x, ‖fderiv ℝ (fun y ↦ branchMap δ (v y)) x‖ ≤ ‖fderiv ℝ v x‖) ∧
      (∀ x, |Δ (fun y ↦ branchMap δ (v y)) x| ≤ |Δ v x| + (δ : ℝ) * ‖fderiv ℝ v x‖ ^ 2) := by
  have hcd : ContDiff ℝ 2 (fun x ↦ branchMap δ (v x)) :=
    contDiff_iff_contDiffAt.mpr fun x ↦
      (branchMap_deriv_props δ (hv_nn x)).1.comp x hv.1.contDiffAt
  have hgrad : ∀ x, ‖fderiv ℝ (fun y ↦ branchMap δ (v y)) x‖ ≤ ‖fderiv ℝ v x‖ := fun x ↦ by
    have hprops := branchMap_deriv_props δ (hv_nn x)
    have hD : 1 ≤ 1 + ((δ : ℝ) / 2) * v x := one_le_branchDenom δ (hv_nn x)
    have hfd : fderiv ℝ (fun y ↦ branchMap δ (v y)) x =
        deriv (branchMap δ) (v x) • fderiv ℝ v x :=
      (((hprops.1.differentiableAt (by norm_num)).hasDerivAt).comp_hasFDerivAt x
        (hv.1.differentiable (by norm_num) x).hasFDerivAt).fderiv
    rw [hfd, norm_smul, Real.norm_eq_abs, hprops.2.1,
      abs_of_nonneg (div_nonneg zero_le_one (sq_nonneg _))]
    exact mul_le_of_le_one_left (norm_nonneg _) (div_le_one_of_le₀ (by nlinarith) (sq_nonneg _))
  have hlap : ∀ x, |Δ (fun y ↦ branchMap δ (v y)) x| ≤ |Δ v x| + (δ : ℝ) * ‖fderiv ℝ v x‖ ^ 2 :=
    fun x ↦ by
      have hprops := branchMap_deriv_props δ (hv_nn x)
      have hD : 1 ≤ 1 + ((δ : ℝ) / 2) * v x := one_le_branchDenom δ (hv_nn x)
      have hcomp := hprops.1.laplacian_comp hv.1.contDiffAt
      have hgn : ‖∇ v x‖ = ‖fderiv ℝ v x‖ := LinearIsometryEquiv.norm_map _ _
      change |Δ (branchMap δ ∘ v) x| ≤ _
      rw [hcomp, hprops.2.1, hprops.2.2, hgn]
      refine (abs_add_le _ _).trans ?_
      have h1 : |(-(δ : ℝ)) / (1 + ((δ : ℝ) / 2) * v x) ^ 3 * ‖fderiv ℝ v x‖ ^ 2| ≤
          (δ : ℝ) * ‖fderiv ℝ v x‖ ^ 2 := by
        rw [abs_mul, abs_div, abs_neg, abs_of_nonneg δ.coe_nonneg,
          abs_of_nonneg (pow_nonneg (by linarith) 3), abs_of_nonneg (sq_nonneg _)]
        exact mul_le_mul_of_nonneg_right
          (div_le_self δ.coe_nonneg (by nlinarith [sq_nonneg (1 + ((δ : ℝ) / 2) * v x)]))
          (sq_nonneg _)
      have h2 : |1 / (1 + ((δ : ℝ) / 2) * v x) ^ 2 * Δ v x| ≤ |Δ v x| := by
        rw [abs_mul, abs_of_nonneg (div_nonneg zero_le_one (sq_nonneg _))]
        exact mul_le_of_le_one_left (abs_nonneg _)
          (div_le_one_of_le₀ (by nlinarith) (sq_nonneg _))
      linarith
  obtain ⟨M₀, hM₀⟩ := hv.2.1
  obtain ⟨M₁, hM₁⟩ := hv.2.2.1
  obtain ⟨M₂, hM₂⟩ := hv.2.2.2
  refine ⟨⟨hcd, ⟨M₀, fun x ↦ ?_⟩, ⟨M₁, fun x ↦ (hgrad x).trans (hM₁ x)⟩,
    ⟨M₂ + (δ : ℝ) * M₁ ^ 2, fun x ↦ ?_⟩⟩, hgrad, hlap⟩
  · have hb := branchMap_nonneg_and_le δ (hv_nn x)
    rw [abs_of_nonneg hb.1]
    exact hb.2.trans ((le_abs_self (v x)).trans (hM₀ x))
  · exact (hlap x).trans (add_le_add (hM₂ x)
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hM₁ x) 2) δ.coe_nonneg))

/-- Single-mode Rademacher step index `(i, s) ∈ Fin (N + 1) × Bool`. -/
abbrev ModeStep (N : ℕ) := Fin (N + 1) × Bool

/-- Multiplicative Rademacher factor `1 + √((N + 1) * δ) * sgn(s) * h_i(x)`. -/
noncomputable def modeFactor (N : ℕ) (h : Fin (N + 1) → EuclideanSpace ℝ (Fin d) → ℝ)
    (δ : ℝ≥0) (ξ : ModeStep N) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  1 + Real.sqrt (((N + 1 : ℕ) : ℝ) * (δ : ℝ)) * rademacherSign ξ.2 * h ξ.1 x

/-- Definitional unfolding of `modeFactor`. -/
lemma modeFactor_def (N : ℕ) (h : Fin (N + 1) → EuclideanSpace ℝ (Fin d) → ℝ)
    (δ : ℝ≥0) (ξ : ModeStep N) (x : EuclideanSpace ℝ (Fin d)) :
    modeFactor N h δ ξ x =
      1 + Real.sqrt (((N + 1 : ℕ) : ℝ) * (δ : ℝ)) * rademacherSign ξ.2 * h ξ.1 x := rfl

/-- At step size `0`, `modeFactor` is identically `1`. -/
@[simp] lemma modeFactor_zero (N : ℕ) (h : Fin (N + 1) → EuclideanSpace ℝ (Fin d) → ℝ)
    (ξ : ModeStep N) (x : EuclideanSpace ℝ (Fin d)) :
    modeFactor N h 0 ξ x = 1 := by
  simp [modeFactor]

/-- Under `((N + 1) : ℝ) * δ * C_g ≤ 1 / 4`, the single-mode factor lies in `[1 / 2, 3 / 2]`. -/
lemma modeFactor_bounds {N : ℕ} {h : Fin (N + 1) → EuclideanSpace ℝ (Fin d) → ℝ}
    {C_g : ℝ} (hsum_sq : ∀ x, ∑ i : Fin (N + 1), (h i x) ^ 2 ≤ C_g)
    {δ : ℝ≥0} (hsmall : ((N + 1 : ℕ) : ℝ) * (δ : ℝ) * C_g ≤ 1 / 4)
    (ξ : ModeStep N) (x : EuclideanSpace ℝ (Fin d)) :
    1 / 2 ≤ modeFactor N h δ ξ x ∧ modeFactor N h δ ξ x ≤ 3 / 2 := by
  have hsq_i : (h ξ.1 x) ^ 2 ≤ C_g :=
    (Finset.single_le_sum (f := fun i : Fin (N + 1) ↦ (h i x) ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ ξ.1)).trans (hsum_sq x)
  have hKδ : 0 ≤ ((N + 1 : ℕ) : ℝ) * (δ : ℝ) := by positivity
  set t := Real.sqrt (((N + 1 : ℕ) : ℝ) * (δ : ℝ)) * rademacherSign ξ.2 * h ξ.1 x
  have ht_sq : t ^ 2 ≤ 1 / 4 := by
    calc t ^ 2 = ((N + 1 : ℕ) : ℝ) * (δ : ℝ) * (h ξ.1 x) ^ 2 := by
          dsimp only [t]
          rw [mul_pow, mul_pow, Real.sq_sqrt hKδ, sq_rademacherSign, mul_one]
      _ ≤ ((N + 1 : ℕ) : ℝ) * (δ : ℝ) * C_g := mul_le_mul_of_nonneg_left hsq_i hKδ
      _ ≤ 1 / 4 := hsmall
  have ht_abs : |t| ≤ 1 / 2 := by nlinarith [sq_abs t, abs_nonneg t]
  rw [abs_le] at ht_abs
  dsimp only [modeFactor]; constructor <;> linarith

/-- Exact mean of `modeFactor` is `1`. -/
lemma finAvg_modeFactor (N : ℕ) (h : Fin (N + 1) → EuclideanSpace ℝ (Fin d) → ℝ)
    (δ : ℝ≥0) (x : EuclideanSpace ℝ (Fin d)) :
    finAvg (fun ξ : ModeStep N ↦ modeFactor N h δ ξ x) = 1 := by
  rw [finAvg_prod]
  have hinner : ∀ i : Fin (N + 1),
      finAvg (fun s : Bool ↦ modeFactor N h δ (i, s) x) = 1 := fun i ↦ by
    rw [finAvg_bool]; simp [modeFactor]; ring
  simp_rw [hinner, finAvg_const]

/-- Exact centered mean `finAvg (modeFactor - 1) = 0`. -/
lemma finAvg_modeFactor_sub_one (N : ℕ) (h : Fin (N + 1) → EuclideanSpace ℝ (Fin d) → ℝ)
    (δ : ℝ≥0) (x : EuclideanSpace ℝ (Fin d)) :
    finAvg (fun ξ : ModeStep N ↦ modeFactor N h δ ξ x - 1) = 0 := by
  rw [finAvg_sub, finAvg_modeFactor, finAvg_const, sub_self]

/-- Exact covariance of `modeFactor - 1` is `δ * ∑ i h_i(x) h_i(y)`. -/
lemma finAvg_modeFactor_cov (N : ℕ) (h : Fin (N + 1) → EuclideanSpace ℝ (Fin d) → ℝ)
    (δ : ℝ≥0) (x y : EuclideanSpace ℝ (Fin d)) :
    finAvg (fun ξ : ModeStep N ↦ (modeFactor N h δ ξ x - 1) * (modeFactor N h δ ξ y - 1)) =
      (δ : ℝ) * ∑ i : Fin (N + 1), h i x * h i y := by
  rw [finAvg_prod]
  have hKpos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
  have hKδ : 0 ≤ ((N + 1 : ℕ) : ℝ) * (δ : ℝ) := by positivity
  have hinner : ∀ i : Fin (N + 1),
      finAvg (fun s : Bool ↦ (modeFactor N h δ (i, s) x - 1) *
        (modeFactor N h δ (i, s) y - 1)) =
      ((N + 1 : ℕ) : ℝ) * (δ : ℝ) * (h i x * h i y) := fun i ↦ by
    rw [finAvg_bool]
    simp only [modeFactor, rademacherSign_true, rademacherSign_false, add_sub_cancel_left]
    have hcalc : (Real.sqrt (((N + 1 : ℕ) : ℝ) * (δ : ℝ)) * 1 * h i x *
          (Real.sqrt (((N + 1 : ℕ) : ℝ) * (δ : ℝ)) * 1 * h i y) +
        Real.sqrt (((N + 1 : ℕ) : ℝ) * (δ : ℝ)) * -1 * h i x *
          (Real.sqrt (((N + 1 : ℕ) : ℝ) * (δ : ℝ)) * -1 * h i y)) / 2 =
        (Real.sqrt (((N + 1 : ℕ) : ℝ) * (δ : ℝ)) * Real.sqrt (((N + 1 : ℕ) : ℝ) * (δ : ℝ))) *
          (h i x * h i y) := by ring
    rw [hcalc, Real.mul_self_sqrt hKδ]
  simp_rw [hinner, finAvg, Fintype.card_fin, ← Finset.mul_sum]
  field_simp [hKpos.ne']

/-- Second moment of `modeFactor` is bounded by `exp (C_g * δ)`. -/
lemma finAvg_modeFactor_sq_le {N : ℕ} {h : Fin (N + 1) → EuclideanSpace ℝ (Fin d) → ℝ}
    {C_g : ℝ} (hsum_sq : ∀ x, ∑ i : Fin (N + 1), (h i x) ^ 2 ≤ C_g)
    (δ : ℝ≥0) (x : EuclideanSpace ℝ (Fin d)) :
    finAvg (fun ξ : ModeStep N ↦ (modeFactor N h δ ξ x) ^ 2) ≤ Real.exp (C_g * (δ : ℝ)) := by
  have hexp : (fun ξ : ModeStep N ↦ (modeFactor N h δ ξ x) ^ 2) =
      fun ξ ↦ 1 + 2 * (modeFactor N h δ ξ x - 1) +
        (modeFactor N h δ ξ x - 1) * (modeFactor N h δ ξ x - 1) := by ext ξ; ring
  rw [hexp, finAvg_add, finAvg_add, finAvg_const, finAvg_const_mul, finAvg_modeFactor_sub_one,
    finAvg_modeFactor_cov, mul_zero, add_zero]
  have hsq : ∑ i : Fin (N + 1), h i x * h i x ≤ C_g := by
    simpa only [sq] using hsum_sq x
  have hle : 1 + (δ : ℝ) * ∑ i : Fin (N + 1), h i x * h i x ≤ 1 + C_g * (δ : ℝ) := by
    have := mul_le_mul_of_nonneg_left hsq δ.coe_nonneg
    linarith
  exact hle.trans (by linarith [Real.add_one_le_exp (C_g * (δ : ℝ))])

/-- Fourth moment of `modeFactor` is bounded by `exp (7 * C_g * δ)`. -/
lemma finAvg_modeFactor_pow4_le {N : ℕ} {h : Fin (N + 1) → EuclideanSpace ℝ (Fin d) → ℝ}
    {C_g : ℝ} (hsum_sq : ∀ x, ∑ i : Fin (N + 1), (h i x) ^ 2 ≤ C_g)
    {δ : ℝ≥0} (hsmall : ((N + 1 : ℕ) : ℝ) * (δ : ℝ) * C_g ≤ 1 / 4)
    (x : EuclideanSpace ℝ (Fin d)) :
    finAvg (fun ξ : ModeStep N ↦ (modeFactor N h δ ξ x) ^ 4) ≤
      Real.exp (7 * C_g * (δ : ℝ)) := by
  rw [finAvg_prod]
  have hKpos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
  have hKδ : 0 ≤ ((N + 1 : ℕ) : ℝ) * (δ : ℝ) := by positivity
  have hinner : ∀ i : Fin (N + 1),
      finAvg (fun s : Bool ↦ (modeFactor N h δ (i, s) x) ^ 4) ≤
      1 + 7 * (((N + 1 : ℕ) : ℝ) * (δ : ℝ) * (h i x) ^ 2) := fun i ↦ by
    rw [finAvg_bool]
    simp only [modeFactor, rademacherSign_true, rademacherSign_false]
    set a := Real.sqrt (((N + 1 : ℕ) : ℝ) * (δ : ℝ)) * h i x
    have ha_sq : a ^ 2 = ((N + 1 : ℕ) : ℝ) * (δ : ℝ) * (h i x) ^ 2 := by
      dsimp only [a]; rw [mul_pow, Real.sq_sqrt hKδ]
    have hhi_sq : (h i x) ^ 2 ≤ C_g :=
      (Finset.single_le_sum (f := fun j : Fin (N + 1) ↦ (h j x) ^ 2)
        (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)).trans (hsum_sq x)
    have ha_le1 : a ^ 2 ≤ 1 := by
      rw [ha_sq]
      exact (mul_le_mul_of_nonneg_left hhi_sq hKδ).trans (by linarith)
    have hcalc : ((1 + Real.sqrt (((N + 1 : ℕ) : ℝ) * (δ : ℝ)) * 1 * h i x) ^ 4 +
        (1 + Real.sqrt (((N + 1 : ℕ) : ℝ) * (δ : ℝ)) * -1 * h i x) ^ 4) / 2 =
        1 + 6 * a ^ 2 + (a ^ 2) ^ 2 := by dsimp only [a]; ring
    rw [hcalc, ← ha_sq]
    nlinarith [sq_nonneg a]
  have havg_eq : finAvg (fun i : Fin (N + 1) ↦
        1 + 7 * (((N + 1 : ℕ) : ℝ) * (δ : ℝ) * (h i x) ^ 2)) =
      1 + 7 * (δ : ℝ) * ∑ i : Fin (N + 1), (h i x) ^ 2 := by
    rw [finAvg_add, finAvg_const, finAvg, Fintype.card_fin]
    have heq : ∑ i : Fin (N + 1), 7 * (((N + 1 : ℕ) : ℝ) * (δ : ℝ) * (h i x) ^ 2) =
        ((N + 1 : ℕ) : ℝ) * (7 * (δ : ℝ) * ∑ i : Fin (N + 1), (h i x) ^ 2) := by
      rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [heq, mul_div_cancel_left₀ _ hKpos.ne']
  have havg : finAvg (fun a : Fin (N + 1) ↦
        finAvg (fun s : Bool ↦ (modeFactor N h δ (a, s) x) ^ 4)) ≤
      1 + 7 * (δ : ℝ) * ∑ i : Fin (N + 1), (h i x) ^ 2 :=
    (finAvg_mono hinner).trans_eq havg_eq
  have hle : 1 + 7 * (δ : ℝ) * ∑ i : Fin (N + 1), (h i x) ^ 2 ≤ 1 + 7 * C_g * (δ : ℝ) := by
    have := mul_le_mul_of_nonneg_left (hsum_sq x)
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 7) δ.coe_nonneg)
    linarith
  exact (havg.trans hle).trans (by linarith [Real.add_one_le_exp (7 * C_g * (δ : ℝ))])

end BranchingAndModeFactor

section DualIterateCore

variable {d : ℕ}

/-- One backward step of the single-mode Rademacher Trotter dual: heat semigroup, logistic
branching map, and single-mode multiplicative factor. -/
noncomputable def dualStep (N : ℕ) (h : Fin (N + 1) → EuclideanSpace ℝ (Fin d) → ℝ)
    (δ : ℝ≥0) (ξ : ModeStep N) (w : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  branchMap δ (heatSemigroupApply δ w x) * modeFactor N h δ ξ x

/-- Definitional unfolding of `dualStep`. -/
lemma dualStep_def (N : ℕ) (h : Fin (N + 1) → EuclideanSpace ℝ (Fin d) → ℝ)
    (δ : ℝ≥0) (ξ : ModeStep N) (w : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    dualStep N h δ ξ w x =
      branchMap δ (heatSemigroupApply δ w x) * modeFactor N h δ ξ x := rfl

/-- Iterated `k`-step randomized Trotter dual starting from `u`. -/
noncomputable def dualIterate (N : ℕ) (h : Fin (N + 1) → EuclideanSpace ℝ (Fin d) → ℝ)
    (δ : ℝ≥0) (u : EuclideanSpace ℝ (Fin d) → ℝ) :
    ∀ k : ℕ, (Fin k → ModeStep N) → EuclideanSpace ℝ (Fin d) → ℝ
  | 0, _ => u
  | k + 1, ξ => dualStep N h δ (ξ 0) (dualIterate N h δ u k (Fin.tail ξ))

/-- `dualIterate` at `k = 0` is `u`. -/
@[simp] lemma dualIterate_zero (N : ℕ) (h : Fin (N + 1) → EuclideanSpace ℝ (Fin d) → ℝ)
    (δ : ℝ≥0) (u : EuclideanSpace ℝ (Fin d) → ℝ) (ξ : Fin 0 → ModeStep N) :
    dualIterate N h δ u 0 ξ = u := rfl

/-- Recursive unfolding of `dualIterate` at `k + 1`. -/
@[simp] lemma dualIterate_succ (N : ℕ) (h : Fin (N + 1) → EuclideanSpace ℝ (Fin d) → ℝ)
    (δ : ℝ≥0) (u : EuclideanSpace ℝ (Fin d) → ℝ) (k : ℕ) (ξ : Fin (k + 1) → ModeStep N) :
    dualIterate N h δ u (k + 1) ξ =
      dualStep N h δ (ξ 0) (dualIterate N h δ u k (Fin.tail ξ)) := rfl

/-- `dualStep` preserves nonnegativity and `IsBoundedC2`. -/
theorem dualStep_nonneg_and_isBoundedC2 {N : ℕ}
    {h : Fin (N + 1) → EuclideanSpace ℝ (Fin d) → ℝ}
    {C_g : ℝ} (hh_c2 : ∀ i, IsBoundedC2 (h i))
    (hsum_sq : ∀ x, ∑ i : Fin (N + 1), (h i x) ^ 2 ≤ C_g)
    {δ : ℝ≥0} (hsmall : ((N + 1 : ℕ) : ℝ) * (δ : ℝ) * C_g ≤ 1 / 4)
    {w : EuclideanSpace ℝ (Fin d) → ℝ} (hw : IsBoundedC2 w) (hw_nn : ∀ x, 0 ≤ w x)
    (ξ : ModeStep N) :
    (∀ x, 0 ≤ dualStep N h δ ξ w x) ∧ IsBoundedC2 (dualStep N h δ ξ w) := by
  have hv_c2 : IsBoundedC2 (heatSemigroupApply δ w) := by
    by_cases hδ : 0 < δ
    · exact isBoundedC2_heatSemigroupApply hδ hw.measurable hw.2.1
    · have hδ0 : δ = 0 := nonpos_iff_eq_zero.mp (not_lt.mp hδ)
      subst hδ0; simpa only [show heatSemigroupApply 0 w = w from by ext x; simp] using hw
  have hv_nn : ∀ x, 0 ≤ heatSemigroupApply δ w x := heatSemigroupApply_nonneg hw_nn δ
  have hbr := branchMap_comp_props δ hv_c2 hv_nn
  have hmf_c2 : IsBoundedC2 (modeFactor N h δ ξ) := by
    set c := Real.sqrt (((N + 1 : ℕ) : ℝ) * (δ : ℝ)) * rademacherSign ξ.2
    have heq : modeFactor N h δ ξ = fun x ↦ 1 + c * h ξ.1 x := rfl
    rw [heq]
    have hch : IsBoundedC2 (fun x ↦ c * h ξ.1 x) :=
      isBoundedC2_mul (isBoundedC2_const c) (hh_c2 ξ.1)
    obtain ⟨B₀, hB₀⟩ := hch.2.1
    obtain ⟨B₁, hB₁⟩ := hch.2.2.1
    obtain ⟨B₂, hB₂⟩ := hch.2.2.2
    refine ⟨contDiff_const.add hch.1, ⟨1 + B₀, fun x ↦ ?_⟩, ⟨B₁, fun x ↦ ?_⟩, ⟨B₂, fun x ↦ ?_⟩⟩
    · exact (abs_add_le 1 _).trans (by rw [abs_one]; linarith [hB₀ x])
    · have hfd : fderiv ℝ (fun y ↦ 1 + c * h ξ.1 y) x = fderiv ℝ (fun y ↦ c * h ξ.1 y) x :=
        fderiv_const_add (1 : ℝ)
      rw [hfd]; exact hB₁ x
    · have hlap : Δ (fun y ↦ 1 + c * h ξ.1 y) x = Δ (fun y ↦ c * h ξ.1 y) x := by
        have h1 := (contDiffAt_const (x := x) (c := (1 : ℝ))).laplacian_add
          (hch.1.contDiffAt (x := x))
        have hfun : (fun y ↦ 1 + c * h ξ.1 y) = (fun _ ↦ (1 : ℝ)) + fun y ↦ c * h ξ.1 y := rfl
        rw [hfun, h1, laplacian_const, Pi.zero_apply, zero_add]
      rw [hlap]; exact hB₂ x
  refine ⟨fun x ↦ mul_nonneg (branchMap_nonneg_and_le δ (hv_nn x)).1
      (by linarith [(modeFactor_bounds hsum_sq hsmall ξ x).1]),
    isBoundedC2_mul hbr.1 hmf_c2⟩

/-- `dualIterate` preserves nonnegativity and `IsBoundedC2` for every step `k` and path `ξ`. -/
theorem dualIterate_nonneg_and_isBoundedC2 {N : ℕ}
    {h : Fin (N + 1) → EuclideanSpace ℝ (Fin d) → ℝ}
    {C_g : ℝ} (hh_c2 : ∀ i, IsBoundedC2 (h i))
    (hsum_sq : ∀ x, ∑ i : Fin (N + 1), (h i x) ^ 2 ≤ C_g)
    {δ : ℝ≥0} (hsmall : ((N + 1 : ℕ) : ℝ) * (δ : ℝ) * C_g ≤ 1 / 4)
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : IsBoundedC2 u) (hu_nn : ∀ x, 0 ≤ u x) :
    ∀ k (ξ : Fin k → ModeStep N),
      (∀ x, 0 ≤ dualIterate N h δ u k ξ x) ∧ IsBoundedC2 (dualIterate N h δ u k ξ)
  | 0, _ => ⟨hu_nn, hu⟩
  | k + 1, ξ => by
    have ih := dualIterate_nonneg_and_isBoundedC2 hh_c2 hsum_sq hsmall hu hu_nn k (Fin.tail ξ)
    exact dualStep_nonneg_and_isBoundedC2 hh_c2 hsum_sq hsmall ih.2 ih.1 (ξ 0)

/-- Uniform pointwise `L²` bound on `dualIterate`:
`finAvg (U_k(ξ, x)^2) ≤ M^2 * exp (C_g * k * δ)`, independent of `N` and mode smoothness. -/
theorem finAvg_dualIterate_sq_le {N : ℕ}
    {h : Fin (N + 1) → EuclideanSpace ℝ (Fin d) → ℝ}
    {C_g : ℝ} (hh_c2 : ∀ i, IsBoundedC2 (h i))
    (hsum_sq : ∀ x, ∑ i : Fin (N + 1), (h i x) ^ 2 ≤ C_g)
    {δ : ℝ≥0} (hsmall : ((N + 1 : ℕ) : ℝ) * (δ : ℝ) * C_g ≤ 1 / 4)
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : IsBoundedC2 u) (hu_nn : ∀ x, 0 ≤ u x)
    {M : ℝ} (hM : ∀ x, |u x| ≤ M) :
    ∀ k x, finAvg (fun ξ : Fin k → ModeStep N ↦ (dualIterate N h δ u k ξ x) ^ 2) ≤
      M ^ 2 * Real.exp (C_g * (k : ℝ) * (δ : ℝ))
  | 0, x => by
    simp only [dualIterate_zero, finAvg_const, Nat.cast_zero, mul_zero, zero_mul, Real.exp_zero,
      mul_one]
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hM x) 2
  | k + 1, x => by
    rw [finAvg_fin_succ]
    have hreg := dualIterate_nonneg_and_isBoundedC2 hh_c2 hsum_sq hsmall hu hu_nn k
    have hstep : ∀ ξ₀ : ModeStep N,
        finAvg (fun ξ' : Fin k → ModeStep N ↦
          (dualIterate N h δ u (k + 1) (Fin.cons ξ₀ ξ') x) ^ 2) ≤
        (modeFactor N h δ ξ₀ x) ^ 2 * (M ^ 2 * Real.exp (C_g * (k : ℝ) * (δ : ℝ))) := fun ξ₀ ↦ by
      have h1 : ∀ ξ' : Fin k → ModeStep N,
          (dualIterate N h δ u (k + 1) (Fin.cons ξ₀ ξ') x) ^ 2 ≤
          (modeFactor N h δ ξ₀ x) ^ 2 *
            heatSemigroupApply δ (fun y ↦ (dualIterate N h δ u k ξ' y) ^ 2) x := fun ξ' ↦ by
        simp only [dualIterate_succ, Fin.cons_zero, Fin.tail_cons, dualStep, mul_pow]
        have hv_nn := heatSemigroupApply_nonneg (hreg ξ').1 δ x
        have hbr := branchMap_nonneg_and_le δ hv_nn
        have hsq := sq_heatSemigroupApply_le (hreg ξ').2.measurable (hreg ξ').2.2.1 δ x
        have hle : (branchMap δ (heatSemigroupApply δ (dualIterate N h δ u k ξ') x)) ^ 2 ≤
            heatSemigroupApply δ (fun y ↦ (dualIterate N h δ u k ξ' y) ^ 2) x :=
          (pow_le_pow_left₀ hbr.1 hbr.2 2).trans hsq
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_left hle (sq_nonneg _)
      refine (finAvg_mono h1).trans ?_
      rw [finAvg_const_mul, finAvg_heatSemigroupApply (fun ξ' ↦ (hreg ξ').2.measurable.pow_const 2)
        (fun ξ' ↦ by
          obtain ⟨B, hB⟩ := (hreg ξ').2.2.1
          exact ⟨B ^ 2, fun y ↦ by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hB y) 2⟩)]
      refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
      have hih := finAvg_dualIterate_sq_le hh_c2 hsum_sq hsmall hu hu_nn hM k
      have hmeas_avg : Measurable (fun y ↦
          finAvg (fun ξ' : Fin k → ModeStep N ↦ (dualIterate N h δ u k ξ' y) ^ 2)) := by
        simp only [finAvg]
        exact (Finset.measurable_sum _ fun ξ' _ ↦ (hreg ξ').2.measurable.pow_const 2).div_const _
      have hbdd_avg : ∃ C, ∀ y,
          |finAvg (fun ξ' : Fin k → ModeStep N ↦ (dualIterate N h δ u k ξ' y) ^ 2)| ≤ C :=
        ⟨M ^ 2 * Real.exp (C_g * (k : ℝ) * (δ : ℝ)), fun y ↦ by
          rw [abs_of_nonneg (finAvg_nonneg fun _ ↦ sq_nonneg _)]; exact hih y⟩
      exact (heatSemigroupApply_mono hmeas_avg hbdd_avg measurable_const
        ⟨_, fun _ ↦ le_abs_self _⟩ hih δ x).trans_eq (heatSemigroupApply_const δ _ x)
    refine (finAvg_mono hstep).trans ?_
    rw [finAvg_mul_const]
    have hmf := finAvg_modeFactor_sq_le hsum_sq δ x
    refine (mul_le_mul_of_nonneg_right hmf (by positivity)).trans_eq ?_
    rw [Nat.cast_add, Nat.cast_one]
    have : C_g * ((k : ℝ) + 1) * (δ : ℝ) = C_g * (δ : ℝ) + C_g * (k : ℝ) * (δ : ℝ) := by ring
    rw [this, Real.exp_add]; ring

/-- Uniform pointwise `L⁴` bound on `dualIterate`:
`finAvg (U_k(ξ, x)^4) ≤ M^4 * exp (7 * C_g * k * δ)`, independent of `N` and mode smoothness. -/
theorem finAvg_dualIterate_pow4_le {N : ℕ}
    {h : Fin (N + 1) → EuclideanSpace ℝ (Fin d) → ℝ}
    {C_g : ℝ} (hh_c2 : ∀ i, IsBoundedC2 (h i))
    (hsum_sq : ∀ x, ∑ i : Fin (N + 1), (h i x) ^ 2 ≤ C_g)
    {δ : ℝ≥0} (hsmall : ((N + 1 : ℕ) : ℝ) * (δ : ℝ) * C_g ≤ 1 / 4)
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : IsBoundedC2 u) (hu_nn : ∀ x, 0 ≤ u x)
    {M : ℝ} (hM : ∀ x, |u x| ≤ M) :
    ∀ k x, finAvg (fun ξ : Fin k → ModeStep N ↦ (dualIterate N h δ u k ξ x) ^ 4) ≤
      M ^ 4 * Real.exp (7 * C_g * (k : ℝ) * (δ : ℝ))
  | 0, x => by
    simp only [dualIterate_zero, finAvg_const, Nat.cast_zero, mul_zero, zero_mul, Real.exp_zero,
      mul_one]
    have h4 : (u x) ^ 4 = |u x| ^ 4 := by
      have : (u x) ^ 4 = ((u x) ^ 2) ^ 2 := by ring
      rw [this, ← sq_abs (u x)]; ring
    rw [h4]
    exact pow_le_pow_left₀ (abs_nonneg _) (hM x) 4
  | k + 1, x => by
    rw [finAvg_fin_succ]
    have hreg := dualIterate_nonneg_and_isBoundedC2 hh_c2 hsum_sq hsmall hu hu_nn k
    have hstep : ∀ ξ₀ : ModeStep N,
        finAvg (fun ξ' : Fin k → ModeStep N ↦
          (dualIterate N h δ u (k + 1) (Fin.cons ξ₀ ξ') x) ^ 4) ≤
        (modeFactor N h δ ξ₀ x) ^ 4 * (M ^ 4 * Real.exp (7 * C_g * (k : ℝ) * (δ : ℝ))) :=
      fun ξ₀ ↦ by
        have h1 : ∀ ξ' : Fin k → ModeStep N,
            (dualIterate N h δ u (k + 1) (Fin.cons ξ₀ ξ') x) ^ 4 ≤
            (modeFactor N h δ ξ₀ x) ^ 4 *
              heatSemigroupApply δ (fun y ↦ (dualIterate N h δ u k ξ' y) ^ 4) x := fun ξ' ↦ by
          simp only [dualIterate_succ, Fin.cons_zero, Fin.tail_cons, dualStep, mul_pow]
          have hv_nn := heatSemigroupApply_nonneg (hreg ξ').1 δ x
          have hbr := branchMap_nonneg_and_le δ hv_nn
          have hp4 := pow4_heatSemigroupApply_le (hreg ξ').2.measurable (hreg ξ').2.2.1 δ x
          have hle : (branchMap δ (heatSemigroupApply δ (dualIterate N h δ u k ξ') x)) ^ 4 ≤
              heatSemigroupApply δ (fun y ↦ (dualIterate N h δ u k ξ' y) ^ 4) x :=
            (pow_le_pow_left₀ hbr.1 hbr.2 4).trans hp4
          rw [mul_comm]
          exact mul_le_mul_of_nonneg_left hle (by positivity)
        refine (finAvg_mono h1).trans ?_
        rw [finAvg_const_mul, finAvg_heatSemigroupApply
          (fun ξ' ↦ (hreg ξ').2.measurable.pow_const 4)
          (fun ξ' ↦ by
            obtain ⟨B, hB⟩ := (hreg ξ').2.2.1
            exact ⟨B ^ 4, fun y ↦ by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hB y) 4⟩)]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have hih := finAvg_dualIterate_pow4_le hh_c2 hsum_sq hsmall hu hu_nn hM k
        have hmeas_avg : Measurable (fun y ↦
            finAvg (fun ξ' : Fin k → ModeStep N ↦ (dualIterate N h δ u k ξ' y) ^ 4)) := by
          simp only [finAvg]
          exact (Finset.measurable_sum _ fun ξ' _ ↦ (hreg ξ').2.measurable.pow_const 4).div_const _
        have hbdd_avg : ∃ C, ∀ y,
            |finAvg (fun ξ' : Fin k → ModeStep N ↦ (dualIterate N h δ u k ξ' y) ^ 4)| ≤ C :=
          ⟨M ^ 4 * Real.exp (7 * C_g * (k : ℝ) * (δ : ℝ)), fun y ↦ by
            rw [abs_of_nonneg (finAvg_nonneg fun _ ↦ by positivity)]; exact hih y⟩
        exact (heatSemigroupApply_mono hmeas_avg hbdd_avg measurable_const
          ⟨_, fun _ ↦ le_abs_self _⟩ hih δ x).trans_eq (heatSemigroupApply_const δ _ x)
    refine (finAvg_mono hstep).trans ?_
    rw [finAvg_mul_const]
    have hmf := finAvg_modeFactor_pow4_le hsum_sq hsmall x
    refine (mul_le_mul_of_nonneg_right hmf (by positivity)).trans_eq ?_
    rw [Nat.cast_add, Nat.cast_one]
    have : 7 * C_g * ((k : ℝ) + 1) * (δ : ℝ) =
        7 * C_g * (δ : ℝ) + 7 * C_g * (k : ℝ) * (δ : ℝ) := by ring
    rw [this, Real.exp_add]; ring

end DualIterateCore

end ProbabilityTheory
