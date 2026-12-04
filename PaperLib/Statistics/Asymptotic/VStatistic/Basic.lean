module

public import PaperLib.Statistics.Asymptotic.UStatisticMoment
public import Mathlib.Probability.ProductMeasure
public import TauCeti.MeasureTheory.Constructions.Pi

import Mathlib.Analysis.PSeries
import Mathlib.Probability.StrongLaw
import TauCeti.LinearAlgebra.Matrix.PosSemidef
import TauCeti.Probability.Independence.InfinitePi

/-!
# Empirical $V$-Statistics: Decomposition, Strong Laws, and Compact Uniform SLLN

This module defines bivariate empirical $V$-statistics
$V_n(h; x) = n^{-2} \sum_{i, j : \mathrm{Fin}\,n} h(x_i, x_j)$ and establishes:

1. Algebraic API, `Matrix.PosSemidef` nonnegativity, Hilbert inner-product norm-square identities,
   measurability/integrability under `Measure.pi`, and the exact Hoeffding decomposition into
   `orderedUStatistic` / `empiricalUStat 2` plus the diagonal average.
2. Pointwise continuity of $V_n(V_\theta; x)$ and dominated product-integral continuity of
   $\theta \mapsto \int V_\theta\,d(\mu \otimes \mu)$.
3. Compact uniform strong law of large numbers (`ae_uniform_tendsto_empiricalVStat_of_isCompact`,
   `ae_uniform_tendsto_empiricalVStat_of_isCompact_sSup`) and single-kernel strong laws for
   `empiricalVStat`, `empiricalUStat 2`, and `orderedUStatistic` under integrable diagonal
   envelopes, via fourth-moment Borel–Cantelli on bounded truncations, Etemadi's SLLN on
   $\sqrt{E(x)}$, and countable dense sup/inf brackets.

## Main declarations

- `ProbabilityTheory.empiricalVStat`, `ProbabilityTheory.empiricalVStat_def`,
  `ProbabilityTheory.empiricalVStat_nonneg_of_posSemidef`,
  `ProbabilityTheory.empiricalVStat_inner_eq_norm_sq`,
  `ProbabilityTheory.mul_empiricalVStat_inner_eq_norm_sq`,
  `ProbabilityTheory.empiricalVStat_eq_orderedUStatistic_add_diag`,
  `ProbabilityTheory.empiricalVStat_eq_empiricalUStat_add_diag`.
- `ProbabilityTheory.continuousOn_empiricalVStat`,
  `ProbabilityTheory.continuousOn_integral_prod_of_posSemidef`,
  `ProbabilityTheory.continuous_integral_prod_of_locallyCompactSpace`.
- `ProbabilityTheory.ae_uniform_tendsto_empiricalVStat_of_isCompact`,
  `ProbabilityTheory.ae_uniform_tendsto_empiricalVStat_of_isCompact_sSup`,
  `ProbabilityTheory.ae_tendsto_empiricalVStat_of_posSemidef`,
  `ProbabilityTheory.ae_tendsto_empiricalUStat_of_posSemidef`,
  `ProbabilityTheory.ae_tendsto_orderedUStatistic_of_posSemidef`.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal InnerProductSpace Topology
namespace ProbabilityTheory

/-! ### 1. Empirical $V$-Statistics, Positivity, and $U$-Statistic Decomposition -/

section EmpiricalVStat

/-- Empirical bivariate $V$-statistic of a kernel $h : \alpha \to \alpha \to \mathbb{R}$ on a
sample $x : \mathrm{Fin}\,n \to \alpha$:
$V_n(h; x) = n^{-2} \sum_{i, j : \mathrm{Fin}\,n} h(x_i, x_j)$ ($0$ when $n = 0$). -/
noncomputable def empiricalVStat {α : Type*} {n : ℕ} (h : α → α → ℝ) (x : Fin n → α) : ℝ :=
  ((n : ℝ) ^ 2)⁻¹ * ∑ i : Fin n, ∑ j : Fin n, h (x i) (x j)

/-- Defining formula for `ProbabilityTheory.empiricalVStat`. -/
lemma empiricalVStat_def {α : Type*} {n : ℕ} (h : α → α → ℝ) (x : Fin n → α) :
    empiricalVStat h x = ((n : ℝ) ^ 2)⁻¹ * ∑ i : Fin n, ∑ j : Fin n, h (x i) (x j) := rfl

@[simp, grind =]
theorem empiricalVStat_zero {α : Type*} (h : α → α → ℝ) (x : Fin 0 → α) :
    empiricalVStat h x = 0 := by
  simp [empiricalVStat_def]

@[simp]
theorem empiricalVStat_const {α : Type*} {n : ℕ} (hn : 1 ≤ n) (c : ℝ) (x : Fin n → α) :
    empiricalVStat (fun _ _ ↦ c) x = c := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp only [empiricalVStat_def, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [hn_ne]

@[simp]
theorem empiricalVStat_add {α : Type*} {n : ℕ} (h₁ h₂ : α → α → ℝ) (x : Fin n → α) :
    empiricalVStat (fun a b ↦ h₁ a b + h₂ a b) x = empiricalVStat h₁ x + empiricalVStat h₂ x := by
  simp only [empiricalVStat_def, Finset.sum_add_distrib, mul_add]

@[simp]
theorem empiricalVStat_sub {α : Type*} {n : ℕ} (h₁ h₂ : α → α → ℝ) (x : Fin n → α) :
    empiricalVStat (fun a b ↦ h₁ a b - h₂ a b) x = empiricalVStat h₁ x - empiricalVStat h₂ x := by
  simp only [empiricalVStat_def, Finset.sum_sub_distrib, mul_sub]

@[simp]
theorem empiricalVStat_smul {α : Type*} {n : ℕ} (a : ℝ) (h : α → α → ℝ) (x : Fin n → α) :
    empiricalVStat (fun u v ↦ a * h u v) x = a * empiricalVStat h x := by
  simp only [empiricalVStat_def, ← Finset.mul_sum, mul_left_comm]

/-- Nonnegativity of `empiricalVStat h x` whenever `Matrix.PosSemidef h`. -/
theorem empiricalVStat_nonneg_of_posSemidef {α : Type*} {n : ℕ} {h : α → α → ℝ}
    (hh : Matrix.PosSemidef h) (x : Fin n → α) : 0 ≤ empiricalVStat h x := by
  have hsum := (TauCeti.posSemidef_iff_finite_sum.mp hh).2 x (fun _ ↦ (1 : ℝ))
  simp only [star_trivial, one_mul, mul_one] at hsum
  exact mul_nonneg (inv_nonneg.mpr (sq_nonneg _)) hsum

/-- Symmetry, diagonal nonnegativity, and Cauchy–Schwarz inequality for a positive-semidefinite
kernel `Matrix.PosSemidef h`. -/
theorem posSemidef_props {α : Type*} {h : α → α → ℝ} (hh : Matrix.PosSemidef h) :
    (∀ x y, h x y = h y x) ∧ (∀ x, 0 ≤ h x x) ∧ (∀ x y, h x y ^ 2 ≤ h x x * h y y) := by
  refine ⟨fun x y ↦ by simpa using hh.isHermitian.apply y x, fun x ↦ hh.diag_nonneg,
    fun x y ↦ ?_⟩
  have hdet := (hh.submatrix ![x, y]).det_nonneg
  rw [Matrix.det_fin_two] at hdet
  have hsym : h y x = h x y := by simpa using hh.isHermitian.apply x y
  change 0 ≤ h x x * h y y - h x y * h y x at hdet
  rw [hsym] at hdet
  nlinarith

/-- Hilbert inner-product kernel representation:
`empiricalVStat (fun a b ↦ ⟪Φ a, Φ b⟫_ℝ) x = ‖(n : ℝ)⁻¹ • ∑ i : Fin n, Φ (x i)‖ ^ 2`. -/
theorem empiricalVStat_inner_eq_norm_sq {α H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {n : ℕ} (Φ : α → H) (x : Fin n → α) :
    empiricalVStat (fun a b ↦ ⟪Φ a, Φ b⟫_ℝ) x = ‖(n : ℝ)⁻¹ • ∑ i : Fin n, Φ (x i)‖ ^ 2 := by
  rw [empiricalVStat_def, ← real_inner_self_eq_norm_sq, inner_smul_left, inner_smul_right,
    RCLike.conj_to_real, sum_inner]
  simp_rw [inner_sum]; ring

/-- Scaled Hilbert inner-product representation:
`n * V_n(⟪Φ ·, Φ ·⟫; x) = ‖(√n)⁻¹ • ∑ i, Φ (x i)‖ ^ 2`. -/
theorem mul_empiricalVStat_inner_eq_norm_sq {α H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {n : ℕ} (Φ : α → H) (x : Fin n → α) :
    (n : ℝ) * empiricalVStat (fun a b ↦ ⟪Φ a, Φ b⟫_ℝ) x =
      ‖(√(n : ℝ))⁻¹ • ∑ i : Fin n, Φ (x i)‖ ^ 2 := by
  rw [empiricalVStat_inner_eq_norm_sq, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_inv, abs_inv, Nat.abs_cast, abs_of_nonneg (Real.sqrt_nonneg _), mul_pow, mul_pow, inv_pow,
    inv_pow, Real.sq_sqrt (Nat.cast_nonneg _), ← mul_assoc]
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
    congr 1; field_simp [hn_ne]

private def embFinTwoEquiv (n : ℕ) : (Fin 2 ↪ Fin n) ≃ {p : Fin n × Fin n // p.1 ≠ p.2} where
  toFun e := ⟨(e 0, e 1), e.injective.ne (by decide)⟩
  invFun p :=
    ⟨fun i ↦ if i = 0 then p.1.1 else p.1.2, fun a b hab ↦ by
      fin_cases a <;> fin_cases b
      · rfl
      · exact absurd hab p.2
      · exact absurd hab.symm p.2
      · rfl⟩
  left_inv e := DFunLike.ext _ _ fun i ↦ by fin_cases i <;> rfl
  right_inv p := by ext <;> rfl

/-- A symmetric binary kernel `h : α → α → ℝ` induces a symmetric degree-`2` kernel on
`Fin 2 → α`. -/
theorem isSymmetricKernel_finTwo {α : Type*} {h : α → α → ℝ}
    (hh : ∀ a b, h a b = h b a) : IsSymmetricKernel (fun y : Fin 2 → α ↦ h (y 0) (y 1)) := by
  intro e y
  have hne : e 0 ≠ e 1 := e.injective.ne (by decide)
  have h0 : e 0 = 0 ∨ e 0 = 1 := by
    rcases eq_or_ne (e 0) 0 with h0 | h0
    · exact Or.inl h0
    · exact Or.inr (Fin.ext (by omega))
  have h1 : e 1 = 0 ∨ e 1 = 1 := by
    rcases eq_or_ne (e 1) 0 with h1 | h1
    · exact Or.inl h1
    · exact Or.inr (Fin.ext (by omega))
  rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1
  · exact absurd (h0.trans h1.symm) hne
  · simp [h0, h1]
  · simp [h0, h1, hh]
  · exact absurd (h0.trans h1.symm) hne

/-- Exact decomposition of `empiricalVStat h x` into the complete ordered $U$-statistic and the
diagonal average:
$V_n(h; x) = \frac{n - 1}{n} U_n(h; x) + n^{-2} \sum_{i : \mathrm{Fin}\,n} h(x_i, x_i)$. -/
theorem empiricalVStat_eq_orderedUStatistic_add_diag {α : Type*} {n : ℕ}
    (h : α → α → ℝ) (x : Fin n → α) :
    empiricalVStat h x =
      ((n : ℝ) - 1) / (n : ℝ) * orderedUStatistic (fun y : Fin 2 → α ↦ h (y 0) (y 1)) x +
        ((n : ℝ) ^ 2)⁻¹ * ∑ i : Fin n, h (x i) (x i) := by
  rcases n with _ | _ | m
  · simp
  · simp [empiricalVStat_def, orderedUStatistic_of_isEmpty]
  · have hcard : Fintype.card (Fin 2 ↪ Fin (m + 1 + 1)) = (m + 2) * (m + 1) := by
      rw [Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin,
        show m + 1 + 1 = m + 2 from rfl, Nat.descFactorial_succ, Nat.descFactorial_one,
        show m + 2 - 1 = m + 1 from by omega]; ring
    have hsplit : ∑ i : Fin (m + 1 + 1), ∑ j : Fin (m + 1 + 1), h (x i) (x j) =
        (∑ i : Fin (m + 1 + 1), h (x i) (x i)) +
          ∑ e : Fin 2 ↪ Fin (m + 1 + 1), h (x (e 0)) (x (e 1)) := by
      rw [← Fintype.sum_prod_type',
        ← Finset.sum_filter_add_sum_filter_not Finset.univ
          (fun p : Fin (m + 1 + 1) × Fin (m + 1 + 1) ↦ p.1 = p.2)]
      congr 1
      · refine (Finset.sum_bij (fun i _ ↦ (i, i)) (fun _ _ ↦ Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, rfl⟩) (fun _ _ _ _ hEq ↦ (Prod.ext_iff.mp hEq).1)
          (fun p hp ↦ ⟨p.1, Finset.mem_univ _,
            Prod.ext rfl (Finset.mem_filter.mp hp).2⟩) fun _ _ ↦ rfl).symm
      · rw [Fintype.sum_equiv (embFinTwoEquiv (m + 1 + 1)) (fun e ↦ h (x (e 0)) (x (e 1)))
          (fun p ↦ h (x p.1.1) (x p.1.2)) (fun _ ↦ rfl)]
        exact Finset.sum_subtype
          (Finset.univ.filter fun p : Fin (m + 1 + 1) × Fin (m + 1 + 1) ↦ p.1 ≠ p.2)
          (fun _ ↦ by simp) (fun p ↦ h (x p.1) (x p.2))
    have hN_ne : ((m + 1 + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hN1_ne : ((m + 1 + 1 : ℕ) : ℝ) - 1 ≠ 0 := by push_cast; linarith
    rw [empiricalVStat_def, orderedUStatistic_def, smul_eq_mul, hcard, hsplit]
    simp only [Function.comp_apply]
    push_cast
    field_simp [hN_ne, hN1_ne]
    ring

/-- Decomposition of `empiricalVStat h x` into `empiricalUStat 2` and the diagonal average for
symmetric kernels `h`. -/
theorem empiricalVStat_eq_empiricalUStat_add_diag {α : Type*} {n : ℕ} {h : α → α → ℝ}
    (hh_sym : ∀ a b, h a b = h b a) (x : Fin n → α) :
    empiricalVStat h x =
      ((n : ℝ) - 1) / (n : ℝ) * empiricalUStat 2 (fun y : Fin 2 → α ↦ h (y 0) (y 1)) x +
        ((n : ℝ) ^ 2)⁻¹ * ∑ i : Fin n, h (x i) (x i) := by
  rw [empiricalUStat_eq_orderedUStatistic (isSymmetricKernel_finTwo hh_sym),
    empiricalVStat_eq_orderedUStatistic_add_diag]

/-- Measurability of `empiricalVStat` under measurable kernel and coordinate maps. -/
theorem measurable_empiricalVStat {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {n : ℕ} {h : α → α → ℝ} (hh : Measurable (Function.uncurry h)) {X : Fin n → Ω → α}
    (hX : ∀ i, Measurable (X i)) :
    Measurable (fun ω ↦ empiricalVStat h (fun i ↦ X i ω)) :=
  measurable_const.mul (Finset.measurable_fun_sum Finset.univ fun i _ ↦
    Finset.measurable_fun_sum Finset.univ fun j _ ↦ hh.comp ((hX i).prodMk (hX j)))

/-- Almost-everywhere measurability of `empiricalVStat h` under `Measure.pi`. -/
theorem aemeasurable_empiricalVStat_pi {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {n : ℕ} {h : α → α → ℝ}
    (hprod : AEMeasurable (Function.uncurry h) (μ.prod μ))
    (hdiag : AEMeasurable (fun a ↦ h a a) μ) :
    AEMeasurable (empiricalVStat h : (Fin n → α) → ℝ) (Measure.pi fun _ : Fin n ↦ μ) := by
  refine (Finset.aemeasurable_fun_sum Finset.univ fun i _ ↦
    Finset.aemeasurable_fun_sum Finset.univ fun j _ ↦ ?_).const_mul _
  by_cases hij : i = j
  · subst hij
    exact hdiag.comp_quasiMeasurePreserving
      (measurePreserving_eval (fun _ : Fin n ↦ μ) i).quasiMeasurePreserving
  · exact hprod.comp_quasiMeasurePreserving
      (TauCeti.measurePreserving_eval_pair (fun _ : Fin n ↦ μ) hij).quasiMeasurePreserving

/-- Integrability of `empiricalVStat h` under `Measure.pi`. -/
theorem integrable_empiricalVStat_pi {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {n : ℕ} {h : α → α → ℝ}
    (hprod : Integrable (Function.uncurry h) (μ.prod μ))
    (hdiag : Integrable (fun a ↦ h a a) μ) :
    Integrable (empiricalVStat h : (Fin n → α) → ℝ) (Measure.pi fun _ : Fin n ↦ μ) := by
  refine (integrable_finsetSum Finset.univ fun i _ ↦
    integrable_finsetSum Finset.univ fun j _ ↦ ?_).const_mul _
  by_cases hij : i = j
  · subst hij
    have hmp := measurePreserving_eval (fun _ : Fin n ↦ μ) i
    exact (hmp.map_eq.symm ▸ hdiag).comp_measurable hmp.measurable
  · have hmp := TauCeti.measurePreserving_eval_pair (fun _ : Fin n ↦ μ) hij
    exact (hmp.map_eq.symm ▸ hprod).comp_measurable hmp.measurable

end EmpiricalVStat

/-! ### 2. Strong Law of Large Numbers for Bounded and PSD $U$- and $V$-Statistics -/

section SLLN

/-- Restricting an infinite i.i.d. sequence `ℕ → α` to its first `n` coordinates is
measure-preserving onto `Measure.pi`. -/
theorem measurePreserving_takeFin_infinitePi {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] (n : ℕ) :
    MeasurePreserving (fun (ω : ℕ → α) (i : Fin n) ↦ ω i.val)
      (Measure.infinitePi fun _ : ℕ ↦ μ) (Measure.pi fun _ : Fin n ↦ μ) := by
  refine ⟨measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.val,
    (Measure.pi_eq fun s hs ↦ ?_).symm⟩
  rw [Measure.map_apply (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.val)
    (MeasurableSet.univ_pi hs)]
  have hpre : (fun (ω : ℕ → α) (i : Fin n) ↦ ω i.val) ⁻¹' (Set.univ.pi s) =
      ((Finset.range n : Finset ℕ) : Set ℕ).pi
        (fun k ↦ if hk : k < n then s ⟨k, hk⟩ else Set.univ) := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies, Finset.mem_coe,
      Finset.mem_range]
    exact ⟨fun h k hk ↦ by simpa [dite_eq_left hk] using h ⟨k, hk⟩,
      fun h i ↦ by simpa [dite_eq_left i.isLt] using h i.val i.isLt⟩
  rw [hpre, Measure.infinitePi_pi _ fun k hk ↦ by
    rw [dite_eq_left (Finset.mem_range.mp hk)]; exact hs _]
  exact (Finset.prod_bij (fun (i : Fin n) _ ↦ i.val) (fun i _ ↦ Finset.mem_range.mpr i.isLt)
    (fun _ _ _ _ h ↦ Fin.ext h) (fun k hk ↦ ⟨⟨k, Finset.mem_range.mp hk⟩, Finset.mem_univ _, rfl⟩)
    fun _ _ ↦ by simp).symm

private lemma ae_tendsto_avg_infinitePi {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] {f : α → ℝ} (hf_meas : Measurable f) (hf_int : Integrable f μ) :
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ ↦ μ),
      Tendsto (fun n : ℕ ↦ (∑ i ∈ Finset.range n, f (ω i)) / n) atTop (𝓝 (∫ x, f x ∂μ)) := by
  have hmp := measurePreserving_eval_infinitePi (fun _ : ℕ ↦ μ) 0
  have h1 := strong_law_ae_real (fun i (ω : ℕ → α) ↦ f (ω i))
    ((hmp.map_eq.symm ▸ hf_int).comp_measurable (measurable_pi_apply 0))
    (fun i j hij ↦ ((TauCeti.Probability.iIndepFun_eval_infinitePi
      (fun _ : ℕ ↦ μ)).indepFun hij).comp hf_meas hf_meas)
    (fun i ↦ (Measure.identDistrib_eval_infinitePi μ i 0).comp hf_meas)
  have heq : (∫ x : ℕ → α, f (x 0) ∂(Measure.infinitePi fun _ : ℕ ↦ μ)) = ∫ x, f x ∂μ := by
    rw [← integral_map (measurable_pi_apply 0).aemeasurable hf_meas.aestronglyMeasurable,
      Measure.infinitePi_map_eval]
  rwa [heq] at h1

private lemma tendsto_integral_tail_sqrt {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsFiniteMeasure μ] {E : α → ℝ} (hE_meas : Measurable E) (hE_nn : ∀ x, 0 ≤ E x)
    (hE_int : Integrable E μ) :
    Integrable (fun x ↦ √(E x)) μ ∧
      (∀ R : ℕ, Integrable (fun x ↦ if E x ≤ (R : ℝ) ^ 2 then 0 else √(E x)) μ) ∧
      Tendsto (fun R : ℕ ↦ ∫ x, (if E x ≤ (R : ℝ) ^ 2 then 0 else √(E x)) ∂μ) atTop (𝓝 0) := by
  have hg_meas : Measurable (fun x ↦ √(E x)) := hE_meas.sqrt
  have hg_int : Integrable (fun x ↦ √(E x)) μ :=
    (((integrable_const (1 : ℝ)).add hE_int).div_const 2).mono hg_meas.aestronglyMeasurable
      (.of_forall fun x ↦ by
        have h1 : ‖(1 + E x) / 2‖ = (1 + E x) / 2 :=
          Real.norm_of_nonneg (div_nonneg (add_nonneg zero_le_one (hE_nn x)) two_pos.le)
        rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
        change √(E x) ≤ ‖(1 + E x) / 2‖
        rw [h1]
        nlinarith [Real.sq_sqrt (hE_nn x), sq_nonneg (√(E x) - 1)])
  have hgTail_meas (R : ℕ) : Measurable (fun x ↦ if E x ≤ (R : ℝ) ^ 2 then 0 else √(E x)) :=
    Measurable.ite (measurableSet_le hE_meas measurable_const) measurable_const hg_meas
  have hgTail_int (R : ℕ) : Integrable (fun x ↦ if E x ≤ (R : ℝ) ^ 2 then 0 else √(E x)) μ :=
    hg_int.mono (hgTail_meas R).aestronglyMeasurable (.of_forall fun x ↦ by
      rw [Real.norm_of_nonneg (by split_ifs <;> positivity),
        Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      split_ifs <;> [exact Real.sqrt_nonneg _; exact le_rfl])
  refine ⟨hg_int, hgTail_int, ?_⟩
  conv_rhs => rw [← integral_zero α ℝ (μ := μ)]
  refine tendsto_integral_of_dominated_convergence (fun x ↦ √(E x))
    (fun R ↦ (hgTail_meas R).aestronglyMeasurable) hg_int (fun R ↦ ae_of_all _ fun x ↦ by
      rw [Real.norm_of_nonneg (by split_ifs <;> positivity)]
      split_ifs <;> [exact Real.sqrt_nonneg _; exact le_rfl]) (ae_of_all _ fun x ↦ ?_)
  obtain ⟨N, hN⟩ := exists_nat_ge (√(E x))
  refine tendsto_atTop_of_eventually_const (i₀ := N) fun R hR ↦ ?_
  have hR_le : E x ≤ (R : ℝ) ^ 2 := by
    calc E x = √(E x) ^ 2 := (Real.sq_sqrt (hE_nn x)).symm
      _ ≤ (R : ℝ) ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) (hN.trans (Nat.cast_le.mpr hR)) 2
  simp [hR_le]

private lemma integrable_prod_of_diag_sq_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {h : α → α → ℝ} (hh_meas : Measurable (Function.uncurry h))
    (hh_diag : ∀ x, 0 ≤ h x x) (hh_cs : ∀ x y, h x y ^ 2 ≤ h x x * h y y)
    (hh_int : Integrable (fun x ↦ h x x) μ) :
    Integrable (Function.uncurry h) (μ.prod μ) := by
  have hbound_prod : Integrable (fun p : α × α ↦ (h p.1 p.1 + h p.2 p.2) / 2) (μ.prod μ) :=
    ((hh_int.comp_fst μ).add (hh_int.comp_snd μ)).div_const 2
  refine hbound_prod.mono hh_meas.aestronglyMeasurable (.of_forall fun p ↦ ?_)
  have hnn : 0 ≤ (h p.1 p.1 + h p.2 p.2) / 2 :=
    div_nonneg (add_nonneg (hh_diag p.1) (hh_diag p.2)) two_pos.le
  have hsq : |h p.1 p.2| ^ 2 ≤ ((h p.1 p.1 + h p.2 p.2) / 2) ^ 2 := by
    rw [sq_abs]; nlinarith [hh_cs p.1 p.2, sq_nonneg (h p.1 p.1 - h p.2 p.2)]
  rw [Real.norm_eq_abs, Real.norm_of_nonneg hnn]
  exact (sq_le_sq₀ (abs_nonneg _) hnn).mp hsq

private lemma ae_tendsto_empiricalUStat_of_bounded {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] {h : α → α → ℝ}
    (hh_meas : Measurable (Function.uncurry h)) {B : ℝ} (hB : ∀ x y, |h x y| ≤ B) :
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ ↦ μ),
      Tendsto (fun n : ℕ ↦ empiricalUStat 2 (fun y : Fin 2 → α ↦ h (y 0) (y 1))
        (fun i : Fin n ↦ ω i.val)) atTop (𝓝 (∫ p, h p.1 p.2 ∂(μ.prod μ))) := by
  let P : Measure (ℕ → α) := Measure.infinitePi fun _ : ℕ ↦ μ
  let k : (Fin 2 → α) → ℝ := fun y ↦ h (y 0) (y 1)
  have hk_meas : Measurable k :=
    hh_meas.comp (Measurable.prodMk (measurable_pi_apply 0) (measurable_pi_apply 1))
  have hk4 : MemLp k 4 (Measure.pi fun _ : Fin 2 ↦ μ) :=
    MemLp.of_bound hk_meas.aestronglyMeasurable B
      (ae_of_all _ fun y ↦ by simpa [k, Real.norm_eq_abs] using hB (y 0) (y 1))
  let θ : ℝ := ∫ p, h p.1 p.2 ∂(μ.prod μ)
  have hθ_eq : ∫ y, k y ∂(Measure.pi fun _ : Fin 2 ↦ μ) = θ := by
    change ∫ y, (Function.uncurry h) (MeasurableEquiv.finTwoArrow y) ∂(Measure.pi fun _ ↦ μ) = _
    exact (measurePreserving_finTwoArrow μ).integral_comp' (g := Function.uncurry h)
  let M₄ : ℝ := ∫ y, (k y - θ) ^ 4 ∂(Measure.pi fun _ : Fin 2 ↦ μ)
  have hM₄_nn : 0 ≤ M₄ := integral_nonneg fun _ ↦ by positivity
  have h_ev (ε : ℝ) (hε : 0 < ε) :
      ∀ᵐ ω ∂P, ∀ᶠ n in atTop,
        |empiricalUStat 2 k (fun i : Fin n ↦ ω i.val) - θ| < ε := by
    let s : ℕ → Set (ℕ → α) := fun n ↦ {ω | ε ≤ |empiricalUStat 2 k (fun i : Fin n ↦ ω i.val) - θ|}
    have hle_n (n : ℕ) (hn2 : 2 ≤ n) :
        P.real (s n) ≤ (304 * M₄ / ε ^ 4) * ((n : ℝ) ^ 2)⁻¹ := by
      let Pn : Measure (Fin n → α) := Measure.pi fun _ : Fin n ↦ μ
      have hm_U : Measurable (fun x : Fin n → α ↦ empiricalUStat 2 k x) :=
        measurable_empiricalUStat hk_meas measurable_pi_apply
      have hs_meas : MeasurableSet {x : Fin n → α | ε ≤ |empiricalUStat 2 k x - θ|} :=
        measurableSet_le measurable_const
          (continuous_abs.measurable.comp (hm_U.sub measurable_const))
      have hmap : P.real (s n) = Pn.real {x : Fin n → α | ε ≤ |empiricalUStat 2 k x - θ|} := by
        rw [measureReal_def, measureReal_def,
          ← (measurePreserving_takeFin_infinitePi μ n).measure_preimage hs_meas.nullMeasurableSet]
        rfl
      have hU_bdd (x : Fin n → α) : |empiricalUStat 2 k x - θ| ≤ B + |θ| := by
        refine (abs_sub _ _).trans (add_le_add ?_ le_rfl)
        rw [empiricalUStat_def, abs_mul, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]
        refine (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _)
          (inv_nonneg.mpr (Nat.cast_nonneg _))).trans ?_
        have hpos : (0 : ℝ) < n.choose 2 := Nat.cast_pos.mpr (Nat.choose_pos hn2)
        calc (n.choose 2 : ℝ)⁻¹ * ∑ e : Fin 2 ↪o Fin n, |k (x ∘ e)|
            ≤ (n.choose 2 : ℝ)⁻¹ * ∑ _e : Fin 2 ↪o Fin n, B :=
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun e _ ↦ hB _ _)
                (inv_nonneg.mpr (Nat.cast_nonneg _))
          _ = B := by
              rw [Finset.sum_const, Finset.card_univ, card_orderEmbedding_fin, nsmul_eq_mul,
                inv_mul_cancel_left₀ hpos.ne']
      have hint4 : Integrable (fun x : Fin n → α ↦ (empiricalUStat 2 k x - θ) ^ 4) Pn :=
        Integrable.of_bound ((hm_U.sub measurable_const).pow_const 4).aestronglyMeasurable
          ((B + |θ|) ^ 4) (ae_of_all _ fun x ↦ by
            rw [Real.norm_eq_abs, abs_pow]
            exact pow_le_pow_left₀ (abs_nonneg _) (hU_bdd x) 4)
      have hmarkov : Pn.real {x : Fin n → α | ε ≤ |empiricalUStat 2 k x - θ|} ≤
          (∫ x, (empiricalUStat 2 k x - θ) ^ 4 ∂Pn) / ε ^ 4 := by
        have h4eq (y : ℝ) : |y| ^ 4 = y ^ 4 := by
          rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, sq_abs, ← pow_mul]
        have hset : {x : Fin n → α | ε ≤ |empiricalUStat 2 k x - θ|} =
            {x : Fin n → α | ε ^ 4 ≤ (empiricalUStat 2 k x - θ) ^ 4} := by
          ext x
          rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, ← h4eq (empiricalUStat 2 k x - θ)]
          exact ⟨fun h ↦ pow_le_pow_left₀ hε.le h 4,
            fun h ↦ (pow_le_pow_iff_left₀ hε.le (abs_nonneg _) (by decide)).mp h⟩
        rw [hset, le_div_iff₀ (pow_pos hε 4), mul_comm]
        exact mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun x ↦ by positivity) hint4 (ε ^ 4)
      have hmom := integral_empiricalUStat_sub_pow_four_pi_le μ (by decide) hn2 hk_meas hk4
      dsimp only at hmom; rw [hθ_eq] at hmom
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
      have hcoeff : 3 * (2 : ℝ) ^ 4 / (n : ℝ) ^ 2 + 4 * (2 : ℝ) ^ 6 / (n : ℝ) ^ 3 ≤
          304 * ((n : ℝ) ^ 2)⁻¹ := by
        have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
        have h32 : (n : ℝ) ^ 2 ≤ (n : ℝ) ^ 3 := by nlinarith [sq_nonneg (n : ℝ)]
        have h1 : 4 * (2 : ℝ) ^ 6 / (n : ℝ) ^ 3 ≤ 4 * (2 : ℝ) ^ 6 / (n : ℝ) ^ 2 :=
          div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hn_pos) h32
        linarith [show (304 : ℝ) * ((n : ℝ) ^ 2)⁻¹ =
          3 * (2 : ℝ) ^ 4 / (n : ℝ) ^ 2 + 4 * (2 : ℝ) ^ 6 / (n : ℝ) ^ 2 by ring]
      rw [hmap]
      exact hmarkov.trans ((div_le_div_of_nonneg_right (hmom.trans
        (mul_le_mul_of_nonneg_right hcoeff hM₄_nn)) (by positivity)).trans_eq (by ring))
    have hsum_real : Summable (fun n : ℕ ↦ P.real (s n)) := by
      rw [← summable_nat_add_iff 2]
      refine Summable.of_nonneg_of_le (fun _ ↦ measureReal_nonneg) (fun n ↦ hle_n (n + 2)
        (by omega)) ?_
      exact (((Real.summable_nat_pow_inv.2 one_lt_two).comp_injective
        (add_left_injective 2)).mul_left _)
    have hsum_enn : (∑' n : ℕ, P (s n)) ≠ ⊤ := by
      have heq : (fun n : ℕ ↦ P (s n)) = fun n ↦ ENNReal.ofReal (P.real (s n)) := by
        ext n; exact (ENNReal.ofReal_toReal (measure_ne_top P (s n))).symm
      rw [heq, ← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ measureReal_nonneg) hsum_real]
      exact ENNReal.ofReal_ne_top
    filter_upwards [ae_eventually_notMem hsum_enn] with ω hω
    exact hω.mono fun n hn ↦ lt_of_not_ge hn
  have h_all : ∀ᵐ ω ∂P, ∀ m : ℕ, ∀ᶠ n in atTop,
      |empiricalUStat 2 k (fun i : Fin n ↦ ω i.val) - θ| < ((m : ℝ) + 1)⁻¹ :=
    ae_all_iff.2 fun m ↦ h_ev ((m : ℝ) + 1)⁻¹ (by positivity)
  refine h_all.mono fun ω hω ↦ Metric.tendsto_atTop.2 fun ε hε ↦ ?_
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hω m)
  exact ⟨N, fun n hn ↦ (hN n hn).trans (by simpa [one_div] using hm)⟩

private lemma ae_tendsto_empiricalVStat_of_bounded {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] {h : α → α → ℝ}
    (hh_meas : Measurable (Function.uncurry h)) (hh_sym : ∀ x y, h x y = h y x)
    {B : ℝ} (hB : ∀ x y, |h x y| ≤ B) :
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ ↦ μ),
      Tendsto (fun n : ℕ ↦ empiricalVStat h (fun i : Fin n ↦ ω i.val))
        atTop (𝓝 (∫ p, h p.1 p.2 ∂(μ.prod μ))) := by
  refine (ae_tendsto_empiricalUStat_of_bounded μ hh_meas hB).mono fun ω hω ↦ ?_
  simp_rw [empiricalVStat_eq_empiricalUStat_add_diag hh_sym]
  have hratio : Tendsto (fun n : ℕ ↦ ((n : ℝ) - 1) / (n : ℝ)) atTop (𝓝 1) := by
    have hinv := (tendsto_const_nhds (x := (1 : ℝ))).sub
      (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
    rw [sub_zero] at hinv
    refine hinv.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    simp only [Function.comp_def]; field_simp [hn_ne]
  have hdiag : Tendsto (fun n : ℕ ↦ ((n : ℝ) ^ 2)⁻¹ * ∑ i : Fin n, h (ω i.val) (ω i.val))
      atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (by simpa using
      (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul B)
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (inv_nonneg.mpr (sq_nonneg _))]
    calc ((n : ℝ) ^ 2)⁻¹ * |∑ i : Fin n, h (ω i.val) (ω i.val)|
        ≤ ((n : ℝ) ^ 2)⁻¹ * ∑ _i : Fin n, B :=
          mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun _ _ ↦ hB _ _)) (inv_nonneg.mpr (sq_nonneg _))
      _ = B * (n : ℝ)⁻¹ := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp [hn_pos.ne']
  simpa using (hratio.mul hω).add hdiag

end SLLN

/-! ### 3. Continuity and Compact Uniform Strong Law of Large Numbers -/

section UniformSLLN

private lemma continuousOn_sum_apply {α Θ : Type*} [TopologicalSpace Θ] {s : Set Θ}
    {f : α → Θ → ℝ} (t : Finset α) (hf : ∀ i ∈ t, ContinuousOn (f i) s) :
    ContinuousOn (fun θ ↦ ∑ i ∈ t, f i θ) s := by
  classical
  induction t using Finset.induction with
  | empty => simpa using continuousOn_const
  | insert a t ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self _ _)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Continuity of `θ ↦ empiricalVStat (V θ) x` on a set `s` whenever each `θ ↦ V θ a b` is
continuous on `s`. -/
theorem continuousOn_empiricalVStat {α Θ : Type*} [TopologicalSpace Θ] {s : Set Θ}
    {n : ℕ} {V : Θ → α → α → ℝ} (hV : ∀ x y, ContinuousOn (fun θ ↦ V θ x y) s)
    (x : Fin n → α) : ContinuousOn (fun θ ↦ empiricalVStat (V θ) x) s :=
  continuousOn_const.mul (continuousOn_sum_apply Finset.univ fun i _ ↦
    continuousOn_sum_apply Finset.univ fun j _ ↦ hV (x i) (x j))

/-- Continuity of `θ ↦ ∫ p, V θ p.1 p.2 ∂(μ.prod μ)` on `s` under diagonal Cauchy–Schwarz bounds
and an integrable diagonal envelope `E`. -/
theorem continuousOn_integral_prod_of_symm_sq_le {α Θ : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] [TopologicalSpace Θ] [FirstCountableTopology Θ]
    {s : Set Θ} {V : Θ → α → α → ℝ} (hV_meas : ∀ θ ∈ s, Measurable (Function.uncurry (V θ)))
    (hV_cont : ∀ x y, ContinuousOn (fun θ ↦ V θ x y) s)
    (hV_diag : ∀ θ ∈ s, ∀ x, 0 ≤ V θ x x)
    (hV_cs : ∀ θ ∈ s, ∀ x y, V θ x y ^ 2 ≤ V θ x x * V θ y y)
    {E : α → ℝ} (hE_int : Integrable E μ) (hE_bd : ∀ θ ∈ s, ∀ x, V θ x x ≤ E x) :
    ContinuousOn (fun θ ↦ ∫ p, V θ p.1 p.2 ∂(μ.prod μ)) s := by
  have hEp_int : Integrable (fun x ↦ max 0 (E x)) μ := (integrable_const (0 : ℝ)).sup hE_int
  have hbound : Integrable (fun p : α × α ↦ (max 0 (E p.1) + max 0 (E p.2)) / 2) (μ.prod μ) :=
    ((hEp_int.comp_fst μ).add (hEp_int.comp_snd μ)).div_const 2
  refine continuousOn_of_dominated (fun θ hθ ↦ (hV_meas θ hθ).aestronglyMeasurable)
    (fun θ hθ ↦ ae_of_all _ fun p ↦ ?_) hbound (ae_of_all _ fun p ↦ hV_cont p.1 p.2)
  have hnn : 0 ≤ (max 0 (E p.1) + max 0 (E p.2)) / 2 :=
    div_nonneg (add_nonneg (le_max_left _ _) (le_max_left _ _)) two_pos.le
  have hsq : ‖V θ p.1 p.2‖ ^ 2 ≤ ((max 0 (E p.1) + max 0 (E p.2)) / 2) ^ 2 := by
    rw [Real.norm_eq_abs, sq_abs]
    have h1 : V θ p.1 p.1 ≤ max 0 (E p.1) := (hE_bd θ hθ p.1).trans (le_max_right _ _)
    have h2 : V θ p.2 p.2 ≤ max 0 (E p.2) := (hE_bd θ hθ p.2).trans (le_max_right _ _)
    have hm : V θ p.1 p.1 * V θ p.2 p.2 ≤ max 0 (E p.1) * max 0 (E p.2) :=
      mul_le_mul h1 h2 (hV_diag θ hθ p.2) (le_max_left _ _)
    nlinarith [hV_cs θ hθ p.1 p.2, sq_nonneg (max 0 (E p.1) - max 0 (E p.2))]
  exact (sq_le_sq₀ (norm_nonneg _) hnn).mp hsq

/-- Continuity of `θ ↦ ∫ p, V θ p.1 p.2 ∂(μ.prod μ)` on `s` when `Matrix.PosSemidef (V θ)` for
`θ ∈ s` and `V θ x x ≤ E x` with `Integrable E μ`. -/
theorem continuousOn_integral_prod_of_posSemidef {α Θ : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] [TopologicalSpace Θ] [FirstCountableTopology Θ]
    {s : Set Θ} {V : Θ → α → α → ℝ} (hV_meas : ∀ θ ∈ s, Measurable (Function.uncurry (V θ)))
    (hV_cont : ∀ x y, ContinuousOn (fun θ ↦ V θ x y) s)
    (hV_psd : ∀ θ ∈ s, Matrix.PosSemidef (V θ))
    {E : α → ℝ} (hE_int : Integrable E μ) (hE_bd : ∀ θ ∈ s, ∀ x, V θ x x ≤ E x) :
    ContinuousOn (fun θ ↦ ∫ p, V θ p.1 p.2 ∂(μ.prod μ)) s :=
  continuousOn_integral_prod_of_symm_sq_le μ hV_meas hV_cont
    (fun θ hθ ↦ (posSemidef_props (hV_psd θ hθ)).2.1)
    (fun θ hθ ↦ (posSemidef_props (hV_psd θ hθ)).2.2) hE_int hE_bd

/-- Local continuity of `θ ↦ ∫ p, V θ p.1 p.2 ∂(μ.prod μ)` on a locally compact first-countable
space when every compact set carries an integrable diagonal envelope. -/
theorem continuous_integral_prod_of_locallyCompactSpace {α Θ : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] [TopologicalSpace Θ] [FirstCountableTopology Θ]
    [LocallyCompactSpace Θ] {V : Θ → α → α → ℝ}
    (hV_meas : ∀ θ, Measurable (Function.uncurry (V θ)))
    (hV_cont : ∀ x y, Continuous (fun θ ↦ V θ x y))
    (hV_psd : ∀ θ, Matrix.PosSemidef (V θ))
    (hloc : ∀ K : Set Θ, IsCompact K → ∃ E : α → ℝ, Integrable E μ ∧ ∀ θ ∈ K, ∀ x, V θ x x ≤ E x) :
    Continuous (fun θ ↦ ∫ p, V θ p.1 p.2 ∂(μ.prod μ)) := by
  rw [continuous_iff_continuousAt]
  intro θ₀
  obtain ⟨K, hK, hK_nhds⟩ := exists_compact_mem_nhds θ₀
  obtain ⟨E, hE_int, hE_bd⟩ := hloc K hK
  exact (continuousOn_integral_prod_of_posSemidef μ (fun θ _ ↦ hV_meas θ)
    (fun x y ↦ (hV_cont x y).continuousOn) (fun θ _ ↦ hV_psd θ) hE_int hE_bd).continuousAt
    hK_nhds

private lemma sInf_sSup_image_bounds {Θ : Type*} {s : Set Θ} (hs : s.Nonempty)
    {f : Θ → ℝ} {B : ℝ} (hf : ∀ θ ∈ s, |f θ| ≤ B) :
    |sSup (f '' s)| ≤ B ∧ |sInf (f '' s)| ≤ B ∧ sInf (f '' s) ≤ sSup (f '' s) := by
  have hbu : BddAbove (f '' s) := ⟨B, by rintro _ ⟨θ, hθ, rfl⟩; exact (abs_le.mp (hf θ hθ)).2⟩
  have hbl : BddBelow (f '' s) := ⟨-B, by rintro _ ⟨θ, hθ, rfl⟩; exact (abs_le.mp (hf θ hθ)).1⟩
  have hs_img : (f '' s).Nonempty := hs.image f
  obtain ⟨θ₀, hθ₀⟩ := hs
  have h1 : sInf (f '' s) ≤ f θ₀ := csInf_le hbl ⟨θ₀, hθ₀, rfl⟩
  have h2 : f θ₀ ≤ sSup (f '' s) := le_csSup hbu ⟨θ₀, hθ₀, rfl⟩
  have hU_le : sSup (f '' s) ≤ B := by
    refine csSup_le hs_img ?_; rintro _ ⟨θ, hθ, rfl⟩; exact (abs_le.mp (hf θ hθ)).2
  have hL_ge : -B ≤ sInf (f '' s) := by
    refine le_csInf hs_img ?_; rintro _ ⟨θ, hθ, rfl⟩; exact (abs_le.mp (hf θ hθ)).1
  have h_le : sInf (f '' s) ≤ sSup (f '' s) := h1.trans h2
  refine ⟨abs_le.mpr ⟨?_, hU_le⟩, abs_le.mpr ⟨hL_ge, ?_⟩, h_le⟩ <;> linarith

/-- **Compact uniform strong law of large numbers for empirical $V$-statistics** under continuity
in $\theta$, diagonal Cauchy–Schwarz bounds, and an integrable diagonal envelope. -/
theorem ae_uniform_tendsto_empiricalVStat_of_isCompact_of_symm_sq_le {α Θ : Type*}
    [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ] [PseudoMetricSpace Θ]
    {K : Set Θ} (hK : IsCompact K) {V : Θ → α → α → ℝ}
    (hV_meas : ∀ θ ∈ K, Measurable (Function.uncurry (V θ)))
    (hV_cont : ∀ x y, ContinuousOn (fun θ ↦ V θ x y) K)
    (hV_sym : ∀ θ ∈ K, ∀ x y, V θ x y = V θ y x)
    (hV_diag : ∀ θ ∈ K, ∀ x, 0 ≤ V θ x x)
    (hV_cs : ∀ θ ∈ K, ∀ x y, V θ x y ^ 2 ≤ V θ x x * V θ y y)
    {E : α → ℝ} (hE_int : Integrable E μ) (hE_bd : ∀ θ ∈ K, ∀ x, V θ x x ≤ E x) :
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ ↦ μ),
      TendstoUniformlyOn (fun n θ ↦ empiricalVStat (V θ) (fun i : Fin n ↦ ω i.val))
        (fun θ ↦ ∫ p, V θ p.1 p.2 ∂(μ.prod μ)) atTop K := by
  classical
  rcases K.eq_empty_or_nonempty with rfl | hK_ne
  · exact ae_of_all _ fun _ ↦ tendstoUniformlyOn_empty
  obtain ⟨θ₀, hθ₀⟩ := hK_ne
  have hE_nn (x : α) : 0 ≤ E x := (hV_diag θ₀ hθ₀ x).trans (hE_bd θ₀ hθ₀ x)
  obtain ⟨D, hD_sub, hD_count, hD_dense⟩ := hK.exists_countable_dense_subset
  let Em : α → ℝ := fun x ↦ max 0 (hE_int.aestronglyMeasurable.mk E x)
  have hEm_meas : Measurable Em :=
    measurable_const.max hE_int.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hEm_ae : Em =ᵐ[μ] E :=
    hE_int.aestronglyMeasurable.ae_eq_mk.mono fun x hx ↦ by
      dsimp only [Em]; rw [← hx, max_eq_right (hE_nn x)]
  obtain ⟨N, hN_sub, hN_meas, hN_zero⟩ := exists_measurable_superset_of_null (ae_iff.1 hEm_ae)
  have hN_eq {x : α} (hx : x ∉ N) : Em x = E x := by
    by_contra hne; exact hx (hN_sub hne)
  have hN_ae : ∀ᵐ x ∂μ, x ∉ N := by rw [ae_iff]; simpa using hN_zero
  have hEm_int : Integrable Em μ := hE_int.congr hEm_ae.symm
  let g : α → ℝ := fun x ↦ if x ∈ N then 0 else √(Em x)
  let gTail : ℕ → α → ℝ := fun R x ↦ if x ∉ N ∧ Em x ≤ (R : ℝ) ^ 2 then 0 else g x
  let A : ℕ → Set α := fun R ↦ Nᶜ ∩ {x | Em x ≤ (R : ℝ) ^ 2}
  have hA_meas (R : ℕ) : MeasurableSet (A R) :=
    hN_meas.compl.inter (measurableSet_le hEm_meas measurable_const)
  have hg_meas : Measurable g := Measurable.ite hN_meas measurable_const hEm_meas.sqrt
  have hg_nn (x : α) : 0 ≤ g x := by dsimp [g]; split_ifs <;> positivity
  have hgTail_meas (R : ℕ) : Measurable (gTail R) :=
    Measurable.ite (hA_meas R) measurable_const hg_meas
  have hgTail_nn (R : ℕ) (x : α) : 0 ≤ gTail R x := by
    dsimp [gTail]; split_ifs
    · exact le_rfl
    · exact hg_nn x
  obtain ⟨hg_sqrt_int, hgTail_sqrt_int, hgTail_sqrt_lim⟩ :=
    tendsto_integral_tail_sqrt μ hEm_meas (fun _ ↦ le_max_left _ _) hEm_int
  have hg_ae : g =ᵐ[μ] fun x ↦ √(Em x) := hN_ae.mono fun x hx ↦ by simp [g, hx]
  have hg_int : Integrable g μ := hg_sqrt_int.congr hg_ae.symm
  have hgTail_ae (R : ℕ) :
      gTail R =ᵐ[μ] fun x ↦ if Em x ≤ (R : ℝ) ^ 2 then 0 else √(Em x) :=
    hN_ae.mono fun x hx ↦ by simp [gTail, g, hx]
  have hgTail_int (R : ℕ) : Integrable (gTail R) μ := (hgTail_sqrt_int R).congr (hgTail_ae R).symm
  have hgTail_lim : Tendsto (fun R : ℕ ↦ ∫ x, gTail R x ∂μ) atTop (𝓝 0) :=
    hgTail_sqrt_lim.congr fun R ↦ (integral_congr_ae (hgTail_ae R)).symm
  let V_R : ℕ → Θ → α → α → ℝ := fun R θ x y ↦ if x ∈ A R ∧ y ∈ A R then V θ x y else 0
  have hV_R_meas (R : ℕ) {θ : Θ} (hθ : θ ∈ K) : Measurable (Function.uncurry (V_R R θ)) :=
    Measurable.ite ((hA_meas R).prod (hA_meas R)) (hV_meas θ hθ) measurable_const
  have hV_R_sym (R : ℕ) {θ : Θ} (hθ : θ ∈ K) (x y : α) : V_R R θ x y = V_R R θ y x := by
    dsimp only [V_R]
    by_cases hx : x ∈ A R <;> by_cases hy : y ∈ A R <;> simp [hx, hy, hV_sym θ hθ]
  have hV_R_cont (R : ℕ) (x y : α) : ContinuousOn (fun θ ↦ V_R R θ x y) K := by
    dsimp only [V_R]; by_cases hxy : x ∈ A R ∧ y ∈ A R
    · simpa [hxy] using hV_cont x y
    · simpa [hxy] using continuousOn_const
  have hV_R_bdd (R : ℕ) {θ : Θ} (hθ : θ ∈ K) (x y : α) : |V_R R θ x y| ≤ (R : ℝ) ^ 2 := by
    dsimp only [V_R]
    split_ifs with hxy
    · have hx1 : V θ x x ≤ (R : ℝ) ^ 2 :=
        (hE_bd θ hθ x).trans ((hN_eq hxy.1.1).symm.trans_le hxy.1.2)
      have hy1 : V θ y y ≤ (R : ℝ) ^ 2 :=
        (hE_bd θ hθ y).trans ((hN_eq hxy.2.1).symm.trans_le hxy.2.2)
      have hsq : |V θ x y| ^ 2 ≤ ((R : ℝ) ^ 2) ^ 2 := by
        rw [sq_abs]
        calc V θ x y ^ 2 ≤ V θ x x * V θ y y := hV_cs θ hθ x y
          _ ≤ (R : ℝ) ^ 2 * (R : ℝ) ^ 2 := mul_le_mul hx1 hy1 (hV_diag θ hθ y) (sq_nonneg _)
          _ = ((R : ℝ) ^ 2) ^ 2 := by ring
      exact (sq_le_sq₀ (abs_nonneg _) (sq_nonneg _)).mp hsq
    · rw [abs_zero]; exact sq_nonneg _
  have herr_pt (R : ℕ) {θ : Θ} (hθ : θ ∈ K) {x y : α} (hxN : x ∉ N) (hyN : y ∉ N) :
      |V θ x y - V_R R θ x y| ≤ gTail R x * g y + g x * gTail R y := by
    have hV_cs' : |V θ x y| ≤ g x * g y := by
      have hsq : |V θ x y| ^ 2 ≤ (g x * g y) ^ 2 := by
        rw [sq_abs, mul_pow]
        have hgx : g x = √(Em x) := ite_eq_right hxN
        have hgy : g y = √(Em y) := ite_eq_right hyN
        rw [hgx, hgy, Real.sq_sqrt (le_max_left 0 _), Real.sq_sqrt (le_max_left 0 _)]
        change V θ x y ^ 2 ≤ Em x * Em y
        rw [hN_eq hxN, hN_eq hyN]
        exact (hV_cs θ hθ x y).trans (mul_le_mul (hE_bd θ hθ x) (hE_bd θ hθ y)
          (hV_diag θ hθ y) (hE_nn x))
      exact (sq_le_sq₀ (abs_nonneg _) (mul_nonneg (hg_nn x) (hg_nn y))).mp hsq
    by_cases hx : x ∈ A R <;> by_cases hy : y ∈ A R
    · have hVR : V_R R θ x y = V θ x y := ite_eq_left ⟨hx, hy⟩
      rw [hVR, sub_self, abs_zero]
      exact add_nonneg (mul_nonneg (hgTail_nn R x) (hg_nn y))
        (mul_nonneg (hg_nn x) (hgTail_nn R y))
    · have hVR : V_R R θ x y = 0 := ite_eq_right (fun h ↦ hy h.2)
      have hgx : gTail R x = 0 := ite_eq_left hx
      have hgy : gTail R y = g y := ite_eq_right hy
      rw [hVR, sub_zero, hgx, hgy, zero_mul, zero_add]; exact hV_cs'
    · have hVR : V_R R θ x y = 0 := ite_eq_right (fun h ↦ hx h.1)
      have hgx : gTail R x = g x := ite_eq_right hx
      have hgy : gTail R y = 0 := ite_eq_left hy
      rw [hVR, sub_zero, hgx, hgy, mul_zero, add_zero]; exact hV_cs'
    · have hVR : V_R R θ x y = 0 := ite_eq_right (fun h ↦ hx h.1)
      have hgx : gTail R x = g x := ite_eq_right hx
      have hgy : gTail R y = g y := ite_eq_right hy
      rw [hVR, sub_zero, hgx, hgy]
      exact le_add_of_le_of_nonneg hV_cs' (mul_nonneg (hg_nn x) (hg_nn y))
  let B : D → ℕ → Set Θ := fun c k ↦ D ∩ Metric.ball c.1 ((k + 1 : ℝ)⁻¹)
  have hB_ne (c : D) (k : ℕ) : (B c k).Nonempty := ⟨c.1, c.2, Metric.mem_ball_self (by positivity)⟩
  have hB_count (c : D) (k : ℕ) : (B c k).Countable := hD_count.mono Set.inter_subset_left
  let U : ℕ → D → ℕ → α → α → ℝ := fun R c k x y ↦ sSup ((fun θ ↦ V_R R θ x y) '' B c k)
  let L : ℕ → D → ℕ → α → α → ℝ := fun R c k x y ↦ sInf ((fun θ ↦ V_R R θ x y) '' B c k)
  have hU_meas (R : ℕ) (c : D) (k : ℕ) : Measurable (Function.uncurry (U R c k)) :=
    Measurable.sSup (hB_count c k) fun θ hθ ↦ hV_R_meas R (hD_sub hθ.1)
  have hL_meas (R : ℕ) (c : D) (k : ℕ) : Measurable (Function.uncurry (L R c k)) :=
    Measurable.sInf (hB_count c k) fun θ hθ ↦ hV_R_meas R (hD_sub hθ.1)
  have hU_sym (R : ℕ) (c : D) (k : ℕ) (x y : α) : U R c k x y = U R c k y x := by
    have h_eq : (fun θ ↦ V_R R θ x y) '' B c k = (fun θ ↦ V_R R θ y x) '' B c k :=
      Set.image_congr fun θ hθ ↦ hV_R_sym R (hD_sub hθ.1) x y
    simp only [U, h_eq]
  have hL_sym (R : ℕ) (c : D) (k : ℕ) (x y : α) : L R c k x y = L R c k y x := by
    have h_eq : (fun θ ↦ V_R R θ x y) '' B c k = (fun θ ↦ V_R R θ y x) '' B c k :=
      Set.image_congr fun θ hθ ↦ hV_R_sym R (hD_sub hθ.1) x y
    simp only [L, h_eq]
  have hUL_bounds (R : ℕ) (c : D) (k : ℕ) (x y : α) :
      |U R c k x y| ≤ (R : ℝ) ^ 2 ∧ |L R c k x y| ≤ (R : ℝ) ^ 2 ∧ L R c k x y ≤ U R c k x y :=
    sInf_sSup_image_bounds (hB_ne c k) fun θ hθ ↦ hV_R_bdd R (hD_sub hθ.1) x y
  have h_bracket (R : ℕ) (c : D) (k : ℕ) {θ : Θ} (hθ : θ ∈ K)
      (hball : θ ∈ Metric.ball c.1 ((k + 1 : ℝ)⁻¹)) (x y : α) :
      L R c k x y ≤ V_R R θ x y ∧ V_R R θ x y ≤ U R c k x y := by
    have hmem_cl : θ ∈ closure (B c k) := by
      rw [Metric.mem_closure_iff]
      intro δ hδ
      have hgap : 0 < (k + 1 : ℝ)⁻¹ - dist θ c.1 := sub_pos.mpr hball
      obtain ⟨d, hdD, hdist⟩ := Metric.mem_closure_iff.mp (hD_dense hθ)
        (min δ ((k + 1 : ℝ)⁻¹ - dist θ c.1)) (lt_min hδ hgap)
      refine ⟨d, ⟨hdD, ?_⟩, hdist.trans_le (min_le_left _ _)⟩
      rw [Metric.mem_ball]
      have hd1 : dist θ d < (k + 1 : ℝ)⁻¹ - dist θ c.1 := hdist.trans_le (min_le_right _ _)
      linarith [dist_triangle d θ c.1, dist_comm d θ]
    have hV_R_cont_at := Metric.continuousWithinAt_iff.mp (hV_R_cont R x y θ hθ)
    have hU_ba : BddAbove ((fun θ' ↦ V_R R θ' x y) '' B c k) :=
      ⟨(R : ℝ) ^ 2, by rintro _ ⟨d, hd, rfl⟩; exact (abs_le.mp (hV_R_bdd R (hD_sub hd.1) x y)).2⟩
    have hL_bb : BddBelow ((fun θ' ↦ V_R R θ' x y) '' B c k) :=
      ⟨-((R : ℝ) ^ 2), by rintro _ ⟨d, hd, rfl⟩; exact (abs_le.mp (hV_R_bdd R (hD_sub hd.1) x y)).1⟩
    constructor
    · refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
      obtain ⟨δ, hδ, hδ_cont⟩ := hV_R_cont_at ε hε
      obtain ⟨d, hdB, hdist⟩ := Metric.mem_closure_iff.mp hmem_cl δ hδ
      have h1 : |V_R R d x y - V_R R θ x y| < ε := hδ_cont (hD_sub hdB.1) (by rwa [dist_comm])
      have h2 : L R c k x y ≤ V_R R d x y := csInf_le hL_bb ⟨d, hdB, rfl⟩
      linarith [(abs_lt.mp h1).2]
    · refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
      obtain ⟨δ, hδ, hδ_cont⟩ := hV_R_cont_at ε hε
      obtain ⟨d, hdB, hdist⟩ := Metric.mem_closure_iff.mp hmem_cl δ hδ
      have h1 : |V_R R d x y - V_R R θ x y| < ε := hδ_cont (hD_sub hdB.1) (by rwa [dist_comm])
      have h2 : V_R R d x y ≤ U R c k x y := le_csSup hU_ba ⟨d, hdB, rfl⟩
      linarith [(abs_lt.mp h1).1]
  let P : Measure (ℕ → α) := Measure.infinitePi fun _ : ℕ ↦ μ
  have : Countable D := hD_count.to_subtype
  have hP_avoid : ∀ᵐ ω ∂P, ∀ k : ℕ, ω k ∉ N := ae_all_iff.2 fun k ↦
    (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ μ) k).quasiMeasurePreserving.ae hN_ae
  have hg_slln := ae_tendsto_avg_infinitePi μ hg_meas hg_int
  have hgTail_slln : ∀ R : ℕ, ∀ᵐ ω ∂P,
      Tendsto (fun n : ℕ ↦ (∑ i ∈ Finset.range n, gTail R (ω i)) / n)
        atTop (𝓝 (∫ x, gTail R x ∂μ)) := fun R ↦ ae_tendsto_avg_infinitePi μ (hgTail_meas R)
    (hgTail_int R)
  have hU_slln : ∀ p : ℕ × D × ℕ, ∀ᵐ ω ∂P,
      Tendsto (fun n : ℕ ↦ empiricalVStat (U p.1 p.2.1 p.2.2) (fun i : Fin n ↦ ω i.val))
        atTop (𝓝 (∫ q, U p.1 p.2.1 p.2.2 q.1 q.2 ∂(μ.prod μ))) := fun ⟨R, c, k⟩ ↦
    ae_tendsto_empiricalVStat_of_bounded μ (hU_meas R c k) (hU_sym R c k)
      fun x y ↦ (hUL_bounds R c k x y).1
  have hL_slln : ∀ p : ℕ × D × ℕ, ∀ᵐ ω ∂P,
      Tendsto (fun n : ℕ ↦ empiricalVStat (L p.1 p.2.1 p.2.2) (fun i : Fin n ↦ ω i.val))
        atTop (𝓝 (∫ q, L p.1 p.2.1 p.2.2 q.1 q.2 ∂(μ.prod μ))) := fun ⟨R, c, k⟩ ↦
    ae_tendsto_empiricalVStat_of_bounded μ (hL_meas R c k) (hL_sym R c k)
      fun x y ↦ (hUL_bounds R c k x y).2.1
  filter_upwards [hP_avoid, hg_slln, ae_all_iff.2 hgTail_slln, ae_all_iff.2 hU_slln,
    ae_all_iff.2 hL_slln] with ω hω_N hω_g hω_tail hω_U hω_L
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have hg_int_nn : 0 ≤ ∫ x, g x ∂μ := integral_nonneg hg_nn
  have hM_pos : 0 < ∫ x, g x ∂μ + 1 := by linarith
  have hR_ev1 : ∀ᶠ R : ℕ in atTop,
      2 * (∫ x, gTail R x ∂μ + ε / (16 * (∫ x, g x ∂μ + 1))) * (∫ x, g x ∂μ + 1) < ε / 4 := by
    have hlim : Tendsto (fun R : ℕ ↦ 2 * (∫ x, gTail R x ∂μ) * (∫ x, g x ∂μ + 1)) atTop (𝓝 0) := by
      simpa using (hgTail_lim.const_mul 2).mul_const (∫ x, g x ∂μ + 1)
    refine (hlim.eventually (gt_mem_nhds (div_pos hε
      (by norm_num : (0 : ℝ) < 8)))).mono fun R hR ↦ ?_
    have heq : 2 * (∫ x, gTail R x ∂μ + ε / (16 * (∫ x, g x ∂μ + 1))) * (∫ x, g x ∂μ + 1) =
        2 * (∫ x, gTail R x ∂μ) * (∫ x, g x ∂μ + 1) + ε / 8 := by
      field_simp [hM_pos.ne']; ring
    linarith
  have hR_ev2 : ∀ᶠ R : ℕ in atTop, 2 * (∫ x, gTail R x ∂μ) * (∫ x, g x ∂μ) < ε / 4 := by
    have hlim : Tendsto (fun R : ℕ ↦ 2 * (∫ x, gTail R x ∂μ) * (∫ x, g x ∂μ)) atTop (𝓝 0) := by
      simpa using (hgTail_lim.const_mul 2).mul_const (∫ x, g x ∂μ)
    exact hlim.eventually (gt_mem_nhds (div_pos hε (by norm_num : (0 : ℝ) < 4)))
  obtain ⟨R, hR1, hR2⟩ := (hR_ev1.and hR_ev2).exists
  let Good : Set (D × ℕ) :=
    {p | ∫ q, (U R p.1 p.2 q.1 q.2 - L R p.1 p.2 q.1 q.2) ∂(μ.prod μ) < ε / 4}
  have hcover : K ⊆ ⋃ p ∈ Good, Metric.ball p.1.1 ((p.2 + 1 : ℝ)⁻¹) := by
    intro θ₁ hθ₁
    let B_loc : ℕ → Set Θ := fun m ↦ D ∩ Metric.ball θ₁ (2 * ((m : ℝ) + 1)⁻¹)
    have hB_loc_ne (m : ℕ) : (B_loc m).Nonempty := by
      obtain ⟨b, hbD, hb⟩ := Metric.mem_closure_iff.mp (hD_dense hθ₁) (2 * ((m : ℝ) + 1)⁻¹)
        (by positivity)
      exact ⟨b, hbD, by rwa [Metric.mem_ball, dist_comm]⟩
    have hB_loc_cnt (m : ℕ) : (B_loc m).Countable := hD_count.mono Set.inter_subset_left
    let U_loc : ℕ → α × α → ℝ := fun m q ↦ sSup ((fun θ ↦ V_R R θ q.1 q.2) '' B_loc m)
    let L_loc : ℕ → α × α → ℝ := fun m q ↦ sInf ((fun θ ↦ V_R R θ q.1 q.2) '' B_loc m)
    have hUL_meas (m : ℕ) : Measurable (fun q ↦ U_loc m q - L_loc m q) :=
      (Measurable.sSup (hB_loc_cnt m) fun θ hθ ↦ hV_R_meas R (hD_sub hθ.1)).sub
        (Measurable.sInf (hB_loc_cnt m) fun θ hθ ↦ hV_R_meas R (hD_sub hθ.1))
    have hUL_loc_bd (m : ℕ) (q : α × α) :
        |U_loc m q| ≤ (R : ℝ) ^ 2 ∧ |L_loc m q| ≤ (R : ℝ) ^ 2 ∧ L_loc m q ≤ U_loc m q :=
      sInf_sSup_image_bounds (hB_loc_ne m) fun θ hθ ↦ hV_R_bdd R (hD_sub hθ.1) q.1 q.2
    have hUL_bdd (m : ℕ) (q : α × α) : ‖U_loc m q - L_loc m q‖ ≤ 2 * (R : ℝ) ^ 2 := by
      obtain ⟨hU, hL, hle⟩ := hUL_loc_bd m q
      rw [Real.norm_of_nonneg (sub_nonneg.mpr hle)]
      linarith [(abs_le.mp hU).2, (abs_le.mp hL).1]
    have hUL_pt (q : α × α) : Tendsto (fun m : ℕ ↦ U_loc m q - L_loc m q) atTop (𝓝 0) := by
      refine Metric.tendsto_atTop.2 fun δ hδ ↦ ?_
      obtain ⟨ρ, hρ, hρ_cont⟩ := Metric.continuousWithinAt_iff.mp (hV_R_cont R q.1 q.2 θ₁ hθ₁)
        (δ / 3) (by positivity)
      obtain ⟨m₀, hm₀⟩ := exists_nat_one_div_lt (show 0 < ρ / 2 by positivity)
      refine ⟨m₀, fun m hm ↦ ?_⟩
      have hr_lt : 2 * ((m : ℝ) + 1)⁻¹ < ρ := by
        have h1 : ((m : ℝ) + 1)⁻¹ ≤ ((m₀ : ℝ) + 1)⁻¹ :=
          inv_anti₀ (by positivity) (by exact_mod_cast Nat.add_le_add_right hm 1)
        linarith [show 1 / ((m₀ : ℝ) + 1) = ((m₀ : ℝ) + 1)⁻¹ from one_div _]
      have hU_le : U_loc m q ≤ V_R R θ₁ q.1 q.2 + δ / 3 := by
        refine csSup_le ((hB_loc_ne m).image _) ?_
        rintro _ ⟨d, hd, rfl⟩
        linarith [(abs_lt.mp (hρ_cont (hD_sub hd.1) (hd.2.trans hr_lt))).2]
      have hL_ge : V_R R θ₁ q.1 q.2 - δ / 3 ≤ L_loc m q := by
        refine le_csInf ((hB_loc_ne m).image _) ?_
        rintro _ ⟨d, hd, rfl⟩
        linarith [(abs_lt.mp (hρ_cont (hD_sub hd.1) (hd.2.trans hr_lt))).1]
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (sub_nonneg.mpr (hUL_loc_bd m q).2.2)]
      linarith
    have hUL_lim : Tendsto (fun m : ℕ ↦ ∫ q, (U_loc m q - L_loc m q) ∂(μ.prod μ)) atTop (𝓝 0) := by
      conv_rhs => rw [← integral_zero (α × α) ℝ (μ := μ.prod μ)]
      exact tendsto_integral_of_dominated_convergence (fun _ ↦ 2 * (R : ℝ) ^ 2)
        (fun m ↦ (hUL_meas m).aestronglyMeasurable) (integrable_const _)
        (fun m ↦ ae_of_all _ fun q ↦ hUL_bdd m q) (ae_of_all _ hUL_pt)
    obtain ⟨m₀, hm₀⟩ := (hUL_lim.eventually (gt_mem_nhds (by positivity : 0 < ε / 4))).exists
    obtain ⟨c, hcD, hdist_c⟩ := Metric.mem_closure_iff.mp (hD_dense hθ₁) ((m₀ : ℝ) + 1)⁻¹
      (by positivity)
    have hsub_B : B ⟨c, hcD⟩ m₀ ⊆ B_loc m₀ := fun d hd ↦ ⟨hd.1, by
      rw [Metric.mem_ball]
      calc dist d θ₁ ≤ dist d c + dist c θ₁ := dist_triangle d c θ₁
        _ < ((m₀ : ℝ) + 1)⁻¹ + ((m₀ : ℝ) + 1)⁻¹ := add_lt_add hd.2 (by rwa [dist_comm])
        _ = 2 * ((m₀ : ℝ) + 1)⁻¹ := by ring⟩
    have hUL_c_int : Integrable (fun q : α × α ↦ U R ⟨c, hcD⟩ m₀ q.1 q.2 -
        L R ⟨c, hcD⟩ m₀ q.1 q.2) (μ.prod μ) :=
      Integrable.of_bound ((hU_meas R ⟨c, hcD⟩ m₀).sub (hL_meas R ⟨c, hcD⟩ m₀)).aestronglyMeasurable
        (2 * (R : ℝ) ^ 2) (ae_of_all _ fun q ↦ by
          obtain ⟨hUb, hLb, hle⟩ := hUL_bounds R ⟨c, hcD⟩ m₀ q.1 q.2
          rw [Real.norm_of_nonneg (sub_nonneg.mpr hle)]
          linarith [(abs_le.mp hUb).2, (abs_le.mp hLb).1])
    have hmono : ∫ q, (U R ⟨c, hcD⟩ m₀ q.1 q.2 - L R ⟨c, hcD⟩ m₀ q.1 q.2) ∂(μ.prod μ) ≤
        ∫ q, (U_loc m₀ q - L_loc m₀ q) ∂(μ.prod μ) := by
      refine integral_mono hUL_c_int (Integrable.of_bound (hUL_meas m₀).aestronglyMeasurable
        (2 * (R : ℝ) ^ 2) (ae_of_all _ fun q ↦ hUL_bdd m₀ q)) fun q ↦ ?_
      have hU_le : U R ⟨c, hcD⟩ m₀ q.1 q.2 ≤ U_loc m₀ q := by
        refine csSup_le ((hB_ne ⟨c, hcD⟩ m₀).image _) ?_
        rintro _ ⟨d, hd, rfl⟩
        exact le_csSup ⟨(R : ℝ) ^ 2, by
          rintro _ ⟨d', hd', rfl⟩; exact (abs_le.mp (hV_R_bdd R (hD_sub hd'.1) q.1 q.2)).2⟩
          ⟨d, hsub_B hd, rfl⟩
      have hL_ge : L_loc m₀ q ≤ L R ⟨c, hcD⟩ m₀ q.1 q.2 := by
        refine le_csInf ((hB_ne ⟨c, hcD⟩ m₀).image _) ?_
        rintro _ ⟨d, hd, rfl⟩
        exact csInf_le ⟨-((R : ℝ) ^ 2), by
          rintro _ ⟨d', hd', rfl⟩; exact (abs_le.mp (hV_R_bdd R (hD_sub hd'.1) q.1 q.2)).1⟩
          ⟨d, hsub_B hd, rfl⟩
      linarith
    exact Set.mem_iUnion₂.mpr ⟨(⟨c, hcD⟩, m₀), hmono.trans_lt hm₀, Metric.mem_ball.mpr hdist_c⟩
  obtain ⟨F, hF_sub, hF_fin, hF_cov⟩ := hK.elim_finite_subcover_image
    (fun (p : D × ℕ) _ ↦ Metric.isOpen_ball) hcover
  have hN1 : ∀ᶠ n : ℕ in atTop, (∑ i ∈ Finset.range n, g (ω i)) / n < ∫ x, g x ∂μ + 1 :=
    hω_g.eventually (gt_mem_nhds (by linarith))
  have hN2 : ∀ᶠ n : ℕ in atTop, (∑ i ∈ Finset.range n, gTail R (ω i)) / n <
      ∫ x, gTail R x ∂μ + ε / (16 * (∫ x, g x ∂μ + 1)) :=
    (hω_tail R).eventually (gt_mem_nhds (lt_add_of_pos_right _ (div_pos hε (by positivity))))
  have hN_F : ∀ᶠ n : ℕ in atTop, ∀ p ∈ hF_fin.toFinset,
      |empiricalVStat (U R p.1 p.2) (fun i : Fin n ↦ ω i.val) -
          ∫ q, U R p.1 p.2 q.1 q.2 ∂(μ.prod μ)| < ε / 4 ∧
      |empiricalVStat (L R p.1 p.2) (fun i : Fin n ↦ ω i.val) -
          ∫ q, L R p.1 p.2 q.1 q.2 ∂(μ.prod μ)| < ε / 4 := by
    rw [Finset.eventually_all]
    intro p _
    exact ((hω_U (R, p.1, p.2)).eventually (Metric.ball_mem_nhds _ (by positivity))).and
      ((hω_L (R, p.1, p.2)).eventually (Metric.ball_mem_nhds _ (by positivity)))
  filter_upwards [hN1, hN2, hN_F] with n hn1 hn2 hnF θ hθ
  obtain ⟨p, hpF, hp_ball⟩ := Set.mem_iUnion₂.mp (hF_cov hθ)
  have hp_fin : p ∈ hF_fin.toFinset := hF_fin.mem_toFinset.mpr hpF
  have hp_good : ∫ q, (U R p.1 p.2 q.1 q.2 - L R p.1 p.2 q.1 q.2) ∂(μ.prod μ) < ε / 4 :=
    hF_sub hpF
  obtain ⟨hU_err, hL_err⟩ := hnF p hp_fin
  have h_emp_br :
      empiricalVStat (L R p.1 p.2) (fun i : Fin n ↦ ω i.val) ≤
        empiricalVStat (V_R R θ) (fun i : Fin n ↦ ω i.val) ∧
      empiricalVStat (V_R R θ) (fun i : Fin n ↦ ω i.val) ≤
        empiricalVStat (U R p.1 p.2) (fun i : Fin n ↦ ω i.val) := by
    have hc : 0 ≤ ((n : ℝ) ^ 2)⁻¹ := inv_nonneg.mpr (sq_nonneg _)
    simp only [empiricalVStat_def]
    exact ⟨mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
        (h_bracket R p.1 p.2 hθ hp_ball (ω i.val) (ω j.val)).1) hc,
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
        (h_bracket R p.1 p.2 hθ hp_ball (ω i.val) (ω j.val)).2) hc⟩
  have hU_int : Integrable (Function.uncurry (U R p.1 p.2)) (μ.prod μ) :=
    Integrable.of_bound (hU_meas R p.1 p.2).aestronglyMeasurable ((R : ℝ) ^ 2)
      (ae_of_all _ fun q ↦ by rw [Real.norm_eq_abs]; exact (hUL_bounds R p.1 p.2 q.1 q.2).1)
  have hL_int : Integrable (Function.uncurry (L R p.1 p.2)) (μ.prod μ) :=
    Integrable.of_bound (hL_meas R p.1 p.2).aestronglyMeasurable ((R : ℝ) ^ 2)
      (ae_of_all _ fun q ↦ by rw [Real.norm_eq_abs]; exact (hUL_bounds R p.1 p.2 q.1 q.2).2.1)
  have hV_R_int : Integrable (Function.uncurry (V_R R θ)) (μ.prod μ) :=
    Integrable.of_bound (hV_R_meas R hθ).aestronglyMeasurable ((R : ℝ) ^ 2)
      (ae_of_all _ fun q ↦ by rw [Real.norm_eq_abs]; exact hV_R_bdd R hθ q.1 q.2)
  have h_int_br :
      ∫ q, L R p.1 p.2 q.1 q.2 ∂(μ.prod μ) ≤ ∫ q, V_R R θ q.1 q.2 ∂(μ.prod μ) ∧
      ∫ q, V_R R θ q.1 q.2 ∂(μ.prod μ) ≤ ∫ q, U R p.1 p.2 q.1 q.2 ∂(μ.prod μ) :=
    ⟨integral_mono hL_int hV_R_int fun q ↦ (h_bracket R p.1 p.2 hθ hp_ball q.1 q.2).1,
      integral_mono hV_R_int hU_int fun q ↦ (h_bracket R p.1 p.2 hθ hp_ball q.1 q.2).2⟩
  have h_mid : |empiricalVStat (V_R R θ) (fun i : Fin n ↦ ω i.val) -
      ∫ q, V_R R θ q.1 q.2 ∂(μ.prod μ)| < ε / 2 := by
    have hU_int' : Integrable (fun q : α × α ↦ U R p.1 p.2 q.1 q.2) (μ.prod μ) := hU_int
    have hL_int' : Integrable (fun q : α × α ↦ L R p.1 p.2 q.1 q.2) (μ.prod μ) := hL_int
    have hsub_int : ∫ q, U R p.1 p.2 q.1 q.2 ∂(μ.prod μ) -
        ∫ q, L R p.1 p.2 q.1 q.2 ∂(μ.prod μ) < ε / 4 := by
      rw [← integral_sub hU_int' hL_int']; exact hp_good
    rw [abs_lt]
    constructor
    · linarith [(abs_lt.mp hL_err).1, h_emp_br.1, h_int_br.2, hsub_int]
    · linarith [(abs_lt.mp hU_err).2, h_emp_br.2, h_int_br.1, hsub_int]
  have h_emp_trunc : |empiricalVStat (V θ) (fun i : Fin n ↦ ω i.val) -
      empiricalVStat (V_R R θ) (fun i : Fin n ↦ ω i.val)| < ε / 4 := by
    rw [← empiricalVStat_sub, empiricalVStat_def, abs_mul,
      abs_of_nonneg (inv_nonneg.mpr (sq_nonneg _))]
    have hsum_bd : ∑ i : Fin n, ∑ j : Fin n, |V θ (ω i.val) (ω j.val) -
        V_R R θ (ω i.val) (ω j.val)| ≤
        2 * (∑ i : Fin n, gTail R (ω i.val)) * (∑ i : Fin n, g (ω i.val)) := by
      calc ∑ i : Fin n, ∑ j : Fin n, |V θ (ω i.val) (ω j.val) - V_R R θ (ω i.val) (ω j.val)|
          ≤ ∑ i : Fin n, ∑ j : Fin n,
              (gTail R (ω i.val) * g (ω j.val) + g (ω i.val) * gTail R (ω j.val)) :=
            Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
              herr_pt R hθ (hω_N i.val) (hω_N j.val)
        _ = 2 * (∑ i : Fin n, gTail R (ω i.val)) * (∑ i : Fin n, g (ω i.val)) := by
            simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]; ring
    have hprod_eq : ((n : ℝ) ^ 2)⁻¹ * (2 * (∑ i : Fin n, gTail R (ω i.val)) *
        (∑ i : Fin n, g (ω i.val))) =
        2 * ((∑ i ∈ Finset.range n, gTail R (ω i)) / n) *
          ((∑ i ∈ Finset.range n, g (ω i)) / n) := by
      rw [Fin.sum_univ_eq_sum_range (fun i ↦ gTail R (ω i)) n,
        Fin.sum_univ_eq_sum_range (fun i ↦ g (ω i)) n]; ring
    have hg_nn_sum : 0 ≤ (∑ i ∈ Finset.range n, g (ω i)) / n :=
      div_nonneg (Finset.sum_nonneg fun _ _ ↦ hg_nn _) (Nat.cast_nonneg _)
    calc ((n : ℝ) ^ 2)⁻¹ * |∑ i : Fin n, ∑ j : Fin n,
            (V θ (ω i.val) (ω j.val) - V_R R θ (ω i.val) (ω j.val))|
        ≤ ((n : ℝ) ^ 2)⁻¹ * ∑ i : Fin n, ∑ j : Fin n,
            |V θ (ω i.val) (ω j.val) - V_R R θ (ω i.val) (ω j.val)| :=
          mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun _ _ ↦ Finset.abs_sum_le_sum_abs _ _))
            (inv_nonneg.mpr (sq_nonneg _))
      _ ≤ 2 * ((∑ i ∈ Finset.range n, gTail R (ω i)) / n) *
            ((∑ i ∈ Finset.range n, g (ω i)) / n) :=
          (mul_le_mul_of_nonneg_left hsum_bd (inv_nonneg.mpr (sq_nonneg _))).trans_eq hprod_eq
      _ < ε / 4 := (mul_le_mul (mul_le_mul_of_nonneg_left hn2.le two_pos.le) hn1.le hg_nn_sum
          (by positivity)).trans_lt hR1
  have h_int_trunc :
      |∫ q, V θ q.1 q.2 ∂(μ.prod μ) - ∫ q, V_R R θ q.1 q.2 ∂(μ.prod μ)| < ε / 4 := by
    have hdiag_int : Integrable (fun x ↦ V θ x x) μ :=
      hE_int.mono ((hV_meas θ hθ).comp (measurable_id.prodMk measurable_id)).aestronglyMeasurable
        (.of_forall fun x ↦ by
          rw [Real.norm_of_nonneg (hV_diag θ hθ x), Real.norm_of_nonneg (hE_nn x)]
          exact hE_bd θ hθ x)
    have hV_int : Integrable (fun q : α × α ↦ V θ q.1 q.2) (μ.prod μ) :=
      integrable_prod_of_diag_sq_le (hV_meas θ hθ) (hV_diag θ hθ) (hV_cs θ hθ) hdiag_int
    have hV_R_int' : Integrable (fun q : α × α ↦ V_R R θ q.1 q.2) (μ.prod μ) := hV_R_int
    have hbound_int : Integrable (fun q : α × α ↦ gTail R q.1 * g q.2 + g q.1 * gTail R q.2)
        (μ.prod μ) :=
      ((hgTail_int R).mul_prod hg_int).add (hg_int.mul_prod (hgTail_int R))
    have hae_prod : ∀ᵐ q ∂(μ.prod μ), q.1 ∉ N ∧ q.2 ∉ N :=
      (Measure.quasiMeasurePreserving_fst.ae hN_ae).and
        (Measure.quasiMeasurePreserving_snd.ae hN_ae)
    have h_int_le : |∫ q, V θ q.1 q.2 ∂(μ.prod μ) - ∫ q, V_R R θ q.1 q.2 ∂(μ.prod μ)| ≤
        2 * (∫ x, gTail R x ∂μ) * (∫ x, g x ∂μ) := by
      rw [← integral_sub hV_int hV_R_int']
      refine (norm_integral_le_integral_norm _).trans ((integral_mono_ae
        (hV_int.sub hV_R_int').norm hbound_int
        (hae_prod.mono fun q ⟨hq1, hq2⟩ ↦ herr_pt R hθ hq1 hq2)).trans_eq ?_)
      rw [integral_add ((hgTail_int R).mul_prod hg_int) (hg_int.mul_prod (hgTail_int R)),
        integral_prod_mul, integral_prod_mul]; ring
    exact h_int_le.trans_lt hR2
  rw [Real.dist_eq, abs_sub_comm]
  have htri1 := abs_sub_le (empiricalVStat (V θ) (fun i : Fin n ↦ ω i.val))
    (empiricalVStat (V_R R θ) (fun i : Fin n ↦ ω i.val)) (∫ q, V_R R θ q.1 q.2 ∂(μ.prod μ))
  have htri2 := abs_sub_le (empiricalVStat (V θ) (fun i : Fin n ↦ ω i.val))
    (∫ q, V_R R θ q.1 q.2 ∂(μ.prod μ)) (∫ q, V θ q.1 q.2 ∂(μ.prod μ))
  rw [abs_sub_comm (∫ q, V_R R θ q.1 q.2 ∂(μ.prod μ)) (∫ q, V θ q.1 q.2 ∂(μ.prod μ))] at htri2
  linarith

/-- **Compact uniform strong law of large numbers for empirical $V$-statistics** with
`Matrix.PosSemidef (V θ)` on a compact set `K` and an integrable diagonal envelope `E`. -/
theorem ae_uniform_tendsto_empiricalVStat_of_isCompact {α Θ : Type*}
    [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ] [PseudoMetricSpace Θ]
    {K : Set Θ} (hK : IsCompact K) {V : Θ → α → α → ℝ}
    (hV_meas : ∀ θ ∈ K, Measurable (Function.uncurry (V θ)))
    (hV_cont : ∀ x y, ContinuousOn (fun θ ↦ V θ x y) K)
    (hV_psd : ∀ θ ∈ K, Matrix.PosSemidef (V θ))
    {E : α → ℝ} (hE_int : Integrable E μ) (hE_bd : ∀ θ ∈ K, ∀ x, V θ x x ≤ E x) :
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ ↦ μ),
      TendstoUniformlyOn (fun n θ ↦ empiricalVStat (V θ) (fun i : Fin n ↦ ω i.val))
        (fun θ ↦ ∫ p, V θ p.1 p.2 ∂(μ.prod μ)) atTop K :=
  ae_uniform_tendsto_empiricalVStat_of_isCompact_of_symm_sq_le μ hK hV_meas hV_cont
    (fun θ hθ ↦ (posSemidef_props (hV_psd θ hθ)).1)
    (fun θ hθ ↦ (posSemidef_props (hV_psd θ hθ)).2.1)
    (fun θ hθ ↦ (posSemidef_props (hV_psd θ hθ)).2.2) hE_int hE_bd

/-- Compact uniform SLLN for empirical $V$-statistics using the canonical supremum diagonal envelope
$E(x) = \sup_{\theta \in K} V_\theta(x, x)$ when `K.Nonempty`. -/
theorem ae_uniform_tendsto_empiricalVStat_of_isCompact_sSup {α Θ : Type*}
    [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ] [PseudoMetricSpace Θ]
    {K : Set Θ} (hK : IsCompact K) (hK_ne : K.Nonempty) {V : Θ → α → α → ℝ}
    (hV_meas : ∀ θ ∈ K, Measurable (Function.uncurry (V θ)))
    (hV_cont : ∀ x y, ContinuousOn (fun θ ↦ V θ x y) K)
    (hV_psd : ∀ θ ∈ K, Matrix.PosSemidef (V θ))
    (hE_int : Integrable (fun x ↦ sSup ((fun θ ↦ V θ x x) '' K)) μ) :
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ ↦ μ),
      TendstoUniformlyOn (fun n θ ↦ empiricalVStat (V θ) (fun i : Fin n ↦ ω i.val))
        (fun θ ↦ ∫ p, V θ p.1 p.2 ∂(μ.prod μ)) atTop K :=
  have _ := hK_ne
  ae_uniform_tendsto_empiricalVStat_of_isCompact μ hK hV_meas hV_cont hV_psd hE_int
    fun θ hθ x ↦ le_csSup (hK.image_of_continuousOn (hV_cont x x)).bddAbove ⟨θ, hθ, rfl⟩

/-- Strong law of large numbers for `empiricalVStat` with symmetric measurable kernel satisfying
$h(x, y)^2 \le h(x, x)\,h(y, y)$ and integrable diagonal. -/
theorem ae_tendsto_empiricalVStat_of_symm_sq_le {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] {h : α → α → ℝ}
    (hh_meas : Measurable (Function.uncurry h)) (hh_sym : ∀ x y, h x y = h y x)
    (hh_diag : ∀ x, 0 ≤ h x x) (hh_cs : ∀ x y, h x y ^ 2 ≤ h x x * h y y)
    (hh_int : Integrable (fun x ↦ h x x) μ) :
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ ↦ μ),
      Tendsto (fun n : ℕ ↦ empiricalVStat h (fun i : Fin n ↦ ω i.val))
        atTop (𝓝 (∫ p, h p.1 p.2 ∂(μ.prod μ))) := by
  have hunif := ae_uniform_tendsto_empiricalVStat_of_isCompact_of_symm_sq_le μ
    (Θ := Unit) (K := Set.univ) isCompact_univ (V := fun _ ↦ h) (fun _ _ ↦ hh_meas)
    (fun _ _ ↦ continuousOn_const) (fun _ _ ↦ hh_sym) (fun _ _ ↦ hh_diag) (fun _ _ ↦ hh_cs)
    hh_int (fun _ _ _ ↦ le_rfl)
  filter_upwards [hunif] with ω hω
  exact hω.tendsto_at (Set.mem_univ ())

/-- Strong law of large numbers for degree-$2$ empirical $U$-statistics with symmetric measurable
kernel satisfying $h(x, y)^2 \le h(x, x)\,h(y, y)$ and integrable diagonal. -/
theorem ae_tendsto_empiricalUStat_of_symm_sq_le {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] {h : α → α → ℝ}
    (hh_meas : Measurable (Function.uncurry h)) (hh_sym : ∀ x y, h x y = h y x)
    (hh_diag : ∀ x, 0 ≤ h x x) (hh_cs : ∀ x y, h x y ^ 2 ≤ h x x * h y y)
    (hh_int : Integrable (fun x ↦ h x x) μ) :
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ ↦ μ),
      Tendsto (fun n : ℕ ↦ empiricalUStat 2 (fun y : Fin 2 → α ↦ h (y 0) (y 1))
        (fun i : Fin n ↦ ω i.val)) atTop (𝓝 (∫ p, h p.1 p.2 ∂(μ.prod μ))) := by
  have hdiag_meas : Measurable (fun x ↦ h x x) := hh_meas.comp (measurable_id.prodMk measurable_id)
  filter_upwards [ae_tendsto_empiricalVStat_of_symm_sq_le μ hh_meas hh_sym hh_diag hh_cs hh_int,
    ae_tendsto_avg_infinitePi μ hdiag_meas hh_int] with ω hω_V hω_D
  have hratio : Tendsto (fun n : ℕ ↦ (n : ℝ) / ((n : ℝ) - 1)) atTop (𝓝 1) := by
    have hinv := ((tendsto_const_nhds (x := (1 : ℝ))).sub
      (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)).inv₀ (by norm_num)
    rw [sub_zero, inv_one] at hinv
    refine hinv.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with n hn
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hn1_ne : (n : ℝ) - 1 ≠ 0 := by
      have : (2 : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    simp only [Function.comp_def]; field_simp [hn_ne, hn1_ne]
  have hdiag0 : Tendsto (fun n : ℕ ↦ ((n : ℝ) ^ 2)⁻¹ * ∑ i : Fin n, h (ω i.val) (ω i.val))
      atTop (𝓝 0) := by
    have hmul := (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).mul hω_D
    rw [zero_mul] at hmul
    refine hmul.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [Fin.sum_univ_eq_sum_range (fun i ↦ h (ω i) (ω i)) n]
    simp only [Function.comp_def]; field_simp [hn_ne]
  have hprod := hratio.mul (hω_V.sub hdiag0)
  rw [one_mul, sub_zero] at hprod
  refine hprod.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  rw [empiricalVStat_eq_empiricalUStat_add_diag hh_sym]
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn1_ne : (n : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  field_simp [hn_ne, hn1_ne]; ring

/-- Strong law of large numbers for degree-$2$ `orderedUStatistic` with symmetric measurable kernel
satisfying $h(x, y)^2 \le h(x, x)\,h(y, y)$ and integrable diagonal. -/
theorem ae_tendsto_orderedUStatistic_of_symm_sq_le {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] {h : α → α → ℝ}
    (hh_meas : Measurable (Function.uncurry h)) (hh_sym : ∀ x y, h x y = h y x)
    (hh_diag : ∀ x, 0 ≤ h x x) (hh_cs : ∀ x y, h x y ^ 2 ≤ h x x * h y y)
    (hh_int : Integrable (fun x ↦ h x x) μ) :
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ ↦ μ),
      Tendsto (fun n : ℕ ↦ orderedUStatistic (fun y : Fin 2 → α ↦ h (y 0) (y 1))
        (fun i : Fin n ↦ ω i.val)) atTop (𝓝 (∫ p, h p.1 p.2 ∂(μ.prod μ))) := by
  filter_upwards [ae_tendsto_empiricalUStat_of_symm_sq_le μ hh_meas hh_sym hh_diag hh_cs hh_int]
    with ω hω
  simpa only [empiricalUStat_eq_orderedUStatistic (isSymmetricKernel_finTwo hh_sym)] using hω

/-- Strong law of large numbers for degree-$2$ `empiricalUStat` with measurable
positive-semidefinite kernel `Matrix.PosSemidef h` and integrable diagonal. -/
theorem ae_tendsto_empiricalUStat_of_posSemidef {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] {h : α → α → ℝ}
    (hh_meas : Measurable (Function.uncurry h)) (hh : Matrix.PosSemidef h)
    (hh_int : Integrable (fun x ↦ h x x) μ) :
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ ↦ μ),
      Tendsto (fun n : ℕ ↦ empiricalUStat 2 (fun y : Fin 2 → α ↦ h (y 0) (y 1))
        (fun i : Fin n ↦ ω i.val)) atTop (𝓝 (∫ p, h p.1 p.2 ∂(μ.prod μ))) :=
  let ⟨hsym, hdiag, hcs⟩ := posSemidef_props hh
  ae_tendsto_empiricalUStat_of_symm_sq_le μ hh_meas hsym hdiag hcs hh_int

/-- Strong law of large numbers for degree-$2$ `orderedUStatistic` with measurable
positive-semidefinite kernel `Matrix.PosSemidef h` and integrable diagonal. -/
theorem ae_tendsto_orderedUStatistic_of_posSemidef {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] {h : α → α → ℝ}
    (hh_meas : Measurable (Function.uncurry h)) (hh : Matrix.PosSemidef h)
    (hh_int : Integrable (fun x ↦ h x x) μ) :
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ ↦ μ),
      Tendsto (fun n : ℕ ↦ orderedUStatistic (fun y : Fin 2 → α ↦ h (y 0) (y 1))
        (fun i : Fin n ↦ ω i.val)) atTop (𝓝 (∫ p, h p.1 p.2 ∂(μ.prod μ))) :=
  let ⟨hsym, hdiag, hcs⟩ := posSemidef_props hh
  ae_tendsto_orderedUStatistic_of_symm_sq_le μ hh_meas hsym hdiag hcs hh_int

/-- Strong law of large numbers for `empiricalVStat` with measurable positive-semidefinite kernel
`Matrix.PosSemidef h` and integrable diagonal. -/
theorem ae_tendsto_empiricalVStat_of_posSemidef {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] {h : α → α → ℝ}
    (hh_meas : Measurable (Function.uncurry h)) (hh : Matrix.PosSemidef h)
    (hh_int : Integrable (fun x ↦ h x x) μ) :
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ ↦ μ),
      Tendsto (fun n : ℕ ↦ empiricalVStat h (fun i : Fin n ↦ ω i.val))
        atTop (𝓝 (∫ p, h p.1 p.2 ∂(μ.prod μ))) :=
  let ⟨hsym, hdiag, hcs⟩ := posSemidef_props hh
  ae_tendsto_empiricalVStat_of_symm_sq_le μ hh_meas hsym hdiag hcs hh_int

end UniformSLLN

end ProbabilityTheory
