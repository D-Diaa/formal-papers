module

public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Data.Finsupp.Encodable
import TauCeti.MeasureTheory.Measure.AtomlessStandardBorel
import TauCeti.MeasureTheory.Measure.Prokhorov

/-!
# Separable $L_1([0, 1])$-Embeddability via Finite-Dimensional Subspaces

This module establishes two foundational theorems on linear isometric embeddings into
$L_1([0, 1])$, proved under standard Lean axioms:

1. Every $L_1(\nu)$ space over a finite measure $\nu$ on a standard Borel space embeds linearly
   isometrically into $L_1([0, 1])$, obtained by rescaling to a probability measure, taking the
   atomless product with Lebesgue measure on the unit interval, and transporting back to $[0, 1]$
   via the atomless standard-Borel isomorphism theorem.
2. **Local characterization of separable $L_1([0, 1])$-embeddability** (Lindenstrauss 1964;
   Bretagnolle, Dacunha-Castelle, and Krivine 1966): a separable real normed space $V$ embeds
   linearly isometrically into $L_1([0, 1])$ if and only if every finite-dimensional linear
   subspace of $V$ embeds linearly isometrically into $L_1([0, 1])$. The reverse implication
   pushes weighted Lebesgue densities on $[0, 1]$ forward to a compact product cube of coordinate
   intervals indexed by a countable dense additive subgroup of $V$, extracts a weak subsequential
   limit via Prokhorov compactness, and extends the resulting additive isometry from the dense
   subgroup to $V$.

## Main declarations

* `MeasureTheory.Lp.nonempty_linearIsometry_Icc_of_standardBorel`: for every standard Borel space
  $\Omega$ and finite measure $\nu$ on $\Omega$, $L_1(\nu)$ admits a real-linear isometric
  embedding into $L_1([0, 1])$.
* `Metric.nonempty_linearIsometry_L1_iff_forall_finiteDimensional`: a separable real normed space
  $V$ embeds linearly isometrically into $L_1([0, 1])$ if and only if every finite-dimensional
  $\mathbb{R}$-linear subspace $W \le V$ embeds linearly isometrically into $L_1([0, 1])$.
-/

@[expose] public section

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal NNReal Topology Uniformity unitInterval

namespace MeasureTheory.Lp

private lemma measurePreserving_projIcc_zero_one :
    MeasurePreserving (Set.projIcc (0 : ℝ) 1 zero_le_one)
      (volume.restrict (Set.Icc (0 : ℝ) 1)) (volume : Measure I) where
  measurable := continuous_projIcc.measurable
  map_eq := by
    ext s hs
    rw [Measure.map_apply continuous_projIcc.measurable hs,
      Measure.restrict_apply (continuous_projIcc.measurable hs), unitInterval.volume_apply]
    congr 1
    ext t
    constructor
    · rintro ⟨ht_pre, ht_mem⟩
      refine ⟨⟨t, ht_mem⟩, ?_, rfl⟩
      simpa [Set.projIcc_of_mem zero_le_one ht_mem] using ht_pre
    · rintro ⟨y, hy, rfl⟩
      exact ⟨by simpa [Set.projIcc_val zero_le_one y] using hy, y.2⟩

private noncomputable def scaleMeasureLinearIsometry
    {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω) {c : ℝ≥0∞} (hc0 : c ≠ 0) (hctop : c ≠ ⊤) :
    Lp ℝ 1 ν →ₗᵢ[ℝ] Lp ℝ 1 (c⁻¹ • ν) where
  toLinearMap :=
    c.toReal • (Lp.LpToLpOfMeasureLeSMul (E := ℝ) (p := 1)
      (ENNReal.inv_ne_top.mpr hc0) (le_refl (c⁻¹ • ν))).toLinearMap
  norm_map' f := by
    have hr_pos : 0 < c.toReal := ENNReal.toReal_pos hc0 hctop
    have hcinv0 : c⁻¹ ≠ 0 := ENNReal.inv_ne_zero.mpr hctop
    have hcinv_top : c⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr hc0
    let T := Lp.LpToLpOfMeasureLeSMul (E := ℝ) (p := 1) hcinv_top (le_refl (c⁻¹ • ν))
    change ‖c.toReal • T f‖ = ‖f‖
    rw [norm_smul, Real.norm_of_nonneg hr_pos.le, Lp.norm_def, Lp.norm_def,
      eLpNorm_congr_ae (Lp.coeFn_LpToLpOfMeasureLeSMul hcinv_top (le_refl (c⁻¹ • ν)) f),
      eLpNorm_smul_measure_of_ne_zero hcinv0]
    simp only [ENNReal.toReal_one, div_one, ENNReal.rpow_one, smul_eq_mul]
    rw [ENNReal.toReal_mul, ← mul_assoc, ← ENNReal.toReal_mul,
      ENNReal.mul_inv_cancel hc0 hctop, ENNReal.toReal_one, one_mul]

/-- Every $L_1(\nu)$ space over a finite measure $\nu$ on a standard Borel space embeds linearly
isometrically into $L_1([0, 1])$. -/
theorem nonempty_linearIsometry_Icc_of_standardBorel
    {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    (ν : MeasureTheory.Measure Ω) [MeasureTheory.IsFiniteMeasure ν] :
    Nonempty (MeasureTheory.Lp ℝ 1 ν →ₗᵢ[ℝ]
      MeasureTheory.Lp ℝ 1 (MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1))) := by
  by_cases h0 : ν Set.univ = 0
  · have hν : ν = 0 := Measure.measure_univ_eq_zero.mp h0
    refine ⟨{
      toLinearMap := 0
      norm_map' := fun f ↦ by simp [Lp.norm_def, hν] }⟩
  · set c : ℝ≥0∞ := ν Set.univ
    have hc0 : c ≠ 0 := h0
    have hctop : c ≠ ⊤ := measure_ne_top ν Set.univ
    let ν₀ : Measure Ω := c⁻¹ • ν
    have hprob₀ : IsProbabilityMeasure ν₀ :=
      ⟨by simp [ν₀, c, ENNReal.inv_mul_cancel hc0 hctop]⟩
    let μ' : Measure (Ω × I) := ν₀.prod (volume : Measure I)
    have hnull' : NullSingletonClass μ' :=
      ⟨fun ⟨x, y⟩ ↦ by
        rw [← Set.singleton_prod_singleton, Measure.prod_prod,
          measure_singleton (μ := (volume : Measure I)) y, mul_zero]⟩
    obtain ⟨_, g, -, hg, -, -⟩ := Measure.exists_mpModNull_equiv_unitInterval μ'
    let iso₁ : Lp ℝ 1 ν →ₗᵢ[ℝ] Lp ℝ 1 ν₀ := scaleMeasureLinearIsometry ν hc0 hctop
    let iso₂ : Lp ℝ 1 ν₀ →ₗᵢ[ℝ] Lp ℝ 1 μ' :=
      Lp.compMeasurePreservingₗᵢ ℝ Prod.fst
        (MeasureTheory.measurePreserving_fst (μ := ν₀) (ν := (volume : Measure I)))
    let iso₃ : Lp ℝ 1 μ' →ₗᵢ[ℝ] Lp ℝ 1 (volume : Measure I) :=
      Lp.compMeasurePreservingₗᵢ ℝ g hg
    let iso₄ : Lp ℝ 1 (volume : Measure I) →ₗᵢ[ℝ] Lp ℝ 1 (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
      Lp.compMeasurePreservingₗᵢ ℝ (Set.projIcc (0 : ℝ) 1 zero_le_one)
        measurePreserving_projIcc_zero_one
    exact ⟨iso₄.comp (iso₃.comp (iso₂.comp iso₁))⟩

end MeasureTheory.Lp

namespace Metric

universe u

private lemma exists_countable_dense_zspan
    {V : Type u} [NormedAddCommGroup V] [SeparableSpace V] :
    ∃ (D : Submodule ℤ V) (u : ℕ → ↥D), Function.Surjective u ∧ Dense (D : Set V) := by
  obtain ⟨S, hs_cnt, hs_dense⟩ := TopologicalSpace.exists_countable_dense V
  let D : Submodule ℤ V := Submodule.span ℤ S
  have hS_sub : Countable ↥S := hs_cnt.to_subtype
  have hD_cnt_set : (D : Set V).Countable := by
    have hD_eq : (D : Set V) = Set.range (Finsupp.linearCombination ℤ ((↑) : ↥S → V)) :=
      congrArg (SetLike.coe : Submodule ℤ V → Set V) (Finsupp.span_eq_range_linearCombination ℤ S)
    rw [hD_eq]
    exact Set.countable_range _
  have hD_cnt : Countable ↥D := hD_cnt_set.to_subtype
  obtain ⟨u, hu⟩ := exists_surjective_nat ↥D
  exact ⟨D, u, hu, hs_dense.mono Submodule.subset_span⟩

private noncomputable def sepWeight
    {V : Type u} [NormedAddCommGroup V] {D : Submodule ℤ V} (u : ℕ → ↥D) (k : ℕ) : ℝ :=
  1 / ((2 : ℝ) ^ (k + 1) * (1 + ‖(u k : V)‖))

private lemma sepWeight_pos
    {V : Type u} [NormedAddCommGroup V] {D : Submodule ℤ V} (u : ℕ → ↥D) (k : ℕ) :
    0 < sepWeight u k := by
  unfold sepWeight
  have h1 : 0 < (2 : ℝ) ^ (k + 1) := by positivity
  have h2 : 0 < 1 + ‖(u k : V)‖ := by positivity
  positivity

private lemma sepWeight_mul_norm_le
    {V : Type u} [NormedAddCommGroup V] {D : Submodule ℤ V} (u : ℕ → ↥D) (k : ℕ) :
    sepWeight u k * ‖(u k : V)‖ ≤ (1 / 2 : ℝ) ^ (k + 1) := by
  unfold sepWeight
  have h1 : 0 < (2 : ℝ) ^ (k + 1) := by positivity
  have h2 : 0 < 1 + ‖(u k : V)‖ := by positivity
  have hle : ‖(u k : V)‖ ≤ 1 + ‖(u k : V)‖ := by linarith
  calc
    1 / ((2 : ℝ) ^ (k + 1) * (1 + ‖(u k : V)‖)) * ‖(u k : V)‖
        = ‖(u k : V)‖ / ((2 : ℝ) ^ (k + 1) * (1 + ‖(u k : V)‖)) := one_div_mul_eq_div _ _
    _ ≤ (1 + ‖(u k : V)‖) / ((2 : ℝ) ^ (k + 1) * (1 + ‖(u k : V)‖)) :=
        div_le_div_of_nonneg_right hle (mul_pos h1 h2).le
    _ = 1 / (2 : ℝ) ^ (k + 1) := by field_simp
    _ = (1 / 2 : ℝ) ^ (k + 1) := by rw [one_div_pow]

private lemma sum_half_pow_succ_le_one (m : ℕ) :
    ∑ k ∈ Finset.range m, (1 / 2 : ℝ) ^ (k + 1) ≤ 1 := by
  have hsum : ∀ n : ℕ, ∑ k ∈ Finset.range n, (1 / 2 : ℝ) ^ (k + 1) = 1 - (1 / 2 : ℝ) ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      ring
  have hnonneg : 0 ≤ (1 / 2 : ℝ) ^ m := by positivity
  linarith [hsum m]

private abbrev WeightCube (a : ℕ → ℝ) : Type :=
  ∀ k : ℕ, Set.Icc (-(1 / a k)) (1 / a k)

private lemma zero_mem_cubeIcc {r : ℝ} (hr : 0 < r) :
    (0 : ℝ) ∈ Set.Icc (-(1 / r)) (1 / r) := by
  have hpos : 0 < 1 / r := one_div_pos.mpr hr
  exact ⟨by linarith, hpos.le⟩

private lemma exists_measurable_linear_lift
    {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (E : Submodule ℝ V) [FiniteDimensional ℝ E]
    (f : E →ₗᵢ[ℝ] Lp ℝ 1 (volume.restrict (Set.Icc (0 : ℝ) 1))) :
    ∃ g : E → ℝ → ℝ,
      (∀ x y t, g (x + y) t = g x t + g y t) ∧
      (∀ x, Measurable (g x)) ∧
      (∀ x, Integrable (g x) (volume.restrict (Set.Icc (0 : ℝ) 1))) ∧
      (∀ x, ∫ t, |g x t| ∂(volume.restrict (Set.Icc (0 : ℝ) 1)) = ‖(x : V)‖) := by
  let μ_Icc : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
  let B := Module.finBasis ℝ E
  let h_mk : Fin (Module.finrank ℝ E) → ℝ → ℝ := fun m ↦
    (Lp.aestronglyMeasurable (f (B m))).aemeasurable.mk (f (B m))
  have h_meas : ∀ m, Measurable (h_mk m) := fun m ↦
    (Lp.aestronglyMeasurable (f (B m))).aemeasurable.measurable_mk
  have h_ae : ∀ m, (f (B m) : ℝ → ℝ) =ᵐ[μ_Icc] h_mk m := fun m ↦
    (Lp.aestronglyMeasurable (f (B m))).aemeasurable.ae_eq_mk
  let g : E → ℝ → ℝ := fun x t ↦ ∑ m, B.repr x m * h_mk m t
  have hae_x : ∀ x : E, (f x : ℝ → ℝ) =ᵐ[μ_Icc] g x := by
    intro x
    have hrepr : f x = ∑ m, B.repr x m • f (B m) := by
      conv_lhs => rw [← B.sum_repr x]
      rw [map_sum]
      exact Finset.sum_congr rfl fun m _ ↦ f.toLinearMap.map_smul (B.repr x m) (B m)
    rw [hrepr]
    have hsum_ae :
        ∀ s : Finset (Fin (Module.finrank ℝ E)),
          ((∑ m ∈ s, B.repr x m • f (B m) : Lp ℝ 1 μ_Icc) : ℝ → ℝ) =ᵐ[μ_Icc]
            fun t ↦ ∑ m ∈ s, B.repr x m * h_mk m t := by
      intro s
      classical
      induction s using Finset.induction_on with
      | empty =>
        filter_upwards [Lp.coeFn_zero ℝ 1 μ_Icc] with t ht
        simpa using ht
      | @insert m s hm ih =>
        simp only [Finset.sum_insert hm]
        filter_upwards [Lp.coeFn_add (B.repr x m • f (B m)) (∑ j ∈ s, B.repr x j • f (B j)),
          Lp.coeFn_smul (B.repr x m) (f (B m)), h_ae m, ih] with t hadd hsmul hm_ae hs_ae
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hadd hsmul
        rw [hadd, hsmul, hm_ae, hs_ae]
    exact hsum_ae Finset.univ
  refine ⟨g, ?_, ?_, ?_, ?_⟩
  · intro x y t
    simp only [g, map_add, Finsupp.coe_add, Pi.add_apply, add_mul, Finset.sum_add_distrib]
  · intro x
    exact Finset.measurable_sum Finset.univ fun m _ ↦ measurable_const.mul (h_meas m)
  · intro x
    exact (L1.integrable_coeFn (f x)).congr (hae_x x)
  · intro x
    have hnorm : ‖f x‖ = ∫ t, |g x t| ∂μ_Icc := by
      rw [L1.norm_eq_integral_norm]
      refine integral_congr_ae ?_
      filter_upwards [hae_x x] with t ht
      rw [Real.norm_eq_abs, ht]
    rw [← hnorm, f.norm_map, Submodule.norm_coe]

private lemma exists_stage_measure
    {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (hfin : ∀ (W : Submodule ℝ V) [FiniteDimensional ℝ W],
      Nonempty (W →ₗᵢ[ℝ] Lp ℝ 1 (volume.restrict (Set.Icc (0 : ℝ) 1))))
    {D : Submodule ℤ V} (u : ℕ → ↥D) (n : ℕ) :
    ∃ ν_n : Measure (WeightCube (sepWeight u)),
      ν_n Set.univ ≤ 1 ∧
      (∀ k ≤ n, ∫ z, |(z k : ℝ)| ∂ν_n = ‖(u k : V)‖) ∧
      (∀ i ≤ n, ∀ j ≤ n, ∀ k ≤ n, u i + u j = u k →
        ∫ z, |(z i : ℝ) + (z j : ℝ) - (z k : ℝ)| ∂ν_n = 0) := by
  let μ_Icc : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
  let a : ℕ → ℝ := sepWeight u
  let E_n : Submodule ℝ V := Submodule.span ℝ (Set.range fun i : Fin (n + 1) ↦ (u i.1 : V))
  have hfd_n : FiniteDimensional ℝ E_n := FiniteDimensional.span_of_finite ℝ (Set.finite_range _)
  obtain ⟨f_n⟩ := hfin E_n
  obtain ⟨g_n, hg_add, hg_meas, hg_int, hg_norm⟩ := exists_measurable_linear_lift E_n f_n
  let u_nk : ∀ k, k ≤ n → E_n := fun k hk ↦
    ⟨(u k : V), Submodule.subset_span ⟨⟨k, Nat.lt_succ_of_le hk⟩, rfl⟩⟩
  let r_n : ℝ → ℝ := fun t ↦ ∑ i : Fin (n + 1), a i.1 * |g_n (u_nk i.1 (Nat.le_of_lt_succ i.2)) t|
  have hr_meas : Measurable r_n :=
    Finset.measurable_sum Finset.univ fun i _ ↦
      measurable_const.mul (continuous_abs.measurable.comp (hg_meas _))
  have hr_nonneg : ∀ t, 0 ≤ r_n t := fun t ↦
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (sepWeight_pos u i.1).le (abs_nonneg _)
  have hr_le : ∀ (k : ℕ) (hk : k ≤ n) (t : ℝ), a k * |g_n (u_nk k hk) t| ≤ r_n t := by
    intro k hk t
    exact Finset.single_le_sum
      (f := fun i : Fin (n + 1) ↦ a i.1 * |g_n (u_nk i.1 (Nat.le_of_lt_succ i.2)) t|)
      (fun i _ ↦ mul_nonneg (sepWeight_pos u i.1).le (abs_nonneg _))
      (Finset.mem_univ ⟨k, Nat.lt_succ_of_le hk⟩)
  have hr_div_mem : ∀ (k : ℕ) (hk : k ≤ n) (t : ℝ), 0 < r_n t →
      g_n (u_nk k hk) t / r_n t ∈ Set.Icc (-(1 / a k)) (1 / a k) := by
    intro k hk t hrt
    rw [Set.mem_Icc, ← abs_le, abs_div, abs_of_pos hrt, div_le_iff₀ hrt]
    have hak : 0 < a k := sepWeight_pos u k
    have h1 := hr_le k hk t
    calc
      |g_n (u_nk k hk) t| = (a k)⁻¹ * (a k * |g_n (u_nk k hk) t|) := by
        rw [← mul_assoc, inv_mul_cancel₀ hak.ne', one_mul]
      _ ≤ (a k)⁻¹ * r_n t := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hak.le)
      _ = 1 / a k * r_n t := by rw [one_div]
  have hr_int : Integrable r_n μ_Icc :=
    integrable_finsetSum Finset.univ fun i _ ↦ (hg_int _).abs.const_mul (a i.1)
  have hr_int_le : ∫ t, r_n t ∂μ_Icc ≤ 1 := by
    rw [integral_finsetSum Finset.univ fun i _ ↦ (hg_int _).abs.const_mul (a i.1)]
    calc
      ∑ i : Fin (n + 1), ∫ t, a i.1 * |g_n (u_nk i.1 (Nat.le_of_lt_succ i.2)) t| ∂μ_Icc
          = ∑ i : Fin (n + 1), a i.1 * ‖(u i.1 : V)‖ := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [integral_const_mul, hg_norm]
      _ ≤ ∑ i : Fin (n + 1), (1 / 2 : ℝ) ^ (i.1 + 1) :=
          Finset.sum_le_sum fun i _ ↦ sepWeight_mul_norm_le u i.1
      _ = ∑ k ∈ Finset.range (n + 1), (1 / 2 : ℝ) ^ (k + 1) :=
          Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ (1 / 2 : ℝ) ^ (k + 1)) (n + 1)
      _ ≤ 1 := sum_half_pow_succ_le_one (n + 1)
  let φ_val : ℕ → ℝ → ℝ := fun k t ↦
    if hk : k ≤ n then
      if 0 < r_n t then g_n (u_nk k hk) t / r_n t else 0
    else 0
  have hφ_mem : ∀ k t, φ_val k t ∈ Set.Icc (-(1 / a k)) (1 / a k) := by
    intro k t
    dsimp only [φ_val]
    split_ifs with hk hr
    · exact hr_div_mem k hk t hr
    · exact zero_mem_cubeIcc (sepWeight_pos u k)
    · exact zero_mem_cubeIcc (sepWeight_pos u k)
  let Φ_n : ℝ → WeightCube a := fun t k ↦ ⟨φ_val k t, hφ_mem k t⟩
  have hΦ_meas : Measurable Φ_n := by
    rw [measurable_pi_iff]
    intro k
    refine Measurable.subtype_mk ?_
    dsimp only [φ_val]
    by_cases hk : k ≤ n
    · simp only [hk, ↓reduceDIte]
      exact Measurable.ite (measurableSet_lt measurable_const hr_meas)
        ((hg_meas _).div hr_meas) measurable_const
    · simp only [hk, ↓reduceDIte]
      exact measurable_const
  let r_nn : ℝ → ℝ≥0 := fun t ↦ Real.toNNReal (r_n t)
  have hr_nn_meas : Measurable r_nn := hr_meas.real_toNNReal
  let μ_w : Measure ℝ := μ_Icc.withDensity fun t ↦ (r_nn t : ℝ≥0∞)
  let ν_n : Measure (WeightCube a) := μ_w.map Φ_n
  have hν_mass : ν_n Set.univ ≤ 1 := by
    rw [Measure.map_apply hΦ_meas MeasurableSet.univ, Set.preimage_univ,
      withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    have hcoe : (fun t ↦ (r_nn t : ℝ≥0∞)) = fun t ↦ ENNReal.ofReal (r_n t) := by
      ext t
      simp [r_nn, ENNReal.ofReal]
    rw [hcoe, ← ofReal_integral_eq_lintegral_ofReal hr_int (ae_of_all _ hr_nonneg)]
    exact ENNReal.ofReal_le_one.mpr hr_int_le
  have hint_continuous :
      ∀ ψ : WeightCube a → ℝ, Continuous ψ →
        ∫ z, ψ z ∂ν_n = ∫ t, r_n t * ψ (Φ_n t) ∂μ_Icc := by
    intro ψ hψ
    rw [integral_map hΦ_meas.aemeasurable hψ.aestronglyMeasurable,
      integral_withDensity_eq_integral_smul hr_nn_meas]
    refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
    simp [r_nn, NNReal.smul_def, smul_eq_mul, Real.coe_toNNReal _ (hr_nonneg t)]
  refine ⟨ν_n, hν_mass, ?_, ?_⟩
  · intro k hk
    have hcont : Continuous (fun z : WeightCube a ↦ |(z k : ℝ)|) :=
      continuous_abs.comp (continuous_subtype_val.comp (continuous_apply k))
    rw [hint_continuous _ hcont, ← hg_norm (u_nk k hk)]
    refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
    change r_n t * |φ_val k t| = |g_n (u_nk k hk) t|
    dsimp only [φ_val]
    simp only [hk, ↓reduceDIte]
    by_cases hr : 0 < r_n t
    · simp only [hr, ↓reduceIte, abs_div, abs_of_pos hr]
      exact mul_div_cancel₀ _ hr.ne'
    · have hr0 : r_n t = 0 := le_antisymm (not_lt.mp hr) (hr_nonneg t)
      have hg0 : |g_n (u_nk k hk) t| = 0 := by
        have hle0 := hr_le k hk t
        rw [hr0] at hle0
        exact le_antisymm (nonpos_of_mul_nonpos_right hle0 (sepWeight_pos u k)) (abs_nonneg _)
      simp [hr0, hg0]
  · intro i hi j hj k hk hijk
    have hcont : Continuous (fun z : WeightCube a ↦ |(z i : ℝ) + (z j : ℝ) - (z k : ℝ)|) := by
      fun_prop
    rw [hint_continuous _ hcont]
    have hu_eq : u_nk i hi + u_nk j hj = u_nk k hk := by
      apply Subtype.ext
      exact congrArg (Subtype.val : ↥D → V) hijk
    have hzero : ∀ t, r_n t * |((Φ_n t i : ℝ) + (Φ_n t j : ℝ) - (Φ_n t k : ℝ))| = 0 := by
      intro t
      change r_n t * |φ_val i t + φ_val j t - φ_val k t| = 0
      dsimp only [φ_val]
      simp only [hi, hj, hk, ↓reduceDIte]
      by_cases hr : 0 < r_n t
      · simp only [hr, ↓reduceIte]
        have hlin : g_n (u_nk i hi) t + g_n (u_nk j hj) t = g_n (u_nk k hk) t := by
          rw [← hg_add, hu_eq]
        rw [← add_div, hlin, sub_self, abs_zero, mul_zero]
      · have hr0 : r_n t = 0 := le_antisymm (not_lt.mp hr) (hr_nonneg t)
        simp [hr0]
    simp [hzero]

private lemma exists_limit_measure
    {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (hfin : ∀ (W : Submodule ℝ V) [FiniteDimensional ℝ W],
      Nonempty (W →ₗᵢ[ℝ] Lp ℝ 1 (volume.restrict (Set.Icc (0 : ℝ) 1))))
    {D : Submodule ℤ V} (u : ℕ → ↥D) :
    ∃ (ν : Measure (WeightCube (sepWeight u))),
      IsFiniteMeasure ν ∧
      (∀ k : ℕ, ∫ z, |(z k : ℝ)| ∂ν = ‖(u k : V)‖) ∧
      (∀ i j k : ℕ, u i + u j = u k →
        ∫ z, |(z i : ℝ) + (z j : ℝ) - (z k : ℝ)| ∂ν = 0) := by
  let a : ℕ → ℝ := sepWeight u
  choose ν_seq hmass hnorm hadd using exists_stage_measure hfin u
  have hmass' : ∀ n, ν_seq n Set.univ ≤ ((1 : ℝ≥0) : ℝ≥0∞) := fun n ↦ by simpa using hmass n
  have htight : IsTightMeasureSet (Set.range ν_seq) := by
    rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
    intro ε _
    exact ⟨Set.univ, isCompact_univ, fun μ _ ↦ by simp⟩
  obtain ⟨ν, φ, hν_fin, hφ_mono, -, hlim⟩ :=
    TauCeti.finite_measure_subseq_limit ν_seq 1 hmass' htight
  refine ⟨ν, hν_fin, ?_, ?_⟩
  · intro k
    have hcont_k : Continuous (fun z : WeightCube a ↦ |(z k : ℝ)|) :=
      continuous_abs.comp (continuous_subtype_val.comp (continuous_apply k))
    let ψ : BoundedContinuousFunction (WeightCube a) ℝ :=
      BoundedContinuousFunction.mkOfCompact ⟨fun z ↦ |(z k : ℝ)|, hcont_k⟩
    have htend : Tendsto (fun m ↦ ∫ z, |(z k : ℝ)| ∂ν_seq (φ m)) atTop
        (𝓝 (∫ z, |(z k : ℝ)| ∂ν)) := hlim ψ
    have hev : (fun m ↦ ∫ z, |(z k : ℝ)| ∂ν_seq (φ m)) =ᶠ[atTop] fun _ ↦ ‖(u k : V)‖ := by
      filter_upwards [Filter.eventually_ge_atTop k] with m hm
      exact hnorm (φ m) k (hm.trans (hφ_mono.id_le m))
    exact tendsto_nhds_unique htend (tendsto_const_nhds.congr' hev.symm)
  · intro i j k hijk
    let ψ : BoundedContinuousFunction (WeightCube a) ℝ :=
      BoundedContinuousFunction.mkOfCompact
        ⟨fun z ↦ |(z i : ℝ) + (z j : ℝ) - (z k : ℝ)|, by fun_prop⟩
    have htend : Tendsto (fun m ↦ ∫ z, |(z i : ℝ) + (z j : ℝ) - (z k : ℝ)| ∂ν_seq (φ m)) atTop
        (𝓝 (∫ z, |(z i : ℝ) + (z j : ℝ) - (z k : ℝ)| ∂ν)) := hlim ψ
    have hev : (fun m ↦ ∫ z, |(z i : ℝ) + (z j : ℝ) - (z k : ℝ)| ∂ν_seq (φ m)) =ᶠ[atTop]
        fun _ ↦ (0 : ℝ) := by
      filter_upwards [Filter.eventually_ge_atTop (max i (max j k))] with m hm
      have hφm : max i (max j k) ≤ φ m := hm.trans (hφ_mono.id_le m)
      have hi : i ≤ φ m := (le_max_left _ _).trans hφm
      have hj : j ≤ φ m := ((le_max_left _ _).trans (le_max_right _ _)).trans hφm
      have hk : k ≤ φ m := ((le_max_right _ _).trans (le_max_right _ _)).trans hφm
      exact hadd (φ m) i hi j hj k hk hijk
    exact tendsto_nhds_unique htend (tendsto_const_nhds.congr' hev.symm)

private lemma nonempty_linearIsometry_of_moments
    {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {D : Submodule ℤ V} (hD_dense : Dense (D : Set V))
    {u : ℕ → ↥D} (hu_surj : Function.Surjective u)
    (ν : Measure (WeightCube (sepWeight u))) [IsFiniteMeasure ν]
    (hnorm : ∀ k : ℕ, ∫ z, |(z k : ℝ)| ∂ν = ‖(u k : V)‖)
    (hadd : ∀ i j k : ℕ, u i + u j = u k →
      ∫ z, |(z i : ℝ) + (z j : ℝ) - (z k : ℝ)| ∂ν = 0) :
    Nonempty (V →ₗᵢ[ℝ] Lp ℝ 1 ν) := by
  let a : ℕ → ℝ := sepWeight u
  let coord : ℕ → WeightCube a → ℝ := fun k z ↦ (z k : ℝ)
  have hcoord_memLp : ∀ k : ℕ, MemLp (coord k) 1 ν := by
    intro k
    have hcont : Continuous (coord k) := continuous_subtype_val.comp (continuous_apply k)
    refine MemLp.of_bound hcont.aestronglyMeasurable (1 / a k) (ae_of_all _ fun z ↦ ?_)
    rw [Real.norm_eq_abs, abs_le]
    exact (z k).2
  let cLp : ℕ → Lp ℝ 1 ν := fun k ↦ (hcoord_memLp k).toLp (coord k)
  have hcLp_norm : ∀ k : ℕ, ‖cLp k‖ = ‖(u k : V)‖ := by
    intro k
    rw [L1.norm_eq_integral_norm, ← hnorm k]
    refine integral_congr_ae ?_
    filter_upwards [(hcoord_memLp k).coeFn_toLp] with z hz
    rw [Real.norm_eq_abs, hz]
  have hcLp_add : ∀ i j k : ℕ, u i + u j = u k → cLp i + cLp j = cLp k := by
    intro i j k hijk
    rw [← sub_eq_zero, ← norm_eq_zero, L1.norm_eq_integral_norm, ← hadd i j k hijk]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub (cLp i + cLp j) (cLp k), Lp.coeFn_add (cLp i) (cLp j),
      (hcoord_memLp i).coeFn_toLp, (hcoord_memLp j).coeFn_toLp,
      (hcoord_memLp k).coeFn_toLp] with z hsub hadd' hi hj hk
    simp only [Pi.sub_apply, Pi.add_apply] at hsub hadd'
    rw [Real.norm_eq_abs, hsub, hadd', hi, hj, hk]
  let idx : ↥D → ℕ := Function.surjInv hu_surj
  have hidx : ∀ x : ↥D, u (idx x) = x := Function.surjInv_eq hu_surj
  let F₀ : ↥D →+ Lp ℝ 1 ν :=
    { toFun := fun x ↦ cLp (idx x)
      map_zero' := by
        rw [← norm_eq_zero, hcLp_norm (idx 0), hidx 0, ZeroMemClass.coe_zero, norm_zero]
      map_add' := fun x y ↦
        (hcLp_add (idx x) (idx y) (idx (x + y)) (by rw [hidx, hidx, hidx])).symm }
  have hF₀_norm : ∀ x : ↥D, ‖F₀ x‖ = ‖(x : V)‖ := fun x ↦ by
    change ‖cLp (idx x)‖ = ‖(x : V)‖
    rw [hcLp_norm, hidx]
  have hF₀_iso : Isometry F₀ :=
    AddMonoidHomClass.isometry_of_norm F₀ fun x ↦ hF₀_norm x
  have hdi : IsDenseInducing ((↑) : ↥D → V) := hD_dense.isDenseInducing_val
  let F : V → Lp ℝ 1 ν := hdi.extend F₀
  have hF_cont : Continuous F := by
    refine hdi.continuous_extend_of_cauchy fun b ↦ ?_
    have hc_comap : Cauchy (comap ((↑) : ↥D → V) (𝓝 b)) :=
      cauchy_nhds.comap' (le_of_eq (isUniformInducing_val (D : Set V)).comap_uniformity)
        (hdi.comap_nhds_neBot b)
    exact hc_comap.map hF₀_iso.uniformContinuous
  have hF_eq : ∀ x : ↥D, F x = F₀ x := fun x ↦ hdi.extend_eq hF₀_iso.continuous x
  have hF_norm : ∀ v : V, ‖F v‖ = ‖v‖ := by
    have hclosed : IsClosed {v : V | ‖F v‖ = ‖v‖} :=
      isClosed_eq hF_cont.norm continuous_norm
    have hsub : (D : Set V) ⊆ {v : V | ‖F v‖ = ‖v‖} := by
      intro v hv
      change ‖F (⟨v, hv⟩ : ↥D)‖ = ‖v‖
      rw [hF_eq, hF₀_norm]
    have huniv : Set.univ ⊆ {v : V | ‖F v‖ = ‖v‖} := by
      rw [← hD_dense.closure_eq]
      exact hclosed.closure_subset_iff.mpr hsub
    exact fun v ↦ huniv (mem_univ v)
  have hF_add_left : ∀ (x : ↥D) (w : V), F ((x : V) + w) = F (x : V) + F w := by
    intro x
    have hclosed : IsClosed {w : V | F ((x : V) + w) = F (x : V) + F w} :=
      isClosed_eq (by fun_prop) (by fun_prop)
    have hsub : (D : Set V) ⊆ {w : V | F ((x : V) + w) = F (x : V) + F w} := by
      intro w hw
      change F ((x + ⟨w, hw⟩ : ↥D) : V) = F (x : V) + F (⟨w, hw⟩ : ↥D)
      rw [hF_eq, hF_eq, hF_eq, map_add]
    have huniv : Set.univ ⊆ {w : V | F ((x : V) + w) = F (x : V) + F w} := by
      rw [← hD_dense.closure_eq]
      exact hclosed.closure_subset_iff.mpr hsub
    exact fun w ↦ huniv (mem_univ w)
  have hF_add : ∀ v w : V, F (v + w) = F v + F w := by
    intro v w
    have hclosed : IsClosed {z : V | F (z + w) = F z + F w} :=
      isClosed_eq (by fun_prop) (by fun_prop)
    have hsub : (D : Set V) ⊆ {z : V | F (z + w) = F z + F w} :=
      fun z hz ↦ hF_add_left ⟨z, hz⟩ w
    have huniv : Set.univ ⊆ {z : V | F (z + w) = F z + F w} := by
      rw [← hD_dense.closure_eq]
      exact hclosed.closure_subset_iff.mpr hsub
    exact huniv (mem_univ v)
  let F_hom : V →+ Lp ℝ 1 ν :=
    { toFun := F
      map_zero' := by rw [← norm_eq_zero, hF_norm, norm_zero]
      map_add' := hF_add }
  let L : V →L[ℝ] Lp ℝ 1 ν := F_hom.toRealLinearMap hF_cont
  exact ⟨{
    toLinearMap := L.toLinearMap
    norm_map' := hF_norm }⟩

/-- **Local characterization of separable $L_1([0, 1])$-embeddability**: a separable real normed
space $V$ embeds linearly isometrically into $L_1([0, 1])$ if and only if every finite-dimensional
$\mathbb{R}$-linear subspace of $V$ embeds linearly isometrically into $L_1([0, 1])$. -/
theorem nonempty_linearIsometry_L1_iff_forall_finiteDimensional
    {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V] [SeparableSpace V] :
    Nonempty (V →ₗᵢ[ℝ]
      MeasureTheory.Lp ℝ 1 (MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1))) ↔
      ∀ (W : Submodule ℝ V) [FiniteDimensional ℝ W],
        Nonempty (W →ₗᵢ[ℝ]
          MeasureTheory.Lp ℝ 1 (MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1))) := by
  constructor
  · rintro ⟨f⟩ W _
    exact ⟨f.comp W.subtypeₗᵢ⟩
  · intro hfin
    obtain ⟨D, u, hu_surj, hD_dense⟩ := exists_countable_dense_zspan (V := V)
    obtain ⟨ν, hν_fin, hnorm, hadd⟩ := exists_limit_measure hfin u
    obtain ⟨e₁⟩ := nonempty_linearIsometry_of_moments hD_dense hu_surj ν hnorm hadd
    obtain ⟨e₂⟩ := MeasureTheory.Lp.nonempty_linearIsometry_Icc_of_standardBorel ν
    exact ⟨e₂.comp e₁⟩

end Metric
