module

public import PaperLib.Analysis.PDE.Pseudomonotone.Basic
public import PaperLib.Analysis.Sobolev.Duality.Basic
public import TauCeti.Analysis.Sobolev.W1p.Interval.Basic
public import TauCeti.Analysis.Sobolev.W1p.Interval.Representative

import PaperLib.Analysis.PDE.Pseudomonotone.Surjectivity
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.Normed.Module.WeakSpace.Bounded
import TauCeti.Analysis.Sobolev.W1p.Interval.Trace
import TauCeti.MeasureTheory.Function.Holder
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# One-Dimensional Dirichlet Poincaré Inequalities and Sobolev Leray–Lions Operators

On a bounded open interval `Ω = (a, b) ⊆ ℝ` (`a < b`) equipped with Lebesgue measure `volume`,
this module develops the one-dimensional Sobolev theory of nonlinear divergence-form Leray–Lions
operators on `TauCeti.W1p0 volume ⟨Set.Ioo a b, isOpen_Ioo⟩ p` (Roubíček, *Nonlinear Partial
Differential Equations with Applications*, 2nd ed., Chapter 2, Lemmas 2.31, 2.32, and 2.35):
1D Dirichlet Poincaré inequalities (`1 ≤ p ≤ ∞`), the `L¹((a, b))` source dual functional, and
boundedness, coercivity, Brézis-pseudomonotonicity, surjectivity, and weak solvability of 1D
Leray–Lions operators (`1 < p < ∞`), instantiated on `-((2 + sin u) u')' = f`.

## Main declarations

- `TauCeti.W1p0.norm_value_le_sub_mul_norm_gradient_Ioo`,
  `TauCeti.W1p0.norm_le_sub_add_one_mul_norm_gradient_Ioo`,
  `TauCeti.W1p0.norm_le_sqrt_mul_norm_gradient_Ioo`,
  `TauCeti.W1p0.norm_le_sqrt_mul_norm_gradient_Ioo_two`: 1D Dirichlet Poincaré inequalities.
- `ContinuousMap.intervalSourceL`, `ContinuousMap.intervalSourceL_apply`,
  `ContinuousMap.norm_intervalSourceL_le`, `TauCeti.W1p0.l1SourceDual`,
  `TauCeti.W1p0.l1SourceDual_apply`, `TauCeti.W1p0.norm_l1SourceDual_le`: continuous dual
  functional induced by `f ∈ L¹((a, b))`.
- `TauCeti.W1p0.lerayLionsFluxLp`, `TauCeti.W1p0.coeFn_lerayLionsFluxLp`,
  `TauCeti.W1p0.lerayLionsOperator`, `TauCeti.W1p0.lerayLionsOperator_apply`,
  `TauCeti.W1p0.isBoundedDualOperator_lerayLionsOperator`,
  `TauCeti.W1p0.isCoerciveDualOperator_lerayLionsOperator`,
  `TauCeti.W1p0.isPseudomonotoneOperator_lerayLionsOperator`,
  `TauCeti.W1p0.surjective_lerayLionsOperator`,
  `TauCeti.W1p0.exists_lerayLionsOperator_eq_l1SourceDual`,
  `TauCeti.W1p0.exists_weak_solution_sin_conductivity_Ioo`: 1D Sobolev Leray–Lions operator
  package and weak-solution existence.
-/

public section

noncomputable section

open TauCeti Bornology Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal Topology

@[instance_reducible]
private def w1p0NormedAddCommGroup {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] {mu : Measure E}
    [mu.IsAddHaarMeasure] {Omega : Opens E} {p : ℝ≥0∞} [Fact (1 ≤ p)] :
    NormedAddCommGroup (W1p0 mu Omega p) :=
  { instSeminormedAddCommGroupW1p0 with
    eq_of_dist_eq_zero := fun {x y} hxy ↦
      let J := W1p0.jetₗᵢ (mu := mu) (Omega := Omega) (p := p)
      J.injective (eq_of_dist_eq_zero ((J.isometry.dist_eq x y).trans hxy)) }

private lemma norm_w1p0_coe {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] {mu : Measure E}
    [mu.IsAddHaarMeasure] {Omega : Opens E} {p : ℝ≥0∞} [Fact (1 ≤ p)] (u : W1p0 mu Omega p) :
    ‖(u : W1p mu Omega p)‖ = ‖u‖ := by
  rw [← W1p.norm_jetₗᵢ, ← W1p0.norm_jetₗᵢ u, W1p0.jetₗᵢ_apply, W1p.jetₗᵢ_apply]

local instance instIsFiniteMeasureRestrictIooLerayLions {a b : ℝ} :
    IsFiniteMeasure (volume.restrict ((⟨Ioo a b, isOpen_Ioo⟩ : Opens ℝ) : Set ℝ)) := ⟨by simp⟩

private lemma exists_memLp_norm_rpow {α F : Type*} [MeasurableSpace α] [NormedAddCommGroup F]
    {μ : Measure α} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] {s : ℝ}
    (hp_top : p ≠ ∞) (hq_top : q ≠ ∞) (hs : 0 < s) (hmul : s * q.toReal = p.toReal)
    (f : Lp F p μ) :
    ∃ hmem : MemLp (fun x ↦ ‖f x‖ ^ s) q μ, ‖hmem.toLp (fun x ↦ ‖f x‖ ^ s)‖ = ‖f‖ ^ s := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
  have hq0 : q ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ q)).ne'
  have hq_pos : 0 < q.toReal := ENNReal.toReal_pos hq0 hq_top
  have hmeas : AEStronglyMeasurable (fun x ↦ ‖f x‖ ^ s) μ :=
    (Real.continuous_rpow_const hs.le).comp_aestronglyMeasurable (Lp.aestronglyMeasurable f).norm
  have hpow : (fun x ↦ ‖‖f x‖ ^ s‖ ^ q.toReal) = fun x ↦ ‖f x‖ ^ p.toReal := funext fun x ↦ by
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
      ← Real.rpow_mul (norm_nonneg _), hmul]
  have hmem : MemLp (fun x ↦ ‖f x‖ ^ s) q μ := (integrable_norm_rpow_iff hmeas hq0 hq_top).mp
    (hpow ▸ (Lp.memLp f).integrable_norm_rpow hp0 hp_top)
  refine ⟨hmem, ?_⟩
  set G : Lp ℝ q μ := hmem.toLp (fun x ↦ ‖f x‖ ^ s)
  have hG_rpow : ‖G‖ ^ q.toReal = ‖f‖ ^ p.toReal := by
    rw [← Lp.integral_norm_rpow_eq_norm_rpow hq0 hq_top G,
      ← Lp.integral_norm_rpow_eq_norm_rpow hp0 hp_top f]
    exact (integral_congr_ae (hmem.coeFn_toLp.mono fun _ hx ↦ by rw [hx])).trans (by rw [hpow])
  calc
    ‖G‖ = (‖G‖ ^ q.toReal) ^ q.toReal⁻¹ := by
      rw [← Real.rpow_mul (norm_nonneg G), mul_inv_cancel₀ hq_pos.ne', Real.rpow_one]
    _ = ‖f‖ ^ s := by
      rw [hG_rpow, ← Real.rpow_mul (norm_nonneg f), ← hmul, mul_inv_cancel_right₀ hq_pos.ne']

/-! ### One-dimensional Dirichlet Poincaré inequalities on `W^{1,p}_0(a, b)` -/

section Poincare

namespace TauCeti.W1p0

variable {a b : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- **1D Dirichlet Poincaré inequality (`L^p` value bound, `1 ≤ p ≤ ∞`)**: for `a < b` and
`u ∈ W^{1,p}_0(a, b)`, `‖W1p.value u.1‖ ≤ (b - a) * ‖W1p.gradient u.1‖`. -/
theorem norm_value_le_sub_mul_norm_gradient_Ioo (hab : a < b)
    (u : W1p0 volume ⟨Ioo a b, isOpen_Ioo⟩ p) :
    ‖W1p.value (u : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ p)‖ ≤
      (b - a) * ‖W1p.gradient (u : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ p)‖ := by
  set U : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ p := (u : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ p)
  have hba_pos : 0 < b - a := sub_pos.mpr hab
  have hint_grad : IntegrableOn (W1p.gradient U) (Ioo a b) volume :=
    (Lp.memLp (W1p.gradient U)).integrable Fact.out
  have hl1_le : ∫ s in Ioo a b, ‖W1p.gradient U s‖ ≤
      (ENNReal.ofReal (b - a) ^ (1 - 1 / p.toReal)).toReal * ‖W1p.gradient U‖ := by
    simpa only [Measure.restrict_apply_univ, Opens.coe_mk, Real.volume_Ioo] using
      Lp.integral_norm_le_mul_norm (W1p.gradient U)
  set K : ℝ := (ENNReal.ofReal (b - a) ^ (1 - 1 / p.toReal)).toReal * ‖W1p.gradient U‖
  have hae_le : ∀ᵐ t ∂volume.restrict (Ioo a b), ‖W1p.value U t‖ ≤ K := by
    filter_upwards [W1p.value_ae_eq_intervalIntegral_gradient_of_mem_w1p0Submodule u.2,
      ae_restrict_mem measurableSet_Ioo] with t ht ht_mem
    rw [ht, intervalIntegral.integral_of_le ht_mem.1.le, integral_Ioc_eq_integral_Ioo]
    have hsub : Ioo a t ⊆ Ioo a b := fun s hs ↦ ⟨hs.1, hs.2.trans ht_mem.2⟩
    exact (norm_integral_le_integral_norm _).trans
      ((setIntegral_mono_set hint_grad.norm (ae_of_all _ fun _ ↦ norm_nonneg _)
        hsub.eventuallySubset).trans hl1_le)
  rcases eq_or_ne p ∞ with rfl | hp_top
  · have hK_eq : K = (b - a) * ‖W1p.gradient U‖ := by simp [K, ENNReal.toReal_ofReal hba_pos.le]
    rw [hK_eq] at hae_le
    exact Lp.norm_top_le_of_ae_bound (mul_nonneg hba_pos.le (norm_nonneg _)) hae_le
  · have hmem : MemLp (W1p.value U) p (volume.restrict (Ioo a b)) := Lp.memLp (W1p.value U)
    have hbound := hmem.norm_toLp_le_measureReal_rpow_mul hp_top (by simp [Real.volume_Ioo]) hae_le
    rw [Lp.toLp_coeFn _ _] at hbound
    have hmeas_real : volume.real (Ioo a b) = b - a := by
      rw [measureReal_def, Real.volume_Ioo, ENNReal.toReal_ofReal hba_pos.le]
    have hK_real : (ENNReal.ofReal (b - a) ^ (1 - 1 / p.toReal)).toReal =
        (b - a) ^ (1 - 1 / p.toReal) := by
      rw [← ENNReal.toReal_rpow, ENNReal.toReal_ofReal hba_pos.le]
    have hprod : (b - a) ^ p.toReal⁻¹ * (b - a) ^ (1 - 1 / p.toReal) = b - a := by
      rw [← Real.rpow_add hba_pos, one_div, add_sub_cancel, Real.rpow_one]
    calc
      ‖W1p.value U‖ ≤ volume.real (Ioo a b) ^ p.toReal⁻¹ * K := hbound
      _ = ((b - a) ^ p.toReal⁻¹ * (b - a) ^ (1 - 1 / p.toReal)) * ‖W1p.gradient U‖ := by
        rw [hmeas_real]; dsimp [K]; rw [hK_real, mul_assoc]
      _ = (b - a) * ‖W1p.gradient U‖ := by rw [hprod]

/-- **1D Dirichlet Poincaré inequality (full `W^{1,p}` norm bound, `1 ≤ p ≤ ∞`)**:
`‖u‖ ≤ (b - a + 1) * ‖W1p.gradient u.1‖` for all `u ∈ W^{1,p}_0(a, b)` (`a < b`). -/
theorem norm_le_sub_add_one_mul_norm_gradient_Ioo (hab : a < b)
    (u : W1p0 volume ⟨Ioo a b, isOpen_Ioo⟩ p) :
    ‖u‖ ≤ (b - a + 1) * ‖W1p.gradient (u : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ p)‖ := by
  calc
    ‖u‖ = ‖(u : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ p)‖ := (norm_w1p0_coe u).symm
    _ ≤ ‖W1p.value (u : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ p)‖ +
          ‖W1p.gradient (u : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ p)‖ :=
      W1p.norm_le_norm_value_add_norm_gradient _
    _ ≤ (b - a) * ‖W1p.gradient (u : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ p)‖ +
          ‖W1p.gradient (u : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ p)‖ :=
      add_le_add_left (norm_value_le_sub_mul_norm_gradient_Ioo hab u) _
    _ = (b - a + 1) * ‖W1p.gradient (u : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ p)‖ := by ring

/-- **1D Dirichlet Poincaré inequality (Euclidean graph-norm bound for `2 ≤ p ≤ ∞`)**: for `a < b`,
`2 ≤ p`, and `u ∈ W^{1,p}_0(a, b)`,
`‖u‖ ≤ Real.sqrt ((b - a) ^ 2 + 1) * ‖W1p.gradient u.1‖`. -/
theorem norm_le_sqrt_mul_norm_gradient_Ioo (hab : a < b) (hp2 : 2 ≤ p)
    (u : W1p0 volume ⟨Ioo a b, isOpen_Ioo⟩ p) :
    ‖u‖ ≤ Real.sqrt ((b - a) ^ 2 + 1) *
      ‖W1p.gradient (u : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ p)‖ := by
  set U : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ p := (u : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ p)
  set J : Sobolev1JetLp volume ⟨Ioo a b, isOpen_Ioo⟩ p := U.1
  have hJU : ‖J‖ = ‖U‖ := (Submodule.norm_coe U).symm
  have hU_sq : ‖U‖ ^ 2 ≤ ‖W1p.value U‖ ^ 2 + ‖W1p.gradient U‖ ^ 2 := by
    rcases eq_or_ne p ∞ with rfl | hp_top
    · have hJ_le : ‖J‖ ≤ Real.sqrt (‖W1p.value U‖ ^ 2 + ‖W1p.gradient U‖ ^ 2) := by
        refine Lp.norm_top_le_of_ae_bound (Real.sqrt_nonneg _) ?_
        filter_upwards [W1p.norm_apply_sq_ae U, Lp.ae_norm_le_norm_top (W1p.value U),
          Lp.ae_norm_le_norm_top (W1p.gradient U)] with x hsq hv hg
        rw [← Real.sqrt_sq (norm_nonneg (J x)), hsq]
        exact Real.sqrt_le_sqrt (add_le_add (pow_le_pow_left₀ (norm_nonneg _) hv 2)
          (pow_le_pow_left₀ (norm_nonneg _) hg 2))
      rw [hJU] at hJ_le
      exact (pow_le_pow_left₀ (norm_nonneg U) hJ_le 2).trans_eq (Real.sq_sqrt (by positivity))
    · have hp_ge2 : (2 : ℝ) ≤ p.toReal := by simpa using ENNReal.toReal_mono hp_top hp2
      set r : ℝ≥0∞ := ENNReal.ofReal (p.toReal / 2)
      let _ : Fact (1 ≤ r) := ⟨ENNReal.one_le_ofReal.mpr (by linarith)⟩
      have hrmul : (2 : ℝ) * r.toReal = p.toReal := by
        rw [ENNReal.toReal_ofReal (by linarith)]; ring
      obtain ⟨hJ_mem, hJ_norm⟩ :=
        exists_memLp_norm_rpow (q := r) hp_top ENNReal.ofReal_ne_top zero_lt_two hrmul J
      obtain ⟨hv_mem, hv_norm⟩ :=
        exists_memLp_norm_rpow (q := r) hp_top ENNReal.ofReal_ne_top zero_lt_two hrmul (W1p.value U)
      obtain ⟨hg_mem, hg_norm⟩ :=
        exists_memLp_norm_rpow (q := r) hp_top ENNReal.ofReal_ne_top zero_lt_two hrmul
          (W1p.gradient U)
      have hle_r : ‖hJ_mem.toLp (fun x ↦ ‖J x‖ ^ (2 : ℝ))‖ ≤
          1 * ‖hv_mem.toLp (fun x ↦ ‖W1p.value U x‖ ^ (2 : ℝ))‖ +
            1 * ‖hg_mem.toLp (fun x ↦ ‖W1p.gradient U x‖ ^ (2 : ℝ))‖ := by
        refine Lp.norm_le_add_of_ae_norm_le zero_le_one zero_le_one ?_
        filter_upwards [hJ_mem.coeFn_toLp, hv_mem.coeFn_toLp, hg_mem.coeFn_toLp,
          W1p.norm_apply_sq_ae U] with x hJx hvx hgx hsq
        rw [hJx, hvx, hgx, one_mul, one_mul, Real.rpow_two, Real.rpow_two, Real.rpow_two,
          Real.norm_of_nonneg (sq_nonneg _), Real.norm_of_nonneg (sq_nonneg _),
          Real.norm_of_nonneg (sq_nonneg _), hsq]
      rw [hJ_norm, hv_norm, hg_norm, one_mul, one_mul, Real.rpow_two, Real.rpow_two,
        Real.rpow_two, hJU] at hle_r
      exact hle_r
  have hval_sq : ‖W1p.value U‖ ^ 2 ≤ (b - a) ^ 2 * ‖W1p.gradient U‖ ^ 2 :=
    (pow_le_pow_left₀ (norm_nonneg _) (norm_value_le_sub_mul_norm_gradient_Ioo hab u)
      2).trans_eq (mul_pow _ _ 2)
  have huU : ‖u‖ = ‖U‖ := (norm_w1p0_coe u).symm
  have hsq_bound : ‖u‖ ^ 2 ≤ ((b - a) ^ 2 + 1) * ‖W1p.gradient U‖ ^ 2 := by rw [huU]; linarith
  calc
    ‖u‖ = Real.sqrt (‖u‖ ^ 2) := (Real.sqrt_sq (norm_nonneg u)).symm
    _ ≤ Real.sqrt (((b - a) ^ 2 + 1) * ‖W1p.gradient U‖ ^ 2) := Real.sqrt_le_sqrt hsq_bound
    _ = Real.sqrt ((b - a) ^ 2 + 1) * ‖W1p.gradient U‖ := by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (norm_nonneg _)]

/-- Specialization of `W1p0.norm_le_sqrt_mul_norm_gradient_Ioo` to the Hilbert space
`W^{1,2}_0(a, b)`: `‖u‖ ≤ Real.sqrt ((b - a) ^ 2 + 1) * ‖W1p.gradient u.1‖`. -/
theorem norm_le_sqrt_mul_norm_gradient_Ioo_two (hab : a < b)
    (u : W1p0 volume ⟨Ioo a b, isOpen_Ioo⟩ 2) :
    ‖u‖ ≤ Real.sqrt ((b - a) ^ 2 + 1) *
      ‖W1p.gradient (u : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2)‖ :=
  norm_le_sqrt_mul_norm_gradient_Ioo hab le_rfl u

end TauCeti.W1p0

end Poincare

/-! ### `L¹` source functional on `W^{1,p}_0(a, b)` (`1 ≤ p ≤ ∞`) -/

section L1Source

namespace ContinuousMap

/-- Continuous linear map `C([a, b], ℝ) →L[ℝ] ℝ` integrating against `f ∈ L¹((a, b))`. -/
def intervalSourceL {a b : ℝ} (hab : a < b) (f : ℝ → ℝ) (hf : IntegrableOn f (Ioo a b) volume) :
    C(Icc a b, ℝ) →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun w ↦ ∫ x in Ioo a b, f x * w (projIcc a b hab.le x)
      map_add' := fun w₁ w₂ ↦ by
        have hf_int : Integrable f (volume.restrict (Ioo a b)) := hf
        have h₁ := hf_int.mul_bdd ((w₁.continuous.comp continuous_projIcc).aestronglyMeasurable)
          (ae_of_all _ fun x ↦ w₁.norm_coe_le_norm (projIcc a b hab.le x))
        have h₂ := hf_int.mul_bdd ((w₂.continuous.comp continuous_projIcc).aestronglyMeasurable)
          (ae_of_all _ fun x ↦ w₂.norm_coe_le_norm (projIcc a b hab.le x))
        simpa only [Function.comp_def, ContinuousMap.add_apply, mul_add] using integral_add h₁ h₂
      map_smul' := fun c w ↦ by
        simp only [ContinuousMap.smul_apply, smul_eq_mul, RingHom.id_apply]
        have hcongr : (fun x ↦ f x * (c * w (projIcc a b hab.le x))) =
            fun x ↦ c * (f x * w (projIcc a b hab.le x)) := funext fun _ ↦ by ring
        rw [hcongr, integral_const_mul] }
    (∫ x in Ioo a b, ‖f x‖)
    fun w ↦ by
      have hf_int : Integrable f (volume.restrict (Ioo a b)) := hf
      refine (norm_integral_le_of_norm_le (hf_int.norm.mul_const ‖w‖)
        (ae_of_all _ fun x ↦ ?_)).trans_eq (integral_mul_const ‖w‖ _)
      change ‖f x * w (projIcc a b hab.le x)‖ ≤ ‖f x‖ * ‖w‖
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (w.norm_coe_le_norm _) (norm_nonneg (f x))

/-- Unfolding identity for the underlying function of `ContinuousMap.intervalSourceL`. -/
theorem intervalSourceL_def {a b : ℝ} (hab : a < b) (f : ℝ → ℝ)
    (hf : IntegrableOn f (Ioo a b) volume) :
    ⇑(intervalSourceL hab f hf) = fun w ↦ ∫ x in Ioo a b, f x * w (projIcc a b hab.le x) := by rfl

/-- Pointwise evaluation of `ContinuousMap.intervalSourceL` on `w ∈ C([a, b], ℝ)`. -/
@[simp, grind =]
theorem intervalSourceL_apply {a b : ℝ} (hab : a < b) (f : ℝ → ℝ)
    (hf : IntegrableOn f (Ioo a b) volume) (w : C(Icc a b, ℝ)) :
    intervalSourceL hab f hf w = ∫ x in Ioo a b, f x * w (projIcc a b hab.le x) := by rfl

/-- Operator norm bound `‖ContinuousMap.intervalSourceL hab f hf‖ ≤ ∫ x in Ioo a b, ‖f x‖`. -/
theorem norm_intervalSourceL_le {a b : ℝ} (hab : a < b) (f : ℝ → ℝ)
    (hf : IntegrableOn f (Ioo a b) volume) :
    ‖intervalSourceL hab f hf‖ ≤ ∫ x in Ioo a b, ‖f x‖ :=
  LinearMap.mkContinuous_norm_le _ (integral_nonneg fun _ ↦ norm_nonneg _) _

end ContinuousMap

namespace TauCeti.W1p0

variable {a b : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- Continuous linear functional `v ↦ ∫ x in Ioo a b, f x * W1p.value v.1 x` on
`W^{1,p}_0(a, b)` induced by an integrable source `f ∈ L¹((a, b))` via the 1D continuous
representative embedding `W1p.intervalRepresentativeL`. -/
def l1SourceDual (hab : a < b) (f : ℝ → ℝ) (hf : IntegrableOn f (Ioo a b) volume) :
    StrongDual ℝ (W1p0 volume ⟨Ioo a b, isOpen_Ioo⟩ p) :=
  (ContinuousMap.intervalSourceL hab f hf).comp ((W1p.intervalRepresentativeL (p := p) hab).comp
    (w1p0Submodule volume ⟨Ioo a b, isOpen_Ioo⟩ p).toSubmodule.subtypeL)

/-- Unfolding identity for `W1p0.l1SourceDual`. -/
theorem l1SourceDual_def (hab : a < b) (f : ℝ → ℝ) (hf : IntegrableOn f (Ioo a b) volume) :
    l1SourceDual (p := p) hab f hf =
      (ContinuousMap.intervalSourceL hab f hf).comp ((W1p.intervalRepresentativeL (p := p) hab).comp
        (w1p0Submodule volume ⟨Ioo a b, isOpen_Ioo⟩ p).toSubmodule.subtypeL) := by rfl

-- Rewrite before simplification of the open-set coercion inside the Sobolev carrier.
@[simp↓, grind =]
theorem l1SourceDual_apply (hab : a < b) (f : ℝ → ℝ) (hf : IntegrableOn f (Ioo a b) volume)
    (v : W1p0 volume ⟨Ioo a b, isOpen_Ioo⟩ p) :
    l1SourceDual hab f hf v =
      ∫ x in Ioo a b, f x * W1p.value (v : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ p) x := by
  rw [l1SourceDual_def, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    Submodule.subtypeL_apply, ContinuousMap.intervalSourceL_apply]
  exact integral_congr_ae ((W1p.value_ae_eq_intervalRepresentativeL hab
    (v : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ p)).mono fun x hx ↦ congrArg (f x * ·) hx.symm)

/-- Dual operator norm estimate for `W1p0.l1SourceDual`:
`‖W1p0.l1SourceDual hab f hf‖ ≤ ‖W1p.intervalRepresentativeL hab‖ * ∫ x in Ioo a b, ‖f x‖`. -/
theorem norm_l1SourceDual_le (hab : a < b) (f : ℝ → ℝ)
    (hf : IntegrableOn f (Ioo a b) volume) :
    ‖l1SourceDual (p := p) hab f hf‖ ≤
      ‖W1p.intervalRepresentativeL (p := p) hab‖ * ∫ x in Ioo a b, ‖f x‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _
    (mul_nonneg (norm_nonneg _) (integral_nonneg fun _ ↦ norm_nonneg _)) fun v ↦ ?_
  rw [l1SourceDual_def, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    Submodule.subtypeL_apply]
  have hc0 : ‖ContinuousMap.intervalSourceL hab f hf‖ ≤ ∫ x in Ioo a b, ‖f x‖ :=
    ContinuousMap.norm_intervalSourceL_le hab f hf
  have hv_le : ‖W1p.intervalRepresentativeL (p := p) hab v.1‖ ≤
      ‖W1p.intervalRepresentativeL (p := p) hab‖ * ‖v‖ :=
    ((W1p.intervalRepresentativeL (p := p) hab).le_opNorm v.1).trans_eq
      (by rw [norm_w1p0_coe v])
  exact ((ContinuousMap.intervalSourceL hab f hf).le_opNorm _).trans
    ((mul_le_mul hc0 hv_le (norm_nonneg _) (integral_nonneg fun _ ↦ norm_nonneg _)).trans_eq
      (by ring))

end TauCeti.W1p0

end L1Source

/-! ### Abstract Leray–Lions Nemytskii and pseudomonotone engine -/

section AbstractLerayLions

variable {p : ℝ≥0∞} [Fact (1 ≤ p)]

private lemma conjExponent_props (hp1 : 1 < p) (hp_top : p ≠ ∞) :
    p.HolderConjugate p.conjExponent ∧ 1 < p.conjExponent ∧ p.conjExponent ≠ ∞ ∧
      (p.toReal - 1) * p.conjExponent.toReal = p.toReal := by
  have hpq : p.HolderConjugate p.conjExponent := ENNReal.HolderConjugate.conjExponent Fact.out
  have hq_ne_top : p.conjExponent ≠ ∞ := fun hq ↦
    hp1.ne' ((ENNReal.HolderConjugate.eq_top_iff_eq_one p.conjExponent p).mp hq)
  have hq_ne_one : p.conjExponent ≠ 1 := fun hq1 ↦
    hp_top ((ENNReal.HolderConjugate.eq_top_iff_eq_one p p.conjExponent).mpr hq1)
  have hq_gt_one : 1 < p.conjExponent := lt_of_le_of_ne hpq.symm.le hq_ne_one.symm
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans hp1).ne' hp_top
  have hq_pos : 0 < p.conjExponent.toReal :=
    ENNReal.toReal_pos (zero_lt_one.trans hq_gt_one).ne' hq_ne_top
  have hinv : p.toReal⁻¹ + p.conjExponent.toReal⁻¹ = 1 := by
    have h2 := congrArg ENNReal.toReal hpq.inv_add_inv_eq_one
    rwa [ENNReal.toReal_add (ENNReal.inv_ne_top.mpr (zero_lt_one.trans hp1).ne')
      (ENNReal.inv_ne_top.mpr (zero_lt_one.trans hq_gt_one).ne'),
      ENNReal.toReal_inv, ENNReal.toReal_inv, ENNReal.toReal_one] at h2
  have hmul : (p.toReal - 1) * p.conjExponent.toReal = p.toReal := by
    have hp_ne : p.toReal ≠ 0 := hp_pos.ne'
    have hq_ne : p.conjExponent.toReal ≠ 0 := hq_pos.ne'
    have hclear : p.conjExponent.toReal + p.toReal = p.toReal * p.conjExponent.toReal := by
      calc
        p.conjExponent.toReal + p.toReal
          = (p.toReal⁻¹ + p.conjExponent.toReal⁻¹) * (p.toReal * p.conjExponent.toReal) := by
            field_simp [hp_ne, hq_ne]
        _ = p.toReal * p.conjExponent.toReal := by rw [hinv, one_mul]
    linarith
  exact ⟨hpq, hq_gt_one, hq_ne_top, hmul⟩

private lemma exists_memLp_abs_rpow_conjExponent {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (hp1 : 1 < p) (hp_top : p ≠ ∞) (h : Lp ℝ p μ) :
    ∃ hmem : MemLp (fun x ↦ |h x| ^ (p.toReal - 1)) p.conjExponent μ,
      ‖hmem.toLp (fun x ↦ |h x| ^ (p.toReal - 1))‖ = ‖h‖ ^ (p.toReal - 1) := by
  obtain ⟨_, hq1, hq_top, hmul⟩ := conjExponent_props hp1 hp_top
  let _ : Fact (1 ≤ p.conjExponent) := ⟨hq1.le⟩
  have hp_gt1 : 1 < p.toReal := by
    simpa using (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hp_top).mpr hp1
  simpa only [Real.norm_eq_abs] using
    exists_memLp_norm_rpow (q := p.conjExponent) hp_top hq_top (sub_pos.mpr hp_gt1) hmul h

private lemma norm_mul_lpPairing_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {q : ℝ≥0∞} [Fact (1 ≤ q)] [q.HolderConjugate p] (F : Lp ℝ q μ) (G : Lp ℝ p μ) :
    ‖(ContinuousLinearMap.mul ℝ ℝ).lpPairing μ q p F G‖ ≤ ‖F‖ * ‖G‖ := by
  rw [ContinuousLinearMap.lpPairing_mul_eq_integral]
  have henorm : ‖∫ x, F x • G x ∂μ‖ₑ ≤ ‖F‖ₑ * ‖G‖ₑ := by
    simpa only [Lp.eNorm_def] using
      TauCeti.enorm_integral_smul_le (μ := μ) (p := q) (q := p) (a := F) (f := G)
  simpa only [smul_eq_mul, ENNReal.toReal_mul, toReal_eNorm] using
    ENNReal.toReal_mono (ENNReal.mul_ne_top eNorm_ne_top eNorm_ne_top) henorm

private lemma memLp_flux_abstract {α : Type*} [MeasurableSpace α] {ν : Measure α}
    [IsFiniteMeasure ν] (hp1 : 1 < p) (hp_top : p ≠ ∞) {flux : ℝ → ℝ → ℝ}
    (hcont : Continuous (Function.uncurry flux))
    (hgrowth : ∃ C₁ ≥ 0, ∀ r s : ℝ,
      |flux r s| ≤ C₁ * (|r| ^ (p.toReal - 1) + |s| ^ (p.toReal - 1) + 1))
    (v w : Lp ℝ p ν) : MemLp (fun x ↦ flux (v x) (w x)) p.conjExponent ν := by
  obtain ⟨_, hq1, _, _⟩ := conjExponent_props hp1 hp_top
  let _ : Fact (1 ≤ p.conjExponent) := ⟨hq1.le⟩
  rcases id hgrowth with ⟨C₁, hC₁₀, hC₁⟩
  obtain ⟨hv_mem, -⟩ := exists_memLp_abs_rpow_conjExponent hp1 hp_top v
  obtain ⟨hw_mem, -⟩ := exists_memLp_abs_rpow_conjExponent hp1 hp_top w
  have hdom : MemLp (fun x ↦ C₁ * (|v x| ^ (p.toReal - 1) + |w x| ^ (p.toReal - 1) + 1))
      p.conjExponent ν := ((hv_mem.add hw_mem).add (memLp_const 1)).const_mul C₁
  have hmeas := hcont.comp_aestronglyMeasurable
    ((Lp.aestronglyMeasurable v).prodMk (Lp.aestronglyMeasurable w))
  refine hdom.of_le_mul (c := 1) hmeas (ae_of_all _ fun x ↦ ?_)
  have hpos : 0 ≤ C₁ * (|v x| ^ (p.toReal - 1) + |w x| ^ (p.toReal - 1) + 1) :=
    mul_nonneg hC₁₀ (add_nonneg (add_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
      (Real.rpow_nonneg (abs_nonneg _) _)) zero_le_one)
  rw [one_mul, Real.norm_eq_abs, Real.norm_of_nonneg hpos]
  exact hC₁ (v x) (w x)

private def fluxLpAbstract {α : Type*} [MeasurableSpace α] {ν : Measure α} [IsFiniteMeasure ν]
    (hp1 : 1 < p) (hp_top : p ≠ ∞) {flux : ℝ → ℝ → ℝ}
    (hcont : Continuous (Function.uncurry flux))
    (hgrowth : ∃ C₁ ≥ 0, ∀ r s : ℝ,
      |flux r s| ≤ C₁ * (|r| ^ (p.toReal - 1) + |s| ^ (p.toReal - 1) + 1))
    (v w : Lp ℝ p ν) : Lp ℝ p.conjExponent ν :=
  (memLp_flux_abstract hp1 hp_top hcont hgrowth v w).toLp (fun x ↦ flux (v x) (w x))

private lemma coeFn_fluxLpAbstract {α : Type*} [MeasurableSpace α] {ν : Measure α}
    [IsFiniteMeasure ν] (hp1 : 1 < p) (hp_top : p ≠ ∞)
    {flux : ℝ → ℝ → ℝ} (hcont : Continuous (Function.uncurry flux))
    (hgrowth : ∃ C₁ ≥ 0, ∀ r s : ℝ,
      |flux r s| ≤ C₁ * (|r| ^ (p.toReal - 1) + |s| ^ (p.toReal - 1) + 1))
    (v w : Lp ℝ p ν) :
    fluxLpAbstract hp1 hp_top hcont hgrowth v w =ᵐ[ν] fun x ↦ flux (v x) (w x) :=
  (memLp_flux_abstract hp1 hp_top hcont hgrowth v w).coeFn_toLp

private lemma lpPairing_fluxLpAbstract_eq {α : Type*} [MeasurableSpace α] {ν : Measure α}
    [IsFiniteMeasure ν] [Fact (1 ≤ p.conjExponent)] [p.conjExponent.HolderConjugate p]
    (hp1 : 1 < p) (hp_top : p ≠ ∞) {flux : ℝ → ℝ → ℝ} (hcont : Continuous (Function.uncurry flux))
    (hgrowth : ∃ C₁ ≥ 0, ∀ r s : ℝ,
      |flux r s| ≤ C₁ * (|r| ^ (p.toReal - 1) + |s| ^ (p.toReal - 1) + 1))
    (v w z : Lp ℝ p ν) :
    (ContinuousLinearMap.mul ℝ ℝ).lpPairing ν p.conjExponent p
        (fluxLpAbstract hp1 hp_top hcont hgrowth v w) z = ∫ x, flux (v x) (w x) * z x ∂ν := by
  rw [ContinuousLinearMap.lpPairing_mul_eq_integral]
  exact integral_congr_ae ((coeFn_fluxLpAbstract hp1 hp_top hcont hgrowth v w).mono
    fun x hx ↦ congrArg (· * z x) hx)

private lemma integrable_flux_abstract_mul {α : Type*} [MeasurableSpace α] {ν : Measure α}
    [IsFiniteMeasure ν] (hp1 : 1 < p) (hp_top : p ≠ ∞) {flux : ℝ → ℝ → ℝ}
    (hcont : Continuous (Function.uncurry flux))
    (hgrowth : ∃ C₁ ≥ 0, ∀ r s : ℝ,
      |flux r s| ≤ C₁ * (|r| ^ (p.toReal - 1) + |s| ^ (p.toReal - 1) + 1))
    (v w z : Lp ℝ p ν) : Integrable (fun x ↦ flux (v x) (w x) * z x) ν := by
  let _ : p.conjExponent.HolderConjugate p :=
    (ENNReal.HolderConjugate.conjExponent (Fact.out : 1 ≤ p)).symm
  exact ((memLp_flux_abstract hp1 hp_top hcont hgrowth v w).integrable_mul (Lp.memLp z)).congr
    (ae_of_all _ fun _ ↦ rfl)

section AbstractSpace

variable {V : Type*} [SeminormedAddCommGroup V] [NormedSpace ℝ V]
  {α : Type*} [MeasurableSpace α] {ν : Measure α} [IsFiniteMeasure ν]

private def lerayLionsAbstract (hp1 : 1 < p) (hp_top : p ≠ ∞)
    (valL gradL : V →L[ℝ] Lp ℝ p ν) (flux : ℝ → ℝ → ℝ) (hcont : Continuous (Function.uncurry flux))
    (hgrowth : ∃ C₁ ≥ 0, ∀ r s : ℝ,
      |flux r s| ≤ C₁ * (|r| ^ (p.toReal - 1) + |s| ^ (p.toReal - 1) + 1))
    (u : V) : StrongDual ℝ V :=
  let hpq : p.conjExponent.HolderConjugate p :=
    (ENNReal.HolderConjugate.conjExponent (Fact.out : 1 ≤ p)).symm
  let _ : Fact (1 ≤ p.conjExponent) := ⟨hpq.le⟩
  (((ContinuousLinearMap.mul ℝ ℝ).lpPairing ν p.conjExponent p
      (fluxLpAbstract hp1 hp_top hcont hgrowth (valL u) (gradL u))).comp gradL)

private lemma lerayLionsAbstract_apply (hp1 : 1 < p) (hp_top : p ≠ ∞)
    (valL gradL : V →L[ℝ] Lp ℝ p ν) (flux : ℝ → ℝ → ℝ) (hcont : Continuous (Function.uncurry flux))
    (hgrowth : ∃ C₁ ≥ 0, ∀ r s : ℝ,
      |flux r s| ≤ C₁ * (|r| ^ (p.toReal - 1) + |s| ^ (p.toReal - 1) + 1)) (u v : V) :
    lerayLionsAbstract hp1 hp_top valL gradL flux hcont hgrowth u v =
      ∫ x, flux (valL u x) (gradL u x) * gradL v x ∂ν := by
  let hpq : p.conjExponent.HolderConjugate p :=
    (ENNReal.HolderConjugate.conjExponent (Fact.out : 1 ≤ p)).symm
  let _ : Fact (1 ≤ p.conjExponent) := ⟨hpq.le⟩
  rw [lerayLionsAbstract, ContinuousLinearMap.comp_apply]
  exact lpPairing_fluxLpAbstract_eq hp1 hp_top hcont hgrowth (valL u) (gradL u) (gradL v)

private lemma isBoundedDualOperator_lerayLionsAbstract (hp1 : 1 < p) (hp_top : p ≠ ∞)
    (valL gradL : V →L[ℝ] Lp ℝ p ν) (flux : ℝ → ℝ → ℝ) (hcont : Continuous (Function.uncurry flux))
    (hgrowth : ∃ C₁ ≥ 0, ∀ r s : ℝ,
      |flux r s| ≤ C₁ * (|r| ^ (p.toReal - 1) + |s| ^ (p.toReal - 1) + 1)) :
    NormedSpace.IsBoundedDualOperator
      (lerayLionsAbstract hp1 hp_top valL gradL flux hcont hgrowth) := by
  obtain ⟨hpq₀, hq1, _, _⟩ := conjExponent_props hp1 hp_top
  let _ : p.conjExponent.HolderConjugate p := hpq₀.symm
  let _ : Fact (1 ≤ p.conjExponent) := ⟨hq1.le⟩
  rcases id hgrowth with ⟨C₁, hC₁₀, hC₁⟩
  have hexp0 : 0 ≤ p.toReal - 1 :=
    (sub_pos.mpr ((ENNReal.toReal_lt_toReal ENNReal.one_ne_top hp_top).mpr hp1)).le
  set c_one : Lp ℝ p.conjExponent ν := Lp.const p.conjExponent ν 1
  refine NormedSpace.isBoundedDualOperator_iff_forall_radius.mpr fun R hR ↦ ?_
  set B : ℝ := (‖valL‖ * R) ^ (p.toReal - 1) + (‖gradL‖ * R) ^ (p.toReal - 1)
  refine ⟨C₁ * (B + ‖c_one‖) * ‖gradL‖, by positivity, fun u hu ↦ ?_⟩
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  rw [lerayLionsAbstract, ContinuousLinearMap.comp_apply]
  set Fu := fluxLpAbstract hp1 hp_top hcont hgrowth (valL u) (gradL u)
  have hpair_le : ‖(ContinuousLinearMap.mul ℝ ℝ).lpPairing ν p.conjExponent p Fu (gradL v)‖ ≤
      ‖Fu‖ * (‖gradL‖ * ‖v‖) :=
    (norm_mul_lpPairing_le Fu (gradL v)).trans
      (mul_le_mul_of_nonneg_left (gradL.le_opNorm v) (norm_nonneg Fu))
  obtain ⟨hv_mem, hv_norm⟩ := exists_memLp_abs_rpow_conjExponent hp1 hp_top (valL u)
  obtain ⟨hg_mem, hg_norm⟩ := exists_memLp_abs_rpow_conjExponent hp1 hp_top (gradL u)
  set Vq := hv_mem.toLp (fun x ↦ |valL u x| ^ (p.toReal - 1))
  set Gq := hg_mem.toLp (fun x ↦ |gradL u x| ^ (p.toReal - 1))
  have hsum_norm : ‖Vq + Gq‖ ≤ B := by
    have hvR := Real.rpow_le_rpow (norm_nonneg _)
      ((valL.le_opNorm u).trans (mul_le_mul_of_nonneg_left hu (norm_nonneg _))) hexp0
    have hgR := Real.rpow_le_rpow (norm_nonneg _)
      ((gradL.le_opNorm u).trans (mul_le_mul_of_nonneg_left hu (norm_nonneg _))) hexp0
    have htri := norm_add_le Vq Gq
    rw [hv_norm, hg_norm] at htri; dsimp [B]; linarith
  have hle_lp : ‖Fu‖ ≤ C₁ * ‖Vq + Gq‖ + C₁ * ‖c_one‖ := by
    refine Lp.norm_le_add_of_ae_norm_le hC₁₀ hC₁₀ ?_
    filter_upwards [coeFn_fluxLpAbstract hp1 hp_top hcont hgrowth (valL u) (gradL u),
      Lp.coeFn_add Vq Gq, hv_mem.coeFn_toLp, hg_mem.coeFn_toLp,
      Lp.coeFn_const p.conjExponent ν (1 : ℝ)] with x hfx hadd hvx hgx hcx
    dsimp only [Fu]
    rw [hfx, hadd, Pi.add_apply, hvx, hgx, hcx, Function.const_apply, norm_one, mul_one,
      Real.norm_eq_abs, Real.norm_of_nonneg (add_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
        (Real.rpow_nonneg (abs_nonneg _) _))]
    linarith [hC₁ (valL u x) (gradL u x)]
  have hflux_norm : ‖Fu‖ ≤ C₁ * (B + ‖c_one‖) := by
    nlinarith [mul_le_mul_of_nonneg_left hsum_norm hC₁₀]
  exact (hpair_le.trans (mul_le_mul_of_nonneg_right hflux_norm
    (mul_nonneg (norm_nonneg _) (norm_nonneg _)))).trans_eq (by ring)

private lemma tendsto_fluxLpAbstract_mixed [Fact (1 ≤ p.conjExponent)] (hp1 : 1 < p)
    (hp_top : p ≠ ∞) {K : Type*} [TopologicalSpace K] [CompactSpace K]
    (valL : V →L[ℝ] Lp ℝ p ν) (proj : α → K) (repL : V →L[ℝ] C(K, ℝ))
    (hrep_ae : ∀ u : V, valL u =ᵐ[ν] fun x ↦ repL u (proj x))
    {flux : ℝ → ℝ → ℝ} (hcont : Continuous (Function.uncurry flux))
    (hgrowth : ∃ C₁ ≥ 0, ∀ r s : ℝ,
      |flux r s| ≤ C₁ * (|r| ^ (p.toReal - 1) + |s| ^ (p.toReal - 1) + 1))
    {u : ℕ → V} {u₀ : V}
    (hu_weak : Tendsto (fun k ↦ toWeakSpace ℝ V (u k)) atTop (𝓝 (toWeakSpace ℝ V u₀)))
    (w : Lp ℝ p ν) :
    Tendsto (fun k ↦ fluxLpAbstract hp1 hp_top hcont hgrowth (valL (u k)) w) atTop
      (𝓝 (fluxLpAbstract hp1 hp_top hcont hgrowth (valL u₀) w)) := by
  obtain ⟨_, hq1, hq_top, _⟩ := conjExponent_props hp1 hp_top
  have hq0 : p.conjExponent ≠ 0 := (zero_lt_one.trans hq1).ne'
  have hq_pos : 0 < p.conjExponent.toReal := ENNReal.toReal_pos hq0 hq_top
  have hexp0 : 0 ≤ p.toReal - 1 :=
    (sub_pos.mpr ((ENNReal.toReal_lt_toReal ENNReal.one_ne_top hp_top).mpr hp1)).le
  rcases id hgrowth with ⟨C₁, hC₁₀, hC₁⟩
  obtain ⟨C_u, hC_u⟩ := isBounded_iff_forall_norm_le.mp hu_weak.isBounded_range_of_toWeakSpace
  set R_u : ℝ := max (max C_u ‖u₀‖) 0
  set M₀ : ℝ := ‖repL‖ * R_u
  have hrep_ptwise : ∀ t : K, Tendsto (fun k ↦ repL (u k) t) atTop (𝓝 (repL u₀ t)) := fun t ↦
    (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hu_weak)
      ((ContinuousMap.evalCLM ℝ t).comp repL)
  have hae_val : ∀ᵐ x ∂ν, Tendsto (fun k ↦ valL (u k) x) atTop (𝓝 (valL u₀ x)) ∧
      (∀ k : ℕ, |valL (u k) x| ≤ M₀) ∧ |valL u₀ x| ≤ M₀ := by
    filter_upwards [ae_all_iff.mpr (fun k ↦ hrep_ae (u k)), hrep_ae u₀] with x hkx h0x
    refine ⟨by simpa only [← hkx, ← h0x] using hrep_ptwise (proj x), fun k ↦ ?_, ?_⟩
    · rw [hkx k, ← Real.norm_eq_abs]
      exact ((repL (u k)).norm_coe_le_norm _).trans ((repL.le_opNorm (u k)).trans
        (mul_le_mul_of_nonneg_left ((hC_u (u k) (mem_range_self k)).trans
          ((le_max_left C_u ‖u₀‖).trans (le_max_left _ 0))) (norm_nonneg _)))
    · rw [h0x, ← Real.norm_eq_abs]
      exact ((repL u₀).norm_coe_le_norm _).trans ((repL.le_opNorm u₀).trans
        (mul_le_mul_of_nonneg_left ((le_max_right C_u ‖u₀‖).trans (le_max_left _ 0))
          (norm_nonneg _)))
  obtain ⟨hw_mem, -⟩ := exists_memLp_abs_rpow_conjExponent hp1 hp_top w
  have hdom_lp := ((hw_mem.add (memLp_const (M₀ ^ (p.toReal - 1) + 1))).const_mul C₁).const_mul 2
  set bound : α → ℝ := fun x ↦
    ‖2 * (C₁ * (|w x| ^ (p.toReal - 1) + (M₀ ^ (p.toReal - 1) + 1)))‖ ^ p.conjExponent.toReal
  set F := fun k ↦ fluxLpAbstract hp1 hp_top hcont hgrowth (valL (u k)) w
  set F₀ := fluxLpAbstract hp1 hp_top hcont hgrowth (valL u₀) w
  have hint_zero : Tendsto (fun k ↦ ∫ x, ‖(F k - F₀) x‖ ^ p.conjExponent.toReal ∂ν)
      atTop (𝓝 0) := by
    have hmeas_k : ∀ k : ℕ,
        AEStronglyMeasurable (fun x ↦ ‖(F k - F₀) x‖ ^ p.conjExponent.toReal) ν := fun k ↦
      (Real.continuous_rpow_const hq_pos.le).comp_aestronglyMeasurable
        (Lp.aestronglyMeasurable (F k - F₀)).norm
    have hdom_k : ∀ k : ℕ, ∀ᵐ x ∂ν,
        ‖‖(F k - F₀) x‖ ^ p.conjExponent.toReal‖ ≤ bound x := fun k ↦ by
      filter_upwards [Lp.coeFn_sub (F k) F₀,
        coeFn_fluxLpAbstract hp1 hp_top hcont hgrowth (valL (u k)) w,
        coeFn_fluxLpAbstract hp1 hp_top hcont hgrowth (valL u₀) w, hae_val]
        with x hsub hFk hF₀ hval
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
      refine Real.rpow_le_rpow (norm_nonneg _) ?_ hq_pos.le
      rw [hsub, Pi.sub_apply]; dsimp only [F, F₀]
      rw [hFk, hF₀, Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)]
      have hr₁ := Real.rpow_le_rpow (abs_nonneg _) (hval.2.1 k) hexp0
      have hr₂ := Real.rpow_le_rpow (abs_nonneg _) hval.2.2 hexp0
      have hs₁ : |valL (u k) x| ^ (p.toReal - 1) + |w x| ^ (p.toReal - 1) + 1 ≤
          |w x| ^ (p.toReal - 1) + (M₀ ^ (p.toReal - 1) + 1) := by linarith
      have hs₂ : |valL u₀ x| ^ (p.toReal - 1) + |w x| ^ (p.toReal - 1) + 1 ≤
          |w x| ^ (p.toReal - 1) + (M₀ ^ (p.toReal - 1) + 1) := by linarith
      linarith [(hC₁ (valL (u k) x) (w x)).trans (mul_le_mul_of_nonneg_left hs₁ hC₁₀),
        (hC₁ (valL u₀ x) (w x)).trans (mul_le_mul_of_nonneg_left hs₂ hC₁₀),
        abs_sub (flux (valL (u k) x) (w x)) (flux (valL u₀ x) (w x))]
    have hae_lim : ∀ᵐ x ∂ν,
        Tendsto (fun k ↦ ‖(F k - F₀) x‖ ^ p.conjExponent.toReal) atTop (𝓝 0) := by
      filter_upwards [ae_all_iff.mpr (fun k ↦ Lp.coeFn_sub (F k) F₀),
        ae_all_iff.mpr (fun k ↦ coeFn_fluxLpAbstract hp1 hp_top hcont hgrowth (valL (u k)) w),
        coeFn_fluxLpAbstract hp1 hp_top hcont hgrowth (valL u₀) w, hae_val]
        with x hsub hFk hF₀ hval
      have hflux_tend : Tendsto (fun k ↦ flux (valL (u k) x) (w x))
          atTop (𝓝 (flux (valL u₀ x) (w x))) :=
        (hcont.tendsto _).comp (hval.1.prodMk_nhds tendsto_const_nhds)
      have hnorm_tend : Tendsto (fun k ↦ ‖(F k - F₀) x‖) atTop (𝓝 0) :=
        (tendsto_iff_norm_sub_tendsto_zero.mp hflux_tend).congr fun k ↦ by
          rw [hsub k, Pi.sub_apply]; dsimp only [F, F₀]; rw [hFk k, hF₀]
      have hrpow_tend := ((Real.continuous_rpow_const hq_pos.le).tendsto 0).comp hnorm_tend
      rwa [Real.zero_rpow hq_pos.ne'] at hrpow_tend
    simpa only [integral_zero] using tendsto_integral_of_dominated_convergence bound hmeas_k
      (hdom_lp.integrable_norm_rpow hq0 hq_top) hdom_k hae_lim
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hrpow_inv := ((Real.continuous_rpow_const (inv_nonneg.mpr hq_pos.le)).tendsto 0).comp
    hint_zero
  rw [Real.zero_rpow (inv_ne_zero hq_pos.ne')] at hrpow_inv
  refine hrpow_inv.congr fun k ↦ ?_
  dsimp only [Function.comp_apply]
  rw [Lp.integral_norm_rpow_eq_norm_rpow hq0 hq_top (F k - F₀),
    ← Real.rpow_mul (norm_nonneg _), mul_inv_cancel₀ hq_pos.ne', Real.rpow_one]

private lemma tendsto_integral_flux_abstract_sub_zero (hp1 : 1 < p) (hp_top : p ≠ ∞)
    {K : Type*} [TopologicalSpace K] [CompactSpace K] (valL gradL : V →L[ℝ] Lp ℝ p ν)
    (proj : α → K) (repL : V →L[ℝ] C(K, ℝ))
    (hrep_ae : ∀ u : V, valL u =ᵐ[ν] fun x ↦ repL u (proj x))
    {flux : ℝ → ℝ → ℝ} (hcont : Continuous (Function.uncurry flux))
    (hgrowth : ∃ C₁ ≥ 0, ∀ r s : ℝ,
      |flux r s| ≤ C₁ * (|r| ^ (p.toReal - 1) + |s| ^ (p.toReal - 1) + 1))
    {u : ℕ → V} {u₀ : V}
    (hu_weak : Tendsto (fun k ↦ toWeakSpace ℝ V (u k)) atTop (𝓝 (toWeakSpace ℝ V u₀)))
    (w : Lp ℝ p ν) :
    Tendsto (fun k ↦ ∫ x, flux (valL (u k) x) (w x) * gradL (u k - u₀) x ∂ν) atTop (𝓝 0) := by
  obtain ⟨hpq₀, hq1, _, _⟩ := conjExponent_props hp1 hp_top
  let _ : p.conjExponent.HolderConjugate p := hpq₀.symm
  let _ : Fact (1 ≤ p.conjExponent) := ⟨hq1.le⟩
  obtain ⟨C_u, hC_u⟩ := isBounded_iff_forall_norm_le.mp hu_weak.isBounded_range_of_toWeakSpace
  set R_diff : ℝ := ‖gradL‖ * (max C_u 0 + ‖u₀‖)
  have hgrad_diff_le : ∀ k : ℕ, ‖gradL (u k - u₀)‖ ≤ R_diff := fun k ↦
    (gradL.le_opNorm (u k - u₀)).trans (mul_le_mul_of_nonneg_left
      ((norm_sub_le _ _).trans (add_le_add
        ((hC_u (u k) (mem_range_self k)).trans (le_max_left C_u 0)) le_rfl)) (norm_nonneg _))
  set F_k := fun k ↦ fluxLpAbstract hp1 hp_top hcont hgrowth (valL (u k)) w
  set F_0 := fluxLpAbstract hp1 hp_top hcont hgrowth (valL u₀) w
  have hF_conv :=
    tendsto_fluxLpAbstract_mixed hp1 hp_top valL proj repL hrep_ae hcont hgrowth hu_weak w
  let P := (ContinuousLinearMap.mul ℝ ℝ).lpPairing ν p.conjExponent p
  let L₀ : StrongDual ℝ V := (P F_0).comp gradL
  have hL₀_zero : Tendsto (fun k ↦ L₀ (u k - u₀)) atTop (𝓝 0) := by
    have heval := (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hu_weak) L₀
    simpa [map_sub, sub_self] using heval.sub_const (L₀ u₀)
  have hdiff_zero : Tendsto (fun k ↦ P (F_k k - F_0) (gradL (u k - u₀))) atTop (𝓝 0) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hnorm_F := (tendsto_iff_norm_sub_tendsto_zero.mp hF_conv).mul_const R_diff
    rw [zero_mul] at hnorm_F
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hnorm_F
    rw [sub_zero]
    exact (norm_mul_lpPairing_le _ _).trans
      (mul_le_mul_of_nonneg_left (hgrad_diff_le k) (norm_nonneg _))
  have hsum_zero : Tendsto (fun k ↦ P (F_k k - F_0) (gradL (u k - u₀)) + L₀ (u k - u₀))
      atTop (𝓝 0) := by simpa using hdiff_zero.add hL₀_zero
  refine hsum_zero.congr fun k ↦ ?_
  dsimp only [L₀, ContinuousLinearMap.comp_apply]
  rw [map_sub, FunLike.coe_sub, Pi.sub_apply, sub_add_cancel]
  exact lpPairing_fluxLpAbstract_eq hp1 hp_top hcont hgrowth (valL (u k)) w (gradL (u k - u₀))

private lemma tendsto_integral_flux_abstract_line_zero (hp1 : 1 < p) (hp_top : p ≠ ∞)
    (valL gradL : V →L[ℝ] Lp ℝ p ν) (flux : ℝ → ℝ → ℝ) (hcont : Continuous (Function.uncurry flux))
    (hgrowth : ∃ C₁ ≥ 0, ∀ r s : ℝ,
      |flux r s| ≤ C₁ * (|r| ^ (p.toReal - 1) + |s| ^ (p.toReal - 1) + 1)) (u₀ y : V) :
    Tendsto
      (fun m : ℕ ↦ ∫ x, flux (valL u₀ x) (gradL (u₀ - (1 / ((m : ℝ) + 1)) • y) x) * gradL y x ∂ν)
      atTop (𝓝 (lerayLionsAbstract hp1 hp_top valL gradL flux hcont hgrowth u₀ y)) := by
  obtain ⟨hpq₀, hq1, _, _⟩ := conjExponent_props hp1 hp_top
  let _ : p.conjExponent.HolderConjugate p := hpq₀.symm
  let _ : Fact (1 ≤ p.conjExponent) := ⟨hq1.le⟩
  have hexp0 : 0 ≤ p.toReal - 1 :=
    (sub_pos.mpr ((ENNReal.toReal_lt_toReal ENNReal.one_ne_top hp_top).mpr hp1)).le
  rcases id hgrowth with ⟨C₁, hC₁₀, hC₁⟩
  let tm : ℕ → ℝ := fun m ↦ 1 / ((m : ℝ) + 1)
  have htm_tend : Tendsto tm atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  rw [lerayLionsAbstract_apply]
  obtain ⟨hv_mem, -⟩ := exists_memLp_abs_rpow_conjExponent hp1 hp_top (valL u₀)
  obtain ⟨hu₀g_mem, -⟩ := exists_memLp_abs_rpow_conjExponent hp1 hp_top (gradL u₀)
  obtain ⟨hyg_mem, -⟩ := exists_memLp_abs_rpow_conjExponent hp1 hp_top (gradL y)
  set sc : ℝ := 2 ^ (p.toReal - 1)
  have hsc_pos : 0 < sc := Real.rpow_pos_of_pos zero_lt_two _
  have hdom_q : MemLp
      (fun x ↦ C₁ * (|valL u₀ x| ^ (p.toReal - 1) +
        (sc * |gradL u₀ x| ^ (p.toReal - 1) + sc * |gradL y x| ^ (p.toReal - 1)) + 1))
      p.conjExponent ν :=
    ((hv_mem.add ((hu₀g_mem.const_mul sc).add (hyg_mem.const_mul sc))).add
      (memLp_const 1)).const_mul C₁
  set dom : α → ℝ := fun x ↦
    C₁ * (|valL u₀ x| ^ (p.toReal - 1) +
      (sc * |gradL u₀ x| ^ (p.toReal - 1) + sc * |gradL y x| ^ (p.toReal - 1)) + 1) * |gradL y x|
  have hdom_int : Integrable dom ν :=
    (hdom_q.integrable_mul (Lp.memLp (gradL y)).norm).congr (ae_of_all _ fun x ↦ by
      change _ * ‖gradL y x‖ = dom x; rw [Real.norm_eq_abs])
  have hmeas_m : ∀ m : ℕ, AEStronglyMeasurable
      (fun x ↦ flux (valL u₀ x) (gradL (u₀ - tm m • y) x) * gradL y x) ν := fun m ↦
    (hcont.comp_aestronglyMeasurable ((Lp.aestronglyMeasurable (valL u₀)).prodMk
      (Lp.aestronglyMeasurable (gradL (u₀ - tm m • y))))).mul (Lp.aestronglyMeasurable (gradL y))
  have hwt_ae : ∀ m : ℕ, gradL (u₀ - tm m • y) =ᵐ[ν]
      fun x ↦ gradL u₀ x - tm m * gradL y x := fun m ↦ by
    have heq : gradL (u₀ - tm m • y) = gradL u₀ - tm m • gradL y := by simp [map_sub, map_smul]
    filter_upwards [heq ▸ Lp.coeFn_sub (gradL u₀) (tm m • gradL y),
      Lp.coeFn_smul (tm m) (gradL y)] with x hsub hsmul
    rw [hsub, Pi.sub_apply, hsmul, Pi.smul_apply, smul_eq_mul]
  have hbound_m : ∀ m : ℕ, ∀ᵐ x ∂ν,
      ‖flux (valL u₀ x) (gradL (u₀ - tm m • y) x) * gradL y x‖ ≤ dom x := fun m ↦ by
    filter_upwards [hwt_ae m] with x hwx
    rw [Real.norm_eq_abs, abs_mul, hwx]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    have htm_le : |tm m| ≤ 1 := by
      dsimp [tm]; rw [abs_of_pos (by positivity)]
      exact div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) m]) (by positivity)
    have hs_le : |gradL u₀ x - tm m * gradL y x| ≤ 2 * max |gradL u₀ x| |gradL y x| := by
      have h1 : |gradL u₀ x - tm m * gradL y x| ≤ |gradL u₀ x| + |tm m| * |gradL y x| := by
        simpa [abs_mul] using abs_sub (gradL u₀ x) (tm m * gradL y x)
      have h2 := mul_le_of_le_one_left (abs_nonneg (gradL y x)) htm_le
      linarith [le_max_left |gradL u₀ x| |gradL y x|, le_max_right |gradL u₀ x| |gradL y x|]
    have hrpow_s : |gradL u₀ x - tm m * gradL y x| ^ (p.toReal - 1) ≤
        sc * |gradL u₀ x| ^ (p.toReal - 1) + sc * |gradL y x| ^ (p.toReal - 1) := by
      have hmul_max := (Real.rpow_le_rpow (abs_nonneg _) hs_le hexp0).trans_eq
        (Real.mul_rpow zero_le_two (le_max_of_le_left (abs_nonneg _)))
      have hmax_add : (max |gradL u₀ x| |gradL y x|) ^ (p.toReal - 1) ≤
          |gradL u₀ x| ^ (p.toReal - 1) + |gradL y x| ^ (p.toReal - 1) := by
        rcases max_cases |gradL u₀ x| |gradL y x| with ⟨hm, _⟩ | ⟨hm, _⟩ <;> rw [hm]
        · exact le_add_of_nonneg_right (Real.rpow_nonneg (abs_nonneg _) _)
        · exact le_add_of_nonneg_left (Real.rpow_nonneg (abs_nonneg _) _)
      exact (hmul_max.trans (mul_le_mul_of_nonneg_left hmax_add hsc_pos.le)).trans_eq (by ring)
    exact (hC₁ (valL u₀ x) (gradL u₀ x - tm m * gradL y x)).trans
      (mul_le_mul_of_nonneg_left (by linarith) hC₁₀)
  have hae_m : ∀ᵐ x ∂ν,
      Tendsto (fun m ↦ flux (valL u₀ x) (gradL (u₀ - tm m • y) x) * gradL y x)
        atTop (𝓝 (flux (valL u₀ x) (gradL u₀ x) * gradL y x)) := by
    filter_upwards [ae_all_iff.mpr hwt_ae] with x hwx
    have hs_tend := (tendsto_const_nhds (x := gradL u₀ x)).sub (htm_tend.mul_const (gradL y x))
    rw [zero_mul, sub_zero] at hs_tend
    have hfl_tend : Tendsto
        (fun m ↦ (Function.uncurry flux) (valL u₀ x, gradL u₀ x - tm m * gradL y x) * gradL y x)
        atTop (𝓝 (flux (valL u₀ x) (gradL u₀ x) * gradL y x)) :=
      ((hcont.tendsto _).comp (tendsto_const_nhds.prodMk_nhds hs_tend)).mul_const _
    exact hfl_tend.congr fun m ↦ by change flux _ _ * _ = _; rw [hwx m]
  exact tendsto_integral_of_dominated_convergence dom hmeas_m hdom_int hbound_m hae_m

private lemma isPseudomonotoneOperator_lerayLionsAbstract (hp1 : 1 < p) (hp_top : p ≠ ∞)
    {K : Type*} [TopologicalSpace K] [CompactSpace K] (valL gradL : V →L[ℝ] Lp ℝ p ν)
    (proj : α → K) (repL : V →L[ℝ] C(K, ℝ))
    (hrep_ae : ∀ u : V, valL u =ᵐ[ν] fun x ↦ repL u (proj x))
    (flux : ℝ → ℝ → ℝ) (hcont : Continuous (Function.uncurry flux))
    (hgrowth : ∃ C₁ ≥ 0, ∀ r s : ℝ,
      |flux r s| ≤ C₁ * (|r| ^ (p.toReal - 1) + |s| ^ (p.toReal - 1) + 1))
    (hmono : ∀ r s₁ s₂ : ℝ, 0 ≤ (flux r s₁ - flux r s₂) * (s₁ - s₂)) :
    NormedSpace.IsPseudomonotoneOperator
      (lerayLionsAbstract hp1 hp_top valL gradL flux hcont hgrowth) := by
  set A := lerayLionsAbstract hp1 hp_top valL gradL flux hcont hgrowth
  obtain ⟨hpq₀, hq1, _, _⟩ := conjExponent_props hp1 hp_top
  let _ : p.conjExponent.HolderConjugate p := hpq₀.symm
  let _ : Fact (1 ≤ p.conjExponent) := ⟨hq1.le⟩
  refine NormedSpace.isPseudomonotoneOperator_iff_forall_pos.mpr
    ⟨isBoundedDualOperator_lerayLionsAbstract hp1 hp_top valL gradL flux hcont hgrowth,
      fun u u₀ hu_weak hlim v ε hε ↦ ?_⟩
  have hmixed_zero := tendsto_integral_flux_abstract_sub_zero hp1 hp_top valL gradL proj repL
    hrep_ae hcont hgrowth hu_weak
  have hpair_zero : Tendsto (fun k ↦ A (u k) (u k - u₀)) atTop (𝓝 0) := by
    refine tendsto_order.mpr ⟨fun c hc ↦ ?_, hlim⟩
    filter_upwards [(tendsto_order.mp (hmixed_zero (gradL u₀))).1 c hc] with k hk
    refine hk.trans_le ?_
    rw [lerayLionsAbstract_apply]
    have hsub_eq : gradL (u k - u₀) = gradL (u k) - gradL u₀ := map_sub gradL (u k) u₀
    refine integral_mono_ae
      (integrable_flux_abstract_mul hp1 hp_top hcont hgrowth (valL (u k)) (gradL u₀) _)
      (integrable_flux_abstract_mul hp1 hp_top hcont hgrowth (valL (u k)) (gradL (u k)) _) ?_
    filter_upwards [hsub_eq ▸ Lp.coeFn_sub (gradL (u k)) (gradL u₀)] with x hx
    rw [hx, Pi.sub_apply]
    linarith [hmono (valL (u k) x) (gradL (u k) x) (gradL u₀ x),
      sub_mul (flux (valL (u k) x) (gradL (u k) x)) (flux (valL (u k) x) (gradL u₀ x))
        (gradL (u k) x - gradL u₀ x)]
  set y := u₀ - v
  have hstep : ∀ t : ℝ, 0 < t → ∀ δ : ℝ, 0 < δ → ∀ᶠ k in atTop,
      (∫ x, flux (valL u₀ x) (gradL (u₀ - t • y) x) * gradL y x ∂ν) - δ < A (u k) y := by
    intro t ht δ hδ
    set wt := gradL (u₀ - t • y)
    let eval_y : Lp ℝ p.conjExponent ν →L[ℝ] ℝ :=
      ((ContinuousLinearMap.mul ℝ ℝ).lpPairing ν p.conjExponent p).flip (gradL y)
    have hy_conv : Tendsto (fun k ↦ ∫ x, flux (valL (u k) x) (wt x) * gradL y x ∂ν) atTop
        (𝓝 (∫ x, flux (valL u₀ x) (wt x) * gradL y x ∂ν)) := by
      have h1 := (eval_y.continuous.tendsto
        (fluxLpAbstract hp1 hp_top hcont hgrowth (valL u₀) wt)).comp
        (tendsto_fluxLpAbstract_mixed hp1 hp_top valL proj repL hrep_ae hcont hgrowth hu_weak wt)
      have heq_0 : eval_y (fluxLpAbstract hp1 hp_top hcont hgrowth (valL u₀) wt) =
          ∫ x, flux (valL u₀ x) (wt x) * gradL y x ∂ν := by
        simpa only [eval_y, ContinuousLinearMap.flip_apply] using
          lpPairing_fluxLpAbstract_eq hp1 hp_top hcont hgrowth (valL u₀) wt (gradL y)
      rw [← heq_0]
      exact h1.congr fun k ↦ by
        simpa only [Function.comp_apply, eval_y, ContinuousLinearMap.flip_apply] using
          lpPairing_fluxLpAbstract_eq hp1 hp_top hcont hgrowth (valL (u k)) wt (gradL y)
    set I₀ : ℝ := ∫ x, flux (valL u₀ x) (wt x) * gradL y x ∂ν
    have htd3 : 0 < t * δ / 3 := div_pos (mul_pos ht hδ) (by norm_num)
    filter_upwards [(tendsto_order.mp (hmixed_zero wt)).1 (-(t * δ / 3)) (neg_neg_of_pos htd3),
      (tendsto_order.mp hy_conv).1 (I₀ - δ / 3) (by linarith),
      (tendsto_order.mp hpair_zero).2 (t * δ / 3) htd3] with k hm_k hy_k hp_k
    have hint_d₁ := integrable_flux_abstract_mul hp1 hp_top hcont hgrowth (valL (u k)) wt
      (gradL (u k - u₀))
    have hint_d₂ := (integrable_flux_abstract_mul hp1 hp_top hcont hgrowth (valL (u k)) wt
      (gradL y)).const_mul t
    have hint_r₁ := integrable_flux_abstract_mul hp1 hp_top hcont hgrowth (valL (u k))
      (gradL (u k)) (gradL (u k - u₀))
    have hint_r₂ := (integrable_flux_abstract_mul hp1 hp_top hcont hgrowth (valL (u k))
      (gradL (u k)) (gradL y)).const_mul t
    have hmono_int :
        (∫ x, flux (valL (u k) x) (wt x) * gradL (u k - u₀) x ∂ν) +
          t * (∫ x, flux (valL (u k) x) (wt x) * gradL y x ∂ν) ≤
          A (u k) (u k - u₀) + t * A (u k) y := by
      rw [lerayLionsAbstract_apply, lerayLionsAbstract_apply, ← integral_const_mul,
        ← integral_const_mul, ← integral_add hint_d₁ hint_d₂, ← integral_add hint_r₁ hint_r₂]
      have hwt_eq : wt = gradL u₀ - t • gradL y := by simp [wt, map_sub, map_smul]
      have hsub_u : gradL (u k - u₀) = gradL (u k) - gradL u₀ := map_sub gradL (u k) u₀
      refine integral_mono_ae (hint_d₁.add hint_d₂) (hint_r₁.add hint_r₂) ?_
      filter_upwards [hwt_eq ▸ Lp.coeFn_sub (gradL u₀) (t • gradL y), Lp.coeFn_smul t (gradL y),
        hsub_u ▸ Lp.coeFn_sub (gradL (u k)) (gradL u₀)] with x hwx htx hsx
      rw [hwx, Pi.sub_apply, htx, Pi.smul_apply, smul_eq_mul, hsx, Pi.sub_apply]
      have hm := hmono (valL (u k) x) (gradL (u k) x) (gradL u₀ x - t * gradL y x)
      have hexpand : (flux (valL (u k) x) (gradL (u k) x) -
          flux (valL (u k) x) (gradL u₀ x - t * gradL y x)) *
          (gradL (u k) x - (gradL u₀ x - t * gradL y x)) =
          (flux (valL (u k) x) (gradL (u k) x) * (gradL (u k) x - gradL u₀ x) +
            t * (flux (valL (u k) x) (gradL (u k) x) * gradL y x)) -
          (flux (valL (u k) x) (gradL u₀ x - t * gradL y x) * (gradL (u k) x - gradL u₀ x) +
            t * (flux (valL (u k) x) (gradL u₀ x - t * gradL y x) * gradL y x)) := by ring
      linarith
    have hty := mul_lt_mul_of_pos_left hy_k ht
    exact lt_of_mul_lt_mul_left (by linarith : t * (I₀ - δ) < t * A (u k) y) ht.le
  have hhemi_lim :=
    tendsto_integral_flux_abstract_line_zero hp1 hp_top valL gradL flux hcont hgrowth u₀ y
  obtain ⟨m₀, hm₀⟩ := ((tendsto_order.mp hhemi_lim).1 (A u₀ y - ε / 3) (by linarith)).exists
  filter_upwards [hstep (1 / ((m₀ : ℝ) + 1)) (by positivity) (ε / 3) (by linarith),
    (tendsto_order.mp hpair_zero).1 (-(ε / 3)) (by linarith)] with k hk₁ hk₂
  have hsplit : u k - v = (u k - u₀) + y := by simp [y]
  rw [hsplit, map_add]; linarith

end AbstractSpace

end AbstractLerayLions

/-! ### One-dimensional Sobolev Leray–Lions operator (`1 < p < ∞`) -/

section LerayLions

namespace TauCeti.W1p0

variable {a b : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]

private lemma memLp_flux_interval (hab : a < b) (hp1 : 1 < p) (hp_top : p ≠ ∞)
    {flux : ℝ → ℝ → ℝ} (hcont : Continuous (Function.uncurry flux))
    (hgrowth : ∃ C₁ ≥ 0, ∀ r s : ℝ,
      |flux r s| ≤ C₁ * (|r| ^ (p.toReal - 1) + |s| ^ (p.toReal - 1) + 1))
    (u : W1p0 volume ⟨Ioo a b, isOpen_Ioo⟩ p) :
    MemLp (fun x ↦ flux (W1p0.valueL u x) (W1p0.gradientL u x)) p.conjExponent
      (volume.restrict ((⟨Ioo a b, isOpen_Ioo⟩ : Opens ℝ) : Set ℝ)) := by
  obtain ⟨_, hq1, _, _⟩ := conjExponent_props hp1 hp_top
  let _ : Fact (1 ≤ p.conjExponent) := ⟨hq1.le⟩
  rcases id hgrowth with ⟨C₁, hC₁₀, hC₁⟩
  have hexp0 : 0 ≤ p.toReal - 1 :=
    (sub_pos.mpr ((ENNReal.toReal_lt_toReal ENNReal.one_ne_top hp_top).mpr hp1)).le
  set M_u : ℝ := ‖W1p.intervalRepresentativeL (p := p) hab u.1‖
  obtain ⟨hw_mem, -⟩ := exists_memLp_abs_rpow_conjExponent hp1 hp_top (W1p0.gradientL u)
  have hdom : MemLp (fun x ↦ C₁ * (|W1p0.gradientL u x| ^ (p.toReal - 1) +
      (M_u ^ (p.toReal - 1) + 1))) p.conjExponent
      (volume.restrict ((⟨Ioo a b, isOpen_Ioo⟩ : Opens ℝ) : Set ℝ)) :=
    (hw_mem.add (memLp_const (M_u ^ (p.toReal - 1) + 1))).const_mul C₁
  have hmeas := hcont.comp_aestronglyMeasurable ((Lp.aestronglyMeasurable (W1p0.valueL u)).prodMk
    (Lp.aestronglyMeasurable (W1p0.gradientL u)))
  refine hdom.of_le_mul (c := 1) hmeas ?_
  filter_upwards [W1p.value_ae_eq_intervalRepresentativeL hab u.1] with x hx
  have hpos : 0 ≤ C₁ * (|W1p0.gradientL u x| ^ (p.toReal - 1) + (M_u ^ (p.toReal - 1) + 1)) :=
    mul_nonneg hC₁₀ (add_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
      (add_nonneg (Real.rpow_nonneg (norm_nonneg _) _) zero_le_one))
  rw [one_mul, Real.norm_eq_abs, Real.norm_of_nonneg hpos]
  have hv_le : |W1p0.valueL u x| ≤ M_u := by
    rw [W1p0.valueL_apply, hx, ← Real.norm_eq_abs]
    exact (W1p.intervalRepresentativeL (p := p) hab u.1).norm_coe_le_norm _
  have hrpow_le := Real.rpow_le_rpow (abs_nonneg _) hv_le hexp0
  have hsum : |W1p0.valueL u x| ^ (p.toReal - 1) + |W1p0.gradientL u x| ^ (p.toReal - 1) + 1 ≤
      |W1p0.gradientL u x| ^ (p.toReal - 1) + (M_u ^ (p.toReal - 1) + 1) := by linarith
  exact (hC₁ (W1p0.valueL u x) (W1p0.gradientL u x)).trans
    (mul_le_mul_of_nonneg_left hsum hC₁₀)

/-- Nemytskii `L^{p'}((a, b))` flux density `x ↦ flux(u(x), u'(x))` associated to
`u ∈ W^{1,p}_0(a, b)` (`1 < p < ∞`) under `(p - 1)`-power growth. -/
def lerayLionsFluxLp (hab : a < b) (hp1 : 1 < p) (hp_top : p ≠ ∞) (flux : ℝ → ℝ → ℝ)
    (hcont : Continuous (Function.uncurry flux))
    (hgrowth : ∃ C₁ ≥ 0, ∀ r s : ℝ,
      |flux r s| ≤ C₁ * (|r| ^ (p.toReal - 1) + |s| ^ (p.toReal - 1) + 1))
    (u : W1p0 volume ⟨Ioo a b, isOpen_Ioo⟩ p) :
    Lp ℝ p.conjExponent (volume.restrict ((⟨Ioo a b, isOpen_Ioo⟩ : Opens ℝ) : Set ℝ)) :=
  (memLp_flux_interval hab hp1 hp_top hcont hgrowth u).toLp
    (fun x ↦ flux (W1p0.valueL u x) (W1p0.gradientL u x))

/-- Almost-everywhere evaluation of `W1p0.lerayLionsFluxLp` on `(a, b)`. -/
theorem coeFn_lerayLionsFluxLp (hab : a < b) (hp1 : 1 < p) (hp_top : p ≠ ∞) (flux : ℝ → ℝ → ℝ)
    (hcont : Continuous (Function.uncurry flux))
    (hgrowth : ∃ C₁ ≥ 0, ∀ r s : ℝ,
      |flux r s| ≤ C₁ * (|r| ^ (p.toReal - 1) + |s| ^ (p.toReal - 1) + 1))
    (u : W1p0 volume ⟨Ioo a b, isOpen_Ioo⟩ p) :
    ⇑(lerayLionsFluxLp hab hp1 hp_top flux hcont hgrowth u)
      =ᵐ[volume.restrict ((⟨Ioo a b, isOpen_Ioo⟩ : Opens ℝ) : Set ℝ)]
      fun x ↦ flux (W1p.value (u : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ p) x)
        (W1p.gradient (u : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ p) x) :=
  ((memLp_flux_interval hab hp1 hp_top hcont hgrowth u).coeFn_toLp).trans
    (ae_of_all _ fun x ↦ by dsimp only; rw [W1p0.valueL_apply, W1p0.gradientL_apply])

/-- **One-dimensional Sobolev Leray–Lions operator**: for `a < b`, `1 < p < ∞`, and a continuous
flux `flux : ℝ → ℝ → ℝ` satisfying the `(p - 1)`-power growth bound
`|flux r s| ≤ C₁ * (|r|^(p-1) + |s|^(p-1) + 1)`, `W1p0.lerayLionsOperator` maps each
`u ∈ W^{1,p}_0(a, b)` to the continuous linear functional
`v ↦ ∫ x in Ioo a b, flux (W1p.value u.1 x) (W1p.gradient u.1 x) * W1p.gradient v.1 x`. -/
def lerayLionsOperator (hab : a < b) (hp1 : 1 < p) (hp_top : p ≠ ∞)
    (flux : ℝ → ℝ → ℝ) (hcont : Continuous (Function.uncurry flux))
    (hgrowth : ∃ C₁ ≥ 0, ∀ r s : ℝ,
      |flux r s| ≤ C₁ * (|r| ^ (p.toReal - 1) + |s| ^ (p.toReal - 1) + 1))
    (u : W1p0 volume ⟨Ioo a b, isOpen_Ioo⟩ p) :
    StrongDual ℝ (W1p0 volume ⟨Ioo a b, isOpen_Ioo⟩ p) :=
  let hpq : p.conjExponent.HolderConjugate p :=
    (ENNReal.HolderConjugate.conjExponent (Fact.out : 1 ≤ p)).symm
  let _ : Fact (1 ≤ p.conjExponent) := ⟨hpq.le⟩
  (((ContinuousLinearMap.mul ℝ ℝ).lpPairing
      (volume.restrict ((⟨Ioo a b, isOpen_Ioo⟩ : Opens ℝ) : Set ℝ)) p.conjExponent p
      (lerayLionsFluxLp hab hp1 hp_top flux hcont hgrowth u)).comp
    (W1p0.gradientL (mu := volume) (Omega := ⟨Ioo a b, isOpen_Ioo⟩) (p := p)))

/-- Unfolding identity for `W1p0.lerayLionsOperator`. -/
theorem lerayLionsOperator_def (hab : a < b) (hp1 : 1 < p) (hp_top : p ≠ ∞)
    (flux : ℝ → ℝ → ℝ) (hcont : Continuous (Function.uncurry flux))
    (hgrowth : ∃ C₁ ≥ 0, ∀ r s : ℝ,
      |flux r s| ≤ C₁ * (|r| ^ (p.toReal - 1) + |s| ^ (p.toReal - 1) + 1))
    (u : W1p0 volume ⟨Ioo a b, isOpen_Ioo⟩ p) :
    lerayLionsOperator hab hp1 hp_top flux hcont hgrowth u =
      let hpq : p.conjExponent.HolderConjugate p :=
        (ENNReal.HolderConjugate.conjExponent (Fact.out : 1 ≤ p)).symm
      let _ : Fact (1 ≤ p.conjExponent) := ⟨hpq.le⟩
      (((ContinuousLinearMap.mul ℝ ℝ).lpPairing
          (volume.restrict ((⟨Ioo a b, isOpen_Ioo⟩ : Opens ℝ) : Set ℝ)) p.conjExponent p
          (lerayLionsFluxLp hab hp1 hp_top flux hcont hgrowth u)).comp
        (W1p0.gradientL (mu := volume) (Omega := ⟨Ioo a b, isOpen_Ioo⟩) (p := p))) := by rfl

private lemma lerayLionsOperator_eq_abstract (hab : a < b) (hp1 : 1 < p) (hp_top : p ≠ ∞)
    (flux : ℝ → ℝ → ℝ) (hcont : Continuous (Function.uncurry flux))
    (hgrowth : ∃ C₁ ≥ 0, ∀ r s : ℝ,
      |flux r s| ≤ C₁ * (|r| ^ (p.toReal - 1) + |s| ^ (p.toReal - 1) + 1)) :
    lerayLionsOperator hab hp1 hp_top flux hcont hgrowth =
      lerayLionsAbstract hp1 hp_top
        (W1p0.valueL (mu := volume) (Omega := ⟨Ioo a b, isOpen_Ioo⟩) (p := p))
        (W1p0.gradientL (mu := volume) (Omega := ⟨Ioo a b, isOpen_Ioo⟩) (p := p))
        flux hcont hgrowth := by
  let hpq : p.conjExponent.HolderConjugate p :=
    (ENNReal.HolderConjugate.conjExponent (Fact.out : 1 ≤ p)).symm
  let _ : Fact (1 ≤ p.conjExponent) := ⟨hpq.le⟩
  funext u
  rw [lerayLionsOperator_def, lerayLionsAbstract]
  have hlp : lerayLionsFluxLp hab hp1 hp_top flux hcont hgrowth u =
      fluxLpAbstract hp1 hp_top hcont hgrowth (W1p0.valueL u) (W1p0.gradientL u) :=
    Lp.ext (((memLp_flux_interval hab hp1 hp_top hcont hgrowth u).coeFn_toLp).trans
      ((coeFn_fluxLpAbstract hp1 hp_top hcont hgrowth (W1p0.valueL u) (W1p0.gradientL u)).symm))
  rw [hlp]

-- Rewrite before simplification of the open-set coercion inside the Sobolev carrier.
@[simp↓, grind =]
theorem lerayLionsOperator_apply (hab : a < b) (hp1 : 1 < p) (hp_top : p ≠ ∞)
    (flux : ℝ → ℝ → ℝ) (hcont : Continuous (Function.uncurry flux))
    (hgrowth : ∃ C₁ ≥ 0, ∀ r s : ℝ,
      |flux r s| ≤ C₁ * (|r| ^ (p.toReal - 1) + |s| ^ (p.toReal - 1) + 1))
    (u v : W1p0 volume ⟨Ioo a b, isOpen_Ioo⟩ p) :
    lerayLionsOperator hab hp1 hp_top flux hcont hgrowth u v =
      ∫ x in Ioo a b,
        flux (W1p.value (u : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ p) x)
          (W1p.gradient (u : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ p) x) *
          W1p.gradient (v : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ p) x := by
  rw [lerayLionsOperator_eq_abstract, lerayLionsAbstract_apply, W1p0.valueL_apply,
    W1p0.gradientL_apply, W1p0.gradientL_apply]
  simp only [Opens.coe_mk]

/-- **Boundedness of the 1D Leray–Lions operator**: under continuity and `(p - 1)`-power growth of
`flux`, `W1p0.lerayLionsOperator` maps bounded subsets of `W^{1,p}_0(a, b)` to bounded subsets of
its continuous dual. -/
theorem isBoundedDualOperator_lerayLionsOperator (hab : a < b) (hp1 : 1 < p) (hp_top : p ≠ ∞)
    (flux : ℝ → ℝ → ℝ) (hcont : Continuous (Function.uncurry flux))
    (hgrowth : ∃ C₁ ≥ 0, ∀ r s : ℝ,
      |flux r s| ≤ C₁ * (|r| ^ (p.toReal - 1) + |s| ^ (p.toReal - 1) + 1)) :
    NormedSpace.IsBoundedDualOperator
      (lerayLionsOperator hab hp1 hp_top flux hcont hgrowth) := by
  rw [lerayLionsOperator_eq_abstract]
  exact isBoundedDualOperator_lerayLionsAbstract hp1 hp_top _ _ flux hcont hgrowth

/-- **Coercivity of the 1D Leray–Lions operator**: if `0 < c₀` and
`c₀ * |s| ^ p.toReal - μ₀ ≤ flux r s * s` for all `r, s : ℝ`, then `W1p0.lerayLionsOperator` is
coercive on `W^{1,p}_0(a, b)`. -/
theorem isCoerciveDualOperator_lerayLionsOperator (hab : a < b) (hp1 : 1 < p) (hp_top : p ≠ ∞)
    (flux : ℝ → ℝ → ℝ) (hcont : Continuous (Function.uncurry flux))
    (hgrowth : ∃ C₁ ≥ 0, ∀ r s : ℝ,
      |flux r s| ≤ C₁ * (|r| ^ (p.toReal - 1) + |s| ^ (p.toReal - 1) + 1))
    {c₀ μ₀ : ℝ} (hc₀ : 0 < c₀) (hcoerc : ∀ r s : ℝ, c₀ * |s| ^ p.toReal - μ₀ ≤ flux r s * s) :
    NormedSpace.IsCoerciveDualOperator
      (lerayLionsOperator hab hp1 hp_top flux hcont hgrowth) := by
  have hp_gt1 : 1 < p.toReal := by
    simpa using (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hp_top).mpr hp1
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp1).ne'
  have hba_pos : 0 < b - a := sub_pos.mpr hab
  set L : ℝ := b - a + 1
  have hL_pos : 0 < L := by positivity
  refine NormedSpace.isCoerciveDualOperator_of_rpow_lower_bound hp_gt1
    (div_pos hc₀ (Real.rpow_pos_of_pos hL_pos p.toReal)) (C := μ₀ * (b - a)) fun u ↦ ?_
  rw [lerayLionsOperator_apply]
  have hint_rhs : Integrable (fun x ↦ flux (W1p.value u.1 x) (W1p.gradient u.1 x) *
      W1p.gradient u.1 x) (volume.restrict (Ioo a b)) :=
    integrable_flux_abstract_mul hp1 hp_top hcont hgrowth
      (W1p.value u.1) (W1p.gradient u.1) (W1p.gradient u.1)
  have hint_pow : Integrable (fun x ↦ c₀ * |W1p.gradient u.1 x| ^ p.toReal)
      (volume.restrict (Ioo a b)) := by
    simpa only [Opens.coe_mk, Real.norm_eq_abs] using
      ((Lp.memLp (W1p.gradient u.1)).integrable_norm_rpow hp0 hp_top).const_mul c₀
  have hint_const : Integrable (fun _ : ℝ ↦ μ₀) (volume.restrict (Ioo a b)) :=
    have : IsFiniteMeasure (volume.restrict (Ioo a b)) := Real.isFiniteMeasure_restrict_Ioo a b
    integrable_const μ₀
  have hint_sub : Integrable (fun x ↦ c₀ * |W1p.gradient u.1 x| ^ p.toReal - μ₀)
      (volume.restrict (Ioo a b)) := hint_pow.sub hint_const
  have hint_le := integral_mono hint_sub hint_rhs
    fun x ↦ hcoerc (W1p.value u.1 x) (W1p.gradient u.1 x)
  have hgrad_rpow : ∫ x in Ioo a b, |W1p.gradient u.1 x| ^ p.toReal =
      ‖W1p.gradient u.1‖ ^ p.toReal := by
    simpa only [Opens.coe_mk, Real.norm_eq_abs] using
      Lp.integral_norm_rpow_eq_norm_rpow hp0 hp_top (W1p.gradient u.1)
  have hlhs_eval : ∫ x in Ioo a b, (c₀ * |W1p.gradient u.1 x| ^ p.toReal - μ₀) =
      c₀ * ‖W1p.gradient u.1‖ ^ p.toReal - μ₀ * (b - a) := by
    rw [integral_sub hint_pow hint_const, integral_const_mul, hgrad_rpow, setIntegral_const,
      smul_eq_mul, mul_comm _ μ₀, measureReal_def, Real.volume_Ioo,
      ENNReal.toReal_ofReal hba_pos.le]
  have hpoinc : ‖u‖ / L ≤ ‖W1p.gradient u.1‖ := (div_le_iff₀ hL_pos).mpr
    ((norm_le_sub_add_one_mul_norm_gradient_Ioo hab u).trans_eq (mul_comm L _))
  have h1 : (‖u‖ / L) ^ p.toReal ≤ ‖W1p.gradient u.1‖ ^ p.toReal :=
    Real.rpow_le_rpow (div_nonneg (norm_nonneg u) hL_pos.le) hpoinc (zero_lt_one.trans hp_gt1).le
  rw [Real.div_rpow (norm_nonneg u) hL_pos.le] at h1
  have hrpow_poinc : (c₀ / L ^ p.toReal) * ‖u‖ ^ p.toReal ≤ c₀ * ‖W1p.gradient u.1‖ ^ p.toReal :=
    (by ring : (c₀ / L ^ p.toReal) * ‖u‖ ^ p.toReal = c₀ * (‖u‖ ^ p.toReal / L ^ p.toReal)) ▸
      mul_le_mul_of_nonneg_left h1 hc₀.le
  linarith

/-- **Brézis-pseudomonotonicity of the 1D Leray–Lions operator**: if `flux` is continuous, satisfies
`(p - 1)`-power growth, and is monotone in its gradient argument
(`0 ≤ (flux r s₁ - flux r s₂) * (s₁ - s₂)` for all `r, s₁, s₂ : ℝ`), then
`W1p0.lerayLionsOperator` is Brézis-pseudomonotone on `W^{1,p}_0(a, b)` (`1 < p < ∞`). -/
theorem isPseudomonotoneOperator_lerayLionsOperator (hab : a < b) (hp1 : 1 < p)
    (hp_top : p ≠ ∞) (flux : ℝ → ℝ → ℝ) (hcont : Continuous (Function.uncurry flux))
    (hgrowth : ∃ C₁ ≥ 0, ∀ r s : ℝ,
      |flux r s| ≤ C₁ * (|r| ^ (p.toReal - 1) + |s| ^ (p.toReal - 1) + 1))
    (hmono : ∀ r s₁ s₂ : ℝ, 0 ≤ (flux r s₁ - flux r s₂) * (s₁ - s₂)) :
    NormedSpace.IsPseudomonotoneOperator
      (lerayLionsOperator hab hp1 hp_top flux hcont hgrowth) := by
  rw [lerayLionsOperator_eq_abstract]
  refine isPseudomonotoneOperator_lerayLionsAbstract hp1 hp_top _ _ (projIcc a b hab.le)
    ((W1p.intervalRepresentativeL (p := p) hab).comp
      (w1p0Submodule volume ⟨Ioo a b, isOpen_Ioo⟩ p).toSubmodule.subtypeL)
    (fun u ↦ ?_) flux hcont hgrowth hmono
  rw [W1p0.valueL_apply]
  exact W1p.value_ae_eq_intervalRepresentativeL hab u.1

/-- **Surjectivity of the 1D Leray–Lions operator**: for `a < b` and `1 < p < ∞`, if `flux` is
continuous, satisfies `(p - 1)`-power growth, is coercive (`c₀ * |s| ^ p.toReal - μ₀ ≤ flux r s * s`
with `0 < c₀`), and is monotone in its gradient argument, then `W1p0.lerayLionsOperator` is
surjective onto `StrongDual ℝ (W1p0 volume ⟨Set.Ioo a b, isOpen_Ioo⟩ p)`. -/
theorem surjective_lerayLionsOperator (hab : a < b) (hp1 : 1 < p) (hp_top : p ≠ ∞)
    (flux : ℝ → ℝ → ℝ) (hcont : Continuous (Function.uncurry flux))
    (hgrowth : ∃ C₁ ≥ 0, ∀ r s : ℝ,
      |flux r s| ≤ C₁ * (|r| ^ (p.toReal - 1) + |s| ^ (p.toReal - 1) + 1))
    {c₀ μ₀ : ℝ} (hc₀ : 0 < c₀) (hcoerc : ∀ r s : ℝ, c₀ * |s| ^ p.toReal - μ₀ ≤ flux r s * s)
    (hmono : ∀ r s₁ s₂ : ℝ, 0 ≤ (flux r s₁ - flux r s₂) * (s₁ - s₂)) :
    Function.Surjective (lerayLionsOperator hab hp1 hp_top flux hcont hgrowth) := by
  let V : Type := W1p0 volume ⟨Ioo a b, isOpen_Ioo⟩ p
  exact @NormedSpace.surjective_of_isCoerciveDualOperator_of_isPseudomonotoneOperator V
    w1p0NormedAddCommGroup instNormedSpaceW1p0 (W1p0.separableSpace hp_top)
    (W1p0.surjective_inclusionInDoubleDual (mu := volume) (Omega := ⟨Ioo a b, isOpen_Ioo⟩)
      hp1 hp_top) _
    (isCoerciveDualOperator_lerayLionsOperator hab hp1 hp_top flux hcont hgrowth hc₀ hcoerc)
    (isPseudomonotoneOperator_lerayLionsOperator hab hp1 hp_top flux hcont hgrowth hmono)

/-- **Weak-solution existence for 1D Leray–Lions equations with `L¹` right-hand side**: under the
hypotheses of `W1p0.surjective_lerayLionsOperator`, for every integrable source `f ∈ L¹((a, b))`
there exists `u ∈ W^{1,p}_0(a, b)` solving
`∫_{(a, b)} flux(u(x), u'(x)) v'(x) dx = ∫_{(a, b)} f(x) v(x) dx` for all `v ∈ W^{1,p}_0(a, b)`. -/
theorem exists_lerayLionsOperator_eq_l1SourceDual (hab : a < b) (hp1 : 1 < p) (hp_top : p ≠ ∞)
    (flux : ℝ → ℝ → ℝ) (hcont : Continuous (Function.uncurry flux))
    (hgrowth : ∃ C₁ ≥ 0, ∀ r s : ℝ,
      |flux r s| ≤ C₁ * (|r| ^ (p.toReal - 1) + |s| ^ (p.toReal - 1) + 1))
    {c₀ μ₀ : ℝ} (hc₀ : 0 < c₀) (hcoerc : ∀ r s : ℝ, c₀ * |s| ^ p.toReal - μ₀ ≤ flux r s * s)
    (hmono : ∀ r s₁ s₂ : ℝ, 0 ≤ (flux r s₁ - flux r s₂) * (s₁ - s₂))
    {f : ℝ → ℝ} (hf : IntegrableOn f (Ioo a b) volume) :
    ∃ u : W1p0 volume ⟨Ioo a b, isOpen_Ioo⟩ p, ∀ v : W1p0 volume ⟨Ioo a b, isOpen_Ioo⟩ p,
      ∫ x in Ioo a b, flux (W1p.value u.1 x) (W1p.gradient u.1 x) * W1p.gradient v.1 x =
        ∫ x in Ioo a b, f x * W1p.value v.1 x := by
  obtain ⟨u, hu⟩ := surjective_lerayLionsOperator hab hp1 hp_top flux hcont hgrowth
    hc₀ hcoerc hmono (l1SourceDual hab f hf)
  refine ⟨u, fun v ↦ ?_⟩
  have hv := ContinuousLinearMap.ext_iff.mp hu v
  rwa [lerayLionsOperator_apply, l1SourceDual_apply] at hv

/-- Concrete intended-domain non-vacuity witness on `W^{1,2}_0(a, b)` (`a < b`): the nonlinear
state-dependent conductivity equation `-((2 + sin u) u')' = f` admits a weak solution
`u ∈ W^{1,2}_0(a, b)` for every `f ∈ L¹((a, b))`. -/
theorem exists_weak_solution_sin_conductivity_Ioo (hab : a < b) {f : ℝ → ℝ}
    (hf : IntegrableOn f (Ioo a b) volume) :
    ∃ u : W1p0 volume ⟨Ioo a b, isOpen_Ioo⟩ 2, ∀ v : W1p0 volume ⟨Ioo a b, isOpen_Ioo⟩ 2,
      ∫ x in Ioo a b, ((2 + Real.sin (W1p.value u.1 x)) * W1p.gradient u.1 x) * W1p.gradient v.1 x =
        ∫ x in Ioo a b, f x * W1p.value v.1 x := by
  have hcont : Continuous (Function.uncurry fun r s : ℝ ↦ (2 + Real.sin r) * s) := by
    change Continuous fun x : ℝ × ℝ ↦ (2 + Real.sin x.1) * x.2; fun_prop
  have hgrowth : ∃ C₁ ≥ 0, ∀ r s : ℝ, |(2 + Real.sin r) * s| ≤
      C₁ * (|r| ^ ((2 : ℝ≥0∞).toReal - 1) + |s| ^ ((2 : ℝ≥0∞).toReal - 1) + 1) := by
    refine ⟨3, by norm_num, fun r s ↦ ?_⟩
    rw [ENNReal.toReal_ofNat]; norm_num only [sub_add_cancel, Real.rpow_one]; rw [abs_mul]
    have hsin : |2 + Real.sin r| ≤ 3 := by
      linarith [abs_add_le 2 (Real.sin r), Real.abs_sin_le_one r,
        abs_of_pos (zero_lt_two : (0 : ℝ) < 2)]
    exact (mul_le_mul_of_nonneg_right hsin (abs_nonneg s)).trans
      (by linarith [abs_nonneg r, abs_nonneg s])
  have hcoerc : ∀ r s : ℝ, 1 * |s| ^ (2 : ℝ≥0∞).toReal - 0 ≤ ((2 + Real.sin r) * s) * s := by
    intro r s; rw [ENNReal.toReal_ofNat, Real.rpow_two, sq_abs, one_mul, sub_zero]
    have hge : 1 ≤ 2 + Real.sin r := by linarith [Real.neg_one_le_sin r]
    exact (by ring : s ^ 2 = 1 * (s * s)).trans_le
      ((mul_le_mul_of_nonneg_right hge (mul_self_nonneg s)).trans_eq (by ring))
  have hmono : ∀ r s₁ s₂ : ℝ, 0 ≤ ((2 + Real.sin r) * s₁ - (2 + Real.sin r) * s₂) * (s₁ - s₂) := by
    intro r s₁ s₂
    have hge : 0 ≤ 2 + Real.sin r := by linarith [Real.neg_one_le_sin r]
    exact (by ring : ((2 + Real.sin r) * s₁ - (2 + Real.sin r) * s₂) * (s₁ - s₂) =
      (2 + Real.sin r) * (s₁ - s₂) ^ 2) ▸ mul_nonneg hge (sq_nonneg _)
  exact exists_lerayLionsOperator_eq_l1SourceDual (p := 2) hab (by norm_num)
    ENNReal.ofNat_ne_top (fun r s ↦ (2 + Real.sin r) * s) hcont hgrowth zero_lt_one hcoerc hmono hf

end TauCeti.W1p0

end LerayLions
