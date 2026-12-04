/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PDE.DuchonRobert.Spaces
public import PaperLib.Analysis.PDE.DuchonRobert.Spacetime
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Diagonal Semigroups and Parabolic Duhamel Operators on Duchon–Robert Spaces

This module constructs diagonal dissipative Fourier-multiplier semigroups, projected contractive
semigroups, and the parabolic Duhamel integral operator $I^+$ on the spatial and space-time
Duchon–Robert analytic Wiener spaces `DuchonRobertSpace d ρ m` and
`DuchonRobertSpacetime d ρ m`.

Given a real dispersion symbol $\sigma \colon \mathbb{Z}^d \to \mathbb{R}$ bounded above by $C$
and an excluded mode set $A \subseteq \mathbb{Z}^d$ on whose complement $\sigma(k) < 0$ and
$(1 + |k|_1) / (-\sigma(k)) \le K_1$:
1. $(S(t) f)_k = e^{\sigma(k) t} f_k$ defines a strongly continuous semigroup on $B_\rho^m$ with
   $\|S(t)\| \le e^{C t}$ commuting with coordinate projections and monotone inclusions.
2. $\mathbb{P}_{A^\complement} S(\cdot) \colon B_\rho^m \to \mathcal{B}_\rho^m$ is contractive with
   $\|\mathbb{P}_{A^\complement} S(\cdot) f\| = \|\mathbb{P}_{A^\complement} f\|$.
3. The Duhamel operator
   $(I^+ h)_k(t) = \mathbf{1}_{A^\complement}(k) \int_0^t e^{\sigma(k)(t - s)} h_k(s)\,ds$ maps
   $\mathcal{B}_\rho^m$ boundedly into $\mathcal{B}_\rho^{m+1}$ with norm at most $K_1$, satisfies
   the Bielecki finite-horizon estimate $\|I^+ h\|_{T,\Lambda,\rho,m+1} \le M_\Lambda
   \|\mathbb{P}_{A^\complement} h\|_{T,\Lambda,\rho,m}$, and agrees in $B_\rho^m$ with the
   Bochner integral $\mathbb{P}_{A^\complement} \int_0^t S(t - s) h(\cdot, s)\,ds$.

We also establish unstable-mode blowup witnesses and the Kuramoto–Sivashinsky fourth-order
dispersion symbol estimates.

## Main declarations

* `PaperLib.DuchonRobert.duchonRobertCoordCLM`: bounded coordinate functional `f ↦ f.coeff k`.
* `PaperLib.DuchonRobert.duchonRobertSemigroup`: strongly continuous diagonal semigroup on
  `DuchonRobertSpace d ρ m`.
* `PaperLib.DuchonRobert.duchonRobertProjSemigroup`: contractive projected space-time semigroup
  `DuchonRobertSpace d ρ m →L[ℂ] DuchonRobertSpacetime d ρ m`.
* `PaperLib.DuchonRobert.duchonRobertDuhamel`: smoothing parabolic Duhamel operator
  `DuchonRobertSpacetime d ρ m →L[ℂ] DuchonRobertSpacetime d ρ (m + 1)` with `K₁` and Bielecki
  seminorm bounds and Bochner integral representation.
* `PaperLib.DuchonRobert.one_add_l1Norm_div_le_of_sq_le`: explicit Bielecki smallness bound under
  quadratic symbol coercivity.
* `PaperLib.DuchonRobert.exists_norm_single_exp_gt`,
  `PaperLib.DuchonRobert.not_exists_spacetime_slice_eq_single_exp`:
  unboundedness of unprojected unstable modes.
* `PaperLib.DuchonRobert.ksFreqSq`, `PaperLib.DuchonRobert.ksDispersionSymbol`,
  `PaperLib.DuchonRobert.finite_setOf_ksFreqSq_lt`,
  `PaperLib.DuchonRobert.one_add_l1Norm_div_neg_ksDispersionSymbol_le`:
  Kuramoto–Sivashinsky dispersion symbol bounds and finiteness of unstable/low mode sets.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal BoundedContinuousFunction
open DiscreteConvolution

namespace PaperLib.DuchonRobert

/-! ### Arbitrary-`ρ` spatial coefficient helpers and coordinate functional -/

section SpaceCoord

variable {d : ℕ} {ρ : ℝ} {m : ℕ}

private lemma complex_duchonRobertWeight_ne_zero (d : ℕ) (ρ : ℝ) (m : ℕ) (k : Fin d → ℤ) :
    (duchonRobertWeight d ρ m k : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.2 (duchonRobertWeight_ne_zero d ρ m k)

private lemma space_ofWeightedConv_eq_coeff_mul (f : DuchonRobertSpace d ρ m) (k : Fin d → ℤ) :
    f.ofWeightedConv k = f.coeff k * (duchonRobertWeight d ρ m k : ℂ) := by
  rw [WeightedAddLpOneAlgebra.coeff_def,
    div_mul_cancel₀ _ (complex_duchonRobertWeight_ne_zero d ρ m k)]

private lemma space_ext_coeff {f₁ f₂ : DuchonRobertSpace d ρ m}
    (h : ∀ k : Fin d → ℤ, f₁.coeff k = f₂.coeff k) : f₁ = f₂ := by
  ext k; rw [space_ofWeightedConv_eq_coeff_mul, space_ofWeightedConv_eq_coeff_mul, h k]

private lemma space_norm_ofWeightedConv_apply (f : DuchonRobertSpace d ρ m) (k : Fin d → ℤ) :
    ‖f.ofWeightedConv k‖ = ‖f.coeff k‖ * duchonRobertWeight d ρ m k := by
  rw [space_ofWeightedConv_eq_coeff_mul, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (duchonRobertWeight_nonneg d ρ m k)]

private lemma space_summable_norm_mul_weight (f : DuchonRobertSpace d ρ m) :
    Summable fun k : Fin d → ℤ ↦ ‖f.coeff k‖ * duchonRobertWeight d ρ m k :=
  (WeightedAddLpOneAlgebra.summable_norm_ofWeightedConv f).congr fun k ↦
    space_norm_ofWeightedConv_apply f k

private lemma space_tsum_norm_mul_weight (f : DuchonRobertSpace d ρ m) :
    (∑' k : Fin d → ℤ, ‖f.coeff k‖ * duchonRobertWeight d ρ m k) = ‖f‖ := by
  simpa only [space_norm_ofWeightedConv_apply] using
    WeightedAddLpOneAlgebra.tsum_norm_ofWeightedConv f

private lemma space_norm_single (k : Fin d → ℤ) (c : ℂ) :
    ‖(WeightedAddLpOneAlgebra.single (ω := duchonRobertWeight d ρ m) k c)‖ =
      ‖c‖ * duchonRobertWeight d ρ m k := by
  classical
  rw [← WeightedAddLpOneAlgebra.norm_ofWeightedConv, WeightedAddLpOneAlgebra.ofWeightedConv_single,
    lp.norm_single zero_lt_one, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (duchonRobertWeight_nonneg d ρ m k)]

private lemma space_hasSum_single (f : DuchonRobertSpace d ρ m) :
    HasSum (fun k : Fin d → ℤ ↦
      WeightedAddLpOneAlgebra.single (ω := duchonRobertWeight d ρ m) k (f.coeff k)) f := by
  classical
  have hsingle (k : Fin d → ℤ) :
      (WeightedAddLpOneAlgebra.linearIsometryEquiv (Fin d → ℤ)
          (duchonRobertWeight d ρ m)).symm (lp.single 1 k (f.ofWeightedConv k)) =
        WeightedAddLpOneAlgebra.single (ω := duchonRobertWeight d ρ m) k (f.coeff k) := by
    rw [WeightedAddLpOneAlgebra.linearIsometryEquiv_symm_apply,
      WeightedAddLpOneAlgebra.single_def, space_ofWeightedConv_eq_coeff_mul]
  simpa only [ContinuousLinearEquiv.coe_coe, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
    WeightedAddLpOneAlgebra.linearIsometryEquiv_symm_apply,
    WeightedAddLpOneAlgebra.toWeightedConv_ofWeightedConv, hsingle] using
    (lp.hasSum_single (p := 1) ENNReal.one_ne_top f.ofWeightedConv).mapL
      (WeightedAddLpOneAlgebra.linearIsometryEquiv (Fin d → ℤ)
        (duchonRobertWeight d ρ m)).symm.toContinuousLinearEquiv.toContinuousLinearMap

/-- Continuous linear coordinate extraction functional `f ↦ f.coeff k` on
`DuchonRobertSpace d ρ m`, bounded in norm by `(duchonRobertWeight d ρ m k)⁻¹`. -/
@[expose] def duchonRobertCoordCLM (k : Fin d → ℤ) : DuchonRobertSpace d ρ m →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ f.coeff k
      map_add' := fun f g ↦ WeightedAddLpOneAlgebra.coeff_add f g k
      map_smul' := fun c f ↦ by
        rw [RingHom.id_apply, smul_eq_mul, WeightedAddLpOneAlgebra.coeff_smul] }
    (duchonRobertWeight d ρ m k)⁻¹
    fun f ↦ by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [inv_mul_eq_div, le_div_iff₀ (duchonRobertWeight_pos d ρ m k),
        ← space_norm_ofWeightedConv_apply]
      exact WeightedAddLpOneAlgebra.norm_ofWeightedConv_apply_le f k

@[simp, grind =] theorem duchonRobertCoordCLM_apply (k : Fin d → ℤ)
    (f : DuchonRobertSpace d ρ m) :
    duchonRobertCoordCLM (d := d) (ρ := ρ) (m := m) k f = f.coeff k := rfl

/-- Pointwise coordinate bound `‖f.coeff k‖ ≤ (duchonRobertWeight d ρ m k)⁻¹ * ‖f‖`. -/
theorem norm_duchonRobertCoordCLM_le (k : Fin d → ℤ) (f : DuchonRobertSpace d ρ m) :
    ‖f.coeff k‖ ≤ (duchonRobertWeight d ρ m k)⁻¹ * ‖f‖ := by
  have hop : ‖duchonRobertCoordCLM (d := d) (ρ := ρ) (m := m) k‖ ≤
      (duchonRobertWeight d ρ m k)⁻¹ :=
    ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.2 (duchonRobertWeight_nonneg _ _ _ k))
      fun g ↦ by
        rw [duchonRobertCoordCLM_apply, inv_mul_eq_div,
          le_div_iff₀ (duchonRobertWeight_pos _ _ _ k), ← space_norm_ofWeightedConv_apply]
        exact WeightedAddLpOneAlgebra.norm_ofWeightedConv_apply_le g k
  exact ((duchonRobertCoordCLM (d := d) (ρ := ρ) (m := m) k).le_opNorm f).trans
    (mul_le_mul_of_nonneg_right hop (norm_nonneg f))

end SpaceCoord

/-! ### Diagonal strongly continuous spatial semigroup `duchonRobertSemigroup` -/

section SpatialSemigroup

variable {d : ℕ} {ρ : ℝ} {m : ℕ}

private lemma norm_exp_mul_le_of_le {σ : (Fin d → ℤ) → ℝ} {C : ℝ} (hσ : ∀ k, σ k ≤ C)
    {t : ℝ} (ht : 0 ≤ t) (k : Fin d → ℤ) :
    ‖(Real.exp (σ k * t) : ℂ)‖ ≤ Real.exp (C * t) := by
  rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_exp]
  exact mul_le_mul_of_nonneg_right (hσ k) ht

/-- The diagonal Fourier-multiplier semigroup $S(t)$ on `DuchonRobertSpace d ρ m` given by
$(S(t) f)_k = e^{\sigma(k) t} f_k$ for $t \ge 0$, whenever $\sigma(k) \le C$ uniformly. -/
@[expose] def duchonRobertSemigroup (σ : (Fin d → ℤ) → ℝ) {C : ℝ} (hσ : ∀ k, σ k ≤ C)
    (t : ℝ) (ht : 0 ≤ t) : DuchonRobertSpace d ρ m →L[ℂ] DuchonRobertSpace d ρ m :=
  WeightedAddLpOneAlgebra.weightedMultiplier (fun k ↦ (Real.exp (σ k * t) : ℂ))
    (Real.exp (C * t)) (Real.exp_pos _).le (by exact norm_exp_mul_le_of_le hσ ht)

theorem duchonRobertSemigroup_def (σ : (Fin d → ℤ) → ℝ) {C : ℝ} (hσ : ∀ k, σ k ≤ C)
    (t : ℝ) (ht : 0 ≤ t) :
    duchonRobertSemigroup (d := d) (ρ := ρ) (m := m) σ hσ t ht =
      WeightedAddLpOneAlgebra.weightedMultiplier (fun k ↦ (Real.exp (σ k * t) : ℂ))
        (Real.exp (C * t)) (Real.exp_pos _).le (fun k ↦ by
          rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_exp]
          exact mul_le_mul_of_nonneg_right (hσ k) ht) := rfl

@[simp, grind =] theorem coeff_duchonRobertSemigroup (σ : (Fin d → ℤ) → ℝ) {C : ℝ}
    (hσ : ∀ k, σ k ≤ C) (t : ℝ) (ht : 0 ≤ t) (f : DuchonRobertSpace d ρ m) (k : Fin d → ℤ) :
    (duchonRobertSemigroup σ hσ t ht f).coeff k = (Real.exp (σ k * t) : ℂ) * f.coeff k := by
  rw [duchonRobertSemigroup_def, WeightedAddLpOneAlgebra.coeff_weightedMultiplier_apply]

@[simp] theorem duchonRobertSemigroup_single (σ : (Fin d → ℤ) → ℝ) {C : ℝ} (hσ : ∀ k, σ k ≤ C)
    (t : ℝ) (ht : 0 ≤ t) (k : Fin d → ℤ) (c : ℂ) :
    duchonRobertSemigroup (ρ := ρ) (m := m) σ hσ t ht (WeightedAddLpOneAlgebra.single k c) =
      WeightedAddLpOneAlgebra.single k ((Real.exp (σ k * t) : ℂ) * c) := by
  rw [duchonRobertSemigroup_def, WeightedAddLpOneAlgebra.weightedMultiplier_single]

/-- Exponential growth bound `‖duchonRobertSemigroup σ hσ t ht f‖ ≤ Real.exp (C * t) * ‖f‖`. -/
theorem norm_duchonRobertSemigroup_le (σ : (Fin d → ℤ) → ℝ) {C : ℝ} (hσ : ∀ k, σ k ≤ C)
    (t : ℝ) (ht : 0 ≤ t) (f : DuchonRobertSpace d ρ m) :
    ‖duchonRobertSemigroup σ hσ t ht f‖ ≤ Real.exp (C * t) * ‖f‖ := by
  rw [duchonRobertSemigroup_def]
  exact WeightedAddLpOneAlgebra.norm_weightedMultiplier_le _ _ _ _ f

/-- Operator norm bound `‖duchonRobertSemigroup σ hσ t ht‖ ≤ Real.exp (C * t)`. -/
theorem opNorm_duchonRobertSemigroup_le (σ : (Fin d → ℤ) → ℝ) {C : ℝ} (hσ : ∀ k, σ k ≤ C)
    (t : ℝ) (ht : 0 ≤ t) :
    ‖duchonRobertSemigroup (d := d) (ρ := ρ) (m := m) σ hσ t ht‖ ≤ Real.exp (C * t) := by
  rw [duchonRobertSemigroup_def]
  exact WeightedAddLpOneAlgebra.opNorm_weightedMultiplier_le _ _ _ _

/-- Identity law `duchonRobertSemigroup σ hσ 0 le_rfl = id`. -/
@[simp] theorem duchonRobertSemigroup_zero (σ : (Fin d → ℤ) → ℝ) {C : ℝ} (hσ : ∀ k, σ k ≤ C) :
    duchonRobertSemigroup (d := d) (ρ := ρ) (m := m) σ hσ 0 le_rfl =
      ContinuousLinearMap.id ℂ _ := by
  refine ContinuousLinearMap.ext fun f ↦ space_ext_coeff fun k ↦ ?_; simp

/-- Semigroup composition law `S (t₁ + t₂) = S t₁ ∘ S t₂`. -/
theorem duchonRobertSemigroup_add (σ : (Fin d → ℤ) → ℝ) {C : ℝ} (hσ : ∀ k, σ k ≤ C)
    {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (ht₂ : 0 ≤ t₂) :
    duchonRobertSemigroup (d := d) (ρ := ρ) (m := m) σ hσ (t₁ + t₂) (add_nonneg ht₁ ht₂) =
      (duchonRobertSemigroup σ hσ t₁ ht₁).comp (duchonRobertSemigroup σ hσ t₂ ht₂) := by
  refine ContinuousLinearMap.ext fun f ↦ space_ext_coeff fun k ↦ ?_
  simp only [coeff_duchonRobertSemigroup, ContinuousLinearMap.comp_apply, mul_add, Real.exp_add,
    Complex.ofReal_mul, mul_assoc]

/-- `duchonRobertSemigroup` commutes with spectral mode projections. -/
theorem duchonRobertSemigroup_modeProj (σ : (Fin d → ℤ) → ℝ) {C : ℝ} (hσ : ∀ k, σ k ≤ C)
    (t : ℝ) (ht : 0 ≤ t) (S : Set (Fin d → ℤ)) (f : DuchonRobertSpace d ρ m) :
    duchonRobertSemigroup σ hσ t ht (duchonRobertModeProj S f) =
      duchonRobertModeProj S (duchonRobertSemigroup σ hσ t ht f) := by
  apply space_ext_coeff; intro k; by_cases hk : k ∈ S <;> simp [hk]

/-- `duchonRobertSemigroup` commutes with monotone spatial inclusions. -/
theorem duchonRobertSemigroup_inclusion {ρ₁ ρ₂ : ℝ} {m₁ m₂ : ℕ} (hρ : ρ₁ ≤ ρ₂) (hm : m₁ ≤ m₂)
    (σ : (Fin d → ℤ) → ℝ) {C : ℝ} (hσ : ∀ k, σ k ≤ C) (t : ℝ) (ht : 0 ≤ t)
    (f : DuchonRobertSpace d ρ₂ m₂) :
    duchonRobertInclusion hρ hm (duchonRobertSemigroup σ hσ t ht f) =
      duchonRobertSemigroup σ hσ t ht (duchonRobertInclusion hρ hm f) := by
  apply space_ext_coeff; intro k; simp

/-- Strong continuity of `t ↦ duchonRobertSemigroup σ hσ t.1 t.2 f` from `[0, ∞)` into
`DuchonRobertSpace d ρ m`. -/
theorem continuous_duchonRobertSemigroup (σ : (Fin d → ℤ) → ℝ) {C : ℝ} (hσ : ∀ k, σ k ≤ C)
    (f : DuchonRobertSpace d ρ m) :
    Continuous (fun t : Ici (0 : ℝ) ↦ duchonRobertSemigroup σ hσ t.1 t.2 f) := by
  rw [continuous_iff_continuousAt]
  intro t₀
  rw [Metric.continuousAt_iff]
  intro ε hε
  let M : ℝ := Real.exp (max C 0 * (t₀.1 + 1))
  have hM_pos : 0 < M := Real.exp_pos _
  have hhas : Tendsto (fun F : Finset (Fin d → ℤ) ↦
      ∑ k ∈ F, WeightedAddLpOneAlgebra.single (ω := duchonRobertWeight d ρ m) k (f.coeff k))
      atTop (𝓝 f) := space_hasSum_single f
  obtain ⟨F, hF⟩ := Metric.tendsto_atTop.1 hhas (ε / (4 * M)) (by positivity)
  let fF : DuchonRobertSpace d ρ m :=
    ∑ k ∈ F, WeightedAddLpOneAlgebra.single (ω := duchonRobertWeight d ρ m) k (f.coeff k)
  let fTail : DuchonRobertSpace d ρ m := f - fF
  have htail_norm : ‖fTail‖ < ε / (4 * M) := by
    rw [norm_sub_rev]
    simpa [fF, dist_eq_norm] using hF F Subset.rfl
  let orbF : Ici (0 : ℝ) → DuchonRobertSpace d ρ m :=
    fun t ↦ ∑ k ∈ F, ((Real.exp (σ k * t.1) : ℂ) •
      WeightedAddLpOneAlgebra.single (ω := duchonRobertWeight d ρ m) k (f.coeff k))
  have horbF_eq (t : Ici (0 : ℝ)) : duchonRobertSemigroup σ hσ t.1 t.2 fF = orbF t := by
    dsimp [fF, orbF]
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have h1 := duchonRobertSemigroup_single (ρ := ρ) (m := m) σ hσ t.1
      (Set.mem_Ici.1 t.2) k (f.coeff k)
    rw [h1, WeightedAddLpOneAlgebra.single_smul, Complex.coe_smul]
  have horbF_cont : Continuous orbF := by dsimp [orbF]; fun_prop
  obtain ⟨δ₁, hδ₁, hδ₁_lt⟩ := Metric.continuousAt_iff.1 horbF_cont.continuousAt (ε / 2)
    (half_pos hε)
  refine ⟨min 1 δ₁, lt_min zero_lt_one hδ₁, fun {t} ht ↦ ?_⟩
  have ht_sub : dist t t₀ < 1 := lt_of_lt_of_le ht (min_le_left _ _)
  have ht_d1 : dist t t₀ < δ₁ := lt_of_lt_of_le ht (min_le_right _ _)
  have ht_le : t.1 ≤ t₀.1 + 1 := by
    have hdt : |t.1 - t₀.1| < 1 := by simpa [Subtype.dist_eq, Real.dist_eq] using ht_sub
    linarith [(abs_lt.1 hdt).2]
  have hSt_le : Real.exp (C * t.1) ≤ M := by
    dsimp [M]; rw [Real.exp_le_exp]
    exact (mul_le_mul_of_nonneg_right (le_max_left C 0) t.2).trans
      (mul_le_mul_of_nonneg_left ht_le (le_max_right C 0))
  have hSt₀_le : Real.exp (C * t₀.1) ≤ M := by
    dsimp [M]; rw [Real.exp_le_exp]
    exact (mul_le_mul_of_nonneg_right (le_max_left C 0) t₀.2).trans
      (mul_le_mul_of_nonneg_left (by linarith) (le_max_right C 0))
  have hsplit : duchonRobertSemigroup σ hσ t.1 t.2 f - duchonRobertSemigroup σ hσ t₀.1 t₀.2 f =
      (orbF t - orbF t₀) +
        (duchonRobertSemigroup σ hσ t.1 t.2 fTail -
          duchonRobertSemigroup σ hσ t₀.1 t₀.2 fTail) := by
    have hf_eq : f = fF + fTail := (add_sub_cancel fF f).symm
    conv_lhs => rw [hf_eq, map_add, map_add, horbF_eq t, horbF_eq t₀]
    abel
  have htail_t : ‖duchonRobertSemigroup σ hσ t.1 t.2 fTail‖ < ε / 4 := by
    have h1 := (norm_duchonRobertSemigroup_le σ hσ t.1 t.2 fTail).trans
      (mul_le_mul_of_nonneg_right hSt_le (norm_nonneg _))
    have h2 : M * ‖fTail‖ < M * (ε / (4 * M)) := mul_lt_mul_of_pos_left htail_norm hM_pos
    have h3 : M * (ε / (4 * M)) = ε / 4 := by field_simp [hM_pos.ne']
    linarith
  have htail_t₀ : ‖duchonRobertSemigroup σ hσ t₀.1 t₀.2 fTail‖ < ε / 4 := by
    have h1 := (norm_duchonRobertSemigroup_le σ hσ t₀.1 t₀.2 fTail).trans
      (mul_le_mul_of_nonneg_right hSt₀_le (norm_nonneg _))
    have h2 : M * ‖fTail‖ < M * (ε / (4 * M)) := mul_lt_mul_of_pos_left htail_norm hM_pos
    have h3 : M * (ε / (4 * M)) = ε / 4 := by field_simp [hM_pos.ne']
    linarith
  have hF_lt : ‖orbF t - orbF t₀‖ < ε / 2 := by
    simpa only [dist_eq_norm] using hδ₁_lt ht_d1
  rw [dist_eq_norm, hsplit]
  calc ‖(orbF t - orbF t₀) + (duchonRobertSemigroup σ hσ t.1 t.2 fTail -
          duchonRobertSemigroup σ hσ t₀.1 t₀.2 fTail)‖
      ≤ ‖orbF t - orbF t₀‖ +
          ‖duchonRobertSemigroup σ hσ t.1 t.2 fTail -
            duchonRobertSemigroup σ hσ t₀.1 t₀.2 fTail‖ := norm_add_le _ _
    _ ≤ ‖orbF t - orbF t₀‖ +
          (‖duchonRobertSemigroup σ hσ t.1 t.2 fTail‖ +
            ‖duchonRobertSemigroup σ hσ t₀.1 t₀.2 fTail‖) := by
          gcongr; exact norm_sub_le _ _
    _ < ε / 2 + (ε / 4 + ε / 4) := by linarith
    _ = ε := by ring

end SpatialSemigroup

/-! ### Projected contractive space-time semigroup `duchonRobertProjSemigroup` -/

section ProjSemigroup

variable {d : ℕ} {ρ : ℝ} {m : ℕ}

private lemma continuous_projSemigroupMode (σk : ℝ) (c : ℂ) :
    Continuous (fun t : Ici (0 : ℝ) ↦ (Real.exp (σk * t.1) : ℂ) * c) :=
  (Complex.continuous_ofReal.comp ((continuous_const.mul continuous_subtype_val).rexp)).mul
    continuous_const

private lemma norm_projSemigroupMode_le {σk : ℝ} (hσk : σk < 0) (c : ℂ) (t : Ici (0 : ℝ)) :
    ‖(Real.exp (σk * t.1) : ℂ) * c‖ ≤ ‖c‖ := by
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  exact mul_le_of_le_one_left (norm_nonneg _)
    (Real.exp_le_one_iff.2 (mul_nonpos_of_nonpos_of_nonneg hσk.le t.2))

private lemma summable_projSemigroup (A : Set (Fin d → ℤ)) {σ : (Fin d → ℤ) → ℝ}
    (hσ : ∀ k ∉ A, σ k < 0) (f : DuchonRobertSpace d ρ m) :
    Summable fun k : Fin d → ℤ ↦
      ‖let := Classical.propDecidable (k ∈ A)
        if hk : k ∈ A then (0 : Ici (0 : ℝ) →ᵇ ℂ)
        else BoundedContinuousFunction.ofNormedAddCommGroup
          (fun t : Ici (0 : ℝ) ↦ (Real.exp (σ k * t.1) : ℂ) * f.coeff k)
          (continuous_projSemigroupMode (σ k) (f.coeff k))
          ‖f.coeff k‖ (norm_projSemigroupMode_le (hσ k hk) (f.coeff k))‖ *
        duchonRobertWeight d ρ m k := by
  refine Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg (norm_nonneg _)
      (duchonRobertWeight_nonneg _ _ _ _)) (fun k ↦ ?_) (space_summable_norm_mul_weight f)
  by_cases hk : k ∈ A
  · simp [hk, mul_nonneg (norm_nonneg _) (duchonRobertWeight_nonneg d ρ m k)]
  · simp only [hk, ↓reduceDIte]
    exact mul_le_mul_of_nonneg_right
      (BoundedContinuousFunction.norm_ofNormedAddCommGroup_le _ (norm_nonneg _) _)
      (duchonRobertWeight_nonneg _ _ _ k)

/-- The contractive projected space-time semigroup
$\mathbb{P}_{A^\complement} S(\cdot) \colon B_\rho^m \to \mathcal{B}_\rho^m$ given by
$(\mathbb{P}_{A^\complement} S(\cdot) f)_k(t) = \mathbf{1}_{A^\complement}(k) e^{\sigma(k) t} f_k$,
whenever $\sigma(k) < 0$ for all $k \notin A$. -/
def duchonRobertProjSemigroup (A : Set (Fin d → ℤ)) {σ : (Fin d → ℤ) → ℝ}
    (hσ : ∀ k ∉ A, σ k < 0) :
    DuchonRobertSpace d ρ m →L[ℂ] DuchonRobertSpacetime d ρ m :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ DuchonRobertSpacetime.ofCoeff
        (fun k ↦
          let := Classical.propDecidable (k ∈ A)
          if hk : k ∈ A then 0 else
            BoundedContinuousFunction.ofNormedAddCommGroup
              (fun t : Ici (0 : ℝ) ↦ (Real.exp (σ k * t.1) : ℂ) * f.coeff k)
              (by exact continuous_projSemigroupMode (σ k) (f.coeff k))
              ‖f.coeff k‖
              (by exact norm_projSemigroupMode_le (hσ k hk) (f.coeff k)))
        (by exact summable_projSemigroup A hσ f)
      map_add' := fun f g ↦ by
        apply DuchonRobertSpacetime.ext_coeff; intro k; ext t
        by_cases hk : k ∈ A
        · simp [hk]
        · simp [hk, mul_add]
      map_smul' := fun c f ↦ by
        apply DuchonRobertSpacetime.ext_coeff; intro k; ext t
        by_cases hk : k ∈ A
        · simp [hk]
        · simp [hk, mul_left_comm] }
    1
    fun f ↦ by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [one_mul, ← DuchonRobertSpacetime.tsum_norm_mul_weight, ← space_tsum_norm_mul_weight f]
      refine (DuchonRobertSpacetime.ofCoeff _ _).summable_norm_mul_weight.tsum_le_tsum
        (fun k ↦ ?_) (space_summable_norm_mul_weight f)
      rw [DuchonRobertSpacetime.coeff_ofCoeff]
      by_cases hk : k ∈ A
      · simp [hk, mul_nonneg (norm_nonneg _) (duchonRobertWeight_nonneg d ρ m k)]
      · simp only [hk, ↓reduceDIte]
        exact mul_le_mul_of_nonneg_right
          (BoundedContinuousFunction.norm_ofNormedAddCommGroup_le _ (norm_nonneg _) _)
          (duchonRobertWeight_nonneg _ _ _ k)

@[simp, grind =] theorem coeff_duchonRobertProjSemigroup (A : Set (Fin d → ℤ))
    {σ : (Fin d → ℤ) → ℝ} (hσ : ∀ k ∉ A, σ k < 0) (f : DuchonRobertSpace d ρ m)
    (k : Fin d → ℤ) (t : Ici (0 : ℝ)) :
    (duchonRobertProjSemigroup A hσ f).coeff k t =
      Aᶜ.indicator (fun l ↦ (Real.exp (σ l * t.1) : ℂ) * f.coeff l) k := by
  simp only [duchonRobertProjSemigroup, LinearMap.mkContinuous_apply,
    LinearMap.coe_mk, AddHom.coe_mk, DuchonRobertSpacetime.coeff_ofCoeff]
  by_cases hk : k ∈ A
  · simp [hk]
  · simp [hk]

/-- Time-slice identity for `duchonRobertProjSemigroup` in terms of `duchonRobertSemigroup`. -/
theorem slice_duchonRobertProjSemigroup (A : Set (Fin d → ℤ))
    {σ : (Fin d → ℤ) → ℝ} (hσ : ∀ k ∉ A, σ k < 0) {C : ℝ} (hσ_all : ∀ k, σ k ≤ C)
    (f : DuchonRobertSpace d ρ m) (t : Ici (0 : ℝ)) :
    (duchonRobertProjSemigroup A hσ f).slice t =
      duchonRobertModeProj Aᶜ (duchonRobertSemigroup σ hσ_all t.1 t.2 f) := by
  apply space_ext_coeff; intro k
  rw [DuchonRobertSpacetime.coeff_slice, coeff_duchonRobertProjSemigroup,
    coeff_duchonRobertModeProj]
  by_cases hk : k ∈ A
  · have hnot : k ∉ Aᶜ := by simpa using hk
    rw [Set.indicator_of_notMem hnot, Set.indicator_of_notMem hnot]
  · have hmem : k ∈ Aᶜ := hk
    rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hmem]
    exact (coeff_duchonRobertSemigroup σ hσ_all t.1 (Set.mem_Ici.1 t.2) f k).symm

@[simp] theorem slice_duchonRobertProjSemigroup_zero (A : Set (Fin d → ℤ))
    {σ : (Fin d → ℤ) → ℝ} (hσ : ∀ k ∉ A, σ k < 0) (f : DuchonRobertSpace d ρ m) :
    (duchonRobertProjSemigroup A hσ f).slice ⟨0, le_rfl⟩ = duchonRobertModeProj Aᶜ f := by
  apply space_ext_coeff; intro k
  rw [DuchonRobertSpacetime.coeff_slice, coeff_duchonRobertProjSemigroup,
    coeff_duchonRobertModeProj]
  by_cases hk : k ∈ Aᶜ <;> simp [hk]

/-- Isometric norm identity `‖duchonRobertProjSemigroup A hσ f‖ = ‖duchonRobertModeProj Aᶜ f‖`. -/
theorem norm_duchonRobertProjSemigroup_eq (A : Set (Fin d → ℤ)) {σ : (Fin d → ℤ) → ℝ}
    (hσ : ∀ k ∉ A, σ k < 0) (f : DuchonRobertSpace d ρ m) :
    ‖duchonRobertProjSemigroup A hσ f‖ = ‖duchonRobertModeProj Aᶜ f‖ := by
  refine le_antisymm ?_ ?_
  · rw [← (duchonRobertProjSemigroup A hσ f).tsum_norm_mul_weight,
      ← space_tsum_norm_mul_weight (duchonRobertModeProj Aᶜ f)]
    refine (duchonRobertProjSemigroup A hσ f).summable_norm_mul_weight.tsum_le_tsum
      (fun k ↦ ?_) (space_summable_norm_mul_weight _)
    simp only [duchonRobertProjSemigroup,
      LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk,
      DuchonRobertSpacetime.coeff_ofCoeff, coeff_duchonRobertModeProj]
    by_cases hk : k ∈ A
    · have hnot : k ∉ Aᶜ := by simpa using hk
      simp [hk, hnot]
    · have hmem : k ∈ Aᶜ := hk
      simp only [hk, ↓reduceDIte, Set.indicator_of_mem hmem]
      exact mul_le_mul_of_nonneg_right
        (BoundedContinuousFunction.norm_ofNormedAddCommGroup_le _ (norm_nonneg _) _)
        (duchonRobertWeight_nonneg _ _ _ k)
  · simpa only [slice_duchonRobertProjSemigroup_zero] using
      (duchonRobertProjSemigroup A hσ f).norm_slice_le ⟨0, le_rfl⟩

/-- Contraction bound `‖duchonRobertProjSemigroup A hσ f‖ ≤ ‖f‖`. -/
theorem norm_duchonRobertProjSemigroup_le (A : Set (Fin d → ℤ)) {σ : (Fin d → ℤ) → ℝ}
    (hσ : ∀ k ∉ A, σ k < 0) (f : DuchonRobertSpace d ρ m) :
    ‖duchonRobertProjSemigroup A hσ f‖ ≤ ‖f‖ :=
  (norm_duchonRobertProjSemigroup_eq A hσ f).trans_le (norm_duchonRobertModeProj_le Aᶜ f)

/-- Operator norm bound `‖duchonRobertProjSemigroup A hσ‖ ≤ 1`. -/
theorem opNorm_duchonRobertProjSemigroup_le (A : Set (Fin d → ℤ)) {σ : (Fin d → ℤ) → ℝ}
    (hσ : ∀ k ∉ A, σ k < 0) :
    ‖duchonRobertProjSemigroup (d := d) (ρ := ρ) (m := m) A hσ‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f ↦ by
    simpa only [one_mul] using norm_duchonRobertProjSemigroup_le A hσ f

/-- Bielecki seminorm bound for `duchonRobertProjSemigroup` when `0 ≤ Λ`. -/
theorem bieleckiNorm_duchonRobertProjSemigroup_le (A : Set (Fin d → ℤ)) {σ : (Fin d → ℤ) → ℝ}
    (hσ : ∀ k ∉ A, σ k < 0) (T : ℝ) {Λ : ℝ} (hΛ : 0 ≤ Λ) (f : DuchonRobertSpace d ρ m) :
    DuchonRobertSpacetime.bieleckiNorm T Λ (duchonRobertProjSemigroup A hσ f) ≤
      ‖duchonRobertModeProj Aᶜ f‖ :=
  (DuchonRobertSpacetime.bieleckiNorm_le_norm T hΛ _).trans_eq
    (norm_duchonRobertProjSemigroup_eq A hσ f)

/-- `duchonRobertProjSemigroup` commutes with monotone inclusions. -/
theorem duchonRobertProjSemigroup_inclusion {ρ₁ ρ₂ : ℝ} {m₁ m₂ : ℕ} (hρ : ρ₁ ≤ ρ₂) (hm : m₁ ≤ m₂)
    (A : Set (Fin d → ℤ)) {σ : (Fin d → ℤ) → ℝ} (hσ : ∀ k ∉ A, σ k < 0)
    (f : DuchonRobertSpace d ρ₂ m₂) :
    DuchonRobertSpacetime.inclusion hρ hm (duchonRobertProjSemigroup A hσ f) =
      duchonRobertProjSemigroup A hσ (duchonRobertInclusion hρ hm f) := by
  apply DuchonRobertSpacetime.ext_coeff; intro k; ext t; simp

end ProjSemigroup

/-! ### Parabolic Duhamel operator `duchonRobertDuhamel` and Bochner identity -/

section DuhamelOperator

variable {d : ℕ} {ρ : ℝ} {m : ℕ}

private lemma integral_exp_mul_sub {a t : ℝ} (ha : a ≠ 0) :
    (∫ s in (0 : ℝ)..t, Real.exp (a * (t - s))) = (1 - Real.exp (a * t)) / (-a) := by
  let F : ℝ → ℝ := fun s ↦ -Real.exp (a * (t - s)) / a
  have hderiv : ∀ s ∈ uIcc 0 t, HasDerivAt F (Real.exp (a * (t - s))) s := fun s _ ↦ by
    have h1 : HasDerivAt (fun r ↦ a * (t - r)) (-a) s := by
      simpa using ((hasDerivAt_id s).const_sub t).const_mul a
    exact (h1.exp.neg.div_const a).congr_deriv (by field_simp [ha])
  have hint : IntervalIntegrable (fun s ↦ Real.exp (a * (t - s))) volume 0 t :=
    Continuous.intervalIntegrable (by fun_prop) 0 t
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  dsimp [F]
  rw [sub_self, mul_zero, Real.exp_zero, sub_zero]
  field_simp [ha]; ring

private lemma integral_exp_mul_sub_le {a t : ℝ} (ha : a < 0) :
    (∫ s in (0 : ℝ)..t, Real.exp (a * (t - s))) ≤ 1 / (-a) := by
  rw [integral_exp_mul_sub ha.ne]
  exact div_le_div_of_nonneg_right (by linarith [Real.exp_pos (a * t)]) (by linarith)

private lemma continuous_duhamelIntegrand (σk : ℝ) (c : Ici (0 : ℝ) →ᵇ ℂ) :
    Continuous (fun s : ℝ ↦ (Real.exp (-(σk * s)) : ℂ) * c ⟨max s 0, le_max_right _ _⟩) := by
  refine (Complex.continuous_ofReal.comp ((continuous_const.mul continuous_id).neg.rexp)).mul ?_
  exact c.continuous.comp (Continuous.subtype_mk (continuous_id.max continuous_const) _)

private lemma duhamelModeFun_eq_mul_integral (σk : ℝ) (c : Ici (0 : ℝ) →ᵇ ℂ) (t : Ici (0 : ℝ)) :
    (∫ s in (0 : ℝ)..t.1, (Real.exp (σk * (t.1 - s)) : ℂ) * c ⟨max s 0, le_max_right _ _⟩) =
      (Real.exp (σk * t.1) : ℂ) * ∫ s in (0 : ℝ)..t.1,
        (Real.exp (-(σk * s)) : ℂ) * c ⟨max s 0, le_max_right _ _⟩ := by
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  have hexp : σk * (t.1 - s) = σk * t.1 + -(σk * s) := by ring
  rw [hexp, Real.exp_add, Complex.ofReal_mul, mul_assoc]

private lemma continuous_duhamelModeFun (σk : ℝ) (c : Ici (0 : ℝ) →ᵇ ℂ) :
    Continuous (fun t : Ici (0 : ℝ) ↦ ∫ s in (0 : ℝ)..t.1,
      (Real.exp (σk * (t.1 - s)) : ℂ) * c ⟨max s 0, le_max_right _ _⟩) := by
  simp_rw [duhamelModeFun_eq_mul_integral]
  refine (Complex.continuous_ofReal.comp
    ((continuous_const.mul continuous_subtype_val).rexp)).mul ?_
  have hint : ∀ a b, IntervalIntegrable
      (fun s : ℝ ↦ (Real.exp (-(σk * s)) : ℂ) * c ⟨max s 0, le_max_right _ _⟩) volume a b :=
    fun a b ↦ (continuous_duhamelIntegrand σk c).intervalIntegrable a b
  exact (intervalIntegral.continuous_primitive hint 0).comp continuous_subtype_val

private lemma norm_duhamelModeFun_le {σk : ℝ} (hσk : σk < 0) (c : Ici (0 : ℝ) →ᵇ ℂ)
    (t : Ici (0 : ℝ)) :
    ‖∫ s in (0 : ℝ)..t.1, (Real.exp (σk * (t.1 - s)) : ℂ) *
        c ⟨max s 0, le_max_right _ _⟩‖ ≤ ‖c‖ / (-σk) := by
  have hint_norm : IntervalIntegrable (fun s ↦ ‖(Real.exp (σk * (t.1 - s)) : ℂ) *
      c ⟨max s 0, le_max_right _ _⟩‖) volume 0 t.1 :=
    ((Complex.continuous_ofReal.comp
      ((continuous_const.mul (continuous_const.sub continuous_id)).rexp)).mul
      (c.continuous.comp (Continuous.subtype_mk
        (continuous_id.max continuous_const) _))).norm.intervalIntegrable 0 t.1
  have hint_maj : IntervalIntegrable (fun s ↦ Real.exp (σk * (t.1 - s)) * ‖c‖) volume 0 t.1 :=
    ((continuous_const.mul (continuous_const.sub continuous_id)).rexp.mul
      continuous_const).intervalIntegrable 0 t.1
  calc ‖∫ s in (0 : ℝ)..t.1, (Real.exp (σk * (t.1 - s)) : ℂ) *
          c ⟨max s 0, le_max_right _ _⟩‖
      ≤ ∫ s in (0 : ℝ)..t.1,
          ‖(Real.exp (σk * (t.1 - s)) : ℂ) * c ⟨max s 0, le_max_right _ _⟩‖ :=
        intervalIntegral.norm_integral_le_integral_norm t.2
    _ ≤ ∫ s in (0 : ℝ)..t.1, Real.exp (σk * (t.1 - s)) * ‖c‖ := by
        refine intervalIntegral.integral_mono_on t.2 hint_norm hint_maj fun s _ ↦ ?_
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
        exact mul_le_mul_of_nonneg_left (c.norm_coe_le_norm _) (Real.exp_pos _).le
    _ = (∫ s in (0 : ℝ)..t.1, Real.exp (σk * (t.1 - s))) * ‖c‖ :=
        intervalIntegral.integral_mul_const ‖c‖ _
    _ ≤ (1 / (-σk)) * ‖c‖ :=
        mul_le_mul_of_nonneg_right (integral_exp_mul_sub_le hσk) (norm_nonneg c)
    _ = ‖c‖ / (-σk) := by ring

private lemma summable_duhamel (A : Set (Fin d → ℤ)) {σ : (Fin d → ℤ) → ℝ} {K₁ : ℝ}
    (hK₁ : 0 ≤ K₁) (hσ_neg : ∀ k ∉ A, σ k < 0)
    (hσ_bound : ∀ k ∉ A, (1 + (duchonRobertL1Norm k : ℝ)) / (-σ k) ≤ K₁)
    (h : DuchonRobertSpacetime d ρ m) :
    Summable fun k : Fin d → ℤ ↦
      ‖let := Classical.propDecidable (k ∈ A)
        if hk : k ∈ A then (0 : Ici (0 : ℝ) →ᵇ ℂ)
        else BoundedContinuousFunction.ofNormedAddCommGroup
          (fun t : Ici (0 : ℝ) ↦ ∫ s in (0 : ℝ)..t.1,
            (Real.exp (σ k * (t.1 - s)) : ℂ) * h.coeff k ⟨max s 0, le_max_right _ _⟩)
          (continuous_duhamelModeFun (σ k) (h.coeff k))
          (‖h.coeff k‖ / (-σ k))
          (norm_duhamelModeFun_le (hσ_neg k hk) (h.coeff k))‖ *
        duchonRobertWeight d ρ (m + 1) k := by
  refine Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg (norm_nonneg _)
      (duchonRobertWeight_nonneg _ _ _ _)) (fun k ↦ ?_)
    (h.summable_norm_mul_weight.mul_left K₁)
  by_cases hk : k ∈ A
  · simp [hk, mul_nonneg hK₁ (mul_nonneg (norm_nonneg _) (duchonRobertWeight_nonneg _ _ _ k))]
  · simp only [hk, ↓reduceDIte]
    have hmode := BoundedContinuousFunction.norm_ofNormedAddCommGroup_le
      (continuous_duhamelModeFun (σ k) (h.coeff k))
      (div_nonneg (norm_nonneg _) (by linarith [hσ_neg k hk]))
      (norm_duhamelModeFun_le (hσ_neg k hk) (h.coeff k))
    refine (mul_le_mul_of_nonneg_right hmode (duchonRobertWeight_nonneg d ρ (m + 1) k)).trans ?_
    rw [duchonRobertWeight_succ]
    calc (‖h.coeff k‖ / (-σ k)) * ((1 + (duchonRobertL1Norm k : ℝ)) * duchonRobertWeight d ρ m k)
        = ((1 + (duchonRobertL1Norm k : ℝ)) / (-σ k)) *
            (‖h.coeff k‖ * duchonRobertWeight d ρ m k) := by ring
      _ ≤ K₁ * (‖h.coeff k‖ * duchonRobertWeight d ρ m k) :=
          mul_le_mul_of_nonneg_right (hσ_bound k hk)
            (mul_nonneg (norm_nonneg _) (duchonRobertWeight_nonneg d ρ m k))

private lemma duhamelModeFun_add (σk : ℝ) (c₁ c₂ : Ici (0 : ℝ) →ᵇ ℂ) (t : Ici (0 : ℝ)) :
    (∫ s in (0 : ℝ)..t.1,
        (Real.exp (σk * (t.1 - s)) : ℂ) * (c₁ + c₂) ⟨max s 0, le_max_right _ _⟩) =
      (∫ s in (0 : ℝ)..t.1,
          (Real.exp (σk * (t.1 - s)) : ℂ) * c₁ ⟨max s 0, le_max_right _ _⟩) +
        (∫ s in (0 : ℝ)..t.1,
          (Real.exp (σk * (t.1 - s)) : ℂ) * c₂ ⟨max s 0, le_max_right _ _⟩) := by
  simp only [add_apply, mul_add]
  refine intervalIntegral.integral_add ?_ ?_
  · exact ((Complex.continuous_ofReal.comp
      ((continuous_const.mul (continuous_const.sub continuous_id)).rexp)).mul
      (c₁.continuous.comp (Continuous.subtype_mk
        (continuous_id.max continuous_const) _))).intervalIntegrable 0 t.1
  · exact ((Complex.continuous_ofReal.comp
      ((continuous_const.mul (continuous_const.sub continuous_id)).rexp)).mul
      (c₂.continuous.comp (Continuous.subtype_mk
        (continuous_id.max continuous_const) _))).intervalIntegrable 0 t.1

private lemma duhamelModeFun_smul (σk : ℝ) (r : ℂ) (c : Ici (0 : ℝ) →ᵇ ℂ) (t : Ici (0 : ℝ)) :
    (∫ s in (0 : ℝ)..t.1,
        (Real.exp (σk * (t.1 - s)) : ℂ) * (r • c) ⟨max s 0, le_max_right _ _⟩) =
      r * ∫ s in (0 : ℝ)..t.1,
        (Real.exp (σk * (t.1 - s)) : ℂ) * c ⟨max s 0, le_max_right _ _⟩ := by
  simp only [smul_apply, smul_eq_mul, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun s _ ↦ by ring

/-- The parabolic Duhamel operator
$I^+ \colon \mathcal{B}_\rho^m([0, \infty) \times \mathbb{T}^d) \to
\mathcal{B}_\rho^{m+1}([0, \infty) \times \mathbb{T}^d)$ defined modewise by
$(I^+ h)_k(t) = \mathbf{1}_{A^\complement}(k) \int_0^t e^{\sigma(k)(t - s)} h_k(s)\,ds$. -/
def duchonRobertDuhamel (A : Set (Fin d → ℤ)) {σ : (Fin d → ℤ) → ℝ} {K₁ : ℝ}
    (hK₁ : 0 ≤ K₁) (hσ_neg : ∀ k ∉ A, σ k < 0)
    (hσ_bound : ∀ k ∉ A, (1 + (duchonRobertL1Norm k : ℝ)) / (-σ k) ≤ K₁) :
    DuchonRobertSpacetime d ρ m →L[ℂ] DuchonRobertSpacetime d ρ (m + 1) :=
  LinearMap.mkContinuous
    { toFun := fun h ↦ DuchonRobertSpacetime.ofCoeff
        (fun k ↦
          let := Classical.propDecidable (k ∈ A)
          if hk : k ∈ A then 0 else
            BoundedContinuousFunction.ofNormedAddCommGroup
              (fun t : Ici (0 : ℝ) ↦ ∫ s in (0 : ℝ)..t.1,
                (Real.exp (σ k * (t.1 - s)) : ℂ) * h.coeff k ⟨max s 0, le_max_right _ _⟩)
              (by exact continuous_duhamelModeFun (σ k) (h.coeff k))
              (‖h.coeff k‖ / (-σ k))
              (by exact norm_duhamelModeFun_le (hσ_neg k hk) (h.coeff k)))
        (by exact summable_duhamel A hK₁ hσ_neg hσ_bound h)
      map_add' := fun h₁ h₂ ↦ by
        apply DuchonRobertSpacetime.ext_coeff; intro k; ext t
        by_cases hk : k ∈ A
        · simp [hk]
        · simp only [DuchonRobertSpacetime.coeff_ofCoeff, DuchonRobertSpacetime.coeff_add,
            hk, ↓reduceDIte, BoundedContinuousFunction.coe_ofNormedAddCommGroup]
          exact duhamelModeFun_add (σ k) (h₁.coeff k) (h₂.coeff k) t
      map_smul' := fun c h ↦ by
        apply DuchonRobertSpacetime.ext_coeff; intro k; ext t
        by_cases hk : k ∈ A
        · simp [hk]
        · simp only [DuchonRobertSpacetime.coeff_ofCoeff, RingHom.id_apply,
            DuchonRobertSpacetime.coeff_smul, hk, ↓reduceDIte,
            BoundedContinuousFunction.coe_ofNormedAddCommGroup]
          exact duhamelModeFun_smul (σ k) c (h.coeff k) t }
    K₁
    fun h ↦ by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [← DuchonRobertSpacetime.tsum_norm_mul_weight, ← h.tsum_norm_mul_weight, ← tsum_mul_left]
      refine (DuchonRobertSpacetime.ofCoeff _ _).summable_norm_mul_weight.tsum_le_tsum
        (fun k ↦ ?_) (h.summable_norm_mul_weight.mul_left K₁)
      rw [DuchonRobertSpacetime.coeff_ofCoeff]
      by_cases hk : k ∈ A
      · simp [hk, mul_nonneg hK₁ (mul_nonneg (norm_nonneg _) (duchonRobertWeight_nonneg _ _ _ k))]
      · simp only [hk, ↓reduceDIte]
        have hmode := BoundedContinuousFunction.norm_ofNormedAddCommGroup_le
          (continuous_duhamelModeFun (σ k) (h.coeff k))
          (div_nonneg (norm_nonneg _) (by linarith [hσ_neg k hk]))
          (norm_duhamelModeFun_le (hσ_neg k hk) (h.coeff k))
        refine (mul_le_mul_of_nonneg_right hmode (duchonRobertWeight_nonneg d ρ (m + 1) k)).trans
          ?_
        rw [duchonRobertWeight_succ]
        calc (‖h.coeff k‖ / (-σ k)) *
                ((1 + (duchonRobertL1Norm k : ℝ)) * duchonRobertWeight d ρ m k)
            = ((1 + (duchonRobertL1Norm k : ℝ)) / (-σ k)) *
                (‖h.coeff k‖ * duchonRobertWeight d ρ m k) := by ring
          _ ≤ K₁ * (‖h.coeff k‖ * duchonRobertWeight d ρ m k) :=
              mul_le_mul_of_nonneg_right (hσ_bound k hk)
                (mul_nonneg (norm_nonneg _) (duchonRobertWeight_nonneg d ρ m k))

@[simp, grind =] theorem coeff_duchonRobertDuhamel_apply (A : Set (Fin d → ℤ))
    {σ : (Fin d → ℤ) → ℝ} {K₁ : ℝ} (hK₁ : 0 ≤ K₁) (hσ_neg : ∀ k ∉ A, σ k < 0)
    (hσ_bound : ∀ k ∉ A, (1 + (duchonRobertL1Norm k : ℝ)) / (-σ k) ≤ K₁)
    (h : DuchonRobertSpacetime d ρ m) (k : Fin d → ℤ) (t : Ici (0 : ℝ)) :
    (duchonRobertDuhamel A hK₁ hσ_neg hσ_bound h).coeff k t =
      Aᶜ.indicator (fun l ↦ ∫ s in (0 : ℝ)..t.1,
        (Real.exp (σ l * (t.1 - s)) : ℂ) * h.coeff l ⟨max s 0, le_max_right _ _⟩) k := by
  simp only [duchonRobertDuhamel, LinearMap.mkContinuous_apply,
    LinearMap.coe_mk, AddHom.coe_mk, DuchonRobertSpacetime.coeff_ofCoeff]
  by_cases hk : k ∈ A
  · simp [hk]
  · simp [hk]

/-- When `k ∈ A`, the `k`-th coefficient of `duchonRobertDuhamel` vanishes identically. -/
theorem coeff_duchonRobertDuhamel_apply_of_mem (A : Set (Fin d → ℤ)) {σ : (Fin d → ℤ) → ℝ}
    {K₁ : ℝ} (hK₁ : 0 ≤ K₁) (hσ_neg : ∀ k ∉ A, σ k < 0)
    (hσ_bound : ∀ k ∉ A, (1 + (duchonRobertL1Norm k : ℝ)) / (-σ k) ≤ K₁)
    (h : DuchonRobertSpacetime d ρ m) {k : Fin d → ℤ} (hk : k ∈ A) (t : Ici (0 : ℝ)) :
    (duchonRobertDuhamel A hK₁ hσ_neg hσ_bound h).coeff k t = 0 := by
  simp [hk]

/-- When `k ∉ A`, the `k`-th coefficient of `duchonRobertDuhamel` is the modewise Duhamel integral.
-/
theorem coeff_duchonRobertDuhamel_apply_of_notMem (A : Set (Fin d → ℤ)) {σ : (Fin d → ℤ) → ℝ}
    {K₁ : ℝ} (hK₁ : 0 ≤ K₁) (hσ_neg : ∀ k ∉ A, σ k < 0)
    (hσ_bound : ∀ k ∉ A, (1 + (duchonRobertL1Norm k : ℝ)) / (-σ k) ≤ K₁)
    (h : DuchonRobertSpacetime d ρ m) {k : Fin d → ℤ} (hk : k ∉ A) (t : Ici (0 : ℝ)) :
    (duchonRobertDuhamel A hK₁ hσ_neg hσ_bound h).coeff k t =
      ∫ s in (0 : ℝ)..t.1,
        (Real.exp (σ k * (t.1 - s)) : ℂ) * h.coeff k ⟨max s 0, le_max_right _ _⟩ := by
  simp [hk]

/-- `duchonRobertDuhamel` depends only on `modeProj Aᶜ h`. -/
@[simp] theorem duchonRobertDuhamel_modeProj_compl (A : Set (Fin d → ℤ))
    {σ : (Fin d → ℤ) → ℝ} {K₁ : ℝ} (hK₁ : 0 ≤ K₁) (hσ_neg : ∀ k ∉ A, σ k < 0)
    (hσ_bound : ∀ k ∉ A, (1 + (duchonRobertL1Norm k : ℝ)) / (-σ k) ≤ K₁)
    (h : DuchonRobertSpacetime d ρ m) :
    duchonRobertDuhamel A hK₁ hσ_neg hσ_bound (DuchonRobertSpacetime.modeProj Aᶜ h) =
      duchonRobertDuhamel A hK₁ hσ_neg hσ_bound h := by
  apply DuchonRobertSpacetime.ext_coeff; intro k; ext t
  by_cases hk : k ∈ A
  · simp [hk]
  · have hmem : k ∈ Aᶜ := hk
    simp only [coeff_duchonRobertDuhamel_apply_of_notMem _ _ _ _ _ hk]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    rw [DuchonRobertSpacetime.coeff_modeProj, Set.indicator_of_mem hmem]

/-- The range of `duchonRobertDuhamel` lies inside the projected space `modeProj Aᶜ`. -/
@[simp] theorem modeProj_compl_duchonRobertDuhamel (A : Set (Fin d → ℤ))
    {σ : (Fin d → ℤ) → ℝ} {K₁ : ℝ} (hK₁ : 0 ≤ K₁) (hσ_neg : ∀ k ∉ A, σ k < 0)
    (hσ_bound : ∀ k ∉ A, (1 + (duchonRobertL1Norm k : ℝ)) / (-σ k) ≤ K₁)
    (h : DuchonRobertSpacetime d ρ m) :
    DuchonRobertSpacetime.modeProj Aᶜ (duchonRobertDuhamel A hK₁ hσ_neg hσ_bound h) =
      duchonRobertDuhamel A hK₁ hσ_neg hσ_bound h := by
  apply DuchonRobertSpacetime.ext_coeff; intro k; ext t
  by_cases hk : k ∈ A <;> simp [hk]

/-- At initial time `t = 0`, `(duchonRobertDuhamel ... h).slice ⟨0, le_rfl⟩ = 0`. -/
@[simp] theorem slice_duchonRobertDuhamel_zero (A : Set (Fin d → ℤ))
    {σ : (Fin d → ℤ) → ℝ} {K₁ : ℝ} (hK₁ : 0 ≤ K₁) (hσ_neg : ∀ k ∉ A, σ k < 0)
    (hσ_bound : ∀ k ∉ A, (1 + (duchonRobertL1Norm k : ℝ)) / (-σ k) ≤ K₁)
    (h : DuchonRobertSpacetime d ρ m) :
    (duchonRobertDuhamel A hK₁ hσ_neg hσ_bound h).slice ⟨0, le_rfl⟩ = 0 := by
  apply space_ext_coeff; intro k
  rw [DuchonRobertSpacetime.coeff_slice, coeff_duchonRobertDuhamel_apply]
  by_cases hk : k ∈ A <;> simp [hk]

/-- Norm bound `‖I⁺ h‖ ≤ K₁ * ‖modeProj Aᶜ h‖`. -/
theorem norm_duchonRobertDuhamel_le (A : Set (Fin d → ℤ)) {σ : (Fin d → ℤ) → ℝ} {K₁ : ℝ}
    (hK₁ : 0 ≤ K₁) (hσ_neg : ∀ k ∉ A, σ k < 0)
    (hσ_bound : ∀ k ∉ A, (1 + (duchonRobertL1Norm k : ℝ)) / (-σ k) ≤ K₁)
    (h : DuchonRobertSpacetime d ρ m) :
    ‖duchonRobertDuhamel A hK₁ hσ_neg hσ_bound h‖ ≤
      K₁ * ‖DuchonRobertSpacetime.modeProj Aᶜ h‖ := by
  rw [← duchonRobertDuhamel_modeProj_compl A hK₁ hσ_neg hσ_bound h]
  have hop : ‖duchonRobertDuhamel (d := d) (ρ := ρ) (m := m) A hK₁ hσ_neg hσ_bound‖ ≤ K₁ :=
    ContinuousLinearMap.opNorm_le_bound _ hK₁ fun g ↦ by
      rw [← DuchonRobertSpacetime.tsum_norm_mul_weight, ← g.tsum_norm_mul_weight, ← tsum_mul_left]
      refine (duchonRobertDuhamel A hK₁ hσ_neg hσ_bound g).summable_norm_mul_weight.tsum_le_tsum
        (fun k ↦ ?_) (g.summable_norm_mul_weight.mul_left K₁)
      simp only [duchonRobertDuhamel,
        LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk,
        DuchonRobertSpacetime.coeff_ofCoeff]
      by_cases hk : k ∈ A
      · simp [hk, mul_nonneg hK₁ (mul_nonneg (norm_nonneg _) (duchonRobertWeight_nonneg _ _ _ k))]
      · simp only [hk, ↓reduceDIte]
        have hmode := BoundedContinuousFunction.norm_ofNormedAddCommGroup_le
          (continuous_duhamelModeFun (σ k) (g.coeff k))
          (div_nonneg (norm_nonneg _) (by linarith [hσ_neg k hk]))
          (norm_duhamelModeFun_le (hσ_neg k hk) (g.coeff k))
        refine (mul_le_mul_of_nonneg_right hmode (duchonRobertWeight_nonneg d ρ (m + 1) k)).trans
          ?_
        rw [duchonRobertWeight_succ]
        calc (‖g.coeff k‖ / (-σ k)) *
                ((1 + (duchonRobertL1Norm k : ℝ)) * duchonRobertWeight d ρ m k)
            = ((1 + (duchonRobertL1Norm k : ℝ)) / (-σ k)) *
                (‖g.coeff k‖ * duchonRobertWeight d ρ m k) := by ring
          _ ≤ K₁ * (‖g.coeff k‖ * duchonRobertWeight d ρ m k) :=
              mul_le_mul_of_nonneg_right (hσ_bound k hk)
                (mul_nonneg (norm_nonneg _) (duchonRobertWeight_nonneg d ρ m k))
  exact ((duchonRobertDuhamel A hK₁ hσ_neg hσ_bound).le_opNorm _).trans
    (mul_le_mul_of_nonneg_right hop (norm_nonneg _))

/-- Norm bound `‖I⁺ h‖ ≤ K₁ * ‖h‖`. -/
theorem norm_duchonRobertDuhamel_le_mul (A : Set (Fin d → ℤ)) {σ : (Fin d → ℤ) → ℝ} {K₁ : ℝ}
    (hK₁ : 0 ≤ K₁) (hσ_neg : ∀ k ∉ A, σ k < 0)
    (hσ_bound : ∀ k ∉ A, (1 + (duchonRobertL1Norm k : ℝ)) / (-σ k) ≤ K₁)
    (h : DuchonRobertSpacetime d ρ m) :
    ‖duchonRobertDuhamel A hK₁ hσ_neg hσ_bound h‖ ≤ K₁ * ‖h‖ :=
  (norm_duchonRobertDuhamel_le A hK₁ hσ_neg hσ_bound h).trans
    (mul_le_mul_of_nonneg_left (DuchonRobertSpacetime.norm_modeProj_le Aᶜ h) hK₁)

/-- Operator norm bound `‖duchonRobertDuhamel A hK₁ hσ_neg hσ_bound‖ ≤ K₁`. -/
theorem opNorm_duchonRobertDuhamel_le (A : Set (Fin d → ℤ)) {σ : (Fin d → ℤ) → ℝ} {K₁ : ℝ}
    (hK₁ : 0 ≤ K₁) (hσ_neg : ∀ k ∉ A, σ k < 0)
    (hσ_bound : ∀ k ∉ A, (1 + (duchonRobertL1Norm k : ℝ)) / (-σ k) ≤ K₁) :
    ‖duchonRobertDuhamel (d := d) (ρ := ρ) (m := m) A hK₁ hσ_neg hσ_bound‖ ≤ K₁ :=
  ContinuousLinearMap.opNorm_le_bound _ hK₁ (norm_duchonRobertDuhamel_le_mul A hK₁ hσ_neg hσ_bound)

/-- Bielecki finite-horizon seminorm bound for `duchonRobertDuhamel` on `[0, T]`:
`bieleckiNorm T Λ (I⁺ h) ≤ M_Λ * bieleckiNorm T Λ (modeProj Aᶜ h)`. -/
theorem bieleckiNorm_duchonRobertDuhamel_le (A : Set (Fin d → ℤ)) {σ : (Fin d → ℤ) → ℝ}
    {K₁ : ℝ} (hK₁ : 0 ≤ K₁) (hσ_neg : ∀ k ∉ A, σ k < 0)
    (hσ_bound : ∀ k ∉ A, (1 + (duchonRobertL1Norm k : ℝ)) / (-σ k) ≤ K₁)
    (T : ℝ) {Λ M_Λ : ℝ} (hΛ : 0 ≤ Λ) (hM_Λ : 0 ≤ M_Λ)
    (hσ_Λ : ∀ k ∉ A, (1 + (duchonRobertL1Norm k : ℝ)) / (-σ k + Λ) ≤ M_Λ)
    (h : DuchonRobertSpacetime d ρ m) :
    DuchonRobertSpacetime.bieleckiNorm T Λ (duchonRobertDuhamel A hK₁ hσ_neg hσ_bound h) ≤
      M_Λ * DuchonRobertSpacetime.bieleckiNorm T Λ (DuchonRobertSpacetime.modeProj Aᶜ h) := by
  let g := duchonRobertDuhamel A hK₁ hσ_neg hσ_bound h
  change DuchonRobertSpacetime.bieleckiNorm T Λ g ≤ _
  rw [DuchonRobertSpacetime.bieleckiNorm_def, DuchonRobertSpacetime.bieleckiNorm_def,
    ← tsum_mul_left]
  refine (DuchonRobertSpacetime.summable_bieleckiNorm T Λ g).tsum_le_tsum (fun k ↦ ?_)
    ((DuchonRobertSpacetime.summable_bieleckiNorm T Λ _).mul_left M_Λ)
  by_cases hk : k ∈ A
  · have hgk_zero : g.coeff k = 0 := by
      ext t; exact coeff_duchonRobertDuhamel_apply_of_mem A hK₁ hσ_neg hσ_bound h hk t
    rw [hgk_zero, DuchonRobertSpacetime.bieleckiModeSup_zero, mul_zero]
    exact mul_nonneg hM_Λ (mul_nonneg (duchonRobertWeight_nonneg _ _ _ k)
      (DuchonRobertSpacetime.bieleckiModeSup_nonneg _ _ _))
  · have hmem : k ∈ Aᶜ := hk
    have ha_neg : σ k - Λ < 0 := by linarith [hσ_neg k hk]
    have hsup : DuchonRobertSpacetime.bieleckiModeSup T Λ (g.coeff k) ≤
        DuchonRobertSpacetime.bieleckiModeSup T Λ (h.coeff k) / (-σ k + Λ) := by
      refine DuchonRobertSpacetime.bieleckiModeSup_le
        (div_nonneg (DuchonRobertSpacetime.bieleckiModeSup_nonneg _ _ _) (by linarith))
        fun t ht htT ↦ ?_
      have hgk_eq : g.coeff k ⟨t, ht⟩ = ∫ s in (0 : ℝ)..t,
          (Real.exp (σ k * (t - s)) : ℂ) * h.coeff k ⟨max s 0, le_max_right _ _⟩ :=
        coeff_duchonRobertDuhamel_apply_of_notMem A hK₁ hσ_neg hσ_bound h hk ⟨t, ht⟩
      have hint_norm : IntervalIntegrable (fun s ↦ ‖(Real.exp (σ k * (t - s)) : ℂ) *
          h.coeff k ⟨max s 0, le_max_right _ _⟩‖) volume 0 t :=
        ((Complex.continuous_ofReal.comp
          ((continuous_const.mul (continuous_const.sub continuous_id)).rexp)).mul
          ((h.coeff k).continuous.comp (Continuous.subtype_mk
            (continuous_id.max continuous_const) _))).norm.intervalIntegrable 0 t
      have hint_maj : IntervalIntegrable (fun s ↦ Real.exp ((σ k - Λ) * (t - s)) *
          DuchonRobertSpacetime.bieleckiModeSup T Λ (h.coeff k)) volume 0 t :=
        ((continuous_const.mul (continuous_const.sub continuous_id)).rexp.mul
          continuous_const).intervalIntegrable 0 t
      have hnorm_le : Real.exp (-Λ * t) * ‖g.coeff k ⟨t, ht⟩‖ ≤
          ∫ s in (0 : ℝ)..t, Real.exp (-Λ * t) *
            ‖(Real.exp (σ k * (t - s)) : ℂ) * h.coeff k ⟨max s 0, le_max_right _ _⟩‖ := by
        rw [intervalIntegral.integral_const_mul, hgk_eq]
        exact mul_le_mul_of_nonneg_left (intervalIntegral.norm_integral_le_integral_norm ht)
          (Real.exp_pos _).le
      have hpt_le : ∫ s in (0 : ℝ)..t, Real.exp (-Λ * t) *
            ‖(Real.exp (σ k * (t - s)) : ℂ) * h.coeff k ⟨max s 0, le_max_right _ _⟩‖ ≤
          ∫ s in (0 : ℝ)..t, Real.exp ((σ k - Λ) * (t - s)) *
            DuchonRobertSpacetime.bieleckiModeSup T Λ (h.coeff k) := by
        refine intervalIntegral.integral_mono_on ht (hint_norm.const_mul _) hint_maj fun s hs ↦ ?_
        have hs0 : 0 ≤ s := hs.1
        have hsT : s ∈ Icc (0 : ℝ) T := ⟨hs0, hs.2.trans htT⟩
        have hmax : (⟨max s 0, le_max_right _ _⟩ : Ici (0 : ℝ)) = ⟨s, hs0⟩ :=
          Subtype.ext (max_eq_left hs0)
        have hexp : Real.exp (-Λ * t) * Real.exp (σ k * (t - s)) =
            Real.exp ((σ k - Λ) * (t - s)) * Real.exp (-Λ * s) := by
          rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, ← mul_assoc,
          hexp, mul_assoc, hmax]
        exact mul_le_mul_of_nonneg_left
          (DuchonRobertSpacetime.exp_neg_mul_norm_le_bieleckiModeSup Λ hsT hs0)
          (Real.exp_pos _).le
      have hint_val : ∫ s in (0 : ℝ)..t, Real.exp ((σ k - Λ) * (t - s)) *
            DuchonRobertSpacetime.bieleckiModeSup T Λ (h.coeff k) ≤
          DuchonRobertSpacetime.bieleckiModeSup T Λ (h.coeff k) / (-σ k + Λ) := by
        rw [intervalIntegral.integral_mul_const]
        have hsub := integral_exp_mul_sub_le ha_neg (t := t)
        rw [show -(σ k - Λ) = -σ k + Λ by ring] at hsub
        calc (∫ s in (0 : ℝ)..t, Real.exp ((σ k - Λ) * (t - s))) *
              DuchonRobertSpacetime.bieleckiModeSup T Λ (h.coeff k)
            ≤ (1 / (-σ k + Λ)) *
                DuchonRobertSpacetime.bieleckiModeSup T Λ (h.coeff k) :=
              mul_le_mul_of_nonneg_right hsub
                (DuchonRobertSpacetime.bieleckiModeSup_nonneg _ _ _)
          _ = _ := by ring
      exact hnorm_le.trans (hpt_le.trans hint_val)
    have hmul := mul_le_mul_of_nonneg_left hsup (duchonRobertWeight_nonneg d ρ (m + 1) k)
    refine hmul.trans ?_
    rw [duchonRobertWeight_succ, DuchonRobertSpacetime.coeff_modeProj, Set.indicator_of_mem hmem]
    calc (1 + (duchonRobertL1Norm k : ℝ)) * duchonRobertWeight d ρ m k *
          (DuchonRobertSpacetime.bieleckiModeSup T Λ (h.coeff k) / (-σ k + Λ))
        = ((1 + (duchonRobertL1Norm k : ℝ)) / (-σ k + Λ)) *
            (duchonRobertWeight d ρ m k *
              DuchonRobertSpacetime.bieleckiModeSup T Λ (h.coeff k)) := by ring
      _ ≤ M_Λ * (duchonRobertWeight d ρ m k *
            DuchonRobertSpacetime.bieleckiModeSup T Λ (h.coeff k)) :=
          mul_le_mul_of_nonneg_right (hσ_Λ k hk) (mul_nonneg (duchonRobertWeight_nonneg _ _ _ k)
            (DuchonRobertSpacetime.bieleckiModeSup_nonneg _ _ _))

/-- Bielecki finite-horizon seminorm bound `bieleckiNorm T Λ (I⁺ h) ≤ M_Λ * bieleckiNorm T Λ h`.
-/
theorem bieleckiNorm_duchonRobertDuhamel_le_mul (A : Set (Fin d → ℤ)) {σ : (Fin d → ℤ) → ℝ}
    {K₁ : ℝ} (hK₁ : 0 ≤ K₁) (hσ_neg : ∀ k ∉ A, σ k < 0)
    (hσ_bound : ∀ k ∉ A, (1 + (duchonRobertL1Norm k : ℝ)) / (-σ k) ≤ K₁)
    (T : ℝ) {Λ M_Λ : ℝ} (hΛ : 0 ≤ Λ) (hM_Λ : 0 ≤ M_Λ)
    (hσ_Λ : ∀ k ∉ A, (1 + (duchonRobertL1Norm k : ℝ)) / (-σ k + Λ) ≤ M_Λ)
    (h : DuchonRobertSpacetime d ρ m) :
    DuchonRobertSpacetime.bieleckiNorm T Λ (duchonRobertDuhamel A hK₁ hσ_neg hσ_bound h) ≤
      M_Λ * DuchonRobertSpacetime.bieleckiNorm T Λ h :=
  (bieleckiNorm_duchonRobertDuhamel_le A hK₁ hσ_neg hσ_bound T hΛ hM_Λ hσ_Λ h).trans
    (mul_le_mul_of_nonneg_left (DuchonRobertSpacetime.bieleckiNorm_modeProj_le T Λ Aᶜ h) hM_Λ)

/-- Continuity of the Duhamel Bochner integrand `s ↦ S (max (t - s) 0) (h.slice (max s 0))` in
`DuchonRobertSpace d ρ m`. -/
theorem continuous_duchonRobertSemigroup_slice (σ : (Fin d → ℤ) → ℝ) {C : ℝ} (hσ : ∀ k, σ k ≤ C)
    (h : DuchonRobertSpacetime d ρ m) (t : Ici (0 : ℝ)) :
    Continuous (fun s : ℝ ↦ duchonRobertSemigroup σ hσ (max (t.1 - s) 0) (le_max_right _ _)
      (h.slice ⟨max s 0, le_max_right _ _⟩)) := by
  let τ : ℝ → Ici (0 : ℝ) := fun s ↦ ⟨max (t.1 - s) 0, le_max_right _ _⟩
  let u : ℝ → Ici (0 : ℝ) := fun s ↦ ⟨max s 0, le_max_right _ _⟩
  have hτ_cont : Continuous τ := Continuous.subtype_mk
    ((continuous_const.sub continuous_id).max continuous_const) _
  have hu_cont : Continuous u := Continuous.subtype_mk (continuous_id.max continuous_const) _
  rw [continuous_iff_continuousAt]
  intro s₀
  rw [Metric.continuousAt_iff]
  intro ε hε
  let M : ℝ := Real.exp (max C 0 * max (t.1 - s₀ + 1) 0)
  have hM_pos : 0 < M := Real.exp_pos _
  have hcont_slice : ContinuousAt (fun s ↦ h.slice (u s)) s₀ :=
    (h.continuous_slice.comp hu_cont).continuousAt
  have hcont_orb : ContinuousAt (fun s ↦ duchonRobertSemigroup σ hσ (τ s).1 (τ s).2
      (h.slice (u s₀))) s₀ :=
    ((continuous_duchonRobertSemigroup σ hσ (h.slice (u s₀))).comp hτ_cont).continuousAt
  obtain ⟨δ₁, hδ₁, hδ₁_lt⟩ := Metric.continuousAt_iff.1 hcont_slice (ε / (2 * M)) (by positivity)
  obtain ⟨δ₂, hδ₂, hδ₂_lt⟩ := Metric.continuousAt_iff.1 hcont_orb (ε / 2) (half_pos hε)
  refine ⟨min 1 (min δ₁ δ₂), lt_min zero_lt_one (lt_min hδ₁ hδ₂), fun {s} hs ↦ ?_⟩
  have hs1 : dist s s₀ < 1 := lt_of_lt_of_le hs (min_le_left _ _)
  have hsd1 : dist s s₀ < δ₁ := lt_of_lt_of_le hs ((min_le_right _ _).trans (min_le_left _ _))
  have hsd2 : dist s s₀ < δ₂ := lt_of_lt_of_le hs ((min_le_right _ _).trans (min_le_right _ _))
  have hτ_le : (τ s).1 ≤ max (t.1 - s₀ + 1) 0 := by
    have hds : |s - s₀| < 1 := by simpa only [Real.dist_eq] using hs1
    exact max_le_max_right 0 (by linarith [(abs_lt.1 hds).1])
  have hS_le : Real.exp (C * (τ s).1) ≤ M := by
    dsimp [M]; rw [Real.exp_le_exp]
    exact (mul_le_mul_of_nonneg_right (le_max_left C 0) (τ s).2).trans
      (mul_le_mul_of_nonneg_left hτ_le (le_max_right C 0))
  have hterm1 : ‖duchonRobertSemigroup σ hσ (τ s).1 (τ s).2 (h.slice (u s) - h.slice (u s₀))‖ <
      ε / 2 := by
    have h1 := (norm_duchonRobertSemigroup_le σ hσ (τ s).1 (τ s).2
      (h.slice (u s) - h.slice (u s₀))).trans
      (mul_le_mul_of_nonneg_right hS_le (norm_nonneg (h.slice (u s) - h.slice (u s₀))))
    have hslice_lt : ‖h.slice (u s) - h.slice (u s₀)‖ < ε / (2 * M) := by
      simpa only [dist_eq_norm] using hδ₁_lt hsd1
    have h2 : M * ‖h.slice (u s) - h.slice (u s₀)‖ < M * (ε / (2 * M)) :=
      mul_lt_mul_of_pos_left hslice_lt hM_pos
    have h3 : M * (ε / (2 * M)) = ε / 2 := by field_simp [hM_pos.ne']
    linarith
  have hterm2 : ‖duchonRobertSemigroup σ hσ (τ s).1 (τ s).2 (h.slice (u s₀)) -
      duchonRobertSemigroup σ hσ (τ s₀).1 (τ s₀).2 (h.slice (u s₀))‖ < ε / 2 := by
    simpa only [dist_eq_norm] using hδ₂_lt hsd2
  rw [dist_eq_norm]
  calc ‖duchonRobertSemigroup σ hσ (τ s).1 (τ s).2 (h.slice (u s)) -
          duchonRobertSemigroup σ hσ (τ s₀).1 (τ s₀).2 (h.slice (u s₀))‖
      = ‖duchonRobertSemigroup σ hσ (τ s).1 (τ s).2 (h.slice (u s) - h.slice (u s₀)) +
          (duchonRobertSemigroup σ hσ (τ s).1 (τ s).2 (h.slice (u s₀)) -
            duchonRobertSemigroup σ hσ (τ s₀).1 (τ s₀).2 (h.slice (u s₀)))‖ := by
          rw [map_sub]; abel_nf
    _ ≤ ‖duchonRobertSemigroup σ hσ (τ s).1 (τ s).2 (h.slice (u s) - h.slice (u s₀))‖ +
          ‖duchonRobertSemigroup σ hσ (τ s).1 (τ s).2 (h.slice (u s₀)) -
            duchonRobertSemigroup σ hσ (τ s₀).1 (τ s₀).2 (h.slice (u s₀))‖ := norm_add_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add hterm1 hterm2
    _ = ε := add_halves ε

/-- Interval integrability on `0..t.1` of `s ↦ S (max (t - s) 0) (h.slice (max s 0))` in
`DuchonRobertSpace d ρ m`. -/
theorem intervalIntegrable_duchonRobertSemigroup_slice (σ : (Fin d → ℤ) → ℝ) {C : ℝ}
    (hσ : ∀ k, σ k ≤ C) (h : DuchonRobertSpacetime d ρ m) (t : Ici (0 : ℝ)) :
    IntervalIntegrable (fun s : ℝ ↦ duchonRobertSemigroup σ hσ (max (t.1 - s) 0)
      (le_max_right _ _) (h.slice ⟨max s 0, le_max_right _ _⟩)) volume 0 t.1 :=
  (continuous_duchonRobertSemigroup_slice σ hσ h t).intervalIntegrable 0 t.1

/-- Bochner integral representation in `DuchonRobertSpace d ρ m`:
$(I^+ h)(\cdot, t) = \mathbb{P}_{A^\complement} \int_0^t S(t - s) h(\cdot, s)\,ds$. -/
theorem inclusion_slice_duchonRobertDuhamel (A : Set (Fin d → ℤ)) {σ : (Fin d → ℤ) → ℝ}
    {K₁ C : ℝ} (hK₁ : 0 ≤ K₁) (hσ_all : ∀ k, σ k ≤ C) (hσ_neg : ∀ k ∉ A, σ k < 0)
    (hσ_bound : ∀ k ∉ A, (1 + (duchonRobertL1Norm k : ℝ)) / (-σ k) ≤ K₁)
    (h : DuchonRobertSpacetime d ρ m) (t : Ici (0 : ℝ)) :
    duchonRobertInclusion le_rfl (Nat.le_succ m)
        ((duchonRobertDuhamel A hK₁ hσ_neg hσ_bound h).slice t) =
      duchonRobertModeProj Aᶜ (∫ s in (0 : ℝ)..t.1,
        duchonRobertSemigroup σ hσ_all (max (t.1 - s) 0) (le_max_right _ _)
          (h.slice ⟨max s 0, le_max_right _ _⟩)) := by
  let Φ : ℝ → DuchonRobertSpace d ρ m := fun s ↦
    duchonRobertSemigroup σ hσ_all (max (t.1 - s) 0) (le_max_right _ _)
      (h.slice ⟨max s 0, le_max_right _ _⟩)
  have hΦ_int : IntervalIntegrable Φ volume 0 t.1 :=
    intervalIntegrable_duchonRobertSemigroup_slice σ hσ_all h t
  apply space_ext_coeff; intro k
  let L : DuchonRobertSpace d ρ m →L[ℂ] ℂ :=
    (duchonRobertCoordCLM k).comp (duchonRobertModeProj Aᶜ)
  have hcomm := L.intervalIntegral_comp_comm hΦ_int
  have hrhs : (duchonRobertModeProj Aᶜ (∫ s in (0 : ℝ)..t.1, Φ s)).coeff k =
      L (∫ s in (0 : ℝ)..t.1, Φ s) := rfl
  rw [hrhs, ← hcomm, coeff_duchonRobertInclusion, DuchonRobertSpacetime.coeff_slice,
    coeff_duchonRobertDuhamel_apply]
  by_cases hk : k ∈ A
  · have hmem : k ∉ Aᶜ := by simpa using hk
    rw [Set.indicator_of_notMem hmem]
    symm
    calc (∫ s in (0 : ℝ)..t.1, L (Φ s))
        = ∫ _ in (0 : ℝ)..t.1, (0 : ℂ) := intervalIntegral.integral_congr fun _ _ ↦ by
            simp [L, hmem]
      _ = 0 := intervalIntegral.integral_zero
  · have hmem : k ∈ Aᶜ := hk
    rw [Set.indicator_of_mem hmem]
    symm
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [Set.uIcc_of_le t.2] at hs
    simp only [L, ContinuousLinearMap.comp_apply, duchonRobertCoordCLM_apply,
      coeff_duchonRobertModeProj, Set.indicator_of_mem hmem, Φ, coeff_duchonRobertSemigroup,
      DuchonRobertSpacetime.coeff_slice, max_eq_left (sub_nonneg.2 hs.2)]

/-- Commuted Bochner integral representation:
$(I^+ h)(\cdot, t) = \int_0^t \mathbb{P}_{A^\complement} S(t - s) h(\cdot, s)\,ds$. -/
theorem inclusion_slice_duchonRobertDuhamel_eq_integral (A : Set (Fin d → ℤ))
    {σ : (Fin d → ℤ) → ℝ} {K₁ C : ℝ} (hK₁ : 0 ≤ K₁) (hσ_all : ∀ k, σ k ≤ C)
    (hσ_neg : ∀ k ∉ A, σ k < 0)
    (hσ_bound : ∀ k ∉ A, (1 + (duchonRobertL1Norm k : ℝ)) / (-σ k) ≤ K₁)
    (h : DuchonRobertSpacetime d ρ m) (t : Ici (0 : ℝ)) :
    duchonRobertInclusion le_rfl (Nat.le_succ m)
        ((duchonRobertDuhamel A hK₁ hσ_neg hσ_bound h).slice t) =
      ∫ s in (0 : ℝ)..t.1, duchonRobertModeProj Aᶜ
        (duchonRobertSemigroup σ hσ_all (max (t.1 - s) 0) (le_max_right _ _)
          (h.slice ⟨max s 0, le_max_right _ _⟩)) := by
  rw [inclusion_slice_duchonRobertDuhamel A hK₁ hσ_all hσ_neg hσ_bound h t,
    ← (duchonRobertModeProj Aᶜ).intervalIntegral_comp_comm
      (intervalIntegrable_duchonRobertSemigroup_slice σ hσ_all h t)]

/-- General interval-congruent Bochner representation on `[0, t.1]`. -/
theorem inclusion_slice_duchonRobertDuhamel_of_eqOn (A : Set (Fin d → ℤ))
    {σ : (Fin d → ℤ) → ℝ} {K₁ C : ℝ} (hK₁ : 0 ≤ K₁) (hσ_all : ∀ k, σ k ≤ C)
    (hσ_neg : ∀ k ∉ A, σ k < 0)
    (hσ_bound : ∀ k ∉ A, (1 + (duchonRobertL1Norm k : ℝ)) / (-σ k) ≤ K₁)
    (h : DuchonRobertSpacetime d ρ m) (t : Ici (0 : ℝ)) (F : ℝ → DuchonRobertSpace d ρ m)
    (hF : ∀ s, ∀ hs : s ∈ Icc 0 t.1, F s =
      duchonRobertSemigroup σ hσ_all (t.1 - s) (sub_nonneg.2 hs.2) (h.slice ⟨s, hs.1⟩)) :
    IntervalIntegrable F volume 0 t.1 ∧
      duchonRobertInclusion le_rfl (Nat.le_succ m)
          ((duchonRobertDuhamel A hK₁ hσ_neg hσ_bound h).slice t) =
        duchonRobertModeProj Aᶜ (∫ s in (0 : ℝ)..t.1, F s) := by
  have hΦ_int := intervalIntegrable_duchonRobertSemigroup_slice σ hσ_all h t
  have heq : EqOn (fun s : ℝ ↦ duchonRobertSemigroup σ hσ_all (max (t.1 - s) 0)
      (le_max_right _ _) (h.slice ⟨max s 0, le_max_right _ _⟩)) F (uIcc 0 t.1) := by
    intro s hs
    rw [Set.uIcc_of_le t.2] at hs
    rw [hF s hs]
    have h1 : max (t.1 - s) 0 = t.1 - s := max_eq_left (sub_nonneg.2 hs.2)
    have h2 : (⟨max s 0, le_max_right _ _⟩ : Ici (0 : ℝ)) = ⟨s, hs.1⟩ :=
      Subtype.ext (max_eq_left hs.1)
    apply space_ext_coeff; intro k
    simp only [coeff_duchonRobertSemigroup, DuchonRobertSpacetime.coeff_slice, h1, h2]
  refine ⟨hΦ_int.congr (heq.mono Set.uIoc_subset_uIcc), ?_⟩
  rw [inclusion_slice_duchonRobertDuhamel A hK₁ hσ_all hσ_neg hσ_bound h t,
    intervalIntegral.integral_congr heq]

/-- Explicit Bielecki smallness estimate under quadratic symbol coercivity: if
`c * (1 + |k|₁)^2 ≤ -σ k` (`0 < c`, `0 < Λ`), then `(1 + |k|₁) / (-σ k + Λ) ≤ 1 / (2 √(c Λ))`.
-/
theorem one_add_l1Norm_div_le_of_sq_le {c Λ σk : ℝ} {n : ℕ} (hc : 0 < c) (hΛ : 0 < Λ)
    (hsq : c * (1 + (n : ℝ)) ^ 2 ≤ -σk) :
    (1 + (n : ℝ)) / (-σk + Λ) ≤ 1 / (2 * Real.sqrt (c * Λ)) := by
  set r : ℝ := 1 + (n : ℝ)
  have hr : 0 < r := by dsimp [r]; positivity
  have hden1 : 0 < c * r ^ 2 + Λ := by positivity
  have hamgm : 2 * Real.sqrt (c * Λ) * r ≤ c * r ^ 2 + Λ := by
    have hmul : Real.sqrt (c * Λ) = Real.sqrt c * Real.sqrt Λ := Real.sqrt_mul hc.le Λ
    rw [hmul]
    nlinarith [sq_nonneg (Real.sqrt c * r - Real.sqrt Λ), Real.sq_sqrt hc.le, Real.sq_sqrt hΛ.le]
  have hdiv : r / (-σk + Λ) ≤ r / (c * r ^ 2 + Λ) :=
    div_le_div_of_nonneg_left hr.le hden1 (by linarith)
  refine hdiv.trans ?_
  rw [div_le_div_iff₀ hden1 (by positivity)]
  linarith

end DuhamelOperator

/-! ### Unstable-mode blowup and Kuramoto–Sivashinsky dispersion symbol witnesses -/

section Witnesses

/-- Unboundedness of an unprojected unstable mode: if `0 < σ k₀`, then
`t ↦ ‖single k₀ (exp (σ k₀ * t) : ℂ)‖` in `DuchonRobertSpace d ρ m` is unbounded on `[0, ∞)`. -/
theorem exists_norm_single_exp_gt {d : ℕ} (ρ : ℝ) (m : ℕ) {σ : (Fin d → ℤ) → ℝ}
    {k₀ : Fin d → ℤ} (hσ : 0 < σ k₀) (M : ℝ) :
    ∃ t : ℝ, 0 ≤ t ∧
      M < ‖(WeightedAddLpOneAlgebra.single k₀ (Real.exp (σ k₀ * t) : ℂ) :
        DuchonRobertSpace d ρ m)‖ := by
  let ω : ℝ := duchonRobertWeight d ρ m k₀
  have hω : 0 < ω := duchonRobertWeight_pos d ρ m k₀
  let B : ℝ := max (M / ω) 1
  have hB : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let t : ℝ := max 0 (Real.log (B + 1) / σ k₀)
  refine ⟨t, le_max_left _ _, ?_⟩
  have ht_ge : Real.log (B + 1) / σ k₀ ≤ t := le_max_right _ _
  have hmul : Real.log (B + 1) ≤ σ k₀ * t := by
    have hm := mul_le_mul_of_nonneg_left ht_ge hσ.le
    rwa [mul_div_cancel₀ _ hσ.ne'] at hm
  have hexp : B + 1 ≤ Real.exp (σ k₀ * t) := by
    calc B + 1 = Real.exp (Real.log (B + 1)) := (Real.exp_log (by linarith)).symm
      _ ≤ Real.exp (σ k₀ * t) := Real.exp_le_exp.2 hmul
  have hnorm : ‖(WeightedAddLpOneAlgebra.single k₀ (Real.exp (σ k₀ * t) : ℂ) :
      DuchonRobertSpace d ρ m)‖ = Real.exp (σ k₀ * t) * ω := by
    rw [space_norm_single, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  have hMω : M / ω < B + 1 := (le_max_left _ _).trans_lt (lt_add_one B)
  have hM_lt : M < (B + 1) * ω := (div_lt_iff₀ hω).1 hMω
  rw [hnorm]
  exact hM_lt.trans_le (mul_le_mul_of_nonneg_right hexp hω.le)

/-- No element of `DuchonRobertSpacetime d ρ m` can have time slices matching an unprojected
exponentially growing mode `t ↦ single k₀ (exp (σ k₀ * t) : ℂ)` when `0 < σ k₀`. -/
theorem not_exists_spacetime_slice_eq_single_exp {d : ℕ} (ρ : ℝ) (m : ℕ)
    {σ : (Fin d → ℤ) → ℝ} {k₀ : Fin d → ℤ} (hσ : 0 < σ k₀) :
    ¬ ∃ g : DuchonRobertSpacetime d ρ m, ∀ t : Ici (0 : ℝ),
      g.slice t = WeightedAddLpOneAlgebra.single k₀ (Real.exp (σ k₀ * t.1) : ℂ) := by
  rintro ⟨g, hg⟩
  obtain ⟨t, ht, hgt⟩ := exists_norm_single_exp_gt (d := d) ρ m hσ ‖g‖
  have hle : ‖(WeightedAddLpOneAlgebra.single k₀ (Real.exp (σ k₀ * t) : ℂ) :
      DuchonRobertSpace d ρ m)‖ ≤ ‖g‖ := by
    simpa only [hg ⟨t, ht⟩] using g.norm_slice_le ⟨t, ht⟩
  linarith

/-- Scaled squared Fourier wavenumber $\xi(k) = \sum_{j=1}^d (2\pi k_j / L_j)^2$. -/
@[expose] def ksFreqSq {d : ℕ} (L : Fin d → ℝ) (k : Fin d → ℤ) : ℝ :=
  ∑ j : Fin d, (2 * Real.pi * (k j : ℝ) / L j) ^ 2

theorem ksFreqSq_def {d : ℕ} (L : Fin d → ℝ) (k : Fin d → ℤ) :
    ksFreqSq L k = ∑ j : Fin d, (2 * Real.pi * (k j : ℝ) / L j) ^ 2 := rfl

/-- Nonnegativity of `ksFreqSq L k`. -/
theorem ksFreqSq_nonneg {d : ℕ} (L : Fin d → ℝ) (k : Fin d → ℤ) : 0 ≤ ksFreqSq L k :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

@[simp] theorem ksFreqSq_zero {d : ℕ} (L : Fin d → ℝ) : ksFreqSq L 0 = 0 := by
  simp [ksFreqSq_def]

@[simp] theorem ksFreqSq_neg {d : ℕ} (L : Fin d → ℝ) (k : Fin d → ℤ) :
    ksFreqSq L (-k) = ksFreqSq L k := by
  simp [ksFreqSq_def, neg_div]

@[simp] theorem ksFreqSq_single {d : ℕ} (L : Fin d → ℝ) (j : Fin d) (n : ℤ) :
    ksFreqSq L (Pi.single j n) = (2 * Real.pi * (n : ℝ) / L j) ^ 2 := by
  rw [ksFreqSq_def, Finset.sum_eq_single j (fun i _ hi ↦ by simp [hi])
    (fun hj ↦ absurd (Finset.mem_univ j) hj)]
  simp

/-- Kuramoto–Sivashinsky linearized dispersion symbol
$\sigma(k) = -\xi(k)^2 + \xi(k)$ on $\mathbb{Z}^d$. -/
@[expose] def ksDispersionSymbol {d : ℕ} (L : Fin d → ℝ) (k : Fin d → ℤ) : ℝ :=
  -(ksFreqSq L k) ^ 2 + ksFreqSq L k

theorem ksDispersionSymbol_def {d : ℕ} (L : Fin d → ℝ) (k : Fin d → ℤ) :
    ksDispersionSymbol L k = -(ksFreqSq L k) ^ 2 + ksFreqSq L k := rfl

/-- Universal upper bound `ksDispersionSymbol L k ≤ 1 / 4` for all `k`. -/
theorem ksDispersionSymbol_le_quarter {d : ℕ} (L : Fin d → ℝ) (k : Fin d → ℤ) :
    ksDispersionSymbol L k ≤ 1 / 4 := by
  rw [ksDispersionSymbol_def]
  nlinarith [sq_nonneg (ksFreqSq L k - 1 / 2)]

/-- Finiteness of `{k : Fin d → ℤ | ksFreqSq L k < M}` whenever `∀ i, 0 < L i`. -/
theorem finite_setOf_ksFreqSq_lt {d : ℕ} {L : Fin d → ℝ} (hL : ∀ i, 0 < L i) (M : ℝ) :
    {k : Fin d → ℤ | ksFreqSq L k < M}.Finite := by
  let B : Fin d → ℤ := fun i ↦ ⌈Real.sqrt (max M 0) * L i / (2 * Real.pi)⌉ + 1
  have hfin : (Set.pi Set.univ fun i : Fin d ↦ Set.Icc (-B i) (B i)).Finite :=
    Set.Finite.pi fun i ↦ Set.finite_Icc (-B i) (B i)
  refine hfin.subset fun k hk ↦ ?_
  intro i _
  have hsq : (2 * Real.pi * (k i : ℝ) / L i) ^ 2 < max M 0 := by
    have hterm : (2 * Real.pi * (k i : ℝ) / L i) ^ 2 ≤ ksFreqSq L k := by
      rw [ksFreqSq_def]
      exact Finset.single_le_sum (f := fun j : Fin d ↦ (2 * Real.pi * (k j : ℝ) / L j) ^ 2)
        (fun j _ ↦ sq_nonneg _) (Finset.mem_univ i)
    exact (hterm.trans_lt hk).trans_le (le_max_left M 0)
  have hsqrt : |2 * Real.pi * (k i : ℝ) / L i| < Real.sqrt (max M 0) := by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_lt_sqrt (sq_nonneg _) hsq
  have hpi : 0 < 2 * Real.pi := Real.two_pi_pos
  have habs_k : |(k i : ℝ)| < Real.sqrt (max M 0) * L i / (2 * Real.pi) := by
    rw [abs_div, abs_mul, abs_of_pos hpi, abs_of_pos (hL i)] at hsqrt
    have h1 := (div_lt_iff₀ (hL i)).1 hsqrt
    rw [lt_div_iff₀ hpi]
    linarith
  have hle_B : |(k i : ℝ)| < (B i : ℝ) := by
    have hceil := Int.le_ceil (Real.sqrt (max M 0) * L i / (2 * Real.pi))
    have hB_eq : (B i : ℝ) = (⌈Real.sqrt (max M 0) * L i / (2 * Real.pi)⌉ : ℝ) + 1 := by
      dsimp [B]; push_cast; rfl
    linarith
  have hk_lt : (k i : ℝ) < (B i : ℝ) ∧ -(B i : ℝ) < (k i : ℝ) :=
    ⟨(le_abs_self _).trans_lt hle_B, by linarith [(neg_abs_le (k i : ℝ)), hle_B]⟩
  exact ⟨by exact_mod_cast hk_lt.2.le, by exact_mod_cast hk_lt.1.le⟩

/-- Unstable directional fundamental modes: when `2 * π < L j < 4 * π`, `Pi.single j 1` and
`Pi.single j (-1)` lie in `{k | ksFreqSq L k < 2}` and satisfy `0 < ksDispersionSymbol L _`. -/
theorem ksDispersionSymbol_single_pos {d : ℕ} {L : Fin d → ℝ} {j : Fin d}
    (hL1 : 2 * Real.pi < L j) (hL2 : L j < 4 * Real.pi) :
    ksFreqSq L (Pi.single j 1) < 2 ∧ 0 < ksDispersionSymbol L (Pi.single j 1) ∧
      ksFreqSq L (Pi.single j (-1)) < 2 ∧ 0 < ksDispersionSymbol L (Pi.single j (-1)) := by
  have hLpos : 0 < L j := lt_trans Real.two_pi_pos hL1
  have h1 : 1 / 2 < 2 * Real.pi / L j := (div_lt_div_iff₀ zero_lt_two hLpos).2 (by linarith)
  have h2 : 2 * Real.pi / L j < 1 := (div_lt_one hLpos).2 hL1
  have hxi1 : ksFreqSq L (Pi.single j 1) = (2 * Real.pi / L j) ^ 2 := by
    rw [ksFreqSq_single]; simp
  have hxi_neg1 : ksFreqSq L (Pi.single j (-1)) = (2 * Real.pi / L j) ^ 2 := by
    rw [ksFreqSq_single]; push_cast; ring
  have hpos : 0 < (2 * Real.pi / L j) ^ 2 * (1 - (2 * Real.pi / L j) ^ 2) :=
    mul_pos (by nlinarith) (by nlinarith)
  have hsym : ksDispersionSymbol L (Pi.single j 1) =
      (2 * Real.pi / L j) ^ 2 * (1 - (2 * Real.pi / L j) ^ 2) := by
    rw [ksDispersionSymbol_def, hxi1]; ring
  have hsym_neg : ksDispersionSymbol L (Pi.single j (-1)) =
      (2 * Real.pi / L j) ^ 2 * (1 - (2 * Real.pi / L j) ^ 2) := by
    rw [ksDispersionSymbol_def, hxi_neg1]; ring
  refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith

/-- On `{k | 2 ≤ ksFreqSq L k}`, `ksDispersionSymbol L k ≤ -2`. -/
theorem ksDispersionSymbol_le_neg_two {d : ℕ} {L : Fin d → ℝ} {k : Fin d → ℤ}
    (hk : 2 ≤ ksFreqSq L k) : ksDispersionSymbol L k ≤ -2 := by
  rw [ksDispersionSymbol_def]; nlinarith

private lemma l1Norm_sq_le_of_ksFreqSq {d : ℕ} {L : Fin d → ℝ} {Lmax : ℝ}
    (hL : ∀ i, 0 < L i ∧ L i ≤ Lmax) (k : Fin d → ℤ) :
    (duchonRobertL1Norm k : ℝ) ^ 2 ≤
      (d : ℝ) * (Lmax / (2 * Real.pi)) ^ 2 * ksFreqSq L k := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin d))
    (fun _ ↦ (1 : ℝ)) (fun i ↦ ((k i).natAbs : ℝ))
  have hsum_abs : (∑ i : Fin d, 1 * ((k i).natAbs : ℝ)) = (duchonRobertL1Norm k : ℝ) := by
    rw [duchonRobertL1Norm_def, Nat.cast_sum]; simp
  have hsum_ones : (∑ _ : Fin d, (1 : ℝ) ^ 2) = (d : ℝ) := by simp
  rw [hsum_abs, hsum_ones] at hcs
  have hterm (i : Fin d) : ((k i).natAbs : ℝ) ^ 2 ≤
      (Lmax / (2 * Real.pi)) ^ 2 * (2 * Real.pi * (k i : ℝ) / L i) ^ 2 := by
    have hLi := (hL i).1
    have hLle := (hL i).2
    have habs_sq : ((k i).natAbs : ℝ) ^ 2 = (k i : ℝ) ^ 2 := by
      have h : ((k i).natAbs : ℝ) = |(k i : ℝ)| := by
        rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
      rw [h, sq_abs]
    have hid : (k i : ℝ) ^ 2 = (L i / (2 * Real.pi)) ^ 2 * (2 * Real.pi * (k i : ℝ) / L i) ^ 2 := by
      field_simp [hLi.ne', Real.pi_ne_zero]
    rw [habs_sq, hid]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    exact pow_le_pow_left₀ (by positivity)
      (div_le_div_of_nonneg_right hLle Real.two_pi_pos.le) 2
  have hsum_sq : (∑ i : Fin d, ((k i).natAbs : ℝ) ^ 2) ≤
      (Lmax / (2 * Real.pi)) ^ 2 * ksFreqSq L k := by
    rw [ksFreqSq_def, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ ↦ hterm i
  refine hcs.trans ?_
  calc (d : ℝ) * ∑ i : Fin d, ((k i).natAbs : ℝ) ^ 2
      ≤ (d : ℝ) * ((Lmax / (2 * Real.pi)) ^ 2 * ksFreqSq L k) :=
        mul_le_mul_of_nonneg_left hsum_sq (Nat.cast_nonneg d)
    _ = (d : ℝ) * (Lmax / (2 * Real.pi)) ^ 2 * ksFreqSq L k := by ring

/-- Explicit Kuramoto–Sivashinsky Duhamel constant bound on `{k | 2 ≤ ksFreqSq L k}`:
`(1 + |k|₁) / (-ksDispersionSymbol L k) ≤ √d * Lmax / (√2 * π)`. -/
theorem one_add_l1Norm_div_neg_ksDispersionSymbol_le {d : ℕ} (hd : 0 < d)
    {L : Fin d → ℝ} {Lmax : ℝ} (hL : ∀ i, 0 < L i ∧ L i ≤ Lmax)
    {k : Fin d → ℤ} (hk : 2 ≤ ksFreqSq L k) :
    (1 + (duchonRobertL1Norm k : ℝ)) / (-ksDispersionSymbol L k) ≤
      Real.sqrt d * Lmax / (Real.sqrt 2 * Real.pi) := by
  have hLmax_pos : 0 < Lmax := by
    obtain ⟨h01, h02⟩ := hL ⟨0, hd⟩
    exact h01.trans_le h02
  have hl1_pos : 1 ≤ duchonRobertL1Norm k := by
    by_contra h0
    have hz : duchonRobertL1Norm k = 0 := by omega
    have hall : ∀ i : Fin d, k i = 0 := fun i ↦ by
      have hle := Finset.single_le_sum (f := fun j : Fin d ↦ (k j).natAbs)
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
      rw [← duchonRobertL1Norm_def, hz] at hle
      exact Int.natAbs_eq_zero.1 (Nat.eq_zero_of_le_zero hle)
    have hk0 : ksFreqSq L k = 0 := by simp [ksFreqSq_def, hall]
    linarith
  have h1_le : 1 + (duchonRobertL1Norm k : ℝ) ≤ 2 * (duchonRobertL1Norm k : ℝ) := by
    have hnat : (1 : ℝ) ≤ (duchonRobertL1Norm k : ℝ) := by exact_mod_cast hl1_pos
    linarith
  have hsq_l1 := l1Norm_sq_le_of_ksFreqSq hL k
  have hsqrt_l1 : (duchonRobertL1Norm k : ℝ) ≤
      (Real.sqrt d * Lmax / (2 * Real.pi)) * Real.sqrt (ksFreqSq L k) := by
    have h0 := Real.sqrt_le_sqrt hsq_l1
    rw [Real.sqrt_sq (Nat.cast_nonneg _), Real.sqrt_mul (by positivity),
      Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq (by positivity)] at h0
    exact h0.trans_eq (by ring)
  have hdisp_ge : (ksFreqSq L k) ^ 2 / 2 ≤ -ksDispersionSymbol L k := by
    rw [ksDispersionSymbol_def]; nlinarith
  have hxi_sqrt : 2 * Real.sqrt 2 ≤ ksFreqSq L k * Real.sqrt (ksFreqSq L k) :=
    mul_le_mul hk (Real.sqrt_le_sqrt hk) (Real.sqrt_nonneg 2) (by linarith)
  have hxi_sq : 2 * Real.sqrt 2 * Real.sqrt (ksFreqSq L k) ≤ (ksFreqSq L k) ^ 2 := by
    have h0 : Real.sqrt (ksFreqSq L k) * Real.sqrt (ksFreqSq L k) = ksFreqSq L k :=
      Real.mul_self_sqrt (by linarith)
    calc 2 * Real.sqrt 2 * Real.sqrt (ksFreqSq L k)
        ≤ (ksFreqSq L k * Real.sqrt (ksFreqSq L k)) * Real.sqrt (ksFreqSq L k) :=
          mul_le_mul_of_nonneg_right hxi_sqrt (Real.sqrt_nonneg _)
      _ = ksFreqSq L k * (Real.sqrt (ksFreqSq L k) * Real.sqrt (ksFreqSq L k)) := by ring
      _ = (ksFreqSq L k) ^ 2 := by rw [h0, sq]
  have hnum : 1 + (duchonRobertL1Norm k : ℝ) ≤
      (Real.sqrt d * Lmax / Real.pi) * Real.sqrt (ksFreqSq L k) := by
    calc 1 + (duchonRobertL1Norm k : ℝ)
        ≤ 2 * (duchonRobertL1Norm k : ℝ) := h1_le
      _ ≤ 2 * ((Real.sqrt d * Lmax / (2 * Real.pi)) * Real.sqrt (ksFreqSq L k)) := by gcongr
      _ = (Real.sqrt d * Lmax / Real.pi) * Real.sqrt (ksFreqSq L k) := by ring
  have hden : (Real.sqrt 2 * Real.sqrt (ksFreqSq L k)) ≤ -ksDispersionSymbol L k := by
    linarith
  have hxi_sqrt_pos : 0 < Real.sqrt (ksFreqSq L k) := Real.sqrt_pos.2 (by linarith)
  have hrhs_pos : 0 < Real.sqrt 2 * Real.sqrt (ksFreqSq L k) := by positivity
  calc (1 + (duchonRobertL1Norm k : ℝ)) / (-ksDispersionSymbol L k)
      ≤ ((Real.sqrt d * Lmax / Real.pi) * Real.sqrt (ksFreqSq L k)) /
          (Real.sqrt 2 * Real.sqrt (ksFreqSq L k)) :=
        div_le_div₀ (by positivity) hnum hrhs_pos hden
    _ = Real.sqrt d * Lmax / (Real.sqrt 2 * Real.pi) := by
        field_simp [hxi_sqrt_pos.ne', Real.pi_ne_zero]

/-- Quadratic coercivity and Bielecki bound for `ksDispersionSymbol L` on
`{k | 2 ≤ ksFreqSq L k}` when `0 < d` and `∀ i, 0 < L i ∧ L i ≤ Lmax`. -/
theorem one_add_l1Norm_div_neg_ksDispersionSymbol_add_le {d : ℕ} (hd : 0 < d)
    {L : Fin d → ℝ} {Lmax : ℝ} (hL : ∀ i, 0 < L i ∧ L i ≤ Lmax)
    {k : Fin d → ℤ} (hk : 2 ≤ ksFreqSq L k) {Λ : ℝ} (hΛ : 0 < Λ) :
    (1 + (duchonRobertL1Norm k : ℝ)) / (-ksDispersionSymbol L k + Λ) ≤
      Real.sqrt d * Lmax / (2 * Real.pi * Real.sqrt Λ) := by
  have hLmax_pos : 0 < Lmax := by
    obtain ⟨h01, h02⟩ := hL ⟨0, hd⟩
    exact h01.trans_le h02
  have hl1_pos : 1 ≤ duchonRobertL1Norm k := by
    by_contra h0
    have hz : duchonRobertL1Norm k = 0 := by omega
    have hall : ∀ i : Fin d, k i = 0 := fun i ↦ by
      have hle := Finset.single_le_sum (f := fun j : Fin d ↦ (k j).natAbs)
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
      rw [← duchonRobertL1Norm_def, hz] at hle
      exact Int.natAbs_eq_zero.1 (Nat.eq_zero_of_le_zero hle)
    have hk0 : ksFreqSq L k = 0 := by simp [ksFreqSq_def, hall]
    linarith
  have h1_le : 1 + (duchonRobertL1Norm k : ℝ) ≤ 2 * (duchonRobertL1Norm k : ℝ) := by
    have hnat : (1 : ℝ) ≤ (duchonRobertL1Norm k : ℝ) := by exact_mod_cast hl1_pos
    linarith
  have hc_pos : 0 < Real.pi ^ 2 / ((d : ℝ) * Lmax ^ 2) := by positivity
  have hcoerc : (Real.pi ^ 2 / ((d : ℝ) * Lmax ^ 2)) * (1 + (duchonRobertL1Norm k : ℝ)) ^ 2 ≤
      -ksDispersionSymbol L k := by
    have hsq1 : (1 + (duchonRobertL1Norm k : ℝ)) ^ 2 ≤ 4 * (duchonRobertL1Norm k : ℝ) ^ 2 := by
      calc (1 + (duchonRobertL1Norm k : ℝ)) ^ 2
          ≤ (2 * (duchonRobertL1Norm k : ℝ)) ^ 2 := pow_le_pow_left₀ (by positivity) h1_le 2
        _ = 4 * (duchonRobertL1Norm k : ℝ) ^ 2 := by ring
    have hsq_l1 := l1Norm_sq_le_of_ksFreqSq hL k
    have hmul : (Real.pi ^ 2 / ((d : ℝ) * Lmax ^ 2)) * (1 + (duchonRobertL1Norm k : ℝ)) ^ 2 ≤
        ksFreqSq L k := by
      have h4 : (Real.pi ^ 2 / ((d : ℝ) * Lmax ^ 2)) *
          (4 * ((d : ℝ) * (Lmax / (2 * Real.pi)) ^ 2 * ksFreqSq L k)) = ksFreqSq L k := by
        field_simp [Real.pi_ne_zero, (Nat.cast_pos.2 hd).ne', hLmax_pos.ne']; ring
      calc (Real.pi ^ 2 / ((d : ℝ) * Lmax ^ 2)) * (1 + (duchonRobertL1Norm k : ℝ)) ^ 2
          ≤ (Real.pi ^ 2 / ((d : ℝ) * Lmax ^ 2)) * (4 * (duchonRobertL1Norm k : ℝ) ^ 2) := by
            gcongr
        _ ≤ (Real.pi ^ 2 / ((d : ℝ) * Lmax ^ 2)) *
              (4 * ((d : ℝ) * (Lmax / (2 * Real.pi)) ^ 2 * ksFreqSq L k)) := by gcongr
        _ = ksFreqSq L k := h4
    have hdisp : ksFreqSq L k ≤ -ksDispersionSymbol L k := by
      rw [ksDispersionSymbol_def]; nlinarith
    exact hmul.trans hdisp
  have hbound := one_add_l1Norm_div_le_of_sq_le hc_pos hΛ hcoerc
  refine hbound.trans_eq ?_
  have hsqrt : Real.sqrt ((Real.pi ^ 2 / ((d : ℝ) * Lmax ^ 2)) * Λ) =
      Real.pi * Real.sqrt Λ / (Real.sqrt d * Lmax) := by
    rw [Real.sqrt_mul hc_pos.le, Real.sqrt_div (sq_nonneg Real.pi),
      Real.sqrt_sq Real.pi_pos.le, Real.sqrt_mul (Nat.cast_nonneg d),
      Real.sqrt_sq hLmax_pos.le]
    ring
  rw [hsqrt]
  field_simp [Real.pi_ne_zero, (Real.sqrt_pos.2 hΛ).ne']

end Witnesses

end PaperLib.DuchonRobert
