module

public import PaperLib.Statistics.Nonparametric.MultidimensionalFejerKernel.TensorKernel
public import Mathlib.Topology.MetricSpace.Holder

import Mathlib.MeasureTheory.Integral.Pi

/-!
# Approximate Identity, Cesàro Uniform Convergence, and Hölder Bias on the Unit Torus

This module establishes the analytic approximation theory of the anisotropic `d`-dimensional
tensor-product Fejér kernel `PaperLib.UnitAddTorus.mFejerKernel` and its convolution operator
`PaperLib.UnitAddTorus.mFejerConv` on the compact additive torus `UnitAddTorus d = (ℝ / ℤ)^d`:

1. **`L¹` off-origin concentration versus coordinate-hyperplane ridges**: as every coordinate
   bandwidth `N i → ∞` independently along `Filter.pi fun _ ↦ Filter.atTop` (with no comparability
   restriction among the bandwidths), the off-origin Haar mass `∫ x in Uᶜ, mFejerKernel N x`
   vanishes for every neighborhood `U ∈ nhds 0`. By contrast, on `UnitAddTorus (Fin 2)` the nonzero
   coordinate-hyperplane point `PaperLib.UnitAddTorus.ridgePoint = ![1 / 2, 0]` satisfies
   `mFejerKernel (fun _ ↦ 2 * m + 1) ridgePoint = 1` for every `m : ℕ`, obstructing uniform `L^∞`
   off-origin decay in dimension two and higher.
2. **Positivity preservation, constant reproduction, continuous-map bundling, and `L^∞`
   contractivity**: `mFejerConv N` preserves nonnegativity on real-valued functions, reproduces
   constant vectors in any real Banach space whenever `∀ i, 0 < N i` (with sharpness at `N = 0` on
   nonempty tori), satisfies the pointwise `L^∞` contraction bound `‖mFejerConv N f x‖ ≤ M` whenever
   `∀ y, ‖f y‖ ≤ M`, and maps `C(UnitAddTorus d, E)` into itself as a norm-contractive operator
   `PaperLib.UnitAddTorus.mFejerConvContinuousMap N`.
3. **Multidimensional Fejér uniform convergence theorem**: for every real Banach space `E` and every
   `f : C(UnitAddTorus d, E)`, `mFejerConv N f` converges uniformly to `f` on `UnitAddTorus d` as
   `N` tends along `Filter.pi fun _ ↦ Filter.atTop`.
4. **Quantitative finite-sample nonparametric Hölder bias bound**: for `0 < α < 1`, any continuous
   `f : UnitAddTorus d → E` satisfying a coordinatewise `α`-Hölder bound with constant `L ≥ 0`
   satisfies the nonasymptotic anisotropic bias bound
   `‖mFejerConv N f x - f x‖ ≤ L * ((3 - 2 * α) / (2 * (1 - α))) * ∑ i, (N i : ℝ) ^ (-α)` for all
   positive bandwidth tuples `∀ i, 0 < N i`, specializing automatically to metric `α`-Hölder and
   `HolderWith` functions without requiring a separate continuity assumption.

## Main declarations

* `PaperLib.UnitAddTorus.tendsto_setIntegral_compl_mFejerKernel`: unrestricted `L¹` off-origin tail
  concentration along `Filter.pi fun _ ↦ Filter.atTop`.
* `PaperLib.UnitAddTorus.ridgePoint`, `PaperLib.UnitAddTorus.ridgePoint_ne_zero`,
  `PaperLib.UnitAddTorus.ridgePoint_notMem_ball_quarter`,
  `PaperLib.UnitAddTorus.mFejerKernel_ridgePoint_odd`,
  `PaperLib.UnitAddTorus.exists_notMem_and_le_mFejerKernel_odd`: coordinate-hyperplane ridge
  witness on `UnitAddTorus (Fin 2)` obstructing uniform `L^∞` off-origin decay.
* `PaperLib.UnitAddTorus.mFejerConv_nonneg`: positivity preservation of `mFejerConv`.
* `PaperLib.UnitAddTorus.mFejerConv_const`, `PaperLib.UnitAddTorus.mFejerConv_const_zero`: constant
  reproduction in real Banach spaces for positive bandwidths and sharpness at `N = 0`.
* `PaperLib.UnitAddTorus.norm_mFejerConv_le_of_forall_norm_le`: `L^∞` contractivity of `mFejerConv`.
* `PaperLib.UnitAddTorus.continuous_mFejerConv`, `PaperLib.UnitAddTorus.mFejerConvContinuousMap`,
  `PaperLib.UnitAddTorus.norm_mFejerConvContinuousMap_le`: continuous-map bundling and sup-norm
  contractivity.
* `PaperLib.UnitAddTorus.eventually_norm_mFejerConvContinuousMap_sub_lt`,
  `PaperLib.UnitAddTorus.tendstoUniformly_mFejerConv`,
  `PaperLib.UnitAddTorus.tendsto_mFejerConvContinuousMap`: multidimensional Fejér uniform
  convergence along `Filter.pi fun _ ↦ Filter.atTop`.
* `PaperLib.UnitAddTorus.norm_mFejerConv_sub_le_of_coordHolder`,
  `PaperLib.UnitAddTorus.norm_mFejerConv_sub_le_of_dist_rpow_le`,
  `PaperLib.UnitAddTorus.norm_mFejerConv_sub_le_of_holderWith`: quantitative finite-sample
  nonparametric `O(∑ i, N_i^{-α})` Hölder bias bounds.
-/

public section

noncomputable section

open Filter MeasureTheory
open scoped NNReal Topology

namespace PaperLib.UnitAddTorus

open _root_.UnitAddTorus

/-! ### 1. `L¹` off-origin concentration versus coordinate-hyperplane ridges -/

private lemma eventually_forall_pos_pi_atTop {d : Type*} [Finite d] :
    ∀ᶠ N : d → ℕ in Filter.pi (fun _ ↦ atTop), ∀ i : d, 0 < N i := by
  rw [eventually_all]
  intro i
  exact (tendsto_pi.mp tendsto_id i).eventually (eventually_gt_atTop 0)

section Concentration

variable {d : Type*} [Fintype d]

/-- **Unrestricted `L¹` off-origin concentration**: for every neighborhood `U ∈ nhds 0` in
`UnitAddTorus d`, the off-origin Haar integral `∫ x in Uᶜ, mFejerKernel N x` converges to `0` as
each coordinate bandwidth `N i → ∞` independently along `Filter.pi fun _ ↦ Filter.atTop`. -/
theorem tendsto_setIntegral_compl_mFejerKernel {U : Set (UnitAddTorus d)} (hU : U ∈ nhds 0) :
    Tendsto (fun N : d → ℕ ↦ ∫ x in Uᶜ, mFejerKernel N x)
      (Filter.pi fun _ ↦ atTop) (nhds 0) := by
  classical
  have hU_pi : U ∈ Filter.pi fun _ : d ↦ nhds (0 : UnitAddCircle) := by
    simpa [nhds_pi] using hU
  obtain ⟨I, _, V, hV_nhds, hV_sub⟩ := Filter.mem_pi.mp hU_pi
  let O : d → Set UnitAddCircle := fun i ↦ interior (V i)
  have hO_open : ∀ i, IsOpen (O i) := fun _ ↦ isOpen_interior
  have hO_nhds : ∀ i, O i ∈ nhds (0 : UnitAddCircle) :=
    fun i ↦ interior_mem_nhds.mpr (hV_nhds i)
  have hO_sub : Set.univ.pi O ⊆ U := by
    intro x hx
    exact hV_sub fun i _ ↦ interior_subset (hx i (Set.mem_univ i))
  let S : d → Set (UnitAddTorus d) := fun i ↦ {x : UnitAddTorus d | x i ∈ (O i)ᶜ}
  have hS_meas : ∀ i, MeasurableSet (S i) := fun i ↦
    (hO_open i).measurableSet.compl.preimage (continuous_apply i).measurable
  have hU_compl : Uᶜ ⊆ ⋃ i : d, S i := by
    intro x hxU
    have hxO : x ∉ Set.univ.pi O := fun hx ↦ hxU (hO_sub hx)
    simp only [Set.mem_pi, Set.mem_univ, forall_true_left, not_forall] at hxO
    obtain ⟨i, hxi⟩ := hxO
    exact Set.mem_iUnion.mpr ⟨i, hxi⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (h := fun N : d → ℕ ↦ ∑ i : d, ∫ u in (O i)ᶜ, AddCircle.fejerKernel (N i) u) ?_
    (Eventually.of_forall fun N ↦ setIntegral_nonneg_of_ae_restrict
      (Eventually.of_forall fun x ↦ mFejerKernel_nonneg N x)) ?_
  · simpa using tendsto_finsetSum Finset.univ fun i _ ↦
      (AddCircle.tendsto_setIntegral_compl_fejerKernel (hO_nhds i)).comp
        (tendsto_pi.mp tendsto_id i)
  · filter_upwards [eventually_forall_pos_pi_atTop] with N hN
    have hint_union : Integrable ((⋃ i : d, S i).indicator (mFejerKernel N)) :=
      (integrable_mFejerKernel N).indicator (MeasurableSet.iUnion hS_meas)
    have hint_S : ∀ i : d, Integrable ((S i).indicator (mFejerKernel N)) := fun i ↦
      (integrable_mFejerKernel N).indicator (hS_meas i)
    have hpt (x : UnitAddTorus d) :
        (⋃ i : d, S i).indicator (mFejerKernel N) x ≤
          ∑ i : d, (S i).indicator (mFejerKernel N) x := by
      by_cases hx : x ∈ ⋃ i : d, S i
      · obtain ⟨i₀, hi₀⟩ := Set.mem_iUnion.mp hx
        rw [Set.indicator_of_mem hx]
        calc
          mFejerKernel N x = (S i₀).indicator (mFejerKernel N) x :=
            (Set.indicator_of_mem hi₀ _).symm
          _ ≤ ∑ i : d, (S i).indicator (mFejerKernel N) x :=
            Finset.single_le_sum
              (fun i _ ↦ Set.indicator_nonneg (fun y _ ↦ mFejerKernel_nonneg N y) x)
              (Finset.mem_univ i₀)
      · rw [Set.indicator_of_notMem hx]
        exact Finset.sum_nonneg fun i _ ↦
          Set.indicator_nonneg (fun y _ ↦ mFejerKernel_nonneg N y) x
    have hslice (i : d) :
        ∫ x : UnitAddTorus d, (S i).indicator (mFejerKernel N) x =
          ∫ u in (O i)ᶜ, AddCircle.fejerKernel (N i) u := by
      let g : d → UnitAddCircle → ℝ := fun j u ↦
        if j = i then (O i)ᶜ.indicator (AddCircle.fejerKernel (N i)) u
        else AddCircle.fejerKernel (N j) u
      have hfg (x : UnitAddTorus d) :
          (S i).indicator (mFejerKernel N) x = ∏ j : d, g j (x j) := by
        by_cases hxi : x i ∈ (O i)ᶜ
        · have hxS : x ∈ S i := hxi
          rw [Set.indicator_of_mem hxS, mFejerKernel_def]
          refine Finset.prod_congr rfl fun j _ ↦ ?_
          by_cases hji : j = i
          · subst hji
            simp [g, Set.indicator_of_mem hxi]
          · simp [g, hji]
        · have hxS : x ∉ S i := hxi
          rw [Set.indicator_of_notMem hxS]
          symm
          refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
          simp [g, Set.indicator_of_notMem hxi]
      simp_rw [hfg]
      rw [show (∫ x : UnitAddTorus d, ∏ j : d, g j (x j)) =
            ∫ x : d → UnitAddCircle, ∏ j : d, g j (x j) from rfl,
        integral_fintype_prod_volume_eq_prod g, Finset.prod_eq_single i]
      · simp [g, integral_indicator (hO_open i).measurableSet.compl]
      · intro j _ hji
        simp [g, hji, AddCircle.integral_fejerKernel (hN j)]
      · intro hi
        exact absurd (Finset.mem_univ i) hi
    calc
      ∫ x in Uᶜ, mFejerKernel N x
          ≤ ∫ x in ⋃ i : d, S i, mFejerKernel N x :=
            setIntegral_mono_set (integrable_mFejerKernel N).integrableOn
              (Eventually.of_forall (mFejerKernel_nonneg N))
              (Eventually.of_forall hU_compl)
      _ = ∫ x : UnitAddTorus d, (⋃ i : d, S i).indicator (mFejerKernel N) x :=
            (integral_indicator (MeasurableSet.iUnion hS_meas)).symm
      _ ≤ ∫ x : UnitAddTorus d, ∑ i : d, (S i).indicator (mFejerKernel N) x :=
            integral_mono hint_union (integrable_finsetSum Finset.univ fun i _ ↦ hint_S i) hpt
      _ = ∑ i : d, ∫ x : UnitAddTorus d, (S i).indicator (mFejerKernel N) x :=
            integral_finsetSum Finset.univ fun i _ ↦ hint_S i
      _ = ∑ i : d, ∫ u in (O i)ᶜ, AddCircle.fejerKernel (N i) u :=
            Finset.sum_congr rfl fun i _ ↦ hslice i

end Concentration

section RidgeObstruction

/-- Off-origin coordinate-hyperplane witness `([1 / 2], 0)` on the two-dimensional torus
`UnitAddTorus (Fin 2)` along which equal odd-bandwidth Fejér kernels maintain height `1`. -/
def ridgePoint : UnitAddTorus (Fin 2) :=
  ![((1 / 2 : ℝ) : UnitAddCircle), 0]

/-- Definitional unfolding of `PaperLib.UnitAddTorus.ridgePoint`. -/
theorem ridgePoint_def : ridgePoint = ![((1 / 2 : ℝ) : UnitAddCircle), 0] := by
  rfl

/-- First coordinate of `PaperLib.UnitAddTorus.ridgePoint` is `[1 / 2]`. -/
@[simp, grind =]
theorem ridgePoint_zero : ridgePoint 0 = ((1 / 2 : ℝ) : UnitAddCircle) := by
  rfl

/-- Second coordinate of `PaperLib.UnitAddTorus.ridgePoint` is `0`. -/
@[simp, grind =]
theorem ridgePoint_one : ridgePoint 1 = 0 := by
  rfl

private lemma norm_ridgePoint_zero : ‖ridgePoint 0‖ = 1 / 2 := by
  rw [ridgePoint_zero]
  have habs : |(1 / 2 : ℝ)| ≤ |(1 : ℝ)| / 2 := by norm_num
  rw [(AddCircle.norm_coe_eq_abs_iff (p := (1 : ℝ)) one_ne_zero).mpr habs]
  norm_num

/-- The coordinate-hyperplane witness `ridgePoint = ([1 / 2], 0)` is nonzero in
`UnitAddTorus (Fin 2)`. -/
theorem ridgePoint_ne_zero : ridgePoint ≠ 0 := by
  intro h
  have h0 : ‖ridgePoint 0‖ = 0 := by simp [h]
  linarith [norm_ridgePoint_zero]

/-- `ridgePoint` lies outside the open metric ball of radius `1 / 4` around `0` in
`UnitAddTorus (Fin 2)`. -/
theorem ridgePoint_notMem_ball_quarter :
    ridgePoint ∉ Metric.ball (0 : UnitAddTorus (Fin 2)) (1 / 4) := by
  intro h
  rw [Metric.mem_ball, dist_pi_lt_iff (by norm_num : (0 : ℝ) < 1 / 4)] at h
  have h0 := h 0
  rw [Pi.zero_apply, dist_zero_right, norm_ridgePoint_zero] at h0
  linarith

private lemma sin_odd_pi_div_two_sq (m : ℕ) :
    Real.sin (((2 * m + 1 : ℕ) : ℝ) * Real.pi * (1 / 2)) ^ 2 = 1 := by
  induction m with
  | zero =>
    have harg : ((2 * 0 + 1 : ℕ) : ℝ) * Real.pi * (1 / 2) = Real.pi / 2 := by
      push_cast
      ring
    rw [harg, Real.sin_pi_div_two]
    norm_num
  | succ m ih =>
    have harg : ((2 * (m + 1) + 1 : ℕ) : ℝ) * Real.pi * (1 / 2) =
        ((2 * m + 1 : ℕ) : ℝ) * Real.pi * (1 / 2) + Real.pi := by
      push_cast
      ring
    rw [harg, Real.sin_add_pi, neg_sq, ih]

/-- **Coordinate-hyperplane ridge identity**: for every `m : ℕ`, the isotropic odd-bandwidth
two-dimensional Fejér kernel takes value `1` at the off-origin point `ridgePoint = ([1 / 2], 0)`. -/
theorem mFejerKernel_ridgePoint_odd (m : ℕ) :
    mFejerKernel (fun _ : Fin 2 ↦ 2 * m + 1) ridgePoint = 1 := by
  have htrig := AddCircle.mul_sin_sq_fejerKernel_coe (2 * m + 1) (1 / 2)
  have hsin_half : Real.sin (Real.pi * (1 / 2)) = 1 := by
    rw [show Real.pi * (1 / 2) = Real.pi / 2 by ring, Real.sin_pi_div_two]
  rw [hsin_half, one_pow, mul_one, sin_odd_pi_div_two_sq m] at htrig
  rw [mFejerKernel_def, Fin.prod_univ_two, ridgePoint_zero, ridgePoint_one,
    AddCircle.fejerKernel_zero_right, mul_comm]
  exact htrig

/-- **Coordinate-hyperplane obstruction to uniform `L^∞` off-origin decay**: outside any set
`U ⊆ UnitAddTorus (Fin 2)` not containing `ridgePoint` (such as `Metric.ball 0 (1 / 4)`), every
odd-bandwidth kernel `mFejerKernel (fun _ ↦ 2 * m + 1)` attains at least `1`. -/
theorem exists_notMem_and_le_mFejerKernel_odd {U : Set (UnitAddTorus (Fin 2))}
    (hU : ridgePoint ∉ U) (m : ℕ) :
    ∃ x ∉ U, 1 ≤ mFejerKernel (fun _ : Fin 2 ↦ 2 * m + 1) x :=
  ⟨ridgePoint, hU, (mFejerKernel_ridgePoint_odd m).ge⟩

end RidgeObstruction

/-! ### 2. Positivity preservation, constant reproduction, and `L^∞` contractivity -/

section Positivity

variable {d : Type*} [Fintype d]

/-- **Positivity preservation**: if `f : UnitAddTorus d → ℝ` is everywhere nonnegative, then its
Fejér convolution `mFejerConv N f` is everywhere nonnegative (for all `N : d → ℕ`, including when
`f` is Haar integrable as in the classical Lebesgue convolution setting). -/
theorem mFejerConv_nonneg {f : UnitAddTorus d → ℝ} (hf : ∀ y, 0 ≤ f y)
    (N : d → ℕ) (x : UnitAddTorus d) : 0 ≤ mFejerConv N f x := by
  rw [mFejerConv_def]
  exact integral_nonneg fun y ↦ smul_nonneg (mFejerKernel_nonneg N y) (hf (x - y))

/-- Sharpness witness at `N = 0`: on any nonempty torus `UnitAddTorus d`, `mFejerConv 0` annihilates
the nonzero constant function `1`, showing that `∀ i, 0 < N i` in `mFejerConv_const` cannot be
dropped. -/
theorem mFejerConv_const_zero [Nonempty d] (x : UnitAddTorus d) :
    mFejerConv (0 : d → ℕ) (fun _ ↦ (1 : ℝ)) x = 0 := by
  obtain ⟨i₀⟩ := ‹Nonempty d›
  rw [mFejerConv_def]
  simp_rw [mFejerKernel_eq_zero_of_exists_zero (N := (0 : d → ℕ)) ⟨i₀, rfl⟩, zero_smul,
    integral_zero]

end Positivity

section ContractionAndContinuousMap

variable {d : Type*} [Fintype d] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **`L^∞` contractivity**: if `‖f y‖ ≤ M` for all `y : UnitAddTorus d`, then
`‖mFejerConv N f x‖ ≤ M` for every bandwidth tuple `N : d → ℕ` and every `x : UnitAddTorus d`. -/
theorem norm_mFejerConv_le_of_forall_norm_le {f : UnitAddTorus d → E} {M : ℝ}
    (hM : ∀ y, ‖f y‖ ≤ M) (N : d → ℕ) (x : UnitAddTorus d) :
    ‖mFejerConv N f x‖ ≤ M := by
  have hM0 : 0 ≤ M := (norm_nonneg (f 0)).trans (hM 0)
  rw [mFejerConv_def]
  by_cases hN : ∀ i : d, 0 < N i
  · by_cases hint : Integrable fun y : UnitAddTorus d ↦ mFejerKernel N y • f (x - y)
    · calc
        ‖∫ y : UnitAddTorus d, mFejerKernel N y • f (x - y)‖
            ≤ ∫ y : UnitAddTorus d, ‖mFejerKernel N y • f (x - y)‖ :=
              norm_integral_le_integral_norm _
        _ ≤ ∫ y : UnitAddTorus d, mFejerKernel N y * M := by
              refine integral_mono hint.norm ((integrable_mFejerKernel N).mul_const M) fun y ↦ ?_
              rw [norm_smul, Real.norm_of_nonneg (mFejerKernel_nonneg N y)]
              exact mul_le_mul_of_nonneg_left (hM (x - y)) (mFejerKernel_nonneg N y)
        _ = M := by
              rw [integral_mul_const, integral_mFejerKernel hN, one_mul]
    · rw [integral_undef hint, norm_zero]
      exact hM0
  · push Not at hN
    obtain ⟨i₀, hi₀⟩ := hN
    simp_rw [mFejerKernel_eq_zero_of_exists_zero ⟨i₀, Nat.eq_zero_of_le_zero hi₀⟩, zero_smul,
      integral_zero, norm_zero]
    exact hM0

/-- For every continuous map `f : C(UnitAddTorus d, E)` and every bandwidth tuple `N : d → ℕ`, the
Fejér convolution `mFejerConv N f` is continuous on `UnitAddTorus d`. -/
@[fun_prop]
theorem continuous_mFejerConv (N : d → ℕ) (f : C(UnitAddTorus d, E)) :
    Continuous (mFejerConv N f) := by
  have hfun : mFejerConv N f =
      fun x : UnitAddTorus d ↦ ∫ y : UnitAddTorus d, mFejerKernel N y • f (x - y) := by
    ext x
    exact mFejerConv_def N f x
  rw [hfun]
  refine continuous_of_dominated
    (bound := fun _ : UnitAddTorus d ↦ (∏ i : d, (N i : ℝ)) * ‖f‖) ?_ ?_ (integrable_const _) ?_
  · intro x
    exact ((continuous_mFejerKernel N).smul
      (f.continuous.comp (continuous_const.sub continuous_id))).aestronglyMeasurable
  · intro x
    refine Eventually.of_forall fun y ↦ ?_
    rw [norm_smul, Real.norm_of_nonneg (mFejerKernel_nonneg N y)]
    exact mul_le_mul (mFejerKernel_le_prod N y) (f.norm_coe_le_norm (x - y))
      (norm_nonneg _) (Finset.prod_nonneg fun i _ ↦ Nat.cast_nonneg (N i))
  · refine Eventually.of_forall fun y ↦ ?_
    fun_prop

/-- Bundled continuous-map form of the multidimensional Fejér–Cesàro convolution operator on
`C(UnitAddTorus d, E)`. -/
def mFejerConvContinuousMap (N : d → ℕ) (f : C(UnitAddTorus d, E)) : C(UnitAddTorus d, E) :=
  ⟨mFejerConv N f, continuous_mFejerConv N f⟩

/-- Definitional unfolding of `PaperLib.UnitAddTorus.mFejerConvContinuousMap`. -/
theorem mFejerConvContinuousMap_def (N : d → ℕ) (f : C(UnitAddTorus d, E)) :
    mFejerConvContinuousMap N f = ⟨mFejerConv N f, continuous_mFejerConv N f⟩ := by
  rfl

/-- Pointwise evaluation of `PaperLib.UnitAddTorus.mFejerConvContinuousMap`. -/
@[simp, grind =]
theorem mFejerConvContinuousMap_apply (N : d → ℕ) (f : C(UnitAddTorus d, E))
    (x : UnitAddTorus d) :
    mFejerConvContinuousMap N f x = mFejerConv N f x := by
  rfl

/-- `mFejerConvContinuousMap N` maps the zero continuous function to zero. -/
@[simp, grind =]
theorem mFejerConvContinuousMap_zero (N : d → ℕ) :
    mFejerConvContinuousMap N (0 : C(UnitAddTorus d, E)) = 0 := by
  ext x
  simp

/-- Sup-norm contractivity of `mFejerConvContinuousMap N` on `C(UnitAddTorus d, E)`. -/
theorem norm_mFejerConvContinuousMap_le (N : d → ℕ) (f : C(UnitAddTorus d, E)) :
    ‖mFejerConvContinuousMap N f‖ ≤ ‖f‖ :=
  (ContinuousMap.norm_le _ (norm_nonneg f)).mpr fun x ↦
    norm_mFejerConv_le_of_forall_norm_le f.norm_coe_le_norm N x

end ContractionAndContinuousMap

section BanachSpace

variable {d : Type*} [Fintype d]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- **Constant reproduction**: in any real Banach space `E`, whenever every coordinate bandwidth is
positive (`∀ i, 0 < N i`), `mFejerConv N` reproduces every constant function `fun _ ↦ c`. -/
@[simp]
theorem mFejerConv_const {N : d → ℕ} (hN : ∀ i, 0 < N i) (c : E) (x : UnitAddTorus d) :
    mFejerConv N (fun _ ↦ c) x = c := by
  rw [mFejerConv_def, integral_smul_const, integral_mFejerKernel hN, one_smul]

/-- For positive coordinate bandwidths `∀ i, 0 < N i`, `mFejerConvContinuousMap N` reproduces every
constant continuous map in a real Banach space `E`. -/
@[simp, grind =]
theorem mFejerConvContinuousMap_const {N : d → ℕ} (hN : ∀ i, 0 < N i) (c : E) :
    mFejerConvContinuousMap N (ContinuousMap.const (UnitAddTorus d) c) =
      ContinuousMap.const (UnitAddTorus d) c := by
  ext x
  rw [mFejerConvContinuousMap_apply, ContinuousMap.const_apply]
  exact mFejerConv_const hN c x

private lemma mFejerConv_sub_apply_eq_integral {f : UnitAddTorus d → E} (hf : Continuous f)
    {N : d → ℕ} (hN : ∀ i, 0 < N i) (x : UnitAddTorus d) :
    mFejerConv N f x - f x =
      ∫ y : UnitAddTorus d, mFejerKernel N y • (f (x - y) - f x) := by
  have hint_sub : Integrable fun y : UnitAddTorus d ↦ mFejerKernel N y • f (x - y) :=
    ((continuous_mFejerKernel N).smul
      (hf.comp (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport
        (.of_compactSpace _)
  have hint_const : Integrable fun y : UnitAddTorus d ↦ mFejerKernel N y • f x :=
    ((continuous_mFejerKernel N).smul continuous_const).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  calc
    mFejerConv N f x - f x
        = mFejerConv N f x - mFejerConv N (fun _ ↦ f x) x := by
          rw [mFejerConv_const hN]
    _ = (∫ y : UnitAddTorus d, mFejerKernel N y • f (x - y)) -
          ∫ y : UnitAddTorus d, mFejerKernel N y • f x := by
          rw [mFejerConv_def, mFejerConv_def]
    _ = ∫ y : UnitAddTorus d, (mFejerKernel N y • f (x - y) - mFejerKernel N y • f x) :=
          (integral_sub hint_sub hint_const).symm
    _ = ∫ y : UnitAddTorus d, mFejerKernel N y • (f (x - y) - f x) := by
          simp_rw [smul_sub]

/-! ### 3. Multidimensional Fejér uniform convergence theorem -/

/-- **Explicit `ε` uniform error bound for multidimensional Fejér convolution**: for every real
Banach space `E`, every `f : C(UnitAddTorus d, E)`, and every `ε > 0`, eventually along
`Filter.pi fun _ ↦ Filter.atTop` one has `‖mFejerConv N f x - f x‖ < ε` uniformly in
`x : UnitAddTorus d`. -/
theorem eventually_norm_mFejerConvContinuousMap_sub_lt (f : C(UnitAddTorus d, E)) {ε : ℝ}
    (hε : 0 < ε) :
    ∀ᶠ N : d → ℕ in Filter.pi (fun _ ↦ atTop),
      ∀ x : UnitAddTorus d, ‖mFejerConv N f x - f x‖ < ε := by
  have huc : UniformContinuous f := CompactSpace.uniformContinuous_of_continuous f.continuous
  obtain ⟨δ, hδ, hδ_uc⟩ := Metric.uniformContinuous_iff.mp huc (ε / 2) (half_pos hε)
  let U : Set (UnitAddTorus d) := Metric.ball 0 δ
  have hU_meas : MeasurableSet U := Metric.isOpen_ball.measurableSet
  have hden_pos : 0 < 2 * ‖f‖ + 1 := by positivity
  have htail_eps : 0 < ε / (2 * (2 * ‖f‖ + 1)) := by positivity
  have hev_tail : ∀ᶠ N : d → ℕ in Filter.pi (fun _ ↦ atTop),
      ∫ y in Uᶜ, mFejerKernel N y < ε / (2 * (2 * ‖f‖ + 1)) :=
    (tendsto_setIntegral_compl_mFejerKernel (Metric.ball_mem_nhds 0 hδ)).eventually
      (gt_mem_nhds htail_eps)
  filter_upwards [eventually_forall_pos_pi_atTop, hev_tail] with N hN htail x
  have hint_diff :
      Integrable fun y : UnitAddTorus d ↦ mFejerKernel N y * ‖f (x - y) - f x‖ :=
    ((continuous_mFejerKernel N).mul
      ((f.continuous.comp (continuous_const.sub continuous_id)).sub
        continuous_const).norm).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hnear : ∫ y in U, mFejerKernel N y * ‖f (x - y) - f x‖ ≤ ε / 2 := by
    calc
      ∫ y in U, mFejerKernel N y * ‖f (x - y) - f x‖
          ≤ ∫ y in U, mFejerKernel N y * (ε / 2) := by
            refine setIntegral_mono_on hint_diff.integrableOn
              ((integrable_mFejerKernel N).mul_const _).integrableOn hU_meas fun y hy ↦ ?_
            have hdist : dist (x - y) x < δ := by
              have hy0 : dist y 0 < δ := Metric.mem_ball.mp hy
              rwa [dist_eq_norm, sub_sub_cancel_left, norm_neg, ← dist_zero_right]
            have hlt : ‖f (x - y) - f x‖ < ε / 2 := by
              simpa only [dist_eq_norm] using hδ_uc hdist
            exact mul_le_mul_of_nonneg_left hlt.le (mFejerKernel_nonneg N y)
      _ ≤ ∫ y : UnitAddTorus d, mFejerKernel N y * (ε / 2) :=
            setIntegral_le_integral ((integrable_mFejerKernel N).mul_const _)
              (Eventually.of_forall fun y ↦
                mul_nonneg (mFejerKernel_nonneg N y) (half_pos hε).le)
      _ = ε / 2 := by
            rw [integral_mul_const, integral_mFejerKernel hN, one_mul]
  have hfar : ∫ y in Uᶜ, mFejerKernel N y * ‖f (x - y) - f x‖ < ε / 2 := by
    calc
      ∫ y in Uᶜ, mFejerKernel N y * ‖f (x - y) - f x‖
          ≤ ∫ y in Uᶜ, mFejerKernel N y * (2 * ‖f‖ + 1) := by
            refine setIntegral_mono_on hint_diff.integrableOn
              ((integrable_mFejerKernel N).mul_const _).integrableOn hU_meas.compl fun y _ ↦ ?_
            have hbound : ‖f (x - y) - f x‖ ≤ 2 * ‖f‖ + 1 := by
              have h1 := f.norm_coe_le_norm (x - y)
              have h2 := f.norm_coe_le_norm x
              have h3 := norm_sub_le (f (x - y)) (f x)
              linarith
            exact mul_le_mul_of_nonneg_left hbound (mFejerKernel_nonneg N y)
      _ = (∫ y in Uᶜ, mFejerKernel N y) * (2 * ‖f‖ + 1) := integral_mul_const _ _
      _ < (ε / (2 * (2 * ‖f‖ + 1))) * (2 * ‖f‖ + 1) :=
            mul_lt_mul_of_pos_right htail hden_pos
      _ = ε / 2 := by
            field_simp [hden_pos.ne']
  calc
    ‖mFejerConv N f x - f x‖
        = ‖∫ y : UnitAddTorus d, mFejerKernel N y • (f (x - y) - f x)‖ := by
          rw [mFejerConv_sub_apply_eq_integral f.continuous hN x]
    _ ≤ ∫ y : UnitAddTorus d, ‖mFejerKernel N y • (f (x - y) - f x)‖ :=
          norm_integral_le_integral_norm _
    _ = ∫ y : UnitAddTorus d, mFejerKernel N y * ‖f (x - y) - f x‖ := by
          refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
          dsimp only
          rw [norm_smul, Real.norm_of_nonneg (mFejerKernel_nonneg N y)]
    _ = (∫ y in U, mFejerKernel N y * ‖f (x - y) - f x‖) +
          ∫ y in Uᶜ, mFejerKernel N y * ‖f (x - y) - f x‖ :=
          (integral_add_compl hU_meas hint_diff).symm
    _ < ε / 2 + ε / 2 := add_lt_add_of_le_of_lt hnear hfar
    _ = ε := add_halves ε

/-- **Multidimensional Fejér uniform convergence theorem**: for every real Banach space `E` and
every continuous function `f : C(UnitAddTorus d, E)`, `mFejerConv N f` converges uniformly to `f`
on `UnitAddTorus d` as each coordinate bandwidth `N i → ∞` independently along
`Filter.pi fun _ ↦ Filter.atTop`. -/
theorem tendstoUniformly_mFejerConv (f : C(UnitAddTorus d, E)) :
    TendstoUniformly (fun N : d → ℕ ↦ mFejerConv N f) f (Filter.pi fun _ ↦ atTop) := by
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  filter_upwards [eventually_norm_mFejerConvContinuousMap_sub_lt f hε] with N hN x
  rw [dist_comm, dist_eq_norm]
  exact hN x

/-- Norm-topology formulation of multidimensional Fejér uniform convergence in the Banach space
`C(UnitAddTorus d, E)`. -/
theorem tendsto_mFejerConvContinuousMap (f : C(UnitAddTorus d, E)) :
    Tendsto (fun N : d → ℕ ↦ mFejerConvContinuousMap N f)
      (Filter.pi fun _ ↦ atTop) (nhds f) :=
  ContinuousMap.tendsto_iff_tendstoUniformly.mpr (tendstoUniformly_mFejerConv f)

/-! ### 4. Quantitative finite-sample nonparametric Hölder bias bound -/

/-- **Quantitative finite-sample coordinatewise Hölder bias bound**: if `f : UnitAddTorus d → E` is
continuous into a real Banach space `E` and satisfies the coordinatewise `α`-Hölder bound
`‖f x - f y‖ ≤ L * ∑ i, ‖x i - y i‖ ^ α` with `0 < α < 1` and `0 ≤ L`, then for every bandwidth
tuple `N : d → ℕ` with `∀ i, 0 < N i` and every `x : UnitAddTorus d`,
`‖mFejerConv N f x - f x‖ ≤ L * ((3 - 2 * α) / (2 * (1 - α))) * ∑ i, (N i : ℝ) ^ (-α)`. -/
theorem norm_mFejerConv_sub_le_of_coordHolder {f : UnitAddTorus d → E} (hf : Continuous f)
    {α L : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) (hL : 0 ≤ L)
    (hH : ∀ x y : UnitAddTorus d, ‖f x - f y‖ ≤ L * ∑ i : d, ‖x i - y i‖ ^ α)
    {N : d → ℕ} (hN : ∀ i, 0 < N i) (x : UnitAddTorus d) :
    ‖mFejerConv N f x - f x‖ ≤
      L * ((3 - 2 * α) / (2 * (1 - α))) * ∑ i : d, (N i : ℝ) ^ (-α) := by
  classical
  have hint_diff :
      Integrable fun y : UnitAddTorus d ↦ mFejerKernel N y * ‖f (x - y) - f x‖ :=
    ((continuous_mFejerKernel N).mul
      ((hf.comp (continuous_const.sub continuous_id)).sub
        continuous_const).norm).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hint_coord (i : d) :
      Integrable fun y : UnitAddTorus d ↦ mFejerKernel N y * ‖y i‖ ^ α :=
    ((continuous_mFejerKernel N).mul
      (((continuous_apply i).norm).rpow_const
        fun _ ↦ Or.inr hα₀.le)).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hint_sum :
      Integrable fun y : UnitAddTorus d ↦ mFejerKernel N y * (L * ∑ i : d, ‖y i‖ ^ α) := by
    have hcont : Continuous fun y : UnitAddTorus d ↦ mFejerKernel N y * (L * ∑ i : d, ‖y i‖ ^ α) :=
      (continuous_mFejerKernel N).mul (continuous_const.mul
        (continuous_finsetSum Finset.univ fun i _ ↦
          ((continuous_apply i).norm).rpow_const fun _ ↦ Or.inr hα₀.le))
    exact hcont.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hfactor (i : d) :
      ∫ y : UnitAddTorus d, mFejerKernel N y * ‖y i‖ ^ α =
        ∫ u : UnitAddCircle, AddCircle.fejerKernel (N i) u * ‖u‖ ^ α := by
    let g : d → UnitAddCircle → ℝ := fun j u ↦
      AddCircle.fejerKernel (N j) u * if j = i then ‖u‖ ^ α else 1
    have hfg (y : UnitAddTorus d) :
        mFejerKernel N y * ‖y i‖ ^ α = ∏ j : d, g j (y j) := by
      simp only [g]
      rw [Finset.prod_mul_distrib, ← mFejerKernel_def, Finset.prod_ite_eq']
      simp
    simp_rw [hfg]
    rw [show (∫ y : UnitAddTorus d, ∏ j : d, g j (y j)) =
          ∫ y : d → UnitAddCircle, ∏ j : d, g j (y j) from rfl,
      integral_fintype_prod_volume_eq_prod g, Finset.prod_eq_single i]
    · simp [g]
    · intro j _ hji
      simp [g, hji, AddCircle.integral_fejerKernel (hN j)]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  calc
    ‖mFejerConv N f x - f x‖
        = ‖∫ y : UnitAddTorus d, mFejerKernel N y • (f (x - y) - f x)‖ := by
          rw [mFejerConv_sub_apply_eq_integral hf hN x]
    _ ≤ ∫ y : UnitAddTorus d, ‖mFejerKernel N y • (f (x - y) - f x)‖ :=
          norm_integral_le_integral_norm _
    _ = ∫ y : UnitAddTorus d, mFejerKernel N y * ‖f (x - y) - f x‖ := by
          refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
          dsimp only
          rw [norm_smul, Real.norm_of_nonneg (mFejerKernel_nonneg N y)]
    _ ≤ ∫ y : UnitAddTorus d, mFejerKernel N y * (L * ∑ i : d, ‖y i‖ ^ α) := by
          refine integral_mono hint_diff hint_sum fun y ↦ ?_
          have hhy : ‖f (x - y) - f x‖ ≤ L * ∑ i : d, ‖y i‖ ^ α := by
            refine (hH (x - y) x).trans_eq ?_
            congr 1
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Pi.sub_apply, sub_sub_cancel_left, norm_neg]
          exact mul_le_mul_of_nonneg_left hhy (mFejerKernel_nonneg N y)
    _ = L * ∑ i : d, ∫ y : UnitAddTorus d, mFejerKernel N y * ‖y i‖ ^ α := by
          have hlin (y : UnitAddTorus d) :
              mFejerKernel N y * (L * ∑ i : d, ‖y i‖ ^ α) =
                L * ∑ i : d, mFejerKernel N y * ‖y i‖ ^ α := by
            rw [← mul_assoc, mul_comm (mFejerKernel N y) L, mul_assoc, Finset.mul_sum]
          simp_rw [hlin]
          rw [integral_const_mul, integral_finsetSum Finset.univ fun i _ ↦ hint_coord i]
    _ = L * ∑ i : d, ∫ u : UnitAddCircle, AddCircle.fejerKernel (N i) u * ‖u‖ ^ α := by
          congr 1
          exact Finset.sum_congr rfl fun i _ ↦ hfactor i
    _ ≤ L * ∑ i : d, ((3 - 2 * α) / (2 * (1 - α)) * (N i : ℝ) ^ (-α)) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦
            AddCircle.integral_fejerKernel_mul_norm_rpow_le (hN i) hα₀ hα₁) hL
    _ = L * ((3 - 2 * α) / (2 * (1 - α))) * ∑ i : d, (N i : ℝ) ^ (-α) := by
          rw [← Finset.mul_sum, mul_assoc]

/-- **Quantitative finite-sample metric Hölder bias bound**: if `f : UnitAddTorus d → E` satisfies
`‖f x - f y‖ ≤ C * dist x y ^ α` for all `x, y : UnitAddTorus d` with `0 < α < 1` and `0 ≤ C`,
then `f` is automatically continuous and satisfies
`‖mFejerConv N f x - f x‖ ≤ C * ((3 - 2 * α) / (2 * (1 - α))) * ∑ i, (N i : ℝ) ^ (-α)` for all
positive bandwidth tuples `∀ i, 0 < N i` and all `x : UnitAddTorus d`. -/
theorem norm_mFejerConv_sub_le_of_dist_rpow_le {f : UnitAddTorus d → E}
    {α C : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) (hC : 0 ≤ C)
    (hH : ∀ x y : UnitAddTorus d, ‖f x - f y‖ ≤ C * dist x y ^ α)
    {N : d → ℕ} (hN : ∀ i, 0 < N i) (x : UnitAddTorus d) :
    ‖mFejerConv N f x - f x‖ ≤
      C * ((3 - 2 * α) / (2 * (1 - α))) * ∑ i : d, (N i : ℝ) ^ (-α) := by
  have hf_cont : Continuous f := by
    rw [continuous_iff_continuousAt]
    intro z
    rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
    have hupper : Tendsto (fun w : UnitAddTorus d ↦ C * dist w z ^ α) (nhds z) (nhds 0) := by
      have hcont_u : Continuous fun w : UnitAddTorus d ↦ C * dist w z ^ α :=
        continuous_const.mul
          ((continuous_id.dist continuous_const).rpow_const fun _ ↦ Or.inr hα₀.le)
      simpa [Real.zero_rpow hα₀.ne'] using hcont_u.tendsto z
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper
      (fun _ ↦ dist_nonneg) fun w ↦ ?_
    rw [dist_eq_norm]
    exact hH w z
  have hH_coord : ∀ z w : UnitAddTorus d, ‖f z - f w‖ ≤ C * ∑ i : d, ‖z i - w i‖ ^ α := by
    intro z w
    refine (hH z w).trans (mul_le_mul_of_nonneg_left ?_ hC)
    rcases isEmpty_or_nonempty d with hd | hd
    · rw [Subsingleton.elim z w, dist_self, Real.zero_rpow hα₀.ne']
      simp
    · obtain ⟨i₀, _, hi₀⟩ :=
        Finset.exists_max_image Finset.univ (fun i : d ↦ dist (z i) (w i)) Finset.univ_nonempty
      have hdist_le : dist z w ≤ dist (z i₀) (w i₀) :=
        (dist_pi_le_iff dist_nonneg).mpr fun i ↦ hi₀ i (Finset.mem_univ i)
      calc
        dist z w ^ α ≤ dist (z i₀) (w i₀) ^ α :=
          Real.rpow_le_rpow dist_nonneg hdist_le hα₀.le
        _ = ‖z i₀ - w i₀‖ ^ α := by rw [dist_eq_norm]
        _ ≤ ∑ i : d, ‖z i - w i‖ ^ α :=
          Finset.single_le_sum (f := fun i : d ↦ ‖z i - w i‖ ^ α)
            (fun i _ ↦ Real.rpow_nonneg (norm_nonneg (z i - w i)) α) (Finset.mem_univ i₀)
  exact norm_mFejerConv_sub_le_of_coordHolder hf_cont hα₀ hα₁ hC hH_coord hN x

/-- **`HolderWith` bridge for the finite-sample Hölder bias bound**: for `0 < α < 1` in `ℝ≥0` and
any `HolderWith C α f` function `f : UnitAddTorus d → E` into a real Banach space,
`‖mFejerConv N f x - f x‖ ≤ C * ((3 - 2 * α) / (2 * (1 - α))) * ∑ i, (N i : ℝ) ^ (-α)`. -/
theorem norm_mFejerConv_sub_le_of_holderWith {f : UnitAddTorus d → E}
    {C α : ℝ≥0} (hα₀ : 0 < α) (hα₁ : α < 1) (hf : HolderWith C α f)
    {N : d → ℕ} (hN : ∀ i, 0 < N i) (x : UnitAddTorus d) :
    ‖mFejerConv N f x - f x‖ ≤
      (C : ℝ) * ((3 - 2 * (α : ℝ)) / (2 * (1 - (α : ℝ)))) *
        ∑ i : d, (N i : ℝ) ^ (-(α : ℝ)) := by
  refine norm_mFejerConv_sub_le_of_dist_rpow_le (NNReal.coe_pos.mpr hα₀)
    (NNReal.coe_lt_one.mpr hα₁) C.coe_nonneg (fun z w ↦ ?_) hN x
  simpa only [dist_eq_norm] using hf.dist_le z w

end BanachSpace

end PaperLib.UnitAddTorus
