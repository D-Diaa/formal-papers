module

public import PaperLib.Analysis.EllipticCriticalSet.Basic
public import Mathlib.MeasureTheory.Measure.Hausdorff

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.MeasureTheory.Measure.Hausdorff

/-!
# Low-Dimensional Critical-Set Rigidity and Simon's Three-Dimensional Example

This module establishes the low-dimensional and degenerate regimes calibrating codimension-two
critical-set bounds for divergence-form elliptic operators $\mathrm{div}(A \nabla u) = 0$, together
with Leon Simon's three-dimensional variable-coefficient construction separating the critical set
$\mathcal{C}(u)$ from the singular set $\mathcal{S}(u)$:

1. **Affine solutions, constant degeneracy, zero-dimensional collapse, and planar counting**:
   non-zero affine functions on real inner product spaces have empty critical sets and zero
   Hausdorff critical-set measure; constant functions have full critical sets and infinite
   $(d - 2)$-Hausdorff measure on every open ball; in dimension $d = 0$ every function is constant
   with full critical set; and in dimension $d = 2$ the $(2 - 2)$-Hausdorff measure coincides with
   `Measure.count` via `TauCeti.hausdorffMeasure_zero_eq_count`, converting measure bounds into
   finiteness and explicit cardinality bounds.
2. **Unconditional one-dimensional critical-set emptiness**:
   by the one-dimensional Du Bois--Reymond constancy lemma on open intervals, every non-constant
   weak solution of $\mathrm{div}(A \nabla u) = 0$ on $B_R(x_0) \subseteq \mathbb{R}^1$ with
   uniformly elliptic continuous scalar coefficient $A_{00}$ has empty critical set.
3. **Simon's three-dimensional divergence-form example**:
   for $u_g(x_0, x_1, x_2) = x_0 x_1 + g(x_2)^2$ and the symmetric matrix field $A_a(x)$ with
   off-diagonal $(0, 1)$-entry $a(x_2)$, the ODE $2 a + (g^2)'' = 0$ produces weak solutions of
   $\mathrm{div}(A_a \nabla u_g) = 0$; instantiating $g(t) = 1 + \frac{1}{16} \sin t$ and
   $a(t) = \frac{1}{16} \sin t - \frac{1}{256} (\cos^2 t - \sin^2 t)$ yields a smooth non-constant
   weak solution with $(\frac{1}{2}, 2)$-elliptic Lipschitz coefficients whose singular set on
   $\mathbb{R}^3$ is empty while its critical set is infinite and meets $B_2(0) \subset B_4(0)$.

## Main declarations

- `ellipticCriticalSet_inner_add_const_of_ne_zero`,
  `hausdorffMeasure_ellipticCriticalSet_inner_add_const_of_ne_zero`, `ellipticCriticalSet_const`,
  `hausdorffMeasure_codim_two_ball_eq_top`,
  `hausdorffMeasure_ellipticCriticalSet_const_inter_ball_eq_top`.
- `not_exists_ne_on_zero_dim`, `ellipticCriticalSet_zero_dim`,
  `hausdorffMeasure_planar_codim_two_eq_count`,
  `finite_and_ncard_le_of_hausdorffMeasure_planar_le`.
- `ellipticCriticalSet_one_dim_eq_empty`, `hausdorffMeasure_ellipticCriticalSet_one_dim`.
- `simonThreeDimExample`, `contDiff_simonThreeDimExample`, `simonEllipticMatrix`,
  `contDiff_simonEllipticMatrix_entry`, `ellipticCriticalSet_simonThreeDimExample`,
  `ellipticSingularSet_simonThreeDimExample`, `isUniformlyEllipticMatrixField_simonEllipticMatrix`,
  `hasHolderMatrixBound_simonEllipticMatrix`, `isWeakDivFormSolutionOn_simonThreeDimExample`.
- `simonOscillatingWave`, `contDiff_simonThreeDimExample_simonOscillatingWave`,
  `simonOscillatingCoeff`, `contDiff_simonEllipticMatrix_simonOscillatingCoeff_entry`,
  `isUniformlyEllipticMatrixField_simonOscillatingCoeff`,
  `hasHolderMatrixBound_simonOscillatingCoeff`, `isWeakDivFormSolutionOn_simonOscillatingWave`,
  `exists_ne_on_ball_simonOscillatingWave`, `ellipticSingularSet_simonOscillatingWave`,
  `infinite_ellipticCriticalSet_simonOscillatingWave`,
  `nonempty_ellipticCriticalSet_simonOscillatingWave_inter_ball`,
  `nonempty_diff_critical_singular_simonOscillatingWave`.
-/

@[expose] public section

section AffineCriticalSets

open MeasureTheory Set
open scoped RealInnerProductSpace

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

private lemma fderiv_inner_add_const (v : F) (c₀ : ℝ) (x : F) :
    fderiv ℝ (fun y ↦ ⟪v, y⟫ + c₀) x = innerSL ℝ v :=
  (((innerSL ℝ v).hasFDerivAt).add_const c₀).fderiv

/-- Every affine function $x \mapsto \langle v, x \rangle + c_0$ with non-zero gradient $v \ne 0$
on a real inner product space $F$ has empty critical set on every subset $U \subseteq F$. -/
theorem ellipticCriticalSet_inner_add_const_of_ne_zero {v : F} (hv : v ≠ 0) (c₀ : ℝ)
    (U : Set F) : ellipticCriticalSet (fun x ↦ ⟪v, x⟫ + c₀) U = ∅ := by
  ext x
  rw [mem_ellipticCriticalSet_iff, fderiv_inner_add_const]
  simp only [mem_empty_iff_false, iff_false, not_and]
  intro _ h0
  have hvv : ⟪v, v⟫ = 0 := by simpa using DFunLike.congr_fun h0 v
  exact hv (inner_self_eq_zero.mp hvv)

/-- Every affine function $x \mapsto \langle v, x \rangle + c_0$ with $v \ne 0$ on a real Borel
inner product space $F$ has vanishing $s$-dimensional Hausdorff critical-set measure for all
$s \in \mathbb{R}$. -/
theorem hausdorffMeasure_ellipticCriticalSet_inner_add_const_of_ne_zero
    [MeasurableSpace F] [BorelSpace F] {v : F} (hv : v ≠ 0) (c₀ : ℝ) (U S : Set F) (s : ℝ) :
    μH[s] (ellipticCriticalSet (fun x ↦ ⟪v, x⟫ + c₀) U ∩ S) = 0 := by
  rw [ellipticCriticalSet_inner_add_const_of_ne_zero hv c₀ U, empty_inter, measure_empty]

end AffineCriticalSets

section ConstantZeroDimAndPlanarCounting

open MeasureTheory Metric Set
open scoped ENNReal

/-- The critical set of any constant function $u \equiv c$ on a subset $U$ of a real normed space
$E$ equals $U$. -/
@[simp] theorem ellipticCriticalSet_const {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (c : ℝ) (U : Set E) : ellipticCriticalSet (fun _ : E ↦ c) U = U := by
  ext x; simp [mem_ellipticCriticalSet_iff]

/-- Every nonempty open ball $B_r(x_0) \subseteq \mathbb{R}^d$ ($r > 0$) has infinite
$(d - 2)$-dimensional Hausdorff measure $\mathcal{H}^{d-2}(B_r(x_0)) = \infty$. -/
theorem hausdorffMeasure_codim_two_ball_eq_top {d : ℕ} (x₀ : EuclideanSpace ℝ (Fin d))
    {r : ℝ} (hr : 0 < r) : μH[(d - 2 : ℝ)] (ball x₀ r) = ⊤ := by
  have hlt : (d - 2 : ℝ) < (Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) : ℝ) := by
    rw [finrank_euclideanSpace, Fintype.card_fin]
    linarith
  have hpos : 0 < μH[(Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) : ℝ)] (ball x₀ r) :=
    isOpen_ball.measure_pos _ ⟨x₀, mem_ball_self hr⟩
  rcases Measure.hausdorffMeasure_zero_or_top hlt (ball x₀ r) with h0 | htop
  · exact absurd h0 hpos.ne'
  · exact htop

/-- For any constant function $u \equiv c$ on $\mathbb{R}^d$ and radii $0 < r \le R$,
$\mathcal{H}^{d-2}(\mathcal{C}(u, B_R(x_0)) \cap B_r(x_0)) = \infty$. -/
theorem hausdorffMeasure_ellipticCriticalSet_const_inter_ball_eq_top {d : ℕ} (c : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) {R r : ℝ} (hr : 0 < r) (hrR : r ≤ R) :
    μH[(d - 2 : ℝ)]
      (ellipticCriticalSet (fun _ : EuclideanSpace ℝ (Fin d) ↦ c) (ball x₀ R) ∩ ball x₀ r) = ⊤ := by
  rw [ellipticCriticalSet_const, inter_eq_self_of_subset_right (ball_subset_ball hrR)]
  exact hausdorffMeasure_codim_two_ball_eq_top x₀ hr

/-- On $\mathbb{R}^0$, no real-valued function takes two distinct values on any subset. -/
theorem not_exists_ne_on_zero_dim (u : EuclideanSpace ℝ (Fin 0) → ℝ)
    (U : Set (EuclideanSpace ℝ (Fin 0))) : ¬ (∃ x ∈ U, ∃ y ∈ U, u x ≠ u y) := by
  rintro ⟨x, _, y, _, hne⟩; exact hne (congrArg u (Subsingleton.elim x y))

/-- On $\mathbb{R}^0$, the critical set of every function $u$ on $U \subseteq \mathbb{R}^0$ equals
$U$. -/
@[simp] theorem ellipticCriticalSet_zero_dim (u : EuclideanSpace ℝ (Fin 0) → ℝ)
    (U : Set (EuclideanSpace ℝ (Fin 0))) : ellipticCriticalSet u U = U := by
  ext x; simp only [mem_ellipticCriticalSet_iff, and_iff_left_iff_imp]
  intro _; ext v; rw [Subsingleton.elim v 0, map_zero, zero_apply]

/-- In dimension $d = 2$, the codimension-two Hausdorff measure $\mathcal{H}^{2 - 2}$ on
$\mathbb{R}^2$ coincides with counting measure `Measure.count`. -/
theorem hausdorffMeasure_planar_codim_two_eq_count :
    (μH[(2 - 2 : ℝ)] : Measure (EuclideanSpace ℝ (Fin 2))) = Measure.count := by
  rw [sub_self, TauCeti.hausdorffMeasure_zero_eq_count]

/-- Every planar set $E \subseteq \mathbb{R}^2$ satisfying $\mathcal{H}^{2 - 2}(E) \le C$ for a
real bound $C \ge 0$ is finite with cardinality $\mathrm{card}(E) \le \lfloor C \rfloor$. -/
theorem finite_and_ncard_le_of_hausdorffMeasure_planar_le
    {E : Set (EuclideanSpace ℝ (Fin 2))} {C : ℝ} (hC : 0 ≤ C)
    (hmeas : μH[(2 - 2 : ℝ)] E ≤ ENNReal.ofReal C) : E.Finite ∧ E.ncard ≤ ⌊C⌋₊ := by
  rw [hausdorffMeasure_planar_codim_two_eq_count] at hmeas
  rcases E.finite_or_infinite with hfin | hinf
  · refine ⟨hfin, ?_⟩
    rw [Measure.count_apply_finite E hfin, ← Set.ncard_eq_toFinset_card E hfin] at hmeas
    have hle : (E.ncard : ℝ) ≤ C := by
      have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hmeas
      simpa [ENNReal.toReal_ofReal hC] using h1
    exact Nat.le_floor hle
  · rw [Measure.count_apply_infinite hinf, top_le_iff] at hmeas
    exact absurd hmeas ENNReal.ofReal_ne_top

end ConstantZeroDimAndPlanarCounting

section OneDimensionalCriticalSets

open MeasureTheory Metric Set
open scoped ContDiff ENNReal

private lemma integrableOn_mul_normed_bump_Ioo {f b : ℝ → ℝ} {a b_hi c r : ℝ}
    (hf : ContinuousOn f (Ioo a b_hi)) (hb_cont : Continuous b) (hb_cs : HasCompactSupport b)
    (hb_ts : tsupport b = closedBall c r) (hca : a < c - r) (hcb : c + r < b_hi) :
    IntegrableOn (fun t ↦ f t * b t) (Ioo a b_hi) volume := by
  have hts_c : tsupport b ⊆ Ioo a b_hi := by
    rw [hb_ts, Real.closedBall_eq_Icc]
    exact Icc_subset_Ioo hca hcb
  exact ((hf.mul hb_cont.continuousOn).continuous_of_tsupport_subset isOpen_Ioo
    (tsupport_mul_subset_right.trans hts_c)).integrable_of_hasCompactSupport
    hb_cs.mul_left |>.integrableOn

private lemma abs_setIntegral_mul_normed_bump_sub_le {f b : ℝ → ℝ} {a b_hi c r ε₀ : ℝ}
    (hf : ContinuousOn f (Ioo a b_hi)) (hb_cont : Continuous b) (hb_cs : HasCompactSupport b)
    (hb_nonneg : ∀ t : ℝ, 0 ≤ b t) (hb_supp : Function.support b = ball c r)
    (hb_ts : tsupport b = closedBall c r) (hb_int_one : ∫ t : ℝ, b t = 1)
    (hloc : ∀ t ∈ Ioo a b_hi, dist t c < r → dist (f t) (f c) < ε₀)
    (hca : a < c - r) (hcb : c + r < b_hi) :
    |(∫ t in Ioo a b_hi, f t * b t) - f c| ≤ ε₀ := by
  have hb_int : Integrable b volume := hb_cont.integrable_of_hasCompactSupport hb_cs
  have hb_int_Ioo : (∫ t in Ioo a b_hi, b t) = 1 := by
    have hsupp : Function.support b ⊆ Ioo a b_hi := by
      rw [hb_supp, Real.ball_eq_Ioo]
      exact Ioo_subset_Ioo hca.le hcb.le
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun t ht ↦
      Classical.byContradiction fun hne0 ↦ ht (hsupp hne0)), hb_int_one]
  have hb_on : IntegrableOn b (Ioo a b_hi) volume := hb_int.integrableOn
  have hfc_on := integrableOn_mul_normed_bump_Ioo hf hb_cont hb_cs hb_ts hca hcb
  have hfc_eq : f c = ∫ t in Ioo a b_hi, f c * b t := by
    rw [integral_const_mul, hb_int_Ioo, mul_one]
  conv_lhs => rw [hfc_eq, ← integral_sub hfc_on (hb_on.const_mul (f c))]
  have hle_pt : ∀ t ∈ Ioo a b_hi, ‖f t * b t - f c * b t‖ ≤ ε₀ * b t := fun t ht ↦ by
    rw [← sub_mul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (hb_nonneg t)]
    by_cases hmem : t ∈ ball c r
    · exact mul_le_mul_of_nonneg_right ((Real.dist_eq (f t) (f c) ▸ hloc t ht hmem).le)
        (hb_nonneg t)
    · rw [Classical.byContradiction fun hne0 ↦ hmem (hb_supp ▸ hne0), mul_zero, mul_zero]
  calc ‖∫ t in Ioo a b_hi, (f t * b t - f c * b t)‖
      ≤ ∫ t in Ioo a b_hi, ‖f t * b t - f c * b t‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ t in Ioo a b_hi, ε₀ * b t :=
        setIntegral_mono_on (hfc_on.sub (hb_on.const_mul (f c))).norm
          (hb_on.const_mul ε₀) measurableSet_Ioo hle_pt
    _ = ε₀ := by rw [integral_const_mul, hb_int_Ioo, mul_one]

private lemma eqOn_of_integral_mul_deriv_eq_zero_Ioo {f : ℝ → ℝ} {a b_hi : ℝ}
    (hf : ContinuousOn f (Ioo a b_hi))
    (hweak : ∀ φ : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      tsupport φ ⊆ Ioo a b_hi → ∫ t in Ioo a b_hi, f t * deriv φ t = 0) :
    ∀ t₁ ∈ Ioo a b_hi, ∀ t₂ ∈ Ioo a b_hi, f t₁ = f t₂ := by
  intro t₁ ht₁ t₂ ht₂
  by_contra hne
  let ε₀ : ℝ := |f t₁ - f t₂| / 4
  have hε₀ : 0 < ε₀ := div_pos (abs_pos.mpr (sub_ne_zero.mpr hne)) (by norm_num)
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.continuousWithinAt_iff.mp (hf t₁ ht₁) ε₀ hε₀
  obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := Metric.continuousWithinAt_iff.mp (hf t₂ ht₂) ε₀ hε₀
  let m₁ : ℝ := min (min δ₁ δ₂) (min ((t₁ - a) / 2) ((b_hi - t₁) / 2))
  let m₂ : ℝ := min ((t₂ - a) / 2) ((b_hi - t₂) / 2)
  let r : ℝ := min m₁ m₂
  have hr_pos : 0 < r := lt_min
    (lt_min (lt_min hδ₁_pos hδ₂_pos)
      (lt_min (half_pos (sub_pos.mpr ht₁.1)) (half_pos (sub_pos.mpr ht₁.2))))
    (lt_min (half_pos (sub_pos.mpr ht₂.1)) (half_pos (sub_pos.mpr ht₂.2)))
  have hr_m₁ : r ≤ m₁ := min_le_left _ _
  have hr_m₂ : r ≤ m₂ := min_le_right _ _
  have hr_δ₁ : r ≤ δ₁ := (hr_m₁.trans (min_le_left _ _)).trans (min_le_left _ _)
  have hr_δ₂ : r ≤ δ₂ := (hr_m₁.trans (min_le_left _ _)).trans (min_le_right _ _)
  have hr_t₁a : r ≤ (t₁ - a) / 2 := (hr_m₁.trans (min_le_right _ _)).trans (min_le_left _ _)
  have hr_bt₁ : r ≤ (b_hi - t₁) / 2 := (hr_m₁.trans (min_le_right _ _)).trans (min_le_right _ _)
  have hr_t₂a : r ≤ (t₂ - a) / 2 := hr_m₂.trans (min_le_left _ _)
  have hr_bt₂ : r ≤ (b_hi - t₂) / 2 := hr_m₂.trans (min_le_right _ _)
  let B₁ : ContDiffBump t₁ := ⟨r / 2, r, half_pos hr_pos, half_lt_self hr_pos⟩
  let B₂ : ContDiffBump t₂ := ⟨r / 2, r, half_pos hr_pos, half_lt_self hr_pos⟩
  let b₁ : ℝ → ℝ := B₁.normed volume
  let b₂ : ℝ → ℝ := B₂.normed volume
  let η : ℝ → ℝ := fun t ↦ b₁ t - b₂ t
  have hη_cd : ContDiff ℝ (⊤ : ℕ∞) η := B₁.contDiff_normed.sub B₂.contDiff_normed
  have hη_int : Integrable η volume := B₁.integrable_normed.sub B₂.integrable_normed
  let φ : ℝ → ℝ := fun x ↦ ∫ t in a..x, η t
  have hφ_deriv : ∀ x : ℝ, HasDerivAt φ (η x) x := fun x ↦
    intervalIntegral.integral_hasDerivAt_right hη_int.intervalIntegrable
      (hη_cd.continuous.stronglyMeasurableAtFilter volume (nhds x))
      hη_cd.continuous.continuousAt
  have hφ_cd : ContDiff ℝ (⊤ : ℕ∞) φ := by
    rw [show ((⊤ : ℕ∞) : ℕ∞ω) = (∞ : ℕ∞ω) from rfl, contDiff_infty_iff_deriv]
    refine ⟨fun x ↦ (hφ_deriv x).differentiableAt, ?_⟩
    have hder_eq : deriv φ = η := funext fun x ↦ (hφ_deriv x).deriv
    rw [hder_eq]; exact hη_cd
  let L : ℝ := min (t₁ - r) (t₂ - r)
  let U_hi : ℝ := max (t₁ + r) (t₂ + r)
  have hLa : a < L := lt_min (by linarith [ht₁.1]) (by linarith [ht₂.1])
  have hUb : U_hi < b_hi := max_lt (by linarith [ht₁.2]) (by linarith [ht₂.2])
  have hb₁_supp : Function.support b₁ = ball t₁ r := B₁.support_normed_eq
  have hb₂_supp : Function.support b₂ = ball t₂ r := B₂.support_normed_eq
  have hφ_left : ∀ x : ℝ, x ≤ L → φ x = 0 := fun x hx ↦ by
    have hvan : ∀ t ∈ uIoc a x, η t = 0 := fun t ht ↦ by
      have htL : t ≤ L := (uIoc_subset_uIcc ht).2.trans (max_le hLa.le hx)
      have h1 : b₁ t = 0 := Classical.byContradiction fun hne0 ↦ by
        have hm : t ∈ Ioo (t₁ - r) (t₁ + r) := by rwa [← Real.ball_eq_Ioo, ← hb₁_supp]
        linarith [hm.1, htL.trans (min_le_left _ _)]
      have h2 : b₂ t = 0 := Classical.byContradiction fun hne0 ↦ by
        have hm : t ∈ Ioo (t₂ - r) (t₂ + r) := by rwa [← Real.ball_eq_Ioo, ← hb₂_supp]
        linarith [hm.1, htL.trans (min_le_right _ _)]
      simp [η, h1, h2]
    dsimp only [φ]
    by_cases hax : a ≤ x
    · rw [intervalIntegral.integral_of_le hax]
      exact setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦ hvan t (by rwa [uIoc_of_le hax])
    · rw [intervalIntegral.integral_of_ge (le_of_not_ge hax), neg_eq_zero]
      exact setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦
        hvan t (by rwa [uIoc_of_ge (le_of_not_ge hax)])
  have hφ_right : ∀ x : ℝ, U_hi ≤ x → φ x = 0 := fun x hx ↦ by
    have hax : a ≤ x :=
      hLa.le.trans ((min_le_left _ _).trans (by linarith [le_max_left (t₁ + r) (t₂ + r)]))
    have hint_one : ∀ (g : ℝ → ℝ) (c : ℝ), Function.support g = ball c r →
        (∫ s : ℝ, g s = 1) → a < c - r → c + r ≤ x → (∫ t in a..x, g t) = 1 :=
      fun g c hgs hgi hca hcx ↦ by
        rw [intervalIntegral.integral_of_le hax]
        have hsub : Function.support g ⊆ Ioc a x := by
          rw [hgs, Real.ball_eq_Ioo]
          exact fun t ht ↦ ⟨hca.trans ht.1, ht.2.le.trans hcx⟩
        rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun t ht ↦
          Classical.byContradiction fun hne0 ↦ ht (hsub hne0)), hgi]
    dsimp only [φ, η, b₁, b₂]
    rw [intervalIntegral.integral_sub B₁.integrable_normed.intervalIntegrable
      B₂.integrable_normed.intervalIntegrable,
      hint_one b₁ t₁ hb₁_supp B₁.integral_normed (by linarith [ht₁.1])
        ((le_max_left _ _).trans hx),
      hint_one b₂ t₂ hb₂_supp B₂.integral_normed (by linarith [ht₂.1])
        ((le_max_right _ _).trans hx), sub_self]
  have hsupp_sub : Function.support φ ⊆ Icc L U_hi := fun x hx ↦
    ⟨not_lt.mp fun hlt ↦ hx (hφ_left x hlt.le), not_lt.mp fun hgt ↦ hx (hφ_right x hgt.le)⟩
  have hφ_cs : HasCompactSupport φ :=
    HasCompactSupport.of_support_subset_isCompact isCompact_Icc hsupp_sub
  have htsupp_Ioo : tsupport φ ⊆ Ioo a b_hi :=
    (closure_minimal hsupp_sub isClosed_Icc).trans (Icc_subset_Ioo hLa hUb)
  have hzero := hweak φ hφ_cd hφ_cs htsupp_Ioo
  have hder_eq : ∀ t : ℝ, deriv φ t = η t := fun t ↦ (hφ_deriv t).deriv
  simp_rw [hder_eq] at hzero
  have h1_int := integrableOn_mul_normed_bump_Ioo hf (B₁.continuous_normed (μ := volume))
    (B₁.hasCompactSupport_normed (μ := volume)) (B₁.tsupport_normed_eq (μ := volume))
    (by linarith [ht₁.1]) (by linarith [ht₁.2])
  have h2_int := integrableOn_mul_normed_bump_Ioo hf (B₂.continuous_normed (μ := volume))
    (B₂.hasCompactSupport_normed (μ := volume)) (B₂.tsupport_normed_eq (μ := volume))
    (by linarith [ht₂.1]) (by linarith [ht₂.2])
  have hsplit : (fun t ↦ f t * η t) = (fun t ↦ f t * b₁ t) - (fun t ↦ f t * b₂ t) := by
    ext t; simp [η, mul_sub]
  rw [hsplit, Pi.sub_def, integral_sub h1_int h2_int, sub_eq_zero] at hzero
  have h_approx1 := abs_setIntegral_mul_normed_bump_sub_le hf (B₁.continuous_normed (μ := volume))
    (B₁.hasCompactSupport_normed (μ := volume)) (B₁.nonneg_normed (μ := volume)) hb₁_supp
    (B₁.tsupport_normed_eq (μ := volume)) (B₁.integral_normed (μ := volume))
    (fun t ht hlt ↦ hδ₁ ht (lt_of_lt_of_le hlt hr_δ₁))
    (by linarith [ht₁.1]) (by linarith [ht₁.2])
  have h_approx2 := abs_setIntegral_mul_normed_bump_sub_le hf (B₂.continuous_normed (μ := volume))
    (B₂.hasCompactSupport_normed (μ := volume)) (B₂.nonneg_normed (μ := volume)) hb₂_supp
    (B₂.tsupport_normed_eq (μ := volume)) (B₂.integral_normed (μ := volume))
    (fun t ht hlt ↦ hδ₂ ht (lt_of_lt_of_le hlt hr_δ₂))
    (by linarith [ht₂.1]) (by linarith [ht₂.2])
  rw [hzero] at h_approx1
  have heq : f t₁ - f t₂ = -((∫ t in Ioo a b_hi, f t * b₂ t) - f t₁) +
      ((∫ t in Ioo a b_hi, f t * b₂ t) - f t₂) := by ring
  have habs_le : |f t₁ - f t₂| ≤ 2 * ε₀ := by
    calc |f t₁ - f t₂| ≤ |(∫ t in Ioo a b_hi, f t * b₂ t) - f t₁| +
          |(∫ t in Ioo a b_hi, f t * b₂ t) - f t₂| := by
            conv_lhs => rw [heq]
            exact (abs_add_le _ _).trans_eq (by rw [abs_neg])
      _ ≤ 2 * ε₀ := by linarith
  dsimp only [ε₀] at habs_le
  linarith [abs_pos.mpr (sub_ne_zero.mpr hne)]

/-- Unconditional one-dimensional critical-set emptiness: on any open ball
$B_R(x_0) \subseteq \mathbb{R}^1$, every non-constant weak solution of
$\mathrm{div}(A \nabla u) = 0$ with uniformly elliptic continuous scalar coefficient $A_{00}$ has
empty critical set. -/
theorem ellipticCriticalSet_one_dim_eq_empty {lam R : ℝ}
    {A : EuclideanSpace ℝ (Fin 1) → Matrix (Fin 1) (Fin 1) ℝ}
    {u : EuclideanSpace ℝ (Fin 1) → ℝ} {x₀ : EuclideanSpace ℝ (Fin 1)}
    (hell : IsUniformlyEllipticMatrixField lam A (ball x₀ R))
    (hA_cont : ContinuousOn (fun x ↦ A x 0 0) (ball x₀ R))
    (hsol : IsWeakDivFormSolutionOn A u (ball x₀ R))
    (hnonconst : ∃ x ∈ ball x₀ R, ∃ y ∈ ball x₀ R, u x ≠ u y) :
    ellipticCriticalSet u (ball x₀ R) = ∅ := by
  obtain ⟨hlam_pos, _, _, hquad⟩ := isUniformlyEllipticMatrixField_iff.mp hell
  obtain ⟨_, hu_c1, hweak_u⟩ := isWeakDivFormSolutionOn_iff.mp hsol
  obtain ⟨x₁, hx₁, x₂, hx₂, hne12⟩ := hnonconst
  let e : ℝ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 1) :=
    { toFun := fun t ↦ t • EuclideanSpace.single 0 1, invFun := fun x ↦ x 0
      map_add' := fun s t ↦ add_smul s t _, map_smul' := fun _ _ ↦ by simp [mul_smul]
      left_inv := fun _ ↦ by simp, right_inv := fun x ↦ by ext i; fin_cases i; simp
      norm_map' := fun _ ↦ by simp [norm_smul] }
  have he_symm : ∀ x : EuclideanSpace ℝ (Fin 1), e.symm x = x 0 := fun _ ↦ rfl
  let c₀ : ℝ := x₀ 0
  have he_ball : e ⁻¹' ball x₀ R = Ioo (c₀ - R) (c₀ + R) := by
    ext t; have hdist : dist (e t) x₀ = |t - c₀| := by
      rw [← e.apply_symm_apply x₀, e.isometry.dist_eq, Real.dist_eq, he_symm]
    rw [mem_preimage, mem_ball, hdist, abs_lt, mem_Ioo]
    exact ⟨fun h ↦ ⟨by linarith, by linarith⟩, fun h ↦ ⟨by linarith, by linarith⟩⟩
  have he_image : e '' Ioo (c₀ - R) (c₀ + R) = ball x₀ R :=
    he_ball ▸ e.surjective.image_preimage (ball x₀ R)
  let F : EuclideanSpace ℝ (Fin 1) → ℝ :=
    fun x ↦ A x 0 0 * fderiv ℝ u x (EuclideanSpace.single 0 1)
  have hdu_cont : ContinuousOn (fun x ↦ fderiv ℝ u x (EuclideanSpace.single 0 1)) (ball x₀ R) := by
    rw [isOpen_ball.continuousOn_iff]
    intro x hx
    exact (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single (0 : Fin 1) 1)
      ).continuous.continuousAt.comp
      (((hu_c1.contDiffAt (isOpen_ball.mem_nhds hx)).fderiv_right (m := 0) le_rfl).continuousAt)
  have hF_cont : ContinuousOn (F ∘ e) (Ioo (c₀ - R) (c₀ + R)) :=
    (hA_cont.mul hdu_cont).comp e.continuous.continuousOn
      (fun _ ht ↦ by rw [← mem_preimage, he_ball]; exact ht)
  have hweak_1d : ∀ φ : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      tsupport φ ⊆ Ioo (c₀ - R) (c₀ + R) →
      ∫ t in Ioo (c₀ - R) (c₀ + R), (F ∘ e) t * deriv φ t = 0 := by
    intro φ hφ_cd hφ_cs hφ_sub
    let proj0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) 0
    let ψ : EuclideanSpace ℝ (Fin 1) → ℝ := φ ∘ proj0
    have hψ_cd : ContDiff ℝ (⊤ : ℕ∞) ψ := hφ_cd.comp proj0.contDiff
    let hhomeo : EuclideanSpace ℝ (Fin 1) ≃ₜ ℝ := e.symm.toHomeomorph
    have hψ_eq : ψ = φ ∘ hhomeo := by ext x; simp [ψ, proj0, hhomeo, he_symm]
    have hψ_cs : HasCompactSupport ψ := hψ_eq ▸ hφ_cs.comp_homeomorph hhomeo
    have hψ_sub : tsupport ψ ⊆ ball x₀ R := by
      have hpre : tsupport ψ ⊆ hhomeo ⁻¹' tsupport φ :=
        closure_minimal (fun x hx ↦ subset_tsupport φ (by rwa [hψ_eq] at hx))
          ((isClosed_tsupport φ).preimage hhomeo.continuous)
      intro x hx
      have hmem : e.symm x ∈ Ioo (c₀ - R) (c₀ + R) := hφ_sub (by simpa [hhomeo] using hpre hx)
      have hx_im : x ∈ e '' Ioo (c₀ - R) (c₀ + R) := ⟨e.symm x, hmem, e.apply_symm_apply x⟩
      rwa [he_image] at hx_im
    have hsol_ψ := hweak_u ψ hψ_cd hψ_cs hψ_sub
    have hsum1 : (fun x ↦ ∑ i : Fin 1, ∑ j : Fin 1, A x i j *
        (fderiv ℝ u x (EuclideanSpace.single j 1)) *
        (fderiv ℝ ψ x (EuclideanSpace.single i 1))) =
        fun x ↦ F x * deriv φ (x 0) := by
      ext x
      rw [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Finset.sum_singleton]
      have hdψ : HasFDerivAt ψ (deriv φ (x 0) • proj0) x :=
        ((hφ_cd.differentiable (by simp) (x 0)).hasDerivAt.comp_hasFDerivAt x proj0.hasFDerivAt)
      have heval : fderiv ℝ ψ x (EuclideanSpace.single 0 1) = deriv φ (x 0) := by
        simpa [proj0] using DFunLike.congr_fun hdψ.fderiv (EuclideanSpace.single (0 : Fin 1) 1)
      rw [heval]
    rw [hsum1] at hsol_ψ
    have hmeas_chg :=
      e.measurePreserving.setIntegral_preimage_emb e.toHomeomorph.measurableEmbedding
      (fun x ↦ F x * deriv φ (x 0)) (ball x₀ R)
    rw [he_ball] at hmeas_chg
    have hfeq : (fun t : ℝ ↦ F (e t) * deriv φ ((e t) 0)) = fun t ↦ (F ∘ e) t * deriv φ t := by
      ext t; rw [show (e t) 0 = t from e.symm_apply_apply t, Function.comp_apply]
    exact (hfeq ▸ hmeas_chg).trans hsol_ψ
  have hF_const := eqOn_of_integral_mul_deriv_eq_zero_Ioo hF_cont hweak_1d
  ext x
  simp only [mem_ellipticCriticalSet_iff, mem_empty_iff_false, iff_false, not_and]
  intro hx hfx0
  have hFx0 : F x = 0 := by simp [F, hfx0]
  have hdu_zero : ∀ z ∈ ball x₀ R, fderiv ℝ u z = 0 := fun z hz ↦ by
    have hz_t : e.symm z ∈ Ioo (c₀ - R) (c₀ + R) := by
      rw [← he_ball, mem_preimage, e.apply_symm_apply]; exact hz
    have hx_t : e.symm x ∈ Ioo (c₀ - R) (c₀ + R) := by
      rw [← he_ball, mem_preimage, e.apply_symm_apply]; exact hx
    have hFz : F z = 0 := by
      simpa [Function.comp_def, e.apply_symm_apply, hFx0] using
        hF_const (e.symm z) hz_t (e.symm x) hx_t
    have hA_pos : 0 < A z 0 0 := by
      have hq := (hquad z hz (EuclideanSpace.single 0 1)).1
      rw [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Finset.sum_singleton] at hq
      simp only [PiLp.norm_single, norm_one, one_pow, mul_one, PiLp.single_apply, ite_true] at hq
      exact lt_of_lt_of_le hlam_pos hq
    ext v; rw [show v = (v 0) • EuclideanSpace.single 0 1 by ext i; fin_cases i; simp,
      map_smul, (mul_eq_zero.mp hFz).resolve_left hA_pos.ne', smul_zero, zero_apply]
  have hdiff_on : DifferentiableOn ℝ u (ball x₀ R) :=
    fun z hz ↦ ((hu_c1.contDiffAt (isOpen_ball.mem_nhds hz)).differentiableAt
      one_ne_zero).differentiableWithinAt
  have hfwithin : ∀ z ∈ ball x₀ R, fderivWithin ℝ u (ball x₀ R) z = 0 := fun z hz ↦ by
    rw [fderivWithin_of_isOpen isOpen_ball hz, hdu_zero z hz]
  exact hne12 ((convex_ball x₀ R).is_const_of_fderivWithin_eq_zero hdiff_on hfwithin hx₁ hx₂)

/-- Unconditional one-dimensional Hausdorff measure bound: every non-constant weak solution of a
uniformly elliptic continuous-coefficient divergence-form equation on $B_R(x_0) \subseteq
\mathbb{R}^1$ satisfies $\mathcal{H}^{1 - 2}(\mathcal{C}(u, B_R(x_0)) \cap S) = 0$ for every
$S \subseteq \mathbb{R}^1$. -/
theorem hausdorffMeasure_ellipticCriticalSet_one_dim {lam R : ℝ}
    {A : EuclideanSpace ℝ (Fin 1) → Matrix (Fin 1) (Fin 1) ℝ}
    {u : EuclideanSpace ℝ (Fin 1) → ℝ} {x₀ : EuclideanSpace ℝ (Fin 1)}
    (S : Set (EuclideanSpace ℝ (Fin 1)))
    (hell : IsUniformlyEllipticMatrixField lam A (ball x₀ R))
    (hA_cont : ContinuousOn (fun x ↦ A x 0 0) (ball x₀ R))
    (hsol : IsWeakDivFormSolutionOn A u (ball x₀ R))
    (hnonconst : ∃ x ∈ ball x₀ R, ∃ y ∈ ball x₀ R, u x ≠ u y) :
    μH[(1 - 2 : ℝ)] (ellipticCriticalSet u (ball x₀ R) ∩ S) = 0 := by
  rw [ellipticCriticalSet_one_dim_eq_empty hell hA_cont hsol hnonconst, empty_inter, measure_empty]

end OneDimensionalCriticalSets

section SimonThreeDimExample

open Matrix Metric Set Finset
open scoped ContDiff

/-- Leon Simon's three-dimensional model function $u_g(x_0, x_1, x_2) = x_0 x_1 + g(x_2)^2$ on
$\mathbb{R}^3$ separating the critical set $\mathcal{C}(u_g)$ from the singular set
$\mathcal{S}(u_g)$. -/
def simonThreeDimExample (g : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  x 0 * x 1 + (g (x 2)) ^ 2

/-- Definitional equality for `simonThreeDimExample`. -/
theorem simonThreeDimExample_def (g : ℝ → ℝ) :
    simonThreeDimExample g = fun x : EuclideanSpace ℝ (Fin 3) ↦ x 0 * x 1 + (g (x 2)) ^ 2 := rfl

/-- Pointwise evaluation formula $u_g(x_0, x_1, x_2) = x_0 x_1 + g(x_2)^2$ for
`simonThreeDimExample`. -/
@[simp, grind =] theorem simonThreeDimExample_apply (g : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    simonThreeDimExample g x = x 0 * x 1 + (g (x 2)) ^ 2 := rfl

/-- Smoothness inheritance of `simonThreeDimExample g`: if $g \in C^n(\mathbb{R})$, then
$u_g \in C^n(\mathbb{R}^3)$. -/
theorem contDiff_simonThreeDimExample {n : ℕ∞ω} {g : ℝ → ℝ} (hg : ContDiff ℝ n g) :
    ContDiff ℝ n (simonThreeDimExample g) :=
  ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff.mul
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff).add
    ((hg.comp (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff).pow 2)

/-- Symmetric $3 \times 3$ matrix field $A_a(x)$ on $\mathbb{R}^3$ with unit diagonal,
$(0, 1)$ and $(1, 0)$ entries equal to $a(x_2)$, and remaining off-diagonal entries zero. -/
def simonEllipticMatrix (a : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin 3)) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    if i = j then 1 else if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then a (x 2) else 0

/-- Definitional equality for `simonEllipticMatrix`. -/
theorem simonEllipticMatrix_def (a : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    simonEllipticMatrix a x = Matrix.of fun i j ↦
      if i = j then 1 else if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then a (x 2) else 0 := rfl

/-- Entrywise evaluation formula for `simonEllipticMatrix`. -/
@[simp, grind =] theorem simonEllipticMatrix_apply (a : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin 3))
    (i j : Fin 3) : simonEllipticMatrix a x i j =
      if i = j then 1 else if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then a (x 2) else 0 := rfl

/-- Symmetry $A_a(x)^T = A_a(x)$ of `simonEllipticMatrix` at every $x \in \mathbb{R}^3$. -/
theorem simonEllipticMatrix_isSymm (a : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    (simonEllipticMatrix a x).IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Entrywise smoothness inheritance of `simonEllipticMatrix a`: if $a \in C^n(\mathbb{R})$,
then every entry $x \mapsto A_a(x)_{ij}$ belongs to $C^n(\mathbb{R}^3)$. -/
theorem contDiff_simonEllipticMatrix_entry {n : ℕ∞ω} {a : ℝ → ℝ} (ha : ContDiff ℝ n a)
    (i j : Fin 3) : ContDiff ℝ n (fun x ↦ simonEllipticMatrix a x i j) := by
  fin_cases i <;> fin_cases j <;> simp only [simonEllipticMatrix_apply] <;> norm_num
  all_goals first
    | exact contDiff_const
    | exact ha.comp (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff

private lemma hasFDerivAt_simonThreeDimExample {g : ℝ → ℝ} (hg : Differentiable ℝ g)
    (x : EuclideanSpace ℝ (Fin 3)) :
    HasFDerivAt (simonThreeDimExample g)
      ((x 1) • (EuclideanSpace.proj (𝕜 := ℝ) 0) + (x 0) • (EuclideanSpace.proj (𝕜 := ℝ) 1) +
        (2 * g (x 2) * deriv g (x 2)) • (EuclideanSpace.proj (𝕜 := ℝ) 2)) x := by
  have hp0 := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).hasFDerivAt (x := x)
  have hp1 := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).hasFDerivAt (x := x)
  have hp2 := (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).hasFDerivAt (x := x)
  have hmul : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ y 0 * y 1)
      ((x 1) • (EuclideanSpace.proj (𝕜 := ℝ) 0) + (x 0) • (EuclideanSpace.proj (𝕜 := ℝ) 1)) x := by
    rw [add_comm]; exact hp0.mul hp1
  have hgsq : HasDerivAt (fun t : ℝ ↦ (g t) ^ 2) (2 * g (x 2) * deriv g (x 2)) (x 2) :=
    (((hg (x 2)).hasDerivAt.mul (hg (x 2)).hasDerivAt).congr_deriv (by ring)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun t ↦ sq (g t))
  have hcomp : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ (g (y 2)) ^ 2)
      ((2 * g (x 2) * deriv g (x 2)) • (EuclideanSpace.proj (𝕜 := ℝ) 2)) x :=
    (HasDerivAt.comp_hasFDerivAt x hgsq hp2).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ rfl)
  exact (hmul.add hcomp).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)

/-- Exact critical-set formula for `simonThreeDimExample g` when $g : \mathbb{R} \to \mathbb{R}$
is differentiable: $\mathcal{C}(u_g, \mathbb{R}^3) = \{x \in \mathbb{R}^3 : x_0 = 0, \, x_1 = 0,
\, g(x_2) g'(x_2) = 0\}$. -/
theorem ellipticCriticalSet_simonThreeDimExample {g : ℝ → ℝ} (hg : Differentiable ℝ g) :
    ellipticCriticalSet (simonThreeDimExample g) univ =
      {x : EuclideanSpace ℝ (Fin 3) | x 0 = 0 ∧ x 1 = 0 ∧ g (x 2) * deriv g (x 2) = 0} := by
  ext x
  rw [mem_ellipticCriticalSet_iff, (hasFDerivAt_simonThreeDimExample hg x).fderiv]
  simp only [mem_univ, true_and, Set.mem_ofPred_eq]
  constructor
  · intro h0
    have he0 : x 1 = 0 := by simpa using DFunLike.congr_fun h0 (EuclideanSpace.single 0 (1 : ℝ))
    have he1 : x 0 = 0 := by simpa using DFunLike.congr_fun h0 (EuclideanSpace.single 1 (1 : ℝ))
    have he2 : 2 * (g (x 2) * deriv g (x 2)) = 0 := by
      simpa [mul_assoc] using DFunLike.congr_fun h0 (EuclideanSpace.single 2 (1 : ℝ))
    exact ⟨he1, he0, by linarith⟩
  · rintro ⟨hx0, hx1, hprod⟩
    ext v
    have h2 : 2 * g (x 2) * deriv g (x 2) = 0 := by linarith
    simp [hx0, hx1, h2]

/-- Exact singular-set formula for `simonThreeDimExample g` when $g : \mathbb{R} \to \mathbb{R}$
is differentiable: $\mathcal{S}(u_g, \mathbb{R}^3) = \{x \in \mathbb{R}^3 : x_0 = 0, \, x_1 = 0,
\, g(x_2) = 0\}$. -/
theorem ellipticSingularSet_simonThreeDimExample {g : ℝ → ℝ} (hg : Differentiable ℝ g) :
    ellipticSingularSet (simonThreeDimExample g) univ =
      {x : EuclideanSpace ℝ (Fin 3) | x 0 = 0 ∧ x 1 = 0 ∧ g (x 2) = 0} := by
  ext x
  have hcrit : fderiv ℝ (simonThreeDimExample g) x = 0 ↔
      x 0 = 0 ∧ x 1 = 0 ∧ g (x 2) * deriv g (x 2) = 0 := by
    simpa [mem_ellipticCriticalSet_iff] using
      Set.ext_iff.mp (ellipticCriticalSet_simonThreeDimExample hg) x
  rw [mem_ellipticSingularSet_iff, hcrit]
  simp only [mem_univ, true_and, simonThreeDimExample_apply, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hu, hx0, hx1, _⟩
    rw [hx0, hx1, zero_mul, zero_add, sq_eq_zero_iff] at hu; exact ⟨hx0, hx1, hu⟩
  · rintro ⟨hx0, hx1, hgx⟩
    exact ⟨by simp [hx0, hx1, hgx], hx0, hx1, by simp [hgx]⟩

/-- Uniform $(\frac{1}{2}, 2)$-ellipticity of `simonEllipticMatrix a` on $\mathbb{R}^3$ whenever
$|a(t)| \le \frac{1}{2}$ for all $t \in \mathbb{R}$. -/
theorem isUniformlyEllipticMatrixField_simonEllipticMatrix {a : ℝ → ℝ}
    (ha : ∀ t : ℝ, |a t| ≤ 1 / 2) :
    IsUniformlyEllipticMatrixField (1 / 2) (simonEllipticMatrix a) univ := by
  rw [isUniformlyEllipticMatrixField_iff]
  refine ⟨by norm_num, by norm_num, fun x _ ↦ simonEllipticMatrix_isSymm a x, fun x _ ξ ↦ ?_⟩
  have hnorm : ‖ξ‖ ^ 2 = ξ 0 ^ 2 + ξ 1 ^ 2 + ξ 2 ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    simp [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs, add_assoc]
  have hsum : (∑ i : Fin 3, ∑ j : Fin 3, simonEllipticMatrix a x i j * ξ i * ξ j) =
      ξ 0 ^ 2 + ξ 1 ^ 2 + ξ 2 ^ 2 + 2 * a (x 2) * ξ 0 * ξ 1 := by
    simp only [Fin.sum_univ_three, simonEllipticMatrix_apply]
    norm_num
    ring
  obtain ⟨ha_lo, ha_hi⟩ := abs_le.mp (ha (x 2))
  rw [hsum, hnorm]
  constructor
  · nlinarith [sq_nonneg (ξ 0 - ξ 1), sq_nonneg (ξ 0 + ξ 1), sq_nonneg (ξ 2)]
  · nlinarith [sq_nonneg (ξ 0 - ξ 1), sq_nonneg (ξ 0 + ξ 1), sq_nonneg (ξ 2)]

/-- Entrywise $(1, L)$-Lipschitz bound for `simonEllipticMatrix a` on $\mathbb{R}^3$ whenever
$a : \mathbb{R} \to \mathbb{R}$ is $L$-Lipschitz ($L \ge 0$). -/
theorem hasHolderMatrixBound_simonEllipticMatrix {a : ℝ → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (ha : ∀ s t : ℝ, |a s - a t| ≤ L * |s - t|) :
    HasHolderMatrixBound 1 L (simonEllipticMatrix a) univ := by
  rw [hasHolderMatrixBound_iff]
  refine ⟨zero_lt_one, le_rfl, hL, fun x _ y _ i j ↦ ?_⟩
  rw [Real.rpow_one]
  have hcoord : |x 2 - y 2| ≤ dist x y := by
    rw [dist_eq_norm, ← Real.norm_eq_abs]
    simpa using PiLp.norm_apply_le (x - y) 2
  have hbound : |a (x 2) - a (y 2)| ≤ L * dist x y :=
    (ha (x 2) (y 2)).trans (mul_le_mul_of_nonneg_left hcoord hL)
  fin_cases i <;> fin_cases j <;> simp only [simonEllipticMatrix_apply] <;> norm_num
  all_goals first | exact mul_nonneg hL dist_nonneg | exact hbound

/-- Weak divergence-form solution theorem for Simon's three-dimensional model: if
$g \in C^2(\mathbb{R})$, $a \in C^1(\mathbb{R})$, and $2 a(t) + (g^2)''(t) = 0$ for all
$t \in \mathbb{R}$, then $u_g$ satisfies `IsWeakDivFormSolutionOn (simonEllipticMatrix a) u_g U`
on every open subset $U \subseteq \mathbb{R}^3$. -/
theorem isWeakDivFormSolutionOn_simonThreeDimExample {g a : ℝ → ℝ}
    {U : Set (EuclideanSpace ℝ (Fin 3))} (hg : ContDiff ℝ 2 g) (ha : ContDiff ℝ 1 a)
    (hode : ∀ t : ℝ, 2 * a t + deriv (deriv (fun s ↦ (g s) ^ 2)) t = 0) (hU : IsOpen U) :
    IsWeakDivFormSolutionOn (simonEllipticMatrix a) (simonThreeDimExample g) U := by
  refine isWeakDivFormSolutionOn_of_fderiv_flux_eq_zero hU
    (contDiff_simonThreeDimExample hg).contDiffOn
    (fun i j ↦ (contDiff_simonEllipticMatrix_entry ha i j).contDiffOn) fun x _ ↦ ?_
  have hg_diff : Differentiable ℝ g :=
    (hg.of_le (by norm_num : (1 : ℕ∞ω) ≤ 2)).differentiable one_ne_zero
  have hgsq_d2 : Differentiable ℝ (deriv (fun s : ℝ ↦ (g s) ^ 2)) := by
    have hcd1 : ContDiff ℝ 1 (deriv (fun s : ℝ ↦ (g s) ^ 2)) := by
      simpa using (hg.pow 2).iterate_deriv' 1 1
    exact hcd1.differentiable one_ne_zero
  have hdu0 (y : EuclideanSpace ℝ (Fin 3)) :
      fderiv ℝ (simonThreeDimExample g) y (EuclideanSpace.single 0 1) = y 1 := by
    simpa using DFunLike.congr_fun (hasFDerivAt_simonThreeDimExample hg_diff y).fderiv
      (EuclideanSpace.single 0 (1 : ℝ))
  have hdu1 (y : EuclideanSpace ℝ (Fin 3)) :
      fderiv ℝ (simonThreeDimExample g) y (EuclideanSpace.single 1 1) = y 0 := by
    simpa using DFunLike.congr_fun (hasFDerivAt_simonThreeDimExample hg_diff y).fderiv
      (EuclideanSpace.single 1 (1 : ℝ))
  have hdu2 (y : EuclideanSpace ℝ (Fin 3)) :
      fderiv ℝ (simonThreeDimExample g) y (EuclideanSpace.single 2 1) =
        deriv (fun s ↦ (g s) ^ 2) (y 2) := by
    have hgsq : HasDerivAt (fun s : ℝ ↦ (g s) ^ 2) (2 * g (y 2) * deriv g (y 2)) (y 2) :=
      (((hg_diff (y 2)).hasDerivAt.mul (hg_diff (y 2)).hasDerivAt).congr_deriv
        (by ring)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ sq (g s))
    rw [hgsq.deriv]
    simpa using DFunLike.congr_fun (hasFDerivAt_simonThreeDimExample hg_diff y).fderiv
      (EuclideanSpace.single 2 (1 : ℝ))
  have hflux0 : (fun y ↦ ∑ j : Fin 3, simonEllipticMatrix a y 0 j *
      fderiv ℝ (simonThreeDimExample g) y (EuclideanSpace.single j 1)) =
      fun y ↦ y 1 + a (y 2) * y 0 := funext fun y ↦ by simp [Fin.sum_univ_three, hdu0, hdu1]
  have hflux1 : (fun y ↦ ∑ j : Fin 3, simonEllipticMatrix a y 1 j *
      fderiv ℝ (simonThreeDimExample g) y (EuclideanSpace.single j 1)) =
      fun y ↦ a (y 2) * y 1 + y 0 := funext fun y ↦ by simp [Fin.sum_univ_three, hdu0, hdu1]
  have hflux2 : (fun y ↦ ∑ j : Fin 3, simonEllipticMatrix a y 2 j *
      fderiv ℝ (simonThreeDimExample g) y (EuclideanSpace.single j 1)) =
      fun y ↦ deriv (fun s ↦ (g s) ^ 2) (y 2) := funext fun y ↦ by simp [hdu2]
  have ha_diff : Differentiable ℝ a := ha.differentiable one_ne_zero
  have h0 := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).hasFDerivAt (x := x)
  have h1 := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).hasFDerivAt (x := x)
  have h2 := (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).hasFDerivAt (x := x)
  have ha2 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ a (y 2))
      (deriv a (x 2) • EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)) x :=
    ((ha_diff (x 2)).hasDerivAt.comp_hasFDerivAt x h2).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ rfl)
  have hdf0 : fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 3) ↦ y 1 + a (y 2) * y 0) x
      (EuclideanSpace.single 0 1) = a (x 2) := by
    have htot : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ y 1 + a (y 2) * y 0) _ x :=
      (h1.add (ha2.mul h0)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)
    simpa using DFunLike.congr_fun htot.fderiv (EuclideanSpace.single 0 (1 : ℝ))
  have hdf1 : fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 3) ↦ a (y 2) * y 1 + y 0) x
      (EuclideanSpace.single 1 1) = a (x 2) := by
    have htot : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ a (y 2) * y 1 + y 0) _ x :=
      ((ha2.mul h1).add h0).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)
    simpa using DFunLike.congr_fun htot.fderiv (EuclideanSpace.single 1 (1 : ℝ))
  have hdf2 : fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 3) ↦ deriv (fun s ↦ (g s) ^ 2) (y 2)) x
      (EuclideanSpace.single 2 1) = deriv (deriv (fun s ↦ (g s) ^ 2)) (x 2) := by
    have htot : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ deriv (fun s ↦ (g s) ^ 2) (y 2))
        (deriv (deriv (fun s ↦ (g s) ^ 2)) (x 2) • EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)) x :=
      ((hgsq_d2 (x 2)).hasDerivAt.comp_hasFDerivAt x h2).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun _ ↦ rfl)
    simpa using DFunLike.congr_fun htot.fderiv (EuclideanSpace.single 2 (1 : ℝ))
  rw [Fin.sum_univ_three, hflux0, hflux1, hflux2, hdf0, hdf1, hdf2]
  linarith [hode (x 2)]

/-- Smooth positive oscillating wave $g(t) = 1 + \frac{1}{16} \sin t$ in Leon Simon's
three-dimensional example. -/
noncomputable def simonOscillatingWave (t : ℝ) : ℝ := 1 + (1 / 16 : ℝ) * Real.sin t

/-- Definitional equality for `simonOscillatingWave`. -/
theorem simonOscillatingWave_def :
    simonOscillatingWave = fun t ↦ 1 + (1 / 16 : ℝ) * Real.sin t := rfl

/-- Pointwise evaluation formula $g(t) = 1 + \frac{1}{16} \sin t$ for `simonOscillatingWave`. -/
@[simp, grind =] theorem simonOscillatingWave_apply (t : ℝ) :
    simonOscillatingWave t = 1 + (1 / 16 : ℝ) * Real.sin t := rfl

/-- Smoothness $g \in C^\infty(\mathbb{R})$ of `simonOscillatingWave`. -/
theorem contDiff_simonOscillatingWave : ContDiff ℝ ∞ simonOscillatingWave :=
  contDiff_const.add (contDiff_const.mul Real.contDiff_sin)

/-- Smoothness $u_g \in C^\infty(\mathbb{R}^3)$ of Leon Simon's three-dimensional solution
`simonThreeDimExample simonOscillatingWave`. -/
theorem contDiff_simonThreeDimExample_simonOscillatingWave :
    ContDiff ℝ ∞ (simonThreeDimExample simonOscillatingWave) :=
  contDiff_simonThreeDimExample contDiff_simonOscillatingWave

private lemma hasDerivAt_simonOscillatingWave (t : ℝ) :
    HasDerivAt simonOscillatingWave ((1 / 16 : ℝ) * Real.cos t) t :=
  (((hasDerivAt_const t (1 : ℝ)).add
    ((Real.hasDerivAt_sin t).const_mul (1 / 16 : ℝ))).congr_deriv
    (by ring)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)

/-- Companion off-diagonal coefficient
$a(t) = \frac{1}{16} \sin t - \frac{1}{256} (\cos^2 t - \sin^2 t)$ satisfying
$2 a(t) + (g^2)''(t) = 0$ for $g =$ `simonOscillatingWave`. -/
noncomputable def simonOscillatingCoeff (t : ℝ) : ℝ :=
  (1 / 16 : ℝ) * Real.sin t - (1 / 256 : ℝ) * ((Real.cos t) ^ 2 - (Real.sin t) ^ 2)

/-- Definitional equality for `simonOscillatingCoeff`. -/
theorem simonOscillatingCoeff_def :
    simonOscillatingCoeff =
      fun t ↦ (1 / 16 : ℝ) * Real.sin t - (1 / 256 : ℝ) * ((Real.cos t) ^ 2 - (Real.sin t) ^ 2) :=
  rfl

/-- Pointwise evaluation formula for `simonOscillatingCoeff`. -/
@[simp, grind =] theorem simonOscillatingCoeff_apply (t : ℝ) :
    simonOscillatingCoeff t =
      (1 / 16 : ℝ) * Real.sin t - (1 / 256 : ℝ) * ((Real.cos t) ^ 2 - (Real.sin t) ^ 2) := rfl

/-- Smoothness $a \in C^\infty(\mathbb{R})$ of `simonOscillatingCoeff`. -/
theorem contDiff_simonOscillatingCoeff : ContDiff ℝ ∞ simonOscillatingCoeff :=
  (contDiff_const.mul Real.contDiff_sin).sub
    (contDiff_const.mul ((Real.contDiff_cos.pow 2).sub (Real.contDiff_sin.pow 2)))

/-- Entrywise smoothness $A_a(x)_{ij} \in C^\infty(\mathbb{R}^3)$ of Leon Simon's
three-dimensional elliptic matrix `simonEllipticMatrix simonOscillatingCoeff`. -/
theorem contDiff_simonEllipticMatrix_simonOscillatingCoeff_entry (i j : Fin 3) :
    ContDiff ℝ ∞ (fun x ↦ simonEllipticMatrix simonOscillatingCoeff x i j) :=
  contDiff_simonEllipticMatrix_entry contDiff_simonOscillatingCoeff i j

private lemma hasDerivAt_simonOscillatingCoeff (t : ℝ) :
    HasDerivAt simonOscillatingCoeff
      ((1 / 16 : ℝ) * Real.cos t + (1 / 64 : ℝ) * Real.sin t * Real.cos t) t := by
  have h1 := (Real.hasDerivAt_sin t).const_mul (1 / 16 : ℝ)
  have hc2 : HasDerivAt (fun s : ℝ ↦ (Real.cos s) ^ 2) (-2 * Real.sin t * Real.cos t) t :=
    (((Real.hasDerivAt_cos t).mul (Real.hasDerivAt_cos t)).congr_deriv
      (by ring)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ sq (Real.cos s))
  have hs2 : HasDerivAt (fun s : ℝ ↦ (Real.sin s) ^ 2) (2 * Real.sin t * Real.cos t) t :=
    (((Real.hasDerivAt_sin t).mul (Real.hasDerivAt_sin t)).congr_deriv
      (by ring)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ sq (Real.sin s))
  exact ((h1.sub ((hc2.sub hs2).const_mul (1 / 256 : ℝ))).congr_deriv
    (by ring)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)

/-- Uniform $(\frac{1}{2}, 2)$-ellipticity of `simonEllipticMatrix simonOscillatingCoeff` on
$\mathbb{R}^3$. -/
theorem isUniformlyEllipticMatrixField_simonOscillatingCoeff :
    IsUniformlyEllipticMatrixField (1 / 2) (simonEllipticMatrix simonOscillatingCoeff) univ := by
  refine isUniformlyEllipticMatrixField_simonEllipticMatrix fun t ↦ ?_
  rw [simonOscillatingCoeff_apply]
  obtain ⟨hs1, hs2⟩ := abs_le.mp (Real.abs_sin_le_one t)
  obtain ⟨hc1, hc2⟩ := abs_le.mp (Real.abs_cos_le_one t)
  rw [abs_le]
  constructor <;> nlinarith [sq_nonneg (Real.sin t), sq_nonneg (Real.cos t)]

/-- Entrywise $(1, 1)$-Lipschitz bound of `simonEllipticMatrix simonOscillatingCoeff` on
$\mathbb{R}^3$. -/
theorem hasHolderMatrixBound_simonOscillatingCoeff :
    HasHolderMatrixBound 1 1 (simonEllipticMatrix simonOscillatingCoeff) univ := by
  refine hasHolderMatrixBound_simonEllipticMatrix zero_le_one fun s t ↦ ?_
  have hdiff : ∀ r ∈ (univ : Set ℝ), DifferentiableAt ℝ simonOscillatingCoeff r := fun r _ ↦
    (hasDerivAt_simonOscillatingCoeff r).differentiableAt
  have hbound : ∀ r ∈ (univ : Set ℝ), ‖deriv simonOscillatingCoeff r‖ ≤ 1 := fun r _ ↦ by
    rw [(hasDerivAt_simonOscillatingCoeff r).deriv, Real.norm_eq_abs]
    have hs := abs_le.mp (Real.abs_sin_le_one r)
    have hc := abs_le.mp (Real.abs_cos_le_one r)
    rw [abs_le]
    constructor <;> nlinarith
  simpa [Real.norm_eq_abs] using
    convex_univ.norm_image_sub_le_of_norm_deriv_le hdiff hbound (mem_univ t) (mem_univ s)

/-- `simonThreeDimExample simonOscillatingWave` is a weak solution of
$\mathrm{div}(A_a \nabla u_g) = 0$ with $A_a =$ `simonEllipticMatrix simonOscillatingCoeff`
on every open subset $U \subseteq \mathbb{R}^3$. -/
theorem isWeakDivFormSolutionOn_simonOscillatingWave {U : Set (EuclideanSpace ℝ (Fin 3))}
    (hU : IsOpen U) : IsWeakDivFormSolutionOn (simonEllipticMatrix simonOscillatingCoeff)
      (simonThreeDimExample simonOscillatingWave) U := by
  refine isWeakDivFormSolutionOn_simonThreeDimExample
    (contDiff_simonOscillatingWave.of_le (by simp))
    (contDiff_simonOscillatingCoeff.of_le (by simp)) (fun t ↦ ?_) hU
  have hd1 : deriv (fun s : ℝ ↦ (simonOscillatingWave s) ^ 2) =
      fun s ↦ (1 / 8 : ℝ) * Real.cos s + (1 / 128 : ℝ) * (Real.sin s * Real.cos s) := by
    ext s
    have hg1 := hasDerivAt_simonOscillatingWave s
    have hgsq : HasDerivAt (fun r : ℝ ↦ (simonOscillatingWave r) ^ 2)
        ((1 / 8 : ℝ) * Real.cos s + (1 / 128 : ℝ) * (Real.sin s * Real.cos s)) s :=
      ((hg1.mul hg1).congr_deriv (by rw [simonOscillatingWave_apply]; ring)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun r ↦ sq (simonOscillatingWave r))
    exact hgsq.deriv
  have hd2 : HasDerivAt (fun s : ℝ ↦ (1 / 8 : ℝ) * Real.cos s +
      (1 / 128 : ℝ) * (Real.sin s * Real.cos s))
      (-(1 / 8 : ℝ) * Real.sin t +
        (1 / 128 : ℝ) * ((Real.cos t) ^ 2 - (Real.sin t) ^ 2)) t :=
    ((((Real.hasDerivAt_cos t).const_mul (1 / 8 : ℝ)).add
      (((Real.hasDerivAt_sin t).mul (Real.hasDerivAt_cos t)).const_mul
        (1 / 128 : ℝ))).congr_deriv (by ring)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ rfl)
  rw [hd1, hd2.deriv, simonOscillatingCoeff_apply]
  ring

/-- Non-constancy of `simonThreeDimExample simonOscillatingWave` on the open ball
$B_4(0) \subseteq \mathbb{R}^3$. -/
theorem exists_ne_on_ball_simonOscillatingWave :
    ∃ x ∈ ball (0 : EuclideanSpace ℝ (Fin 3)) 4,
      ∃ y ∈ ball (0 : EuclideanSpace ℝ (Fin 3)) 4,
        simonThreeDimExample simonOscillatingWave x ≠
          simonThreeDimExample simonOscillatingWave y := by
  let y : EuclideanSpace ℝ (Fin 3) :=
    EuclideanSpace.single 0 (1 : ℝ) + EuclideanSpace.single 1 (1 : ℝ)
  have hy_mem : y ∈ ball (0 : EuclideanSpace ℝ (Fin 3)) 4 := by
    have hsq : ‖y‖ ^ 2 = 2 := by rw [PiLp.norm_sq_eq_of_L2]; simp [y, Fin.sum_univ_three]; norm_num
    rw [mem_ball_zero_iff]; nlinarith [norm_nonneg y]
  refine ⟨0, mem_ball_self (by norm_num), y, hy_mem, ?_⟩
  simp [y, simonThreeDimExample_apply, simonOscillatingWave_apply]

/-- The singular set of `simonThreeDimExample simonOscillatingWave` on $\mathbb{R}^3$ is empty. -/
@[simp] theorem ellipticSingularSet_simonOscillatingWave :
    ellipticSingularSet (simonThreeDimExample simonOscillatingWave) univ = ∅ := by
  rw [ellipticSingularSet_simonThreeDimExample
    (contDiff_simonOscillatingWave.differentiable (by simp))]
  ext x; simp only [Set.mem_ofPred_eq, mem_empty_iff_false, iff_false]
  rintro ⟨_, _, hgx⟩
  have hsin : -1 ≤ Real.sin (x 2) := Real.neg_one_le_sin (x 2)
  rw [simonOscillatingWave_apply] at hgx; linarith

/-- The critical set of `simonThreeDimExample simonOscillatingWave` on $\mathbb{R}^3$ is
infinite. -/
theorem infinite_ellipticCriticalSet_simonOscillatingWave :
    (ellipticCriticalSet (simonThreeDimExample simonOscillatingWave) univ).Infinite := by
  rw [ellipticCriticalSet_simonThreeDimExample
    (contDiff_simonOscillatingWave.differentiable (by simp))]
  let ι : ℤ → EuclideanSpace ℝ (Fin 3) :=
    fun k ↦ (Real.pi / 2 + (k : ℝ) * (2 * Real.pi)) • EuclideanSpace.single 2 (1 : ℝ)
  have hinj : Function.Injective ι := fun k₁ k₂ h ↦ by
    have h2 := congrArg (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 2) h
    simp only [ι, PiLp.smul_apply, PiLp.single_apply, ite_true, smul_eq_mul, mul_one,
      add_right_inj] at h2
    exact Int.cast_injective (mul_right_cancel₀ (mul_ne_zero two_ne_zero Real.pi_ne_zero) h2)
  refine Set.infinite_of_injective_forall_mem hinj fun k ↦ ?_
  let z : ℝ := Real.pi / 2 + (k : ℝ) * (2 * Real.pi)
  have hd : deriv simonOscillatingWave z = 0 := by
    rw [(hasDerivAt_simonOscillatingWave z).deriv, Real.cos_add_int_mul_two_pi,
      Real.cos_pi_div_two, mul_zero]
  refine ⟨by simp [ι], by simp [ι], ?_⟩
  have hx2 : (ι k) 2 = z := by simp [ι, z]
  rw [hx2, hd, mul_zero]

/-- Nonemptiness of $\mathcal{C}(u_g, B_4(0)) \cap B_2(0)$ for
$u_g =$ `simonThreeDimExample simonOscillatingWave`, witnessed by $(0, 0, \pi / 2)$. -/
theorem nonempty_ellipticCriticalSet_simonOscillatingWave_inter_ball :
    (ellipticCriticalSet (simonThreeDimExample simonOscillatingWave)
      (ball (0 : EuclideanSpace ℝ (Fin 3)) 4) ∩
      ball (0 : EuclideanSpace ℝ (Fin 3)) 2).Nonempty := by
  let x : EuclideanSpace ℝ (Fin 3) := (Real.pi / 2) • EuclideanSpace.single 2 (1 : ℝ)
  have hx2 : x ∈ ball (0 : EuclideanSpace ℝ (Fin 3)) 2 := by
    rw [mem_ball_zero_iff, norm_smul, PiLp.norm_single, norm_one, mul_one, Real.norm_eq_abs,
      abs_of_pos (half_pos Real.pi_pos)]
    linarith [Real.pi_lt_four]
  have hx_crit : x ∈ ellipticCriticalSet (simonThreeDimExample simonOscillatingWave) univ := by
    rw [ellipticCriticalSet_simonThreeDimExample
      (contDiff_simonOscillatingWave.differentiable (by simp))]
    have hd : deriv simonOscillatingWave (Real.pi / 2) = 0 := by
      rw [(hasDerivAt_simonOscillatingWave (Real.pi / 2)).deriv, Real.cos_pi_div_two, mul_zero]
    have hx2_coord : x 2 = Real.pi / 2 := by simp [x]
    exact ⟨by simp [x], by simp [x], by rw [hx2_coord, hd, mul_zero]⟩
  rw [mem_ellipticCriticalSet_iff] at hx_crit
  exact ⟨x, ⟨mem_ellipticCriticalSet_iff.mpr
    ⟨ball_subset_ball (by norm_num) hx2, hx_crit.2⟩, hx2⟩⟩

/-- Strict separation of critical and singular sets on $\mathbb{R}^3$:
$\mathcal{C}(u_g, \mathbb{R}^3) \setminus \mathcal{S}(u_g, \mathbb{R}^3)$ is nonempty for
$u_g =$ `simonThreeDimExample simonOscillatingWave`. -/
theorem nonempty_diff_critical_singular_simonOscillatingWave :
    (ellipticCriticalSet (simonThreeDimExample simonOscillatingWave) univ \
      ellipticSingularSet (simonThreeDimExample simonOscillatingWave) univ).Nonempty := by
  rw [ellipticSingularSet_simonOscillatingWave, Set.sdiff_empty]
  exact infinite_ellipticCriticalSet_simonOscillatingWave.nonempty

end SimonThreeDimExample
