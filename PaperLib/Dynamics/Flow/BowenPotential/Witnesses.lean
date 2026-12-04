module

public import PaperLib.Dynamics.Flow.BowenPotential.Pinching
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Group.Integral

/-!
# `[Nontrivial]` Witnesses for Hyperbolic Orbit Pinching and Continuous-Time Bowen Potentials

This module constructs positive and negative `[Nontrivial]` witnesses for two-sided hyperbolic
Bowen-ball orbit pinching, continuous-time Bowen potentials, and real-exponent Hölder continuity on
$\mathbb{R} \times \mathbb{R}$, $\mathbb{R}$, and `UnitAddCircle`.

## Main declarations

* `Dynamics.linearSaddleFlow`, `Dynamics.hasHyperbolicOrbitPinchingOn_linearSaddleFlow`,
  `Dynamics.exists_nontrivial_hasHyperbolicOrbitPinchingOn`: planar hyperbolic saddle flow
  witnessing two-sided hyperbolic Bowen-ball orbit pinching.
* `Dynamics.not_hasHyperbolicOrbitPinchingOn_add`,
  `Dynamics.exists_nontrivial_not_hasHyperbolicOrbitPinchingOn`,
  `Dynamics.not_hasFlowBowenPropOn_add_id`, `Dynamics.not_isFlowBowenPotentialOn_add_id`,
  `Dynamics.exists_nontrivial_not_isFlowBowenPotentialOn`: real-translation negative witnesses.
* `Dynamics.isRealHolderOn_id_univ`, `Dynamics.exists_nontrivial_isRealHolderOn`,
  `Dynamics.not_isRealHolderOn_indicator_Ici`, `Dynamics.exists_nontrivial_not_isRealHolderOn`:
  positive and negative witnesses for `Dynamics.IsRealHolderOn`.
* `Dynamics.unitCircleRotFlow`, `Dynamics.flowBowenDist_unitCircleRotFlow`,
  `Dynamics.flowBowenBall_unitCircleRotFlow`,
  `Dynamics.abs_flowBirkhoffIntegral_unitCircleRotFlow_sub_le`,
  `Dynamics.hasFlowBowenPropOn_unitCircleRotFlow_of_continuous`,
  `Dynamics.isFlowBowenPotentialOn_unitCircleRotFlow_of_continuous`,
  `Dynamics.exists_nontrivial_isFlowBowenPotentialOn`: unit-circle rotation flow and continuous
  Bowen-potential witnesses on `UnitAddCircle`.
-/

@[expose] public section

open MeasureTheory Set

namespace Dynamics

section Witnesses

/-- Planar linear hyperbolic saddle flow $(t, (x, y)) \mapsto (e^{-t} x, e^t y)$ on
$\mathbb{R} \times \mathbb{R}$. -/
noncomputable def linearSaddleFlow : Flow ℝ (ℝ × ℝ) where
  toFun t p := (Real.exp (-t) * p.1, Real.exp t * p.2)
  cont' :=
    ((Real.continuous_exp.comp continuous_fst.neg).mul continuous_snd.fst).prodMk
      ((Real.continuous_exp.comp continuous_fst).mul continuous_snd.snd)
  map_add' s t p := by
    ext <;> dsimp only
    · rw [neg_add, Real.exp_add, mul_assoc]
    · rw [Real.exp_add, mul_assoc]
  map_zero' p := by ext <;> simp

/-- Definitional equality for `Dynamics.linearSaddleFlow`. -/
lemma linearSaddleFlow_def :
    (linearSaddleFlow : ℝ → ℝ × ℝ → ℝ × ℝ) =
      fun t p ↦ (Real.exp (-t) * p.1, Real.exp t * p.2) := rfl

/-- Pointwise evaluation of `Dynamics.linearSaddleFlow`. -/
@[simp, grind =]
lemma linearSaddleFlow_apply (t : ℝ) (p : ℝ × ℝ) :
    linearSaddleFlow t p = (Real.exp (-t) * p.1, Real.exp t * p.2) := rfl

/-- Positive `[Nontrivial]` witness for `Dynamics.HasHyperbolicOrbitPinchingOn`: the planar saddle
flow `Dynamics.linearSaddleFlow` on $\mathbb{R} \times \mathbb{R}$ satisfies two-sided hyperbolic
Bowen-ball orbit pinching on `Set.univ` at every scale $\varepsilon > 0$ with $L = \varepsilon$ and
$\lambda = 1$. -/
theorem hasHyperbolicOrbitPinchingOn_linearSaddleFlow {ε : ℝ} (hε : 0 < ε) :
    HasHyperbolicOrbitPinchingOn linearSaddleFlow (univ : Set (ℝ × ℝ)) ε ε 1 := by
  rw [hasHyperbolicOrbitPinchingOn_iff]
  refine ⟨hε, hε.le, zero_lt_one, fun T hT v _ w _ hd t _ ↦ ?_⟩
  have h0_mem : (0 : ℝ) ∈ Icc 0 (max T 0) := ⟨le_rfl, le_max_right T 0⟩
  have hT_mem : T ∈ Icc 0 (max T 0) := ⟨hT, le_max_left T 0⟩
  have hd0 : dist v.1 w.1 ≤ ε := by
    have h0 := (dist_le_flowBowenDist linearSaddleFlow h0_mem v w).trans_lt hd
    rw [Prod.dist_eq] at h0; simpa using (le_max_left _ _).trans h0.le
  have hdT : dist (Real.exp T * v.2) (Real.exp T * w.2) ≤ ε := by
    have h1 := (dist_le_flowBowenDist linearSaddleFlow hT_mem v w).trans_lt hd
    rw [Prod.dist_eq] at h1; simpa using (le_max_right _ _).trans h1.le
  rw [Prod.dist_eq, linearSaddleFlow_apply, linearSaddleFlow_apply]
  refine max_le ?_ ?_
  · rw [Real.dist_eq, ← mul_sub, abs_mul, abs_of_pos (Real.exp_pos (-t)), ← Real.dist_eq]
    calc Real.exp (-t) * dist v.1 w.1 ≤ Real.exp (-t) * ε :=
          mul_le_mul_of_nonneg_left hd0 (Real.exp_nonneg _)
      _ = ε * Real.exp (-1 * t) := by ring_nf
      _ ≤ ε * max (Real.exp (-1 * t)) (Real.exp (-1 * (T - t))) :=
          mul_le_mul_of_nonneg_left (le_max_left _ _) hε.le
  · have hfactor : Real.exp t * v.2 - Real.exp t * w.2 =
        Real.exp (-(T - t)) * (Real.exp T * v.2 - Real.exp T * w.2) := by
      have hexp : Real.exp (-(T - t)) * Real.exp T = Real.exp t := by
        rw [← Real.exp_add]; congr 1; ring
      calc Real.exp t * v.2 - Real.exp t * w.2
          = (Real.exp (-(T - t)) * Real.exp T) * (v.2 - w.2) := by rw [hexp]; ring
        _ = Real.exp (-(T - t)) * (Real.exp T * v.2 - Real.exp T * w.2) := by ring
    rw [Real.dist_eq, hfactor, abs_mul, abs_of_pos (Real.exp_pos _), ← Real.dist_eq]
    calc Real.exp (-(T - t)) * dist (Real.exp T * v.2) (Real.exp T * w.2)
        ≤ Real.exp (-(T - t)) * ε := mul_le_mul_of_nonneg_left hdT (Real.exp_nonneg _)
      _ = ε * Real.exp (-1 * (T - t)) := by ring_nf
      _ ≤ ε * max (Real.exp (-1 * t)) (Real.exp (-1 * (T - t))) :=
          mul_le_mul_of_nonneg_left (le_max_right _ _) hε.le

/-- Existential `[Nontrivial]` positive witness for `Dynamics.HasHyperbolicOrbitPinchingOn`. -/
theorem exists_nontrivial_hasHyperbolicOrbitPinchingOn :
    ∃ (X : Type) (_ : PseudoMetricSpace X) (_ : Nontrivial X) (ϕ : Flow ℝ X) (Λ : Set X)
      (ε L lam : ℝ),
      (∃ x ∈ Λ, ∃ y ∈ Λ, x ≠ y) ∧ HasHyperbolicOrbitPinchingOn ϕ Λ ε L lam :=
  ⟨ℝ × ℝ, inferInstance, inferInstance, linearSaddleFlow, univ, 1, 1, 1,
    ⟨(0, 0), mem_univ _, (1, 0), mem_univ _, fun h ↦ zero_ne_one (Prod.mk.inj h).1⟩,
    hasHyperbolicOrbitPinchingOn_linearSaddleFlow zero_lt_one⟩

/-- Negative `[Nontrivial]` witness for `Dynamics.HasHyperbolicOrbitPinchingOn`: real translation
$(t, x) \mapsto x + t$ on $\mathbb{R}$ fails hyperbolic Bowen-ball orbit pinching on `Set.univ` for
all $(\varepsilon, L, \lambda)$. -/
theorem not_hasHyperbolicOrbitPinchingOn_add (ε L lam : ℝ) :
    ¬ HasHyperbolicOrbitPinchingOn (fun t x : ℝ ↦ x + t) (univ : Set ℝ) ε L lam := by
  intro h
  rcases hasHyperbolicOrbitPinchingOn_iff.mp h with ⟨hε, hL, hlam, hpinch⟩
  set w := ε / 2
  set u := 2 * (L + 1) / ε
  have hu_pos : 0 < u := div_pos (by linarith) hε
  set T := 2 * u / lam
  have hT_pos : 0 < T := div_pos (by linarith) hlam
  have hd : flowBowenDist (fun t x : ℝ ↦ x + t) T 0 w < ε := by
    rw [flowBowenDist_eq_sSup_Icc _ hT_pos.le]
    have hconst : (fun t : ℝ ↦ dist (0 + t) (w + t)) = fun _ ↦ w := by
      ext t; rw [Real.dist_eq, zero_add, sub_add_cancel_right, abs_neg, abs_of_pos (half_pos hε)]
    rw [hconst, (nonempty_Icc.mpr hT_pos.le).image_const, csSup_singleton]
    exact half_lt_self hε
  have hp :=
    hpinch T hT_pos.le 0 (mem_univ 0) w (mem_univ w) hd (T / 2) ⟨by linarith, by linarith⟩
  have hdist_mid : dist (0 + T / 2) (w + T / 2) = w := by
    rw [Real.dist_eq, zero_add, sub_add_cancel_right, abs_neg, abs_of_pos (half_pos hε)]
  have harg1 : -lam * (T / 2) = -u := by dsimp only [T]; field_simp [hlam.ne']
  have harg2 : -lam * (T - T / 2) = -u := by rw [show T - T / 2 = T / 2 by ring, harg1]
  rw [hdist_mid, harg1, harg2, max_self, Real.exp_neg] at hp
  have hinv_lt : (Real.exp u)⁻¹ < u⁻¹ :=
    ((inv_le_inv₀ (Real.exp_pos u) (by positivity)).mpr (Real.add_one_le_exp u)).trans_lt
      ((inv_lt_inv₀ (by positivity) hu_pos).mpr (lt_add_one u))
  have hLu_lt : L * (Real.exp u)⁻¹ < w := by
    calc L * (Real.exp u)⁻¹ ≤ (L + 1) * (Real.exp u)⁻¹ :=
          mul_le_mul_of_nonneg_right (by linarith) (inv_nonneg.mpr (Real.exp_nonneg u))
      _ < (L + 1) * u⁻¹ := mul_lt_mul_of_pos_left hinv_lt (by linarith)
      _ = w := by dsimp only [u, w]; field_simp [hε.ne', (show L + 1 ≠ 0 by linarith)]
  linarith

/-- Existential `[Nontrivial]` negative witness for `Dynamics.HasHyperbolicOrbitPinchingOn`. -/
theorem exists_nontrivial_not_hasHyperbolicOrbitPinchingOn :
    ∃ (X : Type) (_ : PseudoMetricSpace X) (_ : Nontrivial X) (ϕ : Flow ℝ X) (Λ : Set X),
      ∀ ε L lam : ℝ, ¬ HasHyperbolicOrbitPinchingOn ϕ Λ ε L lam :=
  ⟨ℝ, inferInstance, inferInstance,
    ⟨fun t x ↦ x + t, continuous_snd.add continuous_fst, fun _ _ _ ↦ by ring, add_zero⟩,
    univ, not_hasHyperbolicOrbitPinchingOn_add⟩

/-- Negative `[Nontrivial]` witness for `Dynamics.HasFlowBowenPropOn`: under real translation
$(t, x) \mapsto x + t$ on $\mathbb{R}$, `id` fails `HasFlowBowenPropOn` for all
$(\varepsilon, K)$. -/
theorem not_hasFlowBowenPropOn_add_id (ε K : ℝ) :
    ¬ HasFlowBowenPropOn (fun t x : ℝ ↦ x + t) (univ : Set ℝ) ε K id := by
  intro h
  rcases hasFlowBowenPropOn_iff.mp h with ⟨hε, hK, hbnd⟩
  set w := ε / 2
  set T := 2 * (K + 1) / ε
  have hT : 0 ≤ T := div_nonneg (by linarith) hε.le
  have hd : flowBowenDist (fun t x : ℝ ↦ x + t) T 0 w < ε := by
    rw [flowBowenDist_eq_sSup_Icc _ hT]
    have hconst : (fun t : ℝ ↦ dist (0 + t) (w + t)) = fun _ ↦ w := by
      ext t; rw [Real.dist_eq, zero_add, sub_add_cancel_right, abs_neg, abs_of_pos (half_pos hε)]
    rw [hconst, (nonempty_Icc.mpr hT).image_const, csSup_singleton]
    exact half_lt_self hε
  have hcalc := hbnd T hT 0 (mem_univ 0) w (mem_univ w) hd
  have hint_diff : flowBirkhoffIntegral (fun t x : ℝ ↦ x + t) id T 0 -
      flowBirkhoffIntegral (fun t x : ℝ ↦ x + t) id T w = -(T * w) := by
    have hi0 : IntervalIntegrable (fun t : ℝ ↦ (0 : ℝ) + t) volume 0 T :=
      (continuous_const.add continuous_id).intervalIntegrable 0 T
    have hiw : IntervalIntegrable (fun t : ℝ ↦ w + t) volume 0 T :=
      (continuous_const.add continuous_id).intervalIntegrable 0 T
    rw [flowBirkhoffIntegral_def, flowBirkhoffIntegral_def]
    dsimp only [id]
    rw [← intervalIntegral.integral_sub hi0 hiw]
    simp [intervalIntegral.integral_const, smul_eq_mul]
  have hTw : T * w = K + 1 := by dsimp only [T, w]; field_simp [hε.ne']
  rw [hint_diff, hTw, abs_neg, abs_of_pos (by linarith : 0 < K + 1)] at hcalc
  linarith

/-- Negative `[Nontrivial]` witness for `Dynamics.IsFlowBowenPotentialOn`: under real translation
$(t, x) \mapsto x + t$ on $\mathbb{R}$, `id` fails `IsFlowBowenPotentialOn`. -/
theorem not_isFlowBowenPotentialOn_add_id :
    ¬ IsFlowBowenPotentialOn (fun t x : ℝ ↦ x + t) (univ : Set ℝ) id :=
  fun h ↦ let ⟨ε, K, h'⟩ := isFlowBowenPotentialOn_iff.mp h; not_hasFlowBowenPropOn_add_id ε K h'

/-- Existential `[Nontrivial]` negative witness for `Dynamics.IsFlowBowenPotentialOn`. -/
theorem exists_nontrivial_not_isFlowBowenPotentialOn :
    ∃ (X : Type) (_ : PseudoMetricSpace X) (_ : Nontrivial X) (ϕ : Flow ℝ X) (Λ : Set X)
      (φ : X → ℝ), Continuous φ ∧ ¬ IsFlowBowenPotentialOn ϕ Λ φ :=
  ⟨ℝ, inferInstance, inferInstance,
    ⟨fun t x ↦ x + t, continuous_snd.add continuous_fst, fun _ _ _ ↦ by ring, add_zero⟩,
    univ, id, continuous_id, not_isFlowBowenPotentialOn_add_id⟩

/-- Positive `[Nontrivial]` witness for `Dynamics.IsRealHolderOn`: `id` on $\mathbb{R}$ is
$1$-Hölder with constant $1$ on `Set.univ`. -/
theorem isRealHolderOn_id_univ : IsRealHolderOn (univ : Set ℝ) 1 1 id :=
  isRealHolderOn_iff.mpr
    ⟨zero_lt_one, zero_le_one, fun _ _ _ _ ↦ by simp [Real.dist_eq, Real.rpow_one]⟩

/-- Existential `[Nontrivial]` positive witness for `Dynamics.IsRealHolderOn`. -/
theorem exists_nontrivial_isRealHolderOn :
    ∃ (X : Type) (_ : PseudoMetricSpace X) (_ : Nontrivial X) (Λ : Set X) (α C : ℝ) (φ : X → ℝ),
      (∃ x ∈ Λ, ∃ y ∈ Λ, φ x ≠ φ y) ∧ IsRealHolderOn Λ α C φ :=
  ⟨ℝ, inferInstance, inferInstance, univ, 1, 1, id,
    ⟨0, mem_univ 0, 1, mem_univ 1, zero_ne_one⟩, isRealHolderOn_id_univ⟩

/-- Negative `[Nontrivial]` witness for `Dynamics.IsRealHolderOn`: the step indicator
$\mathbf{1}_{[0, \infty)}$ fails `IsRealHolderOn` on $[-1, 1] \subseteq \mathbb{R}$ for all
$(\alpha, C)$. -/
theorem not_isRealHolderOn_indicator_Ici (α C : ℝ) :
    ¬ IsRealHolderOn (Icc (-1 : ℝ) 1) α C ((Ici (0 : ℝ)).indicator fun _ ↦ (1 : ℝ)) := by
  intro h
  rcases isRealHolderOn_iff.mp h with ⟨hα, hC, hhold⟩
  set δ := min (1 / 2 : ℝ) ((2 * (C + 1)) ^ (-α⁻¹))
  have hδ_pos : 0 < δ := lt_min (by norm_num) (Real.rpow_pos_of_pos (by linarith) _)
  have hδ_le : δ ≤ 1 / 2 := min_le_left _ _
  have h1 := hhold 0 ⟨by norm_num, by norm_num⟩ (-δ) ⟨by linarith, by linarith⟩
  have hi0 : (Ici (0 : ℝ)).indicator (fun _ : ℝ ↦ (1 : ℝ)) 0 = 1 :=
    Set.indicator_of_mem (le_rfl : (0 : ℝ) ≤ 0) _
  have hiy : (Ici (0 : ℝ)).indicator (fun _ : ℝ ↦ (1 : ℝ)) (-δ) = 0 :=
    Set.indicator_of_notMem (by simp [hδ_pos]) _
  rw [hi0, hiy, sub_zero, abs_one, Real.dist_eq, zero_sub, abs_neg, abs_neg,
    abs_of_pos hδ_pos] at h1
  have hrpow : δ ^ α ≤ (2 * (C + 1))⁻¹ := by
    calc δ ^ α ≤ ((2 * (C + 1)) ^ (-α⁻¹)) ^ α :=
          Real.rpow_le_rpow hδ_pos.le (min_le_right _ _) hα.le
      _ = (2 * (C + 1)) ^ (-1 : ℝ) := by
          rw [← Real.rpow_mul (by linarith), neg_mul, inv_mul_cancel₀ hα.ne']
      _ = (2 * (C + 1))⁻¹ := Real.rpow_neg_one _
  have hlt : C * δ ^ α < 1 := by
    calc C * δ ^ α ≤ (C + 1) * (2 * (C + 1))⁻¹ :=
          mul_le_mul (by linarith) hrpow (Real.rpow_nonneg hδ_pos.le α) (by linarith)
      _ = 1 / 2 := by field_simp
      _ < 1 := by norm_num
  linarith

/-- Existential `[Nontrivial]` negative witness for `Dynamics.IsRealHolderOn`. -/
theorem exists_nontrivial_not_isRealHolderOn :
    ∃ (X : Type) (_ : PseudoMetricSpace X) (_ : Nontrivial X) (Λ : Set X) (φ : X → ℝ),
      IsCompact Λ ∧ Λ.Nonempty ∧ ∀ α C : ℝ, ¬ IsRealHolderOn Λ α C φ :=
  ⟨ℝ, inferInstance, inferInstance, Icc (-1) 1, (Ici (0 : ℝ)).indicator fun _ ↦ (1 : ℝ),
    isCompact_Icc, ⟨0, by norm_num, by norm_num⟩, not_isRealHolderOn_indicator_Ici⟩

/-- Unit-speed rotation flow $(t, x) \mapsto [t] + x$ on `UnitAddCircle`
($\mathbb{R}/\mathbb{Z}$). -/
noncomputable def unitCircleRotFlow : Flow ℝ UnitAddCircle where
  toFun t x := (t : UnitAddCircle) + x
  cont' := ((AddCircle.continuous_mk' 1).comp continuous_fst).add continuous_snd
  map_add' s t x := by simp [QuotientAddGroup.mk_add, add_assoc]
  map_zero' x := by simp

/-- Definitional equality for `Dynamics.unitCircleRotFlow`. -/
lemma unitCircleRotFlow_def :
    (unitCircleRotFlow : ℝ → UnitAddCircle → UnitAddCircle) =
      fun (t : ℝ) (x : UnitAddCircle) ↦ (t : UnitAddCircle) + x := rfl

/-- Pointwise evaluation of `Dynamics.unitCircleRotFlow`. -/
@[simp, grind =]
lemma unitCircleRotFlow_apply (t : ℝ) (x : UnitAddCircle) :
    unitCircleRotFlow t x = (t : UnitAddCircle) + x := rfl

/-- Because `Dynamics.unitCircleRotFlow` acts by isometries, its Bowen distance equals the base
metric distance on `UnitAddCircle`. -/
@[simp, grind =]
theorem flowBowenDist_unitCircleRotFlow (T : ℝ) (v w : UnitAddCircle) :
    flowBowenDist unitCircleRotFlow T v w = dist v w := by
  have hne : (Icc (0 : ℝ) (max T 0)).Nonempty := nonempty_Icc.mpr (le_max_right T 0)
  have hconst : (fun t : ℝ ↦ dist (unitCircleRotFlow t v) (unitCircleRotFlow t w)) =
      fun _ ↦ dist v w := by
    ext t; simp [dist_add_left]
  rw [flowBowenDist_def, hconst, hne.image_const, csSup_singleton]

/-- Every Bowen ball for `Dynamics.unitCircleRotFlow` coincides with the metric ball
`Metric.ball v ε`. -/
@[simp, grind =]
theorem flowBowenBall_unitCircleRotFlow (T : ℝ) (v : UnitAddCircle) (ε : ℝ) :
    flowBowenBall unitCircleRotFlow T v ε = Metric.ball v ε := by
  ext w
  rw [mem_flowBowenBall_iff, flowBowenDist_unitCircleRotFlow, Metric.mem_ball, dist_comm]

/-- Uniform Birkhoff deviation bound
$|\varphi^T(v) - T \int \varphi\,\mathrm{d}\mathrm{vol}| \le 2 B$ along
`Dynamics.unitCircleRotFlow` for any continuous observable bounded in absolute value by $B$. -/
theorem abs_flowBirkhoffIntegral_unitCircleRotFlow_sub_le {φ : UnitAddCircle → ℝ}
    (hφ : Continuous φ) {B : ℝ} (hbnd : ∀ x : UnitAddCircle, |φ x| ≤ B)
    (T : ℝ) (v : UnitAddCircle) :
    |flowBirkhoffIntegral unitCircleRotFlow φ T v - T * ∫ x : UnitAddCircle, φ x| ≤ 2 * B := by
  have : IsProbabilityMeasure (volume : Measure UnitAddCircle) := ⟨UnitAddCircle.measure_univ⟩
  have hB : 0 ≤ B := (abs_nonneg _).trans (hbnd 0)
  set I := ∫ x : UnitAddCircle, φ x
  have hI_le : |I| ≤ B := by
    have hnorm := norm_integral_le_of_norm_le_const (μ := (volume : Measure UnitAddCircle))
      (C := B) (f := φ) (Filter.Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs]; exact hbnd x)
    simpa [Real.norm_eq_abs] using hnorm
  have hφv_cont : Continuous (fun t : ℝ ↦ φ (unitCircleRotFlow t v)) :=
    (isOrbitContinuous_iff.mp (hφ.isOrbitContinuous unitCircleRotFlow)) v
  let g : ℝ → ℝ := fun t ↦ φ (unitCircleRotFlow t v) - I
  have hg_cont : Continuous g := hφv_cont.sub continuous_const
  have hg_per : Function.Periodic g 1 := fun t ↦ by
    dsimp only [g, unitCircleRotFlow_apply]
    rw [QuotientAddGroup.mk_add, AddCircle.coe_period 1, add_zero]
  have hg_zero : ∫ t in (0 : ℝ)..1, g t = 0 := by
    have hsub := intervalIntegral.integral_sub (hφv_cont.intervalIntegrable (μ := volume) 0 1)
      (intervalIntegrable_const (c := I))
    have hpre : (∫ t in (0 : ℝ)..1, φ (unitCircleRotFlow t v)) =
        ∫ z : UnitAddCircle, φ (z + v) := by
      simpa using UnitAddCircle.intervalIntegral_preimage 0 (fun z : UnitAddCircle ↦ φ (z + v))
    dsimp only [g] at hsub ⊢
    rw [hsub, hpre, integral_add_right_eq_self φ v]
    simp [I]
  have hg_abs : ∀ s ∈ Icc (0 : ℝ) 1, |∫ t in (0 : ℝ)..s, g t| ≤ 2 * B := fun s hs ↦ by
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le (μ := volume)
      (f := g) (g := fun _ ↦ 2 * B) hs.1
      (Filter.Eventually.of_forall fun t _ ↦ by
        rw [Real.norm_eq_abs]; dsimp only [g]
        have h1 := hbnd (unitCircleRotFlow t v)
        rw [abs_le] at h1 hI_le ⊢
        exact ⟨by linarith, by linarith⟩)
      intervalIntegrable_const
    rw [Real.norm_eq_abs, intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hnorm
    have hsB : s * (2 * B) ≤ 2 * B := by nlinarith [hs.2, hB]
    exact hnorm.trans hsB
  have hlo :=
    hg_per.sInf_add_zsmul_le_integral_of_pos
      (hg_cont.intervalIntegrable (μ := volume) 0 1) zero_lt_one T
  have hhi :=
    hg_per.integral_le_sSup_add_zsmul_of_pos
      (hg_cont.intervalIntegrable (μ := volume) 0 1) zero_lt_one T
  rw [hg_zero, zsmul_zero, add_zero] at hlo hhi
  have hsSup : sSup (Set.image (fun s ↦ ∫ x in (0 : ℝ)..s, g x) (Icc 0 1)) ≤ 2 * B :=
    csSup_le ((nonempty_Icc.mpr zero_le_one).image _) fun _ ⟨s, hs, hEq⟩ ↦
      hEq ▸ (le_abs_self _).trans (hg_abs s hs)
  have hsInf : -(2 * B) ≤ sInf (Set.image (fun s ↦ ∫ x in (0 : ℝ)..s, g x) (Icc 0 1)) :=
    le_csInf ((nonempty_Icc.mpr zero_le_one).image _) fun _ ⟨s, hs, hEq⟩ ↦
      hEq ▸ neg_le.mp ((neg_le_abs _).trans (hg_abs s hs))
  have heq : flowBirkhoffIntegral unitCircleRotFlow φ T v - T * I = ∫ t in (0 : ℝ)..T, g t := by
    have hsub := intervalIntegral.integral_sub (hφv_cont.intervalIntegrable (μ := volume) 0 T)
      (intervalIntegrable_const (c := I))
    rw [flowBirkhoffIntegral_def]
    dsimp only [g] at hsub ⊢
    rw [hsub, intervalIntegral.integral_const, smul_eq_mul, sub_zero]
  rw [heq, abs_le]
  exact ⟨hsInf.trans hlo, hhi.trans hsSup⟩

/-- Every continuous potential $\varphi : \mathrm{UnitAddCircle} \to \mathbb{R}$ satisfies
`Dynamics.HasFlowBowenPropOn` under `Dynamics.unitCircleRotFlow` at every scale
$\varepsilon > 0$. -/
theorem hasFlowBowenPropOn_unitCircleRotFlow_of_continuous {φ : UnitAddCircle → ℝ}
    (hφ : Continuous φ) {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℝ, HasFlowBowenPropOn unitCircleRotFlow (univ : Set UnitAddCircle) ε K φ := by
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hφ.continuousOn
  set B := max M 0
  have hbnd : ∀ x : UnitAddCircle, |φ x| ≤ B := fun x ↦
    (Real.norm_eq_abs (φ x) ▸ hM x (mem_univ x)).trans (le_max_left M 0)
  refine ⟨4 * B, hasFlowBowenPropOn_iff.mpr ⟨hε, by positivity, fun T _ v _ w _ _ ↦ ?_⟩⟩
  have hv := abs_flowBirkhoffIntegral_unitCircleRotFlow_sub_le hφ hbnd T v
  have hw := abs_flowBirkhoffIntegral_unitCircleRotFlow_sub_le hφ hbnd T w
  rw [abs_le] at hv hw ⊢
  exact ⟨by linarith, by linarith⟩

/-- Positive `[Nontrivial]` witness for `Dynamics.IsFlowBowenPotentialOn` on `UnitAddCircle`. -/
theorem isFlowBowenPotentialOn_unitCircleRotFlow_of_continuous {φ : UnitAddCircle → ℝ}
    (hφ : Continuous φ) :
    IsFlowBowenPotentialOn unitCircleRotFlow (univ : Set UnitAddCircle) φ := by
  obtain ⟨K, hK⟩ := hasFlowBowenPropOn_unitCircleRotFlow_of_continuous hφ zero_lt_one
  exact isFlowBowenPotentialOn_iff.mpr ⟨1, K, hK⟩

/-- Existential `[Nontrivial]` positive witness for `Dynamics.IsFlowBowenPotentialOn` with a
non-constant continuous observable. -/
theorem exists_nontrivial_isFlowBowenPotentialOn :
    ∃ (X : Type) (_ : PseudoMetricSpace X) (_ : Nontrivial X) (ϕ : Flow ℝ X) (Λ : Set X)
      (φ : X → ℝ),
      (∃ x ∈ Λ, ∃ y ∈ Λ, φ x ≠ φ y) ∧ IsFlowBowenPotentialOn ϕ Λ φ := by
  let φ : UnitAddCircle → ℝ := fun x ↦ dist x 0
  have hnorm : ‖((1 / 2 : ℝ) : UnitAddCircle)‖ = 1 / 2 := by
    simpa using AddCircle.norm_half_period_eq (p := (1 : ℝ))
  have hval : φ ((1 / 2 : ℝ) : UnitAddCircle) ≠ φ 0 := by
    dsimp only [φ]
    rw [dist_self, dist_eq_norm, sub_zero, hnorm]
    norm_num
  have : Nontrivial UnitAddCircle :=
    ⟨((1 / 2 : ℝ) : UnitAddCircle), 0, fun h0 ↦ by
      rw [h0, norm_zero] at hnorm
      norm_num at hnorm⟩
  exact ⟨UnitAddCircle, inferInstance, inferInstance, unitCircleRotFlow, univ, φ,
    ⟨((1 / 2 : ℝ) : UnitAddCircle), mem_univ _, 0, mem_univ _, hval⟩,
    isFlowBowenPotentialOn_unitCircleRotFlow_of_continuous (continuous_id.dist continuous_const)⟩

/-- Positive `[Nontrivial]` witness for `Dynamics.IsOrbitContinuous`: the distance-to-origin
observable is orbit-continuous along `Dynamics.unitCircleRotFlow`. -/
theorem isOrbitContinuous_unitCircleRotFlow_dist :
    IsOrbitContinuous unitCircleRotFlow (fun x : UnitAddCircle ↦ dist x 0) :=
  (continuous_id.dist continuous_const).isOrbitContinuous unitCircleRotFlow

/-- Negative `[Nontrivial]` witness for `Dynamics.IsOrbitContinuous`: the step indicator
$\mathbf{1}_{[0, \infty)}$ on $\mathbb{R}$ fails to be orbit-continuous along the translation flow
$(t, x) \mapsto t + x$. -/
theorem not_isOrbitContinuous_add_indicator_Ici :
    ¬ IsOrbitContinuous (fun (t x : ℝ) ↦ t + x)
        ((Ici (0 : ℝ)).indicator fun _ ↦ (1 : ℝ)) := by
  intro h
  have hcont : Continuous ((Ici (0 : ℝ)).indicator fun _ ↦ (1 : ℝ)) := by
    simpa using h 0
  have hopen : IsOpen (((Ici (0 : ℝ)).indicator fun _ ↦ (1 : ℝ)) ⁻¹' Ioi (1 / 2 : ℝ)) :=
    isOpen_Ioi.preimage hcont
  have hpre : ((Ici (0 : ℝ)).indicator fun _ ↦ (1 : ℝ)) ⁻¹' Ioi (1 / 2 : ℝ) = Ici (0 : ℝ) := by
    ext x
    by_cases hx : 0 ≤ x
    · simp [hx]; norm_num
    · simp [hx]
  rw [hpre] at hopen
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen 0 (by simp)
  have hmem : -(ε / 2) ∈ Metric.ball (0 : ℝ) ε := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_neg, abs_of_pos (half_pos hε)]
    linarith
  have hge : 0 ≤ -(ε / 2) := hball hmem
  linarith

/-- Positive `[Nontrivial]` witness for `Dynamics.IsFlowCohomologousOn`: on `UnitAddCircle`, any
continuous observable is boundedly flow-cohomologous to itself under
`Dynamics.unitCircleRotFlow`. -/
theorem isFlowCohomologousOn_unitCircleRotFlow_self :
    IsFlowCohomologousOn unitCircleRotFlow (univ : Set UnitAddCircle)
      (fun x : UnitAddCircle ↦ dist x 0) (fun x : UnitAddCircle ↦ dist x 0) :=
  IsFlowCohomologousOn.refl _ _ _

/-- Negative `[Nontrivial]` witness for `Dynamics.IsFlowCohomologousOn`: on `UnitAddCircle` under
`Dynamics.unitCircleRotFlow`, the constant potentials $1$ and $0$ are not boundedly
flow-cohomologous on `Set.univ`. -/
theorem not_isFlowCohomologousOn_unitCircleRotFlow_one_zero :
    ¬ IsFlowCohomologousOn unitCircleRotFlow (univ : Set UnitAddCircle)
        (fun _ : UnitAddCircle ↦ (1 : ℝ)) 0 := by
  rintro ⟨η, B, hB, hcob⟩
  have h0 := hB 0 (mem_univ _)
  have hB0 : 0 ≤ B := (abs_nonneg _).trans h0
  set T : ℝ := 2 * B + 1
  have hT := hcob T 0 (mem_univ _)
  have h1 := hB (unitCircleRotFlow T 0) (mem_univ _)
  simp only [flowBirkhoffIntegral_const, flowBirkhoffIntegral_zero_potential, mul_one,
    sub_zero] at hT
  rw [abs_le] at h0 h1
  linarith

/-- Positive `[Nontrivial]` witness for `Dynamics.IsFlowSeparated`: on `UnitAddCircle` under
`Dynamics.unitCircleRotFlow`, the antipodal pair $\{0, [1/2]\}$ is $(T, 1/2)$-separated. -/
theorem isFlowSeparated_unitCircleRotFlow_pair (T : ℝ) :
    IsFlowSeparated unitCircleRotFlow T (1 / 2)
      ({(0 : UnitAddCircle), ((1 / 2 : ℝ) : UnitAddCircle)} : Set UnitAddCircle) := by
  have hnorm : ‖((1 / 2 : ℝ) : UnitAddCircle)‖ = 1 / 2 := by
    simpa using AddCircle.norm_half_period_eq (p := (1 : ℝ))
  have hdist : dist (0 : UnitAddCircle) ((1 / 2 : ℝ) : UnitAddCircle) = 1 / 2 := by
    rw [dist_zero_left, hnorm]
  rw [isFlowSeparated_iff]
  intro x hx y hy hxy
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
  · exact False.elim (hxy rfl)
  · rw [flowBowenDist_unitCircleRotFlow, hdist]
  · rw [flowBowenDist_unitCircleRotFlow, dist_comm, hdist]
  · exact False.elim (hxy rfl)

/-- Negative `[Nontrivial]` witness for `Dynamics.IsFlowSeparated`: on `UnitAddCircle` under
`Dynamics.unitCircleRotFlow`, the antipodal pair $\{0, [1/2]\}$ is not $(T, 1)$-separated. -/
theorem not_isFlowSeparated_unitCircleRotFlow_pair (T : ℝ) :
    ¬ IsFlowSeparated unitCircleRotFlow T 1
        ({(0 : UnitAddCircle), ((1 / 2 : ℝ) : UnitAddCircle)} : Set UnitAddCircle) := by
  intro h
  have hnorm : ‖((1 / 2 : ℝ) : UnitAddCircle)‖ = 1 / 2 := by
    simpa using AddCircle.norm_half_period_eq (p := (1 : ℝ))
  have hne : (0 : UnitAddCircle) ≠ ((1 / 2 : ℝ) : UnitAddCircle) := by
    intro h0
    rw [← h0, norm_zero] at hnorm
    norm_num at hnorm
  have hle : (1 : ℝ) ≤ flowBowenDist unitCircleRotFlow T 0 ((1 / 2 : ℝ) : UnitAddCircle) :=
    h (by simp) (by simp) hne
  rw [flowBowenDist_unitCircleRotFlow, dist_zero_left, hnorm] at hle
  norm_num at hle

/-- Positive `[Nontrivial]` witness for `Dynamics.IsFlowSpanning`: on `UnitAddCircle` under
`Dynamics.unitCircleRotFlow`, $\{0\}$ is $(T, 1)$-spanning for `Set.univ`. -/
theorem isFlowSpanning_unitCircleRotFlow_singleton (T : ℝ) :
    IsFlowSpanning unitCircleRotFlow T 1 (univ : Set UnitAddCircle) {(0 : UnitAddCircle)} := by
  rw [isFlowSpanning_iff]
  intro x _
  refine mem_iUnion₂.mpr ⟨0, mem_singleton 0, ?_⟩
  rw [mem_flowBowenBall_iff, flowBowenDist_unitCircleRotFlow, dist_zero_left]
  have hle : ‖x‖ ≤ (1 : ℝ) / 2 := by
    simpa [abs_of_pos zero_lt_one] using AddCircle.norm_le_half_period (x := x) (p := (1 : ℝ))
      one_ne_zero
  linarith

/-- Negative `[Nontrivial]` witness for `Dynamics.IsFlowSpanning`: on `UnitAddCircle` under
`Dynamics.unitCircleRotFlow`, $\{0\}$ is not $(T, 1/2)$-spanning for `Set.univ`. -/
theorem not_isFlowSpanning_unitCircleRotFlow_singleton (T : ℝ) :
    ¬ IsFlowSpanning unitCircleRotFlow T (1 / 2)
        (univ : Set UnitAddCircle) {(0 : UnitAddCircle)} := by
  intro h
  have hnorm : ‖((1 / 2 : ℝ) : UnitAddCircle)‖ = 1 / 2 := by
    simpa using AddCircle.norm_half_period_eq (p := (1 : ℝ))
  have hmem := h (mem_univ ((1 / 2 : ℝ) : UnitAddCircle))
  obtain ⟨w, hw, hball⟩ := mem_iUnion₂.mp hmem
  rw [mem_singleton_iff] at hw
  subst hw
  rw [mem_flowBowenBall_iff, flowBowenDist_unitCircleRotFlow, dist_zero_left, hnorm] at hball
  exact lt_irrefl _ hball

end Witnesses

end Dynamics
