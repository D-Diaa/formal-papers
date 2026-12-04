module

public import PaperLib.NumericalAnalysis.Approximation.BezierCurve
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Topology.Algebra.Module.Basic

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Tactic.Positivity
import Mathlib.Topology.LocallyFinite

/-!
# Control Polygon Approximation of Polynomial and Rational Bézier Curves

Develops piecewise-linear control polygons for polynomial and rational Bézier curves in arbitrary
real normed vector spaces, discrete second differences, the sharp Nairn--Peters--Lutterkort
distance constant, unconditional quantitative distance bounds between a Bézier curve and its
control polygon, iterated second-difference contraction under degree elevation, and quantitative
distance bounds for degree-elevated polynomial and rational control polygons.

## Main declarations

* `NumericalAnalysis.controlPolygon`, `NumericalAnalysis.controlPolygon_def`,
  `NumericalAnalysis.controlPolygon_apply`, `NumericalAnalysis.controlPolygon_zero`,
  `NumericalAnalysis.controlPolygon_one`, `NumericalAnalysis.controlPolygon_node`,
  `NumericalAnalysis.controlPolygon_on_subinterval`, `NumericalAnalysis.controlPolygon_add`,
  `NumericalAnalysis.controlPolygon_smul`, `NumericalAnalysis.controlPolygon_affine`,
  `NumericalAnalysis.inf_le_controlPolygon`, `NumericalAnalysis.controlPolygon_le_sup`,
  `NumericalAnalysis.norm_controlPolygon_le`, `NumericalAnalysis.continuousOn_controlPolygon`:
  piecewise-linear control polygons on `[0, 1]` and their interpolation, linearity, convex-hull,
  and continuity properties.
* `NumericalAnalysis.secondDiff`, `NumericalAnalysis.maxSecondDiff`,
  `NumericalAnalysis.nairnConstant`, `NumericalAnalysis.nairnConstant_eq_floor_ceil`,
  `NumericalAnalysis.nairnConstant_even`, `NumericalAnalysis.nairnConstant_odd`,
  `NumericalAnalysis.nairnConstant_le_div_eight`: discrete second differences and the sharp
  Nairn--Peters--Lutterkort constant.
* `NumericalAnalysis.norm_bezierEval_sub_controlPolygon_le`: Nairn--Peters--Lutterkort sharp
  uniform distance bound between a polynomial Bézier curve and its control polygon.
* `NumericalAnalysis.degreeElevateTo`, `NumericalAnalysis.inf_le_degreeElevate`,
  `NumericalAnalysis.norm_degreeElevate_le`, `NumericalAnalysis.secondDiff_degreeElevateStep`,
  `NumericalAnalysis.maxSecondDiff_degreeElevateStep_le`,
  `NumericalAnalysis.maxSecondDiff_degreeElevate_le`,
  `NumericalAnalysis.norm_bezierEval_sub_degreeElevate_controlPolygon_le`: degree elevation to a
  target degree, second-difference contraction, and distance bounds to degree-elevated control
  polygons.
* `NumericalAnalysis.rationalControlPolygon`, `NumericalAnalysis.norm_rationalControlPolygon_le`,
  `NumericalAnalysis.norm_rationalBezierEval_sub_rationalControlPolygon_le`: homogeneous-projection
  rational control polygons and quantitative approximation bounds.
-/

public section

namespace NumericalAnalysis

/-! ### Piecewise-Linear Control Polygons -/

section ControlPolygon

variable {E : Type*}

/-- Piecewise-linear control polygon interpolating control points `b i` at uniform nodes `i / n`. -/
noncomputable def controlPolygon [AddCommGroup E] [Module ℝ E]
    (n : ℕ) (b : Fin (n + 1) → E) (t : ℝ) : E :=
  if hn : n = 0 then b 0
  else
    let k := min (n - 1) ⌊(n : ℝ) * max 0 (min 1 t)⌋₊
    let u := (n : ℝ) * t - (k : ℝ)
    (1 - u) • b ⟨k, by omega⟩ + u • b ⟨k + 1, by omega⟩

theorem controlPolygon_def [AddCommGroup E] [Module ℝ E] (n : ℕ) (b : Fin (n + 1) → E) :
    controlPolygon n b = fun t ↦
      if hn : n = 0 then b 0
      else
        let k := min (n - 1) ⌊(n : ℝ) * max 0 (min 1 t)⌋₊
        let u := (n : ℝ) * t - (k : ℝ)
        (1 - u) • b ⟨k, by omega⟩ + u • b ⟨k + 1, by omega⟩ := by
  unfold controlPolygon; rfl

theorem controlPolygon_apply [AddCommGroup E] [Module ℝ E]
    (n : ℕ) (b : Fin (n + 1) → E) (t : ℝ) :
    controlPolygon n b t =
      if hn : n = 0 then b 0
      else
        let k := min (n - 1) ⌊(n : ℝ) * max 0 (min 1 t)⌋₊
        let u := (n : ℝ) * t - (k : ℝ)
        (1 - u) • b ⟨k, by omega⟩ + u • b ⟨k + 1, by omega⟩ := by
  unfold controlPolygon; rfl

/-- On each subinterval `[k / n, (k + 1) / n]` (`k < n`), `controlPolygon n b` is the affine
interpolant between `b k` and `b (k + 1)`. -/
theorem controlPolygon_on_subinterval [AddCommGroup E] [Module ℝ E]
    {n k : ℕ} (hk : k < n) (b : Fin (n + 1) → E) {t : ℝ}
    (ht0 : (k : ℝ) / (n : ℝ) ≤ t) (ht1 : t ≤ ((k + 1 : ℕ) : ℝ) / (n : ℝ)) :
    controlPolygon n b t =
      (1 - ((n : ℝ) * t - (k : ℝ))) • b ⟨k, by omega⟩ +
        ((n : ℝ) * t - (k : ℝ)) • b ⟨k + 1, by omega⟩ := by
  have hn0 : n ≠ 0 := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have ht_nonneg : 0 ≤ t := le_trans (div_nonneg (Nat.cast_nonneg k) hn_pos.le) ht0
  have ht_le_one : t ≤ 1 := ht1.trans ((div_le_one hn_pos).mpr (by exact_mod_cast hk))
  have hclamp : max 0 (min 1 t) = t := by rw [min_eq_right ht_le_one, max_eq_right ht_nonneg]
  have hk_le_nt : (k : ℝ) ≤ (n : ℝ) * t := by
    have h := mul_le_mul_of_nonneg_left ht0 hn_pos.le
    rwa [mul_div_cancel₀ _ hn_pos.ne'] at h
  have hnt_le_k1 : (n : ℝ) * t ≤ ((k + 1 : ℕ) : ℝ) := by
    have h := mul_le_mul_of_nonneg_left ht1 hn_pos.le
    rwa [mul_div_cancel₀ _ hn_pos.ne'] at h
  simp only [controlPolygon_apply, dite_eq_right, hn0, not_false_eq_true, hclamp]
  rcases lt_or_eq_of_le hnt_le_k1 with hlt | heq
  · have hfl : ⌊(n : ℝ) * t⌋₊ = k := le_antisymm
      (Nat.lt_succ_iff.mp ((Nat.floor_lt (by positivity)).mpr hlt)) (Nat.le_floor hk_le_nt)
    simp only [hfl, min_eq_right (by omega : k ≤ n - 1)]
  · have hfl : ⌊(n : ℝ) * t⌋₊ = k + 1 := by rw [heq]; exact Nat.floor_natCast (k + 1)
    rcases eq_or_lt_of_le (show k + 1 ≤ n by omega) with hkn | hkn
    · simp only [hfl, show min (n - 1) (k + 1) = k by omega]
    · simp only [hfl, show min (n - 1) (k + 1) = k + 1 by omega]
      have h1 : 1 - ((n : ℝ) * t - ((k + 1 : ℕ) : ℝ)) = 1 := by rw [heq]; ring
      have h2 : (n : ℝ) * t - ((k + 1 : ℕ) : ℝ) = 0 := by rw [heq]; ring
      have h3 : 1 - ((n : ℝ) * t - (k : ℝ)) = 0 := by rw [heq]; push_cast; ring
      have h4 : (n : ℝ) * t - (k : ℝ) = 1 := by rw [heq]; push_cast; ring
      rw [h1, h2, h3, h4, one_smul, zero_smul, add_zero, zero_smul, zero_add]

/-- Endpoint interpolation of `controlPolygon` at `t = 0`. -/
@[simp]
theorem controlPolygon_zero [AddCommGroup E] [Module ℝ E] (n : ℕ) (b : Fin (n + 1) → E) :
    controlPolygon n b 0 = b 0 := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [controlPolygon_apply]
  · simpa using controlPolygon_on_subinterval (Nat.pos_of_ne_zero hn) b (t := 0)
      (by simp) (by positivity)

/-- Endpoint interpolation of `controlPolygon` at `t = 1` for `0 < n`. -/
@[simp]
theorem controlPolygon_one [AddCommGroup E] [Module ℝ E]
    {n : ℕ} (hn : 0 < n) (b : Fin (n + 1) → E) :
    controlPolygon n b 1 = b (Fin.last n) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hk : n - 1 < n := by omega
  have hk1 : n - 1 + 1 = n := by omega
  have h := controlPolygon_on_subinterval hk b (t := 1)
    ((div_le_one hn_pos).mpr (by exact_mod_cast hk.le)) (by rw [hk1, div_self hn_pos.ne'])
  have hu : (n : ℝ) * 1 - ((n - 1 : ℕ) : ℝ) = 1 := by
    rw [Nat.cast_sub hn, Nat.cast_one]; ring
  rw [h, hu, sub_self, zero_smul, one_smul, zero_add]
  congr 1; exact Fin.ext hk1

/-- Nodal interpolation `controlPolygon n b (i / n) = b i` at every mesh point `i / n` (`0 < n`). -/
theorem controlPolygon_node [AddCommGroup E] [Module ℝ E]
    {n : ℕ} (hn : 0 < n) (b : Fin (n + 1) → E) (i : Fin (n + 1)) :
    controlPolygon n b ((i : ℝ) / (n : ℝ)) = b i := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  rcases lt_or_eq_of_le (Nat.le_of_lt_succ i.isLt) with hilt | hieq
  · have ht1 : (i : ℝ) / (n : ℝ) ≤ (((i : ℕ) + 1 : ℕ) : ℝ) / (n : ℝ) :=
      div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ (i : ℕ)) hn_pos.le
    have h := controlPolygon_on_subinterval hilt b le_rfl ht1
    have hu : (n : ℝ) * ((i : ℝ) / (n : ℝ)) - (i : ℝ) = 0 := by
      rw [mul_div_cancel₀ _ hn_pos.ne', sub_self]
    rw [h, hu, sub_zero, one_smul, zero_smul, add_zero]
  · obtain rfl : i = Fin.last n := Fin.ext hieq
    rw [Fin.val_last, div_self hn_pos.ne', controlPolygon_one hn b]

/-- Pointwise additivity of `controlPolygon` in the control points. -/
theorem controlPolygon_add [AddCommGroup E] [Module ℝ E]
    (n : ℕ) (b₁ b₂ : Fin (n + 1) → E) (t : ℝ) :
    controlPolygon n (fun i ↦ b₁ i + b₂ i) t =
      controlPolygon n b₁ t + controlPolygon n b₂ t := by
  simp only [controlPolygon_apply]
  split_ifs with hn
  · rfl
  · simp only [smul_add]; abel

/-- Scalar-multiplication linearity of `controlPolygon` in the control points. -/
theorem controlPolygon_smul [AddCommGroup E] [Module ℝ E]
    (n : ℕ) (c : ℝ) (b : Fin (n + 1) → E) (t : ℝ) :
    controlPolygon n (fun i ↦ c • b i) t = c • controlPolygon n b t := by
  simp only [controlPolygon_apply]
  split_ifs with hn
  · rfl
  · rw [smul_add, smul_comm _ c, smul_comm _ c]

/-- Exact reproduction of affine control-point sequences `b_i = c + i • v` on `[0, 1]`. -/
theorem controlPolygon_affine [AddCommGroup E] [Module ℝ E]
    {n : ℕ} (hn : 0 < n) (c v : E) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    controlPolygon n (fun i : Fin (n + 1) ↦ c + (i : ℝ) • v) t =
      c + ((n : ℝ) * t) • v := by
  have hclamp : max 0 (min 1 t) = t := by rw [min_eq_right ht1, max_eq_right ht0]
  simp only [controlPolygon_apply, dite_eq_right, hn.ne', not_false_eq_true, hclamp,
    Nat.cast_add, Nat.cast_one]
  set k := min (n - 1) ⌊(n : ℝ) * t⌋₊
  set u := (n : ℝ) * t - (k : ℝ)
  have hlin : (1 - u) • (c + (k : ℝ) • v) + u • (c + ((k : ℝ) + 1) • v) =
      ((1 - u) + u) • c + ((1 - u) * (k : ℝ) + u * ((k : ℝ) + 1)) • v := by module
  have h1 : (1 - u) + u = 1 := by ring
  have h2 : (1 - u) * (k : ℝ) + u * ((k : ℝ) + 1) = (n : ℝ) * t := by dsimp [u]; ring
  rw [hlin, h1, h2, one_smul]

private lemma subinterval_index_exists {n : ℕ} (hn : 0 < n) {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ∃ k : ℕ, k < n ∧ (k : ℝ) / (n : ℝ) ≤ t ∧ t ≤ ((k + 1 : ℕ) : ℝ) / (n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  let k := min (n - 1) ⌊(n : ℝ) * t⌋₊
  refine ⟨k, by omega, ?_, ?_⟩
  · rw [div_le_iff₀ hn_pos, mul_comm]
    exact (Nat.cast_le.mpr (Nat.min_le_right _ _)).trans (Nat.floor_le (by positivity))
  · rw [le_div_iff₀ hn_pos, mul_comm]
    rcases le_or_gt (n - 1) ⌊(n : ℝ) * t⌋₊ with hge | hlt
    · have hk1 : k + 1 = n := by dsimp [k]; omega
      rw [hk1]; simpa using mul_le_mul_of_nonneg_left ht1 hn_pos.le
    · have hk : k = ⌊(n : ℝ) * t⌋₊ := min_eq_right hlt.le
      rw [hk]; push_cast; exact (Nat.lt_floor_add_one ((n : ℝ) * t)).le

private lemma controlPolygon_convex_repr {n : ℕ} (hn : 0 < n) {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ∃ k : ℕ, k < n ∧
      (k : ℝ) / (n : ℝ) ≤ t ∧ t ≤ ((k + 1 : ℕ) : ℝ) / (n : ℝ) ∧
      0 ≤ (n : ℝ) * t - (k : ℝ) ∧ (n : ℝ) * t - (k : ℝ) ≤ 1 := by
  obtain ⟨k, hk, hkt0, hkt1⟩ := subinterval_index_exists hn ht0 ht1
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  refine ⟨k, hk, hkt0, hkt1, ?_, ?_⟩
  · have h := mul_le_mul_of_nonneg_left hkt0 hn_pos.le
    rw [mul_div_cancel₀ _ hn_pos.ne'] at h; linarith
  · have h := mul_le_mul_of_nonneg_left hkt1 hn_pos.le
    rw [mul_div_cancel₀ _ hn_pos.ne'] at h; push_cast at h; linarith

/-- Lower bound on a scalar control polygon by the minimum control value on `[0, 1]`. -/
theorem inf_le_controlPolygon (n : ℕ) (w : Fin (n + 1) → ℝ)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    Finset.univ.inf' Finset.univ_nonempty w ≤ controlPolygon n w t := by
  set wmin := Finset.univ.inf' Finset.univ_nonempty w
  rcases eq_or_ne n 0 with rfl | hn
  · simp only [controlPolygon_apply, dite_eq_left]
    exact Finset.inf'_le w (Finset.mem_univ 0)
  · obtain ⟨k, hk, hkt0, hkt1, hu0, hu1⟩ :=
      controlPolygon_convex_repr (Nat.pos_of_ne_zero hn) ht0 ht1
    rw [controlPolygon_on_subinterval hk w hkt0 hkt1]
    have hw1 : wmin ≤ w ⟨k, by omega⟩ := Finset.inf'_le w (Finset.mem_univ _)
    have hw2 : wmin ≤ w ⟨k + 1, by omega⟩ := Finset.inf'_le w (Finset.mem_univ _)
    simp only [smul_eq_mul]; nlinarith

/-- Upper bound on a scalar control polygon by the maximum control value on `[0, 1]`. -/
theorem controlPolygon_le_sup (n : ℕ) (w : Fin (n + 1) → ℝ)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    controlPolygon n w t ≤ Finset.univ.sup' Finset.univ_nonempty w := by
  set wmax := Finset.univ.sup' Finset.univ_nonempty w
  rcases eq_or_ne n 0 with rfl | hn
  · simp only [controlPolygon_apply, dite_eq_left]
    exact Finset.le_sup' w (Finset.mem_univ 0)
  · obtain ⟨k, hk, hkt0, hkt1, hu0, hu1⟩ :=
      controlPolygon_convex_repr (Nat.pos_of_ne_zero hn) ht0 ht1
    rw [controlPolygon_on_subinterval hk w hkt0 hkt1]
    have hw1 : w ⟨k, by omega⟩ ≤ wmax := Finset.le_sup' w (Finset.mem_univ _)
    have hw2 : w ⟨k + 1, by omega⟩ ≤ wmax := Finset.le_sup' w (Finset.mem_univ _)
    simp only [smul_eq_mul]; nlinarith

/-- Convex-hull norm bound for `controlPolygon` on `[0, 1]`. -/
theorem norm_controlPolygon_le [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (n : ℕ) (b : Fin (n + 1) → E) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ‖controlPolygon n b t‖ ≤ Finset.univ.sup' Finset.univ_nonempty (fun i ↦ ‖b i‖) := by
  set M := Finset.univ.sup' Finset.univ_nonempty (fun i ↦ ‖b i‖)
  rcases eq_or_ne n 0 with rfl | hn
  · simp only [controlPolygon_apply, dite_eq_left]
    exact Finset.le_sup' (fun i : Fin 1 ↦ ‖b i‖) (Finset.mem_univ 0)
  · obtain ⟨k, hk, hkt0, hkt1, hu0, hu1⟩ :=
      controlPolygon_convex_repr (Nat.pos_of_ne_zero hn) ht0 ht1
    rw [controlPolygon_on_subinterval hk b hkt0 hkt1]
    set u := (n : ℝ) * t - (k : ℝ)
    have hb1 : ‖b ⟨k, by omega⟩‖ ≤ M :=
      Finset.le_sup' (fun i : Fin (n + 1) ↦ ‖b i‖) (Finset.mem_univ _)
    have hb2 : ‖b ⟨k + 1, by omega⟩‖ ≤ M :=
      Finset.le_sup' (fun i : Fin (n + 1) ↦ ‖b i‖) (Finset.mem_univ _)
    calc
      ‖(1 - u) • b ⟨k, by omega⟩ + u • b ⟨k + 1, by omega⟩‖
        ≤ (1 - u) * ‖b ⟨k, by omega⟩‖ + u * ‖b ⟨k + 1, by omega⟩‖ := by
          refine (norm_add_le _ _).trans_eq ?_
          rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg hu0]
      _ ≤ (1 - u) * M + u * M :=
          add_le_add (mul_le_mul_of_nonneg_left hb1 (by linarith))
            (mul_le_mul_of_nonneg_left hb2 hu0)
      _ = M := by ring

/-- Continuity of `controlPolygon n b` on `[0, 1]`. -/
theorem continuousOn_controlPolygon
    [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    [ContinuousSMul ℝ E] (n : ℕ) (b : Fin (n + 1) → E) :
    ContinuousOn (controlPolygon n b) (Set.Icc 0 1) := by
  rcases eq_or_ne n 0 with rfl | hn
  · have hfn : controlPolygon 0 b = fun _ ↦ b 0 := by ext t; simp [controlPolygon_apply]
    rw [hfn]; exact continuousOn_const
  · have hn_pos : 0 < n := Nat.pos_of_ne_zero hn
    let S : Fin n → Set ℝ := fun k ↦
      Set.Icc ((k : ℝ) / (n : ℝ)) (((k : ℕ) + 1 : ℕ) / (n : ℝ))
    have hcov : (⋃ k : Fin n, S k) = Set.Icc 0 1 := by
      ext t; simp only [Set.mem_iUnion, Set.mem_Icc, S]
      refine ⟨fun ⟨k, hk0, hk1⟩ ↦ ?_, fun ⟨ht0, ht1⟩ ↦ ?_⟩
      · have hn_posR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
        exact ⟨le_trans (div_nonneg (Nat.cast_nonneg _) hn_posR.le) hk0,
          hk1.trans ((div_le_one hn_posR).mpr (by exact_mod_cast k.isLt))⟩
      · obtain ⟨k, hk, hkt0, hkt1⟩ := subinterval_index_exists hn_pos ht0 ht1
        exact ⟨⟨k, hk⟩, hkt0, hkt1⟩
    rw [← hcov]
    refine (locallyFinite_of_finite S).continuousOn_iUnion (fun _ ↦ isClosed_Icc) fun k ↦ ?_
    have haff : Continuous (fun t : ℝ ↦
        (1 - ((n : ℝ) * t - (k : ℝ))) • b ⟨k, by omega⟩ +
          ((n : ℝ) * t - (k : ℝ)) • b ⟨(k : ℕ) + 1, by omega⟩) := by fun_prop
    exact haff.continuousOn.congr fun t ht ↦ controlPolygon_on_subinterval k.isLt b ht.1 ht.2

end ControlPolygon

/-! ### Discrete Second Differences and the Nairn Constant -/

section SecondDiffAndNairn

variable {E : Type*}

/-- Discrete second difference `Δ₂ b_i = b_{i-1} - 2 b_i + b_{i+1}` for interior indices
`0 < i < n`, extended by `0` outside `{1, ..., n - 1}`. -/
def secondDiff [AddCommGroup E] [Module ℝ E] {n : ℕ} (b : Fin (n + 1) → E) (i : ℕ) : E :=
  if h : 0 < i ∧ i < n then
    b ⟨i - 1, by omega⟩ - (2 : ℝ) • b ⟨i, by omega⟩ + b ⟨i + 1, by omega⟩
  else 0

theorem secondDiff_def [AddCommGroup E] [Module ℝ E] {n : ℕ} (b : Fin (n + 1) → E) :
    secondDiff b = fun i ↦
      if h : 0 < i ∧ i < n then
        b ⟨i - 1, by omega⟩ - (2 : ℝ) • b ⟨i, by omega⟩ + b ⟨i + 1, by omega⟩
      else 0 := by
  unfold secondDiff; rfl

theorem secondDiff_apply [AddCommGroup E] [Module ℝ E] {n : ℕ} (b : Fin (n + 1) → E) (i : ℕ) :
    secondDiff b i =
      if h : 0 < i ∧ i < n then
        b ⟨i - 1, by omega⟩ - (2 : ℝ) • b ⟨i, by omega⟩ + b ⟨i + 1, by omega⟩
      else 0 := by
  unfold secondDiff; rfl

theorem secondDiff_of_mem [AddCommGroup E] [Module ℝ E]
    {n i : ℕ} (hi1 : 0 < i) (hi2 : i < n) (b : Fin (n + 1) → E) :
    secondDiff b i =
      b ⟨i - 1, by omega⟩ - (2 : ℝ) • b ⟨i, by omega⟩ + b ⟨i + 1, by omega⟩ :=
  dite_eq_left_of_eq_true (eq_true ⟨hi1, hi2⟩)

theorem secondDiff_eq_zero_of_not_mem [AddCommGroup E] [Module ℝ E]
    {n i : ℕ} (hi : ¬(0 < i ∧ i < n)) (b : Fin (n + 1) → E) :
    secondDiff b i = 0 :=
  dite_eq_right_of_eq_false (eq_false hi)

theorem secondDiff_add [AddCommGroup E] [Module ℝ E]
    {n : ℕ} (b₁ b₂ : Fin (n + 1) → E) (i : ℕ) :
    secondDiff (fun j ↦ b₁ j + b₂ j) i = secondDiff b₁ i + secondDiff b₂ i := by
  simp only [secondDiff_apply]; split_ifs <;> [module; simp]

theorem secondDiff_smul [AddCommGroup E] [Module ℝ E]
    {n : ℕ} (c : ℝ) (b : Fin (n + 1) → E) (i : ℕ) :
    secondDiff (fun j ↦ c • b j) i = c • secondDiff b i := by
  simp only [secondDiff_apply]; split_ifs <;> [module; simp]

theorem secondDiff_affine [AddCommGroup E] [Module ℝ E]
    (n : ℕ) (c v : E) (i : ℕ) :
    secondDiff (fun j : Fin (n + 1) ↦ c + (j : ℝ) • v) i = 0 := by
  simp only [secondDiff_apply]
  split_ifs with h
  · simp only [Nat.cast_sub (Nat.succ_le_of_lt h.1), Nat.cast_add, Nat.cast_one]; module
  · rfl

/-- Maximum norm of interior discrete second differences `max_{0 < i < n} ‖Δ₂ b_i‖`
(defined as `0` when `n ≤ 1`). -/
noncomputable def maxSecondDiff [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (n : ℕ) (b : Fin (n + 1) → E) : ℝ :=
  if h : (Finset.Ioo 0 n).Nonempty then
    (Finset.Ioo 0 n).sup' h (fun i ↦ ‖secondDiff b i‖)
  else 0

theorem maxSecondDiff_def [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (n : ℕ) (b : Fin (n + 1) → E) :
    maxSecondDiff n b =
      if h : (Finset.Ioo 0 n).Nonempty then
        (Finset.Ioo 0 n).sup' h (fun i ↦ ‖secondDiff b i‖)
      else 0 := by
  unfold maxSecondDiff; rfl

theorem maxSecondDiff_nonneg [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (n : ℕ) (b : Fin (n + 1) → E) :
    0 ≤ maxSecondDiff n b := by
  unfold maxSecondDiff
  split_ifs with h
  · obtain ⟨i, hi⟩ := h
    exact (norm_nonneg _).trans (Finset.le_sup' (fun j ↦ ‖secondDiff b j‖) hi)
  · exact le_rfl

theorem maxSecondDiff_of_le_one [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ} (hn : n ≤ 1) (b : Fin (n + 1) → E) :
    maxSecondDiff n b = 0 := by
  have hemp : ¬(Finset.Ioo 0 n).Nonempty := by
    rintro ⟨i, hi⟩; rw [Finset.mem_Ioo] at hi; omega
  exact dite_eq_right_of_eq_false (eq_false hemp)

theorem norm_secondDiff_le_maxSecondDiff [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ} (b : Fin (n + 1) → E) (i : ℕ) :
    ‖secondDiff b i‖ ≤ maxSecondDiff n b := by
  by_cases hi : 0 < i ∧ i < n
  · have hmem : i ∈ Finset.Ioo 0 n := Finset.mem_Ioo.mpr hi
    rw [maxSecondDiff_def, dite_eq_left_of_eq_true (eq_true ⟨i, hmem⟩)]
    exact Finset.le_sup' (fun j ↦ ‖secondDiff b j‖) hmem
  · rw [secondDiff_eq_zero_of_not_mem hi, norm_zero]
    exact maxSecondDiff_nonneg n b

theorem maxSecondDiff_le_iff [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ} (b : Fin (n + 1) → E) {C : ℝ} (hC : 0 ≤ C) :
    maxSecondDiff n b ≤ C ↔ ∀ i ∈ Finset.Ioo 0 n, ‖secondDiff b i‖ ≤ C := by
  unfold maxSecondDiff
  split_ifs with h
  · exact Finset.sup'_le_iff h (f := fun i ↦ ‖secondDiff b i‖)
  · exact ⟨fun _ i hi ↦ (h ⟨i, hi⟩).elim, fun _ ↦ hC⟩

/-- Sharp Nairn--Peters--Lutterkort constant `N_∞(n) = ⌊n / 2⌋ ⌈n / 2⌉ / (2n)`. -/
noncomputable def nairnConstant (n : ℕ) : ℝ :=
  ((n / 2 : ℕ) * ((n + 1) / 2 : ℕ) : ℝ) / (2 * (n : ℝ))

theorem nairnConstant_def :
    nairnConstant = fun n : ℕ ↦ ((n / 2 : ℕ) * ((n + 1) / 2 : ℕ) : ℝ) / (2 * (n : ℝ)) := by
  unfold nairnConstant; rfl

theorem nairnConstant_apply (n : ℕ) :
    nairnConstant n = ((n / 2 : ℕ) * ((n + 1) / 2 : ℕ) : ℝ) / (2 * (n : ℝ)) := by
  unfold nairnConstant; rfl

@[simp]
theorem nairnConstant_zero : nairnConstant 0 = 0 := by simp [nairnConstant_apply]

@[simp]
theorem nairnConstant_one : nairnConstant 1 = 0 := by simp [nairnConstant_apply]

theorem nairnConstant_nonneg (n : ℕ) : 0 ≤ nairnConstant n := by
  unfold nairnConstant; positivity

/-- Representation of `nairnConstant n` in terms of real floor and ceiling `⌊n/2⌋ ⌈n/2⌉ / (2n)`. -/
theorem nairnConstant_eq_floor_ceil (n : ℕ) :
    nairnConstant n =
      ((⌊(n : ℝ) / 2⌋₊ : ℝ) * (⌈(n : ℝ) / 2⌉₊ : ℝ)) / (2 * (n : ℝ)) := by
  have hfl : ⌊(n : ℝ) / 2⌋₊ = n / 2 := le_antisymm
    (Nat.lt_succ_iff.mp ((Nat.floor_lt (by positivity)).mpr
      ((div_lt_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr (by norm_cast; omega))))
    (Nat.le_floor ((le_div_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr (by norm_cast; omega)))
  have hce : ⌈(n : ℝ) / 2⌉₊ = (n + 1) / 2 := by
    apply le_antisymm
    · exact Nat.ceil_le.mpr ((div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr (by norm_cast; omega))
    · rcases eq_or_ne n 0 with rfl | hn0
      · simp
      · refine Nat.le_of_lt_succ ?_; by_contra hnot
        have hreal : (n : ℝ) / 2 ≤ (((n + 1) / 2 - 1 : ℕ) : ℝ) :=
          Nat.ceil_le.mp (by omega)
        rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 2)] at hreal; norm_cast at hreal; omega
  rw [nairnConstant_apply, hfl, hce]

theorem nairnConstant_even {n : ℕ} (hn : Even n) :
    nairnConstant n = (n : ℝ) / 8 := by
  rcases hn with ⟨q, rfl⟩
  rcases eq_or_ne q 0 with rfl | hq
  · simp
  · have hqR : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq
    rw [nairnConstant_apply, show (q + q) / 2 = q by omega, show (q + q + 1) / 2 = q by omega]
    push_cast; field_simp [hqR]; ring

theorem nairnConstant_odd {n : ℕ} (hn : Odd n) :
    nairnConstant n = ((n : ℝ) ^ 2 - 1) / (8 * (n : ℝ)) := by
  rcases hn with ⟨q, rfl⟩
  have hn0 : (2 * (q : ℝ) + 1) ≠ 0 := by positivity
  rw [nairnConstant_apply, show (2 * q + 1) / 2 = q by omega,
    show (2 * q + 1 + 1) / 2 = q + 1 by omega]
  push_cast; field_simp [hn0]; ring

theorem nairnConstant_le_div_eight (n : ℕ) :
    nairnConstant n ≤ (n : ℝ) / 8 := by
  rcases Nat.even_or_odd n with hev | hodd
  · rw [nairnConstant_even hev]
  · rw [nairnConstant_odd hodd]
    rcases eq_or_ne n 0 with rfl | hn0
    · simp
    · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith

end SecondDiffAndNairn

/-! ### Nairn--Peters--Lutterkort Distance Bound -/

section NairnBound

variable {E : Type*}

private noncomputable def discreteGreen (n j : ℕ) (s : ℝ) : ℝ :=
  (n : ℝ) * min (s * (1 - (j : ℝ) / (n : ℝ))) (((j : ℝ) / (n : ℝ)) * (1 - s))

private lemma discreteGreen_node_of_le_of_lt {n i j : ℕ} (hn : 0 < n) (hij : i ≤ j) (hjn : j ≤ n) :
    discreteGreen n j ((i : ℝ) / (n : ℝ)) =
      (((n - j : ℕ) : ℝ) / (n : ℝ)) * (i : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hijR : (i : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr hij
  have hle : ((i : ℝ) / (n : ℝ)) * (1 - (j : ℝ) / (n : ℝ)) ≤
      ((j : ℝ) / (n : ℝ)) * (1 - (i : ℝ) / (n : ℝ)) := by field_simp [hn_pos.ne']; nlinarith
  rw [discreteGreen, min_eq_left hle, Nat.cast_sub hjn]; field_simp [hn_pos.ne']

private lemma discreteGreen_node_of_ge {n i j : ℕ} (hn : 0 < n) (hji : j ≤ i) :
    discreteGreen n j ((i : ℝ) / (n : ℝ)) =
      ((j : ℝ) / (n : ℝ)) * ((n : ℝ) - (i : ℝ)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hjiR : (j : ℝ) ≤ (i : ℝ) := Nat.cast_le.mpr hji
  have hle : ((j : ℝ) / (n : ℝ)) * (1 - (i : ℝ) / (n : ℝ)) ≤
      ((i : ℝ) / (n : ℝ)) * (1 - (j : ℝ) / (n : ℝ)) := by field_simp [hn_pos.ne']; nlinarith
  rw [discreteGreen, min_eq_right hle]; field_simp [hn_pos.ne']

private lemma discreteGreen_zero (n j : ℕ) : discreteGreen n j 0 = 0 := by
  unfold discreteGreen; rw [zero_mul, min_eq_left (by positivity), mul_zero]

private lemma discreteGreen_one {n j : ℕ} (hjn : j ≤ n) : discreteGreen n j 1 = 0 := by
  unfold discreteGreen
  rcases eq_or_ne n 0 with rfl | hn0
  · simp
  · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
    have h0 : (0 : ℝ) ≤ 1 - (j : ℝ) / (n : ℝ) :=
      sub_nonneg.mpr ((div_le_one hn_pos).mpr (Nat.cast_le.mpr hjn))
    rw [sub_self, mul_zero, one_mul, min_eq_right h0, mul_zero]

private lemma sum_nat_mul_secondDiff [AddCommGroup E] [Module ℝ E]
    {n : ℕ} (b : Fin (n + 1) → E) {m : ℕ} (hm : m ≤ n) :
    ∑ j ∈ Finset.Ico 1 m, (j : ℝ) • secondDiff b j =
      if h : m ≤ 1 then 0
      else ((m - 1 : ℕ) : ℝ) • b ⟨m, by omega⟩ - (m : ℝ) • b ⟨m - 1, by omega⟩ + b 0 := by
  induction m with
  | zero => simp
  | succ k ih =>
    rcases le_or_gt (k + 1) 1 with hk1 | hk1
    · have hk0 : k = 0 := by omega
      subst hk0; simp
    · rcases eq_or_ne k 1 with rfl | hkne1
      · have hico : Finset.Ico 1 2 = {1} := by
          ext j; simp only [Finset.mem_Ico, Finset.mem_singleton]; omega
        rw [hico, Finset.sum_singleton]
        simp only [dite_eq_right, show ¬(2 ≤ 1) by omega, not_false_eq_true]
        rw [secondDiff_of_mem (by omega) (by omega)]
        norm_num; module
      · rw [Finset.sum_Ico_succ_top (by omega : 1 ≤ k), ih (by omega)]
        simp only [dite_eq_right, show ¬(k + 1 ≤ 1) by omega, show ¬(k ≤ 1) by omega,
          not_false_eq_true]
        rw [secondDiff_of_mem (by omega) (by omega)]
        have hsub1 : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
        have hsub2 : ((k + 1 - 1 : ℕ) : ℝ) = (k : ℝ) := by simp
        rw [hsub1, hsub2]; push_cast; module

private lemma sum_sub_mul_secondDiff [AddCommGroup E] [Module ℝ E]
    {n : ℕ} (b : Fin (n + 1) → E) {r : ℕ} (hr : r ≤ n - 1) :
    ∑ j ∈ Finset.Ico (n - r) n, ((n - j : ℕ) : ℝ) • secondDiff b j =
      b (Fin.last n) - ((r + 1 : ℕ) : ℝ) • b ⟨n - r, by omega⟩ +
        (r : ℝ) • b ⟨n - r - 1, by omega⟩ := by
  induction r with
  | zero =>
    simp only [Nat.sub_zero, Finset.Ico_self, Finset.sum_empty, zero_add, Nat.cast_one, one_smul,
      Nat.cast_zero, zero_smul, add_zero]
    exact (sub_eq_zero.mpr rfl).symm
  | succ s ih =>
    have hlt : n - (s + 1) < n := by omega
    have hsucc : n - (s + 1) + 1 = n - s := by omega
    rw [Finset.sum_eq_sum_Ico_succ_bot hlt, hsucc, ih (by omega),
      secondDiff_of_mem (by omega) (by omega)]
    have hsub1 : n - (n - (s + 1)) = s + 1 := by omega
    have hsub2 : n - (s + 1) - 1 = n - s - 2 := by omega
    have hsub3 : n - (s + 1) + 1 = n - s := by omega
    have hsub4 : n - s - 1 = n - (s + 1) := by omega
    simp only [hsub1, hsub2, hsub3, hsub4]; push_cast; module

private lemma discreteGreen_representation [AddCommGroup E] [Module ℝ E]
    {n : ℕ} (hn : 2 ≤ n) (b : Fin (n + 1) → E) (i : Fin (n + 1)) :
    b i = (1 - (i : ℝ) / (n : ℝ)) • b 0 + ((i : ℝ) / (n : ℝ)) • b (Fin.last n) -
      ∑ j ∈ Finset.Ioo 0 n, discreteGreen n j ((i : ℝ) / (n : ℝ)) • secondDiff b j := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
  rcases eq_or_ne (i : ℕ) 0 with hi0 | hi0
  · obtain rfl : i = 0 := Fin.ext hi0
    have hsum0 : ∑ j ∈ Finset.Ioo 0 n,
        discreteGreen n j (((0 : Fin (n + 1)) : ℝ) / (n : ℝ)) • secondDiff b j = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by simp [discreteGreen_zero]
    rw [hsum0]; simp
  · rcases eq_or_ne (i : ℕ) n with hin | hin
    · obtain rfl : i = Fin.last n := Fin.ext hin
      have hsum0 : ∑ j ∈ Finset.Ioo 0 n,
          discreteGreen n j (((Fin.last n : Fin (n + 1)) : ℝ) / (n : ℝ)) • secondDiff b j = 0 :=
        Finset.sum_eq_zero fun j hj ↦ by
          rw [Finset.mem_Ioo] at hj
          simp [div_self hn_ne, discreteGreen_one (n := n) (j := j) (by omega)]
      rw [hsum0]; simp [div_self hn_ne]
    · have hi1 : 1 ≤ (i : ℕ) := by omega
      have hioo : Finset.Ioo 0 n = Finset.Ico 1 n := by
        ext j; simp only [Finset.mem_Ioo, Finset.mem_Ico]; omega
      rw [hioo, ← Finset.sum_Ico_consecutive _ hi1 (by omega : (i : ℕ) ≤ n)]
      have hleft :
          ∑ j ∈ Finset.Ico 1 (i : ℕ),
            discreteGreen n j ((i : ℝ) / (n : ℝ)) • secondDiff b j =
          (((n - (i : ℕ) : ℕ) : ℝ) / (n : ℝ)) •
            ((((i : ℕ) - 1 : ℕ) : ℝ) • b i - ((i : ℕ) : ℝ) • b ⟨(i : ℕ) - 1, by omega⟩ + b 0) := by
        have hcongr : ∀ j ∈ Finset.Ico 1 (i : ℕ),
            discreteGreen n j ((i : ℝ) / (n : ℝ)) • secondDiff b j =
              (((n - (i : ℕ) : ℕ) : ℝ) / (n : ℝ)) • ((j : ℝ) • secondDiff b j) := by
          intro j hj; rw [Finset.mem_Ico] at hj
          rw [discreteGreen_node_of_ge (by omega) hj.2.le, smul_smul, Nat.cast_sub (by omega)]
          congr 1; ring
        rw [Finset.sum_congr rfl hcongr, ← Finset.smul_sum, sum_nat_mul_secondDiff b (by omega)]
        congr 1; split_ifs with hle1
        · simp [show (i : ℕ) = 1 by omega]
        · rfl
      have hright :
          ∑ j ∈ Finset.Ico (i : ℕ) n,
            discreteGreen n j ((i : ℝ) / (n : ℝ)) • secondDiff b j =
          ((i : ℝ) / (n : ℝ)) •
            (b (Fin.last n) - ((n - (i : ℕ) + 1 : ℕ) : ℝ) • b i +
              ((n - (i : ℕ) : ℕ) : ℝ) • b ⟨(i : ℕ) - 1, by omega⟩) := by
        have hcongr : ∀ j ∈ Finset.Ico (i : ℕ) n,
            discreteGreen n j ((i : ℝ) / (n : ℝ)) • secondDiff b j =
              ((i : ℝ) / (n : ℝ)) • (((n - j : ℕ) : ℝ) • secondDiff b j) := by
          intro j hj; rw [Finset.mem_Ico] at hj
          rw [discreteGreen_node_of_le_of_lt (by omega) hj.1 hj.2.le, smul_smul]
          congr 1; ring
        rw [Finset.sum_congr rfl hcongr, ← Finset.smul_sum]
        have hir : n - (n - (i : ℕ)) = (i : ℕ) := by omega
        have hsub := sum_sub_mul_secondDiff b (r := n - (i : ℕ)) (by omega)
        simp only [hir] at hsub; rw [hsub]
      rw [hleft, hright]
      have hcast1 : ((n - (i : ℕ) : ℕ) : ℝ) = (n : ℝ) - (i : ℝ) := Nat.cast_sub (by omega)
      have hcast2 : (((i : ℕ) - 1 : ℕ) : ℝ) = (i : ℝ) - 1 := by
        rw [Nat.cast_sub hi1, Nat.cast_one]
      have hcast3 : ((n - (i : ℕ) + 1 : ℕ) : ℝ) = (n : ℝ) - (i : ℝ) + 1 := by
        rw [Nat.cast_add, Nat.cast_one, hcast1]
      rw [hcast1, hcast2, hcast3]
      have hc0 : 1 - (i : ℝ) / (n : ℝ) - ((n : ℝ) - (i : ℝ)) / (n : ℝ) = 0 := by
        field_simp [hn_ne]; ring
      have hci : -(((n : ℝ) - (i : ℝ)) / (n : ℝ) * ((i : ℝ) - 1) -
          (i : ℝ) / (n : ℝ) * ((n : ℝ) - (i : ℝ) + 1)) = 1 := by
        field_simp [hn_ne]; ring
      have hci1 : -(-(((n : ℝ) - (i : ℝ)) / (n : ℝ) * (i : ℝ)) +
          (i : ℝ) / (n : ℝ) * ((n : ℝ) - (i : ℝ))) = 0 := by
        field_simp [hn_ne]; ring
      have htot :
          (1 - (i : ℝ) / (n : ℝ)) • b 0 + ((i : ℝ) / (n : ℝ)) • b (Fin.last n) -
            ((((n : ℝ) - (i : ℝ)) / (n : ℝ)) •
                (((i : ℝ) - 1) • b i - (i : ℝ) • b ⟨(i : ℕ) - 1, by omega⟩ + b 0) +
              ((i : ℝ) / (n : ℝ)) •
                (b (Fin.last n) - ((n : ℝ) - (i : ℝ) + 1) • b i +
                  ((n : ℝ) - (i : ℝ)) • b ⟨(i : ℕ) - 1, by omega⟩)) =
          (1 - (i : ℝ) / (n : ℝ) - ((n : ℝ) - (i : ℝ)) / (n : ℝ)) • b 0 +
            ((i : ℝ) / (n : ℝ) - (i : ℝ) / (n : ℝ)) • b (Fin.last n) +
            (-(((n : ℝ) - (i : ℝ)) / (n : ℝ) * ((i : ℝ) - 1) -
              (i : ℝ) / (n : ℝ) * ((n : ℝ) - (i : ℝ) + 1))) • b i +
            (-(-(((n : ℝ) - (i : ℝ)) / (n : ℝ) * (i : ℝ)) +
              (i : ℝ) / (n : ℝ) * ((n : ℝ) - (i : ℝ)))) • b ⟨(i : ℕ) - 1, by omega⟩ := by
        module
      rw [htot, hc0, sub_self, hci, hci1]; simp

private lemma bezierEval_affine [AddCommGroup E] [Module ℝ E]
    (n : ℕ) (c v : E) (t : ℝ) :
    bezierEval n (fun i : Fin (n + 1) ↦ c + (i : ℝ) • v) t =
      c + ((n : ℝ) * t) • v := by
  rw [bezierEval_apply]
  simp only [smul_add, Finset.sum_add_distrib, ← Finset.sum_smul, sum_bezierBasis, one_smul]
  congr 1
  have hterm : ∀ i : Fin (n + 1), bezierBasis n i t • ((i : ℝ) • v) =
      ((i : ℝ) * bezierBasis n i t) • v := fun i ↦ by rw [smul_smul, mul_comm]
  simp_rw [hterm, ← Finset.sum_smul, sum_mul_bezierBasis]

private lemma controlPolygon_sum [AddCommGroup E] [Module ℝ E]
    {ι : Type*} (S : Finset ι) (n : ℕ) (f : ι → Fin (n + 1) → E) (t : ℝ) :
    controlPolygon n (fun i ↦ ∑ j ∈ S, f j i) t = ∑ j ∈ S, controlPolygon n (f j) t := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [controlPolygon_apply]
  | @insert a S ha ih => simp only [Finset.sum_insert ha]; rw [controlPolygon_add, ih]

private lemma bezierEval_sub_controlPolygon_eq_green_sum [AddCommGroup E] [Module ℝ E]
    {n : ℕ} (hn : 2 ≤ n) (b : Fin (n + 1) → E) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    bezierEval n b t - controlPolygon n b t =
      ∑ j ∈ Finset.Ioo 0 n,
        (discreteGreen n j t -
          bezierEval n (fun i : Fin (n + 1) ↦ discreteGreen n j ((i : ℝ) / (n : ℝ))) t) •
            secondDiff b j := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
  let v : E := (n : ℝ)⁻¹ • (b (Fin.last n) - b 0)
  have hb_eq : b = fun i : Fin (n + 1) ↦ (b 0 + (i : ℝ) • v) -
      ∑ j ∈ Finset.Ioo 0 n, discreteGreen n j ((i : ℝ) / (n : ℝ)) • secondDiff b j := by
    ext i; rw [discreteGreen_representation hn b i]
    dsimp [v]; rw [smul_sub, div_eq_mul_inv, mul_comm (i : ℝ) (n : ℝ)⁻¹]; module
  have hbez : bezierEval n b t =
      (b 0 + ((n : ℝ) * t) • v) -
        ∑ j ∈ Finset.Ioo 0 n,
          bezierEval n (fun i : Fin (n + 1) ↦ discreteGreen n j ((i : ℝ) / (n : ℝ))) t •
            secondDiff b j := by
    conv_lhs => rw [hb_eq, bezierEval_apply]
    simp only [smul_sub, Finset.sum_sub_distrib]
    rw [← bezierEval_apply, bezierEval_affine n (b 0) v t]
    congr 1; simp_rw [Finset.smul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [bezierEval_apply, Finset.sum_smul]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [smul_smul, smul_eq_mul]
  have hcp_green : ∀ j ∈ Finset.Ioo 0 n,
      controlPolygon n (fun i : Fin (n + 1) ↦ discreteGreen n j ((i : ℝ) / (n : ℝ))) t =
        discreteGreen n j t := by
    intro j hj; rw [Finset.mem_Ioo] at hj
    obtain ⟨k, hk, hkt0, hkt1⟩ := subinterval_index_exists (by omega : 0 < n) ht0 ht1
    rw [controlPolygon_on_subinterval hk _ hkt0 hkt1]
    set u := (n : ℝ) * t - (k : ℝ)
    have ht_eq : t = (1 - u) * ((k : ℝ) / (n : ℝ)) + u * (((k + 1 : ℕ) : ℝ) / (n : ℝ)) := by
      dsimp [u]; push_cast; field_simp [hn_ne]; ring
    have hmin_le : ∀ x : ℝ, x ≤ (j : ℝ) / (n : ℝ) →
        min (x * (1 - (j : ℝ) / (n : ℝ))) (((j : ℝ) / (n : ℝ)) * (1 - x)) =
          x * (1 - (j : ℝ) / (n : ℝ)) := fun x hx ↦ min_eq_left (by nlinarith)
    have hmin_ge : ∀ x : ℝ, (j : ℝ) / (n : ℝ) ≤ x →
        min (x * (1 - (j : ℝ) / (n : ℝ))) (((j : ℝ) / (n : ℝ)) * (1 - x)) =
          ((j : ℝ) / (n : ℝ)) * (1 - x) := fun x hx ↦ min_eq_right (by nlinarith)
    rcases le_or_gt (k + 1) j with hkj | hjk
    · have hk1j : (((k + 1 : ℕ) : ℝ) / (n : ℝ)) ≤ (j : ℝ) / (n : ℝ) :=
        div_le_div_of_nonneg_right (Nat.cast_le.mpr hkj) hn_pos.le
      have hkj' : ((k : ℝ) / (n : ℝ)) ≤ (j : ℝ) / (n : ℝ) :=
        div_le_div_of_nonneg_right (Nat.cast_le.mpr (by omega)) hn_pos.le
      simp only [discreteGreen, hmin_le _ hkj', hmin_le _ hk1j, hmin_le _ (hkt1.trans hk1j),
        smul_eq_mul]
      rw [ht_eq]; ring
    · have hjk' : (j : ℝ) / (n : ℝ) ≤ ((k : ℝ) / (n : ℝ)) :=
        div_le_div_of_nonneg_right (Nat.cast_le.mpr (by omega)) hn_pos.le
      have hjk1 : (j : ℝ) / (n : ℝ) ≤ (((k + 1 : ℕ) : ℝ) / (n : ℝ)) :=
        div_le_div_of_nonneg_right (Nat.cast_le.mpr (by omega)) hn_pos.le
      simp only [discreteGreen, hmin_ge _ hjk', hmin_ge _ hjk1, hmin_ge _ (hjk'.trans hkt0),
        smul_eq_mul]
      rw [ht_eq]; ring
  have hcp : controlPolygon n b t =
      (b 0 + ((n : ℝ) * t) • v) -
        ∑ j ∈ Finset.Ioo 0 n, discreteGreen n j t • secondDiff b j := by
    have hsub_fn : b = fun i : Fin (n + 1) ↦ (b 0 + (i : ℝ) • v) + (-1 : ℝ) •
        ∑ j ∈ Finset.Ioo 0 n, discreteGreen n j ((i : ℝ) / (n : ℝ)) • secondDiff b j := by
      conv_lhs => rw [hb_eq]
      ext i; rw [neg_one_smul, sub_eq_add_neg]
    conv_lhs => rw [hsub_fn]
    rw [controlPolygon_add, controlPolygon_affine (by omega) (b 0) v ht0 ht1, controlPolygon_smul,
      neg_one_smul, ← sub_eq_add_neg, controlPolygon_sum]
    congr 1
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hpt : controlPolygon n
        (fun i : Fin (n + 1) ↦ discreteGreen n j ((i : ℝ) / (n : ℝ)) • secondDiff b j) t =
      controlPolygon n (fun i : Fin (n + 1) ↦ discreteGreen n j ((i : ℝ) / (n : ℝ))) t •
        secondDiff b j := by
      simp only [controlPolygon_apply]
      split_ifs <;> simp [smul_eq_mul, add_smul, smul_smul]
    rw [hpt, hcp_green j hj]
  rw [hbez, hcp, sub_sub_sub_cancel_left, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ (sub_smul _ _ _).symm

private lemma bezierEval_discreteGreen_le {n j : ℕ} {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    bezierEval n (fun i : Fin (n + 1) ↦ discreteGreen n j ((i : ℝ) / (n : ℝ))) t ≤
      discreteGreen n j t := by
  unfold discreteGreen
  rw [mul_min_of_nonneg _ _ (Nat.cast_nonneg n)]
  refine le_min ?_ ?_
  · have hle : bezierEval n (fun i : Fin (n + 1) ↦ (n : ℝ) *
        min (((i : ℝ) / (n : ℝ)) * (1 - (j : ℝ) / (n : ℝ)))
            (((j : ℝ) / (n : ℝ)) * (1 - (i : ℝ) / (n : ℝ)))) t ≤
      bezierEval n (fun i : Fin (n + 1) ↦ (n : ℝ) *
        (((i : ℝ) / (n : ℝ)) * (1 - (j : ℝ) / (n : ℝ)))) t := by
      rw [bezierEval_apply, bezierEval_apply]
      exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (min_le_left _ _) (Nat.cast_nonneg n))
        (bezierBasis_nonneg ht0 ht1)
    refine hle.trans_eq ?_
    rcases eq_or_ne n 0 with rfl | hn0
    · simp [bezierEval_apply]
    · have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn0
      rw [bezierEval_apply]
      have hterm : ∀ i : Fin (n + 1), bezierBasis n i t •
          ((n : ℝ) * (((i : ℝ) / (n : ℝ)) * (1 - (j : ℝ) / (n : ℝ)))) =
        ((i : ℝ) * bezierBasis n i t) * (1 - (j : ℝ) / (n : ℝ)) := fun i ↦ by
          simp only [smul_eq_mul]; field_simp [hn_ne]
      simp_rw [hterm, ← Finset.sum_mul, sum_mul_bezierBasis]; ring
  · have hle : bezierEval n (fun i : Fin (n + 1) ↦ (n : ℝ) *
        min (((i : ℝ) / (n : ℝ)) * (1 - (j : ℝ) / (n : ℝ)))
            (((j : ℝ) / (n : ℝ)) * (1 - (i : ℝ) / (n : ℝ)))) t ≤
      bezierEval n (fun i : Fin (n + 1) ↦ (n : ℝ) *
        (((j : ℝ) / (n : ℝ)) * (1 - (i : ℝ) / (n : ℝ)))) t := by
      rw [bezierEval_apply, bezierEval_apply]
      exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (min_le_right _ _) (Nat.cast_nonneg n))
        (bezierBasis_nonneg ht0 ht1)
    refine hle.trans_eq ?_
    rcases eq_or_ne n 0 with rfl | hn0
    · simp [bezierEval_apply]
    · have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn0
      rw [bezierEval_apply]
      have hterm : ∀ i : Fin (n + 1), bezierBasis n i t •
          ((n : ℝ) * (((j : ℝ) / (n : ℝ)) * (1 - (i : ℝ) / (n : ℝ)))) =
        (j : ℝ) * bezierBasis n i t -
          ((i : ℝ) * bezierBasis n i t) * ((j : ℝ) / (n : ℝ)) := fun i ↦ by
          simp only [smul_eq_mul]; field_simp [hn_ne]
      simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
        sum_bezierBasis, sum_mul_bezierBasis]
      field_simp [hn_ne]

private lemma prod_sub_le_nairn_num {n m : ℕ} (hm : m ≤ n) :
    m * (n - m) ≤ (n / 2) * ((n + 1) / 2) := by
  rcases Nat.even_or_odd n with ⟨q, rfl⟩ | ⟨q, rfl⟩
  · have h1 : (q + q) / 2 = q := by omega
    have h2 : (q + q + 1) / 2 = q := by omega
    rw [h1, h2]; zify [hm]
    nlinarith [sq_nonneg ((m : ℤ) - (q : ℤ))]
  · have h1 : (2 * q + 1) / 2 = q := by omega
    have h2 : (2 * q + 1 + 1) / 2 = q + 1 := by omega
    rw [h1, h2]; zify [hm]
    have hdiff : ((m : ℤ) - (q : ℤ)) * ((m : ℤ) - ((q : ℤ) + 1)) ≥ 0 := by
      rcases le_or_gt m q with hle | hgt
      · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
      · exact mul_nonneg (by omega) (by omega)
    nlinarith

private lemma sum_discreteGreen_weights_le
    {n : ℕ} (hn : 2 ≤ n) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (∑ j ∈ Finset.Ioo 0 n,
      (discreteGreen n j t -
        bezierEval n (fun i : Fin (n + 1) ↦ discreteGreen n j ((i : ℝ) / (n : ℝ))) t)) ≤
      nairnConstant n := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
  let q : Fin (n + 1) → ℝ := fun i ↦ ((i : ℝ) / (n : ℝ)) ^ 2
  have hq_sdiff : ∀ j ∈ Finset.Ioo 0 n, secondDiff q j = 2 / (n : ℝ) ^ 2 := by
    intro j hj
    rw [Finset.mem_Ioo] at hj
    rw [secondDiff_of_mem hj.1 hj.2]
    dsimp [q]
    simp only [Nat.cast_sub (Nat.succ_le_of_lt hj.1), Nat.cast_add, Nat.cast_one]
    field_simp [hn_ne]; ring
  have hrep := bezierEval_sub_controlPolygon_eq_green_sum hn q ht0 ht1
  have hrep' : bezierEval n q t - controlPolygon n q t =
      (2 / (n : ℝ) ^ 2) * ∑ j ∈ Finset.Ioo 0 n,
        (discreteGreen n j t -
          bezierEval n (fun i : Fin (n + 1) ↦ discreteGreen n j ((i : ℝ) / (n : ℝ))) t) := by
    rw [hrep, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j hj ↦ by rw [hq_sdiff j hj, smul_eq_mul, mul_comm]
  have hq_bez : bezierEval n q t = t ^ 2 + t * (1 - t) / (n : ℝ) := by
    rw [bezierEval_apply]
    have hterm : ∀ i : Fin (n + 1), bezierBasis n i t • q i =
        ((n : ℝ) ^ 2)⁻¹ * ((i : ℝ) * ((i : ℝ) - 1) * bezierBasis n i t +
          (i : ℝ) * bezierBasis n i t) := fun i ↦ by dsimp [q]; field_simp [hn_ne]; ring
    simp_rw [hterm, ← Finset.mul_sum, Finset.sum_add_distrib, sum_mul_sub_one_bezierBasis,
      sum_mul_bezierBasis]
    field_simp [hn_ne]; ring
  obtain ⟨k, hk, hkt0, hkt1, hu0, hu1⟩ := controlPolygon_convex_repr (by omega : 0 < n) ht0 ht1
  set u := (n : ℝ) * t - (k : ℝ)
  have ht_ku : t = ((k : ℝ) + u) / (n : ℝ) := by dsimp [u]; field_simp [hn_ne]; ring
  have hq_cp : controlPolygon n q t = t ^ 2 + u * (1 - u) / (n : ℝ) ^ 2 := by
    rw [controlPolygon_on_subinterval hk q hkt0 hkt1]
    dsimp [q]
    change (1 - u) * ((k : ℝ) / (n : ℝ)) ^ 2 + u * ((((k + 1 : ℕ) : ℝ)) / (n : ℝ)) ^ 2 =
      t ^ 2 + u * (1 - u) / (n : ℝ) ^ 2
    rw [ht_ku]; push_cast; field_simp [hn_ne]; ring
  have hsum_exact :
      (∑ j ∈ Finset.Ioo 0 n,
        (discreteGreen n j t -
          bezierEval n (fun i : Fin (n + 1) ↦ discreteGreen n j ((i : ℝ) / (n : ℝ))) t)) =
      ((k : ℝ) * ((n : ℝ) - (k : ℝ)) - 2 * (k : ℝ) * u + ((n : ℝ) - 1) * u ^ 2) /
        (2 * (n : ℝ)) := by
    have hdiff : (2 / (n : ℝ) ^ 2) * ∑ j ∈ Finset.Ioo 0 n,
        (discreteGreen n j t -
          bezierEval n (fun i : Fin (n + 1) ↦ discreteGreen n j ((i : ℝ) / (n : ℝ))) t) =
        t * (1 - t) / (n : ℝ) - u * (1 - u) / (n : ℝ) ^ 2 := by
      rw [← hrep', hq_bez, hq_cp]; ring
    have hmul := congrArg (· * ((n : ℝ) ^ 2 / 2)) hdiff
    have hlhs : (2 / (n : ℝ) ^ 2) * (∑ j ∈ Finset.Ioo 0 n,
        (discreteGreen n j t -
          bezierEval n (fun i : Fin (n + 1) ↦ discreteGreen n j ((i : ℝ) / (n : ℝ))) t)) *
        ((n : ℝ) ^ 2 / 2) = ∑ j ∈ Finset.Ioo 0 n,
        (discreteGreen n j t -
          bezierEval n (fun i : Fin (n + 1) ↦ discreteGreen n j ((i : ℝ) / (n : ℝ))) t) := by
      field_simp [hn_ne]
    rw [hlhs] at hmul
    rw [hmul, ht_ku]; field_simp [hn_ne]; ring
  rw [hsum_exact, nairnConstant_apply]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have hn1_nonneg : (0 : ℝ) ≤ (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have h1 : ((n : ℝ) - 1) * u ^ 2 ≤ ((n : ℝ) - 1) * u :=
    mul_le_mul_of_nonneg_left (by nlinarith) hn1_nonneg
  have hconv : (k : ℝ) * ((n : ℝ) - (k : ℝ)) - 2 * (k : ℝ) * u + ((n : ℝ) - 1) * u ≤
      (1 - u) * (((k * (n - k) : ℕ) : ℝ)) +
        u * ((((k + 1) * (n - (k + 1)) : ℕ) : ℝ)) := by
    rw [Nat.cast_mul, Nat.cast_sub hk.le, Nat.cast_mul, Nat.cast_sub (by omega : k + 1 ≤ n)]
    push_cast; exact le_of_eq (by ring)
  have hb1 : (((k * (n - k) : ℕ) : ℝ)) ≤ (((n / 2) * ((n + 1) / 2) : ℕ) : ℝ) := by
    exact_mod_cast prod_sub_le_nairn_num hk.le
  have hb2 : ((((k + 1) * (n - (k + 1)) : ℕ) : ℝ)) ≤ (((n / 2) * ((n + 1) / 2) : ℕ) : ℝ) := by
    exact_mod_cast prod_sub_le_nairn_num (by omega : k + 1 ≤ n)
  calc
    (k : ℝ) * ((n : ℝ) - (k : ℝ)) - 2 * (k : ℝ) * u + ((n : ℝ) - 1) * u ^ 2
      ≤ (1 - u) * (((k * (n - k) : ℕ) : ℝ)) +
          u * ((((k + 1) * (n - (k + 1)) : ℕ) : ℝ)) := by linarith
    _ ≤ (1 - u) * (((n / 2) * ((n + 1) / 2) : ℕ) : ℝ) +
          u * (((n / 2) * ((n + 1) / 2) : ℕ) : ℝ) :=
        add_le_add (mul_le_mul_of_nonneg_left hb1 (by linarith))
          (mul_le_mul_of_nonneg_left hb2 hu0)
    _ = ((n / 2 : ℕ) * ((n + 1) / 2 : ℕ) : ℝ) := by rw [← Nat.cast_mul]; ring

/-- **Nairn--Peters--Lutterkort distance bound**: for any degree-`n` Bézier curve in a real
seminormed space and every `t ∈ [0, 1]`, the uniform deviation from its control polygon is bounded
by `N_∞(n) * max_{0 < i < n} ‖Δ₂ b_i‖`. -/
theorem norm_bezierEval_sub_controlPolygon_le
    [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (n : ℕ) (b : Fin (n + 1) → E) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ‖bezierEval n b t - controlPolygon n b t‖ ≤ nairnConstant n * maxSecondDiff n b := by
  rcases eq_or_ne n 0 with rfl | hn0
  · simp [bezierEval_apply, controlPolygon_apply, bezierBasis_apply]
  · rcases eq_or_ne n 1 with rfl | hn1
    · have hbez : bezierEval 1 b t = (1 - t) • b 0 + t • b 1 := by
        rw [bezierEval_apply, Fin.sum_univ_two]; simp [bezierBasis_apply]
      have hcp : controlPolygon 1 b t = (1 - t) • b 0 + t • b 1 := by
        simpa using controlPolygon_on_subinterval (by omega : 0 < 1) b
          (by simpa using ht0) (by simpa using ht1)
      rw [hbez, hcp, sub_self, norm_zero]; simp
    · have hn2 : 2 ≤ n := by omega
      have hw : ∀ j, 0 ≤ discreteGreen n j t -
          bezierEval n (fun i : Fin (n + 1) ↦ discreteGreen n j ((i : ℝ) / (n : ℝ))) t :=
        fun j ↦ sub_nonneg.mpr (bezierEval_discreteGreen_le ht0 ht1)
      rw [bezierEval_sub_controlPolygon_eq_green_sum hn2 b ht0 ht1]
      calc
        ‖∑ j ∈ Finset.Ioo 0 n,
            (discreteGreen n j t -
              bezierEval n (fun i : Fin (n + 1) ↦ discreteGreen n j ((i : ℝ) / (n : ℝ))) t) •
                secondDiff b j‖
          ≤ ∑ j ∈ Finset.Ioo 0 n,
              (discreteGreen n j t -
                bezierEval n (fun i : Fin (n + 1) ↦ discreteGreen n j ((i : ℝ) / (n : ℝ))) t) *
                  ‖secondDiff b j‖ := by
            refine (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun j _ ↦ ?_)
            rw [norm_smul, Real.norm_of_nonneg (hw j)]
        _ ≤ (∑ j ∈ Finset.Ioo 0 n,
              (discreteGreen n j t -
                bezierEval n (fun i : Fin (n + 1) ↦ discreteGreen n j ((i : ℝ) / (n : ℝ))) t)) *
              maxSecondDiff n b := by
            rw [Finset.sum_mul]
            exact Finset.sum_le_sum fun j _ ↦
              mul_le_mul_of_nonneg_left (norm_secondDiff_le_maxSecondDiff b j) (hw j)
        _ ≤ nairnConstant n * maxSecondDiff n b :=
            mul_le_mul_of_nonneg_right (sum_discreteGreen_weights_le hn2 ht0 ht1)
              (maxSecondDiff_nonneg n b)

end NairnBound

/-! ### Degree Elevation Contraction and Bounds -/

section DegreeElevationContraction

variable {E : Type*}

/-- Degree elevation of control points from degree `n` to target degree `m` (`n ≤ m`). -/
noncomputable def degreeElevateTo [AddCommMonoid E] [Module ℝ E]
    {n m : ℕ} (h : n ≤ m) (b : Fin (n + 1) → E) : Fin (m + 1) → E :=
  fun i : Fin (m + 1) ↦ degreeElevate n (m - n) b ⟨(i : ℕ), by omega⟩

theorem degreeElevateTo_def [AddCommMonoid E] [Module ℝ E]
    {n m : ℕ} (h : n ≤ m) (b : Fin (n + 1) → E) :
    degreeElevateTo h b = fun i : Fin (m + 1) ↦ degreeElevate n (m - n) b ⟨(i : ℕ), by omega⟩ := by
  unfold degreeElevateTo; rfl

private lemma degreeElevateTo_add_eq [AddCommMonoid E] [Module ℝ E]
    {n e : ℕ} (h : n ≤ n + e) (b : Fin (n + 1) → E) :
    degreeElevateTo h b = degreeElevate n e b := by
  rw [degreeElevateTo_def, degreeElevate_def, degreeElevate_def]; dsimp only
  simp only [Nat.add_sub_cancel_left]

theorem bezierEval_degreeElevateTo [AddCommMonoid E] [Module ℝ E]
    {n m : ℕ} (h : n ≤ m) (b : Fin (n + 1) → E) (t : ℝ) :
    bezierEval m (degreeElevateTo h b) t = bezierEval n b t := by
  obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [degreeElevateTo_add_eq, bezierEval_degreeElevate]

theorem degreeElevateTo_pos {n m : ℕ} (h : n ≤ m)
    {w : Fin (n + 1) → ℝ} (hw : ∀ j, 0 < w j) (i : Fin (m + 1)) :
    0 < degreeElevateTo h w i :=
  degreeElevate_pos n (m - n) hw ⟨(i : ℕ), by omega⟩

private lemma sum_choose_mul_choose_Icc (n e i : ℕ) :
    ∑ j ∈ Finset.Icc (i - e) (min n i), n.choose j * e.choose (i - j) = (n + e).choose i := by
  have hvand := Nat.add_choose_eq n e i
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b ↦ n.choose a * e.choose b) i] at hvand
  have hfilt : Finset.Icc (i - e) (min n i) =
      (Finset.range (i + 1)).filter (fun j ↦ i - e ≤ j ∧ j ≤ min n i) := by
    ext j; simp only [Finset.mem_Icc, Finset.mem_filter, Finset.mem_range]; omega
  rw [hvand, Nat.succ_eq_add_one, hfilt, Finset.sum_filter]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [Finset.mem_range] at hj
  split_ifs with hji
  · rfl
  · rcases lt_or_ge n j with hnj | hjn
    · simp [Nat.choose_eq_zero_of_lt hnj]
    · simp [Nat.choose_eq_zero_of_lt (show e < i - j by omega)]

private lemma degreeElevate_const [AddCommMonoid E] [Module ℝ E]
    (n e : ℕ) (c : E) (i : Fin (n + e + 1)) :
    degreeElevate n e (fun _ ↦ c) i = c := by
  rw [degreeElevate_def]; dsimp only
  have hpos : ((n + e).choose i : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (by omega : (i : ℕ) ≤ n + e)).ne'
  have hsum : (∑ j ∈ Finset.Icc ((i : ℕ) - e) (min n i),
      ((n.choose j * e.choose ((i : ℕ) - j) : ℝ)) •
        if hj : j < n + 1 then c else 0) =
      ((n + e).choose i : ℝ) • c := by
    have hterm : ∀ j ∈ Finset.Icc ((i : ℕ) - e) (min n i),
        ((n.choose j * e.choose ((i : ℕ) - j) : ℝ)) •
          (if hj : j < n + 1 then c else 0) =
        ((n.choose j * e.choose ((i : ℕ) - j) : ℕ) : ℝ) • c := by
      intro j hj; rw [Finset.mem_Icc] at hj
      simp [show j < n + 1 by omega]
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_smul, ← Nat.cast_sum,
      sum_choose_mul_choose_Icc n e i]
  rw [hsum, inv_smul_smul₀ hpos]

/-- Lower bound on degree-elevated weights by the minimum original weight. -/
theorem inf_le_degreeElevate (n e : ℕ) (w : Fin (n + 1) → ℝ) (i : Fin (n + e + 1)) :
    Finset.univ.inf' Finset.univ_nonempty w ≤ degreeElevate n e w i := by
  set wmin := Finset.univ.inf' Finset.univ_nonempty w
  refine (degreeElevate_const n e wmin i).symm.trans_le ?_
  rw [degreeElevate_def, degreeElevate_def]; dsimp only
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j hj ↦ ?_) (by positivity)
  rw [Finset.mem_Icc] at hj
  have hjlt : j < n + 1 := by omega
  simp only [hjlt, ↓reduceDIte, smul_eq_mul]
  exact mul_le_mul_of_nonneg_left (Finset.inf'_le w (Finset.mem_univ ⟨j, hjlt⟩))
    (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))

theorem inf_le_degreeElevateTo {n m : ℕ} (h : n ≤ m)
    (w : Fin (n + 1) → ℝ) (i : Fin (m + 1)) :
    Finset.univ.inf' Finset.univ_nonempty w ≤ degreeElevateTo h w i :=
  inf_le_degreeElevate n (m - n) w ⟨(i : ℕ), by omega⟩

/-- Convex-hull norm bound for degree-elevated control points. -/
theorem norm_degreeElevate_le [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (n e : ℕ) (b : Fin (n + 1) → E) (i : Fin (n + e + 1)) :
    ‖degreeElevate n e b i‖ ≤
      Finset.univ.sup' Finset.univ_nonempty (fun j ↦ ‖b j‖) := by
  set M := Finset.univ.sup' Finset.univ_nonempty (fun j ↦ ‖b j‖)
  refine le_trans ?_ (degreeElevate_const n e M i).le
  rw [degreeElevate_def, degreeElevate_def]; dsimp only
  rw [norm_smul, Real.norm_of_nonneg (by positivity)]
  refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun j hj ↦ ?_))
    (by positivity)
  rw [Finset.mem_Icc] at hj
  have hjlt : j < n + 1 := by omega
  simp only [hjlt, ↓reduceDIte, norm_smul, smul_eq_mul,
    Real.norm_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))]
  exact mul_le_mul_of_nonneg_left
    (Finset.le_sup' (fun l : Fin (n + 1) ↦ ‖b l‖) (Finset.mem_univ ⟨j, hjlt⟩))
    (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))

private def extControl [AddCommMonoid E] {k : ℕ} (b : Fin (k + 1) → E) (m : ℕ) : E :=
  if hm : m < k + 1 then b ⟨m, hm⟩ else 0

private lemma extControl_of_lt [AddCommMonoid E] {k m : ℕ} (b : Fin (k + 1) → E) (hm : m < k + 1) :
    extControl b m = b ⟨m, hm⟩ :=
  dite_eq_left_of_eq_true (eq_true hm)

private lemma b_eq_extControl [AddCommMonoid E] {k m : ℕ} (b : Fin (k + 1) → E) (hm : m < k + 1) :
    b ⟨m, hm⟩ = extControl b m :=
  (extControl_of_lt b hm).symm

/-- Exact second-difference recurrence under single degree elevation (`1 ≤ k`, `1 ≤ i ≤ k`). -/
theorem secondDiff_degreeElevateStep [AddCommGroup E] [Module ℝ E]
    {k : ℕ} (hk : 1 ≤ k) (b : Fin (k + 1) → E) {i : ℕ} (hi1 : 1 ≤ i) (hi2 : i ≤ k) :
    secondDiff (degreeElevateStep k b) i =
      (((i - 1 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ)) • secondDiff b (i - 1) +
        (((k - i : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ)) • secondDiff b i := by
  have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
  have hk1_ne : ((k + 1 : ℕ) : ℝ) ≠ 0 := hk1_pos.ne'
  rw [secondDiff_of_mem hi1 (by omega : i < k + 1)]
  simp only [degreeElevateStep_def, show 0 < i by omega, show i < k + 1 by omega,
    show 0 < i + 1 by omega, show i - 1 < k + 1 by omega, ↓reduceDIte]
  have hterm_im1 :
      (((i - 1 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ)) •
        (if hi : 0 < i - 1 then b ⟨i - 1 - 1, by omega⟩ else 0) =
      (((i - 1 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ)) • extControl b (i - 2) := by
    by_cases h2 : 2 ≤ i
    · have hp : 0 < i - 1 := by omega
      simp only [hp, ↓reduceDIte, extControl_of_lt b (by omega : i - 2 < k + 1)]
      congr 2
    · obtain rfl : i = 1 := by omega
      simp
  have hterm_ip1 :
      (1 - ((i + 1 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ)) •
        (if hi : i + 1 < k + 1 then b ⟨i + 1, hi⟩ else 0) =
      (((k - i : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ)) • extControl b (i + 1) := by
    by_cases hik : i < k
    · have hp : i + 1 < k + 1 := by omega
      simp only [hp, ↓reduceDIte, extControl_of_lt b hp]
      congr 1; rw [Nat.cast_sub hik.le]; push_cast; field_simp [hk1_ne]; ring
    · obtain rfl : i = k := by omega
      simp
  have hsdiff_im1 :
      (((i - 1 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ)) • secondDiff b (i - 1) =
      (((i - 1 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ)) •
        (extControl b (i - 2) - (2 : ℝ) • extControl b (i - 1) + extControl b i) := by
    by_cases h2 : 2 ≤ i
    · rw [secondDiff_of_mem (by omega) (by omega)]
      simp_rw [b_eq_extControl b]
      rw [show i - 1 - 1 = i - 2 by omega, show i - 1 + 1 = i by omega]
    · obtain rfl : i = 1 := by omega
      simp
  have hsdiff_i :
      (((k - i : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ)) • secondDiff b i =
      (((k - i : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ)) •
        (extControl b (i - 1) - (2 : ℝ) • extControl b i + extControl b (i + 1)) := by
    by_cases hik : i < k
    · rw [secondDiff_of_mem hi1 hik,
        extControl_of_lt b (by omega : i - 1 < k + 1),
        extControl_of_lt b (by omega : i < k + 1),
        extControl_of_lt b (by omega : i + 1 < k + 1)]
    · obtain rfl : i = k := by omega
      simp
  rw [hterm_im1, hterm_ip1, hsdiff_im1, hsdiff_i]
  simp_rw [b_eq_extControl b]
  rw [Nat.cast_sub hi1, Nat.cast_one, Nat.cast_sub hi2]; push_cast
  have hA : 1 - ((i : ℝ) - 1) / ((k : ℝ) + 1) - 2 * ((i : ℝ) / ((k : ℝ) + 1)) =
      ((i : ℝ) - 1) / ((k : ℝ) + 1) * (-2) + ((k : ℝ) - (i : ℝ)) / ((k : ℝ) + 1) := by
    field_simp [hk1_ne]; ring
  have hB : -(2 * (1 - (i : ℝ) / ((k : ℝ) + 1))) + ((i : ℝ) + 1) / ((k : ℝ) + 1) =
      ((i : ℝ) - 1) / ((k : ℝ) + 1) + ((k : ℝ) - (i : ℝ)) / ((k : ℝ) + 1) * (-2) := by
    field_simp [hk1_ne]; ring
  have hlin :
      (((i : ℝ) - 1) / ((k : ℝ) + 1)) • extControl b (i - 2) +
          (1 - ((i : ℝ) - 1) / ((k : ℝ) + 1)) • extControl b (i - 1) -
        (2 : ℝ) • (((i : ℝ) / ((k : ℝ) + 1)) • extControl b (i - 1) +
          (1 - (i : ℝ) / ((k : ℝ) + 1)) • extControl b i) +
        ((((i : ℝ) + 1) / ((k : ℝ) + 1)) • extControl b i +
          (((k : ℝ) - (i : ℝ)) / ((k : ℝ) + 1)) • extControl b (i + 1)) =
      (((i : ℝ) - 1) / ((k : ℝ) + 1)) • extControl b (i - 2) +
        (1 - ((i : ℝ) - 1) / ((k : ℝ) + 1) - 2 * ((i : ℝ) / ((k : ℝ) + 1))) •
          extControl b (i - 1) +
        (-(2 * (1 - (i : ℝ) / ((k : ℝ) + 1))) + ((i : ℝ) + 1) / ((k : ℝ) + 1)) •
          extControl b i +
        (((k : ℝ) - (i : ℝ)) / ((k : ℝ) + 1)) • extControl b (i + 1) := by module
  rw [hlin, hA, hB]; module

/-- Single-step contraction of `maxSecondDiff` under degree elevation (`1 ≤ k`). -/
theorem maxSecondDiff_degreeElevateStep_le [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {k : ℕ} (hk : 1 ≤ k) (b : Fin (k + 1) → E) :
    maxSecondDiff (k + 1) (degreeElevateStep k b) ≤
      (((k - 1 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ)) * maxSecondDiff k b := by
  have hC : 0 ≤ (((k - 1 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ)) * maxSecondDiff k b :=
    mul_nonneg (by positivity) (maxSecondDiff_nonneg k b)
  rw [maxSecondDiff_le_iff _ hC]
  intro i hi; rw [Finset.mem_Ioo] at hi
  rw [secondDiff_degreeElevateStep hk b hi.1 (by omega)]
  have h1 : 0 ≤ ((i - 1 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ) := by positivity
  have h2 : 0 ≤ ((k - i : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ) := by positivity
  calc
    ‖(((i - 1 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ)) • secondDiff b (i - 1) +
        (((k - i : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ)) • secondDiff b i‖
      ≤ (((i - 1 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ)) * ‖secondDiff b (i - 1)‖ +
          (((k - i : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ)) * ‖secondDiff b i‖ := by
        refine (norm_add_le _ _).trans_eq ?_
        rw [norm_smul, norm_smul, Real.norm_of_nonneg h1, Real.norm_of_nonneg h2]
    _ ≤ (((i - 1 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ)) * maxSecondDiff k b +
          (((k - i : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ)) * maxSecondDiff k b :=
        add_le_add (mul_le_mul_of_nonneg_left (norm_secondDiff_le_maxSecondDiff b (i - 1)) h1)
          (mul_le_mul_of_nonneg_left (norm_secondDiff_le_maxSecondDiff b i) h2)
    _ = (((k - 1 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ)) * maxSecondDiff k b := by
        have hsum : ((i - 1 : ℕ) : ℝ) + ((k - i : ℕ) : ℝ) = ((k - 1 : ℕ) : ℝ) := by
          exact_mod_cast (show (i - 1) + (k - i) = k - 1 by omega)
        rw [← add_mul, ← add_div, hsum]

private lemma maxSecondDiff_congr [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {n₁ n₂ : ℕ} (h : n₁ = n₂) (b₁ : Fin (n₁ + 1) → E) (b₂ : Fin (n₂ + 1) → E)
    (hb : ∀ i : Fin (n₁ + 1), b₁ i = b₂ ⟨(i : ℕ), by omega⟩) :
    maxSecondDiff n₁ b₁ = maxSecondDiff n₂ b₂ := by
  subst h; congr; ext i; exact hb i

/-- Iterated second-difference contraction under `e`-step degree elevation (`1 ≤ n`). -/
theorem maxSecondDiff_degreeElevate_le [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ} (hn : 1 ≤ n) (e : ℕ) (b : Fin (n + 1) → E) :
    maxSecondDiff (n + e) (degreeElevate n e b) ≤
      (((n * (n - 1) : ℕ) : ℝ) / (((n + e) * (n + e - 1) : ℕ) : ℝ)) * maxSecondDiff n b := by
  induction e with
  | zero =>
    rw [maxSecondDiff_congr (Nat.add_zero n) _ _ fun i ↦ degreeElevate_zero n b i]
    rcases eq_or_ne n 1 with rfl | hn1
    · simp [maxSecondDiff_of_le_one le_rfl]
    · have hpos : (((n * (n - 1) : ℕ) : ℝ)) ≠ 0 := by
        exact_mod_cast (Nat.mul_pos (by omega : 0 < n) (by omega : 0 < n - 1)).ne'
      simp only [Nat.add_zero, div_self hpos, one_mul, le_rfl]
  | succ e ih =>
    rw [maxSecondDiff_congr (by omega : n + (e + 1) = n + e + 1) _ _ fun i ↦ by
      rw [degreeElevate_add n e 1 b i, degreeElevate_one]]
    calc
      maxSecondDiff (n + e + 1) (degreeElevateStep (n + e) (degreeElevate n e b))
        ≤ (((n + e - 1 : ℕ) : ℝ) / ((n + e + 1 : ℕ) : ℝ)) *
            maxSecondDiff (n + e) (degreeElevate n e b) :=
          maxSecondDiff_degreeElevateStep_le (by omega) (degreeElevate n e b)
      _ ≤ (((n + e - 1 : ℕ) : ℝ) / ((n + e + 1 : ℕ) : ℝ)) *
            ((((n * (n - 1) : ℕ) : ℝ) / (((n + e) * (n + e - 1) : ℕ) : ℝ)) *
              maxSecondDiff n b) :=
          mul_le_mul_of_nonneg_left ih (by positivity)
      _ = (((n * (n - 1) : ℕ) : ℝ) / (((n + (e + 1)) * (n + (e + 1) - 1) : ℕ) : ℝ)) *
            maxSecondDiff n b := by
          rcases eq_or_ne n 1 with rfl | hn1
          · simp
          · have hne1 : ((n + e : ℕ) : ℝ) ≠ 0 := by positivity
            have hne2 : ((n + e - 1 : ℕ) : ℝ) ≠ 0 := by
              exact_mod_cast (show n + e - 1 ≠ 0 by omega)
            rw [show n + (e + 1) - 1 = n + e by omega]; push_cast; field_simp [hne1, hne2]; ring

/-- **Nairn--Peters--Lutterkort degree-elevated control polygon bound** (`e`-step form). -/
theorem norm_bezierEval_sub_degreeElevate_controlPolygon_le
    [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (n e : ℕ) (b : Fin (n + 1) → E) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ‖bezierEval n b t - controlPolygon (n + e) (degreeElevate n e b) t‖ ≤
      (((n * (n - 1) : ℕ) : ℝ) / (((n + e) * (n + e - 1) : ℕ) : ℝ)) *
        nairnConstant (n + e) * maxSecondDiff n b := by
  rcases eq_or_ne n 0 with rfl | hn0
  · have hbez : bezierEval 0 b t = b 0 := by simp [bezierEval_apply, bezierBasis_apply]
    have hb0 : b = fun _ ↦ b 0 := by ext j; fin_cases j; rfl
    have hconst : degreeElevate 0 e b = fun _ ↦ b 0 := by
      ext i; rw [hb0]; exact degreeElevate_const 0 e (b 0) i
    have hcp : controlPolygon (0 + e) (degreeElevate 0 e b) t = b 0 := by
      rw [hconst]
      rcases eq_or_ne e 0 with rfl | he0
      · simp [controlPolygon_apply]
      · obtain ⟨k, hk, hkt0, hkt1⟩ := subinterval_index_exists (by omega : 0 < 0 + e) ht0 ht1
        rw [controlPolygon_on_subinterval hk _ hkt0 hkt1]; module
    rw [hbez, hcp, sub_self, norm_zero]; simp
  · rw [← bezierEval_degreeElevate n e b t]
    calc
      ‖bezierEval (n + e) (degreeElevate n e b) t -
          controlPolygon (n + e) (degreeElevate n e b) t‖
        ≤ nairnConstant (n + e) * maxSecondDiff (n + e) (degreeElevate n e b) :=
          norm_bezierEval_sub_controlPolygon_le (n + e) (degreeElevate n e b) ht0 ht1
      _ ≤ nairnConstant (n + e) *
            ((((n * (n - 1) : ℕ) : ℝ) / (((n + e) * (n + e - 1) : ℕ) : ℝ)) *
              maxSecondDiff n b) :=
          mul_le_mul_of_nonneg_left (maxSecondDiff_degreeElevate_le (by omega) e b)
            (nairnConstant_nonneg (n + e))
      _ = (((n * (n - 1) : ℕ) : ℝ) / (((n + e) * (n + e - 1) : ℕ) : ℝ)) *
            nairnConstant (n + e) * maxSecondDiff n b := by ring

/-- **Nairn--Peters--Lutterkort degree-elevated control polygon bound** (target degree `m ≥ n`). -/
theorem norm_bezierEval_sub_degreeElevateTo_controlPolygon_le
    [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {n m : ℕ} (hnm : n ≤ m) (b : Fin (n + 1) → E) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ‖bezierEval n b t - controlPolygon m (degreeElevateTo hnm b) t‖ ≤
      (((n * (n - 1) : ℕ) : ℝ) / ((m * (m - 1) : ℕ) : ℝ)) *
        nairnConstant m * maxSecondDiff n b := by
  obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le hnm
  rw [degreeElevateTo_add_eq]
  exact norm_bezierEval_sub_degreeElevate_controlPolygon_le n e b ht0 ht1

end DegreeElevationContraction

/-! ### Rational Control Polygons and Quantitative Bounds -/

section RationalControlPolygon

variable {E : Type*}

/-- Degree elevation of homogeneous control points and weights preserves a rational Bézier curve
for any target degree `m ≥ n`. -/
theorem rationalBezierEval_degreeElevateTo [AddCommMonoid E] [Module ℝ E]
    {n m : ℕ} (h : n ≤ m) {w : Fin (n + 1) → ℝ} (hw : ∀ j, 0 < w j)
    (r : Fin (n + 1) → E) (t : ℝ) :
    rationalBezierEval m
      (degreeElevateTo h w)
      (fun i ↦ (degreeElevateTo h w i)⁻¹ • degreeElevateTo h (fun j ↦ w j • r j) i) t =
      rationalBezierEval n w r t := by
  obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [degreeElevateTo_add_eq, degreeElevateTo_add_eq]
  exact rationalBezierEval_degreeElevate n e hw r t

/-- Piecewise-linear rational control polygon of degree `m ≥ n` obtained by homogeneous projection
of the degree-elevated control points and weights. -/
noncomputable def rationalControlPolygon [AddCommGroup E] [Module ℝ E]
    {n m : ℕ} (h : n ≤ m) (w : Fin (n + 1) → ℝ) (r : Fin (n + 1) → E) (t : ℝ) : E :=
  (controlPolygon m (degreeElevateTo h w) t)⁻¹ •
    controlPolygon m (degreeElevateTo h (fun j ↦ w j • r j)) t

theorem rationalControlPolygon_def [AddCommGroup E] [Module ℝ E]
    {n m : ℕ} (h : n ≤ m) (w : Fin (n + 1) → ℝ) (r : Fin (n + 1) → E) :
    rationalControlPolygon h w r = fun t ↦
      (controlPolygon m (degreeElevateTo h w) t)⁻¹ •
        controlPolygon m (degreeElevateTo h (fun j ↦ w j • r j)) t := by
  unfold rationalControlPolygon; rfl

theorem rationalControlPolygon_apply [AddCommGroup E] [Module ℝ E]
    {n m : ℕ} (h : n ≤ m) (w : Fin (n + 1) → ℝ) (r : Fin (n + 1) → E) (t : ℝ) :
    rationalControlPolygon h w r t =
      (controlPolygon m (degreeElevateTo h w) t)⁻¹ •
        controlPolygon m (degreeElevateTo h (fun j ↦ w j • r j)) t := by
  unfold rationalControlPolygon; rfl

/-- Nodal interpolation of `rationalControlPolygon` at mesh points `i / m` (`0 < m`). -/
theorem rationalControlPolygon_node [AddCommGroup E] [Module ℝ E]
    {n m : ℕ} (h : n ≤ m) (hm : 0 < m) (w : Fin (n + 1) → ℝ) (r : Fin (n + 1) → E)
    (i : Fin (m + 1)) :
    rationalControlPolygon h w r ((i : ℝ) / (m : ℝ)) =
      (degreeElevateTo h w i)⁻¹ • degreeElevateTo h (fun j ↦ w j • r j) i := by
  rw [rationalControlPolygon_apply, controlPolygon_node hm, controlPolygon_node hm]

private lemma norm_degreeElevate_smul_le [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (n e : ℕ) {w : Fin (n + 1) → ℝ} (hw : ∀ j, 0 < w j)
    (r : Fin (n + 1) → E) (i : Fin (n + e + 1)) :
    ‖degreeElevate n e (fun j ↦ w j • r j) i‖ ≤
      degreeElevate n e w i * Finset.univ.sup' Finset.univ_nonempty (fun j ↦ ‖r j‖) := by
  set Rmax := Finset.univ.sup' Finset.univ_nonempty (fun j ↦ ‖r j‖)
  rw [degreeElevate_def, degreeElevate_def]; dsimp only
  rw [norm_smul, Real.norm_of_nonneg (by positivity), smul_eq_mul, mul_assoc]
  refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans ?_) (by positivity)
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun j hj ↦ ?_
  rw [Finset.mem_Icc] at hj
  have hjlt : j < n + 1 := by omega
  simp only [hjlt, ↓reduceDIte, norm_smul,
    Real.norm_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)),
    Real.norm_of_nonneg (hw ⟨j, hjlt⟩).le, smul_eq_mul, mul_assoc]
  refine mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left
        (Finset.le_sup' (fun l : Fin (n + 1) ↦ ‖r l‖) (Finset.mem_univ ⟨j, hjlt⟩))
        (hw ⟨j, hjlt⟩).le)
      (Nat.cast_nonneg _))
    (Nat.cast_nonneg _)

private lemma norm_controlPolygon_elevate_smul_le [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {n m : ℕ} (h : n ≤ m) {w : Fin (n + 1) → ℝ} (hw : ∀ j, 0 < w j)
    (r : Fin (n + 1) → E) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ‖controlPolygon m (degreeElevateTo h (fun j ↦ w j • r j)) t‖ ≤
      controlPolygon m (degreeElevateTo h w) t *
        Finset.univ.sup' Finset.univ_nonempty (fun j ↦ ‖r j‖) := by
  set Rmax := Finset.univ.sup' Finset.univ_nonempty (fun j ↦ ‖r j‖)
  rcases eq_or_ne m 0 with rfl | hm0
  · simp only [controlPolygon_apply, dite_eq_left]
    exact norm_degreeElevate_smul_le n (0 - n) hw r ⟨0, by omega⟩
  · obtain ⟨k, hk, hkt0, hkt1, hu0, hu1⟩ :=
      controlPolygon_convex_repr (Nat.pos_of_ne_zero hm0) ht0 ht1
    rw [controlPolygon_on_subinterval hk _ hkt0 hkt1,
      controlPolygon_on_subinterval hk _ hkt0 hkt1]
    set u := (m : ℝ) * t - (k : ℝ)
    have hb1 := norm_degreeElevate_smul_le n (m - n) hw r ⟨k, by omega⟩
    have hb2 := norm_degreeElevate_smul_le n (m - n) hw r ⟨k + 1, by omega⟩
    simp only [degreeElevateTo, smul_eq_mul]
    calc
      ‖(1 - u) • degreeElevate n (m - n) (fun j ↦ w j • r j) ⟨k, by omega⟩ +
          u • degreeElevate n (m - n) (fun j ↦ w j • r j) ⟨k + 1, by omega⟩‖
        ≤ (1 - u) * ‖degreeElevate n (m - n) (fun j ↦ w j • r j) ⟨k, by omega⟩‖ +
            u * ‖degreeElevate n (m - n) (fun j ↦ w j • r j) ⟨k + 1, by omega⟩‖ := by
          refine (norm_add_le _ _).trans_eq ?_
          rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg hu0]
      _ ≤ (1 - u) * (degreeElevate n (m - n) w ⟨k, by omega⟩ * Rmax) +
            u * (degreeElevate n (m - n) w ⟨k + 1, by omega⟩ * Rmax) :=
          add_le_add (mul_le_mul_of_nonneg_left hb1 (by linarith))
            (mul_le_mul_of_nonneg_left hb2 hu0)
      _ = ((1 - u) * degreeElevate n (m - n) w ⟨k, by omega⟩ +
            u * degreeElevate n (m - n) w ⟨k + 1, by omega⟩) * Rmax := by ring

/-- Convex-hull norm bound for a rational control polygon on `[0, 1]`. -/
theorem norm_rationalControlPolygon_le [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {n m : ℕ} (h : n ≤ m) {w : Fin (n + 1) → ℝ} (hw : ∀ j, 0 < w j)
    (r : Fin (n + 1) → E) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ‖rationalControlPolygon h w r t‖ ≤
      Finset.univ.sup' Finset.univ_nonempty (fun j ↦ ‖r j‖) := by
  set Rmax := Finset.univ.sup' Finset.univ_nonempty (fun j ↦ ‖r j‖)
  have hwmin : 0 < Finset.univ.inf' Finset.univ_nonempty w :=
    (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun j _ ↦ hw j
  have hden_le : Finset.univ.inf' Finset.univ_nonempty w ≤
      controlPolygon m (degreeElevateTo h w) t :=
    ((Finset.le_inf'_iff Finset.univ_nonempty _).mpr fun i _ ↦ inf_le_degreeElevateTo h w i).trans
      (inf_le_controlPolygon m (degreeElevateTo h w) ht0 ht1)
  have hden_pos : 0 < controlPolygon m (degreeElevateTo h w) t := lt_of_lt_of_le hwmin hden_le
  rw [rationalControlPolygon_apply, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hden_pos.le)]
  exact (mul_le_mul_of_nonneg_left (norm_controlPolygon_elevate_smul_le h hw r ht0 ht1)
    (inv_nonneg.mpr hden_pos.le)).trans_eq (inv_mul_cancel_left₀ hden_pos.ne' Rmax)

/-- Quantitative uniform distance bound between a rational Bézier curve and its degree-`m`
rational control polygon on `[0, 1]`. -/
theorem norm_rationalBezierEval_sub_rationalControlPolygon_le
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n m : ℕ} (hnm : n < m) {w : Fin (n + 1) → ℝ} (hw : ∀ j, 0 < w j)
    (r : Fin (n + 1) → E) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ‖rationalBezierEval n w r t - rationalControlPolygon hnm.le w r t‖ ≤
      (((n * (n - 1) : ℕ) : ℝ) / ((m * (m - 1) : ℕ) : ℝ)) * nairnConstant m *
        ((maxSecondDiff n (fun j ↦ w j • r j) +
          maxSecondDiff n w * Finset.univ.sup' Finset.univ_nonempty (fun j ↦ ‖r j‖)) /
          Finset.univ.inf' Finset.univ_nonempty w) := by
  set wmin := Finset.univ.inf' Finset.univ_nonempty w
  set Rmax := Finset.univ.sup' Finset.univ_nonempty (fun j ↦ ‖r j‖)
  set ω := rationalBezierDenom n w t
  set p := rationalBezierNumer n w r t
  set ω_tilde := controlPolygon m (degreeElevateTo hnm.le w) t
  set p_tilde := controlPolygon m (degreeElevateTo hnm.le (fun j ↦ w j • r j)) t
  have hwmin_pos : 0 < wmin := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun j _ ↦ hw j
  have hω_ge : wmin ≤ ω := inf_le_rationalBezierDenom n w ht0 ht1
  have hω_pos : 0 < ω := lt_of_lt_of_le hwmin_pos hω_ge
  have hω_tilde_ge : wmin ≤ ω_tilde :=
    ((Finset.le_inf'_iff Finset.univ_nonempty _).mpr fun i _ ↦
      inf_le_degreeElevateTo hnm.le w i).trans
      (inf_le_controlPolygon m (degreeElevateTo hnm.le w) ht0 ht1)
  have hω_tilde_pos : 0 < ω_tilde := lt_of_lt_of_le hwmin_pos hω_tilde_ge
  have hsplit : rationalBezierEval n w r t - rationalControlPolygon hnm.le w r t =
      ω⁻¹ • (p - p_tilde) + ((ω_tilde - ω) / (ω * ω_tilde)) • p_tilde := by
    rw [rationalBezierEval_apply, rationalControlPolygon_apply]
    have h1 : (ω_tilde - ω) / (ω * ω_tilde) = ω⁻¹ - ω_tilde⁻¹ := by
      field_simp [hω_pos.ne', hω_tilde_pos.ne']
    rw [h1, smul_sub, sub_smul]; abel
  have hp_bez : p = bezierEval n (fun j ↦ w j • r j) t := by
    dsimp [p]; rw [rationalBezierNumer_apply, bezierEval_apply]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [smul_smul, mul_comm]
  have hω_bez : ω = bezierEval n w t := by
    dsimp [ω]; rw [rationalBezierDenom_apply, bezierEval_apply]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [smul_eq_mul, mul_comm]
  have hbound_p := hp_bez ▸
    norm_bezierEval_sub_degreeElevateTo_controlPolygon_le hnm.le (fun j ↦ w j • r j) ht0 ht1
  have hbound_ω := hω_bez ▸
    norm_bezierEval_sub_degreeElevateTo_controlPolygon_le hnm.le w ht0 ht1
  have hRmax_nonneg : 0 ≤ Rmax :=
    (norm_nonneg (r 0)).trans (Finset.le_sup' (fun j ↦ ‖r j‖) (Finset.mem_univ 0))
  rw [hsplit]
  calc
    ‖ω⁻¹ • (p - p_tilde) + ((ω_tilde - ω) / (ω * ω_tilde)) • p_tilde‖
      ≤ ω⁻¹ * ‖p - p_tilde‖ + (‖ω - ω_tilde‖ / (ω * ω_tilde)) * ‖p_tilde‖ := by
        refine (norm_add_le _ _).trans_eq ?_
        rw [norm_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hω_pos.le),
          Real.norm_eq_abs, abs_div, abs_of_pos (mul_pos hω_pos hω_tilde_pos),
          abs_sub_comm, Real.norm_eq_abs]
    _ ≤ ω⁻¹ * ‖p - p_tilde‖ + (‖ω - ω_tilde‖ / (ω * ω_tilde)) * (ω_tilde * Rmax) := by
        have := norm_controlPolygon_elevate_smul_le hnm.le hw r ht0 ht1; gcongr
    _ = ω⁻¹ * (‖p - p_tilde‖ + ‖ω - ω_tilde‖ * Rmax) := by
        field_simp [hω_pos.ne', hω_tilde_pos.ne']
    _ ≤ wmin⁻¹ * (‖p - p_tilde‖ + ‖ω - ω_tilde‖ * Rmax) :=
        mul_le_mul_of_nonneg_right (inv_anti₀ hwmin_pos hω_ge) (by positivity)
    _ ≤ wmin⁻¹ *
          ((((n * (n - 1) : ℕ) : ℝ) / ((m * (m - 1) : ℕ) : ℝ)) *
            nairnConstant m * maxSecondDiff n (fun j ↦ w j • r j) +
          (((n * (n - 1) : ℕ) : ℝ) / ((m * (m - 1) : ℕ) : ℝ)) *
            nairnConstant m * maxSecondDiff n w * Rmax) := by gcongr
    _ = (((n * (n - 1) : ℕ) : ℝ) / ((m * (m - 1) : ℕ) : ℝ)) * nairnConstant m *
          ((maxSecondDiff n (fun j ↦ w j • r j) + maxSecondDiff n w * Rmax) / wmin) := by
        field_simp [hwmin_pos.ne']

end RationalControlPolygon
end NumericalAnalysis
