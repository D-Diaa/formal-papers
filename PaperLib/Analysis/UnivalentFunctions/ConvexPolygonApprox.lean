module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Topology.Order.Compact

/-!
# Planar Convex-Polygon Outer Approximation in `ℂ`

This module defines non-degenerate bounded convex polygons in `ℂ` as irredundant intersections of
`m ≥ 3` closed half-planes (`Complex.ConvexHalfPlanePolygon`), proves their topological and local
boundary-geometry properties (open-edge half-planes and vertex exterior sectors), and establishes
an outer polygonal approximation theorem for nonempty compact convex subsets of `ℂ`
(`Complex.exists_convexHalfPlanePolygon_approx`).

All proofs use standard Lean axioms only.
-/

public section

namespace Complex

/-- A non-degenerate bounded convex polygon in `ℂ` presented as an irredundant intersection of
`numSides ≥ 3` closed half-planes with cyclic outward normal angles and vertices. -/
structure ConvexHalfPlanePolygon where
  /-- Number of sides (at least 3). -/
  numSides : ℕ
  /-- At least 3 sides. -/
  three_le : 3 ≤ numSides
  /-- Outward unit normal angles in `[0, 2π)`, strictly increasing. -/
  angle : Fin numSides → ℝ
  /-- Offsets of the supporting half-planes `Re(exp(-i * angle k) * w) ≤ offset k`. -/
  offset : Fin numSides → ℝ
  /-- Vertices `vertex k` where side `k - 1` meets side `k`. -/
  vertex : Fin numSides → ℂ
  /-- Angles lie in `[0, 2π)`. -/
  angle_mem_Ico : ∀ k, angle k ∈ Set.Ico (0 : ℝ) (2 * Real.pi)
  /-- Angles are strictly increasing. -/
  angle_strictMono : StrictMono angle
  /-- Consecutive cyclic outward-normal angle gaps lie in `(0, π)`. -/
  angleGap_mem_Ioo : ∀ k : Fin numSides,
    (if k.val = 0 then angle k + 2 * Real.pi - angle ⟨numSides - 1, by omega⟩
     else angle k - angle ⟨k.val - 1, by omega⟩) ∈ Set.Ioo (0 : ℝ) Real.pi
  /-- The vertices are pairwise distinct. -/
  vertex_injective : Function.Injective vertex
  /-- Nonempty open interior. -/
  exists_interior : ∃ a : ℂ, ∀ k : Fin numSides,
    (Complex.exp (-(angle k : ℂ) * Complex.I) * a).re < offset k
  /-- Vertex `k` lies on boundary line `k - 1`. -/
  vertex_on_prev : ∀ k : Fin numSides,
    (Complex.exp (-(angle ⟨(k.val + numSides - 1) % numSides, Nat.mod_lt _ (by omega)⟩ : ℂ) *
      Complex.I) * vertex k).re =
      offset ⟨(k.val + numSides - 1) % numSides, Nat.mod_lt _ (by omega)⟩
  /-- Vertex `k` lies on boundary line `k`. -/
  vertex_on_curr : ∀ k : Fin numSides,
    (Complex.exp (-(angle k : ℂ) * Complex.I) * vertex k).re = offset k
  /-- Vertex `k` lies strictly inside all other half-planes. -/
  vertex_strict_other : ∀ k j : Fin numSides,
    j ≠ k → j ≠ ⟨(k.val + numSides - 1) % numSides, Nat.mod_lt _ (by omega)⟩ →
    (Complex.exp (-(angle j : ℂ) * Complex.I) * vertex k).re < offset j

namespace ConvexHalfPlanePolygon

/-- Cyclic predecessor index `k - 1 mod numSides`. -/
def prevIdx (P : ConvexHalfPlanePolygon) (k : Fin P.numSides) : Fin P.numSides :=
  ⟨(k.val + P.numSides - 1) % P.numSides, Nat.mod_lt _ (by have := P.three_le; omega)⟩

/-- Unfolding lemma for `prevIdx`. -/
theorem prevIdx_def (P : ConvexHalfPlanePolygon) (k : Fin P.numSides) :
    P.prevIdx k =
      ⟨(k.val + P.numSides - 1) % P.numSides, Nat.mod_lt _ (by have := P.three_le; omega)⟩ := by
  rfl

/-- Value of `prevIdx`. -/
@[simp]
theorem prevIdx_val (P : ConvexHalfPlanePolygon) (k : Fin P.numSides) :
    (P.prevIdx k).val = (k.val + P.numSides - 1) % P.numSides := by
  rfl

/-- Cyclic successor index `k + 1 mod numSides`. -/
def nextIdx (P : ConvexHalfPlanePolygon) (k : Fin P.numSides) : Fin P.numSides :=
  ⟨(k.val + 1) % P.numSides, Nat.mod_lt _ (by have := P.three_le; omega)⟩

/-- Unfolding lemma for `nextIdx`. -/
theorem nextIdx_def (P : ConvexHalfPlanePolygon) (k : Fin P.numSides) :
    P.nextIdx k = ⟨(k.val + 1) % P.numSides, Nat.mod_lt _ (by have := P.three_le; omega)⟩ := by
  rfl

/-- Value of `nextIdx`. -/
@[simp]
theorem nextIdx_val (P : ConvexHalfPlanePolygon) (k : Fin P.numSides) :
    (P.nextIdx k).val = (k.val + 1) % P.numSides := by
  rfl

/-- Cyclic outward-normal angle gap at vertex `k` (between side `k - 1` and side `k`). -/
noncomputable def angleGap (P : ConvexHalfPlanePolygon) (k : Fin P.numSides) : ℝ :=
  if k.val = 0 then
    P.angle k + 2 * Real.pi - P.angle ⟨P.numSides - 1, by have := P.three_le; omega⟩
  else
    P.angle k - P.angle ⟨k.val - 1, by omega⟩

/-- Unfolding lemma for `angleGap`. -/
theorem angleGap_def (P : ConvexHalfPlanePolygon) (k : Fin P.numSides) :
    P.angleGap k =
      if k.val = 0 then
        P.angle k + 2 * Real.pi - P.angle ⟨P.numSides - 1, by have := P.three_le; omega⟩
      else
        P.angle k - P.angle ⟨k.val - 1, by omega⟩ := by
  rfl

/-- The cyclic angle gap at every vertex lies in `(0, π)`. -/
theorem angleGap_mem (P : ConvexHalfPlanePolygon) (k : Fin P.numSides) :
    P.angleGap k ∈ Set.Ioo (0 : ℝ) Real.pi :=
  P.angleGap_mem_Ioo k

/-- Outward unit normal vector of side `k`. -/
noncomputable def normal (P : ConvexHalfPlanePolygon) (k : Fin P.numSides) : ℂ :=
  Complex.exp ((P.angle k : ℂ) * Complex.I)

/-- Unfolding lemma for `normal`. -/
theorem normal_def (P : ConvexHalfPlanePolygon) (k : Fin P.numSides) :
    P.normal k = Complex.exp ((P.angle k : ℂ) * Complex.I) := by
  rfl

/-- Closed convex polygon as the intersection of its supporting closed half-planes. -/
def polySet (P : ConvexHalfPlanePolygon) : Set ℂ :=
  {w : ℂ | ∀ k : Fin P.numSides,
    (Complex.exp (-(P.angle k : ℂ) * Complex.I) * w).re ≤ P.offset k}

/-- Unfolding lemma for `polySet`. -/
theorem polySet_def (P : ConvexHalfPlanePolygon) :
    P.polySet = {w : ℂ | ∀ k : Fin P.numSides,
      (Complex.exp (-(P.angle k : ℂ) * Complex.I) * w).re ≤ P.offset k} := by
  rfl

/-- Membership characterization for `polySet`. -/
@[simp]
theorem mem_polySet (P : ConvexHalfPlanePolygon) (w : ℂ) :
    w ∈ P.polySet ↔
      ∀ k : Fin P.numSides,
        (Complex.exp (-(P.angle k : ℂ) * Complex.I) * w).re ≤ P.offset k := by
  rfl

/-- Open interior of the convex polygon as the intersection of its strict half-planes. -/
def openSet (P : ConvexHalfPlanePolygon) : Set ℂ :=
  {w : ℂ | ∀ k : Fin P.numSides,
    (Complex.exp (-(P.angle k : ℂ) * Complex.I) * w).re < P.offset k}

/-- Unfolding lemma for `openSet`. -/
theorem openSet_def (P : ConvexHalfPlanePolygon) :
    P.openSet = {w : ℂ | ∀ k : Fin P.numSides,
      (Complex.exp (-(P.angle k : ℂ) * Complex.I) * w).re < P.offset k} := by
  rfl

/-- Membership characterization for `openSet`. -/
@[simp]
theorem mem_openSet (P : ConvexHalfPlanePolygon) (w : ℂ) :
    w ∈ P.openSet ↔
      ∀ k : Fin P.numSides,
        (Complex.exp (-(P.angle k : ℂ) * Complex.I) * w).re < P.offset k := by
  rfl

/-! ### Internal Arithmetic and Trigonometric Helpers -/

private lemma exp_add_2pi (z : ℂ) : Complex.exp (z + 2 * Real.pi * Complex.I) = Complex.exp z := by
  rw [Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]

private lemma exp_sub_2pi (z : ℂ) : Complex.exp (z - 2 * Real.pi * Complex.I) = Complex.exp z := by
  rw [sub_eq_add_neg, Complex.exp_add, Complex.exp_neg, Complex.exp_two_pi_mul_I, inv_one, mul_one]

private lemma re_exp_neg (θ : ℝ) (w : ℂ) :
    (Complex.exp (-(θ : ℂ) * Complex.I) * w).re = Real.cos θ * w.re + Real.sin θ * w.im := by
  rw [show -(θ : ℂ) * Complex.I = ((-θ : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.mul_re,
    Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, Real.cos_neg, Real.sin_neg]
  ring

private lemma re_exp_neg_polar (α ψ r : ℝ) :
    (Complex.exp (-(α : ℂ) * Complex.I) *
      ((r : ℂ) * Complex.exp ((ψ : ℂ) * Complex.I))).re = r * Real.cos (ψ - α) := by
  have h1 : Complex.exp (-(α : ℂ) * Complex.I) * ((r : ℂ) * Complex.exp ((ψ : ℂ) * Complex.I)) =
      (r : ℂ) * Complex.exp (((ψ - α : ℝ) : ℂ) * Complex.I) := by
    rw [mul_left_comm, ← Complex.exp_add]; congr 2; push_cast; ring
  rw [h1, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.exp_ofReal_mul_I_re]
  ring

private lemma re_exp_neg_I_exp (α β : ℝ) :
    (Complex.exp (-(α : ℂ) * Complex.I) * (Complex.I * Complex.exp ((β : ℂ) * Complex.I))).re =
      -Real.sin (β - α) := by
  have h1 : Complex.exp (-(α : ℂ) * Complex.I) * (Complex.I * Complex.exp ((β : ℂ) * Complex.I)) =
      Complex.I * Complex.exp (((β - α : ℝ) : ℂ) * Complex.I) := by
    rw [mul_left_comm, ← Complex.exp_add]; congr 2; push_cast; ring
  rw [h1, Complex.I_mul_re, Complex.exp_ofReal_mul_I_im]

private lemma re_exp_neg_smul_add (θ a b : ℝ) (z w : ℂ) :
    (Complex.exp (-(θ : ℂ) * Complex.I) * (a • z + b • w)).re =
      a * (Complex.exp (-(θ : ℂ) * Complex.I) * z).re +
        b * (Complex.exp (-(θ : ℂ) * Complex.I) * w).re := by
  simp only [Complex.real_smul, mul_add, Complex.add_re]
  rw [mul_left_comm _ (a : ℂ), mul_left_comm _ (b : ℂ), Complex.mul_re, Complex.mul_re]
  simp

private lemma polar_angle (w : ℂ) :
    ∃ ψ ∈ Set.Ico (0 : ℝ) (2 * Real.pi),
      w = (‖w‖ : ℂ) * Complex.exp ((ψ : ℂ) * Complex.I) := by
  refine ⟨if 0 ≤ w.arg then w.arg else w.arg + 2 * Real.pi, ?_, ?_⟩
  · have harg := Complex.arg_mem_Ioc w
    split_ifs with h
    · exact ⟨h, by linarith [harg.2, Real.pi_pos]⟩
    · exact ⟨by linarith [harg.1, Real.pi_pos], by linarith⟩
  · split_ifs with h
    · exact (Complex.norm_mul_exp_arg_mul_I w).symm
    · rw [show (((w.arg + 2 * Real.pi : ℝ) : ℂ) * Complex.I) =
          (w.arg : ℂ) * Complex.I + 2 * Real.pi * Complex.I by push_cast; ring, exp_add_2pi]
      exact (Complex.norm_mul_exp_arg_mul_I w).symm

private lemma prevIdx_eq_ite (P : ConvexHalfPlanePolygon) (k : Fin P.numSides) :
    P.prevIdx k =
      if k.val = 0 then ⟨P.numSides - 1, by have := P.three_le; omega⟩
      else ⟨k.val - 1, by omega⟩ := by
  ext; have h3 := P.three_le; have hk := k.isLt; simp only [prevIdx_val]
  split_ifs with h0
  · rw [h0, zero_add, Nat.mod_eq_of_lt (by omega)]
  · rw [show k.val + P.numSides - 1 = (k.val - 1) + P.numSides by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

private lemma nextIdx_eq_ite (P : ConvexHalfPlanePolygon) (k : Fin P.numSides) :
    P.nextIdx k =
      if h : k.val + 1 < P.numSides then ⟨k.val + 1, h⟩ else ⟨0, by have := P.three_le; omega⟩ := by
  ext; have h3 := P.three_le; have hk := k.isLt; simp only [nextIdx_val]
  split_ifs with h
  · exact Nat.mod_eq_of_lt h
  · rw [show k.val + 1 = P.numSides by omega, Nat.mod_self]

private lemma prevIdx_nextIdx (P : ConvexHalfPlanePolygon) (k : Fin P.numSides) :
    P.prevIdx (P.nextIdx k) = k := by
  ext; rw [prevIdx_eq_ite, nextIdx_eq_ite]; have := P.three_le; have := k.isLt
  split_ifs <;> simp_all; omega

private lemma prevIdx_ne_self (P : ConvexHalfPlanePolygon) (k : Fin P.numSides) :
    P.prevIdx k ≠ k := by
  intro h; have hv := congrArg Fin.val h; rw [prevIdx_eq_ite] at hv
  have := P.three_le; have := k.isLt; split_ifs at hv <;> simp_all <;> omega

private lemma prevIdx_ne_nextIdx (P : ConvexHalfPlanePolygon) (k : Fin P.numSides) :
    P.prevIdx k ≠ P.nextIdx k := by
  intro h; have hv := congrArg Fin.val h; rw [prevIdx_eq_ite, nextIdx_eq_ite] at hv
  have := P.three_le; have := k.isLt; split_ifs at hv <;> simp_all <;> omega

private lemma vertex_on_prev' (P : ConvexHalfPlanePolygon) (k : Fin P.numSides) :
    (Complex.exp (-(P.angle (P.prevIdx k) : ℂ) * Complex.I) * P.vertex k).re =
      P.offset (P.prevIdx k) := by
  rw [prevIdx_def]; exact P.vertex_on_prev k

private lemma vertex_strict_other' (P : ConvexHalfPlanePolygon) (k j : Fin P.numSides)
    (h1 : j ≠ k) (h2 : j ≠ P.prevIdx k) :
    (Complex.exp (-(P.angle j : ℂ) * Complex.I) * P.vertex k).re < P.offset j := by
  rw [prevIdx_def] at h2; exact P.vertex_strict_other k j h1 h2

/-! ### Topological and Geometric Properties -/

/-- The closed polygon `P.polySet` is convex. -/
theorem isConvex_polySet (P : ConvexHalfPlanePolygon) : Convex ℝ P.polySet := by
  intro x hx y hy a b ha hb hab
  rw [mem_polySet] at hx hy ⊢; intro k
  rw [re_exp_neg_smul_add]
  have h1 := mul_le_mul_of_nonneg_left (hx k) ha
  have h2 := mul_le_mul_of_nonneg_left (hy k) hb
  calc a * (Complex.exp (-(P.angle k : ℂ) * Complex.I) * x).re +
        b * (Complex.exp (-(P.angle k : ℂ) * Complex.I) * y).re
      ≤ a * P.offset k + b * P.offset k := add_le_add h1 h2
    _ = P.offset k := by linear_combination hab * P.offset k

/-- The open interior `P.openSet` is convex. -/
theorem isConvex_openSet (P : ConvexHalfPlanePolygon) : Convex ℝ P.openSet := by
  intro x hx y hy a b ha hb hab
  rw [mem_openSet] at hx hy ⊢; intro k
  rw [re_exp_neg_smul_add]
  by_cases ha0 : a = 0
  · subst ha0; have hb1 : b = 1 := by linarith
    subst hb1; simpa using hy k
  · have h1 := mul_lt_mul_of_pos_left (hx k) (lt_of_le_of_ne ha (Ne.symm ha0))
    have h2 := mul_le_mul_of_nonneg_left (le_of_lt (hy k)) hb
    have hsum : a * P.offset k + b * P.offset k = P.offset k := by
      linear_combination hab * P.offset k
    linarith

/-- The open interior `P.openSet` is open in `ℂ`. -/
theorem isOpen_openSet (P : ConvexHalfPlanePolygon) : IsOpen P.openSet := by
  have hEq : P.openSet = ⋂ k : Fin P.numSides,
      {w : ℂ | (Complex.exp (-(P.angle k : ℂ) * Complex.I) * w).re < P.offset k} := by
    ext w; simp [mem_openSet]
  rw [hEq]
  exact isOpen_iInter_of_finite fun _ ↦
    isOpen_lt (Complex.continuous_re.comp (continuous_const.mul continuous_id)) continuous_const

/-- The closed polygon `P.polySet` is closed in `ℂ`. -/
theorem isClosed_polySet (P : ConvexHalfPlanePolygon) : IsClosed P.polySet := by
  have hEq : P.polySet = ⋂ k : Fin P.numSides,
      {w : ℂ | (Complex.exp (-(P.angle k : ℂ) * Complex.I) * w).re ≤ P.offset k} := by
    ext w; simp [mem_polySet]
  rw [hEq]
  exact isClosed_iInter fun _ ↦
    isClosed_le (Complex.continuous_re.comp (continuous_const.mul continuous_id)) continuous_const

private lemma exists_angle_close (P : ConvexHalfPlanePolygon) {gmax : ℝ}
    (hg : ∀ k : Fin P.numSides, P.angleGap k ≤ gmax) {ψ : ℝ}
    (hψ : ψ ∈ Set.Ico (0 : ℝ) (2 * Real.pi)) :
    ∃ k : Fin P.numSides, ∃ t : ℝ, |t| ≤ gmax / 2 ∧
      Real.cos (ψ - P.angle k) = Real.cos t := by
  have h3 := P.three_le
  let k0 : Fin P.numSides := ⟨0, by omega⟩
  let kl : Fin P.numSides := ⟨P.numSides - 1, by omega⟩
  have hg0 : P.angle k0 + 2 * Real.pi - P.angle kl ≤ gmax := by
    simpa [angleGap_def, k0, kl] using hg k0
  by_cases hlow : ψ < P.angle k0
  · by_cases hmid : P.angle k0 - ψ ≤ gmax / 2
    · exact ⟨k0, ψ - P.angle k0, abs_le.mpr ⟨by linarith, by linarith⟩, rfl⟩
    · refine ⟨kl, ψ + 2 * Real.pi - P.angle kl,
        abs_le.mpr ⟨by linarith [hψ.1, (P.angle_mem_Ico kl).2], by linarith⟩, ?_⟩
      rw [show ψ + 2 * Real.pi - P.angle kl = (ψ - P.angle kl) + 2 * Real.pi by ring,
        Real.cos_add_two_pi]
  · push Not at hlow
    by_cases hhi : P.angle kl ≤ ψ
    · by_cases hmid : ψ - P.angle kl ≤ gmax / 2
      · exact ⟨kl, ψ - P.angle kl, abs_le.mpr ⟨by linarith, by linarith⟩, rfl⟩
      · refine ⟨k0, ψ - (P.angle k0 + 2 * Real.pi),
          abs_le.mpr ⟨by linarith, by linarith [hψ.2, (P.angle_mem_Ico k0).1]⟩, ?_⟩
        rw [show ψ - (P.angle k0 + 2 * Real.pi) = (ψ - P.angle k0) - 2 * Real.pi by ring,
          Real.cos_sub_two_pi]
    · push Not at hhi
      let S := Finset.univ.filter (fun k : Fin P.numSides ↦ P.angle k ≤ ψ)
      have hSne : S.Nonempty := ⟨k0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlow⟩⟩
      let k := S.max' hSne
      have hk_le : P.angle k ≤ ψ := (Finset.mem_filter.mp (S.max'_mem hSne)).2
      have hk_lt : k.val < P.numSides - 1 := by
        by_contra hge; have heq : k = kl := Fin.ext (by have := k.isLt; simp [kl]; omega)
        rw [heq] at hk_le; linarith
      let kn : Fin P.numSides := ⟨k.val + 1, by omega⟩
      have hkn_gt : ψ < P.angle kn := by
        by_contra hle; push Not at hle
        have hle' : kn.val ≤ k.val := S.le_max' kn (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩)
        simp [kn] at hle'
      have hgap : P.angle kn - P.angle k ≤ gmax := by
        have := hg kn
        have hpred : (⟨kn.val - 1, by omega⟩ : Fin P.numSides) = k := Fin.ext (by simp [kn])
        simpa [angleGap_def, show kn.val ≠ 0 by simp [kn], hpred] using this
      by_cases hmid : ψ - P.angle k ≤ gmax / 2
      · exact ⟨k, ψ - P.angle k, abs_le.mpr ⟨by linarith, by linarith⟩, rfl⟩
      · exact ⟨kn, ψ - P.angle kn, abs_le.mpr ⟨by linarith, by linarith⟩, rfl⟩

/-- The closed polygon `P.polySet` is bounded in `ℂ`. -/
theorem isBounded_polySet (P : ConvexHalfPlanePolygon) : Bornology.IsBounded P.polySet := by
  have hne : (Finset.univ : Finset (Fin P.numSides)).Nonempty :=
    ⟨⟨0, by have := P.three_le; omega⟩, Finset.mem_univ _⟩
  obtain ⟨km, _, hkm⟩ := Finset.exists_max_image Finset.univ P.angleGap hne
  set gmax := P.angleGap km
  have hg := P.angleGap_mem km
  have hc_pos : 0 < Real.cos (gmax / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hg.1, Real.pi_pos], by linarith [hg.2]⟩
  obtain ⟨kc, _, hkc⟩ := Finset.exists_max_image Finset.univ P.offset hne
  set C : ℝ := max (P.offset kc) 0
  rw [Metric.isBounded_iff_subset_closedBall (0 : ℂ)]
  refine ⟨C / Real.cos (gmax / 2), fun w hw ↦ ?_⟩
  simp only [Metric.mem_closedBall, dist_zero_right]
  obtain ⟨ψ, hψ, hw_pol⟩ := polar_angle w
  obtain ⟨k, t, ht, hcos⟩ := exists_angle_close P (fun j ↦ hkm j (Finset.mem_univ j)) hψ
  have hre : (Complex.exp (-(P.angle k : ℂ) * Complex.I) * w).re = ‖w‖ * Real.cos t := by
    conv_lhs => rw [hw_pol]
    rw [re_exp_neg_polar, hcos]
  have hcos_ge : Real.cos (gmax / 2) ≤ Real.cos t := by
    rw [← Real.cos_abs t]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg t) (by linarith [hg.2, Real.pi_pos]) ht
  have hle1 : ‖w‖ * Real.cos (gmax / 2) ≤ ‖w‖ * Real.cos t :=
    mul_le_mul_of_nonneg_left hcos_ge (norm_nonneg w)
  have hle2 : ‖w‖ * Real.cos t ≤ C := by
    rw [← hre]
    exact ((mem_polySet P w).mp hw k).trans
      ((hkc k (Finset.mem_univ k)).trans (le_max_left _ _))
  rw [le_div_iff₀ hc_pos]; linarith

/-- The closed polygon `P.polySet` is compact in `ℂ`. -/
theorem isCompact_polySet (P : ConvexHalfPlanePolygon) : IsCompact P.polySet :=
  Metric.isCompact_of_isClosed_isBounded P.isClosed_polySet P.isBounded_polySet

/-- The closure of `P.openSet` equals `P.polySet`. -/
theorem closure_openSet (P : ConvexHalfPlanePolygon) : closure P.openSet = P.polySet := by
  apply Set.Subset.antisymm
  · exact closure_minimal (fun w hw k ↦ le_of_lt ((mem_openSet P w).mp hw k)) P.isClosed_polySet
  · intro w hw
    obtain ⟨a, ha⟩ := P.exists_interior
    rw [Metric.mem_closure_iff]
    intro ε hε
    let t : ℝ := min 1 (ε / (2 * (‖a - w‖ + 1)))
    have ht_pos : 0 < t := lt_min zero_lt_one (div_pos hε (by positivity))
    have ht_le : t ≤ 1 := min_le_left _ _
    refine ⟨(1 - t) • w + t • a, (mem_openSet P _).mpr fun k ↦ ?_, ?_⟩
    · rw [re_exp_neg_smul_add]
      have h1 := mul_le_mul_of_nonneg_left ((mem_polySet P w).mp hw k) (by linarith : 0 ≤ 1 - t)
      have h2 := mul_lt_mul_of_pos_left (ha k) ht_pos
      linarith
    · rw [dist_eq_norm, show w - ((1 - t) • w + t • a) = -(t • (a - w)) by
        simp only [Complex.real_smul]; push_cast; ring,
        norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos ht_pos]
      have hpos : 0 < ‖a - w‖ + 1 := by positivity
      calc t * ‖a - w‖ ≤ (ε / (2 * (‖a - w‖ + 1))) * ‖a - w‖ :=
            mul_le_mul_of_nonneg_right (min_le_right _ _) (norm_nonneg _)
        _ < (ε / (2 * (‖a - w‖ + 1))) * (‖a - w‖ + 1) := by gcongr; linarith
        _ = ε / 2 := by field_simp
        _ < ε := half_lt_self hε

/-- The topological frontier of `P.openSet` is `P.polySet \ P.openSet`. -/
theorem frontier_openSet (P : ConvexHalfPlanePolygon) :
    frontier P.openSet = P.polySet \ P.openSet := by
  rw [frontier, P.closure_openSet, P.isOpen_openSet.interior_eq]

/-- Every vertex of `P` lies on the frontier of `P.openSet`. -/
theorem vertex_mem_frontier (P : ConvexHalfPlanePolygon) (k : Fin P.numSides) :
    P.vertex k ∈ frontier P.openSet := by
  rw [P.frontier_openSet]
  refine ⟨(mem_polySet P _).mpr fun j ↦ ?_, fun h ↦ ?_⟩
  · by_cases hjk : j = k
    · subst hjk; exact le_of_eq (P.vertex_on_curr j)
    · by_cases hjp : j = P.prevIdx k
      · subst hjp; exact le_of_eq (P.vertex_on_prev' k)
      · exact le_of_lt (P.vertex_strict_other' k j hjk hjp)
  · have hk := (mem_openSet P _).mp h k; rw [P.vertex_on_curr k] at hk; exact lt_irrefl _ hk

private lemma midpoint_edge_props (P : ConvexHalfPlanePolygon) (k : Fin P.numSides) :
    let m : ℂ := (1 / 2 : ℝ) • P.vertex k + (1 / 2 : ℝ) • P.vertex (P.nextIdx k)
    (Complex.exp (-(P.angle k : ℂ) * Complex.I) * m).re = P.offset k ∧
    ∀ j : Fin P.numSides, j ≠ k →
      (Complex.exp (-(P.angle j : ℂ) * Complex.I) * m).re < P.offset j := by
  intro m
  have hvp : (Complex.exp (-(P.angle k : ℂ) * Complex.I) * P.vertex (P.nextIdx k)).re =
      P.offset k := by
    simpa [P.prevIdx_nextIdx k] using P.vertex_on_prev' (P.nextIdx k)
  refine ⟨by rw [re_exp_neg_smul_add, P.vertex_on_curr k, hvp]; ring, fun j hjk ↦ ?_⟩
  rw [re_exp_neg_smul_add]
  have h1 := (mem_polySet P _).mp (P.frontier_openSet ▸ P.vertex_mem_frontier k).1 j
  have h2 := (mem_polySet P _).mp (P.frontier_openSet ▸ P.vertex_mem_frontier (P.nextIdx k)).1 j
  by_cases hjp : j = P.prevIdx k
  · have hlt2 := P.vertex_strict_other' (P.nextIdx k) j (hjp ▸ P.prevIdx_ne_nextIdx k)
      (by rwa [P.prevIdx_nextIdx])
    linarith
  · linarith [P.vertex_strict_other' k j hjk hjp]

/-- There exists a frontier point of `P` distinct from every vertex. -/
theorem exists_edge_point (P : ConvexHalfPlanePolygon) :
    ∃ w₀ ∈ frontier P.openSet, ∀ k, w₀ ≠ P.vertex k := by
  let k0 : Fin P.numSides := ⟨0, by have := P.three_le; omega⟩
  let m : ℂ := (1 / 2 : ℝ) • P.vertex k0 + (1 / 2 : ℝ) • P.vertex (P.nextIdx k0)
  obtain ⟨heq, hlt⟩ := midpoint_edge_props P k0
  refine ⟨m, P.frontier_openSet ▸ ⟨(mem_polySet P _).mpr fun j ↦
      if h : j = k0 then h ▸ le_of_eq heq else le_of_lt (hlt j h),
      fun h ↦ lt_irrefl _ (heq ▸ (mem_openSet P _).mp h k0)⟩, fun k hmk ↦ ?_⟩
  by_cases hkk0 : k = k0
  · subst hkk0
    have hp := P.vertex_on_prev' k0; rw [← hmk] at hp
    exact ne_of_lt (hlt (P.prevIdx k0) (P.prevIdx_ne_self k0)) hp
  · have hc := P.vertex_on_curr k; rw [← hmk] at hc
    exact ne_of_lt (hlt k hkk0) hc

/-! ### Frontier Classification and Local Boundary Straightening -/

private lemma sin_linear_comb_re (α β γ : ℝ) (z : ℂ) :
    Real.sin (β - α) * (Complex.exp (-(γ : ℂ) * Complex.I) * z).re =
      Real.sin (β - γ) * (Complex.exp (-(α : ℂ) * Complex.I) * z).re +
        Real.sin (γ - α) * (Complex.exp (-(β : ℂ) * Complex.I) * z).re := by
  simp only [re_exp_neg]
  have hc : Real.sin (β - α) * Real.cos γ =
      Real.sin (β - γ) * Real.cos α + Real.sin (γ - α) * Real.cos β := by
    simp only [Real.sin_sub]; ring
  have hs : Real.sin (β - α) * Real.sin γ =
      Real.sin (β - γ) * Real.sin α + Real.sin (γ - α) * Real.sin β := by
    simp only [Real.sin_sub]; ring
  linear_combination z.re * hc + z.im * hs

private lemma eq_of_re_exp_eq {α β : ℝ} (hsin : Real.sin (β - α) ≠ 0) {z : ℂ}
    (h1 : (Complex.exp (-(α : ℂ) * Complex.I) * z).re = 0)
    (h2 : (Complex.exp (-(β : ℂ) * Complex.I) * z).re = 0) : z = 0 := by
  have hre : Real.sin (β - α) * z.re = 0 := by
    have h := sin_linear_comb_re α β 0 z
    rwa [h1, h2, mul_zero, mul_zero, add_zero, Complex.ofReal_zero, neg_zero, zero_mul,
      Complex.exp_zero, one_mul] at h
  have him : Real.sin (β - α) * z.im = 0 := by
    have := sin_linear_comb_re α β (Real.pi / 2) z
    rwa [h1, h2, mul_zero, mul_zero, add_zero, re_exp_neg, Real.cos_pi_div_two, Real.sin_pi_div_two,
      zero_mul, one_mul, zero_add] at this
  exact Complex.ext ((mul_eq_zero.mp hre).resolve_left hsin)
    ((mul_eq_zero.mp him).resolve_left hsin)

private lemma sin_angle_sub_prev_pos (P : ConvexHalfPlanePolygon) (k : Fin P.numSides) :
    0 < Real.sin (P.angle k - P.angle (P.prevIdx k)) := by
  have hg := P.angleGap_mem k; rw [angleGap_def] at hg; rw [prevIdx_eq_ite]
  split_ifs at hg ⊢ with h0
  · rw [show P.angle k - P.angle ⟨P.numSides - 1, by have := P.three_le; omega⟩ =
        (P.angle k + 2 * Real.pi - P.angle ⟨P.numSides - 1, by have := P.three_le; omega⟩) -
          2 * Real.pi by ring, Real.sin_sub_two_pi]
    exact Real.sin_pos_of_pos_of_lt_pi hg.1 hg.2
  · exact Real.sin_pos_of_pos_of_lt_pi hg.1 hg.2

private lemma no_strict_between_active (P : ConvexHalfPlanePolygon) {w : ℂ} (hw : w ∈ P.polySet)
    {i j m : Fin P.numSides} {α β γ : ℝ}
    (hi : (Complex.exp (-(P.angle i : ℂ) * Complex.I) * w).re = P.offset i)
    (hj : (Complex.exp (-(P.angle j : ℂ) * Complex.I) * w).re = P.offset j)
    (hα : Complex.exp (-(α : ℂ) * Complex.I) = Complex.exp (-(P.angle i : ℂ) * Complex.I))
    (hβ : Complex.exp (-(β : ℂ) * Complex.I) = Complex.exp (-(P.angle j : ℂ) * Complex.I))
    (hγ : Complex.exp (-(γ : ℂ) * Complex.I) = Complex.exp (-(P.angle m : ℂ) * Complex.I))
    (hαγ : α < γ) (hγβ : γ < β) (hbaπ : β - α < Real.pi) (hmi : m ≠ i) (hmj : m ≠ j) : False := by
  let x : ℂ := (1 / 2 : ℝ) • P.vertex m + (1 / 2 : ℝ) • P.vertex (P.nextIdx m)
  obtain ⟨hxm, hxo⟩ := midpoint_edge_props P m
  have hcomb := sin_linear_comb_re α β γ (w - x)
  rw [hα, hβ, hγ] at hcomb
  have hdm : (Complex.exp (-(P.angle m : ℂ) * Complex.I) * (w - x)).re ≤ 0 := by
    rw [mul_sub, Complex.sub_re, hxm]; linarith [(mem_polySet P w).mp hw m]
  have hdi : 0 < (Complex.exp (-(P.angle i : ℂ) * Complex.I) * (w - x)).re := by
    rw [mul_sub, Complex.sub_re, hi]; linarith [hxo i (Ne.symm hmi)]
  have hdj : 0 < (Complex.exp (-(P.angle j : ℂ) * Complex.I) * (w - x)).re := by
    rw [mul_sub, Complex.sub_re, hj]; linarith [hxo j (Ne.symm hmj)]
  have hs1 := Real.sin_pos_of_pos_of_lt_pi (by linarith : 0 < β - α) hbaπ
  have hs2 := Real.sin_pos_of_pos_of_lt_pi (by linarith : 0 < β - γ) (by linarith)
  have hs3 := Real.sin_pos_of_pos_of_lt_pi (by linarith : 0 < γ - α) (by linarith)
  nlinarith

/-- Every frontier point of `P` is either a unique vertex `P.vertex k` or lies on a unique open
edge (attaining equality on a unique side `k` and strict inequality on all other sides). -/
theorem frontier_eq_union_edges (P : ConvexHalfPlanePolygon) {w : ℂ}
    (hw : w ∈ frontier P.openSet) :
    (∃! k : Fin P.numSides, w = P.vertex k) ∨
    (∃! k : Fin P.numSides,
      (Complex.exp (-(P.angle k : ℂ) * Complex.I) * w).re = P.offset k ∧
      ∀ j : Fin P.numSides, j ≠ k →
        (Complex.exp (-(P.angle j : ℂ) * Complex.I) * w).re < P.offset j) := by
  rw [P.frontier_openSet] at hw; obtain ⟨hw_poly, hw_not_open⟩ := hw
  simp only [mem_openSet, not_forall, not_lt] at hw_not_open
  obtain ⟨i, hi_ge⟩ := hw_not_open
  have hi : (Complex.exp (-(P.angle i : ℂ) * Complex.I) * w).re = P.offset i :=
    le_antisymm ((mem_polySet P w).mp hw_poly i) hi_ge
  by_cases hother : ∃ j : Fin P.numSides, j ≠ i ∧
      (Complex.exp (-(P.angle j : ℂ) * Complex.I) * w).re = P.offset j
  · left; obtain ⟨j, hji, hj⟩ := hother
    have hshift : ∀ θ : ℝ, Complex.exp (-((θ + 2 * Real.pi : ℝ) : ℂ) * Complex.I) =
        Complex.exp (-(θ : ℂ) * Complex.I) := fun θ ↦ by
      rw [show -((θ + 2 * Real.pi : ℝ) : ℂ) * Complex.I =
        -(θ : ℂ) * Complex.I - 2 * Real.pi * Complex.I by push_cast; ring, exp_sub_2pi]
    have hadj_ord : ∀ a b : Fin P.numSides, a.val < b.val →
        (Complex.exp (-(P.angle a : ℂ) * Complex.I) * w).re = P.offset a →
        (Complex.exp (-(P.angle b : ℂ) * Complex.I) * w).re = P.offset b →
        b = P.nextIdx a ∨ a = P.nextIdx b := fun a b hab ha hb ↦ by
      have hneπ : P.angle b - P.angle a ≠ Real.pi := by
        intro hpi; obtain ⟨c, hc⟩ := P.exists_interior
        have hba : Complex.exp (-(P.angle b : ℂ) * Complex.I) =
            -Complex.exp (-(P.angle a : ℂ) * Complex.I) := by
          have : (P.angle b : ℂ) = (P.angle a : ℂ) + Real.pi := by
            exact_mod_cast (by linarith : P.angle b = P.angle a + Real.pi)
          rw [this, show -((P.angle a : ℂ) + Real.pi) * Complex.I =
            -(P.angle a : ℂ) * Complex.I + -(Real.pi * Complex.I) by ring,
            Complex.exp_add, Complex.exp_neg, Complex.exp_pi_mul_I]; simp
        have hcb := hc b; rw [hba, neg_mul, Complex.neg_re] at hb hcb; linarith [hc a]
      rcases lt_or_gt_of_ne hneπ with hshort | hlong
      · left; by_contra hnb
        have hlt1 : a.val + 1 < b.val := by
          by_contra hge; apply hnb; rw [nextIdx_eq_ite]; ext
          have := b.isLt; simp [show a.val + 1 < P.numSides by omega]; omega
        let m : Fin P.numSides := ⟨a.val + 1, by have := b.isLt; omega⟩
        exact no_strict_between_active P hw_poly ha hb rfl rfl rfl
          (P.angle_strictMono (show a < m from Nat.lt_succ_self _))
          (P.angle_strictMono (show m < b from hlt1)) hshort
          (Fin.ne_of_val_ne (by simp [m])) (Fin.ne_of_val_ne (by simp [m]; omega))
      · right; by_contra hna
        by_cases hb_last : b.val + 1 < P.numSides
        · let m : Fin P.numSides := ⟨b.val + 1, hb_last⟩
          exact no_strict_between_active P hw_poly hb ha rfl (hshift _) rfl
            (P.angle_strictMono (show b < m from Nat.lt_succ_self _))
            (by linarith [(P.angle_mem_Ico m).2, (P.angle_mem_Ico a).1]) (by linarith)
            (Fin.ne_of_val_ne (by simp [m])) (Fin.ne_of_val_ne (by simp [m]; omega))
        · have hb_eq : b.val = P.numSides - 1 := by have := b.isLt; omega
          have ha_pos : 0 < a.val := by
            by_contra h0; apply hna; rw [nextIdx_eq_ite]; ext
            have := P.three_le; simp [show ¬(b.val + 1 < P.numSides) by omega]; omega
          let m : Fin P.numSides := ⟨0, by have := P.three_le; omega⟩
          exact no_strict_between_active P hw_poly (m := m) hb ha rfl (hshift _) (hshift _)
            (by linarith [(P.angle_mem_Ico m).1, (P.angle_mem_Ico b).2])
            (by linarith [P.angle_strictMono (show m < a from ha_pos)]) (by linarith)
            (Fin.ne_of_val_ne (by simp [m]; omega)) (Fin.ne_of_val_ne (by simp [m]; omega))
    have hadj : j = P.nextIdx i ∨ i = P.nextIdx j := by
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hji) with hlt | hgt
      · exact (hadj_ord j i hlt hj hi).symm
      · exact hadj_ord i j hgt hi hj
    have hsolve : ∀ k : Fin P.numSides,
        (Complex.exp (-(P.angle (P.prevIdx k) : ℂ) * Complex.I) * w).re = P.offset (P.prevIdx k) →
        (Complex.exp (-(P.angle k : ℂ) * Complex.I) * w).re = P.offset k →
        ∃! r : Fin P.numSides, w = P.vertex r := fun k hp hc ↦ by
      have hw_eq : w = P.vertex k := sub_eq_zero.mp (eq_of_re_exp_eq
        (ne_of_gt (sin_angle_sub_prev_pos P k))
        (by rw [mul_sub, Complex.sub_re, hp, P.vertex_on_prev' k, sub_self])
        (by rw [mul_sub, Complex.sub_re, hc, P.vertex_on_curr k, sub_self]))
      exact ⟨k, hw_eq, fun r hr ↦ P.vertex_injective (hr.symm.trans hw_eq)⟩
    rcases hadj with rfl | rfl
    · exact hsolve (P.nextIdx i) (by rwa [P.prevIdx_nextIdx]) hj
    · exact hsolve (P.nextIdx j) (by rwa [P.prevIdx_nextIdx]) hi
  · right; push Not at hother
    refine ⟨i, ⟨hi, fun j hji ↦ lt_of_le_of_ne ((mem_polySet P w).mp hw_poly j) (hother j hji)⟩,
      fun k ⟨hk, _⟩ ↦ by by_contra hki; exact hother k hki hk⟩

private lemma exists_ball_strict_others (P : ConvexHalfPlanePolygon) (w₀ : ℂ)
    (S : Finset (Fin P.numSides))
    (hS : ∀ j ∉ S, (Complex.exp (-(P.angle j : ℂ) * Complex.I) * w₀).re < P.offset j) :
    ∃ δ > 0, ∀ w ∈ Metric.ball w₀ δ, ∀ j ∉ S,
      (Complex.exp (-(P.angle j : ℂ) * Complex.I) * w).re < P.offset j := by
  let U : Set ℂ := ⋂ (j : Fin P.numSides) (_ : j ∉ S),
    {w : ℂ | (Complex.exp (-(P.angle j : ℂ) * Complex.I) * w).re < P.offset j}
  have hU_open : IsOpen U := isOpen_iInter_of_finite fun _ ↦ isOpen_iInter_of_finite fun _ ↦
    isOpen_lt (Complex.continuous_re.comp (continuous_const.mul continuous_id)) continuous_const
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hU_open w₀ (by simpa [U] using hS)
  refine ⟨δ, hδ, fun w hw j hj ↦ ?_⟩
  have hmem := hball hw
  simp only [U, Set.mem_iInter, Set.mem_ofPred_eq] at hmem
  exact hmem j hj

/-- Local half-plane straightening around any non-vertex frontier point `w₀` of `P`. -/
theorem exists_ball_edge_halfPlane (P : ConvexHalfPlanePolygon) {w₀ : ℂ}
    (hw₀ : w₀ ∈ frontier P.openSet) (hvert : ∀ k, w₀ ≠ P.vertex k) :
    ∃ δ > 0, ∃ b : ℂ, b ≠ 0 ∧
      ∀ w ∈ Metric.ball w₀ δ,
        (w ∈ frontier P.openSet → ((w - w₀) / b).im = 0) ∧
        (w ∈ P.polySetᶜ → 0 < ((w - w₀) / b).im) := by
  rcases P.frontier_eq_union_edges hw₀ with ⟨k, hk, -⟩ | ⟨k, ⟨heq, hlt⟩, -⟩
  · exact absurd hk (hvert k)
  · obtain ⟨δ, hδ, hball⟩ :=
    exists_ball_strict_others P w₀ {k} (fun j hj ↦ hlt j (by simpa using hj))
    let b : ℂ := -Complex.I * Complex.exp ((P.angle k : ℂ) * Complex.I)
    have hb : b ≠ 0 := mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) (Complex.exp_ne_zero _)
    have him : ∀ w : ℂ, ((w - w₀) / b).im =
        (Complex.exp (-(P.angle k : ℂ) * Complex.I) * w).re - P.offset k := fun w ↦ by
      have hdiv : (w - w₀) / b =
          Complex.I * (Complex.exp (-(P.angle k : ℂ) * Complex.I) * (w - w₀)) := by
        rw [div_eq_iff hb]
        have h1 : Complex.exp (-(P.angle k : ℂ) * Complex.I) *
            Complex.exp ((P.angle k : ℂ) * Complex.I) = 1 := by rw [← Complex.exp_add]; simp
        calc w - w₀ = (Complex.I * (-Complex.I)) * (Complex.exp (-(P.angle k : ℂ) * Complex.I) *
              Complex.exp ((P.angle k : ℂ) * Complex.I)) * (w - w₀) := by rw [h1]; simp
          _ = _ := by dsimp [b]; ring
      rw [hdiv, Complex.I_mul_im, mul_sub, Complex.sub_re, heq]
    refine ⟨δ, hδ, b, hb, fun w hw ↦ ⟨fun hwf ↦ ?_, fun hwc ↦ ?_⟩⟩
    · rw [P.frontier_openSet] at hwf; obtain ⟨hw_poly, hw_no⟩ := hwf
      simp only [mem_openSet, not_forall, not_lt] at hw_no; obtain ⟨j, hj⟩ := hw_no
      have hjk : j = k := by
        by_contra hne; exact not_lt.mpr hj (hball w hw j (by simpa using hne))
      subst hjk; rw [him w, le_antisymm ((mem_polySet P w).mp hw_poly j) hj, sub_self]
    · simp only [Set.mem_compl_iff, mem_polySet, not_forall, not_le] at hwc; obtain ⟨j, hj⟩ := hwc
      have hjk : j = k := by
        by_contra hne; exact not_lt.mpr (le_of_lt hj) (hball w hw j (by simpa using hne))
      subst hjk; rw [him w]; linarith

private lemma cos_pair_le_zero_iff {θ h : ℝ} (hh0 : 0 < h) (hhπ : h < Real.pi / 2)
    (hθ1 : -Real.pi < θ) (hθ2 : θ ≤ Real.pi) :
    (Real.cos (θ - h) ≤ 0 ∧ Real.cos (θ + h) ≤ 0) ↔ Real.pi / 2 + h ≤ |θ| := by
  have hc1 : Real.cos (θ - h) ≤ 0 ↔ θ ≤ -(Real.pi / 2 - h) ∨ Real.pi / 2 + h ≤ θ := by
    constructor
    · intro hle; by_contra hnot; push Not at hnot
      linarith [Real.cos_pos_of_mem_Ioo (x := θ - h) ⟨by linarith [hnot.1], by linarith [hnot.2]⟩]
    · rintro (h1 | h2)
      · rw [← Real.cos_neg]
        exact Real.cos_nonpos_of_pi_div_two_le_of_le (by linarith) (by linarith)
      · exact Real.cos_nonpos_of_pi_div_two_le_of_le (by linarith) (by linarith)
  have hc2 : Real.cos (θ + h) ≤ 0 ↔ θ ≤ -(Real.pi / 2 + h) ∨ Real.pi / 2 - h ≤ θ := by
    constructor
    · intro hle; by_contra hnot; push Not at hnot
      linarith [Real.cos_pos_of_mem_Ioo (x := θ + h) ⟨by linarith [hnot.1], by linarith [hnot.2]⟩]
    · rintro (h1 | h2)
      · rw [← Real.cos_neg]
        exact Real.cos_nonpos_of_pi_div_two_le_of_le (by linarith) (by linarith)
      · exact Real.cos_nonpos_of_pi_div_two_le_of_le (by linarith) (by linarith)
  rw [hc1, hc2, le_abs]
  constructor
  · rintro ⟨h1 | h1, h2 | h2⟩
    · exact Or.inr (by linarith)
    · linarith
    · linarith
    · exact Or.inl (by linarith)
  · rintro (h1 | h2)
    · exact ⟨Or.inr h1, Or.inr (by linarith)⟩
    · exact ⟨Or.inl (by linarith), Or.inl (by linarith)⟩

/-- Local exterior-sector characterization around every vertex `P.vertex k`. -/
theorem exists_ball_vertex_sector (P : ConvexHalfPlanePolygon) (k : Fin P.numSides) :
    1 + P.angleGap k / Real.pi ∈ Set.Ioo (1 : ℝ) 2 ∧
    ∃ δ > 0, ∃ b : ℂ, b ≠ 0 ∧
      ∀ w ∈ Metric.ball (P.vertex k) δ,
        (w ∈ P.polySetᶜ →
          |((w - P.vertex k) / b).arg| < (1 + P.angleGap k / Real.pi) * Real.pi / 2) ∧
        (w ∈ frontier P.openSet → w ≠ P.vertex k →
          |((w - P.vertex k) / b).arg| = (1 + P.angleGap k / Real.pi) * Real.pi / 2) := by
  set g := P.angleGap k; have hg := P.angleGap_mem k
  have hM : (1 + g / Real.pi) * Real.pi / 2 = Real.pi / 2 + g / 2 := by
    field_simp [ne_of_gt Real.pi_pos]
  refine ⟨⟨by linarith [div_pos hg.1 Real.pi_pos],
    by linarith [(div_lt_one Real.pi_pos).mpr hg.2]⟩, ?_⟩
  obtain ⟨δ, hδ, hball⟩ := exists_ball_strict_others P (P.vertex k) {k, P.prevIdx k} (fun j hj ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
    exact P.vertex_strict_other' k j hj.1 hj.2)
  set b : ℂ := Complex.exp (((P.angle k - g / 2 : ℝ) : ℂ) * Complex.I)
  have hb : b ≠ 0 := Complex.exp_ne_zero _
  have hb_curr : Complex.exp (-(P.angle k : ℂ) * Complex.I) * b =
      Complex.exp (((-(g / 2) : ℝ) : ℂ) * Complex.I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  have hb_prev : Complex.exp (-(P.angle (P.prevIdx k) : ℂ) * Complex.I) * b =
      Complex.exp (((g / 2 : ℝ) : ℂ) * Complex.I) := by
    rw [← Complex.exp_add, prevIdx_eq_ite]; dsimp only [g]; rw [angleGap_def]
    split_ifs with h0
    · rw [show -(P.angle ⟨P.numSides - 1, by have := P.three_le; omega⟩ : ℂ) * Complex.I +
          ((P.angle k - (P.angle k + 2 * Real.pi -
            P.angle ⟨P.numSides - 1, by have := P.three_le; omega⟩) / 2 : ℝ) : ℂ) * Complex.I =
          (((P.angle k + 2 * Real.pi -
            P.angle ⟨P.numSides - 1, by have := P.three_le; omega⟩) / 2 : ℝ) : ℂ) * Complex.I -
            2 * Real.pi * Complex.I by push_cast; ring, exp_sub_2pi]
    · congr 1; push_cast; ring
  have hre_side : ∀ (j : Fin P.numSides) (φ : ℝ),
      (Complex.exp (-(P.angle j : ℂ) * Complex.I) * P.vertex k).re = P.offset j →
      Complex.exp (-(P.angle j : ℂ) * Complex.I) * b =
        Complex.exp ((-(φ : ℂ)) * Complex.I) →
      ∀ w : ℂ, (Complex.exp (-(P.angle j : ℂ) * Complex.I) * w).re - P.offset j =
        ‖(w - P.vertex k) / b‖ * Real.cos (((w - P.vertex k) / b).arg - φ) :=
    fun j φ hv hjb w ↦ by
      set u := (w - P.vertex k) / b
      have hsub : (Complex.exp (-(P.angle j : ℂ) * Complex.I) * w).re - P.offset j =
          (Complex.exp (-(P.angle j : ℂ) * Complex.I) * (b * u)).re := by
        rw [mul_div_cancel₀ _ hb, mul_sub, Complex.sub_re, hv]
      rw [hsub, ← mul_assoc, hjb]
      conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I u]
      exact re_exp_neg_polar φ u.arg ‖u‖
  have hre_curr := hre_side k (g / 2) (P.vertex_on_curr k) (by simpa using hb_curr)
  have hre_prev := hre_side (P.prevIdx k) (-(g / 2)) (P.vertex_on_prev' k) (by simpa using hb_prev)
  refine ⟨δ, hδ, b, hb, fun w hw ↦ ⟨fun hwc ↦ ?_, fun hwf hne ↦ ?_⟩⟩
  · rw [hM]
    have hne : w ≠ P.vertex k := fun h ↦ hwc (h ▸ (P.frontier_openSet ▸ P.vertex_mem_frontier k).1)
    set u := (w - P.vertex k) / b
    have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr (div_ne_zero (sub_ne_zero.mpr hne) hb)
    have harg := Complex.arg_mem_Ioc u
    by_contra hge; push Not at hge
    have ⟨hc1, hc2⟩ := (cos_pair_le_zero_iff (by linarith [hg.1]) (by linarith [hg.2])
      harg.1 harg.2).mpr hge
    apply hwc; rw [mem_polySet]; intro j
    by_cases hjk : j = k
    · subst hjk; linarith [hre_curr w, mul_nonpos_of_nonneg_of_nonpos hu_pos.le hc1]
    · by_cases hjp : j = P.prevIdx k
      · subst hjp; have := hre_prev w; rw [sub_neg_eq_add] at this
        linarith [mul_nonpos_of_nonneg_of_nonpos hu_pos.le hc2]
      · exact le_of_lt (hball w hw j (by simp [hjk, hjp]))
  · rw [hM]; rw [P.frontier_openSet] at hwf; obtain ⟨hw_poly, hw_no⟩ := hwf
    set u := (w - P.vertex k) / b
    have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr (div_ne_zero (sub_ne_zero.mpr hne) hb)
    have harg := Complex.arg_mem_Ioc u
    have hc1 : Real.cos (u.arg - g / 2) ≤ 0 :=
      nonpos_of_mul_nonpos_right (by linarith [hre_curr w, (mem_polySet P w).mp hw_poly k]) hu_pos
    have hc2 : Real.cos (u.arg + g / 2) ≤ 0 := by
      have := hre_prev w; rw [sub_neg_eq_add] at this
      exact nonpos_of_mul_nonpos_right
        (by linarith [(mem_polySet P w).mp hw_poly (P.prevIdx k)]) hu_pos
    have hge := (cos_pair_le_zero_iff (by linarith [hg.1]) (by linarith [hg.2])
      harg.1 harg.2).mp ⟨hc1, hc2⟩
    simp only [mem_openSet, not_forall, not_lt] at hw_no; obtain ⟨j, hj⟩ := hw_no
    have hj_in : j = k ∨ j = P.prevIdx k := by
      by_contra hnot; push Not at hnot
      exact not_lt.mpr hj (hball w hw j (by simp [hnot.1, hnot.2]))
    apply le_antisymm _ hge; by_contra hgt; push Not at hgt
    rcases hj_in with rfl | rfl
    · have h0 : Real.cos (u.arg - g / 2) = 0 := (mul_eq_zero.mp
        (by linarith [hre_curr w, (mem_polySet P w).mp hw_poly j])).resolve_left (ne_of_gt hu_pos)
      rcases lt_abs.mp hgt with hpos | hneg
      · linarith [Real.cos_neg_of_pi_div_two_lt_of_lt (x := u.arg - g / 2)
          (by linarith) (by linarith [harg.2, hg.1])]
      · have := Real.cos_neg_of_pi_div_two_lt_of_lt (x := -(u.arg - g / 2))
          (by linarith [hg.1]) (by linarith [harg.1, hg.2])
        rw [Real.cos_neg] at this; linarith
    · have hp := hre_prev w; rw [sub_neg_eq_add] at hp
      have h0 : Real.cos (u.arg + g / 2) = 0 := (mul_eq_zero.mp
        (by linarith [(mem_polySet P w).mp hw_poly (P.prevIdx k)])).resolve_left (ne_of_gt hu_pos)
      rcases lt_abs.mp hgt with hpos | hneg
      · linarith [Real.cos_neg_of_pi_div_two_lt_of_lt (x := u.arg + g / 2)
          (by linarith [hg.1]) (by linarith [harg.2, hg.2])]
      · have := Real.cos_neg_of_pi_div_two_lt_of_lt (x := -(u.arg + g / 2))
          (by linarith) (by linarith [harg.1, hg.1])
        rw [Real.cos_neg] at this; linarith

end ConvexHalfPlanePolygon

/-- Non-vacuity witness for `Complex.ConvexHalfPlanePolygon` (the square `[-1, 1]²`). -/
theorem exists_convexHalfPlanePolygon : Nonempty ConvexHalfPlanePolygon := by
  let ang : Fin 4 → ℝ := fun k ↦ (k.val : ℝ) * (Real.pi / 2)
  let vert : Fin 4 → ℂ := fun k ↦
    match k with
    | ⟨0, _⟩ => 1 - Complex.I
    | ⟨1, _⟩ => 1 + Complex.I
    | ⟨2, _⟩ => -1 + Complex.I
    | ⟨3, _⟩ => -1 - Complex.I
  have hpi := Real.pi_pos
  have hre : ∀ (k : Fin 4) (w : ℂ), (Complex.exp (-(ang k : ℂ) * Complex.I) * w).re =
      match k with | ⟨0, _⟩ => w.re | ⟨1, _⟩ => w.im | ⟨2, _⟩ => -w.re | ⟨3, _⟩ => -w.im := by
    intro k w; rw [ConvexHalfPlanePolygon.re_exp_neg]
    fin_cases k
    · simp [ang]
    · simp [ang]
    · simp [ang, show (2 : ℝ) * (Real.pi / 2) = Real.pi by ring]
    · simp [ang, show (3 : ℝ) * (Real.pi / 2) = Real.pi + Real.pi / 2 by ring,
        Real.cos_add, Real.sin_add]
  refine ⟨⟨4, by omega, ang, fun _ ↦ 1, vert, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro k
    have hk : (k.val : ℝ) < 4 := Nat.cast_lt.mpr k.isLt
    exact ⟨by dsimp [ang]; positivity, by dsimp [ang]; nlinarith⟩
  · intro a b hab
    exact mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hab) (by positivity)
  · intro k
    dsimp only [ang]
    split_ifs with h0
    · rw [h0]; norm_num; exact ⟨by linarith, by linarith⟩
    · have hk1 : ((k.val - 1 : ℕ) : ℝ) = (k.val : ℝ) - 1 := by
        rw [Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr h0), Nat.cast_one]
      rw [hk1]
      exact ⟨by linarith, by linarith⟩
  · intro a b hab
    fin_cases a <;> fin_cases b <;> simp [vert, Complex.ext_iff] at hab ⊢ <;> norm_num at hab
  · exact ⟨0, fun k ↦ by rw [hre]; fin_cases k <;> simp⟩
  · intro k; rw [hre]; fin_cases k <;> simp [vert]
  · intro k; rw [hre]; fin_cases k <;> simp [vert]
  · intro k j hjk hjp; rw [hre]; fin_cases k <;> fin_cases j <;> simp [vert] at hjk hjp ⊢

/-! ### Outer Polygonal Approximation -/

private lemma norm_exp_sub_exp_le (a b : ℝ) :
    ‖Complex.exp ((a : ℂ) * Complex.I) - Complex.exp ((b : ℂ) * Complex.I)‖ ≤ |a - b| := by
  rw [show Complex.exp ((a : ℂ) * Complex.I) - Complex.exp ((b : ℂ) * Complex.I) =
      Complex.exp ((b : ℂ) * Complex.I) * (Complex.exp (((a - b : ℝ) : ℂ) * Complex.I) - 1) by
        rw [mul_sub, mul_one, ← Complex.exp_add]; congr 2; push_cast; ring,
    norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  set t := a - b
  have hsq : ‖Complex.exp ((t : ℂ) * Complex.I) - 1‖ ^ 2 = (2 * |Real.sin (t / 2)|) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, Complex.one_re, Complex.one_im]
    have hcos : Real.cos t = 1 - 2 * Real.sin (t / 2) ^ 2 := by
      have := Real.cos_two_mul' (t / 2); rw [show 2 * (t / 2) = t by ring] at this
      linarith [Real.sin_sq_add_cos_sq (t / 2)]
    have hsin : Real.sin t = 2 * Real.sin (t / 2) * Real.cos (t / 2) := by
      have := Real.sin_two_mul (t / 2); rwa [show 2 * (t / 2) = t by ring] at this
    rw [hcos, hsin, mul_pow, sq_abs]
    nlinarith [Real.sin_sq_add_cos_sq (t / 2)]
  have hnorm : ‖Complex.exp ((t : ℂ) * Complex.I) - 1‖ = 2 * |Real.sin (t / 2)| := by
    nlinarith [norm_nonneg (Complex.exp ((t : ℂ) * Complex.I) - 1), abs_nonneg (Real.sin (t / 2))]
  rw [hnorm]
  have hle := Real.abs_sin_le_abs (x := t / 2)
  rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hle; linarith

private lemma closest_point_variational {K : Set ℂ} (hK_conv : Convex ℝ K)
    {w z : ℂ} (hz : z ∈ K) (hmin : ∀ y ∈ K, ‖w - z‖ ≤ ‖w - y‖) :
    ∀ y ∈ K, (starRingEnd ℂ (w - z) * (y - z)).re ≤ 0 := by
  intro y hy; by_contra hpos; push Not at hpos
  let d := y - z; let u := w - z
  let t : ℝ := min 1 ((starRingEnd ℂ u * d).re / (‖d‖ ^ 2 + 1))
  have ht_pos : 0 < t := lt_min zero_lt_one (div_pos hpos (by positivity))
  have hsq : ‖u‖ ^ 2 ≤ ‖u - (t : ℂ) * d‖ ^ 2 := by
    have hmem : (1 - t) • z + t • y ∈ K :=
      hK_conv hz hy (by linarith [min_le_left 1 ((starRingEnd ℂ u * d).re / (‖d‖ ^ 2 +
        1))]) ht_pos.le (by ring)
    have hsub : w - ((1 - t) • z + t • y) = u - (t : ℂ) * d := by
      simp only [Complex.real_smul, u, d]; push_cast; ring
    rw [← hsub]; exact pow_le_pow_left₀ (norm_nonneg _) (hmin _ hmem) 2
  have hexp : ‖u - (t : ℂ) * d‖ ^ 2 =
      ‖u‖ ^ 2 - 2 * t * (starRingEnd ℂ u * d).re + t ^ 2 * ‖d‖ ^ 2 := by
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re,
      Complex.conj_im]; ring
  rw [hexp] at hsq
  have htb : t * (‖d‖ ^ 2 + 1) ≤ (starRingEnd ℂ u * d).re :=
    (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  nlinarith

private lemma no_both_sin_pos {α β γ : ℝ} (hba0 : 0 < β - α) (_hbaπ : β - α < Real.pi)
    (hβγ : β < γ) (hγα : γ < α + 2 * Real.pi)
    (h1 : 0 < Real.sin (γ - α)) (h2 : 0 < Real.sin (β - γ)) : False := by
  by_cases hpi : Real.pi ≤ γ - α
  · have hnn : 0 ≤ Real.sin ((γ - α) - Real.pi) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
    rw [Real.sin_sub_pi] at hnn; linarith
  · push Not at hpi
    have hpos := Real.sin_pos_of_pos_of_lt_pi (by linarith : 0 < γ - β) (by linarith)
    rw [show β - γ = -(γ - β) by ring, Real.sin_neg] at h2; linarith

private lemma solve_two_lines {α β c₁ c₂ : ℝ} (hs : Real.sin (β - α) ≠ 0) :
    ∃ v : ℂ, (Complex.exp (-(α : ℂ) * Complex.I) * v).re = c₁ ∧
      (Complex.exp (-(β : ℂ) * Complex.I) * v).re = c₂ := by
  refine ⟨((c₂ : ℂ) * Complex.I * Complex.exp ((α : ℂ) * Complex.I) -
      (c₁ : ℂ) * Complex.I * Complex.exp ((β : ℂ) * Complex.I)) / (Real.sin (β - α) : ℂ), ?_, ?_⟩
  · have h1 : Complex.exp (-(α : ℂ) * Complex.I) *
        (((c₂ : ℂ) * Complex.I * Complex.exp ((α : ℂ) * Complex.I) -
          (c₁ : ℂ) * Complex.I * Complex.exp ((β : ℂ) * Complex.I)) / (Real.sin (β - α) : ℂ)) =
        ((c₂ : ℂ) * Complex.I - (c₁ : ℂ) * (Complex.I * Complex.exp (((β -
          α : ℝ) : ℂ) * Complex.I))) /
          (Real.sin (β - α) : ℂ) := by
      rw [← mul_div_assoc]; congr 1
      have ha : Complex.exp (-(α : ℂ) * Complex.I) * Complex.exp ((α : ℂ) * Complex.I) = 1 := by
        rw [← Complex.exp_add]; simp
      have hb : Complex.exp (-(α : ℂ) * Complex.I) * Complex.exp ((β : ℂ) * Complex.I) =
          Complex.exp (((β - α : ℝ) : ℂ) * Complex.I) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      linear_combination (c₂ : ℂ) * Complex.I * ha - (c₁ : ℂ) * Complex.I * hb
    rw [h1, Complex.div_ofReal_re, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_mul_re, Complex.exp_ofReal_mul_I_im]
    field_simp [hs]; ring
  · have h1 : Complex.exp (-(β : ℂ) * Complex.I) *
        (((c₂ : ℂ) * Complex.I * Complex.exp ((α : ℂ) * Complex.I) -
          (c₁ : ℂ) * Complex.I * Complex.exp ((β : ℂ) * Complex.I)) / (Real.sin (β - α) : ℂ)) =
        ((c₂ : ℂ) * (Complex.I * Complex.exp (((α - β : ℝ) : ℂ) * Complex.I)) -
          (c₁ : ℂ) * Complex.I) /
          (Real.sin (β - α) : ℂ) := by
      rw [← mul_div_assoc]; congr 1
      have ha : Complex.exp (-(β : ℂ) * Complex.I) * Complex.exp ((α : ℂ) * Complex.I) =
          Complex.exp (((α - β : ℝ) : ℂ) * Complex.I) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      have hb : Complex.exp (-(β : ℂ) * Complex.I) * Complex.exp ((β : ℂ) * Complex.I) = 1 := by
        rw [← Complex.exp_add]; simp
      linear_combination (c₂ : ℂ) * Complex.I * ha - (c₁ : ℂ) * Complex.I * hb
    rw [h1, Complex.div_ofReal_re, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_mul_re, Complex.exp_ofReal_mul_I_im, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      show α - β = -(β - α) by ring, Real.sin_neg]
    field_simp [hs]; ring

private lemma sin_from_active_dir {α β γ cα cβ cγ : ℝ} {v w : ℂ}
    (hvα : (Complex.exp (-(α : ℂ) * Complex.I) * v).re = cα)
    (hvβ : (Complex.exp (-(β : ℂ) * Complex.I) * v).re = cβ)
    (hwβ : (Complex.exp (-(β : ℂ) * Complex.I) * w).re = cβ)
    (hwα : (Complex.exp (-(α : ℂ) * Complex.I) * w).re < cα)
    (hwγ : (Complex.exp (-(γ : ℂ) * Complex.I) * w).re < cγ)
    (hvγ : cγ ≤ (Complex.exp (-(γ : ℂ) * Complex.I) * v).re) :
    0 < Real.sin (β - α) * Real.sin (β - γ) := by
  set t : ℝ := (Complex.exp (-(β : ℂ) * Complex.I) * (w - v)).im
  have hre0 : (Complex.exp (-(β : ℂ) * Complex.I) * (w - v)).re = 0 := by
    rw [mul_sub, Complex.sub_re, hwβ, hvβ, sub_self]
  have hdiff : w - v = (t : ℂ) * (Complex.I * Complex.exp ((β : ℂ) * Complex.I)) := by
    have hz : Complex.exp (-(β : ℂ) * Complex.I) * (w - v) = (t : ℂ) * Complex.I :=
      Complex.ext (by rw [hre0]; simp) (by simp [t])
    calc w - v = Complex.exp ((β : ℂ) * Complex.I) *
          (Complex.exp (-(β : ℂ) * Complex.I) * (w - v)) := by
          rw [← mul_assoc, ← Complex.exp_add]; simp
      _ = _ := by rw [hz]; ring
  have hmul_re : ∀ δ : ℝ, (Complex.exp (-(δ : ℂ) * Complex.I) * (w - v)).re =
      t * (-Real.sin (β - δ)) := fun δ ↦ by
    rw [hdiff, mul_left_comm, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      ConvexHalfPlanePolygon.re_exp_neg_I_exp]; ring
  have h1 : t * (-Real.sin (β - α)) < 0 := by
    rw [← hmul_re α, mul_sub, Complex.sub_re, hvα]; linarith
  have h2 : t * (-Real.sin (β - γ)) < 0 := by
    rw [← hmul_re γ, mul_sub, Complex.sub_re]; linarith
  have hprod : 0 < (t * (-Real.sin (β - α))) * (t * (-Real.sin (β - γ))) :=
    mul_pos_of_neg_of_neg h1 h2
  have htsq : 0 < t ^ 2 := by
    have ht0 : t ≠ 0 := fun h ↦ by simp [h] at h1
    positivity
  have hfac : t ^ 2 * (Real.sin (β - α) * Real.sin (β - γ)) =
      (t * (-Real.sin (β - α))) * (t * (-Real.sin (β - γ))) := by ring
  nlinarith

private lemma minimal_polygon_from_finset {N : ℕ} (θ c : Fin N → ℝ)
    (hθ_mem : ∀ i, θ i ∈ Set.Ico (0 : ℝ) (2 * Real.pi)) (hθ_mono : StrictMono θ)
    (S : Finset (Fin N)) (P₀ : Set ℂ)
    (hP₀_eq : P₀ = {w : ℂ | ∀ i ∈ S, (Complex.exp (-(θ i : ℂ) * Complex.I) * w).re ≤ c i})
    (hP₀_bdd : Bornology.IsBounded P₀)
    (ha : ∃ a : ℂ, ∀ i ∈ S, (Complex.exp (-(θ i : ℂ) * Complex.I) * a).re < c i)
    (hmin : ∀ T : Finset (Fin N),
      {w : ℂ | ∀ i ∈ T, (Complex.exp (-(θ i : ℂ) * Complex.I) * w).re ≤ c i} = P₀ →
      S.card ≤ T.card) :
    ∃ P : ConvexHalfPlanePolygon,
      P.polySet = P₀ ∧
      P.openSet = {w : ℂ | ∀ i ∈ S, (Complex.exp (-(θ i : ℂ) * Complex.I) * w).re < c i} := by
  obtain ⟨a, ha_lt⟩ := ha
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : ℂ)).mp hP₀_bdd
  have hno_ray : ∀ d : ℂ, ‖d‖ = 1 →
      (∀ i ∈ S, (Complex.exp (-(θ i : ℂ) * Complex.I) * d).re ≤ 0) → False := fun d hd1 hd_le ↦ by
    let t : ℝ := max 0 (R + ‖a‖ + 1)
    have ht0 : 0 ≤ t := le_max_left _ _
    have hmem : a + (t : ℂ) * d ∈ P₀ := by
      rw [hP₀_eq]; intro i hi
      have h1 := ConvexHalfPlanePolygon.re_exp_neg_smul_add (θ i) 1 t a d
      simp only [one_smul, Complex.real_smul, one_mul] at h1
      rw [h1]; linarith [ha_lt i hi, mul_nonpos_of_nonneg_of_nonpos ht0 (hd_le i hi)]
    have hnorm : ‖a + (t : ℂ) * d‖ ≤ R := by simpa [Metric.mem_closedBall] using hR hmem
    have htri : ‖(t : ℂ) * d‖ - ‖a‖ ≤ ‖a + (t : ℂ) * d‖ := by
      have h1 := norm_add_le (a + (t : ℂ) * d) (-a)
      rw [show (a + (t : ℂ) * d) + (-a) = (t : ℂ) * d by ring, norm_neg] at h1
      linarith
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht0, hd1, mul_one] at htri
    linarith [le_max_right (0 : ℝ) (R + ‖a‖ + 1)]
  let e : Fin S.card ↪o Fin N := S.orderEmbOfFin rfl
  let ang : Fin S.card → ℝ := fun k ↦ θ (e k)
  let off : Fin S.card → ℝ := fun k ↦ c (e k)
  have he_mem : ∀ k : Fin S.card, e k ∈ S := fun k ↦ S.orderEmbOfFin_mem rfl k
  have hiff_S : ∀ (Q : Fin N → Prop), (∀ i ∈ S, Q i) ↔ ∀ k : Fin S.card, Q (e k) := fun Q ↦
    ⟨fun h k ↦ h (e k) (he_mem k), fun h i hi ↦ by
      obtain ⟨k, rfl⟩ : i ∈ Set.range e := by rw [Finset.range_orderEmbOfFin]; exact hi
      exact h k⟩
  have hang_mono : StrictMono ang := hθ_mono.comp e.strictMono
  have hang_mem : ∀ k, ang k ∈ Set.Ico (0 : ℝ) (2 * Real.pi) := fun k ↦ hθ_mem (e k)
  have hm_ge2 : 2 ≤ S.card := by
    by_contra hm_lt; push Not at hm_lt
    by_cases hm0 : S.card = 0
    · exact hno_ray 1 (by simp) fun i hi ↦ absurd (Finset.card_pos.mpr ⟨i, hi⟩) (by omega)
    · have hm1 : S.card = 1 := by omega
      let k0 : Fin S.card := ⟨0, by omega⟩
      refine hno_ray (-Complex.exp ((ang k0 : ℂ) * Complex.I))
        (by rw [norm_neg, Complex.norm_exp_ofReal_mul_I]) ((hiff_S _).mpr fun k ↦ ?_)
      have hk : k = k0 := Fin.ext (by have := k.isLt; simp [k0]; omega)
      subst hk; rw [mul_neg, Complex.neg_re]
      have h1 := ConvexHalfPlanePolygon.re_exp_neg_polar (ang k0) (ang k0) 1
      simp only [Complex.ofReal_one, one_mul, sub_self, Real.cos_zero] at h1; linarith
  have hgap_lt : ∀ k : Fin S.card,
      (if k.val = 0 then ang k + 2 * Real.pi - ang ⟨S.card - 1, by omega⟩
       else ang k - ang ⟨k.val - 1, by omega⟩) ∈ Set.Ioo (0 : ℝ) Real.pi := fun k ↦ by
    split_ifs with h0
    · refine ⟨by linarith [(hang_mem k).1, (hang_mem ⟨S.card - 1, by omega⟩).2], ?_⟩
      by_contra hge; push Not at hge
      let mid : ℝ := (ang k + ang ⟨S.card - 1, by omega⟩) / 2
      refine hno_ray (Complex.exp (((mid + Real.pi : ℝ) : ℂ) * Complex.I))
        (Complex.norm_exp_ofReal_mul_I _) ((hiff_S _).mpr fun j ↦ ?_)
      have h1 := ConvexHalfPlanePolygon.re_exp_neg_polar (ang j) (mid + Real.pi) 1
      simp only [Complex.ofReal_one, one_mul] at h1; rw [h1,
        show mid + Real.pi - ang j = (mid - ang j) + Real.pi by ring, Real.cos_add_pi]
      have hlo : ang k ≤ ang j :=
        hang_mono.monotone (show k ≤ j from by change k.val ≤ j.val; omega)
      have hhi : ang j ≤ ang ⟨S.card - 1, by omega⟩ :=
        hang_mono.monotone (show j ≤ ⟨S.card - 1, by omega⟩ from by
          change j.val ≤ S.card - 1; omega)
      have hcos_nn : 0 ≤ Real.cos (mid - ang j) :=
        Real.cos_nonneg_of_mem_Icc ⟨by dsimp [mid]; linarith, by dsimp [mid]; linarith⟩
      linarith
    · have hpos : 0 < ang k - ang ⟨k.val - 1, by omega⟩ :=
        sub_pos.mpr (hang_mono (by change k.val - 1 < k.val; omega))
      refine ⟨hpos, ?_⟩; by_contra hge; push Not at hge
      let ψ : ℝ := (ang ⟨k.val - 1, by omega⟩ + ang k) / 2
      refine hno_ray (Complex.exp ((ψ : ℂ) * Complex.I)) (Complex.norm_exp_ofReal_mul_I _)
        ((hiff_S _).mpr fun j ↦ ?_)
      have h1 := ConvexHalfPlanePolygon.re_exp_neg_polar (ang j) ψ 1
      simp only [Complex.ofReal_one, one_mul] at h1; rw [h1]
      by_cases hjk : j.val < k.val
      · have hjle : ang j ≤ ang ⟨k.val - 1, by omega⟩ :=
          hang_mono.monotone (by change j.val ≤ k.val - 1; omega)
        exact Real.cos_nonpos_of_pi_div_two_le_of_le (by dsimp [ψ]; linarith)
          (by dsimp [ψ]; linarith [(hang_mem j).1, (hang_mem k).2])
      · have hjge : ang k ≤ ang j := hang_mono.monotone (by change k.val ≤ j.val; omega)
        rw [← Real.cos_neg, show -(ψ - ang j) = ang j - ψ by ring]
        exact Real.cos_nonpos_of_pi_div_two_le_of_le (by dsimp [ψ]; linarith)
          (by dsimp [ψ]; linarith [(hang_mem ⟨k.val - 1, by omega⟩).1, (hang_mem j).2])
  have hm_ge3 : 3 ≤ S.card := by
    by_contra hm_lt; push Not at hm_lt
    have h0 := (hgap_lt ⟨0, by omega⟩).2; have h1 := (hgap_lt ⟨1, by omega⟩).2
    have hm2 : S.card = 2 := by omega
    have h0' : ang ⟨0, by omega⟩ + 2 * Real.pi - ang ⟨1, by omega⟩ < Real.pi := by
      simpa [hm2] using h0
    have h1' : ang ⟨1, by omega⟩ - ang ⟨0, by omega⟩ < Real.pi := by simpa using h1
    linarith
  have hex_active : ∀ k : Fin S.card, ∃ w : ℂ,
      (Complex.exp (-(ang k : ℂ) * Complex.I) * w).re = off k ∧
      ∀ j : Fin S.card, j ≠ k → (Complex.exp (-(ang j : ℂ) * Complex.I) * w).re < off j :=
        fun k ↦ by
    let T := S.erase (e k)
    have hT_ne : {w : ℂ | ∀ i ∈ T, (Complex.exp (-(θ i : ℂ) * Complex.I) * w).re ≤ c i} ≠ P₀ :=
      fun heq ↦ not_le.mpr (Finset.card_erase_lt_of_mem (he_mem k)) (hmin T heq)
    have hsub : P₀ ⊆ {w : ℂ | ∀ i ∈ T, (Complex.exp (-(θ i : ℂ) * Complex.I) * w).re ≤ c i} := by
      rw [hP₀_eq]; exact fun w hw i hi ↦ hw i (Finset.mem_of_mem_erase hi)
    obtain ⟨x, hxT, hxnot⟩ : ∃ x, (∀ i ∈ T, (Complex.exp (-(θ i : ℂ) * Complex.I) * x).re ≤ c i) ∧
        x ∉ P₀ := by by_contra hall; push Not at hall; exact hT_ne (Set.Subset.antisymm hall hsub)
    have hx_le : ∀ j : Fin S.card, j ≠ k →
        (Complex.exp (-(ang j : ℂ) * Complex.I) * x).re ≤ off j := fun j hjk ↦
      hxT (e j) (Finset.mem_erase.mpr ⟨e.injective.ne hjk, he_mem j⟩)
    have hx_gt : off k < (Complex.exp (-(ang k : ℂ) * Complex.I) * x).re := by
      rw [hP₀_eq] at hxnot; simp only [Set.mem_ofPred_eq, hiff_S, not_forall, not_le] at hxnot
      obtain ⟨j, hj⟩ := hxnot
      by_cases hjk : j = k
      · rwa [hjk] at hj
      · exact absurd hj (not_lt.mpr (hx_le j hjk))
    set Lka := (Complex.exp (-(ang k : ℂ) * Complex.I) * a).re
    set Lkx := (Complex.exp (-(ang k : ℂ) * Complex.I) * x).re
    have ha_k : Lka < off k := ha_lt (e k) (he_mem k)
    let t : ℝ := (off k - Lka) / (Lkx - Lka)
    have ht_pos : 0 < t := div_pos (by linarith) (by linarith)
    have ht_lt1 : t < 1 := (div_lt_one (by linarith)).mpr (by linarith)
    refine ⟨(1 - t) • a + t • x, ?_, fun j hjk ↦ ?_⟩
    · rw [ConvexHalfPlanePolygon.re_exp_neg_smul_add]
      change (1 - t) * Lka + t * Lkx = off k
      have hne : Lkx - Lka ≠ 0 := by linarith
      dsimp only [t]; field_simp [hne]; ring
    · rw [ConvexHalfPlanePolygon.re_exp_neg_smul_add]
      linarith [mul_lt_mul_of_pos_left (ha_lt (e j) (he_mem j)) (show 0 < 1 - t by linarith),
        mul_le_mul_of_nonneg_left (hx_le j hjk) ht_pos.le]
  let prev : Fin S.card → Fin S.card := fun k ↦
    ⟨(k.val + S.card - 1) % S.card, Nat.mod_lt _ (by omega)⟩
  have hprev_eq : ∀ k : Fin S.card, prev k =
      if k.val = 0 then ⟨S.card - 1, by omega⟩ else ⟨k.val - 1, by omega⟩ := fun k ↦ by
    ext; dsimp only [prev]; split_ifs with h0
    · rw [h0, zero_add, Nat.mod_eq_of_lt (by omega)]
    · rw [show k.val + S.card - 1 = (k.val - 1) + S.card by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  have hsin_pos : ∀ k : Fin S.card, 0 < Real.sin (ang k - ang (prev k)) := fun k ↦ by
    have hg := hgap_lt k; rw [hprev_eq]; split_ifs at hg ⊢ with h0
    · rw [show ang k - ang ⟨S.card - 1, by omega⟩ =
        (ang k + 2 * Real.pi - ang ⟨S.card - 1, by omega⟩) - 2 * Real.pi by ring,
        Real.sin_sub_two_pi]; exact Real.sin_pos_of_pos_of_lt_pi hg.1 hg.2
    · exact Real.sin_pos_of_pos_of_lt_pi hg.1 hg.2
  have hsol : ∀ k : Fin S.card, ∃ v : ℂ,
      (Complex.exp (-(ang (prev k) : ℂ) * Complex.I) * v).re = off (prev k) ∧
      (Complex.exp (-(ang k : ℂ) * Complex.I) * v).re = off k := fun k ↦
    solve_two_lines (ne_of_gt (hsin_pos k))
  let vert : Fin S.card → ℂ := fun k ↦ Classical.choose (hsol k)
  have hvert_prev : ∀ k, (Complex.exp (-(ang (prev k) : ℂ) * Complex.I) * vert k).re =
      off (prev k) := fun k ↦ (Classical.choose_spec (hsol k)).1
  have hvert_curr : ∀ k, (Complex.exp (-(ang k : ℂ) * Complex.I) * vert k).re = off k :=
    fun k ↦ (Classical.choose_spec (hsol k)).2
  have hvert_strict : ∀ k j : Fin S.card, j ≠ k → j ≠ prev k →
      (Complex.exp (-(ang j : ℂ) * Complex.I) * vert k).re < off j := fun k j hjk hjp ↦ by
    by_contra hge; push Not at hge
    obtain ⟨wk, hwk_eq, hwk_lt⟩ := hex_active k
    obtain ⟨wp, hwp_eq, hwp_lt⟩ := hex_active (prev k)
    have hkp : prev k ≠ k := fun h ↦ by
      have hv := congrArg Fin.val h; rw [hprev_eq] at hv; split_ifs at hv <;> simp_all <;> omega
    have hsin_kj : 0 < Real.sin (ang k - ang j) := by
      have hprod := sin_from_active_dir (hvert_prev k) (hvert_curr k) hwk_eq (hwk_lt _ hkp)
        (hwk_lt j hjk) hge
      nlinarith [hsin_pos k]
    have hsin_jp : 0 < Real.sin (ang j - ang (prev k)) := by
      have hprod := sin_from_active_dir (hvert_curr k) (hvert_prev k) hwp_eq
        (hwp_lt k (Ne.symm hkp)) (hwp_lt j hjp) hge
      rw [show ang (prev k) - ang k = -(ang k - ang (prev k)) by ring,
        show ang (prev k) - ang j = -(ang j - ang (prev k)) by ring,
        Real.sin_neg, Real.sin_neg, neg_mul_neg] at hprod
      nlinarith [hsin_pos k]
    have hg := hgap_lt k; rw [hprev_eq] at hsin_jp hjp
    split_ifs at hg hsin_jp hjp with h0
    · have hj_lt : j.val < S.card - 1 := by
        by_contra h; exact hjp (Fin.ext (by have := j.isLt; simp; omega))
      exact no_both_sin_pos (γ := ang j + 2 * Real.pi) hg.1 hg.2
        (by linarith [hang_mono (show k < j from by
          have : k.val ≠ j.val := fun h ↦ hjk (Fin.ext h.symm); change k.val < j.val; omega)])
        (by linarith [hang_mono (show j < ⟨S.card - 1, by omega⟩ from hj_lt)])
        (by rwa [show (ang j + 2 * Real.pi) - ang ⟨S.card - 1, by omega⟩ =
          (ang j - ang ⟨S.card - 1, by omega⟩) + 2 * Real.pi by ring, Real.sin_add_two_pi])
        (by simpa using hsin_kj)
    · by_cases hjk_lt : j.val < k.val
      · have hj_lt : j.val < k.val - 1 := by
          by_contra h; exact hjp (Fin.ext (by simp; omega))
        exact no_both_sin_pos (γ := ang j + 2 * Real.pi) hg.1 hg.2
          (by linarith [(hang_mem j).1, (hang_mem k).2])
          (by linarith [hang_mono (show j < ⟨k.val - 1, by omega⟩ from hj_lt)])
          (by rwa [show (ang j + 2 * Real.pi) - ang ⟨k.val - 1, by omega⟩ =
            (ang j - ang ⟨k.val - 1, by omega⟩) + 2 * Real.pi by ring, Real.sin_add_two_pi])
          (by rwa [show ang k - (ang j + 2 * Real.pi) = (ang k - ang j) - 2 * Real.pi by ring,
            Real.sin_sub_two_pi])
      · exact no_both_sin_pos (γ := ang j) hg.1 hg.2
          (hang_mono (show k < j from by
            have : k.val ≠ j.val := fun h ↦ hjk (Fin.ext h.symm); change k.val < j.val; omega))
          (by linarith [(hang_mem j).2, (hang_mem ⟨k.val - 1, by omega⟩).1]) hsin_jp hsin_kj
  have hvert_inj : Function.Injective vert := fun k₁ k₂ heq ↦ by
    by_contra hne
    by_cases h2p : k₂ = prev k₁
    · have h1nep2 : k₁ ≠ prev k₂ := fun h ↦ by
        rw [hprev_eq] at h2p h
        have hv1 := congrArg Fin.val h2p
        have hv2 := congrArg Fin.val h
        split_ifs at hv1 hv2
        all_goals dsimp only at hv1 hv2; omega
      have hlt := hvert_strict k₂ k₁ hne h1nep2
      rw [← heq, hvert_curr k₁] at hlt; exact lt_irrefl _ hlt
    · have hlt := hvert_strict k₁ k₂ (Ne.symm hne) h2p
      rw [heq, hvert_curr k₂] at hlt; exact lt_irrefl _ hlt
  refine ⟨⟨S.card, hm_ge3, ang, off, vert, hang_mem, hang_mono, hgap_lt, hvert_inj,
      ⟨a, (hiff_S _).mp ha_lt⟩, hvert_prev, hvert_curr, hvert_strict⟩, ?_, ?_⟩
  · ext w; rw [hP₀_eq]; simp only [ConvexHalfPlanePolygon.mem_polySet, Set.mem_ofPred_eq,
    hiff_S]; rfl
  · ext w; simp only [ConvexHalfPlanePolygon.mem_openSet, Set.mem_ofPred_eq, hiff_S]; rfl

/-- Outer polygonal approximation theorem: every nonempty compact convex set `K ⊆ ℂ` is contained
in the open interior of a `Complex.ConvexHalfPlanePolygon` whose closed polygon lies within the
open `ε`-neighborhood of `K`. -/
theorem exists_convexHalfPlanePolygon_approx {K : Set ℂ} (hK_ne : K.Nonempty)
    (hK_comp : IsCompact K) (hK_conv : Convex ℝ K) {ε : ℝ} (hε : 0 < ε) :
    ∃ P : ConvexHalfPlanePolygon, K ⊆ P.openSet ∧ ∀ w ∈ P.polySet, ∃ z ∈ K, ‖w - z‖ < ε := by
  obtain ⟨R₀, hR₀⟩ := (Metric.isBounded_iff_subset_closedBall (0 : ℂ)).mp hK_comp.isBounded
  set R : ℝ := max R₀ 1
  have hR_ge : ∀ z ∈ K, ‖z‖ ≤ R := fun z hz ↦
    (by simpa [Metric.mem_closedBall] using hR₀ hz : ‖z‖ ≤ R₀).trans (le_max_left _ _)
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  set B : ℝ := 2 * (R + ε / 4) + R
  obtain ⟨M, hM⟩ := exists_nat_gt (2 * Real.pi * B / (2 * ε))
  set M₁ : ℕ := max M 1
  have hM₁_pos : 0 < M₁ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hM₁_gt : 2 * Real.pi * B / (2 * ε) < (M₁ : ℝ) :=
    lt_of_lt_of_le hM (Nat.cast_le.mpr (le_max_left _ _))
  set N : ℕ := 4 * M₁
  have hN_pos : (0 : ℝ) < N := by positivity
  let θ : Fin N → ℝ := fun i ↦ 2 * Real.pi * (i.val : ℝ) / (N : ℝ)
  let c : Fin N → ℝ := fun i ↦
    sSup ((fun z : ℂ ↦ (Complex.exp (-(θ i : ℂ) * Complex.I) * z).re) '' K) + ε / 4
  have hθ_mem : ∀ i : Fin N, θ i ∈ Set.Ico (0 : ℝ) (2 * Real.pi) := fun i ↦
    ⟨by positivity, (div_lt_iff₀ hN_pos).mpr
      (mul_lt_mul_of_pos_left (Nat.cast_lt.mpr i.isLt) (by positivity))⟩
  have hθ_mono : StrictMono θ := fun i j hij ↦
    div_lt_div_of_pos_right (mul_lt_mul_of_pos_left (Nat.cast_lt.mpr hij) (by positivity)) hN_pos
  have hre_le_R : ∀ (i : Fin N) (z : ℂ), z ∈ K →
      (Complex.exp (-(θ i : ℂ) * Complex.I) * z).re ≤ R := fun i z hz ↦
    (Complex.re_le_norm _).trans (by
      rw [norm_mul, show -(θ i : ℂ) * Complex.I = ((-θ i : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, one_mul]; exact hR_ge z hz)
  have hc_le : ∀ i : Fin N, c i ≤ R + ε / 4 := fun i ↦ by
    have := csSup_le (hK_ne.image _) (by rintro _ ⟨z, hz, rfl⟩; exact hre_le_R i z hz)
    dsimp only [c]; linarith
  have hK_lt : ∀ z ∈ K, ∀ i : Fin N,
      (Complex.exp (-(θ i : ℂ) * Complex.I) * z).re < c i := fun z hz i ↦ by
    have hbdd : BddAbove ((fun z : ℂ ↦ (Complex.exp (-(θ i : ℂ) * Complex.I) * z).re) '' K) :=
      ⟨R, by rintro _ ⟨y, hy, rfl⟩; exact hre_le_R i y hy⟩
    dsimp only [c]; linarith [le_csSup hbdd (Set.mem_image_of_mem _ hz)]
  let P₀ : Set ℂ := {w : ℂ | ∀ i : Fin N, (Complex.exp (-(θ i : ℂ) * Complex.I) * w).re ≤ c i}
  have hP₀_norm : ∀ w ∈ P₀, ‖w‖ ≤ 2 * (R + ε / 4) := fun w hw ↦ by
    have hM₁_ne : (M₁ : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr hM₁_pos)
    have h0 : w.re ≤ R + ε / 4 := by
      have h := (hw ⟨0, by omega⟩).trans (hc_le ⟨0, by omega⟩)
      simpa [θ] using h
    have h1 : w.im ≤ R + ε / 4 := by
      have h := (hw ⟨M₁, by omega⟩).trans (hc_le ⟨M₁, by omega⟩)
      rw [ConvexHalfPlanePolygon.re_exp_neg, show θ ⟨M₁, by omega⟩ = Real.pi / 2 by
        dsimp only [θ, N]; push_cast; field_simp [hM₁_ne]; ring,
        Real.cos_pi_div_two, Real.sin_pi_div_two] at h; linarith
    have h2 : -w.re ≤ R + ε / 4 := by
      have h := (hw ⟨2 * M₁, by omega⟩).trans (hc_le ⟨2 * M₁, by omega⟩)
      rw [ConvexHalfPlanePolygon.re_exp_neg, show θ ⟨2 * M₁, by omega⟩ = Real.pi by
        dsimp only [θ, N]; push_cast; field_simp [hM₁_ne]; ring, Real.cos_pi, Real.sin_pi] at h
      linarith
    have h3 : -w.im ≤ R + ε / 4 := by
      have h := (hw ⟨3 * M₁, by omega⟩).trans (hc_le ⟨3 * M₁, by omega⟩)
      rw [ConvexHalfPlanePolygon.re_exp_neg, show θ ⟨3 * M₁, by omega⟩ = Real.pi + Real.pi / 2 by
        dsimp only [θ, N]; push_cast; field_simp [hM₁_ne]; ring,
        Real.cos_add, Real.sin_add, Real.cos_pi, Real.cos_pi_div_two, Real.sin_pi,
        Real.sin_pi_div_two] at h; linarith
    calc ‖w‖ ≤ |w.re| + |w.im| := Complex.norm_le_abs_re_add_abs_im w
      _ ≤ (R + ε / 4) + (R + ε / 4) := add_le_add (abs_le.mpr ⟨by linarith, h0⟩)
          (abs_le.mpr ⟨by linarith, h1⟩)
      _ = 2 * (R + ε / 4) := by ring
  classical
  let ℱ := Finset.univ.powerset.filter (fun S : Finset (Fin N) ↦
    {w : ℂ | ∀ i ∈ S, (Complex.exp (-(θ i : ℂ) * Complex.I) * w).re ≤ c i} = P₀)
  have hℱ_ne : ℱ.Nonempty := ⟨Finset.univ, Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr (Finset.Subset.refl _), by ext w; simp [P₀]⟩⟩
  obtain ⟨S, hS_mem, hS_min⟩ := Finset.exists_min_image ℱ Finset.card hℱ_ne
  have ⟨a₀, ha₀⟩ := hK_ne
  obtain ⟨P, hP_poly, hP_open⟩ := minimal_polygon_from_finset θ c hθ_mem hθ_mono S P₀
    (Finset.mem_filter.mp hS_mem).2.symm
    ((Metric.isBounded_iff_subset_closedBall (0 : ℂ)).mpr
      ⟨2 * (R + ε / 4), fun w hw ↦ by simpa [Metric.mem_closedBall] using hP₀_norm w hw⟩)
    ⟨a₀, fun i _ ↦ hK_lt a₀ ha₀ i⟩
    (fun T hT ↦ hS_min T (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _),
      hT⟩))
  refine ⟨P, fun z hz ↦ by rw [hP_open]; exact fun i _ ↦ hK_lt z hz i, fun w hw ↦ ?_⟩
  rw [hP_poly] at hw
  obtain ⟨z, hzK, hmin_z⟩ := hK_comp.exists_isMinOn hK_ne
    (continuous_const.sub continuous_id).norm.continuousOn
  refine ⟨z, hzK, ?_⟩
  by_cases hwz : w = z
  · subst hwz; simpa using hε
  · have hd : 0 < ‖w - z‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hwz)
    let v : ℂ := (w - z) / (‖w - z‖ : ℂ)
    have hv_norm : ‖v‖ = 1 := by
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hd.le, div_self (ne_of_gt hd)]
    have hvar : ∀ y ∈ K, (starRingEnd ℂ v * (y - z)).re ≤ 0 := fun y hy ↦ by
      have h2 : starRingEnd ℂ v * (y - z) =
          ((‖w - z‖⁻¹ : ℝ) : ℂ) * (starRingEnd ℂ (w - z) * (y - z)) := by
        dsimp only [v]; rw [map_div₀, Complex.conj_ofReal, div_eq_inv_mul]; push_cast; ring
      rw [h2, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hd.le)
        (closest_point_variational hK_conv hzK (fun y' hy' ↦ hmin_z hy') y hy)
    obtain ⟨ψ, hψ, hv_pol⟩ := ConvexHalfPlanePolygon.polar_angle v
    rw [hv_norm, Complex.ofReal_one, one_mul] at hv_pol
    let idx : ℕ := Nat.floor (ψ * (N : ℝ) / (2 * Real.pi))
    have hψ_nn : 0 ≤ ψ := hψ.1
    have hidx_lt : idx < N := (Nat.floor_lt (by positivity)).mpr
      ((div_lt_iff₀ (by positivity)).mpr (by linarith [mul_lt_mul_of_pos_right hψ.2 hN_pos]))
    let i : Fin N := ⟨idx, hidx_lt⟩
    have hconj_close : ‖Complex.exp (-(θ i : ℂ) * Complex.I) - starRingEnd ℂ v‖ ≤
        2 * Real.pi / (N : ℝ) := by
      have hc1 : starRingEnd ℂ (Complex.exp ((θ i : ℂ) * Complex.I)) =
          Complex.exp (-(θ i : ℂ) * Complex.I) := by rw [← Complex.exp_conj]; congr 1; simp
      rw [← hc1, ← map_sub, Complex.norm_conj, hv_pol]
      refine (norm_exp_sub_exp_le (θ i) ψ).trans ?_
      rw [abs_sub_comm]
      have hfl1 : (idx : ℝ) ≤ ψ * (N : ℝ) / (2 * Real.pi) := Nat.floor_le (by positivity)
      have hfl2 : ψ * (N : ℝ) / (2 * Real.pi) < (idx : ℝ) + 1 := Nat.lt_floor_add_one _
      have h1 := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * Real.pi)).mp hfl1
      have h2 := (div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * Real.pi)).mp hfl2
      have hlow : θ i ≤ ψ := by dsimp only [θ, i]; rw [div_le_iff₀ hN_pos]; linarith
      rw [abs_of_nonneg (by linarith)]
      dsimp only [θ, i]; rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ hN_pos]; linarith
    have hci_bound : c i ≤ (starRingEnd ℂ v * z).re + (2 * Real.pi / (N : ℝ)) * R + ε / 4 := by
      have hs : sSup ((fun y : ℂ ↦ (Complex.exp (-(θ i : ℂ) * Complex.I) * y).re) '' K) ≤
          (starRingEnd ℂ v * z).re + (2 * Real.pi / (N : ℝ)) * R := by
        refine csSup_le (hK_ne.image _) ?_; rintro _ ⟨y, hy, rfl⟩
        have hvy : (starRingEnd ℂ v * y).re ≤ (starRingEnd ℂ v * z).re := by
          have := hvar y hy; rw [mul_sub, Complex.sub_re] at this; linarith
        have hdiff : (Complex.exp (-(θ i : ℂ) * Complex.I) * y).re - (starRingEnd ℂ v * y).re ≤
            (2 * Real.pi / (N : ℝ)) * R := by
          rw [← Complex.sub_re, ← sub_mul]
          exact (Complex.re_le_norm _).trans (by
            rw [norm_mul]; exact mul_le_mul hconj_close (hR_ge y hy) (norm_nonneg _)
              (by positivity))
        linarith
      dsimp only [c]; linarith
    have hvw_bound : (starRingEnd ℂ v * w).re ≤ c i + (2 * Real.pi / (N : ℝ)) * ‖w‖ := by
      have hdiff : (starRingEnd ℂ v * w).re - (Complex.exp (-(θ i : ℂ) * Complex.I) * w).re ≤
          (2 * Real.pi / (N : ℝ)) * ‖w‖ := by
        rw [← Complex.sub_re, ← sub_mul]
        exact (Complex.re_le_norm _).trans (by
          rw [norm_mul, norm_sub_rev]
          exact mul_le_mul_of_nonneg_right hconj_close (norm_nonneg _))
      linarith [hw i]
    have hnorm_eq : ‖w - z‖ = (starRingEnd ℂ v * (w - z)).re := by
      have hmul : starRingEnd ℂ v * (w - z) = (‖w - z‖ : ℂ) := by
        dsimp only [v]; rw [map_div₀, Complex.conj_ofReal, div_mul_eq_mul_div, Complex.conj_mul',
          sq]; field_simp [ne_of_gt hd]
      rw [hmul, Complex.ofReal_re]
    have hB_ge : ‖w‖ + R ≤ B := by dsimp only [B]; linarith [hP₀_norm w hw]
    have hsmall : (2 * Real.pi / (N : ℝ)) * B < ε / 2 := by
      have h1 := (div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * ε)).mp hM₁_gt
      rw [show (N : ℝ) = 4 * (M₁ : ℝ) by dsimp only [N]; push_cast; ring, div_mul_eq_mul_div,
        div_lt_iff₀ (by positivity)]; linarith
    rw [hnorm_eq, mul_sub, Complex.sub_re]
    linarith [mul_le_mul_of_nonneg_left hB_ge (by positivity : 0 ≤ 2 * Real.pi / (N : ℝ))]

end Complex
