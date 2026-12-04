module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Planar Turn Chains and O'Rourke's Extended Cauchy Arm Lemma

This module formalizes directed planar polygonal chains with signed joint turn angles, proves the
extended Cauchy Arm Lemma (allowing bounded reflex turns $\tau'_i \in [-\tau_i, \tau_i]$), and
proves sharpness of the closing-chord convexity hypothesis on a $3$-bar counterexample:

1. **Directed planar turn chains (`PaperLib.Polygon.PlanarTurnChain`)**:
   - Parametrized by initial vertex `start : EuclideanSpace ℝ (Fin 2)`, non-negative bar lengths
     `edgeLen : Fin n → ℝ`, and edge direction angles `edgeAngle : Fin n → ℝ`, with vertices
     `vertex j`, terminal endpoint `endPt`, and internal joint turn angles `turnAngle i`.
   - Rigid-rotation invariance of bar lengths, turn angles, and endpoint distance (`rotate`).
2. **Extended Cauchy Arm Lemma (`PaperLib.Polygon.extended_cauchy_arm_lemma`)**:
   - `PaperLib.Polygon.IsConvexArchChain` (horizontal-chord convex arch) and rotation-invariant
     `PaperLib.Polygon.IsConvexTurnChain`.
   - Complete proof under standard Lean axioms via joint-angle telescoping and cosine monotonicity
     that any bar-preserving reconfiguration satisfying $|\tau'_i| \le \tau_i$ at every internal
     joint satisfies `dist C.start C.endPt ≤ dist C'.start C'.endPt`.
3. **Sharpness of closing-chord convexity**:
   - `PaperLib.Polygon.exists_positive_turn_chain_reconfig_shorter`: existence of $3$-bar chains
     with positive bar lengths, reference turns in $(0, \pi]$, and straightened turns
     $|\tau'_i| \le \tau_i$ (omitting closing-chord convexity) whose endpoint distance strictly
     decreases.

## Main definitions

- `PaperLib.Polygon.PlanarTurnChain`, `PaperLib.Polygon.PlanarTurnChain.edgeVec`,
  `PaperLib.Polygon.PlanarTurnChain.vertex`, `PaperLib.Polygon.PlanarTurnChain.endPt`,
  `PaperLib.Polygon.PlanarTurnChain.turnAngle`, `PaperLib.Polygon.PlanarTurnChain.rotate`
- `PaperLib.Polygon.IsConvexArchChain`, `PaperLib.Polygon.IsConvexTurnChain`

## Main results

- `PaperLib.Polygon.extended_cauchy_arm_lemma_arch`,
  `PaperLib.Polygon.extended_cauchy_arm_lemma`
- `PaperLib.Polygon.exists_positive_turn_chain_reconfig_shorter`

## References

- J. O'Rourke, *An Extension of Cauchy's Arm Lemma with Application to Curve Development*,
  Discrete and Computational Geometry, Springer, 2001, DOI `10.1007/3-540-47738-1_27`.
- E. D. Demaine and J. O'Rourke, *Geometric Folding Algorithms: Linkages, Origami, Polyhedra*,
  Cambridge University Press, 2007, DOI `10.1017/cbo9780511735172`.
- G. M. Ziegler, *Lectures on Polytopes*, Springer, 1995, DOI `10.1007/978-1-4613-8431-1`.
- M. Berger, *Geometry I*, Springer, 1987, ISBN `978-3-540-11658-5`,
  DOI `10.1007/978-3-540-93815-6`.
-/

public section

open Real Set BigOperators

namespace PaperLib.Polygon

/-! ### 1. Directed Planar Turn Chains and Rotation Invariance -/

/-- A directed planar polygonal chain with `n` bars in `EuclideanSpace ℝ (Fin 2)`, specified by its
initial point `start`, bar lengths `edgeLen`, and bar direction angles `edgeAngle`. -/
structure PlanarTurnChain (n : ℕ) where
  /-- Initial endpoint $x_0 \in \mathbb{R}^2$ of the chain. -/
  start : EuclideanSpace ℝ (Fin 2)
  /-- Bar lengths $\ell_0, \dots, \ell_{n-1}$. -/
  edgeLen : Fin n → ℝ
  /-- Non-negativity of all bar lengths. -/
  edgeLen_nonneg : ∀ k : Fin n, 0 ≤ edgeLen k
  /-- Bar direction angles $\varphi_0, \dots, \varphi_{n-1} \in \mathbb{R}$. -/
  edgeAngle : Fin n → ℝ

namespace PlanarTurnChain

section Basic

variable {n : ℕ}

/-- Displacement vector $(\ell_k \cos \varphi_k, \ell_k \sin \varphi_k) \in \mathbb{R}^2$ of bar
`k`. -/
noncomputable def edgeVec (C : PlanarTurnChain n) (k : Fin n) : EuclideanSpace ℝ (Fin 2) :=
  !₂[C.edgeLen k * Real.cos (C.edgeAngle k), C.edgeLen k * Real.sin (C.edgeAngle k)]

theorem edgeVec_def (C : PlanarTurnChain n) (k : Fin n) :
    C.edgeVec k =
      !₂[C.edgeLen k * Real.cos (C.edgeAngle k), C.edgeLen k * Real.sin (C.edgeAngle k)] := by
  rfl

@[simp]
theorem edgeVec_zero_coord (C : PlanarTurnChain n) (k : Fin n) :
    C.edgeVec k 0 = C.edgeLen k * Real.cos (C.edgeAngle k) := by
  simp [edgeVec_def]

@[simp]
theorem edgeVec_one_coord (C : PlanarTurnChain n) (k : Fin n) :
    C.edgeVec k 1 = C.edgeLen k * Real.sin (C.edgeAngle k) := by
  simp [edgeVec_def]

/-- Euclidean norm of the `k`-th bar vector equals `C.edgeLen k`. -/
@[simp]
theorem norm_edgeVec (C : PlanarTurnChain n) (k : Fin n) :
    ‖C.edgeVec k‖ = C.edgeLen k := by
  rw [EuclideanSpace.norm_eq]
  simp only [Fin.sum_univ_two, Fin.isValue, edgeVec_zero_coord, edgeVec_one_coord,
    Real.norm_eq_abs, sq_abs]
  have htrig : (C.edgeLen k * Real.cos (C.edgeAngle k)) ^ 2 +
      (C.edgeLen k * Real.sin (C.edgeAngle k)) ^ 2 = C.edgeLen k ^ 2 := by
    calc (C.edgeLen k * Real.cos (C.edgeAngle k)) ^ 2 +
          (C.edgeLen k * Real.sin (C.edgeAngle k)) ^ 2
      _ = C.edgeLen k ^ 2 * (Real.cos (C.edgeAngle k) ^ 2 + Real.sin (C.edgeAngle k) ^ 2) := by
          ring
      _ = C.edgeLen k ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
  rw [htrig, Real.sqrt_sq (C.edgeLen_nonneg k)]

/-- The `j`-th vertex $x_j = x_0 + \sum_{k < j} e_k$ along `C` (`j : Fin (n + 1)`). -/
noncomputable def vertex (C : PlanarTurnChain n) (j : Fin (n + 1)) :
    EuclideanSpace ℝ (Fin 2) :=
  C.start + ∑ k : Fin n with k.1 < j.1, C.edgeVec k

theorem vertex_def (C : PlanarTurnChain n) (j : Fin (n + 1)) :
    C.vertex j = C.start + ∑ k : Fin n with k.1 < j.1, C.edgeVec k := by
  rfl

@[simp]
theorem vertex_zero (C : PlanarTurnChain n) : C.vertex 0 = C.start := by
  simp [vertex_def]

/-- Terminal endpoint $x_n = x_0 + \sum_{k=0}^{n-1} e_k$ of the chain `C`. -/
noncomputable def endPt (C : PlanarTurnChain n) : EuclideanSpace ℝ (Fin 2) :=
  C.start + ∑ k : Fin n, C.edgeVec k

theorem endPt_def (C : PlanarTurnChain n) :
    C.endPt = C.start + ∑ k : Fin n, C.edgeVec k := by
  rfl

@[simp]
theorem vertex_last (C : PlanarTurnChain n) : C.vertex (Fin.last n) = C.endPt := by
  rw [vertex_def, endPt_def]
  congr 1
  refine Finset.sum_subset (Finset.subset_univ _) fun k _ hk ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, Fin.val_last, true_and] at hk
  exact absurd k.2 hk

/-- Total chord vector `C.endPt - C.start = ∑ k, C.edgeVec k`. -/
theorem endPt_sub_start (C : PlanarTurnChain n) :
    C.endPt - C.start = ∑ k : Fin n, C.edgeVec k := by
  rw [endPt_def, add_sub_cancel_left]

/-- Signed turn angle $\tau_i = \varphi_i - \varphi_{i+1}$ at internal joint `i : Fin (n - 1)`. -/
def turnAngle (C : PlanarTurnChain n) (i : Fin (n - 1)) : ℝ :=
  C.edgeAngle ⟨i.1, by omega⟩ - C.edgeAngle ⟨i.1 + 1, by omega⟩

theorem turnAngle_def (C : PlanarTurnChain n) (i : Fin (n - 1)) :
    C.turnAngle i = C.edgeAngle ⟨i.1, by omega⟩ - C.edgeAngle ⟨i.1 + 1, by omega⟩ := by
  rfl

/-- Rigid rotation of all bar angles of `C` by a uniform angle `δ : ℝ` (anchored at the origin). -/
def rotate (C : PlanarTurnChain n) (δ : ℝ) : PlanarTurnChain n where
  start := 0
  edgeLen := C.edgeLen
  edgeLen_nonneg := C.edgeLen_nonneg
  edgeAngle k := C.edgeAngle k + δ

theorem rotate_def (C : PlanarTurnChain n) (δ : ℝ) :
    C.rotate δ = ⟨0, C.edgeLen, C.edgeLen_nonneg, fun k ↦ C.edgeAngle k + δ⟩ := by
  rfl

@[simp]
theorem rotate_edgeLen (C : PlanarTurnChain n) (δ : ℝ) :
    (C.rotate δ).edgeLen = C.edgeLen := by
  rfl

@[simp]
theorem rotate_edgeAngle (C : PlanarTurnChain n) (δ : ℝ) (k : Fin n) :
    (C.rotate δ).edgeAngle k = C.edgeAngle k + δ := by
  rfl

@[simp]
theorem rotate_turnAngle (C : PlanarTurnChain n) (δ : ℝ) (i : Fin (n - 1)) :
    (C.rotate δ).turnAngle i = C.turnAngle i := by
  simp [turnAngle_def]

/-- Uniform rotation preserves the Euclidean distance between `start` and `endPt`. -/
theorem dist_start_endPt_rotate (C : PlanarTurnChain n) (δ : ℝ) :
    dist (C.rotate δ).start (C.rotate δ).endPt = dist C.start C.endPt := by
  rw [dist_comm (C.rotate δ).start, dist_eq_norm, (C.rotate δ).endPt_sub_start,
    dist_comm C.start, dist_eq_norm, C.endPt_sub_start]
  set X := ∑ k : Fin n, C.edgeLen k * Real.cos (C.edgeAngle k)
  set Y := ∑ k : Fin n, C.edgeLen k * Real.sin (C.edgeAngle k)
  have hsum0 : (∑ k : Fin n, C.edgeVec k) 0 = X := by simp [X]
  have hsum1 : (∑ k : Fin n, C.edgeVec k) 1 = Y := by simp [Y]
  have hrot0 : (∑ k : Fin n, (C.rotate δ).edgeVec k) 0 = X * Real.cos δ - Y * Real.sin δ := by
    calc (∑ k : Fin n, (C.rotate δ).edgeVec k) 0
      _ = ∑ k : Fin n, C.edgeLen k * Real.cos (C.edgeAngle k + δ) := by simp
      _ = ∑ k : Fin n, ((C.edgeLen k * Real.cos (C.edgeAngle k)) * Real.cos δ -
            (C.edgeLen k * Real.sin (C.edgeAngle k)) * Real.sin δ) := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Real.cos_add]
          ring
      _ = X * Real.cos δ - Y * Real.sin δ := by
          rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_mul]
  have hrot1 : (∑ k : Fin n, (C.rotate δ).edgeVec k) 1 = X * Real.sin δ + Y * Real.cos δ := by
    calc (∑ k : Fin n, (C.rotate δ).edgeVec k) 1
      _ = ∑ k : Fin n, C.edgeLen k * Real.sin (C.edgeAngle k + δ) := by simp
      _ = ∑ k : Fin n, ((C.edgeLen k * Real.cos (C.edgeAngle k)) * Real.sin δ +
            (C.edgeLen k * Real.sin (C.edgeAngle k)) * Real.cos δ) := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Real.sin_add]
          ring
      _ = X * Real.sin δ + Y * Real.cos δ := by
          rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul]
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  simp only [Fin.sum_univ_two, Fin.isValue, Real.norm_eq_abs, sq_abs, hrot0, hrot1, hsum0, hsum1]
  congr 1
  calc (X * Real.cos δ - Y * Real.sin δ) ^ 2 + (X * Real.sin δ + Y * Real.cos δ) ^ 2
    _ = (X ^ 2 + Y ^ 2) * (Real.cos δ ^ 2 + Real.sin δ ^ 2) := by ring
    _ = X ^ 2 + Y ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]

end Basic

end PlanarTurnChain

/-! ### 2. Convex Arch Chains and O'Rourke's Extended Cauchy Arm Lemma -/

/-- A chain `C : PlanarTurnChain n` is a **horizontal convex arch chain** if its chord lies along
the non-negative $x$-axis (`∑ e_k.y = 0` and `0 ≤ ∑ e_k.x`), all internal joint turns are
non-negative (`0 ≤ turnAngle i`), and all bar angles stay within `[−π, π]` (`edgeAngle 0 ≤ π` and
`−π ≤ edgeAngle (n − 1)` when `0 < n`), i.e., `C` together with its closing chord bounds a convex
planar polygon. -/
structure IsConvexArchChain {n : ℕ} (C : PlanarTurnChain n) : Prop where
  /-- Non-negative clockwise arch turns at every internal joint. -/
  turn_nonneg : ∀ i : Fin (n - 1), 0 ≤ C.turnAngle i
  /-- Chord is horizontal: vertical displacement vanishes. -/
  sum_sin_eq_zero : ∑ k : Fin n, C.edgeLen k * Real.sin (C.edgeAngle k) = 0
  /-- Chord points in the non-negative $x$-direction. -/
  sum_cos_nonneg : 0 ≤ ∑ k : Fin n, C.edgeLen k * Real.cos (C.edgeAngle k)
  /-- First bar angle is bounded above by $\pi$. -/
  first_angle_le_pi : ∀ h : 0 < n, C.edgeAngle ⟨0, h⟩ ≤ Real.pi
  /-- Last bar angle is bounded below by $-\pi$. -/
  neg_pi_le_last_angle : ∀ h : 0 < n, -Real.pi ≤ C.edgeAngle ⟨n - 1, Nat.sub_lt h zero_lt_one⟩

/-- Rotation- and translation-invariant **convex turn chain**: a planar turn chain that becomes a
horizontal convex arch chain after some rigid rotation $\theta_0 \in \mathbb{R}$. -/
def IsConvexTurnChain {n : ℕ} (C : PlanarTurnChain n) : Prop :=
  ∃ θ₀ : ℝ, IsConvexArchChain (C.rotate (-θ₀))

theorem isConvexTurnChain_def {n : ℕ} (C : PlanarTurnChain n) :
    IsConvexTurnChain C = ∃ θ₀ : ℝ, IsConvexArchChain (C.rotate (-θ₀)) := by
  rfl

@[grind =]
theorem isConvexTurnChain_iff {n : ℕ} {C : PlanarTurnChain n} :
    IsConvexTurnChain C ↔ ∃ θ₀ : ℝ, IsConvexArchChain (C.rotate (-θ₀)) := by
  rfl

theorem IsConvexArchChain.isConvexTurnChain {n : ℕ} {C : PlanarTurnChain n}
    (hC : IsConvexArchChain C) : IsConvexTurnChain C := by
  refine ⟨0, ?_⟩
  rcases hC with ⟨ht, hs, hc, hf, hl⟩
  refine ⟨fun i ↦ by simpa using ht i, by simpa using hs, by simpa using hc,
    fun h ↦ by simpa using hf h, fun h ↦ by simpa using hl h⟩

private lemma edgeAngle_antitone_of_turn_nonneg {n : ℕ} {C : PlanarTurnChain n}
    (ht : ∀ i : Fin (n - 1), 0 ≤ C.turnAngle i) {a b : ℕ} (hab : a ≤ b) (hb : b < n) :
    C.edgeAngle ⟨b, hb⟩ ≤ C.edgeAngle ⟨a, lt_of_le_of_lt hab hb⟩ := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
  induction d with
  | zero => simp
  | succ d ih =>
    have had : a + d < n - 1 := by omega
    have hstep := ht ⟨a + d, had⟩
    rw [PlanarTurnChain.turnAngle_def] at hstep
    dsimp at hstep
    have hidx : (⟨a + d + 1, hb⟩ : Fin n) = ⟨a + (d + 1), hb⟩ := by ext; dsimp; omega
    rw [hidx] at hstep
    have hih := ih (Nat.le_add_right a d) (by omega)
    linarith

private lemma abs_edgeAngle_diff_le {n : ℕ} {C C' : PlanarTurnChain n}
    (hbound : ∀ i : Fin (n - 1), |C'.turnAngle i| ≤ C.turnAngle i)
    {a b : ℕ} (hab : a ≤ b) (hb : b < n) :
    |C'.edgeAngle ⟨a, lt_of_le_of_lt hab hb⟩ - C'.edgeAngle ⟨b, hb⟩| ≤
      C.edgeAngle ⟨a, lt_of_le_of_lt hab hb⟩ - C.edgeAngle ⟨b, hb⟩ := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
  induction d with
  | zero => simp
  | succ d ih =>
    have had : a + d < n - 1 := by omega
    have hstep := hbound ⟨a + d, had⟩
    rw [PlanarTurnChain.turnAngle_def, PlanarTurnChain.turnAngle_def] at hstep
    dsimp at hstep
    have hih := ih (Nat.le_add_right a d) (by omega)
    have hidx : (⟨a + (d + 1), hb⟩ : Fin n) = ⟨a + d + 1, hb⟩ := by ext; dsimp; omega
    have hsplit : C'.edgeAngle ⟨a, lt_of_le_of_lt (Nat.le_add_right a (d + 1)) hb⟩ -
        C'.edgeAngle ⟨a + (d + 1), hb⟩ =
        (C'.edgeAngle ⟨a, by omega⟩ - C'.edgeAngle ⟨a + d, by omega⟩) +
          (C'.edgeAngle ⟨a + d, by omega⟩ - C'.edgeAngle ⟨a + d + 1, hb⟩) := by
      rw [hidx]; ring
    have hsplitC : C.edgeAngle ⟨a, lt_of_le_of_lt (Nat.le_add_right a (d + 1)) hb⟩ -
        C.edgeAngle ⟨a + (d + 1), hb⟩ =
        (C.edgeAngle ⟨a, by omega⟩ - C.edgeAngle ⟨a + d, by omega⟩) +
          (C.edgeAngle ⟨a + d, by omega⟩ - C.edgeAngle ⟨a + d + 1, hb⟩) := by
      rw [hidx]; ring
    rw [hsplit, hsplitC]
    exact (abs_add_le _ _).trans (add_le_add hih hstep)

private lemma exists_arch_transition {n : ℕ} (hn : 0 < n) {C : PlanarTurnChain n}
    (h0 : 0 < C.edgeAngle ⟨0, hn⟩)
    (hlast : C.edgeAngle ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ < 0) :
    ∃ m : ℕ, ∃ hm : m + 1 < n,
      0 ≤ C.edgeAngle ⟨m, Nat.lt_of_succ_lt hm⟩ ∧ C.edgeAngle ⟨m + 1, hm⟩ ≤ 0 := by
  suffices ∀ k : ℕ, (hk : k < n) → C.edgeAngle ⟨k, hk⟩ < 0 →
      ∃ m : ℕ, ∃ hm : m + 1 < n,
        0 ≤ C.edgeAngle ⟨m, Nat.lt_of_succ_lt hm⟩ ∧ C.edgeAngle ⟨m + 1, hm⟩ ≤ 0 by
    exact this (n - 1) (Nat.sub_lt hn zero_lt_one) hlast
  intro k
  induction k with
  | zero =>
    intro hk hlt
    exact absurd hlt (not_lt_of_ge h0.le)
  | succ k ih =>
    intro hk hlt
    by_cases hprev : 0 ≤ C.edgeAngle ⟨k, Nat.lt_of_succ_lt hk⟩
    · exact ⟨k, hk, hprev, hlt.le⟩
    · exact ih (Nat.lt_of_succ_lt hk) (lt_of_not_ge hprev)

private lemma exists_rotation_abs_le {n : ℕ} {C C' : PlanarTurnChain n}
    (hC : IsConvexArchChain C)
    (hbound : ∀ i : Fin (n - 1), |C'.turnAngle i| ≤ C.turnAngle i) :
    ∃ δ : ℝ, ∀ k : Fin n, |C'.edgeAngle k + δ| ≤ |C.edgeAngle k| ∧ |C.edgeAngle k| ≤ Real.pi := by
  by_cases hn : 0 < n
  · by_cases htop : C.edgeAngle ⟨0, hn⟩ ≤ 0
    · refine ⟨-C'.edgeAngle ⟨0, hn⟩, fun k ↦ ?_⟩
      have hkle : C.edgeAngle k ≤ C.edgeAngle ⟨0, hn⟩ :=
        edgeAngle_antitone_of_turn_nonneg hC.turn_nonneg (Nat.zero_le k.1) k.2
      have hk_neg : C.edgeAngle k ≤ 0 := hkle.trans htop
      have hlast : C.edgeAngle ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ ≤ C.edgeAngle k :=
        edgeAngle_antitone_of_turn_nonneg hC.turn_nonneg (Nat.le_sub_one_of_lt k.2)
          (Nat.sub_lt hn zero_lt_one)
      have hdiff := abs_edgeAngle_diff_le hbound (Nat.zero_le k.1) k.2
      rw [abs_sub_comm] at hdiff
      refine ⟨?_, ?_⟩
      · rw [abs_of_nonpos hk_neg]
        have heq : C'.edgeAngle k + -C'.edgeAngle ⟨0, hn⟩ =
            C'.edgeAngle k - C'.edgeAngle ⟨0, hn⟩ := by ring
        rw [heq]
        linarith
      · rw [abs_of_nonpos hk_neg]
        linarith [hC.neg_pi_le_last_angle hn]
    · by_cases hbot : 0 ≤ C.edgeAngle ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩
      · refine ⟨-C'.edgeAngle ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩, fun k ↦ ?_⟩
        have hlast_le : C.edgeAngle ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ ≤ C.edgeAngle k :=
          edgeAngle_antitone_of_turn_nonneg hC.turn_nonneg (Nat.le_sub_one_of_lt k.2)
            (Nat.sub_lt hn zero_lt_one)
        have hk_pos : 0 ≤ C.edgeAngle k := hbot.trans hlast_le
        have hk0 : C.edgeAngle k ≤ C.edgeAngle ⟨0, hn⟩ :=
          edgeAngle_antitone_of_turn_nonneg hC.turn_nonneg (Nat.zero_le k.1) k.2
        have hdiff := abs_edgeAngle_diff_le hbound (Nat.le_sub_one_of_lt k.2)
          (Nat.sub_lt hn zero_lt_one)
        refine ⟨?_, ?_⟩
        · rw [abs_of_nonneg hk_pos]
          have heq : C'.edgeAngle k + -C'.edgeAngle ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ =
              C'.edgeAngle k - C'.edgeAngle ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ := by ring
          rw [heq]
          linarith
        · rw [abs_of_nonneg hk_pos]
          linarith [hC.first_angle_le_pi hn]
      · obtain ⟨m, hm1, hm_pos, hm1_neg⟩ :=
          exists_arch_transition hn (lt_of_not_ge htop) (lt_of_not_ge hbot)
        have hm : m < n := Nat.lt_of_succ_lt hm1
        have htm := hbound ⟨m, by omega⟩
        rw [PlanarTurnChain.turnAngle_def, PlanarTurnChain.turnAngle_def] at htm
        rcases abs_le.mp htm with ⟨htm_lo, htm_hi⟩
        set lo := max (-C.edgeAngle ⟨m, hm⟩ - C'.edgeAngle ⟨m, hm⟩)
          (C.edgeAngle ⟨m + 1, hm1⟩ - C'.edgeAngle ⟨m + 1, hm1⟩)
        set hi := min (C.edgeAngle ⟨m, hm⟩ - C'.edgeAngle ⟨m, hm⟩)
          (-C.edgeAngle ⟨m + 1, hm1⟩ - C'.edgeAngle ⟨m + 1, hm1⟩)
        have hlo_hi : lo ≤ hi := by
          simp only [lo, hi, max_le_iff, le_min_iff]
          exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
        refine ⟨(lo + hi) / 2, fun k ↦ ?_⟩
        set δ := (lo + hi) / 2
        have hδ_lo : lo ≤ δ := by dsimp [δ]; linarith
        have hδ_hi : δ ≤ hi := by dsimp [δ]; linarith
        have hm_abs : |C'.edgeAngle ⟨m, hm⟩ + δ| ≤ C.edgeAngle ⟨m, hm⟩ := by
          rw [abs_le]
          have h1 : -C.edgeAngle ⟨m, hm⟩ - C'.edgeAngle ⟨m, hm⟩ ≤ lo := le_max_left _ _
          have h2 : hi ≤ C.edgeAngle ⟨m, hm⟩ - C'.edgeAngle ⟨m, hm⟩ := min_le_left _ _
          exact ⟨by linarith, by linarith⟩
        have hm1_abs : |C'.edgeAngle ⟨m + 1, hm1⟩ + δ| ≤ -C.edgeAngle ⟨m + 1, hm1⟩ := by
          rw [abs_le]
          have h1 : C.edgeAngle ⟨m + 1, hm1⟩ - C'.edgeAngle ⟨m + 1, hm1⟩ ≤ lo := le_max_right _ _
          have h2 : hi ≤ -C.edgeAngle ⟨m + 1, hm1⟩ - C'.edgeAngle ⟨m + 1, hm1⟩ := min_le_right _ _
          exact ⟨by linarith, by linarith⟩
        by_cases hkm : k.1 ≤ m
        · have hk_pos : 0 ≤ C.edgeAngle k :=
            hm_pos.trans (edgeAngle_antitone_of_turn_nonneg hC.turn_nonneg hkm hm)
          have hk0 : C.edgeAngle k ≤ C.edgeAngle ⟨0, hn⟩ :=
            edgeAngle_antitone_of_turn_nonneg hC.turn_nonneg (Nat.zero_le k.1) k.2
          have hdiff := abs_edgeAngle_diff_le hbound hkm hm
          refine ⟨?_, ?_⟩
          · rw [abs_of_nonneg hk_pos]
            have hsplit : C'.edgeAngle k + δ =
                (C'.edgeAngle k - C'.edgeAngle ⟨m, hm⟩) + (C'.edgeAngle ⟨m, hm⟩ + δ) := by ring
            rw [hsplit]
            exact (abs_add_le _ _).trans (by linarith)
          · rw [abs_of_nonneg hk_pos]
            linarith [hC.first_angle_le_pi hn]
        · have hmk : m + 1 ≤ k.1 := by omega
          have hk_neg : C.edgeAngle k ≤ 0 :=
            (edgeAngle_antitone_of_turn_nonneg hC.turn_nonneg hmk k.2).trans hm1_neg
          have hlast_le : C.edgeAngle ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ ≤ C.edgeAngle k :=
            edgeAngle_antitone_of_turn_nonneg hC.turn_nonneg (Nat.le_sub_one_of_lt k.2)
              (Nat.sub_lt hn zero_lt_one)
          have hdiff := abs_edgeAngle_diff_le hbound hmk k.2
          rw [abs_sub_comm] at hdiff
          refine ⟨?_, ?_⟩
          · rw [abs_of_nonpos hk_neg]
            have hsplit : C'.edgeAngle k + δ =
                (C'.edgeAngle k - C'.edgeAngle ⟨m + 1, hm1⟩) +
                  (C'.edgeAngle ⟨m + 1, hm1⟩ + δ) := by ring
            rw [hsplit]
            exact (abs_add_le _ _).trans (by linarith)
          · rw [abs_of_nonpos hk_neg]
            linarith [hC.neg_pi_le_last_angle hn]
  · refine ⟨0, fun k ↦ absurd (Nat.zero_lt_of_lt k.2) hn⟩

private lemma cos_le_cos_of_abs_le {x y : ℝ} (hxy : |x| ≤ |y|) (hy : |y| ≤ Real.pi) :
    Real.cos y ≤ Real.cos x := by
  rw [← Real.cos_abs x, ← Real.cos_abs y]
  exact Real.strictAntiOn_cos.antitoneOn ⟨abs_nonneg x, hxy.trans hy⟩ ⟨abs_nonneg y, hy⟩ hxy

/-- **Extended Cauchy Arm Lemma (horizontal arch form)**: reconfiguring a horizontal convex arch
chain `C` to `C'` with identical bar lengths and bounded signed turn angles `|τ'_i| ≤ τ_i`
monotonically increases the endpoint distance `dist C.start C.endPt ≤ dist C'.start C'.endPt`. -/
theorem extended_cauchy_arm_lemma_arch {n : ℕ} {C C' : PlanarTurnChain n}
    (hC : IsConvexArchChain C) (hlen : C'.edgeLen = C.edgeLen)
    (hbound : ∀ i : Fin (n - 1), |C'.turnAngle i| ≤ C.turnAngle i) :
    dist C.start C.endPt ≤ dist C'.start C'.endPt := by
  obtain ⟨δ, hδ⟩ := exists_rotation_abs_le hC hbound
  rw [← C'.dist_start_endPt_rotate δ]
  have hdC : dist C.start C.endPt = ∑ k : Fin n, C.edgeLen k * Real.cos (C.edgeAngle k) := by
    rw [dist_comm, dist_eq_norm, C.endPt_sub_start, EuclideanSpace.norm_eq]
    simp only [Fin.sum_univ_two, Fin.isValue, Real.norm_eq_abs, sq_abs]
    have h0 : (∑ k : Fin n, C.edgeVec k) 0 =
        ∑ k : Fin n, C.edgeLen k * Real.cos (C.edgeAngle k) := by simp
    have h1 : (∑ k : Fin n, C.edgeVec k) 1 = 0 := by
      simpa using hC.sum_sin_eq_zero
    rw [h0, h1]
    have hsq : (∑ k : Fin n, C.edgeLen k * Real.cos (C.edgeAngle k)) ^ 2 + (0 : ℝ) ^ 2 =
        (∑ k : Fin n, C.edgeLen k * Real.cos (C.edgeAngle k)) ^ 2 := by ring
    rw [hsq, Real.sqrt_sq hC.sum_cos_nonneg]
  have hx_le : (∑ k : Fin n, C.edgeLen k * Real.cos (C'.edgeAngle k + δ)) ≤
      dist (C'.rotate δ).start (C'.rotate δ).endPt := by
    rw [dist_comm, dist_eq_norm, (C'.rotate δ).endPt_sub_start, EuclideanSpace.norm_eq]
    simp only [Fin.sum_univ_two, Fin.isValue, Real.norm_eq_abs, sq_abs]
    have h0 : (∑ k : Fin n, (C'.rotate δ).edgeVec k) 0 =
        ∑ k : Fin n, C.edgeLen k * Real.cos (C'.edgeAngle k + δ) := by
      simp [hlen]
    rw [h0]
    refine (le_abs_self _).trans ?_
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))
  rw [hdC]
  refine (Finset.sum_le_sum fun k _ ↦ ?_).trans hx_le
  exact mul_le_mul_of_nonneg_left (cos_le_cos_of_abs_le (hδ k).1 (hδ k).2) (C.edgeLen_nonneg k)

/-- **O'Rourke's Extended Cauchy Arm Lemma**: for any convex planar turn chain `C` and any planar
turn chain `C'` with the same bar lengths `C'.edgeLen = C.edgeLen` and bounded signed turn angles
`|C'.turnAngle i| ≤ C.turnAngle i` (equivalently `-τ_i ≤ τ'_i ≤ τ_i`) at every internal joint,
the endpoint distance does not decrease: `dist C.start C.endPt ≤ dist C'.start C'.endPt`. -/
theorem extended_cauchy_arm_lemma {n : ℕ} {C C' : PlanarTurnChain n}
    (hC : IsConvexTurnChain C) (hlen : C'.edgeLen = C.edgeLen)
    (hbound : ∀ i : Fin (n - 1), |C'.turnAngle i| ≤ C.turnAngle i) :
    dist C.start C.endPt ≤ dist C'.start C'.endPt := by
  rcases isConvexTurnChain_iff.mp hC with ⟨θ₀, harch⟩
  rw [← C.dist_start_endPt_rotate (-θ₀)]
  refine extended_cauchy_arm_lemma_arch harch (by simp [hlen]) fun i ↦ ?_
  simpa using hbound i

/-! ### 3. Sharpness of Closing-Chord Convexity -/

/-- **Sharpness of closing-chord convexity in Cauchy's Arm Lemma**: there exist two $3$-bar planar
chains `C, C'` with identical strictly positive bar lengths `0 < C.edgeLen k`, strictly positive
reference joint turns `0 < C.turnAngle i ≤ π` (omitting only closing-chord convexity), and
straightened turns `|C'.turnAngle i| ≤ C.turnAngle i` whose endpoint distance strictly
*decreases*: `dist C'.start C'.endPt < dist C.start C.endPt`. -/
theorem exists_positive_turn_chain_reconfig_shorter :
    ∃ C C' : PlanarTurnChain 3,
      C'.edgeLen = C.edgeLen ∧
      (∀ k : Fin 3, 0 < C.edgeLen k) ∧
      (∀ i : Fin 2, 0 < C.turnAngle i ∧ C.turnAngle i ≤ Real.pi) ∧
      (∀ i : Fin 2, |C'.turnAngle i| ≤ C.turnAngle i) ∧
      dist C'.start C'.endPt < dist C.start C.endPt := by
  let len : Fin 3 → ℝ := ![2, 1 / 2, 2]
  have hlen_pos : ∀ k : Fin 3, 0 < len k := by
    intro k; fin_cases k <;> norm_num [len]
  have hlen : ∀ k : Fin 3, 0 ≤ len k := fun k ↦ (hlen_pos k).le
  let C : PlanarTurnChain 3 :=
    { start := 0
      edgeLen := len
      edgeLen_nonneg := hlen
      edgeAngle := ![2 * Real.pi / 3, 0, -(2 * Real.pi / 3)] }
  let C' : PlanarTurnChain 3 :=
    { start := 0
      edgeLen := len
      edgeLen_nonneg := hlen
      edgeAngle := ![Real.pi / 2, 0, -(Real.pi / 2)] }
  have hlen0 : C.edgeLen 0 = 2 := rfl
  have hlen1 : C.edgeLen 1 = 1 / 2 := rfl
  have hlen2 : C.edgeLen 2 = 2 := rfl
  have hlen'0 : C'.edgeLen 0 = 2 := rfl
  have hlen'1 : C'.edgeLen 1 = 1 / 2 := rfl
  have hlen'2 : C'.edgeLen 2 = 2 := rfl
  have hC0 : C.edgeAngle 0 = 2 * Real.pi / 3 := rfl
  have hC1 : C.edgeAngle 1 = 0 := rfl
  have hC2 : C.edgeAngle 2 = -(2 * Real.pi / 3) := rfl
  have hC'0 : C'.edgeAngle 0 = Real.pi / 2 := rfl
  have hC'1 : C'.edgeAngle 1 = 0 := rfl
  have hC'2 : C'.edgeAngle 2 = -(Real.pi / 2) := rfl
  refine ⟨C, C', rfl, hlen_pos, ?_, ?_, ?_⟩
  · intro i
    fin_cases i
    · change 0 < C.edgeAngle 0 - C.edgeAngle 1 ∧ C.edgeAngle 0 - C.edgeAngle 1 ≤ Real.pi
      rw [hC0, hC1]
      constructor <;> linarith [Real.pi_pos]
    · change 0 < C.edgeAngle 1 - C.edgeAngle 2 ∧ C.edgeAngle 1 - C.edgeAngle 2 ≤ Real.pi
      rw [hC1, hC2]
      constructor <;> linarith [Real.pi_pos]
  · intro i
    fin_cases i
    · change |C'.edgeAngle 0 - C'.edgeAngle 1| ≤ C.edgeAngle 0 - C.edgeAngle 1
      rw [hC'0, hC'1, hC0, hC1, abs_of_nonneg (by linarith [Real.pi_pos])]
      linarith [Real.pi_pos]
    · change |C'.edgeAngle 1 - C'.edgeAngle 2| ≤ C.edgeAngle 1 - C.edgeAngle 2
      rw [hC'1, hC'2, hC1, hC2, abs_of_nonneg (by linarith [Real.pi_pos])]
      linarith [Real.pi_pos]
  · have hcos23 : Real.cos (2 * Real.pi / 3) = -(1 / 2) := by
      have : (2 * Real.pi / 3 : ℝ) = Real.pi - Real.pi / 3 := by ring
      rw [this, Real.cos_pi_sub, Real.cos_pi_div_three]
    have hdC : dist C.start C.endPt = 3 / 2 := by
      rw [dist_comm, dist_eq_norm, C.endPt_sub_start, EuclideanSpace.norm_eq]
      simp only [Fin.sum_univ_three, Fin.sum_univ_two, Fin.isValue, Real.norm_eq_abs, sq_abs,
        PlanarTurnChain.edgeVec_zero_coord, PlanarTurnChain.edgeVec_one_coord, PiLp.add_apply]
      rw [hlen0, hlen1, hlen2, hC0, hC1, hC2, Real.cos_zero, Real.sin_zero, Real.cos_neg,
        Real.sin_neg, hcos23]
      have hsq : ((2 * -(1 / 2) + 1 / 2 * 1 + 2 * -(1 / 2)) ^ 2 +
          (2 * Real.sin (2 * Real.pi / 3) + 1 / 2 * 0 +
            2 * -Real.sin (2 * Real.pi / 3)) ^ 2 : ℝ) = (3 / 2 : ℝ) ^ 2 := by ring
      rw [hsq, Real.sqrt_sq (by norm_num)]
    have hdC' : dist C'.start C'.endPt = 1 / 2 := by
      rw [dist_comm, dist_eq_norm, C'.endPt_sub_start, EuclideanSpace.norm_eq]
      simp only [Fin.sum_univ_three, Fin.sum_univ_two, Fin.isValue, Real.norm_eq_abs, sq_abs,
        PlanarTurnChain.edgeVec_zero_coord, PlanarTurnChain.edgeVec_one_coord, PiLp.add_apply]
      rw [hlen'0, hlen'1, hlen'2, hC'0, hC'1, hC'2, Real.cos_neg, Real.sin_neg,
        Real.cos_pi_div_two, Real.sin_pi_div_two, Real.cos_zero, Real.sin_zero]
      have hsq : (((2 * 0 + 1 / 2 * 1 + 2 * 0) ^ 2 +
          (2 * 1 + 1 / 2 * 0 + 2 * -1) ^ 2) : ℝ) = (1 / 2 : ℝ) ^ 2 := by ring
      rw [hsq, Real.sqrt_sq (by norm_num)]
    rw [hdC, hdC']
    norm_num

end PaperLib.Polygon
