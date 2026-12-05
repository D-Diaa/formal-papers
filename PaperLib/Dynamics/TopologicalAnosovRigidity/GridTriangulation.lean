module

public import PaperLib.Dynamics.TopologicalAnosovRigidity.GridFoliation

/-!
# Standard `N × N` Grid Triangulation Geometry

Combinatorial and planar geometry of the standard `N × N` grid triangulation of `[0, N]²`:
vertices `GridPt N`, counterclockwise triangles `GridTri N`, edge involution `triNeighbor`,
pairwise disjoint open interiors `inTriInt`, disjointness of open edges
(`triEdge_open_disjoint`), and disjointness of non-crossing chords inside a triangle.
-/

@[expose] public section

namespace Dynamics

open Complex Filter Metric Set Topology

/-! ### 1. Standard `N × N` grid triangulation of `[0, N]²` -/

section GridTriangulation

/-- Grid vertices of `[0, N]²`. -/
abbrev GridPt (N : ℕ) := Fin (N + 1) × Fin (N + 1)

/-- Embedding of a grid vertex into `ℂ`. -/
def gridPtC {N : ℕ} (p : GridPt N) : ℂ := ⟨(p.1 : ℝ), (p.2 : ℝ)⟩

@[simp] lemma gridPtC_re {N : ℕ} (p : GridPt N) : (gridPtC p).re = (p.1 : ℝ) := rfl

@[simp] lemma gridPtC_im {N : ℕ} (p : GridPt N) : (gridPtC p).im = (p.2 : ℝ) := rfl

lemma gridPtC_injective {N : ℕ} : Function.Injective (@gridPtC N) := by
  intro p q h
  have hre : (p.1.1 : ℝ) = (q.1.1 : ℝ) := congrArg Complex.re h
  have him : (p.2.1 : ℝ) = (q.2.1 : ℝ) := congrArg Complex.im h
  exact Prod.ext (Fin.ext (Nat.cast_injective hre)) (Fin.ext (Nat.cast_injective him))

/-- Triangles of the `N × N` grid: `(i, j, false)` is the lower-right triangle with vertices
`(i, j), (i + 1, j), (i + 1, j + 1)`, and `(i, j, true)` is the upper-left triangle with vertices
`(i, j), (i + 1, j + 1), (i, j + 1)`. Both are oriented counterclockwise. -/
abbrev GridTri (N : ℕ) := Fin N × Fin N × Bool

/-- Counterclockwise vertices of a grid triangle `T`. -/
def triVert {N : ℕ} (T : GridTri N) (k : Fin 3) : GridPt N :=
  let i : ℕ := T.1.1
  let j : ℕ := T.2.1.1
  let hi0 : i < N + 1 := Nat.lt_succ_of_lt T.1.2
  let hj0 : j < N + 1 := Nat.lt_succ_of_lt T.2.1.2
  let hi1 : i + 1 < N + 1 := Nat.succ_lt_succ T.1.2
  let hj1 : j + 1 < N + 1 := Nat.succ_lt_succ T.2.1.2
  match T.2.2, k with
  | false, ⟨0, _⟩ => (⟨i, hi0⟩, ⟨j, hj0⟩)
  | false, ⟨1, _⟩ => (⟨i + 1, hi1⟩, ⟨j, hj0⟩)
  | false, ⟨2, _⟩ => (⟨i + 1, hi1⟩, ⟨j + 1, hj1⟩)
  | true, ⟨0, _⟩ => (⟨i, hi0⟩, ⟨j, hj0⟩)
  | true, ⟨1, _⟩ => (⟨i + 1, hi1⟩, ⟨j + 1, hj1⟩)
  | true, ⟨2, _⟩ => (⟨i, hi0⟩, ⟨j + 1, hj1⟩)

@[simp] lemma triVert_false_zero {N : ℕ} (i j : Fin N) :
    triVert (i, j, false) 0 =
      (⟨i.1, Nat.lt_succ_of_lt i.2⟩, ⟨j.1, Nat.lt_succ_of_lt j.2⟩) := rfl

@[simp] lemma triVert_false_one {N : ℕ} (i j : Fin N) :
    triVert (i, j, false) 1 =
      (⟨i.1 + 1, Nat.succ_lt_succ i.2⟩, ⟨j.1, Nat.lt_succ_of_lt j.2⟩) := rfl

@[simp] lemma triVert_false_two {N : ℕ} (i j : Fin N) :
    triVert (i, j, false) 2 =
      (⟨i.1 + 1, Nat.succ_lt_succ i.2⟩, ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩) := rfl

@[simp] lemma triVert_true_zero {N : ℕ} (i j : Fin N) :
    triVert (i, j, true) 0 =
      (⟨i.1, Nat.lt_succ_of_lt i.2⟩, ⟨j.1, Nat.lt_succ_of_lt j.2⟩) := rfl

@[simp] lemma triVert_true_one {N : ℕ} (i j : Fin N) :
    triVert (i, j, true) 1 =
      (⟨i.1 + 1, Nat.succ_lt_succ i.2⟩, ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩) := rfl

@[simp] lemma triVert_true_two {N : ℕ} (i j : Fin N) :
    triVert (i, j, true) 2 =
      (⟨i.1, Nat.lt_succ_of_lt i.2⟩, ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩) := rfl

lemma triVert_injective {N : ℕ} (T : GridTri N) : Function.Injective (triVert T) := by
  intro k₁ k₂ h
  rcases T with ⟨⟨i, hi⟩, ⟨j, hj⟩, b⟩
  cases b <;> fin_cases k₁ <;> fin_cases k₂ <;> simp [triVert] at h ⊢

lemma triVert_coord_bounds {N : ℕ} (T : GridTri N) (k : Fin 3) :
    T.1.1 ≤ (triVert T k).1.1 ∧ (triVert T k).1.1 ≤ T.1.1 + 1 ∧
    T.2.1.1 ≤ (triVert T k).2.1 ∧ (triVert T k).2.1 ≤ T.2.1.1 + 1 := by
  rcases T with ⟨⟨i, hi⟩, ⟨j, hj⟩, b⟩
  cases b <;> fin_cases k <;> simp [triVert]

/-- Complex coordinate of the `k`-th vertex of `T`. -/
def triVertC {N : ℕ} (T : GridTri N) (k : Fin 3) : ℂ := gridPtC (triVert T k)

lemma triVertC_def {N : ℕ} (T : GridTri N) (k : Fin 3) :
    triVertC T k = gridPtC (triVert T k) := rfl

/-- Parametrized `k`-th counterclockwise edge of `T` (`triVert T k → triVert T (k + 1)`). -/
def triEdgeSeg {N : ℕ} (T : GridTri N) (k : Fin 3) (t : ℝ) : ℂ :=
  seg (triVertC T k) (triVertC T (k + 1)) t

lemma triEdgeSeg_def {N : ℕ} (T : GridTri N) (k : Fin 3) (t : ℝ) :
    triEdgeSeg T k t = seg (triVertC T k) (triVertC T (k + 1)) t := rfl

@[simp] lemma triEdgeSeg_zero {N : ℕ} (T : GridTri N) (k : Fin 3) :
    triEdgeSeg T k 0 = triVertC T k := seg_zero _ _

@[simp] lemma triEdgeSeg_one {N : ℕ} (T : GridTri N) (k : Fin 3) :
    triEdgeSeg T k 1 = triVertC T (k + 1) := seg_one _ _

lemma triVertC_ne_succ {N : ℕ} (T : GridTri N) (k : Fin 3) :
    triVertC T k ≠ triVertC T (k + 1) := by
  intro h
  have hv := gridPtC_injective h
  rcases T with ⟨⟨i, hi⟩, ⟨j, hj⟩, b⟩
  cases b <;> fin_cases k <;> simp [triVert] at hv

/-- Neighbor across the `k`-th edge of `T` (`none` iff the edge lies on `∂([0, N]²)`). -/
def triNeighbor {N : ℕ} (T : GridTri N) (k : Fin 3) : Option (GridTri N × Fin 3) :=
  match T.2.2, k with
  | false, ⟨0, _⟩ =>
      if h : 0 < T.2.1.1 then
        some ((T.1, ⟨T.2.1.1 - 1, by omega⟩, true), ⟨1, by omega⟩)
      else none
  | false, ⟨1, _⟩ =>
      if h : T.1.1 + 1 < N then
        some ((⟨T.1.1 + 1, h⟩, T.2.1, true), ⟨2, by omega⟩)
      else none
  | false, ⟨2, _⟩ => some ((T.1, T.2.1, true), ⟨0, by omega⟩)
  | true, ⟨0, _⟩ => some ((T.1, T.2.1, false), ⟨2, by omega⟩)
  | true, ⟨1, _⟩ =>
      if h : T.2.1.1 + 1 < N then
        some ((T.1, ⟨T.2.1.1 + 1, h⟩, false), ⟨0, by omega⟩)
      else none
  | true, ⟨2, _⟩ =>
      if h : 0 < T.1.1 then
        some ((⟨T.1.1 - 1, by omega⟩, T.2.1, false), ⟨1, by omega⟩)
      else none

@[simp] lemma triNeighbor_false_zero_eq_none_iff {N : ℕ} (i j : Fin N) :
    triNeighbor (i, j, false) 0 = none ↔ j.1 = 0 := by
  simp only [triNeighbor]
  split_ifs with h <;> simp <;> omega

@[simp] lemma triNeighbor_false_one_eq_none_iff {N : ℕ} (i j : Fin N) :
    triNeighbor (i, j, false) 1 = none ↔ i.1 + 1 = N := by
  simp only [triNeighbor]
  have hi := i.2
  split_ifs with h <;> simp <;> omega

@[simp] lemma triNeighbor_false_two_eq_none_iff {N : ℕ} (i j : Fin N) :
    triNeighbor (i, j, false) 2 = none ↔ False := by
  simp [triNeighbor]

@[simp] lemma triNeighbor_true_zero_eq_none_iff {N : ℕ} (i j : Fin N) :
    triNeighbor (i, j, true) 0 = none ↔ False := by
  simp [triNeighbor]

@[simp] lemma triNeighbor_true_one_eq_none_iff {N : ℕ} (i j : Fin N) :
    triNeighbor (i, j, true) 1 = none ↔ j.1 + 1 = N := by
  simp only [triNeighbor]
  have hj := j.2
  split_ifs with h <;> simp <;> omega

@[simp] lemma triNeighbor_true_two_eq_none_iff {N : ℕ} (i j : Fin N) :
    triNeighbor (i, j, true) 2 = none ↔ i.1 = 0 := by
  simp only [triNeighbor]
  split_ifs with h <;> simp <;> omega

lemma triNeighbor_eq_none_iff {N : ℕ} (T : GridTri N) (k : Fin 3) :
    triNeighbor T k = none ↔
      (T.2.2 = false ∧ k = 0 ∧ T.2.1.1 = 0) ∨
      (T.2.2 = false ∧ k = 1 ∧ T.1.1 + 1 = N) ∨
      (T.2.2 = true ∧ k = 1 ∧ T.2.1.1 + 1 = N) ∨
      (T.2.2 = true ∧ k = 2 ∧ T.1.1 = 0) := by
  rcases T with ⟨⟨i, hi⟩, ⟨j, hj⟩, b⟩
  cases b <;> fin_cases k <;> simp [triNeighbor] <;> omega

@[simp] lemma triNeighbor_origin_false_zero {N : ℕ} (hN : 1 ≤ N) :
    triNeighbor ((⟨0, hN⟩, ⟨0, hN⟩, false) : GridTri N) 0 = none := by
  simp [triNeighbor]

lemma triNeighbor_symm {N : ℕ} {T T' : GridTri N} {k k' : Fin 3}
    (h : triNeighbor T k = some (T', k')) : triNeighbor T' k' = some (T, k) := by
  rcases T with ⟨⟨i, hi⟩, ⟨j, hj⟩, b⟩
  cases b <;> fin_cases k
  · simp only [triNeighbor] at h
    split_ifs at h with hpos
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    have hj' : j - 1 + 1 < N := by omega
    simp only [triNeighbor, hj', ↓reduceDIte, Option.some.injEq]
    exact Prod.ext (Prod.ext rfl (Prod.ext (Fin.ext (by dsimp; omega)) rfl)) rfl
  · simp only [triNeighbor] at h
    split_ifs at h with hlt
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    have hi' : 0 < i + 1 := Nat.succ_pos i
    simp only [triNeighbor, hi', ↓reduceDIte, Option.some.injEq]
    rfl
  · simp only [triNeighbor, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩; rfl
  · simp only [triNeighbor, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩; rfl
  · simp only [triNeighbor] at h
    split_ifs at h with hlt
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    have hj' : 0 < j + 1 := Nat.succ_pos j
    simp only [triNeighbor, hj', ↓reduceDIte, Option.some.injEq]
    rfl
  · simp only [triNeighbor] at h
    split_ifs at h with hpos
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    have hi' : i - 1 + 1 < N := by omega
    simp only [triNeighbor, hi', ↓reduceDIte, Option.some.injEq]
    exact Prod.ext (Prod.ext (Fin.ext (by dsimp; omega)) rfl) rfl

lemma triNeighbor_ne_self {N : ℕ} (T : GridTri N) (k : Fin 3) :
    triNeighbor T k ≠ some (T, k) := by
  intro h
  rcases T with ⟨⟨i, hi⟩, ⟨j, hj⟩, b⟩
  cases b <;> fin_cases k <;> simp [triNeighbor] at h

lemma triNeighbor_verts {N : ℕ} {T T' : GridTri N} {k k' : Fin 3}
    (h : triNeighbor T k = some (T', k')) :
    triVert T' k' = triVert T (k + 1) ∧ triVert T' (k' + 1) = triVert T k := by
  rcases T with ⟨⟨i, hi⟩, ⟨j, hj⟩, b⟩
  cases b <;> fin_cases k
  · simp only [triNeighbor] at h; split_ifs at h with hpos
    simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩
    constructor <;> (ext <;> simp [triVert]; omega)
  · simp only [triNeighbor] at h; split_ifs at h with hlt
    simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩
    constructor <;> (ext <;> simp [triVert])
  · simp only [triNeighbor, Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩
    constructor <;> (ext <;> simp [triVert])
  · simp only [triNeighbor, Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩
    constructor <;> (ext <;> simp [triVert])
  · simp only [triNeighbor] at h; split_ifs at h with hlt
    simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩
    constructor <;> (ext <;> simp [triVert])
  · simp only [triNeighbor] at h; split_ifs at h with hpos
    simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩
    constructor <;> (ext <;> simp [triVert]; omega)

lemma triNeighbor_edgeSeg {N : ℕ} {T T' : GridTri N} {k k' : Fin 3}
    (h : triNeighbor T k = some (T', k')) (t : ℝ) :
    triEdgeSeg T' k' (1 - t) = triEdgeSeg T k t := by
  obtain ⟨h1, h2⟩ := triNeighbor_verts h
  rw [triEdgeSeg, triEdgeSeg, triVertC, triVertC, triVertC, triVertC, h1, h2, seg_symm]
  simp only [sub_sub_cancel]

/-- Open interior of the grid triangle `T` in `ℂ`. -/
def inTriInt {N : ℕ} (T : GridTri N) (z : ℂ) : Prop :=
  (T.1.1 : ℝ) < z.re ∧ z.re < (T.1.1 : ℝ) + 1 ∧
  (T.2.1.1 : ℝ) < z.im ∧ z.im < (T.2.1.1 : ℝ) + 1 ∧
  if T.2.2 then z.re - (T.1.1 : ℝ) < z.im - (T.2.1.1 : ℝ)
  else z.im - (T.2.1.1 : ℝ) < z.re - (T.1.1 : ℝ)

lemma inTriInt_unique {N : ℕ} {T₁ T₂ : GridTri N} {z : ℂ}
    (h₁ : inTriInt T₁ z) (h₂ : inTriInt T₂ z) : T₁ = T₂ := by
  rcases T₁ with ⟨⟨i₁, hi₁⟩, ⟨j₁, hj₁⟩, b₁⟩
  rcases T₂ with ⟨⟨i₂, hi₂⟩, ⟨j₂, hj₂⟩, b₂⟩
  rcases h₁ with ⟨hx1a, hx1b, hy1a, hy1b, hd1⟩
  rcases h₂ with ⟨hx2a, hx2b, hy2a, hy2b, hd2⟩
  have hi : i₁ = i₂ := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : (i₁ : ℝ) + 1 ≤ (i₂ : ℝ) := by exact_mod_cast hlt
      linarith
    · have : (i₂ : ℝ) + 1 ≤ (i₁ : ℝ) := by exact_mod_cast hgt
      linarith
  have hj : j₁ = j₂ := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : (j₁ : ℝ) + 1 ≤ (j₂ : ℝ) := by exact_mod_cast hlt
      linarith
    · have : (j₂ : ℝ) + 1 ≤ (j₁ : ℝ) := by exact_mod_cast hgt
      linarith
  subst hi; subst hj
  have hb : b₁ = b₂ := by
    cases b₁ <;> cases b₂ <;> simp_all <;> linarith
  subst hb; rfl

private lemma not_inTriInt_of_re_nat {N : ℕ} (T : GridTri N) {z : ℂ} (m : ℕ) (hz : z.re = m) :
    ¬ inTriInt T z := by
  intro ⟨h1, h2, _⟩
  rw [hz] at h1 h2
  have h1' : T.1.1 < m := Nat.cast_lt.mp h1
  have h2' : m < T.1.1 + 1 := by exact_mod_cast h2
  omega

private lemma not_inTriInt_of_im_nat {N : ℕ} (T : GridTri N) {z : ℂ} (m : ℕ) (hz : z.im = m) :
    ¬ inTriInt T z := by
  intro ⟨_, _, h1, h2, _⟩
  rw [hz] at h1 h2
  have h1' : T.2.1.1 < m := Nat.cast_lt.mp h1
  have h2' : m < T.2.1.1 + 1 := by exact_mod_cast h2
  omega

private lemma not_inTriInt_of_sub_int {N : ℕ} (T : GridTri N) {z : ℂ} (m : ℤ)
    (hz : z.re - z.im = (m : ℝ)) : ¬ inTriInt T z := by
  intro ⟨hx1, hx2, hy1, hy2, hd⟩
  cases hb : T.2.2
  · simp only [hb, Bool.false_eq_true, ↓reduceIte] at hd
    have hlo : ((T.1.1 : ℤ) - (T.2.1.1 : ℤ) : ℝ) < (m : ℝ) := by push_cast; linarith
    have hhi : (m : ℝ) < ((T.1.1 : ℤ) - (T.2.1.1 : ℤ) + 1 : ℝ) := by push_cast; linarith
    have hlo' : (T.1.1 : ℤ) - (T.2.1.1 : ℤ) < m := by exact_mod_cast hlo
    have hhi' : m < (T.1.1 : ℤ) - (T.2.1.1 : ℤ) + 1 := by exact_mod_cast hhi
    omega
  · simp only [hb, ↓reduceIte] at hd
    have hlo : ((T.1.1 : ℤ) - (T.2.1.1 : ℤ) - 1 : ℝ) < (m : ℝ) := by push_cast; linarith
    have hhi : (m : ℝ) < ((T.1.1 : ℤ) - (T.2.1.1 : ℤ) : ℝ) := by push_cast; linarith
    have hlo' : (T.1.1 : ℤ) - (T.2.1.1 : ℤ) - 1 < m := by exact_mod_cast hlo
    have hhi' : m < (T.1.1 : ℤ) - (T.2.1.1 : ℤ) := by exact_mod_cast hhi
    omega

lemma not_inTriInt_of_mem_edge {N : ℕ} (T₁ T₂ : GridTri N) (k : Fin 3) (t : ℝ) :
    ¬ inTriInt T₁ (triEdgeSeg T₂ k t) := by
  rcases T₂ with ⟨⟨i, hi⟩, ⟨j, hj⟩, b⟩
  cases b <;> fin_cases k
  · exact not_inTriInt_of_im_nat T₁ j (by simp [triEdgeSeg, triVertC, triVert, seg_def])
  · exact not_inTriInt_of_re_nat T₁ (i + 1) (by simp [triEdgeSeg, triVertC, triVert, seg_def])
  · exact not_inTriInt_of_sub_int T₁ ((i : ℤ) - (j : ℤ))
      (by simp [triEdgeSeg, triVertC, triVert, seg_def])
  · exact not_inTriInt_of_sub_int T₁ ((i : ℤ) - (j : ℤ))
      (by simp [triEdgeSeg, triVertC, triVert, seg_def])
  · exact not_inTriInt_of_im_nat T₁ (j + 1) (by simp [triEdgeSeg, triVertC, triVert, seg_def])
  · exact not_inTriInt_of_re_nat T₁ i (by simp [triEdgeSeg, triVertC, triVert, seg_def])

private lemma fin3_cases {P : Fin 3 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2)
    (k : Fin 3) : P k := by
  rcases k with ⟨_ | _ | _ | k, hk⟩
  · exact h0
  · exact h1
  · exact h2
  · omega

private lemma fin3_0_add_1 : (0 : Fin 3) + 1 = 1 := rfl

private lemma fin3_1_add_1 : (1 : Fin 3) + 1 = 2 := rfl

private lemma fin3_2_add_1 : (2 : Fin 3) + 1 = 0 := rfl

lemma seg_inTriInt_of_distinct_edges {N : ℕ} (T : GridTri N) {k₁ k₂ : Fin 3}
    (hk : k₁ ≠ k₂) {s₁ s₂ r : ℝ} (hs₁ : s₁ ∈ Set.Ioo (0 : ℝ) 1)
    (hs₂ : s₂ ∈ Set.Ioo (0 : ℝ) 1) (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    inTriInt T (seg (triEdgeSeg T k₁ s₁) (triEdgeSeg T k₂ s₂) r) := by
  rcases T with ⟨⟨i, hi⟩, ⟨j, hj⟩, b⟩
  induction k₁ using fin3_cases <;> induction k₂ using fin3_cases
  all_goals first
    | exact (hk rfl).elim
    | (cases b <;>
       simp only [inTriInt, triEdgeSeg, triVertC, triVert, gridPtC, seg_def,
         fin3_0_add_1, fin3_1_add_1, fin3_2_add_1,
         Bool.false_eq_true, ↓reduceIte,
         Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
         Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
         zero_mul, sub_zero, add_zero, Nat.cast_add, Nat.cast_one] <;>
       refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
         nlinarith [hs₁.1, hs₁.2, hs₂.1, hs₂.2, hr.1, hr.2])

lemma det2_triEdge_inTriInt {N : ℕ} (T : GridTri N) (k : Fin 3) {z : ℂ} (hz : inTriInt T z) :
    0 < det2 (triVertC T (k + 1) - triVertC T k) (z - triVertC T k) := by
  rcases T with ⟨⟨i, hi⟩, ⟨j, hj⟩, b⟩
  rcases hz with ⟨hx1, hx2, hy1, hy2, hd⟩
  induction k using fin3_cases <;>
    cases b <;>
    simp only [det2_def, triVertC, triVert, gridPtC,
      fin3_0_add_1, fin3_1_add_1, fin3_2_add_1,
      Complex.sub_re, Complex.sub_im, Nat.cast_add, Nat.cast_one,
      Bool.false_eq_true, ↓reduceIte] at hd ⊢ <;>
    linarith

private lemma nat_add_Ioo_ne_nat (a b : ℕ) {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    (a : ℝ) + t ≠ (b : ℝ) := by
  intro h
  have h1 : a < b := (Nat.cast_lt (α := ℝ)).mp (by linarith [ht.1])
  have h2 : b < a + 1 := (Nat.cast_lt (α := ℝ)).mp (by push_cast; linarith [ht.2])
  omega

private lemma nat_add_Ioo_eq (a b : ℕ) {t₁ t₂ : ℝ}
    (ht₁ : t₁ ∈ Set.Ioo (0 : ℝ) 1) (ht₂ : t₂ ∈ Set.Ioo (0 : ℝ) 1)
    (h : (a : ℝ) + t₁ = (b : ℝ) + t₂) : a = b := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have : (a : ℝ) + 1 ≤ (b : ℝ) := by exact_mod_cast hlt
    linarith [ht₁.2, ht₂.1]
  · have : (b : ℝ) + 1 ≤ (a : ℝ) := by exact_mod_cast hgt
    linarith [ht₂.2, ht₁.1]

lemma triEdgeSeg_ne_gridPtC {N : ℕ} (T : GridTri N) (k : Fin 3) {t : ℝ}
    (ht : t ∈ Set.Ioo (0 : ℝ) 1) (p : GridPt N) :
    triEdgeSeg T k t ≠ gridPtC p := by
  intro h
  have hre := congrArg Complex.re h
  have him := congrArg Complex.im h
  have ht' : 1 - t ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [ht.2], by linarith [ht.1]⟩
  rcases T with ⟨⟨i, hi⟩, ⟨j, hj⟩, b⟩
  induction k using fin3_cases <;>
    cases b <;>
    simp only [triEdgeSeg, triVertC, triVert, gridPtC, seg_def,
      fin3_0_add_1, fin3_1_add_1, fin3_2_add_1,
      Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, add_zero, Nat.cast_add, Nat.cast_one] at hre him
  · exact nat_add_Ioo_ne_nat i p.1.1 ht (by linarith)
  · exact nat_add_Ioo_ne_nat i p.1.1 ht (by linarith)
  · exact nat_add_Ioo_ne_nat j p.2.1 ht (by linarith)
  · exact nat_add_Ioo_ne_nat i p.1.1 ht' (by linarith)
  · exact nat_add_Ioo_ne_nat i p.1.1 ht' (by linarith)
  · exact nat_add_Ioo_ne_nat j p.2.1 ht' (by linarith)

private def edgeKind {N : ℕ} (T : GridTri N) (k : Fin 3) : ℕ × ℕ × Fin 3 :=
  match T.2.2, k with
  | false, ⟨0, _⟩ => (T.1.1, T.2.1.1, 0)
  | false, ⟨1, _⟩ => (T.1.1 + 1, T.2.1.1, 1)
  | false, ⟨2, _⟩ => (T.1.1, T.2.1.1, 2)
  | true, ⟨0, _⟩ => (T.1.1, T.2.1.1, 2)
  | true, ⟨1, _⟩ => (T.1.1, T.2.1.1 + 1, 0)
  | true, ⟨2, _⟩ => (T.1.1, T.2.1.1, 1)

private lemma edgeKind_spec {N : ℕ} (T : GridTri N) (k : Fin 3) {s : ℝ}
    (hs : s ∈ Set.Ioo (0 : ℝ) 1) :
    let (a, b, c) := edgeKind T k
    match c with
    | ⟨0, _⟩ => (∃ t ∈ Set.Ioo (0 : ℝ) 1, (triEdgeSeg T k s).re = (a : ℝ) + t) ∧
        (triEdgeSeg T k s).im = (b : ℝ)
    | ⟨1, _⟩ => (triEdgeSeg T k s).re = (a : ℝ) ∧
        (∃ t ∈ Set.Ioo (0 : ℝ) 1, (triEdgeSeg T k s).im = (b : ℝ) + t)
    | ⟨2, _⟩ => (∃ t ∈ Set.Ioo (0 : ℝ) 1, (triEdgeSeg T k s).re = (a : ℝ) + t) ∧
        (∃ t ∈ Set.Ioo (0 : ℝ) 1, (triEdgeSeg T k s).im = (b : ℝ) + t) := by
  have hs' : 1 - s ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hs.2], by linarith [hs.1]⟩
  rcases T with ⟨⟨i, hi⟩, ⟨j, hj⟩, b⟩
  induction k using fin3_cases <;>
    cases b <;>
    simp only [edgeKind, triEdgeSeg, triVertC, triVert, gridPtC, seg_def,
      fin3_0_add_1, fin3_1_add_1, fin3_2_add_1,
      Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, add_zero, Nat.cast_add, Nat.cast_one]
  · exact ⟨⟨s, hs, by ring⟩, by ring⟩
  · exact ⟨⟨s, hs, by ring⟩, ⟨s, hs, by ring⟩⟩
  · exact ⟨by ring, ⟨s, hs, by ring⟩⟩
  · exact ⟨⟨1 - s, hs', by ring⟩, by ring⟩
  · exact ⟨⟨1 - s, hs', by ring⟩, ⟨1 - s, hs', by ring⟩⟩
  · exact ⟨by ring, ⟨1 - s, hs', by ring⟩⟩

private lemma edgeKind_eq_of_inter {N : ℕ} {T₁ T₂ : GridTri N} {k₁ k₂ : Fin 3}
    {s₁ s₂ : ℝ} (hs₁ : s₁ ∈ Set.Ioo (0 : ℝ) 1) (hs₂ : s₂ ∈ Set.Ioo (0 : ℝ) 1)
    (heq : triEdgeSeg T₁ k₁ s₁ = triEdgeSeg T₂ k₂ s₂) :
    edgeKind T₁ k₁ = edgeKind T₂ k₂ := by
  have h1 := edgeKind_spec T₁ k₁ hs₁
  have h2 := edgeKind_spec T₂ k₂ hs₂
  have hre := congrArg Complex.re heq
  have him := congrArg Complex.im heq
  rcases he1 : edgeKind T₁ k₁ with ⟨a₁, b₁, c₁⟩
  rcases he2 : edgeKind T₂ k₂ with ⟨a₂, b₂, c₂⟩
  rw [he1] at h1; rw [he2] at h2
  dsimp only at h1 h2
  induction c₁ using fin3_cases <;> induction c₂ using fin3_cases
  · rcases h1 with ⟨⟨t₁, ht₁, hr1⟩, hi1⟩
    rcases h2 with ⟨⟨t₂, ht₂, hr2⟩, hi2⟩
    have ha : a₁ = a₂ := nat_add_Ioo_eq a₁ a₂ ht₁ ht₂ (by linarith)
    have hb : b₁ = b₂ := (Nat.cast_inj (R := ℝ)).mp (by linarith)
    subst ha; subst hb; rfl
  · rcases h1 with ⟨⟨t₁, ht₁, hr1⟩, _⟩; rcases h2 with ⟨hr2, _⟩
    exact (nat_add_Ioo_ne_nat a₁ a₂ ht₁ (by linarith)).elim
  · rcases h1 with ⟨_, hi1⟩; rcases h2 with ⟨_, ⟨t₂, ht₂, hi2⟩⟩
    exact (nat_add_Ioo_ne_nat b₂ b₁ ht₂ (by linarith)).elim
  · rcases h1 with ⟨hr1, _⟩; rcases h2 with ⟨⟨t₂, ht₂, hr2⟩, _⟩
    exact (nat_add_Ioo_ne_nat a₂ a₁ ht₂ (by linarith)).elim
  · rcases h1 with ⟨hr1, ⟨t₁, ht₁, hi1⟩⟩
    rcases h2 with ⟨hr2, ⟨t₂, ht₂, hi2⟩⟩
    have ha : a₁ = a₂ := (Nat.cast_inj (R := ℝ)).mp (by linarith)
    have hb : b₁ = b₂ := nat_add_Ioo_eq b₁ b₂ ht₁ ht₂ (by linarith)
    subst ha; subst hb; rfl
  · rcases h1 with ⟨hr1, _⟩; rcases h2 with ⟨⟨t₂, ht₂, hr2⟩, _⟩
    exact (nat_add_Ioo_ne_nat a₂ a₁ ht₂ (by linarith)).elim
  · rcases h1 with ⟨_, ⟨t₁, ht₁, hi1⟩⟩; rcases h2 with ⟨_, hi2⟩
    exact (nat_add_Ioo_ne_nat b₁ b₂ ht₁ (by linarith)).elim
  · rcases h1 with ⟨⟨t₁, ht₁, hr1⟩, _⟩; rcases h2 with ⟨hr2, _⟩
    exact (nat_add_Ioo_ne_nat a₁ a₂ ht₁ (by linarith)).elim
  · rcases h1 with ⟨⟨t₁, ht₁, hr1⟩, ⟨u₁, hu₁, hi1⟩⟩
    rcases h2 with ⟨⟨t₂, ht₂, hr2⟩, ⟨u₂, hu₂, hi2⟩⟩
    have ha : a₁ = a₂ := nat_add_Ioo_eq a₁ a₂ ht₁ ht₂ (by linarith)
    have hb : b₁ = b₂ := nat_add_Ioo_eq b₁ b₂ hu₁ hu₂ (by linarith)
    subst ha; subst hb; rfl

lemma triEdge_open_disjoint {N : ℕ} {T₁ T₂ : GridTri N} {k₁ k₂ : Fin 3}
    (hne : (T₁, k₁) ≠ (T₂, k₂)) (hnb : triNeighbor T₁ k₁ ≠ some (T₂, k₂)) :
    Disjoint (triEdgeSeg T₁ k₁ '' Set.Ioo (0 : ℝ) 1)
      (triEdgeSeg T₂ k₂ '' Set.Ioo (0 : ℝ) 1) := by
  rw [Set.disjoint_left]
  rintro z ⟨s₁, hs₁, h1⟩ ⟨s₂, hs₂, h2⟩
  have hk_eq := edgeKind_eq_of_inter hs₁ hs₂ (h1.trans h2.symm)
  rcases T₁ with ⟨⟨i₁, hi₁⟩, ⟨j₁, hj₁⟩, b₁⟩
  rcases T₂ with ⟨⟨i₂, hi₂⟩, ⟨j₂, hj₂⟩, b₂⟩
  induction k₁ using fin3_cases <;> induction k₂ using fin3_cases <;>
    cases b₁ <;> cases b₂ <;>
    simp only [edgeKind, Prod.mk.injEq] at hk_eq
  all_goals first
    | (rcases hk_eq with ⟨_, _, hc⟩; cases hc; done)
    | (rcases hk_eq with ⟨hi, hj, _⟩
       apply hne; ext <;> dsimp <;> omega)
    | (rcases hk_eq with ⟨hi, hj, _⟩
       apply hnb; simp only [triNeighbor, Option.some.injEq]
       ext <;> dsimp <;> omega)
    | (rcases hk_eq with ⟨hi, hj, _⟩
       apply hnb; simp only [triNeighbor]; split_ifs
       · simp only [Option.some.injEq]; ext <;> dsimp <;> omega
       · omega)

end GridTriangulation

/-! ### 2. Non-crossing chords in a nondegenerate triangle -/

section TriangleChords

/-- Affine coordinates `(wB, wC)` on a nondegenerate triangle `(A, B, C)` recover the complex point
injectively. -/
private lemma affine_tri_injective {A B C : ℂ} (hdet : det2 (B - A) (C - A) ≠ 0)
    {b₁ c₁ b₂ c₂ : ℝ}
    (heq : A + (b₁ : ℂ) * (B - A) + (c₁ : ℂ) * (C - A) =
      A + (b₂ : ℂ) * (B - A) + (c₂ : ℂ) * (C - A)) : b₁ = b₂ ∧ c₁ = c₂ := by
  have hsub :
      ((b₁ - b₂ : ℝ) : ℂ) * (B - A) + ((c₁ - c₂ : ℝ) : ℂ) * (C - A) = 0 := by
    push_cast; linear_combination heq
  have h1 := congrArg (det2 (B - A)) hsub
  rw [det2_add_right, det2_smul_right, det2_self, mul_zero, zero_add,
    det2_smul_right, det2_zero_right] at h1
  have hc : c₁ = c₂ := sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_right hdet)
  have h2 := congrArg (det2 (C - A)) hsub
  rw [det2_add_right, det2_smul_right, det2_smul_right, det2_self, mul_zero, add_zero,
    det2_zero_right, det2_skew] at h2
  have hb : b₁ = b₂ := sub_eq_zero.mp ((mul_eq_zero.mp h2).resolve_right (neg_ne_zero.mpr hdet))
  exact ⟨hb, hc⟩

lemma chord_disj_lower {A B C : ℂ} (hdet : det2 (B - A) (C - A) ≠ 0)
    {a₁ b₁ a₂ b₂ : ℝ} (ha₁ : 0 < a₁) (hb₁ : 0 < b₁) (ha : a₁ < a₂)
    (hb : b₁ < b₂) {r₁ r₂ : ℝ}
    (_hr₁ : r₁ ∈ Set.Icc (0 : ℝ) 1) (hr₂ : r₂ ∈ Set.Icc (0 : ℝ) 1) :
    seg (seg A C a₁) (seg A B b₁) r₁ ≠ seg (seg A C a₂) (seg A B b₂) r₂ := by
  intro heq
  have h1 : seg (seg A C a₁) (seg A B b₁) r₁ =
      A + ((r₁ * b₁ : ℝ) : ℂ) * (B - A) + (((1 - r₁) * a₁ : ℝ) : ℂ) * (C - A) := by
    simp [seg_def]; ring
  have h2 : seg (seg A C a₂) (seg A B b₂) r₂ =
      A + ((r₂ * b₂ : ℝ) : ℂ) * (B - A) + (((1 - r₂) * a₂ : ℝ) : ℂ) * (C - A) := by
    simp [seg_def]; ring
  rw [h1, h2] at heq
  obtain ⟨hb_eq, hc_eq⟩ := affine_tri_injective hdet heq
  have hL1 : (r₁ * b₁) / b₁ + ((1 - r₁) * a₁) / a₁ = 1 := by
    field_simp [hb₁.ne', ha₁.ne']; ring
  have hL2 : 1 < (r₂ * b₂) / b₁ + ((1 - r₂) * a₂) / a₁ := by
    have hgt1 : r₂ ≤ r₂ * b₂ / b₁ := by
      rw [le_div_iff₀ hb₁]; nlinarith [hr₂.1]
    have hgt2 : 1 - r₂ ≤ (1 - r₂) * a₂ / a₁ := by
      rw [le_div_iff₀ ha₁]; nlinarith [hr₂.2]
    rcases eq_or_lt_of_le hr₂.1 with rfl | hr2p
    · simp only [zero_mul, zero_div, sub_zero, zero_add, one_mul]
      exact (one_lt_div ha₁).mpr ha
    · have : r₂ < r₂ * b₂ / b₁ := by rw [lt_div_iff₀ hb₁]; nlinarith
      linarith
  rw [hb_eq, hc_eq] at hL1
  linarith

lemma chord_disj_split {A B C : ℂ} (hdet : det2 (B - A) (C - A) ≠ 0)
    {a₁ b₁ a₂ g₂ : ℝ} (ha₁ : a₁ ∈ Set.Ioo (0 : ℝ) 1)
    (hb₁ : b₁ ∈ Set.Ioo (0 : ℝ) 1) (ha₂ : a₂ ∈ Set.Ioo (0 : ℝ) 1)
    (hg₂ : g₂ ∈ Set.Ioo (0 : ℝ) 1) (ha : a₁ < a₂) {r₁ r₂ : ℝ}
    (hr₁ : r₁ ∈ Set.Icc (0 : ℝ) 1) (hr₂ : r₂ ∈ Set.Icc (0 : ℝ) 1) :
    seg (seg A C a₁) (seg A B b₁) r₁ ≠ seg (seg A C a₂) (seg B C g₂) r₂ := by
  intro heq
  have h1 : seg (seg A C a₁) (seg A B b₁) r₁ =
      A + ((r₁ * b₁ : ℝ) : ℂ) * (B - A) + (((1 - r₁) * a₁ : ℝ) : ℂ) * (C - A) := by
    simp [seg_def]; ring
  have h2 : seg (seg A C a₂) (seg B C g₂) r₂ =
      A + ((r₂ * (1 - g₂) : ℝ) : ℂ) * (B - A) +
        (((1 - r₂) * a₂ + r₂ * g₂ : ℝ) : ℂ) * (C - A) := by
    simp [seg_def]; ring
  rw [h1, h2] at heq
  obtain ⟨hb_eq, hc_eq⟩ := affine_tri_injective hdet heq
  let m : ℝ := (a₁ + a₂) / 2
  have hm0 : 0 < m := by dsimp [m]; linarith [ha₁.1, ha₂.1]
  have hm1 : m < 1 := by dsimp [m]; linarith [ha₁.2, ha₂.2]
  have hL1 : (1 - r₁) * a₁ - m * (1 - r₁ * b₁) < 0 := by
    have he : (1 - r₁) * a₁ - m * (1 - r₁ * b₁) =
        (1 - r₁) * (a₁ - m) + r₁ * (-m * (1 - b₁)) := by ring
    rw [he]
    have hlt1 : a₁ - m < 0 := by dsimp [m]; linarith
    have hlt2 : -m * (1 - b₁) < 0 := by nlinarith [hb₁.2]
    rcases eq_or_lt_of_le hr₁.1 with rfl | hr1p
    · linarith
    · nlinarith [hr₁.2]
  have hL2 : 0 < ((1 - r₂) * a₂ + r₂ * g₂) - m * (1 - r₂ * (1 - g₂)) := by
    have he : ((1 - r₂) * a₂ + r₂ * g₂) - m * (1 - r₂ * (1 - g₂)) =
        (1 - r₂) * (a₂ - m) + r₂ * ((1 - m) * g₂) := by ring
    rw [he]
    have hgt1 : 0 < a₂ - m := by dsimp [m]; linarith
    have hgt2 : 0 < (1 - m) * g₂ := by nlinarith [hg₂.1]
    rcases eq_or_lt_of_le hr₂.1 with rfl | hr2p
    · linarith
    · nlinarith [hr₂.2]
  rw [hb_eq, hc_eq] at hL1
  linarith

lemma chord_disj_upper {A B C : ℂ} (hdet : det2 (B - A) (C - A) ≠ 0)
    {a₁ g₁ a₂ g₂ : ℝ} (ha₂ : a₂ < 1) (hg₂ : g₂ < 1) (ha : a₁ < a₂)
    (hg : g₁ < g₂) {r₁ r₂ : ℝ}
    (hr₁ : r₁ ∈ Set.Icc (0 : ℝ) 1) (hr₂ : r₂ ∈ Set.Icc (0 : ℝ) 1) :
    seg (seg A C a₁) (seg B C g₁) r₁ ≠ seg (seg A C a₂) (seg B C g₂) r₂ := by
  have hdet' : det2 (B - C) (A - C) ≠ 0 := by
    have : det2 (B - C) (A - C) = -det2 (B - A) (C - A) := by
      simp [det2_def]; ring
    rw [this]; exact neg_ne_zero.mpr hdet
  have h := chord_disj_lower hdet'
    (a₁ := 1 - a₂) (b₁ := 1 - g₂) (a₂ := 1 - a₁) (b₂ := 1 - g₁)
    (by linarith) (by linarith) (by linarith) (by linarith) hr₂ hr₁
  intro heq
  apply h
  rw [seg_symm A C (1 - a₂), seg_symm B C (1 - g₂),
    seg_symm A C (1 - a₁), seg_symm B C (1 - g₁)]
  simp only [sub_sub_cancel]
  exact heq.symm

lemma triVert_det2_ne_zero {N : ℕ} (T : GridTri N) (k₁ k₂ k₃ : Fin 3)
    (h12 : k₁ ≠ k₂) (h13 : k₁ ≠ k₃) (h23 : k₂ ≠ k₃) :
    det2 (triVertC T k₂ - triVertC T k₁) (triVertC T k₃ - triVertC T k₁) ≠ 0 := by
  rcases T with ⟨⟨i, hi⟩, ⟨j, hj⟩, b⟩
  cases b <;> fin_cases k₁ <;> fin_cases k₂ <;> fin_cases k₃
  all_goals first
    | exact (h12 rfl).elim
    | exact (h13 rfl).elim
    | exact (h23 rfl).elim
    | (simp [det2_def, triVertC, triVert, gridPtC])

end TriangleChords

end Dynamics
