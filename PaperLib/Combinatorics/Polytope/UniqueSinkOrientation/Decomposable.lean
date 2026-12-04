module

public import PaperLib.Combinatorics.Polytope.UniqueSinkOrientation.Basic

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Decomposable Cube Orientations, Linear Orientations, and Separation Witnesses

This module proves that every decomposable orientation of the $n$-dimensional Boolean hypercube
$\{0, 1\}^n$ is a unique sink orientation (USO), establishes uniqueness of the global sink, shows
that every nondegenerate linear functional induces a decomposable orientation (and hence a USO),
and provides explicit low-dimensional non-vacuity and sharpness witnesses:

1. **Decomposable orientations are USOs
   (`PaperLib.BooleanCube.CubeOrientation.IsDecomposable.isUniqueSinkOrientation`)**: proved by
   strong induction on `S.free.card` via coordinate restriction
   `PaperLib.BooleanCube.Subcube.restrict` and edge-direction asymmetry
   `PaperLib.BooleanCube.CubeOrientation.adj_asymm`.
2. **Global sink uniqueness
   (`PaperLib.BooleanCube.CubeOrientation.IsUniqueSinkOrientation.existsUnique_globalSink`)**:
   specializing a USO to `PaperLib.BooleanCube.Subcube.univ n` yields a unique vertex of
   out-degree zero.
3. **Linear orientations (`PaperLib.BooleanCube.CubeOrientation.ofLinear`)**: every linear
   functional `x ↦ c ⬝ᵥ x` with `∀ i, c i ≠ 0` induces a decomposable orientation
   (`PaperLib.BooleanCube.CubeOrientation.isDecomposable_ofLinear`), and hence a USO
   (`PaperLib.BooleanCube.CubeOrientation.isUniqueSinkOrientation_ofLinear`).
4. **Low-dimensional witnesses**:
   - `PaperLib.BooleanCube.CubeOrientation.exists_isDecomposable_fin3`: an explicit decomposable
     $3$-cube USO.
   - `PaperLib.BooleanCube.CubeOrientation.szaboWelzl3USO`: the $3$-cube Szabó–Welzl orientation
     with global source `(0, 0, 0)`, global sink `(1, 1, 1)`, and a directed $6$-cycle on the
     weight-$1$ and weight-$2$ vertices, which is a USO
     (`PaperLib.BooleanCube.CubeOrientation.isUniqueSinkOrientation_szaboWelzl3USO`) yet fails to
     be decomposable (`PaperLib.BooleanCube.CubeOrientation.not_isDecomposable_szaboWelzl3USO`).
   - `PaperLib.BooleanCube.CubeOrientation.cyclic2Orientation`: a directed $4$-cycle on the
     $2$-cube that is not a USO
     (`PaperLib.BooleanCube.CubeOrientation.not_isUniqueSinkOrientation_cyclic2Orientation`).

## Main declarations

- `PaperLib.BooleanCube.CubeOrientation.IsDecomposable.isUniqueSinkOrientation`: every
  decomposable cube orientation is a unique sink orientation.
- `PaperLib.BooleanCube.CubeOrientation.IsUniqueSinkOrientation.existsUnique_globalSink`: every
  unique sink orientation admits a unique global sink.
- `PaperLib.BooleanCube.CubeOrientation.ofLinear`,
  `PaperLib.BooleanCube.CubeOrientation.ofLinear_adj_flipBit_iff`,
  `PaperLib.BooleanCube.CubeOrientation.isDecomposable_ofLinear`,
  `PaperLib.BooleanCube.CubeOrientation.isUniqueSinkOrientation_ofLinear`: linear cube
  orientations are decomposable and USOs.
- `PaperLib.BooleanCube.CubeOrientation.exists_isDecomposable_fin3`,
  `PaperLib.BooleanCube.CubeOrientation.szaboWelzl3USO`,
  `PaperLib.BooleanCube.CubeOrientation.isUniqueSinkOrientation_szaboWelzl3USO`,
  `PaperLib.BooleanCube.CubeOrientation.not_isDecomposable_szaboWelzl3USO`,
  `PaperLib.BooleanCube.CubeOrientation.cyclic2Orientation`,
  `PaperLib.BooleanCube.CubeOrientation.not_isUniqueSinkOrientation_cyclic2Orientation`:
  low-dimensional non-vacuity and separation witnesses.
-/

public section

open scoped RealInnerProductSpace

namespace PaperLib.BooleanCube

namespace CubeOrientation

/-! ### 1. Decomposable Orientations Are Unique Sink Orientations -/

/-- Every decomposable orientation of $\{0, 1\}^n$ is a unique sink orientation. -/
theorem IsDecomposable.isUniqueSinkOrientation {n : ℕ} {σ : CubeOrientation n}
    (h : σ.IsDecomposable) : σ.IsUniqueSinkOrientation := by
  rw [isUniqueSinkOrientation_iff]
  suffices hmain : ∀ k : ℕ, ∀ S : Subcube n, S.free.card = k → ∃! v, σ.IsSinkIn S v from
    fun S ↦ hmain S.free.card S rfl
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro S hk
    by_cases hne : S.free.Nonempty
    · obtain ⟨i, hi, δ, hcomb⟩ := h S hne
      let S' : Subcube n := S.restrict i (!δ)
      have hcard : S'.free.card < k := hk ▸ S.card_free_restrict_lt hi (!δ)
      obtain ⟨vstar, hvstar_sink, hvstar_uniq⟩ := ih S'.free.card hcard S' rfl
      dsimp only at hvstar_sink hvstar_uniq
      rw [isSinkIn_iff] at hvstar_sink
      rcases hvstar_sink with ⟨hvstar_mem', hvstar_free'⟩
      rw [S.mem_restrict_iff hi (!δ)] at hvstar_mem'
      rcases hvstar_mem' with ⟨hvstar_mem, hvstar_i⟩
      refine ⟨vstar, ?_, ?_⟩
      · dsimp only
        rw [isSinkIn_iff]
        refine ⟨hvstar_mem, fun j hj hadj ↦ ?_⟩
        by_cases hji : j = i
        · subst hji
          let u : Fin n → Bool := flipBit vstar j
          have hu_mem : u ∈ S := Subcube.flipBit_mem hvstar_mem hi
          have hu_j : u j = δ := by simp [u, hvstar_i]
          have hadj_rev : σ.Adj u (flipBit u j) := hcomb u hu_mem hu_j
          have hflip_u : flipBit u j = vstar := flipBit_flipBit vstar j
          rw [hflip_u] at hadj_rev
          exact σ.adj_asymm hadj hadj_rev
        · have hj' : j ∈ S'.free := by
            rw [Subcube.free_restrict]
            exact Finset.mem_erase.mpr ⟨hji, hj⟩
          exact hvstar_free' j hj' hadj
      · intro v hv_sink
        rw [isSinkIn_iff] at hv_sink
        rcases hv_sink with ⟨hv_mem, hv_free⟩
        have hvi_ne : v i ≠ δ := fun hvi ↦ hv_free i hi (hcomb v hv_mem hvi)
        have hvi_eq : v i = !δ := by
          revert hvi_ne
          cases v i <;> cases δ <;> decide
        have hv_mem' : v ∈ S' := (S.mem_restrict_iff hi (!δ) v).mpr ⟨hv_mem, hvi_eq⟩
        have hv_sink' : σ.IsSinkIn S' v := by
          rw [isSinkIn_iff]
          refine ⟨hv_mem', fun j hj' ↦ ?_⟩
          rw [Subcube.free_restrict] at hj'
          exact hv_free j (Finset.mem_erase.mp hj').2
        exact hvstar_uniq v hv_sink'
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      obtain ⟨v₀, hv₀⟩ := S.nonempty
      refine ⟨v₀, ?_, ?_⟩
      · dsimp only
        rw [isSinkIn_iff]
        exact ⟨hv₀, fun i hi ↦ by simp [hne] at hi⟩
      · intro v hv_sink
        rw [isSinkIn_iff] at hv_sink
        ext i
        have hi : i ∉ S.free := by simp [hne]
        rw [hv_sink.1 i hi, hv₀ i hi]

/-- Every unique sink orientation of $\{0, 1\}^n$ admits a unique global sink (a unique vertex
with no outgoing directed edges). -/
theorem IsUniqueSinkOrientation.existsUnique_globalSink {n : ℕ} {σ : CubeOrientation n}
    (h : σ.IsUniqueSinkOrientation) : ∃! v, ∀ w, ¬ σ.Adj v w := by
  simpa only [isSinkIn_univ_iff] using h (Subcube.univ n)

/-! ### 2. Orientations Induced by Nondegenerate Linear Functionals -/

/-- Any cube orientation whose edge directions `pointsUp v i` are independent of the vertex `v` is
decomposable. -/
theorem isDecomposable_of_pointsUp_const {n : ℕ} (σ : CubeOrientation n)
    (hconst : ∀ u v : Fin n → Bool, ∀ i : Fin n, σ.pointsUp u i = σ.pointsUp v i) :
    σ.IsDecomposable := by
  rw [isDecomposable_iff]
  intro S hne
  obtain ⟨i, hi⟩ := hne
  obtain ⟨v₀, _⟩ := S.nonempty
  rw [isCombedOn_iff]
  refine ⟨i, hi, !(σ.pointsUp v₀ i), fun v _ hvi ↦ ?_⟩
  rw [adj_flipBit_iff, hconst v v₀ i, hvi]
  cases σ.pointsUp v₀ i <;> simp

/-- The cube orientation induced by a linear objective `x ↦ c ⬝ᵥ x` with all coordinates
`c i ≠ 0`: each `i`-edge is oriented upward (`false → true`) iff `0 < c i`. -/
@[expose]
noncomputable def ofLinear {n : ℕ} (c : Fin n → ℝ) (_hc : ∀ i, c i ≠ 0) :
    CubeOrientation n where
  pointsUp _ i := by classical exact decide (0 < c i)
  pointsUp_flip _ _ := rfl

/-- Evaluation of `pointsUp` for `CubeOrientation.ofLinear`. -/
@[simp]
lemma ofLinear_pointsUp {n : ℕ} (c : Fin n → ℝ) (hc : ∀ i, c i ≠ 0)
    (v : Fin n → Bool) (i : Fin n) :
    (ofLinear c hc).pointsUp v i = by classical exact decide (0 < c i) := rfl

private lemma dotProduct_vertex_flipBit {n : ℕ} (c : Fin n → ℝ) (v : Fin n → Bool) (i : Fin n) :
    c ⬝ᵥ vertex (flipBit v i) =
      c ⬝ᵥ vertex v + if v i then -c i else c i := by
  classical
  rw [dotProduct, dotProduct, ← Finset.sum_erase_add _ _ (Finset.mem_univ i),
    ← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
  have hrest : ∑ j ∈ Finset.univ.erase i, c j * vertex (flipBit v i) j =
      ∑ j ∈ Finset.univ.erase i, c j * vertex v j := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [vertex_apply, vertex_apply, flipBit_apply_of_ne v (Finset.ne_of_mem_erase hj)]
  rw [hrest]
  cases hv : v i
  · simp [hv]
  · simp [hv]
    ring

/-- Edge-orientation characterization for `CubeOrientation.ofLinear`: `(ofLinear c hc).Adj v
(flipBit v i)` holds if and only if `c ⬝ᵥ vertex v < c ⬝ᵥ vertex (flipBit v i)`. -/
theorem ofLinear_adj_flipBit_iff {n : ℕ} (c : Fin n → ℝ) (hc : ∀ i, c i ≠ 0)
    (v : Fin n → Bool) (i : Fin n) :
    (ofLinear c hc).Adj v (flipBit v i) ↔
      c ⬝ᵥ vertex v < c ⬝ᵥ vertex (flipBit v i) := by
  classical
  cases hv : v i
  · simp [adj_flipBit_iff, dotProduct_vertex_flipBit, hv]
  · simp only [adj_flipBit_iff, ofLinear_pointsUp, decide_eq_true_eq,
      dotProduct_vertex_flipBit, hv, Bool.true_eq_false, ↓reduceIte, false_iff, not_lt,
      lt_add_iff_pos_right, neg_pos]
    exact (hc i).le_iff_lt

/-- Euclidean inner-product characterization for `CubeOrientation.ofLinear`. -/
theorem ofLinear_adj_flipBit_euclid_iff {n : ℕ} (c : Fin n → ℝ) (hc : ∀ i, c i ≠ 0)
    (v : Fin n → Bool) (i : Fin n) :
    (ofLinear c hc).Adj v (flipBit v i) ↔
      ⟪WithLp.toLp 2 c, euclidVertex v⟫ < ⟪WithLp.toLp 2 c, euclidVertex (flipBit v i)⟫ := by
  rw [inner_euclidVertex, inner_euclidVertex]
  exact ofLinear_adj_flipBit_iff c hc v i

/-- When `x ↦ c ⬝ᵥ x.ofLp` is injective on `hypercubeVertices (Fin n)` and `∀ i, c i ≠ 0`,
`ofInjOn` agrees with `ofLinear c hc`. -/
theorem ofInjOn_dotProduct_eq_ofLinear {n : ℕ} (c : Fin n → ℝ) (hc : ∀ i, c i ≠ 0)
    (hf : Set.InjOn (fun x : EuclideanSpace ℝ (Fin n) ↦ c ⬝ᵥ x.ofLp)
      (hypercubeVertices (Fin n))) :
    ofInjOn (fun x : EuclideanSpace ℝ (Fin n) ↦ c ⬝ᵥ x.ofLp) hf = ofLinear c hc := by
  ext v i
  have hiff := (ofInjOn_adj_flipBit_iff
    (fun x : EuclideanSpace ℝ (Fin n) ↦ c ⬝ᵥ x.ofLp) hf v i).trans
    (ofLinear_adj_flipBit_iff c hc v i).symm
  rw [adj_flipBit_iff, adj_flipBit_iff] at hiff
  cases hv : v i <;> cases hp1 : (ofInjOn _ hf).pointsUp v i <;>
    cases hp2 : (ofLinear c hc).pointsUp v i <;> simp_all <;> linarith

/-- Every cube orientation induced by a nondegenerate linear functional (`∀ i, c i ≠ 0`) is
decomposable. -/
theorem isDecomposable_ofLinear {n : ℕ} (c : Fin n → ℝ) (hc : ∀ i, c i ≠ 0) :
    (ofLinear c hc).IsDecomposable :=
  isDecomposable_of_pointsUp_const (ofLinear c hc) fun _ _ _ ↦ by
    simp only [ofLinear_pointsUp]

/-- Every cube orientation induced by a nondegenerate linear functional (`∀ i, c i ≠ 0`) is a
unique sink orientation. -/
theorem isUniqueSinkOrientation_ofLinear {n : ℕ} (c : Fin n → ℝ) (hc : ∀ i, c i ≠ 0) :
    (ofLinear c hc).IsUniqueSinkOrientation :=
  (isDecomposable_ofLinear c hc).isUniqueSinkOrientation

/-! ### 3. Low-Dimensional Non-Vacuity and Separation Witnesses -/

/-- The uniform ascending orientation on $\{0, 1\}^n$, directing every edge from `0` to `1`. -/
@[expose]
def ascendingOrientation (n : ℕ) : CubeOrientation n where
  pointsUp _ _ := true
  pointsUp_flip _ _ := rfl

/-- Evaluation of `pointsUp` for `CubeOrientation.ascendingOrientation`. -/
@[simp]
lemma ascendingOrientation_pointsUp (n : ℕ) (v : Fin n → Bool) (i : Fin n) :
    (ascendingOrientation n).pointsUp v i = true := rfl

/-- The uniform ascending orientation on $\{0, 1\}^n$ is decomposable. -/
theorem isDecomposable_ascendingOrientation (n : ℕ) :
    (ascendingOrientation n).IsDecomposable :=
  isDecomposable_of_pointsUp_const (ascendingOrientation n) fun _ _ _ ↦ rfl

/-- The uniform ascending orientation on $\{0, 1\}^n$ is a unique sink orientation. -/
theorem isUniqueSinkOrientation_ascendingOrientation (n : ℕ) :
    (ascendingOrientation n).IsUniqueSinkOrientation :=
  (isDecomposable_ascendingOrientation n).isUniqueSinkOrientation

/-- Positive non-vacuity witness on $\{0, 1\}^3$: there exists a `CubeOrientation 3` that is
both decomposable and a unique sink orientation. -/
theorem exists_isDecomposable_fin3 :
    ∃ σ : CubeOrientation 3, σ.IsDecomposable ∧ σ.IsUniqueSinkOrientation :=
  ⟨ascendingOrientation 3, isDecomposable_ascendingOrientation 3,
    isUniqueSinkOrientation_ascendingOrientation 3⟩

/-- The Szabó–Welzl non-decomposable $3$-cube unique sink orientation: `(0, 0, 0)` is a global
source, `(1, 1, 1)` is a global sink, and the six vertices of Hamming weight $1$ and $2$ form the
directed $6$-cycle `(1,0,0) → (1,1,0) → (0,1,0) → (0,1,1) → (0,0,1) → (1,0,1) → (1,0,0)`. -/
@[expose]
def szaboWelzl3USO : CubeOrientation 3 where
  pointsUp v i := !(![v 1, v 2, v 0] i && !(![v 2, v 0, v 1] i))
  pointsUp_flip v i := by
    fin_cases i <;> simp

/-- Evaluation of `pointsUp` for `CubeOrientation.szaboWelzl3USO`. -/
@[simp]
lemma szaboWelzl3USO_pointsUp (v : Fin 3 → Bool) (i : Fin 3) :
    szaboWelzl3USO.pointsUp v i = !(![v 1, v 2, v 0] i && !(![v 2, v 0, v 1] i)) := rfl

/-- The Szabó–Welzl $3$-cube orientation is a unique sink orientation. -/
theorem isUniqueSinkOrientation_szaboWelzl3USO :
    szaboWelzl3USO.IsUniqueSinkOrientation :=
  @of_decide_eq_true _ (instDecidableIsUniqueSinkOrientation szaboWelzl3USO) rfl

/-- The Szabó–Welzl $3$-cube unique sink orientation is not decomposable (it fails to be combed
along any direction on `Subcube.univ 3`), separating USOs from decomposable orientations. -/
theorem not_isDecomposable_szaboWelzl3USO :
    ¬ szaboWelzl3USO.IsDecomposable := by
  intro h
  rw [isDecomposable_iff] at h
  obtain ⟨i, _, δ, hcomb⟩ := h (Subcube.univ 3) ⟨0, Finset.mem_univ 0⟩
  fin_cases i <;> cases δ
  · have h0 := hcomb ![false, true, false] (Subcube.mem_univ _) rfl
    revert h0; decide
  · have h0 := hcomb ![true, false, false] (Subcube.mem_univ _) rfl
    revert h0; decide
  · have h1 := hcomb ![false, false, true] (Subcube.mem_univ _) rfl
    revert h1; decide
  · have h1 := hcomb ![false, true, false] (Subcube.mem_univ _) rfl
    revert h1; decide
  · have h2 := hcomb ![true, false, false] (Subcube.mem_univ _) rfl
    revert h2; decide
  · have h2 := hcomb ![false, false, true] (Subcube.mem_univ _) rfl
    revert h2; decide

/-- The cyclic $2$-cube orientation `(0, 0) → (1, 0) → (1, 1) → (0, 1) → (0, 0)`. -/
@[expose]
def cyclic2Orientation : CubeOrientation 2 where
  pointsUp v i := if i = 0 then !(v 1) else v 0
  pointsUp_flip v i := by
    fin_cases i <;> simp

/-- Evaluation of `pointsUp` for `CubeOrientation.cyclic2Orientation`. -/
@[simp]
lemma cyclic2Orientation_pointsUp (v : Fin 2 → Bool) (i : Fin 2) :
    cyclic2Orientation.pointsUp v i = if i = 0 then !(v 1) else v 0 := rfl

/-- The cyclic $2$-cube orientation is not a unique sink orientation (`Subcube.univ 2` has no
sink), separating general cube orientations from USOs. -/
theorem not_isUniqueSinkOrientation_cyclic2Orientation :
    ¬ cyclic2Orientation.IsUniqueSinkOrientation :=
  @of_decide_eq_false _ (instDecidableIsUniqueSinkOrientation cyclic2Orientation) rfl

end CubeOrientation

end PaperLib.BooleanCube
