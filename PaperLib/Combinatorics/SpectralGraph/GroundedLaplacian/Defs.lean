module

public import PaperLib.Analysis.Matrix.Interlacing
public import Mathlib.Combinatorics.SimpleGraph.LapMatrix
public import Mathlib.LinearAlgebra.Matrix.Irreducible.Defs

import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Irreducible

/-!
# Grounded Graph Laplacians and Perron–Frobenius Fiedler Pairs

For a finite simple graph `G` on `V` and a grounding potential `d : V → ℝ`, this module develops:

1. **Grounded and set-grounded Laplacians**: `PaperLib.SimpleGraph.groundedLaplacian`
   (`L_d(G) = L(G) + \mathrm{diag}(d)`) and `PaperLib.SimpleGraph.groundedSetLaplacian`
   (`L_S(G) = L_{\mathbf{1}_S}(G)`), with entrywise and `mulVec` APIs.
2. **Symmetry, quadratic form, and positive definiteness**: symmetry, Hermiticity, Dirichlet
   quadratic-form identities, positive semidefiniteness for `0 ≤ d`, and positive definiteness,
   invertibility, and positive determinant when `G` is connected and `0 < d v₀` at some vertex.
3. **Perron–Frobenius grounded Fiedler pair**: irreducibility of `c • 1 - groundedLaplacian G d`
   for `c > \max_v (d_G(v) + d_v)`, the smallest eigenvalue
   `PaperLib.SimpleGraph.groundedFiedlerValue` and canonical strictly positive unit eigenvector
   `PaperLib.SimpleGraph.groundedFiedlerVec`, strict positivity and strict simplicity
   (`0 < λ₁ < λ₂`), eigenspace uniqueness, nonnegative eigenvector rigidity, and the set-grounded
   bound `λ₁(L_S(G)) ≤ |S| / |V| < 1`.

## Main definitions

- `PaperLib.SimpleGraph.groundedLaplacian`: the grounded Laplacian `L(G) + diag(d)`.
- `PaperLib.SimpleGraph.groundedSetLaplacian`: the set-grounded Laplacian for indicator `1_S`.
- `PaperLib.SimpleGraph.groundedFiedlerValue`: the smallest ascending eigenvalue `λ₁(L_d(G))`.
- `PaperLib.SimpleGraph.groundedFiedlerVec`: the canonical strictly positive unit eigenvector
  associated with `λ₁(L_d(G))`.

## Main results

- `PaperLib.SimpleGraph.groundedLaplacian_def`, `PaperLib.SimpleGraph.groundedLaplacian_apply_same`,
  `PaperLib.SimpleGraph.groundedLaplacian_apply_of_ne`,
  `PaperLib.SimpleGraph.groundedLaplacian_mulVec_apply`
- `PaperLib.SimpleGraph.groundedSetLaplacian_def`,
  `PaperLib.SimpleGraph.groundedSetLaplacian_apply_same_of_mem`,
  `PaperLib.SimpleGraph.groundedSetLaplacian_apply_same_of_notMem`,
  `PaperLib.SimpleGraph.groundedSetLaplacian_apply_of_ne`
- `PaperLib.SimpleGraph.isSymm_groundedLaplacian`,
  `PaperLib.SimpleGraph.isHermitian_groundedLaplacian`,
  `PaperLib.SimpleGraph.dotProduct_groundedLaplacian_mulVec`,
  `PaperLib.SimpleGraph.dotProduct_groundedSetLaplacian_mulVec`,
  `PaperLib.SimpleGraph.posSemidef_groundedLaplacian`,
  `PaperLib.SimpleGraph.posSemidef_groundedSetLaplacian`,
  `PaperLib.SimpleGraph.posDef_groundedLaplacian`,
  `PaperLib.SimpleGraph.posDef_groundedSetLaplacian`,
  `PaperLib.SimpleGraph.isUnit_groundedLaplacian`,
  `PaperLib.SimpleGraph.det_groundedLaplacian_pos`
- `PaperLib.SimpleGraph.isIrreducible_smul_one_sub_groundedLaplacian`,
  `PaperLib.SimpleGraph.groundedFiedlerValue_def`,
  `PaperLib.SimpleGraph.groundedFiedlerValue_eq_eigenvaluesInc_zero`,
  `PaperLib.SimpleGraph.groundedFiedlerValue_isEmpty`,
  `PaperLib.SimpleGraph.exists_pos_unit_eigenvector_groundedLaplacian`,
  `PaperLib.SimpleGraph.groundedFiedlerVec_def`,
  `PaperLib.SimpleGraph.groundedFiedlerVec_of_not`,
  `PaperLib.SimpleGraph.groundedFiedlerVec_isEmpty`,
  `PaperLib.SimpleGraph.groundedFiedlerVec_pos`,
  `PaperLib.SimpleGraph.groundedFiedlerVec_dotProduct_self`,
  `PaperLib.SimpleGraph.groundedLaplacian_mulVec_groundedFiedlerVec`,
  `PaperLib.SimpleGraph.groundedFiedlerValue_pos`,
  `PaperLib.SimpleGraph.groundedFiedlerValue_lt_eigenvaluesInc_one`,
  `PaperLib.SimpleGraph.eq_smul_groundedFiedlerVec_of_mulVec_eq`,
  `PaperLib.SimpleGraph.eigenvalue_eq_groundedFiedlerValue_of_nonneg`,
  `PaperLib.SimpleGraph.eq_pos_smul_groundedFiedlerVec_of_mulVec_eq_of_nonneg`,
  `PaperLib.SimpleGraph.groundedFiedlerValue_groundedSet_le_card_div_card`,
  `PaperLib.SimpleGraph.groundedFiedlerValue_groundedSet_lt_one`

## References

- Andries E. Brouwer and Willem H. Haemers, *Spectra of Graphs*, Springer, 2011.
  DOI: 10.1007/978-1-4614-1939-6.
- Abraham Berman and Robert J. Plemmons, *Nonnegative Matrices in the Mathematical Sciences*,
  Academic Press, 1979. DOI: 10.1016/c2013-0-10361-3.
- Miroslav Fiedler, "Algebraic connectivity of graphs", *Czechoslovak Mathematical Journal*
  23 (1973), 298–305. DOI: 10.21136/cmj.1973.101168.
- Ulla Miekkala, "Graph properties for splitting with grounded Laplacian matrices", *BIT* 33
  (1993), 485–495. DOI: 10.1007/bf01990530.
-/

public section

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph
open scoped InnerProductSpace Matrix

/-! ### 1. Grounded and Set-Grounded Laplacians -/

section GroundedLaplacianDefs

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The grounded Laplacian `L_d(G) := G.lapMatrix ℝ + Matrix.diagonal d` of a finite simple graph
`G` with grounding potential `d : V → ℝ`. -/
def groundedLaplacian (G : SimpleGraph V) [DecidableRel G.Adj] (d : V → ℝ) : Matrix V V ℝ :=
  G.lapMatrix ℝ + Matrix.diagonal d

/-- Definitional expansion of `PaperLib.SimpleGraph.groundedLaplacian`. -/
theorem groundedLaplacian_def (G : SimpleGraph V) [DecidableRel G.Adj] (d : V → ℝ) :
    groundedLaplacian G d = G.lapMatrix ℝ + Matrix.diagonal d := by
  unfold groundedLaplacian; rfl

@[simp, grind =]
theorem groundedLaplacian_apply_same (G : SimpleGraph V) [DecidableRel G.Adj] (d : V → ℝ)
    (v : V) :
    groundedLaplacian G d v v = (G.degree v : ℝ) + d v := by
  simp [groundedLaplacian_def, _root_.SimpleGraph.lapMatrix, _root_.SimpleGraph.degMatrix]

/-- Off-diagonal entry of `PaperLib.SimpleGraph.groundedLaplacian`. -/
theorem groundedLaplacian_apply_of_ne (G : SimpleGraph V) [DecidableRel G.Adj] (d : V → ℝ)
    {u v : V} (huv : u ≠ v) :
    groundedLaplacian G d u v = if G.Adj u v then -1 else 0 := by
  simp only [groundedLaplacian_def, Matrix.add_apply, _root_.SimpleGraph.lapMatrix,
    Matrix.sub_apply, _root_.SimpleGraph.degMatrix, Matrix.diagonal_apply, huv, ↓reduceIte,
    _root_.SimpleGraph.adjMatrix_apply, zero_sub, add_zero]
  split_ifs <;> simp

/-- Action of `PaperLib.SimpleGraph.groundedLaplacian` on a vector `x : V → ℝ` at vertex `v`. -/
theorem groundedLaplacian_mulVec_apply (G : SimpleGraph V) [DecidableRel G.Adj] (d : V → ℝ)
    (x : V → ℝ) (v : V) :
    (groundedLaplacian G d *ᵥ x) v =
      ((G.degree v : ℝ) + d v) * x v - ∑ u ∈ G.neighborFinset v, x u := by
  rw [groundedLaplacian_def, Matrix.add_mulVec, Pi.add_apply, G.lapMatrix_mulVec_apply,
    Matrix.mulVec_diagonal]
  ring

/-- The set-grounded Laplacian `L_S(G)` obtained by grounding vertices in `S : Finset V` with
indicator potential `fun v ↦ if v ∈ S then 1 else 0`. -/
def groundedSetLaplacian (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) : Matrix V V ℝ :=
  groundedLaplacian G (fun v ↦ if v ∈ S then 1 else 0)

/-- Definitional expansion of `PaperLib.SimpleGraph.groundedSetLaplacian`. -/
theorem groundedSetLaplacian_def (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    groundedSetLaplacian G S = groundedLaplacian G (fun v ↦ if v ∈ S then 1 else 0) := by
  unfold groundedSetLaplacian; rfl

@[simp, grind =]
theorem groundedSetLaplacian_apply_same_of_mem (G : SimpleGraph V) [DecidableRel G.Adj]
    {S : Finset V} {v : V} (hv : v ∈ S) :
    groundedSetLaplacian G S v v = (G.degree v : ℝ) + 1 := by
  simp [groundedSetLaplacian_def, hv]

@[simp, grind =]
theorem groundedSetLaplacian_apply_same_of_notMem (G : SimpleGraph V) [DecidableRel G.Adj]
    {S : Finset V} {v : V} (hv : v ∉ S) :
    groundedSetLaplacian G S v v = (G.degree v : ℝ) := by
  simp [groundedSetLaplacian_def, hv]

/-- Off-diagonal entry of `PaperLib.SimpleGraph.groundedSetLaplacian`. -/
theorem groundedSetLaplacian_apply_of_ne (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V)
    {u v : V} (huv : u ≠ v) :
    groundedSetLaplacian G S u v = if G.Adj u v then -1 else 0 := by
  rw [groundedSetLaplacian_def, groundedLaplacian_apply_of_ne G _ huv]

end GroundedLaplacianDefs

/-! ### 2. Symmetry, Quadratic Form, and Positive Definiteness -/

section PosDefTheory

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Every grounded Laplacian `groundedLaplacian G d` is real symmetric. -/
theorem isSymm_groundedLaplacian (G : SimpleGraph V) [DecidableRel G.Adj] (d : V → ℝ) :
    (groundedLaplacian G d).IsSymm :=
  (G.isSymm_lapMatrix ℝ).add (Matrix.isSymm_diagonal d)

/-- Every grounded Laplacian `groundedLaplacian G d` is Hermitian. -/
theorem isHermitian_groundedLaplacian (G : SimpleGraph V) [DecidableRel G.Adj] (d : V → ℝ) :
    (groundedLaplacian G d).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (isSymm_groundedLaplacian G d)

/-- Dirichlet quadratic form of the grounded Laplacian `groundedLaplacian G d`. -/
theorem dotProduct_groundedLaplacian_mulVec (G : SimpleGraph V) [DecidableRel G.Adj] (d : V → ℝ)
    (x : V → ℝ) :
    x ⬝ᵥ (groundedLaplacian G d *ᵥ x) =
      (∑ u : V, ∑ v : V, if G.Adj u v then (x u - x v) ^ 2 else 0) / 2 +
        ∑ v : V, d v * x v ^ 2 := by
  rw [groundedLaplacian_def, Matrix.add_mulVec, dotProduct_add, ← Matrix.toLinearMap₂'_apply',
    G.lapMatrix_toLinearMap₂' ℝ x]
  congr 1
  simp only [dotProduct, Matrix.mulVec_diagonal]
  exact Finset.sum_congr rfl fun v _ ↦ by ring

/-- Dirichlet quadratic form of the set-grounded Laplacian `groundedSetLaplacian G S`. -/
theorem dotProduct_groundedSetLaplacian_mulVec (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) (x : V → ℝ) :
    x ⬝ᵥ (groundedSetLaplacian G S *ᵥ x) =
      (∑ u : V, ∑ v : V, if G.Adj u v then (x u - x v) ^ 2 else 0) / 2 +
        ∑ v ∈ S, x v ^ 2 := by
  rw [groundedSetLaplacian_def, dotProduct_groundedLaplacian_mulVec G]
  congr 1
  simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_mem, Finset.univ_inter]

/-- Every grounded Laplacian with a nonnegative potential `d ≥ 0` is positive semidefinite. -/
theorem posSemidef_groundedLaplacian (G : SimpleGraph V) [DecidableRel G.Adj] {d : V → ℝ}
    (hd : ∀ v, 0 ≤ d v) :
    (groundedLaplacian G d).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨isHermitian_groundedLaplacian G d, fun x ↦ ?_⟩
  rw [star_trivial, dotProduct_groundedLaplacian_mulVec G]
  refine add_nonneg (div_nonneg (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
    by split_ifs <;> positivity) (by norm_num))
    (Finset.sum_nonneg fun v _ ↦ mul_nonneg (hd v) (sq_nonneg _))

/-- Every set-grounded Laplacian `groundedSetLaplacian G S` is positive semidefinite. -/
theorem posSemidef_groundedSetLaplacian (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    (groundedSetLaplacian G S).PosSemidef :=
  posSemidef_groundedLaplacian G fun v ↦ by split_ifs <;> norm_num

/-- If `G` is connected and `d ≥ 0` is strictly positive at some vertex, then
`groundedLaplacian G d` is strictly positive definite. -/
theorem posDef_groundedLaplacian (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.Connected)
    {d : V → ℝ} (hd : ∀ v, 0 ≤ d v) (hd0 : ∃ v₀, 0 < d v₀) :
    (groundedLaplacian G d).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨isHermitian_groundedLaplacian G d, fun x hx ↦ ?_⟩
  rw [star_trivial, dotProduct_groundedLaplacian_mulVec G]
  have h1 : 0 ≤ (∑ u : V, ∑ v : V, if G.Adj u v then (x u - x v) ^ 2 else 0) / 2 := by
    positivity
  have h2 : 0 ≤ ∑ v : V, d v * x v ^ 2 :=
    Finset.sum_nonneg fun v _ ↦ mul_nonneg (hd v) (sq_nonneg _)
  refine lt_of_le_of_ne (add_nonneg h1 h2) fun hzero ↦ hx ?_
  have h1z : (∑ u : V, ∑ v : V, if G.Adj u v then (x u - x v) ^ 2 else 0) / 2 = 0 := by
    linarith
  have h2z : ∑ v : V, d v * x v ^ 2 = 0 := by linarith
  have hL0 : Matrix.toLinearMap₂' ℝ (G.lapMatrix ℝ) x x = 0 := by
    rw [G.lapMatrix_toLinearMap₂' ℝ x]; exact h1z
  have hreach : ∀ u v : V, G.Reachable u v → x u = x v :=
    (G.lapMatrix_toLinearMap₂'_apply'_eq_zero_iff_forall_reachable ℝ x).mp hL0
  obtain ⟨v₀, hv₀⟩ := hd0
  have hv₀_term : d v₀ * x v₀ ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (s := Finset.univ) (f := fun v ↦ d v * x v ^ 2)
      fun v _ ↦ mul_nonneg (hd v) (sq_nonneg _)).mp h2z v₀ (Finset.mem_univ v₀)
  have hxv₀ : x v₀ = 0 := sq_eq_zero_iff.mp ((mul_eq_zero.mp hv₀_term).resolve_left hv₀.ne')
  ext v
  exact (hreach v v₀ (hG v v₀)).trans hxv₀

/-- If `G` is connected and `S` is nonempty, then `groundedSetLaplacian G S` is strictly positive
definite. -/
theorem posDef_groundedSetLaplacian (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.Connected)
    {S : Finset V} (hS : S.Nonempty) :
    (groundedSetLaplacian G S).PosDef :=
  let ⟨v₀, hv₀⟩ := hS
  posDef_groundedLaplacian G hG (fun v ↦ by split_ifs <;> norm_num) ⟨v₀, by simp [hv₀]⟩

/-- When `G` is connected, `d ≥ 0`, and `∃ v₀, 0 < d v₀`, `groundedLaplacian G d` is a unit. -/
theorem isUnit_groundedLaplacian (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.Connected)
    {d : V → ℝ} (hd : ∀ v, 0 ≤ d v) (hd0 : ∃ v₀, 0 < d v₀) :
    IsUnit (groundedLaplacian G d) :=
  (posDef_groundedLaplacian G hG hd hd0).isUnit

/-- When `G` is connected, `d ≥ 0`, and `∃ v₀, 0 < d v₀`, `groundedLaplacian G d` has strictly
positive determinant. -/
theorem det_groundedLaplacian_pos (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.Connected)
    {d : V → ℝ} (hd : ∀ v, 0 ≤ d v) (hd0 : ∃ v₀, 0 < d v₀) :
    0 < (groundedLaplacian G d).det :=
  (posDef_groundedLaplacian G hG hd hd0).det_pos

end PosDefTheory

/-! ### 3. Perron–Frobenius Grounded Fiedler Pair -/

section GroundedFiedlerPair

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma smul_one_sub_groundedLaplacian_nonneg (G : SimpleGraph V) [DecidableRel G.Adj]
    {d : V → ℝ} {c : ℝ} (hc : ∀ v, (G.degree v : ℝ) + d v < c) (i j : V) :
    0 ≤ (c • (1 : Matrix V V ℝ) - groundedLaplacian G d) i j := by
  by_cases hij : i = j
  · subst hij
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one,
      groundedLaplacian_apply_same]
    linarith [hc i]
  · simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_ne hij, smul_eq_mul,
      mul_zero, zero_sub, groundedLaplacian_apply_of_ne G d hij]
    split_ifs <;> norm_num

private noncomputable def walkToGroundedShiftPath (G : SimpleGraph V) [DecidableRel G.Adj]
    (d : V → ℝ) (c : ℝ) :
    ∀ {u v : V}, G.Walk u v →
      @Quiver.Path V (c • (1 : Matrix V V ℝ) - groundedLaplacian G d).toQuiver u v
  | _, _, .nil =>
    @Quiver.Path.nil V (c • (1 : Matrix V V ℝ) - groundedLaplacian G d).toQuiver _
  | u, _, .cons hadj w =>
    let _ : Quiver V := (c • (1 : Matrix V V ℝ) - groundedLaplacian G d).toQuiver
    have hne : u ≠ _ := G.ne_of_adj hadj
    have hpos : (0 : ℝ) < (c • (1 : Matrix V V ℝ) - groundedLaplacian G d) u _ := by
      simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_ne hne, smul_eq_mul,
        mul_zero, zero_sub, groundedLaplacian_apply_of_ne G d hne, hadj, ↓reduceIte, neg_neg,
        zero_lt_one]
    (Quiver.Hom.toPath (PLift.up hpos)).comp (walkToGroundedShiftPath G d c w)

private lemma walkToGroundedShiftPath_length (G : SimpleGraph V) [DecidableRel G.Adj]
    (d : V → ℝ) (c : ℝ) :
    ∀ {u v : V} (w : G.Walk u v),
      @Quiver.Path.length V (c • (1 : Matrix V V ℝ) - groundedLaplacian G d).toQuiver _ _
        (walkToGroundedShiftPath G d c w) = w.length
  | _, _, .nil => rfl
  | _, _, .cons _ w => by
    let _ : Quiver V := (c • (1 : Matrix V V ℝ) - groundedLaplacian G d).toQuiver
    dsimp only [walkToGroundedShiftPath]
    rw [@Quiver.Path.length_comp V (c • (1 : Matrix V V ℝ) - groundedLaplacian G d).toQuiver,
      @Quiver.Path.length_toPath V (c • (1 : Matrix V V ℝ) - groundedLaplacian G d).toQuiver,
      walkToGroundedShiftPath_length G d c w, Walk.length_cons, Nat.add_comm]

/-- For a connected nontrivial finite simple graph `G` and any scalar `c` strictly exceeding
`G.degree v + d v` at every vertex `v`, the shifted matrix `c • 1 - groundedLaplacian G d` is
entrywise nonnegative and irreducible. -/
theorem isIrreducible_smul_one_sub_groundedLaplacian (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : G.Connected) [Nontrivial V] {d : V → ℝ} {c : ℝ}
    (hc : ∀ v, (G.degree v : ℝ) + d v < c) :
    (c • (1 : Matrix V V ℝ) - groundedLaplacian G d).IsIrreducible := by
  refine ⟨smul_one_sub_groundedLaplacian_nonneg G hc, fun i j ↦ ?_⟩
  obtain ⟨k, hki⟩ := exists_ne i
  obtain ⟨w₁⟩ := hG i k
  obtain ⟨w₂⟩ := hG k j
  have hw₁_pos : 0 < w₁.length := by
    rw [Nat.pos_iff_ne_zero]
    intro hlen
    exact hki.symm (Walk.eq_of_length_eq_zero hlen)
  let w : G.Walk i j := w₁.append w₂
  refine ⟨walkToGroundedShiftPath G d c w, ?_⟩
  rw [walkToGroundedShiftPath_length G d c w, Walk.length_append]
  exact lt_of_lt_of_le hw₁_pos (Nat.le_add_right _ _)

/-- The smallest ascending eigenvalue `λ₁(L_d(G))` of `groundedLaplacian G d` (evaluating to `0`
on empty vertex types). -/
noncomputable def groundedFiedlerValue (G : SimpleGraph V) [DecidableRel G.Adj]
    (d : V → ℝ) : ℝ := by
  classical
  exact if h : Nonempty V then
    (isHermitian_groundedLaplacian G d).eigenvaluesInc ⟨0, Fintype.card_pos⟩
  else 0

/-- Definitional expansion of `PaperLib.SimpleGraph.groundedFiedlerValue`. -/
theorem groundedFiedlerValue_def (G : SimpleGraph V) [DecidableRel G.Adj] (d : V → ℝ) :
    groundedFiedlerValue G d = by
      classical
      exact if h : Nonempty V then
        (isHermitian_groundedLaplacian G d).eigenvaluesInc ⟨0, Fintype.card_pos⟩
      else 0 := by
  unfold groundedFiedlerValue; rfl

/-- On any nonempty vertex type, `groundedFiedlerValue G d` equals the `0`-th ascending
eigenvalue of `groundedLaplacian G d`. -/
theorem groundedFiedlerValue_eq_eigenvaluesInc_zero [Nonempty V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (d : V → ℝ) :
    groundedFiedlerValue G d =
      (isHermitian_groundedLaplacian G d).eigenvaluesInc ⟨0, Fintype.card_pos⟩ := by
  classical
  simp [groundedFiedlerValue_def, ‹Nonempty V›]

/-- On an empty vertex type, `PaperLib.SimpleGraph.groundedFiedlerValue` equals `0`. -/
@[simp]
theorem groundedFiedlerValue_isEmpty [IsEmpty V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (d : V → ℝ) :
    groundedFiedlerValue G d = 0 := by
  classical
  simp [groundedFiedlerValue_def]

private lemma groundedLaplacian_mulVec_eq_iff_shift (G : SimpleGraph V) [DecidableRel G.Adj]
    (d : V → ℝ) (c : ℝ) (x : V → ℝ) (μ : ℝ) :
    groundedLaplacian G d *ᵥ x = μ • x ↔
      (c • (1 : Matrix V V ℝ) - groundedLaplacian G d) *ᵥ x = (c - μ) • x := by
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_smul]
  constructor
  · intro h; rw [h]
  · intro h
    have h' := congrArg (fun y ↦ c • x - y) h
    simpa only [sub_sub_cancel] using h'

private lemma exists_shift_irreducible_groundedLaplacian (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : G.Connected) (hnt : Nontrivial V) (d : V → ℝ) :
    ∃ c : ℝ, (c • (1 : Matrix V V ℝ) - groundedLaplacian G d).IsIrreducible := by
  let _ := hnt
  have : Nonempty V := hG.nonempty
  refine ⟨(Finset.univ.sup' Finset.univ_nonempty fun v : V ↦ (G.degree v : ℝ) + d v) + 1,
    isIrreducible_smul_one_sub_groundedLaplacian G hG fun v ↦ ?_⟩
  have hle : (G.degree v : ℝ) + d v ≤
      Finset.univ.sup' Finset.univ_nonempty fun w : V ↦ (G.degree w : ℝ) + d w :=
    Finset.le_sup' (fun w : V ↦ (G.degree w : ℝ) + d w) (Finset.mem_univ v)
  linarith

omit [DecidableEq V] in
private lemma dotProduct_self_pos_gl {x : V → ℝ} (hx : x ≠ 0) : 0 < x ⬝ᵥ x := by
  refine lt_of_le_of_ne (Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _) fun h ↦
    hx (funext fun i ↦ mul_self_eq_zero.mp ?_)
  exact (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ mul_self_nonneg _).mp
    h.symm i (Finset.mem_univ i)

/-- Under connectivity and `|V| ≥ 2`, `groundedLaplacian G d` admits a strictly positive unit
eigenvector for `groundedFiedlerValue G d`. -/
theorem exists_pos_unit_eigenvector_groundedLaplacian (G : SimpleGraph V) [DecidableRel G.Adj]
    (d : V → ℝ) (hG : G.Connected) (hnt : Nontrivial V) :
    ∃ v : V → ℝ, (∀ x, 0 < v x) ∧ v ⬝ᵥ v = 1 ∧
      groundedLaplacian G d *ᵥ v = groundedFiedlerValue G d • v := by
  have : Nonempty V := hG.nonempty
  obtain ⟨c, hM⟩ := exists_shift_irreducible_groundedLaplacian G hG hnt d
  set M : Matrix V V ℝ := c • (1 : Matrix V V ℝ) - groundedLaplacian G d
  obtain ⟨r, -, v₀, hv₀_pos, hMv₀⟩ := hM.exists_mulVec_eq_smul
  have hv₀_ne : v₀ ≠ 0 := by
    obtain ⟨x₀⟩ := ‹Nonempty V›
    exact fun h ↦ (hv₀_pos x₀).ne' (congrFun h x₀)
  have hvv₀_pos : 0 < v₀ ⬝ᵥ v₀ := dotProduct_self_pos_gl hv₀_ne
  set s : ℝ := Real.sqrt (v₀ ⬝ᵥ v₀)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hvv₀_pos
  set v : V → ℝ := s⁻¹ • v₀
  have hv_pos : ∀ x, 0 < v x := fun x ↦ mul_pos (inv_pos.mpr hs_pos) (hv₀_pos x)
  have hv_norm : v ⬝ᵥ v = 1 := by
    rw [dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← mul_inv,
      Real.mul_self_sqrt hvv₀_pos.le, inv_mul_cancel₀ hvv₀_pos.ne']
  have hMv : M *ᵥ v = r • v := by
    rw [Matrix.mulVec_smul, hMv₀, smul_comm]
  have hLv : groundedLaplacian G d *ᵥ v = (c - r) • v := by
    rw [groundedLaplacian_mulVec_eq_iff_shift G d c v (c - r), sub_sub_cancel]
    exact hMv
  have hL := isHermitian_groundedLaplacian G d
  have hv_ne : v ≠ 0 := fun h ↦ by simp [h] at hv_norm
  have hlow : groundedFiedlerValue G d ≤ c - r := by
    rw [groundedFiedlerValue_eq_eigenvaluesInc_zero G]
    have hray := hL.eigenvaluesInc_zero_le_rayleighQuotient hv_ne
    rwa [Matrix.rayleighQuotient_def, hLv, dotProduct_smul, smul_eq_mul, hv_norm, mul_one,
      div_one] at hray
  have hup : c - r ≤ groundedFiedlerValue G d := by
    let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))
    let k : V := e (⟨0, Fintype.card_pos⟩ : Fin (Fintype.card V)).rev
    set u : V → ℝ := ⇑(hL.eigenvectorBasis k)
    have hu_ne : u ≠ 0 := (WithLp.ofLp_eq_zero 2).ne.2 (hL.eigenvectorBasis.orthonormal.ne_zero k)
    have hlam : hL.eigenvalues k = groundedFiedlerValue G d := by
      rw [groundedFiedlerValue_eq_eigenvaluesInc_zero G, Matrix.IsHermitian.eigenvaluesInc_def]
      dsimp only [Matrix.IsHermitian.eigenvalues, k, e]
      rw [Equiv.symm_apply_apply]
    have hLu : groundedLaplacian G d *ᵥ u = groundedFiedlerValue G d • u := by
      simpa [u, hlam] using hL.mulVec_eigenvectorBasis k
    have hMu : M *ᵥ u = (c - groundedFiedlerValue G d) • u :=
      (groundedLaplacian_mulVec_eq_iff_shift G d c u _).mp hLu
    set au : V → ℝ := fun x ↦ |u x|
    have hau_ne : au ≠ 0 := fun h ↦
      hu_ne (funext fun x ↦ abs_eq_zero.mp (congrFun h x))
    have hsub_le : |c - groundedFiedlerValue G d| • au ≤ M *ᵥ au := fun x ↦ by
      simp only [Pi.smul_apply, smul_eq_mul, au]
      rw [← abs_mul, ← smul_eq_mul, ← Pi.smul_apply, ← hMu]
      simp only [Matrix.mulVec, dotProduct]
      refine (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun y _ ↦ ?_)
      rw [abs_mul, abs_of_nonneg (hM.nonneg x y)]
    have hle_r := Matrix.le_of_smul_le_mulVec hM.nonneg hv_pos hMv.le
      (fun x ↦ abs_nonneg (u x)) hau_ne hsub_le
    linarith [(abs_le.mp hle_r).2]
  exact ⟨v, hv_pos, hv_norm, (le_antisymm hlow hup) ▸ hLv⟩

/-- Canonical strictly positive unit eigenvector of `groundedLaplacian G d` for
`groundedFiedlerValue G d` when `G` is connected, `V` is nontrivial, `d ≥ 0`, and `∃ v₀, 0 < d v₀`
(returning `0` otherwise). -/
noncomputable def groundedFiedlerVec (G : SimpleGraph V) [DecidableRel G.Adj]
    (d : V → ℝ) : V → ℝ := by
  classical
  exact if h : G.Connected ∧ Nontrivial V ∧ (∀ x, 0 ≤ d x) ∧ (∃ x, 0 < d x) then
    Classical.choose (exists_pos_unit_eigenvector_groundedLaplacian G d h.1 h.2.1)
  else 0

/-- Definitional expansion of `PaperLib.SimpleGraph.groundedFiedlerVec`. -/
theorem groundedFiedlerVec_def (G : SimpleGraph V) [DecidableRel G.Adj] (d : V → ℝ) :
    groundedFiedlerVec G d = by
      classical
      exact if h : G.Connected ∧ Nontrivial V ∧ (∀ x, 0 ≤ d x) ∧ (∃ x, 0 < d x) then
        Classical.choose (exists_pos_unit_eigenvector_groundedLaplacian G d h.1 h.2.1)
      else 0 := by
  unfold groundedFiedlerVec; rfl

/-- Outside the connected, nontrivial, nonnegative, nonzero-grounding regime,
`PaperLib.SimpleGraph.groundedFiedlerVec` vanishes. -/
theorem groundedFiedlerVec_of_not (G : SimpleGraph V) [DecidableRel G.Adj] (d : V → ℝ)
    (h : ¬ (G.Connected ∧ Nontrivial V ∧ (∀ x, 0 ≤ d x) ∧ (∃ x, 0 < d x))) :
    groundedFiedlerVec G d = 0 := by
  classical
  simp [groundedFiedlerVec_def, h]

/-- On an empty vertex type, `PaperLib.SimpleGraph.groundedFiedlerVec` equals `0`. -/
@[simp]
theorem groundedFiedlerVec_isEmpty [IsEmpty V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (d : V → ℝ) :
    groundedFiedlerVec G d = 0 :=
  groundedFiedlerVec_of_not G d fun h ↦ not_nontrivial V h.2.1

private lemma groundedFiedlerVec_spec (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.Connected)
    (hnt : Nontrivial V) {d : V → ℝ} (hd : ∀ x, 0 ≤ d x) (hd0 : ∃ x, 0 < d x) :
    (∀ v, 0 < groundedFiedlerVec G d v) ∧
      groundedFiedlerVec G d ⬝ᵥ groundedFiedlerVec G d = 1 ∧
      groundedLaplacian G d *ᵥ groundedFiedlerVec G d =
        groundedFiedlerValue G d • groundedFiedlerVec G d := by
  classical
  rw [groundedFiedlerVec_def]
  split_ifs with h'
  · exact Classical.choose_spec (exists_pos_unit_eigenvector_groundedLaplacian G d hG hnt)
  · exact absurd ⟨hG, hnt, hd, hd0⟩ h'

/-- Every entry of `groundedFiedlerVec G d` is strictly positive under the Perron–Frobenius
grounded Laplacian hypotheses. -/
theorem groundedFiedlerVec_pos (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.Connected)
    [Nontrivial V] {d : V → ℝ} (hd : ∀ x, 0 ≤ d x) (hd0 : ∃ x, 0 < d x) (v : V) :
    0 < groundedFiedlerVec G d v :=
  (groundedFiedlerVec_spec G hG ‹Nontrivial V› hd hd0).1 v

/-- `groundedFiedlerVec G d` has Euclidean norm one (`v_F ⬝ᵥ v_F = 1`). -/
theorem groundedFiedlerVec_dotProduct_self (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : G.Connected) [Nontrivial V] {d : V → ℝ} (hd : ∀ x, 0 ≤ d x) (hd0 : ∃ x, 0 < d x) :
    groundedFiedlerVec G d ⬝ᵥ groundedFiedlerVec G d = 1 :=
  (groundedFiedlerVec_spec G hG ‹Nontrivial V› hd hd0).2.1

/-- `groundedFiedlerVec G d` is an eigenvector of `groundedLaplacian G d` for
`groundedFiedlerValue G d`. -/
theorem groundedLaplacian_mulVec_groundedFiedlerVec (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : G.Connected) [Nontrivial V] {d : V → ℝ} (hd : ∀ x, 0 ≤ d x) (hd0 : ∃ x, 0 < d x) :
    groundedLaplacian G d *ᵥ groundedFiedlerVec G d =
      groundedFiedlerValue G d • groundedFiedlerVec G d :=
  (groundedFiedlerVec_spec G hG ‹Nontrivial V› hd hd0).2.2

/-- Under connectivity, `d ≥ 0`, and `∃ v₀, 0 < d v₀`, the grounded Fiedler value is strictly
positive. -/
theorem groundedFiedlerValue_pos (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.Connected)
    {d : V → ℝ} (hd : ∀ v, 0 ≤ d v) (hd0 : ∃ v₀, 0 < d v₀) :
    0 < groundedFiedlerValue G d := by
  have : Nonempty V := hG.nonempty
  have hpd := posDef_groundedLaplacian G hG hd hd0
  rw [groundedFiedlerValue_eq_eigenvaluesInc_zero G, Matrix.IsHermitian.eigenvaluesInc_def]
  have h0 := hpd.eigenvalues_pos
    ((Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V)))
      (⟨0, Fintype.card_pos⟩ : Fin (Fintype.card V)).rev)
  simpa only [Matrix.IsHermitian.eigenvalues, Equiv.symm_apply_apply] using h0

/-- Under connectivity, `|V| ≥ 2`, `d ≥ 0`, and `∃ v₀, 0 < d v₀`, the grounded Fiedler value is
strictly smaller than the second ascending eigenvalue (`λ₁ < λ₂`). -/
theorem groundedFiedlerValue_lt_eigenvaluesInc_one (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : G.Connected) [Nontrivial V] {d : V → ℝ} (hd : ∀ v, 0 ≤ d v) (hd0 : ∃ v₀, 0 < d v₀) :
    groundedFiedlerValue G d <
      (isHermitian_groundedLaplacian G d).eigenvaluesInc ⟨1, Fintype.one_lt_card⟩ := by
  have : Nonempty V := hG.nonempty
  set hL := isHermitian_groundedLaplacian G d
  have hle : groundedFiedlerValue G d ≤ hL.eigenvaluesInc ⟨1, Fintype.one_lt_card⟩ := by
    rw [groundedFiedlerValue_eq_eigenvaluesInc_zero G]
    exact hL.eigenvaluesInc_mono (Fin.zero_le _)
  refine lt_of_le_of_ne hle fun heq ↦ ?_
  obtain ⟨c, hM⟩ := exists_shift_irreducible_groundedLaplacian G hG ‹Nontrivial V› d
  set M : Matrix V V ℝ := c • (1 : Matrix V V ℝ) - groundedLaplacian G d
  set vF : V → ℝ := groundedFiedlerVec G d
  have hvF_pos : ∀ x, 0 < vF x := groundedFiedlerVec_pos G hG hd hd0
  have hvF_norm : vF ⬝ᵥ vF = 1 := groundedFiedlerVec_dotProduct_self G hG hd hd0
  have hMvF : M *ᵥ vF = (c - groundedFiedlerValue G d) • vF :=
    (groundedLaplacian_mulVec_eq_iff_shift G d c vF _).mp
      (groundedLaplacian_mulVec_groundedFiedlerVec G hG hd hd0)
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))
  let k₀ : V := e (⟨0, Fintype.card_pos⟩ : Fin (Fintype.card V)).rev
  let k₁ : V := e (⟨1, Fintype.one_lt_card⟩ : Fin (Fintype.card V)).rev
  have hk_ne : k₀ ≠ k₁ := fun h ↦ by
    have h01 := Fin.rev_injective (e.injective h)
    rw [Fin.ext_iff] at h01
    exact Nat.zero_ne_one h01
  set q₀ : V → ℝ := ⇑(hL.eigenvectorBasis k₀)
  set q₁ : V → ℝ := ⇑(hL.eigenvectorBasis k₁)
  have hlam₀ : hL.eigenvalues k₀ = groundedFiedlerValue G d := by
    rw [groundedFiedlerValue_eq_eigenvaluesInc_zero G, Matrix.IsHermitian.eigenvaluesInc_def]
    dsimp only [Matrix.IsHermitian.eigenvalues, k₀, e]
    rw [Equiv.symm_apply_apply]
  have hlam₁ : hL.eigenvalues k₁ = groundedFiedlerValue G d := by
    rw [heq, Matrix.IsHermitian.eigenvaluesInc_def]
    dsimp only [Matrix.IsHermitian.eigenvalues, k₁, e]
    rw [Equiv.symm_apply_apply]
  have hMq₀ : M *ᵥ q₀ = (c - groundedFiedlerValue G d) • q₀ :=
    (groundedLaplacian_mulVec_eq_iff_shift G d c q₀ _).mp
      (by simpa [q₀, hlam₀] using hL.mulVec_eigenvectorBasis k₀)
  have hMq₁ : M *ᵥ q₁ = (c - groundedFiedlerValue G d) • q₁ :=
    (groundedLaplacian_mulVec_eq_iff_shift G d c q₁ _).mp
      (by simpa [q₁, hlam₁] using hL.mulVec_eigenvectorBasis k₁)
  obtain ⟨a₀, ha₀⟩ := hM.exists_eq_smul_of_mulVec_eq_smul hvF_pos hMvF hMq₀
  obtain ⟨a₁, ha₁⟩ := hM.exists_eq_smul_of_mulVec_eq_smul hvF_pos hMvF hMq₁
  have hq₀_norm : q₀ ⬝ᵥ q₀ = 1 := by
    have h : ⟪hL.eigenvectorBasis k₀, hL.eigenvectorBasis k₀⟫_ℝ = 1 := by
      rw [real_inner_self_eq_norm_sq, hL.eigenvectorBasis.orthonormal.1 k₀, one_pow]
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial] at h
    exact h
  have hq₁_norm : q₁ ⬝ᵥ q₁ = 1 := by
    have h : ⟪hL.eigenvectorBasis k₁, hL.eigenvectorBasis k₁⟫_ℝ = 1 := by
      rw [real_inner_self_eq_norm_sq, hL.eigenvectorBasis.orthonormal.1 k₁, one_pow]
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial] at h
    exact h
  have hq₀₁ : q₀ ⬝ᵥ q₁ = 0 := by
    have h : ⟪hL.eigenvectorBasis k₁, hL.eigenvectorBasis k₀⟫_ℝ = 0 :=
      hL.eigenvectorBasis.orthonormal.2 hk_ne.symm
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial] at h
    exact h
  simp only [ha₀, smul_dotProduct, dotProduct_smul, smul_eq_mul, hvF_norm, mul_one] at hq₀_norm
  simp only [ha₁, smul_dotProduct, dotProduct_smul, smul_eq_mul, hvF_norm, mul_one] at hq₁_norm
  simp only [ha₀, ha₁, smul_dotProduct, dotProduct_smul, smul_eq_mul, hvF_norm, mul_one] at hq₀₁
  rcases mul_eq_zero.mp hq₀₁ with h1 | h0
  · rw [h1, zero_mul] at hq₁_norm; norm_num at hq₁_norm
  · rw [h0, zero_mul] at hq₀_norm; norm_num at hq₀_norm

/-- Every eigenvector of `groundedLaplacian G d` for `groundedFiedlerValue G d` is a scalar
multiple of `groundedFiedlerVec G d`. -/
theorem eq_smul_groundedFiedlerVec_of_mulVec_eq (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : G.Connected) [Nontrivial V] {d : V → ℝ} (hd : ∀ v, 0 ≤ d v) (hd0 : ∃ v₀, 0 < d v₀)
    {w : V → ℝ} (hw : groundedLaplacian G d *ᵥ w = groundedFiedlerValue G d • w) :
    ∃ a : ℝ, w = a • groundedFiedlerVec G d := by
  obtain ⟨c, hM⟩ := exists_shift_irreducible_groundedLaplacian G hG ‹Nontrivial V› d
  have hMvF := (groundedLaplacian_mulVec_eq_iff_shift G d c _ _).mp
    (groundedLaplacian_mulVec_groundedFiedlerVec G hG hd hd0)
  have hMw := (groundedLaplacian_mulVec_eq_iff_shift G d c _ _).mp hw
  exact hM.exists_eq_smul_of_mulVec_eq_smul (groundedFiedlerVec_pos G hG hd hd0) hMvF hMw

/-- Any nonzero entrywise nonnegative eigenvector of `groundedLaplacian G d` has eigenvalue
`groundedFiedlerValue G d`. -/
theorem eigenvalue_eq_groundedFiedlerValue_of_nonneg (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : G.Connected) [Nontrivial V] {d : V → ℝ} (hd : ∀ v, 0 ≤ d v) (hd0 : ∃ v₀, 0 < d v₀)
    {w : V → ℝ} (hw : ∀ v, 0 ≤ w v) (hw0 : w ≠ 0) {μ : ℝ}
    (hLw : groundedLaplacian G d *ᵥ w = μ • w) :
    μ = groundedFiedlerValue G d := by
  obtain ⟨c, hM⟩ := exists_shift_irreducible_groundedLaplacian G hG ‹Nontrivial V› d
  have hMvF := (groundedLaplacian_mulVec_eq_iff_shift G d c _ _).mp
    (groundedLaplacian_mulVec_groundedFiedlerVec G hG hd hd0)
  have hMw := (groundedLaplacian_mulVec_eq_iff_shift G d c _ _).mp hLw
  have hcm := hM.eq_of_mulVec_eq_smul_of_nonneg (groundedFiedlerVec_pos G hG hd hd0) hMvF
    hw hw0 hMw
  linarith

/-- Any nonzero entrywise nonnegative eigenvector of `groundedLaplacian G d` is a strictly
positive scalar multiple of `groundedFiedlerVec G d`. -/
theorem eq_pos_smul_groundedFiedlerVec_of_mulVec_eq_of_nonneg (G : SimpleGraph V)
    [DecidableRel G.Adj] (hG : G.Connected) [Nontrivial V] {d : V → ℝ} (hd : ∀ v, 0 ≤ d v)
    (hd0 : ∃ v₀, 0 < d v₀) {w : V → ℝ} (hw : ∀ v, 0 ≤ w v) (hw0 : w ≠ 0) {μ : ℝ}
    (hLw : groundedLaplacian G d *ᵥ w = μ • w) :
    ∃ a : ℝ, 0 < a ∧ w = a • groundedFiedlerVec G d := by
  obtain ⟨c, hM⟩ := exists_shift_irreducible_groundedLaplacian G hG ‹Nontrivial V› d
  have hMvF := (groundedLaplacian_mulVec_eq_iff_shift G d c _ _).mp
    (groundedLaplacian_mulVec_groundedFiedlerVec G hG hd hd0)
  have hMw := (groundedLaplacian_mulVec_eq_iff_shift G d c _ _).mp hLw
  exact hM.exists_pos_eq_smul_of_mulVec_eq_smul (groundedFiedlerVec_pos G hG hd hd0) hMvF
    hw hw0 hMw

/-- Rayleigh upper bound for the set-grounded Fiedler value: `λ₁(L_S(G)) ≤ |S| / |V|`. -/
theorem groundedFiedlerValue_groundedSet_le_card_div_card (G : SimpleGraph V)
    [DecidableRel G.Adj] (S : Finset V) :
    groundedFiedlerValue G (fun v ↦ if v ∈ S then 1 else 0) ≤
      (S.card : ℝ) / (Fintype.card V : ℝ) := by
  by_cases hV : Nonempty V
  · rw [groundedFiedlerValue_eq_eigenvaluesInc_zero G]
    have h1 : (1 : V → ℝ) ≠ 0 := by
      obtain ⟨v₀⟩ := hV
      exact fun h ↦ one_ne_zero (congrFun h v₀)
    have hle := (isHermitian_groundedLaplacian G
      (fun v ↦ if v ∈ S then 1 else 0)).eigenvaluesInc_zero_le_rayleighQuotient h1
    have hnum : (1 : V → ℝ) ⬝ᵥ groundedLaplacian G (fun v ↦ if v ∈ S then 1 else 0) *ᵥ 1 =
        (S.card : ℝ) := by
      rw [← groundedSetLaplacian_def, dotProduct_groundedSetLaplacian_mulVec G]
      simp
    have hden : (1 : V → ℝ) ⬝ᵥ (1 : V → ℝ) = (Fintype.card V : ℝ) := by simp [dotProduct]
    rwa [Matrix.rayleighQuotient_def, hnum, hden] at hle
  · have : IsEmpty V := not_nonempty_iff.mp hV
    rw [groundedFiedlerValue_isEmpty G]
    positivity

/-- For any proper subset `S ≠ Finset.univ`, `λ₁(L_S(G)) < 1`. -/
theorem groundedFiedlerValue_groundedSet_lt_one (G : SimpleGraph V) [DecidableRel G.Adj]
    {S : Finset V} (hS : S ≠ Finset.univ) :
    groundedFiedlerValue G (fun v ↦ if v ∈ S then 1 else 0) < 1 := by
  have hcard : S.card < Fintype.card V := by
    simpa only [Finset.card_univ] using Finset.card_lt_card (Finset.ssubset_univ_iff.mpr hS)
  have hV_pos : (0 : ℝ) < (Fintype.card V : ℝ) := by
    exact_mod_cast Nat.lt_of_le_of_lt (Nat.zero_le _) hcard
  have hlt : (S.card : ℝ) / (Fintype.card V : ℝ) < 1 :=
    (div_lt_one hV_pos).mpr (by exact_mod_cast hcard)
  exact (groundedFiedlerValue_groundedSet_le_card_div_card G S).trans_lt hlt

end GroundedFiedlerPair

end PaperLib.SimpleGraph
