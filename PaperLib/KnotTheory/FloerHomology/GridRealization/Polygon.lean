module

public import PaperLib.KnotTheory.FloerHomology.GridRealization.Basic
public import TauCeti.Geometry.Polygon.Simple
public import TauCeti.KnotTheory.Grid.Unknot.Basic

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import TauCeti.Analysis.Normed.Module.Homogeneous
import TauCeti.Topology.Homeomorph.SetCongr

/-!
# Canonical Polygonal Realization and Grid Presentation of Knots in `S³`

This module constructs the canonical spatial realization of a knot grid diagram `G : GridDiagram n`
(`hG : G.IsKnot`) in `ℝ³` and `S³`, defines the grid-presentation predicate
`PaperLib.KnotTheory.FloerHomology.GridDiagram.IsKnot.Presents`, and proves (under standard Lean
axioms) the base-case witness that the standard `2 × 2` grid diagram presents the unknot:

* **Canonical simple polygon in `ℝ³`
  (`PaperLib.KnotTheory.FloerHomology.GridDiagram.IsKnot.realizePolygon`)**: traversing the
  unique cycle of `G.componentPerm` with horizontal segments in `z = 0` and tented vertical
  bridges reaching `z = 1` produces a simple `3n`-vertex polygon in `ℝ³`, whose circle realization
  `realizeInEuclidean hG : Circle → ℝ³` is a closed topological embedding.
* **Spatial realization in `S³`
  (`PaperLib.KnotTheory.FloerHomology.GridDiagram.IsKnot.realizeInSphere`)**: composing
  `realizeInEuclidean hG` with inverse stereographic projection
  `PaperLib.KnotTheory.FloerHomology.stereographicInvThree` gives a closed topological embedding
  `Circle → S³`.
* **Grid presentation (`PaperLib.KnotTheory.FloerHomology.GridDiagram.IsKnot.Presents`)**:
  `Presents hG K` holds when a self-homeomorphism of `S³` carries `Set.range (realizeInSphere hG)`
  onto `Set.range K`. We prove invariance under ambient diffeomorphisms, smooth ambient isotopies,
  and marking swaps (`G.swapMarkings`), induced range and complement homeomorphisms, and the
  explicit witness `PaperLib.KnotTheory.FloerHomology.presents_unknot_twoByTwo`.

## Main definitions

- `PaperLib.KnotTheory.FloerHomology.GridDiagram.IsKnot.realizePolygon`: canonical simple
  `3n`-vertex polygon in `ℝ³` realizing a knot grid diagram.
- `PaperLib.KnotTheory.FloerHomology.GridDiagram.IsKnot.realizeInEuclidean`: circle
  parametrization `Circle → ℝ³` of `realizePolygon`.
- `PaperLib.KnotTheory.FloerHomology.GridDiagram.IsKnot.realizeInSphere`: spatial realization
  `Circle → S³` obtained via `stereographicInvThree`.
- `PaperLib.KnotTheory.FloerHomology.GridDiagram.IsKnot.Presents`: grid-presentation predicate
  up to self-homeomorphism of `S³`.

## Main results

- `PaperLib.KnotTheory.FloerHomology.GridDiagram.IsKnot.realizePolygon_spec`,
  `PaperLib.KnotTheory.FloerHomology.GridDiagram.IsKnot.range_realizeInEuclidean`,
  `PaperLib.KnotTheory.FloerHomology.GridDiagram.IsKnot.isClosedEmbedding_realizeInEuclidean`,
  `PaperLib.KnotTheory.FloerHomology.GridDiagram.IsKnot.range_realizeInSphere`,
  `PaperLib.KnotTheory.FloerHomology.GridDiagram.IsKnot.isEmbedding_realizeInSphere`,
  `PaperLib.KnotTheory.FloerHomology.GridDiagram.IsKnot.isClosedEmbedding_realizeInSphere`:
  boundary, range, and closed-embedding properties of the spatial realizations in `ℝ³` and `S³`.
- `PaperLib.KnotTheory.FloerHomology.GridDiagram.IsKnot.presents_iff`,
  `PaperLib.KnotTheory.FloerHomology.GridDiagram.IsKnot.Presents.transDiffeomorph`,
  `PaperLib.KnotTheory.FloerHomology.GridDiagram.IsKnot.Presents.of_smoothAmbientIsotopic`,
  `PaperLib.KnotTheory.FloerHomology.GridDiagram.IsKnot.presents_iff_of_smoothAmbientIsotopic`,
  `PaperLib.KnotTheory.FloerHomology.GridDiagram.IsKnot.Presents.nonempty_range_homeomorph`,
  `PaperLib.KnotTheory.FloerHomology.GridDiagram.IsKnot.Presents.nonempty_compl_homeomorph`,
  `PaperLib.KnotTheory.FloerHomology.GridDiagram.IsKnot.range_realizeInEuclidean_swapMarkings`,
  `PaperLib.KnotTheory.FloerHomology.GridDiagram.IsKnot.range_realizeInSphere_swapMarkings`,
  `PaperLib.KnotTheory.FloerHomology.GridDiagram.IsKnot.presents_swapMarkings_iff`,
  `PaperLib.KnotTheory.FloerHomology.GridDiagram.IsKnot.Presents.swapMarkings`:
  characterizations, ambient isotopy and marking-swap invariance, and knot-complement
  homeomorphisms.
- `PaperLib.KnotTheory.FloerHomology.presents_unknot_twoByTwo`: explicit witness that
  `TauCeti.GridDiagram.twoByTwo` presents `TauCeti.unknot`.

## References

- P. S. Ozsváth, A. I. Stipsicz, and Z. Szabó, *Grid Homology for Knots and Links*,
  Mathematical Surveys and Monographs **208**, American Mathematical Society, 2015,
  `doi:10.1090/surv/208`, Chapter 3.
- P. R. Cromwell, *Embedding knots and links in an open book I: Basic properties*, Topology and
  its Applications **64** (1995), 37–58, `doi:10.1016/0166-8641(94)00087-j`.
- D. Rolfsen, *Knots and Links*, Mathematics Lecture Series **7**, Publish or Perish, 1976,
  ISBN `0-914098-16-0`.
-/

public section

open Metric Set Topology
open scoped Manifold ContDiff

namespace PaperLib.KnotTheory.FloerHomology

open TauCeti

/-! ### Canonical polygonal realization of a knot grid diagram -/

namespace GridDiagram.IsKnot

section Realize

variable {n : ℕ} {G : GridDiagram n} (hG : G.IsKnot)

private lemma val_finRotate {m : ℕ} (t : Fin m) :
    (finRotate m t : ℕ) = (t.val + 1) % m := by
  match m with
  | 0 => exact Fin.elim0 t
  | 1 =>
    have ht : t = 0 := Subsingleton.elim t 0
    subst ht
    simp
  | k + 2 =>
    rw [finRotate_apply, Fin.val_add, Fin.val_one']
    simp [Nat.mod_eq_of_lt (by omega : 1 < k + 2)]

/-- The canonical starting column `0 : Fin n` of a knot grid diagram. -/
private def startCol : Fin n :=
  ⟨0, Nat.pos_of_ne_zero hG.ne_zero⟩

/-- The `t`-th column along the unique cycle of `G.componentPerm` starting from column `0`. -/
private noncomputable def cycleCol (t : Fin n) : Fin n :=
  hG.traversal (startCol hG) t

private theorem cycleCol_injective : Function.Injective (cycleCol hG) :=
  (hG.traversal (startCol hG)).injective

/-- Advancing the traversal index by `finRotate n` applies `G.componentPerm` to the column,
including across the wrap-around from `n - 1` back to `0`. -/
private theorem cycleCol_finRotate (t : Fin n) :
    cycleCol hG (finRotate n t) = G.componentPerm (cycleCol hG t) := by
  simp only [cycleCol, TauCeti.GridDiagram.IsKnot.traversal_apply, val_finRotate]
  by_cases hlast : (t : ℕ) + 1 < n
  · rw [Nat.mod_eq_of_lt hlast, pow_succ', Equiv.Perm.mul_apply]
  · have ht : (t : ℕ) + 1 = n := by omega
    rw [ht, Nat.mod_self, pow_zero, Equiv.Perm.coe_one, id_eq,
      show G.componentPerm ((G.componentPerm ^ (t : ℕ)) (startCol hG)) =
        (G.componentPerm ^ ((t : ℕ) + 1)) (startCol hG) from by
          rw [pow_succ', Equiv.Perm.mul_apply],
      ht]
    have hcyc := Finset.coe_univ (α := Fin n) ▸ hG.isCycleOn_componentPerm
    simpa using (hcyc.pow_card_apply (Finset.mem_univ (startCol hG))).symm

/-- The `3 * n` vertices of the tented rectilinear spatial realization of a knot grid diagram `G`:
at cycle step `t = k / 3`,
- `k % 3 = 0` is the `O`-marking `(c_t, O(c_t), 0)`,
- `k % 3 = 1` is the `X`-marking `(c_{t+1}, O(c_t), 0)` in the same row,
- `k % 3 = 2` is the vertical bridge apex `(c_{t+1}, (O(c_t) + O(c_{t+1})) / 2, 1)`. -/
private noncomputable def realizeVertex (k : Fin (3 * n)) : EuclideanSpace ℝ (Fin 3) :=
  let t : Fin n := ⟨k.val / 3, Nat.div_lt_of_lt_mul (by omega)⟩
  let c : Fin n := cycleCol hG t
  let c' : Fin n := cycleCol hG (finRotate n t)
  match k.val % 3 with
  | 0 => WithLp.toLp 2 ![(c.val : ℝ), ((G.O c).val : ℝ), 0]
  | 1 => WithLp.toLp 2 ![(c'.val : ℝ), ((G.O c).val : ℝ), 0]
  | _ => WithLp.toLp 2 ![(c'.val : ℝ), (((G.O c).val : ℝ) + ((G.O c').val : ℝ)) / 2, 1]

/-- The underlying `3 * n`-vertex polygon in `ℝ³` of a knot grid diagram. -/
private noncomputable def realizeRawPolygon : Polygon (EuclideanSpace ℝ (Fin 3)) (3 * n) :=
  ⟨realizeVertex hG⟩

private lemma realizeVertex_zero (t : Fin n) :
    realizeVertex hG ⟨3 * t.val, by omega⟩ =
      WithLp.toLp 2 ![((cycleCol hG t : ℕ) : ℝ), ((G.O (cycleCol hG t) : ℕ) : ℝ), 0] := by
  simp only [realizeVertex, show (3 * t.val) / 3 = t.val by omega,
    show (3 * t.val) % 3 = 0 by omega]

private lemma realizeVertex_one (t : Fin n) :
    realizeVertex hG ⟨3 * t.val + 1, by omega⟩ =
      WithLp.toLp 2 ![((cycleCol hG (finRotate n t) : ℕ) : ℝ),
        ((G.O (cycleCol hG t) : ℕ) : ℝ), 0] := by
  simp only [realizeVertex, show (3 * t.val + 1) / 3 = t.val by omega,
    show (3 * t.val + 1) % 3 = 1 by omega]

private lemma realizeVertex_two (t : Fin n) :
    realizeVertex hG ⟨3 * t.val + 2, by omega⟩ =
      WithLp.toLp 2 ![((cycleCol hG (finRotate n t) : ℕ) : ℝ),
        (((G.O (cycleCol hG t) : ℕ) : ℝ) +
          ((G.O (cycleCol hG (finRotate n t)) : ℕ) : ℝ)) / 2,
        1] := by
  simp only [realizeVertex, show (3 * t.val + 2) / 3 = t.val by omega,
    show (3 * t.val + 2) % 3 = 2 by omega]

private lemma finRotate_three_mul_zero {m : ℕ} (t : Fin m) :
    finRotate (3 * m) ⟨3 * t.val, by omega⟩ = ⟨3 * t.val + 1, by omega⟩ :=
  Fin.ext (by rw [val_finRotate]; dsimp only; exact Nat.mod_eq_of_lt (by have := t.isLt; omega))

private lemma finRotate_three_mul_one {m : ℕ} (t : Fin m) :
    finRotate (3 * m) ⟨3 * t.val + 1, by omega⟩ = ⟨3 * t.val + 2, by omega⟩ :=
  Fin.ext (by rw [val_finRotate]; dsimp only; exact Nat.mod_eq_of_lt (by have := t.isLt; omega))

private lemma finRotate_three_mul_two {m : ℕ} (t : Fin m) :
    finRotate (3 * m) ⟨3 * t.val + 2, by omega⟩ = ⟨3 * (finRotate m t).val, by omega⟩ := by
  apply Fin.ext
  dsimp only
  rw [val_finRotate, val_finRotate]
  dsimp only
  by_cases hlast : t.val + 1 < m
  · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt hlast]; omega
  · have ht : t.val + 1 = m := by have := t.isLt; omega
    rw [show 3 * t.val + 2 + 1 = 3 * m by omega, Nat.mod_self, ht, Nat.mod_self]

private lemma edge_zero_coords {t : Fin n} {x : EuclideanSpace ℝ (Fin 3)}
    (hx : x ∈ (realizeRawPolygon hG).edgeSet ℝ ⟨3 * t.val, by omega⟩) :
    ∃ s ∈ Icc (0 : ℝ) 1,
      x 0 = (1 - s) * (cycleCol hG t : ℕ) + s * (cycleCol hG (finRotate n t) : ℕ) ∧
      x 1 = (G.O (cycleCol hG t) : ℕ) ∧ x 2 = 0 := by
  obtain ⟨s, hs, rfl⟩ := hx
  have hp : AffineMap.lineMap (realizeRawPolygon hG ⟨3 * t.val, by omega⟩)
      (realizeRawPolygon hG (finRotate (3 * n) ⟨3 * t.val, by omega⟩)) s =
      AffineMap.lineMap (realizeVertex hG ⟨3 * t.val, by omega⟩)
        (realizeVertex hG ⟨3 * t.val + 1, by omega⟩) s := by
    change AffineMap.lineMap _ (realizeVertex hG _) s = _; rw [finRotate_three_mul_zero]; rfl
  rw [hp, realizeVertex_zero hG, realizeVertex_one hG]
  refine ⟨s, hs, by simp [AffineMap.lineMap_apply_module], ?_,
    by simp [AffineMap.lineMap_apply_module]⟩
  simp only [AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    Matrix.cons_val_one, Matrix.cons_val_zero]; ring

private lemma edge_one_coords {t : Fin n} {x : EuclideanSpace ℝ (Fin 3)}
    (hx : x ∈ (realizeRawPolygon hG).edgeSet ℝ ⟨3 * t.val + 1, by omega⟩) :
    ∃ s ∈ Icc (0 : ℝ) 1,
      x 0 = (cycleCol hG (finRotate n t) : ℕ) ∧
      x 1 = (1 - s / 2) * (G.O (cycleCol hG t) : ℕ) +
            (s / 2) * (G.O (cycleCol hG (finRotate n t)) : ℕ) ∧ x 2 = s := by
  obtain ⟨s, hs, rfl⟩ := hx
  refine ⟨s, hs, ?_, ?_, ?_⟩ <;>
  · change AffineMap.lineMap (realizeVertex hG ⟨3 * t.val + 1, by omega⟩)
        (realizeVertex hG (finRotate (3 * n) ⟨3 * t.val + 1, by omega⟩)) s _ = _
    rw [finRotate_three_mul_one, realizeVertex_one hG, realizeVertex_two hG]
    simp only [AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]; ring

private lemma edge_two_coords {t : Fin n} {x : EuclideanSpace ℝ (Fin 3)}
    (hx : x ∈ (realizeRawPolygon hG).edgeSet ℝ ⟨3 * t.val + 2, by omega⟩) :
    ∃ s ∈ Icc (0 : ℝ) 1,
      x 0 = (cycleCol hG (finRotate n t) : ℕ) ∧
      x 1 = ((1 - s) / 2) * (G.O (cycleCol hG t) : ℕ) +
            ((1 + s) / 2) * (G.O (cycleCol hG (finRotate n t)) : ℕ) ∧ x 2 = 1 - s := by
  obtain ⟨s, hs, rfl⟩ := hx
  refine ⟨s, hs, ?_, ?_, ?_⟩ <;>
  · change AffineMap.lineMap (realizeVertex hG ⟨3 * t.val + 2, by omega⟩)
        (realizeVertex hG (finRotate (3 * n) ⟨3 * t.val + 2, by omega⟩)) s _ = _
    rw [finRotate_three_mul_two, realizeVertex_two hG, realizeVertex_zero hG]
    simp only [AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]; ring

private lemma fin_three_cases {m : ℕ} (k : Fin (3 * m)) :
    (∃ t : Fin m, k = ⟨3 * t.val, by omega⟩) ∨
    (∃ t : Fin m, k = ⟨3 * t.val + 1, by omega⟩) ∨
    (∃ t : Fin m, k = ⟨3 * t.val + 2, by omega⟩) := by
  let t : Fin m := ⟨k.val / 3, Nat.div_lt_of_lt_mul (by omega)⟩
  have hmod : k.val % 3 = 0 ∨ k.val % 3 = 1 ∨ k.val % 3 = 2 := by omega
  rcases hmod with h0 | h1 | h2
  · exact Or.inl ⟨t, Fin.ext (by dsimp [t]; omega)⟩
  · exact Or.inr (Or.inl ⟨t, Fin.ext (by dsimp [t]; omega)⟩)
  · exact Or.inr (Or.inr ⟨t, Fin.ext (by dsimp [t]; omega)⟩)

private lemma eq_of_O_cycleCol_natCast_eq {t₁ t₂ : Fin n}
    (h : ((G.O (cycleCol hG t₁) : ℕ) : ℝ) = ((G.O (cycleCol hG t₂) : ℕ) : ℝ)) :
    t₁ = t₂ :=
  cycleCol_injective hG (G.O.toPerm.injective (Fin.ext (by exact_mod_cast h)))

private lemma eq_of_cycleCol_natCast_eq {t₁ t₂ : Fin n}
    (h : ((cycleCol hG t₁ : ℕ) : ℝ) = ((cycleCol hG t₂ : ℕ) : ℝ)) :
    t₁ = t₂ :=
  cycleCol_injective hG (Fin.ext (by exact_mod_cast h))

private lemma O_cycleCol_ne_O_cycleCol_finRotate (t : Fin n) :
    ((G.O (cycleCol hG t) : ℕ) : ℝ) ≠ ((G.O (cycleCol hG (finRotate n t)) : ℕ) : ℝ) := by
  intro h
  have hc : cycleCol hG (finRotate n t) = cycleCol hG t :=
    congrArg (cycleCol hG) (eq_of_O_cycleCol_natCast_eq hG h).symm
  rw [cycleCol_finRotate hG] at hc
  exact G.componentPerm_apply_ne_self (cycleCol hG t) hc

private theorem isSimple_realizeRawPolygon : (realizeRawPolygon hG).IsSimple ℝ := by
  refine ⟨fun k ↦ ?_, fun i j x hij hi hj ↦ ?_⟩
  · rcases fin_three_cases k with ⟨t, rfl⟩ | ⟨t, rfl⟩ | ⟨t, rfl⟩
    · intro h
      have h0 : realizeVertex hG ⟨3 * t.val, by omega⟩ 0 =
          realizeVertex hG (finRotate (3 * n) ⟨3 * t.val, by omega⟩) 0 := congrArg (· 0) h
      rw [finRotate_three_mul_zero, realizeVertex_zero hG, realizeVertex_one hG] at h0
      simp only [Matrix.cons_val_zero] at h0
      have hc : cycleCol hG (finRotate n t) = cycleCol hG t :=
        congrArg (cycleCol hG) (eq_of_cycleCol_natCast_eq hG h0).symm
      rw [cycleCol_finRotate hG] at hc
      exact G.componentPerm_apply_ne_self (cycleCol hG t) hc
    · intro h
      have h2 : realizeVertex hG ⟨3 * t.val + 1, by omega⟩ 2 =
          realizeVertex hG (finRotate (3 * n) ⟨3 * t.val + 1, by omega⟩) 2 := congrArg (· 2) h
      rw [finRotate_three_mul_one, realizeVertex_one hG, realizeVertex_two hG] at h2
      norm_num at h2
    · intro h
      have h2 : realizeVertex hG ⟨3 * t.val + 2, by omega⟩ 2 =
          realizeVertex hG (finRotate (3 * n) ⟨3 * t.val + 2, by omega⟩) 2 := congrArg (· 2) h
      rw [finRotate_three_mul_two, realizeVertex_two hG, realizeVertex_zero hG] at h2
      norm_num at h2
  · have h01 : ∀ (t₁ t₂ : Fin n),
        x ∈ (realizeRawPolygon hG).edgeSet ℝ ⟨3 * t₁.val, by omega⟩ →
        x ∈ (realizeRawPolygon hG).edgeSet ℝ ⟨3 * t₂.val + 1, by omega⟩ →
        (⟨3 * t₂.val + 1, by omega⟩ : Fin (3 * n)) = finRotate (3 * n) ⟨3 * t₁.val, by omega⟩ ∧
          x = realizeRawPolygon hG ⟨3 * t₂.val + 1, by omega⟩ := by
      intro t₁ t₂ h₁ h₂
      obtain ⟨_, _, _, hy₁, hz₁⟩ := edge_zero_coords hG h₁
      obtain ⟨s₂, _, hx₂, hy₂, hz₂⟩ := edge_one_coords hG h₂
      have hs₂ : s₂ = 0 := by linarith
      subst hs₂
      have ht : t₁ = t₂ := eq_of_O_cycleCol_natCast_eq hG (by linarith)
      subst ht
      refine ⟨(finRotate_three_mul_zero t₁).symm, ?_⟩
      change x = realizeVertex hG ⟨3 * t₁.val + 1, by omega⟩
      rw [realizeVertex_one hG]
      ext idx; fin_cases idx <;> simp [hx₂, hy₂, hz₂]
    have h02 : ∀ (t₁ t₂ : Fin n),
        x ∈ (realizeRawPolygon hG).edgeSet ℝ ⟨3 * t₁.val, by omega⟩ →
        x ∈ (realizeRawPolygon hG).edgeSet ℝ ⟨3 * t₂.val + 2, by omega⟩ →
        (⟨3 * t₁.val, by omega⟩ : Fin (3 * n)) = finRotate (3 * n) ⟨3 * t₂.val + 2, by omega⟩ ∧
          x = realizeRawPolygon hG ⟨3 * t₁.val, by omega⟩ := by
      intro t₁ t₂ h₁ h₂
      obtain ⟨_, _, _, hy₁, hz₁⟩ := edge_zero_coords hG h₁
      obtain ⟨s₂, _, hx₂, hy₂, hz₂⟩ := edge_two_coords hG h₂
      have hs₂ : s₂ = 1 := by linarith
      subst hs₂
      have ht : t₁ = finRotate n t₂ := eq_of_O_cycleCol_natCast_eq hG (by linarith)
      subst ht
      refine ⟨(finRotate_three_mul_two t₂).symm, ?_⟩
      change x = realizeVertex hG ⟨3 * (finRotate n t₂).val, by omega⟩
      rw [realizeVertex_zero hG]
      ext idx; fin_cases idx <;> simp [hx₂, hy₁, hz₁]
    have h12 : ∀ (t₁ t₂ : Fin n),
        x ∈ (realizeRawPolygon hG).edgeSet ℝ ⟨3 * t₁.val + 1, by omega⟩ →
        x ∈ (realizeRawPolygon hG).edgeSet ℝ ⟨3 * t₂.val + 2, by omega⟩ →
        (⟨3 * t₂.val + 2, by omega⟩ : Fin (3 * n)) =
            finRotate (3 * n) ⟨3 * t₁.val + 1, by omega⟩ ∧
          x = realizeRawPolygon hG ⟨3 * t₂.val + 2, by omega⟩ := by
      intro t₁ t₂ h₁ h₂
      obtain ⟨s₁, hs₁, hx₁, hy₁, hz₁⟩ := edge_one_coords hG h₁
      obtain ⟨s₂, hs₂, hx₂, hy₂, hz₂⟩ := edge_two_coords hG h₂
      have ht : t₁ = t₂ :=
        (finRotate n).injective (eq_of_cycleCol_natCast_eq hG (hx₁.symm.trans hx₂))
      subst ht
      have hne := O_cycleCol_ne_O_cycleCol_finRotate hG t₁
      have hdiff : (s₁ - 1 - s₂) *
          (((G.O (cycleCol hG (finRotate n t₁)) : ℕ) : ℝ) -
            ((G.O (cycleCol hG t₁) : ℕ) : ℝ)) = 0 := by linarith
      have hs : s₁ - 1 - s₂ = 0 :=
        (mul_eq_zero.mp hdiff).resolve_right (sub_ne_zero.mpr hne.symm)
      have hs₁1 : s₁ = 1 := by linarith [hs₁.2, hs₂.1]
      have hs₂0 : s₂ = 0 := by linarith [hs₁.2, hs₂.1]
      subst hs₁1; subst hs₂0
      refine ⟨(finRotate_three_mul_one t₁).symm, ?_⟩
      change x = realizeVertex hG ⟨3 * t₁.val + 2, by omega⟩
      rw [realizeVertex_two hG]
      ext idx; fin_cases idx
      · simp [hx₁]
      · trans (((G.O (cycleCol hG t₁) : ℕ) : ℝ) +
            ((G.O (cycleCol hG (finRotate n t₁)) : ℕ) : ℝ)) / 2
        · change x 1 = _; rw [hy₁]; ring
        · rfl
      · simp [hz₁]
    rcases fin_three_cases i with ⟨t₁, rfl⟩ | ⟨t₁, rfl⟩ | ⟨t₁, rfl⟩ <;>
    rcases fin_three_cases j with ⟨t₂, rfl⟩ | ⟨t₂, rfl⟩ | ⟨t₂, rfl⟩
    · obtain ⟨_, _, _, hy₁, _⟩ := edge_zero_coords hG hi
      obtain ⟨_, _, _, hy₂, _⟩ := edge_zero_coords hG hj
      have ht := eq_of_O_cycleCol_natCast_eq hG (hy₁.symm.trans hy₂)
      subst ht; exact absurd rfl hij
    · exact Or.inl (h01 t₁ t₂ hi hj)
    · exact Or.inr (h02 t₁ t₂ hi hj)
    · exact Or.inr (h01 t₂ t₁ hj hi)
    · obtain ⟨_, _, hx₁, _, _⟩ := edge_one_coords hG hi
      obtain ⟨_, _, hx₂, _, _⟩ := edge_one_coords hG hj
      have ht := (finRotate n).injective (eq_of_cycleCol_natCast_eq hG (hx₁.symm.trans hx₂))
      subst ht; exact absurd rfl hij
    · exact Or.inl (h12 t₁ t₂ hi hj)
    · exact Or.inl (h02 t₂ t₁ hj hi)
    · exact Or.inr (h12 t₂ t₁ hj hi)
    · obtain ⟨_, _, hx₁, _, _⟩ := edge_two_coords hG hi
      obtain ⟨_, _, hx₂, _, _⟩ := edge_two_coords hG hj
      have ht := (finRotate n).injective (eq_of_cycleCol_natCast_eq hG (hx₁.symm.trans hx₂))
      subst ht; exact absurd rfl hij

/-- The canonical simple polygon in `ℝ³` realizing a knot grid diagram `G` (`hG : G.IsKnot`), with
`3n` vertices alternating horizontal segments at height `z = 0` and vertical tent bridges reaching
height `z = 1`. -/
noncomputable def realizePolygon : SimplePolygon ℝ (EuclideanSpace ℝ (Fin 3)) where
  numVertices := 3 * n
  neZero := ⟨by have := hG.ne_zero; omega⟩
  toPolygon := realizeRawPolygon hG
  isSimple := isSimple_realizeRawPolygon hG

/-- The canonical spatial realization of a knot grid diagram `G` as a closed curve
`Circle → ℝ³`. -/
@[expose]
noncomputable def realizeInEuclidean : Circle → EuclideanSpace ℝ (Fin 3) :=
  (realizePolygon hG).realize

/-- The image of `realizeInEuclidean` is the boundary of `realizePolygon`. -/
@[simp]
theorem range_realizeInEuclidean :
    Set.range (realizeInEuclidean hG) = (realizePolygon hG).toPolygon.boundary ℝ :=
  (realizePolygon hG).range_realize

/-- Specification of `realizePolygon`: it has `3 * n` vertices and its boundary in `ℝ³` equals
the range of `realizeInEuclidean`. -/
theorem realizePolygon_spec :
    (realizePolygon hG).numVertices = 3 * n ∧
      (realizePolygon hG).toPolygon.boundary ℝ = Set.range (realizeInEuclidean hG) :=
  ⟨rfl, (range_realizeInEuclidean hG).symm⟩

/-- The spatial realization `realizeInEuclidean` of any knot grid diagram is a closed topological
embedding of `Circle` into `ℝ³`. -/
theorem isClosedEmbedding_realizeInEuclidean : IsClosedEmbedding (realizeInEuclidean hG) :=
  (realizePolygon hG).isClosedEmbedding_realize

/-- The canonical spatial realization of a knot grid diagram `G` in the unit three-sphere `S³`,
obtained by composing `realizeInEuclidean` with inverse stereographic projection
`PaperLib.KnotTheory.FloerHomology.stereographicInvThree`. -/
@[expose]
noncomputable def realizeInSphere : Circle → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  stereographicInvThree ∘ realizeInEuclidean hG

/-- The image of `realizeInSphere` is the stereographic image of the image of
`realizeInEuclidean`. -/
theorem range_realizeInSphere :
    Set.range (realizeInSphere hG) = stereographicInvThree '' Set.range (realizeInEuclidean hG) :=
  Set.range_comp stereographicInvThree (realizeInEuclidean hG)

/-- The spatial realization `realizeInSphere` of any knot grid diagram is a topological embedding
of `Circle` into `S³`. -/
theorem isEmbedding_realizeInSphere : IsEmbedding (realizeInSphere hG) :=
  isEmbedding_stereographicInvThree.comp (isClosedEmbedding_realizeInEuclidean hG).isEmbedding

/-- The spatial realization `realizeInSphere` of any knot grid diagram is a closed topological
embedding of `Circle` into `S³`. -/
theorem isClosedEmbedding_realizeInSphere : IsClosedEmbedding (realizeInSphere hG) :=
  (isEmbedding_realizeInSphere hG).continuous.isClosedEmbedding
    (isEmbedding_realizeInSphere hG).injective

/-- A knot grid diagram `G` (`hG : G.IsKnot`) **presents** a smooth circle embedding `K` in `S³`
when some self-homeomorphism of `S³` carries the image of `realizeInSphere hG` onto the image
of `K`. -/
@[expose]
def Presents (K : SmoothCircleEmbedding (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) : Prop :=
  ∃ e : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
    e '' Set.range (realizeInSphere hG) =
      Set.range (K : Circle → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)

/-- Defining characterization of `PaperLib.KnotTheory.FloerHomology.GridDiagram.IsKnot.Presents`. -/
@[grind =]
theorem presents_iff
    {K : SmoothCircleEmbedding (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)} :
    Presents hG K ↔
      ∃ e : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
        e '' Set.range (realizeInSphere hG) =
          Set.range (K : Circle → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
  Iff.rfl

variable {hG} in
/-- Transporting a smooth knot in `S³` by an ambient diffeomorphism preserves grid presentations. -/
theorem Presents.transDiffeomorph
    {K : SmoothCircleEmbedding (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    (hP : Presents hG K)
    (φ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ⟮𝓡 3, 𝓡 3⟯
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    Presents hG (K.transDiffeomorph φ) := by
  obtain ⟨e, he⟩ := hP
  refine ⟨e.trans φ.toHomeomorph, ?_⟩
  have hcoe : (K.transDiffeomorph φ : Circle → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) =
      φ.toHomeomorph ∘ (K : Circle → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    funext fun z ↦ SmoothEmbedding.transDiffeomorph_apply K φ z
  rw [hcoe, Set.range_comp, ← he,
    show ⇑(e.trans φ.toHomeomorph) = ⇑φ.toHomeomorph ∘ ⇑e from rfl, Set.image_comp]

variable {hG} in
/-- If `G` presents `K₁` and `K₁` is smoothly ambient isotopic to `K₂`, then `G` presents `K₂`. -/
theorem Presents.of_smoothAmbientIsotopic
    {K₁ K₂ : SmoothCircleEmbedding (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    (hP : Presents hG K₁) (hK : K₁.SmoothAmbientIsotopic K₂) :
    Presents hG K₂ := by
  obtain ⟨e, he⟩ := hP
  obtain ⟨Φ, hΦ⟩ := SmoothEmbedding.smoothAmbientIsotopic_def.mp hK
  refine ⟨e.trans Φ.final.toHomeomorph, ?_⟩
  have hcoe : (K₂ : Circle → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) =
      Φ.final.toHomeomorph ∘ (K₁ : Circle → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    funext fun z ↦ (hΦ z).symm
  rw [hcoe, Set.range_comp, ← he,
    show ⇑(e.trans Φ.final.toHomeomorph) = ⇑Φ.final.toHomeomorph ∘ ⇑e from rfl, Set.image_comp]

/-- Smoothly ambient isotopic knots in `S³` are presented by the same knot grid diagrams. -/
theorem presents_iff_of_smoothAmbientIsotopic
    {K₁ K₂ : SmoothCircleEmbedding (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    (hK : K₁.SmoothAmbientIsotopic K₂) :
    Presents hG K₁ ↔ Presents hG K₂ :=
  ⟨fun h ↦ h.of_smoothAmbientIsotopic hK, fun h ↦ h.of_smoothAmbientIsotopic hK.symm⟩

variable {hG} in
/-- If `G` presents `K`, then the image of `realizeInSphere hG` is homeomorphic to the image of
`K`. -/
theorem Presents.nonempty_range_homeomorph
    {K : SmoothCircleEmbedding (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    (hP : Presents hG K) :
    Nonempty (Set.range (realizeInSphere hG) ≃ₜ
      Set.range (K : Circle → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) := by
  obtain ⟨e, he⟩ := hP
  exact ⟨(e.image (Set.range (realizeInSphere hG))).trans (Homeomorph.setCongr he)⟩

variable {hG} in
/-- If `G` presents `K`, then the knot complements `(range (realizeInSphere hG))ᶜ` and
`(range K)ᶜ` are homeomorphic. -/
theorem Presents.nonempty_compl_homeomorph
    {K : SmoothCircleEmbedding (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    (hP : Presents hG K) :
    Nonempty (((Set.range (realizeInSphere hG))ᶜ : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) ≃ₜ
      ((Set.range (K : Circle → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))ᶜ :
        Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))) := by
  obtain ⟨e, he⟩ := hP
  have hcompl : e '' (Set.range (realizeInSphere hG))ᶜ =
      (Set.range (K : Circle → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))ᶜ := by
    rw [e.image_compl, he]
  exact ⟨(e.image _).trans (Homeomorph.setCongr hcompl)⟩

private theorem range_realizeInEuclidean_swapMarkings_subset :
    Set.range (realizeInEuclidean (G.isKnot_swapMarkings.mpr hG)) ⊆
      Set.range (realizeInEuclidean hG) := by
  let hGs : G.swapMarkings.IsKnot := G.isKnot_swapMarkings.mpr hG
  rw [range_realizeInEuclidean, range_realizeInEuclidean]
  intro x hx
  change x ∈ (realizeRawPolygon hGs).boundary ℝ at hx
  change x ∈ (realizeRawPolygon hG).boundary ℝ
  rw [Polygon.boundary, Set.mem_iUnion] at hx ⊢
  obtain ⟨k, hk⟩ := hx
  let s : Fin n := ⟨k.val / 3, Nat.div_lt_of_lt_mul (by omega)⟩
  let t : Fin n := (finRotate n).symm ((hG.traversal (startCol hG)).symm (cycleCol hGs s))
  let t₀ : Fin n := (finRotate n).symm t
  have ht_next : cycleCol hG (finRotate n t) = cycleCol hGs s := by
    simp only [t, cycleCol, Equiv.apply_symm_apply]
  have ht_cur : cycleCol hGs (finRotate n s) = cycleCol hG t := by
    rw [cycleCol_finRotate hGs, G.componentPerm_swapMarkings, ← ht_next, cycleCol_finRotate hG,
      Equiv.Perm.inv_def, Equiv.symm_apply_apply]
  have ht₀ : finRotate n t₀ = t := (finRotate n).apply_symm_apply t
  have hX_next : G.X (cycleCol hG (finRotate n t)) = G.O (cycleCol hG t) := by
    rw [cycleCol_finRotate hG, G.X_componentPerm_apply]
  have hX_cur : G.X (cycleCol hG t) = G.O (cycleCol hG t₀) := by
    rw [← ht₀, cycleCol_finRotate hG, G.X_componentPerm_apply]
  have hv0 : realizeVertex hGs ⟨3 * s.val, by omega⟩ =
      realizeVertex hG ⟨3 * t.val + 1, by omega⟩ := by
    rw [realizeVertex_zero hGs, realizeVertex_one hG, GridDiagram.swapMarkings_O,
      ← ht_next, hX_next]
  have hv1 : realizeVertex hGs ⟨3 * s.val + 1, by omega⟩ =
      realizeVertex hG ⟨3 * t.val, by omega⟩ := by
    rw [realizeVertex_one hGs, realizeVertex_zero hG, GridDiagram.swapMarkings_O,
      ht_cur, ← ht_next, hX_next]
  have hv2 : realizeVertex hGs ⟨3 * s.val + 2, by omega⟩ =
      realizeVertex hG ⟨3 * t₀.val + 2, by omega⟩ := by
    rw [realizeVertex_two hGs, realizeVertex_two hG, GridDiagram.swapMarkings_O,
      ht_cur, ← ht_next, hX_next, hX_cur, ht₀, add_comm]
  have hv3 : realizeVertex hGs ⟨3 * (finRotate n s).val, by omega⟩ =
      realizeVertex hG ⟨3 * t₀.val + 1, by omega⟩ := by
    rw [realizeVertex_zero hGs, realizeVertex_one hG, GridDiagram.swapMarkings_O,
      ht_cur, hX_cur, ht₀]
  have hmod : k.val % 3 = 0 ∨ k.val % 3 = 1 ∨ k.val % 3 = 2 := by omega
  rcases hmod with h0 | h1 | h2
  · have hk' : k = ⟨3 * s.val, by omega⟩ := Fin.ext (by dsimp [s]; omega)
    rw [hk', Polygon.edgeSet] at hk
    refine ⟨⟨3 * t.val, by omega⟩, ?_⟩
    rw [Polygon.edgeSet]
    change x ∈ affineSegment ℝ (realizeVertex hGs ⟨3 * s.val, by omega⟩)
      (realizeVertex hGs (finRotate (3 * n) ⟨3 * s.val, by omega⟩)) at hk
    change x ∈ affineSegment ℝ (realizeVertex hG ⟨3 * t.val, by omega⟩)
      (realizeVertex hG (finRotate (3 * n) ⟨3 * t.val, by omega⟩))
    rwa [finRotate_three_mul_zero, hv0, hv1, affineSegment_comm,
      ← finRotate_three_mul_zero t] at hk
  · have hk' : k = ⟨3 * s.val + 1, by omega⟩ := Fin.ext (by dsimp [s]; omega)
    rw [hk', Polygon.edgeSet] at hk
    refine ⟨⟨3 * t₀.val + 2, by omega⟩, ?_⟩
    rw [Polygon.edgeSet]
    change x ∈ affineSegment ℝ (realizeVertex hGs ⟨3 * s.val + 1, by omega⟩)
      (realizeVertex hGs (finRotate (3 * n) ⟨3 * s.val + 1, by omega⟩)) at hk
    change x ∈ affineSegment ℝ (realizeVertex hG ⟨3 * t₀.val + 2, by omega⟩)
      (realizeVertex hG (finRotate (3 * n) ⟨3 * t₀.val + 2, by omega⟩))
    rw [finRotate_three_mul_one, hv1, hv2, affineSegment_comm] at hk
    rw [finRotate_three_mul_two]
    simpa only [ht₀] using hk
  · have hk' : k = ⟨3 * s.val + 2, by omega⟩ := Fin.ext (by dsimp [s]; omega)
    rw [hk', Polygon.edgeSet] at hk
    refine ⟨⟨3 * t₀.val + 1, by omega⟩, ?_⟩
    rw [Polygon.edgeSet]
    change x ∈ affineSegment ℝ (realizeVertex hGs ⟨3 * s.val + 2, by omega⟩)
      (realizeVertex hGs (finRotate (3 * n) ⟨3 * s.val + 2, by omega⟩)) at hk
    change x ∈ affineSegment ℝ (realizeVertex hG ⟨3 * t₀.val + 1, by omega⟩)
      (realizeVertex hG (finRotate (3 * n) ⟨3 * t₀.val + 1, by omega⟩))
    rwa [finRotate_three_mul_two, hv2, hv3, affineSegment_comm,
      ← finRotate_three_mul_one t₀] at hk

/-- Swapping the `O`- and `X`-markings reverses the traversal of the knot cycle while tracing the
exact same polygonal image in `ℝ³`. -/
theorem range_realizeInEuclidean_swapMarkings :
    Set.range (realizeInEuclidean (G.isKnot_swapMarkings.mpr hG)) =
      Set.range (realizeInEuclidean hG) :=
  Set.Subset.antisymm (range_realizeInEuclidean_swapMarkings_subset hG)
    (range_realizeInEuclidean_swapMarkings_subset (G.isKnot_swapMarkings.mpr hG))

/-- Swapping the `O`- and `X`-markings leaves the spatial image in `S³` unchanged. -/
theorem range_realizeInSphere_swapMarkings :
    Set.range (realizeInSphere (G.isKnot_swapMarkings.mpr hG)) =
      Set.range (realizeInSphere hG) := by
  rw [range_realizeInSphere, range_realizeInSphere, range_realizeInEuclidean_swapMarkings hG]

/-- A knot grid diagram and its marking swap present the exact same smooth knots in `S³`. -/
theorem presents_swapMarkings_iff
    {K : SmoothCircleEmbedding (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)} :
    Presents (G.isKnot_swapMarkings.mpr hG) K ↔ Presents hG K := by
  simp only [presents_iff, range_realizeInSphere_swapMarkings hG]

variable {hG} in
/-- If a knot grid diagram `G` presents `K`, then so does its marking swap `G.swapMarkings`. -/
theorem Presents.swapMarkings
    {K : SmoothCircleEmbedding (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    (hP : Presents hG K) :
    Presents (G.isKnot_swapMarkings.mpr hG) K :=
  (presents_swapMarkings_iff hG).mpr hP

end Realize

end GridDiagram.IsKnot

/-! ### Base-case (under standard Lean axioms) witness: `GridDiagram.twoByTwo` presents
`TauCeti.unknot` -/

section TwoByTwoUnknot

private lemma twoByTwo_cycleCol_zero :
    GridDiagram.IsKnot.cycleCol GridDiagram.twoByTwo.isKnot_of_two 0 = 0 := by
  simp [GridDiagram.IsKnot.cycleCol, GridDiagram.IsKnot.startCol]

private lemma twoByTwo_cycleCol_one :
    GridDiagram.IsKnot.cycleCol GridDiagram.twoByTwo.isKnot_of_two 1 = 1 := by
  simp [GridDiagram.IsKnot.cycleCol, GridDiagram.IsKnot.startCol, GridDiagram.componentPerm_apply]

private lemma twoByTwo_realizeInEuclidean_range :
    Set.range (GridDiagram.IsKnot.realizeInEuclidean GridDiagram.twoByTwo.isKnot_of_two) =
      {p : EuclideanSpace ℝ (Fin 3) |
        p 2 = 1 - |2 * p 1 - 1| ∧
        ((p 0 ∈ Icc (0 : ℝ) 1 ∧ (p 1 = 0 ∨ p 1 = 1)) ∨
         (p 1 ∈ Icc (0 : ℝ) 1 ∧ (p 0 = 0 ∨ p 0 = 1)))} := by
  let h2 := GridDiagram.twoByTwo.isKnot_of_two
  rw [GridDiagram.IsKnot.range_realizeInEuclidean]
  have hc0 : GridDiagram.IsKnot.cycleCol h2 0 = 0 := twoByTwo_cycleCol_zero
  have hc1 : GridDiagram.IsKnot.cycleCol h2 1 = 1 := twoByTwo_cycleCol_one
  have hr0 : finRotate 2 (0 : Fin 2) = 1 := by decide
  have hr1 : finRotate 2 (1 : Fin 2) = 0 := by decide
  have hv0 : GridDiagram.IsKnot.realizeVertex h2 0 = !₂[0, 0, 0] := by
    simpa [hc0] using GridDiagram.IsKnot.realizeVertex_zero h2 0
  have hv1 : GridDiagram.IsKnot.realizeVertex h2 1 = !₂[1, 0, 0] := by
    simpa [hc0, hr0, hc1] using GridDiagram.IsKnot.realizeVertex_one h2 0
  have hv2 : GridDiagram.IsKnot.realizeVertex h2 2 = !₂[1, 1 / 2, 1] := by
    simpa [hc0, hr0, hc1] using GridDiagram.IsKnot.realizeVertex_two h2 0
  have hv3 : GridDiagram.IsKnot.realizeVertex h2 3 = !₂[1, 1, 0] := by
    simpa [hc1] using GridDiagram.IsKnot.realizeVertex_zero h2 1
  have hv4 : GridDiagram.IsKnot.realizeVertex h2 4 = !₂[0, 1, 0] := by
    simpa [hc1, hr1, hc0] using GridDiagram.IsKnot.realizeVertex_one h2 1
  have hv5 : GridDiagram.IsKnot.realizeVertex h2 5 = !₂[0, 1 / 2, 1] := by
    simpa [hc1, hr1, hc0] using GridDiagram.IsKnot.realizeVertex_two h2 1
  ext p
  change p ∈ (GridDiagram.IsKnot.realizeRawPolygon h2).boundary ℝ ↔ _
  rw [Polygon.mem_boundary_iff]
  constructor
  · rintro ⟨i, s, hs, rfl⟩
    have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by fin_cases i <;> simp
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl
    · change AffineMap.lineMap (GridDiagram.IsKnot.realizeVertex h2 0)
        (GridDiagram.IsKnot.realizeVertex h2 (finRotate 6 0)) s ∈ _
      rw [show finRotate 6 0 = 1 by decide, hv0, hv1]
      simp [AffineMap.lineMap_apply_module, hs.1, hs.2]
    · change AffineMap.lineMap (GridDiagram.IsKnot.realizeVertex h2 1)
        (GridDiagram.IsKnot.realizeVertex h2 (finRotate 6 1)) s ∈ _
      rw [show finRotate 6 1 = 2 by decide, hv1, hv2]
      refine ⟨?_, Or.inr ⟨⟨by simp [AffineMap.lineMap_apply_module]; linarith [hs.1],
        by simp [AffineMap.lineMap_apply_module]; linarith [hs.2]⟩,
        Or.inr (by simp [AffineMap.lineMap_apply_module])⟩⟩
      suffices s = 1 - |2 * (s * 2⁻¹) - 1| by simpa [AffineMap.lineMap_apply_module] using this
      rw [show 2 * (s * 2⁻¹) - 1 = s - 1 by ring, abs_of_nonpos (by linarith [hs.2])]; ring
    · change AffineMap.lineMap (GridDiagram.IsKnot.realizeVertex h2 2)
        (GridDiagram.IsKnot.realizeVertex h2 (finRotate 6 2)) s ∈ _
      rw [show finRotate 6 2 = 3 by decide, hv2, hv3]
      refine ⟨?_, Or.inr ⟨⟨by simp [AffineMap.lineMap_apply_module]; linarith [hs.1],
        by simp [AffineMap.lineMap_apply_module]; linarith [hs.2]⟩,
        Or.inr (by simp [AffineMap.lineMap_apply_module])⟩⟩
      suffices 1 - s = 1 - |2 * ((1 - s) * 2⁻¹ + s) - 1| by
        simpa [AffineMap.lineMap_apply_module] using this
      rw [show 2 * ((1 - s) * 2⁻¹ + s) - 1 = s by ring, abs_of_nonneg hs.1]
    · change AffineMap.lineMap (GridDiagram.IsKnot.realizeVertex h2 3)
        (GridDiagram.IsKnot.realizeVertex h2 (finRotate 6 3)) s ∈ _
      rw [show finRotate 6 3 = 4 by decide, hv3, hv4]
      simp [AffineMap.lineMap_apply_module, hs.1, hs.2]; norm_num
    · change AffineMap.lineMap (GridDiagram.IsKnot.realizeVertex h2 4)
        (GridDiagram.IsKnot.realizeVertex h2 (finRotate 6 4)) s ∈ _
      rw [show finRotate 6 4 = 5 by decide, hv4, hv5]
      refine ⟨?_, Or.inr ⟨⟨by simp [AffineMap.lineMap_apply_module]; linarith [hs.2],
        by simp [AffineMap.lineMap_apply_module]; linarith [hs.1]⟩,
        Or.inl (by simp [AffineMap.lineMap_apply_module])⟩⟩
      suffices s = 1 - |2 * (1 - s + s * 2⁻¹) - 1| by
        simpa [AffineMap.lineMap_apply_module] using this
      rw [show 2 * (1 - s + s * 2⁻¹) - 1 = 1 - s by ring, abs_of_nonneg (by linarith [hs.2])]; ring
    · change AffineMap.lineMap (GridDiagram.IsKnot.realizeVertex h2 5)
        (GridDiagram.IsKnot.realizeVertex h2 (finRotate 6 5)) s ∈ _
      rw [show finRotate 6 5 = 0 by decide, hv5, hv0]
      refine ⟨?_, Or.inr ⟨⟨by simp [AffineMap.lineMap_apply_module]; linarith [hs.2],
        by simp [AffineMap.lineMap_apply_module]; linarith [hs.1]⟩,
        Or.inl (by simp [AffineMap.lineMap_apply_module])⟩⟩
      suffices 1 - s = 1 - |2 * ((1 - s) * 2⁻¹) - 1| by
        simpa [AffineMap.lineMap_apply_module] using this
      rw [show 2 * ((1 - s) * 2⁻¹) - 1 = -s by ring, abs_of_nonpos (by linarith [hs.1])]; ring
  · rintro ⟨hz, ⟨hx, hy0 | hy1⟩ | ⟨hy, hx0 | hx1⟩⟩
    · refine ⟨0, p 0, hx, ?_⟩
      change AffineMap.lineMap (GridDiagram.IsKnot.realizeVertex h2 0)
        (GridDiagram.IsKnot.realizeVertex h2 (finRotate 6 0)) (p 0) = p
      rw [show finRotate 6 0 = 1 by decide, hv0, hv1]
      ext idx; fin_cases idx <;> simp [AffineMap.lineMap_apply_module, hy0, hz]
    · refine ⟨3, 1 - p 0, ⟨by linarith [hx.2], by linarith [hx.1]⟩, ?_⟩
      change AffineMap.lineMap (GridDiagram.IsKnot.realizeVertex h2 3)
        (GridDiagram.IsKnot.realizeVertex h2 (finRotate 6 3)) (1 - p 0) = p
      rw [show finRotate 6 3 = 4 by decide, hv3, hv4]
      ext idx; fin_cases idx <;> simp [AffineMap.lineMap_apply_module, hy1, hz]; norm_num
    · rcases le_total (p 1) (1 / 2 : ℝ) with hyle | hyge
      · refine ⟨5, 1 - 2 * p 1, ⟨by linarith, by linarith [hy.1]⟩, ?_⟩
        change AffineMap.lineMap (GridDiagram.IsKnot.realizeVertex h2 5)
          (GridDiagram.IsKnot.realizeVertex h2 (finRotate 6 5)) _ = p
        rw [show finRotate 6 5 = 0 by decide, hv5, hv0]
        have habs : |2 * p 1 - 1| = 1 - 2 * p 1 := by rw [abs_of_nonpos (by linarith)]; ring
        ext idx; fin_cases idx <;> simp [AffineMap.lineMap_apply_module, hx0, hz, habs]; ring
      · refine ⟨4, 2 - 2 * p 1, ⟨by linarith [hy.2], by linarith⟩, ?_⟩
        change AffineMap.lineMap (GridDiagram.IsKnot.realizeVertex h2 4)
          (GridDiagram.IsKnot.realizeVertex h2 (finRotate 6 4)) _ = p
        rw [show finRotate 6 4 = 5 by decide, hv4, hv5]
        have habs : |2 * p 1 - 1| = 2 * p 1 - 1 := abs_of_nonneg (by linarith)
        ext idx; fin_cases idx <;> simp [AffineMap.lineMap_apply_module, hx0, hz, habs] <;> ring
    · rcases le_total (p 1) (1 / 2 : ℝ) with hyle | hyge
      · refine ⟨1, 2 * p 1, ⟨by linarith [hy.1], by linarith⟩, ?_⟩
        change AffineMap.lineMap (GridDiagram.IsKnot.realizeVertex h2 1)
          (GridDiagram.IsKnot.realizeVertex h2 (finRotate 6 1)) _ = p
        rw [show finRotate 6 1 = 2 by decide, hv1, hv2]
        have habs : |2 * p 1 - 1| = 1 - 2 * p 1 := by rw [abs_of_nonpos (by linarith)]; ring
        ext idx; fin_cases idx <;> simp [AffineMap.lineMap_apply_module, hx1, hz, habs]; ring
      · refine ⟨2, 2 * p 1 - 1, ⟨by linarith, by linarith [hy.2]⟩, ?_⟩
        change AffineMap.lineMap (GridDiagram.IsKnot.realizeVertex h2 2)
          (GridDiagram.IsKnot.realizeVertex h2 (finRotate 6 2)) _ = p
        rw [show finRotate 6 2 = 3 by decide, hv2, hv3]
        have habs : |2 * p 1 - 1| = 2 * p 1 - 1 := abs_of_nonneg (by linarith)
        ext idx; fin_cases idx <;> simp [AffineMap.lineMap_apply_module, hx1, hz, habs]; ring

/-- Flattening and rescaling homeomorphism of `ℝ³`: sends `(x, y, z)` to
`(4x - 2, 4y - 2, z - (1 - |2y - 1|))`, mapping the `twoByTwo` tent polygon onto the `ℓ∞`-square
`max |u| |v| = 2` in `z = 0`. -/
private noncomputable def twoByTwoFlattenHomeomorph :
    EuclideanSpace ℝ (Fin 3) ≃ₜ EuclideanSpace ℝ (Fin 3) where
  toFun p := WithLp.toLp 2 ![4 * p 0 - 2, 4 * p 1 - 2, p 2 - (1 - |2 * p 1 - 1|)]
  invFun q := WithLp.toLp 2
    ![(q 0 + 2) / 4, (q 1 + 2) / 4, q 2 + (1 - |2 * ((q 1 + 2) / 4) - 1|)]
  left_inv p := by ext i; fin_cases i <;> simp
  right_inv q := by ext i; fin_cases i <;> simp <;> ring
  continuous_toFun := (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ by
    have c (j : Fin 3) : Continuous (fun p : EuclideanSpace ℝ (Fin 3) ↦ p j) :=
      (EuclideanSpace.proj j).continuous
    fin_cases i
    · exact (continuous_const.mul (c 0)).sub continuous_const
    · exact (continuous_const.mul (c 1)).sub continuous_const
    · exact (c 2).sub
        (continuous_const.sub (((continuous_const.mul (c 1)).sub continuous_const).abs)))
  continuous_invFun := (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ by
    have c (j : Fin 3) : Continuous (fun p : EuclideanSpace ℝ (Fin 3) ↦ p j) :=
      (EuclideanSpace.proj j).continuous
    fin_cases i
    · exact ((c 0).add continuous_const).div_const 4
    · exact ((c 1).add continuous_const).div_const 4
    · exact (c 2).add (continuous_const.sub
        (((continuous_const.mul (((c 1).add continuous_const).div_const 4)).sub
          continuous_const).abs)))

/-- Coordinate splitting `ℝ³ ≃ₜ ℝ² × ℝ`. -/
private noncomputable def euclideanThreeEquivTwoProd :
    EuclideanSpace ℝ (Fin 3) ≃ₜ EuclideanSpace ℝ (Fin 2) × ℝ where
  toFun p := (WithLp.toLp 2 ![p 0, p 1], p 2)
  invFun q := WithLp.toLp 2 ![q.1 0, q.1 1, q.2]
  left_inv p := by ext i; fin_cases i <;> rfl
  right_inv q := Prod.ext (by ext i; fin_cases i <;> rfl) rfl
  continuous_toFun := ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ by
    fin_cases i
    · exact (EuclideanSpace.proj (0 : Fin 3)).continuous
    · exact (EuclideanSpace.proj (1 : Fin 3)).continuous)).prodMk
      (EuclideanSpace.proj (2 : Fin 3)).continuous
  continuous_invFun := (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ by
    fin_cases i
    · exact (EuclideanSpace.proj (0 : Fin 2)).continuous.comp continuous_fst
    · exact (EuclideanSpace.proj (1 : Fin 2)).continuous.comp continuous_fst
    · exact continuous_snd)

/-- **Base-case (under standard Lean axioms) grid presentation witness**: the standard `2 × 2` grid
diagram `TauCeti.GridDiagram.twoByTwo` presents `TauCeti.unknot` in `S³`. -/
theorem presents_unknot_twoByTwo :
    GridDiagram.IsKnot.Presents GridDiagram.twoByTwo.isKnot_of_two unknot := by
  let L : EuclideanSpace ℝ (Fin 2) → (Fin 2 → ℝ) := WithLp.ofLp
  obtain ⟨σ, -, -, hσnorm⟩ := (PiLp.continuous_ofLp 2 (fun _ : Fin 2 ↦ ℝ)).exists_homeomorph_norm_eq
    (fun v hv h0 ↦ hv (by ext i; exact congrFun h0 i)) (fun _ _ _ ↦ rfl)
  let ψ₂ : EuclideanSpace ℝ (Fin 3) ≃ₜ EuclideanSpace ℝ (Fin 3) :=
    euclideanThreeEquivTwoProd.trans
      ((σ.prodCongr (Homeomorph.refl ℝ)).trans euclideanThreeEquivTwoProd.symm)
  let φ : EuclideanSpace ℝ (Fin 3) ≃ₜ EuclideanSpace ℝ (Fin 3) :=
    twoByTwoFlattenHomeomorph.trans ψ₂
  refine ⟨extendHomeomorphToSphere φ, ?_⟩
  rw [GridDiagram.IsKnot.range_realizeInSphere, ← Set.image_comp,
    show extendHomeomorphToSphere φ ∘ stereographicInvThree = stereographicInvThree ∘ φ from
      funext (extendHomeomorphToSphere_stereographicInvThree φ),
    Set.image_comp, ← image_stereographicInvThree_circle_radius_two]
  congr 1
  rw [twoByTwo_realizeInEuclidean_range]
  have hflat : twoByTwoFlattenHomeomorph ''
      {p : EuclideanSpace ℝ (Fin 3) |
        p 2 = 1 - |2 * p 1 - 1| ∧
        ((p 0 ∈ Icc (0 : ℝ) 1 ∧ (p 1 = 0 ∨ p 1 = 1)) ∨
         (p 1 ∈ Icc (0 : ℝ) 1 ∧ (p 0 = 0 ∨ p 0 = 1)))} =
      {q : EuclideanSpace ℝ (Fin 3) | max |q 0| |q 1| = 2 ∧ q 2 = 0} := by
    rw [twoByTwoFlattenHomeomorph.image_eq_preimage_symm]
    have hsymm_flat (q : EuclideanSpace ℝ (Fin 3)) :
        twoByTwoFlattenHomeomorph.symm q = WithLp.toLp 2
          ![(q 0 + 2) / 4, (q 1 + 2) / 4, q 2 + (1 - |2 * ((q 1 + 2) / 4) - 1|)] := rfl
    have hmax_of : ∀ a b : ℝ, |a| ≤ 2 → |b| = 2 → max |a| |b| = 2 :=
      fun _ _ ha hb ↦ by rw [hb, max_eq_right ha]
    ext q
    simp only [mem_preimage, mem_ofPred_eq, hsymm_flat, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, mem_Icc]
    constructor
    · rintro ⟨hz, ⟨⟨h0l, h0u⟩, hy0 | hy1⟩ | ⟨⟨h1l, h1u⟩, hx0 | hx1⟩⟩
      · exact ⟨hmax_of _ _ (abs_le.mpr ⟨by linarith, by linarith⟩)
          (by rw [show q 1 = -2 by linarith]; norm_num), by linarith⟩
      · exact ⟨hmax_of _ _ (abs_le.mpr ⟨by linarith, by linarith⟩)
          (by rw [show q 1 = 2 by linarith]; norm_num), by linarith⟩
      · refine ⟨?_, by linarith⟩
        rw [max_comm]
        exact hmax_of _ _ (abs_le.mpr ⟨by linarith, by linarith⟩)
          (by rw [show q 0 = -2 by linarith]; norm_num)
      · refine ⟨?_, by linarith⟩
        rw [max_comm]
        exact hmax_of _ _ (abs_le.mpr ⟨by linarith, by linarith⟩)
          (by rw [show q 0 = 2 by linarith]; norm_num)
    · rintro ⟨hmax, hq2⟩
      refine ⟨by linarith, ?_⟩
      have h0le := abs_le.mp ((le_max_left |q 0| |q 1|).trans_eq hmax)
      have h1le := abs_le.mp ((le_max_right |q 0| |q 1|).trans_eq hmax)
      rcases max_choice |q 0| |q 1| with h | h
      · rcases eq_or_eq_neg_of_abs_eq (h.symm.trans hmax) with hpos | hneg
        · exact Or.inr ⟨⟨by linarith [h1le.1], by linarith [h1le.2]⟩, Or.inr (by linarith)⟩
        · exact Or.inr ⟨⟨by linarith [h1le.1], by linarith [h1le.2]⟩, Or.inl (by linarith)⟩
      · rcases eq_or_eq_neg_of_abs_eq (h.symm.trans hmax) with hpos | hneg
        · exact Or.inl ⟨⟨by linarith [h0le.1], by linarith [h0le.2]⟩, Or.inr (by linarith)⟩
        · exact Or.inl ⟨⟨by linarith [h0le.1], by linarith [h0le.2]⟩, Or.inl (by linarith)⟩
  rw [show ⇑φ = ⇑ψ₂ ∘ ⇑twoByTwoFlattenHomeomorph from rfl, Set.image_comp, hflat,
    ψ₂.image_eq_preimage_symm]
  ext p
  have hnorm_iff (v : EuclideanSpace ℝ (Fin 2)) : max |v 0| |v 1| = 2 ↔ ‖L v‖ = 2 := by
    rw [Pi.norm_def, Fin.univ_succ, Finset.sup_cons]
    simp [L, Real.norm_eq_abs, NNReal.coe_max]
  have hv_norm (w : EuclideanSpace ℝ (Fin 2)) : ‖w‖ = 2 ↔ w 0 ^ 2 + w 1 ^ 2 = 4 := by
    have hsq : ‖w‖ ^ 2 = w 0 ^ 2 + w 1 ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
    exact ⟨fun hw ↦ by nlinarith, fun h ↦ by nlinarith [norm_nonneg w]⟩
  let w : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![p 0, p 1]
  have hsymm : ψ₂.symm p = WithLp.toLp 2 ![(σ.symm w) 0, (σ.symm w) 1, p 2] := rfl
  simp only [mem_preimage, mem_ofPred_eq, hsymm, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  rw [hnorm_iff (σ.symm w), ← hσnorm (σ.symm w), σ.apply_symm_apply, hv_norm w]
  rfl

end TwoByTwoUnknot

end PaperLib.KnotTheory.FloerHomology
