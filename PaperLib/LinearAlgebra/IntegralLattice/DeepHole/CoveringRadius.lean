/-
Copyright (c) 2026 PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PaperLib contributors
-/
module

public import PaperLib.LinearAlgebra.IntegralLattice.DualScaling
public import PaperLib.LinearAlgebra.IntegralLattice.LeechDeepHole
public import TauCeti.LinearAlgebra.IntegralLattice.Rank24.Niemeier

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Module.FiniteDimension
import PaperLib.LinearAlgebra.IntegralLattice.DeepHole.AlcoveRigidity
import PaperLib.LinearAlgebra.IntegralLattice.DeepHole.CoarseCovering
import PaperLib.LinearAlgebra.IntegralLattice.DeepHole.NiemeierAlcove
import TauCeti.LinearAlgebra.Matrix.PosDef.Basic
import TauCeti.RepresentationTheory.Quiver.FiniteRepType.AffineSubgraph

/-!
# Covering Radius of the Leech Lattice and Convexity of Deep Holes

This module proves that the covering radius of the Leech lattice `TauCeti.leechLattice` is
`√2` (squared covering radius `2`), establishes Part 1 of the Conway–Parker–Sloane deep-hole
classification (every deep hole is equivalent modulo `Λ ⋊ O(Λ)` to a norm-`2` deep hole), and
proves that every norm-`2` deep hole lies in the strict positive rational convex hull of its nearest
lattice vectors.

## Proof architecture

1. **Induced affine subgraph extraction** (`exists_induced_affineDynkinType_of_not_posDef`):
   if a finite simple graph `G` has a non-positive-definite graph Cartan matrix `2I - A` over `ℝ`,
   then `G` contains an **induced** copy of a valid graphical affine simply-laced Dynkin diagram
   (`Ãₙ` for `n ≥ 2`, `D̃ₙ` for `n ≥ 4`, `Ẽ₆`, `Ẽ₇`, or `Ẽ₈`). In the acyclic case any connected
   copy in a tree is automatically induced; in the cyclic case a cycle of minimal length has no
   chords and hence embeds as an induced `Ãₙ`.
2. **Real Voronoi cell compactness and global maximizer**:
   Using `leechLattice_coarse_covering` (covering radius squared `≤ 11 / 5`) and the integrality
   of `2 x` for `x ∈ Λ`, the squared distance `distSq v = min_{x ∈ Λ} ‖x - v‖²` is continuous,
   `Λ`-periodic, bounded above by `11 / 5`, and attains a global maximum `R ≥ 2` on the compact
   closed ball `{v | ‖v‖² ≤ 11 / 5}`. By the geometric Hahn–Banach separation theorem, any global
   maximizer `v_*` lies in the real convex hull of its finite nearest-vector set `S(v_*)`.
3. **Unified center-rigidity reduction (`center_eq_of_convexHull_nearest`)**:
   At any point `v_* ∈ ℝ²⁴` with `2 ≤ R ≤ 11 / 5` and `v_* ∈ convexHull ℝ (toReal '' S(v_*))`,
   pairwise squared distances `‖x - y‖²` for distinct `x, y ∈ S(v_*)` lie in `{4, 6, 8}`.
   - If some pair has `‖x - y‖² = 8`, the midpoint `p = (x + y)/2 ∈ ℚ²⁴` has `R = 2 + ‖p - v_*‖²`
     and `‖x - p‖² = ‖y - p‖² = 2`.
   - Otherwise `‖x - y‖² ∈ {4, 6}` for all distinct pairs in `S(v_*)`; the Gram matrix of
     `{x - v_*}` equals `(2I - A) + (R - 2) 11ᵀ`, so `2I - A` is not positive definite, yielding
     an induced affine diagram `t` whose mark-weighted barycenter `p = ∑ m_i x_i ∈ ℚ²⁴` again
     satisfies `‖x_i - p‖² = 2` and `R = 2 + ‖p - v_*‖²`.
   Applying `alcoveRigidity_of_convexRelation` at the shifted norm-`2` hole `w = p - x₀` produces
   the full nearest-vector star `S(p)` whose differences `S(p) - p` positively sum to `0` and span
   `ℚ²⁴`. The inequality `R ≤ ‖z - v_*‖² = R + 2 ⟨z - p, p - v_*⟩` for all `z ∈ S(p)` forces
   `p = v_*` and `R = 2`.

## Main results

* `PaperLib.LinearAlgebra.IntegralLattice.DeepHole.leechLattice_coveringRadius_le_two`:
  every `v : Fin 24 → ℚ` lies within squared distance `2` of some `x ∈ leechLattice.carrier`.
* `PaperLib.LinearAlgebra.IntegralLattice.DeepHole.leechDeepHole_exists_norm_two_equivalent`:
  every Leech deep hole is equivalent modulo `Λ ⋊ O(Λ)` to a norm-`2` deep hole.
* `exists_convexRelation_of_isLeechDeepHole_norm_two`:
  every norm-`2` Leech deep hole admits a strictly positive rational convex combination of nearest
  lattice vectors summing to `0`.
* `PaperLib.LinearAlgebra.IntegralLattice.DeepHole.exists_rootfulNiemeierType_vectorNeighbor`:
  every norm-`2` vector `w` has a Kneser vector neighbor isometric to `r.lattice` for some
  `r : RootfulNiemeierType`.

## References

* J. H. Conway, R. A. Parker, and N. J. A. Sloane, *The covering radius of the Leech lattice*,
  Proc. R. Soc. Lond. A 380 (1982), 261–290, doi:10.1098/rspa.1982.0042.
* R. E. Borcherds, *The Leech lattice and other lattices*, Ph.D. thesis, Cambridge, 1984;
  published exposition in J. H. Conway and N. J. A. Sloane, *Sphere Packings, Lattices and
  Groups*, 3rd ed., Springer, 1999, Ch. 23–25, doi:10.1007/978-1-4757-6568-7.
-/

public section

namespace PaperLib.LinearAlgebra.IntegralLattice.DeepHole

open TauCeti IntegralLattice Matrix SimpleGraph

/-! ## Section 1: Induced affine subgraph extraction -/

/-- Any copy of a connected graph inside an acyclic graph is automatically an induced embedding. -/
private def embeddingOfCopyOfIsAcyclic {W V : Type*} {H : SimpleGraph W} {G : SimpleGraph V}
    (hH : H.Connected) (hG : G.IsAcyclic) (f : H.Copy G) : H ↪g G where
  toEmbedding := f.toEmbedding
  map_rel_iff' := by
    intro u v
    constructor
    · intro hadj
      obtain ⟨p, hp⟩ := hH.exists_isPath u v
      let q : G.Path (f u) (f v) :=
        ⟨Walk.cons hadj Walk.nil, Walk.IsPath.cons Walk.IsPath.nil (by
          simp only [Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false]
          exact hadj.ne)⟩
      let pf : G.Path (f u) (f v) :=
        ⟨p.map f.toHom, by
          rw [Walk.isPath_def, Walk.support_map]
          exact hp.support_nodup.map f.injective⟩
      have heq : pf = q := (isAcyclic_iff_subsingleton_path.mp hG (f u) (f v)).elim pf q
      have hlen : p.length = 1 := by
        have h1 : (p.map f.toHom).length = (Walk.cons hadj Walk.nil).length :=
          congrArg (fun x : G.Path (f u) (f v) ↦ x.1.length) heq
        rw [Walk.length_map] at h1
        exact h1
      cases hw : p with
      | nil => simp [hw] at hlen
      | cons h1 w' =>
        cases w' with
        | nil => exact h1
        | cons h2 w'' => simp [hw] at hlen
    · exact fun hadj ↦ f.toHom.map_rel hadj

/-- A finite graph with a cycle contains an **induced** cycle `Ãₙ` (`n ≥ 2`), obtained by taking a
cycle of minimum length. -/
private theorem exists_induced_cycle_of_not_isAcyclic {V : Type*} {G : SimpleGraph V}
    (hnot : ¬ G.IsAcyclic) :
    ∃ (n : ℕ), 2 ≤ n ∧ Nonempty ((AffineDynkinType.A n).graph ↪g G) := by
  classical
  let P : ℕ → Prop := fun n ↦
    2 ≤ n ∧ ∃ f : Fin (n + 1) → V, Function.Injective f ∧ ∀ i : Fin (n + 1), G.Adj (f i) (f (i + 1))
  have hP : ∃ n, P n := by
    obtain ⟨n, hn, ⟨c⟩⟩ := exists_isContained_affineDynkinType_A_of_not_isAcyclic hnot
    refine ⟨n, hn, c, c.injective, fun i ↦ ?_⟩
    apply c.toHom.map_rel
    have h1n : ((1 : Fin (n + 1)) : ℕ) = 1 := by rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)]
    let i' : Fin (AffineDynkinType.A n).nodes := i
    let j' : Fin (AffineDynkinType.A n).nodes := (i + 1 : Fin (n + 1))
    change (AffineDynkinType.A n).graph.Adj i' j'
    rw [AffineDynkinType.graph_A_adj (by omega)]
    have hi : (i : ℕ) < n + 1 := i.isLt
    change (i : ℕ) + 1 = ((i + 1 : Fin (n + 1)) : ℕ) ∨
      ((i + 1 : Fin (n + 1)) : ℕ) + 1 = (i : ℕ) ∨
      ((i : ℕ) = 0 ∧ ((i + 1 : Fin (n + 1)) : ℕ) = n) ∨
      (((i + 1 : Fin (n + 1)) : ℕ) = 0 ∧ (i : ℕ) = n)
    by_cases hlast : (i : ℕ) = n
    · right; right; right
      refine ⟨?_, hlast⟩
      rw [Fin.val_add, hlast, h1n, Nat.mod_self]
    · left
      rw [Fin.val_add, h1n, Nat.mod_eq_of_lt (by omega)]
  let n := Nat.find hP
  obtain ⟨hn2, f, hf_inj, hf_adj⟩ := Nat.find_spec hP
  have hnmin : ∀ k < n, ¬ P k := fun k hk ↦ Nat.find_min hP hk
  have h1n : ((1 : Fin (n + 1)) : ℕ) = 1 := by rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)]
  refine ⟨n, hn2, ⟨⟨⟨f, hf_inj⟩, ?_⟩⟩⟩
  intro i0 j0
  let i : Fin (n + 1) := i0
  let j : Fin (n + 1) := j0
  change G.Adj (f i) (f j) ↔ (AffineDynkinType.A n).graph.Adj i0 j0
  rw [AffineDynkinType.graph_A_adj (by omega)]
  have hi : (i : ℕ) < n + 1 := i.isLt
  have hj : (j : ℕ) < n + 1 := j.isLt
  constructor
  · intro hadj
    by_contra hnotadj
    have hne : i ≠ j := fun h ↦ G.loopless.irrefl _ (h ▸ hadj)
    have hval_ne : (i : ℕ) ≠ (j : ℕ) := fun h ↦ hne (Fin.ext h)
    let d : Fin (n + 1) := j - i
    have hd_val : 2 ≤ (d : ℕ) ∧ (d : ℕ) ≤ n - 1 := by
      have hsub := Fin.val_sub j i
      push Not at hnotadj
      rcases hnotadj with ⟨h1, h2, h3, h4⟩
      have hd_eq : (d : ℕ) = ((n + 1 - (i : ℕ)) + (j : ℕ)) % (n + 1) := hsub
      by_cases hij : (i : ℕ) < (j : ℕ)
      · have hmod : ((n + 1 - (i : ℕ)) + (j : ℕ)) % (n + 1) = (j : ℕ) - (i : ℕ) := by
          have : (n + 1 - (i : ℕ)) + (j : ℕ) = (n + 1) + ((j : ℕ) - (i : ℕ)) := by omega
          rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
        rw [hmod] at hd_eq
        omega
      · have hmod : ((n + 1 - (i : ℕ)) + (j : ℕ)) % (n + 1) = n + 1 - (i : ℕ) + (j : ℕ) :=
          Nat.mod_eq_of_lt (by omega)
        rw [hmod] at hd_eq
        omega
    let m : ℕ := (d : ℕ)
    have hm2 : 2 ≤ m := hd_val.1
    have hmlt : m < n := by omega
    have h1m : ((1 : Fin (m + 1)) : ℕ) = 1 := by rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)]
    let g : Fin (m + 1) → Fin (n + 1) := fun k ↦ i + ⟨(k : ℕ), by omega⟩
    refine hnmin m hmlt ⟨hm2, fun k ↦ f (g k), ?_, ?_⟩
    · intro a b hab
      have h1 : g a = g b := hf_inj hab
      have h2 : (⟨(a : ℕ), by omega⟩ : Fin (n + 1)) = ⟨(b : ℕ), by omega⟩ := add_left_cancel h1
      exact Fin.ext (congrArg (fun x : Fin (n + 1) ↦ (x : ℕ)) h2)
    · intro k
      dsimp only
      have hk : (k : ℕ) < m + 1 := k.isLt
      by_cases hklast : (k : ℕ) = m
      · have hk1 : ((k + 1 : Fin (m + 1)) : ℕ) = 0 := by
          rw [Fin.val_add, hklast, h1m, Nat.mod_self]
        have hga : g k = j := by
          have hdm : (⟨(k : ℕ), by omega⟩ : Fin (n + 1)) = d := Fin.ext hklast
          dsimp only [g]; rw [hdm]; simp [d]
        have hgb : g (k + 1) = i := by
          have hz : (⟨((k + 1 : Fin (m + 1)) : ℕ), by omega⟩ : Fin (n + 1)) = 0 := Fin.ext hk1
          dsimp only [g]; rw [hz, add_zero]
        rw [hga, hgb]
        exact hadj.symm
      · have hk1 : ((k + 1 : Fin (m + 1)) : ℕ) = (k : ℕ) + 1 := by
          rw [Fin.val_add, h1m, Nat.mod_eq_of_lt (by omega)]
        have hstep : g (k + 1) = g k + 1 := by
          apply Fin.ext
          dsimp only [g]
          rw [Fin.val_add, hk1, Fin.val_add, Fin.val_add, h1n, Nat.mod_add_mod, add_assoc]
        rw [hstep]
        exact hf_adj (g k)
  · rintro (h | h | ⟨h1, h2⟩ | ⟨h1, h2⟩)
    · have hstep : j = i + 1 := by
        apply Fin.ext
        rw [Fin.val_add, h1n, Nat.mod_eq_of_lt (by omega)]
        omega
      rw [hstep]; exact hf_adj i
    · have hstep : i = j + 1 := by
        apply Fin.ext
        rw [Fin.val_add, h1n, Nat.mod_eq_of_lt (by omega)]
        omega
      rw [hstep]; exact (hf_adj j).symm
    · have hstep : i = j + 1 := by
        apply Fin.ext
        rw [Fin.val_add, h1n, h1, h2, Nat.mod_self]
      rw [hstep]; exact (hf_adj j).symm
    · have hstep : j = i + 1 := by
        apply Fin.ext
        rw [Fin.val_add, h1n, h1, h2, Nat.mod_self]
      rw [hstep]; exact hf_adj i

/-- A connected finite simple graph whose graph Cartan matrix over `ℝ` is not positive definite
contains an **induced** copy of a valid graphical affine simply-laced Dynkin diagram. -/
private theorem exists_induced_affineDynkinType_of_connected_not_posDef
    {V : Type*} [Finite V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : G.Connected) (hnot : ¬ (G.graphCartanMatrix ℝ).PosDef) :
    ∃ t : AffineDynkinType, t.Valid ∧ t.IsGraphical ∧ Nonempty (t.graph ↪g G) := by
  by_cases hac : G.IsAcyclic
  · have hnoD : ¬ ∃ t : DynkinType, t.Valid ∧ Nonempty (G ≃g diagramGraph t.cartanMatrix) := by
      rintro ⟨t, ht, hφ⟩
      have hq : (G.graphCartanMatrix ℚ).PosDef :=
        (posDef_graphCartanMatrix_iff hG).mpr
          ((exists_valid_isSimplyLaced_dynkinType_iso_iff G).mpr ⟨t, ht, hφ⟩)
      have hr : ((G.graphCartanMatrix ℚ).map (Rat.cast : ℚ → ℝ)).PosDef :=
        TauCeti.Matrix.posDef_map_ratCast_iff.mpr hq
      have hmap : (G.graphCartanMatrix ℚ).map (Rat.cast : ℚ → ℝ) = G.graphCartanMatrix ℝ :=
        G.graphCartanMatrix_map (Rat.castHom ℝ)
      exact hnot (hmap ▸ hr)
    obtain ⟨t, ht, hg, hcopy⟩ :=
      hG.exists_isContained_affineDynkinType_of_not_exists_dynkinType_iso hnoD
    obtain ⟨f⟩ := hcopy
    exact ⟨t, ht, hg, ⟨embeddingOfCopyOfIsAcyclic (AffineDynkinType.graph_connected ht) hac f⟩⟩
  · obtain ⟨n, hn, h⟩ := exists_induced_cycle_of_not_isAcyclic hac
    exact ⟨.A n, AffineDynkinType.valid_A.mpr (by omega),
      AffineDynkinType.isGraphical_A.mpr (by omega), h⟩

/-- Any finite simple graph whose graph Cartan matrix over `ℝ` is not positive definite contains an
**induced** copy of a valid graphical affine simply-laced Dynkin diagram. -/
private theorem exists_induced_affineDynkinType_of_not_posDef
    {V : Type*} [Finite V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hnot : ¬ (G.graphCartanMatrix ℝ).PosDef) :
    ∃ t : AffineDynkinType, t.Valid ∧ t.IsGraphical ∧ Nonempty (t.graph ↪g G) := by
  classical
  cases nonempty_fintype V
  have hex_comp : ∃ C : G.ConnectedComponent,
      ¬ ((G.induce C.supp).graphCartanMatrix ℝ).PosDef := by
    by_contra hall
    push Not at hall
    apply hnot
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨Matrix.isHermitian_iff_isSymm.mpr G.isSymm_graphCartanMatrix, fun x hx ↦ ?_⟩
    have hsplit : star x ⬝ᵥ G.graphCartanMatrix ℝ *ᵥ x =
        ∑ C : G.ConnectedComponent,
          star (fun v : C.supp ↦ x v.1) ⬝ᵥ
            (G.induce C.supp).graphCartanMatrix ℝ *ᵥ (fun v : C.supp ↦ x v.1) := by
      simp only [dotProduct, mulVec, star_trivial, Finset.mul_sum]
      rw [← Finset.sum_fiberwise_of_maps_to (g := G.connectedComponentMk) (t := Finset.univ)
        (fun _ _ ↦ Finset.mem_univ _)]
      refine Finset.sum_congr rfl fun C _ ↦ ?_
      have hinner (u : V) (hu : G.connectedComponentMk u = C) :
          ∑ v : V, x u * (G.graphCartanMatrix ℝ u v * x v) =
            ∑ v ∈ Finset.univ.filter (fun v ↦ G.connectedComponentMk v = C),
              x u * (G.graphCartanMatrix ℝ u v * x v) := by
        symm
        refine Finset.sum_subset (Finset.filter_subset _ _) fun v _ hv ↦ ?_
        have hneC : G.connectedComponentMk v ≠ C := by simpa using hv
        have hne : u ≠ v := fun h ↦ hneC (h ▸ hu)
        have hnadj : ¬ G.Adj u v := fun hadj ↦ hneC (by
          rw [← hu]; exact (ConnectedComponent.sound hadj.reachable).symm)
        simp [graphCartanMatrix_apply, hne, hnadj]
      rw [Finset.sum_congr rfl fun u hu ↦ hinner u (Finset.mem_filter.mp hu).2]
      refine Finset.sum_bij (fun (u : V) hu ↦ (⟨u, (Finset.mem_filter.mp hu).2⟩ : C.supp))
        (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg Subtype.val h)
        (fun u _ ↦ ⟨u.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, u.2⟩, rfl⟩)
        (fun u hu ↦ ?_)
      refine Finset.sum_bij (fun (v : V) hv ↦ (⟨v, (Finset.mem_filter.mp hv).2⟩ : C.supp))
        (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg Subtype.val h)
        (fun v _ ↦ ⟨v.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, v.2⟩, rfl⟩)
        (fun v hv ↦ ?_)
      have hmat : (G.induce C.supp).graphCartanMatrix ℝ
          ⟨u, (Finset.mem_filter.mp hu).2⟩ ⟨v, (Finset.mem_filter.mp hv).2⟩ =
          G.graphCartanMatrix ℝ u v := by
        simp only [graphCartanMatrix_apply, Subtype.ext_iff, comap_adj,
          Function.Embedding.coe_subtype]
      rw [hmat]
    rw [hsplit]
    obtain ⟨v₀, hv₀⟩ : ∃ v₀ : V, x v₀ ≠ 0 := Function.ne_iff.mp hx
    let C₀ := G.connectedComponentMk v₀
    refine Finset.sum_pos' (fun C _ ↦ ?_) ⟨C₀, Finset.mem_univ _, ?_⟩
    · by_cases h0 : (fun v : C.supp ↦ x v.1) = 0
      · simp [h0]
      · exact ((hall C).dotProduct_mulVec_pos h0).le
    · have hne0 : (fun v : C₀.supp ↦ x v.1) ≠ 0 := fun h ↦
        hv₀ (congrFun h ⟨v₀, rfl⟩)
      exact (hall C₀).dotProduct_mulVec_pos hne0
  obtain ⟨C, hCnot⟩ := hex_comp
  have hCconn : (G.induce C.supp).Connected :=
    (ConnectedComponent.maximal_connected_induce_supp C).prop
  obtain ⟨t, ht, hg, ⟨φ⟩⟩ :=
    exists_induced_affineDynkinType_of_connected_not_posDef (G.induce C.supp) hCconn hCnot
  exact ⟨t, ht, hg, ⟨φ.trans (SimpleGraph.Embedding.induce C.supp)⟩⟩

/-! ## Section 2: Real Leech form, compactness, and global maximizer -/

/-- The canonical embedding `ℚ²⁴ → ℝ²⁴`. -/
private def toReal (x : Fin 24 → ℚ) : Fin 24 → ℝ := fun i ↦ (x i : ℝ)

private lemma toReal_zero : toReal 0 = 0 := by ext i; simp [toReal]

private lemma toReal_add (x y : Fin 24 → ℚ) : toReal (x + y) = toReal x + toReal y := by
  ext i; simp [toReal]

private lemma toReal_sub (x y : Fin 24 → ℚ) : toReal (x - y) = toReal x - toReal y := by
  ext i; simp [toReal]

private lemma toReal_smul (q : ℚ) (x : Fin 24 → ℚ) : toReal (q • x) = (q : ℝ) • toReal x := by
  ext i; simp [toReal]

private lemma toReal_sum {ι : Type*} (s : Finset ι) (f : ι → Fin 24 → ℚ) :
    toReal (∑ i ∈ s, f i) = ∑ i ∈ s, toReal (f i) := by
  ext j; simp [toReal]

private lemma toReal_injective : Function.Injective toReal := fun _ _ h ↦
  funext fun i ↦ Rat.cast_injective (congrFun h i)

/-- The real bilinear form `(1 / 2) ∑ u_i v_i` extending `leechLattice.form`. -/
private noncomputable def leechRealForm (u v : Fin 24 → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ i : Fin 24, u i * v i

private lemma leechRealForm_symm (u v : Fin 24 → ℝ) :
    leechRealForm u v = leechRealForm v u := by
  simp only [leechRealForm, mul_comm]

private lemma leechRealForm_add_left (u₁ u₂ v : Fin 24 → ℝ) :
    leechRealForm (u₁ + u₂) v = leechRealForm u₁ v + leechRealForm u₂ v := by
  simp only [leechRealForm, Pi.add_apply, add_mul, Finset.sum_add_distrib, mul_add]

private lemma leechRealForm_add_right (u v₁ v₂ : Fin 24 → ℝ) :
    leechRealForm u (v₁ + v₂) = leechRealForm u v₁ + leechRealForm u v₂ := by
  rw [leechRealForm_symm, leechRealForm_add_left, leechRealForm_symm, leechRealForm_symm v₂]

private lemma leechRealForm_sub_left (u₁ u₂ v : Fin 24 → ℝ) :
    leechRealForm (u₁ - u₂) v = leechRealForm u₁ v - leechRealForm u₂ v := by
  simp only [leechRealForm, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib, mul_sub]

private lemma leechRealForm_sub_right (u v₁ v₂ : Fin 24 → ℝ) :
    leechRealForm u (v₁ - v₂) = leechRealForm u v₁ - leechRealForm u v₂ := by
  rw [leechRealForm_symm, leechRealForm_sub_left, leechRealForm_symm, leechRealForm_symm v₂]

private lemma leechRealForm_smul_left (c : ℝ) (u v : Fin 24 → ℝ) :
    leechRealForm (c • u) v = c * leechRealForm u v := by
  simp only [leechRealForm, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]
  ring

private lemma leechRealForm_smul_right (c : ℝ) (u v : Fin 24 → ℝ) :
    leechRealForm u (c • v) = c * leechRealForm u v := by
  rw [leechRealForm_symm, leechRealForm_smul_left, leechRealForm_symm]

private lemma leechRealForm_sum_left {ι : Type*} (s : Finset ι) (f : ι → Fin 24 → ℝ)
    (v : Fin 24 → ℝ) :
    leechRealForm (∑ i ∈ s, f i) v = ∑ i ∈ s, leechRealForm (f i) v := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [leechRealForm]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, leechRealForm_add_left, ih, Finset.sum_insert ha]

private lemma leechRealForm_sum_right {ι : Type*} (s : Finset ι) (u : Fin 24 → ℝ)
    (f : ι → Fin 24 → ℝ) :
    leechRealForm u (∑ i ∈ s, f i) = ∑ i ∈ s, leechRealForm u (f i) := by
  rw [leechRealForm_symm, leechRealForm_sum_left]
  exact Finset.sum_congr rfl fun i _ ↦ leechRealForm_symm _ _

private lemma leechRealForm_self_nonneg (u : Fin 24 → ℝ) : 0 ≤ leechRealForm u u := by
  refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (u i))

private lemma leechRealForm_toReal (u v : Fin 24 → ℚ) :
    leechRealForm (toReal u) (toReal v) = (leechLattice.form u v : ℝ) := by
  rw [leechLattice_form, ConstructionA.form_apply, dotProduct, leechRealForm]
  simp only [toReal, Rat.cast_div, Rat.cast_sum, Rat.cast_mul]
  ring

private lemma leechRealForm_parallelogram (u v : Fin 24 → ℝ) :
    leechRealForm (u + v) (u + v) + leechRealForm (u - v) (u - v) =
      2 * leechRealForm u u + 2 * leechRealForm v v := by
  rw [leechRealForm_add_left, leechRealForm_add_right, leechRealForm_add_right,
    leechRealForm_sub_left, leechRealForm_sub_right, leechRealForm_sub_right,
    leechRealForm_symm v u]
  ring

private lemma leechRealForm_cauchy_schwarz (u v : Fin 24 → ℝ) :
    (leechRealForm u v) ^ 2 ≤ leechRealForm u u * leechRealForm v v := by
  by_cases hv : leechRealForm v v = 0
  · have hv0 : v = 0 := by
      ext i
      have hsum : ∑ j : Fin 24, v j * v j = 0 := by
        unfold leechRealForm at hv; linarith
      have hi : v i * v i = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ mul_self_nonneg (v j)).mp hsum i
          (Finset.mem_univ i)
      exact mul_self_eq_zero.mp hi
    simp [hv0, leechRealForm]
  · have hvpos : 0 < leechRealForm v v := lt_of_le_of_ne (leechRealForm_self_nonneg v) (Ne.symm hv)
    let t := leechRealForm u v / leechRealForm v v
    have hnn := leechRealForm_self_nonneg (u - t • v)
    rw [leechRealForm_sub_left, leechRealForm_sub_right, leechRealForm_sub_right,
      leechRealForm_smul_left, leechRealForm_smul_right, leechRealForm_smul_left,
      leechRealForm_smul_right, leechRealForm_symm v u] at hnn
    have hsimp : leechRealForm u u - t * leechRealForm u v -
        (t * leechRealForm u v - t * (t * leechRealForm v v)) =
        leechRealForm u u - (leechRealForm u v) ^ 2 / leechRealForm v v := by
      dsimp only [t]; field_simp [hvpos.ne']; ring
    rw [hsimp] at hnn
    have hle : (leechRealForm u v) ^ 2 / leechRealForm v v ≤ leechRealForm u u := by linarith
    exact (div_le_iff₀ hvpos).mp hle

private lemma leechRealForm_sub_self_le_sq_add (u v : Fin 24 → ℝ) :
    Real.sqrt (leechRealForm (u + v) (u + v)) ≤
      Real.sqrt (leechRealForm u u) + Real.sqrt (leechRealForm v v) := by
  have h1 : leechRealForm (u + v) (u + v) ≤
      (Real.sqrt (leechRealForm u u) + Real.sqrt (leechRealForm v v)) ^ 2 := by
    rw [leechRealForm_add_left, leechRealForm_add_right, leechRealForm_add_right,
      leechRealForm_symm v u]
    have hcs : leechRealForm u v ≤
        Real.sqrt (leechRealForm u u) * Real.sqrt (leechRealForm v v) := by
      rw [← Real.sqrt_mul (leechRealForm_self_nonneg u)]
      exact Real.le_sqrt_of_sq_le (leechRealForm_cauchy_schwarz u v)
    have hsq_u := Real.sq_sqrt (leechRealForm_self_nonneg u)
    have hsq_v := Real.sq_sqrt (leechRealForm_self_nonneg v)
    nlinarith
  exact Real.sqrt_le_iff.mpr ⟨by positivity, h1⟩

/-- Every bounded ball in `ℝ²⁴` contains only finitely many Leech lattice points. -/
private theorem finite_leech_ball (v : Fin 24 → ℝ) (B : ℝ) :
    {x : Fin 24 → ℚ | x ∈ leechLattice.carrier ∧
      leechRealForm (toReal x - v) (toReal x - v) ≤ B}.Finite := by
  let M : ℤ := Int.ceil (Real.sqrt (max (2 * B) 0)) + 1
  let lo : Fin 24 → ℤ := fun i ↦ Int.floor (2 * v i) - 2 * M - 2
  let hi : Fin 24 → ℤ := fun i ↦ Int.ceil (2 * v i) + 2 * M + 2
  let box : Set (Fin 24 → ℤ) := Set.pi Set.univ fun i ↦ Set.Icc (lo i) (hi i)
  have hbox_fin : box.Finite := Set.Finite.pi fun i ↦ Set.finite_Icc (lo i) (hi i)
  refine (hbox_fin.image fun a : Fin 24 → ℤ ↦ fun i : Fin 24 ↦ (a i : ℚ) / 2).subset ?_
  rintro x ⟨hxΛ, hxB⟩
  obtain ⟨m, _, b, _, _, rfl⟩ := (mem_leechLattice_carrier_iff_exists x).mp hxΛ
  refine ⟨fun i ↦ 2 * b i + m, fun i _ ↦ ?_, rfl⟩
  have hi_le : (((2 * b i + m : ℤ) : ℝ) / 2 - v i) ^ 2 ≤ 2 * B := by
    have hterm : (((2 * b i + m : ℤ) : ℝ) / 2 - v i) ^ 2 ≤
        ∑ j : Fin 24, (((2 * b j + m : ℤ) : ℝ) / 2 - v j) ^ 2 :=
      Finset.single_le_sum (f := fun j : Fin 24 ↦ (((2 * b j + m : ℤ) : ℝ) / 2 - v j) ^ 2)
        (fun j _ ↦ sq_nonneg _) (Finset.mem_univ i)
    have heq : ∑ j : Fin 24, (((2 * b j + m : ℤ) : ℝ) / 2 - v j) ^ 2 =
        2 * leechRealForm (toReal (fun j ↦ ((2 * b j + m : ℤ) : ℚ) / 2) - v)
          (toReal (fun j ↦ ((2 * b j + m : ℤ) : ℚ) / 2) - v) := by
      unfold leechRealForm toReal
      simp only [Pi.sub_apply, Rat.cast_div, Rat.cast_intCast, Rat.cast_ofNat, sq]
      ring
    linarith
  have habs : |((2 * b i + m : ℤ) : ℝ) / 2 - v i| ≤ (M : ℝ) := by
    have hle1 : |((2 * b i + m : ℤ) : ℝ) / 2 - v i| ≤ Real.sqrt (max (2 * B) 0) := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt (hi_le.trans (le_max_left _ _))
    have hle2 : Real.sqrt (max (2 * B) 0) ≤ (M : ℝ) := by
      dsimp only [M]
      push_cast
      linarith [Int.le_ceil (Real.sqrt (max (2 * B) 0))]
    exact hle1.trans hle2
  rw [abs_le] at habs
  have hlo : (lo i : ℝ) ≤ ((2 * b i + m : ℤ) : ℝ) := by
    have h1 : (lo i : ℝ) = (Int.floor (2 * v i) : ℝ) - 2 * (M : ℝ) - 2 := by
      dsimp only [lo]; push_cast; ring
    rw [h1]
    linarith [Int.floor_le (2 * v i)]
  have hhi : ((2 * b i + m : ℤ) : ℝ) ≤ (hi i : ℝ) := by
    have h1 : (hi i : ℝ) = (Int.ceil (2 * v i) : ℝ) + 2 * (M : ℝ) + 2 := by
      dsimp only [hi]; push_cast; ring
    rw [h1]
    linarith [Int.le_ceil (2 * v i)]
  exact ⟨by exact_mod_cast hlo, by exact_mod_cast hhi⟩

/-- Squared Euclidean-Leech distance from `v ∈ ℝ²⁴` to the Leech lattice `Λ`. -/
private noncomputable def distSq (v : Fin 24 → ℝ) : ℝ :=
  sInf {d : ℝ | ∃ x ∈ leechLattice.carrier, d = leechRealForm (toReal x - v) (toReal x - v)}

private theorem distSq_le (v : Fin 24 → ℝ) {x : Fin 24 → ℚ} (hx : x ∈ leechLattice.carrier) :
    distSq v ≤ leechRealForm (toReal x - v) (toReal x - v) := by
  refine csInf_le ⟨0, ?_⟩ ⟨x, hx, rfl⟩
  rintro d ⟨y, _, rfl⟩
  exact leechRealForm_self_nonneg _

private theorem le_distSq_iff (v : Fin 24 → ℝ) (r : ℝ) :
    r ≤ distSq v ↔ ∀ x ∈ leechLattice.carrier, r ≤ leechRealForm (toReal x - v) (toReal x - v) := by
  constructor
  · intro h x hx
    exact h.trans (distSq_le v hx)
  · intro h
    refine le_csInf ⟨leechRealForm (toReal 0 - v) (toReal 0 - v), 0, zero_mem _, rfl⟩ ?_
    rintro d ⟨x, hx, rfl⟩
    exact h x hx

private theorem exists_nearest_leech (v : Fin 24 → ℝ) :
    ∃ x ∈ leechLattice.carrier, leechRealForm (toReal x - v) (toReal x - v) = distSq v := by
  let B := leechRealForm (toReal 0 - v) (toReal 0 - v)
  have hfin := finite_leech_ball v B
  let S : Finset (Fin 24 → ℚ) := hfin.toFinset
  have h0S : (0 : Fin 24 → ℚ) ∈ S := hfin.mem_toFinset.mpr ⟨zero_mem _, le_rfl⟩
  obtain ⟨x, hxS, hmin⟩ :=
    S.exists_min_image (fun y ↦ leechRealForm (toReal y - v) (toReal y - v)) ⟨0, h0S⟩
  have hxΛ : x ∈ leechLattice.carrier := (hfin.mem_toFinset.mp hxS).1
  refine ⟨x, hxΛ, le_antisymm ?_ (distSq_le v hxΛ)⟩
  rw [le_distSq_iff]
  intro y hyΛ
  by_cases hyB : leechRealForm (toReal y - v) (toReal y - v) ≤ B
  · exact hmin y (hfin.mem_toFinset.mpr ⟨hyΛ, hyB⟩)
  · exact (hfin.mem_toFinset.mp hxS).2.trans (le_of_not_ge hyB)

private theorem distSq_nonneg (v : Fin 24 → ℝ) : 0 ≤ distSq v := by
  obtain ⟨x, _, hx⟩ := exists_nearest_leech v
  rw [← hx]
  exact leechRealForm_self_nonneg _

private theorem distSq_add_leech (v : Fin 24 → ℝ) {x : Fin 24 → ℚ} (hx : x ∈ leechLattice.carrier) :
    distSq (v + toReal x) = distSq v := by
  apply le_antisymm
  · obtain ⟨y, hyΛ, hy⟩ := exists_nearest_leech v
    rw [← hy]
    have hxy : y + x ∈ leechLattice.carrier := add_mem hyΛ hx
    have heq : toReal (y + x) - (v + toReal x) = toReal y - v := by
      rw [toReal_add]; abel
    simpa [heq] using distSq_le (v + toReal x) hxy
  · obtain ⟨y, hyΛ, hy⟩ := exists_nearest_leech (v + toReal x)
    rw [← hy]
    have hxy : y - x ∈ leechLattice.carrier := sub_mem hyΛ hx
    have heq : toReal (y - x) - v = toReal y - (v + toReal x) := by
      rw [toReal_sub]; abel
    simpa [heq] using distSq_le v hxy

private theorem distSq_le_eleven_fifths (v : Fin 24 → ℝ) : distSq v ≤ 11 / 5 := by
  have hsqrt : Real.sqrt (distSq v) ≤ Real.sqrt (11 / 5) := by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hδ : 0 < ε / 4 := by positivity
    have hq (i : Fin 24) : ∃ q : ℚ, |(q : ℝ) - v i| < ε / 4 := by
      obtain ⟨q, h1, h2⟩ := exists_rat_btwn (show v i - ε / 4 < v i + ε / 4 by linarith)
      exact ⟨q, abs_lt.mpr ⟨by linarith, by linarith⟩⟩
    choose q hq using hq
    obtain ⟨x, hxΛ, hxle⟩ := leechLattice_coarse_covering q
    have hxreal : leechRealForm (toReal x - toReal q) (toReal x - toReal q) ≤ 11 / 5 := by
      rw [← toReal_sub, leechRealForm_toReal]
      have hsym : leechLattice.form (x - q) (x - q) = leechLattice.form (q - x) (q - x) := by
        have : x - q = -(q - x) := by abel
        rw [this, map_neg, map_neg, LinearMap.neg_apply, neg_neg]
      rw [hsym]
      have hcast : ((leechLattice.form (q - x) (q - x) : ℚ) : ℝ) ≤ ((11 / 5 : ℚ) : ℝ) := by
        exact_mod_cast hxle
      simpa using hcast
    have hqv : leechRealForm (toReal q - v) (toReal q - v) ≤ ε ^ 2 := by
      unfold leechRealForm toReal
      simp only [Pi.sub_apply]
      have hsum : ∑ i : Fin 24, ((q i : ℝ) - v i) * ((q i : ℝ) - v i) ≤
          ∑ _i : Fin 24, (ε / 4) ^ 2 := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have hi := (hq i).le
        rw [← sq, ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) hi 2
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
      norm_num at hsum
      nlinarith
    have htri : Real.sqrt (distSq v) ≤
        Real.sqrt (leechRealForm (toReal x - toReal q) (toReal x - toReal q)) +
          Real.sqrt (leechRealForm (toReal q - v) (toReal q - v)) := by
      have h1 : Real.sqrt (distSq v) ≤
          Real.sqrt (leechRealForm (toReal x - v) (toReal x - v)) :=
        Real.sqrt_le_sqrt (distSq_le v hxΛ)
      have heq : toReal x - v = (toReal x - toReal q) + (toReal q - v) := by abel
      exact h1.trans (heq ▸ leechRealForm_sub_self_le_sq_add _ _)
    have h2 : Real.sqrt (leechRealForm (toReal x - toReal q) (toReal x - toReal q)) ≤
        Real.sqrt (11 / 5) := Real.sqrt_le_sqrt hxreal
    have h3 : Real.sqrt (leechRealForm (toReal q - v) (toReal q - v)) ≤ ε := by
      calc Real.sqrt (leechRealForm (toReal q - v) (toReal q - v))
          ≤ Real.sqrt (ε ^ 2) := Real.sqrt_le_sqrt hqv
        _ = ε := Real.sqrt_sq hε.le
    linarith
  have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt 2
  rwa [Real.sq_sqrt (distSq_nonneg v), Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 11 / 5)] at hsq

private theorem continuous_distSq : Continuous distSq := by
  have hsqrt_cont : Continuous (fun v ↦ Real.sqrt (distSq v)) := by
    rw [Metric.continuous_iff]
    intro v ε hε
    refine ⟨ε / 4, by positivity, fun u huv ↦ ?_⟩
    have huv_form : leechRealForm (u - v) (u - v) < ε ^ 2 := by
      unfold leechRealForm
      simp only [Pi.sub_apply]
      have hsum : ∑ i : Fin 24, (u i - v i) * (u i - v i) ≤
          ∑ _i : Fin 24, (ε / 4) ^ 2 := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have hi : |u i - v i| < ε / 4 := by
          have h1 : ‖u i - v i‖ ≤ ‖u - v‖ := norm_le_pi_norm (u - v) i
          rw [Real.norm_eq_abs] at h1
          rw [dist_eq_norm] at huv
          exact h1.trans_lt huv
        rw [← sq, ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) hi.le 2
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
      norm_num at hsum
      nlinarith
    have hsqrt_uv : Real.sqrt (leechRealForm (u - v) (u - v)) < ε := by
      calc Real.sqrt (leechRealForm (u - v) (u - v))
          < Real.sqrt (ε ^ 2) := Real.sqrt_lt_sqrt (leechRealForm_self_nonneg _) huv_form
        _ = ε := Real.sqrt_sq hε.le
    have hstep (a b : Fin 24 → ℝ) :
        Real.sqrt (distSq a) ≤ Real.sqrt (distSq b) +
          Real.sqrt (leechRealForm (b - a) (b - a)) := by
      obtain ⟨x, hxΛ, hxb⟩ := exists_nearest_leech b
      have h1 : Real.sqrt (distSq a) ≤ Real.sqrt (leechRealForm (toReal x - a) (toReal x - a)) :=
        Real.sqrt_le_sqrt (distSq_le a hxΛ)
      have heq : toReal x - a = (toReal x - b) + (b - a) := by abel
      have h2 := leechRealForm_sub_self_le_sq_add (toReal x - b) (b - a)
      rw [← heq, hxb] at h2
      exact h1.trans h2
    have hvu_form : leechRealForm (v - u) (v - u) = leechRealForm (u - v) (u - v) := by
      have : v - u = (-1 : ℝ) • (u - v) := by ext i; simp
      rw [this, leechRealForm_smul_left, leechRealForm_smul_right]; ring
    rw [Real.dist_eq, abs_lt]
    have hstep_uv := hstep u v
    rw [hvu_form] at hstep_uv
    constructor
    · linarith [hstep v u]
    · linarith
  have hsq : distSq = fun v ↦ (Real.sqrt (distSq v)) ^ 2 := by
    ext v; exact (Real.sq_sqrt (distSq_nonneg v)).symm
  rw [hsq]
  exact hsqrt_cont.pow 2

private theorem exists_globalMax_distSq :
    ∃ v : Fin 24 → ℝ, (∀ u : Fin 24 → ℝ, distSq u ≤ distSq v) ∧
      2 ≤ distSq v ∧ distSq v ≤ 11 / 5 := by
  let K : Set (Fin 24 → ℝ) := Metric.closedBall 0 3
  have hK_comp : IsCompact K := isCompact_closedBall 0 3
  have hK_ne : K.Nonempty := ⟨0, Metric.mem_closedBall_self (by norm_num)⟩
  obtain ⟨v, _, hvmax⟩ := hK_comp.exists_isMaxOn hK_ne continuous_distSq.continuousOn
  have hglob (u : Fin 24 → ℝ) : distSq u ≤ distSq v := by
    obtain ⟨x, hxΛ, hxu⟩ := exists_nearest_leech u
    have hux_norm : u - toReal x ∈ K := by
      rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (by norm_num)]
      intro i
      rw [Real.norm_eq_abs, Pi.sub_apply]
      have hsq : (u i - toReal x i) ^ 2 ≤ 2 * (11 / 5 : ℝ) := by
        have hle1 : (toReal x i - u i) ^ 2 ≤
            ∑ j : Fin 24, (toReal x j - u j) ^ 2 :=
          Finset.single_le_sum (f := fun j : Fin 24 ↦ (toReal x j - u j) ^ 2)
            (fun j _ ↦ sq_nonneg _) (Finset.mem_univ i)
        have heq : ∑ j : Fin 24, (toReal x j - u j) ^ 2 =
            2 * leechRealForm (toReal x - u) (toReal x - u) := by
          unfold leechRealForm; simp only [Pi.sub_apply, sq]; ring
        have hd : distSq u ≤ 11 / 5 := distSq_le_eleven_fifths u
        nlinarith
      nlinarith [sq_abs (u i - toReal x i)]
    have hper : distSq (u - toReal x) = distSq u := by
      have h1 := distSq_add_leech (u - toReal x) hxΛ
      simpa using h1.symm
    rw [← hper]
    exact hvmax hux_norm
  have hge2 : 2 ≤ distSq v := by
    have h1 := hglob (toReal (Pi.single 0 2))
    have h2 : 2 ≤ distSq (toReal (Pi.single 0 2)) := by
      rw [le_distSq_iff]
      intro x hxΛ
      rw [← toReal_sub, leechRealForm_toReal]
      exact_mod_cast (isLeechDeepHole_def _).mp piSingle_zero_two_isLeechDeepHole x hxΛ
    exact h2.trans h1
  exact ⟨v, hglob, hge2, distSq_le_eleven_fifths v⟩

/-! ## Section 3: Global maximizer lies in the convex hull of its nearest vectors -/

private theorem mem_convexHull_nearest_of_globalMax {v : Fin 24 → ℝ}
    (hglob : ∀ u : Fin 24 → ℝ, distSq u ≤ distSq v) :
    ∃ S : Finset (Fin 24 → ℚ), S.Nonempty ∧
      (∀ x ∈ S, x ∈ leechLattice.carrier ∧
        leechRealForm (toReal x - v) (toReal x - v) = distSq v) ∧
      v ∈ convexHull ℝ (toReal '' (S : Set (Fin 24 → ℚ))) := by
  classical
  let R := distSq v
  have hfinR := finite_leech_ball v R
  let S : Finset (Fin 24 → ℚ) := hfinR.toFinset
  have hS_mem (x : Fin 24 → ℚ) : x ∈ S ↔
      x ∈ leechLattice.carrier ∧ leechRealForm (toReal x - v) (toReal x - v) = R := by
    rw [Set.Finite.mem_toFinset]
    exact ⟨fun ⟨hxΛ, hle⟩ ↦ ⟨hxΛ, le_antisymm hle (distSq_le v hxΛ)⟩,
      fun ⟨hxΛ, heq⟩ ↦ ⟨hxΛ, heq.le⟩⟩
  have hS_ne : S.Nonempty := by
    obtain ⟨x, hxΛ, hx⟩ := exists_nearest_leech v
    exact ⟨x, (hS_mem x).mpr ⟨hxΛ, hx⟩⟩
  refine ⟨S, hS_ne, fun x hx ↦ (hS_mem x).mp hx, ?_⟩
  by_contra hnot
  have hfin_img : (toReal '' (S : Set (Fin 24 → ℚ))).Finite := S.finite_toSet.image toReal
  have hclosed : IsClosed (convexHull ℝ (toReal '' (S : Set (Fin 24 → ℚ)))) :=
    (hfin_img.isCompact_convexHull ℝ).isClosed
  obtain ⟨f, c, hf_lt, hf_gt⟩ :=
    geometric_hahn_banach_point_closed (convex_convexHull ℝ _) hclosed hnot
  -- Represent the continuous linear functional `f` via `leechRealForm`.
  let d : Fin 24 → ℝ := fun i ↦ 2 * f (Pi.single i 1)
  have hf_eq (u : Fin 24 → ℝ) : f u = leechRealForm u d := by
    have hu : u = ∑ i : Fin 24, u i • (Pi.single i (1 : ℝ) : Fin 24 → ℝ) := by
      ext j; simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hu]
    rw [map_sum]
    unfold leechRealForm d
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, smul_eq_mul]
    ring
  have hd_pos (x : Fin 24 → ℚ) (hx : x ∈ S) : 0 < leechRealForm (toReal x - v) d := by
    have hx_ch : toReal x ∈ convexHull ℝ (toReal '' (S : Set (Fin 24 → ℚ))) :=
      subset_convexHull ℝ _ ⟨x, Finset.mem_coe.mpr hx, rfl⟩
    have h1 := hf_gt (toReal x) hx_ch
    rw [leechRealForm_sub_left, ← hf_eq, ← hf_eq]
    linarith
  -- Separate the finite shell `B \ S` at distance `(R, R + 1]` from `S`.
  have hfinB := finite_leech_ball v (R + 1)
  let B : Finset (Fin 24 → ℚ) := hfinB.toFinset
  let M_d : ℝ := leechRealForm d d + 1
  have hMd_pos : 0 < M_d := by linarith [leechRealForm_self_nonneg d]
  have hgap : ∃ δ : ℝ, 0 < δ ∧
      ∀ x ∈ B, x ∉ S → R + δ ≤ leechRealForm (toReal x - v) (toReal x - v) := by
    by_cases hne : (B \ S).Nonempty
    · obtain ⟨y, hyBS, hymin⟩ :=
        (B \ S).exists_min_image (fun x ↦ leechRealForm (toReal x - v) (toReal x - v)) hne
      have hyΛ : y ∈ leechLattice.carrier := (hfinB.mem_toFinset.mp (Finset.mem_sdiff.mp hyBS).1).1
      have hnotS : y ∉ S := (Finset.mem_sdiff.mp hyBS).2
      have hgt : R < leechRealForm (toReal y - v) (toReal y - v) := by
        refine lt_of_le_of_ne (distSq_le v hyΛ) fun heq ↦ hnotS ((hS_mem y).mpr ⟨hyΛ, heq.symm⟩)
      refine ⟨leechRealForm (toReal y - v) (toReal y - v) - R, by linarith, fun x hxB hxnotS ↦ ?_⟩
      have hle := hymin x (Finset.mem_sdiff.mpr ⟨hxB, hxnotS⟩)
      linarith
    · refine ⟨1, zero_lt_one, fun x hxB hxnotS ↦
        (hne ⟨x, Finset.mem_sdiff.mpr ⟨hxB, hxnotS⟩⟩).elim⟩
  obtain ⟨δ, hδ_pos, hδ_le⟩ := hgap
  let C : ℝ := 2 * Real.sqrt (R + 1) * Real.sqrt M_d + 1
  have hC_pos : 0 < C := by positivity
  let t : ℝ := min (min (δ / (2 * C)) (1 / (2 * C))) 1
  have ht_pos : 0 < t :=
    lt_min (lt_min (div_pos hδ_pos (by positivity)) (div_pos one_pos (by positivity))) one_pos
  have ht_le_d : t * C ≤ δ / 2 := by
    have h1 : t ≤ δ / (2 * C) := (min_le_left _ _).trans (min_le_left _ _)
    have h2 := mul_le_mul_of_nonneg_right h1 hC_pos.le
    have h3 : δ / (2 * C) * C = δ / 2 := by field_simp [hC_pos.ne']
    linarith
  have ht_le_1 : t * C ≤ 1 / 2 := by
    have h1 : t ≤ 1 / (2 * C) := (min_le_left _ _).trans (min_le_right _ _)
    have h2 := mul_le_mul_of_nonneg_right h1 hC_pos.le
    have h3 : 1 / (2 * C) * C = 1 / 2 := by field_simp [hC_pos.ne']
    linarith
  have hgt_R : R < distSq (v - t • d) := by
    obtain ⟨x, hxΛ, hxmin⟩ := exists_nearest_leech (v - t • d)
    rw [← hxmin]
    have hexp : leechRealForm (toReal x - (v - t • d)) (toReal x - (v - t • d)) =
        leechRealForm (toReal x - v) (toReal x - v) +
          2 * t * leechRealForm (toReal x - v) d + t ^ 2 * leechRealForm d d := by
      have h1 : toReal x - (v - t • d) = (toReal x - v) + t • d := by abel
      rw [h1, leechRealForm_add_left, leechRealForm_add_right, leechRealForm_add_right,
        leechRealForm_smul_left, leechRealForm_smul_right, leechRealForm_smul_left,
        leechRealForm_smul_right, leechRealForm_symm d]
      ring
    by_cases hxS : x ∈ S
    · rw [hexp, ((hS_mem x).mp hxS).2]
      have h1 : 0 < 2 * t * leechRealForm (toReal x - v) d := by
        have := hd_pos x hxS; positivity
      have h2 : 0 ≤ t ^ 2 * leechRealForm d d := by
        exact mul_nonneg (sq_nonneg t) (leechRealForm_self_nonneg d)
      linarith
    · by_cases hxB : x ∈ B
      · have hxv_le : leechRealForm (toReal x - v) (toReal x - v) ≤ R + 1 :=
          (hfinB.mem_toFinset.mp hxB).2
        have hxv_ge : R + δ ≤ leechRealForm (toReal x - v) (toReal x - v) := hδ_le x hxB hxS
        have hcs : |leechRealForm (toReal x - v) d| ≤ Real.sqrt (R + 1) * Real.sqrt M_d := by
          have h1 := leechRealForm_cauchy_schwarz (toReal x - v) d
          have h2 : leechRealForm (toReal x - v) (toReal x - v) * leechRealForm d d ≤
              (R + 1) * M_d := by
            refine mul_le_mul hxv_le (by dsimp only [M_d]; linarith)
              (leechRealForm_self_nonneg d) (by linarith [distSq_nonneg v])
          rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_mul (by linarith [distSq_nonneg v])]
          exact Real.sqrt_le_sqrt (h1.trans h2)
        have hneg : -(2 * t * (Real.sqrt (R + 1) * Real.sqrt M_d)) ≤
            2 * t * leechRealForm (toReal x - v) d := by
          have := neg_abs_le (leechRealForm (toReal x - v) d)
          nlinarith
        have h2 : 0 ≤ t ^ 2 * leechRealForm d d :=
          mul_nonneg (sq_nonneg t) (leechRealForm_self_nonneg d)
        have hbound : 2 * t * (Real.sqrt (R + 1) * Real.sqrt M_d) ≤ t * C := by
          dsimp only [C]; nlinarith
        rw [hexp]
        linarith
      · have hgtB : R + 1 < leechRealForm (toReal x - v) (toReal x - v) := by
          by_contra hle
          exact hxB (hfinB.mem_toFinset.mpr ⟨hxΛ, le_of_not_gt hle⟩)
        have htri := leechRealForm_sub_self_le_sq_add (toReal x - (v - t • d)) (-(t • d))
        have hsum_eq : (toReal x - (v - t • d)) + -(t • d) = toReal x - v := by abel
        rw [hsum_eq] at htri
        have htd : leechRealForm (-(t • d)) (-(t • d)) = t ^ 2 * leechRealForm d d := by
          have : -(t • d) = (-t) • d := by ext i; simp
          rw [this, leechRealForm_smul_left, leechRealForm_smul_right]; ring
        rw [htd] at htri
        have htd_le : Real.sqrt (t ^ 2 * leechRealForm d d) ≤ t * Real.sqrt M_d := by
          rw [Real.sqrt_mul (sq_nonneg t), Real.sqrt_sq ht_pos.le]
          exact mul_le_mul_of_nonneg_left
            (Real.sqrt_le_sqrt (by dsimp only [M_d]; linarith)) ht_pos.le
        have hR1 : Real.sqrt (R + 1) < Real.sqrt (leechRealForm (toReal x - v) (toReal x - v)) :=
          Real.sqrt_lt_sqrt (by linarith [distSq_nonneg v]) hgtB
        have hR_pos : 0 ≤ R := distSq_nonneg v
        have hdiff : t * Real.sqrt M_d ≤ Real.sqrt (R + 1) - Real.sqrt R := by
          have h1 : (Real.sqrt (R + 1) - Real.sqrt R) * (Real.sqrt (R + 1) + Real.sqrt R) = 1 := by
            have := Real.sq_sqrt (by linarith : (0 : ℝ) ≤ R + 1)
            have := Real.sq_sqrt hR_pos
            nlinarith
          have h2 : Real.sqrt (R + 1) + Real.sqrt R ≤ 2 * Real.sqrt (R + 1) := by
            have : Real.sqrt R ≤ Real.sqrt (R + 1) := Real.sqrt_le_sqrt (by linarith)
            linarith
          have h3 : t * Real.sqrt M_d * (2 * Real.sqrt (R + 1)) ≤ t * C := by
            dsimp only [C]; nlinarith
          have hpos_sum : 0 < Real.sqrt (R + 1) + Real.sqrt R := by
            have : 0 < Real.sqrt (R + 1) := Real.sqrt_pos.mpr (by linarith)
            linarith [Real.sqrt_nonneg R]
          nlinarith
        have hsqrt_gt : Real.sqrt R <
            Real.sqrt (leechRealForm (toReal x - (v - t • d)) (toReal x - (v - t • d))) := by
          linarith
        have hsq := pow_lt_pow_left₀ hsqrt_gt (Real.sqrt_nonneg R) (by norm_num : 2 ≠ 0)
        rwa [Real.sq_sqrt hR_pos, Real.sq_sqrt (leechRealForm_self_nonneg _)] at hsq
  linarith [hglob (v - t • d)]

/-! ## Section 4: Unified center-rigidity theorem -/

/-- Every norm-`2` vector `w` has a rootful Niemeier Kneser vector neighbor `Λ^{[w]}`. -/
theorem exists_rootfulNiemeierType_vectorNeighbor {w : Fin 24 → ℚ}
    (hw : leechLattice.form w w = 2) :
    ∃ (r : RootfulNiemeierType),
      Nonempty (Isometry (vectorNeighbor leechLattice w ⟨2, by exact_mod_cast hw.symm⟩)
        r.lattice) := by
  let N := vectorNeighbor leechLattice w ⟨2, by exact_mod_cast hw.symm⟩
  have hN_even : N.IsEven :=
    isEven_vectorNeighbor isEven_leechLattice _ ⟨1, by rw [hw]; norm_num⟩
  have hN_pos : N.IsPosDef := fun v hv ↦ by
    change 0 < N.form v v; rw [vectorNeighbor_form]; exact isPosDef_leechLattice v hv
  obtain ⟨d, hd2, hd_mem, hd_min⟩ := exists_exact_order_of_norm_two hw
  have hN_unim : N.IsUnimodular :=
    isUnimodular_vectorNeighbor (by omega) hd_mem hd_min isUnimodular_leechLattice _
  have hN_rank : Module.finrank ℤ N = 24 := by
    have hfull : N.carrier.IsFullLattice ℚ := inferInstance
    simpa [Module.finrank_fin_fun] using hfull.finrank_eq
  have hN_root : (N.vectorsOfNorm 2).Nonempty := by
    have hwN : w ∈ N.carrier := by
      rw [vectorNeighbor_carrier, vectorNeighborCarrier_def]
      exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self w)
    exact ⟨⟨w, hwN⟩, mem_vectorsOfNorm.mpr (by rw [norm_apply, vectorNeighbor_form]; exact hw)⟩
  obtain ⟨r, hr, -⟩ :=
    existsUnique_rootfulNiemeierType_of_hasRoot N hN_pos hN_even hN_unim hN_rank hN_root
  exact ⟨r, hr⟩

/-- **Unified center-rigidity theorem**: if `v_* ∈ ℝ²⁴` has squared distance `R ∈ [2, 11/5]` to
`Λ` and lies in the real convex hull of its nearest lattice vectors `S`, then `R = 2`, `v_*` is a
rational vector `toReal p`, and `p` admits a strictly positive rational convex combination of
nearest lattice vectors summing to `0`. -/
private theorem center_eq_of_convexHull_nearest {v : Fin 24 → ℝ} {R : ℝ}
    (hR_ge : 2 ≤ R) (hR_le : R ≤ 11 / 5)
    (hmin : ∀ x ∈ leechLattice.carrier, R ≤ leechRealForm (toReal x - v) (toReal x - v))
    (S : Finset (Fin 24 → ℚ))
    (hS_sub : ∀ x ∈ S, x ∈ leechLattice.carrier ∧
      leechRealForm (toReal x - v) (toReal x - v) = R)
    (hconv : v ∈ convexHull ℝ (toReal '' (S : Set (Fin 24 → ℚ)))) :
    R = 2 ∧ ∃ p : Fin 24 → ℚ, toReal p = v ∧
      ∃ (s : Finset (Fin 24 → ℚ)) (c : (Fin 24 → ℚ) → ℚ),
        s.Nonempty ∧
        (∀ x ∈ s, x ∈ leechLattice.carrier ∧ leechLattice.form (x - p) (x - p) = 2) ∧
        (∀ x ∈ s, 0 < c x) ∧
        ∑ x ∈ s, c x • (x - p) = 0 := by
  classical
  -- Step 1: Pairwise squared distance between distinct nearest vectors lies in `{4, 6, 8}`.
  have hpair_cases {x y : Fin 24 → ℚ} (hx : x ∈ S) (hy : y ∈ S) (hne : x ≠ y) :
      leechLattice.form (x - y) (x - y) = 4 ∨
      leechLattice.form (x - y) (x - y) = 6 ∨
      leechLattice.form (x - y) (x - y) = 8 := by
    have hxyΛ : x - y ∈ leechLattice.carrier := sub_mem (hS_sub x hx).1 (hS_sub y hy).1
    have hxy0 : x - y ≠ 0 := sub_ne_zero.mpr hne
    have hge4 : (4 : ℚ) ≤ leechLattice.form (x - y) (x - y) := by
      have h1 := four_le_norm_leechLattice hxyΛ hxy0
      rwa [norm_apply] at h1
    obtain ⟨k, hk⟩ := isEven_leechLattice.exists_norm_eq_two_mul ⟨x - y, hxyΛ⟩
    rw [norm_apply] at hk
    have hpara := leechRealForm_parallelogram (toReal x - v) (toReal y - v)
    have hsub_eq : (toReal x - v) - (toReal y - v) = toReal (x - y) := by
      rw [toReal_sub]; abel
    rw [hsub_eq, leechRealForm_toReal, (hS_sub x hx).2, (hS_sub y hy).2] at hpara
    have hle_R : (leechLattice.form (x - y) (x - y) : ℝ) ≤ 4 * R := by
      linarith [leechRealForm_self_nonneg ((toReal x - v) + (toReal y - v))]
    have hk_le : (2 * k : ℝ) ≤ 44 / 5 := by
      have hkr : (leechLattice.form (x - y) (x - y) : ℝ) = (2 * k : ℝ) := by
        rw [hk]; push_cast; rfl
      linarith
    have hk_ge : 2 ≤ k := by
      have : (4 : ℚ) ≤ 2 * (k : ℚ) := by linarith
      have : (2 : ℚ) ≤ (k : ℚ) := by linarith
      exact_mod_cast this
    have hk_lt : k ≤ 4 := by
      have : (k : ℝ) < 5 := by linarith
      have : k < 5 := by exact_mod_cast this
      omega
    have hk_cases : k = 2 ∨ k = 3 ∨ k = 4 := by omega
    rcases hk_cases with rfl | rfl | rfl
    · left; rw [hk]; norm_num
    · right; left; rw [hk]; norm_num
    · right; right; rw [hk]; norm_num
  -- Step 2: Construct `p ∈ ℚ²⁴` with a positive convex relation and `R = 2 + ‖p - v‖²`.
  have hcenter : ∃ (p : Fin 24 → ℚ) (s : Finset (Fin 24 → ℚ)) (c : (Fin 24 → ℚ) → ℚ),
      s.Nonempty ∧
      (∀ x ∈ s, x ∈ leechLattice.carrier ∧ leechLattice.form (x - p) (x - p) = 2) ∧
      (∀ x ∈ s, 0 < c x) ∧
      ∑ x ∈ s, c x • (x - p) = 0 ∧
      R = 2 + leechRealForm (toReal p - v) (toReal p - v) := by
    by_cases h8 : ∃ x ∈ S, ∃ y ∈ S, leechLattice.form (x - y) (x - y) = 8
    · -- Case 1: antipodal pair at squared distance 8; midpoint is the rational center `p`.
      obtain ⟨x, hx, y, hy, hxy8⟩ := h8
      have hne : x ≠ y := by
        rintro rfl; simp at hxy8
      let p : Fin 24 → ℚ := (1 / 2 : ℚ) • x + (1 / 2 : ℚ) • y
      refine ⟨p, {x, y}, fun _ ↦ 1, ⟨x, by simp⟩, ?_, fun _ _ ↦ one_pos, ?_, ?_⟩
      · intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with hzx | hzy
        · rw [hzx]
          refine ⟨(hS_sub x hx).1, ?_⟩
          have hsub : x - p = (1 / 2 : ℚ) • (x - y) := by
            ext i; simp only [p, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
          rw [hsub, map_smul, map_smul, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul, hxy8]
          norm_num
        · rw [hzy]
          refine ⟨(hS_sub y hy).1, ?_⟩
          have hsub : y - p = (-1 / 2 : ℚ) • (x - y) := by
            ext i; simp only [p, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
          rw [hsub, map_smul, map_smul, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul, hxy8]
          norm_num
      · rw [Finset.sum_pair hne]
        ext i; simp only [p, one_smul, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
          Pi.zero_apply]; ring
      · have hpv : toReal p - v = (1 / 2 : ℝ) • ((toReal x - v) + (toReal y - v)) := by
          ext i; simp only [p, toReal, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
            Rat.cast_add, Rat.cast_mul, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat]; ring
        have hpara := leechRealForm_parallelogram (toReal x - v) (toReal y - v)
        have hsub_eq : (toReal x - v) - (toReal y - v) = toReal (x - y) := by
          rw [toReal_sub]; abel
        rw [hsub_eq, leechRealForm_toReal, hxy8, (hS_sub x hx).2, (hS_sub y hy).2] at hpara
        rw [hpv, leechRealForm_smul_left, leechRealForm_smul_right]
        push_cast at hpara
        linarith
    · -- Case 2: all distinct pairs in `S` have squared distance 4 or 6.
      push Not at h8
      let G : SimpleGraph {x // x ∈ S} :=
        { Adj := fun a b ↦ leechLattice.form (a.1 - b.1) (a.1 - b.1) = 6
          symm := ⟨fun a b h ↦ by
            have : b.1 - a.1 = -(a.1 - b.1) := by abel
            rw [this, map_neg, map_neg, LinearMap.neg_apply, neg_neg, h]⟩
          loopless := ⟨fun a h ↦ by simp at h⟩ }
      have hgram (a b : {x // x ∈ S}) :
          leechRealForm (toReal a.1 - v) (toReal b.1 - v) =
            G.graphCartanMatrix ℝ a b + (R - 2) := by
        by_cases hab : a = b
        · subst hab
          rw [(hS_sub a.1 a.2).2, graphCartanMatrix_apply]
          simp
        · have hne : a.1 ≠ b.1 := fun h ↦ hab (Subtype.ext h)
          have hpol : 2 * leechRealForm (toReal a.1 - v) (toReal b.1 - v) =
              2 * R - (leechLattice.form (a.1 - b.1) (a.1 - b.1) : ℝ) := by
            have hexp (x y : Fin 24 → ℝ) :
                leechRealForm (x - y) (x - y) =
                  leechRealForm x x - 2 * leechRealForm x y + leechRealForm y y := by
              rw [leechRealForm_sub_left, leechRealForm_sub_right, leechRealForm_sub_right,
                leechRealForm_symm y x]
              ring
            have h1 := hexp (toReal a.1 - v) (toReal b.1 - v)
            have hsub : (toReal a.1 - v) - (toReal b.1 - v) = toReal (a.1 - b.1) := by
              rw [toReal_sub]; abel
            rw [hsub, leechRealForm_toReal, (hS_sub a.1 a.2).2, (hS_sub b.1 b.2).2] at h1
            linarith
          rcases hpair_cases a.2 b.2 hne with h4 | h6 | h8'
          · have hnadj : ¬ G.Adj a b := fun hadj ↦ by
              change leechLattice.form _ _ = 6 at hadj; linarith
            rw [graphCartanMatrix_apply]; simp only [hab, hnadj, ↓reduceIte]
            rw [h4] at hpol; push_cast at hpol; linarith
          · have hadj : G.Adj a b := h6
            rw [graphCartanMatrix_apply]; simp only [hab, hadj, ↓reduceIte]
            rw [h6] at hpol; push_cast at hpol; linarith
          · exact absurd h8' (h8 a.1 a.2 b.1 b.2)
      -- Express `v ∈ convexHull ℝ (toReal '' S)` as weights `w : {x // x ∈ S} → ℝ`.
      have hnot_pos : ¬ (G.graphCartanMatrix ℝ).PosDef := by
        obtain ⟨ι, _, wt, pt, hwt0, hwt1, hpt, hsumv⟩ :=
          mem_convexHull_iff_exists_fintype.mp hconv
        have hpre (i : ι) : ∃ a : {x // x ∈ S}, toReal a.1 = pt i := by
          obtain ⟨x, hx, hxq⟩ := hpt i
          exact ⟨⟨x, Finset.mem_coe.mp hx⟩, hxq⟩
        choose pre hpre using hpre
        let w : {x // x ∈ S} → ℝ := fun a ↦ ∑ i ∈ Finset.univ.filter (fun i ↦ pre i = a), wt i
        have hw_sum : ∑ a : {x // x ∈ S}, w a = 1 := by
          rw [← hwt1]
          exact Finset.sum_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _) _
        have hw_ne : w ≠ 0 := by
          intro h0; rw [h0] at hw_sum; simp at hw_sum
        have hw_vec : ∑ a : {x // x ∈ S}, w a • (toReal a.1 - v) = 0 := by
          have h1 : ∑ a : {x // x ∈ S}, w a • toReal a.1 = v := by
            rw [← hsumv]
            symm
            rw [← Finset.sum_fiberwise_of_maps_to (g := pre) (t := Finset.univ)
              (fun _ _ ↦ Finset.mem_univ _)]
            refine Finset.sum_congr rfl fun a _ ↦ ?_
            dsimp only [w]
            rw [Finset.sum_smul]
            refine Finset.sum_congr rfl fun i hi ↦ ?_
            have hpi : pre i = a := (Finset.mem_filter.mp hi).2
            rw [← hpi, hpre i]
          simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hw_sum, one_smul, h1,
            sub_self]
        intro hpd
        have hpos := hpd.dotProduct_mulVec_pos hw_ne
        have hcalc : star w ⬝ᵥ G.graphCartanMatrix ℝ *ᵥ w + (R - 2) = 0 := by
          have h0 : leechRealForm (∑ a : {x // x ∈ S}, w a • (toReal a.1 - v))
              (∑ b : {x // x ∈ S}, w b • (toReal b.1 - v)) = 0 := by
            rw [hw_vec]; simp [leechRealForm]
          rw [leechRealForm_sum_left] at h0
          simp_rw [leechRealForm_sum_right, leechRealForm_smul_left, leechRealForm_smul_right,
            hgram] at h0
          have hsplit : ∑ a : {x // x ∈ S}, ∑ b : {x // x ∈ S},
              w a * (w b * (G.graphCartanMatrix ℝ a b + (R - 2))) =
              (star w ⬝ᵥ G.graphCartanMatrix ℝ *ᵥ w) +
                (R - 2) * (∑ a : {x // x ∈ S}, w a) * (∑ b : {x // x ∈ S}, w b) := by
            simp only [dotProduct, mulVec, star_trivial, Finset.mul_sum, Finset.sum_mul,
              mul_add, Finset.sum_add_distrib]
            congr 1
            · refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
            · refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
          rw [hsplit, hw_sum, mul_one, mul_one] at h0
          exact h0
        linarith
      -- Extract an induced affine diagram `φ : t.graph ↪g G`.
      obtain ⟨t, ht, hg, ⟨φ⟩⟩ := exists_induced_affineDynkinType_of_not_posDef G hnot_pos
      let M : ℚ := ∑ i : Fin t.nodes, (t.marks i : ℚ)
      have hM_pos : 0 < M := by
        have hne : (Finset.univ : Finset (Fin t.nodes)).Nonempty :=
          ⟨⟨0, t.nodes_pos⟩, Finset.mem_univ _⟩
        refine Finset.sum_pos (fun i _ ↦ ?_) hne
        exact_mod_cast t.marks_pos i
      let m : Fin t.nodes → ℚ := fun i ↦ (t.marks i : ℚ) / M
      have hm_pos (i : Fin t.nodes) : 0 < m i :=
        div_pos (by exact_mod_cast t.marks_pos i) hM_pos
      have hm_sum : ∑ i : Fin t.nodes, m i = 1 := by
        dsimp only [m]; rw [← Finset.sum_div]; exact div_self hM_pos.ne'
      have hm_null (i : Fin t.nodes) :
          ∑ j : Fin t.nodes, m j * (t.cartanMatrix i j : ℚ) = 0 := by
        have h0 := congrFun (t.cartanMatrix_mulVec_marks_eq_zero ht) i
        rw [mulVec, dotProduct, Pi.zero_apply] at h0
        have h0q : ∑ j : Fin t.nodes, (t.cartanMatrix i j : ℚ) * (t.marks j : ℚ) = 0 := by
          exact_mod_cast h0
        have heq : ∑ j : Fin t.nodes, m j * (t.cartanMatrix i j : ℚ) =
            (∑ j : Fin t.nodes, (t.cartanMatrix i j : ℚ) * (t.marks j : ℚ)) / M := by
          rw [Finset.sum_div]
          refine Finset.sum_congr rfl fun j _ ↦ by dsimp only [m]; ring
        rw [heq, h0q, zero_div]
      let u : Fin t.nodes → Fin 24 → ℚ := fun i ↦ (φ i).1
      have hu_inj : Function.Injective u := fun i j h ↦ φ.injective (Subtype.ext h)
      have hdist_u (i j : Fin t.nodes) :
          leechLattice.form (u i - u j) (u i - u j) = 4 - 2 * (t.cartanMatrix i j : ℚ) := by
        rw [t.cartanMatrix_eq_graphCartanMatrix hg, graphCartanMatrix_apply]
        by_cases hij : i = j
        · subst hij; simp; norm_num
        · have hne : u i ≠ u j := hu_inj.ne hij
          by_cases hadj : t.graph.Adj i j
          · have hGadj : G.Adj (φ i) (φ j) := φ.map_rel_iff.mpr hadj
            simp only [hij, hadj, ↓reduceIte, Int.cast_neg, Int.cast_one]
            change leechLattice.form (u i - u j) (u i - u j) = 6 at hGadj
            linarith
          · have hGnadj : ¬ G.Adj (φ i) (φ j) := fun h ↦ hadj (φ.map_rel_iff.mp h)
            simp only [hij, hadj, ↓reduceIte, Int.cast_zero, mul_zero, sub_zero]
            rcases hpair_cases (φ i).2 (φ j).2 hne with h4 | h6 | h8'
            · exact h4
            · exact absurd h6 hGnadj
            · exact absurd h8' (h8 (u i) (φ i).2 (u j) (φ j).2)
      let p : Fin 24 → ℚ := ∑ i : Fin t.nodes, m i • u i
      let s : Finset (Fin 24 → ℚ) := Finset.univ.image u
      let c : (Fin 24 → ℚ) → ℚ := fun x ↦ if h : ∃ i, u i = x then m h.choose else 0
      have hc_apply (i : Fin t.nodes) : c (u i) = m i := by
        have h : ∃ j, u j = u i := ⟨i, rfl⟩
        simp only [c, h, ↓reduceDIte]
        exact congrArg m (hu_inj h.choose_spec)
      refine ⟨p, s, c, ⟨u ⟨0, t.nodes_pos⟩, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩,
        ?_, ?_, ?_, ?_⟩
      · intro x hx
        obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp hx
        refine ⟨(hS_sub (u k) (φ k).2).1, ?_⟩
        -- Identity: `‖u_k - p‖² = ∑ m_i ‖u_k - u_i‖² - (1/2) ∑_{i,j} m_i m_j ‖u_i - u_j‖²`.
        have hdiff : u k - p = ∑ i : Fin t.nodes, m i • (u k - u i) := by
          simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hm_sum, one_smul]; rfl
        have hform_exp : leechLattice.form (u k - p) (u k - p) =
            ∑ i : Fin t.nodes, m i * leechLattice.form (u k - u i) (u k - u i) -
              (1 / 2 : ℚ) * ∑ i : Fin t.nodes, ∑ j : Fin t.nodes,
                m i * m j * leechLattice.form (u i - u j) (u i - u j) := by
          conv_lhs => rw [hdiff]
          simp_rw [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
          have hpol_gen (a b : Fin 24 → ℚ) :
              leechLattice.form a b =
                (1 / 2 : ℚ) * (leechLattice.form a a + leechLattice.form b b -
                  leechLattice.form (b - a) (b - a)) := by
            have h1 : leechLattice.form (b - a) (b - a) =
                leechLattice.form b b - 2 * leechLattice.form a b + leechLattice.form a a := by
              rw [map_sub, map_sub, LinearMap.sub_apply, LinearMap.sub_apply,
                leechLattice.isSymm.eq b a]
              ring
            linarith
          have hpol (i j : Fin t.nodes) :
              leechLattice.form (u k - u j) (u k - u i) =
                (1 / 2 : ℚ) * (leechLattice.form (u k - u i) (u k - u i) +
                  leechLattice.form (u k - u j) (u k - u j) -
                  leechLattice.form (u i - u j) (u i - u j)) := by
            rw [leechLattice.isSymm.eq]
            have h1 := hpol_gen (u k - u i) (u k - u j)
            have hsub : (u k - u j) - (u k - u i) = u i - u j := by abel
            rwa [hsub] at h1
          have hB : ∑ i : Fin t.nodes, ∑ j : Fin t.nodes,
              m i * (m j * leechLattice.form (u k - u j) (u k - u i)) =
              ∑ i : Fin t.nodes, ∑ j : Fin t.nodes,
                m i * (m j * ((1 / 2 : ℚ) * (leechLattice.form (u k - u i) (u k - u i) +
                  leechLattice.form (u k - u j) (u k - u j) -
                  leechLattice.form (u i - u j) (u i - u j)))) :=
            Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by rw [hpol i j]
          rw [hB]
          have hA : ∑ i : Fin t.nodes, ∑ j : Fin t.nodes,
              m i * (m j * ((1 / 2 : ℚ) * (leechLattice.form (u k - u i) (u k - u i) +
                leechLattice.form (u k - u j) (u k - u j) -
                leechLattice.form (u i - u j) (u i - u j)))) =
              (1 / 2 : ℚ) * ((∑ i, m i * leechLattice.form (u k - u i) (u k - u i)) * (∑ j, m j) +
                (∑ i, m i) * (∑ j, m j * leechLattice.form (u k - u j) (u k - u j)) -
                ∑ i, ∑ j, m i * m j * leechLattice.form (u i - u j) (u i - u j)) := by
            simp only [Finset.mul_sum, Finset.sum_mul, Finset.sum_add_distrib,
              Finset.sum_sub_distrib, mul_add, mul_sub]
            congr 1
            · congr 1
              · rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
              · rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
            · refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
          rw [hA, hm_sum]; ring
        rw [hform_exp]
        simp_rw [hdist_u]
        have hS1 (a : Fin t.nodes) :
            ∑ j : Fin t.nodes, m j * (4 - 2 * (t.cartanMatrix a j : ℚ)) = 4 := by
          simp_rw [mul_sub, Finset.sum_sub_distrib,
            show ∀ j, m j * (2 * (t.cartanMatrix a j : ℚ)) =
              2 * (m j * (t.cartanMatrix a j : ℚ)) by intro j; ring,
            ← Finset.mul_sum, hm_null a, mul_zero, sub_zero, ← Finset.sum_mul, hm_sum, one_mul]
        have hS2 : ∑ i : Fin t.nodes, ∑ j : Fin t.nodes,
            m i * m j * (4 - 2 * (t.cartanMatrix i j : ℚ)) = 4 := by
          have h1 : ∑ i : Fin t.nodes, ∑ j : Fin t.nodes,
              m i * m j * (4 - 2 * (t.cartanMatrix i j : ℚ)) =
              ∑ i : Fin t.nodes, m i *
                ∑ j : Fin t.nodes, m j * (4 - 2 * (t.cartanMatrix i j : ℚ)) := by
            refine Finset.sum_congr rfl fun i _ ↦ by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
          rw [h1]
          simp_rw [hS1, ← Finset.sum_mul, hm_sum, one_mul]
        rw [hS1 k, hS2]
        norm_num
      · intro x hx
        obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx
        rw [hc_apply i]
        exact hm_pos i
      · rw [Finset.sum_image (fun i _ j _ h ↦ hu_inj h)]
        simp_rw [hc_apply, smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hm_sum, one_smul]
        exact sub_self p
      · have hpv : toReal p - v = ∑ i : Fin t.nodes, (m i : ℝ) • (toReal (u i) - v) := by
          have hmR : ∑ i : Fin t.nodes, (m i : ℝ) = 1 := by exact_mod_cast hm_sum
          simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hmR, one_smul]
          congr 1
          dsimp only [p]
          rw [toReal_sum]
          exact Finset.sum_congr rfl fun i _ ↦ toReal_smul (m i) (u i)
        rw [hpv, leechRealForm_sum_left]
        dsimp only [u]
        simp_rw [leechRealForm_sum_right, leechRealForm_smul_left, leechRealForm_smul_right,
          hgram]
        have hC_match (i j : Fin t.nodes) :
            G.graphCartanMatrix ℝ (φ i) (φ j) = (t.cartanMatrix i j : ℝ) := by
          rw [t.cartanMatrix_eq_graphCartanMatrix hg, graphCartanMatrix_apply,
            graphCartanMatrix_apply]
          simp only [φ.injective.eq_iff, φ.map_rel_iff]
          split_ifs <;> norm_num
        simp_rw [hC_match]
        have hnullR (i : Fin t.nodes) :
            ∑ j : Fin t.nodes, (m j : ℝ) * (t.cartanMatrix i j : ℝ) = 0 := by
          exact_mod_cast hm_null i
        have hmR : ∑ i : Fin t.nodes, (m i : ℝ) = 1 := by exact_mod_cast hm_sum
        have hsplit : ∑ i : Fin t.nodes, ∑ j : Fin t.nodes,
            (m i : ℝ) * ((m j : ℝ) * ((t.cartanMatrix i j : ℝ) + (R - 2))) =
            (∑ i : Fin t.nodes, (m i : ℝ) *
              ∑ j : Fin t.nodes, (m j : ℝ) * (t.cartanMatrix i j : ℝ)) +
            (R - 2) * (∑ i : Fin t.nodes, (m i : ℝ)) * (∑ j : Fin t.nodes, (m j : ℝ)) := by
          simp only [Finset.mul_sum, Finset.sum_mul, mul_add, Finset.sum_add_distrib]
          congr 1
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
        rw [hsplit]
        simp_rw [hnullR, mul_zero, Finset.sum_const_zero, hmR]
        ring
  -- Step 3: Apply `alcoveRigidity_of_convexRelation` at `w = p - x₀` to force `p = v` and `R = 2`.
  obtain ⟨p, s, c, ⟨x₀, hx₀⟩, hs_sub, hc_pos, hsum0, hR_eq⟩ := hcenter
  let w : Fin 24 → ℚ := p - x₀
  have hw : leechLattice.form w w = 2 := by
    have h1 := (hs_sub x₀ hx₀).2
    have hneg : w = -(x₀ - p) := by dsimp only [w]; abel
    rw [hneg, map_neg, map_neg, LinearMap.neg_apply, neg_neg, h1]
  let s' : Finset (Fin 24 → ℚ) := s.image (fun x ↦ x - x₀)
  let c' : (Fin 24 → ℚ) → ℚ := fun y ↦ c (y + x₀)
  have hs'_ne : s'.Nonempty := ⟨0, Finset.mem_image.mpr ⟨x₀, hx₀, sub_self x₀⟩⟩
  have hs'_sub (y : Fin 24 → ℚ) (hy : y ∈ s') :
      y ∈ leechLattice.carrier ∧ leechLattice.form (y - w) (y - w) = 2 := by
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    refine ⟨sub_mem (hs_sub x hx).1 (hs_sub x₀ hx₀).1, ?_⟩
    have h1 : x - x₀ - w = x - p := by dsimp only [w]; abel
    rw [h1]
    exact (hs_sub x hx).2
  have hc'_pos (y : Fin 24 → ℚ) (hy : y ∈ s') : 0 < c' y := by
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    simpa [c'] using hc_pos x hx
  have hsum0' : ∑ y ∈ s', c' y • (y - w) = 0 := by
    rw [Finset.sum_image (fun a _ b _ h ↦ sub_left_inj.mp h)]
    refine Eq.trans (Finset.sum_congr rfl fun x _ ↦ ?_) hsum0
    have h1 : x - x₀ - w = x - p := by dsimp only [w]; abel
    simp [c', h1]
  obtain ⟨r, ⟨e⟩⟩ := exists_rootfulNiemeierType_vectorNeighbor hw
  obtain ⟨_, T, μ, hT_mem, _, hμ_pos, hμ_sum, hspan⟩ :=
    alcoveRigidity_of_convexRelation hw r e s' c' hs'_ne hs'_sub hc'_pos hsum0'
  have hnn (y : Fin 24 → ℚ) (hy : y ∈ T) :
      0 ≤ leechRealForm (toReal (y - w)) (toReal p - v) := by
    have hy_near := mem_nearestVectors.mp ((hT_mem y).mp hy)
    have hzΛ : y + x₀ ∈ leechLattice.carrier := add_mem hy_near.1 (hs_sub x₀ hx₀).1
    have hgeR := hmin (y + x₀) hzΛ
    have hsplit : toReal (y + x₀) - v = toReal (y - w) + (toReal p - v) := by
      rw [toReal_add, toReal_sub]; dsimp only [w]; rw [toReal_sub]; abel
    rw [hsplit, leechRealForm_add_left, leechRealForm_add_right, leechRealForm_add_right,
      leechRealForm_symm (toReal p - v), leechRealForm_toReal, hy_near.2] at hgeR
    push_cast at hgeR
    linarith
  have hsum_zero : ∑ y ∈ T, (μ y : ℝ) * leechRealForm (toReal (y - w)) (toReal p - v) = 0 := by
    have h1 : ∑ y ∈ T, (μ y : ℝ) * leechRealForm (toReal (y - w)) (toReal p - v) =
        leechRealForm (toReal (∑ y ∈ T, μ y • (y - w))) (toReal p - v) := by
      rw [toReal_sum, leechRealForm_sum_left]
      exact Finset.sum_congr rfl fun y _ ↦ by rw [toReal_smul, leechRealForm_smul_left]
    rw [h1, hμ_sum, toReal_zero]
    simp [leechRealForm]
  have horth_T (y : Fin 24 → ℚ) (hy : y ∈ T) :
      leechRealForm (toReal (y - w)) (toReal p - v) = 0 := by
    have hterm : (μ y : ℝ) * leechRealForm (toReal (y - w)) (toReal p - v) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun z hz ↦
        mul_nonneg (by exact_mod_cast (hμ_pos z hz).le) (hnn z hz)).mp hsum_zero y hy
    have hμpos : (0 : ℝ) < (μ y : ℝ) := by exact_mod_cast hμ_pos y hy
    exact (mul_eq_zero.mp hterm).resolve_left hμpos.ne'
  have horth_all (u : Fin 24 → ℚ) : leechRealForm (toReal u) (toReal p - v) = 0 := by
    let kerM : Submodule ℚ (Fin 24 → ℚ) :=
      { carrier := {u | leechRealForm (toReal u) (toReal p - v) = 0}
        add_mem' := fun ha hb ↦ by
          change leechRealForm (toReal (_ + _)) _ = 0
          rw [toReal_add, leechRealForm_add_left, ha, hb, add_zero]
        zero_mem' := by change leechRealForm (toReal 0) _ = 0; simp [toReal_zero, leechRealForm]
        smul_mem' := fun q _ ha ↦ by
          change leechRealForm (toReal (q • _)) _ = 0
          rw [toReal_smul, leechRealForm_smul_left, ha, mul_zero] }
    have hle : Submodule.span ℚ ((fun y ↦ y - w) '' (T : Set (Fin 24 → ℚ))) ≤ kerM := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨y, hy, rfl⟩
      exact horth_T y (Finset.mem_coe.mp hy)
    rw [hspan] at hle
    exact hle (Submodule.mem_top : u ∈ (⊤ : Submodule ℚ (Fin 24 → ℚ)))
  have hpv : toReal p = v := by
    ext i
    have hi := horth_all (Pi.single i 1)
    unfold leechRealForm toReal at hi
    have hsum : ∑ j : Fin 24, (((Pi.single i (1 : ℚ) : Fin 24 → ℚ) j : ℚ) : ℝ) *
        ((p j : ℝ) - v j) = (p i : ℝ) - v i := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji; simp [Pi.single_eq_of_ne hji]
      · intro h; exact absurd (Finset.mem_univ i) h
    simp only [Pi.sub_apply] at hi
    rw [hsum] at hi
    change (p i : ℝ) = v i
    linarith
  have hR2 : R = 2 := by
    rw [hR_eq, hpv, sub_self]; simp [leechRealForm]
  exact ⟨hR2, p, hpv, s, c, ⟨x₀, hx₀⟩, hs_sub, hc_pos, hsum0⟩

/-! ## Section 5: Main exported results -/

/-- **Covering radius of the Leech lattice**: every `v : Fin 24 → ℝ` satisfies `distSq v ≤ 2`. -/
private theorem distSq_le_two (u : Fin 24 → ℝ) : distSq u ≤ 2 := by
  obtain ⟨v, hglob, hge2, hle11⟩ := exists_globalMax_distSq
  obtain ⟨S, _, hS_sub, hconv⟩ := mem_convexHull_nearest_of_globalMax hglob
  have hR2 : distSq v = 2 :=
    (center_eq_of_convexHull_nearest hge2 hle11 (fun x hx ↦ distSq_le v hx) S hS_sub hconv).1
  exact (hglob u).trans (le_of_eq hR2)

/-- **Covering radius of the Leech lattice over `ℚ`**: every rational vector `v : Fin 24 → ℚ` lies
within squared distance `2` of some vector `x ∈ leechLattice.carrier`. -/
theorem leechLattice_coveringRadius_le_two (v : Fin 24 → ℚ) :
    ∃ x ∈ leechLattice.carrier, leechLattice.form (v - x) (v - x) ≤ 2 := by
  obtain ⟨x, hxΛ, hx⟩ := exists_nearest_leech (toReal v)
  have hle : distSq (toReal v) ≤ 2 := distSq_le_two (toReal v)
  rw [← hx, ← toReal_sub, leechRealForm_toReal] at hle
  have hsym : leechLattice.form (v - x) (v - x) = leechLattice.form (x - v) (x - v) := by
    have : v - x = -(x - v) := by abel
    rw [this, map_neg, map_neg, LinearMap.neg_apply, neg_neg]
  exact ⟨x, hxΛ, by rw [hsym]; exact_mod_cast hle⟩

/-- **Part 1 of the Conway–Parker–Sloane classification**: every deep hole of the Leech lattice is
equivalent modulo `Λ ⋊ O(Λ)` to a deep hole of norm `2`. -/
theorem leechDeepHole_exists_norm_two_equivalent (v : Fin 24 → ℚ) (hv : IsLeechDeepHole v) :
    ∃ w : Fin 24 → ℚ, IsLeechDeepHole w ∧ leechLattice.form w w = 2 ∧
      AreEquivalentLeechDeepHoles v w := by
  obtain ⟨x, hxΛ, hxle⟩ := leechLattice_coveringRadius_le_two v
  let w : Fin 24 → ℚ := v - x
  have hge : 2 ≤ leechLattice.form (x - v) (x - v) := (isLeechDeepHole_def v).mp hv x hxΛ
  have hsym : leechLattice.form w w = leechLattice.form (x - v) (x - v) := by
    have : w = -(x - v) := by dsimp only [w]; abel
    rw [this, map_neg, map_neg, LinearMap.neg_apply, neg_neg]
  have hw2 : leechLattice.form w w = 2 := le_antisymm hxle (hsym ▸ hge)
  have heq : AreEquivalentLeechDeepHoles v w := by
    rw [areEquivalentLeechDeepHoles_def]
    refine ⟨Isometry.refl leechLattice, -x, neg_mem hxΛ, ?_⟩
    rw [Isometry.refl_apply]
    dsimp only [w]
    abel
  have hw_hole : IsLeechDeepHole w := heq.isLeechDeepHole_iff.mp hv
  exact ⟨w, hw_hole, hw2, heq⟩

/-- **Positive convex relation at every norm-`2` deep hole**: every norm-`2` deep hole `w` of
`TauCeti.leechLattice` admits a nonempty finite set `s ⊆ Λ` of nearest lattice vectors at squared
distance `2` from `w` and strictly positive rational weights `c x > 0` with
`∑ x ∈ s, c x • (x - w) = 0`. -/
theorem exists_convexRelation_of_isLeechDeepHole_norm_two {w : Fin 24 → ℚ}
    (hw_hole : IsLeechDeepHole w) (hw2 : leechLattice.form w w = 2) :
    ∃ (s : Finset (Fin 24 → ℚ)) (c : (Fin 24 → ℚ) → ℚ),
      s.Nonempty ∧
      (∀ x ∈ s, x ∈ leechLattice.carrier ∧ leechLattice.form (x - w) (x - w) = 2) ∧
      (∀ x ∈ s, 0 < c x) ∧
      ∑ x ∈ s, c x • (x - w) = 0 := by
  have hdist_w : distSq (toReal w) = 2 := by
    apply le_antisymm (distSq_le_two (toReal w))
    rw [le_distSq_iff]
    intro x hxΛ
    rw [← toReal_sub, leechRealForm_toReal]
    exact_mod_cast (isLeechDeepHole_def w).mp hw_hole x hxΛ
  have hglob : ∀ u : Fin 24 → ℝ, distSq u ≤ distSq (toReal w) := fun u ↦
    hdist_w ▸ distSq_le_two u
  obtain ⟨S, _, hS_sub, hconv⟩ := mem_convexHull_nearest_of_globalMax hglob
  obtain ⟨_, p, hp, s, c, hs_ne, hs_sub, hc_pos, hsum0⟩ :=
    center_eq_of_convexHull_nearest (hdist_w ▸ le_rfl) (by rw [hdist_w]; norm_num)
      (fun x hx ↦ distSq_le (toReal w) hx) S hS_sub hconv
  have hpw : p = w := toReal_injective hp
  subst hpw
  exact ⟨s, c, hs_ne, hs_sub, hc_pos, hsum0⟩

end PaperLib.LinearAlgebra.IntegralLattice.DeepHole
