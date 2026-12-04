/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.KnotTheory.Reidemeister.DiagramCode

import Mathlib.LinearAlgebra.AffineSpace.Independent
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PaperLib.KnotTheory.Reidemeister.AscendingLift
import TauCeti.Geometry.Polygon.DeltaMove

/-!
# Ascending Lifts and Unknotting of Regular Polygonal Link Projections

Every regular projection along a nonzero direction `d` of an `m`-component polygonal link `L` in a
`3`-dimensional real affine space can be lifted vertically to an ascending polygonal link `L'`
whose components sit in pairwise disjoint horizontal slabs and whose crossing-visit shadow agrees
with that of `L`. Because crossing switches preserve the rotation system and hence spherical
planarity of the underlying PD-code, `L'` has the same diagram planarity as `L` while being
combinatorially link-equivalent (via slab-isolated `Δ`-moves and cyclic vertex rotations) to a
crossing-free `m`-component unlink `U`.

## Main results

* `PaperLib.KnotTheory.exists_ascending_lift_linkEquiv_crossingFree`: given any `m`-component
  polygonal link `L` in a `3`-dimensional real affine space with regular projection along `d ≠ 0`,
  constructs an ascending vertical lift `L'` and a crossing-free polygonal unlink `U` such that
  `L` and `L'` have simultaneously planar oriented PD-codes, `LinkEquiv L' U`, and `U` has empty
  double-point locus along `d`.

## References

* G. Burde and H. Zieschang, *Knots*, 2nd ed., De Gruyter Studies in Mathematics 5 (2003),
  Chapter 1.
* W. B. R. Lickorish, *An Introduction to Knot Theory*, Springer GTM 175 (1997), Chapter 1.
-/

public section

open Set Function AffineMap Module TauCeti KnotTheory

namespace PaperLib.KnotTheory

variable {V : Type*} {P : Type*} [AddCommGroup V] [Module ℝ V] [AddTorsor V P]

/-! ### Section 1: Slab-isolated Δ-moves and unknotting to a crossing-free unlink -/

private lemma finRotate_val_of_lt {n : ℕ} [NeZero n] (k : Fin n) (hk : k.1 + 1 < n) :
    (finRotate n k : ℕ) = k.1 + 1 := by
  rw [finRotate_apply, Fin.val_add]
  have h1 : (1 : Fin n).1 = 1 := Nat.mod_eq_of_lt (show 1 < n by omega)
  rw [h1, Nat.mod_eq_of_lt hk]

private lemma finRotate_last_eq_zero {n : ℕ} [NeZero n] (h2 : 2 ≤ n) :
    finRotate n ⟨n - 1, by omega⟩ = ⟨0, by omega⟩ := Fin.ext (by
  rw [finRotate_apply, Fin.val_add]
  have h1 : (1 : Fin n).1 = 1 := Nat.mod_eq_of_lt (show 1 < n by omega)
  rw [h1]
  change (n - 1 + 1) % n = 0
  rw [Nat.sub_add_cancel (by omega), Nat.mod_self])

private lemma polygon_ext {n : ℕ} {p q : Polygon P n} (h : ∀ j, p j = q j) : p = q := by
  cases p; cases q; congr; exact funext h

private lemma simplePolygon_ext {p q : SimplePolygon ℝ P} (hn : p.numVertices = q.numVertices)
    (h : ∀ j : Fin p.numVertices, p.toPolygon j = q.toPolygon (Fin.cast hn j)) : p = q := by
  cases p; cases q
  dsimp only at hn h
  subst hn
  congr 1
  exact polygon_ext h

private lemma isSimple_of_cast {n n' : ℕ} (hn : n = n') {p : Polygon P n} {p' : Polygon P n'}
    (h : ∀ j : Fin n', p' j = p (Fin.cast hn.symm j)) (hp : p.IsSimple ℝ) :
    p'.IsSimple ℝ := by
  subst hn
  have heq : p' = p := polygon_ext h
  exact heq ▸ hp

private inductive SlabEquiv (coord : P ≃ᵃ[ℝ] (Fin 3 → ℝ)) (lo hi : ℝ) :
    SimplePolygon ℝ P → SimplePolygon ℝ P → Prop
  | refl (p : SimplePolygon ℝ P) : SlabEquiv coord lo hi p p
  | delta (p : SimplePolygon ℝ P) (idx : Fin p.numVertices) (c : P)
      (hΔ : p.toPolygon.IsDeltaMove ℝ idx c)
      (hlo : ∀ k : Fin 3, lo ≤ coord (hΔ.triangle.points k) 2)
      (hhi : ∀ k : Fin 3, coord (hΔ.triangle.points k) 2 ≤ hi) :
      SlabEquiv coord lo hi p (p.deltaMove idx c hΔ)
  | rotate (p : SimplePolygon ℝ P) : SlabEquiv coord lo hi p p.rotate
  | symm {p q : SimplePolygon ℝ P} : SlabEquiv coord lo hi p q → SlabEquiv coord lo hi q p
  | trans {p q r : SimplePolygon ℝ P} :
      SlabEquiv coord lo hi p q → SlabEquiv coord lo hi q r → SlabEquiv coord lo hi p r

private lemma slab_of_vertices {p₀ : P} (b' : Basis (Fin 3) ℝ V) {n : ℕ} (poly : Polygon P n)
    {lo hi : ℝ} (hv : ∀ k : Fin n, lo ≤ adaptedCoord p₀ b' (poly k) 2 ∧
      adaptedCoord p₀ b' (poly k) 2 ≤ hi) {x : P} (hx : x ∈ poly.boundary ℝ) :
    lo ≤ adaptedCoord p₀ b' x 2 ∧ adaptedCoord p₀ b' x 2 ≤ hi := by
  obtain ⟨k, u, hu, rfl⟩ := Polygon.mem_boundary_iff.mp hx
  rw [Polygon.edgePath, adaptedCoord_lineMap, AffineMap.lineMap_apply_module]
  simp only [smul_eq_mul]
  have h1 := hv k; have h2 := hv (finRotate n k)
  constructor <;> nlinarith [hu.1, hu.2]

private lemma slabEquiv_preserves_slab {p₀ : P} (b' : Basis (Fin 3) ℝ V) {lo hi : ℝ}
    {p q : SimplePolygon ℝ P} (h : SlabEquiv (adaptedCoord p₀ b') lo hi p q) :
    (∀ x ∈ p.toPolygon.boundary ℝ,
      lo ≤ adaptedCoord p₀ b' x 2 ∧ adaptedCoord p₀ b' x 2 ≤ hi) ↔
    (∀ x ∈ q.toPolygon.boundary ℝ,
      lo ≤ adaptedCoord p₀ b' x 2 ∧ adaptedCoord p₀ b' x 2 ≤ hi) := by
  induction h with
  | refl _ => exact Iff.rfl
  | delta p idx c hΔ hlo hhi =>
    constructor
    · intro hp x hx
      refine slab_of_vertices b' _ (fun j ↦ ?_) hx
      obtain rfl | ⟨k, rfl⟩ := Fin.eq_self_or_eq_succAbove idx.succ j
      · have hc_lo := hlo 2
        have hc_hi := hhi 2
        rw [hΔ.triangle_points] at hc_lo hc_hi
        simpa [SimplePolygon.deltaMove_toPolygon] using ⟨hc_lo, hc_hi⟩
      · simpa [SimplePolygon.deltaMove_toPolygon] using hp _ (p.toPolygon.apply_mem_boundary ℝ k)
    · intro hq x hx
      refine slab_of_vertices b' _ (fun k ↦ ?_) hx
      have hmem : p.toPolygon k ∈ (p.deltaMove idx c hΔ).toPolygon.boundary ℝ := by
        simpa [SimplePolygon.deltaMove_toPolygon] using
          (p.toPolygon.insertVertex idx c).apply_mem_boundary ℝ (idx.succ.succAbove k)
      exact hq _ hmem
  | rotate p => simp [SimplePolygon.rotate_toPolygon, Polygon.boundary_rotate]
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

private lemma linkEquiv_of_slabEquiv {m : ℕ} {p₀ : P} (b' : Basis (Fin 3) ℝ V)
    (L₁ L₂ : PolygonalLink ℝ P m)
    (hslab₁ : ∀ i, ∀ x ∈ (L₁.component i).toPolygon.boundary ℝ,
      4 * (i : ℝ) ≤ adaptedCoord p₀ b' x 2 ∧ adaptedCoord p₀ b' x 2 ≤ 4 * (i : ℝ) + 3)
    (hslab₂ : ∀ i, ∀ x ∈ (L₂.component i).toPolygon.boundary ℝ,
      4 * (i : ℝ) ≤ adaptedCoord p₀ b' x 2 ∧ adaptedCoord p₀ b' x 2 ≤ 4 * (i : ℝ) + 3)
    (heq : ∀ i : Fin m, SlabEquiv (adaptedCoord p₀ b') (4 * (i : ℝ)) (4 * (i : ℝ) + 3)
      (L₁.component i) (L₂.component i)) :
    LinkEquiv L₁ L₂ := by
  have hdisj_slab (i j : Fin m) (hij : i ≠ j) {S T : Set P}
      (hS : ∀ x ∈ S, 4 * (i : ℝ) ≤ adaptedCoord p₀ b' x 2 ∧
        adaptedCoord p₀ b' x 2 ≤ 4 * (i : ℝ) + 3)
      (hT : ∀ x ∈ T, 4 * (j : ℝ) ≤ adaptedCoord p₀ b' x 2 ∧
        adaptedCoord p₀ b' x 2 ≤ 4 * (j : ℝ) + 3) : Disjoint S T :=
    Set.disjoint_left.mpr fun x hxi hxj ↦ by
      have hi := hS x hxi; have hj := hT x hxj
      rcases lt_or_gt_of_ne (fun h : i.1 = j.1 ↦ hij (Fin.ext h)) with hlt | hlt
      · have : (i.1 : ℝ) + 1 ≤ (j.1 : ℝ) := by exact_mod_cast hlt
        linarith
      · have : (j.1 : ℝ) + 1 ≤ (i.1 : ℝ) := by exact_mod_cast hlt
        linarith
  have hstep : ∀ (i₀ : Fin m) (base : Fin m → SimplePolygon ℝ P),
      (∀ j, j ≠ i₀ → ∀ x ∈ (base j).toPolygon.boundary ℝ,
        4 * (j : ℝ) ≤ adaptedCoord p₀ b' x 2 ∧
          adaptedCoord p₀ b' x 2 ≤ 4 * (j : ℝ) + 3) →
      ∀ {p q : SimplePolygon ℝ P},
        SlabEquiv (adaptedCoord p₀ b') (4 * (i₀ : ℝ)) (4 * (i₀ : ℝ) + 3) p q →
        (∀ x ∈ p.toPolygon.boundary ℝ,
          4 * (i₀ : ℝ) ≤ adaptedCoord p₀ b' x 2 ∧
            adaptedCoord p₀ b' x 2 ≤ 4 * (i₀ : ℝ) + 3) →
        ∀ (Lp Lq : PolygonalLink ℝ P m),
          Lp.component i₀ = p → Lq.component i₀ = q →
          (∀ j ≠ i₀, Lp.component j = base j) →
          (∀ j ≠ i₀, Lq.component j = base j) →
          LinkEquiv Lp Lq := by
    intro i₀ base hbase p q hse hp
    induction hse with
    | refl p =>
      intro Lp Lq hLp hLq hLpo hLqo
      have : Lp = Lq := PolygonalLink.ext (funext fun j ↦ by
        by_cases h : j = i₀
        · subst h; exact hLp.trans hLq.symm
        · exact (hLpo j h).trans (hLqo j h).symm)
      rw [this]
    | delta p idx c hΔ hlo hhi =>
      intro Lp Lq hLp hLq hLpo hLqo
      have hΔ' : (Lp.component i₀).toPolygon.IsDeltaMove ℝ (Fin.cast (by rw [hLp]) idx) c := by
        cases hLp; exact hΔ
      refine LinkEquiv.of_deltaMove i₀ (Fin.cast (by rw [hLp]) idx) c hΔ'
        (fun j hj ↦ ?_) (by cases hLp; exact hLq)
        (fun j hj ↦ (hLqo j hj).trans (hLpo j hj).symm)
      refine hdisj_slab i₀ j hj.symm (fun x hx ↦ ?_) (by rw [hLpo j hj]; exact hbase j hj)
      refine adaptedCoord_mem_closedInterior_bounds b' ?_ ?_ hx
      · intro k; cases hLp; exact hlo k
      · intro k; cases hLp; exact hhi k
    | rotate p =>
      intro Lp Lq hLp hLq hLpo hLqo
      have : Lq = Lp.rotateComponent i₀ := PolygonalLink.ext (funext fun j ↦ by
        by_cases h : j = i₀
        · subst h; rw [PolygonalLink.component_rotateComponent_self, hLp, hLq]
        · rw [PolygonalLink.component_rotateComponent_of_ne Lp h, hLqo j h, hLpo j h])
      rw [this]; exact Lp.linkEquiv_rotateComponent i₀
    | symm hse ih =>
      intro Lp Lq hLp hLq hLpo hLqo
      exact (ih ((slabEquiv_preserves_slab b' hse).mpr hp) Lq Lp hLq hLp hLqo hLpo).symm
    | trans hse₁ hse₂ ih₁ ih₂ =>
      rename_i p₁ p₂ p₃
      intro Lp Lq hLp hLq hLpo hLqo
      have hp₂ := (slabEquiv_preserves_slab b' hse₁).mp hp
      let Lmid : PolygonalLink ℝ P m :=
        { component := Function.update base i₀ p₂
          pairwiseDisjoint_boundary := fun i j hij ↦ by
            refine hdisj_slab i j hij (fun x hx ↦ ?_) (fun x hx ↦ ?_)
            · change x ∈ (Function.update base i₀ p₂ i).toPolygon.boundary ℝ at hx
              by_cases hi : i = i₀
              · subst hi; rw [Function.update_self] at hx; exact hp₂ x hx
              · rw [Function.update_of_ne hi] at hx; exact hbase i hi x hx
            · change x ∈ (Function.update base i₀ p₂ j).toPolygon.boundary ℝ at hx
              by_cases hj : j = i₀
              · subst hj; rw [Function.update_self] at hx; exact hp₂ x hx
              · rw [Function.update_of_ne hj] at hx; exact hbase j hj x hx }
      exact (ih₁ hp Lp Lmid hLp (Function.update_self _ _ _) hLpo
        (fun j hj ↦ Function.update_of_ne hj _ _)).trans
        (ih₂ hp₂ Lmid Lq (Function.update_self _ _ _) hLq
          (fun j hj ↦ Function.update_of_ne hj _ _) hLqo)
  have hcomp_slab (k : ℕ) (i : Fin m) :
      ∀ x ∈ (if i.1 < k then L₂.component i else L₁.component i).toPolygon.boundary ℝ,
        4 * (i : ℝ) ≤ adaptedCoord p₀ b' x 2 ∧ adaptedCoord p₀ b' x 2 ≤ 4 * (i : ℝ) + 3 := by
    change (fun q : SimplePolygon ℝ P ↦ ∀ x ∈ q.toPolygon.boundary ℝ,
        4 * (i : ℝ) ≤ adaptedCoord p₀ b' x 2 ∧ adaptedCoord p₀ b' x 2 ≤ 4 * (i : ℝ) + 3)
      (if i.1 < k then L₂.component i else L₁.component i)
    split_ifs
    · exact hslab₂ i
    · exact hslab₁ i
  let linkAt (k : ℕ) : PolygonalLink ℝ P m :=
    { component := fun i ↦ if i.1 < k then L₂.component i else L₁.component i
      pairwiseDisjoint_boundary := fun i j hij ↦ hdisj_slab i j hij
        (hcomp_slab k i) (hcomp_slab k j) }
  have h0 : linkAt 0 = L₁ := PolygonalLink.ext (funext fun i ↦ by simp [linkAt])
  have hm : linkAt m = L₂ := PolygonalLink.ext (funext fun i ↦ by simp [linkAt, i.2])
  rw [← h0, ← hm]
  have hind : ∀ k ≤ m, LinkEquiv (linkAt 0) (linkAt k) := by
    intro k hk
    induction k with
    | zero => exact LinkEquiv.refl _
    | succ k ih =>
      refine (ih (by omega)).trans ?_
      let i₀ : Fin m := ⟨k, hk⟩
      refine hstep i₀ (fun j ↦ (linkAt k).component j)
        (fun j _ ↦ hcomp_slab k j)
        (heq i₀) (hslab₁ i₀) (linkAt k) (linkAt (k + 1))
        (by simp [linkAt, i₀]) (by simp [linkAt, i₀])
        (fun _ _ ↦ rfl) (fun j hj ↦ by
          have hne : j.1 ≠ k := fun h ↦ hj (Fin.ext h)
          simp only [linkAt]
          split_ifs with h1 h2
          · rfl
          · omega
          · omega
          · rfl)
  exact hind m le_rfl

private lemma contract_ascending_to_triangle {p₀ : P} {d : V} {b' : Basis (Fin 3) ℝ V}
    (hb' : b' 2 = d) (q : SimplePolygon ℝ P) (z₀ : ℝ)
    (h4 : 4 ≤ q.numVertices)
    (hheight : ∀ k : Fin q.numVertices,
      adaptedCoord p₀ b' (q.toPolygon k) 2 = z₀ + (k : ℝ) / (q.numVertices : ℝ))
    (hreg : q.toPolygon.IsRegularProjection ℝ (Polygon.projAlong ℝ p₀ d))
    (hclear : ∀ x ∈ q.toPolygon.edgeSet ℝ
        ⟨q.numVertices - 1, Nat.sub_lt (NeZero.pos _) one_pos⟩,
      ∀ y ∈ q.toPolygon.boundary ℝ,
        Polygon.projAlong ℝ p₀ d y = Polygon.projAlong ℝ p₀ d x → y = x) :
    ∃ (top : P) (hT : (Polygon.mk ![q.toPolygon ⟨0, by omega⟩,
        q.toPolygon ⟨1, by omega⟩, top]).IsSimple ℝ),
      adaptedCoord p₀ b' top 2 ∈ Ioo (z₀ + 1) (z₀ + 2) ∧
      AffineIndependent ℝ ![q.toPolygon ⟨0, by omega⟩, q.toPolygon ⟨1, by omega⟩, top] ∧
      SlabEquiv (adaptedCoord p₀ b') z₀ (z₀ + 3) q
        ⟨3, Polygon.mk ![q.toPolygon ⟨0, by omega⟩,
          q.toPolygon ⟨1, by omega⟩, top], hT⟩ := by
  let π := ⇑(Polygon.projAlong ℝ p₀ d)
  let M := q.numVertices
  let w0 : P := q.toPolygon ⟨0, by omega⟩
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
  have hforb_fin : (⋃ k : Fin M,
      {z : ℝ | ∃ (_ : 2 ≤ k.1), setHeight p₀ d b' w0 z ∈
        affineSpan ℝ {q.toPolygon ⟨k.1 - 1, by omega⟩, q.toPolygon k}}).Finite := by
    refine Set.finite_iUnion fun k ↦ ?_
    refine Set.Subsingleton.finite (by
      rintro z₁ ⟨hk, hz₁⟩ z₂ ⟨_, hz₂⟩
      let a := q.toPolygon ⟨k.1 - 1, by omega⟩; let c := q.toPolygon k
      rw [mem_affineSpan_pair_iff_exists_lineMap_eq] at hz₁ hz₂
      obtain ⟨t₁, ht₁⟩ := hz₁; obtain ⟨t₂, ht₂⟩ := hz₂
      have hproj : π (AffineMap.lineMap a c t₁) = π (AffineMap.lineMap a c t₂) := by
        rw [ht₁, ht₂]; dsimp only [π]
        rw [projAlong_setHeight hb', projAlong_setHeight hb']
      have hπne : π a ≠ π c := fun h ↦ by
        have hEq := hreg.eq_vertex_of_apply_eq ⟨k.1 - 1, by omega⟩
          (q.toPolygon.apply_mem_boundary ℝ k) h.symm
        exact (q.isSimple.hasNondegenerateEdges ⟨k.1 - 1, by omega⟩) (by
          have hrot : finRotate M ⟨k.1 - 1, by omega⟩ = k := Fin.ext (by
            rw [finRotate_val_of_lt ⟨k.1 - 1, by omega⟩ (by dsimp; omega)]; dsimp; omega)
          rw [hrot]; exact hEq.symm)
      have ht : t₁ = t₂ := by
        have hlin := Polygon.projAlong_eq_projAlong_iff.mp hproj
        by_contra hne
        have hsub : AffineMap.lineMap a c t₁ -ᵥ AffineMap.lineMap a c t₂ =
            (t₁ - t₂) • (c -ᵥ a) := by
          rw [AffineMap.lineMap_apply, AffineMap.lineMap_apply,
            vadd_vsub_vadd_cancel_right, sub_smul]
        obtain ⟨r, hr⟩ := hlin
        have hca : ((t₁ - t₂)⁻¹ * r) • d = c -ᵥ a := by
          rw [hsub] at hr
          calc ((t₁ - t₂)⁻¹ * r) • d
              = (t₁ - t₂)⁻¹ • (r • d) := by rw [smul_smul]
            _ = (t₁ - t₂)⁻¹ • ((t₁ - t₂) • (c -ᵥ a)) := by rw [hr]
            _ = c -ᵥ a := inv_smul_smul₀ (sub_ne_zero.mpr hne) _
        exact hπne (Polygon.projAlong_eq_projAlong_iff.mpr ⟨(t₁ - t₂)⁻¹ * r, hca⟩).symm
      have hEq := ht₁.symm.trans (ht ▸ ht₂)
      have hz := congrArg (fun x ↦ adaptedCoord p₀ b' x 2) hEq
      simpa [adaptedCoord_setHeight hb'] using hz)
  obtain ⟨zTop, hzTopI, hzTop_clear⟩ :=
    ((Set.Ioo_infinite (by linarith : z₀ + 1 < z₀ + 2)).sdiff hforb_fin).nonempty
  let top : P := setHeight p₀ d b' w0 zTop
  have htop_h : adaptedCoord p₀ b' top 2 = zTop := by simp [top, adaptedCoord_setHeight hb']
  have htop_proj : π top = π w0 := projAlong_setHeight hb' w0 zTop
  have hvert_slab (j : Fin M) :
      z₀ ≤ adaptedCoord p₀ b' (q.toPolygon j) 2 ∧
        adaptedCoord p₀ b' (q.toPolygon j) 2 < z₀ + 1 := by
    rw [hheight j]
    have h1 : 0 ≤ (j : ℝ) / (M : ℝ) := by positivity
    have h2 : (j : ℝ) / (M : ℝ) < 1 := (div_lt_one hMpos).mpr (by exact_mod_cast j.2)
    constructor <;> linarith
  -- Sub-step 3a: insert `top` on closing edge `last`
  let last : Fin M := ⟨M - 1, by omega⟩
  have hlast_rot : finRotate M last = ⟨0, by omega⟩ := finRotate_last_eq_zero (by omega)
  have hΔ_top : q.toPolygon.IsDeltaMove ℝ last top := by
    have hind : AffineIndependent ℝ ![q.toPolygon last, q.toPolygon (finRotate M last), top] := by
      rw [hlast_rot]
      have hne_lw : q.toPolygon last ≠ w0 := by
        have hnd := q.isSimple.hasNondegenerateEdges last
        rw [hlast_rot] at hnd
        exact hnd
      refine affineIndependent_of_ne_of_mem_of_mem_of_notMem hne_lw
        (left_mem_affineSpan_pair _ _ _) (right_mem_affineSpan_pair _ _ _) fun hmem ↦ ?_
      rw [mem_affineSpan_pair_iff_exists_lineMap_eq] at hmem
      obtain ⟨t, ht⟩ := hmem
      have hproj : π (AffineMap.lineMap (q.toPolygon last) w0 t) = π w0 := by
        rw [ht, htop_proj]
      have hπne : π (q.toPolygon last) ≠ π w0 := fun h ↦
        hne_lw (hreg.eq_vertex_of_apply_eq ⟨0, by omega⟩
          (q.toPolygon.apply_mem_boundary ℝ last) h)
      have ht1 : t = 1 := by
        by_contra ht1
        obtain ⟨r, hr⟩ := Polygon.projAlong_eq_projAlong_iff.mp hproj
        have hsub : AffineMap.lineMap (q.toPolygon last) w0 t -ᵥ w0 =
            (1 - t) • (q.toPolygon last -ᵥ w0) := by
          rw [AffineMap.lineMap_vsub_right, ← neg_vsub_eq_vsub_rev, smul_neg, ← neg_smul,
            neg_sub]
        rw [hsub] at hr
        exact hπne (Polygon.projAlong_eq_projAlong_iff.mpr ⟨(1 - t)⁻¹ * r, by
          calc ((1 - t)⁻¹ * r) • d = (1 - t)⁻¹ • (r • d) := by rw [smul_smul]
            _ = (1 - t)⁻¹ • ((1 - t) • (q.toPolygon last -ᵥ w0)) := by rw [hr]
            _ = q.toPolygon last -ᵥ w0 := inv_smul_smul₀ (sub_ne_zero.mpr (Ne.symm ht1)) _⟩)
      rw [ht1, AffineMap.lineMap_apply_one] at ht
      have hz := congrArg (fun x ↦ adaptedCoord p₀ b' x 2) ht
      rw [htop_h, hheight ⟨0, by omega⟩] at hz
      simp only [Nat.cast_zero, zero_div, add_zero] at hz
      linarith [hzTopI.1]
    refine ⟨hind, fun k hk x ⟨hxk, hxT⟩ ↦ ?_⟩
    -- Project `x` to closing edge `last`
    have hx_proj : ∃ u ∈ Icc (0 : ℝ) 1, π x = π (q.toPolygon.edgePath ℝ last u) := by
      obtain ⟨wt, hwt_sum, hwt01, rfl⟩ := hxT
      have hwt_sum3 : wt 0 + wt 1 + wt 2 = 1 := by simpa [Fin.sum_univ_three] using hwt_sum
      have hmap := Finset.map_affineCombination Finset.univ
        (⟨_, hind⟩ : Affine.Triangle ℝ P).points wt hwt_sum (adaptedCoord p₀ b').toAffineMap
      rw [Finset.affineCombination_eq_linear_combination _ _ _ hwt_sum] at hmap
      have htop01 := (projAlong_eq_iff_adaptedCoord hb' top w0).mp htop_proj
      refine ⟨wt 1 + wt 2,
        ⟨by linarith [(hwt01 1).1, (hwt01 2).1], by linarith [(hwt01 0).1]⟩,
        (projAlong_eq_iff_adaptedCoord hb' _ _).mpr ?_⟩
      have hcoord : ∀ idx : Fin 3, adaptedCoord p₀ b'
          (Finset.univ.affineCombination ℝ
            (⟨_, hind⟩ : Affine.Triangle ℝ P).points wt) idx =
            wt 0 * adaptedCoord p₀ b' (q.toPolygon last) idx +
            wt 1 * adaptedCoord p₀ b' w0 idx +
            wt 2 * adaptedCoord p₀ b' top idx := fun idx ↦ by
        have hc := congrFun hmap idx
        change adaptedCoord p₀ b' _ idx = _ at hc
        rw [hc]
        simp [Fin.sum_univ_three, hlast_rot, w0]
      constructor
      · rw [hcoord 0, htop01.1, Polygon.edgePath, hlast_rot, adaptedCoord_lineMap,
          AffineMap.lineMap_apply_module]
        change _ = (1 - (wt 1 + wt 2)) * adaptedCoord p₀ b' (q.toPolygon last) 0 +
          (wt 1 + wt 2) * adaptedCoord p₀ b' w0 0
        linear_combination (adaptedCoord p₀ b' (q.toPolygon last) 0) * hwt_sum3
      · rw [hcoord 1, htop01.2, Polygon.edgePath, hlast_rot, adaptedCoord_lineMap,
          AffineMap.lineMap_apply_module]
        change _ = (1 - (wt 1 + wt 2)) * adaptedCoord p₀ b' (q.toPolygon last) 1 +
          (wt 1 + wt 2) * adaptedCoord p₀ b' w0 1
        linear_combination (adaptedCoord p₀ b' (q.toPolygon last) 1) * hwt_sum3
    obtain ⟨u, hu, hux⟩ := hx_proj
    have hx_eq : x = q.toPolygon.edgePath ℝ last u :=
      hclear _ (Polygon.edgePath_mem_edgeSet last hu) x (Set.mem_iUnion.mpr ⟨k, hxk⟩) hux
    have hmem_last : x ∈ q.toPolygon.edgeSet ℝ last :=
      hx_eq ▸ Polygon.edgePath_mem_edgeSet last hu
    rcases q.isSimple.eq_vertex_of_mem_edgeSet hk hxk hmem_last with ⟨_, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr rfl
  -- Sub-step 3b: downward induction `k = M - 1` down to `1`
  let prefixPoly (k : ℕ) (hk : k < M) : Polygon P (k + 2) :=
    ⟨fun j ↦ if hj : j.1 ≤ k then q.toPolygon ⟨j.1, by omega⟩ else top⟩
  have hMeq : M + 1 = M - 1 + 2 := by omega
  have hpref_last_vert : ∀ j : Fin (M - 1 + 2),
      prefixPoly (M - 1) (by omega) j =
        (q.deltaMove last top hΔ_top).toPolygon (Fin.cast hMeq.symm j) := by
    intro j
    change (if hj : j.1 ≤ M - 1 then q.toPolygon ⟨j.1, by omega⟩ else top) =
      (q.toPolygon.insertVertex last top) (Fin.cast hMeq.symm j)
    by_cases hj : j.1 ≤ M - 1
    · simp only [hj, ↓reduceDIte]
      have hcast : Fin.cast hMeq.symm j = last.succ.succAbove ⟨j.1, by omega⟩ := Fin.ext (by
        have hlt : (⟨j.1, by omega⟩ : Fin M).castSucc < last.succ := by
          simp [Fin.lt_def, last]; omega
        simp [Fin.succAbove_of_castSucc_lt _ _ hlt])
      rw [hcast, Polygon.insertVertex_apply_succAbove]
    · simp only [hj, ↓reduceDIte]
      have hcast : Fin.cast hMeq.symm j = last.succ := Fin.ext (by
        have := j.2; simp [last]; omega)
      rw [hcast, Polygon.insertVertex_apply_succ_self]
  have hse_top :
      SlabEquiv (adaptedCoord p₀ b') z₀ (z₀ + 3) q (q.deltaMove last top hΔ_top) :=
    SlabEquiv.delta q last top hΔ_top
      (fun j ↦ by
        rw [hΔ_top.triangle_points]
        fin_cases j
        · exact (hvert_slab last).1
        · exact (hvert_slab (finRotate M last)).1
        · dsimp; rw [htop_h]; linarith [hzTopI.1])
      (fun j ↦ by
        rw [hΔ_top.triangle_points]
        fin_cases j
        · dsimp; linarith [(hvert_slab last).2]
        · dsimp; linarith [(hvert_slab (finRotate M last)).2]
        · dsimp; rw [htop_h]; linarith [hzTopI.2])
  have hdown : ∀ (k : ℕ) (hk : k < M), 1 ≤ k → ∀ (hsimp : (prefixPoly k hk).IsSimple ℝ),
      ∃ h1 : (prefixPoly 1 (by omega)).IsSimple ℝ,
        SlabEquiv (adaptedCoord p₀ b') z₀ (z₀ + 3)
          ⟨k + 2, prefixPoly k hk, hsimp⟩
          ⟨3, prefixPoly 1 (by omega), h1⟩ := by
    intro k
    induction k with
    | zero => intro _ h1; omega
    | succ k ih =>
      intro hk _ hsimp
      by_cases hk0 : k = 0
      · subst hk0; exact ⟨hsimp, SlabEquiv.refl _⟩
      · have hk1 : 1 ≤ k := by omega
        let prev := prefixPoly k (by omega)
        let idx : Fin (k + 2) := ⟨k, by omega⟩
        let wk : P := q.toPolygon ⟨k, by omega⟩
        let wk1 : P := q.toPolygon ⟨k + 1, hk⟩
        have hidx_rot : finRotate (k + 2) idx = ⟨k + 1, by omega⟩ := Fin.ext (by
          rw [finRotate_val_of_lt idx (by dsimp [idx]; omega)])
        have hprev_idx : prev idx = wk := by simp [prev, prefixPoly, idx, wk]
        have hprev_rot : prev (finRotate (k + 2) idx) = top := by
          rw [hidx_rot]; simp [prev, prefixPoly]
        have hins : prev.insertVertex idx wk1 = prefixPoly (k + 1) hk := by
          refine polygon_ext fun j ↦ ?_
          change prev.insertVertex idx wk1 j =
            if hj : j.1 ≤ k + 1 then q.toPolygon ⟨j.1, by omega⟩ else top
          by_cases hj : j.1 = k + 1
          · have hj_eq : j = idx.succ := Fin.ext (by simp [idx, hj])
            rw [hj_eq, Polygon.insertVertex_apply_succ_self]
            have hle : idx.succ.1 ≤ k + 1 := by simp [idx]
            simp only [hle, ↓reduceDIte]
            simp [wk1, idx]
          · by_cases hlt : j.1 ≤ k
            · have hj_eq : j = idx.succ.succAbove ⟨j.1, by omega⟩ := Fin.ext (by
                have hlt' : (⟨j.1, by omega⟩ : Fin (k + 2)).castSucc < idx.succ := by
                  simp [Fin.lt_def, idx]; omega
                simp [Fin.succAbove_of_castSucc_lt _ _ hlt'])
              rw [hj_eq, Polygon.insertVertex_apply_succAbove]
              have hval : (idx.succ.succAbove ⟨j.1, by omega⟩ : Fin (k + 3)).1 = j.1 := by
                rw [← hj_eq]
              have hle : (idx.succ.succAbove ⟨j.1, by omega⟩ : Fin (k + 3)).1 ≤ k + 1 := by
                rw [hval]; omega
              simp only [hle, ↓reduceDIte, prev, prefixPoly, hlt]
              congr 1; exact Fin.ext hval.symm
            · have hj_val : j.1 = k + 2 := by have := j.2; omega
              have hj_eq : j = idx.succ.succAbove ⟨k + 1, by omega⟩ := Fin.ext (by
                rw [Fin.succAbove_of_le_castSucc _ _ (by simp [idx])]
                simp [hj_val])
              rw [hj_eq, Polygon.insertVertex_apply_succAbove]
              have hnotle :
                  ¬ (idx.succ.succAbove ⟨k + 1, by omega⟩ : Fin (k + 3)).1 ≤ k + 1 := by
                rw [← hj_eq]; omega
              simp only [hnotle, ↓reduceDIte, prev, prefixPoly]
              simp
        have hΔ_step : prev.IsDeltaMove ℝ idx wk1 := by
          have hind : AffineIndependent ℝ ![prev idx, prev (finRotate (k + 2) idx), wk1] := by
            rw [hprev_idx, hprev_rot]
            have hne_kk1 : wk ≠ wk1 := by
              have hrot : finRotate M ⟨k, by omega⟩ = ⟨k + 1, hk⟩ := Fin.ext (by
                rw [finRotate_val_of_lt ⟨k, by omega⟩ hk])
              have hnd := q.isSimple.hasNondegenerateEdges ⟨k, by omega⟩
              rw [hrot] at hnd
              exact hnd
            have hnotmem : top ∉ affineSpan ℝ {wk, wk1} := fun hm ↦ hzTop_clear
              (Set.mem_iUnion.mpr ⟨⟨k + 1, hk⟩,
                ⟨by dsimp; omega, by simpa [top, wk, wk1] using hm⟩⟩)
            have hind' : AffineIndependent ℝ ![wk, wk1, top] :=
              affineIndependent_of_ne_of_mem_of_mem_of_notMem hne_kk1
                (left_mem_affineSpan_pair _ _ _) (right_mem_affineSpan_pair _ _ _) hnotmem
            convert hind'.comp_embedding (Equiv.swap (1 : Fin 3) 2).toEmbedding using 1
            ext r; fin_cases r <;> rfl
          refine ⟨hind, fun j hj x ⟨hxj, hxT⟩ ↦ ?_⟩
          have hTcoord : ∃ w : Fin 3 → ℝ, (∀ r, 0 ≤ w r) ∧ w 0 + w 1 + w 2 = 1 ∧
              adaptedCoord p₀ b' x =
                w 0 • adaptedCoord p₀ b' wk + w 1 • adaptedCoord p₀ b' top +
                  w 2 • adaptedCoord p₀ b' wk1 := by
            obtain ⟨wt, hwt_sum, hwt01, rfl⟩ := hxT
            refine ⟨wt, fun r ↦ (hwt01 r).1, by simpa [Fin.sum_univ_three] using hwt_sum, ?_⟩
            have hmap := Finset.map_affineCombination Finset.univ
              (⟨_, hind⟩ : Affine.Triangle ℝ P).points wt hwt_sum
              (adaptedCoord p₀ b').toAffineMap
            change (adaptedCoord p₀ b').toAffineMap
              (Finset.univ.affineCombination ℝ _ wt) = _
            rw [hmap, Finset.affineCombination_eq_linear_combination _ _ _ hwt_sum,
              Fin.sum_univ_three]
            simp only [Function.comp_apply, AffineEquiv.coe_toAffineMap, hprev_idx, hprev_rot]
            rfl
          obtain ⟨w, hw0, hw1, hwx⟩ := hTcoord
          have hzk : adaptedCoord p₀ b' wk 2 = z₀ + (k : ℝ) / (M : ℝ) :=
            hheight ⟨k, by omega⟩
          have hzk1 : adaptedCoord p₀ b' wk1 2 = z₀ + ((k + 1 : ℕ) : ℝ) / (M : ℝ) :=
            hheight ⟨k + 1, hk⟩
          have hlt1 : (k : ℝ) / (M : ℝ) < ((k + 1 : ℕ) : ℝ) / (M : ℝ) :=
            div_lt_div_of_pos_right (by exact_mod_cast Nat.lt_succ_self k) hMpos
          have hlt2 : z₀ + (k : ℝ) / (M : ℝ) < zTop := by
            have := (hvert_slab ⟨k, by omega⟩).2; rw [hheight] at this; linarith [hzTopI.1]
          have hxz_ge : z₀ + (k : ℝ) / (M : ℝ) ≤ adaptedCoord p₀ b' x 2 := by
            have hx2 := congrFun hwx 2
            simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hzk, htop_h, hzk1] at hx2
            have hdiff : adaptedCoord p₀ b' x 2 - (z₀ + (k : ℝ) / (M : ℝ)) =
                w 1 * (zTop - (z₀ + (k : ℝ) / (M : ℝ))) +
                w 2 * (((k + 1 : ℕ) : ℝ) / (M : ℝ) - (k : ℝ) / (M : ℝ)) := by
              rw [hx2]; linear_combination (z₀ + (k : ℝ) / (M : ℝ)) * hw1
            have h1 : 0 ≤ w 1 * (zTop - (z₀ + (k : ℝ) / (M : ℝ))) :=
              mul_nonneg (hw0 1) (by linarith)
            have h2 : 0 ≤ w 2 * (((k + 1 : ℕ) : ℝ) / (M : ℝ) - (k : ℝ) / (M : ℝ)) :=
              mul_nonneg (hw0 2) (by linarith)
            linarith
          by_cases hjk : j.1 < k
          · have hj_rot : finRotate (k + 2) j = ⟨j.1 + 1, by omega⟩ := Fin.ext (by
              rw [finRotate_val_of_lt j (by omega)])
            obtain ⟨u, hu, rfl⟩ := hxj
            have hxj2 : adaptedCoord p₀ b' (prev.edgePath ℝ j u) 2 ≤
                z₀ + (k : ℝ) / (M : ℝ) := by
              rw [Polygon.edgePath, adaptedCoord_lineMap, AffineMap.lineMap_apply_module]
              simp only [smul_eq_mul]
              have h1 : adaptedCoord p₀ b' (prev j) 2 = z₀ + (j.1 : ℝ) / (M : ℝ) := by
                simp [prev, prefixPoly, hjk.le, hheight, M]
              have h2 : adaptedCoord p₀ b' (prev (finRotate (k + 2) j)) 2 =
                  z₀ + ((j.1 + 1 : ℕ) : ℝ) / (M : ℝ) := by
                rw [hj_rot]; simp [prev, prefixPoly, show j.1 + 1 ≤ k by omega, hheight, M]
              rw [h1, h2]
              have hle1 : (j.1 : ℝ) / (M : ℝ) ≤ (k : ℝ) / (M : ℝ) :=
                div_le_div_of_nonneg_right (by exact_mod_cast hjk.le) hMpos.le
              have hle2 : ((j.1 + 1 : ℕ) : ℝ) / (M : ℝ) ≤ (k : ℝ) / (M : ℝ) :=
                div_le_div_of_nonneg_right
                  (by exact_mod_cast (show j.1 + 1 ≤ k by omega)) hMpos.le
              nlinarith [hu.1, hu.2]
            have hx2_eq : adaptedCoord p₀ b' (prev.edgePath ℝ j u) 2 =
                z₀ + (k : ℝ) / (M : ℝ) :=
              le_antisymm hxj2 hxz_ge
            have hx2 := congrFun hwx 2
            simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hzk, htop_h, hzk1] at hx2
            have hdiff : w 1 * (zTop - (z₀ + (k : ℝ) / (M : ℝ))) +
                w 2 * (((k + 1 : ℕ) : ℝ) / (M : ℝ) - (k : ℝ) / (M : ℝ)) = 0 := by
              rw [Polygon.edgePath] at hx2_eq
              rw [hx2_eq] at hx2
              linear_combination -hx2 - (z₀ + (k : ℝ) / (M : ℝ)) * hw1
            have h1nn : 0 ≤ w 1 * (zTop - (z₀ + (k : ℝ) / (M : ℝ))) :=
              mul_nonneg (hw0 1) (by linarith)
            have h2nn : 0 ≤ w 2 * (((k + 1 : ℕ) : ℝ) / (M : ℝ) - (k : ℝ) / (M : ℝ)) :=
              mul_nonneg (hw0 2) (by linarith)
            have hw1_zero : w 1 = 0 := by
              have hprod : w 1 * (zTop - (z₀ + (k : ℝ) / (M : ℝ))) = 0 := by linarith
              exact (mul_eq_zero.mp hprod).resolve_right (by linarith)
            have hw2_zero : w 2 = 0 := by
              have hprod :
                  w 2 * (((k + 1 : ℕ) : ℝ) / (M : ℝ) - (k : ℝ) / (M : ℝ)) = 0 := by
                linarith
              exact (mul_eq_zero.mp hprod).resolve_right (by linarith)
            have hw0_one : w 0 = 1 := by linarith
            left
            apply (adaptedCoord p₀ b').injective
            rw [hwx, hw0_one, hw1_zero, hw2_zero, hprev_idx]
            simp
          · have hj_val : j.1 = k + 1 := by
              have := j.2; have : j.1 ≠ k := fun h ↦ hj (Fin.ext h); omega
            have hj_eq : j = ⟨k + 1, by omega⟩ := Fin.ext hj_val
            have hj_rot : finRotate (k + 2) j = ⟨0, by omega⟩ := by
              have hlast := finRotate_last_eq_zero (n := k + 2) (by omega)
              convert hlast using 2
              exact hj_eq
            obtain ⟨u, hu, rfl⟩ := hxj
            have hxj_proj : π (prev.edgePath ℝ j u) = π w0 := by
              rw [projAlong_eq_iff_adaptedCoord hb']
              have h1 : prev j = top := by rw [hj_eq]; simp [prev, prefixPoly]
              have h2 : prev (finRotate (k + 2) j) = w0 := by
                rw [hj_rot]; simp [prev, prefixPoly, w0]
              have ht0 : adaptedCoord p₀ b' top 0 = adaptedCoord p₀ b' w0 0 :=
                ((projAlong_eq_iff_adaptedCoord hb' top w0).mp htop_proj).1
              have ht1 : adaptedCoord p₀ b' top 1 = adaptedCoord p₀ b' w0 1 :=
                ((projAlong_eq_iff_adaptedCoord hb' top w0).mp htop_proj).2
              constructor
              · rw [Polygon.edgePath, adaptedCoord_lineMap, AffineMap.lineMap_apply_module]
                simp only [h1, h2, smul_eq_mul, ht0]
                ring
              · rw [Polygon.edgePath, adaptedCoord_lineMap, AffineMap.lineMap_apply_module]
                simp only [h1, h2, smul_eq_mul, ht1]
                ring
            by_cases hw1_one : w 1 = 1
            · have hw0_zero : w 0 = 0 := by linarith [hw0 0, hw0 2]
              have hw2_zero : w 2 = 0 := by linarith [hw0 0, hw0 2]
              right; rw [mem_singleton_iff]
              apply (adaptedCoord p₀ b').injective
              rw [hwx, hw0_zero, hw1_one, hw2_zero, hprev_rot]
              simp
            · have hw02_pos : 0 < w 0 + w 2 := by
                have : w 1 < 1 := lt_of_le_of_ne (by linarith [hw0 0, hw0 2]) hw1_one
                linarith
              let t : ℝ := w 2 / (w 0 + w 2)
              have htI : t ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg (hw0 2) hw02_pos.le,
                (div_le_one hw02_pos).mpr (by linarith [hw0 0])⟩
              let x' := q.toPolygon.edgePath ℝ ⟨k, by omega⟩ t
              have hx'_proj : π x' = π w0 := by
                rw [projAlong_eq_iff_adaptedCoord hb']
                have hrot_k : finRotate q.numVertices ⟨k, by omega⟩ = ⟨k + 1, hk⟩ :=
                  Fin.ext (by rw [finRotate_val_of_lt ⟨k, by omega⟩ hk])
                have hx0 := congrFun hwx 0; have hx1 := congrFun hwx 1
                have hp01 := (projAlong_eq_iff_adaptedCoord hb' _ _).mp hxj_proj
                have htop01 := (projAlong_eq_iff_adaptedCoord hb' _ _).mp htop_proj
                rw [Polygon.edgePath] at hp01
                simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hp01.1, htop01.1] at hx0
                simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hp01.2, htop01.2] at hx1
                simp only [x', Polygon.edgePath, hrot_k, adaptedCoord_lineMap,
                  AffineMap.lineMap_apply_module, smul_eq_mul, t]
                have h1t : 1 - w 2 / (w 0 + w 2) = w 0 / (w 0 + w 2) := by
                  field_simp [hw02_pos.ne']; ring
                rw [h1t]
                constructor
                · apply mul_right_cancel₀ hw02_pos.ne'
                  have hlhs : (w 0 / (w 0 + w 2) * adaptedCoord p₀ b' wk 0 +
                      w 2 / (w 0 + w 2) * adaptedCoord p₀ b' wk1 0) * (w 0 + w 2) =
                      w 0 * adaptedCoord p₀ b' wk 0 + w 2 * adaptedCoord p₀ b' wk1 0 := by
                    field_simp [hw02_pos.ne']
                  change (w 0 / (w 0 + w 2) * adaptedCoord p₀ b' wk 0 +
                      w 2 / (w 0 + w 2) * adaptedCoord p₀ b' wk1 0) * (w 0 + w 2) =
                    adaptedCoord p₀ b' w0 0 * (w 0 + w 2)
                  rw [hlhs]
                  linear_combination -hx0 - adaptedCoord p₀ b' w0 0 * hw1
                · apply mul_right_cancel₀ hw02_pos.ne'
                  have hlhs : (w 0 / (w 0 + w 2) * adaptedCoord p₀ b' wk 1 +
                      w 2 / (w 0 + w 2) * adaptedCoord p₀ b' wk1 1) * (w 0 + w 2) =
                      w 0 * adaptedCoord p₀ b' wk 1 + w 2 * adaptedCoord p₀ b' wk1 1 := by
                    field_simp [hw02_pos.ne']
                  change (w 0 / (w 0 + w 2) * adaptedCoord p₀ b' wk 1 +
                      w 2 / (w 0 + w 2) * adaptedCoord p₀ b' wk1 1) * (w 0 + w 2) =
                    adaptedCoord p₀ b' w0 1 * (w 0 + w 2)
                  rw [hlhs]
                  linear_combination -hx1 - adaptedCoord p₀ b' w0 1 * hw1
              have hx'_eq : x' = w0 :=
                hreg.eq_vertex_of_apply_eq ⟨0, by omega⟩
                  (Polygon.mem_boundary_iff.mpr ⟨⟨k, by omega⟩, t, htI, rfl⟩) hx'_proj
              have hne_k0 : (⟨k, by omega⟩ : Fin M) ≠ ⟨0, by omega⟩ := fun h ↦ by
                have := congrArg Fin.val h; dsimp at this; omega
              have hw0_mem0 : w0 ∈ q.toPolygon.edgeSet ℝ ⟨0, by omega⟩ :=
                ⟨0, ⟨le_rfl, zero_le_one⟩, by simp [w0]⟩
              rcases q.isSimple.eq_vertex_of_mem_edgeSet hne_k0
                  (hx'_eq ▸ Polygon.edgePath_mem_edgeSet ⟨k, by omega⟩ htI)
                  hw0_mem0 with ⟨hrot, _⟩ | ⟨hrot, hpt⟩
              · have hrot_k : (finRotate M ⟨k, by omega⟩ : ℕ) = k + 1 :=
                  finRotate_val_of_lt ⟨k, by omega⟩ hk
                have hv := congrArg Fin.val hrot
                rw [hrot_k] at hv; dsimp at hv; omega
              · have hrot0 : (finRotate M ⟨0, by omega⟩ : ℕ) = 1 :=
                  finRotate_val_of_lt ⟨0, by omega⟩ (by dsimp; omega)
                have hk1_eq : k = 1 := by
                  have hv := congrArg Fin.val hrot
                  rw [hrot0] at hv; dsimp at hv; omega
                have hnd := q.isSimple.hasNondegenerateEdges ⟨0, by omega⟩
                have hrot_0 : finRotate M ⟨0, by omega⟩ = ⟨1, by omega⟩ := Fin.ext hrot0
                rw [hrot_0] at hnd
                have hpt' : q.toPolygon ⟨0, by omega⟩ = q.toPolygon ⟨1, by omega⟩ := by
                  simpa [w0, hk1_eq] using hpt
                exact False.elim (hnd hpt')
        have hprev_simp : prev.IsSimple ℝ :=
          hΔ_step.isSimple_of_isSimple_insertVertex (hins.symm ▸ hsimp)
        let spPrev : SimplePolygon ℝ P := ⟨k + 2, prev, hprev_simp⟩
        have hse_step : SlabEquiv (adaptedCoord p₀ b') z₀ (z₀ + 3) spPrev
            (spPrev.deltaMove idx wk1 hΔ_step) :=
          SlabEquiv.delta spPrev idx wk1 hΔ_step
            (fun r ↦ by
              rw [hΔ_step.triangle_points]
              fin_cases r
              · dsimp [spPrev]; rw [hprev_idx]; exact (hvert_slab ⟨k, by omega⟩).1
              · dsimp [spPrev]; rw [hprev_rot, htop_h]; linarith [hzTopI.1]
              · exact (hvert_slab ⟨k + 1, hk⟩).1)
            (fun r ↦ by
              rw [hΔ_step.triangle_points]
              fin_cases r
              · dsimp [spPrev]; rw [hprev_idx]; linarith [(hvert_slab ⟨k, by omega⟩).2]
              · dsimp [spPrev]; rw [hprev_rot, htop_h]; linarith [hzTopI.2]
              · dsimp; linarith [(hvert_slab ⟨k + 1, hk⟩).2])
        have hsp_eq : spPrev.deltaMove idx wk1 hΔ_step =
            ⟨k + 1 + 2, prefixPoly (k + 1) hk, hsimp⟩ :=
          simplePolygon_ext rfl fun j ↦ by
            have hj := congrArg (fun p ↦ p j) hins
            exact hj
        rw [hsp_eq] at hse_step
        obtain ⟨h1, hse_rest⟩ := ih (by omega) hk1 hprev_simp
        exact ⟨h1, hse_step.symm.trans hse_rest⟩
  have hpref_last_simp : (prefixPoly (M - 1) (by omega)).IsSimple ℝ :=
    isSimple_of_cast hMeq hpref_last_vert (q.deltaMove last top hΔ_top).isSimple
  obtain ⟨h1, hse_down⟩ := hdown (M - 1) (by omega) (by omega) hpref_last_simp
  have hsp_last_eq : (q.deltaMove last top hΔ_top) =
      ⟨M - 1 + 2, prefixPoly (M - 1) (by omega), hpref_last_simp⟩ :=
    simplePolygon_ext hMeq fun j ↦
      Eq.trans (congrArg _ (Fin.ext rfl)) (hpref_last_vert (Fin.cast hMeq j)).symm
  have hpref1_eq : prefixPoly 1 (by omega) =
      Polygon.mk ![q.toPolygon ⟨0, by omega⟩, q.toPolygon ⟨1, by omega⟩, top] :=
    polygon_ext fun j ↦ by fin_cases j <;> simp [prefixPoly]
  have hT_simp : (Polygon.mk ![q.toPolygon ⟨0, by omega⟩,
      q.toPolygon ⟨1, by omega⟩, top]).IsSimple ℝ := hpref1_eq ▸ h1
  have hT_ind : AffineIndependent ℝ
      ![q.toPolygon ⟨0, by omega⟩, q.toPolygon ⟨1, by omega⟩, top] := by
    have h01 : q.toPolygon ⟨0, by omega⟩ ≠ q.toPolygon ⟨1, by omega⟩ := by
      have hrot : finRotate M ⟨0, by omega⟩ = ⟨1, by omega⟩ := Fin.ext (by
        rw [finRotate_val_of_lt ⟨0, by omega⟩ (by dsimp; omega)])
      have hnd := q.isSimple.hasNondegenerateEdges ⟨0, by omega⟩
      rw [hrot] at hnd
      exact hnd
    refine affineIndependent_of_ne_of_mem_of_mem_of_notMem h01
      (left_mem_affineSpan_pair _ _ _) (right_mem_affineSpan_pair _ _ _) fun hm ↦ ?_
    rw [mem_affineSpan_pair_iff_exists_lineMap_eq] at hm
    obtain ⟨t, ht⟩ := hm
    have hproj : π (AffineMap.lineMap (q.toPolygon ⟨0, by omega⟩)
        (q.toPolygon ⟨1, by omega⟩) t) = π w0 := by rw [ht, htop_proj]
    have hπne : π (q.toPolygon ⟨0, by omega⟩) ≠ π (q.toPolygon ⟨1, by omega⟩) :=
      fun h ↦ h01 (hreg.eq_vertex_of_apply_eq ⟨0, by omega⟩
        (q.toPolygon.apply_mem_boundary ℝ ⟨1, by omega⟩) h.symm).symm
    have ht0 : t = 0 := by
      by_contra ht0
      obtain ⟨r, hr⟩ := Polygon.projAlong_eq_projAlong_iff.mp hproj
      rw [AffineMap.lineMap_vsub_left] at hr
      exact hπne (Polygon.projAlong_eq_projAlong_iff.mpr ⟨t⁻¹ * r, by
        calc (t⁻¹ * r) • d = t⁻¹ • (r • d) := by rw [smul_smul]
          _ = t⁻¹ • (t • (q.toPolygon ⟨1, by omega⟩ -ᵥ
                q.toPolygon ⟨0, by omega⟩)) := by rw [hr]
          _ = q.toPolygon ⟨1, by omega⟩ -ᵥ q.toPolygon ⟨0, by omega⟩ :=
              inv_smul_smul₀ ht0 _⟩).symm
    rw [ht0, AffineMap.lineMap_apply_zero] at ht
    have hz := congrArg (fun x ↦ adaptedCoord p₀ b' x 2) ht
    rw [htop_h, hheight ⟨0, by omega⟩] at hz
    simp only [Nat.cast_zero, zero_div, add_zero] at hz
    linarith [hzTopI.1]
  have hsp1_eq : (⟨3, prefixPoly 1 (by omega), h1⟩ : SimplePolygon ℝ P) =
      ⟨3, Polygon.mk ![q.toPolygon ⟨0, by omega⟩,
        q.toPolygon ⟨1, by omega⟩, top], hT_simp⟩ :=
    simplePolygon_ext rfl fun j ↦ by
      simpa [Fin.cast_refl] using congrArg (fun p ↦ p j) hpref1_eq
  exact ⟨top, hT_simp, by rw [htop_h]; exact hzTopI, hT_ind,
    (hse_top.trans (hsp_last_eq ▸ hse_down)).trans (hsp1_eq ▸ SlabEquiv.refl _)⟩

private lemma isSimple_triangle {a b c : P} (h : AffineIndependent ℝ ![a, b, c]) :
    (Polygon.mk ![a, b, c]).IsSimple ℝ := by
  have hli : LinearIndependent ℝ ![b -ᵥ a, c -ᵥ a] := by
    convert ((affineIndependent_iff_linearIndependent_vsub ℝ _ (0 : Fin 3)).mp h).comp
      ![⟨1, by decide⟩, ⟨2, by decide⟩] (by decide) using 1
    ext r; fin_cases r <;> rfl
  have hcoeff : ∀ r₁ s₁ r₂ s₂ : ℝ,
      r₁ • (b -ᵥ a) + s₁ • (c -ᵥ a) = r₂ • (b -ᵥ a) + s₂ • (c -ᵥ a) →
      r₁ = r₂ ∧ s₁ = s₂ := by
    intro r₁ s₁ r₂ s₂ heq
    have h0 : (r₁ - r₂) • (b -ᵥ a) + (s₁ - s₂) • (c -ᵥ a) = 0 := by
      rw [sub_smul, sub_smul]
      have hsub := sub_eq_zero.mpr heq
      simpa [sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using hsub
    have hlin := Fintype.linearIndependent_iff.mp hli ![r₁ - r₂, s₁ - s₂]
      (by simpa [Fin.sum_univ_two] using h0)
    exact ⟨sub_eq_zero.mp (hlin 0), sub_eq_zero.mp (hlin 1)⟩
  refine ⟨fun k ↦ h.injective.ne (by fin_cases k <;> decide),
    fun k₁ k₂ x hne hx₁ hx₂ ↦ ?_⟩
  obtain ⟨s, -, rfl⟩ := hx₁
  obtain ⟨t, -, hst⟩ := hx₂
  have hvsub : AffineMap.lineMap ((Polygon.mk ![a, b, c]) k₁)
        ((Polygon.mk ![a, b, c]) (finRotate 3 k₁)) s -ᵥ a =
      AffineMap.lineMap ((Polygon.mk ![a, b, c]) k₂)
        ((Polygon.mk ![a, b, c]) (finRotate 3 k₂)) t -ᵥ a := congrArg (· -ᵥ a) hst.symm
  have hbc : c -ᵥ b = (c -ᵥ a) - (b -ᵥ a) := (vsub_sub_vsub_cancel_right c b a).symm
  have hedge0 (u : ℝ) :
      AffineMap.lineMap a b u -ᵥ a = u • (b -ᵥ a) + (0 : ℝ) • (c -ᵥ a) := by
    rw [AffineMap.lineMap_vsub_left, zero_smul, add_zero]
  have hedge1 (u : ℝ) : AffineMap.lineMap b c u -ᵥ a =
      (1 - u) • (b -ᵥ a) + u • (c -ᵥ a) := by
    rw [AffineMap.lineMap_apply, vadd_vsub_assoc, hbc, smul_sub, sub_smul, one_smul]; abel
  have hedge2 (u : ℝ) : AffineMap.lineMap c a u -ᵥ a =
      (0 : ℝ) • (b -ᵥ a) + (1 - u) • (c -ᵥ a) := by
    rw [AffineMap.lineMap_vsub_right, ← neg_vsub_eq_vsub_rev, smul_neg, ← neg_smul, neg_sub,
      zero_smul, zero_add]
  fin_cases k₁ <;> fin_cases k₂
  · exact absurd rfl hne
  · change AffineMap.lineMap a b s -ᵥ a = AffineMap.lineMap b c t -ᵥ a at hvsub
    rw [hedge0, hedge1] at hvsub
    obtain ⟨hs, ht0⟩ := hcoeff s 0 (1 - t) t hvsub
    have hs1 : s = 1 := by linarith
    exact Or.inl ⟨by decide, by simp [hs1]⟩
  · change AffineMap.lineMap a b s -ᵥ a = AffineMap.lineMap c a t -ᵥ a at hvsub
    rw [hedge0, hedge2] at hvsub
    obtain ⟨hs0, _⟩ := hcoeff s 0 0 (1 - t) hvsub
    exact Or.inr ⟨by decide, by simp [hs0]⟩
  · change AffineMap.lineMap b c s -ᵥ a = AffineMap.lineMap a b t -ᵥ a at hvsub
    rw [hedge1, hedge0] at hvsub
    obtain ⟨_, hs0⟩ := hcoeff (1 - s) s t 0 hvsub
    exact Or.inr ⟨by decide, by simp [hs0]⟩
  · exact absurd rfl hne
  · change AffineMap.lineMap b c s -ᵥ a = AffineMap.lineMap c a t -ᵥ a at hvsub
    rw [hedge1, hedge2] at hvsub
    obtain ⟨h1s, _⟩ := hcoeff (1 - s) s 0 (1 - t) hvsub
    have hs1 : s = 1 := by linarith
    exact Or.inl ⟨by decide, by simp [hs1]⟩
  · change AffineMap.lineMap c a s -ᵥ a = AffineMap.lineMap a b t -ᵥ a at hvsub
    rw [hedge2, hedge0] at hvsub
    obtain ⟨_, h1s⟩ := hcoeff 0 (1 - s) t 0 hvsub
    have hs1 : s = 1 := by linarith
    exact Or.inl ⟨by decide, by simp [hs1]⟩
  · change AffineMap.lineMap c a s -ᵥ a = AffineMap.lineMap b c t -ᵥ a at hvsub
    rw [hedge2, hedge1] at hvsub
    obtain ⟨h1t, hst'⟩ := hcoeff 0 (1 - s) (1 - t) t hvsub
    have hs0 : s = 0 := by linarith
    exact Or.inr ⟨by decide, by simp [hs0]⟩
  · exact absurd rfl hne

private lemma slabEquiv_triangle_replace_first {p₀ : P} (b' : Basis (Fin 3) ℝ V) {lo hi : ℝ}
    {a b c d : P} (hind : AffineIndependent ℝ ![a, b, c, d])
    (hslab : ∀ x ∈ ({a, b, c, d} : Set P),
      lo ≤ adaptedCoord p₀ b' x 2 ∧ adaptedCoord p₀ b' x 2 ≤ hi) :
    let h1 : AffineIndependent ℝ ![a, b, c] := by
      convert hind.comp_embedding (Fin.castLEOrderEmb (by decide : 3 ≤ 4)).toEmbedding using 1
      ext r; fin_cases r <;> rfl
    let h2 : AffineIndependent ℝ ![d, b, c] := by
      convert hind.comp_embedding ⟨![3, 1, 2], by decide⟩ using 1
      ext r; fin_cases r <;> rfl
    SlabEquiv (adaptedCoord p₀ b') lo hi
      ⟨3, Polygon.mk ![a, b, c], isSimple_triangle h1⟩
      ⟨3, Polygon.mk ![d, b, c], isSimple_triangle h2⟩ := by
  intro h1 h2
  let T1 : SimplePolygon ℝ P := ⟨3, Polygon.mk ![a, b, c], isSimple_triangle h1⟩
  let T2 : SimplePolygon ℝ P := ⟨3, Polygon.mk ![d, b, c], isSimple_triangle h2⟩
  have hli_a : LinearIndependent ℝ ![b -ᵥ a, c -ᵥ a, d -ᵥ a] := by
    convert ((affineIndependent_iff_linearIndependent_vsub ℝ _ (0 : Fin 4)).mp hind).comp
      ![⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩] (by decide) using 1
    ext r; fin_cases r <;> rfl
  have hli_d : LinearIndependent ℝ ![a -ᵥ d, b -ᵥ d, c -ᵥ d] := by
    convert ((affineIndependent_iff_linearIndependent_vsub ℝ _ (3 : Fin 4)).mp hind).comp
      ![⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩] (by decide) using 1
    ext r; fin_cases r <;> rfl
  have hΔ1 : T1.toPolygon.IsDeltaMove ℝ 2 d := by
    have hind1 : AffineIndependent ℝ ![T1.toPolygon 2, T1.toPolygon (finRotate 3 2), d] := by
      convert hind.comp_embedding ⟨![2, 0, 3], by decide⟩ using 1
      ext r; fin_cases r <;> rfl
    refine ⟨hind1, fun k hk x ⟨hxk, hxT⟩ ↦ ?_⟩
    have hcomb : ∃ w : Fin 3 → ℝ, w 0 + w 1 + w 2 = 1 ∧
        x -ᵥ a = w 0 • (c -ᵥ a) + w 2 • (d -ᵥ a) := by
      obtain ⟨wt, hwt_sum, -, rfl⟩ := hxT
      refine ⟨wt, by simpa [Fin.sum_univ_three] using hwt_sum, ?_⟩
      rw [Finset.affineCombination_eq_weightedVSubOfPoint_vadd_of_sum_eq_one _ _ _ hwt_sum a,
        vadd_vsub, Finset.weightedVSubOfPoint_apply]
      simp [Fin.sum_univ_three, T1]
    obtain ⟨w, -, hxw⟩ := hcomb
    have hk' : k = 0 ∨ k = 1 := by
      fin_cases k
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact absurd rfl hk
    rcases hk' with rfl | rfl
    · obtain ⟨s, -, rfl⟩ := hxk
      have hlin : (-s) • (b -ᵥ a) + w 0 • (c -ᵥ a) + w 2 • (d -ᵥ a) = 0 := by
        have hx1 : AffineMap.lineMap (T1.toPolygon 0) (T1.toPolygon (finRotate 3 0)) s -ᵥ a =
            s • (b -ᵥ a) := by
          simp [T1, AffineMap.lineMap_vsub_left]
        rw [hx1] at hxw
        rw [neg_smul, hxw]; abel
      have h0 : -s = 0 := by
        have := Fintype.linearIndependent_iff.mp hli_a ![-s, w 0, w 2]
          (by simpa [Fin.sum_univ_three, add_assoc] using hlin) 0
        simpa using this
      have hs : s = 0 := by linarith
      right; simp [T1, hs]
    · obtain ⟨s, -, rfl⟩ := hxk
      have hlin :
          (1 - s) • (b -ᵥ a) + (s - w 0) • (c -ᵥ a) + (-w 2) • (d -ᵥ a) = 0 := by
        have hx1 : AffineMap.lineMap (T1.toPolygon 1) (T1.toPolygon (finRotate 3 1)) s -ᵥ a =
            (1 - s) • (b -ᵥ a) + s • (c -ᵥ a) := by
          change AffineMap.lineMap b c s -ᵥ a = (1 - s) • (b -ᵥ a) + s • (c -ᵥ a)
          rw [AffineMap.lineMap_apply, vadd_vsub_assoc, sub_smul, one_smul]
          have hcb : c -ᵥ b = (c -ᵥ a) - (b -ᵥ a) := (vsub_sub_vsub_cancel_right c b a).symm
          rw [hcb, smul_sub]; abel
        rw [hx1] at hxw
        have hsub := sub_eq_zero.mpr hxw
        rw [sub_smul, one_smul] at hsub
        rw [sub_smul, sub_smul, one_smul, neg_smul]
        simpa [sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using hsub
      have h0 : 1 - s = 0 := by
        have := Fintype.linearIndependent_iff.mp hli_a ![1 - s, s - w 0, -w 2]
          (by simpa [Fin.sum_univ_three, add_assoc] using hlin) 0
        simpa using this
      have hs : s = 1 := by linarith
      left; simp [T1, hs]
  have hΔ2 : T2.toPolygon.IsDeltaMove ℝ 0 a := by
    have hind2 : AffineIndependent ℝ ![T2.toPolygon 0, T2.toPolygon (finRotate 3 0), a] := by
      convert hind.comp_embedding ⟨![3, 1, 0], by decide⟩ using 1
      ext r; fin_cases r <;> rfl
    refine ⟨hind2, fun k hk x ⟨hxk, hxT⟩ ↦ ?_⟩
    have hcomb : ∃ w : Fin 3 → ℝ, w 0 + w 1 + w 2 = 1 ∧
        x -ᵥ d = w 1 • (b -ᵥ d) + w 2 • (a -ᵥ d) := by
      obtain ⟨wt, hwt_sum, -, rfl⟩ := hxT
      refine ⟨wt, by simpa [Fin.sum_univ_three] using hwt_sum, ?_⟩
      rw [Finset.affineCombination_eq_weightedVSubOfPoint_vadd_of_sum_eq_one _ _ _ hwt_sum d,
        vadd_vsub, Finset.weightedVSubOfPoint_apply]
      simp [Fin.sum_univ_three, T2]
    obtain ⟨w, -, hxw⟩ := hcomb
    have hk' : k = 1 ∨ k = 2 := by
      fin_cases k
      · exact absurd rfl hk
      · exact Or.inl rfl
      · exact Or.inr rfl
    rcases hk' with rfl | rfl
    · obtain ⟨s, -, rfl⟩ := hxk
      have hlin : (-w 2) • (a -ᵥ d) + (1 - s - w 1) • (b -ᵥ d) + s • (c -ᵥ d) = 0 := by
        have hx1 : AffineMap.lineMap (T2.toPolygon 1) (T2.toPolygon (finRotate 3 1)) s -ᵥ d =
            (1 - s) • (b -ᵥ d) + s • (c -ᵥ d) := by
          change AffineMap.lineMap b c s -ᵥ d = (1 - s) • (b -ᵥ d) + s • (c -ᵥ d)
          rw [AffineMap.lineMap_apply, vadd_vsub_assoc, sub_smul, one_smul]
          have hcb : c -ᵥ b = (c -ᵥ d) - (b -ᵥ d) := (vsub_sub_vsub_cancel_right c b d).symm
          rw [hcb, smul_sub]; abel
        rw [hx1] at hxw
        rw [sub_smul, neg_smul]
        have := sub_eq_zero.mpr hxw
        simpa [sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using this
      have h0 : s = 0 := by
        have := Fintype.linearIndependent_iff.mp hli_d ![-w 2, 1 - s - w 1, s]
          (by simpa [Fin.sum_univ_three, add_assoc] using hlin) 2
        simpa using this
      right; simp [T2, h0]
    · obtain ⟨s, -, rfl⟩ := hxk
      have hlin : (-w 2) • (a -ᵥ d) + (-w 1) • (b -ᵥ d) + (1 - s) • (c -ᵥ d) = 0 := by
        have hx1 : AffineMap.lineMap (T2.toPolygon 2) (T2.toPolygon (finRotate 3 2)) s -ᵥ d =
            (1 - s) • (c -ᵥ d) := by
          change AffineMap.lineMap c d s -ᵥ d = (1 - s) • (c -ᵥ d)
          rw [AffineMap.lineMap_vsub_right, ← neg_vsub_eq_vsub_rev, smul_neg, ← neg_smul,
            neg_sub]
        rw [hx1] at hxw
        rw [neg_smul, neg_smul]
        have := sub_eq_zero.mpr hxw
        simpa [sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using this
      have h0 : 1 - s = 0 := by
        have := Fintype.linearIndependent_iff.mp hli_d ![-w 2, -w 1, 1 - s]
          (by simpa [Fin.sum_univ_three, add_assoc] using hlin) 2
        simpa using this
      have hs : s = 1 := by linarith
      left; simp [T2, hs]
  have hQeq : T1.deltaMove 2 d hΔ1 = (T2.deltaMove 0 a hΔ2).rotate :=
    simplePolygon_ext rfl fun j ↦ by
      fin_cases j <;> simp [SimplePolygon.deltaMove_toPolygon, SimplePolygon.rotate_toPolygon,
        Polygon.rotate_apply, Polygon.insertVertex_apply, T1, T2]
  have hse1 : SlabEquiv (adaptedCoord p₀ b') lo hi T1 (T1.deltaMove 2 d hΔ1) :=
    SlabEquiv.delta T1 2 d hΔ1
      (fun r ↦ by rw [hΔ1.triangle_points]; fin_cases r <;> exact (hslab _ (by simp [T1])).1)
      (fun r ↦ by rw [hΔ1.triangle_points]; fin_cases r <;> exact (hslab _ (by simp [T1])).2)
  have hse2 : SlabEquiv (adaptedCoord p₀ b') lo hi T2 (T2.deltaMove 0 a hΔ2) :=
    SlabEquiv.delta T2 0 a hΔ2
      (fun r ↦ by rw [hΔ2.triangle_points]; fin_cases r <;> exact (hslab _ (by simp [T2])).1)
      (fun r ↦ by rw [hΔ2.triangle_points]; fin_cases r <;> exact (hslab _ (by simp [T2])).2)
  exact hse1.trans ((hQeq ▸ (SlabEquiv.rotate (T2.deltaMove 0 a hΔ2)).symm).trans hse2.symm)

private lemma exists_momentCurve_affineIndependent {p₀ : P} (b' : Basis (Fin 3) ℝ V)
    (i : ℕ) {a b c : P} (h : AffineIndependent ℝ ![a, b, c]) :
    ∃ k : Fin 4,
      let t : ℝ := ((k.1 : ℝ) + 1) / 5
      AffineIndependent ℝ
        ![a, b, c, (adaptedCoord p₀ b').symm
          ![3 * (i : ℝ) + t, t ^ 2, 4 * (i : ℝ) + 2 + t ^ 3]] := by
  let γ (k : Fin 4) : P :=
    let t : ℝ := ((k.1 : ℝ) + 1) / 5
    (adaptedCoord p₀ b').symm ![3 * (i : ℝ) + t, t ^ 2, 4 * (i : ℝ) + 2 + t ^ 3]
  by_contra hall
  push Not at hall
  have hmem : ∀ k : Fin 4, γ k ∈ affineSpan ℝ {a, b, c} := by
    intro k
    by_contra hnot
    refine hall k ?_
    have hli2 : LinearIndependent ℝ ![b -ᵥ a, c -ᵥ a] := by
      convert ((affineIndependent_iff_linearIndependent_vsub ℝ _ (0 : Fin 3)).mp h).comp
        ![⟨1, by decide⟩, ⟨2, by decide⟩] (by decide) using 1
      ext r; fin_cases r <;> rfl
    have hli3 : LinearIndependent ℝ ![b -ᵥ a, c -ᵥ a, γ k -ᵥ a] := by
      rw [Fintype.linearIndependent_iff]
      intro g hg
      have hsum : g 0 • (b -ᵥ a) + g 1 • (c -ᵥ a) + g 2 • (γ k -ᵥ a) = 0 := by
        simpa [Fin.sum_univ_three, add_assoc] using hg
      have hg2 : g 2 = 0 := by
        by_contra hg2
        have hba : b -ᵥ a ∈ (affineSpan ℝ ({a, b, c} : Set P)).direction :=
          AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ _ (by simp))
            (subset_affineSpan ℝ _ (by simp))
        have hca : c -ᵥ a ∈ (affineSpan ℝ ({a, b, c} : Set P)).direction :=
          AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ _ (by simp))
            (subset_affineSpan ℝ _ (by simp))
        have hγa : γ k -ᵥ a =
            (-(g 2)⁻¹ * g 0) • (b -ᵥ a) + (-(g 2)⁻¹ * g 1) • (c -ᵥ a) := by
          have h1 : g 2 • (γ k -ᵥ a) = -(g 0 • (b -ᵥ a) + g 1 • (c -ᵥ a)) :=
            eq_neg_of_add_eq_zero_right hsum
          calc γ k -ᵥ a = (g 2)⁻¹ • (g 2 • (γ k -ᵥ a)) := by rw [inv_smul_smul₀ hg2]
            _ = (g 2)⁻¹ • (-(g 0 • (b -ᵥ a) + g 1 • (c -ᵥ a))) := by rw [h1]
            _ = (-(g 2)⁻¹ * g 0) • (b -ᵥ a) + (-(g 2)⁻¹ * g 1) • (c -ᵥ a) := by
              rw [smul_neg, smul_add, neg_add, smul_smul, smul_smul, neg_mul, neg_mul,
                neg_smul, neg_smul]
        have hmem_dir : γ k -ᵥ a ∈ (affineSpan ℝ ({a, b, c} : Set P)).direction := by
          rw [hγa]
          exact Submodule.add_mem _ (Submodule.smul_mem _ _ hba) (Submodule.smul_mem _ _ hca)
        have hmem_span : γ k ∈ affineSpan ℝ ({a, b, c} : Set P) := by
          rw [← vsub_vadd (γ k) a]
          exact AffineSubspace.vadd_mem_of_mem_direction hmem_dir
            (subset_affineSpan ℝ _ (by simp))
        exact hnot hmem_span
      have hsum2 : g 0 • (b -ᵥ a) + g 1 • (c -ᵥ a) = 0 := by
        simpa [hg2] using hsum
      have hg01 : ∀ r : Fin 2, ![g 0, g 1] r = 0 :=
        Fintype.linearIndependent_iff.mp hli2 ![g 0, g 1]
          (by simpa [Fin.sum_univ_two] using hsum2)
      intro r; fin_cases r
      · exact hg01 0
      · exact hg01 1
      · exact hg2
    rw [affineIndependent_iff_linearIndependent_vsub ℝ _ (0 : Fin 4)]
    let e : Fin 3 ≃ {x : Fin 4 // x ≠ 0} :=
      { toFun := ![⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩]
        invFun := fun x ↦ ⟨x.1.1 - 1, by
          have := x.1.2; have : x.1.1 ≠ 0 := fun h ↦ x.2 (Fin.ext h); omega⟩
        left_inv := fun r ↦ by fin_cases r <;> rfl
        right_inv := fun ⟨x, hx⟩ ↦ by fin_cases x <;> first | exact absurd rfl hx | rfl }
    refine (linearIndependent_equiv e).mp ?_
    convert hli3 using 1
    ext r; fin_cases r <;> rfl
  -- All 4 points `γ 0, γ 1, γ 2, γ 3` lie in the 2-dimensional plane `affineSpan ℝ {a, b, c}`
  let S := (affineSpan ℝ ({a, b, c} : Set P)).direction
  have hv_mem (j : Fin 3) : γ j.succ -ᵥ γ 0 ∈ S :=
    AffineSubspace.vsub_mem_direction (hmem j.succ) (hmem 0)
  have hdet : Matrix.det (Matrix.of fun r (j : Fin 3) ↦
      adaptedCoord p₀ b' (γ j.succ) r - adaptedCoord p₀ b' (γ 0) r) ≠ 0 := by
    simp only [Matrix.det_fin_three, Matrix.of_apply, γ, AffineEquiv.apply_symm_apply]
    norm_num
  have hli_v :
      LinearIndependent ℝ (fun j : Fin 3 ↦ (⟨γ j.succ -ᵥ γ 0, hv_mem j⟩ : S)) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg j
    have hval : ∑ l : Fin 3, g l • (γ l.succ -ᵥ γ 0) = 0 := congrArg Subtype.val hg
    have hcoord : ∀ r : Fin 3, ∑ l : Fin 3, g l *
        (adaptedCoord p₀ b' (γ l.succ) r - adaptedCoord p₀ b' (γ 0) r) = 0 := by
      intro r
      have h0 : b'.repr (∑ l : Fin 3, g l • (γ l.succ -ᵥ γ 0)) r = 0 := by rw [hval]; simp
      rw [Fin.sum_univ_three] at h0 ⊢
      simp only [map_add, map_smul, Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul] at h0
      have hterm (l : Fin 3) : b'.repr (γ l.succ -ᵥ γ 0) r =
          adaptedCoord p₀ b' (γ l.succ) r - adaptedCoord p₀ b' (γ 0) r := by
        rw [← vsub_sub_vsub_cancel_right (γ l.succ) (γ 0) p₀, map_sub, Finsupp.coe_sub,
          Pi.sub_apply, ← adaptedCoord_apply p₀ b', ← adaptedCoord_apply p₀ b']
      rw [← hterm 0, ← hterm 1, ← hterm 2]
      exact h0
    have hmul : (Matrix.of fun r (l : Fin 3) ↦
        adaptedCoord p₀ b' (γ l.succ) r - adaptedCoord p₀ b' (γ 0) r).mulVec g = 0 := by
      ext r; simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply]
      simpa [mul_comm] using hcoord r
    have hg0 : g = 0 := Matrix.eq_zero_of_mulVec_eq_zero hdet hmul
    exact congrFun hg0 j
  have h3_le : 3 ≤ Module.finrank ℝ S := by
    have := hli_v.fintype_card_le_finrank
    simpa using this
  have hS_le : Module.finrank ℝ S ≤ 2 := by
    have hdir : S = LinearMap.range (Fintype.linearCombination ℝ ![b -ᵥ a, c -ᵥ a]) := by
      rw [Fintype.range_linearCombination]
      dsimp only [S]
      rw [direction_affineSpan, vectorSpan_def]
      refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
      · rintro _ ⟨x, hx, y, hy, rfl⟩
        have hx' : x -ᵥ a ∈ Submodule.span ℝ (Set.range ![b -ᵥ a, c -ᵥ a]) := by
          rcases hx with rfl | rfl | rfl
          · simp
          · exact Submodule.subset_span ⟨0, rfl⟩
          · exact Submodule.subset_span ⟨1, rfl⟩
        have hy' : y -ᵥ a ∈ Submodule.span ℝ (Set.range ![b -ᵥ a, c -ᵥ a]) := by
          rcases hy with rfl | rfl | rfl
          · simp
          · exact Submodule.subset_span ⟨0, rfl⟩
          · exact Submodule.subset_span ⟨1, rfl⟩
        dsimp only
        rw [← vsub_sub_vsub_cancel_right x y a]
        exact Submodule.sub_mem _ hx' hy'
      · rintro _ ⟨idx, rfl⟩
        fin_cases idx
        · exact Submodule.subset_span ⟨b, by simp, a, by simp, rfl⟩
        · exact Submodule.subset_span ⟨c, by simp, a, by simp, rfl⟩
    rw [hdir]
    exact (LinearMap.finrank_range_le _).trans (by simp)
  omega

/-- **Ascending lift and unknotting to a crossing-free link**: every `m`-component polygonal link
`L` in a `3`-dimensional real affine space with regular projection along a nonzero direction `d`
admits a vertical ascending lift `L'` and a crossing-free `m`-component polygonal unlink `U` (both
with regular projections along `d`) such that `L` and `L'` have simultaneously planar oriented
PD-codes, `LinkEquiv L' U`, and `U` has empty double-point locus under
`Polygon.projAlong ℝ p₀ d`. -/
theorem exists_ascending_lift_linkEquiv_crossingFree {m : ℕ} (L : PolygonalLink ℝ P m)
    (p₀ : P) (d : V) (hd : d ≠ 0)
    (hπ : IsRegularProjectionLink L (Polygon.projAlong ℝ p₀ d)) (b : Basis (Fin 3) ℝ V) :
    ∃ (L' U : PolygonalLink ℝ P m)
      (hπ' : IsRegularProjectionLink L' (Polygon.projAlong ℝ p₀ d)),
      IsRegularProjectionLink U (Polygon.projAlong ℝ p₀ d) ∧
      ((L.toOrientedPDCode p₀ d hπ b).toPDCode.IsPlanar ↔
        (L'.toOrientedPDCode p₀ d hπ' b).toPDCode.IsPlanar) ∧
      LinkEquiv L' U ∧
      U.doublePoints ℝ (Polygon.projAlong ℝ p₀ d) = ∅ := by
  obtain ⟨b', hb'⟩ := exists_basis_two_eq hd b
  obtain ⟨L', hπ', hplanar, h4, hheight, hclear⟩ := exists_ascending_lift L hb' hπ b
  let γ (i : Fin m) (k : Fin 4) : P :=
    let t : ℝ := ((k.1 : ℝ) + 1) / 5
    (adaptedCoord p₀ b').symm ![3 * (i : ℝ) + t, t ^ 2, 4 * (i : ℝ) + 2 + t ^ 3]
  have hγ_slab (i : Fin m) (k : Fin 4) :
      4 * (i : ℝ) ≤ adaptedCoord p₀ b' (γ i k) 2 ∧
      adaptedCoord p₀ b' (γ i k) 2 ≤ 4 * (i : ℝ) + 3 := by
    simp only [γ, AffineEquiv.apply_symm_apply, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    have ht0 : 0 ≤ (((k.1 : ℝ) + 1) / 5) := by positivity
    have ht1 : (((k.1 : ℝ) + 1) / 5) ≤ 1 := by
      have : (k.1 : ℝ) ≤ 3 := by exact_mod_cast Nat.le_of_lt_succ k.2
      linarith
    have hc0 : 0 ≤ (((k.1 : ℝ) + 1) / 5) ^ 3 := by positivity
    have hc1 : (((k.1 : ℝ) + 1) / 5) ^ 3 ≤ 1 := pow_le_one₀ ht0 ht1
    constructor <;> linarith
  have hcomp_move : ∀ i : Fin m,
      ∃ (k₀ k₁ k₂ : Fin 4) (hU : AffineIndependent ℝ ![γ i k₂, γ i k₀, γ i k₁]),
        k₀ ≠ k₁ ∧ k₀ ≠ k₂ ∧ k₁ ≠ k₂ ∧
        SlabEquiv (adaptedCoord p₀ b') (4 * (i : ℝ)) (4 * (i : ℝ) + 3) (L'.component i)
          ⟨3, Polygon.mk ![γ i k₂, γ i k₀, γ i k₁], isSimple_triangle hU⟩ := by
    intro i
    obtain ⟨top, hT, htopI, hind0, hse0⟩ :=
      contract_ascending_to_triangle hb' (L'.component i) (4 * (i : ℝ)) (h4 i) (hheight i)
        (hπ'.component_regular i) (hclear i)
    let w0 := (L'.component i).toPolygon ⟨0, by have := h4 i; omega⟩
    let w1 := (L'.component i).toPolygon ⟨1, by have := h4 i; omega⟩
    have hw_slab (x : P) (hx : x = w0 ∨ x = w1 ∨ x = top) :
        4 * (i : ℝ) ≤ adaptedCoord p₀ b' x 2 ∧
          adaptedCoord p₀ b' x 2 ≤ 4 * (i : ℝ) + 3 := by
      rcases hx with rfl | rfl | rfl
      · rw [hheight i ⟨0, _⟩]; simp
      · rw [hheight i ⟨1, _⟩]
        have hM : (4 : ℝ) ≤ ((L'.component i).numVertices : ℝ) := by exact_mod_cast h4 i
        have h1 : (1 : ℝ) / ((L'.component i).numVertices : ℝ) ≤ 1 :=
          (div_le_one (by linarith)).mpr (by linarith)
        have h0 : 0 ≤ (1 : ℝ) / ((L'.component i).numVertices : ℝ) := by positivity
        simp only [Nat.cast_one]; constructor <;> linarith
      · exact ⟨by linarith [htopI.1], by linarith [htopI.2]⟩
    -- Replace w0 → γ i k₀
    obtain ⟨k₀, hind1⟩ := exists_momentCurve_affineIndependent b' i.1 hind0
    have hse1 := slabEquiv_triangle_replace_first b' hind1 (fun x hx ↦ by
      rcases hx with rfl | rfl | rfl | rfl
      · exact hw_slab _ (Or.inl rfl)
      · exact hw_slab _ (Or.inr (Or.inl rfl))
      · exact hw_slab _ (Or.inr (Or.inr rfl))
      · exact hγ_slab i k₀)
    have h1a_ind : AffineIndependent ℝ ![γ i k₀, w1, top] := by
      convert hind1.comp_embedding ⟨![3, 1, 2], by decide⟩ using 1
      ext r; fin_cases r <;> rfl
    have h1_ind : AffineIndependent ℝ ![w1, top, γ i k₀] := by
      convert hind1.comp_embedding ⟨![1, 2, 3], by decide⟩ using 1
      ext r; fin_cases r <;> rfl
    have hrot1 :
        (⟨3, Polygon.mk ![γ i k₀, w1, top], isSimple_triangle h1a_ind⟩ :
          SimplePolygon ℝ P).rotate =
        ⟨3, Polygon.mk ![w1, top, γ i k₀], isSimple_triangle h1_ind⟩ :=
      simplePolygon_ext rfl fun r ↦ by
        fin_cases r <;> simp [SimplePolygon.rotate_toPolygon, Polygon.rotate_apply]
    -- Replace w1 → γ i k₁
    obtain ⟨k₁, hind2⟩ := exists_momentCurve_affineIndependent b' i.1 h1_ind
    have hk01 : k₀ ≠ k₁ := fun h ↦ by
      subst h
      exact hind2.injective.ne (a₁ := 2) (a₂ := 3) (by decide) rfl
    have hse2 := slabEquiv_triangle_replace_first b' hind2 (fun x hx ↦ by
      rcases hx with rfl | rfl | rfl | rfl
      · exact hw_slab _ (Or.inr (Or.inl rfl))
      · exact hw_slab _ (Or.inr (Or.inr rfl))
      · exact hγ_slab i k₀
      · exact hγ_slab i k₁)
    have h2a_ind : AffineIndependent ℝ ![γ i k₁, top, γ i k₀] := by
      convert hind2.comp_embedding ⟨![3, 1, 2], by decide⟩ using 1
      ext r; fin_cases r <;> rfl
    have h2_ind : AffineIndependent ℝ ![top, γ i k₀, γ i k₁] := by
      convert hind2.comp_embedding ⟨![1, 2, 3], by decide⟩ using 1
      ext r; fin_cases r <;> rfl
    have hrot2 :
        (⟨3, Polygon.mk ![γ i k₁, top, γ i k₀], isSimple_triangle h2a_ind⟩ :
          SimplePolygon ℝ P).rotate =
        ⟨3, Polygon.mk ![top, γ i k₀, γ i k₁], isSimple_triangle h2_ind⟩ :=
      simplePolygon_ext rfl fun r ↦ by
        fin_cases r <;> simp [SimplePolygon.rotate_toPolygon, Polygon.rotate_apply]
    -- Replace top → γ i k₂
    obtain ⟨k₂, hind3⟩ := exists_momentCurve_affineIndependent b' i.1 h2_ind
    have hk02 : k₀ ≠ k₂ := fun h ↦ by
      subst h
      exact hind3.injective.ne (a₁ := 1) (a₂ := 3) (by decide) rfl
    have hk12 : k₁ ≠ k₂ := fun h ↦ by
      subst h
      exact hind3.injective.ne (a₁ := 2) (a₂ := 3) (by decide) rfl
    have hse3 := slabEquiv_triangle_replace_first b' hind3 (fun x hx ↦ by
      rcases hx with rfl | rfl | rfl | rfl
      · exact hw_slab _ (Or.inr (Or.inr rfl))
      · exact hγ_slab i k₀
      · exact hγ_slab i k₁
      · exact hγ_slab i k₂)
    have h3_ind : AffineIndependent ℝ ![γ i k₂, γ i k₀, γ i k₁] := by
      convert hind3.comp_embedding ⟨![3, 1, 2], by decide⟩ using 1
      ext r; fin_cases r <;> rfl
    refine ⟨k₀, k₁, k₂, h3_ind, hk01, hk02, hk12, ?_⟩
    exact hse0.trans (hse1.trans ((hrot1 ▸ SlabEquiv.rotate _).trans
      (hse2.trans ((hrot2 ▸ SlabEquiv.rotate _).trans hse3))))
  choose k₀ k₁ k₂ hUind hk01 hk02 hk12 hseU using hcomp_move
  let compU (i : Fin m) : SimplePolygon ℝ P :=
    ⟨3, Polygon.mk ![γ i (k₂ i), γ i (k₀ i), γ i (k₁ i)], isSimple_triangle (hUind i)⟩
  have hU_slab (i : Fin m) {x : P} (hx : x ∈ (compU i).toPolygon.boundary ℝ) :
      4 * (i : ℝ) ≤ adaptedCoord p₀ b' x 2 ∧
        adaptedCoord p₀ b' x 2 ≤ 4 * (i : ℝ) + 3 :=
    slab_of_vertices b' _ (fun r ↦ by fin_cases r <;> exact hγ_slab i _) hx
  have hU_x0 (i : Fin m) {x : P} (hx : x ∈ (compU i).toPolygon.boundary ℝ) :
      3 * (i : ℝ) < adaptedCoord p₀ b' x 0 ∧
        adaptedCoord p₀ b' x 0 < 3 * (i : ℝ) + 1 := by
    obtain ⟨r, u, hu, rfl⟩ := Polygon.mem_boundary_iff.mp hx
    rw [Polygon.edgePath, adaptedCoord_lineMap, AffineMap.lineMap_apply_module]
    simp only [smul_eq_mul]
    have hγx0 (k : Fin 4) : 3 * (i : ℝ) < adaptedCoord p₀ b' (γ i k) 0 ∧
        adaptedCoord p₀ b' (γ i k) 0 < 3 * (i : ℝ) + 1 := by
      simp only [γ, AffineEquiv.apply_symm_apply, Matrix.cons_val_zero]
      have hk0 : (0 : ℝ) < ((k.1 : ℝ) + 1) / 5 := by positivity
      have hk3 : (k.1 : ℝ) ≤ 3 := by exact_mod_cast Nat.le_of_lt_succ k.2
      constructor <;> linarith
    have hx0_v (j : Fin (compU i).numVertices) :
        3 * (i : ℝ) < adaptedCoord p₀ b' ((compU i).toPolygon j) 0 ∧
        adaptedCoord p₀ b' ((compU i).toPolygon j) 0 < 3 * (i : ℝ) + 1 := by
      fin_cases j
      · exact hγx0 (k₂ i)
      · exact hγx0 (k₀ i)
      · exact hγx0 (k₁ i)
    have h1 := hx0_v r; have h2 := hx0_v (finRotate (compU i).numVertices r)
    rcases eq_or_lt_of_le hu.1 with rfl | hu0
    · constructor <;> linarith
    · constructor <;> nlinarith [hu.2, h1.1, h1.2, h2.1, h2.2]
  let U : PolygonalLink ℝ P m :=
    { component := compU
      pairwiseDisjoint_boundary := fun i j hij ↦ Set.disjoint_left.mpr fun x hxi hxj ↦ by
        have hi := hU_x0 i hxi; have hj := hU_x0 j hxj
        rcases lt_or_gt_of_ne (fun h : i.1 = j.1 ↦ hij (Fin.ext h)) with hlt | hlt
        · have : (i.1 : ℝ) + 1 ≤ (j.1 : ℝ) := by exact_mod_cast hlt
          linarith
        · have : (j.1 : ℝ) + 1 ≤ (i.1 : ℝ) := by exact_mod_cast hlt
          linarith }
  have hL'_slab (i : Fin m) {x : P} (hx : x ∈ (L'.component i).toPolygon.boundary ℝ) :
      4 * (i : ℝ) ≤ adaptedCoord p₀ b' x 2 ∧
        adaptedCoord p₀ b' x 2 ≤ 4 * (i : ℝ) + 3 :=
    slab_of_vertices b' _ (fun r ↦ by
      rw [hheight i r]
      have hMpos : (0 : ℝ) < ((L'.component i).numVertices : ℝ) :=
        Nat.cast_pos.mpr (NeZero.pos _)
      have h1 : 0 ≤ (r : ℝ) / ((L'.component i).numVertices : ℝ) := by positivity
      have h2 : (r : ℝ) / ((L'.component i).numVertices : ℝ) < 1 :=
        (div_lt_one hMpos).mpr (by exact_mod_cast r.2)
      constructor <;> linarith) hx
  have hlink : LinkEquiv L' U := linkEquiv_of_slabEquiv b' L' U hL'_slab hU_slab hseU
  -- Show `projAlong ℝ p₀ d` is injective on `U.support`
  have hinj_U : InjOn (Polygon.projAlong ℝ p₀ d) U.support := by
    intro x hx y hy hxy
    obtain ⟨i, hxi⟩ := U.mem_support_iff.mp hx
    obtain ⟨j, hyj⟩ := U.mem_support_iff.mp hy
    have hxy01 := (projAlong_eq_iff_adaptedCoord hb' x y).mp hxy
    have hij : i = j := by
      by_contra hne
      have hi := hU_x0 i hxi; have hj := hU_x0 j hyj
      rw [hxy01.1] at hi
      rcases lt_or_gt_of_ne (fun h : i.1 = j.1 ↦ hne (Fin.ext h)) with hlt | hlt
      · have : (i.1 : ℝ) + 1 ≤ (j.1 : ℝ) := by exact_mod_cast hlt
        linarith
      · have : (j.1 : ℝ) + 1 ≤ (i.1 : ℝ) := by exact_mod_cast hlt
        linarith
    subst hij
    -- Both `x` and `y` lie in `affineSpan ℝ {γ i (k₂ i), γ i (k₀ i), γ i (k₁ i)}`
    have hsub_span {z : P} (hz : z ∈ (compU i).toPolygon.boundary ℝ) :
        z ∈ affineSpan ℝ {γ i (k₂ i), γ i (k₀ i), γ i (k₁ i)} := by
      obtain ⟨r, u, hu, rfl⟩ := Polygon.mem_boundary_iff.mp hz
      have h1 : (compU i).toPolygon r ∈
          affineSpan ℝ {γ i (k₂ i), γ i (k₀ i), γ i (k₁ i)} :=
        subset_affineSpan ℝ _ (by fin_cases r <;> simp [compU])
      have h2 : (compU i).toPolygon (finRotate 3 r) ∈
          affineSpan ℝ {γ i (k₂ i), γ i (k₀ i), γ i (k₁ i)} :=
        subset_affineSpan ℝ _ (by fin_cases r <;> simp [compU])
      exact AffineMap.lineMap_mem u h1 h2
    have hxy_dir : x -ᵥ y ∈
        (affineSpan ℝ {γ i (k₂ i), γ i (k₀ i), γ i (k₁ i)}).direction :=
      AffineSubspace.vsub_mem_direction (hsub_span hxi) (hsub_span hyj)
    have hdir_span : (affineSpan ℝ {γ i (k₂ i), γ i (k₀ i), γ i (k₁ i)}).direction =
        Submodule.span ℝ
          {γ i (k₀ i) -ᵥ γ i (k₂ i), γ i (k₁ i) -ᵥ γ i (k₂ i)} := by
      rw [direction_affineSpan, vectorSpan_def]
      refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
      · rintro _ ⟨p, hp, q, hq, rfl⟩
        have hp' : p -ᵥ γ i (k₂ i) ∈
            Submodule.span ℝ
              {γ i (k₀ i) -ᵥ γ i (k₂ i), γ i (k₁ i) -ᵥ γ i (k₂ i)} := by
          rcases hp with rfl | rfl | rfl
          · simp
          · exact Submodule.subset_span (by simp)
          · exact Submodule.subset_span (by simp)
        have hq' : q -ᵥ γ i (k₂ i) ∈
            Submodule.span ℝ
              {γ i (k₀ i) -ᵥ γ i (k₂ i), γ i (k₁ i) -ᵥ γ i (k₂ i)} := by
          rcases hq with rfl | rfl | rfl
          · simp
          · exact Submodule.subset_span (by simp)
          · exact Submodule.subset_span (by simp)
        dsimp only
        rw [← vsub_sub_vsub_cancel_right p q (γ i (k₂ i))]
        exact Submodule.sub_mem _ hp' hq'
      · rintro _ (rfl | rfl)
        · exact Submodule.subset_span ⟨γ i (k₀ i), by simp, γ i (k₂ i), by simp, rfl⟩
        · exact Submodule.subset_span ⟨γ i (k₁ i), by simp, γ i (k₂ i), by simp, rfl⟩
    rw [hdir_span, Submodule.mem_span_pair] at hxy_dir
    obtain ⟨r, s, hrs⟩ := hxy_dir
    let t0 : ℝ := ((k₀ i).1 + 1 : ℝ) / 5
    let t1 : ℝ := ((k₁ i).1 + 1 : ℝ) / 5
    let t2 : ℝ := ((k₂ i).1 + 1 : ℝ) / 5
    have ht02 : t0 - t2 ≠ 0 := sub_ne_zero.mpr fun h ↦ hk02 i (Fin.ext (by
      have : ((k₀ i).1 : ℝ) = ((k₂ i).1 : ℝ) := by dsimp [t0, t2] at h; linarith
      exact_mod_cast this))
    have ht12 : t1 - t2 ≠ 0 := sub_ne_zero.mpr fun h ↦ hk12 i (Fin.ext (by
      have : ((k₁ i).1 : ℝ) = ((k₂ i).1 : ℝ) := by dsimp [t1, t2] at h; linarith
      exact_mod_cast this))
    have ht01 : t0 - t1 ≠ 0 := sub_ne_zero.mpr fun h ↦ hk01 i (Fin.ext (by
      have : ((k₀ i).1 : ℝ) = ((k₁ i).1 : ℝ) := by dsimp [t0, t1] at h; linarith
      exact_mod_cast this))
    have hrepr (c : Fin 3) : b'.repr (x -ᵥ y) c =
        r * (adaptedCoord p₀ b' (γ i (k₀ i)) c - adaptedCoord p₀ b' (γ i (k₂ i)) c) +
        s * (adaptedCoord p₀ b' (γ i (k₁ i)) c - adaptedCoord p₀ b' (γ i (k₂ i)) c) := by
      rw [← hrs, map_add, map_smul, map_smul]
      simp only [Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      congr 2 <;>
        rw [← vsub_sub_vsub_cancel_right _ _ p₀, map_sub, Finsupp.coe_sub, Pi.sub_apply,
          ← adaptedCoord_apply p₀ b', ← adaptedCoord_apply p₀ b']
    have heq0 : r * (t0 - t2) + s * (t1 - t2) = 0 := by
      have h0 := hrepr 0
      have hxy0 : b'.repr (x -ᵥ y) 0 = 0 := by
        rw [← vsub_sub_vsub_cancel_right x y p₀, map_sub, Finsupp.coe_sub, Pi.sub_apply,
          ← adaptedCoord_apply p₀ b', ← adaptedCoord_apply p₀ b']
        exact sub_eq_zero.mpr hxy01.1
      rw [hxy0] at h0
      simpa [γ, t0, t1, t2] using h0.symm
    have heq1 : r * (t0 ^ 2 - t2 ^ 2) + s * (t1 ^ 2 - t2 ^ 2) = 0 := by
      have h1 := hrepr 1
      have hxy1 : b'.repr (x -ᵥ y) 1 = 0 := by
        rw [← vsub_sub_vsub_cancel_right x y p₀, map_sub, Finsupp.coe_sub, Pi.sub_apply,
          ← adaptedCoord_apply p₀ b', ← adaptedCoord_apply p₀ b']
        exact sub_eq_zero.mpr hxy01.2
      rw [hxy1] at h1
      simpa [γ, t0, t1, t2] using h1.symm
    have hr0 : r = 0 := by
      have hprod : r * ((t0 - t2) * (t0 - t1)) = 0 := by
        linear_combination heq1 - (t1 + t2) * heq0
      exact (mul_eq_zero.mp hprod).resolve_right (mul_ne_zero ht02 ht01)
    have hs0 : s = 0 := by
      rw [hr0, zero_mul, zero_add] at heq0
      exact (mul_eq_zero.mp heq0).resolve_right ht12
    rw [hr0, hs0, zero_smul, zero_smul, add_zero] at hrs
    exact vsub_eq_zero_iff_eq.mp hrs.symm
  have hπU : IsRegularProjectionLink U (Polygon.projAlong ℝ p₀ d) := by
    refine ⟨fun i ↦ ⟨fun x y z hx hy hz hxy _ ↦
        Or.inl (hinj_U (U.mem_support_iff.mpr ⟨i, hx⟩) (U.mem_support_iff.mpr ⟨i, hy⟩) hxy),
      fun k x hx hxk ↦ hinj_U (U.mem_support_iff.mpr ⟨i, hx⟩)
        (U.mem_support_iff.mpr ⟨i, (U.component i).toPolygon.apply_mem_boundary ℝ k⟩) hxk⟩,
      fun i j hij k x hx hkx ↦ Set.disjoint_left.mp (U.pairwiseDisjoint_boundary hij)
        ((U.component i).toPolygon.apply_mem_boundary ℝ k)
        ((hinj_U (U.mem_support_iff.mpr ⟨i, (U.component i).toPolygon.apply_mem_boundary ℝ k⟩)
          (U.mem_support_iff.mpr ⟨j, hx⟩) hkx) ▸ hx),
      fun x y z hx hy _ hxy _ ↦ Or.inl (hinj_U hx hy hxy)⟩
  have hdpU : U.doublePoints ℝ (Polygon.projAlong ℝ p₀ d) = ∅ := by
    ext x; simp only [PolygonalLink.mem_doublePoints, mem_empty_iff_false, iff_false, not_exists,
      not_and]
    intro hx y hy hne hxy
    exact hne (hinj_U hy hx hxy)
  exact ⟨L', U, hπ', hπU, hplanar, hlink, hdpU⟩

end PaperLib.KnotTheory
