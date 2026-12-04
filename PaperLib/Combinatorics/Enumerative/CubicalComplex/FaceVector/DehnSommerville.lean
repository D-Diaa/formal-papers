/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.CubicalComplex.FaceVector.Basic

import Mathlib.Algebra.Polynomial.BigOperators

/-!
# Cubical Dehn–Sommerville Reciprocity, Eulerian Permanence, and Manifold Witnesses

This module develops cubical Dehn–Sommerville theory for combinatorial cubical complexes under
standard Lean axioms. It proves Eulerian permanence for cube boundaries and Cartesian products,
establishes cubical Dehn–Sommerville polynomial reciprocity `F_K(-X - 2) = (-1) ^ d • F_K(X)` and
palindromic symmetry `h(d - i) = h(i)` of Hetyei's short cubical `h`-vector, and records concrete
separating examples on the hollow `3`-cube `2`-sphere, the cubical `2`-torus, and closed cubes
with boundary.

## Main results

- `PaperLib.CubicalComplex.cofaceEulerSum_cube_self`,
  `PaperLib.CubicalComplex.cofaceEulerSum_cube_of_lt`,
  `PaperLib.CubicalComplex.isEulerianCubicalManifold_cubeBoundary`: coface Euler sums on closed
  cubes and Eulerianity of `(d + 1)`-cube boundaries.
- `PaperLib.CubicalComplex.cofaceEulerSum_prod`,
  `PaperLib.CubicalComplex.IsEulerianCubicalManifold.prod`: multiplicativity of coface Euler sums
  and Cartesian product permanence for Eulerian cubical manifolds.
- `PaperLib.CubicalComplex.IsEulerianCubicalManifold.fPolynomial_comp_neg_X_sub_two`,
  `PaperLib.CubicalComplex.IsEulerianCubicalManifold.shortCubicalHPolynomial_eq_sum_X_sub_one`,
  `PaperLib.CubicalComplex.IsEulerianCubicalManifold.shortCubicalHNumber_sub_eq`: cubical
  Dehn–Sommerville polynomial reciprocity and palindromic symmetry of the short cubical `h`-vector.
- Separating spherical, toroidal, and closed-cube manifold/non-manifold examples on `Fin 1`,
  `Fin 2`, `Fin 2 ⊕ Fin 2`, and `Fin 3`.

## References

- R. M. Adin, *A new cubical h-vector*, Discrete Mathematics 157 (1996), 3–14.
  DOI: `10.1016/s0012-365x(96)83003-2`.
- E. K. Babson, L. J. Billera, and C. S. Chan, *Neighborly cubical spheres and a cubical lower
  bound conjecture*, Israel Journal of Mathematics 102 (1997), 297–315.
  DOI: `10.1007/bf02773804`.
- E. K. Babson and C. S. Chan, *Counting faces of cubical spheres modulo two*, Discrete
  Mathematics 212 (2000), 169–183. DOI: `10.1016/s0012-365x(99)00285-x`.
- N. Metropolis and G.-C. Rota, *Combinatorial Structure of the Faces of the n-Cube*, SIAM Journal
  on Applied Mathematics 35 (1978), 689–694. DOI: `10.1137/0135057`.
- G. M. Ziegler, *Lectures on Polytopes*, Graduate Texts in Mathematics, Springer, 1995.
  DOI: `10.1007/978-1-4613-8431-1`.
- B. Grünbaum, *Convex Polytopes*, Graduate Texts in Mathematics, Springer, 2003.
  DOI: `10.1007/978-1-4613-0019-9`.
- R. P. Stanley, *Enumerative Combinatorics*, Vol. 1, Cambridge Studies in Advanced Mathematics,
  Cambridge University Press, 1997. DOI: `10.1017/cbo9780511805967`.

## Tags

cubical complex, Dehn-Sommerville equations, Eulerian manifold, short cubical h-vector, f-polynomial
-/

public section

namespace PaperLib.CubicalComplex

open _root_.CubicalComplex
open Polynomial

/-! ### 1. Cubical Dehn–Sommerville reciprocity and Eulerian permanence -/

section DehnSommerville

variable {ι κ : Type*}

private lemma sum_toFinset_of_dim_eq_sum_faceCount {M : Type*} [AddCommMonoid M]
    {K : CubicalComplex ι} (hK : K.cells.Finite) {d : ℕ} (hd : ∀ c ∈ K, c.dim ≤ d)
    (g : ℕ → M) :
    ∑ c ∈ hK.toFinset, g c.dim = ∑ k ∈ Finset.range (d + 1), K.faceCount k • g k := by
  classical
  have hmaps : ∀ c ∈ hK.toFinset, c.dim ∈ Finset.range (d + 1) := fun c hc ↦
    Finset.mem_range.mpr (Nat.lt_succ_of_le (hd c (hK.mem_toFinset.mp hc)))
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [faceCount_eq_card_filter hK k, Finset.sum_congr rfl (fun c hc ↦ by
    rw [(Finset.mem_filter.mp hc).2]), Finset.sum_const]

private lemma sum_filter_le_toFinset_eq_sum_cube {M : Type*} [AddCommMonoid M]
    {K : CubicalComplex ι} (hK : K.cells.Finite) {e : Subcube ι} (heK : e ∈ K)
    (f : Subcube ι → M) [DecidablePred (fun c : Subcube ι ↦ c ≤ e)] :
    ∑ c ∈ hK.toFinset.filter (fun c ↦ c ≤ e), f c =
      ∑ c ∈ (finite_cells_cube e (K.isFiniteDim_of_mem heK)).toFinset, f c := by
  congr 1
  ext c
  simp only [Finset.mem_filter, Set.Finite.mem_toFinset, mem_cells_iff, mem_cube_iff,
    and_iff_right_iff_imp]
  exact K.mem_of_le heK

/-- In a closed cube `cube c hc`, the coface Euler sum at the top cell `c` equals `(-1) ^ c.dim`. -/
theorem cofaceEulerSum_cube_self (c : Subcube ι) (hc : c.IsFiniteDim) :
    (cube c hc).cofaceEulerSum c = (-1 : ℤ) ^ c.dim := by
  classical
  rw [cofaceEulerSum_eq_sum_filter (finite_cells_cube c hc) c]
  have hsing : (finite_cells_cube c hc).toFinset.filter (fun e ↦ c ≤ e) = {c} := by
    ext e
    simp only [Finset.mem_filter, Set.Finite.mem_toFinset, mem_cells_iff, mem_cube_iff,
      Finset.mem_singleton]
    exact ⟨fun ⟨h₁, h₂⟩ ↦ le_antisymm h₁ h₂, fun h ↦ h ▸ ⟨le_rfl, le_rfl⟩⟩
  rw [hsing, Finset.sum_singleton]

/-- In a closed cube `cube c hc`, the coface Euler sum above any proper face `a < c` vanishes. -/
theorem cofaceEulerSum_cube_of_lt {a c : Subcube ι} (hc : c.IsFiniteDim) (hac : a < c) :
    (cube c hc).cofaceEulerSum a = 0 := by
  classical
  -- Step 1: Identify the nonempty finite set `A` of coordinates free in `c` but fixed in `a`.
  have hle : a ≤ c := hac.le
  have ha_fin : a.IsFiniteDim := hc.mono hle
  let A := {i : ι // a i ≠ none ∧ c i = none}
  have hA_fin : Finite A := by
    let _ : Finite c.freeSet := hc.to_subtype
    exact Finite.of_injective (fun j : A ↦ (⟨j.1, j.2.2⟩ : c.freeSet))
      fun j₁ j₂ h ↦ Subtype.ext (congrArg (Subtype.val : c.freeSet → ι) h)
  let _ : Fintype A := Fintype.ofFinite A
  have hA_ne : (Finset.univ : Finset A).Nonempty := by
    have hnot : ¬ c.freeSet ⊆ a.freeSet := fun hsub ↦
      hac.ne (Subcube.eq_of_le_of_freeSet_eq hle
        (Set.Subset.antisymm (Subcube.freeSet_mono hle) hsub))
    obtain ⟨i, hic, hia⟩ := Set.not_subset.mp hnot
    exact ⟨⟨i, Subcube.mem_freeSet_iff.not.mp hia, Subcube.mem_freeSet_iff.mp hic⟩,
      Finset.mem_univ _⟩
  -- Step 2: Reindex `[a, c]` by subsets of `A` via `Subcube.iccOrderIsoSet`.
  rw [cofaceEulerSum_eq_sum_filter (finite_cells_cube c hc) a]
  have hbij :
      ∑ e ∈ (finite_cells_cube c hc).toFinset.filter (fun e ↦ a ≤ e), (-1 : ℤ) ^ e.dim =
        ∑ S ∈ (Finset.univ : Finset A).powerset, (-1 : ℤ) ^ (a.dim + S.card) := by
    refine Finset.sum_bij
      (fun e he ↦ ((Subcube.iccOrderIsoSet hle)
        ⟨e, (Finset.mem_filter.mp he).2,
          mem_cube_iff.mp ((finite_cells_cube c hc).mem_toFinset.mp
            (Finset.mem_filter.mp he).1)⟩).toFinset)
      (fun _ _ ↦ Finset.mem_powerset.mpr (Finset.subset_univ _))
      (fun e₁ he₁ e₂ he₂ h ↦ ?_)
      (fun S _ ↦ ?_)
      (fun e he ↦ ?_)
    · have hset : (Subcube.iccOrderIsoSet hle)
          ⟨e₁, (Finset.mem_filter.mp he₁).2,
            mem_cube_iff.mp ((finite_cells_cube c hc).mem_toFinset.mp
              (Finset.mem_filter.mp he₁).1)⟩ =
          (Subcube.iccOrderIsoSet hle)
          ⟨e₂, (Finset.mem_filter.mp he₂).2,
            mem_cube_iff.mp ((finite_cells_cube c hc).mem_toFinset.mp
              (Finset.mem_filter.mp he₂).1)⟩ := by
        simpa only [Set.coe_toFinset] using congrArg (fun T : Finset A ↦ (T : Set A)) h
      exact congrArg Subtype.val ((Subcube.iccOrderIsoSet hle).injective hset)
    · let eSub := (Subcube.iccOrderIsoSet hle).symm (S : Set A)
      refine ⟨eSub.1, Finset.mem_filter.mpr
        ⟨(finite_cells_cube c hc).mem_toFinset.mpr (mem_cube_iff.mpr eSub.2.2), eSub.2.1⟩, ?_⟩
      ext j
      rw [Set.mem_toFinset]
      change j ∈ (Subcube.iccOrderIsoSet hle) eSub ↔ j ∈ S
      rw [OrderIso.apply_symm_apply, Finset.mem_coe]
    · let eIcc : Set.Icc a c :=
        ⟨e, (Finset.mem_filter.mp he).2,
          mem_cube_iff.mp ((finite_cells_cube c hc).mem_toFinset.mp
            (Finset.mem_filter.mp he).1)⟩
      let S : Finset A := (Subcube.iccOrderIsoSet hle eIcc).toFinset
      have he_eq : e = ((Subcube.iccOrderIsoSet hle).symm (S : Set A) : Subcube ι) := by
        rw [Set.coe_toFinset]
        exact (congrArg Subtype.val ((Subcube.iccOrderIsoSet hle).symm_apply_apply eIcc)).symm
      have hdisj : Disjoint a.freeSet (Subtype.val '' (S : Set A)) := by
        rw [Set.disjoint_left]
        rintro _ hai ⟨j, _, rfl⟩
        exact j.2.1 (Subcube.mem_freeSet_iff.mp hai)
      have hdim : e.dim = a.dim + S.card := by
        conv_lhs => rw [he_eq]
        rw [Subcube.coe_iccOrderIsoSet_symm_apply, Subcube.dim_def, Subcube.freeSet_ofVertexSet,
          Set.ncard_union_eq hdisj (Subcube.isFiniteDim_iff.mp ha_fin)
            (S.finite_toSet.image _),
          ← Subcube.dim_def, Set.ncard_image_of_injective _ Subtype.val_injective,
          Set.ncard_coe_finset]
      rw [hdim]
  -- Step 3: Factor out `(-1) ^ a.dim` and cancel subsets by cardinality parity.
  rw [hbij]
  have halt :
      ∑ S ∈ (Finset.univ : Finset A).powerset, (-1 : ℤ) ^ (a.dim + S.card) =
        (-1 : ℤ) ^ a.dim * ∑ S ∈ (Finset.univ : Finset A).powerset, (-1 : ℤ) ^ S.card := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun S _ ↦ pow_add (-1 : ℤ) a.dim S.card
  rw [halt, Finset.sum_powerset_neg_one_pow_card, ite_eq_right hA_ne.ne_empty, mul_zero]

/-- The boundary `cubeBoundary c hc` of any finite-dimensional `(d + 1)`-cube `c` is an Eulerian
cubical `d`-manifold. -/
theorem isEulerianCubicalManifold_cubeBoundary {c : Subcube ι} (hc : c.IsFiniteDim) {d : ℕ}
    (hd : c.dim = d + 1) : (cubeBoundary c hc).IsEulerianCubicalManifold d := by
  refine isEulerianCubicalManifold_iff.mpr ⟨finite_cells_cubeBoundary c hc, ?_, ?_, ?_⟩
  · intro hbot
    have hv_lt : Subcube.vertex c.lowerVertex < c := by
      refine lt_of_le_of_ne (Subcube.vertex_le_iff.mpr c.lowerVertex_mem_verts) fun heq ↦ ?_
      have h0 : c.dim = 0 := heq ▸ Subcube.dim_vertex c.lowerVertex
      omega
    have hv_mem : Subcube.vertex c.lowerVertex ∈ cubeBoundary c hc :=
      mem_cubeBoundary_iff.mpr hv_lt
    rw [hbot] at hv_mem
    exact notMem_bot hv_mem
  · intro a ha
    have hlt := hc.dim_lt_of_lt (mem_cubeBoundary_iff.mp ha)
    omega
  · classical
    intro a ha
    have hac : a < c := mem_cubeBoundary_iff.mp ha
    have hzero := cofaceEulerSum_cube_of_lt hc hac
    rw [cofaceEulerSum_eq_sum_filter (finite_cells_cube c hc) a] at hzero
    rw [cofaceEulerSum_eq_sum_filter (finite_cells_cubeBoundary c hc) a]
    have hins :
        (finite_cells_cube c hc).toFinset.filter (fun e ↦ a ≤ e) =
          insert c ((finite_cells_cubeBoundary c hc).toFinset.filter (fun e ↦ a ≤ e)) := by
      ext e
      simp only [Finset.mem_filter, Set.Finite.mem_toFinset, mem_cells_iff, mem_cube_iff,
        Finset.mem_insert, mem_cubeBoundary_iff]
      refine ⟨fun ⟨hec, hae⟩ ↦ (eq_or_lt_of_le hec).elim Or.inl fun hlt ↦ Or.inr ⟨hlt, hae⟩, ?_⟩
      rintro (rfl | ⟨hlt, hae⟩)
      · exact ⟨le_rfl, hac.le⟩
      · exact ⟨hlt.le, hae⟩
    have hc_notMem :
        c ∉ (finite_cells_cubeBoundary c hc).toFinset.filter (fun e ↦ a ≤ e) := by
      simp [notMem_cubeBoundary_self c hc]
    rw [hins, Finset.sum_insert hc_notMem, hd, pow_succ] at hzero
    omega

/-- Coface Euler sums factor multiplicatively across Cartesian products of finite cubical complexes.
-/
theorem cofaceEulerSum_prod {K : CubicalComplex ι} {L : CubicalComplex κ}
    (hK : K.cells.Finite) (hL : L.cells.Finite) (c₁ : Subcube ι) (c₂ : Subcube κ) :
    (K.prod L).cofaceEulerSum (Subcube.sumEquivProd.symm (c₁, c₂)) =
      K.cofaceEulerSum c₁ * L.cofaceEulerSum c₂ := by
  classical
  have hfin₁ : {e₁ : Subcube ι | e₁ ∈ K ∧ c₁ ≤ e₁}.Finite := hK.subset fun _ h ↦ h.1
  have hfin₂ : {e₂ : Subcube κ | e₂ ∈ L ∧ c₂ ≤ e₂}.Finite := hL.subset fun _ h ↦ h.1
  have hfin :
      {e : Subcube (ι ⊕ κ) | e ∈ K.prod L ∧ Subcube.sumEquivProd.symm (c₁, c₂) ≤ e}.Finite :=
    (Finite.cells_prod hK hL).subset fun _ h ↦ h.1
  let _ : Fintype {e₁ : Subcube ι // e₁ ∈ K ∧ c₁ ≤ e₁} := hfin₁.fintype
  let _ : Fintype {e₂ : Subcube κ // e₂ ∈ L ∧ c₂ ≤ e₂} := hfin₂.fintype
  let _ :
      Fintype {e : Subcube (ι ⊕ κ) // e ∈ K.prod L ∧ Subcube.sumEquivProd.symm (c₁, c₂) ≤ e} :=
    hfin.fintype
  let eqv :
      {e₁ : Subcube ι // e₁ ∈ K ∧ c₁ ≤ e₁} × {e₂ : Subcube κ // e₂ ∈ L ∧ c₂ ≤ e₂} ≃
        {e : Subcube (ι ⊕ κ) // e ∈ K.prod L ∧ Subcube.sumEquivProd.symm (c₁, c₂) ≤ e} :=
    { toFun := fun p ↦
        ⟨Subcube.sumEquivProd.symm (p.1.1, p.2.1),
          sumEquivProd_symm_mem_prod_iff.mpr ⟨p.1.2.1, p.2.2.1⟩,
          Subcube.sumEquivProd.symm.monotone ⟨p.1.2.2, p.2.2.2⟩⟩
      invFun := fun e ↦
        have hle : (c₁, c₂) ≤ Subcube.sumEquivProd e.1 := by
          simpa only [OrderIso.apply_symm_apply] using Subcube.sumEquivProd.monotone e.2.2
        (⟨(Subcube.sumEquivProd e.1).1, e.2.1.1, hle.1⟩,
          ⟨(Subcube.sumEquivProd e.1).2, e.2.1.2, hle.2⟩)
      left_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ by
        ext <;> (dsimp only; rw [OrderIso.apply_symm_apply])
      right_inv := fun e ↦ Subtype.ext (Subcube.sumEquivProd.symm_apply_apply e.1) }
  rw [cofaceEulerSum_def, cofaceEulerSum_def, cofaceEulerSum_def,
    finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype,
    ← Equiv.sum_comp eqv, Fintype.sum_prod_type, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun e₁ _ ↦ Finset.sum_congr rfl fun e₂ _ ↦ ?_
  change (-1 : ℤ) ^ (Subcube.sumEquivProd.symm (e₁.1, e₂.1)).dim =
    (-1 : ℤ) ^ e₁.1.dim * (-1 : ℤ) ^ e₂.1.dim
  rw [(K.isFiniteDim_of_mem e₁.2.1).dim_sumEquivProd_symm (L.isFiniteDim_of_mem e₂.2.1), pow_add]

/-- Cartesian products preserve Eulerian cubical manifolds with additive dimension `d₁ + d₂`. -/
theorem IsEulerianCubicalManifold.prod {K : CubicalComplex ι} {L : CubicalComplex κ} {d₁ d₂ : ℕ}
    (hK : K.IsEulerianCubicalManifold d₁) (hL : L.IsEulerianCubicalManifold d₂) :
    (K.prod L).IsEulerianCubicalManifold (d₁ + d₂) := by
  obtain ⟨hK_fin, hK_ne, hK_dim, hK_eul⟩ := isEulerianCubicalManifold_iff.mp hK
  obtain ⟨hL_fin, hL_ne, hL_dim, hL_eul⟩ := isEulerianCubicalManifold_iff.mp hL
  refine isEulerianCubicalManifold_iff.mpr ⟨Finite.cells_prod hK_fin hL_fin, ?_, ?_, ?_⟩
  · intro hbot
    have hKne : ∃ c₁, c₁ ∈ K := by
      by_contra! hall
      exact hK_ne (ext fun c ↦ ⟨fun hc ↦ (hall c hc).elim, fun hc ↦ hc.elim⟩)
    have hLne : ∃ c₂, c₂ ∈ L := by
      by_contra! hall
      exact hL_ne (ext fun c ↦ ⟨fun hc ↦ (hall c hc).elim, fun hc ↦ hc.elim⟩)
    obtain ⟨c₁, hc₁⟩ := hKne
    obtain ⟨c₂, hc₂⟩ := hLne
    have hm : Subcube.sumEquivProd.symm (c₁, c₂) ∈ K.prod L :=
      sumEquivProd_symm_mem_prod_iff.mpr ⟨hc₁, hc₂⟩
    rw [hbot] at hm
    exact notMem_bot hm
  · intro c hc
    obtain ⟨hc₁, hc₂⟩ := mem_prod_iff.mp hc
    conv_lhs => rw [← Subcube.sumEquivProd.symm_apply_apply c]
    rw [(K.isFiniteDim_of_mem hc₁).dim_sumEquivProd_symm (L.isFiniteDim_of_mem hc₂)]
    exact Nat.add_le_add (hK_dim _ hc₁) (hL_dim _ hc₂)
  · intro c hc
    obtain ⟨hc₁, hc₂⟩ := mem_prod_iff.mp hc
    rw [← Subcube.sumEquivProd.symm_apply_apply c, cofaceEulerSum_prod hK_fin hL_fin,
      hK_eul _ hc₁, hL_eul _ hc₂, ← pow_add]

/-- Cubical Dehn–Sommerville reciprocity on `fPolynomial`: for an Eulerian cubical `d`-manifold `K`,
`K.fPolynomial.comp (-X - 2) = (-1) ^ d • K.fPolynomial`. -/
theorem IsEulerianCubicalManifold.fPolynomial_comp_neg_X_sub_two {K : CubicalComplex ι} {d : ℕ}
    (hK : K.IsEulerianCubicalManifold d) :
    K.fPolynomial.comp (-X - 2) = (-1 : ℤ) ^ d • K.fPolynomial := by
  classical
  obtain ⟨hfin, _, _, heul⟩ := isEulerianCubicalManifold_iff.mp hK
  rw [fPolynomial_eq_sum_toFinset hfin, sum_comp]
  have hterm : ∀ e ∈ hfin.toFinset,
      ((X : ℤ[X]) ^ e.dim).comp (-X - 2) =
        ∑ c ∈ hfin.toFinset, if c ≤ e then (-1 : ℤ) ^ e.dim • (X : ℤ[X]) ^ c.dim else 0 := by
    intro e he
    have heK : e ∈ K := hfin.mem_toFinset.mp he
    have hpow : (-X - 2 : ℤ[X]) ^ e.dim = (-1 : ℤ) ^ e.dim • (X + 2 : ℤ[X]) ^ e.dim := by
      rw [show (-X - 2 : ℤ[X]) = (-1 : ℤ[X]) * (X + 2) by ring, mul_pow, zsmul_eq_mul]
      push_cast
      rfl
    rw [pow_comp, X_comp, hpow, ← fPolynomial_cube e (K.isFiniteDim_of_mem heK),
      fPolynomial_eq_sum_toFinset (finite_cells_cube e (K.isFiniteDim_of_mem heK)),
      ← sum_filter_le_toFinset_eq_sum_cube hfin heK, Finset.smul_sum, Finset.sum_filter]
  rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
  have hcol : ∀ c ∈ hfin.toFinset,
      (∑ e ∈ hfin.toFinset, if c ≤ e then (-1 : ℤ) ^ e.dim • (X : ℤ[X]) ^ c.dim else 0) =
        (-1 : ℤ) ^ d • (X : ℤ[X]) ^ c.dim := by
    intro c hc
    rw [← Finset.sum_filter, ← Finset.sum_smul, ← cofaceEulerSum_eq_sum_filter hfin c,
      heul c (hfin.mem_toFinset.mp hc)]
  rw [Finset.sum_congr rfl hcol, ← Finset.smul_sum]

/-- Reciprocal `(X - 1)` expansion of Hetyei's short cubical `h`-polynomial on an Eulerian cubical
`d`-manifold `K`. -/
theorem IsEulerianCubicalManifold.shortCubicalHPolynomial_eq_sum_X_sub_one
    {K : CubicalComplex ι} {d : ℕ} (hK : K.IsEulerianCubicalManifold d) :
    K.shortCubicalHPolynomial d =
      ∑ k ∈ Finset.range (d + 1),
        (K.faceCount k : ℤ) • ((2 : ℤ[X]) ^ k * (X - 1 : ℤ[X]) ^ (d - k)) := by
  classical
  obtain ⟨hfin, _, hd, heul⟩ := isEulerianCubicalManifold_iff.mp hK
  symm
  have hrhs :
      ∑ k ∈ Finset.range (d + 1),
        (K.faceCount k : ℤ) • ((2 : ℤ[X]) ^ k * (X - 1 : ℤ[X]) ^ (d - k)) =
      ∑ e ∈ hfin.toFinset, (2 : ℤ[X]) ^ e.dim * (X - 1 : ℤ[X]) ^ (d - e.dim) := by
    rw [sum_toFinset_of_dim_eq_sum_faceCount hfin hd
      (fun k ↦ (2 : ℤ[X]) ^ k * (X - 1 : ℤ[X]) ^ (d - k))]
    exact Finset.sum_congr rfl fun k _ ↦ natCast_zsmul _ _
  rw [hrhs, shortCubicalHPolynomial_eq_sum_toFinset hfin hd]
  have hterm : ∀ e ∈ hfin.toFinset,
      (2 : ℤ[X]) ^ e.dim * (X - 1 : ℤ[X]) ^ (d - e.dim) =
        ∑ c ∈ hfin.toFinset,
          if c ≤ e then
            ((-1 : ℤ) ^ d * (-1 : ℤ) ^ e.dim) •
              ((2 * X : ℤ[X]) ^ c.dim * (1 - X : ℤ[X]) ^ (d - c.dim))
          else 0 := by
    intro e he
    have heK : e ∈ K := hfin.mem_toFinset.mp he
    have he_fin : e.IsFiniteDim := K.isFiniteDim_of_mem heK
    have hed : e.dim ≤ d := hd e heK
    have hsign : (-1 : ℤ) ^ (d - e.dim) = (-1 : ℤ) ^ d * (-1 : ℤ) ^ e.dim := by
      have hsplit : d = d - e.dim + e.dim := (Nat.sub_add_cancel hed).symm
      calc
        (-1 : ℤ) ^ (d - e.dim)
            = (-1 : ℤ) ^ (d - e.dim) * ((-1 : ℤ) * (-1 : ℤ)) ^ e.dim := by norm_num
        _ = (-1 : ℤ) ^ (d - e.dim + e.dim) * (-1 : ℤ) ^ e.dim := by
              rw [mul_pow, ← mul_assoc, ← pow_add]
        _ = (-1 : ℤ) ^ d * (-1 : ℤ) ^ e.dim := by rw [← hsplit]
    have hXsub :
        (X - 1 : ℤ[X]) ^ (d - e.dim) =
          ((-1 : ℤ) ^ d * (-1 : ℤ) ^ e.dim) • (1 - X : ℤ[X]) ^ (d - e.dim) := by
      rw [← hsign, show (X - 1 : ℤ[X]) = (-1 : ℤ[X]) * (1 - X) by ring, mul_pow, zsmul_eq_mul]
      push_cast
      rfl
    have hcube :
        (2 : ℤ[X]) ^ e.dim * (1 - X : ℤ[X]) ^ (d - e.dim) =
          ∑ c ∈ hfin.toFinset.filter (fun c ↦ c ≤ e),
            (2 * X : ℤ[X]) ^ c.dim * (1 - X : ℤ[X]) ^ (d - c.dim) := by
      rw [← shortCubicalHPolynomial_cube e he_fin,
        shortCubicalHPolynomial_eq_sum_toFinset (finite_cells_cube e he_fin)
          (fun c hc ↦ he_fin.dim_mono (mem_cube_iff.mp hc)),
        ← sum_filter_le_toFinset_eq_sum_cube hfin heK, Finset.sum_mul]
      refine Finset.sum_congr rfl fun c hc ↦ ?_
      have hce : c.dim ≤ e.dim := he_fin.dim_mono (Finset.mem_filter.mp hc).2
      rw [mul_assoc, ← pow_add, show e.dim - c.dim + (d - e.dim) = d - c.dim by omega]
    rw [hXsub, mul_smul_comm, hcube, Finset.smul_sum, Finset.sum_filter]
  rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun c hc ↦ ?_
  have hcK : c ∈ K := hfin.mem_toFinset.mp hc
  have hsq : (-1 : ℤ) ^ d * (-1 : ℤ) ^ d = 1 := by
    rw [← mul_pow]
    norm_num
  rw [← Finset.sum_filter, ← Finset.sum_smul, ← Finset.mul_sum,
    ← cofaceEulerSum_eq_sum_filter hfin c, heul c hcK, hsq, one_smul]

private lemma faceCount_zsmul_two_pow_mul_X_sub_one (K : CubicalComplex ι) (d k : ℕ) :
    (K.faceCount k : ℤ) • ((2 : ℤ[X]) ^ k * (X - 1 : ℤ[X]) ^ (d - k)) =
      C ((K.faceCount k : ℤ) * (2 : ℤ) ^ k) * (X - 1 : ℤ[X]) ^ (d - k) := by
  rw [natCast_zsmul, nsmul_eq_mul, map_mul, C_eq_natCast, map_pow, map_ofNat]
  ring

/-- Palindromic Dehn–Sommerville symmetry of Hetyei's short cubical `h`-vector on an Eulerian
cubical `d`-manifold: `K.shortCubicalHNumber d (d - i) = K.shortCubicalHNumber d i` for all `i ≤ d`.
-/
theorem IsEulerianCubicalManifold.shortCubicalHNumber_sub_eq {K : CubicalComplex ι} {d i : ℕ}
    (hK : K.IsEulerianCubicalManifold d) (hi : i ≤ d) :
    K.shortCubicalHNumber d (d - i) = K.shortCubicalHNumber d i := by
  have hrhs := congrArg (fun p ↦ p.coeff i)
    (IsEulerianCubicalManifold.shortCubicalHPolynomial_eq_sum_X_sub_one hK)
  rw [← shortCubicalHNumber_def, finsetSum_coeff] at hrhs
  rw [hrhs, shortCubicalHNumber_eq_sum (Nat.sub_le d i),
    ← Finset.sum_subset (Finset.range_mono (Nat.add_le_add_right (Nat.sub_le d i) 1))]
  · refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_le : k ≤ d - i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hidk : i ≤ d - k := by omega
    rw [faceCount_zsmul_two_pow_mul_X_sub_one, coeff_C_mul,
      show (X - 1 : ℤ[X]) = X + C (-1) by simp [sub_eq_add_neg],
      coeff_X_add_C_pow, show d - k - i = d - i - k by omega, ← Nat.choose_symm hidk,
      show d - k - i = d - i - k by omega]
    ring
  · intro k hk hnot
    have hkd : k < d + 1 := Finset.mem_range.mp hk
    have hnot' : ¬ k < d - i + 1 := fun h ↦ hnot (Finset.mem_range.mpr h)
    rw [faceCount_zsmul_two_pow_mul_X_sub_one, coeff_C_mul,
      show (X - 1 : ℤ[X]) = X + C (-1) by simp [sub_eq_add_neg],
      coeff_X_add_C_pow, Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, mul_zero, mul_zero]

end DehnSommerville

/-! ### 2. Hollow `3`-cube spheres, cubical `2`-tori, closed edges, and non-vacuity witnesses -/

section Witnesses

private lemma not_isEulerianCubicalManifold_cube_top_fin {n : ℕ} (hn : 0 < n) (d : ℕ) :
    ¬ (cube (⊤ : Subcube (Fin n))
      (Subcube.isFiniteDim_of_finite ⊤)).IsEulerianCubicalManifold d := by
  intro h
  let v : Subcube (Fin n) := Subcube.vertex (fun _ ↦ false)
  have hv_lt : v < (⊤ : Subcube (Fin n)) := by
    refine lt_of_le_of_ne le_top fun heq ↦ ?_
    have h0 : (⊤ : Subcube (Fin n)).dim = 0 := heq ▸ Subcube.dim_vertex _
    rw [Subcube.dim_top, Fintype.card_fin] at h0
    omega
  have hsum := (isEulerianCubicalManifold_iff.mp h).2.2.2 v (mem_cube_iff.mpr le_top)
  rw [cofaceEulerSum_cube_of_lt _ hv_lt] at hsum
  exact pow_ne_zero d (by decide : (-1 : ℤ) ≠ 0) hsum.symm

/-- On `Fin 3`, the hollow `3`-cube `cubeBoundary ⊤ _` is an Eulerian cubical `2`-manifold. -/
theorem isEulerianCubicalManifold_cubeBoundary_top_fin_three :
    (cubeBoundary (⊤ : Subcube (Fin 3))
      (Subcube.isFiniteDim_of_finite ⊤)).IsEulerianCubicalManifold 2 :=
  isEulerianCubicalManifold_cubeBoundary _ (by rw [Subcube.dim_top, Fintype.card_fin])

/-- On `Fin 3`, the hollow `3`-cube has `f`-polynomial `6 * X ^ 2 + 12 * X + 8`. -/
theorem fPolynomial_cubeBoundary_top_fin_three :
    (cubeBoundary (⊤ : Subcube (Fin 3)) (Subcube.isFiniteDim_of_finite ⊤)).fPolynomial =
      6 * X ^ 2 + 12 * X + 8 := by
  rw [fPolynomial_cubeBoundary, Subcube.dim_top, Fintype.card_fin]
  ring

/-- On `Fin 3`, the hollow `3`-cube has short cubical `h`-polynomial `8 * X ^ 2 + 8 * X + 8` at
dimension `2`. -/
theorem shortCubicalHPolynomial_cubeBoundary_top_fin_three :
    (cubeBoundary (⊤ : Subcube (Fin 3))
      (Subcube.isFiniteDim_of_finite ⊤)).shortCubicalHPolynomial 2 =
      8 * X ^ 2 + 8 * X + 8 := by
  have hd : (⊤ : Subcube (Fin 3)).dim = 3 := by rw [Subcube.dim_top, Fintype.card_fin]
  rw [shortCubicalHPolynomial_def, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one, faceCount_cubeBoundary_lt _ (by omega),
    faceCount_cubeBoundary_lt _ (by omega), faceCount_cubeBoundary_lt _ (by omega), hd]
  norm_num [zsmul_eq_mul]
  ring

/-- On `Fin 3`, the hollow `3`-cube has `0`-th short cubical `h`-number `8`. -/
theorem shortCubicalHNumber_cubeBoundary_top_fin_three_zero :
    (cubeBoundary (⊤ : Subcube (Fin 3))
      (Subcube.isFiniteDim_of_finite ⊤)).shortCubicalHNumber 2 0 = 8 := by
  rw [shortCubicalHNumber_def, shortCubicalHPolynomial_cubeBoundary_top_fin_three]
  simp

/-- On `Fin 3`, the hollow `3`-cube has `1`-st short cubical `h`-number `8`. -/
theorem shortCubicalHNumber_cubeBoundary_top_fin_three_one :
    (cubeBoundary (⊤ : Subcube (Fin 3))
      (Subcube.isFiniteDim_of_finite ⊤)).shortCubicalHNumber 2 1 = 8 := by
  rw [shortCubicalHNumber_def, shortCubicalHPolynomial_cubeBoundary_top_fin_three]
  simp [coeff_X_pow]

/-- On `Fin 3`, the hollow `3`-cube has `2`-nd short cubical `h`-number `8`. -/
theorem shortCubicalHNumber_cubeBoundary_top_fin_three_two :
    (cubeBoundary (⊤ : Subcube (Fin 3))
      (Subcube.isFiniteDim_of_finite ⊤)).shortCubicalHNumber 2 2 = 8 := by
  rw [shortCubicalHNumber_def, shortCubicalHPolynomial_cubeBoundary_top_fin_three]
  simp [coeff_X_pow, coeff_X]

/-- On `Fin 2`, the hollow square `cubeBoundary ⊤ _` is an Eulerian cubical `1`-manifold. -/
theorem isEulerianCubicalManifold_cubeBoundary_top_fin_two :
    (cubeBoundary (⊤ : Subcube (Fin 2))
      (Subcube.isFiniteDim_of_finite ⊤)).IsEulerianCubicalManifold 1 :=
  isEulerianCubicalManifold_cubeBoundary _ (by rw [Subcube.dim_top, Fintype.card_fin])

/-- On `Fin 2`, the hollow square has short cubical `h`-polynomial `4 * X + 4` at dimension `1`. -/
theorem shortCubicalHPolynomial_cubeBoundary_top_fin_two :
    (cubeBoundary (⊤ : Subcube (Fin 2))
      (Subcube.isFiniteDim_of_finite ⊤)).shortCubicalHPolynomial 1 = 4 * X + 4 := by
  have hd : (⊤ : Subcube (Fin 2)).dim = 2 := by rw [Subcube.dim_top, Fintype.card_fin]
  rw [shortCubicalHPolynomial_def, Finset.sum_range_succ, Finset.sum_range_one,
    faceCount_cubeBoundary_lt _ (by omega), faceCount_cubeBoundary_lt _ (by omega), hd]
  norm_num [zsmul_eq_mul]
  ring

/-- The cubical `2`-torus `S¹_□ × S¹_□` on `Fin 2 ⊕ Fin 2` is an Eulerian cubical `2`-manifold. -/
theorem isEulerianCubicalManifold_cubicalTorus :
    ((cubeBoundary (⊤ : Subcube (Fin 2)) (Subcube.isFiniteDim_of_finite ⊤)).prod
      (cubeBoundary (⊤ : Subcube (Fin 2))
        (Subcube.isFiniteDim_of_finite ⊤))).IsEulerianCubicalManifold 2 :=
  IsEulerianCubicalManifold.prod isEulerianCubicalManifold_cubeBoundary_top_fin_two
    isEulerianCubicalManifold_cubeBoundary_top_fin_two

/-- The cubical `2`-torus `S¹_□ × S¹_□` has combinatorial Euler characteristic `0`. -/
theorem eulerChar_cubicalTorus :
    ((cubeBoundary (⊤ : Subcube (Fin 2)) (Subcube.isFiniteDim_of_finite ⊤)).prod
      (cubeBoundary (⊤ : Subcube (Fin 2)) (Subcube.isFiniteDim_of_finite ⊤))).eulerChar = 0 := by
  rw [eulerChar_prod (finite_cells_cubeBoundary _ _) (finite_cells_cubeBoundary _ _),
    eulerChar_cubeBoundary_top_fin_two, zero_mul]

/-- The cubical `2`-torus `S¹_□ × S¹_□` has `f`-polynomial `16 * X ^ 2 + 32 * X + 16`. -/
theorem fPolynomial_cubicalTorus :
    ((cubeBoundary (⊤ : Subcube (Fin 2)) (Subcube.isFiniteDim_of_finite ⊤)).prod
      (cubeBoundary (⊤ : Subcube (Fin 2)) (Subcube.isFiniteDim_of_finite ⊤))).fPolynomial =
      16 * X ^ 2 + 32 * X + 16 := by
  rw [fPolynomial_prod (finite_cells_cubeBoundary _ _) (finite_cells_cubeBoundary _ _),
    fPolynomial_cubeBoundary, Subcube.dim_top, Fintype.card_fin]
  ring

/-- The cubical `2`-torus `S¹_□ × S¹_□` has short cubical `h`-polynomial
`16 * X ^ 2 + 32 * X + 16` at dimension `2`. -/
theorem shortCubicalHPolynomial_cubicalTorus :
    ((cubeBoundary (⊤ : Subcube (Fin 2)) (Subcube.isFiniteDim_of_finite ⊤)).prod
      (cubeBoundary (⊤ : Subcube (Fin 2))
        (Subcube.isFiniteDim_of_finite ⊤))).shortCubicalHPolynomial 2 =
      16 * X ^ 2 + 32 * X + 16 := by
  have hd : ∀ c ∈ cubeBoundary (⊤ : Subcube (Fin 2)) (Subcube.isFiniteDim_of_finite ⊤),
      c.dim ≤ 1 := (isEulerianCubicalManifold_iff.mp
        isEulerianCubicalManifold_cubeBoundary_top_fin_two).2.2.1
  rw [show (2 : ℕ) = 1 + 1 from rfl,
    shortCubicalHPolynomial_prod (finite_cells_cubeBoundary _ _) (finite_cells_cubeBoundary _ _)
      hd hd, shortCubicalHPolynomial_cubeBoundary_top_fin_two]
  ring

/-- The cubical `2`-torus `S¹_□ × S¹_□` has `0`-th short cubical `h`-number `16`. -/
theorem shortCubicalHNumber_cubicalTorus_zero :
    ((cubeBoundary (⊤ : Subcube (Fin 2)) (Subcube.isFiniteDim_of_finite ⊤)).prod
      (cubeBoundary (⊤ : Subcube (Fin 2))
        (Subcube.isFiniteDim_of_finite ⊤))).shortCubicalHNumber 2 0 = 16 := by
  rw [shortCubicalHNumber_def, shortCubicalHPolynomial_cubicalTorus]
  simp

/-- The cubical `2`-torus `S¹_□ × S¹_□` has `1`-st short cubical `h`-number `32`. -/
theorem shortCubicalHNumber_cubicalTorus_one :
    ((cubeBoundary (⊤ : Subcube (Fin 2)) (Subcube.isFiniteDim_of_finite ⊤)).prod
      (cubeBoundary (⊤ : Subcube (Fin 2))
        (Subcube.isFiniteDim_of_finite ⊤))).shortCubicalHNumber 2 1 = 32 := by
  rw [shortCubicalHNumber_def, shortCubicalHPolynomial_cubicalTorus]
  simp [coeff_X_pow]

/-- The cubical `2`-torus `S¹_□ × S¹_□` has `2`-nd short cubical `h`-number `16`. -/
theorem shortCubicalHNumber_cubicalTorus_two :
    ((cubeBoundary (⊤ : Subcube (Fin 2)) (Subcube.isFiniteDim_of_finite ⊤)).prod
      (cubeBoundary (⊤ : Subcube (Fin 2))
        (Subcube.isFiniteDim_of_finite ⊤))).shortCubicalHNumber 2 2 = 16 := by
  rw [shortCubicalHNumber_def, shortCubicalHPolynomial_cubicalTorus]
  simp [coeff_X_pow, coeff_X]

/-- On `Fin 1`, the closed `1`-cube `cube ⊤ _` is not an Eulerian cubical `1`-manifold because its
boundary vertices have coface Euler sum `0 ≠ -1`. -/
theorem not_isEulerianCubicalManifold_cube_top_fin_one :
    ¬ (cube (⊤ : Subcube (Fin 1))
      (Subcube.isFiniteDim_of_finite ⊤)).IsEulerianCubicalManifold 1 :=
  not_isEulerianCubicalManifold_cube_top_fin (by omega) 1

/-- On `Fin 1`, the closed `1`-cube has `f`-polynomial `X + 2`. -/
theorem fPolynomial_cube_top_fin_one :
    (cube (⊤ : Subcube (Fin 1)) (Subcube.isFiniteDim_of_finite ⊤)).fPolynomial = X + 2 := by
  rw [fPolynomial_cube, Subcube.dim_top, Fintype.card_fin, pow_one]

/-- On `Fin 1`, the closed `1`-cube has constant short cubical `h`-polynomial `2` at dimension `1`.
-/
theorem shortCubicalHPolynomial_cube_top_fin_one :
    (cube (⊤ : Subcube (Fin 1))
      (Subcube.isFiniteDim_of_finite ⊤)).shortCubicalHPolynomial 1 = 2 := by
  have hd : (⊤ : Subcube (Fin 1)).dim = 1 := by rw [Subcube.dim_top, Fintype.card_fin]
  simpa [hd] using
    shortCubicalHPolynomial_cube (⊤ : Subcube (Fin 1)) (Subcube.isFiniteDim_of_finite ⊤)

/-- On `Fin 1`, the closed `1`-cube has `0`-th short cubical `h`-number `2`. -/
theorem shortCubicalHNumber_cube_top_fin_one_zero :
    (cube (⊤ : Subcube (Fin 1)) (Subcube.isFiniteDim_of_finite ⊤)).shortCubicalHNumber 1 0 = 2 := by
  rw [shortCubicalHNumber_def, shortCubicalHPolynomial_cube_top_fin_one]
  simp

/-- On `Fin 1`, the closed `1`-cube has `1`-st short cubical `h`-number `0`. -/
theorem shortCubicalHNumber_cube_top_fin_one_one :
    (cube (⊤ : Subcube (Fin 1)) (Subcube.isFiniteDim_of_finite ⊤)).shortCubicalHNumber 1 1 = 0 := by
  rw [shortCubicalHNumber_def, shortCubicalHPolynomial_cube_top_fin_one]
  simp

/-- On `Fin 1`, the closed `1`-cube violates palindromic short cubical `h`-vector symmetry
(`2 ≠ 0`). -/
theorem shortCubicalHNumber_cube_top_fin_one_zero_ne_one :
    (cube (⊤ : Subcube (Fin 1)) (Subcube.isFiniteDim_of_finite ⊤)).shortCubicalHNumber 1 0 ≠
      (cube (⊤ : Subcube (Fin 1)) (Subcube.isFiniteDim_of_finite ⊤)).shortCubicalHNumber 1 1 := by
  rw [shortCubicalHNumber_cube_top_fin_one_zero, shortCubicalHNumber_cube_top_fin_one_one]
  decide

/-- On `Fin 3`, the solid `3`-cube `cube ⊤ _` is not an Eulerian cubical `d`-manifold for any `d`.
-/
theorem not_isEulerianCubicalManifold_cube_top_fin_three (d : ℕ) :
    ¬ (cube (⊤ : Subcube (Fin 3))
      (Subcube.isFiniteDim_of_finite ⊤)).IsEulerianCubicalManifold d :=
  not_isEulerianCubicalManifold_cube_top_fin (by omega) d

/-- Non-vacuity witness on `Fin 3`: there exists an Eulerian cubical `2`-manifold. -/
theorem exists_isEulerianCubicalManifold_fin_three :
    ∃ K : CubicalComplex (Fin 3), K.IsEulerianCubicalManifold 2 :=
  ⟨cubeBoundary ⊤ (Subcube.isFiniteDim_of_finite ⊤),
    isEulerianCubicalManifold_cubeBoundary_top_fin_three⟩

/-- Non-tautology witness on `Fin 3`: there exists a nonempty finite cubical complex that is not an
Eulerian cubical `d`-manifold for any `d`. -/
theorem exists_not_isEulerianCubicalManifold_fin_three :
    ∃ K : CubicalComplex (Fin 3), K ≠ ⊥ ∧ ∀ d, ¬ K.IsEulerianCubicalManifold d := by
  refine ⟨cube ⊤ (Subcube.isFiniteDim_of_finite ⊤), ?_,
    not_isEulerianCubicalManifold_cube_top_fin_three⟩
  intro hbot
  have hm := self_mem_cube (⊤ : Subcube (Fin 3)) (Subcube.isFiniteDim_of_finite ⊤)
  rw [hbot] at hm
  exact notMem_bot hm

end Witnesses

end PaperLib.CubicalComplex
