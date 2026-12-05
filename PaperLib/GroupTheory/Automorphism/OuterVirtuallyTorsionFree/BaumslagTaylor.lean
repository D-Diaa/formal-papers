/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.GroupTheory.Automorphism.Outer
public import PaperLib.GroupTheory.Automorphism.SpecialAut
public import Mathlib.Data.ZMod.Defs
public import Mathlib.GroupTheory.Index
public import Mathlib.GroupTheory.Nilpotent.LowerCentralSeries
public import Mathlib.GroupTheory.Torsion
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

import PaperLib.Algebra.KTheory.NeatCongruence.MinkowskiTorsionFree
import PaperLib.GroupTheory.Automorphism.AbelianizationSurj
import PaperLib.GroupTheory.Ends.BarycentricDunwoody
import PaperLib.GroupTheory.Ends.GrushkoRank
import PaperLib.GroupTheory.FreeGroup.MagnusWitt
import PaperLib.GroupTheory.FreeGroup.SchreierRank
import PaperLib.GroupTheory.GeometricGroupTheory.VirtuallyFree
import PaperLib.GroupTheory.LimitGroup.Magnus
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.FreeGroup.Center
import Mathlib.GroupTheory.Finiteness
import Mathlib.GroupTheory.SemidirectProduct
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group

/-!
# Virtual Torsion-Freeness of $\mathrm{Out}(F_n)$ (Baumslag--Taylor Theorem)

This module proves the Baumslag--Taylor theorem (1968): for every rank $n \in \mathbb{N}$ (and
more generally for every finite type $V$), the outer automorphism group
$\mathrm{Out}(\mathrm{FreeGroup}(V))$ is virtually torsion-free
(`PaperLib.Group.IsVirtuallyTorsionFree`), witnessed by the normal finite-index level-$3$ outer
congruence kernel
$\Gamma_{n, 3} = \ker(\mathrm{Out}(F_n) \to \mathrm{GL}_n(\mathbb{Z}/3\mathbb{Z}))$.

All results are proved under standard Lean axioms.

## Main definitions

- `PaperLib.Group.IsVirtuallyTorsionFree`: `Prop`-valued class asserting that a group admits a
  finite-index torsion-free subgroup.
- `PaperLib.FreeGroup.abMatrixOf`, `PaperLib.FreeGroup.abGLHomOf`,
  `PaperLib.FreeGroup.outAbGLHomOf`, `PaperLib.FreeGroup.outAbGLHom`: the abelianization
  representation $\mathrm{Out}(\mathrm{FreeGroup}(V)) \to \mathrm{GL}_V(\mathbb{Z})$ for any
  finite type $V$ with decidable equality and its specialization to $F_n$.
- `PaperLib.FreeGroup.outModHom`, `PaperLib.FreeGroup.outModHomOf`,
  `PaperLib.FreeGroup.outCongruenceSubgroup`, `PaperLib.FreeGroup.outCongruenceSubgroupOf`: mod-$m$
  outer abelianization homomorphisms and level-$m$ outer congruence subgroups $\Gamma_{n, m}$ and
  $\Gamma_{V, m}$.
- `PaperLib.FreeGroup.iaSubgroup`, `PaperLib.FreeGroup.ioSubgroup`: the Torelli automorphism
  subgroup $\mathrm{IA}(F(X)) = \ker(\mathrm{Aut}(F(X)) \to \mathrm{Aut}(F(X)^{\mathrm{ab}}))$
  and outer Torelli subgroup $\mathrm{IO}_n$.

## Main results

- `PaperLib.Group.isVirtuallyTorsionFree_iff_exists_normal`,
  `PaperLib.Group.isVirtuallyTorsionFree_iff_of_mulEquiv`: normal-core characterization and
  isomorphism invariance of virtual torsion-freeness.
- `PaperLib.FreeGroup.iInf_lowerCentralSeries_eq_bot`: Magnus's residual nilpotence theorem
  $\bigcap_{j \in \mathbb{N}} \gamma_j(F(X)) = \{1\}$ for arbitrary alphabets $X$.
- `PaperLib.FreeGroup.isMulTorsionFree_iaSubgroup`: torsion-freeness of $\mathrm{IA}(F(X))$ via
  lower central stability and the Magnus--Witt theorem.
- `PaperLib.FreeGroup.isMulTorsionFree_ioSubgroup`: Baumslag--Taylor torsion-freeness of
  $\mathrm{IO}_n$ via cyclic extension, Stallings' torsion-free splitting theorem (with
  almost-invariant cuts and Grushko's rank theorem), and Schreier's rank formula.
- `PaperLib.FreeGroup.isMulTorsionFree_outCongruenceSubgroup_three`,
  `PaperLib.FreeGroup.isVirtuallyTorsionFree_outAut_freeGroupFin`,
  `PaperLib.FreeGroup.isVirtuallyTorsionFree_outAut_freeGroup`,
  `PaperLib.FreeGroup.isMulTorsionFree_outCongruenceSubgroupOf_three`: virtual torsion-freeness of
  $\mathrm{Out}(F_n)$ and $\mathrm{Out}(\mathrm{FreeGroup}(V))$ via Minkowski's level-$3$ theorem.
- `PaperLib.FreeGroup.not_isMulTorsionFree_outAut_freeGroupFin`,
  `PaperLib.FreeGroup.not_isMulTorsionFree_outCongruenceSubgroup_two`,
  `PaperLib.FreeGroup.nontrivial_outCongruenceSubgroup_two`,
  `PaperLib.FreeGroup.nontrivial_outCongruenceSubgroup_three`,
  `PaperLib.FreeGroup.infinite_outCongruenceSubgroup_three`: sharpness and non-vacuity witnesses.

## References

- G. Baumslag and T. Taylor, *The centre of groups with one defining relator*, Math. Ann. **175**
  (1968), 315--319, doi:10.1007/bf02063216.
- J. R. Stallings, *On torsion-free groups with infinitely many ends*, Ann. of Math. **88**
  (1968), 312--334, doi:10.2307/1970577.
- W. Magnus, A. Karrass, and D. Solitar, *Combinatorial Group Theory*, Interscience, 1966.
- R. C. Lyndon and P. E. Schupp, *Combinatorial Group Theory*, Springer-Verlag, 2001,
  doi:10.1007/978-3-642-61896-3.
- K. Vogtmann, *Automorphisms of free groups and outer space*, Geom. Dedicata **94** (2002),
  1--31, doi:10.1023/a:1020973910646.

## Tags

outer automorphism group, free group, virtually torsion-free, Torelli group, Baumslag--Taylor
-/

public section

open scoped Pointwise commutatorElement

/-! ### 1. Virtually Torsion-Free Groups -/

namespace PaperLib.Group

/-- A group `G` is **virtually torsion-free** (`PaperLib.Group.IsVirtuallyTorsionFree G`) if
there exists a finite-index subgroup `H ≤ G` that is multiplicatively torsion-free
(`IsMulTorsionFree H`). -/
class IsVirtuallyTorsionFree (G : Type*) [Group G] : Prop where
  /-- Existence of a finite-index torsion-free subgroup of `G`. -/
  exists_finiteIndex_isMulTorsionFree :
    ∃ H : Subgroup G, H.FiniteIndex ∧ IsMulTorsionFree H

/-- Unfolding characterization of `PaperLib.Group.IsVirtuallyTorsionFree`. -/
theorem isVirtuallyTorsionFree_iff (G : Type*) [Group G] :
    IsVirtuallyTorsionFree G ↔ ∃ H : Subgroup G, H.FiniteIndex ∧ IsMulTorsionFree H :=
  ⟨fun ⟨h⟩ ↦ h, fun h ↦ ⟨h⟩⟩

private lemma eq_one_of_isOfFinOrder {G : Type*} [Group G] (hG : IsMulTorsionFree G)
    {x : G} (hx : IsOfFinOrder x) : x = 1 :=
  by_contra fun hne ↦ isMulTorsionFree_iff_not_isOfFinOrder.mp hG hne hx

private lemma isMulTorsionFree_of_injective {G G' : Type*} [Group G] [Group G']
    {f : G' →* G} (hf : Function.Injective f) (hG : IsMulTorsionFree G) :
    IsMulTorsionFree G' :=
  .of_not_isOfFinOrder fun y hne hy ↦ hne <| by
    obtain ⟨m, hmpos, hm⟩ := (isOfFinOrder_iff_pow_eq_one).mp hy
    have hx : IsOfFinOrder (f y) :=
      (isOfFinOrder_iff_pow_eq_one).mpr ⟨m, hmpos, by rw [← map_pow, hm, map_one]⟩
    exact hf (by rw [eq_one_of_isOfFinOrder hG hx, map_one])

private lemma isMulTorsionFree_of_mulEquiv {G G' : Type*} [Group G] [Group G']
    (e : G ≃* G') (hG : IsMulTorsionFree G) : IsMulTorsionFree G' :=
  isMulTorsionFree_of_injective (f := e.symm.toMonoidHom) e.symm.injective hG

/-- A group `G` is virtually torsion-free if and only if `G` admits a normal, finite-index,
torsion-free subgroup `N ⊴ G`. -/
theorem isVirtuallyTorsionFree_iff_exists_normal (G : Type*) [Group G] :
    IsVirtuallyTorsionFree G ↔
      ∃ N : Subgroup G, N.Normal ∧ N.FiniteIndex ∧ IsMulTorsionFree N := by
  constructor
  · rintro ⟨⟨H, hFI, hTF⟩⟩
    exact ⟨H.normalCore, Subgroup.normalCore_normal H, inferInstance,
      isMulTorsionFree_of_injective (Subgroup.inclusion_injective (Subgroup.normalCore_le H)) hTF⟩
  · rintro ⟨N, _, hFI, hTF⟩
    exact ⟨⟨N, hFI, hTF⟩⟩

private lemma isVirtuallyTorsionFree_of_mulEquiv {G G' : Type*} [Group G] [Group G']
    (e : G ≃* G') (h : IsVirtuallyTorsionFree G) : IsVirtuallyTorsionFree G' := by
  obtain ⟨⟨H, hFI, hTF⟩⟩ := h
  have hFI' : (H.map e.toMonoidHom).FiniteIndex :=
    Subgroup.FiniteIndex.map_of_surjective H e.surjective
  exact ⟨⟨H.map e.toMonoidHom, hFI', isMulTorsionFree_of_mulEquiv (e.subgroupMap H) hTF⟩⟩

/-- Isomorphism invariance of `PaperLib.Group.IsVirtuallyTorsionFree`: if `e : G ≃* G'`, then `G`
is virtually torsion-free if and only if `G'` is virtually torsion-free. -/
theorem isVirtuallyTorsionFree_iff_of_mulEquiv {G G' : Type*} [Group G] [Group G']
    (e : G ≃* G') : IsVirtuallyTorsionFree G ↔ IsVirtuallyTorsionFree G' :=
  ⟨isVirtuallyTorsionFree_of_mulEquiv e, isVirtuallyTorsionFree_of_mulEquiv e.symm⟩

end PaperLib.Group

/-! ### 2. Abelianization $\mathrm{GL}_V(\mathbb{Z})$-Representation and Mod-$m$ Kernels -/

namespace PaperLib.FreeGroup

section AbelianizationGeneral

/-- For a type `V`, the **abelianization matrix** of `φ : MulAut (FreeGroup V)` is the `V × V`
integer matrix whose `(u, v)`-entry is `FreeGroup.expSum u (φ (FreeGroup.of v))`. -/
@[expose] noncomputable def abMatrixOf {V : Type*}
    (φ : MulAut (_root_.FreeGroup V)) : Matrix V V ℤ :=
  fun u v ↦ _root_.FreeGroup.expSum u (φ (_root_.FreeGroup.of v))

/-- Entrywise evaluation of `PaperLib.FreeGroup.abMatrixOf`. -/
@[simp, grind =]
theorem abMatrixOf_apply {V : Type*} (φ : MulAut (_root_.FreeGroup V)) (u v : V) :
    abMatrixOf φ u v = _root_.FreeGroup.expSum u (φ (_root_.FreeGroup.of v)) :=
  rfl

/-- The abelianization matrix of the identity automorphism is the identity matrix. -/
@[simp, grind =]
theorem abMatrixOf_one (V : Type*) [DecidableEq V] :
    abMatrixOf (1 : MulAut (_root_.FreeGroup V)) = 1 := by
  ext u v
  by_cases h : u = v
  · subst h; simp [abMatrixOf_apply]
  · simp [abMatrixOf_apply, h, Ne.symm h]

/-- Multiplicativity of `PaperLib.FreeGroup.abMatrixOf` under automorphism composition. -/
@[simp, grind =]
theorem abMatrixOf_mul {V : Type*} [Fintype V]
    (φ ψ : MulAut (_root_.FreeGroup V)) :
    abMatrixOf (φ * ψ) = abMatrixOf φ * abMatrixOf ψ := by
  ext u w
  exact _root_.FreeGroup.expSum_map_end φ.toMonoidHom u (ψ (_root_.FreeGroup.of w))

/-- The abelianization group homomorphism
`MulAut (FreeGroup V) →* Matrix.GeneralLinearGroup V ℤ` for a finite type `V` with decidable
equality. -/
@[expose] noncomputable def abGLHomOf (V : Type*) [Fintype V] [DecidableEq V] :
    MulAut (_root_.FreeGroup V) →* Matrix.GeneralLinearGroup V ℤ where
  toFun φ := ⟨abMatrixOf φ, abMatrixOf φ⁻¹,
    by rw [← abMatrixOf_mul, mul_inv_cancel, abMatrixOf_one],
    by rw [← abMatrixOf_mul, inv_mul_cancel, abMatrixOf_one]⟩
  map_one' := Units.ext (abMatrixOf_one V)
  map_mul' φ ψ := Units.ext (abMatrixOf_mul φ ψ)

/-- Underlying matrix of `PaperLib.FreeGroup.abGLHomOf V φ`. -/
@[simp, grind =]
theorem coe_abGLHomOf {V : Type*} [Fintype V] [DecidableEq V]
    (φ : MulAut (_root_.FreeGroup V)) :
    (abGLHomOf V φ : Matrix V V ℤ) = abMatrixOf φ :=
  rfl

/-- Inner automorphisms of `FreeGroup V` map to `1` under `PaperLib.FreeGroup.abGLHomOf V`. -/
@[simp, grind =]
theorem abGLHomOf_conj (V : Type*) [Fintype V] [DecidableEq V] (g : _root_.FreeGroup V) :
    abGLHomOf V (MulAut.conj g) = 1 := by
  apply Units.ext; ext u v
  rw [coe_abGLHomOf, abMatrixOf_apply, MulAut.conj_apply, _root_.FreeGroup.expSum_conj]
  by_cases h : v = u <;> simp [h, Ne.symm]

private theorem innerAut_le_ker_abGLHomOf (V : Type*) [Fintype V] [DecidableEq V] :
    MulAut.innerAut (_root_.FreeGroup V) ≤ (abGLHomOf V).ker := by
  rintro φ ⟨g, rfl⟩; simp

/-- The outer abelianization homomorphism
`MulAut.OutAut (FreeGroup V) →* Matrix.GeneralLinearGroup V ℤ` obtained by descending
`PaperLib.FreeGroup.abGLHomOf V` modulo inner automorphisms. -/
noncomputable def outAbGLHomOf (V : Type*) [Fintype V] [DecidableEq V] :
    MulAut.OutAut (_root_.FreeGroup V) →* Matrix.GeneralLinearGroup V ℤ :=
  QuotientGroup.lift (MulAut.innerAut (_root_.FreeGroup V)) (abGLHomOf V)
    (innerAut_le_ker_abGLHomOf V)

/-- Evaluation of `PaperLib.FreeGroup.outAbGLHomOf V` on `QuotientGroup.mk φ`. -/
@[simp, grind =]
theorem outAbGLHomOf_mk {V : Type*} [Fintype V] [DecidableEq V]
    (φ : MulAut (_root_.FreeGroup V)) :
    outAbGLHomOf V (QuotientGroup.mk φ : MulAut.OutAut (_root_.FreeGroup V)) =
      abGLHomOf V φ := by
  rfl

/-- On `V = Fin n`, `PaperLib.FreeGroup.abMatrixOf` agrees with `FreeGroup.abMatrix`. -/
theorem abMatrixOf_fin_eq_abMatrix {n : ℕ} (φ : MulAut (_root_.FreeGroup (Fin n))) :
    abMatrixOf φ = _root_.FreeGroup.abMatrix φ :=
  rfl

/-- On `V = Fin n`, `PaperLib.FreeGroup.abGLHomOf (Fin n)` agrees with `FreeGroup.abGLHom n`. -/
theorem abGLHomOf_fin_eq_abGLHom (n : ℕ) :
    abGLHomOf (Fin n) = _root_.FreeGroup.abGLHom n := by
  ext φ i j; rfl

/-- The canonical rank-`n` outer abelianization homomorphism
`MulAut.OutAut (FreeGroup (Fin n)) →* Matrix.GeneralLinearGroup (Fin n) ℤ`. -/
noncomputable def outAbGLHom (n : ℕ) :
    MulAut.OutAut (_root_.FreeGroup (Fin n)) →* Matrix.GeneralLinearGroup (Fin n) ℤ :=
  outAbGLHomOf (Fin n)

/-- Evaluation of `PaperLib.FreeGroup.outAbGLHom n` on `QuotientGroup.mk φ`. -/
@[simp, grind =]
theorem outAbGLHom_mk (n : ℕ) (φ : MulAut (_root_.FreeGroup (Fin n))) :
    outAbGLHom n (QuotientGroup.mk φ : MulAut.OutAut (_root_.FreeGroup (Fin n))) =
      _root_.FreeGroup.abGLHom n φ := by
  apply Units.ext; ext i j; rfl

/-- On `V = Fin n`, `PaperLib.FreeGroup.outAbGLHom n` coincides with
`PaperLib.FreeGroup.outAbGLHomOf (Fin n)`. -/
theorem outAbGLHom_eq_outAbGLHomOf (n : ℕ) : outAbGLHom n = outAbGLHomOf (Fin n) := by
  rfl

/-- Matrix reindexing isomorphism `GL V R ≃* GL W R` induced by a bijection `σ : V ≃ W`. -/
def glReindex (R : Type*) [CommRing R] {V W : Type*} [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] (σ : V ≃ W) :
    Matrix.GeneralLinearGroup V R ≃* Matrix.GeneralLinearGroup W R :=
  Units.mapEquiv (Matrix.reindexAlgEquiv R R σ).toMulEquiv

/-- Entrywise formula for `PaperLib.FreeGroup.glReindex`. -/
@[simp, grind =]
theorem glReindex_apply (R : Type*) [CommRing R] {V W : Type*} [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] (σ : V ≃ W) (A : Matrix.GeneralLinearGroup V R) (i j : W) :
    (glReindex R σ A : Matrix W W R) i j = (A : Matrix V V R) (σ.symm i) (σ.symm j) := by
  rfl

private lemma expSum_freeGroupCongr {V : Type*} {n : ℕ} (σ : V ≃ Fin n)
    (i : Fin n) (w : _root_.FreeGroup V) :
    _root_.FreeGroup.expSum i (_root_.FreeGroup.freeGroupCongr σ w) =
      _root_.FreeGroup.expSum (σ.symm i) w := by
  let f : _root_.FreeGroup V →* Multiplicative ℤ :=
    { toFun := fun u ↦ Multiplicative.ofAdd
        (_root_.FreeGroup.expSum i (_root_.FreeGroup.freeGroupCongr σ u))
      map_one' := by simp
      map_mul' := fun a b ↦ by simp [_root_.FreeGroup.expSum_mul, ofAdd_add] }
  let g : _root_.FreeGroup V →* Multiplicative ℤ :=
    { toFun := fun u ↦ Multiplicative.ofAdd (_root_.FreeGroup.expSum (σ.symm i) u)
      map_one' := by simp
      map_mul' := fun a b ↦ by simp [_root_.FreeGroup.expSum_mul, ofAdd_add] }
  have hfg : f = g := by
    apply _root_.FreeGroup.ext_hom
    intro v
    dsimp only [f, g, MonoidHom.coe_mk, OneHom.coe_mk]
    simp only [_root_.FreeGroup.freeGroupCongr_apply, _root_.FreeGroup.map.of]
    by_cases hv : σ v = i
    · have hv' : v = σ.symm i := σ.eq_symm_apply.mpr hv
      subst hv'; simp
    · have hv' : v ≠ σ.symm i := fun h ↦ hv (σ.eq_symm_apply.mp h)
      simp [hv, hv']
  exact congrArg Multiplicative.toAdd (DFunLike.congr_fun hfg w)

/-- Naturality of the outer abelianization representation under bijections `σ : V ≃ Fin n`. -/
theorem outAbGLHom_congr {V : Type*} [Fintype V] [DecidableEq V] {n : ℕ} (σ : V ≃ Fin n)
    (x : MulAut.OutAut (_root_.FreeGroup V)) :
    outAbGLHom n (MulAut.OutAut.congr (_root_.FreeGroup.freeGroupCongr σ) x) =
      glReindex ℤ σ (outAbGLHomOf V x) := by
  obtain ⟨φ, rfl⟩ := QuotientGroup.mk_surjective x
  apply Units.ext; ext i j
  rw [MulAut.OutAut.congr_mk, outAbGLHom_mk, glReindex_apply, outAbGLHomOf_mk, coe_abGLHomOf,
    abMatrixOf_apply]
  change _root_.FreeGroup.expSum i ((_root_.FreeGroup.freeGroupCongr σ)
      (φ ((_root_.FreeGroup.freeGroupCongr σ).symm (_root_.FreeGroup.of j)))) =
    _root_.FreeGroup.expSum (σ.symm i) (φ (_root_.FreeGroup.of (σ.symm j)))
  rw [expSum_freeGroupCongr]; simp

end AbelianizationGeneral

section ModMConsequences

/-- The mod-`m` outer abelianization homomorphism
`OutAut (FreeGroup (Fin n)) →* GL (Fin n) (ZMod m)`. -/
noncomputable def outModHom (n m : ℕ) :
    MulAut.OutAut (_root_.FreeGroup (Fin n)) →* Matrix.GeneralLinearGroup (Fin n) (ZMod m) :=
  (Matrix.GeneralLinearGroup.map (Int.castRingHom (ZMod m))).comp (outAbGLHom n)

/-- The mod-`m` outer abelianization homomorphism
`OutAut (FreeGroup V) →* GL V (ZMod m)` for a finite type `V` with decidable equality. -/
noncomputable def outModHomOf (V : Type*) [Fintype V] [DecidableEq V] (m : ℕ) :
    MulAut.OutAut (_root_.FreeGroup V) →* Matrix.GeneralLinearGroup V (ZMod m) :=
  (Matrix.GeneralLinearGroup.map (Int.castRingHom (ZMod m))).comp (outAbGLHomOf V)

/-- The level-`m` outer congruence subgroup
`Γ_{n, m} = ker(outModHom n m) ⊴ OutAut (FreeGroup (Fin n))`. -/
noncomputable def outCongruenceSubgroup (n m : ℕ) :
    Subgroup (MulAut.OutAut (_root_.FreeGroup (Fin n))) :=
  (outModHom n m).ker

/-- The level-`m` outer congruence subgroup
`Γ_{V, m} = ker(outModHomOf V m) ⊴ OutAut (FreeGroup V)`. -/
noncomputable def outCongruenceSubgroupOf (V : Type*) [Fintype V] [DecidableEq V] (m : ℕ) :
    Subgroup (MulAut.OutAut (_root_.FreeGroup V)) :=
  (outModHomOf V m).ker

/-- Evaluation of `PaperLib.FreeGroup.outModHom n m` via mod-`m` matrix reduction of
`PaperLib.FreeGroup.outAbGLHom n`. -/
@[simp, grind =]
theorem outModHom_apply (n m : ℕ) (x : MulAut.OutAut (_root_.FreeGroup (Fin n))) :
    outModHom n m x =
      Matrix.GeneralLinearGroup.map (Int.castRingHom (ZMod m)) (outAbGLHom n x) := by
  rfl

/-- Evaluation of `PaperLib.FreeGroup.outModHomOf V m` via mod-`m` matrix reduction of
`PaperLib.FreeGroup.outAbGLHomOf V`. -/
@[simp, grind =]
theorem outModHomOf_apply (V : Type*) [Fintype V] [DecidableEq V] (m : ℕ)
    (x : MulAut.OutAut (_root_.FreeGroup V)) :
    outModHomOf V m x =
      Matrix.GeneralLinearGroup.map (Int.castRingHom (ZMod m)) (outAbGLHomOf V x) := by
  rfl

/-- Kernel identification `(outModHom n m).ker = PaperLib.FreeGroup.outCongruenceSubgroup n m`. -/
@[simp]
theorem ker_outModHom (n m : ℕ) : (outModHom n m).ker = outCongruenceSubgroup n m := by
  rfl

/-- Kernel identification
`(outModHomOf V m).ker = PaperLib.FreeGroup.outCongruenceSubgroupOf V m`. -/
@[simp]
theorem ker_outModHomOf (V : Type*) [Fintype V] [DecidableEq V] (m : ℕ) :
    (outModHomOf V m).ker = outCongruenceSubgroupOf V m := by
  rfl

/-- Entrywise characterization of `PaperLib.FreeGroup.outCongruenceSubgroup n m`. -/
theorem mem_outCongruenceSubgroup_iff {n m : ℕ}
    {x : MulAut.OutAut (_root_.FreeGroup (Fin n))} :
    x ∈ outCongruenceSubgroup n m ↔
      ∀ i j : Fin n,
        ((outAbGLHom n x : Matrix (Fin n) (Fin n) ℤ) i j : ZMod m) =
          if i = j then 1 else 0 := by
  rw [← ker_outModHom, MonoidHom.mem_ker, outModHom_apply, Matrix.GeneralLinearGroup.ext_iff]
  simp only [Matrix.GeneralLinearGroup.map_apply, Int.coe_castRingHom,
    Matrix.GeneralLinearGroup.coe_one, Matrix.one_apply]

/-- Entrywise characterization of `PaperLib.FreeGroup.outCongruenceSubgroupOf V m`. -/
theorem mem_outCongruenceSubgroupOf_iff {V : Type*} [Fintype V] [DecidableEq V] {m : ℕ}
    {x : MulAut.OutAut (_root_.FreeGroup V)} :
    x ∈ outCongruenceSubgroupOf V m ↔
      ∀ u v : V,
        ((outAbGLHomOf V x : Matrix V V ℤ) u v : ZMod m) =
          if u = v then 1 else 0 := by
  rw [← ker_outModHomOf, MonoidHom.mem_ker, outModHomOf_apply, Matrix.GeneralLinearGroup.ext_iff]
  simp only [Matrix.GeneralLinearGroup.map_apply, Int.coe_castRingHom,
    Matrix.GeneralLinearGroup.coe_one, Matrix.one_apply]

private lemma zmod_intCast_eq_iff_exists_mul {a b : ℤ} {m : ℕ} :
    (a : ZMod m) = (b : ZMod m) ↔ ∃ k : ℤ, a - b = (m : ℤ) * k := by
  rw [← sub_eq_zero, ← Int.cast_sub, ZMod.intCast_zmod_eq_zero_iff_dvd]
  exact ⟨fun ⟨k, hk⟩ ↦ ⟨k, hk⟩, fun ⟨k, hk⟩ ↦ ⟨k, hk⟩⟩

/-- Abelianization-modulo-`m` characterization of `PaperLib.FreeGroup.outCongruenceSubgroup n m`:
an outer class `x` belongs to `outCongruenceSubgroup n m` if and only if its induced automorphism
on `(FreeGroup (Fin n))ᵃᵇ` acts trivially modulo `m`-th powers. -/
theorem mem_outCongruenceSubgroup_iff_abelianization_mod {n m : ℕ}
    {x : MulAut.OutAut (_root_.FreeGroup (Fin n))} :
    x ∈ outCongruenceSubgroup n m ↔
      ∀ z : Group.Abelianization (_root_.FreeGroup (Fin n)),
        (QuotientGroup.mk
          (MulAut.OutAut.toAbelianizationAut (_root_.FreeGroup (Fin n)) x z) :
          Group.Abelianization (_root_.FreeGroup (Fin n)) ⧸
            (powMonoidHom (α := Group.Abelianization (_root_.FreeGroup (Fin n))) m).range) =
          QuotientGroup.mk z := by
  obtain ⟨φ, rfl⟩ := QuotientGroup.mk_surjective x
  rw [mem_outCongruenceSubgroup_iff]
  have hinv (a b : Group.Abelianization (_root_.FreeGroup (Fin n)))
      (K : Subgroup (Group.Abelianization (_root_.FreeGroup (Fin n)))) :
      (a⁻¹ * b ∈ K) ↔ (b⁻¹ * a ∈ K) := by
    rw [← Subgroup.inv_mem_iff, mul_inv_rev, inv_inv]
  simp only [MulAut.OutAut.toAbelianizationAut_mk, outAbGLHom_mk, QuotientGroup.eq, hinv]
  let e := _root_.FreeGroup.abelianizationEquivPi n
  constructor
  · intro h z
    have hvec : ∀ i : Fin n, ∃ k : ℤ,
        Multiplicative.toAdd (e (z⁻¹ * φ.abelianizationCongr z)) i = (m : ℤ) * k := by
      intro i
      rw [map_mul, map_inv, toAdd_mul, toAdd_inv,
        _root_.FreeGroup.abelianizationEquivPi_map_aut φ z, toAdd_ofAdd]
      have hcoord :
          (-Multiplicative.toAdd (e z) +
            (_root_.FreeGroup.abMatrix φ).mulVec (Multiplicative.toAdd (e z))) i =
            ∑ j : Fin n, ((_root_.FreeGroup.abMatrix φ i j - if i = j then (1 : ℤ) else 0) *
              Multiplicative.toAdd (e z) j) := by
        simp only [Pi.add_apply, Pi.neg_apply, Matrix.mulVec, dotProduct, sub_mul,
          Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
          Finset.mem_univ, ↓reduceIte]
        ring
      rw [hcoord]
      have hterm : ∀ j : Fin n, ∃ k : ℤ,
          (_root_.FreeGroup.abMatrix φ i j - if i = j then (1 : ℤ) else 0) = (m : ℤ) * k :=
        fun j ↦ zmod_intCast_eq_iff_exists_mul.mp (by simpa using h i j)
      choose k hk using hterm
      refine ⟨∑ j : Fin n, k j * Multiplicative.toAdd (e z) j, ?_⟩
      simp only [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [hk j, mul_assoc]
    choose k hk using hvec
    refine ⟨e.symm (Multiplicative.ofAdd k), ?_⟩
    rw [powMonoidHom_apply]
    apply e.injective; apply Multiplicative.toAdd.injective; ext i
    rw [map_pow, toAdd_pow, Pi.smul_apply, nsmul_eq_mul, MulEquiv.apply_symm_apply, toAdd_ofAdd]
    exact (hk i).symm
  · intro h i j
    obtain ⟨w, hw⟩ := h (Group.Abelianization.of (_root_.FreeGroup.of j))
    rw [powMonoidHom_apply] at hw
    have hw' := congrArg (fun u ↦ Multiplicative.toAdd (e u) i) hw
    simp only [e, map_pow, toAdd_pow, Pi.smul_apply, nsmul_eq_mul, map_mul, map_inv, toAdd_mul,
      toAdd_inv, _root_.FreeGroup.abelianizationEquivPi_map_aut, toAdd_ofAdd,
      _root_.FreeGroup.abelianizationEquivPi_of_of] at hw'
    have hcoord :
        (-(Pi.single j (1 : ℤ) : Fin n → ℤ) +
          (_root_.FreeGroup.abMatrix φ).mulVec (Pi.single j (1 : ℤ))) i =
          (_root_.FreeGroup.abMatrix φ i j - if i = j then (1 : ℤ) else 0) := by
      simp only [Pi.add_apply, Pi.neg_apply, Matrix.mulVec_single_one, Matrix.col_apply,
        Pi.single_apply, eq_comm]
      ring
    rw [hcoord] at hw'
    simpa using zmod_intCast_eq_iff_exists_mul.mpr ⟨Multiplicative.toAdd (e w) i, hw'.symm⟩

/-- For every `n, m : ℕ`, `PaperLib.FreeGroup.outCongruenceSubgroup n m` is a normal subgroup. -/
instance instNormalOutCongruenceSubgroup (n m : ℕ) : (outCongruenceSubgroup n m).Normal :=
  MonoidHom.normal_ker _

/-- For every finite type `V` with decidable equality and `m : ℕ`,
`PaperLib.FreeGroup.outCongruenceSubgroupOf V m` is a normal subgroup. -/
instance instNormalOutCongruenceSubgroupOf (V : Type*) [Fintype V] [DecidableEq V] (m : ℕ) :
    (outCongruenceSubgroupOf V m).Normal :=
  MonoidHom.normal_ker _

/-- Whenever `1 ≤ m`, `PaperLib.FreeGroup.outCongruenceSubgroup n m` has finite index in
`MulAut.OutAut (FreeGroup (Fin n))`. -/
theorem outCongruenceSubgroup_finiteIndex (n : ℕ) {m : ℕ} (hm : 1 ≤ m) :
    (outCongruenceSubgroup n m).FiniteIndex := by
  have : NeZero m := ⟨by omega⟩
  have : Finite (Matrix.GeneralLinearGroup (Fin n) (ZMod m)) :=
    Finite.of_injective Units.val Units.val_injective
  exact Subgroup.finiteIndex_ker (outModHom n m)

/-- Whenever `1 ≤ m`, `PaperLib.FreeGroup.outCongruenceSubgroupOf V m` has finite index in
`MulAut.OutAut (FreeGroup V)`. -/
theorem outCongruenceSubgroupOf_finiteIndex (V : Type*) [Fintype V] [DecidableEq V]
    {m : ℕ} (hm : 1 ≤ m) :
    (outCongruenceSubgroupOf V m).FiniteIndex := by
  have : NeZero m := ⟨by omega⟩
  have : Finite (Matrix.GeneralLinearGroup V (ZMod m)) :=
    Finite.of_injective Units.val Units.val_injective
  exact Subgroup.finiteIndex_ker (outModHomOf V m)

/-- Compatibility of the mod-`m` outer abelianization representation with a bijection
`σ : V ≃ Fin n`. -/
theorem outModHom_congr {V : Type*} [Fintype V] [DecidableEq V] {n : ℕ} (m : ℕ)
    (σ : V ≃ Fin n) (x : MulAut.OutAut (_root_.FreeGroup V)) :
    outModHom n m (MulAut.OutAut.congr (_root_.FreeGroup.freeGroupCongr σ) x) =
      glReindex (ZMod m) σ (outModHomOf V m x) := by
  apply Units.ext; ext i j
  simp only [outModHom_apply, outModHomOf_apply,
    Matrix.GeneralLinearGroup.map_apply, glReindex_apply, Int.coe_castRingHom]
  rw [outAbGLHom_congr σ x, glReindex_apply]

/-- Preimage identification `outCongruenceSubgroupOf V m = comap congr (outCongruenceSubgroup n m)`.
-/
theorem outCongruenceSubgroupOf_eq_comap_congr {V : Type*} [Fintype V] [DecidableEq V]
    {n : ℕ} (m : ℕ) (σ : V ≃ Fin n) :
    outCongruenceSubgroupOf V m =
      (outCongruenceSubgroup n m).comap
        (MulAut.OutAut.congr (_root_.FreeGroup.freeGroupCongr σ)).toMonoidHom := by
  ext x
  rw [Subgroup.mem_comap, MulEquiv.coe_toMonoidHom, ← ker_outModHomOf, ← ker_outModHom,
    MonoidHom.mem_ker, MonoidHom.mem_ker, outModHom_congr m σ x]
  exact (glReindex (ZMod m) σ).map_eq_one_iff.symm

/-- A bijection `σ : V ≃ Fin n` maps `outCongruenceSubgroupOf V m` onto
`outCongruenceSubgroup n m`. -/
theorem map_outCongruenceSubgroupOf_congr {V : Type*} [Fintype V] [DecidableEq V]
    {n : ℕ} (m : ℕ) (σ : V ≃ Fin n) :
    (outCongruenceSubgroupOf V m).map
        (MulAut.OutAut.congr (_root_.FreeGroup.freeGroupCongr σ)).toMonoidHom =
      outCongruenceSubgroup n m := by
  rw [outCongruenceSubgroupOf_eq_comap_congr m σ]
  exact Subgroup.map_comap_eq_self_of_surjective
    (MulAut.OutAut.congr (_root_.FreeGroup.freeGroupCongr σ)).surjective _

end ModMConsequences

/-! ### 3. Magnus Residual Nilpotence and Torsion-Freeness of $\mathrm{IA}(F(X))$ -/

section IATorsionFree

/-- **Magnus's Residual Nilpotence Theorem**: for every alphabet `X`, the intersection of the
lower central series of `FreeGroup X` is trivial. -/
theorem iInf_lowerCentralSeries_eq_bot (X : Type*) :
    (⨅ j : ℕ, (⊤ : Subgroup (_root_.FreeGroup X)).lowerCentralSeries j) = ⊥ := by
  rw [Subgroup.eq_bot_iff_forall]
  intro g hg
  rw [Subgroup.mem_iInf] at hg
  have hseries :
      _root_.FreeGroup.magnusSeries ℤ g =
        _root_.FreeGroup.magnusSeries ℤ (1 : _root_.FreeGroup X) := by
    rw [_root_.FreeGroup.magnusSeries_one]
    ext w
    have hv := (_root_.FreeGroup.vanishesBelow_iff w.toList.length
      (_root_.FreeGroup.magnusSeries ℤ g - 1)).mp
      (_root_.FreeGroup.vanishesBelow_magnusSeries_sub_one_of_mem_lowerCentralSeries
        (hg w.toList.length)) w (le_refl w.toList.length)
    have hsub : TauCeti.WordSeries.coeff w (_root_.FreeGroup.magnusSeries ℤ g - 1) =
        TauCeti.WordSeries.coeff w (_root_.FreeGroup.magnusSeries ℤ g) -
          TauCeti.WordSeries.coeff w (1 : TauCeti.WordSeries X ℤ) := by
      rw [sub_eq_add_neg, TauCeti.WordSeries.coeff_add, TauCeti.WordSeries.coeff_neg,
        sub_eq_add_neg]
    rwa [hsub, sub_eq_zero] at hv
  apply _root_.FreeGroup.magnusHom_int_injective X
  apply Subtype.ext
  apply Units.ext
  simpa [_root_.FreeGroup.magnusSeries_def] using hseries

/-- **Lower Central Factor Stability**: if `φ : MulAut G` induces the identity on `Gᵃᵇ`
(i.e. `g⁻¹ * φ g ∈ lowerCentralSeries ⊤ 1` for all `g : G`), then
`u⁻¹ * φ u ∈ lowerCentralSeries ⊤ (d + 1)` for all `d : ℕ` and `u ∈ lowerCentralSeries ⊤ d`. -/
theorem inv_mul_mem_lowerCentralSeries_succ {G : Type*} [Group G] (φ : MulAut G)
    (hφ : ∀ g : G, g⁻¹ * φ g ∈ (⊤ : Subgroup G).lowerCentralSeries 1) :
    ∀ (d : ℕ) {u : G}, u ∈ (⊤ : Subgroup G).lowerCentralSeries d →
      u⁻¹ * φ u ∈ (⊤ : Subgroup G).lowerCentralSeries (d + 1)
  | 0, u, _ => hφ u
  | d + 1, u, hu => by
    let lcs := (⊤ : Subgroup G).lowerCentralSeries
    let H : Subgroup G :=
      { carrier := {x : G | x ∈ lcs (d + 1) ∧ x⁻¹ * φ x ∈ lcs (d + 2)}
        one_mem' := ⟨(lcs (d + 1)).one_mem, by simp [(lcs (d + 2)).one_mem]⟩
        mul_mem' := by
          intro x y hx hy
          refine ⟨(lcs (d + 1)).mul_mem hx.left hy.left, ?_⟩
          have hid : (x * y)⁻¹ * φ (x * y) = (y⁻¹ * (x⁻¹ * φ x) * y) * (y⁻¹ * φ y) := by
            rw [map_mul]; group
          rw [hid]
          exact (lcs (d + 2)).mul_mem
            ((Subgroup.lowerCentralSeries_normal (⊤ : Subgroup G) (d + 2)).conj_mem' _
              hx.right y)
            hy.right
        inv_mem' := by
          intro x hx
          refine ⟨(lcs (d + 1)).inv_mem hx.left, ?_⟩
          have hid : (x⁻¹)⁻¹ * φ x⁻¹ = x * (x⁻¹ * φ x)⁻¹ * x⁻¹ := by rw [map_inv]; group
          rw [hid]
          exact (Subgroup.lowerCentralSeries_normal (⊤ : Subgroup G) (d + 2)).conj_mem _
            ((lcs (d + 2)).inv_mem hx.right) x }
    have hle : lcs (d + 1) ≤ H := by
      rw [show lcs (d + 1) = ⁅lcs d, ⊤⁆ from Subgroup.lowerCentralSeries_succ ⊤ d,
        Subgroup.commutator_le]
      rintro a ha b _
      refine ⟨Subgroup.commutator_mem_commutator ha trivial, ?_⟩
      let π : G →* G ⧸ lcs (d + 2) := QuotientGroup.mk' (lcs (d + 2))
      change ⁅a, b⁆⁻¹ * φ ⁅a, b⁆ ∈ lcs (d + 2)
      rw [← QuotientGroup.ker_mk' (lcs (d + 2)), MonoidHom.mem_ker]
      change π (⁅a, b⁆⁻¹ * φ ⁅a, b⁆) = 1
      rw [map_mul, map_inv, inv_mul_eq_one]
      let c := a⁻¹ * φ a
      let w := b⁻¹ * φ b
      have hc : c ∈ lcs (d + 1) := inv_mul_mem_lowerCentralSeries_succ φ hφ d ha
      have hw : w ∈ lcs 1 := hφ b
      have hπ_comm : ∀ {x y : G}, ⁅x, y⁆ ∈ lcs (d + 2) → Commute (π x) (π y) := fun {x y} hxy ↦ by
        have h1 : π ⁅x, y⁆ = 1 := (QuotientGroup.eq_one_iff _).mpr hxy
        rw [commutatorElement_def, map_mul, map_mul, map_mul, map_inv, map_inv] at h1
        calc π x * π y = (π x * π y * (π x)⁻¹ * (π y)⁻¹) * (π y * π x) := by group
          _ = π y * π x := by rw [h1, one_mul]
      have hπc_comm : ∀ x : G, π c * π x = π x * π c :=
        fun x ↦ (hπ_comm (Subgroup.commutator_mem_commutator hc trivial)).eq
      have hπaw_comm : Commute (π a) (π w) := hπ_comm <|
        ((PaperLib.Subgroup.isStronglyCentralFiltration_lowerCentralSeries (G := G)).right.right
          d 1) (Subgroup.commutator_mem_commutator ha hw)
      have hπaw_inv : π w * (π a)⁻¹ * (π w)⁻¹ = (π a)⁻¹ := by
        rw [hπaw_comm.inv_left.symm.eq]; group
      have hφab : φ ⁅a, b⁆ = ⁅a * c, b * w⁆ := by
        simp only [c, w, commutatorElement_def, map_mul, map_inv]; group
      rw [hφab]
      simp only [commutatorElement_def, map_mul, map_inv, mul_inv_rev]
      symm
      calc
        π a * π c * (π b * π w) * ((π c)⁻¹ * (π a)⁻¹) * ((π w)⁻¹ * (π b)⁻¹)
          = (π a * (π c * (π b * π w) * (π c)⁻¹)) * ((π a)⁻¹ * (π w)⁻¹ * (π b)⁻¹) := by group
        _ = (π a * ((π b * π w) * π c * (π c)⁻¹)) * ((π a)⁻¹ * (π w)⁻¹ * (π b)⁻¹) := by
          rw [← map_mul, hπc_comm (b * w), map_mul]
        _ = π a * π b * (π w * (π a)⁻¹ * (π w)⁻¹) * (π b)⁻¹ := by group
        _ = π a * π b * (π a)⁻¹ * (π b)⁻¹ := by rw [hπaw_inv]
    exact (hle hu).right

/-- The **Torelli automorphism subgroup**
`IA(FreeGroup X) = ker(Aut(FreeGroup X) → Aut((FreeGroup X)ᵃᵇ))`. -/
def iaSubgroup (X : Type*) : Subgroup (MulAut (_root_.FreeGroup X)) :=
  (MulAut.abelianizationHom (_root_.FreeGroup X)).ker

/-- Membership characterization for `PaperLib.FreeGroup.iaSubgroup`. -/
theorem mem_iaSubgroup_iff {X : Type*} {φ : MulAut (_root_.FreeGroup X)} :
    φ ∈ iaSubgroup X ↔ φ.abelianizationCongr = 1 := by
  rw [iaSubgroup, MonoidHom.mem_ker, MulAut.abelianizationHom_apply]

/-- Inner conjugations belong to `PaperLib.FreeGroup.iaSubgroup`. -/
theorem conj_mem_iaSubgroup {X : Type*} (w : _root_.FreeGroup X) :
    MulAut.conj w ∈ iaSubgroup X :=
  MulAut.OutAut.innerAut_le_ker_abelianizationHom (_root_.FreeGroup X) ⟨w, rfl⟩

/-- **Torsion-Freeness of $\mathrm{IA}(F(X))$**: for every alphabet `X`, the Torelli
automorphism subgroup `PaperLib.FreeGroup.iaSubgroup X` is torsion-free. -/
theorem isMulTorsionFree_iaSubgroup (X : Type*) : IsMulTorsionFree (iaSubgroup X) := by
  refine .of_not_isOfFinOrder fun ⟨φ, hφ_mem⟩ hne_sub hfin ↦ hne_sub ?_
  rw [isOfFinOrder_iff_pow_eq_one] at hfin
  obtain ⟨m, hmpos, hm⟩ := hfin
  have hφm : φ ^ m = 1 := congrArg Subtype.val hm
  apply Subtype.ext
  change φ = 1
  have hφ_ab : ∀ x : _root_.FreeGroup X,
      x⁻¹ * φ x ∈ (⊤ : Subgroup (_root_.FreeGroup X)).lowerCentralSeries 1 := by
    intro x
    rw [Subgroup.top_lowerCentralSeries_one, ← Group.Abelianization.ker_of]
    rw [mem_iaSubgroup_iff] at hφ_mem
    have h1 : Group.Abelianization.of (φ x) = Group.Abelianization.of x := by
      simpa using DFunLike.congr_fun hφ_mem (Group.Abelianization.of x)
    rw [MonoidHom.mem_ker, map_mul, map_inv, h1, inv_mul_cancel]
  by_contra hne
  have hex : ∃ x₀ : _root_.FreeGroup X, x₀⁻¹ * φ x₀ ≠ 1 := by
    by_contra h
    push Not at h
    exact hne (MulEquiv.ext fun x ↦ (inv_mul_eq_one.mp (h x)).symm)
  obtain ⟨x₀, hx₀⟩ := hex
  have hres : ∃ j : ℕ, ∃ x : _root_.FreeGroup X,
      x⁻¹ * φ x ∉ (⊤ : Subgroup (_root_.FreeGroup X)).lowerCentralSeries j := by
    by_contra h
    push Not at h
    apply hx₀
    have hmem : x₀⁻¹ * φ x₀ ∈
        ⨅ j : ℕ, (⊤ : Subgroup (_root_.FreeGroup X)).lowerCentralSeries j :=
      Subgroup.mem_iInf.mpr fun j ↦ h j x₀
    rwa [iInf_lowerCentralSeries_eq_bot, Subgroup.mem_bot] at hmem
  classical
  let j := Nat.find hres
  have hj : ∃ x : _root_.FreeGroup X,
      x⁻¹ * φ x ∉ (⊤ : Subgroup (_root_.FreeGroup X)).lowerCentralSeries j :=
    Nat.find_spec hres
  have hj0 : j ≠ 0 := by
    rintro hjz; obtain ⟨x, hx⟩ := hj; rw [hjz, Subgroup.lowerCentralSeries_zero] at hx
    exact hx trivial
  have hj1 : j ≠ 1 := by
    rintro hjo; obtain ⟨x, hx⟩ := hj; rw [hjo] at hx; exact hx (hφ_ab x)
  let k := j - 1
  have hjk : j = k + 1 := by omega
  have hmin : ∀ x : _root_.FreeGroup X,
      x⁻¹ * φ x ∈ (⊤ : Subgroup (_root_.FreeGroup X)).lowerCentralSeries k := by
    intro x; by_contra hx; exact Nat.find_min hres (by omega : k < j) ⟨x, hx⟩
  obtain ⟨x₁, hx₁⟩ := hj
  rw [hjk] at hx₁
  apply hx₁
  let L := (⊤ : Subgroup (_root_.FreeGroup X)).lowerCentralSeries (k + 1)
  let π : _root_.FreeGroup X →* _root_.FreeGroup X ⧸ L := QuotientGroup.mk' L
  let u := x₁⁻¹ * φ x₁
  have hu : u ∈ (⊤ : Subgroup (_root_.FreeGroup X)).lowerCentralSeries k := hmin x₁
  have hφu : u⁻¹ * φ u ∈ L := inv_mul_mem_lowerCentralSeries_succ φ hφ_ab k hu
  have hπu : π (φ u) = π u := by
    have h1 : π (u⁻¹ * φ u) = 1 := (QuotientGroup.eq_one_iff _).mpr hφu
    rw [map_mul, map_inv, inv_mul_eq_one] at h1; exact h1.symm
  have hπφx : π (φ x₁) = π x₁ * π u := by
    have hx : φ x₁ = x₁ * u := by simp [u]
    rw [hx, map_mul]
  have hpow : ∀ r : ℕ, π ((φ ^ r) x₁) = π x₁ * (π u) ^ r := by
    intro r
    induction r with
    | zero => simp
    | succ r ih =>
      have hdiff : ((φ ^ r) x₁)⁻¹ * (x₁ * u ^ r) ∈ L := by
        rw [← QuotientGroup.ker_mk' L, MonoidHom.mem_ker]
        change π (((φ ^ r) x₁)⁻¹ * (x₁ * u ^ r)) = 1
        rw [map_mul, map_inv, map_mul, map_pow, ih, inv_mul_eq_one]
      have hφdiff : φ (((φ ^ r) x₁)⁻¹ * (x₁ * u ^ r)) ∈ L :=
        (Subgroup.characteristic_iff_map_le.mp
          (Subgroup.lowerCentralSeries_characteristic ⊤ (k + 1)) φ) ⟨_, hdiff, rfl⟩
      have h1 : π (φ ((φ ^ r) x₁)) = π (φ x₁) * (π (φ u)) ^ r := by
        have hq : π (φ (((φ ^ r) x₁)⁻¹ * (x₁ * u ^ r))) = 1 :=
          (QuotientGroup.eq_one_iff _).mpr hφdiff
        simp only [map_mul, map_inv, map_pow] at hq
        exact inv_mul_eq_one.mp hq
      rw [pow_succ', MulAut.mul_apply, h1, hπφx, hπu, mul_assoc, ← pow_succ']
  have hm_eq := hpow m
  rw [hφm, MulAut.one_apply] at hm_eq
  have hum : u ^ m ∈ L := by
    rw [← QuotientGroup.ker_mk' L, MonoidHom.mem_ker]
    change π (u ^ m) = 1; rw [map_pow]
    simpa [mul_assoc] using congrArg (fun a ↦ (π x₁)⁻¹ * a) hm_eq.symm
  let F := PaperLib.Subgroup.isStronglyCentralFiltration_lowerCentralSeries
    (G := _root_.FreeGroup X)
  let ubar : F.GradedPiece k := F.gradedSymbol k ⟨u, hu⟩
  have hmubar : (m : ℤ) • ubar = 0 := by
    have hpow_eq : (m : ℕ) • ubar =
        F.gradedSymbol k ⟨u ^ m, (Subgroup.lowerCentralSeries ⊤ k).pow_mem hu m⟩ :=
      (F.gradedSymbol_pow k ⟨u, hu⟩ m).symm
    have hzero : F.gradedSymbol k ⟨u ^ m, (Subgroup.lowerCentralSeries ⊤ k).pow_mem hu m⟩ =
        0 := (F.gradedSymbol_eq_zero_iff k _).mpr hum
    rw [natCast_zsmul, hpow_eq, hzero]
  let b := Module.Free.chooseBasis ℤ (F.GradedPiece k)
  have hubar_zero : ubar = 0 := by
    apply b.repr.injective
    ext t
    have hrepr : (m : ℤ) * b.repr ubar t = 0 := by
      have h := congrArg (fun f ↦ f t) (map_zsmul b.repr (m : ℤ) ubar)
      rw [hmubar, map_zero] at h
      simpa using h.symm
    rw [map_zero]
    exact (mul_eq_zero.mp hrepr).resolve_left (Int.natCast_ne_zero.mpr (by omega))
  exact (F.gradedSymbol_eq_zero_iff k ⟨u, hu⟩).mp hubar_zero

end IATorsionFree

/-! ### 4. Torsion-Freeness of $\mathrm{IO}_n$ (Baumslag--Taylor Theorem) -/

section IOTorsionFree

/-- The outer Torelli subgroup `IO_n = ker(outAbGLHom n) ⊴ OutAut (FreeGroup (Fin n))`. -/
noncomputable def ioSubgroup (n : ℕ) :
    Subgroup (MulAut.OutAut (_root_.FreeGroup (Fin n))) :=
  (outAbGLHom n).ker

/-- Kernel identification `(outAbGLHom n).ker = PaperLib.FreeGroup.ioSubgroup n`. -/
@[simp]
theorem ker_outAbGLHom (n : ℕ) : (outAbGLHom n).ker = ioSubgroup n := by
  rfl

/-- Membership characterization for `PaperLib.FreeGroup.ioSubgroup`. -/
theorem mem_ioSubgroup_iff {n : ℕ} {x : MulAut.OutAut (_root_.FreeGroup (Fin n))} :
    x ∈ ioSubgroup n ↔ outAbGLHom n x = 1 := by
  rfl

/-- Identification of `(FreeGroup.abGLHom n).ker` with `PaperLib.FreeGroup.iaSubgroup (Fin n)`. -/
theorem ker_abGLHom_eq_iaSubgroup (n : ℕ) :
    (_root_.FreeGroup.abGLHom n).ker = iaSubgroup (Fin n) := by
  ext φ
  rw [MonoidHom.mem_ker, mem_iaSubgroup_iff]
  constructor
  · intro h
    ext z
    apply (_root_.FreeGroup.abelianizationEquivPi n).injective
    rw [_root_.FreeGroup.abelianizationEquivPi_map_aut φ z]
    have hm : _root_.FreeGroup.abMatrix φ = 1 := by
      simpa using congrArg Units.val h
    rw [hm, Matrix.one_mulVec, ofAdd_toAdd]
    simp
  · intro h
    apply Units.ext
    ext i j
    have h1 := congrArg
      (fun x ↦ Multiplicative.toAdd (_root_.FreeGroup.abelianizationEquivPi n x) i)
      (DFunLike.congr_fun h (Group.Abelianization.of (_root_.FreeGroup.of j)))
    rw [MulAut.one_apply, _root_.FreeGroup.abelianizationEquivPi_map_aut, toAdd_ofAdd,
      _root_.FreeGroup.abelianizationEquivPi_of_of, toAdd_ofAdd,
      Matrix.mulVec_single_one, Matrix.col_apply, Pi.single_apply] at h1
    simpa [Matrix.one_apply, eq_comm] using h1

/-- An outer class `outAutMk _ φ` lies in `PaperLib.FreeGroup.ioSubgroup n` if and only if
`φ ∈ PaperLib.FreeGroup.iaSubgroup (Fin n)`. -/
theorem outAutMk_mem_ioSubgroup_iff_mem_iaSubgroup (n : ℕ)
    (φ : MulAut (_root_.FreeGroup (Fin n))) :
    MulAut.outAutMk (_root_.FreeGroup (Fin n)) φ ∈ ioSubgroup n ↔
      φ ∈ iaSubgroup (Fin n) := by
  rw [ioSubgroup, MonoidHom.mem_ker, MulAut.outAutMk_apply, outAbGLHom_mk,
    ← MonoidHom.mem_ker, ker_abGLHom_eq_iaSubgroup]

private lemma exists_prime_order_of_not_isMulTorsionFree {G : Type*} [Group G]
    (h : ¬ IsMulTorsionFree G) : ∃ (p : ℕ) (a : G), p.Prime ∧ a ≠ 1 ∧ a ^ p = 1 := by
  obtain ⟨g, hgne, hfin⟩ := not_isMulTorsionFree_iff_isOfFinOrder.mp h
  have hord : 1 < orderOf g := by
    have hpos := hfin.orderOf_pos
    have hne1 : orderOf g ≠ 1 := fun h1 ↦ hgne (orderOf_eq_one_iff.mp h1)
    omega
  obtain ⟨p, hp, k, hk⟩ := Nat.exists_prime_and_dvd hord.ne'
  refine ⟨p, g ^ k, hp, fun h1 ↦ ?_, by rw [← pow_mul, mul_comm, ← hk, pow_orderOf_eq_one]⟩
  have hdiv := orderOf_dvd_of_pow_eq_one h1
  have hkpos : 0 < k := Nat.pos_of_ne_zero fun hk0 ↦ by rw [hk0, mul_zero] at hk; omega
  have hle := Nat.le_of_dvd hkpos hdiv
  have := hp.two_le; nlinarith

private lemma isFreeGroup_coprod_same {A B : Type} [Group A] [Group B]
    [IsFreeGroup A] [IsFreeGroup B] : IsFreeGroup (Monoid.Coprod A B) := by
  have : ∀ b : Bool, IsFreeGroup (cond b B A) := Bool.rec ‹IsFreeGroup A› ‹IsFreeGroup B›
  exact IsFreeGroup.ofMulEquiv (Group.coprodEquivCoprodIBool A B).symm

private lemma isFreeGroup_of_fg_isVirtuallyFree_isMulTorsionFree (G : Type) [Group G]
    [Group.FG G] [Group.IsVirtuallyFree G] [IsMulTorsionFree G] : IsFreeGroup G := by
  suffices h : ∀ (m : ℕ) (K : Type) [Group K] [Group.FG K] [Group.IsVirtuallyFree K]
      [IsMulTorsionFree K], Group.rank K = m → IsFreeGroup K from h (Group.rank G) G rfl
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro K _ _ _ _ hm
    by_cases hnt : Nontrivial K
    · have : Infinite K := by
        obtain ⟨k, hk⟩ := exists_ne (1 : K)
        exact Infinite.of_injective (fun t : ℕ ↦ k ^ t) fun a b hab ↦
          (IsMulTorsionFree.pow_right_inj hk).mp hab
      obtain ⟨S₀, _, hS₀⟩ := Group.rank_spec K
      let S : Set K := (S₀ : Set K) ∪ (S₀ : Set K)⁻¹
      have hS_fin : S.Finite := S₀.finite_toSet.union S₀.finite_toSet.inv
      have hS_symm : S⁻¹ ⊆ S := fun x hx ↦ by
        rcases Set.mem_inv.mp hx with hx | hx
        · exact .inr hx
        · exact .inl (by simpa using hx)
      have hS_gen : Subgroup.closure S = ⊤ := top_unique <|
        hS₀.symm.trans_le (Subgroup.closure_mono Set.subset_union_left)
      have hex_cut := Group.exists_properAlmostInvariant_of_infinite_isVirtuallyFree
        hS_fin hS_symm hS_gen
      rcases Group.exists_coprod_splitting_of_properAlmostInvariant
          hS_fin hS_symm hS_gen hex_cut with
        ⟨H₁, H₂, _, _, ⟨e⟩⟩ | ⟨H₁, ⟨e⟩⟩
      · obtain ⟨_, _, hlt₁, hlt₂⟩ := Group.rank_lt_of_mulEquiv_coprod e
        have : IsMulTorsionFree H₁ :=
          PaperLib.Group.isMulTorsionFree_of_injective H₁.subtype_injective inferInstance
        have : IsMulTorsionFree H₂ :=
          PaperLib.Group.isMulTorsionFree_of_injective H₂.subtype_injective inferInstance
        have : IsFreeGroup H₁ := ih (Group.rank H₁) (hm ▸ hlt₁) H₁ rfl
        have : IsFreeGroup H₂ := ih (Group.rank H₂) (hm ▸ hlt₂) H₂ rfl
        have : IsFreeGroup (Monoid.Coprod H₁ H₂) := isFreeGroup_coprod_same
        exact IsFreeGroup.ofMulEquiv e.symm
      · have : Group.FG (Monoid.Coprod H₁ (Multiplicative ℤ)) :=
          Group.fg_of_surjective (f := e.toMonoidHom) e.surjective
        have : Group.FG H₁ := (Group.fg_of_fg_coprod H₁ (Multiplicative ℤ)).left
        have : Group.FG (Multiplicative ℤ) := (Group.fg_of_fg_coprod H₁ (Multiplicative ℤ)).right
        have : IsFreeGroup (Multiplicative ℤ) :=
          IsFreeGroup.ofMulEquiv (_root_.FreeGroup.mulEquivIntOfUnique (α := Unit))
        have hZ_rank : Group.rank (Multiplicative ℤ) = 1 := by
          rw [← Group.rank_congr (_root_.FreeGroup.mulEquivIntOfUnique (α := Unit)),
            _root_.FreeGroup.rank_eq_card, Nat.card_unique]
        have hrank_eq : Group.rank K = Group.rank H₁ + 1 :=
          ((Group.rank_congr e).trans (Group.rank_coprod_eq H₁ (Multiplicative ℤ))).trans
            (by rw [hZ_rank])
        have : IsMulTorsionFree H₁ :=
          PaperLib.Group.isMulTorsionFree_of_injective H₁.subtype_injective inferInstance
        have : IsFreeGroup H₁ := ih (Group.rank H₁) (by omega) H₁ rfl
        have : IsFreeGroup (Monoid.Coprod H₁ (Multiplicative ℤ)) := isFreeGroup_coprod_same
        exact IsFreeGroup.ofMulEquiv e.symm
    · rw [not_nontrivial_iff_subsingleton] at hnt
      have e_empty : _root_.FreeGroup PEmpty.{1} ≃* K :=
        { toFun := fun _ ↦ 1, invFun := fun _ ↦ 1
          left_inv := fun x ↦ by
            induction x using _root_.FreeGroup.induction_on with
            | one => rfl | of a => exact PEmpty.elim a | inv_of a => exact PEmpty.elim a
            | mul _ _ hx hy => rw [← hx, ← hy, mul_one]
          right_inv := fun _ ↦ Subsingleton.elim _ _
          map_mul' := fun _ _ ↦ (mul_one 1).symm }
      exact IsFreeGroup.ofMulEquiv e_empty

/-- **Baumslag--Taylor Theorem (IO_n Torsion-Freeness)**: for every `n : ℕ`, the outer Torelli
subgroup `PaperLib.FreeGroup.ioSubgroup n` is torsion-free. -/
theorem isMulTorsionFree_ioSubgroup (n : ℕ) : IsMulTorsionFree (ioSubgroup n) := by
  rcases Nat.lt_trichotomy n 1 with hn0 | rfl | hn2
  · obtain rfl : n = 0 := by omega
    have : Subsingleton (_root_.FreeGroup (Fin 0)) := ⟨fun a b ↦ by
      have h1 : ∀ w : _root_.FreeGroup (Fin 0), w = 1 := fun w ↦ by
        induction w using _root_.FreeGroup.induction_on with
        | one => rfl | of j => exact Fin.elim0 j | inv_of j _ => exact Fin.elim0 j
        | mul _ _ ih1 ih2 => rw [ih1, ih2, mul_one]
      rw [h1 a, h1 b]⟩
    have : Subsingleton (MulAut (_root_.FreeGroup (Fin 0))) :=
      ⟨fun _ _ ↦ MulEquiv.ext fun _ ↦ Subsingleton.elim _ _⟩
    have : Subsingleton (MulAut.OutAut (_root_.FreeGroup (Fin 0))) :=
      QuotientGroup.mk_surjective.subsingleton
    infer_instance
  · have hinj : Function.Injective (outAbGLHom 1) := by
      rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff]; intro x hx
      obtain ⟨φ, rfl⟩ := MulAut.outAutMk_surjective (_root_.FreeGroup (Fin 1)) x
      have hx' : _root_.FreeGroup.abGLHom 1 φ = 1 := hx
      have hφ : φ = 1 := by
        apply _root_.FreeGroup.mulAut_ext_of; intro i; fin_cases i
        change φ (_root_.FreeGroup.of 0) = _root_.FreeGroup.of 0
        have hm : _root_.FreeGroup.abMatrix φ 0 0 = 1 := by
          simpa using congrArg
            (fun (A : Matrix.GeneralLinearGroup (Fin 1) ℤ) ↦ (A : Matrix (Fin 1) (Fin 1) ℤ) 0 0)
            hx'
        have hword : ∀ w : _root_.FreeGroup (Fin 1),
            w = _root_.FreeGroup.of 0 ^ _root_.FreeGroup.expSum 0 w := fun w ↦ by
          induction w using _root_.FreeGroup.induction_on with
          | one => simp
          | of j => fin_cases j; simp
          | inv_of j _ => fin_cases j; simp [zpow_neg]
          | mul _ _ ih1 ih2 =>
            rw [_root_.FreeGroup.expSum_mul, zpow_add]; conv_lhs => rw [ih1, ih2]
        rw [hword (φ (_root_.FreeGroup.of 0)), ← _root_.FreeGroup.abMatrix_apply, hm, zpow_one]
      rw [hφ, map_one]; exact Subgroup.one_mem _
    rw [ioSubgroup, (MonoidHom.ker_eq_bot_iff (outAbGLHom 1)).mpr hinj]
    infer_instance
  · by_contra hnot
    obtain ⟨p, ⟨αbar, hαbar_mem⟩, hp, hαbar_ne, hαbar_pow⟩ :=
      exists_prime_order_of_not_isMulTorsionFree hnot
    have hαbar_ne' : αbar ≠ 1 := fun h ↦ hαbar_ne (Subtype.ext h)
    obtain ⟨α, rfl⟩ := MulAut.outAutMk_surjective (_root_.FreeGroup (Fin n)) αbar
    have hα_ia : α ∈ iaSubgroup (Fin n) :=
      (outAutMk_mem_ioSubgroup_iff_mem_iaSubgroup n α).mp hαbar_mem
    have hαp_inn : α ^ p ∈ MulAut.innerAut (_root_.FreeGroup (Fin n)) := by
      rw [← MulAut.ker_outAutMk (_root_.FreeGroup (Fin n)), MonoidHom.mem_ker, map_pow]
      exact congrArg Subtype.val hαbar_pow
    obtain ⟨g, hg_eq⟩ := hαp_inn
    have : Nontrivial (Fin n) := ⟨⟨0, by omega⟩, ⟨1, by omega⟩, Fin.ne_of_val_ne (by simp)⟩
    have hαg : α g = g := by
      have hconj : MulAut.conj (α g) = MulAut.conj g := by
        rw [← MulAut.mul_conj_mul_inv α g, hg_eq, ← zpow_natCast]; group
      have hmem : g⁻¹ * α g ∈ Subgroup.center (_root_.FreeGroup (Fin n)) := by
        rw [Subgroup.mem_center_iff]; intro w
        have hw := DFunLike.congr_fun hconj w
        simp only [MulAut.conj_apply] at hw
        calc
          w * (g⁻¹ * α g) = g⁻¹ * (g * w * g⁻¹) * α g := by group
          _ = g⁻¹ * (α g * w * (α g)⁻¹) * α g := by rw [← hw]
          _ = (g⁻¹ * α g) * w := by group
      rw [_root_.FreeGroup.center_eq_bot_of_nontrivial, Subgroup.mem_bot] at hmem
      exact (inv_mul_eq_one.mp hmem).symm
    let act : Multiplicative ℤ →* MulAut (_root_.FreeGroup (Fin n)) :=
      { toFun := fun k ↦ α ^ (Multiplicative.toAdd k)
        map_one' := by simp
        map_mul' := fun a b ↦ by simp [toAdd_mul, zpow_add] }
    let E := _root_.FreeGroup (Fin n) ⋊[act] Multiplicative ℤ
    let z : E := ⟨g⁻¹, Multiplicative.ofAdd (p : ℤ)⟩
    have hact_k_g : ∀ k : ℤ, (α ^ k) g = g := fun k ↦ by
      induction k using Int.induction_on with
      | zero => simp
      | succ i ih => rw [zpow_add, zpow_one, MulAut.mul_apply, hαg, ih]
      | pred i ih =>
        rw [sub_eq_add_neg, zpow_add, zpow_neg_one, MulAut.mul_apply,
          show α⁻¹ g = g by conv_lhs => rw [← hαg]; simp, ih]
    have hz_center : z ∈ Subgroup.center E := by
      rw [Subgroup.mem_center_iff]; rintro ⟨w, k⟩; ext
      · dsimp only [E, z]
        rw [SemidirectProduct.mul_left, SemidirectProduct.mul_left]
        simp only [act, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd, zpow_natCast, ← hg_eq,
          MulAut.conj_apply]
        rw [show (α ^ Multiplicative.toAdd k) g⁻¹ = g⁻¹ by rw [map_inv, hact_k_g]]; group
      · dsimp only [E, z]
        rw [SemidirectProduct.mul_right, SemidirectProduct.mul_right]
        apply Multiplicative.toAdd.injective
        rw [toAdd_mul, toAdd_mul, toAdd_ofAdd, add_comm]
    let Z : Subgroup E := Subgroup.zpowers z
    have : Z.Normal := Subgroup.normal_of_le_center (Subgroup.zpowers_le.mpr hz_center)
    have hz_right : ∀ k : ℤ, (z ^ k).right = Multiplicative.ofAdd (k * (p : ℤ)) := fun k ↦ by
      change SemidirectProduct.rightHom (z ^ k) = _
      rw [map_zpow]
      exact Multiplicative.toAdd.injective (by rw [toAdd_zpow, zsmul_eq_mul]; rfl)
    let G := E ⧸ Z
    let qZ : E →* G := QuotientGroup.mk' Z
    let ι : _root_.FreeGroup (Fin n) →* G := qZ.comp SemidirectProduct.inl
    let t : G := qZ ⟨1, Multiplicative.ofAdd 1⟩
    have hι_inj : Function.Injective ι := by
      rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff]; intro w hw
      have hw' : QuotientGroup.mk (SemidirectProduct.inl w : E) = (1 : G) := hw
      obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp ((QuotientGroup.eq_one_iff _).mp hw')
      have hk2 := congrArg SemidirectProduct.right hk
      rw [hz_right] at hk2
      have hk0 : k = 0 :=
        (mul_eq_zero.mp (by simpa using congrArg Multiplicative.toAdd hk2)).resolve_right
          (Int.natCast_ne_zero.mpr hp.ne_zero)
      subst hk0; simp only [zpow_zero] at hk
      exact (congrArg SemidirectProduct.left hk).symm
    let H : Subgroup G := ι.range
    let eH : _root_.FreeGroup (Fin n) ≃* H := MonoidHom.ofInjective hι_inj
    let modP : Multiplicative ℤ →* Multiplicative (ZMod p) :=
      AddMonoidHom.toMultiplicative (Int.castAddHom (ZMod p))
    let πE : E →* Multiplicative (ZMod p) := modP.comp SemidirectProduct.rightHom
    have hZ_le_ker : Z ≤ πE.ker := by
      rw [Subgroup.zpowers_le, MonoidHom.mem_ker, MonoidHom.comp_apply]
      change Multiplicative.ofAdd (((p : ℤ) : ZMod p)) = 1; simp
    let π : G →* Multiplicative (ZMod p) := QuotientGroup.lift Z πE hZ_le_ker
    have hπ_surj : Function.Surjective π := fun c ↦ by
      obtain ⟨a, rfl⟩ := Multiplicative.ofAdd.surjective c
      obtain ⟨k, rfl⟩ := ZMod.intCast_surjective a
      exact ⟨qZ ⟨1, Multiplicative.ofAdd k⟩, rfl⟩
    have hH_eq_ker : H = π.ker := by
      ext y; obtain ⟨⟨w, k⟩, rfl⟩ := QuotientGroup.mk_surjective y
      rw [MonoidHom.mem_ker]
      change (QuotientGroup.mk ⟨w, k⟩ : G) ∈ H ↔ πE ⟨w, k⟩ = 1
      constructor
      · rintro ⟨x, hx⟩
        have h1 : πE (⟨x, 1⟩⁻¹ * ⟨w, k⟩) = 1 := hZ_le_ker (QuotientGroup.eq.mp hx)
        rw [map_mul, map_inv] at h1
        have hx1 : πE ⟨x, 1⟩ = 1 := by
          change Multiplicative.ofAdd ((Multiplicative.toAdd (1 : Multiplicative ℤ) : ℤ) :
            ZMod p) = 1; simp
        rwa [hx1, inv_one, one_mul] at h1
      · intro hk
        have hkz : ((Multiplicative.toAdd k : ℤ) : ZMod p) = 0 :=
          congrArg Multiplicative.toAdd hk
        obtain ⟨m, hm⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hkz
        have hmk : (⟨w, k⟩ * z ^ (-m) : E).right = 1 := by
          rw [SemidirectProduct.mul_right, hz_right]
          apply Multiplicative.toAdd.injective; rw [toAdd_mul, toAdd_ofAdd, toAdd_one, hm]; ring
        refine ⟨(⟨w, k⟩ * z ^ (-m) : E).left, ?_⟩
        have hpair : (⟨(⟨w, k⟩ * z ^ (-m) : E).left, 1⟩ : E) = ⟨w, k⟩ * z ^ (-m) := by
          ext <;> [rfl; exact hmk.symm]
        change qZ ⟨(⟨w, k⟩ * z ^ (-m) : E).left, 1⟩ = QuotientGroup.mk ⟨w, k⟩
        dsimp only [qZ]
        rw [QuotientGroup.mk'_apply, hpair, QuotientGroup.mk_mul,
          (QuotientGroup.eq_one_iff _).mpr (Subgroup.mem_zpowers_iff.mpr ⟨-m, rfl⟩), mul_one]
    have : NeZero p := ⟨hp.ne_zero⟩
    have hcard_Zp : Fintype.card (Multiplicative (ZMod p)) = p := by
      rw [Fintype.card_of_bijective Multiplicative.toAdd.bijective, ZMod.card]
    have hH_index : H.index = p := by
      rw [Subgroup.index, show Nat.card (G ⧸ H) = Nat.card (Multiplicative (ZMod p)) from by
        rw [hH_eq_ker]
        exact Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective π hπ_surj).toEquiv,
        Nat.card_eq_fintype_card, hcard_Zp]
    have hH_fi : H.FiniteIndex :=
      (Subgroup.finiteIndex_iff).mpr (by rw [hH_index]; exact hp.ne_zero)
    have : Group.FG G := Group.fg_of_exists_mulEquiv_freeGroupFin ⟨H, n, hH_fi, ⟨eH⟩⟩
    have : Group.IsVirtuallyFree G :=
      Group.isVirtuallyFree_of_exists_mulEquiv_freeGroupFin ⟨H, n, hH_fi, ⟨eH⟩⟩
    have ht_conj : ∀ x : _root_.FreeGroup (Fin n), t * ι x * t⁻¹ = ι (α x) := fun x ↦ by
      change qZ (SemidirectProduct.inr (Multiplicative.ofAdd 1)) * qZ (SemidirectProduct.inl x) *
          (qZ (SemidirectProduct.inr (Multiplicative.ofAdd 1)))⁻¹ =
        qZ (SemidirectProduct.inl (α x))
      rw [← map_inv, ← map_mul, ← map_mul, ← map_inv SemidirectProduct.inr,
        ← SemidirectProduct.inl_aut]; simp [act]
    have ht_zpow_conj : ∀ (k : ℤ) (x : _root_.FreeGroup (Fin n)),
        t ^ k * ι x * (t ^ k)⁻¹ = ι ((α ^ k) x) := fun k x ↦ by
      induction k using Int.induction_on generalizing x with
      | zero => simp
      | succ i ih =>
        rw [zpow_add, zpow_one, zpow_add, zpow_one, MulAut.mul_apply]
        calc t ^ i * t * ι x * (t ^ i * t)⁻¹ = t ^ i * (t * ι x * t⁻¹) * (t ^ i)⁻¹ := by group
          _ = t ^ i * ι (α x) * (t ^ i)⁻¹ := by rw [ht_conj]
          _ = ι ((α ^ i) (α x)) := ih (α x)
      | pred i ih =>
        rw [sub_eq_add_neg, zpow_add, zpow_neg_one, zpow_add, zpow_neg_one, MulAut.mul_apply]
        have hinv : t⁻¹ * ι x * t = ι (α⁻¹ x) := by
          calc t⁻¹ * ι x * t = t⁻¹ * ι (α (α⁻¹ x)) * t := by simp
            _ = t⁻¹ * (t * ι (α⁻¹ x) * t⁻¹) * t := by rw [ht_conj]
            _ = ι (α⁻¹ x) := by group
        calc t ^ (-(i : ℤ)) * t⁻¹ * ι x * (t ^ (-(i : ℤ)) * t⁻¹)⁻¹
            = t ^ (-(i : ℤ)) * (t⁻¹ * ι x * t) * (t ^ (-(i : ℤ)))⁻¹ := by group
          _ = t ^ (-(i : ℤ)) * ι (α⁻¹ x) * (t ^ (-(i : ℤ)))⁻¹ := by rw [hinv]
          _ = ι ((α ^ (-(i : ℤ))) (α⁻¹ x)) := ih (α⁻¹ x)
    have hG_tf : IsMulTorsionFree G := by
      by_contra hG_not_tf
      obtain ⟨q, y, hq, hy_ne, hy_pow⟩ := exists_prime_order_of_not_isMulTorsionFree hG_not_tf
      have hπy_ne : π y ≠ 1 := fun h1 ↦ by
        have hyH_fin : IsOfFinOrder (⟨y, hH_eq_ker ▸ h1⟩ : H) :=
          (isOfFinOrder_iff_pow_eq_one).mpr ⟨q, hq.pos, Subtype.ext hy_pow⟩
        exact hy_ne (congrArg Subtype.val
          (PaperLib.Group.eq_one_of_isOfFinOrder
            (PaperLib.Group.isMulTorsionFree_of_mulEquiv eH inferInstance) hyH_fin))
      have hord_dvd_p : orderOf (π y) ∣ p :=
        orderOf_dvd_of_pow_eq_one (by simpa [hcard_Zp] using pow_card_eq_one (x := π y))
      have hord_eq_p : orderOf (π y) = p :=
        (hp.eq_one_or_self_of_dvd _ hord_dvd_p).resolve_left fun h1 ↦
          hπy_ne (orderOf_eq_one_iff.mp h1)
      have hqp : q = p :=
        ((hq.eq_one_or_self_of_dvd _ (hord_eq_p ▸ orderOf_dvd_of_pow_eq_one
          (by rw [← map_pow, hy_pow, map_one]))).resolve_left hp.ne_one).symm
      rw [hqp] at hy_pow
      have hzpow_top : Subgroup.zpowers (π y) = ⊤ := by
        have : Finite (Multiplicative (ZMod p)) :=
          Finite.of_equiv (ZMod p) Multiplicative.toAdd.symm
        apply Subgroup.eq_top_of_card_eq
        rw [Nat.card_zpowers, hord_eq_p, Nat.card_eq_fintype_card, hcard_Zp]
      obtain ⟨r₀, hr₀⟩ := Subgroup.mem_zpowers_iff.mp
        (hzpow_top.symm ▸ Subgroup.mem_top (π t) : π t ∈ Subgroup.zpowers (π y))
      let r := Int.toNat (r₀ % p)
      have hr : π (y ^ r) = π t := by
        have hmod : (r₀ % (p : ℤ)) = (r : ℤ) :=
          (Int.toNat_of_nonneg (Int.emod_nonneg r₀ (Int.natCast_ne_zero.mpr hp.ne_zero))).symm
        have hpow_p : (π y) ^ (p : ℤ) = 1 := by rw [zpow_natCast, ← map_pow, hy_pow, map_one]
        have hdiv : (π y) ^ r₀ = (π y) ^ (r₀ % (p : ℤ)) := by
          conv_lhs => rw [← Int.mul_ediv_add_emod r₀ p]
          rw [zpow_add, zpow_mul, hpow_p, one_zpow, one_mul]
        rw [map_pow, ← zpow_natCast, ← hmod, ← hdiv, hr₀]
      let y' := y ^ r
      have hy'_pow : y' ^ p = 1 := by
        dsimp [y']; rw [← pow_mul, mul_comm, pow_mul, hy_pow, one_pow]
      obtain ⟨w, hw⟩ := (hH_eq_ker ▸ (by
        rw [MonoidHom.mem_ker, map_mul, map_inv, hr, inv_mul_cancel]) : t⁻¹ * y' ∈ H)
      have hy'_eq : y' = t * ι w := by rw [hw]; group
      let β : MulAut (_root_.FreeGroup (Fin n)) := α * MulAut.conj w
      have hconj_y' : ∀ x : _root_.FreeGroup (Fin n), y' * ι x * y'⁻¹ = ι (β x) := fun x ↦ by
        rw [hy'_eq]
        calc t * ι w * ι x * (t * ι w)⁻¹ = t * (ι w * ι x * (ι w)⁻¹) * t⁻¹ := by group
          _ = t * ι (w * x * w⁻¹) * t⁻¹ := by rw [← map_inv, ← map_mul, ← map_mul]
          _ = ι (β x) := ht_conj _
      have hconj_pow : ∀ k : ℕ, ∀ x : _root_.FreeGroup (Fin n),
          y' ^ k * ι x * (y' ^ k)⁻¹ = ι ((β ^ k) x) := fun k ↦ by
        induction k with
        | zero => intro x; simp
        | succ k ih =>
          intro x; rw [pow_succ, pow_succ, MulAut.mul_apply]
          calc y' ^ k * y' * ι x * (y' ^ k * y')⁻¹
              = y' ^ k * (y' * ι x * y'⁻¹) * (y' ^ k)⁻¹ := by group
            _ = y' ^ k * ι (β x) * (y' ^ k)⁻¹ := by rw [hconj_y']
            _ = ι ((β ^ k) (β x)) := ih (β x)
      have hβ_pow : β ^ p = 1 := by
        ext x; apply hι_inj; rw [← hconj_pow p x, hy'_pow]; simp
      have hβ_ia : β ∈ iaSubgroup (Fin n) :=
        (iaSubgroup (Fin n)).mul_mem hα_ia (conj_mem_iaSubgroup w)
      have hβ_one : β = 1 := congrArg Subtype.val
        (PaperLib.Group.eq_one_of_isOfFinOrder (isMulTorsionFree_iaSubgroup (Fin n))
          (x := ⟨β, hβ_ia⟩)
          ((isOfFinOrder_iff_pow_eq_one).mpr ⟨p, hp.pos, Subtype.ext hβ_pow⟩))
      have hα_inn : α ∈ MulAut.innerAut (_root_.FreeGroup (Fin n)) := by
        refine ⟨w⁻¹, ?_⟩
        have : α = β * (MulAut.conj w)⁻¹ := by simp [β]
        rw [hβ_one, one_mul, ← map_inv] at this; exact this.symm
      exact hαbar_ne' (by rw [MulAut.outAutMk_apply, QuotientGroup.eq_one_iff]; exact hα_inn)
    have : IsFreeGroup G := isFreeGroup_of_fg_isVirtuallyFree_isMulTorsionFree G
    let r := Group.rank G
    have hschreier : Group.rank H + H.index = H.index * r + 1 :=
      IsFreeGroup.rank_subgroup_add_index_eq H
    have hrankH : Group.rank H = n := by
      rw [← Group.rank_congr eH, _root_.FreeGroup.rank_eq_card, Nat.card_eq_fintype_card,
        Fintype.card_fin]
    rw [hrankH, hH_index] at hschreier
    have hr_lt : r < n := by have hp2 := hp.two_le; nlinarith
    have hform : ∀ y : G, ∃ (w : _root_.FreeGroup (Fin n)) (k : ℤ), y = ι w * t ^ k := fun y ↦ by
      obtain ⟨⟨w, k⟩, rfl⟩ := QuotientGroup.mk_surjective y
      refine ⟨w, Multiplicative.toAdd k, ?_⟩
      have hk_pow : (⟨1, Multiplicative.ofAdd 1⟩ : E) ^ Multiplicative.toAdd k = ⟨1, k⟩ := by
        change (SemidirectProduct.inr (Multiplicative.ofAdd 1) : E) ^ Multiplicative.toAdd k =
          SemidirectProduct.inr k
        rw [← map_zpow]
        exact congrArg SemidirectProduct.inr
          (Multiplicative.toAdd.injective (by simp))
      have hpair :
          (⟨w, k⟩ : E) = ⟨w, 1⟩ * ⟨1, Multiplicative.ofAdd 1⟩ ^ Multiplicative.toAdd k := by
        rw [hk_pow]; ext <;> simp [act]
      change qZ ⟨w, k⟩ = ι w * t ^ Multiplicative.toAdd k
      rw [hpair, map_mul, map_zpow]; rfl
    let C : Subgroup G := (_root_.commutator (_root_.FreeGroup (Fin n))).map ι
    have : C.Normal := by
      refine ⟨fun c hc y ↦ ?_⟩
      obtain ⟨x, hx, rfl⟩ := hc
      obtain ⟨w, k, rfl⟩ := hform y
      have hcomm : ι w * t ^ k * ι x * (ι w * t ^ k)⁻¹ = ι (w * (α ^ k) x * w⁻¹) := by
        calc ι w * t ^ k * ι x * (ι w * t ^ k)⁻¹
            = ι w * (t ^ k * ι x * (t ^ k)⁻¹) * (ι w)⁻¹ := by group
          _ = ι (w * (α ^ k) x * w⁻¹) := by rw [ht_zpow_conj]; simp [map_mul, map_inv]
      rw [hcomm]
      have hx1 : (α ^ k) x ∈ _root_.commutator (_root_.FreeGroup (Fin n)) :=
        (Subgroup.characteristic_iff_map_le.mp inferInstance (α ^ k)) ⟨x, hx, rfl⟩
      exact ⟨_, (inferInstance : (_root_.commutator (_root_.FreeGroup (Fin n))).Normal).conj_mem
        _ hx1 w, rfl⟩
    have hC_eq_comm : C = _root_.commutator G := by
      apply le_antisymm
      · rw [Subgroup.map_le_iff_le_comap]
        exact Subgroup.commutator_le.mpr fun a _ b _ ↦ by
          rw [Subgroup.mem_comap, commutatorElement_def,
            map_mul, map_mul, map_mul, map_inv, map_inv]
          exact Subgroup.commutator_mem_commutator trivial trivial
      · change ⁅(⊤ : Subgroup G), ⊤⁆ ≤ C
        rw [Subgroup.commutator_le]
        let qC : G →* G ⧸ C := QuotientGroup.mk' C
        have hcomm_of_eq1 : ∀ {u v : G ⧸ C}, u * v * u⁻¹ * v⁻¹ = 1 → Commute u v :=
          fun {u v} h1 ↦ by
          calc u * v = (u * v * u⁻¹ * v⁻¹) * (v * u) := by group
            _ = v * u := by rw [h1, one_mul]
        have hcomm_ι : ∀ x y : _root_.FreeGroup (Fin n), Commute (qC (ι x)) (qC (ι y)) :=
          fun x y ↦ hcomm_of_eq1 <| by
          have h1 : qC (ι ⁅x, y⁆) = 1 := (QuotientGroup.eq_one_iff _).mpr
            ⟨⁅x, y⁆, Subgroup.commutator_mem_commutator trivial trivial, rfl⟩
          simpa only [commutatorElement_def, map_mul, map_inv] using h1
        have hcomm_t_ι : ∀ x : _root_.FreeGroup (Fin n), Commute (qC t) (qC (ι x)) :=
          fun x ↦ hcomm_of_eq1 <| by
          have hmem : α x * x⁻¹ ∈ _root_.commutator (_root_.FreeGroup (Fin n)) := by
            rw [← Group.Abelianization.ker_of, MonoidHom.mem_ker, map_mul, map_inv,
              show Group.Abelianization.of (α x) = Group.Abelianization.of x by
                rw [mem_iaSubgroup_iff] at hα_ia
                simpa using DFunLike.congr_fun hα_ia (Group.Abelianization.of x), mul_inv_cancel]
          have hq : qC (ι (α x * x⁻¹)) = 1 := (QuotientGroup.eq_one_iff _).mpr ⟨_, hmem, rfl⟩
          rw [← map_inv qC t, ← map_inv qC (ι x), ← map_mul, ← map_mul, ← map_mul,
            ht_conj, ← map_inv, ← map_mul, hq]
        intro a _ b _
        obtain ⟨w₁, k₁, rfl⟩ := hform a
        obtain ⟨w₂, k₂, rfl⟩ := hform b
        have hqC_comm : Commute (qC (ι w₁ * t ^ k₁)) (qC (ι w₂ * t ^ k₂)) := by
          rw [map_mul, map_mul, map_zpow, map_zpow]
          exact ((hcomm_ι w₁ w₂).mul_right ((hcomm_t_ι w₁).symm.zpow_right k₂)).mul_left
            (((hcomm_t_ι w₂).zpow_left k₁).mul_right
              (((Commute.refl (qC t)).zpow_left k₁).zpow_right k₂))
        rw [← QuotientGroup.ker_mk' C, MonoidHom.mem_ker]
        change qC ⁅ι w₁ * t ^ k₁, ι w₂ * t ^ k₂⁆ = 1
        rw [commutatorElement_def, map_mul, map_mul, map_mul, map_inv, map_inv, hqC_comm.eq]; group
    have hab_inj : Function.Injective (Group.Abelianization.map ι) := by
      rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff]; intro z hz
      obtain ⟨w, rfl⟩ := Group.Abelianization.surjective_of (_root_.FreeGroup (Fin n)) z
      rw [MonoidHom.mem_ker, Group.Abelianization.map_of,
        ← MonoidHom.mem_ker, Group.Abelianization.ker_of G] at hz
      obtain ⟨u, hu, huw⟩ := hC_eq_comm ▸ hz
      obtain rfl := hι_inj huw
      rwa [Subgroup.mem_bot, ← MonoidHom.mem_ker,
        Group.Abelianization.ker_of (_root_.FreeGroup (Fin n))]
    have : Finite (IsFreeGroup.Generators G) := IsFreeGroup.finite_generators
    have : Fintype (IsFreeGroup.Generators G) := Fintype.ofFinite _
    let σG : IsFreeGroup.Generators G ≃ Fin r :=
      Fintype.equivFinOfCardEq
        (Fintype.card_eq_nat_card.trans (IsFreeGroup.rank_eq_card_generators G).symm)
    let eG_fin : G ≃* _root_.FreeGroup (Fin r) :=
      (IsFreeGroup.toFreeGroup G).trans (_root_.FreeGroup.freeGroupCongr σG)
    let e_ab : Multiplicative (Fin n → ℤ) →* Multiplicative (Fin r → ℤ) :=
      (_root_.FreeGroup.abelianizationEquivPi r).toMonoidHom.comp
        ((eG_fin.abelianizationCongr.toMonoidHom.comp (Group.Abelianization.map ι)).comp
          (_root_.FreeGroup.abelianizationEquivPi n).symm.toMonoidHom)
    have he_ab_inj : Function.Injective e_ab :=
      (_root_.FreeGroup.abelianizationEquivPi r).injective.comp
        (eG_fin.abelianizationCongr.injective.comp
          (hab_inj.comp (_root_.FreeGroup.abelianizationEquivPi n).symm.injective))
    let L : (Fin n → ℤ) →ₗ[ℤ] (Fin r → ℤ) :=
      AddMonoidHom.toIntLinearMap (AddMonoidHom.toMultiplicative.symm e_ab)
    have hL_inj : Function.Injective L := fun x y h ↦
      Multiplicative.ofAdd.injective (he_ab_inj (Multiplicative.toAdd.injective h))
    let hli := (Pi.basisFun ℤ (Fin n)).linearIndependent.map' L (LinearMap.ker_eq_bot.mpr hL_inj)
    have hn_le_r : n ≤ r := by
      simpa using (Pi.basisFun ℤ (Fin r)).card_le_card_of_linearIndependent hli
    omega

end IOTorsionFree

/-! ### 5. Virtual Torsion-Freeness of $\mathrm{Out}(F_n)$ and $\mathrm{Out}(F(V))$ -/

section MainResults

open PaperLib.Algebra.KTheory.MinkowskiTorsion

/-- **Torsion-Freeness of $\Gamma_{n, 3}$**: for every `n : ℕ`, the level-`3` outer congruence
kernel `PaperLib.FreeGroup.outCongruenceSubgroup n 3` is torsion-free. -/
theorem isMulTorsionFree_outCongruenceSubgroup_three (n : ℕ) :
    IsMulTorsionFree (outCongruenceSubgroup n 3) :=
  .of_not_isOfFinOrder fun ⟨x, hx⟩ hne hfin ↦ hne <| by
    rw [isOfFinOrder_iff_pow_eq_one] at hfin
    obtain ⟨k, hkpos, hk⟩ := hfin
    have hxk : x ^ k = 1 := congrArg Subtype.val hk
    let A : Matrix.GeneralLinearGroup (Fin n) ℤ := outAbGLHom n x
    have hAk : A ^ k = 1 := by rw [← map_pow, hxk, map_one]
    have hA_mem : A ∈ congruenceKernelGL n (Ideal.span {(3 : ℤ)}) := by
      rw [mem_congruenceKernelGL_iff]
      intro i j
      rw [Matrix.sub_apply, Matrix.one_apply, Ideal.mem_span_singleton]
      have hmod := mem_outCongruenceSubgroup_iff.mp hx i j
      rw [← sub_eq_zero] at hmod
      have hcast : (((A : Matrix (Fin n) (Fin n) ℤ) i j - if i = j then (1 : ℤ) else 0 : ℤ) :
          ZMod 3) = 0 := by simpa [Int.cast_sub] using hmod
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp hcast
    have hA_fin : IsOfFinOrder (⟨A, hA_mem⟩ : congruenceKernelGL n (Ideal.span {(3 : ℤ)})) :=
      (isOfFinOrder_iff_pow_eq_one).mpr ⟨k, hkpos, Subtype.ext hAk⟩
    have hA_one : A = 1 := congrArg Subtype.val
      (PaperLib.Group.eq_one_of_isOfFinOrder
        (isMulTorsionFree_congruenceKernelGL_int n (m := 3) (by decide)) hA_fin)
    have hx_fin : IsOfFinOrder (⟨x, hA_one⟩ : ioSubgroup n) :=
      (isOfFinOrder_iff_pow_eq_one).mpr ⟨k, hkpos, Subtype.ext hxk⟩
    have hx_one : x = 1 := congrArg Subtype.val
      (PaperLib.Group.eq_one_of_isOfFinOrder (isMulTorsionFree_ioSubgroup n) hx_fin)
    exact Subtype.ext hx_one

/-- **Baumslag--Taylor Virtual Torsion-Freeness Theorem**: for every `n : ℕ`,
`MulAut.OutAut (FreeGroup (Fin n))` is virtually torsion-free, witnessed by the normal,
finite-index, torsion-free subgroup `PaperLib.FreeGroup.outCongruenceSubgroup n 3`. -/
theorem isVirtuallyTorsionFree_outAut_freeGroupFin (n : ℕ) :
    PaperLib.Group.IsVirtuallyTorsionFree (MulAut.OutAut (_root_.FreeGroup (Fin n))) :=
  ⟨⟨outCongruenceSubgroup n 3, outCongruenceSubgroup_finiteIndex n (by decide),
    isMulTorsionFree_outCongruenceSubgroup_three n⟩⟩

/-- **Finite-Type Virtual Torsion-Freeness**: for every finite type `V`,
`MulAut.OutAut (FreeGroup V)` is virtually torsion-free (and admits a normal, finite-index,
torsion-free subgroup). -/
theorem isVirtuallyTorsionFree_outAut_freeGroup (V : Type*) [Finite V] :
    PaperLib.Group.IsVirtuallyTorsionFree (MulAut.OutAut (_root_.FreeGroup V)) := by
  obtain ⟨n, ⟨σ⟩⟩ := Finite.exists_equiv_fin V
  let e : MulAut.OutAut (_root_.FreeGroup V) ≃* MulAut.OutAut (_root_.FreeGroup (Fin n)) :=
    MulAut.OutAut.congr (_root_.FreeGroup.freeGroupCongr σ)
  exact (PaperLib.Group.isVirtuallyTorsionFree_iff_of_mulEquiv e).mpr
    (isVirtuallyTorsionFree_outAut_freeGroupFin n)

/-- For any finite type `V` with decidable equality, the level-`3` outer congruence kernel
`PaperLib.FreeGroup.outCongruenceSubgroupOf V 3` is torsion-free. -/
theorem isMulTorsionFree_outCongruenceSubgroupOf_three (V : Type*) [Fintype V]
    [DecidableEq V] : IsMulTorsionFree (outCongruenceSubgroupOf V 3) := by
  let n := Fintype.card V
  let σ : V ≃ Fin n := Fintype.equivFin V
  let e := MulAut.OutAut.congr (_root_.FreeGroup.freeGroupCongr σ)
  have hmap := map_outCongruenceSubgroupOf_congr (V := V) 3 σ
  have hsub : outCongruenceSubgroupOf V 3 ≃* outCongruenceSubgroup n 3 :=
    (e.subgroupMap (outCongruenceSubgroupOf V 3)).trans (MulEquiv.subgroupCongr hmap)
  exact PaperLib.Group.isMulTorsionFree_of_mulEquiv hsub.symm
    (isMulTorsionFree_outCongruenceSubgroup_three n)

end MainResults

section Witnesses

private noncomputable def globalInvAut (n : ℕ) : MulAut (_root_.FreeGroup (Fin n)) :=
  _root_.FreeGroup.signedPermAut (Equiv.refl (Fin n)) (fun _ ↦ false)

private lemma globalInvAut_of {n : ℕ} (i : Fin n) :
    globalInvAut n (_root_.FreeGroup.of i) = (_root_.FreeGroup.of i)⁻¹ := by
  rw [globalInvAut, _root_.FreeGroup.signedPermAut_of, _root_.FreeGroup.mk_singleton_eq]; rfl

private lemma globalInvAut_sq (n : ℕ) : globalInvAut n ^ 2 = 1 := by
  rw [sq]; apply _root_.FreeGroup.mulAut_ext_of; intro i; simp [globalInvAut_of]

private lemma abGLHom_globalInvAut {n : ℕ} (i j : Fin n) :
    (_root_.FreeGroup.abGLHom n (globalInvAut n) : Matrix (Fin n) (Fin n) ℤ) i j =
      if i = j then -1 else 0 := by
  simp only [_root_.FreeGroup.coe_abGLHom, _root_.FreeGroup.abMatrix_apply, globalInvAut_of,
    _root_.FreeGroup.expSum_inv]
  by_cases h : i = j <;> simp [h, Ne.symm]

private lemma outAutMk_globalInvAut_ne_one {n : ℕ} (hn : 1 ≤ n) :
    MulAut.outAutMk (_root_.FreeGroup (Fin n)) (globalInvAut n) ≠ 1 := by
  intro h1
  have hA : outAbGLHom n (MulAut.outAutMk _ (globalInvAut n)) = 1 := by rw [h1, map_one]
  have h00 := congrArg (fun (A : Matrix.GeneralLinearGroup (Fin n) ℤ) ↦
    (A : Matrix (Fin n) (Fin n) ℤ) ⟨0, hn⟩ ⟨0, hn⟩) hA
  rw [MulAut.outAutMk_apply, outAbGLHom_mk, abGLHom_globalInvAut] at h00; simp at h00

/-- For every `n ≥ 1`, `MulAut.OutAut (FreeGroup (Fin n))` is not torsion-free. -/
theorem not_isMulTorsionFree_outAut_freeGroupFin {n : ℕ} (hn : 1 ≤ n) :
    ¬ IsMulTorsionFree (MulAut.OutAut (_root_.FreeGroup (Fin n))) := by
  rw [not_isMulTorsionFree_iff_isOfFinOrder]
  refine ⟨MulAut.outAutMk _ (globalInvAut n), outAutMk_globalInvAut_ne_one hn, ?_⟩
  exact (isOfFinOrder_iff_pow_eq_one).mpr
    ⟨2, by decide, by rw [← map_pow, globalInvAut_sq, map_one]⟩

/-- For every `n ≥ 1`, the level-`2` outer congruence kernel
`PaperLib.FreeGroup.outCongruenceSubgroup n 2` is not torsion-free (sharpness of level `3`). -/
theorem not_isMulTorsionFree_outCongruenceSubgroup_two {n : ℕ} (hn : 1 ≤ n) :
    ¬ IsMulTorsionFree (outCongruenceSubgroup n 2) := by
  rw [not_isMulTorsionFree_iff_isOfFinOrder]
  let τ := MulAut.outAutMk (_root_.FreeGroup (Fin n)) (globalInvAut n)
  have hτ_mem : τ ∈ outCongruenceSubgroup n 2 := by
    rw [mem_outCongruenceSubgroup_iff]; intro i j; dsimp only [τ]
    rw [MulAut.outAutMk_apply, outAbGLHom_mk, abGLHom_globalInvAut]; split_ifs <;> decide
  refine ⟨⟨τ, hτ_mem⟩, fun h1 ↦ outAutMk_globalInvAut_ne_one hn (congrArg Subtype.val h1), ?_⟩
  refine (isOfFinOrder_iff_pow_eq_one).mpr ⟨2, by decide, Subtype.ext ?_⟩
  change τ ^ 2 = 1; rw [← map_pow, globalInvAut_sq, map_one]

/-- For every `n ≥ 1`, `PaperLib.FreeGroup.outCongruenceSubgroup n 2` is nontrivial. -/
theorem nontrivial_outCongruenceSubgroup_two {n : ℕ} (hn : 1 ≤ n) :
    Nontrivial (outCongruenceSubgroup n 2) := by
  by_contra hsub; rw [not_nontrivial_iff_subsingleton] at hsub
  exact not_isMulTorsionFree_outCongruenceSubgroup_two hn inferInstance

private noncomputable def cubedTransvectionHom {n : ℕ} (hn : 2 ≤ n) (k : ℤ) :
    _root_.FreeGroup (Fin n) →* _root_.FreeGroup (Fin n) :=
  _root_.FreeGroup.lift fun i ↦ if i.val = 0 then
    _root_.FreeGroup.of ⟨0, by omega⟩ * _root_.FreeGroup.of ⟨1, by omega⟩ ^ k
  else _root_.FreeGroup.of i

private lemma cubedTransvectionHom_comp {n : ℕ} (hn : 2 ≤ n) (k₁ k₂ : ℤ) :
    (cubedTransvectionHom hn k₁).comp (cubedTransvectionHom hn k₂) =
      cubedTransvectionHom hn (k₁ + k₂) := by
  apply _root_.FreeGroup.ext_hom; intro i
  dsimp only [MonoidHom.comp_apply, cubedTransvectionHom]
  rw [_root_.FreeGroup.lift_apply_of, _root_.FreeGroup.lift_apply_of]
  by_cases hi : i.val = 0
  · simp only [hi, ↓reduceIte, map_mul, map_zpow]
    rw [_root_.FreeGroup.lift_apply_of, _root_.FreeGroup.lift_apply_of]
    simp only [↓reduceIte, Nat.one_ne_zero, mul_assoc, ← zpow_add]
  · simp only [hi, ↓reduceIte]; rw [_root_.FreeGroup.lift_apply_of]; simp only [hi, ↓reduceIte]

private lemma cubedTransvectionHom_inv_cancel {n : ℕ} (hn : 2 ≤ n) (k₁ k₂ : ℤ)
    (h : k₁ + k₂ = 0) :
    (cubedTransvectionHom hn k₁).comp (cubedTransvectionHom hn k₂) = MonoidHom.id _ := by
  rw [cubedTransvectionHom_comp, h]
  apply _root_.FreeGroup.ext_hom; intro i
  rw [MonoidHom.id_apply, cubedTransvectionHom, _root_.FreeGroup.lift_apply_of]
  split_ifs with hi
  · exact congrArg _root_.FreeGroup.of (Fin.ext hi).symm
  · rfl

private noncomputable def cubedTransvectionAut {n : ℕ} (hn : 2 ≤ n) :
    MulAut (_root_.FreeGroup (Fin n)) :=
  MonoidHom.toMulEquiv (cubedTransvectionHom hn 3) (cubedTransvectionHom hn (-3))
    (cubedTransvectionHom_inv_cancel hn (-3) 3 (neg_add_cancel 3))
    (cubedTransvectionHom_inv_cancel hn 3 (-3) (add_neg_cancel 3))

private def cubedTransvectionE (n : ℕ) : Matrix (Fin n) (Fin n) ℤ :=
  fun i j ↦ if i.val = 1 ∧ j.val = 0 then 3 else 0

private lemma abGLHom_cubedTransvectionAut {n : ℕ} (hn : 2 ≤ n) :
    (_root_.FreeGroup.abGLHom n (cubedTransvectionAut hn) : Matrix (Fin n) (Fin n) ℤ) =
      1 + cubedTransvectionE n := by
  ext i j
  simp only [_root_.FreeGroup.coe_abGLHom, _root_.FreeGroup.abMatrix_apply,
    cubedTransvectionAut, MonoidHom.toMulEquiv_apply, cubedTransvectionHom,
    _root_.FreeGroup.lift_apply_of, Matrix.add_apply, Matrix.one_apply, cubedTransvectionE]
  by_cases hj : j.val = 0
  · simp only [hj, ↓reduceIte, _root_.FreeGroup.expSum_mul, _root_.FreeGroup.expSum_zpow,
      _root_.FreeGroup.expSum_of, and_true]
    have hj0 : j = ⟨0, by omega⟩ := Fin.ext hj
    have h10 : (⟨1, by omega⟩ : Fin n) ≠ ⟨0, by omega⟩ :=
      fun h ↦ by have := congrArg Fin.val h; simp at this
    by_cases hi1 : i.val = 1
    · have hi : i = ⟨1, by omega⟩ := Fin.ext hi1; rw [hi, hj0]; simp [h10]
    · by_cases hi0 : i.val = 0
      · have hi : i = ⟨0, by omega⟩ := Fin.ext hi0; rw [hi, hj0]; simp [h10]
      · have hi0' : (⟨0, by omega⟩ : Fin n) ≠ i := fun h ↦ hi0 (congrArg Fin.val h.symm)
        have hi1' : (⟨1, by omega⟩ : Fin n) ≠ i := fun h ↦ hi1 (congrArg Fin.val h.symm)
        have hij : i ≠ j := fun h ↦ hi0 (by rw [h, hj])
        simp [hi1, hi0', hi1', hij]
  · simp only [hj, ↓reduceIte, and_false, add_zero, _root_.FreeGroup.expSum_of]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij, Ne.symm hij]

/-- For every `n ≥ 2`, `PaperLib.FreeGroup.outCongruenceSubgroup n 3` is nontrivial. -/
theorem nontrivial_outCongruenceSubgroup_three {n : ℕ} (hn : 2 ≤ n) :
    Nontrivial (outCongruenceSubgroup n 3) := by
  let x := MulAut.outAutMk (_root_.FreeGroup (Fin n)) (cubedTransvectionAut hn)
  have hx_mem : x ∈ outCongruenceSubgroup n 3 := by
    rw [mem_outCongruenceSubgroup_iff]; intro i j; dsimp only [x]
    rw [MulAut.outAutMk_apply, outAbGLHom_mk, abGLHom_cubedTransvectionAut hn]
    simp only [Matrix.add_apply, Matrix.one_apply, cubedTransvectionE, Int.cast_add]
    split_ifs <;> decide
  refine ⟨⟨⟨x, hx_mem⟩, 1, fun h1 ↦ ?_⟩⟩
  have hA : outAbGLHom n x = 1 := by rw [show x = 1 from congrArg Subtype.val h1, map_one]
  have h10 := congrArg (fun (A : Matrix.GeneralLinearGroup (Fin n) ℤ) ↦
    (A : Matrix (Fin n) (Fin n) ℤ) ⟨1, by omega⟩ ⟨0, by omega⟩) hA
  dsimp only [x] at h10
  rw [MulAut.outAutMk_apply, outAbGLHom_mk, abGLHom_cubedTransvectionAut hn] at h10
  simp [cubedTransvectionE] at h10

/-- For every `n ≥ 2`, `PaperLib.FreeGroup.outCongruenceSubgroup n 3` is infinite. -/
theorem infinite_outCongruenceSubgroup_three {n : ℕ} (hn : 2 ≤ n) :
    Infinite (outCongruenceSubgroup n 3) := by
  have : Nontrivial (outCongruenceSubgroup n 3) := nontrivial_outCongruenceSubgroup_three hn
  have : IsMulTorsionFree (outCongruenceSubgroup n 3) :=
    isMulTorsionFree_outCongruenceSubgroup_three n
  obtain ⟨y, hy⟩ := exists_ne (1 : outCongruenceSubgroup n 3)
  exact Infinite.of_injective (fun k : ℕ ↦ y ^ k) fun _ _ h ↦
    (IsMulTorsionFree.pow_right_inj hy).mp h

end Witnesses

end PaperLib.FreeGroup
