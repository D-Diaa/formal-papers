module

public import PaperLib.RingTheory.Coherent.Semihereditary
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Linear
public import Mathlib.CategoryTheory.Abelian.Projective.Dimension
public import Mathlib.GroupTheory.MonoidLocalization.GrothendieckGroup
public import TauCeti.RepresentationTheory.Quiver.EulerForm
public import TauCeti.RepresentationTheory.Quiver.Kronecker.Basic
public import TauCeti.RepresentationTheory.Quiver.Representation.DimensionVector

import Mathlib.Algebra.Category.ModuleCat.Projective
import TauCeti.CategoryTheory.Abelian.Projective.Dimension
import TauCeti.RepresentationTheory.Quiver.Kronecker.EulerForm

/-!
# Categorical Extension Dimensions, Hereditary Categories, and Grothendieck--Euler Descent

This module develops the homological extension-dimension and Grothendieck--Euler descent
foundations for Ringel--Hall algebras directly on `Mathlib` and `TauCeti` carriers:

1. **Categorical Extension Dimensions and Hereditary Abelian Categories**:
   Defines `CategoryTheory.Abelian.extDim` ($\mathrm{rk}_k\,\mathrm{Ext}^n_{\mathcal{C}}(X, Y)$ via
   `Module.finrank` on `CategoryTheory.Abelian.Ext`), proves degree-$0$ identification with
   $\mathrm{rk}_k\,\mathrm{Hom}_{\mathcal{C}}(X, Y)$ and higher-degree vanishing above projective
   dimension bounds, introduces `CategoryTheory.Abelian.IsHereditary` (every object has projective
   dimension at most $1$), characterizes it via projectivity of subobjects of projectives
   (`isHereditary_iff_projective_of_mono`), bridges it to left hereditary rings
   (`isHereditary_moduleCat_iff`, `instIsHereditaryModuleCatOfRing`), instantiates it on
   `ModuleCat K` over any field `K`, and records concrete witnesses on `ModuleCat ℤ` and
   `ModuleCat (ZMod 4)`.
2. **Graded Extension-Dimension Functions and Truncated Euler Characteristics**:
   Defines `HallAlgebra.eulerChar`, `HallAlgebra.alternatingEulerSum`,
   `HallAlgebra.IsHereditaryExtDim`, `HallAlgebra.symmetricEulerChar`, `HallAlgebra.titsChar`, and
   `HallAlgebra.comapExtDim` on graded functions `h : ℕ → I → I → ℕ`, proves collapse of the
   alternating Euler sum to `eulerChar` under `IsHereditaryExtDim`, and bridges
   `CategoryTheory.Abelian.IsHereditary` to `HallAlgebra.IsHereditaryExtDim`.
3. **Symmetrized Bilinear Forms, Tits Quadratic Maps, and Grothendieck--Euler Descent**:
   Defines `HallAlgebra.symmetrizedBilinForm` and `HallAlgebra.titsQuadraticMap` on general
   $R$-bilinear maps together with polarization and homogeneity identities, defines
   `HallAlgebra.IsEulerDescent` along additive class homomorphisms `cls : I →+ K₀`, and proves
   exact-sequence additivity and universal factorization through `Algebra.GrothendieckAddGroup`.
4. **Finite Quiver Descent and Kronecker Non-Vacuity Witnesses**:
   Constructs `HallAlgebra.quiverExtDim` and `HallAlgebra.natCastDimVecHom` on any finite quiver
   `(Q : Type u) [Quiver.{v} Q] [Fintype Q] [∀ a b : Q, Fintype (a ⟶ b)]`, proves descent to
   `TauCeti.eulerForm Q` (`HallAlgebra.isEulerDescent_eulerForm`), identifies the symmetrized and
   quadratic forms with `TauCeti.titsPolarForm Q` and `TauCeti.titsForm Q`, bridges to
   `TauCeti.dimVector` on `TauCeti.QuiverRep k Q`, and establishes non-vacuity and non-tautology
   witnesses on `TauCeti.Quiver.Kronecker Bool`.

## Main declarations

- `CategoryTheory.Abelian.extDim`, `CategoryTheory.Abelian.IsHereditary`,
  `CategoryTheory.Abelian.isHereditary_iff_projective_of_mono`,
  `CategoryTheory.Abelian.isHereditary_moduleCat_iff`,
  `CategoryTheory.Abelian.instIsHereditaryModuleCatOfRing`,
  `CategoryTheory.Abelian.instIsHereditaryModuleCat`,
  `CategoryTheory.Abelian.isHereditary_moduleCat_int`,
  `CategoryTheory.Abelian.not_isHereditary_moduleCat_zmod_four`
- `HallAlgebra.eulerChar`, `HallAlgebra.alternatingEulerSum`, `HallAlgebra.IsHereditaryExtDim`,
  `HallAlgebra.symmetricEulerChar`, `HallAlgebra.titsChar`, `HallAlgebra.comapExtDim`
- `HallAlgebra.symmetrizedBilinForm`, `HallAlgebra.titsQuadraticMap`,
  `HallAlgebra.IsEulerDescent`, `HallAlgebra.grothendieckLiftLinearMap`,
  `HallAlgebra.grothendieckPulledEulerForm`
- `HallAlgebra.quiverExtDim`, `HallAlgebra.natCastDimVecHom`,
  `HallAlgebra.isEulerDescent_eulerForm`, `HallAlgebra.eulerChar_quiverExtDim_dimVector`
-/

@[expose] public section

section CategoricalExtDimensions

open CategoryTheory

namespace CategoryTheory.Abelian

universe w t v u

/-- The $n$-th extension dimension $\mathrm{rk}_k\,\mathrm{Ext}^n_{\mathcal{C}}(X, Y)$
(`Module.finrank`) between objects $X, Y$ in a $k$-linear abelian category $\mathcal{C}$ equipped
with `HasExt.{w}`. When $\mathrm{Ext}^n_{\mathcal{C}}(X, Y)$ is not free of finite rank over $k$,
this evaluates to `0` by the convention for `Module.finrank`. -/
noncomputable def extDim (k : Type t) [Ring k] {C : Type u} [Category.{v} C] [Abelian C]
    [Linear k C] [HasExt.{w} C] (n : ℕ) (X Y : C) : ℕ :=
  Module.finrank k (Ext.{w} X Y n)

/-- Unfolded definition of `CategoryTheory.Abelian.extDim`. -/
theorem extDim_def (k : Type t) [Ring k] {C : Type u} [Category.{v} C] [Abelian C]
    [Linear k C] [HasExt.{w} C] (n : ℕ) (X Y : C) :
    extDim.{w} k n X Y = Module.finrank k (Ext.{w} X Y n) :=
  rfl

/-- In degree $0$, `CategoryTheory.Abelian.extDim` equals
$\mathrm{rk}_k\,\mathrm{Hom}_{\mathcal{C}}(X, Y)$ via the canonical $k$-linear equivalence
$\mathrm{Ext}^0_{\mathcal{C}}(X, Y) \simeq_k (X \longrightarrow Y)$. -/
@[simp, grind =]
theorem extDim_zero (k : Type t) [Ring k] {C : Type u} [Category.{v} C] [Abelian C]
    [Linear k C] [HasExt.{w} C] (X Y : C) :
    extDim.{w} k 0 X Y = Module.finrank k (X ⟶ Y) :=
  (Ext.linearEquiv₀ (R := k) (X := X) (Y := Y)).finrank_eq

/-- If $X \in \mathcal{C}$ has projective dimension strictly less than $d$, then
$h^n_{\mathcal{C}}(X, Y) = 0$ for all $n \ge d$ over any nontrivial ring $k$. -/
theorem extDim_eq_zero_of_hasProjectiveDimensionLT (k : Type t) [Ring k] [Nontrivial k]
    {C : Type u} [Category.{v} C] [Abelian C] [Linear k C] [HasExt.{w} C] (X Y : C) (d n : ℕ)
    [HasProjectiveDimensionLT X d] (hn : d ≤ n) :
    extDim.{w} k n X Y = 0 := by
  have := HasProjectiveDimensionLT.subsingleton.{w} X d n hn Y
  exact Module.finrank_zero_of_subsingleton

/-- If $X \in \mathcal{C}$ is projective, then $h^{n + 1}_{\mathcal{C}}(X, Y) = 0$ for every
$n \in \mathbb{N}$ and every object $Y \in \mathcal{C}$ over any nontrivial ring $k$. -/
theorem extDim_succ_of_projective (k : Type t) [Ring k] [Nontrivial k]
    {C : Type u} [Category.{v} C] [Abelian C] [Linear k C] [HasExt.{w} C] (X Y : C)
    [Projective X] (n : ℕ) :
    extDim.{w} k (n + 1) X Y = 0 :=
  extDim_eq_zero_of_hasProjectiveDimensionLT k X Y 1 (n + 1) (Nat.le_add_left 1 n)

/-- Mixin typeclass asserting that an abelian category $\mathcal{C}$ is *hereditary* (of global
homological dimension at most $1$): every object $X \in \mathcal{C}$ satisfies
`CategoryTheory.HasProjectiveDimensionLE X 1`, so $\mathrm{Ext}^n_{\mathcal{C}}(X, Y)$ vanishes for
all $n \ge 2$. When $\mathcal{C}$ has enough projectives, this is equivalent to every subobject of a
projective object being projective (`isHereditary_iff_projective_of_mono`); for `ModuleCat.{v} R`
with `[Small.{v} R]`, it coincides with `Ring.IsHereditary R` (`isHereditary_moduleCat_iff`). -/
class IsHereditary (C : Type u) [Category.{v} C] [Abelian C] : Prop where
  /-- Every object of a hereditary abelian category has projective dimension at most $1$. -/
  [hasProjectiveDimensionLE_one : ∀ X : C, HasProjectiveDimensionLE X 1]

attribute [instance] IsHereditary.hasProjectiveDimensionLE_one

/-- Characterization of `CategoryTheory.Abelian.IsHereditary` via projective dimension at most
$1$ on every object. -/
@[simp, grind =]
theorem isHereditary_iff (C : Type u) [Category.{v} C] [Abelian C] :
    IsHereditary C ↔ ∀ X : C, HasProjectiveDimensionLE X 1 :=
  ⟨fun h ↦ h.hasProjectiveDimensionLE_one, fun h ↦ { hasProjectiveDimensionLE_one := h }⟩

/-- An abelian category with enough projectives is hereditary if and only if every monomorphism
into a projective object has projective source. -/
theorem isHereditary_iff_projective_of_mono (C : Type u) [Category.{v} C] [Abelian C]
    [EnoughProjectives C] :
    IsHereditary C ↔ ∀ ⦃X Y : C⦄ (f : X ⟶ Y) [Mono f] [Projective Y], Projective X :=
  (isHereditary_iff C).trans (forall_hasProjectiveDimensionLE_one_iff_projective_of_mono C)

/-- In a hereditary $k$-linear abelian category over a nontrivial ring $k$, all extension
dimensions in degree $n \ge 2$ vanish. -/
theorem extDim_eq_zero_of_isHereditary (k : Type t) [Ring k] [Nontrivial k]
    {C : Type u} [Category.{v} C] [Abelian C] [Linear k C] [HasExt.{w} C] [IsHereditary C]
    (X Y : C) {n : ℕ} (hn : 2 ≤ n) :
    extDim.{w} k n X Y = 0 :=
  extDim_eq_zero_of_hasProjectiveDimensionLT k X Y 2 n hn

/-- For any ring $R$ small relative to the module universe `v`, the abelian category
`ModuleCat.{v} R` of left $R$-modules is hereditary if and only if $R$ is a left hereditary ring
(`Ring.IsHereditary R`). -/
theorem isHereditary_moduleCat_iff (R : Type u) [Ring R] [Small.{v} R] :
    IsHereditary (ModuleCat.{v} R) ↔ Ring.IsHereditary R := by
  rw [isHereditary_iff_projective_of_mono (ModuleCat.{v} R)]
  constructor
  · intro h
    refine Ring.isHereditary_iff_forall_ideal_projective.mpr fun I ↦ ?_
    let f : Shrink.{v} I →ₗ[R] Shrink.{v} R :=
      (Shrink.linearEquiv.{v} R R).symm.toLinearMap.comp
        (I.subtype.comp (Shrink.linearEquiv.{v} R I).toLinearMap)
    have hf_inj : Function.Injective f :=
      (Shrink.linearEquiv.{v} R R).symm.injective.comp
        (I.injective_subtype.comp (Shrink.linearEquiv.{v} R I).injective)
    have : Mono (ModuleCat.ofHom f) := (ModuleCat.mono_iff_injective (ModuleCat.ofHom f)).mpr hf_inj
    have : Projective (ModuleCat.of R (Shrink.{v} R)) :=
      (IsProjective.iff_projective (Shrink.{v} R)).mp inferInstance
    have : Projective (ModuleCat.of R (Shrink.{v} I)) := h (ModuleCat.ofHom f)
    have : Module.Projective R (Shrink.{v} I) :=
      (IsProjective.iff_projective (Shrink.{v} I)).mpr this
    exact Module.Projective.of_shrink
  · intro h X Y f _ _
    have hf_inj : Function.Injective f.hom := (ModuleCat.mono_iff_injective f).mp inferInstance
    have : Module.Projective R Y := inferInstance
    have : Module.Projective R (LinearMap.range f.hom) :=
      Ring.IsHereditary.projective_of_submodule' (LinearMap.range f.hom)
    have : Module.Projective R X :=
      Module.Projective.of_equiv (LinearEquiv.ofInjective f.hom hf_inj).symm
    exact inferInstance

/-- Over any left hereditary ring $R$ small relative to `v`, the abelian category `ModuleCat.{v} R`
of left $R$-modules is hereditary. -/
instance instIsHereditaryModuleCatOfRing (R : Type u) [Ring R] [Small.{v} R] [Ring.IsHereditary R] :
    IsHereditary (ModuleCat.{v} R) :=
  (isHereditary_moduleCat_iff.{v} R).mpr inferInstance

/-- Over any field $K$, the abelian category `ModuleCat.{v} K` of $K$-vector spaces is semisimple
(every object is free and hence projective) and therefore hereditary. -/
instance instIsHereditaryModuleCat (K : Type u) [Field K] : IsHereditary (ModuleCat.{v} K) where
  hasProjectiveDimensionLE_one V := by
    have : Module.Free K V := Module.Free.of_divisionRing K V
    have : Projective V := inferInstance
    infer_instance

/-- The abelian category `ModuleCat.{0} ℤ` of abelian groups is hereditary (a non-field positive
witness for `CategoryTheory.Abelian.IsHereditary`). -/
theorem isHereditary_moduleCat_int : IsHereditary (ModuleCat.{0} ℤ) :=
  inferInstance

/-- The abelian category `ModuleCat.{0} (ZMod 4)` is not hereditary, witnessing non-tautology of
`CategoryTheory.Abelian.IsHereditary`. -/
theorem not_isHereditary_moduleCat_zmod_four : ¬ IsHereditary (ModuleCat.{0} (ZMod 4)) := by
  rw [isHereditary_moduleCat_iff]
  exact Ring.not_isHereditary_zmod_four

end CategoryTheory.Abelian

end CategoricalExtDimensions

section GradedExtAndEulerChar

open scoped BigOperators
open CategoryTheory

namespace HallAlgebra

/-- The truncated homological Euler characteristic
$\langle M, N \rangle_h = h^0(M, N) - h^1(M, N) \in \mathbb{Z}$ associated to a graded
extension-dimension function $h : \mathbb{N} \to I \to I \to \mathbb{N}$. -/
def eulerChar {I : Type*} (h : ℕ → I → I → ℕ) (M N : I) : ℤ :=
  (h 0 M N : ℤ) - (h 1 M N : ℤ)

/-- Evaluation of `HallAlgebra.eulerChar` as $h^0(M, N) - h^1(M, N) \in \mathbb{Z}$. -/
@[simp, grind =]
theorem eulerChar_apply {I : Type*} (h : ℕ → I → I → ℕ) (M N : I) :
    eulerChar h M N = (h 0 M N : ℤ) - (h 1 M N : ℤ) :=
  rfl

/-- On the identically zero graded extension-dimension function, `HallAlgebra.eulerChar` vanishes
identically. -/
theorem eulerChar_zero {I : Type*} (M N : I) :
    eulerChar (0 : ℕ → I → I → ℕ) M N = 0 := by
  simp

/-- The alternating Euler characteristic sum $\sum_{i = 0}^d (-1)^i h^i(M, N) \in \mathbb{Z}$
truncated at homological degree $d \in \mathbb{N}$. -/
def alternatingEulerSum {I : Type*} (h : ℕ → I → I → ℕ) (d : ℕ) (M N : I) : ℤ :=
  ∑ i ∈ Finset.range (d + 1), (-1 : ℤ) ^ i * (h i M N : ℤ)

/-- Unfolded definition of `HallAlgebra.alternatingEulerSum`. -/
theorem alternatingEulerSum_def {I : Type*} (h : ℕ → I → I → ℕ) (d : ℕ) (M N : I) :
    alternatingEulerSum h d M N =
      ∑ i ∈ Finset.range (d + 1), (-1 : ℤ) ^ i * (h i M N : ℤ) :=
  rfl

/-- At truncation degree $0$, `HallAlgebra.alternatingEulerSum` equals $h^0(M, N)$. -/
@[simp, grind =]
theorem alternatingEulerSum_zero {I : Type*} (h : ℕ → I → I → ℕ) (M N : I) :
    alternatingEulerSum h 0 M N = (h 0 M N : ℤ) := by
  simp [alternatingEulerSum_def]

/-- Successor step identity for `HallAlgebra.alternatingEulerSum`. -/
@[simp, grind =]
theorem alternatingEulerSum_succ {I : Type*} (h : ℕ → I → I → ℕ) (d : ℕ) (M N : I) :
    alternatingEulerSum h (d + 1) M N =
      alternatingEulerSum h d M N + (-1 : ℤ) ^ (d + 1) * (h (d + 1) M N : ℤ) :=
  Finset.sum_range_succ _ (d + 1)

/-- At truncation degree $1$, `HallAlgebra.alternatingEulerSum` coincides with
`HallAlgebra.eulerChar`. -/
theorem alternatingEulerSum_one_eq_eulerChar {I : Type*} (h : ℕ → I → I → ℕ) (M N : I) :
    alternatingEulerSum h 1 M N = eulerChar h M N := by
  rw [alternatingEulerSum_succ, alternatingEulerSum_zero, eulerChar_apply]
  ring

/-- Predicate stating that a graded extension-dimension function
$h : \mathbb{N} \to I \to I \to \mathbb{N}$ is *hereditary* (concentrated in degrees $0$ and $1$):
$h^i(M, N) = 0$ for every integer $i \ge 2$ and all $M, N \in I$. -/
def IsHereditaryExtDim {I : Type*} (h : ℕ → I → I → ℕ) : Prop :=
  ∀ i : ℕ, 2 ≤ i → ∀ M N : I, h i M N = 0

/-- Unfolded characterization of `HallAlgebra.IsHereditaryExtDim`. -/
@[simp, grind =]
theorem isHereditaryExtDim_iff {I : Type*} (h : ℕ → I → I → ℕ) :
    IsHereditaryExtDim h ↔ ∀ i : ℕ, 2 ≤ i → ∀ M N : I, h i M N = 0 :=
  Iff.rfl

/-- Elimination rule for `HallAlgebra.IsHereditaryExtDim` in degree $i \ge 2$. -/
theorem IsHereditaryExtDim.eq_zero {I : Type*} {h : ℕ → I → I → ℕ} (hh : IsHereditaryExtDim h)
    {i : ℕ} (hi : 2 ≤ i) (M N : I) :
    h i M N = 0 :=
  hh i hi M N

/-- For any hereditary graded extension-dimension function $h$, the alternating Euler sum at every
truncation degree $d \ge 1$ equals the truncated Euler characteristic $\langle M, N \rangle_h$. -/
theorem IsHereditaryExtDim.alternatingEulerSum_eq_eulerChar {I : Type*} {h : ℕ → I → I → ℕ}
    (hh : IsHereditaryExtDim h) {d : ℕ} (hd : 1 ≤ d) (M N : I) :
    alternatingEulerSum h d M N = eulerChar h M N := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hd
  induction k with
  | zero => exact alternatingEulerSum_one_eq_eulerChar h M N
  | succ k ih =>
    rw [Nat.add_succ, alternatingEulerSum_succ, ih (Nat.le_add_right 1 k),
      hh.eq_zero (by omega : 2 ≤ (1 + k) + 1) M N]
    simp

/-- For any hereditary $k$-linear abelian category $\mathcal{C}$ over a nontrivial ring $k$, the
categorical extension-dimension function `CategoryTheory.Abelian.extDim` satisfies
`HallAlgebra.IsHereditaryExtDim`. -/
theorem isHereditaryExtDim_abelianExtDim.{w, t, v, u} (k : Type t) [Ring k] [Nontrivial k]
    {C : Type u} [Category.{v} C] [Abelian C] [Linear k C] [HasExt.{w} C]
    [Abelian.IsHereditary C] :
    IsHereditaryExtDim (Abelian.extDim.{w} k (C := C)) :=
  fun _ hi X Y ↦ Abelian.extDim_eq_zero_of_isHereditary k X Y hi

/-- The symmetric Euler characteristic $(M, N)_h = \langle M, N \rangle_h + \langle N, M \rangle_h$
associated to $h : \mathbb{N} \to I \to I \to \mathbb{N}$. -/
def symmetricEulerChar {I : Type*} (h : ℕ → I → I → ℕ) (M N : I) : ℤ :=
  eulerChar h M N + eulerChar h N M

/-- Evaluation of `HallAlgebra.symmetricEulerChar` as
$\langle M, N \rangle_h + \langle N, M \rangle_h$. -/
@[simp, grind =]
theorem symmetricEulerChar_apply {I : Type*} (h : ℕ → I → I → ℕ) (M N : I) :
    symmetricEulerChar h M N = eulerChar h M N + eulerChar h N M :=
  rfl

/-- Symmetry $(M, N)_h = (N, M)_h$ of `HallAlgebra.symmetricEulerChar`. -/
theorem symmetricEulerChar_comm {I : Type*} (h : ℕ → I → I → ℕ) (M N : I) :
    symmetricEulerChar h M N = symmetricEulerChar h N M :=
  add_comm (eulerChar h M N) (eulerChar h N M)

/-- The Tits quadratic characteristic $q_h(M) = \langle M, M \rangle_h$ associated to
$h : \mathbb{N} \to I \to I \to \mathbb{N}$. -/
def titsChar {I : Type*} (h : ℕ → I → I → ℕ) (M : I) : ℤ :=
  eulerChar h M M

/-- Evaluation of `HallAlgebra.titsChar` as $\langle M, M \rangle_h$. -/
@[simp, grind =]
theorem titsChar_apply {I : Type*} (h : ℕ → I → I → ℕ) (M : I) :
    titsChar h M = eulerChar h M M :=
  rfl

/-- Diagonal identity $(M, M)_h = 2 q_h(M)$ relating `HallAlgebra.symmetricEulerChar` and
`HallAlgebra.titsChar`. -/
theorem symmetricEulerChar_self {I : Type*} (h : ℕ → I → I → ℕ) (M : I) :
    symmetricEulerChar h M M = 2 * titsChar h M := by
  rw [symmetricEulerChar_apply, ← titsChar_apply, two_mul]

/-- Unit-power quotient identity $q^{h^1(M, N)} (q^{h^0(M, N)})^{-1} = q^{-\langle M, N \rangle_h}$
in any multiplicative monoid $R$. -/
theorem zpow_ext1_mul_inv_zpow_hom {I R : Type*} [Monoid R] (h : ℕ → I → I → ℕ) (q : Rˣ)
    (M N : I) :
    q ^ (h 1 M N : ℤ) * (q ^ (h 0 M N : ℤ))⁻¹ = q ^ (-eulerChar h M N) := by
  rw [← zpow_neg, ← zpow_add]
  congr 1
  simp only [eulerChar_apply]
  ring

/-- Contravariant pullback of a graded extension-dimension function
$h : \mathbb{N} \to I \to I \to \mathbb{N}$ along an object map $f : J \to I$. -/
def comapExtDim {I J : Type*} (f : J → I) (h : ℕ → I → I → ℕ) : ℕ → J → J → ℕ :=
  fun n X Y ↦ h n (f X) (f Y)

/-- Unfolded definition of `HallAlgebra.comapExtDim`. -/
theorem comapExtDim_def {I J : Type*} (f : J → I) (h : ℕ → I → I → ℕ) :
    comapExtDim f h = fun n X Y ↦ h n (f X) (f Y) :=
  rfl

/-- Pointwise evaluation of `HallAlgebra.comapExtDim`. -/
@[simp, grind =]
theorem comapExtDim_apply {I J : Type*} (f : J → I) (h : ℕ → I → I → ℕ) (n : ℕ) (X Y : J) :
    comapExtDim f h n X Y = h n (f X) (f Y) :=
  rfl

/-- Pulling back along the identity map leaves `h` unchanged. -/
theorem comapExtDim_id {I : Type*} (h : ℕ → I → I → ℕ) :
    comapExtDim id h = h :=
  rfl

/-- Contravariant composition law for `HallAlgebra.comapExtDim`. -/
theorem comapExtDim_comp {I J K : Type*} (g : K → J) (f : J → I) (h : ℕ → I → I → ℕ) :
    comapExtDim (f ∘ g) h = comapExtDim g (comapExtDim f h) :=
  rfl

/-- Evaluating `HallAlgebra.eulerChar` on `comapExtDim f h` pulls back `eulerChar h` along `f`. -/
theorem eulerChar_comapExtDim {I J : Type*} (f : J → I) (h : ℕ → I → I → ℕ) (X Y : J) :
    eulerChar (comapExtDim f h) X Y = eulerChar h (f X) (f Y) :=
  rfl

/-- Contravariant pullback along any map $f : J \to I$ preserves
`HallAlgebra.IsHereditaryExtDim`. -/
theorem IsHereditaryExtDim.comap {I J : Type*} {h : ℕ → I → I → ℕ} (hh : IsHereditaryExtDim h)
    (f : J → I) :
    IsHereditaryExtDim (comapExtDim f h) :=
  fun i hi X Y ↦ hh i hi (f X) (f Y)

end HallAlgebra

end GradedExtAndEulerChar

section BilinearFormsAndEulerDescent

open scoped BigOperators

namespace HallAlgebra

section SymmetrizedAndQuadraticForms

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- The symmetrized $R$-bilinear form $(x, y)_B = B(x, y) + B(y, x)$ associated to an $R$-bilinear
form $B : M \to_R M \to_R R$. -/
def symmetrizedBilinForm (B : M →ₗ[R] M →ₗ[R] R) : M →ₗ[R] M →ₗ[R] R :=
  B + B.flip

/-- Unfolded definition of `HallAlgebra.symmetrizedBilinForm`. -/
theorem symmetrizedBilinForm_def (B : M →ₗ[R] M →ₗ[R] R) :
    symmetrizedBilinForm B = B + B.flip :=
  rfl

/-- Evaluation of `HallAlgebra.symmetrizedBilinForm` as $B(x, y) + B(y, x)$. -/
@[simp, grind =]
theorem symmetrizedBilinForm_apply (B : M →ₗ[R] M →ₗ[R] R) (x y : M) :
    symmetrizedBilinForm B x y = B x y + B y x :=
  rfl

/-- The symmetrized bilinear form $(x, y)_B = B(x, y) + B(y, x)$ is symmetric. -/
theorem symmetrizedBilinForm_comm (B : M →ₗ[R] M →ₗ[R] R) (x y : M) :
    symmetrizedBilinForm B x y = symmetrizedBilinForm B y x :=
  add_comm (B x y) (B y x)

/-- Along the diagonal, $(x, x)_B = 2 B(x, x)$. -/
theorem symmetrizedBilinForm_self (B : M →ₗ[R] M →ₗ[R] R) (x : M) :
    symmetrizedBilinForm B x x = 2 * B x x := by
  rw [symmetrizedBilinForm_apply, two_mul]

/-- The Tits quadratic map $q_B(x) = B(x, x)$ (`QuadraticForm R M`) associated to an $R$-bilinear
form $B : M \to_R M \to_R R$. -/
def titsQuadraticMap (B : M →ₗ[R] M →ₗ[R] R) : QuadraticForm R M :=
  LinearMap.BilinMap.toQuadraticMap B

/-- Unfolded definition of `HallAlgebra.titsQuadraticMap`. -/
theorem titsQuadraticMap_def (B : M →ₗ[R] M →ₗ[R] R) :
    titsQuadraticMap B = LinearMap.BilinMap.toQuadraticMap B :=
  rfl

/-- Evaluation of `HallAlgebra.titsQuadraticMap` as $B(x, x)$. -/
@[simp, grind =]
theorem titsQuadraticMap_apply (B : M →ₗ[R] M →ₗ[R] R) (x : M) :
    titsQuadraticMap B x = B x x :=
  rfl

/-- Polarization identity $q_B(x + y) = q_B(x) + q_B(y) + (x, y)_B$ for
`HallAlgebra.titsQuadraticMap`. -/
theorem titsQuadraticMap_add (B : M →ₗ[R] M →ₗ[R] R) (x y : M) :
    titsQuadraticMap B (x + y) =
      titsQuadraticMap B x + titsQuadraticMap B y + symmetrizedBilinForm B x y := by
  simp only [titsQuadraticMap_apply, symmetrizedBilinForm_apply, map_add, LinearMap.add_apply]
  ring

/-- Difference polarization identity $q_B(x - y) = q_B(x) + q_B(y) - (x, y)_B$ for
`HallAlgebra.titsQuadraticMap`. -/
theorem titsQuadraticMap_sub (B : M →ₗ[R] M →ₗ[R] R) (x y : M) :
    titsQuadraticMap B (x - y) =
      titsQuadraticMap B x + titsQuadraticMap B y - symmetrizedBilinForm B x y := by
  simp only [titsQuadraticMap_apply, symmetrizedBilinForm_apply, map_sub, LinearMap.sub_apply]
  ring

/-- Quadratic scalar homogeneity $q_B(c \cdot x) = c^2 q_B(x)$ for
`HallAlgebra.titsQuadraticMap`. -/
theorem titsQuadraticMap_smul (B : M →ₗ[R] M →ₗ[R] R) (c : R) (x : M) :
    titsQuadraticMap B (c • x) = c ^ 2 * titsQuadraticMap B x := by
  simp only [titsQuadraticMap_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
  ring

end SymmetrizedAndQuadraticForms

section EulerDescent

/-- Predicate stating that a $\mathbb{Z}$-bilinear Euler form
$B : K_0 \to_{\mathbb{Z}} K_0 \to_{\mathbb{Z}} \mathbb{Z}$ descends the truncated homological Euler
characteristic of $h : \mathbb{N} \to I \to I \to \mathbb{N}$ along an additive class homomorphism
$\mathrm{cls} : I \to_+ K_0$: $B(\mathrm{cls}(M), \mathrm{cls}(N)) = \langle M, N \rangle_h$ for
all $M, N \in I$. -/
def IsEulerDescent {I K₀ : Type*} [AddZeroClass I] [AddCommGroup K₀]
    (h : ℕ → I → I → ℕ) (cls : I →+ K₀) (B : K₀ →ₗ[ℤ] K₀ →ₗ[ℤ] ℤ) : Prop :=
  ∀ M N : I, B (cls M) (cls N) = eulerChar h M N

/-- Unfolded characterization of `HallAlgebra.IsEulerDescent`. -/
@[simp, grind =]
theorem isEulerDescent_iff {I K₀ : Type*} [AddZeroClass I] [AddCommGroup K₀]
    (h : ℕ → I → I → ℕ) (cls : I →+ K₀) (B : K₀ →ₗ[ℤ] K₀ →ₗ[ℤ] ℤ) :
    IsEulerDescent h cls B ↔ ∀ M N : I, B (cls M) (cls N) = eulerChar h M N :=
  Iff.rfl

/-- Evaluation of a descending bilinear form `B` on Grothendieck classes `cls M` and `cls N`. -/
theorem IsEulerDescent.eulerForm_cls {I K₀ : Type*} [AddZeroClass I] [AddCommGroup K₀]
    {h : ℕ → I → I → ℕ} {cls : I →+ K₀} {B : K₀ →ₗ[ℤ] K₀ →ₗ[ℤ] ℤ}
    (hB : IsEulerDescent h cls B) (M N : I) :
    B (cls M) (cls N) = eulerChar h M N :=
  hB M N

/-- Left exact-sequence additivity: under `IsEulerDescent`, whenever
$\mathrm{cls}(L) = \mathrm{cls}(M) + \mathrm{cls}(N)$ in $K_0$, one has
$\langle L, X \rangle_h = \langle M, X \rangle_h + \langle N, X \rangle_h$. -/
theorem IsEulerDescent.eulerChar_of_cls_eq_add_left {I K₀ : Type*} [AddZeroClass I]
    [AddCommGroup K₀] {h : ℕ → I → I → ℕ} {cls : I →+ K₀} {B : K₀ →ₗ[ℤ] K₀ →ₗ[ℤ] ℤ}
    (hB : IsEulerDescent h cls B) {L M N : I} (hexact : cls L = cls M + cls N) (X : I) :
    eulerChar h L X = eulerChar h M X + eulerChar h N X := by
  rw [← hB.eulerForm_cls L X, ← hB.eulerForm_cls M X, ← hB.eulerForm_cls N X, hexact,
    map_add, LinearMap.add_apply]

/-- Right exact-sequence additivity: under `IsEulerDescent`, whenever
$\mathrm{cls}(L) = \mathrm{cls}(M) + \mathrm{cls}(N)$ in $K_0$, one has
$\langle X, L \rangle_h = \langle X, M \rangle_h + \langle X, N \rangle_h$. -/
theorem IsEulerDescent.eulerChar_of_cls_eq_add_right {I K₀ : Type*} [AddZeroClass I]
    [AddCommGroup K₀] {h : ℕ → I → I → ℕ} {cls : I →+ K₀} {B : K₀ →ₗ[ℤ] K₀ →ₗ[ℤ] ℤ}
    (hB : IsEulerDescent h cls B) {L M N : I} (hexact : cls L = cls M + cls N) (X : I) :
    eulerChar h X L = eulerChar h X M + eulerChar h X N := by
  rw [← hB.eulerForm_cls X L, ← hB.eulerForm_cls X M, ← hB.eulerForm_cls X N, hexact, map_add]

/-- Under `IsEulerDescent`, `HallAlgebra.symmetricEulerChar` agrees with
`HallAlgebra.symmetrizedBilinForm B` evaluated on Grothendieck classes. -/
theorem IsEulerDescent.symmetricEulerChar_eq {I K₀ : Type*} [AddZeroClass I] [AddCommGroup K₀]
    {h : ℕ → I → I → ℕ} {cls : I →+ K₀} {B : K₀ →ₗ[ℤ] K₀ →ₗ[ℤ] ℤ}
    (hB : IsEulerDescent h cls B) (M N : I) :
    symmetricEulerChar h M N = symmetrizedBilinForm B (cls M) (cls N) := by
  simp [hB.eulerForm_cls]

/-- Under `IsEulerDescent`, `HallAlgebra.titsChar` agrees with `HallAlgebra.titsQuadraticMap B`
evaluated on Grothendieck classes. -/
theorem IsEulerDescent.titsChar_eq {I K₀ : Type*} [AddZeroClass I] [AddCommGroup K₀]
    {h : ℕ → I → I → ℕ} {cls : I →+ K₀} {B : K₀ →ₗ[ℤ] K₀ →ₗ[ℤ] ℤ}
    (hB : IsEulerDescent h cls B) (M : I) :
    titsChar h M = titsQuadraticMap B (cls M) := by
  rw [titsQuadraticMap_apply, hB.eulerForm_cls, titsChar_apply]

/-- Universal $\mathbb{Z}$-linear lift $\mathrm{GrothendieckAddGroup}(I) \to_{\mathbb{Z}} K_0$
induced by an additive monoid homomorphism $\mathrm{cls} : I \to_+ K_0$ via
`Algebra.GrothendieckAddGroup.lift`. -/
noncomputable def grothendieckLiftLinearMap {I K₀ : Type*} [AddCommMonoid I] [AddCommGroup K₀]
    (cls : I →+ K₀) : Algebra.GrothendieckAddGroup I →ₗ[ℤ] K₀ :=
  (Algebra.GrothendieckAddGroup.lift cls).toIntLinearMap

/-- Unfolded definition of `HallAlgebra.grothendieckLiftLinearMap`. -/
theorem grothendieckLiftLinearMap_def {I K₀ : Type*} [AddCommMonoid I] [AddCommGroup K₀]
    (cls : I →+ K₀) :
    grothendieckLiftLinearMap cls = (Algebra.GrothendieckAddGroup.lift cls).toIntLinearMap :=
  rfl

/-- Evaluating `HallAlgebra.grothendieckLiftLinearMap cls` on `of M` yields `cls M`. -/
@[grind =]
theorem grothendieckLiftLinearMap_of {I K₀ : Type*} [AddCommMonoid I] [AddCommGroup K₀]
    (cls : I →+ K₀) (M : I) :
    grothendieckLiftLinearMap cls (Algebra.GrothendieckAddGroup.of M) = cls M :=
  DFunLike.congr_fun (Algebra.GrothendieckAddGroup.lift.symm_apply_apply cls) M

/-- Pullback of a $\mathbb{Z}$-bilinear Euler form $B$ on $K_0$ to the universal Grothendieck
group `Algebra.GrothendieckAddGroup I` along `HallAlgebra.grothendieckLiftLinearMap`. -/
noncomputable def grothendieckPulledEulerForm {I K₀ : Type*} [AddCommMonoid I] [AddCommGroup K₀]
    (cls : I →+ K₀) (B : K₀ →ₗ[ℤ] K₀ →ₗ[ℤ] ℤ) :
    Algebra.GrothendieckAddGroup I →ₗ[ℤ] Algebra.GrothendieckAddGroup I →ₗ[ℤ] ℤ :=
  B.compl₁₂ (grothendieckLiftLinearMap cls) (grothendieckLiftLinearMap cls)

/-- Unfolded definition of `HallAlgebra.grothendieckPulledEulerForm`. -/
theorem grothendieckPulledEulerForm_def {I K₀ : Type*} [AddCommMonoid I] [AddCommGroup K₀]
    (cls : I →+ K₀) (B : K₀ →ₗ[ℤ] K₀ →ₗ[ℤ] ℤ) :
    grothendieckPulledEulerForm cls B =
      B.compl₁₂ (grothendieckLiftLinearMap cls) (grothendieckLiftLinearMap cls) :=
  rfl

/-- Pointwise evaluation of `HallAlgebra.grothendieckPulledEulerForm`. -/
@[simp, grind =]
theorem grothendieckPulledEulerForm_apply {I K₀ : Type*} [AddCommMonoid I] [AddCommGroup K₀]
    (cls : I →+ K₀) (B : K₀ →ₗ[ℤ] K₀ →ₗ[ℤ] ℤ) (x y : Algebra.GrothendieckAddGroup I) :
    grothendieckPulledEulerForm cls B x y =
      B (grothendieckLiftLinearMap cls x) (grothendieckLiftLinearMap cls y) :=
  rfl

/-- Universal factorization of Grothendieck--Euler descent: $B$ descends $h$ along
$\mathrm{cls} : I \to_+ K_0$ if and only if `grothendieckPulledEulerForm cls B` descends $h$ along
the universal inclusion `Algebra.GrothendieckAddGroup.of`. -/
theorem isEulerDescent_grothendieckOf_iff {I K₀ : Type*} [AddCommMonoid I] [AddCommGroup K₀]
    (h : ℕ → I → I → ℕ) (cls : I →+ K₀) (B : K₀ →ₗ[ℤ] K₀ →ₗ[ℤ] ℤ) :
    IsEulerDescent h Algebra.GrothendieckAddGroup.of (grothendieckPulledEulerForm cls B) ↔
      IsEulerDescent h cls B := by
  simp only [isEulerDescent_iff, grothendieckPulledEulerForm_apply, grothendieckLiftLinearMap_of]

end EulerDescent

section FiniteQuiverDescent

universe u v

variable (Q : Type u) [Quiver.{v} Q] [Fintype Q] [∀ a b : Q, Fintype (a ⟶ b)]

/-- Canonical graded cochain-dimension function on dimension vectors $Q \to \mathbb{N}$ of a finite
quiver $Q$, given by $h^0_Q(d_1, d_2) = \sum_{i \in Q} d_1(i) d_2(i)$,
$h^1_Q(d_1, d_2) = \sum_{a, b \in Q} \lvert a \longrightarrow b \rvert \cdot (d_1(a) d_2(b))$, and
$h^{n + 2}_Q = 0$ from Ringel's standard two-term projective resolution. -/
def quiverExtDim : ℕ → (Q → ℕ) → (Q → ℕ) → ℕ
  | 0, d₁, d₂ => ∑ i : Q, d₁ i * d₂ i
  | 1, d₁, d₂ => ∑ a : Q, ∑ b : Q, Fintype.card (a ⟶ b) * (d₁ a * d₂ b)
  | _ + 2, _, _ => 0

/-- Unfolded definition of `HallAlgebra.quiverExtDim`. -/
theorem quiverExtDim_def (n : ℕ) (d₁ d₂ : Q → ℕ) :
    quiverExtDim Q n d₁ d₂ =
      match n with
      | 0 => ∑ i : Q, d₁ i * d₂ i
      | 1 => ∑ a : Q, ∑ b : Q, Fintype.card (a ⟶ b) * (d₁ a * d₂ b)
      | _ + 2 => 0 := by
  cases n with
  | zero => rfl
  | succ n =>
    cases n <;> rfl

/-- Degree-$0$ evaluation of `HallAlgebra.quiverExtDim`. -/
@[simp, grind =]
theorem quiverExtDim_zero (d₁ d₂ : Q → ℕ) :
    quiverExtDim Q 0 d₁ d₂ = ∑ i : Q, d₁ i * d₂ i :=
  rfl

/-- Degree-$1$ evaluation of `HallAlgebra.quiverExtDim`. -/
@[simp, grind =]
theorem quiverExtDim_one (d₁ d₂ : Q → ℕ) :
    quiverExtDim Q 1 d₁ d₂ = ∑ a : Q, ∑ b : Q, Fintype.card (a ⟶ b) * (d₁ a * d₂ b) :=
  rfl

/-- Vanishing of `HallAlgebra.quiverExtDim` in all degrees $n + 2 \ge 2$. -/
@[simp, grind =]
theorem quiverExtDim_add_two (n : ℕ) (d₁ d₂ : Q → ℕ) :
    quiverExtDim Q (n + 2) d₁ d₂ = 0 :=
  rfl

/-- For every finite quiver $Q$, `HallAlgebra.quiverExtDim Q` is concentrated in degrees $0$ and $1$
(`HallAlgebra.IsHereditaryExtDim`). -/
theorem isHereditaryExtDim_quiverExtDim :
    IsHereditaryExtDim (quiverExtDim Q) := by
  intro i hi d₁ d₂
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hi
  rw [Nat.add_comm 2 k]
  rfl

omit [Quiver.{v} Q] [Fintype Q] [∀ a b : Q, Fintype (a ⟶ b)] in
/-- Componentwise natural-number cast $(Q \to \mathbb{N}) \to_+ (Q \to \mathbb{Z})$ embedding the
dimension-vector monoid into the Grothendieck dimension-vector lattice $\mathbb{Z}^Q$. -/
def natCastDimVecHom : (Q → ℕ) →+ (Q → ℤ) where
  toFun d i := (d i : ℤ)
  map_zero' := by ext i; rfl
  map_add' d₁ d₂ := by ext i; simp

omit [Quiver.{v} Q] [Fintype Q] [∀ a b : Q, Fintype (a ⟶ b)] in
/-- Unfolded coordinate formula for `HallAlgebra.natCastDimVecHom`. -/
theorem natCastDimVecHom_def (d : Q → ℕ) :
    natCastDimVecHom Q d = fun i ↦ (d i : ℤ) :=
  rfl

omit [Quiver.{v} Q] [Fintype Q] [∀ a b : Q, Fintype (a ⟶ b)] in
/-- Vertexwise evaluation of `HallAlgebra.natCastDimVecHom`. -/
@[simp, grind =]
theorem natCastDimVecHom_apply (d : Q → ℕ) (i : Q) :
    natCastDimVecHom Q d i = (d i : ℤ) :=
  rfl

/-- For every finite quiver $Q$, the Ringel--Euler bilinear form `TauCeti.eulerForm Q` on
$\mathbb{Z}^Q$ descends `HallAlgebra.quiverExtDim Q` along `HallAlgebra.natCastDimVecHom Q`. -/
theorem isEulerDescent_eulerForm :
    IsEulerDescent (quiverExtDim Q) (natCastDimVecHom Q) (TauCeti.eulerForm Q) := by
  intro d₁ d₂
  rw [TauCeti.eulerForm_eq_sum_card, eulerChar_apply, quiverExtDim_zero, quiverExtDim_one]
  simp [Nat.cast_sum, Nat.cast_mul]

/-- The symmetrized bilinear form of `TauCeti.eulerForm Q` coincides with the polarized Tits form
`TauCeti.titsPolarForm Q`. -/
theorem symmetrizedBilinForm_eulerForm :
    symmetrizedBilinForm (TauCeti.eulerForm Q) = TauCeti.titsPolarForm Q := by
  ext d e
  rw [symmetrizedBilinForm_apply, TauCeti.titsPolarForm_def]

/-- The Tits quadratic map of `TauCeti.eulerForm Q` coincides with `TauCeti.titsForm Q`. -/
theorem titsQuadraticMap_eulerForm :
    titsQuadraticMap (TauCeti.eulerForm Q) = TauCeti.titsForm Q := by
  ext d
  rw [titsQuadraticMap_apply, TauCeti.titsForm_def]

/-- Under finite-quiver Euler descent, `HallAlgebra.symmetricEulerChar` on dimension vectors agrees
with `TauCeti.titsPolarForm Q`. -/
theorem symmetricEulerChar_quiverExtDim (d₁ d₂ : Q → ℕ) :
    symmetricEulerChar (quiverExtDim Q) d₁ d₂ =
      TauCeti.titsPolarForm Q (natCastDimVecHom Q d₁) (natCastDimVecHom Q d₂) := by
  rw [(isEulerDescent_eulerForm Q).symmetricEulerChar_eq, symmetrizedBilinForm_eulerForm]

/-- Under finite-quiver Euler descent, `HallAlgebra.titsChar` on dimension vectors agrees with
`TauCeti.titsForm Q`. -/
theorem titsChar_quiverExtDim (d : Q → ℕ) :
    titsChar (quiverExtDim Q) d = TauCeti.titsForm Q (natCastDimVecHom Q d) := by
  rw [(isEulerDescent_eulerForm Q).titsChar_eq, titsQuadraticMap_eulerForm]

/-- Representation bridge to `TauCeti.QuiverRep`: for any representations $M, N$ of a finite quiver
$Q$ over a field $k$, evaluating `HallAlgebra.eulerChar (quiverExtDim Q)` on their dimension vectors
`TauCeti.dimVector` equals `TauCeti.eulerForm Q` on the cast dimension vectors. -/
theorem eulerChar_quiverExtDim_dimVector.{w, t} {k : Type w} [Field k]
    (M N : TauCeti.QuiverRep.{w, u, v, t} k Q) :
    eulerChar (quiverExtDim Q) (TauCeti.dimVector M) (TauCeti.dimVector N) =
      TauCeti.eulerForm Q (natCastDimVecHom Q (TauCeti.dimVector M))
        (natCastDimVecHom Q (TauCeti.dimVector N)) :=
  (isEulerDescent_eulerForm Q (TauCeti.dimVector M) (TauCeti.dimVector N)).symm

end FiniteQuiverDescent

section Witnesses

open TauCeti.Quiver

/-- On the classical two-arrow Kronecker quiver `TauCeti.Quiver.Kronecker Bool`, the degree-$1$
component of `HallAlgebra.quiverExtDim` is non-zero
(`h^1_Q(e_{\mathrm{src}}, e_{\mathrm{tgt}}) = 2`). -/
theorem quiverExtDim_kroneckerBool_one_ne_zero :
    quiverExtDim (Kronecker Bool) 1 ≠ 0 := by
  intro h
  let d₀ : Kronecker Bool → ℕ := Pi.single Kronecker.src 1
  let d₁ : Kronecker Bool → ℕ := Pi.single Kronecker.tgt 1
  have h1 : quiverExtDim (Kronecker Bool) 1 d₀ d₁ = 0 := congrFun (congrFun h d₀) d₁
  rw [quiverExtDim_one] at h1
  simp [d₀, d₁, Kronecker.sum_univ, Kronecker.src_ne_tgt, Kronecker.src_ne_tgt.symm] at h1

/-- Non-vacuity witness: on the nontrivial dimension-vector monoid of the Kronecker quiver
`TauCeti.Quiver.Kronecker Bool`, `HallAlgebra.quiverExtDim` satisfies `IsHereditaryExtDim` with
non-zero degree-$1$ component. -/
theorem exists_isHereditaryExtDim :
    ∃ (I : Type) (_ : Nontrivial I) (h : ℕ → I → I → ℕ),
      h 1 ≠ 0 ∧ IsHereditaryExtDim h :=
  have : Nonempty (Kronecker Bool) := ⟨Kronecker.src⟩
  ⟨Kronecker Bool → ℕ, inferInstance, quiverExtDim (Kronecker Bool),
    quiverExtDim_kroneckerBool_one_ne_zero, isHereditaryExtDim_quiverExtDim (Kronecker Bool)⟩

/-- Non-tautology witness: on the nontrivial carrier `Fin 2`, a graded extension-dimension function
with non-zero degree-$2$ entry fails `IsHereditaryExtDim`. -/
theorem exists_not_isHereditaryExtDim :
    ∃ (I : Type) (_ : Nontrivial I) (h : ℕ → I → I → ℕ), ¬ IsHereditaryExtDim h := by
  refine ⟨Fin 2, inferInstance, fun k _ _ ↦ if k = 2 then 1 else 0, fun hh ↦ ?_⟩
  have h2 := hh 2 (le_refl 2) 0 0
  simp at h2

/-- Non-vacuity witness: on the nontrivial dimension-vector monoid and Grothendieck lattice of
`TauCeti.Quiver.Kronecker Bool`, `TauCeti.eulerForm` is non-zero and satisfies `IsEulerDescent`. -/
theorem exists_isEulerDescent :
    ∃ (I K₀ : Type) (_ : Nontrivial I) (_ : AddCommMonoid I) (_ : AddCommGroup K₀)
      (h : ℕ → I → I → ℕ) (cls : I →+ K₀) (B : K₀ →ₗ[ℤ] K₀ →ₗ[ℤ] ℤ),
      B ≠ 0 ∧ IsEulerDescent h cls B := by
  have : Nonempty (Kronecker Bool) := ⟨Kronecker.src⟩
  refine ⟨Kronecker Bool → ℕ, Kronecker Bool → ℤ, inferInstance, inferInstance, inferInstance,
    quiverExtDim (Kronecker Bool), natCastDimVecHom (Kronecker Bool),
    TauCeti.eulerForm (Kronecker Bool), ?_, isEulerDescent_eulerForm (Kronecker Bool)⟩
  intro hzero
  let e₀ : Kronecker Bool → ℤ := Pi.single Kronecker.src 1
  have hval : TauCeti.eulerForm (Kronecker Bool) e₀ e₀ = 0 := by
    rw [hzero]
    rfl
  rw [Kronecker.eulerForm_apply] at hval
  simp [e₀, Kronecker.src_ne_tgt.symm] at hval

/-- Non-tautology witness: on the nontrivial additive monoid $\mathbb{N}$ and $K_0 = \mathbb{Z}$,
the zero bilinear form fails `IsEulerDescent` against $h^0(m, n) = m n$, $h^{\ge 1} = 0$. -/
theorem exists_not_isEulerDescent :
    ∃ (I : Type) (_ : Nontrivial I) (_ : AddCommMonoid I)
      (h : ℕ → I → I → ℕ) (cls : I →+ ℤ) (B : ℤ →ₗ[ℤ] ℤ →ₗ[ℤ] ℤ),
      ¬ IsEulerDescent h cls B := by
  refine ⟨ℕ, inferInstance, inferInstance,
    fun k m n ↦ if k = 0 then m * n else 0, Nat.castAddMonoidHom ℤ, 0, fun hB ↦ ?_⟩
  have h11 := hB 1 1
  simp at h11

end Witnesses

end HallAlgebra

end BilinearFormsAndEulerDescent
