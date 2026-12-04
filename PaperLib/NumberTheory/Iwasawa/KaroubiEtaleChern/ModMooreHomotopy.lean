/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Exact.Basic
public import Mathlib.Algebra.Group.Prod
public import Mathlib.Algebra.Module.Torsion.Free
public import Mathlib.Algebra.Module.ZMod
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.LinearAlgebra.FreeModule.Basic

/-!
# Mod-`m` Abelian Moore Homotopy and the Universal-Coefficient Bockstein Sequence

Under standard Lean axioms, this module develops finite-coefficient abelian Moore homology and the
universal-coefficient Bockstein short exact sequence on chain complexes of torsion-free and free
abelian groups, supporting mod-`r^m` Moore homotopy descent in higher algebraic K-theory.

## Main definitions

* `PaperLib.NumberTheory.Iwasawa.KaroubiEtaleChern.ModMooreHomotopy.nsmulSubgroup` and
  `PaperLib.NumberTheory.Iwasawa.KaroubiEtaleChern.ModMooreHomotopy.ModQuotient`: the subgroup
  `m • A` of `m`-multiples and mod-`m` quotient `A / m A`, equipped with its `ZMod m`-module
  structure.
* `PaperLib.NumberTheory.Iwasawa.KaroubiEtaleChern.ModMooreHomotopy.nsmulTorsion`,
  `PaperLib.NumberTheory.Iwasawa.KaroubiEtaleChern.ModMooreHomotopy.primaryTorsion`, and
  `PaperLib.NumberTheory.Iwasawa.KaroubiEtaleChern.ModMooreHomotopy.HasBoundedPrimaryExponent`:
  the `m`-torsion subgroup `A[m]`, `r`-primary torsion `A[r^∞]`, and bounded `r`-exponent predicate.
* `PaperLib.NumberTheory.Iwasawa.KaroubiEtaleChern.ModMooreHomotopy.AbelianMooreComplex`,
  `PaperLib.NumberTheory.Iwasawa.KaroubiEtaleChern.ModMooreHomotopy.IsMooreChainComplex`,
  `PaperLib.NumberTheory.Iwasawa.KaroubiEtaleChern.ModMooreHomotopy.MooreChainHom`, and
  `PaperLib.NumberTheory.Iwasawa.KaroubiEtaleChern.ModMooreHomotopy.IsMooreChainHom`: graded
  abelian Moore complexes and chain homomorphisms.
* `PaperLib.NumberTheory.Iwasawa.KaroubiEtaleChern.ModMooreHomotopy.MooreHomology` and
  `PaperLib.NumberTheory.Iwasawa.KaroubiEtaleChern.ModMooreHomotopy.ModMooreHomology`: integral
  and mod-`m` Moore homology groups `H_n(C_•)` and `H_n(C_•, ZMod m)`.
* `PaperLib.NumberTheory.Iwasawa.KaroubiEtaleChern.ModMooreHomotopy.uctInclusion`,
  `PaperLib.NumberTheory.Iwasawa.KaroubiEtaleChern.ModMooreHomotopy.bocksteinHom`, and
  `PaperLib.NumberTheory.Iwasawa.KaroubiEtaleChern.ModMooreHomotopy.uctCokernelEquivTorsion`: the
  reduction inclusion `H_n(C_•) / m ->+ H_n(C_•, ZMod m)`, Bockstein connecting homomorphism
  `H_{k+1}(C_•, ZMod m) ->+ H_k(C_•)[m]`, and induced cokernel isomorphism.
* `PaperLib.NumberTheory.Iwasawa.KaroubiEtaleChern.ModMooreHomotopy.scaledSummandComplex`: an
  explicit rank-`2` free-abelian Moore complex realizing both non-trivial mod-`m` coinvariants and
  non-trivial Bockstein torsion classes.

## Main results

* `PaperLib.NumberTheory.Iwasawa.KaroubiEtaleChern.ModMooreHomotopy.uctInclusion_injective`,
  `PaperLib.NumberTheory.Iwasawa.KaroubiEtaleChern.ModMooreHomotopy.uct_exact`,
  `PaperLib.NumberTheory.Iwasawa.KaroubiEtaleChern.ModMooreHomotopy.bocksteinHom_surjective`, and
  `PaperLib.NumberTheory.Iwasawa.KaroubiEtaleChern.ModMooreHomotopy.free_uct_shortExact`:
  exactness of `0 -> H_{k+1}(C_•) / m -> H_{k+1}(C_•, ZMod m) -> H_k(C_•)[m] -> 0`.
* `PaperLib.NumberTheory.Iwasawa.KaroubiEtaleChern.ModMooreHomotopy.uctInclusion_natural` and
  `PaperLib.NumberTheory.Iwasawa.KaroubiEtaleChern.ModMooreHomotopy.bocksteinHom_natural`: exact
  functoriality along chain homomorphisms.
* `PaperLib.NumberTheory.Iwasawa.KaroubiEtaleChern.ModMooreHomotopy.evenDegree_cokernel_nsmul` and
  `PaperLib.NumberTheory.Iwasawa.KaroubiEtaleChern.ModMooreHomotopy.evenDegree_mem_range_nsmul`:
  `r^e`-annihilation of the degree-`(2i - 2)` reduction cokernel from `r^e`-bounded primary
  torsion in degree `2i - 3`.
* `PaperLib.NumberTheory.Iwasawa.KaroubiEtaleChern.ModMooreHomotopy.scaledSummand_bockstein_ne`
  and `PaperLib.NumberTheory.Iwasawa.KaroubiEtaleChern.ModMooreHomotopy.scaledSummand_not_mem_uct`:
  concrete ground realization over `ℤ × ℤ` and sharpness of the odd-degree exponent bound.

## References

* W. Browder (1978), *Algebraic K-theory with coefficients Z/p*, Lecture Notes in Mathematics
  **657**, Springer, pp. 40--84.
* C. Kratzer (1980), *λ-structure en K-théorie algébrique*, J. Pure Appl. Algebra **18**,
  pp. 201--219.
* C. Soulé (1979), *K-théorie des anneaux d'entiers de corps de nombres et cohomologie étale*,
  Invent. Math. **55**, pp. 251--295, §II.

## Tags

Moore homology, universal coefficient theorem, Bockstein homomorphism, finite coefficients, torsion
-/

public section

namespace PaperLib.NumberTheory.Iwasawa.KaroubiEtaleChern.ModMooreHomotopy

universe u v w

/-! ### 1. Mod-`m` Coinvariants, `m`-Torsion, and Primary Torsion Exponents -/

/-- The additive subgroup `m • A` of `m`-multiples in an additive commutative group `A`. -/
@[expose] def nsmulSubgroup (A : Type u) [AddCommGroup A] (m : ℕ) : AddSubgroup A where
  carrier := {x : A | ∃ y : A, m • y = x}
  zero_mem' := ⟨0, smul_zero m⟩
  add_mem' := by
    rintro _ _ ⟨y₁, rfl⟩ ⟨y₂, rfl⟩
    exact ⟨y₁ + y₂, smul_add m y₁ y₂⟩
  neg_mem' := by
    rintro _ ⟨y, rfl⟩
    exact ⟨-y, smul_neg m y⟩

@[simp]
theorem mem_nsmulSubgroup {A : Type u} [AddCommGroup A] {m : ℕ} {x : A} :
    x ∈ nsmulSubgroup A m ↔ ∃ y : A, m • y = x :=
  Iff.rfl

/-- The mod-`m` quotient group `A / m A` of an additive commutative group `A`. -/
@[expose] def ModQuotient (A : Type u) [AddCommGroup A] (m : ℕ) : Type u :=
  A ⧸ nsmulSubgroup A m

/-- Additive commutative group structure on `ModQuotient A m`. -/
instance instAddCommGroupModQuotient (A : Type u) [AddCommGroup A] (m : ℕ) :
    AddCommGroup (ModQuotient A m) :=
  QuotientAddGroup.Quotient.addCommGroup (nsmulSubgroup A m)

/-- The canonical quotient projection `A ->+ A / m A`. -/
@[expose] def modQuotientMk (A : Type u) [AddCommGroup A] (m : ℕ) : A →+ ModQuotient A m :=
  QuotientAddGroup.mk' (nsmulSubgroup A m)

theorem modQuotientMk_surjective (A : Type u) [AddCommGroup A] (m : ℕ) :
    Function.Surjective (modQuotientMk A m) :=
  QuotientAddGroup.mk'_surjective (nsmulSubgroup A m)

@[simp]
theorem ker_modQuotientMk (A : Type u) [AddCommGroup A] (m : ℕ) :
    (modQuotientMk A m).ker = nsmulSubgroup A m :=
  QuotientAddGroup.ker_mk' (nsmulSubgroup A m)

theorem modQuotientMk_eq_zero_iff {A : Type u} [AddCommGroup A] {m : ℕ} {x : A} :
    modQuotientMk A m x = 0 ↔ ∃ y : A, m • y = x := by
  rw [← AddMonoidHom.mem_ker, ker_modQuotientMk, mem_nsmulSubgroup]

@[simp]
theorem modQuotient_nsmul_eq_zero {A : Type u} [AddCommGroup A] (m : ℕ) (q : ModQuotient A m) :
    m • q = 0 := by
  obtain ⟨x, rfl⟩ := modQuotientMk_surjective A m q
  rw [← map_nsmul, modQuotientMk_eq_zero_iff]
  exact ⟨x, rfl⟩

/-- Canonical `ZMod m`-module structure on `ModQuotient A m`. -/
instance instModuleZModModQuotient (A : Type u) [AddCommGroup A] (m : ℕ) :
    Module (ZMod m) (ModQuotient A m) :=
  AddCommGroup.zmodModule (modQuotient_nsmul_eq_zero m)

/-- Functorial homomorphism `A / m A ->+ B / m B` induced by `f : A ->+ B`. -/
@[expose] def modQuotientMap {A : Type u} {B : Type v} [AddCommGroup A] [AddCommGroup B]
    (m : ℕ) (f : A →+ B) : ModQuotient A m →+ ModQuotient B m :=
  QuotientAddGroup.map (nsmulSubgroup A m) (nsmulSubgroup B m) f (by
    rintro _ ⟨y, rfl⟩
    exact ⟨f y, (map_nsmul f m y).symm⟩)

@[simp]
theorem modQuotientMap_mk {A : Type u} {B : Type v} [AddCommGroup A] [AddCommGroup B]
    (m : ℕ) (f : A →+ B) (x : A) :
    modQuotientMap m f (modQuotientMk A m x) = modQuotientMk B m (f x) :=
  rfl

@[simp]
theorem modQuotientMap_id (A : Type u) [AddCommGroup A] (m : ℕ) :
    modQuotientMap m (AddMonoidHom.id A) = AddMonoidHom.id (ModQuotient A m) := by
  ext q
  obtain ⟨x, rfl⟩ := modQuotientMk_surjective A m q
  rfl

theorem modQuotientMap_comp {A : Type u} {B : Type v} {E : Type w}
    [AddCommGroup A] [AddCommGroup B] [AddCommGroup E]
    (m : ℕ) (g : B →+ E) (f : A →+ B) :
    modQuotientMap m (g.comp f) = (modQuotientMap m g).comp (modQuotientMap m f) := by
  ext q
  obtain ⟨x, rfl⟩ := modQuotientMk_surjective A m q
  rfl

/-- The `m`-torsion subgroup `A[m] = {a ∈ A | m • a = 0}` of `A`. -/
@[expose] def nsmulTorsion (A : Type u) [AddCommGroup A] (m : ℕ) : AddSubgroup A where
  carrier := {x : A | m • x = 0}
  zero_mem' := smul_zero m
  add_mem' := by
    intro x y hx hy
    change m • (x + y) = 0
    rw [smul_add, hx, hy, add_zero]
  neg_mem' := by
    intro x hx
    change m • (-x) = 0
    rw [smul_neg, hx, neg_zero]

@[simp]
theorem mem_nsmulTorsion {A : Type u} [AddCommGroup A] {m : ℕ} {x : A} :
    x ∈ nsmulTorsion A m ↔ m • x = 0 :=
  Iff.rfl

@[simp]
theorem nsmulTorsion_nsmul_eq_zero {A : Type u} [AddCommGroup A] (m : ℕ)
    (x : nsmulTorsion A m) : m • x = 0 := by
  apply Subtype.ext
  exact x.2

/-- Canonical `ZMod m`-module structure on the `m`-torsion subgroup `A[m]`. -/
instance instModuleZModNsmulTorsion (A : Type u) [AddCommGroup A] (m : ℕ) :
    Module (ZMod m) (nsmulTorsion A m) :=
  AddCommGroup.zmodModule (nsmulTorsion_nsmul_eq_zero m)

/-- Functorial homomorphism `A[m] ->+ B[m]` induced by `f : A ->+ B`. -/
@[expose] def nsmulTorsionMap {A : Type u} {B : Type v} [AddCommGroup A] [AddCommGroup B]
    (m : ℕ) (f : A →+ B) : nsmulTorsion A m →+ nsmulTorsion B m where
  toFun x := ⟨f x.1, by
    change m • f x.1 = 0
    rw [← map_nsmul, x.2, map_zero]⟩
  map_zero' := by
    apply Subtype.ext
    exact map_zero f
  map_add' x y := by
    apply Subtype.ext
    exact map_add f x.1 y.1

@[simp]
theorem coe_nsmulTorsionMap {A : Type u} {B : Type v} [AddCommGroup A] [AddCommGroup B]
    (m : ℕ) (f : A →+ B) (x : nsmulTorsion A m) :
    (nsmulTorsionMap m f x : B) = f x.1 :=
  rfl

@[simp]
theorem nsmulTorsionMap_id (A : Type u) [AddCommGroup A] (m : ℕ) :
    nsmulTorsionMap m (AddMonoidHom.id A) = AddMonoidHom.id (nsmulTorsion A m) := by
  ext x
  rfl

theorem nsmulTorsionMap_comp {A : Type u} {B : Type v} {E : Type w}
    [AddCommGroup A] [AddCommGroup B] [AddCommGroup E]
    (m : ℕ) (g : B →+ E) (f : A →+ B) :
    nsmulTorsionMap m (g.comp f) = (nsmulTorsionMap m g).comp (nsmulTorsionMap m f) := by
  ext x
  rfl

/-- The `r`-primary torsion subgroup `A[r^∞] = {a ∈ A | ∃ k, (r ^ k) • a = 0}`. -/
@[expose] def primaryTorsion (A : Type u) [AddCommGroup A] (r : ℕ) : AddSubgroup A where
  carrier := {x : A | ∃ k : ℕ, (r ^ k) • x = 0}
  zero_mem' := ⟨0, smul_zero 1⟩
  add_mem' := by
    intro x y ⟨kx, hkx⟩ ⟨ky, hky⟩
    refine ⟨kx + ky, ?_⟩
    have hx0 : (r ^ (kx + ky)) • x = 0 := by
      rw [pow_add, mul_comm, mul_smul, hkx, smul_zero]
    have hy0 : (r ^ (kx + ky)) • y = 0 := by
      rw [pow_add, mul_smul, hky, smul_zero]
    rw [smul_add, hx0, hy0, add_zero]
  neg_mem' := by
    intro x ⟨kx, hkx⟩
    exact ⟨kx, by rw [smul_neg, hkx, neg_zero]⟩

@[simp]
theorem mem_primaryTorsion {A : Type u} [AddCommGroup A] {r : ℕ} {x : A} :
    x ∈ primaryTorsion A r ↔ ∃ k : ℕ, (r ^ k) • x = 0 :=
  Iff.rfl

theorem nsmulTorsion_le_primary (A : Type u) [AddCommGroup A] (r m : ℕ) :
    nsmulTorsion A (r ^ m) ≤ primaryTorsion A r := by
  intro x hx
  exact ⟨m, hx⟩

/-- Predicate asserting that `A[r^∞]` is annihilated uniformly by `r ^ e`. -/
@[expose] def HasBoundedPrimaryExponent (A : Type u) [AddCommGroup A] (r e : ℕ) : Prop :=
  ∀ x ∈ primaryTorsion A r, (r ^ e) • x = 0

theorem nsmul_zero_of_boundedExp {A : Type u} [AddCommGroup A] {r e m : ℕ}
    (hexp : HasBoundedPrimaryExponent A r e) (x : nsmulTorsion A (r ^ m)) :
    (r ^ e) • x = 0 := by
  apply Subtype.ext
  exact hexp x.1 (nsmulTorsion_le_primary A r m x.2)

/-! ### 2. Abelian Moore Complexes and Integral / Mod-`m` Moore Homology -/

/-- An `ℕ`-graded abelian Moore complex on `C : ℕ -> Type u`, specified by its differentials
`d n : C (n + 1) ->+ C n`. -/
@[ext] structure AbelianMooreComplex (C : ℕ → Type u) [∀ n, AddCommGroup (C n)] where
  /-- Degree-`(n + 1)` boundary homomorphism `C (n + 1) ->+ C n`. -/
  d : ∀ n : ℕ, C (n + 1) →+ C n

/-- Chain-complex condition `d_n ∘ d_{n+1} = 0` for an abelian Moore complex. -/
@[expose] def IsMooreChainComplex {C : ℕ → Type u} [∀ n, AddCommGroup (C n)]
    (M : AbelianMooreComplex C) : Prop :=
  ∀ n : ℕ, (M.d n).comp (M.d (n + 1)) = 0

theorem isMooreChainComplex_apply {C : ℕ → Type u} [∀ n, AddCommGroup (C n)]
    {M : AbelianMooreComplex C} (hM : IsMooreChainComplex M) (n : ℕ) (x : C (n + 2)) :
    M.d n (M.d (n + 1) x) = 0 :=
  DFunLike.congr_fun (hM n) x

/-- Graded additive homomorphism between carrier families of abelian Moore complexes. -/
@[ext] structure MooreChainHom (C : ℕ → Type u) (D : ℕ → Type v)
    [∀ n, AddCommGroup (C n)] [∀ n, AddCommGroup (D n)] where
  /-- Degree-`n` component `C n ->+ D n`. -/
  hom : ∀ n : ℕ, C n →+ D n

/-- Identity graded homomorphism on `C`. -/
@[expose] def MooreChainHom.id (C : ℕ → Type u) [∀ n, AddCommGroup (C n)] :
    MooreChainHom C C where
  hom n := AddMonoidHom.id (C n)

/-- Composition of graded homomorphisms `g ∘ f`. -/
@[expose] def MooreChainHom.comp {C : ℕ → Type u} {D : ℕ → Type v} {F : ℕ → Type w}
    [∀ n, AddCommGroup (C n)] [∀ n, AddCommGroup (D n)] [∀ n, AddCommGroup (F n)]
    (g : MooreChainHom D F) (f : MooreChainHom C D) :
    MooreChainHom C F where
  hom n := (g.hom n).comp (f.hom n)

/-- Chain-map compatibility `N.d n ∘ f_{n+1} = f_n ∘ M.d n` across all degrees. -/
@[expose] def IsMooreChainHom {C : ℕ → Type u} {D : ℕ → Type v}
    [∀ n, AddCommGroup (C n)] [∀ n, AddCommGroup (D n)]
    (M : AbelianMooreComplex C) (N : AbelianMooreComplex D) (f : MooreChainHom C D) : Prop :=
  ∀ n : ℕ, (N.d n).comp (f.hom (n + 1)) = (f.hom n).comp (M.d n)

theorem isMooreChainHom_id {C : ℕ → Type u} [∀ n, AddCommGroup (C n)]
    (M : AbelianMooreComplex C) : IsMooreChainHom M M (MooreChainHom.id C) := by
  intro n
  rfl

theorem isMooreChainHom_comp {C : ℕ → Type u} {D : ℕ → Type v} {F : ℕ → Type w}
    [∀ n, AddCommGroup (C n)] [∀ n, AddCommGroup (D n)] [∀ n, AddCommGroup (F n)]
    {M : AbelianMooreComplex C} {N : AbelianMooreComplex D} {P : AbelianMooreComplex F}
    {g : MooreChainHom D F} {f : MooreChainHom C D}
    (hg : IsMooreChainHom N P g) (hf : IsMooreChainHom M N f) :
    IsMooreChainHom M P (MooreChainHom.comp g f) := by
  intro n
  ext x
  exact (DFunLike.congr_fun (hg n) (f.hom (n + 1) x)).trans
    (congrArg (g.hom n) (DFunLike.congr_fun (hf n) x))

/-- Subgroup of `n`-cycles `Z_n(M)` (`⊤` in degree `0`, `ker(d_n)` in degree `n + 1`). -/
@[expose] def mooreCycles {C : ℕ → Type u} [∀ n, AddCommGroup (C n)]
    (M : AbelianMooreComplex C) : ∀ n : ℕ, AddSubgroup (C n)
  | 0 => ⊤
  | n + 1 => (M.d n).ker

@[simp]
theorem mem_mooreCycles_zero {C : ℕ → Type u} [∀ n, AddCommGroup (C n)]
    (M : AbelianMooreComplex C) (x : C 0) : x ∈ mooreCycles M 0 :=
  trivial

@[simp]
theorem mem_mooreCycles_succ {C : ℕ → Type u} [∀ n, AddCommGroup (C n)]
    (M : AbelianMooreComplex C) (n : ℕ) (x : C (n + 1)) :
    x ∈ mooreCycles M (n + 1) ↔ M.d n x = 0 :=
  Iff.rfl

/-- Subgroup of `n`-boundaries `B_n(M) = range(d_n)`. -/
@[expose] def mooreBoundaries {C : ℕ → Type u} [∀ n, AddCommGroup (C n)]
    (M : AbelianMooreComplex C) (n : ℕ) : AddSubgroup (C n) :=
  (M.d n).range

@[simp]
theorem mem_mooreBoundaries {C : ℕ → Type u} [∀ n, AddCommGroup (C n)]
    (M : AbelianMooreComplex C) (n : ℕ) (x : C n) :
    x ∈ mooreBoundaries M n ↔ ∃ w : C (n + 1), M.d n w = x :=
  Iff.rfl

theorem mooreBoundaries_le_mooreCycles {C : ℕ → Type u} [∀ n, AddCommGroup (C n)]
    {M : AbelianMooreComplex C} (hM : IsMooreChainComplex M) (n : ℕ) :
    mooreBoundaries M n ≤ mooreCycles M n := by
  cases n with
  | zero => exact le_top
  | succ k =>
    rintro _ ⟨w, rfl⟩
    exact isMooreChainComplex_apply hM k w

/-- Subgroup of boundaries pulled back into `mooreCycles M n`. -/
@[expose] def mooreBoundariesInCycles {C : ℕ → Type u} [∀ n, AddCommGroup (C n)]
    (M : AbelianMooreComplex C) (n : ℕ) : AddSubgroup (mooreCycles M n) :=
  (mooreBoundaries M n).comap (mooreCycles M n).subtype

@[simp]
theorem mem_mooreBoundariesInCycles {C : ℕ → Type u} [∀ n, AddCommGroup (C n)]
    (M : AbelianMooreComplex C) (n : ℕ) (z : mooreCycles M n) :
    z ∈ mooreBoundariesInCycles M n ↔ ∃ w : C (n + 1), M.d n w = z.1 :=
  Iff.rfl

/-- Degree-`n` Moore homology / homotopy group `H_n(M) = Z_n(M) / B_n(M)`. -/
@[expose] def MooreHomology {C : ℕ → Type u} [∀ n, AddCommGroup (C n)]
    (M : AbelianMooreComplex C) (n : ℕ) : Type u :=
  mooreCycles M n ⧸ mooreBoundariesInCycles M n

/-- Additive commutative group structure on `MooreHomology M n`. -/
instance instAddCommGroupMooreHomology {C : ℕ → Type u} [∀ n, AddCommGroup (C n)]
    (M : AbelianMooreComplex C) (n : ℕ) : AddCommGroup (MooreHomology M n) :=
  QuotientAddGroup.Quotient.addCommGroup (mooreBoundariesInCycles M n)

/-- Canonical quotient map `Z_n(M) ->+ H_n(M)` sending an `n`-cycle to its homology class. -/
@[expose] def mooreHomologyMk {C : ℕ → Type u} [∀ n, AddCommGroup (C n)]
    (M : AbelianMooreComplex C) (n : ℕ) : mooreCycles M n →+ MooreHomology M n :=
  QuotientAddGroup.mk' (mooreBoundariesInCycles M n)

theorem mooreHomologyMk_surjective {C : ℕ → Type u} [∀ n, AddCommGroup (C n)]
    (M : AbelianMooreComplex C) (n : ℕ) : Function.Surjective (mooreHomologyMk M n) :=
  QuotientAddGroup.mk'_surjective (mooreBoundariesInCycles M n)

@[simp]
theorem ker_mooreHomologyMk {C : ℕ → Type u} [∀ n, AddCommGroup (C n)]
    (M : AbelianMooreComplex C) (n : ℕ) :
    (mooreHomologyMk M n).ker = mooreBoundariesInCycles M n :=
  QuotientAddGroup.ker_mk' (mooreBoundariesInCycles M n)

theorem mooreHomologyMk_eq_zero_iff {C : ℕ → Type u} [∀ n, AddCommGroup (C n)]
    (M : AbelianMooreComplex C) (n : ℕ) (z : mooreCycles M n) :
    mooreHomologyMk M n z = 0 ↔ ∃ w : C (n + 1), M.d n w = z.1 := by
  rw [← AddMonoidHom.mem_ker, ker_mooreHomologyMk, mem_mooreBoundariesInCycles]

/-- Functorial homomorphism on `n`-cycles induced by a Moore chain homomorphism. -/
@[expose] def mooreCyclesMap {C : ℕ → Type u} {D : ℕ → Type v}
    [∀ n, AddCommGroup (C n)] [∀ n, AddCommGroup (D n)]
    (M : AbelianMooreComplex C) (N : AbelianMooreComplex D)
    (f : MooreChainHom C D) (hf : IsMooreChainHom M N f) (n : ℕ) :
    mooreCycles M n →+ mooreCycles N n where
  toFun z := ⟨f.hom n z.1, by
    cases n with
    | zero => exact trivial
    | succ k =>
      have hx : M.d k z.1 = 0 := z.2
      rw [mem_mooreCycles_succ]
      have hcomm := DFunLike.congr_fun (hf k) z.1
      change N.d k (f.hom (k + 1) z.1) = f.hom k (M.d k z.1) at hcomm
      rw [hcomm, hx, map_zero]⟩
  map_zero' := by
    apply Subtype.ext
    exact map_zero (f.hom n)
  map_add' z₁ z₂ := by
    apply Subtype.ext
    exact map_add (f.hom n) z₁.1 z₂.1

/-- Functorial homomorphism `H_n(M) ->+ H_n(N)` induced by a Moore chain homomorphism. -/
@[expose] def mooreHomologyMap {C : ℕ → Type u} {D : ℕ → Type v}
    [∀ n, AddCommGroup (C n)] [∀ n, AddCommGroup (D n)]
    (M : AbelianMooreComplex C) (N : AbelianMooreComplex D)
    (f : MooreChainHom C D) (hf : IsMooreChainHom M N f) (n : ℕ) :
    MooreHomology M n →+ MooreHomology N n :=
  QuotientAddGroup.map (mooreBoundariesInCycles M n) (mooreBoundariesInCycles N n)
    (mooreCyclesMap M N f hf n) (by
      rintro z ⟨w, hw⟩
      refine ⟨f.hom (n + 1) w, ?_⟩
      have hcomm := DFunLike.congr_fun (hf n) w
      change N.d n (f.hom (n + 1) w) = f.hom n (M.d n w) at hcomm
      rw [hcomm, hw]
      rfl)

@[simp]
theorem mooreHomologyMap_mk {C : ℕ → Type u} {D : ℕ → Type v}
    [∀ n, AddCommGroup (C n)] [∀ n, AddCommGroup (D n)]
    (M : AbelianMooreComplex C) (N : AbelianMooreComplex D)
    (f : MooreChainHom C D) (hf : IsMooreChainHom M N f) (n : ℕ) (z : mooreCycles M n) :
    mooreHomologyMap M N f hf n (mooreHomologyMk M n z) =
      mooreHomologyMk N n (mooreCyclesMap M N f hf n z) :=
  rfl

@[simp]
theorem mooreHomologyMap_id {C : ℕ → Type u} [∀ n, AddCommGroup (C n)]
    (M : AbelianMooreComplex C) (n : ℕ) :
    mooreHomologyMap M M (MooreChainHom.id C) (isMooreChainHom_id M) n =
      AddMonoidHom.id (MooreHomology M n) := by
  ext c
  obtain ⟨z, rfl⟩ := mooreHomologyMk_surjective M n c
  rfl

/-- The mod-`m` Moore complex `C_• / m C_•` obtained by reducing each chain group modulo `m`. -/
@[expose] def modMooreComplex {C : ℕ → Type u} [∀ n, AddCommGroup (C n)]
    (M : AbelianMooreComplex C) (m : ℕ) :
    AbelianMooreComplex (fun n => ModQuotient (C n) m) where
  d n := modQuotientMap m (M.d n)

theorem isMooreChain_modMoore {C : ℕ → Type u} [∀ n, AddCommGroup (C n)]
    {M : AbelianMooreComplex C} (hM : IsMooreChainComplex M) (m : ℕ) :
    IsMooreChainComplex (modMooreComplex M m) := by
  intro n
  ext q
  obtain ⟨x, rfl⟩ := modQuotientMk_surjective (C (n + 2)) m q
  change modQuotientMk (C n) m (M.d n (M.d (n + 1) x)) = 0
  rw [isMooreChainComplex_apply hM n x, map_zero]

/-- Degreewise mod-`m` quotient chain homomorphism `C_• -> C_• / m C_•`. -/
@[expose] def modProjectionChainHom (C : ℕ → Type u) [∀ n, AddCommGroup (C n)] (m : ℕ) :
    MooreChainHom C (fun n => ModQuotient (C n) m) where
  hom n := modQuotientMk (C n) m

theorem isMooreChainHom_modProjection {C : ℕ → Type u} [∀ n, AddCommGroup (C n)]
    (M : AbelianMooreComplex C) (m : ℕ) :
    IsMooreChainHom M (modMooreComplex M m) (modProjectionChainHom C m) := by
  intro n
  ext x
  rfl

/-- Mod-`m` Moore homology `H_n(M, ZMod m) = H_n(M / m M)`. -/
@[expose] def ModMooreHomology {C : ℕ → Type u} [∀ n, AddCommGroup (C n)]
    (M : AbelianMooreComplex C) (m n : ℕ) : Type u :=
  MooreHomology (modMooreComplex M m) n

/-- Additive commutative group structure on `ModMooreHomology M m n`. -/
instance instAddCommModMooreHomology {C : ℕ → Type u} [∀ n, AddCommGroup (C n)]
    (M : AbelianMooreComplex C) (m n : ℕ) : AddCommGroup (ModMooreHomology M m n) :=
  instAddCommGroupMooreHomology (modMooreComplex M m) n

@[simp]
theorem modMooreHomology_nsmul_eq_zero {C : ℕ → Type u} [∀ n, AddCommGroup (C n)]
    (M : AbelianMooreComplex C) (m n : ℕ) (ξ : ModMooreHomology M m n) :
    m • ξ = 0 := by
  obtain ⟨ζ, hζ_mk⟩ := mooreHomologyMk_surjective (modMooreComplex M m) n ξ
  have hζ : m • ζ = 0 := by
    apply Subtype.ext
    exact modQuotient_nsmul_eq_zero m ζ.1
  have hm : m • mooreHomologyMk (modMooreComplex M m) n ζ = 0 := by
    rw [← map_nsmul, hζ, map_zero]
  exact Eq.trans (congrArg (fun c : MooreHomology (modMooreComplex M m) n => m • c) hζ_mk.symm) hm

/-- Canonical `ZMod m`-module structure on `ModMooreHomology M m n`. -/
instance instModZModModMooreHomology {C : ℕ → Type u} [∀ n, AddCommGroup (C n)]
    (M : AbelianMooreComplex C) (m n : ℕ) : Module (ZMod m) (ModMooreHomology M m n) :=
  AddCommGroup.zmodModule (modMooreHomology_nsmul_eq_zero M m n)

/-- Mod-`m` reduction chain homomorphism `M / m M -> N / m N` induced by `f : M -> N`. -/
@[expose] def modMooreChainHom {C : ℕ → Type u} {D : ℕ → Type v}
    [∀ n, AddCommGroup (C n)] [∀ n, AddCommGroup (D n)]
    (m : ℕ) (f : MooreChainHom C D) :
    MooreChainHom (fun n => ModQuotient (C n) m) (fun n => ModQuotient (D n) m) where
  hom n := modQuotientMap m (f.hom n)

theorem isMooreChainHom_modMoore {C : ℕ → Type u} {D : ℕ → Type v}
    [∀ n, AddCommGroup (C n)] [∀ n, AddCommGroup (D n)]
    {M : AbelianMooreComplex C} {N : AbelianMooreComplex D}
    {f : MooreChainHom C D} (hf : IsMooreChainHom M N f) (m : ℕ) :
    IsMooreChainHom (modMooreComplex M m) (modMooreComplex N m) (modMooreChainHom m f) := by
  intro n
  ext q
  obtain ⟨x, rfl⟩ := modQuotientMk_surjective (C (n + 1)) m q
  change modQuotientMk (D n) m (N.d n (f.hom (n + 1) x)) =
    modQuotientMk (D n) m (f.hom n (M.d n x))
  exact congrArg (modQuotientMk (D n) m) (DFunLike.congr_fun (hf n) x)

/-- Functorial homomorphism `H_n(M, ZMod m) ->+ H_n(N, ZMod m)` induced by a chain map. -/
@[expose] def modMooreHomologyMap {C : ℕ → Type u} {D : ℕ → Type v}
    [∀ n, AddCommGroup (C n)] [∀ n, AddCommGroup (D n)]
    (M : AbelianMooreComplex C) (N : AbelianMooreComplex D)
    (f : MooreChainHom C D) (hf : IsMooreChainHom M N f) (m n : ℕ) :
    ModMooreHomology M m n →+ ModMooreHomology N m n :=
  mooreHomologyMap (modMooreComplex M m) (modMooreComplex N m)
    (modMooreChainHom m f) (isMooreChainHom_modMoore hf m) n

/-- Coefficient reduction homomorphism `H_n(M) ->+ H_n(M, ZMod m)`. -/
@[expose] def modReductionHom {C : ℕ → Type u} [∀ n, AddCommGroup (C n)]
    (M : AbelianMooreComplex C) (m n : ℕ) : MooreHomology M n →+ ModMooreHomology M m n :=
  mooreHomologyMap M (modMooreComplex M m) (modProjectionChainHom C m)
    (isMooreChainHom_modProjection M m) n

/-- Universal-coefficient reduction homomorphism `H_n(M) / m H_n(M) ->+ H_n(M, ZMod m)`. -/
@[expose] def uctInclusion {C : ℕ → Type u} [∀ n, AddCommGroup (C n)]
    (M : AbelianMooreComplex C) (m n : ℕ) :
    ModQuotient (MooreHomology M n) m →+ ModMooreHomology M m n :=
  QuotientAddGroup.lift (nsmulSubgroup (MooreHomology M n) m) (modReductionHom M m n) (by
    rintro _ ⟨y, rfl⟩
    rw [AddMonoidHom.mem_ker, map_nsmul]
    exact modMooreHomology_nsmul_eq_zero M m n (modReductionHom M m n y))

@[simp]
theorem uctInclusion_mk {C : ℕ → Type u} [∀ n, AddCommGroup (C n)]
    (M : AbelianMooreComplex C) (m n : ℕ) (c : MooreHomology M n) :
    uctInclusion M m n (modQuotientMk (MooreHomology M n) m c) = modReductionHom M m n c :=
  rfl

@[simp]
theorem range_uctInclusion_eq {C : ℕ → Type u} [∀ n, AddCommGroup (C n)]
    (M : AbelianMooreComplex C) (m n : ℕ) :
    (uctInclusion M m n).range = (modReductionHom M m n).range := by
  ext ξ
  constructor
  · rintro ⟨q, rfl⟩
    obtain ⟨c, rfl⟩ := modQuotientMk_surjective (MooreHomology M n) m q
    exact ⟨c, rfl⟩
  · rintro ⟨c, rfl⟩
    exact ⟨modQuotientMk (MooreHomology M n) m c, rfl⟩

/-- Naturality of `uctInclusion` along a Moore chain homomorphism. -/
theorem uctInclusion_natural {C : ℕ → Type u} {D : ℕ → Type v}
    [∀ n, AddCommGroup (C n)] [∀ n, AddCommGroup (D n)]
    (M : AbelianMooreComplex C) (N : AbelianMooreComplex D)
    (f : MooreChainHom C D) (hf : IsMooreChainHom M N f) (m n : ℕ) :
    (modMooreHomologyMap M N f hf m n).comp (uctInclusion M m n) =
      (uctInclusion N m n).comp (modQuotientMap m (mooreHomologyMap M N f hf n)) := by
  ext q
  obtain ⟨c, rfl⟩ := modQuotientMk_surjective (MooreHomology M n) m q
  obtain ⟨z, rfl⟩ := mooreHomologyMk_surjective M n c
  rfl

/-! ### 3. Universal-Coefficient Bockstein Sequence on Torsion-Free Moore Complexes -/

private theorem nsmul_injective_of_torsionFree {A : Type u} [AddCommGroup A]
    [Module.IsTorsionFree ℤ A] {m : ℕ} [NeZero m] :
    Function.Injective (fun a : A => m • a) := by
  intro a b hab
  have hm : (m : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
  have hz : (m : ℤ) • a = (m : ℤ) • b := by
    rw [natCast_zsmul, natCast_zsmul]
    exact hab
  exact smul_right_injective A hm hz

/-- Injectivity of `H_{k+1}(M) / m H_{k+1}(M) ->+ H_{k+1}(M, ZMod m)` when `C_k` is
`ℤ`-torsion-free. -/
theorem uctInclusion_injective {C : ℕ → Type u} [∀ n, AddCommGroup (C n)]
    (M : AbelianMooreComplex C) (hM : IsMooreChainComplex M)
    (m : ℕ) [NeZero m] (k : ℕ) [Module.IsTorsionFree ℤ (C k)] :
    Function.Injective (uctInclusion M m (k + 1)) := by
  rw [← AddMonoidHom.ker_eq_bot_iff, eq_bot_iff]
  intro q hq
  obtain ⟨c, rfl⟩ := modQuotientMk_surjective (MooreHomology M (k + 1)) m q
  obtain ⟨z, rfl⟩ := mooreHomologyMk_surjective M (k + 1) c
  rw [AddMonoidHom.mem_ker, uctInclusion_mk] at hq
  change mooreHomologyMk (modMooreComplex M m) (k + 1)
    ⟨modQuotientMk (C (k + 1)) m z.1, _⟩ = 0 at hq
  rw [mooreHomologyMk_eq_zero_iff] at hq
  rcases hq with ⟨qw, hqw⟩
  obtain ⟨w, rfl⟩ := modQuotientMk_surjective (C (k + 2)) m qw
  change modQuotientMk (C (k + 1)) m (M.d (k + 1) w) = modQuotientMk (C (k + 1)) m z.1 at hqw
  have hsub : modQuotientMk (C (k + 1)) m (z.1 - M.d (k + 1) w) = 0 := by
    rw [map_sub, hqw, sub_self]
  rcases (modQuotientMk_eq_zero_iff).mp hsub with ⟨u, hu⟩
  have hdu_mul : m • M.d k u = m • (0 : C k) := by
    rw [smul_zero, ← map_nsmul, hu, map_sub]
    have hz0 : M.d k z.1 = 0 := z.2
    rw [hz0, isMooreChainComplex_apply hM k w, sub_self]
  let uz : mooreCycles M (k + 1) := ⟨u, nsmul_injective_of_torsionFree hdu_mul⟩
  have hrel : mooreHomologyMk M (k + 1) z = m • mooreHomologyMk M (k + 1) uz := by
    rw [← map_nsmul, ← sub_eq_zero, ← map_sub, mooreHomologyMk_eq_zero_iff]
    refine ⟨w, ?_⟩
    have hzu : z.1 - m • u = M.d (k + 1) w := by
      rw [hu, sub_sub_cancel]
    exact hzu.symm
  change modQuotientMk (MooreHomology M (k + 1)) m (mooreHomologyMk M (k + 1) z) = 0
  rw [modQuotientMk_eq_zero_iff]
  exact ⟨mooreHomologyMk M (k + 1) uz, hrel.symm⟩

/-- Degree-`0` universal-coefficient isomorphism: `uctInclusion M m 0` is bijective for every
Moore complex `M` without any torsion-freeness hypothesis. -/
theorem uctInclusion_zero_bijective {C : ℕ → Type u} [∀ n, AddCommGroup (C n)]
    (M : AbelianMooreComplex C) (m : ℕ) :
    Function.Bijective (uctInclusion M m 0) := by
  constructor
  · rw [← AddMonoidHom.ker_eq_bot_iff, eq_bot_iff]
    intro q hq
    obtain ⟨c, rfl⟩ := modQuotientMk_surjective (MooreHomology M 0) m q
    obtain ⟨z, rfl⟩ := mooreHomologyMk_surjective M 0 c
    rw [AddMonoidHom.mem_ker, uctInclusion_mk] at hq
    change mooreHomologyMk (modMooreComplex M m) 0
      ⟨modQuotientMk (C 0) m z.1, trivial⟩ = 0 at hq
    rcases (mooreHomologyMk_eq_zero_iff _ 0 _).mp hq with ⟨qw, hqw⟩
    obtain ⟨w, rfl⟩ := modQuotientMk_surjective (C 1) m qw
    change modQuotientMk (C 0) m (M.d 0 w) = modQuotientMk (C 0) m z.1 at hqw
    have hsub : modQuotientMk (C 0) m (z.1 - M.d 0 w) = 0 := by
      rw [map_sub, hqw, sub_self]
    rcases (modQuotientMk_eq_zero_iff).mp hsub with ⟨u, hu⟩
    let uz : mooreCycles M 0 := ⟨u, trivial⟩
    change modQuotientMk (MooreHomology M 0) m (mooreHomologyMk M 0 z) = 0
    rw [modQuotientMk_eq_zero_iff]
    refine ⟨mooreHomologyMk M 0 uz, ?_⟩
    rw [← map_nsmul, eq_comm, ← sub_eq_zero, ← map_sub, mooreHomologyMk_eq_zero_iff]
    refine ⟨w, ?_⟩
    have hzu : z.1 - m • u = M.d 0 w := by
      rw [hu, sub_sub_cancel]
    exact hzu.symm
  · intro ξ
    obtain ⟨ζ, rfl⟩ := mooreHomologyMk_surjective (modMooreComplex M m) 0 ξ
    obtain ⟨x, hx⟩ := modQuotientMk_surjective (C 0) m ζ.1
    refine ⟨modQuotientMk (MooreHomology M 0) m (mooreHomologyMk M 0 ⟨x, trivial⟩), ?_⟩
    rw [uctInclusion_mk]
    change mooreHomologyMk (modMooreComplex M m) 0 ⟨modQuotientMk (C 0) m x, trivial⟩ =
      mooreHomologyMk (modMooreComplex M m) 0 ζ
    congr 1
    apply Subtype.ext
    exact hx

private theorem exists_div_mem_mooreCycles {C : ℕ → Type u} [∀ n, AddCommGroup (C n)]
    [∀ n, Module.IsTorsionFree ℤ (C n)]
    {M : AbelianMooreComplex C} (hM : IsMooreChainComplex M)
    (m : ℕ) [NeZero m] (k : ℕ) {x : C (k + 1)} {y : C k} (hy : m • y = M.d k x) :
    y ∈ mooreCycles M k := by
  cases k with
  | zero => exact trivial
  | succ j =>
    rw [mem_mooreCycles_succ]
    have hmul : m • M.d j y = m • (0 : C j) := by
      rw [smul_zero, ← map_nsmul, hy, isMooreChainComplex_apply hM j x]
    exact nsmul_injective_of_torsionFree hmul

private noncomputable def bocksteinOnCyclesFun {C : ℕ → Type u} [∀ n, AddCommGroup (C n)]
    [∀ n, Module.IsTorsionFree ℤ (C n)]
    (M : AbelianMooreComplex C) (hM : IsMooreChainComplex M) (m : ℕ) [NeZero m] (k : ℕ)
    (ζ : mooreCycles (modMooreComplex M m) (k + 1)) :
    nsmulTorsion (MooreHomology M k) m := by
  let x : C (k + 1) := Quotient.out ζ.1
  have hx_mk : modQuotientMk (C (k + 1)) m x = ζ.1 := Quotient.out_eq' ζ.1
  have hdx : modQuotientMk (C k) m (M.d k x) = 0 := by
    have hζ : (modMooreComplex M m).d k ζ.1 = 0 := ζ.2
    rw [← hx_mk] at hζ
    exact hζ
  have hex : ∃ y : C k, m • y = M.d k x := (modQuotientMk_eq_zero_iff).mp hdx
  let y : C k := Classical.choose hex
  have hy : m • y = M.d k x := Classical.choose_spec hex
  let yz : mooreCycles M k := ⟨y, exists_div_mem_mooreCycles hM m k hy⟩
  refine ⟨mooreHomologyMk M k yz, ?_⟩
  rw [mem_nsmulTorsion, ← map_nsmul, mooreHomologyMk_eq_zero_iff]
  exact ⟨x, hy.symm⟩

private theorem bocksteinOnCyclesFun_spec {C : ℕ → Type u} [∀ n, AddCommGroup (C n)]
    [∀ n, Module.IsTorsionFree ℤ (C n)]
    (M : AbelianMooreComplex C) (hM : IsMooreChainComplex M) (m : ℕ) [NeZero m] (k : ℕ)
    (ζ : mooreCycles (modMooreComplex M m) (k + 1))
    (x : C (k + 1)) (hx : modQuotientMk (C (k + 1)) m x = ζ.1)
    (y : mooreCycles M k) (hy : m • y.1 = M.d k x) :
    (bocksteinOnCyclesFun M hM m k ζ).1 = mooreHomologyMk M k y := by
  let x₀ : C (k + 1) := Quotient.out ζ.1
  have hx₀ : modQuotientMk (C (k + 1)) m x₀ = ζ.1 := Quotient.out_eq' ζ.1
  have hdx₀ : modQuotientMk (C k) m (M.d k x₀) = 0 := by
    have hζ : (modMooreComplex M m).d k ζ.1 = 0 := ζ.2
    rw [← hx₀] at hζ
    exact hζ
  let y₀ : C k := Classical.choose ((modQuotientMk_eq_zero_iff).mp hdx₀)
  have hy₀ : m • y₀ = M.d k x₀ := Classical.choose_spec ((modQuotientMk_eq_zero_iff).mp hdx₀)
  let y₀z : mooreCycles M k := ⟨y₀, exists_div_mem_mooreCycles hM m k hy₀⟩
  change mooreHomologyMk M k y₀z = mooreHomologyMk M k y
  have hdiff : modQuotientMk (C (k + 1)) m (x₀ - x) = 0 := by
    rw [map_sub, hx₀, hx, sub_self]
  rcases (modQuotientMk_eq_zero_iff).mp hdiff with ⟨v, hv⟩
  have hmul : m • (y₀ - y.1) = m • M.d k v := by
    rw [smul_sub, hy₀, hy, ← map_sub, ← hv, map_nsmul]
  have hyeq : y₀ - y.1 = M.d k v := nsmul_injective_of_torsionFree hmul
  rw [← sub_eq_zero, ← map_sub, mooreHomologyMk_eq_zero_iff]
  exact ⟨v, hyeq.symm⟩

private noncomputable def bocksteinOnCyclesHom {C : ℕ → Type u} [∀ n, AddCommGroup (C n)]
    [∀ n, Module.IsTorsionFree ℤ (C n)]
    (M : AbelianMooreComplex C) (hM : IsMooreChainComplex M) (m : ℕ) [NeZero m] (k : ℕ) :
    mooreCycles (modMooreComplex M m) (k + 1) →+ nsmulTorsion (MooreHomology M k) m where
  toFun := bocksteinOnCyclesFun M hM m k
  map_zero' := by
    apply Subtype.ext
    have h0 := bocksteinOnCyclesFun_spec M hM m k 0 0 (map_zero _) 0 (by
      change m • (0 : C k) = M.d k 0
      rw [smul_zero, map_zero])
    rw [h0, map_zero]
    rfl
  map_add' ζ₁ ζ₂ := by
    obtain ⟨x₁, hx₁⟩ := modQuotientMk_surjective (C (k + 1)) m ζ₁.1
    obtain ⟨x₂, hx₂⟩ := modQuotientMk_surjective (C (k + 1)) m ζ₂.1
    have hdx₁ : modQuotientMk (C k) m (M.d k x₁) = 0 := by
      have hζ₁ : (modMooreComplex M m).d k ζ₁.1 = 0 := ζ₁.2
      rw [← hx₁] at hζ₁
      exact hζ₁
    have hdx₂ : modQuotientMk (C k) m (M.d k x₂) = 0 := by
      have hζ₂ : (modMooreComplex M m).d k ζ₂.1 = 0 := ζ₂.2
      rw [← hx₂] at hζ₂
      exact hζ₂
    rcases (modQuotientMk_eq_zero_iff).mp hdx₁ with ⟨y₁, hy₁⟩
    rcases (modQuotientMk_eq_zero_iff).mp hdx₂ with ⟨y₂, hy₂⟩
    let y₁z : mooreCycles M k := ⟨y₁, exists_div_mem_mooreCycles hM m k hy₁⟩
    let y₂z : mooreCycles M k := ⟨y₂, exists_div_mem_mooreCycles hM m k hy₂⟩
    apply Subtype.ext
    have hs₁ := bocksteinOnCyclesFun_spec M hM m k ζ₁ x₁ hx₁ y₁z hy₁
    have hs₂ := bocksteinOnCyclesFun_spec M hM m k ζ₂ x₂ hx₂ y₂z hy₂
    have hs₁₂ := bocksteinOnCyclesFun_spec M hM m k (ζ₁ + ζ₂) (x₁ + x₂)
      (by
        rw [map_add, hx₁, hx₂]
        rfl) (y₁z + y₂z)
      (by
        change m • (y₁ + y₂) = M.d k (x₁ + x₂)
        rw [smul_add, hy₁, hy₂, map_add])
    change (bocksteinOnCyclesFun M hM m k (ζ₁ + ζ₂)).1 =
      (bocksteinOnCyclesFun M hM m k ζ₁).1 + (bocksteinOnCyclesFun M hM m k ζ₂).1
    rw [hs₁₂, hs₁, hs₂, map_add]

/-- Universal-coefficient Bockstein connecting homomorphism
`β_m : H_{k+1}(M, ZMod m) ->+ H_k(M)[m]` on a torsion-free abelian Moore chain complex. -/
noncomputable def bocksteinHom {C : ℕ → Type u} [∀ n, AddCommGroup (C n)]
    [∀ n, Module.IsTorsionFree ℤ (C n)]
    (M : AbelianMooreComplex C) (hM : IsMooreChainComplex M) (m : ℕ) [NeZero m] (k : ℕ) :
    ModMooreHomology M m (k + 1) →+ nsmulTorsion (MooreHomology M k) m :=
  QuotientAddGroup.lift (mooreBoundariesInCycles (modMooreComplex M m) (k + 1))
    (bocksteinOnCyclesHom M hM m k) (by
      rintro ζ ⟨qw, hqw⟩
      obtain ⟨w, rfl⟩ := modQuotientMk_surjective (C (k + 2)) m qw
      rw [AddMonoidHom.mem_ker]
      apply Subtype.ext
      have hs := bocksteinOnCyclesFun_spec M hM m k ζ (M.d (k + 1) w) hqw 0 (by
        change m • (0 : C k) = M.d k (M.d (k + 1) w)
        rw [smul_zero, isMooreChainComplex_apply hM k w])
      change (bocksteinOnCyclesFun M hM m k ζ).1 = 0
      rw [hs, map_zero])

/-- Characterization of `bocksteinHom` on any lifted chain `x ∈ C (k + 1)` and `k`-cycle `y`
satisfying `m • y = d_k x`. -/
theorem bocksteinHom_spec {C : ℕ → Type u} [∀ n, AddCommGroup (C n)]
    [∀ n, Module.IsTorsionFree ℤ (C n)]
    (M : AbelianMooreComplex C) (hM : IsMooreChainComplex M) (m : ℕ) [NeZero m] (k : ℕ)
    (ζ : mooreCycles (modMooreComplex M m) (k + 1))
    (x : C (k + 1)) (hx : modQuotientMk (C (k + 1)) m x = ζ.1)
    (y : mooreCycles M k) (hy : m • y.1 = M.d k x) :
    (bocksteinHom M hM m k (mooreHomologyMk (modMooreComplex M m) (k + 1) ζ)).1 =
      mooreHomologyMk M k y :=
  bocksteinOnCyclesFun_spec M hM m k ζ x hx y hy

/-- Surjectivity of `bocksteinHom : H_{k+1}(M, ZMod m) ->+ H_k(M)[m]`. -/
theorem bocksteinHom_surjective {C : ℕ → Type u} [∀ n, AddCommGroup (C n)]
    [∀ n, Module.IsTorsionFree ℤ (C n)]
    (M : AbelianMooreComplex C) (hM : IsMooreChainComplex M) (m : ℕ) [NeZero m] (k : ℕ) :
    Function.Surjective (bocksteinHom M hM m k) := by
  intro t
  obtain ⟨y, hy_mk⟩ := mooreHomologyMk_surjective M k t.1
  have ht0 : mooreHomologyMk M k (m • y) = 0 := by
    rw [map_nsmul, hy_mk]
    exact t.2
  rcases (mooreHomologyMk_eq_zero_iff M k (m • y)).mp ht0 with ⟨x, hx⟩
  have hζ_mem : modQuotientMk (C (k + 1)) m x ∈
      mooreCycles (modMooreComplex M m) (k + 1) := by
    rw [mem_mooreCycles_succ]
    change modQuotientMk (C k) m (M.d k x) = 0
    rw [hx]
    exact modQuotient_nsmul_eq_zero m (modQuotientMk (C k) m y.1)
  let ζ : mooreCycles (modMooreComplex M m) (k + 1) := ⟨modQuotientMk (C (k + 1)) m x, hζ_mem⟩
  refine ⟨mooreHomologyMk (modMooreComplex M m) (k + 1) ζ, ?_⟩
  apply Subtype.ext
  rw [bocksteinHom_spec M hM m k ζ x rfl y hx.symm, hy_mk]

/-- Exactness `Function.Exact (uctInclusion M m (k + 1)) (bocksteinHom M hM m k)` at the middle
term `H_{k+1}(M, ZMod m)` of the universal-coefficient Bockstein sequence. -/
theorem uct_exact {C : ℕ → Type u} [∀ n, AddCommGroup (C n)]
    [∀ n, Module.IsTorsionFree ℤ (C n)]
    (M : AbelianMooreComplex C) (hM : IsMooreChainComplex M) (m : ℕ) [NeZero m] (k : ℕ) :
    Function.Exact (uctInclusion M m (k + 1)) (bocksteinHom M hM m k) := by
  intro ξ
  constructor
  · intro hβ
    obtain ⟨ζ, rfl⟩ := mooreHomologyMk_surjective (modMooreComplex M m) (k + 1) ξ
    obtain ⟨x, hx⟩ := modQuotientMk_surjective (C (k + 1)) m ζ.1
    have hdx : modQuotientMk (C k) m (M.d k x) = 0 := by
      have hζ : (modMooreComplex M m).d k ζ.1 = 0 := ζ.2
      rw [← hx] at hζ
      exact hζ
    rcases (modQuotientMk_eq_zero_iff).mp hdx with ⟨y, hy⟩
    let yz : mooreCycles M k := ⟨y, exists_div_mem_mooreCycles hM m k hy⟩
    have hy0 : mooreHomologyMk M k yz = 0 := by
      rw [← bocksteinHom_spec M hM m k ζ x hx yz hy, hβ]
      rfl
    rcases (mooreHomologyMk_eq_zero_iff M k yz).mp hy0 with ⟨v, hv⟩
    have hz_mem : x - m • v ∈ mooreCycles M (k + 1) := by
      rw [mem_mooreCycles_succ, map_sub, map_nsmul, hv, ← hy, sub_self]
    let z : mooreCycles M (k + 1) := ⟨x - m • v, hz_mem⟩
    refine ⟨modQuotientMk (MooreHomology M (k + 1)) m (mooreHomologyMk M (k + 1) z), ?_⟩
    rw [uctInclusion_mk]
    change mooreHomologyMk (modMooreComplex M m) (k + 1)
      (mooreCyclesMap M (modMooreComplex M m) (modProjectionChainHom C m)
        (isMooreChainHom_modProjection M m) (k + 1) z) =
      mooreHomologyMk (modMooreComplex M m) (k + 1) ζ
    congr 1
    apply Subtype.ext
    change modQuotientMk (C (k + 1)) m (x - m • v) = ζ.1
    rw [map_sub, map_nsmul, modQuotient_nsmul_eq_zero, sub_zero, hx]
  · rintro ⟨q, rfl⟩
    obtain ⟨c, rfl⟩ := modQuotientMk_surjective (MooreHomology M (k + 1)) m q
    obtain ⟨z, rfl⟩ := mooreHomologyMk_surjective M (k + 1) c
    apply Subtype.ext
    rw [uctInclusion_mk]
    let ζ : mooreCycles (modMooreComplex M m) (k + 1) :=
      ⟨modQuotientMk (C (k + 1)) m z.1, by
        rw [mem_mooreCycles_succ]
        change modQuotientMk (C k) m (M.d k z.1) = 0
        have hz0 : M.d k z.1 = 0 := z.2
        rw [hz0, map_zero]⟩
    have hs := bocksteinHom_spec M hM m k ζ z.1 rfl 0 (by
      change m • (0 : C k) = M.d k z.1
      have hz0 : M.d k z.1 = 0 := z.2
      rw [smul_zero, hz0])
    change (bocksteinHom M hM m k (mooreHomologyMk (modMooreComplex M m) (k + 1) ζ)).1 = 0
    rw [hs, map_zero]

@[simp]
theorem ker_bocksteinHom_eq_range {C : ℕ → Type u} [∀ n, AddCommGroup (C n)]
    [∀ n, Module.IsTorsionFree ℤ (C n)]
    (M : AbelianMooreComplex C) (hM : IsMooreChainComplex M) (m : ℕ) [NeZero m] (k : ℕ) :
    (bocksteinHom M hM m k).ker = (uctInclusion M m (k + 1)).range :=
  SetLike.ext (uct_exact M hM m k)

/-- Naturality of `bocksteinHom` with respect to chain homomorphisms between torsion-free
abelian Moore chain complexes. -/
theorem bocksteinHom_natural {C : ℕ → Type u} {D : ℕ → Type v}
    [∀ n, AddCommGroup (C n)] [∀ n, AddCommGroup (D n)]
    [∀ n, Module.IsTorsionFree ℤ (C n)] [∀ n, Module.IsTorsionFree ℤ (D n)]
    (M : AbelianMooreComplex C) (hM : IsMooreChainComplex M)
    (N : AbelianMooreComplex D) (hN : IsMooreChainComplex N)
    (f : MooreChainHom C D) (hf : IsMooreChainHom M N f) (m : ℕ) [NeZero m] (k : ℕ) :
    (nsmulTorsionMap m (mooreHomologyMap M N f hf k)).comp (bocksteinHom M hM m k) =
      (bocksteinHom N hN m k).comp (modMooreHomologyMap M N f hf m (k + 1)) := by
  ext ξ
  obtain ⟨ζ, rfl⟩ := mooreHomologyMk_surjective (modMooreComplex M m) (k + 1) ξ
  obtain ⟨x, hx⟩ := modQuotientMk_surjective (C (k + 1)) m ζ.1
  have hdx : modQuotientMk (C k) m (M.d k x) = 0 := by
    have hζ : (modMooreComplex M m).d k ζ.1 = 0 := ζ.2
    rw [← hx] at hζ
    exact hζ
  rcases (modQuotientMk_eq_zero_iff).mp hdx with ⟨y, hy⟩
  let yz : mooreCycles M k := ⟨y, exists_div_mem_mooreCycles hM m k hy⟩
  have hsM := bocksteinHom_spec M hM m k ζ x hx yz hy
  let ζ' : mooreCycles (modMooreComplex N m) (k + 1) :=
    mooreCyclesMap (modMooreComplex M m) (modMooreComplex N m)
      (modMooreChainHom m f) (isMooreChainHom_modMoore hf m) (k + 1) ζ
  have hx' : modQuotientMk (D (k + 1)) m (f.hom (k + 1) x) = ζ'.1 := by
    change modQuotientMk (D (k + 1)) m (f.hom (k + 1) x) = modQuotientMap m (f.hom (k + 1)) ζ.1
    rw [← hx]
    rfl
  let yz' : mooreCycles N k := mooreCyclesMap M N f hf k yz
  have hy' : m • yz'.1 = N.d k (f.hom (k + 1) x) := by
    change m • f.hom k y = N.d k (f.hom (k + 1) x)
    have hcomm := DFunLike.congr_fun (hf k) x
    change N.d k (f.hom (k + 1) x) = f.hom k (M.d k x) at hcomm
    rw [hcomm, ← hy, map_nsmul]
  have hsN := bocksteinHom_spec N hN m k ζ' (f.hom (k + 1) x) hx' yz' hy'
  change mooreHomologyMap M N f hf k
    (bocksteinHom M hM m k (mooreHomologyMk (modMooreComplex M m) (k + 1) ζ)).1 =
    (bocksteinHom N hN m k (mooreHomologyMk (modMooreComplex N m) (k + 1) ζ')).1
  rw [hsM, hsN, mooreHomologyMap_mk]

/-- Free-abelian specialization of the Universal Coefficient Bockstein sequence: on any chain
complex `M` of free `ℤ`-modules, `uctInclusion` is injective, `uct_exact` holds in the middle,
and `bocksteinHom` is surjective. -/
theorem free_uct_shortExact {C : ℕ → Type u} [∀ n, AddCommGroup (C n)]
    [∀ n, Module.Free ℤ (C n)]
    (M : AbelianMooreComplex C) (hM : IsMooreChainComplex M) (m : ℕ) [NeZero m] (k : ℕ) :
    Function.Injective (uctInclusion M m (k + 1)) ∧
      Function.Exact (uctInclusion M m (k + 1)) (bocksteinHom M hM m k) ∧
      Function.Surjective (bocksteinHom M hM m k) :=
  ⟨uctInclusion_injective M hM m k, uct_exact M hM m k, bocksteinHom_surjective M hM m k⟩

/-! ### 4. Cokernel Isomorphism and Even-Degree Mod-`r^m` Reduction Control -/

/-- Canonical additive isomorphism identifying the cokernel of
`uctInclusion M m (k + 1) : H_{k+1}(M) / m ->+ H_{k+1}(M, ZMod m)` with `H_k(M)[m]`. -/
@[expose] noncomputable def uctCokernelEquivTorsion {C : ℕ → Type u} [∀ n, AddCommGroup (C n)]
    [∀ n, Module.IsTorsionFree ℤ (C n)]
    (M : AbelianMooreComplex C) (hM : IsMooreChainComplex M) (m : ℕ) [NeZero m] (k : ℕ) :
    (ModMooreHomology M m (k + 1) ⧸ (uctInclusion M m (k + 1)).range) ≃+
      nsmulTorsion (MooreHomology M k) m :=
  (QuotientAddGroup.quotientAddEquivOfEq
      (ker_bocksteinHom_eq_range M hM m k).symm).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective (bocksteinHom M hM m k)
      (bocksteinHom_surjective M hM m k))

theorem uctCokernelEquivTorsion_mk {C : ℕ → Type u} [∀ n, AddCommGroup (C n)]
    [∀ n, Module.IsTorsionFree ℤ (C n)]
    (M : AbelianMooreComplex C) (hM : IsMooreChainComplex M) (m : ℕ) [NeZero m] (k : ℕ)
    (ξ : ModMooreHomology M m (k + 1)) :
    uctCokernelEquivTorsion M hM m k
      (QuotientAddGroup.mk' (uctInclusion M m (k + 1)).range ξ) =
      bocksteinHom M hM m k ξ :=
  rfl

private theorem cokernel_nsmul_zero_of_deg_eq {C : ℕ → Type u} [∀ n, AddCommGroup (C n)]
    [∀ n, Module.IsTorsionFree ℤ (C n)]
    (M : AbelianMooreComplex C) (hM : IsMooreChainComplex M)
    (r : ℕ) [NeZero r] {k d e m : ℕ} (hd : d = k + 1)
    (hexp : HasBoundedPrimaryExponent (MooreHomology M k) r e)
    (q : ModMooreHomology M (r ^ m) d ⧸ (uctInclusion M (r ^ m) d).range) :
    (r ^ e) • q = 0 := by
  subst hd
  have hrm : NeZero (r ^ m) := ⟨pow_ne_zero m (NeZero.ne r)⟩
  apply (uctCokernelEquivTorsion M hM (r ^ m) k).injective
  rw [map_nsmul, map_zero]
  exact nsmul_zero_of_boundedExp hexp (uctCokernelEquivTorsion M hM (r ^ m) k q)

/-- When `H_{2i-3}(M)[r^∞]` is annihilated by `r ^ e` (`2 ≤ i`), the cokernel of the degree
`2i - 2` reduction map `H_{2i-2}(M) / r^m ->+ H_{2i-2}(M, ZMod (r^m))` is annihilated by `r ^ e`
for every `m : ℕ`. -/
theorem evenDegree_cokernel_nsmul {C : ℕ → Type u} [∀ n, AddCommGroup (C n)]
    [∀ n, Module.IsTorsionFree ℤ (C n)]
    (M : AbelianMooreComplex C) (hM : IsMooreChainComplex M)
    (r : ℕ) [NeZero r] {i e : ℕ} (hi : 2 ≤ i)
    (hexp : HasBoundedPrimaryExponent (MooreHomology M (2 * i - 3)) r e) (m : ℕ)
    (q : ModMooreHomology M (r ^ m) (2 * i - 2) ⧸ (uctInclusion M (r ^ m) (2 * i - 2)).range) :
    (r ^ e) • q = 0 :=
  cokernel_nsmul_zero_of_deg_eq M hM r (by omega) hexp q

/-- Elementwise form of `evenDegree_cokernel_nsmul`: for every mod-`r^m` homology class
`ξ ∈ H_{2i-2}(M, ZMod (r^m))`, `(r ^ e) • ξ` lies in the image of `uctInclusion` (and hence of
integral reduction `modReductionHom`). -/
theorem evenDegree_mem_range_nsmul {C : ℕ → Type u} [∀ n, AddCommGroup (C n)]
    [∀ n, Module.IsTorsionFree ℤ (C n)]
    (M : AbelianMooreComplex C) (hM : IsMooreChainComplex M)
    (r : ℕ) [NeZero r] {i e : ℕ} (hi : 2 ≤ i)
    (hexp : HasBoundedPrimaryExponent (MooreHomology M (2 * i - 3)) r e) (m : ℕ)
    (ξ : ModMooreHomology M (r ^ m) (2 * i - 2)) :
    (r ^ e) • ξ ∈ (uctInclusion M (r ^ m) (2 * i - 2)).range ∧
      (r ^ e) • ξ ∈ (modReductionHom M (r ^ m) (2 * i - 2)).range := by
  let q := QuotientAddGroup.mk' (uctInclusion M (r ^ m) (2 * i - 2)).range ξ
  have hq0 :
      QuotientAddGroup.mk' (uctInclusion M (r ^ m) (2 * i - 2)).range ((r ^ e) • ξ) = 0 := by
    rw [map_nsmul]
    exact evenDegree_cokernel_nsmul M hM r hi hexp m q
  have hmem : (r ^ e) • ξ ∈ (uctInclusion M (r ^ m) (2 * i - 2)).range := by
    have hk := QuotientAddGroup.ker_mk' (uctInclusion M (r ^ m) (2 * i - 2)).range
    rw [← hk]
    exact hq0
  refine ⟨hmem, ?_⟩
  rwa [← range_uctInclusion_eq]

private theorem uct_injective_of_deg_eq {C : ℕ → Type u} [∀ n, AddCommGroup (C n)]
    [∀ n, Module.IsTorsionFree ℤ (C n)]
    (M : AbelianMooreComplex C) (hM : IsMooreChainComplex M)
    (m : ℕ) [NeZero m] {k d : ℕ} (hd : d = k + 1) :
    Function.Injective (uctInclusion M m d) := by
  subst hd
  exact uctInclusion_injective M hM m k

/-- When `H_{2i-3}(M)[r^∞]` has exponent `r ^ 0 = 1` (zero `r`-primary torsion), `uctInclusion`
is bijective in degree `2i - 2` for every `m : ℕ`. -/
theorem evenDegree_uct_bijective {C : ℕ → Type u} [∀ n, AddCommGroup (C n)]
    [∀ n, Module.IsTorsionFree ℤ (C n)]
    (M : AbelianMooreComplex C) (hM : IsMooreChainComplex M)
    (r : ℕ) [NeZero r] {i : ℕ} (hi : 2 ≤ i)
    (hexp : HasBoundedPrimaryExponent (MooreHomology M (2 * i - 3)) r 0) (m : ℕ) :
    Function.Bijective (uctInclusion M (r ^ m) (2 * i - 2)) := by
  have hrm : NeZero (r ^ m) := ⟨pow_ne_zero m (NeZero.ne r)⟩
  constructor
  · exact uct_injective_of_deg_eq M hM (r ^ m) (k := 2 * i - 3) (by omega)
  · intro ξ
    have hmem := (evenDegree_mem_range_nsmul M hM r hi hexp m ξ).1
    rwa [pow_zero, one_smul] at hmem

/-! ### 5. Concrete Rank-`2` Ground Realizations and Exponent Sharpness -/

/-- Rank-`2` Moore complex on `fun _ => ℤ × ℤ` with `d_0(a, b) = (0, b)`, `d_1(a, b) = (N • a, 0)`,
and `d_{n+2} = 0`, realizing `H_2 ≅ ℤ` and pure `N`-torsion `H_1 ≅ ℤ / N ℤ`. -/
@[expose] def scaledSummandComplex (N : ℕ) : AbelianMooreComplex (fun _ : ℕ => ℤ × ℤ) where
  d
    | 0 =>
      { toFun := fun p => (0, p.2)
        map_zero' := rfl
        map_add' := fun p q => by
          ext
          · exact (add_zero 0).symm
          · rfl }
    | 1 =>
      { toFun := fun p => (N • p.1, 0)
        map_zero' := by
          ext
          · exact smul_zero N
          · rfl
        map_add' := fun p q => by
          ext
          · exact smul_add N p.1 q.1
          · exact (add_zero 0).symm }
    | _ + 2 => 0

/-- Ground chain-complex verification for `scaledSummandComplex N`. -/
theorem isMooreChain_scaledSummand (N : ℕ) :
    IsMooreChainComplex (scaledSummandComplex N) := by
  intro n
  cases n with
  | zero =>
    ext p
    · rfl
    · rfl
  | succ k =>
    cases k with
    | zero =>
      ext p
      · exact smul_zero N
      · rfl
    | succ j =>
      ext p
      · rfl
      · rfl

/-- Concrete endomorphism `2 • id` of `fun _ => ℤ × ℤ` as a `MooreChainHom`. -/
@[expose] def doubleScaledChainHom :
    MooreChainHom (fun _ : ℕ => ℤ × ℤ) (fun _ : ℕ => ℤ × ℤ) where
  hom _ := nsmulAddMonoidHom 2

/-- `doubleScaledChainHom` is a chain homomorphism on `scaledSummandComplex 3`, compatible with
`MooreChainHom.id`, `MooreChainHom.comp`, `modProjectionChainHom`, and `modMooreChainHom`. -/
theorem isMooreChainHom_doubleScaled :
    IsMooreChainHom (scaledSummandComplex 3) (scaledSummandComplex 3) doubleScaledChainHom ∧
      MooreChainHom.comp (MooreChainHom.id (fun _ : ℕ => ℤ × ℤ)) doubleScaledChainHom =
        doubleScaledChainHom ∧
      ((modMooreChainHom 3 doubleScaledChainHom).hom 0).comp
        ((modProjectionChainHom (fun _ : ℕ => ℤ × ℤ) 3).hom 0) =
        ((modProjectionChainHom (fun _ : ℕ => ℤ × ℤ) 3).hom 0).comp
          (doubleScaledChainHom.hom 0) := by
  refine ⟨?_, ?_, ?_⟩
  · intro n
    cases n with
    | zero =>
      ext p
      · rfl
      · rfl
    | succ k =>
      cases k with
      | zero =>
        ext p
        · change 3 • (2 • p.1) = 2 • (3 • p.1)
          rw [← mul_smul, ← mul_smul, mul_comm]
        · rfl
      | succ j =>
        ext p
        · rfl
        · rfl
  · ext n p
    · rfl
    · rfl
  · ext p
    rfl

/-- Explicit integral degree-`2` generator `(0, 1)` of `H_2(scaledSummandComplex 3)` whose image
under `uctInclusion` in `H_2(scaledSummandComplex 3, ZMod 3)` is nonzero. -/
theorem scaledSummand_uct_ne_zero :
    let z2 : mooreCycles (scaledSummandComplex 3) 2 := ⟨((0 : ℤ), (1 : ℤ)), rfl⟩
    let c2 : MooreHomology (scaledSummandComplex 3) 2 :=
      mooreHomologyMk (scaledSummandComplex 3) 2 z2
    uctInclusion (scaledSummandComplex 3) 3 2
      (modQuotientMk (MooreHomology (scaledSummandComplex 3) 2) 3 c2) ≠ 0 ∧
      mooreHomologyMap (scaledSummandComplex 3) (scaledSummandComplex 3)
        doubleScaledChainHom isMooreChainHom_doubleScaled.1 2 c2 =
        mooreHomologyMk (scaledSummandComplex 3) 2
          (mooreCyclesMap (scaledSummandComplex 3) (scaledSummandComplex 3)
            doubleScaledChainHom isMooreChainHom_doubleScaled.1 2 z2) ∧
      modMooreHomologyMap (scaledSummandComplex 3) (scaledSummandComplex 3)
        doubleScaledChainHom isMooreChainHom_doubleScaled.1 3 2
          (modReductionHom (scaledSummandComplex 3) 3 2 c2) ≠ 0 := by
  intro z2 c2
  have huct_ne : uctInclusion (scaledSummandComplex 3) 3 2
      (modQuotientMk (MooreHomology (scaledSummandComplex 3) 2) 3 c2) ≠ 0 := by
    intro h0
    rw [uctInclusion_mk] at h0
    change mooreHomologyMk (modMooreComplex (scaledSummandComplex 3) 3) 2
      ⟨modQuotientMk (ℤ × ℤ) 3 (0, 1), _⟩ = 0 at h0
    rcases (mooreHomologyMk_eq_zero_iff _ 2 _).mp h0 with ⟨qw, hqw⟩
    obtain ⟨w, rfl⟩ := modQuotientMk_surjective (ℤ × ℤ) 3 qw
    change modQuotientMk (ℤ × ℤ) 3 0 = modQuotientMk (ℤ × ℤ) 3 (0, 1) at hqw
    rw [map_zero] at hqw
    rcases (modQuotientMk_eq_zero_iff).mp hqw.symm with ⟨⟨u, v⟩, huv⟩
    have hv : (3 : ℤ) * v = 1 := by
      have h2 : (3 : ℕ) • v = 1 := congrArg Prod.snd huv
      simpa [nsmul_eq_mul] using h2
    omega
  refine ⟨huct_ne, rfl, ?_⟩
  intro hmod0
  change mooreHomologyMk (modMooreComplex (scaledSummandComplex 3) 3) 2
    ⟨modQuotientMap 3 (nsmulAddMonoidHom 2) (modQuotientMk (ℤ × ℤ) 3 (0, 1)), _⟩ = 0 at hmod0
  rcases (mooreHomologyMk_eq_zero_iff _ 2 _).mp hmod0 with ⟨qw, hqw⟩
  obtain ⟨w, rfl⟩ := modQuotientMk_surjective (ℤ × ℤ) 3 qw
  change modQuotientMk (ℤ × ℤ) 3 0 = modQuotientMk (ℤ × ℤ) 3 (0, 2) at hqw
  rw [map_zero] at hqw
  rcases (modQuotientMk_eq_zero_iff).mp hqw.symm with ⟨⟨u, v⟩, huv⟩
  have hv : (3 : ℤ) * v = 2 := by
    have h2 : (3 : ℕ) • v = 2 := congrArg Prod.snd huv
    simpa [nsmul_eq_mul] using h2
  omega

/-- Standalone closed ground producer establishing `HasBoundedPrimaryExponent` on
`H_1(scaledSummandComplex 3)` with exponent `3^1`. -/
theorem scaledSummand_hasBoundedExp :
    HasBoundedPrimaryExponent (MooreHomology (scaledSummandComplex 3) 1) 3 1 := by
  intro c _hc
  obtain ⟨z, rfl⟩ := mooreHomologyMk_surjective (scaledSummandComplex 3) 1 c
  rw [pow_one, ← map_nsmul, mooreHomologyMk_eq_zero_iff]
  refine ⟨(z.1.1, 0), ?_⟩
  have hz2 : z.1.2 = 0 := congrArg Prod.snd z.2
  ext
  · rfl
  · change (0 : ℤ) = (3 : ℕ) • z.1.2
    rw [hz2, smul_zero]

/-- The degree-`1` homology `H_1(scaledSummandComplex 3)` has bounded `3`-primary exponent `3^1`
and contains a nonzero `3`-torsion class `[(1, 0)]`. -/
theorem scaledSummand_degOne_exp :
    HasBoundedPrimaryExponent (MooreHomology (scaledSummandComplex 3) 1) 3 1 ∧
      ∃ t : nsmulTorsion (MooreHomology (scaledSummandComplex 3) 1) 3,
        t ≠ 0 ∧ nsmulTorsionMap 3 (AddMonoidHom.id _) t = t := by
  refine ⟨scaledSummand_hasBoundedExp, ?_⟩
  · let z1 : mooreCycles (scaledSummandComplex 3) 1 := ⟨((1 : ℤ), (0 : ℤ)), rfl⟩
    let c1 : MooreHomology (scaledSummandComplex 3) 1 :=
      mooreHomologyMk (scaledSummandComplex 3) 1 z1
    have hc1_tor : c1 ∈ nsmulTorsion (MooreHomology (scaledSummandComplex 3) 1) 3 := by
      rw [mem_nsmulTorsion, ← map_nsmul, mooreHomologyMk_eq_zero_iff]
      exact ⟨(1, 0), rfl⟩
    refine ⟨⟨c1, hc1_tor⟩, ?_, ?_⟩
    · intro h0
      have hc1_zero : c1 = 0 := congrArg Subtype.val h0
      rcases (mooreHomologyMk_eq_zero_iff _ 1 _).mp hc1_zero with ⟨⟨a, b⟩, hab⟩
      have ha : (3 : ℤ) * a = 1 := by
        have h1 : (3 : ℕ) • a = 1 := congrArg Prod.fst hab
        simpa [nsmul_eq_mul] using h1
      omega
    · rw [nsmulTorsionMap_id]
      rfl

/-- Explicit mod-`3` Bockstein class `[(1, 0) mod 3] ∈ H_2(scaledSummandComplex 3, ZMod 3)` with
nonzero Bockstein image in `H_1(scaledSummandComplex 3)[3]`. -/
theorem scaledSummand_bockstein_ne :
    ∃ ξ : ModMooreHomology (scaledSummandComplex 3) 3 2,
      bocksteinHom (scaledSummandComplex 3) (isMooreChain_scaledSummand 3) 3 1 ξ ≠ 0 ∧
      uctCokernelEquivTorsion (scaledSummandComplex 3)
        (isMooreChain_scaledSummand 3) 3 1
        (QuotientAddGroup.mk' (uctInclusion (scaledSummandComplex 3) 3 2).range ξ) ≠ 0 := by
  have hζ_mem : modQuotientMk (ℤ × ℤ) 3 (1, 0) ∈
      mooreCycles (modMooreComplex (scaledSummandComplex 3) 3) 2 := by
    rw [mem_mooreCycles_succ]
    change modQuotientMk (ℤ × ℤ) 3 ((3 : ℕ) • ((1 : ℤ), (0 : ℤ))) = 0
    exact modQuotient_nsmul_eq_zero 3 (modQuotientMk (ℤ × ℤ) 3 (1, 0))
  let ζ : mooreCycles (modMooreComplex (scaledSummandComplex 3) 3) 2 :=
    ⟨modQuotientMk (ℤ × ℤ) 3 (1, 0), hζ_mem⟩
  let ξ : ModMooreHomology (scaledSummandComplex 3) 3 2 :=
    mooreHomologyMk (modMooreComplex (scaledSummandComplex 3) 3) 2 ζ
  have hβ_ne :
      bocksteinHom (scaledSummandComplex 3) (isMooreChain_scaledSummand 3) 3 1 ξ ≠ 0 := by
    intro h0
    let y1 : mooreCycles (scaledSummandComplex 3) 1 := ⟨((1 : ℤ), (0 : ℤ)), rfl⟩
    have hspec := bocksteinHom_spec (scaledSummandComplex 3)
      (isMooreChain_scaledSummand 3) 3 1 ζ (1, 0) rfl y1 rfl
    have hy1_zero : mooreHomologyMk (scaledSummandComplex 3) 1 y1 = 0 := by
      rw [← hspec, h0]
      rfl
    rcases (mooreHomologyMk_eq_zero_iff _ 1 _).mp hy1_zero with ⟨⟨a, b⟩, hab⟩
    have ha : (3 : ℤ) * a = 1 := by
      have h1 : (3 : ℕ) • a = 1 := congrArg Prod.fst hab
      simpa [nsmul_eq_mul] using h1
    omega
  refine ⟨ξ, hβ_ne, ?_⟩
  rwa [uctCokernelEquivTorsion_mk]

/-- Sharpness of the odd-degree primary exponent bound: on `scaledSummandComplex 3` (`i = 2`,
`2i - 2 = 2`, `2i - 3 = 1`), `uctInclusion` is not surjective (`e = 0` fails), while `3^1`
annihilates every cokernel element. -/
theorem scaledSummand_not_mem_uct :
    (∃ ξ : ModMooreHomology (scaledSummandComplex 3) 3 2,
      ξ ∉ (uctInclusion (scaledSummandComplex 3) 3 2).range) ∧
      (((3 : ℤ), (0 : ℤ)) ∈ mooreBoundaries (scaledSummandComplex 3) 1 ∧
        ⟨((0 : ℤ), (0 : ℤ)), rfl⟩ ∈ mooreBoundariesInCycles (scaledSummandComplex 3) 1) ∧
      ∀ q : ModMooreHomology (scaledSummandComplex 3) 3 2 ⧸
        (uctInclusion (scaledSummandComplex 3) 3 2).range, (3 ^ 1) • q = 0 := by
  rcases scaledSummand_bockstein_ne with ⟨ξ, hβ_ne, _⟩
  refine ⟨⟨ξ, ?_⟩, ⟨⟨(1, 0), rfl⟩, ⟨(0, 0), rfl⟩⟩, ?_⟩
  · intro hmem
    exact hβ_ne ((uct_exact (scaledSummandComplex 3)
      (isMooreChain_scaledSummand 3) 3 1 ξ).mpr hmem)
  · intro q
    exact evenDegree_cokernel_nsmul (scaledSummandComplex 3)
      (isMooreChain_scaledSummand 3) 3 (i := 2) (e := 1) (by omega)
      scaledSummand_degOne_exp.1 1 q

end PaperLib.NumberTheory.Iwasawa.KaroubiEtaleChern.ModMooreHomotopy
