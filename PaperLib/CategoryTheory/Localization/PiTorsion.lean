/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.CategoryTheory.Abelian.SerreClass.MorphismProperty
public import TauCeti.AlgebraicTopology.SerreClass.PowerTorsion

/-!
# Bounded $\pi$-Torsion Serre Classes and $\pi$-Quasi-Isomorphisms

This module develops bounded $\pi$-torsion morphisms and objects in universe-polymorphic
$R$-linear categories over a commutative ring $R$, proves that bounded $\pi$-torsion objects form a
Serre class (`CategoryTheory.ObjectProperty.IsSerreClass`) in $R$-linear abelian categories,
bridges categorical $\pi$-torsion with Mathlib's `Submodule.torsion'` and `Module.IsTorsionBy` and
TauCeti's `AddCommGrpCat.isKilledBySomePower`, establishes the multiplicative structure and sharp
kernel–cokernel characterization of $\pi$-quasi-isomorphisms
(`PaperLib.CategoryTheory.Localization.isPiQuasiIso_iff_isoModSerre`), and provides concrete
`[Nontrivial]` separation examples over $\mathbb{Z}$ and $\mathbb{Z}/4\mathbb{Z}$.

All results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main definitions

* `PaperLib.CategoryTheory.Localization.IsPiTorsionHom`,
  `PaperLib.CategoryTheory.Localization.IsPiTorsionObj`,
  `PaperLib.CategoryTheory.Localization.piTorsionObj`: bounded $\pi$-torsion morphisms and objects
  in an $R$-linear preadditive category and their `ObjectProperty`.
* `PaperLib.CategoryTheory.Localization.IsPiQuasiIso`,
  `PaperLib.CategoryTheory.Localization.piQuasiIso`: $\pi$-quasi-isomorphisms (morphisms admitting a
  two-sided $\pi^n$-quasi-inverse) and their `MorphismProperty`.

## Main results

* `PaperLib.CategoryTheory.Localization.comp_self_eq_zero_of_isLimit_kernelFork`: vanishing
  $h \circ h = 0$ of an endomorphism $h : B \to B$ annihilating the kernel and quotient of a kernel
  fork.
* `PaperLib.CategoryTheory.Localization.isPiTorsionObj_middle_iff`,
  `PaperLib.CategoryTheory.Localization.instIsSerreClassPiTorsionObj`: closure of bounded
  $\pi$-torsion objects under subobjects, quotients, and extensions, and the `IsSerreClass`
  instance in any $R$-linear abelian category.
* `PaperLib.CategoryTheory.Localization.isPiTorsionHom_moduleCat_iff`,
  `PaperLib.CategoryTheory.Localization.isPiTorsionObj_moduleCat_iff`,
  `PaperLib.CategoryTheory.Localization.isPiTorsionObj_addCommGrpCat_iff`,
  `PaperLib.CategoryTheory.Localization.isPiTorsionObj_addCommGrpCat_int_iff`,
  `PaperLib.CategoryTheory.Localization.isPiTorsionObj_addCommGrpCat_natAbs_iff`: bridges to
  `Submodule.torsion'`, `Module.IsTorsionBy`, and `AddCommGrpCat.isKilledBySomePower`.
* `PaperLib.CategoryTheory.Localization.instIsMultiplicativePiQuasiIso`,
  `PaperLib.CategoryTheory.Localization.isPiQuasiIso_iff_isoModSerre`,
  `PaperLib.CategoryTheory.Localization.piQuasiIso_eq_isoModSerre`: multiplicative closure of
  $\pi$-quasi-isomorphisms and equivalence with `(piTorsionObj π C).isoModSerre` in $R$-linear
  abelian categories.
* `PaperLib.CategoryTheory.Localization.isPiTorsionObj_moduleCat_int_zmod4`,
  `PaperLib.CategoryTheory.Localization.not_isPiTorsionObj_moduleCat_int`,
  `PaperLib.CategoryTheory.Localization.isPiQuasiIso_two_smul_id_moduleCat_int`,
  `PaperLib.CategoryTheory.Localization.not_isIso_two_smul_id_moduleCat_int`,
  `PaperLib.CategoryTheory.Localization.not_isPiQuasiIso_zero_moduleCat_int`,
  `PaperLib.CategoryTheory.Localization.isPiTorsionObj_moduleCat_zmod4`,
  `PaperLib.CategoryTheory.Localization.not_isPiTorsionObj_zmod4_one`: concrete separation
  examples over $\mathbb{Z}$ and $\mathbb{Z}/4\mathbb{Z}$.

## References

* [J.-P. Serre, *Groupes d'homotopie et classes de groupes abéliens*][serre1958] (1953),
  *Ann. of Math. (2)* **58**, 258–294, doi:10.2307/1969789, MR59548.
* [B. Stenström, *Rings of quotients*][stenstrom1975] (1975), Die Grundlehren der mathematischen
  Wissenschaften **217**, Springer-Verlag, New York–Heidelberg, Ch. VI & Ch. IX–X, MR389953.
* C. A. Weibel, *An Introduction to Homological Algebra* (1994), Cambridge Studies in Advanced
  Mathematics **38**, Cambridge University Press, Ch. 1 & Ch. 10 (§10.3),
  doi:10.1017/CBO9781139644136, ISBN 0-521-43500-5, MR1269324.
* [M. Kashiwara and P. Schapira, *Categories and Sheaves*][Kashiwara2006] (2006), Springer Berlin
  Heidelberg, Ch. 7 & Ch. 8, doi:10.1007/3-540-27950-4.

## Tags

category theory, localization, Serre class, pi-torsion, pi-quasi-isomorphism, abelian category
-/

public section

universe w v u

open CategoryTheory

namespace PaperLib.CategoryTheory.Localization

section KernelForkEndomorphism

open Limits

/-- In a preadditive category $\mathcal{C}$, if $0 \to A \xrightarrow{f} B \xrightarrow{g} D$ has
$f$ as a categorical kernel of $g$, and an endomorphism $h : B \to B$ satisfies $g \circ h = 0$ and
$h \circ f = 0$, then $h \circ h = 0$. -/
theorem comp_self_eq_zero_of_isLimit_kernelFork {C : Type u} [Category.{v} C] [Preadditive C]
    {A B D : C} {f : A ⟶ B} {g : B ⟶ D} {w : f ≫ g = 0}
    (hf : IsLimit (KernelFork.ofι f w))
    (h : B ⟶ B) (hg : h ≫ g = 0) (hfh : f ≫ h = 0) :
    h ≫ h = 0 := by
  let l : B ⟶ A := hf.lift (KernelFork.ofι h hg)
  have hl : l ≫ f = h := hf.fac (KernelFork.ofι h hg) WalkingParallelPair.zero
  nth_rw 1 [← hl]
  rw [Category.assoc, hfh, Limits.comp_zero]

end KernelForkEndomorphism

section PiTorsionPreadditive

open Limits

variable {R : Type w} [CommRing R]

/-- Let $R$ be a commutative ring and $\pi \in R$. A morphism $f : A \to B$ in an $R$-linear
category $\mathcal{C}$ is $\pi$-torsion if $\pi^n f = 0$ for some $n \in \mathbb{N}$. -/
def IsPiTorsionHom (π : R) {C : Type u} [Category.{v} C] [Preadditive C] [Linear R C]
    {A B : C} (f : A ⟶ B) : Prop :=
  ∃ n : ℕ, (π ^ n) • f = 0

/-- Definitional equality for `PaperLib.CategoryTheory.Localization.IsPiTorsionHom`. -/
theorem isPiTorsionHom_def (π : R) {C : Type u} [Category.{v} C] [Preadditive C] [Linear R C]
    {A B : C} (f : A ⟶ B) :
    IsPiTorsionHom π f = ∃ n : ℕ, (π ^ n) • f = 0 := by
  rfl

/-- Equivalence characterization of `PaperLib.CategoryTheory.Localization.IsPiTorsionHom`: a
morphism $f$ is $\pi$-torsion if and only if $\pi^n f = 0$ for some $n \in \mathbb{N}$. -/
@[grind =]
theorem isPiTorsionHom_iff (π : R) {C : Type u} [Category.{v} C] [Preadditive C] [Linear R C]
    {A B : C} (f : A ⟶ B) :
    IsPiTorsionHom π f ↔ ∃ n : ℕ, (π ^ n) • f = 0 := by
  exact Iff.rfl

/-- The zero morphism $0 : A \to B$ in an $R$-linear category is $\pi$-torsion. -/
theorem isPiTorsionHom_zero (π : R) {C : Type u} [Category.{v} C] [Preadditive C] [Linear R C]
    (A B : C) : IsPiTorsionHom π (0 : A ⟶ B) := by
  exact ⟨0, by simp⟩

/-- Let $R$ be a commutative ring and $\pi \in R$. An object $A$ in an $R$-linear category
$\mathcal{C}$ is $\pi$-torsion (belongs to $\mathcal{C}_{\pi\text{-tors}}$) if
$\pi^n \mathrm{id}_A = 0$ for some $n \in \mathbb{N}$. -/
def IsPiTorsionObj (π : R) {C : Type u} [Category.{v} C] [Preadditive C] [Linear R C]
    (A : C) : Prop :=
  IsPiTorsionHom π (𝟙 A)

/-- Definitional equality for `PaperLib.CategoryTheory.Localization.IsPiTorsionObj`. -/
theorem isPiTorsionObj_def (π : R) {C : Type u} [Category.{v} C] [Preadditive C] [Linear R C]
    (A : C) :
    IsPiTorsionObj π A = IsPiTorsionHom π (𝟙 A) := by
  rfl

/-- Characterization of `PaperLib.CategoryTheory.Localization.IsPiTorsionObj` in terms of
`PaperLib.CategoryTheory.Localization.IsPiTorsionHom` on the identity morphism. -/
theorem isPiTorsionObj_iff_isPiTorsionHom_id (π : R) {C : Type u} [Category.{v} C]
    [Preadditive C] [Linear R C] (A : C) :
    IsPiTorsionObj π A ↔ IsPiTorsionHom π (𝟙 A) := by
  exact Iff.rfl

/-- Equivalence characterization of `PaperLib.CategoryTheory.Localization.IsPiTorsionObj`: an
object $A$ is $\pi$-torsion if and only if $\pi^n \mathrm{id}_A = 0$ for some
$n \in \mathbb{N}$. -/
@[grind =]
theorem isPiTorsionObj_iff (π : R) {C : Type u} [Category.{v} C] [Preadditive C] [Linear R C]
    (A : C) :
    IsPiTorsionObj π A ↔ ∃ n : ℕ, (π ^ n) • (𝟙 A : A ⟶ A) = 0 := by
  exact Iff.rfl

/-- Let $R$ be a commutative ring, $\pi \in R$, and $f : A \to B$ a morphism in an $R$-linear
category. If $\pi^m f = 0$ and $m \le n$, then $\pi^n f = 0$. -/
theorem pow_smul_hom_eq_zero_of_le {π : R} {C : Type u} [Category.{v} C] [Preadditive C]
    [Linear R C] {A B : C} {f : A ⟶ B} {m n : ℕ} (hmn : m ≤ n) (hm : (π ^ m) • f = 0) :
    (π ^ n) • f = 0 := by
  rw [← Nat.sub_add_cancel hmn, pow_add, mul_smul, hm, smul_zero]

/-- Post-composing a $\pi$-torsion morphism $f : A \to B$ with any morphism $g : B \to D$ in an
$R$-linear category yields a $\pi$-torsion morphism $g \circ f$. -/
theorem IsPiTorsionHom.comp_right {π : R} {C : Type u} [Category.{v} C] [Preadditive C]
    [Linear R C] {A B D : C} {f : A ⟶ B} (hf : IsPiTorsionHom π f) (g : B ⟶ D) :
    IsPiTorsionHom π (f ≫ g) := by
  rcases hf with ⟨n, hn⟩
  exact ⟨n, by rw [← Linear.smul_comp, hn, Limits.zero_comp]⟩

/-- Pre-composing a $\pi$-torsion morphism $g : B \to D$ with any morphism $f : A \to B$ in an
$R$-linear category yields a $\pi$-torsion morphism $g \circ f$. -/
theorem IsPiTorsionHom.comp_left {π : R} {C : Type u} [Category.{v} C] [Preadditive C]
    [Linear R C] {A B D : C} (f : A ⟶ B) {g : B ⟶ D} (hg : IsPiTorsionHom π g) :
    IsPiTorsionHom π (f ≫ g) := by
  rcases hg with ⟨n, hn⟩
  exact ⟨n, by rw [← Linear.comp_smul, hn, Limits.comp_zero]⟩

/-- Closure of `PaperLib.CategoryTheory.Localization.IsPiTorsionHom` under addition. -/
theorem IsPiTorsionHom.add {π : R} {C : Type u} [Category.{v} C] [Preadditive C] [Linear R C]
    {A B : C} {f g : A ⟶ B} (hf : IsPiTorsionHom π f) (hg : IsPiTorsionHom π g) :
    IsPiTorsionHom π (f + g) := by
  rcases hf with ⟨n, hn⟩
  rcases hg with ⟨m, hm⟩
  refine ⟨n + m, ?_⟩
  rw [smul_add, pow_smul_hom_eq_zero_of_le (Nat.le_add_right n m) hn,
    pow_smul_hom_eq_zero_of_le (Nat.le_add_left m n) hm, add_zero]

/-- Closure of `PaperLib.CategoryTheory.Localization.IsPiTorsionHom` under negation. -/
theorem IsPiTorsionHom.neg {π : R} {C : Type u} [Category.{v} C] [Preadditive C] [Linear R C]
    {A B : C} {f : A ⟶ B} (hf : IsPiTorsionHom π f) :
    IsPiTorsionHom π (-f) := by
  rcases hf with ⟨n, hn⟩
  exact ⟨n, by rw [smul_neg, hn, neg_zero]⟩

/-- Closure of `PaperLib.CategoryTheory.Localization.IsPiTorsionHom` under subtraction. -/
theorem IsPiTorsionHom.sub {π : R} {C : Type u} [Category.{v} C] [Preadditive C] [Linear R C]
    {A B : C} {f g : A ⟶ B} (hf : IsPiTorsionHom π f) (hg : IsPiTorsionHom π g) :
    IsPiTorsionHom π (f - g) := by
  rw [sub_eq_add_neg]
  exact hf.add hg.neg

/-- Closure of `PaperLib.CategoryTheory.Localization.IsPiTorsionHom` under $R$-scalar
multiplication. -/
theorem IsPiTorsionHom.smul {π : R} {C : Type u} [Category.{v} C] [Preadditive C] [Linear R C]
    {A B : C} (r : R) {f : A ⟶ B} (hf : IsPiTorsionHom π f) :
    IsPiTorsionHom π (r • f) := by
  rcases hf with ⟨n, hn⟩
  exact ⟨n, by rw [← mul_smul, mul_comm, mul_smul, hn, smul_zero]⟩

/-- Any morphism $f : A \to B$ out of a $\pi$-torsion object $A$ in an $R$-linear category is
$\pi$-torsion. -/
theorem isPiTorsionHom_of_source {π : R} {C : Type u} [Category.{v} C] [Preadditive C]
    [Linear R C] {A B : C} (hA : IsPiTorsionObj π A) (f : A ⟶ B) :
    IsPiTorsionHom π f := by
  rw [← Category.id_comp f]
  exact hA.comp_right f

/-- Any morphism $f : A \to B$ into a $\pi$-torsion object $B$ in an $R$-linear category is
$\pi$-torsion. -/
theorem isPiTorsionHom_of_target {π : R} {C : Type u} [Category.{v} C] [Preadditive C]
    [Linear R C] {A B : C} (hB : IsPiTorsionObj π B) (f : A ⟶ B) :
    IsPiTorsionHom π f := by
  rw [← Category.comp_id f]
  exact hB.comp_left f

/-- An object $A$ is $\pi$-torsion if and only if every endomorphism $f : A \to A$ is
$\pi$-torsion. -/
theorem isPiTorsionObj_iff_forall_end (π : R) {C : Type u} [Category.{v} C] [Preadditive C]
    [Linear R C] (A : C) :
    IsPiTorsionObj π A ↔ ∀ f : A ⟶ A, IsPiTorsionHom π f := by
  exact ⟨fun hA f ↦ isPiTorsionHom_of_source hA f, fun h ↦ h (𝟙 A)⟩

/-- Any zero object in an $R$-linear category is $\pi$-torsion. -/
theorem isPiTorsionObj_of_isZero (π : R) {C : Type u} [Category.{v} C] [Preadditive C]
    [Linear R C] {A : C} (hA : IsZero A) :
    IsPiTorsionObj π A := by
  exact ⟨0, hA.eq_of_src _ _⟩

/-- Subobjects of $\pi$-torsion objects are $\pi$-torsion: if $f : A \to B$ is a monomorphism and
$B$ is $\pi$-torsion, then $A$ is $\pi$-torsion. -/
theorem IsPiTorsionObj.of_mono {π : R} {C : Type u} [Category.{v} C] [Preadditive C] [Linear R C]
    {A B : C} (f : A ⟶ B) [Mono f] (hB : IsPiTorsionObj π B) :
    IsPiTorsionObj π A := by
  rcases isPiTorsionHom_of_target hB f with ⟨n, hn⟩
  exact ⟨n, by rw [← cancel_mono f, Limits.zero_comp, Linear.smul_comp, Category.id_comp, hn]⟩

/-- Quotients of $\pi$-torsion objects are $\pi$-torsion: if $g : A \to B$ is an epimorphism and
$A$ is $\pi$-torsion, then $B$ is $\pi$-torsion. -/
theorem IsPiTorsionObj.of_epi {π : R} {C : Type u} [Category.{v} C] [Preadditive C] [Linear R C]
    {A B : C} (g : A ⟶ B) [Epi g] (hA : IsPiTorsionObj π A) :
    IsPiTorsionObj π B := by
  rcases isPiTorsionHom_of_source hA g with ⟨n, hn⟩
  exact ⟨n, by rw [← cancel_epi g, Limits.comp_zero, Linear.comp_smul, Category.comp_id, hn]⟩

/-- Isomorphisms preserve $\pi$-torsion objects. -/
theorem IsPiTorsionObj.of_iso {π : R} {C : Type u} [Category.{v} C] [Preadditive C] [Linear R C]
    {A B : C} (e : A ≅ B) (hA : IsPiTorsionObj π A) :
    IsPiTorsionObj π B :=
  hA.of_epi e.hom

/-- Isomorphic objects in an $R$-linear category are simultaneously $\pi$-torsion. -/
theorem isPiTorsionObj_iff_of_iso (π : R) {C : Type u} [Category.{v} C] [Preadditive C]
    [Linear R C] {A B : C} (e : A ≅ B) :
    IsPiTorsionObj π A ↔ IsPiTorsionObj π B :=
  ⟨fun hA ↦ hA.of_iso e, fun hB ↦ hB.of_iso e.symm⟩

/-- Closure of $\mathcal{C}_{\pi\text{-tors}}$ under subobjects, quotients, and extensions: for a
short exact sequence $0 \to A \xrightarrow{f} B \xrightarrow{g} D \to 0$ (where $f$ is a
monomorphic kernel of $g$ and $g$ is an epimorphism), $B$ is $\pi$-torsion if and only if both $A$
and $D$ are $\pi$-torsion. -/
theorem isPiTorsionObj_middle_iff {π : R} {C : Type u} [Category.{v} C] [Preadditive C]
    [Linear R C] {A B D : C} (f : A ⟶ B) (g : B ⟶ D) [Mono f] [Epi g] {w : f ≫ g = 0}
    (hf : IsLimit (KernelFork.ofι f w)) :
    IsPiTorsionObj π B ↔ IsPiTorsionObj π A ∧ IsPiTorsionObj π D := by
  constructor
  · exact fun hB ↦ ⟨hB.of_mono f, hB.of_epi g⟩
  · rintro ⟨hA, hD⟩
    rcases isPiTorsionHom_of_source hA f with ⟨n, hn⟩
    rcases isPiTorsionHom_of_target hD g with ⟨m, hm⟩
    let h : B ⟶ B := (π ^ (n + m)) • 𝟙 B
    have hg : h ≫ g = 0 := by
      dsimp only [h]
      rw [Linear.smul_comp, Category.id_comp]
      exact pow_smul_hom_eq_zero_of_le (Nat.le_add_left m n) hm
    have hfh : f ≫ h = 0 := by
      dsimp only [h]
      rw [Linear.comp_smul, Category.comp_id]
      exact pow_smul_hom_eq_zero_of_le (Nat.le_add_right n m) hn
    have hsq := comp_self_eq_zero_of_isLimit_kernelFork hf h hg hfh
    have hsq' : h ≫ h = (π ^ ((n + m) + (n + m))) • 𝟙 B := by
      dsimp only [h]
      rw [Linear.smul_comp, Linear.comp_smul, Category.id_comp, ← mul_smul, ← pow_add]
    exact ⟨(n + m) + (n + m), hsq'.symm.trans hsq⟩

/-- The `ObjectProperty` of bounded $\pi$-torsion objects in an $R$-linear category
$\mathcal{C}$. -/
@[expose] def piTorsionObj (π : R) (C : Type u) [Category.{v} C] [Preadditive C] [Linear R C] :
    ObjectProperty C :=
  fun A ↦ IsPiTorsionObj π A

/-- Definitional equality for `PaperLib.CategoryTheory.Localization.piTorsionObj`. -/
theorem piTorsionObj_def (π : R) (C : Type u) [Category.{v} C] [Preadditive C] [Linear R C] :
    piTorsionObj π C = fun A ↦ IsPiTorsionObj π A :=
  rfl

/-- Membership of an object $A$ in `PaperLib.CategoryTheory.Localization.piTorsionObj π C` is
equivalent to `PaperLib.CategoryTheory.Localization.IsPiTorsionObj π A`. -/
@[simp, grind =]
theorem piTorsionObj_apply_iff (π : R) {C : Type u} [Category.{v} C] [Preadditive C] [Linear R C]
    (A : C) :
    piTorsionObj π C A ↔ IsPiTorsionObj π A :=
  Iff.rfl

/-- Bridge between categorical `PaperLib.CategoryTheory.Localization.IsPiTorsionHom` in
`ModuleCat R` and membership in Mathlib's power-torsion submodule `Submodule.torsion'`. -/
theorem isPiTorsionHom_moduleCat_iff (π : R) {M N : ModuleCat.{u} R} (f : M ⟶ N) :
    IsPiTorsionHom π f ↔ f.hom ∈ Submodule.torsion' R (M →ₗ[R] N) (Submonoid.powers π) := by
  rw [isPiTorsionHom_iff, Submodule.mem_torsion'_iff]
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨⟨π ^ n, n, rfl⟩, ?_⟩
    simpa [Submonoid.smul_def, ← ModuleCat.hom_smul] using congrArg ModuleCat.Hom.hom hn
  · rintro ⟨⟨_, n, rfl⟩, hn⟩
    refine ⟨n, ModuleCat.hom_injective ?_⟩
    simpa [Submonoid.smul_def] using hn

/-- Bridge between categorical `PaperLib.CategoryTheory.Localization.IsPiTorsionObj` in
`ModuleCat R` and Mathlib's bounded power-torsion predicate `Module.IsTorsionBy`. -/
theorem isPiTorsionObj_moduleCat_iff (π : R) (M : ModuleCat.{u} R) :
    IsPiTorsionObj π M ↔ ∃ n : ℕ, Module.IsTorsionBy R M (π ^ n) := by
  rw [isPiTorsionObj_iff]
  refine exists_congr fun n ↦ ⟨fun h x ↦ ?_, fun h ↦ ?_⟩
  · simpa using LinearMap.congr_fun (congrArg ModuleCat.Hom.hom h) x
  · apply ModuleCat.hom_ext
    ext x
    simpa using @h x

/-- Bridge between categorical `PaperLib.CategoryTheory.Localization.IsPiTorsionObj` at
$d \in \mathbb{Z}$ in `AddCommGrpCat` and uniform annihilation by $d^n$ on elements. -/
theorem isPiTorsionObj_addCommGrpCat_int_iff (d : ℤ) (G : AddCommGrpCat.{u}) :
    IsPiTorsionObj d G ↔ ∃ n : ℕ, ∀ x : G, (d ^ n) • x = 0 := by
  rw [isPiTorsionObj_iff]
  refine exists_congr fun n ↦ ⟨fun h x ↦ ?_, fun h ↦ ?_⟩
  · have hx := DFunLike.congr_fun (congrArg AddCommGrpCat.Hom.hom h) x
    rw [AddCommGrpCat.hom_zsmul, AddCommGrpCat.hom_id, AddCommGrpCat.hom_zero] at hx
    simpa using hx
  · apply AddCommGrpCat.hom_ext
    rw [AddCommGrpCat.hom_zsmul, AddCommGrpCat.hom_id, AddCommGrpCat.hom_zero]
    ext x
    simpa using h x

/-- Bridge between categorical `PaperLib.CategoryTheory.Localization.IsPiTorsionObj` at
$(d : \mathbb{Z})$ in `AddCommGrpCat` and `AddCommGrpCat.isKilledBySomePower`. -/
theorem isPiTorsionObj_addCommGrpCat_iff (d : ℕ) (G : AddCommGrpCat.{u}) :
    IsPiTorsionObj (d : ℤ) G ↔ AddCommGrpCat.isKilledBySomePower d G := by
  rw [isPiTorsionObj_addCommGrpCat_int_iff, AddCommGrpCat.prop_isKilledBySomePower_iff]

/-- Bridge between categorical `PaperLib.CategoryTheory.Localization.IsPiTorsionObj` at an
arbitrary integer $d \in \mathbb{Z}$ in `AddCommGrpCat` and
`AddCommGrpCat.isKilledBySomePower d.natAbs`. -/
theorem isPiTorsionObj_addCommGrpCat_natAbs_iff (d : ℤ) (G : AddCommGrpCat.{u}) :
    IsPiTorsionObj d G ↔ AddCommGrpCat.isKilledBySomePower d.natAbs G := by
  rw [← isPiTorsionObj_addCommGrpCat_iff d.natAbs G]
  rcases Int.natAbs_eq d with hd | hd
  · nth_rw 1 [hd]
  · nth_rw 1 [hd]
    rw [isPiTorsionObj_iff, isPiTorsionObj_iff]
    refine exists_congr fun n ↦ ?_
    rw [neg_pow, mul_smul]
    constructor
    · intro h
      have h2 := congrArg (fun φ : G ⟶ G ↦ ((-1 : ℤ) ^ n) • φ) h
      simpa only [← mul_smul, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_smul,
        smul_zero] using h2
    · intro h
      rw [h, smul_zero]

end PiTorsionPreadditive

section PiTorsionSerreClass

open Limits ZeroObject

variable {R : Type w} [CommRing R]

/-- In an $R$-linear abelian category $\mathcal{C}$, the bounded $\pi$-torsion objects
`PaperLib.CategoryTheory.Localization.piTorsionObj` form a Serre class
(`CategoryTheory.ObjectProperty.IsSerreClass`). -/
instance instIsSerreClassPiTorsionObj (π : R) (C : Type u) [Category.{v} C] [Abelian C]
    [Linear R C] : (piTorsionObj π C).IsSerreClass where
  exists_zero := ⟨0, isZero_zero C, isPiTorsionObj_of_isZero π (isZero_zero C)⟩
  prop_of_mono {X Y} f _ hY := hY.of_mono f
  prop_of_epi {X Y} f _ hX := hX.of_epi f
  prop_X₂_of_shortExact {S} hS h₁ h₃ := by
    have := hS.mono_f
    have := hS.epi_g
    exact (isPiTorsionObj_middle_iff S.f S.g hS.fIsKernel).mpr ⟨h₁, h₃⟩

end PiTorsionSerreClass

section PiQuasiIsoPreadditive

variable {R : Type w} [CommRing R]

/-- Let $R$ be a commutative ring and $\pi \in R$. A morphism $s : A \to B$ in an $R$-linear
category is a $\pi$-quasi-isomorphism if there exist $n \in \mathbb{N}$ and $\theta : B \to A$
such that $\theta \circ s = \pi^n \mathrm{id}_A$ and $s \circ \theta = \pi^n \mathrm{id}_B$. -/
def IsPiQuasiIso (π : R) {C : Type u} [Category.{v} C] [Preadditive C] [Linear R C]
    {A B : C} (s : A ⟶ B) : Prop :=
  ∃ (n : ℕ) (θ : B ⟶ A), s ≫ θ = (π ^ n) • 𝟙 A ∧ θ ≫ s = (π ^ n) • 𝟙 B

/-- Definitional equality for `PaperLib.CategoryTheory.Localization.IsPiQuasiIso`. -/
theorem isPiQuasiIso_def (π : R) {C : Type u} [Category.{v} C] [Preadditive C] [Linear R C]
    {A B : C} (s : A ⟶ B) :
    IsPiQuasiIso π s =
      ∃ (n : ℕ) (θ : B ⟶ A), s ≫ θ = (π ^ n) • 𝟙 A ∧ θ ≫ s = (π ^ n) • 𝟙 B := by
  rfl

/-- Equivalence characterization of `PaperLib.CategoryTheory.Localization.IsPiQuasiIso`:
$s : A \to B$ is a $\pi$-quasi-isomorphism if and only if it admits a two-sided
$\pi^n$-quasi-inverse for some $n \in \mathbb{N}$. -/
@[grind =]
theorem isPiQuasiIso_iff (π : R) {C : Type u} [Category.{v} C] [Preadditive C] [Linear R C]
    {A B : C} (s : A ⟶ B) :
    IsPiQuasiIso π s ↔
      ∃ (n : ℕ) (θ : B ⟶ A), s ≫ θ = (π ^ n) • 𝟙 A ∧ θ ≫ s = (π ^ n) • 𝟙 B := by
  exact Iff.rfl

/-- The identity morphism on any object $A$ is a $\pi$-quasi-isomorphism. -/
theorem IsPiQuasiIso.id (π : R) {C : Type u} [Category.{v} C] [Preadditive C] [Linear R C]
    (A : C) : IsPiQuasiIso π (𝟙 A) := by
  exact ⟨0, 𝟙 A, by simp, by simp⟩

/-- Every isomorphism in an $R$-linear category is a $\pi$-quasi-isomorphism. -/
theorem IsPiQuasiIso.of_isIso (π : R) {C : Type u} [Category.{v} C] [Preadditive C] [Linear R C]
    {A B : C} (s : A ⟶ B) [IsIso s] : IsPiQuasiIso π s := by
  exact ⟨0, inv s, by simp, by simp⟩

/-- Closure of `PaperLib.CategoryTheory.Localization.IsPiQuasiIso` under composition. -/
theorem IsPiQuasiIso.comp {π : R} {C : Type u} [Category.{v} C] [Preadditive C] [Linear R C]
    {A B D : C} {s₁ : A ⟶ B} {s₂ : B ⟶ D}
    (h₁ : IsPiQuasiIso π s₁) (h₂ : IsPiQuasiIso π s₂) :
    IsPiQuasiIso π (s₁ ≫ s₂) := by
  rcases h₁ with ⟨n₁, θ₁, hsθ₁, hθs₁⟩
  rcases h₂ with ⟨n₂, θ₂, hsθ₂, hθs₂⟩
  refine ⟨n₁ + n₂, θ₂ ≫ θ₁, ?_, ?_⟩
  · calc
      (s₁ ≫ s₂) ≫ θ₂ ≫ θ₁ = s₁ ≫ (s₂ ≫ θ₂) ≫ θ₁ := by simp only [Category.assoc]
      _ = (π ^ n₂) • (s₁ ≫ θ₁) := by
        rw [hsθ₂, Linear.smul_comp, Category.id_comp, Linear.comp_smul]
      _ = (π ^ (n₁ + n₂)) • 𝟙 A := by rw [hsθ₁, ← mul_smul, ← pow_add, add_comm n₂ n₁]
  · calc
      (θ₂ ≫ θ₁) ≫ s₁ ≫ s₂ = θ₂ ≫ (θ₁ ≫ s₁) ≫ s₂ := by simp only [Category.assoc]
      _ = (π ^ n₁) • (θ₂ ≫ s₂) := by
        rw [hθs₁, Linear.smul_comp, Category.id_comp, Linear.comp_smul]
      _ = (π ^ (n₁ + n₂)) • 𝟙 D := by rw [hθs₂, ← mul_smul, ← pow_add]

/-- Multiplication by $\pi^n$ on any object $A$ is a $\pi$-quasi-isomorphism. -/
theorem isPiQuasiIso_pow_smul_id (π : R) {C : Type u} [Category.{v} C] [Preadditive C]
    [Linear R C] (n : ℕ) (A : C) :
    IsPiQuasiIso π ((π ^ n) • (𝟙 A : A ⟶ A)) := by
  exact ⟨n, 𝟙 A, Category.comp_id _, Category.id_comp _⟩

/-- The `MorphismProperty` of $\pi$-quasi-isomorphisms in an $R$-linear category $\mathcal{C}$. -/
@[expose] def piQuasiIso (π : R) (C : Type u) [Category.{v} C] [Preadditive C] [Linear R C] :
    MorphismProperty C :=
  fun _ _ s ↦ IsPiQuasiIso π s

/-- Definitional equality for `PaperLib.CategoryTheory.Localization.piQuasiIso`. -/
theorem piQuasiIso_def (π : R) (C : Type u) [Category.{v} C] [Preadditive C] [Linear R C] :
    piQuasiIso π C = fun _ _ s ↦ IsPiQuasiIso π s :=
  rfl

/-- Membership of a morphism $s$ in `PaperLib.CategoryTheory.Localization.piQuasiIso π C` is
equivalent to `PaperLib.CategoryTheory.Localization.IsPiQuasiIso π s`. -/
@[simp, grind =]
theorem piQuasiIso_iff (π : R) {C : Type u} [Category.{v} C] [Preadditive C] [Linear R C]
    {A B : C} (s : A ⟶ B) :
    piQuasiIso π C s ↔ IsPiQuasiIso π s :=
  Iff.rfl

/-- `PaperLib.CategoryTheory.Localization.piQuasiIso` contains identities and is closed under
composition. -/
instance instIsMultiplicativePiQuasiIso (π : R) (C : Type u) [Category.{v} C] [Preadditive C]
    [Linear R C] : (piQuasiIso π C).IsMultiplicative where
  id_mem A := IsPiQuasiIso.id π A
  comp_mem _ _ hf hg := hf.comp hg

end PiQuasiIsoPreadditive

section PiQuasiIsoAbelian

open Limits

variable {R : Type w} [CommRing R]

/-- If a morphism $s : A \to B$ in an $R$-linear abelian category $\mathcal{C}$ is a
$\pi$-quasi-isomorphism, then its kernel $\ker(s)$ is a $\pi$-torsion object. -/
theorem isPiTorsionObj_kernel_of_isPiQuasiIso {π : R} {C : Type u} [Category.{v} C] [Abelian C]
    [Linear R C] {A B : C} {s : A ⟶ B} (hs : IsPiQuasiIso π s) :
    IsPiTorsionObj π (kernel s) := by
  rcases hs with ⟨n, θ, hsθ, _⟩
  refine ⟨n, ?_⟩
  rw [← cancel_mono (kernel.ι s), zero_comp, Linear.smul_comp, Category.id_comp,
    ← Category.comp_id (kernel.ι s), ← Linear.comp_smul, ← hsθ, ← Category.assoc,
    kernel.condition, zero_comp]

/-- If a morphism $s : A \to B$ in an $R$-linear abelian category $\mathcal{C}$ is a
$\pi$-quasi-isomorphism, then its cokernel $\mathrm{coker}(s)$ is a $\pi$-torsion object. -/
theorem isPiTorsionObj_cokernel_of_isPiQuasiIso {π : R} {C : Type u} [Category.{v} C] [Abelian C]
    [Linear R C] {A B : C} {s : A ⟶ B} (hs : IsPiQuasiIso π s) :
    IsPiTorsionObj π (cokernel s) := by
  rcases hs with ⟨n, θ, _, hθs⟩
  refine ⟨n, ?_⟩
  rw [← cancel_epi (cokernel.π s), comp_zero, Linear.comp_smul, Category.comp_id,
    ← Category.id_comp (cokernel.π s), ← Linear.smul_comp, ← hθs, Category.assoc,
    cokernel.condition, comp_zero]

/-- Sharp abelian characterization of $\pi$-quasi-isomorphisms: in an $R$-linear abelian category
$\mathcal{C}$, a morphism $s : A \to B$ admits a two-sided $\pi^n$-quasi-inverse if and only if
both $\ker(s)$ and $\mathrm{coker}(s)$ belong to the Serre class `piTorsionObj π C`. -/
theorem isPiQuasiIso_iff_isoModSerre (π : R) {C : Type u} [Category.{v} C] [Abelian C]
    [Linear R C] {A B : C} (s : A ⟶ B) :
    IsPiQuasiIso π s ↔ (piTorsionObj π C).isoModSerre s := by
  rw [ObjectProperty.isoModSerre_iff, ObjectProperty.monoModSerre_iff,
    ObjectProperty.epiModSerre_iff, piTorsionObj_apply_iff, piTorsionObj_apply_iff]
  constructor
  · exact fun hs ↦
      ⟨isPiTorsionObj_kernel_of_isPiQuasiIso hs, isPiTorsionObj_cokernel_of_isPiQuasiIso hs⟩
  · rintro ⟨⟨n, hn⟩, ⟨m, hm⟩⟩
    -- Step 1: Descend `π^n • 𝟙 A` through `Abelian.coimage s`.
    have hker : kernel.ι s ≫ ((π ^ n) • 𝟙 A) = 0 := by
      rw [Linear.comp_smul, Category.comp_id, ← Category.id_comp (kernel.ι s),
        ← Linear.smul_comp, hn, zero_comp]
    let α : Abelian.coimage s ⟶ A := cokernel.desc (kernel.ι s) ((π ^ n) • 𝟙 A) hker
    have hα₁ : Abelian.coimage.π s ≫ α = (π ^ n) • 𝟙 A :=
      cokernel.π_desc (kernel.ι s) ((π ^ n) • 𝟙 A) hker
    have hα₂ : α ≫ Abelian.coimage.π s = (π ^ n) • 𝟙 (Abelian.coimage s) := by
      rw [← cancel_epi (Abelian.coimage.π s), ← Category.assoc, hα₁,
        Linear.smul_comp, Category.id_comp, Linear.comp_smul, Category.comp_id]
    -- Step 2: Lift `π^m • 𝟙 B` through `Abelian.image s`.
    have hcoker : ((π ^ m) • 𝟙 B) ≫ cokernel.π s = 0 := by
      rw [Linear.smul_comp, Category.id_comp, ← Category.comp_id (cokernel.π s),
        ← Linear.comp_smul, hm, comp_zero]
    let β : B ⟶ Abelian.image s := kernel.lift (cokernel.π s) ((π ^ m) • 𝟙 B) hcoker
    have hβ₁ : β ≫ Abelian.image.ι s = (π ^ m) • 𝟙 B :=
      kernel.lift_ι (cokernel.π s) ((π ^ m) • 𝟙 B) hcoker
    have hβ₂ : Abelian.image.ι s ≫ β = (π ^ m) • 𝟙 (Abelian.image s) := by
      rw [← cancel_mono (Abelian.image.ι s), Category.assoc, hβ₁,
        Linear.comp_smul, Category.comp_id, Linear.smul_comp, Category.id_comp]
    -- Step 3: Compose `β`, `(Abelian.coimageIsoImage s).inv`, and `α` into a two-sided inverse.
    refine ⟨n + m, β ≫ (Abelian.coimageIsoImage s).inv ≫ α, ?_, ?_⟩
    · calc
        s ≫ β ≫ (Abelian.coimageIsoImage s).inv ≫ α
          = (Abelian.coimage.π s ≫ (Abelian.coimageIsoImage s).hom ≫ Abelian.image.ι s) ≫
              β ≫ (Abelian.coimageIsoImage s).inv ≫ α := by
            rw [asIso_hom, Abelian.coimage_image_factorisation]
        _ = Abelian.coimage.π s ≫ (Abelian.coimageIsoImage s).hom ≫ (Abelian.image.ι s ≫ β) ≫
              (Abelian.coimageIsoImage s).inv ≫ α := by
            simp only [Category.assoc]
        _ = (π ^ m) • (Abelian.coimage.π s ≫
              ((Abelian.coimageIsoImage s).hom ≫ (Abelian.coimageIsoImage s).inv) ≫ α) := by
            rw [hβ₂]
            simp only [Linear.smul_comp, Linear.comp_smul, Category.id_comp, Category.assoc]
        _ = (π ^ (n + m)) • 𝟙 A := by
            rw [Iso.hom_inv_id, Category.id_comp, hα₁, ← mul_smul, ← pow_add, add_comm m n]
    · calc
        (β ≫ (Abelian.coimageIsoImage s).inv ≫ α) ≫ s
          = (β ≫ (Abelian.coimageIsoImage s).inv ≫ α) ≫
              Abelian.coimage.π s ≫ (Abelian.coimageIsoImage s).hom ≫ Abelian.image.ι s := by
            rw [asIso_hom, Abelian.coimage_image_factorisation]
        _ = β ≫ (Abelian.coimageIsoImage s).inv ≫ (α ≫ Abelian.coimage.π s) ≫
              (Abelian.coimageIsoImage s).hom ≫ Abelian.image.ι s := by
            simp only [Category.assoc]
        _ = (π ^ n) • (β ≫
              ((Abelian.coimageIsoImage s).inv ≫ (Abelian.coimageIsoImage s).hom) ≫
                Abelian.image.ι s) := by
            rw [hα₂]
            simp only [Linear.smul_comp, Linear.comp_smul, Category.id_comp, Category.assoc]
        _ = (π ^ (n + m)) • 𝟙 B := by
            rw [Iso.inv_hom_id, Category.id_comp, hβ₁, ← mul_smul, ← pow_add]

/-- Equality of morphism properties between `PaperLib.CategoryTheory.Localization.piQuasiIso`
and `(piTorsionObj π C).isoModSerre` in an $R$-linear abelian category. -/
theorem piQuasiIso_eq_isoModSerre (π : R) (C : Type u) [Category.{v} C] [Abelian C]
    [Linear R C] :
    piQuasiIso π C = (piTorsionObj π C).isoModSerre :=
  MorphismProperty.ext _ _ fun _ _ s ↦ isPiQuasiIso_iff_isoModSerre π s

end PiQuasiIsoAbelian

section SeparationExamples

/-- Positive example in `ModuleCat ℤ` at $\pi = 2$: the nontrivial $\mathbb{Z}$-module
$\mathbb{Z}/4\mathbb{Z}$ is a $2$-torsion object. -/
theorem isPiTorsionObj_moduleCat_int_zmod4 :
    IsPiTorsionObj (2 : ℤ) (ModuleCat.of ℤ (ZMod 4)) := by
  refine ⟨2, ?_⟩
  ext x
  rw [ModuleCat.hom_smul, ModuleCat.hom_id, ModuleCat.hom_zero,
    LinearMap.smul_apply, LinearMap.id_apply, LinearMap.zero_apply, zsmul_eq_mul]
  have h4 : (((2 : ℤ) ^ 2 : ℤ) : ZMod 4) = 0 := by decide
  rw [h4, zero_mul]

/-- Positive example for `PaperLib.CategoryTheory.Localization.IsPiTorsionHom` in `ModuleCat ℤ` at
$\pi = 2$: the identity morphism on $\mathbb{Z}/4\mathbb{Z}$ is $2$-torsion. -/
theorem isPiTorsionHom_moduleCat_int_zmod4 :
    IsPiTorsionHom (2 : ℤ) (𝟙 (ModuleCat.of ℤ (ZMod 4))) := by
  exact isPiTorsionObj_moduleCat_int_zmod4

/-- Negative example in `ModuleCat ℤ` at $\pi = 2$: the free module $\mathbb{Z}$ is not a
$2$-torsion object. -/
theorem not_isPiTorsionObj_moduleCat_int :
    ¬ IsPiTorsionObj (2 : ℤ) (ModuleCat.of ℤ ℤ) := by
  rintro ⟨n, hn⟩
  have h1 : (((2 : ℤ) ^ n • (𝟙 (ModuleCat.of ℤ ℤ) :
      ModuleCat.of ℤ ℤ ⟶ ModuleCat.of ℤ ℤ)).hom (1 : ℤ)) = 0 := by
    rw [hn]
    rfl
  simp only [ModuleCat.hom_smul, ModuleCat.hom_id, LinearMap.smul_apply,
    LinearMap.id_apply, smul_eq_mul, mul_one] at h1
  exact pow_ne_zero n (by decide) h1

/-- Negative example for `PaperLib.CategoryTheory.Localization.IsPiTorsionHom` in `ModuleCat ℤ` at
$\pi = 2$: the identity morphism on $\mathbb{Z}$ is not $2$-torsion. -/
theorem not_isPiTorsionHom_id_moduleCat_int :
    ¬ IsPiTorsionHom (2 : ℤ) (𝟙 (ModuleCat.of ℤ ℤ)) := by
  exact not_isPiTorsionObj_moduleCat_int

/-- Non-identity example for `PaperLib.CategoryTheory.Localization.IsPiQuasiIso` in `ModuleCat ℤ`
at $\pi = 2$: multiplication by $2$ on $\mathbb{Z}$ is a $2$-quasi-isomorphism. -/
theorem isPiQuasiIso_two_smul_id_moduleCat_int :
    IsPiQuasiIso (2 : ℤ) ((2 : ℤ) • (𝟙 (ModuleCat.of ℤ ℤ) :
      ModuleCat.of ℤ ℤ ⟶ ModuleCat.of ℤ ℤ)) := by
  exact ⟨1, 𝟙 _, by simp, by simp⟩

/-- Multiplication by $2$ on $\mathbb{Z}$ is not an isomorphism in `ModuleCat ℤ`. -/
theorem not_isIso_two_smul_id_moduleCat_int :
    ¬ IsIso ((2 : ℤ) • (𝟙 (ModuleCat.of ℤ ℤ) :
      ModuleCat.of ℤ ℤ ⟶ ModuleCat.of ℤ ℤ)) := by
  intro h
  have := h
  have hinv := IsIso.hom_inv_id
    ((2 : ℤ) • (𝟙 (ModuleCat.of ℤ ℤ) : ModuleCat.of ℤ ℤ ⟶ ModuleCat.of ℤ ℤ))
  let g : ℤ →ₗ[ℤ] ℤ :=
    (inv ((2 : ℤ) • (𝟙 (ModuleCat.of ℤ ℤ) : ModuleCat.of ℤ ℤ ⟶ ModuleCat.of ℤ ℤ))).hom
  have h1 : g (2 : ℤ) = 1 := by
    have hc := congrArg (fun φ : ModuleCat.of ℤ ℤ ⟶ ModuleCat.of ℤ ℤ ↦ φ.hom (1 : ℤ)) hinv
    simpa only [ModuleCat.hom_comp, ModuleCat.hom_smul, ModuleCat.hom_id,
      LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.id_apply, smul_eq_mul,
      mul_one] using hc
  have h2 : g (2 : ℤ) = 2 * g 1 := by
    simpa only [smul_eq_mul, mul_one] using g.map_smul (2 : ℤ) (1 : ℤ)
  have : 2 * g 1 = 1 := h2.symm.trans h1
  omega

/-- Negative example for `PaperLib.CategoryTheory.Localization.IsPiQuasiIso` in `ModuleCat ℤ` at
$\pi = 2$: the zero endomorphism on $\mathbb{Z}$ is not a $2$-quasi-isomorphism. -/
theorem not_isPiQuasiIso_zero_moduleCat_int :
    ¬ IsPiQuasiIso (2 : ℤ) (0 : ModuleCat.of ℤ ℤ ⟶ ModuleCat.of ℤ ℤ) := by
  rintro ⟨n, θ, hsθ, _⟩
  rw [Limits.zero_comp] at hsθ
  exact not_isPiTorsionObj_moduleCat_int ⟨n, hsθ.symm⟩

/-- Positive example of `PaperLib.CategoryTheory.Localization.IsPiTorsionObj` on a nontrivial
object in `ModuleCat (ZMod 4)` at $\pi = 2$. -/
theorem isPiTorsionObj_moduleCat_zmod4 :
    IsPiTorsionObj (2 : ZMod 4) (ModuleCat.of (ZMod 4) (ZMod 4)) := by
  refine ⟨2, ?_⟩
  have h2 : ((2 : ZMod 4) ^ 2) = 0 := by decide
  rw [h2, zero_smul]

/-- Positive example of `PaperLib.CategoryTheory.Localization.IsPiTorsionHom` on a nonzero
morphism in `ModuleCat (ZMod 4)` at $\pi = 2$. -/
theorem isPiTorsionHom_id_moduleCat_zmod4 :
    IsPiTorsionHom (2 : ZMod 4) (𝟙 (ModuleCat.of (ZMod 4) (ZMod 4))) := by
  exact isPiTorsionObj_moduleCat_zmod4

/-- Non-tautology of `PaperLib.CategoryTheory.Localization.IsPiTorsionObj`: when $\pi = 1$, any
object $A$ in an $R$-linear category with $\mathrm{id}_A \neq 0$ is not $1$-torsion. -/
theorem not_isPiTorsionObj_one_of_id_ne_zero {R : Type w} [CommRing R]
    {C : Type u} [Category.{v} C] [Preadditive C] [Linear R C]
    {A : C} (hA : (𝟙 A : A ⟶ A) ≠ 0) :
    ¬ IsPiTorsionObj (1 : R) A := by
  rintro ⟨k, hk⟩
  rw [one_pow, one_smul] at hk
  exact hA hk

/-- Concrete non-tautology example for `PaperLib.CategoryTheory.Localization.IsPiTorsionObj`: in
`ModuleCat (ZMod 4)`, the object $\mathbb{Z}/4\mathbb{Z}$ is not $1$-torsion. -/
theorem not_isPiTorsionObj_zmod4_one :
    ¬ IsPiTorsionObj (1 : ZMod 4) (ModuleCat.of (ZMod 4) (ZMod 4)) := by
  apply not_isPiTorsionObj_one_of_id_ne_zero
  intro h
  have h1 := congrArg (fun φ : ModuleCat.of (ZMod 4) (ZMod 4) ⟶
    ModuleCat.of (ZMod 4) (ZMod 4) ↦ φ.hom (1 : ZMod 4)) h
  simp only [ModuleCat.hom_id, ModuleCat.hom_zero, LinearMap.id_apply, LinearMap.zero_apply] at h1
  exact absurd h1 (by decide)

/-- Positive example of `PaperLib.CategoryTheory.Localization.IsPiQuasiIso` in
`ModuleCat (ZMod 4)` at $\pi = 2$. -/
theorem isPiQuasiIso_id_moduleCat_zmod4 :
    IsPiQuasiIso (2 : ZMod 4) (𝟙 (ModuleCat.of (ZMod 4) (ZMod 4))) := by
  exact ⟨0, 𝟙 _, by simp, by simp⟩

/-- Negative example for `PaperLib.CategoryTheory.Localization.IsPiQuasiIso`: in
`ModuleCat (ZMod 4)`, the zero endomorphism of $\mathbb{Z}/4\mathbb{Z}$ is not a
$1$-quasi-isomorphism. -/
theorem not_isPiQuasiIso_zero_zmod4_one :
    ¬ IsPiQuasiIso (1 : ZMod 4)
      (0 : ModuleCat.of (ZMod 4) (ZMod 4) ⟶ ModuleCat.of (ZMod 4) (ZMod 4)) := by
  rintro ⟨n, θ, hsθ, _⟩
  rw [Limits.zero_comp, one_pow, one_smul] at hsθ
  exact not_isPiTorsionObj_zmod4_one ⟨0, by rw [pow_zero, one_smul, ← hsθ]⟩

end SeparationExamples

end PaperLib.CategoryTheory.Localization
