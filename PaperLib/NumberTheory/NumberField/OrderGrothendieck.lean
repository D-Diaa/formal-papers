/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Algebra.RestrictScalars
public import Mathlib.Algebra.BigOperators.Finsupp.Basic
public import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
public import Mathlib.GroupTheory.Coset.Card
public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.NumberTheory.Zsqrtd.GaussianInt
public import Mathlib.RingTheory.Artinian.Module
public import Mathlib.RingTheory.Finiteness.Defs
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.Noetherian.Basic
public import TauCeti.NumberTheory.NumberField.TotallyPositive
public import TauCeti.RingTheory.CompositionSeries.Additivity

import Mathlib.Data.ZMod.QuotientRing
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.NumberTheory.Zsqrtd.QuadraticReciprocity
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.RingTheory.SimpleModule.Basic

/-!
# Grothendieck Groups of Finite Modules over Orders and Norm Quotients

Let $S$ be a commutative ring. Every finite $S$-module $M$ has finite length, and every simple
finite $S$-module is isomorphic to $S / \mathfrak{m}$ for a unique maximal ideal $\mathfrak{m}$
with finite residue field $S / \mathfrak{m}$ (`OrderGrothendieck.FiniteMaxSpec`). By the
Jordan--Hölder theorem, the Grothendieck group $\mathcal{G}(S)$ of finite $S$-modules is naturally
identified with the free abelian group $\bigoplus_{\mathfrak{m}} \mathbb{Z} \cdot [S/\mathfrak{m}]$
(`OrderGrothendieck`), with the class of a finite module $M$ recording its Jordan--Hölder
multiplicities $\mathfrak{m} \mapsto [M : S / \mathfrak{m}]$ (`OrderGrothendieck.moduleClass`).

This module develops five interconnected components of this theory, motivated by Howe's obstruction
group $\mathcal{B}(R / R^+)$ for principal polarizations on abelian varieties over finite fields
and CM order extensions:

1. **Simple-module classification and additivity**: maximal ideals with finite residue field
   classify simple finite $S$-modules up to $S$-linear equivalence
   (`OrderGrothendieck.nonempty_quotient_linearEquiv_iff`), and `moduleClass` is invariant under
   isomorphism, vanishes on subsingletons, and is additive on short exact sequences, submodules and
   quotients, binary products, and finite products.
2. **Principal ideal classes and multiplicativity**: for $a \in S$ with finite quotient $S / (a)$,
   the principal class $[S / (a)] \in \mathcal{G}(S)$ (`OrderGrothendieck.principalClass`) vanishes
   on units and satisfies $[S / (ab)] = [S / (a)] + [S / (b)]$ in an integral domain whenever
   $a \ne 0$ (`OrderGrothendieck.principalClass_mul`).
3. **Norm and base-change homomorphisms**: for an $S$-algebra $R$, restriction of scalars induces
   the norm homomorphism $N : \mathcal{G}(R) \to \mathcal{G}(S)$ (`OrderGrothendieck.normMap`),
   which satisfies $N([M]_R) = [M]_S$ for every finite $R$-module $M$
   (`OrderGrothendieck.normMap_moduleClass`) and is functorial in towers
   (`OrderGrothendieck.normMap_comp`). When $R$ is finite over $S$, extension of scalars induces
   the base-change homomorphism $T : \mathcal{G}(S) \to \mathcal{G}(R)$
   (`OrderGrothendieck.baseChangeMap`), and if $R$ is free of rank $d$ over $S$, the projection
   formula $N(T(x)) = d \cdot x$ holds (`OrderGrothendieck.normMap_comp_baseChangeMap`), forcing
   injectivity of $T$ whenever $d > 0$ (`OrderGrothendieck.baseChangeMap_injective_of_basis`).
4. **Howe's obstruction quotient and overorder comparison**: for an order $R^+$ mapping into a
   field $K^+$ and an $R^+$-algebra $R$, the subgroup of totally positive principal classes
   (`OrderGrothendieck.posPrincipalSubgroup`) and the norm image define the obstruction quotient
   $\mathcal{B}(R / R^+) = \mathcal{G}(R^+) / (N(\mathcal{G}(R)) + \mathcal{P}^+(R^+))$
   (`OrderGrothendieck.howeObstructionQuot`). When $R$ is free of rank $2$ over $R^+$, every
   element of $\mathcal{B}(R / R^+)$ is $2$-torsion
   (`OrderGrothendieck.two_nsmul_eq_zero_of_free_rank_two`). Moreover, every commutative square of
   rings $R^+ \to S^+$, $R \to S$ induces a canonical comparison map
   $\mathcal{G}(S^+) / N(\mathcal{G}(S)) \to \mathcal{G}(R^+) / N(\mathcal{G}(R))$
   (`OrderGrothendieck.normQuotMap`).
5. **Concrete witnesses on $\mathbb{Z}$ and $\mathbb{Z}[i]$**: over $\mathbb{Z}$,
   $[\mathbb{Z} / (6)] = [\mathbb{Z} / (2)] + [\mathbb{Z} / (3)]$; for the rank-$2$ extension
   $\mathbb{Z} \subseteq \mathbb{Z}[i]$, $N \circ T = 2 \cdot \mathrm{id}$, the inert prime
   $(3)$ satisfies $N([\mathbb{Z}[i] / (3)]) = 2 [\mathbb{Z} / (3)]$, the ramified prime
   $(1 + i)$ satisfies $N([\mathbb{Z}[i] / (1 + i)]) = [\mathbb{Z} / (2)]$, and
   $[\mathbb{Z} / (3)] \notin \mathrm{im}(N)$ witnesses nontriviality of the norm quotient.

## Main declarations

- `OrderGrothendieck.FiniteMaxSpec`, `OrderGrothendieck`: maximal ideals with finite residue field
  and the Grothendieck group $\mathcal{G}(S)$ of finite $S$-modules.
- `OrderGrothendieck.nonempty_quotient_linearEquiv_iff`: classification of simple quotients by
  maximal ideals.
- `OrderGrothendieck.moduleClass`, `OrderGrothendieck.moduleClass_apply`,
  `OrderGrothendieck.moduleClass_quotient_maximal`,
  `OrderGrothendieck.moduleClass_eq_of_linearEquiv`,
  `OrderGrothendieck.moduleClass_eq_zero_of_subsingleton`,
  `OrderGrothendieck.moduleClass_eq_add_of_exact`,
  `OrderGrothendieck.moduleClass_eq_submodule_add_quotient`,
  `OrderGrothendieck.moduleClass_prod`, `OrderGrothendieck.moduleClass_pi`.
- `OrderGrothendieck.principalClass`, `OrderGrothendieck.principalClass_one`,
  `OrderGrothendieck.principalClass_mul`, `OrderGrothendieck.finite_quotient_span_mul`.
- `OrderGrothendieck.normMap`, `OrderGrothendieck.normMap_moduleClass`,
  `OrderGrothendieck.normMap_comp`, `OrderGrothendieck.baseChangeMap`,
  `OrderGrothendieck.normMap_comp_baseChangeMap`,
  `OrderGrothendieck.baseChangeMap_injective_of_basis`.
- `OrderGrothendieck.posPrincipalSubgroup`, `OrderGrothendieck.howeObstructionQuot`,
  `OrderGrothendieck.two_nsmul_eq_zero_of_free_rank_two`, `OrderGrothendieck.normQuotMap`.
- `OrderGrothendieck.moduleClass_int_six`,
  `OrderGrothendieck.normMap_comp_baseChangeMap_gaussianInt`,
  `OrderGrothendieck.normMap_gaussianInt_three`,
  `OrderGrothendieck.normMap_gaussianInt_oneAddI`,
  `OrderGrothendieck.single_intMaxSpec_three_notMem_range_normMap_gaussianInt`.
-/

public section

namespace OrderGrothendieck

/-! ### Part 1: Finite maximal spectrum and the Grothendieck group $\mathcal{G}(S)$ -/

section GrothendieckGroup

variable (S : Type*) [CommRing S]

/-- The set of maximal ideals of a commutative ring `S` whose residue field `S ⧸ 𝔪` is finite. -/
abbrev FiniteMaxSpec : Type _ :=
  {𝔪 : Ideal S // 𝔪.IsMaximal ∧ Finite (S ⧸ 𝔪)}

/-- The Grothendieck group $\mathcal{G}(S)$ of finite `S`-modules, realized as the free abelian
group on `FiniteMaxSpec S`. -/
abbrev _root_.OrderGrothendieck : Type _ :=
  FiniteMaxSpec S →₀ ℤ

variable {S}

/-- A finite maximal ideal has maximal underlying ideal. -/
theorem FiniteMaxSpec.isMaximal (𝔪 : FiniteMaxSpec S) : 𝔪.1.IsMaximal :=
  𝔪.2.1

/-- The residue field of a point of `FiniteMaxSpec S` is finite. -/
instance FiniteMaxSpec.finite_quotient (𝔪 : FiniteMaxSpec S) : Finite (S ⧸ 𝔪.1) :=
  𝔪.2.2

/-- The residue field of a point of `FiniteMaxSpec S` is a simple `S`-module. -/
theorem FiniteMaxSpec.isSimpleModule (𝔪 : FiniteMaxSpec S) : IsSimpleModule S (S ⧸ 𝔪.1) := by
  rw [isSimpleModule_iff_isCoatom]
  exact Ideal.isMaximal_def.mp 𝔪.isMaximal

/-- Two simple quotients `S ⧸ 𝔪₁` and `S ⧸ 𝔪₂` are `S`-linearly equivalent if and only if
`𝔪₁ = 𝔪₂`. -/
theorem nonempty_quotient_linearEquiv_iff {𝔪₁ 𝔪₂ : FiniteMaxSpec S} :
    Nonempty ((S ⧸ 𝔪₁.1) ≃ₗ[S] (S ⧸ 𝔪₂.1)) ↔ 𝔪₁ = 𝔪₂ := by
  constructor
  · rintro ⟨e⟩
    apply Subtype.ext
    rw [← 𝔪₁.1.annihilator_quotient, ← 𝔪₂.1.annihilator_quotient]
    exact e.annihilator_eq
  · rintro rfl
    exact ⟨LinearEquiv.refl S _⟩

/-- Every finite `S`-module has only finitely many simple quotients `S ⧸ 𝔪` with nonzero
Jordan--Hölder multiplicity. -/
private theorem finite_support_jordanHolderMultiplicity (M : Type*) [AddCommGroup M] [Module S M]
    [Finite M] :
    let _ : IsArtinian S M := isArtinian_of_finite
    (Function.support fun 𝔪 : FiniteMaxSpec S ↦
      (TauCeti.jordanHolderMultiplicity S M (S ⧸ 𝔪.1) : ℤ)).Finite := by
  let _ : IsArtinian S M := isArtinian_of_finite
  obtain ⟨s, hbot, htop⟩ := exists_compositionSeries_of_isNoetherian_isArtinian S M
  let f : Fin s.length → Ideal S := fun i ↦
    Module.annihilator S (↥(s i.succ) ⧸ Submodule.comap (s i.succ).subtype (s i.castSucc))
  refine ((Set.finite_range f).preimage Subtype.val_injective.injOn).subset ?_
  intro 𝔪 h𝔪
  have hne : TauCeti.jordanHolderMultiplicity S M (S ⧸ 𝔪.1) ≠ 0 := by
    simpa [Function.mem_support, Nat.cast_eq_zero] using h𝔪
  obtain ⟨i, hi⟩ := (TauCeti.jordanHolderMultiplicity_ne_zero_iff s hbot htop (S ⧸ 𝔪.1)).mp hne
  obtain ⟨e⟩ := (TauCeti.isCompositionFactorAt_iff).mp hi
  exact ⟨i, by rw [← 𝔪.1.annihilator_quotient]; exact e.annihilator_eq⟩

variable (S) in
/-- The class `[M] ∈ OrderGrothendieck S` of a finite `S`-module `M`, sending each
`𝔪 : FiniteMaxSpec S` to the Jordan--Hölder multiplicity `[M : S ⧸ 𝔪]` viewed in `ℤ`. -/
noncomputable def moduleClass (M : Type*) [AddCommGroup M] [Module S M] [Finite M] :
    _root_.OrderGrothendieck S :=
  let _ : IsArtinian S M := isArtinian_of_finite
  Finsupp.ofSupportFinite
    (fun 𝔪 : FiniteMaxSpec S ↦ (TauCeti.jordanHolderMultiplicity S M (S ⧸ 𝔪.1) : ℤ))
    (finite_support_jordanHolderMultiplicity M)

/-- Evaluation of `moduleClass S M` at a finite maximal ideal `𝔪` is the Jordan--Hölder
multiplicity `[M : S ⧸ 𝔪]`. -/
@[simp]
theorem moduleClass_apply (M : Type*) [AddCommGroup M] [Module S M] [Finite M]
    (𝔪 : FiniteMaxSpec S) :
    let _ : IsArtinian S M := isArtinian_of_finite
    moduleClass S M 𝔪 = (TauCeti.jordanHolderMultiplicity S M (S ⧸ 𝔪.1) : ℤ) := by
  intro _
  rw [moduleClass]
  rfl

/-- Every coefficient of `moduleClass S M` is nonnegative. -/
theorem moduleClass_nonneg (M : Type*) [AddCommGroup M] [Module S M] [Finite M]
    (𝔪 : FiniteMaxSpec S) : 0 ≤ moduleClass S M 𝔪 := by
  let _ : IsArtinian S M := isArtinian_of_finite
  rw [moduleClass_apply]
  exact Nat.cast_nonneg _

/-- The class of the simple quotient `S ⧸ 𝔪` is the basis element `Finsupp.single 𝔪 1`. -/
@[simp]
theorem moduleClass_quotient_maximal (𝔪 : FiniteMaxSpec S) :
    moduleClass S (S ⧸ 𝔪.1) = Finsupp.single 𝔪 1 := by
  classical
  let _ : IsArtinian S (S ⧸ 𝔪.1) := isArtinian_of_finite
  let _ : IsSimpleModule S (S ⧸ 𝔪.1) := 𝔪.isSimpleModule
  ext 𝔫
  rw [moduleClass_apply, Finsupp.single_apply]
  split_ifs with h
  · subst h
    rw [TauCeti.jordanHolderMultiplicity_eq_one_of_isSimpleModule_of_linearEquiv
      (S ⧸ 𝔪.1) (LinearEquiv.refl S _), Nat.cast_one]
  · have hemp : IsEmpty ((S ⧸ 𝔪.1) ≃ₗ[S] (S ⧸ 𝔫.1)) :=
      not_nonempty_iff.mp fun hne ↦ h (nonempty_quotient_linearEquiv_iff.mp hne)
    rw [TauCeti.jordanHolderMultiplicity_eq_zero_of_isEmpty_linearEquiv_of_isSimpleModule
      (S ⧸ 𝔫.1) hemp, Nat.cast_zero]

/-- Isomorphic finite `S`-modules have equal classes in `OrderGrothendieck S`. -/
theorem moduleClass_eq_of_linearEquiv {M N : Type*} [AddCommGroup M] [Module S M] [Finite M]
    [AddCommGroup N] [Module S N] [Finite N] (e : M ≃ₗ[S] N) :
    moduleClass S M = moduleClass S N := by
  let _ : IsArtinian S M := isArtinian_of_finite
  let _ : IsArtinian S N := isArtinian_of_finite
  ext 𝔪
  rw [moduleClass_apply, moduleClass_apply,
    TauCeti.jordanHolderMultiplicity_eq_of_linearEquiv e (S ⧸ 𝔪.1)]

/-- Every subsingleton `S`-module has class `0` in `OrderGrothendieck S`. -/
theorem moduleClass_eq_zero_of_subsingleton (M : Type*) [AddCommGroup M] [Module S M]
    [Subsingleton M] :
    moduleClass S M = 0 := by
  let _ : IsArtinian S M := isArtinian_of_finite
  ext 𝔪
  rw [moduleClass_apply, Finsupp.zero_apply,
    TauCeti.jordanHolderMultiplicity_eq_zero_of_subsingleton (S ⧸ 𝔪.1), Nat.cast_zero]

/-- Additivity of `moduleClass` in a short exact sequence `0 → A → M → B → 0` of finite
`S`-modules. -/
theorem moduleClass_eq_add_of_exact {A M B : Type*} [AddCommGroup A] [Module S A] [Finite A]
    [AddCommGroup M] [Module S M] [Finite M] [AddCommGroup B] [Module S B] [Finite B]
    (f : A →ₗ[S] M) (g : M →ₗ[S] B) (hf : Function.Injective f) (hg : Function.Surjective g)
    (hfg : Function.Exact f g) :
    moduleClass S M = moduleClass S A + moduleClass S B := by
  let _ : IsArtinian S A := isArtinian_of_finite
  let _ : IsArtinian S M := isArtinian_of_finite
  let _ : IsArtinian S B := isArtinian_of_finite
  ext 𝔪
  rw [Finsupp.add_apply, moduleClass_apply, moduleClass_apply, moduleClass_apply,
    TauCeti.jordanHolderMultiplicity_eq_add_of_exact f g hf hg hfg, Nat.cast_add]

/-- A quotient of a finite `S`-module by a submodule is finite. -/
instance finite_submodule_quotient {M : Type*} [AddCommGroup M] [Module S M] [Finite M]
    (N : Submodule S M) : Finite (M ⧸ N) :=
  Finite.of_surjective N.mkQ N.mkQ_surjective

/-- Additivity of `moduleClass` for a submodule `N` and quotient `M ⧸ N` of a finite `S`-module. -/
theorem moduleClass_eq_submodule_add_quotient {M : Type*} [AddCommGroup M] [Module S M] [Finite M]
    (N : Submodule S M) :
    moduleClass S M = moduleClass S N + moduleClass S (M ⧸ N) := by
  let _ : IsArtinian S M := isArtinian_of_finite
  let _ : IsArtinian S N := isArtinian_of_finite
  let _ : IsArtinian S (M ⧸ N) := isArtinian_of_finite
  ext 𝔪
  rw [Finsupp.add_apply, moduleClass_apply, moduleClass_apply, moduleClass_apply,
    TauCeti.jordanHolderMultiplicity_eq_submodule_add_quotient N, Nat.cast_add]

/-- Additivity of `moduleClass` on binary products of finite `S`-modules. -/
@[simp]
theorem moduleClass_prod (M N : Type*) [AddCommGroup M] [Module S M] [Finite M]
    [AddCommGroup N] [Module S N] [Finite N] :
    moduleClass S (M × N) = moduleClass S M + moduleClass S N := by
  let _ : IsArtinian S M := isArtinian_of_finite
  let _ : IsArtinian S N := isArtinian_of_finite
  let _ : IsArtinian S (M × N) := isArtinian_of_finite
  ext 𝔪
  rw [Finsupp.add_apply, moduleClass_apply, moduleClass_apply, moduleClass_apply,
    TauCeti.jordanHolderMultiplicity_prod, Nat.cast_add]

/-- Additivity of `moduleClass` on finite products of finite `S`-modules. -/
@[simp]
theorem moduleClass_pi {ι : Type*} [Fintype ι] (M : ι → Type*)
    [∀ i, AddCommGroup (M i)] [∀ i, Module S (M i)] [∀ i, Finite (M i)] :
    moduleClass S (∀ i, M i) = ∑ i, moduleClass S (M i) := by
  let _ : ∀ i, IsArtinian S (M i) := fun _ ↦ isArtinian_of_finite
  let _ : IsArtinian S (∀ i, M i) := isArtinian_of_finite
  ext 𝔪
  rw [Finset.sum_apply', moduleClass_apply, TauCeti.jordanHolderMultiplicity_pi, Nat.cast_sum]
  rfl

end GrothendieckGroup

/-! ### Part 2: Principal ideal classes and multiplicativity -/

section PrincipalClass

variable (S : Type*) [CommRing S]

/-- The class `[S ⧸ (a)] ∈ OrderGrothendieck S` of a principal quotient with finite cardinality. -/
noncomputable def principalClass (a : S) [Finite (S ⧸ Ideal.span {a})] :
    _root_.OrderGrothendieck S :=
  moduleClass S (S ⧸ Ideal.span {a})

/-- Defining formula for `principalClass`. -/
theorem principalClass_def (a : S) [Finite (S ⧸ Ideal.span {a})] :
    principalClass S a = moduleClass S (S ⧸ Ideal.span {a}) := by
  rw [principalClass]

/-- The quotient `S ⧸ Ideal.span {u}` by a unit `u` is finite (in fact a subsingleton). -/
theorem finite_quotient_span_of_isUnit {u : S} (hu : IsUnit u) :
    Finite (S ⧸ Ideal.span {u}) := by
  have htop : Ideal.span {u} = ⊤ := Ideal.span_singleton_eq_top.mpr hu
  have : Subsingleton (S ⧸ Ideal.span {u}) := by
    rw [htop]
    exact Submodule.Quotient.subsingleton_iff.mpr rfl
  infer_instance

/-- The quotient `S ⧸ Ideal.span {1}` is finite. -/
theorem finite_quotient_span_one : Finite (S ⧸ Ideal.span {(1 : S)}) :=
  finite_quotient_span_of_isUnit S isUnit_one

/-- Every unit has principal class `0`. -/
theorem principalClass_eq_zero_of_isUnit {u : S} (hu : IsUnit u)
    [Finite (S ⧸ Ideal.span {u})] :
    principalClass S u = 0 := by
  have htop : Ideal.span {u} = ⊤ := Ideal.span_singleton_eq_top.mpr hu
  have : Subsingleton (S ⧸ Ideal.span {u}) := by
    rw [htop]
    exact Submodule.Quotient.subsingleton_iff.mpr rfl
  exact moduleClass_eq_zero_of_subsingleton (S ⧸ Ideal.span {u})

/-- The principal class of `1` is `0`. -/
@[simp]
theorem principalClass_one [Finite (S ⧸ Ideal.span {(1 : S)})] :
    principalClass S 1 = 0 :=
  principalClass_eq_zero_of_isUnit S isUnit_one

/-- Multiplication by `a` induces an `S`-linear map `S ⧸ (b) →ₗ[S] S ⧸ (a * b)`. -/
private def mulQuotMap (a b : S) :
    (S ⧸ Ideal.span {b}) →ₗ[S] (S ⧸ Ideal.span {a * b}) :=
  Submodule.liftQ (Ideal.span {b})
    ((Submodule.mkQ (Ideal.span {a * b})).comp (LinearMap.mulLeft S a)) fun x hx ↦ by
      rw [LinearMap.mem_ker, LinearMap.comp_apply, LinearMap.mulLeft_apply, Submodule.mkQ_apply,
        Submodule.Quotient.mk_eq_zero]
      obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.mp hx
      exact Ideal.mem_span_singleton.mpr ⟨c, by ring⟩

/-- Projection `S ⧸ (a * b) →ₗ[S] S ⧸ (a)` induced by `(a * b) ≤ (a)`. -/
private def quotFactorLeft (a b : S) :
    (S ⧸ Ideal.span {a * b}) →ₗ[S] (S ⧸ Ideal.span {a}) :=
  Submodule.factor (Ideal.span_singleton_le_span_singleton.mpr (dvd_mul_right a b))

private theorem mulQuotMap_mk (a b x : S) :
    mulQuotMap S a b (Submodule.Quotient.mk x) = Submodule.Quotient.mk (a * x) :=
  rfl

private theorem exact_mulQuotMap_quotFactorLeft (a b : S) :
    Function.Exact (mulQuotMap S a b) (quotFactorLeft S a b) := by
  intro y
  obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  change Submodule.Quotient.mk (p := Ideal.span {a}) z = 0 ↔
    Submodule.Quotient.mk (p := Ideal.span {a * b}) z ∈ Set.range (mulQuotMap S a b)
  rw [Submodule.Quotient.mk_eq_zero, Ideal.mem_span_singleton, Set.mem_range]
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨Submodule.Quotient.mk x, mulQuotMap_mk S a b x⟩
  · rintro ⟨w, hw⟩
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ w
    rw [mulQuotMap_mk] at hw
    have hsub : a * x - z ∈ Ideal.span {a * b} :=
      (Submodule.Quotient.eq (Ideal.span {a * b})).mp hw
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp hsub
    exact ⟨x - b * c, by linear_combination -hc⟩

/-- If a module `M` has a submodule `N` such that both `N` and `M ⧸ N` are finite, then `M` is
finite. -/
private theorem finite_of_finite_submodule_quotient {M : Type*} [AddCommGroup M] [Module S M]
    (N : Submodule S M) [Finite N] [Finite (M ⧸ N)] : Finite M := by
  refine Finite.of_surjective (fun p : (M ⧸ N) × N ↦ p.1.out + p.2.1) fun x ↦ ?_
  have hmem : x - (Submodule.Quotient.mk (p := N) x).out ∈ N := by
    have hq : Submodule.Quotient.mk (p := N) ((Submodule.Quotient.mk (p := N) x).out) =
        Submodule.Quotient.mk (p := N) x := Quotient.out_eq _
    exact (Submodule.Quotient.eq N).mp hq.symm
  exact ⟨(Submodule.Quotient.mk x, ⟨x - (Submodule.Quotient.mk (p := N) x).out, hmem⟩),
    add_sub_cancel _ _⟩

/-- If `S ⧸ (a)` and `S ⧸ (b)` are finite, then `S ⧸ (a * b)` is finite. -/
theorem finite_quotient_span_mul (a b : S) [Finite (S ⧸ Ideal.span {a})]
    [Finite (S ⧸ Ideal.span {b})] :
    Finite (S ⧸ Ideal.span {a * b}) := by
  let g := quotFactorLeft S a b
  have hg : Function.Surjective g :=
    Submodule.factor_surjective (Ideal.span_singleton_le_span_singleton.mpr (dvd_mul_right a b))
  have hker_eq : LinearMap.ker g = LinearMap.range (mulQuotMap S a b) :=
    LinearMap.exact_iff.mp (exact_mulQuotMap_quotFactorLeft S a b)
  have hfin_ker : Finite (LinearMap.ker g) := by
    rw [hker_eq]
    exact Finite.of_surjective (fun w ↦ ⟨mulQuotMap S a b w, ⟨w, rfl⟩⟩) fun ⟨_, w, hw⟩ ↦
      ⟨w, Subtype.ext hw⟩
  have hfin_quot : Finite ((S ⧸ Ideal.span {a * b}) ⧸ LinearMap.ker g) :=
    Finite.of_equiv (S ⧸ Ideal.span {a}) (g.quotKerEquivOfSurjective hg).symm.toEquiv
  exact finite_of_finite_submodule_quotient S (LinearMap.ker g)

/-- Multiplicativity of principal ideal classes: in an integral domain `S`, if `a ≠ 0` and
`S ⧸ (a)`, `S ⧸ (b)` are finite, then `[S ⧸ (a * b)] = [S ⧸ (a)] + [S ⧸ (b)]`. -/
theorem principalClass_mul [IsDomain S] {a b : S} (ha : a ≠ 0)
    [Finite (S ⧸ Ideal.span {a})] [Finite (S ⧸ Ideal.span {b})]
    [Finite (S ⧸ Ideal.span {a * b})] :
    principalClass S (a * b) = principalClass S a + principalClass S b := by
  have hf : Function.Injective (mulQuotMap S a b) := by
    rw [injective_iff_map_eq_zero]
    intro w hw
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ w
    rw [mulQuotMap_mk, Submodule.Quotient.mk_eq_zero, Ideal.mem_span_singleton] at hw
    obtain ⟨c, hc⟩ := hw
    have hx : x = b * c := mul_left_cancel₀ ha (by linear_combination hc)
    rw [Submodule.Quotient.mk_eq_zero, Ideal.mem_span_singleton]
    exact ⟨c, hx⟩
  have hg : Function.Surjective (quotFactorLeft S a b) :=
    Submodule.factor_surjective (Ideal.span_singleton_le_span_singleton.mpr (dvd_mul_right a b))
  rw [principalClass_def, principalClass_def, principalClass_def,
    moduleClass_eq_add_of_exact (mulQuotMap S a b) (quotFactorLeft S a b) hf hg
      (exact_mulQuotMap_quotFactorLeft S a b), add_comm]

end PrincipalClass

/-! ### Part 3: Norm and base-change homomorphisms -/

section NormAndBaseChange

variable (S R : Type*) [CommRing S] [CommRing R] [Algebra S R]

/-- The norm homomorphism $N : \mathcal{G}(R) \to \mathcal{G}(S)$, defined on simple quotients
`R ⧸ 𝔓` by restricting scalars from `R` to `S`. -/
noncomputable def normMap : _root_.OrderGrothendieck R →+ _root_.OrderGrothendieck S :=
  Finsupp.liftAddHom fun 𝔓 : FiniteMaxSpec R ↦
    zmultiplesHom (_root_.OrderGrothendieck S) (moduleClass S (R ⧸ 𝔓.1))

/-- Evaluation of `normMap S R` on a single generator `Finsupp.single 𝔓 n`. -/
@[simp]
theorem normMap_single (𝔓 : FiniteMaxSpec R) (n : ℤ) :
    normMap S R (Finsupp.single 𝔓 n) = n • moduleClass S (R ⧸ 𝔓.1) := by
  simp [normMap]

/-- Evaluation of `normMap S R` on a basis generator `Finsupp.single 𝔓 1`. -/
theorem normMap_single_one (𝔓 : FiniteMaxSpec R) :
    normMap S R (Finsupp.single 𝔓 1) = moduleClass S (R ⧸ 𝔓.1) := by
  simp [normMap]

/-- Strong induction helper for `normMap_moduleClass`, parameterized by `Nat.card M`. -/
private theorem normMap_moduleClass_of_card.{w} : ∀ (n : ℕ) (M : Type w)
    [AddCommGroup M] [Module S M] [Module R M] [IsScalarTower S R M] [Finite M],
    Nat.card M = n → normMap S R (moduleClass R M) = moduleClass S M := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro M _ _ _ _ _ hcard
    by_cases hsub : Subsingleton M
    · rw [moduleClass_eq_zero_of_subsingleton M, moduleClass_eq_zero_of_subsingleton M, map_zero]
    · have hnt : Nontrivial M := not_subsingleton_iff_nontrivial.mp hsub
      by_cases hsimp : IsSimpleModule R M
      · obtain ⟨I, hI, ⟨e⟩⟩ := isSimpleModule_iff_quot_maximal.mp hsimp
        let hfinI : Finite (R ⧸ I) := Finite.of_equiv M e.toEquiv
        let 𝔓 : FiniteMaxSpec R := ⟨I, hI, hfinI⟩
        let eS : M ≃ₗ[S] (R ⧸ 𝔓.1) :=
          { toFun := fun x ↦ e x
            invFun := fun y ↦ e.symm y
            left_inv := e.left_inv
            right_inv := e.right_inv
            map_add' := e.map_add
            map_smul' := fun s x ↦ by
              change e (s • x) = s • e x
              rw [← algebraMap_smul R s x, map_smul, algebraMap_smul] }
        have heqM : moduleClass R M = moduleClass R (R ⧸ 𝔓.1) :=
          moduleClass_eq_of_linearEquiv (e : M ≃ₗ[R] (R ⧸ 𝔓.1))
        rw [heqM, moduleClass_quotient_maximal 𝔓, normMap_single_one,
          moduleClass_eq_of_linearEquiv eS]
      · have hnot_all : ¬ ∀ N : Submodule R M, N = ⊥ ∨ N = ⊤ := fun hall ↦
          hsimp ((isSimpleModule_iff R M).mpr ⟨hall⟩)
        push Not at hnot_all
        obtain ⟨N, hNbot, hNtop⟩ := hnot_all
        let _ : Fintype M := Fintype.ofFinite M
        let _ : Fintype N := Fintype.ofFinite N
        let _ : Fintype (M ⧸ N) := Fintype.ofFinite (M ⧸ N)
        have hlt_sub : Nat.card N < n := by
          rw [← hcard, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
          have hnot_surj : ¬ Function.Surjective N.subtype := by
            intro hsurj
            apply hNtop
            rw [eq_top_iff]
            intro x _
            obtain ⟨y, hy⟩ := hsurj x
            exact hy ▸ y.2
          exact Fintype.card_lt_of_injective_not_surjective N.subtype N.injective_subtype hnot_surj
        have hlt_quot : Nat.card (M ⧸ N) < n := by
          rw [← hcard, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
          have hnot_inj : ¬ Function.Injective N.mkQ := by
            intro hinj
            obtain ⟨x, hxN, hx0⟩ := N.ne_bot_iff.mp hNbot
            exact hx0 (hinj (by simp [hxN]))
          have hle : Fintype.card (M ⧸ N) ≤ Fintype.card M :=
            Fintype.card_le_of_surjective N.mkQ N.mkQ_surjective
          refine lt_of_le_of_ne hle fun heq ↦ hnot_inj ?_
          exact ((Fintype.bijective_iff_surjective_and_card N.mkQ).mpr
            ⟨N.mkQ_surjective, heq.symm⟩).1
        let _ : IsScalarTower S R N :=
          IsScalarTower.of_algebraMap_smul fun s x ↦ Subtype.ext (algebraMap_smul R s x.1)
        let _ : IsScalarTower S R (M ⧸ N) :=
          IsScalarTower.of_algebraMap_smul fun s x ↦ by
            obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective N x
            rw [← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_smul, algebraMap_smul]
        rw [moduleClass_eq_submodule_add_quotient N, map_add,
          ih (Nat.card N) hlt_sub N rfl, ih (Nat.card (M ⧸ N)) hlt_quot (M ⧸ N) rfl]
        exact (moduleClass_eq_add_of_exact (N.subtype.restrictScalars S) (N.mkQ.restrictScalars S)
          N.injective_subtype N.mkQ_surjective (LinearMap.exact_subtype_mkQ N)).symm

/-- For every finite `R`-module `M` with `[IsScalarTower S R M]`, `normMap S R` sends the
`R`-module class `[M]_R` to the `S`-module class `[M]_S`. -/
theorem normMap_moduleClass (M : Type*) [AddCommGroup M] [Module S M] [Module R M]
    [IsScalarTower S R M] [Finite M] :
    normMap S R (moduleClass R M) = moduleClass S M :=
  normMap_moduleClass_of_card S R (Nat.card M) M rfl

/-- The norm homomorphism for the identity algebra `S → S` is the identity. -/
@[simp]
theorem normMap_id : normMap S S = AddMonoidHom.id (_root_.OrderGrothendieck S) := by
  apply Finsupp.addHom_ext'
  intro 𝔪
  apply AddMonoidHom.ext_int
  change normMap S S (Finsupp.single 𝔪 1) = Finsupp.single 𝔪 1
  rw [← moduleClass_quotient_maximal 𝔪, normMap_moduleClass S S (S ⧸ 𝔪.1)]

/-- Transitivity of the norm homomorphism in a tower `S → R → T` of commutative rings. -/
theorem normMap_comp (T : Type*) [CommRing T] [Algebra R T] [Algebra S T] [IsScalarTower S R T] :
    (normMap S R).comp (normMap R T) = normMap S T := by
  apply Finsupp.addHom_ext'
  intro 𝔔
  apply AddMonoidHom.ext_int
  change normMap S R (normMap R T (Finsupp.single 𝔔 1)) = normMap S T (Finsupp.single 𝔔 1)
  let _ : IsScalarTower S R (T ⧸ 𝔔.1) :=
    IsScalarTower.of_algebraMap_smul fun s x ↦ by
      rw [Algebra.smul_def, Algebra.smul_def]
      change Ideal.Quotient.mk 𝔔.1 (algebraMap R T (algebraMap S R s)) * x =
        Ideal.Quotient.mk 𝔔.1 (algebraMap S T s) * x
      rw [IsScalarTower.algebraMap_apply S R T]
  let _ : IsScalarTower R T (T ⧸ 𝔔.1) :=
    IsScalarTower.of_algebraMap_smul fun r x ↦ by
      rw [Algebra.smul_def, Algebra.smul_def]
      rfl
  let _ : IsScalarTower S T (T ⧸ 𝔔.1) :=
    IsScalarTower.of_algebraMap_smul fun s x ↦ by
      rw [Algebra.smul_def, Algebra.smul_def]
      rfl
  rw [← moduleClass_quotient_maximal 𝔔, normMap_moduleClass R T (T ⧸ 𝔔.1),
    normMap_moduleClass S R (T ⧸ 𝔔.1), normMap_moduleClass S T (T ⧸ 𝔔.1)]

/-- When `R` is a finite `S`-module and `𝔭` is a maximal ideal of `S` with finite residue field,
the extended quotient `R ⧸ Ideal.map (algebraMap S R) 𝔭` is finite. -/
theorem finite_quotient_ideal_map [Module.Finite S R] (𝔭 : FiniteMaxSpec S) :
    Finite (R ⧸ Ideal.map (algebraMap S R) 𝔭.1) := by
  obtain ⟨n, f, hf⟩ := Module.Finite.exists_fin (R := S) (M := R)
  let I := Ideal.map (algebraMap S R) 𝔭.1
  refine Finite.of_surjective
    (fun v : Fin n → S ⧸ 𝔭.1 ↦ Ideal.Quotient.mk I (∑ i, (v i).out • f i)) ?_
  intro y
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective y
  have hr : r ∈ Submodule.span S (Set.range f) := hf.symm ▸ Submodule.mem_top
  rw [Submodule.mem_span_range_iff_exists_fun] at hr
  obtain ⟨c, rfl⟩ := hr
  refine ⟨fun i ↦ Ideal.Quotient.mk 𝔭.1 (c i), ?_⟩
  rw [Ideal.Quotient.eq, ← Finset.sum_sub_distrib]
  refine Ideal.sum_mem I fun i _ ↦ ?_
  rw [← sub_smul, Algebra.smul_def]
  have hmem : (Ideal.Quotient.mk 𝔭.1 (c i)).out - c i ∈ 𝔭.1 := by
    rw [← Ideal.Quotient.eq]
    exact Quotient.out_eq _
  exact Ideal.mul_mem_right _ I (Ideal.mem_map_of_mem (algebraMap S R) hmem)

/-- The base-change homomorphism $T : \mathcal{G}(S) \to \mathcal{G}(R)$ for a finite $S$-algebra
`R`, sending each `[S ⧸ 𝔭]` to `[R ⧸ 𝔭 R]`. -/
noncomputable def baseChangeMap [Module.Finite S R] :
    _root_.OrderGrothendieck S →+ _root_.OrderGrothendieck R :=
  Finsupp.liftAddHom fun 𝔭 : FiniteMaxSpec S ↦
    let _ : Finite (R ⧸ Ideal.map (algebraMap S R) 𝔭.1) := finite_quotient_ideal_map S R 𝔭
    zmultiplesHom (_root_.OrderGrothendieck R) (moduleClass R (R ⧸ Ideal.map (algebraMap S R) 𝔭.1))

/-- Evaluation of `baseChangeMap S R` on a single generator `Finsupp.single 𝔭 n`. -/
@[simp]
theorem baseChangeMap_single [Module.Finite S R] (𝔭 : FiniteMaxSpec S) (n : ℤ) :
    let _ : Finite (R ⧸ Ideal.map (algebraMap S R) 𝔭.1) := finite_quotient_ideal_map S R 𝔭
    baseChangeMap S R (Finsupp.single 𝔭 n) =
      n • moduleClass R (R ⧸ Ideal.map (algebraMap S R) 𝔭.1) := by
  simp [baseChangeMap]

/-- Evaluation of `baseChangeMap S R` on a basis generator `Finsupp.single 𝔭 1`. -/
theorem baseChangeMap_single_one [Module.Finite S R] (𝔭 : FiniteMaxSpec S) :
    let _ : Finite (R ⧸ Ideal.map (algebraMap S R) 𝔭.1) := finite_quotient_ideal_map S R 𝔭
    baseChangeMap S R (Finsupp.single 𝔭 1) =
      moduleClass R (R ⧸ Ideal.map (algebraMap S R) 𝔭.1) := by
  simp [baseChangeMap]

/-- For a free `S`-algebra `R` with basis `b : Module.Basis (Fin d) S R`, the quotient
`R ⧸ 𝔭 R` is `S`-linearly equivalent to `Fin d → S ⧸ 𝔭`. -/
private noncomputable def quotientMapIdealEquivPi {d : ℕ} (b : Module.Basis (Fin d) S R)
    (𝔭 : Ideal S) :
    (R ⧸ Ideal.map (algebraMap S R) 𝔭) ≃ₗ[S] (Fin d → S ⧸ 𝔭) := by
  let φ : R →ₗ[S] (Fin d → S ⧸ 𝔭) :=
    { toFun := fun r i ↦ Ideal.Quotient.mk 𝔭 (b.repr r i)
      map_add' := fun x y ↦ by ext i; simp
      map_smul' := fun s x ↦ by
        ext i
        simp only [map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
          map_mul]
        rw [Algebra.smul_def]
        rfl }
  have hsurj : Function.Surjective φ := by
    intro v
    refine ⟨∑ i, (v i).out • b i, ?_⟩
    ext j
    have hrepr : b.repr (∑ i, (v i).out • b i) j = (v j).out := by
      rw [map_sum, Finset.sum_apply']
      simp [b.repr_self, Finsupp.single_apply]
    change Ideal.Quotient.mk 𝔭 (b.repr (∑ i, (v i).out • b i) j) = v j
    rw [hrepr]
    exact Quotient.out_eq (v j)
  have hker : LinearMap.ker φ = (Ideal.map (algebraMap S R) 𝔭).restrictScalars S := by
    apply le_antisymm
    · intro r hr
      rw [LinearMap.mem_ker] at hr
      change r ∈ Ideal.map (algebraMap S R) 𝔭
      rw [← b.sum_repr r]
      refine Ideal.sum_mem _ fun i _ ↦ ?_
      rw [Algebra.smul_def]
      have hi : b.repr r i ∈ 𝔭 := by
        rw [← Ideal.Quotient.eq_zero_iff_mem]
        exact congrFun hr i
      exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem (algebraMap S R) hi)
    · let J : Ideal R :=
        { carrier := {r : R | ∀ i, b.repr r i ∈ 𝔭}
          add_mem' := fun hx hy i ↦ by simpa using 𝔭.add_mem (hx i) (hy i)
          zero_mem' := fun i ↦ by simp
          smul_mem' := fun x r hr i ↦ by
            change b.repr (x * r) i ∈ 𝔭
            rw [← b.sum_repr r, Finset.mul_sum, map_sum, Finset.sum_apply']
            refine 𝔭.sum_mem fun j _ ↦ ?_
            have hcomm : x * (b.repr r j • b j) = b.repr r j • (x * b j) := by
              rw [Algebra.smul_def, Algebra.smul_def]
              ring
            rw [hcomm, map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
            exact 𝔭.mul_mem_right _ (hr j) }
      have hle : Ideal.map (algebraMap S R) 𝔭 ≤ J := by
        rw [Ideal.map_le_iff_le_comap]
        intro s hs i
        change b.repr (algebraMap S R s) i ∈ 𝔭
        rw [Algebra.algebraMap_eq_smul_one, map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
        exact 𝔭.mul_mem_right _ hs
      intro r hr
      rw [LinearMap.mem_ker]
      ext i
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (hle hr i)
  exact (Submodule.Quotient.restrictScalarsEquiv S (Ideal.map (algebraMap S R) 𝔭)).symm.trans
    ((Submodule.quotEquivOfEq _ _ hker.symm).trans (φ.quotKerEquivOfSurjective hsurj))

/-- **Projection formula**: if `R` admits an `S`-basis of length `d`, then
`normMap S R (baseChangeMap S R x) = d • x` for every `x : OrderGrothendieck S`. -/
theorem normMap_comp_baseChangeMap [Module.Finite S R] {d : ℕ}
    (hb : Nonempty (Module.Basis (Fin d) S R)) (x : _root_.OrderGrothendieck S) :
    normMap S R (baseChangeMap S R x) = d • x := by
  obtain ⟨b⟩ := hb
  have hhom : (normMap S R).comp (baseChangeMap S R) =
      d • AddMonoidHom.id (_root_.OrderGrothendieck S) := by
    apply Finsupp.addHom_ext'
    intro 𝔭
    apply AddMonoidHom.ext_int
    change normMap S R (baseChangeMap S R (Finsupp.single 𝔭 1)) = d • Finsupp.single 𝔭 1
    let _ : Finite (R ⧸ Ideal.map (algebraMap S R) 𝔭.1) := finite_quotient_ideal_map S R 𝔭
    let _ : IsScalarTower S R (R ⧸ Ideal.map (algebraMap S R) 𝔭.1) :=
      IsScalarTower.of_algebraMap_smul fun s y ↦ by
        rw [Algebra.smul_def, Algebra.smul_def]
        rfl
    rw [baseChangeMap_single_one, normMap_moduleClass S R (R ⧸ Ideal.map (algebraMap S R) 𝔭.1),
      moduleClass_eq_of_linearEquiv (quotientMapIdealEquivPi S R b 𝔭.1),
      moduleClass_pi (fun _ : Fin d ↦ S ⧸ 𝔭.1)]
    simp
  exact DFunLike.congr_fun hhom x

/-- If `R` admits a nonempty finite `S`-basis of length `d > 0`, then `baseChangeMap S R` is
injective. -/
theorem baseChangeMap_injective_of_basis [Module.Finite S R] {d : ℕ} (hd : 0 < d)
    (hb : Nonempty (Module.Basis (Fin d) S R)) :
    Function.Injective (baseChangeMap S R) := by
  intro x y hxy
  have hmul : d • x = d • y := by
    rw [← normMap_comp_baseChangeMap S R hb x, ← normMap_comp_baseChangeMap S R hb y, hxy]
  ext 𝔭
  have hcoeff := DFunLike.congr_fun hmul 𝔭
  simp only [Finsupp.coe_smul, Pi.smul_apply, nsmul_eq_mul] at hcoeff
  exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr hd.ne') hcoeff

end NormAndBaseChange

/-! ### Part 4: Howe's obstruction group $\mathcal{B}(R / R^+)$ and overorder compatibility -/

section HoweObstruction

variable (R₀ : Type*) [CommRing R₀]

/-- The additive subgroup of `OrderGrothendieck R₀` generated by principal ideal classes
`[R₀ ⧸ (α)]` for totally positive `α : R₀` (with respect to `algebraMap R₀ K₀`) having finite
quotient `R₀ ⧸ (α)`. -/
noncomputable def posPrincipalSubgroup (K₀ : Type*) [Field K₀] [Algebra R₀ K₀] :
    AddSubgroup (_root_.OrderGrothendieck R₀) :=
  AddSubgroup.closure
    {x : _root_.OrderGrothendieck R₀ | ∃ (α : R₀) (_ : Finite (R₀ ⧸ Ideal.span {α})),
      NumberField.IsTotallyPositive (algebraMap R₀ K₀ α) ∧ x = principalClass R₀ α}

/-- Defining characterization of `posPrincipalSubgroup`. -/
theorem posPrincipalSubgroup_def (K₀ : Type*) [Field K₀] [Algebra R₀ K₀] :
    posPrincipalSubgroup R₀ K₀ =
      AddSubgroup.closure
        {x : _root_.OrderGrothendieck R₀ | ∃ (α : R₀) (_ : Finite (R₀ ⧸ Ideal.span {α})),
          NumberField.IsTotallyPositive (algebraMap R₀ K₀ α) ∧ x = principalClass R₀ α} := by
  rw [posPrincipalSubgroup]

/-- Every totally positive element of `R₀` with finite principal quotient has its principal class
in `posPrincipalSubgroup R₀ K₀`. -/
theorem principalClass_mem_posPrincipalSubgroup (K₀ : Type*) [Field K₀] [Algebra R₀ K₀]
    {α : R₀} [hfin : Finite (R₀ ⧸ Ideal.span {α})]
    (hpos : NumberField.IsTotallyPositive (algebraMap R₀ K₀ α)) :
    principalClass R₀ α ∈ posPrincipalSubgroup R₀ K₀ :=
  AddSubgroup.subset_closure ⟨α, hfin, hpos, rfl⟩

/-- Universal property of `posPrincipalSubgroup R₀ K₀`: it lies in a subgroup `H` iff every
totally positive principal class lies in `H`. -/
theorem posPrincipalSubgroup_le_iff (K₀ : Type*) [Field K₀] [Algebra R₀ K₀]
    {H : AddSubgroup (_root_.OrderGrothendieck R₀)} :
    posPrincipalSubgroup R₀ K₀ ≤ H ↔
      ∀ (α : R₀) [Finite (R₀ ⧸ Ideal.span {α})],
        NumberField.IsTotallyPositive (algebraMap R₀ K₀ α) → principalClass R₀ α ∈ H := by
  rw [posPrincipalSubgroup_def, AddSubgroup.closure_le]
  constructor
  · intro h α _ hpos
    exact h ⟨α, inferInstance, hpos, rfl⟩
  · rintro h x ⟨α, _, hpos, rfl⟩
    exact h α hpos

/-- Howe's obstruction quotient $\mathcal{B}(R / R_0)$, the quotient of `OrderGrothendieck R₀` by
the subgroup generated by the norm image `N(OrderGrothendieck R)` and totally positive principal
ideal classes `posPrincipalSubgroup R₀ K₀`. -/
abbrev howeObstructionQuot (R K₀ : Type*) [CommRing R] [Field K₀]
    [Algebra R₀ R] [Algebra R₀ K₀] : Type _ :=
  _root_.OrderGrothendieck R₀ ⧸ ((normMap R₀ R).range ⊔ posPrincipalSubgroup R₀ K₀)

/-- The canonical projection `OrderGrothendieck R₀ →+ howeObstructionQuot R₀ R K₀`. -/
noncomputable def howeObstructionMk (R K₀ : Type*) [CommRing R] [Field K₀]
    [Algebra R₀ R] [Algebra R₀ K₀] :
    _root_.OrderGrothendieck R₀ →+ howeObstructionQuot R₀ R K₀ :=
  QuotientAddGroup.mk' ((normMap R₀ R).range ⊔ posPrincipalSubgroup R₀ K₀)

/-- Norm classes vanish in Howe's obstruction quotient. -/
@[simp]
theorem howeObstructionMk_normMap (R K₀ : Type*) [CommRing R] [Field K₀]
    [Algebra R₀ R] [Algebra R₀ K₀] (y : _root_.OrderGrothendieck R) :
    howeObstructionMk R₀ R K₀ (normMap R₀ R y) = 0 := by
  rw [howeObstructionMk, QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff]
  exact (le_sup_left : (normMap R₀ R).range ≤ _) ⟨y, rfl⟩

/-- Totally positive principal classes vanish in Howe's obstruction quotient. -/
theorem howeObstructionMk_principalClass_of_isTotallyPositive (R K₀ : Type*) [CommRing R]
    [Field K₀] [Algebra R₀ R] [Algebra R₀ K₀] {α : R₀} [Finite (R₀ ⧸ Ideal.span {α})]
    (hpos : NumberField.IsTotallyPositive (algebraMap R₀ K₀ α)) :
    howeObstructionMk R₀ R K₀ (principalClass R₀ α) = 0 := by
  rw [howeObstructionMk, QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff]
  exact (le_sup_right : posPrincipalSubgroup R₀ K₀ ≤ _)
    (principalClass_mem_posPrincipalSubgroup R₀ K₀ hpos)

/-- If `R` is free of rank `d` over `R₀`, then every element of `howeObstructionQuot R₀ R K₀` is
annihilated by `d`. -/
theorem nsmul_eq_zero_of_free_rank (R K₀ : Type*) [CommRing R] [Field K₀]
    [Algebra R₀ R] [Algebra R₀ K₀] {d : ℕ} (hb : Nonempty (Module.Basis (Fin d) R₀ R))
    (x : howeObstructionQuot R₀ R K₀) :
    d • x = 0 := by
  obtain ⟨b⟩ := hb
  let _ : Module.Finite R₀ R := Module.Finite.of_basis b
  refine QuotientAddGroup.induction_on x fun g ↦ ?_
  change howeObstructionMk R₀ R K₀ (d • g) = 0
  rw [← normMap_comp_baseChangeMap R₀ R ⟨b⟩ g, howeObstructionMk_normMap]

/-- If `R` is free of rank `2` over `R₀`, then Howe's obstruction quotient
`howeObstructionQuot R₀ R K₀` is an elementary abelian `2`-group (`2 • x = 0` for all `x`). -/
theorem two_nsmul_eq_zero_of_free_rank_two (R K₀ : Type*) [CommRing R] [Field K₀]
    [Algebra R₀ R] [Algebra R₀ K₀] (hb : Nonempty (Module.Basis (Fin 2) R₀ R))
    (x : howeObstructionQuot R₀ R K₀) :
    2 • x = 0 :=
  nsmul_eq_zero_of_free_rank R₀ R K₀ hb x

/-- Overorder compatibility of norm ranges: for a commutative square of commutative rings
`R₀ → S₀`, `R → S`, `normMap R₀ S₀` carries `(normMap S₀ S).range` into `(normMap R₀ R).range`. -/
theorem range_normMap_map_le (S₀ R S : Type*) [CommRing S₀] [CommRing R] [CommRing S]
    [Algebra R₀ S₀] [Algebra R₀ R] [Algebra S₀ S] [Algebra R S] [Algebra R₀ S]
    [IsScalarTower R₀ S₀ S] [IsScalarTower R₀ R S] :
    (normMap S₀ S).range.map (normMap R₀ S₀) ≤ (normMap R₀ R).range := by
  rintro _ ⟨x, ⟨y, rfl⟩, rfl⟩
  refine ⟨normMap R S y, ?_⟩
  have h1 := DFunLike.congr_fun (normMap_comp R₀ S₀ S) y
  have h2 := DFunLike.congr_fun (normMap_comp R₀ R S) y
  exact h2.trans h1.symm

/-- The comparison homomorphism
`(OrderGrothendieck S₀ ⧸ (normMap S₀ S).range) →+ (OrderGrothendieck R₀ ⧸ (normMap R₀ R).range)`
induced by `normMap R₀ S₀` for a commutative square `R₀ → S₀`, `R → S`. -/
noncomputable def normQuotMap (S₀ R S : Type*) [CommRing S₀] [CommRing R] [CommRing S]
    [Algebra R₀ S₀] [Algebra R₀ R] [Algebra S₀ S] [Algebra R S] [Algebra R₀ S]
    [IsScalarTower R₀ S₀ S] [IsScalarTower R₀ R S] :
    (_root_.OrderGrothendieck S₀ ⧸ (normMap S₀ S).range) →+
      (_root_.OrderGrothendieck R₀ ⧸ (normMap R₀ R).range) :=
  QuotientAddGroup.map (normMap S₀ S).range (normMap R₀ R).range (normMap R₀ S₀)
    (AddSubgroup.map_le_iff_le_comap.mp (range_normMap_map_le R₀ S₀ R S))

/-- Action of `normQuotMap` on coset representatives. -/
@[simp]
theorem normQuotMap_mk (S₀ R S : Type*) [CommRing S₀] [CommRing R] [CommRing S]
    [Algebra R₀ S₀] [Algebra R₀ R] [Algebra S₀ S] [Algebra R S] [Algebra R₀ S]
    [IsScalarTower R₀ S₀ S] [IsScalarTower R₀ R S] (x : _root_.OrderGrothendieck S₀) :
    normQuotMap R₀ S₀ R S (QuotientAddGroup.mk x) = QuotientAddGroup.mk (normMap R₀ S₀ x) := by
  rw [normQuotMap]
  rfl

end HoweObstruction

/-! ### Part 5: Concrete `[Nontrivial]` witnesses on `ℤ` and `ℤ[i]` -/

section Witnesses

/-- The point `(p) ∈ FiniteMaxSpec ℤ` associated to a rational prime `p`. -/
noncomputable def intMaxSpec (p : ℕ) (hp : Nat.Prime p) : FiniteMaxSpec ℤ :=
  ⟨Ideal.span {(p : ℤ)},
    PrincipalIdealRing.isMaximal_of_irreducible (Nat.prime_iff_prime_int.mp hp).irreducible,
    let _ : NeZero p := ⟨hp.ne_zero⟩
    Finite.of_equiv (ZMod p) (Int.quotientSpanNatEquivZMod p).symm.toEquiv⟩

/-- The underlying ideal of `intMaxSpec p hp` is `Ideal.span {(p : ℤ)}`. -/
@[simp]
theorem intMaxSpec_val (p : ℕ) (hp : Nat.Prime p) :
    (intMaxSpec p hp).1 = Ideal.span {(p : ℤ)} := by
  rw [intMaxSpec]

/-- Distinct rational primes yield distinct points of `FiniteMaxSpec ℤ`. -/
theorem intMaxSpec_ne_of_ne {p q : ℕ} (hp : Nat.Prime p) (hq : Nat.Prime q) (hne : p ≠ q) :
    intMaxSpec p hp ≠ intMaxSpec q hq := by
  intro h
  have hmem : (p : ℤ) ∈ Ideal.span {(q : ℤ)} := by
    have heq := congrArg Subtype.val h
    rw [intMaxSpec_val, intMaxSpec_val] at heq
    rw [← heq]
    exact Ideal.subset_span rfl
  have hdvd : q ∣ p := Int.ofNat_dvd.mp (Ideal.mem_span_singleton.mp hmem)
  exact hne ((Nat.prime_dvd_prime_iff_eq hq hp).mp hdvd).symm

/-- Witness on `ℤ`: the class of `ℤ ⧸ (6)` in `OrderGrothendieck ℤ` is the sum of the simple
classes at `(2)` and `(3)`. -/
theorem moduleClass_int_six :
    let _ : Finite (ℤ ⧸ Ideal.span {(6 : ℤ)}) :=
      Finite.of_equiv (ZMod 6) (Int.quotientSpanNatEquivZMod 6).symm.toEquiv
    moduleClass ℤ (ℤ ⧸ Ideal.span {(6 : ℤ)}) =
      Finsupp.single (intMaxSpec 2 Nat.prime_two) 1 +
        Finsupp.single (intMaxSpec 3 Nat.prime_three) 1 := by
  let _ : Finite (ℤ ⧸ Ideal.span {(6 : ℤ)}) :=
    Finite.of_equiv (ZMod 6) (Int.quotientSpanNatEquivZMod 6).symm.toEquiv
  let _ : Finite (ℤ ⧸ Ideal.span {(2 : ℤ)}) := (intMaxSpec 2 Nat.prime_two).2.2
  let _ : Finite (ℤ ⧸ Ideal.span {(3 : ℤ)}) := (intMaxSpec 3 Nat.prime_three).2.2
  have hmul : principalClass ℤ ((2 : ℤ) * 3) = principalClass ℤ 2 + principalClass ℤ 3 :=
    principalClass_mul ℤ (by norm_num : (2 : ℤ) ≠ 0)
  have h2 : moduleClass ℤ (ℤ ⧸ Ideal.span {(2 : ℤ)}) =
      Finsupp.single (intMaxSpec 2 Nat.prime_two) 1 := by
    rw [← moduleClass_quotient_maximal (intMaxSpec 2 Nat.prime_two)]
    exact moduleClass_eq_of_linearEquiv
      (Submodule.quotEquivOfEq _ _ (intMaxSpec_val 2 Nat.prime_two).symm)
  have h3 : moduleClass ℤ (ℤ ⧸ Ideal.span {(3 : ℤ)}) =
      Finsupp.single (intMaxSpec 3 Nat.prime_three) 1 := by
    rw [← moduleClass_quotient_maximal (intMaxSpec 3 Nat.prime_three)]
    exact moduleClass_eq_of_linearEquiv
      (Submodule.quotEquivOfEq _ _ (intMaxSpec_val 3 Nat.prime_three).symm)
  calc
    moduleClass ℤ (ℤ ⧸ Ideal.span {(6 : ℤ)})
        = principalClass ℤ ((2 : ℤ) * 3) := by norm_num [principalClass_def]
    _ = principalClass ℤ 2 + principalClass ℤ 3 := hmul
    _ = Finsupp.single (intMaxSpec 2 Nat.prime_two) 1 +
          Finsupp.single (intMaxSpec 3 Nat.prime_three) 1 := by
        rw [principalClass_def, principalClass_def, h2, h3]

/-- `OrderGrothendieck ℤ` is nontrivial (witnessed by `[ℤ ⧸ (2)] ≠ 0`). -/
instance nontrivial_orderGrothendieck_int : Nontrivial (_root_.OrderGrothendieck ℤ) :=
  ⟨⟨Finsupp.single (intMaxSpec 2 Nat.prime_two) 1, 0, by simp⟩⟩

/-- The standard `ℤ`-basis `{1, i}` of `GaussianInt`. -/
noncomputable def gaussianIntBasis : Module.Basis (Fin 2) ℤ GaussianInt :=
  Module.Basis.ofEquivFun
    { toFun := fun z ↦ ![z.re, z.im]
      invFun := fun f ↦ ⟨f 0, f 1⟩
      left_inv := fun ⟨a, b⟩ ↦ rfl
      right_inv := fun f ↦ by
        ext i
        fin_cases i <;> rfl
      map_add' := fun x y ↦ by
        ext i
        fin_cases i <;> simp
      map_smul' := fun n x ↦ by
        ext i
        have hsmul : n • x = (n : GaussianInt) * x := zsmul_eq_mul x n
        fin_cases i <;> simp [hsmul] }

/-- `GaussianInt` is a finite `ℤ`-module. -/
instance moduleFinite_int_gaussianInt : Module.Finite ℤ GaussianInt :=
  Module.Finite.of_basis gaussianIntBasis

/-- Witness on `ℤ ⊆ GaussianInt`: the composition `normMap ∘ baseChangeMap` is multiplication by
`2`. -/
theorem normMap_comp_baseChangeMap_gaussianInt (x : _root_.OrderGrothendieck ℤ) :
    normMap ℤ GaussianInt (baseChangeMap ℤ GaussianInt x) = 2 • x :=
  normMap_comp_baseChangeMap ℤ GaussianInt ⟨gaussianIntBasis⟩ x

/-- The inert prime `(3) ∈ FiniteMaxSpec GaussianInt`. -/
noncomputable def gaussianIntThreeSpec : FiniteMaxSpec GaussianInt :=
  ⟨Ideal.span {(3 : GaussianInt)},
    PrincipalIdealRing.isMaximal_of_irreducible
      (by
        let _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
        exact (GaussianInt.prime_of_nat_prime_of_mod_four_eq_three 3 (by decide)).irreducible),
    by
      have hmap : Ideal.map (algebraMap ℤ GaussianInt) (intMaxSpec 3 Nat.prime_three).1 =
          Ideal.span {(3 : GaussianInt)} := by
        rw [intMaxSpec_val, Ideal.map_span, Set.image_singleton]
        simp
      rw [← hmap]
      exact finite_quotient_ideal_map ℤ GaussianInt (intMaxSpec 3 Nat.prime_three)⟩

/-- The underlying ideal of `gaussianIntThreeSpec` is `Ideal.span {(3 : GaussianInt)}`. -/
@[simp]
theorem gaussianIntThreeSpec_val :
    gaussianIntThreeSpec.1 = Ideal.span {(3 : GaussianInt)} := by
  rw [gaussianIntThreeSpec]

/-- Witness for the inert prime `3` in `ℤ[i]`: `normMap` sends `[ℤ[i] ⧸ (3)]` to `2 • [ℤ ⧸ (3)]`. -/
theorem normMap_gaussianInt_three :
    normMap ℤ GaussianInt (Finsupp.single gaussianIntThreeSpec 1) =
      2 • Finsupp.single (intMaxSpec 3 Nat.prime_three) 1 := by
  have hmap : Ideal.map (algebraMap ℤ GaussianInt) (intMaxSpec 3 Nat.prime_three).1 =
      gaussianIntThreeSpec.1 := by
    rw [intMaxSpec_val, gaussianIntThreeSpec_val, Ideal.map_span, Set.image_singleton]
    simp
  have hbc : baseChangeMap ℤ GaussianInt (Finsupp.single (intMaxSpec 3 Nat.prime_three) 1) =
      Finsupp.single gaussianIntThreeSpec 1 := by
    let _ : Finite (GaussianInt ⧸ Ideal.map (algebraMap ℤ GaussianInt)
      (intMaxSpec 3 Nat.prime_three).1) :=
      finite_quotient_ideal_map ℤ GaussianInt (intMaxSpec 3 Nat.prime_three)
    rw [baseChangeMap_single_one]
    have heq := moduleClass_eq_of_linearEquiv
      (Submodule.quotEquivOfEq _ _ hmap)
    rw [heq, moduleClass_quotient_maximal]
  rw [← hbc, normMap_comp_baseChangeMap_gaussianInt]

/-- The Gaussian prime `1 + i` is irreducible in `GaussianInt`. -/
private theorem irreducible_oneAddI : Irreducible (⟨1, 1⟩ : GaussianInt) := by
  have hnorm : (⟨1, 1⟩ : GaussianInt).norm = 2 := by
    simp [Zsqrtd.norm]
  refine ⟨fun hu ↦ ?_, fun a b hab ↦ ?_⟩
  · have h1 := (Zsqrtd.norm_eq_one_iff' (d := -1) (by norm_num) ⟨1, 1⟩).mpr hu
    omega
  · have hmul : (a.norm * b.norm : ℤ) = 2 := by
      rw [← Zsqrtd.norm_mul, ← hab, hnorm]
    have ha : 0 ≤ a.norm := GaussianInt.norm_nonneg a
    have hb : 0 ≤ b.norm := GaussianInt.norm_nonneg b
    have hmul_nat : a.norm.natAbs * b.norm.natAbs = 2 := by
      have hcast : ((a.norm.natAbs * b.norm.natAbs : ℕ) : ℤ) = 2 := by
        rw [Nat.cast_mul, Int.natAbs_of_nonneg ha, Int.natAbs_of_nonneg hb, hmul]
      exact_mod_cast hcast
    rcases (Nat.dvd_prime Nat.prime_two).mp ⟨b.norm.natAbs, hmul_nat.symm⟩ with ha1 | ha2
    · left
      exact Zsqrtd.norm_eq_one_iff.mp ha1
    · right
      have hb1 : b.norm.natAbs = 1 := by
        rw [ha2] at hmul_nat
        omega
      exact Zsqrtd.norm_eq_one_iff.mp hb1

/-- Ring equivalence `(GaussianInt ⧸ Ideal.span {1 + i}) ≃+* (ℤ ⧸ Ideal.span {2})`. -/
private noncomputable def gaussianIntQuotOneAddIEquiv :
    (GaussianInt ⧸ Ideal.span {(⟨1, 1⟩ : GaussianInt)}) ≃+*
      (ℤ ⧸ Ideal.span {(2 : ℤ)}) := by
  let Q := ℤ ⧸ Ideal.span {(2 : ℤ)}
  have hsq : (1 : Q) * (1 : Q) = (-1 : ℤ) := by
    rw [one_mul]
    change Ideal.Quotient.mk (Ideal.span {(2 : ℤ)}) 1 =
      Ideal.Quotient.mk (Ideal.span {(2 : ℤ)}) (-1)
    rw [Ideal.Quotient.eq, Ideal.mem_span_singleton]
    exact ⟨1, by norm_num⟩
  let φ : GaussianInt →+* Q := Zsqrtd.lift ⟨(1 : Q), hsq⟩
  have hφ_apply : ∀ z : GaussianInt,
      φ z = Ideal.Quotient.mk (Ideal.span {(2 : ℤ)}) (z.re + z.im) := fun z ↦ by
    change (z.re : Q) + (z.im : Q) * (1 : Q) =
      Ideal.Quotient.mk (Ideal.span {(2 : ℤ)}) (z.re + z.im)
    rw [mul_one, map_add]
    rfl
  have hsurj : Function.Surjective φ := by
    intro q
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective q
    exact ⟨⟨a, 0⟩, by rw [hφ_apply]; simp⟩
  have hker : RingHom.ker φ = Ideal.span {(⟨1, 1⟩ : GaussianInt)} := by
    ext z
    rw [RingHom.mem_ker, hφ_apply, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton,
      Ideal.mem_span_singleton]
    constructor
    · rintro ⟨k, hk⟩
      refine ⟨⟨k, k - z.re⟩, ?_⟩
      ext
      · simp
      · simp; omega
    · rintro ⟨w, rfl⟩
      exact ⟨w.re, by simp; ring⟩
  exact (Ideal.quotEquivOfEq hker.symm).trans (RingHom.quotientKerEquivOfSurjective hsurj)

/-- The ramified prime `(1 + i) ∈ FiniteMaxSpec GaussianInt`. -/
noncomputable def gaussianIntOneAddISpec : FiniteMaxSpec GaussianInt :=
  ⟨Ideal.span {(⟨1, 1⟩ : GaussianInt)},
    PrincipalIdealRing.isMaximal_of_irreducible irreducible_oneAddI,
    Finite.of_equiv (ℤ ⧸ Ideal.span {(2 : ℤ)}) gaussianIntQuotOneAddIEquiv.symm.toEquiv⟩

/-- The underlying ideal of `gaussianIntOneAddISpec` is `Ideal.span {1 + i}`. -/
@[simp]
theorem gaussianIntOneAddISpec_val :
    gaussianIntOneAddISpec.1 = Ideal.span {(⟨1, 1⟩ : GaussianInt)} := by
  rw [gaussianIntOneAddISpec]

/-- Witness for the ramified prime `1 + i` in `ℤ[i]`: `normMap` sends `[ℤ[i] ⧸ (1 + i)]` to
`[ℤ ⧸ (2)]`. -/
theorem normMap_gaussianInt_oneAddI :
    normMap ℤ GaussianInt (Finsupp.single gaussianIntOneAddISpec 1) =
      Finsupp.single (intMaxSpec 2 Nat.prime_two) 1 := by
  let e : (GaussianInt ⧸ gaussianIntOneAddISpec.1) ≃ₗ[ℤ]
      (ℤ ⧸ (intMaxSpec 2 Nat.prime_two).1) :=
    AddEquiv.toIntLinearEquiv gaussianIntQuotOneAddIEquiv.toAddEquiv
  rw [normMap_single_one, moduleClass_eq_of_linearEquiv e, moduleClass_quotient_maximal]

/-- Non-membership witness: `[ℤ ⧸ (3)]` does not lie in the range of `normMap ℤ GaussianInt`,
so the norm quotient `OrderGrothendieck ℤ ⧸ (normMap ℤ GaussianInt).range` is nontrivial. -/
theorem single_intMaxSpec_three_notMem_range_normMap_gaussianInt :
    Finsupp.single (intMaxSpec 3 Nat.prime_three) 1 ∉ (normMap ℤ GaussianInt).range := by
  have heven : ∀ y : _root_.OrderGrothendieck GaussianInt,
      Even (normMap ℤ GaussianInt y (intMaxSpec 3 Nat.prime_three)) := by
    intro y
    refine Finsupp.induction_linear y (by simp)
      (fun f g hf hg ↦ by simpa [map_add] using hf.add hg) fun 𝔓 n ↦ ?_
    by_cases h3 : 𝔓 = gaussianIntThreeSpec
    · subst h3
      have hval : normMap ℤ GaussianInt (Finsupp.single gaussianIntThreeSpec n)
          (intMaxSpec 3 Nat.prime_three) = n * 2 := by
        have h1 : Finsupp.single gaussianIntThreeSpec n =
            n • Finsupp.single gaussianIntThreeSpec 1 := by simp
        rw [h1, map_zsmul, normMap_gaussianInt_three]
        simp [mul_comm]
      rw [hval]
      exact ⟨n, by ring⟩
    · have hzero : normMap ℤ GaussianInt (Finsupp.single 𝔓 1)
          (intMaxSpec 3 Nat.prime_three) = 0 := by
        let M := GaussianInt ⧸ 𝔓.1
        let _ : IsNoetherian ℤ M := isNoetherian_of_finite ℤ M
        let _ : IsArtinian ℤ M := isArtinian_of_finite
        rw [normMap_single_one, moduleClass_apply, Nat.cast_eq_zero]
        by_contra hne
        obtain ⟨s, hbot, htop⟩ := exists_compositionSeries_of_isNoetherian_isArtinian ℤ M
        obtain ⟨i, hi⟩ := (TauCeti.jordanHolderMultiplicity_ne_zero_iff s hbot htop
          (ℤ ⧸ (intMaxSpec 3 Nat.prime_three).1)).mp hne
        obtain ⟨e⟩ := TauCeti.isCompositionFactorAt_iff.mp hi
        have h3notmem : (3 : GaussianInt) ∉ 𝔓.1 := by
          intro hmem
          apply h3
          apply Subtype.ext
          rw [gaussianIntThreeSpec_val]
          exact (gaussianIntThreeSpec.isMaximal.eq_of_le 𝔓.isMaximal.ne_top
            ((Ideal.span_singleton_le_iff_mem 𝔓.1).mpr hmem)).symm
        let _ : 𝔓.1.IsMaximal := 𝔓.isMaximal
        let _ : Field (GaussianInt ⧸ 𝔓.1) := Ideal.Quotient.field 𝔓.1
        have h3ne : (3 : GaussianInt ⧸ 𝔓.1) ≠ 0 := by
          change Ideal.Quotient.mk 𝔓.1 (3 : GaussianInt) ≠ 0
          rwa [ne_eq, Ideal.Quotient.eq_zero_iff_mem]
        have hinj : Function.Injective (fun x : GaussianInt ⧸ 𝔓.1 ↦ (3 : ℤ) • x) := by
          intro x y hxy
          have hxy' : (3 : GaussianInt ⧸ 𝔓.1) * x = (3 : GaussianInt ⧸ 𝔓.1) * y := by
            simpa [zsmul_eq_mul] using hxy
          exact mul_left_cancel₀ h3ne hxy'
        have hsub_inj : Function.Injective (fun x : s i.succ ↦ (3 : ℤ) • x) :=
          fun x y hxy ↦ Subtype.ext (hinj (congrArg Subtype.val hxy))
        have hsub_surj : Function.Surjective (fun x : s i.succ ↦ (3 : ℤ) • x) :=
          Finite.injective_iff_surjective.mp hsub_inj
        obtain ⟨y, hy⟩ := Submodule.Quotient.mk_surjective _ (e.symm 1)
        obtain ⟨x, hx⟩ := hsub_surj y
        have hx' : (3 : ℤ) • x = y := hx
        have hx1 : e (Submodule.Quotient.mk ((3 : ℤ) • x)) = 1 := by
          rw [hx', hy, e.apply_symm_apply]
        have hx0 : e (Submodule.Quotient.mk ((3 : ℤ) • x)) = 0 := by
          have hmk : (Submodule.Quotient.mk ((3 : ℤ) • x) :
              ↥(s i.succ) ⧸ Submodule.comap (s i.succ).subtype (s i.castSucc)) =
              (3 : ℤ) • Submodule.Quotient.mk x := rfl
          have h3q : ((3 : ℤ) : ℤ ⧸ (intMaxSpec 3 Nat.prime_three).1) = 0 :=
            Ideal.Quotient.eq_zero_iff_mem.mpr (by rw [intMaxSpec_val]; exact Ideal.subset_span rfl)
          rw [hmk, e.map_smul, zsmul_eq_mul, h3q, zero_mul]
        have h10 : (1 : ℤ ⧸ (intMaxSpec 3 Nat.prime_three).1) = 0 := hx1.symm.trans hx0
        have h3mem : (1 : ℤ) ∈ (intMaxSpec 3 Nat.prime_three).1 :=
          Ideal.Quotient.eq_zero_iff_mem.mp h10
        rw [intMaxSpec_val, Ideal.mem_span_singleton] at h3mem
        omega
      have h1 : Finsupp.single 𝔓 n = n • Finsupp.single 𝔓 1 := by simp
      rw [h1, map_zsmul, Finsupp.coe_smul, Pi.smul_apply, hzero, smul_zero]
      exact Even.zero
  rintro ⟨y, hy⟩
  have h := heven y
  rw [hy, Finsupp.single_eq_same] at h
  obtain ⟨k, hk⟩ := h
  omega

end Witnesses

end OrderGrothendieck
