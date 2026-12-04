/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import TauCeti.Algebra.Module.ProjectiveCover.Basic

/-!
# Enochs–Jenda Class Covers, Projective Cover Characterization, and Functorial Lifting

Following Enochs and Jenda's relative homological algebra over an arbitrary associative unital ring
`R` (in exact dual analogy with relative injectivity and class envelopes), this module develops
relative projectivity, right minimality, precovers, and `P`-covers of left `R`-modules, proves
uniqueness of `P`-covers up to `R`-linear isomorphism, characterizes `TauCeti.IsProjectiveCover` as
a cover with respect to the class of projective modules, establishes functorial lifting and
epimorphic/isomorphic permanence between projective covers, and records separation witnesses showing
that precovers need not be right minimal. All results are proved unconditionally under standard Lean
axioms.

## Main definitions

* `LinearMap.IsRelProjective`: relative projectivity (`E`-projectivity) of an `R`-linear map
  `u : K →ₗ[R] M` with respect to a left `R`-module `E`.
* `LinearMap.HasClassRelProjectivity`: relative projectivity of `u : K →ₗ[R] M` with respect to
  every module in a class `P` of left `R`-modules.
* `LinearMap.IsRightMinimal`: right minimality of an `R`-linear map `u : A →ₗ[R] M` (every
  endomorphism `φ : A →ₗ[R] A` with `u.comp φ = u` is bijective).
* `LinearMap.IsPrecover`, `LinearMap.IsCover`: Enochs–Jenda `P`-precovers and right-minimal
  `P`-covers of a left `R`-module.

## Main results

* `LinearMap.IsCover.bijective_of_comp_eq`, `LinearMap.IsCover.exists_linearEquiv`: uniqueness of
  `P`-covers up to `R`-linear isomorphism commuting with the cover maps.
* `TauCeti.IsProjectiveCover.isRightMinimal`, `TauCeti.isProjectiveCover_iff_isCover`:
  cross-universe right minimality of projective covers and equivalence between
  `TauCeti.IsProjectiveCover` and `LinearMap.IsCover` for the class of projective left
  `R`-modules.
* `TauCeti.IsProjectiveCover.exists_lift`, `TauCeti.IsProjectiveCover.surjective_of_comp_eq`,
  `TauCeti.IsProjectiveCover.bijective_of_comp_eq_of_bijective`: functorial lifting across arbitrary
  linear maps and permanence of surjectivity and bijectivity for lifts between projective covers.
* `LinearMap.not_isRightMinimal_fst_of_nontrivial`, `LinearMap.not_isCover_fst_of_nontrivial`,
  `LinearMap.isCover_id_rat`, `LinearMap.isPrecover_fst_rat`,
  `LinearMap.not_isRightMinimal_fst_rat`, `LinearMap.not_isCover_fst_rat`: failure of right
  minimality for `LinearMap.fst R M M` over nontrivial modules and concrete separation witnesses
  over `ℚ`.

## References

* E. E. Enochs, *Injective and flat covers, envelopes and resolvents*, Israel J. Math. **39**
  (1981), 189–209, `doi:10.1007/bf02760849`.
* F. W. Anderson and K. R. Fuller, *Rings and Categories of Modules*, 2nd ed., Springer, 1992,
  `doi:10.1007/978-1-4612-4418-9`.
* E. E. Enochs and O. M. G. Jenda, *Relative Homological Algebra*, De Gruyter, 2000,
  `doi:10.1515/9783110803662`.
* R. Göbel and J. Trlifaj, *Approximations and Endomorphism Algebras of Modules*, De Gruyter, 2006,
  `doi:10.1515/9783110199727`.
-/

public section

/-! ### 1. Relative projectivity, right minimality, and module covers -/

section RelativeProjectivityDefs

universe u

variable {R K M : Type u} [Ring R]
  [AddCommGroup K] [Module R K]
  [AddCommGroup M] [Module R M]

/-- An `R`-linear map `u : K →ₗ[R] M` is relatively projective with respect to a left `R`-module
`E` (`E`-projective) if every `R`-linear map `g : E →ₗ[R] M` lifts along `u` to `h : E →ₗ[R] K`
satisfying `u.comp h = g`. -/
@[expose]
def LinearMap.IsRelProjective (u : K →ₗ[R] M) (E : Type u) [AddCommGroup E] [Module R E] :
    Prop :=
  ∀ g : E →ₗ[R] M, ∃ h : E →ₗ[R] K, u.comp h = g

/-- Definitional expansion of `LinearMap.IsRelProjective`. -/
theorem LinearMap.isRelProjective_def (u : K →ₗ[R] M) (E : Type u)
    [AddCommGroup E] [Module R E] :
    u.IsRelProjective E = (∀ g : E →ₗ[R] M, ∃ h : E →ₗ[R] K, u.comp h = g) :=
  rfl

/-- Logical equivalence characterization of `LinearMap.IsRelProjective`. -/
@[grind =]
theorem LinearMap.isRelProjective_iff (u : K →ₗ[R] M) (E : Type u)
    [AddCommGroup E] [Module R E] :
    u.IsRelProjective E ↔ ∀ g : E →ₗ[R] M, ∃ h : E →ₗ[R] K, u.comp h = g :=
  Iff.rfl

/-- Existence form of `LinearMap.IsRelProjective`. -/
theorem LinearMap.IsRelProjective.exists_comp_eq {u : K →ₗ[R] M} {E : Type u}
    [AddCommGroup E] [Module R E] (hu : u.IsRelProjective E) (g : E →ₗ[R] M) :
    ∃ h : E →ₗ[R] K, u.comp h = g :=
  hu g

end RelativeProjectivityDefs

section RightMinimal

variable {R : Type*} {A : Type*} {M : Type*} [Semiring R]
  [AddCommMonoid A] [Module R A]
  [AddCommMonoid M] [Module R M]

/-- An `R`-linear map `u : A →ₗ[R] M` is right minimal if every `R`-linear endomorphism
`φ : A →ₗ[R] A` satisfying `u.comp φ = u` is bijective. -/
@[expose]
def LinearMap.IsRightMinimal (u : A →ₗ[R] M) : Prop :=
  ∀ φ : A →ₗ[R] A, u.comp φ = u → Function.Bijective φ

/-- Definitional expansion of `LinearMap.IsRightMinimal`. -/
theorem LinearMap.isRightMinimal_def (u : A →ₗ[R] M) :
    u.IsRightMinimal = (∀ φ : A →ₗ[R] A, u.comp φ = u → Function.Bijective φ) :=
  rfl

/-- Logical equivalence characterization of `LinearMap.IsRightMinimal`. -/
@[grind =]
theorem LinearMap.isRightMinimal_iff (u : A →ₗ[R] M) :
    u.IsRightMinimal ↔ ∀ φ : A →ₗ[R] A, u.comp φ = u → Function.Bijective φ :=
  Iff.rfl

/-- Any endomorphism commuting with a right-minimal `R`-linear map is bijective. -/
theorem LinearMap.IsRightMinimal.bijective_of_comp_eq {u : A →ₗ[R] M} (hu : u.IsRightMinimal)
    {φ : A →ₗ[R] A} (hφ : u.comp φ = u) : Function.Bijective φ :=
  hu φ hφ

/-- For every left `R`-module `A`, the identity homomorphism `LinearMap.id : A →ₗ[R] A` is right
minimal. -/
@[simp]
theorem LinearMap.isRightMinimal_id : (LinearMap.id : A →ₗ[R] A).IsRightMinimal :=
  fun φ hφ ↦ (LinearMap.id_comp φ ▸ hφ) ▸ Function.bijective_id

end RightMinimal

section RelativeProjectivityAndCovers

universe u

variable {R K M A A' E : Type u} [Ring R]
  [AddCommGroup K] [Module R K]
  [AddCommGroup M] [Module R M]
  [AddCommGroup A] [Module R A]
  [AddCommGroup A'] [Module R A']
  [AddCommGroup E] [Module R E]

/-- The identity homomorphism `LinearMap.id : M →ₗ[R] M` is relatively projective with respect to
every left `R`-module `E`. -/
@[simp]
theorem LinearMap.isRelProjective_id : (LinearMap.id : M →ₗ[R] M).IsRelProjective E :=
  fun g ↦ ⟨g, LinearMap.id_comp g⟩

/-- Every surjective `R`-linear map `u : K →ₗ[R] M` is `E`-projective for every projective left
`R`-module `E`. -/
theorem Module.Projective.isRelProjective [Module.Projective R E] {u : K →ₗ[R] M}
    (hu : Function.Surjective u) : u.IsRelProjective E := fun g ↦
  Module.projective_lifting_property u g hu

/-- An `R`-linear map `u : K →ₗ[R] M` has class relative projectivity with respect to a class `P`
of left `R`-modules if `u` is `C`-projective for every module `C` satisfying `P C`. -/
@[expose]
def LinearMap.HasClassRelProjectivity (u : K →ₗ[R] M)
    (P : ∀ (C : Type u) [AddCommGroup C] [Module R C], Prop) : Prop :=
  ∀ ⦃C : Type u⦄ [AddCommGroup C] [Module R C], P C → u.IsRelProjective C

/-- Definitional expansion of `LinearMap.HasClassRelProjectivity`. -/
theorem LinearMap.hasClassRelProjectivity_def (u : K →ₗ[R] M)
    (P : ∀ (C : Type u) [AddCommGroup C] [Module R C], Prop) :
    u.HasClassRelProjectivity P =
      (∀ ⦃C : Type u⦄ [AddCommGroup C] [Module R C], P C → u.IsRelProjective C) :=
  rfl

/-- Logical equivalence characterization of `LinearMap.HasClassRelProjectivity`. -/
@[grind =]
theorem LinearMap.hasClassRelProjectivity_iff (u : K →ₗ[R] M)
    (P : ∀ (C : Type u) [AddCommGroup C] [Module R C], Prop) :
    u.HasClassRelProjectivity P ↔
      ∀ ⦃C : Type u⦄ [AddCommGroup C] [Module R C], P C → u.IsRelProjective C :=
  Iff.rfl

/-- Extracting `C`-projectivity from `LinearMap.HasClassRelProjectivity` for `P C`. -/
theorem LinearMap.HasClassRelProjectivity.isRelProjective
    {P : ∀ (C : Type u) [AddCommGroup C] [Module R C], Prop}
    {u : K →ₗ[R] M} (hu : u.HasClassRelProjectivity P)
    {C : Type u} [AddCommGroup C] [Module R C] (hC : P C) :
    u.IsRelProjective C :=
  hu hC

/-- Lifting a map from `C` satisfying `P C` along `u` with `LinearMap.HasClassRelProjectivity`. -/
theorem LinearMap.HasClassRelProjectivity.exists_comp_eq
    {P : ∀ (C : Type u) [AddCommGroup C] [Module R C], Prop}
    {u : K →ₗ[R] M} (hu : u.HasClassRelProjectivity P)
    {C : Type u} [AddCommGroup C] [Module R C] (hC : P C) (g : C →ₗ[R] M) :
    ∃ h : C →ₗ[R] K, u.comp h = g :=
  hu hC g

/-- The identity homomorphism `LinearMap.id : M →ₗ[R] M` has class relative projectivity with
respect to every class `P` of left `R`-modules. -/
@[simp]
theorem LinearMap.hasClassRelProjectivity_id
    {P : ∀ (C : Type u) [AddCommGroup C] [Module R C], Prop} :
    (LinearMap.id : M →ₗ[R] M).HasClassRelProjectivity P :=
  fun _ _ _ _ ↦ LinearMap.isRelProjective_id

/-- An `R`-linear map `u : A →ₗ[R] M` is a `P`-precover if `P A` holds and `u` has class relative
projectivity with respect to `P`. -/
@[expose]
def LinearMap.IsPrecover (u : A →ₗ[R] M)
    (P : ∀ (C : Type u) [AddCommGroup C] [Module R C], Prop) : Prop :=
  P A ∧ u.HasClassRelProjectivity P

/-- Definitional expansion of `LinearMap.IsPrecover`. -/
theorem LinearMap.isPrecover_def (u : A →ₗ[R] M)
    (P : ∀ (C : Type u) [AddCommGroup C] [Module R C], Prop) :
    u.IsPrecover P = (P A ∧ u.HasClassRelProjectivity P) :=
  rfl

/-- Logical equivalence characterization of `LinearMap.IsPrecover`. -/
@[grind =]
theorem LinearMap.isPrecover_iff (u : A →ₗ[R] M)
    (P : ∀ (C : Type u) [AddCommGroup C] [Module R C], Prop) :
    u.IsPrecover P ↔ P A ∧ u.HasClassRelProjectivity P :=
  Iff.rfl

/-- The domain of a `P`-precover satisfies `P`. -/
theorem LinearMap.IsPrecover.prop {u : A →ₗ[R] M}
    {P : ∀ (C : Type u) [AddCommGroup C] [Module R C], Prop} (hu : u.IsPrecover P) :
    P A :=
  hu.1

/-- Every `P`-precover has class relative projectivity with respect to `P`. -/
theorem LinearMap.IsPrecover.hasClassRelProjectivity {u : A →ₗ[R] M}
    {P : ∀ (C : Type u) [AddCommGroup C] [Module R C], Prop} (hu : u.IsPrecover P) :
    u.HasClassRelProjectivity P :=
  hu.2

/-- Lifting a map from `C` satisfying `P C` along a `P`-precover. -/
theorem LinearMap.IsPrecover.exists_comp_eq {u : A →ₗ[R] M}
    {P : ∀ (C : Type u) [AddCommGroup C] [Module R C], Prop} (hu : u.IsPrecover P)
    {C : Type u} [AddCommGroup C] [Module R C] (hC : P C) (g : C →ₗ[R] M) :
    ∃ h : C →ₗ[R] A, u.comp h = g :=
  hu.2 hC g

/-- For every left `R`-module `A` satisfying `P A`, `LinearMap.id : A →ₗ[R] A` is a
`P`-precover. -/
@[simp]
theorem LinearMap.isPrecover_id {P : ∀ (C : Type u) [AddCommGroup C] [Module R C], Prop}
    (hA : P A) : (LinearMap.id : A →ₗ[R] A).IsPrecover P :=
  ⟨hA, LinearMap.hasClassRelProjectivity_id⟩

/-- An `R`-linear map `u : A →ₗ[R] M` is a `P`-cover if it is both a `P`-precover and right
minimal. -/
@[expose]
def LinearMap.IsCover (u : A →ₗ[R] M)
    (P : ∀ (C : Type u) [AddCommGroup C] [Module R C], Prop) : Prop :=
  u.IsPrecover P ∧ u.IsRightMinimal

/-- Definitional expansion of `LinearMap.IsCover`. -/
theorem LinearMap.isCover_def (u : A →ₗ[R] M)
    (P : ∀ (C : Type u) [AddCommGroup C] [Module R C], Prop) :
    u.IsCover P = (u.IsPrecover P ∧ u.IsRightMinimal) :=
  rfl

/-- Logical equivalence characterization of `LinearMap.IsCover`. -/
@[grind =]
theorem LinearMap.isCover_iff (u : A →ₗ[R] M)
    (P : ∀ (C : Type u) [AddCommGroup C] [Module R C], Prop) :
    u.IsCover P ↔ u.IsPrecover P ∧ u.IsRightMinimal :=
  Iff.rfl

/-- Every `P`-cover is a `P`-precover. -/
theorem LinearMap.IsCover.isPrecover {u : A →ₗ[R] M}
    {P : ∀ (C : Type u) [AddCommGroup C] [Module R C], Prop} (hu : u.IsCover P) :
    u.IsPrecover P :=
  hu.1

/-- The domain of a `P`-cover satisfies `P`. -/
theorem LinearMap.IsCover.prop {u : A →ₗ[R] M}
    {P : ∀ (C : Type u) [AddCommGroup C] [Module R C], Prop} (hu : u.IsCover P) :
    P A :=
  hu.1.1

/-- Every `P`-cover has class relative projectivity with respect to `P`. -/
theorem LinearMap.IsCover.hasClassRelProjectivity {u : A →ₗ[R] M}
    {P : ∀ (C : Type u) [AddCommGroup C] [Module R C], Prop} (hu : u.IsCover P) :
    u.HasClassRelProjectivity P :=
  hu.1.2

/-- Every `P`-cover is right minimal. -/
theorem LinearMap.IsCover.isRightMinimal {u : A →ₗ[R] M}
    {P : ∀ (C : Type u) [AddCommGroup C] [Module R C], Prop} (hu : u.IsCover P) :
    u.IsRightMinimal :=
  hu.2

/-- Lifting a map from `C` satisfying `P C` along a `P`-cover. -/
theorem LinearMap.IsCover.exists_comp_eq {u : A →ₗ[R] M}
    {P : ∀ (C : Type u) [AddCommGroup C] [Module R C], Prop} (hu : u.IsCover P)
    {C : Type u} [AddCommGroup C] [Module R C] (hC : P C) (g : C →ₗ[R] M) :
    ∃ h : C →ₗ[R] A, u.comp h = g :=
  hu.1.2 hC g

/-- For every left `R`-module `A` satisfying `P A`, `LinearMap.id : A →ₗ[R] A` is a
`P`-cover. -/
@[simp]
theorem LinearMap.isCover_id {P : ∀ (C : Type u) [AddCommGroup C] [Module R C], Prop}
    (hA : P A) : (LinearMap.id : A →ₗ[R] A).IsCover P :=
  ⟨LinearMap.isPrecover_id hA, LinearMap.isRightMinimal_id⟩

/-- Any `R`-linear map between the domains of two `P`-covers of `M` that commutes with the cover
maps is automatically bijective. -/
theorem LinearMap.IsCover.bijective_of_comp_eq
    {P : ∀ (C : Type u) [AddCommGroup C] [Module R C], Prop}
    {u : A →ₗ[R] M} {u' : A' →ₗ[R] M} (hu : u.IsCover P) (hu' : u'.IsCover P)
    {f : A →ₗ[R] A'} (hcomp : u'.comp f = u) : Function.Bijective f := by
  obtain ⟨g, hg⟩ := hu.hasClassRelProjectivity hu'.prop u'
  have hgf : Function.Bijective (g.comp f) :=
    hu.isRightMinimal (g.comp f) (by rw [← LinearMap.comp_assoc, hg, hcomp])
  have hfg : Function.Bijective (f.comp g) :=
    hu'.isRightMinimal (f.comp g) (by rw [← LinearMap.comp_assoc, hcomp, hg])
  exact ⟨Function.Injective.of_comp hgf.1, Function.Surjective.of_comp hfg.2⟩

/-- Uniqueness of `P`-covers up to isomorphism: any two `P`-covers `u : A →ₗ[R] M` and
`u' : A' →ₗ[R] M` of the same module `M` are intertwined by an `R`-linear isomorphism
`e : A ≃ₗ[R] A'` satisfying `u'.comp e.toLinearMap = u`. -/
theorem LinearMap.IsCover.exists_linearEquiv
    {P : ∀ (C : Type u) [AddCommGroup C] [Module R C], Prop}
    {u : A →ₗ[R] M} {u' : A' →ₗ[R] M} (hu : u.IsCover P) (hu' : u'.IsCover P) :
    ∃ e : A ≃ₗ[R] A', u'.comp e.toLinearMap = u := by
  obtain ⟨f, hf⟩ := hu'.hasClassRelProjectivity hu.prop u
  exact ⟨LinearEquiv.ofBijective f (hu.bijective_of_comp_eq hu' hf), hf⟩

end RelativeProjectivityAndCovers

/-! ### 2. Characterization of projective covers and functorial lifting -/

namespace TauCeti

section Characterization

universe u v w

/-- Every projective cover `π : P →ₗ[R] M` (over any semiring and across arbitrary universes)
is right minimal. -/
theorem IsProjectiveCover.isRightMinimal {R : Type u} {M : Type v} {P : Type w}
    [Semiring R] [AddCommGroup M] [Module R M] [AddCommGroup P] [Module R P]
    {π : P →ₗ[R] M} (hπ : IsProjectiveCover π) : π.IsRightMinimal :=
  fun _ hφ ↦ hπ.bijective_of_comp_eq hπ hφ

/-- Bridge between `TauCeti.IsProjectiveCover` and `LinearMap.IsCover`: for a projective left
`R`-module `P` in the same universe as `R`, an `R`-linear map `π : P →ₗ[R] M` is a projective
cover if and only if it is a cover with respect to the class of projective left `R`-modules. -/
theorem isProjectiveCover_iff_isCover {R M P : Type u} [Ring R]
    [AddCommGroup M] [Module R M] [AddCommGroup P] [Module R P] [Module.Projective R P]
    {π : P →ₗ[R] M} :
    IsProjectiveCover π ↔ π.IsCover (fun C _ _ ↦ Module.Projective R C) := by
  constructor
  · intro hcov
    refine ⟨⟨‹_›, fun C _ _ _ ↦ Module.Projective.isRelProjective hcov.surjective⟩,
      hcov.isRightMinimal⟩
  · intro hcov
    have hsurj : Function.Surjective π := fun m ↦ by
      obtain ⟨h, hh⟩ := hcov.exists_comp_eq (C := R) (Module.Projective.of_free)
        (LinearMap.toSpanSingleton R M m)
      exact ⟨h 1, by simpa using DFunLike.congr_fun hh 1⟩
    have hsuper : IsSuperfluous (LinearMap.ker π) := by
      rw [isSuperfluous_iff]
      intro L hL
      have hπL : Function.Surjective (π ∘ₗ L.subtype) := fun m ↦ by
        obtain ⟨x, rfl⟩ := hsurj m
        have hx : x ∈ LinearMap.ker π ⊔ L := hL ▸ Submodule.mem_top
        obtain ⟨k, hk, l, hl, hkl⟩ := Submodule.mem_sup.mp hx
        refine ⟨⟨l, hl⟩, ?_⟩
        simp only [LinearMap.comp_apply, Submodule.coe_subtype]
        rw [← hkl, map_add, LinearMap.mem_ker.mp hk, zero_add]
      obtain ⟨g, hg⟩ := Module.projective_lifting_property (π ∘ₗ L.subtype) π hπL
      have hbij : Function.Bijective (L.subtype.comp g) :=
        hcov.isRightMinimal (L.subtype.comp g) (by rw [← LinearMap.comp_assoc]; exact hg)
      refine eq_top_iff.mpr fun x _ ↦ ?_
      obtain ⟨y, hy⟩ := hbij.2 x
      exact hy ▸ (g y).2
    exact ⟨‹_›, hsurj, hsuper⟩

end Characterization

section Functoriality

/-- **Functorial lifting along projective covers**: any `R`-linear map `f : M →ₗ[R] N` lifts to
an `R`-linear map `ftilde : PM →ₗ[R] PN` between given projective covers of `M` and `N`
satisfying `πN ∘ₗ ftilde = f ∘ₗ πM`. -/
theorem IsProjectiveCover.exists_lift {R : Type*} {M : Type*} {N : Type*}
    {PM : Type*} {PN : Type*} [Semiring R]
    [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N]
    [AddCommMonoid PM] [Module R PM] [AddCommMonoid PN] [Module R PN]
    {πM : PM →ₗ[R] M} {πN : PN →ₗ[R] N}
    (hπM : IsProjectiveCover πM) (hπN : IsProjectiveCover πN) (f : M →ₗ[R] N) :
    ∃ ftilde : PM →ₗ[R] PN, πN ∘ₗ ftilde = f ∘ₗ πM := by
  have := hπM.projective
  exact Module.projective_lifting_property πN (f ∘ₗ πM) hπN.surjective

/-- Any `R`-linear lift `g : PM →ₗ[R] PN` of a surjective `R`-linear map `f : M →ₗ[R] N`
between projective covers (`πN ∘ₗ g = f ∘ₗ πM`) is surjective. -/
theorem IsProjectiveCover.surjective_of_comp_eq {R : Type*} {M : Type*} {N : Type*}
    {PM : Type*} {PN : Type*} [Semiring R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    [AddCommGroup PM] [Module R PM] [AddCommGroup PN] [Module R PN]
    {πM : PM →ₗ[R] M} {πN : PN →ₗ[R] N}
    (hπM : IsProjectiveCover πM) (hπN : IsProjectiveCover πN)
    {f : M →ₗ[R] N} (hf : Function.Surjective f)
    {g : PM →ₗ[R] PN} (hcomp : πN ∘ₗ g = f ∘ₗ πM) : Function.Surjective g :=
  hπN.isSuperfluous_ker.surjective_of_surjective_comp
    (by rw [hcomp]; exact hf.comp hπM.surjective)

/-- Any `R`-linear lift `g : PM →ₗ[R] PN` of a bijective `R`-linear map `f : M →ₗ[R] N`
between projective covers (`πN ∘ₗ g = f ∘ₗ πM`) is bijective. -/
theorem IsProjectiveCover.bijective_of_comp_eq_of_bijective {R : Type*} {M : Type*} {N : Type*}
    {PM : Type*} {PN : Type*} [Semiring R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    [AddCommGroup PM] [Module R PM] [AddCommGroup PN] [Module R PN]
    {πM : PM →ₗ[R] M} {πN : PN →ₗ[R] N}
    (hπM : IsProjectiveCover πM) (hπN : IsProjectiveCover πN)
    {f : M →ₗ[R] N} (hf : Function.Bijective f)
    {g : PM →ₗ[R] PN} (hcomp : πN ∘ₗ g = f ∘ₗ πM) : Function.Bijective g := by
  let e : M ≃ₗ[R] N := LinearEquiv.ofBijective f hf
  have hπN' : IsProjectiveCover (e.symm.toLinearMap ∘ₗ πN) :=
    hπN.comp e.symm.surjective (by rw [e.symm.ker]; exact isSuperfluous_bot)
  refine hπM.bijective_of_comp_eq hπN' (LinearMap.ext fun x ↦ ?_)
  simpa [LinearMap.comp_apply, e] using congrArg e.symm (DFunLike.congr_fun hcomp x)

end Functoriality

end TauCeti

/-! ### 3. Non-vacuity and separation witnesses -/

section Witnesses

universe u

/-- Whenever `M` is a nontrivial left `R`-module, the first-factor projection
`LinearMap.fst R M M : M × M →ₗ[R] M` is not right minimal. -/
theorem LinearMap.not_isRightMinimal_fst_of_nontrivial {R : Type*} {M : Type*} [Semiring R]
    [AddCommMonoid M] [Module R M] [Nontrivial M] :
    ¬ (LinearMap.fst R M M).IsRightMinimal := by
  intro hmin
  let φ : (M × M) →ₗ[R] (M × M) := (LinearMap.inl R M M).comp (LinearMap.fst R M M)
  have hφ : (LinearMap.fst R M M).comp φ = LinearMap.fst R M M := by
    ext x <;> simp [φ]
  have hbij := hmin φ hφ
  obtain ⟨m, hm⟩ := exists_ne (0 : M)
  have heq : ((0 : M), m) = ((0 : M), (0 : M)) := hbij.1 (by simp [φ])
  exact hm (Prod.mk.inj heq).2

/-- Whenever `M` is a nontrivial left `R`-module, `LinearMap.fst R M M` is not a `P`-cover for
any class `P` of left `R`-modules. -/
theorem LinearMap.not_isCover_fst_of_nontrivial {R M : Type u} [Ring R] [AddCommGroup M]
    [Module R M] [Nontrivial M] {P : ∀ (C : Type u) [AddCommGroup C] [Module R C], Prop} :
    ¬ (LinearMap.fst R M M).IsCover P :=
  fun hu ↦ LinearMap.not_isRightMinimal_fst_of_nontrivial hu.isRightMinimal

/-- Over `ℚ`, the identity map `LinearMap.id : ℚ →ₗ[ℚ] ℚ` is a projective cover in the
`LinearMap.IsCover` sense. -/
theorem LinearMap.isCover_id_rat :
    (LinearMap.id : ℚ →ₗ[ℚ] ℚ).IsCover (fun C _ _ ↦ Module.Projective ℚ C) :=
  LinearMap.isCover_id (inferInstance : Module.Projective ℚ ℚ)

/-- Over `ℚ`, the first projection `LinearMap.fst ℚ ℚ ℚ : ℚ × ℚ →ₗ[ℚ] ℚ` is a projective
precover. -/
theorem LinearMap.isPrecover_fst_rat :
    (LinearMap.fst ℚ ℚ ℚ).IsPrecover (fun C _ _ ↦ Module.Projective ℚ C) :=
  ⟨inferInstance, fun _ _ _ _ g ↦ ⟨(LinearMap.inl ℚ ℚ ℚ).comp g, by ext; simp⟩⟩

/-- Over `ℚ`, the first projection `LinearMap.fst ℚ ℚ ℚ : ℚ × ℚ →ₗ[ℚ] ℚ` is not right minimal. -/
theorem LinearMap.not_isRightMinimal_fst_rat : ¬ (LinearMap.fst ℚ ℚ ℚ).IsRightMinimal :=
  LinearMap.not_isRightMinimal_fst_of_nontrivial

/-- Over `ℚ`, the first projection `LinearMap.fst ℚ ℚ ℚ : ℚ × ℚ →ₗ[ℚ] ℚ` is a projective
precover that is not a projective cover. -/
theorem LinearMap.not_isCover_fst_rat :
    ¬ (LinearMap.fst ℚ ℚ ℚ).IsCover (fun C _ _ ↦ Module.Projective ℚ C) :=
  LinearMap.not_isCover_fst_of_nontrivial

end Witnesses
