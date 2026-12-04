module

public import PaperLib.RingTheory.OreLocalization.UniformDimension
public import Mathlib.Algebra.MvPolynomial.Basic
public import TauCeti.Algebra.Module.Injective.Envelope.Basic
public import TauCeti.RingTheory.KrullSchmidt.Indecomposable

import PaperLib.RingTheory.LocalRing.Noncommutative
import PaperLib.RingTheory.QuasiFrobenius.BassPapp
import TauCeti.Algebra.Module.Injective.Envelope.Existence

/-!
# Uniform Modules and the Bass–Papp Theorem

This module develops the lattice theory of uniform modules over semirings and rings (extending
`Module.IsUniform` from `PaperLib.RingTheory.OreLocalization.UniformDimension`), characterizes
units and the unique maximal ideal of the endomorphism ring of a uniform injective module, proves
the full Bass–Papp equivalence characterizing left Noetherian rings via direct sums of Baer and
injective modules (combining the forward implications from
`PaperLib.RingTheory.QuasiFrobenius.BassPapp` with the countable-direct-sum converse), and
provides domain-authentic positive and negative witnesses:

1. **Uniform modules** (`Module.IsUniform`): a module `M` over a semiring `R` is uniform when it is
   nontrivial and every nonzero submodule is essential (`TauCeti.IsEssential`), equivalently when
   any two nonzero submodules intersect nontrivially. Uniformity transfers across semilinear
   equivalences and essential monomorphisms (`TauCeti.IsEssential.isUniform_iff`), implies
   indecomposability (`Module.IsUniform.isIndecomposableModule`), holds for simple modules, and on
   injective modules over any ring is equivalent both to indecomposability and to having a local
   endomorphism ring (`Module.IsUniform.isLocalRing_end`,
   `Module.Injective.isIndecomposableModule_iff_isUniform`), whose units are the endomorphisms with
   trivial kernel (`Module.IsUniform.isUnit_end_iff_ker_eq_bot`) and whose unique maximal ideal
   `Ring.jacobson (Module.End R Q)` consists of endomorphisms with nonzero kernel
   (`Module.IsUniform.mem_jacobson_end_iff`, `Module.IsUniform.existsUnique_isMaximal_ideal_end`).
2. **The Bass–Papp theorem** (`Module.isNoetherianRing_tfae`): over a left Noetherian ring `R`,
   every indexed direct sum (`Π₀ i, E i`, `⨁ i, E i`, `ι →₀ M`) of Baer or injective `R`-modules is
   Baer or injective (`PaperLib.RingTheory.QuasiFrobenius.BassPapp`); conversely, if countable
   direct sums of injective (or Baer) left `R`-modules in `R`'s universe are injective (or Baer),
   then `R` is left Noetherian.
3. **Domain-authentic witnesses** over `ℤ` and `MvPolynomial ℕ ℚ`: commutative integral domains as
   uniform self-modules (`Module.IsUniform.of_isDomain`), `ℤ` as a uniform non-injective `ℤ`-module,
   `ℤ × ℤ` as a nontrivial non-uniform `ℤ`-module, and failure of countable injective direct sums
   over the non-Noetherian polynomial ring `MvPolynomial ℕ ℚ`.

## Main declarations

* `Module.IsUniform.submodule`, `Module.isUniform_coe_iff`, `Module.IsUniform.of_linearEquiv`,
  `LinearEquiv.isUniform_iff`, `Module.IsUniform.isIndecomposableModule`,
  `Module.IsUniform.of_isSimpleModule`, `TauCeti.isEssential_range_comp_iff`,
  `TauCeti.IsEssential.isUniform_iff`, `TauCeti.IsInjectiveEnvelope.isUniform_iff`,
  `Module.Injective.isUniform_of_isIndecomposableModule`,
  `Module.Injective.isIndecomposableModule_iff_isUniform`,
  `Module.IsUniform.isUnit_end_iff_ker_eq_bot`, `Module.IsUniform.mem_nonunits_end_iff`,
  `Module.IsUniform.isLocalRing_end`, `Module.IsUniform.isMaximal_jacobson_end`,
  `Module.IsUniform.isMaximal_ideal_end_iff`, `Module.IsUniform.existsUnique_isMaximal_ideal_end`,
  `Module.IsUniform.mem_jacobson_end_iff`, `Module.IsUniform.coe_jacobson_end`,
  `Module.Injective.isUniform_iff_isLocalRing_end`,
  `Module.Injective.isIndecomposableModule_iff_isLocalRing_end`.
* `Module.isNoetherianRing_tfae`, `Module.isNoetherianRing_iff_forall_injective_directSum`,
  `Module.isNoetherianRing_iff_forall_baer_directSum`.
* `Module.IsUniform.of_isDomain`, `Module.not_injective_int`,
  `Module.not_isNoetherianRing_mvPolynomial_nat_rat`,
  `Module.exists_injective_not_injective_directSum_mvPolynomial`.
-/

@[expose] public section

open scoped DirectSum

universe u v w

/-! ### Section 1: Uniform Modules -/

namespace Module

section UniformSemiring

variable {R : Type u} {M : Type v} [Semiring R] [AddCommMonoid M] [Module R M]

/-- In a uniform module, any two nonzero submodules have nonzero intersection. -/
theorem IsUniform.inf_ne_bot [IsUniform R M] {N P : Submodule R M} (hN : N ≠ ⊥) (hP : P ≠ ⊥) :
    N ⊓ P ≠ ⊥ :=
  fun h ↦ hP (TauCeti.isEssential_iff.mp (IsUniform.isEssential_of_ne_bot hN) P h)

/-- In a uniform module, a submodule is essential if and only if it is nonzero. -/
theorem IsUniform.isEssential_iff_ne_bot [IsUniform R M] {N : Submodule R M} :
    TauCeti.IsEssential N ↔ N ≠ ⊥ := by
  have : Nontrivial M := IsUniform.nontrivial (R := R) (M := M)
  exact ⟨TauCeti.IsEssential.ne_bot, fun h ↦ IsUniform.isEssential_of_ne_bot h⟩

/-- No subsingleton (zero) module is uniform. -/
theorem not_isUniform_of_subsingleton [Subsingleton M] : ¬ IsUniform R M :=
  fun h ↦ not_nontrivial M h.nontrivial

private lemma map_ne_bot_of_injective {N : Type*} [AddCommMonoid N] [Module R N]
    {f : M →ₗ[R] N} (hf : Function.Injective f) {P : Submodule R M} (hP : P ≠ ⊥) :
    P.map f ≠ ⊥ := by
  obtain ⟨x, hxP, hx0⟩ := (Submodule.ne_bot_iff P).mp hP
  exact (Submodule.ne_bot_iff _).mpr
    ⟨f x, Submodule.mem_map_of_mem hxP, fun hfx ↦ hx0 (hf (hfx.trans f.map_zero.symm))⟩

/-- Every nonzero submodule of a uniform module is uniform. -/
theorem IsUniform.submodule [IsUniform R M] {N : Submodule R M} (hN : N ≠ ⊥) :
    IsUniform R N := by
  rw [isUniform_iff_inf_ne_bot]
  refine ⟨Submodule.nontrivial_iff_ne_bot.mpr hN, fun P Q hP hQ hPQ ↦ ?_⟩
  apply IsUniform.inf_ne_bot (map_ne_bot_of_injective N.injective_subtype hP)
    (map_ne_bot_of_injective N.injective_subtype hQ)
  rw [← Submodule.map_inf N.subtype N.injective_subtype, hPQ, Submodule.map_bot]

/-- **Submodule uniformity in the ambient lattice.** A submodule `P` of `M` is uniform as an
`R`-module if and only if `P ≠ ⊥` and any two nonzero submodules of `M` contained in `P` meet
nontrivially. -/
theorem isUniform_coe_iff {P : Submodule R M} :
    IsUniform R P ↔
      P ≠ ⊥ ∧ ∀ N Q : Submodule R M, N ≤ P → Q ≤ P → N ≠ ⊥ → Q ≠ ⊥ → N ⊓ Q ≠ ⊥ := by
  rw [isUniform_iff_inf_ne_bot, Submodule.nontrivial_iff_ne_bot]
  refine and_congr_right fun _ ↦ ⟨fun h N Q hN hQ hN0 hQ0 hNQ ↦ ?_, fun h N' Q' hN' hQ' hN'Q' ↦ ?_⟩
  · have hN' : P.mapIic.symm ⟨N, hN⟩ ≠ ⊥ := fun h0 ↦
      hN0 (congrArg Subtype.val ((P.mapIic.symm.injective.eq_iff' P.mapIic.symm.map_bot).mp h0))
    have hQ' : P.mapIic.symm ⟨Q, hQ⟩ ≠ ⊥ := fun h0 ↦
      hQ0 (congrArg Subtype.val ((P.mapIic.symm.injective.eq_iff' P.mapIic.symm.map_bot).mp h0))
    refine h hN' hQ' ?_
    rw [← P.mapIic.symm.map_inf]
    exact (P.mapIic.symm.injective.eq_iff' P.mapIic.symm.map_bot).mpr (Subtype.ext hNQ)
  · apply h (N'.map P.subtype) (Q'.map P.subtype) (Submodule.map_subtype_le P N')
      (Submodule.map_subtype_le P Q') (map_ne_bot_of_injective P.injective_subtype hN')
      (map_ne_bot_of_injective P.injective_subtype hQ')
    rw [← Submodule.map_inf P.subtype P.injective_subtype, hN'Q', Submodule.map_bot]

/-- Uniformity transfers along any semilinear equivalence over mutually inverse ring
homomorphisms. -/
theorem IsUniform.of_linearEquiv {R₂ : Type*} [Semiring R₂] {σ : R →+* R₂} {τ : R₂ →+* R}
    [RingHomInvPair σ τ] [RingHomInvPair τ σ] {M₂ : Type*} [AddCommMonoid M₂] [Module R₂ M₂]
    (h : IsUniform R M) (e : M ≃ₛₗ[σ] M₂) : IsUniform R₂ M₂ := by
  have : Nontrivial M := h.nontrivial
  rw [isUniform_iff_inf_ne_bot] at h ⊢
  let iso := Submodule.orderIsoMapComap e
  refine ⟨e.symm.toEquiv.nontrivial, fun N P hN hP hNP ↦ ?_⟩
  have hN' : iso.symm N ≠ ⊥ :=
    fun h0 ↦ hN ((iso.symm.injective.eq_iff' iso.symm.map_bot).mp h0)
  have hP' : iso.symm P ≠ ⊥ :=
    fun h0 ↦ hP ((iso.symm.injective.eq_iff' iso.symm.map_bot).mp h0)
  refine h.2 hN' hP' ?_
  rw [← iso.symm.map_inf, hNP, iso.symm.map_bot]

/-- Linearly equivalent modules over the same semiring simultaneously satisfy or fail uniformity. -/
theorem _root_.LinearEquiv.isUniform_iff {M₂ : Type*} [AddCommMonoid M₂] [Module R M₂]
    (e : M ≃ₗ[R] M₂) : IsUniform R M ↔ IsUniform R M₂ :=
  ⟨fun h ↦ h.of_linearEquiv e, fun h ↦ h.of_linearEquiv e.symm⟩

/-- Every uniform module is indecomposable (`TauCeti.IsIndecomposableModule`): no two nonzero
submodules can be disjoint. -/
theorem IsUniform.isIndecomposableModule [IsUniform R M] : TauCeti.IsIndecomposableModule R M := by
  have : Nontrivial M := IsUniform.nontrivial (R := R) (M := M)
  refine TauCeti.isIndecomposableModule_of_forall_isCompl fun N P hNP ↦ ?_
  by_contra! h
  exact IsUniform.inf_ne_bot h.1 h.2 hNP.inf_eq_bot

/-- **Essentiality of composite ranges.** For a linear map `f : M →ₗ[R] N` and an injective linear
map `g : N →ₗ[R] P` over a semiring `R`, `LinearMap.range (g ∘ₗ f)` is essential in `P` if and only
if `LinearMap.range f` is essential in `N` and `LinearMap.range g` is essential in `P`. -/
theorem _root_.TauCeti.isEssential_range_comp_iff {N : Type w} {P : Type*} [AddCommMonoid N]
    [Module R N] [AddCommMonoid P] [Module R P] {f : M →ₗ[R] N} {g : N →ₗ[R] P}
    (hg : Function.Injective g) :
    TauCeti.IsEssential (LinearMap.range (g ∘ₗ f)) ↔
      TauCeti.IsEssential (LinearMap.range f) ∧ TauCeti.IsEssential (LinearMap.range g) := by
  refine ⟨fun h ↦ ⟨?_, h.mono ((LinearMap.range_comp f g).le.trans LinearMap.map_le_range)⟩,
    fun h ↦ LinearMap.range_comp f g ▸ h.1.map hg h.2⟩
  have hcomap := h.comap g
  rwa [LinearMap.range_comp, Submodule.comap_map_eq_of_injective hg] at hcomap

/-- **Essential-extension invariance of uniformity.** Along an injective linear map with essential
range, the domain is uniform if and only if the codomain is uniform. -/
theorem _root_.TauCeti.IsEssential.isUniform_iff {N : Type w} [AddCommMonoid N] [Module R N]
    {f : M →ₗ[R] N} (hrange : TauCeti.IsEssential (LinearMap.range f))
    (hf : Function.Injective f) : IsUniform R M ↔ IsUniform R N := by
  constructor
  · intro hM
    have : Nontrivial M := hM.nontrivial
    obtain ⟨m, hm⟩ := exists_ne (0 : M)
    refine ⟨⟨⟨f m, 0, fun h ↦ hm (hf (h.trans f.map_zero.symm))⟩⟩, fun {K} hK ↦ ?_⟩
    have hrangeK : LinearMap.range f ⊓ K ≠ ⊥ :=
      fun h ↦ hK (TauCeti.isEssential_iff.mp hrange K h)
    obtain ⟨y, ⟨⟨x, rfl⟩, hxK⟩, hy0⟩ := (Submodule.ne_bot_iff _).mp hrangeK
    have hcomap : K.comap f ≠ ⊥ := (Submodule.ne_bot_iff _).mpr
      ⟨x, hxK, fun hx0 ↦ hy0 (by rw [hx0, map_zero])⟩
    exact ((hM.isEssential_of_ne_bot hcomap).map hf hrange).mono (Submodule.map_comap_le f K)
  · intro hN
    have : Nontrivial N := hN.nontrivial
    have hntM : Nontrivial M := by
      by_contra hsub
      rw [not_nontrivial_iff_subsingleton] at hsub
      have hbot : LinearMap.range f = ⊥ := (Submodule.eq_bot_iff _).mpr fun y ⟨x, hx⟩ ↦ by
        rw [← hx, Subsingleton.elim x 0, map_zero]
      exact TauCeti.not_isEssential_bot (hbot ▸ hrange)
    refine ⟨hntM, fun {P} hP ↦ ?_⟩
    have hess := (hN.isEssential_of_ne_bot (map_ne_bot_of_injective hf hP)).comap f
    rwa [Submodule.comap_map_eq_of_injective hf P] at hess

end UniformSemiring

section UniformRing

variable {R : Type u} {M : Type v} {Q : Type w} [Ring R] [AddCommGroup M] [Module R M]
  [AddCommGroup Q] [Module R Q]

/-- Every simple module over a ring is uniform: its only nonzero submodule is `⊤`, which is
essential. -/
instance IsUniform.of_isSimpleModule [IsSimpleModule R M] : IsUniform R M where
  nontrivial := IsSimpleModule.nontrivial R M
  isEssential_of_ne_bot {N} hN := by
    rcases IsSimpleOrder.eq_bot_or_eq_top N with rfl | rfl
    · exact False.elim (hN rfl)
    · exact TauCeti.isEssential_top

/-- **Uniformity across injective envelopes.** For any injective envelope `f : M →ₗ[R] Q`, `M` is
uniform if and only if `Q` is uniform. -/
theorem _root_.TauCeti.IsInjectiveEnvelope.isUniform_iff {f : M →ₗ[R] Q}
    (hf : TauCeti.IsInjectiveEnvelope f) : IsUniform R M ↔ IsUniform R Q :=
  hf.isEssential_range.isUniform_iff hf.injective

private lemma bijective_of_leftInverse_into_indecomposable {P : Type*} [AddCommGroup P]
    [Module R P] [Nontrivial P] (hQ : TauCeti.IsIndecomposableModule R Q)
    {f : P →ₗ[R] Q} {g : Q →ₗ[R] P} (hfg : ∀ x, g (f x) = x) : Function.Bijective f :=
  hQ.bijective_of_bijective_comp (g := g)
    ⟨fun x y hxy ↦ by simpa [hfg] using hxy, fun x ↦ ⟨x, hfg x⟩⟩

/-- Every indecomposable injective module over a ring is uniform: any nonzero submodule `N` admits
an injective envelope `P ≤ Q` inside `Q`, which splits off as a nonzero direct summand of `Q` and
hence equals `⊤`. -/
theorem Injective.isUniform_of_isIndecomposableModule [Injective R Q]
    (hQ : TauCeti.IsIndecomposableModule R Q) : IsUniform R Q := by
  refine ⟨hQ.nontrivial, fun {N} hN ↦ ?_⟩
  obtain ⟨P, hNP, hPenv⟩ := N.subtype.exists_isInjectiveEnvelope_submodule N.injective_subtype
  have hNrange : LinearMap.range N.subtype = N := Submodule.range_subtype N
  have hPne : P ≠ ⊥ := fun hP0 ↦ hN (le_bot_iff.mp (hNrange ▸ hNP.trans hP0.le))
  have : Nontrivial P := Submodule.nontrivial_iff_ne_bot.mpr hPne
  obtain ⟨r, hr⟩ := hPenv.moduleInjective.out P.subtype P.injective_subtype LinearMap.id
  have hbij : Function.Bijective P.subtype :=
    bijective_of_leftInverse_into_indecomposable hQ hr
  have hrangeP : TauCeti.IsEssential (LinearMap.range P.subtype) := by
    rw [LinearMap.range_eq_top.mpr hbij.2]
    exact TauCeti.isEssential_top
  have hcomp_eq : P.subtype ∘ₗ N.subtype.codRestrict P (fun x ↦ hNP ⟨x, rfl⟩) = N.subtype :=
    LinearMap.ext fun _ ↦ rfl
  have hess := hPenv.isEssential_range.map P.injective_subtype hrangeP
  rwa [← LinearMap.range_comp, hcomp_eq, Submodule.range_subtype] at hess

/-- For an injective module over any ring, indecomposability is equivalent to uniformity. -/
theorem Injective.isIndecomposableModule_iff_isUniform [Injective R Q] :
    TauCeti.IsIndecomposableModule R Q ↔ IsUniform R Q :=
  ⟨Injective.isUniform_of_isIndecomposableModule, fun h ↦ h.isIndecomposableModule⟩

/-- **Unit criterion for endomorphisms of a uniform injective module.** Over any ring `R`, an
endomorphism `φ` of a uniform injective `R`-module `Q` is a unit of `Module.End R Q` if and only if
`LinearMap.ker φ = ⊥`: an injective endomorphism splits by injectivity of `Q` and is therefore
bijective by indecomposability of `Q`. -/
theorem IsUniform.isUnit_end_iff_ker_eq_bot [Injective R Q] [IsUniform R Q]
    (φ : Module.End R Q) : IsUnit φ ↔ LinearMap.ker φ = ⊥ := by
  refine ⟨fun h ↦ LinearMap.ker_eq_bot.mpr ((Module.End.isUnit_iff φ).mp h).1, fun hker ↦ ?_⟩
  have : Nontrivial Q := IsUniform.nontrivial (R := R) (M := Q)
  obtain ⟨σ, hσ⟩ := Injective.out φ (LinearMap.ker_eq_bot.mp hker) LinearMap.id
  exact (Module.End.isUnit_iff φ).mpr
    (bijective_of_leftInverse_into_indecomposable IsUniform.isIndecomposableModule hσ)

/-- An endomorphism of a uniform injective module over a ring is a nonunit if and only if its
kernel is nonzero. -/
theorem IsUniform.mem_nonunits_end_iff [Injective R Q] [IsUniform R Q]
    (φ : Module.End R Q) : φ ∈ nonunits (Module.End R Q) ↔ LinearMap.ker φ ≠ ⊥ := by
  rw [mem_nonunits_iff, IsUniform.isUnit_end_iff_ker_eq_bot]

/-- **The endomorphism ring of a uniform injective module is local.** For any endomorphism `φ`,
either `ker φ = ⊥` (making `φ` a unit) or `ker (1 - φ) = ⊥` (making `1 - φ` a unit), since
`ker φ ⊓ ker (1 - φ) = ⊥`. -/
theorem IsUniform.isLocalRing_end [Injective R Q] [IsUniform R Q] :
    IsLocalRing (Module.End R Q) := by
  have : Nontrivial Q := IsUniform.nontrivial (R := R) (M := Q)
  refine IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun φ ↦ ?_
  by_cases hker : LinearMap.ker φ = ⊥
  · exact Or.inl ((IsUniform.isUnit_end_iff_ker_eq_bot φ).mpr hker)
  · refine Or.inr ((IsUniform.isUnit_end_iff_ker_eq_bot (1 - φ)).mpr ?_)
    by_contra hker'
    refine IsUniform.inf_ne_bot hker hker' ((Submodule.eq_bot_iff _).mpr fun x ⟨hx1, hx2⟩ ↦ ?_)
    have h1 : φ x = 0 := LinearMap.mem_ker.mp hx1
    have h2 : x - φ x = 0 := by simpa [LinearMap.sub_apply] using LinearMap.mem_ker.mp hx2
    rwa [h1, sub_zero] at h2

/-- The Jacobson radical `Ring.jacobson (Module.End R Q)` of the endomorphism ring of a uniform
injective module is a maximal (and two-sided) ideal. -/
theorem IsUniform.isMaximal_jacobson_end [Injective R Q] [IsUniform R Q] :
    (Ring.jacobson (Module.End R Q)).IsMaximal :=
  have := IsUniform.isLocalRing_end (R := R) (Q := Q)
  IsLocalRing.instIsMaximalJacobson

/-- An ideal of `Module.End R Q` for a uniform injective module `Q` is maximal if and only if it
coincides with `Ring.jacobson (Module.End R Q)`. -/
theorem IsUniform.isMaximal_ideal_end_iff [Injective R Q] [IsUniform R Q]
    {M : Ideal (Module.End R Q)} :
    M.IsMaximal ↔ M = Ring.jacobson (Module.End R Q) :=
  have := IsUniform.isLocalRing_end (R := R) (Q := Q)
  IsLocalRing.isMaximal_leftIdeal_iff_eq_jacobson

/-- For a uniform injective module `Q` over any ring `R`, `Module.End R Q` has a unique maximal
ideal (namely the two-sided ideal `Ring.jacobson (Module.End R Q)`). -/
theorem IsUniform.existsUnique_isMaximal_ideal_end [Injective R Q] [IsUniform R Q] :
    ∃! M : Ideal (Module.End R Q), M.IsMaximal :=
  have := IsUniform.isLocalRing_end (R := R) (Q := Q)
  IsLocalRing.existsUnique_isMaximal_leftIdeal _

/-- **Unique maximal ideal of `Module.End R Q` via nonzero kernels.** For a uniform injective
`R`-module `Q`, an endomorphism `φ` lies in the unique maximal ideal
`Ring.jacobson (Module.End R Q)` if and only if `LinearMap.ker φ ≠ ⊥`. -/
theorem IsUniform.mem_jacobson_end_iff [Injective R Q] [IsUniform R Q]
    (φ : Module.End R Q) : φ ∈ Ring.jacobson (Module.End R Q) ↔ LinearMap.ker φ ≠ ⊥ :=
  have := IsUniform.isLocalRing_end (R := R) (Q := Q)
  TauCeti.IsLocalRing.mem_jacobson_iff_not_isUnit.trans (IsUniform.isUnit_end_iff_ker_eq_bot φ).not

/-- Carrier set of the unique maximal ideal `Ring.jacobson (Module.End R Q)` of a uniform injective
module `Q`: `{φ : Module.End R Q | LinearMap.ker φ ≠ ⊥}`. -/
theorem IsUniform.coe_jacobson_end [Injective R Q] [IsUniform R Q] :
    (Ring.jacobson (Module.End R Q) : Set (Module.End R Q)) =
      {φ : Module.End R Q | LinearMap.ker φ ≠ ⊥} :=
  have := IsUniform.isLocalRing_end (R := R) (Q := Q)
  (IsLocalRing.coe_jacobson_eq_nonunits _).trans (Set.ext IsUniform.mem_nonunits_end_iff)

/-- For an injective module over any ring, uniformity is equivalent to having a local endomorphism
ring. -/
theorem Injective.isUniform_iff_isLocalRing_end [Injective R Q] :
    IsUniform R Q ↔ IsLocalRing (Module.End R Q) :=
  ⟨fun _ ↦ IsUniform.isLocalRing_end, fun _ ↦
    Injective.isUniform_of_isIndecomposableModule TauCeti.isIndecomposableModule_of_isLocalRing_end⟩

/-- For an injective module over any ring, indecomposability is equivalent to having a local
endomorphism ring. -/
theorem Injective.isIndecomposableModule_iff_isLocalRing_end [Injective R Q] :
    TauCeti.IsIndecomposableModule R Q ↔ IsLocalRing (Module.End R Q) :=
  Injective.isIndecomposableModule_iff_isUniform.trans Injective.isUniform_iff_isLocalRing_end

end UniformRing

/-! ### Section 2: The Bass–Papp Theorem -/

section BassPappConverse

variable {R : Type u} [Ring R]

variable (R) in
/-- **The Bass–Papp theorem (`List.TFAE`).** For a ring `R : Type u`, the following are equivalent:
1. `R` is a left Noetherian ring (`IsNoetherianRing R`);
2. every `Type u`-indexed direct sum of Baer left `R`-modules in `Type u` is Baer;
3. every `Type u`-indexed direct sum of injective left `R`-modules in `Type u` is injective;
4. every `ℕ`-indexed direct sum of injective left `R`-modules in `Type u` is injective;
5. every `ℕ`-indexed direct sum of Baer left `R`-modules in `Type u` is Baer. -/
theorem isNoetherianRing_tfae :
    List.TFAE
      [IsNoetherianRing R,
       ∀ (ι : Type u) (E : ι → Type u) [∀ i, AddCommGroup (E i)] [∀ i, Module R (E i)],
         (∀ i, Baer R (E i)) → Baer R (⨁ i, E i),
       ∀ (ι : Type u) (E : ι → Type u) [∀ i, AddCommGroup (E i)] [∀ i, Module R (E i)]
         [∀ i, Injective R (E i)], Injective R (⨁ i, E i),
       ∀ (E : ℕ → Type u) [∀ n, AddCommGroup (E n)] [∀ n, Module R (E n)]
         [∀ n, Injective R (E n)], Injective R (⨁ n, E n),
       ∀ (E : ℕ → Type u) [∀ n, AddCommGroup (E n)] [∀ n, Module R (E n)],
         (∀ n, Baer R (E n)) → Baer R (⨁ n, E n)] := by
  tfae_have 1 → 2 := fun h _ _ _ _ hE ↦ @Baer.directSum R _ h _ _ _ _ hE
  tfae_have 2 → 3 := fun h ι E _ _ hE ↦
    (h ι E fun i ↦ Baer.of_injective (hE i)).injective
  tfae_have 3 → 4 := fun h E _ _ hE ↦ by
    let E' : ULift.{u} ℕ → Type u := fun k ↦ E k.down
    have : ∀ k, Injective R (E' k) := fun k ↦ hE k.down
    have hinj : Injective R (⨁ k, E' k) := h (ULift.{u} ℕ) E'
    let e : (⨁ k : ULift.{u} ℕ, E' k) ≃ₗ[R] (⨁ n : ℕ, E n) :=
      DirectSum.lequivCongrLeft R Equiv.ulift
    exact (Baer.of_equiv e (Baer.of_injective hinj)).injective
  tfae_have 4 → 1 := fun h ↦
    Ring.isNoetherianRing_of_forall_nat_dfinsupp_injective fun E _ _ hE ↦ @h E _ _ hE
  tfae_have 1 → 5 := fun h _ _ _ hE ↦ @Baer.directSum R _ h _ _ _ _ hE
  tfae_have 5 → 1 := fun h ↦ Ring.isNoetherianRing_of_forall_nat_dfinsupp_baer h
  tfae_finish

variable (R) in
/-- **Bass–Papp characterization via countable direct sums of injective modules.** A ring
`R : Type u` is left Noetherian if and only if every countable direct sum `⨁ n : ℕ, E n` of
injective left `R`-modules in `Type u` is injective. -/
theorem isNoetherianRing_iff_forall_injective_directSum :
    IsNoetherianRing R ↔
      ∀ (E : ℕ → Type u) [∀ n, AddCommGroup (E n)] [∀ n, Module R (E n)]
        [∀ n, Injective R (E n)], Injective R (⨁ n, E n) :=
  (isNoetherianRing_tfae R).out 1 4

variable (R) in
/-- **Bass–Papp characterization via countable direct sums of Baer modules.** A ring `R : Type u`
is left Noetherian if and only if every countable direct sum `⨁ n : ℕ, E n` of Baer left
`R`-modules in `Type u` is Baer. -/
theorem isNoetherianRing_iff_forall_baer_directSum :
    IsNoetherianRing R ↔
      ∀ (E : ℕ → Type u) [∀ n, AddCommGroup (E n)] [∀ n, Module R (E n)],
        (∀ n, Baer R (E n)) → Baer R (⨁ n, E n) :=
  (isNoetherianRing_tfae R).out 1 5

end BassPappConverse

/-! ### Section 3: Uniform and Bass–Papp Witnesses -/

section UniformAndBassPappWitnesses

/-- Every commutative integral domain is a uniform module over itself: the product of nonzero
elements of two nonzero ideals lies in their intersection and is nonzero. -/
instance IsUniform.of_isDomain {R : Type u} [CommRing R] [IsDomain R] : IsUniform R R := by
  rw [isUniform_iff_inf_ne_bot]
  refine ⟨inferInstance, fun I J hI hJ ↦ ?_⟩
  obtain ⟨a, haI, ha0⟩ := (Submodule.ne_bot_iff I).mp hI
  obtain ⟨b, hbJ, hb0⟩ := (Submodule.ne_bot_iff J).mp hJ
  exact (Submodule.ne_bot_iff (I ⊓ J)).mpr
    ⟨a * b, ⟨mul_comm a b ▸ I.smul_mem b haI, J.smul_mem a hbJ⟩, mul_ne_zero ha0 hb0⟩

/-- `ℤ` is not an injective `ℤ`-module (hence a uniform module need not be injective): doubling
`2 • · : ℤ →ₗ[ℤ] ℤ` is injective, yet `id : ℤ →ₗ[ℤ] ℤ` cannot factor through it. -/
theorem not_injective_int : ¬ Injective ℤ ℤ := by
  intro hinj
  obtain ⟨φ, hφ⟩ := hinj.out (LinearMap.mulLeft ℤ (2 : ℤ))
    (mul_right_injective₀ (by decide : (2 : ℤ) ≠ 0)) LinearMap.id
  have h1 := hφ 1
  simp only [LinearMap.mulLeft_apply, mul_one, LinearMap.id_apply] at h1
  have h2 : (2 : ℤ) * φ 1 = 1 := by
    simpa [zsmul_eq_mul] using (φ.map_smul (2 : ℤ) 1).symm.trans h1
  omega

/-- The polynomial ring `MvPolynomial ℕ ℚ` in infinitely many variables is not Noetherian,
witnessed by the strictly ascending chain `n ↦ Ideal.span (MvPolynomial.X '' Set.Iio n)`. -/
theorem not_isNoetherianRing_mvPolynomial_nat_rat : ¬ IsNoetherianRing (MvPolynomial ℕ ℚ) := by
  intro hNoeth
  let chain : ℕ →o Ideal (MvPolynomial ℕ ℚ) :=
    { toFun := fun n ↦ Ideal.span (MvPolynomial.X '' Set.Iio n)
      monotone' := fun m n hmn ↦ Ideal.span_mono (Set.image_mono (Set.Iio_subset_Iio hmn)) }
  obtain ⟨N, hN⟩ := monotone_stabilizes_iff_noetherian.mpr hNoeth chain
  have hXN_mem : (MvPolynomial.X N : MvPolynomial ℕ ℚ) ∈ chain N := by
    rw [hN (N + 1) (Nat.le_succ N)]
    exact Ideal.subset_span ⟨N, Nat.lt_succ_self N, rfl⟩
  let pt : ℕ → ℚ := fun k ↦ if k = N then 1 else 0
  have heval_zero : ∀ f ∈ chain N, MvPolynomial.eval pt f = 0 := by
    intro f hf
    induction hf using Submodule.span_induction with
    | mem g hg =>
      obtain ⟨k, hk, rfl⟩ := hg
      simp [pt, (Set.mem_Iio.mp hk).ne]
    | zero => simp
    | add a b _ _ iha ihb => simp [iha, ihb]
    | smul c a _ iha => simp [iha]
  have h1 : MvPolynomial.eval pt (MvPolynomial.X N) = 1 := by simp [pt]
  exact one_ne_zero (h1.symm.trans (heval_zero _ hXN_mem))

/-- **Failure of countable direct-sum injectivity over `MvPolynomial ℕ ℚ`.** Over the
non-Noetherian ring `MvPolynomial ℕ ℚ`, there exists a countable family `E : ℕ → Type` of
injective modules whose direct sum `⨁ n, E n` is not injective. -/
theorem exists_injective_not_injective_directSum_mvPolynomial :
    ∃ (E : ℕ → Type) (_ : ∀ n, AddCommGroup (E n))
      (_ : ∀ n, Module (MvPolynomial ℕ ℚ) (E n)),
        (∀ n, Injective (MvPolynomial ℕ ℚ) (E n)) ∧
          ¬ Injective (MvPolynomial ℕ ℚ) (⨁ n, E n) := by
  have hnot := mt (isNoetherianRing_iff_forall_injective_directSum (MvPolynomial ℕ ℚ)).mpr
    not_isNoetherianRing_mvPolynomial_nat_rat
  push Not at hnot
  exact hnot

end UniformAndBassPappWitnesses

end Module
