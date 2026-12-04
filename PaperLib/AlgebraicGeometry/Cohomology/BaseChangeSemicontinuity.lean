module

public import PaperLib.AlgebraicGeometry.Modules.Coherent.Basic
public import PaperLib.AlgebraicGeometry.Modules.Coherent.Oka
public import PaperLib.AlgebraicGeometry.Modules.Coherent.WeakSerre
public import Mathlib.Algebra.DualNumber
public import Mathlib.Topology.Semicontinuity.Defs
public import TauCeti.AlgebraicGeometry.Cohomology.FlatBaseChange
public import TauCeti.AlgebraicGeometry.Modules.BaseStalk

import PaperLib.AlgebraicGeometry.Cohomology.CechBaseChange
import PaperLib.AlgebraicGeometry.Cohomology.MumfordSemicontinuity
import PaperLib.AlgebraicGeometry.Cohomology.ProperCoherence
import PaperLib.AlgebraicGeometry.Cohomology.Semicontinuity.Grauert
import PaperLib.AlgebraicGeometry.Cohomology.Semicontinuity.MayerVietoris
import Mathlib.Topology.Semicontinuity.Basic
import TauCeti.Algebra.DualNumber.Basic
import TauCeti.AlgebraicGeometry.Cohomology.CohomologyAndBaseChange
import TauCeti.AlgebraicGeometry.Cohomology.Semicontinuity
import TauCeti.AlgebraicGeometry.Modules.Pullback.BaseChange
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Flat

/-!
# Grothendieck's Semicontinuity, Euler Characteristic Constancy, and Grauert's Base Change

For a proper morphism `f : X ⟶ Spec R` over a Noetherian commutative ring `R` and a coherent
`𝒪_X`-module `M` flat over `R` (`Module.Flat R (M.presheaf.stalk x)` for every `x : X`), this
module packages Grothendieck's cohomology-and-base-change theorem (EGA III₂, Théorèmes 7.7.5,
7.7.10, and 7.8.4; Mumford, *Abelian Varieties*, §5; Hartshorne, Theorems III.12.8 and III.12.11)
together with (under standard Lean axioms) topological strata helpers, geometric base cases,
hypothesis-sharpness
counterexamples, and standard consequences:

1. **Under standard Lean axioms, semicontinuity & strata helpers**: closed upper level sets, open
   sublevel and
   vanishing loci, spreading of vanishing, and nonempty open minimal-value locus.
2. **Under standard Lean axioms, geometric base cases**: coherent flat sheaves on `Spec R ⟶ Spec
   R` (including
   `𝒪_{Spec R}`) and stalkwise-flat quasi-coherent sheaves on a two-affine cover over Noetherian
   `R`.
3. **Under standard Lean axioms, hypothesis-sharpness counterexamples**: non-reduced Artinian
   `DualNumber ℚ`,
   non-surjectivity of `LinearMap.tensorKer` for `×2` on `ℤ` tensored with `ZMod 2`, and
   non-local-constancy of `χ_{≤ 1}` on `Spec ℤ` for the coherent non-flat sheaf `tilde (ZMod 2)`.
4. **Main theorem (`semicontinuity_and_grauert_of_isProper`)**: uniform amplitude,
   fibrewise finiteness, upper semicontinuity, Euler constancy, Grauert's theorem, and vanishing
   base change, proved under standard Lean axioms via Mumford's bounded flat complex, Čech
   base-change comparison,
   and Grothendieck's proper coherence theorem.
5. **Standard consequences**: jump/vanishing/minimal-rank strata,
   Euler constancy on preconnected sets and domains, Grauert's theorem and fibre-rank identity, and
   degree-zero base change from fibrewise `H¹`-vanishing.

## Main declarations

* `AlgebraicGeometry.isClosed_setOf_le_of_upperSemicontinuous`,
  `AlgebraicGeometry.isOpen_setOf_lt_of_upperSemicontinuous`,
  `AlgebraicGeometry.isOpen_setOf_eq_zero_of_upperSemicontinuous`,
  `AlgebraicGeometry.eventually_eq_zero_of_upperSemicontinuous`,
  `AlgebraicGeometry.exists_isOpen_nonempty_minimalLocus_of_upperSemicontinuous`.
* `AlgebraicGeometry.flat_stalk_unit_spec`,
  `AlgebraicGeometry.semicontinuity_and_grauert_spec_self`,
  `AlgebraicGeometry.semicontinuity_and_grauert_of_two_affine`.
* `AlgebraicGeometry.grauert_not_isReduced_sharpness_dualNumber_rat`,
  `AlgebraicGeometry.not_surjective_tensorKer_zmod_two`,
  `AlgebraicGeometry.not_flat_tilde_zmod_two_eulerChar_not_isLocallyConstant`.
* `AlgebraicGeometry.semicontinuity_and_grauert_of_isProper`.
* `AlgebraicGeometry.semicontinuity_strata_of_isProper`,
  `AlgebraicGeometry.eulerCharBelow_fiber_constancy_of_isProper`,
  `AlgebraicGeometry.grauert_baseChange_and_finrank_of_isProper`,
  `AlgebraicGeometry.vanishing_and_baseChange_of_forall_fiber_subsingleton_of_isProper`.
-/

public section

noncomputable section

open CategoryTheory Limits Opposite TopologicalSpace TensorProduct Filter
open AlgebraicGeometry MonoidalCategory
open TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Scheme.Modules (Cohomology)
open scoped Topology

universe u

namespace AlgebraicGeometry

/-! ### 1. standard Lean axioms Semicontinuity, Open Vanishing, & Minimal-Rank Stratum Helpers
-/

section UpperSemicontinuousStrata

variable {Y : Type*} [TopologicalSpace Y] {h : Y → ℕ}

/-- For upper semicontinuous `h : Y → ℕ`, every upper level set `{y | r ≤ h y}` is closed. -/
theorem isClosed_setOf_le_of_upperSemicontinuous (hh : UpperSemicontinuous h) (r : ℕ) :
    IsClosed {y : Y | r ≤ h y} :=
  hh.isClosed_preimage r

/-- For upper semicontinuous `h : Y → ℕ`, every strict sublevel set `{y | h y < r}` is open. -/
theorem isOpen_setOf_lt_of_upperSemicontinuous (hh : UpperSemicontinuous h) (r : ℕ) :
    IsOpen {y : Y | h y < r} :=
  hh.isOpen_preimage r

/-- For upper semicontinuous `h : Y → ℕ`, the vanishing locus `{y | h y = 0}` is open. -/
theorem isOpen_setOf_eq_zero_of_upperSemicontinuous (hh : UpperSemicontinuous h) :
    IsOpen {y : Y | h y = 0} := by
  have heq : {y : Y | h y = 0} = {y : Y | h y < 1} := by ext y; exact Nat.lt_one_iff.symm
  rw [heq]; exact isOpen_setOf_lt_of_upperSemicontinuous hh 1

/-- If upper semicontinuous `h : Y → ℕ` vanishes at `y₀`, it vanishes on a neighbourhood of `y₀`. -/
theorem eventually_eq_zero_of_upperSemicontinuous (hh : UpperSemicontinuous h)
    {y₀ : Y} (hy₀ : h y₀ = 0) : ∀ᶠ y in 𝓝 y₀, h y = 0 :=
  (isOpen_setOf_eq_zero_of_upperSemicontinuous hh).mem_nhds hy₀

/-- On nonempty `Y`, upper semicontinuous `h : Y → ℕ` attains its minimum on a nonempty open set. -/
theorem exists_isOpen_nonempty_minimalLocus_of_upperSemicontinuous [Nonempty Y]
    (hh : UpperSemicontinuous h) :
    {y : Y | ∀ y' : Y, h y ≤ h y'}.Nonempty ∧ IsOpen {y : Y | ∀ y' : Y, h y ≤ h y'} := by
  classical
  have hex : ∃ n : ℕ, ∃ y : Y, h y = n := let ⟨y⟩ := ‹Nonempty Y›; ⟨h y, y, rfl⟩
  let m : ℕ := Nat.find hex
  obtain ⟨y₀, hy₀⟩ := Nat.find_spec hex
  have hmin : ∀ y' : Y, m ≤ h y' := fun y' ↦ Nat.find_min' hex ⟨y', rfl⟩
  refine ⟨⟨y₀, fun y' ↦ hy₀.symm ▸ hmin y'⟩, ?_⟩
  have heq : {y : Y | ∀ y' : Y, h y ≤ h y'} = {y : Y | h y < m + 1} := by
    ext y
    exact ⟨fun hy ↦ Nat.lt_succ_of_le (le_trans (hy y₀) (le_of_eq hy₀)),
      fun hy y' ↦ le_trans (Nat.lt_succ_iff.mp hy) (hmin y')⟩
  rw [heq]; exact isOpen_setOf_lt_of_upperSemicontinuous hh (m + 1)

end UpperSemicontinuousStrata

/-! ### 2. standard Lean axioms Geometric Base Cases -/

section GeometricBaseCases

private lemma spec_over_spec_self (R : Type u) [CommRing R] :
    (Spec (.of R) ↘ Spec (.of R)) = 𝟙 (Spec (.of R)) := by
  rw [specOverSpec_over]; exact Spec.map_id (.of R)

private def specGlobalSectionsLinearEquivModuleSpecΓ (R : Type u) [CommRing R]
    (N : (Spec (.of R)).Modules) : Γ(N, ⊤) ≃ₗ[R] (moduleSpecΓFunctor (R := .of R)).obj N :=
  { toAddEquiv := AddEquiv.refl _
    map_smul' := fun r s ↦ by
      rw [RingHom.id_apply, Scheme.Modules.base_smul_globalSections,
        Scheme.Modules.baseRingToGlobalSections_apply, spec_over_spec_self, Scheme.Hom.id_appTop]
      rfl }

private def sectionsBaseTopLinearEquivGlobalSections {R : Type u} [CommRing R]
    {X : Scheme.{u}} [X.Over (Spec (.of R))] (M : X.Modules) :
    (((Scheme.Modules.sectionsBasePresheafFunctor R).obj M).obj (op ⊤) : Type u) ≃ₗ[R]
      Γ(M, ⊤) :=
  { toAddEquiv := AddEquiv.refl _
    map_smul' := fun r s ↦
      (Scheme.Modules.base_smul_globalSections_eq_baseRingToStructurePresheaf_smul R X M r s).symm }

private lemma flat_sectionsBase_of_flat_stalk {R : Type u} [CommRing R]
    {X : Scheme.{u}} [X.Over (Spec (.of R))] (M : X.Modules) [M.IsQuasicoherent]
    {U : X.Opens} (hU : IsAffineOpen U)
    (hFlat : ∀ x : X, Module.Flat R (M.presheaf.stalk x)) :
    Module.Flat R (((Scheme.Modules.sectionsBasePresheafFunctor R).obj M).obj (op U)) := by
  let _ : Module R Γ(M, U) := Scheme.Modules.sectionsBaseModule R M U
  exact Scheme.Modules.flat_sections_of_flat_stalk R M hU fun x ↦ hFlat x.1

private lemma bijective_of_subsingleton {α β : Type*} [Subsingleton α] [Subsingleton β]
    [Nonempty α] (f : α → β) : Function.Bijective f :=
  ⟨fun _ _ _ ↦ Subsingleton.elim _ _, fun b ↦ ⟨Classical.arbitrary α, Subsingleton.elim _ b⟩⟩

private lemma eulerCharBelow_one_eq_finrank_zero {k : Type u} [Field k]
    {Z : Scheme.{u}} [Z.Over (Spec (.of k))] (N : Z.Modules) :
    Scheme.Modules.eulerCharBelow k Z N 1 = (Module.finrank k (Cohomology N 0) : ℤ) := by
  rw [Scheme.Modules.eulerCharBelow_succ, Scheme.Modules.eulerCharBelow_zero, zero_add,
    pow_zero, one_mul]

private lemma eulerCharBelow_succ_eq_finrank_zero {k : Type u} [Field k]
    {Z : Scheme.{u}} [Z.Over (Spec (.of k))] (N : Z.Modules)
    (hvan : ∀ q : ℕ, 1 ≤ q → Subsingleton (Cohomology N q)) (n : ℕ) :
    Scheme.Modules.eulerCharBelow k Z N (n + 1) = (Module.finrank k (Cohomology N 0) : ℤ) := by
  induction n with
  | zero => exact eulerCharBelow_one_eq_finrank_zero N
  | succ m ih =>
    rw [Scheme.Modules.eulerCharBelow_succ, ih]
    have := hvan (m + 1) (Nat.succ_pos m)
    rw [Module.finrank_zero_of_subsingleton (M := Cohomology N (m + 1)),
      Nat.cast_zero, mul_zero, add_zero]

private lemma isAffine_of_isPullback_spec_self {R R' : Type u} [CommRing R] [CommRing R']
    [Algebra R R'] {Y : Scheme.{u}} [Y.Over (Spec (.of R'))] {g : Y ⟶ Spec (.of R)}
    (H : IsPullback g (Y ↘ Spec (.of R')) (Spec (.of R) ↘ Spec (.of R))
      (Spec.map (CommRingCat.ofHom (algebraMap R R')))) : IsAffine Y := by
  have hAff : IsAffineHom (Spec (.of R) ↘ Spec (.of R)) := by
    rw [spec_over_spec_self]; infer_instance
  have hAffY : IsAffineHom (Y ↘ Spec (.of R')) := MorphismProperty.of_isPullback H hAff
  exact isAffine_of_isAffineHom (Y ↘ Spec (.of R'))

/-- On `Spec R` over `Spec R`, every stalk of the structure sheaf `𝒪_{Spec R}` is a flat
`R`-module (supplying the flatness input of `semicontinuity_and_grauert_spec_self` for
`M = 𝟙_ (Spec (.of R)).Modules`). -/
theorem flat_stalk_unit_spec (R : Type u) [CommRing R] (x : Spec (.of R)) :
    Module.Flat R ((𝟙_ (Spec (.of R)).Modules).presheaf.stalk x) := by
  let : Algebra R Γ(Spec (.of R), ⊤) :=
    (((Spec (.of R)).baseRingToStructurePresheaf R).app (op ⊤)).hom.toAlgebra
  let eΓ : Γ(Spec (.of R), ⊤) ≃ₗ[R] R :=
    (AlgEquiv.ofRingEquiv (f := (Scheme.ΓSpecIso (.of R)).commRingCatIsoToRingEquiv) fun r ↦ by
      rw [RingHom.algebraMap_toAlgebra, Scheme.baseRingToStructurePresheaf_Spec_app_apply]
      exact (Scheme.ΓSpecIso (.of R)).inv_hom_id_apply r).toLinearEquiv
  let eR : R ≃ₗ[R] (((Scheme.Modules.sectionsBasePresheafFunctor R).obj
      (𝟙_ (Spec (.of R)).Modules)).obj (op ⊤) : Type u) :=
    ((Scheme.Modules.structureSheafSectionsBaseLinearEquiv R (Spec (.of R))).trans eΓ).symm.trans
      (sectionsBaseTopLinearEquivGlobalSections (𝟙_ (Spec (.of R)).Modules)).symm
  let _ : Module R Γ(𝟙_ (Spec (.of R)).Modules, ⊤) :=
    Scheme.Modules.sectionsBaseModule R (𝟙_ (Spec (.of R)).Modules) ⊤
  have : Module.Flat R Γ(𝟙_ (Spec (.of R)).Modules, ⊤) := Module.Flat.of_linearEquiv eR.symm
  exact Scheme.Modules.flat_stalk_of_flat_sections R (𝟙_ (Spec (.of R)).Modules)
    (isAffineOpen_top (Spec (.of R))) ⟨x, trivial⟩

/-- **Base Case 1 (`Spec R ⟶ Spec R`)**: for a Noetherian commutative ring `R` and a coherent
`𝒪_{Spec R}`-module `M` whose stalks are flat over `R` (in particular
`M = 𝟙_ (Spec (.of R)).Modules` via `flat_stalk_unit_spec`), fibrewise cohomology has uniform
amplitude `1` and is finite-dimensional, `h^q` is upper semicontinuous, `χ_{≤ N}` is locally
constant for every `N : ℕ`, each `H^q(Spec R, M)` is flat and projective with universal base
change, and fibrewise vanishing implies global vanishing and shifted base change. -/
theorem semicontinuity_and_grauert_spec_self
    {R : Type u} [CommRing R] [IsNoetherianRing R]
    (M : (Spec (.of R)).Modules) [M.IsCoherent]
    (hFlat : ∀ x : Spec (.of R), Module.Flat R (M.presheaf.stalk x)) :
    (∀ (p : PrimeSpectrum R),
      (∀ q : ℕ, 1 ≤ q → Subsingleton (Cohomology ((Scheme.Modules.pullback (pullback.fst
        (Spec (.of R) ↘ Spec (.of R))
        (Spec.map (CommRingCat.ofHom (algebraMap R p.asIdeal.ResidueField))))).obj M) q)) ∧
      (∀ q : ℕ, FiniteDimensional p.asIdeal.ResidueField
        (Cohomology ((Scheme.Modules.pullback (pullback.fst (Spec (.of R) ↘ Spec (.of R))
          (Spec.map (CommRingCat.ofHom (algebraMap R p.asIdeal.ResidueField))))).obj M) q))) ∧
    (∀ q : ℕ, UpperSemicontinuous fun p : PrimeSpectrum R ↦ Module.finrank p.asIdeal.ResidueField
      (Cohomology ((Scheme.Modules.pullback (pullback.fst (Spec (.of R) ↘ Spec (.of R))
        (Spec.map (CommRingCat.ofHom (algebraMap R p.asIdeal.ResidueField))))).obj M) q)) ∧
    (∀ N : ℕ, IsLocallyConstant fun p : PrimeSpectrum R ↦
      Scheme.Modules.eulerCharBelow p.asIdeal.ResidueField
        (pullback (Spec (.of R) ↘ Spec (.of R))
          (Spec.map (CommRingCat.ofHom (algebraMap R p.asIdeal.ResidueField))))
        ((Scheme.Modules.pullback (pullback.fst (Spec (.of R) ↘ Spec (.of R))
          (Spec.map (CommRingCat.ofHom (algebraMap R p.asIdeal.ResidueField))))).obj M) N) ∧
    (∀ q : ℕ, Module.Flat R (Cohomology M q) ∧ Module.Projective R (Cohomology M q) ∧
      ∀ (R' : Type u) [CommRing R'] [Algebra R R'] (Y : Scheme.{u}) [Y.Over (Spec (.of R'))]
        (g : Y ⟶ Spec (.of R))
        (H : IsPullback g (Y ↘ Spec (.of R')) (Spec (.of R) ↘ Spec (.of R))
          (Spec.map (CommRingCat.ofHom (algebraMap R R')))),
        Function.Bijective (cohomologyBaseChange H M q)) ∧
    (∀ q : ℕ,
      (∀ p : PrimeSpectrum R, Subsingleton (Cohomology ((Scheme.Modules.pullback (pullback.fst
        (Spec (.of R) ↘ Spec (.of R))
        (Spec.map (CommRingCat.ofHom (algebraMap R p.asIdeal.ResidueField))))).obj M) q)) →
      Subsingleton (Cohomology M q) ∧
        (0 < q → ∀ (R' : Type u) [CommRing R'] [Algebra R R']
          (Y : Scheme.{u}) [Y.Over (Spec (.of R'))] (g : Y ⟶ Spec (.of R))
          (H : IsPullback g (Y ↘ Spec (.of R')) (Spec (.of R) ↘ Spec (.of R))
            (Spec.map (CommRingCat.ofHom (algebraMap R R')))),
          Function.Bijective (cohomologyBaseChange H M (q - 1)))) := by
  have hTop : IsAffineOpen (⊤ : (Spec (.of R)).Opens) := isAffineOpen_top (Spec (.of R))
  have hTopInf : IsAffineOpen ((⊤ : (Spec (.of R)).Opens) ⊓ ⊤) :=
    (top_inf_eq (⊤ : (Spec (.of R)).Opens)).symm ▸ hTop
  have hFlatTop :
      Module.Flat R (((Scheme.Modules.sectionsBasePresheafFunctor R).obj M).obj (op ⊤)) :=
    flat_sectionsBase_of_flat_stalk M hTop hFlat
  have hFlatTopInf :
      Module.Flat R (((Scheme.Modules.sectionsBasePresheafFunctor R).obj M).obj (op (⊤ ⊓ ⊤))) :=
    (top_inf_eq (⊤ : (Spec (.of R)).Opens)).symm ▸ hFlatTop
  have hSubM : ∀ q : ℕ, 1 ≤ q → Subsingleton (Cohomology M q) := fun q hq ↦ by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hq)
    exact Scheme.Modules.subsingleton_cohomology_succ_of_isAffine M k
  have hSubM1 : Subsingleton (Cohomology M 1) := hSubM 1 le_rfl
  have hFlatH0 : Module.Flat R (Cohomology M 0) :=
    Module.Flat.of_linearEquiv ((sectionsBaseTopLinearEquivGlobalSections M).trans
      (Scheme.Modules.cohomologyZeroBaseLinearEquiv R (Spec (.of R)) M).symm).symm
  have hFinH0 : Module.Finite R (Cohomology M 0) := by
    have hspec : Module.Finite (CommRingCat.of R) (moduleSpecΓFunctor.obj M) :=
      Scheme.Modules.finite_moduleSpecΓ M
    have hΓ : Module.Finite R Γ(M, ⊤) :=
      @Module.Finite.equiv _ _ _ _ _ _ _ _ hspec
        (specGlobalSectionsLinearEquivModuleSpecΓ R M).symm
    exact Module.Finite.equiv (Scheme.Modules.cohomologyZeroBaseLinearEquiv R (Spec (.of R)) M).symm
  have hFPH0 : Module.FinitePresentation R (Cohomology M 0) :=
    Module.finitePresentation_of_finite R (Cohomology M 0)
  have hProjH0 : Module.Projective R (Cohomology M 0) :=
    Module.Flat.projective_of_finitePresentation
  have hBC : ∀ (q : ℕ) (R' : Type u) [CommRing R'] [Algebra R R']
      (Y : Scheme.{u}) [Y.Over (Spec (.of R'))] (g : Y ⟶ Spec (.of R))
      (H : IsPullback g (Y ↘ Spec (.of R')) (Spec (.of R) ↘ Spec (.of R))
        (Spec.map (CommRingCat.ofHom (algebraMap R R')))),
      Function.Bijective (cohomologyBaseChange H M q) := by
    intro q R' _ _ Y _ g H
    rcases q with _ | q
    · exact bijective_cohomologyBaseChange_zero_of_subsingleton_cohomology_one H M hTop hTop
        hTopInf (top_sup_eq ⊤)
    · have : IsAffine Y := isAffine_of_isPullback_spec_self H
      have : Subsingleton (Cohomology M (q + 1)) := hSubM (q + 1) (Nat.succ_pos q)
      have : Subsingleton (Cohomology ((Scheme.Modules.pullback g).obj M) (q + 1)) :=
        Scheme.Modules.subsingleton_cohomology_succ_of_isAffine _ q
      exact bijective_of_subsingleton (cohomologyBaseChange H M (q + 1))
  have hFibSub : ∀ (p : PrimeSpectrum R) (q : ℕ), 1 ≤ q →
      Subsingleton (Cohomology ((Scheme.Modules.pullback (pullback.fst
        (Spec (.of R) ↘ Spec (.of R))
        (Spec.map (CommRingCat.ofHom (algebraMap R p.asIdeal.ResidueField))))).obj M) q) := by
    intro p q hq
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hq)
    have : IsAffine (pullback (Spec (.of R) ↘ Spec (.of R))
        (Spec.map (CommRingCat.ofHom (algebraMap R p.asIdeal.ResidueField)))) :=
      isAffine_of_isPullback_spec_self (IsPullback.of_hasPullback _ _)
    exact Scheme.Modules.subsingleton_cohomology_succ_of_isAffine _ k
  have hFib0Equiv (p : PrimeSpectrum R) :
      p.asIdeal.Fiber (Cohomology M 0) ≃ₗ[p.asIdeal.ResidueField]
        Cohomology ((Scheme.Modules.pullback (pullback.fst (Spec (.of R) ↘ Spec (.of R))
          (Spec.map (CommRingCat.ofHom (algebraMap R p.asIdeal.ResidueField))))).obj M) 0 :=
    LinearEquiv.ofBijective _ (hBC 0 p.asIdeal.ResidueField _ _ (IsPullback.of_hasPullback _ _))
  have hLC0 : IsLocallyConstant fun p : PrimeSpectrum R ↦ Module.finrank p.asIdeal.ResidueField
      (Cohomology ((Scheme.Modules.pullback (pullback.fst (Spec (.of R) ↘ Spec (.of R))
        (Spec.map (CommRingCat.ofHom (algebraMap R p.asIdeal.ResidueField))))).obj M) 0) := by
    convert Module.isLocallyConstant_finrank_fiber_of_flat R (Cohomology M 0) using 1
    funext p; exact (hFib0Equiv p).finrank_eq.symm
  refine ⟨fun p ↦ ⟨hFibSub p, fun q ↦ ?_⟩, fun q ↦ ?_, fun N ↦ ?_, fun q ↦ ?_, fun q hvan ↦ ?_⟩
  · rcases q with _ | q
    · exact Module.Finite.equiv (hFib0Equiv p)
    · have := hFibSub p (q + 1) (Nat.succ_pos q); infer_instance
  · rcases q with _ | q
    · exact hLC0.continuous.upperSemicontinuous
    · have heq : (fun p : PrimeSpectrum R ↦ Module.finrank p.asIdeal.ResidueField
          (Cohomology ((Scheme.Modules.pullback (pullback.fst (Spec (.of R) ↘ Spec (.of R))
            (Spec.map (CommRingCat.ofHom (algebraMap R p.asIdeal.ResidueField))))).obj M)
            (q + 1))) = fun _ ↦ 0 := by
        funext p; have := hFibSub p (q + 1) (Nat.succ_pos q)
        exact Module.finrank_zero_of_subsingleton
      rw [heq]; exact upperSemicontinuous_const
  · rcases N with _ | N
    · simp only [Scheme.Modules.eulerCharBelow_zero]; exact IsLocallyConstant.const 0
    · convert hLC0.comp ((↑) : ℕ → ℤ) using 1
      funext p; exact eulerCharBelow_succ_eq_finrank_zero _ (hFibSub p) N
  · rcases q with _ | q
    · exact ⟨hFlatH0, hProjH0, fun R' _ _ Y _ g H ↦ hBC 0 R' Y g H⟩
    · have : Subsingleton (Cohomology M (q + 1)) := hSubM (q + 1) (Nat.succ_pos q)
      have hProj : Module.Projective R (Cohomology M (q + 1)) :=
        Module.Projective.of_equiv (LinearEquiv.ofSubsingleton (Empty →₀ R) (Cohomology M (q + 1)))
      have hFlatQ : Module.Flat R (Cohomology M (q + 1)) := inferInstance
      exact ⟨hFlatQ, hProj, fun R' _ _ Y _ g H ↦ hBC (q + 1) R' Y g H⟩
  · refine ⟨?_, fun _ R' _ _ Y _ g H ↦ hBC (q - 1) R' Y g H⟩
    rcases q with _ | q
    · rw [← Module.support_eq_empty_iff (R := R), Set.eq_empty_iff_forall_notMem]
      intro p hp
      rw [Module.mem_support_iff_nontrivial_residueField_tensorProduct] at hp
      exact not_nontrivial_iff_subsingleton.mpr
        ((hFib0Equiv p).toEquiv.subsingleton_congr.mpr (hvan p)) hp
    · exact hSubM (q + 1) (Nat.succ_pos q)

/-- **Base Case 2 (two-affine cover over Noetherian `R`)**: for a scheme `X` over a Noetherian
ring `R` covered by two affine opens `U, V` with affine intersection `U ⊓ V`, and a quasi-coherent
`𝒪_X`-module `M` with flat stalks over `R` and finite `H⁰(X, M)` and `H¹(X, M)`, fibrewise
cohomology has amplitude `≤ 2` and is finite-dimensional, `h^q` is upper semicontinuous, `χ_{≤ 2}`
is locally constant, Grauert's theorem holds in degree `0` over reduced `R` (yielding flat and
projective `H⁰, H¹` and universal `H⁰` base change), and fibrewise `H¹`-vanishing yields global
`H¹ = 0` and universal `H⁰` base change. -/
theorem semicontinuity_and_grauert_of_two_affine
    {R : Type u} [CommRing R] [IsNoetherianRing R]
    {X : Scheme.{u}} [X.Over (Spec (.of R))] (M : X.Modules) [M.IsQuasicoherent]
    {U V : X.Opens} (hU : IsAffineOpen U) (hV : IsAffineOpen V)
    (hInter : IsAffineOpen (U ⊓ V)) (hUV : U ⊔ V = ⊤)
    (hFlat : ∀ x : X, Module.Flat R (M.presheaf.stalk x))
    [Module.Finite R (Cohomology M 0)] [Module.Finite R (Cohomology M 1)] :
    (∀ (p : PrimeSpectrum R),
      (∀ q : ℕ, 2 ≤ q → Subsingleton (Cohomology ((Scheme.Modules.pullback (pullback.fst
        (X ↘ Spec (.of R))
        (Spec.map (CommRingCat.ofHom (algebraMap R p.asIdeal.ResidueField))))).obj M) q)) ∧
      (∀ q : ℕ, FiniteDimensional p.asIdeal.ResidueField
        (Cohomology ((Scheme.Modules.pullback (pullback.fst (X ↘ Spec (.of R))
          (Spec.map (CommRingCat.ofHom (algebraMap R p.asIdeal.ResidueField))))).obj M) q))) ∧
    (∀ q : ℕ, UpperSemicontinuous fun p : PrimeSpectrum R ↦ Module.finrank p.asIdeal.ResidueField
      (Cohomology ((Scheme.Modules.pullback (pullback.fst (X ↘ Spec (.of R))
        (Spec.map (CommRingCat.ofHom (algebraMap R p.asIdeal.ResidueField))))).obj M) q)) ∧
    (IsLocallyConstant fun p : PrimeSpectrum R ↦
      Scheme.Modules.eulerCharBelow p.asIdeal.ResidueField
        (pullback (X ↘ Spec (.of R))
          (Spec.map (CommRingCat.ofHom (algebraMap R p.asIdeal.ResidueField))))
        ((Scheme.Modules.pullback (pullback.fst (X ↘ Spec (.of R))
          (Spec.map (CommRingCat.ofHom (algebraMap R p.asIdeal.ResidueField))))).obj M) 2) ∧
    (_root_.IsReduced R →
      IsLocallyConstant (fun p : PrimeSpectrum R ↦ Module.finrank p.asIdeal.ResidueField
        (Cohomology ((Scheme.Modules.pullback (pullback.fst (X ↘ Spec (.of R))
          (Spec.map (CommRingCat.ofHom (algebraMap R p.asIdeal.ResidueField))))).obj M) 0)) →
      Module.Flat R (Cohomology M 0) ∧ Module.Projective R (Cohomology M 0) ∧
      Module.Flat R (Cohomology M 1) ∧ Module.Projective R (Cohomology M 1) ∧
      ∀ (R' : Type u) [CommRing R'] [Algebra R R'] (Y : Scheme.{u}) [Y.Over (Spec (.of R'))]
        (g : Y ⟶ X)
        (H : IsPullback g (Y ↘ Spec (.of R')) (X ↘ Spec (.of R))
          (Spec.map (CommRingCat.ofHom (algebraMap R R')))),
        Function.Bijective (cohomologyBaseChange H M 0)) ∧
    ((∀ p : PrimeSpectrum R, Subsingleton (Cohomology ((Scheme.Modules.pullback (pullback.fst
        (X ↘ Spec (.of R))
        (Spec.map (CommRingCat.ofHom (algebraMap R p.asIdeal.ResidueField))))).obj M) 1)) →
      Subsingleton (Cohomology M 1) ∧
      ∀ (R' : Type u) [CommRing R'] [Algebra R R'] (Y : Scheme.{u}) [Y.Over (Spec (.of R'))]
        (g : Y ⟶ X)
        (H : IsPullback g (Y ↘ Spec (.of R')) (X ↘ Spec (.of R))
          (Spec.map (CommRingCat.ofHom (algebraMap R R')))),
        Function.Bijective (cohomologyBaseChange H M 0)) := by
  have hFlatU : Module.Flat R (((Scheme.Modules.sectionsBasePresheafFunctor R).obj M).obj (op U)) :=
    flat_sectionsBase_of_flat_stalk M hU hFlat
  have hFlatV : Module.Flat R (((Scheme.Modules.sectionsBasePresheafFunctor R).obj M).obj (op V)) :=
    flat_sectionsBase_of_flat_stalk M hV hFlat
  have hFlatInter :
      Module.Flat R (((Scheme.Modules.sectionsBasePresheafFunctor R).obj M).obj (op (U ⊓ V))) :=
    flat_sectionsBase_of_flat_stalk M hInter hFlat
  have hPB (p : PrimeSpectrum R) : IsPullback
      (pullback.fst (X ↘ Spec (.of R))
        (Spec.map (CommRingCat.ofHom (algebraMap R p.asIdeal.ResidueField))))
      (pullback (X ↘ Spec (.of R))
        (Spec.map (CommRingCat.ofHom (algebraMap R p.asIdeal.ResidueField))) ↘
          Spec (.of p.asIdeal.ResidueField))
      (X ↘ Spec (.of R)) (Spec.map (CommRingCat.ofHom (algebraMap R p.asIdeal.ResidueField))) :=
    IsPullback.of_hasPullback _ _
  refine ⟨fun p ↦ ⟨fun q hq ↦
    subsingleton_cohomology_pullback_of_two_le M hU hV hInter hUV (hPB p) hq, fun q ↦ ?_⟩,
    fun q ↦ ?_, isLocallyConstant_eulerCharBelow_two_fiber M hU hV hInter hUV,
    fun hRed hlc0 ↦ ?_, fun hvan1 ↦ ?_⟩
  · match q with
    | 0 =>
      exact finiteDimensional_cohomology_zero_pullback_of_two_affine M hU hV hInter hUV p (hPB p)
    | 1 =>
      exact finiteDimensional_cohomology_one_pullback_of_two_affine M hU hV hInter hUV p (hPB p)
    | q + 2 =>
      have := subsingleton_cohomology_pullback_of_two_le M hU hV hInter hUV (hPB p)
        (show 2 ≤ q + 2 by omega)
      infer_instance
  · match q with
    | 0 => exact upperSemicontinuous_finrank_cohomology_zero_fiber M hU hV hInter hUV
    | 1 => exact upperSemicontinuous_finrank_cohomology_one_fiber M hU hV hInter hUV
    | q + 2 =>
      have heq : (fun p : PrimeSpectrum R ↦ Module.finrank p.asIdeal.ResidueField
          (Cohomology ((Scheme.Modules.pullback (pullback.fst (X ↘ Spec (.of R))
            (Spec.map (CommRingCat.ofHom (algebraMap R p.asIdeal.ResidueField))))).obj M)
            (q + 2))) = fun _ ↦ 0 := by
        funext p
        have := subsingleton_cohomology_pullback_of_two_le M hU hV hInter hUV (hPB p)
          (show 2 ≤ q + 2 by omega)
        exact Module.finrank_zero_of_subsingleton
      rw [heq]; exact upperSemicontinuous_const
  · have hlc1 :=
      (isLocallyConstant_finrank_cohomology_zero_fiber_iff_one M hU hV hInter hUV).mp hlc0
    obtain ⟨hf1, hp1, hf0, hp0⟩ :=
      grauert_flat_and_projective_of_isLocallyConstant_one M hU hV hInter hUV hlc1
    exact ⟨hf0, hp0, hf1, hp1, fun R' _ _ Y _ g H ↦
      grauert_bijective_cohomologyBaseChange_zero_of_isLocallyConstant_one M hU hV hInter hUV
        hlc1 H⟩
  · have hSub1 : Subsingleton (Cohomology M 1) :=
      (subsingleton_cohomology_one_iff_forall_isMaximal M hU hV hInter hUV).mpr
        fun p _ ↦ hvan1 p
    exact ⟨hSub1, fun R' _ _ Y _ g H ↦
      bijective_cohomologyBaseChange_zero_of_subsingleton_cohomology_one H M hU hV hInter hUV⟩

end GeometricBaseCases

/-! ### 3. Hypothesis (under standard Lean axioms)-Sharpness Counterexamples -/

section SharpnessCounterexamples

/-- **Sharpness Counterexample 1a (dropping `_root_.IsReduced R` in Grauert's theorem, in Lean with
standard axioms)**:
over the non-reduced Artinian Noetherian dual-number ring `ℚ[ε]` (`DualNumber ℚ`), `Spec ℚ[ε]` is a
singleton so the fibre-dimension function of `ℚ[ε] ⧸ (ε)` is locally constant on `Spec ℚ[ε]`, yet
`ℚ[ε] ⧸ (ε)` is **not** a flat `ℚ[ε]`-module. -/
theorem grauert_not_isReduced_sharpness_dualNumber_rat :
    ¬ _root_.IsReduced (DualNumber ℚ) ∧
    Subsingleton (PrimeSpectrum (DualNumber ℚ)) ∧
    IsLocallyConstant (fun p : PrimeSpectrum (DualNumber ℚ) ↦
      Module.finrank p.asIdeal.ResidueField
        (p.asIdeal.Fiber (DualNumber ℚ ⧸ Ideal.span {(DualNumber.eps : DualNumber ℚ)}))) ∧
    ¬ Module.Flat (DualNumber ℚ)
        (DualNumber ℚ ⧸ Ideal.span {(DualNumber.eps : DualNumber ℚ)}) :=
  ⟨DualNumber.not_isReduced, inferInstance,
    DualNumber.isLocallyConstant_finrank_fiber_quotient_eps_rat,
    DualNumber.not_flat_quotient_span_eps_rat⟩

private lemma zmod_two_tmul_ne_zero : ((1 : ZMod 2) ⊗ₜ[ℤ] (1 : ℤ) : ZMod 2 ⊗[ℤ] ℤ) ≠ 0 := by
  intro hval
  have hrid := congrArg (TensorProduct.rid ℤ (ZMod 2)) hval
  exact one_ne_zero (by simpa only [TensorProduct.rid_tmul, one_smul, map_zero] using hrid)

private lemma zmod_two_tmul_two_eq_zero :
    ((1 : ZMod 2) ⊗ₜ[ℤ] ((2 : ℤ) • (1 : ℤ)) : ZMod 2 ⊗[ℤ] ℤ) = 0 := by
  rw [← TensorProduct.smul_tmul]
  have h2 : (2 : ℤ) • (1 : ZMod 2) = 0 := by decide
  rw [h2, TensorProduct.zero_tmul]

/-- **Sharpness Counterexample 1b (failure of non-flat kernel base change, in Lean with standard
axioms)**: for
multiplication by `2` on `ℤ`, `ker d = 0` while `ZMod 2 ⊗_ℤ d = 0` has nontrivial kernel, so
`LinearMap.tensorKer (ZMod 2) (ZMod 2) d` is **not** surjective. -/
theorem not_surjective_tensorKer_zmod_two :
    ¬ Function.Surjective
      (LinearMap.tensorKer (ZMod 2) (ZMod 2) (LinearMap.lsmul ℤ ℤ (2 : ℤ))) := by
  intro hsurj
  let d : ℤ →ₗ[ℤ] ℤ := LinearMap.lsmul ℤ ℤ (2 : ℤ)
  have hker_zero : Subsingleton (LinearMap.ker d) := ⟨fun x y ↦ Subtype.ext (by
    have hx : (2 : ℤ) * x.1 = 0 := x.2; have hy : (2 : ℤ) * y.1 = 0 := y.2; omega)⟩
  have hmem : (1 : ZMod 2) ⊗ₜ[ℤ] (1 : ℤ) ∈
      LinearMap.ker (AlgebraTensorModule.lTensor (ZMod 2) (ZMod 2) d) := by
    rw [LinearMap.mem_ker, AlgebraTensorModule.lTensor_tmul]; exact zmod_two_tmul_two_eq_zero
  obtain ⟨z, hz⟩ := hsurj ⟨(1 : ZMod 2) ⊗ₜ[ℤ] (1 : ℤ), hmem⟩
  have hEq := congrArg Subtype.val hz
  rw [Subsingleton.elim z 0, map_zero] at hEq
  exact zmod_two_tmul_ne_zero hEq.symm

private lemma not_flat_int_zmod_two : ¬ Module.Flat ℤ (ZMod 2) := by
  intro hflat
  have hinj : Function.Injective (LinearMap.lsmul ℤ ℤ (2 : ℤ)) := fun a b hab ↦ by
    change (2 : ℤ) * a = (2 : ℤ) * b at hab; omega
  have hlT := Module.Flat.lTensor_preserves_injective_linearMap (M := ZMod 2) _ hinj
  exact zmod_two_tmul_ne_zero (hlT (by
    rw [map_zero, LinearMap.lTensor_tmul]; exact zmod_two_tmul_two_eq_zero))

private lemma finrank_affineSpecFiber_cohomology_zero_eq {R : Type u} [CommRing R]
    (M : (Spec (.of R)).Modules) [M.IsQuasicoherent] {A : Type u} [AddCommGroup A] [Module R A]
    (e : let _ : Module R Γ(M, ⊤) :=
      Module.compHom _ (((Spec (.of R)).baseRingToStructurePresheaf R).app (op ⊤)).hom
      Γ(M, ⊤) ≃ₗ[R] A)
    (p : PrimeSpectrum R) :
    Module.finrank p.asIdeal.ResidueField
      (Cohomology ((Scheme.Modules.pullback (pullback.fst (Spec (.of R) ↘ Spec (.of R))
        (Spec.map (CommRingCat.ofHom (algebraMap R p.asIdeal.ResidueField))))).obj M) 0) =
    Module.finrank p.asIdeal.ResidueField (p.asIdeal.ResidueField ⊗[R] A) := by
  let X : Scheme.{u} := Spec (.of R)
  let K := p.asIdeal.ResidueField
  let Yp : Scheme.{u} := pullback (X ↘ Spec (.of R))
    (Spec.map (CommRingCat.ofHom (algebraMap R K)))
  let g : Yp ⟶ X := pullback.fst (X ↘ Spec (.of R))
    (Spec.map (CommRingCat.ofHom (algebraMap R K)))
  have H : IsPullback g (Yp ↘ Spec (.of K)) (X ↘ Spec (.of R))
      (Spec.map (CommRingCat.ofHom (algebraMap R K))) := IsPullback.of_hasPullback _ _
  let N : Yp.Modules := (Scheme.Modules.pullback g).obj M
  let _ : Algebra R Γ(X, ⊤) := ((X.baseRingToStructurePresheaf R).app (op ⊤)).hom.toAlgebra
  let _ : Module R Γ(M, ⊤) := Module.compHom _ ((X.baseRingToStructurePresheaf R).app (op ⊤)).hom
  have _ : IsScalarTower R Γ(X, ⊤) Γ(M, ⊤) := .of_algebraMap_smul fun _ _ ↦ rfl
  let _ : Algebra K Γ(Yp, g ⁻¹ᵁ ⊤) :=
    ((Yp.baseRingToStructurePresheaf K).app (op (g ⁻¹ᵁ ⊤))).hom.toAlgebra
  let _ : Module K Γ(N, g ⁻¹ᵁ ⊤) := Scheme.Modules.globalSectionsBaseModule K Yp N
  have _ : IsScalarTower K Γ(Yp, g ⁻¹ᵁ ⊤) Γ(N, g ⁻¹ᵁ ⊤) := .of_algebraMap_smul fun k s ↦
    (Scheme.Modules.base_smul_globalSections_eq_baseRingToStructurePresheaf_smul K Yp N k s).symm
  let _ : Module R Γ(N, g ⁻¹ᵁ ⊤) := Module.compHom _ (algebraMap R K)
  have _ : IsScalarTower R K Γ(N, g ⁻¹ᵁ ⊤) := .of_algebraMap_smul fun _ _ ↦ rfl
  have isb := g.isBaseChange_pullbackSections M ⊤ H (isAffineOpen_top X)
  exact ((e.symm.baseChange R K _ _).trans
    (isb.equiv.trans (Scheme.Modules.cohomologyZeroBaseLinearEquiv K Yp N).symm)).finrank_eq.symm

private lemma finrank_intSpecFiber_cohomology_zero_eq
    (M : (Spec (.of ℤ)).Modules) [M.IsQuasicoherent] {A : Type} [AddCommGroup A]
    (e : Γ(M, ⊤) ≃+ A) (p : PrimeSpectrum ℤ) :
    Module.finrank p.asIdeal.ResidueField
      (Cohomology ((Scheme.Modules.pullback (pullback.fst (Spec (.of ℤ) ↘ Spec (.of ℤ))
        (Spec.map (CommRingCat.ofHom (algebraMap ℤ p.asIdeal.ResidueField))))).obj M) 0) =
    Module.finrank p.asIdeal.ResidueField (p.asIdeal.ResidueField ⊗[ℤ] A) := by
  let m : Module ℤ Γ(M, ⊤) :=
    Module.compHom _ (((Spec (.of ℤ)).baseRingToStructurePresheaf ℤ).app (op ⊤)).hom
  have hm : m = AddCommGroup.toIntModule Γ(M, ⊤) := Subsingleton.elim _ _
  let eL : @LinearEquiv ℤ ℤ _ _ (RingHom.id ℤ) (RingHom.id ℤ) _ _ Γ(M, ⊤) A _ _ m _ :=
    { toAddEquiv := e
      map_smul' := fun n s ↦ by
        have hsm : @SMul.smul ℤ Γ(M, ⊤) m.toSMul n s = n • s :=
          congrArg (fun (mod : Module ℤ Γ(M, ⊤)) ↦ @SMul.smul ℤ Γ(M, ⊤) mod.toSMul n s) hm
        change e (@SMul.smul ℤ Γ(M, ⊤) m.toSMul n s) = n • e s
        rw [hsm]; exact map_zsmul e n s }
  have h := finrank_affineSpecFiber_cohomology_zero_eq (R := ℤ) M eL p
  rw [h]
  let K := p.asIdeal.ResidueField
  have hcongr (m₁ m₂ : Module ℤ K)
      (c₁ : @SMulCommClass ℤ K K m₁.toSMul _) (c₂ : @SMulCommClass ℤ K K m₂.toSMul _) :
      (let _ := m₁; let _ := c₁; Module.finrank K (K ⊗[ℤ] A)) =
      (let _ := m₂; let _ := c₂; Module.finrank K (K ⊗[ℤ] A)) := by
    cases Subsingleton.elim m₁ m₂
    rfl
  exact hcongr _ _ _ _

private def residueFieldTwoTensorZModTwoEquiv
    (p₂ : PrimeSpectrum ℤ) (hp₂ : p₂.asIdeal = Ideal.span {(2 : ℤ)}) :
    (p₂.asIdeal.ResidueField ⊗[ℤ] ZMod 2) ≃ₗ[p₂.asIdeal.ResidueField] p₂.asIdeal.ResidueField := by
  let K := p₂.asIdeal.ResidueField
  have h2K : algebraMap ℤ K 2 = 0 :=
    Ideal.algebraMap_residueField_eq_zero.mpr (hp₂ ▸ Ideal.mem_span_singleton_self (2 : ℤ))
  have h2Add : Int.castAddHom K (2 : ℕ) = 0 := by
    simp only [Int.coe_castAddHom, Nat.cast_ofNat]
    simpa using h2K
  let φAdd : ZMod 2 →+ K := ZMod.lift 2 ⟨Int.castAddHom K, h2Add⟩
  let φ : ZMod 2 →ₗ[ℤ] K := φAdd.toIntLinearMap
  have hφ1 : φ 1 = 1 := by
    change ZMod.lift 2 ⟨Int.castAddHom K, h2Add⟩ ((1 : ℤ) : ZMod 2) = 1
    rw [ZMod.lift_coe]; simp
  let bil : K →ₗ[ℤ] ZMod 2 →ₗ[ℤ] K :=
    { toFun := fun a ↦
        { toFun := fun b ↦ a * φ b
          map_add' := fun x y ↦ by rw [map_add, mul_add]
          map_smul' := fun n x ↦ by
            rw [RingHom.id_apply, map_zsmul, zsmul_eq_mul, zsmul_eq_mul]; ring }
      map_add' := fun a₁ a₂ ↦ LinearMap.ext fun b ↦ add_mul a₁ a₂ (φ b)
      map_smul' := fun n a ↦ LinearMap.ext fun b ↦ by
        simp only [LinearMap.coe_mk, AddHom.coe_mk, RingHom.id_apply, zsmul_eq_mul,
          LinearMap.smul_apply, mul_assoc] }
  let toFAdd : K ⊗[ℤ] ZMod 2 →ₗ[ℤ] K := TensorProduct.lift bil
  let toF : K ⊗[ℤ] ZMod 2 →ₗ[K] K :=
    { toFun := toFAdd
      map_add' := toFAdd.map_add
      map_smul' := fun c z ↦ z.inductionOn (fun a b ↦ by
          change (c * a) * φ b = c * (a * φ b); exact mul_assoc c a (φ b))
        (fun u v hu hv ↦ by rw [smul_add, map_add, map_add, smul_add, hu, hv]) }
  let invF : K →ₗ[K] K ⊗[ℤ] ZMod 2 :=
    { toFun := fun a ↦ a ⊗ₜ[ℤ] (1 : ZMod 2)
      map_add' := fun a₁ a₂ ↦ TensorProduct.add_tmul a₁ a₂ 1
      map_smul' := fun c a ↦ by
        simp only [RingHom.id_apply, smul_eq_mul, TensorProduct.smul_tmul'] }
  refine LinearEquiv.ofLinearMap toF invF (LinearMap.ext fun a ↦ ?_) (LinearMap.ext fun z ↦ ?_)
  · change a * φ 1 = a; rw [hφ1, mul_one]
  · refine z.inductionOn (fun a b ↦ ?_) (fun u v hu hv ↦ by rw [map_add, map_add, hu, hv])
    change (a * φ b) ⊗ₜ[ℤ] (1 : ZMod 2) = a ⊗ₜ[ℤ] b
    fin_cases b
    · change (a * φ 0) ⊗ₜ[ℤ] (1 : ZMod 2) = a ⊗ₜ[ℤ] (0 : ZMod 2)
      rw [map_zero, mul_zero, TensorProduct.zero_tmul, TensorProduct.tmul_zero]
    · change (a * φ 1) ⊗ₜ[ℤ] (1 : ZMod 2) = a ⊗ₜ[ℤ] (1 : ZMod 2)
      rw [hφ1, mul_one]

/-- **Sharpness Counterexample 2 (dropping stalkwise flatness of `M` over `R`, in Lean with standard
axioms)**: on the
proper identity morphism `Spec ℤ ⟶ Spec ℤ` over the reduced Noetherian domain `ℤ`, the coherent
sheaf `M = tilde (ZMod 2)` fails stalkwise flatness (`¬ Module.Flat ℤ (ZMod 2)`), has fibre
cohomology dimensions `dim_{κ(0)} H⁰(X_{(0)}, M_{(0)}) = 0` and
`dim_{κ(2)} H⁰(X_{(2)}, M_{(2)}) = 1`, and therefore its fibrewise Euler characteristic
`p ↦ χ_{≤ 1}(X_p, M_p)` is **not** locally constant on `Spec ℤ`. -/
theorem not_flat_tilde_zmod_two_eulerChar_not_isLocallyConstant :
    let X : Scheme.{0} := Spec (.of ℤ)
    let M : X.Modules := tilde (ModuleCat.of (CommRingCat.of ℤ) (ZMod 2))
    IsProper (X ↘ Spec (.of ℤ)) ∧
    IsNoetherianRing ℤ ∧
    _root_.IsReduced ℤ ∧
    M.IsCoherent ∧
    ¬ Module.Flat ℤ (ZMod 2) ∧
    (¬ ∀ x : X, Module.Flat ℤ (M.presheaf.stalk x)) ∧
    (∃ p₀ p₂ : PrimeSpectrum ℤ,
      p₀.asIdeal = ⊥ ∧ p₂.asIdeal = Ideal.span {(2 : ℤ)} ∧
      Module.finrank p₀.asIdeal.ResidueField
        (Cohomology ((Scheme.Modules.pullback (pullback.fst (X ↘ Spec (.of ℤ))
          (Spec.map (CommRingCat.ofHom (algebraMap ℤ p₀.asIdeal.ResidueField))))).obj M) 0) = 0 ∧
      Module.finrank p₂.asIdeal.ResidueField
        (Cohomology ((Scheme.Modules.pullback (pullback.fst (X ↘ Spec (.of ℤ))
          (Spec.map (CommRingCat.ofHom (algebraMap ℤ p₂.asIdeal.ResidueField))))).obj M) 0) = 1) ∧
    ¬ IsLocallyConstant (fun p : PrimeSpectrum ℤ ↦
      Scheme.Modules.eulerCharBelow p.asIdeal.ResidueField
        (pullback (X ↘ Spec (.of ℤ))
          (Spec.map (CommRingCat.ofHom (algebraMap ℤ p.asIdeal.ResidueField))))
        ((Scheme.Modules.pullback (pullback.fst (X ↘ Spec (.of ℤ))
          (Spec.map (CommRingCat.ofHom (algebraMap ℤ p.asIdeal.ResidueField))))).obj M) 1) := by
  intro X M
  have hProper : IsProper (X ↘ Spec (.of ℤ)) := by rw [spec_over_spec_self]; infer_instance
  have hCoh : M.IsCoherent :=
    (Scheme.Modules.tilde_of_isCoherent_iff (R := ℤ) (ZMod 2)).mpr Module.isCoherent_of_finite
  let eΓAdd : Γ(M, ⊤) ≃+ ZMod 2 :=
    ((tilde.toTildeΓNatIso (R := CommRingCat.of ℤ)).app
      (ModuleCat.of (CommRingCat.of ℤ) (ZMod 2))).symm.toLinearEquiv.toAddEquiv
  have hNotFlatStalk : ¬ ∀ x : X, Module.Flat ℤ (M.presheaf.stalk x) := by
    intro hStalk
    have hStalk' : ∀ x : X,
        @Module.Flat ℤ (M.presheaf.stalk x) _ _ (M.stalkBaseModule x ℤ) := fun x ↦ by
      have hm : AddCommGroup.toIntModule (M.presheaf.stalk x) = M.stalkBaseModule x ℤ :=
        Subsingleton.elim _ _
      exact hm ▸ hStalk x
    have hFlatTop : Module.Flat ℤ
        (((Scheme.Modules.sectionsBasePresheafFunctor ℤ).obj M).obj (op ⊤)) :=
      flat_sectionsBase_of_flat_stalk (R := ℤ) M (isAffineOpen_top X) hStalk'
    have hFlatΓ : Module.Flat ℤ Γ(M, ⊤) := by
      have hm : ((((Scheme.Modules.sectionsBasePresheafFunctor ℤ).obj M).obj (op ⊤)).isModule :
          Module ℤ Γ(M, ⊤)) = AddCommGroup.toIntModule Γ(M, ⊤) := Subsingleton.elim _ _
      exact hm ▸ hFlatTop
    exact not_flat_int_zmod_two (Module.Flat.of_linearEquiv eΓAdd.toIntLinearEquiv.symm)
  obtain ⟨p₀, hp₀⟩ : ∃ p₀ : PrimeSpectrum ℤ, p₀.asIdeal = ⊥ := ⟨⟨⊥, inferInstance⟩, rfl⟩
  obtain ⟨p₂, hp₂⟩ : ∃ p₂ : PrimeSpectrum ℤ, p₂.asIdeal = Ideal.span {(2 : ℤ)} :=
    ⟨⟨Ideal.span {(2 : ℤ)}, (Ideal.span_singleton_prime (by decide)).mpr Int.prime_two⟩, rfl⟩
  have hfin0 : Module.finrank p₀.asIdeal.ResidueField
      (Cohomology ((Scheme.Modules.pullback (pullback.fst (X ↘ Spec (.of ℤ))
        (Spec.map (CommRingCat.ofHom (algebraMap ℤ p₀.asIdeal.ResidueField))))).obj M) 0) = 0 := by
    rw [finrank_intSpecFiber_cohomology_zero_eq M eΓAdd p₀]
    have h2ne : (2 : p₀.asIdeal.ResidueField) ≠ 0 := by
      intro h
      have h' : algebraMap ℤ p₀.asIdeal.ResidueField 2 = 0 := by simpa using h
      rw [Ideal.algebraMap_residueField_eq_zero, hp₀] at h'
      exact (by decide : (2 : ℤ) ≠ 0) (Ideal.mem_bot.mp h')
    have : Subsingleton (p₀.asIdeal.ResidueField ⊗[ℤ] ZMod 2) :=
      (subsingleton_iff_forall_eq 0).mpr fun z ↦ z.inductionOn (fun a b ↦ by
        have hmul : a = (2 : ℤ) • (a * (2 : p₀.asIdeal.ResidueField)⁻¹) := by
          rw [zsmul_eq_mul, Int.cast_ofNat, mul_comm, mul_assoc, inv_mul_cancel₀ h2ne, mul_one]
        conv_lhs => rw [hmul]
        rw [TensorProduct.smul_tmul]
        have h2b : (2 : ℤ) • b = 0 := by fin_cases b <;> decide
        rw [h2b, TensorProduct.tmul_zero])
        (fun u v hu hv ↦ by rw [hu, hv, add_zero])
    exact Module.finrank_zero_of_subsingleton
  have hfin2 : Module.finrank p₂.asIdeal.ResidueField
      (Cohomology ((Scheme.Modules.pullback (pullback.fst (X ↘ Spec (.of ℤ))
        (Spec.map (CommRingCat.ofHom (algebraMap ℤ p₂.asIdeal.ResidueField))))).obj M) 0) = 1 := by
    rw [finrank_intSpecFiber_cohomology_zero_eq M eΓAdd p₂,
      (residueFieldTwoTensorZModTwoEquiv p₂ hp₂).finrank_eq, Module.finrank_self]
  have hNotLC : ¬ IsLocallyConstant (fun p : PrimeSpectrum ℤ ↦
      Scheme.Modules.eulerCharBelow p.asIdeal.ResidueField
        (pullback (X ↘ Spec (.of ℤ))
          (Spec.map (CommRingCat.ofHom (algebraMap ℤ p.asIdeal.ResidueField))))
        ((Scheme.Modules.pullback (pullback.fst (X ↘ Spec (.of ℤ))
          (Spec.map (CommRingCat.ofHom (algebraMap ℤ p.asIdeal.ResidueField))))).obj M) 1) := by
    intro hlc
    have hEq := hlc.apply_eq_of_isPreconnected (isPreconnected_univ (α := PrimeSpectrum ℤ))
      (Set.mem_univ p₀) (Set.mem_univ p₂)
    rw [eulerCharBelow_one_eq_finrank_zero, eulerCharBelow_one_eq_finrank_zero,
      hfin0, hfin2, Nat.cast_zero, Nat.cast_one] at hEq
    exact zero_ne_one hEq
  exact ⟨hProper, inferInstance, inferInstance, hCoh, not_flat_int_zmod_two,
    hNotFlatStalk, ⟨p₀, p₂, hp₀, hp₂, hfin0, hfin2⟩, hNotLC⟩

end SharpnessCounterexamples

/-! ### 4. Semicontinuity, Euler Constancy, and Grauert's Base Change Theorem -/

section SemicontinuityAndGrauertTheorem

private lemma eulerCharBelow_eq_sum_finset_range {k : Type u} [Field k]
    {Z : Scheme.{u}} [Z.Over (Spec (.of k))] (N : Z.Modules) (n : ℕ) :
    Scheme.Modules.eulerCharBelow k Z N n =
      ∑ q ∈ Finset.range n, (-1 : ℤ) ^ q * (Module.finrank k (Cohomology N q) : ℤ) := by
  induction n with
  | zero => rw [Scheme.Modules.eulerCharBelow_zero, Finset.range_zero, Finset.sum_empty]
  | succ m ih => rw [Scheme.Modules.eulerCharBelow_succ, Finset.sum_range_succ, ih]

/-- **Grothendieck's Semicontinuity, Euler Characteristic Constancy, and Grauert Base-Change
Theorem**: for a proper morphism `X ⟶ Spec R` over a Noetherian ring `R` and a coherent
`𝒪_X`-module `M` flat over `R` (every stalk `M_x` is flat over `R`), gives:
(1) a uniform fibrewise amplitude bound `N` and fibrewise finite-dimensionality in all degrees;
(2) upper semicontinuity of `p ↦ dim_{κ(p)} H^q(X_p, M_p)` on `Spec R` for every `q`;
(3) local constancy of `p ↦ χ_{≤ N}(X_p, M_p)` for every uniform fibrewise vanishing bound `N`;
(4) over reduced `R`, if `h^q` is locally constant then `H^q(X, M)` is flat and projective over `R`
    and `cohomologyBaseChange H M q` is bijective for every base change `R → R'`;
(5) if `H^q(X_p, M_p) = 0` for all `p`, then `H^q(X, M) = 0` and (for `0 < q`)
    `cohomologyBaseChange H M (q - 1)` is bijective for every base change `R → R'`. -/
theorem semicontinuity_and_grauert_of_isProper
    {R : Type u} [CommRing R] [IsNoetherianRing R]
    {X : Scheme.{u}} [X.Over (Spec (.of R))] [IsProper (X ↘ Spec (.of R))]
    (M : X.Modules) [M.IsCoherent]
    (hFlat : ∀ x : X, Module.Flat R (M.presheaf.stalk x)) :
    (∃ N : ℕ, ∀ (p : PrimeSpectrum R),
      (∀ q : ℕ, N ≤ q →
        Subsingleton (Cohomology ((Scheme.Modules.pullback
          (pullback.fst (X ↘ Spec (.of R))
            (Spec.map (CommRingCat.ofHom (algebraMap R p.asIdeal.ResidueField))))).obj M) q)) ∧
      (∀ q : ℕ,
        FiniteDimensional p.asIdeal.ResidueField
          (Cohomology ((Scheme.Modules.pullback
            (pullback.fst (X ↘ Spec (.of R))
              (Spec.map (CommRingCat.ofHom (algebraMap R p.asIdeal.ResidueField))))).obj M) q))) ∧
    (∀ q : ℕ,
      UpperSemicontinuous fun p : PrimeSpectrum R ↦
        Module.finrank p.asIdeal.ResidueField
          (Cohomology ((Scheme.Modules.pullback
            (pullback.fst (X ↘ Spec (.of R))
              (Spec.map (CommRingCat.ofHom (algebraMap R p.asIdeal.ResidueField))))).obj M) q)) ∧
    (∀ N : ℕ,
      (∀ (p : PrimeSpectrum R) (q : ℕ), N ≤ q →
        Subsingleton (Cohomology ((Scheme.Modules.pullback
          (pullback.fst (X ↘ Spec (.of R))
            (Spec.map (CommRingCat.ofHom (algebraMap R p.asIdeal.ResidueField))))).obj M) q)) →
      IsLocallyConstant fun p : PrimeSpectrum R ↦
        Scheme.Modules.eulerCharBelow p.asIdeal.ResidueField
          (pullback (X ↘ Spec (.of R))
            (Spec.map (CommRingCat.ofHom (algebraMap R p.asIdeal.ResidueField))))
          ((Scheme.Modules.pullback
            (pullback.fst (X ↘ Spec (.of R))
              (Spec.map (CommRingCat.ofHom (algebraMap R p.asIdeal.ResidueField))))).obj M) N) ∧
    (_root_.IsReduced R → ∀ q : ℕ,
      IsLocallyConstant (fun p : PrimeSpectrum R ↦
        Module.finrank p.asIdeal.ResidueField
          (Cohomology ((Scheme.Modules.pullback
            (pullback.fst (X ↘ Spec (.of R))
              (Spec.map (CommRingCat.ofHom (algebraMap R p.asIdeal.ResidueField))))).obj M) q)) →
      Module.Flat R (Cohomology M q) ∧ Module.Projective R (Cohomology M q) ∧
        ∀ (R' : Type u) [CommRing R'] [Algebra R R']
          (Y : Scheme.{u}) [Y.Over (Spec (.of R'))] (g : Y ⟶ X)
          (H : IsPullback g (Y ↘ Spec (.of R')) (X ↘ Spec (.of R))
            (Spec.map (CommRingCat.ofHom (algebraMap R R')))),
          Function.Bijective (cohomologyBaseChange H M q)) ∧
    (∀ q : ℕ,
      (∀ p : PrimeSpectrum R,
        Subsingleton (Cohomology ((Scheme.Modules.pullback
          (pullback.fst (X ↘ Spec (.of R))
            (Spec.map (CommRingCat.ofHom (algebraMap R p.asIdeal.ResidueField))))).obj M) q)) →
      Subsingleton (Cohomology M q) ∧
        (0 < q → ∀ (R' : Type u) [CommRing R'] [Algebra R R']
          (Y : Scheme.{u}) [Y.Over (Spec (.of R'))] (g : Y ⟶ X)
          (H : IsPullback g (Y ↘ Spec (.of R')) (X ↘ Spec (.of R))
            (Spec.map (CommRingCat.ofHom (algebraMap R R')))),
          Function.Bijective (cohomologyBaseChange H M (q - 1)))) := by
  have hCompX : CompactSpace X := by
    have : IsCompact ((X ↘ Spec (.of R)) ⁻¹' Set.univ) :=
      QuasiCompact.isCompact_preimage (f := X ↘ Spec (.of R)) _ isOpen_univ isCompact_univ
    exact isCompact_univ_iff.mp (by simpa using this)
  obtain ⟨C, r, hBound, hFlatC, hEquivX, hBC⟩ := exists_bounded_flat_cechComplex_baseChange M hFlat
  have hFin (n : ℕ) : Module.Finite R (C.homology n) := by
    obtain ⟨e⟩ := hEquivX n
    have _ : Module.Finite R (Cohomology M n) := grauert_finCohom_proper M n
    exact Module.Finite.equiv e.symm
  have hFiberEquiv (p : PrimeSpectrum R) (q : ℕ) :
      Nonempty ((((extendScalarsComplex p.asIdeal.ResidueField).obj C).homology q : Type u) ≃ₗ[
        p.asIdeal.ResidueField]
        Cohomology ((Scheme.Modules.pullback
          (pullback.fst (X ↘ Spec (.of R))
            (Spec.map (CommRingCat.ofHom (algebraMap R p.asIdeal.ResidueField))))).obj M) q) :=
    (hBC p.asIdeal.ResidueField
      (pullback (X ↘ Spec (.of R))
        (Spec.map (CommRingCat.ofHom (algebraMap R p.asIdeal.ResidueField))))
      (pullback.fst (X ↘ Spec (.of R))
        (Spec.map (CommRingCat.ofHom (algebraMap R p.asIdeal.ResidueField))))
      (IsPullback.of_hasPullback (X ↘ Spec (.of R))
        (Spec.map (CommRingCat.ofHom (algebraMap R p.asIdeal.ResidueField)))) q).1
  have hFinrankEq (p : PrimeSpectrum R) (q : ℕ) :
      Module.finrank p.asIdeal.ResidueField
          (Cohomology ((Scheme.Modules.pullback
            (pullback.fst (X ↘ Spec (.of R))
              (Spec.map (CommRingCat.ofHom (algebraMap R p.asIdeal.ResidueField))))).obj M) q) =
        Module.finrank p.asIdeal.ResidueField
          ((((extendScalarsComplex p.asIdeal.ResidueField).obj C).homology q) : Type u) := by
    obtain ⟨e⟩ := hFiberEquiv p q
    exact e.finrank_eq.symm
  refine ⟨⟨r, fun p ↦ ⟨fun q hq ↦ ?_, fun q ↦ ?_⟩⟩, fun q ↦ ?_, fun N hN ↦ ?_,
    fun hRed q hlc ↦ ?_, fun q hvan ↦ ?_⟩
  · obtain ⟨e⟩ := hFiberEquiv p q
    have _ := subsingleton_homology_extendScalars_of_le C r hBound p.asIdeal.ResidueField hq
    exact e.symm.toEquiv.subsingleton
  · obtain ⟨e⟩ := hFiberEquiv p q
    have _ := finiteDimensional_homology_extendScalars C r hBound hFlatC hFin
      p.asIdeal.ResidueField q
    exact Module.Finite.equiv e
  · have husc := upperSemicontinuous_finrank_homology_fiber C r hBound hFlatC hFin q
    convert husc using 1
    ext p
    exact hFinrankEq p q
  · have hN' : ∀ (p : PrimeSpectrum R) (q : ℕ), N ≤ q →
        Subsingleton
          ((((extendScalarsComplex p.asIdeal.ResidueField).obj C).homology q) : Type u) :=
      fun p q hq ↦ by
        obtain ⟨e⟩ := hFiberEquiv p q
        have _ := hN p q hq
        exact e.toEquiv.subsingleton
    have hlc := isLocallyConstant_eulerChar_homology_fiber C r hBound hFlatC hFin N hN'
    convert hlc using 1
    ext p
    rw [eulerCharBelow_eq_sum_finset_range]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [hFinrankEq p q]
  · have _ : _root_.IsReduced R := hRed
    have hlc' : IsLocallyConstant fun p : PrimeSpectrum R ↦
        Module.finrank p.asIdeal.ResidueField
          ((((extendScalarsComplex p.asIdeal.ResidueField).obj C).homology q) : Type u) := by
      convert hlc using 1
      ext p
      exact (hFinrankEq p q).symm
    obtain ⟨hFlatH, hProjH, hBCH⟩ :=
      grauert_of_isLocallyConstant_finrank_homology_fiber C r hBound hFlatC hFin q hlc'
    obtain ⟨eX⟩ := hEquivX q
    exact ⟨Module.Flat.of_linearEquiv eX.symm, Module.Projective.of_equiv eX,
      fun R' _ _ Y _ g H ↦ (hBC R' Y g H q).2.mpr (hBCH R')⟩
  · have hvan' : ∀ p : PrimeSpectrum R,
        Subsingleton
          ((((extendScalarsComplex p.asIdeal.ResidueField).obj C).homology q) : Type u) :=
      fun p ↦ by
        obtain ⟨e⟩ := hFiberEquiv p q
        have _ := hvan p
        exact e.toEquiv.subsingleton
    obtain ⟨hSubH, hBCH⟩ :=
      vanishing_and_baseChange_of_forall_fiber_subsingleton C r hBound hFlatC hFin q hvan'
    obtain ⟨eX⟩ := hEquivX q
    exact ⟨eX.symm.toEquiv.subsingleton, fun hq R' _ _ Y _ g H ↦
      (hBC R' Y g H (q - 1)).2.mpr (hBCH hq R')⟩

end SemicontinuityAndGrauertTheorem

/-! ### 5. Standard Consequences -/

section SemicontinuityCorollaries

variable {R : Type u} [CommRing R] [IsNoetherianRing R]
  {X : Scheme.{u}} [X.Over (Spec (.of R))] [IsProper (X ↘ Spec (.of R))]
  (M : X.Modules) [M.IsCoherent]
  (hFlat : ∀ x : X, Module.Flat R (M.presheaf.stalk x))

include hFlat

/-- **Semicontinuity jump, vanishing, and minimal-rank strata**: for a proper morphism `X ⟶ Spec R`
over a Noetherian ring `R`, a coherent `R`-flat `𝒪_X`-module `M`, and any `q : ℕ`:
1. `p ↦ dim_{κ(p)} H^q(X_p, M_p)` is upper semicontinuous on `Spec R`;
2. every jump locus `{p | r ≤ h^q(X_p, M_p)}` is closed and every strict sublevel locus
   `{p | h^q(X_p, M_p) < r}` is open;
3. the vanishing locus `{p | H^q(X_p, M_p) = 0}` is open, so vanishing at `p₀` spreads to a
   neighbourhood `∀ᶠ p in 𝓝 p₀`;
4. if `R` is nontrivial, the minimal-rank locus `{p | ∀ p', h^q(X_p, M_p) ≤ h^q(X_{p'}, M_{p'})}`
   is nonempty and Zariski open. -/
theorem semicontinuity_strata_of_isProper (q : ℕ) :
    UpperSemicontinuous (fun p : PrimeSpectrum R ↦ Module.finrank p.asIdeal.ResidueField
      (Cohomology ((Scheme.Modules.pullback (pullback.fst (X ↘ Spec (.of R))
        (Spec.map (CommRingCat.ofHom (algebraMap R p.asIdeal.ResidueField))))).obj M) q)) ∧
    (∀ r : ℕ, IsClosed {p : PrimeSpectrum R | r ≤ Module.finrank p.asIdeal.ResidueField
      (Cohomology ((Scheme.Modules.pullback (pullback.fst (X ↘ Spec (.of R))
        (Spec.map (CommRingCat.ofHom (algebraMap R p.asIdeal.ResidueField))))).obj M) q)}) ∧
    (∀ r : ℕ, IsOpen {p : PrimeSpectrum R | Module.finrank p.asIdeal.ResidueField
      (Cohomology ((Scheme.Modules.pullback (pullback.fst (X ↘ Spec (.of R))
        (Spec.map (CommRingCat.ofHom (algebraMap R p.asIdeal.ResidueField))))).obj M) q) < r}) ∧
    IsOpen {p : PrimeSpectrum R | Subsingleton (Cohomology ((Scheme.Modules.pullback (pullback.fst
      (X ↘ Spec (.of R))
      (Spec.map (CommRingCat.ofHom (algebraMap R p.asIdeal.ResidueField))))).obj M) q)} ∧
    (∀ p₀ : PrimeSpectrum R,
      Subsingleton (Cohomology ((Scheme.Modules.pullback (pullback.fst (X ↘ Spec (.of R))
        (Spec.map (CommRingCat.ofHom (algebraMap R p₀.asIdeal.ResidueField))))).obj M) q) →
      ∀ᶠ p in 𝓝 p₀, Subsingleton (Cohomology ((Scheme.Modules.pullback (pullback.fst
        (X ↘ Spec (.of R))
        (Spec.map (CommRingCat.ofHom (algebraMap R p.asIdeal.ResidueField))))).obj M) q)) ∧
    (Nontrivial R →
      Set.Nonempty {p : PrimeSpectrum R | ∀ p' : PrimeSpectrum R,
        Module.finrank p.asIdeal.ResidueField (Cohomology ((Scheme.Modules.pullback (pullback.fst
          (X ↘ Spec (.of R))
          (Spec.map (CommRingCat.ofHom (algebraMap R p.asIdeal.ResidueField))))).obj M) q) ≤
        Module.finrank p'.asIdeal.ResidueField (Cohomology ((Scheme.Modules.pullback (pullback.fst
          (X ↘ Spec (.of R))
          (Spec.map (CommRingCat.ofHom (algebraMap R p'.asIdeal.ResidueField))))).obj M) q)} ∧
      IsOpen {p : PrimeSpectrum R | ∀ p' : PrimeSpectrum R,
        Module.finrank p.asIdeal.ResidueField (Cohomology ((Scheme.Modules.pullback (pullback.fst
          (X ↘ Spec (.of R))
          (Spec.map (CommRingCat.ofHom (algebraMap R p.asIdeal.ResidueField))))).obj M) q) ≤
        Module.finrank p'.asIdeal.ResidueField (Cohomology ((Scheme.Modules.pullback (pullback.fst
          (X ↘ Spec (.of R))
          (Spec.map (CommRingCat.ofHom (algebraMap R p'.asIdeal.ResidueField))))).obj M) q)}) := by
  obtain ⟨⟨_, hN⟩, hUSC, _⟩ := semicontinuity_and_grauert_of_isProper M hFlat
  have hUSCq := hUSC q
  have hOpenVan : IsOpen {p : PrimeSpectrum R | Subsingleton (Cohomology ((Scheme.Modules.pullback
      (pullback.fst (X ↘ Spec (.of R))
        (Spec.map (CommRingCat.ofHom (algebraMap R p.asIdeal.ResidueField))))).obj M) q)} := by
    have heq : {p : PrimeSpectrum R | Subsingleton (Cohomology ((Scheme.Modules.pullback
          (pullback.fst (X ↘ Spec (.of R))
            (Spec.map (CommRingCat.ofHom (algebraMap R p.asIdeal.ResidueField))))).obj M) q)} =
        {p : PrimeSpectrum R | Module.finrank p.asIdeal.ResidueField
          (Cohomology ((Scheme.Modules.pullback (pullback.fst (X ↘ Spec (.of R))
            (Spec.map (CommRingCat.ofHom (algebraMap R p.asIdeal.ResidueField))))).obj M) q) = 0} :=
      Set.ext fun p ↦ have := (hN p).2 q; Module.finrank_zero_iff.symm
    rw [heq]; exact isOpen_setOf_eq_zero_of_upperSemicontinuous hUSCq
  refine ⟨hUSCq, fun r ↦ isClosed_setOf_le_of_upperSemicontinuous hUSCq r,
    fun r ↦ isOpen_setOf_lt_of_upperSemicontinuous hUSCq r, hOpenVan,
    fun p₀ hp₀ ↦ hOpenVan.mem_nhds hp₀, fun hNT ↦ ?_⟩
  have _ : Nontrivial R := hNT
  exact exists_isOpen_nonempty_minimalLocus_of_upperSemicontinuous hUSCq

/-- **Local, preconnected, and integral-domain constancy of the fibrewise Euler characteristic**:
for a proper morphism `X ⟶ Spec R` over a Noetherian ring `R`, a coherent `R`-flat `𝒪_X`-module
`M`, and a uniform fibrewise vanishing bound `N`, the function `p ↦ χ_{≤ N}(X_p, M_p)` is locally
constant on `Spec R`, hence constant on every preconnected subset `s ⊆ Spec R` and globally
constant across all primes when `R` is an integral domain. -/
theorem eulerCharBelow_fiber_constancy_of_isProper (N : ℕ)
    (hN : ∀ (p : PrimeSpectrum R) (q : ℕ), N ≤ q → Subsingleton (Cohomology
      ((Scheme.Modules.pullback (pullback.fst (X ↘ Spec (.of R))
        (Spec.map (CommRingCat.ofHom (algebraMap R p.asIdeal.ResidueField))))).obj M) q)) :
    IsLocallyConstant (fun p : PrimeSpectrum R ↦
      Scheme.Modules.eulerCharBelow p.asIdeal.ResidueField
        (pullback (X ↘ Spec (.of R))
          (Spec.map (CommRingCat.ofHom (algebraMap R p.asIdeal.ResidueField))))
        ((Scheme.Modules.pullback (pullback.fst (X ↘ Spec (.of R))
          (Spec.map (CommRingCat.ofHom (algebraMap R p.asIdeal.ResidueField))))).obj M) N) ∧
    (∀ (s : Set (PrimeSpectrum R)), _root_.IsPreconnected s →
      ∀ p₁ ∈ s, ∀ p₂ ∈ s,
        Scheme.Modules.eulerCharBelow p₁.asIdeal.ResidueField
          (pullback (X ↘ Spec (.of R))
            (Spec.map (CommRingCat.ofHom (algebraMap R p₁.asIdeal.ResidueField))))
          ((Scheme.Modules.pullback (pullback.fst (X ↘ Spec (.of R))
            (Spec.map (CommRingCat.ofHom (algebraMap R p₁.asIdeal.ResidueField))))).obj M) N =
        Scheme.Modules.eulerCharBelow p₂.asIdeal.ResidueField
          (pullback (X ↘ Spec (.of R))
            (Spec.map (CommRingCat.ofHom (algebraMap R p₂.asIdeal.ResidueField))))
          ((Scheme.Modules.pullback (pullback.fst (X ↘ Spec (.of R))
            (Spec.map (CommRingCat.ofHom (algebraMap R p₂.asIdeal.ResidueField))))).obj M) N) ∧
    (IsDomain R → ∀ p₁ p₂ : PrimeSpectrum R,
      Scheme.Modules.eulerCharBelow p₁.asIdeal.ResidueField
        (pullback (X ↘ Spec (.of R))
          (Spec.map (CommRingCat.ofHom (algebraMap R p₁.asIdeal.ResidueField))))
        ((Scheme.Modules.pullback (pullback.fst (X ↘ Spec (.of R))
          (Spec.map (CommRingCat.ofHom (algebraMap R p₁.asIdeal.ResidueField))))).obj M) N =
      Scheme.Modules.eulerCharBelow p₂.asIdeal.ResidueField
        (pullback (X ↘ Spec (.of R))
          (Spec.map (CommRingCat.ofHom (algebraMap R p₂.asIdeal.ResidueField))))
        ((Scheme.Modules.pullback (pullback.fst (X ↘ Spec (.of R))
          (Spec.map (CommRingCat.ofHom (algebraMap R p₂.asIdeal.ResidueField))))).obj M) N) := by
  have hlc := (semicontinuity_and_grauert_of_isProper M hFlat).2.2.1 N hN
  refine ⟨hlc, fun s hs p₁ hp₁ p₂ hp₂ ↦ hlc.apply_eq_of_isPreconnected hs hp₁ hp₂,
    fun hDom p₁ p₂ ↦ ?_⟩
  have _ : IsDomain R := hDom
  exact hlc.apply_eq_of_isPreconnected (isPreconnected_univ (α := PrimeSpectrum R))
    (Set.mem_univ p₁) (Set.mem_univ p₂)

/-- **Grauert's base-change theorem and fibre-rank identification**: for a proper morphism
`X ⟶ Spec R` over a reduced Noetherian ring `R` and a coherent `R`-flat `𝒪_X`-module `M`, if
`p ↦ dim_{κ(p)} H^q(X_p, M_p)` is locally constant on `Spec R`, then `H^q(X, M)` is flat and
projective over `R`, `cohomologyBaseChange H M q` is bijective for every base change `R → R'`, and
`dim_{κ(p)} H^q(Y, g^* M) = dim_{κ(p)} (κ(p) ⊗_R H^q(X, M))` on every fibre pullback over `κ(p)`. -/
theorem grauert_baseChange_and_finrank_of_isProper [_root_.IsReduced R] (q : ℕ)
    (hlc : IsLocallyConstant fun p : PrimeSpectrum R ↦ Module.finrank p.asIdeal.ResidueField
      (Cohomology ((Scheme.Modules.pullback (pullback.fst (X ↘ Spec (.of R))
        (Spec.map (CommRingCat.ofHom (algebraMap R p.asIdeal.ResidueField))))).obj M) q)) :
    Module.Flat R (Cohomology M q) ∧ Module.Projective R (Cohomology M q) ∧
      (∀ (R' : Type u) [CommRing R'] [Algebra R R']
        (Y : Scheme.{u}) [Y.Over (Spec (.of R'))] (g : Y ⟶ X)
        (H : IsPullback g (Y ↘ Spec (.of R')) (X ↘ Spec (.of R))
          (Spec.map (CommRingCat.ofHom (algebraMap R R')))),
        Function.Bijective (cohomologyBaseChange H M q)) ∧
      (∀ (p : PrimeSpectrum R)
        (Y : Scheme.{u}) [Y.Over (Spec (.of p.asIdeal.ResidueField))] (g : Y ⟶ X),
        IsPullback g (Y ↘ Spec (.of p.asIdeal.ResidueField)) (X ↘ Spec (.of R))
          (Spec.map (CommRingCat.ofHom (algebraMap R p.asIdeal.ResidueField))) →
        Module.finrank p.asIdeal.ResidueField (Cohomology ((Scheme.Modules.pullback g).obj M) q) =
        Module.finrank p.asIdeal.ResidueField (p.asIdeal.Fiber (Cohomology M q))) := by
  obtain ⟨hFlatQ, hProjQ, hBC⟩ :=
    (semicontinuity_and_grauert_of_isProper M hFlat).2.2.2.1 ‹_root_.IsReduced R› q hlc
  exact ⟨hFlatQ, hProjQ, hBC, fun p Y _ g H ↦
    (LinearEquiv.ofBijective _ (hBC p.asIdeal.ResidueField Y g H)).finrank_eq.symm⟩

/-- **Global vanishing and shifted / degree-zero base change from fibrewise vanishing**: for a
proper morphism `X ⟶ Spec R` over a Noetherian ring `R` and a coherent `R`-flat `𝒪_X`-module `M`:
1. if `H^q(X_p, M_p) = 0` for all `p ∈ Spec R`, then `H^q(X, M) = 0` and (when `0 < q`)
   `cohomologyBaseChange H M (q - 1)` is bijective for every base change `R → R'`;
2. in particular, fibrewise `H¹`-vanishing yields universal degree-zero cohomology base change. -/
theorem vanishing_and_baseChange_of_forall_fiber_subsingleton_of_isProper :
    (∀ q : ℕ,
      (∀ p : PrimeSpectrum R, Subsingleton (Cohomology ((Scheme.Modules.pullback
        (pullback.fst (X ↘ Spec (.of R))
          (Spec.map (CommRingCat.ofHom (algebraMap R p.asIdeal.ResidueField))))).obj M) q)) →
      Subsingleton (Cohomology M q) ∧
        (0 < q → ∀ (R' : Type u) [CommRing R'] [Algebra R R']
          (Y : Scheme.{u}) [Y.Over (Spec (.of R'))] (g : Y ⟶ X)
          (H : IsPullback g (Y ↘ Spec (.of R')) (X ↘ Spec (.of R))
            (Spec.map (CommRingCat.ofHom (algebraMap R R')))),
          Function.Bijective (cohomologyBaseChange H M (q - 1)))) ∧
    ((∀ p : PrimeSpectrum R, Subsingleton (Cohomology ((Scheme.Modules.pullback
        (pullback.fst (X ↘ Spec (.of R))
          (Spec.map (CommRingCat.ofHom (algebraMap R p.asIdeal.ResidueField))))).obj M) 1)) →
      ∀ (R' : Type u) [CommRing R'] [Algebra R R']
        (Y : Scheme.{u}) [Y.Over (Spec (.of R'))] (g : Y ⟶ X)
        (H : IsPullback g (Y ↘ Spec (.of R')) (X ↘ Spec (.of R))
          (Spec.map (CommRingCat.ofHom (algebraMap R R')))),
        Function.Bijective (cohomologyBaseChange H M 0)) := by
  have hVan := (semicontinuity_and_grauert_of_isProper M hFlat).2.2.2.2
  exact ⟨hVan, fun hvan1 R' _ _ Y _ g H ↦ (hVan 1 hvan1).2 Nat.zero_lt_one R' Y g H⟩

end SemicontinuityCorollaries

end AlgebraicGeometry

end
