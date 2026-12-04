module

public import PaperLib.AlgebraicGeometry.Cohomology.KodairaAkizukiNakano
public import PaperLib.AlgebraicGeometry.Cohomology.SerreGAGA

import PaperLib.AlgebraicGeometry.Cohomology.ProperFiniteness

/-!
# Cross-Pillar Consequences of Proper Finiteness, Kodaira–Akizuki–Nakano, and Serre GAGA

This module collects unmarked (under standard Lean axioms) Frobenius prime-spectrum and unit-group
identities and
consequences under standard Lean axioms of Grothendieck's proper coherence theorem
(`PaperLib.AlgebraicGeometry.Cohomology.ProperFiniteness`) and the Kodaira–Akizuki–Nakano
vanishing theorem (`PaperLib.AlgebraicGeometry.Cohomology.KodairaAkizukiNakano`), alongside
additional `@[megatheorem_corollary]` consequences of Serre's GAGA theorem
(`PaperLib.AlgebraicGeometry.Cohomology.SerreGAGA`), including cross-pillar GAGA transfers of
Kodaira–Akizuki–Nakano vanishing and Fano structure-sheaf acyclicity to complex analytifications.

No new `megatheorem`s are declared in this module. Sections 1–3 use only standard Lean axioms
(no
`.megatheoremAx` dependencies) and remain unmarked; Section 4 carries `@[megatheorem_corollary]`
on every declaration depending on `serre_gaga`. Pointwise unit Frobenius action and local-hom
instances are already provided by `TauCeti.map_iterateFrobenius_unit_eq_pow` and
`ExpChar.isLocalHom_iterateFrobenius` / `TauCeti.isLocalHom_frobenius`, so Section 1 supplies the
missing global function-level and monoid-homomorphism identities.

## Main declarations

* standard Lean axioms Frobenius prime-spectrum and unit-group identities:
  `PrimeSpectrum.comap_iterateFrobenius_eq_id`,
  `PrimeSpectrum.comap_frobenius_eq_id`,
  `PrimeSpectrum.isHomeomorph_comap_iterateFrobenius`,
  `PrimeSpectrum.isHomeomorph_comap_frobenius`,
  `Units.map_iterateFrobenius_eq_powMonoidHom`,
  `Units.map_frobenius_eq_powMonoidHom`,
  `Units.map_frobenius_apply`.
* Consequences (under standard Lean axioms) of Grothendieck's proper coherence theorem:
  `AlgebraicGeometry.Scheme.Hom.isCoherent_higherDirectImage_comp_and_iterated_of_isProper`,
  `AlgebraicGeometry.Scheme.Modules.moduleFinite_cohomology_bundles_and_differentials_of_isProper`,
  `AlgebraicGeometry.Scheme.Modules.eulerCharBelow_shortExact_of_isProper`.
* Consequences (under standard Lean axioms) of Kodaira–Akizuki–Nakano vanishing:
  `AlgebraicGeometry.kodaira_akizuki_nakano_finrank_sections_and_fano`.
* Additional `@[megatheorem_corollary]` consequences of Serre's GAGA theorem and cross-pillar
  analytic vanishing transfers:
  `AlgebraicGeometry.serre_gaga_end_aut_and_isZero`,
  `AlgebraicGeometry.serre_gaga_analytic_kodaira_and_fano_vanishing`.
-/

public section

open CategoryTheory Limits MonoidalCategory Opposite TopologicalSpace ZeroObject
open AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Scheme.Modules (Cohomology cohomologyFunctor)

universe u

/-! ### Section 1 — standard Lean axioms Frobenius `PrimeSpectrum` and Units Helpers -/

section FrobeniusHelpers

namespace PrimeSpectrum

/-- Over any commutative semiring `R` of exponential characteristic `p`, the pullback map on prime
spectra induced by the `n`-th Frobenius iterate `iterateFrobenius R p n` is the identity map on
`PrimeSpectrum R`. -/
@[simp]
theorem comap_iterateFrobenius_eq_id (R : Type*) [CommSemiring R] (p n : ℕ) [ExpChar R p] :
    PrimeSpectrum.comap (iterateFrobenius R p n) = id := by
  funext x
  ext a
  rw [PrimeSpectrum.comap_asIdeal, Ideal.mem_comap, iterateFrobenius_def]
  exact x.isPrime.pow_mem_iff_mem (p ^ n) (expChar_pow_pos R p n)

/-- Over any commutative semiring `R` of exponential characteristic `p`, the pullback map on prime
spectra induced by the Frobenius endomorphism `frobenius R p` is the identity map on
`PrimeSpectrum R`. -/
@[simp]
theorem comap_frobenius_eq_id (R : Type*) [CommSemiring R] (p : ℕ) [ExpChar R p] :
    PrimeSpectrum.comap (frobenius R p) = id := by
  rw [← iterateFrobenius_one (R := R) p]
  exact comap_iterateFrobenius_eq_id R p 1

/-- Over any commutative semiring `R` of exponential characteristic `p`, `PrimeSpectrum.comap` of
the `n`-th Frobenius iterate `iterateFrobenius R p n` is a homeomorphism of `PrimeSpectrum R`. -/
theorem isHomeomorph_comap_iterateFrobenius (R : Type*) [CommSemiring R] (p n : ℕ) [ExpChar R p] :
    IsHomeomorph (PrimeSpectrum.comap (iterateFrobenius R p n)) := by
  rw [comap_iterateFrobenius_eq_id]
  exact Homeomorph.refl (PrimeSpectrum R) |>.isHomeomorph

/-- Over any commutative semiring `R` of exponential characteristic `p`, `PrimeSpectrum.comap` of
the Frobenius endomorphism `frobenius R p` is a homeomorphism of `PrimeSpectrum R`. -/
theorem isHomeomorph_comap_frobenius (R : Type*) [CommSemiring R] (p : ℕ) [ExpChar R p] :
    IsHomeomorph (PrimeSpectrum.comap (frobenius R p)) := by
  rw [comap_frobenius_eq_id]
  exact Homeomorph.refl (PrimeSpectrum R) |>.isHomeomorph

end PrimeSpectrum

namespace Units

/-- Over any commutative semiring `R` of exponential characteristic `p`, the monoid endomorphism of
`Rˣ` induced by `iterateFrobenius R p n` equals the `(p ^ n)`-th power endomorphism. -/
theorem map_iterateFrobenius_eq_powMonoidHom (R : Type*) [CommSemiring R] (p n : ℕ)
    [ExpChar R p] :
    Units.map (iterateFrobenius R p n : R →* R) = powMonoidHom (p ^ n) := by
  ext u
  simp [iterateFrobenius_def]

/-- Over any commutative semiring `R` of exponential characteristic `p`, the monoid endomorphism of
`Rˣ` induced by `frobenius R p` equals the `p`-th power endomorphism. -/
theorem map_frobenius_eq_powMonoidHom (R : Type*) [CommSemiring R] (p : ℕ) [ExpChar R p] :
    Units.map (frobenius R p : R →* R) = powMonoidHom p := by
  ext u
  simp [frobenius_def]

/-- Over any commutative semiring `R` of exponential characteristic `p`, `frobenius R p` acts on
every unit `u : Rˣ` as `u ↦ u ^ p`. -/
@[simp]
theorem map_frobenius_apply {R : Type*} [CommSemiring R] (p : ℕ) [ExpChar R p] (u : Rˣ) :
    Units.map (frobenius R p : R →* R) u = u ^ p := by
  rw [map_frobenius_eq_powMonoidHom]
  rfl

end Units

end FrobeniusHelpers

/-! ### Section 2 — Additional Consequences (under standard Lean axioms) of `ProperFiniteness` -/

section ProperFinitenessConsequences

namespace AlgebraicGeometry.Scheme.Hom

/-- **Coherence of composed and iterated higher direct images along proper morphisms**: if
`f : X ⟶ Y` and `g : Y ⟶ Z` are proper morphisms with locally Noetherian target `Z`, then for every
coherent `𝒪_X`-module `M` and all `p, q : ℕ`, both `R^q (f ≫ g)_* M` and the Leray `E₂`-page sheaf
`R^p g_* (R^q f_* M)` are coherent on `Z`. -/
theorem isCoherent_higherDirectImage_comp_and_iterated_of_isProper
    {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) [IsProper f] [IsProper g]
    [IsLocallyNoetherian Z] (M : X.Modules) [M.IsCoherent] :
    (∀ q : ℕ, (((f ≫ g).higherDirectImage q).obj M).IsCoherent) ∧
    (∀ p q : ℕ, ((g.higherDirectImage p).obj ((f.higherDirectImage q).obj M)).IsCoherent) := by
  have _ : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian g
  refine ⟨fun q ↦ (f ≫ g).isCoherent_higherDirectImage_of_isProper M q, fun p q ↦ ?_⟩
  have _ : ((f.higherDirectImage q).obj M).IsCoherent :=
    f.isCoherent_higherDirectImage_of_isProper M q
  exact g.isCoherent_higherDirectImage_of_isProper ((f.higherDirectImage q).obj M) p

end AlgebraicGeometry.Scheme.Hom

namespace AlgebraicGeometry.Scheme.Modules

/-- **Finiteness of vector-bundle, line-bundle, and relative Hodge cohomology on proper schemes over
Noetherian rings**: for a proper scheme `X` over a Noetherian ring `R`, `H^q(X, E)` is a finitely
generated `R`-module for every finite locally free sheaf `E`, every invertible sheaf `L`, and (when
`X ↘ Spec R` is smooth) every sheaf of relative exterior `p`-forms `Ω^p_{X/R}` (hence
finite-dimensional over a field `k`). -/
theorem moduleFinite_cohomology_bundles_and_differentials_of_isProper
    {R : Type u} [CommRing R] [IsNoetherianRing R]
    {X : Scheme.{u}} [X.Over (Spec (.of R))] [IsProper (X ↘ Spec (.of R))] :
    (∀ (E : FiniteLocallyFreeSheaf X) (q : ℕ), Module.Finite R (Cohomology E.obj q)) ∧
    (∀ (L : InvertibleSheaf X) (q : ℕ), Module.Finite R (Cohomology L.obj q)) ∧
    (Smooth (X ↘ Spec (.of R)) →
      ∀ p q : ℕ, Module.Finite R (Cohomology (X.exteriorDifferentials R p) q)) := by
  have _ : IsLocallyNoetherian (Spec (.of R)) := isLocallyNoetherian_Spec.mpr ‹IsNoetherianRing R›
  have _ : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian (X ↘ Spec (.of R))
  have hFLF : ∀ (E : FiniteLocallyFreeSheaf X) (q : ℕ), Module.Finite R (Cohomology E.obj q) :=
    fun E q ↦ moduleFinite_cohomology_of_isProper E.obj q
  refine ⟨hFLF, fun L q ↦ hFLF ((InvertibleSheaf.toFiniteLocallyFree X).obj L) q, fun hSm p q ↦ ?_⟩
  have _ : Smooth (X ↘ Spec (.of R)) := hSm
  let E : FiniteLocallyFreeSheaf X :=
    (FiniteLocallyFreeSheaf.exteriorPower X p).obj
      (FiniteLocallyFreeSheaf.relativeDifferentials R X)
  have hobj : E.obj = X.exteriorDifferentials R p := by
    rw [FiniteLocallyFreeSheaf.exteriorPower_obj_obj,
      FiniteLocallyFreeSheaf.relativeDifferentials_obj, Scheme.exteriorDifferentials_def]
  rw [← hobj]
  exact hFLF E q

/-- **Additivity of the truncated Euler characteristic for short exact sequences of coherent sheaves
on proper `k`-schemes**: if `0 → S.X₁ → S.X₂ → S.X₃ → 0` is a short exact sequence on a proper
`k`-scheme `X` with `S.X₁` and `S.X₂` coherent and `H^n(X, S.X₁) = 0`, then
`χ_{≤ n}(X, S.X₂) = χ_{≤ n}(X, S.X₁) + χ_{≤ n}(X, S.X₃)`. -/
theorem eulerCharBelow_shortExact_of_isProper
    (k : Type u) [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
    [IsProper (X ↘ Spec (.of k))] {S : ShortComplex X.Modules} (hS : S.ShortExact)
    [S.X₁.IsCoherent] [S.X₂.IsCoherent] (n : ℕ)
    (hvan : Subsingleton (Cohomology S.X₁ n)) :
    eulerCharBelow k X S.X₂ n = eulerCharBelow k X S.X₁ n + eulerCharBelow k X S.X₃ n :=
  eulerCharBelow_eq_add k hS n
    (fun i _ _ ↦ finiteDimensional_cohomology_of_isProper S.X₁ i)
    (fun i _ ↦ finiteDimensional_cohomology_of_isProper S.X₂ i) hvan

end AlgebraicGeometry.Scheme.Modules

end ProperFinitenessConsequences

/-! ### Section 3 — Additional Consequences (under standard Lean axioms) of `KodairaAkizukiNakano`
-/

namespace AlgebraicGeometry

section KodairaConsequences

private lemma subsingleton_cohomology_congr_mod {X : Scheme.{u}} {M N : X.Modules} (e : M ≅ N)
    (q : ℕ) :
    Subsingleton (Cohomology M q) ↔ Subsingleton (Cohomology N q) :=
  ((cohomologyFunctor X q).mapIso e).addCommGroupIsoToAddEquiv.toEquiv.subsingleton_congr

/-- **Dimension vanishing, section lifting, and Fano Euler stabilization from Kodaira–Akizuki–Nakano
vanishing**: on a smooth projective `k`-scheme `X` of relative dimension `d` in characteristic zero:
1. for every ample invertible sheaf `L`, `dim_k H^q(X, Ω^p_{X/k} ⊗ L) = 0` (`p + q > d`),
   `dim_k H^q(X, Ω^p_{X/k} ⊗ L^∨) = 0` (`p + q < d`), `dim_k H^q(X, ω_{X/k} ⊗ L) = 0` (`q > 0`),
   and `dim_k H^q(X, L^∨) = 0` (`q < d`);
2. in any short exact sequence `0 → S.X₁ → S.X₂ → S.X₃ → 0`, `Γ(X, S.X₂) → Γ(X, S.X₃)` is
   surjective whenever `S.X₁ ≅ ω_{X/k} ⊗ L` (any `d`) or `S.X₁ ≅ L^∨` (`2 ≤ d`);
3. if the anticanonical class of `X` is ample, then `dim_k H^q(X, 𝒪_X) = 0` for all `q > 0` and
   `χ_{≤ m}(X, 𝒪_X) = dim_k H⁰(X, 𝒪_X)` for all `m ≥ 1`. -/
theorem kodaira_akizuki_nakano_finrank_sections_and_fano
    (k : Type u) [Field k] [CharZero k] (X : Scheme.{u}) [X.Over (Spec (.of k))] (d : ℕ)
    [SmoothOfRelativeDimension d (X ↘ Spec (.of k))] [X.IsProjectiveOver k] :
    let +zeta _ := SmoothOfRelativeDimension.smooth d (X ↘ Spec (.of k))
    (∀ (L : InvertibleSheaf X), L.IsAmple →
      (∀ p q : ℕ, d < p + q →
        Module.finrank k (Cohomology (X.exteriorDifferentials k p ⊗ L.obj) q) = 0) ∧
      (∀ p q : ℕ, p + q < d →
        Module.finrank k (Cohomology (X.exteriorDifferentials k p ⊗ L.dual.obj) q) = 0) ∧
      (∀ q : ℕ, 0 < q →
        Module.finrank k (Cohomology ((canonicalSheaf k X).obj ⊗ L.obj) q) = 0) ∧
      (∀ q : ℕ, q < d →
        Module.finrank k (Cohomology L.dual.obj q) = 0) ∧
      (∀ (S : ShortComplex X.Modules), S.ShortExact →
        Nonempty (S.X₁ ≅ (canonicalSheaf k X).obj ⊗ L.obj) →
        Function.Surjective ⇑(S.g.app ⊤)) ∧
      (2 ≤ d → ∀ (S : ShortComplex X.Modules), S.ShortExact →
        Nonempty (S.X₁ ≅ L.dual.obj) →
        Function.Surjective ⇑(S.g.app ⊤))) ∧
    ((anticanonicalClass k X).IsAmple →
      (∀ q : ℕ, 0 < q → Module.finrank k (Cohomology (𝟙_ X.Modules) q) = 0) ∧
      (∀ m : ℕ, 1 ≤ m →
        Scheme.Modules.eulerCharBelow k X (𝟙_ X.Modules) m =
          (Module.finrank k (Cohomology (𝟙_ X.Modules) 0) : ℤ))) := by
  let _ := SmoothOfRelativeDimension.smooth d (X ↘ Spec (.of k))
  refine ⟨fun L hL ↦ ⟨fun p q hpq ↦ ?_, fun p q hpq ↦ ?_, fun q hq ↦ ?_, fun q hq ↦ ?_,
    fun S hS ⟨e⟩ ↦ ?_, fun hd S hS ⟨e⟩ ↦ ?_⟩, fun hFano ↦ ⟨fun q hq ↦ ?_, fun m hm ↦ ?_⟩⟩
  · have _ := akizuki_nakano_vanishing_ample k X d L hL hpq
    exact Module.finrank_zero_of_subsingleton
  · have _ := akizuki_nakano_vanishing_dual k X d L hL hpq
    exact Module.finrank_zero_of_subsingleton
  · have _ := kodaira_vanishing_ample k X d L hL hq
    exact Module.finrank_zero_of_subsingleton
  · have _ := kodaira_vanishing_dual k X d L hL hq
    exact Module.finrank_zero_of_subsingleton
  · exact TauCeti.AlgebraicGeometry.Scheme.Modules.sections_surjective hS
      ((subsingleton_cohomology_congr_mod e 1).mpr
        (kodaira_vanishing_ample k X d L hL Nat.one_pos))
  · exact TauCeti.AlgebraicGeometry.Scheme.Modules.sections_surjective hS
      ((subsingleton_cohomology_congr_mod e 1).mpr
        (kodaira_vanishing_dual k X d L hL (by omega)))
  · have _ := (isCohomologicallyAcyclic_unit_of_isAmple_anticanonicalClass k X d
      hFano).subsingleton_cohomology_of_pos hq
    exact Module.finrank_zero_of_subsingleton
  · have hamp : Scheme.Modules.HasCohomologicalAmplitude (𝟙_ X.Modules) 0 :=
      Scheme.Modules.hasCohomologicalAmplitude_zero_iff.mpr
        (isCohomologicallyAcyclic_unit_of_isAmple_anticanonicalClass k X d hFano)
    rw [hamp.eulerCharBelow_eq k hm, Scheme.Modules.eulerCharBelow_succ,
      Scheme.Modules.eulerCharBelow_zero]
    ring

end KodairaConsequences

end AlgebraicGeometry

/-! ### Section 4 — Additional `@[megatheorem_corollary]` GAGA and Cross-Pillar Consequences -/

section SerreGAGACrossPillar

namespace AlgebraicGeometry

private noncomputable def modulePullbackUnitIso {X : Scheme.{0}} {Z : LocallyRingedSpace.{0}}
    (ι : Z ⟶ X.toLocallyRingedSpace) :
    (modulePullback ι).obj (𝟙_ X.Modules) ≅ SheafOfModules.unit Z.toSheafedSpace.ringCatSheaf :=
  let adj₁ := modulePullbackPushforwardAdjunction ι
  let adj₂ := SheafOfModules.pullbackPushforwardAdjunction.{0}
    (F := Opens.map ι.base) ι.toRingCatSheafHom
  let eL := adj₁.leftAdjointUniq adj₂
  let uIso := SheafOfModules.pullbackObjUnitToUnit (F := Opens.map ι.base) ι.toRingCatSheafHom
  have huIso : IsIso uIso :=
    SheafOfModules.instIsIsoPullbackObjUnitToUnitOfFinal ι.toRingCatSheafHom
  eL.app (𝟙_ X.Modules) ≪≫ @asIso _ _ _ _ uIso huIso

private lemma isZero_modulePullback_zero {X : Scheme.{0}} {Z : LocallyRingedSpace.{0}}
    (ι : Z ⟶ X.toLocallyRingedSpace) :
    IsZero ((modulePullback ι).obj (0 : X.Modules)) := by
  rw [IsZero.iff_id_eq_zero]
  exact ((modulePullbackPushforwardAdjunction ι).homEquiv 0 _).injective
    ((isZero_zero X.Modules).eq_of_src _ _)

private lemma isCoherent_exteriorDifferentials_tensor_invertible {X : Scheme.{0}}
    [X.Over (Spec (.of ℂ))] [IsLocallyNoetherian X] [Smooth (X ↘ Spec (.of ℂ))]
    (p : ℕ) (L : InvertibleSheaf X) :
    (X.exteriorDifferentials ℂ p ⊗ L.obj).IsCoherent := by
  let E : FiniteLocallyFreeSheaf X :=
    (FiniteLocallyFreeSheaf.exteriorPower X p).obj
      (FiniteLocallyFreeSheaf.relativeDifferentials ℂ X)
  have hobj : E.obj = X.exteriorDifferentials ℂ p := by
    rw [FiniteLocallyFreeSheaf.exteriorPower_obj_obj,
      FiniteLocallyFreeSheaf.relativeDifferentials_obj, Scheme.exteriorDifferentials_def]
  have hE : (X.exteriorDifferentials ℂ p).IsCoherent := hobj ▸ (inferInstance : E.obj.IsCoherent)
  let EL : FiniteLocallyFreeSheaf X := (InvertibleSheaf.toFiniteLocallyFree X).obj L
  have hL : L.obj.IsCoherent := inferInstanceAs EL.obj.IsCoherent
  exact inferInstance

private lemma isCoherent_invertibleObj {X : Scheme.{0}} [IsLocallyNoetherian X]
    (L : InvertibleSheaf X) : L.obj.IsCoherent :=
  let EL : FiniteLocallyFreeSheaf X := (InvertibleSheaf.toFiniteLocallyFree X).obj L
  inferInstanceAs EL.obj.IsCoherent

/-- **Endomorphism/automorphism isomorphisms and zero-object reflection under GAGA**: for every
projective `ℂ`-scheme `X`, there exists a complex analytification `(Z, ι)` such that for every
coherent `𝒪_X`-module `F`:
1. `modulePullback ι` induces bijections and multiplicative equivalences
   `End F ≃* End (ι^* F)` and `Aut F ≃* Aut (ι^* F)`;
2. `IsZero F ↔ IsZero (ι^* F)`. -/
@[megatheorem_corollary]
theorem serre_gaga_end_aut_and_isZero (X : Scheme.{0}) [X.Over (Spec (.of ℂ))]
    [X.IsProjectiveOver ℂ] :
    ∃ (Z : LocallyRingedSpace.{0}) (ι : Z ⟶ X.toLocallyRingedSpace),
      PaperLib.AlgebraicGeometry.IsComplexAnalytification X Z ι ∧
      ∀ (F : X.Modules) [F.IsCoherent],
        Function.Bijective ((modulePullback ι).mapEnd F) ∧
        Function.Bijective ((modulePullback ι).mapAut F) ∧
        Nonempty (End F ≃* End ((modulePullback ι).obj F)) ∧
        Nonempty (Aut F ≃* Aut ((modulePullback ι).obj F)) ∧
        (IsZero F ↔ IsZero ((modulePullback ι).obj F)) := by
  obtain ⟨Z, ι, hAn, hHom⟩ :=
    PaperLib.AlgebraicGeometry.serre_gaga_hom_bijective_and_isIso_iff X
  have hZero : IsZero ((modulePullback ι).obj (0 : X.Modules)) := isZero_modulePullback_zero ι
  refine ⟨Z, ι, hAn, fun F _ ↦ ?_⟩
  obtain ⟨hBij, hIso, _⟩ := hHom F F
  obtain ⟨_, _, hNonempty⟩ := hHom F (0 : X.Modules)
  have hEndBij : Function.Bijective ((modulePullback ι).mapEnd F) := by
    refine ⟨fun e₁ e₂ he ↦ End.ext (hBij.1 (congrArg End.asHom he)), fun β ↦ ?_⟩
    obtain ⟨α, hα⟩ := hBij.2 β.asHom
    exact ⟨End.of α, End.ext hα⟩
  have hAutBij : Function.Bijective ((modulePullback ι).mapAut F) := by
    refine ⟨fun e₁ e₂ he ↦
      Aut.ext (Iso.ext (hBij.1 (congrArg (fun e ↦ e.asIso.hom) he))), fun β ↦ ?_⟩
    obtain ⟨α, hα⟩ := hBij.2 β.asIso.hom
    have hα' : (modulePullback ι).map α = β.asIso.hom := hα
    have hαIso : IsIso α := (hIso α).mpr (by rw [hα']; exact β.asIso.isIso_hom)
    exact ⟨Aut.of (@asIso _ _ _ _ α hαIso), Aut.ext (Iso.ext hα)⟩
  refine ⟨hEndBij, hAutBij, ⟨MulEquiv.ofBijective _ hEndBij⟩, ⟨MulEquiv.ofBijective _ hAutBij⟩,
    ⟨fun hF ↦ hZero.of_iso ((modulePullback ι).mapIso (hF.iso (isZero_zero X.Modules))),
      fun hAnF ↦ ?_⟩⟩
  obtain ⟨e⟩ := hNonempty.mpr ⟨hAnF.iso hZero⟩
  exact (isZero_zero X.Modules).of_iso e

/-- **Cross-pillar analytic Kodaira–Akizuki–Nakano and Fano vanishing (GAGA + KAN)**: for every
smooth projective `ℂ`-scheme `X` of relative dimension `d`, there exists a complex analytification
`(Z, ι)` such that:
1. for every ample invertible sheaf `L` on `X`, `H^q(Z, ι^* (Ω^p_{X/ℂ} ⊗ L)) = 0` (`p + q > d`),
   `H^q(Z, ι^* (Ω^p_{X/ℂ} ⊗ L^∨)) = 0` (`p + q < d`), `H^q(Z, ι^* (ω_{X/ℂ} ⊗ L)) = 0` (`q > 0`),
   and `H^q(Z, ι^* L^∨) = 0` (`q < d`);
2. if the anticanonical class of `X` is ample, then both `H^q(Z, ι^* 𝒪_X)` and `H^q(Z, 𝒪_Z)` vanish
   for every `q > 0`. -/
@[megatheorem_corollary]
theorem serre_gaga_analytic_kodaira_and_fano_vanishing (X : Scheme.{0})
    [X.Over (Spec (.of ℂ))] (d : ℕ) [SmoothOfRelativeDimension d (X ↘ Spec (.of ℂ))]
    [X.IsProjectiveOver ℂ] :
    let +zeta _ := SmoothOfRelativeDimension.smooth d (X ↘ Spec (.of ℂ))
    ∃ (Z : LocallyRingedSpace.{0}) (ι : Z ⟶ X.toLocallyRingedSpace),
      PaperLib.AlgebraicGeometry.IsComplexAnalytification X Z ι ∧
      (∀ (L : InvertibleSheaf X), L.IsAmple →
        (∀ p q : ℕ, d < p + q →
          Subsingleton (CategoryTheory.Sheaf.H.{0}
            ((SheafOfModules.toSheaf.{0} Z.toSheafedSpace.ringCatSheaf).obj
              ((modulePullback ι).obj (X.exteriorDifferentials ℂ p ⊗ L.obj))) q)) ∧
        (∀ p q : ℕ, p + q < d →
          Subsingleton (CategoryTheory.Sheaf.H.{0}
            ((SheafOfModules.toSheaf.{0} Z.toSheafedSpace.ringCatSheaf).obj
              ((modulePullback ι).obj (X.exteriorDifferentials ℂ p ⊗ L.dual.obj))) q)) ∧
        (∀ q : ℕ, 0 < q →
          Subsingleton (CategoryTheory.Sheaf.H.{0}
            ((SheafOfModules.toSheaf.{0} Z.toSheafedSpace.ringCatSheaf).obj
              ((modulePullback ι).obj ((canonicalSheaf ℂ X).obj ⊗ L.obj))) q)) ∧
        (∀ q : ℕ, q < d →
          Subsingleton (CategoryTheory.Sheaf.H.{0}
            ((SheafOfModules.toSheaf.{0} Z.toSheafedSpace.ringCatSheaf).obj
              ((modulePullback ι).obj L.dual.obj)) q))) ∧
      ((anticanonicalClass ℂ X).IsAmple →
        (∀ q : ℕ, 0 < q →
          Subsingleton (CategoryTheory.Sheaf.H.{0}
            ((SheafOfModules.toSheaf.{0} Z.toSheafedSpace.ringCatSheaf).obj
              ((modulePullback ι).obj (𝟙_ X.Modules))) q)) ∧
        (∀ q : ℕ, 0 < q →
          Subsingleton (CategoryTheory.Sheaf.H.{0}
            ((SheafOfModules.toSheaf.{0} Z.toSheafedSpace.ringCatSheaf).obj
              (SheafOfModules.unit Z.toSheafedSpace.ringCatSheaf)) q))) := by
  have _ : IsLocallyNoetherian (Spec (.of ℂ)) := isLocallyNoetherian_Spec.mpr inferInstance
  have _ : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian (X ↘ Spec (.of ℂ))
  let _ := SmoothOfRelativeDimension.smooth d (X ↘ Spec (.of ℂ))
  obtain ⟨Z, ι, hAn, hCoh⟩ :=
    PaperLib.AlgebraicGeometry.serre_gaga_cohomology_bijective_and_vanishing_iff X
  refine ⟨Z, ι, hAn, fun L hL ↦ ⟨fun p q hpq ↦ ?_, fun p q hpq ↦ ?_, fun q hq ↦ ?_,
    fun q hq ↦ ?_⟩, fun hFano ↦ ?_⟩
  · have _ : (X.exteriorDifferentials ℂ p ⊗ L.obj).IsCoherent :=
      isCoherent_exteriorDifferentials_tensor_invertible p L
    exact (hCoh (X.exteriorDifferentials ℂ p ⊗ L.obj) q).2.2.mp
      (akizuki_nakano_vanishing_ample ℂ X d L hL hpq)
  · have _ : (X.exteriorDifferentials ℂ p ⊗ L.dual.obj).IsCoherent :=
      isCoherent_exteriorDifferentials_tensor_invertible p L.dual
    exact (hCoh (X.exteriorDifferentials ℂ p ⊗ L.dual.obj) q).2.2.mp
      (akizuki_nakano_vanishing_dual ℂ X d L hL hpq)
  · have _ : (canonicalSheaf ℂ X).obj.IsCoherent := isCoherent_invertibleObj (canonicalSheaf ℂ X)
    have _ : L.obj.IsCoherent := isCoherent_invertibleObj L
    have _ : ((canonicalSheaf ℂ X).obj ⊗ L.obj).IsCoherent := inferInstance
    exact (hCoh ((canonicalSheaf ℂ X).obj ⊗ L.obj) q).2.2.mp
      (kodaira_vanishing_ample ℂ X d L hL hq)
  · have _ : L.dual.obj.IsCoherent := isCoherent_invertibleObj L.dual
    exact (hCoh L.dual.obj q).2.2.mp (kodaira_vanishing_dual ℂ X d L hL hq)
  · have _ : (𝟙_ X.Modules).IsCoherent := inferInstance
    have hAcyc := isCohomologicallyAcyclic_unit_of_isAmple_anticanonicalClass ℂ X d hFano
    refine ⟨fun q hq ↦ (hCoh (𝟙_ X.Modules) q).2.2.mp (hAcyc.subsingleton_cohomology_of_pos hq),
      fun q hq ↦ ?_⟩
    have hPull : Subsingleton (CategoryTheory.Sheaf.H.{0}
          ((SheafOfModules.toSheaf.{0} Z.toSheafedSpace.ringCatSheaf).obj
            ((modulePullback ι).obj (𝟙_ X.Modules))) q) :=
      (hCoh (𝟙_ X.Modules) q).2.2.mp (hAcyc.subsingleton_cohomology_of_pos hq)
    let eS := (SheafOfModules.toSheaf.{0} Z.toSheafedSpace.ringCatSheaf).mapIso
      (modulePullbackUnitIso ι)
    refine ⟨fun a b ↦ ?_⟩
    have hab := Subsingleton.elim (CategoryTheory.Sheaf.H.map eS.inv q a)
      (CategoryTheory.Sheaf.H.map eS.inv q b)
    have ha := CategoryTheory.Sheaf.H.map_comp_apply eS.inv eS.hom a
    have hb := CategoryTheory.Sheaf.H.map_comp_apply eS.inv eS.hom b
    rw [eS.inv_hom_id, CategoryTheory.Sheaf.H.map_id_apply] at ha hb
    rw [ha, hb, hab]

end AlgebraicGeometry

end SerreGAGACrossPillar
