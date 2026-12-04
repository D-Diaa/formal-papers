module

public import TauCeti.AlgebraicGeometry.Grassmannian.Points

import PaperLib.AlgebraicGeometry.Grassmannian.Functoriality
import Mathlib.RingTheory.Flat.LocallyFree

/-!
# Extreme-Rank Collapse of Grassmannian Schemes

Let `R` be a commutative ring and let `M` be an `R`-module. Following Grothendieck's quotient
convention, `Module.Grassmannian.scheme R M k` glues the affine charts `Spec (ChartAlgebra R x)`
(`x : Fin k → M`) to represent `A ↦ G(k, A ⊗[R] M; A)`. This module establishes collapse to the
base scheme `Spec (.of R)` at both boundary ranks:

1. **Rank zero (`k = 0`)**: `topPoint R P` (`toSubmodule = ⊤`) is the unique element of
   `G(0, P; R)` for every `R` and `P`, so `toSpec R M 0 : scheme R M 0 ⟶ Spec (.of R)` is an
   isomorphism (`rankZeroIsoSpec`, `isIso_toSpec_zero`) for arbitrary `R` and `M`.
2. **Top rank (`k = n`)**: when `M` is finitely generated projective over `R` of constant stalk
   rank `n`, `botPoint hn` (`toSubmodule = ⊥`) is the unique element of `G(n, A ⊗[R] M; A)`
   (`uniqueTopRank`), so `toSpec R M n : scheme R M n ⟶ Spec (.of R)` is an isomorphism
   (`topRankIsoSpec`, `isIso_toSpec_of_rankAtStalk_eq`).

## Main declarations

* `Module.Grassmannian.topPoint`, `Module.Grassmannian.rankZeroIsoSpec`,
  `Module.Grassmannian.isIso_toSpec_zero`.
* `Module.Grassmannian.botPoint`, `Module.Grassmannian.uniqueTopRank`,
  `Module.Grassmannian.topRankIsoSpec`, `Module.Grassmannian.isIso_toSpec_of_rankAtStalk_eq`.
* `Module.Grassmannian.nonempty_scheme_int_fin_two_zero_and_two`.
-/

public section

open CategoryTheory AlgebraicGeometry TensorProduct

namespace Module.Grassmannian

/-! ### 1. Rank-zero collapse (`k = 0`) -/

section RankZero

/-- The full submodule `⊤ ≤ P` as the canonical point of `G(0, P; R)` for any `R` and `P`. -/
def topPoint (R : Type*) [CommRing R] (P : Type*) [AddCommGroup P] [Module R P] : G(0, P; R) where
  toSubmodule := ⊤
  finite_quotient := inferInstance
  projective_quotient := inferInstance
  rankAtStalk_eq _ := by simp

/-- Underlying submodule of `topPoint R P`. -/
theorem toSubmodule_topPoint (R : Type*) [CommRing R] (P : Type*) [AddCommGroup P] [Module R P] :
    (topPoint R P).toSubmodule = ⊤ := (rfl)

/-- Every point of `G(0, P; R)` has underlying submodule `⊤`. -/
@[simp, grind =]
theorem toSubmodule_eq_top_of_zero {R P : Type*} [CommRing R] [AddCommGroup P] [Module R P]
    (N : G(0, P; R)) : N.toSubmodule = ⊤ := by
  rw [← Submodule.Quotient.subsingleton_iff, ← Module.rankAtStalk_eq_zero_iff_subsingleton (R := R)]
  funext p; exact N.rankAtStalk_eq p

/-- Every element of `G(0, P; R)` equals `topPoint R P`. -/
theorem eq_topPoint {R P : Type*} [CommRing R] [AddCommGroup P] [Module R P] (N : G(0, P; R)) :
    N = topPoint R P := ext ((toSubmodule_eq_top_of_zero N).trans (toSubmodule_topPoint R P).symm)

end RankZero

section RankZeroScheme

universe u
variable (R M : Type u) [CommRing R] [AddCommGroup M] [Module R M]

private theorem toSpec_zero_comp_topPoint :
    toSpec R M 0 ≫ toSchemeHom (topPoint R (R ⊗[R] M)) = 𝟙 (scheme R M 0) :=
  scheme_hom_ext fun x ↦ by
    rw [Category.comp_id, chartι_toSpec_assoc]
    exact (toSchemeHom_map (Algebra.ofId R (ChartAlgebra R x)) (topPoint R (R ⊗[R] M))).symm.trans
      ((congrArg toSchemeHom ((eq_topPoint _).trans (eq_topPoint _).symm)).trans
        (toSchemeHom_chartHomEquiv_id x))

/-- For every commutative ring `R` and `R`-module `M`, `scheme R M 0` is canonically isomorphic to
`Spec (.of R)` via `toSpec R M 0` and `toSchemeHom (topPoint R (R ⊗[R] M))`. -/
noncomputable def rankZeroIsoSpec : scheme R M 0 ≅ Spec (.of R) where
  hom := toSpec R M 0
  inv := toSchemeHom (topPoint R (R ⊗[R] M))
  hom_inv_id := toSpec_zero_comp_topPoint R M
  inv_hom_id := (toSchemeHom_toSpec _).trans (Spec.map_id (CommRingCat.of R))

/-- Forward morphism of `rankZeroIsoSpec R M` is `toSpec R M 0`. -/
@[simp]
theorem rankZeroIsoSpec_hom : (rankZeroIsoSpec R M).hom = toSpec R M 0 := (rfl)

/-- Inverse morphism of `rankZeroIsoSpec R M` is `toSchemeHom (topPoint R (R ⊗[R] M))`. -/
@[simp]
theorem rankZeroIsoSpec_inv :
    (rankZeroIsoSpec R M).inv = toSchemeHom (topPoint R (R ⊗[R] M)) := (rfl)

/-- `toSpec R M 0 : scheme R M 0 ⟶ Spec (.of R)` is an isomorphism for arbitrary `R` and `M`. -/
instance isIso_toSpec_zero : IsIso (toSpec R M 0) := (rankZeroIsoSpec R M).isIso_hom

end RankZeroScheme

/-! ### 2. Top-rank collapse (`k = n`) -/

section TopRank

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  [Module.Finite R M] [Module.Projective R M] {n : ℕ}

/-- When `M` is finitely generated projective over `R` of constant stalk rank `n`, `⊥ ≤ A ⊗[R] M`
defines a canonical point of `G(n, A ⊗[R] M; A)` over any commutative `R`-algebra `A`. -/
def botPoint {A : Type*} [CommRing A] [Algebra R A]
    (hn : ∀ p : PrimeSpectrum R, Module.rankAtStalk M p = n) : G(n, A ⊗[R] M; A) where
  toSubmodule := ⊥
  finite_quotient := .equiv (Submodule.quotEquivOfEqBot ⊥ rfl).symm
  projective_quotient := .of_equiv (Submodule.quotEquivOfEqBot ⊥ rfl).symm
  rankAtStalk_eq q := by
    rw [congrFun (Module.rankAtStalk_eq_of_equiv (Submodule.quotEquivOfEqBot ⊥ rfl)) q,
      Module.rankAtStalk_baseChange, hn]

/-- Underlying submodule of `botPoint hn`. -/
@[grind =]
theorem toSubmodule_botPoint {A : Type*} [CommRing A] [Algebra R A]
    (hn : ∀ p : PrimeSpectrum R, Module.rankAtStalk M p = n) :
    (botPoint (A := A) hn).toSubmodule = ⊥ := (rfl)

/-- When `M` is finitely generated projective over `R` of constant stalk rank `n`, every point
`N : G(n, A ⊗[R] M; A)` has underlying submodule `⊥`. -/
@[grind =]
theorem toSubmodule_eq_bot_of_rankAtStalk_eq {A : Type*} [CommRing A] [Algebra R A]
    (hn : ∀ p : PrimeSpectrum R, Module.rankAtStalk M p = n) (N : G(n, A ⊗[R] M; A)) :
    N.toSubmodule = ⊥ := by
  rw [← N.toSubmodule.ker_mkQ, LinearMap.ker_eq_bot]
  exact (Module.bijective_of_surjective_of_rankAtStalk_eq N.toSubmodule.mkQ_surjective fun m _ ↦ by
    rw [Module.rankAtStalk_baseChange, hn, N.rankAtStalk_eq]).injective

/-- When `M` is finitely generated projective over `R` of constant stalk rank `n`,
`G(n, A ⊗[R] M; A)` has `botPoint hn` as its unique element. -/
@[instance_reducible]
def uniqueTopRank {A : Type*} [CommRing A] [Algebra R A]
    (hn : ∀ p : PrimeSpectrum R, Module.rankAtStalk M p = n) : Unique G(n, A ⊗[R] M; A) where
  default := botPoint hn
  uniq N := ext ((toSubmodule_eq_bot_of_rankAtStalk_eq hn N).trans (toSubmodule_botPoint hn).symm)

/-- Every element of `G(n, A ⊗[R] M; A)` equals `botPoint hn`. -/
theorem eq_botPoint {A : Type*} [CommRing A] [Algebra R A]
    (hn : ∀ p : PrimeSpectrum R, Module.rankAtStalk M p = n) (N : G(n, A ⊗[R] M; A)) :
    N = botPoint hn := (uniqueTopRank hn).uniq N

end TopRank

section TopRankScheme

universe u
variable {R M : Type u} [CommRing R] [AddCommGroup M] [Module R M]
  [Module.Finite R M] [Module.Projective R M] {n : ℕ}

private theorem toSpec_comp_botPoint (hn : ∀ p : PrimeSpectrum R, Module.rankAtStalk M p = n) :
    toSpec R M n ≫ toSchemeHom (botPoint (A := R) hn) = 𝟙 (scheme R M n) :=
  scheme_hom_ext fun x ↦ by
    rw [Category.comp_id, chartι_toSpec_assoc]
    exact (toSchemeHom_map (Algebra.ofId R (ChartAlgebra R x)) (botPoint (A := R) hn)).symm.trans
      ((congrArg toSchemeHom ((eq_botPoint hn _).trans (eq_botPoint hn _).symm)).trans
        (toSchemeHom_chartHomEquiv_id x))

/-- When `M` is finitely generated projective over `R` of constant stalk rank `n`, `scheme R M n`
is canonically isomorphic to `Spec (.of R)` via `toSpec R M n` and `toSchemeHom (botPoint hn)`. -/
noncomputable def topRankIsoSpec (hn : ∀ p : PrimeSpectrum R, Module.rankAtStalk M p = n) :
    scheme R M n ≅ Spec (.of R) where
  hom := toSpec R M n
  inv := toSchemeHom (botPoint (A := R) hn)
  hom_inv_id := toSpec_comp_botPoint hn
  inv_hom_id := (toSchemeHom_toSpec _).trans (Spec.map_id (CommRingCat.of R))

/-- Forward morphism of `topRankIsoSpec hn` is `toSpec R M n`. -/
@[simp]
theorem topRankIsoSpec_hom (hn : ∀ p : PrimeSpectrum R, Module.rankAtStalk M p = n) :
    (topRankIsoSpec hn).hom = toSpec R M n := (rfl)

/-- Inverse morphism of `topRankIsoSpec hn` is `toSchemeHom (botPoint hn)`. -/
@[simp]
theorem topRankIsoSpec_inv (hn : ∀ p : PrimeSpectrum R, Module.rankAtStalk M p = n) :
    (topRankIsoSpec hn).inv = toSchemeHom (botPoint (A := R) hn) := (rfl)

/-- When `M` is finitely generated projective over `R` of constant stalk rank `n`,
`toSpec R M n : scheme R M n ⟶ Spec (.of R)` is an isomorphism of schemes. -/
theorem isIso_toSpec_of_rankAtStalk_eq (hn : ∀ p : PrimeSpectrum R, Module.rankAtStalk M p = n) :
    IsIso (toSpec R M n) := (topRankIsoSpec hn).isIso_hom

end TopRankScheme

/-! ### 3. Concrete `[Nontrivial]` witness over `ℤ` -/

section Witness

/-- Concrete nontrivial witness over `ℤ` for extreme-rank Grassmannian collapse on `Fin 2 → ℤ`:
both `scheme ℤ (Fin 2 → ℤ) 0` and `scheme ℤ (Fin 2 → ℤ) 2` are nonempty, witnessed by transporting
a point of `Spec (.of ℤ)` along `(rankZeroIsoSpec ℤ (Fin 2 → ℤ)).inv` and
`(topRankIsoSpec (Module.rankAtStalk_fin_fun 2)).inv`. -/
theorem nonempty_scheme_int_fin_two_zero_and_two :
    Nonempty (scheme ℤ (Fin 2 → ℤ) 0) ∧ Nonempty (scheme ℤ (Fin 2 → ℤ) 2) := by
  obtain ⟨p⟩ : Nonempty (Spec (.of ℤ)) := inferInstance
  exact ⟨⟨(rankZeroIsoSpec ℤ (Fin 2 → ℤ)).inv p⟩,
    ⟨(topRankIsoSpec (R := ℤ) (M := Fin 2 → ℤ) (Module.rankAtStalk_fin_fun 2)).inv p⟩⟩

end Witness

end Module.Grassmannian
