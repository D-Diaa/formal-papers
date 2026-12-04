/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.AlgebraicGeometry.Analytification.ProjectiveSpace
public import PaperLib.AlgebraicGeometry.Modules.Coherent.Basic
public import PaperLib.AlgebraicGeometry.Modules.Coherent.Oka
public import PaperLib.AlgebraicGeometry.Modules.Coherent.WeakSerre
public import TauCeti.AlgebraicGeometry.Cohomology.ClosedImmersion.Linear
public import TauCeti.AlgebraicGeometry.Cohomology.LongExactSequence
public import TauCeti.AlgebraicGeometry.Cohomology.ProjectiveSpace.HigherCohomology
public import TauCeti.AlgebraicGeometry.Cohomology.ProjectiveSpace.Vanishing
public import TauCeti.AlgebraicGeometry.LineBundle.Dual
public import TauCeti.AlgebraicGeometry.LineBundle.Pullback
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveOver
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.LocalTriviality
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Quasicoherent
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.TensorProduct

import TauCeti.AlgebraicGeometry.Cohomology.ClosedImmersion.Basic
import TauCeti.AlgebraicGeometry.Modules.Biprod
import TauCeti.AlgebraicGeometry.Modules.Localization
import TauCeti.AlgebraicGeometry.Modules.Pullback.Monoidal.Basic
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Colimits
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.FiniteType
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Pushforward.Finite
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.BaseChange
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Basic
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ClosedImmersion
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Ample
import TauCeti.LinearAlgebra.SymmetricAlgebra.GradedMap

/-!
# Serre's Theorem A, Cohomology Finiteness, and Serre Vanishing on Projective Schemes

This module establishes Serre's Theorem A on projective spectra, cohomology finiteness, and Serre
vanishing on projective spaces and projective schemes over Noetherian rings, entirely under
standard Lean axioms:

1. **Exact-sequence finiteness helpers and categorical projection formula**: over a Noetherian
   commutative ring `R`, finite generation propagates along three-term exact sequences and long
   exact cohomology sequences; moreover,
   `(pushforward f).obj M ⊗ L.obj ≅ (pushforward f).obj (M ⊗ f^* L)` holds for every scheme
   morphism `f` and every invertible sheaf `L`.
2. **Clearing denominators and Serre's Theorem A on `Proj 𝒜` and `ℙ^{n+1}_R`**: when `Proj 𝒜`
   is covered by finitely many degree-one standard affine opens `D₊(f_i)`, every section of a
   quasi-coherent sheaf `F` on `D₊(f_i)` lifts to a morphism `𝒪(-m) ⟶ F` for all sufficiently
   large `m : ℕ`. Consequently, every quasi-coherent sheaf of finite type `F` admits an
   epimorphism from a finite direct sum of negative twisting sheaves (and on `ℙ^{n+1}_R`, from a
   nonempty finite direct sum of copies of a single `𝒪(-m)`).
3. **Serre finiteness and Serre vanishing on `ℙ^{n+1}_R`**: by descending induction on the
   cohomological degree `q`, every coherent sheaf `F` on `ℙ^{n+1}_R` over a Noetherian ring `R`
   has finitely generated `R`-module cohomology `H^q(ℙ^{n+1}_R, F)` for all `q : ℕ`, and satisfies
   `H^q(ℙ^{n+1}_R, F ⊗ 𝒪(d)) = 0` for all `q > 0` and all sufficiently large `d : ℕ`.
4. **Transfer to arbitrary projective schemes, `Proj (Sym_R M)`, and closed subschemes of `ℙ^N_R`**:
   every projective scheme over a Noetherian ring `R` embeds into some `ℙ^{n+1}_R`, giving
   cohomology finiteness for all coherent sheaves on projective `R`-schemes, finite-type
   quasi-coherent sheaves on `Proj (Sym_R M)` (for any finite free `M`), and finite-type
   quasi-coherent sheaves on closed subschemes of `projectiveSpace R N`, as well as Serre
   vanishing for closed subschemes of `ℙ^{n+1}_R`.

## Main definitions

* `PaperLib.AlgebraicGeometry.ProperFiniteness.cohomologyIsoBaseLinearEquiv`: `R`-linear
  cohomology equivalence induced by an isomorphism of `𝒪_X`-modules.
* `PaperLib.AlgebraicGeometry.ProperFiniteness.biprodShortComplex`,
  `PaperLib.AlgebraicGeometry.ProperFiniteness.finDirectSum1`,
  `PaperLib.AlgebraicGeometry.ProperFiniteness.finDirectSum1Desc`,
  `PaperLib.AlgebraicGeometry.ProperFiniteness.finDirectSum1Inl`: split biproduct short complex
  and recursive nonempty finite direct sums of copies of a sheaf.
* `PaperLib.AlgebraicGeometry.ProperFiniteness.tensorRightEquiv`,
  `PaperLib.AlgebraicGeometry.ProperFiniteness.invertibleTensorDualIsoUnit`,
  `PaperLib.AlgebraicGeometry.ProperFiniteness.invertibleDualTensorIsoUnit`,
  `PaperLib.AlgebraicGeometry.ProperFiniteness.finDirectSum1TensorRightIso`,
  `PaperLib.AlgebraicGeometry.ProperFiniteness.pushforwardTensorInvertibleIso`:
  tensor-right auto-equivalence and categorical projection formula for invertible sheaves.
* `PaperLib.AlgebraicGeometry.ProperFiniteness.symMod`,
  `PaperLib.AlgebraicGeometry.ProperFiniteness.symGraded`,
  `PaperLib.AlgebraicGeometry.ProperFiniteness.projSpace`,
  `PaperLib.AlgebraicGeometry.ProperFiniteness.coord`,
  `PaperLib.AlgebraicGeometry.ProperFiniteness.chartOpen`: standard coordinates and affine charts
  on `ℙ^{n+1}_R = Proj (Sym_R (Fin (n + 2) → R))`.

## Main results

* `PaperLib.AlgebraicGeometry.ProperFiniteness.moduleFinite_of_exact`,
  `PaperLib.AlgebraicGeometry.ProperFiniteness.moduleFinite_cohomology_X₁`,
  `PaperLib.AlgebraicGeometry.ProperFiniteness.moduleFinite_cohomology_X₂`,
  `PaperLib.AlgebraicGeometry.ProperFiniteness.moduleFinite_cohomology_X₃`,
  `PaperLib.AlgebraicGeometry.ProperFiniteness.moduleFinite_cohomology_zero_of_mono`,
  `PaperLib.AlgebraicGeometry.ProperFiniteness.subsingleton_cohomology_X₂`,
  `PaperLib.AlgebraicGeometry.ProperFiniteness.subsingleton_cohomology_X₃`: exact-sequence
  finiteness and vanishing helpers.
* `PaperLib.AlgebraicGeometry.ProperFiniteness.exists_twistingSheaf_hom_hitting_section_ge`,
  `PaperLib.AlgebraicGeometry.ProperFiniteness.exists_twistingSheaf_hom_hitting_section`,
  `PaperLib.AlgebraicGeometry.ProperFiniteness.exists_hom_twistingSheafNeg_app_eq`,
  `PaperLib.AlgebraicGeometry.ProperFiniteness.epi_of_surjective_on_affineCover`,
  `PaperLib.AlgebraicGeometry.ProperFiniteness.exists_epi_biproduct_twistingSheaf`,
  `PaperLib.AlgebraicGeometry.ProperFiniteness.exists_epi_finDirectSum1_twistingSheafNeg`:
  clearing denominators and Serre's Theorem A on `Proj 𝒜` and `ℙ^{n+1}_R`.
* `PaperLib.AlgebraicGeometry.ProperFiniteness.moduleFinite_cohomology_projSpace`,
  `PaperLib.AlgebraicGeometry.ProperFiniteness.serre_vanishing_projSpace`:
  Serre finiteness and Serre vanishing on `ℙ^{n+1}_R` over a Noetherian ring `R`.
* In `PaperLib.AlgebraicGeometry.ProperFiniteness`:
  `exists_closedImmersion_projSpace_of_isProjectiveOver`,
  `moduleFinite_cohomology_of_isProjectiveOver`, `serre_vanishing_of_closedImmersion_projSpace`,
  `finite_cohomology_proj_symmetricAlgebra`, and
  `finite_cohomology_of_isClosedImmersion_projectiveSpace`: cohomology finiteness and Serre
  vanishing for projective schemes, `Proj (Sym_R M)`, and closed subschemes of
  `projectiveSpace R N`.

## References

* J.-P. Serre, *Faisceaux algébriques cohérents*, Ann. of Math. (2) **61** (1955), no. 2, 197–278,
  DOI `10.2307/1969915`.
* A. Grothendieck and J. Dieudonné, *Éléments de géométrie algébrique : III. Étude cohomologique
  des faisceaux cohérents, Première partie*, Publ. Math. Inst. Hautes Études Sci. **11** (1961),
  DOI `10.1007/bf02684273`.
* R. Hartshorne, *Algebraic Geometry*, Graduate Texts in Mathematics **52**, Springer, 1977,
  DOI `10.1007/978-1-4757-3849-0`.
* Q. Liu, *Algebraic Geometry and Arithmetic Curves*, Oxford University Press, 2002,
  DOI `10.1093/oso/9780198502845.001.0001`.

## Tags

serre finiteness, serre vanishing, serre theorem a, projective space, coherent sheaf, cohomology
-/

public section

noncomputable section

open CategoryTheory Limits MonoidalCategory Opposite TopologicalSpace
open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open TauCeti TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Scheme.Modules

universe u

namespace PaperLib.AlgebraicGeometry.ProperFiniteness

/-! ### Section 1 — Exact-Sequence Finiteness and Projection Formula -/

section ExactSequenceHelpers

variable {R : Type u} [CommRing R] [IsNoetherianRing R]

/-- Over a Noetherian ring `R`, if `M₁ → M₂ → M₃` is exact and both `M₁` and `M₃` are finitely
generated `R`-modules, then `M₂` is finitely generated. -/
theorem moduleFinite_of_exact {M₁ M₂ M₃ : Type*}
    [AddCommGroup M₁] [AddCommGroup M₂] [AddCommGroup M₃]
    [Module R M₁] [Module R M₂] [Module R M₃]
    {f : M₁ →ₗ[R] M₂} {g : M₂ →ₗ[R] M₃} (hex : Function.Exact f g)
    [Module.Finite R M₁] [Module.Finite R M₃] :
    Module.Finite R M₂ := by
  have hrange : Module.Finite R (LinearMap.range f) :=
    Module.Finite.of_surjective f.rangeRestrict (LinearMap.surjective_rangeRestrict f)
  have hker : LinearMap.range f = LinearMap.ker g :=
    Submodule.ext fun x ↦ (hex x).symm
  have hquot : Module.Finite R (M₂ ⧸ LinearMap.range f) := by
    rw [hker]
    have hinj : Function.Injective (Submodule.liftQ (LinearMap.ker g) g le_rfl) :=
      LinearMap.ker_eq_bot.mp (Submodule.ker_liftQ_eq_bot _ _ _ le_rfl)
    exact Module.Finite.of_injective (Submodule.liftQ (LinearMap.ker g) g le_rfl) hinj
  exact Module.Finite.of_submodule_quotient (LinearMap.range f)

/-- If `0 → S.X₁ → S.X₂ → S.X₃ → 0` is short exact on `X` over a Noetherian ring `R` and
`Hⁱ(X, S.X₁)` and `Hⁱ(X, S.X₃)` are finitely generated, then so is `Hⁱ(X, S.X₂)`. -/
theorem moduleFinite_cohomology_X₂ {X : Scheme.{u}} [X.Over (Spec (.of R))]
    {S : ShortComplex X.Modules} (hS : S.ShortExact) (i : ℕ)
    [Module.Finite R (Cohomology S.X₁ i)] [Module.Finite R (Cohomology S.X₃ i)] :
    Module.Finite R (Cohomology S.X₂ i) := by
  have hex : Function.Exact (cohomologyMapBaseLinear R X S.f i)
      (cohomologyMapBaseLinear R X S.g i) := by
    rw [coe_cohomologyMapBaseLinear, coe_cohomologyMapBaseLinear]
    exact exact_cohomologyMap_cohomologyMap hS i
  exact moduleFinite_of_exact hex

/-- If `0 → S.X₁ → S.X₂ → S.X₃ → 0` is short exact on `X` over a Noetherian ring `R` and
`Hⁿ⁰(X, S.X₃)` and `Hⁿ¹(X, S.X₂)` are finitely generated (`n₀ + 1 = n₁`), then so is
`Hⁿ¹(X, S.X₁)`. -/
theorem moduleFinite_cohomology_X₁ {X : Scheme.{u}} [X.Over (Spec (.of R))]
    {S : ShortComplex X.Modules} (hS : S.ShortExact) (n₀ n₁ : ℕ) (h : n₀ + 1 = n₁)
    [Module.Finite R (Cohomology S.X₃ n₀)] [Module.Finite R (Cohomology S.X₂ n₁)] :
    Module.Finite R (Cohomology S.X₁ n₁) := by
  have hex : Function.Exact (cohomologyδBaseLinear R X hS n₀ n₁ h)
      (cohomologyMapBaseLinear R X S.f n₁) := by
    simpa only [coe_cohomologyδBaseLinear, coe_cohomologyMapBaseLinear] using
      exact_cohomologyδ_cohomologyMap hS n₀ n₁ h
  exact moduleFinite_of_exact hex

/-- If `0 → S.X₁ → S.X₂ → S.X₃ → 0` is short exact on `X` over a Noetherian ring `R` and
`Hⁱ(X, S.X₂)` and `Hⁱ⁺¹(X, S.X₁)` are finitely generated, then so is `Hⁱ(X, S.X₃)`. -/
theorem moduleFinite_cohomology_X₃ {X : Scheme.{u}} [X.Over (Spec (.of R))]
    {S : ShortComplex X.Modules} (hS : S.ShortExact) (i : ℕ)
    [Module.Finite R (Cohomology S.X₂ i)] [Module.Finite R (Cohomology S.X₁ (i + 1))] :
    Module.Finite R (Cohomology S.X₃ i) :=
  moduleFinite_of_exact (exact_cohomologyMapBaseLinear_cohomologyδBaseLinear R X hS i)

/-- A monomorphism `M ⟶ N` embeds `H⁰(X, M)` into `H⁰(X, N)`, so `H⁰(X, M)` is finitely
generated over a Noetherian ring `R` whenever `H⁰(X, N)` is. -/
theorem moduleFinite_cohomology_zero_of_mono {X : Scheme.{u}} [X.Over (Spec (.of R))]
    {M N : X.Modules} (f : M ⟶ N) [Mono f] [Module.Finite R (Cohomology N 0)] :
    Module.Finite R (Cohomology M 0) :=
  Module.Finite.of_injective (cohomologyMapBaseLinear R X f 0)
    (by simpa only [coe_cohomologyMapBaseLinear] using cohomologyMap_injective f)

end ExactSequenceHelpers

section SubsingletonAndBiprodHelpers

/-- In a short exact sequence `0 → S.X₁ → S.X₂ → S.X₃ → 0`, if `Hⁱ(X, S.X₂)` and `Hⁱ⁺¹(X, S.X₁)`
vanish, then `Hⁱ(X, S.X₃)` vanishes. -/
theorem subsingleton_cohomology_X₃ {X : Scheme.{u}}
    {S : ShortComplex X.Modules} (hS : S.ShortExact) (i : ℕ)
    [Subsingleton (Cohomology S.X₂ i)] [Subsingleton (Cohomology S.X₁ (i + 1))] :
    Subsingleton (Cohomology S.X₃ i) := by
  refine subsingleton_iff.mpr fun x y ↦ ?_
  have h0 (z : Cohomology S.X₃ i) : z = 0 := by
    have hδ : cohomologyδ hS i (i + 1) rfl z = 0 := Subsingleton.elim _ _
    obtain ⟨w, hw⟩ := (exact_cohomologyMap_cohomologyδ hS i (i + 1) rfl z).mp hδ
    rw [Subsingleton.elim w 0, map_zero] at hw
    exact hw.symm
  rw [h0 x, h0 y]

/-- In a short exact sequence `0 → S.X₁ → S.X₂ → S.X₃ → 0`, if `Hⁱ(X, S.X₁)` and `Hⁱ(X, S.X₃)`
vanish, then `Hⁱ(X, S.X₂)` vanishes. -/
theorem subsingleton_cohomology_X₂ {X : Scheme.{u}}
    {S : ShortComplex X.Modules} (hS : S.ShortExact) (i : ℕ)
    [Subsingleton (Cohomology S.X₁ i)] [Subsingleton (Cohomology S.X₃ i)] :
    Subsingleton (Cohomology S.X₂ i) := by
  refine subsingleton_iff.mpr fun x y ↦ ?_
  have h0 (z : Cohomology S.X₂ i) : z = 0 := by
    have hg : cohomologyMap S.g i z = 0 := Subsingleton.elim _ _
    obtain ⟨w, hw⟩ := (exact_cohomologyMap_cohomologyMap hS i z).mp hg
    rw [Subsingleton.elim w 0, map_zero] at hw
    exact hw.symm
  rw [h0 x, h0 y]

/-- Cohomology of isomorphic sheaves is `R`-linearly equivalent over a base ring `R`. -/
def cohomologyIsoBaseLinearEquiv {R : Type u} [CommRing R] {X : Scheme.{u}}
    [X.Over (Spec (.of R))] {M N : X.Modules} (e : M ≅ N) (q : ℕ) :
    Cohomology M q ≃ₗ[R] Cohomology N q :=
  LinearEquiv.ofLinearMap
    (cohomologyMapBaseLinear R X e.hom q)
    (cohomologyMapBaseLinear R X e.inv q)
    (by
      ext x
      rw [LinearMap.comp_apply, LinearMap.id_apply, ← LinearMap.comp_apply,
        ← cohomologyMapBaseLinear_comp, Iso.inv_hom_id, cohomologyMapBaseLinear_id,
        LinearMap.id_apply])
    (by
      ext x
      rw [LinearMap.comp_apply, LinearMap.id_apply, ← LinearMap.comp_apply,
        ← cohomologyMapBaseLinear_comp, Iso.hom_inv_id, cohomologyMapBaseLinear_id,
        LinearMap.id_apply])

/-- Finite generation of cohomology is invariant under isomorphism of sheaves. -/
theorem moduleFinite_cohomology_iff_of_iso {R : Type u} [CommRing R] {X : Scheme.{u}}
    [X.Over (Spec (.of R))] {M N : X.Modules} (e : M ≅ N) (q : ℕ) :
    Module.Finite R (Cohomology M q) ↔ Module.Finite R (Cohomology N q) :=
  Module.Finite.equiv_iff (cohomologyIsoBaseLinearEquiv e q)

/-- Vanishing of cohomology is invariant under isomorphism of sheaves. -/
theorem subsingleton_cohomology_iff_of_iso {X : Scheme.{u}} {M N : X.Modules} (e : M ≅ N)
    (q : ℕ) :
    Subsingleton (Cohomology M q) ↔ Subsingleton (Cohomology N q) :=
  ((cohomologyFunctor X q).mapIso e).addCommGroupIsoToAddEquiv.toEquiv.subsingleton_congr

/-- A zero sheaf has trivial cohomology in every degree. -/
theorem subsingleton_cohomology_of_isZero {X : Scheme.{u}} {M : X.Modules} (hM : IsZero M)
    (q : ℕ) :
    Subsingleton (Cohomology M q) := by
  have hzero : IsZero ((cohomologyFunctor X q).obj M) :=
    (cohomologyFunctor X q).map_isZero hM
  refine subsingleton_iff.mpr fun x y ↦ ?_
  have heq : (𝟙 ((cohomologyFunctor X q).obj M)) = 0 := hzero.eq_of_src _ _
  have h0 (z : Cohomology M q) : z = 0 := by
    have hz : ((𝟙 ((cohomologyFunctor X q).obj M) : _ ⟶ _) : Cohomology M q → _) z =
        ((0 : (cohomologyFunctor X q).obj M ⟶ _) : Cohomology M q → _) z :=
      congrArg (fun f : (cohomologyFunctor X q).obj M ⟶ (cohomologyFunctor X q).obj M ↦
        (f : Cohomology M q → _) z) heq
    exact hz
  rw [h0 x, h0 y]

/-- The canonical split short exact sequence `0 → A → A ⊞ B → B → 0` in `X.Modules`. -/
def biprodShortComplex {X : Scheme.{u}} (A B : X.Modules) : ShortComplex X.Modules :=
  ShortComplex.mk (biprod.inl : A ⟶ A ⊞ B) (biprod.snd : A ⊞ B ⟶ B) biprod.inl_snd

/-- The split short complex `0 → A → A ⊞ B → B → 0` is short exact in `X.Modules`. -/
theorem biprodShortComplex_shortExact {X : Scheme.{u}} (A B : X.Modules) :
    (biprodShortComplex A B).ShortExact := by
  let spl : ShortComplex.Splitting (biprodShortComplex A B) :=
    { r := biprod.fst
      s := biprod.inr
      f_r := biprod.inl_fst
      s_g := biprod.inr_snd
      id := biprod.total }
  exact spl.shortExact

/-- Recursive nonempty finite direct sum of `r + 1` copies of a sheaf `F`. -/
def finDirectSum1 {X : Scheme.{u}} (F : X.Modules) : ℕ → X.Modules
  | 0 => F
  | r + 1 => F ⊞ finDirectSum1 F r

/-- Descend a family of morphisms `Fin (r + 1) → (F ⟶ M)` to `finDirectSum1 F r ⟶ M`. -/
def finDirectSum1Desc {X : Scheme.{u}} {F M : X.Modules} :
    ∀ {r : ℕ}, (Fin (r + 1) → (F ⟶ M)) → (finDirectSum1 F r ⟶ M)
  | 0, φ => φ 0
  | _ + 1, φ => biprod.desc (φ 0) (finDirectSum1Desc fun i ↦ φ i.succ)

/-- The `i`-th canonical inclusion `F ⟶ finDirectSum1 F r`. -/
def finDirectSum1Inl {X : Scheme.{u}} (F : X.Modules) :
    ∀ {r : ℕ}, Fin (r + 1) → (F ⟶ finDirectSum1 F r)
  | 0, _ => 𝟙 F
  | _ + 1, i => Fin.cases biprod.inl (fun j ↦ finDirectSum1Inl F j ≫ biprod.inr) i

/-- Composing the `i`-th canonical inclusion `finDirectSum1Inl F i` with `finDirectSum1Desc φ`
recovers `φ i`. -/
@[simp]
theorem finDirectSum1Inl_comp_desc {X : Scheme.{u}} {F M : X.Modules} :
    ∀ {r : ℕ} (φ : Fin (r + 1) → (F ⟶ M)) (i : Fin (r + 1)),
      finDirectSum1Inl F i ≫ finDirectSum1Desc φ = φ i
  | 0, φ, i => by
    have hi : i = 0 := Fin.eq_zero i
    subst hi
    exact Category.id_comp _
  | _ + 1, φ, i => by
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · change biprod.inl ≫ biprod.desc (φ 0) _ = φ 0
      exact biprod.inl_desc _ _
    · change (finDirectSum1Inl F j ≫ biprod.inr) ≫
          biprod.desc (φ 0) (finDirectSum1Desc fun k ↦ φ k.succ) = φ j.succ
      rw [Category.assoc, biprod.inr_desc, finDirectSum1Inl_comp_desc]

/-- A nonempty finite direct sum of copies of a quasi-coherent `𝒪_X`-module is quasi-coherent. -/
scoped instance isQuasicoherent_finDirectSum1 {X : Scheme.{u}} (F : X.Modules)
    [F.IsQuasicoherent] :
    ∀ r : ℕ, (finDirectSum1 F r).IsQuasicoherent
  | 0 => ‹F.IsQuasicoherent›
  | r + 1 =>
    have := isQuasicoherent_finDirectSum1 F r
    Scheme.Modules.isQuasicoherent_biprod F (finDirectSum1 F r)

/-- On a locally Noetherian scheme, a nonempty finite direct sum of copies of a coherent
`𝒪_X`-module is coherent. -/
scoped instance isCoherent_finDirectSum1 {X : Scheme.{u}} [IsLocallyNoetherian X]
    (F : X.Modules) [F.IsCoherent] :
    ∀ r : ℕ, (finDirectSum1 F r).IsCoherent
  | 0 => ‹F.IsCoherent›
  | r + 1 =>
    have hprev := isCoherent_finDirectSum1 F r
    Scheme.Modules.isCoherent_X₂_of_shortExact
      (biprodShortComplex_shortExact F (finDirectSum1 F r)) ‹F.IsCoherent› hprev

/-- If `H^q(X, F)` is a finitely generated `R`-module over a Noetherian ring `R`, then
`H^q(X, finDirectSum1 F r)` is finitely generated for every `r : ℕ`. -/
theorem moduleFinite_cohomology_finDirectSum1 {R : Type u} [CommRing R] [IsNoetherianRing R]
    {X : Scheme.{u}} [X.Over (Spec (.of R))] (F : X.Modules) (q : ℕ)
    [Module.Finite R (Cohomology F q)] :
    ∀ r : ℕ, Module.Finite R (Cohomology (finDirectSum1 F r) q)
  | 0 => ‹Module.Finite R (Cohomology F q)›
  | r + 1 =>
    @moduleFinite_cohomology_X₂ _ _ _ _ _ _
      (biprodShortComplex_shortExact F (finDirectSum1 F r)) q
      ‹Module.Finite R (Cohomology F q)› (moduleFinite_cohomology_finDirectSum1 F q r)

/-- If `H^q(X, F)` vanishes, then `H^q(X, finDirectSum1 F r)` vanishes for every `r : ℕ`. -/
theorem subsingleton_cohomology_finDirectSum1 {X : Scheme.{u}} (F : X.Modules) (q : ℕ)
    [Subsingleton (Cohomology F q)] :
    ∀ r : ℕ, Subsingleton (Cohomology (finDirectSum1 F r) q)
  | 0 => ‹Subsingleton (Cohomology F q)›
  | r + 1 =>
    @subsingleton_cohomology_X₂ _ _
      (biprodShortComplex_shortExact F (finDirectSum1 F r)) q
      ‹Subsingleton (Cohomology F q)› (subsingleton_cohomology_finDirectSum1 F q r)

end SubsingletonAndBiprodHelpers

section MonoidalEquivAndProjectionFormula

/-- Tensoring on the right by an invertible object (with mutual tensor inverse `E'`) is an
auto-equivalence of a monoidal category. -/
def tensorRightEquiv {C : Type*} [Category C] [MonoidalCategory C]
    (E E' : C) (eLR : E ⊗ E' ≅ 𝟙_ C) (eRL : E' ⊗ E ≅ 𝟙_ C) : C ≌ C :=
  CategoryTheory.Equivalence.mk (tensorRight E') (tensorRight E)
    (NatIso.ofComponents
      (fun X ↦ (ρ_ X).symm ≪≫ whiskerLeftIso X eRL.symm ≪≫ (α_ X E' E).symm)
      (fun {X Y} f ↦ by
        change f ≫ (ρ_ Y).inv ≫ (Y ◁ eRL.inv) ≫ (α_ Y E' E).inv =
          ((ρ_ X).inv ≫ (X ◁ eRL.inv) ≫ (α_ X E' E).inv) ≫ ((f ▷ E') ▷ E)
        rw [Category.assoc, Category.assoc, MonoidalCategory.rightUnitor_inv_naturality_assoc,
          ← MonoidalCategory.whisker_exchange_assoc,
          MonoidalCategory.associator_inv_naturality_left]))
    (NatIso.ofComponents
      (fun X ↦ α_ X E E' ≪≫ whiskerLeftIso X eLR ≪≫ ρ_ X)
      (fun {X Y} f ↦ by
        change ((f ▷ E) ▷ E') ≫ (α_ Y E E').hom ≫ (Y ◁ eLR.hom) ≫ (ρ_ Y).hom =
          ((α_ X E E').hom ≫ (X ◁ eLR.hom) ≫ (ρ_ X).hom) ≫ f
        rw [Category.assoc, Category.assoc, MonoidalCategory.associator_naturality_left_assoc,
          ← MonoidalCategory.whisker_exchange_assoc, MonoidalCategory.rightUnitor_naturality]))

/-- For any invertible sheaf `L` on `X`, `L.obj ⊗ L.dual.obj ≅ 𝟙_ X.Modules`. -/
def invertibleTensorDualIsoUnit {X : Scheme.{u}} (L : InvertibleSheaf X) :
    L.obj ⊗ L.dual.obj ≅ 𝟙_ X.Modules :=
  (InvertibleSheaf.tensorProductObjIso L L.dual).symm ≪≫
    InvertibleSheaf.tensorDualIsoSheaf L ≪≫
    InvertibleSheaf.trivialObjIsoUnit X

/-- For any invertible sheaf `L` on `X`, `L.dual.obj ⊗ L.obj ≅ 𝟙_ X.Modules`. -/
def invertibleDualTensorIsoUnit {X : Scheme.{u}} (L : InvertibleSheaf X) :
    L.dual.obj ⊗ L.obj ≅ 𝟙_ X.Modules :=
  (β_ L.dual.obj L.obj) ≪≫ invertibleTensorDualIsoUnit L

/-- Tensoring on the right with an invertible sheaf preserves short exact sequences. -/
theorem shortExact_map_tensorRight_invertible {X : Scheme.{u}} (L : InvertibleSheaf X)
    {S : ShortComplex X.Modules} (hS : S.ShortExact) :
    (S.map (tensorRight L.obj)).ShortExact := by
  let e : X.Modules ≌ X.Modules :=
    tensorRightEquiv L.dual.obj L.obj
      (invertibleDualTensorIsoUnit L) (invertibleTensorDualIsoUnit L)
  have : (tensorRight L.obj).IsEquivalence := e.isEquivalence_functor
  have : (tensorRight L.obj).Additive := Functor.additive_of_preserves_binary_products _
  exact hS.map_of_exact (tensorRight L.obj)

/-- An additive functor `T` preserves binary biproducts. -/
private def additiveMapBiprod {C D : Type*} [Category C] [Category D]
    [Preadditive C] [Preadditive D] (T : C ⥤ D) [T.Additive]
    (A B : C) [HasBinaryBiproduct A B] [HasBinaryBiproduct (T.obj A) (T.obj B)] :
    T.obj (A ⊞ B) ≅ T.obj A ⊞ T.obj B where
  hom := biprod.lift (T.map biprod.fst) (T.map biprod.snd)
  inv := biprod.desc (T.map biprod.inl) (T.map biprod.inr)
  hom_inv_id := by
    rw [biprod.lift_desc, ← T.map_comp, ← T.map_comp, ← T.map_add, biprod.total, T.map_id]
  inv_hom_id := by
    apply biprod.hom_ext' <;> apply biprod.hom_ext <;>
      simp [← T.map_comp]

/-- Tensoring a finite direct sum on the right with an invertible sheaf distributes over the direct
sum. -/
def finDirectSum1TensorRightIso {X : Scheme.{u}} (F : X.Modules) (L : InvertibleSheaf X) :
    ∀ r : ℕ, finDirectSum1 F r ⊗ L.obj ≅ finDirectSum1 (F ⊗ L.obj) r
  | 0 => Iso.refl (F ⊗ L.obj)
  | r + 1 => by
    let e : X.Modules ≌ X.Modules :=
      tensorRightEquiv L.dual.obj L.obj
        (invertibleDualTensorIsoUnit L) (invertibleTensorDualIsoUnit L)
    have : (tensorRight L.obj).IsEquivalence := e.isEquivalence_functor
    have : (tensorRight L.obj).Additive := Functor.additive_of_preserves_binary_products _
    exact additiveMapBiprod (tensorRight L.obj) F (finDirectSum1 F r) ≪≫
      biprod.mapIso (Iso.refl _) (finDirectSum1TensorRightIso F L r)

/-- **Categorical projection formula for invertible sheaves**: for every morphism of schemes
`f : X ⟶ Y`, every `M : X.Modules`, and every invertible sheaf `L : InvertibleSheaf Y`,
`(pushforward f).obj M ⊗ L.obj ≅ (pushforward f).obj (M ⊗ (pullback f).obj L.obj)`. -/
def pushforwardTensorInvertibleIso {X Y : Scheme.{u}} (f : X ⟶ Y)
    (M : X.Modules) (L : InvertibleSheaf Y) :
    (Scheme.Modules.pushforward f).obj M ⊗ L.obj ≅
      (Scheme.Modules.pushforward f).obj (M ⊗ (Scheme.Modules.pullback f).obj L.obj) := by
  have : L.obj.IsQuasicoherent :=
    let _ : TauCeti.SheafOfModules.IsInvertible (R := Y.ringCatSheaf) L.obj := L.property
    inferInstance
  have : L.dual.obj.IsQuasicoherent :=
    let _ : TauCeti.SheafOfModules.IsInvertible (R := Y.ringCatSheaf) L.dual.obj := L.dual.property
    inferInstance
  let eY : Y.Modules ≌ Y.Modules :=
    tensorRightEquiv L.obj L.dual.obj
      (invertibleTensorDualIsoUnit L) (invertibleDualTensorIsoUnit L)
  let eLRX : (Scheme.Modules.pullback f).obj L.obj ⊗ (Scheme.Modules.pullback f).obj L.dual.obj ≅
      𝟙_ X.Modules :=
    ((Scheme.Modules.pullbackTensorRightIso f L.dual.obj).app L.obj).symm ≪≫
      (Scheme.Modules.pullback f).mapIso (invertibleTensorDualIsoUnit L) ≪≫
      Scheme.Modules.pullbackObjUnitIso f
  let eRLX : (Scheme.Modules.pullback f).obj L.dual.obj ⊗ (Scheme.Modules.pullback f).obj L.obj ≅
      𝟙_ X.Modules :=
    ((Scheme.Modules.pullbackTensorRightIso f L.obj).app L.dual.obj).symm ≪≫
      (Scheme.Modules.pullback f).mapIso (invertibleDualTensorIsoUnit L) ≪≫
      Scheme.Modules.pullbackObjUnitIso f
  let eX : X.Modules ≌ X.Modules :=
    tensorRightEquiv ((Scheme.Modules.pullback f).obj L.obj)
      ((Scheme.Modules.pullback f).obj L.dual.obj) eLRX eRLX
  let adj1 := eY.toAdjunction.comp (Scheme.Modules.pullbackPushforwardAdjunction f)
  let adj2 := (Scheme.Modules.pullbackPushforwardAdjunction f).comp eX.toAdjunction
  let natIso : eY.functor ⋙ Scheme.Modules.pullback f ≅
      Scheme.Modules.pullback f ⋙ eX.functor :=
    Scheme.Modules.pullbackTensorRightIso f L.dual.obj
  exact (Adjunction.rightAdjointUniq (adj1.ofNatIsoLeft natIso) adj2).app M

end MonoidalEquivAndProjectionFormula

/-! ### Section 2 — Clearing Denominators and Serre's Theorem A on `Proj 𝒜` and `ℙ^{n+1}_R` -/

section ProjSerreTheoremA

variable {A : Type u} {σ : Type*} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
variable {𝒜 : ℕ → σ} [GradedRing 𝒜] {κ : Type*}
variable (f : κ → A) (hf : ∀ i, f i ∈ 𝒜 1)

include hf in
private lemma isAffineOpen_projChart (i : κ) :
    IsAffineOpen (Proj.basicOpen 𝒜 (f i)) :=
  Proj.isAffineOpen_basicOpen 𝒜 (f i) (hf i) Nat.zero_lt_one

private def projChartRatio (j k : κ) : Γ(Proj 𝒜, Proj.basicOpen 𝒜 (f k)) :=
  Proj.awayToSection 𝒜 (f k)
    (HomogeneousLocalization.Away.mk 𝒜 (hf k) 1 (f j) (by simpa only [one_smul] using hf j))

private lemma basicOpen_projChartRatio (j k : κ) :
    (Proj 𝒜).basicOpen (projChartRatio (𝒜 := 𝒜) f hf j k) =
      Proj.basicOpen 𝒜 (f k) ⊓ Proj.basicOpen 𝒜 (f j) := by
  rw [projChartRatio, Proj.basicOpen_awayToSection_mk, Proj.basicOpen_mul]

private lemma val_projChartRatio_apply (j k : κ) (x : Proj.basicOpen 𝒜 (f k)) :
    ((projChartRatio (𝒜 := 𝒜) f hf j k).1 x).val =
      let _ := x.1.isPrime
      Localization.mk (f j) ⟨f k, x.2⟩ := by
  let _ := x.1.isPrime
  erw [Proj.val_awayToSection_mk_apply]
  exact Localization.mk_eq_mk_iff.mpr (Localization.r_of_eq (by simp))

private lemma projChartRatio_self (j : κ) :
    projChartRatio (𝒜 := 𝒜) f hf j j = 1 := by
  refine Subtype.ext (funext fun x ↦ HomogeneousLocalization.val_injective _ ?_)
  let _ := x.1.isPrime
  have hL : ((projChartRatio (𝒜 := 𝒜) f hf j j).1 x).val = Localization.mk (f j) ⟨f j, x.2⟩ :=
    val_projChartRatio_apply f hf j j x
  have hR : (((1 : Γ(Proj 𝒜, Proj.basicOpen 𝒜 (f j))).1 x).val) =
      Localization.mk (1 : A) 1 := rfl
  rw [hL, hR, Localization.mk_eq_mk_iff]
  exact Localization.r_of_eq (by simp)

private lemma projChartRatio_mul_res (j k l : κ) :
    (Proj 𝒜).presheaf.map (homOfLE (inf_le_left :
        Proj.basicOpen 𝒜 (f k) ⊓ Proj.basicOpen 𝒜 (f l) ≤ Proj.basicOpen 𝒜 (f k))).op
        (projChartRatio (𝒜 := 𝒜) f hf l k) *
      (Proj 𝒜).presheaf.map (homOfLE (inf_le_right :
        Proj.basicOpen 𝒜 (f k) ⊓ Proj.basicOpen 𝒜 (f l) ≤ Proj.basicOpen 𝒜 (f l))).op
        (projChartRatio (𝒜 := 𝒜) f hf j l) =
    (Proj 𝒜).presheaf.map (homOfLE (inf_le_left :
        Proj.basicOpen 𝒜 (f k) ⊓ Proj.basicOpen 𝒜 (f l) ≤ Proj.basicOpen 𝒜 (f k))).op
        (projChartRatio (𝒜 := 𝒜) f hf j k) := by
  refine Subtype.ext (funext fun x ↦ HomogeneousLocalization.val_injective _ ?_)
  let _ := x.1.isPrime
  have h1 : (((Proj 𝒜).presheaf.map (homOfLE (inf_le_left :
      Proj.basicOpen 𝒜 (f k) ⊓ Proj.basicOpen 𝒜 (f l) ≤ Proj.basicOpen 𝒜 (f k))).op
      (projChartRatio (𝒜 := 𝒜) f hf l k)).1 x).val =
      Localization.mk (f l) ⟨f k, x.2.1⟩ :=
    val_projChartRatio_apply f hf l k ⟨x.1, x.2.1⟩
  have h2 : (((Proj 𝒜).presheaf.map (homOfLE (inf_le_right :
      Proj.basicOpen 𝒜 (f k) ⊓ Proj.basicOpen 𝒜 (f l) ≤ Proj.basicOpen 𝒜 (f l))).op
      (projChartRatio (𝒜 := 𝒜) f hf j l)).1 x).val =
      Localization.mk (f j) ⟨f l, x.2.2⟩ :=
    val_projChartRatio_apply f hf j l ⟨x.1, x.2.2⟩
  have h3 : (((Proj 𝒜).presheaf.map (homOfLE (inf_le_left :
      Proj.basicOpen 𝒜 (f k) ⊓ Proj.basicOpen 𝒜 (f l) ≤ Proj.basicOpen 𝒜 (f k))).op
      (projChartRatio (𝒜 := 𝒜) f hf j k)).1 x).val =
      Localization.mk (f j) ⟨f k, x.2.1⟩ :=
    val_projChartRatio_apply f hf j k ⟨x.1, x.2.1⟩
  have hmul :
      ((((Proj 𝒜).presheaf.map (homOfLE (inf_le_left :
          Proj.basicOpen 𝒜 (f k) ⊓ Proj.basicOpen 𝒜 (f l) ≤ Proj.basicOpen 𝒜 (f k))).op
          (projChartRatio (𝒜 := 𝒜) f hf l k) *
        (Proj 𝒜).presheaf.map (homOfLE (inf_le_right :
          Proj.basicOpen 𝒜 (f k) ⊓ Proj.basicOpen 𝒜 (f l) ≤ Proj.basicOpen 𝒜 (f l))).op
          (projChartRatio (𝒜 := 𝒜) f hf j l)).1 x).val) =
      (((Proj 𝒜).presheaf.map (homOfLE (inf_le_left :
          Proj.basicOpen 𝒜 (f k) ⊓ Proj.basicOpen 𝒜 (f l) ≤ Proj.basicOpen 𝒜 (f k))).op
          (projChartRatio (𝒜 := 𝒜) f hf l k)).1 x).val *
      (((Proj 𝒜).presheaf.map (homOfLE (inf_le_right :
          Proj.basicOpen 𝒜 (f k) ⊓ Proj.basicOpen 𝒜 (f l) ≤ Proj.basicOpen 𝒜 (f l))).op
          (projChartRatio (𝒜 := 𝒜) f hf j l)).1 x).val :=
    HomogeneousLocalization.val_mul _ _
  rw [hmul, h1, h2, h3, Localization.mk_mul, Localization.mk_eq_mk_iff]
  refine Localization.r_of_eq ?_
  simp only [Submonoid.coe_mul]
  ring

private lemma projChartGenerator_neg_transition (m : ℕ) (k l : κ) :
    Proj.twistingSheaf.chartGenerator (𝒜 := 𝒜) (-(m : ℤ)) (f k) (hf k)
      (Proj.basicOpen 𝒜 (f k) ⊓ Proj.basicOpen 𝒜 (f l)) inf_le_left =
    (Proj 𝒜).presheaf.map (homOfLE (inf_le_left :
        Proj.basicOpen 𝒜 (f k) ⊓ Proj.basicOpen 𝒜 (f l) ≤ Proj.basicOpen 𝒜 (f k))).op
        (projChartRatio (𝒜 := 𝒜) f hf l k) ^ m •
      Proj.twistingSheaf.chartGenerator (𝒜 := 𝒜) (-(m : ℤ)) (f l) (hf l)
        (Proj.basicOpen 𝒜 (f k) ⊓ Proj.basicOpen 𝒜 (f l)) inf_le_right := by
  apply Proj.twistingSheaf.ext
  intro x
  let _ := x.1.isPrime
  let r : Γ(Proj 𝒜, Proj.basicOpen 𝒜 (f k) ⊓ Proj.basicOpen 𝒜 (f l)) :=
    (Proj 𝒜).presheaf.map (homOfLE (inf_le_left :
      Proj.basicOpen 𝒜 (f k) ⊓ Proj.basicOpen 𝒜 (f l) ≤ Proj.basicOpen 𝒜 (f k))).op
      (projChartRatio (𝒜 := 𝒜) f hf l k)
  have hr : ((r.1 x).val) = Localization.mk (f l) ⟨f k, x.2.1⟩ :=
    val_projChartRatio_apply f hf l k ⟨x.1, x.2.1⟩
  have hpow : ∀ d : ℕ, (((r ^ d).1 x).val) =
      Localization.mk (f l ^ d)
        ⟨f k ^ d, fun h ↦ x.2.1 (x.1.isPrime.mem_of_pow_mem d h)⟩ := by
    intro d
    induction d with
    | zero =>
      simp only [pow_zero]
      change (1 : HomogeneousLocalization.AtPrime 𝒜 x.1.asHomogeneousIdeal.toIdeal).val =
        Localization.mk 1 1
      rw [HomogeneousLocalization.val_one, Localization.mk_one_eq_algebraMap, map_one]
    | succ d ih =>
      have hmul : (((r ^ (d + 1)).1 x).val) = (((r ^ d).1 x).val) * ((r.1 x).val) := by
        rw [pow_succ]
        exact HomogeneousLocalization.val_mul _ _
      rw [hmul, ih, hr, Localization.mk_mul, Localization.mk_eq_mk_iff]
      refine Localization.r_of_eq ?_
      simp only [Submonoid.coe_mul, pow_succ]
  erw [Proj.twistingSheaf.smul_apply, Proj.twistingSheaf.chartGenerator_apply,
    Proj.twistingSheaf.chartGenerator_apply]
  change Localization.mk _ _ = (((r ^ m).1 x).val) * Localization.mk _ _
  rw [hpow m, Localization.mk_mul, Localization.mk_eq_mk_iff]
  refine Localization.r_of_eq ?_
  have hneg_pos : (-(m : ℤ)).toNat = 0 := by omega
  have hpos_m : ((m : ℤ)).toNat = m := Int.toNat_natCast m
  simp only [Submonoid.coe_mul, hneg_pos, pow_zero]
  rw [neg_neg, hpos_m]
  ring

private lemma pow_smul_eq_zero_of_le {B M : Type*} [CommRing B] [AddCommGroup M] [Module B M]
    {a : B} {x : M} {p q : ℕ} (hpq : p ≤ q) (h : a ^ p • x = 0) :
    a ^ q • x = 0 := by
  rw [← Nat.sub_add_cancel hpq, pow_add, mul_smul, h, smul_zero]

private lemma res_projChartGenerator_neg (m : ℕ) (k : κ)
    {U V : (Proj 𝒜).Opens} (hU : U ≤ Proj.basicOpen 𝒜 (f k)) (hVU : V ≤ U) :
    (Proj.twistingSheaf 𝒜 (-(m : ℤ))).presheaf.map (homOfLE hVU).op
        (Proj.twistingSheaf.chartGenerator (𝒜 := 𝒜) (-(m : ℤ)) (f k) (hf k) U hU) =
      Proj.twistingSheaf.chartGenerator (𝒜 := 𝒜) (-(m : ℤ)) (f k) (hf k) V
        (hVU.trans hU) :=
  Proj.twistingSheaf.res_chartGenerator (-(m : ℤ)) (f k) (hf k) U hU (homOfLE hVU)

private lemma res_projChartSections_neg (m : ℕ) (k : κ)
    {U V : (Proj 𝒜).Opens} (hU : U ≤ Proj.basicOpen 𝒜 (f k)) (hVU : V ≤ U)
    (a : Γ(Proj 𝒜, U)) :
    (Proj.twistingSheaf 𝒜 (-(m : ℤ))).presheaf.map (homOfLE hVU).op
        (Proj.twistingSheaf.chartSectionsLinearEquiv (𝒜 := 𝒜) (-(m : ℤ)) (f k) (hf k) U hU a) =
      Proj.twistingSheaf.chartSectionsLinearEquiv (𝒜 := 𝒜) (-(m : ℤ)) (f k) (hf k) V
        (hVU.trans hU) ((Proj 𝒜).presheaf.map (homOfLE hVU).op a) :=
  Proj.twistingSheaf.res_chartSectionsLinearEquiv (-(m : ℤ)) (f k) (hf k) U hU (homOfLE hVU) a

private def projChartCoordNeg (m : ℕ) (V : (Proj 𝒜).Opens) (k : κ)
    (w : Γ(Proj.twistingSheaf 𝒜 (-(m : ℤ)), V)) :
    Γ(Proj 𝒜, V ⊓ Proj.basicOpen 𝒜 (f k)) :=
  (Proj.twistingSheaf.chartSectionsLinearEquiv (𝒜 := 𝒜) (-(m : ℤ)) (f k) (hf k)
    (V ⊓ Proj.basicOpen 𝒜 (f k)) inf_le_right).symm
    ((Proj.twistingSheaf 𝒜 (-(m : ℤ))).presheaf.map (homOfLE inf_le_left).op w)

private lemma projChartCoordNeg_transition (m : ℕ) (V : (Proj 𝒜).Opens) (k l : κ)
    (w : Γ(Proj.twistingSheaf 𝒜 (-(m : ℤ)), V)) :
    let W := (V ⊓ Proj.basicOpen 𝒜 (f k)) ⊓ (V ⊓ Proj.basicOpen 𝒜 (f l))
    (Proj 𝒜).presheaf.map (homOfLE (inf_le_right : W ≤ V ⊓ Proj.basicOpen 𝒜 (f l))).op
        (projChartCoordNeg f hf m V l w) =
      (Proj 𝒜).presheaf.map (homOfLE (inf_le_left : W ≤ V ⊓ Proj.basicOpen 𝒜 (f k))).op
          (projChartCoordNeg f hf m V k w) *
        (Proj 𝒜).presheaf.map
          (homOfLE (inf_le_left.trans inf_le_right : W ≤ Proj.basicOpen 𝒜 (f k))).op
          (projChartRatio (𝒜 := 𝒜) f hf l k) ^ m := by
  intro W
  have hWk : W ≤ Proj.basicOpen 𝒜 (f k) := inf_le_left.trans inf_le_right
  have hWl : W ≤ Proj.basicOpen 𝒜 (f l) := inf_le_right.trans inf_le_right
  have hWkl : W ≤ Proj.basicOpen 𝒜 (f k) ⊓ Proj.basicOpen 𝒜 (f l) := le_inf hWk hWl
  have hwk :
      (Proj 𝒜).presheaf.map (homOfLE (inf_le_left : W ≤ V ⊓ Proj.basicOpen 𝒜 (f k))).op
          (projChartCoordNeg f hf m V k w) •
        Proj.twistingSheaf.chartGenerator (𝒜 := 𝒜) (-(m : ℤ)) (f k) (hf k) W hWk =
      (Proj.twistingSheaf 𝒜 (-(m : ℤ))).presheaf.map
        (homOfLE (inf_le_left.trans inf_le_left : W ≤ V)).op w := by
    have h := (Proj.twistingSheaf.chartSectionsLinearEquiv (𝒜 := 𝒜) (-(m : ℤ)) (f k) (hf k)
      (V ⊓ Proj.basicOpen 𝒜 (f k)) inf_le_right).apply_symm_apply
      ((Proj.twistingSheaf 𝒜 (-(m : ℤ))).presheaf.map (homOfLE inf_le_left).op w)
    have h' := congrArg
      ((Proj.twistingSheaf 𝒜 (-(m : ℤ))).presheaf.map
        (homOfLE (inf_le_left : W ≤ V ⊓ Proj.basicOpen 𝒜 (f k))).op) h
    rw [res_projChartSections_neg, Proj.twistingSheaf.chartSectionsLinearEquiv_apply] at h'
    simpa only [projChartCoordNeg, W, ← Functor.map_comp_apply, ← op_comp, homOfLE_comp] using h'
  have hwl :
      (Proj 𝒜).presheaf.map (homOfLE (inf_le_right : W ≤ V ⊓ Proj.basicOpen 𝒜 (f l))).op
          (projChartCoordNeg f hf m V l w) •
        Proj.twistingSheaf.chartGenerator (𝒜 := 𝒜) (-(m : ℤ)) (f l) (hf l) W hWl =
      (Proj.twistingSheaf 𝒜 (-(m : ℤ))).presheaf.map
        (homOfLE (inf_le_left.trans inf_le_left : W ≤ V)).op w := by
    have h := (Proj.twistingSheaf.chartSectionsLinearEquiv (𝒜 := 𝒜) (-(m : ℤ)) (f l) (hf l)
      (V ⊓ Proj.basicOpen 𝒜 (f l)) inf_le_right).apply_symm_apply
      ((Proj.twistingSheaf 𝒜 (-(m : ℤ))).presheaf.map (homOfLE inf_le_left).op w)
    have h' := congrArg
      ((Proj.twistingSheaf 𝒜 (-(m : ℤ))).presheaf.map
        (homOfLE (inf_le_right : W ≤ V ⊓ Proj.basicOpen 𝒜 (f l))).op) h
    rw [res_projChartSections_neg, Proj.twistingSheaf.chartSectionsLinearEquiv_apply] at h'
    simpa only [projChartCoordNeg, W, ← Functor.map_comp_apply, ← op_comp, homOfLE_comp] using h'
  have hgen :
      Proj.twistingSheaf.chartGenerator (𝒜 := 𝒜) (-(m : ℤ)) (f k) (hf k) W hWk =
      (Proj 𝒜).presheaf.map (homOfLE hWk).op (projChartRatio (𝒜 := 𝒜) f hf l k) ^ m •
        Proj.twistingSheaf.chartGenerator (𝒜 := 𝒜) (-(m : ℤ)) (f l) (hf l) W hWl := by
    have h := congrArg
      ((Proj.twistingSheaf 𝒜 (-(m : ℤ))).presheaf.map (homOfLE hWkl).op)
      (projChartGenerator_neg_transition f hf m k l)
    rw [res_projChartGenerator_neg, (Proj.twistingSheaf 𝒜 (-(m : ℤ))).map_smul,
      res_projChartGenerator_neg, map_pow] at h
    simpa only [← Functor.map_comp_apply, ← op_comp, homOfLE_comp] using h
  apply (Proj.twistingSheaf.chartSectionsLinearEquiv (𝒜 := 𝒜) (-(m : ℤ)) (f l) (hf l) W
    hWl).injective
  rw [Proj.twistingSheaf.chartSectionsLinearEquiv_apply,
    Proj.twistingSheaf.chartSectionsLinearEquiv_apply, mul_smul, ← hgen, hwk, hwl]

private lemma projChartCoordNeg_res (m : ℕ) {U V : (Proj 𝒜).Opens} (i : V ⟶ U)
    (k : κ) (w : Γ(Proj.twistingSheaf 𝒜 (-(m : ℤ)), U)) :
    projChartCoordNeg f hf m V k ((Proj.twistingSheaf 𝒜 (-(m : ℤ))).presheaf.map i.op w) =
      (Proj 𝒜).presheaf.map (homOfLE (inf_le_inf_right _ i.le)).op
        (projChartCoordNeg f hf m U k w) := by
  have hle : V ⊓ Proj.basicOpen 𝒜 (f k) ≤ U ⊓ Proj.basicOpen 𝒜 (f k) := inf_le_inf_right _ i.le
  apply (Proj.twistingSheaf.chartSectionsLinearEquiv (𝒜 := 𝒜) (-(m : ℤ)) (f k) (hf k)
    (V ⊓ Proj.basicOpen 𝒜 (f k)) inf_le_right).injective
  rw [← res_projChartSections_neg f hf m k inf_le_right hle (projChartCoordNeg f hf m U k w)]
  simp only [projChartCoordNeg, LinearEquiv.apply_symm_apply, ← Functor.map_comp_apply, ← op_comp]
  congr 2

private lemma projChartCoordNeg_chartGenerator (m : ℕ) (j : κ) :
    projChartCoordNeg f hf m (Proj.basicOpen 𝒜 (f j)) j
      (Proj.twistingSheaf.chartGenerator (𝒜 := 𝒜) (-(m : ℤ)) (f j) (hf j)
        (Proj.basicOpen 𝒜 (f j)) le_rfl) = 1 := by
  apply (Proj.twistingSheaf.chartSectionsLinearEquiv (𝒜 := 𝒜) (-(m : ℤ)) (f j) (hf j)
    (Proj.basicOpen 𝒜 (f j) ⊓ Proj.basicOpen 𝒜 (f j)) inf_le_right).injective
  dsimp only [projChartCoordNeg]
  rw [LinearEquiv.apply_symm_apply, Proj.twistingSheaf.chartSectionsLinearEquiv_apply, one_smul]
  exact res_projChartGenerator_neg f hf m j le_rfl inf_le_left

private theorem exists_hom_twistingSheafNeg_proj (hcover : ⨆ i : κ, Proj.basicOpen 𝒜 (f i) = ⊤)
    (F : (Proj 𝒜).Modules) (m : ℕ)
    (t : ∀ k : κ, Γ(F, Proj.basicOpen 𝒜 (f k)))
    (ht : ∀ k l : κ,
      F.presheaf.map (homOfLE (inf_le_left :
          Proj.basicOpen 𝒜 (f k) ⊓ Proj.basicOpen 𝒜 (f l) ≤ Proj.basicOpen 𝒜 (f k))).op (t k) =
      (Proj 𝒜).presheaf.map (homOfLE (inf_le_left :
          Proj.basicOpen 𝒜 (f k) ⊓ Proj.basicOpen 𝒜 (f l) ≤ Proj.basicOpen 𝒜 (f k))).op
          (projChartRatio (𝒜 := 𝒜) f hf l k) ^ m •
        F.presheaf.map (homOfLE (inf_le_right :
          Proj.basicOpen 𝒜 (f k) ⊓ Proj.basicOpen 𝒜 (f l) ≤ Proj.basicOpen 𝒜 (f l))).op (t l)) :
    ∃ φ : Proj.twistingSheaf 𝒜 (-(m : ℤ)) ⟶ F,
      ∀ j : κ,
        φ.app (Proj.basicOpen 𝒜 (f j))
          (Proj.twistingSheaf.chartGenerator (𝒜 := 𝒜) (-(m : ℤ)) (f j) (hf j)
            (Proj.basicOpen 𝒜 (f j)) le_rfl) = t j := by
  have hcovV (V : (Proj 𝒜).Opens) : V ≤ ⨆ k : κ, V ⊓ Proj.basicOpen 𝒜 (f k) := by
    rw [← inf_iSup_eq, hcover, inf_top_eq]
  let piece (V : (Proj 𝒜).Opens) (w : Γ(Proj.twistingSheaf 𝒜 (-(m : ℤ)), V)) (k : κ) :
      Γ(F, V ⊓ Proj.basicOpen 𝒜 (f k)) :=
    projChartCoordNeg f hf m V k w • F.presheaf.map (homOfLE inf_le_right).op (t k)
  have hpiece_compat (V : (Proj 𝒜).Opens) (w : Γ(Proj.twistingSheaf 𝒜 (-(m : ℤ)), V)) :
      TopCat.Presheaf.IsCompatible F.presheaf (fun k ↦ V ⊓ Proj.basicOpen 𝒜 (f k)) (piece V w) := by
    intro k l
    let W := (V ⊓ Proj.basicOpen 𝒜 (f k)) ⊓ (V ⊓ Proj.basicOpen 𝒜 (f l))
    have hWk : W ≤ Proj.basicOpen 𝒜 (f k) := inf_le_left.trans inf_le_right
    have hWl : W ≤ Proj.basicOpen 𝒜 (f l) := inf_le_right.trans inf_le_right
    have hWkl : W ≤ Proj.basicOpen 𝒜 (f k) ⊓ Proj.basicOpen 𝒜 (f l) := le_inf hWk hWl
    have htW :
        F.presheaf.map (homOfLE hWk).op (t k) =
        (Proj 𝒜).presheaf.map (homOfLE hWk).op (projChartRatio (𝒜 := 𝒜) f hf l k) ^ m •
          F.presheaf.map (homOfLE hWl).op (t l) := by
      have h := congrArg (F.presheaf.map (homOfLE hWkl).op) (ht k l)
      simpa only [F.map_smul, map_pow, ← Functor.map_comp_apply, ← op_comp, homOfLE_comp] using h
    change F.presheaf.map (homOfLE inf_le_left).op (piece V w k) =
      F.presheaf.map (homOfLE inf_le_right).op (piece V w l)
    simp only [piece, F.map_smul, ← Functor.map_comp_apply, ← op_comp, homOfLE_comp]
    rw [htW, projChartCoordNeg_transition f hf m V k l w, mul_smul]
  let glue (V : (Proj 𝒜).Opens) (w : Γ(Proj.twistingSheaf 𝒜 (-(m : ℤ)), V)) : Γ(F, V) :=
    (TopCat.Sheaf.existsUnique_gluing'
      (⟨F.presheaf, F.isSheaf⟩ : TopCat.Sheaf AddCommGrpCat (Proj 𝒜))
      (fun k ↦ V ⊓ Proj.basicOpen 𝒜 (f k)) V (fun _ ↦ homOfLE inf_le_left) (hcovV V)
      (piece V w) (hpiece_compat V w)).choose
  have hglue_res (V : (Proj 𝒜).Opens) (w : Γ(Proj.twistingSheaf 𝒜 (-(m : ℤ)), V)) (k : κ) :
      F.presheaf.map (homOfLE inf_le_left).op (glue V w) = piece V w k :=
    (TopCat.Sheaf.existsUnique_gluing'
      (⟨F.presheaf, F.isSheaf⟩ : TopCat.Sheaf AddCommGrpCat (Proj 𝒜))
      (fun k ↦ V ⊓ Proj.basicOpen 𝒜 (f k)) V (fun _ ↦ homOfLE inf_le_left) (hcovV V)
      (piece V w) (hpiece_compat V w)).choose_spec.1 k
  have hglue_add (V : (Proj 𝒜).Opens) (w₁ w₂ : Γ(Proj.twistingSheaf 𝒜 (-(m : ℤ)), V)) :
      glue V (w₁ + w₂) = glue V w₁ + glue V w₂ := by
    refine TopCat.Sheaf.eq_of_locally_eq'
      (⟨F.presheaf, F.isSheaf⟩ : TopCat.Sheaf AddCommGrpCat (Proj 𝒜))
      (fun k ↦ V ⊓ Proj.basicOpen 𝒜 (f k)) V (fun _ ↦ homOfLE inf_le_left) (hcovV V)
      _ _ fun k ↦ ?_
    change F.presheaf.map (homOfLE inf_le_left).op (glue V (w₁ + w₂)) =
      F.presheaf.map (homOfLE inf_le_left).op (glue V w₁ + glue V w₂)
    rw [map_add, hglue_res, hglue_res, hglue_res]
    simp only [piece, projChartCoordNeg, map_add, add_smul]
  have hglue_smul (V : (Proj 𝒜).Opens) (r : Γ(Proj 𝒜, V))
      (w : Γ(Proj.twistingSheaf 𝒜 (-(m : ℤ)), V)) :
      glue V (r • w) = r • glue V w := by
    refine TopCat.Sheaf.eq_of_locally_eq'
      (⟨F.presheaf, F.isSheaf⟩ : TopCat.Sheaf AddCommGrpCat (Proj 𝒜))
      (fun k ↦ V ⊓ Proj.basicOpen 𝒜 (f k)) V (fun _ ↦ homOfLE inf_le_left) (hcovV V)
      _ _ fun k ↦ ?_
    change F.presheaf.map (homOfLE inf_le_left).op (glue V (r • w)) =
      F.presheaf.map (homOfLE inf_le_left).op (r • glue V w)
    rw [F.map_smul, hglue_res, hglue_res]
    simp only [piece, projChartCoordNeg,
      (Proj.twistingSheaf 𝒜 (-(m : ℤ))).map_smul, LinearEquiv.map_smul]
    exact mul_smul _ _ _
  have hglue_nat {U V : (Proj 𝒜).Opens} (i : V ⟶ U) (w : Γ(Proj.twistingSheaf 𝒜 (-(m : ℤ)), U)) :
      glue V ((Proj.twistingSheaf 𝒜 (-(m : ℤ))).presheaf.map i.op w) =
        F.presheaf.map i.op (glue U w) := by
    refine TopCat.Sheaf.eq_of_locally_eq'
      (⟨F.presheaf, F.isSheaf⟩ : TopCat.Sheaf AddCommGrpCat (Proj 𝒜))
      (fun k ↦ V ⊓ Proj.basicOpen 𝒜 (f k)) V (fun _ ↦ homOfLE inf_le_left) (hcovV V)
      _ _ fun k ↦ ?_
    change F.presheaf.map (homOfLE inf_le_left).op
        (glue V ((Proj.twistingSheaf 𝒜 (-(m : ℤ))).presheaf.map i.op w)) =
      F.presheaf.map (homOfLE inf_le_left).op (F.presheaf.map i.op (glue U w))
    rw [hglue_res]
    have hle : V ⊓ Proj.basicOpen 𝒜 (f k) ≤ U ⊓ Proj.basicOpen 𝒜 (f k) := inf_le_inf_right _ i.le
    have hcomp : F.presheaf.map (homOfLE inf_le_left).op (F.presheaf.map i.op (glue U w)) =
        F.presheaf.map (homOfLE hle).op (F.presheaf.map (homOfLE inf_le_left).op (glue U w)) := by
      simp only [← Functor.map_comp_apply, ← op_comp]
      congr 2
    rw [hcomp, hglue_res]
    simp only [piece, F.map_smul, ← Functor.map_comp_apply, ← op_comp, homOfLE_comp]
    rw [projChartCoordNeg_res f hf m i k w]
  refine ⟨⟨PresheafOfModules.homMk
    { app := fun V ↦ AddCommGrpCat.ofHom
        { toFun := glue V.unop
          map_zero' := by
            have h := hglue_smul V.unop 0 0
            rw [zero_smul, zero_smul] at h
            exact h
          map_add' := hglue_add V.unop }
      naturality := fun {U V} i ↦ by
        ext w
        exact hglue_nat i.unop w }
    (fun V r w ↦ hglue_smul V.unop r w)⟩, fun j ↦ ?_⟩
  let Uj := Proj.basicOpen 𝒜 (f j)
  let w := Proj.twistingSheaf.chartGenerator (𝒜 := 𝒜) (-(m : ℤ)) (f j) (hf j) Uj le_rfl
  have hres' :
      F.presheaf.map (homOfLE (inf_le_left : Uj ⊓ Uj ≤ Uj)).op (glue Uj w) =
      F.presheaf.map (homOfLE (inf_le_left : Uj ⊓ Uj ≤ Uj)).op (t j) := by
    have hg := hglue_res Uj w j
    dsimp only [piece] at hg
    rw [projChartCoordNeg_chartGenerator f hf m j, one_smul] at hg
    exact hg
  have hid : (homOfLE (inf_le_left : Uj ⊓ Uj ≤ Uj)) = eqToHom (inf_idem Uj) :=
    Subsingleton.elim _ _
  have hinj : Function.Injective (F.presheaf.map (homOfLE (inf_le_left : Uj ⊓ Uj ≤ Uj)).op) := by
    rw [hid]
    have : IsIso (F.presheaf.map (eqToHom (inf_idem Uj)).op) := inferInstance
    exact ((ConcreteCategory.isIso_iff_bijective _).mp this).1
  exact hinj hres'

/-- **Clearing denominators on `Proj 𝒜`**: when `Proj 𝒜` is covered by finitely many degree-one
standard opens `D₊(f_i)`, for any quasi-coherent sheaf `F`, chart index `j`, and section
`s ∈ Γ(F, D₊(f_j))`, there exists `m₀ : ℕ` such that for every `m ≥ m₀`, there is a morphism
`φ : 𝒪(-m) ⟶ F` sending the chart generator of `𝒪(-m)` on `D₊(f_j)` to `s`. -/
theorem exists_twistingSheaf_hom_hitting_section_ge [Finite κ]
    (hcover : ⨆ i : κ, Proj.basicOpen 𝒜 (f i) = ⊤)
    (F : (Proj 𝒜).Modules) [F.IsQuasicoherent]
    (j : κ) (s : Γ(F, Proj.basicOpen 𝒜 (f j))) :
    ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m →
      ∃ φ : Proj.twistingSheaf 𝒜 (-(m : ℤ)) ⟶ F,
        φ.app (Proj.basicOpen 𝒜 (f j))
          (Proj.twistingSheaf.chartGenerator (𝒜 := 𝒜) (-(m : ℤ)) (f j) (hf j)
            (Proj.basicOpen 𝒜 (f j)) le_rfl) = s := by
  classical
  have : Fintype κ := Fintype.ofFinite κ
  have hlift (k : κ) :
      ∃ (p : ℕ) (y : Γ(F, Proj.basicOpen 𝒜 (f k))),
        (Proj 𝒜).presheaf.map (homOfLE (inf_le_left :
            Proj.basicOpen 𝒜 (f k) ⊓ Proj.basicOpen 𝒜 (f j) ≤ Proj.basicOpen 𝒜 (f k))).op
            (projChartRatio (𝒜 := 𝒜) f hf j k) ^ p •
          F.presheaf.map (homOfLE inf_le_right).op s =
        F.presheaf.map (homOfLE inf_le_left).op y :=
    F.exists_pow_smul_eq_map (isAffineOpen_projChart f hf k) (projChartRatio (𝒜 := 𝒜) f hf j k)
      (basicOpen_projChartRatio f hf j k) inf_le_left (F.presheaf.map (homOfLE inf_le_right).op s)
  choose p y hy using hlift
  let N : ℕ := Finset.univ.sup p
  let z (k : κ) : Γ(F, Proj.basicOpen 𝒜 (f k)) :=
    projChartRatio (𝒜 := 𝒜) f hf j k ^ (N - p k) • y k
  have hz_j (k : κ) :
      F.presheaf.map (homOfLE (inf_le_left :
          Proj.basicOpen 𝒜 (f k) ⊓ Proj.basicOpen 𝒜 (f j) ≤ Proj.basicOpen 𝒜 (f k))).op (z k) =
      (Proj 𝒜).presheaf.map (homOfLE (inf_le_left :
          Proj.basicOpen 𝒜 (f k) ⊓ Proj.basicOpen 𝒜 (f j) ≤ Proj.basicOpen 𝒜 (f k))).op
          (projChartRatio (𝒜 := 𝒜) f hf j k) ^ N •
        F.presheaf.map (homOfLE inf_le_right).op s := by
    simp only [z, F.map_smul, map_pow]
    rw [← hy k, smul_smul, ← pow_add, Nat.sub_add_cancel (Finset.le_sup (Finset.mem_univ k))]
  have hoverlap (q : κ × κ) :
      ∃ d : ℕ,
        (Proj 𝒜).presheaf.map (homOfLE (inf_le_left :
            Proj.basicOpen 𝒜 (f q.1) ⊓ Proj.basicOpen 𝒜 (f q.2) ≤ Proj.basicOpen 𝒜 (f q.1))).op
            (projChartRatio (𝒜 := 𝒜) f hf j q.1) ^ d •
          (F.presheaf.map (homOfLE (inf_le_left :
              Proj.basicOpen 𝒜 (f q.1) ⊓ Proj.basicOpen 𝒜 (f q.2) ≤ Proj.basicOpen 𝒜 (f q.1))).op
              (z q.1) -
            (Proj 𝒜).presheaf.map (homOfLE (inf_le_left :
                Proj.basicOpen 𝒜 (f q.1) ⊓ Proj.basicOpen 𝒜 (f q.2) ≤ Proj.basicOpen 𝒜 (f q.1))).op
                (projChartRatio (𝒜 := 𝒜) f hf q.2 q.1) ^ N •
              F.presheaf.map (homOfLE (inf_le_right :
                  Proj.basicOpen 𝒜 (f q.1) ⊓ Proj.basicOpen 𝒜 (f q.2) ≤
                    Proj.basicOpen 𝒜 (f q.2))).op (z q.2)) = 0 := by
    let W := Proj.basicOpen 𝒜 (f q.1) ⊓ Proj.basicOpen 𝒜 (f q.2)
    have hW_aff : IsAffineOpen W := by
      dsimp only [W]
      rw [← basicOpen_projChartRatio f hf q.2 q.1]
      exact (isAffineOpen_projChart f hf q.1).basicOpen (projChartRatio (𝒜 := 𝒜) f hf q.2 q.1)
    let fW : Γ(Proj 𝒜, W) :=
      (Proj 𝒜).presheaf.map (homOfLE (inf_le_left : W ≤ Proj.basicOpen 𝒜 (f q.1))).op
        (projChartRatio (𝒜 := 𝒜) f hf j q.1)
    refine F.exists_pow_smul_eq_zero_of_isCompact hW_aff.isCompact fW _ ?_
    rw [Scheme.Modules.basicOpenRestrict_apply, map_sub, sub_eq_zero]
    have hbasic : (Proj 𝒜).basicOpen fW = W ⊓ Proj.basicOpen 𝒜 (f j) := by
      rw [(Proj 𝒜).basicOpen_res, basicOpen_projChartRatio]
      ext x
      simp only [Opens.coe_inf, Set.mem_inter_iff, W]
      tauto
    have hW1 : (Proj 𝒜).basicOpen fW ≤ Proj.basicOpen 𝒜 (f q.1) ⊓ Proj.basicOpen 𝒜 (f j) := by
      rw [hbasic]
      exact inf_le_inf_right _ inf_le_left
    have hW2 : (Proj 𝒜).basicOpen fW ≤ Proj.basicOpen 𝒜 (f q.2) ⊓ Proj.basicOpen 𝒜 (f j) := by
      rw [hbasic]
      exact inf_le_inf_right _ inf_le_right
    have h1 := congrArg (F.presheaf.map (homOfLE hW1).op) (hz_j q.1)
    have h2 := congrArg (F.presheaf.map (homOfLE hW2).op) (hz_j q.2)
    have hratio :
        (Proj 𝒜).presheaf.map
            (homOfLE (((Proj 𝒜).basicOpen_le fW).trans inf_le_left)).op
            (projChartRatio (𝒜 := 𝒜) f hf q.2 q.1) *
        (Proj 𝒜).presheaf.map (homOfLE (hW2.trans inf_le_left)).op
            (projChartRatio (𝒜 := 𝒜) f hf j q.2) =
        (Proj 𝒜).presheaf.map (homOfLE (hW1.trans inf_le_left)).op
            (projChartRatio (𝒜 := 𝒜) f hf j q.1) := by
      have hr := congrArg
        ((Proj 𝒜).presheaf.map (homOfLE ((Proj 𝒜).basicOpen_le fW)).op)
        (projChartRatio_mul_res f hf j q.1 q.2)
      simpa only [map_mul, ← Functor.map_comp_apply, ← op_comp, homOfLE_comp] using hr
    simp only [F.map_smul, map_pow, ← Functor.map_comp_apply, ← op_comp, homOfLE_comp] at h1 h2 ⊢
    rw [h1, h2, smul_smul, ← mul_pow, hratio]
  choose d hd using hoverlap
  let D : ℕ := Finset.univ.sup d
  refine ⟨N + D, fun m hm ↦ ?_⟩
  let e : ℕ := m - N
  have heD : D ≤ e := by omega
  have hNe : N + e = m := by omega
  let t (k : κ) : Γ(F, Proj.basicOpen 𝒜 (f k)) :=
    projChartRatio (𝒜 := 𝒜) f hf j k ^ e • z k
  have ht (k l : κ) :
      F.presheaf.map (homOfLE (inf_le_left :
          Proj.basicOpen 𝒜 (f k) ⊓ Proj.basicOpen 𝒜 (f l) ≤ Proj.basicOpen 𝒜 (f k))).op (t k) =
      (Proj 𝒜).presheaf.map (homOfLE (inf_le_left :
          Proj.basicOpen 𝒜 (f k) ⊓ Proj.basicOpen 𝒜 (f l) ≤ Proj.basicOpen 𝒜 (f k))).op
          (projChartRatio (𝒜 := 𝒜) f hf l k) ^ m •
        F.presheaf.map (homOfLE (inf_le_right :
          Proj.basicOpen 𝒜 (f k) ⊓ Proj.basicOpen 𝒜 (f l) ≤ Proj.basicOpen 𝒜 (f l))).op (t l) := by
    have hkill := pow_smul_eq_zero_of_le
      ((Finset.le_sup (f := d) (Finset.mem_univ (k, l))).trans heD) (hd (k, l))
    dsimp only at hkill
    rw [smul_sub, sub_eq_zero] at hkill
    simp only [t, F.map_smul, map_pow]
    rw [hkill, ← projChartRatio_mul_res f hf j k l, mul_pow, smul_smul, smul_smul]
    congr 1
    rw [← hNe, pow_add]
    ring
  obtain ⟨φ, hφ⟩ := exists_hom_twistingSheafNeg_proj f hf hcover F m t ht
  refine ⟨φ, ?_⟩
  rw [hφ j]
  have hzj_eq : z j = s := by
    have h := hz_j j
    have hid : (homOfLE (inf_le_left :
        Proj.basicOpen 𝒜 (f j) ⊓ Proj.basicOpen 𝒜 (f j) ≤ Proj.basicOpen 𝒜 (f j))) =
        eqToHom (inf_idem (Proj.basicOpen 𝒜 (f j))) := Subsingleton.elim _ _
    have h' : F.presheaf.map (homOfLE (inf_le_left :
        Proj.basicOpen 𝒜 (f j) ⊓ Proj.basicOpen 𝒜 (f j) ≤ Proj.basicOpen 𝒜 (f j))).op (z j) =
      F.presheaf.map (homOfLE (inf_le_left :
        Proj.basicOpen 𝒜 (f j) ⊓ Proj.basicOpen 𝒜 (f j) ≤ Proj.basicOpen 𝒜 (f j))).op s := by
      rw [h, projChartRatio_self, map_one, one_pow, one_smul]
    have hinj : Function.Injective (F.presheaf.map (homOfLE (inf_le_left :
        Proj.basicOpen 𝒜 (f j) ⊓ Proj.basicOpen 𝒜 (f j) ≤ Proj.basicOpen 𝒜 (f j))).op) := by
      rw [hid]
      have : IsIso (F.presheaf.map (eqToHom (inf_idem (Proj.basicOpen 𝒜 (f j)))).op) :=
        inferInstance
      exact ((ConcreteCategory.isIso_iff_bijective _).mp this).1
    exact hinj h'
  simp only [t, projChartRatio_self, one_pow, one_smul, hzj_eq]

/-- **Section extension to a negative twist on `Proj 𝒜`**: given any section `s ∈ Γ(F, D₊(f_i))`
of a quasi-coherent sheaf `F` on `Proj 𝒜`, there exist `m : ℕ` and a morphism `φ : 𝒪(-m) ⟶ F`
hitting `s` on the chart `D₊(f_i)`. -/
theorem exists_twistingSheaf_hom_hitting_section [Finite κ]
    (hcover : ⨆ i : κ, Proj.basicOpen 𝒜 (f i) = ⊤)
    (F : (Proj 𝒜).Modules) [F.IsQuasicoherent]
    (i : κ) (s : Γ(F, Proj.basicOpen 𝒜 (f i))) :
    ∃ (m : ℕ) (φ : Proj.twistingSheaf 𝒜 (-(m : ℤ)) ⟶ F),
      φ.app (Proj.basicOpen 𝒜 (f i))
        (Proj.twistingSheaf.chartGenerator (𝒜 := 𝒜) (-(m : ℤ)) (f i) (hf i)
          (Proj.basicOpen 𝒜 (f i)) le_rfl) = s := by
  obtain ⟨m₀, hm₀⟩ := exists_twistingSheaf_hom_hitting_section_ge f hf hcover F i s
  obtain ⟨φ, hφ⟩ := hm₀ m₀ le_rfl
  exact ⟨m₀, φ, hφ⟩

/-- A morphism `π : A ⟶ F` into a quasi-coherent sheaf `F` that is surjective on sections over
every member of an affine open cover is an epimorphism in `X.Modules`. -/
theorem epi_of_surjective_on_affineCover {X : Scheme.{u}} {A F : X.Modules} [F.IsQuasicoherent]
    (π : A ⟶ F) {ι : Type*} (U : ι → X.Opens) (hU : ∀ i, IsAffineOpen (U i))
    (hcov : (⨆ i, U i) = ⊤) (hsurj : ∀ i, Function.Surjective (π.app (U i))) :
    Epi π := by
  refine ⟨fun {N} g₁ g₂ hfg ↦ ?_⟩
  ext V s
  refine TopCat.Presheaf.section_ext (⟨N.presheaf, N.isSheaf⟩ : TopCat.Sheaf AddCommGrpCat X)
    V _ _ fun x hx ↦ ?_
  obtain ⟨i, hxi⟩ := Opens.mem_iSup.mp (hcov.symm ▸ Opens.mem_top x)
  obtain ⟨r, hDr_le, hxDr⟩ := (hU i).exists_basicOpen_le (V := V) ⟨x, hx⟩ hxi
  have hDr_U : X.basicOpen r ≤ U i := X.basicOpen_le r
  obtain ⟨k, y, hy⟩ := F.exists_pow_smul_eq_map (hU i) r rfl hDr_U
    (F.presheaf.map (homOfLE hDr_le).op s)
  obtain ⟨a, ha⟩ := hsurj i y
  have hnat (h : F ⟶ N) {W₁ W₂ : X.Opens} (inc : W₁ ⟶ W₂) (z : Γ(F, W₂)) :
      N.presheaf.map inc.op (h.app W₂ z) = h.app W₁ (F.presheaf.map inc.op z) :=
    (h.mapPresheaf.naturality_apply inc.op z).symm
  have hEqDr :
      X.presheaf.map (homOfLE hDr_U).op r ^ k • N.presheaf.map (homOfLE hDr_le).op (g₁.app V s) =
      X.presheaf.map (homOfLE hDr_U).op r ^ k •
        N.presheaf.map (homOfLE hDr_le).op (g₂.app V s) := by
    rw [hnat g₁, hnat g₂, ← Scheme.Modules.Hom.app_smul, ← Scheme.Modules.Hom.app_smul, hy, ← ha]
    have hπ : F.presheaf.map (homOfLE hDr_U).op (π.app (U i) a) =
        π.app (X.basicOpen r) (A.presheaf.map (homOfLE hDr_U).op a) :=
      (π.mapPresheaf.naturality_apply (homOfLE hDr_U).op a).symm
    have hcomp (g : F ⟶ N) : g.app (X.basicOpen r) (π.app (X.basicOpen r)
        (A.presheaf.map (homOfLE hDr_U).op a)) =
        (π ≫ g).app (X.basicOpen r) (A.presheaf.map (homOfLE hDr_U).op a) := rfl
    rw [hπ, hcomp g₁, hcomp g₂, hfg]
  have hunit : IsUnit (X.presheaf.map (homOfLE hDr_U).op r ^ k) :=
    (X.toRingedSpace.isUnit_res_basicOpen r).pow k
  have hEqSec :
      N.presheaf.map (homOfLE hDr_le).op (g₁.app V s) =
      N.presheaf.map (homOfLE hDr_le).op (g₂.app V s) := by
    obtain ⟨u, hu⟩ := hunit
    have hmul := congrArg (fun z ↦ (↑u⁻¹ : Γ(X, X.basicOpen r)) • z) hEqDr
    simp only [smul_smul, ← hu] at hmul
    simpa only [Units.inv_mul, one_smul] using hmul
  rw [← TopCat.Presheaf.germ_res_apply N.presheaf (homOfLE hDr_le) x hxDr,
    ← TopCat.Presheaf.germ_res_apply N.presheaf (homOfLE hDr_le) x hxDr, hEqSec]

include hf in
/-- **Serre's Theorem A on `Proj 𝒜`**: when `Proj 𝒜` is covered by finitely many degree-one
standard opens `D₊(f_i)`, every quasi-coherent sheaf of finite type `F` on `Proj 𝒜` admits an
epimorphism from a finite direct sum of negative twisting sheaves `𝒪(-m_j)`. -/
theorem exists_epi_biproduct_twistingSheaf [Finite κ] [Small.{u} κ]
    (hcover : ⨆ i : κ, Proj.basicOpen 𝒜 (f i) = ⊤)
    (F : (Proj 𝒜).Modules) [F.IsQuasicoherent] [F.IsFiniteType] :
    ∃ (J : Type u) (_ : Fintype J) (m : J → ℕ)
      (_ : HasBiproduct fun j : J ↦ Proj.twistingSheaf 𝒜 (-(m j : ℤ)))
      (π : (⨁ fun j : J ↦ Proj.twistingSheaf 𝒜 (-(m j : ℤ))) ⟶ F), Epi π := by
  classical
  have : Fintype κ := Fintype.ofFinite κ
  have hfin (i : κ) :
      Module.Finite Γ(Proj 𝒜, Proj.basicOpen 𝒜 (f i)) Γ(F, Proj.basicOpen 𝒜 (f i)) :=
    F.finite_sections_of_isAffineOpen (Proj.basicOpen 𝒜 (f i)) (isAffineOpen_projChart f hf i)
  choose S hS using fun i : κ ↦
    Module.Finite.fg_top (R := Γ(Proj 𝒜, Proj.basicOpen 𝒜 (f i)))
      (M := Γ(F, Proj.basicOpen 𝒜 (f i)))
  let eκ := equivShrink.{u} κ
  let J : Type u :=
    Σ i : Shrink.{u} κ, {s : Γ(F, Proj.basicOpen 𝒜 (f (eκ.symm i))) // s ∈ S (eκ.symm i)}
  have : Fintype (Shrink.{u} κ) := Fintype.ofEquiv κ eκ
  have : Fintype J := inferInstance
  choose m φ hφ using fun j : J ↦
    exists_twistingSheaf_hom_hitting_section f hf hcover F (eκ.symm j.1) j.2.1
  let G : J → (Proj 𝒜).Modules := fun j ↦ Proj.twistingSheaf 𝒜 (-(m j : ℤ))
  have hbp : HasBiproduct G := HasBiproduct.of_hasCoproduct G
  let : HasBiproduct G := hbp
  have : (⨁ G).IsQuasicoherent :=
    TauCeti.AlgebraicGeometry.isQuasicoherent_of_isColimit
      (fun j ↦ inferInstanceAs (G j.as).IsQuasicoherent) (biproduct.isColimit G)
  let π : (⨁ G) ⟶ F := biproduct.desc φ
  have hsurj (i : κ) : Function.Surjective (π.app (Proj.basicOpen 𝒜 (f i))) := by
    intro x
    have hx : x ∈ Submodule.span Γ(Proj 𝒜, Proj.basicOpen 𝒜 (f i))
        (S i : Set Γ(F, Proj.basicOpen 𝒜 (f i))) :=
      hS i ▸ Submodule.mem_top
    induction hx using Submodule.span_induction with
    | mem s hs =>
      have hhit : ∀ (i' : Shrink.{u} κ), eκ.symm i' = i →
          ∃ u : Γ(⨁ G, Proj.basicOpen 𝒜 (f i)),
            π.app (Proj.basicOpen 𝒜 (f i)) u = s := by
        intro i' hi'
        subst hi'
        let j : J := ⟨i', ⟨s, hs⟩⟩
        let gen := Proj.twistingSheaf.chartGenerator (𝒜 := 𝒜) (-(m j : ℤ)) (f (eκ.symm i'))
          (hf (eκ.symm i')) (Proj.basicOpen 𝒜 (f (eκ.symm i'))) le_rfl
        refine ⟨(biproduct.ι G j).app (Proj.basicOpen 𝒜 (f (eκ.symm i'))) gen, ?_⟩
        rw [← ConcreteCategory.comp_apply, ← Scheme.Modules.Hom.comp_app, biproduct.ι_desc]
        exact hφ j
      exact hhit (eκ i) (eκ.symm_apply_apply i)
    | zero => exact ⟨0, map_zero _⟩
    | add a b _ _ ha hb =>
      obtain ⟨u, rfl⟩ := ha
      obtain ⟨v, rfl⟩ := hb
      exact ⟨u + v, map_add _ _ _⟩
    | smul r a _ ha =>
      obtain ⟨u, rfl⟩ := ha
      exact ⟨r • u, Scheme.Modules.Hom.app_smul _ _ _⟩
  exact ⟨J, inferInstance, m, hbp, π,
    epi_of_surjective_on_affineCover π (fun i ↦ Proj.basicOpen 𝒜 (f i))
      (isAffineOpen_projChart f hf) hcover hsurj⟩

end ProjSerreTheoremA

section ProjectiveSpaceSurjection

/-- The free `R`-module of rank `n + 2` underlying projective `(n + 1)`-space over `R`. -/
abbrev symMod (R : Type u) (n : ℕ) : Type u := Fin (n + 2) → R

/-- The homogeneous grading of `Sym_R (Fin (n + 2) → R)`. -/
abbrev symGraded (R : Type u) [CommRing R] (n : ℕ) :=
  TauCeti.SymmetricAlgebra.homogeneousSubmodule R (symMod R n)

/-- Projective `(n + 1)`-space `ℙ^{n+1}_R = Proj (Sym_R (Fin (n + 2) → R))`. -/
abbrev projSpace (R : Type u) [CommRing R] (n : ℕ) : Scheme.{u} :=
  Proj (symGraded R n)

/-- The `j`-th homogeneous coordinate `x_j` of `ℙ^{n+1}_R`. -/
def coord (R : Type u) [CommRing R] (n : ℕ) (j : Fin (n + 2)) :
    _root_.SymmetricAlgebra R (symMod R n) :=
  _root_.SymmetricAlgebra.ι R (symMod R n) (Pi.basisFun R (Fin (n + 2)) j)

/-- The `j`-th homogeneous coordinate `coord R n j` has degree `1` in `symGraded R n`. -/
lemma coord_mem (R : Type u) [CommRing R] (n : ℕ) (j : Fin (n + 2)) :
    coord R n j ∈ symGraded R n 1 :=
  TauCeti.SymmetricAlgebra.ι_mem_homogeneousSubmodule R (symMod R n) _

/-- The `j`-th standard affine coordinate chart `D₊(x_j)` of `ℙ^{n+1}_R`. -/
abbrev chartOpen (R : Type u) [CommRing R] (n : ℕ) (j : Fin (n + 2)) :
    (projSpace R n).Opens :=
  Proj.basicOpen (symGraded R n) (coord R n j)

/-- Each standard coordinate chart `D₊(x_j)` of `ℙ^{n+1}_R` is an affine open subscheme. -/
lemma isAffineOpen_chartOpen (R : Type u) [CommRing R] (n : ℕ) (j : Fin (n + 2)) :
    IsAffineOpen (chartOpen R n j) :=
  Proj.isAffineOpen_basicOpen (symGraded R n) (coord R n j) (coord_mem R n j) Nat.one_pos

/-- The standard affine coordinate charts `D₊(x_j)` cover `ℙ^{n+1}_R`. -/
lemma iSup_chartOpen_eq_top (R : Type u) [CommRing R] (n : ℕ) :
    (⨆ j : Fin (n + 2), chartOpen R n j) = ⊤ :=
  TauCeti.SymmetricAlgebra.iSup_basicOpen_ι_eq_top R (symMod R n)
    (Pi.basisFun R (Fin (n + 2))) (Pi.basisFun R (Fin (n + 2))).span_eq

variable {R : Type u} [CommRing R] {n : ℕ}

/-- **Clearing denominators on `ℙ^{n+1}_R`**: for any quasi-coherent sheaf `F`, chart index `j`,
and section `s ∈ Γ(F, D₊(x_j))`, there exists `m₀ : ℕ` such that for every `m ≥ m₀`, there is a
morphism `φ : 𝒪(-m) ⟶ F` sending the chart generator of `𝒪(-m)` on `D₊(x_j)` to `s`. -/
theorem exists_hom_twistingSheafNeg_app_eq (F : (projSpace R n).Modules) [F.IsQuasicoherent]
    (j : Fin (n + 2)) (s : Γ(F, chartOpen R n j)) :
    ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m →
      ∃ φ : Proj.twistingSheaf (symGraded R n) (-(m : ℤ)) ⟶ F,
        φ.app (chartOpen R n j)
          (Proj.twistingSheaf.chartGenerator (-(m : ℤ)) (coord R n j) (coord_mem R n j)
            (chartOpen R n j) le_rfl) = s :=
  exists_twistingSheaf_hom_hitting_section_ge (coord R n) (coord_mem R n)
    (iSup_chartOpen_eq_top R n) F j s

/-- **Global surjection on `ℙ^{n+1}_R`**: every finite-type quasi-coherent sheaf `F` on
`ℙ^{n+1}_R` is a quotient of a nonempty finite direct sum of copies of `𝒪(-m)` for some
`m, r : ℕ`. -/
theorem exists_epi_finDirectSum1_twistingSheafNeg
    (F : (projSpace R n).Modules) [F.IsQuasicoherent] [F.IsFiniteType] :
    ∃ (m r : ℕ) (π : finDirectSum1 (Proj.twistingSheaf (symGraded R n) (-(m : ℤ))) r ⟶ F),
      Epi π := by
  classical
  have hfin (j : Fin (n + 2)) : ∃ S : Finset Γ(F, chartOpen R n j),
      Submodule.span Γ(projSpace R n, chartOpen R n j) (S : Set Γ(F, chartOpen R n j)) = ⊤ :=
    (F.finite_sections_of_isAffineOpen (chartOpen R n j) (isAffineOpen_chartOpen R n j)).fg_top
  choose S hS using hfin
  -- Include `0` on chart `0` so the index type `I` is always nonempty.
  let S' (j : Fin (n + 2)) : Finset Γ(F, chartOpen R n j) := insert 0 (S j)
  have hS' (j : Fin (n + 2)) :
      Submodule.span Γ(projSpace R n, chartOpen R n j) (S' j : Set Γ(F, chartOpen R n j)) = ⊤ :=
    eq_top_iff.mpr (hS j ▸ Submodule.span_mono (Finset.coe_subset.mpr (Finset.subset_insert _ _)))
  let I := Σ j : Fin (n + 2), {s : Γ(F, chartOpen R n j) // s ∈ S' j}
  have hIne : Nonempty I := ⟨⟨0, ⟨0, Finset.mem_insert_self _ _⟩⟩⟩
  have hcard : 0 < Fintype.card I := Fintype.card_pos
  have hthresh (idx : I) := exists_hom_twistingSheafNeg_app_eq F idx.1 idx.2.1
  choose m₀ hm₀ using hthresh
  let m : ℕ := Finset.univ.sup m₀
  choose φ hφ using fun idx : I ↦ hm₀ idx m (Finset.le_sup (Finset.mem_univ idx))
  let r : ℕ := Fintype.card I - 1
  have hr : r + 1 = Fintype.card I := Nat.sub_add_cancel hcard
  let eI : Fin (r + 1) ≃ I := (finCongr hr).trans (Fintype.equivFin I).symm
  let π : finDirectSum1 (Proj.twistingSheaf (symGraded R n) (-(m : ℤ))) r ⟶ F :=
    finDirectSum1Desc fun i ↦ φ (eI i)
  refine ⟨m, r, π,
    epi_of_surjective_on_affineCover π (chartOpen R n) (isAffineOpen_chartOpen R n)
      (iSup_chartOpen_eq_top R n) fun j ↦ ?_⟩
  let πLin : Γ(finDirectSum1 (Proj.twistingSheaf (symGraded R n) (-(m : ℤ))) r,
      chartOpen R n j) →ₗ[Γ(projSpace R n, chartOpen R n j)] Γ(F, chartOpen R n j) :=
    (π.val.app (op (chartOpen R n j))).hom
  change Function.Surjective πLin
  rw [← LinearMap.range_eq_top, eq_top_iff, ← hS' j, Submodule.span_le]
  rintro s hs
  let idx : I := ⟨j, ⟨s, hs⟩⟩
  let i : Fin (r + 1) := eI.symm idx
  let gen : Γ(Proj.twistingSheaf (symGraded R n) (-(m : ℤ)), chartOpen R n j) :=
    Proj.twistingSheaf.chartGenerator (-(m : ℤ)) (coord R n j) (coord_mem R n j)
      (chartOpen R n j) le_rfl
  refine ⟨(finDirectSum1Inl _ i).app (chartOpen R n j) gen, ?_⟩
  change π.app (chartOpen R n j) ((finDirectSum1Inl _ i).app (chartOpen R n j) gen) = s
  have hcomp :
      π.app (chartOpen R n j) ((finDirectSum1Inl _ i).app (chartOpen R n j) gen) =
      (finDirectSum1Inl _ i ≫ π).app (chartOpen R n j) gen := rfl
  rw [hcomp, finDirectSum1Inl_comp_desc, Equiv.apply_symm_apply]
  exact hφ idx

end ProjectiveSpaceSurjection

/-! ### Section 3 — Serre Finiteness and Serre Vanishing on `ℙ^{n+1}_R` -/

section ProjectiveSpaceFinitenessAndVanishing

private lemma isLocallyNoetherian_projSpace (R : Type u) [CommRing R] [IsNoetherianRing R]
    (n : ℕ) : IsLocallyNoetherian (projSpace R n) := by
  have : IsLocallyNoetherian (Spec (.of R)) := isLocallyNoetherian_Spec.mpr ‹IsNoetherianRing R›
  exact LocallyOfFiniteType.isLocallyNoetherian (projSpace R n ↘ Spec (.of R))

variable {R : Type u} [CommRing R] [IsNoetherianRing R] {n : ℕ}

private lemma isCoherent_twistingSheaf_projSpace (m : ℤ) :
    (Proj.twistingSheaf (symGraded R n) m).IsCoherent := by
  have : IsLocallyNoetherian (projSpace R n) := isLocallyNoetherian_projSpace R n
  let M : _root_.SheafOfModules (projSpace R n).ringCatSheaf :=
    Proj.twistingSheaf (symGraded R n) m
  have : TauCeti.SheafOfModules.IsInvertible (R := (projSpace R n).ringCatSheaf) M := inferInstance
  have hFT : (Proj.twistingSheaf (symGraded R n) m).IsFiniteType :=
    inferInstanceAs M.IsFiniteType
  exact (Scheme.Modules.isCoherent_iff_isQuasicoherent_and_isFiniteType _).mpr
    ⟨inferInstance, hFT⟩

/-- **Serre finiteness on `ℙ^{n+1}_R`**: over a Noetherian ring `R`, every coherent sheaf `F` on
`ℙ^{n+1}_R` has finitely generated `R`-module cohomology `H^q(ℙ^{n+1}_R, F)` for every `q : ℕ`. -/
theorem moduleFinite_cohomology_projSpace (q : ℕ) :
    ∀ (F : (projSpace R n).Modules) [F.IsCoherent], Module.Finite R (Cohomology F q) := by
  have hdesc : ∀ k : ℕ, ∀ (q : ℕ), n + 2 ≤ q + k →
      ∀ (F : (projSpace R n).Modules) [F.IsCoherent], Module.Finite R (Cohomology F q) := by
    intro k
    induction k with
    | zero =>
      intro q hq F _
      have : Subsingleton (Cohomology F q) :=
        (Pi.basisFun R (Fin (n + 2))).subsingleton_cohomology_proj_of_card_le F q
          (by simpa using hq)
      infer_instance
    | succ k ih =>
      intro q hq F _
      have : IsLocallyNoetherian (projSpace R n) := isLocallyNoetherian_projSpace R n
      obtain ⟨m, r, π, hEpi⟩ := exists_epi_finDirectSum1_twistingSheafNeg (R := R) (n := n) F
      let A := finDirectSum1 (Proj.twistingSheaf (symGraded R n) (-(m : ℤ))) r
      have : (Proj.twistingSheaf (symGraded R n) (-(m : ℤ))).IsCoherent :=
        isCoherent_twistingSheaf_projSpace (-(m : ℤ))
      have : A.IsCoherent := inferInstance
      let S : ShortComplex (projSpace R n).Modules :=
        ShortComplex.mk (kernel.ι π) π (kernel.condition π)
      have hS : S.ShortExact :=
        { exact := ShortComplex.exact_of_f_is_kernel S (kernelIsKernel π)
          mono_f := inferInstance
          epi_g := hEpi }
      have : (kernel π).IsCoherent := inferInstance
      have hA_fin : Module.Finite R (Cohomology A q) := by
        have hO : Module.Finite R (Cohomology (Proj.twistingSheaf (symGraded R n) (-(m : ℤ))) q) :=
          (Pi.basisFun R (Fin (n + 2))).finite_cohomology_twistingSheaf (-(m : ℤ)) q
        exact moduleFinite_cohomology_finDirectSum1 _ q r
      have hK_fin : Module.Finite R (Cohomology (kernel π) (q + 1)) :=
        ih (q + 1) (by omega) (kernel π)
      exact @moduleFinite_cohomology_X₃ _ _ _ _ _ _ hS q hA_fin hK_fin
  intro F _
  exact hdesc (n + 2) q (by omega) F

/-- **Serre vanishing on `ℙ^{n+1}_R`**: over a Noetherian ring `R`, for every coherent sheaf `F`
on `ℙ^{n+1}_R`, there exists `d₀ : ℕ` such that `H^q(ℙ^{n+1}_R, F ⊗ 𝒪(d)) = 0` for all `d ≥ d₀`
and all `q > 0`. -/
theorem serre_vanishing_projSpace (F : (projSpace R n).Modules) [F.IsCoherent] :
    ∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d → ∀ q : ℕ, 0 < q →
      Subsingleton (Cohomology (F ⊗ Proj.twistingSheaf (symGraded R n) (d : ℤ)) q) := by
  have hdesc : ∀ k : ℕ, ∀ (F : (projSpace R n).Modules) [F.IsCoherent],
      ∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d → ∀ q : ℕ, 0 < q → n + 2 ≤ q + k →
        Subsingleton (Cohomology (F ⊗ Proj.twistingSheaf (symGraded R n) (d : ℤ)) q) := by
    intro k
    induction k with
    | zero =>
      intro F _
      refine ⟨0, fun d _ q _ hq ↦ ?_⟩
      exact (Pi.basisFun R (Fin (n + 2))).subsingleton_cohomology_proj_of_card_le
        (F ⊗ Proj.twistingSheaf (symGraded R n) (d : ℤ)) q (by simpa using hq)
    | succ k ih =>
      intro F _
      have : IsLocallyNoetherian (projSpace R n) := isLocallyNoetherian_projSpace R n
      obtain ⟨m, r, π, hEpi⟩ := exists_epi_finDirectSum1_twistingSheafNeg (R := R) (n := n) F
      let A := finDirectSum1 (Proj.twistingSheaf (symGraded R n) (-(m : ℤ))) r
      have : (Proj.twistingSheaf (symGraded R n) (-(m : ℤ))).IsCoherent :=
        isCoherent_twistingSheaf_projSpace (-(m : ℤ))
      have : A.IsCoherent := inferInstance
      let S : ShortComplex (projSpace R n).Modules :=
        ShortComplex.mk (kernel.ι π) π (kernel.condition π)
      have hS : S.ShortExact :=
        { exact := ShortComplex.exact_of_f_is_kernel S (kernelIsKernel π)
          mono_f := inferInstance
          epi_g := hEpi }
      have : (kernel π).IsCoherent := inferInstance
      obtain ⟨d₁, hd₁⟩ := ih (kernel π)
      refine ⟨max d₁ m, fun d hd q hqpos hqbound ↦ ?_⟩
      let Od : InvertibleSheaf (projSpace R n) :=
        ⟨Proj.twistingSheaf (symGraded R n) (d : ℤ), inferInstance⟩
      have hSd : (S.map (tensorRight Od.obj)).ShortExact :=
        shortExact_map_tensorRight_invertible Od hS
      have hK_van : Subsingleton (Cohomology ((kernel π) ⊗ Od.obj) (q + 1)) :=
        hd₁ d ((le_max_left d₁ m).trans hd) (q + 1) (Nat.succ_pos q) (by omega)
      let Om : InvertibleSheaf (projSpace R n) :=
        ⟨Proj.twistingSheaf (symGraded R n) (-(m : ℤ)), inferInstance⟩
      have hO_iso :
          Proj.twistingSheaf (symGraded R n) (-(m : ℤ)) ⊗ Od.obj ≅
          Proj.twistingSheaf (symGraded R n) (-(m : ℤ) + (d : ℤ)) :=
        (InvertibleSheaf.tensorProductObjIso Om Od).symm ≪≫
          Scheme.Modules.isoOfSheafIso (projSpace R n)
            (eqToIso (InvertibleSheaf.tensorProduct_obj Om Od) ≪≫
              Proj.twistingSheaf.tensorProductIso (coord R n) (coord_mem R n)
                (iSup_chartOpen_eq_top R n) (-(m : ℤ)) (d : ℤ))
      have hO_van :
          Subsingleton (Cohomology (Proj.twistingSheaf (symGraded R n) (-(m : ℤ)) ⊗ Od.obj) q) := by
        rw [subsingleton_cohomology_iff_of_iso hO_iso q]
        have hm_le : m ≤ d := (le_max_right d₁ m).trans hd
        have hlt : -(Fintype.card (Fin (n + 2)) : ℤ) < -(m : ℤ) + (d : ℤ) := by
          simp only [Fintype.card_fin]
          omega
        exact (Pi.basisFun R (Fin (n + 2))).subsingleton_cohomology_twistingSheaf_of_neg_card_lt
          hlt hqpos
      have hA_van : Subsingleton (Cohomology (A ⊗ Od.obj) q) := by
        rw [subsingleton_cohomology_iff_of_iso (finDirectSum1TensorRightIso _ Od r) q]
        exact @subsingleton_cohomology_finDirectSum1 _ _ q hO_van r
      exact @subsingleton_cohomology_X₃ _ _ hSd q hA_van hK_van
  obtain ⟨d₀, hd₀⟩ := hdesc (n + 1) F
  exact ⟨d₀, fun d hd q hq ↦ hd₀ d hd q hq (by omega)⟩

end ProjectiveSpaceFinitenessAndVanishing

/-! ### Section 4 — Transfer to Arbitrary Projective Schemes and Closed Immersions -/

section ProjectiveTransfer

variable {R : Type u} [CommRing R]

/-- Every projective `R`-scheme admits a closed immersion over `Spec R` into `ℙ^{n+1}_R` for some
`n : ℕ`. -/
theorem exists_closedImmersion_projSpace_of_isProjectiveOver
    {X : Scheme.{u}} [X.Over (Spec (.of R))] [X.IsProjectiveOver R] :
    ∃ (n : ℕ) (i : X ⟶ projSpace R n),
      IsClosedImmersion i ∧ i ≫ (projSpace R n ↘ Spec (.of R)) = (X ↘ Spec (.of R)) := by
  obtain ⟨M, _, _, _, f₀, hf₀Closed, hf₀Over⟩ :=
    Scheme.IsProjectiveOver.exists_isClosedImmersion (R := R) (X := X)
  obtain ⟨n, g₀, hg₀⟩ := Module.Finite.exists_fin' R M
  let π₂ : (Fin (n + 2) → R) →ₗ[R] (Fin n → R) :=
    LinearMap.funLeft R R (fun k : Fin n ↦ Fin.castAdd 2 k)
  have hπ₂ : Function.Surjective π₂ := fun w ↦
    ⟨fun j ↦ if hj : j.1 < n then w ⟨j.1, hj⟩ else 0,
      funext fun k ↦ by simp [π₂, k.isLt]⟩
  let g : symMod R n →ₗ[R] M := g₀.comp π₂
  have hg : Function.Surjective g := hg₀.comp hπ₂
  let φ := SymmetricAlgebra.gradedMap R g
  have hφ_surj : Function.Surjective φ := fun x ↦ by
    obtain ⟨y, rfl⟩ := SymmetricAlgebra.map_surjective R g hg x
    exact ⟨y, SymmetricAlgebra.gradedMap_apply R g y⟩
  have hφ_irrel := HomogeneousIdeal.irrelevant_le_map_of_surjective φ hφ_surj
  let jProj : Proj (TauCeti.SymmetricAlgebra.homogeneousSubmodule R M) ⟶ projSpace R n :=
    Proj.map φ hφ_irrel
  have : IsClosedImmersion jProj := Proj.isClosedImmersion_map φ hφ_irrel hφ_surj
  have hj_over : jProj ≫ (projSpace R n ↘ Spec (.of R)) =
      (Proj (TauCeti.SymmetricAlgebra.homogeneousSubmodule R M) ↘ Spec (.of R)) := by
    rw [TauCeti.SymmetricAlgebra.over_eq_projToSpec, TauCeti.SymmetricAlgebra.over_eq_projToSpec,
      TauCeti.SymmetricAlgebra.projToSpec_def, TauCeti.SymmetricAlgebra.projToSpec_def,
      ← Proj.toSpecCoeff_def, ← Proj.toSpecCoeff_def]
    refine Proj.map_toSpecCoeff _ φ hφ_irrel fun r ↦ Subtype.ext ?_
    change φ (algebraMap R _ r) = algebraMap R _ r
    rw [SymmetricAlgebra.gradedMap_apply, AlgHom.commutes]
  refine ⟨n, f₀ ≫ jProj, inferInstance, ?_⟩
  rw [Category.assoc, hj_over]
  exact hf₀Over.comp_over

/-- **Cohomology finiteness for projective schemes over a Noetherian ring**: if `X` is projective
over a Noetherian ring `R` and `M` is coherent on `X`, then `H^q(X, M)` is a finitely generated
`R`-module for every `q : ℕ`. -/
theorem moduleFinite_cohomology_of_isProjectiveOver [IsNoetherianRing R]
    {X : Scheme.{u}} [X.Over (Spec (.of R))] [X.IsProjectiveOver R]
    (M : X.Modules) [M.IsCoherent] (q : ℕ) :
    Module.Finite R (Cohomology M q) := by
  obtain ⟨n, i, _, hiOver⟩ := exists_closedImmersion_projSpace_of_isProjectiveOver (R := R) (X := X)
  have : i.IsOver (Spec (.of R)) := ⟨hiOver⟩
  have : IsLocallyNoetherian (projSpace R n) := isLocallyNoetherian_projSpace R n
  have : ((Scheme.Modules.pushforward i).obj M).IsCoherent :=
    Scheme.Modules.isCoherent_pushforward_of_isFinite i M
  have hpush : Module.Finite R (Cohomology ((Scheme.Modules.pushforward i).obj M) q) :=
    moduleFinite_cohomology_projSpace q ((Scheme.Modules.pushforward i).obj M)
  exact (i.moduleFinite_cohomology_pushforward_iff R M q).mp hpush

/-- **Serre vanishing for any closed subscheme of `ℙ^{n+1}_R`**: given a closed immersion
`i : X ⟶ ℙ^{n+1}_R` over a Noetherian ring `R` and a coherent sheaf `M` on `X`, there exists
`d₀ : ℕ` such that `H^q(X, M ⊗ i^* 𝒪(d)) = 0` for all `d ≥ d₀` and all `q > 0`. -/
theorem serre_vanishing_of_closedImmersion_projSpace [IsNoetherianRing R]
    {n : ℕ} {X : Scheme.{u}} (i : X ⟶ projSpace R n) [IsClosedImmersion i]
    (M : X.Modules) [M.IsCoherent] :
    ∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d → ∀ q : ℕ, 0 < q →
      Subsingleton (Cohomology
        (M ⊗ (Scheme.Modules.pullback i).obj (Proj.twistingSheaf (symGraded R n) (d : ℤ))) q) := by
  have : IsLocallyNoetherian (projSpace R n) := isLocallyNoetherian_projSpace R n
  have : ((Scheme.Modules.pushforward i).obj M).IsCoherent :=
    Scheme.Modules.isCoherent_pushforward_of_isFinite i M
  obtain ⟨d₀, hd₀⟩ := serre_vanishing_projSpace ((Scheme.Modules.pushforward i).obj M)
  refine ⟨d₀, fun d hd q hq ↦ ?_⟩
  let Od : InvertibleSheaf (projSpace R n) :=
    ⟨Proj.twistingSheaf (symGraded R n) (d : ℤ), inferInstance⟩
  have hproj :
      (Scheme.Modules.pushforward i).obj M ⊗ Od.obj ≅
      (Scheme.Modules.pushforward i).obj (M ⊗ (Scheme.Modules.pullback i).obj Od.obj) :=
    pushforwardTensorInvertibleIso i M Od
  have hvan : Subsingleton (Cohomology ((Scheme.Modules.pushforward i).obj M ⊗ Od.obj) q) :=
    hd₀ d hd q hq
  have hvan2 : Subsingleton (Cohomology
      ((Scheme.Modules.pushforward i).obj (M ⊗ (Scheme.Modules.pullback i).obj Od.obj)) q) :=
    (subsingleton_cohomology_iff_of_iso hproj q).mp hvan
  have hcmp := TauCeti.AlgebraicGeometry.cohomologyPushforwardIso i
    (M ⊗ (Scheme.Modules.pullback i).obj Od.obj) q
  exact hcmp.addCommGroupIsoToAddEquiv.toEquiv.subsingleton_congr.mp hvan2

/-- **Serre finiteness on `Proj (Sym_R M)`**: over any Noetherian commutative ring `R` and any
finite free `R`-module `M`, every quasi-coherent sheaf of finite type `F` on `Proj (Sym_R M)` has
finitely generated cohomology over `R` in every degree `q : ℕ`. -/
theorem finite_cohomology_proj_symmetricAlgebra [IsNoetherianRing R]
    {M : Type u} [AddCommMonoid M] [Module R M] {κ : Type*} [Finite κ]
    (b : Module.Basis κ R M)
    (F : (Proj (TauCeti.SymmetricAlgebra.homogeneousSubmodule R M)).Modules)
    [F.IsQuasicoherent] [F.IsFiniteType] (q : ℕ) :
    Module.Finite R (Cohomology F q) := by
  have : Module.Finite R M := Module.Finite.of_basis b
  have : (Proj (TauCeti.SymmetricAlgebra.homogeneousSubmodule R M)).IsProjectiveOver R :=
    Scheme.isProjectiveOver_proj R M
  have : IsLocallyNoetherian (Spec (.of R)) := isLocallyNoetherian_Spec.mpr ‹IsNoetherianRing R›
  have : IsLocallyNoetherian (Proj (TauCeti.SymmetricAlgebra.homogeneousSubmodule R M)) :=
    LocallyOfFiniteType.isLocallyNoetherian
      (Proj (TauCeti.SymmetricAlgebra.homogeneousSubmodule R M) ↘ Spec (.of R))
  have : F.IsCoherent :=
    (Scheme.Modules.isCoherent_iff_isQuasicoherent_and_isFiniteType F).mpr
      ⟨inferInstance, inferInstance⟩
  exact moduleFinite_cohomology_of_isProjectiveOver F q

/-- **Serre finiteness on closed subschemes of `projectiveSpace R N`**: let `R` be a Noetherian
commutative ring and `ι : Y ⟶ projectiveSpace R N` a closed immersion over `Spec R`. Then every
quasi-coherent sheaf of finite type `M` on `Y` has finitely generated cohomology `H^q(Y, M)` over
`R` for every `q : ℕ`. -/
theorem finite_cohomology_of_isClosedImmersion_projectiveSpace [IsNoetherianRing R]
    {N : ℕ} {Y : Scheme.{u}} [Y.Over (Spec (.of R))]
    (ι : Y ⟶ projectiveSpace R N) [IsClosedImmersion ι] [ι.IsOver (Spec (.of R))]
    (M : Y.Modules) [M.IsQuasicoherent] [M.IsFiniteType] (q : ℕ) :
    Module.Finite R (Cohomology M q) := by
  let e : Proj (TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Fin (N + 1) → R)) ≅
      projectiveSpace R N :=
    projSymmetricAlgebraIsoProjectiveSpace (Pi.basisFun R (Fin (N + 1)))
  let j : Y ⟶ Proj (TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Fin (N + 1) → R)) :=
    ι ≫ e.inv
  have : IsClosedImmersion j := inferInstance
  have : j.IsOver (Spec (.of R)) := inferInstance
  have : (Proj (TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Fin (N + 1) → R))).IsProjectiveOver
      R := Scheme.isProjectiveOver_proj R (Fin (N + 1) → R)
  have : Y.IsProjectiveOver R := Scheme.IsProjectiveOver.of_isClosedImmersion R j
  have : IsLocallyNoetherian (Spec (.of R)) := isLocallyNoetherian_Spec.mpr ‹IsNoetherianRing R›
  have : IsLocallyNoetherian
      (Proj (TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Fin (N + 1) → R))) :=
    LocallyOfFiniteType.isLocallyNoetherian
      (Proj (TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Fin (N + 1) → R)) ↘ Spec (.of R))
  have : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian j
  have : M.IsCoherent :=
    (Scheme.Modules.isCoherent_iff_isQuasicoherent_and_isFiniteType M).mpr
      ⟨inferInstance, inferInstance⟩
  exact moduleFinite_cohomology_of_isProjectiveOver M q

end ProjectiveTransfer

end PaperLib.AlgebraicGeometry.ProperFiniteness
