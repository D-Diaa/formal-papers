module

public import Mathlib.Algebra.DualNumber
public import Mathlib.NumberTheory.Padics.PadicNumbers
public import TauCeti.RingTheory.Affinoid.SupSeminorm
public import TauCeti.RingTheory.Dagger.DaggerAlgebra.Completion
public import TauCeti.RingTheory.UniversallyCatenary

import TauCeti.RingTheory.Affinoid.PowerBounded
import TauCeti.RingTheory.Affinoid.QuotientNorm
import TauCeti.RingTheory.Affinoid.Restricted
import TauCeti.RingTheory.Dagger.DaggerAlgebra.FaithfullyFlat
import TauCeti.RingTheory.Dagger.FiniteExtension
import TauCeti.RingTheory.Dagger.Regular
import TauCeti.RingTheory.Dagger.SupSeminorm
import TauCeti.RingTheory.Ideal.KrullIntersection
import TauCeti.RingTheory.RegularLocalRing.Catenary

/-!
# Universal Completion Adjunction, Supremum Seminorms, and Universal Catenarity for Dagger Algebras

Let `K` be a complete nontrivially normed ultrametric field and let `A` be a `K`-dagger algebra
(`TauCeti.Dagger.IsDaggerAlgebra K A`) with affinoid completion `τ_A : A →ₐ[K] completion K A`
(`TauCeti.Dagger.toCompletion K A`). Although `completion K A` is defined via a chosen minimal
Monsky–Washnitzer presentation `presentation K A : W_n(K) ↠ A`, this module establishes that
`completion K A` is the universal affinoid `K`-algebra receiving a `K`-algebra homomorphism from
`A`, making `A ↦ completion K A` a left adjoint functor independent of presentation, and uses this
adjunction together with Monsky–Washnitzer regularity to develop the spectral seminorm and
catenary dimension theory of dagger algebras:

1. **Universal completion adjunction (`completionLift`, `completionAlgHomEquiv`)**:
   Every `K`-algebra homomorphism `ψ : A →ₐ[K] B` into an affinoid `K`-algebra `B` factors
   uniquely through `toCompletion K A`, inducing a canonical bijection
   `(completion K A →ₐ[K] B) ≃ (A →ₐ[K] B)` given by precomposition with `toCompletion K A`.
2. **Functoriality and presentation independence (`completionMap`, `completionCongr`,
   `completionPresentationEquiv`)**:
   Every `K`-algebra homomorphism `φ : A →ₐ[K] A'` between `K`-dagger algebras induces a unique
   completion homomorphism `completionMap φ : completion K A →ₐ[K] completion K A'` compatible
   with `toCompletion`, respecting identities, composition, and `K`-algebra isomorphisms
   (`completionCongr`); moreover, any surjective presentation `π : W_m(K) ↠ A` yields a canonical
   `K`-algebra isomorphism
   `(T_m(K) ⧸ (ker π) T_m(K)) ≃ₐ[K] completion K A` (`completionPresentationEquiv π hπ`)
   compatible with `π` and `toCompletion K A`, and for `W_n(K)` itself identifies
   `completion K W_n(K)` with the unit-radius Tate algebra `T_n(K)` (`completionWashnitzerEquiv`).
3. **Supremum seminorm invariance, maximum modulus principle, and nilradical criterion**:
   Pullback along `toCompletion K A` preserves point norms and identifies the supremum seminorms
   of `A` and `completion K A` (`supSeminorm_toCompletion`). Consequently, `supSeminorm K` on any
   `K`-dagger algebra `A` is a power-multiplicative nonarchimedean `K`-algebra seminorm
   (`IsDaggerAlgebra.supRingSeminorm`), attains its maximum at a classical point when `A` is
   nontrivial (`IsDaggerAlgebra.exists_pointNorm_eq_supSeminorm`), has kernel equal to the
   nilradical (`IsDaggerAlgebra.supSeminorm_eq_zero_iff`), contracts along `K`-algebra maps of
   dagger algebras (`IsDaggerAlgebra.supSeminorm_map_le`), and is preserved by injective integral
   `K`-algebra maps into `A` (`IsDaggerAlgebra.supSeminorm_map_of_isIntegral`).
4. **Universal catenarity (`washnitzerAlgebra.isUniversallyCatenary`,
   `IsDaggerAlgebra.isUniversallyCatenary`)**:
   Over any complete ultrametric normed field `F` (including trivially normed fields), every
   finite-variable Monsky–Washnitzer algebra and every `F`-dagger algebra is universally catenary,
   so every algebra of finite type over an `F`-dagger algebra is catenary.
5. **Domain-authentic witnesses over `DualNumber K` and `washnitzerAlgebra (Fin 1) K`**:
   Concrete `2`-adic and general nonarchimedean witnesses contrasting the nonreduced dagger algebra
   `K[ε]` (where `ε ≠ 0` and `toCompletion K K[ε] ε ≠ 0` while `supSeminorm K ε = 0`) against the
   reduced overconvergent disc `W_1(K)` (where `supSeminorm K (X 0) = 1` and `toCompletion` is
   injective with dense range yet strictly non-surjective).

## Main declarations

* `TauCeti.Dagger.completion_algHom_ext`, `TauCeti.Dagger.existsUnique_completion_lift`,
  `TauCeti.Dagger.completionLift`, `TauCeti.Dagger.completionAlgHomEquiv`: universal mapping
  property and hom-set adjunction bijection for `TauCeti.Dagger.toCompletion`.
* `TauCeti.Dagger.completionMap`, `TauCeti.Dagger.completionCongr`: functoriality of affinoid
  completion on `K`-algebra homomorphisms and isomorphisms between `K`-dagger algebras.
* `TauCeti.Dagger.presentationToCompletion`, `TauCeti.Dagger.completionPresentationEquiv`,
  `TauCeti.Dagger.completionWashnitzerEquiv`: canonical presentation-independence isomorphism
  `(T_m(K) ⧸ (ker π) T_m(K)) ≃ₐ[K] completion K A` for any surjection `π : W_m(K) ↠ A`, and
  specialization `T_n(K) ≃ₐ[K] completion K W_n(K)`.
* `TauCeti.Dagger.pointNorm_maximalSpectrumComap_toCompletion`,
  `TauCeti.Dagger.supSeminorm_toCompletion`: invariance of point norms and supremum seminorms
  along `toCompletion K A`.
* `TauCeti.Dagger.IsDaggerAlgebra.supRingSeminorm`,
  `TauCeti.Dagger.IsDaggerAlgebra.exists_pointNorm_eq_supSeminorm`,
  `TauCeti.Dagger.IsDaggerAlgebra.supSeminorm_eq_zero_iff`,
  `TauCeti.Dagger.IsDaggerAlgebra.isReduced_iff_supSeminorm_eq_zero`,
  `TauCeti.Dagger.IsDaggerAlgebra.supSeminorm_map_le`,
  `TauCeti.Dagger.IsDaggerAlgebra.supSeminorm_map_of_isIntegral`: bundled supremum ring seminorm,
  maximum modulus principle, nilradical kernel characterization, contraction, and integral-injective
  isometry on `K`-dagger algebras.
* `TauCeti.Dagger.washnitzerAlgebra.isUniversallyCatenary`,
  `TauCeti.Dagger.IsDaggerAlgebra.isUniversallyCatenary`: universal catenarity of
  Monsky–Washnitzer algebras and `F`-dagger algebras over any complete ultrametric normed field.
* `TauCeti.Dagger.dualNumber_isDaggerAlgebra`,
  `TauCeti.Dagger.dualNumber_eps_supSeminorm_and_toCompletion_ne_zero`,
  `TauCeti.Dagger.not_surjective_toCompletion_washnitzerAlgebra`,
  `TauCeti.Dagger.washnitzerAlgebra_fin_one_witness`,
  `TauCeti.Dagger.padic_dualNumber_and_washnitzer_witness`: domain-authentic witnesses contrasting
  nonreduced dual numbers and reduced overconvergent power series.
-/

public section

namespace TauCeti.Dagger

open _root_.MvPowerSeries Topology
open scoped DualNumber

/-! ### 1. Private Tate-algebra extension helpers for Monsky–Washnitzer presentations -/

section TateLiftHelpers

variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]

/-- Given a `K`-algebra homomorphism `ψ₀ : W_m(K) →ₐ[K] B` into an affinoid `K`-algebra `B`,
each coordinate image `ψ₀(X_i)` has point norm at most `‖X_i‖ = 1` at every maximal ideal of `B`
and is therefore power-bounded for `B`'s residue Banach norm, yielding a `K`-algebra extension
`T_m(K) →ₐ[K] B` via `IsAffinoidAlgebra.restrictedLift`. -/
private noncomputable def tateLift {m : ℕ} {B : Type*} [CommRing B] [Algebra K B]
    (hB : IsAffinoidAlgebra K B) (ψ₀ : washnitzerAlgebra (Fin m) K →ₐ[K] B) :
    IsRestricted.subring (R := K) (fun _ : Fin m ↦ (1 : ℝ)) →ₐ[K] B :=
  let _ : NormedCommRing B := hB.residueNormedCommRing
  let _ : NormedAlgebra K B := hB.residueNormedAlgebra
  have : IsUltrametricDist B := hB.isUltrametricDist_residueNormedCommRing
  have : CompleteSpace B := hB.completeSpace_residueNormedCommRing
  isAffinoidAlgebra_self.restrictedLift hB (Algebra.ofId K B) fun i ↦ by
    rw [hB.isPowerBounded_iff_forall_pointNorm_le_one]
    intro x
    rw [← hB.pointNorm_maximalSpectrumComap ψ₀ x]
    exact (washnitzerAlgebra.pointNorm_le_norm _ _).trans_eq (washnitzerAlgebra.norm_X i)

/-- The Tate-algebra lift `tateLift hB ψ₀` restricts along `washnitzerAlgebra.toTate` to `ψ₀` on
all of `W_m(K)`: modulo every power `𝔫 ^ k` of every maximal ideal `𝔫` of `B`, the quotient
`B ⧸ 𝔫 ^ k` is finite over `K` and hence integral over `K`, so both maps agree modulo `𝔫 ^ k` by
`washnitzerAlgebra.algHom_ext_of_isIntegral`, and Krull intersection separates `B`. -/
private theorem tateLift_comp_toTate {m : ℕ} {B : Type*} [CommRing B] [Algebra K B]
    (hB : IsAffinoidAlgebra K B) (ψ₀ : washnitzerAlgebra (Fin m) K →ₐ[K] B) :
    (tateLift hB ψ₀).comp (washnitzerAlgebra.toTate (Fin m) K) = ψ₀ := by
  let _ : NormedCommRing B := hB.residueNormedCommRing
  let _ : NormedAlgebra K B := hB.residueNormedAlgebra
  have : IsUltrametricDist B := hB.isUltrametricDist_residueNormedCommRing
  have : CompleteSpace B := hB.completeSpace_residueNormedCommRing
  ext f
  suffices ((tateLift hB ψ₀).comp (washnitzerAlgebra.toTate (Fin m) K)) f - ψ₀ f ∈
      (⊥ : Ideal B) by
    exact sub_eq_zero.mp (Ideal.mem_bot.mp this)
  have : IsNoetherianRing B := hB.isNoetherianRing
  rw [← Ideal.iInf_isMaximal_pow_eq_bot]
  simp only [Ideal.mem_iInf]
  intro 𝔫 h𝔫 k _
  let _ := h𝔫
  have : Module.Finite K (B ⧸ 𝔫 ^ k) := hB.finite_quotient_pow 𝔫 k
  have : Algebra.IsIntegral K (B ⧸ 𝔫 ^ k) := Algebra.IsIntegral.of_finite K (B ⧸ 𝔫 ^ k)
  let q : B →ₐ[K] B ⧸ 𝔫 ^ k := Ideal.Quotient.mkₐ K (𝔫 ^ k)
  have hq : q.comp ((tateLift hB ψ₀).comp (washnitzerAlgebra.toTate (Fin m) K)) = q.comp ψ₀ := by
    refine washnitzerAlgebra.algHom_ext_of_isIntegral fun i ↦ ?_
    simp only [AlgHom.comp_apply, tateLift, washnitzerAlgebra.toTate_X]
    rw [isAffinoidAlgebra_self.restrictedLift_X hB (Algebra.ofId K B)]
  have hqf : Ideal.Quotient.mk (𝔫 ^ k)
      (((tateLift hB ψ₀).comp (washnitzerAlgebra.toTate (Fin m) K)) f) =
      Ideal.Quotient.mk (𝔫 ^ k) (ψ₀ f) := by
    simpa only [q, AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk] using AlgHom.congr_fun hq f
  exact Ideal.Quotient.eq.mp hqf

/-- For any `K`-algebra map `π : W_m(K) →ₐ[K] A` and `ψ : A →ₐ[K] B` into an affinoid `K`-algebra
`B`, the extended ideal `(ker π) T_m(K)` lies in `ker (tateLift hB (ψ.comp π))`. -/
private theorem map_ker_le_ker_tateLift {m : ℕ} {A B : Type*} [CommRing A] [Algebra K A]
    [CommRing B] [Algebra K B] (π : washnitzerAlgebra (Fin m) K →ₐ[K] A)
    (hB : IsAffinoidAlgebra K B) (ψ : A →ₐ[K] B) :
    (RingHom.ker π).map (washnitzerAlgebra.toTate (Fin m) K) ≤
      RingHom.ker (tateLift hB (ψ.comp π)) := by
  rw [Ideal.map_le_iff_le_comap]
  intro f hf
  rw [Ideal.mem_comap, RingHom.mem_ker, ← AlgHom.comp_apply, tateLift_comp_toTate,
    AlgHom.comp_apply, RingHom.mem_ker.mp hf, map_zero]

/-- Quotient descent of `tateLift hB (ψ.comp π)` to `T_m(K) ⧸ (ker π) T_m(K) →ₐ[K] B` for an
arbitrary `K`-algebra map `π : W_m(K) →ₐ[K] A`. -/
private noncomputable def presentationCompletionLift {m : ℕ} {A B : Type*}
    [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    (π : washnitzerAlgebra (Fin m) K →ₐ[K] A) (hB : IsAffinoidAlgebra K B) (ψ : A →ₐ[K] B) :
    (IsRestricted.subring (R := K) (fun _ : Fin m ↦ (1 : ℝ)) ⧸
      (RingHom.ker π).map (washnitzerAlgebra.toTate (Fin m) K)) →ₐ[K] B :=
  Ideal.Quotient.liftₐ _ (tateLift hB (ψ.comp π)) fun _ hx ↦
    map_ker_le_ker_tateLift π hB ψ hx

private theorem presentationCompletionLift_mk_toTate {m : ℕ} {A B : Type*}
    [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    (π : washnitzerAlgebra (Fin m) K →ₐ[K] A) (hB : IsAffinoidAlgebra K B) (ψ : A →ₐ[K] B)
    (f : washnitzerAlgebra (Fin m) K) :
    presentationCompletionLift π hB ψ
      (Ideal.Quotient.mk _ (washnitzerAlgebra.toTate (Fin m) K f)) = ψ (π f) := by
  change tateLift hB (ψ.comp π) (washnitzerAlgebra.toTate (Fin m) K f) = ψ (π f)
  exact AlgHom.congr_fun (tateLift_comp_toTate hB (ψ.comp π)) f

/-- Automatic-continuity and density extensionality for `K`-algebra homomorphisms from a Tate
quotient `T_m(K) ⧸ I T_m(K)` into an affinoid `K`-algebra `B`: agreement on the dense image of
`W_m(K)` forces equality everywhere. -/
private theorem presentationCompletion_algHom_ext {m : ℕ} {B : Type*}
    [CommRing B] [Algebra K B] {I : Ideal (washnitzerAlgebra (Fin m) K)}
    (hB : IsAffinoidAlgebra K B)
    {χ₁ χ₂ : (IsRestricted.subring (R := K) (fun _ : Fin m ↦ (1 : ℝ)) ⧸
      I.map (washnitzerAlgebra.toTate (Fin m) K)) →ₐ[K] B}
    (h : ∀ f : washnitzerAlgebra (Fin m) K,
      χ₁ (Ideal.Quotient.mk _ (washnitzerAlgebra.toTate (Fin m) K f)) =
        χ₂ (Ideal.Quotient.mk _ (washnitzerAlgebra.toTate (Fin m) K f))) : χ₁ = χ₂ := by
  let _ : NormedCommRing B := hB.residueNormedCommRing
  let _ : NormedAlgebra K B := hB.residueNormedAlgebra
  have : IsUltrametricDist B := hB.isUltrametricDist_residueNormedCommRing
  have : CompleteSpace B := hB.completeSpace_residueNormedCommRing
  have hc₁ : Continuous χ₁ := isAffinoidAlgebra_self.continuous_algHom_quotient hB χ₁
  have hc₂ : Continuous χ₂ := isAffinoidAlgebra_self.continuous_algHom_quotient hB χ₂
  have hd : DenseRange
      (fun f : washnitzerAlgebra (Fin m) K ↦
        (Ideal.Quotient.mk (I.map (washnitzerAlgebra.toTate (Fin m) K))
          (washnitzerAlgebra.toTate (Fin m) K f))) :=
    Ideal.Quotient.mk_surjective.denseRange.comp washnitzerAlgebra.denseRange_toTate
      continuous_quot_mk
  exact DFunLike.coe_injective (hd.equalizer hc₁ hc₂ (funext h))

end TateLiftHelpers

/-! ### 2. Universal completion adjunction -/

section CompletionAdjunction

variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  {A B : Type*} [CommRing A] [Algebra K A] [IsDaggerAlgebra K A] [CommRing B] [Algebra K B]

/-- **Extensionality of algebra homomorphisms out of a dagger completion**: two `K`-algebra
homomorphisms from `completion K A` into an affinoid `K`-algebra `B` that agree after
precomposition with `toCompletion K A` are equal. -/
theorem completion_algHom_ext (hB : IsAffinoidAlgebra K B)
    {χ₁ χ₂ : completion K A →ₐ[K] B}
    (h : χ₁.comp (toCompletion K A) = χ₂.comp (toCompletion K A)) : χ₁ = χ₂ := by
  let _ : NormedCommRing B := hB.residueNormedCommRing
  let _ : NormedAlgebra K B := hB.residueNormedAlgebra
  have : IsUltrametricDist B := hB.isUltrametricDist_residueNormedCommRing
  have : CompleteSpace B := hB.completeSpace_residueNormedCommRing
  have hcont₁ : Continuous χ₁ := isAffinoidAlgebra_self.continuous_algHom_quotient hB χ₁
  have hcont₂ : Continuous χ₂ := isAffinoidAlgebra_self.continuous_algHom_quotient hB χ₂
  exact DFunLike.coe_injective <| denseRange_toCompletion.equalizer hcont₁ hcont₂ <|
    funext fun a ↦ AlgHom.congr_fun h a

/-- Pointwise form of `completion_algHom_ext`. -/
theorem completion_algHom_ext' (hB : IsAffinoidAlgebra K B) {χ₁ χ₂ : completion K A →ₐ[K] B}
    (h : ∀ a : A, χ₁ (toCompletion K A a) = χ₂ (toCompletion K A a)) : χ₁ = χ₂ :=
  completion_algHom_ext hB (AlgHom.ext h)

/-- The canonical extension `completion K A →ₐ[K] B` of a `K`-algebra homomorphism `ψ : A →ₐ[K] B`
from a `K`-dagger algebra `A` into an affinoid `K`-algebra `B` along `toCompletion K A`. -/
noncomputable def completionLift (hB : IsAffinoidAlgebra K B) (ψ : A →ₐ[K] B) :
    completion K A →ₐ[K] B :=
  presentationCompletionLift (presentation K A) hB ψ

/-- Explicit quotient characterization of `completionLift` on classes of restricted power series in
`completion K A`: `completionLift hB ψ` sends the residue class of `toTate f` (`f ∈ W_n(K)`) to
`ψ (presentation K A f)`. -/
theorem completionLift_def (hB : IsAffinoidAlgebra K B) (ψ : A →ₐ[K] B)
    (f : washnitzerAlgebra (Fin (presentationDim K A)) K) :
    completionLift hB ψ (Ideal.Quotient.mk _ (washnitzerAlgebra.toTate _ K f)) =
      ψ (presentation K A f) :=
  presentationCompletionLift_mk_toTate (presentation K A) hB ψ f

/-- Precomposing `completionLift hB ψ` with `toCompletion K A` recovers `ψ`. -/
@[simp]
theorem completionLift_comp_toCompletion (hB : IsAffinoidAlgebra K B) (ψ : A →ₐ[K] B) :
    (completionLift hB ψ).comp (toCompletion K A) = ψ := by
  ext a
  obtain ⟨f, rfl⟩ := presentation_surjective K A a
  rw [AlgHom.comp_apply, toCompletion_presentation, completionLift_def]

/-- Evaluating `completionLift hB ψ` on `toCompletion K A a` yields `ψ a`. -/
@[simp, grind =]
theorem completionLift_toCompletion (hB : IsAffinoidAlgebra K B) (ψ : A →ₐ[K] B) (a : A) :
    completionLift hB ψ (toCompletion K A a) = ψ a :=
  AlgHom.congr_fun (completionLift_comp_toCompletion hB ψ) a

/-- Uniqueness characterization of `completionLift`: `χ = completionLift hB ψ` iff
`χ.comp (toCompletion K A) = ψ`. -/
theorem eq_completionLift_iff (hB : IsAffinoidAlgebra K B) (ψ : A →ₐ[K] B)
    {χ : completion K A →ₐ[K] B} :
    χ = completionLift hB ψ ↔ χ.comp (toCompletion K A) = ψ :=
  ⟨fun h ↦ h ▸ completionLift_comp_toCompletion hB ψ,
    fun h ↦ completion_algHom_ext hB (h.trans (completionLift_comp_toCompletion hB ψ).symm)⟩

/-- Any `K`-algebra homomorphism `χ : completion K A →ₐ[K] B` into an affinoid `K`-algebra `B`
satisfying `χ.comp (toCompletion K A) = ψ` equals `completionLift hB ψ`. -/
theorem eq_completionLift (hB : IsAffinoidAlgebra K B) (ψ : A →ₐ[K] B)
    {χ : completion K A →ₐ[K] B} (hχ : χ.comp (toCompletion K A) = ψ) :
    χ = completionLift hB ψ :=
  (eq_completionLift_iff hB ψ).mpr hχ

/-- Lifting the restriction `χ.comp (toCompletion K A)` recovers `χ`. -/
@[simp]
theorem completionLift_comp (hB : IsAffinoidAlgebra K B) (χ : completion K A →ₐ[K] B) :
    completionLift hB (χ.comp (toCompletion K A)) = χ :=
  (eq_completionLift hB _ rfl).symm

/-- Lifting `toCompletion K A` itself gives the identity homomorphism on `completion K A`. -/
@[simp]
theorem completionLift_toCompletion_self :
    completionLift (isAffinoidAlgebra_completion (K := K) (A := A)) (toCompletion K A) =
      AlgHom.id K (completion K A) :=
  (eq_completionLift isAffinoidAlgebra_completion (toCompletion K A)
    (AlgHom.id_comp (toCompletion K A))).symm

/-- **Universal property of affinoid completion**: for every affinoid `K`-algebra `B` and every
`K`-algebra homomorphism `ψ : A →ₐ[K] B`, there exists a unique `K`-algebra homomorphism
`χ : completion K A →ₐ[K] B` such that `χ.comp (toCompletion K A) = ψ`. -/
theorem existsUnique_completion_lift (hB : IsAffinoidAlgebra K B) (ψ : A →ₐ[K] B) :
    ∃! χ : completion K A →ₐ[K] B, χ.comp (toCompletion K A) = ψ :=
  ⟨completionLift hB ψ, completionLift_comp_toCompletion hB ψ, fun _ hχ ↦ eq_completionLift hB ψ hχ⟩

/-- **Universal completion adjunction bijection**: precomposition with `toCompletion K A` is a
canonical equivalence `(completion K A →ₐ[K] B) ≃ (A →ₐ[K] B)` for every affinoid `K`-algebra `B`,
with inverse `completionLift hB`. -/
noncomputable def completionAlgHomEquiv (hB : IsAffinoidAlgebra K B) :
    (completion K A →ₐ[K] B) ≃ (A →ₐ[K] B) where
  toFun χ := χ.comp (toCompletion K A)
  invFun ψ := completionLift hB ψ
  left_inv χ := completionLift_comp hB χ
  right_inv ψ := completionLift_comp_toCompletion hB ψ

/-- Forward evaluation of `completionAlgHomEquiv hB` as precomposition with `toCompletion K A`. -/
@[simp, grind =]
theorem completionAlgHomEquiv_apply (hB : IsAffinoidAlgebra K B)
    (χ : completion K A →ₐ[K] B) :
    completionAlgHomEquiv hB χ = χ.comp (toCompletion K A) :=
  (rfl)

/-- Inverse evaluation of `completionAlgHomEquiv hB` as `completionLift hB`. -/
@[simp, grind =]
theorem completionAlgHomEquiv_symm_apply (hB : IsAffinoidAlgebra K B) (ψ : A →ₐ[K] B) :
    (completionAlgHomEquiv hB).symm ψ = completionLift hB ψ :=
  (rfl)

end CompletionAdjunction

/-! ### 3. Functoriality and presentation independence of affinoid completions -/

section Functoriality

variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  {A A' A'' : Type*} [CommRing A] [Algebra K A] [IsDaggerAlgebra K A]
  [CommRing A'] [Algebra K A'] [IsDaggerAlgebra K A']
  [CommRing A''] [Algebra K A''] [IsDaggerAlgebra K A'']

/-- **Functoriality of affinoid completion**: a `K`-algebra homomorphism `φ : A →ₐ[K] A'` between
`K`-dagger algebras induces a canonical `K`-algebra homomorphism
`completionMap φ : completion K A →ₐ[K] completion K A'` extending `(toCompletion K A').comp φ`. -/
noncomputable def completionMap (φ : A →ₐ[K] A') :
    completion K A →ₐ[K] completion K A' :=
  completionLift isAffinoidAlgebra_completion ((toCompletion K A').comp φ)

/-- Explicit definition of `completionMap φ` as `completionLift` of `(toCompletion K A').comp φ`. -/
theorem completionMap_def (φ : A →ₐ[K] A') :
    completionMap φ =
      completionLift (isAffinoidAlgebra_completion (K := K) (A := A'))
        ((toCompletion K A').comp φ) :=
  (rfl)

/-- Precomposing `completionMap φ` with `toCompletion K A` equals `(toCompletion K A').comp φ`. -/
@[simp]
theorem completionMap_comp_toCompletion (φ : A →ₐ[K] A') :
    (completionMap φ).comp (toCompletion K A) = (toCompletion K A').comp φ :=
  completionLift_comp_toCompletion isAffinoidAlgebra_completion ((toCompletion K A').comp φ)

/-- Evaluating `completionMap φ` on `toCompletion K A a` yields `toCompletion K A' (φ a)`. -/
@[simp, grind =]
theorem completionMap_toCompletion (φ : A →ₐ[K] A') (a : A) :
    completionMap φ (toCompletion K A a) = toCompletion K A' (φ a) :=
  completionLift_toCompletion isAffinoidAlgebra_completion ((toCompletion K A').comp φ) a

/-- Uniqueness characterization of `completionMap φ`. -/
theorem eq_completionMap (φ : A →ₐ[K] A') {χ : completion K A →ₐ[K] completion K A'}
    (hχ : χ.comp (toCompletion K A) = (toCompletion K A').comp φ) :
    χ = completionMap φ :=
  eq_completionLift isAffinoidAlgebra_completion ((toCompletion K A').comp φ) hχ

/-- `completionMap` sends the identity homomorphism of `A` to the identity homomorphism of
`completion K A`. -/
@[simp, grind =]
theorem completionMap_id :
    completionMap (AlgHom.id K A) = AlgHom.id K (completion K A) :=
  (eq_completionMap (AlgHom.id K A) (by simp)).symm

/-- `completionMap` is covariant with respect to composition of `K`-algebra homomorphisms. -/
theorem completionMap_comp (φ' : A' →ₐ[K] A'') (φ : A →ₐ[K] A') :
    completionMap (φ'.comp φ) = (completionMap φ').comp (completionMap φ) :=
  (eq_completionMap (φ'.comp φ) <| by
    rw [AlgHom.comp_assoc, completionMap_comp_toCompletion, ← AlgHom.comp_assoc,
      completionMap_comp_toCompletion, AlgHom.comp_assoc]).symm

/-- Pointwise functoriality of `completionMap` under composition. -/
@[simp, grind =]
theorem completionMap_completionMap (φ' : A' →ₐ[K] A'') (φ : A →ₐ[K] A')
    (x : completion K A) :
    completionMap φ' (completionMap φ x) = completionMap (φ'.comp φ) x :=
  (AlgHom.congr_fun (completionMap_comp φ' φ) x).symm

/-- Precomposing `completionLift hB ψ` with `completionMap φ` equals
`completionLift hB (ψ.comp φ)`. -/
@[simp]
theorem completionLift_comp_completionMap {B : Type*} [CommRing B] [Algebra K B]
    (hB : IsAffinoidAlgebra K B) (ψ : A' →ₐ[K] B) (φ : A →ₐ[K] A') :
    (completionLift hB ψ).comp (completionMap φ) = completionLift hB (ψ.comp φ) :=
  eq_completionLift hB (ψ.comp φ) <| by
    rw [AlgHom.comp_assoc, completionMap_comp_toCompletion, ← AlgHom.comp_assoc,
      completionLift_comp_toCompletion]

/-- Pointwise naturality of `completionLift` with respect to `completionMap`. -/
@[simp, grind =]
theorem completionLift_completionMap {B : Type*} [CommRing B] [Algebra K B]
    (hB : IsAffinoidAlgebra K B) (ψ : A' →ₐ[K] B) (φ : A →ₐ[K] A') (x : completion K A) :
    completionLift hB ψ (completionMap φ x) = completionLift hB (ψ.comp φ) x :=
  AlgHom.congr_fun (completionLift_comp_completionMap hB ψ φ) x

/-- **Isomorphism invariance of affinoid completion**: a `K`-algebra isomorphism `e : A ≃ₐ[K] A'`
between `K`-dagger algebras induces a canonical `K`-algebra isomorphism
`completionCongr e : completion K A ≃ₐ[K] completion K A'`. -/
noncomputable def completionCongr (e : A ≃ₐ[K] A') :
    completion K A ≃ₐ[K] completion K A' :=
  AlgEquiv.ofAlgHom (completionMap e.toAlgHom) (completionMap e.symm.toAlgHom)
    (by
      have he : e.toAlgHom.comp e.symm.toAlgHom = AlgHom.id K A' := by ext y; simp
      rw [← completionMap_comp, he, completionMap_id])
    (by
      have he : e.symm.toAlgHom.comp e.toAlgHom = AlgHom.id K A := by ext x; simp
      rw [← completionMap_comp, he, completionMap_id])

/-- Underlying `AlgHom` of `completionCongr e`. -/
theorem completionCongr_def (e : A ≃ₐ[K] A') :
    (completionCongr e).toAlgHom = completionMap e.toAlgHom :=
  (rfl)

/-- Forward evaluation of `completionCongr e`. -/
@[simp, grind =]
theorem completionCongr_apply (e : A ≃ₐ[K] A') (x : completion K A) :
    completionCongr e x = completionMap e.toAlgHom x :=
  (rfl)

/-- Symmetry of `completionCongr`: `(completionCongr e).symm = completionCongr e.symm`. -/
theorem completionCongr_symm (e : A ≃ₐ[K] A') :
    (completionCongr e).symm = completionCongr e.symm :=
  (rfl)

/-- Inverse evaluation of `completionCongr e`. -/
@[simp, grind =]
theorem completionCongr_symm_apply (e : A ≃ₐ[K] A') (y : completion K A') :
    (completionCongr e).symm y = completionMap e.symm.toAlgHom y :=
  (rfl)

/-- `completionCongr e` intertwines `toCompletion K A` and `toCompletion K A'`. -/
@[grind =]
theorem completionCongr_toCompletion (e : A ≃ₐ[K] A') (a : A) :
    completionCongr e (toCompletion K A a) = toCompletion K A' (e a) :=
  completionMap_toCompletion e.toAlgHom a

/-- `completionCongr` preserves the identity isomorphism. -/
@[simp, grind =]
theorem completionCongr_refl :
    completionCongr (AlgEquiv.refl : A ≃ₐ[K] A) = AlgEquiv.refl := by
  ext x
  exact AlgHom.congr_fun completionMap_id x

/-- `completionCongr` respects composition of `K`-algebra isomorphisms. -/
@[simp, grind =]
theorem completionCongr_trans (e : A ≃ₐ[K] A') (e' : A' ≃ₐ[K] A'') :
    completionCongr (e.trans e') = (completionCongr e).trans (completionCongr e') := by
  ext x
  exact AlgHom.congr_fun (completionMap_comp e'.toAlgHom e.toAlgHom) x

end Functoriality

section PresentationToCompletion

variable {K : Type*} [NormedField K] [IsUltrametricDist K]

/-- For an arbitrary surjective presentation `π : W_m(K) →ₐ[K] A`, the canonical `K`-algebra
homomorphism `A →ₐ[K] T_m(K) ⧸ (ker π) T_m(K)` induced by `W_m(K) ↪ T_m(K)`. -/
noncomputable def presentationToCompletion {m : ℕ} {A : Type*} [CommRing A] [Algebra K A]
    (π : washnitzerAlgebra (Fin m) K →ₐ[K] A) (hπ : Function.Surjective π) :
    A →ₐ[K] IsRestricted.subring (R := K) (fun _ : Fin m ↦ (1 : ℝ)) ⧸
      (RingHom.ker π).map (washnitzerAlgebra.toTate (Fin m) K) :=
  (Ideal.quotientMapₐ _ (washnitzerAlgebra.toTate (Fin m) K) Ideal.le_comap_map).comp
    (Ideal.quotientKerAlgEquivOfSurjective hπ).symm.toAlgHom

/-- Explicit definition of `presentationToCompletion`. -/
theorem presentationToCompletion_def {m : ℕ} {A : Type*} [CommRing A] [Algebra K A]
    (π : washnitzerAlgebra (Fin m) K →ₐ[K] A) (hπ : Function.Surjective π) :
    presentationToCompletion π hπ =
      (Ideal.quotientMapₐ _ (washnitzerAlgebra.toTate (Fin m) K) Ideal.le_comap_map).comp
        (Ideal.quotientKerAlgEquivOfSurjective hπ).symm.toAlgHom :=
  (rfl)

/-- Evaluating `presentationToCompletion π hπ` on `π f` yields the quotient class of
`washnitzerAlgebra.toTate (Fin m) K f`. -/
@[simp, grind =]
theorem presentationToCompletion_apply_presentation {m : ℕ} {A : Type*} [CommRing A] [Algebra K A]
    (π : washnitzerAlgebra (Fin m) K →ₐ[K] A) (hπ : Function.Surjective π)
    (f : washnitzerAlgebra (Fin m) K) :
    presentationToCompletion π hπ (π f) =
      Ideal.Quotient.mk _ (washnitzerAlgebra.toTate (Fin m) K f) := by
  simp [presentationToCompletion]

end PresentationToCompletion

section PresentationIndependence

variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  {A : Type*} [CommRing A] [Algebra K A] [IsDaggerAlgebra K A]

/-- **Presentation independence of affinoid completion**: for every `m : ℕ` and every surjective
`K`-algebra presentation `π : W_m(K) →ₐ[K] A`, there is a canonical `K`-algebra isomorphism
`(T_m(K) ⧸ (ker π) T_m(K)) ≃ₐ[K] completion K A` intertwining `presentationToCompletion π hπ` and
`toCompletion K A`. -/
noncomputable def completionPresentationEquiv {m : ℕ}
    (π : washnitzerAlgebra (Fin m) K →ₐ[K] A) (hπ : Function.Surjective π) :
    (IsRestricted.subring (R := K) (fun _ : Fin m ↦ (1 : ℝ)) ⧸
      (RingHom.ker π).map (washnitzerAlgebra.toTate (Fin m) K)) ≃ₐ[K] completion K A :=
  let Q := IsRestricted.subring (R := K) (fun _ : Fin m ↦ (1 : ℝ)) ⧸
    (RingHom.ker π).map (washnitzerAlgebra.toTate (Fin m) K)
  have hQ : IsAffinoidAlgebra K Q := isAffinoidAlgebra_tate.quotient _
  let fwd : Q →ₐ[K] completion K A :=
    presentationCompletionLift π isAffinoidAlgebra_completion (toCompletion K A)
  let inv : completion K A →ₐ[K] Q :=
    completionLift hQ (presentationToCompletion π hπ)
  AlgEquiv.ofAlgHom fwd inv
    (completion_algHom_ext isAffinoidAlgebra_completion <| by
      ext a
      obtain ⟨f, rfl⟩ := hπ a
      rw [AlgHom.comp_apply, AlgHom.comp_apply, completionLift_toCompletion,
        presentationToCompletion_apply_presentation]
      exact presentationCompletionLift_mk_toTate π isAffinoidAlgebra_completion
        (toCompletion K A) f)
    (presentationCompletion_algHom_ext hQ fun f ↦ by
      rw [AlgHom.comp_apply,
        presentationCompletionLift_mk_toTate π isAffinoidAlgebra_completion (toCompletion K A) f,
        completionLift_toCompletion, presentationToCompletion_apply_presentation,
        AlgHom.id_apply])

/-- Evaluating `completionPresentationEquiv π hπ` on the quotient class of `toTate f` yields
`toCompletion K A (π f)`. -/
@[simp, grind =]
theorem completionPresentationEquiv_mk_toTate {m : ℕ}
    (π : washnitzerAlgebra (Fin m) K →ₐ[K] A) (hπ : Function.Surjective π)
    (f : washnitzerAlgebra (Fin m) K) :
    completionPresentationEquiv π hπ
      (Ideal.Quotient.mk _ (washnitzerAlgebra.toTate (Fin m) K f)) =
      toCompletion K A (π f) :=
  presentationCompletionLift_mk_toTate π isAffinoidAlgebra_completion (toCompletion K A) f

/-- `completionPresentationEquiv π hπ` intertwines `presentationToCompletion π hπ` with
`toCompletion K A`. -/
@[simp, grind =]
theorem completionPresentationEquiv_presentationToCompletion {m : ℕ}
    (π : washnitzerAlgebra (Fin m) K →ₐ[K] A) (hπ : Function.Surjective π) (a : A) :
    completionPresentationEquiv π hπ (presentationToCompletion π hπ a) =
      toCompletion K A a := by
  obtain ⟨f, rfl⟩ := hπ a
  rw [presentationToCompletion_apply_presentation, completionPresentationEquiv_mk_toTate]

/-- The inverse of `completionPresentationEquiv π hπ` equals `completionLift` applied to
`presentationToCompletion π hπ`. -/
theorem completionPresentationEquiv_symm_def {m : ℕ}
    (π : washnitzerAlgebra (Fin m) K →ₐ[K] A) (hπ : Function.Surjective π) :
    (completionPresentationEquiv π hπ).symm.toAlgHom =
      completionLift (isAffinoidAlgebra_tate.quotient _) (presentationToCompletion π hπ) :=
  (rfl)

/-- `(completionPresentationEquiv π hπ).symm` sends `toCompletion K A a` to
`presentationToCompletion π hπ a`. -/
@[simp, grind =]
theorem completionPresentationEquiv_symm_toCompletion {m : ℕ}
    (π : washnitzerAlgebra (Fin m) K →ₐ[K] A) (hπ : Function.Surjective π) (a : A) :
    (completionPresentationEquiv π hπ).symm (toCompletion K A a) =
      presentationToCompletion π hπ a :=
  completionLift_toCompletion (isAffinoidAlgebra_tate.quotient _) (presentationToCompletion π hπ) a

/-- Evaluating `(completionPresentationEquiv π hπ).symm` on `toCompletion K A (π f)` yields the
quotient class of `toTate f`. -/
theorem completionPresentationEquiv_symm_toCompletion_presentation {m : ℕ}
    (π : washnitzerAlgebra (Fin m) K →ₐ[K] A) (hπ : Function.Surjective π)
    (f : washnitzerAlgebra (Fin m) K) :
    (completionPresentationEquiv π hπ).symm (toCompletion K A (π f)) =
      Ideal.Quotient.mk _ (washnitzerAlgebra.toTate (Fin m) K f) := by
  rw [completionPresentationEquiv_symm_toCompletion, presentationToCompletion_apply_presentation]

variable (K) in
/-- Canonical `K`-algebra isomorphism identifying the affinoid completion of the `n`-variable
Monsky–Washnitzer algebra `W_n(K)` with the `n`-variable unit-radius Tate algebra `T_n(K)`. -/
noncomputable def completionWashnitzerEquiv (n : ℕ) :
    IsRestricted.subring (R := K) (fun _ : Fin n ↦ (1 : ℝ)) ≃ₐ[K]
      completion K (washnitzerAlgebra (Fin n) K) :=
  (AlgEquiv.quotientBot K (IsRestricted.subring (R := K) (fun _ : Fin n ↦ (1 : ℝ)))).symm.trans <|
    (Ideal.quotientEquivAlgOfEq K <| by
      have hker : RingHom.ker (AlgHom.id K (washnitzerAlgebra (Fin n) K)) = ⊥ :=
        (RingHom.injective_iff_ker_eq_bot _).mp Function.injective_id
      rw [hker, Ideal.map_bot]).trans
      (completionPresentationEquiv (AlgHom.id K (washnitzerAlgebra (Fin n) K))
        Function.surjective_id)

/-- `completionWashnitzerEquiv K n` intertwines `washnitzerAlgebra.toTate` with `toCompletion`. -/
@[simp, grind =]
theorem completionWashnitzerEquiv_toTate (n : ℕ) (f : washnitzerAlgebra (Fin n) K) :
    completionWashnitzerEquiv K n (washnitzerAlgebra.toTate (Fin n) K f) =
      toCompletion K (washnitzerAlgebra (Fin n) K) f := by
  simpa [completionWashnitzerEquiv] using
    completionPresentationEquiv_mk_toTate (AlgHom.id K (washnitzerAlgebra (Fin n) K))
      Function.surjective_id f

/-- `(completionWashnitzerEquiv K n).symm` sends `toCompletion K (washnitzerAlgebra (Fin n) K) f`
back to `washnitzerAlgebra.toTate (Fin n) K f`. -/
@[simp, grind =]
theorem completionWashnitzerEquiv_symm_toCompletion (n : ℕ) (f : washnitzerAlgebra (Fin n) K) :
    (completionWashnitzerEquiv K n).symm (toCompletion K (washnitzerAlgebra (Fin n) K) f) =
      washnitzerAlgebra.toTate (Fin n) K f := by
  apply (completionWashnitzerEquiv K n).injective
  rw [AlgEquiv.apply_symm_apply, completionWashnitzerEquiv_toTate]

end PresentationIndependence

/-! ### 4. Supremum seminorm invariance, maximum modulus principle, and nilradical criterion -/

section SupSeminorm

variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  {A B : Type*} [CommRing A] [Algebra K A] [IsDaggerAlgebra K A]
  [CommRing B] [Algebra K B] [IsDaggerAlgebra K B]

/-- Pulling a classical point `x : MaximalSpectrum (completion K A)` back along `toCompletion K A`
preserves point norms: `|a(τ_A⁻¹(x))| = |(τ_A a)(x)|`. -/
@[grind =]
theorem pointNorm_maximalSpectrumComap_toCompletion (x : MaximalSpectrum (completion K A))
    (a : A) :
    pointNorm K (isAffinoidAlgebra_completion.maximalSpectrumComap (toCompletion K A) x) a =
      pointNorm K x (toCompletion K A a) :=
  isAffinoidAlgebra_completion.pointNorm_maximalSpectrumComap (toCompletion K A) x a

/-- **Supremum seminorm invariance under affinoid completion**: for every `K`-dagger algebra `A`
and every `a : A`, `|τ_A(a)|_sup = |a|_sup`. -/
@[simp, grind =]
theorem supSeminorm_toCompletion (a : A) :
    supSeminorm K (toCompletion K A a) = supSeminorm K a := by
  rw [supSeminorm_eq_iSup, supSeminorm_eq_iSup,
    ← (maximalSpectrumComap_toCompletion_bijective (K := K) (A := A)).surjective.iSup_comp]
  exact iSup_congr fun x ↦ (pointNorm_maximalSpectrumComap_toCompletion x a).symm

namespace IsDaggerAlgebra

/-- Every `K`-algebra homomorphism into a `K`-dagger algebra `A` contracts maximal ideals of `A`
to maximal ideals of the source, since residue fields of `A` at maximal ideals are finite over
`K`. -/
theorem comap_isMaximal {C : Type*} [CommRing C] [Algebra K C]
    (φ : C →ₐ[K] A) (m : Ideal A) [m.IsMaximal] : (m.comap φ).IsMaximal := by
  let q : C ⧸ m.comap φ →ₐ[K] A ⧸ m := Ideal.quotientMapₐ m φ le_rfl
  have : Module.Finite K (A ⧸ m) := finite_quotient_of_isMaximal K m
  have : Module.Finite K (C ⧸ m.comap φ) :=
    Module.Finite.of_injective q.toLinearMap Ideal.quotientMap_injective
  have : IsDomain (C ⧸ m.comap φ) :=
    (Ideal.Quotient.isDomain_iff_prime (m.comap φ)).mpr inferInstance
  exact (Ideal.Quotient.maximal_ideal_iff_isField_quotient _).mpr
    (IsField.of_isDomain_of_finite K _)

/-- At a classical point `x` of `A`, `pointNorm K x a = 0` iff `a ∈ x.asIdeal`. -/
theorem pointNorm_eq_zero_iff {x : MaximalSpectrum A} {a : A} :
    pointNorm K x a = 0 ↔ a ∈ x.asIdeal := by
  obtain ⟨y, rfl⟩ :=
    (maximalSpectrumComap_toCompletion_bijective (K := K) (A := A)).surjective x
  rw [pointNorm_maximalSpectrumComap_toCompletion,
    (isAffinoidAlgebra_completion (K := K) (A := A)).pointNorm_eq_zero_iff,
    IsAffinoidAlgebra.maximalSpectrumComap_asIdeal, Ideal.mem_comap]

/-- Point norms on a `K`-dagger algebra are multiplicative at every classical point. -/
theorem pointNorm_mul (x : MaximalSpectrum A) (a b : A) :
    pointNorm K x (a * b) = pointNorm K x a * pointNorm K x b := by
  obtain ⟨y, rfl⟩ :=
    (maximalSpectrumComap_toCompletion_bijective (K := K) (A := A)).surjective x
  simp only [pointNorm_maximalSpectrumComap_toCompletion, map_mul,
    (isAffinoidAlgebra_completion (K := K) (A := A)).pointNorm_mul]

/-- Point norms on a `K`-dagger algebra satisfy the ultrametric triangle inequality. -/
theorem pointNorm_add_le (x : MaximalSpectrum A) (a b : A) :
    pointNorm K x (a + b) ≤ max (pointNorm K x a) (pointNorm K x b) := by
  obtain ⟨y, rfl⟩ :=
    (maximalSpectrumComap_toCompletion_bijective (K := K) (A := A)).surjective x
  simpa only [pointNorm_maximalSpectrumComap_toCompletion, map_add] using
    (isAffinoidAlgebra_completion (K := K) (A := A)).pointNorm_add_le y
      (toCompletion K A a) (toCompletion K A b)

/-- Ultrametric subadditivity of the supremum seminorm on a `K`-dagger algebra:
`|a + b|_sup ≤ max |a|_sup |b|_sup`. -/
theorem supSeminorm_add_le (a b : A) :
    supSeminorm K (a + b) ≤ max (supSeminorm K a) (supSeminorm K b) := by
  rw [← supSeminorm_toCompletion (K := K) (a + b), map_add,
    ← supSeminorm_toCompletion (K := K) a, ← supSeminorm_toCompletion (K := K) b]
  exact (isAffinoidAlgebra_completion (K := K) (A := A)).supSeminorm_add_le _ _

/-- Nonarchimedean property of `supSeminorm K` on a `K`-dagger algebra `A`. -/
theorem isNonarchimedean_supSeminorm : IsNonarchimedean (supSeminorm K : A → ℝ) :=
  supSeminorm_add_le

/-- Submultiplicativity of the supremum seminorm on a `K`-dagger algebra:
`|a * b|_sup ≤ |a|_sup * |b|_sup`. -/
theorem supSeminorm_mul_le (a b : A) :
    supSeminorm K (a * b) ≤ supSeminorm K a * supSeminorm K b := by
  rw [← supSeminorm_toCompletion (K := K) (a * b), map_mul,
    ← supSeminorm_toCompletion (K := K) a, ← supSeminorm_toCompletion (K := K) b]
  exact (isAffinoidAlgebra_completion (K := K) (A := A)).supSeminorm_mul_le _ _

variable (K A) in
/-- The supremum seminorm of a `K`-dagger algebra `A`, bundled as a `RingSeminorm A`. -/
noncomputable def supRingSeminorm : RingSeminorm A where
  toFun := supSeminorm K
  map_zero' := TauCeti.supSeminorm_zero
  add_le' a b := (supSeminorm_add_le a b).trans
    (max_le_add_of_nonneg (TauCeti.supSeminorm_nonneg a) (TauCeti.supSeminorm_nonneg b))
  neg' := TauCeti.supSeminorm_neg
  mul_le' := supSeminorm_mul_le

/-- Underlying function characterization of `IsDaggerAlgebra.supRingSeminorm`. -/
theorem supRingSeminorm_def : ⇑(supRingSeminorm K A) = supSeminorm K :=
  (rfl)

/-- Pointwise evaluation of `IsDaggerAlgebra.supRingSeminorm`. -/
@[simp, grind =]
theorem supRingSeminorm_apply (a : A) : supRingSeminorm K A a = supSeminorm K a :=
  (rfl)

/-- **Maximum modulus principle for dagger algebras**: on a nontrivial `K`-dagger algebra `A`,
every element `a : A` attains its supremum seminorm at a classical point
`x : MaximalSpectrum A`. -/
theorem exists_pointNorm_eq_supSeminorm [Nontrivial A] (a : A) :
    ∃ x : MaximalSpectrum A, pointNorm K x a = supSeminorm K a := by
  have : Nontrivial (completion K A) :=
    (toCompletion_injective (K := K) (A := A)).nontrivial
  obtain ⟨y, hy⟩ :=
    (isAffinoidAlgebra_completion (K := K) (A := A)).exists_pointNorm_eq_supSeminorm
      (toCompletion K A a)
  refine ⟨isAffinoidAlgebra_completion.maximalSpectrumComap (toCompletion K A) y, ?_⟩
  rw [pointNorm_maximalSpectrumComap_toCompletion, hy, supSeminorm_toCompletion]

/-- A strict positive upper bound on `supSeminorm K a` holds if and only if it holds strictly at
every classical point of `A`. -/
theorem supSeminorm_lt_iff {a : A} {r : ℝ} (hr : 0 < r) :
    supSeminorm K a < r ↔ ∀ x : MaximalSpectrum A, pointNorm K x a < r := by
  refine ⟨fun h x ↦ (pointNorm_le_supSeminorm x a).trans_lt h, fun h ↦ ?_⟩
  cases subsingleton_or_nontrivial A with
  | inl _ => rwa [supSeminorm_eq_zero_of_subsingleton]
  | inr _ =>
    obtain ⟨x, hx⟩ := exists_pointNorm_eq_supSeminorm (K := K) a
    exact hx ▸ h x

/-- **Nilradical kernel criterion for the supremum seminorm**: an element `a` of a `K`-dagger
algebra `A` satisfies `|a|_sup = 0` if and only if `a` is nilpotent. -/
theorem supSeminorm_eq_zero_iff {a : A} :
    supSeminorm K a = 0 ↔ IsNilpotent a := by
  rw [← supSeminorm_toCompletion (K := K) a,
    (isAffinoidAlgebra_completion (K := K) (A := A)).supSeminorm_eq_zero_iff]
  refine ⟨fun ⟨n, hn⟩ ↦ ⟨n, toCompletion_injective (K := K) (A := A) ?_⟩,
    fun ⟨n, hn⟩ ↦ ⟨n, by rw [← map_pow, hn, map_zero]⟩⟩
  rw [map_pow, hn, map_zero]

/-- **Separation criterion for the supremum seminorm**: `supSeminorm K` separates points of a
`K`-dagger algebra `A` if and only if `A` is reduced. -/
theorem isReduced_iff_supSeminorm_eq_zero :
    IsReduced A ↔ ∀ a : A, supSeminorm K a = 0 → a = 0 := by
  simp_rw [supSeminorm_eq_zero_iff (K := K), isReduced_iff]

/-- **Contraction of the supremum seminorm**: every `K`-algebra homomorphism `φ : A →ₐ[K] B`
between `K`-dagger algebras satisfies `|φ a|_sup ≤ |a|_sup` for all `a : A`. -/
theorem supSeminorm_map_le (φ : A →ₐ[K] B) (a : A) :
    supSeminorm K (φ a) ≤ supSeminorm K a := by
  rw [← supSeminorm_toCompletion (K := K) (φ a), ← completionMap_toCompletion,
    ← supSeminorm_toCompletion (K := K) a]
  exact (isAffinoidAlgebra_completion (K := K) (A := A)).supSeminorm_map_le
    isAffinoidAlgebra_completion (completionMap φ) (toCompletion K A a)

/-- **Integral injective invariance of the supremum seminorm**: if `φ : C →ₐ[K] A` is an injective
integral `K`-algebra homomorphism from a commutative `K`-algebra `C` into a `K`-dagger algebra `A`
(in particular when `C` itself is a `K`-dagger algebra), then `|φ c|_sup = |c|_sup` for all
`c : C`. -/
theorem supSeminorm_map_of_isIntegral {C : Type*} [CommRing C] [Algebra K C]
    (φ : C →ₐ[K] A) (hφ : φ.toRingHom.IsIntegral) (hφi : Function.Injective φ) (c : C) :
    supSeminorm K (φ c) = supSeminorm K c := by
  let g : MaximalSpectrum A → MaximalSpectrum C := fun y ↦
    ⟨y.asIdeal.comap φ, comap_isMaximal (K := K) φ y.asIdeal⟩
  have hg : Function.Surjective g := by
    let _ : Algebra C A := φ.toRingHom.toAlgebra
    have : Algebra.IsIntegral C A := ⟨hφ⟩
    intro x
    obtain ⟨m, hm, hmcomap⟩ :=
      Ideal.exists_ideal_over_maximal_of_isIntegral (R := C) (S := A) x.asIdeal (by
        have hinj : Function.Injective (algebraMap C A) := hφi
        rw [(RingHom.injective_iff_ker_eq_bot _).mp hinj]
        exact bot_le)
    exact ⟨⟨m, hm⟩, MaximalSpectrum.ext hmcomap⟩
  rw [supSeminorm_eq_iSup, supSeminorm_eq_iSup, ← hg.iSup_comp]
  exact iSup_congr fun y ↦
    (pointNorm_comap φ y (comap_isMaximal (K := K) φ y.asIdeal) c).symm

end IsDaggerAlgebra

end SupSeminorm

/-! ### 5. Universal catenarity of Monsky–Washnitzer and dagger algebras -/

section UniversallyCatenary

variable {F : Type*} [NormedField F] [IsUltrametricDist F] [CompleteSpace F]

/-- **Monsky–Washnitzer algebras are universally catenary**: over any complete ultrametric normed
field `F` (including trivially normed fields) and any finite variable set `σ`, `W_σ(F)` is a
regular Noetherian ring and therefore universally catenary. -/
instance washnitzerAlgebra.isUniversallyCatenary {σ : Type*} [Finite σ] :
    TauCeti.Excellence.IsUniversallyCatenary (washnitzerAlgebra σ F) :=
  inferInstance

/-- **Dagger algebras are universally catenary**: over any complete ultrametric normed field `F`
(including trivially normed fields), every `F`-dagger algebra `D` is universally catenary; in
particular `D` and every finitely generated `D`-algebra are catenary. -/
theorem IsDaggerAlgebra.isUniversallyCatenary {D : Type*} [CommRing D] [Algebra F D]
    [IsDaggerAlgebra F D] : TauCeti.Excellence.IsUniversallyCatenary D := by
  obtain ⟨n, π, hπ⟩ := IsDaggerAlgebra.exists_surjective (K := F) (A := D)
  exact π.toRingHom.isUniversallyCatenary_of_surjective hπ

/-- Every algebra of finite type over an `F`-dagger algebra is catenary. -/
theorem IsDaggerAlgebra.isCatenary_of_finiteType {D E : Type*} [CommRing D] [Algebra F D]
    [IsDaggerAlgebra F D] [CommRing E] [Algebra D E] [Algebra.FiniteType D E] :
    TauCeti.Excellence.IsCatenary E := by
  have := IsDaggerAlgebra.isUniversallyCatenary (F := F) (D := D)
  exact TauCeti.Excellence.IsUniversallyCatenary.isCatenary_of_finiteType (R := D)

end UniversallyCatenary

/-! ### 6. Domain-authentic witnesses: `DualNumber K` vs. `washnitzerAlgebra (Fin 1) K` -/

section Witnesses

variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]

variable (K) in
/-- Over a complete nontrivially normed ultrametric field `K`, the dual numbers `K[ε]` form a
nonreduced `K`-dagger algebra, being finite-dimensional over `K`. -/
instance dualNumber_isDaggerAlgebra : IsDaggerAlgebra K K[ε] :=
  have : Module.Finite K K[ε] := inferInstanceAs (Module.Finite K (K × K))
  IsDaggerAlgebra.of_finite (A := K)

/-- In `DualNumber K`, the nilpotent generator `ε` satisfies `|ε|_sup = 0` while remaining nonzero
both in `K[ε]` and in its affinoid completion `completion K K[ε]`, demonstrating that
`supSeminorm K` fails to separate points on nonreduced dagger algebras whereas `toCompletion K`
injectively preserves nilpotent infinitesimals. -/
theorem dualNumber_eps_supSeminorm_and_toCompletion_ne_zero :
    (ε : K[ε]) ≠ 0 ∧
      supSeminorm K (ε : K[ε]) = 0 ∧
      toCompletion K K[ε] (ε : K[ε]) ≠ 0 ∧
      ¬ IsReduced K[ε] := by
  have heps : (ε : K[ε]) ≠ 0 := by
    intro h
    have hs := congrArg TrivSqZeroExt.snd h
    simp at hs
  refine ⟨heps, IsDaggerAlgebra.supSeminorm_eq_zero_iff.mpr ⟨2, by simp⟩, fun h ↦ ?_, fun hred ↦ ?_⟩
  · exact heps (toCompletion_injective (h.trans (map_zero _).symm))
  · exact heps ((IsDaggerAlgebra.isReduced_iff_supSeminorm_eq_zero (K := K) (A := K[ε])).mp hred
      (ε : K[ε]) (IsDaggerAlgebra.supSeminorm_eq_zero_iff.mpr ⟨2, by simp⟩))

/-- Over a complete nontrivially normed ultrametric field `K`, for any nonempty finite variable
set `σ`, the canonical completion map `toCompletion K (washnitzerAlgebra σ K)` is not surjective,
reflecting the strict inclusion `W_σ(K) ⊊ T_σ(K)`. -/
theorem not_surjective_toCompletion_washnitzerAlgebra {σ : Type*} [Finite σ] [Nonempty σ] :
    ¬ Function.Surjective (toCompletion K (washnitzerAlgebra σ K)) := by
  intro hsurj
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin σ
  have : Nonempty (Fin n) := e.symm.nonempty
  let eW : washnitzerAlgebra (Fin n) K ≃ₐ[K] washnitzerAlgebra σ K :=
    washnitzerAlgebra.renameAlgEquiv e.symm
  let eqv := completionPresentationEquiv eW.toAlgHom eW.surjective
  have hker : RingHom.ker eW.toAlgHom = ⊥ :=
    (RingHom.injective_iff_ker_eq_bot _).mp eW.injective
  let q : IsRestricted.subring (R := K) (fun _ : Fin n ↦ (1 : ℝ)) →ₐ[K]
      completion K (washnitzerAlgebra σ K) :=
    eqv.toAlgHom.comp (Ideal.Quotient.mkₐ K _)
  have hq_inj : Function.Injective q := by
    refine eqv.injective.comp fun x y hxy ↦ ?_
    have hmem : x - y ∈ (RingHom.ker eW.toAlgHom).map (washnitzerAlgebra.toTate (Fin n) K) :=
      Ideal.Quotient.eq.mp hxy
    rw [hker, Ideal.map_bot, Ideal.mem_bot, sub_eq_zero] at hmem
    exact hmem
  have hsurj_toTate : Function.Surjective (washnitzerAlgebra.toTate (Fin n) K) := by
    intro g
    obtain ⟨w, hw⟩ := hsurj (q g)
    refine ⟨eW.symm w, hq_inj ?_⟩
    calc q (washnitzerAlgebra.toTate (Fin n) K (eW.symm w))
        = toCompletion K (washnitzerAlgebra σ K) (eW (eW.symm w)) :=
          completionPresentationEquiv_mk_toTate eW.toAlgHom eW.surjective (eW.symm w)
      _ = toCompletion K (washnitzerAlgebra σ K) w := by rw [eW.apply_symm_apply]
      _ = q g := hw
  apply (washnitzerAlgebra_toSubring_lt (σ := Fin n) (K := K)).not_ge
  intro f hf
  obtain ⟨g, hg⟩ := hsurj_toTate ⟨f, hf⟩
  have hg' : (g : MvPowerSeries (Fin n) K) = f := by
    simpa only [washnitzerAlgebra.coe_toTate] using congrArg Subtype.val hg
  exact hg' ▸ g.2

/-- On the one-variable Monsky–Washnitzer algebra `W_1(K)`, the coordinate `X 0` has supremum
seminorm `1`, `supSeminorm K` separates points (`W_1(K)` is reduced), and `toCompletion` is
injective with dense range yet not surjective. -/
theorem washnitzerAlgebra_fin_one_witness :
    supSeminorm K (washnitzerAlgebra.X (Fin 1) K 0) = 1 ∧
      (∀ f : washnitzerAlgebra (Fin 1) K, supSeminorm K f = 0 → f = 0) ∧
      Function.Injective (toCompletion K (washnitzerAlgebra (Fin 1) K)) ∧
      DenseRange (toCompletion K (washnitzerAlgebra (Fin 1) K)) ∧
      ¬ Function.Surjective (toCompletion K (washnitzerAlgebra (Fin 1) K)) :=
  ⟨by simp,
    (IsDaggerAlgebra.isReduced_iff_supSeminorm_eq_zero (K := K)).mp inferInstance,
    toCompletion_injective,
    denseRange_toCompletion,
    not_surjective_toCompletion_washnitzerAlgebra⟩

/-- Concrete `[Nontrivial]` `2`-adic witness over `ℚ_[2]` simultaneously realizing the nonreduced
infinitesimal behavior on `ℚ_[2][ε]` and the reduced non-surjective completion behavior on
`washnitzerAlgebra (Fin 1) ℚ_[2]`. -/
theorem padic_dualNumber_and_washnitzer_witness :
    (ε : (ℚ_[2])[ε]) ≠ 0 ∧
      supSeminorm ℚ_[2] (ε : (ℚ_[2])[ε]) = 0 ∧
      toCompletion ℚ_[2] (ℚ_[2])[ε] (ε : (ℚ_[2])[ε]) ≠ 0 ∧
      supSeminorm ℚ_[2] (washnitzerAlgebra.X (Fin 1) ℚ_[2] 0) = 1 ∧
      ¬ Function.Surjective (toCompletion ℚ_[2] (washnitzerAlgebra (Fin 1) ℚ_[2])) := by
  obtain ⟨h1, h2, h3, -⟩ := dualNumber_eps_supSeminorm_and_toCompletion_ne_zero (K := ℚ_[2])
  obtain ⟨h4, -, -, -, h5⟩ := washnitzerAlgebra_fin_one_witness (K := ℚ_[2])
  exact ⟨h1, h2, h3, h4, h5⟩

end Witnesses

end TauCeti.Dagger
