module

public import PaperLib.RingTheory.Dagger.OmegaSequence.ExactSequence
public import TauCeti.RingTheory.Dagger.DaggerAlgebra.Completion
public import TauCeti.RingTheory.MvPowerSeries.TateAlgebra.Derivative

import TauCeti.RingTheory.Affinoid.FiniteQuotient
import TauCeti.RingTheory.Dagger.DaggerAlgebra.FaithfullyFlat
import TauCeti.RingTheory.Derivation.Ideal
import TauCeti.RingTheory.Flat.ProjectiveDimension
import TauCeti.RingTheory.Ideal.KrullIntersection
import TauCeti.RingTheory.MvPowerSeries.TateAlgebra.MaximalIdeal

/-!
# Faithfully Flat Completion Comparison and Conormal Sharpness Witnesses

Over a complete nontrivially normed ultrametric field `K`, this module establishes the comparison
between the universally finite differentials of a `K`-dagger algebra `A` and its affinoid
completion `completion K A`, together with characteristic-free sharpness witnesses for the conormal
sequence on `K⟨X⟩†`:

1. **Tate coordinate basis**: `Omega.tateBasis` constructs the free coordinate basis `(d Xᵢ)` of
   `Omega K (K⟨X_σ⟩)` over the unit-radius Tate algebra, yielding `Module.Finite B (Omega K B)`
   for every affinoid `K`-algebra `B` (`Omega.finite_of_isAffinoidAlgebra`).
2. **Faithfully flat completion comparison**: `Omega.completionTensorEquiv K A` identifies
   `completion K A ⊗[A] Omega K A` with `Omega K (completion K A)`, from which flatness,
   projectivity, and triviality of `Omega K A` descend along `toCompletion K A`
   (`Omega.flat_iff_flat_completion`, `Omega.projective_iff_projective_completion`,
   `Omega.subsingleton_iff_subsingleton_completion`).
3. **Sharpness witnesses**: on `W₁ = K⟨X⟩†`, `Omega.kerCotangentToTensor` is non-injective
   at `Ideal.span {X₀ ^ 2}` in all characteristics
   (`Omega.not_injective_kerCotangentToTensor_span_X_sq`) and bijective on the nontrivial cotangent
   module at `Ideal.span {X₀}` (`Omega.bijective_kerCotangentToTensor_span_X`).

## Main declarations

* `TauCeti.Dagger.Omega.tateBasis`, `TauCeti.Dagger.Omega.instFreeTate`,
  `TauCeti.Dagger.Omega.instFiniteTate`, `TauCeti.Dagger.Omega.d_tate_eq_sum`
* `TauCeti.Dagger.Omega.finite_of_isAffinoidAlgebra`, `TauCeti.Dagger.Omega.instFiniteCompletion`,
  `TauCeti.Dagger.Omega.completionTensorEquiv`,
  `TauCeti.Dagger.Omega.flat_iff_flat_completion`,
  `TauCeti.Dagger.Omega.projective_iff_projective_completion`,
  `TauCeti.Dagger.Omega.subsingleton_iff_subsingleton_completion`
* `TauCeti.Dagger.Omega.toCotangent_pow_three_X_ne_zero`,
  `TauCeti.Dagger.Omega.instNontrivialCotangentSpanXSq`,
  `TauCeti.Dagger.Omega.not_injective_kerCotangentToTensor_span_X_sq`,
  `TauCeti.Dagger.Omega.instNontrivialCotangentSpanX`,
  `TauCeti.Dagger.Omega.washnitzerFinOneQuotSpanXAlgEquiv`,
  `TauCeti.Dagger.Omega.bijective_kerCotangentToTensor_span_X`,
  `TauCeti.Dagger.Omega.injective_kerCotangentToTensor_span_X`
-/

public section

open TensorProduct

namespace TauCeti.Dagger.Omega

/-! ### Faithfully flat completion comparison -/

section TateAndCompletion

open _root_.MvPowerSeries TauCeti.MvPowerSeries

section TateBasis

variable (σ K : Type*) [Finite σ] [NontriviallyNormedField K] [IsUltrametricDist K]

local notation "Tate" => IsRestricted.subring (R := K) (fun _ : σ ↦ (1 : ℝ))

private noncomputable def tatePDerivPi : Derivation K Tate (σ → Tate) where
  toLinearMap := LinearMap.pi fun i ↦ (restrictedPDeriv i).toLinearMap
  map_one_eq_zero' := funext fun i ↦ (restrictedPDeriv i).map_one_eq_zero
  leibniz' a b := funext fun i ↦ (restrictedPDeriv i).leibniz a b

private theorem tatePDerivPi_X (i : σ) :
    tatePDerivPi σ K ⟨MvPowerSeries.X i, isRestricted_monomial _ (Finsupp.single i 1) 1⟩ =
      Pi.basisFun Tate σ i := by
  classical
  funext j
  obtain rfl | hij := eq_or_ne j i
  · change restrictedPDeriv j ⟨MvPowerSeries.X j, _⟩ = Pi.basisFun Tate σ j j; simp
  · change restrictedPDeriv j ⟨MvPowerSeries.X i, _⟩ = Pi.basisFun Tate σ i j
    simp [hij, restrictedPDeriv_X_of_ne hij.symm]

variable [CompleteSpace K]

private instance instNoetherianTate : IsNoetherianRing Tate :=
  isAffinoidAlgebra_tate.isNoetherianRing

private theorem tate_derivation_ext {M : Type*} [AddCommGroup M] [Module Tate M] [Module K M]
    [Module.Finite Tate M] {D₁ D₂ : Derivation K Tate M}
    (h : ∀ i : σ,
      D₁ ⟨MvPowerSeries.X i, isRestricted_monomial _ (Finsupp.single i 1) 1⟩ =
        D₂ ⟨MvPowerSeries.X i, isRestricted_monomial _ (Finsupp.single i 1) 1⟩) :
    D₁ = D₂ := by
  rw [← sub_eq_zero]
  set D := D₁ - D₂
  have hX (i : σ) :
      D ⟨MvPowerSeries.X i, isRestricted_monomial _ (Finsupp.single i 1) 1⟩ = 0 := by
    simp [D, h i]
  have hpoly (p : MvPolynomial σ K) :
      D (polynomialToRestricted (R := K) (fun _ : σ ↦ (1 : ℝ)) p) = 0 := by
    induction p using MvPolynomial.induction_on with
    | C a => simp [← MvPolynomial.algebraMap_eq]
    | add p q hp hq => simp [hp, hq]
    | mul_X p i hp => simp [Derivation.leibniz, hp, polynomialToRestricted_X, hX]
  ext g
  have hmem (𝔪 : Ideal Tate) (h𝔪 : 𝔪.IsMaximal) (n : ℕ) :
      D g ∈ (𝔪 ^ n • ⊤ : Submodule Tate M) := by
    have : Module.Finite K (Tate ⧸ 𝔪 ^ (n + 1)) :=
      isAffinoidAlgebra_tate.finite_quotient_pow 𝔪 (n + 1)
    obtain ⟨p, hp⟩ :=
      Ideal.quotientMkₐ_comp_polynomialToRestricted_surjective (𝔪 ^ (n + 1))
        (Ideal.Quotient.mk _ g)
    have hgp :
        g - polynomialToRestricted (R := K) (fun _ : σ ↦ (1 : ℝ)) p ∈ 𝔪 ^ (n + 1) :=
      Ideal.Quotient.eq.mp hp.symm
    simpa [hpoly] using D.apply_mem_pow_smul_top_of_mem_pow_succ hgp
  have hg : D g ∈
      (⨅ (𝔪 : Ideal Tate) (_ : 𝔪.IsMaximal) (n : ℕ) (_ : 0 < n),
        𝔪 ^ n • ⊤ : Submodule Tate M) := by
    simp only [Submodule.mem_iInf]; exact fun 𝔪 h𝔪 n _ ↦ hmem 𝔪 h𝔪 n
  rw [Ideal.iInf_isMaximal_pow_smul_eq_bot, Submodule.mem_bot] at hg
  simpa using hg

private theorem bijective_lift_tatePDerivPi : Function.Bijective (lift (tatePDerivPi σ K)) := by
  classical
  have := Fintype.ofFinite σ
  refine ⟨(injective_iff_map_eq_zero _).mpr fun z hz ↦ ?_, ?_⟩
  · obtain ⟨y, rfl⟩ := ofKaehler_surjective K Tate z
    rw [lift_ofKaehler] at hz
    refine ofKaehler_eq_zero_iff.mpr fun N _ ↦ ?_
    let DN := N.mkQ.compDer (KaehlerDifferential.D K Tate)
    let v := Fintype.linearCombination Tate fun i ↦
      DN ⟨MvPowerSeries.X i, isRestricted_monomial _ (Finsupp.single i 1) 1⟩
    have hD : v.compDer (tatePDerivPi σ K) = DN :=
      tate_derivation_ext σ K fun i ↦ by
        simp [v, tatePDerivPi_X, Fintype.linearCombination_apply_single]
    have hmk : N.mkQ = v ∘ₗ (tatePDerivPi σ K).liftKaehlerDifferential :=
      Derivation.liftKaehlerDifferential_unique _ _ <| Derivation.ext fun a ↦
        (DFunLike.congr_fun hD a).symm.trans
          (congrArg v ((tatePDerivPi σ K).liftKaehlerDifferential_comp_D a)).symm
    rw [← Submodule.Quotient.mk_eq_zero, ← N.mkQ_apply, hmk, LinearMap.comp_apply, hz, map_zero]
  · rw [← LinearMap.range_eq_top, eq_top_iff, ← (Pi.basisFun Tate σ).span_eq,
      Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    refine ⟨d K Tate
      ⟨MvPowerSeries.X i, isRestricted_monomial _ (Finsupp.single i 1) 1⟩, ?_⟩
    rw [lift_d, tatePDerivPi_X]

/-- Coordinate basis `(d Xᵢ)_{i ∈ σ}` of `Omega K (K⟨X_σ⟩)` over the unit-radius Tate
algebra. -/
noncomputable def tateBasis : Module.Basis σ Tate (Omega K Tate) :=
  .ofEquivFun (.ofBijective (lift (tatePDerivPi σ K)) (bijective_lift_tatePDerivPi σ K))

/-- Universally finite differentials of the unit-radius Tate algebra are free. -/
noncomputable instance instFreeTate : Module.Free Tate (Omega K Tate) :=
  .of_basis (tateBasis σ K)

/-- Universally finite differentials of the unit-radius Tate algebra are finitely generated. -/
instance instFiniteTate : Module.Finite Tate (Omega K Tate) :=
  .of_basis (tateBasis σ K)

variable {σ K}

/-- The `i`-th coordinate of `d K Tate g` in `tateBasis σ K` is `restrictedPDeriv i g`. -/
@[simp, grind =]
theorem tateBasis_repr_d (g : Tate) (i : σ) :
    (tateBasis σ K).repr (d K Tate g) i = restrictedPDeriv i g := by
  simp [tateBasis, tatePDerivPi]

/-- The `i`-th basis vector of `tateBasis σ K` is `d K Tate Xᵢ`. -/
@[simp, grind =]
theorem tateBasis_apply (i : σ) :
    tateBasis σ K i =
      d K Tate ⟨MvPowerSeries.X i, isRestricted_monomial _ (Finsupp.single i 1) 1⟩ := by
  classical
  refine (tateBasis σ K).repr.injective (Finsupp.ext fun j ↦ ?_)
  rw [Module.Basis.repr_self, tateBasis_repr_d]
  obtain rfl | hij := eq_or_ne j i
  · simp
  · simp [hij, restrictedPDeriv_X_of_ne hij.symm]

/-- Coordinate expansion of `d K Tate g` for a restricted series `g ∈ K⟨X_τ⟩`. -/
theorem d_tate_eq_sum {τ : Type*} [Fintype τ]
    (g : IsRestricted.subring (R := K) (fun _ : τ ↦ (1 : ℝ))) :
    d K _ g = ∑ i : τ, restrictedPDeriv i g • tateBasis τ K i := by
  conv_lhs => rw [← (tateBasis τ K).sum_repr (d K _ g)]
  refine Finset.sum_congr rfl fun i _ ↦ by rw [tateBasis_repr_d]

end TateBasis

section CompletionComparison

variable (K : Type*) [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]

/-- Universally finite differentials of any affinoid `K`-algebra are finitely generated. -/
theorem finite_of_isAffinoidAlgebra {B : Type*} [CommRing B] [Algebra K B]
    (hB : IsAffinoidAlgebra K B) : Module.Finite B (Omega K B) := by
  obtain ⟨n, φ, hφ⟩ := (isAffinoidAlgebra_iff K B).mp hB
  let _ : Algebra (IsRestricted.subring (R := K) (fun _ : Fin n ↦ (1 : ℝ))) B :=
    φ.toRingHom.toAlgebra
  have : IsScalarTower K (IsRestricted.subring (R := K) (fun _ : Fin n ↦ (1 : ℝ))) B :=
    IsScalarTower.of_algebraMap_eq fun c ↦ (φ.commutes c).symm
  exact finite_of_surjective (R := K) hφ

variable (A : Type*) [CommRing A] [Algebra K A]

section PresentationAlpha

open scoped TauCeti.Dagger.Omega.RestrictScalars

private noncomputable def presentationAlpha (n : ℕ)
    (J : Ideal (IsRestricted.subring (R := K) (fun _ : Fin n ↦ (1 : ℝ))))
    [Algebra A (IsRestricted.subring (R := K) (fun _ : Fin n ↦ (1 : ℝ)) ⧸ J)]
    [IsScalarTower K A (IsRestricted.subring (R := K) (fun _ : Fin n ↦ (1 : ℝ)) ⧸ J)] :
    let B := IsRestricted.subring (R := K) (fun _ : Fin n ↦ (1 : ℝ)) ⧸ J
    B ⊗[A] Omega K A →ₗ[B] Omega K B :=
  let B := IsRestricted.subring (R := K) (fun _ : Fin n ↦ (1 : ℝ)) ⧸ J
  have hAff : IsAffinoidAlgebra K B := isAffinoidAlgebra_tate.quotient J
  have : IsNoetherianRing B := hAff.isNoetherianRing
  have : Module.Finite B (Omega K B) := finite_of_isAffinoidAlgebra K hAff
  (liftOfFiniteMaximalPow (B := B) (fun 𝔪 _ k ↦ hAff.finite_quotient_pow 𝔪 k)
    ((d K B).compAlgebraMap A)).liftBaseChange B

private theorem presentationAlpha_tmul_d (n : ℕ)
    (J : Ideal (IsRestricted.subring (R := K) (fun _ : Fin n ↦ (1 : ℝ))))
    [Algebra A (IsRestricted.subring (R := K) (fun _ : Fin n ↦ (1 : ℝ)) ⧸ J)]
    [IsScalarTower K A (IsRestricted.subring (R := K) (fun _ : Fin n ↦ (1 : ℝ)) ⧸ J)]
    (c : IsRestricted.subring (R := K) (fun _ : Fin n ↦ (1 : ℝ)) ⧸ J) (a : A) :
    presentationAlpha K A n J (c ⊗ₜ[A] d K A a) =
      c • d K (IsRestricted.subring (R := K) (fun _ : Fin n ↦ (1 : ℝ)) ⧸ J)
        (algebraMap A _ a) := by
  dsimp only [presentationAlpha]
  rw [LinearMap.liftBaseChange_tmul, liftOfFiniteMaximalPow_d]
  rfl

end PresentationAlpha

private noncomputable def presentationBeta0 (n : ℕ)
    (π : washnitzerAlgebra (Fin n) K →ₐ[K] A)
    (J : Ideal (IsRestricted.subring (R := K) (fun _ : Fin n ↦ (1 : ℝ))))
    [Algebra A (IsRestricted.subring (R := K) (fun _ : Fin n ↦ (1 : ℝ)) ⧸ J)] :
    let T := IsRestricted.subring (R := K) (fun _ : Fin n ↦ (1 : ℝ))
    Omega K T →ₗ[T] (T ⧸ J) ⊗[A] Omega K A :=
  (tateBasis (Fin n) K).constr ℕ fun i ↦
    (1 : IsRestricted.subring (R := K) (fun _ : Fin n ↦ (1 : ℝ)) ⧸ J) ⊗ₜ[A]
      d K A (π (washnitzerAlgebra.X (Fin n) K i))

private theorem presentationBeta0_d (n : ℕ)
    (π : washnitzerAlgebra (Fin n) K →ₐ[K] A)
    (J : Ideal (IsRestricted.subring (R := K) (fun _ : Fin n ↦ (1 : ℝ))))
    [Algebra A (IsRestricted.subring (R := K) (fun _ : Fin n ↦ (1 : ℝ)) ⧸ J)]
    (t : IsRestricted.subring (R := K) (fun _ : Fin n ↦ (1 : ℝ))) :
    presentationBeta0 K A n π J (d K _ t) =
      ∑ i : Fin n, Ideal.Quotient.mk J (restrictedPDeriv i t) •
        ((1 : IsRestricted.subring (R := K) (fun _ : Fin n ↦ (1 : ℝ)) ⧸ J) ⊗ₜ[A]
          d K A (π (washnitzerAlgebra.X (Fin n) K i))) := by
  conv_lhs => rw [← (tateBasis (Fin n) K).sum_repr (d K _ t)]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  dsimp only [presentationBeta0]
  rw [tateBasis_repr_d, LinearMap.map_smul, Module.Basis.constr_basis,
    ← Ideal.Quotient.algebraMap_eq, IsScalarTower.algebraMap_smul]

variable [IsDaggerAlgebra K A]

/-- Universally finite differentials of `completion K A` are finitely generated. -/
instance instFiniteCompletion : Module.Finite (completion K A) (Omega K (completion K A)) :=
  finite_of_isAffinoidAlgebra K isAffinoidAlgebra_completion

private theorem presentationBeta0_d_toTate (n : ℕ)
    (π : washnitzerAlgebra (Fin n) K →ₐ[K] A)
    (J : Ideal (IsRestricted.subring (R := K) (fun _ : Fin n ↦ (1 : ℝ))))
    [Algebra A (IsRestricted.subring (R := K) (fun _ : Fin n ↦ (1 : ℝ)) ⧸ J)]
    (hτ : ∀ w,
      algebraMap A (IsRestricted.subring (R := K) (fun _ : Fin n ↦ (1 : ℝ)) ⧸ J) (π w) =
        Ideal.Quotient.mk J (washnitzerAlgebra.toTate (Fin n) K w))
    (w : washnitzerAlgebra (Fin n) K) :
    presentationBeta0 K A n π J (d K _ (washnitzerAlgebra.toTate (Fin n) K w)) =
      (1 : IsRestricted.subring (R := K) (fun _ : Fin n ↦ (1 : ℝ)) ⧸ J) ⊗ₜ[A]
        d K A (π w) := by
  rw [presentationBeta0_d, ← mapSemilinear_d π w, d_eq_sum, map_sum, tmul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hp : restrictedPDeriv i (washnitzerAlgebra.toTate (Fin n) K w) =
      washnitzerAlgebra.toTate (Fin n) K (washnitzerAlgebra.pderiv (Fin n) K i w) := by
    rw [← restrictedHasseDeriv_single_one, ← washnitzerAlgebra.toTate_hasseDeriv,
      washnitzerAlgebra.hasseDeriv_single_one]
  have halg :
      algebraMap A (IsRestricted.subring (R := K) (fun _ : Fin n ↦ (1 : ℝ)) ⧸ J)
        (π (washnitzerAlgebra.pderiv (Fin n) K i w)) =
      π (washnitzerAlgebra.pderiv (Fin n) K i w) •
        (1 : IsRestricted.subring (R := K) (fun _ : Fin n ↦ (1 : ℝ)) ⧸ J) :=
    Algebra.algebraMap_eq_smul_one _
  rw [mapSemilinear_smul, mapSemilinear_d, hp, ← hτ, smul_tmul', smul_eq_mul, mul_one, halg,
    smul_tmul]

private noncomputable def presentationBeta (n : ℕ)
    (π : washnitzerAlgebra (Fin n) K →ₐ[K] A)
    (J : Ideal (IsRestricted.subring (R := K) (fun _ : Fin n ↦ (1 : ℝ))))
    (hJ : Ideal.span (washnitzerAlgebra.toTate (Fin n) K '' (RingHom.ker π : Set _)) = J)
    [Algebra A (IsRestricted.subring (R := K) (fun _ : Fin n ↦ (1 : ℝ)) ⧸ J)]
    (hτ : ∀ w,
      algebraMap A (IsRestricted.subring (R := K) (fun _ : Fin n ↦ (1 : ℝ)) ⧸ J) (π w) =
        Ideal.Quotient.mk J (washnitzerAlgebra.toTate (Fin n) K w)) :
    let B := IsRestricted.subring (R := K) (fun _ : Fin n ↦ (1 : ℝ)) ⧸ J
    Omega K B →ₗ[B] B ⊗[A] Omega K A :=
  let T := IsRestricted.subring (R := K) (fun _ : Fin n ↦ (1 : ℝ))
  let B := T ⧸ J
  let β₁ : B ⊗[T] Omega K T →ₗ[B] B ⊗[A] Omega K A :=
    (presentationBeta0 K A n π J).liftBaseChange B
  have hrel : quotientRelations K T J ≤ LinearMap.ker β₁ := by
    rw [quotientRelations_eq_span K T J _ hJ, Submodule.span_le]
    rintro _ ⟨_, ⟨w, hw, rfl⟩, rfl⟩
    have hπw : π w = 0 := hw
    change (presentationBeta0 K A n π J).liftBaseChange B ((1 : B) ⊗ₜ[T] d K T _) = 0
    rw [LinearMap.liftBaseChange_tmul, one_smul, presentationBeta0_d_toTate K A n π J hτ,
      hπw, map_zero, tmul_zero]
  ((quotientRelations K T J).liftQ β₁ hrel).comp (quotientEquiv K T J).symm.toLinearMap

private theorem presentationBeta_d_mk (n : ℕ)
    (π : washnitzerAlgebra (Fin n) K →ₐ[K] A)
    (J : Ideal (IsRestricted.subring (R := K) (fun _ : Fin n ↦ (1 : ℝ))))
    (hJ : Ideal.span (washnitzerAlgebra.toTate (Fin n) K '' (RingHom.ker π : Set _)) = J)
    [Algebra A (IsRestricted.subring (R := K) (fun _ : Fin n ↦ (1 : ℝ)) ⧸ J)]
    (hτ : ∀ w,
      algebraMap A (IsRestricted.subring (R := K) (fun _ : Fin n ↦ (1 : ℝ)) ⧸ J) (π w) =
        Ideal.Quotient.mk J (washnitzerAlgebra.toTate (Fin n) K w))
    (t : IsRestricted.subring (R := K) (fun _ : Fin n ↦ (1 : ℝ))) :
    presentationBeta K A n π J hJ hτ (d K _ (Ideal.Quotient.mk J t)) =
      presentationBeta0 K A n π J (d K _ t) := by
  dsimp only [presentationBeta]
  rw [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, quotientEquiv_symm_d_mk,
    Submodule.liftQ_apply, LinearMap.liftBaseChange_tmul, one_smul]

private noncomputable def presentationCompletionEquivWithSpec (n : ℕ)
    (π : washnitzerAlgebra (Fin n) K →ₐ[K] A) (hπ : Function.Surjective π)
    (J : Ideal (IsRestricted.subring (R := K) (fun _ : Fin n ↦ (1 : ℝ))))
    (hJ : Ideal.span (washnitzerAlgebra.toTate (Fin n) K '' (RingHom.ker π : Set _)) = J)
    (τ : A →ₐ[K] IsRestricted.subring (R := K) (fun _ : Fin n ↦ (1 : ℝ)) ⧸ J)
    (hτ : ∀ w, τ (π w) = Ideal.Quotient.mk J (washnitzerAlgebra.toTate (Fin n) K w)) :
    let B := IsRestricted.subring (R := K) (fun _ : Fin n ↦ (1 : ℝ)) ⧸ J
    let _ : Algebra A B := τ.toRingHom.toAlgebra
    { e : B ⊗[A] Omega K A ≃ₗ[B] Omega K B //
      ∀ (c : B) (a : A), e (c ⊗ₜ[A] d K A a) = c • d K B (τ a) } :=
  let B := IsRestricted.subring (R := K) (fun _ : Fin n ↦ (1 : ℝ)) ⧸ J
  let _ : Algebra A B := τ.toRingHom.toAlgebra
  by
    let T := IsRestricted.subring (R := K) (fun _ : Fin n ↦ (1 : ℝ))
    have : IsScalarTower K A B := IsScalarTower.of_algebraMap_eq fun c ↦ (τ.commutes c).symm
    let α := presentationAlpha K A n J
    let β := presentationBeta K A n π J hJ hτ
    have hβα : β.comp α = LinearMap.id := hom_ext_baseChange fun a ↦ by
      obtain ⟨w, rfl⟩ := hπ a
      rw [LinearMap.comp_apply, LinearMap.id_apply, presentationAlpha_tmul_d, one_smul,
        show algebraMap A B (π w) = τ (π w) from rfl, hτ, presentationBeta_d_mk,
        presentationBeta0_d_toTate K A n π J hτ]
    have hαβ : α.comp β = LinearMap.id := hom_ext fun b ↦ by
      obtain ⟨t, rfl⟩ := Ideal.Quotient.mk_surjective b
      have ht : d K B (Ideal.Quotient.mk J t) = quotientMap K T J ((1 : B) ⊗ₜ[T] d K T t) := by
        rw [quotientMap_tmul_d, one_smul]
      rw [LinearMap.comp_apply, LinearMap.id_apply, presentationBeta_d_mk, presentationBeta0_d,
        map_sum, ht, d_tate_eq_sum, tmul_sum, map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hX : tateBasis (Fin n) K i =
          d K T (washnitzerAlgebra.toTate (Fin n) K (washnitzerAlgebra.X (Fin n) K i)) := by
        rw [tateBasis_apply, washnitzerAlgebra.toTate_X]
      rw [LinearMap.map_smul, presentationAlpha_tmul_d, one_smul,
        show algebraMap A B _ = τ _ from rfl, hτ, hX, ← smul_tmul,
        ← Algebra.algebraMap_eq_smul_one, Ideal.Quotient.algebraMap_eq, quotientMap_tmul_d]
    exact ⟨LinearEquiv.ofLinearMap α β hαβ hβα,
      fun c a ↦ presentationAlpha_tmul_d K A n J c a⟩

/-- **Faithfully flat completion comparison**: `completion K A ⊗[A] Omega K A` is isomorphic over
`completion K A` to `Omega K (completion K A)`, sending `c ⊗ₜ[A] d K A a` to
`c • d K (completion K A) (toCompletion K A a)`. -/
noncomputable def completionTensorEquiv :
    let _ : Algebra A (completion K A) := (toCompletion K A).toRingHom.toAlgebra
    completion K A ⊗[A] Omega K A ≃ₗ[completion K A] Omega K (completion K A) :=
  let _ : Algebra A (completion K A) := (toCompletion K A).toRingHom.toAlgebra
  (presentationCompletionEquivWithSpec K A (presentationDim K A) (presentation K A)
    (presentation_surjective K A)
    ((RingHom.ker (presentation K A)).map (washnitzerAlgebra.toTate (Fin (presentationDim K A)) K))
    rfl (toCompletion K A) fun w ↦ toCompletion_presentation w).1

/-- Action of `completionTensorEquiv K A` on pure tensors `c ⊗ₜ[A] d K A a`. -/
@[simp]
theorem completionTensorEquiv_tmul_d (c : completion K A) (a : A) :
    let _ : Algebra A (completion K A) := (toCompletion K A).toRingHom.toAlgebra
    completionTensorEquiv K A (c ⊗ₜ[A] d K A a) =
      c • d K (completion K A) (toCompletion K A a) :=
  let _ : Algebra A (completion K A) := (toCompletion K A).toRingHom.toAlgebra
  (presentationCompletionEquivWithSpec K A (presentationDim K A) (presentation K A)
    (presentation_surjective K A)
    ((RingHom.ker (presentation K A)).map (washnitzerAlgebra.toTate (Fin (presentationDim K A)) K))
    rfl (toCompletion K A) fun w ↦ toCompletion_presentation w).2 c a

/-- Action of `(completionTensorEquiv K A).symm` on `d K (completion K A) (toCompletion K A a)`. -/
@[simp]
theorem completionTensorEquiv_symm_d_toCompletion (a : A) :
    let _ : Algebra A (completion K A) := (toCompletion K A).toRingHom.toAlgebra
    (completionTensorEquiv K A).symm (d K (completion K A) (toCompletion K A a)) =
      (1 : completion K A) ⊗ₜ[A] d K A a :=
  let _ : Algebra A (completion K A) := (toCompletion K A).toRingHom.toAlgebra
  (completionTensorEquiv K A).injective (by simp)

/-- **Faithfully flat descent of flatness**: `Omega K A` is flat over `A` iff
`Omega K (completion K A)` is flat over `completion K A`. -/
theorem flat_iff_flat_completion :
    Module.Flat A (Omega K A) ↔ Module.Flat (completion K A) (Omega K (completion K A)) := by
  let _ : Algebra A (completion K A) := (toCompletion K A).toRingHom.toAlgebra
  have : Module.FaithfullyFlat A (completion K A) := faithfullyFlat_toCompletion (K := K) (A := A)
  let e := completionTensorEquiv K A
  rw [← Module.Flat.iff_flat_tensorProduct (R := A) (M := Omega K A) (completion K A)]
  exact ⟨fun _ ↦ Module.Flat.of_linearEquiv e.symm, fun _ ↦ Module.Flat.of_linearEquiv e⟩

/-- **Faithfully flat descent of projectivity**: `Omega K A` is projective over `A` iff
`Omega K (completion K A)` is projective over `completion K A`. -/
theorem projective_iff_projective_completion :
    Module.Projective A (Omega K A) ↔
      Module.Projective (completion K A) (Omega K (completion K A)) := by
  let _ : Algebra A (completion K A) := (toCompletion K A).toRingHom.toAlgebra
  have : Module.FaithfullyFlat A (completion K A) := faithfullyFlat_toCompletion (K := K) (A := A)
  have : IsNoetherianRing A := IsDaggerAlgebra.isNoetherianRing (K := K)
  have : Module.FinitePresentation A (Omega K A) :=
    Module.finitePresentation_of_finite A (Omega K A)
  let e := completionTensorEquiv K A
  rw [← Module.Projective.iff_projective_tensorProduct (R := A) (M := Omega K A) (completion K A)]
  exact ⟨fun _ ↦ Module.Projective.of_equiv e, fun _ ↦ Module.Projective.of_equiv e.symm⟩

/-- **Faithfully flat descent of triviality**: `Omega K A` is a subsingleton iff
`Omega K (completion K A)` is a subsingleton. -/
theorem subsingleton_iff_subsingleton_completion :
    Subsingleton (Omega K A) ↔ Subsingleton (Omega K (completion K A)) := by
  let _ : Algebra A (completion K A) := (toCompletion K A).toRingHom.toAlgebra
  have : Module.FaithfullyFlat A (completion K A) := faithfullyFlat_toCompletion (K := K) (A := A)
  let e := completionTensorEquiv K A
  exact (Module.FaithfullyFlat.subsingleton_tensorProduct_iff_right A
    (completion K A)).symm.trans e.toEquiv.subsingleton_congr

end CompletionComparison

end TateAndCompletion

/-! ### Characteristic-free non-injectivity and formal-étale bijectivity witnesses -/

section WitnessesAlgebraic

open _root_.MvPowerSeries

variable (K : Type*) [NormedField K] [IsUltrametricDist K]

local notation "W₁" => washnitzerAlgebra (Fin 1) K

private theorem X_pow_notMem_span_X_pow {k m : ℕ} (hkm : k < m) :
    washnitzerAlgebra.X (Fin 1) K 0 ^ k ∉ Ideal.span {washnitzerAlgebra.X (Fin 1) K 0 ^ m} := by
  intro hmem
  obtain ⟨g, hg⟩ := Ideal.mem_span_singleton.mp hmem
  have hcoeff := congrArg (fun f : W₁ ↦
    MvPowerSeries.coeff (Finsupp.single (0 : Fin 1) k) (f : MvPowerSeries (Fin 1) K)) hg
  simp only [Subalgebra.coe_mul, Subalgebra.coe_pow, washnitzerAlgebra.coe_X] at hcoeff
  rw [MvPowerSeries.X_pow_eq, MvPowerSeries.X_pow_eq, MvPowerSeries.coeff_monomial_same,
    MvPowerSeries.coeff_monomial_mul] at hcoeff
  have hnotle : ¬ Finsupp.single (0 : Fin 1) m ≤ Finsupp.single (0 : Fin 1) k := fun hle ↦ by
    have hmk : m ≤ k := by simpa using hle 0
    omega
  simp only [hnotle, ↓reduceIte] at hcoeff
  exact one_ne_zero hcoeff

/-- The cotangent class of `X₀ ^ 3` in `(Ideal.span {X₀ ^ 2}).Cotangent` is nonzero. -/
theorem toCotangent_pow_three_X_ne_zero :
    (Ideal.span {washnitzerAlgebra.X (Fin 1) K 0 ^ 2}).toCotangent
      ⟨washnitzerAlgebra.X (Fin 1) K 0 ^ 3,
        Ideal.mem_span_singleton.mpr ⟨washnitzerAlgebra.X (Fin 1) K 0, by ring⟩⟩ ≠ 0 := by
  rw [ne_eq, Ideal.toCotangent_eq_zero, Ideal.span_singleton_pow, ← pow_mul]
  exact X_pow_notMem_span_X_pow K (by decide)

/-- `(Ideal.span {X₀ ^ 2}).Cotangent` in `K⟨X⟩†` is nontrivial. -/
instance instNontrivialCotangentSpanXSq :
    Nontrivial (Ideal.span {washnitzerAlgebra.X (Fin 1) K 0 ^ 2}).Cotangent :=
  ⟨⟨_, 0, toCotangent_pow_three_X_ne_zero K⟩⟩

/-- `kerCotangentToTensor` kills `[X₀ ^ 3]` in `(Ideal.span {X₀ ^ 2}).Cotangent` in all
characteristics. -/
theorem kerCotangentToTensor_toCotangent_pow_three_X_eq_zero :
    kerCotangentToTensor K W₁ (Ideal.span {washnitzerAlgebra.X (Fin 1) K 0 ^ 2})
      ((Ideal.span {washnitzerAlgebra.X (Fin 1) K 0 ^ 2}).toCotangent
        ⟨washnitzerAlgebra.X (Fin 1) K 0 ^ 3,
          Ideal.mem_span_singleton.mpr ⟨washnitzerAlgebra.X (Fin 1) K 0, by ring⟩⟩) = 0 := by
  set x : W₁ := washnitzerAlgebra.X (Fin 1) K 0
  set I : Ideal W₁ := Ideal.span {x ^ 2}
  rw [kerCotangentToTensor_toCotangent]
  have h2 : d K W₁ (x ^ 2) = (2 * x) • d K W₁ x := by
    rw [sq, (d K W₁).leibniz, ← add_smul, two_mul]
  have hd : d K W₁ (x ^ 3) = (3 * x ^ 2) • d K W₁ x := by
    rw [pow_succ', (d K W₁).leibniz, h2, ← mul_smul, ← add_smul]; congr 1; ring
  have h3mem : 3 * x ^ 2 ∈ I := Ideal.mem_span_singleton.mpr ⟨3, by ring⟩
  have h0 : (3 * x ^ 2) • (1 : W₁ ⧸ I) = 0 := by
    rw [← Algebra.algebraMap_eq_smul_one, Ideal.Quotient.algebraMap_eq,
      Ideal.Quotient.eq_zero_iff_mem.mpr h3mem]
  change (1 : W₁ ⧸ I) ⊗ₜ[W₁] d K W₁ (x ^ 3) = 0
  rw [hd, ← smul_tmul, h0, zero_tmul]

/-- **Characteristic-free non-injectivity witness**: `kerCotangentToTensor` is not injective at
`Ideal.span {X₀ ^ 2}` in `K⟨X⟩†`. -/
theorem not_injective_kerCotangentToTensor_span_X_sq :
    ¬ Function.Injective
      (kerCotangentToTensor K W₁ (Ideal.span {washnitzerAlgebra.X (Fin 1) K 0 ^ 2})) := by
  intro hinj
  refine toCotangent_pow_three_X_ne_zero K (hinj ?_)
  rw [kerCotangentToTensor_toCotangent_pow_three_X_eq_zero, map_zero]

/-- `(Ideal.span {X₀}).Cotangent` in `K⟨X⟩†` is nontrivial. -/
instance instNontrivialCotangentSpanX :
    Nontrivial (Ideal.span {washnitzerAlgebra.X (Fin 1) K 0}).Cotangent := by
  refine ⟨⟨(Ideal.span {washnitzerAlgebra.X (Fin 1) K 0}).toCotangent
    ⟨washnitzerAlgebra.X (Fin 1) K 0, Ideal.subset_span rfl⟩, 0, ?_⟩⟩
  rw [ne_eq, Ideal.toCotangent_eq_zero, Ideal.span_singleton_pow]
  simpa using X_pow_notMem_span_X_pow K (k := 1) (m := 2) (by decide)

private noncomputable def evalZeroWashnitzerFinOne : W₁ →ₐ[K] K :=
  { (MvPowerSeries.constantCoeff (σ := Fin 1) (R := K)).comp
      (washnitzerAlgebra (Fin 1) K).val.toRingHom with
    commutes' := fun c ↦ by simp [MvPowerSeries.algebraMap_apply] }

private theorem span_X_le_ker_evalZeroWashnitzerFinOne :
    Ideal.span {washnitzerAlgebra.X (Fin 1) K 0} ≤ RingHom.ker (evalZeroWashnitzerFinOne K) := by
  rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, RingHom.mem_ker]
  change MvPowerSeries.constantCoeff ((washnitzerAlgebra.X (Fin 1) K 0 : W₁) :
    MvPowerSeries (Fin 1) K) = 0
  rw [washnitzerAlgebra.coe_X, MvPowerSeries.constantCoeff_X]

private theorem sub_algebraMap_evalZero_mem_span_X (f : W₁) :
    f - algebraMap K W₁ (evalZeroWashnitzerFinOne K f) ∈
      Ideal.span {washnitzerAlgebra.X (Fin 1) K 0} := by
  set h : W₁ := f - algebraMap K W₁ (evalZeroWashnitzerFinOne K f)
  have hh0 : MvPowerSeries.constantCoeff (h : MvPowerSeries (Fin 1) K) = 0 := by
    change evalZeroWashnitzerFinOne K f - evalZeroWashnitzerFinOne K (algebraMap K W₁ _) = 0
    rw [(evalZeroWashnitzerFinOne K).commutes, Algebra.algebraMap_self, RingHom.id_apply, sub_self]
  let g₀ : MvPowerSeries (Fin 1) K := fun ν ↦
    MvPowerSeries.coeff (ν + Finsupp.single (0 : Fin 1) 1) (h : MvPowerSeries (Fin 1) K)
  have hg₀_mem : g₀ ∈ washnitzerAlgebra (Fin 1) K := by
    obtain ⟨ρ, hρ, C, hC⟩ := mem_washnitzerAlgebra_iff_norm_coeff_le.mp h.2
    refine mem_washnitzerAlgebra_iff_norm_coeff_le.mpr ⟨ρ, hρ, C * ρ⁻¹, fun ν ↦ ?_⟩
    have hdeg : (ν + Finsupp.single (0 : Fin 1) 1).degree = ν.degree + 1 := by simp [map_add]
    calc ‖MvPowerSeries.coeff ν g₀‖
        ≤ C * (ρ ^ (ν + Finsupp.single (0 : Fin 1) 1).degree)⁻¹ := hC _
      _ = C * ρ⁻¹ * (ρ ^ ν.degree)⁻¹ := by rw [hdeg, pow_succ, mul_inv]; ring
  have hmul : (h : MvPowerSeries (Fin 1) K) = MvPowerSeries.X 0 * g₀ := by
    ext μ
    have hμ0 : μ = Finsupp.single (0 : Fin 1) (μ 0) :=
      Finsupp.ext fun i ↦ by rw [Fin.eq_zero i]; simp
    rcases Nat.eq_zero_or_pos (μ 0) with hm0 | hmpos
    · have h00 : μ = 0 := by rw [hμ0, hm0, Finsupp.single_zero]
      rw [h00, MvPowerSeries.coeff_zero_eq_constantCoeff_apply, hh0,
        MvPowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul,
        MvPowerSeries.constantCoeff_X, zero_mul]
    · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hmpos.ne'
      have hμ_succ : μ = Finsupp.single (0 : Fin 1) k + Finsupp.single (0 : Fin 1) 1 := by
        rw [hμ0, hk, Nat.succ_eq_add_one, Finsupp.single_add]
      have hX1 : (MvPowerSeries.X 0 : MvPowerSeries (Fin 1) K) =
          MvPowerSeries.monomial (Finsupp.single (0 : Fin 1) 1) (1 : K) := by
        simpa using MvPowerSeries.X_pow_eq (R := K) (0 : Fin 1) 1
      rw [hμ_succ, mul_comm, hX1, MvPowerSeries.coeff_add_mul_monomial, mul_one]; rfl
  exact Ideal.mem_span_singleton.mpr ⟨⟨g₀, hg₀_mem⟩,
    Subtype.ext (by simpa only [Subalgebra.coe_mul, washnitzerAlgebra.coe_X] using hmul)⟩

/-- Evaluation at zero identifies `K⟨X⟩† ⧸ Ideal.span {X₀}` with `K` as a `K`-algebra. -/
noncomputable def washnitzerFinOneQuotSpanXAlgEquiv :
    (W₁ ⧸ Ideal.span {washnitzerAlgebra.X (Fin 1) K 0}) ≃ₐ[K] K :=
  AlgEquiv.ofAlgHom
    (Ideal.Quotient.liftₐ (Ideal.span {washnitzerAlgebra.X (Fin 1) K 0})
      (evalZeroWashnitzerFinOne K) fun _ hx ↦ span_X_le_ker_evalZeroWashnitzerFinOne K hx)
    (Algebra.ofId K (W₁ ⧸ Ideal.span {washnitzerAlgebra.X (Fin 1) K 0}))
    (AlgHom.ext fun c ↦ (evalZeroWashnitzerFinOne K).commutes c)
    (Ideal.Quotient.algHom_ext _ <| AlgHom.ext fun f ↦
      (Ideal.Quotient.eq.mpr (sub_algebraMap_evalZero_mem_span_X K f)).symm)

/-- `washnitzerFinOneQuotSpanXAlgEquiv K` evaluates a quotient class at its constant term. -/
@[simp]
theorem washnitzerFinOneQuotSpanXAlgEquiv_mk (f : W₁) :
    washnitzerFinOneQuotSpanXAlgEquiv K (Ideal.Quotient.mk _ f) =
      MvPowerSeries.constantCoeff (f : MvPowerSeries (Fin 1) K) :=
  (rfl)

/-- The inverse of `washnitzerFinOneQuotSpanXAlgEquiv K` is the `K`-algebra structure map. -/
@[simp]
theorem washnitzerFinOneQuotSpanXAlgEquiv_symm_apply (c : K) :
    (washnitzerFinOneQuotSpanXAlgEquiv K).symm c = algebraMap K _ c :=
  (rfl)

end WitnessesAlgebraic

section WitnessesComplete

variable (K : Type*) [NormedField K] [IsUltrametricDist K] [CompleteSpace K]

local notation "W₁" => washnitzerAlgebra (Fin 1) K

/-- **Positive bijectivity witness**: at `J = Ideal.span {X₀}` in `K⟨X⟩†`,
`kerCotangentToTensor` is bijective on the nontrivial cotangent module `J.Cotangent`. -/
theorem bijective_kerCotangentToTensor_span_X :
    Function.Bijective
      (kerCotangentToTensor K W₁ (Ideal.span {washnitzerAlgebra.X (Fin 1) K 0})) := by
  have : Algebra.FormallyEtale K (W₁ ⧸ Ideal.span {washnitzerAlgebra.X (Fin 1) K 0}) :=
    Algebra.FormallyEtale.of_equiv (washnitzerFinOneQuotSpanXAlgEquiv K).symm
  exact kerCotangentToTensor_bijective_of_formallyEtale K W₁ _

/-- At `J = Ideal.span {X₀}` in `K⟨X⟩†`, `kerCotangentToTensor` is injective on
`J.Cotangent`. -/
theorem injective_kerCotangentToTensor_span_X :
    Function.Injective
      (kerCotangentToTensor K W₁ (Ideal.span {washnitzerAlgebra.X (Fin 1) K 0})) :=
  (bijective_kerCotangentToTensor_span_X K).injective

end WitnessesComplete

end TauCeti.Dagger.Omega
