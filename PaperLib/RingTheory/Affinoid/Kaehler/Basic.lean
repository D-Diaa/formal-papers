module

public import PaperLib.RingTheory.Dagger.OmegaSequence.Completion
public import PaperLib.RingTheory.Huber.KaehlerSequence
public import TauCeti.RingTheory.Affinoid.FiniteQuotient

import PaperLib.RingTheory.Dagger.OmegaSequence.Functoriality
import TauCeti.RingTheory.Affinoid.QuotientNorm
import TauCeti.RingTheory.Derivation.Ideal
import TauCeti.RingTheory.Ideal.KrullIntersection
import TauCeti.RingTheory.MvPowerSeries.TateAlgebra.MaximalIdeal
import TauCeti.Topology.Algebra.Module.ModuleTopology

/-!
# Universally Finite Differentials and Automatic Continuity of Derivations on Affinoid Algebras

For an affinoid `K`-algebra `A` over a complete nontrivially normed ultrametric field `K`, this
module proves coordinate determination of `K`-derivations on Tate algebras into finite modules,
automatic continuity of all algebraic `K`-derivations from completely normed affinoid `K`-algebras
into finite `A`-modules carrying `IsModuleTopology A M`, coordinate expansion and `finrank` of
`TauCeti.Dagger.Omega K K⟨X_σ⟩`, Jacobian quotient presentations of `Omega K (T ⧸ I)`, and Kiehl's
finiteness theorem `Module.Finite A (Omega K A)` together with the universal representation
`(Omega K A →ₗ[A] M) ≃ₗ[A] Derivation K A M` on finite modules.

## Main declarations

* `Huber.IsAdicHom.of_normedAlgebra`: the structure map `K →+* A` of an ultrametric seminormed
  `K`-algebra over a nontrivially normed ultrametric field `K` is adic (scoped instance).
* `MvPowerSeries.IsRestricted.derivation_ext`,
  `MvPowerSeries.IsRestricted.derivation_apply_eq_sum`: `K`-derivations of `K⟨X_σ⟩` into a finite
  module are determined by the variables and expand via `restrictedPDeriv`.
* `IsAffinoidAlgebra.continuous_derivation`, `IsAffinoidAlgebra.continuousDerivation_eq_top`,
  `IsAffinoidAlgebra.continuousDerivationLinearEquiv`: automatic continuity of algebraic
  `K`-derivations `A → M` into finite `A`-modules with `IsModuleTopology A M`.
* `Dagger.Omega.derivationLinearEquiv`, `Dagger.Omega.tate_d_eq_sum`, `Dagger.Omega.finrank_tate`,
  `Dagger.Omega.tateQuotientSpanEquiv`, `Dagger.Omega.tateJacobianEquiv`: universal derivation
  equivalence on Noetherian modules, coordinate expansion and rank on Tate algebras, and Jacobian
  presentations.
* `IsAffinoidAlgebra.finite_omega`, `IsAffinoidAlgebra.derivationLinearEquivOmega`: Kiehl's
  finiteness of `Omega K A` and representation of `Der_K(A, M)` on finite `A`-modules.
* `Dagger.Omega.subsingleton_self`, `Dagger.Omega.d_X_ne_zero`: boundary and `[Nontrivial]`
  witnesses.
-/

public section

open TensorProduct

/-! ### Adic structure map of an ultrametric normed algebra -/

namespace Huber.IsAdicHom

open TauCeti.Huber (IsAdicHom IsTateRing)

/-- The structure homomorphism `K →+* A` of an ultrametric seminormed algebra over a nontrivially
normed ultrametric field is adic. -/
scoped instance of_normedAlgebra {K A : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]
    [SeminormedCommRing A] [NormedAlgebra K A] [IsUltrametricDist A] :
    IsAdicHom (algebraMap K A) := by
  have := IsTateRing.of_normedAlgebra K A
  exact TauCeti.Huber.IsAdicHom.of_isTateRing (continuous_algebraMap K A)

end Huber.IsAdicHom

/-! ### Polynomial determination and automatic continuity of derivations -/

namespace MvPowerSeries.IsRestricted

open _root_.MvPowerSeries TauCeti TauCeti.MvPowerSeries

section DerivationExt

variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]

local notation "Tate " σ:max => _root_.MvPowerSeries.IsRestricted.subring (R := K) (fun _ : σ ↦ 1)

/-- Two `K`-derivations of a finite-variable Tate algebra `K⟨X_σ⟩` into a finitely generated
`K⟨X_σ⟩`-module are equal as soon as they agree on every coordinate variable `Xᵢ`. -/
theorem derivation_ext {σ : Type*} [Finite σ] {M : Type*} [AddCommGroup M]
    [Module (Tate σ) M] [Module K M] [Module.Finite (Tate σ) M]
    {D₁ D₂ : Derivation K (Tate σ) M}
    (h : ∀ i : σ, D₁ ⟨X i, isRestricted_X _ i⟩ = D₂ ⟨X i, isRestricted_X _ i⟩) :
    D₁ = D₂ := by
  have hT : TauCeti.IsAffinoidAlgebra K (Tate σ) := isAffinoidAlgebra_tate
  have : IsNoetherianRing (Tate σ) := hT.isNoetherianRing
  rw [← sub_eq_zero]
  set D := D₁ - D₂
  have hX (i : σ) : D ⟨X i, isRestricted_X _ i⟩ = 0 := by simp [D, h]
  have hX_mono (i : σ) :
      (⟨X i, isRestricted_monomial (fun _ : σ ↦ (1 : ℝ)) (Finsupp.single i 1) (1 : K)⟩ : Tate σ) =
        ⟨X i, isRestricted_X _ i⟩ := Subtype.ext rfl
  have hpoly (p : MvPolynomial σ K) : D (polynomialToRestricted (fun _ : σ ↦ 1) p) = 0 := by
    induction p using MvPolynomial.induction_on with
    | C a => simp [← MvPolynomial.algebraMap_eq]
    | add p q hp hq => simp [hp, hq]
    | mul_X p i hp => simp [Derivation.leibniz, hX_mono, hp, hX]
  ext g
  have hmem (m : Ideal (Tate σ)) (hm : m.IsMaximal) (n : ℕ) :
      D g ∈ m ^ n • (⊤ : Submodule (Tate σ) M) := by
    let _ := hm
    have : Module.Finite K (Tate σ ⧸ m ^ (n + 1)) := hT.finite_quotient_pow m (n + 1)
    obtain ⟨p, hp⟩ :=
      Ideal.quotientMkₐ_comp_polynomialToRestricted_surjective (m ^ (n + 1))
        (Ideal.Quotient.mk _ g)
    have hgp : g - polynomialToRestricted (fun _ : σ ↦ 1) p ∈ m ^ (n + 1) :=
      Ideal.Quotient.eq.mp (by
        simpa only [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk] using hp.symm)
    simpa [hpoly] using D.apply_mem_pow_smul_top_of_mem_pow_succ hgp
  have hg : D g ∈ (⨅ (m : Ideal (Tate σ)) (_ : m.IsMaximal) (n : ℕ) (_ : 0 < n),
      m ^ n • ⊤ : Submodule (Tate σ) M) := by
    simp only [Submodule.mem_iInf]
    exact fun m hm n _ ↦ hmem m hm n
  rw [Ideal.iInf_isMaximal_pow_smul_eq_bot, Submodule.mem_bot] at hg
  simpa using hg

/-- Every `K`-derivation `D : K⟨X_σ⟩ → M` into a finitely generated `K⟨X_σ⟩`-module expands in
coordinates as `D f = ∑ i, ∂ᵢf • D(Xᵢ)`. -/
theorem derivation_apply_eq_sum {σ : Type*} [Fintype σ] {M : Type*} [AddCommGroup M]
    [Module (Tate σ) M] [Module K M] [IsScalarTower K (Tate σ) M] [Module.Finite (Tate σ) M]
    (D : Derivation K (Tate σ) M) (f : Tate σ) :
    D f = ∑ i : σ, restrictedPDeriv i f • D ⟨X i, isRestricted_X _ i⟩ := by
  classical
  let pderivPi : Derivation K (Tate σ) (σ → Tate σ) :=
    { toLinearMap := LinearMap.pi fun i : σ ↦ (restrictedPDeriv i).toLinearMap
      map_one_eq_zero' := funext fun i ↦ (restrictedPDeriv i).map_one_eq_zero
      leibniz' := fun a b ↦ funext fun i ↦ (restrictedPDeriv i).leibniz a b }
  let v : (σ → Tate σ) →ₗ[Tate σ] M :=
    Fintype.linearCombination (Tate σ) fun i : σ ↦ D ⟨X i, isRestricted_X _ i⟩
  have hD : D = v.compDer pderivPi := derivation_ext fun j ↦ by
    have hX_mono :
        (⟨X j, isRestricted_X (fun _ : σ ↦ (1 : ℝ)) j⟩ : Tate σ) =
          ⟨X j, isRestricted_monomial (fun _ : σ ↦ (1 : ℝ)) (Finsupp.single j 1) (1 : K)⟩ :=
      Subtype.ext rfl
    change D ⟨X j, isRestricted_X _ j⟩ =
      ∑ i : σ, restrictedPDeriv i ⟨X j, isRestricted_X _ j⟩ • D ⟨X i, isRestricted_X _ i⟩
    rw [Finset.sum_eq_single j]
    · rw [hX_mono, restrictedPDeriv_X_self, one_smul]
    · intro i _ hij
      rw [hX_mono, restrictedPDeriv_X_of_ne hij.symm, zero_smul]
    · exact fun hj ↦ absurd (Finset.mem_univ j) hj
  exact DFunLike.congr_fun hD f

end DerivationExt

end MvPowerSeries.IsRestricted

namespace IsAffinoidAlgebra

open _root_.MvPowerSeries TauCeti TauCeti.MvPowerSeries

section ContinuousDerivation

variable {K A : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  [NormedCommRing A] [NormedAlgebra K A] [IsUltrametricDist A] [CompleteSpace A]

/-- Every algebraic `K`-derivation `D : A → M` from a completely normed affinoid `K`-algebra into a
finitely generated `A`-module carrying its canonical `A`-module topology is automatically
continuous. -/
theorem continuous_derivation (hA : TauCeti.IsAffinoidAlgebra K A) {M : Type*} [AddCommGroup M]
    [Module K M] [Module A M] [IsScalarTower K A M] [Module.Finite A M]
    [TopologicalSpace M] [IsModuleTopology A M] (D : Derivation K A M) :
    Continuous D := by
  obtain ⟨n, π, hπ⟩ := (isAffinoidAlgebra_iff K A).mp hA
  let T := IsRestricted.subring (R := K) (fun _ : Fin n ↦ 1)
  have : IsNoetherianRing T := isAffinoidAlgebra_tate.isNoetherianRing
  rw [(hA.isOpenQuotientMap π hπ).isQuotientMap.continuous_iff]
  have hformula : ∀ f : T,
      D (π f) = ∑ i : Fin n, π (restrictedPDeriv i f) • D (π ⟨X i, isRestricted_X _ i⟩) := by
    let _ : Algebra T A := π.toRingHom.toAlgebra
    let _ : Module T M := Module.compHom M π.toRingHom
    have _ : IsScalarTower K T A := IsScalarTower.of_algebraMap_eq fun r ↦ (π.commutes r).symm
    have _ : IsScalarTower T A M := IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
    have _ : IsScalarTower K T M := IsScalarTower.of_algebraMap_smul fun r m ↦ by
      change π (algebraMap K T r) • m = r • m
      rw [π.commutes, algebraMap_smul]
    have _ : Module.Finite T A := RingHom.finite_algebraMap.mp (.of_surjective _ hπ)
    have _ : Module.Finite T M := Module.Finite.trans A M
    exact fun f ↦ _root_.MvPowerSeries.IsRestricted.derivation_apply_eq_sum (D.compAlgebraMap T) f
  rw [(funext hformula : (D ∘ π : T → M) = _)]
  have _ : ContinuousAdd M := IsModuleTopology.toContinuousAdd A M
  refine continuous_finsetSum _ fun i _ ↦ ?_
  exact (IsModuleTopology.continuous_of_linearMap
    (LinearMap.toSpanSingleton A M (D (π ⟨X i, isRestricted_X _ i⟩)))).comp
    ((hA.continuous_algHom π).comp (continuous_restrictedPDeriv i))

/-- For a completely normed affinoid `K`-algebra `A` and a finite `A`-module `M` equipped with its
`A`-module topology, `ContinuousDerivation K A M = ⊤`. -/
theorem continuousDerivation_eq_top (hA : TauCeti.IsAffinoidAlgebra K A) (M : Type*)
    [AddCommGroup M] [Module K M] [Module A M] [IsScalarTower K A M] [Module.Finite A M]
    [TopologicalSpace M] [IsModuleTopology A M] [ContinuousAdd M] :
    TauCeti.Huber.ContinuousDerivation K A M = ⊤ :=
  eq_top_iff.mpr fun δ _ ↦
    TauCeti.Huber.ContinuousDerivation.mem_iff.mpr (continuous_derivation hA δ)

/-- Canonical `A`-linear equivalence `Derᶜ_K(A, M) ≃ₗ[A] Der_K(A, M)` for a finite module `M`
equipped with its `A`-module topology over a completely normed affinoid `K`-algebra `A`. -/
@[expose]
noncomputable def continuousDerivationLinearEquiv (hA : TauCeti.IsAffinoidAlgebra K A) (M : Type*)
    [AddCommGroup M] [Module K M] [Module A M] [IsScalarTower K A M] [Module.Finite A M]
    [TopologicalSpace M] [IsModuleTopology A M] [ContinuousAdd M] :
    TauCeti.Huber.ContinuousDerivation K A M ≃ₗ[A] Derivation K A M :=
  LinearEquiv.ofTop (TauCeti.Huber.ContinuousDerivation K A M) (continuousDerivation_eq_top hA M)

/-- Explicit formula for `IsAffinoidAlgebra.continuousDerivationLinearEquiv` via
`LinearEquiv.ofTop`. -/
theorem continuousDerivationLinearEquiv_def (hA : TauCeti.IsAffinoidAlgebra K A) (M : Type*)
    [AddCommGroup M] [Module K M] [Module A M] [IsScalarTower K A M] [Module.Finite A M]
    [TopologicalSpace M] [IsModuleTopology A M] [ContinuousAdd M] :
    continuousDerivationLinearEquiv hA M =
      LinearEquiv.ofTop (TauCeti.Huber.ContinuousDerivation K A M)
        (continuousDerivation_eq_top hA M) :=
  rfl

/-- Applying `IsAffinoidAlgebra.continuousDerivationLinearEquiv` extracts the underlying algebraic
`K`-derivation. -/
@[simp, grind =]
theorem continuousDerivationLinearEquiv_apply (hA : TauCeti.IsAffinoidAlgebra K A) {M : Type*}
    [AddCommGroup M] [Module K M] [Module A M] [IsScalarTower K A M] [Module.Finite A M]
    [TopologicalSpace M] [IsModuleTopology A M] [ContinuousAdd M]
    (δ : TauCeti.Huber.ContinuousDerivation K A M) :
    continuousDerivationLinearEquiv hA M δ = δ.1 := rfl

/-- The underlying derivation of `(continuousDerivationLinearEquiv hA M).symm D` is `D`. -/
@[simp, grind =]
theorem coe_continuousDerivationLinearEquiv_symm_apply (hA : TauCeti.IsAffinoidAlgebra K A)
    {M : Type*} [AddCommGroup M] [Module K M] [Module A M] [IsScalarTower K A M]
    [Module.Finite A M] [TopologicalSpace M] [IsModuleTopology A M] [ContinuousAdd M]
    (D : Derivation K A M) :
    ((continuousDerivationLinearEquiv hA M).symm D).1 = D := rfl

end ContinuousDerivation

end IsAffinoidAlgebra

/-! ### Free differential basis on Tate algebras, Kiehl's finiteness, and Jacobian presentations -/

namespace Dagger.Omega

open _root_.MvPowerSeries TauCeti TauCeti.MvPowerSeries TauCeti.Dagger TauCeti.Dagger.Omega

section NoetherianUniversalEquiv

variable (R A M : Type*) [CommRing R] [CommRing A] [Algebra R A]
  [AddCommGroup M] [Module R M] [Module A M] [IsScalarTower R A M] [IsNoetherian A M]

/-- Universal `A`-linear equivalence `Hom_A(Omega R A, M) ≃ₗ[A] Der_R(A, M)` for any Noetherian
`A`-module `M`. -/
noncomputable def derivationLinearEquiv :
    (Omega R A →ₗ[A] M) ≃ₗ[A] Derivation R A M where
  toFun u := u.compDer (d R A)
  invFun := lift
  left_inv u := hom_ext fun a ↦ lift_d (u.compDer (d R A)) a
  right_inv D := Derivation.ext fun a ↦ lift_d D a
  map_add' u v := Derivation.ext fun a ↦ LinearMap.add_apply u v (d R A a)
  map_smul' c u := Derivation.ext fun a ↦ LinearMap.smul_apply c u (d R A a)

/-- Applying `Dagger.Omega.derivationLinearEquiv R A M` composes a linear map with `d R A`. -/
@[simp, grind =]
theorem derivationLinearEquiv_apply (u : Omega R A →ₗ[A] M) :
    derivationLinearEquiv R A M u = u.compDer (d R A) := by ext; rfl

/-- The inverse of `Dagger.Omega.derivationLinearEquiv R A M` is `TauCeti.Dagger.Omega.lift`. -/
@[simp, grind =]
theorem derivationLinearEquiv_symm_apply (D : Derivation R A M) :
    (derivationLinearEquiv R A M).symm D = lift D := by ext; simp [derivationLinearEquiv]

end NoetherianUniversalEquiv

section TateFintype

variable (σ K : Type*) [Fintype σ] [NontriviallyNormedField K] [IsUltrametricDist K]
  [CompleteSpace K]

local notation "Tate " τ:max => IsRestricted.subring (R := K) (fun _ : τ ↦ 1)

variable {σ K} in
/-- Coordinate expansion of the universal finite differential on a Tate algebra:
`d f = ∑ i, ∂ᵢf • d Xᵢ`. -/
theorem tate_d_eq_sum (f : Tate σ) :
    d K _ f = ∑ i : σ, restrictedPDeriv i f • d K _ ⟨X i, isRestricted_X _ i⟩ := by
  rw [d_tate_eq_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [tateBasis_apply]

/-- The `K⟨X_σ⟩`-module rank `finrank` of `Omega K K⟨X_σ⟩` equals `Fintype.card σ`. -/
theorem finrank_tate : Module.finrank (Tate σ) (Omega K (Tate σ)) = Fintype.card σ :=
  Module.finrank_eq_card_basis (tateBasis σ K)

end TateFintype

section TateJacobian

variable {σ K : Type*} [Finite σ] [NontriviallyNormedField K] [IsUltrametricDist K]
  [CompleteSpace K]

local notation "Tate " τ:max => IsRestricted.subring (R := K) (fun _ : τ ↦ 1)

/-- Jacobian quotient presentation of `Omega K (T ⧸ I)` for an ideal `I` of `T = K⟨X_σ⟩` generated
by a set `S`: `((T ⧸ I) ⊗[T] Omega K T) ⧸ span{1 ⊗ d g | g ∈ S} ≃ₗ[T ⧸ I] Omega K (T ⧸ I)`. -/
@[expose]
noncomputable def tateQuotientSpanEquiv (I : Ideal (Tate σ)) {S : Set (Tate σ)}
    (hS : Ideal.span S = I) :
    (((Tate σ ⧸ I) ⊗[Tate σ] Omega K (Tate σ)) ⧸
      Submodule.span (Tate σ ⧸ I) ((fun g ↦ (1 : Tate σ ⧸ I) ⊗ₜ d K _ g) '' S)) ≃ₗ[Tate σ ⧸ I]
      Omega K (Tate σ ⧸ I) :=
  let _ : IsNoetherianRing (Tate σ) := isAffinoidAlgebra_tate.isNoetherianRing
  (Submodule.quotEquivOfEq _ _ (quotientRelations_eq_span K _ I S hS).symm) ≪≫ₗ
    quotientEquiv K _ I

/-- Explicit composition formula for `Dagger.Omega.tateQuotientSpanEquiv`. -/
theorem tateQuotientSpanEquiv_def (I : Ideal (Tate σ)) {S : Set (Tate σ)}
    (hS : Ideal.span S = I) :
    let _ : IsNoetherianRing (Tate σ) := isAffinoidAlgebra_tate.isNoetherianRing
    tateQuotientSpanEquiv I hS =
      ((Submodule.quotEquivOfEq _ _ (quotientRelations_eq_span K _ I S hS).symm) ≪≫ₗ
        quotientEquiv K _ I) := rfl

/-- Evaluating `tateQuotientSpanEquiv I hS` on the quotient class of `b ⊗ₜ d K _ f` yields
`b • d K _ (Ideal.Quotient.mk I f)`. -/
@[simp, grind =]
theorem tateQuotientSpanEquiv_mk_tmul_d (I : Ideal (Tate σ)) {S : Set (Tate σ)}
    (hS : Ideal.span S = I) (b : Tate σ ⧸ I) (f : Tate σ) :
    tateQuotientSpanEquiv I hS (Submodule.Quotient.mk (b ⊗ₜ d K _ f)) =
      b • d K _ (Ideal.Quotient.mk I f) := by
  simp [tateQuotientSpanEquiv]

/-- The inverse of `tateQuotientSpanEquiv I hS` sends `d K _ (Ideal.Quotient.mk I f)` to the
quotient class of `1 ⊗ₜ d K _ f`. -/
@[simp, grind =]
theorem tateQuotientSpanEquiv_symm_d_mk (I : Ideal (Tate σ)) {S : Set (Tate σ)}
    (hS : Ideal.span S = I) (f : Tate σ) :
    (tateQuotientSpanEquiv I hS).symm (d K _ (Ideal.Quotient.mk I f)) =
      Submodule.Quotient.mk ((1 : Tate σ ⧸ I) ⊗ₜ d K _ f) := by
  apply (tateQuotientSpanEquiv I hS).injective
  simp

private noncomputable def tateBaseChangeEquivPi (I : Ideal (Tate σ)) :
    ((Tate σ ⧸ I) ⊗[Tate σ] Omega K (Tate σ)) ≃ₗ[Tate σ ⧸ I] (σ → Tate σ ⧸ I) :=
  ((tateBasis σ K).baseChange (Tate σ ⧸ I)).equivFun

private theorem tateBaseChangeEquivPi_one_tmul_d (I : Ideal (Tate σ)) (f : Tate σ) (i : σ) :
    tateBaseChangeEquivPi I ((1 : Tate σ ⧸ I) ⊗ₜ d K _ f) i =
      Ideal.Quotient.mk I (restrictedPDeriv i f) := by
  classical
  have _ := Fintype.ofFinite σ
  change (((tateBasis σ K).baseChange (Tate σ ⧸ I)).repr ((1 : Tate σ ⧸ I) ⊗ₜ d K _ f)) i = _
  rw [Module.Basis.baseChange_repr_tmul]
  simp [Algebra.smul_def, Ideal.Quotient.algebraMap_eq]

/-- Coordinate Jacobian presentation of `Omega K (T ⧸ I)` for `T = K⟨X_σ⟩` and `Ideal.span S = I`:
`((T ⧸ I)^σ) ⧸ span{(∂ᵢg mod I)_i | g ∈ S} ≃ₗ[T ⧸ I] Omega K (T ⧸ I)`. -/
noncomputable def tateJacobianEquiv (I : Ideal (Tate σ)) {S : Set (Tate σ)}
    (hS : Ideal.span S = I) :
    ((σ → Tate σ ⧸ I) ⧸ Submodule.span (Tate σ ⧸ I)
      ((fun (g : Tate σ) (i : σ) ↦ Ideal.Quotient.mk I (restrictedPDeriv i g)) '' S)) ≃ₗ[
        Tate σ ⧸ I]
      Omega K (Tate σ ⧸ I) :=
  let B := Tate σ ⧸ I
  have hmap :
      Submodule.map (tateBaseChangeEquivPi I).toLinearMap
        (Submodule.span B ((fun g ↦ (1 : B) ⊗ₜ d K _ g) '' S)) =
        Submodule.span B
          ((fun (g : Tate σ) (i : σ) ↦ Ideal.Quotient.mk I (restrictedPDeriv i g)) '' S) := by
    rw [LinearMap.map_span]
    congr 1
    ext v
    simp only [Set.mem_image, exists_exists_and_eq_and]
    exact ⟨fun ⟨g, hg, hgv⟩ ↦ ⟨g, hg, hgv ▸ funext fun i ↦
      (tateBaseChangeEquivPi_one_tmul_d I g i).symm⟩,
      fun ⟨g, hg, hgv⟩ ↦ ⟨g, hg, hgv ▸ funext (tateBaseChangeEquivPi_one_tmul_d I g)⟩⟩
  (Submodule.Quotient.equiv _ _ (tateBaseChangeEquivPi I) hmap).symm ≪≫ₗ
    tateQuotientSpanEquiv I hS

/-- The inverse of `tateJacobianEquiv I hS` sends `d K _ (Ideal.Quotient.mk I f)` to the
coordinate gradient tuple `(Ideal.Quotient.mk I (restrictedPDeriv i f))ᵢ`. -/
@[simp, grind =]
theorem tateJacobianEquiv_symm_d_mk (I : Ideal (Tate σ)) {S : Set (Tate σ)}
    (hS : Ideal.span S = I) (f : Tate σ) :
    (tateJacobianEquiv I hS).symm (d K _ (Ideal.Quotient.mk I f)) =
      Submodule.Quotient.mk (fun i : σ ↦ Ideal.Quotient.mk I (restrictedPDeriv i f)) := by
  simp only [tateJacobianEquiv, LinearEquiv.symm_trans_apply, LinearEquiv.symm_symm,
    tateQuotientSpanEquiv_symm_d_mk, Submodule.Quotient.equiv_apply, Submodule.mapQ_apply]
  exact congrArg Submodule.Quotient.mk (funext (tateBaseChangeEquivPi_one_tmul_d I f))

end TateJacobian

end Dagger.Omega

namespace IsAffinoidAlgebra

open TauCeti

section FiniteOmega

variable {K A : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  [CommRing A] [Algebra K A]

/-- **Kiehl's finiteness theorem for universally finite differentials**: for every affinoid
`K`-algebra `A` (with no chosen norm or reducedness hypothesis), `Omega K A` is a finitely
generated `A`-module. -/
theorem finite_omega (hA : TauCeti.IsAffinoidAlgebra K A) :
    Module.Finite A (TauCeti.Dagger.Omega K A) := by
  obtain ⟨n, π, hπ⟩ := (isAffinoidAlgebra_iff K A).mp hA
  let T := _root_.MvPowerSeries.IsRestricted.subring (R := K) (fun _ : Fin n ↦ 1)
  let _ : Algebra T A := π.toRingHom.toAlgebra
  have _ : IsScalarTower K T A := IsScalarTower.of_algebraMap_eq fun r ↦ (π.commutes r).symm
  exact TauCeti.Dagger.Omega.finite_of_surjective (R := K) hπ

/-- On an affinoid `K`-algebra `A`, `Omega K A` represents the functor `M ↦ Der_K(A, M)` on all
finitely generated `A`-modules `M`. -/
@[expose]
noncomputable def derivationLinearEquivOmega (hA : TauCeti.IsAffinoidAlgebra K A) (M : Type*)
    [AddCommGroup M] [Module K M] [Module A M] [IsScalarTower K A M] [Module.Finite A M] :
    (TauCeti.Dagger.Omega K A →ₗ[A] M) ≃ₗ[A] Derivation K A M :=
  let _ : IsNoetherianRing A := hA.isNoetherianRing
  Dagger.Omega.derivationLinearEquiv K A M

/-- Explicit formula for `IsAffinoidAlgebra.derivationLinearEquivOmega` via
`Dagger.Omega.derivationLinearEquiv`. -/
theorem derivationLinearEquivOmega_def (hA : TauCeti.IsAffinoidAlgebra K A) (M : Type*)
    [AddCommGroup M] [Module K M] [Module A M] [IsScalarTower K A M] [Module.Finite A M] :
    let _ : IsNoetherianRing A := hA.isNoetherianRing
    derivationLinearEquivOmega hA M = Dagger.Omega.derivationLinearEquiv K A M := rfl

/-- Applying `IsAffinoidAlgebra.derivationLinearEquivOmega` composes a linear map with
`TauCeti.Dagger.Omega.d K A`. -/
@[simp, grind =]
theorem derivationLinearEquivOmega_apply (hA : TauCeti.IsAffinoidAlgebra K A) {M : Type*}
    [AddCommGroup M] [Module K M] [Module A M] [IsScalarTower K A M] [Module.Finite A M]
    (u : TauCeti.Dagger.Omega K A →ₗ[A] M) :
    derivationLinearEquivOmega hA M u = u.compDer (TauCeti.Dagger.Omega.d K A) := by ext; rfl

/-- The inverse of `IsAffinoidAlgebra.derivationLinearEquivOmega` is
`TauCeti.Dagger.Omega.lift`. -/
theorem derivationLinearEquivOmega_symm_apply (hA : TauCeti.IsAffinoidAlgebra K A) {M : Type*}
    [AddCommGroup M] [Module K M] [Module A M] [IsScalarTower K A M] [Module.Finite A M]
    (D : Derivation K A M) :
    let _ : IsNoetherianRing A := hA.isNoetherianRing
    (derivationLinearEquivOmega hA M).symm D = TauCeti.Dagger.Omega.lift D := by
  let _ : IsNoetherianRing A := hA.isNoetherianRing
  exact Dagger.Omega.derivationLinearEquiv_symm_apply K A M D

/-- Evaluating `(derivationLinearEquivOmega hA M).symm D` on `TauCeti.Dagger.Omega.d K A a` gives
`D a`. -/
@[simp, grind =]
theorem derivationLinearEquivOmega_symm_apply_d (hA : TauCeti.IsAffinoidAlgebra K A) {M : Type*}
    [AddCommGroup M] [Module K M] [Module A M] [IsScalarTower K A M] [Module.Finite A M]
    (D : Derivation K A M) (a : A) :
    (derivationLinearEquivOmega hA M).symm D (TauCeti.Dagger.Omega.d K A a) = D a := by
  let _ : IsNoetherianRing A := hA.isNoetherianRing
  rw [derivationLinearEquivOmega_symm_apply hA D, TauCeti.Dagger.Omega.lift_d]

end FiniteOmega

end IsAffinoidAlgebra

/-! ### Non-vacuity and boundary witnesses -/

namespace Dagger.Omega

open _root_.MvPowerSeries TauCeti.MvPowerSeries TauCeti.Dagger TauCeti.Dagger.Omega

/-- Boundary witness: `Omega R R` is a subsingleton for every commutative ring `R`. -/
theorem subsingleton_self (R : Type*) [CommRing R] : Subsingleton (Omega R R) := by
  have : Subsingleton Ω[R⁄R] :=
    KaehlerDifferential.subsingleton_of_surjective R R Function.surjective_id
  infer_instance

/-- Domain-authentic `[Nontrivial]` witness: on a Tate algebra `K⟨X_σ⟩` in at least one variable,
every coordinate differential `d K T Xᵢ` is nonzero. -/
theorem d_X_ne_zero {σ K : Type*} [Finite σ] [NontriviallyNormedField K]
    [IsUltrametricDist K] [CompleteSpace K] (i : σ) :
    d K (IsRestricted.subring (R := K) (fun _ : σ ↦ 1)) ⟨X i, isRestricted_X _ i⟩ ≠ 0 := by
  have hX : (⟨X i, isRestricted_X (fun _ : σ ↦ (1 : ℝ)) i⟩ :
      IsRestricted.subring (R := K) (fun _ : σ ↦ 1)) =
      ⟨MvPowerSeries.X i, isRestricted_monomial _ (Finsupp.single i 1) 1⟩ := Subtype.ext rfl
  rw [hX, ← tateBasis_apply]
  exact (tateBasis σ K).ne_zero i

end Dagger.Omega
