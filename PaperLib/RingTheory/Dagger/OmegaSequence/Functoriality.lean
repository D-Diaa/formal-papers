module

public import TauCeti.RingTheory.Dagger.Omega.Quotient

import TauCeti.LinearAlgebra.TensorProduct.Quotient
import TauCeti.RingTheory.Dagger.NoetherNormalization
import TauCeti.RingTheory.Ideal.KrullIntersection

/-!
# Semilinear Functoriality, Derivation Lifting, and Chain Rule for Finite Differentials

For a `K`-algebra `A` and a `K`-dagger algebra `B` over a complete ultrametric normed field `K`,
this module develops the functoriality of Grosse-Klönne's universally finite differential module
`TauCeti.Dagger.Omega K A`. Using Krull's intersection theorem on maximal-ideal powers and
finite-dimensionality of Artinian quotients, every `K`-derivation `δ : A →ₗ[K] M` along
`f : A →ₐ[K] B` into a finitely generated `B`-module factors uniquely through `Omega.d K A`
(`Omega.liftOfFiniteMaximalPow`, `Omega.liftSemilinear`, `Omega.liftTower`, `Omega.liftAlong`).
This induces covariant semilinear functoriality `Omega.mapSemilinear`, equivalences `Omega.congr`,
scalar-tower base-change maps `Omega.mapTower` and `Omega.mapBaseChange`, the Jacobian coordinate
formula `Omega.washnitzerBasis_repr_mapSemilinear`, and the overconvergent chain rule
`TauCeti.Dagger.washnitzerAlgebra.pderiv_algHom_apply`.

## Main declarations

* `AlgEquiv.instRingHomInvPairToRingHom` (scoped under `TauCeti.Dagger.Omega`),
  `TauCeti.Dagger.Omega.instModuleOfAlgebra`,
  `TauCeti.Dagger.Omega.instIsScalarTowerOfAlgebra`,
  `TauCeti.Dagger.Omega.instIsScalarTowerBaseOfAlgebra`
  (scoped under `TauCeti.Dagger.Omega.RestrictScalars`)
* `TauCeti.Dagger.Omega.hom_ext_semilinear`, `TauCeti.Dagger.Omega.hom_ext_baseChange`
* `TauCeti.Dagger.Omega.liftOfFiniteMaximalPow`, `TauCeti.Dagger.Omega.liftOfFiniteMaximalPow_d`
* `TauCeti.Dagger.Omega.liftSemilinear`, `TauCeti.Dagger.Omega.existsUnique_liftSemilinear`,
  `TauCeti.Dagger.Omega.washnitzer_fderiv_eq_sum`,
  `TauCeti.Dagger.Omega.washnitzer_derivation_eq_sum`
* `TauCeti.Dagger.Omega.liftTower`, `TauCeti.Dagger.Omega.liftAlong`,
  `TauCeti.Dagger.Omega.existsUnique_liftAlong`
* `TauCeti.Dagger.Omega.mapSemilinear`, `TauCeti.Dagger.Omega.mapSemilinear_id`,
  `TauCeti.Dagger.Omega.mapSemilinear_comp`, `TauCeti.Dagger.Omega.congr`,
  `TauCeti.Dagger.Omega.mapTower`, `TauCeti.Dagger.Omega.mapBaseChange`
* `TauCeti.Dagger.Omega.washnitzerBasis_repr_mapSemilinear`,
  `TauCeti.Dagger.washnitzerAlgebra.pderiv_algHom_apply`
-/

public section

open TensorProduct

namespace AlgEquiv

/-- Underlying ring homomorphisms of an `R`-algebra equivalence form a `RingHomInvPair`
(scoped under `TauCeti.Dagger.Omega`). -/
theorem instRingHomInvPairToRingHom
    {R A B : Type*} [CommSemiring R] [Semiring A] [Semiring B] [Algebra R A] [Algebra R B]
    (e : A ≃ₐ[R] B) : RingHomInvPair e.toRingHom e.symm.toRingHom :=
  ⟨RingHom.ext e.symm_apply_apply, RingHom.ext e.apply_symm_apply⟩

scoped[TauCeti.Dagger.Omega] attribute [instance] AlgEquiv.instRingHomInvPairToRingHom

end AlgEquiv

namespace TauCeti.Dagger.Omega

/-! ### Semilinear extensionality, derivation lifting, functoriality, and chain rule -/

/-- Opt-in low-priority `A`-module structure on `Omega R B` along an `A`-algebra `B`
(scoped under `TauCeti.Dagger.Omega.RestrictScalars`). -/
@[expose, instance_reducible]
noncomputable def instModuleOfAlgebra
    {R A B : Type*} [CommRing R] [CommRing A] [CommRing B] [Algebra R B] [Algebra A B] :
    Module A (Omega R B) :=
  Module.restrictScalars A B (Omega R B)

scoped[TauCeti.Dagger.Omega.RestrictScalars] attribute [instance low] instModuleOfAlgebra

section RestrictScalarsInstances

open scoped TauCeti.Dagger.Omega.RestrictScalars

/-- Opt-in scalar tower `A → B → Omega R B` from scalar restriction along an `A`-algebra `B`
(scoped under `TauCeti.Dagger.Omega.RestrictScalars`). -/
theorem instIsScalarTowerOfAlgebra
    {R A B : Type*} [CommRing R] [CommRing A] [CommRing B] [Algebra R B] [Algebra A B] :
    IsScalarTower A B (Omega R B) :=
  IsScalarTower.restrictScalars A B (Omega R B)

/-- Opt-in scalar tower `R → A → Omega R B` for a tower of commutative algebras `R → A → B`
(scoped under `TauCeti.Dagger.Omega.RestrictScalars`). -/
theorem instIsScalarTowerBaseOfAlgebra
    {R A B : Type*} [CommRing R] [CommRing A] [CommRing B]
    [Algebra R A] [Algebra R B] [Algebra A B] [IsScalarTower R A B] :
    IsScalarTower R A (Omega R B) :=
  IsScalarTower.of_algebraMap_smul fun r ω ↦ by
    change algebraMap A B (algebraMap R A r) • ω = r • ω
    rw [← IsScalarTower.algebraMap_apply R A B, algebraMap_smul]

end RestrictScalarsInstances

scoped[TauCeti.Dagger.Omega.RestrictScalars] attribute [instance low]
  instIsScalarTowerOfAlgebra instIsScalarTowerBaseOfAlgebra

section Extensionality

variable {R A B M : Type*} [CommRing R] [CommRing A] [CommRing B] [Algebra R A]
  [AddCommGroup M] [Module B M]

/-- Semilinear maps out of `Omega R A` agreeing on all exact differentials `d R A a` are equal. -/
theorem hom_ext_semilinear {σ : A →+* B} {u v : Omega R A →ₛₗ[σ] M}
    (h : ∀ a : A, u (d R A a) = v (d R A a)) : u = v := by
  ext ω
  have hmem : ω ∈ Submodule.span A (Set.range (d R A)) := by rw [span_range_d]; trivial
  induction hmem using Submodule.span_induction with
  | mem _ hx => rcases hx with ⟨a, rfl⟩; exact h a
  | zero => simp
  | add _ _ _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | smul c _ _ ih => rw [u.map_smulₛₗ, v.map_smulₛₗ, ih]

/-- `B`-linear maps out of `B ⊗[A] Omega R A` agreeing on `1 ⊗ₜ[A] d R A a` are equal. -/
theorem hom_ext_baseChange [Algebra A B] {u v : B ⊗[A] Omega R A →ₗ[B] M}
    (h : ∀ a : A, u (1 ⊗ₜ[A] d R A a) = v (1 ⊗ₜ[A] d R A a)) : u = v := by
  let _ : Module A M := Module.restrictScalars A B M
  have : IsScalarTower A B M := IsScalarTower.restrictScalars A B M
  apply (LinearMap.liftBaseChangeEquiv B).symm.injective
  exact hom_ext fun a ↦ by simpa [LinearMap.liftBaseChangeEquiv_symm_apply] using h a

end Extensionality

section LiftFiniteQuotients

variable {K A B M : Type*} [Field K] [CommRing A] [CommRing B] [Algebra K A] [Algebra K B]
  [Algebra A B] [AddCommGroup M] [Module K M] [Module A M] [Module B M]
  [IsScalarTower K B M] [IsScalarTower A B M] [IsScalarTower K A M]
  [IsNoetherianRing B] [Module.Finite B M]

/-- Canonical `A`-linear lift `Omega K A →ₗ[A] M` of `D : Derivation K A M` into a finitely
generated module `M` over a Noetherian `A`-algebra `B` whose maximal-ideal power quotients
`B ⧸ 𝔪 ^ k` are finite-dimensional over `K`. -/
noncomputable def liftOfFiniteMaximalPow
    (hfin : ∀ (𝔪 : Ideal B), 𝔪.IsMaximal → ∀ k : ℕ, Module.Finite K (B ⧸ 𝔪 ^ k))
    (D : Derivation K A M) : Omega K A →ₗ[A] M :=
  (ofKaehler K A).liftOfSurjective (ofKaehler_surjective K A) ⟨D.liftKaehlerDifferential, by
    intro x hx
    rw [LinearMap.mem_ker] at hx ⊢
    have hmem (𝔪 : Ideal B) (h𝔪 : 𝔪.IsMaximal) (k : ℕ) :
        D.liftKaehlerDifferential x ∈ (𝔪 ^ k • ⊤ : Submodule B M) := by
      have : Module.Finite K (B ⧸ 𝔪 ^ k) := hfin 𝔪 h𝔪 k
      let N : Submodule B M := 𝔪 ^ k • ⊤
      have : Module.Finite K ((B ⧸ 𝔪 ^ k) ⊗[B] M) := Module.Finite.trans (B ⧸ 𝔪 ^ k) _
      let eQ : (B ⧸ 𝔪 ^ k) ⊗[B] M ≃ₗ[K] M ⧸ N :=
        ((TensorProduct.comm B (B ⧸ 𝔪 ^ k) M).restrictScalars K).trans <|
          ((AlgebraTensorModule.tensorQuotEquivQuotMapSMul (S := B) (N := M) (𝔪 ^ k)).trans
            (Submodule.quotEquivOfEq _ _ (by simp [N]))).restrictScalars K
      have : Module.Finite K (M ⧸ N) := Module.Finite.equiv eQ
      have : IsNoetherian K (M ⧸ N) := isNoetherian_of_isNoetherianRing_of_finite K (M ⧸ N)
      have : IsNoetherian A (M ⧸ N) := isNoetherian_of_tower K inferInstance
      let qA : M →ₗ[A] M ⧸ N := N.mkQ.restrictScalars A
      let DQ : Derivation K A (M ⧸ N) := qA.compDer D
      have hDQ_lift : DQ.liftKaehlerDifferential = qA.comp D.liftKaehlerDifferential :=
        Derivation.liftKaehlerDifferential_unique _ _ <| Derivation.ext fun a ↦ by simp [DQ, qA]
      exact (Submodule.Quotient.mk_eq_zero N).mp <| by
        change qA (D.liftKaehlerDifferential x) = 0
        rw [← LinearMap.comp_apply, ← hDQ_lift, ← lift_ofKaehler DQ x, hx, map_zero]
    have hg : D.liftKaehlerDifferential x ∈
        (⨅ (𝔪 : Ideal B) (_ : 𝔪.IsMaximal) (k : ℕ) (_ : 0 < k),
          𝔪 ^ k • ⊤ : Submodule B M) := by
      simp only [Submodule.mem_iInf]; exact fun 𝔪 h𝔪 k _ ↦ hmem 𝔪 h𝔪 k
    rwa [Ideal.iInf_isMaximal_pow_smul_eq_bot, Submodule.mem_bot] at hg⟩

/-- Evaluation of `liftOfFiniteMaximalPow` on exact differentials `d K A a`. -/
@[simp, grind =]
theorem liftOfFiniteMaximalPow_d
    (hfin : ∀ (𝔪 : Ideal B), 𝔪.IsMaximal → ∀ k : ℕ, Module.Finite K (B ⧸ 𝔪 ^ k))
    (D : Derivation K A M) (a : A) :
    liftOfFiniteMaximalPow hfin D (d K A a) = D a := by
  rw [← ofKaehler_D]
  exact (LinearMap.equivOfSurjective_apply _ _).trans (D.liftKaehlerDifferential_comp_D a)

end LiftFiniteQuotients

section LiftSemilinear

variable {K A B M : Type*} [NormedField K] [IsUltrametricDist K] [CompleteSpace K]
  [CommRing A] [CommRing B] [Algebra K A] [Algebra K B]
  [IsDaggerAlgebra K B] [AddCommGroup M] [Module K M] [Module B M]
  [IsScalarTower K B M] [Module.Finite B M]

private noncomputable def liftSemilinearWithSpec (f : A →ₐ[K] B) (δ : A →ₗ[K] M)
    (hδ : ∀ a₁ a₂ : A, δ (a₁ * a₂) = f a₁ • δ a₂ + f a₂ • δ a₁) :
    { u : Omega K A →ₛₗ[f.toRingHom] M // ∀ a : A, u (d K A a) = δ a } := by
  have : IsNoetherianRing B := IsDaggerAlgebra.isNoetherianRing (K := K)
  have hfin (𝔪 : Ideal B) (h𝔪 : 𝔪.IsMaximal) (k : ℕ) :
      Module.Finite K (B ⧸ 𝔪 ^ k) := by
    have : 𝔪.radical.IsMaximal := by rwa [h𝔪.isPrime.radical]
    exact IsDaggerAlgebra.finite_quotient_pow_of_isMaximal_radical K 𝔪 k
  let _ : Algebra A B := f.toRingHom.toAlgebra
  let _ : Module A M := Module.compHom M f.toRingHom
  have : IsScalarTower A B M := IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  have : IsScalarTower K A M := IsScalarTower.of_algebraMap_smul fun c m ↦ by
    change f (algebraMap K A c) • m = c • m; rw [f.commutes, algebraMap_smul]
  have h1 : δ 1 = 0 := add_left_cancel ((add_zero (δ 1)).trans (by simpa using hδ 1 1)).symm
  let D : Derivation K A M := { toLinearMap := δ, map_one_eq_zero' := h1, leibniz' := hδ }
  let u := liftOfFiniteMaximalPow (B := B) hfin D
  exact ⟨{ toFun := u, map_add' := u.map_add, map_smul' := fun a ω ↦ u.map_smul a ω },
    fun a ↦ liftOfFiniteMaximalPow_d (B := B) hfin D a⟩

/-- Universal semilinear factorization of an `f`-derivation `δ : A →ₗ[K] M` along
`f : A →ₐ[K] B` into a finitely generated `B`-module over a `K`-dagger algebra `B`. -/
noncomputable def liftSemilinear (f : A →ₐ[K] B) (δ : A →ₗ[K] M)
    (hδ : ∀ a₁ a₂ : A, δ (a₁ * a₂) = f a₁ • δ a₂ + f a₂ • δ a₁) :
    Omega K A →ₛₗ[f.toRingHom] M :=
  (liftSemilinearWithSpec f δ hδ).1

@[simp, grind =]
theorem liftSemilinear_d (f : A →ₐ[K] B) (δ : A →ₗ[K] M)
    (hδ : ∀ a₁ a₂ : A, δ (a₁ * a₂) = f a₁ • δ a₂ + f a₂ • δ a₁) (a : A) :
    liftSemilinear f δ hδ (d K A a) = δ a :=
  (liftSemilinearWithSpec f δ hδ).2 a

@[simp, grind =]
theorem liftSemilinear_smul (f : A →ₐ[K] B) (δ : A →ₗ[K] M)
    (hδ : ∀ a₁ a₂ : A, δ (a₁ * a₂) = f a₁ • δ a₂ + f a₂ • δ a₁)
    (a : A) (ω : Omega K A) :
    liftSemilinear f δ hδ (a • ω) = f a • liftSemilinear f δ hδ ω :=
  (liftSemilinear f δ hδ).map_smulₛₗ a ω

/-- `liftSemilinear` is the unique `f`-semilinear map sending `d K A a` to `δ a`. -/
theorem existsUnique_liftSemilinear (f : A →ₐ[K] B) (δ : A →ₗ[K] M)
    (hδ : ∀ a₁ a₂ : A, δ (a₁ * a₂) = f a₁ • δ a₂ + f a₂ • δ a₁) :
    ∃! u : Omega K A →ₛₗ[f.toRingHom] M, ∀ a : A, u (d K A a) = δ a :=
  ⟨liftSemilinear f δ hδ, liftSemilinear_d f δ hδ,
    fun _ hu ↦ hom_ext_semilinear fun a ↦ (hu a).trans (liftSemilinear_d f δ hδ a).symm⟩

/-- Over a `K`-dagger algebra `B`, any `f`-derivation `δ : washnitzerAlgebra σ K →ₗ[K] M` into
a finite `B`-module expands as `δ h = ∑ i, f (∂h/∂Xᵢ) • δ Xᵢ`. -/
theorem washnitzer_fderiv_eq_sum {σ : Type*} [Fintype σ]
    (f : washnitzerAlgebra σ K →ₐ[K] B) (δ : washnitzerAlgebra σ K →ₗ[K] M)
    (hδ : ∀ h₁ h₂ : washnitzerAlgebra σ K,
      δ (h₁ * h₂) = f h₁ • δ h₂ + f h₂ • δ h₁)
    (h : washnitzerAlgebra σ K) :
    δ h =
      ∑ i : σ, f (washnitzerAlgebra.pderiv σ K i h) • δ (washnitzerAlgebra.X σ K i) := by
  rw [← liftSemilinear_d f δ hδ h, d_eq_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ by rw [liftSemilinear_smul, liftSemilinear_d]

/-- Tower form of `washnitzer_fderiv_eq_sum` for `D : Derivation K (washnitzerAlgebra σ K) M`. -/
theorem washnitzer_derivation_eq_sum {σ : Type*} [Fintype σ]
    [Algebra (washnitzerAlgebra σ K) B] [IsScalarTower K (washnitzerAlgebra σ K) B]
    [Module (washnitzerAlgebra σ K) M] [IsScalarTower (washnitzerAlgebra σ K) B M]
    (D : Derivation K (washnitzerAlgebra σ K) M) (h : washnitzerAlgebra σ K) :
    D h = ∑ i : σ, washnitzerAlgebra.pderiv σ K i h • D (washnitzerAlgebra.X σ K i) := by
  simpa [IsScalarTower.algebraMap_smul] using
    washnitzer_fderiv_eq_sum (IsScalarTower.toAlgHom K (washnitzerAlgebra σ K) B) D.toLinearMap
      (fun h₁ h₂ ↦ by simp [D.leibniz]) h

end LiftSemilinear

section LiftAlongTower

variable {K A : Type*} (B : Type*) {M : Type*} [NormedField K] [IsUltrametricDist K]
  [CompleteSpace K] [CommRing A] [CommRing B] [Algebra K A] [Algebra K B]
  [IsDaggerAlgebra K B] [Algebra A B] [IsScalarTower K A B]
  [AddCommGroup M] [Module K M] [Module A M] [Module B M]
  [IsScalarTower K B M] [IsScalarTower A B M] [Module.Finite B M]

/-- Canonical `A`-linear lift `Omega K A →ₗ[A] M` of `D : Derivation K A M` into a finite
`B`-module over a `K`-dagger algebra `B`. -/
noncomputable def liftTower (D : Derivation K A M) : Omega K A →ₗ[A] M :=
  { toFun := liftSemilinear (IsScalarTower.toAlgHom K A B) D.toLinearMap fun a₁ a₂ ↦ by
      change D (a₁ * a₂) = algebraMap A B a₁ • D a₂ + algebraMap A B a₂ • D a₁
      rw [D.leibniz, IsScalarTower.algebraMap_smul, IsScalarTower.algebraMap_smul]
    map_add' := map_add _
    map_smul' := fun a ω ↦ by
      rw [RingHom.id_apply, liftSemilinear_smul, IsScalarTower.toAlgHom_apply,
        IsScalarTower.algebraMap_smul] }

@[simp, grind =]
theorem liftTower_d (D : Derivation K A M) (a : A) : liftTower B D (d K A a) = D a :=
  liftSemilinear_d (IsScalarTower.toAlgHom K A B) D.toLinearMap _ a

variable {B}

/-- Universal `B`-linear factorization `B ⊗[A] Omega K A →ₗ[B] M` of `D : Derivation K A M`
into a finite `B`-module along `A → B`. -/
noncomputable def liftAlong (D : Derivation K A M) : B ⊗[A] Omega K A →ₗ[B] M :=
  (liftTower B D).liftBaseChange B

/-- Definitional unfolding of `liftAlong` as the `B`-linear base change of `liftTower`. -/
theorem liftAlong_def (D : Derivation K A M) :
    liftAlong (B := B) D = (liftTower B D).liftBaseChange B :=
  (rfl)

@[simp, grind =]
theorem liftAlong_tmul_d (D : Derivation K A M) (b : B) (a : A) :
    liftAlong D (b ⊗ₜ[A] d K A a) = b • D a := by
  rw [liftAlong_def, LinearMap.liftBaseChange_tmul, liftTower_d]

/-- Universal property of `B ⊗[A] Omega K A` for `K`-derivations of `A` into finite
`B`-modules. -/
theorem existsUnique_liftAlong (D : Derivation K A M) :
    ∃! u : B ⊗[A] Omega K A →ₗ[B] M, ∀ a : A, u (1 ⊗ₜ[A] d K A a) = D a :=
  ⟨liftAlong D, fun a ↦ by simp,
    fun _ hu ↦ hom_ext_baseChange fun a ↦ (hu a).trans (by simp)⟩

end LiftAlongTower

section MapSemilinear

variable {K A B : Type*} [NormedField K] [IsUltrametricDist K] [CompleteSpace K]
  [CommRing A] [CommRing B] [Algebra K A] [Algebra K B]

/-- Semilinear differential map `Omega K A →ₛₗ[f.toRingHom] Omega K B` along
`f : A →ₐ[K] B`. -/
noncomputable def mapSemilinear [IsDaggerAlgebra K B] (f : A →ₐ[K] B) :
    Omega K A →ₛₗ[f.toRingHom] Omega K B :=
  liftSemilinear f ((d K B).toLinearMap.comp f.toLinearMap) fun a₁ a₂ ↦ by
    simp [(d K B).leibniz]

/-- Definitional unfolding of `mapSemilinear` via `liftSemilinear` on `(d K B) ∘ f`. -/
theorem mapSemilinear_def [IsDaggerAlgebra K B] (f : A →ₐ[K] B) :
    mapSemilinear f = liftSemilinear f ((d K B).toLinearMap.comp f.toLinearMap)
      (fun a₁ a₂ ↦ by simp [(d K B).leibniz]) :=
  (rfl)

@[simp, grind =]
theorem mapSemilinear_d [IsDaggerAlgebra K B] (f : A →ₐ[K] B) (a : A) :
    mapSemilinear f (d K A a) = d K B (f a) := by
  rw [mapSemilinear_def, liftSemilinear_d]; rfl

@[simp, grind =]
theorem mapSemilinear_smul [IsDaggerAlgebra K B] (f : A →ₐ[K] B) (a : A) (ω : Omega K A) :
    mapSemilinear f (a • ω) = f a • mapSemilinear f ω :=
  (mapSemilinear f).map_smulₛₗ a ω

/-- `mapSemilinear` along `AlgHom.id K A` is the identity `A`-linear map. -/
theorem mapSemilinear_id [IsDaggerAlgebra K A] :
    (mapSemilinear (AlgHom.id K A) : Omega K A →ₗ[A] Omega K A) = LinearMap.id :=
  hom_ext fun a ↦ mapSemilinear_d (AlgHom.id K A) a

@[simp, grind =]
theorem mapSemilinear_id_apply [IsDaggerAlgebra K A] (ω : Omega K A) :
    mapSemilinear (AlgHom.id K A) ω = ω :=
  DFunLike.congr_fun mapSemilinear_id ω

/-- Covariant functoriality of `mapSemilinear` under composition. -/
theorem mapSemilinear_comp {C : Type*} [CommRing C] [Algebra K C]
    [IsDaggerAlgebra K B] [IsDaggerAlgebra K C] (g : B →ₐ[K] C) (f : A →ₐ[K] B) :
    mapSemilinear (g.comp f) = (mapSemilinear g).comp (mapSemilinear f) :=
  hom_ext_semilinear fun a ↦ by
    rw [mapSemilinear_d, LinearMap.comp_apply, mapSemilinear_d, mapSemilinear_d, AlgHom.comp_apply]

@[simp, grind =]
theorem mapSemilinear_comp_apply {C : Type*} [CommRing C] [Algebra K C]
    [IsDaggerAlgebra K B] [IsDaggerAlgebra K C] (g : B →ₐ[K] C) (f : A →ₐ[K] B)
    (ω : Omega K A) :
    mapSemilinear (g.comp f) ω = mapSemilinear g (mapSemilinear f ω) :=
  DFunLike.congr_fun (mapSemilinear_comp g f) ω

@[simp]
theorem mapSemilinear_apply_symm_apply [IsDaggerAlgebra K A] [IsDaggerAlgebra K B]
    (e : A ≃ₐ[K] B) (ω : Omega K B) :
    mapSemilinear e.toAlgHom (mapSemilinear e.symm.toAlgHom ω) = ω := by
  rw [← mapSemilinear_comp_apply, AlgEquiv.comp_symm, mapSemilinear_id_apply]

@[simp]
theorem mapSemilinear_symm_apply_apply [IsDaggerAlgebra K A] [IsDaggerAlgebra K B]
    (e : A ≃ₐ[K] B) (ω : Omega K A) :
    mapSemilinear e.symm.toAlgHom (mapSemilinear e.toAlgHom ω) = ω :=
  mapSemilinear_apply_symm_apply e.symm ω

/-- Semilinear equivalence `Omega K A ≃ₛₗ[e.toRingHom] Omega K B` along
`e : A ≃ₐ[K] B`. -/
noncomputable def congr [IsDaggerAlgebra K A] [IsDaggerAlgebra K B] (e : A ≃ₐ[K] B) :
    Omega K A ≃ₛₗ[e.toRingHom] Omega K B where
  toFun := mapSemilinear e.toAlgHom
  invFun := mapSemilinear e.symm.toAlgHom
  map_add' := map_add _
  map_smul' := (mapSemilinear e.toAlgHom).map_smul'
  left_inv := mapSemilinear_symm_apply_apply e
  right_inv := mapSemilinear_apply_symm_apply e

/-- The underlying semilinear map of `congr e` is `mapSemilinear e.toAlgHom`. -/
theorem congr_def [IsDaggerAlgebra K A] [IsDaggerAlgebra K B] (e : A ≃ₐ[K] B) :
    (congr e : Omega K A →ₛₗ[e.toRingHom] Omega K B) = mapSemilinear e.toAlgHom :=
  (rfl)

@[simp, grind =]
theorem congr_apply [IsDaggerAlgebra K A] [IsDaggerAlgebra K B] (e : A ≃ₐ[K] B)
    (ω : Omega K A) :
    congr e ω = mapSemilinear e.toAlgHom ω :=
  (rfl)

@[simp, grind =]
theorem congr_symm_apply [IsDaggerAlgebra K A] [IsDaggerAlgebra K B] (e : A ≃ₐ[K] B)
    (ω : Omega K B) : (congr e).symm ω = mapSemilinear e.symm.toAlgHom ω :=
  (rfl)

/-- `Omega.congr e` maps `d K A a` to `d K B (e a)`. -/
theorem congr_d [IsDaggerAlgebra K A] [IsDaggerAlgebra K B] (e : A ≃ₐ[K] B) (a : A) :
    congr e (d K A a) = d K B (e a) := by
  rw [congr_apply, mapSemilinear_d, AlgEquiv.toAlgHom_apply]

@[simp]
theorem congr_refl [IsDaggerAlgebra K A] :
    congr (AlgEquiv.refl : A ≃ₐ[K] A) = LinearEquiv.refl A (Omega K A) := by
  ext ω; exact mapSemilinear_id_apply ω

/-- The inverse of `congr e` is `congr e.symm`. -/
theorem congr_symm [IsDaggerAlgebra K A] [IsDaggerAlgebra K B] (e : A ≃ₐ[K] B) :
    (congr e).symm = congr e.symm :=
  (rfl)

/-- Functoriality of `Omega.congr` along `AlgEquiv.trans`. -/
theorem congr_trans_apply {C : Type*} [CommRing C] [Algebra K C]
    [IsDaggerAlgebra K A] [IsDaggerAlgebra K B] [IsDaggerAlgebra K C]
    (e₁ : A ≃ₐ[K] B) (e₂ : B ≃ₐ[K] C) (ω : Omega K A) :
    congr (e₁.trans e₂) ω = congr e₂ (congr e₁ ω) := by
  rw [congr_apply, congr_apply, congr_apply, ← mapSemilinear_comp_apply]; rfl

end MapSemilinear

section TowerFunctoriality

open scoped TauCeti.Dagger.Omega.RestrictScalars

variable (K A B : Type*) [NormedField K] [IsUltrametricDist K] [CompleteSpace K]
  [CommRing A] [CommRing B] [Algebra K A] [Algebra K B]
  [IsDaggerAlgebra K B] [Algebra A B] [IsScalarTower K A B]

/-- Induced `A`-linear map `Omega K A →ₗ[A] Omega K B` in a scalar tower `K → A → B`. -/
noncomputable def mapTower : Omega K A →ₗ[A] Omega K B :=
  liftTower B ((d K B).compAlgebraMap A)

/-- Definitional unfolding of `mapTower` via `liftTower` on `(d K B).compAlgebraMap A`. -/
theorem mapTower_def : mapTower K A B = liftTower B ((d K B).compAlgebraMap A) := (rfl)

@[simp, grind =]
theorem mapTower_d (a : A) : mapTower K A B (d K A a) = d K B (algebraMap A B a) := by
  rw [mapTower_def, liftTower_d]; rfl

/-- Pointwise agreement of `mapTower` and `mapSemilinear` on a scalar tower. -/
theorem mapTower_eq_mapSemilinear_apply (ω : Omega K A) :
    mapTower K A B ω = mapSemilinear (IsScalarTower.toAlgHom K A B) ω := by
  have hmem : ω ∈ Submodule.span A (Set.range (d K A)) := by rw [span_range_d]; trivial
  induction hmem using Submodule.span_induction with
  | mem _ hx =>
    rcases hx with ⟨a, rfl⟩
    rw [mapTower_d, mapSemilinear_d, IsScalarTower.toAlgHom_apply]
  | zero => rw [map_zero, map_zero]
  | add _ _ _ _ ih₁ ih₂ => rw [map_add, map_add, ih₁, ih₂]
  | smul a _ _ ih =>
    rw [LinearMap.map_smul, mapSemilinear_smul, ih, IsScalarTower.toAlgHom_apply]; rfl

/-- `B`-linear base-change map `B ⊗[A] Omega K A →ₗ[B] Omega K B` sending `b ⊗ₜ d a`
to `b • d (algebraMap A B a)`. -/
noncomputable def mapBaseChange : B ⊗[A] Omega K A →ₗ[B] Omega K B :=
  (mapTower K A B).liftBaseChange B

/-- Definitional unfolding of `mapBaseChange` as the `B`-linear base change of `mapTower`. -/
theorem mapBaseChange_def : mapBaseChange K A B = (mapTower K A B).liftBaseChange B := (rfl)

/-- Action of `mapBaseChange K A B` on a pure tensor `b ⊗ₜ[A] ω`. -/
theorem mapBaseChange_tmul (b : B) (ω : Omega K A) :
    mapBaseChange K A B (b ⊗ₜ[A] ω) = b • mapTower K A B ω := by
  rw [mapBaseChange_def, LinearMap.liftBaseChange_tmul]

@[simp, grind =]
theorem mapBaseChange_tmul_d (b : B) (a : A) :
    mapBaseChange K A B (b ⊗ₜ[A] d K A a) = b • d K B (algebraMap A B a) := by
  rw [mapBaseChange_tmul, mapTower_d]

end TowerFunctoriality

section ChainRuleCoords

variable {K σ τ : Type*} [NormedField K] [IsUltrametricDist K] [CompleteSpace K]
  [Fintype σ] [Finite τ]

/-- Jacobian coordinate formula for `mapSemilinear` in `washnitzerBasis`. -/
theorem washnitzerBasis_repr_mapSemilinear
    (φ : washnitzerAlgebra σ K →ₐ[K] washnitzerAlgebra τ K)
    (ω : Omega K (washnitzerAlgebra σ K)) (j : τ) :
    (washnitzerBasis τ K).repr (mapSemilinear φ ω) j =
      ∑ i : σ, φ ((washnitzerBasis σ K).repr ω i) *
        washnitzerAlgebra.pderiv τ K j (φ (washnitzerAlgebra.X σ K i)) := by
  conv_lhs => rw [← (washnitzerBasis σ K).sum_repr ω]
  rw [map_sum, map_sum, ← Finsupp.lapply_apply (R := ℕ) j, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finsupp.lapply_apply, washnitzerBasis_apply, mapSemilinear_smul, mapSemilinear_d,
    LinearEquiv.map_smul, Finsupp.coe_smul, Pi.smul_apply, washnitzerBasis_repr_d, smul_eq_mul]

end ChainRuleCoords

end TauCeti.Dagger.Omega

namespace TauCeti.Dagger.washnitzerAlgebra

/-- **Overconvergent chain rule**: for a `K`-algebra map
`φ : washnitzerAlgebra σ K →ₐ[K] washnitzerAlgebra τ K`,
`∂(φ h)/∂Yⱼ = ∑ i : σ, φ (∂h/∂Xᵢ) * ∂(φ Xᵢ)/∂Yⱼ`. -/
theorem pderiv_algHom_apply {K σ τ : Type*} [NormedField K] [IsUltrametricDist K]
    [CompleteSpace K] [Fintype σ] [Finite τ]
    (φ : washnitzerAlgebra σ K →ₐ[K] washnitzerAlgebra τ K)
    (h : washnitzerAlgebra σ K) (j : τ) :
    pderiv τ K j (φ h) =
      ∑ i : σ, φ (pderiv σ K i h) * pderiv τ K j (φ (X σ K i)) := by
  have hrepr := Omega.washnitzerBasis_repr_mapSemilinear φ (Omega.d K (washnitzerAlgebra σ K) h) j
  rw [Omega.mapSemilinear_d, Omega.washnitzerBasis_repr_d] at hrepr
  simp_rw [Omega.washnitzerBasis_repr_d] at hrepr
  exact hrepr

end TauCeti.Dagger.washnitzerAlgebra
