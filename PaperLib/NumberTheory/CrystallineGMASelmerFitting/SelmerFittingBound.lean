module

public import PaperLib.NumberTheory.GaloisDeformation.BlockGMA
public import PaperLib.NumberTheory.Selmer.Cocycle
public import PaperLib.NumberTheory.Selmer.Lattice
public import PaperLib.RingTheory.Iwasawa.HeightOneLocalization
public import Mathlib.Algebra.Module.Injective
public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.RingTheory.LocalRing.ResidueField.Defs
public import TauCeti.RingTheory.FittingIdeal.Basic
public import TauCeti.RingTheory.Iwasawa.Char.Ideal

import Mathlib.Algebra.Module.PID
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.RingTheory.Ideal.UFD
import Mathlib.RingTheory.Length
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.RingTheory.Nakayama
import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicative
import Mathlib.SetTheory.Cardinal.Finite
import TauCeti.Algebra.Module.Torsion.Localization
import TauCeti.RingTheory.DiscreteValuationRing.IntegrallyClosed
import TauCeti.RingTheory.FittingIdeal.BaseChange
import TauCeti.RingTheory.FittingIdeal.Prod
import TauCeti.RingTheory.Ideal.Height

/-!
# GMA-to-Selmer Rank, Fitting Ideal, and Iwasawa Characteristic-Ideal Lower Bounds

This module connects Bellaïche–Chenevier block generalized matrix algebra (GMA) extension cocycles
to Mazur–Rubin Selmer modules, Fitting ideals over discrete valuation ring quotients, and Iwasawa
characteristic-ideal divisibility via height-one localization, using strictly standard Lean axioms.

## Main declarations

1. **Single-point Bloch–Kato Selmer rank and non-vanishing**:
   * `gmaCocycleClassSLinear`, `gmaCocycleClassToSelmer`, `gmaCocycleClassToSelmerSLinear`,
     `gmaCocycleClassQuotientToSelmer` and their `_injective` theorems.
   * `finrank_selmerModule_ge_of_gma_quotient`, `finrank_selmerModule_ge_of_gma`,
     `selmerModule_ne_bot_of_gma_nontrivial`, `selmerModule_ne_bot_of_local_gma_nontrivial`,
     `finrank_selmerModule_ge_of_linearIndependent_arcs`.
2. **Fitting ideal and cardinality lower bounds over DVR quotients**:
   * `fittingIdeal_zero_le_of_surjective`, `fittingIdeal_zero_le_ideal_of_surjective_quotient`,
     `card_selmerModule_ge_of_gma_surjection`.
   * `module_baer_dvr_quotient`, `module_baer_dvr_quotient_pow`,
     `exists_linearMap_surjective_dual_of_dvr_quotient_embedding`,
     `exists_linearMap_surjective_dual_of_dvr_pow_embedding`,
     `exists_linearMap_surjective_dual_of_dvr_maximalIdeal_pow_embedding`.
   * `fittingIdeal_zero_le_pow_of_gma`, `fittingIdeal_zero_le_pow_and_card_ge_of_gma`.
3. **Iwasawa characteristic-ideal divisibility via height-one localization**:
   * `le_length_of_surjective_quotient_maximalIdeal_pow`, `le_length_of_surjective_quotient_pow`,
     `charIdeal_le_span_of_heightOne_surjections`, `charIdeal_le_span_of_heightOne_gma_data`.
4. **Non-vacuity witnesses**:
   * `module_baer_padicInt_quotient_pow`, `padicInt_dvr_fitting_witness`,
     `int_quotient_twelve_heightOne_charIdeal_witness`.
-/

public section

open NumberTheory GaloisDeformation IsLocalRing

namespace NumberTheory.CrystallineGMASelmerFitting

/-! ### 1. Single-point Bloch–Kato Selmer rank and non-vanishing -/

section GMASelmerCorestriction

variable {R K S G : Type*} [CommRing R] [CommRing K] [Algebra R K]
  [CommRing S] [Algebra R S] [Group G]
  {d₁ d₂ : Type*} [Fintype d₁] [Fintype d₂] [DecidableEq d₁] [DecidableEq d₂]
  {B C : Submodule R K} {hBC : ∀ b ∈ B, ∀ c ∈ C, b * c ∈ Set.range (algebraMap R K)}
  (hinj : Function.Injective (algebraMap R K))
  {I : Ideal R} (hI : reducibilityIdeal B C ≤ I) (hIS : ∀ r ∈ I, algebraMap R S r = 0)
  (ρ : G →* (blockGMA d₁ d₂ B C hBC)ˣ)

private lemma gmaCocycle_smul_base {M : Type*} [AddCommGroup M] [Module S M]
    [Module R M] [SMulCommClass R S M]
    (s : S) (φ : B →ₗ[R] M) (g : G) :
    gmaCocycle hinj hI hIS ρ (s • φ) g = s • gmaCocycle hinj hI hIS ρ φ g := by
  apply BlockGMAAdjoint.ext
  rw [BlockGMAAdjoint.toMatrix_smul, toMatrix_gmaCocycle, toMatrix_gmaCocycle]
  ext i j
  simp only [matMulRight_apply, Matrix.map_apply, LinearMap.smul_apply, Matrix.smul_apply,
    Finset.smul_sum]
  exact Finset.sum_congr rfl fun k _ ↦ smul_comm _ s _

/-- The `S`-linear upgrade of `gmaCocycleClass` with values in
`FirstCohomology G (BlockGMAAdjoint ρ₁ ρ₂ M)`. -/
@[expose] noncomputable def gmaCocycleClassSLinear (M : Type*) [AddCommGroup M] [Module S M]
    [Module R M] [IsScalarTower R S M] [SMulCommClass R S M] :
    (B →ₗ[R] M) →ₗ[S]
      FirstCohomology G
        (BlockGMAAdjoint (blockGMADiagLeftRep hinj hI hIS ρ)
          (blockGMADiagRightRep hinj hI hIS ρ) M) where
  toFun := gmaCocycleClass M hinj hI hIS ρ
  map_add' φ₁ φ₂ := (gmaCocycleClass M hinj hI hIS ρ).map_add φ₁ φ₂
  map_smul' s φ := by
    rw [RingHom.id_apply, gmaCocycleClass_apply, gmaCocycleClass_apply, smul_firstCohomologyMk]
    congr 1; apply Subtype.ext; funext g
    exact gmaCocycle_smul_base hinj hI hIS ρ s φ g

/-- Applying `gmaCocycleClassSLinear` agrees pointwise with `gmaCocycleClass`. -/
@[simp, grind =]
theorem gmaCocycleClassSLinear_apply {M : Type*} [AddCommGroup M] [Module S M]
    [Module R M] [IsScalarTower R S M] [SMulCommClass R S M] (φ : B →ₗ[R] M) :
    gmaCocycleClassSLinear hinj hI hIS ρ M φ = gmaCocycleClass M hinj hI hIS ρ φ := rfl

/-- `gmaCocycleClassSLinear` is injective under group-algebra surjectivity. -/
theorem gmaCocycleClassSLinear_injective [Nonempty d₁] [Nonempty d₂]
    {M : Type*} [AddCommGroup M] [Module S M] [Module R M] [IsScalarTower R S M]
    [SMulCommClass R S M]
    (hsurj : Function.Surjective
      (MonoidAlgebra.lift R (blockGMA d₁ d₂ B C hBC) G
        ((Units.coeHom (blockGMA d₁ d₂ B C hBC)).comp ρ))) :
    Function.Injective (gmaCocycleClassSLinear hinj hI hIS ρ M) :=
  gmaCocycleClass_injective hinj hI hIS ρ hsurj

section RLinearSelmer

variable (M : Type*) [AddCommGroup M] [Module S M] [Module R M] [IsScalarTower R S M]
  {V : Type*} {Hloc : V → Type*} [∀ v, AddCommMonoid (Hloc v)] [∀ v, Module R (Hloc v)]
  (loc : ∀ v : V,
    FirstCohomology G
      (BlockGMAAdjoint (blockGMADiagLeftRep hinj hI hIS ρ)
        (blockGMADiagRightRep hinj hI hIS ρ) M) →ₗ[R] Hloc v)
  (F : LinearSelmerStructure R Hloc)
  (hpure : ∀ (φ : B →ₗ[R] M) (v : V),
    loc v (gmaCocycleClass M hinj hI hIS ρ φ) ∈ F.localCond v)

/-- Corestriction of `gmaCocycleClass` into `selmerModule loc F` under an `R`-linear Selmer
structure `F`. -/
@[expose] noncomputable def gmaCocycleClassToSelmer : (B →ₗ[R] M) →ₗ[R] selmerModule loc F :=
  LinearMap.codRestrict (selmerModule loc F) (gmaCocycleClass M hinj hI hIS ρ)
    (fun φ ↦ mem_selmerModule_iff.mpr (hpure φ))

/-- Definitional formula for `gmaCocycleClassToSelmer`. -/
theorem gmaCocycleClassToSelmer_def :
    gmaCocycleClassToSelmer hinj hI hIS ρ M loc F hpure =
      LinearMap.codRestrict (selmerModule loc F) (gmaCocycleClass M hinj hI hIS ρ)
        (fun φ ↦ mem_selmerModule_iff.mpr (hpure φ)) := rfl

/-- Underlying cohomology class of `gmaCocycleClassToSelmer`. -/
@[simp, grind =]
theorem gmaCocycleClassToSelmer_apply (φ : B →ₗ[R] M) :
    (gmaCocycleClassToSelmer hinj hI hIS ρ M loc F hpure φ :
      FirstCohomology G
        (BlockGMAAdjoint (blockGMADiagLeftRep hinj hI hIS ρ)
          (blockGMADiagRightRep hinj hI hIS ρ) M)) =
      gmaCocycleClass M hinj hI hIS ρ φ := rfl

/-- `gmaCocycleClassToSelmer` is injective under group-algebra surjectivity. -/
theorem gmaCocycleClassToSelmer_injective [Nonempty d₁] [Nonempty d₂]
    (hsurj : Function.Surjective
      (MonoidAlgebra.lift R (blockGMA d₁ d₂ B C hBC) G
        ((Units.coeHom (blockGMA d₁ d₂ B C hBC)).comp ρ))) :
    Function.Injective (gmaCocycleClassToSelmer hinj hI hIS ρ M loc F hpure) :=
  fun _ _ h ↦ gmaCocycleClass_injective hinj hI hIS ρ hsurj (congrArg Subtype.val h)

end RLinearSelmer

section SLinearSelmer

variable (M : Type*) [AddCommGroup M] [Module S M] [Module R M] [IsScalarTower R S M]
  [SMulCommClass R S M]
  {V : Type*} {Hloc : V → Type*} [∀ v, AddCommMonoid (Hloc v)] [∀ v, Module S (Hloc v)]
  (loc : ∀ v : V,
    FirstCohomology G
      (BlockGMAAdjoint (blockGMADiagLeftRep hinj hI hIS ρ)
        (blockGMADiagRightRep hinj hI hIS ρ) M) →ₗ[S] Hloc v)
  (F : LinearSelmerStructure S Hloc)
  (hpure : ∀ (φ : B →ₗ[R] M) (v : V),
    loc v (gmaCocycleClass M hinj hI hIS ρ φ) ∈ F.localCond v)

/-- `S`-linear corestriction of `gmaCocycleClassSLinear` into `selmerModule loc F`. -/
@[expose] noncomputable def gmaCocycleClassToSelmerSLinear :
    (B →ₗ[R] M) →ₗ[S] selmerModule loc F :=
  LinearMap.codRestrict (selmerModule loc F) (gmaCocycleClassSLinear hinj hI hIS ρ M)
    (fun φ ↦ mem_selmerModule_iff.mpr (hpure φ))

/-- Definitional formula for `gmaCocycleClassToSelmerSLinear`. -/
theorem gmaCocycleClassToSelmerSLinear_def :
    gmaCocycleClassToSelmerSLinear hinj hI hIS ρ M loc F hpure =
      LinearMap.codRestrict (selmerModule loc F) (gmaCocycleClassSLinear hinj hI hIS ρ M)
        (fun φ ↦ mem_selmerModule_iff.mpr (hpure φ)) := rfl

/-- Underlying cohomology class of `gmaCocycleClassToSelmerSLinear`. -/
@[simp, grind =]
theorem gmaCocycleClassToSelmerSLinear_apply (φ : B →ₗ[R] M) :
    (gmaCocycleClassToSelmerSLinear hinj hI hIS ρ M loc F hpure φ :
      FirstCohomology G
        (BlockGMAAdjoint (blockGMADiagLeftRep hinj hI hIS ρ)
          (blockGMADiagRightRep hinj hI hIS ρ) M)) =
      gmaCocycleClass M hinj hI hIS ρ φ := rfl

/-- `gmaCocycleClassToSelmerSLinear` is injective under group-algebra surjectivity. -/
theorem gmaCocycleClassToSelmerSLinear_injective [Nonempty d₁] [Nonempty d₂]
    (hsurj : Function.Surjective
      (MonoidAlgebra.lift R (blockGMA d₁ d₂ B C hBC) G
        ((Units.coeHom (blockGMA d₁ d₂ B C hBC)).comp ρ))) :
    Function.Injective (gmaCocycleClassToSelmerSLinear hinj hI hIS ρ M loc F hpure) :=
  fun _ _ h ↦ gmaCocycleClass_injective hinj hI hIS ρ hsurj (congrArg Subtype.val h)

end SLinearSelmer

end GMASelmerCorestriction

section FieldRankBounds

variable {R K k G : Type*} [CommRing R] [CommRing K] [Algebra R K]
  [Field k] [Algebra R k] [Group G]
  {d₁ d₂ : Type*} [Fintype d₁] [Fintype d₂] [DecidableEq d₁] [DecidableEq d₂]
  {B C : Submodule R K} {hBC : ∀ b ∈ B, ∀ c ∈ C, b * c ∈ Set.range (algebraMap R K)}
  (hinj : Function.Injective (algebraMap R K))
  {I : Ideal R} (hI : reducibilityIdeal B C ≤ I) (hIk : ∀ r ∈ I, algebraMap R k r = 0)
  (ρ : G →* (blockGMA d₁ d₂ B C hBC)ˣ)

private lemma linearIndependent_subtype_of_inj {F M N ι : Type*} [Field F]
    [AddCommGroup M] [Module F M] [AddCommGroup N] [Module F N]
    {S : Submodule F N} (f : M →ₗ[F] N) (hf : Function.Injective f)
    {v : ι → M} (hv : LinearIndependent F v) (hmem : ∀ i, f (v i) ∈ S) :
    LinearIndependent F (fun i ↦ (⟨f (v i), hmem i⟩ : S)) :=
  LinearIndependent.of_comp S.subtype (hv.map' f (LinearMap.ker_eq_bot.mpr hf))

section KLinearQuotient

variable {V : Type*} {Hloc : V → Type*} [∀ v, AddCommMonoid (Hloc v)] [∀ v, Module k (Hloc v)]
  (loc : ∀ v : V,
    FirstCohomology G
      (BlockGMAAdjoint (blockGMADiagLeftRep hinj hI hIk ρ)
        (blockGMADiagRightRep hinj hI hIk ρ) k) →ₗ[k] Hloc v)
  (F : LinearSelmerStructure k Hloc)

/-- Factorized `k`-linear map from the dual of `B ⧸ J` into `selmerModule loc F` whenever every
`R`-linear functional `B →ₗ[R] k` vanishing on `J` lands in `selmerModule loc F`. -/
@[expose] noncomputable def gmaCocycleClassQuotientToSelmer
    (J : Submodule R B) [Module k (B ⧸ J)] [IsScalarTower R k (B ⧸ J)]
    (hpure : ∀ (φ : B →ₗ[R] k), (∀ b ∈ J, φ b = 0) →
      ∀ v : V, loc v (gmaCocycleClass k hinj hI hIk ρ φ) ∈ F.localCond v) :
    ((B ⧸ J) →ₗ[k] k) →ₗ[k] selmerModule loc F :=
  LinearMap.codRestrict (selmerModule loc F)
    ((gmaCocycleClassSLinear hinj hI hIk ρ k).comp
      ({ toFun := fun ψ ↦ (ψ.restrictScalars R).comp J.mkQ
         map_add' := fun _ _ ↦ by ext b; rfl
         map_smul' := fun _ _ ↦ by ext b; rfl } : ((B ⧸ J) →ₗ[k] k) →ₗ[k] (B →ₗ[R] k)))
    (fun ψ ↦ mem_selmerModule_iff.mpr
      (hpure ((ψ.restrictScalars R).comp J.mkQ) (fun b hb ↦ by
        change ψ (J.mkQ b) = 0
        rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero J).mpr hb, map_zero])))

/-- Underlying cohomology class of `gmaCocycleClassQuotientToSelmer`. -/
@[simp, grind =]
theorem gmaCocycleClassQuotientToSelmer_apply
    (J : Submodule R B) [Module k (B ⧸ J)] [IsScalarTower R k (B ⧸ J)]
    (hpure : ∀ (φ : B →ₗ[R] k), (∀ b ∈ J, φ b = 0) →
      ∀ v : V, loc v (gmaCocycleClass k hinj hI hIk ρ φ) ∈ F.localCond v)
    (ψ : (B ⧸ J) →ₗ[k] k) :
    (gmaCocycleClassQuotientToSelmer hinj hI hIk ρ loc F J hpure ψ :
      FirstCohomology G
        (BlockGMAAdjoint (blockGMADiagLeftRep hinj hI hIk ρ)
          (blockGMADiagRightRep hinj hI hIk ρ) k)) =
      gmaCocycleClass k hinj hI hIk ρ ((ψ.restrictScalars R).comp J.mkQ) := rfl

/-- `gmaCocycleClassQuotientToSelmer` is injective under group-algebra surjectivity. -/
theorem gmaCocycleClassQuotientToSelmer_injective [Nonempty d₁] [Nonempty d₂]
    (hsurj : Function.Surjective
      (MonoidAlgebra.lift R (blockGMA d₁ d₂ B C hBC) G
        ((Units.coeHom (blockGMA d₁ d₂ B C hBC)).comp ρ)))
    (J : Submodule R B) [Module k (B ⧸ J)] [IsScalarTower R k (B ⧸ J)]
    (hpure : ∀ (φ : B →ₗ[R] k), (∀ b ∈ J, φ b = 0) →
      ∀ v : V, loc v (gmaCocycleClass k hinj hI hIk ρ φ) ∈ F.localCond v) :
    Function.Injective (gmaCocycleClassQuotientToSelmer hinj hI hIk ρ loc F J hpure) := by
  intro ψ₁ ψ₂ h
  have hval : gmaCocycleClass k hinj hI hIk ρ ((ψ₁.restrictScalars R).comp J.mkQ) =
      gmaCocycleClass k hinj hI hIk ρ ((ψ₂.restrictScalars R).comp J.mkQ) :=
    congrArg Subtype.val h
  have hcomp := gmaCocycleClass_injective hinj hI hIk ρ hsurj hval
  ext x
  obtain ⟨b, rfl⟩ := Submodule.mkQ_surjective J x
  exact LinearMap.congr_fun hcomp b

/-- **Bellaïche–Chenevier Quotient Selmer Rank Bound**:
`dim_k (B ⧸ J) ≤ dim_k (selmerModule loc F)`. -/
theorem finrank_selmerModule_ge_of_gma_quotient [Nonempty d₁] [Nonempty d₂]
    (hsurj : Function.Surjective
      (MonoidAlgebra.lift R (blockGMA d₁ d₂ B C hBC) G
        ((Units.coeHom (blockGMA d₁ d₂ B C hBC)).comp ρ)))
    (J : Submodule R B) [Module k (B ⧸ J)] [IsScalarTower R k (B ⧸ J)]
    [FiniteDimensional k (selmerModule loc F)]
    (hpure : ∀ (φ : B →ₗ[R] k), (∀ b ∈ J, φ b = 0) →
      ∀ v : V, loc v (gmaCocycleClass k hinj hI hIk ρ φ) ∈ F.localCond v) :
    Module.finrank k (B ⧸ J) ≤ Module.finrank k (selmerModule loc F) := by
  calc
    Module.finrank k (B ⧸ J) = Module.finrank k (Module.Dual k (B ⧸ J)) :=
      (Subspace.dual_finrank_eq (K := k) (V := B ⧸ J)).symm
    _ ≤ Module.finrank k (selmerModule loc F) :=
      LinearMap.finrank_le_finrank_of_injective
        (gmaCocycleClassQuotientToSelmer_injective hinj hI hIk ρ loc F hsurj J hpure)

/-- **Bellaïche–Chenevier Selmer Rank Bound**: when `B` is a compatible `k`-vector space,
`dim_k B ≤ dim_k (selmerModule loc F)`. -/
theorem finrank_selmerModule_ge_of_gma [Nonempty d₁] [Nonempty d₂]
    (hsurj : Function.Surjective
      (MonoidAlgebra.lift R (blockGMA d₁ d₂ B C hBC) G
        ((Units.coeHom (blockGMA d₁ d₂ B C hBC)).comp ρ)))
    [Module k B] [IsScalarTower R k B]
    [FiniteDimensional k (selmerModule loc F)]
    (hpure : ∀ (φ : B →ₗ[R] k) (v : V),
      loc v (gmaCocycleClass k hinj hI hIk ρ φ) ∈ F.localCond v) :
    Module.finrank k B ≤ Module.finrank k (selmerModule loc F) := by
  let f : Module.Dual k B →ₗ[k] (B →ₗ[R] k) :=
    { toFun := fun ψ ↦ ψ.restrictScalars R
      map_add' := fun _ _ ↦ by ext b; rfl
      map_smul' := fun _ _ ↦ by ext b; rfl }
  have hf_inj : Function.Injective f := fun _ _ h ↦ by ext b; exact LinearMap.congr_fun h b
  let g := (gmaCocycleClassToSelmerSLinear hinj hI hIk ρ k loc F hpure).comp f
  have hg_inj : Function.Injective g :=
    (gmaCocycleClassToSelmerSLinear_injective hinj hI hIk ρ k loc F hpure hsurj).comp hf_inj
  calc
    Module.finrank k B = Module.finrank k (Module.Dual k B) :=
      (Subspace.dual_finrank_eq (K := k) (V := B)).symm
    _ ≤ Module.finrank k (selmerModule loc F) :=
      LinearMap.finrank_le_finrank_of_injective (f := g) hg_inj

/-- **Multi-Arc Minimal-Generator Lower Bound**: `r` `k`-linearly independent functionals
`φ : Fin r → (B →ₗ[R] k)` landing in `selmerModule loc F` force
`r ≤ dim_k (selmerModule loc F)`. -/
theorem finrank_selmerModule_ge_of_linearIndependent_arcs [Nonempty d₁] [Nonempty d₂]
    (hsurj : Function.Surjective
      (MonoidAlgebra.lift R (blockGMA d₁ d₂ B C hBC) G
        ((Units.coeHom (blockGMA d₁ d₂ B C hBC)).comp ρ)))
    [FiniteDimensional k (selmerModule loc F)]
    {r : ℕ} (φ : Fin r → (B →ₗ[R] k)) (hli : LinearIndependent k φ)
    (hpure : ∀ (i : Fin r) (v : V),
      loc v (gmaCocycleClass k hinj hI hIk ρ (φ i)) ∈ F.localCond v) :
    r ≤ Module.finrank k (selmerModule loc F) := by
  have hli_sel := linearIndependent_subtype_of_inj (S := selmerModule loc F)
    (gmaCocycleClassSLinear hinj hI hIk ρ k)
    (gmaCocycleClassSLinear_injective hinj hI hIk ρ hsurj) hli
    (fun i ↦ mem_selmerModule_iff.mpr (hpure i))
  simpa only [Fintype.card_fin] using hli_sel.fintype_card_le_finrank

end KLinearQuotient

/-- Unconditional non-vanishing of `selmerModule loc F` without any finite-dimensionality
hypothesis, whenever `B ⧸ J` is a nontrivial `k`-vector space. -/
theorem selmerModule_ne_bot_of_gma_nontrivial [Nonempty d₁] [Nonempty d₂]
    (hsurj : Function.Surjective
      (MonoidAlgebra.lift R (blockGMA d₁ d₂ B C hBC) G
        ((Units.coeHom (blockGMA d₁ d₂ B C hBC)).comp ρ)))
    {V : Type*} {Hloc : V → Type*} [∀ v, AddCommMonoid (Hloc v)] [∀ v, Module R (Hloc v)]
    (loc : ∀ v : V,
      FirstCohomology G
        (BlockGMAAdjoint (blockGMADiagLeftRep hinj hI hIk ρ)
          (blockGMADiagRightRep hinj hI hIk ρ) k) →ₗ[R] Hloc v)
    (F : LinearSelmerStructure R Hloc)
    (J : Submodule R B) [Module k (B ⧸ J)] [IsScalarTower R k (B ⧸ J)] [Nontrivial (B ⧸ J)]
    (hpure : ∀ (φ : B →ₗ[R] k), (∀ b ∈ J, φ b = 0) →
      ∀ v : V, loc v (gmaCocycleClass k hinj hI hIk ρ φ) ∈ F.localCond v) :
    selmerModule loc F ≠ ⊥ := by
  classical
  obtain ⟨x, hx⟩ := exists_ne (0 : B ⧸ J)
  let b := Module.Basis.ofVectorSpace k (B ⧸ J)
  have hrepr : b.repr x ≠ 0 := fun h0 ↦
    hx (b.repr.injective (h0.trans (map_zero b.repr).symm))
  obtain ⟨i, hi⟩ : ∃ i, b.repr x i ≠ 0 := by
    by_contra hall; push Not at hall; exact hrepr (Finsupp.ext fun j ↦ hall j)
  let ψ : (B ⧸ J) →ₗ[k] k := b.coord i
  have hψne : ψ ≠ 0 := fun h0 ↦ hi (by simpa [ψ] using LinearMap.congr_fun h0 x)
  let φ : B →ₗ[R] k := (ψ.restrictScalars R).comp J.mkQ
  have hφne : φ ≠ 0 := fun h0 ↦ hψne (by
    ext y; obtain ⟨w, rfl⟩ := Submodule.mkQ_surjective J y; exact LinearMap.congr_fun h0 w)
  have hmem : gmaCocycleClass k hinj hI hIk ρ φ ∈ selmerModule loc F :=
    mem_selmerModule_iff.mpr (hpure φ (fun w hb ↦ by
      change ψ (J.mkQ w) = 0
      rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero J).mpr hb, map_zero]))
  have hclsne : gmaCocycleClass k hinj hI hIk ρ φ ≠ 0 := fun h0 ↦
    hφne (gmaCocycleClass_injective hinj hI hIk ρ hsurj (h0.trans (map_zero _).symm))
  intro hbot; rw [hbot, Submodule.mem_bot] at hmem; exact hclsne hmem

end FieldRankBounds

section LocalRingNakayama

/-- **Nakayama Local-Ring Non-Vanishing (Bellaïche–Chenevier)**: over a local ring `(R, 𝔪)` with
residue field `k = ResidueField R`, if `B` is finitely generated and nonzero and every
`φ : B →ₗ[R] k` yields a Selmer class, then `selmerModule loc F ≠ ⊥`. -/
theorem selmerModule_ne_bot_of_local_gma_nontrivial
    {R K G : Type*} [CommRing R] [IsLocalRing R] [CommRing K] [Algebra R K] [Group G]
    {d₁ d₂ : Type*} [Fintype d₁] [Fintype d₂] [DecidableEq d₁] [DecidableEq d₂]
    [Nonempty d₁] [Nonempty d₂]
    {B C : Submodule R K} {hBC : ∀ b ∈ B, ∀ c ∈ C, b * c ∈ Set.range (algebraMap R K)}
    [Module.Finite R B] [Nontrivial B]
    (hinj : Function.Injective (algebraMap R K))
    {I : Ideal R} (hI : reducibilityIdeal B C ≤ I)
    (hIk : ∀ r ∈ I, algebraMap R (ResidueField R) r = 0)
    (ρ : G →* (blockGMA d₁ d₂ B C hBC)ˣ)
    (hsurj : Function.Surjective
      (MonoidAlgebra.lift R (blockGMA d₁ d₂ B C hBC) G
        ((Units.coeHom (blockGMA d₁ d₂ B C hBC)).comp ρ)))
    {V : Type*} {Hloc : V → Type*} [∀ v, AddCommMonoid (Hloc v)] [∀ v, Module R (Hloc v)]
    (loc : ∀ v : V,
      FirstCohomology G
        (BlockGMAAdjoint (blockGMADiagLeftRep hinj hI hIk ρ)
          (blockGMADiagRightRep hinj hI hIk ρ) (ResidueField R)) →ₗ[R] Hloc v)
    (F : LinearSelmerStructure R Hloc)
    (hpure : ∀ (φ : B →ₗ[R] ResidueField R) (v : V),
      loc v (gmaCocycleClass (ResidueField R) hinj hI hIk ρ φ) ∈ F.localCond v) :
    selmerModule loc F ≠ ⊥ := by
  let J : Submodule R B := maximalIdeal R • (⊤ : Submodule R B)
  have hJne : J ≠ ⊤ := fun htop ↦ by
    have hbot : (⊤ : Submodule R B) = ⊥ :=
      Submodule.eq_bot_of_le_smul_of_le_jacobson (maximalIdeal R) ⊤
        (Module.Finite.fg_top (R := R) (M := B)) htop.symm.le
        (Ideal.jacobson_bot (R := R) ▸ IsLocalRing.maximalIdeal_le_jacobson ⊥)
    obtain ⟨b, hb⟩ := exists_ne (0 : B)
    exact hb ((Submodule.mem_bot R).mp (hbot ▸ Submodule.mem_top (x := b)))
  have _ : Nontrivial (B ⧸ J) := Submodule.Quotient.nontrivial_iff.mpr hJne
  have hsurj_res : Function.Surjective (algebraMap R (ResidueField R)) := by
    rw [ResidueField.algebraMap_eq]; exact IsLocalRing.residue_surjective
  have hact : RingHom.ker (algebraMap R (ResidueField R)) ≤
      RingHom.ker (Module.toAddMonoidEnd R (B ⧸ J)) := by
    intro r hr
    rw [RingHom.mem_ker] at hr ⊢
    rw [ResidueField.algebraMap_eq] at hr
    have hrm : r ∈ maximalIdeal R := by rwa [← IsLocalRing.ker_residue]
    ext x
    obtain ⟨b, rfl⟩ := Submodule.mkQ_surjective J x
    change r • J.mkQ b = 0
    rw [← map_smul, Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero J).mpr]
    exact Submodule.smul_mem_smul hrm Submodule.mem_top
  let e := RingHom.quotientKerEquivOfSurjective hsurj_res
  let actionHom : ResidueField R →+* AddMonoid.End (B ⧸ J) :=
    (Ideal.Quotient.lift (RingHom.ker (algebraMap R (ResidueField R)))
      (Module.toAddMonoidEnd R (B ⧸ J))
      (fun r hr ↦ RingHom.mem_ker.mp (hact hr))).comp e.symm.toRingHom
  let _ : Module (ResidueField R) (B ⧸ J) := Module.compHom (B ⧸ J) actionHom
  have _ : IsScalarTower R (ResidueField R) (B ⧸ J) :=
    ⟨fun r c x ↦ by
      obtain ⟨r', rfl⟩ := hsurj_res c
      have heq (a : R) : actionHom (algebraMap R (ResidueField R) a) x = a • x := by
        have hlift : actionHom (algebraMap R (ResidueField R) a) =
            Module.toAddMonoidEnd R (B ⧸ J) a := by
          have hea : algebraMap R (ResidueField R) a = e (Ideal.Quotient.mk _ a) := rfl
          rw [hea]
          have hcomp : actionHom (e (Ideal.Quotient.mk _ a)) =
              Ideal.Quotient.lift (RingHom.ker (algebraMap R (ResidueField R)))
                (Module.toAddMonoidEnd R (B ⧸ J)) (fun r hr ↦ RingHom.mem_ker.mp (hact hr))
                (e.symm (e (Ideal.Quotient.mk _ a))) := rfl
          rw [hcomp, RingEquiv.symm_apply_apply]
          rfl
        rw [hlift]; rfl
      change actionHom (algebraMap R (ResidueField R) (r * r')) x =
        r • actionHom (algebraMap R (ResidueField R) r') x
      rw [heq (r * r'), heq r', mul_smul]⟩
  exact selmerModule_ne_bot_of_gma_nontrivial hinj hI hIk ρ hsurj loc F J
    (fun φ _ v ↦ hpure φ v)

end LocalRingNakayama

/-! ### 2. Fitting ideal and cardinality lower bounds over DVR quotients -/

section FittingAndCardinality

/-- Monotonicity of the initial Fitting ideal under a surjective `R`-linear map. -/
theorem fittingIdeal_zero_le_of_surjective {R X Y : Type*} [CommRing R]
    [AddCommGroup X] [Module R X] [Module.Finite R X]
    [AddCommGroup Y] [Module R Y] [Module.Finite R Y]
    {π : X →ₗ[R] Y} (hπ : Function.Surjective π) :
    TauCeti.fittingIdeal R X 0 ≤ TauCeti.fittingIdeal R Y 0 :=
  TauCeti.fittingIdeal_le_of_surjective hπ 0

/-- If a finitely generated `R`-module `X` surjects onto `R ⧸ I`, then
`TauCeti.fittingIdeal R X 0 ≤ I`. -/
theorem fittingIdeal_zero_le_ideal_of_surjective_quotient {R X : Type*} [CommRing R]
    [AddCommGroup X] [Module R X] [Module.Finite R X]
    {I : Ideal R} {π : X →ₗ[R] R ⧸ I} (hπ : Function.Surjective π) :
    TauCeti.fittingIdeal R X 0 ≤ I :=
  (fittingIdeal_zero_le_of_surjective hπ).trans_eq (TauCeti.fittingIdeal_quotient_zero I)

/-- **GMA Cyclic Quotient Embedding and Cardinality Lower Bound**: a surjective `R`-linear map
`π : B →ₗ[R] R ⧸ I` yields `Nat.card (R ⧸ I) ≤ Nat.card (selmerModule loc F)`. -/
theorem card_selmerModule_ge_of_gma_surjection
    {R K G : Type*} [CommRing R] [CommRing K] [Algebra R K] [Group G]
    {d₁ d₂ : Type*} [Fintype d₁] [Fintype d₂] [DecidableEq d₁] [DecidableEq d₂]
    [Nonempty d₁] [Nonempty d₂]
    {B C : Submodule R K} {hBC : ∀ b ∈ B, ∀ c ∈ C, b * c ∈ Set.range (algebraMap R K)}
    (hinj : Function.Injective (algebraMap R K))
    {I : Ideal R} (hI : reducibilityIdeal B C ≤ I)
    (ρ : G →* (blockGMA d₁ d₂ B C hBC)ˣ)
    (hsurj : Function.Surjective
      (MonoidAlgebra.lift R (blockGMA d₁ d₂ B C hBC) G
        ((Units.coeHom (blockGMA d₁ d₂ B C hBC)).comp ρ)))
    {V : Type*} {Hloc : V → Type*} [∀ v, AddCommMonoid (Hloc v)] [∀ v, Module R (Hloc v)]
    (loc : ∀ v : V,
      FirstCohomology G
        (BlockGMAAdjoint
          (blockGMADiagLeftRep (S := R ⧸ I) hinj hI
            (fun _ hr ↦ Ideal.Quotient.eq_zero_iff_mem.mpr hr) ρ)
          (blockGMADiagRightRep (S := R ⧸ I) hinj hI
            (fun _ hr ↦ Ideal.Quotient.eq_zero_iff_mem.mpr hr) ρ) (R ⧸ I)) →ₗ[R] Hloc v)
    (F : LinearSelmerStructure R Hloc) [Finite (selmerModule loc F)]
    (hpure : ∀ (φ : B →ₗ[R] R ⧸ I) (v : V),
      loc v (gmaCocycleClass (S := R ⧸ I) (R ⧸ I) hinj hI
        (fun _ hr ↦ Ideal.Quotient.eq_zero_iff_mem.mpr hr) ρ φ) ∈ F.localCond v)
    (π : B →ₗ[R] R ⧸ I) (hπ : Function.Surjective π) :
    Nat.card (R ⧸ I) ≤ Nat.card (selmerModule loc F) := by
  let hIQ : ∀ r ∈ I, algebraMap R (R ⧸ I) r = 0 :=
    fun _ hr ↦ Ideal.Quotient.eq_zero_iff_mem.mpr hr
  let mulπ : (R ⧸ I) →ₗ[R] (B →ₗ[R] R ⧸ I) :=
    { toFun := fun q ↦ q • π
      map_add' := fun q₁ q₂ ↦ by ext b; exact add_mul q₁ q₂ (π b)
      map_smul' := fun r q ↦ by ext b; simp [Algebra.smul_def, mul_assoc] }
  have hmulπ_inj : Function.Injective mulπ := fun q₁ q₂ h ↦ by
    obtain ⟨b, hb⟩ := hπ 1
    simpa [mulπ, hb] using LinearMap.congr_fun h b
  exact Nat.card_le_card_of_injective _
    ((gmaCocycleClassToSelmer_injective hinj hI hIQ ρ (R ⧸ I) loc F hpure hsurj).comp hmulπ_inj)

private lemma le_of_pow_dvd_pow_irreducible {O : Type*} [CommRing O] [IsDomain O]
    {ϖ : O} (hϖ : Irreducible ϖ) {k m : ℕ} (hdvd : ϖ ^ k ∣ ϖ ^ m) : k ≤ m := by
  by_contra hlt
  have hmk : 0 < k - m := Nat.sub_pos_of_lt (Nat.lt_of_not_ge hlt)
  obtain ⟨u, hu⟩ := hdvd
  have heq : ϖ ^ m * 1 = ϖ ^ m * (ϖ ^ (k - m) * u) := by
    rw [mul_one, ← mul_assoc, ← pow_add, Nat.add_sub_of_le (Nat.le_of_not_ge hlt)]; exact hu
  have hunit : IsUnit (ϖ ^ (k - m)) :=
    isUnit_iff_exists_inv.mpr ⟨u, (mul_left_cancel₀ (pow_ne_zero m hϖ.ne_zero) heq).symm⟩
  obtain ⟨t, ht⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hmk)
  rw [ht, pow_succ] at hunit
  exact hϖ.not_isUnit (isUnit_of_mul_isUnit_right hunit)

/-- **Self-Injectivity of DVR Quotients**: for any discrete valuation ring `O` and any nonzero
ideal `I : Ideal O`, the quotient ring `O ⧸ I` satisfies Baer's criterion over itself. -/
theorem module_baer_dvr_quotient {O : Type*} [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] {I : Ideal O} (hI : I ≠ ⊥) :
    Module.Baer (O ⧸ I) (O ⧸ I) := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible O
  obtain ⟨m, rfl⟩ := IsDiscreteValuationRing.ideal_eq_span_pow_irreducible hI hϖ
  intro K g
  let π : O →+* O ⧸ Ideal.span {ϖ ^ m} := Ideal.Quotient.mk (Ideal.span {ϖ ^ m})
  let J : Ideal O := K.comap π
  have hspan_le : Ideal.span {ϖ ^ m} ≤ J := fun a ha ↦ by
    change π a ∈ K; rw [Ideal.Quotient.eq_zero_iff_mem.mpr ha]; exact K.zero_mem
  have hJne : J ≠ ⊥ := fun hbot ↦
    pow_ne_zero m hϖ.ne_zero
      (Ideal.mem_bot.mp (hbot ▸ hspan_le (Ideal.mem_span_singleton_self _)))
  obtain ⟨k, hJk⟩ := IsDiscreteValuationRing.ideal_eq_span_pow_irreducible hJne hϖ
  have hkm : k ≤ m := le_of_pow_dvd_pow_irreducible hϖ
    (Ideal.mem_span_singleton.mp (hJk ▸ hspan_le (Ideal.mem_span_singleton_self _)))
  have hπk_mem : π (ϖ ^ k) ∈ K :=
    show ϖ ^ k ∈ J from hJk.symm ▸ Ideal.mem_span_singleton_self _
  let y : O ⧸ Ideal.span {ϖ ^ m} := g ⟨π (ϖ ^ k), hπk_mem⟩
  have hkill : π (ϖ ^ (m - k)) • y = 0 := by
    have hmul : π (ϖ ^ (m - k)) • (⟨π (ϖ ^ k), hπk_mem⟩ : K) = 0 := by
      apply Subtype.ext; change π (ϖ ^ (m - k)) * π (ϖ ^ k) = 0
      rw [← map_mul, ← pow_add, Nat.sub_add_cancel hkm]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
    rw [← map_smul, hmul, map_zero]
  obtain ⟨o, ho⟩ := Ideal.Quotient.mk_surjective y
  have hmul_zero : π (ϖ ^ (m - k) * o) = 0 := by rw [map_mul, ho]; exact hkill
  obtain ⟨u, hu⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hmul_zero)
  have ho_eq : o = ϖ ^ k * u := mul_left_cancel₀ (pow_ne_zero (m - k) hϖ.ne_zero)
    (by rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hkm]; exact hu)
  refine ⟨LinearMap.mulRight (O ⧸ Ideal.span {ϖ ^ m}) (π u), fun x hx ↦ ?_⟩
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  have haJ : a ∈ J := hx
  rw [hJk] at haJ
  obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.mp haJ
  have hx_eq : (⟨π (ϖ ^ k * c), hx⟩ : K) = π c • ⟨π (ϖ ^ k), hπk_mem⟩ := by
    apply Subtype.ext; change π (ϖ ^ k * c) = π c * π (ϖ ^ k); rw [map_mul, mul_comm]
  rw [hx_eq, map_smul]; change π (ϖ ^ k * c) * π u = π c * y
  rw [← ho, ho_eq]; simp only [map_mul]; ring

/-- **Self-Injectivity of `O ⧸ (ϖ ^ m)`**: for a uniformizer `ϖ` of a DVR `O` and any `m : ℕ`,
`O ⧸ Ideal.span {ϖ ^ m}` satisfies Baer's criterion over itself. -/
theorem module_baer_dvr_quotient_pow {O : Type*} [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] {ϖ : O} (hϖ : Irreducible ϖ) (m : ℕ) :
    Module.Baer (O ⧸ Ideal.span {ϖ ^ m}) (O ⧸ Ideal.span {ϖ ^ m}) :=
  module_baer_dvr_quotient (I := Ideal.span {ϖ ^ m})
    (fun hbot ↦ pow_ne_zero m hϖ.ne_zero
      (Ideal.mem_bot.mp (hbot ▸ Ideal.mem_span_singleton_self _)))

/-- **Surjectivity of Dual Restriction for DVR Quotients**: for any nonzero ideal `I` of a DVR `O`
and any `Q`-linear embedding `j : Q →ₗ[Q] N` (where `Q := O ⧸ I`), the evaluation map
`Module.Dual.eval Q N (j 1) : (N →ₗ[Q] Q) →ₗ[Q] Q` is surjective. -/
theorem exists_linearMap_surjective_dual_of_dvr_quotient_embedding.{u, v}
    {O : Type u} {N : Type v} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    {I : Ideal O} (hI : I ≠ ⊥) [AddCommGroup N] [Module (O ⧸ I) N]
    (j : (O ⧸ I) →ₗ[O ⧸ I] N) (hj : Function.Injective j) :
    Function.Surjective (Module.Dual.eval (O ⧸ I) N (j 1)) := by
  let Q := O ⧸ I
  let eQ : ULift.{v} Q ≃ₗ[Q] Q := ULift.moduleEquiv
  let eN : ULift.{u} N ≃ₗ[Q] N := ULift.moduleEquiv
  have hbaerU : Module.Baer Q (ULift.{v} Q) := fun K g ↦ by
    obtain ⟨g', hg'⟩ := module_baer_dvr_quotient hI K (eQ.toLinearMap.comp g)
    refine ⟨eQ.symm.toLinearMap.comp g', fun x hx ↦ ?_⟩
    exact eQ.injective (by simpa using hg' x hx)
  have hinjU : Module.Injective Q (ULift.{v} Q) := hbaerU.injective
  let jU : ULift.{v} Q →ₗ[Q] ULift.{u} N := eN.symm.toLinearMap.comp (j.comp eQ.toLinearMap)
  have hjU : Function.Injective jU := eN.symm.injective.comp (hj.comp eQ.injective)
  intro q
  let mulq : ULift.{v} Q →ₗ[Q] ULift.{v} Q :=
    eQ.symm.toLinearMap.comp ((LinearMap.mulLeft Q q).comp eQ.toLinearMap)
  obtain ⟨ψU, hψU⟩ := hinjU.out jU hjU mulq
  refine ⟨eQ.toLinearMap.comp (ψU.comp eN.symm.toLinearMap), ?_⟩
  have h1 := congrArg eQ (hψU (ULift.up 1))
  simpa [Module.Dual.eval_apply, jU, mulq, eQ] using h1

/-- Surjectivity of dual evaluation along any embedding `O ⧸ (ϖ ^ m) ↪ₗ N`. -/
theorem exists_linearMap_surjective_dual_of_dvr_pow_embedding
    {O N : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    {ϖ : O} (hϖ : Irreducible ϖ) (m : ℕ)
    [AddCommGroup N] [Module (O ⧸ Ideal.span {ϖ ^ m}) N]
    (j : (O ⧸ Ideal.span {ϖ ^ m}) →ₗ[O ⧸ Ideal.span {ϖ ^ m}] N) (hj : Function.Injective j) :
    Function.Surjective (Module.Dual.eval (O ⧸ Ideal.span {ϖ ^ m}) N (j 1)) :=
  exists_linearMap_surjective_dual_of_dvr_quotient_embedding
    (fun hbot ↦ pow_ne_zero m hϖ.ne_zero
      (Ideal.mem_bot.mp (hbot ▸ Ideal.mem_span_singleton_self _))) j hj

/-- Surjectivity of dual evaluation along any embedding `O ⧸ maximalIdeal O ^ m ↪ₗ N`. -/
theorem exists_linearMap_surjective_dual_of_dvr_maximalIdeal_pow_embedding
    {O N : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] (m : ℕ)
    [AddCommGroup N] [Module (O ⧸ maximalIdeal O ^ m) N]
    (j : (O ⧸ maximalIdeal O ^ m) →ₗ[O ⧸ maximalIdeal O ^ m] N) (hj : Function.Injective j) :
    Function.Surjective (Module.Dual.eval (O ⧸ maximalIdeal O ^ m) N (j 1)) := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible O
  have hne : maximalIdeal O ^ m ≠ ⊥ := by
    rw [hϖ.maximalIdeal_eq, Ideal.span_singleton_pow]
    exact fun hbot ↦ pow_ne_zero m hϖ.ne_zero
      (Ideal.mem_bot.mp (hbot ▸ Ideal.mem_span_singleton_self _))
  exact exists_linearMap_surjective_dual_of_dvr_quotient_embedding hne j hj

private lemma exists_gma_quotient_embedding
    {R K Q G : Type*} [CommRing R] [CommRing K] [Algebra R K]
    [CommRing Q] [Algebra R Q] [Group G]
    {d₁ d₂ : Type*} [Fintype d₁] [Fintype d₂] [DecidableEq d₁] [DecidableEq d₂]
    [Nonempty d₁] [Nonempty d₂]
    {B C : Submodule R K} {hBC : ∀ b ∈ B, ∀ c ∈ C, b * c ∈ Set.range (algebraMap R K)}
    (hinj : Function.Injective (algebraMap R K))
    {I : Ideal R} (hI : reducibilityIdeal B C ≤ I) (hIQ : ∀ r ∈ I, algebraMap R Q r = 0)
    (ρ : G →* (blockGMA d₁ d₂ B C hBC)ˣ)
    (hsurj : Function.Surjective
      (MonoidAlgebra.lift R (blockGMA d₁ d₂ B C hBC) G
        ((Units.coeHom (blockGMA d₁ d₂ B C hBC)).comp ρ)))
    {V : Type*} {Hloc : V → Type*} [∀ v, AddCommMonoid (Hloc v)] [∀ v, Module Q (Hloc v)]
    (loc : ∀ v : V,
      FirstCohomology G
        (BlockGMAAdjoint (blockGMADiagLeftRep hinj hI hIQ ρ)
          (blockGMADiagRightRep hinj hI hIQ ρ) Q) →ₗ[Q] Hloc v)
    (F : LinearSelmerStructure Q Hloc)
    (hpure : ∀ (φ : B →ₗ[R] Q) (v : V),
      loc v (gmaCocycleClass Q hinj hI hIQ ρ φ) ∈ F.localCond v)
    (π : B →ₗ[R] Q) (hπ : Function.Surjective π) :
    ∃ j : Q →ₗ[Q] selmerModule loc F, Function.Injective j := by
  let mulπ : Q →ₗ[Q] (B →ₗ[R] Q) :=
    { toFun := fun q ↦ q • π
      map_add' := fun q₁ q₂ ↦ by ext b; exact add_mul q₁ q₂ (π b)
      map_smul' := fun q₁ q₂ ↦ by ext b; exact mul_assoc q₁ q₂ (π b) }
  have hmulπ_inj : Function.Injective mulπ := fun q₁ q₂ h ↦ by
    obtain ⟨b, hb⟩ := hπ 1; simpa [mulπ, hb] using LinearMap.congr_fun h b
  exact ⟨(gmaCocycleClassToSelmerSLinear hinj hI hIQ ρ Q loc F hpure).comp mulπ,
    (gmaCocycleClassToSelmerSLinear_injective hinj hI hIQ ρ Q loc F hpure hsurj).comp hmulπ_inj⟩

section CombinedDVRBounds

variable {O R K G X : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  {ϖ : O} (hϖ : Irreducible ϖ) (m : ℕ)
  [CommRing R] [CommRing K] [Algebra R K] [Algebra R (O ⧸ Ideal.span {ϖ ^ m})] [Group G]
  {d₁ d₂ : Type*} [Fintype d₁] [Fintype d₂] [DecidableEq d₁] [DecidableEq d₂]
  [Nonempty d₁] [Nonempty d₂]
  {B C : Submodule R K} {hBC : ∀ b ∈ B, ∀ c ∈ C, b * c ∈ Set.range (algebraMap R K)}
  (hinj : Function.Injective (algebraMap R K))
  {I : Ideal R} (hI : reducibilityIdeal B C ≤ I)
  (hIQ : ∀ r ∈ I, algebraMap R (O ⧸ Ideal.span {ϖ ^ m}) r = 0)
  (ρ : G →* (blockGMA d₁ d₂ B C hBC)ˣ)
  (hsurj : Function.Surjective
    (MonoidAlgebra.lift R (blockGMA d₁ d₂ B C hBC) G
      ((Units.coeHom (blockGMA d₁ d₂ B C hBC)).comp ρ)))
  {V : Type*} {Hloc : V → Type*} [∀ v, AddCommMonoid (Hloc v)]
  [∀ v, Module (O ⧸ Ideal.span {ϖ ^ m}) (Hloc v)]
  (loc : ∀ v : V,
    FirstCohomology G
      (BlockGMAAdjoint (blockGMADiagLeftRep hinj hI hIQ ρ)
        (blockGMADiagRightRep hinj hI hIQ ρ) (O ⧸ Ideal.span {ϖ ^ m})) →ₗ[O ⧸ Ideal.span {ϖ ^ m}]
      Hloc v)
  (F : LinearSelmerStructure (O ⧸ Ideal.span {ϖ ^ m}) Hloc)
  (hpure : ∀ (φ : B →ₗ[R] O ⧸ Ideal.span {ϖ ^ m}) (v : V),
    loc v (gmaCocycleClass (O ⧸ Ideal.span {ϖ ^ m}) hinj hI hIQ ρ φ) ∈ F.localCond v)
  (π : B →ₗ[R] O ⧸ Ideal.span {ϖ ^ m}) (hπ : Function.Surjective π)
  [AddCommGroup X] [Module O X] [Module.Finite O X]
  (p : X →ₗ[O] (selmerModule loc F →ₗ[O ⧸ Ideal.span {ϖ ^ m}] O ⧸ Ideal.span {ϖ ^ m}))
  (hp : Function.Surjective p)

include hϖ hinj hI hIQ ρ hsurj loc F hpure π hπ p hp in
/-- **DVR Fitting-Ideal Lower Bound from a GMA Surjection**: combining the GMA embedding
`Q ↪ₗ[Q] selmerModule loc F` (for `Q = O ⧸ Ideal.span {ϖ ^ m}`) with DVR self-injectivity, any
finitely generated `O`-module `X` surjecting onto `selmerModule loc F →ₗ[Q] Q` satisfies
`TauCeti.fittingIdeal O X 0 ≤ Ideal.span {ϖ ^ m}`. -/
theorem fittingIdeal_zero_le_pow_of_gma :
    TauCeti.fittingIdeal O X 0 ≤ Ideal.span {ϖ ^ m} := by
  obtain ⟨j, hj⟩ := exists_gma_quotient_embedding hinj hI hIQ ρ hsurj loc F hpure π hπ
  have hev := exists_linearMap_surjective_dual_of_dvr_pow_embedding hϖ m j hj
  exact fittingIdeal_zero_le_ideal_of_surjective_quotient
    (π := ((Module.Dual.eval (O ⧸ Ideal.span {ϖ ^ m}) (selmerModule loc F)
      (j 1)).restrictScalars O).comp p) (hev.comp hp)

include hϖ hinj hI hIQ ρ hsurj loc F hpure π hπ p hp in
/-- **Combined DVR Fitting-Ideal and Cardinality Lower Bound**: under the hypotheses of
`fittingIdeal_zero_le_pow_of_gma` with `[Finite (selmerModule loc F)]`, both
`TauCeti.fittingIdeal O X 0 ≤ Ideal.span {ϖ ^ m}` and
`Nat.card (O ⧸ Ideal.span {ϖ ^ m}) ≤ Nat.card (selmerModule loc F)` hold. -/
theorem fittingIdeal_zero_le_pow_and_card_ge_of_gma [Finite (selmerModule loc F)] :
    TauCeti.fittingIdeal O X 0 ≤ Ideal.span {ϖ ^ m} ∧
      Nat.card (O ⧸ Ideal.span {ϖ ^ m}) ≤ Nat.card (selmerModule loc F) := by
  refine ⟨fittingIdeal_zero_le_pow_of_gma hϖ m hinj hI hIQ ρ hsurj loc F hpure π hπ p hp, ?_⟩
  obtain ⟨j, hj⟩ := exists_gma_quotient_embedding hinj hI hIQ ρ hsurj loc F hpure π hπ
  exact Nat.card_le_card_of_injective j hj

end CombinedDVRBounds

end FittingAndCardinality

/-! ### 3. Iwasawa characteristic-ideal divisibility via height-one localization -/

section HeightOneIwasawa

/-- Over a discrete valuation ring `R`, any `R`-module surjecting onto `R ⧸ maximalIdeal R ^ m`
has length at least `m`. -/
theorem le_length_of_surjective_quotient_maximalIdeal_pow {R M : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [AddCommGroup M] [Module R M] {m : ℕ}
    {π : M →ₗ[R] R ⧸ maximalIdeal R ^ m} (hπ : Function.Surjective π) :
    (m : ℕ∞) ≤ Module.length R M :=
  (IsDiscreteValuationRing.length_quotient_pow_maximalIdeal (R := R) m).symm.trans_le
    (Module.length_le_of_surjective π hπ)

/-- Over a discrete valuation ring `R` with uniformizer `ϖ`, any `R`-module surjecting onto
`R ⧸ Ideal.span {ϖ ^ m}` has length at least `m`. -/
theorem le_length_of_surjective_quotient_pow {R M : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] {ϖ : R} (hϖ : Irreducible ϖ) [AddCommGroup M] [Module R M]
    {m : ℕ} {π : M →ₗ[R] R ⧸ Ideal.span {ϖ ^ m}} (hπ : Function.Surjective π) :
    (m : ℕ∞) ≤ Module.length R M := by
  have heq : Ideal.span {ϖ ^ m} = maximalIdeal R ^ m := by
    rw [hϖ.maximalIdeal_eq, Ideal.span_singleton_pow]
  let e := Submodule.quotEquivOfEq _ _ heq
  exact le_length_of_surjective_quotient_maximalIdeal_pow
    (π := e.toLinearMap.comp π) (e.surjective.comp hπ)

private lemma fittingIdeal_pi_zero_aux {R ι : Type*} [CommRing R] [Fintype ι]
    (M : ι → Type*) [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)] [∀ i, Module.Finite R (M i)] :
    TauCeti.fittingIdeal R (∀ i, M i) 0 = ∏ i : ι, TauCeti.fittingIdeal R (M i) 0 := by
  classical
  have hfin : ∀ (s : Finset ι),
      TauCeti.fittingIdeal R (∀ i : s, M i) 0 = ∏ i ∈ s, TauCeti.fittingIdeal R (M i) 0 := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      rw [Finset.prod_empty, Ideal.one_eq_top, TauCeti.fittingIdeal_zero_eq_top_iff]
      infer_instance
    | @insert a s ha ih =>
      rw [Finset.prod_insert ha, ← ih]
      let e : (∀ i : (insert a s : Finset ι), M i) ≃ₗ[R] M a × (∀ i : s, M i) :=
        { toFun := fun f ↦ (f ⟨a, Finset.mem_insert_self a s⟩,
            fun i ↦ f ⟨i.1, Finset.mem_insert_of_mem i.2⟩)
          invFun := fun p i ↦
            if h : i.1 = a then cast (congrArg M h.symm) p.1
            else p.2 ⟨i.1, (Finset.mem_insert.mp i.2).resolve_left h⟩
          left_inv := fun f ↦ by
            funext ⟨i, hi⟩
            by_cases h : i = a
            · subst h; simp
            · simp [h]
          right_inv := fun ⟨x, g⟩ ↦ by
            ext
            · simp
            · rename_i i
              have hi : i.1 ≠ a := fun h ↦ ha (h ▸ i.2)
              simp [hi]
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl }
      rw [TauCeti.fittingIdeal_congr e 0, TauCeti.fittingIdeal_prod_zero]
  let eUniv : (∀ i : ι, M i) ≃ₗ[R] (∀ i : (Finset.univ : Finset ι), M i) :=
    { toFun := fun f i ↦ f i.1
      invFun := fun f i ↦ f ⟨i, Finset.mem_univ i⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  rw [TauCeti.fittingIdeal_congr eUniv 0, hfin Finset.univ]

private lemma fittingIdeal_zero_eq_pow_maximalIdeal_of_dvr_aux {R N : Type*} [CommRing R]
    [IsDomain R] [IsDiscreteValuationRing R] [AddCommGroup N] [Module R N] [Module.Finite R N]
    (hN : Module.IsTorsion R N) :
    ∃ d : ℕ, (d : ℕ∞) = Module.length R N ∧
      TauCeti.fittingIdeal R N 0 = maximalIdeal R ^ d := by
  classical
  obtain ⟨ι, _, q, hq, k, ⟨e⟩⟩ := Module.equiv_directSum_of_isTorsion hN
  have hI (i : ι) : R ∙ q i ^ k i = maximalIdeal R ^ k i := by
    rw [Ideal.submodule_span_eq, (hq i).maximalIdeal_eq, Ideal.span_singleton_pow]
  let ePi := e.trans (DirectSum.linearEquivFunOnFintype R ι _)
  have hlen : Module.length R N = (∑ i : ι, k i : ℕ) := by
    rw [ePi.length_eq, Module.length_pi_of_fintype, Nat.cast_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [(Submodule.quotEquivOfEq _ _ (hI i)).length_eq,
      IsDiscreteValuationRing.length_quotient_pow_maximalIdeal]
  refine ⟨∑ i : ι, k i, hlen.symm, ?_⟩
  rw [TauCeti.fittingIdeal_congr ePi 0, fittingIdeal_pi_zero_aux, ← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [TauCeti.fittingIdeal_congr (Submodule.quotEquivOfEq _ _ (hI i)) 0,
    TauCeti.fittingIdeal_quotient_zero]

private lemma prime_pow_dvd_of_dvd_mul_left_aux {A : Type*} [CommRing A] [IsDomain A] {p s x : A}
    (hp : Prime p) (hs : ¬ p ∣ s) : ∀ k : ℕ, p ^ k ∣ s * x → p ^ k ∣ x
  | 0, _ => by rw [pow_zero]; exact one_dvd x
  | k + 1, h => by
    obtain ⟨c, hc⟩ := h
    have hp_sx : p ∣ s * x := ⟨p ^ k * c, by rw [pow_succ'] at hc; linear_combination hc⟩
    obtain ⟨y, rfl⟩ := (hp.dvd_or_dvd hp_sx).resolve_left hs
    have hcancel : s * y = p ^ k * c :=
      mul_left_cancel₀ hp.ne_zero (by rw [pow_succ'] at hc; linear_combination hc)
    obtain ⟨z, rfl⟩ := prime_pow_dvd_of_dvd_mul_left_aux hp hs k ⟨c, hcancel⟩
    exact ⟨z, by rw [pow_succ']; ring⟩

private lemma fittingIdeal_zero_le_span_of_charIdeal_le_aux {Λ X : Type*} [CommRing Λ] [IsDomain Λ]
    [IsNoetherianRing Λ] [UniqueFactorizationMonoid Λ]
    [AddCommGroup X] [Module Λ X] [Module.Finite Λ X] (hX : Module.IsTorsion Λ X)
    {g : Λ} (hg : g ≠ 0) (hchar : TauCeti.Iwasawa.charIdeal Λ X ≤ Ideal.span {g}) :
    TauCeti.fittingIdeal Λ X 0 ≤ Ideal.span {g} := by
  have hloc : ∀ 𝔭 : PrimeSpectrum Λ, 𝔭.asIdeal.height = 1 →
      (TauCeti.fittingIdeal Λ X 0).map (algebraMap Λ (Localization.AtPrime 𝔭.asIdeal)) ≤
        (Ideal.span {g}).map (algebraMap Λ (Localization.AtPrime 𝔭.asIdeal)) := by
    intro 𝔭 h𝔭
    let O := Localization.AtPrime 𝔭.asIdeal
    let Xₚ := LocalizedModule 𝔭.asIdeal.primeCompl X
    have _ : IsDiscreteValuationRing O :=
      IsLocalization.AtPrime.isDiscreteValuationRing_of_height_eq_one h𝔭 O
    have hbc : IsBaseChange O (LocalizedModule.mkLinearMap 𝔭.asIdeal.primeCompl X) :=
      LocalizedModule.isBaseChange 𝔭.asIdeal.primeCompl X
    let _ : Module.Finite O Xₚ := Module.Finite.equiv hbc.equiv
    have hfit_loc :
        (TauCeti.fittingIdeal Λ X 0).map (algebraMap Λ O) = TauCeti.fittingIdeal O Xₚ 0 :=
      (hbc.fittingIdeal_eq_map 0).symm
    obtain ⟨d, hd_len, hd_fit⟩ :=
      fittingIdeal_zero_eq_pow_maximalIdeal_of_dvr_aux (R := O) (N := Xₚ)
        (hX.localizedModule 𝔭.asIdeal.primeCompl)
    have hd_eq : d = TauCeti.Iwasawa.charDivisor Λ X 𝔭 :=
      Nat.cast_inj (R := ℕ∞) |>.mp
        (hd_len.trans (TauCeti.Iwasawa.coe_charDivisor_apply hX h𝔭).symm)
    have hord : TauCeti.Iwasawa.heightOneOrder 𝔭.asIdeal g ≤ (d : ℕ∞) := by
      rw [hd_eq]
      exact (TauCeti.Iwasawa.charIdeal_le_span_singleton_iff hg).mp hchar 𝔭 h𝔭
    have hg_ne_top : TauCeti.Iwasawa.heightOneOrder 𝔭.asIdeal g ≠ ⊤ := by
      rw [ne_eq, TauCeti.Iwasawa.heightOneOrder_eq_top_iff 𝔭.asIdeal]; exact hg
    rw [hfit_loc, hd_fit, Ideal.map_span, Set.image_singleton]
    have hg0 : algebraMap Λ O g ≠ 0 :=
      fun h0 ↦ hg_ne_top
        ((TauCeti.Iwasawa.heightOneOrder_eq_top_iff_algebraMap_eq_zero 𝔭.asIdeal g).mpr h0)
    obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible O
    obtain ⟨n, u, hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hg0 hϖ
    have hspan_eq : Ideal.span {algebraMap Λ O g} = maximalIdeal O ^ n := by
      rw [hu, Ideal.span_singleton_mul_left_unit u.isUnit, hϖ.maximalIdeal_eq,
        Ideal.span_singleton_pow]
    have hn_le_ord : (n : ℕ∞) ≤ TauCeti.Iwasawa.heightOneOrder 𝔭.asIdeal g := by
      rw [TauCeti.Iwasawa.le_heightOneOrder_iff, ← hspan_eq]
      exact Ideal.subset_span (Set.mem_singleton _)
    have hn_le_d : n ≤ d := ENat.natCast_le_natCast.mp (hn_le_ord.trans hord)
    rw [hspan_eq]
    exact Ideal.pow_le_pow_right hn_le_d
  intro x hx
  rw [Ideal.mem_span_singleton]
  induction g using UniqueFactorizationMonoid.induction_on_coprime with
  | h0 => exact absurd rfl hg
  | h1 hu => exact hu.dvd
  | @hpr p k hp =>
    rcases eq_or_ne k 0 with rfl | hk0
    · rw [pow_zero]; exact one_dvd x
    · have hp₀ : p ∈ nonZeroDivisors Λ := mem_nonZeroDivisors_of_ne_zero hp.ne_zero
      let 𝔭 : PrimeSpectrum Λ := ⟨Ideal.span {p}, (Ideal.span_singleton_prime hp.ne_zero).mpr hp⟩
      have _ : 𝔭.asIdeal.IsPrime := 𝔭.isPrime
      have h𝔭_ht : 𝔭.asIdeal.height = 1 :=
        Ideal.height_span_singleton_eq_one_of_mem_nonZeroDivisors hp₀ hp.not_isUnit
      have hxloc := hloc 𝔭 h𝔭_ht (Ideal.mem_map_of_mem _ hx)
      rw [IsLocalization.algebraMap_mem_map_algebraMap_iff 𝔭.asIdeal.primeCompl] at hxloc
      obtain ⟨s, hs, hsx⟩ := hxloc
      rw [Ideal.mem_span_singleton] at hsx
      have hs_ndvd : ¬ p ∣ s := by simpa [𝔭, Ideal.mem_span_singleton] using hs
      exact prime_pow_dvd_of_dvd_mul_left_aux hp hs_ndvd k hsx
  | @hcp u v huv ihu ihv =>
    have hu0 : u ≠ 0 := left_ne_zero_of_mul hg
    have hv0 : v ≠ 0 := right_ne_zero_of_mul hg
    have hu_dvd : u ∣ x := ihu hu0 (hchar.trans (Ideal.span_singleton_le_span_singleton.mpr
      (dvd_mul_right u v))) fun 𝔭 h𝔭 ↦ (hloc 𝔭 h𝔭).trans <|
      Ideal.map_mono (Ideal.span_singleton_le_span_singleton.mpr (dvd_mul_right u v))
    have hv_dvd : v ∣ x := ihv hv0 (hchar.trans (Ideal.span_singleton_le_span_singleton.mpr
      (dvd_mul_left v u))) fun 𝔭 h𝔭 ↦ (hloc 𝔭 h𝔭).trans <|
      Ideal.map_mono (Ideal.span_singleton_le_span_singleton.mpr (dvd_mul_left v u))
    exact huv.mul_dvd hu_dvd hv_dvd

/-- **Height-One Characteristic-Ideal Divisibility**: over a Noetherian UFD `Λ`, if for every
height-one prime `𝔭` containing `L_Eis ≠ 0` the localization `X_𝔭` surjects onto
`Λ_𝔭 ⧸ 𝔪_𝔭 ^ ord_𝔭(L_Eis)`, then `charIdeal Λ X ≤ Ideal.span {L_Eis}` and
`TauCeti.fittingIdeal Λ X 0 ≤ Ideal.span {L_Eis}`. -/
theorem charIdeal_le_span_of_heightOne_surjections {Λ X : Type*} [CommRing Λ] [IsDomain Λ]
    [IsNoetherianRing Λ] [UniqueFactorizationMonoid Λ]
    [AddCommGroup X] [Module Λ X] [Module.Finite Λ X] (hX : Module.IsTorsion Λ X)
    {L_Eis : Λ} (hL : L_Eis ≠ 0)
    (hsurj : ∀ (𝔭 : PrimeSpectrum Λ), 𝔭.asIdeal.height = 1 → L_Eis ∈ 𝔭.asIdeal →
      ∃ π : LocalizedModule 𝔭.asIdeal.primeCompl X →ₗ[Localization.AtPrime 𝔭.asIdeal]
        (Localization.AtPrime 𝔭.asIdeal ⧸
          maximalIdeal (Localization.AtPrime 𝔭.asIdeal) ^
            (TauCeti.Iwasawa.heightOneOrder 𝔭.asIdeal L_Eis).toNat),
        Function.Surjective π) :
    TauCeti.Iwasawa.charIdeal Λ X ≤ Ideal.span {L_Eis} ∧
      TauCeti.fittingIdeal Λ X 0 ≤ Ideal.span {L_Eis} := by
  have hchar : TauCeti.Iwasawa.charIdeal Λ X ≤ Ideal.span {L_Eis} := by
    rw [TauCeti.Iwasawa.charIdeal_le_span_singleton_iff_length hX hL]
    intro 𝔭 h𝔭
    by_cases hmem : L_Eis ∈ 𝔭.asIdeal
    · have _ : IsDiscreteValuationRing (Localization.AtPrime 𝔭.asIdeal) :=
        IsLocalization.AtPrime.isDiscreteValuationRing_of_height_eq_one h𝔭
          (Localization.AtPrime 𝔭.asIdeal)
      have hne_top : TauCeti.Iwasawa.heightOneOrder 𝔭.asIdeal L_Eis ≠ ⊤ := by
        rw [ne_eq, TauCeti.Iwasawa.heightOneOrder_eq_top_iff 𝔭.asIdeal]; exact hL
      obtain ⟨π, hπ⟩ := hsurj 𝔭 h𝔭 hmem
      have hlen := le_length_of_surjective_quotient_maximalIdeal_pow hπ
      rwa [ENat.natCast_toNat hne_top] at hlen
    · rw [(TauCeti.Iwasawa.heightOneOrder_eq_zero_iff 𝔭.asIdeal L_Eis).mpr hmem]
      exact bot_le
  exact ⟨hchar, fittingIdeal_zero_le_span_of_charIdeal_le_aux hX hL hchar⟩

/-- **End-to-End Height-One GMA Iwasawa Divisibility Theorem**: if at every height-one prime `𝔭`
dividing `L_Eis ≠ 0` a block GMA produces a Selmer module over
`Q_𝔭 = Λ_𝔭 ⧸ 𝔪_𝔭 ^ ord_𝔭(L_Eis)` with a surjection `B →ₗ Q_𝔭` and an `Λ_𝔭`-linear surjection
`X_𝔭 →ₗ Hom_{Q_𝔭}(Sel, Q_𝔭)`, then `charIdeal Λ X ≤ Ideal.span {L_Eis}` and
`TauCeti.fittingIdeal Λ X 0 ≤ Ideal.span {L_Eis}`. -/
theorem charIdeal_le_span_of_heightOne_gma_data.{u} {Λ X : Type*} [CommRing Λ] [IsDomain Λ]
    [IsNoetherianRing Λ] [UniqueFactorizationMonoid Λ]
    [AddCommGroup X] [Module Λ X] [Module.Finite Λ X] (hX : Module.IsTorsion Λ X)
    {L_Eis : Λ} (hL : L_Eis ≠ 0)
    (hgma : ∀ (𝔭 : PrimeSpectrum Λ), 𝔭.asIdeal.height = 1 → L_Eis ∈ 𝔭.asIdeal →
      let O := Localization.AtPrime 𝔭.asIdeal
      let m := (TauCeti.Iwasawa.heightOneOrder 𝔭.asIdeal L_Eis).toNat
      let Q := O ⧸ maximalIdeal O ^ m
      ∃ (R K G : Type u) (_ : CommRing R) (_ : CommRing K) (_ : Algebra R K)
        (_ : Algebra R Q) (_ : Group G)
        (d₁ d₂ : Type u) (_ : Fintype d₁) (_ : Fintype d₂)
        (_ : DecidableEq d₁) (_ : DecidableEq d₂) (_ : Nonempty d₁) (_ : Nonempty d₂)
        (B C : Submodule R K) (hBC : ∀ b ∈ B, ∀ c ∈ C, b * c ∈ Set.range (algebraMap R K))
        (hinj : Function.Injective (algebraMap R K))
        (I : Ideal R) (hI : reducibilityIdeal B C ≤ I) (hIQ : ∀ r ∈ I, algebraMap R Q r = 0)
        (ρ : G →* (blockGMA d₁ d₂ B C hBC)ˣ)
        (_ : Function.Surjective
          (MonoidAlgebra.lift R (blockGMA d₁ d₂ B C hBC) G
            ((Units.coeHom (blockGMA d₁ d₂ B C hBC)).comp ρ)))
        (V : Type u) (Hloc : V → Type u)
        (_ : ∀ v, AddCommMonoid (Hloc v)) (_ : ∀ v, Module Q (Hloc v))
        (loc : ∀ v : V,
          FirstCohomology G
            (BlockGMAAdjoint (blockGMADiagLeftRep hinj hI hIQ ρ)
              (blockGMADiagRightRep hinj hI hIQ ρ) Q) →ₗ[Q] Hloc v)
        (F : LinearSelmerStructure Q Hloc)
        (_ : ∀ (φ : B →ₗ[R] Q) (v : V),
          loc v (gmaCocycleClass Q hinj hI hIQ ρ φ) ∈ F.localCond v)
        (π : B →ₗ[R] Q) (_ : Function.Surjective π)
        (p : LocalizedModule 𝔭.asIdeal.primeCompl X →ₗ[O] (selmerModule loc F →ₗ[Q] Q)),
        Function.Surjective p) :
    TauCeti.Iwasawa.charIdeal Λ X ≤ Ideal.span {L_Eis} ∧
      TauCeti.fittingIdeal Λ X 0 ≤ Ideal.span {L_Eis} := by
  refine charIdeal_le_span_of_heightOne_surjections hX hL fun 𝔭 h𝔭 hmem ↦ ?_
  have _ : IsDiscreteValuationRing (Localization.AtPrime 𝔭.asIdeal) :=
    IsLocalization.AtPrime.isDiscreteValuationRing_of_height_eq_one h𝔭
      (Localization.AtPrime 𝔭.asIdeal)
  obtain ⟨R, K, G, _, _, _, _, _, d₁, d₂, _, _, _, _, _, _, B, C, hBC, hinj, I, hI, hIQ, ρ,
    hsurj, V, Hloc, _, _, loc, F, hpure, π, hπ, p, hp⟩ := hgma 𝔭 h𝔭 hmem
  obtain ⟨j, hj⟩ := exists_gma_quotient_embedding hinj hI hIQ ρ hsurj loc F hpure π hπ
  have hev := exists_linearMap_surjective_dual_of_dvr_maximalIdeal_pow_embedding
    (O := Localization.AtPrime 𝔭.asIdeal)
    (TauCeti.Iwasawa.heightOneOrder 𝔭.asIdeal L_Eis).toNat j hj
  exact ⟨((Module.Dual.eval _ (selmerModule loc F) (j 1)).restrictScalars
    (Localization.AtPrime 𝔭.asIdeal)).comp p, hev.comp hp⟩

end HeightOneIwasawa

/-! ### 4. Non-vacuity witnesses -/

section NonVacuityWitnesses

/-- Concrete DVR self-injectivity witness over the `p`-adic integers `ℤ_[p]`. -/
theorem module_baer_padicInt_quotient_pow (p : ℕ) [Fact p.Prime] (m : ℕ) :
    Module.Baer (ℤ_[p] ⧸ Ideal.span {(p : ℤ_[p]) ^ m})
      (ℤ_[p] ⧸ Ideal.span {(p : ℤ_[p]) ^ m}) :=
  module_baer_dvr_quotient_pow (PadicInt.irreducible_p (p := p)) m

private lemma dual_prod_finite_over_base {R : Type*} [CommRing R] (I : Ideal R) :
    Module.Finite R (((R ⧸ I) × (R ⧸ I)) →ₗ[R ⧸ I] (R ⧸ I)) := by
  let Q := R ⧸ I
  let φ : (Q × Q) →ₗ[Q] ((Q × Q) →ₗ[Q] Q) :=
    { toFun := fun v ↦ v.1 • LinearMap.fst Q Q Q + v.2 • LinearMap.snd Q Q Q
      map_add' := fun v₁ v₂ ↦ LinearMap.ext fun p ↦ by simp [add_mul]; ring
      map_smul' := fun r v ↦ LinearMap.ext fun p ↦ by simp; ring }
  have hφ : Function.Surjective φ := fun f ↦
    ⟨(f (1, 0), f (0, 1)), LinearMap.ext fun ⟨x, y⟩ ↦ by
      have hxy : (x, y) = x • (1, 0) + y • (0, 1) := by ext <;> simp
      have hf : f (x, y) = x • f (1, 0) + y • f (0, 1) := by
        rw [hxy, map_add, map_smul, map_smul]
      rw [hf]
      simp [φ, mul_comm]⟩
  exact Module.Finite.of_surjective (φ.restrictScalars R) hφ

/-- Concrete DVR dual-surjectivity and Fitting-ideal witness over `ℤ_[p]`: for `Q = ℤ_[p] ⧸ (p^m)`
and `N = Q × Q`, evaluation at `(1, 0)` is surjective on `Hom_Q(N, Q)` and
`TauCeti.fittingIdeal ℤ_[p] (N →ₗ[Q] Q) 0 ≤ Ideal.span {p ^ m}`. -/
theorem padicInt_dvr_fitting_witness (p : ℕ) [Fact p.Prime] (m : ℕ) :
    let Q := ℤ_[p] ⧸ Ideal.span {(p : ℤ_[p]) ^ m}
    Function.Surjective (Module.Dual.eval Q (Q × Q) (LinearMap.inl Q Q Q 1)) ∧
      ∃ _ : Module.Finite ℤ_[p] ((Q × Q) →ₗ[Q] Q),
        TauCeti.fittingIdeal ℤ_[p] ((Q × Q) →ₗ[Q] Q) 0 ≤ Ideal.span {(p : ℤ_[p]) ^ m} := by
  intro Q
  have hinj : Function.Injective (LinearMap.inl Q Q Q) := fun _ _ h ↦ congrArg Prod.fst h
  have hsurj := exists_linearMap_surjective_dual_of_dvr_pow_embedding
    (PadicInt.irreducible_p (p := p)) m (LinearMap.inl Q Q Q) hinj
  have hfin : Module.Finite ℤ_[p] ((Q × Q) →ₗ[Q] Q) :=
    dual_prod_finite_over_base (Ideal.span {(p : ℤ_[p]) ^ m})
  exact ⟨hsurj, hfin, fittingIdeal_zero_le_ideal_of_surjective_quotient
    (π := (Module.Dual.eval Q (Q × Q) (LinearMap.inl Q Q Q 1)).restrictScalars ℤ_[p]) hsurj⟩

/-- Concrete height-one divisibility witness over `ℤ` for `X = ℤ ⧸ (12)` and `L_Eis = 12`. -/
theorem int_quotient_twelve_heightOne_charIdeal_witness :
    Nontrivial (ℤ ⧸ Ideal.span {(12 : ℤ)}) ∧
      TauCeti.Iwasawa.charIdeal ℤ (ℤ ⧸ Ideal.span {(12 : ℤ)}) ≤ Ideal.span {(12 : ℤ)} ∧
      TauCeti.fittingIdeal ℤ (ℤ ⧸ Ideal.span {(12 : ℤ)}) 0 ≤ Ideal.span {(12 : ℤ)} := by
  have hnt : Nontrivial (ℤ ⧸ Ideal.span {(12 : ℤ)}) := by
    rw [Submodule.Quotient.nontrivial_iff]
    intro htop
    obtain ⟨k, hk⟩ := Ideal.mem_span_singleton.mp (htop ▸ Submodule.mem_top (x := (1 : ℤ)))
    omega
  have htor : Module.IsTorsion ℤ (ℤ ⧸ Ideal.span {(12 : ℤ)}) := fun x ↦ by
    refine ⟨⟨(12 : ℤ), mem_nonZeroDivisors_of_ne_zero (by decide)⟩, ?_⟩
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr ⟨a, rfl⟩)
  refine ⟨hnt, charIdeal_le_span_of_heightOne_surjections htor (L_Eis := (12 : ℤ)) (by decide)
    fun 𝔭 h𝔭 _ ↦ ?_⟩
  have _ : IsDiscreteValuationRing (Localization.AtPrime 𝔭.asIdeal) :=
    IsLocalization.AtPrime.isDiscreteValuationRing_of_height_eq_one h𝔭
      (Localization.AtPrime 𝔭.asIdeal)
  let O := Localization.AtPrime 𝔭.asIdeal
  let S := 𝔭.asIdeal.primeCompl
  let m := (TauCeti.Iwasawa.heightOneOrder 𝔭.asIdeal (12 : ℤ)).toNat
  let Q := O ⧸ maximalIdeal O ^ m
  let mkQ : O →+* Q := Ideal.Quotient.mk (maximalIdeal O ^ m)
  have hne_top : TauCeti.Iwasawa.heightOneOrder 𝔭.asIdeal (12 : ℤ) ≠ ⊤ := by
    rw [ne_eq, TauCeti.Iwasawa.heightOneOrder_eq_top_iff 𝔭.asIdeal]; decide
  have hm_mem : algebraMap ℤ O 12 ∈ maximalIdeal O ^ m := by
    rw [← TauCeti.Iwasawa.le_heightOneOrder_iff, ENat.natCast_toNat hne_top]
  let φ : (ℤ ⧸ Ideal.span {(12 : ℤ)}) →+* Q :=
    Ideal.Quotient.lift (Ideal.span {(12 : ℤ)}) (mkQ.comp (algebraMap ℤ O)) (fun a ha ↦ by
      obtain ⟨k, rfl⟩ := Ideal.mem_span_singleton.mp ha
      change mkQ (algebraMap ℤ O (12 * k)) = 0
      rw [map_mul, Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.mul_mem_right _ _ hm_mem)
  have hφ_smul (a : ℤ) (x : ℤ ⧸ Ideal.span {(12 : ℤ)}) :
      φ (a • x) = mkQ (algebraMap ℤ O a) * φ x := by
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective x
    change φ (Ideal.Quotient.mk _ (a * b)) = _
    simp only [φ, Ideal.Quotient.lift_mk, RingHom.comp_apply, map_mul]
  have hφ_smulS (s : S) (x : ℤ ⧸ Ideal.span {(12 : ℤ)}) :
      φ (s • x) = mkQ (algebraMap ℤ O s) * φ x := by
    rw [Submonoid.smul_def, hφ_smul]
  let invO (s : S) : O := ↑(IsLocalization.map_units O s).unit⁻¹
  have hinv_mul (s : S) : invO s * algebraMap ℤ O s = 1 :=
    (IsLocalization.map_units O s).val_inv_mul
  let toFun : LocalizedModule S (ℤ ⧸ Ideal.span {(12 : ℤ)}) → Q :=
    fun z ↦ z.liftOn (fun p ↦ mkQ (invO p.2) * φ p.1) (fun p₁ p₂ h ↦ by
      obtain ⟨u, hu⟩ := h
      have hφu := congrArg φ hu
      simp only [hφ_smulS] at hφu
      have h1 : mkQ (invO u) * (mkQ (invO p₁.2) * (mkQ (invO p₂.2) *
          (mkQ (algebraMap ℤ O u) * (mkQ (algebraMap ℤ O p₂.2) * φ p₁.1)))) =
          mkQ (invO u) * (mkQ (invO p₁.2) * (mkQ (invO p₂.2) *
          (mkQ (algebraMap ℤ O u) * (mkQ (algebraMap ℤ O p₁.2) * φ p₂.1)))) :=
        congrArg (fun t ↦ mkQ (invO u) * (mkQ (invO p₁.2) * (mkQ (invO p₂.2) * t))) hφu
      have cancel (s : S) : mkQ (invO s) * mkQ (algebraMap ℤ O s) = 1 := by
        rw [← map_mul, hinv_mul, map_one]
      calc
        mkQ (invO p₁.2) * φ p₁.1
            = (mkQ (invO u) * mkQ (algebraMap ℤ O u)) *
                (mkQ (invO p₂.2) * mkQ (algebraMap ℤ O p₂.2)) *
                (mkQ (invO p₁.2) * φ p₁.1) := by rw [cancel u, cancel p₂.2, one_mul, one_mul]
        _ = mkQ (invO u) * (mkQ (invO p₁.2) * (mkQ (invO p₂.2) *
              (mkQ (algebraMap ℤ O u) * (mkQ (algebraMap ℤ O p₂.2) * φ p₁.1)))) := by ring
        _ = mkQ (invO u) * (mkQ (invO p₁.2) * (mkQ (invO p₂.2) *
              (mkQ (algebraMap ℤ O u) * (mkQ (algebraMap ℤ O p₁.2) * φ p₂.1)))) := h1
        _ = (mkQ (invO u) * mkQ (algebraMap ℤ O u)) *
              (mkQ (invO p₁.2) * mkQ (algebraMap ℤ O p₁.2)) *
              (mkQ (invO p₂.2) * φ p₂.1) := by ring
        _ = mkQ (invO p₂.2) * φ p₂.1 := by rw [cancel u, cancel p₁.2, one_mul, one_mul])
  have hinv_prod (s₁ s₂ : S) : invO (s₁ * s₂) = invO s₁ * invO s₂ := by
    apply (IsLocalization.map_units O (s₁ * s₂)).mul_right_cancel
    rw [hinv_mul]
    symm
    calc
      invO s₁ * invO s₂ * algebraMap ℤ O (s₁ * s₂ : S)
          = (invO s₁ * algebraMap ℤ O s₁) * (invO s₂ * algebraMap ℤ O s₂) := by
            rw [Submonoid.coe_mul, map_mul]; ring
      _ = 1 := by rw [hinv_mul, hinv_mul, one_mul]
  have hmk_eq (a : ℤ) (s : S) : Localization.mk a s = algebraMap ℤ O a * invO s := by
    apply (IsLocalization.map_units O s).mul_right_cancel
    rw [mul_assoc, hinv_mul, mul_one, Localization.mk_eq_mk', mul_comm]
    exact IsLocalization.mk'_spec' O a s
  let e : LocalizedModule S (ℤ ⧸ Ideal.span {(12 : ℤ)}) →ₗ[O] Q :=
    { toFun := toFun
      map_add' := fun z₁ z₂ ↦ by
        induction z₁ using LocalizedModule.induction_on with | h x₁ s₁ =>
        induction z₂ using LocalizedModule.induction_on with | h x₂ s₂ =>
        rw [LocalizedModule.mk_add_mk]
        change mkQ (invO (s₁ * s₂)) * φ (s₂ • x₁ + s₁ • x₂) =
          mkQ (invO s₁) * φ x₁ + mkQ (invO s₂) * φ x₂
        rw [hinv_prod, map_mul, map_add, hφ_smulS, hφ_smulS]
        have c1 : mkQ (invO s₁) * mkQ (algebraMap ℤ O s₁) = 1 := by
          rw [← map_mul, hinv_mul, map_one]
        have c2 : mkQ (invO s₂) * mkQ (algebraMap ℤ O s₂) = 1 := by
          rw [← map_mul, hinv_mul, map_one]
        calc
          mkQ (invO s₁) * mkQ (invO s₂) *
              (mkQ (algebraMap ℤ O s₂) * φ x₁ + mkQ (algebraMap ℤ O s₁) * φ x₂)
              = mkQ (invO s₁) * (mkQ (invO s₂) * mkQ (algebraMap ℤ O s₂)) * φ x₁ +
                  mkQ (invO s₂) * (mkQ (invO s₁) * mkQ (algebraMap ℤ O s₁)) * φ x₂ := by ring
          _ = mkQ (invO s₁) * φ x₁ + mkQ (invO s₂) * φ x₂ := by rw [c1, c2, mul_one, mul_one]
      map_smul' := fun r z ↦ by
        induction r using Localization.induction_on with | H rs =>
        obtain ⟨a, t⟩ := rs
        induction z using LocalizedModule.induction_on with | h x s =>
        rw [LocalizedModule.mk_smul_mk, RingHom.id_apply]
        change mkQ (invO (t * s)) * φ (a • x) =
          mkQ (Localization.mk a t) * (mkQ (invO s) * φ x)
        rw [hinv_prod, hmk_eq, map_mul, map_mul, hφ_smul]; ring }
  refine ⟨e, fun y ↦ ?_⟩
  obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective y
  induction z using Localization.induction_on with | H rs =>
  obtain ⟨a, s⟩ := rs
  refine ⟨LocalizedModule.mk (Ideal.Quotient.mk (Ideal.span {(12 : ℤ)}) a) s, ?_⟩
  change mkQ (invO s) * mkQ (algebraMap ℤ O a) = mkQ (Localization.mk a s)
  rw [hmk_eq, map_mul, mul_comm]

end NonVacuityWitnesses

end NumberTheory.CrystallineGMASelmerFitting
