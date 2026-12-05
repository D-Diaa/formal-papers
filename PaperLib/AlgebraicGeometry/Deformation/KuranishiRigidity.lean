module

public import Mathlib.RingTheory.DualNumber
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import TauCeti.LinearAlgebra.Eigenspace.Involution

import Mathlib.LinearAlgebra.Dual.Lemmas
import TauCeti.Algebra.DualNumber.Basic
import TauCeti.RingTheory.Ideal.Cotangent.Basic

/-!
# Pointed Kuranishi Germs, Zero-Dimensional Tensor Products, and Equivariant Rigidity

This module develops local commutative-algebraic, homological, and representation-theoretic
rigidity criteria underlying pointed Kuranishi deformation germs over a field $K$:

1. **Pointed local $K$-algebras and Nakayama Kuranishi rigidity** (`IsLocalRing`):
   surjectivity and kernel of $K$-algebra augmentations $\varepsilon : R \to_K K$, the canonical
   residue-field isomorphism `ResidueField R ≃ₐ[K] K`, first-order classifying homomorphisms into
   `DualNumber K`, finite-dimensionality and rank equality under a Kuranishi tangent identification
   $\kappa : (\mathfrak{m}_R / \mathfrak{m}_R^2)^\vee \simeq_K H_1$, the four-way Nakayama rigidity
   equivalence (`List.TFAE`), equivalence of zero Krull dimension and vanishing $H_1$ on regular
   local rings, and separation of local vs infinitesimal rigidity on `DualNumber K`.
2. **Zero-dimensional pointed local tensor products** (`TauCeti.Deformation`):
   elementwise nilpotency characterization of zero-dimensional local rings, maximal-ideal and
   augmentation-kernel formulas on $R_1 \otimes_K R_2$, locality and zero Krull dimension of
   $R_1 \otimes_K R_2$ for nilpotent pointed local germs, slice retractions `pointedTensorFst` and
   `pointedTensorSnd`, the $K$-linear cotangent decomposition `pointedTensorCotangentLinearEquiv`,
   and the `DualNumber K ⊗[K] DualNumber K` cotangent rank-$2$ witness.
3. **Tangent–normal duality, involution $\pm 1$-eigenspaces, and Reynolds splittings**
   (`LinearMap`, `Module.End`, `DistribMulAction`): exactness duality `Surjective g ↔ Injective e`
   in four-term module sequences, canonical $R$-linear decomposition into `Module.End.eigenspace`
   at $+1$ and $-1$ for module involutions when $2 \in R^\times$ (bridged to
   `Module.End.eigenProjOfInvolutive`), and finite-group Reynolds averaging projectors splitting
   $W \simeq_R W^G \times \ker(\pi_G)$ when $|G| \in R^\times$.

## Main declarations

* `IsLocalRing.instIsScalarTowerResidueFieldCotangentSpaceOfAlgebra`,
  `IsLocalRing.surjective_pointedAugmentation`, `IsLocalRing.ker_pointedAugmentation`,
  `IsLocalRing.sub_algebraMap_pointedAugmentation_mem_maximalIdeal`,
  `IsLocalRing.pointedResidueFieldAlgEquiv`,
  `IsLocalRing.finrank_cotangentSpace_eq_of_pointedAugmentation`,
  `IsLocalRing.pointedDualNumberHom`,
  `IsLocalRing.maximalIdeal_eq_bot_iff_bijective_pointedAugmentation`,
  `IsLocalRing.finite_cotangentSpace_of_pointedAugmentation`,
  `IsLocalRing.finite_of_kuranishiEquiv`,
  `IsLocalRing.finrank_cotangentSpace_eq_finrank_of_kuranishiEquiv`,
  `IsLocalRing.tfae_subsingleton_of_kuranishiEquiv`,
  `IsLocalRing.subsingleton_iff_maximalIdeal_eq_bot_of_kuranishiEquiv`,
  `IsLocalRing.subsingleton_iff_bijective_of_kuranishiEquiv`,
  `IsLocalRing.subsingleton_iff_forall_dualNumberHom_eq_zero_of_kuranishiEquiv`,
  `IsLocalRing.maximalIdeal_eq_bot_iff_forall_dualNumberHom_eq_zero`,
  `IsLocalRing.bijective_pointedAugmentation_iff_forall_dualNumberHom_eq_zero`,
  `IsLocalRing.ringKrullDim_eq_zero_iff_subsingleton_of_kuranishiEquiv`,
  `IsLocalRing.ringKrullDim_dualNumber`, `IsLocalRing.finrank_cotangentSpace_dualNumber`,
  `IsLocalRing.nontrivial_cotangentSpace_dualNumber`.
* `TauCeti.Deformation.ringKrullDim_eq_zero_iff_forall_mem_maximalIdeal_isNilpotent`,
  `TauCeti.Deformation.pointedTensorFst`, `TauCeti.Deformation.pointedTensorSnd`,
  `TauCeti.Deformation.maximalIdeal_tensorProduct_eq_ker`,
  `TauCeti.Deformation.maximalIdeal_le_comap_pointedTensorFst`,
  `TauCeti.Deformation.maximalIdeal_le_comap_pointedTensorSnd`,
  `TauCeti.Deformation.ker_productLeftAlgHom_eq_sup`,
  `TauCeti.Deformation.isLocalRing_tensorProduct`,
  `TauCeti.Deformation.ringKrullDim_tensorProduct_eq_zero`,
  `TauCeti.Deformation.maximalIdeal_le_comap_includeLeft`,
  `TauCeti.Deformation.maximalIdeal_le_comap_includeRight`,
  `TauCeti.Deformation.pointedTensorCotangentLinearEquiv`,
  `TauCeti.Deformation.instIsLocalRingTensorProductDualNumber`,
  `TauCeti.Deformation.finrank_cotangentSpace_tensorProduct_dualNumber`.
* `LinearMap.surjective_iff_injective_of_exact`,
  `LinearMap.exact_surjective_and_nonSurjective_int_witnesses`.
* `Module.End.smul_add_mem_eigenspace_one`, `Module.End.smul_sub_mem_eigenspace_neg_one`,
  `Module.End.involutionEigenspaceLinearEquiv`,
  `Module.End.fst_involutionEigenspaceLinearEquiv_eq_eigenProjOfInvolutive`,
  `Module.End.snd_involutionEigenspaceLinearEquiv_eq_eigenProjOfInvolutive`,
  `Module.End.nontrivial_eigenspace_one_and_neg_one_prodComm_rat`.
* `DomMulAct.instFintype`, `DomMulAct.card_eq`, `DistribMulAction.fixedSubmodule`,
  `DistribMulAction.reynoldsProj`, `DistribMulAction.smul_reynoldsProj_apply`,
  `DistribMulAction.reynoldsProj_smul`, `DistribMulAction.reynoldsProj_mem_fixedSubmodule`,
  `DistribMulAction.reynoldsProj_apply_of_mem_fixedSubmodule`, `DistribMulAction.reynoldsProj_idem`,
  `DistribMulAction.range_reynoldsProj_eq_fixedSubmodule`,
  `DistribMulAction.sub_reynoldsProj_mem_ker`, `DistribMulAction.reynoldsSplittingLinearEquiv`,
  `DistribMulAction.subsingleton_fixedSubmodule_iff_reynoldsProj_eq_zero`,
  `DistribMulAction.subsingleton_fixedSubmodule_units_int_rat`,
  `DistribMulAction.not_subsingleton_fixedSubmodule_domMulAct_units_int_rat`.
-/

@[expose] public section

open scoped TensorProduct

namespace IsLocalRing
/-- Scalar-tower compatibility between a commutative ring $S$ and `ResidueField R` on
`CotangentSpace R` for any commutative local $S$-algebra $R$. -/
instance instIsScalarTowerResidueFieldCotangentSpaceOfAlgebra (S R : Type*) [CommRing S]
    [CommRing R] [IsLocalRing R] [Algebra S R] :
    IsScalarTower S (ResidueField R) (CotangentSpace R) where
  smul_assoc s x ω := by
    rw [← IsScalarTower.algebraMap_smul R s x, ← IsScalarTower.algebraMap_smul R s (x • ω),
      smul_assoc]

/-- Every $K$-algebra augmentation $\varepsilon : R \to_K K$ from a commutative semiring $R$ onto a
field $K$ is surjective. -/
theorem surjective_pointedAugmentation {K R : Type*} [Field K] [CommSemiring R] [Algebra K R]
    (ε : R →ₐ[K] K) : Function.Surjective ε := fun c ↦ ⟨algebraMap K R c, ε.commutes c⟩

section PointedAugmentation
variable {K R : Type*} [Field K] [CommRing R] [IsLocalRing R] [Algebra K R]
/-- For a commutative local $K$-algebra $R$ over a field $K$ with augmentation
$\varepsilon : R \to_K K$, $\ker(\varepsilon) = \mathfrak{m}_R$. -/
theorem ker_pointedAugmentation (ε : R →ₐ[K] K) : RingHom.ker ε.toRingHom = maximalIdeal R :=
  ker_eq_maximalIdeal ε.toRingHom (surjective_pointedAugmentation ε)

/-- Characterization of membership in `maximalIdeal R` via vanishing of a pointed
augmentation $\varepsilon : R \to_K K$. -/
@[simp, grind =] theorem pointedAugmentation_eq_zero_iff (ε : R →ₐ[K] K) {r : R} :
    ε r = 0 ↔ r ∈ maximalIdeal R := by
  rw [← RingHom.mem_ker]; exact SetLike.ext_iff.mp (ker_pointedAugmentation ε) r

/-- For a commutative local $K$-algebra $R$ over a field $K$ with augmentation
$\varepsilon : R \to_K K$, $r - \varepsilon(r) \cdot 1_R$ lies in `maximalIdeal R` for all $r$. -/
theorem sub_algebraMap_pointedAugmentation_mem_maximalIdeal (ε : R →ₐ[K] K) (r : R) :
    r - algebraMap K R (ε r) ∈ maximalIdeal R := by
  rw [← pointedAugmentation_eq_zero_iff ε, map_sub, ε.commutes, Algebra.algebraMap_self,
    RingHom.id_apply, sub_self]

/-- Canonical $K$-algebra isomorphism `ResidueField R ≃ₐ[K] K` induced by $\varepsilon$. -/
noncomputable def pointedResidueFieldAlgEquiv (ε : R →ₐ[K] K) : ResidueField R ≃ₐ[K] K :=
  (Ideal.quotientEquivAlgOfEq K (ker_pointedAugmentation ε).symm).trans
    (Ideal.quotientKerAlgEquivOfSurjective (surjective_pointedAugmentation ε))

/-- Definitional formula for `pointedResidueFieldAlgEquiv`. -/
theorem pointedResidueFieldAlgEquiv_def (ε : R →ₐ[K] K) : pointedResidueFieldAlgEquiv ε =
    (Ideal.quotientEquivAlgOfEq K (ker_pointedAugmentation ε).symm).trans
      (Ideal.quotientKerAlgEquivOfSurjective (surjective_pointedAugmentation ε)) := rfl

/-- Applying `pointedResidueFieldAlgEquiv ε` to `residue R r` yields `ε r`. -/
@[simp, grind =] theorem pointedResidueFieldAlgEquiv_residue (ε : R →ₐ[K] K) (r : R) :
    pointedResidueFieldAlgEquiv ε (residue R r) = ε r :=
  Ideal.quotientKerAlgEquivOfSurjective_mk (surjective_pointedAugmentation ε) r

/-- The inverse of `pointedResidueFieldAlgEquiv ε` agrees with `algebraMap K (ResidueField R)`. -/
@[simp, grind =] theorem pointedResidueFieldAlgEquiv_symm_apply (ε : R →ₐ[K] K) (c : K) :
    (pointedResidueFieldAlgEquiv ε).symm c = algebraMap K (ResidueField R) c := by
  apply (pointedResidueFieldAlgEquiv ε).injective
  rw [AlgEquiv.apply_symm_apply, IsScalarTower.algebraMap_apply K R (ResidueField R),
    ResidueField.algebraMap_eq, pointedResidueFieldAlgEquiv_residue, ε.commutes,
    Algebra.algebraMap_self, RingHom.id_apply]

/-- On a commutative local $K$-algebra $R$ over a field $K$ with augmentation $\varepsilon$, the
$K$-dimension of `CotangentSpace R` equals its dimension over `ResidueField R`. -/
theorem finrank_cotangentSpace_eq_of_pointedAugmentation (ε : R →ₐ[K] K) :
    Module.finrank K (CotangentSpace R) = Module.finrank (ResidueField R) (CotangentSpace R) := by
  have h := lift_rank_eq_of_equiv_equiv (R' := ResidueField R) (M' := CotangentSpace R)
    (pointedResidueFieldAlgEquiv ε).symm.toRingEquiv (AddEquiv.refl (CotangentSpace R))
    (pointedResidueFieldAlgEquiv ε).symm.bijective fun c ω ↦ by
      change c • ω = (pointedResidueFieldAlgEquiv ε).symm c • ω
      rw [pointedResidueFieldAlgEquiv_symm_apply, IsScalarTower.algebraMap_smul]
  rw [Module.finrank, Module.finrank, ← Cardinal.toNat_lift, h, Cardinal.toNat_lift]

/-- First-order classifying $K$-algebra homomorphism $R \to_K K[\varepsilon]$ sending
$r \mapsto \varepsilon(r) + \ell(\overline{r - \varepsilon(r)})\varepsilon$. -/
noncomputable def pointedDualNumberHom (ε : R →ₐ[K] K) (ℓ : CotangentSpace R →ₗ[K] K) :
    R →ₐ[K] DualNumber K where
  toFun r := TrivSqZeroExt.inl (ε r) + TrivSqZeroExt.inr (ℓ ((maximalIdeal R).toCotangent
    ⟨r - algebraMap K R (ε r), sub_algebraMap_pointedAugmentation_mem_maximalIdeal ε r⟩))
  map_one' := TrivSqZeroExt.ext (by simp) <| by
    simp only [TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr, zero_add,
      TrivSqZeroExt.snd_one]
    rw [((maximalIdeal R).toCotangent_eq_zero _).mpr (by simp), map_zero]
  map_zero' := TrivSqZeroExt.ext (by simp) <| by
    simp only [TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr, zero_add,
      TrivSqZeroExt.snd_zero]
    rw [((maximalIdeal R).toCotangent_eq_zero _).mpr (by simp), map_zero]
  map_add' r s := by
    have hadd : (⟨r + s - algebraMap K R (ε (r + s)),
        sub_algebraMap_pointedAugmentation_mem_maximalIdeal ε (r + s)⟩ : maximalIdeal R) =
      ⟨r - algebraMap K R (ε r), sub_algebraMap_pointedAugmentation_mem_maximalIdeal ε r⟩ +
        ⟨s - algebraMap K R (ε s), sub_algebraMap_pointedAugmentation_mem_maximalIdeal ε s⟩ := by
      ext; simp [map_add]; ring
    refine TrivSqZeroExt.ext (by simp [map_add]) ?_
    simp only [TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr, zero_add]
    rw [hadd, map_add, map_add]
  map_mul' r s := by
    let mr : maximalIdeal R :=
      ⟨r - algebraMap K R (ε r), sub_algebraMap_pointedAugmentation_mem_maximalIdeal ε r⟩
    let ms : maximalIdeal R :=
      ⟨s - algebraMap K R (ε s), sub_algebraMap_pointedAugmentation_mem_maximalIdeal ε s⟩
    have hcot : (maximalIdeal R).toCotangent ⟨r * s - algebraMap K R (ε (r * s)),
        sub_algebraMap_pointedAugmentation_mem_maximalIdeal ε (r * s)⟩ =
        ε s • (maximalIdeal R).toCotangent mr + ε r • (maximalIdeal R).toCotangent ms := by
      rw [← IsScalarTower.algebraMap_smul R (ε s), ← IsScalarTower.algebraMap_smul R (ε r),
        ← map_smul, ← map_smul, ← map_add, Ideal.toCotangent_eq]
      simp only [Submodule.coe_add, Submodule.coe_smul_of_tower, smul_eq_mul]
      have hd : (r * s - algebraMap K R (ε (r * s))) -
          (algebraMap K R (ε s) * mr.1 + algebraMap K R (ε r) * ms.1) = mr.1 * ms.1 := by
        rw [map_mul, map_mul]; dsimp only [mr, ms]; ring
      rw [hd, pow_two]; exact Submodule.mul_mem_mul mr.2 ms.2
    refine TrivSqZeroExt.ext (by simp) ?_
    simp only [TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr, add_zero,
      TrivSqZeroExt.snd_mul, TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr,
      zero_add, smul_eq_mul, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op]
    rw [hcot, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]; dsimp only [mr, ms]; ring
  commutes' c := TrivSqZeroExt.ext (by simp [TrivSqZeroExt.algebraMap_eq_inl]) <| by
    simp only [TrivSqZeroExt.algebraMap_eq_inl, TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl,
      TrivSqZeroExt.snd_inr, zero_add]
    rw [((maximalIdeal R).toCotangent_eq_zero _).mpr (by simp), map_zero]

/-- Definitional formula for `pointedDualNumberHom`. -/
theorem pointedDualNumberHom_def (ε : R →ₐ[K] K) (ℓ : CotangentSpace R →ₗ[K] K) (r : R) :
    pointedDualNumberHom ε ℓ r = TrivSqZeroExt.inl (ε r) + TrivSqZeroExt.inr (ℓ
      ((maximalIdeal R).toCotangent ⟨r - algebraMap K R (ε r),
        sub_algebraMap_pointedAugmentation_mem_maximalIdeal ε r⟩)) := rfl

/-- The constant component of `pointedDualNumberHom ε ℓ r` is `ε r`. -/
@[simp, grind =] theorem fst_pointedDualNumberHom (ε : R →ₐ[K] K) (ℓ : CotangentSpace R →ₗ[K] K)
    (r : R) : (pointedDualNumberHom ε ℓ r).fst = ε r := by simp [pointedDualNumberHom_def]

/-- The dual-number $\varepsilon$-component of `pointedDualNumberHom ε ℓ r`. -/
@[simp, grind =] theorem snd_pointedDualNumberHom (ε : R →ₐ[K] K) (ℓ : CotangentSpace R →ₗ[K] K)
    (r : R) : (pointedDualNumberHom ε ℓ r).snd = ℓ ((maximalIdeal R).toCotangent
      ⟨r - algebraMap K R (ε r), sub_algebraMap_pointedAugmentation_mem_maximalIdeal ε r⟩) := by
  simp [pointedDualNumberHom_def]

/-- Evaluation of `pointedDualNumberHom ε ℓ` on an element of `maximalIdeal R`. -/
@[simp, grind =] theorem pointedDualNumberHom_apply_of_mem_maximalIdeal (ε : R →ₐ[K] K)
    (ℓ : CotangentSpace R →ₗ[K] K) {m : R} (hm : m ∈ maximalIdeal R) :
    pointedDualNumberHom ε ℓ m = TrivSqZeroExt.inr (ℓ ((maximalIdeal R).toCotangent ⟨m, hm⟩)) := by
  have hm0 : ε m = 0 := (pointedAugmentation_eq_zero_iff ε).mpr hm; ext <;> simp [hm0]

/-- Composing `pointedDualNumberHom ε ℓ` with the constant-term projection recovers `ε`. -/
@[simp, grind =] theorem fstHom_comp_pointedDualNumberHom (ε : R →ₐ[K] K)
    (ℓ : CotangentSpace R →ₗ[K] K) :
    (TrivSqZeroExt.fstHom K K K).comp (pointedDualNumberHom ε ℓ) = ε :=
  AlgHom.ext (fst_pointedDualNumberHom ε ℓ)

/-- On a commutative local $K$-algebra $R$ over a field $K$ with augmentation $\varepsilon$,
`maximalIdeal R = ⊥` holds if and only if $\varepsilon$ is bijective. -/
theorem maximalIdeal_eq_bot_iff_bijective_pointedAugmentation (ε : R →ₐ[K] K) :
    maximalIdeal R = ⊥ ↔ Function.Bijective ε := by
  rw [← ker_pointedAugmentation ε, ← RingHom.injective_iff_ker_eq_bot, AlgHom.toRingHom_eq_coe,
    RingHom.coe_coe]
  exact ⟨fun hinj ↦ ⟨hinj, surjective_pointedAugmentation ε⟩, fun hbij ↦ hbij.1⟩
end PointedAugmentation

section NakayamaRigidity
variable {K R H1 : Type*} [Field K] [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
  [Algebra K R] [AddCommGroup H1] [Module K H1]
/-- Over a Noetherian pointed local $K$-algebra $(R, \varepsilon)$, `CotangentSpace R` is
finite-dimensional over $K$. -/
theorem finite_cotangentSpace_of_pointedAugmentation (ε : R →ₐ[K] K) :
    Module.Finite K (CotangentSpace R) :=
  have : Module.Finite K (RingHom.ker ε.toRingHom).Cotangent :=
    AlgHom.finite_cotangent_ker ε (surjective_pointedAugmentation ε)
  Module.Finite.equiv
    ((Ideal.Cotangent.equivOfEq _ _ (ker_pointedAugmentation ε)).restrictScalars K)

/-- Under a Kuranishi tangent identification $\kappa$ on a Noetherian pointed local $K$-algebra
$(R, \varepsilon)$, $H_1$ is finite-dimensional over $K$. -/
theorem finite_of_kuranishiEquiv (ε : R →ₐ[K] K)
    (κ : Module.Dual K (CotangentSpace R) ≃ₗ[K] H1) : Module.Finite K H1 :=
  have := finite_cotangentSpace_of_pointedAugmentation ε; Module.Finite.equiv κ

/-- Under a Kuranishi tangent identification $\kappa$ on a Noetherian pointed local $K$-algebra
$(R, \varepsilon)$, `Module.finrank K (CotangentSpace R)` equals `Module.finrank K H1`. -/
theorem finrank_cotangentSpace_eq_finrank_of_kuranishiEquiv (ε : R →ₐ[K] K)
    (κ : Module.Dual K (CotangentSpace R) ≃ₗ[K] H1) :
    Module.finrank K (CotangentSpace R) = Module.finrank K H1 := by
  have := finite_cotangentSpace_of_pointedAugmentation ε
  rw [← Subspace.dual_finrank_eq, κ.finrank_eq]

/-- Four-way Nakayama Kuranishi rigidity equivalences on a Noetherian pointed local $K$-algebra
$(R, \varepsilon)$ equipped with a tangent identification $\kappa$. -/
theorem tfae_subsingleton_of_kuranishiEquiv (ε : R →ₐ[K] K)
    (κ : Module.Dual K (CotangentSpace R) ≃ₗ[K] H1) :
    List.TFAE [Subsingleton H1, maximalIdeal R = ⊥, Function.Bijective ε,
      ∀ φ : R →ₐ[K] DualNumber K,
        (TrivSqZeroExt.fstHom K K K).comp φ = ε → ∀ m ∈ maximalIdeal R, φ m = 0] := by
  tfae_have 1 → 2 := fun hsub ↦ isField_iff_maximalIdeal_eq.mp
    (subsingleton_cotangentSpace_iff.mp
      ((Module.subsingleton_dual_iff K).mp (κ.toEquiv.subsingleton_congr.mpr hsub)))
  tfae_have 2 → 3 := (maximalIdeal_eq_bot_iff_bijective_pointedAugmentation ε).mp
  tfae_have 3 → 2 := (maximalIdeal_eq_bot_iff_bijective_pointedAugmentation ε).mpr
  tfae_have 2 → 4 := by rintro hbot φ - m hm; rw [hbot, Ideal.mem_bot] at hm; rw [hm, map_zero]
  tfae_have 4 → 1 := fun hall ↦ κ.symm.subsingleton_congr.mpr ⟨fun ℓ₁ ℓ₂ ↦ LinearMap.ext fun ω ↦ by
    obtain ⟨⟨m, hm⟩, rfl⟩ := (maximalIdeal R).toCotangent_surjective ω
    have h₁ := congrArg TrivSqZeroExt.snd
      (hall (pointedDualNumberHom ε ℓ₁) (fstHom_comp_pointedDualNumberHom ε ℓ₁) m hm)
    have h₂ := congrArg TrivSqZeroExt.snd
      (hall (pointedDualNumberHom ε ℓ₂) (fstHom_comp_pointedDualNumberHom ε ℓ₂) m hm)
    simp only [pointedDualNumberHom_apply_of_mem_maximalIdeal ε _ hm, TrivSqZeroExt.snd_inr,
      TrivSqZeroExt.snd_zero] at h₁ h₂
    exact h₁.trans h₂.symm⟩
  tfae_finish

/-- Under a Kuranishi tangent identification $\kappa$ on a Noetherian pointed local $K$-algebra
$(R, \varepsilon)$, $H_1$ is a subsingleton if and only if `maximalIdeal R = ⊥`. -/
theorem subsingleton_iff_maximalIdeal_eq_bot_of_kuranishiEquiv (ε : R →ₐ[K] K)
    (κ : Module.Dual K (CotangentSpace R) ≃ₗ[K] H1) : Subsingleton H1 ↔ maximalIdeal R = ⊥ :=
  (tfae_subsingleton_of_kuranishiEquiv ε κ).out 1 2

/-- Under a Kuranishi tangent identification $\kappa$ on a Noetherian pointed local $K$-algebra
$(R, \varepsilon)$, $H_1$ is a subsingleton if and only if $\varepsilon$ is bijective. -/
theorem subsingleton_iff_bijective_of_kuranishiEquiv (ε : R →ₐ[K] K)
    (κ : Module.Dual K (CotangentSpace R) ≃ₗ[K] H1) : Subsingleton H1 ↔ Function.Bijective ε :=
  (tfae_subsingleton_of_kuranishiEquiv ε κ).out 1 3

/-- Under a Kuranishi tangent identification $\kappa$ on a Noetherian pointed local $K$-algebra
$(R, \varepsilon)$, $H_1$ is a subsingleton if and only if every augmented $K$-algebra map
$R \to_K K[\varepsilon]$ vanishes on `maximalIdeal R`. -/
theorem subsingleton_iff_forall_dualNumberHom_eq_zero_of_kuranishiEquiv (ε : R →ₐ[K] K)
    (κ : Module.Dual K (CotangentSpace R) ≃ₗ[K] H1) : Subsingleton H1 ↔
      ∀ φ : R →ₐ[K] DualNumber K,
        (TrivSqZeroExt.fstHom K K K).comp φ = ε → ∀ m ∈ maximalIdeal R, φ m = 0 :=
  (tfae_subsingleton_of_kuranishiEquiv ε κ).out 1 4

/-- On a Noetherian pointed local $K$-algebra $(R, \varepsilon)$, `maximalIdeal R = ⊥` holds if
and only if every augmented $K$-algebra map $R \to_K K[\varepsilon]$ vanishes on
`maximalIdeal R`. -/
theorem maximalIdeal_eq_bot_iff_forall_dualNumberHom_eq_zero (ε : R →ₐ[K] K) :
    maximalIdeal R = ⊥ ↔ ∀ φ : R →ₐ[K] DualNumber K,
      (TrivSqZeroExt.fstHom K K K).comp φ = ε → ∀ m ∈ maximalIdeal R, φ m = 0 :=
  (tfae_subsingleton_of_kuranishiEquiv ε (LinearEquiv.refl K _)).out 2 4

/-- On a Noetherian pointed local $K$-algebra $(R, \varepsilon)$, $\varepsilon$ is bijective if
and only if every augmented $K$-algebra map $R \to_K K[\varepsilon]$ vanishes on
`maximalIdeal R`. -/
theorem bijective_pointedAugmentation_iff_forall_dualNumberHom_eq_zero (ε : R →ₐ[K] K) :
    Function.Bijective ε ↔ ∀ φ : R →ₐ[K] DualNumber K,
      (TrivSqZeroExt.fstHom K K K).comp φ = ε → ∀ m ∈ maximalIdeal R, φ m = 0 :=
  (tfae_subsingleton_of_kuranishiEquiv ε (LinearEquiv.refl K _)).out 3 4
end NakayamaRigidity
/-- On a regular pointed local $K$-algebra $(R, \varepsilon)$ with tangent identification $\kappa$,
`ringKrullDim R = 0` holds if and only if $H_1$ is a subsingleton. -/
theorem ringKrullDim_eq_zero_iff_subsingleton_of_kuranishiEquiv {K R H1 : Type*} [Field K]
    [CommRing R] [IsRegularLocalRing R] [Algebra K R] [AddCommGroup H1] [Module K H1]
    (ε : R →ₐ[K] K) (κ : Module.Dual K (CotangentSpace R) ≃ₗ[K] H1) :
    ringKrullDim R = 0 ↔ Subsingleton H1 := by
  have := finite_of_kuranishiEquiv ε κ
  have hdim : ringKrullDim R = (Module.finrank K H1 : WithBot ℕ∞) := by
    rw [← (IsRegularLocalRing.iff_finrank_cotangentSpace R).mp inferInstance,
      ← finrank_cotangentSpace_eq_of_pointedAugmentation ε,
      finrank_cotangentSpace_eq_finrank_of_kuranishiEquiv ε κ]
  rw [hdim, ← Module.finrank_zero_iff (R := K) (M := H1)]
  exact ⟨fun h ↦ by exact_mod_cast h, fun h ↦ by rw [h]; rfl⟩

/-- Over any field $K$, the Artinian thick point `DualNumber K` has Krull dimension $0$. -/
theorem ringKrullDim_dualNumber (K : Type*) [Field K] : ringKrullDim (DualNumber K) = 0 := by
  rw [← ringKrullDimZero_iff_ringKrullDim_eq_zero]
  refine (((Ring.krullDimLE_zero_and_isLocalRing_tfae (DualNumber K)).out 3 1 rfl rfl).mp ?_).1
  exact fun x ↦
    ⟨IsNilpotent.not_isUnit, fun hnu ↦ (TrivSqZeroExt.isUnit_or_isNilpotent x).resolve_left hnu⟩

/-- Over any field $K$, the Zariski cotangent space of `DualNumber K` has $K$-dimension $1$. -/
theorem finrank_cotangentSpace_dualNumber (K : Type*) [Field K] :
    Module.finrank K (CotangentSpace (DualNumber K)) = 1 := by
  have : IsArtinianRing (DualNumber K) := TauCeti.dualNumberIsArtinianRing
  rw [finrank_cotangentSpace_eq_of_pointedAugmentation (TrivSqZeroExt.fstHom K K K)]
  have hle : Module.finrank (ResidueField (DualNumber K)) (CotangentSpace (DualNumber K)) ≤ 1 :=
    finrank_cotangentSpace_le_one_iff.mpr (IsPrincipalIdealRing.principal _)
  have hne : Module.finrank (ResidueField (DualNumber K)) (CotangentSpace (DualNumber K)) ≠ 0 := by
    rw [Ne, finrank_cotangentSpace_eq_zero_iff]; exact DualNumber.not_isField
  exact (Nat.le_one_iff_eq_zero_or_eq_one.mp hle).resolve_left hne

/-- Over any field $K$, `CotangentSpace (DualNumber K)` is nontrivial, separating zero Krull
dimension from cotangent vanishing on non-regular local $K$-algebras. -/
theorem nontrivial_cotangentSpace_dualNumber (K : Type*) [Field K] :
    Nontrivial (CotangentSpace (DualNumber K)) := by
  apply Module.nontrivial_of_finrank_pos (R := K)
  rw [finrank_cotangentSpace_dualNumber]; exact Nat.zero_lt_one

end IsLocalRing

namespace TauCeti.Deformation
/-- A commutative local ring $R$ has Krull dimension $0$ if and only if every element of
`IsLocalRing.maximalIdeal R` is nilpotent. -/
theorem ringKrullDim_eq_zero_iff_forall_mem_maximalIdeal_isNilpotent (R : Type*) [CommRing R]
    [IsLocalRing R] : ringKrullDim R = 0 ↔ ∀ x ∈ IsLocalRing.maximalIdeal R, IsNilpotent x := by
  rw [← ringKrullDimZero_iff_ringKrullDim_eq_zero]
  refine ⟨fun h x hx ↦
    have : Ring.KrullDimLE 0 R := h
    Ring.KrullDimLE.isNilpotent_iff_mem_maximalIdeal.mpr hx, fun h ↦ ?_⟩
  refine (((Ring.krullDimLE_zero_and_isLocalRing_tfae R).out 3 1 rfl rfl).mp ?_).1
  exact fun x ↦ ⟨IsNilpotent.not_isUnit, fun hnu ↦ h x ((IsLocalRing.mem_maximalIdeal x).mpr hnu)⟩

section TensorSlices
variable {K R₁ R₂ : Type*} [Field K] [CommRing R₁] [Algebra K R₁] [CommRing R₂] [Algebra K R₂]

private theorem tmul_sub_productLeftAlgHom (ε₁ : R₁ →ₐ[K] K) (ε₂ : R₂ →ₐ[K] K) (r₁ : R₁) (r₂ : R₂) :
    r₁ ⊗ₜ[K] r₂ - algebraMap K (R₁ ⊗[K] R₂)
        (Algebra.TensorProduct.productLeftAlgHom ε₁ ε₂ (r₁ ⊗ₜ[K] r₂)) =
      ((r₁ - algebraMap K R₁ (ε₁ r₁)) ⊗ₜ[K] (1 : R₂)) * ((1 : R₁) ⊗ₜ[K] r₂) +
        algebraMap K (R₁ ⊗[K] R₂) (ε₁ r₁) *
          ((1 : R₁) ⊗ₜ[K] (r₂ - algebraMap K R₂ (ε₂ r₂))) := by
  have hc₁ : algebraMap K (R₁ ⊗[K] R₂) (ε₁ r₁) = algebraMap K R₁ (ε₁ r₁) ⊗ₜ[K] (1 : R₂) := rfl
  have hc₂ : algebraMap K (R₁ ⊗[K] R₂) (ε₂ r₂) = (1 : R₁) ⊗ₜ[K] algebraMap K R₂ (ε₂ r₂) :=
    ((Algebra.TensorProduct.includeRight (R := K) (A := R₁) (B := R₂)).commutes (ε₂ r₂)).symm
  rw [Algebra.TensorProduct.lift_tmul, map_mul, hc₁, hc₂, TensorProduct.sub_tmul,
    TensorProduct.tmul_sub, show r₁ ⊗ₜ[K] r₂ = (r₁ ⊗ₜ[K] (1 : R₂)) * ((1 : R₁) ⊗ₜ[K] r₂) by simp]
  ring

/-- Left slice retraction $\mathrm{id}_{R_1} \otimes \varepsilon_2$ on $R_1 \otimes_K R_2$. -/
def pointedTensorFst (ε₂ : R₂ →ₐ[K] K) : R₁ ⊗[K] R₂ →ₐ[K] R₁ :=
  Algebra.TensorProduct.productLeftAlgHom (AlgHom.id K R₁) ((Algebra.ofId K R₁).comp ε₂)

/-- Definitional formula for `pointedTensorFst`. -/
theorem pointedTensorFst_def (ε₂ : R₂ →ₐ[K] K) : pointedTensorFst (R₁ := R₁) ε₂ =
    Algebra.TensorProduct.productLeftAlgHom (AlgHom.id K R₁) ((Algebra.ofId K R₁).comp ε₂) := rfl

/-- Evaluation of `pointedTensorFst ε₂` on pure tensors. -/
@[simp, grind =] theorem pointedTensorFst_tmul (ε₂ : R₂ →ₐ[K] K) (r₁ : R₁) (r₂ : R₂) :
    pointedTensorFst ε₂ (r₁ ⊗ₜ[K] r₂) = r₁ * algebraMap K R₁ (ε₂ r₂) := rfl

/-- Right slice retraction $\varepsilon_1 \otimes \mathrm{id}_{R_2}$ on $R_1 \otimes_K R_2$. -/
def pointedTensorSnd (ε₁ : R₁ →ₐ[K] K) : R₁ ⊗[K] R₂ →ₐ[K] R₂ :=
  Algebra.TensorProduct.productLeftAlgHom ((Algebra.ofId K R₂).comp ε₁) (AlgHom.id K R₂)

/-- Definitional formula for `pointedTensorSnd`. -/
theorem pointedTensorSnd_def (ε₁ : R₁ →ₐ[K] K) : pointedTensorSnd (R₂ := R₂) ε₁ =
    Algebra.TensorProduct.productLeftAlgHom ((Algebra.ofId K R₂).comp ε₁) (AlgHom.id K R₂) := rfl

/-- Evaluation of `pointedTensorSnd ε₁` on pure tensors. -/
@[simp, grind =] theorem pointedTensorSnd_tmul (ε₁ : R₁ →ₐ[K] K) (r₁ : R₁) (r₂ : R₂) :
    pointedTensorSnd ε₁ (r₁ ⊗ₜ[K] r₂) = algebraMap K R₂ (ε₁ r₁) * r₂ := rfl

/-- Whenever $R_1 \otimes_K R_2$ is local, its maximal ideal equals
$\ker(\varepsilon_1 \otimes \varepsilon_2)$. -/
theorem maximalIdeal_tensorProduct_eq_ker [IsLocalRing (R₁ ⊗[K] R₂)]
    (ε₁ : R₁ →ₐ[K] K) (ε₂ : R₂ →ₐ[K] K) : IsLocalRing.maximalIdeal (R₁ ⊗[K] R₂) =
      RingHom.ker (Algebra.TensorProduct.productLeftAlgHom ε₁ ε₂).toRingHom :=
  (IsLocalRing.ker_pointedAugmentation (Algebra.TensorProduct.productLeftAlgHom ε₁ ε₂)).symm

/-- When $R_1$ and $R_1 \otimes_K R_2$ are local, `pointedTensorFst ε₂` maps
`IsLocalRing.maximalIdeal (R₁ ⊗[K] R₂)` into `IsLocalRing.maximalIdeal R₁`. -/
theorem maximalIdeal_le_comap_pointedTensorFst [IsLocalRing R₁] [IsLocalRing (R₁ ⊗[K] R₂)]
    (ε₁ : R₁ →ₐ[K] K) (ε₂ : R₂ →ₐ[K] K) : IsLocalRing.maximalIdeal (R₁ ⊗[K] R₂) ≤
      (IsLocalRing.maximalIdeal R₁).comap (pointedTensorFst ε₂) := fun z hz ↦ by
  have hc : ε₁.comp (pointedTensorFst ε₂) = Algebra.TensorProduct.productLeftAlgHom ε₁ ε₂ := by
    ext <;> simp
  rw [Ideal.mem_comap, ← IsLocalRing.pointedAugmentation_eq_zero_iff ε₁, ← AlgHom.comp_apply,
    hc, IsLocalRing.pointedAugmentation_eq_zero_iff]; exact hz

/-- When $R_2$ and $R_1 \otimes_K R_2$ are local, `pointedTensorSnd ε₁` maps
`IsLocalRing.maximalIdeal (R₁ ⊗[K] R₂)` into `IsLocalRing.maximalIdeal R₂`. -/
theorem maximalIdeal_le_comap_pointedTensorSnd [IsLocalRing R₂] [IsLocalRing (R₁ ⊗[K] R₂)]
    (ε₁ : R₁ →ₐ[K] K) (ε₂ : R₂ →ₐ[K] K) : IsLocalRing.maximalIdeal (R₁ ⊗[K] R₂) ≤
      (IsLocalRing.maximalIdeal R₂).comap (pointedTensorSnd ε₁) := fun z hz ↦ by
  have hc : ε₂.comp (pointedTensorSnd ε₁) = Algebra.TensorProduct.productLeftAlgHom ε₁ ε₂ := by
    ext <;> simp
  rw [Ideal.mem_comap, ← IsLocalRing.pointedAugmentation_eq_zero_iff ε₂, ← AlgHom.comp_apply,
    hc, IsLocalRing.pointedAugmentation_eq_zero_iff]; exact hz
end TensorSlices

section PointedTensorGerms
variable {K R₁ R₂ : Type*} [Field K] [CommRing R₁] [IsLocalRing R₁] [Algebra K R₁]
  [CommRing R₂] [IsLocalRing R₂] [Algebra K R₂]
/-- Kernel of $\varepsilon_1 \otimes \varepsilon_2$ as the sum of the extended maximal ideals. -/
theorem ker_productLeftAlgHom_eq_sup (ε₁ : R₁ →ₐ[K] K) (ε₂ : R₂ →ₐ[K] K) :
    RingHom.ker (Algebra.TensorProduct.productLeftAlgHom ε₁ ε₂).toRingHom =
      Ideal.map (Algebra.TensorProduct.includeLeft (S := K)).toRingHom
          (IsLocalRing.maximalIdeal R₁) ⊔
        Ideal.map Algebra.TensorProduct.includeRight.toRingHom (IsLocalRing.maximalIdeal R₂) := by
  let ε₁₂ := Algebra.TensorProduct.productLeftAlgHom ε₁ ε₂
  let I₁ := Ideal.map (Algebra.TensorProduct.includeLeft (R := K) (S := K) (A := R₁)
    (B := R₂)).toRingHom (IsLocalRing.maximalIdeal R₁)
  let I₂ := Ideal.map (Algebra.TensorProduct.includeRight (R := K) (A := R₁) (B := R₂)).toRingHom
    (IsLocalRing.maximalIdeal R₂)
  refine le_antisymm (fun z hz ↦ ?_) (sup_le ?_ ?_)
  · have hsub : ∀ w : R₁ ⊗[K] R₂, w - algebraMap K (R₁ ⊗[K] R₂) (ε₁₂ w) ∈ I₁ ⊔ I₂ := fun w ↦ by
      refine TensorProduct.inductionOn w (fun r₁ r₂ ↦ ?_) (fun x y hx hy ↦ ?_)
      · have hm₁ : (r₁ - algebraMap K R₁ (ε₁ r₁)) ⊗ₜ[K] (1 : R₂) ∈ I₁ := Ideal.mem_map_of_mem _
          (IsLocalRing.sub_algebraMap_pointedAugmentation_mem_maximalIdeal ε₁ r₁)
        have hm₂ : (1 : R₁) ⊗ₜ[K] (r₂ - algebraMap K R₂ (ε₂ r₂)) ∈ I₂ := Ideal.mem_map_of_mem _
          (IsLocalRing.sub_algebraMap_pointedAugmentation_mem_maximalIdeal ε₂ r₂)
        rw [tmul_sub_productLeftAlgHom ε₁ ε₂ r₁ r₂]
        exact add_mem (Submodule.mem_sup_left (Ideal.mul_mem_right _ _ hm₁))
          (Submodule.mem_sup_right (Ideal.mul_mem_left _ _ hm₂))
      · have heq : x + y - algebraMap K (R₁ ⊗[K] R₂) (ε₁₂ (x + y)) =
            (x - algebraMap K _ (ε₁₂ x)) + (y - algebraMap K _ (ε₁₂ y)) := by simp [map_add]; ring
        exact heq ▸ add_mem hx hy
    have hz0 : ε₁₂ z = 0 := hz; have hmem := hsub z; rwa [hz0, map_zero, sub_zero] at hmem
  · rw [Ideal.map_le_iff_le_comap]; intro r₁ hr₁
    simp [(IsLocalRing.pointedAugmentation_eq_zero_iff ε₁).mpr hr₁]
  · rw [Ideal.map_le_iff_le_comap]; intro r₂ hr₂
    simp [(IsLocalRing.pointedAugmentation_eq_zero_iff ε₂).mpr hr₂]

private theorem isNilpotent_sub_productLeftAlgHom (ε₁ : R₁ →ₐ[K] K) (ε₂ : R₂ →ₐ[K] K)
    (hnil₁ : ∀ x ∈ IsLocalRing.maximalIdeal R₁, IsNilpotent x)
    (hnil₂ : ∀ y ∈ IsLocalRing.maximalIdeal R₂, IsNilpotent y) (z : R₁ ⊗[K] R₂) :
    IsNilpotent
      (z - algebraMap K (R₁ ⊗[K] R₂) (Algebra.TensorProduct.productLeftAlgHom ε₁ ε₂ z)) := by
  let ε₁₂ := Algebra.TensorProduct.productLeftAlgHom ε₁ ε₂
  refine TensorProduct.inductionOn z (fun r₁ r₂ ↦ ?_) (fun x y hx hy ↦ ?_)
  · let m₁ := r₁ - algebraMap K R₁ (ε₁ r₁); let m₂ := r₂ - algebraMap K R₂ (ε₂ r₂)
    have hm₁ := (hnil₁ m₁ (IsLocalRing.sub_algebraMap_pointedAugmentation_mem_maximalIdeal ε₁
      r₁)).map (Algebra.TensorProduct.includeLeft (R := K) (S := K) (A := R₁) (B := R₂))
    have hm₂ := (hnil₂ m₂ (IsLocalRing.sub_algebraMap_pointedAugmentation_mem_maximalIdeal ε₂
      r₂)).map (Algebra.TensorProduct.includeRight (R := K) (A := R₁) (B := R₂))
    rw [tmul_sub_productLeftAlgHom ε₁ ε₂ r₁ r₂]
    exact (Commute.all _ _).isNilpotent_add
      ((Commute.all (m₁ ⊗ₜ[K] (1 : R₂)) ((1 : R₁) ⊗ₜ[K] r₂)).isNilpotent_mul_right hm₁)
      ((Commute.all (algebraMap K _ (ε₁ r₁)) ((1 : R₁) ⊗ₜ[K] m₂)).isNilpotent_mul_left hm₂)
  · have heq : x + y - algebraMap K (R₁ ⊗[K] R₂) (ε₁₂ (x + y)) =
        (x - algebraMap K _ (ε₁₂ x)) + (y - algebraMap K _ (ε₁₂ y)) := by simp only [map_add]; ring
    exact heq ▸ (Commute.all _ _).isNilpotent_add hx hy

/-- Tensor product of pointed local $K$-algebras with nilpotent maximal ideals is local. -/
theorem isLocalRing_tensorProduct (ε₁ : R₁ →ₐ[K] K) (ε₂ : R₂ →ₐ[K] K)
    (hnil₁ : ∀ x ∈ IsLocalRing.maximalIdeal R₁, IsNilpotent x)
    (hnil₂ : ∀ y ∈ IsLocalRing.maximalIdeal R₂, IsNilpotent y) : IsLocalRing (R₁ ⊗[K] R₂) := by
  let ε₁₂ := Algebra.TensorProduct.productLeftAlgHom ε₁ ε₂
  have hunits : ∀ z : R₁ ⊗[K] R₂, ε₁₂ z ≠ 0 → IsUnit z := fun z hne ↦ by
    let c := ε₁₂ z; let n := algebraMap K (R₁ ⊗[K] R₂) c⁻¹ * z - 1
    have haug : ε₁₂ (algebraMap K (R₁ ⊗[K] R₂) c⁻¹ * z) = 1 := by
      rw [map_mul, ε₁₂.commutes, Algebra.algebraMap_self, RingHom.id_apply]
      exact inv_mul_cancel₀ hne
    have hh := isNilpotent_sub_productLeftAlgHom ε₁ ε₂ hnil₁ hnil₂
      (algebraMap K (R₁ ⊗[K] R₂) c⁻¹ * z)
    rw [haug, map_one] at hh
    have hz_eq : z = algebraMap K (R₁ ⊗[K] R₂) c * (1 + n) := by
      simp only [n, add_sub_cancel]; rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ hne, map_one,
        one_mul]
    exact hz_eq ▸ ((IsUnit.mk0 c hne).map (algebraMap K _)).mul hh.isUnit_one_add
  have : Nontrivial (R₁ ⊗[K] R₂) :=
    ⟨⟨1, 0, fun h ↦ one_ne_zero (α := K) (by simpa using congrArg ε₁₂ h)⟩⟩
  refine { isUnit_or_isUnit_of_add_one := fun {a b} hab ↦ ?_ }
  by_cases ha : ε₁₂ a = 0
  · refine Or.inr (hunits b fun hb ↦ one_ne_zero (α := K) ?_)
    have hsum : ε₁₂ (a + b) = 0 := by rw [map_add, ha, hb, add_zero]
    rw [hab, map_one] at hsum; exact hsum
  · exact Or.inl (hunits a ha)

/-- Tensor product of pointed local $K$-algebras with nilpotent maximal ideals has Krull
dimension $0$. -/
theorem ringKrullDim_tensorProduct_eq_zero (ε₁ : R₁ →ₐ[K] K) (ε₂ : R₂ →ₐ[K] K)
    (hnil₁ : ∀ x ∈ IsLocalRing.maximalIdeal R₁, IsNilpotent x)
    (hnil₂ : ∀ y ∈ IsLocalRing.maximalIdeal R₂, IsNilpotent y) :
    ringKrullDim (R₁ ⊗[K] R₂) = 0 := by
  have : IsLocalRing (R₁ ⊗[K] R₂) := isLocalRing_tensorProduct ε₁ ε₂ hnil₁ hnil₂
  rw [ringKrullDim_eq_zero_iff_forall_mem_maximalIdeal_isNilpotent (R₁ ⊗[K] R₂),
    maximalIdeal_tensorProduct_eq_ker ε₁ ε₂]
  intro z hz; have hz0 : Algebra.TensorProduct.productLeftAlgHom ε₁ ε₂ z = 0 := hz
  simpa [hz0] using isNilpotent_sub_productLeftAlgHom ε₁ ε₂ hnil₁ hnil₂ z

/-- When $R_1 \otimes_K R_2$ is local, left inclusion $R_1 \to_K R_1 \otimes_K R_2$ maps
`IsLocalRing.maximalIdeal R₁` into `IsLocalRing.maximalIdeal (R₁ ⊗[K] R₂)`. -/
theorem maximalIdeal_le_comap_includeLeft [IsLocalRing (R₁ ⊗[K] R₂)]
    (ε₁ : R₁ →ₐ[K] K) (ε₂ : R₂ →ₐ[K] K) : IsLocalRing.maximalIdeal R₁ ≤
      (IsLocalRing.maximalIdeal (R₁ ⊗[K] R₂)).comap
        (Algebra.TensorProduct.includeLeft (R := K) (S := K) (A := R₁) (B := R₂)) := fun r₁ hr₁ ↦ by
  rw [Ideal.mem_comap, maximalIdeal_tensorProduct_eq_ker ε₁ ε₂, ker_productLeftAlgHom_eq_sup]
  exact Submodule.mem_sup_left (Ideal.mem_map_of_mem _ hr₁)

/-- When $R_1 \otimes_K R_2$ is local, right inclusion $R_2 \to_K R_1 \otimes_K R_2$ maps
`IsLocalRing.maximalIdeal R₂` into `IsLocalRing.maximalIdeal (R₁ ⊗[K] R₂)`. -/
theorem maximalIdeal_le_comap_includeRight [IsLocalRing (R₁ ⊗[K] R₂)]
    (ε₁ : R₁ →ₐ[K] K) (ε₂ : R₂ →ₐ[K] K) : IsLocalRing.maximalIdeal R₂ ≤
      (IsLocalRing.maximalIdeal (R₁ ⊗[K] R₂)).comap
        (Algebra.TensorProduct.includeRight (R := K) (A := R₁) (B := R₂)) := fun r₂ hr₂ ↦ by
  rw [Ideal.mem_comap, maximalIdeal_tensorProduct_eq_ker ε₁ ε₂, ker_productLeftAlgHom_eq_sup]
  exact Submodule.mem_sup_right (Ideal.mem_map_of_mem _ hr₂)

/-- Canonical $K$-linear cotangent decomposition of a local tensor product $R_1 \otimes_K R_2$ of
pointed local $K$-algebras. -/
noncomputable def pointedTensorCotangentLinearEquiv [IsLocalRing (R₁ ⊗[K] R₂)]
    (ε₁ : R₁ →ₐ[K] K) (ε₂ : R₂ →ₐ[K] K) :
    IsLocalRing.CotangentSpace (R₁ ⊗[K] R₂) ≃ₗ[K]
      IsLocalRing.CotangentSpace R₁ × IsLocalRing.CotangentSpace R₂ := by
  let inl : R₁ →ₐ[K] R₁ ⊗[K] R₂ := Algebra.TensorProduct.includeLeft (S := K)
  let inr : R₂ →ₐ[K] R₁ ⊗[K] R₂ := Algebra.TensorProduct.includeRight
  let inlC := Ideal.mapCotangent _ _ inl (maximalIdeal_le_comap_includeLeft ε₁ ε₂)
  let inrC := Ideal.mapCotangent _ _ inr (maximalIdeal_le_comap_includeRight ε₁ ε₂)
  let fstC := Ideal.mapCotangent _ _ (pointedTensorFst ε₂)
    (maximalIdeal_le_comap_pointedTensorFst ε₁ ε₂)
  let sndC := Ideal.mapCotangent _ _ (pointedTensorSnd ε₁)
    (maximalIdeal_le_comap_pointedTensorSnd ε₁ ε₂)
  let fwd := LinearMap.prod fstC sndC; let inv := inlC.coprod inrC
  have hcomp : fwd.comp inv = LinearMap.id := LinearMap.ext fun ⟨ω₁, ω₂⟩ ↦ by
    obtain ⟨x₁, rfl⟩ := (IsLocalRing.maximalIdeal R₁).toCotangent_surjective ω₁
    obtain ⟨x₂, rfl⟩ := (IsLocalRing.maximalIdeal R₂).toCotangent_surjective ω₂
    have hx₁0 : ε₁ x₁.1 = 0 := (IsLocalRing.pointedAugmentation_eq_zero_iff ε₁).mpr x₁.2
    have hx₂0 : ε₂ x₂.1 = 0 := (IsLocalRing.pointedAugmentation_eq_zero_iff ε₂).mpr x₂.2
    have h11 : fstC (inlC ((IsLocalRing.maximalIdeal R₁).toCotangent x₁)) =
        (IsLocalRing.maximalIdeal R₁).toCotangent x₁ := by
      simp only [inlC, fstC, Ideal.mapCotangent_toCotangent]; congr 1; ext; simp [inl]
    have h12 : fstC (inrC ((IsLocalRing.maximalIdeal R₂).toCotangent x₂)) = 0 := by
      simp only [inrC, fstC, Ideal.mapCotangent_toCotangent]
      rw [((IsLocalRing.maximalIdeal R₁).toCotangent_eq_zero _).mpr]; simp [inr, hx₂0]
    have h21 : sndC (inlC ((IsLocalRing.maximalIdeal R₁).toCotangent x₁)) = 0 := by
      simp only [inlC, sndC, Ideal.mapCotangent_toCotangent]
      rw [((IsLocalRing.maximalIdeal R₂).toCotangent_eq_zero _).mpr]; simp [inl, hx₁0]
    have h22 : sndC (inrC ((IsLocalRing.maximalIdeal R₂).toCotangent x₂)) =
        (IsLocalRing.maximalIdeal R₂).toCotangent x₂ := by
      simp only [inrC, sndC, Ideal.mapCotangent_toCotangent]; congr 1; ext; simp [inr]
    have hfst : LinearMap.fst K _ _ (fwd (inv ((IsLocalRing.maximalIdeal R₁).toCotangent x₁,
        (IsLocalRing.maximalIdeal R₂).toCotangent x₂))) =
        (IsLocalRing.maximalIdeal R₁).toCotangent x₁ := by
      change (fstC.comp inv) _ = _
      rw [LinearMap.comp_apply, LinearMap.coprod_apply, map_add, h11, h12, add_zero]
    have hsnd : LinearMap.snd K _ _ (fwd (inv ((IsLocalRing.maximalIdeal R₁).toCotangent x₁,
        (IsLocalRing.maximalIdeal R₂).toCotangent x₂))) =
        (IsLocalRing.maximalIdeal R₂).toCotangent x₂ := by
      change (sndC.comp inv) _ = _
      rw [LinearMap.comp_apply, LinearMap.coprod_apply, map_add, h21, h22, zero_add]
    exact Prod.ext hfst hsnd
  have hsq : ∀ z : R₁ ⊗[K] R₂,
      z - (inl (pointedTensorFst ε₂ z) + inr (pointedTensorSnd ε₁ z)) +
        algebraMap K _ (Algebra.TensorProduct.productLeftAlgHom ε₁ ε₂ z) ∈
        IsLocalRing.maximalIdeal (R₁ ⊗[K] R₂) ^ 2 := fun z ↦ by
    refine TensorProduct.inductionOn z (fun r₁ r₂ ↦ ?_) (fun x y hx hy ↦ ?_)
    · have hm₁ := maximalIdeal_le_comap_includeLeft ε₁ ε₂
        (IsLocalRing.sub_algebraMap_pointedAugmentation_mem_maximalIdeal ε₁ r₁)
      have hm₂ := maximalIdeal_le_comap_includeRight ε₁ ε₂
        (IsLocalRing.sub_algebraMap_pointedAugmentation_mem_maximalIdeal ε₂ r₂)
      have hprod : inl (r₁ - algebraMap K R₁ (ε₁ r₁)) * inr (r₂ - algebraMap K R₂ (ε₂ r₂)) =
          r₁ ⊗ₜ[K] r₂ - (inl (pointedTensorFst ε₂ (r₁ ⊗ₜ[K] r₂)) +
            inr (pointedTensorSnd ε₁ (r₁ ⊗ₜ[K] r₂))) +
            algebraMap K _ (Algebra.TensorProduct.productLeftAlgHom ε₁ ε₂ (r₁ ⊗ₜ[K] r₂)) := by
        rw [Algebra.TensorProduct.lift_tmul, map_mul, pointedTensorFst_tmul, pointedTensorSnd_tmul,
          map_sub, map_sub, map_mul, map_mul, inl.commutes, inl.commutes, inr.commutes,
          inr.commutes, show r₁ ⊗ₜ[K] r₂ = inl r₁ * inr r₂ by simp [inl, inr]]
        ring
      rw [← hprod, pow_two]; exact Submodule.mul_mem_mul hm₁ hm₂
    · have heq : (x + y) - (inl (pointedTensorFst ε₂ (x + y)) + inr (pointedTensorSnd ε₁ (x + y))) +
          algebraMap K _ (Algebra.TensorProduct.productLeftAlgHom ε₁ ε₂ (x + y)) =
          (x - (inl (pointedTensorFst ε₂ x) + inr (pointedTensorSnd ε₁ x)) +
            algebraMap K _ (Algebra.TensorProduct.productLeftAlgHom ε₁ ε₂ x)) +
          (y - (inl (pointedTensorFst ε₂ y) + inr (pointedTensorSnd ε₁ y)) +
            algebraMap K _ (Algebra.TensorProduct.productLeftAlgHom ε₁ ε₂ y)) := by
        simp only [map_add]; ring
      exact heq ▸ add_mem hx hy
  refine LinearEquiv.ofLinearMap fwd inv hcomp (LinearMap.ext fun ω ↦ ?_)
  obtain ⟨x, rfl⟩ := (IsLocalRing.maximalIdeal (R₁ ⊗[K] R₂)).toCotangent_surjective ω
  have hx0 := (IsLocalRing.pointedAugmentation_eq_zero_iff
    (Algebra.TensorProduct.productLeftAlgHom ε₁ ε₂)).mpr x.2
  have hmem := hsq x.1; rw [hx0, map_zero, add_zero] at hmem
  exact ((Ideal.toCotangent_eq (I := IsLocalRing.maximalIdeal (R₁ ⊗[K] R₂))).mpr hmem).symm

/-- Definitional formula for the underlying linear map of `pointedTensorCotangentLinearEquiv`. -/
theorem pointedTensorCotangentLinearEquiv_def [IsLocalRing (R₁ ⊗[K] R₂)]
    (ε₁ : R₁ →ₐ[K] K) (ε₂ : R₂ →ₐ[K] K) : (pointedTensorCotangentLinearEquiv ε₁ ε₂).toLinearMap =
      LinearMap.prod (Ideal.mapCotangent _ _ (pointedTensorFst ε₂)
        (maximalIdeal_le_comap_pointedTensorFst ε₁ ε₂))
        (Ideal.mapCotangent _ _ (pointedTensorSnd ε₁)
          (maximalIdeal_le_comap_pointedTensorSnd ε₁ ε₂)) := rfl

/-- Evaluation of `pointedTensorCotangentLinearEquiv` on cotangent classes. -/
@[simp, grind =] theorem pointedTensorCotangentLinearEquiv_toCotangent [IsLocalRing (R₁ ⊗[K] R₂)]
    (ε₁ : R₁ →ₐ[K] K) (ε₂ : R₂ →ₐ[K] K) (x : IsLocalRing.maximalIdeal (R₁ ⊗[K] R₂)) :
    pointedTensorCotangentLinearEquiv ε₁ ε₂ ((IsLocalRing.maximalIdeal (R₁ ⊗[K] R₂)).toCotangent
      x) = ((IsLocalRing.maximalIdeal R₁).toCotangent
          ⟨pointedTensorFst ε₂ x.1, maximalIdeal_le_comap_pointedTensorFst ε₁ ε₂ x.2⟩,
        (IsLocalRing.maximalIdeal R₂).toCotangent
          ⟨pointedTensorSnd ε₁ x.1, maximalIdeal_le_comap_pointedTensorSnd ε₁ ε₂ x.2⟩) := rfl

/-- Evaluation of `(pointedTensorCotangentLinearEquiv ε₁ ε₂).symm` on pairs of cotangent classes.
-/
@[simp, grind =] theorem pointedTensorCotangentLinearEquiv_symm_toCotangent
    [IsLocalRing (R₁ ⊗[K] R₂)] (ε₁ : R₁ →ₐ[K] K) (ε₂ : R₂ →ₐ[K] K)
    (x₁ : IsLocalRing.maximalIdeal R₁) (x₂ : IsLocalRing.maximalIdeal R₂) :
    (pointedTensorCotangentLinearEquiv ε₁ ε₂).symm ((IsLocalRing.maximalIdeal R₁).toCotangent x₁,
      (IsLocalRing.maximalIdeal R₂).toCotangent x₂) =
      (IsLocalRing.maximalIdeal (R₁ ⊗[K] R₂)).toCotangent
        ⟨Algebra.TensorProduct.includeLeft x₁.1 + Algebra.TensorProduct.includeRight x₂.1,
          add_mem (maximalIdeal_le_comap_includeLeft ε₁ ε₂ x₁.2)
            (maximalIdeal_le_comap_includeRight ε₁ ε₂ x₂.2)⟩ := by
  change Ideal.mapCotangent _ _ (Algebra.TensorProduct.includeLeft (S := K)) _
      ((IsLocalRing.maximalIdeal R₁).toCotangent x₁) +
    Ideal.mapCotangent _ _ (Algebra.TensorProduct.includeRight (R := K) (A := R₁) (B := R₂)) _
      ((IsLocalRing.maximalIdeal R₂).toCotangent x₂) = _
  rw [Ideal.mapCotangent_toCotangent, Ideal.mapCotangent_toCotangent, ← map_add]; rfl
end PointedTensorGerms
/-- Over any field $K$, `DualNumber K ⊗[K] DualNumber K` is a commutative local ring. -/
instance instIsLocalRingTensorProductDualNumber (K : Type*) [Field K] :
    IsLocalRing (DualNumber K ⊗[K] DualNumber K) :=
  have hnil := (ringKrullDim_eq_zero_iff_forall_mem_maximalIdeal_isNilpotent _).mp
    (IsLocalRing.ringKrullDim_dualNumber K)
  isLocalRing_tensorProduct (TrivSqZeroExt.fstHom K K K) (TrivSqZeroExt.fstHom K K K) hnil hnil

/-- Over any field $K$, `DualNumber K ⊗[K] DualNumber K` is a zero-dimensional commutative local
ring whose Zariski cotangent space has $K$-dimension $2$. -/
theorem finrank_cotangentSpace_tensorProduct_dualNumber (K : Type*) [Field K] :
    IsLocalRing (DualNumber K ⊗[K] DualNumber K) ∧
      ringKrullDim (DualNumber K ⊗[K] DualNumber K) = 0 ∧
      Module.finrank K (IsLocalRing.CotangentSpace (DualNumber K ⊗[K] DualNumber K)) = 2 := by
  have hnil := (ringKrullDim_eq_zero_iff_forall_mem_maximalIdeal_isNilpotent _).mp
    (IsLocalRing.ringKrullDim_dualNumber K)
  let aug := TrivSqZeroExt.fstHom K K K
  refine ⟨inferInstance, ringKrullDim_tensorProduct_eq_zero aug aug hnil hnil, ?_⟩
  have : IsArtinianRing (DualNumber K) := TauCeti.dualNumberIsArtinianRing
  have := IsLocalRing.finite_cotangentSpace_of_pointedAugmentation aug
  rw [(pointedTensorCotangentLinearEquiv aug aug).finrank_eq, Module.finrank_prod,
    IsLocalRing.finrank_cotangentSpace_dualNumber]

end TauCeti.Deformation

namespace LinearMap
/-- In a four-term exact sequence $B \xrightarrow{g} C \xrightarrow{h} D \xrightarrow{e} E$ of
$R$-modules, $g$ is surjective if and only if $e$ is injective. -/
theorem surjective_iff_injective_of_exact {R B C D E : Type*} [Ring R]
    [AddCommGroup B] [AddCommGroup C] [AddCommGroup D] [AddCommGroup E]
    [Module R B] [Module R C] [Module R D] [Module R E]
    {g : B →ₗ[R] C} {h : C →ₗ[R] D} {e : D →ₗ[R] E}
    (hgh : Function.Exact g h) (hhe : Function.Exact h e) :
    Function.Surjective g ↔ Function.Injective e := by
  refine ⟨fun hg d₁ d₂ hd ↦ ?_, fun he c ↦ ?_⟩
  · obtain ⟨c, hc⟩ := (hhe (d₁ - d₂)).mp (by rw [map_sub, hd, sub_self])
    obtain ⟨b, rfl⟩ := hg c; exact sub_eq_zero.mp (hc.symm.trans (hgh.apply_apply_eq_zero b))
  · exact (hgh c).mp (he (by rw [hhe.apply_apply_eq_zero c, map_zero]))

/-- Non-degenerate unobstructed and obstructed four-term exact module sequences over `ℤ`. -/
theorem exact_surjective_and_nonSurjective_int_witnesses :
    (Function.Exact (LinearMap.fst ℤ ℤ ℤ) (0 : ℤ →ₗ[ℤ] ℤ) ∧
      Function.Exact (0 : ℤ →ₗ[ℤ] ℤ) (LinearMap.id : ℤ →ₗ[ℤ] ℤ) ∧
      Function.Surjective (LinearMap.fst ℤ ℤ ℤ) ∧
      Function.Injective (LinearMap.id : ℤ →ₗ[ℤ] ℤ)) ∧
    (Function.Exact (0 : ℤ →ₗ[ℤ] ℤ) (LinearMap.id : ℤ →ₗ[ℤ] ℤ) ∧
      Function.Exact (LinearMap.id : ℤ →ₗ[ℤ] ℤ) (0 : ℤ →ₗ[ℤ] ℤ) ∧
      ¬ Function.Surjective (0 : ℤ →ₗ[ℤ] ℤ) ∧ ¬ Function.Injective (0 : ℤ →ₗ[ℤ] ℤ)) := by
  have hex₀ : Function.Exact (0 : ℤ →ₗ[ℤ] ℤ) (LinearMap.id : ℤ →ₗ[ℤ] ℤ) :=
    fun x ↦ ⟨fun hx ↦ ⟨0, hx.symm⟩, fun ⟨y, hy⟩ ↦ hy.symm⟩
  have hex₁ : Function.Exact (LinearMap.id : ℤ →ₗ[ℤ] ℤ) (0 : ℤ →ₗ[ℤ] ℤ) := by intro x; simp
  have hex_fst : Function.Exact (LinearMap.fst ℤ ℤ ℤ) (0 : ℤ →ₗ[ℤ] ℤ) :=
    fun x ↦ ⟨by rintro -; exact ⟨(x, 0), rfl⟩, by rintro -; rfl⟩
  have hnsurj : ¬ Function.Surjective (0 : ℤ →ₗ[ℤ] ℤ) := fun h ↦ by
    obtain ⟨y, hk⟩ := h 1; exact one_ne_zero hk.symm
  exact ⟨⟨hex_fst, hex₀, fun x ↦ ⟨(x, 0), rfl⟩, Function.injective_id⟩, ⟨hex₀, hex₁, hnsurj,
    fun hinj ↦ hnsurj ((surjective_iff_injective_of_exact hex₀ hex₁).mpr hinj)⟩⟩

end LinearMap

namespace Module.End

section InvolutionCommRing
variable {R W : Type*} [CommRing R] [AddCommGroup W] [Module R W]
/-- For an $R$-linear involution $\sigma : W \to_R W$ ($\sigma \circ \sigma = \mathrm{id}_W$) and
scalar $s \in R$, $s \cdot (w + \sigma(w))$ lies in `Module.End.eigenspace σ 1`. -/
theorem smul_add_mem_eigenspace_one {σ : W →ₗ[R] W} (hσ : σ.comp σ = LinearMap.id) (s : R)
    (w : W) : s • (w + σ w) ∈ eigenspace σ 1 := by
  have hσw : σ (σ w) = w := LinearMap.congr_fun hσ w
  rw [mem_eigenspace_iff, one_smul, map_smul, map_add, hσw, add_comm]

/-- For an $R$-linear involution $\sigma : W \to_R W$ ($\sigma \circ \sigma = \mathrm{id}_W$) and
scalar $s \in R$, $s \cdot (w - \sigma(w))$ lies in `Module.End.eigenspace σ (-1)`. -/
theorem smul_sub_mem_eigenspace_neg_one {σ : W →ₗ[R] W} (hσ : σ.comp σ = LinearMap.id) (s : R)
    (w : W) : s • (w - σ w) ∈ eigenspace σ (-1) := by
  have hσw : σ (σ w) = w := LinearMap.congr_fun hσ w
  rw [mem_eigenspace_iff, neg_one_smul, map_smul, map_sub, hσw, ← smul_neg, neg_sub]

/-- Canonical $R$-linear decomposition of $W$ into the $+1$- and $-1$-eigenspaces of an $R$-linear
involution $\sigma$ whenever $u_2 \in R^\times$ satisfies $(u_2 : R) = 2$. -/
def involutionEigenspaceLinearEquiv (σ : W →ₗ[R] W) (hσ : σ.comp σ = LinearMap.id)
    (u₂ : Rˣ) (hu₂ : (u₂ : R) = 2) : W ≃ₗ[R] eigenspace σ 1 × eigenspace σ (-1) where
  toFun w := (⟨(↑u₂⁻¹ : R) • (w + σ w), smul_add_mem_eigenspace_one hσ _ w⟩,
    ⟨(↑u₂⁻¹ : R) • (w - σ w), smul_sub_mem_eigenspace_neg_one hσ _ w⟩)
  map_add' x y := by
    ext <;> simp only [Prod.mk_add_mk, Submodule.coe_add, map_add, smul_add, smul_sub] <;> abel
  map_smul' c x := by
    ext <;> simp only [Prod.smul_mk, SetLike.val_smul, RingHom.id_apply, map_smul, ← smul_add,
      ← smul_sub, smul_comm c (↑u₂⁻¹ : R)]
  invFun p := p.1.1 + p.2.1
  left_inv w := by
    dsimp only
    rw [← smul_add, show (w + σ w) + (w - σ w) = (u₂ : R) • w by rw [hu₂, two_smul]; abel,
      smul_smul, Units.inv_mul, one_smul]
  right_inv := by
    rintro ⟨⟨w₁, hw₁⟩, ⟨w₂, hw₂⟩⟩
    have hw₁' : σ w₁ = w₁ := (mem_eigenspace_iff.mp hw₁).trans (one_smul R w₁)
    have hw₂' : σ w₂ = -w₂ := (mem_eigenspace_iff.mp hw₂).trans (neg_one_smul R w₂)
    have hs : σ (w₁ + w₂) = w₁ - w₂ := by rw [map_add, hw₁', hw₂', sub_eq_add_neg]
    ext <;> dsimp only <;> rw [hs]
    · rw [show (w₁ + w₂) + (w₁ - w₂) = (u₂ : R) • w₁ by rw [hu₂, two_smul]; abel, smul_smul,
        Units.inv_mul, one_smul]
    · rw [show (w₁ + w₂) - (w₁ - w₂) = (u₂ : R) • w₂ by rw [hu₂, two_smul]; abel, smul_smul,
        Units.inv_mul, one_smul]

/-- Definitional formula for `involutionEigenspaceLinearEquiv`. -/
theorem involutionEigenspaceLinearEquiv_def (σ : W →ₗ[R] W) (hσ : σ.comp σ = LinearMap.id)
    (u₂ : Rˣ) (hu₂ : (u₂ : R) = 2) : ⇑(involutionEigenspaceLinearEquiv σ hσ u₂ hu₂) = fun w ↦
      (⟨(↑u₂⁻¹ : R) • (w + σ w), smul_add_mem_eigenspace_one hσ _ w⟩,
        ⟨(↑u₂⁻¹ : R) • (w - σ w), smul_sub_mem_eigenspace_neg_one hσ _ w⟩) := rfl

/-- Evaluation formula for `involutionEigenspaceLinearEquiv`. -/
@[simp, grind =] theorem involutionEigenspaceLinearEquiv_apply (σ : W →ₗ[R] W)
    {hσ : σ.comp σ = LinearMap.id} (u₂ : Rˣ) {hu₂ : (u₂ : R) = 2} (w : W) :
    involutionEigenspaceLinearEquiv σ hσ u₂ hu₂ w =
      (⟨(↑u₂⁻¹ : R) • (w + σ w), smul_add_mem_eigenspace_one hσ _ w⟩,
        ⟨(↑u₂⁻¹ : R) • (w - σ w), smul_sub_mem_eigenspace_neg_one hσ _ w⟩) := rfl

/-- Inverse evaluation formula for `involutionEigenspaceLinearEquiv`. -/
@[simp, grind =] theorem involutionEigenspaceLinearEquiv_symm_apply (σ : W →ₗ[R] W)
    {hσ : σ.comp σ = LinearMap.id} (u₂ : Rˣ) {hu₂ : (u₂ : R) = 2}
    (p : eigenspace σ 1 × eigenspace σ (-1)) :
    (involutionEigenspaceLinearEquiv σ hσ u₂ hu₂).symm p = p.1.1 + p.2.1 := rfl

/-- When `2` is invertible in $R$, the $+1$-eigenspace component of
`Module.End.involutionEigenspaceLinearEquiv` agrees with `Module.End.eigenProjOfInvolutive` at
eigenvalue `1`. -/
theorem fst_involutionEigenspaceLinearEquiv_eq_eigenProjOfInvolutive [Invertible (2 : R)]
    (σ : W →ₗ[R] W) (hσ : σ.comp σ = LinearMap.id) (u₂ : Rˣ) (hu₂ : (u₂ : R) = 2) (w : W) :
    (involutionEigenspaceLinearEquiv σ hσ u₂ hu₂ w).1 =
      eigenProjOfInvolutive
        (show Function.Involutive ⇑σ from fun x ↦ LinearMap.congr_fun hσ x)
        (one_mul (1 : R)) w := by
  apply Subtype.ext
  have hinv : (↑u₂⁻¹ : R) = ⅟(2 : R) := calc
    (↑u₂⁻¹ : R) = ↑u₂⁻¹ * (2 * ⅟(2 : R)) := by rw [mul_invOf_self, mul_one]
    _ = (↑u₂⁻¹ * (u₂ : R)) * ⅟(2 : R) := by rw [← mul_assoc, hu₂]
    _ = ⅟(2 : R) := by rw [Units.inv_mul, one_mul]
  rw [involutionEigenspaceLinearEquiv_apply, coe_eigenProjOfInvolutive_apply, one_smul, ← hinv]

/-- When `2` is invertible in $R$, the $-1$-eigenspace component of
`Module.End.involutionEigenspaceLinearEquiv` agrees with `Module.End.eigenProjOfInvolutive` at
eigenvalue `-1`. -/
theorem snd_involutionEigenspaceLinearEquiv_eq_eigenProjOfInvolutive [Invertible (2 : R)]
    (σ : W →ₗ[R] W) (hσ : σ.comp σ = LinearMap.id) (u₂ : Rˣ) (hu₂ : (u₂ : R) = 2) (w : W) :
    (involutionEigenspaceLinearEquiv σ hσ u₂ hu₂ w).2 =
      eigenProjOfInvolutive
        (show Function.Involutive ⇑σ from fun x ↦ LinearMap.congr_fun hσ x)
        ((neg_mul_neg (1 : R) 1).trans (one_mul 1)) w := by
  apply Subtype.ext
  have hinv : (↑u₂⁻¹ : R) = ⅟(2 : R) := calc
    (↑u₂⁻¹ : R) = ↑u₂⁻¹ * (2 * ⅟(2 : R)) := by rw [mul_invOf_self, mul_one]
    _ = (↑u₂⁻¹ * (u₂ : R)) * ⅟(2 : R) := by rw [← mul_assoc, hu₂]
    _ = ⅟(2 : R) := by rw [Units.inv_mul, one_mul]
  rw [involutionEigenspaceLinearEquiv_apply, coe_eigenProjOfInvolutive_apply, neg_one_smul,
    ← sub_eq_add_neg, ← hinv]

/-- Over `ℚ`, both `eigenspace σ 1` and `eigenspace σ (-1)` of the coordinate-swap involution
`LinearEquiv.prodComm ℚ ℚ ℚ` on `ℚ × ℚ` are nontrivial. -/
theorem nontrivial_eigenspace_one_and_neg_one_prodComm_rat :
    Nontrivial (eigenspace (LinearEquiv.prodComm ℚ ℚ ℚ).toLinearMap 1) ∧
      Nontrivial (eigenspace (LinearEquiv.prodComm ℚ ℚ ℚ).toLinearMap (-1)) :=
  ⟨⟨⟨(1, 1), mem_eigenspace_iff.mpr (one_smul ℚ ((1 : ℚ), (1 : ℚ))).symm⟩, 0,
      fun h ↦ one_ne_zero (congrArg (Prod.fst ∘ Subtype.val) h)⟩,
    ⟨⟨(1, -1), mem_eigenspace_iff.mpr (Prod.ext (by norm_num) (by norm_num))⟩, 0,
      fun h ↦ one_ne_zero (congrArg (Prod.fst ∘ Subtype.val) h)⟩⟩
end InvolutionCommRing

end Module.End

namespace DomMulAct
/-- Finite typeclass transport onto `Mᵈᵐᵃ` along `DomMulAct.mk`. -/
scoped instance instFintype {M : Type*} [Fintype M] : Fintype Mᵈᵐᵃ :=
  Fintype.ofEquiv M DomMulAct.mk

/-- `DomMulAct` preserves finite cardinality. -/
@[simp] theorem card_eq (M : Type*) [Fintype M] :
    Fintype.card Mᵈᵐᵃ = Fintype.card M := Fintype.card_congr DomMulAct.mk.symm

end DomMulAct

namespace DistribMulAction

open scoped DomMulAct

/-- The $G$-invariant $R$-submodule $W^G = \{w \in W \mid \forall g \in G,\, g \cdot w = w\}$ of an
$R$-module $W$ carrying an $R$-linear action of a monoid $G$. -/
def fixedSubmodule (R G W : Type*) [Semiring R] [Monoid G] [AddCommMonoid W] [Module R W]
    [DistribMulAction G W] [SMulCommClass G R W] : Submodule R W where
  carrier := MulAction.fixedPoints G W
  zero_mem' g := smul_zero g
  add_mem' {x y} hx hy g := by rw [smul_add, hx g, hy g]
  smul_mem' r x hx g := by rw [smul_comm g r x, hx g]

/-- The underlying set of `fixedSubmodule R G W` is `MulAction.fixedPoints G W`. -/
@[simp, grind =] theorem coe_fixedSubmodule (R G W : Type*) [Semiring R] [Monoid G]
    [AddCommMonoid W] [Module R W] [DistribMulAction G W] [SMulCommClass G R W] :
    (fixedSubmodule R G W : Set W) = MulAction.fixedPoints G W := rfl

/-- Membership characterization of `fixedSubmodule R G W`. -/
@[grind =] theorem mem_fixedSubmodule_iff {R G W : Type*} [Semiring R] [Monoid G]
    [AddCommMonoid W] [Module R W] [DistribMulAction G W] [SMulCommClass G R W] {w : W} :
    w ∈ fixedSubmodule R G W ↔ ∀ g : G, g • w = w := Iff.rfl

section ReynoldsFiniteGroup
variable (G W : Type*) {R : Type*} [Group G] [Fintype G] [CommRing R] [AddCommGroup W]
  [Module R W] [DistribMulAction G W] [SMulCommClass G R W]
/-- Finite-group Reynolds averaging operator $\pi_G(w) = u^{-1} \sum_{g \in G} g \cdot w$. -/
def reynoldsProj (u : Rˣ) : W →ₗ[R] W where
  toFun w := (↑u⁻¹ : R) • ∑ g : G, g • w
  map_add' x y := by simp only [smul_add, Finset.sum_add_distrib]
  map_smul' c x := by
    simp only [RingHom.id_apply]; rw [smul_comm c (↑u⁻¹ : R), Finset.smul_sum (r := c)]
    exact congrArg ((↑u⁻¹ : R) • ·) (Fintype.sum_congr _ _ fun g ↦ smul_comm g c x)

/-- Definitional formula for `reynoldsProj`. -/
theorem reynoldsProj_def (u : Rˣ) :
    ⇑(reynoldsProj G W u) = fun w : W ↦ (↑u⁻¹ : R) • ∑ g : G, g • w := rfl

/-- Evaluation formula for `reynoldsProj`. -/
@[simp, grind =] theorem reynoldsProj_apply (u : Rˣ) (w : W) :
    reynoldsProj G W u w = (↑u⁻¹ : R) • ∑ g : G, g • w := rfl

/-- Left $G$-invariance $h \cdot \pi_G(w) = \pi_G(w)$ of `DistribMulAction.reynoldsProj`. -/
theorem smul_reynoldsProj_apply (u : Rˣ) (h : G) (w : W) :
    h • reynoldsProj G W u w = reynoldsProj G W u w := by
  rw [reynoldsProj_apply, smul_comm h (↑u⁻¹ : R), Finset.smul_sum]; congr 1; simp_rw [smul_smul]
  exact Fintype.sum_equiv (Equiv.mulLeft h) (fun g ↦ (h * g) • w) (fun g ↦ g • w) fun g ↦ rfl

/-- Right $G$-invariance $\pi_G(h \cdot w) = \pi_G(w)$ of `DistribMulAction.reynoldsProj`. -/
theorem reynoldsProj_smul (u : Rˣ) (h : G) (w : W) :
    reynoldsProj G W u (h • w) = reynoldsProj G W u w := by
  rw [reynoldsProj_apply]; congr 1; simp_rw [smul_smul]
  exact Fintype.sum_equiv (Equiv.mulRight h) (fun g ↦ (g * h) • w) (fun g ↦ g • w) fun g ↦ rfl

/-- For every unit $u \in R^\times$ and $w \in W$, `reynoldsProj G W u w` lies in
`fixedSubmodule R G W`. -/
theorem reynoldsProj_mem_fixedSubmodule (u : Rˣ) (w : W) :
    reynoldsProj G W u w ∈ fixedSubmodule R G W := fun h ↦ smul_reynoldsProj_apply G W u h w

/-- When $(u : R) = |G|$, `reynoldsProj G W u` restricts to the identity on
`fixedSubmodule R G W`. -/
theorem reynoldsProj_apply_of_mem_fixedSubmodule (u : Rˣ) (hu : (u : R) = Fintype.card G)
    {w : W} (hw : w ∈ fixedSubmodule R G W) : reynoldsProj G W u w = w := by
  rw [reynoldsProj_apply, Fintype.sum_congr _ _ hw, Finset.sum_const, Finset.card_univ,
    ← Nat.cast_smul_eq_nsmul R, ← hu, smul_smul, Units.inv_mul, one_smul]

/-- When $(u : R) = |G|$, `reynoldsProj G W u` is an idempotent $R$-linear projection. -/
theorem reynoldsProj_idem (u : Rˣ) (hu : (u : R) = Fintype.card G) :
    (reynoldsProj G W u).comp (reynoldsProj G W u) = reynoldsProj G W u :=
  LinearMap.ext fun w ↦
    reynoldsProj_apply_of_mem_fixedSubmodule G W u hu (reynoldsProj_mem_fixedSubmodule G W u w)

/-- When $(u : R) = |G|$, the image of `reynoldsProj G W u` equals `fixedSubmodule R G W`. -/
theorem range_reynoldsProj_eq_fixedSubmodule (u : Rˣ) (hu : (u : R) = Fintype.card G) :
    LinearMap.range (reynoldsProj G W u) = fixedSubmodule R G W := by
  refine le_antisymm ?_ fun w hw ↦ ⟨w, reynoldsProj_apply_of_mem_fixedSubmodule G W u hu hw⟩
  rintro y ⟨w, rfl⟩; exact reynoldsProj_mem_fixedSubmodule G W u w

/-- When $(u : R) = |G|$, $w - \pi_G(w)$ lies in `LinearMap.ker (reynoldsProj G W u)`. -/
theorem sub_reynoldsProj_mem_ker (u : Rˣ) (hu : (u : R) = Fintype.card G) (w : W) :
    w - reynoldsProj G W u w ∈ LinearMap.ker (reynoldsProj G W u) := by
  have hidem : reynoldsProj G W u (reynoldsProj G W u w) = reynoldsProj G W u w :=
    LinearMap.congr_fun (reynoldsProj_idem G W u hu) w
  rw [LinearMap.mem_ker, map_sub, hidem, sub_self]

/-- Canonical $R$-linear Reynolds direct-sum decomposition $W \simeq_R W^G \times \ker(\pi_G)$
whenever $u \in R^\times$ satisfies $(u : R) = |G|$. -/
def reynoldsSplittingLinearEquiv (u : Rˣ) (hu : (u : R) = Fintype.card G) :
    W ≃ₗ[R] fixedSubmodule R G W × LinearMap.ker (reynoldsProj G W u) where
  toFun w := (⟨reynoldsProj G W u w, reynoldsProj_mem_fixedSubmodule G W u w⟩,
    ⟨w - reynoldsProj G W u w, sub_reynoldsProj_mem_ker G W u hu w⟩)
  map_add' x y := by ext <;> simp only [Prod.mk_add_mk, Submodule.coe_add, map_add]; abel
  map_smul' c x := by
    ext <;> simp only [Prod.smul_mk, SetLike.val_smul, RingHom.id_apply, map_smul, smul_sub]
  invFun p := p.1.1 + p.2.1
  left_inv w := add_sub_cancel (reynoldsProj G W u w) w
  right_inv := by
    rintro ⟨⟨w₀, hw₀⟩, ⟨k, hk⟩⟩
    have hproj : reynoldsProj G W u (w₀ + k) = w₀ := by
      rw [map_add, reynoldsProj_apply_of_mem_fixedSubmodule G W u hu hw₀,
        LinearMap.mem_ker.mp hk, add_zero]
    ext; · exact hproj
    · dsimp only; rw [hproj, add_sub_cancel_left]

/-- Definitional formula for `reynoldsSplittingLinearEquiv`. -/
theorem reynoldsSplittingLinearEquiv_def (u : Rˣ) (hu : (u : R) = Fintype.card G) :
    ⇑(reynoldsSplittingLinearEquiv G W u hu) = fun w ↦
      (⟨reynoldsProj G W u w, reynoldsProj_mem_fixedSubmodule G W u w⟩,
        ⟨w - reynoldsProj G W u w, sub_reynoldsProj_mem_ker G W u hu w⟩) := rfl

/-- Evaluation formula for `reynoldsSplittingLinearEquiv`. -/
@[simp, grind =] theorem reynoldsSplittingLinearEquiv_apply (u : Rˣ) {hu : (u : R) = Fintype.card G}
    (w : W) : reynoldsSplittingLinearEquiv G W u hu w =
      (⟨reynoldsProj G W u w, reynoldsProj_mem_fixedSubmodule G W u w⟩,
        ⟨w - reynoldsProj G W u w, sub_reynoldsProj_mem_ker G W u hu w⟩) := rfl

/-- Inverse evaluation formula for `reynoldsSplittingLinearEquiv`. -/
@[simp, grind =] theorem reynoldsSplittingLinearEquiv_symm_apply (u : Rˣ)
    {hu : (u : R) = Fintype.card G}
    (p : fixedSubmodule R G W × LinearMap.ker (reynoldsProj G W u)) :
    (reynoldsSplittingLinearEquiv G W u hu).symm p = p.1.1 + p.2.1 := rfl

/-- Equivariant rigidity criterion: when $(u : R) = |G|$, `fixedSubmodule R G W` is a subsingleton
if and only if `reynoldsProj G W u = 0`. -/
theorem subsingleton_fixedSubmodule_iff_reynoldsProj_eq_zero (u : Rˣ)
    (hu : (u : R) = Fintype.card G) :
    Subsingleton (fixedSubmodule R G W) ↔ reynoldsProj G W u = 0 := by
  rw [← range_reynoldsProj_eq_fixedSubmodule G W u hu, Submodule.subsingleton_iff_eq_bot,
    LinearMap.range_eq_bot]
end ReynoldsFiniteGroup
/-- Positive `[Nontrivial]` equivariantly rigid witness given by the sign action of `ℤˣ` on `ℚ`. -/
theorem subsingleton_fixedSubmodule_units_int_rat :
    Subsingleton (fixedSubmodule ℚ ℤˣ ℚ) ∧
      reynoldsProj ℤˣ ℚ (Units.mk0 (2 : ℚ) two_ne_zero) = 0 := by
  have hsub : Subsingleton (fixedSubmodule ℚ ℤˣ ℚ) := ⟨fun x y ↦ Subtype.ext <| by
    have hx : (-1 : ℤˣ) • x.1 = x.1 := x.2 (-1); have hy : (-1 : ℤˣ) • y.1 = y.1 := y.2 (-1)
    rw [Units.smul_def, Units.val_neg, Units.val_one, neg_one_zsmul] at hx hy
    rw [CharZero.eq_neg_self_iff.mp hx.symm, CharZero.eq_neg_self_iff.mp hy.symm]⟩
  have hu : ((Units.mk0 (2 : ℚ) two_ne_zero : ℚˣ) : ℚ) = Fintype.card ℤˣ := by
    rw [Units.val_mk0, Fintype.card_units_int, Nat.cast_two]
  exact ⟨hsub, (subsingleton_fixedSubmodule_iff_reynoldsProj_eq_zero ℤˣ ℚ _ hu).mp hsub⟩

/-- Negative `[Nontrivial]` non-rigid witness given by the coordinate-swap action of `(ℤˣ)ᵈᵐᵃ` on
`ℤˣ → ℚ`. -/
theorem not_subsingleton_fixedSubmodule_domMulAct_units_int_rat :
    (∃ (g : (ℤˣ)ᵈᵐᵃ) (w : ℤˣ → ℚ), g • w ≠ w) ∧
      ¬ Subsingleton (fixedSubmodule ℚ (ℤˣ)ᵈᵐᵃ (ℤˣ → ℚ)) ∧
      reynoldsProj (ℤˣ)ᵈᵐᵃ (ℤˣ → ℚ) (Units.mk0 (2 : ℚ) two_ne_zero) ≠ 0 := by
  have hact : ∃ (g : (ℤˣ)ᵈᵐᵃ) (w : ℤˣ → ℚ), g • w ≠ w := by
    refine ⟨DomMulAct.mk (-1 : ℤˣ), fun u ↦ if u = 1 then 1 else 0, fun h ↦ ?_⟩
    have h1 : (if (-1 : ℤˣ) * 1 = 1 then (1 : ℚ) else 0) = 1 := congrFun h 1
    have hne : (-1 : ℤˣ) * 1 ≠ 1 := by
      rw [mul_one]; exact fun hc ↦ by simpa using congrArg Units.val hc
    simp only [hne, ↓reduceIte] at h1; exact zero_ne_one h1
  have hnsub : ¬ Subsingleton (fixedSubmodule ℚ (ℤˣ)ᵈᵐᵃ (ℤˣ → ℚ)) := fun hsub ↦ by
    have hconst : (1 : ℤˣ → ℚ) ∈ fixedSubmodule ℚ (ℤˣ)ᵈᵐᵃ (ℤˣ → ℚ) := by intro g; rfl
    exact one_ne_zero (congrFun (congrArg Subtype.val (hsub.elim ⟨_, hconst⟩ 0)) 1)
  have hu : ((Units.mk0 (2 : ℚ) two_ne_zero : ℚˣ) : ℚ) = Fintype.card (ℤˣ)ᵈᵐᵃ := by
    rw [Units.val_mk0, DomMulAct.card_eq, Fintype.card_units_int, Nat.cast_two]
  exact ⟨hact, hnsub, fun h0 ↦
    hnsub ((subsingleton_fixedSubmodule_iff_reynoldsProj_eq_zero (ℤˣ)ᵈᵐᵃ (ℤˣ → ℚ) _ hu).mpr h0)⟩

end DistribMulAction
