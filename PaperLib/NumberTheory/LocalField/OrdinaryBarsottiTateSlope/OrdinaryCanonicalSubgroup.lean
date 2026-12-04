module

public import PaperLib.NumberTheory.LocalField.OrdinaryBarsottiTateSlope.CartierDuality
public import PaperLib.NumberTheory.LocalField.OrdinaryBarsottiTateSlope.ConnectedEtale
public import PaperLib.NumberTheory.LocalField.OrdinaryBarsottiTateSlope.ConnectedEtaleBT
public import PaperLib.NumberTheory.LocalField.OrdinaryBarsottiTateSlope.ConnectedEtaleSplit
public import PaperLib.NumberTheory.LocalField.OrdinaryBarsottiTateSlope.DimensionDuality
public import PaperLib.NumberTheory.LocalField.OrdinaryBarsottiTateSlope.EtaleQuotient
public import PaperLib.NumberTheory.LocalField.OrdinaryBarsottiTateSlope.FormalLieDuality
public import PaperLib.NumberTheory.LocalField.OrdinaryBarsottiTateSlope.HondaGroup
public import PaperLib.NumberTheory.LocalField.OrdinaryBarsottiTateSlope.InductiveSystem
public import PaperLib.NumberTheory.LocalField.OrdinaryBarsottiTateSlope.StandardGroups
public import PaperLib.NumberTheory.LocalField.OrdinaryBarsottiTateSlope.TateModuleDuality
public import Mathlib.Algebra.CharP.Basic
public import Mathlib.Algebra.Module.Projective
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.FieldTheory.IsSepClosed
public import Mathlib.FieldTheory.Perfect
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.FreeModule.Basic
public import Mathlib.RingTheory.AdicCompletion.Basic
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.LocalRing.ResidueField.Defs
import PaperLib.NumberTheory.LocalField.OrdinaryBarsottiTateSlope.FrobeniusVerschiebung
import PaperLib.NumberTheory.LocalField.OrdinaryBarsottiTateSlope.MultiplicativeFormalLie
import PaperLib.NumberTheory.LocalField.OrdinaryBarsottiTateSlope.StrictHenselianClassification
import Mathlib.FieldTheory.SeparableClosure
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.RingTheory.Artinian.Ring
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.TensorProduct.Maps
import TauCeti.Algebra.TensorProduct.Ideal
import TauCeti.RingTheory.Henselian.Basic
import TauCeti.RingTheory.Idempotents.Connected.Spectrum
import TauCeti.RingTheory.LocalRing.Basic
import TauCeti.RingTheory.PowerSeries.AdicComplete
import TauCeti.RingTheory.PowerSeries.Hensel

/-!
# Ordinary Barsotti-Tate Groups and Canonical Subgroups

This module is the primary entry point for the theory of ordinary Barsotti-Tate (`p`-divisible)
groups over Henselian local rings of residue characteristic `p`, assembling the connected-étale
exact sequence, Serre duality, Frobenius and Verschiebung, dimension duality, formal Lie algebras,
strictly Henselian classification, and character/Tate-module lattice duality.

## Main definitions

- `PaperLib.BarsottiTate.BarsottiTateGroup.IsOrdinary`: predicate that a Barsotti-Tate group `G`
  over a Henselian local ring `R` is ordinary, meaning its identity connected component `G^0` is
  of multiplicative type.
- `PaperLib.BarsottiTate.canonicalSubgroup`: the level-`n` canonical subgroup
  `C_n = G^0[p^n] = connectedComponent (G.level n)` of a Barsotti-Tate group `G` over a Henselian
  local ring `R`.
- `PaperLib.BarsottiTate.canonicalSubgroupIncl`: the canonical closed immersion `C_n ↪ G[p^n]`.
- `PaperLib.BarsottiTate.formalCotangentConnectedBTEquivOfIsoMult`,
  `PaperLib.BarsottiTate.formalLieAlgebraConnectedBTEquivOfIsoMult`: canonical identifications
  `ω_G ≃ₗ[R] ω_{G^0}` and `Lie(G^0) ≃ₗ[R] Lie(G)` over `(p)`-adically complete rings when
  `G^0 ≅ μ_{p^∞}^d`.

## Main results

- `PaperLib.BarsottiTate.BarsottiTateGroup.isOrdinary_iff_connectedHeight_eq_btDim`,
  `PaperLib.BarsottiTate.BarsottiTateGroup.isOrdinary_iff_etaleHeight_eq`: slope/dimension
  characterizations `h^0 = d(G)` and `h^{et} = h - d(G)` of ordinarity.
- `PaperLib.BarsottiTate.BarsottiTateGroup.isOrdinary_of_isEtale`,
  `PaperLib.BarsottiTate.BarsottiTateGroup.isOrdinary_of_isMultiplicative`,
  `PaperLib.BarsottiTate.BarsottiTateGroup.isOrdinary_multiplicativeBT`,
  `PaperLib.BarsottiTate.BarsottiTateGroup.isOrdinary_constantEtaleBT`,
  `PaperLib.BarsottiTate.BarsottiTateGroup.isOrdinary_prod`,
  `PaperLib.BarsottiTate.BarsottiTateGroup.isOrdinary_of_iso`: stability and standard examples.
- `PaperLib.BarsottiTate.BarsottiTateGroup.isOrdinary_serreDual_iff`: Serre duality preserves
  ordinarity (`(G^D).IsOrdinary ↔ G.IsOrdinary`).
- `PaperLib.BarsottiTate.BarsottiTateGroup.isOrdinary_baseChange_localHom`: ordinarity is
  preserved and reflected by every local ring homomorphism between Henselian local rings of
  residue characteristic `p`.
- `PaperLib.BarsottiTate.ordinary_splitIso_of_perfectField`,
  `PaperLib.BarsottiTate.exists_iso_multiplicativeBT_connectedBT_of_isOrdinary`,
  `PaperLib.BarsottiTate.exists_iso_constantEtaleBT_etaleBT`,
  `PaperLib.BarsottiTate.formalLieAlgebra_free_of_isOrdinary_strictlyHenselian`,
  `PaperLib.BarsottiTate.formalLieAlgebra_projective_of_isOrdinary_strictlyHenselian`,
  `PaperLib.BarsottiTate.formalLieAlgebra_finrank_of_isOrdinary_strictlyHenselian`:
  perfect-field splitting, strictly Henselian classification, and freeness/rank of `Lie(G)`.
- `PaperLib.BarsottiTate.canonicalSubgroup_finrank`,
  `PaperLib.BarsottiTate.canonicalSubgroup_isShortExact`,
  `PaperLib.BarsottiTate.canonicalSubgroup_exact_level`,
  `PaperLib.BarsottiTate.canonicalSubgroup_cartierDual_etale`,
  `PaperLib.BarsottiTate.canonicalSubgroup_iso_iterFrobeniusKernel_field`,
  `PaperLib.BarsottiTate.canonicalSubgroup_baseChange_residue_iso_iterFrobeniusKernel`,
  `PaperLib.BarsottiTate.canonicalSubgroup_unique_lift`: order, exactness, uniqueness, and
  canonical lifting of the iterated Frobenius kernel `ker(F^n)`.
- `PaperLib.BarsottiTate.ordinary_characterLattice_free_rank`,
  `PaperLib.BarsottiTate.characterPairing_isPerfect_connectedBT_of_isOrdinary`,
  `PaperLib.BarsottiTate.ordinary_tateModule_free_rank`,
  `PaperLib.BarsottiTate.tatePairing_isPerfect_etaleBT`,
  `PaperLib.BarsottiTate.ordinary_tateModule_free_rank_of_sepClosed`,
  `PaperLib.BarsottiTate.ordinary_characterLattice_free_rank_of_sepClosed`,
  `PaperLib.BarsottiTate.ordinary_tateModule_free_rank_of_algClosed`,
  `PaperLib.BarsottiTate.ordinary_characterLattice_free_rank_of_algClosed`,
  `PaperLib.BarsottiTate.ordinary_finrank_characterLattice_add_tateModule`:
  character-lattice and Tate-module freeness, perfect pairings, and rank sum `d + (h - d) = h`.
- `PaperLib.BarsottiTate.isConnected_hondaBT`,
  `PaperLib.BarsottiTate.not_isOrdinary_hondaBT`,
  `PaperLib.BarsottiTate.isOrdinary_prod_multiplicative_constantEtale`: non-ordinarity of
  connected height-`≥ 2` Honda formal groups contrasting with ordinary mixed products.

## References

- J. Tate (1967), *p-divisible groups*, in Proc. Conf. Local Fields (Driebergen, 1966),
  Springer, 158-183.
- M. Demazure (1972), *Lectures on p-Divisible Groups*, Lecture Notes in Math. 302, Springer.
- W. Messing (1972), *The Crystals Associated to Barsotti-Tate Groups*, Lecture Notes in Math. 264,
  Springer, Ch. I-II.
- H. Hida (2004), *p-Adic Automorphic Forms on Shimura Varieties*, Springer Monographs in
  Mathematics, Springer, Ch. 6.

All declarations in this module are proved unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).
-/

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry
open Opposite TauCeti TauCeti.FiniteLocallyFreeCommAffineGroupSchemeCat
open TauCeti.AlgebraicGeometry
open scoped TensorProduct

universe u

public section

namespace PaperLib.BarsottiTate

/-! ## Section 1: Ordinary Barsotti-Tate Groups -/

section Helpers

private lemma finrank_eq_of_iso {R : Type u} [CommRing R] {H₁ H₂ : FiniteGroupScheme R}
    (e : H₁ ≅ H₂) (x : Spec (CommRingCat.of R)) :
    H₁.obj.obj.X.hom.finrank x = H₂.obj.obj.X.hom.finrank x := by
  have hcomp : ((forgetToGrp R).map e.hom).hom.hom.left ≫ H₂.obj.obj.X.hom = H₁.obj.obj.X.hom :=
    Over.w ((forgetToGrp R).map e.hom).hom.hom
  have hIso : IsIso ((forgetToGrp R).map e.hom).hom.hom.left :=
    Functor.map_isIso (forgetToGrp R ⋙ Grp.forget _ ⋙ Over.forget _) e.hom
  rw [← hcomp]
  exact congrFun (@Scheme.Hom.finrank_comp_left_of_isIso _ _ _
    ((forgetToGrp R).map e.hom).hom.hom.left H₂.obj.obj.X.hom hIso inferInstance inferInstance) x

private lemma connectedSpace_primeSpectrum_of_localRing {R : Type u} [CommRing R] [IsLocalRing R] :
    ConnectedSpace (PrimeSpectrum R) :=
  (TauCeti.connectedSpace_primeSpectrum_iff_idempotent_eq_zero_or_one).mpr fun _ he ↦
    he.eq_zero_or_eq_one_of_isLocalRing

private lemma charP_residueField_of_charP {R : Type u} [CommRing R] [IsLocalRing R] {p : ℕ}
    [Fact p.Prime] [CharP R p] : CharP (IsLocalRing.ResidueField R) p :=
  (CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime)).mpr <| by
    rw [← map_natCast (IsLocalRing.residue R), CharP.cast_eq_zero R p, map_zero]

private lemma connectedComponent_finrank_eq {R : Type u} [CommRing R] [HenselianLocalRing R]
    {p : ℕ} [Fact p.Prime] {h : ℕ} (G : BarsottiTateGroup R p h) (n : ℕ)
    (x : Spec (CommRingCat.of R)) :
    (connectedComponent (G.level n)).obj.obj.X.hom.finrank x = p ^ (n * connectedHeight G) :=
  (connectedBT G).order_eq n x

private lemma isShortExact_prodInl_prodSnd {R : Type u} [CommRing R]
    (G H : FiniteGroupScheme R) :
    IsShortExact (prodLift (𝟙 G) (zeroHom G H)) (prodSnd G H) := by
  have hcomp : prodLift (𝟙 G) (zeroHom G H) ≫ prodSnd G H = zeroHom G H := prodLift_snd _ _
  have hflat : Flat ((forgetToGrp R).map (prodSnd G H)).hom.hom.left := by
    have : Flat G.obj.obj.X.hom :=
      ((finiteLocallyFreeCommAffineGroupSchemeProperty_iff _ _).mp G.property).2.1
    change Flat (pullback.snd G.obj.obj.X.hom H.obj.obj.X.hom)
    infer_instance
  have hsurj : Surjective ((forgetToGrp R).map (prodSnd G H)).hom.hom.left := by
    let F := forgetToGrp R ⋙ Grp.forget _ ⋙ Over.forget _
    have h1 : prodLift (zeroHom H G) (𝟙 H) ≫ prodSnd G H = 𝟙 H := prodLift_snd _ _
    have hsplit : F.map (prodLift (zeroHom H G) (𝟙 H)) ≫ F.map (prodSnd G H) =
        𝟙 (F.obj H) := by
      rw [← F.map_comp, h1, F.map_id]
    refine ⟨fun y ↦ ⟨(F.map (prodLift (zeroHom H G) (𝟙 H))).base y, ?_⟩⟩
    have hbase := congrArg (fun m ↦ m.base y) hsplit
    exact hbase
  have hker := isShortExact_kerι (prodSnd G H) hsurj
  obtain ⟨α, hα, _⟩ := hker.isKernel (prodLift (𝟙 G) (zeroHom G H)) hcomp
  have hα_iso : IsIso α := by
    let β : kerObj (prodSnd G H) ⟶ G := kerι (prodSnd G H) ≫ prodFst G H
    have hαβ : α ≫ β = 𝟙 G := by
      simp only [β, ← Category.assoc, hα, prodLift_fst]
    have hβα : β ≫ α = 𝟙 (kerObj (prodSnd G H)) := by
      have : Mono (kerι (prodSnd G H)) := hker.mono_left
      apply (cancel_mono (kerι (prodSnd G H))).mp
      rw [Category.id_comp, Category.assoc, hα]
      apply prod_hom_ext
      · rw [Category.assoc, prodLift_fst, Category.comp_id]
      · rw [Category.assoc, prodLift_snd, comp_zeroHom, kerι_comp]
    exact ⟨⟨β, hαβ, hβα⟩⟩
  exact hker.of_iso (asIso α).symm (Iso.refl _) (Iso.refl _) (by simp [← hα]) (by simp)

private lemma isLocalRing_tensor_residueField_aux {R : Type u} [CommRing R] [IsLocalRing R]
    {A : Type u} [CommRing A] [Algebra R A] [Module.Finite R A] [IsLocalRing A] :
    IsLocalRing (IsLocalRing.ResidueField R ⊗[R] A) := by
  let k := IsLocalRing.ResidueField R
  let 𝔪 := IsLocalRing.maximalIdeal R
  have hle : 𝔪.map (algebraMap R A) ≤ IsLocalRing.maximalIdeal A :=
    Ideal.map_le_iff_le_comap.mpr <| (IsLocalRing.eq_maximalIdeal
      (Ideal.isMaximal_comap_of_isIntegral_of_isMaximal (algebraMap R A)
        (fun x ↦ (Algebra.IsIntegral.of_finite R A).isIntegral x)
        (IsLocalRing.maximalIdeal A))).ge
  have : Nontrivial (A ⧸ 𝔪.map (algebraMap R A)) := Ideal.Quotient.nontrivial_iff.mpr
    (ne_top_of_le_ne_top (IsLocalRing.maximalIdeal.isMaximal A).ne_top hle)
  have : IsLocalRing (A ⧸ 𝔪.map (algebraMap R A)) :=
    IsLocalRing.of_surjective' (Ideal.Quotient.mk _) Ideal.Quotient.mk_surjective
  let eRk : (R ⧸ 𝔪) ≃ₐ[R] k := (Ideal.quotientEquivAlgOfEq R IsLocalRing.ker_residue.symm).trans
    (Ideal.quotientKerAlgEquivOfSurjective (f := Algebra.ofId R k) IsLocalRing.residue_surjective)
  exact ((Algebra.TensorProduct.quotIdealMapEquivQuotTensor A 𝔪).toRingEquiv.trans
    (Algebra.TensorProduct.congr (R := R) eRk
      (AlgEquiv.refl : A ≃ₐ[R] A)).toRingEquiv).isLocalRing

private lemma isLocalRing_tensor_field_of_local_counit_aux {k L K : Type u} [Field k]
    [CommRing L] [Algebra k L] [Module.Finite k L] [IsLocalRing L] [Field K] [Algebra k K]
    (ε : L →ₐ[k] k) : IsLocalRing (K ⊗[k] L) := by
  have : IsArtinianRing L := IsArtinianRing.of_finite k L
  have hmax : RingHom.ker ε.toRingHom = IsLocalRing.maximalIdeal L :=
    IsLocalRing.eq_maximalIdeal
      (RingHom.ker_isMaximal_of_surjective ε.toRingHom fun c ↦ ⟨algebraMap k L c, ε.commutes c⟩)
  obtain ⟨N, hN⟩ := IsArtinianRing.isNilpotent_jacobson L
  have hjac : IsLocalRing.maximalIdeal L = Ring.jacobson L := by
    rw [← Ideal.jacobson_bot]; exact (IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top).symm
  have hnil : ∀ x ∈ RingHom.ker ε.toRingHom, IsNilpotent x := fun x hx ↦ ⟨N, by
    rw [← Ideal.mem_bot, ← Ideal.zero_eq_bot, ← hN]
    exact Ideal.pow_mem_pow (hjac ▸ hmax ▸ hx) N⟩
  let εK : K ⊗[k] L →ₐ[K] K :=
    (Algebra.TensorProduct.rid k K K).toAlgHom.comp (Algebra.TensorProduct.map (AlgHom.id K K) ε)
  have hker_nil : ∀ z ∈ RingHom.ker εK.toRingHom, IsNilpotent z := by
    intro z hz
    have hsub : z - algebraMap K (K ⊗[k] L) (εK z) ∈ nilradical (K ⊗[k] L) := by
      refine TensorProduct.inductionOn z (fun c x ↦ ?_) (fun z₁ z₂ h₁ h₂ ↦ ?_)
      · have h1 : (c * algebraMap k K (ε x)) ⊗ₜ[k] (1 : L) = c ⊗ₜ[k] algebraMap k L (ε x) := by
          rw [show algebraMap k L (ε x) = ε x • (1 : L) from Algebra.algebraMap_eq_smul_one _,
            TensorProduct.tmul_smul, TensorProduct.smul_tmul',
            show ε x • c = c * algebraMap k K (ε x) by rw [Algebra.smul_def, mul_comm]]
        rw [show c ⊗ₜ[k] x - algebraMap K (K ⊗[k] L) (εK (c ⊗ₜ[k] x)) =
            (c ⊗ₜ[k] (1 : L)) * ((1 : K) ⊗ₜ[k] (x - algebraMap k L (ε x))) by
          rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul,
            show εK (c ⊗ₜ[k] x) = c * algebraMap k K (ε x) by
              simp [εK, Algebra.smul_def, mul_comm],
            Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply,
            TensorProduct.tmul_sub, h1]]
        exact Ideal.mul_mem_left _ _ ((hnil _ (by simp)).map
          (Algebra.TensorProduct.includeRight (R := k) (A := K) (B := L)).toRingHom)
      · rw [show (z₁ + z₂) - algebraMap K (K ⊗[k] L) (εK (z₁ + z₂)) =
            (z₁ - algebraMap K (K ⊗[k] L) (εK z₁)) + (z₂ - algebraMap K (K ⊗[k] L) (εK z₂)) by
          rw [map_add, map_add]; abel]
        exact Ideal.add_mem _ h₁ h₂
    have hz0 : εK z = 0 := hz; rwa [hz0, map_zero, sub_zero] at hsub
  have : Nontrivial (K ⊗[k] L) := εK.toRingHom.domain_nontrivial
  refine IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun z ↦ ?_
  by_cases h : εK z = 0
  · right; simpa [sub_eq_add_neg] using (hker_nil z h).neg.isUnit_one_add
  · left
    have hcz : εK (algebraMap K (K ⊗[k] L) (εK z)⁻¹ * z - 1) = 0 := by
      rw [map_sub, map_mul, map_one, εK.commutes]; exact sub_eq_zero.mpr (inv_mul_cancel₀ h)
    have hu := (hker_nil _ hcz).isUnit_one_add; rw [add_sub_cancel] at hu
    exact isUnit_of_mul_isUnit_right hu

private lemma isLocalRing_tensor_of_tower {R S kR kS A B : Type u} [CommRing R] [CommRing S]
    [Field kR] [Field kS] [CommRing A] [CommRing B] [Algebra R S] [Algebra R kR] [Algebra S kS]
    [Algebra kR kS] [Algebra R kS] [IsScalarTower R S kS] [IsScalarTower R kR kS]
    [Algebra R A] [Module.Finite R A] [Algebra S B] [IsLocalRing (kR ⊗[R] A)]
    (εA : A →ₐ[R] R) (eBS : B ≃ₐ[S] S ⊗[R] A) : IsLocalRing (kS ⊗[S] B) := by
  let εkR_R : kR ⊗[R] A →ₐ[R] kR :=
    Algebra.TensorProduct.lift (AlgHom.id R kR) ((Algebra.ofId R kR).comp εA)
      fun _ _ ↦ Commute.all _ _
  let εkR : kR ⊗[R] A →ₐ[kR] kR :=
    { εkR_R with
      commutes' := fun c ↦ by
        change εkR_R (c ⊗ₜ[R] 1) = c
        simp [εkR_R] }
  have : IsLocalRing (kS ⊗[kR] (kR ⊗[R] A)) :=
    isLocalRing_tensor_field_of_local_counit_aux εkR
  let e1 : kS ⊗[S] B ≃ₐ[S] kS ⊗[S] (S ⊗[R] A) :=
    Algebra.TensorProduct.congr (AlgEquiv.refl : kS ≃ₐ[S] kS) eBS
  let e2 : kS ⊗[S] (S ⊗[R] A) ≃ₐ[kS] kS ⊗[R] A :=
    Algebra.TensorProduct.cancelBaseChange R S kS kS A
  let e3 : kS ⊗[kR] (kR ⊗[R] A) ≃ₐ[kS] kS ⊗[R] A :=
    Algebra.TensorProduct.cancelBaseChange R kR kS kS A
  exact ((e1.toRingEquiv.trans e2.toRingEquiv).trans e3.toRingEquiv.symm).symm.isLocalRing

private lemma isLocalRing_baseChange_localHom {R S : Type u} [CommRing R] [CommRing S]
    [IsLocalRing R] [IsLocalRing S] (φ : R →+* S) [IsLocalHom φ] (H : FiniteGroupScheme R)
    [IsLocalRing (coordinateHopfAlgebra R H)] :
    IsLocalRing (coordinateHopfAlgebra S ((baseChangeFiniteGroupScheme φ).obj H)) := by
  let : Algebra R S := φ.toAlgebra
  let : Algebra (IsLocalRing.ResidueField R) (IsLocalRing.ResidueField S) :=
    (IsLocalRing.ResidueField.map φ).toAlgebra
  let : Algebra R (IsLocalRing.ResidueField S) :=
    ((algebraMap S (IsLocalRing.ResidueField S)).comp φ).toAlgebra
  have : IsScalarTower R S (IsLocalRing.ResidueField S) :=
    IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower R (IsLocalRing.ResidueField R) (IsLocalRing.ResidueField S) :=
    IsScalarTower.of_algebraMap_eq fun r ↦ by
      change IsLocalRing.residue S (φ r) =
        IsLocalRing.ResidueField.map φ (IsLocalRing.residue R r)
      exact (IsLocalRing.ResidueField.map_residue φ r).symm
  have : IsLocalRing (IsLocalRing.ResidueField R ⊗[R] coordinateHopfAlgebra R H) :=
    isLocalRing_tensor_residueField_aux
  let eIso := coordHopfBaseChangeIso (R := R) (S := S) H
  let eBS : coordinateHopfAlgebra S ((baseChangeFiniteGroupScheme φ).obj H) ≃ₐ[S]
      S ⊗[R] coordinateHopfAlgebra R H :=
    AlgEquiv.ofBijective
      (FiniteLocallyFreeBicommutativeHopfAlgCat.toBialgHom eIso.hom).toAlgHom
      (ConcreteCategory.bijective_of_isIso eIso.hom)
  exact isLocalRing_of_tensor_residueField <|
    isLocalRing_tensor_of_tower (R := R) (S := S) (kR := IsLocalRing.ResidueField R)
      (kS := IsLocalRing.ResidueField S) (A := coordinateHopfAlgebra R H)
      (B := coordinateHopfAlgebra S ((baseChangeFiniteGroupScheme φ).obj H))
      (Bialgebra.counitAlgHom R (coordinateHopfAlgebra R H)) eBS

private lemma connectedComponent_iso_of_isShortExact {R : Type u} [CommRing R]
    [HenselianLocalRing R] {K G Q : FiniteGroupScheme R} {i : K ⟶ G} {π : G ⟶ Q}
    (hex : IsShortExact i π) [IsLocalRing (coordinateHopfAlgebra R K)]
    (hQ : Etale Q.obj.obj.X.hom) :
    ∃ e : K ≅ connectedComponent G, e.hom ≫ connectedIncl G = i := by
  have h1 : i ≫ etaleProj G = zeroHom K (etaleQuotient G) :=
    hom_eq_zero_of_connected_to_etale (etale_etaleQuotient G) (i ≫ etaleProj G)
  obtain ⟨α, hα, _⟩ := (connectedEtale_isShortExact G).isKernel i h1
  have h2 : connectedIncl G ≫ π = zeroHom (connectedComponent G) Q := by
    have : IsLocalRing (coordinateHopfAlgebra R (connectedComponent G)) :=
      (henselianLocalRing_coordinateHopfAlgebra_connectedComponent G).toIsLocalRing
    exact hom_eq_zero_of_connected_to_etale hQ (connectedIncl G ≫ π)
  obtain ⟨β, hβ, _⟩ := hex.isKernel (connectedIncl G) h2
  have : Mono i := hex.mono_left
  have : Mono (connectedIncl G) := mono_connectedIncl G
  have hαβ : α ≫ β = 𝟙 K := (cancel_mono i).mp (by rw [Category.assoc, hβ, hα, Category.id_comp])
  have hβα : β ≫ α = 𝟙 (connectedComponent G) :=
    (cancel_mono (connectedIncl G)).mp (by rw [Category.assoc, hα, hβ, Category.id_comp])
  exact ⟨⟨α, β, hαβ, hβα⟩, hα⟩

end Helpers

section OrdinaryBarsottiTate

variable {R : Type u} [CommRing R] [HenselianLocalRing R] {p : ℕ} [Fact p.Prime]

/-- Over a `(p)`-adically complete Henselian local ring `R`, if `G^0 ≅ μ_{p^∞}^d`, then
restriction along `G^0 ↪ G` induces an `R`-linear equivalence `ω_G ≃ₗ[R] ω_{G^0}`. -/
noncomputable def formalCotangentConnectedBTEquivOfIsoMult
    [IsAdicComplete (Ideal.span {(p : R)}) R] {h d : ℕ} (G : BarsottiTateGroup R p h)
    (e : BarsottiTateIso (connectedBT G) (multiplicativeBT R p d)) :
    formalCotangent G ≃ₗ[R] formalCotangent (connectedBT G) := by
  let incl : formalCotangent G →ₗ[R] formalCotangent (connectedBT G) :=
    formalCotangentMap (connectedBTIncl G)
  let eCot : formalCotangent (connectedBT G) ≃ₗ[R] formalCotangent (multiplicativeBT R p d) :=
    LinearEquiv.ofLinearMap (formalCotangentMap e.inv) (formalCotangentMap e.hom)
      (by rw [← formalCotangentMap_comp, e.inv_hom_id, formalCotangentMap_id])
      (by rw [← formalCotangentMap_comp, e.hom_inv_id, formalCotangentMap_id])
  let eqMult : formalCotangent (connectedBT G) ≃ₗ[R] (Fin d → R) :=
    eCot.trans (formalCotangentMultiplicativeEquiv (R := R) (p := p) d)
  let f : formalCotangent G →ₗ[R] (Fin d → R) := eqMult.toLinearMap.comp incl
  have hinj : Function.Injective incl := fun x y hxy ↦ formalCotangent_ext fun n ↦ by
    have hn := congrArg (fun z : formalCotangent (connectedBT G) ↦ z.1 n) hxy
    rw [formalCotangentMap_apply, formalCotangentMap_apply] at hn
    exact (cotangentSpaceConnectedEquiv (G.level n)).injective <| by
      rw [cotangentSpaceConnectedEquiv_apply, cotangentSpaceConnectedEquiv_apply]
      exact hn
  have hf_surj : Function.Surjective f := fun v ↦ by
    let w : Fin d → cotangentSpace (connectedComponent (G.level 1)) := fun i ↦
      cotangentSpaceMap (e.hom.app 1)
        ((cotangentSpaceMultiplicativeEquiv (R := R) (p := p) d 1).symm (Pi.single i 1))
    choose u hu using fun i : Fin d ↦
      formalCotangentProj_surjective G 1 ((cotangentSpaceConnectedEquiv (G.level 1)).symm (w i))
    let g : (Fin d → R) →ₗ[R] formalCotangent G :=
      ∑ i : Fin d, (LinearMap.proj i).smulRight (u i)
    let hM : (Fin d → R) →ₗ[R] (Fin d → R) := f.comp g
    let A : Matrix (Fin d) (Fin d) R := LinearMap.toMatrix' hM
    let I1 : Ideal R := Ideal.span {((p ^ 1 : ℕ) : R)}
    let mk1 : R →+* R ⧸ I1 := Ideal.Quotient.mk I1
    have hA_mod : mk1.mapMatrix A = 1 := by
      ext j i
      rw [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.one_apply]
      dsimp only [A]
      rw [LinearMap.toMatrix'_apply]
      have hg_single : g (Pi.single i 1) = u i := by
        simp only [g, LinearMap.sum_apply, LinearMap.smulRight_apply, LinearMap.proj_apply,
          Pi.single_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ,
          ↓reduceIte]
      rw [LinearMap.comp_apply, hg_single]
      have hmk := mk_formalCotangentMultiplicativeEquiv (R := R) (p := p) d
        (formalCotangentMap e.inv (incl (u i))) 1 j
      have hu1 : (u i).1 1 = (cotangentSpaceConnectedEquiv (G.level 1)).symm (w i) :=
        (formalCotangentProj_apply G 1 (u i)).symm.trans (hu i)
      have hstep1 : (incl (u i)).1 1 = w i := by
        rw [formalCotangentMap_apply]
        change cotangentSpaceMap (connectedIncl (G.level 1)) ((u i).1 1) = w i
        rw [hu1, ← cotangentSpaceConnectedEquiv_apply]
        exact (cotangentSpaceConnectedEquiv (G.level 1)).apply_symm_apply (w i)
      have hstep2 : (formalCotangentMap e.inv (incl (u i))).1 1 =
          (cotangentSpaceMultiplicativeEquiv (R := R) (p := p) d 1).symm (Pi.single i 1) := by
        have hcomp1 : (e.inv.app 1) ≫ (e.hom.app 1) = 𝟙 ((multiplicativeBT R p d).level 1) := by
          rw [← BarsottiTateHom.comp_app, e.inv_hom_id, BarsottiTateHom.id_app]
        rw [formalCotangentMap_apply, hstep1]
        change cotangentSpaceMap (e.inv.app 1) (cotangentSpaceMap (e.hom.app 1)
          ((cotangentSpaceMultiplicativeEquiv (R := R) (p := p) d 1).symm (Pi.single i 1))) = _
        rw [← LinearMap.comp_apply, ← cotangentSpaceMap_comp, hcomp1, cotangentSpaceMap_id,
          LinearMap.id_apply]
      rw [hstep2, LinearEquiv.apply_symm_apply] at hmk
      change mk1 (f (u i) j) = _
      have hf_eq : f (u i) j = formalCotangentMultiplicativeEquiv (R := R) (p := p) d
          (formalCotangentMap e.inv (incl (u i))) j := rfl
      rw [hf_eq, hmk, Pi.single_apply]
    have hdet_mod : mk1 A.det = mk1 1 := by
      rw [RingHom.map_det, hA_mod, Matrix.det_one, map_one]
    have hsub_mem : A.det - 1 ∈ Ideal.span {(p : R)} := by
      have h1 : A.det - 1 ∈ I1 := Ideal.Quotient.eq.mp hdet_mod
      simpa [I1] using h1
    have hsub_jac : A.det - 1 ∈ Ring.jacobson R :=
      (IsAdicComplete.le_jacobson (I := Ideal.span {(p : R)})) hsub_mem
    have hdet_unit : IsUnit A.det := by
      have h := (Ring.mem_jacobson_iff.mp hsub_jac) 1
      simpa using h
    have hAAinv : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A hdet_unit
    refine ⟨g (A⁻¹.mulVec v), ?_⟩
    change hM (A⁻¹.mulVec v) = v
    rw [← LinearMap.toMatrix'_mulVec, Matrix.mulVec_mulVec, hAAinv, Matrix.one_mulVec]
  have hsurj : Function.Surjective incl := fun y ↦ by
    obtain ⟨x, hx⟩ := hf_surj (eqMult y)
    exact ⟨x, eqMult.injective hx⟩
  exact LinearEquiv.ofBijective incl ⟨hinj, hsurj⟩

/-- Over a `(p)`-adically complete Henselian local ring `R`, if `G^0 ≅ μ_{p^∞}^d`, then
`Lie(G^0) ≃ₗ[R] Lie(G)`. -/
noncomputable def formalLieAlgebraConnectedBTEquivOfIsoMult
    [IsAdicComplete (Ideal.span {(p : R)}) R] {h d : ℕ} (G : BarsottiTateGroup R p h)
    (e : BarsottiTateIso (connectedBT G) (multiplicativeBT R p d)) :
    formalLieAlgebra (connectedBT G) ≃ₗ[R] formalLieAlgebra G :=
  (formalCotangentConnectedBTEquivOfIsoMult G e).dualMap

/-- Evaluation of `formalCotangentConnectedBTEquivOfIsoMult` is restriction along `G^0 ↪ G`. -/
@[simp] theorem formalCotangentConnectedBTEquivOfIsoMult_apply
    [IsAdicComplete (Ideal.span {(p : R)}) R] {h d : ℕ} (G : BarsottiTateGroup R p h)
    (e : BarsottiTateIso (connectedBT G) (multiplicativeBT R p d)) (x : formalCotangent G) :
    formalCotangentConnectedBTEquivOfIsoMult G e x = formalCotangentMap (connectedBTIncl G) x := by
  dsimp only [formalCotangentConnectedBTEquivOfIsoMult]
  exact LinearEquiv.ofBijective_apply (formalCotangentMap (connectedBTIncl G)) x

/-- Evaluation of `formalLieAlgebraConnectedBTEquivOfIsoMult` is pushforward along `G^0 ↪ G`. -/
@[simp] theorem formalLieAlgebraConnectedBTEquivOfIsoMult_apply
    [IsAdicComplete (Ideal.span {(p : R)}) R] {h d : ℕ} (G : BarsottiTateGroup R p h)
    (e : BarsottiTateIso (connectedBT G) (multiplicativeBT R p d))
    (D : formalLieAlgebra (connectedBT G)) (x : formalCotangent G) :
    formalLieAlgebraConnectedBTEquivOfIsoMult G e D x =
      D (formalCotangentMap (connectedBTIncl G) x) := by
  change D (formalCotangentConnectedBTEquivOfIsoMult G e x) = _
  rw [formalCotangentConnectedBTEquivOfIsoMult_apply]

/-- A Barsotti-Tate group `G` over a Henselian local ring `R` is **ordinary** if its identity
connected component `G^0` is of multiplicative type. -/
def BarsottiTateGroup.IsOrdinary {h : ℕ} (G : BarsottiTateGroup R p h) : Prop :=
  (connectedBT G).IsMultiplicative

/-- Definitional characterization of ordinarity: `G` is ordinary iff `G^0` is of multiplicative
type. -/
theorem BarsottiTateGroup.isOrdinary_iff {h : ℕ} (G : BarsottiTateGroup R p h) :
    G.IsOrdinary ↔ (connectedBT G).IsMultiplicative := Iff.rfl

/-- Over a Henselian local ring of residue characteristic `p`, `G` is ordinary if and only if
its connected height equals its dimension: `h^0 = d(G)`. -/
theorem BarsottiTateGroup.isOrdinary_iff_connectedHeight_eq_btDim
    [CharP (IsLocalRing.ResidueField R) p] {h : ℕ} (G : BarsottiTateGroup R p h) :
    G.IsOrdinary ↔ connectedHeight G = btDim G := by
  rw [BarsottiTateGroup.isOrdinary_iff, isMultiplicative_iff_btDim_eq_height, btDim_connectedBT,
    eq_comm]

/-- Over a Henselian local ring of residue characteristic `p`, `G` is ordinary if and only if
its étale height equals `h - d(G)`. -/
theorem BarsottiTateGroup.isOrdinary_iff_etaleHeight_eq
    [CharP (IsLocalRing.ResidueField R) p] {h : ℕ} (G : BarsottiTateGroup R p h) :
    G.IsOrdinary ↔ etaleHeight G = h - btDim G := by
  rw [BarsottiTateGroup.isOrdinary_iff_connectedHeight_eq_btDim]
  have hsum := connectedHeight_add_etaleHeight G
  have hle := btDim_le_connectedHeight G
  omega

/-- Every étale Barsotti-Tate group over a Henselian local ring is ordinary. -/
theorem BarsottiTateGroup.isOrdinary_of_isEtale {h : ℕ} {G : BarsottiTateGroup R p h}
    (hEt : G.IsEtale) : G.IsOrdinary := by
  rw [BarsottiTateGroup.isOrdinary_iff, BarsottiTateGroup.isMultiplicative_def,
    BarsottiTateGroup.isEtale_def]
  intro n
  have hZ : IsZero (connectedComponent (G.level n)) :=
    (G.isEtale_iff_isZero_connectedComponent).mp hEt n
  have hZD : IsZero (cartierDualObj (connectedComponent (G.level n))) :=
    IsZero.of_iso isZero_cartierDualObj_trivial
      ((cartierDualFunctor R).mapIso (hZ.iso (isZero_trivialObj R)).symm.op)
  have e : cartierDualObj (connectedComponent (G.level n)) ≅ (constantEtaleBT R p 0).level n :=
    hZD.iso (isZero_of_finrank_eq_one _ fun x ↦ by
      simp [(constantEtaleBT R p 0).order_eq n x])
  exact etale_of_iso e.symm (etale_constantEtaleBT_level R p 0 n)

/-- Every multiplicative-type Barsotti-Tate group over a Henselian local ring of residue
characteristic `p` is ordinary. -/
theorem BarsottiTateGroup.isOrdinary_of_isMultiplicative [CharP (IsLocalRing.ResidueField R) p]
    {h : ℕ} {G : BarsottiTateGroup R p h} (hM : G.IsMultiplicative) : G.IsOrdinary := by
  rw [BarsottiTateGroup.isOrdinary_iff_connectedHeight_eq_btDim]
  have hdim : btDim G = h := (isMultiplicative_iff_btDim_eq_height G).mp hM
  have hle₁ : btDim G ≤ connectedHeight G := btDim_le_connectedHeight G
  have hsum : connectedHeight G + etaleHeight G = h := connectedHeight_add_etaleHeight G
  omega

/-- The standard multiplicative Barsotti-Tate group `μ_{p^∞}^d` is ordinary over any Henselian
local ring of residue characteristic `p`. -/
theorem BarsottiTateGroup.isOrdinary_multiplicativeBT [CharP (IsLocalRing.ResidueField R) p]
    (d : ℕ) : (multiplicativeBT R p d).IsOrdinary :=
  BarsottiTateGroup.isOrdinary_of_isMultiplicative
    (BarsottiTateGroup.isMultiplicative_multiplicativeBT d)

/-- The standard constant étale Barsotti-Tate group `(ℚ_p / ℤ_p)^r` is ordinary. -/
theorem BarsottiTateGroup.isOrdinary_constantEtaleBT (r : ℕ) :
    (constantEtaleBT R p r).IsOrdinary :=
  BarsottiTateGroup.isOrdinary_of_isEtale (BarsottiTateGroup.isEtale_constantEtaleBT r)

/-- Connected height is additive on short exact sequences of Barsotti-Tate groups. -/
theorem isShortExactBT_connectedHeight_add {h₀ h h₁ : ℕ}
    {G₀ : BarsottiTateGroup R p h₀} {G : BarsottiTateGroup R p h} {G₁ : BarsottiTateGroup R p h₁}
    {i : BarsottiTateHom G₀ G} {π : BarsottiTateHom G G₁} (hex : IsShortExactBT i π) :
    connectedHeight G = connectedHeight G₀ + connectedHeight G₁ := by
  let x₀ : Spec (CommRingCat.of R) := ⟨IsLocalRing.maximalIdeal R, inferInstance⟩
  have hmul := (hex.level 1).connectedComponent.finrank_eq_mul x₀
  have hG := connectedComponent_finrank_eq G 1 x₀
  have hG₀ := connectedComponent_finrank_eq G₀ 1 x₀
  have hG₁ := connectedComponent_finrank_eq G₁ 1 x₀
  simp only [one_mul] at hG hG₀ hG₁
  rw [hG, hG₀, hG₁, ← pow_add] at hmul
  exact Nat.pow_right_injective (Fact.out : p.Prime).one_lt hmul

/-- Connected height is invariant under Barsotti-Tate group isomorphisms. -/
theorem connectedHeight_of_iso {h₁ h₂ : ℕ} {G₁ : BarsottiTateGroup R p h₁}
    {G₂ : BarsottiTateGroup R p h₂} (e : BarsottiTateIso G₁ G₂) :
    connectedHeight G₁ = connectedHeight G₂ := by
  let x₀ : Spec (CommRingCat.of R) := ⟨IsLocalRing.maximalIdeal R, inferInstance⟩
  have eC : connectedComponent (G₁.level 1) ≅ connectedComponent (G₂.level 1) :=
    { hom := connectedMap (e.hom.app 1)
      inv := connectedMap (e.inv.app 1)
      hom_inv_id := by
        rw [← connectedMap_comp, ← BarsottiTateHom.comp_app, e.hom_inv_id,
          BarsottiTateHom.id_app, connectedMap_id]
      inv_hom_id := by
        rw [← connectedMap_comp, ← BarsottiTateHom.comp_app, e.inv_hom_id,
          BarsottiTateHom.id_app, connectedMap_id] }
  have hfin := finrank_eq_of_iso eC x₀
  have h1 := connectedComponent_finrank_eq G₁ 1 x₀
  have h2 := connectedComponent_finrank_eq G₂ 1 x₀
  simp only [one_mul] at h1 h2
  exact Nat.pow_right_injective (Fact.out : p.Prime).one_lt (h1.symm.trans (hfin.trans h2))

/-- Connected height of a connected Barsotti-Tate group equals its total height. -/
theorem connectedHeight_eq_of_isConnected {h : ℕ} {G : BarsottiTateGroup R p h}
    (hC : G.IsConnected) : connectedHeight G = h := by
  let x₀ : Spec (CommRingCat.of R) := ⟨IsLocalRing.maximalIdeal R, inferInstance⟩
  have : IsIso (connectedIncl (G.level 1)) := (G.isConnected_iff_isIso_connectedIncl).mp hC 1
  have hfin := finrank_eq_of_iso (asIso (connectedIncl (G.level 1))) x₀
  have h1 := connectedComponent_finrank_eq G 1 x₀
  have h2 := G.order_eq 1 x₀
  simp only [one_mul] at h1 h2
  exact Nat.pow_right_injective (Fact.out : p.Prime).one_lt (h1.symm.trans (hfin.trans h2))

/-- Connected height of an étale Barsotti-Tate group is `0`. -/
theorem connectedHeight_eq_zero_of_isEtale {h : ℕ} {G : BarsottiTateGroup R p h}
    (hEt : G.IsEtale) : connectedHeight G = 0 := by
  let x₀ : Spec (CommRingCat.of R) := ⟨IsLocalRing.maximalIdeal R, inferInstance⟩
  have hZ : IsZero (connectedComponent (G.level 1)) :=
    (G.isEtale_iff_isZero_connectedComponent).mp hEt 1
  have hfin : (connectedComponent (G.level 1)).obj.obj.X.hom.finrank x₀ = 1 := by
    rw [finrank_eq_of_iso (hZ.iso (isZero_trivialObj R)) x₀]
    exact congrFun (Scheme.Hom.finrank_eq_one_of_isIso (𝟙 (Spec (CommRingCat.of R)))) x₀
  have h1 := connectedComponent_finrank_eq G 1 x₀
  simp only [one_mul] at h1
  have hp : p ^ connectedHeight G = p ^ 0 := by rw [pow_zero]; exact h1.symm.trans hfin
  exact Nat.pow_right_injective (Fact.out : p.Prime).one_lt hp

/-- Connected height is additive on binary products: `h^0(G × H) = h^0(G) + h^0(H)`. -/
theorem connectedHeight_prod {h₁ h₂ : ℕ} (G : BarsottiTateGroup R p h₁)
    (H : BarsottiTateGroup R p h₂) :
    connectedHeight (G.prod H) = connectedHeight G + connectedHeight H := by
  let x₀ : Spec (CommRingCat.of R) := ⟨IsLocalRing.maximalIdeal R, inferInstance⟩
  have hmul :=
    (isShortExact_prodInl_prodSnd (G.level 1) (H.level 1)).connectedComponent.finrank_eq_mul x₀
  have hGH : (connectedComponent (prodFiniteGroupScheme (G.level 1)
      (H.level 1))).obj.obj.X.hom.finrank x₀ = p ^ connectedHeight (G.prod H) := by
    have h0 := connectedComponent_finrank_eq (G.prod H) 1 x₀
    rw [one_mul] at h0
    exact h0
  have hG : (connectedComponent (G.level 1)).obj.obj.X.hom.finrank x₀ = p ^ connectedHeight G := by
    have h0 := connectedComponent_finrank_eq G 1 x₀
    rw [one_mul] at h0
    exact h0
  have hH : (connectedComponent (H.level 1)).obj.obj.X.hom.finrank x₀ = p ^ connectedHeight H := by
    have h0 := connectedComponent_finrank_eq H 1 x₀
    rw [one_mul] at h0
    exact h0
  rw [hGH, hG, hH, ← pow_add] at hmul
  exact Nat.pow_right_injective (Fact.out : p.Prime).one_lt hmul

/-- Étale height is additive on binary products: `h^{et}(G × H) = h^{et}(G) + h^{et}(H)`. -/
theorem etaleHeight_prod {h₁ h₂ : ℕ} (G : BarsottiTateGroup R p h₁)
    (H : BarsottiTateGroup R p h₂) :
    etaleHeight (G.prod H) = etaleHeight G + etaleHeight H := by
  have h1 := connectedHeight_add_etaleHeight (G.prod H)
  have h2 := connectedHeight_add_etaleHeight G
  have h3 := connectedHeight_add_etaleHeight H
  have hc := connectedHeight_prod G H
  omega

/-- A binary product of ordinary Barsotti-Tate groups is ordinary. -/
theorem BarsottiTateGroup.isOrdinary_prod [CharP (IsLocalRing.ResidueField R) p]
    {h₁ h₂ : ℕ} {G : BarsottiTateGroup R p h₁} {H : BarsottiTateGroup R p h₂}
    (hG : G.IsOrdinary) (hH : H.IsOrdinary) : (G.prod H).IsOrdinary := by
  rw [BarsottiTateGroup.isOrdinary_iff_connectedHeight_eq_btDim] at hG hH ⊢
  rw [connectedHeight_prod, btDim_prod, hG, hH]

/-- Ordinarity is invariant under isomorphisms of Barsotti-Tate groups. -/
theorem BarsottiTateGroup.isOrdinary_of_iso {h₁ h₂ : ℕ} {G₁ : BarsottiTateGroup R p h₁}
    {G₂ : BarsottiTateGroup R p h₂} (e : BarsottiTateIso G₁ G₂) (hOrd : G₁.IsOrdinary) :
    G₂.IsOrdinary := by
  let eC : BarsottiTateIso (connectedBT G₁) (connectedBT G₂) :=
    { hom := connectedBTMap e.hom
      inv := connectedBTMap e.inv
      hom_inv_id := BarsottiTateHom.ext fun n ↦ by
        change connectedMap (e.hom.app n) ≫ connectedMap (e.inv.app n) =
          𝟙 (connectedComponent (G₁.level n))
        rw [← connectedMap_comp, ← BarsottiTateHom.comp_app, e.hom_inv_id,
          BarsottiTateHom.id_app, connectedMap_id]
      inv_hom_id := BarsottiTateHom.ext fun n ↦ by
        change connectedMap (e.inv.app n) ≫ connectedMap (e.hom.app n) =
          𝟙 (connectedComponent (G₂.level n))
        rw [← connectedMap_comp, ← BarsottiTateHom.comp_app, e.inv_hom_id,
          BarsottiTateHom.id_app, connectedMap_id] }
  exact BarsottiTateGroup.isMultiplicative_of_iso eC hOrd

/-- **Serre duality preserves ordinarity.** Over a Henselian local ring `R` of residue
characteristic `p`, the Serre dual `G^D` is ordinary if and only if `G` is ordinary. -/
theorem BarsottiTateGroup.isOrdinary_serreDual_iff [CharP (IsLocalRing.ResidueField R) p]
    {h : ℕ} (G : BarsottiTateGroup R p h) :
    (serreDual G).IsOrdinary ↔ G.IsOrdinary := by
  have hfwd : ∀ {h' : ℕ} (H : BarsottiTateGroup R p h'),
      H.IsOrdinary → (serreDual H).IsOrdinary := fun {h'} H hOrd ↦ by
    rw [BarsottiTateGroup.isOrdinary_iff_connectedHeight_eq_btDim]
    have hexD := (connectedEtaleBT_isShortExact H).serreDual
    have hconnD := isShortExactBT_connectedHeight_add hexD
    have hM_etD : (serreDual (etaleBT H)).IsMultiplicative :=
      (BarsottiTateGroup.isMultiplicative_serreDual_iff (etaleBT H)).mpr (isEtale_etaleBT H)
    have hC_etD : (serreDual (etaleBT H)).IsConnected := hM_etD.isConnected
    have hEt_cD : (serreDual (connectedBT H)).IsEtale :=
      (BarsottiTateGroup.isEtale_serreDual_iff (connectedBT H)).mpr hOrd
    rw [connectedHeight_eq_of_isConnected hC_etD, connectedHeight_eq_zero_of_isEtale hEt_cD,
      add_zero] at hconnD
    have hsumH := connectedHeight_add_etaleHeight H
    have hdimD := btDim_add_btDim_serreDual H
    have hOrdEq := (BarsottiTateGroup.isOrdinary_iff_connectedHeight_eq_btDim H).mp hOrd
    omega
  exact ⟨fun hD ↦ BarsottiTateGroup.isOrdinary_of_iso (serreDualDualIso G).symm (hfwd _ hD),
    hfwd G⟩

/-- Connected height is invariant under base change along any local ring homomorphism between
Henselian local rings. -/
theorem connectedHeight_baseChange_localHom {S : Type u} [CommRing S] [HenselianLocalRing S]
    (φ : R →+* S) [IsLocalHom φ] {h : ℕ} (G : BarsottiTateGroup R p h) :
    connectedHeight (G.baseChange φ) = connectedHeight G := by
  have hexS := (connectedEtaleBT_isShortExact G).baseChange φ
  have hconnS := isShortExactBT_connectedHeight_add hexS
  have hC : ((connectedBT G).baseChange φ).IsConnected :=
    (BarsottiTateGroup.isConnected_def _).mpr fun n ↦ by
      have : IsLocalRing (coordinateHopfAlgebra R ((connectedBT G).level n)) :=
        (henselianLocalRing_coordinateHopfAlgebra_connectedComponent (G.level n)).toIsLocalRing
      exact isLocalRing_baseChange_localHom φ ((connectedBT G).level n)
  have hEt : ((etaleBT G).baseChange φ).IsEtale := (isEtale_etaleBT G).baseChange φ
  rw [connectedHeight_eq_of_isConnected hC, connectedHeight_eq_zero_of_isEtale hEt,
    add_zero] at hconnS
  exact hconnS

/-- **Base-change invariance of ordinarity.** For any local ring homomorphism `φ : R →+* S`
between Henselian local rings of residue characteristic `p`, `G` is ordinary if and only if
`G_S` is ordinary. -/
theorem BarsottiTateGroup.isOrdinary_baseChange_localHom {S : Type u} [CommRing S]
    [HenselianLocalRing S] [CharP (IsLocalRing.ResidueField R) p]
    [CharP (IsLocalRing.ResidueField S) p] (φ : R →+* S) [IsLocalHom φ]
    {h : ℕ} (G : BarsottiTateGroup R p h) :
    G.IsOrdinary ↔ (G.baseChange φ).IsOrdinary := by
  rw [BarsottiTateGroup.isOrdinary_iff_connectedHeight_eq_btDim,
    BarsottiTateGroup.isOrdinary_iff_connectedHeight_eq_btDim,
    connectedHeight_baseChange_localHom φ G, btDim_baseChange_localHom φ G]

/-- Over a perfect field `k` of characteristic `p`, every ordinary Barsotti-Tate group `G`
splits canonically as `G^0 × G^{et} ≅ G`, with `G^0` multiplicative of height `btDim G` and
`G^{et}` étale of height `h - btDim G` (uniqueness of the splitting section is given by
`etaleBTSection_unique`). -/
theorem ordinary_splitIso_of_perfectField {k : Type u} [Field k] [PerfectField k] [CharP k p]
    {h : ℕ} (G : BarsottiTateGroup k p h) (hOrd : G.IsOrdinary) :
    Nonempty (BarsottiTateIso ((connectedBT G).prod (etaleBT G)) G) ∧
      (connectedBT G).IsMultiplicative ∧ (etaleBT G).IsEtale ∧
      connectedHeight G = btDim G ∧ etaleHeight G = h - btDim G := by
  have : CharP (IsLocalRing.ResidueField k) p :=
    charP_of_injective_ringHom (IsLocalRing.residue k).injective p
  exact ⟨⟨connectedEtaleBTSplitIso G⟩, hOrd, isEtale_etaleBT G,
    (BarsottiTateGroup.isOrdinary_iff_connectedHeight_eq_btDim G).mp hOrd,
    (BarsottiTateGroup.isOrdinary_iff_etaleHeight_eq G).mp hOrd⟩

/-- Over a strictly Henselian local ring `R` of residue characteristic `p`, the connected
component `G^0` of an ordinary Barsotti-Tate group `G` is isomorphic to `μ_{p^∞}^{d(G)}`. -/
theorem exists_iso_multiplicativeBT_connectedBT_of_isOrdinary
    [IsSepClosed (IsLocalRing.ResidueField R)] [CharP (IsLocalRing.ResidueField R) p]
    {h : ℕ} (G : BarsottiTateGroup R p h) (hOrd : G.IsOrdinary) :
    Nonempty (BarsottiTateIso (connectedBT G) (multiplicativeBT R p (btDim G))) := by
  have hEq : connectedHeight G = btDim G :=
    (BarsottiTateGroup.isOrdinary_iff_connectedHeight_eq_btDim G).mp hOrd
  obtain ⟨e⟩ := exists_iso_multiplicativeBT_of_strictlyHenselian (connectedBT G) hOrd
  exact ⟨e.trans (by rw [hEq]; exact BarsottiTateIso.refl _)⟩

/-- Over a strictly Henselian local ring `R`, the étale quotient `G^{et}` of any Barsotti-Tate
group `G` is isomorphic to `(ℚ_p / ℤ_p)^{h^{et}}`. -/
theorem exists_iso_constantEtaleBT_etaleBT [IsSepClosed (IsLocalRing.ResidueField R)]
    {h : ℕ} (G : BarsottiTateGroup R p h) :
    Nonempty (BarsottiTateIso (etaleBT G) (constantEtaleBT R p (etaleHeight G))) :=
  exists_iso_constantEtaleBT_of_strictlyHenselian (etaleBT G) (isEtale_etaleBT G)

/-- Over a complete Noetherian strictly Henselian local ring `R` of residue characteristic `p`,
the formal Lie algebra `Lie(G)` of any ordinary Barsotti-Tate group `G` is a free `R`-module. -/
theorem formalLieAlgebra_free_of_isOrdinary_strictlyHenselian [IsNoetherianRing R]
    [IsAdicComplete (IsLocalRing.maximalIdeal R) R] [IsSepClosed (IsLocalRing.ResidueField R)]
    [CharP (IsLocalRing.ResidueField R) p] {h : ℕ} (G : BarsottiTateGroup R p h)
    (hOrd : G.IsOrdinary) :
    Module.Free R (formalLieAlgebra G) := by
  have : IsAdicComplete (Ideal.span {(p : R)}) R :=
    isAdicComplete_span_p_of_charP_residueField p
  obtain ⟨e⟩ := exists_iso_multiplicativeBT_connectedBT_of_isOrdinary G hOrd
  have : Module.Free R (formalLieAlgebra (connectedBT G)) :=
    formalLieAlgebra_free_of_iso_multiplicativeBT e
  exact Module.Free.of_equiv (formalLieAlgebraConnectedBTEquivOfIsoMult G e)

/-- Over a complete Noetherian strictly Henselian local ring `R` of residue characteristic `p`,
the formal Lie algebra `Lie(G)` of any ordinary Barsotti-Tate group `G` is a projective
`R`-module. -/
theorem formalLieAlgebra_projective_of_isOrdinary_strictlyHenselian [IsNoetherianRing R]
    [IsAdicComplete (IsLocalRing.maximalIdeal R) R] [IsSepClosed (IsLocalRing.ResidueField R)]
    [CharP (IsLocalRing.ResidueField R) p] {h : ℕ} (G : BarsottiTateGroup R p h)
    (hOrd : G.IsOrdinary) :
    Module.Projective R (formalLieAlgebra G) := by
  have := formalLieAlgebra_free_of_isOrdinary_strictlyHenselian G hOrd
  exact inferInstance

/-- Over a complete Noetherian strictly Henselian local ring `R` of residue characteristic `p`,
the formal Lie algebra `Lie(G)` of any ordinary Barsotti-Tate group `G` has rank `d(G)`. -/
theorem formalLieAlgebra_finrank_of_isOrdinary_strictlyHenselian [IsNoetherianRing R]
    [IsAdicComplete (IsLocalRing.maximalIdeal R) R] [IsSepClosed (IsLocalRing.ResidueField R)]
    [CharP (IsLocalRing.ResidueField R) p] {h : ℕ} (G : BarsottiTateGroup R p h)
    (hOrd : G.IsOrdinary) :
    Module.finrank R (formalLieAlgebra G) = btDim G := by
  have : IsAdicComplete (Ideal.span {(p : R)}) R :=
    isAdicComplete_span_p_of_charP_residueField p
  obtain ⟨e⟩ := exists_iso_multiplicativeBT_connectedBT_of_isOrdinary G hOrd
  rw [← (formalLieAlgebraConnectedBTEquivOfIsoMult G e).finrank_eq]
  exact formalLieAlgebra_finrank_of_iso_multiplicativeBT e

end OrdinaryBarsottiTate

/-! ## Section 2: Canonical Subgroup `C_n = G^0[p^n]` Lifting `ker(F^n)` -/

section CanonicalSubgroup

variable {R : Type u} [CommRing R] [HenselianLocalRing R] {p : ℕ} [Fact p.Prime]

/-- The level-`n` **canonical subgroup** `C_n = G^0[p^n] = connectedComponent (G.level n)` of a
Barsotti-Tate group `G` over a Henselian local ring `R`. -/
noncomputable def canonicalSubgroup {h : ℕ} (G : BarsottiTateGroup R p h) (n : ℕ) :
    FiniteGroupScheme R :=
  (connectedBT G).level n

/-- The canonical closed immersion `C_n ↪ G[p^n]` into level `n` of `G`. -/
noncomputable def canonicalSubgroupIncl {h : ℕ} (G : BarsottiTateGroup R p h) (n : ℕ) :
    canonicalSubgroup G n ⟶ G.level n :=
  connectedIncl (G.level n)

/-- For an ordinary Barsotti-Tate group `G` over a Henselian local ring `R` of residue
characteristic `p`, the level-`n` canonical subgroup `C_n` has fiberwise order `p^{n d(G)}`. -/
theorem canonicalSubgroup_finrank [CharP (IsLocalRing.ResidueField R) p] {h : ℕ}
    (G : BarsottiTateGroup R p h) (hOrd : G.IsOrdinary) (n : ℕ) (x : Spec (CommRingCat.of R)) :
    (canonicalSubgroup G n).obj.obj.X.hom.finrank x = p ^ (n * btDim G) := by
  have hEq := (BarsottiTateGroup.isOrdinary_iff_connectedHeight_eq_btDim G).mp hOrd
  rw [← hEq]
  exact (connectedBT G).order_eq n x

/-- The level-`n` canonical subgroup fits into the short exact sequence
`0 → C_n → G[p^n] → G^{et}[p^n] → 0`. -/
theorem canonicalSubgroup_isShortExact {h : ℕ} (G : BarsottiTateGroup R p h) (n : ℕ) :
    IsShortExact (canonicalSubgroupIncl G n) (etaleProj (G.level n)) :=
  connectedEtale_isShortExact (G.level n)

/-- The composite `C_n ↪ G[p^n] ↠ G^{et}[p^n]` is zero. -/
@[simp] theorem canonicalSubgroupIncl_comp_etaleProj {h : ℕ} (G : BarsottiTateGroup R p h)
    (n : ℕ) :
    canonicalSubgroupIncl G n ≫ etaleProj (G.level n) =
      zeroHom (canonicalSubgroup G n) (etaleQuotient (G.level n)) :=
  (canonicalSubgroup_isShortExact G n).comp_eq_zero

/-- The canonical subgroups form an exact Barsotti-Tate system:
`0 → C_n → C_{n+m} → C_m → 0` is short exact for all `n, m : ℕ`. -/
theorem canonicalSubgroup_exact_level {h : ℕ} (G : BarsottiTateGroup R p h) (n m : ℕ) :
    IsShortExact ((connectedBT G).inclAdd n m) ((connectedBT G).proj n m) :=
  (connectedBT G).exact_seq n m

/-- For an ordinary Barsotti-Tate group `G`, the Cartier dual `C_n^D` of every canonical
subgroup is étale over `Spec R`. -/
theorem canonicalSubgroup_cartierDual_etale {h : ℕ} {G : BarsottiTateGroup R p h}
    (hOrd : G.IsOrdinary) (n : ℕ) :
    Etale (cartierDualObj (canonicalSubgroup G n)).obj.obj.X.hom :=
  ((BarsottiTateGroup.isEtale_def _).mp ((BarsottiTateGroup.isMultiplicative_def _).mp hOrd)) n

/-- **Uniqueness of the canonical subgroup.** Over a Henselian local ring `R`, any closed subgroup
scheme `K ↪ G[p^n]` that is connected with étale quotient `G[p^n] / K` is canonically isomorphic
to `C_n = canonicalSubgroup G n` over `G[p^n]`. -/
theorem canonicalSubgroup_unique_lift {h : ℕ} (G : BarsottiTateGroup R p h) (n : ℕ)
    {K Q : FiniteGroupScheme R} {i : K ⟶ G.level n} {π : G.level n ⟶ Q}
    (hex : IsShortExact i π) [IsLocalRing (coordinateHopfAlgebra R K)]
    (hQ : Etale Q.obj.obj.X.hom) :
    ∃ e : K ≅ canonicalSubgroup G n, e.hom ≫ canonicalSubgroupIncl G n = i :=
  connectedComponent_iso_of_isShortExact hex hQ

/-- **Canonical subgroup equals `ker(F^n)` over a characteristic-`p` field.** For any ordinary
Barsotti-Tate group `G` over a field `k` of characteristic `p`, there is a canonical isomorphism
`C_n ≅ ker(F^n_{G[p^n]})` commuting with the inclusions into `G[p^n]`. -/
theorem canonicalSubgroup_iso_iterFrobeniusKernel_field {k : Type u} [Field k] [CharP k p]
    {h : ℕ} (G : BarsottiTateGroup k p h) (hOrd : G.IsOrdinary) (n : ℕ) :
    ∃ e : canonicalSubgroup G n ≅ iterFrobeniusKernelObj p n (G.level n),
      e.hom ≫ iterFrobeniusKernelIncl p n (G.level n) = canonicalSubgroupIncl G n := by
  have : Etale (cartierDualObj (canonicalSubgroup G n)).obj.obj.X.hom :=
    canonicalSubgroup_cartierDual_etale hOrd n
  have hF_Cn : iterRelativeFrobenius p n (canonicalSubgroup G n) =
      zeroHom _ (frobeniusTwistIter p n (canonicalSubgroup G n)) :=
    iterRelativeFrobenius_eq_zero_of_cartierDual_etale_of_isLocalRing p n (canonicalSubgroup G n)
      ((connectedBT G).mulBy_pow_level_eq_zero n)
  have hcomp_F : canonicalSubgroupIncl G n ≫ iterRelativeFrobenius p n (G.level n) =
      zeroHom (canonicalSubgroup G n) (frobeniusTwistIter p n (G.level n)) := by
    rw [iterRelativeFrobenius_naturality, hF_Cn, zeroHom_comp]
  obtain ⟨ψ, hψ, _⟩ := iterFrobeniusKernel_isKernel p n (G.level n) (canonicalSubgroupIncl G n)
    hcomp_F
  have : Etale (etaleQuotient (G.level n)).obj.obj.X.hom := etale_etaleQuotient (G.level n)
  have : IsIso (iterRelativeFrobenius p n (etaleQuotient (G.level n))) :=
    isIso_iterRelativeFrobenius_of_etale p n (etaleQuotient (G.level n))
  have hcomp_et : iterFrobeniusKernelIncl p n (G.level n) ≫ etaleProj (G.level n) =
      zeroHom (iterFrobeniusKernelObj p n (G.level n)) (etaleQuotient (G.level n)) := by
    apply (cancel_mono (iterRelativeFrobenius p n (etaleQuotient (G.level n)))).mp
    rw [Category.assoc, iterRelativeFrobenius_naturality, ← Category.assoc,
      iterFrobeniusKernelIncl_comp_iterRelativeFrobenius, zeroHom_comp, zeroHom_comp]
  obtain ⟨φ, hφ, _⟩ := (canonicalSubgroup_isShortExact G n).isKernel
    (iterFrobeniusKernelIncl p n (G.level n)) hcomp_et
  have : Mono (canonicalSubgroupIncl G n) := (canonicalSubgroup_isShortExact G n).mono_left
  have : Mono (iterFrobeniusKernelIncl p n (G.level n)) :=
    mono_iterFrobeniusKernelIncl p n (G.level n)
  have hψφ : ψ ≫ φ = 𝟙 (canonicalSubgroup G n) :=
    (cancel_mono (canonicalSubgroupIncl G n)).mp (by
      rw [Category.assoc, hφ, hψ, Category.id_comp])
  have hφψ : φ ≫ ψ = 𝟙 (iterFrobeniusKernelObj p n (G.level n)) :=
    (cancel_mono (iterFrobeniusKernelIncl p n (G.level n))).mp (by
      rw [Category.assoc, hψ, hφ, Category.id_comp])
  exact ⟨⟨ψ, φ, hψφ, hφψ⟩, hψ⟩

/-- **Canonical subgroup lifts `ker(F^n)` on the special fiber.** For any ordinary Barsotti-Tate
group `G` over a Henselian local ring `R` of residue characteristic `p`, the reduction of
`C_n = G^0[p^n]` modulo the maximal ideal is canonically isomorphic to
`ker(F^n_{G_k[p^n]})` over `G_k[p^n]`. -/
theorem canonicalSubgroup_baseChange_residue_iso_iterFrobeniusKernel
    [CharP (IsLocalRing.ResidueField R) p] {h : ℕ} (G : BarsottiTateGroup R p h)
    (hOrd : G.IsOrdinary) (n : ℕ) :
    let φ := IsLocalRing.residue R
    ∃ e : (baseChangeFiniteGroupScheme φ).obj (canonicalSubgroup G n) ≅
        iterFrobeniusKernelObj p n ((G.baseChange φ).level n),
      e.hom ≫ iterFrobeniusKernelIncl p n ((G.baseChange φ).level n) =
        (baseChangeFiniteGroupScheme φ).map (canonicalSubgroupIncl G n) := by
  intro φ
  let k := IsLocalRing.ResidueField R
  have hex_k := (canonicalSubgroup_isShortExact G n).baseChange φ
  have hC_k : IsLocalRing (coordinateHopfAlgebra k
      ((baseChangeFiniteGroupScheme φ).obj (canonicalSubgroup G n))) := by
    have : IsLocalRing (coordinateHopfAlgebra R (canonicalSubgroup G n)) :=
      (henselianLocalRing_coordinateHopfAlgebra_connectedComponent (G.level n)).toIsLocalRing
    exact isLocalRing_baseChange_localHom φ (canonicalSubgroup G n)
  have hEt_k : Etale ((baseChangeFiniteGroupScheme φ).obj
      (etaleQuotient (G.level n))).obj.obj.X.hom :=
    etale_baseChange φ _ (etale_etaleQuotient (G.level n))
  obtain ⟨e₁, he₁⟩ := canonicalSubgroup_unique_lift (G.baseChange φ) n hex_k hEt_k
  have : CharP (IsLocalRing.ResidueField k) p :=
    charP_of_injective_ringHom (IsLocalRing.residue k).injective p
  have hOrd_k : (G.baseChange φ).IsOrdinary :=
    (BarsottiTateGroup.isOrdinary_baseChange_localHom φ G).mp hOrd
  obtain ⟨e₂, he₂⟩ := canonicalSubgroup_iso_iterFrobeniusKernel_field (G.baseChange φ) hOrd_k n
  exact ⟨e₁ ≪≫ e₂, by rw [Iso.trans_hom, Category.assoc, he₂, he₁]⟩

end CanonicalSubgroup

/-! ## Section 3: Character and Tate-Module Lattice Duality for Ordinary Groups -/

section LatticeDuality

variable {R : Type u} [CommRing R] [HenselianLocalRing R] {p : ℕ} [Fact p.Prime]

/-- Over a strictly Henselian local ring `R` of residue characteristic `p`, the character lattice
`X^*(G^0)` of the connected component of an ordinary Barsotti-Tate group `G` is free of rank
`d(G)` over `ℤ_[p]`. -/
theorem ordinary_characterLattice_free_rank [IsSepClosed (IsLocalRing.ResidueField R)]
    [CharP (IsLocalRing.ResidueField R) p] {h : ℕ} (G : BarsottiTateGroup R p h)
    (hOrd : G.IsOrdinary) :
    Nonempty (characterLattice (connectedBT G) ≃ₗ[ℤ_[p]] (Fin (btDim G) → ℤ_[p])) := by
  have : ConnectedSpace (PrimeSpectrum R) := connectedSpace_primeSpectrum_of_localRing
  obtain ⟨e⟩ := exists_iso_multiplicativeBT_connectedBT_of_isOrdinary G hOrd
  exact ⟨(characterLatticeIso e.symm).trans (characterLatticeEquivPiMultiplicativeBT (btDim G))⟩

/-- Over a strictly Henselian local ring `R` of residue characteristic `p`, the character pairing
on `G^0` is perfect for every ordinary Barsotti-Tate group `G`. -/
theorem characterPairing_isPerfect_connectedBT_of_isOrdinary
    [IsSepClosed (IsLocalRing.ResidueField R)] [CharP (IsLocalRing.ResidueField R) p]
    [ConnectedSpace (PrimeSpectrum R)] {h : ℕ} (G : BarsottiTateGroup R p h)
    (hOrd : G.IsOrdinary) :
    Function.Bijective (characterPairing (connectedBT G)) := by
  obtain ⟨e⟩ := exists_iso_multiplicativeBT_connectedBT_of_isOrdinary G hOrd
  exact characterPairing_isPerfect_of_iso e.symm
    (characterPairing_isPerfect_multiplicativeBT (btDim G))

/-- Over a strictly Henselian local ring `R`, the Tate module `T_p(G^{et})` of the étale quotient
of any Barsotti-Tate group `G` is free of rank `h^{et}` over `ℤ_[p]`. -/
theorem ordinary_tateModule_free_rank [IsSepClosed (IsLocalRing.ResidueField R)]
    {h : ℕ} (G : BarsottiTateGroup R p h) :
    Nonempty (tateModule (etaleBT G) ≃ₗ[ℤ_[p]] (Fin (etaleHeight G) → ℤ_[p])) := by
  have : ConnectedSpace (PrimeSpectrum R) := connectedSpace_primeSpectrum_of_localRing
  obtain ⟨e⟩ := exists_iso_constantEtaleBT_etaleBT G
  exact ⟨(tateModuleIso e).trans (tateModuleEquivPiConstantEtaleBT (etaleHeight G))⟩

/-- Over a strictly Henselian local ring `R`, the Tate pairing on `G^{et}` is perfect for every
Barsotti-Tate group `G`. -/
theorem tatePairing_isPerfect_etaleBT [IsSepClosed (IsLocalRing.ResidueField R)]
    [ConnectedSpace (PrimeSpectrum R)] {h : ℕ} (G : BarsottiTateGroup R p h) :
    Function.Bijective (tatePairing (etaleBT G)) := by
  obtain ⟨e⟩ := exists_iso_constantEtaleBT_etaleBT G
  exact tatePairing_isPerfect_of_iso e.symm
    (tatePairing_isPerfect_constantEtaleBT (etaleHeight G))

/-- Over a separably closed perfect field `k` of characteristic `p`, the Tate module `T_p(G)` of
an ordinary Barsotti-Tate group `G` of height `h` is free of rank `h - d(G)` over `ℤ_[p]`. -/
theorem ordinary_tateModule_free_rank_of_sepClosed {k : Type u} [Field k] [PerfectField k]
    [IsSepClosed k] [CharP k p] {h : ℕ} (G : BarsottiTateGroup k p h) (hOrd : G.IsOrdinary) :
    Nonempty (tateModule G ≃ₗ[ℤ_[p]] (Fin (h - btDim G) → ℤ_[p])) := by
  have : CharP (IsLocalRing.ResidueField k) p :=
    charP_of_injective_ringHom (IsLocalRing.residue k).injective p
  have : ConnectedSpace (PrimeSpectrum k) := connectedSpace_primeSpectrum_of_localRing
  have hEtH : etaleHeight G = h - btDim G :=
    (BarsottiTateGroup.isOrdinary_iff_etaleHeight_eq G).mp hOrd
  obtain ⟨e⟩ := exists_iso_constantEtaleBT_of_sepClosed (etaleBT G) (isEtale_etaleBT G)
  have ePi : tateModule G ≃ₗ[ℤ_[p]] (Fin (etaleHeight G) → ℤ_[p]) :=
    (tateModuleEquivEtaleBTOfPerfectField G).trans
      ((tateModuleIso e).trans (tateModuleEquivPiConstantEtaleBT (etaleHeight G)))
  exact ⟨ePi.trans (LinearEquiv.funCongrLeft ℤ_[p] ℤ_[p] (finCongr hEtH.symm))⟩

/-- Over a separably closed perfect field `k` of characteristic `p`, the character lattice
`X^*(G)` of an ordinary Barsotti-Tate group `G` is free of rank `d(G)` over `ℤ_[p]`. -/
theorem ordinary_characterLattice_free_rank_of_sepClosed {k : Type u} [Field k] [PerfectField k]
    [IsSepClosed k] [CharP k p] {h : ℕ} (G : BarsottiTateGroup k p h) (hOrd : G.IsOrdinary) :
    Nonempty (characterLattice G ≃ₗ[ℤ_[p]] (Fin (btDim G) → ℤ_[p])) := by
  have : CharP (IsLocalRing.ResidueField k) p :=
    charP_of_injective_ringHom (IsLocalRing.residue k).injective p
  have : ConnectedSpace (PrimeSpectrum k) := connectedSpace_primeSpectrum_of_localRing
  have hC : connectedHeight G = btDim G :=
    (BarsottiTateGroup.isOrdinary_iff_connectedHeight_eq_btDim G).mp hOrd
  obtain ⟨e⟩ := exists_iso_multiplicativeBT_of_sepClosed (connectedBT G) hOrd
  have ePi : characterLattice G ≃ₗ[ℤ_[p]] (Fin (connectedHeight G) → ℤ_[p]) :=
    (characterLatticeEquivConnectedBTOfPerfectField G).trans
      ((characterLatticeIso e.symm).trans
        (characterLatticeEquivPiMultiplicativeBT (connectedHeight G)))
  exact ⟨ePi.trans (LinearEquiv.funCongrLeft ℤ_[p] ℤ_[p] (finCongr hC.symm))⟩

/-- Over an algebraically closed field `k` of characteristic `p`, the Tate module `T_p(G)` of an
ordinary Barsotti-Tate group `G` of height `h` is free of rank `h - d(G)` over `ℤ_[p]`. -/
theorem ordinary_tateModule_free_rank_of_algClosed {k : Type u} [Field k] [IsAlgClosed k]
    [CharP k p] {h : ℕ} (G : BarsottiTateGroup k p h) (hOrd : G.IsOrdinary) :
    Nonempty (tateModule G ≃ₗ[ℤ_[p]] (Fin (h - btDim G) → ℤ_[p])) :=
  ordinary_tateModule_free_rank_of_sepClosed G hOrd

/-- Over an algebraically closed field `k` of characteristic `p`, the character lattice `X^*(G)`
of an ordinary Barsotti-Tate group `G` is free of rank `d(G)` over `ℤ_[p]`. -/
theorem ordinary_characterLattice_free_rank_of_algClosed {k : Type u} [Field k] [IsAlgClosed k]
    [CharP k p] {h : ℕ} (G : BarsottiTateGroup k p h) (hOrd : G.IsOrdinary) :
    Nonempty (characterLattice G ≃ₗ[ℤ_[p]] (Fin (btDim G) → ℤ_[p])) :=
  ordinary_characterLattice_free_rank_of_sepClosed G hOrd

/-- Over a separably closed perfect field `k` of characteristic `p`, the ranks of the character
lattice `X^*(G)` and the Tate module `T_p(G)` of an ordinary Barsotti-Tate group `G` of height
`h` sum to `h`. -/
theorem ordinary_finrank_characterLattice_add_tateModule {k : Type u} [Field k] [PerfectField k]
    [IsSepClosed k] [CharP k p] {h : ℕ} (G : BarsottiTateGroup k p h) (hOrd : G.IsOrdinary) :
    Module.finrank ℤ_[p] (characterLattice G) + Module.finrank ℤ_[p] (tateModule G) = h := by
  obtain ⟨eX⟩ := ordinary_characterLattice_free_rank_of_sepClosed G hOrd
  obtain ⟨eT⟩ := ordinary_tateModule_free_rank_of_sepClosed G hOrd
  rw [eX.finrank_eq, eT.finrank_eq, Module.finrank_fin_fun, Module.finrank_fin_fun]
  have : CharP (IsLocalRing.ResidueField k) p :=
    charP_of_injective_ringHom (IsLocalRing.residue k).injective p
  have hle : btDim G ≤ h := btDim_le_height G
  omega

end LatticeDuality

/-! ## Section 4: Non-Ordinary Sharpness, Mixed Products, and Concrete Instantiations -/

section NonOrdinarySharpness

variable {R : Type u} [CommRing R] {p : ℕ} [Fact p.Prime]

/-- Over any local ring `R` of characteristic `p`, the height-`h` Honda Barsotti-Tate group
`hondaBT R p h` is connected. -/
theorem isConnected_hondaBT [IsLocalRing R] [CharP R p] (h : ℕ+) :
    (hondaBT R p h).IsConnected :=
  (BarsottiTateGroup.isConnected_def _).mpr fun n ↦ hondaBT_level_isLocalRing R p h n

/-- **Non-ordinarity of higher-height Honda formal groups.** Over any Henselian local ring `R` of
characteristic `p`, the height-`h` Honda Barsotti-Tate group `hondaBT R p h` with `h ≥ 2` is
**not** ordinary (it is connected of height `h ≥ 2` and dimension `1`, hence slope `1/h ∈ (0, 1)`).
-/
theorem not_isOrdinary_hondaBT [HenselianLocalRing R] [CharP R p] (h : ℕ+)
    (hh : 2 ≤ (h : ℕ)) : ¬ (hondaBT R p h).IsOrdinary := by
  have : CharP (IsLocalRing.ResidueField R) p := charP_residueField_of_charP
  rw [BarsottiTateGroup.isOrdinary_iff_connectedHeight_eq_btDim,
    connectedHeight_eq_of_isConnected (isConnected_hondaBT h), btDim_hondaBT]
  omega

/-- Over any Henselian local ring `R` of residue characteristic `p`, the mixed product
`μ_{p^∞}^d × (ℚ_p / ℤ_p)^r` is ordinary of height `d + r` and dimension `d`. -/
theorem isOrdinary_prod_multiplicative_constantEtale [HenselianLocalRing R]
    [CharP (IsLocalRing.ResidueField R) p] (d r : ℕ) :
    ((multiplicativeBT R p d).prod (constantEtaleBT R p r)).IsOrdinary ∧
      btDim ((multiplicativeBT R p d).prod (constantEtaleBT R p r)) = d := by
  refine ⟨BarsottiTateGroup.isOrdinary_prod (BarsottiTateGroup.isOrdinary_multiplicativeBT d)
      (BarsottiTateGroup.isOrdinary_constantEtaleBT r), ?_⟩
  rw [btDim_prod, btDim_multiplicativeBT, btDim_constantEtaleBT, add_zero]

/-- For a product `G × H` with `H` étale, the formal Lie algebra is canonically isomorphic to
`Lie(G)`. -/
noncomputable def formalLieAlgebraProdEtaleEquiv {h₁ h₂ : ℕ} (G : BarsottiTateGroup R p h₁)
    {H : BarsottiTateGroup R p h₂} (hEt : H.IsEtale) :
    formalLieAlgebra (G.prod H) ≃ₗ[R] formalLieAlgebra G :=
  let hsub : Subsingleton (formalCotangent H) := subsingleton_formalCotangent_of_isEtale hEt
  let eProj : (formalCotangent G × formalCotangent H) ≃ₗ[R] formalCotangent G :=
    { toFun := Prod.fst
      invFun := fun x ↦ (x, 0)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      left_inv := fun q ↦ Prod.ext rfl (hsub.elim 0 q.2)
      right_inv := fun _ ↦ rfl }
  ((formalCotangentProdEquiv G H).trans eProj).symm.dualMap

/-- Evaluation of `formalLieAlgebraProdEtaleEquiv` on a derivation `D` and `x ∈ ω_G`. -/
@[simp] theorem formalLieAlgebraProdEtaleEquiv_apply {h₁ h₂ : ℕ} (G : BarsottiTateGroup R p h₁)
    {H : BarsottiTateGroup R p h₂} (hEt : H.IsEtale) (D : formalLieAlgebra (G.prod H))
    (x : formalCotangent G) :
    formalLieAlgebraProdEtaleEquiv G hEt D x = D ((formalCotangentProdEquiv G H).symm (x, 0)) := by
  rfl

end NonOrdinarySharpness

/-! ### Concrete Sanity and Non-Vacuity Instantiations -/

section ConcreteExamples

private lemma charP_residueField_padicInt (p : ℕ) [Fact p.Prime] :
    CharP (IsLocalRing.ResidueField ℤ_[p]) p :=
  charP_of_injective_ringHom (PadicInt.residueField (p := p)).symm.toRingHom.injective p

private lemma charP_powerSeries_zmod (p : ℕ) [Fact p.Prime] :
    CharP (PowerSeries (ZMod p)) p :=
  charP_of_injective_ringHom PowerSeries.C_injective p

-- Concrete instantiations over `ℤ_[p]` for every prime `p`.
example (p : ℕ) [Fact p.Prime] (d r n : ℕ) (x : Spec (CommRingCat.of ℤ_[p])) :
    let _ : HenselianLocalRing ℤ_[p] := henselianLocalRing_padicInt p
    let _ : CharP (IsLocalRing.ResidueField ℤ_[p]) p := charP_residueField_padicInt p
    let _ : ConnectedSpace (PrimeSpectrum ℤ_[p]) := connectedSpace_primeSpectrum_of_localRing
    Nonempty (BarsottiTateIso (serreDual (multiplicativeBT ℤ_[p] p d))
        (constantEtaleBT ℤ_[p] p d)) ∧
      Nonempty (BarsottiTateIso (serreDual (constantEtaleBT ℤ_[p] p r))
        (multiplicativeBT ℤ_[p] p r)) ∧
      ((constantEtaleBT ℤ_[p] p r).level n).obj.obj.X.hom.finrank x = p ^ (n * r) ∧
      ((multiplicativeBT ℤ_[p] p d).level n).obj.obj.X.hom.finrank x = p ^ (n * d) ∧
      btDim (constantEtaleBT ℤ_[p] p r) = 0 ∧
      btDim (multiplicativeBT ℤ_[p] p d) = d ∧
      btDim (multiplicativeBT ℤ_[p] p d) + btDim (serreDual (multiplicativeBT ℤ_[p] p d)) = d ∧
      Module.Free ℤ_[p] (formalLieAlgebra (constantEtaleBT ℤ_[p] p r)) ∧
      Module.finrank ℤ_[p] (formalLieAlgebra (constantEtaleBT ℤ_[p] p r)) = 0 ∧
      Module.Free ℤ_[p] (formalLieAlgebra (multiplicativeBT ℤ_[p] p d)) ∧
      Module.finrank ℤ_[p] (formalLieAlgebra (multiplicativeBT ℤ_[p] p d)) = d ∧
      (constantEtaleBT ℤ_[p] p r).IsOrdinary ∧
      (multiplicativeBT ℤ_[p] p d).IsOrdinary ∧
      Function.Bijective (characterPairing (multiplicativeBT ℤ_[p] p d)) ∧
      Function.Bijective (tatePairing (constantEtaleBT ℤ_[p] p r)) := by
  let : HenselianLocalRing ℤ_[p] := henselianLocalRing_padicInt p
  let : CharP (IsLocalRing.ResidueField ℤ_[p]) p := charP_residueField_padicInt p
  let : ConnectedSpace (PrimeSpectrum ℤ_[p]) := connectedSpace_primeSpectrum_of_localRing
  have : IsAdicComplete (Ideal.span {(p : ℤ_[p])}) ℤ_[p] := isAdicComplete_span_p_padicInt p
  exact ⟨⟨multiplicativeSerreDualIso ℤ_[p] p d⟩, ⟨constantEtaleSerreDualIso ℤ_[p] p r⟩,
    constantEtaleBT_level_finrank ℤ_[p] p r n x,
    multiplicativeBT_level_finrank ℤ_[p] p d n x,
    btDim_constantEtaleBT p r, btDim_multiplicativeBT p d,
    btDim_add_btDim_serreDual (multiplicativeBT ℤ_[p] p d),
    formalLieAlgebra_free_of_isEtale (BarsottiTateGroup.isEtale_constantEtaleBT r),
    formalLieAlgebra_finrank_of_isEtale (BarsottiTateGroup.isEtale_constantEtaleBT r),
    formalLieAlgebra_free_multiplicativeBT (R := ℤ_[p]) (p := p) d,
    formalLieAlgebra_finrank_multiplicativeBT (R := ℤ_[p]) (p := p) d,
    BarsottiTateGroup.isOrdinary_constantEtaleBT r,
    BarsottiTateGroup.isOrdinary_multiplicativeBT d,
    characterPairing_isPerfect_multiplicativeBT d,
    tatePairing_isPerfect_constantEtaleBT r⟩

-- Ordinary height-2 mixed group `μ_{p^∞} × (ℚ_p / ℤ_p)` over `ℤ_[p]`.
example (p : ℕ) [Fact p.Prime] (n : ℕ) (x : Spec (CommRingCat.of ℤ_[p])) :
    let _ : HenselianLocalRing ℤ_[p] := henselianLocalRing_padicInt p
    let _ : CharP (IsLocalRing.ResidueField ℤ_[p]) p := charP_residueField_padicInt p
    let G : BarsottiTateGroup ℤ_[p] p 2 :=
      (multiplicativeBT ℤ_[p] p 1).prod (constantEtaleBT ℤ_[p] p 1)
    G.IsOrdinary ∧ btDim G = 1 ∧ connectedHeight G = 1 ∧ etaleHeight G = 1 ∧
      (canonicalSubgroup G n).obj.obj.X.hom.finrank x = p ^ n ∧
      Module.finrank ℤ_[p] (formalLieAlgebra G) = 1 := by
  let : HenselianLocalRing ℤ_[p] := henselianLocalRing_padicInt p
  let : CharP (IsLocalRing.ResidueField ℤ_[p]) p := charP_residueField_padicInt p
  have : IsAdicComplete (Ideal.span {(p : ℤ_[p])}) ℤ_[p] := isAdicComplete_span_p_padicInt p
  let G : BarsottiTateGroup ℤ_[p] p 2 :=
    (multiplicativeBT ℤ_[p] p 1).prod (constantEtaleBT ℤ_[p] p 1)
  have hOrd : G.IsOrdinary := (isOrdinary_prod_multiplicative_constantEtale 1 1).1
  have hdim : btDim G = 1 := (isOrdinary_prod_multiplicative_constantEtale 1 1).2
  have hconn : connectedHeight G = 1 :=
    ((BarsottiTateGroup.isOrdinary_iff_connectedHeight_eq_btDim G).mp hOrd).trans hdim
  have het : etaleHeight G = 1 := by
    have := connectedHeight_add_etaleHeight G; omega
  have hcan : (canonicalSubgroup G n).obj.obj.X.hom.finrank x = p ^ n := by
    simpa [hdim] using canonicalSubgroup_finrank G hOrd n x
  have hlie : Module.finrank ℤ_[p] (formalLieAlgebra G) = 1 := by
    rw [(formalLieAlgebraProdEtaleEquiv (multiplicativeBT ℤ_[p] p 1)
      (BarsottiTateGroup.isEtale_constantEtaleBT 1)).finrank_eq,
      formalLieAlgebra_finrank_multiplicativeBT (R := ℤ_[p]) (p := p) 1]
  exact ⟨hOrd, hdim, hconn, het, hcan, hlie⟩

-- Concrete instantiations over `PowerSeries (ZMod p)` (`𝔽_p[[t]]`): standard groups, `F`/`V`,
-- canonical subgroup lifting `ker(F^n)`, and ordinary vs. non-ordinary height-2 contrast.
example (p : ℕ) [Fact p.Prime] (d r n : ℕ) (x : Spec (CommRingCat.of (PowerSeries (ZMod p)))) :
    let _ : CharP (PowerSeries (ZMod p)) p := charP_powerSeries_zmod p
    let _ : CharP (IsLocalRing.ResidueField (PowerSeries (ZMod p))) p :=
      charP_residueField_of_charP
    let R := PowerSeries (ZMod p)
    let M := multiplicativeBT R p d
    let E := constantEtaleBT R p r
    let GOrd : BarsottiTateGroup R p 2 := (multiplicativeBT R p 1).prod (constantEtaleBT R p 1)
    let GHonda : BarsottiTateGroup R p 2 := hondaBT R p ⟨2, by omega⟩
    Nonempty (BarsottiTateIso (serreDual M) (constantEtaleBT R p d)) ∧
      Nonempty (BarsottiTateIso (serreDual E) (multiplicativeBT R p r)) ∧
      btDim E = 0 ∧ btDim M = d ∧
      E.IsOrdinary ∧ M.IsOrdinary ∧
      Module.finrank R (formalLieAlgebra E) = 0 ∧
      Module.finrank R (formalLieAlgebra M) = d ∧
      cartierDualMap (relativeFrobenius p (M.level n)) =
        (frobeniusTwistCartierDualIso p (M.level n)).hom ≫
          verschiebung p (cartierDualObj (M.level n)) ∧
      cartierDualMap (verschiebung p (E.level n)) =
        relativeFrobenius p (cartierDualObj (E.level n)) ≫
          (frobeniusTwistCartierDualIso p (E.level n)).inv ∧
      relativeFrobenius p (M.level n) ≫ verschiebung p (M.level n) = mulBy (M.level n) p ∧
      (∃ e : (baseChangeFiniteGroupScheme (IsLocalRing.residue R)).obj (canonicalSubgroup M n) ≅
          iterFrobeniusKernelObj p n ((M.baseChange (IsLocalRing.residue R)).level n),
        e.hom ≫ iterFrobeniusKernelIncl p n ((M.baseChange (IsLocalRing.residue R)).level n) =
          (baseChangeFiniteGroupScheme (IsLocalRing.residue R)).map (canonicalSubgroupIncl M n)) ∧
      (GOrd.IsOrdinary ∧ btDim GOrd = 1 ∧ connectedHeight GOrd = 1 ∧ etaleHeight GOrd = 1 ∧
        (canonicalSubgroup GOrd n).obj.obj.X.hom.finrank x = p ^ n ∧
        Module.finrank R (formalLieAlgebra GOrd) = 1) ∧
      (GHonda.IsConnected ∧ btDim GHonda = 1 ∧ ¬ GHonda.IsOrdinary ∧
        Module.finrank R (formalLieAlgebra GHonda) = 1) := by
  let : CharP (PowerSeries (ZMod p)) p := charP_powerSeries_zmod p
  let : CharP (IsLocalRing.ResidueField (PowerSeries (ZMod p))) p := charP_residueField_of_charP
  let R := PowerSeries (ZMod p)
  let M := multiplicativeBT R p d
  let E := constantEtaleBT R p r
  let GOrd : BarsottiTateGroup R p 2 := (multiplicativeBT R p 1).prod (constantEtaleBT R p 1)
  let GHonda : BarsottiTateGroup R p 2 := hondaBT R p ⟨2, by omega⟩
  have hOrd : GOrd.IsOrdinary := (isOrdinary_prod_multiplicative_constantEtale 1 1).1
  have hdim : btDim GOrd = 1 := (isOrdinary_prod_multiplicative_constantEtale 1 1).2
  have hconn : connectedHeight GOrd = 1 :=
    ((BarsottiTateGroup.isOrdinary_iff_connectedHeight_eq_btDim GOrd).mp hOrd).trans hdim
  have het : etaleHeight GOrd = 1 := by
    have := connectedHeight_add_etaleHeight GOrd; omega
  have hcan : (canonicalSubgroup GOrd n).obj.obj.X.hom.finrank x = p ^ n := by
    simpa [hdim] using canonicalSubgroup_finrank GOrd hOrd n x
  refine ⟨⟨multiplicativeSerreDualIso R p d⟩, ⟨constantEtaleSerreDualIso R p r⟩,
    btDim_constantEtaleBT p r, btDim_multiplicativeBT p d,
    BarsottiTateGroup.isOrdinary_constantEtaleBT r,
    BarsottiTateGroup.isOrdinary_multiplicativeBT d,
    formalLieAlgebra_finrank_of_isEtale (BarsottiTateGroup.isEtale_constantEtaleBT r),
    by rw [formalLieAlgebra_finrank_of_isReduced_charP M, btDim_multiplicativeBT],
    cartierDualMap_relativeFrobenius p (M.level n),
    cartierDualMap_verschiebung p (E.level n),
    relativeFrobenius_comp_verschiebung_of_isLocalRing p (M.level n),
    canonicalSubgroup_baseChange_residue_iso_iterFrobeniusKernel M
      (BarsottiTateGroup.isOrdinary_multiplicativeBT d) n,
    ⟨hOrd, hdim, hconn, het, hcan, by
      rw [formalLieAlgebra_finrank_of_isReduced_charP GOrd, hdim]⟩,
    ⟨isConnected_hondaBT ⟨2, by omega⟩, btDim_hondaBT p ⟨2, by omega⟩,
      not_isOrdinary_hondaBT ⟨2, by omega⟩ (le_refl 2),
      by rw [formalLieAlgebra_finrank_of_isReduced_charP GHonda]; exact btDim_hondaBT p _⟩⟩

-- Concrete `p = 2` and `p = 3` specializations over `ℤ_[2]`, `ℤ_[3]`, `𝔽_2[[t]]`, `𝔽_3[[t]]`.
example :
    let _ : HenselianLocalRing ℤ_[2] := henselianLocalRing_padicInt 2
    let _ : CharP (IsLocalRing.ResidueField ℤ_[2]) 2 := charP_residueField_padicInt 2
    let _ : HenselianLocalRing ℤ_[3] := henselianLocalRing_padicInt 3
    let _ : CharP (IsLocalRing.ResidueField ℤ_[3]) 3 := charP_residueField_padicInt 3
    let _ : CharP (PowerSeries (ZMod 2)) 2 := charP_powerSeries_zmod 2
    let _ : CharP (PowerSeries (ZMod 3)) 3 := charP_powerSeries_zmod 3
    ((multiplicativeBT ℤ_[2] 2 1).prod (constantEtaleBT ℤ_[2] 2 1)).IsOrdinary ∧
      ((multiplicativeBT ℤ_[3] 3 1).prod (constantEtaleBT ℤ_[3] 3 1)).IsOrdinary ∧
      ¬ (hondaBT (PowerSeries (ZMod 2)) 2 ⟨2, by omega⟩).IsOrdinary ∧
      ¬ (hondaBT (PowerSeries (ZMod 3)) 3 ⟨2, by omega⟩).IsOrdinary := by
  let : HenselianLocalRing ℤ_[2] := henselianLocalRing_padicInt 2
  let : CharP (IsLocalRing.ResidueField ℤ_[2]) 2 := charP_residueField_padicInt 2
  let : HenselianLocalRing ℤ_[3] := henselianLocalRing_padicInt 3
  let : CharP (IsLocalRing.ResidueField ℤ_[3]) 3 := charP_residueField_padicInt 3
  let : CharP (PowerSeries (ZMod 2)) 2 := charP_powerSeries_zmod 2
  let : CharP (PowerSeries (ZMod 3)) 3 := charP_powerSeries_zmod 3
  exact ⟨(isOrdinary_prod_multiplicative_constantEtale 1 1).1,
    (isOrdinary_prod_multiplicative_constantEtale 1 1).1,
    not_isOrdinary_hondaBT ⟨2, by omega⟩ (le_refl 2),
    not_isOrdinary_hondaBT ⟨2, by omega⟩ (le_refl 2)⟩

end ConcreteExamples

end PaperLib.BarsottiTate
