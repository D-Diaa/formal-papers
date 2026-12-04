module

public import PaperLib.NumberTheory.LocalField.OrdinaryBarsottiTateSlope.CartierDuality
public import PaperLib.NumberTheory.LocalField.OrdinaryBarsottiTateSlope.ConnectedEtale
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.RingTheory.Henselian
import PaperLib.NumberTheory.LocalField.OrdinaryBarsottiTateSlope.HopfFlatness
import PaperLib.RingTheory.Frobenius.Perfect.Etale
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.RingTheory.Artinian.Ring
import Mathlib.RingTheory.Etale.Field
import Mathlib.RingTheory.Etale.Finite
import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.RingTheory.Kaehler.TensorProduct
import Mathlib.RingTheory.LocalRing.Module
import Mathlib.RingTheory.OrzechProperty
import Mathlib.RingTheory.RingHom.FaithfullyFlat
import Mathlib.RingTheory.SimpleModule.Basic
import Mathlib.RingTheory.Unramified.LocalRing
import TauCeti.Algebra.AlgebraicGroup.Connected.ComponentGroup.Coordinate
import TauCeti.Algebra.AlgebraicGroup.Connected.Comultiplication
import TauCeti.Algebra.AlgebraicGroup.ConstantGroup.Basic
import TauCeti.Algebra.AlgebraicGroup.ConstantGroup.Points
import TauCeti.Algebra.AlgebraicGroup.ConstantGroup.Scheme
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.BaseChange
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Central.Basic
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Coinvariants.BaseChange
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Coinvariants.Components
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Coinvariants.Quotient
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Kernel.Basic
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Kernel.Coinvariants
import TauCeti.Algebra.Bialgebra.BaseChange
import TauCeti.Algebra.Coalgebra.BaseChange
import TauCeti.Algebra.TensorProduct.BaseChange
import TauCeti.AlgebraicGeometry.AffineGroupScheme.CartierDuality.Constant
import TauCeti.RingTheory.Etale.FiniteEtaleSplit.Basic
import TauCeti.RingTheory.Etale.Reduced
import TauCeti.RingTheory.Flat.Fiber.Basic
import TauCeti.RingTheory.Henselian.FiniteEtale
import TauCeti.RingTheory.Idempotents.Connected.Component
import TauCeti.RingTheory.Idempotents.Connected.Spectrum

/-!
# Étale Quotient and Connected-Étale Sequence of Finite Group Schemes

This module constructs the canonical étale quotient `H ↠ H^{et}` and proves the connected-étale
short exact sequence `0 → H^0 → H → H^{et} → 0` for every finite locally free commutative group
scheme `H` over a Henselian local ring `R`.

## Main definitions

- `PaperLib.BarsottiTate.etaleQuotient`, `PaperLib.BarsottiTate.etaleProj`: the canonical étale
  quotient `H^{et}` and projection `H ↠ H^{et}` of a finite group scheme `H`.
- `PaperLib.BarsottiTate.etaleMap`: functorial action on étale quotients preserving zero,
  addition, scalar multiplication, and multiplication by `n`.

## Main results

- `PaperLib.BarsottiTate.etale_etaleQuotient`: `H^{et}` is finite étale over `Spec R`.
- `PaperLib.BarsottiTate.connectedEtale_isShortExact`: short exactness of
  `0 → H^0 → H → H^{et} → 0`.
- `PaperLib.BarsottiTate.hom_eq_zero_of_connected_to_etale`: every morphism from a connected
  finite group scheme to an étale finite group scheme over `R` is zero.
- `PaperLib.BarsottiTate.isIso_connectedIncl_iff_isLocalRing`,
  `PaperLib.BarsottiTate.isIso_etaleProj_iff_etale`: isomorphism criteria for `H^0 ↪ H` and
  `H ↠ H^{et}`.

## References

- J. Tate (1967), *p-divisible groups*, in Proc. Conf. Local Fields (Driebergen, 1966),
  Springer, 158-183.
- M. Demazure (1972), *Lectures on p-Divisible Groups*, Lecture Notes in Math. 302, Springer.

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

section CommAlgHelpers

private noncomputable abbrev hopfEquiv (R : Type u) [CommRing R] :=
  finiteLocallyFreeBicommutativeHopfAlgCatOpEquivFiniteLocallyFreeCommAffineGroupSchemeCat R

private lemma flat_of_finiteEtale_field (K F M : Type u) [Field K] [CommRing F] [Algebra K F]
    [Algebra.Etale K F] [AddCommGroup M] [Module F M] :
    Module.Flat F M := by
  obtain ⟨I, _, Ai, _, _, e, _⟩ := (Algebra.Etale.iff_exists_algEquiv_prod (K := K) (A := F)).mp
    inferInstance
  have : IsSemisimpleRing F := e.symm.toRingEquiv.isSemisimpleRing
  let g : (M →₀ F) →ₗ[F] M := Finsupp.linearCombination F id
  have hg : Function.Surjective g := fun m ↦ ⟨Finsupp.single m 1, by simp [g]⟩
  obtain ⟨C, hC⟩ := exists_isCompl (LinearMap.ker g)
  let eC : C ≃ₗ[F] M := LinearEquiv.ofBijective (g.comp C.subtype)
    ⟨fun x y hxy ↦ Subtype.ext <| by
        have hmem : (x : M →₀ F) - y ∈ LinearMap.ker g ⊓ C :=
          ⟨by change g ((x : M →₀ F) - y) = 0; rw [map_sub]; exact sub_eq_zero.mpr hxy,
            C.sub_mem x.2 y.2⟩
        rw [hC.inf_eq_bot] at hmem; exact sub_eq_zero.mp hmem,
      fun m ↦ by
        obtain ⟨z, rfl⟩ := hg m
        have hz : z ∈ LinearMap.ker g ⊔ C := hC.sup_eq_top.symm ▸ Submodule.mem_top
        obtain ⟨k, hk, c, hc, hkc⟩ := Submodule.mem_sup.mp hz
        refine ⟨⟨c, hc⟩, ?_⟩
        rw [← hkc]; simp [LinearMap.mem_ker.mp hk]⟩
  have : Module.Projective F M :=
    Module.Projective.of_split (C.subtype.comp eC.symm.toLinearMap) g
      (by ext m; exact eC.apply_symm_apply m)
  infer_instance

private lemma flat_of_finiteEtale_of_projective
    {R B A : Type u} [CommRing R] [CommRing B] [CommRing A] [Algebra R B] [Algebra R A]
    [Algebra.Etale R B] [Module.Finite R B] [Module.Finite R A] [Module.Projective R A]
    (f : B →ₐ[R] A) : f.toRingHom.Flat := by
  classical
  let : Algebra B A := f.toRingHom.toAlgebra
  have : IsScalarTower R B A := IsScalarTower.of_algebraMap_eq fun r ↦ (f.commutes r).symm
  have : Module.Finite B A := Module.Finite.of_restrictScalars_finite R B A
  have : Module.FinitePresentation B A := by
    obtain ⟨n, g, hg⟩ := Module.Finite.exists_fin' B A
    obtain ⟨s, hs⟩ := Module.projective_lifting_property (g.restrictScalars R) LinearMap.id hg
    let p : (Fin n → B) →ₗ[R] LinearMap.ker (g.restrictScalars R) :=
      LinearMap.codRestrict _ (LinearMap.id - s.comp (g.restrictScalars R)) fun x ↦ by
        simp only [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply,
          LinearMap.comp_apply, map_sub]
        exact sub_eq_zero.mpr (congrArg (fun l ↦ l (g x)) hs).symm
    obtain ⟨S, hS⟩ := (Module.Finite.of_surjective p fun ⟨x, hx⟩ ↦
      ⟨x, Subtype.ext <| by
        change x - s (g x) = x
        rw [show g x = 0 from hx, map_zero, sub_zero]⟩).fg_top
    refine Module.finitePresentation_of_surjective g hg ⟨S.image Subtype.val, le_antisymm ?_ ?_⟩
    · rw [Submodule.span_le]; intro y hy
      rw [Finset.mem_coe, Finset.mem_image] at hy; obtain ⟨⟨_, hz⟩, _, rfl⟩ := hy; exact hz
    · intro x hx
      have hmap : x ∈ Submodule.span R ((S.image Subtype.val : Finset (Fin n → B)) : Set _) := by
        rw [Finset.coe_image]
        change (LinearMap.ker (g.restrictScalars R)).subtype ⟨x, hx⟩ ∈
          Submodule.span R ((LinearMap.ker (g.restrictScalars R)).subtype '' (S : Set _))
        rw [← Submodule.map_span]; exact ⟨⟨x, hx⟩, hS.symm ▸ Submodule.mem_top, rfl⟩
      exact Submodule.span_subset_span R B _ hmap
  change Module.Flat B A
  refine Module.Flat.of_flat_fiber (R := R) (B := B) (M := A) fun p _ ↦ ?_
  let κ := p.ResidueField; let F := B ⊗[R] κ
  let : Algebra κ F :=
    (Algebra.TensorProduct.includeRight (R := R) (A := B) (B := κ)).toRingHom.toAlgebra
  let eF : κ ⊗[R] B ≃ₐ[κ] F :=
    { (Algebra.TensorProduct.comm R κ B).toRingEquiv with commutes' := fun _ ↦ rfl }
  have : Module.Finite κ F := Module.Finite.equiv eF.toLinearEquiv
  have : Algebra.Etale κ F := Algebra.Etale.of_equiv eF
  exact flat_of_finiteEtale_field κ F (F ⊗[B] A)

private lemma isLocalRing_tensor_residueField
    {R A : Type u} [CommRing R] [IsLocalRing R] [CommRing A] [Algebra R A]
    [Module.Finite R A] [IsLocalRing A] :
    IsLocalRing ((R ⧸ IsLocalRing.maximalIdeal R) ⊗[R] A) := by
  let 𝔪 := IsLocalRing.maximalIdeal R
  have hle : 𝔪.map (algebraMap R A) ≤ IsLocalRing.maximalIdeal A :=
    Ideal.map_le_iff_le_comap.mpr <| (IsLocalRing.eq_maximalIdeal
      (Ideal.isMaximal_comap_of_isIntegral_of_isMaximal (algebraMap R A)
        (fun x ↦ (Algebra.IsIntegral.of_finite R A).isIntegral x) (IsLocalRing.maximalIdeal A))).ge
  have : Nontrivial (A ⧸ 𝔪.map (algebraMap R A)) :=
    Ideal.Quotient.nontrivial_iff.mpr
      (ne_top_of_le_ne_top (IsLocalRing.maximalIdeal.isMaximal A).ne_top hle)
  have : IsLocalRing (A ⧸ 𝔪.map (algebraMap R A)) :=
    IsLocalRing.of_surjective' (Ideal.Quotient.mk _) Ideal.Quotient.mk_surjective
  exact (Algebra.TensorProduct.quotIdealMapEquivQuotTensor A 𝔪).toRingEquiv.isLocalRing

private lemma isLocalRing_tensor_field_of_local_counit
    {k L K : Type u} [Field k] [CommRing L] [Algebra k L] [Module.Finite k L] [IsLocalRing L]
    [Field K] [Algebra k K] (ε : L →ₐ[k] k) : IsLocalRing (K ⊗[k] L) := by
  have : IsArtinianRing L := IsArtinianRing.of_finite k L
  have hmax : RingHom.ker ε.toRingHom = IsLocalRing.maximalIdeal L :=
    IsLocalRing.eq_maximalIdeal
      (RingHom.ker_isMaximal_of_surjective ε.toRingHom fun c ↦ ⟨algebraMap k L c, ε.commutes c⟩)
  obtain ⟨N, hN⟩ := IsArtinianRing.isNilpotent_jacobson L
  have hjac : IsLocalRing.maximalIdeal L = Ring.jacobson L := by
    rw [← Ideal.jacobson_bot]; exact (IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top).symm
  have hnil : ∀ x ∈ RingHom.ker ε.toRingHom, IsNilpotent x := fun x hx ↦ ⟨N, by
    rw [← Ideal.mem_bot, ← Ideal.zero_eq_bot, ← hN]; exact Ideal.pow_mem_pow (hjac ▸ hmax ▸ hx) N⟩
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
            show εK (c ⊗ₜ[k] x) = c * algebraMap k K (ε x) by simp [εK, Algebra.smul_def, mul_comm],
            Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply,
            TensorProduct.tmul_sub, h1]]
        exact Ideal.mul_mem_left _ _ ((hnil _ (by simp)).map
          (Algebra.TensorProduct.includeRight (R := k) (A := K) (B := L)).toRingHom)
      · rw [show (z₁ + z₂) - algebraMap K (K ⊗[k] L) (εK (z₁ + z₂)) =
            (z₁ - algebraMap K (K ⊗[k] L) (εK z₁)) + (z₂ - algebraMap K (K ⊗[k] L) (εK z₂)) by
          rw [map_add, map_add]; abel]; exact Ideal.add_mem _ h₁ h₂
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

private lemma finite_and_etale_of_baseChange_field
    {k K B : Type u} [Field k] [Field K] [Algebra k K] [CommRing B] [Algebra k B]
    [Module.Finite K (K ⊗[k] B)] [Algebra.Etale K (K ⊗[k] B)] :
    Module.Finite k B ∧ Algebra.Etale k B := by
  have hfin : Module.Finite k B := by
    have : IsNoetherian K (K ⊗[k] B) := isNoetherian_of_isNoetherianRing_of_finite K (K ⊗[k] B)
    exact ⟨(Submodule.IsNoetherian.of_isNoetherian_tensorProduct_of_faithfullyFlat
      (R := k) (A := K) (M := B) this).noetherian ⊤⟩
  have hsub : Subsingleton Ω[B⁄k] := by
    have : Subsingleton Ω[(K ⊗[k] B)⁄K] :=
      Algebra.FormallyUnramified.subsingleton_kaehlerDifferential
    let : Algebra B (K ⊗[k] B) :=
      (Algebra.TensorProduct.includeRight (R := k) (A := K) (B := B)).toRingHom.toAlgebra
    have : IsScalarTower k B (K ⊗[k] B) := IsScalarTower.of_algebraMap_eq fun c ↦
      ((Algebra.TensorProduct.includeRight (R := k) (A := K) (B := B)).commutes c).symm
    have : Algebra.IsPushout k K B (K ⊗[k] B) := ⟨TensorProduct.isBaseChange k B K⟩
    have : Subsingleton (K ⊗[k] Ω[B⁄k]) :=
      (KaehlerDifferential.tensorKaehlerEquivBase k K B (K ⊗[k] B)).toEquiv.subsingleton
    exact Module.FaithfullyFlat.lTensor_reflects_triviality k K Ω[B⁄k]
  have : Algebra.FormallyUnramified k B := ⟨hsub⟩
  have hft : Algebra.FiniteType k B := Module.Finite.finiteType B
  exact ⟨hfin, ⟨Algebra.FormallyEtale.of_formallyUnramified_of_field k B,
    (Algebra.FinitePresentation.of_finiteType).mp hft⟩⟩

private lemma isCocomm_baseChange {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]
    (H : _root_.CommHopfAlgCat.{u} R) [Coalgebra.IsCocomm R H] :
    Coalgebra.IsCocomm S (CommHopfAlgCat.baseChange (K := S) H) := ⟨by
  ext h
  change TensorProduct.comm S (S ⊗[R] H) (S ⊗[R] H)
      (Bialgebra.comulAlgHom S (S ⊗[R] H) ((1 : S) ⊗ₜ[R] h)) =
    Bialgebra.comulAlgHom S (S ⊗[R] H) ((1 : S) ⊗ₜ[R] h)
  rw [TensorProduct.comulAlgHom_baseChange]; simp only [Algebra.TensorProduct.map_tmul,
    AlgHom.id_apply]
  have hswap : ∀ t : H ⊗[R] H,
      TensorProduct.comm S (S ⊗[R] H) (S ⊗[R] H)
        (TensorProduct.AlgebraTensorModule.distribBaseChange R S H H ((1 : S) ⊗ₜ[R] t)) =
      TensorProduct.AlgebraTensorModule.distribBaseChange R S H H
        ((1 : S) ⊗ₜ[R] (TensorProduct.comm R H H t)) := fun t ↦
    TensorProduct.inductionOn t (fun a b ↦ by
      simp only [TensorProduct.AlgebraTensorModule.distribBaseChange_tmul, TensorProduct.comm_tmul])
      (fun _ _ h₁ h₂ ↦ by simp only [TensorProduct.tmul_add, map_add, h₁, h₂])
  rw [hswap]
  exact congrArg
    (fun t ↦ TensorProduct.AlgebraTensorModule.distribBaseChange R S H H ((1 : S) ⊗ₜ[R] t))
    (Coalgebra.comm_comul R h)⟩

private lemma isCocomm_of_injective {R A B : Type u} [CommRing R] [CommRing A] [CommRing B]
    [HopfAlgebra R A] [HopfAlgebra R B] [Module.Flat R A] [Module.Flat R B]
    [Coalgebra.IsCocomm R B] (f : A →ₐc[R] B) (hf : Function.Injective f) :
    Coalgebra.IsCocomm R A := ⟨by
  ext a
  have hmap_inj : Function.Injective (TensorProduct.map f.toLinearMap f.toLinearMap) := by
    rw [show TensorProduct.map f.toLinearMap f.toLinearMap =
      (f.toLinearMap.lTensor B).comp (f.toLinearMap.rTensor A) by ext x y; simp]
    exact (Module.Flat.lTensor_preserves_injective_linearMap (M := B) f.toLinearMap hf).comp
      (Module.Flat.rTensor_preserves_injective_linearMap (M := A) f.toLinearMap hf)
  apply hmap_inj
  have hcomm : ∀ t : A ⊗[R] A,
      TensorProduct.map f.toLinearMap f.toLinearMap (TensorProduct.comm R A A t) =
      TensorProduct.comm R B B (TensorProduct.map f.toLinearMap f.toLinearMap t) := fun t ↦
    TensorProduct.inductionOn t (fun _ _ ↦ by simp) (fun _ _ h₁ h₂ ↦ by simp only [map_add, h₁, h₂])
  have hfcomul : TensorProduct.map f.toLinearMap f.toLinearMap (Coalgebra.comul (R := R) a) =
      Coalgebra.comul (R := R) (f a) := LinearMap.congr_fun (CoalgHom.map_comp_comul f.toCoalgHom) a
  change TensorProduct.map f.toLinearMap f.toLinearMap
      (TensorProduct.comm R A A (Coalgebra.comul (R := R) a)) = _
  rw [hcomm, hfcomul, Coalgebra.comm_comul R (f a)]⟩

end CommAlgHelpers

section HenselianHopfLift

variable {R : Type u} [CommRing R] [HenselianLocalRing R]

private lemma henselianAlgHom_ext
    {B C : Type u} [CommRing B] [CommRing C] [Algebra R B] [Algebra R C]
    [Algebra.Etale R B] [Module.Finite R C] {f₁ f₂ : B →ₐ[R] C}
    (h : ∀ b : B, ((1 : R ⧸ IsLocalRing.maximalIdeal R) ⊗ₜ[R] f₁ b :
        (R ⧸ IsLocalRing.maximalIdeal R) ⊗[R] C) =
      (1 : R ⧸ IsLocalRing.maximalIdeal R) ⊗ₜ[R] f₂ b) : f₁ = f₂ :=
  have : Algebra.IsIntegral R C := Algebra.IsIntegral.of_finite R C
  (TauCeti.HenselianRing.includeRight_comp_bijective (IsLocalRing.maximalIdeal R)
    (A := B) (B := C)).injective (AlgHom.ext h)

private noncomputable def henselianLiftAlgHom
    {B C : Type u} [CommRing B] [CommRing C] [Algebra R B] [Algebra R C]
    [Algebra.Etale R B] [Module.Finite R C]
    (g : B →ₐ[R] (R ⧸ IsLocalRing.maximalIdeal R) ⊗[R] C) : B →ₐ[R] C :=
  have : Algebra.IsIntegral R C := Algebra.IsIntegral.of_finite R C
  ((TauCeti.HenselianRing.includeRight_comp_bijective (IsLocalRing.maximalIdeal R)
    (A := B) (B := C)).surjective g).choose

private lemma henselianLiftAlgHom_apply
    {B C : Type u} [CommRing B] [CommRing C] [Algebra R B] [Algebra R C]
    [Algebra.Etale R B] [Module.Finite R C]
    (g : B →ₐ[R] (R ⧸ IsLocalRing.maximalIdeal R) ⊗[R] C) (b : B) :
    ((1 : R ⧸ IsLocalRing.maximalIdeal R) ⊗ₜ[R] henselianLiftAlgHom g b :
      (R ⧸ IsLocalRing.maximalIdeal R) ⊗[R] C) = g b :=
  have : Algebra.IsIntegral R C := Algebra.IsIntegral.of_finite R C
  AlgHom.congr_fun ((TauCeti.HenselianRing.includeRight_comp_bijective
    (IsLocalRing.maximalIdeal R) (A := B) (B := C)).surjective g).choose_spec b

private lemma henselianHopfLift_cat
    (B Bk : Type u) [CommRing B] [Algebra R B] [Algebra.Etale R B] [Module.Finite R B]
    [CommRing Bk] [HopfAlgebra (R ⧸ IsLocalRing.maximalIdeal R) Bk]
    [Coalgebra.IsCocomm (R ⧸ IsLocalRing.maximalIdeal R) Bk]
    {A : FiniteLocallyFreeBicommutativeHopfAlgCat.{u} R}
    (ek : (R ⧸ IsLocalRing.maximalIdeal R) ⊗[R] B ≃ₐ[R ⧸ IsLocalRing.maximalIdeal R] Bk)
    (ιk : Bk →ₐc[R ⧸ IsLocalRing.maximalIdeal R] ((R ⧸ IsLocalRing.maximalIdeal R) ⊗[R] A)) :
    ∃ (Bcat : FiniteLocallyFreeBicommutativeHopfAlgCat.{u} R) (ι : Bcat ⟶ A)
      (eB : B ≃ₐ[R] Bcat),
      (∀ b : B, ((1 : R ⧸ IsLocalRing.maximalIdeal R) ⊗ₜ[R]
          FiniteLocallyFreeBicommutativeHopfAlgCat.toBialgHom ι (eB b) :
          (R ⧸ IsLocalRing.maximalIdeal R) ⊗[R] A) =
        ιk (ek ((1 : R ⧸ IsLocalRing.maximalIdeal R) ⊗ₜ[R] b))) ∧
      (∀ b : B, algebraMap R (R ⧸ IsLocalRing.maximalIdeal R) (Coalgebra.counit (R := R) (eB b)) =
        Coalgebra.counit (R := R ⧸ IsLocalRing.maximalIdeal R)
          (ek ((1 : R ⧸ IsLocalRing.maximalIdeal R) ⊗ₜ[R] b))) := by
  let k := R ⧸ IsLocalRing.maximalIdeal R
  let : Algebra R Bk := Algebra.compHom Bk (algebraMap R k)
  have : IsScalarTower R k Bk := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let jB : B →ₐ[R] Bk := (ek.toAlgHom.restrictScalars R).comp
    (Algebra.TensorProduct.includeRight (R := R) (A := k) (B := B))
  let τBB := TauCeti.Algebra.TensorProduct.baseChangeTensorAlgEquiv R k B B
  let e2 : k ⊗[R] (B ⊗[R] B) ≃ₐ[k] Bk ⊗[k] Bk := τBB.trans (Algebra.TensorProduct.congr ek ek)
  have he2 : ∀ a b : B, e2 ((1 : k) ⊗ₜ[R] (a ⊗ₜ[R] b)) = jB a ⊗ₜ[k] jB b := fun a b ↦ by
    simp [e2, τBB, jB, TauCeti.Algebra.TensorProduct.baseChangeTensorAlgEquiv_tmul]
  let gComul : B →ₐ[R] k ⊗[R] (B ⊗[R] B) :=
    (e2.symm.toAlgHom.restrictScalars R).comp
      (((Bialgebra.comulAlgHom k Bk).restrictScalars R).comp jB)
  let gCounit : B →ₐ[R] k ⊗[R] R :=
    ((Algebra.TensorProduct.rid R k k).symm.toAlgHom.restrictScalars R).comp
      (((Bialgebra.counitAlgHom k Bk).restrictScalars R).comp jB)
  let gAnt : B →ₐ[R] k ⊗[R] B :=
    (ek.symm.toAlgHom.restrictScalars R).comp
      (((HopfAlgebra.antipodeAlgHom k Bk).restrictScalars R).comp jB)
  let comulB : B →ₐ[R] B ⊗[R] B := henselianLiftAlgHom gComul
  let counitB : B →ₐ[R] R := henselianLiftAlgHom gCounit
  let antipodeB : B →ₐ[R] B := henselianLiftAlgHom gAnt
  let ιalg : B →ₐ[R] A := henselianLiftAlgHom ((ιk.toAlgHom.restrictScalars R).comp jB)
  have hcomul : ∀ b : B, e2 ((1 : k) ⊗ₜ[R] comulB b) = Coalgebra.comul (R := k) (jB b) := fun b ↦ by
    rw [henselianLiftAlgHom_apply gComul b]; simp [gComul]
  have hcounit : ∀ b : B, algebraMap R k (counitB b) = Coalgebra.counit (R := k) (jB b) :=
    fun b ↦ by
    have h := congrArg (Algebra.TensorProduct.rid R k k) (henselianLiftAlgHom_apply gCounit b)
    simpa [gCounit, Algebra.smul_def] using h
  have hantipode : ∀ b : B, jB (antipodeB b) = HopfAlgebra.antipode k (jB b) := fun b ↦ by
    have h := congrArg ek (henselianLiftAlgHom_apply gAnt b)
    simpa [jB, gAnt] using h
  have hι : ∀ b : B, ((1 : k) ⊗ₜ[R] ιalg b : k ⊗[R] A) = ιk (jB b) := henselianLiftAlgHom_apply _
  have hcomm : (Algebra.TensorProduct.comm R B B).toAlgHom.comp comulB = comulB := by
    have hs : ∀ t : B ⊗[R] B, e2 ((1 : k) ⊗ₜ[R] Algebra.TensorProduct.comm R B B t) =
        TensorProduct.comm k Bk Bk (e2 ((1 : k) ⊗ₜ[R] t)) := fun t ↦
      TensorProduct.inductionOn t (fun _ _ ↦ by simp [he2])
        (fun _ _ h₁ h₂ ↦ by simp only [map_add, TensorProduct.tmul_add, h₁, h₂])
    refine henselianAlgHom_ext fun b ↦ e2.injective ?_
    simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, hs,
      hcomul]; exact Coalgebra.comm_comul k (jB b)
  have hcoassoc : (Algebra.TensorProduct.map (AlgHom.id R B) comulB).comp comulB =
      (Algebra.TensorProduct.assoc R R R B B B).toAlgHom.comp
        ((Algebra.TensorProduct.map comulB (AlgHom.id R B)).comp comulB) := by
    let e3 := (TauCeti.Algebra.TensorProduct.baseChangeTensorAlgEquiv R k B (B ⊗[R] B)).trans
      (Algebra.TensorProduct.congr ek e2)
    have hL : ∀ t : B ⊗[R] B,
      e3 ((1 : k) ⊗ₜ[R] Algebra.TensorProduct.map (AlgHom.id R B) comulB t) =
        Algebra.TensorProduct.map (AlgHom.id k Bk) (Bialgebra.comulAlgHom k Bk)
          (e2 ((1 : k) ⊗ₜ[R] t)) := fun t ↦
      TensorProduct.inductionOn t (fun a b ↦ by
        simp [e3, he2, TauCeti.Algebra.TensorProduct.baseChangeTensorAlgEquiv_tmul, jB, hcomul b])
        (fun _ _ h₁ h₂ ↦ by simp only [map_add, TensorProduct.tmul_add, h₁, h₂])
    have hR : ∀ t : B ⊗[R] B, e3 ((1 : k) ⊗ₜ[R] Algebra.TensorProduct.assoc R R R B B B
          (Algebra.TensorProduct.map comulB (AlgHom.id R B) t)) =
        Algebra.TensorProduct.assoc k k k Bk Bk Bk
          (Algebra.TensorProduct.map (Bialgebra.comulAlgHom k Bk) (AlgHom.id k Bk)
            (e2 ((1 : k) ⊗ₜ[R] t))) := fun t ↦
      TensorProduct.inductionOn t (fun a b ↦ by
        simp only [Algebra.TensorProduct.map_tmul, AlgHom.id_apply, he2]
        have hs : ∀ u : B ⊗[R] B,
          e3 ((1 : k) ⊗ₜ[R] Algebra.TensorProduct.assoc R R R B B B (u ⊗ₜ[R] b)) =
            Algebra.TensorProduct.assoc k k k Bk Bk Bk (e2 ((1 : k) ⊗ₜ[R] u) ⊗ₜ[k] jB b) := fun u ↦
          TensorProduct.inductionOn u (fun p q ↦ by
            simp [e3, he2, TauCeti.Algebra.TensorProduct.baseChangeTensorAlgEquiv_tmul, jB])
            (fun _ _ h₁ h₂ ↦ by simp only [TensorProduct.add_tmul, map_add, TensorProduct.tmul_add,
              h₁, h₂])
        rw [hs (comulB a), hcomul a]; rfl)
        (fun _ _ h₁ h₂ ↦ by simp only [map_add, TensorProduct.tmul_add, h₁, h₂])
    refine henselianAlgHom_ext fun b ↦ e3.injective ?_
    change e3 ((1 : k) ⊗ₜ[R] Algebra.TensorProduct.map (AlgHom.id R B) comulB (comulB b)) =
      e3 ((1 : k) ⊗ₜ[R] Algebra.TensorProduct.assoc R R R B B B
        (Algebra.TensorProduct.map comulB (AlgHom.id R B) (comulB b)))
    rw [hL, hR, hcomul]
    exact LinearMap.congr_fun (Coalgebra.coassoc (R := k) (A := Bk)).symm (jB b)
  have hrc : (Algebra.TensorProduct.lid R B).toAlgHom.comp
      ((Algebra.TensorProduct.map counitB (AlgHom.id R B)).comp comulB) = AlgHom.id R B := by
    have hs : ∀ t : B ⊗[R] B,
        jB (Algebra.TensorProduct.lid R B (Algebra.TensorProduct.map counitB (AlgHom.id R B) t)) =
        TensorProduct.lid k Bk (LinearMap.rTensor Bk (Coalgebra.counit (R := k))
          (e2 ((1 : k) ⊗ₜ[R] t))) := fun t ↦
      TensorProduct.inductionOn t (fun a b ↦ by
        simp only [Algebra.TensorProduct.map_tmul, AlgHom.id_apply, Algebra.TensorProduct.lid_tmul,
          he2, LinearMap.rTensor_tmul, TensorProduct.lid_tmul, ← hcounit a]
        rw [map_smul, Algebra.smul_def, Algebra.smul_def, ← IsScalarTower.algebraMap_apply R k Bk])
        (fun _ _ h₁ h₂ ↦ by simp only [map_add, TensorProduct.tmul_add, h₁, h₂])
    refine henselianAlgHom_ext fun b ↦ ek.injective ?_
    change jB (Algebra.TensorProduct.lid R B
      (Algebra.TensorProduct.map counitB (AlgHom.id R B) (comulB b))) = jB b
    have h1 : LinearMap.rTensor Bk (Coalgebra.counit (R := k)) (Coalgebra.comul (R := k) (jB b)) =
        (1 : k) ⊗ₜ[k] jB b :=
      LinearMap.congr_fun (Coalgebra.rTensor_counit_comp_comul (R := k) (A := Bk)) (jB b)
    rw [hs, hcomul, h1]; simp
  have hant : (Algebra.TensorProduct.lmul' R (S := B)).comp
      ((Algebra.TensorProduct.map (R := R) (S := R) antipodeB (AlgHom.id R B)).comp comulB) =
      (Algebra.ofId R B).comp counitB := by
    have hs : ∀ t : B ⊗[R] B, jB (Algebra.TensorProduct.lmul' R (S := B)
        (Algebra.TensorProduct.map (R := R) (S := R) antipodeB (AlgHom.id R B) t)) =
        LinearMap.mul' k Bk (LinearMap.rTensor Bk (HopfAlgebraStruct.antipode k)
          (e2 ((1 : k) ⊗ₜ[R] t))) := fun t ↦
      TensorProduct.inductionOn t (fun a b ↦ by simp [he2, hantipode a])
        (fun _ _ h₁ h₂ ↦ by simp only [map_add, TensorProduct.tmul_add, h₁, h₂])
    refine henselianAlgHom_ext fun b ↦ ek.injective ?_
    change jB (Algebra.TensorProduct.lmul' R (S := B)
      (Algebra.TensorProduct.map (R := R) (S := R) antipodeB (AlgHom.id R B) (comulB b))) =
      jB (algebraMap R B (counitB b))
    have h1 : LinearMap.mul' k Bk (LinearMap.rTensor Bk (HopfAlgebraStruct.antipode k)
        (Coalgebra.comul (R := k) (jB b))) =
        algebraMap k Bk (Coalgebra.counit (R := k) (jB b)) :=
      LinearMap.congr_fun (HopfAlgebra.mul_antipode_rTensor_comul (R := k) (A := Bk)) (jB b)
    rw [hs, hcomul, h1, jB.commutes, ← hcounit b, IsScalarTower.algebraMap_apply R k Bk]
  have hι_counit : (Bialgebra.counitAlgHom R A).comp ιalg = counitB := by
    refine henselianAlgHom_ext fun b ↦ (Algebra.TensorProduct.rid R k k).injective ?_
    change Algebra.TensorProduct.rid R k k ((1 : k) ⊗ₜ[R] Coalgebra.counit (R := R) (ιalg b)) =
      Algebra.TensorProduct.rid R k k ((1 : k) ⊗ₜ[R] counitB b)
    have h1 : Algebra.TensorProduct.rid R k k ((1 : k) ⊗ₜ[R] Coalgebra.counit (R := R) (ιalg b)) =
        Coalgebra.counit (R := k) ((1 : k) ⊗ₜ[R] ιalg b) := by simp [Algebra.smul_def]
    have h2 : Algebra.TensorProduct.rid R k k ((1 : k) ⊗ₜ[R] counitB b) =
      algebraMap R k (counitB b) := by
      simp [Algebra.smul_def]
    have h3 : Coalgebra.counit (R := k) (ιk (jB b)) = Coalgebra.counit (R := k) (jB b) :=
      LinearMap.congr_fun (CoalgHom.counit_comp ιk.toCoalgHom) (jB b)
    rw [h1, h2, hι b, h3, hcounit b]
  have hι_comul : (Algebra.TensorProduct.map ιalg ιalg).comp comulB =
      (Bialgebra.comulAlgHom R A).comp ιalg := by
    let τAA := TauCeti.Algebra.TensorProduct.baseChangeTensorAlgEquiv R k A A
    have hL : ∀ t : B ⊗[R] B, τAA ((1 : k) ⊗ₜ[R] Algebra.TensorProduct.map ιalg ιalg t) =
        Algebra.TensorProduct.map ιk.toAlgHom ιk.toAlgHom (e2 ((1 : k) ⊗ₜ[R] t)) := fun t ↦
      TensorProduct.inductionOn t (fun a b ↦ by
        simp [τAA, he2, TauCeti.Algebra.TensorProduct.baseChangeTensorAlgEquiv_tmul, hι, jB]; rfl)
        (fun _ _ h₁ h₂ ↦ by simp only [map_add, TensorProduct.tmul_add, h₁, h₂])
    refine henselianAlgHom_ext fun b ↦ τAA.injective ?_
    change τAA ((1 : k) ⊗ₜ[R] Algebra.TensorProduct.map ιalg ιalg (comulB b)) =
      τAA ((1 : k) ⊗ₜ[R] Bialgebra.comulAlgHom R A (ιalg b))
    have hR : τAA ((1 : k) ⊗ₜ[R] Bialgebra.comulAlgHom R A (ιalg b)) =
        Bialgebra.comulAlgHom k (k ⊗[R] A) ((1 : k) ⊗ₜ[R] ιalg b) := by
      rw [TensorProduct.comulAlgHom_baseChange]
      exact LinearEquiv.congr_fun
        (TauCeti.Algebra.TensorProduct.baseChangeTensorAlgEquiv_toLinearEquiv R k A A) _
    rw [hL, hcomul b, hR, hι b]
    exact LinearMap.congr_fun (CoalgHom.map_comp_comul ιk.toCoalgHom) (jB b)
  have hrc_lin : ∀ b : B,
      TensorProduct.lid R B (LinearMap.rTensor B counitB.toLinearMap (comulB b)) = b := fun b ↦ by
    have heq : ∀ t : B ⊗[R] B,
        TensorProduct.lid R B (LinearMap.rTensor B counitB.toLinearMap t) =
        Algebra.TensorProduct.lid R B (Algebra.TensorProduct.map counitB (AlgHom.id R B) t) :=
      fun t ↦ TensorProduct.inductionOn t (fun _ _ ↦ by simp) (fun _ _ h₁ h₂ ↦ by simp [h₁, h₂])
    rw [heq]; exact AlgHom.congr_fun hrc b
  let : Coalgebra R B :=
    { comul := comulB.toLinearMap, counit := counitB.toLinearMap
      coassoc := by ext b; exact (AlgHom.congr_fun hcoassoc b).symm
      rTensor_counit_comp_comul := by
        ext b; exact (TensorProduct.lid R B).injective (by simpa using hrc_lin b)
      lTensor_counit_comp_comul := by
        ext b
        have hsw : ∀ t : B ⊗[R] B,
            TensorProduct.rid R B (LinearMap.lTensor B counitB.toLinearMap t) =
            TensorProduct.lid R B
              (LinearMap.rTensor B counitB.toLinearMap (TensorProduct.comm R B B t)) :=
          fun t ↦ TensorProduct.inductionOn t (fun _ _ ↦ by simp) (fun _ _ h₁ h₂ ↦ by simp [h₁, h₂])
        have hc : TensorProduct.comm R B B (comulB b) = comulB b := AlgHom.congr_fun hcomm b
        exact (TensorProduct.rid R B).injective <| by
          change TensorProduct.rid R B (LinearMap.lTensor B counitB.toLinearMap (comulB b)) =
            TensorProduct.rid R B (b ⊗ₜ[R] (1 : R))
          rw [hsw, hc, hrc_lin b, TensorProduct.rid_tmul, one_smul] }
  let : Bialgebra R B :=
    { counit_one := counitB.map_one, mul_compr₂_counit := by ext x y; exact counitB.map_mul x y
      comul_one := comulB.map_one, mul_compr₂_comul := by ext x y; exact comulB.map_mul x y }
  let : HopfAlgebra R B :=
    { antipode := antipodeB.toLinearMap
      mul_antipode_rTensor_comul := by ext b; exact AlgHom.congr_fun hant b
      mul_antipode_lTensor_comul := by
        ext b
        have hsw : ∀ t : B ⊗[R] B,
            LinearMap.mul' R B (LinearMap.lTensor B antipodeB.toLinearMap t) =
            LinearMap.mul' R B
              (LinearMap.rTensor B antipodeB.toLinearMap (TensorProduct.comm R B B t)) :=
          fun t ↦ TensorProduct.inductionOn t (fun _ _ ↦ by simp [mul_comm])
            (fun _ _ h₁ h₂ ↦ by simp only [map_add, h₁, h₂])
        have hc : TensorProduct.comm R B B (comulB b) = comulB b := AlgHom.congr_fun hcomm b
        change LinearMap.mul' R B (LinearMap.lTensor B antipodeB.toLinearMap (comulB b)) = _
        rw [hsw, hc]; exact AlgHom.congr_fun hant b }
  have hcocomm_B : Coalgebra.IsCocomm R B := ⟨by ext b; exact AlgHom.congr_fun hcomm b⟩
  have hproj_B : Module.Projective R B := by
    have : Module.Free R B := Module.free_of_flat_of_isLocalRing; infer_instance
  let Bcat : FiniteLocallyFreeBicommutativeHopfAlgCat.{u} R :=
    ⟨_root_.CommHopfAlgCat.of R B,
      (TauCeti.finiteLocallyFreeBicommutativeHopfAlgProperty_iff R _).mpr ⟨inferInstance, hproj_B,
        hcocomm_B⟩⟩
  let ιb : B →ₐc[R] A :=
    { ιalg with
      map_smul' := fun r x ↦ map_smul ιalg r x
      counit_comp := by ext b; exact AlgHom.congr_fun hι_counit b
      map_comp_comul := by ext b; exact AlgHom.congr_fun hι_comul b }
  let ιcat : Bcat ⟶ A := ObjectProperty.homMk (_root_.CommHopfAlgCat.ofHom ιb)
  exact ⟨Bcat, ιcat, AlgEquiv.refl, hι, hcounit⟩

private lemma surj_comap_of_flat_of_specialFiber_inj
    {B A : Type u} [CommRing B] [CommRing A] [Algebra R B] [Algebra R A]
    [Module.Finite R B] [Module.Finite R A] (ι : B →ₐ[R] A) (hflat : ι.toRingHom.Flat)
    (hinj_k : Function.Injective (Algebra.TensorProduct.map
      (AlgHom.id (R ⧸ IsLocalRing.maximalIdeal R) (R ⧸ IsLocalRing.maximalIdeal R)) ι)) :
    Function.Surjective (PrimeSpectrum.comap ι.toRingHom) := by
  let 𝔪 := IsLocalRing.maximalIdeal R; let k := R ⧸ 𝔪; let _ : Field k := Ideal.Quotient.field 𝔪
  let : Algebra B A := ι.toRingHom.toAlgebra
  have : IsScalarTower R B A := IsScalarTower.of_algebraMap_eq fun r ↦ (ι.commutes r).symm
  have : Module.Flat B A := hflat
  have hff : Module.FaithfullyFlat B A := ⟨fun q hq ↦ by
    have h𝔪B_le : 𝔪.map (algebraMap R B) ≤ q := Ideal.map_le_iff_le_comap.mpr <|
      (IsLocalRing.eq_maximalIdeal (Ideal.isMaximal_comap_of_isIntegral_of_isMaximal
        (algebraMap R B) (fun x ↦ (Algebra.IsIntegral.of_finite R B).isIntegral x) q)).ge
    let eBk := Algebra.TensorProduct.quotIdealMapEquivQuotTensor B 𝔪
    let eAk := Algebra.TensorProduct.quotIdealMapEquivQuotTensor A 𝔪
    let q_k : Ideal (k ⊗[R] B) := (q.map (Ideal.Quotient.mk _)).map eBk.toRingHom
    have hq_k_prime : q_k.IsPrime := by
      have : (q.map (Ideal.Quotient.mk (𝔪.map (algebraMap R B)))).IsMaximal :=
        Ideal.Quotient.maximal_ideal_iff_isField_quotient _ |>.mpr <|
          (DoubleQuot.quotQuotEquivQuotOfLE h𝔪B_le).toMulEquiv.isField
            (Ideal.Quotient.maximal_ideal_iff_isField_quotient q |>.mp hq)
      exact (Ideal.map_isMaximal_of_equiv eBk.toRingEquiv).isPrime
    let φk := (Algebra.TensorProduct.map (AlgHom.id k k) ι).toRingHom
    let : Algebra (k ⊗[R] B) (k ⊗[R] A) := φk.toAlgebra
    have : IsScalarTower k (k ⊗[R] B) (k ⊗[R] A) := IsScalarTower.of_algebraMap_eq fun c ↦
      (Algebra.TensorProduct.map (AlgHom.id k k) ι).commutes c |>.symm
    have : Module.Finite (k ⊗[R] B) (k ⊗[R] A) :=
      Module.Finite.of_restrictScalars_finite k (k ⊗[R] B) (k ⊗[R] A)
    have : Algebra.IsIntegral (k ⊗[R] B) (k ⊗[R] A) := Algebra.IsIntegral.of_finite _ _
    obtain ⟨P_k, _, hPk_prime, hPk_under⟩ := Ideal.exists_ideal_over_prime_of_isIntegral q_k
      (⊥ : Ideal (k ⊗[R] A)) fun b hb ↦ by
        rw [hinj_k ((Ideal.mem_bot.mp hb).trans (map_zero φk).symm)]; exact q_k.zero_mem
    let P : Ideal A := P_k.comap (eAk.toRingHom.comp (Ideal.Quotient.mk _))
    have hP_prime : P.IsPrime := hPk_prime.comap _
    have hP_comap : ∀ b : B, ι b ∈ P ↔ b ∈ q := fun b ↦ by
      change eAk (Ideal.Quotient.mk (𝔪.map (algebraMap R A)) (ι b)) ∈ P_k ↔ b ∈ q
      rw [show eAk (Ideal.Quotient.mk (𝔪.map (algebraMap R A)) (ι b)) =
          φk (eBk (Ideal.Quotient.mk (𝔪.map (algebraMap R B)) b)) from rfl,
        show φk (eBk (Ideal.Quotient.mk (𝔪.map (algebraMap R B)) b)) ∈ P_k ↔
          eBk (Ideal.Quotient.mk (𝔪.map (algebraMap R B)) b) ∈ q_k by
        change _ ∈ P_k.under (k ⊗[R] B) ↔ _; rw [hPk_under]]
      change eBk (Ideal.Quotient.mk (𝔪.map (algebraMap R B)) b) ∈
        Ideal.map eBk.toRingHom (q.map (Ideal.Quotient.mk _)) ↔ b ∈ q
      rw [Ideal.mem_map_iff_of_surjective eBk.toRingHom eBk.surjective]
      exact ⟨fun ⟨y, hy, heq⟩ ↦ by
          rw [eBk.injective heq,
            Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective] at hy
          obtain ⟨b', hb', hmk⟩ := hy
          have := q.add_mem hb' (h𝔪B_le ((Ideal.Quotient.eq (I :=
            𝔪.map (algebraMap R B))).mp hmk.symm))
          rwa [add_sub_cancel] at this,
        fun hb ↦ ⟨Ideal.Quotient.mk _ b, Ideal.mem_map_of_mem _ hb, rfl⟩⟩
    intro htop
    have hle : q • (⊤ : Submodule B A) ≤ P.restrictScalars B := by
      rw [Submodule.smul_le]; intro b hb a _
      change ι b * a ∈ P; exact P.mul_mem_right a ((hP_comap b).mpr hb)
    rw [htop] at hle
    exact hP_prime.ne_top (Ideal.eq_top_of_isUnit_mem P (hle Submodule.mem_top) isUnit_one)⟩
  exact (RingHom.FaithfullyFlat.iff_flat_and_comap_surjective.mp
    ((RingHom.faithfullyFlat_algebraMap_iff (R := B) (S := A)).mpr hff)).2

end HenselianHopfLift

section EtaleQuotientAndSES

variable {R : Type u} [CommRing R] [HenselianLocalRing R]

private lemma specialFiber_baseChange_identityComponentHopfIdeal_eq
    (H : FiniteGroupScheme R) (k : Type u) [Field k] [Algebra R k]
    (e : (R ⧸ IsLocalRing.maximalIdeal R) ≃ₐ[R] k) :
    let K := AlgebraicClosure k
    let A_k := CommHopfAlgCat.baseChange (K := k) (coordinateHopfAlgebra R H).obj
    let I0_k := CommHopfAlgCat.baseChangeHopfIdeal (K := k) (identityComponentHopfIdeal H)
    let A_K := CommHopfAlgCat.baseChange (K := K) A_k
    have : Algebra.FiniteType K A_K := Module.Finite.finiteType (A_K : Type u)
    CommHopfAlgCat.baseChangeHopfIdeal (K := K) I0_k =
      HopfAlgebra.identityComponentHopfIdeal (k := K) (H := A_K) := by
  intro K A_k I0_k A_K _
  let A := coordinateHopfAlgebra R H
  let Q := CommHopfAlgCat.quotient A.obj (identityComponentHopfIdeal H)
  have hQ_Hens : HenselianLocalRing Q := by
    change HenselianLocalRing (A ⧸ (identityComponentHopfIdeal H).toIdeal)
    rw [identityComponentHopfIdeal_toIdeal]
    exact henselianLocalRing_quotient_identityComponentIdeal H
  have : Module.Finite R Q := Module.Finite.of_surjective
    (CommHopfAlgCat.mkQuotient A.obj _).hom.toLinearMap
    (CommHopfAlgCat.mkQuotient_surjective A.obj _)
  let Q_k := CommHopfAlgCat.baseChange (K := k) Q
  have : IsLocalRing Q_k := by
    have : IsLocalRing ((R ⧸ IsLocalRing.maximalIdeal R) ⊗[R] Q) :=
      isLocalRing_tensor_residueField (R := R) (A := Q)
    exact (Algebra.TensorProduct.congr e.symm
      (AlgEquiv.refl : Q ≃ₐ[R] Q)).toRingEquiv.symm.isLocalRing
  have : IsLocalRing (CommHopfAlgCat.baseChange (K := K) Q_k) :=
    isLocalRing_tensor_field_of_local_counit (Bialgebra.counitAlgHom _ Q_k)
  let eIso := CommHopfAlgCat.quotientBaseChangeIso (K := K) I0_k ≪≫
    (CommHopfAlgCat.baseChangeFunctor (K := K)).mapIso
      (CommHopfAlgCat.quotientBaseChangeIso (K := k) (identityComponentHopfIdeal H))
  have : IsLocalRing (CommHopfAlgCat.quotient A_K (CommHopfAlgCat.baseChangeHopfIdeal (K :=
    K) I0_k)) :=
    (RingEquiv.ofBijective eIso.hom.hom.toAlgHom.toRingHom
      (ConcreteCategory.bijective_of_isIso eIso.hom)).symm.isLocalRing
  have hle1 : HopfAlgebra.identityComponentHopfIdeal (k := K) (H := A_K) ≤
      CommHopfAlgCat.baseChangeHopfIdeal (K := K) I0_k := by
    change (HopfAlgebra.identityComponentHopfIdeal (k := K) (H := A_K)).toIdeal ≤
      (CommHopfAlgCat.baseChangeHopfIdeal (K := K) I0_k).toIdeal
    rw [← (Ideal.mk_ker (I := (CommHopfAlgCat.baseChangeHopfIdeal (K := K) I0_k).toIdeal))]
    exact CommHopfAlgCat.identityComponentHopfIdeal_toIdeal_le_ker_of_connected
      (CommHopfAlgCat.mkQuotient A_K (CommHopfAlgCat.baseChangeHopfIdeal (K := K) I0_k))
  have hle2 : CommHopfAlgCat.baseChangeHopfIdeal (K := K) I0_k ≤
      HopfAlgebra.identityComponentHopfIdeal (k := K) (H := A_K) := by
    let Iid := HopfAlgebra.identityComponentHopfIdeal (k := K) (H := A_K)
    change (CommHopfAlgCat.baseChangeHopfIdeal (K := K) I0_k).toIdeal ≤ Iid.toIdeal
    rw [CommHopfAlgCat.baseChangeHopfIdeal_toIdeal, CommHopfAlgCat.baseChangeHopfIdeal_toIdeal,
      identityComponentHopfIdeal_toIdeal, identityComponentIdeal_eq_span, Ideal.map_span,
      Ideal.map_span, Set.image_singleton, Set.image_singleton, Ideal.span_singleton_le_iff_mem]
    let eK : A_K := (1 : K) ⊗ₜ[k] ((1 : k) ⊗ₜ[R] identityIdempotent H)
    have hgen : Algebra.TensorProduct.includeRight (R := k) (A := K) (B := A_k)
        (Algebra.TensorProduct.includeRight (R := R) (A := k) (B := A)
          (1 - identityIdempotent H)) = 1 - eK := by
      simp only [Algebra.TensorProduct.includeRight_apply, TensorProduct.tmul_sub]; rfl
    rw [hgen, ← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_one, sub_eq_zero]
    let qid := CommHopfAlgCat.mkQuotient A_K Iid
    have hidem : IsIdempotentElem (qid.hom eK) :=
      (((isIdempotentElem_identityIdempotent H).map
        (Algebra.TensorProduct.includeRight (R := R) (A := k) (B := A)).toRingHom).map
        (Algebra.TensorProduct.includeRight (R := k) (A := K) (B := A_k)).toRingHom).map
        qid.hom.toAlgHom.toRingHom
    have : IsNoetherianRing A_K := Algebra.FiniteType.isNoetherianRing K A_K
    have hto : Iid.toIdeal =
        PrimeSpectrum.connectedComponentIdeal (Bialgebra.augmentationPoint K A_K) :=
      TauCeti.HopfAlgebra.identityComponentHopfIdeal_toIdeal (k := K) (H := A_K)
    have hconn : ConnectedSpace (PrimeSpectrum (A_K ⧸ Iid.toIdeal)) := by
      rw [hto]; exact PrimeSpectrum.connectedSpace_quotient_connectedComponentIdeal _
    have hnt : Nontrivial (A_K ⧸ Iid.toIdeal) := by
      rw [hto]; exact PrimeSpectrum.nontrivial_quotient_connectedComponentIdeal _
    rcases (TauCeti.connectedSpace_primeSpectrum_iff_idempotent_eq_zero_or_one.mp hconn) _
        hidem with h0 | h1
    · exfalso
      have hcomp : Coalgebra.counit (R := K) (qid.hom eK) = Coalgebra.counit (R := K) eK :=
        LinearMap.congr_fun (CoalgHom.counit_comp qid.hom.toCoalgHom) eK
      have hc : Coalgebra.counit (R := K) (qid.hom eK) = 1 := by
        rw [hcomp]
        change Coalgebra.counit (R := K) ((1 : K) ⊗ₜ[k] ((1 : k) ⊗ₜ[R] identityIdempotent H)) = 1
        simp [counit_identityIdempotent H]
      rw [h0, map_zero] at hc; exact zero_ne_one hc
    · exact h1.symm
  exact le_antisymm hle2 hle1

private lemma baseChangeHopfIdeal_kernelHopfIdeal_eq
    {k K : Type u} [Field k] [Field K] [Algebra k K]
    {B A : _root_.CommHopfAlgCat.{u} k} (ι : B ⟶ A) :
    CommHopfAlgCat.baseChangeHopfIdeal (K := K) (CommHopfAlgCat.kernelHopfIdeal ι) =
      CommHopfAlgCat.kernelHopfIdeal (CommHopfAlgCat.baseChangeMap (K := K) ι) := by
  have hle : ∀ (f : B →+* A) (g : A →+* CommHopfAlgCat.baseChange (K := K) A)
      (h : B →+* CommHopfAlgCat.baseChange (K := K) B)
      (kmap : CommHopfAlgCat.baseChange (K := K) B →+* CommHopfAlgCat.baseChange (K := K) A)
      (hcomm : ∀ b, g (f b) = kmap (h b)) (I : Ideal B),
      (I.map f).map g = (I.map h).map kmap := fun f g h kmap hcomm I ↦ by
    rw [Ideal.map_map, Ideal.map_map]; congr 1; ext b; exact hcomm b
  have hid : (CommHopfAlgCat.baseChangeHopfIdeal (K :=
    K) (CommHopfAlgCat.kernelHopfIdeal ι)).toIdeal =
      (CommHopfAlgCat.kernelHopfIdeal (CommHopfAlgCat.baseChangeMap (K := K) ι)).toIdeal := by
    rw [CommHopfAlgCat.kernelHopfIdeal_def, CommHopfAlgCat.kernelHopfIdeal_def,
      CommHopfAlgCat.baseChangeHopfIdeal_toIdeal, HopfIdeal.map_toIdeal, HopfIdeal.map_toIdeal,
      ← CommHopfAlgCat.baseChangeHopfIdeal_augmentation, CommHopfAlgCat.baseChangeHopfIdeal_toIdeal]
    exact hle ι.hom.toAlgHom.toRingHom
      (Algebra.TensorProduct.includeRight (R := k) (A := K) (B := A)).toRingHom
      (Algebra.TensorProduct.includeRight (R := k) (A := K) (B := B)).toRingHom
      (CommHopfAlgCat.baseChangeMap (K := K) ι).hom.toAlgHom.toRingHom (fun _ ↦ rfl) _
  exact HopfIdeal.ext fun x ↦ by
    change x ∈ (CommHopfAlgCat.baseChangeHopfIdeal (K := K) _).toIdeal ↔
      x ∈ (CommHopfAlgCat.kernelHopfIdeal _).toIdeal
    rw [hid]

private lemma kernelHopfIdeal_le_of_surj_factor
    {K : Type u} [Field K] {B₁ B₂ A : _root_.CommHopfAlgCat.{u} K}
    (f₁ : B₁ ⟶ A) (f₂ : B₂ ⟶ A) (g : B₂ → B₁) (hg_surj : Function.Surjective g)
    (hcomm : ∀ x, f₁.hom (g x) = f₂.hom x) :
    CommHopfAlgCat.kernelHopfIdeal f₁ ≤ CommHopfAlgCat.kernelHopfIdeal f₂ := by
  change (CommHopfAlgCat.kernelHopfIdeal f₁).toIdeal ≤ (CommHopfAlgCat.kernelHopfIdeal f₂).toIdeal
  rw [CommHopfAlgCat.kernelHopfIdeal_toIdeal, CommHopfAlgCat.kernelHopfIdeal_toIdeal,
    Ideal.map_le_iff_le_comap]
  intro y hy; obtain ⟨x, rfl⟩ := hg_surj y
  have hc1 : Coalgebra.counit (R := K) (f₁.hom (g x)) = Coalgebra.counit (R := K) (g x) :=
    LinearMap.congr_fun (CoalgHom.counit_comp f₁.hom.toCoalgHom) _
  have hc2 : Coalgebra.counit (R := K) (f₂.hom x) = Coalgebra.counit (R := K) x :=
    LinearMap.congr_fun (CoalgHom.counit_comp f₂.hom.toCoalgHom) _
  have hcx : Coalgebra.counit (R := K) x = 0 := by
    rw [← hc2, ← hcomm x, hc1]; exact (HopfIdeal.mem_augmentation K _).mp hy
  rw [Ideal.mem_comap]
  change f₁.hom (g x) ∈ Ideal.map _ _
  rw [hcomm x]
  exact Ideal.mem_map_of_mem _ ((HopfIdeal.mem_augmentation K _).mpr hcx)

private lemma specialFiber_coinvariants_props_aux
    {k : Type u} [Field k] {A_k : _root_.CommHopfAlgCat.{u} k} [Module.Finite k A_k]
    {I0_k : HopfIdeal k A_k}
    (hI0_K_eq :
      let K := AlgebraicClosure k
      let A_K := CommHopfAlgCat.baseChange (K := K) A_k
      have : Algebra.FiniteType K A_K := Module.Finite.finiteType (A_K : Type u)
      CommHopfAlgCat.baseChangeHopfIdeal (K := K) I0_k =
        HopfAlgebra.identityComponentHopfIdeal (k := K) (H := A_K))
    (B_k : _root_.CommHopfAlgCat.{u} k) (ι_k : B_k ⟶ A_k)
    (eBk : B_k ≃ₐ[k] I0_k.coinvariants) (hι : ∀ x, ι_k.hom x = (eBk x : A_k))
    (hker_le : CommHopfAlgCat.kernelHopfIdeal ι_k ≤ I0_k)
    [Coalgebra.IsCocomm k A_k] :
    Module.Finite k B_k ∧ Algebra.Etale k B_k ∧ Coalgebra.IsCocomm k B_k ∧
      Function.Injective ι_k.hom ∧ CommHopfAlgCat.kernelHopfIdeal ι_k = I0_k := by
  let K := AlgebraicClosure k; let A_K := CommHopfAlgCat.baseChange (K := K) A_k
  have : Algebra.FiniteType K A_K := Module.Finite.finiteType (A_K : Type u)
  let AK_ft : FiniteTypeCommHopfAlgCat.{u, u} K := FiniteTypeCommHopfAlgCat.of K A_K
  let eBC : K ⊗[k] I0_k.coinvariants ≃ₐ[K]
      (CommHopfAlgCat.baseChangeHopfIdeal (K := K) I0_k).coinvariants :=
    CommHopfAlgCat.coinvariantsBaseChangeEquiv I0_k
  have : Module.Finite K (CommHopfAlgCat.baseChangeHopfIdeal (K := K) I0_k).coinvariants := by
    rw [hI0_K_eq]
    exact FiniteTypeCommHopfAlgCat.moduleFinite_coinvariants_of_le_identityComponentHopfIdeal
      AK_ft _ le_rfl
  have : Algebra.Etale K (CommHopfAlgCat.baseChangeHopfIdeal (K := K) I0_k).coinvariants := by
    rw [hI0_K_eq]
    exact FiniteTypeCommHopfAlgCat.algebraEtale_coinvariants_of_le_identityComponentHopfIdeal
      AK_ft _ le_rfl
  have : Module.Finite K (K ⊗[k] I0_k.coinvariants) := Module.Finite.equiv eBC.symm.toLinearEquiv
  have : Algebra.Etale K (K ⊗[k] I0_k.coinvariants) := Algebra.Etale.of_equiv eBC.symm
  obtain ⟨hfin_c, het_c⟩ := finite_and_etale_of_baseChange_field (k := k) (K := K)
    (B := I0_k.coinvariants)
  have hfin : Module.Finite k B_k := Module.Finite.equiv eBk.symm.toLinearEquiv
  have het : Algebra.Etale k B_k := Algebra.Etale.of_equiv eBk.symm
  have hinj_ι : Function.Injective ι_k.hom := fun x y hxy ↦
    eBk.injective (Subtype.ext (by rw [← hι x, ← hι y, hxy]))
  have hcocomm_Bk : Coalgebra.IsCocomm k B_k := isCocomm_of_injective ι_k.hom hinj_ι
  have hker_ιk : CommHopfAlgCat.kernelHopfIdeal ι_k = I0_k := by
    refine le_antisymm hker_le ?_
    rw [← CommHopfAlgCat.baseChangeHopfIdeal_le_iff_of_faithfullyFlat (K := K),
      baseChangeHopfIdeal_kernelHopfIdeal_eq ι_k, hI0_K_eq]
    have hNorm_K := FiniteTypeCommHopfAlgCat.isNormal_identityComponentHopfIdeal AK_ft
    have hle_comp :
        CommHopfAlgCat.kernelHopfIdeal (FiniteTypeCommHopfAlgCat.componentCoordinateHom AK_ft) ≤
        CommHopfAlgCat.kernelHopfIdeal (CommHopfAlgCat.baseChangeMap (K := K) ι_k) := by
      rw [← FiniteTypeCommHopfAlgCat.componentCoinvariantsIso_hom_comp AK_ft]
      refine (CommHopfAlgCat.kernelHopfIdeal_comp_le _ _).trans ?_
      let eEq := Subalgebra.equivOfEq _ _ (congrArg HopfIdeal.coinvariants hI0_K_eq)
      let g_alg : K ⊗[k] B_k ≃ₐ[K] (HopfAlgebra.identityComponentHopfIdeal (k := K) (H :=
        A_K)).coinvariants :=
        (Algebra.TensorProduct.congr AlgEquiv.refl eBk).trans (eBC.trans eEq)
      refine kernelHopfIdeal_le_of_surj_factor (CommHopfAlgCat.coinvariantsι hNorm_K)
        (CommHopfAlgCat.baseChangeMap (K := K) ι_k) g_alg g_alg.surjective fun x ↦ ?_
      refine TensorProduct.inductionOn x (fun c b ↦ ?_) (fun _ _ h₁ h₂ ↦ by simp only [map_add, h₁,
        h₂])
      change (eBC (c ⊗ₜ[k] eBk b) : A_K) = c ⊗ₜ[k] ι_k.hom b
      rw [CommHopfAlgCat.coe_coinvariantsBaseChangeEquiv, hι b]; rfl
    rwa [FiniteTypeCommHopfAlgCat.kernelHopfIdeal_componentCoordinateHom AK_ft] at hle_comp
  exact ⟨hfin, het, hcocomm_Bk, hinj_ι, hker_ιk⟩

private lemma specialFiber_coinvariants_props
    (H : FiniteGroupScheme R) (k : Type u) [Field k] [Algebra R k]
    (e : (R ⧸ IsLocalRing.maximalIdeal R) ≃ₐ[R] k) :
    let A_k := CommHopfAlgCat.baseChange (K := k) (coordinateHopfAlgebra R H).obj
    let I0_k := CommHopfAlgCat.baseChangeHopfIdeal (K := k) (identityComponentHopfIdeal H)
    ∃ (B_k : _root_.CommHopfAlgCat.{u} k) (ι_k : B_k ⟶ A_k),
      Module.Finite k B_k ∧ Algebra.Etale k B_k ∧ Coalgebra.IsCocomm k B_k ∧
      Function.Injective ι_k.hom ∧ CommHopfAlgCat.kernelHopfIdeal ι_k = I0_k := by
  intro A_k I0_k
  have hcocomm_Ak : Coalgebra.IsCocomm k A_k := isCocomm_baseChange (coordinateHopfAlgebra R H).obj
  have hNorm : I0_k.IsNormal :=
    ((HopfIdeal.isCentral_bot_iff_isCocomm.mpr hcocomm_Ak).mono bot_le).isNormal
  exact ⟨CommHopfAlgCat.coinvariants hNorm, CommHopfAlgCat.coinvariantsι hNorm,
    specialFiber_coinvariants_props_aux
      (specialFiber_baseChange_identityComponentHopfIdeal_eq H k e)
      (CommHopfAlgCat.coinvariants hNorm) (CommHopfAlgCat.coinvariantsι hNorm)
      AlgEquiv.refl (fun _ ↦ rfl) (CommHopfAlgCat.kernelHopfIdeal_coinvariantsι_le hNorm)⟩

private lemma exists_etaleHopfLift (H : FiniteGroupScheme R) :
    ∃ (B : FiniteLocallyFreeBicommutativeHopfAlgCat.{u} R) (ι : B ⟶ coordinateHopfAlgebra R H),
      Algebra.Etale R B ∧
      (FiniteLocallyFreeBicommutativeHopfAlgCat.toBialgHom ι).toAlgHom.toRingHom.Flat ∧
      Function.Surjective (PrimeSpectrum.comap
        (FiniteLocallyFreeBicommutativeHopfAlgCat.toBialgHom ι).toAlgHom.toRingHom) ∧
      CommHopfAlgCat.kernelHopfIdeal ι.hom = identityComponentHopfIdeal H := by
  let 𝔪 := IsLocalRing.maximalIdeal R; let k := R ⧸ 𝔪; let _ : Field k := Ideal.Quotient.field 𝔪
  let A := coordinateHopfAlgebra R H
  let A_k := CommHopfAlgCat.baseChange (K := k) A.obj
  let I0_k := CommHopfAlgCat.baseChangeHopfIdeal (K := k) (identityComponentHopfIdeal H)
  obtain ⟨B_k, ι_k, hfin_Bk, het_Bk, hcocomm_Bk, hinj_ιk, hker_ιk⟩ :=
    specialFiber_coinvariants_props H k AlgEquiv.refl
  obtain ⟨B, _, _, het_B, hfin_B, ⟨ek⟩⟩ :=
    TauCeti.HenselianRing.exists_etale_and_finite_and_tensorProduct_algEquiv 𝔪 B_k
  obtain ⟨Bcat, ιcat, eB, hι, hcounit⟩ := henselianHopfLift_cat (A := A) B B_k ek ι_k.hom
  have het_Bcat : Algebra.Etale R Bcat := Algebra.Etale.of_equiv eB
  let ek' : k ⊗[R] Bcat ≃ₐ[k] B_k :=
    (Algebra.TensorProduct.congr AlgEquiv.refl eB.symm).trans ek
  let ιalg := (FiniteLocallyFreeBicommutativeHopfAlgCat.toBialgHom ιcat).toAlgHom
  have hι' : ∀ b : Bcat, ((1 : k) ⊗ₜ[R] ιalg b : k ⊗[R] A) = ι_k.hom (ek' ((1 : k) ⊗ₜ[R] b)) :=
    fun b ↦ by simpa [ek', ιalg] using hι (eB.symm b)
  have hcounit' : ∀ b : Bcat, algebraMap R k (Coalgebra.counit (R := R) b) =
      Coalgebra.counit (R := k) (ek' ((1 : k) ⊗ₜ[R] b)) := fun b ↦ by
    have h := hcounit (eB.symm b)
    rw [eB.apply_symm_apply b] at h
    exact h
  have hι_k : Algebra.TensorProduct.map (AlgHom.id k k) ιalg =
      ι_k.hom.toAlgHom.comp ek'.toAlgHom := by
    apply AlgHom.ext; intro x
    refine TensorProduct.inductionOn x (fun c b ↦ ?_) (fun _ _ h₁ h₂ ↦ by simp [h₁, h₂])
    rw [show c ⊗ₜ[R] b =
      c • ((1 : k) ⊗ₜ[R] b) by rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one],
      map_smul, map_smul, show Algebra.TensorProduct.map (AlgHom.id k k) ιalg ((1 : k) ⊗ₜ[R] b) =
        (1 : k) ⊗ₜ[R] ιalg b from rfl, hι' b]; rfl
  have hflat : ιalg.toRingHom.Flat := flat_of_finiteEtale_of_projective ιalg
  have hsurj := surj_comap_of_flat_of_specialFiber_inj ιalg hflat
    (by rw [hι_k]; exact hinj_ιk.comp ek'.injective)
  have hker_le : CommHopfAlgCat.kernelHopfIdeal ιcat.hom ≤ identityComponentHopfIdeal H := by
    rw [CommHopfAlgCat.kernelHopfIdeal_le_iff]
    apply CommHopfAlgCat.hom_ext; apply BialgHom.coe_toAlgHom_injective
    refine henselianAlgHom_ext fun b ↦ ?_
    have hcomp_mk := CommHopfAlgCat.mkQuotient_comp_quotientBaseChangeIso_hom (K := k)
      (identityComponentHopfIdeal H)
    have hιk_comp : ι_k ≫ CommHopfAlgCat.mkQuotient A_k I0_k = _root_.CommHopfAlgCat.ofHom
        ((Bialgebra.unitBialgHom k _).comp (Bialgebra.counitBialgHom k B_k)) := by
      rw [← CommHopfAlgCat.kernelHopfIdeal_le_iff]; exact hker_ιk.le
    change (CommHopfAlgCat.baseChangeMap (K := k)
        (CommHopfAlgCat.mkQuotient A.obj (identityComponentHopfIdeal H))).hom
          ((1 : k) ⊗ₜ[R] ιalg b) =
      (1 : k) ⊗ₜ[R] algebraMap R _ (Coalgebra.counit (R := R) b)
    rw [← hcomp_mk, CommHopfAlgCat.hom_comp, BialgHom.comp_apply, hι' b,
      show (CommHopfAlgCat.mkQuotient A_k I0_k).hom (ι_k.hom (ek' ((1 : k) ⊗ₜ[R] b))) =
        algebraMap k _ (Coalgebra.counit (R := k) (ek' ((1 : k) ⊗ₜ[R] b))) from
        congrArg (fun m ↦ m.hom (ek' ((1 : k) ⊗ₜ[R] b))) hιk_comp]
    have hcomm_iso := (CommHopfAlgCat.quotientBaseChangeIso (K := k)
      (identityComponentHopfIdeal H)).hom.hom.toAlgHom.commutes
      (Coalgebra.counit (R := k) (ek' ((1 : k) ⊗ₜ[R] b)))
    change (CommHopfAlgCat.quotientBaseChangeIso (K := k)
      (identityComponentHopfIdeal H)).hom.hom.toAlgHom _ = _
    rw [hcomm_iso, ← hcounit' b]
    change algebraMap R k (Coalgebra.counit (R := R) b) ⊗ₜ[R] (1 : _) = _
    rw [Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul,
      Algebra.smul_def, mul_one]
  have hker_ge : identityComponentHopfIdeal H ≤ CommHopfAlgCat.kernelHopfIdeal ιcat.hom := by
    change (identityComponentHopfIdeal H).toIdeal ≤
      (CommHopfAlgCat.kernelHopfIdeal ιcat.hom).toIdeal
    rw [identityComponentHopfIdeal_toIdeal, identityComponentIdeal_eq_span,
      Ideal.span_singleton_le_iff_mem]
    let J := (CommHopfAlgCat.kernelHopfIdeal ιcat.hom).toIdeal
    let eAk := Algebra.TensorProduct.quotIdealMapEquivQuotTensor A 𝔪
    have hker_map : (CommHopfAlgCat.kernelHopfIdeal ι_k).toIdeal =
        J.map (Algebra.TensorProduct.includeRight (R := R) (A := k) (B := A)).toRingHom := by
      dsimp only [J]
      rw [CommHopfAlgCat.kernelHopfIdeal_toIdeal, CommHopfAlgCat.kernelHopfIdeal_toIdeal]
      have hce : ∀ z : k ⊗[R] Bcat, Coalgebra.counit (R := k) (ek' z) = Coalgebra.counit (R :=
        k) z :=
        fun z ↦ TensorProduct.inductionOn z (fun c b ↦ by
          rw [show c ⊗ₜ[R] b =
            c • ((1 : k) ⊗ₜ[R] b) by rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one],
            map_smul, map_smul, map_smul, ← hcounit' b]; simp [Algebra.smul_def])
          (fun _ _ h₁ h₂ ↦ by simp only [map_add, h₁, h₂])
      have heq_aug : (HopfIdeal.augmentation k B_k).toIdeal =
          ((HopfIdeal.augmentation R Bcat).toIdeal.map
            (Algebra.TensorProduct.includeRight (R := R) (A := k) (B := Bcat)).toRingHom).map
            ek'.toRingEquiv.toRingHom := by
        have hbc_aug : (HopfIdeal.augmentation R Bcat).toIdeal.map
            (Algebra.TensorProduct.includeRight (R := R) (A := k) (B := Bcat)).toRingHom =
            (HopfIdeal.augmentation k (CommHopfAlgCat.baseChange (K := k) Bcat.obj)).toIdeal := by
          rw [← CommHopfAlgCat.baseChangeHopfIdeal_augmentation (K := k),
            CommHopfAlgCat.baseChangeHopfIdeal_toIdeal]
          rfl
        rw [hbc_aug]
        ext y; obtain ⟨x, rfl⟩ := ek'.surjective y
        rw [Ideal.mem_map_iff_of_surjective ek'.toRingEquiv.toRingHom ek'.surjective]
        exact ⟨fun hy ↦ ⟨x, by rw [HopfIdeal.mem_toIdeal,
          HopfIdeal.mem_augmentation] at hy ⊢; rwa [← hce x], rfl⟩,
          fun ⟨x', hx', heq⟩ ↦ by rw [ek'.injective heq] at hx'
                                  rw [HopfIdeal.mem_toIdeal,
                                    HopfIdeal.mem_augmentation] at hx' ⊢; rwa [hce x]⟩
      rw [heq_aug, Ideal.map_map, Ideal.map_map, Ideal.map_map]; congr 1; ext b; exact (hι' b).symm
    have hmem_k : (1 : k) ⊗ₜ[R] (1 - identityIdempotent H) ∈
        J.map (Algebra.TensorProduct.includeRight (R := R) (A := k) (B := A)).toRingHom := by
      rw [← hker_map, hker_ιk, CommHopfAlgCat.baseChangeHopfIdeal_toIdeal,
        identityComponentHopfIdeal_toIdeal, identityComponentIdeal_eq_span]
      exact Ideal.mem_map_of_mem _ (Ideal.subset_span rfl)
    have hmem_q : Ideal.Quotient.mk (𝔪.map (algebraMap R A)) (1 - identityIdempotent H) ∈
        J.map (Ideal.Quotient.mk (𝔪.map (algebraMap R A))) := by
      have h1 : eAk (Ideal.Quotient.mk (𝔪.map (algebraMap R A)) (1 - identityIdempotent H)) ∈
          (J.map (Ideal.Quotient.mk (𝔪.map (algebraMap R A)))).map eAk.toRingEquiv.toRingHom := by
        rw [Ideal.map_map]; exact hmem_k
      rw [Ideal.mem_map_iff_of_surjective eAk.toRingEquiv.toRingHom eAk.surjective] at h1
      obtain ⟨y, hy, hy'⟩ := h1; rwa [← eAk.injective hy']
    rw [Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective] at hmem_q
    obtain ⟨j, hj, hjm⟩ := hmem_q
    set m := (1 - identityIdempotent H) - j
    have hm_mem : m ∈ 𝔪.map (algebraMap R A) :=
      (Ideal.Quotient.eq (I := 𝔪.map (algebraMap R A))).mp hjm.symm
    have hmul : (1 - identityIdempotent H) * (1 - m) = (1 - identityIdempotent H) * j := by
      have hidem := (isIdempotentElem_identityIdempotent H).one_sub.eq
      calc (1 - identityIdempotent H) * (1 - m)
          = (1 - identityIdempotent H) - ((1 - identityIdempotent H) * (1 - identityIdempotent H) -
              (1 - identityIdempotent H) * j) := by ring
        _ = (1 - identityIdempotent H) * j := by rw [hidem]; ring
    obtain ⟨u, hu⟩ : IsUnit (1 - m) := by
      by_contra hnu
      obtain ⟨M, hM, hleM⟩ := Ideal.exists_le_maximal (Ideal.span {1 - m})
        (Ideal.span_singleton_ne_top hnu)
      have hmem : 1 - m ∈ M := hleM (Ideal.subset_span rfl)
      have hmM : m ∈ M := (Ideal.map_le_iff_le_comap.mpr <| (IsLocalRing.eq_maximalIdeal
        (Ideal.isMaximal_comap_of_isIntegral_of_isMaximal (algebraMap R A)
          (fun x ↦ (Algebra.IsIntegral.of_finite R A).isIntegral x) M)).ge) hm_mem
      exact hM.ne_top (Ideal.eq_top_of_isUnit_mem M (by simpa using M.add_mem hmem hmM) isUnit_one)
    rw [show 1 - identityIdempotent H = (u⁻¹ : Aˣ) * ((1 - identityIdempotent H) * j) by
      rw [← hmul, ← hu, mul_comm (1 -
        identityIdempotent H) (u : A), ← mul_assoc, Units.inv_mul, one_mul]]
    exact J.mul_mem_left _ (J.mul_mem_left _ hj)
  exact ⟨Bcat, ιcat, het_Bcat, hflat, hsurj, le_antisymm hker_le hker_ge⟩

private noncomputable def etaleHopfAlg (H : FiniteGroupScheme R) :
    FiniteLocallyFreeBicommutativeHopfAlgCat.{u} R := (exists_etaleHopfLift H).choose

private noncomputable def etaleHopfIncl (H : FiniteGroupScheme R) :
    etaleHopfAlg H ⟶ coordinateHopfAlgebra R H := (exists_etaleHopfLift H).choose_spec.choose

private lemma etaleHopfIncl_spec (H : FiniteGroupScheme R) :
    Algebra.Etale R (etaleHopfAlg H) ∧
    (FiniteLocallyFreeBicommutativeHopfAlgCat.toBialgHom
      (etaleHopfIncl H)).toAlgHom.toRingHom.Flat ∧
    Function.Surjective (PrimeSpectrum.comap
      (FiniteLocallyFreeBicommutativeHopfAlgCat.toBialgHom (etaleHopfIncl H)).toAlgHom.toRingHom) ∧
    CommHopfAlgCat.kernelHopfIdeal (etaleHopfIncl H).hom = identityComponentHopfIdeal H :=
  (exists_etaleHopfLift H).choose_spec.choose_spec

/-- The canonical finite étale quotient `H^{et}` of a finite locally free commutative group scheme
`H` over a Henselian local ring `R`. -/
noncomputable def etaleQuotient (H : FiniteGroupScheme R) : FiniteGroupScheme R :=
  (hopfEquiv R).functor.obj (op (etaleHopfAlg H))

private noncomputable def etaleQuotientHopfIso (H : FiniteGroupScheme R) :
    coordinateHopfAlgebra R (etaleQuotient H) ≅ etaleHopfAlg H :=
  ((hopfEquiv R).unitIso.app (op (etaleHopfAlg H))).unop

omit [HenselianLocalRing R] in
private noncomputable def ofCoordHopfMap {G H : FiniteGroupScheme R}
    (φ : coordinateHopfAlgebra R H ⟶ coordinateHopfAlgebra R G) : G ⟶ H :=
  ((hopfEquiv R).rightOp.inverse.preimage φ).unop

omit [HenselianLocalRing R] in
private lemma coordHopfMap_ofCoordHopfMap {G H : FiniteGroupScheme R}
    (φ : coordinateHopfAlgebra R H ⟶ coordinateHopfAlgebra R G) :
    coordHopfMap (ofCoordHopfMap φ) = φ := by
  rw [coordHopfMap_def, ofCoordHopfMap, Quiver.Hom.op_unop]
  exact (hopfEquiv R).rightOp.inverse.map_preimage φ

/-- The canonical faithfully flat quotient morphism `H ↠ H^{et}` onto the étale quotient. -/
noncomputable def etaleProj (H : FiniteGroupScheme R) : H ⟶ etaleQuotient H :=
  ofCoordHopfMap ((etaleQuotientHopfIso H).hom ≫ etaleHopfIncl H)

private lemma coordHopfMap_etaleProj (H : FiniteGroupScheme R) :
    coordHopfMap (etaleProj H) = (etaleQuotientHopfIso H).hom ≫ etaleHopfIncl H :=
  coordHopfMap_ofCoordHopfMap _

/-- The étale quotient `etaleQuotient H` is étale over `Spec R`. -/
theorem etale_etaleQuotient (H : FiniteGroupScheme R) : Etale (etaleQuotient H).obj.obj.X.hom := by
  rw [etale_hom_iff_algebraEtale]
  let e : etaleHopfAlg H ≃ₐ[R] coordinateHopfAlgebra R (etaleQuotient H) :=
    AlgEquiv.ofBijective
      (FiniteLocallyFreeBicommutativeHopfAlgCat.toBialgHom (etaleQuotientHopfIso H).inv).toAlgHom
      (ConcreteCategory.bijective_of_isIso (etaleQuotientHopfIso H).inv)
  have : Algebra.Etale R (etaleHopfAlg H) := (etaleHopfIncl_spec H).1
  exact Algebra.Etale.of_equiv e

omit [HenselianLocalRing R] in
private lemma coordHopfMap_zeroHom {G H : FiniteGroupScheme R} :
    coordHopfMap (zeroHom G H) =
      ObjectProperty.homMk (_root_.CommHopfAlgCat.ofHom
        ((Bialgebra.unitBialgHom R (coordinateHopfAlgebra R G)).comp
          (Bialgebra.counitBialgHom R (coordinateHopfAlgebra R H)))) := by
  let triv : FiniteLocallyFreeBicommutativeHopfAlgCat.{u} R :=
    FiniteLocallyFreeBicommutativeHopfAlgCat.of R R
  let T := (hopfEquiv R).functor.obj (op triv)
  let eT : coordinateHopfAlgebra R T ≅ triv := ((hopfEquiv R).unitIso.app (op triv)).unop
  let uH : coordinateHopfAlgebra R H ⟶ triv :=
    ObjectProperty.homMk (_root_.CommHopfAlgCat.ofHom (Bialgebra.counitBialgHom R _))
  let vG : triv ⟶ coordinateHopfAlgebra R G :=
    ObjectProperty.homMk (_root_.CommHopfAlgCat.ofHom (Bialgebra.unitBialgHom R _))
  have htriv_zero : IsZero T := by
    refine ⟨fun X ↦ ⟨{
        default := ofCoordHopfMap (ObjectProperty.homMk
          (_root_.CommHopfAlgCat.ofHom (Bialgebra.counitBialgHom R _)) ≫ eT.inv)
        uniq := fun g ↦ by
          apply coordHopfMap_injective; apply (cancel_mono eT.hom).mp
          rw [coordHopfMap_ofCoordHopfMap, Category.assoc, Iso.inv_hom_id, Category.comp_id]
          apply FiniteLocallyFreeBicommutativeHopfAlgCat.hom_ext; apply BialgHom.ext; intro x
          exact LinearMap.congr_fun (CoalgHom.counit_comp
            (FiniteLocallyFreeBicommutativeHopfAlgCat.toBialgHom
              (coordHopfMap g ≫ eT.hom)).toCoalgHom) x }⟩,
      fun X ↦ ⟨{
        default := ofCoordHopfMap (eT.hom ≫ ObjectProperty.homMk
          (_root_.CommHopfAlgCat.ofHom (Bialgebra.unitBialgHom R _)))
        uniq := fun g ↦ by
          apply coordHopfMap_injective; apply (cancel_epi eT.inv).mp
          rw [coordHopfMap_ofCoordHopfMap, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
          apply FiniteLocallyFreeBicommutativeHopfAlgCat.hom_ext; apply BialgHom.ext; intro r
          have hr : r = algebraMap R _ r :=
            (RingHom.congr_fun (Algebra.algebraMap_self (R := R)) r).symm
          rw [hr]; exact (FiniteLocallyFreeBicommutativeHopfAlgCat.toBialgHom
            (eT.inv ≫ coordHopfMap g)).toAlgHom.commutes r }⟩⟩
  let g1 : G ⟶ T := ofCoordHopfMap (eT.hom ≫ vG)
  let g2 : T ⟶ H := ofCoordHopfMap (uH ≫ eT.inv)
  have h0 : g1 ≫ g2 = zeroHom G H := by
    rw [htriv_zero.eq_of_tgt g1 (zeroHom G T), zeroHom_comp]
  rw [← h0, coordHopfMap_comp, coordHopfMap_ofCoordHopfMap, coordHopfMap_ofCoordHopfMap,
    Category.assoc, ← Category.assoc eT.inv, Iso.inv_hom_id, Category.id_comp]
  apply FiniteLocallyFreeBicommutativeHopfAlgCat.hom_ext; apply BialgHom.ext; intro x; rfl

private lemma ker_coordHopfMap_connectedIncl (H : FiniteGroupScheme R) :
    RingHom.ker (FiniteLocallyFreeBicommutativeHopfAlgCat.toBialgHom
      (coordHopfMap (connectedIncl H))).toAlgHom.toRingHom = identityComponentIdeal H := by
  let A := coordinateHopfAlgebra R H
  let B := coordinateHopfAlgebra R (connectedComponent H)
  let φ := FiniteLocallyFreeBicommutativeHopfAlgCat.toBialgHom (coordHopfMap (connectedIncl H))
  have hsurj : Function.Surjective φ :=
    (isClosedImmersion_iff_surjective_coordHopfMap (connectedIncl H)).mp
      (isClosedImmersion_connectedIncl H)
  have hlocB : HenselianLocalRing B := henselianLocalRing_coordinateHopfAlgebra_connectedComponent H
  have hle : identityComponentIdeal H ≤ RingHom.ker φ.toAlgHom.toRingHom := by
    rw [identityComponentIdeal_eq_span, Ideal.span_singleton_le_iff_mem, RingHom.mem_ker,
      map_sub, map_one, sub_eq_zero]
    have hidem : IsIdempotentElem (φ (identityIdempotent H)) :=
      (isIdempotentElem_identityIdempotent H).map φ.toAlgHom.toRingHom
    have hmul : φ (identityIdempotent H) * (1 - φ (identityIdempotent H)) = 0 := by
      rw [mul_sub, mul_one, hidem.eq, sub_self]
    rcases IsLocalRing.isUnit_or_isUnit_of_add_one (a := φ (identityIdempotent H))
        (b := 1 - φ (identityIdempotent H)) (by ring) with hu | hu
    · exact sub_eq_zero.mp (hu.mul_right_eq_zero.mp hmul)
    · exfalso
      have h0 : φ (identityIdempotent H) = 0 := hu.mul_left_eq_zero.mp hmul
      have hcomp : Coalgebra.counit (R := R) (φ (identityIdempotent H)) =
          Coalgebra.counit (R := R) (identityIdempotent H) :=
        LinearMap.congr_fun (CoalgHom.counit_comp φ.toCoalgHom) _
      rw [counit_identityIdempotent H, h0, map_zero] at hcomp; exact zero_ne_one hcomp
  let Q := A ⧸ identityComponentIdeal H
  let qφ : Q →ₐ[R] B := Ideal.Quotient.liftₐ (identityComponentIdeal H) φ.toAlgHom hle
  have hqφ_surj : Function.Surjective qφ := fun b ↦ by
    obtain ⟨a, rfl⟩ := hsurj b; exact ⟨Ideal.Quotient.mk _ a, rfl⟩
  let isoObj : (connectedHopfAlg H).obj ≅
      CommHopfAlgCat.quotient A.obj (identityComponentHopfIdeal H) :=
    eqToIso (connectedHopfAlg_obj_eq H)
  let eIdeal : (A ⧸ (identityComponentHopfIdeal H).toIdeal) ≃ₐ[R] Q :=
    Ideal.quotientEquivAlgOfEq R (identityComponentHopfIdeal_toIdeal H)
  let eB : B ≃ₗ[R] Q :=
    ((LinearEquiv.ofBijective
      (FiniteLocallyFreeBicommutativeHopfAlgCat.toBialgHom
        (connectedComponentHopfIso H).hom).toLinearMap
      (ConcreteCategory.bijective_of_isIso (connectedComponentHopfIso H).hom)).trans
      (LinearEquiv.ofBijective isoObj.hom.hom.toLinearMap
        (ConcreteCategory.bijective_of_isIso isoObj.hom))).trans eIdeal.toLinearEquiv
  have : Module.Finite R Q := Module.Finite.of_surjective
    (Ideal.Quotient.mkₐ R (identityComponentIdeal H)).toLinearMap Ideal.Quotient.mk_surjective
  have hinj_end : Function.Injective (eB.toLinearMap.comp qφ.toLinearMap) :=
    OrzechProperty.injective_of_surjective_endomorphism _ (eB.surjective.comp hqφ_surj)
  refine le_antisymm (fun a ha ↦ ?_) hle
  rw [← Ideal.Quotient.eq_zero_iff_mem]
  exact hinj_end (congrArg eB (by
    rw [show qφ.toLinearMap (Ideal.Quotient.mk _ a) = φ a from rfl, map_zero]; exact ha))

/-- The canonical connected-étale short exact sequence `0 → H^0 → H → H^{et} → 0` for any finite
locally free commutative group scheme `H` over a Henselian local ring `R`. -/
theorem connectedEtale_isShortExact (H : FiniteGroupScheme R) :
    IsShortExact (connectedIncl H) (etaleProj H) where
  comp_eq_zero := by
    apply coordHopfMap_injective
    rw [coordHopfMap_comp, coordHopfMap_zeroHom]
    have hker : CommHopfAlgCat.kernelHopfIdeal (coordHopfMap (etaleProj H)).hom =
        identityComponentHopfIdeal H := by
      rw [coordHopfMap_etaleProj]
      exact (CommHopfAlgCat.kernelHopfIdeal_comp_of_surjective (etaleQuotientHopfIso H).hom.hom
        (ConcreteCategory.bijective_of_isIso (etaleQuotientHopfIso H).hom).2
        (etaleHopfIncl H).hom).trans (etaleHopfIncl_spec H).2.2.2
    have hle : (CommHopfAlgCat.kernelHopfIdeal (coordHopfMap (etaleProj H)).hom).toIdeal ≤
        RingHom.ker (FiniteLocallyFreeBicommutativeHopfAlgCat.toBialgHom
          (coordHopfMap (connectedIncl H))).toAlgHom.toRingHom := by
      rw [hker, identityComponentHopfIdeal_toIdeal, ker_coordHopfMap_connectedIncl]
    exact ObjectProperty.hom_ext _
      ((CommHopfAlgCat.comp_eq_unit_comp_counit_iff (coordHopfMap (etaleProj H)).hom
        (coordHopfMap (connectedIncl H)).hom).mpr hle)
  isClosedImmersion_left := isClosedImmersion_connectedIncl H
  flat_right := by
    rw [flat_iff_flat_coordHopfMap, coordHopfMap_etaleProj,
      FiniteLocallyFreeBicommutativeHopfAlgCat.toBialgHom_comp]
    have hbij : Function.Bijective (FiniteLocallyFreeBicommutativeHopfAlgCat.toBialgHom
        (etaleQuotientHopfIso H).hom).toAlgHom.toRingHom :=
      ConcreteCategory.bijective_of_isIso (etaleQuotientHopfIso H).hom
    exact RingHom.Flat.comp (RingHom.Flat.of_bijective hbij) (etaleHopfIncl_spec H).2.1
  surjective_right := by
    rw [surjective_iff_surjective_comap_coordHopfMap, coordHopfMap_etaleProj,
      FiniteLocallyFreeBicommutativeHopfAlgCat.toBialgHom_comp]
    let eR := RingEquiv.ofBijective
      (FiniteLocallyFreeBicommutativeHopfAlgCat.toBialgHom
        (etaleQuotientHopfIso H).hom).toAlgHom.toRingHom
      (ConcreteCategory.bijective_of_isIso (etaleQuotientHopfIso H).hom)
    intro P
    obtain ⟨Q, hQ⟩ := (etaleHopfIncl_spec H).2.2.1 (PrimeSpectrum.comapEquiv eR P)
    refine ⟨Q, ?_⟩
    change PrimeSpectrum.comap eR.toRingHom
      (PrimeSpectrum.comap (FiniteLocallyFreeBicommutativeHopfAlgCat.toBialgHom
        (etaleHopfIncl H)).toAlgHom.toRingHom Q) = P
    rw [hQ]; exact (PrimeSpectrum.comapEquiv eR).symm_apply_apply P
  isKernel := by
    intro W u hu
    have hmono : Mono (connectedIncl H) := mono_connectedIncl H
    have hle : RingHom.ker (FiniteLocallyFreeBicommutativeHopfAlgCat.toBialgHom
        (coordHopfMap (connectedIncl H))).toAlgHom.toRingHom ≤
        RingHom.ker (FiniteLocallyFreeBicommutativeHopfAlgCat.toBialgHom
          (coordHopfMap u)).toAlgHom.toRingHom := by
      rw [ker_coordHopfMap_connectedIncl, ← identityComponentHopfIdeal_toIdeal]
      have hker : CommHopfAlgCat.kernelHopfIdeal (coordHopfMap (etaleProj H)).hom =
          identityComponentHopfIdeal H := by
        rw [coordHopfMap_etaleProj]
        exact (CommHopfAlgCat.kernelHopfIdeal_comp_of_surjective (etaleQuotientHopfIso H).hom.hom
          (ConcreteCategory.bijective_of_isIso (etaleQuotientHopfIso H).hom).2
          (etaleHopfIncl H).hom).trans (etaleHopfIncl_spec H).2.2.2
      rw [← hker]
      have h1 := congrArg coordHopfMap hu
      rw [coordHopfMap_comp, coordHopfMap_zeroHom] at h1
      exact (CommHopfAlgCat.comp_eq_unit_comp_counit_iff (coordHopfMap (etaleProj H)).hom
        (coordHopfMap u).hom).mp (congrArg (fun m ↦ m.hom) h1)
    let φi := FiniteLocallyFreeBicommutativeHopfAlgCat.toBialgHom (coordHopfMap (connectedIncl H))
    let φu := FiniteLocallyFreeBicommutativeHopfAlgCat.toBialgHom (coordHopfMap u)
    have hsurj : Function.Surjective φi.toAlgHom :=
      (isClosedImmersion_iff_surjective_coordHopfMap (connectedIncl H)).mp
        (isClosedImmersion_connectedIncl H)
    let eQ := Ideal.quotientKerAlgEquivOfSurjective (f := φi.toAlgHom) hsurj
    let ψalg : coordinateHopfAlgebra R (connectedComponent H) →ₐ[R] coordinateHopfAlgebra R W :=
      (Ideal.Quotient.liftₐ _ φu.toAlgHom hle).comp eQ.symm.toAlgHom
    have hψi : ∀ a, ψalg (φi a) = φu a := fun a ↦ by
      have h1 : eQ.symm (φi a) = Ideal.Quotient.mk _ a := eQ.injective (by simp [eQ])
      change Ideal.Quotient.liftₐ _ φu.toAlgHom hle (eQ.symm (φi a)) = φu a
      rw [h1]; rfl
    let ψ : coordinateHopfAlgebra R (connectedComponent H) ⟶ coordinateHopfAlgebra R W :=
      ObjectProperty.homMk (_root_.CommHopfAlgCat.ofHom
        { ψalg with
          map_smul' := fun r x ↦ map_smul ψalg r x
          counit_comp := by
            ext x; obtain ⟨a, rfl⟩ := hsurj x
            change Coalgebra.counit (R := R) (ψalg (φi a)) = Coalgebra.counit (R := R) (φi a)
            have h1 : Coalgebra.counit (R := R) (φu a) = Coalgebra.counit (R := R) a :=
              LinearMap.congr_fun (CoalgHom.counit_comp φu.toCoalgHom) a
            have h2 : Coalgebra.counit (R := R) (φi a) = Coalgebra.counit (R := R) a :=
              LinearMap.congr_fun (CoalgHom.counit_comp φi.toCoalgHom) a
            rw [hψi a, h1, h2]
          map_comp_comul := by
            ext x; obtain ⟨a, rfl⟩ := hsurj x
            change TensorProduct.map ψalg.toLinearMap ψalg.toLinearMap
                (Coalgebra.comul (R := R) (φi a)) = Coalgebra.comul (R := R) (ψalg (φi a))
            have h1 : TensorProduct.map φi.toLinearMap φi.toLinearMap (Coalgebra.comul (R := R) a) =
                Coalgebra.comul (R := R) (φi a) :=
              LinearMap.congr_fun (CoalgHom.map_comp_comul φi.toCoalgHom) a
            have h2 : TensorProduct.map φu.toLinearMap φu.toLinearMap (Coalgebra.comul (R := R) a) =
                Coalgebra.comul (R := R) (φu a) :=
              LinearMap.congr_fun (CoalgHom.map_comp_comul φu.toCoalgHom) a
            rw [hψi a, ← h1, ← h2]
            change ((TensorProduct.map ψalg.toLinearMap ψalg.toLinearMap).comp
              (TensorProduct.map φi.toLinearMap φi.toLinearMap)) (Coalgebra.comul (R := R) a) = _
            rw [← TensorProduct.map_comp, show ψalg.toLinearMap.comp φi.toLinearMap =
              φu.toLinearMap from LinearMap.ext hψi] })
    let l : W ⟶ connectedComponent H := ofCoordHopfMap ψ
    have hl : l ≫ connectedIncl H = u := by
      apply coordHopfMap_injective; rw [coordHopfMap_comp, coordHopfMap_ofCoordHopfMap]
      apply FiniteLocallyFreeBicommutativeHopfAlgCat.hom_ext; apply BialgHom.ext; exact hψi
    exact ⟨l, hl, fun l' hl' ↦ (cancel_mono (connectedIncl H)).mp (hl'.trans hl.symm)⟩

/-- Every morphism from a connected finite group scheme (local coordinate ring) to an étale finite
group scheme over a Henselian local ring `R` is the zero morphism. -/
theorem hom_eq_zero_of_connected_to_etale {H₁ H₂ : FiniteGroupScheme R}
    [IsLocalRing (coordinateHopfAlgebra R H₁)]
    (h₂ : Etale H₂.obj.obj.X.hom) (f : H₁ ⟶ H₂) : f = zeroHom H₁ H₂ := by
  let 𝔪 := IsLocalRing.maximalIdeal R; let k := R ⧸ 𝔪; let _ : Field k := Ideal.Quotient.field 𝔪
  let A₁ := coordinateHopfAlgebra R H₁; let A₂ := coordinateHopfAlgebra R H₂
  have het₂ : Algebra.Etale R A₂ := (etale_hom_iff_algebraEtale H₂).mp h₂
  apply coordHopfMap_injective; rw [coordHopfMap_zeroHom]
  apply FiniteLocallyFreeBicommutativeHopfAlgCat.hom_ext; apply BialgHom.coe_toAlgHom_injective
  have : Algebra.IsIntegral R A₁ := Algebra.IsIntegral.of_finite R A₁
  apply (TauCeti.HenselianRing.tensorProduct_map_bijective 𝔪 (A := A₂) (B := A₁)).injective
  have : IsLocalRing (k ⊗[R] A₁) := isLocalRing_tensor_residueField (R := R) (A := A₁)
  have : IsArtinianRing (k ⊗[R] A₁) := IsArtinianRing.of_finite k (k ⊗[R] A₁)
  let ε₁k : k ⊗[R] A₁ →ₐ[k] k :=
    (Algebra.TensorProduct.rid R k k).toAlgHom.comp
      (Algebra.TensorProduct.map (AlgHom.id k k) (Bialgebra.counitAlgHom R A₁))
  have hker_nil : IsNilpotent (RingHom.ker ε₁k.toRingHom) := by
    have hmax : RingHom.ker ε₁k.toRingHom = IsLocalRing.maximalIdeal (k ⊗[R] A₁) :=
      IsLocalRing.eq_maximalIdeal
        (RingHom.ker_isMaximal_of_surjective ε₁k.toRingHom fun c ↦
          ⟨algebraMap k (k ⊗[R] A₁) c, ε₁k.commutes c⟩)
    obtain ⟨N, hN⟩ := IsArtinianRing.isNilpotent_jacobson (k ⊗[R] A₁)
    have hjac : IsLocalRing.maximalIdeal (k ⊗[R] A₁) = Ring.jacobson (k ⊗[R] A₁) := by
      rw [← Ideal.jacobson_bot]
      exact (IsLocalRing.jacobson_eq_maximalIdeal (⊥ : Ideal _) bot_ne_top).symm
    exact ⟨N, by rw [hmax, hjac, hN]⟩
  have : Algebra.FormallyUnramified k (k ⊗[R] A₂) := inferInstance
  refine Algebra.FormallyUnramified.lift_unique' ε₁k hker_nil _ _ ?_
  apply AlgHom.ext; intro x
  refine TensorProduct.inductionOn x (fun c a ↦ by simp [ε₁k, Algebra.smul_def])
    (fun _ _ h₁ h₂ ↦ by simp only [map_add, h₁, h₂])

/-- Functorial induced morphism `H₁^{et} ⟶ H₂^{et}` on étale quotients. -/
noncomputable def etaleMap {H₁ H₂ : FiniteGroupScheme R} (f : H₁ ⟶ H₂) :
    etaleQuotient H₁ ⟶ etaleQuotient H₂ :=
  have : HenselianLocalRing (coordinateHopfAlgebra R (connectedComponent H₁)) :=
    henselianLocalRing_coordinateHopfAlgebra_connectedComponent H₁
  ((connectedEtale_isShortExact H₁).isCokernel (f ≫ etaleProj H₂) <| by
    rw [← Category.assoc]
    exact hom_eq_zero_of_connected_to_etale (etale_etaleQuotient H₂) _).choose

/-- Naturality of the étale quotient projection `etaleProj`. -/
theorem etaleProj_comp_etaleMap {H₁ H₂ : FiniteGroupScheme R} (f : H₁ ⟶ H₂) :
    etaleProj H₁ ≫ etaleMap f = f ≫ etaleProj H₂ := by
  have : HenselianLocalRing (coordinateHopfAlgebra R (connectedComponent H₁)) :=
    henselianLocalRing_coordinateHopfAlgebra_connectedComponent H₁
  exact ((connectedEtale_isShortExact H₁).isCokernel (f ≫ etaleProj H₂) <| by
    rw [← Category.assoc]
    exact hom_eq_zero_of_connected_to_etale (etale_etaleQuotient H₂) _).choose_spec.1

@[simp] theorem etaleMap_id (H : FiniteGroupScheme R) : etaleMap (𝟙 H) = 𝟙 (etaleQuotient H) := by
  have : Epi (etaleProj H) := (connectedEtale_isShortExact H).epi_right
  apply (cancel_epi (etaleProj H)).mp; rw [etaleProj_comp_etaleMap, Category.id_comp,
    Category.comp_id]

theorem etaleMap_comp {H₁ H₂ H₃ : FiniteGroupScheme R} (f : H₁ ⟶ H₂) (g : H₂ ⟶ H₃) :
    etaleMap (f ≫ g) = etaleMap f ≫ etaleMap g := by
  have : Epi (etaleProj H₁) := (connectedEtale_isShortExact H₁).epi_right
  apply (cancel_epi (etaleProj H₁)).mp
  calc etaleProj H₁ ≫ etaleMap (f ≫ g) = (f ≫ g) ≫ etaleProj H₃ := etaleProj_comp_etaleMap _
    _ = f ≫ (etaleProj H₂ ≫ etaleMap g) := by rw [Category.assoc, etaleProj_comp_etaleMap]
    _ = etaleProj H₁ ≫ (etaleMap f ≫ etaleMap g) := by
          rw [← Category.assoc, ← etaleProj_comp_etaleMap, Category.assoc]

@[simp] theorem etaleMap_zeroHom (H₁ H₂ : FiniteGroupScheme R) :
    etaleMap (zeroHom H₁ H₂) = zeroHom (etaleQuotient H₁) (etaleQuotient H₂) := by
  have : Epi (etaleProj H₁) := (connectedEtale_isShortExact H₁).epi_right
  apply (cancel_epi (etaleProj H₁)).mp; rw [etaleProj_comp_etaleMap, zeroHom_comp, comp_zeroHom]

theorem etaleMap_addHom {H₁ H₂ : FiniteGroupScheme R} (f g : H₁ ⟶ H₂) :
    etaleMap (addHom f g) = addHom (etaleMap f) (etaleMap g) := by
  have : Epi (etaleProj H₁) := (connectedEtale_isShortExact H₁).epi_right
  apply (cancel_epi (etaleProj H₁)).mp
  rw [etaleProj_comp_etaleMap, addHom_comp, comp_addHom, etaleProj_comp_etaleMap,
    etaleProj_comp_etaleMap]

theorem etaleMap_nsmulHom {H₁ H₂ : FiniteGroupScheme R} (n : ℕ) (f : H₁ ⟶ H₂) :
    etaleMap (nsmulHom n f) = nsmulHom n (etaleMap f) := by
  have : Epi (etaleProj H₁) := (connectedEtale_isShortExact H₁).epi_right
  apply (cancel_epi (etaleProj H₁)).mp
  rw [etaleProj_comp_etaleMap, nsmulHom_comp, comp_nsmulHom, etaleProj_comp_etaleMap]

theorem etaleMap_mulBy (H : FiniteGroupScheme R) (n : ℕ) :
    etaleMap (mulBy H n) = mulBy (etaleQuotient H) n := by
  rw [show mulBy H n = nsmulHom n (𝟙 H) by rw [nsmulHom_eq_mulBy_comp, Category.comp_id],
    show mulBy (etaleQuotient H) n = nsmulHom n (𝟙 (etaleQuotient H)) by
      rw [nsmulHom_eq_mulBy_comp, Category.comp_id], etaleMap_nsmulHom, etaleMap_id]

theorem etaleMap_eqToHom {H₁ H₂ : FiniteGroupScheme R} (h : H₁ = H₂) :
    etaleMap (eqToHom h) = eqToHom (congrArg etaleQuotient h) := by cases h; simp

/-- The connected-component inclusion `H^0 ↪ H` is an isomorphism if and only if `O(H)` is a local
ring. -/
theorem isIso_connectedIncl_iff_isLocalRing (H : FiniteGroupScheme R) :
    IsIso (connectedIncl H) ↔ IsLocalRing (coordinateHopfAlgebra R H) := by
  constructor
  · intro _
    have : HenselianLocalRing (coordinateHopfAlgebra R (connectedComponent H)) :=
      henselianLocalRing_coordinateHopfAlgebra_connectedComponent H
    have : IsIso (coordHopfMap (connectedIncl H)) := by rw [coordHopfMap_def]; infer_instance
    exact (RingEquiv.ofBijective (FiniteLocallyFreeBicommutativeHopfAlgCat.toBialgHom
      (coordHopfMap (connectedIncl H))).toAlgHom.toRingHom
      (ConcreteCategory.bijective_of_isIso (coordHopfMap (connectedIncl H)))).symm.isLocalRing
  · intro _; exact isIso_connectedIncl_of_isLocalRing H

/-- The étale quotient projection `H ↠ H^{et}` is an isomorphism if and only if `H` is étale over
`Spec R`. -/
theorem isIso_etaleProj_iff_etale (H : FiniteGroupScheme R) :
    IsIso (etaleProj H) ↔ Etale H.obj.obj.X.hom := by
  constructor
  · intro _
    rw [etale_hom_iff_algebraEtale]
    have : Algebra.Etale R (coordinateHopfAlgebra R (etaleQuotient H)) :=
      (etale_hom_iff_algebraEtale (etaleQuotient H)).mp (etale_etaleQuotient H)
    have : IsIso (coordHopfMap (etaleProj H)) := by rw [coordHopfMap_def]; infer_instance
    exact Algebra.Etale.of_equiv (AlgEquiv.ofBijective
      (FiniteLocallyFreeBicommutativeHopfAlgCat.toBialgHom (coordHopfMap (etaleProj H))).toAlgHom
      (ConcreteCategory.bijective_of_isIso (coordHopfMap (etaleProj H))))
  · intro hEt
    have : HenselianLocalRing (coordinateHopfAlgebra R (connectedComponent H)) :=
      henselianLocalRing_coordinateHopfAlgebra_connectedComponent H
    obtain ⟨s, hs, _⟩ := (connectedEtale_isShortExact H).isCokernel (𝟙 H)
      (hom_eq_zero_of_connected_to_etale hEt _)
    have : Epi (etaleProj H) := (connectedEtale_isShortExact H).epi_right
    exact ⟨⟨s, hs, (cancel_epi (etaleProj H)).mp
      (by rw [← Category.assoc, hs, Category.id_comp, Category.comp_id])⟩⟩

end EtaleQuotientAndSES

end PaperLib.BarsottiTate
