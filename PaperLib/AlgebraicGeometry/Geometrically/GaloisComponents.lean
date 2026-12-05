module

public import PaperLib.AlgebraicGeometry.Geometrically.Irreducible
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth

import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.RingTheory.TensorProduct.DirectLimitFG
import TauCeti.Algebra.TensorProduct.Galois
import TauCeti.AlgebraicGeometry.AffineScheme
import TauCeti.AlgebraicGeometry.Geometrically.Irreducible
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Locus
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Regular
import TauCeti.RingTheory.Artinian.Finrank
import TauCeti.RingTheory.Ideal.MinimalPrime.TensorProduct

/-!
# Galois Transitivity on Geometric Components and the Smooth Rational-Point Criterion

Finiteness, degree bounds, generic-point projection, surjectivity, and Galois transitivity on
irreducible components of `X ×_{Spec k} Spec E` over finite Galois extensions `E / k`, together with
the domain geometric-stalk and smooth rational-point criteria for geometric irreducibility and
`[Nontrivial]` positive and singular rational-point counterexample witnesses:

1. **Finite Galois action on irreducible components**
   (`\label{thm:geom-irreducible-galois-components}`(2)):
   over a finite Galois extension `E / k` of an irreducible `k`-scheme `X`, every irreducible
   component `Z` of `X_E` surjects onto `X` with generic point over `genericPoint X`,
   `1 ≤ Nat.card (irreducibleComponents ↥X_E) ≤ Module.finrank k E`, and `E ≃ₐ[k] E` acts
   transitively on `irreducibleComponents ↥X_E` via Galois norms and prime avoidance.
2. **Domain geometric-stalk and smooth rational-point criteria + witnesses**
   (`\label{thm:geom-irreducible-galois-components}`(3)):
   `AlgebraicGeometry.geometricallyIrreducible_of_section_isDomain_stalk`,
   `AlgebraicGeometry.geometricallyIrreducible_of_section_mem_smoothLocus`, the smooth `ℚ`-section
   witness on `Spec ℚ[X]`, and the singular `ℚ`-point counterexample
   `Spec (ℚ[U, V] / (U^2 + V^2)) ⟶ Spec ℚ`.

## Main declarations

* `AlgebraicGeometry.pullback_fst_genericPoint_mem_irreducibleComponents`,
  `AlgebraicGeometry.image_pullback_fst_irreducibleComponent_eq_univ`,
  `AlgebraicGeometry.finite_irreducibleComponents_pullback_galois`,
  `AlgebraicGeometry.instFiniteIrreducibleComponentsPullbackGalois`,
  `AlgebraicGeometry.one_le_natCard_irreducibleComponents_pullback_galois`,
  `AlgebraicGeometry.natCard_irreducibleComponents_pullback_galois_le_finrank`,
  `AlgebraicGeometry.exists_smul_eq_irreducibleComponents_pullback_galois`,
  `AlgebraicGeometry.instIsPretransitiveBaseChangeFieldIrreducibleComponents`
* `AlgebraicGeometry.geometricallyIrreducible_of_section_isDomain_stalk`,
  `AlgebraicGeometry.geometricallyIrreducible_of_section_mem_smoothLocus`,
  `AlgebraicGeometry.rat_polynomial_smooth_section_geometricallyIrreducible`,
  `AlgebraicGeometry.rat_sumOfSquares_integral_section_not_geometricallyIrreducible`
-/

@[expose] public section

open CategoryTheory Limits
open scoped TensorProduct Polynomial

universe u

namespace AlgebraicGeometry

private noncomputable abbrev specAlgMap (R S : Type u) [CommRing R] [CommRing S] [Algebra R S] :
    Spec (.of S) ⟶ Spec (.of R) := Spec.map (CommRingCat.ofHom (algebraMap R S))

private noncomputable def irreducibleComponentsEquivOfHomeomorph {α β : Type*}
    [TopologicalSpace α] [TopologicalSpace β] (h : α ≃ₜ β) :
    irreducibleComponents α ≃ irreducibleComponents β :=
  (irreducibleComponentsEquivOfIsPreirreducibleFiber h h.continuous h.isOpenMap
    (fun _ ↦ (Set.subsingleton_singleton.preimage h.injective).isPreirreducible)
    h.surjective).symm.toEquiv

private noncomputable abbrev affineSectionsAlg {k : Type u} [CommRing k] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of k)) (U : X.Opens) : Algebra k Γ(X, U) :=
  ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appLE ⊤ U le_top).hom.toAlgebra
section AffineChartHelpers
variable {k L : Type u} [CommRing k] [CommRing L] [Algebra k L] {X : Scheme.{u}}
  (f : X ⟶ Spec (.of k)) {U : X.Opens} (hU : IsAffineOpen U)
private noncomputable def affineChartPullbackHom :
    let _ : Algebra k Γ(X, U) := affineSectionsAlg f U
    Spec (.of (Γ(X, U) ⊗[k] L)) ⟶ pullback f (specAlgMap k L) :=
  let _ : Algebra k Γ(X, U) := affineSectionsAlg f U
  have hφ : hU.fromSpec ≫ f = Spec.map (CommRingCat.ofHom (algebraMap k Γ(X, U))) := by
    rw [hU.fromSpec_comp_eq_SpecMap, RingHom.algebraMap_toAlgebra, CommRingCat.ofHom_hom]
  ((pullbackSpecIso k Γ(X, U) L).symm ≪≫ pullback.congrHom hφ.symm rfl ≪≫
    (pullbackRightPullbackFstIso f (specAlgMap k L) hU.fromSpec).symm).hom ≫
    pullback.snd hU.fromSpec (pullback.fst f (specAlgMap k L))

private instance instIsOpenImmersionAffineChartPullbackHom :
    let _ : Algebra k Γ(X, U) := affineSectionsAlg f U
    IsOpenImmersion (affineChartPullbackHom (L := L) f hU) := by
  let _ : Algebra k Γ(X, U) := affineSectionsAlg f U
  have : IsOpenImmersion hU.fromSpec := hU.isOpenImmersion_fromSpec
  dsimp only [affineChartPullbackHom]; infer_instance

private theorem affineChartPullbackHom_fst :
    let _ : Algebra k Γ(X, U) := affineSectionsAlg f U
    affineChartPullbackHom (L := L) f hU ≫ pullback.fst f (specAlgMap k L) =
      specAlgMap Γ(X, U) (Γ(X, U) ⊗[k] L) ≫ hU.fromSpec := by
  let _ : Algebra k Γ(X, U) := affineSectionsAlg f U; let s := specAlgMap k L
  have h1 : (pullbackRightPullbackFstIso f s hU.fromSpec).inv ≫
      pullback.snd hU.fromSpec (pullback.fst f s) ≫ pullback.fst f s =
      pullback.fst (hU.fromSpec ≫ f) s ≫ hU.fromSpec := by
    rw [← pullback.condition, pullbackRightPullbackFstIso_inv_fst_assoc]
  simp only [affineChartPullbackHom, Iso.trans_hom, Iso.symm_hom, Category.assoc]
  rw [h1, pullback.congrHom_hom, pullback.lift_fst_assoc, Category.comp_id,
    pullbackSpecIso_inv_fst'_assoc]

private theorem affineChartPullbackHom_snd :
    let _ : Algebra k Γ(X, U) := affineSectionsAlg f U
    affineChartPullbackHom (L := L) f hU ≫ pullback.snd f (specAlgMap k L) =
      Spec.map (CommRingCat.ofHom Algebra.TensorProduct.includeRight.toRingHom) := by
  let _ : Algebra k Γ(X, U) := affineSectionsAlg f U; let s := specAlgMap k L
  have h1 : (pullbackRightPullbackFstIso f s hU.fromSpec).inv ≫
      pullback.snd hU.fromSpec (pullback.fst f s) ≫ pullback.snd f s =
      pullback.snd (hU.fromSpec ≫ f) s := by simp
  simp only [affineChartPullbackHom, Iso.trans_hom, Iso.symm_hom, Category.assoc]
  rw [h1, pullback.congrHom_hom, pullback.lift_snd, Category.comp_id]
  exact pullbackSpecIso_inv_snd k Γ(X, U) L

private theorem range_affineChartPullbackHom :
    let _ : Algebra k Γ(X, U) := affineSectionsAlg f U
    Set.range (affineChartPullbackHom (L := L) f hU) =
      pullback.fst f (specAlgMap k L) ⁻¹' (U : Set X) := by
  let _ : Algebra k Γ(X, U) := affineSectionsAlg f U
  have : IsOpenImmersion hU.fromSpec := hU.isOpenImmersion_fromSpec
  have hφ : hU.fromSpec ≫ f = Spec.map (CommRingCat.ofHom (algebraMap k Γ(X, U))) := by
    rw [hU.fromSpec_comp_eq_SpecMap, RingHom.algebraMap_toAlgebra, CommRingCat.ofHom_hom]
  let eIso := (pullbackSpecIso k Γ(X, U) L).symm ≪≫ pullback.congrHom hφ.symm rfl ≪≫
    (pullbackRightPullbackFstIso f (specAlgMap k L) hU.fromSpec).symm
  change Set.range (eIso.hom ≫ pullback.snd hU.fromSpec (pullback.fst f (specAlgMap k L))) = _
  have hsurj : Set.range ⇑eIso.hom = Set.univ :=
    Set.range_eq_univ.mpr eIso.hom.homeomorph.surjective
  rw [Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp, hsurj, Set.image_univ,
    Scheme.Pullback.range_snd, hU.range_fromSpec]
end AffineChartHelpers
section FiniteGaloisComponents
private theorem affineChartPullbackHom_equivariant {k L : Type u} [Field k] [Field L] [Algebra k L]
    {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) {U : X.Opens} (hU : IsAffineOpen U) (σ : L ≃ₐ[k] L) :
    let _ : Algebra k Γ(X, U) := affineSectionsAlg f U
    Spec.map (CommRingCat.ofHom
      (Algebra.TensorProduct.congr (AlgEquiv.refl : Γ(X, U) ≃ₐ[k] Γ(X, U)) σ.symm).toRingHom) ≫
      affineChartPullbackHom (L := L) f hU =
      affineChartPullbackHom (L := L) f hU ≫ (baseChangeFieldAut f σ).hom := by
  let _ : Algebra k Γ(X, U) := affineSectionsAlg f U; apply pullback.hom_ext
  · rw [Category.assoc, Category.assoc, baseChangeFieldAut_hom_fst, affineChartPullbackHom_fst,
      ← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]; congr 2; ext a; simp
  · rw [Category.assoc, Category.assoc, baseChangeFieldAut_hom_snd,
      ← Category.assoc (affineChartPullbackHom (L := L) f hU),
      affineChartPullbackHom_snd (L := L) f hU, ← Spec.map_comp, ← Spec.map_comp,
      ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp]; rfl

private theorem closure_image_mem_irreducibleComponents_of_isOpenEmbedding {α β : Type*}
    [TopologicalSpace α] [TopologicalSpace β] {g : α → β} (hg : Topology.IsOpenEmbedding g)
    {c : Set α} (hc : c ∈ irreducibleComponents α) :
    closure (g '' c) ∈ irreducibleComponents β := by
  obtain ⟨C, hC, hsub⟩ := exists_mem_irreducibleComponents_subset_of_isIrreducible
    (closure (g '' c)) (isIrreducible_iff_closure.mpr (hc.1.image g hg.continuous.continuousOn))
  obtain ⟨x, hx⟩ := hc.1.nonempty
  have hgxC : g x ∈ C := hsub (subset_closure (Set.mem_image_of_mem g hx))
  have h_pre := preimage_mem_irreducibleComponents hC hg ⟨g x, hgxC, ⟨x, rfl⟩⟩
  have h_sub : c ⊆ g ⁻¹' C := fun y hy ↦ hsub (subset_closure (Set.mem_image_of_mem g hy))
  have hC_eq : C = closure (g '' c) := by
    rw [h_sub.antisymm (hc.2 h_pre.1 h_sub)]
    exact (closure_image_preimage_of_isPreirreducible g hg.isOpenMap C ⟨x, hgxC⟩
      hC.1.2 (isClosed_of_mem_irreducibleComponents C hC)).symm
  rwa [← hC_eq]

private theorem minimalPrimes_finite_and_card_le_finrank_of_isDomain
    {k E D : Type*} [Field k] [Field E] [Algebra k E] [Module.Finite k E]
    [CommRing D] [IsDomain D] [Algebra k D] : (minimalPrimes (E ⊗[k] D)).Finite ∧
      Nat.card (minimalPrimes (E ⊗[k] D)) ≤ Module.finrank k E := by
  classical
  let K := FractionRing D
  let φ : D ⊗[k] E →ₐ[k] K ⊗[k] E :=
    Algebra.TensorProduct.map (IsScalarTower.toAlgHom k D K) (AlgHom.id k E)
  let _ : Algebra (D ⊗[k] E) (K ⊗[k] E) := φ.toRingHom.toAlgebra
  have : IsScalarTower D (D ⊗[k] E) (K ⊗[k] E) :=
    .of_algebraMap_eq fun a ↦ by simp [RingHom.algebraMap_toAlgebra, φ]
  have : IsLocalization (Algebra.algebraMapSubmonoid (D ⊗[k] E) (nonZeroDivisors D)) (K ⊗[k] E) :=
    IsLocalization.tensorProduct_tensorProduct k E (nonZeroDivisors D) K
      (by ext; simp [RingHom.algebraMap_toAlgebra, φ])
  let eComm : E ⊗[k] D ≃+* D ⊗[k] E := (Algebra.TensorProduct.comm k E D).toRingEquiv
  have hdisj : ∀ P : minimalPrimes (E ⊗[k] D),
      Disjoint (Algebra.algebraMapSubmonoid (D ⊗[k] E) (nonZeroDivisors D) : Set (D ⊗[k] E))
        (P.1.map eComm.toRingHom : Set (D ⊗[k] E)) := fun P ↦ by
    have hPmin := Ideal.comap_includeRight_mem_minimalPrimes P.1 P.2
    rw [IsDomain.minimalPrimes_eq_singleton_bot, Set.mem_singleton_iff] at hPmin
    refine Set.disjoint_left.mpr fun _ ⟨s, hs, hzs⟩ hzP ↦ ?_
    obtain ⟨w, hwP, hweq⟩ :=
      (Ideal.mem_map_iff_of_surjective eComm.toRingHom eComm.surjective).mp hzP
    change eComm ((1 : E) ⊗ₜ[k] s) = _ at hzs
    have hmem : (1 : E) ⊗ₜ[k] s ∈ P.1 := eComm.injective (hweq.trans hzs.symm) ▸ hwP
    exact nonZeroDivisors.ne_zero hs (Ideal.mem_bot.mp (hPmin ▸ hmem))
  let injToSpec : minimalPrimes (E ⊗[k] D) → PrimeSpectrum (K ⊗[k] E) := fun P ↦
    have : P.1.IsPrime := P.2.1.1
    ((IsLocalization.primeSpectrumOrderIso
      (Algebra.algebraMapSubmonoid (D ⊗[k] E) (nonZeroDivisors D)) (K ⊗[k] E)).symm
      ⟨⟨P.1.map eComm.toRingHom, Ideal.map_isPrime_of_equiv eComm⟩, hdisj P⟩)
  have hinj : Function.Injective injToSpec := fun P₁ P₂ h ↦ Subtype.ext <| by
    have h1 := congrArg (fun x ↦ ((IsLocalization.primeSpectrumOrderIso
      (Algebra.algebraMapSubmonoid (D ⊗[k] E) (nonZeroDivisors D)) (K ⊗[k] E)) x).1.asIdeal) h
    simp only [injToSpec, OrderIso.apply_symm_apply] at h1
    have h2 := congrArg (Ideal.comap eComm.toRingHom) h1
    rwa [Ideal.comap_map_of_bijective eComm.toRingHom eComm.bijective,
      Ideal.comap_map_of_bijective eComm.toRingHom eComm.bijective] at h2
  have : IsArtinianRing (K ⊗[k] E) := IsArtinianRing.of_finite K (K ⊗[k] E)
  have : Finite (minimalPrimes (E ⊗[k] D)) := Finite.of_injective injToSpec hinj
  have hSpecCard : Nat.card (PrimeSpectrum (K ⊗[k] E)) ≤ Module.finrank k E := by
    let _ := Fintype.ofFinite (PrimeSpectrum (K ⊗[k] E))
    have hsum := TauCeti.Module.finrank_eq_finsum_finrank_localization_tensorProduct K
      (A := K ⊗[k] E) (K ⊗[k] E)
    rw [finsum_eq_sum_of_fintype, Module.finrank_baseChange] at hsum
    have hle : ∑ _q : PrimeSpectrum (K ⊗[k] E), 1 ≤ ∑ q : PrimeSpectrum (K ⊗[k] E),
        Module.finrank K (Localization.AtPrime q.asIdeal ⊗[K ⊗[k] E] (K ⊗[k] E)) := by
      refine Finset.sum_le_sum fun q _ ↦ ?_
      rw [((TensorProduct.AlgebraTensorModule.rid (K ⊗[k] E)
        (Localization.AtPrime q.asIdeal) (Localization.AtPrime q.asIdeal)).restrictScalars K)
        |>.finrank_eq]
      have : Module.Finite K (Localization.AtPrime q.asIdeal) :=
        .of_surjective (IsScalarTower.toAlgHom K (K ⊗[k] E)
          (Localization.AtPrime q.asIdeal)).toLinearMap
          (IsArtinianRing.localization_surjective q.asIdeal.primeCompl _)
      exact Nat.succ_le_of_lt (Module.finrank_pos (R := K) (M := Localization.AtPrime q.asIdeal))
    simpa [Nat.card_eq_fintype_card] using hle.trans_eq hsum.symm
  exact ⟨Set.toFinite _, (Nat.card_le_card_of_injective injToSpec hinj).trans hSpecCard⟩

private theorem irreducibleComponents_tensorProduct_finite_and_card_le
    {k E A : Type*} [Field k] [Field E] [Algebra k E] [Module.Finite k E]
    [CommRing A] [Algebra k A] [IrreducibleSpace (PrimeSpectrum A)] :
    Finite (irreducibleComponents (PrimeSpectrum (A ⊗[k] E))) ∧
      Nat.card (irreducibleComponents (PrimeSpectrum (A ⊗[k] E))) ≤ Module.finrank k E := by
  have := PrimeSpectrum.irreducibleSpace_iff_isPrime_nilradical.mp ‹IrreducibleSpace _›
  let qE := Algebra.TensorProduct.map (AlgHom.id k E) (Ideal.Quotient.mkₐ k (nilradical A))
  have hqE_surj : Function.Surjective qE.toRingHom :=
    TensorProduct.map_surjective Function.surjective_id Ideal.Quotient.mk_surjective
  let eH := ((PrimeSpectrum.isHomeomorph_comap qE.toRingHom
    (fun x ↦ ⟨1, Nat.one_pos, by simpa using hqE_surj x⟩)
    (Algebra.TensorProduct.ker_lTensor_quotientMk_le_nilradical (R := k) le_rfl)).homeomorph).trans
      (PrimeSpectrum.homeomorphOfRingEquiv (Algebra.TensorProduct.comm k E A).toRingEquiv)
  let eComp := (irreducibleComponentsEquivOfHomeomorph eH).symm.trans (OrderDual.toDual.trans
    (minimalPrimes.equivIrreducibleComponents (E ⊗[k] (A ⧸ nilradical A))).symm.toEquiv)
  obtain ⟨hfin, hle⟩ := minimalPrimes_finite_and_card_le_finrank_of_isDomain
    (k := k) (E := E) (D := A ⧸ nilradical A)
  have : Finite (minimalPrimes (E ⊗[k] (A ⧸ nilradical A))) := hfin.to_subtype
  exact ⟨Finite.of_equiv _ eComp.symm, (Nat.card_congr eComp).trans_le hle⟩

private theorem comap_ringEquiv_mem_minimalPrimes {S T : Type*} [CommRing S] [CommRing T]
    (e : S ≃+* T) {P : Ideal T} (hP : P ∈ minimalPrimes T) :
    P.comap e.toRingHom ∈ minimalPrimes S := by
  have : P.IsPrime := hP.1.1
  refine ⟨⟨Ideal.IsPrime.comap e.toRingHom, bot_le⟩, fun R hR hle ↦ ?_⟩
  have hPle := hP.2 ⟨Ideal.IsPrime.comap (hK := hR.1) e.symm.toRingHom, bot_le⟩ fun x hx ↦ by
    have hx' : e (e.symm x) ∈ P := hle hx; rwa [e.apply_symm_apply] at hx'
  intro x hx; have hx' : e.symm (e x) ∈ R := hPle hx; rwa [e.symm_apply_apply] at hx'

private noncomputable abbrev tensorLeftAut {k E A : Type*} [CommRing k] [CommRing E] [CommRing A]
    [Algebra k E] [Algebra k A] (σ : E ≃ₐ[k] E) : E ⊗[k] A ≃ₐ[k] E ⊗[k] A :=
  Algebra.TensorProduct.congr σ AlgEquiv.refl

private theorem tensorLeftAut_one_apply {k E A : Type*} [CommRing k] [CommRing E] [CommRing A]
    [Algebra k E] [Algebra k A] (x : E ⊗[k] A) : tensorLeftAut (1 : E ≃ₐ[k] E) x = x := by
  induction x using TensorProduct.inductionOn with
  | tmul e a => simp [tensorLeftAut]
  | add x y hx hy => simp [map_add, hx, hy]

private theorem tensorLeftAut_mul_apply {k E A : Type*} [CommRing k] [CommRing E] [CommRing A]
    [Algebra k E] [Algebra k A] (σ τ : E ≃ₐ[k] E) (x : E ⊗[k] A) :
    tensorLeftAut σ (tensorLeftAut τ x) = tensorLeftAut (σ * τ) x := by
  induction x using TensorProduct.inductionOn with
  | tmul e a => simp [tensorLeftAut]
  | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]

private theorem galois_transitive_minimalPrimes
    {k E A : Type*} [Field k] [Field E] [Algebra k E] [Module.Finite k E] [IsGalois k E]
    [CommRing A] [Algebra k A] [IrreducibleSpace (PrimeSpectrum A)]
    {P Q : Ideal (E ⊗[k] A)} (hP : P ∈ minimalPrimes (E ⊗[k] A))
    (hQ : Q ∈ minimalPrimes (E ⊗[k] A)) :
    ∃ σ : E ≃ₐ[k] E, P = Q.comap (tensorLeftAut σ).toRingHom := by
  classical
  have hnil := PrimeSpectrum.irreducibleSpace_iff_isPrime_nilradical.mp ‹IrreducibleSpace _›
  let _ : Fintype (E ≃ₐ[k] E) := Fintype.ofFinite (E ≃ₐ[k] E)
  have hsub : (P : Set (E ⊗[k] A)) ⊆
      ⋃ σ ∈ (Set.univ : Set (E ≃ₐ[k] E)), (Q.comap (tensorLeftAut σ).toRingHom : Set _) := by
    intro z hz; let N : E ⊗[k] A := ∏ σ : E ≃ₐ[k] E, tensorLeftAut σ z
    have hNP : N ∈ P := by
      change (∏ σ : E ≃ₐ[k] E, tensorLeftAut σ z) ∈ P
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (1 : E ≃ₐ[k] E)),
        tensorLeftAut_one_apply]
      exact P.mul_mem_right _ hz
    have hNfix : ∀ τ : E ≃ₐ[k] E, TensorProduct.map τ.toLinearMap LinearMap.id N = N := fun τ ↦ by
      change tensorLeftAut τ (∏ σ : E ≃ₐ[k] E, tensorLeftAut σ z) = _
      rw [map_prod]; exact Fintype.prod_equiv (Equiv.mulLeft τ) _ _ fun σ ↦
        tensorLeftAut_mul_apply τ σ z
    obtain ⟨a, ha⟩ :=
      (TauCeti.GaloisDescent.tensorProduct_forall_map_eq_self_iff_exists_one_tmul_eq N).mp hNfix
    have hPmin := Ideal.comap_includeRight_mem_minimalPrimes P hP
    have : (P.comap Algebra.TensorProduct.includeRight).IsPrime := hPmin.1.1
    have hminEq : P.comap Algebra.TensorProduct.includeRight = nilradical A :=
      le_antisymm (hPmin.2 ⟨hnil, bot_le⟩ (nilradical_le_prime _)) (nilradical_le_prime _)
    have haNil : a ∈ nilradical A := by
      rw [← hminEq, Ideal.mem_comap]; change (1 : E) ⊗ₜ[k] a ∈ P; rwa [ha]
    obtain ⟨n, hn⟩ := mem_nilradical.mp haNil
    have hNNil : N ∈ nilradical (E ⊗[k] A) := by
      rw [← ha]; exact mem_nilradical.mpr ⟨n, by
        change (Algebra.TensorProduct.includeRight (R := k) (A := E) (B := A) a) ^ n = 0
        rw [← map_pow, hn, map_zero]⟩
    have : Q.IsPrime := hQ.1.1
    obtain ⟨σ, -, hσQ⟩ := Ideal.IsPrime.prod_mem_iff.mp (nilradical_le_prime Q hNNil)
    exact Set.mem_biUnion (Set.mem_univ σ) hσQ
  obtain ⟨σ, -, hPσ⟩ := (Ideal.subset_union_prime_finite (Set.toFinite Set.univ)
    (f := fun σ : E ≃ₐ[k] E ↦ Q.comap (tensorLeftAut σ).toRingHom) (1 : E ≃ₐ[k] E) (1 : E ≃ₐ[k] E)
    fun σ _ _ _ ↦ Ideal.IsPrime.comap (hK := hQ.1.1) (tensorLeftAut σ).toRingHom).mp hsub
  exact ⟨σ, le_antisymm hPσ
    ((comap_ringEquiv_mem_minimalPrimes (tensorLeftAut σ).toRingEquiv hQ).2 hP.1 hPσ)⟩

private theorem exists_nonempty_isAffineOpen_irred (X : Scheme.{u}) [IrreducibleSpace X] :
    ∃ U : X.Opens, IsAffineOpen U ∧ (U : Set X).Nonempty ∧
      Nonempty ↥(Spec Γ(X, U)) ∧ IrreducibleSpace (PrimeSpectrum Γ(X, U)) := by
  obtain ⟨x⟩ : Nonempty X := IrreducibleSpace.toNonempty
  obtain ⟨_, ⟨U, hU₀, rfl⟩, hxU, -⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
  have hU : IsAffineOpen U := hU₀; have : IsOpenImmersion hU.fromSpec := hU.isOpenImmersion_fromSpec
  have hx' : x ∈ Set.range hU.fromSpec := hU.range_fromSpec.symm ▸ hxU
  have : Nonempty ↥(Spec Γ(X, U)) := ⟨hx'.choose⟩
  exact ⟨U, hU, ⟨x, hxU⟩, ‹_›, hU.fromSpec.isOpenEmbedding.irreducibleSpace⟩
variable {k E : Type u} [Field k] [Field E] [Algebra k E] [Module.Finite k E] [IsGalois k E]
  {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) [IrreducibleSpace X]
/-- Over finite Galois `E / k`, each `Z ∈ Irr(X_E)` has generic point over `genericPoint X`. -/
theorem pullback_fst_genericPoint_mem_irreducibleComponents
    (Z : irreducibleComponents ↥(pullback f (Spec.map (CommRingCat.ofHom (algebraMap k E))))) :
    pullback.fst f (Spec.map (CommRingCat.ofHom (algebraMap k E))) Z.2.1.genericPoint =
      genericPoint X := by
  let sE := specAlgMap k E; let π := pullback.fst f sE; let ηZ := Z.2.1.genericPoint
  have hZclosed := isClosed_of_mem_irreducibleComponents Z.1 Z.2
  have hηZ_mem : ηZ ∈ Z.1 := (Z.2.1.isGenericPoint_genericPoint hZclosed).mem
  obtain ⟨_, ⟨V, hV₀, rfl⟩, hηV, -⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (π ηZ)) isOpen_univ
  have hV : IsAffineOpen V := hV₀; have : IsOpenImmersion hV.fromSpec := hV.isOpenImmersion_fromSpec
  let B : Type u := Γ(X, V); let _ : Algebra k B := affineSectionsAlg f V
  let ι := affineChartPullbackHom (L := E) f hV
  obtain ⟨P, hP⟩ : ηZ ∈ Set.range ι := by rw [range_affineChartPullbackHom]; exact hηV
  have hPreComp := preimage_mem_irreducibleComponents Z.2 ι.isOpenEmbedding ⟨ηZ, hηZ_mem, ⟨P, hP⟩⟩
  have hPcl : closure ({P} : Set ↥(Spec (.of (B ⊗[k] E)))) = ι ⁻¹' Z.1 := by
    rw [ι.isOpenEmbedding.isEmbedding.closure_eq_preimage_closure_image {P}, Set.image_singleton,
      hP, Z.2.1.closure_genericPoint hZclosed]
  let Pspec : PrimeSpectrum (B ⊗[k] E) := P
  have hZL_comp : PrimeSpectrum.zeroLocus (Pspec.asIdeal : Set (B ⊗[k] E)) ∈
      irreducibleComponents (PrimeSpectrum (B ⊗[k] E)) := by
    rw [← PrimeSpectrum.closure_singleton]; exact hPcl ▸ hPreComp
  rw [← PrimeSpectrum.zeroLocus_minimalPrimes] at hZL_comp; obtain ⟨P₀, hP₀min, hP₀eq⟩ := hZL_comp
  have : P₀.IsPrime := hP₀min.1.1
  have hPIdeal : Pspec.asIdeal = P₀ := by
    rw [← Pspec.isPrime.isRadical.radical, ← (Ideal.IsPrime.isRadical ‹P₀.IsPrime›).radical]
    exact PrimeSpectrum.zeroLocus_eq_iff.mp hP₀eq.symm
  have hP'min := comap_ringEquiv_mem_minimalPrimes (Algebra.TensorProduct.comm k E B).toRingEquiv
    (hPIdeal ▸ hP₀min)
  have hqMin : (PrimeSpectrum.comap (algebraMap B (B ⊗[k] E)) Pspec).asIdeal ∈ minimalPrimes B := by
    have hEq : (PrimeSpectrum.comap (algebraMap B (B ⊗[k] E)) Pspec).asIdeal =
        (Pspec.asIdeal.comap (Algebra.TensorProduct.comm k E B).toRingHom).comap
          Algebra.TensorProduct.includeRight := by ext b; simp
    rw [hEq]; exact Ideal.comap_includeRight_mem_minimalPrimes _ hP'min
  let qSpec : ↥(Spec (.of B)) := PrimeSpectrum.comap (algebraMap B (B ⊗[k] E)) Pspec
  have : Nonempty ↥(Spec (.of B)) := ⟨qSpec⟩
  have hSpecBIrr : IrreducibleSpace ↥(Spec (.of B)) := hV.fromSpec.isOpenEmbedding.irreducibleSpace
  have hnilB := PrimeSpectrum.irreducibleSpace_iff_isPrime_nilradical.mp hSpecBIrr
  have hqEqNil : (PrimeSpectrum.comap (algebraMap B (B ⊗[k] E)) Pspec).asIdeal = nilradical B :=
    le_antisymm (hqMin.2 ⟨hnilB, bot_le⟩ (nilradical_le_prime _)) (nilradical_le_prime _)
  have hqGen : qSpec = genericPoint ↥(Spec (.of B)) := by
    refine IsGenericPoint.eq ?_ (genericPoint_spec ↥(Spec (.of B)))
    change closure ({PrimeSpectrum.comap (algebraMap B (B ⊗[k] E)) Pspec} : Set (PrimeSpectrum B)) =
      Set.univ
    rw [PrimeSpectrum.closure_singleton, hqEqNil, PrimeSpectrum.zeroLocus_nilradical]
  have hGenV : hV.fromSpec (genericPoint ↥(Spec (.of B))) = genericPoint X := by
    refine IsGenericPoint.eq ?_ (genericPoint_spec X)
    change closure ({hV.fromSpec (genericPoint ↥(Spec (.of B)))} : Set X) = Set.univ
    rw [← Set.image_singleton, ← closure_image_closure hV.fromSpec.continuous,
      (genericPoint_spec ↥(Spec (.of B))).def, Set.image_univ, hV.range_fromSpec]
    exact (V.isOpen.dense ⟨π ηZ, hηV⟩).closure_eq
  calc π ηZ = (ι ≫ π) P := by rw [← hP, Scheme.Hom.comp_apply]
    _ = hV.fromSpec qSpec := by rw [affineChartPullbackHom_fst, Scheme.Hom.comp_apply]; rfl
    _ = genericPoint X := by rw [hqGen, hGenV]

/-- Over finite Galois `E / k`, each `Z ∈ Irr(X_E)` surjects onto `X` under `pullback.fst`. -/
theorem image_pullback_fst_irreducibleComponent_eq_univ
    (Z : irreducibleComponents ↥(pullback f (Spec.map (CommRingCat.ofHom (algebraMap k E))))) :
    pullback.fst f (Spec.map (CommRingCat.ofHom (algebraMap k E))) '' Z.1 = Set.univ := by
  let sE := specAlgMap k E; let π := pullback.fst f sE
  have : IsIntegralHom sE :=
    IsIntegralHom.SpecMap_iff.mpr (Algebra.isIntegral_def.mp (Algebra.IsIntegral.of_finite k E))
  have : UniversallyClosed π :=
    MorphismProperty.of_isPullback (IsPullback.of_hasPullback f sE).flip inferInstance
  have hClosed := π.isClosedMap Z.1 (isClosed_of_mem_irreducibleComponents Z.1 Z.2)
  have hηZ_mem :=
    (Z.2.1.isGenericPoint_genericPoint (isClosed_of_mem_irreducibleComponents Z.1 Z.2)).mem
  have hηX : genericPoint X ∈ π '' Z.1 :=
    pullback_fst_genericPoint_mem_irreducibleComponents f Z ▸ ⟨Z.2.1.genericPoint, hηZ_mem, rfl⟩
  exact Set.eq_univ_iff_forall.mpr fun _ ↦
    hClosed.closure_subset_iff.mpr (Set.singleton_subset_iff.mpr hηX)
      (by rw [(genericPoint_spec X).def]; trivial)

private noncomputable def irreducibleComponentsEquivAffineChart
    {U : X.Opens} (hU : IsAffineOpen U) (hne : (U : Set X).Nonempty) :
    let _ : Algebra k Γ(X, U) := affineSectionsAlg f U
    irreducibleComponents ↥(pullback f (specAlgMap k E)) ≃
      irreducibleComponents (PrimeSpectrum (Γ(X, U) ⊗[k] E)) := by
  let _ : Algebra k Γ(X, U) := affineSectionsAlg f U; let ι := affineChartPullbackHom (L := E) f hU
  have hηU : genericPoint X ∈ U :=
    let ⟨u, hu⟩ := hne; (genericPoint_specializes u).mem_open U.isOpen hu
  have hPre : ∀ Z : irreducibleComponents ↥(pullback f (specAlgMap k E)),
      (ι ⁻¹' Z.1).Nonempty := fun Z ↦ by
    obtain ⟨p, hp⟩ : Z.2.1.genericPoint ∈ Set.range ι := by
      rw [range_affineChartPullbackHom, Set.mem_preimage,
        pullback_fst_genericPoint_mem_irreducibleComponents f Z]; exact hηU
    exact ⟨p, Set.mem_preimage.mpr (hp ▸
      (Z.2.1.isGenericPoint_genericPoint (isClosed_of_mem_irreducibleComponents Z.1 Z.2)).mem)⟩
  refine Equiv.mk (fun Z ↦ ⟨ι ⁻¹' Z.1, preimage_mem_irreducibleComponents Z.2 ι.isOpenEmbedding
      (let ⟨p, hp⟩ := hPre Z; ⟨ι p, hp, ⟨p, rfl⟩⟩)⟩)
    (fun W ↦ ⟨closure (ι '' W.1),
      closure_image_mem_irreducibleComponents_of_isOpenEmbedding ι.isOpenEmbedding W.2⟩)
    (fun Z ↦ Subtype.ext <|
      closure_image_preimage_of_isPreirreducible ι ι.isOpenEmbedding.isOpenMap Z.1 (hPre Z)
        Z.2.1.2 (isClosed_of_mem_irreducibleComponents Z.1 Z.2))
    (fun W ↦ Subtype.ext <|
      ι.isOpenEmbedding.isOpenMap.preimage_closure_image ι.isOpenEmbedding.injective
        ι.continuous W.1 (isClosed_of_mem_irreducibleComponents W.1 W.2))

/-- Over finite Galois `E / k`, `irreducibleComponents ↥(X ×_{Spec k} Spec E)` is finite. -/
theorem finite_irreducibleComponents_pullback_galois : (irreducibleComponents
      ↥(pullback f (Spec.map (CommRingCat.ofHom (algebraMap k E))))).Finite := by
  obtain ⟨U, hU, hne, _, _⟩ := exists_nonempty_isAffineOpen_irred X
  let _ : Algebra k Γ(X, U) := affineSectionsAlg f U
  obtain ⟨_, -⟩ := irreducibleComponents_tensorProduct_finite_and_card_le
    (k := k) (E := E) (A := Γ(X, U))
  have : Finite (irreducibleComponents ↥(pullback f (specAlgMap k E))) :=
    Finite.of_equiv _ (irreducibleComponentsEquivAffineChart (E := E) f hU hne).symm
  exact Set.toFinite _

variable {f} in
/-- Instance form of `finite_irreducibleComponents_pullback_galois`. -/
instance instFiniteIrreducibleComponentsPullbackGalois : Finite (irreducibleComponents
      ↥(pullback f (Spec.map (CommRingCat.ofHom (algebraMap k E))))) :=
  (finite_irreducibleComponents_pullback_galois f).to_subtype

/-- `1 ≤ Nat.card (irreducibleComponents ↥X_E)` over a finite Galois extension `E / k`. -/
theorem one_le_natCard_irreducibleComponents_pullback_galois : 1 ≤ Nat.card
      (irreducibleComponents ↥(pullback f (Spec.map (CommRingCat.ofHom (algebraMap k E))))) := by
  obtain ⟨z, -⟩ := (pullback.fst f (specAlgMap k E)).surjective IrreducibleSpace.toNonempty.some
  obtain ⟨Z, hZ, -⟩ := exists_mem_irreducibleComponents_subset_of_isIrreducible {z}
    isIrreducible_singleton
  have : Nonempty (irreducibleComponents ↥(pullback f (specAlgMap k E))) := ⟨⟨Z, hZ⟩⟩
  exact Nat.card_pos

/-- `Nat.card (irreducibleComponents ↥X_E) ≤ Module.finrank k E` over a finite Galois `E / k`. -/
theorem natCard_irreducibleComponents_pullback_galois_le_finrank : Nat.card
      (irreducibleComponents ↥(pullback f (Spec.map (CommRingCat.ofHom (algebraMap k E))))) ≤
      Module.finrank k E := by
  obtain ⟨U, hU, hne, _, _⟩ := exists_nonempty_isAffineOpen_irred X
  let _ : Algebra k Γ(X, U) := affineSectionsAlg f U
  obtain ⟨_, hle⟩ := irreducibleComponents_tensorProduct_finite_and_card_le
    (k := k) (E := E) (A := Γ(X, U))
  exact (Nat.card_congr (irreducibleComponentsEquivAffineChart (E := E) f hU hne)).trans_le hle

/-- **Galois transitivity**: `E ≃ₐ[k] E` acts transitively on `irreducibleComponents ↥X_E`. -/
theorem exists_smul_eq_irreducibleComponents_pullback_galois
    (Z₁ Z₂ : irreducibleComponents ↥(pullback f (Spec.map (CommRingCat.ofHom (algebraMap k E))))) :
    ∃ σ : E ≃ₐ[k] E, σ • Z₁ = Z₂ := by
  obtain ⟨U, hU, hne, _, _⟩ := exists_nonempty_isAffineOpen_irred X
  let A : Type u := Γ(X, U); let _ : Algebra k A := affineSectionsAlg f U
  let eChart := irreducibleComponentsEquivAffineChart (E := E) f hU hne
  let ι := affineChartPullbackHom (L := E) f hU
  let eComm : E ⊗[k] A ≃ₐ[k] A ⊗[k] E := Algebra.TensorProduct.comm k E A
  let hComm : PrimeSpectrum (A ⊗[k] E) ≃ₜ PrimeSpectrum (E ⊗[k] A) :=
    PrimeSpectrum.homeomorphOfRingEquiv eComm.symm.toRingEquiv
  have hZL : ∀ W : irreducibleComponents (PrimeSpectrum (A ⊗[k] E)), ∃ P ∈ minimalPrimes (E ⊗[k] A),
        hComm ⁻¹' (PrimeSpectrum.zeroLocus (P : Set (E ⊗[k] A))) = W.1 := fun W ↦ by
    obtain ⟨w, hw⟩ := W.2.1.1
    have hW' : hComm.symm ⁻¹' W.1 ∈ irreducibleComponents (PrimeSpectrum (E ⊗[k] A)) :=
      preimage_mem_irreducibleComponents W.2 hComm.symm.isOpenEmbedding
        ⟨w, hw, ⟨hComm w, hComm.symm_apply_apply w⟩⟩
    rw [← PrimeSpectrum.zeroLocus_minimalPrimes] at hW'; obtain ⟨P, hP, hPeq⟩ := hW'
    refine ⟨P, hP, Set.ext fun p ↦ ?_⟩
    have hp : p ∈ W.1 ↔ hComm p ∈ hComm.symm ⁻¹' W.1 := by simp
    rw [hp, ← hPeq]; rfl
  obtain ⟨P₁, hP₁, hW₁⟩ := hZL (eChart Z₁); obtain ⟨P₂, hP₂, hW₂⟩ := hZL (eChart Z₂)
  obtain ⟨τ, hτP⟩ := galois_transitive_minimalPrimes (k := k) (E := E) (A := A) hP₂ hP₁
  let σ : E ≃ₐ[k] E := τ⁻¹; refine ⟨σ, eChart.injective (Subtype.ext ?_)⟩
  change ι ⁻¹' ((baseChangeFieldAut f σ).hom '' Z₁.1) = (eChart Z₂).1
  have himg : (baseChangeFieldAut f σ).hom '' Z₁.1 = (baseChangeFieldAut f σ⁻¹).hom ⁻¹' Z₁.1 := by
    ext z; refine ⟨fun ⟨w, hw, hwz⟩ ↦ ?_, fun hz ↦ ⟨(baseChangeFieldAut f σ⁻¹).hom z, hz, ?_⟩⟩
    · change (baseChangeFieldAut f σ⁻¹).hom z ∈ Z₁.1
      rw [← hwz, ← baseChangeFieldAut_mul_apply, inv_mul_cancel]; simpa using hw
    · rw [← baseChangeFieldAut_mul_apply, mul_inv_cancel]; simp
  have heq_pre : ι ⁻¹' ((baseChangeFieldAut f σ⁻¹).hom ⁻¹' Z₁.1) = PrimeSpectrum.comap
        (Algebra.TensorProduct.congr (AlgEquiv.refl : A ≃ₐ[k] A) σ).toRingHom ⁻¹'
          (eChart Z₁).1 := by
    have hcomm := affineChartPullbackHom_equivariant f hU σ⁻¹
    ext p; have hp := congr($(hcomm) p); simp only [Scheme.Hom.comp_apply] at hp
    change (ι ≫ (baseChangeFieldAut f σ⁻¹).hom) p ∈ Z₁.1 ↔ _; rw [Scheme.Hom.comp_apply, ← hp]; rfl
  rw [himg, heq_pre, ← hW₁, ← hW₂]; ext p; simp only [Set.mem_preimage]
  have hp_comm : hComm (PrimeSpectrum.comap
        (Algebra.TensorProduct.congr (AlgEquiv.refl : A ≃ₐ[k] A) σ).toRingHom p) =
      PrimeSpectrum.comap (tensorLeftAut (A := A) σ).toRingHom (hComm p) := by
    have hhom : ((Algebra.TensorProduct.congr (AlgEquiv.refl : A ≃ₐ[k] A) σ).toAlgHom.comp
        eComm.toAlgHom) = eComm.toAlgHom.comp (tensorLeftAut (A := A) σ).toAlgHom := by ext <;> rfl
    apply PrimeSpectrum.ext; ext x
    exact Iff.of_eq (congrArg (· ∈ p.asIdeal) (DFunLike.congr_fun hhom x))
  rw [hp_comm, hτP]; simp only [PrimeSpectrum.mem_zeroLocus, Set.subset_def]
  exact ⟨fun h x hx ↦ (show tensorLeftAut σ (tensorLeftAut τ x) = x by
      rw [tensorLeftAut_mul_apply, inv_mul_cancel, tensorLeftAut_one_apply]) ▸
        h (tensorLeftAut τ x) hx,
    fun h x hx ↦ h (tensorLeftAut σ x) (by
      change tensorLeftAut τ (tensorLeftAut σ x) ∈ P₁
      rwa [tensorLeftAut_mul_apply, mul_inv_cancel, tensorLeftAut_one_apply])⟩

variable {f} in
/-- `MulAction.IsPretransitive` instance for `E ≃ₐ[k] E` on `irreducibleComponents ↥X_E`. -/
instance instIsPretransitiveBaseChangeFieldIrreducibleComponents :
    MulAction.IsPretransitive (E ≃ₐ[k] E)
      (irreducibleComponents ↥(pullback f (Spec.map (CommRingCat.ofHom (algebraMap k E))))) where
  exists_smul_eq := exists_smul_eq_irreducibleComponents_pullback_galois f
end FiniteGaloisComponents
section SmoothRationalPoint
private theorem unique_minimalPrime_le_of_flat_isDomain_atPrime
    {B C : Type*} [CommRing B] [CommRing C] [Algebra B C] [Module.Flat B C]
    (mC : Ideal C) [mC.IsPrime] [IsDomain (Localization.AtPrime mC)]
    {P₁ P₂ : Ideal B} (hP₁ : P₁ ∈ minimalPrimes B) (hP₂ : P₂ ∈ minimalPrimes B)
    (hle₁ : P₁ ≤ mC.comap (algebraMap B C)) (hle₂ : P₂ ≤ mC.comap (algebraMap B C)) :
    P₁ = P₂ := by
  have liftMin : ∀ {P : Ideal B}, P ∈ minimalPrimes B → P ≤ mC.comap (algebraMap B C) →
      ∃ Q ∈ minimalPrimes C, Q ≤ mC ∧ Q.comap (algebraMap B C) = P := fun {P} hP hle ↦ by
    have : P.IsPrime := hP.1.1; have : mC.LiesOver (mC.comap (algebraMap B C)) := ⟨rfl⟩
    obtain ⟨Q', hQ'le, _, hQ'over⟩ := Ideal.exists_ideal_le_liesOver_of_le (R := B) (S := C)
      (p := P) (q := mC.comap (algebraMap B C)) mC hle
    obtain ⟨Q, hQmin, hQQ'⟩ := Ideal.exists_minimalPrimes_le (J := Q') bot_le
    have hleP := (Ideal.comap_mono hQQ').trans hQ'over.over.symm.le
    exact ⟨Q, hQmin, hQQ'.trans hQ'le,
      le_antisymm hleP (hP.2 ⟨Ideal.IsPrime.comap (hK := hQmin.1.1) _, bot_le⟩ hleP)⟩
  obtain ⟨Q₁, hQ₁min, hQ₁le, rfl⟩ := liftMin hP₁ hle₁
  obtain ⟨Q₂, hQ₂min, hQ₂le, rfl⟩ := liftMin hP₂ hle₂
  have hMap : minimalPrimes (Localization.AtPrime mC) = Ideal.under C ⁻¹' minimalPrimes C := by
    have h := IsLocalization.minimalPrimes_map mC.primeCompl (Localization.AtPrime mC) (⊥ : Ideal C)
    rwa [Ideal.map_bot] at h
  let eIso := IsLocalization.primeSpectrumOrderIso mC.primeCompl (Localization.AtPrime mC)
  have eqBot : ∀ {Q : Ideal C} (hQ : Q ∈ minimalPrimes C) (hQle : Q ≤ mC),
      (eIso.symm ⟨⟨Q, hQ.1.1⟩, Set.disjoint_left.mpr fun _ hx hxQ ↦ hx (hQle hxQ)⟩).asIdeal = ⊥ :=
    fun {Q} hQ hQle ↦ by
      let q := eIso.symm ⟨⟨Q, hQ.1.1⟩, Set.disjoint_left.mpr fun _ hx hxQ ↦ hx (hQle hxQ)⟩
      have hqUnder : q.asIdeal.under C = Q :=
        congrArg (fun x ↦ x.1.asIdeal) (eIso.apply_symm_apply _)
      have hqMin : q.asIdeal ∈ minimalPrimes (Localization.AtPrime mC) := by
        rw [hMap, Set.mem_preimage, hqUnder]; exact hQ
      rwa [IsDomain.minimalPrimes_eq_singleton_bot, Set.mem_singleton_iff] at hqMin
  have hqq := PrimeSpectrum.ext ((eqBot hQ₁min hQ₁le).trans (eqBot hQ₂min hQ₂le).symm)
  rw [show Q₁ = Q₂ by simpa using congrArg (fun q ↦ (eIso q).1.asIdeal) hqq]

private theorem isPrime_nilradical_galois_of_augmentation
    {k F Ω A : Type u} [Field k] [Field F] [Field Ω] [Algebra k F] [Algebra k Ω] [Algebra F Ω]
    [IsScalarTower k F Ω] [Module.Finite k F] [IsGalois k F] [CommRing A] [Algebra k A]
    [IrreducibleSpace (PrimeSpectrum A)] (ε : A →ₐ[k] k) (mΩ : Ideal (Ω ⊗[k] A)) [mΩ.IsPrime]
    [IsDomain (Localization.AtPrime mΩ)] (hmΩ : mΩ = RingHom.ker
      (Algebra.TensorProduct.productMap (AlgHom.id k Ω) ((Algebra.ofId k Ω).comp ε)).toRingHom) :
    (nilradical (F ⊗[k] A)).IsPrime := by
  let _ : Algebra F (F ⊗[k] A) := Algebra.TensorProduct.leftAlgebra
  let eC : (F ⊗[k] A) ⊗[F] Ω ≃ₐ[k] Ω ⊗[k] A :=
    ((Algebra.TensorProduct.comm F (F ⊗[k] A) Ω).restrictScalars k).trans
      ((Algebra.TensorProduct.cancelBaseChange k F Ω Ω A).restrictScalars k)
  let mC : Ideal ((F ⊗[k] A) ⊗[F] Ω) := mΩ.comap eC.toRingHom
  have : mC.IsPrime := Ideal.IsPrime.comap _
  let eLocC : Localization.AtPrime mC ≃+* Localization.AtPrime mΩ :=
    IsLocalization.ringEquivOfRingEquiv (M := mC.primeCompl) (T := mΩ.primeCompl)
      (Localization.AtPrime mC) (Localization.AtPrime mΩ) eC.toRingEquiv
      (Submonoid.ext fun x ↦ by
        obtain ⟨w, rfl⟩ := eC.surjective x; simp only [Submonoid.mem_map]
        exact ⟨fun ⟨u, hu, huw⟩ hmem ↦ hu (eC.injective huw ▸ hmem), fun hx ↦ ⟨w, hx, rfl⟩⟩)
  have : IsDomain (Localization.AtPrime mC) := eLocC.toMulEquiv.isDomain _
  let j : F ⊗[k] A →ₐ[k] Ω ⊗[k] A :=
    Algebra.TensorProduct.map (IsScalarTower.toAlgHom k F Ω) (AlgHom.id k A)
  have heC_alg : eC.toRingHom.comp (algebraMap (F ⊗[k] A) ((F ⊗[k] A) ⊗[F] Ω)) = j.toRingHom := by
    ext x <;> simp [eC, j, Algebra.TensorProduct.algebraMap_def, Algebra.algebraMap_eq_smul_one]
  let mE : Ideal (F ⊗[k] A) := mC.comap (algebraMap (F ⊗[k] A) ((F ⊗[k] A) ⊗[F] Ω))
  have : mE.IsPrime := Ideal.IsPrime.comap _
  have hmE_inv : ∀ σ : F ≃ₐ[k] F, mE.comap (tensorLeftAut σ).toRingHom = mE := fun σ ↦ by
    let εE : F ⊗[k] A →ₐ[k] F :=
      Algebra.TensorProduct.productMap (AlgHom.id k F) ((Algebra.ofId k F).comp ε)
    let εΩ : Ω ⊗[k] A →ₐ[k] Ω :=
      Algebra.TensorProduct.productMap (AlgHom.id k Ω) ((Algebra.ofId k Ω).comp ε)
    have hmE_eq : mE = RingHom.ker εE.toRingHom := by
      ext z; change (eC.toRingHom.comp (algebraMap (F ⊗[k] A) ((F ⊗[k] A) ⊗[F] Ω))) z ∈ mΩ ↔ _
      rw [heC_alg, hmΩ, RingHom.mem_ker]
      have hcomp : εΩ.comp j = (IsScalarTower.toAlgHom k F Ω).comp εE := by
        ext <;> simp [εΩ, εE, j, IsScalarTower.algebraMap_apply k F Ω]
      change (εΩ.comp j) z = 0 ↔ _; rw [hcomp, AlgHom.comp_apply]
      exact map_eq_zero_iff _ (algebraMap F Ω).injective
    rw [hmE_eq]; ext z
    have hcomm : εE.comp (tensorLeftAut σ).toAlgHom = σ.toAlgHom.comp εE := by
      ext <;> simp [εE, tensorLeftAut, AlgEquiv.commutes]
    simp only [Ideal.mem_comap, RingHom.mem_ker]
    change (εE.comp (tensorLeftAut σ).toAlgHom) z = 0 ↔ εE z = 0
    rw [DFunLike.congr_fun hcomm z, AlgHom.comp_apply]; exact map_eq_zero_iff σ σ.injective
  obtain ⟨P₀, hP₀min, hP₀le⟩ := Ideal.exists_minimalPrimes_le (J := mE) bot_le
  have hSet : minimalPrimes (F ⊗[k] A) = {P₀} := Set.ext fun P ↦
    ⟨fun hP ↦ by
      obtain ⟨σ, hσ⟩ := galois_transitive_minimalPrimes (k := k) (E := F) (A := A) hP hP₀min
      have hPle : P ≤ mE := by rw [hσ, ← hmE_inv σ]; exact Ideal.comap_mono hP₀le
      exact unique_minimalPrime_le_of_flat_isDomain_atPrime mC hP hP₀min hPle hP₀le,
     fun h ↦ h.symm ▸ hP₀min⟩
  have hNilEq : nilradical (F ⊗[k] A) = P₀ := by
    rw [nilradical, Ideal.zero_eq_bot, ← Ideal.sInf_minimalPrimes]
    change sInf (minimalPrimes (F ⊗[k] A)) = P₀; rw [hSet, sInf_singleton]
  exact hNilEq ▸ hP₀min.1.1

private theorem nilradical_rTensor_field_eq_comap {k F L A : Type u} [Field k] [Field F] [Field L]
    [Algebra k F] [Algebra k L] [CommRing A] [Algebra k A] (ι : F →ₐ[k] L) : nilradical (F ⊗[k] A) =
      (nilradical (L ⊗[k] A)).comap (Algebra.TensorProduct.map ι (AlgHom.id k A)).toRingHom := by
  have hinj : Function.Injective (Algebra.TensorProduct.map ι (AlgHom.id k A)).toRingHom :=
    Module.Flat.rTensor_preserves_injective_linearMap _ ι.injective
  exact RingHom.nilradical_eq_comap_of_ker_le_nilradical _ fun z hz ↦ by
    rw [hinj (hz.trans (map_zero _).symm)]; exact zero_mem _

private theorem isPrime_nilradical_of_forall_galois_intermediateField
    {k L A : Type u} [Field k] [Field L] [Algebra k L] [IsGalois k L] [CommRing A] [Algebra k A]
    [Nontrivial A]
    (hGalois : ∀ E : FiniteGaloisIntermediateField k L, (nilradical (E ⊗[k] A)).IsPrime) :
    (nilradical (L ⊗[k] A)).IsPrime := by
  classical
  have : Nontrivial (L ⊗[k] A) := (Algebra.TensorProduct.includeRight_injective (A := L) (B := A)
      (algebraMap k L).injective).nontrivial
  refine ⟨(Ideal.ne_top_iff_one _).mpr (by simpa [mem_nilradical] using not_isNilpotent_one),
    fun {x y} hxy ↦ ?_⟩
  obtain ⟨S₁, hS₁, x₁, hx₁⟩ := _root_.TensorProduct.Algebra.exists_of_fg x
  obtain ⟨S₂, hS₂, y₂, hy₂⟩ := _root_.TensorProduct.Algebra.exists_of_fg y
  obtain ⟨s, hs⟩ := hS₁.sup hS₂; let E := FiniteGaloisIntermediateField.adjoin k (s : Set L)
  have hleE : S₁ ⊔ S₂ ≤ E.toIntermediateField.toSubalgebra := by
    rw [← hs, Algebra.adjoin_le_iff]; exact FiniteGaloisIntermediateField.subset_adjoin k _
  let ψ₁ : S₁ →ₐ[k] E := Subalgebra.inclusion (le_sup_left.trans hleE)
  let ψ₂ : S₂ →ₐ[k] E := Subalgebra.inclusion (le_sup_right.trans hleE)
  let xE : E ⊗[k] A := Algebra.TensorProduct.map ψ₁ (AlgHom.id k A) x₁
  let yE : E ⊗[k] A := Algebra.TensorProduct.map ψ₂ (AlgHom.id k A) y₂
  let mapEL : E ⊗[k] A →ₐ[k] L ⊗[k] A :=
    Algebra.TensorProduct.map E.toIntermediateField.val (AlgHom.id k A)
  have hNilEq := nilradical_rTensor_field_eq_comap (A := A) E.toIntermediateField.val
  have hlift : ∀ (S : Subalgebra k L) (hS : S ≤ E.toIntermediateField.toSubalgebra) (u : S ⊗[k] A),
      mapEL.toRingHom (Algebra.TensorProduct.map (Subalgebra.inclusion hS) (AlgHom.id k A) u) =
        LinearMap.rTensor A (Subalgebra.val S).toLinearMap u := fun S hS u ↦ DFunLike.congr_fun
    (by ext <;> rfl : mapEL.comp (Algebra.TensorProduct.map (Subalgebra.inclusion hS)
      (AlgHom.id k A)) = Algebra.TensorProduct.map (Subalgebra.val S) (AlgHom.id k A)) u
  have hxE : mapEL.toRingHom xE = x := (hlift S₁ _ x₁).trans hx₁
  have hyE : mapEL.toRingHom yE = y := (hlift S₂ _ y₂).trans hy₂
  have hxyE : xE * yE ∈ nilradical (E ⊗[k] A) := by
    rw [hNilEq, Ideal.mem_comap, map_mul, hxE, hyE]; exact hxy
  rcases (hGalois E).mem_or_mem hxyE with hx0 | hy0
  · rw [hNilEq, Ideal.mem_comap, hxE] at hx0; exact .inl hx0
  · rw [hNilEq, Ideal.mem_comap, hyE] at hy0; exact .inr hy0

private theorem isGeometricallyIrreducible_of_augmentation_isDomain_atPrime
    {k A : Type u} [Field k] [CommRing A] [Algebra k A] [IrreducibleSpace (PrimeSpectrum A)]
    (ε : A →ₐ[k] k) (mΩ : Ideal (AlgebraicClosure k ⊗[k] A)) [mΩ.IsPrime]
    [IsDomain (Localization.AtPrime mΩ)]
    (hmΩ : mΩ = RingHom.ker (Algebra.TensorProduct.productMap (AlgHom.id k (AlgebraicClosure k))
      ((Algebra.ofId k (AlgebraicClosure k)).comp ε)).toRingHom) :
    Algebra.IsGeometricallyIrreducible k A := by
  have hnilA := PrimeSpectrum.irreducibleSpace_iff_isPrime_nilradical.mp ‹IrreducibleSpace _›
  have : Nontrivial A := ⟨⟨0, 1, fun h ↦ hnilA.ne_top
    ((Ideal.eq_top_iff_one _).mpr (h ▸ zero_mem _))⟩⟩
  rw [Algebra.isGeometricallyIrreducible_field_iff_isPrime_nilradical_separableClosure]
  refine isPrime_nilradical_of_forall_galois_intermediateField fun E ↦ ?_
  let ιE : E →ₐ[k] AlgebraicClosure k :=
    (IsScalarTower.toAlgHom k (SeparableClosure k) (AlgebraicClosure k)).comp
      E.toIntermediateField.val
  let _ : Algebra E (AlgebraicClosure k) := ιE.toRingHom.toAlgebra
  have : IsScalarTower k E (AlgebraicClosure k) := .of_algebraMap_eq fun r ↦ (ιE.commutes r).symm
  exact isPrime_nilradical_galois_of_augmentation (F := E) (Ω := AlgebraicClosure k) ε mΩ hmΩ

/-- **Domain geometric-stalk criterion**: an irreducible `k`-scheme with a `k`-section whose
`AlgebraicClosure k`-stalk is a domain is geometrically irreducible. -/
theorem geometricallyIrreducible_of_section_isDomain_stalk
    {k : Type u} [Field k] {X : Scheme.{u}} [IrreducibleSpace X]
    (f : X ⟶ Spec (.of k)) (s : Spec (.of k) ⟶ X) (hs : s ≫ f = 𝟙 _) (hdom : IsDomain ((pullback f
      (Spec.map (CommRingCat.ofHom (algebraMap k (AlgebraicClosure k))))).presheaf.stalk
        (baseChangeSection (S := AlgebraicClosure k) s hs
          (IsLocalRing.closedPoint (AlgebraicClosure k))))) :
    GeometricallyIrreducible f := by
  let Ω : Type u := AlgebraicClosure k; let pt_k : Spec (.of k) := IsLocalRing.closedPoint k
  let pt_Ω : Spec (.of Ω) := IsLocalRing.closedPoint Ω
  obtain ⟨_, ⟨U, hU₀, rfl⟩, hx₀U, -⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (s pt_k)) isOpen_univ
  have hU : IsAffineOpen U := hU₀; have : IsOpenImmersion hU.fromSpec := hU.isOpenImmersion_fromSpec
  let A : Type u := Γ(X, U); let _ : Algebra k A := affineSectionsAlg f U
  have hrng : Set.range hU.fromSpec = (U : Set X) := hU.range_fromSpec
  have : IsDominant hU.fromSpec := by
    rw [isDominant_iff, DenseRange, hrng]; exact U.isOpen.dense ⟨s pt_k, hx₀U⟩
  have hs_range : Set.range s ⊆ Set.range hU.fromSpec := by
    rw [hrng]; rintro _ ⟨q, rfl⟩; exact Subsingleton.elim q pt_k ▸ hx₀U
  let sU : Spec (.of k) ⟶ Spec (.of A) := IsOpenImmersion.lift hU.fromSpec s hs_range
  have hsU_fac : sU ≫ hU.fromSpec = s := IsOpenImmersion.lift_fac hU.fromSpec s hs_range
  have hφf : hU.fromSpec ≫ f = Spec.map (CommRingCat.ofHom (algebraMap k A)) := by
    rw [hU.fromSpec_comp_eq_SpecMap, RingHom.algebraMap_toAlgebra, CommRingCat.ofHom_hom]
  have hsU_comp : sU ≫ Spec.map (CommRingCat.ofHom (algebraMap k A)) = 𝟙 _ := by
    rw [← hφf, ← Category.assoc, hsU_fac, hs]
  obtain ⟨ε_hom, hε⟩ := Spec.map_surjective sU
  let ε : A →ₐ[k] k :=
    { ε_hom.hom with
      commutes' := fun r ↦ by
        have h1 : CommRingCat.ofHom (algebraMap k A) ≫ ε_hom = 𝟙 (CommRingCat.of k) :=
          Spec.map_injective (by rw [Spec.map_comp, hε, hsU_comp, Spec.map_id])
        exact congr($(h1).hom r) }
  have : Nonempty ↥(Spec (.of A)) := ⟨sU pt_k⟩
  have : IrreducibleSpace (PrimeSpectrum A) := hU.fromSpec.isOpenEmbedding.irreducibleSpace
  let εΩ : Ω ⊗[k] A →ₐ[k] Ω :=
    Algebra.TensorProduct.productMap (AlgHom.id k Ω) ((Algebra.ofId k Ω).comp ε)
  let cIso : Spec (.of (Ω ⊗[k] A)) ≅ Spec (.of (A ⊗[k] Ω)) :=
    Scheme.Spec.mapIso (Algebra.TensorProduct.comm k A Ω).toRingEquiv.toCommRingCatIso.op
  let ι' : Spec (.of (Ω ⊗[k] A)) ⟶ pullback f (specAlgMap k Ω) :=
    cIso.hom ≫ affineChartPullbackHom (L := Ω) f hU
  have hcIso_hom : cIso.hom =
      Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.comm k A Ω).toRingHom) := rfl
  have hsec_eq : Spec.map (CommRingCat.ofHom εΩ.toRingHom) ≫ ι' =
      baseChangeSection (S := Ω) s hs := by
    apply pullback.hom_ext
    · rw [Category.assoc, Category.assoc, affineChartPullbackHom_fst, baseChangeSection_fst,
        ← hsU_fac, ← Category.assoc, ← Category.assoc, ← Category.assoc]
      congr 1; have hε_eq : ε_hom = CommRingCat.ofHom ε.toRingHom := by ext a; rfl
      rw [hcIso_hom, ← hε, hε_eq, ← Spec.map_comp, ← Spec.map_comp, ← Spec.map_comp,
        ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp]
      congr 2; ext a; simp [εΩ, ε]
    · rw [Category.assoc, Category.assoc, affineChartPullbackHom_snd, baseChangeSection_snd,
        hcIso_hom, ← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
        ← CommRingCat.ofHom_comp]
      have hid : εΩ.toRingHom.comp ((Algebra.TensorProduct.comm k A Ω).toRingHom.comp
          Algebra.TensorProduct.includeRight.toRingHom) = RingHom.id Ω := by ext ω; simp [εΩ]
      rw [hid, CommRingCat.ofHom_id, Spec.map_id]
  let pΩ_spec : PrimeSpectrum (Ω ⊗[k] A) :=
    PrimeSpectrum.comap εΩ.toRingHom (IsLocalRing.closedPoint Ω)
  let pΩ : Spec (.of (Ω ⊗[k] A)) := pΩ_spec
  have hp_img : ι' pΩ = baseChangeSection (S := Ω) s hs pt_Ω := by rw [← hsec_eq]; rfl
  let eStalk1 : (Spec (.of (Ω ⊗[k] A))).presheaf.stalk pΩ ≃+*
      (pullback f (specAlgMap k Ω)).presheaf.stalk (baseChangeSection (S := Ω) s hs pt_Ω) := by
    rw [← hp_img]; exact (asIso (ι'.stalkMap pΩ)).commRingCatIsoToRingEquiv.symm
  let eStalk2 := (Spec.stalkIso (.of (Ω ⊗[k] A)) pΩ_spec).commRingCatIsoToRingEquiv.symm
  have : IsDomain (Localization.AtPrime pΩ_spec.asIdeal) :=
    (eStalk2.trans eStalk1).toMulEquiv.isDomain _
  have hp_ker : pΩ_spec.asIdeal = RingHom.ker εΩ.toRingHom := by
    ext z; simp only [pΩ_spec, PrimeSpectrum.comap_asIdeal, Ideal.mem_comap, RingHom.mem_ker]
    have hbot : (IsLocalRing.closedPoint Ω : PrimeSpectrum Ω).asIdeal = ⊥ :=
      (IsLocalRing.eq_maximalIdeal (Ideal.bot_isMaximal (K := Ω))).symm
    rw [hbot, Ideal.mem_bot]
  have : Algebra.IsGeometricallyIrreducible k A :=
    isGeometricallyIrreducible_of_augmentation_isDomain_atPrime ε pΩ_spec.asIdeal hp_ker
  have : GeometricallyIrreducible (hU.fromSpec ≫ f) := hφf ▸ inferInstance
  exact TauCeti.AlgebraicGeometry.GeometricallyIrreducible.of_comp_isDominant hU.fromSpec f

/-- **Smooth rational-point criterion**: a `k`-section in `f.smoothLocus` implies
`GeometricallyIrreducible f`. -/
theorem geometricallyIrreducible_of_section_mem_smoothLocus
    {k : Type u} [Field k] {X : Scheme.{u}} [IrreducibleSpace X]
    (f : X ⟶ Spec (.of k)) [LocallyOfFinitePresentation f] (s : Spec (.of k) ⟶ X) (hs : s ≫ f = 𝟙 _)
    (hsmooth : s (IsLocalRing.closedPoint k) ∈ f.smoothLocus) :
    GeometricallyIrreducible f := by
  let Ω : Type u := AlgebraicClosure k
  let sΩ := Spec.map (CommRingCat.ofHom (algebraMap k Ω)); let fΩ := pullback.snd f sΩ
  let ptΩ : Spec (.of Ω) := IsLocalRing.closedPoint Ω; let xΩ := baseChangeSection (S := Ω) s hs ptΩ
  have hx_fst : pullback.fst f sΩ xΩ ∈ f.smoothLocus := by
    rw [← Scheme.Hom.comp_apply, baseChangeSection_fst, Scheme.Hom.comp_apply,
      Subsingleton.elim (sΩ ptΩ) (IsLocalRing.closedPoint k)]; exact hsmooth
  have hx_smooth : xΩ ∈ fΩ.smoothLocus :=
    Scheme.Hom.preimage_smoothLocus_le_smoothLocus_pullback_snd f sΩ hx_fst
  have hRegV : IsRegularLocalRing (fΩ.smoothLocus.toScheme.presheaf.stalk ⟨xΩ, hx_smooth⟩) :=
    TauCeti.AlgebraicGeometry.isRegularLocalRing_stalk_of_smooth (fΩ.smoothLocus.ι ≫ fΩ)
      ⟨xΩ, hx_smooth⟩
  have : IsRegularLocalRing ((pullback f sΩ).presheaf.stalk xΩ) :=
    (TauCeti.AlgebraicGeometry.isRegularLocalRing_stalk_iff_of_isOpenImmersion
      fΩ.smoothLocus.ι ⟨xΩ, hx_smooth⟩).mpr hRegV
  exact geometricallyIrreducible_of_section_isDomain_stalk f s hs inferInstance
end SmoothRationalPoint
section Witnesses
/-- **Positive `[Nontrivial]` witness**: `Spec ℚ[X] ⟶ Spec ℚ` is smooth with a `ℚ`-section and
geometrically irreducible. -/
theorem rat_polynomial_smooth_section_geometricallyIrreducible :
    let f : Spec (.of ℚ[X]) ⟶ Spec (.of ℚ) := Spec.map (CommRingCat.ofHom (algebraMap ℚ ℚ[X]))
    Nontrivial ↥(Spec (.of ℚ[X])) ∧ IsIntegral (Spec (.of ℚ[X])) ∧
      (∃ (hsm : Smooth f) (s : Spec (.of ℚ) ⟶ Spec (.of ℚ[X])),
        s ≫ f = 𝟙 _ ∧ (have := hsm; s (IsLocalRing.closedPoint ℚ) ∈ f.smoothLocus)) ∧
      Algebra.IsGeometricallyIrreducible ℚ ℚ[X] ∧ GeometricallyIrreducible f := by
  dsimp only
  let f : Spec (.of ℚ[X]) ⟶ Spec (.of ℚ) := Spec.map (CommRingCat.ofHom (algebraMap ℚ ℚ[X]))
  have hNontriv : Nontrivial ↥(Spec (.of ℚ[X])) := by
    let p₁ : PrimeSpectrum ℚ[X] := ⟨Ideal.span {Polynomial.X},
      (Ideal.span_singleton_prime Polynomial.X_ne_zero).mpr Polynomial.prime_X⟩
    refine ⟨⟨⟨⊥, Ideal.isPrime_bot⟩, p₁, fun h ↦ Polynomial.X_ne_zero (R := ℚ) ?_⟩⟩
    have hX : (Polynomial.X : ℚ[X]) ∈ p₁.asIdeal := Ideal.mem_span_singleton_self _
    rw [← congrArg PrimeSpectrum.asIdeal h] at hX; exact Ideal.mem_bot.mp hX
  have : Algebra.Smooth ℚ (MvPolynomial Unit ℚ) := ⟨inferInstance, inferInstance⟩
  have : Algebra.Smooth ℚ ℚ[X] := Algebra.Smooth.of_equiv (MvPolynomial.uniqueAlgEquiv ℚ Unit)
  have hsm : Smooth f := HasRingHomProperty.Spec_iff.mpr (RingHom.smooth_algebraMap.mpr ‹_›)
  let s : Spec (.of ℚ) ⟶ Spec (.of ℚ[X]) :=
    Spec.map (CommRingCat.ofHom (Polynomial.aeval (0 : ℚ)).toRingHom)
  have hs : s ≫ f = 𝟙 _ := by
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    have hid : (Polynomial.aeval (0 : ℚ)).toRingHom.comp (algebraMap ℚ ℚ[X]) = RingHom.id ℚ := by
      ext q; simp
    rw [hid, CommRingCat.ofHom_id, Spec.map_id]
  exact ⟨hNontriv, inferInstance,
    ⟨hsm, s, hs, (Scheme.Hom.smoothLocus_eq_top f).ge trivial⟩, inferInstance, inferInstance⟩

private noncomputable def mvPolyFin2EquivPolyPolyRat :
    MvPolynomial (Fin 2) ℚ ≃ₐ[ℚ] Polynomial ℚ[X] :=
  AlgEquiv.ofAlgHom (MvPolynomial.aeval ![Polynomial.X, Polynomial.C Polynomial.X])
    { Polynomial.eval₂RingHom
        (Polynomial.aeval (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℚ)).toRingHom
        (MvPolynomial.X 0) with commutes' := fun q ↦ by simp }
    (by apply Polynomial.algHom_ext'; · ext; simp
        · simp)
    (by ext i; fin_cases i <;> simp)

private theorem prime_X0_sq_add_X1_sq_rat :
    Prime (MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2 : MvPolynomial (Fin 2) ℚ) := by
  let e := mvPolyFin2EquivPolyPolyRat
  let p : Polynomial ℚ[X] := Polynomial.X ^ 2 + Polynomial.C (Polynomial.X ^ 2)
  have hep : e (MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2) = p := by
    simp [e, p, mvPolyFin2EquivPolyPolyRat]
  have hp_monic : p.Monic := Polynomial.monic_X_pow_add_C _ two_ne_zero
  have hp_deg : p.natDegree = 2 := Polynomial.natDegree_X_pow_add_C
  have hp_irr : Irreducible p := by
    rw [hp_monic.irreducible_iff_roots_eq_zero_of_degree_le_three (by lia) (by lia),
      Polynomial.roots_eq_zero_iff_not_isRoot hp_monic.ne_zero]
    intro q hq; rw [Polynomial.IsRoot.def, Polynomial.eval_add, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_C] at hq
    have h1 := congrArg (Polynomial.eval (1 : ℚ)) hq
    simp only [Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_zero,
      one_pow] at h1; nlinarith
  exact (MulEquiv.prime_iff e.toMulEquiv).mp
    (hep ▸ UniqueFactorizationMonoid.irreducible_iff_prime.mp hp_irr)

private noncomputable abbrev SumSqIdealRat : Ideal (MvPolynomial (Fin 2) ℚ) :=
  Ideal.span {MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2}

private noncomputable abbrev polyXSqAddOneRat : ℚ[X] := Polynomial.X ^ 2 + 1

private theorem irreducible_polyXSqAddOneRat : Irreducible polyXSqAddOneRat := by
  have hp_deg : polyXSqAddOneRat.natDegree = 2 := by dsimp [polyXSqAddOneRat]; compute_degree!
  exact Polynomial.irreducible_of_degree_le_three_of_not_isRoot (by rw [hp_deg]; decide)
    fun r hr ↦ by
      rw [Polynomial.IsRoot.def] at hr
      simp only [polyXSqAddOneRat, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
        Polynomial.eval_one] at hr; nlinarith

private theorem quotient_mk_X0_ne_zero_and_not_geomIrred :
    Ideal.Quotient.mk SumSqIdealRat (MvPolynomial.X 0) ≠ 0 ∧
      ¬ Algebra.IsGeometricallyIrreducible ℚ (MvPolynomial (Fin 2) ℚ ⧸ SumSqIdealRat) := by
  let _ : Fact (Irreducible polyXSqAddOneRat) := ⟨irreducible_polyXSqAddOneRat⟩
  let ii : AdjoinRoot polyXSqAddOneRat := AdjoinRoot.root polyXSqAddOneRat
  have hii_sq : ii ^ 2 = -1 := by
    have h0 := AdjoinRoot.eval₂_root polyXSqAddOneRat
    simp only [polyXSqAddOneRat, Polynomial.eval₂_add, Polynomial.eval₂_X_pow,
      Polynomial.eval₂_one] at h0
    exact eq_neg_of_add_eq_zero_left h0
  have hii_ne : ii ≠ 0 := fun h0 ↦ by rw [h0] at hii_sq; norm_num at hii_sq
  let liftPt (c : AdjoinRoot polyXSqAddOneRat) (hc : ii ^ 2 + c ^ 2 = 0) :
      (MvPolynomial (Fin 2) ℚ ⧸ SumSqIdealRat) →ₐ[ℚ] AdjoinRoot polyXSqAddOneRat :=
    Ideal.Quotient.liftₐ SumSqIdealRat
      (MvPolynomial.aeval (fun i : Fin 2 ↦ if i = 0 then ii else c)) fun p hp ↦ by
        obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton.mp hp; simp [hc]
  let u0 := Ideal.Quotient.mk SumSqIdealRat (MvPolynomial.X 0)
  let u1 := Ideal.Quotient.mk SumSqIdealRat (MvPolynomial.X 1)
  have hu_eval : ∀ c hc j, liftPt c hc (Ideal.Quotient.mk SumSqIdealRat (MvPolynomial.X j)) =
      if j = 0 then ii else c := fun c hc j ↦
    (Ideal.Quotient.lift_mk (a := MvPolynomial.X j) SumSqIdealRat
      (MvPolynomial.aeval (fun i : Fin 2 ↦ if i = 0 then ii else c)).toRingHom
      fun p hp ↦ by obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton.mp hp; simp [hc]).trans (by simp)
  have hu0_eval : ∀ c hc, liftPt c hc u0 = ii := fun c hc ↦ hu_eval c hc 0
  have hu1_eval : ∀ c hc, liftPt c hc u1 = c := fun c hc ↦ hu_eval c hc 1
  refine ⟨fun h0 ↦ hii_ne ?_, fun hGI ↦ ?_⟩
  · have h1 := hu_eval 1 (by rw [hii_sq]; ring) 0
    rw [h0, map_zero] at h1; simpa using h1.symm
  · have hPrime := (Algebra.isGeometricallyIrreducible_iff_isPrime_nilradical ℚ
      (MvPolynomial (Fin 2) ℚ ⧸ SumSqIdealRat)).mp hGI (AdjoinRoot polyXSqAddOneRat)
    let a0 : AdjoinRoot polyXSqAddOneRat ⊗[ℚ] (MvPolynomial (Fin 2) ℚ ⧸ SumSqIdealRat) := 1 ⊗ₜ[ℚ] u0
    let a1 : AdjoinRoot polyXSqAddOneRat ⊗[ℚ] (MvPolynomial (Fin 2) ℚ ⧸ SumSqIdealRat) :=
      ii ⊗ₜ[ℚ] u1
    have hmul_zero : (a0 + a1) * (a0 - a1) = 0 := by
      have h1 : (a0 + a1) * (a0 - a1) = a0 * a0 - a1 * a1 := by ring
      have h2 : a0 * a0 - a1 * a1 =
          (1 : AdjoinRoot polyXSqAddOneRat) ⊗ₜ[ℚ] (u0 ^ 2) - (ii ^ 2) ⊗ₜ[ℚ] (u1 ^ 2) := by
        simp [a0, a1, sq]
      have hrel : u0 ^ 2 + u1 ^ 2 = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
      rw [h1, h2, hii_sq, TensorProduct.neg_tmul, sub_neg_eq_add, ← TensorProduct.tmul_add, hrel,
        TensorProduct.tmul_zero]
    let mkEval (c : AdjoinRoot polyXSqAddOneRat) (hc : ii ^ 2 + c ^ 2 = 0) :=
      (Algebra.TensorProduct.productMap (AlgHom.id ℚ _) (liftPt c hc)).toRingHom
    have h2i : (2 : AdjoinRoot polyXSqAddOneRat) * ii ≠ 0 := mul_ne_zero two_ne_zero hii_ne
    rcases hPrime.mem_or_mem (hmul_zero ▸ zero_mem _) with hP | hM
    · let φ := mkEval 1 (by rw [hii_sq]; ring)
      have hφ : φ (a0 + a1) = 2 * ii := by
        rw [map_add]; dsimp [φ, mkEval, a0, a1]; simp [hu0_eval, hu1_eval]; ring
      exact h2i (hφ.symm.trans ((mem_nilradical.mp hP).map φ).eq_zero)
    · let φ := mkEval (-1) (by rw [hii_sq]; ring)
      have hφ : φ (a0 - a1) = 2 * ii := by
        rw [map_sub]; dsimp [φ, mkEval, a0, a1]; simp [hu0_eval, hu1_eval]; ring
      exact h2i (hφ.symm.trans ((mem_nilradical.mp hM).map φ).eq_zero)

/-- **Singular rational-point counterexample witness**: `Spec (ℚ[U, V] / (U^2 + V^2)) ⟶ Spec ℚ`
is integral with a `ℚ`-section yet not geometrically irreducible. -/
theorem rat_sumOfSquares_integral_section_not_geometricallyIrreducible :
    let g : MvPolynomial (Fin 2) ℚ := MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2
    let R_curve := MvPolynomial (Fin 2) ℚ ⧸ Ideal.span {g}
    let f : Spec (.of R_curve) ⟶ Spec (.of ℚ) := Spec.map (CommRingCat.ofHom (algebraMap ℚ R_curve))
    Nontrivial ↥(Spec (.of R_curve)) ∧ IsIntegral (Spec (.of R_curve)) ∧
      LocallyOfFinitePresentation f ∧ (∃ s : Spec (.of ℚ) ⟶ Spec (.of R_curve), s ≫ f = 𝟙 _) ∧
      ¬ Algebra.IsGeometricallyIrreducible ℚ R_curve ∧ ¬ GeometricallyIrreducible f := by
  dsimp only; have hg_prime := prime_X0_sq_add_X1_sq_rat
  have : SumSqIdealRat.IsPrime := (Ideal.span_singleton_prime hg_prime.ne_zero).mpr hg_prime
  have : IsDomain (MvPolynomial (Fin 2) ℚ ⧸ SumSqIdealRat) := Ideal.Quotient.isDomain SumSqIdealRat
  have : Algebra.FinitePresentation ℚ (MvPolynomial (Fin 2) ℚ ⧸ SumSqIdealRat) :=
    Algebra.FinitePresentation.quotient (Submodule.fg_span_singleton _)
  let f : Spec (.of (MvPolynomial (Fin 2) ℚ ⧸ SumSqIdealRat)) ⟶ Spec (.of ℚ) :=
    Spec.map (CommRingCat.ofHom (algebraMap ℚ (MvPolynomial (Fin 2) ℚ ⧸ SumSqIdealRat)))
  have hFP : LocallyOfFinitePresentation f :=
    HasRingHomProperty.Spec_iff.mpr (RingHom.finitePresentation_algebraMap.mpr ‹_›)
  let ε : (MvPolynomial (Fin 2) ℚ ⧸ SumSqIdealRat) →ₐ[ℚ] ℚ :=
    Ideal.Quotient.liftₐ SumSqIdealRat (MvPolynomial.aeval (0 : Fin 2 → ℚ)) fun p hp ↦ by
      obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton.mp hp; simp
  let s : Spec (.of ℚ) ⟶ Spec (.of (MvPolynomial (Fin 2) ℚ ⧸ SumSqIdealRat)) :=
    Spec.map (CommRingCat.ofHom ε.toRingHom)
  have hs : s ≫ f = 𝟙 _ := by
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    have hid : ε.toRingHom.comp (algebraMap ℚ _) = RingHom.id ℚ := by ext q; exact ε.commutes q
    rw [hid, CommRingCat.ofHom_id, Spec.map_id]
  obtain ⟨hX0_ne, hNotAlg⟩ := quotient_mk_X0_ne_zero_and_not_geomIrred
  have hNontriv : Nontrivial ↥(Spec (.of (MvPolynomial (Fin 2) ℚ ⧸ SumSqIdealRat))) := by
    have hmax := RingHom.ker_isMaximal_of_surjective ε.toRingHom fun q ↦
      ⟨algebraMap ℚ _ q, ε.commutes q⟩
    refine ⟨⟨⟨⊥, Ideal.isPrime_bot⟩, ⟨_, hmax.isPrime⟩, fun h ↦ hX0_ne <| Ideal.mem_bot.mp ?_⟩⟩
    have h0 : Ideal.Quotient.mk SumSqIdealRat (MvPolynomial.X 0) ∈
        (⟨RingHom.ker ε.toRingHom, hmax.isPrime⟩ : PrimeSpectrum _).asIdeal := by
      change ε (Ideal.Quotient.mk SumSqIdealRat (MvPolynomial.X 0)) = 0; simp [ε]
    rwa [← congrArg PrimeSpectrum.asIdeal h] at h0
  exact ⟨hNontriv, inferInstance, hFP, ⟨s, hs⟩, hNotAlg,
    fun hf ↦ hNotAlg (geometricallyIrreducible_Spec_iff.mp hf)⟩
end Witnesses
end AlgebraicGeometry
