/-
Copyright (c) 2026 Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers contributors
-/
module

public import PaperLib.AlgebraicGeometry.Cohomology.Etale.LefschetzPencilConormal
public import PaperLib.AlgebraicGeometry.ProjectiveSpace.Veronese.Embedding
public import TauCeti.AlgebraicGeometry.Noetherian
public import TauCeti.AlgebraicGeometry.Scheme.Connected.Component

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.AlgebraicGeometry.IrreducibleOfConnectedDomainStalk
import TauCeti.RingTheory.LocalRing.Coordinates
import TauCeti.RingTheory.RegularLocalRing.Hypersurface
import TauCeti.RingTheory.Smooth.Regular

/-!
# Veronese Affine Charts, Hyperplane Bertini Smoothness, and Local ODP Criteria

Chart-level infrastructure for Lefschetz pencils (*SGA 7 II*, Exposé XVII, §§1–3) under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):
- `IsOrdinaryDoublePointAt`: chart-level ordinary double point predicate (characteristic-free,
  including char `2`, in even dimension);
- `exists_hyperplane_bertini_smooth_poly`: characteristic-free degree-`1` hyperplane Bertini
  smoothness over algebraically closed fields;
- `mvPolyBaseChangeProj_veroneseEmbedding`, `baseChangeProjEmb_veronese`, and
  `chartCoordAlgHom_comp_veroneseEmbedding`: Veronese chart formulas and base-change naturality;
- `connected_integral_components`, `homogSliceRing_iso_homogIdealSlice`,
  `hypersurface_chart_smoothLocus_criteria`, and `chart_transition_vanish_ord2_iff`.
-/

public section
noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MvPolynomial Opposite
open TopologicalSpace IsLocalRing PaperLib
open CommRingCat (ofHom)
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.AbelianVariety
open scoped BigOperators LinearAlgebra.Projectivization Matrix TensorProduct

namespace PaperLib.AlgebraicGeometry.Cohomology.Etale

attribute [local instance] MvPolynomial.gradedAlgebra

/-! ### Tangency Right-Inverses, Chart Helpers, Bertini Smoothness, and Slice Equivalence -/
section DualChartHelpers

/-- Right-inverse matrix for the `(d + 1) × (N + 1)` tangency matrix on an affine chart
`D₊(X_l)` from a `d × N` right-inverse `M` to the Jacobian `(D_i (φ (X_j)))`. -/
theorem exists_tangencyMatrix_rightInv {K A : Type*} [Field K] [CommRing A] [Algebra K A]
    {N d : ℕ} (l : Fin (N + 1)) (φ : MvPolynomial (Fin N) K →ₐ[K] A)
    (D : Fin d → Derivation K A A) (M : Matrix (Fin N) (Fin d) A)
    (hJM : (Matrix.of fun i j ↦ D i (φ (X j))) * M = 1) :
    let q_r (r : Fin (N + 1)) : A := φ (TauCeti.dehomogenize l (X r))
    let W : Matrix (Fin (d + 1)) (Fin (N + 1)) A := Matrix.of fun a r ↦
      Fin.cases (motive := fun _ ↦ A) (q_r r) (fun i ↦ D i (q_r r)) a
    ∃ Rmat : Matrix (Fin (N + 1)) (Fin (d + 1)) A, W * Rmat = 1 := by
  intro q_r W
  have hql : q_r l = 1 := by simp [q_r, TauCeti.dehomogenize_X]
  have hqs (j : Fin N) : q_r (l.succAbove j) = φ (X j) := by simp [q_r, TauCeti.dehomogenize_X]
  refine ⟨Matrix.of fun r b ↦ Fin.cases (motive := fun _ ↦ A) (if r = l then 1 else 0)
    (fun k ↦ if r = l then -(∑ j : Fin N, φ (X j) * M j k)
      else ∑ j : Fin N, if r = l.succAbove j then M j k else 0) b, ?_⟩
  ext a b; rw [Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_succAbove _ l]
  refine Fin.cases ?_ (fun i ↦ ?_) a <;> refine Fin.cases ?_ (fun k ↦ ?_) b
  · simp [W, hql, Fin.succAbove_ne]
  · simp [W, hql, hqs, Fin.succAbove_ne, (Fin.succ_ne_zero k).symm]
  · simp [W, hql, Fin.succAbove_ne, Fin.succ_ne_zero]
  · have h := congrFun (congrFun hJM i) k
    simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply] at h
    simpa [W, hql, hqs, Fin.succAbove_ne, Fin.succAbove_right_inj, Fin.succ_inj] using h

/-- Compatibility of `chartCoordAlgHom` with restriction to a smaller open `U ≤ V`. -/
theorem chartCoordAlgHom_restrict {K : Type} [Field K] {N : ℕ} {Y : Scheme.{0}}
    [Y.Over (Spec (.of K))] (i_Y : Y ⟶ projSpace K N) [i_Y.IsOver (Spec (.of K))]
    (l : Fin (N + 1)) {U V : Y.Opens} (hUaff : IsAffineOpen U) (hVaff : IsAffineOpen V)
    (hUV : U ≤ V) (hVle : V ≤ i_Y ⁻¹ᵁ Proj.basicOpen (projSpaceGraded K N) (X l))
    (p : MvPolynomial (Fin N) K) :
    let _ : Algebra K Γ(Y, U) := ((Y.baseRingToStructurePresheaf K).app (op U)).hom.toAlgebra
    let _ : Algebra K Γ(Y, V) := ((Y.baseRingToStructurePresheaf K).app (op V)).hom.toAlgebra
    (Y.presheaf.map (homOfLE hUV).op).hom (chartCoordAlgHom i_Y l V hVle p) =
      chartCoordAlgHom i_Y l U (hUV.trans hVle) p := by
  let _ : Algebra K Γ(Y, U) := ((Y.baseRingToStructurePresheaf K).app (op U)).hom.toAlgebra
  let _ : Algebra K Γ(Y, V) := ((Y.baseRingToStructurePresheaf K).app (op V)).hom.toAlgebra
  let ρ : Γ(Y, V) ⟶ Γ(Y, U) := Y.presheaf.map (homOfLE hUV).op
  let W := Proj.basicOpen (projSpaceGraded K N) (X l)
  have hspec : Spec.map (ofHom (chartCoordAlgHom i_Y l U (hUV.trans hVle)).toRingHom) =
      Spec.map (ofHom (chartCoordAlgHom i_Y l V hVle).toRingHom ≫ ρ) := by
    rw [Spec.map_comp, ← cancel_epi hUaff.isoSpec.hom,
      SpecMap_chartCoordAlgHom i_Y l U hUaff (hUV.trans hVle), ← Category.assoc,
      hUaff.isoSpec_hom, Scheme.Opens.toSpecΓ_SpecMap_presheaf_map U V hUV,
      ← hVaff.isoSpec_hom, Category.assoc, SpecMap_chartCoordAlgHom i_Y l V hVaff hVle,
      ← Category.assoc]
    congr 1; rw [← cancel_mono W.ι, Category.assoc, Scheme.Hom.resLE_comp_ι,
      Scheme.Hom.resLE_comp_ι, Scheme.homOfLE_ι_assoc]
  exact (ConcreteCategory.congr_hom (Spec.map_injective hspec) p).symm

/-- For a closed immersion `i_Y : Y ⟶ projSpace K N`, `chartCoordAlgHom` on `i_Y⁻¹ D₊(X_l)` is
surjective. -/
theorem chartCoordAlgHom_surjective_of_isClosedImmersion {K : Type} [Field K] {N : ℕ}
    {Y : Scheme.{0}} [Y.Over (Spec (.of K))] (i_Y : Y ⟶ projSpace K N) [IsClosedImmersion i_Y]
    [i_Y.IsOver (Spec (.of K))] (l : Fin (N + 1)) :
    let U_l := i_Y ⁻¹ᵁ Proj.basicOpen (projSpaceGraded K N) (X l)
    let _ : Algebra K Γ(Y, U_l) := ((Y.baseRingToStructurePresheaf K).app (op U_l)).hom.toAlgebra
    Function.Surjective (chartCoordAlgHom i_Y l U_l le_rfl) := by
  dsimp only
  let W_l := Proj.basicOpen (projSpaceGraded K N) (X l); let U_l := i_Y ⁻¹ᵁ W_l
  have hUl_aff : IsAffineOpen U_l :=
    (Proj.isAffineOpen_basicOpen _ _ (X_mem_projSpaceGraded K N l) one_pos).preimage i_Y
  let _ : Algebra K Γ(Y, U_l) := ((Y.baseRingToStructurePresheaf K).app (op U_l)).hom.toAlgebra
  let ψ_l : CommRingCat.of (MvPolynomial (Fin N) K) ⟶ Γ(Y, U_l) :=
    ofHom (chartCoordAlgHom i_Y l U_l le_rfl).toRingHom
  have hcl : IsClosedImmersion (Spec.map ψ_l) := by
    have h1 : IsClosedImmersion
        (hUl_aff.isoSpec.inv ≫ i_Y.resLE W_l U_l le_rfl ≫ (projSpaceChartIso K N l).hom) := by
      rw [Scheme.Hom.resLE_eq_morphismRestrict]; infer_instance
    rwa [← SpecMap_chartCoordAlgHom i_Y l U_l hUl_aff le_rfl, Iso.inv_hom_id_assoc] at h1
  have hsurj := (IsClosedImmersion.isAffine_surjective_of_isAffine (Spec.map ψ_l)).2
  have hring : ψ_l = (Scheme.ΓSpecIso _).inv ≫ (Spec.map ψ_l).appTop ≫ (Scheme.ΓSpecIso _).hom := by
    rw [← Category.assoc, ← Scheme.ΓSpecIso_inv_naturality, Category.assoc, Iso.inv_hom_id,
      Category.comp_id]
  intro y; obtain ⟨z, hz⟩ := hsurj ((Scheme.ΓSpecIso Γ(Y, U_l)).inv.hom y)
  refine ⟨(Scheme.ΓSpecIso _).hom.hom z, ?_⟩
  have h1 := ConcreteCategory.congr_hom hring ((Scheme.ΓSpecIso _).hom.hom z)
  simp only [CommRingCat.hom_comp, RingHom.comp_apply] at h1
  change ψ_l.hom _ = y; rw [h1]
  have hinv : (Scheme.ΓSpecIso (.of (MvPolynomial (Fin N) K))).inv.hom
      ((Scheme.ΓSpecIso _).hom.hom z) = z := by
    rw [← RingHom.comp_apply, ← CommRingCat.hom_comp, Iso.hom_inv_id]; rfl
  rw [hinv, hz, ← RingHom.comp_apply, ← CommRingCat.hom_comp, Iso.inv_hom_id]; rfl

private lemma notMem_maximalIdeal_sq_of_derivation {K A : Type} [Field K] [CommRing A]
    [Algebra K A] (m : Ideal A) [m.IsMaximal] {f : A} (δ : Derivation K A A) (hδ : δ f ∉ m) :
    algebraMap A (Localization.AtPrime m) f ∉ maximalIdeal (Localization.AtPrime m) ^ 2 := by
  let B := Localization.AtPrime m
  let δ_B : Derivation K B B := ((Algebra.linearMap A B).compDer δ).extendOfIsLocalization
    m.primeCompl
  intro hsq
  have hmem : δ_B (algebraMap A B f) ∈ maximalIdeal B := by
    rw [sq] at hsq
    refine Submodule.mul_induction_on hsq (fun a ha b hb ↦ ?_) (fun x y hx hy ↦ by
      rw [map_add]; exact add_mem hx hy)
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    exact add_mem (Ideal.mul_mem_right _ _ ha) (Ideal.mul_mem_right _ _ hb)
  rw [Derivation.extendOfIsLocalization_algebraMap] at hmem
  exact hδ ((IsLocalization.AtPrime.to_map_mem_maximal_iff B m (δ f)).mp hmem)

/-- Open-cover derivation smoothness criterion for a hyperplane slice `Z ∩ V₊(H)` over an
algebraically closed field `K`: if a finite affine cover `U_i ≤ i_v⁻¹ D₊(X_{l_i})` has smooth
coordinate rings and at every maximal ideal containing the local equation `f`, some `K`-derivation
does not map `f` into that maximal ideal, then `Z ∩ V₊(H)` is smooth of relative dimension `d`. -/
theorem slice_smooth_of_open_cover_derivations {K : Type} [Field K] [IsAlgClosed K] {M d : ℕ}
    {Z : Scheme.{0}} [Z.Over (Spec (.of K))] (i_v : Z ⟶ projSpace K M) [i_v.IsOver (Spec (.of K))]
    {ι : Type*} (T : Finset ι) (l_i : ι → Fin (M + 1)) (U_i : ι → Z.Opens)
    (hUi_aff : ∀ z, IsAffineOpen (U_i z))
    (hUi_le : ∀ z, U_i z ≤ i_v ⁻¹ᵁ Proj.basicOpen (projSpaceGraded K M) (X (l_i z)))
    (hsm_i : ∀ z ∈ T, let _ : Algebra K Γ(Z, U_i z) :=
        ((Z.baseRingToStructurePresheaf K).app (op (U_i z))).hom.toAlgebra
      Algebra.SmoothOfRelativeDimension (d + 1) K Γ(Z, U_i z))
    (hT : (Set.univ : Set Z) ⊆ ⋃ z ∈ T, (U_i z : Set Z)) (H : Fin (M + 1) → K)
    (hder : ∀ z ∈ T,
      let _ : Algebra K Γ(Z, U_i z) :=
        ((Z.baseRingToStructurePresheaf K).app (op (U_i z))).hom.toAlgebra
      let f := chartCoordAlgHom i_v (l_i z) (U_i z) (hUi_le z)
        (TauCeti.dehomogenize (l_i z) (linearFormPoly H))
      ∀ (m : Ideal Γ(Z, U_i z)) [m.IsMaximal], f ∈ m →
        ∃ δ : Derivation K Γ(Z, U_i z) Γ(Z, U_i z), δ f ∉ m) :
    SmoothOfRelativeDimension d
      (homogIdealSliceProj i_v (linearHomogIdeal H) ≫ (Z ↘ Spec (.of K))) := by
  let j := homogIdealSliceProj i_v (linearHomogIdeal H)
  let 𝒰 : (homogIdealSlice i_v (linearHomogIdeal H)).OpenCover := Scheme.Cover.mkOfCovers T
    (fun z ↦ (j ⁻¹ᵁ U_i z.1 : Scheme.{0})) (fun z ↦ (j ⁻¹ᵁ U_i z.1).ι)
    fun x ↦ let ⟨z, hzT, hxz⟩ := Set.mem_iUnion₂.mp (hT (Set.mem_univ (j x)))
      ⟨⟨z, hzT⟩, ⟨x, hxz⟩, rfl⟩
  have _ (z : 𝒰.I₀) : IsAffine (𝒰.X z) := (hUi_aff z.1).preimage j
  refine HasRingHomProperty.of_source_openCover (P := @SmoothOfRelativeDimension d) 𝒰
    fun z₀ ↦ (HasRingHomProperty.iff_of_isAffine (P := @SmoothOfRelativeDimension d)).mp ?_
  let z : T := z₀; let U := U_i z.1
  let _ : Algebra K Γ(Z, U) := ((Z.baseRingToStructurePresheaf K).app (op U)).hom.toAlgebra
  let _ : Algebra.SmoothOfRelativeDimension (d + 1) K Γ(Z, U) := hsm_i z.1 z.2
  let f : Γ(Z, U) := chartCoordAlgHom i_v (l_i z.1) U (hUi_le z.1)
    (TauCeti.dehomogenize (l_i z.1) (linearFormPoly H))
  have hsm_alg : Algebra.SmoothOfRelativeDimension d K (Γ(Z, U) ⧸ Ideal.span {f}) :=
    smoothOfRelativeDimension_quotient_of_forall_maximal_notMem_sq f fun m _ hfm ↦
      let ⟨δ, hδ⟩ := hder z.1 z.2 m hfm; notMem_maximalIdeal_sq_of_derivation m δ hδ
  obtain ⟨e, he⟩ := linearSlice_chart_iso i_v H (l_i z.1) U (hUi_aff z.1) (hUi_le z.1)
  have hspec : (j ⁻¹ᵁ U).ι ≫ j ≫ (Z ↘ Spec (.of K)) =
      e.hom ≫ Spec.map (ofHom (algebraMap K (Γ(Z, U) ⧸ Ideal.span {f}))) := by
    rw [show ofHom (algebraMap K (Γ(Z, U) ⧸ Ideal.span {f})) =
        ((Z.baseRingToStructurePresheaf K).app (op U)) ≫ ofHom (Ideal.Quotient.mk (Ideal.span {f}))
        from rfl, Spec.map_comp, ← Category.assoc e.hom, he, Category.assoc]
    have hU_spec : (hUi_aff z.1).isoSpec.hom ≫
        Spec.map ((Z.baseRingToStructurePresheaf K).app (op U)) = U.ι ≫ (Z ↘ Spec (.of K)) := by
      rw [← fromSpec_comp_over_eq_SpecMap_baseRing (hUi_aff z.1),
        (hUi_aff z.1).isoSpec_hom_fromSpec_assoc]
    rw [hU_spec, morphismRestrict_ι_assoc]
  have _ : SmoothOfRelativeDimension d
      (Spec.map (ofHom (algebraMap K (Γ(Z, U) ⧸ Ideal.span {f})))) := specSmoothOfAlg d
  change SmoothOfRelativeDimension d ((j ⁻¹ᵁ U).ι ≫ j ≫ (Z ↘ Spec (.of K)))
  rw [hspec]; simpa using smoothOfRelativeDimension_comp 0 d e.hom
    (Spec.map (ofHom (algebraMap K (Γ(Z, U) ⧸ Ideal.span {f}))))

/-- **Characteristic-free degree-`1` hyperplane Bertini smoothness**: for any smooth projective
scheme `i_Y : Y ↪ ℙ^N_K` of relative dimension `d ≥ 1` over an algebraically closed field `K`,
there exists a nonzero polynomial `G ∈ K[H₀, …, H_N]` such that for every `H` with `eval H G ≠ 0`,
the hyperplane section `Y ∩ V₊(H)` is smooth of relative dimension `d - 1` over `Spec K`. -/
theorem exists_hyperplane_bertini_smooth_poly {K : Type} [Field K] [IsAlgClosed K] {N d : ℕ}
    (hd : 1 ≤ d) {Y : Scheme.{0}} [Y.Over (Spec (.of K))] [IsProper (Y ↘ Spec (.of K))]
    [SmoothOfRelativeDimension d (Y ↘ Spec (.of K))] (i_Y : Y ⟶ projSpace K N)
    [IsClosedImmersion i_Y] [i_Y.IsOver (Spec (.of K))] :
    ∃ G : MvPolynomial (Fin (N + 1)) K, G ≠ 0 ∧
      ∀ H : Fin (N + 1) → K, eval H G ≠ 0 →
        SmoothOfRelativeDimension (d - 1)
          (homogIdealSliceProj i_Y (linearHomogIdeal H) ≫ (Y ↘ Spec (.of K))) := by
  classical
  obtain ⟨d', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
  rw [Nat.succ_sub_one]
  have hsm_top : SmoothOfRelativeDimension (d' + 1) ((⊤ : Y.Opens).ι ≫ (Y ↘ Spec (.of K))) := by
    have _ : SmoothOfRelativeDimension 0 (⊤ : Y.Opens).ι := inferInstance
    simpa [Nat.zero_add] using
      smoothOfRelativeDimension_comp 0 (d' + 1) (⊤ : Y.Opens).ι (Y ↘ Spec (.of K))
  have _ : CompactSpace Y := QuasiCompact.compactSpace_of_compactSpace (Y ↘ Spec (.of K))
  have hchart (y : Y) : ∃ (l : Fin (N + 1))
      (h : Γ(Y, i_Y ⁻¹ᵁ Proj.basicOpen (projSpaceGraded K N) (X l))), y ∈ Y.basicOpen h ∧
      (let _ : Algebra K Γ(Y, Y.basicOpen h) :=
        ((Y.baseRingToStructurePresheaf K).app (op (Y.basicOpen h))).hom.toAlgebra;
        Algebra.SmoothOfRelativeDimension (d' + 1) K Γ(Y, Y.basicOpen h)) ∧
      ∃ G : MvPolynomial (Fin (N + 1)) K, G ≠ 0 ∧ ∀ H : Fin (N + 1) → K, eval H G ≠ 0 →
        let U := Y.basicOpen h
        let _ : Algebra K Γ(Y, U) := ((Y.baseRingToStructurePresheaf K).app (op U)).hom.toAlgebra
        let f := (chartCoordAlgHom i_Y l U (Y.basicOpen_le h))
          (TauCeti.dehomogenize l (linearFormPoly H))
        ∀ (m : Ideal Γ(Y, U)) [m.IsMaximal], f ∈ m →
          ∃ δ : Derivation K Γ(Y, U) Γ(Y, U), δ f ∉ m := by
    obtain ⟨l, hl⟩ := TopologicalSpace.Opens.mem_iSup.mp
      (by rw [iSup_basicOpen_projSpace_eq_top]; trivial :
        i_Y y ∈ ⨆ l, Proj.basicOpen (projSpaceGraded K N) (X l))
    obtain ⟨h, hyh, _, hsm_h⟩ :=
      exists_standardSmooth_basicOpen_of_mem_open i_Y ⊤ (d' + 1) l trivial hl
    let U := Y.basicOpen h
    let _ : Algebra K Γ(Y, U) := ((Y.baseRingToStructurePresheaf K).app (op U)).hom.toAlgebra
    have _ : Algebra.IsStandardSmoothOfRelativeDimension (d' + 1) K Γ(Y, U) := hsm_h.toAlgebra
    have _ : Algebra.SmoothOfRelativeDimension (d' + 1) K Γ(Y, U) := inferInstance
    by_cases hnt : Nontrivial Γ(Y, U)
    · let φ := chartCoordAlgHom i_Y l U (Y.basicOpen_le h)
      obtain ⟨D, M, hJM⟩ := exists_derivations_rightInv_of_isStandardSmooth (d := d' + 1) φ
        (span_kaehlerDifferential_chartCoordAlgHom_basicOpen i_Y l h)
      let q_r (r : Fin (N + 1)) : Γ(Y, U) := φ (TauCeti.dehomogenize l (X r))
      let W : Matrix (Fin (d' + 2)) (Fin (N + 1)) Γ(Y, U) := Matrix.of fun a r ↦
        Fin.cases (motive := fun _ ↦ Γ(Y, U)) (q_r r) (fun i ↦ D i (q_r r)) a
      obtain ⟨Rmat, hWR⟩ := exists_tangencyMatrix_rightInv l φ D M hJM
      obtain ⟨G, hG0, hG⟩ := exists_nonzero_poly_span_top_of_isStandardSmooth (K := K) W Rmat hWR
      refine ⟨l, h, hyh, inferInstance, G, hG0, fun H hHG m hm hfm ↦ ?_⟩
      let f : Γ(Y, U) := φ (TauCeti.dehomogenize l (linearFormPoly H))
      have hf_eq : f = ∑ r : Fin (N + 1), H r • q_r r := by
        change φ (TauCeti.dehomogenize l (∑ r, MvPolynomial.C (H r) * X r)) = _
        rw [map_sum, map_sum]; exact Finset.sum_congr rfl fun r _ ↦ by
          rw [map_mul, map_mul, ← MvPolynomial.algebraMap_eq, AlgHom.commutes, AlgHom.commutes,
            Algebra.smul_def]
      by_contra! hall
      have hle : Ideal.span (Set.range fun a : Fin (d' + 2) ↦ ∑ r, H r • W a r) ≤ m :=
        Ideal.span_le.mpr <| by
          rintro _ ⟨a, rfl⟩; refine Fin.cases ?_ (fun i ↦ ?_) a
          · change ∑ r, H r • q_r r ∈ m; rwa [← hf_eq]
          · change ∑ r, H r • D i (q_r r) ∈ m
            have hD : D i f ∈ m := hall (D i)
            have hsm (c : K) (a : Γ(Y, U)) : D i (c • a) = c • D i a := by
              rw [Algebra.smul_def, Derivation.leibniz, Derivation.map_algebraMap, smul_eq_mul,
                smul_eq_mul, mul_zero, add_zero, ← Algebra.smul_def]
            rw [hf_eq, map_sum] at hD; simpa only [hsm] using hD
      exact hm.ne_top (top_le_iff.mp ((hG H hHG) ▸ hle))
    · have _ : Subsingleton Γ(Y, U) := not_nontrivial_iff_subsingleton.mp hnt
      exact ⟨l, h, hyh, inferInstance, 1, one_ne_zero, fun _ _ m hm _ ↦
        (hm.ne_top (Subsingleton.elim _ _)).elim⟩
  choose l h hyh hsm_h G hG0 hG using hchart
  obtain ⟨T, -, hT⟩ := isCompact_univ.elim_nhds_subcover (fun y : Y ↦ (Y.basicOpen (h y) : Set Y))
    (fun y _ ↦ (Y.basicOpen (h y)).isOpen.mem_nhds (hyh y))
  refine ⟨∏ y ∈ T, G y, Finset.prod_ne_zero_iff.mpr fun y _ ↦ hG0 y, fun H hHG ↦ ?_⟩
  rw [map_prod] at hHG
  exact slice_smooth_of_open_cover_derivations (d := d') i_Y T l (fun y ↦ Y.basicOpen (h y))
    (fun y ↦ ((Proj.isAffineOpen_basicOpen _ _ (X_mem_projSpaceGraded K N (l y)) one_pos).preimage
      i_Y).basicOpen (h y)) (fun y ↦ Y.basicOpen_le (h y)) (fun y _ ↦ hsm_h y) hT H
    fun y hyT m _ hfm ↦ hG y H (fun h0 ↦ hHG (Finset.prod_eq_zero hyT h0)) m hfm

/-- Decomposes a smooth proper `K`-scheme into finitely many pairwise disjoint integral clopen
connected components. -/
theorem connected_integral_components {K : Type} [Field K] {d : ℕ}
    {Y : Scheme.{0}} [Y.Over (Spec (.of K))] [IsProper (Y ↘ Spec (.of K))]
    [SmoothOfRelativeDimension d (Y ↘ Spec (.of K))] :
    ∃ (c : ℕ) (y_rep : Fin c → Y),
      have _ : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian (Y ↘ Spec (.of K))
      (∀ y : Y, ∃ j : Fin c, y ∈ Y.connectedComponentOpen (y_rep j)) ∧
      (∀ j₁ j₂ : Fin c, j₁ ≠ j₂ →
        Disjoint (Y.connectedComponentOpen (y_rep j₁) : Set Y)
          (Y.connectedComponentOpen (y_rep j₂) : Set Y)) ∧
      (∀ j : Fin c, IsIntegral (Y.connectedComponentOpen (y_rep j)).toScheme) := by
  classical
  have _ : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian (Y ↘ Spec (.of K))
  have _ : CompactSpace Y := QuasiCompact.compactSpace_of_compactSpace (Y ↘ Spec (.of K))
  obtain ⟨T, -, hT⟩ := isCompact_univ.elim_nhds_subcover (fun y : Y ↦ connectedComponent y)
    fun y _ ↦ isOpen_connectedComponent.mem_nhds mem_connectedComponent
  let Q : Finset (Set Y) := T.image connectedComponent; let eQ := Q.equivFin.symm
  have hex (j : Fin Q.card) : ∃ y : Y, connectedComponent y = (eQ j).1 := by
    obtain ⟨y, -, hy⟩ := Finset.mem_image.mp (eQ j).2; exact ⟨y, hy⟩
  choose y_rep hy_rep using hex
  refine ⟨Q.card, y_rep, fun y ↦ ?_, fun j₁ j₂ hne ↦ ?_, fun j ↦ ?_⟩
  · obtain ⟨y₀, hy₀T, hy⟩ := Set.mem_iUnion₂.mp (hT (Set.mem_univ y))
    let j := Q.equivFin ⟨connectedComponent y₀, Finset.mem_image_of_mem _ hy₀T⟩
    refine ⟨j, ?_⟩
    change y ∈ (Y.connectedComponentOpen (y_rep j) : Set Y)
    rw [Scheme.coe_connectedComponentOpen, hy_rep j]; simpa [j, eQ] using hy
  · rw [Set.disjoint_left]; intro z hz₁ hz₂
    rw [Scheme.coe_connectedComponentOpen] at hz₁ hz₂
    have heq : connectedComponent (y_rep j₁) = connectedComponent (y_rep j₂) :=
      (connectedComponent_eq hz₁).trans (connectedComponent_eq hz₂).symm
    rw [hy_rep j₁, hy_rep j₂] at heq; exact hne (eQ.injective (Subtype.ext heq))
  · let C := Y.connectedComponentOpen (y_rep j)
    have _ : IsLocallyNoetherian C.toScheme := isLocallyNoetherian_of_isOpenImmersion C.ι
    have _ : ∀ x : C.toScheme, IsRegularLocalRing (C.toScheme.presheaf.stalk x) := fun x ↦ by
      let y := C.ι x
      obtain ⟨_, ⟨U, hU, rfl⟩, hyU, -⟩ :=
        Y.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ y) isOpen_univ
      have hUa : IsAffineOpen U := hU
      let _ : Algebra (CommRingCat.of K) Γ(Y, U) :=
        ((Scheme.ΓSpecIso (.of K)).inv ≫ (Y ↘ Spec (.of K)).appLE ⊤ U le_top).hom.toAlgebra
      have _ : Algebra.SmoothOfRelativeDimension d (CommRingCat.of K) Γ(Y, U) :=
        smooth_algebra_of_isAffineOpen (R := CommRingCat.of K) (d := d) (Y ↘ Spec (.of K)) hUa
      have _ : Algebra.Smooth (CommRingCat.of K) Γ(Y, U) :=
        Algebra.SmoothOfRelativeDimension.smooth d (R := CommRingCat.of K)
      have _ : IsRegularRing Γ(Y, U) :=
        TauCeti.IsRegularRing.of_smooth (R := CommRingCat.of K) (S := Γ(Y, U))
      let q_pt : Spec Γ(Y, U) := hUa.primeIdealOf ⟨y, hyU⟩
      have _ : IsRegularLocalRing ((Spec Γ(Y, U)).presheaf.stalk q_pt) :=
        IsRegularLocalRing.of_ringEquiv (Spec.stalkIso Γ(Y, U) q_pt).symm.commRingCatIsoToRingEquiv
      have hreg_from : IsRegularLocalRing (Y.presheaf.stalk (hUa.fromSpec q_pt)) :=
        IsRegularLocalRing.of_ringEquiv
          (asIso (hUa.fromSpec.stalkMap q_pt)).symm.commRingCatIsoToRingEquiv
      have hq_eq : hUa.fromSpec q_pt = y := hUa.fromSpec_primeIdealOf ⟨y, hyU⟩
      have _ : IsRegularLocalRing (Y.presheaf.stalk y) := hq_eq ▸ hreg_from
      exact IsRegularLocalRing.of_ringEquiv (asIso (C.ι.stalkMap x)).commRingCatIsoToRingEquiv
    exact TauCeti.AlgebraicGeometry.isIntegral_of_connected_of_isRegularLocalRing_stalk C.toScheme

/-- Over a field `K`, `homogSliceRing i_Y I` is canonically isomorphic over `Y` to
`homogIdealSlice i_Y I`. -/
theorem homogSliceRing_iso_homogIdealSlice {K : Type} [Field K] {N : ℕ} {Y : Scheme.{0}}
    [Y.Over (Spec (.of K))] (i_Y : Y ⟶ projSpace K N) [IsClosedImmersion i_Y]
    [i_Y.IsOver (Spec (.of K))] (I : HomogeneousIdeal (projSpaceGraded K N)) :
    ∃ e : homogSliceRing i_Y I ≅ homogIdealSlice i_Y I,
      e.hom ≫ homogIdealSliceProj i_Y I = homogSliceProjRing i_Y I := by
  let j₁ := homogSliceProjRing i_Y I; let j₂ := homogIdealSliceProj i_Y I
  have _ : IsClosedImmersion j₁ := inferInstanceAs (IsClosedImmersion (pullback.fst _ _))
  have _ : IsClosedImmersion j₂ := inferInstanceAs (IsClosedImmersion (pullback.fst _ _))
  let U (l : Fin (N + 1)) : Y.Opens := i_Y ⁻¹ᵁ Proj.basicOpen (projSpaceGraded K N) (X l)
  have hU (l : Fin (N + 1)) : IsAffineOpen (U l) :=
    (Proj.isAffineOpen_basicOpen _ _ (X_mem_projSpaceGraded K N l) one_pos).preimage i_Y
  have hcov : ⨆ l, U l = ⊤ := le_antisymm le_top fun x _ ↦ by
    obtain ⟨l, hl⟩ := TopologicalSpace.Opens.mem_iSup.mp
      (by rw [iSup_basicOpen_projSpace_eq_top]; trivial :
        i_Y x ∈ ⨆ l, Proj.basicOpen (projSpaceGraded K N) (X l))
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨l, hl⟩
  have hloc (l : Fin (N + 1)) :
      ∃ el : (j₁ ⁻¹ᵁ U l : Scheme.{0}) ≅ (j₂ ⁻¹ᵁ U l : Scheme.{0}),
        el.hom ≫ (j₂ ⁻¹ᵁ U l).ι ≫ j₂ = (j₁ ⁻¹ᵁ U l).ι ≫ j₁ := by
    let _ : Algebra K Γ(Y, U l) := ((Y.baseRingToStructurePresheaf K).app (op (U l))).hom.toAlgebra
    obtain ⟨e₁, he₁⟩ := homogSliceRing_chart_iso i_Y I l (U l) (hU l) le_rfl
    obtain ⟨e₂, he₂⟩ := homogIdealSlice_chart_iso i_Y I l (U l) (hU l) le_rfl
    have heq : (I.toIdeal.map (TauCeti.dehomogenize l)).map (ringChartCoordHom i_Y l (U l) le_rfl) =
        (I.toIdeal.map (TauCeti.dehomogenize l)).map
          (chartCoordAlgHom i_Y l (U l) le_rfl).toRingHom :=
      congrArg (fun φ ↦ (I.toIdeal.map (TauCeti.dehomogenize l)).map φ)
        (RingHom.ext (ringChartCoordHom_eq_chartCoordAlgHom i_Y l (U l) (hU l) le_rfl))
    let eQ : Spec (.of (Γ(Y, U l) ⧸ (I.toIdeal.map (TauCeti.dehomogenize l)).map
          (ringChartCoordHom i_Y l (U l) le_rfl))) ≅
        Spec (.of (Γ(Y, U l) ⧸ (I.toIdeal.map (TauCeti.dehomogenize l)).map
          (chartCoordAlgHom i_Y l (U l) le_rfl).toRingHom)) :=
      Scheme.Spec.mapIso (Ideal.quotEquivOfEq heq.symm).toCommRingCatIso.op
    let el := e₁ ≪≫ eQ ≪≫ e₂.symm
    refine ⟨el, ?_⟩
    have hspec : el.hom ≫ (j₂ ∣_ U l) ≫ (hU l).isoSpec.hom = (j₁ ∣_ U l) ≫ (hU l).isoSpec.hom := by
      dsimp only [el]; rw [Iso.trans_hom, Iso.trans_hom, Category.assoc, Category.assoc, ← he₂,
        Iso.symm_hom, Iso.inv_hom_id_assoc]
      have hq_iso : eQ.hom ≫ Spec.map (ofHom (Ideal.Quotient.mk _)) =
          Spec.map (ofHom (Ideal.Quotient.mk _)) := by
        change Spec.map _ ≫ Spec.map _ = _; rw [← Spec.map_comp]; congr 1
      rw [hq_iso, he₁]
    have hres : el.hom ≫ (j₂ ∣_ U l) = j₁ ∣_ U l :=
      (cancel_mono (hU l).isoSpec.hom).mp (by rw [Category.assoc]; exact hspec)
    rw [← morphismRestrict_ι, ← Category.assoc, hres, morphismRestrict_ι]
  choose el hel using hloc
  have hglue {A B : Scheme.{0}} (pA : A ⟶ Y) (pB : B ⟶ Y) [Mono pB]
      (f : ∀ l, (pA ⁻¹ᵁ U l : Scheme.{0}) ⟶ (pB ⁻¹ᵁ U l : Scheme.{0}))
      (hf : ∀ l, f l ≫ (pB ⁻¹ᵁ U l).ι ≫ pB = (pA ⁻¹ᵁ U l).ι ≫ pA) :
      ∃ g : A ⟶ B, g ≫ pB = pA := by
    have hcovA : IsOpenCover (fun l ↦ pA ⁻¹ᵁ U l) :=
      IsOpenCover.mk (by rw [← Scheme.Hom.preimage_iSup, hcov]; exact Scheme.Hom.preimage_top pA)
    let 𝒰 := A.openCoverOfIsOpenCover (fun l ↦ pA ⁻¹ᵁ U l) hcovA
    refine ⟨𝒰.glueMorphisms (fun l ↦ f l ≫ (pB ⁻¹ᵁ U l).ι) fun (l₁ l₂ : Fin (N + 1)) ↦
      (cancel_mono pB).mp <| by
        have h1 : (f l₁ ≫ (pB ⁻¹ᵁ U l₁).ι) ≫ pB = (pA ⁻¹ᵁ U l₁).ι ≫ pA :=
          (Category.assoc _ _ _).trans (hf l₁)
        have h2 : (f l₂ ≫ (pB ⁻¹ᵁ U l₂).ι) ≫ pB = (pA ⁻¹ᵁ U l₂).ι ≫ pA :=
          (Category.assoc _ _ _).trans (hf l₂)
        change pullback.fst (pA ⁻¹ᵁ U l₁).ι (pA ⁻¹ᵁ U l₂).ι ≫ (f l₁ ≫ (pB ⁻¹ᵁ U l₁).ι) ≫ pB =
          pullback.snd (pA ⁻¹ᵁ U l₁).ι (pA ⁻¹ᵁ U l₂).ι ≫ (f l₂ ≫ (pB ⁻¹ᵁ U l₂).ι) ≫ pB
        rw [h1, h2, ← Category.assoc, ← Category.assoc]
        exact congrArg (· ≫ pA) pullback.condition,
      𝒰.hom_ext _ _ fun l ↦
        (Category.assoc _ _ _).symm.trans <|
          (congrArg (· ≫ pB) (𝒰.ι_glueMorphisms _ _ l)).trans <|
            (Category.assoc _ _ _).trans (hf l)⟩
  obtain ⟨φ, hφ⟩ := hglue j₁ j₂ (fun l ↦ (el l).hom) hel
  obtain ⟨ψ, hψ⟩ := hglue j₂ j₁ (fun l ↦ (el l).inv) fun l ↦ by rw [← hel l, Iso.inv_hom_id_assoc]
  exact ⟨⟨φ, ψ, (cancel_mono j₁).mp (by rw [Category.assoc, hψ, hφ, Category.id_comp]),
    (cancel_mono j₂).mp (by rw [Category.assoc, hφ, hψ, Category.id_comp])⟩, hφ⟩

/-- **Ordinary double point (ODP) at a closed point of a hyperplane section**: `x` is a singular
point of `Y ∩ V₊(H)` of ambient dimension `d ≥ 1` where, on an affine chart `U = Spec Γ(Y, U)`
inside `D₊(X_l)` with local parameters `t : Fin d → Γ(Y, U)` whose Kähler differentials form a
basis `b : Module.Basis (Fin d) Γ(Y, U) Ω[Γ(Y, U)⁄K]` (`b r = d (t r)`) and dual derivations
`D r = (b.coord r).compDer (KaehlerDifferential.D K _)`, the local equation `f` of `H` vanishes to
order `≥ 2` (`ev f = 0`, `ev (D r f) = 0`) and has invertible Hessian matrix
`det(ev (D r (D s f))) ≠ 0`. In characteristic `2`, odd `d` forces alternating Hessian determinant
`0`, whereas even `d = 2(m + 1)` admits nondegenerate Hessians. -/
@[expose] def IsOrdinaryDoublePointAt {K : Type} [Field K] {N : ℕ} (d : ℕ) {Y : Scheme.{0}}
    [Y.Over (Spec (.of K))] (i_Y : Y ⟶ projSpace K N) [i_Y.IsOver (Spec (.of K))]
    (H : Fin (N + 1) → K) (x : homogIdealSlice i_Y (linearHomogIdeal H)) : Prop :=
  1 ≤ d ∧
  ∃ (l : Fin (N + 1)) (U : Y.Opens) (hUaff : IsAffineOpen U)
    (hUle : U ≤ i_Y ⁻¹ᵁ Proj.basicOpen (projSpaceGraded K N) (X l))
    (hxU : homogIdealSliceProj i_Y (linearHomogIdeal H) x ∈ U),
    let _ : Algebra K Γ(Y, U) := ((Y.baseRingToStructurePresheaf K).app (op U)).hom.toAlgebra
    let f : Γ(Y, U) :=
      (chartCoordAlgHom i_Y l U hUle) (TauCeti.dehomogenize l (linearFormPoly H))
    let p : Ideal Γ(Y, U) :=
      (hUaff.primeIdealOf ⟨homogIdealSliceProj i_Y (linearHomogIdeal H) x, hxU⟩).asIdeal
    ∃ (ev : Γ(Y, U) →ₐ[K] K) (t : Fin d → Γ(Y, U))
      (b : Module.Basis (Fin d) Γ(Y, U) Ω[Γ(Y, U)⁄K]),
      let D : Fin d → Derivation K Γ(Y, U) Γ(Y, U) :=
        fun r ↦ (b.coord r).compDer (KaehlerDifferential.D K Γ(Y, U))
      RingHom.ker ev.toRingHom = p ∧
      (∀ r : Fin d, ev (t r) = 0) ∧
      (∀ r : Fin d, b r = KaehlerDifferential.D K Γ(Y, U) (t r)) ∧
      ev f = 0 ∧
      (∀ r : Fin d, ev (D r f) = 0) ∧
      (Matrix.of fun r s : Fin d ↦ ev (D r (D s f))).det ≠ 0

end DualChartHelpers

/-! ### Veronese Chart Formulas and Base-Change Naturality -/
section VeroneseCharts

private lemma eqToIso_projSpace_awayι {R : Type} [CommRing R] {M D : ℕ} (hM : M + 1 = D)
    (r : Fin (M + 1)) (r' : Fin D) (hr : finCongr hM r = r') :
    let 𝒜₁ := MvPolynomial.homogeneousSubmodule (Fin (M + 1)) R
    let 𝒜₂ := MvPolynomial.homogeneousSubmodule (Fin D) R
    let e : Proj 𝒜₁ ≅ Proj 𝒜₂ :=
      eqToIso (congrArg (fun k ↦ Proj (MvPolynomial.homogeneousSubmodule (Fin k) R)) hM)
    e.hom ⁻¹ᵁ Proj.basicOpen 𝒜₂ (X r') = Proj.basicOpen 𝒜₁ (X r) ∧
      ∃ e_ring : HomogeneousLocalization.Away 𝒜₂ (X r') ≃ₐ[R]
        HomogeneousLocalization.Away 𝒜₁ (X r),
        (∀ m p hp, e_ring (HomogeneousLocalization.Away.mk 𝒜₂
          ((MvPolynomial.mem_homogeneousSubmodule 1 _).mpr (isHomogeneous_X R r')) m p hp) =
          HomogeneousLocalization.Away.mk 𝒜₁
            ((MvPolynomial.mem_homogeneousSubmodule 1 _).mpr (isHomogeneous_X R r)) m
            (MvPolynomial.rename (finCongr hM).symm p) (by subst hM; simpa using hp)) ∧
        Proj.awayι 𝒜₁ (X r)
          ((MvPolynomial.mem_homogeneousSubmodule 1 _).mpr (isHomogeneous_X R r)) one_pos ≫ e.hom =
          Spec.map (ofHom e_ring.toRingHom) ≫ Proj.awayι 𝒜₂ (X r')
            ((MvPolynomial.mem_homogeneousSubmodule 1 _).mpr (isHomogeneous_X R r')) one_pos := by
  subst hM
  have hr' : r = r' := by simpa [finCongr_refl] using hr
  subst hr'
  refine ⟨rfl, AlgEquiv.refl, fun m p hp ↦ ?_, by simp⟩
  apply HomogeneousLocalization.val_injective
  simp only [AlgEquiv.coe_refl, id_eq, HomogeneousLocalization.Away.val_mk]
  have hren : MvPolynomial.rename (finCongr (rfl : M + 1 = M + 1)).symm p = p := by
    simp [finCongr_refl]
  rw [hren]

private lemma veronese_away_cast {R : Type} [CommRing R] {n d : ℕ} [NeZero d]
    {f₁ f₂ : veroneseSubalgebra (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R) d}
    (hf : f₁ = f₂)
    (h₁ : f₁ ∈ veroneseGrading (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R) d 1)
    (h₂ : f₂ ∈ veroneseGrading (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R) d 1) :
    let ℬ := veroneseGrading (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R) d
    ∃ e : HomogeneousLocalization.Away ℬ f₁ ≃+* HomogeneousLocalization.Away ℬ f₂,
      (∀ m p hp, e (HomogeneousLocalization.Away.mk _ h₁ m p hp) =
        HomogeneousLocalization.Away.mk _ h₂ m p hp) ∧
      Spec.map (ofHom e.toRingHom) ≫ Proj.awayι _ f₁ h₁ one_pos =
        Proj.awayι _ f₂ h₂ one_pos := by
  subst hf; exact ⟨RingEquiv.refl _, fun _ _ _ ↦ rfl, by simp⟩

private lemma veronese_away_eval_mk {R : Type} [CommRing R] {n d : ℕ} [NeZero d]
    (l : Fin (n + 1)) (r₀' : Fin (TauCeti.veroneseDim (n + 1) d))
    (hX_l : X l ∈ MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R 1)
    (hX_r₀' : X r₀' ∈ MvPolynomial.homogeneousSubmodule (Fin (TauCeti.veroneseDim (n + 1) d)) R 1)
    (e_cast : HomogeneousLocalization.Away
        (veroneseGrading (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R) d)
        (veroneseGradedHom R n d (X r₀')) ≃+*
      HomogeneousLocalization.Away
        (veroneseGrading (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R) d)
        (veronesePowElem hX_l d))
    (he_cast_mk : ∀ m p hp, e_cast (HomogeneousLocalization.Away.mk
        (veroneseGrading (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R) d)
        ((veroneseGradedHom R n d).map_mem hX_r₀') m p hp) =
      HomogeneousLocalization.Away.mk
        (veroneseGrading (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R) d)
        (veronesePowElem_mem_veroneseGrading hX_l d) m p hp)
    (m : ℕ) (p : MvPolynomial (Fin (TauCeti.veroneseDim (n + 1) d)) R)
    (hp : p ∈ MvPolynomial.homogeneousSubmodule (Fin (TauCeti.veroneseDim (n + 1) d)) R (m • 1)) :
    projSpaceAwayEquiv R n l (veronesePowAwayAlgEquiv (d := d) hX_l
      (e_cast (HomogeneousLocalization.Away.map (veroneseGradedHom R n d) (X r₀')
        (HomogeneousLocalization.Away.mk _ hX_r₀' m p hp)))) =
      TauCeti.dehomogenize l (veronesePolyHom R n d p) := by
  rw [HomogeneousLocalization.Away.map_mk, he_cast_mk m _ _,
    veronesePowAwayAlgEquiv_mk (d := d) hX_l m _ _, projSpaceAwayEquiv_mk,
    veroneseGradedHom_apply]

private lemma awayι_veronese_ring {R : Type} [CommRing R] {n d M : ℕ} [NeZero d]
    (hM : M + 1 = TauCeti.veroneseDim (n + 1) d) (l : Fin (n + 1)) :
    let D := TauCeti.veroneseDim (n + 1) d
    let r₀' : Fin D := (TauCeti.veroneseExponentEquiv (n + 1) d).symm
      ⟨Pi.single l d, Fintype.sum_pi_single' l d⟩
    let r₀ : Fin (M + 1) := (finCongr hM).symm r₀'
    let e_M : Proj (projSpaceGraded R M) ≅
        Proj (MvPolynomial.homogeneousSubmodule (Fin D) R) :=
      eqToIso (congrArg (fun k ↦ Proj (MvPolynomial.homogeneousSubmodule (Fin k) R)) hM)
    ∃ φ_ver : HomogeneousLocalization.Away (projSpaceGraded R M) (X r₀) →+*
        HomogeneousLocalization.Away (projSpaceGraded R n) (X l),
      Proj.awayι (projSpaceGraded R n) (X l) (X_mem_projSpaceGraded R n l) one_pos ≫
          veroneseEmbedding R n d ≫ e_M.inv =
        Spec.map (ofHom φ_ver) ≫
          Proj.awayι (projSpaceGraded R M) (X r₀) (X_mem_projSpaceGraded R M r₀) one_pos ∧
      (∀ p : MvPolynomial (Fin M) R,
        projSpaceAwayEquiv R n l (φ_ver ((projSpaceAwayEquiv R M r₀).symm p)) =
          aeval (fun a : Fin M ↦
            ∏ b : Fin n, X b ^ TauCeti.veroneseExponent (n + 1) d
              (finCongr hM (r₀.succAbove a)) (l.succAbove b)) p) := by
  intro D r₀' r₀ e_M
  let 𝒜 := MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R
  let 𝒞 := MvPolynomial.homogeneousSubmodule (Fin D) R
  have hr₀_eq : finCongr hM r₀ = r₀' := (finCongr hM).apply_symm_apply r₀'
  have hX_l : X l ∈ 𝒜 1 := X_mem_projSpaceGraded R n l
  have hX_r₀' : X r₀' ∈ 𝒞 1 :=
    (MvPolynomial.mem_homogeneousSubmodule 1 _).mpr (isHomogeneous_X R r₀')
  have hX_r₀_val : veroneseGradedHom R n d (X r₀') = veronesePowElem hX_l d := Subtype.ext <| by
    rw [veroneseGradedHom_apply, coe_veronesePolyHom_X, coe_veronesePowElem]
    simp only [r₀', TauCeti.veroneseExponent_veroneseExponentEquiv_symm]
    rw [Finset.prod_eq_single l (fun i _ hil ↦ by simp [Pi.single_eq_of_ne hil])
      (fun h ↦ (h (Finset.mem_univ l)).elim), Pi.single_eq_same]
  obtain ⟨_, e_ring, he_mk, he_away⟩ := eqToIso_projSpace_awayι (R := R) hM r₀ r₀' hr₀_eq
  obtain ⟨e_cast, he_cast_mk, he_cast_away⟩ := veronese_away_cast hX_r₀_val
    ((veroneseGradedHom R n d).map_mem hX_r₀') (veronesePowElem_mem_veroneseGrading hX_l d)
  let φ_ver : HomogeneousLocalization.Away (projSpaceGraded R M) (X r₀) →+*
      HomogeneousLocalization.Away 𝒜 (X l) :=
    (veronesePowAwayAlgEquiv (d := d) hX_l).toRingHom.comp
      (e_cast.toRingHom.comp ((HomogeneousLocalization.Away.map
        (veroneseGradedHom R n d) (X r₀')).comp e_ring.symm.toRingHom))
  have haway_inv : Proj.awayι 𝒞 (X r₀') hX_r₀' one_pos ≫ e_M.inv =
      Spec.map (ofHom e_ring.symm.toRingHom) ≫
        Proj.awayι (projSpaceGraded R M) (X r₀) (X_mem_projSpaceGraded R M r₀) one_pos := by
    rw [Iso.comp_inv_eq, Category.assoc, he_away, ← Spec.map_comp_assoc]
    have hid : ofHom e_ring.toRingHom ≫ ofHom e_ring.symm.toRingHom = 𝟙 _ :=
      CommRingCat.hom_ext (RingHom.ext fun z ↦ e_ring.symm_apply_apply z)
    rw [hid, Spec.map_id, Category.id_comp]
  refine ⟨φ_ver, ?_, ?_⟩
  · rw [veroneseEmbedding_def, veroneseProjIso_hom, ← Category.assoc,
      awayι_projToVeroneseProj_assoc 𝒜 one_pos hX_l, ← he_cast_away, Category.assoc,
      Category.assoc, Category.assoc,
      Proj.awayι_comp_map_assoc (veroneseGradedHom R n d)
        (HomogeneousIdeal.irrelevant_le_map_of_surjective _ (veroneseGradedHom_surjective R n d))
        one_pos (X r₀') hX_r₀', haway_inv]
    simp only [← Spec.map_comp_assoc]; congr 2
  · let ψ_poly : MvPolynomial (Fin M) R →ₐ[R] MvPolynomial (Fin n) R := aeval fun a ↦
      ∏ b : Fin n, X b ^ TauCeti.veroneseExponent (n + 1) d
        (finCongr hM (r₀.succAbove a)) (l.succAbove b)
    have hcomp : (projSpaceAwayEquiv R n l).toRingHom.comp
        (φ_ver.comp (projSpaceAwayEquiv R M r₀).symm.toRingHom) = ψ_poly.toRingHom := by
      apply MvPolynomial.ringHom_ext
      · intro c
        have hc1 : (projSpaceAwayEquiv R M r₀).symm (MvPolynomial.C c) =
            HomogeneousLocalization.Away.mk (projSpaceGraded R M) (X_mem_projSpaceGraded R M r₀)
              0 (MvPolynomial.C c)
              ((MvPolynomial.mem_homogeneousSubmodule 0 _).mpr (isHomogeneous_C _ c)) := by
          apply (projSpaceAwayEquiv R M r₀).injective
          rw [AlgEquiv.apply_symm_apply, projSpaceAwayEquiv_mk]
          simp_rw [← MvPolynomial.algebraMap_eq]
          exact ((TauCeti.dehomogenize r₀).commutes c).symm
        have hc2 : e_ring.symm ((projSpaceAwayEquiv R M r₀).symm (MvPolynomial.C c)) =
            HomogeneousLocalization.Away.mk 𝒞 hX_r₀' 0 (MvPolynomial.C c)
              ((MvPolynomial.mem_homogeneousSubmodule 0 _).mpr (isHomogeneous_C _ c)) := by
          apply e_ring.injective; rw [AlgEquiv.apply_symm_apply, he_mk, hc1]
          congr 1; exact (MvPolynomial.rename_C _ c).symm
        dsimp only [φ_ver]
        simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, AlgEquiv.coe_toRingEquiv,
          AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
        rw [hc2]
        exact (veronese_away_eval_mk l r₀' hX_l hX_r₀' e_cast he_cast_mk 0 (MvPolynomial.C c)
          ((MvPolynomial.mem_homogeneousSubmodule 0 _).mpr (isHomogeneous_C _ c))).trans <| by
          rw [veronesePolyHom_C]; change TauCeti.dehomogenize l (MvPolynomial.C c) = _
          simp_rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes]
      · intro a
        have hx1 : (projSpaceAwayEquiv R M r₀).symm (X a) =
            HomogeneousLocalization.Away.mk (projSpaceGraded R M) (X_mem_projSpaceGraded R M r₀)
              1 (X (r₀.succAbove a)) (X_mem_projSpaceGraded R M (r₀.succAbove a)) :=
          (projSpaceAwayEquiv_symm_X R M r₀ a).trans
            (projSpaceAwayCoord_def R M r₀ (r₀.succAbove a))
        have hx2 : e_ring.symm ((projSpaceAwayEquiv R M r₀).symm (X a)) =
            HomogeneousLocalization.Away.mk 𝒞 hX_r₀' 1 (X (finCongr hM (r₀.succAbove a)))
              ((MvPolynomial.mem_homogeneousSubmodule 1 _).mpr (isHomogeneous_X R _)) := by
          apply e_ring.injective; rw [AlgEquiv.apply_symm_apply, he_mk, hx1]
          congr 1; rw [MvPolynomial.rename_X, Equiv.symm_apply_apply]
        dsimp only [φ_ver]
        simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, AlgEquiv.coe_toRingEquiv,
          AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
        rw [hx2]
        exact (veronese_away_eval_mk l r₀' hX_l hX_r₀' e_cast he_cast_mk 1
          (X (finCongr hM (r₀.succAbove a)))
          ((MvPolynomial.mem_homogeneousSubmodule 1 _).mpr (isHomogeneous_X R _))).trans <| by
          rw [veronesePolyHom_X, coe_veroneseMonomialElem, aeval_X, map_prod,
            Fin.prod_univ_succAbove _ l]
          simp only [map_pow, TauCeti.dehomogenize_X, Fin.insertNth_apply_same,
            Fin.insertNth_apply_succAbove, one_pow, one_mul]
    exact fun p ↦ RingHom.congr_fun hcomp p

/-- **Veronese chart coordinate formula**: for a Veronese re-embedding
`i_v = i₀ ≫ veroneseEmbedding K n d_v ≫ e_M.inv` (`M + 1 = veroneseDim (n + 1) d_v`), the
preimage of `D₊(X_{r₀})` (`α_{r₀} = d_v · e_{l₀}`) equals `i₀⁻¹ D₊(X_{l₀})`, and on every affine
open `U ≤ i₀⁻¹ D₊(X_{l₀})` each Veronese affine coordinate equals the corresponding monomial in
the original affine coordinates `chartCoordAlgHom i₀ l₀ U _ (X a)`. -/
theorem chartCoordAlgHom_comp_veroneseEmbedding {K : Type} [Field K] {n d_v M : ℕ}
    [NeZero d_v] (hM : M + 1 = TauCeti.veroneseDim (n + 1) d_v)
    {Y : Scheme.{0}} [Y.Over (Spec (.of K))]
    (i₀ : Y ⟶ projSpace K n) [Scheme.Hom.IsOver i₀ (Spec (.of K))]
    (i_v : Y ⟶ projSpace K M) [Scheme.Hom.IsOver i_v (Spec (.of K))]
    (hi_v : i_v ≫ (eqToIso (congrArg
      (fun k ↦ Proj (MvPolynomial.homogeneousSubmodule (Fin k) K)) hM)).hom =
      i₀ ≫ veroneseEmbedding K n d_v) (l₀ : Fin (n + 1)) :
    let r₀' : Fin (TauCeti.veroneseDim (n + 1) d_v) :=
      (TauCeti.veroneseExponentEquiv (n + 1) d_v).symm ⟨Pi.single l₀ d_v, by simp⟩
    let r₀ : Fin (M + 1) := (finCongr hM).symm r₀'
    ∃ hpre : i_v ⁻¹ᵁ Proj.basicOpen (projSpaceGraded K M) (X r₀) =
        i₀ ⁻¹ᵁ Proj.basicOpen (projSpaceGraded K n) (X l₀),
      ∀ (U : Y.Opens) (_ : IsAffineOpen U)
        (hUle : U ≤ i₀ ⁻¹ᵁ Proj.basicOpen (projSpaceGraded K n) (X l₀)) (r : Fin (M + 1)),
        let _ : Algebra K Γ(Y, U) := ((Y.baseRingToStructurePresheaf K).app (op U)).hom.toAlgebra
        chartCoordAlgHom i_v r₀ U (hpre ▸ hUle) (TauCeti.dehomogenize r₀ (X r)) =
          ∏ a : Fin n, (chartCoordAlgHom i₀ l₀ U hUle (X a)) ^
            TauCeti.veroneseExponent (n + 1) d_v (finCongr hM r) (l₀.succAbove a) := by
  intro r₀' r₀
  let 𝒜 := projSpaceGraded K n
  let 𝒞 := MvPolynomial.homogeneousSubmodule (Fin (TauCeti.veroneseDim (n + 1) d_v)) K
  let e : AbelianVariety.projSpace K M ≅ Proj 𝒞 :=
    eqToIso (congrArg (fun k ↦ Proj (MvPolynomial.homogeneousSubmodule (Fin k) K)) hM)
  have hr₀_eq : finCongr hM r₀ = r₀' := Equiv.apply_symm_apply _ r₀'
  have hX_l₀ : (X l₀ : MvPolynomial (Fin (n + 1)) K) ∈ 𝒜 1 := X_mem_projSpaceGraded K n l₀
  have hX_r₀_val : veroneseGradedHom K n d_v (X r₀') = veronesePowElem hX_l₀ d_v := by
    apply Subtype.ext
    rw [veroneseGradedHom_apply, coe_veronesePolyHom_X, coe_veronesePowElem,
      Finset.prod_eq_single l₀
        (fun i _ hi ↦ by simp [r₀', TauCeti.veroneseExponent_veroneseExponentEquiv_symm, hi])
        (fun h ↦ (h (Finset.mem_univ _)).elim)]
    simp [r₀', TauCeti.veroneseExponent_veroneseExponentEquiv_symm]
  obtain ⟨he_pre, _, _, _⟩ := eqToIso_projSpace_awayι (R := K) hM r₀ r₀' hr₀_eq
  have hpre_v : veroneseEmbedding K n d_v ⁻¹ᵁ Proj.basicOpen 𝒞 (X r₀') =
      Proj.basicOpen 𝒜 (X l₀) := by
    rw [veroneseEmbedding_def, Scheme.Hom.comp_preimage, Proj.map_preimage_basicOpen, hX_r₀_val,
      veroneseProjIso_preimage_basicOpen _ one_pos (veronesePowElem_mem_veroneseGrading hX_l₀ d_v),
      coe_veronesePowElem]
    exact TopologicalSpace.Opens.ext <| Set.ext fun x ↦ by
      change X l₀ ^ d_v ∉ x.asHomogeneousIdeal ↔ X l₀ ∉ x.asHomogeneousIdeal
      exact not_congr (x.isPrime.pow_mem_iff_mem d_v (NeZero.pos d_v))
  have hpre : i_v ⁻¹ᵁ Proj.basicOpen (projSpaceGraded K M) (X r₀) =
      i₀ ⁻¹ᵁ Proj.basicOpen 𝒜 (X l₀) := by
    rw [← he_pre, ← Scheme.Hom.comp_preimage, hi_v, Scheme.Hom.comp_preimage, hpre_v]
  refine ⟨hpre, fun U hUaff hUle r ↦ ?_⟩
  let _ : Algebra K Γ(Y, U) := ((Y.baseRingToStructurePresheaf K).app (op U)).hom.toAlgebra
  let ψ_poly : MvPolynomial (Fin M) K →ₐ[K] MvPolynomial (Fin n) K := aeval fun a ↦
    ∏ b : Fin n, X b ^ TauCeti.veroneseExponent (n + 1) d_v
      (finCongr hM (r₀.succAbove a)) (l₀.succAbove b)
  obtain ⟨φ_ver, hφ_geo, hφ_alg⟩ := awayι_veronese_ring (R := K) (d := d_v) hM l₀
  have hspec_chart : (projSpaceChartIso K n l₀).inv ≫ (Proj.basicOpen 𝒜 (X l₀)).ι ≫
        veroneseEmbedding K n d_v ≫ e.inv =
      Spec.map (ofHom ψ_poly.toRingHom) ≫ (projSpaceChartIso K M r₀).inv ≫
        (Proj.basicOpen (projSpaceGraded K M) (X r₀)).ι := by
    rw [projSpaceChartIso_inv_eq, projSpaceChartIso_inv_eq, Category.assoc, Category.assoc,
      Proj.basicOpenIsoSpec_inv_ι_assoc, Proj.basicOpenIsoSpec_inv_ι, hφ_geo,
      ← Spec.map_comp_assoc, ← Spec.map_comp_assoc]
    congr 2; apply CommRingCat.hom_ext; apply RingHom.ext; intro z
    change projSpaceAwayEquiv K n l₀ (φ_ver z) = ψ_poly (projSpaceAwayEquiv K M r₀ z)
    rw [← (projSpaceAwayEquiv K M r₀).symm_apply_apply z]
    simpa only [AlgEquiv.apply_symm_apply] using hφ_alg (projSpaceAwayEquiv K M r₀ z)
  have hspec_φ : Spec.map (ofHom (chartCoordAlgHom i_v r₀ U (hpre ▸ hUle)).toRingHom) =
      Spec.map (ofHom (chartCoordAlgHom i₀ l₀ U hUle).toRingHom) ≫
        Spec.map (ofHom ψ_poly.toRingHom) := by
    rw [← cancel_epi hUaff.isoSpec.hom, ← cancel_mono ((projSpaceChartIso K M r₀).inv ≫
        (Proj.basicOpen (projSpaceGraded K M) (X r₀)).ι), ← Category.assoc,
      SpecMap_chartCoordAlgHom i_v r₀ U hUaff (hpre ▸ hUle), Category.assoc, Category.assoc,
      Iso.hom_inv_id_assoc, Scheme.Hom.resLE_comp_ι,
      show i_v = i₀ ≫ veroneseEmbedding K n d_v ≫ e.inv from by
        rw [← Category.assoc, ← hi_v, Category.assoc, Iso.hom_inv_id, Category.comp_id],
      ← Category.assoc hUaff.isoSpec.hom, SpecMap_chartCoordAlgHom i₀ l₀ U hUaff hUle,
      Category.assoc, Category.assoc, ← hspec_chart, Iso.hom_inv_id_assoc,
      Scheme.Hom.resLE_comp_ι_assoc]
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp] at hspec_φ
  have heval := ConcreteCategory.congr_hom (Spec.map_injective hspec_φ)
    (TauCeti.dehomogenize r₀ (X r))
  change chartCoordAlgHom i_v r₀ U (hpre ▸ hUle) (TauCeti.dehomogenize r₀ (X r)) =
    chartCoordAlgHom i₀ l₀ U hUle (ψ_poly (TauCeti.dehomogenize r₀ (X r))) at heval
  dsimp only; rw [heval]
  by_cases hrr : r = r₀
  · subst hrr; rw [TauCeti.dehomogenize_X, Fin.insertNth_apply_same, map_one, map_one, hr₀_eq]
    symm; refine Finset.prod_eq_one fun a _ ↦ ?_
    simp only [r₀', TauCeti.veroneseExponent_veroneseExponentEquiv_symm,
      Pi.single_eq_of_ne (Fin.succAbove_ne l₀ a), pow_zero]
  · obtain ⟨a, rfl⟩ := Fin.exists_succAbove_eq hrr; simp [TauCeti.dehomogenize_X, ψ_poly]

/-- Base-change naturality of the scheme-theoretic Veronese embedding along `φ : R ⟶ S`. -/
theorem mvPolyBaseChangeProj_veroneseEmbedding {R S : CommRingCat.{0}} (φ : R ⟶ S)
    {n d M : ℕ} [NeZero d] (hM : M + 1 = TauCeti.veroneseDim (n + 1) d) :
    let e_M (T : CommRingCat.{0}) := eqToIso (congrArg
      (fun k ↦ Proj (MvPolynomial.homogeneousSubmodule (Fin k) T)) hM)
    veroneseEmbedding S n d ≫ (e_M S).inv ≫ mvPolyBaseChangeProj φ M =
      mvPolyBaseChangeProj φ n ≫ veroneseEmbedding R n d ≫ (e_M R).inv := by
  intro e_M
  have hcovS : IsOpenCover (fun l : Fin (n + 1) ↦ Proj.basicOpen (projSpaceGraded S n) (X l)) :=
    IsOpenCover.mk (iSup_basicOpen_projSpace_eq_top S n)
  let 𝒰 := (Proj (projSpaceGraded S n)).openCoverOfIsOpenCover _ hcovS
  refine 𝒰.hom_ext _ _ fun (l : Fin (n + 1)) ↦ ?_
  change (Proj.basicOpen (projSpaceGraded S n) (X l)).ι ≫ _ =
    (Proj.basicOpen (projSpaceGraded S n) (X l)).ι ≫ _
  rw [← cancel_epi (projSpaceChartIso S n l).inv, projSpaceChartIso_inv_eq, Category.assoc,
    Category.assoc, Proj.basicOpenIsoSpec_inv_ι_assoc, Proj.basicOpenIsoSpec_inv_ι_assoc]
  congr 1
  obtain ⟨φ_S, hφS_geo, hφS_alg⟩ := awayι_veronese_ring (R := S) hM l
  obtain ⟨φ_R, hφR_geo, hφR_alg⟩ := awayι_veronese_ring (R := R) hM l
  let r₀' : Fin (TauCeti.veroneseDim (n + 1) d) :=
    (TauCeti.veroneseExponentEquiv (n + 1) d).symm ⟨Pi.single l d, Fintype.sum_pi_single' l d⟩
  let r₀ : Fin (M + 1) := (finCongr hM).symm r₀'
  obtain ⟨ψ_M, hψM_geo, hψM_alg⟩ := awayι_mvPolyBaseChange φ M r₀
  obtain ⟨ψ_n, hψn_geo, hψn_alg⟩ := awayι_mvPolyBaseChange φ n l
  dsimp only [e_M]
  rw [← Category.assoc (veroneseEmbedding S n d),
    ← Category.assoc _ (veroneseEmbedding S n d ≫ _), hφS_geo, Category.assoc, hψM_geo,
    ← Category.assoc _ (mvPolyBaseChangeProj φ n), hψn_geo, Category.assoc, hφR_geo,
    ← Spec.map_comp_assoc, ← Spec.map_comp_assoc]
  congr 2; apply CommRingCat.hom_ext; apply RingHom.ext; intro z
  apply (projSpaceAwayEquiv S n l).injective; set p := projSpaceAwayEquiv R M r₀ z
  rw [(AlgEquiv.symm_apply_apply (projSpaceAwayEquiv R M r₀) z).symm]
  change projSpaceAwayEquiv S n l (φ_S (ψ_M ((projSpaceAwayEquiv R M r₀).symm p))) =
    projSpaceAwayEquiv S n l (ψ_n (φ_R ((projSpaceAwayEquiv R M r₀).symm p)))
  have h1 : ψ_M ((projSpaceAwayEquiv R M r₀).symm p) =
      (projSpaceAwayEquiv S M r₀).symm (MvPolynomial.map φ.hom p) :=
    (projSpaceAwayEquiv S M r₀).injective <| by rw [AlgEquiv.apply_symm_apply, hψM_alg]
  have h2 : φ_R ((projSpaceAwayEquiv R M r₀).symm p) =
      (projSpaceAwayEquiv R n l).symm (aeval (fun a : Fin M ↦
        ∏ b : Fin n, X b ^ TauCeti.veroneseExponent (n + 1) d
          (finCongr hM (r₀.succAbove a)) (l.succAbove b)) p) :=
    (projSpaceAwayEquiv R n l).injective <| by rw [AlgEquiv.apply_symm_apply, hφR_alg]
  rw [h1, hφS_alg, h2, hψn_alg]
  change ((aeval _).toRingHom.comp (MvPolynomial.map φ.hom)) p =
    ((MvPolynomial.map φ.hom).comp (aeval _).toRingHom) p
  exact RingHom.congr_fun (MvPolynomial.ringHom_ext (fun c ↦ by simp [MvPolynomial.algebraMap_eq])
    (fun a ↦ by simp [map_prod, map_pow, r₀, r₀'])) p

/-- Compatibility of `baseChangeProjEmb` with the Veronese re-embedding. -/
theorem baseChangeProjEmb_veronese {R S : CommRingCat.{0}} (φ : R ⟶ S) {n d M : ℕ}
    [NeZero d] (hM : M + 1 = TauCeti.veroneseDim (n + 1) d) {Y : Over (Spec R)}
    (i₀ : Y.left ⟶ Proj (projSpaceGraded R n))
    (hi₀ : i₀ ≫ Proj.toSpecCoeff (projSpaceGraded R n) = Y.hom) :
    let e_M (T : CommRingCat.{0}) := eqToIso (congrArg
      (fun k ↦ Proj (MvPolynomial.homogeneousSubmodule (Fin k) T)) hM)
    let i_v : Y.left ⟶ Proj (projSpaceGraded R M) := i₀ ≫ veroneseEmbedding R n d ≫ (e_M R).inv
    have hi_v : i_v ≫ Proj.toSpecCoeff (projSpaceGraded R M) = Y.hom := by
      rw [Category.assoc, Category.assoc, eqToIso_projSpace_toSpecCoeff hM,
        veroneseEmbedding_toSpecCoeff, hi₀]
    baseChangeProjEmb φ i_v hi_v ≫ (e_M S).hom =
      baseChangeProjEmb φ i₀ hi₀ ≫ veroneseEmbedding S n d := by
  intro e_M i_v hi_v
  rw [← Iso.eq_comp_inv]
  apply (isPullback_mvPolyBaseChange φ M).hom_ext
  · rw [Category.assoc, Category.assoc, mvPolyBaseChangeProj_veroneseEmbedding φ hM,
      ← (isPullback_baseChangeProjEmb φ i_v hi_v).w,
      ← Category.assoc (baseChangeProjEmb φ i₀ hi₀),
      ← (isPullback_baseChangeProjEmb φ i₀ hi₀).w, Category.assoc]
  · rw [baseChangeProjEmb_toSpecCoeff, Category.assoc, Category.assoc,
      eqToIso_projSpace_toSpecCoeff hM, veroneseEmbedding_toSpecCoeff,
      baseChangeProjEmb_toSpecCoeff]

end VeroneseCharts

/-! ### Local Smooth Locus, Transition Invariance, and Homogeneous Point Criteria -/
section LocalChartCriteria

private lemma local_coords_at_ker_eval {K A : Type} [Field K] [CommRing A] [Algebra K A] {d : ℕ}
    [Algebra.SmoothOfRelativeDimension d K A] (t : Fin d → A)
    (b_A : Module.Basis (Fin d) A Ω[A⁄K]) (hb_A : ∀ u, b_A u = KaehlerDifferential.D K A (t u))
    (ev : A →ₐ[K] K) :
    let m := RingHom.ker ev.toRingHom
    have _ : m.IsMaximal := RingHom.ker_isMaximal_of_surjective _ fun c ↦
      ⟨algebraMap K A c, ev.commutes c⟩
    let B := Localization.AtPrime m
    let b_B := TauCeti.kaehlerBasisOfFormallyEtale K A B b_A
    let D : Fin d → Derivation K A A := fun u ↦ (b_A.coord u).compDer (KaehlerDifferential.D K A)
    let D_B : Fin d → Derivation K B B :=
      fun u ↦ (b_B.coord u).compDer (KaehlerDifferential.D K B)
    let x_c : Fin d → B := fun u ↦ algebraMap A B (t u - algebraMap K A (ev (t u)))
    maximalIdeal B = Ideal.span (Set.range x_c) ∧
      (∀ u w, D_B u (x_c w) = if u = w then 1 else 0) ∧
      (∀ u a, D_B u (algebraMap A B a) = algebraMap A B (D u a)) ∧
      (∀ g : A, algebraMap A B g ∈ maximalIdeal B ^ 2 ↔ ev g = 0 ∧ ∀ u, ev (D u g) = 0) ∧
      ∃ e_res : ResidueField B ≃ₐ[K] K,
        ∀ a : A, e_res (residue B (algebraMap A B a)) = ev a := by
  classical
  intro m _ B b_B D D_B x_c
  have _ : Algebra.Smooth K A := Algebra.SmoothOfRelativeDimension.smooth d (R := K)
  have _ : Algebra.FiniteType K A := inferInstance
  have _ : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing K A
  have _ : IsNoetherianRing B := IsLocalization.isNoetherianRing m.primeCompl B inferInstance
  have hev_u (s : m.primeCompl) : IsUnit (ev.toRingHom s.1) :=
    isUnit_iff_ne_zero.mpr fun h0 ↦ s.2 (RingHom.mem_ker.mpr h0)
  let ev_B : B →ₐ[K] K := { IsLocalization.lift (M := m.primeCompl) (g := ev.toRingHom) hev_u with
    commutes' := fun c ↦ (IsLocalization.lift_eq hev_u _).trans (ev.commutes c) }
  have hev_B_alg (a : A) : ev_B (algebraMap A B a) = ev a := IsLocalization.lift_eq hev_u a
  have hker_evB : RingHom.ker ev_B.toRingHom = maximalIdeal B := by
    ext z; obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective m.primeCompl z
    rw [RingHom.mem_ker, IsLocalization.AtPrime.mk'_mem_maximal_iff B m a s]
    have hspec := congrArg ev_B (IsLocalization.mk'_spec B a s)
    rw [map_mul, hev_B_alg, hev_B_alg] at hspec
    have hs0 : ev s.1 ≠ 0 := fun h0 ↦ s.2 (RingHom.mem_ker.mpr h0)
    change ev_B (IsLocalization.mk' B a s) = 0 ↔ ev a = 0
    exact ⟨fun h ↦ by rw [h, zero_mul] at hspec; exact hspec.symm,
      fun h ↦ (mul_eq_zero.mp (hspec.trans h)).resolve_right hs0⟩
  let e_res : ResidueField B ≃ₐ[K] K := AlgEquiv.ofBijective
    (Ideal.Quotient.liftₐ (maximalIdeal B) ev_B fun _ h ↦ RingHom.mem_ker.mp (hker_evB.symm ▸ h))
    ⟨RingHom.injective _, fun c ↦ ⟨residue B (algebraMap K B c), ev_B.commutes c⟩⟩
  have _ : Algebra.FormallyEtale K (ResidueField B) := Algebra.FormallyEtale.of_equiv e_res.symm
  obtain ⟨y, b_y, hy_gen, hby⟩ :=
    TauCeti.exists_coordinates (K := K) (Q := B) (maximalIdeal B).fg_of_isNoetherianRing b_B
  let D_y : Fin d → Derivation K B B := fun u ↦ (b_y.coord u).compDer (KaehlerDifferential.D K B)
  have hDy : ∀ u w, D_y u (y w) = if u = w then 1 else 0 := (dual_derivations_comm y b_y hby).1
  have hDB_alg (u : Fin d) (a : A) : D_B u (algebraMap A B a) = algebraMap A B (D u a) := by
    change b_B.repr (KaehlerDifferential.D K B (algebraMap A B a)) u = _
    rw [← KaehlerDifferential.map_D K K A B, TauCeti.kaehlerBasisOfFormallyEtale_repr_map]; rfl
  have hx_mem (u : Fin d) : x_c u ∈ maximalIdeal B := by
    rw [← hker_evB, RingHom.mem_ker]; change ev_B _ = 0
    rw [hev_B_alg, map_sub, ev.commutes, Algebra.algebraMap_self, RingHom.id_apply, sub_self]
  have hDx_eq (u : Fin d) : KaehlerDifferential.D K B (x_c u) = b_B u := by
    dsimp only [x_c]; rw [map_sub, map_sub, ← IsScalarTower.algebraMap_apply K A B,
      Derivation.map_algebraMap, sub_zero, ← KaehlerDifferential.map_D K K A B, ← hb_A u]
    apply b_B.repr.injective; ext w
    rw [TauCeti.kaehlerBasisOfFormallyEtale_repr_map, b_A.repr_self, b_B.repr_self,
      Finsupp.single_apply, Finsupp.single_apply]
    by_cases h : u = w <;> simp [h]
  have hDB_x (u w : Fin d) : D_B u (x_c w) = if u = w then 1 else 0 := by
    change b_B.repr (KaehlerDifferential.D K B (x_c w)) u = _
    rw [hDx_eq w, b_B.repr_self, Finsupp.single_apply]; by_cases h : u = w <;> simp [h, eq_comm]
  have hspan_top : Submodule.span (ResidueField B)
      (Set.range fun w u ↦ residue B (D_y u (x_c w))) = ⊤ := by
    rw [eq_top_iff]; intro v _
    let M_ch : Matrix (Fin d) (Fin d) B := b_y.toMatrix b_B
    have hMinv : IsUnit M_ch.det := isUnit_iff_exists_inv.mpr ⟨(b_B.toMatrix b_y).det, by
      rw [← Matrix.det_mul, b_y.toMatrix_mul_toMatrix_flip b_B, Matrix.det_one]⟩
    let M_res := M_ch.map (residue B)
    have hMres_u : IsUnit M_res.det := by
      dsimp only [M_res]; rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]
      exact hMinv.map (residue B)
    let c := M_res⁻¹.mulVec v
    have hcv : M_res.mulVec c = v := by
      dsimp only [c]; rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hMres_u, Matrix.one_mulVec]
    rw [show v = ∑ w : Fin d, c w • fun u ↦ residue B (D_y u (x_c w)) from by
      ext u; rw [← hcv]; simp only [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul, M_res, M_ch, Matrix.map_apply, Module.Basis.toMatrix_apply, D_y]
      exact Finset.sum_congr rfl fun w _ ↦ by
        rw [mul_comm]; congr 2
        change b_y.repr (b_B w) u = b_y.repr (KaehlerDifferential.D K B _) u; rw [hDx_eq w]]
    exact Submodule.sum_mem _ fun w _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨w, rfl⟩)
  have hx_gen := TauCeti.maximalIdeal_eq_span_range_of_span_eq_top hy_gen hDy hx_mem hspan_top
  refine ⟨hx_gen, hDB_x, hDB_alg, fun g ↦ ⟨fun hsq ↦ ?_, fun ⟨hg0, hDg⟩ ↦ ?_⟩,
    e_res, fun a ↦ hev_B_alg a⟩
  · have hgm : algebraMap A B g ∈ maximalIdeal B := Ideal.pow_le_self two_ne_zero hsq
    refine ⟨(IsLocalization.AtPrime.to_map_mem_maximal_iff B m g).mp hgm, fun u ↦ ?_⟩
    have hu := (TauCeti.mem_maximalIdeal_sq_iff_forall_apply_mem hx_gen hDB_x hgm).mp hsq u
    rw [hDB_alg u g] at hu; exact (IsLocalization.AtPrime.to_map_mem_maximal_iff B m (D u g)).mp hu
  · have hgm : algebraMap A B g ∈ maximalIdeal B :=
      (IsLocalization.AtPrime.to_map_mem_maximal_iff B m g).mpr hg0
    exact (TauCeti.mem_maximalIdeal_sq_iff_forall_apply_mem hx_gen hDB_x hgm).mpr fun u ↦ by
      rw [hDB_alg u g]
      exact (IsLocalization.AtPrime.to_map_mem_maximal_iff B m (D u g)).mpr (hDg u)

/-- Local smooth-locus, singularity, and ODP maximality criteria on a smooth affine chart
`U ≤ i_Y⁻¹ D₊(X_l)` of a smooth `K`-scheme over an algebraically closed field `K`. -/
theorem hypersurface_chart_smoothLocus_criteria {K : Type} [Field K] [IsAlgClosed K]
    {N d : ℕ} {Y : Scheme.{0}} [Y.Over (Spec (.of K))] [LocallyOfFiniteType (Y ↘ Spec (.of K))]
    (i_Y : Y ⟶ projSpace K N) [i_Y.IsOver (Spec (.of K))] (l : Fin (N + 1)) (U : Y.Opens)
    (hUaff : IsAffineOpen U) (hUle : U ≤ i_Y ⁻¹ᵁ Proj.basicOpen (projSpaceGraded K N) (X l))
    (H : Fin (N + 1) → K)
    (hsmU : let _ : Algebra K Γ(Y, U) :=
        ((Y.baseRingToStructurePresheaf K).app (op U)).hom.toAlgebra
      Algebra.SmoothOfRelativeDimension d K Γ(Y, U))
    (hdomU : IsDomain Γ(Y, U)) (t : Fin d → Γ(Y, U))
    (b_A : let _ : Algebra K Γ(Y, U) :=
        ((Y.baseRingToStructurePresheaf K).app (op U)).hom.toAlgebra
      Module.Basis (Fin d) Γ(Y, U) Ω[Γ(Y, U)⁄K])
    (hb_A : let _ : Algebra K Γ(Y, U) :=
        ((Y.baseRingToStructurePresheaf K).app (op U)).hom.toAlgebra
      ∀ u, b_A u = KaehlerDifferential.D K Γ(Y, U) (t u)) :
    let _ : Algebra K Γ(Y, U) := ((Y.baseRingToStructurePresheaf K).app (op U)).hom.toAlgebra
    let A := Γ(Y, U)
    let D : Fin d → Derivation K A A := fun u ↦ (b_A.coord u).compDer (KaehlerDifferential.D K A)
    let f : A := (chartCoordAlgHom i_Y l U hUle) (TauCeti.dehomogenize l (linearFormPoly H))
    let j := homogIdealSliceProj i_Y (linearHomogIdeal H)
    let _ : LocallyOfFiniteType (j ≫ (Y ↘ Spec (.of K))) := inferInstance
    let _ : LocallyOfFinitePresentation (j ≫ (Y ↘ Spec (.of K))) := inferInstance
    (∀ (x : homogIdealSlice i_Y (linearHomogIdeal H)) (hxU : j x ∈ U) (u : Fin d),
      D u f ∉ (hUaff.primeIdealOf ⟨j x, hxU⟩).asIdeal →
      x ∈ (j ≫ (Y ↘ Spec (.of K))).smoothLocus) ∧
    (∀ (ev : A →ₐ[K] K), f ≠ 0 → ev f = 0 → (∀ u, ev (D u f) = 0) →
      ∃ (x : homogIdealSlice i_Y (linearHomogIdeal H)) (hxU : j x ∈ U),
        (hUaff.primeIdealOf ⟨j x, hxU⟩).asIdeal = RingHom.ker ev.toRingHom ∧
        x ∉ (j ≫ (Y ↘ Spec (.of K))).smoothLocus) ∧
    (∀ (Q m : Ideal A) [Q.IsPrime] [m.IsMaximal] (ev : A →ₐ[K] K),
      f ∈ Q → (∀ u, D u f ∈ Q) → Q ≤ m → RingHom.ker ev.toRingHom = m →
      (Matrix.of fun u w : Fin d ↦ ev (D u (D w f))).det ≠ 0 → Q = m) := by
  classical
  let _ : Algebra K Γ(Y, U) := ((Y.baseRingToStructurePresheaf K).app (op U)).hom.toAlgebra
  let A := Γ(Y, U); let D : Fin d → Derivation K A A :=
    fun u ↦ (b_A.coord u).compDer (KaehlerDifferential.D K A)
  let f : A := (chartCoordAlgHom i_Y l U hUle) (TauCeti.dehomogenize l (linearFormPoly H))
  let j := homogIdealSliceProj i_Y (linearHomogIdeal H)
  let X_H := homogIdealSlice i_Y (linearHomogIdeal H)
  have _ : IsClosedImmersion j := inferInstanceAs (IsClosedImmersion (pullback.fst _ _))
  let _ : X_H.Over (Spec (.of K)) := ⟨j ≫ (Y ↘ Spec (.of K))⟩
  have _ : LocallyOfFiniteType (X_H ↘ Spec (.of K)) :=
    MorphismProperty.comp_mem _ _ _ inferInstance inferInstance
  have _ : Algebra.Smooth K A := Algebra.SmoothOfRelativeDimension.smooth d (R := K)
  have _ : IsRegularRing A := TauCeti.IsRegularRing.of_smooth (R := K) (S := A)
  have _ : Algebra.FiniteType K A := inferInstance
  have _ : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing K A
  obtain ⟨e, he⟩ := linearSlice_chart_iso i_Y H l U hUaff hUle
  have hstalk_iff (x : X_H) (hxU : j x ∈ U) :
      x ∈ (j ≫ (Y ↘ Spec (.of K))).smoothLocus ↔
        have _ : (e.hom (⟨x, hxU⟩ : (j ⁻¹ᵁ U : Scheme.{0}))).asIdeal.IsPrime :=
          (e.hom (⟨x, hxU⟩ : (j ⁻¹ᵁ U : Scheme.{0}))).isPrime
        IsRegularLocalRing (Localization.AtPrime
          (e.hom (⟨x, hxU⟩ : (j ⁻¹ᵁ U : Scheme.{0}))).asIdeal) := by
    let xU : (j ⁻¹ᵁ U : Scheme.{0}) := ⟨x, hxU⟩
    have _ : (e.hom xU).asIdeal.IsPrime := (e.hom xU).isPrime
    let eqv : X_H.presheaf.stalk x ≃+* Localization.AtPrime (e.hom xU).asIdeal :=
      ((asIso ((j ⁻¹ᵁ U).ι.stalkMap xU)).commRingCatIsoToRingEquiv).trans
        (((asIso (e.hom.stalkMap xU)).symm.commRingCatIsoToRingEquiv).trans
          (Spec.stalkIso (.of (A ⧸ Ideal.span {f})) (e.hom xU)).commRingCatIsoToRingEquiv)
    exact (mem_smoothLocus_iff_isRegularLocalRing_stalk (Y := X_H) x).trans
      ⟨fun _ ↦ IsRegularLocalRing.of_ringEquiv eqv,
       fun _ ↦ IsRegularLocalRing.of_ringEquiv eqv.symm⟩
  have hcomap_eq (x : X_H) (hxU : j x ∈ U) :
      (e.hom (⟨x, hxU⟩ : (j ⁻¹ᵁ U : Scheme.{0}))).asIdeal.comap
        (Ideal.Quotient.mk (Ideal.span {f})) = (hUaff.primeIdealOf ⟨j x, hxU⟩).asIdeal := by
    let xU : (j ⁻¹ᵁ U : Scheme.{0}) := ⟨x, hxU⟩
    have hpt : Spec.map (ofHom (Ideal.Quotient.mk (Ideal.span {f}))) (e.hom xU) =
        hUaff.primeIdealOf ⟨j x, hxU⟩ := by
      change (e.hom ≫ Spec.map (ofHom (Ideal.Quotient.mk (Ideal.span {f})))) xU = _
      rw [he, Scheme.Hom.comp_apply]; congr 1; apply Subtype.ext
      change ((j ∣_ U) ≫ U.ι) xU = j x; rw [morphismRestrict_ι]; rfl
    exact congrArg PrimeSpectrum.asIdeal hpt
  refine ⟨fun x hxU u hDu ↦ ?_, fun ev hf0 hev_f hev_Df ↦ ?_,
    fun Q m hQp hQm ev hfQ hDfQ hQm_le hker hHess ↦ ?_⟩
  · let xU : (j ⁻¹ᵁ U : Scheme.{0}) := ⟨x, hxU⟩
    have _ : (e.hom xU).asIdeal.IsPrime := (e.hom xU).isPrime
    refine (hstalk_iff x hxU).mpr ?_
    have _ : IsRegularLocalRing (Localization.AtPrime
        ((e.hom xU).asIdeal.comap (Ideal.Quotient.mk (Ideal.span {f})))) :=
      IsRegularRing.isRegularLocalRing_localization _
    exact (e.hom xU).asIdeal.isRegularLocalRing_localization_of_derivation_notMem
      (D := D u) (hcomap_eq x hxU ▸ hDu)
  · let m := RingHom.ker ev.toRingHom
    have _ : m.IsMaximal := RingHom.ker_isMaximal_of_surjective _ fun c ↦
      ⟨algebraMap K A c, ev.commutes c⟩
    have hf_m : f ∈ m := RingHom.mem_ker.mpr hev_f
    have hker_le : RingHom.ker (Ideal.Quotient.mk (Ideal.span {f})) ≤ m := by
      rw [Ideal.mk_ker, Ideal.span_singleton_le_iff_mem]; exact hf_m
    let P : Ideal (A ⧸ Ideal.span {f}) := m.map (Ideal.Quotient.mk (Ideal.span {f}))
    have hP_prime : P.IsPrime :=
      Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective hker_le
    let z : Spec (.of (A ⧸ Ideal.span {f})) := ⟨P, hP_prime⟩
    let xU : (j ⁻¹ᵁ U : Scheme.{0}) := e.inv z; let x : X_H := (j ⁻¹ᵁ U).ι xU
    have hxU : j x ∈ U := xU.2; let xU' : (j ⁻¹ᵁ U : Scheme.{0}) := ⟨x, hxU⟩
    have _ : (e.hom xU').asIdeal.IsPrime := (e.hom xU').isPrime
    have hx_comap : (hUaff.primeIdealOf ⟨j x, hxU⟩).asIdeal = m := by
      rw [← hcomap_eq x hxU]
      have hez : e.hom xU' = z := by
        change (e.inv ≫ e.hom) z = z; rw [Iso.inv_hom_id]; rfl
      rw [hez]; exact (Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective m).trans
        (sup_eq_left.mpr hker_le)
    refine ⟨x, hxU, hx_comap, fun hsm ↦ ?_⟩
    have hsm' := (hstalk_iff x hxU).mp hsm
    let B := Localization.AtPrime m
    have _ : IsRegularLocalRing B := IsRegularRing.isRegularLocalRing_localization m
    obtain ⟨_, _, _, hsq_iff, _, _⟩ := local_coords_at_ker_eval t b_A hb_A ev
    have hP_comap : (e.hom xU').asIdeal.comap (Ideal.Quotient.mk (Ideal.span {f})) = m :=
      (hcomap_eq x hxU).trans hx_comap
    obtain ⟨e_loc⟩ := locQuotientEquivAtPrime f (e.hom xU').asIdeal
    have _ : IsRegularLocalRing (Localization.AtPrime (e.hom xU').asIdeal) := hsm'
    let e_m := Localization.localRingEquiv m
      ((e.hom xU').asIdeal.comap (Ideal.Quotient.mk (Ideal.span {f})))
      (RingEquiv.refl A) hP_comap.symm
    let e_q : (B ⧸ Ideal.span {algebraMap A B f}) ≃+* Localization.AtPrime (e.hom xU').asIdeal :=
      (Ideal.quotientEquiv _ _ e_m (by
        rw [Ideal.map_span, Set.image_singleton]; congr 1
        exact Set.singleton_eq_singleton_iff.mpr (Localization.localRingHom_to_map m
          ((e.hom xU').asIdeal.comap (Ideal.Quotient.mk (Ideal.span {f})))
          (RingHom.id A) hP_comap.symm f).symm)).trans e_loc.toRingEquiv
    have hreg_q : IsRegularLocalRing (B ⧸ Ideal.span {algebraMap A B f}) :=
      IsRegularLocalRing.of_ringEquiv e_q.symm
    have hfB_ne0 : algebraMap A B f ≠ 0 := fun h0 ↦ hf0 <|
      IsLocalization.injective B (Ideal.primeCompl_le_nonZeroDivisors m)
        (h0.trans (map_zero _).symm)
    have hfB_mem : algebraMap A B f ∈ maximalIdeal B :=
      (IsLocalization.AtPrime.to_map_mem_maximal_iff B m f).mpr hf_m
    exact ((TauCeti.IsRegularLocalRing.quotient_span_singleton_iff hfB_mem hfB_ne0).mp
      hreg_q) ((hsq_iff f).mpr ⟨hev_f, hev_Df⟩)
  · subst hker
    let B := Localization.AtPrime (RingHom.ker ev.toRingHom)
    obtain ⟨hx_gen, hDB_x, hDB_alg, hsq_iff, e_res, he_res⟩ :=
      local_coords_at_ker_eval t b_A hb_A ev
    let b_B := TauCeti.kaehlerBasisOfFormallyEtale K A B b_A
    let D_B : Fin d → Derivation K B B := fun u ↦ (b_B.coord u).compDer (KaehlerDifferential.D K B)
    have hfB_sq : algebraMap A B f ∈ maximalIdeal B ^ 2 :=
      (hsq_iff f).mpr ⟨hQm_le hfQ, fun u ↦ hQm_le (hDfQ u)⟩
    have hdet_u : IsUnit (TauCeti.hessian D_B (algebraMap A B f)).det := by
      rw [← residue_ne_zero_iff_isUnit]; intro h0; apply hHess
      have h1 := congrArg e_res h0; rw [map_zero] at h1
      change (e_res.toRingHom.comp (residue B)) (TauCeti.hessian D_B (algebraMap A B f)).det = 0
        at h1
      rw [RingHom.map_det, RingHom.mapMatrix_apply] at h1
      convert h1 using 2; ext u w
      simp only [Matrix.of_apply, Matrix.map_apply, RingHom.comp_apply, TauCeti.hessian_apply]
      change ev (D u (D w f)) = e_res (residue B (D_B u (D_B w (algebraMap A B f))))
      rw [hDB_alg w f, hDB_alg u (D w f), he_res]
    have hjac := (TauCeti.span_range_apply_sup_span_singleton_eq_maximalIdeal_iff hx_gen hDB_x).mpr
      ⟨hfB_sq, hdet_u⟩
    have hcomap_max : (maximalIdeal B).comap (algebraMap A B) = RingHom.ker ev.toRingHom :=
      Ideal.ext fun a ↦ IsLocalization.AtPrime.to_map_mem_maximal_iff B _ a
    have hQmap_eq : Q.map (algebraMap A B) = maximalIdeal B := by
      refine le_antisymm (Ideal.map_le_iff_le_comap.mpr (by rwa [hcomap_max])) ?_
      rw [← hjac]; refine sup_le (Ideal.span_le.mpr ?_)
        ((Ideal.span_singleton_le_iff_mem _).mpr (Ideal.mem_map_of_mem _ hfQ))
      rintro _ ⟨u, rfl⟩; change D_B u (algebraMap A B f) ∈ Ideal.map (algebraMap A B) Q
      rw [hDB_alg u f]; exact Ideal.mem_map_of_mem _ (hDfQ u)
    have hcomap_Q : (Q.map (algebraMap A B)).comap (algebraMap A B) = Q := by
      refine le_antisymm (fun a ha ↦ ?_) Ideal.le_comap_map
      rw [Ideal.mem_comap,
        IsLocalization.mem_map_algebraMap_iff (RingHom.ker ev.toRingHom).primeCompl B] at ha
      obtain ⟨⟨⟨q_r, hq⟩, ⟨s, hs⟩⟩, hmul⟩ := ha
      have hsub : algebraMap A B (a * s - q_r) = 0 := by rw [map_sub, map_mul, hmul, sub_self]
      obtain ⟨⟨t_r, ht⟩, hts⟩ :=
        (IsLocalization.map_eq_zero_iff (RingHom.ker ev.toRingHom).primeCompl B _).mp hsub
      have htq : t_r * (a * s) ∈ Q := by
        rw [show t_r * (a * s) = t_r * q_r from sub_eq_zero.mp (by rw [← mul_sub]; exact hts)]
        exact Q.mul_mem_left t_r hq
      have has : a * s ∈ Q := (hQp.mem_or_mem htq).resolve_left fun htQ ↦ ht (hQm_le htQ)
      exact (hQp.mem_or_mem has).resolve_right fun hsQ ↦ hs (hQm_le hsQ)
    calc Q = (Q.map (algebraMap A B)).comap (algebraMap A B) := hcomap_Q.symm
      _ = (maximalIdeal B).comap (algebraMap A B) := by rw [hQmap_eq]
      _ = RingHom.ker ev.toRingHom := hcomap_max

/-- Intrinsic invariance of order-`≥ 2` vanishing of a hyperplane linear form `H` across two
étale-framed affine charts `U₁ ≤ i_v⁻¹ D₊(X_{l₁})` and `U₂ ≤ i_v⁻¹ D₊(X_{l₂})` overlapping at a
closed `K`-point `x ∈ U₁ ⊓ U₂`. -/
theorem chart_transition_vanish_ord2_iff {K : Type} [Field K] {M d : ℕ} {Z : Scheme.{0}}
    [Z.Over (Spec (.of K))] (i_v : Z ⟶ projSpace K M) [IsClosedImmersion i_v]
    [i_v.IsOver (Spec (.of K))] {l₁ l₂ : Fin (M + 1)} {U₁ U₂ : Z.Opens}
    (hU₁ : IsAffineOpen U₁) (hU₂ : IsAffineOpen U₂)
    (hU₁_le : U₁ ≤ i_v ⁻¹ᵁ Proj.basicOpen (projSpaceGraded K M) (X l₁))
    (hU₂_le : U₂ ≤ i_v ⁻¹ᵁ Proj.basicOpen (projSpaceGraded K M) (X l₂))
    (hsm₁ : let _ : Algebra K Γ(Z, U₁) :=
        ((Z.baseRingToStructurePresheaf K).app (op U₁)).hom.toAlgebra
      Algebra.SmoothOfRelativeDimension d K Γ(Z, U₁))
    (hsm₂ : let _ : Algebra K Γ(Z, U₂) :=
        ((Z.baseRingToStructurePresheaf K).app (op U₂)).hom.toAlgebra
      Algebra.SmoothOfRelativeDimension d K Γ(Z, U₂))
    (t₁ : Fin d → Γ(Z, U₁))
    (b₁ : let _ : Algebra K Γ(Z, U₁) :=
        ((Z.baseRingToStructurePresheaf K).app (op U₁)).hom.toAlgebra
      Module.Basis (Fin d) Γ(Z, U₁) Ω[Γ(Z, U₁)⁄K])
    (hb₁ : let _ : Algebra K Γ(Z, U₁) :=
        ((Z.baseRingToStructurePresheaf K).app (op U₁)).hom.toAlgebra
      ∀ u, b₁ u = KaehlerDifferential.D K Γ(Z, U₁) (t₁ u))
    (t₂ : Fin d → Γ(Z, U₂))
    (b₂ : let _ : Algebra K Γ(Z, U₂) :=
        ((Z.baseRingToStructurePresheaf K).app (op U₂)).hom.toAlgebra
      Module.Basis (Fin d) Γ(Z, U₂) Ω[Γ(Z, U₂)⁄K])
    (hb₂ : let _ : Algebra K Γ(Z, U₂) :=
        ((Z.baseRingToStructurePresheaf K).app (op U₂)).hom.toAlgebra
      ∀ u, b₂ u = KaehlerDifferential.D K Γ(Z, U₂) (t₂ u))
    {x : Z} (hx₁ : x ∈ U₁) (hx₂ : x ∈ U₂)
    (ev₁ : let _ : Algebra K Γ(Z, U₁) :=
        ((Z.baseRingToStructurePresheaf K).app (op U₁)).hom.toAlgebra
      Γ(Z, U₁) →ₐ[K] K)
    (ev₂ : let _ : Algebra K Γ(Z, U₂) :=
        ((Z.baseRingToStructurePresheaf K).app (op U₂)).hom.toAlgebra
      Γ(Z, U₂) →ₐ[K] K)
    (hker₁ : let _ : Algebra K Γ(Z, U₁) :=
        ((Z.baseRingToStructurePresheaf K).app (op U₁)).hom.toAlgebra
      RingHom.ker ev₁.toRingHom = (hU₁.primeIdealOf ⟨x, hx₁⟩).asIdeal)
    (hker₂ : let _ : Algebra K Γ(Z, U₂) :=
        ((Z.baseRingToStructurePresheaf K).app (op U₂)).hom.toAlgebra
      RingHom.ker ev₂.toRingHom = (hU₂.primeIdealOf ⟨x, hx₂⟩).asIdeal)
    (H : Fin (M + 1) → K) :
    let _ : Algebra K Γ(Z, U₁) := ((Z.baseRingToStructurePresheaf K).app (op U₁)).hom.toAlgebra
    let _ : Algebra K Γ(Z, U₂) := ((Z.baseRingToStructurePresheaf K).app (op U₂)).hom.toAlgebra
    let D₁ : Fin d → Derivation K Γ(Z, U₁) Γ(Z, U₁) :=
      fun u ↦ (b₁.coord u).compDer (KaehlerDifferential.D K Γ(Z, U₁))
    let D₂ : Fin d → Derivation K Γ(Z, U₂) Γ(Z, U₂) :=
      fun u ↦ (b₂.coord u).compDer (KaehlerDifferential.D K Γ(Z, U₂))
    let f₁ := chartCoordAlgHom i_v l₁ U₁ hU₁_le (TauCeti.dehomogenize l₁ (linearFormPoly H))
    let f₂ := chartCoordAlgHom i_v l₂ U₂ hU₂_le (TauCeti.dehomogenize l₂ (linearFormPoly H))
    (ev₁ f₁ = 0 ∧ ∀ u, ev₁ (D₁ u f₁) = 0) ↔ (ev₂ f₂ = 0 ∧ ∀ u, ev₂ (D₂ u f₂) = 0) := by
  dsimp only
  let _ : Algebra K Γ(Z, U₁) := ((Z.baseRingToStructurePresheaf K).app (op U₁)).hom.toAlgebra
  let _ : Algebra K Γ(Z, U₂) := ((Z.baseRingToStructurePresheaf K).app (op U₂)).hom.toAlgebra
  let f₁ := chartCoordAlgHom i_v l₁ U₁ hU₁_le (TauCeti.dehomogenize l₁ (linearFormPoly H))
  let f₂ := chartCoordAlgHom i_v l₂ U₂ hU₂_le (TauCeti.dehomogenize l₂ (linearFormPoly H))
  rw [← (local_coords_at_ker_eval t₁ b₁ hb₁ ev₁).2.2.2.1 f₁,
    ← (local_coords_at_ker_eval t₂ b₂ hb₂ ev₂).2.2.2.1 f₂]
  have hφ_iso (U : Z.Opens) (hU : IsAffineOpen U) (hx : x ∈ U) (m : Ideal Γ(Z, U)) [m.IsPrime]
      (hm : m = (hU.primeIdealOf ⟨x, hx⟩).asIdeal) :
      ∃ e : Z.presheaf.stalk x ≃+* Localization.AtPrime m,
        ∀ a : Γ(Z, U),
          e (Z.presheaf.germ U x hx a) = algebraMap Γ(Z, U) (Localization.AtPrime m) a := by
    subst hm
    let q_pt : Spec Γ(Z, U) := hU.primeIdealOf ⟨x, hx⟩
    have hq : hU.fromSpec q_pt = x := hU.fromSpec_primeIdealOf ⟨x, hx⟩
    let φ : Z.presheaf.stalk x ≅ CommRingCat.of (Localization.AtPrime q_pt.asIdeal) :=
      eqToIso (congrArg Z.presheaf.stalk hq.symm) ≪≫ asIso (hU.fromSpec.stalkMap q_pt) ≪≫
        Spec.stalkIso Γ(Z, U) q_pt
    refine ⟨φ.commRingCatIsoToRingEquiv, fun a ↦ ?_⟩
    have hmem_q : q_pt ∈ hU.fromSpec ⁻¹ᵁ U := by change hU.fromSpec q_pt ∈ U; rwa [hq]
    have hgerm : Z.presheaf.germ U x hx ≫ eqToHom (congrArg Z.presheaf.stalk hq.symm) ≫
        hU.fromSpec.stalkMap q_pt =
        hU.fromSpec.app U ≫ (Spec Γ(Z, U)).presheaf.germ (hU.fromSpec ⁻¹ᵁ U) q_pt hmem_q := by
      have hcast : ∀ {y : Z} (hy : y = x) (hyU : y ∈ U),
          Z.presheaf.germ U x hx ≫ eqToHom (congrArg Z.presheaf.stalk hy.symm) =
            Z.presheaf.germ U y hyU := fun {y} hy _ ↦ by subst hy; simp
      rw [← Category.assoc, hcast hq _]; exact hU.fromSpec.germ_stalkMap U q_pt hmem_q
    have happ : hU.fromSpec.app U ≫ (Spec Γ(Z, U)).presheaf.germ (hU.fromSpec ⁻¹ᵁ U) q_pt hmem_q ≫
          (Spec.stalkIso Γ(Z, U) q_pt).hom =
        ofHom (algebraMap Γ(Z, U) (Localization.AtPrime q_pt.asIdeal)) := by
      rw [hU.fromSpec_app_self, Category.assoc, TopCat.Presheaf.germ_res_assoc,
        Spec.germ_stalkMapIso_hom, Iso.inv_hom_id_assoc]
    have hfull := congrArg (· ≫ (Spec.stalkIso Γ(Z, U) q_pt).hom) hgerm
    rw [Category.assoc, Category.assoc, Category.assoc, happ] at hfull
    exact ConcreteCategory.congr_hom hfull a
  have _ : (RingHom.ker ev₁.toRingHom).IsPrime := hker₁ ▸ (hU₁.primeIdealOf ⟨x, hx₁⟩).isPrime
  have _ : (RingHom.ker ev₂.toRingHom).IsPrime := hker₂ ▸ (hU₂.primeIdealOf ⟨x, hx₂⟩).isPrime
  obtain ⟨e₁, he₁⟩ := hφ_iso U₁ hU₁ hx₁ (RingHom.ker ev₁.toRingHom) hker₁
  obtain ⟨e₂, he₂⟩ := hφ_iso U₂ hU₂ hx₂ (RingHom.ker ev₂.toRingHom) hker₂
  let W₁ := i_v ⁻¹ᵁ Proj.basicOpen (projSpaceGraded K M) (X l₁)
  let W₂ := i_v ⁻¹ᵁ Proj.basicOpen (projSpaceGraded K M) (X l₂)
  have hW₁_aff : IsAffineOpen W₁ :=
    (Proj.isAffineOpen_basicOpen _ _ (X_mem_projSpaceGraded K M l₁) one_pos).preimage i_v
  have hW₂_aff : IsAffineOpen W₂ :=
    (Proj.isAffineOpen_basicOpen _ _ (X_mem_projSpaceGraded K M l₂) one_pos).preimage i_v
  obtain ⟨u, hu⟩ := ringChartCoordHom_transition_unit i_v l₁ l₂
  have hV_mem : x ∈ W₁ ⊓ W₂ := ⟨hU₁_le hx₁, hU₂_le hx₂⟩
  have hgerm_eq : Z.presheaf.germ U₁ x hx₁ f₁ =
      Z.presheaf.germ (W₁ ⊓ W₂) x hV_mem (u : Γ(Z, W₁ ⊓ W₂)) * Z.presheaf.germ U₂ x hx₂ f₂ := by
    have hside (l : Fin (M + 1)) (U W : Z.Opens) (hU : IsAffineOpen U) (hW : IsAffineOpen W)
        (hW_eq : W = i_v ⁻¹ᵁ Proj.basicOpen (projSpaceGraded K M) (X l))
        (hUW : U ≤ W) (hxU : x ∈ U) (hVle : W₁ ⊓ W₂ ≤ W) :
        let _ : Algebra K Γ(Z, U) := ((Z.baseRingToStructurePresheaf K).app (op U)).hom.toAlgebra
        Z.presheaf.germ U x hxU (chartCoordAlgHom i_v l U (hW_eq ▸ hUW)
          (TauCeti.dehomogenize l (linearFormPoly H))) =
        Z.presheaf.germ (W₁ ⊓ W₂) x hV_mem ((Z.presheaf.map (homOfLE hVle).op).hom
          (ringChartCoordHom i_v l W (hW_eq ▸ le_rfl)
            (TauCeti.dehomogenize l (linearFormPoly H)))) := by
      subst hW_eq
      dsimp only
      let _ : Algebra K Γ(Z, U) := ((Z.baseRingToStructurePresheaf K).app (op U)).hom.toAlgebra
      have hf : chartCoordAlgHom i_v l U hUW (TauCeti.dehomogenize l (linearFormPoly H)) =
          (Z.presheaf.map (homOfLE hUW).op).hom
            (ringChartCoordHom i_v l _ le_rfl (TauCeti.dehomogenize l (linearFormPoly H))) := by
        rw [ringChartCoordHom_eq_chartCoordAlgHom i_v l _ hW le_rfl]
        exact (chartCoordAlgHom_restrict i_v l hU hW hUW le_rfl _).symm
      rw [hf]
      exact (ConcreteCategory.congr_hom (Z.presheaf.germ_res (homOfLE hUW) x hxU) _).trans
        (ConcreteCategory.congr_hom (Z.presheaf.germ_res (homOfLE hVle) x hV_mem) _).symm
    rw [hside l₁ U₁ W₁ hU₁ hW₁_aff rfl hU₁_le hx₁ inf_le_left,
      hside l₂ U₂ W₂ hU₂ hW₂_aff rfl hU₂_le hx₂ inf_le_right, hu H, map_mul]
  let u_s : (Z.presheaf.stalk x)ˣ :=
    Units.map (Z.presheaf.germ (W₁ ⊓ W₂) x hV_mem).hom.toMonoidHom u
  have hsq_equiv {R₁ R₂ : Type} [CommRing R₁] [CommRing R₂] [IsLocalRing R₁] [IsLocalRing R₂]
      (e : R₁ ≃+* R₂) (a : R₁) : e a ∈ maximalIdeal R₂ ^ 2 ↔ a ∈ maximalIdeal R₁ ^ 2 := by
    have hm : (maximalIdeal R₁).map e.toRingHom = maximalIdeal R₂ := by
      ext y; constructor
      · rintro hy; obtain ⟨z, hz, rfl⟩ := (Ideal.mem_map_iff_of_surjective _ e.surjective).mp hy
        rw [mem_maximalIdeal, mem_nonunits_iff] at hz ⊢
        exact fun hu ↦ hz ((isUnit_map_iff e _).mp hu)
      · intro hy; rw [← e.apply_symm_apply y]; refine Ideal.mem_map_of_mem _ ?_
        rw [mem_maximalIdeal, mem_nonunits_iff] at hy ⊢
        exact fun hu ↦ hy ((isUnit_map_iff e.symm _).mp hu)
    have hm2 : (maximalIdeal R₁ ^ 2).map e.toRingHom = maximalIdeal R₂ ^ 2 := by
      rw [Ideal.map_pow, hm]
    change e.toRingHom a ∈ maximalIdeal R₂ ^ 2 ↔ _; rw [← hm2]
    exact ⟨fun h ↦ let ⟨b, hb, hba⟩ := (Ideal.mem_map_iff_of_surjective _ e.surjective).mp h
        e.injective hba ▸ hb, fun ha ↦ Ideal.mem_map_of_mem _ ha⟩
  rw [← he₁, ← he₂, hsq_equiv e₁, hsq_equiv e₂, hgerm_eq]
  change (u_s : Z.presheaf.stalk x) * _ ∈ _ ↔ _
  exact ⟨fun h ↦ by simpa using Ideal.mul_mem_left _ (↑u_s⁻¹ : Z.presheaf.stalk x) h,
    fun h ↦ Ideal.mul_mem_left _ (u_s : Z.presheaf.stalk x) h⟩

/-- Homogeneous-ideal membership at `i_v y ∈ ℙ^M_K` from chart evaluation `ev` matching `[w]`. -/
theorem projSpace_point_mem_iff_eval_of_chart_ev {K : Type} [Field K] {M : ℕ}
    {Z : Scheme.{0}} [Z.Over (Spec (.of K))] (i_v : Z ⟶ projSpace K M) [i_v.IsOver (Spec (.of K))]
    (r₀ : Fin (M + 1)) (U : Z.Opens) (hUaff : IsAffineOpen U)
    (hUle : U ≤ i_v ⁻¹ᵁ Proj.basicOpen (projSpaceGraded K M) (X r₀)) {y : Z} (hyU : y ∈ U)
    (ev : let _ : Algebra K Γ(Z, U) := ((Z.baseRingToStructurePresheaf K).app (op U)).hom.toAlgebra
      Γ(Z, U) →ₐ[K] K)
    (hker : let _ : Algebra K Γ(Z, U) :=
        ((Z.baseRingToStructurePresheaf K).app (op U)).hom.toAlgebra
      (hUaff.primeIdealOf ⟨y, hyU⟩).asIdeal = RingHom.ker ev.toRingHom)
    (w : Fin (M + 1) → K) (hw0 : w r₀ ≠ 0)
    (hev_w : let _ : Algebra K Γ(Z, U) :=
        ((Z.baseRingToStructurePresheaf K).app (op U)).hom.toAlgebra
      ∀ a : Fin M, ev (chartCoordAlgHom i_v r₀ U hUle (X a)) = (w r₀)⁻¹ * w (r₀.succAbove a)) :
    ∀ (k : ℕ) (p : MvPolynomial (Fin (M + 1)) K), p ∈ projSpaceGraded K M k →
      (p ∈ (i_v y).asHomogeneousIdeal ↔ eval w p = 0) := by
  let _ : Algebra K Γ(Z, U) := ((Z.baseRingToStructurePresheaf K).app (op U)).hom.toAlgebra
  intro k p hp
  let iyW : (Proj.basicOpen (projSpaceGraded K M) (X r₀) : Scheme.{0}) := ⟨i_v y, hUle hyU⟩
  have hp_img : PrimeSpectrum.comap (chartCoordAlgHom i_v r₀ U hUle).toRingHom
      (hUaff.primeIdealOf ⟨y, hyU⟩) = (projSpaceChartIso K M r₀).hom iyW := by
    change (hUaff.isoSpec.hom ≫
      Spec.map (ofHom (chartCoordAlgHom i_v r₀ U hUle).toRingHom)) ⟨y, hyU⟩ = _
    rw [SpecMap_chartCoordAlgHom i_v r₀ U hUaff hUle]
    change (projSpaceChartIso K M r₀).hom (i_v.resLE _ _ hUle ⟨y, hyU⟩) = _
    congr 1; apply Subtype.ext
    change (i_v.resLE _ _ hUle ≫ (Proj.basicOpen (projSpaceGraded K M) (X r₀)).ι) ⟨y, hyU⟩ = i_v y
    rw [Scheme.Hom.resLE_comp_ι]; rfl
  have hmem_iff : p ∈ (i_v y).asHomogeneousIdeal ↔
      TauCeti.dehomogenize r₀ p ∈ ((projSpaceChartIso K M r₀).hom iyW).asIdeal := by
    by_cases hk0 : k = 0
    · subst hk0
      have hpC : p = MvPolynomial.C (constantCoeff p) :=
        MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp <| Nat.eq_zero_of_le_zero <| by
          rw [MvPolynomial.mem_homogeneousSubmodule] at hp
          exact Finset.sup_le fun s hs ↦ by
            have hwt := hp (mem_support_iff.mp hs)
            rw [Pi.one_def, ← Finsupp.degree_eq_weight_one] at hwt; exact le_of_eq hwt
      have hC1 : MvPolynomial.C (constantCoeff p) ∈ (i_v y).asHomogeneousIdeal ↔
          constantCoeff p = 0 := ⟨fun hm ↦ by
        by_contra hc0; exact (i_v y).isPrime.ne_top
          (Ideal.eq_top_of_isUnit_mem _ hm ((isUnit_iff_ne_zero.mpr hc0).map MvPolynomial.C)),
        fun h0 ↦ by rw [h0, map_zero]; exact zero_mem _⟩
      have hC2 : TauCeti.dehomogenize r₀ (MvPolynomial.C (constantCoeff p)) ∈
          ((projSpaceChartIso K M r₀).hom iyW).asIdeal ↔ constantCoeff p = 0 := by
        rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes]
        exact ⟨fun hm ↦ by
          by_contra hc0; exact ((projSpaceChartIso K M r₀).hom iyW).isPrime.ne_top
            (Ideal.eq_top_of_isUnit_mem _ hm ((isUnit_iff_ne_zero.mpr hc0).map (algebraMap K _))),
          fun h0 ↦ by rw [h0, map_zero]; exact zero_mem _⟩
      rw [hpC, hC1, hC2]
    · have hk_pos : 0 < k := Nat.pos_of_ne_zero hk0
      rw [← not_iff_not, ← Proj.mem_basicOpen (𝒜 := projSpaceGraded K M)]
      have hp_eq : HomogeneousLocalization.Away.isLocalizationElem
          (X_mem_projSpaceGraded K M r₀) hp =
          (projSpaceAwayEquiv K M r₀).symm (TauCeti.dehomogenize r₀ p) := by
        apply (projSpaceAwayEquiv K M r₀).injective; rw [AlgEquiv.apply_symm_apply]
        have hel : HomogeneousLocalization.Away.isLocalizationElem (X_mem_projSpaceGraded K M r₀)
            hp = HomogeneousLocalization.Away.mk (projSpaceGraded K M)
              (X_mem_projSpaceGraded K M r₀) k p (by simpa using hp) :=
          HomogeneousLocalization.val_injective _ <| by
            simp [HomogeneousLocalization.Away.isLocalizationElem,
              HomogeneousLocalization.Away.val_mk]
        rw [hel, projSpaceAwayEquiv_mk]
      have hmem_pre : (Proj.basicOpenIsoSpec (projSpaceGraded K M) (X r₀)
          (X_mem_projSpaceGraded K M r₀) one_pos).hom iyW ∈
          PrimeSpectrum.basicOpen (HomogeneousLocalization.Away.isLocalizationElem
            (X_mem_projSpaceGraded K M r₀) hp) ↔
          i_v y ∈ Proj.basicOpen (projSpaceGraded K M) p := by
        rw [← Proj.awayι_preimage_basicOpen (projSpaceGraded K M)
          (X_mem_projSpaceGraded K M r₀) one_pos hp hk_pos]
        change Proj.awayι (projSpaceGraded K M) (X r₀) (X_mem_projSpaceGraded K M r₀) one_pos
            ((Proj.basicOpenIsoSpec (projSpaceGraded K M) (X r₀)
              (X_mem_projSpaceGraded K M r₀) one_pos).hom iyW) ∈
            Proj.basicOpen (projSpaceGraded K M) p ↔ _
        rw [← Scheme.Hom.comp_apply, ← Proj.basicOpenIsoSpec_inv_ι, Iso.hom_inv_id_assoc]; rfl
      rw [← hmem_pre, hp_eq]
      have hpt_eq : Spec.map (ofHom (projSpaceAwayEquiv K M r₀).toRingHom)
          ((projSpaceChartIso K M r₀).hom iyW) =
          (Proj.basicOpenIsoSpec (projSpaceGraded K M) (X r₀)
            (X_mem_projSpaceGraded K M r₀) one_pos).hom iyW := by
        have h1 : (projSpaceChartIso K M r₀).hom ≫
            Spec.map (ofHom (projSpaceAwayEquiv K M r₀).toRingHom) =
            (Proj.basicOpenIsoSpec (projSpaceGraded K M) (X r₀)
              (X_mem_projSpaceGraded K M r₀) one_pos).hom := by
          rw [← cancel_mono (Proj.basicOpenIsoSpec (projSpaceGraded K M) (X r₀)
            (X_mem_projSpaceGraded K M r₀) one_pos).inv, Category.assoc,
            ← projSpaceChartIso_inv_eq, Iso.hom_inv_id, Iso.hom_inv_id]
        exact congrArg (fun f : (Proj.basicOpen (projSpaceGraded K M) (X r₀) : Scheme.{0}) ⟶ _ ↦
          f iyW) h1
      rw [← hpt_eq]; refine not_congr ?_
      change (projSpaceAwayEquiv K M r₀).symm (TauCeti.dehomogenize r₀ p) ∈
        Ideal.comap (projSpaceAwayEquiv K M r₀).toRingHom
          ((projSpaceChartIso K M r₀).hom iyW).asIdeal ↔ _
      rw [Ideal.mem_comap]
      exact iff_of_eq (congrArg (· ∈ _) ((projSpaceAwayEquiv K M r₀).apply_symm_apply _))
  rw [hmem_iff, ← hp_img]
  change chartCoordAlgHom i_v r₀ U hUle (TauCeti.dehomogenize r₀ p) ∈
      (hUaff.primeIdealOf ⟨y, hyU⟩).asIdeal ↔ _
  rw [hker, RingHom.mem_ker]
  have hev_comp : ev.comp (chartCoordAlgHom i_v r₀ U hUle) =
      aeval (R := K) (fun a : Fin M ↦ (w r₀)⁻¹ * w (r₀.succAbove a)) :=
    MvPolynomial.algHom_ext fun a ↦ by rw [AlgHom.comp_apply, aeval_X]; exact hev_w a
  change (ev.comp (chartCoordAlgHom i_v r₀ U hUle)) (TauCeti.dehomogenize r₀ p) = 0 ↔ _
  rw [hev_comp, TauCeti.aeval_dehomogenize,
    show r₀.insertNth (1 : K) (fun a : Fin M ↦ (w r₀)⁻¹ * w (r₀.succAbove a)) = (w r₀)⁻¹ • w from
      Fin.insertNth_eq_iff.mpr ⟨by simp [inv_mul_cancel₀ hw0], funext fun _ ↦ rfl⟩,
    aeval_eq_eval, ((MvPolynomial.mem_homogeneousSubmodule k p).mp hp).eval_smul]
  exact mul_eq_zero_iff_left (pow_ne_zero k (inv_ne_zero hw0))

/-- Local hyperplane equation membership in the prime ideal of any point on the hyperplane slice. -/
theorem mem_primeIdealOf_of_linearSlice_chart {K : Type} [Field K] {M : ℕ}
    {Z : Scheme.{0}} [Z.Over (Spec (.of K))] (i_v : Z ⟶ projSpace K M) [i_v.IsOver (Spec (.of K))]
    (H : Fin (M + 1) → K) (l : Fin (M + 1)) (U : Z.Opens) (hUaff : IsAffineOpen U)
    (hUle : U ≤ i_v ⁻¹ᵁ Proj.basicOpen (projSpaceGraded K M) (X l))
    (x : homogIdealSlice i_v (linearHomogIdeal H))
    (hxU : homogIdealSliceProj i_v (linearHomogIdeal H) x ∈ U) :
    let _ : Algebra K Γ(Z, U) := ((Z.baseRingToStructurePresheaf K).app (op U)).hom.toAlgebra
    chartCoordAlgHom i_v l U hUle (TauCeti.dehomogenize l (linearFormPoly H)) ∈
      (hUaff.primeIdealOf ⟨homogIdealSliceProj i_v (linearHomogIdeal H) x, hxU⟩).asIdeal := by
  let _ : Algebra K Γ(Z, U) := ((Z.baseRingToStructurePresheaf K).app (op U)).hom.toAlgebra
  let j := homogIdealSliceProj i_v (linearHomogIdeal H)
  let f := chartCoordAlgHom i_v l U hUle (TauCeti.dehomogenize l (linearFormPoly H))
  obtain ⟨e, he⟩ := linearSlice_chart_iso i_v H l U hUaff hUle
  let xU : (j ⁻¹ᵁ U : Scheme.{0}) := ⟨x, hxU⟩
  have hpt : Spec.map (ofHom (Ideal.Quotient.mk (Ideal.span {f}))) (e.hom xU) =
      hUaff.primeIdealOf ⟨j x, hxU⟩ := by
    change (e.hom ≫ Spec.map _) xU = _; rw [he, Scheme.Hom.comp_apply]
    change hUaff.isoSpec.hom ((j ∣_ U) xU) = hUaff.isoSpec.hom ⟨j x, hxU⟩
    congr 1; apply Subtype.ext; change U.ι ((j ∣_ U) xU) = j x
    rw [← Scheme.Hom.comp_apply, morphismRestrict_ι]; rfl
  rw [← congrArg PrimeSpectrum.asIdeal hpt]
  change Ideal.Quotient.mk (Ideal.span {f}) f ∈ (e.hom xU).asIdeal
  rw [Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self f)]
  exact (e.hom xU).asIdeal.zero_mem

end LocalChartCriteria

end PaperLib.AlgebraicGeometry.Cohomology.Etale
