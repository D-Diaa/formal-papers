/-
Copyright (c) 2026 Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers contributors
-/
module

public import PaperLib.AlgebraicGeometry.Cohomology.Etale.LefschetzPencilChart

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.RingTheory.FiniteType.PointSeparation

/-!
# Scheme-Level Veronese Dual Hypersurfaces and Ordinary Double Points

Multi-component Veronese dual hypersurfaces (*SGA 7 II*, Exposé XVII, §§1–3) under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`):
- `exists_veronese_dual_hypersurfaces`: pairwise non-associated irreducible homogeneous dual forms
  per connected component controlling smooth fibers off `∏ Δ j` and unique ordinary double points
  on each component's smooth dual locus;
- `odp_and_smooth_of_iso`: invariance of smoothness, unique singular point, and
  `IsOrdinaryDoublePointAt` across compatible projective isomorphisms.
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

/-! ### Conormal Avoidance, Unique ODP, and Multi-Component Dual Hypersurfaces -/
section VeroneseDualHypersurfaces

private lemma exists_chart_conormal_avoid_poly {K : Type} [Field K] [IsAlgClosed K] {M d : ℕ}
    (hdM : d ≤ M) {Z : Scheme.{0}} [Z.Over (Spec (.of K))] [IsIntegral Z]
    [SmoothOfRelativeDimension d (Z ↘ Spec (.of K))]
    (i_v : Z ⟶ projSpace K M) [IsClosedImmersion i_v] [i_v.IsOver (Spec (.of K))]
    {r₀ : Fin (M + 1)} {U₀' : Z.Opens} (hU₀'_aff : IsAffineOpen U₀')
    (hU₀'_ne : (U₀' : Set Z).Nonempty)
    (hU₀'_le : U₀' ≤ i_v ⁻¹ᵁ Proj.basicOpen (projSpaceGraded K M) (X r₀))
    (hsm₀ : let _ : Algebra K Γ(Z, U₀') :=
        ((Z.baseRingToStructurePresheaf K).app (op U₀')).hom.toAlgebra
      Algebra.SmoothOfRelativeDimension d K Γ(Z, U₀'))
    (t₀ : Fin d → Γ(Z, U₀'))
    (b₀ : let _ : Algebra K Γ(Z, U₀') :=
        ((Z.baseRingToStructurePresheaf K).app (op U₀')).hom.toAlgebra
      Module.Basis (Fin d) Γ(Z, U₀') Ω[Γ(Z, U₀')⁄K])
    (hb₀ : let _ : Algebra K Γ(Z, U₀') :=
        ((Z.baseRingToStructurePresheaf K).app (op U₀')).hom.toAlgebra
      ∀ u, b₀ u = KaehlerDifferential.D K Γ(Z, U₀') (t₀ u))
    {Δ : MvPolynomial (Fin (M + 1)) K} (hΔ_irr : Irreducible Δ)
    (hdim_quot : ringKrullDim (MvPolynomial (Fin (M + 1)) K ⧸ Ideal.span {Δ}) = (M : WithBot ℕ∞))
    (hΔ_van_U₀ : let _ : Algebra K Γ(Z, U₀') :=
        ((Z.baseRingToStructurePresheaf K).app (op U₀')).hom.toAlgebra
      let D₀ : Fin d → Derivation K Γ(Z, U₀') Γ(Z, U₀') :=
        fun u ↦ (b₀.coord u).compDer (KaehlerDifferential.D K Γ(Z, U₀'))
      ∀ (H : Fin (M + 1) → K) (ev : Γ(Z, U₀') →ₐ[K] K),
        ev ((chartCoordAlgHom i_v r₀ U₀' hU₀'_le)
          (TauCeti.dehomogenize r₀ (linearFormPoly H))) = 0 →
        (∀ u, ev (D₀ u ((chartCoordAlgHom i_v r₀ U₀' hU₀'_le)
          (TauCeti.dehomogenize r₀ (linearFormPoly H)))) = 0) → eval H Δ = 0) (z : Z) :
    ∃ (l_z : Fin (M + 1)) (U_z : Z.Opens) (hUz_aff : IsAffineOpen U_z) (_ : z ∈ U_z)
      (hUz_le : U_z ≤ i_v ⁻¹ᵁ Proj.basicOpen (projSpaceGraded K M) (X l_z)),
      let _ : Algebra K Γ(Z, U_z) := ((Z.baseRingToStructurePresheaf K).app (op U_z)).hom.toAlgebra
      ∃ (_ : Algebra.SmoothOfRelativeDimension d K Γ(Z, U_z))
        (_ : IsDomain Γ(Z, U_z)) (t_z : Fin d → Γ(Z, U_z))
        (b_z : Module.Basis (Fin d) Γ(Z, U_z) Ω[Γ(Z, U_z)⁄K])
        (_ : ∀ u, b_z u = KaehlerDifferential.D K Γ(Z, U_z) (t_z u))
        (B_z : MvPolynomial (Fin (M + 1)) K),
        let D_z : Fin d → Derivation K Γ(Z, U_z) Γ(Z, U_z) :=
          fun u ↦ (b_z.coord u).compDer (KaehlerDifferential.D K Γ(Z, U_z))
        ¬ Δ ∣ B_z ∧
        (∀ (H : Fin (M + 1) → K) (ev : Γ(Z, U_z) →ₐ[K] K),
          ev ((chartCoordAlgHom i_v l_z U_z hUz_le)
            (TauCeti.dehomogenize l_z (linearFormPoly H))) = 0 →
          (∀ u, ev (D_z u ((chartCoordAlgHom i_v l_z U_z hUz_le)
            (TauCeti.dehomogenize l_z (linearFormPoly H)))) = 0) → eval H Δ = 0) ∧
        (∀ (H : Fin (M + 1) → K) (x : Z) (hxU : x ∈ U_z) (_ : x ∉ U₀') (ev : Γ(Z, U_z) →ₐ[K] K),
          (hUz_aff.primeIdealOf ⟨x, hxU⟩).asIdeal ≤ RingHom.ker ev.toRingHom →
          ev ((chartCoordAlgHom i_v l_z U_z hUz_le)
            (TauCeti.dehomogenize l_z (linearFormPoly H))) = 0 →
          (∀ u, ev (D_z u ((chartCoordAlgHom i_v l_z U_z hUz_le)
            (TauCeti.dehomogenize l_z (linearFormPoly H)))) = 0) → eval H B_z = 0) := by
  classical
  have hsm_top : SmoothOfRelativeDimension d ((⊤ : Z.Opens).ι ≫ (Z ↘ Spec (.of K))) := by
    have _ : SmoothOfRelativeDimension 0 (⊤ : Z.Opens).ι := inferInstance
    simpa [Nat.zero_add] using smoothOfRelativeDimension_comp 0 d (⊤ : Z.Opens).ι (Z ↘ Spec (.of K))
  obtain ⟨l_z, hl_z⟩ := TopologicalSpace.Opens.mem_iSup.mp
    (by rw [iSup_basicOpen_projSpace_eq_top]; trivial :
      i_v z ∈ ⨆ l, Proj.basicOpen (projSpaceGraded K M) (X l))
  obtain ⟨h_z, hzh, _, hsm_h⟩ :=
    exists_standardSmooth_basicOpen_of_mem_open i_v ⊤ d l_z trivial hl_z
  let U₁ := Z.basicOpen h_z
  have hU₁_aff : IsAffineOpen U₁ :=
    ((Proj.isAffineOpen_basicOpen _ _ (X_mem_projSpaceGraded K M l_z) one_pos).preimage i_v
      ).basicOpen h_z
  let _ : Algebra K Γ(Z, U₁) := ((Z.baseRingToStructurePresheaf K).app (op U₁)).hom.toAlgebra
  have hsm_h' :
      ((Z.baseRingToStructurePresheaf K).app (op U₁)).hom.IsStandardSmoothOfRelativeDimension d :=
    hsm_h
  have _ : Algebra.IsStandardSmoothOfRelativeDimension d K Γ(Z, U₁) := hsm_h'.toAlgebra
  have _ : Algebra.SmoothOfRelativeDimension d K Γ(Z, U₁) := inferInstance
  obtain ⟨φ_et, hφC, hφ_et⟩ :=
    ((RingHom.isStandardSmoothOfRelativeDimension_algebraMap (R := K) (S := Γ(Z, U₁)) d).mpr
      hsm_h').exists_etale_mvPolynomial
  let φA : MvPolynomial (Fin d) K →ₐ[K] Γ(Z, U₁) := { φ_et with commutes' := RingHom.congr_fun hφC }
  let t₁ (u : Fin d) : Γ(Z, U₁) := φA (X u)
  have ht₁_et : (aeval (R := K) t₁).toRingHom.Etale := by
    have heq : (aeval (R := K) t₁).toRingHom = φ_et :=
      congrArg AlgHom.toRingHom (aeval_unique φA).symm
    rwa [heq]
  let _ : Algebra (MvPolynomial (Fin d) K) Γ(Z, U₁) := (aeval (R := K) t₁).toRingHom.toAlgebra
  have _ : IsScalarTower K (MvPolynomial (Fin d) K) Γ(Z, U₁) :=
    IsScalarTower.of_algebraMap_eq fun r ↦ (aeval_C t₁ r).symm
  have _ : Algebra.Etale (MvPolynomial (Fin d) K) Γ(Z, U₁) := RingHom.etale_algebraMap.mp ht₁_et
  let b₁ : Module.Basis (Fin d) Γ(Z, U₁) Ω[Γ(Z, U₁)⁄K] :=
    TauCeti.kaehlerBasisOfFormallyEtale K (MvPolynomial (Fin d) K) Γ(Z, U₁)
      (KaehlerDifferential.mvPolynomialBasis K (Fin d))
  have hb₁ (u : Fin d) : b₁ u = KaehlerDifferential.D K Γ(Z, U₁) (t₁ u) := by
    simp [b₁, KaehlerDifferential.mvPolynomialBasis_apply, RingHom.algebraMap_toAlgebra]
  let D₁ (u : Fin d) : Derivation K Γ(Z, U₁) Γ(Z, U₁) :=
    (b₁.coord u).compDer (KaehlerDifferential.D K Γ(Z, U₁))
  let φ₁ := chartCoordAlgHom i_v l_z U₁ (Z.basicOpen_le h_z)
  let v₁ (r : Fin (M + 1)) : Γ(Z, U₁) := φ₁ (TauCeti.dehomogenize l_z (X r))
  let W : Matrix (Fin (d + 1)) (Fin (M + 1)) Γ(Z, U₁) := Matrix.of fun row r ↦
    Fin.cases (motive := fun _ ↦ Γ(Z, U₁)) (v₁ r) (fun u ↦ D₁ u (v₁ r)) row
  have hspan_v₁ : Submodule.span Γ(Z, U₁)
      (Set.range fun j : Fin M ↦ KaehlerDifferential.D K Γ(Z, U₁) (φ₁ (X j))) = ⊤ :=
    span_kaehlerDifferential_chartCoordAlgHom_basicOpen i_v l_z h_z
  have hex (u : Fin d) : ∃ c : Fin M → Γ(Z, U₁),
      ∑ j : Fin M, c j • KaehlerDifferential.D K Γ(Z, U₁) (φ₁ (X j)) = b₁ u := by
    have hmem : b₁ u ∈ Submodule.span Γ(Z, U₁)
        (Set.range fun j : Fin M ↦ KaehlerDifferential.D K Γ(Z, U₁) (φ₁ (X j))) :=
      hspan_v₁.symm ▸ Submodule.mem_top
    obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hmem
    exact ⟨c, by rw [← hc, Finsupp.sum]; exact (Finset.sum_subset (Finset.subset_univ _)
      fun j _ hj ↦ by rw [Finsupp.notMem_support_iff.mp hj, zero_smul]).symm⟩
  choose M_c hMc using hex
  let M_mat : Matrix (Fin M) (Fin d) Γ(Z, U₁) := Matrix.of fun j u ↦ M_c u j
  have hJM : (Matrix.of fun i j ↦ D₁ i (φ₁ (X j))) * M_mat = 1 := by
    ext i k; rw [Matrix.mul_apply, Matrix.one_apply]
    have h := congrArg (b₁.coord i) (hMc k)
    rw [map_sum, b₁.coord_apply, b₁.repr_self, Finsupp.single_apply] at h
    refine (Finset.sum_congr rfl fun j _ ↦ ?_).trans
      (h.trans (by by_cases hik : i = k <;> simp [hik, eq_comm]))
    rw [LinearMap.map_smul, smul_eq_mul, mul_comm]; rfl
  obtain ⟨Rmat, hWR⟩ := exists_tangencyMatrix_rightInv l_z φ₁ D₁ M_mat hJM
  let pz : Ideal Γ(Z, U₁) := (hU₁_aff.primeIdealOf ⟨z, hzh⟩).asIdeal
  have _ : pz.IsPrime := (hU₁_aff.primeIdealOf ⟨z, hzh⟩).isPrime
  let κ := pz.ResidueField; let W_κ := W.map (algebraMap Γ(Z, U₁) κ)
  have hWκ_span : Submodule.span κ (Set.range W_κ.col) = ⊤ := by
    rw [eq_top_iff]; intro w _
    have h1 : W_κ * Rmat.map (algebraMap Γ(Z, U₁) κ) = 1 := by
      rw [← Matrix.map_mul, hWR, Matrix.map_one _ (map_zero _) (map_one _)]
    have hmul : W_κ.mulVec ((Rmat.map (algebraMap Γ(Z, U₁) κ)).mulVec w) = w := by
      rw [Matrix.mulVec_mulVec, h1, Matrix.one_mulVec]
    rw [show w = ∑ r : Fin (M + 1),
        ((Rmat.map (algebraMap Γ(Z, U₁) κ)).mulVec w r) • W_κ.col r from by
      ext row; conv_lhs => rw [← hmul]
      simp only [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        Matrix.col_apply]
      exact Finset.sum_congr rfl fun r _ ↦ mul_comm _ _]
    exact Submodule.sum_mem _ fun r _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨r, rfl⟩)
  obtain ⟨I_piv, hIpiv_det⟩ := exists_submatrix_det_ne_zero_of_span_top W_κ hWκ_span
  let P_mat : Matrix (Fin (d + 1)) (Fin (d + 1)) Γ(Z, U₁) := W.submatrix id I_piv
  have hP_det_nmem : P_mat.det ∉ pz := by
    rw [← Ideal.algebraMap_residueField_eq_zero, RingHom.map_det, RingHom.mapMatrix_apply]
    exact hIpiv_det
  let U_z : Z.Opens := Z.basicOpen P_mat.det
  have hUz_le1 : U_z ≤ U₁ := Z.basicOpen_le P_mat.det
  have hUz_le : U_z ≤ i_v ⁻¹ᵁ Proj.basicOpen (projSpaceGraded K M) (X l_z) :=
    hUz_le1.trans (Z.basicOpen_le h_z)
  have hUz_aff : IsAffineOpen U_z := hU₁_aff.basicOpen P_mat.det
  have hzUz : z ∈ U_z := by
    have hq_mem : hU₁_aff.primeIdealOf ⟨z, hzh⟩ ∈ hU₁_aff.fromSpec ⁻¹ᵁ U_z := by
      rw [hU₁_aff.fromSpec_preimage_basicOpen]; exact hP_det_nmem
    change (⟨z, hzh⟩ : U₁).1 ∈ U_z; rwa [← hU₁_aff.fromSpec_primeIdealOf ⟨z, hzh⟩]
  let _ : Algebra K Γ(Z, U_z) := ((Z.baseRingToStructurePresheaf K).app (op U_z)).hom.toAlgebra
  let ρ : Γ(Z, U₁) ⟶ Γ(Z, U_z) := Z.presheaf.map (homOfLE hUz_le1).op
  let _ : Algebra Γ(Z, U₁) Γ(Z, U_z) := ρ.hom.toAlgebra
  have _ : IsScalarTower K Γ(Z, U₁) Γ(Z, U_z) := IsScalarTower.of_algebraMap_eq fun c ↦ by
    change ((Z.baseRingToStructurePresheaf K).app (op U_z)).hom c =
      ρ.hom (((Z.baseRingToStructurePresheaf K).app (op U₁)).hom c)
    rw [← RingHom.comp_apply, ← CommRingCat.hom_comp]
    exact ConcreteCategory.congr_hom
      ((Z.baseRingToStructurePresheaf K).naturality (homOfLE hUz_le1).op) c
  have _ : IsLocalization.Away P_mat.det Γ(Z, U_z) := hU₁_aff.isLocalization_basicOpen P_mat.det
  have _ : Algebra.SmoothOfRelativeDimension d K Γ(Z, U_z) :=
    Algebra.SmoothOfRelativeDimension.trans_localization_away (R := K) (S := Γ(Z, U₁))
      (S_g := Γ(Z, U_z)) P_mat.det
  have _ : Nonempty U_z := ⟨⟨z, hzUz⟩⟩
  have _ : IsDomain Γ(Z, U_z) := IsIntegral.component_integral U_z
  let A_z := Γ(Z, U_z)
  have _ : Algebra.FormallyEtale Γ(Z, U₁) A_z := Algebra.FormallyEtale.of_equiv
    (IsLocalization.algEquiv (Submonoid.powers P_mat.det) (Localization.Away P_mat.det) A_z)
  let t_z (u : Fin d) : A_z := algebraMap Γ(Z, U₁) A_z (t₁ u)
  let b_z : Module.Basis (Fin d) A_z Ω[A_z⁄K] :=
    TauCeti.kaehlerBasisOfFormallyEtale K Γ(Z, U₁) A_z b₁
  have hb_z (u : Fin d) : b_z u = KaehlerDifferential.D K A_z (t_z u) := by
    rw [TauCeti.kaehlerBasisOfFormallyEtale_apply K Γ(Z, U₁) A_z b₁, hb₁ u,
      KaehlerDifferential.map_D]
  let D_z (u : Fin d) : Derivation K A_z A_z := (b_z.coord u).compDer (KaehlerDifferential.D K A_z)
  have hDz_alg (u : Fin d) (a : Γ(Z, U₁)) : D_z u (algebraMap Γ(Z, U₁) A_z a) =
      algebraMap Γ(Z, U₁) A_z (D₁ u a) := by
    change b_z.repr (KaehlerDifferential.D K A_z (algebraMap Γ(Z, U₁) A_z a)) u = _
    rw [← KaehlerDifferential.map_D K K Γ(Z, U₁) A_z, TauCeti.kaehlerBasisOfFormallyEtale_repr_map]
    rfl
  let v_z (r : Fin (M + 1)) : A_z :=
    chartCoordAlgHom i_v l_z U_z hUz_le (TauCeti.dehomogenize l_z (X r))
  have hv_z_eq (r : Fin (M + 1)) : v_z r = algebraMap Γ(Z, U₁) A_z (v₁ r) :=
    (chartCoordAlgHom_restrict i_v l_z hUz_aff hU₁_aff hUz_le1 (Z.basicOpen_le h_z) _).symm
  have hP'_u : IsUnit (Matrix.of fun (row col : Fin (d + 1)) ↦
      Fin.cases (motive := fun _ ↦ A_z) (v_z (I_piv col)) (fun u ↦ D_z u (v_z (I_piv col)))
        row).det := by
    have hP'_eq : (Matrix.of fun (row col : Fin (d + 1)) ↦
        Fin.cases (motive := fun _ ↦ A_z) (v_z (I_piv col)) (fun u ↦ D_z u (v_z (I_piv col)))
          row) = P_mat.map (algebraMap Γ(Z, U₁) A_z) := by
      ext row col; refine Fin.cases ?_ (fun u ↦ ?_) row <;> simp [P_mat, W, hv_z_eq, hDz_alg]
    rw [hP'_eq, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
    exact IsLocalization.Away.algebraMap_isUnit (S := A_z) P_mat.det
  let I_free := {r : Fin (M + 1) // r ∉ Set.range I_piv}; let C_z := MvPolynomial I_free A_z
  obtain ⟨Φ_z, _, _, _, hvan_row, hKpt⟩ := conormal_bundle_poly_map I_piv v_z D_z hP'_u
  have hf_lin (H : Fin (M + 1) → K) :
      chartCoordAlgHom i_v l_z U_z hUz_le (TauCeti.dehomogenize l_z (linearFormPoly H)) =
        ∑ r : Fin (M + 1), H r • v_z r := by
    change chartCoordAlgHom i_v l_z U_z hUz_le
      (TauCeti.dehomogenize l_z (∑ r, MvPolynomial.C (H r) * X r)) = _
    rw [map_sum, map_sum]; exact Finset.sum_congr rfl fun r _ ↦ by
      rw [map_mul, map_mul, ← MvPolynomial.algebraMap_eq, AlgHom.commutes, AlgHom.commutes,
        Algebra.smul_def]
  obtain ⟨I_out, hIout⟩ := (PrimeSpectrum.isClosed_iff_zeroLocus_ideal _).mp
    (hUz_aff.fromSpec ⁻¹ᵁ U₀').isOpen.isClosed_compl
  have hIout_ne : I_out ≠ ⊥ := fun hbot ↦ by
    obtain ⟨w, _, hwz, hw0⟩ := (IrreducibleSpace.isIrreducible_univ (X := Z)).isPreirreducible _ _
      U_z.isOpen U₀'.isOpen ⟨z, trivial, hzUz⟩ (hU₀'_ne.imp fun w hw ↦ ⟨trivial, hw⟩)
    have hmem : hUz_aff.primeIdealOf ⟨w, hwz⟩ ∈ (hUz_aff.fromSpec ⁻¹ᵁ U₀' : Set (Spec Γ(Z, U_z))) :=
      by change hUz_aff.fromSpec (hUz_aff.primeIdealOf ⟨w, hwz⟩) ∈ U₀'
         rwa [hUz_aff.fromSpec_primeIdealOf ⟨w, hwz⟩]
    have hmem_z : hUz_aff.primeIdealOf ⟨w, hwz⟩ ∈ PrimeSpectrum.zeroLocus (I_out : Set Γ(Z, U_z)) :=
      by rw [hbot]; simp
    have hmem_c : hUz_aff.primeIdealOf ⟨w, hwz⟩ ∈
        (hUz_aff.fromSpec ⁻¹ᵁ U₀' : Set (Spec Γ(Z, U_z)))ᶜ := hIout.symm ▸ hmem_z
    exact hmem_c hmem
  obtain ⟨s_z, hs_mem, hs_ne0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hIout_ne
  have _ : Algebra.Smooth K A_z := Algebra.SmoothOfRelativeDimension.smooth d (R := K)
  have _ : Algebra.FiniteType K A_z := inferInstance
  have _ : Algebra.FiniteType K C_z :=
    Algebra.FiniteType.trans (R := K) (S := A_z) (A := C_z) inferInstance inferInstance
  have hΦz_Δ : Φ_z Δ = 0 := by
    suffices hmul : MvPolynomial.C s_z * Φ_z Δ = 0 from
      (mul_eq_zero.mp hmul).resolve_left (MvPolynomial.C_ne_zero.mpr hs_ne0)
    by_contra hne
    obtain ⟨ψ, hψ_ne⟩ :=
      TauCeti.exists_algHom_apply_ne_zero_of_ne_zero (k := K) (K := K) (A := C_z) hne
    rw [map_mul] at hψ_ne
    let ev_z : A_z →ₐ[K] K := ψ.comp (IsScalarTower.toAlgHom K A_z C_z)
    have hev_s : ev_z s_z ≠ 0 := left_ne_zero_of_mul hψ_ne
    let m_z : Ideal A_z := RingHom.ker ev_z.toRingHom
    have _ : m_z.IsMaximal := RingHom.ker_isMaximal_of_surjective _ fun c ↦
      ⟨algebraMap K A_z c, ev_z.commutes c⟩
    let q_z : Spec A_z := ⟨m_z, inferInstance⟩; let x : Z := hUz_aff.fromSpec q_z
    have hxU : x ∈ U_z := by rw [← hUz_aff.opensRange_fromSpec]; exact ⟨q_z, rfl⟩
    have hker_z : m_z = (hUz_aff.primeIdealOf ⟨x, hxU⟩).asIdeal := congrArg PrimeSpectrum.asIdeal
      (hUz_aff.fromSpec.isOpenEmbedding.injective (hUz_aff.fromSpec_primeIdealOf ⟨x, hxU⟩)).symm
    have hx0 : x ∈ U₀' := by
      by_contra hnot
      have hmem_c : q_z ∈ (↑(hUz_aff.fromSpec ⁻¹ᵁ U₀') : Set _)ᶜ := hnot
      exact hev_s ((hIout ▸ hmem_c : q_z ∈ PrimeSpectrum.zeroLocus _) hs_mem)
    let pt : Spec (.of K) ⟶ Z := Spec.map (ofHom ev_z.toRingHom) ≫ hUz_aff.fromSpec
    have hpt_val : pt (closedPoint K) = x := congrArg hUz_aff.fromSpec <| PrimeSpectrum.ext <| by
      change Ideal.comap ev_z.toRingHom (maximalIdeal K) = RingHom.ker ev_z.toRingHom
      rw [maximalIdeal_eq_bot]; rfl
    have hpt_over : pt ≫ (Z ↘ Spec (.of K)) = 𝟙 (Spec (.of K)) := by
      rw [Category.assoc, fromSpec_comp_over_eq_SpecMap_baseRing hUz_aff, ← Spec.map_comp]
      rw [show ((Z.baseRingToStructurePresheaf K).app (op U_z)) ≫ ofHom ev_z.toRingHom =
        𝟙 (CommRingCat.of K) from CommRingCat.hom_ext (RingHom.ext fun c ↦ ev_z.commutes c)]; simp
    have hpt_range : Set.range pt ⊆ Set.range U₀'.ι := by
      rintro _ ⟨w, rfl⟩; rw [Subsingleton.elim w (closedPoint K), hpt_val, Scheme.Opens.range_ι]
      exact hx0
    let pt₀ : Spec (.of K) ⟶ (U₀' : Scheme.{0}) := IsOpenImmersion.lift U₀'.ι pt hpt_range
    have hpt₀_ι : pt₀ ≫ U₀'.ι = pt := IsOpenImmersion.lift_fac U₀'.ι pt hpt_range
    let φ₀ : Γ(Z, U₀') ⟶ CommRingCat.of K := Spec.preimage (pt₀ ≫ hU₀'_aff.isoSpec.hom)
    let _ : Algebra K Γ(Z, U₀') := ((Z.baseRingToStructurePresheaf K).app (op U₀')).hom.toAlgebra
    have hφ₀_comm : ((Z.baseRingToStructurePresheaf K).app (op U₀')) ≫ φ₀ = 𝟙 _ :=
      Spec.map_injective <| by
        rw [Spec.map_comp, Spec.map_preimage, Category.assoc,
          ← fromSpec_comp_over_eq_SpecMap_baseRing hU₀'_aff, hU₀'_aff.isoSpec_hom_fromSpec_assoc,
          ← Category.assoc, hpt₀_ι, hpt_over]; simp
    let ev₀ : Γ(Z, U₀') →ₐ[K] K :=
      { φ₀.hom with commutes' := fun c ↦ ConcreteCategory.congr_hom hφ₀_comm c }
    have hker₀ : RingHom.ker ev₀.toRingHom = (hU₀'_aff.primeIdealOf ⟨x, hx0⟩).asIdeal := by
      have hspec : Spec.map φ₀ (closedPoint K) = hU₀'_aff.primeIdealOf ⟨x, hx0⟩ := by
        rw [Spec.map_preimage]; change hU₀'_aff.isoSpec.hom (pt₀ (closedPoint K)) = _
        congr 1; apply Subtype.ext; change (pt₀ ≫ U₀'.ι) (closedPoint K) = x; rw [hpt₀_ι, hpt_val]
      have h := congrArg PrimeSpectrum.asIdeal hspec
      change Ideal.comap ev₀.toRingHom (maximalIdeal K) = _ at h
      rwa [maximalIdeal_eq_bot] at h
    let H : Fin (M + 1) → K := fun r ↦ ψ (Φ_z (X r))
    have hψ_lin (g : Fin (M + 1) → A_z) :
        ev_z (∑ r, H r • g r) = ψ (∑ r, Φ_z (X r) * MvPolynomial.C (g r)) := by
      rw [map_sum, map_sum]; exact Finset.sum_congr rfl fun r _ ↦ by
        rw [map_smul, map_mul, smul_eq_mul]; rfl
    have hev_z0 : ev_z (chartCoordAlgHom i_v l_z U_z hUz_le
        (TauCeti.dehomogenize l_z (linearFormPoly H))) = 0 := by
      have hv0 := hvan_row 0; simp only [Fin.cases_zero] at hv0; rw [hf_lin, hψ_lin, hv0, map_zero]
    have hev_z1 (u : Fin d) : ev_z (D_z u (chartCoordAlgHom i_v l_z U_z hUz_le
        (TauCeti.dehomogenize l_z (linearFormPoly H)))) = 0 := by
      have hvu := hvan_row u.succ; simp only [Fin.cases_succ] at hvu
      rw [hf_lin, map_sum, show (∑ r, D_z u (H r • v_z r)) = ∑ r, H r • D_z u (v_z r) from
        Finset.sum_congr rfl fun r _ ↦ Derivation.map_smul _ _ _, hψ_lin, hvu, map_zero]
    have hord0 := (chart_transition_vanish_ord2_iff i_v hUz_aff hU₀'_aff hUz_le hU₀'_le
      inferInstance hsm₀ t_z b_z hb_z t₀ b₀ hb₀ hxU hx0 ev_z ev₀ hker_z hker₀ H).mp ⟨hev_z0, hev_z1⟩
    have hψΔ : ψ (Φ_z Δ) = eval H Δ := by
      rw [← aeval_eq_eval, ← AlgHom.comp_apply]
      congr 1; exact MvPolynomial.algHom_ext fun r ↦ by simp [H]
    exact right_ne_zero_of_mul hψ_ne (hψΔ.trans (hΔ_van_U₀ H ev₀ hord0.1 hord0.2))
  have hdimCz : ringKrullDim C_z = (M : WithBot ℕ∞) :=
    ringKrullDim_mvPolynomial_free_pivots (K := K) hdM
      (ringKrullDim_of_smoothOfRelativeDimension (K := K) (A := A_z) (d := d)) I_piv
  obtain ⟨B_z, hBz_ndvd, hBz⟩ := exists_avoid_poly_of_ker_mem hdimCz Φ_z hΔ_irr hΦz_Δ hdim_quot
    (MvPolynomial.C_ne_zero.mpr hs_ne0)
  refine ⟨l_z, U_z, hUz_aff, hzUz, hUz_le, inferInstance, inferInstance, t_z, b_z, hb_z, B_z,
    hBz_ndvd, fun H ev h0 h1 ↦ ?_, fun H x hxU hx0 ev hle h0 h1 ↦ ?_⟩
  · rw [hf_lin] at h0 h1; obtain ⟨ψ, _, hψΦ⟩ := hKpt ev H h0 h1
    have hψΔ : ψ (Φ_z Δ) = eval H Δ := by
      rw [← aeval_eq_eval, ← AlgHom.comp_apply]
      congr 1; exact MvPolynomial.algHom_ext fun r ↦ by simp [hψΦ]
    rw [← hψΔ, hΦz_Δ, map_zero]
  · rw [hf_lin] at h0 h1; obtain ⟨ψ, hψC, hψΦ⟩ := hKpt ev H h0 h1
    have hs_ker : ev s_z = 0 := by
      have hmem_c : hUz_aff.primeIdealOf ⟨x, hxU⟩ ∈
          (hUz_aff.fromSpec ⁻¹ᵁ U₀' : Set (Spec Γ(Z, U_z)))ᶜ := by
        change hUz_aff.fromSpec (hUz_aff.primeIdealOf ⟨x, hxU⟩) ∉ U₀'
        rwa [hUz_aff.fromSpec_primeIdealOf ⟨x, hxU⟩]
      have hmem_z : hUz_aff.primeIdealOf ⟨x, hxU⟩ ∈ PrimeSpectrum.zeroLocus (I_out : Set _) :=
        hIout ▸ hmem_c
      exact hle (hmem_z hs_mem)
    simpa [hψΦ] using hBz ψ (by rw [hψC, hs_ker])

private lemma notMem_smoothLocus_mem_U0_of_avoid_cover {K : Type} [Field K] [IsAlgClosed K]
    {M d : ℕ} {Z : Scheme.{0}} [Z.Over (Spec (.of K))] [LocallyOfFiniteType (Z ↘ Spec (.of K))]
    (i_v : Z ⟶ projSpace K M) [i_v.IsOver (Spec (.of K))]
    (U₀' : Z.Opens) (T : Finset Z) (l_z : Z → Fin (M + 1)) (U_z : Z → Z.Opens)
    (hUz_aff : ∀ z, IsAffineOpen (U_z z))
    (hUz_le : ∀ z, U_z z ≤ i_v ⁻¹ᵁ Proj.basicOpen (projSpaceGraded K M) (X (l_z z)))
    (hsm_z : ∀ z, let _ : Algebra K Γ(Z, U_z z) :=
        ((Z.baseRingToStructurePresheaf K).app (op (U_z z))).hom.toAlgebra
      Algebra.SmoothOfRelativeDimension d K Γ(Z, U_z z))
    (hdom_z : ∀ z, IsDomain Γ(Z, U_z z)) (t_z : ∀ z, Fin d → Γ(Z, U_z z))
    (b_z : ∀ z, let _ : Algebra K Γ(Z, U_z z) :=
        ((Z.baseRingToStructurePresheaf K).app (op (U_z z))).hom.toAlgebra
      Module.Basis (Fin d) Γ(Z, U_z z) Ω[Γ(Z, U_z z)⁄K])
    (hb_z : ∀ z, let _ : Algebra K Γ(Z, U_z z) :=
        ((Z.baseRingToStructurePresheaf K).app (op (U_z z))).hom.toAlgebra
      ∀ u, b_z z u = KaehlerDifferential.D K Γ(Z, U_z z) (t_z z u))
    (B_z : Z → MvPolynomial (Fin (M + 1)) K)
    (hT : (Set.univ : Set Z) ⊆ ⋃ z ∈ T, (U_z z : Set Z))
    (hBz_out : ∀ (z : Z) (H : Fin (M + 1) → K) (y : Z) (hyU : y ∈ U_z z), y ∉ U₀' →
      let _ : Algebra K Γ(Z, U_z z) :=
        ((Z.baseRingToStructurePresheaf K).app (op (U_z z))).hom.toAlgebra
      let f := chartCoordAlgHom i_v (l_z z) (U_z z) (hUz_le z)
        (TauCeti.dehomogenize (l_z z) (linearFormPoly H))
      ∀ ev : Γ(Z, U_z z) →ₐ[K] K,
        ((hUz_aff z).primeIdealOf ⟨y, hyU⟩).asIdeal ≤ RingHom.ker ev.toRingHom → ev f = 0 →
        (∀ u, ev (((b_z z).coord u).compDer (KaehlerDifferential.D K Γ(Z, U_z z)) f) = 0) →
        eval H (B_z z) = 0)
    (H : Fin (M + 1) → K) (hHB_T : ∏ z ∈ T, eval H (B_z z) ≠ 0)
    (x : homogIdealSlice i_v (linearHomogIdeal H))
    [LocallyOfFinitePresentation
      (homogIdealSliceProj i_v (linearHomogIdeal H) ≫ (Z ↘ Spec (.of K)))]
    (hx_nsm : x ∉ (homogIdealSliceProj i_v (linearHomogIdeal H) ≫ (Z ↘ Spec (.of K))).smoothLocus) :
    homogIdealSliceProj i_v (linearHomogIdeal H) x ∈ U₀' := by
  let j := homogIdealSliceProj i_v (linearHomogIdeal H)
  obtain ⟨z, hzT, hxz⟩ := Set.mem_iUnion₂.mp (hT (Set.mem_univ (j x)))
  by_contra hnot0
  let _ : Algebra K Γ(Z, U_z z) :=
    ((Z.baseRingToStructurePresheaf K).app (op (U_z z))).hom.toAlgebra
  let _ : Algebra.SmoothOfRelativeDimension d K Γ(Z, U_z z) := hsm_z z
  let _ : IsDomain Γ(Z, U_z z) := hdom_z z
  let _ : Algebra.Smooth K Γ(Z, U_z z) := Algebra.SmoothOfRelativeDimension.smooth d (R := K)
  let _ : Algebra.FiniteType K Γ(Z, U_z z) := inferInstance
  let f_z := chartCoordAlgHom i_v (l_z z) (U_z z) (hUz_le z)
    (TauCeti.dehomogenize (l_z z) (linearFormPoly H))
  let D_zu (u : Fin d) : Derivation K Γ(Z, U_z z) Γ(Z, U_z z) :=
    ((b_z z).coord u).compDer (KaehlerDifferential.D K Γ(Z, U_z z))
  let Q_z : Ideal Γ(Z, U_z z) := ((hUz_aff z).primeIdealOf ⟨j x, hxz⟩).asIdeal
  have hQz_pr : Q_z.IsPrime := ((hUz_aff z).primeIdealOf ⟨j x, hxz⟩).isPrime
  have hf_Qz : f_z ∈ Q_z :=
    mem_primeIdealOf_of_linearSlice_chart i_v H (l_z z) (U_z z) (hUz_aff z) (hUz_le z) x hxz
  have hDf_Qz (u : Fin d) : D_zu u f_z ∈ Q_z := by
    by_contra hnot; exact hx_nsm ((hypersurface_chart_smoothLocus_criteria i_v (l_z z) (U_z z)
      (hUz_aff z) (hUz_le z) H (hsm_z z) (hdom_z z) (t_z z) (b_z z) (hb_z z)).1 x hxz u hnot)
  obtain ⟨m_z, hm_z, hQm⟩ := Ideal.exists_le_maximal Q_z hQz_pr.ne_top
  obtain ⟨ev_z, hev_z⟩ := exists_algHom_ker_eq_of_isMaximal (K := K) m_z
  exact hHB_T (Finset.prod_eq_zero hzT (hBz_out z H (j x) hxz hnot0 ev_z (hev_z.symm ▸ hQm)
    (RingHom.mem_ker.mp (hev_z.symm ▸ hQm hf_Qz))
    (fun u ↦ RingHom.mem_ker.mp (hev_z.symm ▸ hQm (hDf_Qz u)))))

private lemma unique_odp_on_chart_of_conormal_biduality {K : Type} [Field K] [IsAlgClosed K]
    {M d : ℕ} [NeZero d] {Z : Scheme.{0}} [Z.Over (Spec (.of K))]
    [LocallyOfFiniteType (Z ↘ Spec (.of K))] (i_v : Z ⟶ projSpace K M)
    [i_v.IsOver (Spec (.of K))] (r₀ : Fin (M + 1)) (U₀' : Z.Opens) (hU₀'_aff : IsAffineOpen U₀')
    (hU₀'_le : U₀' ≤ i_v ⁻¹ᵁ Proj.basicOpen (projSpaceGraded K M) (X r₀))
    {A : Type} [CommRing A] [Algebra K A] [Algebra A Γ(Z, U₀')]
    (hsm' : let _ : Algebra K Γ(Z, U₀') :=
        ((Z.baseRingToStructurePresheaf K).app (op U₀')).hom.toAlgebra
      Algebra.SmoothOfRelativeDimension d K Γ(Z, U₀'))
    (hdom' : IsDomain Γ(Z, U₀')) (v : Fin (M + 1) → A) (t₀' : Fin d → Γ(Z, U₀'))
    (b₀' : let _ : Algebra K Γ(Z, U₀') :=
        ((Z.baseRingToStructurePresheaf K).app (op U₀')).hom.toAlgebra
      Module.Basis (Fin d) Γ(Z, U₀') Ω[Γ(Z, U₀')⁄K])
    (hb₀' : let _ : Algebra K Γ(Z, U₀') :=
        ((Z.baseRingToStructurePresheaf K).app (op U₀')).hom.toAlgebra
      ∀ u, b₀' u = KaehlerDifferential.D K Γ(Z, U₀') (t₀' u))
    (D : Fin d → Derivation K A A) (Pdet : A)
    (e_A'K : let _ : Algebra K Γ(Z, U₀') :=
        ((Z.baseRingToStructurePresheaf K).app (op U₀')).hom.toAlgebra
      Localization.Away Pdet ≃ₐ[K] Γ(Z, U₀'))
    (he_A'_alg : let _ : Algebra K Γ(Z, U₀') :=
        ((Z.baseRingToStructurePresheaf K).app (op U₀')).hom.toAlgebra
      ∀ a : A, e_A'K (algebraMap A (Localization.Away Pdet) a) = algebraMap A Γ(Z, U₀') a)
    (hf₀'_eq : ∀ (H : Fin (M + 1) → K),
      let _ : Algebra K Γ(Z, U₀') := ((Z.baseRingToStructurePresheaf K).app (op U₀')).hom.toAlgebra
      chartCoordAlgHom i_v r₀ U₀' hU₀'_le (TauCeti.dehomogenize r₀ (linearFormPoly H)) =
        algebraMap A Γ(Z, U₀') (∑ r, H r • v r))
    (hD₀'_alg : ∀ (u : Fin d) (a : A),
      let _ : Algebra K Γ(Z, U₀') := ((Z.baseRingToStructurePresheaf K).app (op U₀')).hom.toAlgebra
      ((b₀'.coord u).compDer (KaehlerDifferential.D K Γ(Z, U₀'))) (algebraMap A Γ(Z, U₀') a) =
        algebraMap A Γ(Z, U₀') (D u a))
    (hv_chart : ∀ a : Fin M,
      let _ : Algebra K Γ(Z, U₀') := ((Z.baseRingToStructurePresheaf K).app (op U₀')).hom.toAlgebra
      algebraMap A Γ(Z, U₀') (v (r₀.succAbove a)) = chartCoordAlgHom i_v r₀ U₀' hU₀'_le (X a))
    (hev_unique : let _ : Algebra K Γ(Z, U₀') :=
        ((Z.baseRingToStructurePresheaf K).app (op U₀')).hom.toAlgebra
      ∀ ev₁ ev₂ : Γ(Z, U₀') →ₐ[K] K,
        (∀ r, ev₁ (algebraMap A Γ(Z, U₀') (v r)) = ev₂ (algebraMap A Γ(Z, U₀') (v r))) →
        ev₁ = ev₂)
    {C : Type} [CommRing C] [Algebra K C] [Algebra (Localization.Away Pdet) C]
    (Φ : MvPolynomial (Fin (M + 1)) K →ₐ[K] C) (Δ : MvPolynomial (Fin (M + 1)) K)
    (hbidual : ∀ r, Φ (pderiv r Δ) = algebraMap (Localization.Away Pdet) C
      (algebraMap A (Localization.Away Pdet) (v r)) * Φ (pderiv r₀ Δ))
    (hKpt : ∀ (evL : Localization.Away Pdet →ₐ[K] K) (H : Fin (M + 1) → K),
      evL (algebraMap A _ (∑ r, H r • v r)) = 0 →
      (∀ u, evL (algebraMap A _ (D u (∑ r, H r • v r))) = 0) →
      ∃ ψ : C →ₐ[K] K,
        (∀ a : Localization.Away Pdet, ψ (algebraMap (Localization.Away Pdet) C a) = evL a) ∧
        (∀ r, ψ (Φ (X r)) = H r))
    (H : Fin (M + 1) → K) (hHB_r0 : eval H (pderiv r₀ Δ) ≠ 0)
    (hBodp : ∀ (evL : Localization.Away Pdet →ₐ[K] K),
      evL (algebraMap A _ (∑ r, H r • v r)) = 0 →
      (∀ u, evL (algebraMap A _ (D u (∑ r, H r • v r))) = 0) →
      (Matrix.of fun u w ↦ evL (algebraMap A _ (D u (D w (∑ r, H r • v r))))).det ≠ 0)
    (evL : Localization.Away Pdet →ₐ[K] K)
    (hevL_0 : evL (algebraMap A _ (∑ r, H r • v r)) = 0)
    (hevL_1 : ∀ u, evL (algebraMap A _ (D u (∑ r, H r • v r))) = 0)
    (hevL_bd : ∀ r, evL (algebraMap A _ (v r)) * eval H (pderiv r₀ Δ) = eval H (pderiv r Δ))
    (hnsm_in : ∀ (x : homogIdealSlice i_v (linearHomogIdeal H)),
      let j := homogIdealSliceProj i_v (linearHomogIdeal H)
      let _ : IsClosedImmersion j := inferInstanceAs (IsClosedImmersion (pullback.fst _ _))
      let _ : LocallyOfFiniteType (j ≫ (Z ↘ Spec (.of K))) := inferInstance
      let _ : LocallyOfFinitePresentation (j ≫ (Z ↘ Spec (.of K))) := inferInstance
      x ∉ (j ≫ (Z ↘ Spec (.of K))).smoothLocus → j x ∈ U₀') :
    let j := homogIdealSliceProj i_v (linearHomogIdeal H)
    let _ : IsClosedImmersion j := inferInstanceAs (IsClosedImmersion (pullback.fst _ _))
    let _ : LocallyOfFiniteType (j ≫ (Z ↘ Spec (.of K))) := inferInstance
    let _ : LocallyOfFinitePresentation (j ≫ (Z ↘ Spec (.of K))) := inferInstance
    (∃! x : homogIdealSlice i_v (linearHomogIdeal H),
      x ∉ (j ≫ (Z ↘ Spec (.of K))).smoothLocus) ∧
    (∀ x : homogIdealSlice i_v (linearHomogIdeal H),
      x ∉ (j ≫ (Z ↘ Spec (.of K))).smoothLocus →
      IsOrdinaryDoublePointAt d i_v H x ∧
      ∀ k (p : MvPolynomial (Fin (M + 1)) K), p ∈ projSpaceGraded K M k →
        (p ∈ (i_v (j x)).asHomogeneousIdeal ↔ eval (fun r ↦ eval H (pderiv r Δ)) p = 0)) := by
  let _ : Algebra K Γ(Z, U₀') := ((Z.baseRingToStructurePresheaf K).app (op U₀')).hom.toAlgebra
  let _ : Algebra.SmoothOfRelativeDimension d K Γ(Z, U₀') := hsm'
  let _ : IsDomain Γ(Z, U₀') := hdom'
  let j := homogIdealSliceProj i_v (linearHomogIdeal H)
  have _ : IsClosedImmersion j := inferInstanceAs (IsClosedImmersion (pullback.fst _ _))
  have _ : LocallyOfFiniteType (j ≫ (Z ↘ Spec (.of K))) := inferInstance
  have _ : LocallyOfFinitePresentation (j ≫ (Z ↘ Spec (.of K))) := inferInstance
  let D₀' (u : Fin d) : Derivation K Γ(Z, U₀') Γ(Z, U₀') :=
    (b₀'.coord u).compDer (KaehlerDifferential.D K Γ(Z, U₀'))
  let ev_star : Γ(Z, U₀') →ₐ[K] K := evL.comp e_A'K.symm.toAlgHom
  have hev_star_alg (a : A) : ev_star (algebraMap A Γ(Z, U₀') a) =
      evL (algebraMap A (Localization.Away Pdet) a) := by
    change evL (e_A'K.symm (algebraMap A Γ(Z, U₀') a)) = _
    rw [← he_A'_alg, AlgEquiv.symm_apply_apply]
  let f₀' := chartCoordAlgHom i_v r₀ U₀' hU₀'_le (TauCeti.dehomogenize r₀ (linearFormPoly H))
  have hHess_star : (Matrix.of fun u w : Fin d ↦ ev_star (D₀' u (D₀' w f₀'))).det ≠ 0 := by
    have hmat : (Matrix.of fun u w : Fin d ↦ ev_star (D₀' u (D₀' w f₀'))) =
        (Matrix.of fun u w : Fin d ↦
          evL (algebraMap A (Localization.Away Pdet) (D u (D w (∑ r, H r • v r))))) := by
      ext u w; simp only [Matrix.of_apply, f₀']; rw [hf₀'_eq H, hD₀'_alg, hD₀'_alg, hev_star_alg]
    rw [hmat]; exact hBodp evL hevL_0 hevL_1
  have hf_star_ne0 : f₀' ≠ 0 := fun h0 ↦ hHess_star <| by
    rw [show (Matrix.of fun u w : Fin d ↦ ev_star (D₀' u (D₀' w f₀'))) = 0 by
      ext u w; simp [h0], Matrix.det_zero]
  have hf_star_0 : ev_star f₀' = 0 := by
    dsimp only [f₀']; rw [hf₀'_eq H, hev_star_alg]; exact hevL_0
  have hDf_star_0 (u : Fin d) : ev_star (D₀' u f₀') = 0 := by
    dsimp only [f₀']; rw [hf₀'_eq H, hD₀'_alg, hev_star_alg]; exact hevL_1 u
  have hcrit := hypersurface_chart_smoothLocus_criteria i_v r₀ U₀' hU₀'_aff hU₀'_le H
    hsm' hdom' t₀' b₀' hb₀'
  obtain ⟨x_star, hx_star_U, hx_star_ker, hx_star_nsm⟩ :=
    hcrit.2.1 ev_star hf_star_ne0 hf_star_0 hDf_star_0
  have huniq : ∀ x : homogIdealSlice i_v (linearHomogIdeal H),
      x ∉ (j ≫ (Z ↘ Spec (.of K))).smoothLocus → x = x_star := fun x hx_nsm ↦ by
    have hjx_U0' : j x ∈ U₀' := hnsm_in x hx_nsm
    let Q : Ideal Γ(Z, U₀') := (hU₀'_aff.primeIdealOf ⟨j x, hjx_U0'⟩).asIdeal
    have hQ_pr : Q.IsPrime := (hU₀'_aff.primeIdealOf ⟨j x, hjx_U0'⟩).isPrime
    have hf_Q : f₀' ∈ Q :=
      mem_primeIdealOf_of_linearSlice_chart i_v H r₀ U₀' hU₀'_aff hU₀'_le x hjx_U0'
    have hDf_Q (u : Fin d) : D₀' u f₀' ∈ Q := by
      by_contra hnot; exact hx_nsm (hcrit.1 x hjx_U0' u hnot)
    have _ : Algebra.Smooth K Γ(Z, U₀') := Algebra.SmoothOfRelativeDimension.smooth d (R := K)
    have _ : Algebra.FiniteType K Γ(Z, U₀') := inferInstance
    obtain ⟨m_x, hm_x, hQm_x⟩ := Ideal.exists_le_maximal Q hQ_pr.ne_top
    obtain ⟨ev_x, hev_x⟩ := exists_algHom_ker_eq_of_isMaximal (K := K) m_x
    let ev_xL : Localization.Away Pdet →ₐ[K] K := ev_x.comp e_A'K.toAlgHom
    have hev_x0 : ev_xL (algebraMap A _ (∑ r, H r • v r)) = 0 := by
      change ev_x (e_A'K _) = 0; rw [he_A'_alg, ← hf₀'_eq H]
      exact RingHom.mem_ker.mp (hev_x.symm ▸ hQm_x hf_Q)
    have hev_x1 (u : Fin d) : ev_xL (algebraMap A _ (D u (∑ r, H r • v r))) = 0 := by
      change ev_x (e_A'K _) = 0; rw [he_A'_alg, ← hD₀'_alg, ← hf₀'_eq H]
      exact RingHom.mem_ker.mp (hev_x.symm ▸ hQm_x (hDf_Q u))
    have hHess_x : (Matrix.of fun u w : Fin d ↦ ev_x (D₀' u (D₀' w f₀'))).det ≠ 0 := by
      have hmat : (Matrix.of fun u w : Fin d ↦ ev_x (D₀' u (D₀' w f₀'))) =
          (Matrix.of fun u w : Fin d ↦
            ev_xL (algebraMap A (Localization.Away Pdet) (D u (D w (∑ r, H r • v r))))) := by
        ext u w; simp only [Matrix.of_apply]; change ev_x (D₀' u (D₀' w f₀')) = ev_x (e_A'K _)
        rw [he_A'_alg, ← hD₀'_alg, ← hD₀'_alg, ← hf₀'_eq H]
      rw [hmat]; exact hBodp ev_xL hev_x0 hev_x1
    have hQ_eq : Q = m_x := hcrit.2.2 Q m_x ev_x hf_Q hDf_Q hQm_x hev_x hHess_x
    obtain ⟨ψ_x, hψx_C, hψx_Φ⟩ := hKpt ev_xL H hev_x0 hev_x1
    have hcomp_ψ : ψ_x.comp Φ = aeval H :=
      MvPolynomial.algHom_ext fun i ↦ by rw [AlgHom.comp_apply, hψx_Φ i, aeval_X]
    have hev_eq : ev_x = ev_star := hev_unique ev_x ev_star fun r ↦ by
      have hbd := congrArg ψ_x (hbidual r)
      have hev_pd (s : Fin (M + 1)) : ψ_x (Φ (pderiv s Δ)) = eval H (pderiv s Δ) := by
        rw [← AlgHom.comp_apply, hcomp_ψ, aeval_eq_eval]
      rw [map_mul, hev_pd r, hev_pd r₀, hψx_C] at hbd
      have h1 : ev_x (algebraMap A Γ(Z, U₀') (v r)) * eval H (pderiv r₀ Δ) = eval H (pderiv r Δ) :=
        by rw [← he_A'_alg]; exact hbd.symm
      have h2 : ev_star (algebraMap A Γ(Z, U₀') (v r)) * eval H (pderiv r₀ Δ) =
          eval H (pderiv r Δ) := by rw [hev_star_alg]; exact hevL_bd r
      exact mul_right_cancel₀ hHB_r0 (h1.trans h2.symm)
    have hj_eq : j x = j x_star := by
      have hp_eq : hU₀'_aff.primeIdealOf ⟨j x, hjx_U0'⟩ =
          hU₀'_aff.primeIdealOf ⟨j x_star, hx_star_U⟩ := PrimeSpectrum.ext <| by
        change Q = (hU₀'_aff.primeIdealOf ⟨j x_star, hx_star_U⟩).asIdeal
        rw [hQ_eq, ← hev_x, hev_eq, hx_star_ker]
      have h := congrArg hU₀'_aff.fromSpec hp_eq
      rwa [hU₀'_aff.fromSpec_primeIdealOf ⟨j x, hjx_U0'⟩,
        hU₀'_aff.fromSpec_primeIdealOf ⟨j x_star, hx_star_U⟩] at h
    exact (IsClosedImmersion.isClosedEmbedding j).injective hj_eq
  refine ⟨⟨x_star, hx_star_nsm, huniq⟩, fun x hx_nsm ↦ ?_⟩
  rw [huniq x hx_nsm]
  refine ⟨⟨Nat.one_le_iff_ne_zero.mpr (NeZero.ne d),
      r₀, U₀', hU₀'_aff, hU₀'_le, hx_star_U, ev_star,
      fun u ↦ t₀' u - algebraMap K Γ(Z, U₀') (ev_star (t₀' u)), b₀', hx_star_ker.symm,
      fun u ↦ by
        rw [map_sub, ev_star.commutes, Algebra.algebraMap_self, RingHom.id_apply, sub_self],
      fun u ↦ by rw [map_sub, Derivation.map_algebraMap, sub_zero, hb₀' u],
      hf_star_0, hDf_star_0, hHess_star⟩,
    projSpace_point_mem_iff_eval_of_chart_ev i_v r₀ U₀' hU₀'_aff hU₀'_le hx_star_U ev_star
      hx_star_ker (fun r ↦ eval H (pderiv r Δ)) hHB_r0 fun a ↦ by
        rw [← hv_chart a, hev_star_alg]
        exact (eq_inv_mul_iff_mul_eq₀ hHB_r0).mpr (by rw [mul_comm]; exact hevL_bd _)⟩


/-- Transport an ODP witness across a `K`-algebra equivalence `e_alg : A₁ ≃ₐ[K] A₂`. -/
private lemma odp_transport_of_algEquiv {K A₁ A₂ : Type} [Field K] [CommRing A₁] [CommRing A₂]
    [Algebra K A₁] [Algebra K A₂] {d : ℕ} (e_alg : A₁ ≃ₐ[K] A₂) {f₁ : A₁} {f₂ : A₂}
    (hf : e_alg f₁ = f₂) {p₁ : Ideal A₁} {p₂ : Ideal A₂} (hp : p₂.comap e_alg.toRingHom = p₁)
    (ev₂ : A₂ →ₐ[K] K) (t₂ : Fin d → A₂) (b₂ : Module.Basis (Fin d) A₂ Ω[A₂⁄K])
    (hker₂ : RingHom.ker ev₂.toRingHom = p₂) (ht0₂ : ∀ r, ev₂ (t₂ r) = 0)
    (hb₂ : ∀ r, b₂ r = KaehlerDifferential.D K A₂ (t₂ r)) (hf0₂ : ev₂ f₂ = 0)
    (hDf0₂ : ∀ r, ev₂ (((b₂.coord r).compDer (KaehlerDifferential.D K A₂)) f₂) = 0)
    (hHess₂ : (Matrix.of fun r s : Fin d ↦
      ev₂ (((b₂.coord r).compDer (KaehlerDifferential.D K A₂))
        (((b₂.coord s).compDer (KaehlerDifferential.D K A₂)) f₂))).det ≠ 0) :
    ∃ (ev₁ : A₁ →ₐ[K] K) (t₁ : Fin d → A₁) (b₁ : Module.Basis (Fin d) A₁ Ω[A₁⁄K]),
      let D₁ : Fin d → Derivation K A₁ A₁ :=
        fun r ↦ (b₁.coord r).compDer (KaehlerDifferential.D K A₁)
      RingHom.ker ev₁.toRingHom = p₁ ∧ (∀ r, ev₁ (t₁ r) = 0) ∧
      (∀ r, b₁ r = KaehlerDifferential.D K A₁ (t₁ r)) ∧ ev₁ f₁ = 0 ∧
      (∀ r, ev₁ (D₁ r f₁) = 0) ∧ (Matrix.of fun r s : Fin d ↦ ev₁ (D₁ r (D₁ s f₁))).det ≠ 0 := by
  let _ : Algebra A₂ A₁ := e_alg.symm.toRingHom.toAlgebra
  have _ : IsScalarTower K A₂ A₁ :=
    IsScalarTower.of_algebraMap_eq fun c ↦ (e_alg.symm.commutes c).symm
  have _ : Algebra.FormallyEtale A₂ A₁ :=
    Algebra.FormallyEtale.of_equiv ({ e_alg.symm.toRingEquiv with commutes' := fun _ ↦ rfl } :
      A₂ ≃ₐ[A₂] A₁)
  let ev₁ : A₁ →ₐ[K] K := ev₂.comp e_alg.toAlgHom
  let t₁ (u : Fin d) : A₁ := e_alg.symm (t₂ u)
  let b₁ : Module.Basis (Fin d) A₁ Ω[A₁⁄K] := TauCeti.kaehlerBasisOfFormallyEtale K A₂ A₁ b₂
  let D₁ (u : Fin d) : Derivation K A₁ A₁ := (b₁.coord u).compDer (KaehlerDifferential.D K A₁)
  let D₂ (u : Fin d) : Derivation K A₂ A₂ := (b₂.coord u).compDer (KaehlerDifferential.D K A₂)
  have hD₁_eq (u : Fin d) (a₂ : A₂) : D₁ u (e_alg.symm a₂) = e_alg.symm (D₂ u a₂) := by
    change b₁.repr (KaehlerDifferential.D K A₁ (algebraMap A₂ A₁ a₂)) u = _
    rw [← KaehlerDifferential.map_D K K A₂ A₁, TauCeti.kaehlerBasisOfFormallyEtale_repr_map]; rfl
  have hD₁_app (u : Fin d) (a₁ : A₁) : D₁ u a₁ = e_alg.symm (D₂ u (e_alg a₁)) := by
    conv_lhs => rw [← e_alg.symm_apply_apply a₁]
    exact hD₁_eq u (e_alg a₁)
  refine ⟨ev₁, t₁, b₁, by rw [← hp, ← hker₂]; rfl, fun u ↦ by simpa [ev₁, t₁] using ht0₂ u,
    fun u ↦ by
      rw [TauCeti.kaehlerBasisOfFormallyEtale_apply K A₂ A₁ b₂, hb₂ u, KaehlerDifferential.map_D]
      rfl,
    by simpa [ev₁, hf] using hf0₂,
    fun u ↦ by
      change ev₂ (e_alg (D₁ u f₁)) = 0
      rw [hD₁_app, AlgEquiv.apply_symm_apply, hf]; exact hDf0₂ u, by
      have hM : (Matrix.of fun u w ↦ ev₁ (D₁ u (D₁ w f₁))) =
          Matrix.of fun u w ↦ ev₂ (D₂ u (D₂ w f₂)) := by
        ext u w; simp only [Matrix.of_apply]
        change ev₂ (e_alg (D₁ u (D₁ w f₁))) = _
        rw [hD₁_app, AlgEquiv.apply_symm_apply, hD₁_app, AlgEquiv.apply_symm_apply, hf]
      rw [hM]; exact hHess₂⟩


/-- Transport smoothness, unique non-smooth point, and `IsOrdinaryDoublePointAt` of a hyperplane
slice across a `Spec K`-isomorphism `e : Y₁ ≅ Y₂` compatible with embeddings `i₁, i₂`. -/
theorem odp_and_smooth_of_iso {K : Type} [Field K] [IsAlgClosed K] {M d : ℕ} {Y₁ Y₂ : Scheme.{0}}
    [Scheme.Over Y₁ (Spec (.of K))] [Scheme.Over Y₂ (Spec (.of K))]
    (i₁ : Y₁ ⟶ projSpace K M) [Scheme.Hom.IsOver i₁ (Spec (.of K))]
    (i₂ : Y₂ ⟶ projSpace K M) [Scheme.Hom.IsOver i₂ (Spec (.of K))]
    (e : Y₁ ≅ Y₂) (he_over : e.hom ≫ (Y₂ ↘ Spec (.of K)) = Y₁ ↘ Spec (.of K))
    (he_emb : e.hom ≫ i₂ = i₁) (H : Fin (M + 1) → K) :
    (SmoothOfRelativeDimension (d - 1)
        (homogIdealSliceProj i₂ (linearHomogIdeal H) ≫ (Y₂ ↘ Spec (.of K))) →
      SmoothOfRelativeDimension (d - 1)
        (homogIdealSliceProj i₁ (linearHomogIdeal H) ≫ (Y₁ ↘ Spec (.of K)))) ∧
    (∀ [LocallyOfFiniteType (Y₁ ↘ Spec (.of K))] [LocallyOfFiniteType (Y₂ ↘ Spec (.of K))],
      let j₁ := homogIdealSliceProj i₁ (linearHomogIdeal H)
      let j₂ := homogIdealSliceProj i₂ (linearHomogIdeal H)
      let _ : IsClosedImmersion j₁ := inferInstanceAs (IsClosedImmersion (pullback.fst _ _))
      let _ : IsClosedImmersion j₂ := inferInstanceAs (IsClosedImmersion (pullback.fst _ _))
      let _ : LocallyOfFiniteType (j₁ ≫ (Y₁ ↘ Spec (.of K))) := inferInstance
      let _ : LocallyOfFinitePresentation (j₁ ≫ (Y₁ ↘ Spec (.of K))) := inferInstance
      let _ : LocallyOfFiniteType (j₂ ≫ (Y₂ ↘ Spec (.of K))) := inferInstance
      let _ : LocallyOfFinitePresentation (j₂ ≫ (Y₂ ↘ Spec (.of K))) := inferInstance
      ((∃! x, x ∉ (j₂ ≫ (Y₂ ↘ Spec (.of K))).smoothLocus) ∧
        (∀ x, x ∉ (j₂ ≫ (Y₂ ↘ Spec (.of K))).smoothLocus → IsOrdinaryDoublePointAt d i₂ H x)) →
      (∃! x, x ∉ (j₁ ≫ (Y₁ ↘ Spec (.of K))).smoothLocus) ∧
        (∀ x, x ∉ (j₁ ≫ (Y₁ ↘ Spec (.of K))).smoothLocus → IsOrdinaryDoublePointAt d i₁ H x)) := by
  let j₁ := homogIdealSliceProj i₁ (linearHomogIdeal H)
  let j₂ := homogIdealSliceProj i₂ (linearHomogIdeal H)
  let e_H : homogIdealSlice i₁ (linearHomogIdeal H) ≅ homogIdealSlice i₂ (linearHomogIdeal H) :=
    { hom := pullback.lift (j₁ ≫ e.hom) (pullback.snd i₁ _)
        (by rw [Category.assoc, he_emb, pullback.condition])
      inv := pullback.lift (j₂ ≫ e.inv) (pullback.snd i₂ _)
        (by rw [Category.assoc, (Iso.inv_comp_eq _).mpr he_emb.symm, pullback.condition])
      hom_inv_id := pullback.hom_ext
        (by rw [Category.assoc, pullback.lift_fst, ← Category.assoc, pullback.lift_fst,
          Category.assoc, Iso.hom_inv_id, Category.comp_id, Category.id_comp])
        (by rw [Category.assoc, pullback.lift_snd, pullback.lift_snd, Category.id_comp])
      inv_hom_id := pullback.hom_ext
        (by rw [Category.assoc, pullback.lift_fst, ← Category.assoc, pullback.lift_fst,
          Category.assoc, Iso.inv_hom_id, Category.comp_id, Category.id_comp])
        (by rw [Category.assoc, pullback.lift_snd, pullback.lift_snd, Category.id_comp]) }
  have heH_j : e_H.hom ≫ j₂ = j₁ ≫ e.hom := pullback.lift_fst _ _ _
  have heH_over : e_H.hom ≫ j₂ ≫ (Y₂ ↘ Spec (.of K)) = j₁ ≫ (Y₁ ↘ Spec (.of K)) := by
    rw [← Category.assoc, heH_j, Category.assoc, he_over]
  have _ : IsIso e_H.hom := Iso.isIso_hom e_H
  refine ⟨fun _ ↦ by
    rw [← heH_over]; simpa using smoothOfRelativeDimension_comp 0 (d - 1) e_H.hom
      (j₂ ≫ (Y₂ ↘ Spec (.of K))), ?_⟩
  intro _ _; dsimp only; rintro ⟨⟨x₂, hx₂_nsm, hx₂_uniq⟩, hodp₂⟩
  have hsm_iff (x₁ : homogIdealSlice i₁ (linearHomogIdeal H)) :
      x₁ ∈ (j₁ ≫ (Y₁ ↘ Spec (.of K))).smoothLocus ↔
        e_H.hom x₁ ∈ (j₂ ≫ (Y₂ ↘ Spec (.of K))).smoothLocus := by
    let X₁ := homogIdealSlice i₁ (linearHomogIdeal H)
    let X₂ := homogIdealSlice i₂ (linearHomogIdeal H)
    let _ : X₁.Over (Spec (.of K)) := ⟨j₁ ≫ (Y₁ ↘ Spec (.of K))⟩
    let _ : X₂.Over (Spec (.of K)) := ⟨j₂ ≫ (Y₂ ↘ Spec (.of K))⟩
    have _ : IsClosedImmersion j₁ := inferInstanceAs (IsClosedImmersion (pullback.fst _ _))
    have _ : IsClosedImmersion j₂ := inferInstanceAs (IsClosedImmersion (pullback.fst _ _))
    have _ : LocallyOfFiniteType (X₁ ↘ Spec (.of K)) :=
      MorphismProperty.comp_mem _ _ _ inferInstance inferInstance
    have _ : LocallyOfFiniteType (X₂ ↘ Spec (.of K)) :=
      MorphismProperty.comp_mem _ _ _ inferInstance inferInstance
    change x₁ ∈ (X₁ ↘ Spec (.of K)).smoothLocus ↔ e_H.hom x₁ ∈ (X₂ ↘ Spec (.of K)).smoothLocus
    rw [mem_smoothLocus_iff_isRegularLocalRing_stalk x₁,
      mem_smoothLocus_iff_isRegularLocalRing_stalk (e_H.hom x₁)]
    let eqv : X₂.presheaf.stalk (e_H.hom x₁) ≃+* X₁.presheaf.stalk x₁ :=
      (asIso (e_H.hom.stalkMap x₁)).commRingCatIsoToRingEquiv
    exact ⟨fun _ ↦ IsRegularLocalRing.of_ringEquiv eqv.symm,
      fun _ ↦ IsRegularLocalRing.of_ringEquiv eqv⟩
  have hinv_hom (z : homogIdealSlice i₂ (linearHomogIdeal H)) : e_H.hom (e_H.inv z) = z := by
    change (e_H.inv ≫ e_H.hom) z = z; rw [Iso.inv_hom_id]; rfl
  refine ⟨⟨e_H.inv x₂, fun h ↦ hx₂_nsm (hinv_hom x₂ ▸ (hsm_iff (e_H.inv x₂)).mp h),
      fun x₁ hx₁ ↦ by
        have h1 := congrArg e_H.inv (hx₂_uniq (e_H.hom x₁) fun h ↦ hx₁ ((hsm_iff x₁).mpr h))
        change (e_H.hom ≫ e_H.inv) x₁ = e_H.inv x₂ at h1; rwa [Iso.hom_inv_id] at h1⟩,
    fun x₁ hx₁ ↦ ?_⟩
  obtain ⟨hd1, l, U₂, hU₂_aff, hU₂_le, hx₂_U, ev₂, t₂, b₂, hker₂, ht0₂, hb₂, hf0₂, hDf0₂,
      hHess₂⟩ := hodp₂ (e_H.hom x₁) fun h ↦ hx₁ ((hsm_iff x₁).mpr h)
  let U₁ : Y₁.Opens := e.hom ⁻¹ᵁ U₂
  have hU₁_aff : IsAffineOpen U₁ := hU₂_aff.preimage e.hom
  have hU₁_le : U₁ ≤ i₁ ⁻¹ᵁ Proj.basicOpen (projSpaceGraded K M) (X l) := fun y hy ↦ by
    change i₁ y ∈ Proj.basicOpen (projSpaceGraded K M) (X l)
    rw [show i₁ y = i₂ (e.hom y) by rw [← he_emb]; rfl]; exact hU₂_le hy
  have hx₁_U : j₁ x₁ ∈ U₁ := by
    change e.hom (j₁ x₁) ∈ U₂
    rwa [show e.hom (j₁ x₁) = j₂ (e_H.hom x₁) by
      change (j₁ ≫ e.hom) x₁ = (e_H.hom ≫ j₂) x₁; rw [heH_j]]
  let _ : Algebra K Γ(Y₁, U₁) := ((Y₁.baseRingToStructurePresheaf K).app (op U₁)).hom.toAlgebra
  let _ : Algebra K Γ(Y₂, U₂) := ((Y₂.baseRingToStructurePresheaf K).app (op U₂)).hom.toAlgebra
  let φ_iso : Γ(Y₂, U₂) ≅ Γ(Y₁, U₁) := asIso (e.hom.app U₂)
  have hφ_comm (c_k : K) :
      φ_iso.hom.hom (algebraMap K Γ(Y₂, U₂) c_k) = algebraMap K Γ(Y₁, U₁) c_k :=
    ConcreteCategory.congr_hom
      (show ((Y₂.baseRingToStructurePresheaf K).app (op U₂)) ≫ φ_iso.hom =
          (Y₁.baseRingToStructurePresheaf K).app (op U₁) by
        rw [Scheme.baseRingToStructurePresheaf_app_eq_appLE,
          Scheme.baseRingToStructurePresheaf_app_eq_appLE, Category.assoc]
        dsimp only [φ_iso, asIso_hom]; rw [Scheme.Hom.app_eq_appLE]
        exact congrArg _ ((Scheme.Hom.appLE_comp_appLE e.hom (Y₂ ↘ Spec (.of K)) ⊤ U₂ U₁ _ _).trans
          (by congr 1))) c_k
  let e_alg : Γ(Y₂, U₂) ≃ₐ[K] Γ(Y₁, U₁) :=
    { φ_iso.commRingCatIsoToRingEquiv with commutes' := hφ_comm }
  have hchart_eq (p : MvPolynomial (Fin M) K) :
      e_alg.symm (chartCoordAlgHom i₁ l U₁ hU₁_le p) = chartCoordAlgHom i₂ l U₂ hU₂_le p := by
    apply e_alg.injective; rw [AlgEquiv.apply_symm_apply]
    have hspec : Spec.map (ofHom (chartCoordAlgHom i₂ l U₂ hU₂_le).toRingHom ≫ φ_iso.hom) =
        Spec.map (ofHom (chartCoordAlgHom i₁ l U₁ hU₁_le).toRingHom) := by
      rw [Spec.map_comp, ← cancel_epi hU₁_aff.isoSpec.hom,
        SpecMap_chartCoordAlgHom i₁ l U₁ hU₁_aff hU₁_le, ← Category.assoc]
      have h2 : hU₁_aff.isoSpec.hom ≫ Spec.map φ_iso.hom =
          (e.hom.resLE U₂ U₁ le_rfl) ≫ hU₂_aff.isoSpec.hom := by
        rw [← cancel_mono hU₂_aff.fromSpec, Category.assoc, Category.assoc,
          hU₂_aff.isoSpec_hom_fromSpec,
          show φ_iso.hom = e.hom.appLE U₂ U₁ le_rfl from Scheme.Hom.app_eq_appLE e.hom,
          IsAffineOpen.SpecMap_appLE_fromSpec e.hom hU₂_aff hU₁_aff le_rfl,
          hU₁_aff.isoSpec_hom_fromSpec_assoc]
        exact (Scheme.Hom.resLE_comp_ι e.hom le_rfl).symm
      rw [h2, Category.assoc, SpecMap_chartCoordAlgHom i₂ l U₂ hU₂_aff hU₂_le, ← Category.assoc]
      exact congrArg (· ≫ _) ((Scheme.Hom.resLE_comp_resLE e.hom le_rfl i₂ hU₂_le).trans (by
        rw [← cancel_mono (Proj.basicOpen (projSpaceGraded K M) (X l)).ι,
          Scheme.Hom.resLE_comp_ι, Scheme.Hom.resLE_comp_ι, he_emb]))
    exact (ConcreteCategory.congr_hom (Spec.map_injective hspec) p).symm
  have hcomap : (hU₂_aff.primeIdealOf ⟨j₂ (e_H.hom x₁), hx₂_U⟩).asIdeal.comap e_alg.symm.toRingHom =
      (hU₁_aff.primeIdealOf ⟨j₁ x₁, hx₁_U⟩).asIdeal := by
    have hspec : Spec.map φ_iso.hom (hU₁_aff.primeIdealOf ⟨j₁ x₁, hx₁_U⟩) =
        hU₂_aff.primeIdealOf ⟨j₂ (e_H.hom x₁), hx₂_U⟩ := by
      apply hU₂_aff.fromSpec.isOpenEmbedding.injective
      have hcomm := congrArg (fun f : Spec Γ(Y₁, U₁) ⟶ Y₂ ↦
          f (hU₁_aff.primeIdealOf ⟨j₁ x₁, hx₁_U⟩))
        (IsAffineOpen.SpecMap_appLE_fromSpec e.hom hU₂_aff hU₁_aff le_rfl)
      rw [show φ_iso.hom = e.hom.appLE U₂ U₁ le_rfl from Scheme.Hom.app_eq_appLE e.hom]
      refine hcomm.trans ?_
      change e.hom (hU₁_aff.fromSpec (hU₁_aff.primeIdealOf ⟨j₁ x₁, hx₁_U⟩)) = _
      rw [hU₁_aff.fromSpec_primeIdealOf, hU₂_aff.fromSpec_primeIdealOf]
      change (j₁ ≫ e.hom) x₁ = (e_H.hom ≫ j₂) x₁; rw [heH_j]
    ext a; rw [Ideal.mem_comap, ← congrArg PrimeSpectrum.asIdeal hspec]
    change φ_iso.hom.hom (e_alg.symm a) ∈ (hU₁_aff.primeIdealOf ⟨j₁ x₁, hx₁_U⟩).asIdeal ↔ _
    exact iff_of_eq (congrArg (· ∈ _) (e_alg.apply_symm_apply a))
  exact ⟨hd1, l, U₁, hU₁_aff, hU₁_le, hx₁_U, odp_transport_of_algEquiv e_alg.symm (hchart_eq _)
    hcomap ev₂ t₂ b₂ hker₂ ht0₂ hb₂ hf0₂ hDf0₂ hHess₂⟩

end VeroneseDualHypersurfaces

end PaperLib.AlgebraicGeometry.Cohomology.Etale
