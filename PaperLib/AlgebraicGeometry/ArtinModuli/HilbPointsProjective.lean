module

public import PaperLib.AlgebraicGeometry.ArtinModuli.HilbGrassLocus

import PaperLib.AlgebraicGeometry.ArtinModuli.HilbAffineChart
import PaperLib.AlgebraicGeometry.Morphisms.Projective
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import TauCeti.AlgebraicGeometry.Descent.MorphismProperty

/-!
# Quasi-Projectivity of `Hilb^n(X)`

This module completes the proof that the Hilbert scheme of `n` points on any quasi-projective
scheme `X` over a field `k` is quasi-projective over `Spec k`:

1. **Chartwise closed immersion and infinite-field chart coverage**: over any field `K` and any
   `L ∈ 𝒜_K 1`, `b : Fin (m + 1) → 𝒜_K m`, the preimage of the Grassmannian chart `chartι K (b * L)`
   under `hilbProjToGrass K N m` is the affine Hilbert chart
   `Spec (HilbChartRing K (Away 𝒜_K (1 * L)) (m + 1) x_b)`, and the induced morphism into
   `Spec (ChartAlgebra K (b * L))` is a closed immersion (`exists_closedImmersion_pullback_chart`).
2. **Immersion by fpqc descent and quasi-projectivity**: passing to `K := AlgebraicClosure k`
   (which is infinite), `hilbProjToGrass K N m` factors as a closed immersion into the preimage
   of `grassProjOpenLocus k N m`. By fpqc descent of `IsClosedImmersion`, `hilbProjToGrass k N m`
   is a locally closed immersion (`isImmersion_hilbProjToGrass`), hence `Hilb^n(ℙ^N_k)` and
   `Hilb^n(X)` are quasi-projective over `Spec k` (`isQuasiProjective_hilbPointsRepQuasiProj`).

## Main declarations

- `TauCeti.AlgebraicGeometry.isImmersion_hilbProjToGrass`
- `TauCeti.AlgebraicGeometry.isQuasiProjective_hilbPointsRepProj`
- `TauCeti.AlgebraicGeometry.isQuasiProjective_hilbPointsRepQuasiProj`
-/

public section

universe u

open CategoryTheory Limits AlgebraicGeometry TensorProduct HomogeneousLocalization
open Module.Grassmannian

namespace TauCeti.AlgebraicGeometry

attribute [local instance] MvPolynomial.gradedAlgebra

/-! ### 1. Factorization and chartwise closed immersion over infinite fields -/

section ChartwiseClosedImmersion

/-- Over any ring `R` and linear form `L ∈ 𝒜_R 1`, `projSectionMap R N 1 1 L` maps `L` to `1`
in `Away 𝒜_R (1 * L)`. -/
private lemma projSectionMap_one_L_self {R : Type u} [CommRing R] {N : ℕ} (L : ProjHomog R N 1) :
    projSectionMap R N 1 (D := 0) (SetLike.one_mem_graded (ProjHomog R N)) L.2 L = 1 := by
  apply HomogeneousLocalization.val_injective
  rw [projSectionMap_one_L_apply, val_one, ← Localization.mk_one, Localization.mk_eq_mk_iff,
    Localization.r_iff_exists]
  exact ⟨1, by simp⟩

/-- Over any field `K` and linear form `L ∈ 𝒜_K 1`, the elements
`g a := projSectionMap K N 1 1 L (X a)` generate `Away (ProjHomog K N) (1 * L)` as a `K`-algebra. -/
private lemma adjoin_projSectionMap_X_eq_top {K : Type u} [Field K] {N : ℕ}
    (L : ProjHomog K N 1) :
    let h1 : (1 : MvPolynomial (Fin (N + 1)) K) ∈ ProjHomog K N 0 :=
      SetLike.one_mem_graded (ProjHomog K N)
    Algebra.adjoin K
      (Set.range fun a : Fin (N + 1) ↦
        projSectionMap K N 1 (D := 0) h1 L.2
          ⟨MvPolynomial.X a,
            (MvPolynomial.mem_homogeneousSubmodule _ _).mpr
              (MvPolynomial.isHomogeneous_X K a)⟩) = ⊤ := by
  intro h1
  let g : Fin (N + 1) → Away (ProjHomog K N) (1 * L.1) := fun a ↦
    projSectionMap K N 1 (D := 0) h1 L.2
      ⟨MvPolynomial.X a,
        (MvPolynomial.mem_homogeneousSubmodule _ _).mpr (MvPolynomial.isHomogeneous_X K a)⟩
  let A₀ := Algebra.adjoin K (Set.range g)
  have hdeg : ∀ (r : ℕ) (P : ProjHomog K N r), projSectionMap K N r h1 L.2 P ∈ A₀ := by
    intro r
    induction r with
    | zero =>
      intro P
      have hP0 : P = (P.1.coeff 0) •
          (⟨1, SetLike.one_mem_graded (ProjHomog K N)⟩ : ProjHomog K N 0) := by
        apply Subtype.ext
        have hhom : P.1.IsHomogeneous 0 :=
          (MvPolynomial.mem_homogeneousSubmodule _ _).mp P.2
        ext d
        by_cases hd : d = 0
        · subst hd; simp
        · have hne : Finsupp.weight (1 : Fin (N + 1) → ℕ) d ≠ 0 := by
            intro h0
            apply hd
            ext i
            have hi : d i ≤ ∑ j ∈ d.support, d j := by
              by_cases hi' : i ∈ d.support
              · exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hi'
              · simp [Finsupp.notMem_support_iff.mp hi']
            have hsum : ∑ j ∈ d.support, d j = 0 := by
              simpa [Finsupp.weight_apply, Finsupp.sum] using h0
            change d i = 0
            omega
          have h0 : P.1.coeff d = 0 := by_contra fun hc ↦ hne (hhom hc)
          rw [h0]
          simp [MvPolynomial.coeff_one, Ne.symm hd]
      rw [hP0, map_smul, projSectionMap_one_zero]
      exact A₀.smul_mem A₀.one_mem _
    | succ k ih =>
      intro P
      have hP : P.1 = ∑ d ∈ P.1.support, MvPolynomial.monomial d (P.1.coeff d) :=
        P.1.as_sum
      have hmon : ∀ (d : Fin (N + 1) →₀ ℕ) (hd : Finsupp.weight (1 : Fin (N + 1) → ℕ) d = k + 1)
          (c : K),
          projSectionMap K N (k + 1) h1 L.2
            ⟨MvPolynomial.monomial d c,
              (MvPolynomial.mem_homogeneousSubmodule _ _).mpr
                (MvPolynomial.isWeightedHomogeneous_monomial 1 d c hd)⟩ ∈ A₀ := by
        intro d hd c
        have hne : d ≠ 0 := by
          intro h0; rw [h0, map_zero] at hd; omega
        obtain ⟨a, ha⟩ : ∃ a, d a ≠ 0 := by
          by_contra hall
          push Not at hall
          exact hne (Finsupp.ext hall)
        let d' : Fin (N + 1) →₀ ℕ := d - Finsupp.single a 1
        have hd_eq : d = d' + Finsupp.single a 1 := by
          ext j
          by_cases hj : j = a
          · subst hj; simp [d']; omega
          · simp [d', Ne.symm hj]
        have hd' : Finsupp.weight (1 : Fin (N + 1) → ℕ) d' = k := by
          have hw := congrArg (Finsupp.weight (1 : Fin (N + 1) → ℕ)) hd_eq
          have hw1 : Finsupp.weight (1 : Fin (N + 1) → ℕ) (Finsupp.single a 1) = 1 := by
            simp [Finsupp.weight_apply]
          rw [map_add, hw1] at hw
          omega
        let Q : ProjHomog K N k := ⟨MvPolynomial.monomial d' c,
          (MvPolynomial.mem_homogeneousSubmodule _ _).mpr
            (MvPolynomial.isWeightedHomogeneous_monomial 1 d' c hd')⟩
        let Xa : ProjHomog K N 1 := ⟨MvPolynomial.X a,
          (MvPolynomial.mem_homogeneousSubmodule _ _).mpr (MvPolynomial.isHomogeneous_X K a)⟩
        have hmul : (⟨MvPolynomial.monomial d c,
            (MvPolynomial.mem_homogeneousSubmodule _ _).mpr
              (MvPolynomial.isWeightedHomogeneous_monomial 1 d c hd)⟩ : ProjHomog K N (k + 1)) =
            ⟨Q.1 * Xa.1, mul_mem_projHomog Q.2 Xa.2⟩ := by
          apply Subtype.ext
          change MvPolynomial.monomial d c = MvPolynomial.monomial d' c * MvPolynomial.X a
          rw [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one, ← hd_eq]
        rw [hmul, projSectionMap_mul]
        exact A₀.mul_mem (ih Q) (Algebra.subset_adjoin ⟨a, rfl⟩)
      have hhom : P.1.IsHomogeneous (k + 1) :=
        (MvPolynomial.mem_homogeneousSubmodule _ _).mp P.2
      have hP_sum : P = ∑ d : P.1.support,
          (⟨MvPolynomial.monomial d.1 (P.1.coeff d.1),
            (MvPolynomial.mem_homogeneousSubmodule _ _).mpr
              (MvPolynomial.isWeightedHomogeneous_monomial 1 d.1 (P.1.coeff d.1)
                (hhom (MvPolynomial.mem_support_iff.mp d.2)))⟩ :
            ProjHomog K N (k + 1)) := by
        rw [← SetLike.coe_eq_coe, Submodule.coe_sum]
        exact hP.trans (Finset.sum_coe_sort P.1.support
          (fun d ↦ MvPolynomial.monomial d (P.1.coeff d))).symm
      rw [hP_sum, map_sum]
      refine A₀.sum_mem fun d _ ↦
        hmon d.1 (hhom (MvPolynomial.mem_support_iff.mp d.2)) (P.1.coeff d.1)
  rw [eq_top_iff]
  intro s _
  have h1L : 1 * L.1 ∈ ProjHomog K N 1 := coprime_mul_deg h1 L.2
  obtain ⟨r, P, hP, rfl⟩ := Away.mk_surjective (ProjHomog K N) h1L s
  have hP' : P ∈ ProjHomog K N r := by simpa only [smul_eq_mul, mul_one] using hP
  have hseq : Away.mk (ProjHomog K N) h1L r P hP = projSectionMap K N r h1 L.2 ⟨P, hP'⟩ := by
    apply HomogeneousLocalization.val_injective
    rw [Away.val_mk, projSectionMap_one_L_apply]
  rw [hseq]
  exact hdeg r ⟨P, hP'⟩

/-- The canonical map `Spec (FractionRing (A ⧸ p)) ⟶ Spec A` sends the closed point to `p`. -/
private lemma specMap_fractionRingQuot_closedPoint {K A : Type u} [Field K] [CommRing A]
    [Algebra K A] (p : PrimeSpectrum A) [p.asIdeal.IsPrime] :
    Spec.map (CommRingCat.ofHom
        ((IsScalarTower.toAlgHom K (A ⧸ p.asIdeal) (FractionRing (A ⧸ p.asIdeal))).comp
          (Ideal.Quotient.mkₐ K p.asIdeal)).toRingHom)
      (IsLocalRing.closedPoint (FractionRing (A ⧸ p.asIdeal))) = p := by
  apply PrimeSpectrum.ext
  ext a
  change algebraMap (A ⧸ p.asIdeal) (FractionRing (A ⧸ p.asIdeal))
      (Ideal.Quotient.mk p.asIdeal a) ∈
    IsLocalRing.maximalIdeal (FractionRing (A ⧸ p.asIdeal)) ↔ a ∈ p.asIdeal
  rw [IsLocalRing.maximalIdeal_eq_bot, Ideal.mem_bot,
    map_eq_zero_iff _ (IsFractionRing.injective (A ⧸ p.asIdeal) _),
    Ideal.Quotient.eq_zero_iff_mem]

/-- Field-point core of `range_hilbProjToGrass_subset_openLocus` with abstract field `E`. -/
private lemma range_hilbProjToGrass_mem_openLocus_of_field {K E : Type u} [Field K] [Infinite K]
    [Field E] [Algebra K E] {N m : ℕ} (idx : CoprimeProjIdx K N)
    (x₀ : Fin (m + 1) → Away (ProjHomog K N) (idx.F₁ * idx.F₂))
    (p : PrimeSpectrum (HilbChartRing K (Away (ProjHomog K N) (idx.F₁ * idx.F₂)) (m + 1) x₀))
    (φ : HilbChartRing K (Away (ProjHomog K N) (idx.F₁ * idx.F₂)) (m + 1) x₀ →ₐ[K] E)
    (hφ_pt : Spec.map (CommRingCat.ofHom φ.toRingHom) (IsLocalRing.closedPoint E) = p) :
    hilbProjToGrass K N m
        (hilbProjChartι K (coprime_mul_deg idx.hF₁ idx.hF₂) (Nat.succ_pos _) (m + 1)
          (hilbChartι K (Away (ProjHomog K N) (idx.F₁ * idx.F₂)) (m + 1) x₀ p)) ∈
      ((⨆ q : ProjHomog K N 1 × (Fin (m + 1) → ProjHomog K N m),
        (chartι K (fun i ↦
          (⟨(q.2 i).1 * q.1.1, mul_mem_projHomog (q.2 i).2 q.1.2⟩ :
            ProjHomog K N (m + 1)))).opensRange :
        (Module.Grassmannian.scheme K (ProjHomog K N (m + 1)) (m + 1)).Opens) : Set _) := by
  let F := idx.F₁ * idx.F₂
  have hF : F ∈ ProjHomog K N (2 * idx.D + 1) := coprime_mul_deg idx.hF₁ idx.hF₂
  let N_E := (hilbChartHomEquiv K (Away (ProjHomog K N) F) (m + 1) x₀ E φ).1
  have hN_E : N_E.hilbIdealLocus = ⊥ :=
    (hilbChartHomEquiv K (Away (ProjHomog K N) F) (m + 1) x₀ E φ).2.2
  let Q := (E ⊗[K] Away (ProjHomog K N) F) ⧸ N_E.hilbIdeal hN_E
  let π : E ⊗[K] Away (ProjHomog K N) F →ₐ[E] Q := Ideal.Quotient.mkₐ E (N_E.hilbIdeal hN_E)
  have hdim : Module.finrank E Q = m + 1 := by
    have hr := rankAtStalk_quotient_hilbIdeal N_E hN_E (IsLocalRing.closedPoint E)
    rw [Module.rankAtStalk_eq_finrank_of_free] at hr
    exact hr
  obtain ⟨L, hu, hsurj_m, hsurj_mp⟩ :=
    exists_linearForm_unit_and_surj_over_infinite_subfield idx.hF₁ idx.hF₂ π
      Ideal.Quotient.mk_surjective hdim
  let ψ_m : ProjHomog K N m → Q := fun P ↦ π ((1 : E) ⊗ₜ[K] projSectionMap K N m idx.hF₁ idx.hF₂ P)
  have hspan_m : Submodule.span E (Set.range ψ_m) = ⊤ := by
    rw [eq_top_iff]
    rintro q -
    obtain ⟨w, rfl⟩ := hsurj_m q
    induction w using TensorProduct.inductionOn with
    | tmul c P =>
      have hsm : c ⊗ₜ[K] P = c • ((1 : E) ⊗ₜ[K] P) := by rw [smul_tmul', smul_eq_mul, mul_one]
      rw [hsm, map_smul]
      exact Submodule.smul_mem _ c (Submodule.subset_span ⟨P, rfl⟩)
    | add u v hu' hv' => rw [map_add]; exact Submodule.add_mem _ hu' hv'
  obtain ⟨I_set, hI_sub, hI_span, hI_li⟩ := exists_linearIndependent E (Set.range ψ_m)
  have hI_top : Submodule.span E I_set = ⊤ := hI_span.trans hspan_m
  let B_Q : Module.Basis I_set E Q :=
    Module.Basis.mk hI_li (by rw [Subtype.range_coe]; exact hI_top.ge)
  have hfin_Q : Module.Finite E Q := Module.finite_of_finrank_pos (by omega)
  have _ : Finite I_set := B_Q.finite_index_of_rank_lt_aleph0 (Module.rank_lt_aleph0 E Q)
  let _ : Fintype I_set := Fintype.ofFinite I_set
  have hcard : Fintype.card I_set = m + 1 := by
    rw [← Module.finrank_eq_card_basis B_Q, hdim]
  let e_idx : Fin (m + 1) ≃ I_set := (Fintype.equivFinOfCardEq hcard).symm
  have hb_ex : ∀ i : Fin (m + 1), ∃ P : ProjHomog K N m, ψ_m P = (e_idx i).1 := fun i ↦
    hI_sub (e_idx i).2
  choose b hb using hb_ex
  let u_unit : Qˣ := hu.unit
  let mul_u : Q ≃ₗ[E] Q :=
    { toFun := fun q ↦ q * (u_unit : Q)
      invFun := fun q ↦ q * ((u_unit⁻¹ : Qˣ) : Q)
      map_add' := fun _ _ ↦ add_mul _ _ _
      map_smul' := fun c q ↦ by simp [Algebra.smul_def, mul_assoc]
      left_inv := fun q ↦ by simp [mul_assoc]
      right_inv := fun q ↦ by simp [mul_assoc] }
  let z : Fin (m + 1) → ProjHomog K N (m + 1) :=
    fun i ↦ ⟨(b i).1 * L.1, mul_mem_projHomog (b i).2 L.2⟩
  let N_G := hilbProjGrassPoint idx.hF₁ idx.hF₂ N_E hN_E
  have hNG_chart : N_G ∈ chart E (fun i ↦ (1 : E) ⊗ₜ[K] z i) := by
    let f_G : E ⊗[K] ProjHomog K N (m + 1) →ₗ[E] Q :=
      π.toLinearMap ∘ₗ LinearMap.baseChange E (projSectionMap K N (m + 1) idx.hF₁ idx.hF₂)
    have hker_fG : LinearMap.ker f_G = N_G.toSubmodule := by
      ext w
      rw [LinearMap.mem_ker, mem_toSubmodule_hilbProjGrassPoint_iff_hilbIdeal]
      exact Ideal.Quotient.eq_zero_iff_mem
    let e_Q : ((E ⊗[K] ProjHomog K N (m + 1)) ⧸ N_G.toSubmodule) ≃ₗ[E] Q :=
      (Submodule.quotEquivOfEq _ _ hker_fG.symm).trans (f_G.quotKerEquivOfSurjective hsurj_mp)
    have hf_basis : e_Q ∘ (N_G.toSubmodule.mkQ ∘ₗ
        Fintype.linearCombination E (fun i ↦ (1 : E) ⊗ₜ[K] z i)) =
        mul_u ∘ (B_Q.equivFun.symm ∘ LinearEquiv.funCongrLeft E E e_idx.symm) := by
      funext v
      simp only [Function.comp_apply, LinearMap.coe_comp, Fintype.linearCombination_apply,
        map_sum, map_smul]
      have h_rhs : mul_u (B_Q.equivFun.symm ((LinearEquiv.funCongrLeft E E e_idx.symm) v)) =
          ∑ i : Fin (m + 1), v i • mul_u (B_Q (e_idx i)) := by
        rw [B_Q.equivFun_symm_apply, map_sum]
        refine (Fintype.sum_equiv e_idx (fun i ↦ v i • mul_u (B_Q (e_idx i)))
          (fun j ↦ mul_u ((LinearEquiv.funCongrLeft E E e_idx.symm) v j • B_Q j)) fun i ↦ ?_).symm
        simp only [LinearEquiv.funCongrLeft_apply, LinearMap.funLeft_apply,
          Equiv.symm_apply_apply, map_smul]
      rw [h_rhs]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      congr 1
      change π ((1 : E) ⊗ₜ[K] projSectionMap K N (m + 1) idx.hF₁ idx.hF₂ (z i)) =
        (B_Q (e_idx i) : Q) * (u_unit : Q)
      rw [show (B_Q (e_idx i) : Q) = (e_idx i).1 from Module.Basis.mk_apply _ _ _, ← hb i]
      dsimp only [z, ψ_m, u_unit]
      rw [projSectionMap_mul, IsUnit.unit_spec]
      calc π ((1 : E) ⊗ₜ[K]
            (projSectionMap K N m idx.hF₁ idx.hF₂ (b i) *
              projSectionMap K N 1 idx.hF₁ idx.hF₂ L))
        _ = π (((1 : E) * 1) ⊗ₜ[K]
              (projSectionMap K N m idx.hF₁ idx.hF₂ (b i) *
                projSectionMap K N 1 idx.hF₁ idx.hF₂ L)) := by rw [mul_one]
        _ = _ := by rw [← Algebra.TensorProduct.tmul_mul_tmul, map_mul]
    rw [mem_chart_iff]
    have hbij : Function.Bijective (e_Q ∘ (N_G.toSubmodule.mkQ ∘ₗ
        Fintype.linearCombination E (fun i ↦ (1 : E) ⊗ₜ[K] z i))) := by
      rw [hf_basis]
      exact mul_u.bijective.comp (B_Q.equivFun.symm.bijective.comp
        (LinearEquiv.funCongrLeft E E e_idx.symm).bijective)
    exact (EquivLike.comp_bijective _ e_Q).mp hbij
  have hcomp : Spec.map (CommRingCat.ofHom (φ : _ →+* E)) ≫
      hilbChartι K (Away (ProjHomog K N) F) (m + 1) x₀ ≫
        hilbProjChartι K hF (Nat.succ_pos _) (m + 1) ≫ hilbProjToGrass K N m =
      toSchemeHom N_G := by
    rw [hilbProjChartι_comp_hilbProjToGrass K idx.hF₁ idx.hF₂, ← Category.assoc,
      specMap_comp_hilbChartι, schemeHilbIdealLocusHomEquiv_comp_hilbProjChartToGrass]
  let xE : Spec (.of E) := IsLocalRing.closedPoint E
  have hφ_pt' : Spec.map (CommRingCat.ofHom (φ : _ →+* E)) xE = p := hφ_pt
  have himg : hilbProjToGrass K N m
      (hilbProjChartι K hF (Nat.succ_pos _) (m + 1)
        (hilbChartι K (Away (ProjHomog K N) F) (m + 1) x₀ p)) =
      toSchemeHom N_G xE := by
    rw [← hφ_pt', ← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply]
    exact congrArg (fun f ↦ f xE) hcomp
  rw [himg]
  have hto : toSchemeHom N_G =
      Spec.map (CommRingCat.ofHom ((chartHomEquiv K z E).symm ⟨N_G, hNG_chart⟩).toRingHom) ≫
        chartι K z := by
    have h1 := toSchemeHom_chartHomEquiv z ((chartHomEquiv K z E).symm ⟨N_G, hNG_chart⟩)
    rw [Equiv.apply_symm_apply] at h1
    exact h1
  simp only [TopologicalSpace.Opens.coe_iSup, Scheme.Hom.coe_opensRange, Set.mem_iUnion]
  refine ⟨(L, b), ?_⟩
  rw [hto, Scheme.Hom.comp_apply]
  exact ⟨_, rfl⟩

/-- Over an infinite field `K`, the image of `hilbProjToGrass K N m` lies in the union of the
charts `chartι K (b * L)`. -/
private lemma range_hilbProjToGrass_subset_openLocus (K : Type u) [Field K] [Infinite K]
    (N m : ℕ) :
    Set.range (hilbProjToGrass K N m) ⊆
      ((⨆ p : ProjHomog K N 1 × (Fin (m + 1) → ProjHomog K N m),
        (chartι K (fun i ↦
          (⟨(p.2 i).1 * p.1.1, mul_mem_projHomog (p.2 i).2 p.1.2⟩ :
            ProjHomog K N (m + 1)))).opensRange :
        (Module.Grassmannian.scheme K (ProjHomog K N (m + 1)) (m + 1)).Opens) : Set _) := by
  rintro _ ⟨h, rfl⟩
  obtain ⟨idx, y, rfl⟩ := (hilbProjCoprimeOpenCover K N m).exists_eq h
  obtain ⟨x₀, p, rfl⟩ := hilbChartι_jointly_surjective y
  have : p.asIdeal.IsPrime := p.isPrime
  exact range_hilbProjToGrass_mem_openLocus_of_field idx x₀ p
    ((IsScalarTower.toAlgHom K _ (FractionRing (_ ⧸ p.asIdeal))).comp
      (Ideal.Quotient.mkₐ K p.asIdeal))
    (specMap_fractionRingQuot_closedPoint p)

/-- Product tuple `(b_i * L)_i` in degree `m + 1` associated to a linear form `L` and tuple `b`. -/
private noncomputable abbrev chartProdTuple {K : Type u} [Field K] {N m : ℕ}
    (L : ProjHomog K N 1) (b : Fin (m + 1) → ProjHomog K N m) :
    Fin (m + 1) → ProjHomog K N (m + 1) :=
  fun i ↦ ⟨(b i).1 * L.1, mul_mem_projHomog (b i).2 L.2⟩

/-- Affine section tuple corresponding to `(b_i * L)_i` in `Away (ProjHomog K N) (1 * L)`. -/
private noncomputable abbrev chartSecTuple {K : Type u} [Field K] {N m : ℕ}
    (L : ProjHomog K N 1) (b : Fin (m + 1) → ProjHomog K N m) :
    Fin (m + 1) → Away (ProjHomog K N) (1 * L.1) :=
  fun i ↦ projSectionMap K N (m + 1) (SetLike.one_mem_graded (ProjHomog K N)) L.2
    (chartProdTuple L b i)

/-- Abstract criterion for membership in a Grassmannian chart given a splitting linear map. -/
private lemma mem_chart_of_linearMap_ker_eq {R M : Type u} [CommRing R] [AddCommGroup M]
    [Module R M] {n : ℕ} (N : Module.Grassmannian R M n) (v : Fin n → M)
    (ψ : M →ₗ[R] (Fin n → R)) (hker : LinearMap.ker ψ = N.toSubmodule)
    (hv : ∀ i, ψ (v i) = Pi.single i 1) :
    N ∈ chart R v := by
  rw [mem_chart_iff]
  let g : (M ⧸ N.toSubmodule) →ₗ[R] (Fin n → R) := N.toSubmodule.liftQ ψ hker.ge
  refine Function.bijective_iff_has_inverse.mpr ⟨g, ?_, ?_⟩
  · intro c
    funext j
    simp only [LinearMap.coe_comp, Function.comp_apply, Fintype.linearCombination_apply,
      Submodule.mkQ_apply, map_sum, map_smul, g, Submodule.liftQ_apply, hv, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, Pi.single_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  · intro q
    obtain ⟨w, rfl⟩ := Submodule.mkQ_surjective N.toSubmodule q
    rw [← sub_eq_zero]
    change N.toSubmodule.mkQ (Fintype.linearCombination R v (ψ w)) - N.toSubmodule.mkQ w = 0
    rw [← map_sub, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, ← hker,
      LinearMap.mem_ker, map_sub, sub_eq_zero]
    funext j
    simp only [Fintype.linearCombination_apply, map_sum, map_smul, hv, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, Pi.single_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

/-- Abstract identification of `chartEquiv` with a splitting linear map `ψ`. -/
private lemma chartEquiv_val_eq_of_ker_eq {R M : Type u} [CommRing R] [AddCommGroup M]
    [Module R M] {n : ℕ} (N : Module.Grassmannian R M n) (v : Fin n → M)
    (ψ : M →ₗ[R] (Fin n → R)) (hker : LinearMap.ker ψ = N.toSubmodule)
    (hv : ∀ i, ψ (v i) = Pi.single i 1) (hN : N ∈ chart R v) :
    (chartEquiv R v ⟨N, hN⟩).1 = ψ := by
  have hspan : Submodule.span R ((N.toSubmodule : Set M) ∪ Set.range v) = ⊤ := by
    rw [Submodule.span_union, Submodule.span_eq, ← mem_chart_iff_sup_eq_top.mp hN]
  refine LinearMap.ext_on hspan ?_
  rintro w (hw | ⟨i, rfl⟩)
  · have h1 : w ∈ LinearMap.ker (chartEquiv R v ⟨N, hN⟩).1 := by
      rwa [ker_chartEquiv_apply]
    have h2 : w ∈ LinearMap.ker ψ := hker.symm ▸ hw
    rw [LinearMap.mem_ker.mp h1, LinearMap.mem_ker.mp h2]
  · rw [(chartEquiv R v ⟨N, hN⟩).2 i, hv i]

/-- Abstract evaluation of `(chartHomEquiv R v A).symm ⟨N, hN⟩` on `universalLinearMap` via a
splitting linear map `ψ`. -/
private lemma chartHomEquiv_symm_universalLinearMap_eq {R A M : Type u} [CommRing R] [CommRing A]
    [Algebra R A] [AddCommGroup M] [Module R M] {n : ℕ} (v : Fin n → M)
    (N : Module.Grassmannian A (A ⊗[R] M) n)
    (ψ : A ⊗[R] M →ₗ[A] (Fin n → A)) (hker : LinearMap.ker ψ = N.toSubmodule)
    (hv : ∀ i, ψ ((1 : A) ⊗ₜ[R] v i) = Pi.single i 1)
    (hN : N ∈ chart A (fun i ↦ (1 : A) ⊗ₜ[R] v i)) (m : M) (j : Fin n) :
    (chartHomEquiv R v A).symm ⟨N, hN⟩ (ChartAlgebra.universalLinearMap R v m j) =
      ψ ((1 : A) ⊗ₜ[R] m) j := by
  let ρ : ChartAlgebra R v →ₐ[R] A := (chartHomEquiv R v A).symm ⟨N, hN⟩
  have hce : (chartEquiv A (fun i ↦ (1 : A) ⊗ₜ[R] v i) ⟨N, hN⟩).1 = ψ :=
    chartEquiv_val_eq_of_ker_eq N (fun i ↦ (1 : A) ⊗ₜ[R] v i) ψ hker hv hN
  have h1 := chartEquiv_chartHomEquiv_apply_tmul v ρ m j
  have h2 : chartHomEquiv R v A ρ = ⟨N, hN⟩ := (chartHomEquiv R v A).apply_symm_apply ⟨N, hN⟩
  rw [h2, hce] at h1
  exact h1.symm

/-- Abstract core of `exists_hilbProjChartRingHom` over an arbitrary `K`-algebra `A`, avoiding
reducible unfolding of `HilbChartRing` during typeclass synthesis. -/
private lemma exists_hilbProjChartRingHom_of_algHom {K A : Type u} [Field K] [CommRing A]
    [Algebra K A] {N m : ℕ} (L : ProjHomog K N 1) (b : Fin (m + 1) → ProjHomog K N m)
    (f : ChartAlgebra K (chartSecTuple L b) →ₐ[K] A)
    (hN_u : (chartHomEquiv K (chartSecTuple L b) A f).1.hilbIdealLocus = ⊥) :
    ∃ ρ : ChartAlgebra K (chartProdTuple L b) →ₐ[K] A,
      (∀ (P : ProjHomog K N (m + 1)) (j : Fin (m + 1)),
        ρ (ChartAlgebra.universalLinearMap K (chartProdTuple L b) P j) =
          f (ChartAlgebra.universalLinearMap K (chartSecTuple L b)
            (projSectionMap K N (m + 1) (SetLike.one_mem_graded (ProjHomog K N)) L.2 P) j)) ∧
      toSchemeHom (hilbProjGrassPoint (SetLike.one_mem_graded (ProjHomog K N)) L.2
          (chartHomEquiv K (chartSecTuple L b) A f).1 hN_u) =
        Spec.map (CommRingCat.ofHom ρ.toRingHom) ≫ chartι K (chartProdTuple L b) := by
  let z := chartProdTuple L b
  let h1 : (1 : MvPolynomial (Fin (N + 1)) K) ∈ ProjHomog K N 0 :=
    SetLike.one_mem_graded (ProjHomog K N)
  let S_L := Away (ProjHomog K N) (1 * L.1)
  let x_b := chartSecTuple L b
  let N_pt := chartHomEquiv K x_b A f
  let N_u := N_pt.1
  let N_G := hilbProjGrassPoint h1 L.2 N_u hN_u
  let φ_u : A ⊗[K] S_L →ₗ[A] (Fin (m + 1) → A) :=
    (chartEquiv A (fun i ↦ (1 : A) ⊗ₜ[K] x_b i) N_pt).1
  let ψ_G : A ⊗[K] ProjHomog K N (m + 1) →ₗ[A] (Fin (m + 1) → A) :=
    φ_u ∘ₗ LinearMap.baseChange A (projSectionMap K N (m + 1) h1 L.2)
  have hker_φu : LinearMap.ker φ_u = N_u.toSubmodule :=
    ker_chartEquiv_apply (fun i ↦ (1 : A) ⊗ₜ[K] x_b i) N_pt
  have hker_ψG : LinearMap.ker ψ_G = N_G.toSubmodule := by
    ext w
    rw [LinearMap.mem_ker, mem_toSubmodule_hilbProjGrassPoint_iff]
    change φ_u (LinearMap.baseChange A (projSectionMap K N (m + 1) h1 L.2) w) = 0 ↔ _
    exact LinearMap.mem_ker.symm.trans (SetLike.ext_iff.mp hker_φu _)
  have hψG_z : ∀ i : Fin (m + 1), ψ_G ((1 : A) ⊗ₜ[K] z i) = Pi.single i 1 := fun i ↦ by
    change φ_u ((1 : A) ⊗ₜ[K] x_b i) = Pi.single i 1
    exact (chartEquiv A (fun j ↦ (1 : A) ⊗ₜ[K] x_b j) N_pt).2 i
  have hNG_mem : N_G ∈ chart A (fun i ↦ (1 : A) ⊗ₜ[K] z i) :=
    mem_chart_of_linearMap_ker_eq N_G (fun i ↦ (1 : A) ⊗ₜ[K] z i) ψ_G hker_ψG hψG_z
  let ρ : ChartAlgebra K z →ₐ[K] A := (chartHomEquiv K z A).symm ⟨N_G, hNG_mem⟩
  refine ⟨ρ, ?_, ?_⟩
  · intro P j
    rw [chartHomEquiv_symm_universalLinearMap_eq z N_G ψ_G hker_ψG hψG_z hNG_mem P j]
    exact chartEquiv_chartHomEquiv_apply_tmul x_b f (projSectionMap K N (m + 1) h1 L.2 P) j
  · have hto := toSchemeHom_chartHomEquiv z ρ
    have hNG_eq : (chartHomEquiv K z A ρ).1 = N_G :=
      congrArg Subtype.val ((chartHomEquiv K z A).apply_symm_apply ⟨N_G, hNG_mem⟩)
    exact (congrArg toSchemeHom hNG_eq).symm.trans hto

/-- Polymorphic identification of `hilbChartι R S k x` via `schemeHilbIdealLocusHomEquiv`. -/
private lemma hilbChartι_eq_schemeHilbIdealLocusHomEquiv {R S : Type u} [CommRing R] [CommRing S]
    [Algebra R S] {k : ℕ} (x : Fin k → S)
    (hN : (chartHomEquiv R x (HilbChartRing R S k x) (hilbChartMk R S k x)).1.hilbIdealLocus = ⊥) :
    hilbChartι R S k x =
      (schemeHilbIdealLocusHomEquiv R S k (HilbChartRing R S k x)
        ⟨(chartHomEquiv R x (HilbChartRing R S k x) (hilbChartMk R S k x)).1, hN⟩).1 := by
  have h := specMap_comp_hilbChartι (R := R) (S := S) (k := k) (x := x)
    (AlgHom.id R (HilbChartRing R S k x))
  have hid : CommRingCat.ofHom
      (AlgHom.id R (HilbChartRing R S k x) : HilbChartRing R S k x →+* HilbChartRing R S k x) =
      𝟙 _ := rfl
  rw [hid, Spec.map_id, Category.id_comp] at h
  have hNu : (hilbChartHomEquiv R S k x (HilbChartRing R S k x)
      (AlgHom.id R (HilbChartRing R S k x))).1 =
      (chartHomEquiv R x (HilbChartRing R S k x) (hilbChartMk R S k x)).1 := by
    rw [hilbChartHomEquiv_apply_val, AlgHom.id_comp]
  exact h.trans (congrArg (fun p ↦ (schemeHilbIdealLocusHomEquiv R S k _ p).1) (Subtype.ext hNu))

/-- The canonical Grassmannian chart ring homomorphism
`ChartAlgebra K (b * L) →ₐ[K] HilbChartRing K (Away 𝒜_K (1 * L)) (m + 1) x_b`
classifying the universal Hilbert point pushed forward to the Grassmannian. -/
private lemma exists_hilbProjChartRingHom (K : Type u) [Field K] (N m : ℕ)
    (L : ProjHomog K N 1) (b : Fin (m + 1) → ProjHomog K N m) :
    ∃ ρ : ChartAlgebra K (chartProdTuple L b) →ₐ[K]
        HilbChartRing K (Away (ProjHomog K N) (1 * L.1)) (m + 1) (chartSecTuple L b),
      (∀ (P : ProjHomog K N (m + 1)) (j : Fin (m + 1)),
        ρ (ChartAlgebra.universalLinearMap K (chartProdTuple L b) P j) =
          hilbChartMk K (Away (ProjHomog K N) (1 * L.1)) (m + 1) (chartSecTuple L b)
            (ChartAlgebra.universalLinearMap K (chartSecTuple L b)
              (projSectionMap K N (m + 1) (SetLike.one_mem_graded (ProjHomog K N)) L.2 P) j)) ∧
      (hilbChartι K (Away (ProjHomog K N) (1 * L.1)) (m + 1) (chartSecTuple L b) ≫
          hilbProjChartι K
            (coprime_mul_deg (SetLike.one_mem_graded (ProjHomog K N)) L.2)
            (Nat.succ_pos 0) (m + 1)) ≫
          hilbProjToGrass K N m =
        Spec.map (CommRingCat.ofHom ρ.toRingHom) ≫ chartι K (chartProdTuple L b) := by
  let h1 : (1 : MvPolynomial (Fin (N + 1)) K) ∈ ProjHomog K N 0 :=
    SetLike.one_mem_graded (ProjHomog K N)
  let S_L := Away (ProjHomog K N) (1 * L.1)
  let x_b := chartSecTuple L b
  let A_L := HilbChartRing K S_L (m + 1) x_b
  have hN_u : (chartHomEquiv K x_b A_L (hilbChartMk K S_L (m + 1) x_b)).1.hilbIdealLocus = ⊥ := by
    rw [← hilbChartUniversalPoint_def x_b]
    exact hilbIdealLocus_hilbChartUniversalPoint x_b
  obtain ⟨ρ, hρ_eval, hρ_to⟩ :=
    exists_hilbProjChartRingHom_of_algHom L b (hilbChartMk K S_L (m + 1) x_b) hN_u
  refine ⟨ρ, hρ_eval, ?_⟩
  rw [Category.assoc, hilbProjChartι_comp_hilbProjToGrass K h1 L.2,
    hilbChartι_eq_schemeHilbIdealLocusHomEquiv x_b hN_u,
    schemeHilbIdealLocusHomEquiv_comp_hilbProjChartToGrass]
  exact hρ_to

/-- Surjectivity of the chart ring homomorphism `ρ` via the stabilizer-subalgebra trick. -/
private lemma surjective_hilbProjChartRingHom {K : Type u} [Field K] {N m : ℕ}
    (L : ProjHomog K N 1) (b : Fin (m + 1) → ProjHomog K N m)
    (ρ : ChartAlgebra K (chartProdTuple L b) →ₐ[K]
      HilbChartRing K (Away (ProjHomog K N) (1 * L.1)) (m + 1) (chartSecTuple L b))
    (hρ_apply : ∀ (P : ProjHomog K N (m + 1)) (j : Fin (m + 1)),
      ρ (ChartAlgebra.universalLinearMap K (chartProdTuple L b) P j) =
        hilbChartMk K (Away (ProjHomog K N) (1 * L.1)) (m + 1) (chartSecTuple L b)
          (ChartAlgebra.universalLinearMap K (chartSecTuple L b)
            (projSectionMap K N (m + 1) (SetLike.one_mem_graded (ProjHomog K N)) L.2 P) j)) :
    Function.Surjective ρ := by
  let z := chartProdTuple L b
  let h1 : (1 : MvPolynomial (Fin (N + 1)) K) ∈ ProjHomog K N 0 :=
    SetLike.one_mem_graded (ProjHomog K N)
  let S_L := Away (ProjHomog K N) (1 * L.1)
  let x_b := chartSecTuple L b
  let A_L := HilbChartRing K S_L (m + 1) x_b
  let u : S_L → Fin (m + 1) → A_L := fun s j ↦
    hilbChartMk K S_L (m + 1) x_b (ChartAlgebra.universalLinearMap K x_b s j)
  let V : Set S_L := {t : S_L | ∀ j : Fin (m + 1), u t j ∈ ρ.range}
  have hL1 : projSectionMap K N 1 h1 L.2 L = 1 := projSectionMap_one_L_self L
  have h1_sec : (1 : S_L) = projSectionMap K N (m + 1) h1 L.2
      ⟨L.1 ^ (m + 1), by simpa only [mul_one] using pow_mem_projHomog (m + 1) L.2⟩ := by
    have hpow : ∀ r : ℕ, (1 : S_L) = projSectionMap K N r h1 L.2
        ⟨L.1 ^ r, by simpa only [mul_one] using pow_mem_projHomog r L.2⟩ := by
      intro r
      induction r with
      | zero =>
        simpa only [pow_zero] using (projSectionMap_one_zero h1 L.2).symm
      | succ k ih =>
        let Lk : ProjHomog K N k :=
          ⟨L.1 ^ k, by simpa only [mul_one] using pow_mem_projHomog k L.2⟩
        have hsub : (⟨L.1 ^ (k + 1),
            (by simpa only [mul_one] using pow_mem_projHomog (k + 1) L.2)⟩ :
              ProjHomog K N (k + 1)) =
            ⟨Lk.1 * L.1, mul_mem_projHomog Lk.2 L.2⟩ :=
          Subtype.ext (pow_succ L.1 k)
        rw [hsub, projSectionMap_mul, ← ih, hL1]
        exact (one_mul (1 : S_L)).symm
    exact hpow (m + 1)
  have h1V : (1 : S_L) ∈ V := fun j ↦ by
    rw [show u 1 j = ρ (ChartAlgebra.universalLinearMap K z
        ⟨L.1 ^ (m + 1), by simpa only [mul_one] using pow_mem_projHomog (m + 1) L.2⟩ j) by
      rw [hρ_apply, ← h1_sec]]
    exact ⟨_, rfl⟩
  let M : Subalgebra K S_L :=
    { carrier := {s : S_L | ∀ t ∈ V, s * t ∈ V}
      mul_mem' := fun hs₁ hs₂ t ht ↦ by rw [mul_assoc]; exact hs₁ _ (hs₂ t ht)
      one_mem' := fun t ht ↦ by rwa [one_mul]
      add_mem' := fun {s₁ s₂} hs₁ hs₂ t ht j ↦ by
        rw [add_mul]
        have hadd : u (s₁ * t + s₂ * t) j = u (s₁ * t) j + u (s₂ * t) j := by
          simp only [u, map_add, Pi.add_apply]
        rw [hadd]
        exact ρ.range.add_mem (hs₁ t ht j) (hs₂ t ht j)
      zero_mem' := fun t _ j ↦ by
        rw [zero_mul]
        have hzero : u 0 j = 0 := by simp only [u, map_zero, Pi.zero_apply]
        rw [hzero]
        exact ρ.range.zero_mem
      algebraMap_mem' := fun c t ht j ↦ by
        rw [← Algebra.smul_def]
        have hsmul : u (c • t) j = c • u t j := by simp only [u, map_smul, Pi.smul_apply]
        rw [hsmul]
        exact ρ.range.smul_mem (ht j) c }
  let g : Fin (N + 1) → S_L := fun a ↦
    projSectionMap K N 1 (D := 0) h1 L.2
      ⟨MvPolynomial.X a, (MvPolynomial.mem_homogeneousSubmodule _ _).mpr
        (MvPolynomial.isHomogeneous_X K a)⟩
  have hgM : Set.range g ⊆ (M : Set S_L) := by
    rintro _ ⟨a, rfl⟩ t ht j
    change hilbChartMk K S_L (m + 1) x_b
      (ChartAlgebra.universalLinearMap K x_b (g a * t) j) ∈ ρ.range
    rw [hilbChartMk_universalLinearMap_mul]
    refine ρ.range.sum_mem fun i _ ↦ ρ.range.mul_mem (ht i) ?_
    have hxb_eq : x_b i = projSectionMap K N m h1 L.2 (b i) := by
      dsimp only [x_b, z, chartSecTuple, chartProdTuple]
      rw [projSectionMap_mul, hL1, mul_one]
    have hgx : g a * x_b i = projSectionMap K N (m + 1) h1 L.2
        ⟨(b i).1 * MvPolynomial.X a, mul_mem_projHomog (b i).2
          ((MvPolynomial.mem_homogeneousSubmodule _ _).mpr
            (MvPolynomial.isHomogeneous_X K a))⟩ := by
      rw [hxb_eq, mul_comm, ← projSectionMap_mul]
    rw [hgx, ← hρ_apply]
    exact ⟨_, rfl⟩
  have hMtop : M = ⊤ := eq_top_iff.mpr (adjoin_projSectionMap_X_eq_top L ▸ Algebra.adjoin_le hgM)
  have hu_mem : ∀ s j, u s j ∈ ρ.range := fun s j ↦ by
    have hsM : s ∈ M := hMtop ▸ trivial
    simpa only [mul_one] using hsM 1 h1V j
  let fSub : ChartAlgebra K x_b →ₐ[K] ρ.range :=
    (ChartAlgebra.homEquiv K x_b).symm
      ⟨{ toFun := fun s j ↦ ⟨u s j, hu_mem s j⟩
         map_add' := fun _ _ ↦ funext fun j ↦ Subtype.ext <| by
           simp only [u, map_add, Pi.add_apply, Subalgebra.coe_add]
         map_smul' := fun _ _ ↦ funext fun j ↦ Subtype.ext <| by
           simp only [u, map_smul, Pi.smul_apply, RingHom.id_apply, Subalgebra.coe_smul] },
        fun i ↦ funext fun j ↦ Subtype.ext <| by
          simp only [u, LinearMap.coe_mk, AddHom.coe_mk,
            ChartAlgebra.universalLinearMap_apply_self, Pi.single_apply]
          split_ifs <;> simp⟩
  have hcomp_mk : ρ.range.val.comp fSub = hilbChartMk K S_L (m + 1) x_b := by
    refine ChartAlgebra.hom_ext K x_b fun s j ↦ ?_
    change (fSub (ChartAlgebra.universalLinearMap K x_b s j) : A_L) = u s j
    dsimp only [fSub]
    rw [ChartAlgebra.homEquiv_symm_apply_universalLinearMap]
    rfl
  intro a
  obtain ⟨c, rfl⟩ := hilbChartMk_surjective K S_L (m + 1) x_b a
  rw [← hcomp_mk]
  exact (fSub c).2

/-- If a field-valued affine Hilbert point `N_E` on `D_+(idx.F₁ * idx.F₂)` maps into the
Grassmannian chart `chart E (1 ⊗ z)`, then its image in `Hilb^{m+1}(ℙ^N_K)` lies inside the
affine Hilbert open `hilbProjChartι` for `D_+(1 * L)`. -/
private lemma field_hilbProj_range_subset_awayL {K E : Type u} [Field K] [Field E] [Algebra K E]
    {N m : ℕ} (L : ProjHomog K N 1) (b : Fin (m + 1) → ProjHomog K N m)
    (idx : CoprimeProjIdx K N)
    (N_E : G(m + 1, E ⊗[K] Away (ProjHomog K N) (idx.F₁ * idx.F₂); E))
    (hN_E : N_E.hilbIdealLocus = ⊥)
    (hNG_E_chart : hilbProjGrassPoint idx.hF₁ idx.hF₂ N_E hN_E ∈
      chart E (fun i ↦ (1 : E) ⊗ₜ[K] chartProdTuple L b i)) :
    Set.range ((schemeHilbIdealLocusHomEquiv K (Away (ProjHomog K N) (idx.F₁ * idx.F₂)) (m + 1) E
        ⟨N_E, hN_E⟩).1 ≫
      hilbProjChartι K (coprime_mul_deg idx.hF₁ idx.hF₂) (Nat.succ_pos _) (m + 1)) ⊆
      Set.range (hilbProjChartι K
        (coprime_mul_deg (SetLike.one_mem_graded (ProjHomog K N)) L.2)
        (Nat.succ_pos 0) (m + 1)) := by
  let h1 : (1 : MvPolynomial (Fin (N + 1)) K) ∈ ProjHomog K N 0 :=
    SetLike.one_mem_graded (ProjHomog K N)
  let z := chartProdTuple L b
  let h1L : 1 * L.1 ∈ ProjHomog K N 1 := coprime_mul_deg h1 L.2
  let F := idx.F₁ * idx.F₂
  have hF : F ∈ ProjHomog K N (2 * idx.D + 1) := coprime_mul_deg idx.hF₁ idx.hF₂
  let g_E := (schemeHilbIdealLocusHomEquiv K (Away (ProjHomog K N) F) (m + 1) E ⟨N_E, hN_E⟩).1
  let N_G_E := hilbProjGrassPoint idx.hF₁ idx.hF₂ N_E hN_E
  let Q := (E ⊗[K] Away (ProjHomog K N) F) ⧸ N_E.hilbIdeal hN_E
  let π : E ⊗[K] Away (ProjHomog K N) F →ₐ[E] Q := Ideal.Quotient.mkₐ E (N_E.hilbIdeal hN_E)
  have hsurj_Q : Function.Surjective
      (π.toLinearMap ∘ₗ
        LinearMap.baseChange E (projSectionMap K N (m + 1) idx.hF₁ idx.hF₂)) :=
    surjective_projSectionMap_quotient idx.hF₁ idx.hF₂ N_E hN_E
  have hu_unit : IsUnit (π ((1 : E) ⊗ₜ[K] projSectionMap K N 1 idx.hF₁ idx.hF₂ L)) := by
    obtain ⟨w, hw⟩ := hsurj_Q 1
    have hsup := mem_chart_iff_sup_eq_top.mp hNG_E_chart
    have hw_mem : w ∈ N_G_E.toSubmodule ⊔
        Submodule.span E (Set.range fun i ↦ (1 : E) ⊗ₜ[K] z i) := by
      rw [hsup]; trivial
    obtain ⟨w₁, hw₁, w₂, hw₂, rfl⟩ := Submodule.mem_sup.mp hw_mem
    rw [mem_toSubmodule_hilbProjGrassPoint_iff_hilbIdeal] at hw₁
    have hw₁0 : (π.toLinearMap ∘ₗ
        LinearMap.baseChange E (projSectionMap K N (m + 1) idx.hF₁ idx.hF₂)) w₁ = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr hw₁
    rw [map_add, hw₁0, zero_add] at hw
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun E).mp hw₂
    rw [← hc, map_sum] at hw
    have hfact : (∑ i : Fin (m + 1),
        c i • π ((1 : E) ⊗ₜ[K] projSectionMap K N m idx.hF₁ idx.hF₂ (b i))) *
        π ((1 : E) ⊗ₜ[K] projSectionMap K N 1 idx.hF₁ idx.hF₂ L) = 1 := by
      rw [Finset.sum_mul, ← hw]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_smul, smul_mul_assoc]
      congr 1
      change _ = π ((1 : E) ⊗ₜ[K] projSectionMap K N (m + 1) idx.hF₁ idx.hF₂ (z i))
      dsimp only [z]
      rw [projSectionMap_mul]
      calc π ((1 : E) ⊗ₜ[K] projSectionMap K N m idx.hF₁ idx.hF₂ (b i)) *
          π ((1 : E) ⊗ₜ[K] projSectionMap K N 1 idx.hF₁ idx.hF₂ L)
        _ = π (((1 : E) * 1) ⊗ₜ[K]
              (projSectionMap K N m idx.hF₁ idx.hF₂ (b i) *
                projSectionMap K N 1 idx.hF₁ idx.hF₂ L)) := by
          rw [← map_mul, Algebra.TensorProduct.tmul_mul_tmul]
        _ = _ := by rw [mul_one]
    exact isUnit_iff_exists_inv'.mpr ⟨_, hfact⟩
  have hloc_unit : IsUnit (π ((1 : E) ⊗ₜ[K] Away.isLocalizationElem hF h1L)) := by
    have hpow : ∀ r : ℕ, (projSectionMap K N 1 idx.hF₁ idx.hF₂ L) ^ r =
        projSectionMap K N r idx.hF₁ idx.hF₂
          ⟨L.1 ^ r, by simpa only [mul_one] using pow_mem_projHomog r L.2⟩ := by
      intro r
      induction r with
      | zero => simpa only [pow_zero] using (projSectionMap_one_zero idx.hF₁ idx.hF₂).symm
      | succ k ih => rw [pow_succ, ih, ← projSectionMap_mul]; rfl
    have hLpow_mem : (1 * L.1) ^ (2 * idx.D + 1) ∈ ProjHomog K N (1 * (2 * idx.D + 1)) := by
      simpa only [one_mul, mul_one] using pow_mem_projHomog (2 * idx.D + 1) L.2
    have hpow_sec : (projSectionMap K N 1 idx.hF₁ idx.hF₂ L) ^ (2 * idx.D + 1) =
        projSectionMap K N (1 * (2 * idx.D + 1)) idx.hF₁ idx.hF₂ ⟨_, hLpow_mem⟩ := by
      have h1' : 1 * (2 * idx.D + 1) = 2 * idx.D + 1 := one_mul _
      have h2' : (1 * L.1) ^ (2 * idx.D + 1) = L.1 ^ (2 * idx.D + 1) := by rw [one_mul]
      revert hLpow_mem
      rw [h1', h2']
      intro _
      exact hpow (2 * idx.D + 1)
    have hrel := hpow_sec.trans
      (projSectionMap_mul_pow_eq idx.hF₁ idx.hF₂ (t := 1) ⟨_, hLpow_mem⟩)
    have hunit_pow : IsUnit (π ((1 : E) ⊗ₜ[K]
        (Away.isLocalizationElem hF h1L * projDiagUnitA idx.hF₁ idx.hF₂ ^ (2 * 1)))) := by
      have h1 : π ((1 : E) ⊗ₜ[K]
          (Away.isLocalizationElem hF h1L * projDiagUnitA idx.hF₁ idx.hF₂ ^ (2 * 1))) =
          (π ((1 : E) ⊗ₜ[K] projSectionMap K N 1 idx.hF₁ idx.hF₂ L)) ^ (2 * idx.D + 1) := by
        rw [← map_pow, Algebra.TensorProduct.tmul_pow, one_pow]
        exact (congrArg (fun x : Away (ProjHomog K N) F ↦ π ((1 : E) ⊗ₜ[K] x)) hrel).symm
      rw [h1]
      exact hu_unit.pow _
    have htmul : π ((1 : E) ⊗ₜ[K]
        (Away.isLocalizationElem hF h1L * projDiagUnitA idx.hF₁ idx.hF₂ ^ (2 * 1))) =
        π ((1 : E) ⊗ₜ[K] Away.isLocalizationElem hF h1L) *
        π ((1 : E) ⊗ₜ[K] (projDiagUnitA idx.hF₁ idx.hF₂ ^ (2 * 1))) := by
      rw [← map_mul, Algebra.TensorProduct.tmul_mul_tmul, mul_one (1 : E)]
    rw [htmul] at hunit_pow
    exact isUnit_of_mul_isUnit_left hunit_pow
  let R_proj := hilbPointsRepProj K N (m + 1)
  let f_proj := Proj.toSpecCoeff (ProjHomog K N)
  let fE := Spec.map (CommRingCat.ofHom (algebraMap K E))
  let ψ_E : Over.mk fE ⟶ Over.mk R_proj.toBase :=
    Over.homMk (g_E ≫ hilbProjChartι K hF (Nat.succ_pos _) (m + 1))
      (by
        dsimp only [Over.mk_hom]
        rw [Category.assoc, hilbProjChartι_toBase]
        exact (schemeHilbIdealLocusHomEquiv K _ (m + 1) E ⟨N_E, hN_E⟩).2)
  rw [range_hilbProjChartι]
  change Set.range ψ_E.left ⊆ _
  rw [range_subset_openSubfunctorOpen_iff]
  intro w_sub
  let u_F := specTensorAwayToProjPullback (A := E) hF (Nat.succ_pos _)
  have hker_uF : (R_proj.univIdeal.comap ((Over.pullback f_proj).map ψ_E).left).comap u_F =
      (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (N_E.hilbIdeal hN_E)))).ker :=
    comap_hilbProj_univIdeal_chart hF (Nat.succ_pos _) N_E hN_E
  have hw_in_F : pullback.snd fE f_proj
      ((R_proj.univIdeal.comap ((Over.pullback f_proj).map ψ_E).left).subschemeι w_sub) ∈
      Set.range (Proj.awayι (ProjHomog K N) F hF (Nat.succ_pos _)) :=
    (range_subset_openSubfunctorOpen_iff R_proj
      (Proj.awayι (ProjHomog K N) F hF (Nat.succ_pos _)) ψ_E).mp
      (by
        rw [← range_hilbProjChartι]
        rintro _ ⟨t, rfl⟩
        exact ⟨g_E t, rfl⟩) w_sub
  have hw_in_uF : (R_proj.univIdeal.comap ((Over.pullback f_proj).map ψ_E).left).subschemeι
      w_sub ∈ Set.range u_F := by
    dsimp only [u_F]
    rw [range_specTensorAwayToProjPullback (A := E) hF (Nat.succ_pos _)]
    exact hw_in_F
  obtain ⟨q_uF, hq_uF⟩ := hw_in_uF
  have hq_supp : q_uF ∈
      ((Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (N_E.hilbIdeal hN_E)))).ker.support :
        Set _) := by
    rw [← hker_uF, Scheme.IdealSheafData.support_comap,
      TopologicalSpace.Closeds.coe_preimage, Set.mem_preimage, hq_uF,
      ← Scheme.IdealSheafData.range_subschemeι]
    exact ⟨w_sub, rfl⟩
  have : IsClosedImmersion
      (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (N_E.hilbIdeal hN_E)))) :=
    .spec_of_surjective _ Ideal.Quotient.mk_surjective
  have hcl : IsClosed (Set.range
      (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (N_E.hilbIdeal hN_E))))) :=
    (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (N_E.hilbIdeal hN_E)))).isClosedEmbedding
      |>.isClosed_range
  rw [Scheme.Hom.support_ker, hcl.closure_eq] at hq_supp
  obtain ⟨𝔮, h𝔮⟩ := hq_supp
  have hsnd : u_F ≫ pullback.snd (Over.mk fE).hom
      (Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) K)) =
      Spec.map (CommRingCat.ofHom
        (Algebra.TensorProduct.includeRight (R := K) (A := E)).toRingHom) ≫
        Proj.awayι (ProjHomog K N) F hF (Nat.succ_pos _) :=
    specTensorAwayToProjPullback_snd hF (Nat.succ_pos _)
  rw [← Scheme.Hom.coe_opensRange, Proj.opensRange_awayι, ← hq_uF,
    ← Scheme.Hom.comp_apply, hsnd, Scheme.Hom.comp_apply]
  have hpre := congrArg SetLike.coe
    (Proj.awayι_preimage_basicOpen (ProjHomog K N) hF (Nat.succ_pos _) h1L (Nat.succ_pos 0))
  change Spec.map (CommRingCat.ofHom
      (Algebra.TensorProduct.includeRight (R := K) (A := E)).toRingHom) q_uF ∈
    ((Proj.awayι (ProjHomog K N) F hF (Nat.succ_pos _) ⁻¹ᵁ
      Proj.basicOpen (ProjHomog K N) (1 * L.1)) : Set _)
  rw [hpre]
  intro hmem_loc
  have hmem_𝔮 : π ((1 : E) ⊗ₜ[K] Away.isLocalizationElem hF h1L) ∈ 𝔮.asIdeal := by
    rw [← h𝔮] at hmem_loc
    exact hmem_loc
  exact 𝔮.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hmem_𝔮 hloc_unit)

/-- Field-point core of `preimage_chartι_subset_range_hilbProjChart` with abstract field `E`. -/
private lemma preimage_chartι_mem_range_hilbProjChart_of_field {K E : Type u} [Field K] [Field E]
    [Algebra K E] {N m : ℕ} (L : ProjHomog K N 1) (b : Fin (m + 1) → ProjHomog K N m)
    (idx : CoprimeProjIdx K N)
    (x₀ : Fin (m + 1) → Away (ProjHomog K N) (idx.F₁ * idx.F₂))
    (p : PrimeSpectrum (HilbChartRing K (Away (ProjHomog K N) (idx.F₁ * idx.F₂)) (m + 1) x₀))
    (φ : HilbChartRing K (Away (ProjHomog K N) (idx.F₁ * idx.F₂)) (m + 1) x₀ →ₐ[K] E)
    (hφ_pt : Spec.map (CommRingCat.ofHom φ.toRingHom) (IsLocalRing.closedPoint E) = p)
    (hh : hilbProjToGrass K N m
      (hilbProjChartι K (coprime_mul_deg idx.hF₁ idx.hF₂) (Nat.succ_pos _) (m + 1)
        (hilbChartι K (Away (ProjHomog K N) (idx.F₁ * idx.F₂)) (m + 1) x₀ p)) ∈
      Set.range (chartι K (chartProdTuple L b))) :
    hilbProjChartι K (coprime_mul_deg idx.hF₁ idx.hF₂) (Nat.succ_pos _) (m + 1)
        (hilbChartι K (Away (ProjHomog K N) (idx.F₁ * idx.F₂)) (m + 1) x₀ p) ∈
      Set.range (hilbChartι K (Away (ProjHomog K N) (1 * L.1)) (m + 1) (chartSecTuple L b) ≫
        hilbProjChartι K
          (coprime_mul_deg (SetLike.one_mem_graded (ProjHomog K N)) L.2)
          (Nat.succ_pos 0) (m + 1)) := by
  let h1 : (1 : MvPolynomial (Fin (N + 1)) K) ∈ ProjHomog K N 0 :=
    SetLike.one_mem_graded (ProjHomog K N)
  let S_L := Away (ProjHomog K N) (1 * L.1)
  let z := chartProdTuple L b
  let x_b := chartSecTuple L b
  let h1L : 1 * L.1 ∈ ProjHomog K N 1 := coprime_mul_deg h1 L.2
  let A_L := HilbChartRing K S_L (m + 1) x_b
  let F := idx.F₁ * idx.F₂
  have hF : F ∈ ProjHomog K N (2 * idx.D + 1) := coprime_mul_deg idx.hF₁ idx.hF₂
  let xE : Spec (.of E) := IsLocalRing.closedPoint E
  have hφ_pt' : Spec.map (CommRingCat.ofHom φ.toRingHom) xE = p := hφ_pt
  let N_E := (hilbChartHomEquiv K (Away (ProjHomog K N) F) (m + 1) x₀ E φ).1
  have hN_E : N_E.hilbIdealLocus = ⊥ :=
    (hilbChartHomEquiv K (Away (ProjHomog K N) F) (m + 1) x₀ E φ).2.2
  let g_E := (schemeHilbIdealLocusHomEquiv K (Away (ProjHomog K N) F) (m + 1) E ⟨N_E, hN_E⟩).1
  have hgE_eq : g_E = Spec.map (CommRingCat.ofHom φ.toRingHom) ≫
      hilbChartι K (Away (ProjHomog K N) F) (m + 1) x₀ :=
    (specMap_comp_hilbChartι x₀ φ).symm
  let N_G_E := hilbProjGrassPoint idx.hF₁ idx.hF₂ N_E hN_E
  have hNG_E_to : toSchemeHom N_G_E xE =
      hilbProjToGrass K N m (hilbProjChartι K hF (Nat.succ_pos _) (m + 1)
        (hilbChartι K (Away (ProjHomog K N) F) (m + 1) x₀ p)) := by
    rw [← schemeHilbIdealLocusHomEquiv_comp_hilbProjChartToGrass,
      ← hilbProjChartι_comp_hilbProjToGrass K idx.hF₁ idx.hF₂, ← Category.assoc]
    change (g_E ≫ hilbProjChartι K hF (Nat.succ_pos _) (m + 1) ≫
      hilbProjToGrass K N m) xE = _
    rw [hgE_eq, Category.assoc, Scheme.Hom.comp_apply, Scheme.Hom.comp_apply,
      Scheme.Hom.comp_apply, hφ_pt']
  have hNG_E_chart : N_G_E ∈ chart E (fun i ↦ (1 : E) ⊗ₜ[K] z i) :=
    mem_chart_of_toSchemeHom_mem_range_chartι N_G_E z xE (hNG_E_to.symm ▸ hh)
  have hψE_sub : Set.range (g_E ≫ hilbProjChartι K hF (Nat.succ_pos _) (m + 1)) ⊆
      Set.range (hilbProjChartι K h1L (Nat.succ_pos 0) (m + 1)) :=
    field_hilbProj_range_subset_awayL L b idx N_E hN_E hNG_E_chart
  have hψE_pt : (g_E ≫ hilbProjChartι K hF (Nat.succ_pos _) (m + 1)) xE =
      hilbProjChartι K hF (Nat.succ_pos _) (m + 1)
        (hilbChartι K (Away (ProjHomog K N) F) (m + 1) x₀ p) := by
    rw [hgE_eq, Category.assoc, Scheme.Hom.comp_apply, Scheme.Hom.comp_apply, hφ_pt']
  let fE := Spec.map (CommRingCat.ofHom (algebraMap K E))
  let g_L : Spec (.of E) ⟶ hilbScheme K S_L (m + 1) :=
    IsOpenImmersion.lift (hilbProjChartι K h1L (Nat.succ_pos 0) (m + 1))
      (g_E ≫ hilbProjChartι K hF (Nat.succ_pos _) (m + 1)) hψE_sub
  have hgL_fac : g_L ≫ hilbProjChartι K h1L (Nat.succ_pos 0) (m + 1) =
      g_E ≫ hilbProjChartι K hF (Nat.succ_pos _) (m + 1) :=
    IsOpenImmersion.lift_fac _ _ _
  have hgL_base : g_L ≫ hilbToSpec K S_L (m + 1) = fE := by
    rw [← hilbProjChartι_toBase K h1L (Nat.succ_pos 0) (m + 1), ← Category.assoc, hgL_fac,
      Category.assoc, hilbProjChartι_toBase]
    exact (schemeHilbIdealLocusHomEquiv K _ (m + 1) E ⟨N_E, hN_E⟩).2
  let N_L_sub := (schemeHilbIdealLocusHomEquiv K S_L (m + 1) E).symm ⟨g_L, hgL_base⟩
  let N_L := N_L_sub.1
  have hN_L : N_L.hilbIdealLocus = ⊥ := N_L_sub.2
  have hgL_eq : (schemeHilbIdealLocusHomEquiv K S_L (m + 1) E ⟨N_L, hN_L⟩).1 = g_L := by
    rw [Subtype.coe_eta, Equiv.apply_symm_apply]
  have hNL_grass : hilbProjGrassPoint h1 L.2 N_L hN_L = N_G_E := by
    apply toSchemeHom_injective
    rw [← schemeHilbIdealLocusHomEquiv_comp_hilbProjChartToGrass, hgL_eq,
      ← hilbProjChartι_comp_hilbProjToGrass K h1 L.2, ← Category.assoc, hgL_fac,
      Category.assoc, hilbProjChartι_comp_hilbProjToGrass K idx.hF₁ idx.hF₂,
      schemeHilbIdealLocusHomEquiv_comp_hilbProjChartToGrass]
  have hNL_chart : N_L ∈ chart E (fun i ↦ (1 : E) ⊗ₜ[K] x_b i) := by
    let Q_L := (E ⊗[K] S_L) ⧸ N_L.hilbIdeal hN_L
    let π_L : E ⊗[K] S_L →ₐ[E] Q_L := Ideal.Quotient.mkₐ E (N_L.hilbIdeal hN_L)
    have hdim_L : Module.finrank E Q_L = m + 1 := by
      have hr := rankAtStalk_quotient_hilbIdeal N_L hN_L (IsLocalRing.closedPoint E)
      rw [Module.rankAtStalk_eq_finrank_of_free] at hr
      exact hr
    have hsurj_L : Function.Surjective
        (π_L.toLinearMap ∘ₗ
          LinearMap.baseChange E (projSectionMap K N (m + 1) h1 L.2)) :=
      surjective_projSectionMap_quotient h1 L.2 N_L hN_L
    have hspan_L : Submodule.span E
        (Set.range fun i : Fin (m + 1) ↦ π_L ((1 : E) ⊗ₜ[K] x_b i)) = ⊤ := by
      rw [eq_top_iff]
      rintro q -
      obtain ⟨w, rfl⟩ := hsurj_L q
      have hmem : w ∈ (hilbProjGrassPoint h1 L.2 N_L hN_L).toSubmodule ⊔
          Submodule.span E (Set.range fun i ↦ (1 : E) ⊗ₜ[K] z i) := by
        rw [hNL_grass, mem_chart_iff_sup_eq_top.mp hNG_E_chart]; trivial
      obtain ⟨w₁, hw₁, w₂, hw₂, rfl⟩ := Submodule.mem_sup.mp hmem
      rw [mem_toSubmodule_hilbProjGrassPoint_iff_hilbIdeal] at hw₁
      have hw₁0 : (π_L.toLinearMap ∘ₗ
          LinearMap.baseChange E (projSectionMap K N (m + 1) h1 L.2)) w₁ = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr hw₁
      rw [map_add, hw₁0, zero_add]
      obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun E).mp hw₂
      rw [← hc, map_sum]
      refine Submodule.sum_mem _ fun i _ ↦ ?_
      rw [map_smul]
      exact Submodule.smul_mem _ (c i) (Submodule.subset_span ⟨i, rfl⟩)
    have hlin_surj : Function.Surjective
        (N_L.toSubmodule.mkQ ∘ₗ Fintype.linearCombination E (fun i ↦ (1 : E) ⊗ₜ[K] x_b i)) := by
      intro q
      have hmem : q ∈ Submodule.span E
          (Set.range fun i : Fin (m + 1) ↦ N_L.toSubmodule.mkQ ((1 : E) ⊗ₜ[K] x_b i)) := by
        change q ∈ Submodule.span E
          (Set.range fun i : Fin (m + 1) ↦ π_L ((1 : E) ⊗ₜ[K] x_b i))
        rw [hspan_L]; trivial
      obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun E).mp hmem
      refine ⟨c, ?_⟩
      simpa only [LinearMap.coe_comp, Function.comp_apply, Fintype.linearCombination_apply,
        map_sum, map_smul] using hc
    rw [mem_chart_iff]
    have hfin_QL : Module.Finite E ((E ⊗[K] S_L) ⧸ N_L.toSubmodule) :=
      Module.finite_of_finrank_pos (by change 0 < Module.finrank E Q_L; omega)
    have hrank_eq : Module.finrank E (Fin (m + 1) → E) =
        Module.finrank E ((E ⊗[K] S_L) ⧸ N_L.toSubmodule) := by
      rw [Module.finrank_fin_fun]
      exact hdim_L.symm
    exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hrank_eq).mpr hlin_surj,
      hlin_surj⟩
  let χ : A_L →ₐ[K] E := (hilbChartHomEquiv K S_L (m + 1) x_b E).symm ⟨N_L, hNL_chart, hN_L⟩
  have hχ_eq : Spec.map (CommRingCat.ofHom (χ : A_L →+* E)) ≫ hilbChartι K S_L (m + 1) x_b =
      g_L := by
    rw [specMap_comp_hilbChartι, ← hgL_eq]
    have hχ_val : (hilbChartHomEquiv K S_L (m + 1) x_b E χ).1 = N_L :=
      congrArg Subtype.val
        ((hilbChartHomEquiv K S_L (m + 1) x_b E).apply_symm_apply ⟨N_L, hNL_chart, hN_L⟩)
    exact congrArg (fun x ↦ (schemeHilbIdealLocusHomEquiv K S_L (m + 1) E x).1)
      (Subtype.ext hχ_val)
  refine ⟨Spec.map (CommRingCat.ofHom (χ : A_L →+* E)) xE, ?_⟩
  change (hilbChartι K S_L (m + 1) x_b ≫ hilbProjChartι K h1L (Nat.succ_pos 0) (m + 1)) _ = _
  rw [← Scheme.Hom.comp_apply, ← Category.assoc, hχ_eq, hgL_fac, hψE_pt]

/-- Any point of `Hilb^{m+1}(ℙ^N_K)` whose Grassmannian image lies in `chartι K (b * L)` lies in
the affine Hilbert chart `Spec (HilbChartRing K (Away 𝒜_K (1 * L)) (m + 1) x_b)`. -/
private lemma preimage_chartι_subset_range_hilbProjChart (K : Type u) [Field K] (N m : ℕ)
    (L : ProjHomog K N 1) (b : Fin (m + 1) → ProjHomog K N m) :
    hilbProjToGrass K N m ⁻¹' Set.range (chartι K (chartProdTuple L b)) ⊆
      Set.range (hilbChartι K (Away (ProjHomog K N) (1 * L.1)) (m + 1) (chartSecTuple L b) ≫
        hilbProjChartι K
          (coprime_mul_deg (SetLike.one_mem_graded (ProjHomog K N)) L.2)
          (Nat.succ_pos 0) (m + 1)) := by
  intro h hh
  obtain ⟨idx, y, rfl⟩ := (hilbProjCoprimeOpenCover K N m).exists_eq h
  obtain ⟨x₀, p, rfl⟩ := hilbChartι_jointly_surjective y
  have : p.asIdeal.IsPrime := p.isPrime
  exact preimage_chartι_mem_range_hilbProjChart_of_field L b idx x₀ p
    ((IsScalarTower.toAlgHom K _ (FractionRing (_ ⧸ p.asIdeal))).comp
      (Ideal.Quotient.mkₐ K p.asIdeal))
    (specMap_fractionRingQuot_closedPoint p) hh

/-- **Chartwise closed immersion**: for any field `K`, linear form `L ∈ 𝒜_K 1`, and tuple
`b : Fin (m + 1) → 𝒜_K m`, the preimage of the Grassmannian chart `chartι K (b * L)` under
`hilbProjToGrass K N m` is the affine Hilbert chart
`Spec (HilbChartRing K (Away 𝒜_K (1 * L)) (m + 1) x_b)`, and the induced map into
`Spec (ChartAlgebra K (b * L))` is a closed immersion. -/
private lemma exists_closedImmersion_pullback_chart (K : Type u) [Field K] (N m : ℕ)
    (L : ProjHomog K N 1) (b : Fin (m + 1) → ProjHomog K N m) :
    ∃ ρ : ChartAlgebra K (chartProdTuple L b) →ₐ[K]
        HilbChartRing K (Away (ProjHomog K N) (1 * L.1)) (m + 1) (chartSecTuple L b),
      Function.Surjective ρ ∧
      IsPullback
        (hilbChartι K (Away (ProjHomog K N) (1 * L.1)) (m + 1) (chartSecTuple L b) ≫
          hilbProjChartι K
            (coprime_mul_deg (SetLike.one_mem_graded (ProjHomog K N)) L.2)
            (Nat.succ_pos 0) (m + 1))
        (Spec.map (CommRingCat.ofHom ρ.toRingHom))
        (hilbProjToGrass K N m)
        (chartι K (chartProdTuple L b)) := by
  let z := chartProdTuple L b
  let A_L := HilbChartRing K (Away (ProjHomog K N) (1 * L.1)) (m + 1) (chartSecTuple L b)
  let v := hilbChartι K (Away (ProjHomog K N) (1 * L.1)) (m + 1) (chartSecTuple L b) ≫
    hilbProjChartι K (coprime_mul_deg (SetLike.one_mem_graded (ProjHomog K N)) L.2)
      (Nat.succ_pos 0) (m + 1)
  obtain ⟨ρ, hρ_apply, hcomm⟩ := exists_hilbProjChartRingHom K N m L b
  have hρ_surj : Function.Surjective ρ := surjective_hilbProjChartRingHom L b ρ hρ_apply
  have hrange : Set.range v = hilbProjToGrass K N m ⁻¹' Set.range (chartι K z) := by
    refine Set.Subset.antisymm ?_ (preimage_chartι_subset_range_hilbProjChart K N m L b)
    rintro _ ⟨a, rfl⟩
    change (v ≫ hilbProjToGrass K N m) a ∈ Set.range (chartι K z)
    rw [hcomm, Scheme.Hom.comp_apply]
    exact ⟨_, rfl⟩
  refine ⟨ρ, hρ_surj, ?_⟩
  have hfst_range : Set.range (pullback.fst (hilbProjToGrass K N m) (chartι K z)) =
      Set.range v := by
    rw [hrange]
    ext x
    constructor
    · rintro ⟨w, rfl⟩
      change (pullback.fst (hilbProjToGrass K N m) (chartι K z) ≫ hilbProjToGrass K N m) w ∈
        Set.range (chartι K z)
      rw [pullback.condition, Scheme.Hom.comp_apply]
      exact ⟨_, rfl⟩
    · rintro ⟨q, hq⟩
      obtain ⟨w, hwl, -⟩ := Scheme.Pullback.exists_preimage_pullback x q hq.symm
      exact ⟨w, hwl⟩
  let e_pb : Spec (.of A_L) ≅ pullback (hilbProjToGrass K N m) (chartι K z) :=
    IsOpenImmersion.isoOfRangeEq v (pullback.fst (hilbProjToGrass K N m) (chartι K z))
      hfst_range.symm
  have he_fst : e_pb.hom ≫ pullback.fst (hilbProjToGrass K N m) (chartι K z) = v :=
    IsOpenImmersion.isoOfRangeEq_hom_fac _ _ _
  have he_snd : e_pb.hom ≫ pullback.snd (hilbProjToGrass K N m) (chartι K z) =
      Spec.map (CommRingCat.ofHom ρ.toRingHom) := by
    rw [← cancel_mono (chartι K z), Category.assoc, ← pullback.condition, ← Category.assoc,
      he_fst, hcomm]
  refine IsPullback.of_iso (IsPullback.of_hasPullback (hilbProjToGrass K N m) (chartι K z))
    e_pb.symm (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_ (by simp)
    (by simp only [Iso.refl_hom, Category.comp_id, Category.id_comp]; rfl)
  · rw [Iso.refl_hom, Category.comp_id, Iso.symm_hom]
    exact (Iso.eq_inv_comp e_pb).mpr he_fst
  · rw [Iso.refl_hom, Category.comp_id, Iso.symm_hom]
    exact (Iso.eq_inv_comp e_pb).mpr he_snd

end ChartwiseClosedImmersion

/-! ### 2. Immersion by fpqc descent and quasi-projectivity -/

section QuasiProjectivity

/-- **Locally closed immersion of `hilbProjToGrass`**: over any field `k` and for all `N, m : ℕ`,
the glued Grassmannian morphism `hilbProjToGrass k N m` is a locally closed immersion. -/
theorem isImmersion_hilbProjToGrass (k : Type u) [Field k] (N m : ℕ) :
    IsImmersion (hilbProjToGrass k N m) := by
  let K := AlgebraicClosure k
  let U_k := grassProjOpenLocus k N m
  let π_H := hilbProjBaseChangeHom k K N (m + 1)
  let π_G := grassProjBaseChangeHom k K N m
  let Φ_k := hilbProjToGrass k N m
  let Φ_K := hilbProjToGrass K N m
  let V_K : (Module.Grassmannian.scheme K (ProjHomog K N (m + 1)) (m + 1)).Opens :=
    ⨆ p : ProjHomog K N 1 × (Fin (m + 1) → ProjHomog K N m),
      (chartι K (fun i ↦ ⟨(p.2 i).1 * p.1.1, mul_mem_projHomog (p.2 i).2 p.1.2⟩)).opensRange
  have hpre : π_G ⁻¹ᵁ U_k = V_K := preimage_grassProjOpenLocus k K N m
  have hsub_K : Set.range Φ_K ⊆ Set.range V_K.ι := by
    rw [Scheme.Opens.range_ι]
    exact range_hilbProjToGrass_subset_openLocus K N m
  let Φ'_K : (hilbPointsRepProj K N (m + 1)).scheme ⟶ V_K.toScheme :=
    IsOpenImmersion.lift V_K.ι Φ_K hsub_K
  have hΦ'_K_fac : Φ'_K ≫ V_K.ι = Φ_K := IsOpenImmersion.lift_fac _ _ _
  have hclosed_K : IsClosedImmersion Φ'_K := by
    let idxT := ProjHomog K N 1 × (Fin (m + 1) → ProjHomog K N m)
    let zOf : idxT → Fin (m + 1) → ProjHomog K N (m + 1) :=
      fun p i ↦ ⟨(p.2 i).1 * p.1.1, mul_mem_projHomog (p.2 i).2 p.1.2⟩
    let uOf : ∀ p : idxT, Spec (.of (ChartAlgebra K (zOf p))) ⟶ V_K.toScheme := fun p ↦
      IsOpenImmersion.lift V_K.ι (chartι K (zOf p)) (by
        rw [Scheme.Opens.range_ι]
        exact le_iSup (fun q : idxT ↦ (chartι K (zOf q)).opensRange) p)
    have huOf_fac : ∀ p : idxT, uOf p ≫ V_K.ι = chartι K (zOf p) := fun p ↦
      IsOpenImmersion.lift_fac _ _ _
    have huOf_open : ∀ p : idxT, IsOpenImmersion (uOf p) := fun p ↦ by
      have : IsOpenImmersion (uOf p ≫ V_K.ι) := by rw [huOf_fac]; infer_instance
      exact IsOpenImmersion.of_comp (uOf p) V_K.ι
    let 𝒰 : V_K.toScheme.OpenCover := Scheme.Cover.mkOfCovers idxT
      (fun p ↦ Spec (.of (ChartAlgebra K (zOf p)))) uOf (fun y ↦ by
        have hy : V_K.ι y ∈ (V_K : Set _) := by
          rw [← Scheme.Opens.range_ι]; exact ⟨y, rfl⟩
        simp only [V_K, TopologicalSpace.Opens.coe_iSup, Scheme.Hom.coe_opensRange,
          Set.mem_iUnion] at hy
        obtain ⟨p, q, hq⟩ := hy
        refine ⟨p, q, V_K.ι.isOpenEmbedding.injective ?_⟩
        rw [← Scheme.Hom.comp_apply, huOf_fac, hq])
    refine IsZariskiLocalAtTarget.of_openCover (P := @IsClosedImmersion) 𝒰 fun p ↦ ?_
    let p' : idxT := p
    obtain ⟨ρ, hρ_surj, hpb_G⟩ := exists_closedImmersion_pullback_chart K N m p'.1 p'.2
    have hpb_V : IsPullback
        (hilbChartι K (Away (ProjHomog K N) (1 * p'.1.1)) (m + 1) _ ≫
          hilbProjChartι K (coprime_mul_deg (SetLike.one_mem_graded (ProjHomog K N)) p'.1.2)
            (Nat.succ_pos 0) (m + 1))
        (Spec.map (CommRingCat.ofHom ρ.toRingHom)) Φ'_K (uOf p') := by
      have hcomm_V :
          (hilbChartι K (Away (ProjHomog K N) (1 * p'.1.1)) (m + 1) _ ≫
            hilbProjChartι K (coprime_mul_deg (SetLike.one_mem_graded (ProjHomog K N)) p'.1.2)
              (Nat.succ_pos 0) (m + 1)) ≫ Φ'_K =
          Spec.map (CommRingCat.ofHom ρ.toRingHom) ≫ uOf p' := by
        rw [← cancel_mono V_K.ι]
        simp only [Category.assoc, hΦ'_K_fac, huOf_fac p']
        exact hpb_G.w
      exact IsPullback.of_isLimit (PullbackCone.IsLimit.mk hcomm_V
        (fun s ↦ hpb_G.lift s.fst s.snd (by
          change s.fst ≫ Φ_K = s.snd ≫ chartι K (zOf p')
          rw [← hΦ'_K_fac, ← huOf_fac p', ← Category.assoc, ← Category.assoc, s.condition]))
        (fun s ↦ hpb_G.lift_fst _ _ _)
        (fun s ↦ hpb_G.lift_snd _ _ _)
        (fun s m hm1 hm2 ↦ hpb_G.hom_ext
          (by rw [hm1, hpb_G.lift_fst])
          (by rw [hm2, hpb_G.lift_snd])))
    have : IsClosedImmersion (Spec.map (CommRingCat.ofHom ρ.toRingHom)) :=
      .spec_of_surjective _ hρ_surj
    change IsClosedImmersion (pullback.snd Φ'_K (uOf p'))
    rw [← hpb_V.isoPullback_inv_snd]
    infer_instance
  have hsurj_spec : Surjective (Spec.map (CommRingCat.ofHom (algebraMap k K))) :=
    ⟨fun _ ↦ ⟨IsLocalRing.closedPoint K, Subsingleton.elim _ _⟩⟩
  have hpb_H := isPullback_hilbProjBaseChangeHom k K N (m + 1)
  have hpb_G := isPullback_grassProjBaseChangeHom k K N m
  have hsurj_H : Surjective π_H := MorphismProperty.of_isPullback hpb_H.flip hsurj_spec
  have hsub_k : Set.range Φ_k ⊆ Set.range U_k.ι := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨h, rfl⟩
    obtain ⟨h', rfl⟩ := hsurj_H.1 h
    change (π_H ≫ Φ_k) h' ∈ (U_k : Set _)
    rw [hilbProjBaseChangeHom_comp_hilbProjToGrass k K N m, Scheme.Hom.comp_apply]
    change Φ_K h' ∈ (π_G ⁻¹ᵁ U_k : Set _)
    rw [hpre, ← Scheme.Opens.range_ι]
    exact hsub_K ⟨h', rfl⟩
  let Φ'_k : (hilbPointsRepProj k N (m + 1)).scheme ⟶ U_k.toScheme :=
    IsOpenImmersion.lift U_k.ι Φ_k hsub_k
  have hΦ'_k_fac : Φ'_k ≫ U_k.ι = Φ_k := IsOpenImmersion.lift_fac _ _ _
  let e_V : V_K.toScheme ≅ (π_G ⁻¹ᵁ U_k).toScheme :=
    (Module.Grassmannian.scheme K (ProjHomog K N (m + 1)) (m + 1)).isoOfEq hpre.symm
  let π_U : V_K.toScheme ⟶ U_k.toScheme := e_V.hom ≫ (π_G ∣_ U_k)
  have hpb_U : IsPullback π_U V_K.ι U_k.ι π_G := by
    refine IsPullback.of_iso (isPullback_morphismRestrict π_G U_k) e_V.symm (Iso.refl _)
      (Iso.refl _) (Iso.refl _) ?_ ?_ (by simp) (by simp)
    · rw [Iso.refl_hom, Category.comp_id, Iso.symm_hom, Iso.inv_hom_id_assoc]
    · rw [Iso.refl_hom, Category.comp_id, Iso.symm_hom]
      exact (Iso.eq_inv_comp e_V).mpr (Scheme.isoOfEq_hom_ι _ _)
  have hflat_spec : Flat (Spec.map (CommRingCat.ofHom (algebraMap k K))) := by
    have : Module.Free k K := Module.Free.of_divisionRing k K
    exact (HasRingHomProperty.Spec_iff (P := @Flat)).mpr
      (RingHom.flat_algebraMap_iff.mpr Module.Flat.of_free)
  have hqc_spec : QuasiCompact (Spec.map (CommRingCat.ofHom (algebraMap k K))) := inferInstance
  have hsurj_G : Surjective π_G := MorphismProperty.of_isPullback hpb_G.flip hsurj_spec
  have hflat_G : Flat π_G := MorphismProperty.of_isPullback hpb_G.flip hflat_spec
  have hqc_G : QuasiCompact π_G := MorphismProperty.of_isPullback hpb_G.flip hqc_spec
  have hsurj_U : Surjective π_U := MorphismProperty.of_isPullback hpb_U.flip hsurj_G
  have hflat_U : Flat π_U := MorphismProperty.of_isPullback hpb_U.flip hflat_G
  have hqc_U : QuasiCompact π_U := MorphismProperty.of_isPullback hpb_U.flip hqc_G
  have hcomm_U : π_H ≫ Φ'_k = Φ'_K ≫ π_U := by
    rw [← cancel_mono U_k.ι, Category.assoc, Category.assoc, hΦ'_k_fac, hpb_U.w,
      ← Category.assoc, hΦ'_K_fac]
    exact hilbProjBaseChangeHom_comp_hilbProjToGrass k K N m
  have hpb_all : IsPullback π_H Φ'_K Φ'_k π_U := by
    have hpb_mid : IsPullback π_H Φ_K Φ_k π_G :=
      IsPullback.of_bot (by simpa only [← hilbProjToGrass_toSpec] using hpb_H)
        (hilbProjBaseChangeHom_comp_hilbProjToGrass k K N m) hpb_G
    have hpb_bot : IsPullback π_H (Φ'_K ≫ V_K.ι) (Φ'_k ≫ U_k.ι) π_G := by
      simpa only [hΦ'_K_fac, hΦ'_k_fac] using hpb_mid
    exact IsPullback.of_bot hpb_bot hcomm_U hpb_U
  have hclosed_k : IsClosedImmersion Φ'_k :=
    MorphismProperty.of_isPullback_of_descendsAlong
      (P := @IsClosedImmersion) (Q := @Surjective ⊓ @Flat ⊓ @QuasiCompact)
      hpb_all.flip ⟨⟨hsurj_U, hflat_U⟩, hqc_U⟩ hclosed_K
  change IsImmersion Φ_k
  rw [← hΦ'_k_fac]
  exact IsImmersion.comp Φ'_k U_k.ι

/-- **Quasi-projectivity of `Hilb^n(ℙ^N_k)`**: for any field `k` and `N, n : ℕ`, the Hilbert scheme
of `n` points on `ℙ^N_k` is quasi-projective over `Spec k`. -/
theorem isQuasiProjective_hilbPointsRepProj (k : Type u) [Field k] (N n : ℕ) :
    IsQuasiProjective (hilbPointsRepProj k N n).toBase := by
  cases n with
  | zero =>
    let R₀ := hilbPointsRepZero (Proj.toSpecCoeff (ProjHomog k N))
    let e := (hilbPointsRepProj k N 0).isoOfRep R₀ ≪≫
      hilbPointsRepZeroIso (Proj.toSpecCoeff (ProjHomog k N))
    have : IsIso e.hom.left := (Over.forget _).map_isIso e.hom
    have hto : (hilbPointsRepProj k N 0).toBase = e.hom.left :=
      ((Category.comp_id (e.hom.left : _ ⟶ Spec (.of k))).symm.trans (Over.w e.hom)).symm
    rw [hto]
    exact IsQuasiProjective.of_isIso e.hom.left
  | succ m =>
    have : IsImmersion (hilbProjToGrass k N m) := isImmersion_hilbProjToGrass k N m
    have : IsProjective (Module.Grassmannian.toSpec k (ProjHomog k N (m + 1)) (m + 1)) :=
      isProjective_grassmannian_toSpec (m + 1)
    rw [← hilbProjToGrass_toSpec k N m]
    exact isQuasiProjective_comp_immersion_of_field (hilbProjToGrass k N m)
      (Module.Grassmannian.toSpec k (ProjHomog k N (m + 1)) (m + 1))

/-- **Quasi-projectivity of `Hilb^n(X)`**: for any quasi-projective scheme `f : X ⟶ Spec k` over
a field `k`, any `n : ℕ`, and any representing scheme `R : HilbPointsRep f n`, the structure
morphism `R.toBase : R.scheme ⟶ Spec k` is quasi-projective. -/
theorem isQuasiProjective_hilbPointsRepQuasiProj {k : Type u} [Field k] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of k)) [IsQuasiProjective f] (n : ℕ) (R : HilbPointsRep f n) :
    IsQuasiProjective R.toBase := by
  obtain ⟨N, ι, hι, hto⟩ := exists_immersion_into_hilbProj f n R
  have : IsQuasiProjective (hilbPointsRepProj k N n).toBase :=
    isQuasiProjective_hilbPointsRepProj k N n
  rw [← hto]
  exact isQuasiProjective_comp_immersion_of_field ι (hilbPointsRepProj k N n).toBase

end QuasiProjectivity

end TauCeti.AlgebraicGeometry
