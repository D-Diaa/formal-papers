module

public import PaperLib.AlgebraicGeometry.Cohomology.KollarBochnerNakano
public import PaperLib.AlgebraicGeometry.Cohomology.KollarDolbeaultHodge
public import PaperLib.AlgebraicGeometry.Cohomology.KollarEnokiPointwise

/-!
# Enoki's Analytic Kollár Injectivity Theorem and `Hʳ(ℂℙᵏ, 𝒪) = 0`

This module combines the global Dolbeault Hodge decomposition (`KollarDolbeaultHodge`), the
twisted Kähler identities and Bochner–Kodaira–Nakano identity (`KollarBochnerNakano`), and the
pointwise Enoki curvature nonnegativity / equality analysis (`KollarEnokiPointwise`) to establish:

1. **`subsingleton_H_holomorphicStructureSheaf_complexProjectiveSpace`**: for all `k : ℕ` and
   `r > 0`, the analytic structure sheaf cohomology `Hʳ(ℂℙᵏ, 𝒪_{ℂℙᵏ})` vanishes (`Subsingleton`).
   (This discharges the analytic vanishing hypothesis in Serre GAGA `KollarProjectiveGaga`.)
2. **`kollar_injectivity_dolbeault`**: Enoki's (1990) differential-geometric proof of Kollár's
   injectivity theorem on compact Hausdorff Kähler manifolds of positive dimension `d' + 1`:
   if `L` is a holomorphic line bundle admitting a basepoint-free finite system of global sections
   of `L^{⊗ r}` (`r > 0`) and `s ∈ H⁰(M, L^{⊗ m})` (`m > 0`) has dense nonvanishing locus, then
   multiplication by `s` induces an injective `ℂ`-linear map on Dolbeault cohomology
   `H^{d' + 1, q}(M, L) ↪ H^{d' + 1, q}(M, L^{⊗ (m + 1)})` for every `q : ℕ`.
-/

public section

noncomputable section

open CategoryTheory Manifold TopologicalSpace
open scoped ContDiff

namespace AlgebraicGeometry.Kollar

/-- Finite-dimensionality of `Fin d → ℂ` over `ℝ`. -/
local instance instFiniteDimensionalRealFinComplexEnokiMain (d : ℕ) :
    FiniteDimensional ℝ (Fin d → ℂ) :=
  FiniteDimensional.trans ℝ ℂ (Fin d → ℂ)

/-- Smooth real-manifold structure from a complex manifold structure. -/
local instance (priority := high) instIsManifoldRealInfOfComplexEnokiMain {d : ℕ} {N : Type*}
    [TopologicalSpace N] [ChartedSpace (Fin d → ℂ) N] [IsManifold 𝓘(ℂ, Fin d → ℂ) ∞ N] :
    IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ N :=
  IsManifold.restrictScalars ℝ ‹_›

/-- `C^2` real-manifold structure from a complex manifold structure. -/
local instance (priority := high) instIsManifoldRealTwoOfComplexEnokiMain {d : ℕ} {N : Type*}
    [TopologicalSpace N] [ChartedSpace (Fin d → ℂ) N] [IsManifold 𝓘(ℂ, Fin d → ℂ) ∞ N] :
    IsManifold 𝓘(ℝ, Fin d → ℂ) 2 N :=
  IsManifold.of_le (n := ∞) (by simp)

/-- `C^1` real-manifold structure from a complex manifold structure. -/
local instance (priority := high) instIsManifoldRealOneOfComplexEnokiMain {d : ℕ} {N : Type*}
    [TopologicalSpace N] [ChartedSpace (Fin d → ℂ) N] [IsManifold 𝓘(ℂ, Fin d → ℂ) ∞ N] :
    IsManifold 𝓘(ℝ, Fin d → ℂ) 1 N :=
  IsManifold.of_le (n := ∞) (by simp)

/-! ### 1. Vanishing of `Hʳ(ℂℙᵏ, 𝒪_{ℂℙᵏ})` for `r > 0` -/

/-- **Higher analytic cohomology vanishing of `𝒪_{ℂℙᵏ}`**: for every `k : ℕ` and every `r > 0`,
`Hʳ(ℂℙᵏ, 𝒪_{ℂℙᵏ}) = 0` (`Subsingleton`). -/
theorem subsingleton_H_holomorphicStructureSheaf_complexProjectiveSpace (k r : ℕ) (hr : 0 < r) :
    Subsingleton (CategoryTheory.Sheaf.H.{0}
      ((SheafOfModules.toSheaf.{0}
        (holomorphicLocallyRingedSpace (Fin k → ℂ)
          (TauCeti.ComplexProjectiveSpace k)).toSheafedSpace.ringCatSheaf).obj
        (SheafOfModules.unit
          (holomorphicLocallyRingedSpace (Fin k → ℂ)
            (TauCeti.ComplexProjectiveSpace k)).toSheafedSpace.ringCatSheaf)) r) := by
  refine subsingleton_H_holomorphicStructureSheaf_complexProjectiveSpace_of_delHarmonic k r hr ?_
  intro d' _ c
  let htriv := HermitianLineMetric.trivial (Fin (d' + 1) → ℂ)
    (TauCeti.ComplexProjectiveSpace (d' + 1))
  let hσ := PaperLib.Geometry.Complex.ComplexProjectiveSpace.isKahler_fubiniStudyForm (d' + 1)
  let αK := (dolbeaultHarmonicEquivCohomology htriv hσ 0 r).symm c
  have hΔ : dolbeaultLaplacianBundle htriv hσ 0 r αK.1 = 0 := LinearMap.mem_ker.mp αK.2
  have hα := delBarBundle_eq_zero_of_harmonic htriv hσ 0 r hΔ
  have hc : dolbeaultClassOfClosed _ 0 r αK.1 hα = c :=
    (dolbeaultClassOfClosed_def _ 0 r αK.1 hα).trans <|
      (dolbeaultHarmonicEquivCohomology_apply htriv hσ 0 r αK).symm.trans
        ((dolbeaultHarmonicEquivCohomology htriv hσ 0 r).apply_symm_apply c)
  exact ⟨αK.1, hα, hc,
    (dolbeaultLaplacianBundle_trivial_eq_delLaplacianBundle hσ 0 r αK.1).symm.trans hΔ⟩

/-! ### 2. Functoriality of `dolbeaultClassOfClosed` and Enoki's Injectivity Theorem -/

private lemma dolbeaultBundleComplexMap_homology_dolbeaultClassOfClosed
    {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
    {L₁ L₂ : HolomorphicLineBundle E M} (φ : HolomorphicLineBundleHom L₁ L₂) (p q : ℕ)
    (α : BundleDolbeaultForm L₁ ⊤ p q) (hα : BundleDolbeaultForm.delBarBundle L₁ ⊤ p q α = 0) :
    ((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℂ) _ q).map
        (dolbeaultBundleComplexMap φ p)) (dolbeaultClassOfClosed L₁ p q α hα) =
      dolbeaultClassOfClosed L₂ p q (BundleDolbeaultForm.mapHom φ ⊤ p q α)
        ((BundleDolbeaultForm.delBarBundle_mapHom φ ⊤ p q α).trans
          ((congrArg (BundleDolbeaultForm.mapHom φ ⊤ p (q + 1)) hα).trans
            (BundleDolbeaultForm.mapHom φ ⊤ p (q + 1)).map_zero)) := by
  let f := dolbeaultBundleComplexMap φ p
  let K₁ := dolbeaultBundleComplex L₁ p
  let K₂ := dolbeaultBundleComplex L₂ p
  let hα' : BundleDolbeaultForm.delBarBundle L₂ ⊤ p q
      (BundleDolbeaultForm.mapHom φ ⊤ p q α) = 0 :=
    (BundleDolbeaultForm.delBarBundle_mapHom φ ⊤ p q α).trans
      ((congrArg (BundleDolbeaultForm.mapHom φ ⊤ p (q + 1)) hα).trans
        (BundleDolbeaultForm.mapHom φ ⊤ p (q + 1)).map_zero)
  let z₁ : K₁.cycles q := K₁.cyclesMk (i := q) ((dolbeaultBundleComplexXIso L₁ p q).inv α)
    (q + 1) ((ComplexShape.up ℕ).next_eq' rfl) (by
      change K₁.d q (q + 1) ((dolbeaultBundleComplexXIso L₁ p q).inv α) = 0
      rw [dolbeaultBundleComplex_d_succ]; exact hα)
  let z₂ : K₂.cycles q := K₂.cyclesMk (i := q)
    ((dolbeaultBundleComplexXIso L₂ p q).inv (BundleDolbeaultForm.mapHom φ ⊤ p q α))
    (q + 1) ((ComplexShape.up ℕ).next_eq' rfl) (by
      change K₂.d q (q + 1) ((dolbeaultBundleComplexXIso L₂ p q).inv
        (BundleDolbeaultForm.mapHom φ ⊤ p q α)) = 0
      rw [dolbeaultBundleComplex_d_succ]; exact hα')
  have hnat : ((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℂ) _ q).map f)
      (K₁.homologyπ q z₁) = K₂.homologyπ q (HomologicalComplex.cyclesMap f q z₁) :=
    ConcreteCategory.congr_hom (HomologicalComplex.homologyπ_naturality f q) z₁
  have hcyc : HomologicalComplex.cyclesMap f q z₁ = z₂ := by
    apply (ModuleCat.mono_iff_injective (K₂.iCycles q)).mp inferInstance
    have hi1 := ConcreteCategory.congr_hom (HomologicalComplex.cyclesMap_i f q) z₁
    have hmk1 : K₁.iCycles q z₁ = (dolbeaultBundleComplexXIso L₁ p q).inv α :=
      HomologicalComplex.i_cyclesMk K₁ _ (q + 1) ((ComplexShape.up ℕ).next_eq' rfl) _
    have hmk2 : K₂.iCycles q z₂ =
        (dolbeaultBundleComplexXIso L₂ p q).inv (BundleDolbeaultForm.mapHom φ ⊤ p q α) :=
      HomologicalComplex.i_cyclesMk K₂ _ (q + 1) ((ComplexShape.up ℕ).next_eq' rfl) _
    exact hi1.trans ((congrArg (f.f q) hmk1).trans hmk2.symm)
  exact (congrArg ((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℂ) _ q).map f)
      (dolbeaultClassOfClosed_def L₁ p q α hα)).trans <|
    hnat.trans <| (congrArg (K₂.homologyπ q) hcyc).trans
      (dolbeaultClassOfClosed_def L₂ p q (BundleDolbeaultForm.mapHom φ ⊤ p q α) hα').symm

private lemma eq_zero_of_sub_eq_I_smul_zero {V : Type*} [AddCommGroup V] [Module ℂ V]
    {a b c : V} (hsub : a - b = Complex.I • c) (ha : a = 0) (hc : c = 0) : b = 0 := by
  rw [ha, hc, zero_sub, smul_zero, neg_eq_zero] at hsub
  exact hsub

private lemma eq_zero_of_zero_sub_zero_eq_I_smul {V : Type*} [AddCommGroup V] [Module ℂ V]
    {a b c : V} (hsub : a - b = Complex.I • c) (ha : a = 0) (hb : b = 0) : c = 0 := by
  rw [ha, hb, sub_self] at hsub
  have h1 := congrArg (Complex.I⁻¹ • ·) hsub.symm
  rw [inv_smul_smul₀ Complex.I_ne_zero, smul_zero] at h1
  exact h1

private lemma eq_zero_of_eq_add_zero_zero {V : Type*} [AddCommGroup V]
    {x a b : V} (heq : x = a + b) (ha : a = 0) (hb : b = 0) : x = 0 := by
  rw [heq, ha, hb, add_zero]

private lemma enoki_wedge_and_adj_of_harmonic {d' : ℕ} {M : Type} [TopologicalSpace M]
    [ChartedSpace (Fin (d' + 1) → ℂ) M] [IsManifold 𝓘(ℂ, Fin (d' + 1) → ℂ) ∞ M]
    [CompactSpace M] [T2Space M]
    {σ : TauCeti.SmoothTwoForm 𝓘(ℝ, Fin (d' + 1) → ℂ) M} (hσ : σ.IsKahler (Fin (d' + 1) → ℂ))
    (L : HolomorphicLineBundle (Fin (d' + 1) → ℂ) M) (m r : ℕ) (hm : 0 < m) (hr : 0 < r)
    (s : HolomorphicSection (L.npow m))
    (hs_dense : Dense {x : M | ∃ (i : L.ι) (hi : x ∈ L.cover i), s.sec i ⟨x, hi⟩ ≠ 0})
    {N : ℕ} (f : Fin N → HolomorphicSection (L.npow r))
    (hf : ∀ x : M, ∃ (i : L.ι) (hi : x ∈ L.cover i) (k : Fin N), (f k).sec i ⟨x, hi⟩ ≠ 0)
    (q' : ℕ) (α : BundleDolbeaultForm L ⊤ (d' + 1) (q' + 1))
    (hΔ : dolbeaultLaplacianBundle (HermitianLineMetric.enokiMetric L m r hm hr s f hf) hσ
      (d' + 1) (q' + 1) α = 0) :
    BundleDolbeaultForm.wedgeOneZeroNpow
        (BundleDolbeaultForm.delBundle
          ((HermitianLineMetric.enokiMetric L m r hm hr s f hf).npow m) ⊤ 0 0 (s.toBundleForm ⊤))
        (lefschetzLambdaBundle hσ d' q' α) = 0 ∧
      delBarBundleAdj (HermitianLineMetric.enokiMetric L m r hm hr s f hf) hσ
        (d' + 1) q' α = 0 := by
  let h := HermitianLineMetric.enokiMetric L m r hm hr s f hf
  have hpos := enoki_bundleL2Inner_re_nonneg m r hm hr s f hf hσ q' α
  have hΔK : dolbeaultLaplacian h hσ (d' + 1) (q' + 1) (KahlerBundleForm.ofForm α) = 0 :=
    KahlerBundleForm.ext <|
      (toForm_dolbeaultLaplacian h hσ (d' + 1) (q' + 1) (KahlerBundleForm.ofForm α)).trans <|
        (congrArg (dolbeaultLaplacianBundle h hσ (d' + 1) (q' + 1))
          (KahlerBundleForm.toForm_ofForm α)).trans <|
          hΔ.trans (KahlerBundleForm.toForm_zero (h := h) (hσ := hσ)
            (p := d' + 1) (q := q' + 1)).symm
  have hcurv0 : (bundleL2Inner h hσ
      (Complex.I • BundleDolbeaultForm.wedgeCurvature (chernCurvature h) ⊤ d' q'
        (lefschetzLambdaBundle hσ d' q' α)) α).re = 0 :=
    (bochner_nakano_harmonic_top_succ h hσ q' (KahlerBundleForm.ofForm α) hΔK hpos).2.2
  exact ⟨enoki_wedgeOneZeroNpow_delBundle_eq_zero_of_bundleL2Inner_re_le_zero
      m r hm hr s f hf hs_dense hσ q' α hcurv0.le,
    congrArg KahlerBundleForm.toForm
      ((dolbeaultLaplacian_eq_zero_iff h hσ (d' + 1) q' (KahlerBundleForm.ofForm α)).mp hΔK).1⟩

private lemma enoki_delBundle_lambda_mulNpow_eq_zero {d' : ℕ} {M : Type} [TopologicalSpace M]
    [ChartedSpace (Fin (d' + 1) → ℂ) M] [IsManifold 𝓘(ℂ, Fin (d' + 1) → ℂ) ∞ M]
    {σ : TauCeti.SmoothTwoForm 𝓘(ℝ, Fin (d' + 1) → ℂ) M} (hσ : σ.IsKahler (Fin (d' + 1) → ℂ))
    {L : HolomorphicLineBundle (Fin (d' + 1) → ℂ) M} (h : HermitianLineMetric L)
    (m : ℕ) (s : HolomorphicSection (L.npow m)) (q' : ℕ)
    (α : BundleDolbeaultForm L ⊤ (d' + 1) (q' + 1))
    (hwedge0 : BundleDolbeaultForm.wedgeOneZeroNpow
      (BundleDolbeaultForm.delBundle (h.npow m) ⊤ 0 0 (s.toBundleForm ⊤))
      (lefschetzLambdaBundle hσ d' q' α) = 0)
    (hα_adj : delBarBundleAdj h hσ (d' + 1) q' α = 0) :
    BundleDolbeaultForm.delBundle (h.npow (m + 1)) ⊤ d' q'
      (lefschetzLambdaBundle hσ d' q'
        (BundleDolbeaultForm.mapHom (HolomorphicLineBundleHom.mulNpowSectionHom L m s)
          ⊤ (d' + 1) (q' + 1) α)) = 0 := by
  let φ := HolomorphicLineBundleHom.mulNpowSectionHom L m s
  have hz1 : lefschetzLambdaBundle hσ (d' + 1) q'
      (BundleDolbeaultForm.delBundle h ⊤ (d' + 1) (q' + 1) α) = 0 :=
    (congrArg (lefschetzLambdaBundle hσ (d' + 1) q')
      (bundleDolbeaultForm_eq_zero_of_lt _ (Or.inl (Nat.lt_succ_self (d' + 1))))).trans
      (lefschetzLambdaBundle hσ (d' + 1) q').map_zero
  have hdel_Λα : BundleDolbeaultForm.delBundle h ⊤ d' q'
      (lefschetzLambdaBundle hσ d' q' α) = 0 :=
    @eq_zero_of_sub_eq_I_smul_zero _
      (bundleDolbeaultForms L ⊤ (d' + 1) q').addCommGroup
      (bundleDolbeaultForms L ⊤ (d' + 1) q').module _ _ _
      (lefschetzLambdaBundle_delBundle_sub h hσ α) hz1 hα_adj
  exact @eq_zero_of_eq_add_zero_zero _
    (bundleDolbeaultForms (L.npow (m + 1)) ⊤ (d' + 1) q').addCommGroup _ _ _
    ((congrArg (BundleDolbeaultForm.delBundle (h.npow (m + 1)) ⊤ d' q')
      (lefschetzLambdaBundle_mulNpowSectionHom m s hσ d' q' α)).trans
      (BundleDolbeaultForm.delBundle_mulNpowSectionHom h m s ⊤ d' q'
        (lefschetzLambdaBundle hσ d' q' α)))
    hwedge0
    ((congrArg (BundleDolbeaultForm.mapHom φ ⊤ (d' + 1) q') hdel_Λα).trans
      (BundleDolbeaultForm.mapHom φ ⊤ (d' + 1) q').map_zero)

private lemma harmonic_succ_of_delBundle_lambda_eq_zero {d' : ℕ} {M : Type} [TopologicalSpace M]
    [ChartedSpace (Fin (d' + 1) → ℂ) M] [IsManifold 𝓘(ℂ, Fin (d' + 1) → ℂ) ∞ M]
    {σ : TauCeti.SmoothTwoForm 𝓘(ℝ, Fin (d' + 1) → ℂ) M} (hσ : σ.IsKahler (Fin (d' + 1) → ℂ))
    {L : HolomorphicLineBundle (Fin (d' + 1) → ℂ) M} (h : HermitianLineMetric L)
    (q' : ℕ) (β : BundleDolbeaultForm L ⊤ (d' + 1) (q' + 1))
    (hdel_Λ : BundleDolbeaultForm.delBundle h ⊤ d' q' (lefschetzLambdaBundle hσ d' q' β) = 0)
    (hdb : BundleDolbeaultForm.delBarBundle L ⊤ (d' + 1) (q' + 1) β = 0) :
    dolbeaultLaplacianBundle h hσ (d' + 1) (q' + 1) β = 0 := by
  have hz2 : lefschetzLambdaBundle hσ (d' + 1) q'
      (BundleDolbeaultForm.delBundle h ⊤ (d' + 1) (q' + 1) β) = 0 :=
    (congrArg (lefschetzLambdaBundle hσ (d' + 1) q')
      (bundleDolbeaultForm_eq_zero_of_lt _ (Or.inl (Nat.lt_succ_self (d' + 1))))).trans
      (lefschetzLambdaBundle hσ (d' + 1) q').map_zero
  have hadj : delBarBundleAdj h hσ (d' + 1) q' β = 0 :=
    @eq_zero_of_zero_sub_zero_eq_I_smul _
      (bundleDolbeaultForms L ⊤ (d' + 1) q').addCommGroup
      (bundleDolbeaultForms L ⊤ (d' + 1) q').module _ _ _
      (lefschetzLambdaBundle_delBundle_sub h hσ β) hz2 hdel_Λ
  exact @eq_zero_of_eq_add_zero_zero _
    (bundleDolbeaultForms L ⊤ (d' + 1) (q' + 1)).addCommGroup _ _ _
    (dolbeaultLaplacianBundle_succ_apply h hσ (d' + 1) q' β)
    ((congrArg (BundleDolbeaultForm.delBarBundle L ⊤ (d' + 1) q') hadj).trans
      (BundleDolbeaultForm.delBarBundle L ⊤ (d' + 1) q').map_zero)
    ((congrArg (delBarBundleAdj h hσ (d' + 1) (q' + 1)) hdb).trans
      (delBarBundleAdj h hσ (d' + 1) (q' + 1)).map_zero)

private lemma mulNpowSectionHom_harmonic_succ {d' : ℕ} {M : Type} [TopologicalSpace M]
    [ChartedSpace (Fin (d' + 1) → ℂ) M] [IsManifold 𝓘(ℂ, Fin (d' + 1) → ℂ) ∞ M]
    [CompactSpace M] [T2Space M]
    {σ : TauCeti.SmoothTwoForm 𝓘(ℝ, Fin (d' + 1) → ℂ) M} (hσ : σ.IsKahler (Fin (d' + 1) → ℂ))
    (L : HolomorphicLineBundle (Fin (d' + 1) → ℂ) M) (m r : ℕ) (hm : 0 < m) (hr : 0 < r)
    (s : HolomorphicSection (L.npow m))
    (hs_dense : Dense {x : M | ∃ (i : L.ι) (hi : x ∈ L.cover i), s.sec i ⟨x, hi⟩ ≠ 0})
    {N : ℕ} (f : Fin N → HolomorphicSection (L.npow r))
    (hf : ∀ x : M, ∃ (i : L.ι) (hi : x ∈ L.cover i) (k : Fin N), (f k).sec i ⟨x, hi⟩ ≠ 0)
    (q' : ℕ) (α : BundleDolbeaultForm L ⊤ (d' + 1) (q' + 1))
    (hΔ : dolbeaultLaplacianBundle (HermitianLineMetric.enokiMetric L m r hm hr s f hf) hσ
      (d' + 1) (q' + 1) α = 0)
    (hsα_db : BundleDolbeaultForm.delBarBundle (L.npow (m + 1)) ⊤ (d' + 1) (q' + 1)
      (BundleDolbeaultForm.mapHom (HolomorphicLineBundleHom.mulNpowSectionHom L m s)
        ⊤ (d' + 1) (q' + 1) α) = 0) :
    dolbeaultLaplacianBundle ((HermitianLineMetric.enokiMetric L m r hm hr s f hf).npow (m + 1))
      hσ (d' + 1) (q' + 1)
      (BundleDolbeaultForm.mapHom (HolomorphicLineBundleHom.mulNpowSectionHom L m s)
        ⊤ (d' + 1) (q' + 1) α) = 0 := by
  obtain ⟨hwedge0, hα_adj⟩ :=
    enoki_wedge_and_adj_of_harmonic hσ L m r hm hr s hs_dense f hf q' α hΔ
  exact harmonic_succ_of_delBundle_lambda_eq_zero hσ _ q' _
    (enoki_delBundle_lambda_mulNpow_eq_zero hσ _ m s q' α hwedge0 hα_adj) hsα_db

/-- **Enoki's analytic Kollár injectivity theorem on compact Kähler manifolds**:
on a compact Hausdorff Kähler manifold `(M, σ)` of complex dimension `d' + 1`, let `L` be a
holomorphic line bundle admitting a finite basepoint-free system of global holomorphic sections
`f : Fin N → H⁰(M, L^{⊗ r})` (`r > 0`), and let `s ∈ H⁰(M, L^{⊗ m})` (`m > 0`) have dense
nonvanishing locus. Then for every `q : ℕ`, multiplication by `s` induces an injective map on
Dolbeault cohomology `H^{d' + 1, q}(M, L) ↪ H^{d' + 1, q}(M, L^{⊗ (m + 1)})`. -/
theorem kollar_injectivity_dolbeault {d' : ℕ} {M : Type} [TopologicalSpace M]
    [ChartedSpace (Fin (d' + 1) → ℂ) M] [IsManifold 𝓘(ℂ, Fin (d' + 1) → ℂ) ∞ M]
    [CompactSpace M] [T2Space M]
    {σ : TauCeti.SmoothTwoForm 𝓘(ℝ, Fin (d' + 1) → ℂ) M} (hσ : σ.IsKahler (Fin (d' + 1) → ℂ))
    (L : HolomorphicLineBundle (Fin (d' + 1) → ℂ) M) (m r : ℕ) (hm : 0 < m) (hr : 0 < r)
    (s : HolomorphicSection (L.npow m))
    (hs_dense : Dense {x : M | ∃ (i : L.ι) (hi : x ∈ L.cover i), s.sec i ⟨x, hi⟩ ≠ 0})
    {N : ℕ} (f : Fin N → HolomorphicSection (L.npow r))
    (hf : ∀ x : M, ∃ (i : L.ι) (hi : x ∈ L.cover i) (k : Fin N), (f k).sec i ⟨x, hi⟩ ≠ 0)
    (q : ℕ) :
    Function.Injective ((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℂ) _ q).map
      (dolbeaultBundleComplexMap (HolomorphicLineBundleHom.mulNpowSectionHom L m s) (d' + 1))) := by
  let φ := HolomorphicLineBundleHom.mulNpowSectionHom L m s
  let mapH := (HomologicalComplex.homologyFunctor (ModuleCat.{0} ℂ) _ q).map
    (dolbeaultBundleComplexMap φ (d' + 1))
  refine (injective_iff_map_eq_zero mapH.hom).mpr fun c hc0 ↦ ?_
  let h := HermitianLineMetric.enokiMetric L m r hm hr s f hf
  let hm1 := h.npow (m + 1)
  let αK := (dolbeaultHarmonicEquivCohomology h hσ (d' + 1) q).symm c
  let α : BundleDolbeaultForm L ⊤ (d' + 1) q := αK.1
  have hΔ : dolbeaultLaplacianBundle h hσ (d' + 1) q α = 0 := LinearMap.mem_ker.mp αK.2
  have hα : BundleDolbeaultForm.delBarBundle L ⊤ (d' + 1) q α = 0 :=
    delBarBundle_eq_zero_of_harmonic h hσ (d' + 1) q hΔ
  have hc_cl : dolbeaultClassOfClosed L (d' + 1) q α hα = c :=
    (dolbeaultClassOfClosed_def L (d' + 1) q α hα).trans <|
      (dolbeaultHarmonicEquivCohomology_apply h hσ (d' + 1) q αK).symm.trans
        ((dolbeaultHarmonicEquivCohomology h hσ (d' + 1) q).apply_symm_apply c)
  let sα : BundleDolbeaultForm (L.npow (m + 1)) ⊤ (d' + 1) q :=
    BundleDolbeaultForm.mapHom φ ⊤ (d' + 1) q α
  have hsα_db : BundleDolbeaultForm.delBarBundle (L.npow (m + 1)) ⊤ (d' + 1) q sα = 0 :=
    (delBarBundle_mulNpowSectionHom m s (d' + 1) q α).trans
      ((congrArg (BundleDolbeaultForm.mapHom φ ⊤ (d' + 1) (q + 1)) hα).trans
        (BundleDolbeaultForm.mapHom φ ⊤ (d' + 1) (q + 1)).map_zero)
  have hsα_class0 : dolbeaultClassOfClosed (L.npow (m + 1)) (d' + 1) q sα hsα_db = 0 := by
    have hmap := dolbeaultBundleComplexMap_homology_dolbeaultClassOfClosed φ (d' + 1) q α hα
    rw [← hmap, hc_cl]
    exact hc0
  have hsα_harm : dolbeaultLaplacianBundle hm1 hσ (d' + 1) q sα = 0 := by
    cases q with
    | zero =>
      exact (dolbeaultLaplacianBundle_zero_apply hm1 hσ (d' + 1) sα).trans <|
        (congrArg (delBarBundleAdj hm1 hσ (d' + 1) 0) hsα_db).trans
          (delBarBundleAdj hm1 hσ (d' + 1) 0).map_zero
    | succ q' =>
      exact mulNpowSectionHom_harmonic_succ hσ L m r hm hr s hs_dense f hf q' α hΔ hsα_db
  let sαK : LinearMap.ker (dolbeaultLaplacianBundle hm1 hσ (d' + 1) q) :=
    ⟨sα, LinearMap.mem_ker.mpr hsα_harm⟩
  have hsαK0 : dolbeaultHarmonicEquivCohomology hm1 hσ (d' + 1) q sαK = 0 :=
    (dolbeaultHarmonicEquivCohomology_apply hm1 hσ (d' + 1) q sαK).trans <|
      (dolbeaultClassOfClosed_def (L.npow (m + 1)) (d' + 1) q sα hsα_db).symm.trans hsα_class0
  have hsα0 : sα = 0 :=
    congrArg Subtype.val ((dolbeaultHarmonicEquivCohomology hm1 hσ (d' + 1) q).injective
      (hsαK0.trans (dolbeaultHarmonicEquivCohomology hm1 hσ (d' + 1) q).map_zero.symm))
  have hα0 : α = 0 := eq_zero_of_mulNpowSectionHom_eq_zero_of_dense m s hs_dense α hsα0
  have hαK0 : αK = 0 := Subtype.ext hα0
  exact ((dolbeaultHarmonicEquivCohomology h hσ (d' + 1) q).apply_symm_apply c).symm.trans <|
    (congrArg (dolbeaultHarmonicEquivCohomology h hσ (d' + 1) q) hαK0).trans
      (dolbeaultHarmonicEquivCohomology h hσ (d' + 1) q).map_zero

end AlgebraicGeometry.Kollar

end

end
