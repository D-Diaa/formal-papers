module

public import PaperLib.Geometry.Hyperbolic.WeilPetersson.Defs

import TauCeti.Analysis.Complex.Fuchsian.DirichletDomain.Basic
import TauCeti.Analysis.Complex.UpperHalfPlane.Riemannian.Basic
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Isometry
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.WithMetric

/-!
# Cusped Hyperbolic Surfaces and Bordered Weil–Petersson Moduli Quotients

Develops Weil–Petersson probability measures `wpBorderedProb` and `wpCuspProb` on bordered and
cusped moduli spaces `BorderedModuliSpace g n L`, canonical moduli representatives and
conjugacy-invariant lifts, general noncompact hyperbolic quotient Riemannian manifolds
`RiemannianQuotient Γ` and `RiemannianBorderedSurface X` with conjugation isometries, and
exact covolume and convex-core carrier `borderedCoreCarrier` volume formulas.
-/

public section

noncomputable section

open Bundle Filter Function MeasureTheory Metric MulAction Set TopologicalSpace Topology
  UpperHalfPlane Matrix.ProjectiveSpecialLinearGroup
open TauCeti (Isom RiemannianIsometry WithMetric chartRiemannianMetric
  chartRiemannianMetric_inner contMDiffAt_chartAt_comp contMDiffChartRiemannianMetric
  contMDiffChartRiemannianMetric_inner exists_symm_eq_quotientMk_of_mem_atlas_quotient
  exists_trans_eq_of_mem_atlas_quotient hasMFDerivAt_chartAt_comp inner_mfderiv_of_mem_atlas
  riemannianVolume)
open scoped ContDiff ENNReal InnerProductSpace Manifold MatrixGroups Pointwise

namespace WeilPetersson

local instance instCuspedContMDiffConstSMulRealPSL2 :
    ContMDiffConstSMul 𝓘(ℝ, ℂ) ∞ PSL(2, ℝ) ℍ :=
  ContMDiffConstSMul.restrictScalars ℝ UpperHalfPlane.instContMDiffConstSMulPSL2

private abbrev 𝕀 := 𝓘(ℝ, ℂ)

/-! ### 1. Bordered and Cusped Weil–Petersson Probability and Moduli Representatives -/

/-- Weil–Petersson probability `Prob_WP^{g,n,L}(A) = (wpModuliMeasure g n L A).toReal / V_{g,n}(L)`
on `BorderedModuliSpace g n L`. -/
@[expose] def wpBorderedProb (g n : ℕ) (L : Fin n → ℝ)
    (A : Set (BorderedModuliSpace g n L)) : ℝ :=
  (wpModuliMeasure g n L A).toReal / wpVolume g n L

theorem wpBorderedProb_def (g n : ℕ) (L : Fin n → ℝ)
    (A : Set (BorderedModuliSpace g n L)) :
    wpBorderedProb g n L A = (wpModuliMeasure g n L A).toReal / wpVolume g n L := rfl

private lemma wpModuliMeasure_univ_ne_top_of_pos {g n : ℕ} {L : Fin n → ℝ}
    (hpos : 0 < wpVolume g n L) : wpModuliMeasure g n L Set.univ ≠ ⊤ := by
  intro htop
  have h0 : wpVolume g n L = 0 := by change (wpModuliMeasure g n L Set.univ).toReal = 0; simp [htop]
  exact hpos.ne' h0

theorem wpBorderedProb_nonneg (g n : ℕ) (L : Fin n → ℝ)
    (A : Set (BorderedModuliSpace g n L)) : 0 ≤ wpBorderedProb g n L A :=
  div_nonneg ENNReal.toReal_nonneg (wpVolume_nonneg g n L)

theorem wpBorderedProb_le_one (g n : ℕ) (L : Fin n → ℝ)
    (A : Set (BorderedModuliSpace g n L)) : wpBorderedProb g n L A ≤ 1 := by
  by_cases h0 : wpVolume g n L = 0
  · simp [wpBorderedProb_def, h0]
  · have hpos : 0 < wpVolume g n L := lt_of_le_of_ne (wpVolume_nonneg g n L) (Ne.symm h0)
    rw [wpBorderedProb_def, div_le_one hpos]
    exact ENNReal.toReal_mono (wpModuliMeasure_univ_ne_top_of_pos hpos)
      (measure_mono (Set.subset_univ A))

theorem wpBorderedProb_univ_eq_one {g n : ℕ} {L : Fin n → ℝ} (hpos : 0 < wpVolume g n L) :
    wpBorderedProb g n L Set.univ = 1 := by
  rw [wpBorderedProb_def]
  exact div_self hpos.ne'

theorem wpBorderedProb_mono (g n : ℕ) (L : Fin n → ℝ)
    {A B : Set (BorderedModuliSpace g n L)} (hAB : A ⊆ B) :
    wpBorderedProb g n L A ≤ wpBorderedProb g n L B := by
  by_cases h0 : wpVolume g n L = 0
  · simp [wpBorderedProb_def, h0]
  · have hpos : 0 < wpVolume g n L := lt_of_le_of_ne (wpVolume_nonneg g n L) (Ne.symm h0)
    rw [wpBorderedProb_def, wpBorderedProb_def]
    exact div_le_div_of_nonneg_right
      (ENNReal.toReal_mono (ne_top_of_le_ne_top (wpModuliMeasure_univ_ne_top_of_pos hpos)
        (measure_mono (Set.subset_univ B))) (measure_mono hAB))
      hpos.le

@[simp] theorem wpBorderedProb_empty (g n : ℕ) (L : Fin n → ℝ) :
    wpBorderedProb g n L ∅ = 0 := by
  simp [wpBorderedProb_def]

theorem wpBorderedProb_compl (g n : ℕ) (L : Fin n → ℝ)
    {A : Set (BorderedModuliSpace g n L)} (hA : MeasurableSet A) (hpos : 0 < wpVolume g n L) :
    wpBorderedProb g n L Aᶜ = 1 - wpBorderedProb g n L A := by
  have hfin := wpModuliMeasure_univ_ne_top_of_pos hpos
  have hAfin := ne_top_of_le_ne_top hfin (measure_mono (Set.subset_univ A))
  rw [wpBorderedProb_def, wpBorderedProb_def, measure_compl hA hAfin,
    ENNReal.toReal_sub_of_le (measure_mono (Set.subset_univ A)) hfin]
  change (wpVolume g n L - (wpModuliMeasure g n L A).toReal) / wpVolume g n L =
    1 - (wpModuliMeasure g n L A).toReal / wpVolume g n L
  rw [sub_div, div_self hpos.ne']

/-- Cusped Weil–Petersson probability `Prob_WP^{g,n}(A) = wpBorderedProb g n 0 A` on
`BorderedModuliSpace g n 0`. -/
@[expose] def wpCuspProb (g n : ℕ) (A : Set (BorderedModuliSpace g n 0)) : ℝ :=
  wpBorderedProb g n 0 A

theorem wpCuspProb_def (g n : ℕ) (A : Set (BorderedModuliSpace g n 0)) :
    wpCuspProb g n A = wpBorderedProb g n 0 A := rfl

theorem wpCuspProb_nonneg (g n : ℕ) (A : Set (BorderedModuliSpace g n 0)) :
    0 ≤ wpCuspProb g n A := wpBorderedProb_nonneg g n 0 A

theorem wpCuspProb_le_one (g n : ℕ) (A : Set (BorderedModuliSpace g n 0)) :
    wpCuspProb g n A ≤ 1 := wpBorderedProb_le_one g n 0 A

theorem wpCuspProb_univ_eq_one {g n : ℕ} (hpos : 0 < wpCuspVolume g n) :
    wpCuspProb g n Set.univ = 1 := wpBorderedProb_univ_eq_one (L := 0) hpos

theorem wpCuspProb_mono (g n : ℕ) {A B : Set (BorderedModuliSpace g n 0)} (hAB : A ⊆ B) :
    wpCuspProb g n A ≤ wpCuspProb g n B := wpBorderedProb_mono g n 0 hAB

@[simp] theorem wpCuspProb_empty (g n : ℕ) : wpCuspProb g n ∅ = 0 := wpBorderedProb_empty g n 0

theorem wpCuspProb_compl (g n : ℕ) {A : Set (BorderedModuliSpace g n 0)} (hA : MeasurableSet A)
    (hpos : 0 < wpCuspVolume g n) : wpCuspProb g n Aᶜ = 1 - wpCuspProb g n A :=
  wpBorderedProb_compl g n 0 hA hpos

/-- Canonical marked bordered surface representative for `X : BorderedModuliSpace g n L`. -/
@[expose] def borderedModuliRep {g n : ℕ} {L : Fin n → ℝ} (X : BorderedModuliSpace g n L) :
    MarkedBorderedSurface g n L := (Quotient.out X).out

theorem borderedModuliRep_def {g n : ℕ} {L : Fin n → ℝ} (X : BorderedModuliSpace g n L) :
    borderedModuliRep X = (Quotient.out X).out := rfl

/-- Canonical Fuchsian subgroup representative for `X : BorderedModuliSpace g n L`. -/
@[expose] def borderedModuliGroup {g n : ℕ} {L : Fin n → ℝ} (X : BorderedModuliSpace g n L) :
    Subgroup PSL(2, ℝ) := (borderedModuliRep X).group

theorem borderedModuliGroup_def {g n : ℕ} {L : Fin n → ℝ} (X : BorderedModuliSpace g n L) :
    borderedModuliGroup X = (borderedModuliRep X).group := rfl

theorem borderedModuli_discrete {g n : ℕ} {L : Fin n → ℝ} (X : BorderedModuliSpace g n L) :
    DiscreteTopology (borderedModuliGroup X) := (borderedModuliRep X).discrete

theorem borderedModuli_cancelSMul {g n : ℕ} {L : Fin n → ℝ} (X : BorderedModuliSpace g n L) :
    IsCancelSMul (borderedModuliGroup X) ℍ := (borderedModuliRep X).cancelSMul

theorem borderedModuli_euler_pos {g n : ℕ} {L : Fin n → ℝ} (X : BorderedModuliSpace g n L) :
    1 ≤ 2 * (g : ℤ) - 2 + (n : ℤ) := (borderedModuliRep X).euler_pos

/-- Canonical projection `MarkedBorderedSurface g n L → BorderedModuliSpace g n L`. -/
@[expose] def mkBorderedModuli {g n : ℕ} {L : Fin n → ℝ} (S : MarkedBorderedSurface g n L) :
    BorderedModuliSpace g n L :=
  Quotient.mk _ (Quotient.mk (borderedTeichmullerSetoid g n L) S)

theorem mkBorderedModuli_def {g n : ℕ} {L : Fin n → ℝ} (S : MarkedBorderedSurface g n L) :
    mkBorderedModuli S = Quotient.mk _ (Quotient.mk (borderedTeichmullerSetoid g n L) S) := rfl

@[simp] theorem mkBorderedModuli_borderedModuliRep {g n : ℕ} {L : Fin n → ℝ}
    (X : BorderedModuliSpace g n L) : mkBorderedModuli (borderedModuliRep X) = X := by
  have h1 : Quotient.mk (borderedTeichmullerSetoid g n L) (borderedModuliRep X) =
      Quotient.out X := Quotient.out_eq (s := borderedTeichmullerSetoid g n L) (Quotient.out X)
  rw [mkBorderedModuli_def, h1]
  exact Quotient.out_eq (s := orbitRel (BorderedMappingClassGroup g n) _) X

/-- Lift a `PSL(2, ℝ)`-conjugacy-invariant map from `MarkedBorderedSurface g n L` to
`BorderedModuliSpace g n L`. -/
@[expose] def liftBorderedModuliInvariant {g n : ℕ} {L : Fin n → ℝ} {α : Type*}
    (F : MarkedBorderedSurface g n L → α)
    (hconj : ∀ (S₁ S₂ : MarkedBorderedSurface g n L) (σ : PSL(2, ℝ)),
      S₂.group = S₁.group.map (MulAut.conj σ).toMonoidHom → F S₁ = F S₂) :
    BorderedModuliSpace g n L → α :=
  Quotient.lift (Quotient.lift F fun S₁ S₂ ⟨σ, hg, _⟩ ↦ hconj S₁ S₂ σ hg) fun T₁ T₂ ⟨q, hq⟩ ↦ by
    induction q using QuotientGroup.induction_on with | H ψ =>
    induction T₁ using Quotient.inductionOn with | h S₁ =>
    induction T₂ using Quotient.inductionOn with | h S₂ =>
    obtain ⟨σ, hg, _⟩ := Quotient.exact (s := borderedTeichmullerSetoid g n L) hq
    exact (hconj S₂ S₁ σ hg).symm

theorem liftBorderedModuliInvariant_def {g n : ℕ} {L : Fin n → ℝ} {α : Type*}
    (F : MarkedBorderedSurface g n L → α)
    (hconj : ∀ (S₁ S₂ : MarkedBorderedSurface g n L) (σ : PSL(2, ℝ)),
      S₂.group = S₁.group.map (MulAut.conj σ).toMonoidHom → F S₁ = F S₂)
    (X : BorderedModuliSpace g n L) :
    liftBorderedModuliInvariant F hconj X = F (borderedModuliRep X) := by
  conv_lhs => rw [← mkBorderedModuli_borderedModuliRep X]
  rfl

@[simp] theorem liftBorderedModuliInvariant_mk {g n : ℕ} {L : Fin n → ℝ} {α : Type*}
    (F : MarkedBorderedSurface g n L → α)
    (hconj : ∀ (S₁ S₂ : MarkedBorderedSurface g n L) (σ : PSL(2, ℝ)),
      S₂.group = S₁.group.map (MulAut.conj σ).toMonoidHom → F S₁ = F S₂)
    (S : MarkedBorderedSurface g n L) :
    liftBorderedModuliInvariant F hconj (mkBorderedModuli S) = F S := rfl

/-! ### 2. General Noncompact Hyperbolic Quotient Manifolds, Area, and Isometries -/

/-- Descended smooth Poincaré Riemannian metric on `QuotientSurface Γ` for any discrete, freely
acting subgroup `Γ ≤ PSL(2, ℝ)`. -/
@[expose] def quotientGeneralPoincareMetric (Γ : Subgroup PSL(2, ℝ)) [DiscreteTopology Γ]
    [IsCancelSMul Γ ℍ] :
    ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ
      (fun x : QuotientSurface Γ ↦ TangentSpace 𝓘(ℝ, ℂ) x) :=
  contMDiffChartRiemannianMetric 𝓘(ℝ, ℂ) ℍ _ ∞

theorem quotientGeneralPoincareMetric_def (Γ : Subgroup PSL(2, ℝ)) [DiscreteTopology Γ]
    [IsCancelSMul Γ ℍ] :
    quotientGeneralPoincareMetric Γ = contMDiffChartRiemannianMetric 𝓘(ℝ, ℂ) ℍ _ ∞ := rfl

/-- Metric-carrying smooth hyperbolic surface `Γ \ ℍ` without assuming compactness. -/
abbrev RiemannianQuotient (Γ : Subgroup PSL(2, ℝ)) [DiscreteTopology Γ]
    [IsCancelSMul Γ ℍ] : Type :=
  WithMetric (quotientGeneralPoincareMetric Γ)

/-- Canonical Riemannian surface representing `X : BorderedModuliSpace g n L`. -/
abbrev RiemannianBorderedSurface {g n : ℕ} {L : Fin n → ℝ}
    (X : BorderedModuliSpace g n L) : Type :=
  let _ := borderedModuli_discrete X; let _ := borderedModuli_cancelSMul X
  RiemannianQuotient (borderedModuliGroup X)

private lemma sigmaCompactSpace_of_surjective {α β : Type*} [TopologicalSpace α]
    [TopologicalSpace β] [SigmaCompactSpace α] {f : α → β} (hf : Continuous f)
    (hsurj : Surjective f) : SigmaCompactSpace β :=
  ⟨⟨fun n ↦ f '' compactCovering α n, fun n ↦ (isCompact_compactCovering α n).image hf, by
    rw [← Set.image_iUnion, iUnion_compactCovering, Set.image_univ, hsurj.range_eq]⟩⟩

instance instT2SpaceQuotientSurface (Γ : Subgroup PSL(2, ℝ)) [DiscreteTopology Γ] :
    T2Space (QuotientSurface Γ) := by
  let _ := instMetricSpaceQuotientSurface Γ
  exact ⟨fun {x y} hne ↦
    have hp : 0 < dist x y / 2 := half_pos (dist_pos.mpr hne)
    ⟨ball x (dist x y / 2), ball y (dist x y / 2), isOpen_ball, isOpen_ball,
      mem_ball_self hp, mem_ball_self hp, disjoint_left.mpr fun z hzx hzy ↦ by
        rw [mem_ball] at hzx hzy; linarith [dist_triangle x z y, dist_comm x z]⟩⟩

instance instLindelofSpaceQuotientSurface (Γ : Subgroup PSL(2, ℝ)) :
    LindelofSpace (QuotientSurface Γ) := Quotient.lindelofSpace

instance instSigmaCompactSpaceQuotientSurface (Γ : Subgroup PSL(2, ℝ)) :
    SigmaCompactSpace (QuotientSurface Γ) :=
  sigmaCompactSpace_of_surjective continuous_quotient_mk' Quotient.mk_surjective

instance instT2SpaceRiemannianQuotient (Γ : Subgroup PSL(2, ℝ)) [DiscreteTopology Γ]
    [IsCancelSMul Γ ℍ] : T2Space (RiemannianQuotient Γ) :=
  (WithMetric.homeomorph (quotientGeneralPoincareMetric Γ)).symm.t2Space

instance instSigmaCompactSpaceRiemannianQuotient (Γ : Subgroup PSL(2, ℝ)) [DiscreteTopology Γ]
    [IsCancelSMul Γ ℍ] : SigmaCompactSpace (RiemannianQuotient Γ) :=
  sigmaCompactSpace_of_surjective
    (WithMetric.homeomorph (quotientGeneralPoincareMetric Γ)).symm.continuous
    (WithMetric.homeomorph (quotientGeneralPoincareMetric Γ)).symm.surjective

instance instNonemptyRiemannianQuotient (Γ : Subgroup PSL(2, ℝ)) [DiscreteTopology Γ]
    [IsCancelSMul Γ ℍ] : Nonempty (RiemannianQuotient Γ) :=
  ⟨WithMetric.toWithMetric _ (QuotientSurface.mk Γ UpperHalfPlane.I)⟩

instance instConnectedSpaceRiemannianQuotient (Γ : Subgroup PSL(2, ℝ)) [DiscreteTopology Γ]
    [IsCancelSMul Γ ℍ] : ConnectedSpace (RiemannianQuotient Γ) :=
  (WithMetric.homeomorph (quotientGeneralPoincareMetric Γ)).symm.surjective.connectedSpace
    (WithMetric.homeomorph (quotientGeneralPoincareMetric Γ)).symm.continuous

instance instIsManifoldOneRiemannianQuotient (Γ : Subgroup PSL(2, ℝ)) [DiscreteTopology Γ]
    [IsCancelSMul Γ ℍ] : IsManifold 𝓘(ℝ, ℂ) 1 (RiemannianQuotient Γ) :=
  IsManifold.of_le (n := ∞) (by simp)

instance instIsManifoldTwoRiemannianQuotient (Γ : Subgroup PSL(2, ℝ)) [DiscreteTopology Γ]
    [IsCancelSMul Γ ℍ] : IsManifold 𝓘(ℝ, ℂ) 2 (RiemannianQuotient Γ) :=
  IsManifold.of_le (n := ∞) (by simp)

instance instIsContMDiffRiemannianBundleOneRiemannianQuotient (Γ : Subgroup PSL(2, ℝ))
    [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] :
    IsContMDiffRiemannianBundle 𝓘(ℝ, ℂ) 1 ℂ
      (fun x : RiemannianQuotient Γ ↦ TangentSpace 𝓘(ℝ, ℂ) x) :=
  IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)

private lemma chartAt_uhp_proj (Γ : Subgroup PSL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (x y : QuotientSurface Γ) (hy : y ∈ (chartAt ℍ x).source) :
    QuotientSurface.mk Γ (chartAt ℍ x y) = y := by
  obtain ⟨s, _, hs_eq, hs_proj⟩ :=
    exists_trans_eq_of_mem_atlas_quotient (G := Γ) (M := ℍ) (H := ℍ) (chart_mem_atlas ℍ x)
  have hs : s = chartAt ℍ x := by simpa using hs_eq
  subst hs; exact hs_proj y hy

private lemma chartAt_comp_conj_eventuallyEq (Γ : Subgroup PSL(2, ℝ)) [DiscreteTopology Γ]
    [IsCancelSMul Γ ℍ] (σ : PSL(2, ℝ)) (x : QuotientSurface Γ) :
    let _ := discreteTopology_map_conj Γ σ; let _ := isCancelSMul_map_conj Γ σ
    ∃ q : PSL(2, ℝ),
      (fun y : QuotientSurface Γ ↦ chartAt ℍ (quotientConjIsometryEquiv Γ σ x)
        (quotientConjIsometryEquiv Γ σ y)) =ᶠ[𝓝 x] fun y ↦ q • chartAt ℍ x y := by
  set Γ' := Γ.map (MulAut.conj σ).toMonoidHom
  have := discreteTopology_map_conj Γ σ; have := isCancelSMul_map_conj Γ σ
  let Φ := quotientConjIsometryEquiv Γ σ; let e' := chartAt ℍ (Φ x)
  have hx := mem_chart_source ℍ x; have hΦx := mem_chart_source ℍ (Φ x)
  have hproj : QuotientSurface.mk Γ' (e' (Φ x)) = QuotientSurface.mk Γ' (σ • chartAt ℍ x x) := by
    have h2 := congrArg Φ (chartAt_uhp_proj Γ x x hx).symm
    rw [quotientConjIsometryEquiv_mk] at h2
    exact (chartAt_uhp_proj Γ' (Φ x) (Φ x) hΦx).trans h2
  obtain ⟨γ', hγ'⟩ := Quotient.exact hproj.symm
  have hγ'_eq : γ'.1 • e' (Φ x) = σ • chartAt ℍ x x := by simpa [Subgroup.smul_def] using hγ'
  set q : PSL(2, ℝ) := (γ'⁻¹ : PSL(2, ℝ)) * σ; refine ⟨q, ?_⟩
  have hmt : q • chartAt ℍ x x ∈ e'.target := by
    rw [show q = _ from rfl, mul_smul, ← hγ'_eq, inv_smul_smul]; exact e'.map_source hΦx
  have hev : ∀ᶠ y in 𝓝 x, q • chartAt ℍ x y ∈ e'.target :=
    ((continuous_const_smul q).continuousAt.comp ((chartAt ℍ x).continuousAt hx)).eventually
      (e'.open_target.mem_nhds hmt)
  filter_upwards [(chartAt ℍ x).open_source.mem_nhds hx, hev] with y hy ht
  have hs : e'.symm (q • chartAt ℍ x y) = Φ y := by
    obtain ⟨z, hz⟩ := exists_symm_eq_quotientMk_of_mem_atlas_quotient (G := Γ') (M := ℍ) (H := ℍ)
      (chart_mem_atlas ℍ (Φ x))
    refine ((hz (q • chartAt ℍ x y) ht).2).trans ?_
    change QuotientSurface.mk Γ' (q • chartAt ℍ x y) = Φ y
    rw [show q = _ from rfl, mul_smul,
      show QuotientSurface.mk Γ' ((γ'⁻¹ : PSL(2, ℝ)) • (σ • chartAt ℍ x y)) =
          QuotientSurface.mk Γ' (σ • chartAt ℍ x y) from
        Quotient.sound ⟨γ'⁻¹, by simp [Subgroup.smul_def]⟩,
      ← quotientConjIsometryEquiv_mk Γ σ (chartAt ℍ x y), chartAt_uhp_proj Γ x y hy]
  exact (congrArg e' hs).symm.trans (e'.right_inv ht)

private lemma contMDiffAt_chartAt_symm (Δ : Subgroup PSL(2, ℝ)) [DiscreteTopology Δ]
    [IsCancelSMul Δ ℍ] (x : QuotientSurface Δ) :
    ContMDiffAt 𝕀 𝕀 ∞ (chartAt ℍ x).symm (chartAt ℍ x x) := by
  rw [contMDiffAt_iff (I := 𝕀) (I' := 𝕀)]
  refine ⟨(chartAt ℍ x).continuousAt_symm (mem_chart_target ℍ x), ?_⟩
  let z₀ : ℍ := chartAt ℍ x x; let ez := extChartAt 𝕀 z₀
  have hsrc : (chartAt ℍ x).symm z₀ = x := (chartAt ℍ x).left_inv (mem_chart_source ℍ x)
  have hloc : writtenInExtChartAt 𝕀 𝕀 z₀ (chartAt ℍ x).symm =ᶠ[𝓝 (ez z₀)] id := by
    have ho : IsOpen (ez.target ∩ ez.symm ⁻¹' (chartAt ℍ x).target) :=
      (continuousOn_extChartAt_symm (I := 𝕀) z₀).isOpen_inter_preimage
        (isOpen_extChartAt_target (I := 𝕀) _) (chartAt ℍ x).open_target
    have hmem : ez z₀ ∈ ez.target ∩ ez.symm ⁻¹' (chartAt ℍ x).target :=
      ⟨mem_extChartAt_target (I := 𝕀) z₀, by
        change ez.symm (ez z₀) ∈ (chartAt ℍ x).target
        rw [ez.left_inv (mem_extChartAt_source (I := 𝕀) z₀)]; exact mem_chart_target ℍ x⟩
    filter_upwards [ho.mem_nhds hmem] with w hw
    simp only [writtenInExtChartAt, comp_apply, id_eq, hsrc]
    change ez ((chartAt ℍ x) ((chartAt ℍ x).symm (ez.symm w))) = w
    rw [(chartAt ℍ x).right_inv hw.2, ez.right_inv hw.1]
  exact contDiffWithinAt_id.congr_of_eventuallyEq (hloc.filter_mono nhdsWithin_le_nhds)
    hloc.self_of_nhds

private def quotientConjGeneralDiffeomorph (Γ : Subgroup PSL(2, ℝ)) [DiscreteTopology Γ]
    [IsCancelSMul Γ ℍ] (σ : PSL(2, ℝ)) :
    let _ := discreteTopology_map_conj Γ σ; let _ := isCancelSMul_map_conj Γ σ
    QuotientSurface Γ ≃ₘ^∞⟮𝕀, 𝕀⟯ QuotientSurface (Γ.map (MulAut.conj σ).toMonoidHom) := by
  set Γ' := Γ.map (MulAut.conj σ).toMonoidHom
  have := discreteTopology_map_conj Γ σ; have := isCancelSMul_map_conj Γ σ
  let Ψ := quotientConjIsometryEquiv Γ σ
  have hΨ : ContMDiff 𝕀 𝕀 ∞ Ψ := fun x ↦ by
    obtain ⟨q, hq⟩ := chartAt_comp_conj_eventuallyEq Γ σ x
    refine ((contMDiffAt_chartAt_symm Γ' (Ψ x)).comp x
      (((contMDiff_const_smul (I := 𝕀) (n := ∞) q).contMDiffAt.comp x
        (contMDiffAt_chartAt_comp x)).congr_of_eventuallyEq hq)).congr_of_eventuallyEq ?_
    filter_upwards [(Ψ.continuous.tendsto x).eventually
      ((chartAt ℍ (Ψ x)).open_source.mem_nhds (mem_chart_source ℍ (Ψ x)))] with y hy
    exact ((chartAt ℍ (Ψ x)).left_inv hy).symm
  have hΨi : ContMDiff 𝕀 𝕀 ∞ Ψ.symm := fun y ↦ by
    let x := Ψ.symm y; obtain ⟨q, hq⟩ := chartAt_comp_conj_eventuallyEq Γ σ x
    have hyx : Ψ x = y := Ψ.apply_symm_apply y
    have hpt : q⁻¹ • chartAt ℍ y y = chartAt ℍ x x := by
      have h0 := hq.self_of_nhds; dsimp only at h0; rw [hyx] at h0; rw [h0, inv_smul_smul]
    refine ((contMDiffAt_chartAt_symm Γ x).comp_of_eq
      ((contMDiff_const_smul (I := 𝕀) (n := ∞) q⁻¹).contMDiffAt.comp y
        (contMDiffAt_chartAt_comp y)) hpt).congr_of_eventuallyEq ?_
    filter_upwards [(Ψ.symm.continuous.tendsto y).eventually hq,
      (Ψ.symm.continuous.tendsto y).eventually
        ((chartAt ℍ x).open_source.mem_nhds (mem_chart_source ℍ x))] with y' hy' hs
    dsimp only at hy'; rw [hyx, Ψ.apply_symm_apply] at hy'
    change Ψ.symm y' = (chartAt ℍ x).symm (q⁻¹ • chartAt ℍ y y')
    rw [hy', inv_smul_smul, (chartAt ℍ x).left_inv hs]
  exact ⟨Ψ.toEquiv, hΨ, hΨi⟩

private lemma quotientConjGeneralDiffeomorph_inner (Γ : Subgroup PSL(2, ℝ)) [DiscreteTopology Γ]
    [IsCancelSMul Γ ℍ] (σ : PSL(2, ℝ)) (x : QuotientSurface Γ) (v w : TangentSpace 𝕀 x)
    [DiscreteTopology (Γ.map (MulAut.conj σ).toMonoidHom)]
    [IsCancelSMul (Γ.map (MulAut.conj σ).toMonoidHom) ℍ]
    (dB : QuotientSurface Γ ≃ₘ^∞⟮𝕀, 𝕀⟯ QuotientSurface (Γ.map (MulAut.conj σ).toMonoidHom))
    (hdB : ⇑dB = ⇑(quotientConjIsometryEquiv Γ σ)) :
    (chartRiemannianMetric 𝕀 ℍ
      (QuotientSurface (Γ.map (MulAut.conj σ).toMonoidHom))).inner (dB x)
        (mfderiv 𝕀 𝕀 dB x v) (mfderiv 𝕀 𝕀 dB x w) =
      (chartRiemannianMetric 𝕀 ℍ (QuotientSurface Γ)).inner x v w := by
  set Γ' := Γ.map (MulAut.conj σ).toMonoidHom
  obtain ⟨q, hq⟩ := chartAt_comp_conj_eventuallyEq Γ σ x
  have hq' : (fun z ↦ chartAt ℍ (dB x) (dB z)) =ᶠ[𝓝 x] fun z ↦ q • chartAt ℍ x z := by
    simpa only [hdB] using hq
  have hd_y := hasMFDerivAt_chartAt_comp (I := 𝕀) (X := ℍ) (N := QuotientSurface Γ') (dB x)
  have hd_x := hasMFDerivAt_chartAt_comp (I := 𝕀) (X := ℍ) (N := QuotientSurface Γ) x
  have hd_dB := (dB.mdifferentiable (by simp) x).hasMFDerivAt
  have hd_q : HasMFDerivAt 𝕀 𝕀 (q • ·) (chartAt ℍ x x) _ :=
    ((pslRiemannianIsometry q).mdifferentiableAt (chartAt ℍ x x)).hasMFDerivAt
  have hmf := hasMFDerivAt_unique ((hd_y.comp x hd_dB).congr_of_eventuallyEq hq'.symm)
    (hd_q.comp x hd_x)
  have hm (u : TangentSpace 𝕀 x) :
      tangentSpaceCast 𝕀 (chartAt ℍ (dB x) (dB x)) (q • chartAt ℍ x x) (mfderiv 𝕀 𝕀 dB x u) =
        mfderiv 𝕀 𝕀 (pslRiemannianIsometry q) (chartAt ℍ x x) u := by
    have h1 := congrArg (· u) hmf; simp only [ContinuousLinearMap.comp_apply] at h1; exact h1
  have hpt : chartAt ℍ (dB x) (dB x) = q • chartAt ℍ x x := hq'.self_of_nhds
  rw [chartRiemannianMetric_inner, chartRiemannianMetric_inner, hd_y.mfderiv, hd_x.mfderiv]
  have h1 (a b : TangentSpace 𝕀 (dB x)) :
      @inner ℝ (TangentSpace 𝕀 (chartAt ℍ (dB x) (dB x))) _ a b =
        @inner ℝ (TangentSpace 𝕀 (q • chartAt ℍ x x)) _
          (tangentSpaceCast 𝕀 (chartAt ℍ (dB x) (dB x)) (q • chartAt ℍ x x) a)
          (tangentSpaceCast 𝕀 (chartAt ℍ (dB x) (dB x)) (q • chartAt ℍ x x) b) := by
    rw [hpt]; rfl
  refine (h1 (mfderiv 𝕀 𝕀 dB x v) (mfderiv 𝕀 𝕀 dB x w)).trans ?_
  rw [hm v, hm w]; exact (pslRiemannianIsometry q).inner_mfderiv (chartAt ℍ x x) v w

private lemma withMetric_conj_general_inner_eq {M N : Type*} [TopologicalSpace M]
    [ChartedSpace ℂ M] [IsManifold 𝕀 ∞ M] [TopologicalSpace N] [ChartedSpace ℂ N]
    [IsManifold 𝕀 ∞ N] (g₁ : ContMDiffRiemannianMetric 𝕀 ∞ ℂ (fun x : M ↦ TangentSpace 𝕀 x))
    (g₂ : ContMDiffRiemannianMetric 𝕀 ∞ ℂ (fun y : N ↦ TangentSpace 𝕀 y))
    (dB : M ≃ₘ^∞⟮𝕀, 𝕀⟯ N)
    (hinner : ∀ x v w, g₂.inner (dB x) (mfderiv 𝕀 𝕀 dB x v) (mfderiv 𝕀 𝕀 dB x w) = g₁.inner x v w)
    (dF : WithMetric g₁ ≃ₘ^∞⟮𝕀, 𝕀⟯ WithMetric g₂)
    (hdF : ⇑dF = WithMetric.toWithMetric g₂ ∘ ⇑dB ∘ WithMetric.ofWithMetric)
    (p : WithMetric g₁) (v w : TangentSpace 𝕀 p) :
    inner ℝ (mfderiv 𝕀 𝕀 dF p v) (mfderiv 𝕀 𝕀 dF p w) = inner ℝ v w := by
  let x : M := p.ofWithMetric
  have hd_comp : HasMFDerivAt 𝕀 𝕀 (⇑dF) p _ := hdF ▸ (WithMetric.hasMFDerivAt_toWithMetric _).comp p
    ((dB.mdifferentiable (by simp) x).hasMFDerivAt.comp p (WithMetric.hasMFDerivAt_ofWithMetric p))
  have hdf (u : TangentSpace 𝕀 p) : mfderiv 𝕀 𝕀 dF p u = mfderiv 𝕀 𝕀 dB x u :=
    (congrArg (· u) hd_comp.mfderiv).trans rfl
  have hpt : (dF p).ofWithMetric = dB x := by rw [congrFun hdF p]; rfl
  rw [WithMetric.inner_def, WithMetric.inner_def, WithMetric.mfderiv_ofWithMetric_apply,
    WithMetric.mfderiv_ofWithMetric_apply, WithMetric.mfderiv_ofWithMetric_apply,
    WithMetric.mfderiv_ofWithMetric_apply, hdf v, hdf w, hpt]
  exact hinner x v w

/-- Conjugation by `σ : PSL(2, ℝ)` descends to a smooth `RiemannianIsometry` between general
(possibly noncompact) `RiemannianQuotient` hyperbolic surfaces. -/
def riemannianQuotientGeneralConjIsometry (Γ : Subgroup PSL(2, ℝ)) [DiscreteTopology Γ]
    [IsCancelSMul Γ ℍ] (σ : PSL(2, ℝ)) :
    let _ := discreteTopology_map_conj Γ σ; let _ := isCancelSMul_map_conj Γ σ
    RiemannianIsometry 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (RiemannianQuotient Γ)
      (RiemannianQuotient (Γ.map (MulAut.conj σ).toMonoidHom)) :=
  let _ := discreteTopology_map_conj Γ σ; let _ := isCancelSMul_map_conj Γ σ
  let dB := quotientConjGeneralDiffeomorph Γ σ
  let dF : RiemannianQuotient Γ ≃ₘ^∞⟮𝕀, 𝕀⟯
      RiemannianQuotient (Γ.map (MulAut.conj σ).toMonoidHom) :=
    ((WithMetric.diffeomorph (quotientGeneralPoincareMetric Γ) ∞).trans dB).trans
      (WithMetric.diffeomorph (quotientGeneralPoincareMetric (Γ.map (MulAut.conj σ).toMonoidHom))
        ∞).symm
  ⟨dF, fun p v w ↦ withMetric_conj_general_inner_eq (quotientGeneralPoincareMetric Γ)
    (quotientGeneralPoincareMetric (Γ.map (MulAut.conj σ).toMonoidHom)) dB
    (fun x v' w' ↦ by
      dsimp only [quotientGeneralPoincareMetric]
      rw [contMDiffChartRiemannianMetric_inner, contMDiffChartRiemannianMetric_inner]
      exact quotientConjGeneralDiffeomorph_inner Γ σ x v' w' dB rfl)
    dF (by funext z; simp only [dF, Diffeomorph.coe_trans, comp_apply, WithMetric.coe_diffeomorph,
      WithMetric.coe_diffeomorph_symm]) p v w⟩

theorem riemannianQuotientGeneralConjIsometry_apply (Γ : Subgroup PSL(2, ℝ)) [DiscreteTopology Γ]
    [IsCancelSMul Γ ℍ] (σ : PSL(2, ℝ)) (p : RiemannianQuotient Γ) :
    let _ := discreteTopology_map_conj Γ σ; let _ := isCancelSMul_map_conj Γ σ
    riemannianQuotientGeneralConjIsometry Γ σ p =
      WithMetric.toWithMetric _ (quotientConjIsometryEquiv Γ σ p.ofWithMetric) := by
  have := discreteTopology_map_conj Γ σ; have := isCancelSMul_map_conj Γ σ
  dsimp only [riemannianQuotientGeneralConjIsometry]
  change (((WithMetric.diffeomorph (quotientGeneralPoincareMetric Γ) ∞).trans
    (quotientConjGeneralDiffeomorph Γ σ)).trans
    (WithMetric.diffeomorph
      (quotientGeneralPoincareMetric (Γ.map (MulAut.conj σ).toMonoidHom)) ∞).symm) p = _
  simp only [Diffeomorph.coe_trans, comp_apply, WithMetric.coe_diffeomorph,
    WithMetric.coe_diffeomorph_symm]; rfl

theorem measurePreserving_riemannianQuotientGeneralConjIsometry (Γ : Subgroup PSL(2, ℝ))
    [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] (σ : PSL(2, ℝ)) :
    let _ := discreteTopology_map_conj Γ σ; let _ := isCancelSMul_map_conj Γ σ
    MeasurePreserving (riemannianQuotientGeneralConjIsometry Γ σ)
      (riemannianVolume 𝓘(ℝ, ℂ) (RiemannianQuotient Γ))
      (riemannianVolume 𝓘(ℝ, ℂ) (RiemannianQuotient (Γ.map (MulAut.conj σ).toMonoidHom))) :=
  let _ := discreteTopology_map_conj Γ σ; let _ := isCancelSMul_map_conj Γ σ
  RiemannianIsometry.measurePreserving_riemannianVolume
    (riemannianQuotientGeneralConjIsometry Γ σ)

theorem riemannianVolume_riemannianQuotient_conj_univ (Γ : Subgroup PSL(2, ℝ))
    [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] (σ : PSL(2, ℝ)) :
    let _ := discreteTopology_map_conj Γ σ; let _ := isCancelSMul_map_conj Γ σ
    riemannianVolume 𝓘(ℝ, ℂ) (RiemannianQuotient (Γ.map (MulAut.conj σ).toMonoidHom)) Set.univ =
      riemannianVolume 𝓘(ℝ, ℂ) (RiemannianQuotient Γ) Set.univ := by
  have := discreteTopology_map_conj Γ σ; have := isCancelSMul_map_conj Γ σ
  exact ((measurePreserving_riemannianQuotientGeneralConjIsometry Γ σ).measure_preimage
    MeasurableSet.univ.nullMeasurableSet).symm

/-- Exact Riemannian volume of a measurable subset `B` of `RiemannianQuotient Γ` in terms of any
fundamental domain `F` of `Γ` in `ℍ`. -/
theorem riemannianVolume_riemannianQuotient_apply (Γ : Subgroup PSL(2, ℝ)) [DiscreteTopology Γ]
    [IsCancelSMul Γ ℍ] {F : Set ℍ} (hF : IsFundamentalDomain Γ F)
    {B : Set (RiemannianQuotient Γ)} (hB : MeasurableSet B) :
    riemannianVolume 𝓘(ℝ, ℂ) (RiemannianQuotient Γ) B =
      volume (F ∩ (WithMetric.toWithMetric (quotientGeneralPoincareMetric Γ) ∘
        QuotientSurface.mk Γ) ⁻¹' B) := by
  let g := quotientGeneralPoincareMetric Γ
  let _ : MeasurableSpace (QuotientSurface Γ) := borel _
  let _ : BorelSpace (QuotientSurface Γ) := ⟨rfl⟩
  let _ : RiemannianBundle (fun x : QuotientSurface Γ ↦ TangentSpace 𝕀 x) := ⟨g.toRiemannianMetric⟩
  let _ : IsContinuousRiemannianBundle ℂ (fun x : QuotientSurface Γ ↦ TangentSpace 𝕀 x) :=
    Bundle.instIsContinuousRiemannianBundle g.toContinuousRiemannianMetric
  let S : Set (QuotientSurface Γ) := (WithMetric.homeomorph g) '' B
  have hS : MeasurableSet S :=
    (WithMetric.homeomorph g).measurableEmbedding.measurableSet_image.mpr hB
  have hpreB : (WithMetric.toWithMetric g ∘ QuotientSurface.mk Γ) ⁻¹' B =
      QuotientSurface.mk Γ ⁻¹' S := by
    ext z; simp only [S, comp_apply, mem_preimage, mem_image, ← WithMetric.coe_homeomorph_symm]
    exact ⟨fun h ↦ ⟨(WithMetric.homeomorph g).symm (QuotientSurface.mk Γ z), h,
        (WithMetric.homeomorph g).apply_symm_apply _⟩,
      fun ⟨x, hx, hxq⟩ ↦ by rwa [(WithMetric.homeomorph g).symm_apply_eq.mpr hxq.symm]⟩
  have hvolS :
      riemannianVolume 𝕀 (RiemannianQuotient Γ) B = riemannianVolume 𝕀 (QuotientSurface Γ) S := by
    rw [← (WithMetric.measurePreserving_ofWithMetric g).measure_preimage hS.nullMeasurableSet]
    congr 1
    simpa [S, WithMetric.coe_homeomorph] using
      ((WithMetric.homeomorph g).injective.preimage_image B).symm
  rw [hvolS, hpreB]
  have hchart (α : QuotientSurface Γ) {s : Set (QuotientSurface Γ)}
      (hs : MeasurableSet s) (hsα : s ⊆ (chartAt ℍ α).source) :
      riemannianVolume 𝕀 (QuotientSurface Γ) s = volume (F ∩ QuotientSurface.mk Γ ⁻¹' s) := by
    let e := chartAt ℍ α; let t : Set ℍ := e '' s
    have ht_eq : t = Subtype.val '' ((fun y : e.target ↦ e.symm y.1) ⁻¹' s) := by
      ext z
      simp only [t, mem_image, mem_preimage, Subtype.exists, exists_and_right, exists_eq_right]
      exact ⟨by rintro ⟨x, hx, rfl⟩; exact ⟨e.map_source (hsα hx), by
          simpa [e.left_inv (hsα hx)] using hx⟩,
        fun ⟨hzt, hxs⟩ ↦ ⟨e.symm z, hxs, e.right_inv hzt⟩⟩
    have ht : MeasurableSet t := ht_eq ▸
      e.open_target.isOpenEmbedding_subtypeVal.measurableEmbedding.measurableSet_image.mpr
        (hs.preimage (continuousOn_iff_continuous_domRestrict.mp e.continuousOn_symm).measurable)
    have hvol_t : riemannianVolume 𝕀 (QuotientSurface Γ) s = volume t := by
      have hs_comp : s ⊆ (chartAt ℂ α).source := fun x hx ↦
        show x ∈ (chartAt ℍ α).source ∩
          (chartAt ℍ α) ⁻¹' (chartAt ℂ (chartAt ℍ α α)).source from ⟨hsα hx, mem_univ _⟩
      rw [TauCeti.riemannianVolume_apply_of_subset hs_comp,
        ← UpperHalfPlane.riemannianVolume_eq_volume,
        TauCeti.riemannianVolume_apply_of_subset (α := e α) fun _ _ ↦ mem_univ _]
      symm
      refine TauCeti.chartRiemannianVolume_image_of_inner_mfderiv hs (e.injOn.mono hsα)
        hs_comp (fun _ _ ↦ mem_univ _) fun x hx v w ↦ ?_
      rw [inner_mfderiv_of_mem_atlas (chart_mem_atlas ℍ α) (hsα hx),
        ← contMDiffChartRiemannianMetric_inner (I := 𝕀) (X := ℍ) (M := QuotientSurface Γ) (n := ∞)]
      rfl
    have hinj_mk : InjOn (QuotientSurface.mk Γ) t := by
      rintro _ ⟨x₁, hx₁, rfl⟩ _ ⟨x₂, hx₂, rfl⟩ heq
      rw [chartAt_uhp_proj Γ α x₁ (hsα hx₁), chartAt_uhp_proj Γ α x₂ (hsα hx₂)] at heq; rw [heq]
    have hdisj : Pairwise fun γ₁ γ₂ : Γ ↦ Disjoint (F ∩ γ₁.1 • t) (F ∩ γ₂.1 • t) := by
      intro γ₁ γ₂ hne; rw [disjoint_left]; rintro w ⟨_, h₁⟩ ⟨_, h₂⟩
      rw [mem_smul_set_iff_inv_smul_mem] at h₁ h₂
      have heq : γ₁⁻¹.1 • w = γ₂⁻¹.1 • w := hinj_mk h₁ h₂ <|
        (Quotient.sound (s := orbitRel Γ ℍ) ⟨γ₁⁻¹, rfl⟩).trans
          (Quotient.sound (s := orbitRel Γ ℍ) ⟨γ₂⁻¹, rfl⟩).symm
      have hfix : (γ₂ * γ₁⁻¹ : Γ) ∈ stabilizer Γ w := by
        rw [mem_stabilizer_iff, Subgroup.smul_def, Subgroup.coe_mul, mul_smul, heq,
          Subgroup.coe_inv, smul_inv_smul]
      rw [isCancelSMul_iff_stabilizer_eq_bot.mp inferInstance _, Subgroup.mem_bot] at hfix
      exact hne (eq_of_mul_inv_eq_one hfix).symm
    have hU : F ∩ QuotientSurface.mk Γ ⁻¹' s = ⋃ γ : Γ, F ∩ γ.1 • t := by
      ext w; simp only [mem_inter_iff, mem_preimage, mem_iUnion]
      refine ⟨fun ⟨hwF, hws⟩ ↦ ?_, fun ⟨γ, hwF, z, ⟨x, hxs, hzx⟩, hzw⟩ ↦ ⟨hwF, ?_⟩⟩
      · obtain ⟨γ, hγ⟩ := Quotient.exact (chartAt_uhp_proj Γ α _ (hsα hws))
        change γ.1 • w = e (QuotientSurface.mk Γ w) at hγ
        refine ⟨γ⁻¹, hwF, mem_smul_set.mpr ⟨e (QuotientSurface.mk Γ w), ⟨_, hws, rfl⟩, ?_⟩⟩
        change (γ⁻¹ : PSL(2, ℝ)) • e (QuotientSurface.mk Γ w) = w; rw [← hγ, inv_smul_smul]
      · rw [← hzw, ← hzx]
        change QuotientSurface.mk Γ (γ.1 • e x) ∈ s
        rw [show QuotientSurface.mk Γ (γ.1 • e x) = QuotientSurface.mk Γ (e x) from
          Quotient.sound (s := orbitRel Γ ℍ) ⟨γ, rfl⟩, chartAt_uhp_proj Γ α x (hsα hxs)]
        exact hxs
    rw [hvol_t, hU, measure_iUnion₀ (fun i j hij ↦ (hdisj hij).aedisjoint) fun γ ↦
        hF.nullMeasurableSet.inter
          ((Homeomorph.smul γ.1).measurableEmbedding.measurableSet_image.mpr ht).nullMeasurableSet,
      hF.measure_eq_tsum t]
    exact tsum_congr fun γ ↦ by rw [inter_comm]; rfl
  obtain ⟨u, hu_cnt, hu_cov⟩ := LindelofSpace.elim_nhds_subcover
    (fun x : QuotientSurface Γ ↦ (chartAt ℍ x).source) fun x ↦ chart_source_mem_nhds ℍ x
  rcases Set.eq_empty_or_nonempty u with rfl | hu_ne
  · simp only [mem_empty_iff_false, iUnion_of_empty, iUnion_empty] at hu_cov
    exact False.elim (by simpa [← hu_cov] using mem_univ (QuotientSurface.mk Γ UpperHalfPlane.I))
  obtain ⟨α, hα_range⟩ := hu_cnt.exists_eq_range hu_ne
  let U : ℕ → Set (QuotientSurface Γ) := fun n ↦ (chartAt ℍ (α n)).source
  let D : ℕ → Set (QuotientSurface Γ) := fun n ↦ disjointed U n
  have hD_cov : ⋃ n, D n = Set.univ := by
    rw [iUnion_disjointed, ← hu_cov]; ext x; simp only [mem_iUnion, exists_prop]
    exact ⟨fun ⟨n, hn⟩ ↦ ⟨α n, hα_range ▸ mem_range_self n, hn⟩,
      fun ⟨a, ha, hxa⟩ ↦ by obtain ⟨n, rfl⟩ := hα_range ▸ ha; exact ⟨n, hxa⟩⟩
  have hS_iUnion : S = ⋃ n, S ∩ D n := by rw [← inter_iUnion, hD_cov, inter_univ]
  have hdisj_S : Pairwise (Disjoint on fun n ↦ S ∩ D n) := fun i j hij ↦
    (disjoint_disjointed (f := U) hij).mono inter_subset_right inter_subset_right
  have hmeas_S (n : ℕ) : MeasurableSet (S ∩ D n) := hS.inter
    (MeasurableSet.disjointed (fun k ↦ (chartAt ℍ (α k)).open_source.measurableSet) n)
  have hmk_meas : Measurable (QuotientSurface.mk Γ) :=
    measurable_generateFrom fun s hs ↦ (hs.preimage continuous_quotient_mk').measurableSet
  have hS_meas_sum : riemannianVolume 𝕀 (QuotientSurface Γ) S =
      ∑' n, riemannianVolume 𝕀 (QuotientSurface Γ) (S ∩ D n) := by
    conv_lhs => rw [hS_iUnion]
    exact measure_iUnion hdisj_S hmeas_S
  have hpre_meas_sum : volume (F ∩ QuotientSurface.mk Γ ⁻¹' S) =
      ∑' n, volume (F ∩ QuotientSurface.mk Γ ⁻¹' (S ∩ D n)) := by
    conv_lhs => rw [hS_iUnion, preimage_iUnion, inter_iUnion]
    exact measure_iUnion₀
      (fun i j hij ↦ (((hdisj_S hij).preimage _).mono inter_subset_right
        inter_subset_right).aedisjoint)
      fun n ↦ hF.nullMeasurableSet.inter ((hmeas_S n).preimage hmk_meas).nullMeasurableSet
  rw [hS_meas_sum, hpre_meas_sum]
  exact tsum_congr fun n ↦
    hchart (α n) (hmeas_S n) (inter_subset_right.trans (disjointed_subset U n))

theorem riemannianVolume_riemannianQuotient_univ (Γ : Subgroup PSL(2, ℝ)) [DiscreteTopology Γ]
    [IsCancelSMul Γ ℍ] :
    riemannianVolume 𝓘(ℝ, ℂ) (RiemannianQuotient Γ) Set.univ = covolume Γ ℍ := by
  obtain ⟨F, -, -, hF⟩ := Subgroup.exists_isFundamentalDomain Γ
  rw [riemannianVolume_riemannianQuotient_apply Γ hF MeasurableSet.univ,
    Set.preimage_univ, Set.inter_univ, hF.covolume_eq_volume]

/-- Convex core subset inside `RiemannianQuotient S.group` for `S : MarkedBorderedSurface g n L`. -/
@[expose] def borderedCoreCarrier {g n : ℕ} {L : Fin n → ℝ} (S : MarkedBorderedSurface g n L) :
    let _ := S.discrete; let _ := S.cancelSMul
    Set (RiemannianQuotient S.group) :=
  let _ := S.discrete; let _ := S.cancelSMul
  WithMetric.toWithMetric _ '' (QuotientSurface.mk S.group '' S.core)

theorem borderedCoreCarrier_def {g n : ℕ} {L : Fin n → ℝ} (S : MarkedBorderedSurface g n L) :
    let _ := S.discrete; let _ := S.cancelSMul
    borderedCoreCarrier S =
      WithMetric.toWithMetric _ '' (QuotientSurface.mk S.group '' S.core) := rfl

theorem riemannianVolume_borderedCoreCarrier_eq {g n : ℕ} {L : Fin n → ℝ}
    (S : MarkedBorderedSurface g n L) :
    let _ := S.discrete; let _ := S.cancelSMul
    riemannianVolume 𝓘(ℝ, ℂ) (RiemannianQuotient S.group) (borderedCoreCarrier S) =
      ENNReal.ofReal (borderedArea g n) := by
  dsimp only; have := S.discrete; have := S.cancelSMul
  have hpre_mk :
      QuotientSurface.mk S.group ⁻¹' (QuotientSurface.mk S.group '' S.core) = S.core := by
    ext z; refine ⟨?_, fun hz ↦ ⟨z, hz, rfl⟩⟩; rintro ⟨w, hw, heq⟩
    obtain ⟨γ, hγ⟩ := Quotient.exact heq
    rw [show z = (γ⁻¹ : S.group).1 • w from eq_inv_smul_iff.mpr hγ, ← S.core_invariant γ⁻¹]
    exact smul_mem_smul_set hw
  have hclosed : IsClosed (QuotientSurface.mk S.group '' S.core) := by
    change IsClosed (Quotient.mk (orbitRel S.group ℍ) '' S.core)
    rw [← isOpen_compl_iff, ← isQuotientMap_quotient_mk'.isOpen_preimage, preimage_compl]
    change IsOpen (QuotientSurface.mk S.group ⁻¹' (QuotientSurface.mk S.group '' S.core))ᶜ
    rw [hpre_mk, isOpen_compl_iff]; exact S.core_closed
  have hB : MeasurableSet (borderedCoreCarrier S) := by
    rw [borderedCoreCarrier_def, ← WithMetric.coe_homeomorph_symm]
    exact ((WithMetric.homeomorph (quotientGeneralPoincareMetric S.group)).symm.isClosed_image.mpr
      hclosed).measurableSet
  obtain ⟨F, hF, hcov⟩ := S.core_covolume_eq
  rw [riemannianVolume_riemannianQuotient_apply S.group hF hB]
  have hpre : (WithMetric.toWithMetric (quotientGeneralPoincareMetric S.group) ∘
      QuotientSurface.mk S.group) ⁻¹' borderedCoreCarrier S = S.core := by
    ext z; simp only [borderedCoreCarrier_def, comp_apply, mem_preimage, mem_image,
      ← WithMetric.coe_homeomorph_symm]
    refine ⟨fun ⟨q, hq, hqeq⟩ ↦ ?_, fun hz ↦ ⟨QuotientSurface.mk S.group z, ⟨z, hz, rfl⟩, rfl⟩⟩
    rw [(WithMetric.homeomorph _).symm.injective hqeq] at hq; rwa [← hpre_mk]
  rwa [hpre]

end WeilPetersson

end
