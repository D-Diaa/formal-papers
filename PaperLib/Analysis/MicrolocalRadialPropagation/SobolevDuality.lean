module

public import PaperLib.Analysis.MicrolocalRadialPropagation.WeightedSobolev

import Mathlib.Analysis.InnerProductSpace.Projection.Basic

/-!
# Weighted $\mathrm{b}$-Sobolev Transition Operators, Reconstruction, and Adjoint Duality

Establishes chart-to-chart transition boundedness, global reconstruction, and exact
Hilbert-adjoint intertwining on Melrose's weighted $\mathrm{b}$-Sobolev spaces
`ConstBSobolevSpace`:

1. **Global collar weights and chart transitions**: smooth global collar cutoff `collarWeight`,
   combined smooth reconstruction `bChartReconSmooth`, and bounded transition operators
   `exists_bChartLoc_recon_CLM` across all four interior/collar pairs (using `compLocalDiffeoCLM`
   and `compCylDiffeoCLM`).
2. **Global reconstruction**: `bReconAmbientCLM` and `bReconCLM` mapping `BAmbient atlas r`
   continuously into `ConstBSobolevSpace hρ atlas r ℓ`.
3. **Sesquilinear duality and Hilbert-adjoint intertwining**: `bPairing`, `bDualIntertwiner`
   ($H_{\mathrm{b}}^{-r, -\ell}(X) \simeq_L H_{\mathrm{b}}^{r, \ell}(X)$), and
   `adjoint_eq_bDualIntertwiner_comp`.
-/

@[expose] public section

open scoped ContDiff InnerProductSpace Manifold Topology SchwartzMap BesselPotentialSpace
open Bundle MeasureTheory Set Filter

noncomputable section

open PaperLib.Microlocal

namespace Microlocal
open PaperLib.Analysis.MicrolocalRadialPropagation

universe u

/-! ### Section 4: Transition Operators, Reconstruction, and Hilbert-Adjoint Duality -/

private lemma exists_smooth_cutoff_pullback {d : ℕ} (r : ℝ)
    {U V : Set (TauCeti.CoordinateSpace d)} (hU : IsOpen U) (hV : IsOpen V)
    {Φ Ψ : TauCeti.CoordinateSpace d → TauCeti.CoordinateSpace d}
    (hΦ : ContDiffOn ℝ ∞ Φ U) (hΨ : ContDiffOn ℝ ∞ Ψ V)
    (hΦ_maps : MapsTo Φ U V) (hΨ_maps : MapsTo Ψ V U)
    (hΨΦ : LeftInvOn Ψ Φ U) (hΦΨ : LeftInvOn Φ Ψ V)
    {K : Set (TauCeti.CoordinateSpace d)} (hK_comp : IsCompact K) (hK_U : K ⊆ U)
    {ηFun : TauCeti.CoordinateSpace d → ℂ} (hη_zero : ∀ z ∉ K, ηFun z = 0)
    (hon : ContDiffOn ℝ ∞ ηFun U) :
    ∃ T : H^{r}(TauCeti.CoordinateSpace d, ℂ) →L[ℂ] H^{r}(TauCeti.CoordinateSpace d, ℂ),
      ∀ (w F : 𝓢(TauCeti.CoordinateSpace d, ℂ)),
        (∀ z, U.indicator (fun y ↦ ηFun y * w (Φ y)) z = F z) →
        T (SchwartzMap.toBesselPotentialSpaceCLM r 2 w) =
          SchwartzMap.toBesselPotentialSpaceCLM r 2 F := by
  have hη_cs : HasCompactSupport ηFun := HasCompactSupport.intro hK_comp hη_zero
  have hη_U : tsupport ηFun ⊆ U :=
    (closure_minimal (fun _ hz ↦ by by_contra hm; exact hz (hη_zero _ hm)) hK_comp.isClosed).trans
      hK_U
  have hη_cd : ContDiff ℝ ∞ ηFun := by
    refine contDiff_iff_contDiffAt.mpr fun z ↦ ?_
    by_cases hz : z ∈ U
    · exact hon.contDiffAt (hU.mem_nhds hz)
    · exact (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
        (Filter.eventually_of_mem (hK_comp.isClosed.isOpen_compl.mem_nhds fun hm ↦ hz (hK_U hm))
          fun _ hw ↦ hη_zero _ hw)
  let η : 𝓢(TauCeti.CoordinateSpace d, ℂ) := hη_cs.toSchwartzMap hη_cd
  have hη_coe : (η : TauCeti.CoordinateSpace d → ℂ) = ηFun :=
    funext (HasCompactSupport.toSchwartzMap_toFun hη_cs hη_cd)
  have hη_cs' : HasCompactSupport (η : TauCeti.CoordinateSpace d → ℂ) := hη_coe ▸ hη_cs
  have hη_U' : tsupport (η : TauCeti.CoordinateSpace d → ℂ) ⊆ U := hη_coe ▸ hη_U
  refine ⟨compLocalDiffeoCLM r hU hΦ η hη_cs' hη_U', fun w F hF ↦ ?_⟩
  rw [compLocalDiffeoCLM_toBessel r hU hV hΦ hΨ hΦ_maps hΨ_maps hΨΦ hΦΨ η hη_cs' hη_U' w]
  congr 1
  ext z
  rw [pullbackSchwartz_apply, hη_coe]
  exact hF z

section TransitionAndDuality

variable {n : ℕ} {X : Type u} [TopologicalSpace X]
  [ChartedSpace (EuclideanHalfSpace (n + 1)) X] [IsManifold (𝓡∂ (n + 1)) ∞ X]
  [IsManifold (𝓡 n) ∞ ↥((𝓡∂ (n + 1)).boundary X)]
  {ρ : C^∞⟮𝓡∂ (n + 1), X; ℝ⟯}

/-- Smooth global collar cutoff $\chi_0(\rho(x)) \psi_i(\pi_{\partial}(x))$ on $X$, vanishing
outside `c.collarOpens`. -/
def collarWeight {c : RhoCollar ρ} (atlas : BChartAtlas c) (i : Fin atlas.bdryCov.count) :
    C^∞⟮𝓡∂ (n + 1), X; ℝ⟯ :=
  let _ : DecidablePred (· ∈ (c.collarOpens : Set X)) := Classical.decPred _
  ⟨fun x ↦ if hx : x ∈ (c.collarOpens : Set X) then
      radCut0 c x * atlas.bdryCov.cutoff i (collarBdryProj c ⟨x, hx⟩)
    else 0, by
    intro x
    by_cases hx : x ∈ (c.collarOpens : Set X)
    · let fCol : c.collarOpens → ℝ := fun y ↦
        radCut0 c y.1 * atlas.bdryCov.cutoff i (collarBdryProj c y)
      have hf : ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ) ∞ fCol :=
        ((radCut0 c).contMDiff.comp contMDiff_subtype_val).mul
          ((atlas.bdryCov.cutoff i).contMDiff.comp (contMDiff_collarBdryProj c))
      rw [← contMDiffAt_subtype_iff (U := c.collarOpens) (x := ⟨x, hx⟩)]
      exact (hf ⟨x, hx⟩).congr_of_eventuallyEq
        (Eventually.of_forall fun y : c.collarOpens ↦ by
          change (if hy : y.1 ∈ (c.collarOpens : Set X) then _ else 0) = _
          split_ifs with hy
          · rfl
          · exact absurd y.2 hy)
    · have hnot : x ∉ tsupport (radCut0 c : X → ℝ) := fun hm ↦
        hx (by
          rw [c.collarOpens_eq]
          have hle : ρ x ≤ c.eps / 5 := tsupport_radCut0_subset_le c hm
          change ρ x < c.eps
          linarith [c.eps_pos])
      refine (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [(isClosed_tsupport _).isOpen_compl.mem_nhds hnot] with y hy
      by_cases hyc : y ∈ (c.collarOpens : Set X)
      · simp [hyc, image_eq_zero_of_notMem_tsupport hy]
      · simp [hyc]⟩

lemma collarWeight_apply_of_mem {c : RhoCollar ρ} (atlas : BChartAtlas c)
    (i : Fin atlas.bdryCov.count) {x : X} (hx : x ∈ (c.collarOpens : Set X)) :
    collarWeight atlas i x = radCut0 c x * atlas.bdryCov.cutoff i (collarBdryProj c ⟨x, hx⟩) := by
  simp only [collarWeight, ContMDiffMap.coeFn_mk, hx, ↓reduceDIte]

lemma collarWeight_apply_of_notMem {c : RhoCollar ρ} (atlas : BChartAtlas c)
    (i : Fin atlas.bdryCov.count) {x : X} (hx : x ∉ (c.collarOpens : Set X)) :
    collarWeight atlas i x = 0 := by
  simp only [collarWeight, ContMDiffMap.coeFn_mk, hx, ↓reduceDIte]

lemma tsupport_collarWeight_subset {c : RhoCollar ρ} (atlas : BChartAtlas c)
    (i : Fin atlas.bdryCov.count) :
    tsupport (collarWeight atlas i : X → ℝ) ⊆
      {x : X | ∃ hx : x ∈ (c.collarOpens : Set X), ρ x ≤ c.eps / 5 ∧
        collarBdryProj c ⟨x, hx⟩ ∈ tsupport (atlas.bdryCov.cutoff i : _ → ℝ)} := by
  let S : Set X := {x : X | ∃ hx : x ∈ (c.collarOpens : Set X), ρ x ≤ c.eps / 5 ∧
    collarBdryProj c ⟨x, hx⟩ ∈ tsupport (atlas.bdryCov.cutoff i : _ → ℝ)}
  have hS_closed : IsClosed S := by
    rw [← closure_subset_iff_isClosed]
    intro x hx
    have hρle : ρ x ≤ c.eps / 5 := by
      have hsub : S ⊆ {y : X | ρ y ≤ c.eps / 5} := fun y hy ↦ hy.2.1
      exact closure_minimal hsub (isClosed_le ρ.contMDiff.continuous continuous_const) hx
    have hxcol : x ∈ (c.collarOpens : Set X) := by
      rw [c.collarOpens_eq]; change ρ x < c.eps; linarith [c.eps_pos]
    refine ⟨hxcol, hρle, ?_⟩
    rw [← (isClosed_tsupport _).closure_eq, mem_closure_iff_nhds]
    intro U hU
    have hpre : (collarBdryProj c) ⁻¹' U ∈ 𝓝 (⟨x, hxcol⟩ : c.collarOpens) :=
      (contMDiff_collarBdryProj c).continuous.continuousAt.preimage_mem_nhds hU
    have hopen : Subtype.val '' ((collarBdryProj c) ⁻¹' U) ∈ 𝓝 x := by
      rw [nhds_induced, Filter.mem_comap] at hpre
      rcases hpre with ⟨V, hV, hVU⟩
      filter_upwards [Filter.inter_mem hV (c.collarOpens.isOpen.mem_nhds hxcol)] with y ⟨hyV, hyc⟩
      exact ⟨⟨y, hyc⟩, hVU hyV, rfl⟩
    rcases mem_closure_iff_nhds.mp hx _ hopen with ⟨z, ⟨⟨z', hz'U, rfl⟩, hzS⟩⟩
    exact ⟨collarBdryProj c z', hz'U, by
      rcases hzS with ⟨hz'c, -, hmem⟩
      simpa using hmem⟩
  refine closure_minimal (fun x hx ↦ ?_) hS_closed
  by_cases hxcol : x ∈ (c.collarOpens : Set X)
  · rw [Function.mem_support, collarWeight_apply_of_mem atlas i hxcol] at hx
    refine ⟨hxcol, ?_, subset_tsupport _ (right_ne_zero_of_mul hx)⟩
    exact tsupport_radCut0_subset_le c (subset_tsupport _ (left_ne_zero_of_mul hx))
  · exact absurd (collarWeight_apply_of_notMem atlas i hxcol) hx

variable [CompactSpace X]
  [RiemannianBundle (fun x : X ↦ TangentSpace (𝓡∂ (n + 1)) x)]
  [IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) ∞ (Euc n)
    (fun x : X ↦ TangentSpace (𝓡∂ (n + 1)) x)]
  [RiemannianBundle (fun y : ↥((𝓡∂ (n + 1)).boundary X) ↦ TangentSpace (𝓡 n) y)]
  [IsContMDiffRiemannianBundle (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun y : ↥((𝓡∂ (n + 1)).boundary X) ↦ TangentSpace (𝓡 n) y)]

/-- Combined smooth reconstruction indexed by `BChartIdx atlas` for compactly supported Schwartz
functions. -/
def bChartReconSmooth {c : RhoCollar ρ} (atlas : BChartAtlas c) (ℓ : ℝ) :
    (k : BChartIdx atlas) → (w : 𝓢(TauCeti.CoordinateSpace (n + 1), ℂ)) →
      HasCompactSupport (w : TauCeti.CoordinateSpace (n + 1) → ℂ) →
      vanishingToInfiniteOrder ρ
  | .inl a, w, _ => bIntReconSmooth atlas a w
  | .inr i, w, hw => bCollarReconSmooth atlas i ℓ w hw

omit [CompactSpace X] in
@[simp] lemma bChartReconSmooth_inl {c : RhoCollar ρ} (atlas : BChartAtlas c) (ℓ : ℝ)
    (a : Fin atlas.intCount) (w : 𝓢(TauCeti.CoordinateSpace (n + 1), ℂ))
    (hw : HasCompactSupport (w : TauCeti.CoordinateSpace (n + 1) → ℂ)) :
    bChartReconSmooth atlas ℓ (.inl a) w hw = bIntReconSmooth atlas a w := rfl

omit [RiemannianBundle (fun y : ↥((𝓡∂ (n + 1)).boundary X) ↦ TangentSpace (𝓡 n) y)]
  [IsContMDiffRiemannianBundle (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun y : ↥((𝓡∂ (n + 1)).boundary X) ↦ TangentSpace (𝓡 n) y)] in
private lemma exists_bLoc_recon_int_int (hρ : IsSmoothBoundaryDefFun ρ) {c : RhoCollar ρ}
    (atlas : BChartAtlas c) (r : ℝ) (b a : Fin atlas.intCount) :
    ∃ T : H^{r}(TauCeti.CoordinateSpace (n + 1), ℂ) →L[ℂ]
        H^{r}(TauCeti.CoordinateSpace (n + 1), ℂ),
      ∀ w : 𝓢(TauCeti.CoordinateSpace (n + 1), ℂ),
        T (SchwartzMap.toBesselPotentialSpaceCLM r 2 w) =
          SchwartzMap.toBesselPotentialSpaceCLM r 2
            (bIntLocSchwartz hρ atlas b (bIntReconSmooth atlas a w)) := by
  let eb := extChartAt (𝓡∂ (n + 1)) (atlas.intCenter b)
  let ea := extChartAt (𝓡∂ (n + 1)) (atlas.intCenter a)
  let Sb : Set X :=
    (chartAt (EuclideanHalfSpace (n + 1)) (atlas.intCenter b)).source ∩ {y | 0 < ρ y}
  let Sa : Set X :=
    (chartAt (EuclideanHalfSpace (n + 1)) (atlas.intCenter a)).source ∩ {y | 0 < ρ y}
  have hSa : IsOpen Sa :=
    (chartAt _ _).open_source.inter (isOpen_lt continuous_const ρ.contMDiff.continuous)
  have hSb : IsOpen Sb :=
    (chartAt _ _).open_source.inter (isOpen_lt continuous_const ρ.contMDiff.continuous)
  let U : Set (TauCeti.CoordinateSpace (n + 1)) :=
    intChartOpen ρ (atlas.intCenter b) ∩ eb.symm ⁻¹' Sa
  let V : Set (TauCeti.CoordinateSpace (n + 1)) :=
    intChartOpen ρ (atlas.intCenter a) ∩ ea.symm ⁻¹' Sb
  have hU : IsOpen U :=
    (contMDiffOn_extChartAt_symm_intChartOpen (ρ := ρ) _).continuousOn.isOpen_inter_preimage
    (isOpen_intChartOpen hρ _) hSa
  have hV : IsOpen V :=
    (contMDiffOn_extChartAt_symm_intChartOpen (ρ := ρ) _).continuousOn.isOpen_inter_preimage
    (isOpen_intChartOpen hρ _) hSb
  let Φ : TauCeti.CoordinateSpace (n + 1) → TauCeti.CoordinateSpace (n + 1) := ea ∘ eb.symm
  let Ψ : TauCeti.CoordinateSpace (n + 1) → TauCeti.CoordinateSpace (n + 1) := eb ∘ ea.symm
  have hΦ : ContDiffOn ℝ ∞ Φ U := by
    have h1 : ContMDiffOn 𝓘(ℝ, TauCeti.CoordinateSpace (n + 1)) (𝓡∂ (n + 1)) ∞ eb.symm U :=
      (contMDiffOn_extChartAt_symm_intChartOpen (ρ := ρ)
        (atlas.intCenter b)).mono inter_subset_left
    have h2 : ContMDiffOn (𝓡∂ (n + 1)) 𝓘(ℝ, TauCeti.CoordinateSpace (n + 1)) ∞ ea Sa :=
      (contMDiffOn_extChartAt (I := 𝓡∂ (n + 1)) (x := atlas.intCenter a)).mono fun _ hx ↦ hx.1
    exact contMDiffOn_iff_contDiffOn.mp (h2.comp h1 fun z hz ↦ hz.2)
  have hΨ : ContDiffOn ℝ ∞ Ψ V := by
    have h1 : ContMDiffOn 𝓘(ℝ, TauCeti.CoordinateSpace (n + 1)) (𝓡∂ (n + 1)) ∞ ea.symm V :=
      (contMDiffOn_extChartAt_symm_intChartOpen (ρ := ρ)
        (atlas.intCenter a)).mono inter_subset_left
    have h2 : ContMDiffOn (𝓡∂ (n + 1)) 𝓘(ℝ, TauCeti.CoordinateSpace (n + 1)) ∞ eb Sb :=
      (contMDiffOn_extChartAt (I := 𝓡∂ (n + 1)) (x := atlas.intCenter b)).mono fun _ hx ↦ hx.1
    exact contMDiffOn_iff_contDiffOn.mp (h2.comp h1 fun z hz ↦ hz.2)
  have hΦ_maps : MapsTo Φ U V := fun z hz ↦ by
    refine ⟨⟨eb.symm z, hz.2, rfl⟩, ?_⟩
    simp only [Set.mem_preimage, Φ, Function.comp_apply,
      ea.left_inv (by rw [extChartAt_source]; exact hz.2.1)]
    exact symm_mem_intSource_of_mem_intChartOpen hz.1
  have hΨ_maps : MapsTo Ψ V U := fun z hz ↦ by
    refine ⟨⟨ea.symm z, hz.2, rfl⟩, ?_⟩
    simp only [Set.mem_preimage, Ψ, Function.comp_apply,
      eb.left_inv (by rw [extChartAt_source]; exact hz.2.1)]
    exact symm_mem_intSource_of_mem_intChartOpen hz.1
  have hΨΦ : LeftInvOn Ψ Φ U := fun z hz ↦ by
    simp only [Ψ, Φ, Function.comp_apply,
      ea.left_inv (by rw [extChartAt_source]; exact hz.2.1),
      eb.right_inv (intChartOpen_subset_target _ hz.1)]
  have hΦΨ : LeftInvOn Φ Ψ V := fun z hz ↦ by
    simp only [Ψ, Φ, Function.comp_apply,
      eb.left_inv (by rw [extChartAt_source]; exact hz.2.1),
      ea.right_inv (intChartOpen_subset_target _ hz.1)]
  let K : Set (TauCeti.CoordinateSpace (n + 1)) :=
    eb '' (tsupport (intWeight atlas b : X → ℝ) ∩ tsupport (intWeight atlas a : X → ℝ))
  have hK_comp : IsCompact K :=
    ((isClosed_tsupport _).inter (isClosed_tsupport _)).isCompact.image_of_continuousOn
      ((continuousOn_extChartAt (I := 𝓡∂ (n + 1)) (atlas.intCenter b)).mono fun x hx ↦ by
        rw [extChartAt_source]; exact (tsupport_intWeight_subset atlas b hx.1).1)
  have hK_U : K ⊆ U := by
    rintro _ ⟨x, ⟨hxb, hxa⟩, rfl⟩
    have hsb := tsupport_intWeight_subset atlas b hxb
    have hsa := tsupport_intWeight_subset atlas a hxa
    refine ⟨⟨x, hsb, rfl⟩, ?_⟩
    simp only [Set.mem_preimage, eb.left_inv (by rw [extChartAt_source]; exact hsb.1)]
    exact hsa
  let ηFun : TauCeti.CoordinateSpace (n + 1) → ℂ := U.indicator fun z ↦
    ((intWeight atlas b (eb.symm z) * intWeight atlas a (eb.symm z) *
      √(intBDensity atlas b z) * (√(intBDensity atlas a (Φ z)))⁻¹ : ℝ) : ℂ)
  have hη_zero : ∀ z ∉ K, ηFun z = 0 := fun z hz ↦ by
    by_cases hzU : z ∈ U
    · have hnot : eb.symm z ∉ tsupport (intWeight atlas b : X → ℝ) ∩
          tsupport (intWeight atlas a : X → ℝ) := fun hm ↦
        hz ⟨_, hm, eb.right_inv (intChartOpen_subset_target _ hzU.1)⟩
      rcases not_and_or.mp hnot with hb | ha
      · have h0 : intWeight atlas b (eb.symm z) = 0 := image_eq_zero_of_notMem_tsupport hb
        simp only [ηFun, Set.indicator_of_mem hzU, h0, zero_mul, Complex.ofReal_zero]
      · have h0 : intWeight atlas a (eb.symm z) = 0 := image_eq_zero_of_notMem_tsupport ha
        simp only [ηFun, Set.indicator_of_mem hzU, h0, mul_zero, zero_mul, Complex.ofReal_zero]
    · exact Set.indicator_of_notMem hzU _
  have hon : ContDiffOn ℝ ∞ ηFun U := by
    have hsymm : ContMDiffOn 𝓘(ℝ, TauCeti.CoordinateSpace (n + 1)) (𝓡∂ (n + 1)) ∞ eb.symm U :=
      (contMDiffOn_extChartAt_symm_intChartOpen (ρ := ρ)
        (atlas.intCenter b)).mono inter_subset_left
    have hc1 : ContDiffOn ℝ ∞ (fun z ↦ intWeight atlas b (eb.symm z)) U :=
      contMDiffOn_iff_contDiffOn.mp ((intWeight atlas b).contMDiff.comp_contMDiffOn hsymm)
    have hc2 : ContDiffOn ℝ ∞ (fun z ↦ intWeight atlas a (eb.symm z)) U :=
      contMDiffOn_iff_contDiffOn.mp ((intWeight atlas a).contMDiff.comp_contMDiffOn hsymm)
    have hd1 : ContDiffOn ℝ ∞ (fun z ↦ √(intBDensity atlas b z)) U :=
      (contDiffOn_sqrt_intBDensity atlas b).mono inter_subset_left
    have hd2 : ContDiffOn ℝ ∞ (fun z ↦ (√(intBDensity atlas a (Φ z)))⁻¹) U :=
      ((contDiffOn_inv_sqrt_intBDensity atlas a).mono inter_subset_left).comp hΦ hΦ_maps
    exact (Complex.ofRealCLM.contDiff.comp_contDiffOn
      (((hc1.mul hc2).mul hd1).mul hd2)).congr fun z hz ↦ Set.indicator_of_mem hz _
  obtain ⟨T, hT⟩ := exists_smooth_cutoff_pullback r hU hV hΦ hΨ hΦ_maps hΨ_maps hΨΦ hΦΨ
    hK_comp hK_U hη_zero hon
  refine ⟨T, fun w ↦ hT w _ fun z ↦ ?_⟩
  rw [bIntLocSchwartz_apply]
  by_cases hzU : z ∈ U
  · rw [Set.indicator_of_mem hzU, bIntLocFun_apply_of_mem atlas b _ hzU.1,
      bIntReconSmooth_apply, bIntReconFunVal_apply_of_mem atlas a w hzU.2]
    simp only [ηFun, Set.indicator_of_mem hzU, Φ, Function.comp_apply, Complex.ofReal_mul]
    ring
  · rw [Set.indicator_of_notMem hzU]
    by_cases hzb : z ∈ intChartOpen ρ (atlas.intCenter b)
    · have hna : eb.symm z ∉ Sa := fun hs ↦ hzU ⟨hzb, hs⟩
      rw [bIntLocFun_apply_of_mem atlas b _ hzb, bIntReconSmooth_apply,
        bIntReconFunVal_apply_of_notMem atlas a w hna, mul_zero]
    · rw [bIntLocFun_apply_of_notMem atlas b _ hzb]

private lemma exists_bLoc_recon_int_collar (hρ : IsSmoothBoundaryDefFun ρ) {c : RhoCollar ρ}
    (atlas : BChartAtlas c) (r ℓ : ℝ) (a : Fin atlas.intCount) (i : Fin atlas.bdryCov.count) :
    ∃ T : H^{r}(TauCeti.CoordinateSpace (n + 1), ℂ) →L[ℂ]
        H^{r}(TauCeti.CoordinateSpace (n + 1), ℂ),
      ∀ (w : 𝓢(TauCeti.CoordinateSpace (n + 1), ℂ)) (hw : HasCompactSupport w),
        T (SchwartzMap.toBesselPotentialSpaceCLM r 2 w) =
          SchwartzMap.toBesselPotentialSpaceCLM r 2
            (bIntLocSchwartz hρ atlas a (bCollarReconSmooth atlas i ℓ w hw)) := by
  let ea := extChartAt (𝓡∂ (n + 1)) (atlas.intCenter a)
  let Sa : Set X :=
    (chartAt (EuclideanHalfSpace (n + 1)) (atlas.intCenter a)).source ∩ {y | 0 < ρ y}
  have hSa : IsOpen Sa :=
    (chartAt _ _).open_source.inter (isOpen_lt continuous_const ρ.contMDiff.continuous)
  let U : Set (TauCeti.CoordinateSpace (n + 1)) :=
    intChartOpen ρ (atlas.intCenter a) ∩ ea.symm ⁻¹' collarChartSource atlas i
  let V : Set (TauCeti.CoordinateSpace (n + 1)) :=
    collarLogOpen c atlas i ∩ collarRawParam atlas i ⁻¹' Sa
  have hU : IsOpen U :=
    (contMDiffOn_extChartAt_symm_intChartOpen (ρ := ρ) _).continuousOn.isOpen_inter_preimage
    (isOpen_intChartOpen hρ _) (isOpen_collarChartSource atlas i)
  have hV : IsOpen V := (contMDiffOn_collarRawParam atlas i).continuousOn.isOpen_inter_preimage
    (isOpen_collarLogOpen c atlas i) hSa
  let Φ : TauCeti.CoordinateSpace (n + 1) → TauCeti.CoordinateSpace (n + 1) :=
    collarLogCoord atlas i ∘ ea.symm
  let Ψ : TauCeti.CoordinateSpace (n + 1) → TauCeti.CoordinateSpace (n + 1) :=
    ea ∘ collarRawParam atlas i
  have hΦ : ContDiffOn ℝ ∞ Φ U :=
    contMDiffOn_iff_contDiffOn.mp ((contMDiffOn_collarLogCoord atlas i).comp
      ((contMDiffOn_extChartAt_symm_intChartOpen (ρ := ρ)
        (atlas.intCenter a)).mono inter_subset_left)
      fun z hz ↦ hz.2)
  have hΨ : ContDiffOn ℝ ∞ Ψ V := by
    have h2 : ContMDiffOn (𝓡∂ (n + 1)) 𝓘(ℝ, TauCeti.CoordinateSpace (n + 1)) ∞ ea Sa :=
      (contMDiffOn_extChartAt (I := 𝓡∂ (n + 1)) (x := atlas.intCenter a)).mono fun _ hx ↦ hx.1
    exact contMDiffOn_iff_contDiffOn.mp (h2.comp
      ((contMDiffOn_collarRawParam atlas i).mono inter_subset_left) fun p hp ↦ hp.2)
  have hΦ_maps : MapsTo Φ U V := fun z hz ↦ by
    refine ⟨collarLogCoord_mem_collarLogOpen atlas i hz.2, ?_⟩
    simp only [Set.mem_preimage, Φ, Function.comp_apply, collarRawParam_collarLogCoord atlas i hz.2]
    exact symm_mem_intSource_of_mem_intChartOpen hz.1
  have hΨ_maps : MapsTo Ψ V U := fun p hp ↦ by
    refine ⟨⟨collarRawParam atlas i p, hp.2, rfl⟩, ?_⟩
    simp only [Set.mem_preimage, Ψ, Function.comp_apply,
      ea.left_inv (by rw [extChartAt_source]; exact hp.2.1)]
    exact collarRawParam_mem_collarChartSource atlas i hp.1
  have hΨΦ : LeftInvOn Ψ Φ U := fun z hz ↦ by
    simp only [Ψ, Φ, Function.comp_apply, collarRawParam_collarLogCoord atlas i hz.2,
      ea.right_inv (intChartOpen_subset_target _ hz.1)]
  have hΦΨ : LeftInvOn Φ Ψ V := fun p hp ↦ by
    simp only [Ψ, Φ, Function.comp_apply,
      ea.left_inv (by rw [extChartAt_source]; exact hp.2.1),
      collarLogCoord_collarRawParam atlas i hp.1]
  let KX : Set X := tsupport (intWeight atlas a : X → ℝ) ∩ tsupport (collarWeight atlas i : X → ℝ)
  let K : Set (TauCeti.CoordinateSpace (n + 1)) := ea '' KX
  have hK_comp : IsCompact K :=
    ((isClosed_tsupport _).inter (isClosed_tsupport _)).isCompact.image_of_continuousOn
      ((continuousOn_extChartAt (I := 𝓡∂ (n + 1)) (atlas.intCenter a)).mono fun x hx ↦ by
        rw [extChartAt_source]; exact (tsupport_intWeight_subset atlas a hx.1).1)
  have hK_U : K ⊆ U := by
    rintro _ ⟨x, ⟨hxa, hxi⟩, rfl⟩
    have hsa := tsupport_intWeight_subset atlas a hxa
    rcases tsupport_collarWeight_subset atlas i hxi with ⟨hxcol, -, hyi⟩
    refine ⟨⟨x, hsa, rfl⟩, ?_⟩
    simp only [Set.mem_preimage, ea.left_inv (by rw [extChartAt_source]; exact hsa.1)]
    exact ⟨hsa.2, hxcol, atlas.bdryCov.tsupport_cutoff_subset i hyi⟩
  let ηFun : TauCeti.CoordinateSpace (n + 1) → ℂ := U.indicator fun z ↦
    ((intWeight atlas a (ea.symm z) * collarWeight atlas i (ea.symm z) *
      √(intBDensity atlas a z) * Real.exp (ℓ * (Φ z) 0) *
      (√(closedChartDensity atlas.bdryCov i (tailCoord (Φ z))))⁻¹ : ℝ) : ℂ)
  have hη_zero : ∀ z ∉ K, ηFun z = 0 := fun z hz ↦ by
    by_cases hzU : z ∈ U
    · have hnot : ea.symm z ∉ KX := fun hm ↦
        hz ⟨_, hm, ea.right_inv (intChartOpen_subset_target _ hzU.1)⟩
      rcases not_and_or.mp hnot with ha | hi
      · have h0 : intWeight atlas a (ea.symm z) = 0 := image_eq_zero_of_notMem_tsupport ha
        simp only [ηFun, Set.indicator_of_mem hzU, h0, zero_mul, Complex.ofReal_zero]
      · have h0 : collarWeight atlas i (ea.symm z) = 0 := image_eq_zero_of_notMem_tsupport hi
        simp only [ηFun, Set.indicator_of_mem hzU, h0, mul_zero, zero_mul, Complex.ofReal_zero]
    · exact Set.indicator_of_notMem hzU _
  have hon : ContDiffOn ℝ ∞ ηFun U := by
    have hsymm : ContMDiffOn 𝓘(ℝ, TauCeti.CoordinateSpace (n + 1)) (𝓡∂ (n + 1)) ∞ ea.symm U :=
      (contMDiffOn_extChartAt_symm_intChartOpen (ρ := ρ)
        (atlas.intCenter a)).mono inter_subset_left
    have hc1 : ContDiffOn ℝ ∞ (fun z ↦ intWeight atlas a (ea.symm z)) U :=
      contMDiffOn_iff_contDiffOn.mp ((intWeight atlas a).contMDiff.comp_contMDiffOn hsymm)
    have hc2 : ContDiffOn ℝ ∞ (fun z ↦ collarWeight atlas i (ea.symm z)) U :=
      contMDiffOn_iff_contDiffOn.mp ((collarWeight atlas i).contMDiff.comp_contMDiffOn hsymm)
    have hd1 : ContDiffOn ℝ ∞ (fun z ↦ √(intBDensity atlas a z)) U :=
      (contDiffOn_sqrt_intBDensity atlas a).mono inter_subset_left
    have hexp : ContDiffOn ℝ ∞ (fun z ↦ Real.exp (ℓ * (Φ z) 0)) U :=
      Real.contDiff_exp.comp_contDiffOn
        (contDiffOn_const.mul ((headCLM n).contDiff.comp_contDiffOn hΦ))
    have hd2 : ContDiffOn ℝ ∞
        (fun z ↦ (√(closedChartDensity atlas.bdryCov i (tailCoord (Φ z))))⁻¹) U :=
      (contDiffOn_inv_sqrt_closedChartDensity atlas.bdryCov i).comp
        ((tailCLM n).contDiff.comp_contDiffOn hΦ) (fun z hz ↦ (hΦ_maps hz).1.2)
    exact (Complex.ofRealCLM.contDiff.comp_contDiffOn
      ((((hc1.mul hc2).mul hd1).mul hexp).mul hd2)).congr fun z hz ↦ Set.indicator_of_mem hz _
  obtain ⟨T, hT⟩ := exists_smooth_cutoff_pullback r hU hV hΦ hΨ hΦ_maps hΨ_maps hΨΦ hΦΨ
    hK_comp hK_U hη_zero hon
  refine ⟨T, fun w hw ↦ hT w _ fun z ↦ ?_⟩
  rw [bIntLocSchwartz_apply]
  by_cases hzU : z ∈ U
  · rw [Set.indicator_of_mem hzU, bIntLocFun_apply_of_mem atlas a _ hzU.1,
      bCollarReconSmooth_apply, bCollarReconFunVal_apply_of_mem atlas i ℓ w hzU.2]
    have hcol : ea.symm z ∈ (c.collarOpens : Set X) := hzU.2.2.choose
    have hysrc := hzU.2.2.choose_spec
    have htail : tailCoord (Φ z) =
        chartAt (EuclideanSpace ℝ (Fin n)) (atlas.bdryCov.center i)
          (collarBdryProj c ⟨ea.symm z, hcol⟩) := by
      simp only [Φ, Function.comp_apply, collarLogCoord_of_mem atlas i hcol, tailCoord_consCoord]
    have hsymm_y : (chartAt (EuclideanSpace ℝ (Fin n)) (atlas.bdryCov.center i)).symm
        (tailCoord (Φ z)) = collarBdryProj c ⟨ea.symm z, hcol⟩ := by
      rw [htail, (chartAt _ _).left_inv hysrc]
    simp only [ηFun, Set.indicator_of_mem hzU, collarWeight_apply_of_mem atlas i hcol,
      Φ, Function.comp_apply]
    rw [show (chartAt (EuclideanSpace ℝ (Fin n)) (atlas.bdryCov.center i)).symm
        (tailCoord (collarLogCoord atlas i (ea.symm z))) = collarBdryProj c ⟨ea.symm z, hcol⟩ from
      hsymm_y]
    simp only [Complex.ofReal_mul]
    ring
  · rw [Set.indicator_of_notMem hzU]
    by_cases hza : z ∈ intChartOpen ρ (atlas.intCenter a)
    · have hni : ea.symm z ∉ collarChartSource atlas i := fun hs ↦ hzU ⟨hza, hs⟩
      rw [bIntLocFun_apply_of_mem atlas a _ hza, bCollarReconSmooth_apply,
        bCollarReconFunVal_apply_of_notMem atlas i ℓ w hni, mul_zero]
    · rw [bIntLocFun_apply_of_notMem atlas a _ hza]

private lemma exists_bLoc_recon_collar_int (hρ : IsSmoothBoundaryDefFun ρ) {c : RhoCollar ρ}
    (atlas : BChartAtlas c) (r ℓ : ℝ) (i : Fin atlas.bdryCov.count) (a : Fin atlas.intCount) :
    ∃ T : H^{r}(TauCeti.CoordinateSpace (n + 1), ℂ) →L[ℂ]
        H^{r}(TauCeti.CoordinateSpace (n + 1), ℂ),
      ∀ w : 𝓢(TauCeti.CoordinateSpace (n + 1), ℂ),
        T (SchwartzMap.toBesselPotentialSpaceCLM r 2 w) =
          SchwartzMap.toBesselPotentialSpaceCLM r 2
            (bCollarLocSchwartz hρ atlas i ℓ (bIntReconSmooth atlas a w)) := by
  let ea := extChartAt (𝓡∂ (n + 1)) (atlas.intCenter a)
  let Sa : Set X :=
    (chartAt (EuclideanHalfSpace (n + 1)) (atlas.intCenter a)).source ∩ {y | 0 < ρ y}
  have hSa : IsOpen Sa :=
    (chartAt _ _).open_source.inter (isOpen_lt continuous_const ρ.contMDiff.continuous)
  let U : Set (TauCeti.CoordinateSpace (n + 1)) :=
    collarLogOpen c atlas i ∩ collarRawParam atlas i ⁻¹' Sa
  let V : Set (TauCeti.CoordinateSpace (n + 1)) :=
    intChartOpen ρ (atlas.intCenter a) ∩ ea.symm ⁻¹' collarChartSource atlas i
  have hU : IsOpen U := (contMDiffOn_collarRawParam atlas i).continuousOn.isOpen_inter_preimage
    (isOpen_collarLogOpen c atlas i) hSa
  have hV : IsOpen V :=
    (contMDiffOn_extChartAt_symm_intChartOpen (ρ := ρ) _).continuousOn.isOpen_inter_preimage
    (isOpen_intChartOpen hρ _) (isOpen_collarChartSource atlas i)
  let Φ : TauCeti.CoordinateSpace (n + 1) → TauCeti.CoordinateSpace (n + 1) :=
    ea ∘ collarRawParam atlas i
  let Ψ : TauCeti.CoordinateSpace (n + 1) → TauCeti.CoordinateSpace (n + 1) :=
    collarLogCoord atlas i ∘ ea.symm
  have hΦ : ContDiffOn ℝ ∞ Φ U := by
    have h2 : ContMDiffOn (𝓡∂ (n + 1)) 𝓘(ℝ, TauCeti.CoordinateSpace (n + 1)) ∞ ea Sa :=
      (contMDiffOn_extChartAt (I := 𝓡∂ (n + 1)) (x := atlas.intCenter a)).mono fun _ hx ↦ hx.1
    exact contMDiffOn_iff_contDiffOn.mp (h2.comp
      ((contMDiffOn_collarRawParam atlas i).mono inter_subset_left) fun p hp ↦ hp.2)
  have hΨ : ContDiffOn ℝ ∞ Ψ V :=
    contMDiffOn_iff_contDiffOn.mp ((contMDiffOn_collarLogCoord atlas i).comp
      ((contMDiffOn_extChartAt_symm_intChartOpen (ρ := ρ)
        (atlas.intCenter a)).mono inter_subset_left)
      fun z hz ↦ hz.2)
  have hΦ_maps : MapsTo Φ U V := fun p hp ↦ by
    refine ⟨⟨collarRawParam atlas i p, hp.2, rfl⟩, ?_⟩
    simp only [Set.mem_preimage, Φ, Function.comp_apply,
      ea.left_inv (by rw [extChartAt_source]; exact hp.2.1)]
    exact collarRawParam_mem_collarChartSource atlas i hp.1
  have hΨ_maps : MapsTo Ψ V U := fun z hz ↦ by
    refine ⟨collarLogCoord_mem_collarLogOpen atlas i hz.2, ?_⟩
    simp only [Set.mem_preimage, Ψ, Function.comp_apply, collarRawParam_collarLogCoord atlas i hz.2]
    exact symm_mem_intSource_of_mem_intChartOpen hz.1
  have hΨΦ : LeftInvOn Ψ Φ U := fun p hp ↦ by
    simp only [Ψ, Φ, Function.comp_apply,
      ea.left_inv (by rw [extChartAt_source]; exact hp.2.1),
      collarLogCoord_collarRawParam atlas i hp.1]
  have hΦΨ : LeftInvOn Φ Ψ V := fun z hz ↦ by
    simp only [Ψ, Φ, Function.comp_apply, collarRawParam_collarLogCoord atlas i hz.2,
      ea.right_inv (intChartOpen_subset_target _ hz.1)]
  let KX : Set X := tsupport (collarWeight atlas i : X → ℝ) ∩ tsupport (intWeight atlas a : X → ℝ)
  let K : Set (TauCeti.CoordinateSpace (n + 1)) := collarLogCoord atlas i '' KX
  have hKX_sub : KX ⊆ collarChartSource atlas i := fun x hx ↦ by
    rcases tsupport_collarWeight_subset atlas i hx.1 with ⟨hxcol, -, hyi⟩
    exact ⟨(tsupport_intWeight_subset atlas a hx.2).2, hxcol,
      atlas.bdryCov.tsupport_cutoff_subset i hyi⟩
  have hK_comp : IsCompact K :=
    ((isClosed_tsupport _).inter (isClosed_tsupport _)).isCompact.image_of_continuousOn
      ((contMDiffOn_collarLogCoord atlas i).continuousOn.mono hKX_sub)
  have hK_U : K ⊆ U := by
    rintro _ ⟨x, hx, rfl⟩
    refine ⟨collarLogCoord_mem_collarLogOpen atlas i (hKX_sub hx), ?_⟩
    simp only [Set.mem_preimage, collarRawParam_collarLogCoord atlas i (hKX_sub hx)]
    exact tsupport_intWeight_subset atlas a hx.2
  let ηFun : TauCeti.CoordinateSpace (n + 1) → ℂ := U.indicator fun p ↦
    ((Real.exp (-ℓ * p 0) * collarWeight atlas i (collarRawParam atlas i p) *
      √(closedChartDensity atlas.bdryCov i (tailCoord p)) *
      intWeight atlas a (collarRawParam atlas i p) *
      (√(intBDensity atlas a (Φ p)))⁻¹ : ℝ) : ℂ)
  have hη_zero : ∀ p ∉ K, ηFun p = 0 := fun p hp ↦ by
    by_cases hpU : p ∈ U
    · have hnot : collarRawParam atlas i p ∉ KX := fun hm ↦
        hp ⟨_, hm, collarLogCoord_collarRawParam atlas i hpU.1⟩
      rcases not_and_or.mp hnot with hi | ha
      · have h0 : collarWeight atlas i (collarRawParam atlas i p) = 0 :=
          image_eq_zero_of_notMem_tsupport hi
        simp only [ηFun, Set.indicator_of_mem hpU, h0, mul_zero, zero_mul, Complex.ofReal_zero]
      · have h0 : intWeight atlas a (collarRawParam atlas i p) = 0 :=
          image_eq_zero_of_notMem_tsupport ha
        simp only [ηFun, Set.indicator_of_mem hpU, h0, mul_zero, zero_mul, Complex.ofReal_zero]
    · exact Set.indicator_of_notMem hpU _
  have hon : ContDiffOn ℝ ∞ ηFun U := by
    have hraw : ContMDiffOn 𝓘(ℝ, TauCeti.CoordinateSpace (n + 1)) (𝓡∂ (n + 1)) ∞
        (collarRawParam atlas i) U :=
      (contMDiffOn_collarRawParam atlas i).mono inter_subset_left
    have hexp : ContDiffOn ℝ ∞
        (fun p : TauCeti.CoordinateSpace (n + 1) ↦ Real.exp (-ℓ * p 0)) U :=
      (Real.contDiff_exp.comp (contDiff_const.mul (headCLM n).contDiff)).contDiffOn
    have hc1 : ContDiffOn ℝ ∞ (fun p ↦ collarWeight atlas i (collarRawParam atlas i p)) U :=
      contMDiffOn_iff_contDiffOn.mp ((collarWeight atlas i).contMDiff.comp_contMDiffOn hraw)
    have hd1 : ContDiffOn ℝ ∞ (fun p ↦ √(closedChartDensity atlas.bdryCov i (tailCoord p))) U :=
      (contDiffOn_sqrt_closedChartDensity atlas.bdryCov i).comp
        (tailCLM n).contDiff.contDiffOn fun p hp ↦ hp.1.2
    have hc2 : ContDiffOn ℝ ∞ (fun p ↦ intWeight atlas a (collarRawParam atlas i p)) U :=
      contMDiffOn_iff_contDiffOn.mp ((intWeight atlas a).contMDiff.comp_contMDiffOn hraw)
    have hd2 : ContDiffOn ℝ ∞ (fun p ↦ (√(intBDensity atlas a (Φ p)))⁻¹) U :=
      (contDiffOn_inv_sqrt_intBDensity atlas a).comp hΦ fun p hp ↦ (hΦ_maps hp).1
    exact (Complex.ofRealCLM.contDiff.comp_contDiffOn
      ((((hexp.mul hc1).mul hd1).mul hc2).mul hd2)).congr fun p hp ↦ Set.indicator_of_mem hp _
  obtain ⟨T, hT⟩ := exists_smooth_cutoff_pullback r hU hV hΦ hΨ hΦ_maps hΨ_maps hΨΦ hΦΨ
    hK_comp hK_U hη_zero hon
  refine ⟨T, fun w ↦ hT w _ fun p ↦ ?_⟩
  rw [bCollarLocSchwartz_apply]
  by_cases hpU : p ∈ U
  · rw [Set.indicator_of_mem hpU, bCollarLocFun_apply_of_mem atlas i ℓ _ hpU.1,
      bIntReconSmooth_apply, bIntReconFunVal_apply_of_mem atlas a w hpU.2]
    have hsrc := collarRawParam_mem_collarChartSource atlas i hpU.1
    have hcol : collarRawParam atlas i p ∈ (c.collarOpens : Set X) := hsrc.2.choose
    have hrho : ρ (collarRawParam atlas i p) = Real.exp (p 0) :=
      rho_collarRawParam atlas i hpU.1.1
    have hbp : collarBdryProj c ⟨collarRawParam atlas i p, hcol⟩ =
        (chartAt (EuclideanSpace ℝ (Fin n)) (atlas.bdryCov.center i)).symm (tailCoord p) := by
      have ht : Real.exp (p 0) ∈ Set.Ico (0 : ℝ) c.eps :=
        ⟨(Real.exp_pos _).le, by
          calc Real.exp (p 0) < Real.exp (Real.log c.eps) := Real.exp_lt_exp.mpr hpU.1.1
            _ = c.eps := Real.exp_log c.eps_pos⟩
      have hsub : (⟨collarRawParam atlas i p, hcol⟩ : c.collarOpens) =
          ⟨collarParam c ((chartAt _ _).symm (tailCoord p)) ht,
            collarParam_mem_collarOpens c _ ht⟩ :=
        Subtype.ext (collarRawParam_of_lt atlas i hpU.1.1)
      rw [hsub]
      exact collarBdryProj_collarParam c _ ht
    simp only [ηFun, Set.indicator_of_mem hpU, collarWeight_apply_of_mem atlas i hcol,
      radCut0_apply, hrho, hbp, Φ, Function.comp_apply, Complex.ofReal_mul]
    ring
  · rw [Set.indicator_of_notMem hpU]
    by_cases hpi : p ∈ collarLogOpen c atlas i
    · have hna : collarRawParam atlas i p ∉ Sa := fun hs ↦ hpU ⟨hpi, hs⟩
      rw [bCollarLocFun_apply_of_mem atlas i ℓ _ hpi, bIntReconSmooth_apply,
        bIntReconFunVal_apply_of_notMem atlas a w hna, mul_zero]
    · rw [bCollarLocFun_apply_of_notMem atlas i ℓ _ hpi]

omit [RiemannianBundle (fun x : X ↦ TangentSpace (𝓡∂ (n + 1)) x)]
  [IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) ∞ (Euc n)
    (fun x : X ↦ TangentSpace (𝓡∂ (n + 1)) x)] in
private lemma exists_bLoc_recon_collar_collar (hρ : IsSmoothBoundaryDefFun ρ) {c : RhoCollar ρ}
    (atlas : BChartAtlas c) (r ℓ : ℝ) (j i : Fin atlas.bdryCov.count) :
    ∃ T : H^{r}(TauCeti.CoordinateSpace (n + 1), ℂ) →L[ℂ]
        H^{r}(TauCeti.CoordinateSpace (n + 1), ℂ),
      ∀ (w : 𝓢(TauCeti.CoordinateSpace (n + 1), ℂ)) (hw : HasCompactSupport w),
        T (SchwartzMap.toBesselPotentialSpaceCLM r 2 w) =
          SchwartzMap.toBesselPotentialSpaceCLM r 2
            (bCollarLocSchwartz hρ atlas j ℓ (bCollarReconSmooth atlas i ℓ w hw)) := by
  let ej := chartAt (EuclideanSpace ℝ (Fin n)) (atlas.bdryCov.center j)
  let ei := chartAt (EuclideanSpace ℝ (Fin n)) (atlas.bdryCov.center i)
  let U : Set (TauCeti.CoordinateSpace n) := ej.target ∩ ej.symm ⁻¹' ei.source
  let V : Set (TauCeti.CoordinateSpace n) := ei.target ∩ ei.symm ⁻¹' ej.source
  have hU : IsOpen U := ej.continuousOn_symm.isOpen_inter_preimage ej.open_target ei.open_source
  have hV : IsOpen V := ei.continuousOn_symm.isOpen_inter_preimage ei.open_target ej.open_source
  let Φ : TauCeti.CoordinateSpace n → TauCeti.CoordinateSpace n := ei ∘ ej.symm
  let Ψ : TauCeti.CoordinateSpace n → TauCeti.CoordinateSpace n := ej ∘ ei.symm
  have hΦ : ContDiffOn ℝ ∞ Φ U := by
    have h1 : ContMDiffOn (𝓡 n) (𝓡 n) ∞ ej.symm ej.target := by
      simpa [extChartAt] using
        contMDiffOn_extChartAt_symm (I := 𝓡 n) (n := ∞) (atlas.bdryCov.center j)
    have h2 : ContMDiffOn (𝓡 n) (𝓡 n) ∞ ei ei.source := by
      simpa [extChartAt] using
        contMDiffOn_extChartAt (I := 𝓡 n) (n := ∞) (x := atlas.bdryCov.center i)
    exact contMDiffOn_iff_contDiffOn.mp (h2.comp (h1.mono inter_subset_left) fun z hz ↦ hz.2)
  have hΨ : ContDiffOn ℝ ∞ Ψ V := by
    have h1 : ContMDiffOn (𝓡 n) (𝓡 n) ∞ ei.symm ei.target := by
      simpa [extChartAt] using
        contMDiffOn_extChartAt_symm (I := 𝓡 n) (n := ∞) (atlas.bdryCov.center i)
    have h2 : ContMDiffOn (𝓡 n) (𝓡 n) ∞ ej ej.source := by
      simpa [extChartAt] using
        contMDiffOn_extChartAt (I := 𝓡 n) (n := ∞) (x := atlas.bdryCov.center j)
    exact contMDiffOn_iff_contDiffOn.mp (h2.comp (h1.mono inter_subset_left) fun z hz ↦ hz.2)
  have hΦ_maps : MapsTo Φ U V := fun z hz ↦
    ⟨ei.map_source hz.2, by
      simp only [Set.mem_preimage, Φ, Function.comp_apply, ei.left_inv hz.2]
      exact ej.map_target hz.1⟩
  have hΨ_maps : MapsTo Ψ V U := fun z hz ↦
    ⟨ej.map_source hz.2, by
      simp only [Set.mem_preimage, Ψ, Function.comp_apply, ej.left_inv hz.2]
      exact ei.map_target hz.1⟩
  have hΨΦ : LeftInvOn Ψ Φ U := fun z hz ↦ by
    simp only [Ψ, Φ, Function.comp_apply, ei.left_inv hz.2, ej.right_inv hz.1]
  have hΦΨ : LeftInvOn Φ Ψ V := fun z hz ↦ by
    simp only [Ψ, Φ, Function.comp_apply, ej.left_inv hz.2, ei.right_inv hz.1]
  have _ : CompactSpace ↥((𝓡∂ (n + 1)).boundary X) := compactSpace_boundary hρ
  let K : Set (TauCeti.CoordinateSpace n) :=
    ej '' (tsupport (atlas.bdryCov.cutoff j : _ → ℝ) ∩ tsupport (atlas.bdryCov.cutoff i : _ → ℝ))
  have hK_comp : IsCompact K :=
    ((isClosed_tsupport _).inter (isClosed_tsupport _)).isCompact.image_of_continuousOn
      (ej.continuousOn.mono (inter_subset_left.trans (atlas.bdryCov.tsupport_cutoff_subset j)))
  have hK_U : K ⊆ U := by
    rintro _ ⟨y, ⟨hyj, hyi⟩, rfl⟩
    refine ⟨ej.map_source (atlas.bdryCov.tsupport_cutoff_subset j hyj), ?_⟩
    simp only [Set.mem_preimage, ej.left_inv (atlas.bdryCov.tsupport_cutoff_subset j hyj)]
    exact atlas.bdryCov.tsupport_cutoff_subset i hyi
  let ηFun : TauCeti.CoordinateSpace n → ℂ := U.indicator fun z ↦
    ((atlas.bdryCov.cutoff j (ej.symm z) * atlas.bdryCov.cutoff i (ej.symm z) *
      √(closedChartDensity atlas.bdryCov j z) *
      (√(closedChartDensity atlas.bdryCov i (Φ z)))⁻¹ : ℝ) : ℂ)
  have hη_zero : ∀ z ∉ K, ηFun z = 0 := fun z hz ↦ by
    by_cases hzU : z ∈ U
    · have hnot : ej.symm z ∉ tsupport (atlas.bdryCov.cutoff j : _ → ℝ) ∩
          tsupport (atlas.bdryCov.cutoff i : _ → ℝ) := fun hm ↦ hz ⟨_, hm, ej.right_inv hzU.1⟩
      rcases not_and_or.mp hnot with hj | hi
      · simp [ηFun, Set.indicator_of_mem hzU, image_eq_zero_of_notMem_tsupport hj]
      · simp [ηFun, Set.indicator_of_mem hzU, image_eq_zero_of_notMem_tsupport hi]
    · exact Set.indicator_of_notMem hzU _
  have hη_cs : HasCompactSupport ηFun := HasCompactSupport.intro hK_comp hη_zero
  have hη_U : tsupport ηFun ⊆ U :=
    (closure_minimal (fun _ hz ↦ by by_contra hm; exact hz (hη_zero _ hm)) hK_comp.isClosed).trans
      hK_U
  have hη_cd : ContDiff ℝ ∞ ηFun := by
    have hsymm : ContMDiffOn (𝓡 n) (𝓡 n) ∞ ej.symm U := by
      have h1 : ContMDiffOn (𝓡 n) (𝓡 n) ∞ ej.symm ej.target := by
        simpa [extChartAt] using
          contMDiffOn_extChartAt_symm (I := 𝓡 n) (n := ∞) (atlas.bdryCov.center j)
      exact h1.mono inter_subset_left
    have hon : ContDiffOn ℝ ∞ ηFun U := by
      have hc1 : ContDiffOn ℝ ∞ (fun z ↦ atlas.bdryCov.cutoff j (ej.symm z)) U :=
        contMDiffOn_iff_contDiffOn.mp ((atlas.bdryCov.cutoff j).contMDiff.comp_contMDiffOn hsymm)
      have hc2 : ContDiffOn ℝ ∞ (fun z ↦ atlas.bdryCov.cutoff i (ej.symm z)) U :=
        contMDiffOn_iff_contDiffOn.mp ((atlas.bdryCov.cutoff i).contMDiff.comp_contMDiffOn hsymm)
      have hd1 : ContDiffOn ℝ ∞ (fun z ↦ √(closedChartDensity atlas.bdryCov j z)) U :=
        (contDiffOn_sqrt_closedChartDensity atlas.bdryCov j).mono inter_subset_left
      have hd2 : ContDiffOn ℝ ∞ (fun z ↦ (√(closedChartDensity atlas.bdryCov i (Φ z)))⁻¹) U :=
        ((contDiffOn_inv_sqrt_closedChartDensity atlas.bdryCov i).mono
          inter_subset_left).comp hΦ hΦ_maps
      exact (Complex.ofRealCLM.contDiff.comp_contDiffOn
        (((hc1.mul hc2).mul hd1).mul hd2)).congr fun z hz ↦ Set.indicator_of_mem hz _
    refine contDiff_iff_contDiffAt.mpr fun z ↦ ?_
    by_cases hz : z ∈ U
    · exact hon.contDiffAt (hU.mem_nhds hz)
    · exact contDiffAt_const.congr_of_eventuallyEq
        (Filter.eventually_of_mem (hK_comp.isClosed.isOpen_compl.mem_nhds fun hm ↦ hz (hK_U hm))
          fun _ hw ↦ hη_zero _ hw)
  let η : 𝓢(TauCeti.CoordinateSpace n, ℂ) := hη_cs.toSchwartzMap hη_cd
  have hη_coe : (η : TauCeti.CoordinateSpace n → ℂ) = ηFun :=
    funext (HasCompactSupport.toSchwartzMap_toFun hη_cs hη_cd)
  have hη_cs' : HasCompactSupport (η : TauCeti.CoordinateSpace n → ℂ) := hη_coe ▸ hη_cs
  have hη_U' : tsupport (η : TauCeti.CoordinateSpace n → ℂ) ⊆ U := hη_coe ▸ hη_U
  let radC : ℝ → ℂ := fun x ↦ ((radCutVal0 c (Real.exp x) : ℝ) : ℂ)
  obtain ⟨hrad_sm, hrad_bd⟩ := bounded_derivs_radCutVal0_exp c
  obtain ⟨hrad2_sm, hrad2_bd⟩ := bounded_derivs_mul hrad_sm hrad_sm hrad_bd hrad_bd
  obtain ⟨hradP_sm, hradP_bd⟩ := bounded_derivs_comp_head (n := n) hrad2_sm hrad2_bd
  have htg := hasTemperateGrowth_of_bounded_derivs hradP_sm hradP_bd
  let T := smulBoundedCLM r (fun p : TauCeti.CoordinateSpace (n + 1) ↦
      radC (p 0) * radC (p 0)) ∘L compCylDiffeoCLM r hU hΦ η hη_cs' hη_U'
  refine ⟨T, fun w hw ↦ ?_⟩
  dsimp only [T]
  rw [ContinuousLinearMap.comp_apply,
    compCylDiffeoCLM_toBessel r hU hV hΦ hΨ hΦ_maps hΨ_maps hΨΦ hΦΨ η hη_cs' hη_U' w,
    smulBoundedCLM_toBessel r hradP_sm hradP_bd]
  congr 1
  ext p
  rw [SchwartzMap.smulLeftCLM_apply_apply htg, smul_eq_mul, cylPullbackSchwartz_apply,
    bCollarLocSchwartz_apply]
  change ((radCutVal0 c (Real.exp (p 0)) : ℂ) * (radCutVal0 c (Real.exp (p 0)) : ℂ)) *
      U.indicator (fun y ↦ η y * w (consCoord (p 0) (Φ y))) (tailCoord p) = _
  by_cases hlt : p 0 < Real.log c.eps
  · by_cases htU : tailCoord p ∈ U
    · have hpj : p ∈ collarLogOpen c atlas j := ⟨hlt, htU.1⟩
      have hsrc_j := collarRawParam_mem_collarChartSource atlas j hpj
      have hcol : collarRawParam atlas j p ∈ (c.collarOpens : Set X) := hsrc_j.2.choose
      have hrho : ρ (collarRawParam atlas j p) = Real.exp (p 0) :=
        rho_collarRawParam atlas j hlt
      have hbp : collarBdryProj c ⟨collarRawParam atlas j p, hcol⟩ = ej.symm (tailCoord p) := by
        have ht : Real.exp (p 0) ∈ Set.Ico (0 : ℝ) c.eps :=
          ⟨(Real.exp_pos _).le, by
            calc Real.exp (p 0) < Real.exp (Real.log c.eps) := Real.exp_lt_exp.mpr hlt
              _ = c.eps := Real.exp_log c.eps_pos⟩
        have hsub : (⟨collarRawParam atlas j p, hcol⟩ : c.collarOpens) =
            ⟨collarParam c (ej.symm (tailCoord p)) ht, collarParam_mem_collarOpens c _ ht⟩ :=
          Subtype.ext (collarRawParam_of_lt atlas j hlt)
        rw [hsub]
        exact collarBdryProj_collarParam c _ ht
      have hsrc_i : collarRawParam atlas j p ∈ collarChartSource atlas i :=
        ⟨by rw [hrho]; exact Real.exp_pos _, hcol, by rw [hbp]; exact htU.2⟩
      have hcoord_i : collarLogCoord atlas i (collarRawParam atlas j p) =
          consCoord (p 0) (Φ (tailCoord p)) := by
        rw [collarLogCoord_of_mem atlas i hcol, hrho, Real.log_exp, hbp]
        rfl
      have hΦ_inv : (chartAt (EuclideanSpace ℝ (Fin n)) (atlas.bdryCov.center i)).symm
          (Φ (tailCoord p)) = ej.symm (tailCoord p) := ei.left_inv htU.2
      rw [Set.indicator_of_mem htU, bCollarLocFun_apply_of_mem atlas j ℓ _ hpj,
        bCollarReconSmooth_apply, bCollarReconFunVal_apply_of_mem atlas i ℓ w hsrc_i,
        hcoord_i, consCoord_zero, tailCoord_consCoord, radCut0_apply, hrho,
        hΦ_inv, hη_coe]
      have hexp : (Real.exp (-ℓ * p 0) : ℂ) * (Real.exp (ℓ * p 0) : ℂ) = 1 := by
        rw [← Complex.ofReal_mul, ← Real.exp_add]; ring_nf; simp
      simp only [ηFun, Set.indicator_of_mem htU, Complex.ofReal_mul, Complex.ofReal_inv, ej]
      rw [← one_mul (_ * _ * _), ← hexp]
      ring
    · rw [Set.indicator_of_notMem htU, mul_zero]
      by_cases hpj : p ∈ collarLogOpen c atlas j
      · have hsrc_j := collarRawParam_mem_collarChartSource atlas j hpj
        have hcol : collarRawParam atlas j p ∈ (c.collarOpens : Set X) := hsrc_j.2.choose
        have hbp : collarBdryProj c ⟨collarRawParam atlas j p, hcol⟩ = ej.symm (tailCoord p) := by
          have ht : Real.exp (p 0) ∈ Set.Ico (0 : ℝ) c.eps :=
            ⟨(Real.exp_pos _).le, by
              calc Real.exp (p 0) < Real.exp (Real.log c.eps) := Real.exp_lt_exp.mpr hlt
                _ = c.eps := Real.exp_log c.eps_pos⟩
          have hsub : (⟨collarRawParam atlas j p, hcol⟩ : c.collarOpens) =
              ⟨collarParam c (ej.symm (tailCoord p)) ht, collarParam_mem_collarOpens c _ ht⟩ :=
            Subtype.ext (collarRawParam_of_lt atlas j hlt)
          rw [hsub]
          exact collarBdryProj_collarParam c _ ht
        have hni : collarRawParam atlas j p ∉ collarChartSource atlas i := fun hsi ↦ by
          have hy := hsi.2.choose_spec
          rw [hbp] at hy
          exact htU ⟨hpj.2, hy⟩
        rw [bCollarLocFun_apply_of_mem atlas j ℓ _ hpj, bCollarReconSmooth_apply,
          bCollarReconFunVal_apply_of_notMem atlas i ℓ w hni, mul_zero]
      · rw [bCollarLocFun_apply_of_notMem atlas j ℓ _ hpj]
  · have hge5 : c.eps / 5 ≤ Real.exp (p 0) := by
      have hge : c.eps ≤ Real.exp (p 0) := by
        calc c.eps = Real.exp (Real.log c.eps) := (Real.exp_log c.eps_pos).symm
          _ ≤ Real.exp (p 0) := Real.exp_le_exp.mpr (le_of_not_gt hlt)
      linarith [c.eps_pos]
    have hrad0 : (radCutVal0 c (Real.exp (p 0)) : ℂ) = 0 := by
      simp [radCutVal0_eq_zero_of_le c hge5]
    rw [hrad0, zero_mul, zero_mul,
      bCollarLocFun_apply_of_notMem atlas j ℓ _ fun hm ↦ hlt hm.1]

/-- Boundedness of every chart-to-chart transition operator $L_k \circ R_l$ on
$H^r(\mathbb{R}^{n+1}, \mathbb{C})$. -/
lemma exists_bChartLoc_recon_CLM (hρ : IsSmoothBoundaryDefFun ρ) {c : RhoCollar ρ}
    (atlas : BChartAtlas c) (r ℓ : ℝ) (k l : BChartIdx atlas) :
    ∃ T : H^{r}(TauCeti.CoordinateSpace (n + 1), ℂ) →L[ℂ]
        H^{r}(TauCeti.CoordinateSpace (n + 1), ℂ),
      ∀ (w : 𝓢(TauCeti.CoordinateSpace (n + 1), ℂ)) (hw : HasCompactSupport w),
        T (SchwartzMap.toBesselPotentialSpaceCLM r 2 w) =
          SchwartzMap.toBesselPotentialSpaceCLM r 2
            (bChartLocSchwartz hρ atlas ℓ k (bChartReconSmooth atlas ℓ l w hw)) := by
  cases k with
  | inl b =>
    cases l with
    | inl a =>
      obtain ⟨T, hT⟩ := exists_bLoc_recon_int_int hρ atlas r b a
      exact ⟨T, fun w _ ↦ hT w⟩
    | inr i => exact exists_bLoc_recon_int_collar hρ atlas r ℓ b i
  | inr j =>
    cases l with
    | inl a =>
      obtain ⟨T, hT⟩ := exists_bLoc_recon_collar_int hρ atlas r ℓ j a
      exact ⟨T, fun w _ ↦ hT w⟩
    | inr i => exact exists_bLoc_recon_collar_collar hρ atlas r ℓ j i

/-- Ambient global reconstruction operator on `BAmbient atlas r`. -/
def bReconAmbientCLM (hρ : IsSmoothBoundaryDefFun ρ) {c : RhoCollar ρ}
    (atlas : BChartAtlas c) (r ℓ : ℝ) : BAmbient atlas r →L[ℂ] BAmbient atlas r :=
  ∑ k : BChartIdx atlas, ∑ l : BChartIdx atlas,
    piLpSingleCLM (fun _ : BChartIdx atlas ↦ H^{r}(TauCeti.CoordinateSpace (n + 1), ℂ)) k ∘L
      (exists_bChartLoc_recon_CLM hρ atlas r ℓ k l).choose ∘L
      PiLp.proj (𝕜 := ℂ) 2
        (fun _ : BChartIdx atlas ↦ H^{r}(TauCeti.CoordinateSpace (n + 1), ℂ)) l

lemma bReconAmbientCLM_toBessel (hρ : IsSmoothBoundaryDefFun ρ) {c : RhoCollar ρ}
    (atlas : BChartAtlas c) (r ℓ : ℝ)
    (w : BChartIdx atlas → {f : 𝓢(TauCeti.CoordinateSpace (n + 1), ℂ) //
      HasCompactSupport (f : TauCeti.CoordinateSpace (n + 1) → ℂ)}) :
    bReconAmbientCLM hρ atlas r ℓ
        (WithLp.toLp 2 fun l ↦ SchwartzMap.toBesselPotentialSpaceCLM r 2 (w l).1) =
      (embedDotSmoothConst hρ atlas r ℓ
        (∑ l : BChartIdx atlas, bChartReconSmooth atlas ℓ l (w l).1 (w l).2)).val.1 := by
  refine PiLp.ext fun k ↦ ?_
  change (bReconAmbientCLM hρ atlas r ℓ
      (WithLp.toLp 2 fun l ↦ SchwartzMap.toBesselPotentialSpaceCLM r 2 (w l).1)) k =
    SchwartzMap.toBesselPotentialSpaceCLM r 2
      (bChartLocSchwartz hρ atlas ℓ k
        (∑ l : BChartIdx atlas, bChartReconSmooth atlas ℓ l (w l).1 (w l).2))
  simp only [bReconAmbientCLM, FunLike.coe_sum, Finset.sum_apply, WithLp.ofLp_sum,
    ContinuousLinearMap.comp_apply, PiLp.proj_apply, piLpSingleCLM_apply, map_sum]
  rw [Finset.sum_eq_single k]
  · refine Finset.sum_congr rfl fun l _ ↦ ?_
    simp only [↓reduceDIte]
    exact (exists_bChartLoc_recon_CLM hρ atlas r ℓ k l).choose_spec (w l).1 (w l).2
  · intro k' _ hk'; simp [hk'.symm]
  · intro hk; exact (hk (Finset.mem_univ k)).elim

/-- Continuous linear global reconstruction
`BAmbient atlas r →L[ℂ] ConstBSobolevSpace hρ atlas r ℓ`. -/
def bReconCLM (hρ : IsSmoothBoundaryDefFun ρ) {c : RhoCollar ρ}
    (atlas : BChartAtlas c) (r ℓ : ℝ) :
    BAmbient atlas r →L[ℂ] ConstBSobolevSpace hρ atlas r ℓ :=
  (uliftHilbertEquiv.{u} _).symm.toContinuousLinearEquiv.toContinuousLinearMap ∘L
    (bReconAmbientCLM hρ atlas r ℓ).codRestrict (bSobolevSubmodule hρ atlas r ℓ) fun v ↦ by
      have hcl : bReconAmbientCLM hρ atlas r ℓ '' Set.range
          (fun w : BChartIdx atlas → {f : 𝓢(TauCeti.CoordinateSpace (n + 1), ℂ) //
              HasCompactSupport (f : TauCeti.CoordinateSpace (n + 1) → ℂ)} ↦
            (WithLp.toLp 2 fun l ↦ SchwartzMap.toBesselPotentialSpaceCLM r 2 (w l).1 :
              BAmbient atlas r)) ⊆
          (bSobolevSubmodule hρ atlas r ℓ : Set (BAmbient atlas r)) := by
        rintro _ ⟨_, ⟨w, rfl⟩, rfl⟩
        rw [bReconAmbientCLM_toBessel]
        exact (embedDotSmoothConst hρ atlas r ℓ _).val.2
      exact closure_minimal hcl
        (Submodule.isClosed_topologicalClosure (LinearMap.range (bLocAmbient hρ atlas r ℓ)))
        (image_closure_subset_closure_image (bReconAmbientCLM hρ atlas r ℓ).continuous
          ⟨v, denseRange_compactSchwartzTuple atlas r v, rfl⟩)

lemma bReconCLM_toBessel (hρ : IsSmoothBoundaryDefFun ρ) {c : RhoCollar ρ}
    (atlas : BChartAtlas c) (r ℓ : ℝ)
    (w : BChartIdx atlas → {f : 𝓢(TauCeti.CoordinateSpace (n + 1), ℂ) //
      HasCompactSupport (f : TauCeti.CoordinateSpace (n + 1) → ℂ)}) :
    bReconCLM hρ atlas r ℓ
        (WithLp.toLp 2 fun l ↦ SchwartzMap.toBesselPotentialSpaceCLM r 2 (w l).1) =
      embedDotSmoothConst hρ atlas r ℓ
        (∑ l : BChartIdx atlas, bChartReconSmooth atlas ℓ l (w l).1 (w l).2) :=
  ULiftHilbert.ext (Subtype.ext (bReconAmbientCLM_toBessel hρ atlas r ℓ w))

/-- Sesquilinear weighted $\mathrm{b}$-Sobolev duality pairing
$H_{\mathrm{b}}^{-r, -\ell}(X) \times H_{\mathrm{b}}^{r, \ell}(X) \to \mathbb{C}$. -/
def bPairing (hρ : IsSmoothBoundaryDefFun ρ) {c : RhoCollar ρ}
    (atlas : BChartAtlas c) (r ℓ : ℝ)
    (w : ConstBSobolevSpace hρ atlas (-r) (-ℓ)) (u : ConstBSobolevSpace hρ atlas r ℓ) : ℂ :=
  ∑ k : BChartIdx atlas, besselPairing r (w.val.1 k) (u.val.1 k)

/-- Forward duality operator $H_{\mathrm{b}}^{-r, -\ell}(X) \to H_{\mathrm{b}}^{r, \ell}(X)$. -/
def bDualFwd (hρ : IsSmoothBoundaryDefFun ρ) {c : RhoCollar ρ}
    (atlas : BChartAtlas c) (r ℓ : ℝ) :
    ConstBSobolevSpace hρ atlas (-r) (-ℓ) →L[ℂ] ConstBSobolevSpace hρ atlas r ℓ :=
  (uliftHilbertEquiv.{u} _).symm.toContinuousLinearEquiv.toContinuousLinearMap ∘L
    (bSobolevSubmodule hρ atlas r ℓ).orthogonalProjectionOnto ∘L
    (∑ k : BChartIdx atlas,
      piLpSingleCLM (fun _ : BChartIdx atlas ↦ H^{r}(TauCeti.CoordinateSpace (n + 1), ℂ)) k ∘L
        (besselRieszEquiv r).toContinuousLinearEquiv.toContinuousLinearMap ∘L
        PiLp.proj (𝕜 := ℂ) 2
          (fun _ : BChartIdx atlas ↦ H^{-r}(TauCeti.CoordinateSpace (n + 1), ℂ)) k) ∘L
    (bSobolevSubmodule hρ atlas (-r) (-ℓ)).subtypeL ∘L
    (uliftHilbertEquiv.{u} _).toContinuousLinearEquiv.toContinuousLinearMap

lemma inner_bDualFwd (hρ : IsSmoothBoundaryDefFun ρ) {c : RhoCollar ρ}
    (atlas : BChartAtlas c) (r ℓ : ℝ)
    (w : ConstBSobolevSpace hρ atlas (-r) (-ℓ)) (u : ConstBSobolevSpace hρ atlas r ℓ) :
    ⟪bDualFwd hρ atlas r ℓ w, u⟫_ℂ = bPairing hρ atlas r ℓ w u := by
  let v : BAmbient atlas r := WithLp.toLp 2 fun k ↦ besselRieszEquiv r (w.val.1 k)
  have hv_eq : (bDualFwd hρ atlas r ℓ w).val =
      (bSobolevSubmodule hρ atlas r ℓ).orthogonalProjectionOnto v := by
    simp only [bDualFwd, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      LinearIsometryEquiv.coe_toContinuousLinearEquiv, uliftHilbertEquiv_symm_apply,
      uliftHilbertEquiv_apply, Submodule.coe_subtypeL, Submodule.subtype_apply]
    congr 1
    exact sum_piLpSingleCLM_apply
      (T := fun _ : BChartIdx atlas ↦
        (besselRieszEquiv (E := TauCeti.CoordinateSpace (n + 1))
          r).toContinuousLinearEquiv.toContinuousLinearMap)
      w.val.1
  change ⟪(bDualFwd hρ atlas r ℓ w).val, u.val⟫_ℂ = _
  rw [hv_eq, Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right, PiLp.inner_apply]
  exact Finset.sum_congr rfl fun k _ ↦ inner_besselRieszEquiv r (w.val.1 k) (u.val.1 k)

/-- Inverse duality operator $H_{\mathrm{b}}^{r, \ell}(X) \to H_{\mathrm{b}}^{-r, -\ell}(X)$. -/
def bDualInv (hρ : IsSmoothBoundaryDefFun ρ) {c : RhoCollar ρ}
    (atlas : BChartAtlas c) (r ℓ : ℝ) :
    ConstBSobolevSpace hρ atlas r ℓ →L[ℂ] ConstBSobolevSpace hρ atlas (-r) (-ℓ) :=
  bReconCLM hρ atlas (-r) (-ℓ) ∘L
    (∑ k : BChartIdx atlas,
      piLpSingleCLM (fun _ : BChartIdx atlas ↦ H^{-r}(TauCeti.CoordinateSpace (n + 1), ℂ)) k ∘L
        (besselRieszEquiv r).symm.toContinuousLinearEquiv.toContinuousLinearMap ∘L
        PiLp.proj (𝕜 := ℂ) 2
          (fun _ : BChartIdx atlas ↦ H^{r}(TauCeti.CoordinateSpace (n + 1), ℂ)) k) ∘L
    (bSobolevSubmodule hρ atlas r ℓ).subtypeL ∘L
    (uliftHilbertEquiv.{u} _).toContinuousLinearEquiv.toContinuousLinearMap

variable [T2Space X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [IsContinuousRiemannianBundle (Euc n) (fun x : X ↦ TangentSpace (𝓡∂ (n + 1)) x)]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n))
    (fun y : ↥((𝓡∂ (n + 1)).boundary X) ↦ TangentSpace (𝓡 n) y)]

omit [IsManifold (𝓡 n) ∞ ↥((𝓡∂ (n + 1)).boundary X)]
  [IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) ∞ (Euc n)
    (fun x : X ↦ TangentSpace (𝓡∂ (n + 1)) x)]
  [RiemannianBundle (fun y : ↥((𝓡∂ (n + 1)).boundary X) ↦ TangentSpace (𝓡 n) y)]
  [IsContMDiffRiemannianBundle (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun y : ↥((𝓡∂ (n + 1)).boundary X) ↦ TangentSpace (𝓡 n) y)]
  [T2Space X]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n))
    (fun y : ↥((𝓡∂ (n + 1)).boundary X) ↦ TangentSpace (𝓡 n) y)] in
private lemma bInner_sum_right (hρ : IsSmoothBoundaryDefFun ρ) {ι : Type*} (s : Finset ι)
    (g : vanishingToInfiniteOrder ρ) (f : ι → vanishingToInfiniteOrder ρ) :
    bInner hρ g (∑ i ∈ s, f i) = ∑ i ∈ s, bInner hρ g (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty]
    have h0 : bInner hρ g ((0 : ℂ) • (0 : vanishingToInfiniteOrder ρ)) = 0 := by
      rw [bInner_smul_right]; simp
    simpa using h0
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, bInner_add_right hρ, ih]

lemma bPairing_embedDotSmooth (hρ : IsSmoothBoundaryDefFun ρ) {c : RhoCollar ρ}
    (hc : IsCollarProductMetric c (c.eps / 4)) (atlas : BChartAtlas c) (r ℓ : ℝ)
    (u v : vanishingToInfiniteOrder ρ) :
    bPairing hρ atlas r ℓ (embedDotSmoothConst hρ atlas (-r) (-ℓ) u)
      (embedDotSmoothConst hρ atlas r ℓ v) = bInner hρ u v := by
  rw [bPairing, Fintype.sum_sum_type, bInner_eq_sum_integrals hρ hc atlas ℓ u v]
  congr 1
  · exact Finset.sum_congr rfl fun a _ ↦ besselPairing_toBessel r _ _
  · exact Finset.sum_congr rfl fun i _ ↦ besselPairing_toBessel r _ _

private lemma bInner_bChartReconSmooth (hρ : IsSmoothBoundaryDefFun ρ) {c : RhoCollar ρ}
    (hc : IsCollarProductMetric c (c.eps / 4)) (atlas : BChartAtlas c) (ℓ : ℝ)
    (u : vanishingToInfiniteOrder ρ) (l : BChartIdx atlas)
    (w : 𝓢(TauCeti.CoordinateSpace (n + 1), ℂ)) (hw : HasCompactSupport w) :
    bInner hρ u (bChartReconSmooth atlas ℓ l w hw) =
      ∫ p : TauCeti.CoordinateSpace (n + 1),
        starRingEnd ℂ (bChartLocSchwartz hρ atlas (-ℓ) l u p) * w p := by
  cases l with
  | inl a => exact bInner_bIntReconSmooth hρ atlas a u w
  | inr i => exact bInner_bCollarReconSmooth hρ hc atlas i ℓ u w hw

lemma bPairing_recon_left (hρ : IsSmoothBoundaryDefFun ρ) {c : RhoCollar ρ}
    (hc : IsCollarProductMetric c (c.eps / 4)) (atlas : BChartAtlas c) (r ℓ : ℝ)
    (v : BAmbient atlas (-r)) (g : vanishingToInfiniteOrder ρ) :
    bPairing hρ atlas r ℓ (bReconCLM hρ atlas (-r) (-ℓ) v)
      (embedDotSmoothConst hρ atlas r ℓ g) =
      ∑ k : BChartIdx atlas, besselPairing r (v k)
        (SchwartzMap.toBesselPotentialSpaceCLM r 2 (bChartLocSchwartz hρ atlas ℓ k g)) := by
  let F : BChartIdx atlas → Type := fun _ ↦ H^{-r}(TauCeti.CoordinateSpace (n + 1), ℂ)
  have hc1 : Continuous fun z : BAmbient atlas (-r) ↦
      bPairing hρ atlas r ℓ (bReconCLM hρ atlas (-r) (-ℓ) z)
        (embedDotSmoothConst hρ atlas r ℓ g) :=
    continuous_finsetSum _ fun k _ ↦
      (continuous_besselPairing_left r _).comp
        ((((PiLp.proj (𝕜 := ℂ) 2 F k).continuous.comp continuous_subtype_val).comp
          (uliftHilbertEquiv.{u} _).continuous).comp (bReconCLM hρ atlas (-r) (-ℓ)).continuous)
  have hc2 : Continuous fun z : BAmbient atlas (-r) ↦
      ∑ k : BChartIdx atlas, besselPairing r (z k)
        (SchwartzMap.toBesselPotentialSpaceCLM r 2 (bChartLocSchwartz hρ atlas ℓ k g)) :=
    continuous_finsetSum _ fun k _ ↦
      (continuous_besselPairing_left r _).comp (PiLp.proj (𝕜 := ℂ) 2 F k).continuous
  refine congrFun ((denseRange_compactSchwartzTuple atlas (-r)).equalizer hc1 hc2
    (funext fun w ↦ ?_)) v
  dsimp only [Function.comp_apply]
  rw [bReconCLM_toBessel, bPairing_embedDotSmooth hρ hc, ← bInner_conj_symm,
    bInner_sum_right hρ, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [bInner_bChartReconSmooth hρ hc atlas (-ℓ) g k (w k).1 (w k).2, neg_neg,
    besselPairing_toBessel, ← integral_conj]
  refine integral_congr_ae (.of_forall fun p ↦ ?_)
  simp [mul_comm]

lemma bPairing_recon_right (hρ : IsSmoothBoundaryDefFun ρ) {c : RhoCollar ρ}
    (hc : IsCollarProductMetric c (c.eps / 4)) (atlas : BChartAtlas c) (r ℓ : ℝ)
    (w : ConstBSobolevSpace hρ atlas (-r) (-ℓ)) (l : BChartIdx atlas)
    (φ : 𝓢(TauCeti.CoordinateSpace (n + 1), ℂ)) (hφ : HasCompactSupport φ) :
    bPairing hρ atlas r ℓ w (embedDotSmoothConst hρ atlas r ℓ (bChartReconSmooth atlas ℓ l φ hφ)) =
      besselPairing r (w.val.1 l) (SchwartzMap.toBesselPotentialSpaceCLM r 2 φ) := by
  let F : BChartIdx atlas → Type := fun _ ↦ H^{-r}(TauCeti.CoordinateSpace (n + 1), ℂ)
  have hc1 : Continuous fun z : ConstBSobolevSpace hρ atlas (-r) (-ℓ) ↦
      bPairing hρ atlas r ℓ z
        (embedDotSmoothConst hρ atlas r ℓ (bChartReconSmooth atlas ℓ l φ hφ)) :=
    continuous_finsetSum _ fun k _ ↦
      (continuous_besselPairing_left r _).comp
        (((PiLp.proj (𝕜 := ℂ) 2 F k).continuous.comp continuous_subtype_val).comp
          (uliftHilbertEquiv.{u} _).continuous)
  have hc2 : Continuous fun z : ConstBSobolevSpace hρ atlas (-r) (-ℓ) ↦
      besselPairing r (z.val.1 l) (SchwartzMap.toBesselPotentialSpaceCLM r 2 φ) :=
    (continuous_besselPairing_left r _).comp
      (((PiLp.proj (𝕜 := ℂ) 2 F l).continuous.comp continuous_subtype_val).comp
        (uliftHilbertEquiv.{u} _).continuous)
  refine congrFun ((denseRange_embedDotSmoothConst hρ atlas (-r) (-ℓ)).equalizer hc1 hc2
    (funext fun g ↦ ?_)) w
  simp only [Function.comp_apply, bPairing_embedDotSmooth hρ hc,
    bInner_bChartReconSmooth hρ hc atlas ℓ g l φ hφ, embedDotSmoothConst_val_apply]
  exact (besselPairing_toBessel r _ _).symm

lemma bDualFwd_bDualInv (hρ : IsSmoothBoundaryDefFun ρ) {c : RhoCollar ρ}
    (hc : IsCollarProductMetric c (c.eps / 4)) (atlas : BChartAtlas c) (r ℓ : ℝ)
    (u : ConstBSobolevSpace hρ atlas r ℓ) :
    bDualFwd hρ atlas r ℓ (bDualInv hρ atlas r ℓ u) = u := by
  refine ext_inner_right ℂ fun z ↦ ?_
  refine congrFun ((denseRange_embedDotSmoothConst hρ atlas r ℓ).equalizer
    (continuous_const.inner continuous_id) (continuous_const.inner continuous_id)
    (funext fun g ↦ ?_)) z
  simp only [Function.comp_apply, id_eq, inner_bDualFwd]
  let v : BAmbient atlas (-r) := WithLp.toLp 2 fun k ↦ (besselRieszEquiv r).symm (u.val.1 k)
  have hinv : bDualInv hρ atlas r ℓ u = bReconCLM hρ atlas (-r) (-ℓ) v := by
    simp only [bDualInv, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      LinearIsometryEquiv.coe_toContinuousLinearEquiv, uliftHilbertEquiv_apply,
      Submodule.coe_subtypeL, Submodule.subtype_apply]
    congr 1
    exact sum_piLpSingleCLM_apply
      (T := fun _ : BChartIdx atlas ↦
        (besselRieszEquiv (E := TauCeti.CoordinateSpace (n + 1))
          r).symm.toContinuousLinearEquiv.toContinuousLinearMap)
      u.val.1
  rw [hinv, bPairing_recon_left hρ hc atlas r ℓ v g]
  change ∑ k : BChartIdx atlas, besselPairing r ((besselRieszEquiv r).symm (u.val.1 k))
      ((embedDotSmoothConst hρ atlas r ℓ g).val.1 k) =
    ⟪u.val, (embedDotSmoothConst hρ atlas r ℓ g).val⟫_ℂ
  rw [Submodule.coe_inner, PiLp.inner_apply]
  exact Finset.sum_congr rfl fun k _ ↦ besselPairing_symm_toBessel r (u.val.1 k) _

lemma bDualFwd_injective (hρ : IsSmoothBoundaryDefFun ρ) {c : RhoCollar ρ}
    (hc : IsCollarProductMetric c (c.eps / 4)) (atlas : BChartAtlas c) (r ℓ : ℝ) :
    Function.Injective (bDualFwd hρ atlas r ℓ) := by
  intro w₁ w₂ h
  have h0 : bDualFwd hρ atlas r ℓ (w₁ - w₂) = 0 := by rw [map_sub, h, sub_self]
  have hpair : ∀ u : ConstBSobolevSpace hρ atlas r ℓ, bPairing hρ atlas r ℓ (w₁ - w₂) u = 0 :=
    fun u ↦ by rw [← inner_bDualFwd, h0, inner_zero_left]
  apply sub_eq_zero.mp
  apply ULiftHilbert.ext
  apply Subtype.ext
  refine PiLp.ext fun l ↦ ?_
  have hbi : ∀ φ : {f : 𝓢(TauCeti.CoordinateSpace (n + 1), ℂ) //
        HasCompactSupport (f : TauCeti.CoordinateSpace (n + 1) → ℂ)},
      besselPairing r ((w₁ - w₂).val.1 l) (SchwartzMap.toBesselPotentialSpaceCLM r 2 φ.1) = 0 :=
    fun φ ↦ by
      rw [← bPairing_recon_right hρ hc atlas r ℓ (w₁ - w₂) l φ.1 φ.2]
      exact hpair _
  have hriesz : besselRieszEquiv r ((w₁ - w₂).val.1 l) = 0 := by
    refine ext_inner_right ℂ fun z ↦ ?_
    rw [inner_zero_left]
    exact congrFun ((denseRange_compactSupport_toBessel r).equalizer
      (continuous_const.inner continuous_id) continuous_const
      (funext fun φ ↦ by
        simp only [Function.comp_apply, id_eq, inner_besselRieszEquiv, hbi φ])) z
  change (w₁ - w₂).val.1 l = 0
  exact (besselRieszEquiv r).injective (by rw [hriesz, map_zero])

/-- Complex-linear Hilbert-duality equivalence
$I_{r, \ell} : H_{\mathrm{b}}^{-r, -\ell}(X) \simeq_L H_{\mathrm{b}}^{r, \ell}(X)$ realizing
`bPairing hρ atlas r ℓ` through the Hilbert inner product of $H_{\mathrm{b}}^{r, \ell}(X)$. -/
def bDualIntertwiner (hρ : IsSmoothBoundaryDefFun ρ) {c : RhoCollar ρ}
    (hc : IsCollarProductMetric c (c.eps / 4)) (atlas : BChartAtlas c) (r ℓ : ℝ) :
    ConstBSobolevSpace hρ atlas (-r) (-ℓ) ≃L[ℂ] ConstBSobolevSpace hρ atlas r ℓ where
  toLinearMap := (bDualFwd hρ atlas r ℓ).toLinearMap
  invFun := bDualInv hρ atlas r ℓ
  left_inv _ := bDualFwd_injective hρ hc atlas r ℓ (bDualFwd_bDualInv hρ hc atlas r ℓ _)
  right_inv := bDualFwd_bDualInv hρ hc atlas r ℓ
  continuous_toFun := (bDualFwd hρ atlas r ℓ).continuous
  continuous_invFun := (bDualInv hρ atlas r ℓ).continuous

lemma inner_bDualIntertwiner (hρ : IsSmoothBoundaryDefFun ρ) {c : RhoCollar ρ}
    (hc : IsCollarProductMetric c (c.eps / 4)) (atlas : BChartAtlas c) (r ℓ : ℝ)
    (w : ConstBSobolevSpace hρ atlas (-r) (-ℓ)) (u : ConstBSobolevSpace hρ atlas r ℓ) :
    ⟪bDualIntertwiner hρ hc atlas r ℓ w, u⟫_ℂ = bPairing hρ atlas r ℓ w u :=
  inner_bDualFwd hρ atlas r ℓ w u

/-- **Hilbert-Adjoint Intertwining Theorem** on $H_{\mathrm{b}}^{r, \ell}(X)$: if
$T : H_{\mathrm{b}}^{r, \ell}(X) \to H_{\mathrm{b}}^{s, \ell}(X)$ and
$T_{\mathrm{adj}} : H_{\mathrm{b}}^{-s, -\ell}(X) \to H_{\mathrm{b}}^{-r, -\ell}(X)$ extend
formally adjoint operators $L, L^*$ on $\dot{C}^\infty(X; \mathbb{C})$, then
$T^* = I_{r, \ell} \circ T_{\mathrm{adj}} \circ I_{s, \ell}^{-1}$. -/
theorem adjoint_eq_bDualIntertwiner_comp (hρ : IsSmoothBoundaryDefFun ρ) {c : RhoCollar ρ}
    (hc : IsCollarProductMetric c (c.eps / 4)) (atlas : BChartAtlas c) {r s ℓ : ℝ}
    {L Ladj : vanishingToInfiniteOrder ρ →ₗ[ℂ] vanishingToInfiniteOrder ρ}
    (hadj : HasFormalAdjoint (bInner hρ) L Ladj)
    (T : ConstBSobolevSpace hρ atlas r ℓ →L[ℂ] ConstBSobolevSpace hρ atlas s ℓ)
    (Tadj : ConstBSobolevSpace hρ atlas (-s) (-ℓ) →L[ℂ] ConstBSobolevSpace hρ atlas (-r) (-ℓ))
    (hT : ∀ u, T (embedDotSmoothConst hρ atlas r ℓ u) = embedDotSmoothConst hρ atlas s ℓ (L u))
    (hTadj : ∀ v, Tadj (embedDotSmoothConst hρ atlas (-s) (-ℓ) v) =
      embedDotSmoothConst hρ atlas (-r) (-ℓ) (Ladj v)) :
    ContinuousLinearMap.adjoint T =
      (bDualIntertwiner hρ hc atlas r ℓ).toContinuousLinearMap ∘L Tadj ∘L
        (bDualIntertwiner hρ hc atlas s ℓ).symm.toContinuousLinearMap := by
  refine ContinuousLinearMap.ext fun y ↦ ?_
  have hdense_y : DenseRange (fun v : vanishingToInfiniteOrder ρ ↦
      bDualIntertwiner hρ hc atlas s ℓ (embedDotSmoothConst hρ atlas (-s) (-ℓ) v)) :=
    (bDualIntertwiner hρ hc atlas s ℓ).toHomeomorph.surjective.denseRange.comp
      (denseRange_embedDotSmoothConst hρ atlas (-s) (-ℓ))
      (bDualIntertwiner hρ hc atlas s ℓ).continuous
  refine congrFun (hdense_y.equalizer (ContinuousLinearMap.adjoint T).continuous
    ((bDualIntertwiner hρ hc atlas r ℓ).continuous.comp
      (Tadj.continuous.comp (bDualIntertwiner hρ hc atlas s ℓ).symm.continuous))
    (funext fun v ↦ ?_)) y
  refine ext_inner_right ℂ fun x ↦ ?_
  refine congrFun ((denseRange_embedDotSmoothConst hρ atlas r ℓ).equalizer
    (continuous_const.inner continuous_id) (continuous_const.inner continuous_id)
    (funext fun u ↦ ?_)) x
  simp only [Function.comp_apply, id_eq, ContinuousLinearEquiv.symm_apply_apply,
    ContinuousLinearMap.adjoint_inner_left, hT u, hTadj v,
    inner_bDualIntertwiner, bPairing_embedDotSmooth hρ hc]
  exact hadj v u

end TransitionAndDuality

end Microlocal
