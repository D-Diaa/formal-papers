module

public import PaperLib.Analysis.MicrolocalRadialPropagation.CollarPullback

import Mathlib.Analysis.Distribution.SchwartzSpace.CompactSupport
import PaperLib.Analysis.MicrolocalRadialPropagation.CoordDiffOp
import TauCeti.Analysis.Distribution.TemperedDistribution.SmulLeft

/-!
# Smooth Multipliers and Weighted $\mathrm{b}$-Chart Pullbacks

Establishes boundedness of smooth multipliers and weighted chart-pullback operators on Melrose's
constant-order weighted $\mathrm{b}$-Sobolev Hilbert spaces $H_{\mathrm{b}}^{r, \ell}(X)$:

- `Microlocal.sum_sq_bWeights`: quadratic partition of unity formed by `intWeight` and
  `collarWeight`.
- `Microlocal.bSobolevRestrictCLM`: restriction of ambient chart operators to
  `ConstBSobolevSpace`.
- `Microlocal.exists_mulOnVanishing_CLM`: boundedness of smooth multiplication $M_f$ on
  $H_{\mathrm{b}}^{r, \ell}(X)$.
- `Microlocal.exists_compactIntPullback_CLM`, `Microlocal.exists_collarWeightedPullback_CLM`:
  bounded interior and exponentially weighted collar pullback operators used to absorb Leibniz
  remainders of smooth $\mathrm{b}$-vector fields.

## Source correspondence

- `sec:mrp_manifold_pillars`, `thm:mrp_melrose_manifold_b_calculus`: order-$0$ multipliers and
  chart-pullback operators for `BDiffOpExtend`.
-/

@[expose] public section

open scoped ContDiff InnerProductSpace Manifold Topology SchwartzMap LineDeriv BesselPotentialSpace
open Bundle MeasureTheory Set Filter

noncomputable section

open PaperLib.Microlocal

namespace Microlocal
open PaperLib.Analysis.MicrolocalRadialPropagation

universe u

/-! ### Smooth Multipliers and Weighted Chart Pullbacks -/

private lemma contDiff_of_contDiffOn_zero_outside {d : ℕ}
    {U K : Set (TauCeti.CoordinateSpace d)} (hU : IsOpen U) (hK_comp : IsCompact K) (hK_U : K ⊆ U)
    {f : TauCeti.CoordinateSpace d → ℂ} (hon : ContDiffOn ℝ ∞ f U)
    (hzero : ∀ z ∉ K, f z = 0) :
    ContDiff ℝ ∞ f := by
  refine contDiff_iff_contDiffAt.mpr fun z ↦ ?_
  by_cases hz : z ∈ U
  · exact hon.contDiffAt (hU.mem_nhds hz)
  · exact (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
      (Filter.eventually_of_mem (hK_comp.isClosed.isOpen_compl.mem_nhds fun hm ↦ hz (hK_U hm))
        fun _ hw ↦ hzero _ hw)

private lemma exists_smooth_cutoff_pullback_clm {d : ℕ} (r : ℝ)
    {U V : Set (TauCeti.CoordinateSpace d)} (hU : IsOpen U) (hV : IsOpen V)
    {Φ Ψ : TauCeti.CoordinateSpace d → TauCeti.CoordinateSpace d}
    (hΦ : ContDiffOn ℝ ∞ Φ U) (hΨ : ContDiffOn ℝ ∞ Ψ V)
    (hΦ_maps : MapsTo Φ U V) (hΨ_maps : MapsTo Ψ V U)
    (hΨΦ : LeftInvOn Ψ Φ U) (hΦΨ : LeftInvOn Φ Ψ V)
    {K : Set (TauCeti.CoordinateSpace d)} (hK_comp : IsCompact K) (hK_U : K ⊆ U)
    {ηFun : TauCeti.CoordinateSpace d → ℂ} (hη_zero : ∀ z ∉ K, ηFun z = 0)
    (hon : ContDiffOn ℝ ∞ ηFun U) :
    ∃ T : H^{r}(TauCeti.CoordinateSpace d, ℂ) →L[ℂ] H^{r}(TauCeti.CoordinateSpace d, ℂ),
      ∀ w : 𝓢(TauCeti.CoordinateSpace d, ℂ),
        ∃ F : 𝓢(TauCeti.CoordinateSpace d, ℂ),
          (∀ z, F z = U.indicator (fun y ↦ ηFun y * w (Φ y)) z) ∧
          T (SchwartzMap.toBesselPotentialSpaceCLM r 2 w) =
            SchwartzMap.toBesselPotentialSpaceCLM r 2 F := by
  have hη_cs : HasCompactSupport ηFun := HasCompactSupport.intro hK_comp hη_zero
  have hη_U : tsupport ηFun ⊆ U :=
    (closure_minimal (fun _ hz ↦ by by_contra hm; exact hz (hη_zero _ hm))
      hK_comp.isClosed).trans hK_U
  have hη_cd : ContDiff ℝ ∞ ηFun :=
    contDiff_of_contDiffOn_zero_outside hU hK_comp hK_U hon hη_zero
  let η : 𝓢(TauCeti.CoordinateSpace d, ℂ) := hη_cs.toSchwartzMap hη_cd
  have hη_coe : (η : TauCeti.CoordinateSpace d → ℂ) = ηFun :=
    funext (HasCompactSupport.toSchwartzMap_toFun hη_cs hη_cd)
  have hη_cs' : HasCompactSupport (η : TauCeti.CoordinateSpace d → ℂ) := hη_coe ▸ hη_cs
  have hη_U' : tsupport (η : TauCeti.CoordinateSpace d → ℂ) ⊆ U := hη_coe ▸ hη_U
  refine ⟨compLocalDiffeoCLM r hU hΦ η hη_cs' hη_U', fun w ↦
    ⟨pullbackSchwartz hU hΦ η hη_cs' hη_U' w, fun z ↦ ?_,
      compLocalDiffeoCLM_toBessel r hU hV hΦ hΨ hΦ_maps hΨ_maps hΨΦ hΦΨ
        η hη_cs' hη_U' w⟩⟩
  rw [pullbackSchwartz_apply, hη_coe]

section SmoothMultipliersAndPullbacks

variable {n : ℕ} {X : Type u} [TopologicalSpace X]
  [ChartedSpace (EuclideanHalfSpace (n + 1)) X] [IsManifold (𝓡∂ (n + 1)) ∞ X]
  [IsManifold (𝓡 n) ∞ ↥((𝓡∂ (n + 1)).boundary X)]
  {ρ : C^∞⟮𝓡∂ (n + 1), X; ℝ⟯}

/-- Quadratic partition of unity formed by the interior and collar weights of `atlas`. -/
lemma sum_sq_bWeights {c : RhoCollar ρ} (atlas : BChartAtlas c) (x : X) :
    (∑ a : Fin atlas.intCount, (intWeight atlas a x) ^ 2) +
      (∑ i : Fin atlas.bdryCov.count, (collarWeight atlas i x) ^ 2) = 1 := by
  rw [sum_intWeight_sq atlas x]
  by_cases hx : x ∈ (c.collarOpens : Set X)
  · have hcol : ∑ i : Fin atlas.bdryCov.count, (collarWeight atlas i x) ^ 2 =
        (radCut0 c x) ^ 2 := by
      simp only [collarWeight_apply_of_mem atlas _ hx, mul_pow, ← Finset.mul_sum,
        atlas.bdryCov.sum_cutoff_sq, mul_one]
    rw [hcol, add_comm]
    exact radCut0_sq_add_radCut1_sq c x
  · have hrad0 : radCut0 c x = 0 := by
      have hge : c.eps / 5 ≤ ρ x := by
        have hnot : ¬ ρ x < c.eps := by
          intro hlt; exact hx (by rw [c.collarOpens_eq]; exact hlt)
        linarith [c.eps_pos]
      rw [radCut0_apply]
      exact radCutVal0_eq_zero_of_le c hge
    have hcol : ∑ i : Fin atlas.bdryCov.count, (collarWeight atlas i x) ^ 2 = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by rw [collarWeight_apply_of_notMem atlas i hx]; ring
    rw [hcol, add_zero]
    have hsum := radCut0_sq_add_radCut1_sq c x
    rw [hrad0] at hsum
    linarith

variable [CompactSpace X]
  [RiemannianBundle (fun x : X ↦ TangentSpace (𝓡∂ (n + 1)) x)]
  [IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) ∞ (Euc n)
    (fun x : X ↦ TangentSpace (𝓡∂ (n + 1)) x)]
  [RiemannianBundle (fun y : ↥((𝓡∂ (n + 1)).boundary X) ↦ TangentSpace (𝓡 n) y)]
  [IsContMDiffRiemannianBundle (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun y : ↥((𝓡∂ (n + 1)).boundary X) ↦ TangentSpace (𝓡 n) y)]

/-- Restrict an ambient chart operator `TAmb` agreeing with `L` on `bLocAmbient` to a bounded
operator between constant-order weighted $\mathrm{b}$-Sobolev spaces. -/
def bSobolevRestrictCLM (hρ : IsSmoothBoundaryDefFun ρ) {c : RhoCollar ρ}
    (atlas : BChartAtlas c) {r₁ r₂ ℓ : ℝ}
    (L : vanishingToInfiniteOrder ρ →ₗ[ℂ] vanishingToInfiniteOrder ρ)
    (TAmb : BAmbient atlas r₁ →L[ℂ] BAmbient atlas r₂)
    (hT : ∀ u : vanishingToInfiniteOrder ρ,
      TAmb (bLocAmbient hρ atlas r₁ ℓ u) = bLocAmbient hρ atlas r₂ ℓ (L u)) :
    ConstBSobolevSpace hρ atlas r₁ ℓ →L[ℂ] ConstBSobolevSpace hρ atlas r₂ ℓ :=
  (uliftHilbertEquiv.{u} _).symm.toContinuousLinearEquiv.toContinuousLinearMap ∘L
    ((TAmb ∘L (bSobolevSubmodule hρ atlas r₁ ℓ).subtypeL).codRestrict
      (bSobolevSubmodule hρ atlas r₂ ℓ) fun v ↦ by
        have hcl :
            TAmb '' (LinearMap.range (bLocAmbient hρ atlas r₁ ℓ) :
              Set (BAmbient atlas r₁)) ⊆
              (bSobolevSubmodule hρ atlas r₂ ℓ : Set (BAmbient atlas r₂)) := by
          rintro _ ⟨_, ⟨u, rfl⟩, rfl⟩
          rw [hT u]
          exact subset_closure ⟨L u, rfl⟩
        exact closure_minimal hcl
          (Submodule.isClosed_topologicalClosure (LinearMap.range (bLocAmbient hρ atlas r₂ ℓ)))
          (image_closure_subset_closure_image TAmb.continuous ⟨v.1, v.2, rfl⟩)) ∘L
    (uliftHilbertEquiv.{u} _).toContinuousLinearEquiv.toContinuousLinearMap

lemma bSobolevRestrictCLM_embedDotSmooth (hρ : IsSmoothBoundaryDefFun ρ) {c : RhoCollar ρ}
    (atlas : BChartAtlas c) {r₁ r₂ ℓ : ℝ}
    (L : vanishingToInfiniteOrder ρ →ₗ[ℂ] vanishingToInfiniteOrder ρ)
    (TAmb : BAmbient atlas r₁ →L[ℂ] BAmbient atlas r₂)
    (hT : ∀ u : vanishingToInfiniteOrder ρ,
      TAmb (bLocAmbient hρ atlas r₁ ℓ u) = bLocAmbient hρ atlas r₂ ℓ (L u))
    (u : vanishingToInfiniteOrder ρ) :
    bSobolevRestrictCLM hρ atlas L TAmb hT (embedDotSmoothConst hρ atlas r₁ ℓ u) =
      embedDotSmoothConst hρ atlas r₂ ℓ (L u) :=
  ULiftHilbert.ext (Subtype.ext (hT u))

/-- Boundedness of smooth multiplication $M_f$ on $H_{\mathrm{b}}^{r, \ell}(X)$. -/
theorem exists_mulOnVanishing_CLM (hρ : IsSmoothBoundaryDefFun ρ) {c : RhoCollar ρ}
    (atlas : BChartAtlas c) (r ℓ : ℝ) (f : C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯) :
    ∃ T : ConstBSobolevSpace hρ atlas r ℓ →L[ℂ] ConstBSobolevSpace hρ atlas r ℓ,
      ∀ u : vanishingToInfiniteOrder ρ,
        T (embedDotSmoothConst hρ atlas r ℓ u) =
          embedDotSmoothConst hρ atlas r ℓ (mulOnVanishing ρ f u) := by
  have hint : ∀ a : Fin atlas.intCount,
      ∃ T : H^{r}(TauCeti.CoordinateSpace (n + 1), ℂ) →L[ℂ]
          H^{r}(TauCeti.CoordinateSpace (n + 1), ℂ),
        ∀ u : vanishingToInfiniteOrder ρ,
          T (SchwartzMap.toBesselPotentialSpaceCLM r 2 (bIntLocSchwartz hρ atlas a u)) =
            SchwartzMap.toBesselPotentialSpaceCLM r 2
              (bIntLocSchwartz hρ atlas a (mulOnVanishing ρ f u)) := fun a ↦ by
    let ea := extChartAt (𝓡∂ (n + 1)) (atlas.intCenter a)
    let U := intChartOpen ρ (atlas.intCenter a)
    obtain ⟨χ, hχ_cs, hχ_sub, hχ_1⟩ := exists_complex_schwartz_cutoff_between
      (isCompact_intChartCompact atlas a) (isOpen_intChartOpen hρ (atlas.intCenter a))
      (intChartCompact_subset_open atlas a)
    let φFun : TauCeti.CoordinateSpace (n + 1) → ℂ :=
      U.indicator fun z ↦ χ z * f (ea.symm z)
    have hφ_zero :
        ∀ z ∉ tsupport (χ : TauCeti.CoordinateSpace (n + 1) → ℂ), φFun z = 0 :=
      fun z hz ↦ by
        by_cases hzU : z ∈ U
        · dsimp only [φFun]
          rw [Set.indicator_of_mem hzU, image_eq_zero_of_notMem_tsupport hz, zero_mul]
        · exact Set.indicator_of_notMem hzU _
    have hφ_cs : HasCompactSupport φFun := HasCompactSupport.intro hχ_cs hφ_zero
    have hon : ContDiffOn ℝ ∞ φFun U :=
      (χ.smooth'.contDiffOn.mul (contMDiffOn_iff_contDiffOn.mp
        (f.contMDiff.comp_contMDiffOn (contMDiffOn_extChartAt_symm_intChartOpen _)))).congr
        fun z hz ↦ Set.indicator_of_mem hz _
    have hφ_cd : ContDiff ℝ ∞ φFun :=
      contDiff_of_contDiffOn_zero_outside (isOpen_intChartOpen hρ _) hχ_cs hχ_sub hon hφ_zero
    let φ : 𝓢(TauCeti.CoordinateSpace (n + 1), ℂ) := hφ_cs.toSchwartzMap hφ_cd
    refine ⟨BesselPotentialSpace.smulLeftCLM r φ, fun u ↦ ?_⟩
    apply BesselPotentialSpace.ext
    rw [BesselPotentialSpace.toDistr_smulLeftCLM,
      SchwartzMap.toDistr_toBesselPotentialSpaceCLM,
      SchwartzMap.toDistr_toBesselPotentialSpaceCLM,
      TemperedDistribution.smulLeftCLM_toTemperedDistributionCLM_eq]
    congr 1
    ext z
    rw [SchwartzMap.smulLeftCLM_apply_apply φ.hasTemperateGrowth, smul_eq_mul,
      bIntLocSchwartz_apply, bIntLocSchwartz_apply]
    change φFun z * bIntLocFun atlas a u z = bIntLocFun atlas a (mulOnVanishing ρ f u) z
    by_cases hz : z ∈ intChartCompact atlas a
    · have hzU := intChartCompact_subset_open atlas a hz
      dsimp only [φFun, U, ea]
      rw [Set.indicator_of_mem hzU, bIntLocFun_apply_of_mem atlas a u hzU,
        bIntLocFun_apply_of_mem atlas a (mulOnVanishing ρ f u) hzU,
        hχ_1.self_of_nhdsSet z hz, one_mul]
      change f _ * (_ * u.1 _) = _ * (f _ * u.1 _)
      ring
    · rw [bIntLocFun_eq_zero_of_notMem atlas a u hz,
        bIntLocFun_eq_zero_of_notMem atlas a (mulOnVanishing ρ f u) hz, mul_zero]
  have hcol : ∀ i : Fin atlas.bdryCov.count,
      ∃ T : H^{r}(TauCeti.CoordinateSpace (n + 1), ℂ) →L[ℂ]
          H^{r}(TauCeti.CoordinateSpace (n + 1), ℂ),
        ∀ u : vanishingToInfiniteOrder ρ,
          T (SchwartzMap.toBesselPotentialSpaceCLM r 2 (bCollarLocSchwartz hρ atlas i ℓ u)) =
            SchwartzMap.toBesselPotentialSpaceCLM r 2
              (bCollarLocSchwartz hρ atlas i ℓ (mulOnVanishing ρ f u)) := fun i ↦ by
    have _ : CompactSpace ↥((𝓡∂ (n + 1)).boundary X) := compactSpace_boundary hρ
    let ei := chartAt (EuclideanSpace ℝ (Fin n)) (atlas.bdryCov.center i)
    obtain ⟨η, hη_cs, hη_sub, hη_1⟩ := exists_complex_schwartz_cutoff_between
      (isCompact_closedChartCompact atlas.bdryCov i) ei.open_target
      (closedChartCompact_subset_target atlas.bdryCov i)
    let F : ℝ × TauCeti.CoordinateSpace n → ℂ := fun q ↦
      let _ := Classical.dec (q.2 ∈ ei.target)
      if _ : q.2 ∈ ei.target then
        if ht : q.1 ∈ Ico (0 : ℝ) c.eps then
          η q.2 * f (collarParam c (ei.symm q.2) ht)
        else 0
      else 0
    have hF_cd : ContDiffOn ℝ ∞ F (Icc (0 : ℝ) (c.eps / 4) ×ˢ univ) :=
      contDiffOn_collar_smooth atlas i f η hη_cs hη_sub
    have hF_zero : ∀ q : ℝ × TauCeti.CoordinateSpace n,
        q.2 ∉ tsupport (η : TauCeti.CoordinateSpace n → ℂ) → F q = 0 := fun q hq ↦ by
      dsimp only [F]
      by_cases hzt : q.2 ∈ ei.target
      · rw [dite_eq_left hzt]
        by_cases htm : q.1 ∈ Ico (0 : ℝ) c.eps
        · rw [dite_eq_left htm, image_eq_zero_of_notMem_tsupport hq, zero_mul]
        · exact dite_eq_right htm
      · exact dite_eq_right hzt
    let g : TauCeti.CoordinateSpace (n + 1) → ℂ :=
      fun p ↦ collarRadCut c (p 0) * F (Real.exp (p 0), tailCoord p)
    obtain ⟨hg_cd, hg_bd⟩ := bounded_derivs_collarPullback_of_contDiffOn c hη_cs hF_cd hF_zero
      (contDiff_collarRadCut c) (bounded_derivs_collarRadCut c)
      (log_two_ninths_lt_log_div_four c) (fun x hx ↦ collarRadCut_eq_zero_of_ge c hx)
    have htg := hasTemperateGrowth_of_bounded_derivs hg_cd hg_bd
    refine ⟨smulBoundedCLM r g, fun u ↦ ?_⟩
    rw [smulBoundedCLM_toBessel r hg_cd hg_bd]
    congr 1
    ext p
    rw [SchwartzMap.smulLeftCLM_apply_apply htg, smul_eq_mul, bCollarLocSchwartz_apply,
      bCollarLocSchwartz_apply]
    by_cases hp0 : p 0 ≤ Real.log (c.eps / 5)
    · by_cases hpt : tailCoord p ∈ closedChartCompact atlas.bdryCov i
      · have hlt : p 0 < Real.log c.eps :=
          lt_of_le_of_lt hp0 (Real.log_lt_log (by linarith [c.eps_pos]) (by linarith [c.eps_pos]))
        have hzt : tailCoord p ∈ ei.target :=
          closedChartCompact_subset_target atlas.bdryCov i hpt
        have hmem : p ∈ collarLogOpen c atlas i := ⟨hlt, hzt⟩
        have htm : Real.exp (p 0) ∈ Ico (0 : ℝ) c.eps :=
          ⟨(Real.exp_pos _).le, by
            calc Real.exp (p 0) < Real.exp (Real.log c.eps) := Real.exp_lt_exp.mpr hlt
              _ = c.eps := Real.exp_log c.eps_pos⟩
        have hg_val : g p = f (collarRawParam atlas i p) := by
          dsimp only [g, F]
          rw [collarRadCut_eq_one_of_le c hp0, one_mul, dite_eq_left hzt, dite_eq_left htm,
            hη_1.self_of_nhdsSet _ hpt, one_mul, collarRawParam_of_lt atlas i hlt]
        change g p * _ = _
        rw [hg_val, bCollarLocFun_apply_of_mem atlas i ℓ u hmem,
          bCollarLocFun_apply_of_mem atlas i ℓ (mulOnVanishing ρ f u) hmem]
        change f _ * (_ * u.1 _) = _ * (f _ * u.1 _)
        ring
      · rw [bCollarLocFun_eq_zero_of_tail_notMem atlas i ℓ u hpt,
          bCollarLocFun_eq_zero_of_tail_notMem atlas i ℓ (mulOnVanishing ρ f u) hpt, mul_zero]
    · have hge : Real.log (c.eps / 5) ≤ p 0 := le_of_not_ge hp0
      rw [bCollarLocFun_eq_zero_of_ge atlas i ℓ u hge,
        bCollarLocFun_eq_zero_of_ge atlas i ℓ (mulOnVanishing ρ f u) hge, mul_zero]
  choose TInt hTInt using hint
  choose TCol hTCol using hcol
  let TAmb : BAmbient atlas r →L[ℂ] BAmbient atlas r :=
    ∑ k : BChartIdx atlas,
      piLpSingleCLM (fun _ : BChartIdx atlas ↦ H^{r}(TauCeti.CoordinateSpace (n + 1), ℂ)) k ∘L
        (match k with | .inl a => TInt a | .inr i => TCol i) ∘L
        PiLp.proj (𝕜 := ℂ) 2
          (fun _ : BChartIdx atlas ↦ H^{r}(TauCeti.CoordinateSpace (n + 1), ℂ)) k
  have hTAmb : ∀ u : vanishingToInfiniteOrder ρ,
      TAmb (bLocAmbient hρ atlas r ℓ u) =
        bLocAmbient hρ atlas r ℓ (mulOnVanishing ρ f u) := fun u ↦ by
    let F : BChartIdx atlas → Type := fun _ ↦ H^{r}(TauCeti.CoordinateSpace (n + 1), ℂ)
    have hsum := sum_piLpSingleCLM_apply (E := F) (F := F)
      (T := fun k : BChartIdx atlas ↦ match k with | .inl a => TInt a | .inr i => TCol i)
      (bLocAmbient hρ atlas r ℓ u)
    refine PiLp.ext fun k ↦ ?_
    have hk := congrArg (fun w : BAmbient atlas r ↦ w k) hsum
    dsimp only [TAmb]
    rw [hk]
    cases k with
    | inl a => exact hTInt a u
    | inr i => exact hTCol i u
  exact ⟨bSobolevRestrictCLM hρ atlas (mulOnVanishing ρ f) TAmb hTAmb,
    bSobolevRestrictCLM_embedDotSmooth hρ atlas (mulOnVanishing ρ f) TAmb hTAmb⟩

/-- Bounded pullback to interior chart `a` for any smooth compactly supported weight `α` in
`intChartOpen ρ (atlas.intCenter a)`. -/
lemma exists_compactIntPullback_CLM (hρ : IsSmoothBoundaryDefFun ρ) {c : RhoCollar ρ}
    (atlas : BChartAtlas c) (r ℓ : ℝ) (a : Fin atlas.intCount)
    {K : Set (TauCeti.CoordinateSpace (n + 1))} (hK_comp : IsCompact K)
    (hK_sub : K ⊆ intChartOpen ρ (atlas.intCenter a))
    {α : TauCeti.CoordinateSpace (n + 1) → ℂ}
    (hα_cd : ContDiffOn ℝ ∞ α (intChartOpen ρ (atlas.intCenter a)))
    (hα_zero : ∀ z ∉ K, α z = 0) :
    ∃ T : ConstBSobolevSpace hρ atlas r ℓ →L[ℂ]
        H^{r}(TauCeti.CoordinateSpace (n + 1), ℂ),
      ∀ (u : vanishingToInfiniteOrder ρ) (F : 𝓢(TauCeti.CoordinateSpace (n + 1), ℂ)),
        (∀ z, (intChartOpen ρ (atlas.intCenter a)).indicator
            (fun y ↦ α y * u.1 ((extChartAt (𝓡∂ (n + 1)) (atlas.intCenter a)).symm y)) z =
              F z) →
        T (embedDotSmoothConst hρ atlas r ℓ u) =
          SchwartzMap.toBesselPotentialSpaceCLM r 2 F := by
  let ea := extChartAt (𝓡∂ (n + 1)) (atlas.intCenter a)
  let Sa : Set X :=
    (chartAt (EuclideanHalfSpace (n + 1)) (atlas.intCenter a)).source ∩ {y | 0 < ρ y}
  have hSa : IsOpen Sa :=
    (chartAt _ _).open_source.inter (isOpen_lt continuous_const ρ.contMDiff.continuous)
  let KX : Set X := ea.symm '' K
  have hKX_comp : IsCompact KX :=
    hK_comp.image_of_continuousOn
      ((contMDiffOn_extChartAt_symm_intChartOpen (ρ := ρ) _).continuousOn.mono hK_sub)
  have hKX_Sa : KX ⊆ Sa := by
    rintro _ ⟨z, hzK, rfl⟩
    exact symm_mem_intSource_of_mem_intChartOpen (hK_sub hzK)
  have hterm_int : ∀ b : Fin atlas.intCount,
      ∃ T : H^{r}(TauCeti.CoordinateSpace (n + 1), ℂ) →L[ℂ]
          H^{r}(TauCeti.CoordinateSpace (n + 1), ℂ),
        ∀ u : vanishingToInfiniteOrder ρ,
          ∃ F : 𝓢(TauCeti.CoordinateSpace (n + 1), ℂ),
            (∀ z, F z = (intChartOpen ρ (atlas.intCenter a)).indicator
              (fun y ↦ α y * (((intWeight atlas b (ea.symm y)) ^ 2 : ℝ) : ℂ) *
                u.1 (ea.symm y)) z) ∧
            T (SchwartzMap.toBesselPotentialSpaceCLM r 2 (bIntLocSchwartz hρ atlas b u)) =
              SchwartzMap.toBesselPotentialSpaceCLM r 2 F := fun b ↦ by
    let eb := extChartAt (𝓡∂ (n + 1)) (atlas.intCenter b)
    let Sb : Set X :=
      (chartAt (EuclideanHalfSpace (n + 1)) (atlas.intCenter b)).source ∩ {y | 0 < ρ y}
    have hSb : IsOpen Sb :=
      (chartAt _ _).open_source.inter (isOpen_lt continuous_const ρ.contMDiff.continuous)
    let U : Set (TauCeti.CoordinateSpace (n + 1)) :=
      intChartOpen ρ (atlas.intCenter a) ∩ ea.symm ⁻¹' Sb
    let V : Set (TauCeti.CoordinateSpace (n + 1)) :=
      intChartOpen ρ (atlas.intCenter b) ∩ eb.symm ⁻¹' Sa
    have hU : IsOpen U :=
      (contMDiffOn_extChartAt_symm_intChartOpen (ρ := ρ) _).continuousOn.isOpen_inter_preimage
        (isOpen_intChartOpen hρ _) hSb
    have hV : IsOpen V :=
      (contMDiffOn_extChartAt_symm_intChartOpen (ρ := ρ) _).continuousOn.isOpen_inter_preimage
        (isOpen_intChartOpen hρ _) hSa
    let Φ : TauCeti.CoordinateSpace (n + 1) → TauCeti.CoordinateSpace (n + 1) := eb ∘ ea.symm
    let Ψ : TauCeti.CoordinateSpace (n + 1) → TauCeti.CoordinateSpace (n + 1) := ea ∘ eb.symm
    have hΦ : ContDiffOn ℝ ∞ Φ U := contMDiffOn_iff_contDiffOn.mp <|
      ((contMDiffOn_extChartAt (I := 𝓡∂ (n + 1)) (x := atlas.intCenter b)).mono
        fun _ (hx : _ ∈ Sb) ↦ hx.1).comp
        ((contMDiffOn_extChartAt_symm_intChartOpen (ρ := ρ) _).mono inter_subset_left)
        fun _ hz ↦ hz.2
    have hΨ : ContDiffOn ℝ ∞ Ψ V := contMDiffOn_iff_contDiffOn.mp <|
      ((contMDiffOn_extChartAt (I := 𝓡∂ (n + 1)) (x := atlas.intCenter a)).mono
        fun _ (hx : _ ∈ Sa) ↦ hx.1).comp
        ((contMDiffOn_extChartAt_symm_intChartOpen (ρ := ρ) _).mono inter_subset_left)
        fun _ hz ↦ hz.2
    have hΦ_maps : MapsTo Φ U V := fun z hz ↦
      ⟨⟨ea.symm z, hz.2, rfl⟩, by
        simp only [Set.mem_preimage, Φ, Function.comp_apply,
          eb.left_inv (by rw [extChartAt_source]; exact hz.2.1)]
        exact symm_mem_intSource_of_mem_intChartOpen hz.1⟩
    have hΨ_maps : MapsTo Ψ V U := fun z hz ↦
      ⟨⟨eb.symm z, hz.2, rfl⟩, by
        simp only [Set.mem_preimage, Ψ, Function.comp_apply,
          ea.left_inv (by rw [extChartAt_source]; exact hz.2.1)]
        exact symm_mem_intSource_of_mem_intChartOpen hz.1⟩
    have hΨΦ : LeftInvOn Ψ Φ U := fun z hz ↦ by
      simp only [Ψ, Φ, Function.comp_apply,
        eb.left_inv (by rw [extChartAt_source]; exact hz.2.1),
        ea.right_inv (intChartOpen_subset_target _ hz.1)]
    have hΦΨ : LeftInvOn Φ Ψ V := fun z hz ↦ by
      simp only [Ψ, Φ, Function.comp_apply,
        ea.left_inv (by rw [extChartAt_source]; exact hz.2.1),
        eb.right_inv (intChartOpen_subset_target _ hz.1)]
    let Kb : Set (TauCeti.CoordinateSpace (n + 1)) :=
      ea '' (KX ∩ tsupport (intWeight atlas b : X → ℝ))
    have hKb_comp : IsCompact Kb :=
      (hKX_comp.inter_right (isClosed_tsupport _)).image_of_continuousOn
        ((continuousOn_extChartAt (I := 𝓡∂ (n + 1)) (atlas.intCenter a)).mono fun x hx ↦ by
          rw [extChartAt_source]; exact (hKX_Sa hx.1).1)
    have hKb_U : Kb ⊆ U := by
      rintro _ ⟨x, ⟨⟨z, hzK, rfl⟩, hxb⟩, rfl⟩
      rw [ea.right_inv (intChartOpen_subset_target _ (hK_sub hzK))]
      exact ⟨hK_sub hzK, tsupport_intWeight_subset atlas b hxb⟩
    let ηFun : TauCeti.CoordinateSpace (n + 1) → ℂ := U.indicator fun z ↦
      α z * ((intWeight atlas b (ea.symm z) * (√(intBDensity atlas b (Φ z)))⁻¹ : ℝ) : ℂ)
    have hη_zero : ∀ z ∉ Kb, ηFun z = 0 := fun z hz ↦ by
      by_cases hzU : z ∈ U
      · by_cases hzK : z ∈ K
        · have hnb : ea.symm z ∉ tsupport (intWeight atlas b : X → ℝ) := fun hb ↦
            hz ⟨ea.symm z, ⟨⟨z, hzK, rfl⟩, hb⟩,
              ea.right_inv (intChartOpen_subset_target _ hzU.1)⟩
          dsimp only [ηFun]
          rw [Set.indicator_of_mem hzU, image_eq_zero_of_notMem_tsupport hnb]
          simp
        · simp [ηFun, Set.indicator_of_mem hzU, hα_zero z hzK]
      · exact Set.indicator_of_notMem hzU _
    have hon : ContDiffOn ℝ ∞ ηFun U := by
      have hsymm := (contMDiffOn_extChartAt_symm_intChartOpen (ρ := ρ)
        (atlas.intCenter a)).mono (inter_subset_left (t := ea.symm ⁻¹' Sb))
      have hc : ContDiffOn ℝ ∞ (fun z ↦ intWeight atlas b (ea.symm z)) U :=
        contMDiffOn_iff_contDiffOn.mp ((intWeight atlas b).contMDiff.comp_contMDiffOn hsymm)
      have hd : ContDiffOn ℝ ∞ (fun z ↦ (√(intBDensity atlas b (Φ z)))⁻¹) U :=
        (contDiffOn_inv_sqrt_intBDensity atlas b).comp hΦ fun _ hz ↦ (hΦ_maps hz).1
      exact ((hα_cd.mono inter_subset_left).mul
        (Complex.ofRealCLM.contDiff.comp_contDiffOn (hc.mul hd))).congr
        fun _ hz ↦ Set.indicator_of_mem hz _
    obtain ⟨T, hT⟩ := exists_smooth_cutoff_pullback_clm r hU hV hΦ hΨ
      hΦ_maps hΨ_maps hΨΦ hΦΨ hKb_comp hKb_U hη_zero hon
    refine ⟨T, fun u ↦ ?_⟩
    obtain ⟨F, hF, hTF⟩ := hT (bIntLocSchwartz hρ atlas b u)
    refine ⟨F, fun z ↦ ?_, hTF⟩
    rw [hF z]
    by_cases hzU : z ∈ U
    · have hΦb : Φ z ∈ intChartOpen ρ (atlas.intCenter b) := (hΦ_maps hzU).1
      have hleft : eb.symm (Φ z) = ea.symm z :=
        eb.left_inv (by rw [extChartAt_source]; exact hzU.2.1)
      have hd_ne : (√(intBDensity atlas b (Φ z)) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (intBDensity_pos atlas b hΦb)).ne'
      rw [Set.indicator_of_mem hzU, Set.indicator_of_mem hzU.1, bIntLocSchwartz_apply,
        bIntLocFun_apply_of_mem atlas b u hΦb, hleft]
      simp only [ηFun, Set.indicator_of_mem hzU, Complex.ofReal_mul, Complex.ofReal_inv, sq]
      field_simp [hd_ne]
    · rw [Set.indicator_of_notMem hzU]
      by_cases hza : z ∈ intChartOpen ρ (atlas.intCenter a)
      · have hns : ea.symm z ∉ Sb := fun hs ↦ hzU ⟨hza, hs⟩
        have hnt : ea.symm z ∉ tsupport (intWeight atlas b : X → ℝ) := fun ht ↦
          hns (tsupport_intWeight_subset atlas b ht)
        rw [Set.indicator_of_mem hza, image_eq_zero_of_notMem_tsupport hnt]
        simp
      · rw [Set.indicator_of_notMem hza]
  have hterm_col : ∀ j : Fin atlas.bdryCov.count,
      ∃ T : H^{r}(TauCeti.CoordinateSpace (n + 1), ℂ) →L[ℂ]
          H^{r}(TauCeti.CoordinateSpace (n + 1), ℂ),
        ∀ u : vanishingToInfiniteOrder ρ,
          ∃ F : 𝓢(TauCeti.CoordinateSpace (n + 1), ℂ),
            (∀ z, F z = (intChartOpen ρ (atlas.intCenter a)).indicator
              (fun y ↦ α y * (((collarWeight atlas j (ea.symm y)) ^ 2 : ℝ) : ℂ) *
                u.1 (ea.symm y)) z) ∧
            T (SchwartzMap.toBesselPotentialSpaceCLM r 2 (bCollarLocSchwartz hρ atlas j ℓ u)) =
              SchwartzMap.toBesselPotentialSpaceCLM r 2 F := fun j ↦ by
    let ej := chartAt (EuclideanSpace ℝ (Fin n)) (atlas.bdryCov.center j)
    let U : Set (TauCeti.CoordinateSpace (n + 1)) :=
      intChartOpen ρ (atlas.intCenter a) ∩ ea.symm ⁻¹' collarChartSource atlas j
    let V : Set (TauCeti.CoordinateSpace (n + 1)) :=
      collarLogOpen c atlas j ∩ collarRawParam atlas j ⁻¹' Sa
    have hU : IsOpen U :=
      (contMDiffOn_extChartAt_symm_intChartOpen (ρ := ρ) _).continuousOn.isOpen_inter_preimage
        (isOpen_intChartOpen hρ _) (isOpen_collarChartSource atlas j)
    have hV : IsOpen V :=
      (contMDiffOn_collarRawParam atlas j).continuousOn.isOpen_inter_preimage
        (isOpen_collarLogOpen c atlas j) hSa
    let Φ : TauCeti.CoordinateSpace (n + 1) → TauCeti.CoordinateSpace (n + 1) :=
      collarLogCoord atlas j ∘ ea.symm
    let Ψ : TauCeti.CoordinateSpace (n + 1) → TauCeti.CoordinateSpace (n + 1) :=
      ea ∘ collarRawParam atlas j
    have hΦ : ContDiffOn ℝ ∞ Φ U := contMDiffOn_iff_contDiffOn.mp <|
      (contMDiffOn_collarLogCoord atlas j).comp
        ((contMDiffOn_extChartAt_symm_intChartOpen (ρ := ρ) _).mono inter_subset_left)
        fun _ hz ↦ hz.2
    have hΨ : ContDiffOn ℝ ∞ Ψ V := contMDiffOn_iff_contDiffOn.mp <|
      ((contMDiffOn_extChartAt (I := 𝓡∂ (n + 1)) (x := atlas.intCenter a)).mono
        fun _ (hx : _ ∈ Sa) ↦ hx.1).comp
        ((contMDiffOn_collarRawParam atlas j).mono inter_subset_left) fun _ hz ↦ hz.2
    have hΦ_maps : MapsTo Φ U V := fun z hz ↦
      ⟨collarLogCoord_mem_collarLogOpen atlas j hz.2, by
        simp only [Set.mem_preimage, Φ, Function.comp_apply,
          collarRawParam_collarLogCoord atlas j hz.2]
        exact symm_mem_intSource_of_mem_intChartOpen hz.1⟩
    have hΨ_maps : MapsTo Ψ V U := fun z hz ↦
      ⟨⟨collarRawParam atlas j z, hz.2, rfl⟩, by
        simp only [Set.mem_preimage, Ψ, Function.comp_apply,
          ea.left_inv (by rw [extChartAt_source]; exact hz.2.1)]
        exact collarRawParam_mem_collarChartSource atlas j hz.1⟩
    have hΨΦ : LeftInvOn Ψ Φ U := fun z hz ↦ by
      simp only [Ψ, Φ, Function.comp_apply, collarRawParam_collarLogCoord atlas j hz.2,
        ea.right_inv (intChartOpen_subset_target _ hz.1)]
    have hΦΨ : LeftInvOn Φ Ψ V := fun z hz ↦ by
      simp only [Ψ, Φ, Function.comp_apply,
        ea.left_inv (by rw [extChartAt_source]; exact hz.2.1),
        collarLogCoord_collarRawParam atlas j hz.1]
    let Kj : Set (TauCeti.CoordinateSpace (n + 1)) :=
      ea '' (KX ∩ tsupport (collarWeight atlas j : X → ℝ))
    have hKj_comp : IsCompact Kj :=
      (hKX_comp.inter_right (isClosed_tsupport _)).image_of_continuousOn
        ((continuousOn_extChartAt (I := 𝓡∂ (n + 1)) (atlas.intCenter a)).mono fun x hx ↦ by
          rw [extChartAt_source]; exact (hKX_Sa hx.1).1)
    have hKj_U : Kj ⊆ U := by
      rintro _ ⟨x, ⟨⟨z, hzK, rfl⟩, hxj⟩, rfl⟩
      rw [ea.right_inv (intChartOpen_subset_target _ (hK_sub hzK))]
      rcases tsupport_collarWeight_subset atlas j hxj with ⟨hcol, -, hcut⟩
      exact ⟨hK_sub hzK,
        ⟨(symm_mem_intSource_of_mem_intChartOpen (hK_sub hzK)).2, hcol,
          atlas.bdryCov.tsupport_cutoff_subset j hcut⟩⟩
    let ηFun : TauCeti.CoordinateSpace (n + 1) → ℂ := U.indicator fun z ↦
      α z * ((Real.exp (ℓ * (Φ z) 0) * collarWeight atlas j (ea.symm z) *
        (√(closedChartDensity atlas.bdryCov j (tailCoord (Φ z))))⁻¹ : ℝ) : ℂ)
    have hη_zero : ∀ z ∉ Kj, ηFun z = 0 := fun z hz ↦ by
      by_cases hzU : z ∈ U
      · by_cases hzK : z ∈ K
        · have hnj : ea.symm z ∉ tsupport (collarWeight atlas j : X → ℝ) := fun hj ↦
            hz ⟨ea.symm z, ⟨⟨z, hzK, rfl⟩, hj⟩,
              ea.right_inv (intChartOpen_subset_target _ hzU.1)⟩
          dsimp only [ηFun]
          rw [Set.indicator_of_mem hzU, image_eq_zero_of_notMem_tsupport hnj]
          simp
        · simp [ηFun, Set.indicator_of_mem hzU, hα_zero z hzK]
      · exact Set.indicator_of_notMem hzU _
    have hon : ContDiffOn ℝ ∞ ηFun U := by
      have hsymm := (contMDiffOn_extChartAt_symm_intChartOpen (ρ := ρ)
        (atlas.intCenter a)).mono
        (inter_subset_left (t := ea.symm ⁻¹' collarChartSource atlas j))
      have hexp : ContDiffOn ℝ ∞ (fun z ↦ Real.exp (ℓ * (Φ z) 0)) U :=
        (Real.contDiff_exp.comp (contDiff_const.mul (headCLM n).contDiff)).comp_contDiffOn hΦ
      have hc : ContDiffOn ℝ ∞ (fun z ↦ collarWeight atlas j (ea.symm z)) U :=
        contMDiffOn_iff_contDiffOn.mp ((collarWeight atlas j).contMDiff.comp_contMDiffOn hsymm)
      have hd : ContDiffOn ℝ ∞
          (fun z ↦ (√(closedChartDensity atlas.bdryCov j (tailCoord (Φ z))))⁻¹) U :=
        (contDiffOn_inv_sqrt_closedChartDensity atlas.bdryCov j).comp
          ((tailCLM n).contDiff.comp_contDiffOn hΦ) fun _ hz ↦ (hΦ_maps hz).1.2
      exact ((hα_cd.mono inter_subset_left).mul
        (Complex.ofRealCLM.contDiff.comp_contDiffOn ((hexp.mul hc).mul hd))).congr
        fun _ hz ↦ Set.indicator_of_mem hz _
    obtain ⟨T, hT⟩ := exists_smooth_cutoff_pullback_clm r hU hV hΦ hΨ
      hΦ_maps hΨ_maps hΨΦ hΦΨ hKj_comp hKj_U hη_zero hon
    refine ⟨T, fun u ↦ ?_⟩
    obtain ⟨F, hF, hTF⟩ := hT (bCollarLocSchwartz hρ atlas j ℓ u)
    refine ⟨F, fun z ↦ ?_, hTF⟩
    rw [hF z]
    by_cases hzU : z ∈ U
    · have hΦj : Φ z ∈ collarLogOpen c atlas j := (hΦ_maps hzU).1
      rcases hzU.2 with ⟨hpos, hcol, hsrc⟩
      have hΦ_eq : Φ z = consCoord (Real.log (ρ (ea.symm z)))
          (ej (collarBdryProj c ⟨ea.symm z, hcol⟩)) :=
        collarLogCoord_of_mem atlas j hcol
      have hΦ0 : (Φ z) 0 = Real.log (ρ (ea.symm z)) := by rw [hΦ_eq, consCoord_zero]
      have hΦt : tailCoord (Φ z) = ej (collarBdryProj c ⟨ea.symm z, hcol⟩) := by
        rw [hΦ_eq, tailCoord_consCoord]
      have hΦ_inv :
          (chartAt (EuclideanSpace ℝ (Fin n)) (atlas.bdryCov.center j)).symm
            (ej (collarBdryProj c ⟨ea.symm z, hcol⟩)) =
            collarBdryProj c ⟨ea.symm z, hcol⟩ :=
        ej.left_inv hsrc
      have hraw : collarRawParam atlas j (Φ z) = ea.symm z :=
        collarRawParam_collarLogCoord atlas j ⟨hpos, hcol, hsrc⟩
      have hd_ne : (√(closedChartDensity atlas.bdryCov j (tailCoord (Φ z))) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (closedChartDensity_pos _ _ hΦj.2)).ne'
      have hexp : (Real.exp (ℓ * (Φ z) 0) : ℂ) * (Real.exp (-ℓ * (Φ z) 0) : ℂ) = 1 := by
        rw [← Complex.ofReal_mul, ← Real.exp_add]; ring_nf; simp
      rw [Set.indicator_of_mem hzU, Set.indicator_of_mem hzU.1, bCollarLocSchwartz_apply,
        bCollarLocFun_apply_of_mem atlas j ℓ u hΦj, hraw]
      simp only [ηFun, Set.indicator_of_mem hzU, collarWeight_apply_of_mem atlas j hcol,
        radCut0_apply, hΦ0, Real.exp_log hpos, hΦ_inv, hΦt,
        Complex.ofReal_mul, Complex.ofReal_inv, sq]
      rw [← hΦ0]
      have hcancel :
          (Real.exp (ℓ * (Φ z) 0) : ℂ) * (Real.exp (-ℓ * (Φ z) 0) : ℂ) = 1 := hexp
      have hd_inv : (√(closedChartDensity atlas.bdryCov j
          (ej (collarBdryProj c ⟨ea.symm z, hcol⟩))) : ℂ)⁻¹ *
          (√(closedChartDensity atlas.bdryCov j
            (ej (collarBdryProj c ⟨ea.symm z, hcol⟩))) : ℂ) = 1 :=
        inv_mul_cancel₀ (by rwa [hΦt] at hd_ne)
      calc α z *
            ((Real.exp (ℓ * (Φ z) 0) : ℂ) *
                ((radCutVal0 c (ρ (ea.symm z)) : ℂ) *
                  (atlas.bdryCov.cutoff j (collarBdryProj c ⟨ea.symm z, hcol⟩) : ℂ)) *
              (√(closedChartDensity atlas.bdryCov j
                (ej (collarBdryProj c ⟨ea.symm z, hcol⟩))) : ℂ)⁻¹) *
            ((Real.exp (-ℓ * (Φ z) 0) : ℂ) * (radCutVal0 c (ρ (ea.symm z)) : ℂ) *
              (atlas.bdryCov.cutoff j (collarBdryProj c ⟨ea.symm z, hcol⟩) : ℂ) *
              (√(closedChartDensity atlas.bdryCov j
                (ej (collarBdryProj c ⟨ea.symm z, hcol⟩))) : ℂ) * u.1 (ea.symm z))
          = α z *
              (((Real.exp (ℓ * (Φ z) 0) : ℂ) * (Real.exp (-ℓ * (Φ z) 0) : ℂ)) *
                ((√(closedChartDensity atlas.bdryCov j
                  (ej (collarBdryProj c ⟨ea.symm z, hcol⟩))) : ℂ)⁻¹ *
                (√(closedChartDensity atlas.bdryCov j
                  (ej (collarBdryProj c ⟨ea.symm z, hcol⟩))) : ℂ))) *
              (((radCutVal0 c (ρ (ea.symm z)) : ℂ) *
                  (atlas.bdryCov.cutoff j (collarBdryProj c ⟨ea.symm z, hcol⟩) : ℂ)) *
                ((radCutVal0 c (ρ (ea.symm z)) : ℂ) *
                  (atlas.bdryCov.cutoff j (collarBdryProj c ⟨ea.symm z, hcol⟩) : ℂ))) *
              u.1 (ea.symm z) := by ring
        _ = α z *
              (((radCutVal0 c (ρ (ea.symm z)) : ℂ) *
                  (atlas.bdryCov.cutoff j (collarBdryProj c ⟨ea.symm z, hcol⟩) : ℂ)) *
                ((radCutVal0 c (ρ (ea.symm z)) : ℂ) *
                  (atlas.bdryCov.cutoff j (collarBdryProj c ⟨ea.symm z, hcol⟩) : ℂ))) *
              u.1 (ea.symm z) := by rw [hcancel, hd_inv, mul_one, mul_one]
    · rw [Set.indicator_of_notMem hzU]
      by_cases hza : z ∈ intChartOpen ρ (atlas.intCenter a)
      · have hns : ea.symm z ∉ collarChartSource atlas j := fun hs ↦ hzU ⟨hza, hs⟩
        have hnt : ea.symm z ∉ tsupport (collarWeight atlas j : X → ℝ) := fun ht ↦ by
          rcases tsupport_collarWeight_subset atlas j ht with ⟨hcol, -, hcut⟩
          exact hns ⟨(symm_mem_intSource_of_mem_intChartOpen hza).2, hcol,
            atlas.bdryCov.tsupport_cutoff_subset j hcut⟩
        rw [Set.indicator_of_mem hza, image_eq_zero_of_notMem_tsupport hnt]
        simp
      · rw [Set.indicator_of_notMem hza]
  choose TInt hTInt using hterm_int
  choose TCol hTCol using hterm_col
  let FEmb : BChartIdx atlas → Type := fun _ ↦ H^{r}(TauCeti.CoordinateSpace (n + 1), ℂ)
  let T : ConstBSobolevSpace hρ atlas r ℓ →L[ℂ]
      H^{r}(TauCeti.CoordinateSpace (n + 1), ℂ) :=
    ((∑ b : Fin atlas.intCount, TInt b ∘L PiLp.proj (𝕜 := ℂ) 2 FEmb (.inl b)) +
      (∑ j : Fin atlas.bdryCov.count, TCol j ∘L PiLp.proj (𝕜 := ℂ) 2 FEmb (.inr j))) ∘L
      (bSobolevSubmodule hρ atlas r ℓ).subtypeL ∘L
      (uliftHilbertEquiv.{u} _).toContinuousLinearEquiv.toContinuousLinearMap
  refine ⟨T, fun u F hF ↦ ?_⟩
  choose FInt hFInt_eq hFInt_T using fun b ↦ hTInt b u
  choose FCol hFCol_eq hFCol_T using fun j ↦ hTCol j u
  have hT_eq : T (embedDotSmoothConst hρ atlas r ℓ u) =
      (∑ b : Fin atlas.intCount, SchwartzMap.toBesselPotentialSpaceCLM r 2 (FInt b)) +
      (∑ j : Fin atlas.bdryCov.count, SchwartzMap.toBesselPotentialSpaceCLM r 2 (FCol j)) := by
    simp only [T, ContinuousLinearMap.comp_apply, add_apply, FunLike.coe_sum,
      Finset.sum_apply, PiLp.proj_apply, ContinuousLinearEquiv.coe_coe,
      LinearIsometryEquiv.coe_toContinuousLinearEquiv, uliftHilbertEquiv_apply,
      Submodule.coe_subtypeL, Submodule.subtype_apply, embedDotSmoothConst_val_apply,
      bChartLocSchwartz_inl, bChartLocSchwartz_inr, hFInt_T, hFCol_T]
  rw [hT_eq, ← map_sum, ← map_sum, ← map_add]
  congr 1
  ext z
  rw [← hF z]
  simp only [add_apply, sum_apply, hFInt_eq, hFCol_eq]
  by_cases hza : z ∈ intChartOpen ρ (atlas.intCenter a)
  · simp only [Set.indicator_of_mem hza, ← Finset.sum_mul, ← Finset.mul_sum,
      ← Complex.ofReal_sum, ← add_mul, ← mul_add, ← Complex.ofReal_add,
      sum_sq_bWeights atlas (ea.symm z), Complex.ofReal_one, mul_one]
    rfl
  · simp [Set.indicator_of_notMem hza]

/-- Bounded pullback to log-collar chart `i` for any exponentially weighted smooth collar
coefficient `p ↦ exp (-ℓ * p 0) * F (exp (p 0), tailCoord p)` supported in
`{ρ ≤ ε / 5}` and `closedChartCompact atlas.bdryCov i`. -/
lemma exists_collarWeightedPullback_CLM (hρ : IsSmoothBoundaryDefFun ρ) {c : RhoCollar ρ}
    (atlas : BChartAtlas c) (r ℓ : ℝ) (i : Fin atlas.bdryCov.count)
    {F : ℝ × TauCeti.CoordinateSpace n → ℂ}
    (hF_cd : ContDiffOn ℝ ∞ F (Icc (0 : ℝ) (c.eps / 4) ×ˢ univ))
    (hF_tail : ∀ q : ℝ × TauCeti.CoordinateSpace n,
      q.2 ∉ closedChartCompact atlas.bdryCov i → F q = 0)
    (hF_rad : ∀ q : ℝ × TauCeti.CoordinateSpace n, c.eps / 5 ≤ q.1 → F q = 0) :
    ∃ T : ConstBSobolevSpace hρ atlas r ℓ →L[ℂ]
        H^{r}(TauCeti.CoordinateSpace (n + 1), ℂ),
      ∀ (u : vanishingToInfiniteOrder ρ) (G : 𝓢(TauCeti.CoordinateSpace (n + 1), ℂ)),
        (∀ p, (collarLogOpen c atlas i).indicator
            (fun q ↦ ((Real.exp (-ℓ * q 0) : ℝ) : ℂ) * F (Real.exp (q 0), tailCoord q) *
              u.1 (collarRawParam atlas i q)) p = G p) →
        T (embedDotSmoothConst hρ atlas r ℓ u) =
          SchwartzMap.toBesselPotentialSpaceCLM r 2 G := by
  have _ : CompactSpace ↥((𝓡∂ (n + 1)).boundary X) := compactSpace_boundary hρ
  let ei := chartAt (EuclideanSpace ℝ (Fin n)) (atlas.bdryCov.center i)
  have hF_pull_cd : ContDiff ℝ ∞
      (fun p : TauCeti.CoordinateSpace (n + 1) ↦ F (Real.exp (p 0), tailCoord p)) := by
    let U₀ : Set (TauCeti.CoordinateSpace (n + 1)) := {p | p 0 < Real.log (c.eps / 4)}
    have hU₀ : IsOpen U₀ := isOpen_lt (headCLM n).continuous continuous_const
    let Φ₀ : TauCeti.CoordinateSpace (n + 1) → ℝ × TauCeti.CoordinateSpace n :=
      fun p ↦ (Real.exp (p 0), tailCoord p)
    have hΦ₀ : ContDiff ℝ ∞ Φ₀ :=
      (Real.contDiff_exp.comp (headCLM n).contDiff).prodMk (tailCLM n).contDiff
    have hmaps : MapsTo Φ₀ U₀ (Icc (0 : ℝ) (c.eps / 4) ×ˢ univ) := fun p hp ↦
      ⟨⟨(Real.exp_pos _).le, by
        calc Real.exp (p 0) ≤ Real.exp (Real.log (c.eps / 4)) := Real.exp_le_exp.mpr hp.le
          _ = c.eps / 4 := Real.exp_log (by linarith [c.eps_pos])⟩, trivial⟩
    refine contDiff_iff_contDiffAt.mpr fun p ↦ ?_
    by_cases hp : p ∈ U₀
    · exact (hF_cd.comp hΦ₀.contDiffOn hmaps).contDiffAt (hU₀.mem_nhds hp)
    · have hgt : Real.log (c.eps / 5) < p 0 :=
        lt_of_lt_of_le (Real.log_lt_log (by linarith [c.eps_pos]) (by linarith [c.eps_pos]))
          (not_lt.mp hp)
      have hop : IsOpen {q : TauCeti.CoordinateSpace (n + 1) | Real.log (c.eps / 5) < q 0} :=
        isOpen_lt continuous_const (headCLM n).continuous
      refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
      filter_upwards [hop.mem_nhds hgt] with q hq
      have hge : c.eps / 5 ≤ Real.exp (q 0) := by
        calc c.eps / 5 = Real.exp (Real.log (c.eps / 5)) :=
              (Real.exp_log (by linarith [c.eps_pos])).symm
          _ ≤ Real.exp (q 0) := Real.exp_le_exp.mpr hq.le
      exact hF_rad (Real.exp (q 0), tailCoord q) hge
  let KBox : Set (TauCeti.CoordinateSpace (n + 1)) :=
    (fun q : ℝ × TauCeti.CoordinateSpace n ↦ consCoord q.1 q.2) ''
      (Icc (Real.log (c.eps / 10)) (Real.log (c.eps / 5)) ×ˢ
        closedChartCompact atlas.bdryCov i)
  have hcons_cont : Continuous (fun q : ℝ × TauCeti.CoordinateSpace n ↦ consCoord q.1 q.2) :=
    ({ toFun := fun q : ℝ × TauCeti.CoordinateSpace n ↦ consCoord q.1 q.2
       map_add' := fun p q ↦ by
         ext k; refine Fin.cases (by simp [consCoord_zero]) (fun j ↦ by simp [consCoord_succ]) k
       map_smul' := fun c p ↦ by
         ext k
         exact Fin.cases (by simp [consCoord_zero]) (fun j ↦ by simp [consCoord_succ]) k } :
      ℝ × TauCeti.CoordinateSpace n →ₗ[ℝ]
        TauCeti.CoordinateSpace (n + 1)).continuous_of_finiteDimensional
  have hKBox_comp : IsCompact KBox :=
    (isCompact_Icc.prod (isCompact_closedChartCompact atlas.bdryCov i)).image hcons_cont
  have hKBox_open : KBox ⊆ collarLogOpen c atlas i := by
    rintro _ ⟨⟨t, z⟩, ⟨⟨-, ht2⟩, hz⟩, rfl⟩
    refine ⟨?_, ?_⟩
    · rw [consCoord_zero]
      exact lt_of_le_of_lt ht2
        (Real.log_lt_log (by linarith [c.eps_pos]) (by linarith [c.eps_pos]))
    · rw [tailCoord_consCoord]
      exact closedChartCompact_subset_target atlas.bdryCov i hz
  let KX : Set X := collarRawParam atlas i '' KBox
  have hKX_comp : IsCompact KX :=
    hKBox_comp.image_of_continuousOn
      ((contMDiffOn_collarRawParam atlas i).continuousOn.mono hKBox_open)
  have hKX_src : KX ⊆ collarChartSource atlas i := by
    rintro _ ⟨p, hp, rfl⟩
    exact collarRawParam_mem_collarChartSource atlas i (hKBox_open hp)
  have hterm_int : ∀ b : Fin atlas.intCount,
      ∃ T : H^{r}(TauCeti.CoordinateSpace (n + 1), ℂ) →L[ℂ]
          H^{r}(TauCeti.CoordinateSpace (n + 1), ℂ),
        ∀ u : vanishingToInfiniteOrder ρ,
          ∃ G : 𝓢(TauCeti.CoordinateSpace (n + 1), ℂ),
            (∀ p, G p = (collarLogOpen c atlas i).indicator
              (fun q ↦ ((Real.exp (-ℓ * q 0) : ℝ) : ℂ) * F (Real.exp (q 0), tailCoord q) *
                (((intWeight atlas b (collarRawParam atlas i q)) ^ 2 : ℝ) : ℂ) *
                u.1 (collarRawParam atlas i q)) p) ∧
            T (SchwartzMap.toBesselPotentialSpaceCLM r 2 (bIntLocSchwartz hρ atlas b u)) =
              SchwartzMap.toBesselPotentialSpaceCLM r 2 G := fun b ↦ by
    let eb := extChartAt (𝓡∂ (n + 1)) (atlas.intCenter b)
    let Sb : Set X :=
      (chartAt (EuclideanHalfSpace (n + 1)) (atlas.intCenter b)).source ∩ {y | 0 < ρ y}
    have hSb : IsOpen Sb :=
      (chartAt _ _).open_source.inter (isOpen_lt continuous_const ρ.contMDiff.continuous)
    let U : Set (TauCeti.CoordinateSpace (n + 1)) :=
      collarLogOpen c atlas i ∩ collarRawParam atlas i ⁻¹' Sb
    let V : Set (TauCeti.CoordinateSpace (n + 1)) :=
      intChartOpen ρ (atlas.intCenter b) ∩ eb.symm ⁻¹' collarChartSource atlas i
    have hU : IsOpen U :=
      (contMDiffOn_collarRawParam atlas i).continuousOn.isOpen_inter_preimage
        (isOpen_collarLogOpen c atlas i) hSb
    have hV : IsOpen V :=
      (contMDiffOn_extChartAt_symm_intChartOpen (ρ := ρ) _).continuousOn.isOpen_inter_preimage
        (isOpen_intChartOpen hρ _) (isOpen_collarChartSource atlas i)
    let Φ : TauCeti.CoordinateSpace (n + 1) → TauCeti.CoordinateSpace (n + 1) :=
      eb ∘ collarRawParam atlas i
    let Ψ : TauCeti.CoordinateSpace (n + 1) → TauCeti.CoordinateSpace (n + 1) :=
      collarLogCoord atlas i ∘ eb.symm
    have hΦ : ContDiffOn ℝ ∞ Φ U := contMDiffOn_iff_contDiffOn.mp <|
      ((contMDiffOn_extChartAt (I := 𝓡∂ (n + 1)) (x := atlas.intCenter b)).mono
        fun _ (hx : _ ∈ Sb) ↦ hx.1).comp
        ((contMDiffOn_collarRawParam atlas i).mono inter_subset_left) fun _ hp ↦ hp.2
    have hΨ : ContDiffOn ℝ ∞ Ψ V := contMDiffOn_iff_contDiffOn.mp <|
      (contMDiffOn_collarLogCoord atlas i).comp
        ((contMDiffOn_extChartAt_symm_intChartOpen (ρ := ρ) _).mono inter_subset_left)
        fun _ hz ↦ hz.2
    have hΦ_maps : MapsTo Φ U V := fun p hp ↦
      ⟨⟨collarRawParam atlas i p, hp.2, rfl⟩, by
        simp only [Set.mem_preimage, Φ, Function.comp_apply,
          eb.left_inv (by rw [extChartAt_source]; exact hp.2.1)]
        exact collarRawParam_mem_collarChartSource atlas i hp.1⟩
    have hΨ_maps : MapsTo Ψ V U := fun z hz ↦
      ⟨collarLogCoord_mem_collarLogOpen atlas i hz.2, by
        simp only [Set.mem_preimage, Ψ, Function.comp_apply,
          collarRawParam_collarLogCoord atlas i hz.2]
        exact symm_mem_intSource_of_mem_intChartOpen hz.1⟩
    have hΨΦ : LeftInvOn Ψ Φ U := fun p hp ↦ by
      simp only [Ψ, Φ, Function.comp_apply,
        eb.left_inv (by rw [extChartAt_source]; exact hp.2.1),
        collarLogCoord_collarRawParam atlas i hp.1]
    have hΦΨ : LeftInvOn Φ Ψ V := fun z hz ↦ by
      simp only [Ψ, Φ, Function.comp_apply, collarRawParam_collarLogCoord atlas i hz.2,
        eb.right_inv (intChartOpen_subset_target _ hz.1)]
    let Kb : Set (TauCeti.CoordinateSpace (n + 1)) :=
      collarLogCoord atlas i '' (KX ∩ tsupport (intWeight atlas b : X → ℝ))
    have hKb_comp : IsCompact Kb :=
      (hKX_comp.inter_right (isClosed_tsupport _)).image_of_continuousOn
        ((contMDiffOn_collarLogCoord atlas i).continuousOn.mono fun _ hx ↦ hKX_src hx.1)
    have hKb_U : Kb ⊆ U := by
      rintro _ ⟨x, ⟨hxK, hxb⟩, rfl⟩
      refine ⟨collarLogCoord_mem_collarLogOpen atlas i (hKX_src hxK), ?_⟩
      simp only [Set.mem_preimage, collarRawParam_collarLogCoord atlas i (hKX_src hxK)]
      exact tsupport_intWeight_subset atlas b hxb
    let ηFun : TauCeti.CoordinateSpace (n + 1) → ℂ := U.indicator fun p ↦
      ((Real.exp (-ℓ * p 0) : ℝ) : ℂ) * F (Real.exp (p 0), tailCoord p) *
        ((intWeight atlas b (collarRawParam atlas i p) *
          (√(intBDensity atlas b (Φ p)))⁻¹ : ℝ) : ℂ)
    have hη_zero : ∀ p ∉ Kb, ηFun p = 0 := fun p hp ↦ by
      by_cases hpU : p ∈ U
      · by_cases hbox : p ∈ KBox
        · have hnb : collarRawParam atlas i p ∉ tsupport (intWeight atlas b : X → ℝ) :=
            fun hb ↦ hp ⟨collarRawParam atlas i p, ⟨⟨p, hbox, rfl⟩, hb⟩,
              collarLogCoord_collarRawParam atlas i hpU.1⟩
          dsimp only [ηFun]
          rw [Set.indicator_of_mem hpU, image_eq_zero_of_notMem_tsupport hnb]
          simp
        · by_cases htail : tailCoord p ∈ closedChartCompact atlas.bdryCov i
          · by_cases hle5 : p 0 ≤ Real.log (c.eps / 5)
            · have hlt10 : p 0 < Real.log (c.eps / 10) := by
                by_contra hge10
                exact hbox ⟨(p 0, tailCoord p), ⟨⟨not_lt.mp hge10, hle5⟩, htail⟩,
                  consCoord_head_tail p⟩
              have hρlt : ρ (collarRawParam atlas i p) < c.eps / 10 := by
                rw [rho_collarRawParam atlas i hpU.1.1]
                calc Real.exp (p 0) < Real.exp (Real.log (c.eps / 10)) := Real.exp_lt_exp.mpr hlt10
                  _ = c.eps / 10 := Real.exp_log (by linarith [c.eps_pos])
              have hnb : collarRawParam atlas i p ∉ tsupport (intWeight atlas b : X → ℝ) :=
                fun hb ↦ by
                  have hge : c.eps / 10 ≤ ρ (collarRawParam atlas i p) :=
                    tsupport_radCut1_subset_ge c
                      (tsupport_mul_subset_left (f := (radCut1 c : X → ℝ))
                        (g := (atlas.intCutoff b : X → ℝ)) hb)
                  linarith
              dsimp only [ηFun]
              rw [Set.indicator_of_mem hpU, image_eq_zero_of_notMem_tsupport hnb]
              simp
            · have hge5 : c.eps / 5 ≤ Real.exp (p 0) := by
                calc c.eps / 5 = Real.exp (Real.log (c.eps / 5)) :=
                      (Real.exp_log (by linarith [c.eps_pos])).symm
                  _ ≤ Real.exp (p 0) := Real.exp_le_exp.mpr (le_of_not_ge hle5)
              simp [ηFun, Set.indicator_of_mem hpU, hF_rad (Real.exp (p 0), tailCoord p) hge5]
          · simp [ηFun, Set.indicator_of_mem hpU, hF_tail (Real.exp (p 0), tailCoord p) htail]
      · exact Set.indicator_of_notMem hpU _
    have hon : ContDiffOn ℝ ∞ ηFun U := by
      have hraw := (contMDiffOn_collarRawParam atlas i).mono
        (inter_subset_left (t := collarRawParam atlas i ⁻¹' Sb))
      have hexp : ContDiffOn ℝ ∞ (fun p : TauCeti.CoordinateSpace (n + 1) ↦
          ((Real.exp (-ℓ * p 0) : ℝ) : ℂ)) U :=
        (Complex.ofRealCLM.contDiff.comp
          (Real.contDiff_exp.comp (contDiff_const.mul (headCLM n).contDiff))).contDiffOn
      have hc : ContDiffOn ℝ ∞ (fun p ↦ intWeight atlas b (collarRawParam atlas i p)) U :=
        contMDiffOn_iff_contDiffOn.mp ((intWeight atlas b).contMDiff.comp_contMDiffOn hraw)
      have hd : ContDiffOn ℝ ∞ (fun p ↦ (√(intBDensity atlas b (Φ p)))⁻¹) U :=
        (contDiffOn_inv_sqrt_intBDensity atlas b).comp hΦ fun _ hp ↦ (hΦ_maps hp).1
      exact ((hexp.mul hF_pull_cd.contDiffOn).mul
        (Complex.ofRealCLM.contDiff.comp_contDiffOn (hc.mul hd))).congr
        fun _ hp ↦ Set.indicator_of_mem hp _
    obtain ⟨T, hT⟩ := exists_smooth_cutoff_pullback_clm r hU hV hΦ hΨ
      hΦ_maps hΨ_maps hΨΦ hΦΨ hKb_comp hKb_U hη_zero hon
    refine ⟨T, fun u ↦ ?_⟩
    obtain ⟨G, hG, hTG⟩ := hT (bIntLocSchwartz hρ atlas b u)
    refine ⟨G, fun p ↦ ?_, hTG⟩
    rw [hG p]
    by_cases hpU : p ∈ U
    · have hΦb : Φ p ∈ intChartOpen ρ (atlas.intCenter b) := (hΦ_maps hpU).1
      have hleft : eb.symm (Φ p) = collarRawParam atlas i p :=
        eb.left_inv (by rw [extChartAt_source]; exact hpU.2.1)
      have hd_ne : (√(intBDensity atlas b (Φ p)) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (intBDensity_pos atlas b hΦb)).ne'
      rw [Set.indicator_of_mem hpU, Set.indicator_of_mem hpU.1, bIntLocSchwartz_apply,
        bIntLocFun_apply_of_mem atlas b u hΦb, hleft]
      simp only [ηFun, Set.indicator_of_mem hpU, Complex.ofReal_mul, Complex.ofReal_inv, sq]
      field_simp [hd_ne]
    · rw [Set.indicator_of_notMem hpU]
      by_cases hpi : p ∈ collarLogOpen c atlas i
      · have hns : collarRawParam atlas i p ∉ Sb := fun hs ↦ hpU ⟨hpi, hs⟩
        have hnt : collarRawParam atlas i p ∉ tsupport (intWeight atlas b : X → ℝ) :=
          fun ht ↦ hns (tsupport_intWeight_subset atlas b ht)
        rw [Set.indicator_of_mem hpi, image_eq_zero_of_notMem_tsupport hnt]
        simp
      · rw [Set.indicator_of_notMem hpi]
  obtain ⟨θ, hθ_cs, hθ_sub, hθ_1⟩ := exists_complex_schwartz_cutoff_between
    (isCompact_closedChartCompact atlas.bdryCov i) ei.open_target
    (closedChartCompact_subset_target atlas.bdryCov i)
  let Kθ : Set (TauCeti.CoordinateSpace n) := tsupport (θ : TauCeti.CoordinateSpace n → ℂ)
  let Fmul : TauCeti.CoordinateSpace (n + 1) → ℂ :=
    fun p ↦ collarRadCut c (p 0) * F (Real.exp (p 0), tailCoord p)
  obtain ⟨hFmul_cd, hFmul_bd⟩ := bounded_derivs_collarPullback_of_contDiffOn c
    (isCompact_closedChartCompact atlas.bdryCov i) hF_cd hF_tail
    (contDiff_collarRadCut c) (bounded_derivs_collarRadCut c)
    (log_two_ninths_lt_log_div_four c) (fun x hx ↦ collarRadCut_eq_zero_of_ge c hx)
  have htg_Fmul := hasTemperateGrowth_of_bounded_derivs hFmul_cd hFmul_bd
  obtain ⟨hrad_sm, hrad_bd⟩ := bounded_derivs_radCutVal0_exp c
  obtain ⟨hradP_sm, hradP_bd⟩ := bounded_derivs_comp_head (n := n) hrad_sm hrad_bd
  have htg_radP := hasTemperateGrowth_of_bounded_derivs hradP_sm hradP_bd
  have hterm_col : ∀ j : Fin atlas.bdryCov.count,
      ∃ T : H^{r}(TauCeti.CoordinateSpace (n + 1), ℂ) →L[ℂ]
          H^{r}(TauCeti.CoordinateSpace (n + 1), ℂ),
        ∀ u : vanishingToInfiniteOrder ρ,
          ∃ G : 𝓢(TauCeti.CoordinateSpace (n + 1), ℂ),
            (∀ p, G p = (collarLogOpen c atlas i).indicator
              (fun q ↦ ((Real.exp (-ℓ * q 0) : ℝ) : ℂ) * F (Real.exp (q 0), tailCoord q) *
                (((collarWeight atlas j (collarRawParam atlas i q)) ^ 2 : ℝ) : ℂ) *
                u.1 (collarRawParam atlas i q)) p) ∧
            T (SchwartzMap.toBesselPotentialSpaceCLM r 2 (bCollarLocSchwartz hρ atlas j ℓ u)) =
              SchwartzMap.toBesselPotentialSpaceCLM r 2 G := fun j ↦ by
    let ej := chartAt (EuclideanSpace ℝ (Fin n)) (atlas.bdryCov.center j)
    let U : Set (TauCeti.CoordinateSpace n) := ei.target ∩ ei.symm ⁻¹' ej.source
    let V : Set (TauCeti.CoordinateSpace n) := ej.target ∩ ej.symm ⁻¹' ei.source
    have hU : IsOpen U := ei.continuousOn_symm.isOpen_inter_preimage ei.open_target ej.open_source
    have hV : IsOpen V := ej.continuousOn_symm.isOpen_inter_preimage ej.open_target ei.open_source
    let Φ : TauCeti.CoordinateSpace n → TauCeti.CoordinateSpace n := ej ∘ ei.symm
    let Ψ : TauCeti.CoordinateSpace n → TauCeti.CoordinateSpace n := ei ∘ ej.symm
    have hΦ : ContDiffOn ℝ ∞ Φ U := by
      have h1 : ContMDiffOn (𝓡 n) (𝓡 n) ∞ ei.symm ei.target := by
        simpa [extChartAt, ei] using
          contMDiffOn_extChartAt_symm (I := 𝓡 n) (n := ∞) (atlas.bdryCov.center i)
      have h2 : ContMDiffOn (𝓡 n) (𝓡 n) ∞ ej ej.source := by
        simpa [extChartAt, ej] using
          contMDiffOn_extChartAt (I := 𝓡 n) (n := ∞) (x := atlas.bdryCov.center j)
      exact contMDiffOn_iff_contDiffOn.mp (h2.comp (h1.mono inter_subset_left) fun _ hz ↦ hz.2)
    have hΨ : ContDiffOn ℝ ∞ Ψ V := by
      have h1 : ContMDiffOn (𝓡 n) (𝓡 n) ∞ ej.symm ej.target := by
        simpa [extChartAt, ej] using
          contMDiffOn_extChartAt_symm (I := 𝓡 n) (n := ∞) (atlas.bdryCov.center j)
      have h2 : ContMDiffOn (𝓡 n) (𝓡 n) ∞ ei ei.source := by
        simpa [extChartAt, ei] using
          contMDiffOn_extChartAt (I := 𝓡 n) (n := ∞) (x := atlas.bdryCov.center i)
      exact contMDiffOn_iff_contDiffOn.mp (h2.comp (h1.mono inter_subset_left) fun _ hz ↦ hz.2)
    have hΦ_maps : MapsTo Φ U V := fun z hz ↦
      ⟨ej.map_source hz.2, by
        simp only [Set.mem_preimage, Φ, Function.comp_apply, ej.left_inv hz.2]
        exact ei.map_target hz.1⟩
    have hΨ_maps : MapsTo Ψ V U := fun z hz ↦
      ⟨ei.map_source hz.2, by
        simp only [Set.mem_preimage, Ψ, Function.comp_apply, ei.left_inv hz.2]
        exact ej.map_target hz.1⟩
    have hΨΦ : LeftInvOn Ψ Φ U := fun z hz ↦ by
      simp only [Ψ, Φ, Function.comp_apply, ej.left_inv hz.2, ei.right_inv hz.1]
    have hΦΨ : LeftInvOn Φ Ψ V := fun z hz ↦ by
      simp only [Ψ, Φ, Function.comp_apply, ei.left_inv hz.2, ej.right_inv hz.1]
    let KθB : Set ↥((𝓡∂ (n + 1)).boundary X) := ei.symm '' Kθ
    have hKθB_comp : IsCompact KθB :=
      hθ_cs.image_of_continuousOn (ei.continuousOn_symm.mono hθ_sub)
    let Kj : Set (TauCeti.CoordinateSpace n) :=
      ei '' (KθB ∩ tsupport (atlas.bdryCov.cutoff j : _ → ℝ))
    have hKj_comp : IsCompact Kj :=
      (hKθB_comp.inter_right (isClosed_tsupport _)).image_of_continuousOn
        (ei.continuousOn.mono fun y hy ↦ by
          rcases hy.1 with ⟨z, hzK, rfl⟩; exact ei.map_target (hθ_sub hzK))
    have hKj_U : Kj ⊆ U := by
      rintro _ ⟨y, ⟨⟨z, hzK, rfl⟩, hyj⟩, rfl⟩
      rw [ei.right_inv (hθ_sub hzK)]
      exact ⟨hθ_sub hzK, atlas.bdryCov.tsupport_cutoff_subset j hyj⟩
    let ηFun : TauCeti.CoordinateSpace n → ℂ := U.indicator fun z ↦
      θ z * ((atlas.bdryCov.cutoff j (ei.symm z) *
        (√(closedChartDensity atlas.bdryCov j (Φ z)))⁻¹ : ℝ) : ℂ)
    have hη_zero : ∀ z ∉ Kj, ηFun z = 0 := fun z hz ↦ by
      by_cases hzU : z ∈ U
      · by_cases hzK : z ∈ Kθ
        · have hnj : ei.symm z ∉ tsupport (atlas.bdryCov.cutoff j : _ → ℝ) := fun hj ↦
            hz ⟨ei.symm z, ⟨⟨z, hzK, rfl⟩, hj⟩, ei.right_inv hzU.1⟩
          dsimp only [ηFun]
          rw [Set.indicator_of_mem hzU, image_eq_zero_of_notMem_tsupport hnj]
          simp
        · dsimp only [ηFun]
          rw [Set.indicator_of_mem hzU, image_eq_zero_of_notMem_tsupport hzK]
          simp
      · exact Set.indicator_of_notMem hzU _
    have hon : ContDiffOn ℝ ∞ ηFun U := by
      have hsymm : ContMDiffOn (𝓡 n) (𝓡 n) ∞ ei.symm U := by
        have h1 : ContMDiffOn (𝓡 n) (𝓡 n) ∞ ei.symm ei.target := by
          simpa [extChartAt, ei] using
            contMDiffOn_extChartAt_symm (I := 𝓡 n) (n := ∞) (atlas.bdryCov.center i)
        exact h1.mono inter_subset_left
      have hc : ContDiffOn ℝ ∞ (fun z ↦ atlas.bdryCov.cutoff j (ei.symm z)) U :=
        contMDiffOn_iff_contDiffOn.mp ((atlas.bdryCov.cutoff j).contMDiff.comp_contMDiffOn hsymm)
      have hd :
          ContDiffOn ℝ ∞ (fun z ↦ (√(closedChartDensity atlas.bdryCov j (Φ z)))⁻¹) U :=
        ((contDiffOn_inv_sqrt_closedChartDensity atlas.bdryCov j).mono
          inter_subset_left).comp hΦ hΦ_maps
      exact (θ.smooth'.contDiffOn.mul
        (Complex.ofRealCLM.contDiff.comp_contDiffOn (hc.mul hd))).congr
        fun _ hz ↦ Set.indicator_of_mem hz _
    have hη_cs : HasCompactSupport ηFun := HasCompactSupport.intro hKj_comp hη_zero
    have hη_U : tsupport ηFun ⊆ U :=
      (closure_minimal (fun _ hz ↦ by by_contra hm; exact hz (hη_zero _ hm))
        hKj_comp.isClosed).trans hKj_U
    have hη_cd : ContDiff ℝ ∞ ηFun :=
      contDiff_of_contDiffOn_zero_outside hU hKj_comp hKj_U hon hη_zero
    let η : 𝓢(TauCeti.CoordinateSpace n, ℂ) := hη_cs.toSchwartzMap hη_cd
    have hη_coe : (η : TauCeti.CoordinateSpace n → ℂ) = ηFun :=
      funext (HasCompactSupport.toSchwartzMap_toFun hη_cs hη_cd)
    have hη_cs' : HasCompactSupport (η : TauCeti.CoordinateSpace n → ℂ) := hη_coe ▸ hη_cs
    have hη_U' : tsupport (η : TauCeti.CoordinateSpace n → ℂ) ⊆ U := hη_coe ▸ hη_U
    let T := smulBoundedCLM r Fmul ∘L
      smulBoundedCLM r (fun p : TauCeti.CoordinateSpace (n + 1) ↦
        ((radCutVal0 c (Real.exp (p 0)) : ℝ) : ℂ)) ∘L
      compCylDiffeoCLM r hU hΦ η hη_cs' hη_U'
    refine ⟨T, fun u ↦ ?_⟩
    let G := SchwartzMap.smulLeftCLM ℂ Fmul
      (SchwartzMap.smulLeftCLM ℂ
        (fun p : TauCeti.CoordinateSpace (n + 1) ↦ ((radCutVal0 c (Real.exp (p 0)) : ℝ) : ℂ))
        (cylPullbackSchwartz hU hΦ η hη_cs' hη_U' (bCollarLocSchwartz hρ atlas j ℓ u)))
    refine ⟨G, fun p ↦ ?_, by
      dsimp only [T, G]
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
        compCylDiffeoCLM_toBessel r hU hV hΦ hΨ hΦ_maps hΨ_maps hΨΦ hΦΨ η hη_cs' hη_U',
        smulBoundedCLM_toBessel r hradP_sm hradP_bd,
        smulBoundedCLM_toBessel r hFmul_cd hFmul_bd]⟩
    dsimp only [G]
    rw [SchwartzMap.smulLeftCLM_apply_apply htg_Fmul, smul_eq_mul,
      SchwartzMap.smulLeftCLM_apply_apply htg_radP, smul_eq_mul,
      cylPullbackSchwartz_apply]
    change Fmul p * ((radCutVal0 c (Real.exp (p 0)) : ℂ) *
      U.indicator (fun y ↦ η y *
        bCollarLocSchwartz hρ atlas j ℓ u (consCoord (p 0) (Φ y))) (tailCoord p)) = _
    by_cases hlt : p 0 < Real.log c.eps
    · by_cases hle5 : p 0 ≤ Real.log (c.eps / 5)
      · by_cases htail : tailCoord p ∈ closedChartCompact atlas.bdryCov i
        · have hpi : p ∈ collarLogOpen c atlas i :=
            ⟨hlt, closedChartCompact_subset_target atlas.bdryCov i htail⟩
          have hsrc_i := collarRawParam_mem_collarChartSource atlas i hpi
          have hcol : collarRawParam atlas i p ∈ (c.collarOpens : Set X) := hsrc_i.2.1
          have hrho : ρ (collarRawParam atlas i p) = Real.exp (p 0) :=
            rho_collarRawParam atlas i hlt
          have ht : Real.exp (p 0) ∈ Set.Ico (0 : ℝ) c.eps :=
            ⟨(Real.exp_pos _).le, by
              calc Real.exp (p 0) < Real.exp (Real.log c.eps) := Real.exp_lt_exp.mpr hlt
                _ = c.eps := Real.exp_log c.eps_pos⟩
          have hbp :
              collarBdryProj c ⟨collarRawParam atlas i p, hcol⟩ = ei.symm (tailCoord p) := by
            have hsub : (⟨collarRawParam atlas i p, hcol⟩ : c.collarOpens) =
                ⟨collarParam c (ei.symm (tailCoord p)) ht,
                  collarParam_mem_collarOpens c _ ht⟩ :=
              Subtype.ext (collarRawParam_of_lt atlas i hlt)
            rw [hsub]
            exact collarBdryProj_collarParam c _ ht
          by_cases htU : tailCoord p ∈ U
          · have hΦj : consCoord (p 0) (Φ (tailCoord p)) ∈ collarLogOpen c atlas j := by
              refine ⟨by simpa [consCoord_zero] using hlt, ?_⟩
              rw [tailCoord_consCoord]
              exact (hΦ_maps htU).1
            have hΦ_inv :
                (chartAt (EuclideanSpace ℝ (Fin n)) (atlas.bdryCov.center j)).symm
                  (Φ (tailCoord p)) = ei.symm (tailCoord p) :=
              ej.left_inv htU.2
            have hraw_eq : collarRawParam atlas j (consCoord (p 0) (Φ (tailCoord p))) =
                collarRawParam atlas i p := by
              rw [collarRawParam_of_lt atlas j (by simpa [consCoord_zero] using hlt),
                collarRawParam_of_lt atlas i hlt]
              simp only [consCoord_zero, tailCoord_consCoord, hΦ_inv]
              rfl
            have hd_ne : (√(closedChartDensity atlas.bdryCov j (Φ (tailCoord p))) : ℂ) ≠ 0 :=
              Complex.ofReal_ne_zero.mpr
                (Real.sqrt_pos.mpr (closedChartDensity_pos _ _ (hΦ_maps htU).1)).ne'
            rw [Set.indicator_of_mem htU, Set.indicator_of_mem hpi, bCollarLocSchwartz_apply,
              bCollarLocFun_apply_of_mem atlas j ℓ u hΦj, consCoord_zero, tailCoord_consCoord,
              hraw_eq, hη_coe]
            simp only [Fmul, collarRadCut_eq_one_of_le c hle5, one_mul, ηFun,
              Set.indicator_of_mem htU, hθ_1.self_of_nhdsSet _ htail,
              collarWeight_apply_of_mem atlas j hcol, radCut0_apply, hrho, hbp, hΦ_inv,
              Complex.ofReal_mul, Complex.ofReal_inv, sq]
            field_simp [hd_ne]
          · have hnj : ei.symm (tailCoord p) ∉ tsupport (atlas.bdryCov.cutoff j : _ → ℝ) :=
              fun hj ↦ htU ⟨hpi.2, atlas.bdryCov.tsupport_cutoff_subset j hj⟩
            rw [Set.indicator_of_notMem htU, Set.indicator_of_mem hpi,
              collarWeight_apply_of_mem atlas j hcol, hbp, image_eq_zero_of_notMem_tsupport hnj]
            simp
        · have hF0 : F (Real.exp (p 0), tailCoord p) = 0 :=
            hF_tail (Real.exp (p 0), tailCoord p) htail
          have hFmul0 : Fmul p = 0 := by simp [Fmul, hF0]
          rw [hFmul0, zero_mul]
          by_cases hpi : p ∈ collarLogOpen c atlas i
          · rw [Set.indicator_of_mem hpi, hF0, mul_zero, zero_mul, zero_mul]
          · rw [Set.indicator_of_notMem hpi]
      · have hge5 : c.eps / 5 ≤ Real.exp (p 0) := by
          calc c.eps / 5 = Real.exp (Real.log (c.eps / 5)) :=
                (Real.exp_log (by linarith [c.eps_pos])).symm
            _ ≤ Real.exp (p 0) := Real.exp_le_exp.mpr (le_of_not_ge hle5)
        have hF0 : F (Real.exp (p 0), tailCoord p) = 0 := hF_rad (Real.exp (p 0), tailCoord p) hge5
        have hFmul0 : Fmul p = 0 := by simp [Fmul, hF0]
        rw [hFmul0, zero_mul]
        by_cases hpi : p ∈ collarLogOpen c atlas i
        · rw [Set.indicator_of_mem hpi, hF0, mul_zero, zero_mul, zero_mul]
        · rw [Set.indicator_of_notMem hpi]
    · have hge5 : c.eps / 5 ≤ Real.exp (p 0) := by
        have hge : c.eps ≤ Real.exp (p 0) := by
          calc c.eps = Real.exp (Real.log c.eps) := (Real.exp_log c.eps_pos).symm
            _ ≤ Real.exp (p 0) := Real.exp_le_exp.mpr (le_of_not_gt hlt)
        linarith [c.eps_pos]
      have hF0 : F (Real.exp (p 0), tailCoord p) = 0 := hF_rad (Real.exp (p 0), tailCoord p) hge5
      have hFmul0 : Fmul p = 0 := by simp [Fmul, hF0]
      rw [hFmul0, zero_mul,
        Set.indicator_of_notMem (fun hm : p ∈ collarLogOpen c atlas i ↦ hlt hm.1)]
  choose TInt hTInt using hterm_int
  choose TCol hTCol using hterm_col
  let FEmb : BChartIdx atlas → Type := fun _ ↦ H^{r}(TauCeti.CoordinateSpace (n + 1), ℂ)
  let T : ConstBSobolevSpace hρ atlas r ℓ →L[ℂ]
      H^{r}(TauCeti.CoordinateSpace (n + 1), ℂ) :=
    ((∑ b : Fin atlas.intCount, TInt b ∘L PiLp.proj (𝕜 := ℂ) 2 FEmb (.inl b)) +
      (∑ j : Fin atlas.bdryCov.count, TCol j ∘L PiLp.proj (𝕜 := ℂ) 2 FEmb (.inr j))) ∘L
      (bSobolevSubmodule hρ atlas r ℓ).subtypeL ∘L
      (uliftHilbertEquiv.{u} _).toContinuousLinearEquiv.toContinuousLinearMap
  refine ⟨T, fun u G hG ↦ ?_⟩
  choose GInt hGInt_eq hGInt_T using fun b ↦ hTInt b u
  choose GCol hGCol_eq hGCol_T using fun j ↦ hTCol j u
  have hT_eq : T (embedDotSmoothConst hρ atlas r ℓ u) =
      (∑ b : Fin atlas.intCount, SchwartzMap.toBesselPotentialSpaceCLM r 2 (GInt b)) +
      (∑ j : Fin atlas.bdryCov.count, SchwartzMap.toBesselPotentialSpaceCLM r 2 (GCol j)) := by
    simp only [T, ContinuousLinearMap.comp_apply, add_apply, FunLike.coe_sum,
      Finset.sum_apply, PiLp.proj_apply, ContinuousLinearEquiv.coe_coe,
      LinearIsometryEquiv.coe_toContinuousLinearEquiv, uliftHilbertEquiv_apply,
      Submodule.coe_subtypeL, Submodule.subtype_apply, embedDotSmoothConst_val_apply,
      bChartLocSchwartz_inl, bChartLocSchwartz_inr, hGInt_T, hGCol_T]
  rw [hT_eq, ← map_sum, ← map_sum, ← map_add]
  congr 1
  ext p
  rw [← hG p]
  simp only [add_apply, sum_apply, hGInt_eq, hGCol_eq]
  by_cases hpi : p ∈ collarLogOpen c atlas i
  · simp only [Set.indicator_of_mem hpi, ← Finset.sum_mul, ← Finset.mul_sum,
      ← Complex.ofReal_sum, ← add_mul, ← mul_add, ← Complex.ofReal_add,
      sum_sq_bWeights atlas (collarRawParam atlas i p), Complex.ofReal_one, mul_one]
  · simp [Set.indicator_of_notMem hpi]

end SmoothMultipliersAndPullbacks

end Microlocal
