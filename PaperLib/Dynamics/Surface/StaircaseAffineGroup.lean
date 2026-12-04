module

public import PaperLib.Dynamics.Surface.AffineVeechSymmetry
public import PaperLib.Dynamics.Surface.StaircaseSlopeReduction
public import PaperLib.Dynamics.Surface.StaircaseUpperTri
import all PaperLib.Dynamics.Surface.AffineVeechSymmetry
import all PaperLib.Dynamics.Surface.InfiniteStaircase

/-!
# Full Affine Derivative Group of Hooper's `λ`-Staircase

This file completes the determination of the orientation-preserving affine derivative group
`oneFormPosAffineDerivSet (lambdaStaircaseSurface lam hlam).form` for every `λ ≥ 2`, proving
equality with Hooper's group `hooperStaircaseAffineGroup lam hlam`.

Building on slope reduction (`StaircaseSlopeReduction.lean`) and upper-triangular
cylinder rigidity (`StaircaseUpperTri.lean`), we cancel the scaling factor via
`scalarGL2 (r₊(λ)^2)^(-m) ∈ hooperStaircaseAffineGroup` and classify upper-unitriangular
elements `B' = [[1, b'], [0, 1]]` via the boundary-limit vertex obstruction locus
`{k * W_n, k * W_n + L_n}` as `Y → 0⁺` and `Y → H_n⁻`.

## Main Results

- `PaperLib.Dynamics.oneFormPosAffineDerivSet_lambdaStaircaseSurface`:
  `oneFormPosAffineDerivSet (lambdaStaircaseSurface lam hlam).form =`
  `(hooperStaircaseAffineGroup lam hlam : Set (GL (Fin 2) ℝ))`.

## References

- W. P. Hooper, *The invariant measures of some infinite interval exchange maps*,
  Geom. Topol. **19** (2015), no. 4, 1895–2038. DOI: `10.2140/gt.2015.19.1895`.
- P. Hubert, W. P. Hooper, and B. Weiss, *Dynamics on the infinite staircase*,
  Discrete Contin. Dyn. Syst. **33** (2013), no. 9, 4341–4347.
  DOI: `10.3934/dcds.2013.33.4341`.
-/

public section

namespace PaperLib.Dynamics

open scoped MatrixGroups
open Filter Topology Complex _root_.Dynamics

/-! ### 3. Boundary Limit Obstruction Characterization -/

private def vCoord' (lam : ℝ) (n : ℤ) (X : ℝ) : Prop :=
  ∃ k : ℤ, X = (k : ℝ) * lambdaStepWidth lam n ∨
    X = (k : ℝ) * lambdaStepWidth lam n + lambdaStaircaseRoot lam ^ (2 * n)

private lemma stepParams_pos {lam : ℝ} (hlam : 2 ≤ lam) (n : ℤ) :
    0 < lambdaStaircaseRoot lam ∧ 0 < lambdaStaircaseRoot lam ^ (2 * n) ∧
      0 < lambdaStaircaseRoot lam ^ (2 * n - 2) ∧ 0 < lambdaStepHeight lam n ∧
      0 < lambdaStepWidth lam n :=
  have hr := lambdaStaircaseRoot_pos hlam
  ⟨hr, zpow_pos hr _, zpow_pos hr _, lambdaStepHeight_pos hlam n, lambdaStepWidth_pos hlam n⟩

private lemma cylPt_tendsto_zero_of_not_vCoord {lam : ℝ} (hlam : 2 ≤ lam) (n : ℤ) (u β : ℝ)
    (hu : ¬ vCoord' lam n u) (q₀ : InfiniteStaircaseRegular) :
    ∃ q : InfiniteStaircaseRegular,
      (if Int.fract (u / lambdaStepWidth lam n) * lambdaStepWidth lam n <
          lambdaStaircaseRoot lam ^ (2 * n)
       then q ∈ (lambdaChartHorizR lam hlam (n + 1)).source
       else q ∈ (lambdaChartHorizL lam hlam (n - 1)).source) ∧
      Tendsto (fun Y : ℝ ↦
        if h : Y ∈ Set.Ioo 0 (lambdaStepHeight lam n) then cylPt hlam n (u + β * Y) h else q₀)
        (𝓝[>] 0) (𝓝 q) := by
  obtain ⟨hr, hL, hR, hH, hW⟩ := stepParams_pos hlam n
  have hW_eq := lambdaStepWidth_eq lam n
  let k : ℤ := ⌊u / lambdaStepWidth lam n⌋
  let u' : ℝ := Int.fract (u / lambdaStepWidth lam n) * lambdaStepWidth lam n
  have hu'_Ico : u' ∈ Set.Ico 0 (lambdaStepWidth lam n) :=
    ⟨mul_nonneg (Int.fract_nonneg _) hW.le,
      (mul_lt_iff_lt_one_left hW).mpr (Int.fract_lt_one _)⟩
  have hu_eq : u = (k : ℝ) * lambdaStepWidth lam n + u' := by
    have hfl := Int.floor_add_fract (u / lambdaStepWidth lam n)
    have := congrArg (· * lambdaStepWidth lam n) hfl
    rw [div_mul_cancel₀ _ hW.ne', add_mul] at this
    exact this.symm
  have hu'_ne0 : u' ≠ 0 := fun h0 ↦ hu ⟨k, Or.inl (by linarith)⟩
  have hu'_neL : u' ≠ lambdaStaircaseRoot lam ^ (2 * n) :=
    fun h1 ↦ hu ⟨k, Or.inr (by linarith)⟩
  rcases lt_or_gt_of_ne hu'_neL with hltL | hgtL
  · have hu'_Ioo : u' ∈ Set.Ioo 0 (lambdaStaircaseRoot lam ^ (2 * n)) :=
      ⟨lt_of_le_of_ne hu'_Ico.1 hu'_ne0.symm, hltL⟩
    let x0 : ℝ := u' / lambdaStaircaseRoot lam ^ (2 * n)
    have hx0 : x0 ∈ Set.Ioo (0 : ℝ) 1 :=
      ⟨div_pos hu'_Ioo.1 hL, (div_lt_one hL).mpr hu'_Ioo.2⟩
    let p0 : StaircaseRegPt :=
      ⟨(n, ⟨x0, hx0.1.le, hx0.2.le.trans (by norm_num)⟩, ⟨0, le_rfl, zero_le_one⟩),
        fun h ↦ by rcases h.1 with h0 | h1 | h2 <;> linarith [hx0.1, hx0.2]⟩
    have hexp : 2 * (n + 1) - 2 = 2 * n := by omega
    have hp0_src : staircaseRegMk p0 ∈ (lambdaChartHorizR lam hlam (n + 1)).source :=
      (mem_lambdaChartHorizR_source_iff hlam (n + 1) p0).mpr
        (Or.inr ⟨by dsimp only [p0]; omega, hx0, ⟨le_rfl, zero_lt_one⟩⟩)
    refine ⟨staircaseRegMk p0, by rw [ite_eq_left hltL]; exact hp0_src, ?_⟩
    have hp0_val : lambdaChartHorizR lam hlam (n + 1) (staircaseRegMk p0) = (u' : ℂ) := by
      rw [lambdaChartHorizR_apply_mk hlam (n + 1)
        (Or.inr ⟨by dsimp only [p0]; omega, hx0, ⟨le_rfl, zero_lt_one⟩⟩)]
      dsimp only [p0, x0]
      apply Complex.ext
      · simp [show n ≠ n + 1 by omega, hexp, -Complex.ofReal_zpow, mul_div_cancel₀ _ hL.ne']
      · simp [show n ≠ n + 1 by omega, -Complex.ofReal_zpow]
    let zf : ℝ → ℂ := fun Y ↦ ((u' + β * Y : ℝ) : ℂ) + (Y : ℂ) * Complex.I
    have hzf_cont : Tendsto zf (𝓝[>] 0) (𝓝 (u' : ℂ)) := by
      have hc : Continuous zf := by fun_prop
      have h0 : zf 0 = (u' : ℂ) := by simp [zf]
      rw [← h0]; exact hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have htend_symm : Tendsto (fun Y ↦ (lambdaChartHorizR lam hlam (n + 1)).symm (zf Y))
        (𝓝[>] 0) (𝓝 (staircaseRegMk p0)) := by
      have hinv := (lambdaChartHorizR lam hlam (n + 1)).continuousOn_invFun.continuousAt
        ((lambdaChartHorizR lam hlam (n + 1)).open_target.mem_nhds
          (hp0_val ▸ (lambdaChartHorizR lam hlam (n + 1)).map_source hp0_src))
      have hsymm : (lambdaChartHorizR lam hlam (n + 1)).symm (u' : ℂ) = staircaseRegMk p0 := by
        rw [← hp0_val, (lambdaChartHorizR lam hlam (n + 1)).left_inv hp0_src]
      exact hsymm ▸ hinv.tendsto.comp hzf_cont
    have hev : (fun Y ↦ (lambdaChartHorizR lam hlam (n + 1)).symm (zf Y)) =ᶠ[𝓝[>] 0]
        (fun Y : ℝ ↦
          if h : Y ∈ Set.Ioo 0 (lambdaStepHeight lam n) then cylPt hlam n (u + β * Y) h
          else q₀) := by
      have hY_ev : ∀ᶠ Y in 𝓝[>] 0, Y ∈ Set.Ioo 0 (lambdaStepHeight lam n) :=
        Ioo_mem_nhdsGT hH
      have hU_ev : ∀ᶠ Y in 𝓝[>] 0,
          u' + β * Y ∈ Set.Ioo 0 (lambdaStaircaseRoot lam ^ (2 * n)) := by
        have hcont_u : ContinuousAt (fun Y : ℝ ↦ u' + β * Y) 0 := by fun_prop
        exact nhdsWithin_le_nhds (hcont_u.preimage_mem_nhds (isOpen_Ioo.mem_nhds
          (by simpa using hu'_Ioo)))
      filter_upwards [hY_ev, hU_ev] with Y hY hU
      rw [dite_eq_left hY]
      have hxY : (u' + β * Y) / lambdaStaircaseRoot lam ^ (2 * n) ∈ Set.Ioo (0 : ℝ) 1 :=
        ⟨div_pos hU.1 hL, (div_lt_one hL).mpr hU.2⟩
      have hyY : Y / lambdaStepHeight lam n ∈ Set.Ioo (0 : ℝ) 1 :=
        ⟨div_pos hY.1 hH, (div_lt_one hH).mpr hY.2⟩
      let pY : StaircaseRegPt :=
        ⟨(n, ⟨(u' + β * Y) / lambdaStaircaseRoot lam ^ (2 * n), hxY.1.le,
            hxY.2.le.trans (by norm_num)⟩,
          ⟨Y / lambdaStepHeight lam n, hyY.1.le, hyY.2.le⟩),
          fun h ↦ by rcases h.2 with h0 | h1 <;> linarith [hyY.1, hyY.2]⟩
      have hpY_src : staircaseRegMk pY ∈ (lambdaChartHorizR lam hlam (n + 1)).source :=
        (mem_lambdaChartHorizR_source_iff hlam (n + 1) pY).mpr
          (Or.inr ⟨by dsimp only [pY]; omega, hxY, ⟨hyY.1.le, hyY.2⟩⟩)
      have hpY_val : lambdaChartHorizR lam hlam (n + 1) (staircaseRegMk pY) = zf Y := by
        rw [lambdaChartHorizR_apply_mk hlam (n + 1)
          (Or.inr ⟨by dsimp only [pY]; omega, hxY, ⟨hyY.1.le, hyY.2⟩⟩)]
        dsimp only [pY, zf]
        apply Complex.ext
        · simp [show n ≠ n + 1 by omega, hexp, -Complex.ofReal_zpow, mul_div_cancel₀ _ hL.ne']
        · simp [show n ≠ n + 1 by omega, show n + 1 - 1 = n by omega, -Complex.ofReal_zpow,
            mul_div_cancel₀ _ hH.ne']
      have hsymm : (lambdaChartHorizR lam hlam (n + 1)).symm (zf Y) = staircaseRegMk pY := by
        rw [← hpY_val, (lambdaChartHorizR lam hlam (n + 1)).left_inv hpY_src]
      rw [hsymm]
      have hcyl : cylPt hlam n (u + β * Y) hY = cylPt hlam n (u' + β * Y) hY := by
        rw [cylPt_eq_iff]; exact ⟨⟨k, by rw [hu_eq]; ring⟩, rfl⟩
      rw [hcyl]
      have hInt_pY : staircaseRegMk pY ∈ (lambdaChartInt lam hlam n).source :=
        (mem_lambdaChartInt_source_iff hlam n pY).mpr
          ⟨rfl, ⟨hxY.1, hxY.2.trans one_lt_two⟩, hyY⟩
      have hpair := cylPt_mem_lambdaChartInt hlam n ⟨hU.1, hU.2.trans (by linarith)⟩ hY
      refine (lambdaChartInt lam hlam n).injOn hInt_pY hpair.1 ?_
      rw [lambdaChartInt_apply_mk hlam n rfl ⟨hxY.1, hxY.2.trans one_lt_two⟩ hyY, hpair.2]
      apply Complex.ext
      · simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
          sub_self, add_zero, lambdaStaircaseStepX_eq, pY, hxY.2.le, ↓reduceIte,
          mul_div_cancel₀ _ hL.ne']
      · simp only [add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero,
          add_zero, zero_add, pY, mul_div_cancel₀ _ hH.ne']
    exact htend_symm.congr' hev
  · have hu'_Ioo : u' ∈ Set.Ioo (lambdaStaircaseRoot lam ^ (2 * n)) (lambdaStepWidth lam n) :=
      ⟨hgtL, hu'_Ico.2⟩
    let x0 : ℝ :=
      1 + (u' - lambdaStaircaseRoot lam ^ (2 * n)) / lambdaStaircaseRoot lam ^ (2 * n - 2)
    have hfr0 : (u' - lambdaStaircaseRoot lam ^ (2 * n)) / lambdaStaircaseRoot lam ^ (2 * n - 2) ∈
        Set.Ioo (0 : ℝ) 1 := ⟨div_pos (sub_pos.mpr hu'_Ioo.1) hR,
      (div_lt_one hR).mpr (by linarith [hu'_Ioo.2])⟩
    have hx0 : x0 ∈ Set.Ioo (1 : ℝ) 2 := ⟨by linarith [hfr0.1], by linarith [hfr0.2]⟩
    let p0 : StaircaseRegPt :=
      ⟨(n, ⟨x0, by linarith [hx0.1], hx0.2.le⟩, ⟨0, le_rfl, zero_le_one⟩),
        fun h ↦ by rcases h.1 with h0 | h1 | h2 <;> linarith [hx0.1, hx0.2]⟩
    have hexp : 2 * (n - 1) = 2 * n - 2 := by omega
    have hp0_src : staircaseRegMk p0 ∈ (lambdaChartHorizL lam hlam (n - 1)).source :=
      (mem_lambdaChartHorizL_source_iff hlam (n - 1) p0).mpr
        (Or.inr ⟨by dsimp only [p0]; omega, hx0, ⟨le_rfl, zero_lt_one⟩⟩)
    refine ⟨staircaseRegMk p0, by rw [ite_eq_right (not_lt.mpr hgtL.le)]; exact hp0_src, ?_⟩
    have hp0_val : lambdaChartHorizL lam hlam (n - 1) (staircaseRegMk p0) =
        ((u' - lambdaStaircaseRoot lam ^ (2 * n) : ℝ) : ℂ) := by
      rw [lambdaChartHorizL_apply_mk hlam (n - 1)
        (Or.inr ⟨by dsimp only [p0]; omega, hx0, ⟨le_rfl, zero_lt_one⟩⟩)]
      dsimp only [p0, x0]
      apply Complex.ext
      · simp [show n ≠ n - 1 by omega, hexp, -Complex.ofReal_zpow, add_sub_cancel_left,
          mul_div_cancel₀ _ hR.ne']
      · simp [show n ≠ n - 1 by omega, -Complex.ofReal_zpow]
    let zf : ℝ → ℂ := fun Y ↦
      ((u' - lambdaStaircaseRoot lam ^ (2 * n) + β * Y : ℝ) : ℂ) + (Y : ℂ) * Complex.I
    have hzf_cont : Tendsto zf (𝓝[>] 0)
        (𝓝 ((u' - lambdaStaircaseRoot lam ^ (2 * n) : ℝ) : ℂ)) := by
      have hc : Continuous zf := by fun_prop
      have h0 : zf 0 = ((u' - lambdaStaircaseRoot lam ^ (2 * n) : ℝ) : ℂ) := by simp [zf]
      rw [← h0]; exact hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have htend_symm : Tendsto (fun Y ↦ (lambdaChartHorizL lam hlam (n - 1)).symm (zf Y))
        (𝓝[>] 0) (𝓝 (staircaseRegMk p0)) := by
      have hinv := (lambdaChartHorizL lam hlam (n - 1)).continuousOn_invFun.continuousAt
        ((lambdaChartHorizL lam hlam (n - 1)).open_target.mem_nhds
          (hp0_val ▸ (lambdaChartHorizL lam hlam (n - 1)).map_source hp0_src))
      have hsymm : (lambdaChartHorizL lam hlam (n - 1)).symm
          ((u' - lambdaStaircaseRoot lam ^ (2 * n) : ℝ) : ℂ) = staircaseRegMk p0 := by
        rw [← hp0_val, (lambdaChartHorizL lam hlam (n - 1)).left_inv hp0_src]
      exact hsymm ▸ hinv.tendsto.comp hzf_cont
    have hev : (fun Y ↦ (lambdaChartHorizL lam hlam (n - 1)).symm (zf Y)) =ᶠ[𝓝[>] 0]
        (fun Y : ℝ ↦
          if h : Y ∈ Set.Ioo 0 (lambdaStepHeight lam n) then cylPt hlam n (u + β * Y) h
          else q₀) := by
      have hY_ev : ∀ᶠ Y in 𝓝[>] 0, Y ∈ Set.Ioo 0 (lambdaStepHeight lam n) :=
        Ioo_mem_nhdsGT hH
      have hU_ev : ∀ᶠ Y in 𝓝[>] 0,
          u' + β * Y ∈ Set.Ioo (lambdaStaircaseRoot lam ^ (2 * n)) (lambdaStepWidth lam n) := by
        have hcont_u : ContinuousAt (fun Y : ℝ ↦ u' + β * Y) 0 := by fun_prop
        exact nhdsWithin_le_nhds (hcont_u.preimage_mem_nhds (isOpen_Ioo.mem_nhds
          (by simpa using hu'_Ioo)))
      filter_upwards [hY_ev, hU_ev] with Y hY hU
      rw [dite_eq_left hY]
      have hfrY : (u' + β * Y - lambdaStaircaseRoot lam ^ (2 * n)) /
          lambdaStaircaseRoot lam ^ (2 * n - 2) ∈ Set.Ioo (0 : ℝ) 1 :=
        ⟨div_pos (sub_pos.mpr hU.1) hR, (div_lt_one hR).mpr (by linarith [hU.2])⟩
      have hxY : 1 + (u' + β * Y - lambdaStaircaseRoot lam ^ (2 * n)) /
          lambdaStaircaseRoot lam ^ (2 * n - 2) ∈ Set.Ioo (1 : ℝ) 2 :=
        ⟨by linarith [hfrY.1], by linarith [hfrY.2]⟩
      have hyY : Y / lambdaStepHeight lam n ∈ Set.Ioo (0 : ℝ) 1 :=
        ⟨div_pos hY.1 hH, (div_lt_one hH).mpr hY.2⟩
      let pY : StaircaseRegPt :=
        ⟨(n, ⟨1 + (u' + β * Y - lambdaStaircaseRoot lam ^ (2 * n)) /
            lambdaStaircaseRoot lam ^ (2 * n - 2), by linarith [hxY.1], hxY.2.le⟩,
          ⟨Y / lambdaStepHeight lam n, hyY.1.le, hyY.2.le⟩),
          fun h ↦ by rcases h.2 with h0 | h1 <;> linarith [hyY.1, hyY.2]⟩
      have hpY_src : staircaseRegMk pY ∈ (lambdaChartHorizL lam hlam (n - 1)).source :=
        (mem_lambdaChartHorizL_source_iff hlam (n - 1) pY).mpr
          (Or.inr ⟨by dsimp only [pY]; omega, hxY, ⟨hyY.1.le, hyY.2⟩⟩)
      have hpY_val : lambdaChartHorizL lam hlam (n - 1) (staircaseRegMk pY) = zf Y := by
        rw [lambdaChartHorizL_apply_mk hlam (n - 1)
          (Or.inr ⟨by dsimp only [pY]; omega, hxY, ⟨hyY.1.le, hyY.2⟩⟩)]
        dsimp only [pY, zf]
        apply Complex.ext
        · simp [show n ≠ n - 1 by omega, hexp, -Complex.ofReal_zpow, add_sub_cancel_left,
            mul_div_cancel₀ _ hR.ne']; ring
        · simp [show n ≠ n - 1 by omega, show n - 1 + 1 = n by omega, -Complex.ofReal_zpow,
            mul_div_cancel₀ _ hH.ne']
      have hsymm : (lambdaChartHorizL lam hlam (n - 1)).symm (zf Y) = staircaseRegMk pY := by
        rw [← hpY_val, (lambdaChartHorizL lam hlam (n - 1)).left_inv hpY_src]
      rw [hsymm]
      have hcyl : cylPt hlam n (u + β * Y) hY = cylPt hlam n (u' + β * Y) hY := by
        rw [cylPt_eq_iff]; exact ⟨⟨k, by rw [hu_eq]; ring⟩, rfl⟩
      rw [hcyl]
      have hInt_pY : staircaseRegMk pY ∈ (lambdaChartInt lam hlam n).source :=
        (mem_lambdaChartInt_source_iff hlam n pY).mpr
          ⟨rfl, ⟨by linarith [hxY.1], hxY.2⟩, hyY⟩
      have hpair := cylPt_mem_lambdaChartInt hlam n ⟨hL.trans hU.1, hU.2⟩ hY
      refine (lambdaChartInt lam hlam n).injOn hInt_pY hpair.1 ?_
      rw [lambdaChartInt_apply_mk hlam n rfl ⟨by linarith [hxY.1], hxY.2⟩ hyY, hpair.2]
      apply Complex.ext
      · simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
          sub_self, add_zero, lambdaStaircaseStepX_eq, pY, not_le.mpr hxY.1, ↓reduceIte,
          add_sub_cancel_left, mul_div_cancel₀ _ hR.ne']
        ring
      · simp only [add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero,
          add_zero, zero_add, pY, mul_div_cancel₀ _ hH.ne']
    exact htend_symm.congr' hev

private lemma cylPt_not_tendsto_zero_of_vCoord {lam : ℝ} (hlam : 2 ≤ lam) (n : ℤ) (u β : ℝ)
    (hu : vCoord' lam n u) (q₀ : InfiniteStaircaseRegular) :
    ¬ ∃ q : InfiniteStaircaseRegular,
      Tendsto (fun Y : ℝ ↦
        if h : Y ∈ Set.Ioo 0 (lambdaStepHeight lam n) then cylPt hlam n (u + β * Y) h else q₀)
        (𝓝[>] 0) (𝓝 q) := by
  rintro ⟨q, hq⟩
  obtain ⟨hr, hL, hR, hH, hW⟩ := stepParams_pos hlam n
  have hW_eq := lambdaStepWidth_eq lam n
  obtain ⟨⟨j, c⟩, hq_src⟩ := exists_lambdaChartIdx_mem_source lam hlam q
  let g : ℝ → InfiniteStaircaseRegular := fun Y ↦
    if h : Y ∈ Set.Ioo 0 (lambdaStepHeight lam n) then cylPt hlam n (u + β * Y) h else q₀
  have hev_src : ∀ᶠ Y in 𝓝[>] 0, g Y ∈ (lambdaChartIdx lam hlam (j, c)).source :=
    hq.eventually ((lambdaChartIdx lam hlam (j, c)).open_source.mem_nhds hq_src)
  have hev_Y : ∀ᶠ Y in 𝓝[>] 0, Y ∈ Set.Ioo 0 (lambdaStepHeight lam n) := Ioo_mem_nhdsGT hH
  have hchart_tend : Tendsto (fun Y ↦ lambdaChartIdx lam hlam (j, c) (g Y))
      (𝓝[>] 0) (𝓝 (lambdaChartIdx lam hlam (j, c) q)) :=
    ((lambdaChartIdx lam hlam (j, c)).continuousOn.continuousAt
      ((lambdaChartIdx lam hlam (j, c)).open_source.mem_nhds hq_src)).tendsto.comp hq
  fin_cases c
  · -- `lambdaChartInt j`
    have him_ev : (fun Y ↦ (lambdaChartInt lam hlam j (g Y)).im) =ᶠ[𝓝[>] 0] id := by
      filter_upwards [hev_src, hev_Y] with Y hsrc hY
      change (lambdaChartInt lam hlam j (if h : Y ∈ Set.Ioo 0 (lambdaStepHeight lam n)
        then cylPt hlam n (u + β * Y) h else q₀)).im = Y
      dsimp only [g] at hsrc; rw [dite_eq_left hY] at hsrc ⊢
      have ⟨_, _, _, hE⟩ := cylPt_eq_staircaseRegMk hlam n (u + β * Y) hY; rw [hE] at hsrc ⊢
      have hs := (mem_lambdaChartInt_source_iff hlam j _).mp hsrc
      rw [lambdaChartInt_apply_mk hlam j hs.1 hs.2.1 hs.2.2]
      have hjn : j = n := hs.1.symm; subst hjn
      simp [mul_div_cancel₀ _ hH.ne']
    have ht1 := Complex.continuous_im.continuousAt.tendsto.comp hchart_tend
    have ht2 : Tendsto (id : ℝ → ℝ) (𝓝[>] 0) (𝓝 0) :=
      continuous_id.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    exact (chartInt_im_mem_Ioo hlam j hq_src).1.ne'
      (tendsto_nhds_unique ht1 (ht2.congr' him_ev.symm))
  · -- `lambdaChartVert j`
    have him_ev : (fun Y ↦ (lambdaChartVert lam hlam j (g Y)).im) =ᶠ[𝓝[>] 0] id := by
      filter_upwards [hev_src, hev_Y] with Y hsrc hY
      change (lambdaChartVert lam hlam j (if h : Y ∈ Set.Ioo 0 (lambdaStepHeight lam n)
        then cylPt hlam n (u + β * Y) h else q₀)).im = Y
      dsimp only [g] at hsrc; rw [dite_eq_left hY] at hsrc ⊢
      have ⟨_, _, _, hE⟩ := cylPt_eq_staircaseRegMk hlam n (u + β * Y) hY; rw [hE] at hsrc ⊢
      have hs := (mem_lambdaChartVert_source_iff hlam j _).mp hsrc
      rw [lambdaChartVert_apply_mk hlam j hs.1 hs.2.1 hs.2.2]
      have hjn : j = n := hs.1.symm; subst hjn
      simp [mul_div_cancel₀ _ hH.ne']
    have ht1 := Complex.continuous_im.continuousAt.tendsto.comp hchart_tend
    have ht2 : Tendsto (id : ℝ → ℝ) (𝓝[>] 0) (𝓝 0) :=
      continuous_id.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    exact (chartVert_im_mem_Ioo hlam j hq_src).1.ne'
      (tendsto_nhds_unique ht1 (ht2.congr' him_ev.symm))
  · -- `lambdaChartHorizL j`
    obtain ⟨Y₀, hsrc₀, hY₀⟩ := (hev_src.and hev_Y).exists
    change g Y₀ ∈ (lambdaChartHorizL lam hlam j).source at hsrc₀
    dsimp only [g] at hsrc₀; rw [dite_eq_left hY₀] at hsrc₀
    have ⟨_, _, _, hE₀⟩ := cylPt_eq_staircaseRegMk hlam n (u + β * Y₀) hY₀; rw [hE₀] at hsrc₀
    rcases (mem_lambdaChartHorizL_source_iff hlam j _).mp hsrc₀ with
      ⟨hjn, _, _⟩ | ⟨hjn, _, _⟩
    · -- `j = n`: `.im = Y - H_n → -H_n`
      have hjn' : j = n := hjn.symm; subst hjn'
      have him_ev : (fun Y ↦ (lambdaChartHorizL lam hlam j (g Y)).im) =ᶠ[𝓝[>] 0]
          (fun Y ↦ Y - lambdaStepHeight lam j) := by
        filter_upwards [hev_src, hev_Y] with Y hsrc hY
        change (lambdaChartHorizL lam hlam j (if h : Y ∈ Set.Ioo 0 (lambdaStepHeight lam j)
          then cylPt hlam j (u + β * Y) h else q₀)).im = _
        dsimp only [g] at hsrc; rw [dite_eq_left hY] at hsrc ⊢
        have ⟨_, _, _, hE⟩ := cylPt_eq_staircaseRegMk hlam j (u + β * Y) hY; rw [hE] at hsrc ⊢
        have hs := (mem_lambdaChartHorizL_source_iff hlam j _).mp hsrc
        rw [lambdaChartHorizL_apply_mk hlam j hs]
        simp only [↓reduceIte, add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re,
          mul_zero, add_zero, zero_add, mul_sub, mul_div_cancel₀ _ hH.ne', mul_one]
      have ht1 := Complex.continuous_im.continuousAt.tendsto.comp hchart_tend
      have ht2 : Tendsto (fun Y ↦ Y - lambdaStepHeight lam j) (𝓝[>] 0)
          (𝓝 (-lambdaStepHeight lam j)) := by
        have := ((by fun_prop : Continuous fun Y : ℝ ↦ Y - lambdaStepHeight lam j).continuousAt
          (x := 0)).tendsto
        simpa using this.mono_left nhdsWithin_le_nhds
      exact (horizL_re_mem_Ioo hlam j hq_src).2.1.ne'
        (tendsto_nhds_unique ht1 (ht2.congr' him_ev.symm))
    · -- `n = j + 1`: `.re` tends to `0` or `r^(2*j)`
      have hjn' : j = n - 1 := by dsimp only at hjn; omega
      subst hjn'
      have hexp : 2 * (n - 1) = 2 * n - 2 := by omega
      have hsmall : ∀ᶠ Y in 𝓝[>] 0, |β * Y| < min (lambdaStaircaseRoot lam ^ (2 * n))
          (lambdaStaircaseRoot lam ^ (2 * n - 2)) := by
        have hpos : 0 < min (lambdaStaircaseRoot lam ^ (2 * n))
            (lambdaStaircaseRoot lam ^ (2 * n - 2)) := lt_min hL hR
        have hc : ContinuousAt (fun Y : ℝ ↦ |β * Y|) 0 := by fun_prop
        exact nhdsWithin_le_nhds (hc.preimage_mem_nhds (Iio_mem_nhds (by simpa using hpos)))
      obtain ⟨k, hk | hk⟩ := hu
      · -- `u = k * W_n`: since `x ∈ (1, 2)`, `β * Y < 0` and `re = R_n + β * Y → R_n`
        have hre_ev : (fun Y ↦ (lambdaChartHorizL lam hlam (n - 1) (g Y)).re) =ᶠ[𝓝[>] 0]
            (fun Y ↦ lambdaStaircaseRoot lam ^ (2 * n - 2) + β * Y) := by
          filter_upwards [hev_src, hev_Y, hsmall] with Y hsrc hY hsm
          change (lambdaChartHorizL lam hlam (n - 1)
            (if h : Y ∈ Set.Ioo 0 (lambdaStepHeight lam n)
            then cylPt hlam n (u + β * Y) h else q₀)).re = _
          dsimp only [g] at hsrc; rw [dite_eq_left hY] at hsrc ⊢
          have hcyl : cylPt hlam n (u + β * Y) hY = cylPt hlam n (β * Y) hY := by
            rw [cylPt_eq_iff]; exact ⟨⟨k, by rw [hk]; ring⟩, rfl⟩
          rw [hcyl] at hsrc ⊢
          have ⟨_, _, _, hE⟩ := cylPt_eq_staircaseRegMk hlam n (β * Y) hY; rw [hE] at hsrc ⊢
          have hs := (mem_lambdaChartHorizL_source_iff hlam (n - 1) _).mp hsrc
          have hx12 : lambdaStaircaseStepXInv lam n
              (Int.fract ((β * Y) / lambdaStepWidth lam n) * lambdaStepWidth lam n) ∈
              Set.Ioo (1 : ℝ) 2 := by
            rcases hs with ⟨hbad, _, _⟩ | ⟨_, hx, _⟩
            · dsimp only at hbad; omega
            · exact hx
          have hfr_gt : lambdaStaircaseRoot lam ^ (2 * n) <
              Int.fract ((β * Y) / lambdaStepWidth lam n) * lambdaStepWidth lam n := by
            rw [← lambdaStaircaseStepX_right_inv hlam n
              (Int.fract ((β * Y) / lambdaStepWidth lam n) * lambdaStepWidth lam n)]
            simp only [lambdaStaircaseStepX_eq, not_le.mpr hx12.1, ↓reduceIte]
            nlinarith [hx12.1, hR]
          have hβY_neg : β * Y < 0 := by
            by_contra hnn; push Not at hnn
            have hltL : β * Y < lambdaStaircaseRoot lam ^ (2 * n) :=
              (le_abs_self _).trans_lt (hsm.trans_le (min_le_left _ _))
            have hfr : Int.fract ((β * Y) / lambdaStepWidth lam n) * lambdaStepWidth lam n =
                β * Y := by
              rw [Int.fract_eq_self.mpr
                ⟨div_nonneg hnn hW.le, (div_lt_one hW).mpr (by linarith)⟩,
                div_mul_cancel₀ _ hW.ne']
            linarith
          have hfr_eq : Int.fract ((β * Y) / lambdaStepWidth lam n) * lambdaStepWidth lam n =
              lambdaStepWidth lam n + β * Y := by
            have hneg_lt : -lambdaStepWidth lam n < β * Y := by
              have := (abs_lt.mp (hsm.trans_le (min_le_right _ _))).1; linarith
            have hfl : ⌊(β * Y) / lambdaStepWidth lam n⌋ = -1 := by
              rw [Int.floor_eq_iff]; constructor
              · rw [le_div_iff₀ hW]; push_cast; linarith
              · rw [div_lt_iff₀ hW]; push_cast; linarith
            have := Int.floor_add_fract ((β * Y) / lambdaStepWidth lam n)
            rw [hfl] at this
            have hm := congrArg (· * lambdaStepWidth lam n) this
            rw [div_mul_cancel₀ _ hW.ne', add_mul] at hm; push_cast at hm; linarith
          rw [lambdaChartHorizL_apply_mk hlam (n - 1) hs]
          simp only [show n ≠ n - 1 by omega, ↓reduceIte, add_re, ofReal_re, mul_re, I_re,
            mul_zero, ofReal_im, I_im, mul_one, sub_self, add_zero, hexp]
          have hStep := lambdaStaircaseStepX_right_inv hlam n
            (Int.fract ((β * Y) / lambdaStepWidth lam n) * lambdaStepWidth lam n)
          simp only [lambdaStaircaseStepX_eq, not_le.mpr hx12.1, ↓reduceIte] at hStep
          linarith
        have ht1 := Complex.continuous_re.continuousAt.tendsto.comp hchart_tend
        have ht2 : Tendsto (fun Y ↦ lambdaStaircaseRoot lam ^ (2 * n - 2) + β * Y) (𝓝[>] 0)
            (𝓝 (lambdaStaircaseRoot lam ^ (2 * (n - 1)))) := by
          rw [hexp]
          have := ((by fun_prop : Continuous fun Y : ℝ ↦
            lambdaStaircaseRoot lam ^ (2 * n - 2) + β * Y).continuousAt (x := 0)).tendsto
          simpa using this.mono_left nhdsWithin_le_nhds
        exact (horizL_re_mem_Ioo hlam (n - 1) hq_src).1.2.ne
          (tendsto_nhds_unique ht1 (ht2.congr' hre_ev.symm))
      · -- `u = k * W_n + L_n`: `x ∈ (1, 2)` implies `β * Y > 0` and `re = β * Y → 0`
        have hre_ev : (fun Y ↦ (lambdaChartHorizL lam hlam (n - 1) (g Y)).re) =ᶠ[𝓝[>] 0]
            (fun Y ↦ β * Y) := by
          filter_upwards [hev_src, hev_Y, hsmall] with Y hsrc hY hsm
          change (lambdaChartHorizL lam hlam (n - 1)
            (if h : Y ∈ Set.Ioo 0 (lambdaStepHeight lam n)
            then cylPt hlam n (u + β * Y) h else q₀)).re = _
          dsimp only [g] at hsrc; rw [dite_eq_left hY] at hsrc ⊢
          have hcyl : cylPt hlam n (u + β * Y) hY =
              cylPt hlam n (lambdaStaircaseRoot lam ^ (2 * n) + β * Y) hY := by
            rw [cylPt_eq_iff]; exact ⟨⟨k, by rw [hk]; ring⟩, rfl⟩
          rw [hcyl] at hsrc ⊢
          have ⟨_, _, _, hE⟩ := cylPt_eq_staircaseRegMk hlam n
            (lambdaStaircaseRoot lam ^ (2 * n) + β * Y) hY
          rw [hE] at hsrc ⊢
          have hs := (mem_lambdaChartHorizL_source_iff hlam (n - 1) _).mp hsrc
          have hx12 : lambdaStaircaseStepXInv lam n
              (Int.fract ((lambdaStaircaseRoot lam ^ (2 * n) + β * Y) / lambdaStepWidth lam n) *
                lambdaStepWidth lam n) ∈ Set.Ioo (1 : ℝ) 2 := by
            rcases hs with ⟨hbad, _, _⟩ | ⟨_, hx, _⟩
            · dsimp only at hbad; omega
            · exact hx
          have hfr_eq : Int.fract ((lambdaStaircaseRoot lam ^ (2 * n) + β * Y) /
              lambdaStepWidth lam n) * lambdaStepWidth lam n =
              lambdaStaircaseRoot lam ^ (2 * n) + β * Y := by
            have h1 := (abs_lt.mp (hsm.trans_le (min_le_left _ _))).1
            have h2 := (abs_lt.mp (hsm.trans_le (min_le_right _ _))).2
            rw [Int.fract_eq_self.mpr ⟨div_nonneg (by linarith) hW.le,
              (div_lt_one hW).mpr (by linarith)⟩, div_mul_cancel₀ _ hW.ne']
          rw [lambdaChartHorizL_apply_mk hlam (n - 1) hs]
          simp only [show n ≠ n - 1 by omega, ↓reduceIte, add_re, ofReal_re, mul_re, I_re,
            mul_zero, ofReal_im, I_im, mul_one, sub_self, add_zero, hexp]
          have hStep := lambdaStaircaseStepX_right_inv hlam n
            (Int.fract ((lambdaStaircaseRoot lam ^ (2 * n) + β * Y) / lambdaStepWidth lam n) *
              lambdaStepWidth lam n)
          simp only [lambdaStaircaseStepX_eq, not_le.mpr hx12.1, ↓reduceIte] at hStep
          linarith
        have ht1 := Complex.continuous_re.continuousAt.tendsto.comp hchart_tend
        have ht2 : Tendsto (fun Y ↦ β * Y) (𝓝[>] 0) (𝓝 0) := by
          have := ((by fun_prop : Continuous fun Y : ℝ ↦ β * Y).continuousAt (x := 0)).tendsto
          simpa using this.mono_left nhdsWithin_le_nhds
        exact (horizL_re_mem_Ioo hlam (n - 1) hq_src).1.1.ne'
          (tendsto_nhds_unique ht1 (ht2.congr' hre_ev.symm))
  · -- `lambdaChartHorizR j`
    obtain ⟨Y₀, hsrc₀, hY₀⟩ := (hev_src.and hev_Y).exists
    change g Y₀ ∈ (lambdaChartHorizR lam hlam j).source at hsrc₀
    dsimp only [g] at hsrc₀; rw [dite_eq_left hY₀] at hsrc₀
    have ⟨_, _, _, hE₀⟩ := cylPt_eq_staircaseRegMk hlam n (u + β * Y₀) hY₀; rw [hE₀] at hsrc₀
    rcases (mem_lambdaChartHorizR_source_iff hlam j _).mp hsrc₀ with
      ⟨hjn, _, _⟩ | ⟨hjn, _, _⟩
    · -- `j = n`: `.im = Y - H_n → -H_n`
      have hjn' : j = n := hjn.symm; subst hjn'
      have him_ev : (fun Y ↦ (lambdaChartHorizR lam hlam j (g Y)).im) =ᶠ[𝓝[>] 0]
          (fun Y ↦ Y - lambdaStepHeight lam j) := by
        filter_upwards [hev_src, hev_Y] with Y hsrc hY
        change (lambdaChartHorizR lam hlam j (if h : Y ∈ Set.Ioo 0 (lambdaStepHeight lam j)
          then cylPt hlam j (u + β * Y) h else q₀)).im = _
        dsimp only [g] at hsrc; rw [dite_eq_left hY] at hsrc ⊢
        have ⟨_, _, _, hE⟩ := cylPt_eq_staircaseRegMk hlam j (u + β * Y) hY; rw [hE] at hsrc ⊢
        have hs := (mem_lambdaChartHorizR_source_iff hlam j _).mp hsrc
        rw [lambdaChartHorizR_apply_mk hlam j hs]
        simp only [↓reduceIte, add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re,
          mul_zero, add_zero, zero_add, mul_sub, mul_div_cancel₀ _ hH.ne', mul_one]
      have ht1 := Complex.continuous_im.continuousAt.tendsto.comp hchart_tend
      have ht2 : Tendsto (fun Y ↦ Y - lambdaStepHeight lam j) (𝓝[>] 0)
          (𝓝 (-lambdaStepHeight lam j)) := by
        have := ((by fun_prop : Continuous fun Y : ℝ ↦ Y - lambdaStepHeight lam j).continuousAt
          (x := 0)).tendsto
        simpa using this.mono_left nhdsWithin_le_nhds
      exact (horizR_re_mem_Ioo hlam j hq_src).2.1.ne'
        (tendsto_nhds_unique ht1 (ht2.congr' him_ev.symm))
    · -- `n = j - 1`: `.re` tends to `0` or `L_n`
      have hjn' : j = n + 1 := by dsimp only at hjn; omega
      subst hjn'
      have hexp : 2 * (n + 1) - 2 = 2 * n := by omega
      have hsmall : ∀ᶠ Y in 𝓝[>] 0, |β * Y| < min (lambdaStaircaseRoot lam ^ (2 * n))
          (lambdaStaircaseRoot lam ^ (2 * n - 2)) := by
        have hpos : 0 < min (lambdaStaircaseRoot lam ^ (2 * n))
            (lambdaStaircaseRoot lam ^ (2 * n - 2)) := lt_min hL hR
        have hc : ContinuousAt (fun Y : ℝ ↦ |β * Y|) 0 := by fun_prop
        exact nhdsWithin_le_nhds (hc.preimage_mem_nhds (Iio_mem_nhds (by simpa using hpos)))
      obtain ⟨k, hk | hk⟩ := hu
      · -- `u = k * W_n`: `x ∈ (0, 1)` implies `β * Y > 0` and `re = β * Y → 0`
        have hre_ev : (fun Y ↦ (lambdaChartHorizR lam hlam (n + 1) (g Y)).re) =ᶠ[𝓝[>] 0]
            (fun Y ↦ β * Y) := by
          filter_upwards [hev_src, hev_Y, hsmall] with Y hsrc hY hsm
          change (lambdaChartHorizR lam hlam (n + 1)
            (if h : Y ∈ Set.Ioo 0 (lambdaStepHeight lam n)
            then cylPt hlam n (u + β * Y) h else q₀)).re = _
          dsimp only [g] at hsrc; rw [dite_eq_left hY] at hsrc ⊢
          have hcyl : cylPt hlam n (u + β * Y) hY = cylPt hlam n (β * Y) hY := by
            rw [cylPt_eq_iff]; exact ⟨⟨k, by rw [hk]; ring⟩, rfl⟩
          rw [hcyl] at hsrc ⊢
          have ⟨_, _, _, hE⟩ := cylPt_eq_staircaseRegMk hlam n (β * Y) hY; rw [hE] at hsrc ⊢
          have hs := (mem_lambdaChartHorizR_source_iff hlam (n + 1) _).mp hsrc
          have hx01 : lambdaStaircaseStepXInv lam n
              (Int.fract ((β * Y) / lambdaStepWidth lam n) * lambdaStepWidth lam n) ∈
              Set.Ioo (0 : ℝ) 1 := by
            rcases hs with ⟨hbad, _, _⟩ | ⟨_, hx, _⟩
            · dsimp only at hbad; omega
            · exact hx
          have hfr_lt : Int.fract ((β * Y) / lambdaStepWidth lam n) * lambdaStepWidth lam n <
              lambdaStaircaseRoot lam ^ (2 * n) := by
            rw [← lambdaStaircaseStepX_right_inv hlam n
              (Int.fract ((β * Y) / lambdaStepWidth lam n) * lambdaStepWidth lam n)]
            simp only [lambdaStaircaseStepX_eq, hx01.2.le, ↓reduceIte]
            nlinarith [hx01.2, hL]
          have hβY_pos : 0 ≤ β * Y := by
            by_contra hneg; push Not at hneg
            have hgt : -lambdaStepWidth lam n < β * Y := by
              have := (abs_lt.mp (hsm.trans_le (min_le_right _ _))).1; linarith
            have hfl : ⌊(β * Y) / lambdaStepWidth lam n⌋ = -1 := by
              rw [Int.floor_eq_iff]; constructor
              · rw [le_div_iff₀ hW]; push_cast; linarith
              · rw [div_lt_iff₀ hW]; push_cast; linarith
            have := Int.floor_add_fract ((β * Y) / lambdaStepWidth lam n)
            rw [hfl] at this
            have hm := congrArg (· * lambdaStepWidth lam n) this
            rw [div_mul_cancel₀ _ hW.ne', add_mul] at hm; push_cast at hm
            have := (abs_lt.mp (hsm.trans_le (min_le_right _ _))).1; linarith
          have hfr_eq : Int.fract ((β * Y) / lambdaStepWidth lam n) * lambdaStepWidth lam n =
              β * Y := by
            have hlt : β * Y < lambdaStaircaseRoot lam ^ (2 * n) :=
              (le_abs_self _).trans_lt (hsm.trans_le (min_le_left _ _))
            rw [Int.fract_eq_self.mpr
              ⟨div_nonneg hβY_pos hW.le, (div_lt_one hW).mpr (by linarith)⟩,
              div_mul_cancel₀ _ hW.ne']
          rw [lambdaChartHorizR_apply_mk hlam (n + 1) hs]
          simp only [show n ≠ n + 1 by omega, ↓reduceIte, add_re, ofReal_re, mul_re, I_re,
            mul_zero, ofReal_im, I_im, mul_one, sub_self, add_zero, hexp]
          have hStep := lambdaStaircaseStepX_right_inv hlam n
            (Int.fract ((β * Y) / lambdaStepWidth lam n) * lambdaStepWidth lam n)
          simp only [lambdaStaircaseStepX_eq, hx01.2.le, ↓reduceIte] at hStep
          linarith
        have ht1 := Complex.continuous_re.continuousAt.tendsto.comp hchart_tend
        have ht2 : Tendsto (fun Y ↦ β * Y) (𝓝[>] 0) (𝓝 0) := by
          have := ((by fun_prop : Continuous fun Y : ℝ ↦ β * Y).continuousAt (x := 0)).tendsto
          simpa using this.mono_left nhdsWithin_le_nhds
        exact (horizR_re_mem_Ioo hlam (n + 1) hq_src).1.1.ne'
          (tendsto_nhds_unique ht1 (ht2.congr' hre_ev.symm))
      · -- `u = k * W_n + L_n`: `x ∈ (0, 1)` implies `re = L_n + β * Y → L_n`
        have hre_ev : (fun Y ↦ (lambdaChartHorizR lam hlam (n + 1) (g Y)).re) =ᶠ[𝓝[>] 0]
            (fun Y ↦ lambdaStaircaseRoot lam ^ (2 * n) + β * Y) := by
          filter_upwards [hev_src, hev_Y, hsmall] with Y hsrc hY hsm
          change (lambdaChartHorizR lam hlam (n + 1)
            (if h : Y ∈ Set.Ioo 0 (lambdaStepHeight lam n)
            then cylPt hlam n (u + β * Y) h else q₀)).re = _
          dsimp only [g] at hsrc; rw [dite_eq_left hY] at hsrc ⊢
          have hcyl : cylPt hlam n (u + β * Y) hY =
              cylPt hlam n (lambdaStaircaseRoot lam ^ (2 * n) + β * Y) hY := by
            rw [cylPt_eq_iff]; exact ⟨⟨k, by rw [hk]; ring⟩, rfl⟩
          rw [hcyl] at hsrc ⊢
          have ⟨_, _, _, hE⟩ := cylPt_eq_staircaseRegMk hlam n
            (lambdaStaircaseRoot lam ^ (2 * n) + β * Y) hY
          rw [hE] at hsrc ⊢
          have hs := (mem_lambdaChartHorizR_source_iff hlam (n + 1) _).mp hsrc
          have hx01 : lambdaStaircaseStepXInv lam n
              (Int.fract ((lambdaStaircaseRoot lam ^ (2 * n) + β * Y) / lambdaStepWidth lam n) *
                lambdaStepWidth lam n) ∈ Set.Ioo (0 : ℝ) 1 := by
            rcases hs with ⟨hbad, _, _⟩ | ⟨_, hx, _⟩
            · dsimp only at hbad; omega
            · exact hx
          have hfr_eq : Int.fract ((lambdaStaircaseRoot lam ^ (2 * n) + β * Y) /
              lambdaStepWidth lam n) * lambdaStepWidth lam n =
              lambdaStaircaseRoot lam ^ (2 * n) + β * Y := by
            have h1 := (abs_lt.mp (hsm.trans_le (min_le_left _ _))).1
            have h2 := (abs_lt.mp (hsm.trans_le (min_le_right _ _))).2
            rw [Int.fract_eq_self.mpr ⟨div_nonneg (by linarith) hW.le,
              (div_lt_one hW).mpr (by linarith)⟩, div_mul_cancel₀ _ hW.ne']
          rw [lambdaChartHorizR_apply_mk hlam (n + 1) hs]
          simp only [show n ≠ n + 1 by omega, ↓reduceIte, add_re, ofReal_re, mul_re, I_re,
            mul_zero, ofReal_im, I_im, mul_one, sub_self, add_zero, hexp]
          have hStep := lambdaStaircaseStepX_right_inv hlam n
            (Int.fract ((lambdaStaircaseRoot lam ^ (2 * n) + β * Y) / lambdaStepWidth lam n) *
              lambdaStepWidth lam n)
          simp only [lambdaStaircaseStepX_eq, hx01.2.le, ↓reduceIte] at hStep
          linarith
        have ht1 := Complex.continuous_re.continuousAt.tendsto.comp hchart_tend
        have ht2 : Tendsto (fun Y ↦ lambdaStaircaseRoot lam ^ (2 * n) + β * Y) (𝓝[>] 0)
            (𝓝 (lambdaStaircaseRoot lam ^ (2 * (n + 1) - 2))) := by
          rw [hexp]
          have := ((by fun_prop : Continuous fun Y : ℝ ↦
            lambdaStaircaseRoot lam ^ (2 * n) + β * Y).continuousAt (x := 0)).tendsto
          simpa using this.mono_left nhdsWithin_le_nhds
        exact (horizR_re_mem_Ioo hlam (n + 1) hq_src).1.2.ne
          (tendsto_nhds_unique ht1 (ht2.congr' hre_ev.symm))

/-- Reflection symmetry (`hooperNegOneHomeo`) relates top-boundary limits (`Y → H_n⁻`) to
bottom-boundary limits (`Y → 0⁺`). -/
private lemma hooperNegOne_cylPt {lam : ℝ} (hlam : 2 ≤ lam) (n : ℤ) (X : ℝ) {Y : ℝ}
    (hY : Y ∈ Set.Ioo 0 (lambdaStepHeight lam n)) :
    ∃ hY' : lambdaStepHeight lam n - Y ∈ Set.Ioo 0 (lambdaStepHeight lam n),
      hooperNegOneHomeo (cylPt hlam n X hY) =
        cylPt hlam n (lambdaStaircaseRoot lam ^ (2 * n) - X) hY' := by
  obtain ⟨hr, hL, hR, hH, hW⟩ := stepParams_pos hlam n
  have hW_eq := lambdaStepWidth_eq lam n
  have hY' : lambdaStepHeight lam n - Y ∈ Set.Ioo 0 (lambdaStepHeight lam n) :=
    ⟨sub_pos.mpr hY.2, by linarith [hY.1]⟩
  refine ⟨hY', ?_⟩
  -- Use uniqueness of flat geodesics on `t ↦ hooperNegOneHomeo (cylPt n t hY)`.
  let γ1 : ℝ → InfiniteStaircaseRegular := fun t ↦
    hooperNegOneHomeo (horizCoreGeodesic hlam n hY t)
  have hγ1_geo : IsFlatGeodesic hlam ![-1, 0] γ1 := by
    have h := isFlatGeodesic_comp_affine hlam (isAffine_hooperNegOneHomeo hlam)
      (horizCoreGeodesic_isFlatGeodesic hlam n hY)
    have hvec : (Matrix.SpecialLinearGroup.mapGL ℝ (-1 : SL(2, ℝ))).val.mulVec ![1, 0] =
        ![-1, 0] := by
      ext i; fin_cases i <;>
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.SpecialLinearGroup.mapGL]
    rwa [hvec] at h
  let γ2 : ℝ → InfiniteStaircaseRegular := fun t ↦
    cylPt hlam n (lambdaStaircaseRoot lam ^ (2 * n) + (-1) * t) hY'
  have hγ2_geo : IsFlatGeodesic hlam ![-1, 0] γ2 :=
    isFlatGeodesicOn_cylCurve hlam n (lambdaStaircaseRoot lam ^ (2 * n))
      (lambdaStepHeight lam n - Y) (-1) 0 isOpen_univ (fun _ _ ↦ by simpa using hY')
      (fun t _ ↦ by simp [γ2])
  -- Check agreement at `t = L_n / 2` (`x = 1/2`), where `negOneRaw (n, 1/2, y) = (n, 1/2, 1 - y)`.
  have hEq_mid : γ1 (lambdaStaircaseRoot lam ^ (2 * n) / 2) =
      γ2 (lambdaStaircaseRoot lam ^ (2 * n) / 2) := by
    have hmid_Ioo : lambdaStaircaseRoot lam ^ (2 * n) / 2 ∈ Set.Ioo 0 (lambdaStepWidth lam n) :=
      ⟨half_pos hL, by linarith⟩
    have hx_half : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 2 := ⟨by norm_num, by norm_num⟩
    have hy1 : Y / lambdaStepHeight lam n ∈ Set.Ioo (0 : ℝ) 1 :=
      ⟨div_pos hY.1 hH, (div_lt_one hH).mpr hY.2⟩
    have hy2 : (lambdaStepHeight lam n - Y) / lambdaStepHeight lam n ∈ Set.Ioo (0 : ℝ) 1 :=
      ⟨div_pos hY'.1 hH, (div_lt_one hH).mpr hY'.2⟩
    let p1 : StaircaseRegPt :=
      ⟨(n, ⟨1 / 2, by norm_num, by norm_num⟩,
          ⟨Y / lambdaStepHeight lam n, hy1.1.le, hy1.2.le⟩),
        fun h ↦ by rcases h.2 with h0 | h1 <;> linarith [hy1.1, hy1.2]⟩
    have hp1_eq : horizCoreGeodesic hlam n hY (lambdaStaircaseRoot lam ^ (2 * n) / 2) =
        staircaseRegMk p1 := by
      have hpair := cylPt_mem_lambdaChartInt hlam n hmid_Ioo hY
      have hp1_src : staircaseRegMk p1 ∈ (lambdaChartInt lam hlam n).source :=
        (mem_lambdaChartInt_source_iff hlam n p1).mpr ⟨rfl, hx_half, hy1⟩
      refine (lambdaChartInt lam hlam n).injOn hpair.1 hp1_src ?_
      rw [hpair.2, lambdaChartInt_apply_mk hlam n rfl hx_half hy1]
      apply Complex.ext
      · simp [lambdaStaircaseStepX_eq, p1, -Complex.ofReal_zpow]
        split_ifs with h <;> [ring; norm_num at h]
      · simp [p1, mul_div_cancel₀ _ hH.ne', -Complex.ofReal_zpow]
    let p2 : StaircaseRegPt :=
      ⟨(n, ⟨1 / 2, by norm_num, by norm_num⟩,
          ⟨(lambdaStepHeight lam n - Y) / lambdaStepHeight lam n, hy2.1.le, hy2.2.le⟩),
        fun h ↦ by rcases h.2 with h0 | h1 <;> linarith [hy2.1, hy2.2]⟩
    have hp2_eq : γ2 (lambdaStaircaseRoot lam ^ (2 * n) / 2) = staircaseRegMk p2 := by
      have hrew : lambdaStaircaseRoot lam ^ (2 * n) +
          (-1) * (lambdaStaircaseRoot lam ^ (2 * n) / 2) =
          lambdaStaircaseRoot lam ^ (2 * n) / 2 := by ring
      dsimp only [γ2]; rw [hrew]
      have hpair := cylPt_mem_lambdaChartInt hlam n hmid_Ioo hY'
      have hp2_src : staircaseRegMk p2 ∈ (lambdaChartInt lam hlam n).source :=
        (mem_lambdaChartInt_source_iff hlam n p2).mpr ⟨rfl, hx_half, hy2⟩
      refine (lambdaChartInt lam hlam n).injOn hpair.1 hp2_src ?_
      rw [hpair.2, lambdaChartInt_apply_mk hlam n rfl hx_half hy2]
      apply Complex.ext
      · simp [lambdaStaircaseStepX_eq, p2, -Complex.ofReal_zpow]
        split_ifs with h <;> [ring; norm_num at h]
      · simp [p2, mul_div_cancel₀ _ hH.ne', -Complex.ofReal_zpow]
    dsimp only [γ1]
    rw [hp1_eq, hp2_eq]
    have hneg_eq : hooperNegOneHomeo (staircaseRegMk p1) = staircaseRegMk p2 := by
      have h1 : (1 : ℝ) - Y / lambdaStepHeight lam n =
          (lambdaStepHeight lam n - Y) / lambdaStepHeight lam n := by
        field_simp [hH.ne']
      have h := hooperNegOneHomeo_apply_mk_left (n := n) (x := 1 / 2)
        (y := Y / lambdaStepHeight lam n) ⟨by norm_num, by norm_num⟩ ⟨hy1.1.le, hy1.2.le⟩
        (fun h ↦ by rcases h.2 with h0 | h1 <;> linarith [hy1.1, hy1.2])
        (fun h ↦ by rcases h.2 with h0 | h1 <;> linarith [hy1.1, hy1.2])
      refine h.trans ?_
      congr 1; apply Subtype.ext
      refine Prod.ext rfl (Prod.ext (Subtype.ext (by norm_num)) (Subtype.ext ?_))
      simpa [p2] using h1
    exact hneg_eq
  have hEq := isFlatGeodesicOn_eq_of_eq hlam isOpen_univ isPreconnected_univ
    hγ1_geo hγ2_geo trivial hEq_mid X trivial
  simp only [γ1, horizCoreGeodesic_apply, γ2] at hEq
  rw [hEq, cylPt_eq_iff]
  exact ⟨⟨0, by ring⟩, rfl⟩

private lemma vCoord'_iff_of_unitri {lam : ℝ} (hlam : 2 ≤ lam) {n k : ℤ} {c₀ b' : ℝ}
    {f : InfiniteStaircaseRegular ≃ₜ InfiniteStaircaseRegular}
    (hH_eq : lambdaStepHeight lam n = lambdaStepHeight lam k)
    (hform : ∀ (X Y : ℝ) (hY : Y ∈ Set.Ioo 0 (lambdaStepHeight lam n)),
      ∃ hY' : Y ∈ Set.Ioo 0 (lambdaStepHeight lam k),
        f (cylPt hlam n X hY) = cylPt hlam k (c₀ + X + b' * Y) hY') :
    (∀ X : ℝ, vCoord' lam n X ↔ vCoord' lam k (c₀ + X)) ∧
    (∀ X : ℝ, vCoord' lam n X ↔ vCoord' lam k (c₀ + X + b' * lambdaStepHeight lam n)) := by
  have hHn : 0 < lambdaStepHeight lam n := lambdaStepHeight_pos hlam n
  have hHk : 0 < lambdaStepHeight lam k := lambdaStepHeight_pos hlam k
  have hq0 : InfiniteStaircaseRegular :=
    cylPt hlam n 0 ⟨half_pos hHn, half_lt_self hHn⟩
  have hbot : ∀ X : ℝ, vCoord' lam n X ↔ vCoord' lam k (c₀ + X) := fun X ↦ by
    have hiff1 : (∃ q, Tendsto (fun Y ↦
        if h : Y ∈ Set.Ioo 0 (lambdaStepHeight lam n) then cylPt hlam n (X + 0 * Y) h else hq0)
        (𝓝[>] 0) (𝓝 q)) ↔ ¬ vCoord' lam n X :=
      ⟨fun hex hv ↦ cylPt_not_tendsto_zero_of_vCoord hlam n X 0 hv hq0 hex,
       fun hnv ↦ by
         obtain ⟨q, _, hq⟩ := cylPt_tendsto_zero_of_not_vCoord hlam n X 0 hnv hq0
         exact ⟨q, hq⟩⟩
    have hiff2 : (∃ q, Tendsto (fun Y ↦
        if h : Y ∈ Set.Ioo 0 (lambdaStepHeight lam k) then
          cylPt hlam k ((c₀ + X) + b' * Y) h else f hq0)
        (𝓝[>] 0) (𝓝 q)) ↔ ¬ vCoord' lam k (c₀ + X) :=
      ⟨fun hex hv ↦ cylPt_not_tendsto_zero_of_vCoord hlam k (c₀ + X) b' hv (f hq0) hex,
       fun hnv ↦ by
         obtain ⟨q, _, hq⟩ :=
           cylPt_tendsto_zero_of_not_vCoord hlam k (c₀ + X) b' hnv (f hq0)
         exact ⟨q, hq⟩⟩
    have hfun_eq : (fun Y ↦ f (if h : Y ∈ Set.Ioo 0 (lambdaStepHeight lam n)
        then cylPt hlam n (X + 0 * Y) h else hq0)) =
        (fun Y ↦ if h : Y ∈ Set.Ioo 0 (lambdaStepHeight lam k)
        then cylPt hlam k ((c₀ + X) + b' * Y) h else f hq0) := by
      funext Y
      by_cases hY : Y ∈ Set.Ioo 0 (lambdaStepHeight lam n)
      · have hYk : Y ∈ Set.Ioo 0 (lambdaStepHeight lam k) := hH_eq ▸ hY
        rw [dite_eq_left hY, dite_eq_left hYk]
        obtain ⟨hY', heq⟩ := hform X Y hY
        have h1 : cylPt hlam n (X + 0 * Y) hY = cylPt hlam n X hY := by simp
        rw [h1, heq, cylPt_eq_iff]
        exact ⟨⟨0, by ring⟩, rfl⟩
      · have hYk : Y ∉ Set.Ioo 0 (lambdaStepHeight lam k) := hH_eq ▸ hY
        rw [dite_eq_right hY, dite_eq_right hYk]
    have hhomeo_iff : (∃ q, Tendsto (fun Y ↦
        if h : Y ∈ Set.Ioo 0 (lambdaStepHeight lam n) then cylPt hlam n (X + 0 * Y) h else hq0)
        (𝓝[>] 0) (𝓝 q)) ↔
      (∃ q, Tendsto (fun Y ↦ if h : Y ∈ Set.Ioo 0 (lambdaStepHeight lam k)
        then cylPt hlam k ((c₀ + X) + b' * Y) h else f hq0)
        (𝓝[>] 0) (𝓝 q)) := by
      rw [← hfun_eq]
      constructor
      · rintro ⟨q, hq⟩; exact ⟨f q, f.continuous.continuousAt.tendsto.comp hq⟩
      · rintro ⟨q, hq⟩
        refine ⟨f.symm q, ?_⟩
        have := f.symm.continuous.continuousAt.tendsto.comp hq
        simpa [Function.comp_def] using this
    rw [← not_iff_not, ← hiff1, ← hiff2]
    exact hhomeo_iff
  let fTop : InfiniteStaircaseRegular ≃ₜ InfiniteStaircaseRegular :=
    hooperNegOneHomeo.trans (f.trans hooperNegOneHomeo)
  have htop_form : ∀ (X Y : ℝ) (hY : Y ∈ Set.Ioo 0 (lambdaStepHeight lam n)),
      ∃ hY' : Y ∈ Set.Ioo 0 (lambdaStepHeight lam k),
        fTop (cylPt hlam n X hY) =
          cylPt hlam k ((lambdaStaircaseRoot lam ^ (2 * k) - c₀ -
            lambdaStaircaseRoot lam ^ (2 * n) - b' * lambdaStepHeight lam n) + X + b' * Y) hY' := by
    intro X Y hY
    have hY' : Y ∈ Set.Ioo 0 (lambdaStepHeight lam k) := hH_eq ▸ hY
    refine ⟨hY', ?_⟩
    obtain ⟨hY1, hneg1⟩ := hooperNegOne_cylPt hlam n X hY
    obtain ⟨hY2, hf2⟩ := hform (lambdaStaircaseRoot lam ^ (2 * n) - X)
      (lambdaStepHeight lam n - Y) hY1
    obtain ⟨hY3, hneg3⟩ := hooperNegOne_cylPt hlam k _ hY2
    change hooperNegOneHomeo (f (hooperNegOneHomeo (cylPt hlam n X hY))) = _
    rw [hneg1, hf2, hneg3, cylPt_eq_iff]
    exact ⟨⟨0, by ring⟩, by linarith [hH_eq]⟩
  have hneg_vCoord : ∀ (m : ℤ) (Z : ℝ),
      vCoord' lam m (lambdaStaircaseRoot lam ^ (2 * m) - Z) ↔ vCoord' lam m Z := by
    intro m Z; constructor
    · rintro ⟨j, h | h⟩
      · exact ⟨-j, Or.inr (by push_cast; linarith)⟩
      · exact ⟨-j, Or.inl (by push_cast; linarith)⟩
    · rintro ⟨j, h | h⟩
      · exact ⟨-j, Or.inr (by push_cast; linarith)⟩
      · exact ⟨-j, Or.inl (by push_cast; linarith)⟩
  have htop_step : ∀ X : ℝ,
      vCoord' lam n X ↔ vCoord' lam k (c₀ + X + b' * lambdaStepHeight lam n) := fun X ↦ by
    let X' : ℝ := lambdaStaircaseRoot lam ^ (2 * n) - X
    let cTop : ℝ := lambdaStaircaseRoot lam ^ (2 * k) - c₀ -
      lambdaStaircaseRoot lam ^ (2 * n) - b' * lambdaStepHeight lam n
    have hiff1 : (∃ q, Tendsto (fun Y ↦
        if h : Y ∈ Set.Ioo 0 (lambdaStepHeight lam n) then cylPt hlam n (X' + 0 * Y) h else hq0)
        (𝓝[>] 0) (𝓝 q)) ↔ ¬ vCoord' lam n X' :=
      ⟨fun hex hv ↦ cylPt_not_tendsto_zero_of_vCoord hlam n X' 0 hv hq0 hex,
       fun hnv ↦ by
         obtain ⟨q, _, hq⟩ := cylPt_tendsto_zero_of_not_vCoord hlam n X' 0 hnv hq0
         exact ⟨q, hq⟩⟩
    have hiff2 : (∃ q, Tendsto (fun Y ↦
        if h : Y ∈ Set.Ioo 0 (lambdaStepHeight lam k) then
          cylPt hlam k ((cTop + X') + b' * Y) h else fTop hq0)
        (𝓝[>] 0) (𝓝 q)) ↔ ¬ vCoord' lam k (cTop + X') :=
      ⟨fun hex hv ↦ cylPt_not_tendsto_zero_of_vCoord hlam k (cTop + X') b' hv (fTop hq0) hex,
       fun hnv ↦ by
         obtain ⟨q, _, hq⟩ :=
           cylPt_tendsto_zero_of_not_vCoord hlam k (cTop + X') b' hnv (fTop hq0)
         exact ⟨q, hq⟩⟩
    have hfun_eq : (fun Y ↦ fTop (if h : Y ∈ Set.Ioo 0 (lambdaStepHeight lam n)
        then cylPt hlam n (X' + 0 * Y) h else hq0)) =
        (fun Y ↦ if h : Y ∈ Set.Ioo 0 (lambdaStepHeight lam k)
        then cylPt hlam k ((cTop + X') + b' * Y) h else fTop hq0) := by
      funext Y
      by_cases hY : Y ∈ Set.Ioo 0 (lambdaStepHeight lam n)
      · have hYk : Y ∈ Set.Ioo 0 (lambdaStepHeight lam k) := hH_eq ▸ hY
        rw [dite_eq_left hY, dite_eq_left hYk]
        obtain ⟨hY', heq⟩ := htop_form X' Y hY
        have h1 : cylPt hlam n (X' + 0 * Y) hY = cylPt hlam n X' hY := by simp
        rw [h1, heq, cylPt_eq_iff]
        exact ⟨⟨0, by ring⟩, rfl⟩
      · have hYk : Y ∉ Set.Ioo 0 (lambdaStepHeight lam k) := hH_eq ▸ hY
        rw [dite_eq_right hY, dite_eq_right hYk]
    have hhomeo_iff : (∃ q, Tendsto (fun Y ↦
        if h : Y ∈ Set.Ioo 0 (lambdaStepHeight lam n) then cylPt hlam n (X' + 0 * Y) h else hq0)
        (𝓝[>] 0) (𝓝 q)) ↔
      (∃ q, Tendsto (fun Y ↦ if h : Y ∈ Set.Ioo 0 (lambdaStepHeight lam k)
        then cylPt hlam k ((cTop + X') + b' * Y) h else fTop hq0)
        (𝓝[>] 0) (𝓝 q)) := by
      rw [← hfun_eq]
      constructor
      · rintro ⟨q, hq⟩; exact ⟨fTop q, fTop.continuous.continuousAt.tendsto.comp hq⟩
      · rintro ⟨q, hq⟩
        refine ⟨fTop.symm q, ?_⟩
        have := fTop.symm.continuous.continuousAt.tendsto.comp hq
        simpa [Function.comp_def] using this
    have heqv : vCoord' lam n X' ↔ vCoord' lam k (cTop + X') := by
      rw [← not_iff_not, ← hiff1, ← hiff2]; exact hhomeo_iff
    have hrew : cTop + X' =
        lambdaStaircaseRoot lam ^ (2 * k) - (c₀ + X + b' * lambdaStepHeight lam n) := by
      dsimp only [cTop, X']; ring
    rw [hrew, hneg_vCoord k, hneg_vCoord n] at heqv
    exact heqv
  exact ⟨hbot, htop_step⟩

/-! ### 4. Classification of Upper-Unitriangular Elements and Main Equality -/

private lemma scalarGL2_sq_zpow_val {lam : ℝ} (hlam : 2 ≤ lam)
    (hr2 : lambdaStaircaseRoot lam ^ 2 ≠ 0) (m : ℤ) :
    ((scalarGL2 (lambdaStaircaseRoot lam ^ 2) hr2) ^ m).val =
      Matrix.of ![![lambdaStaircaseRoot lam ^ (2 * m), 0],
        ![0, lambdaStaircaseRoot lam ^ (2 * m)]] := by
  have hr : lambdaStaircaseRoot lam ≠ 0 := (lambdaStaircaseRoot_pos hlam).ne'
  induction m using Int.induction_on with
  | zero =>
    ext i j; fin_cases i <;> fin_cases j <;> simp
  | succ n ih =>
    rw [zpow_add_one]
    change ((scalarGL2 (lambdaStaircaseRoot lam ^ 2) hr2 ^ (n : ℤ)).val *
      (scalarGL2 (lambdaStaircaseRoot lam ^ 2) hr2).val) = _
    rw [ih]
    have hsq : lambdaStaircaseRoot lam ^ (2 * ((n : ℤ) + 1)) =
        lambdaStaircaseRoot lam ^ (2 * (n : ℤ)) * lambdaStaircaseRoot lam ^ 2 := by
      rw [show (2 : ℤ) * ((n : ℤ) + 1) = 2 * (n : ℤ) + 2 by ring, zpow_add₀ hr, zpow_two]
      ring
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, hsq]
  | pred n ih =>
    rw [zpow_sub_one]
    have hinv_eq : (scalarGL2 (lambdaStaircaseRoot lam ^ 2) hr2)⁻¹ =
        scalarGL2 (lambdaStaircaseRoot lam ^ 2)⁻¹ (inv_ne_zero hr2) :=
      inv_eq_of_mul_eq_one_right (by
        apply Units.ext; ext i j; rw [Units.val_mul, coe_scalarGL2, coe_scalarGL2]
        fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, hr2])
    have hinv : (scalarGL2 (lambdaStaircaseRoot lam ^ 2) hr2)⁻¹.val =
        Matrix.of ![![(lambdaStaircaseRoot lam ^ 2)⁻¹, 0],
          ![0, (lambdaStaircaseRoot lam ^ 2)⁻¹]] := by
      rw [hinv_eq]; exact scalarGL2_val_eq _ _
    change ((scalarGL2 (lambdaStaircaseRoot lam ^ 2) hr2 ^ (-(n : ℤ))).val *
      (scalarGL2 (lambdaStaircaseRoot lam ^ 2) hr2)⁻¹.val) = _
    rw [ih, hinv]
    have hsq : lambdaStaircaseRoot lam ^ (2 * (-(n : ℤ) - 1)) =
        lambdaStaircaseRoot lam ^ (2 * (-(n : ℤ))) * (lambdaStaircaseRoot lam ^ 2)⁻¹ := by
      rw [show (2 : ℤ) * (-(n : ℤ) - 1) = 2 * (-(n : ℤ)) + (-2) by ring, zpow_add₀ hr,
        show (-2 : ℤ) = -(2 : ℕ) by rfl, zpow_neg, zpow_natCast]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, hsq]

private lemma mapGL_parabolicHoriz_zpow_val' (lam : ℝ) (k : ℤ) :
    ((Matrix.SpecialLinearGroup.mapGL ℝ (parabolicHoriz lam)) ^ k).val =
      Matrix.of ![![1, (k : ℝ) * lam], ![0, 1]] := by
  have hph : ∀ m : ℤ, (parabolicHoriz lam) ^ m = parabolicHoriz ((m : ℝ) * lam) := by
    intro m
    induction m using Int.induction_on with
    | zero => simp [parabolicHoriz_zero]
    | succ n ih => rw [zpow_add_one, ih, parabolicHoriz_mul]; congr 1; push_cast; ring
    | pred n ih =>
      rw [zpow_sub_one, ih]
      have hinv : (parabolicHoriz lam)⁻¹ = parabolicHoriz (-lam) :=
        inv_eq_of_mul_eq_one_right (by rw [parabolicHoriz_mul, add_neg_cancel, parabolicHoriz_zero])
      rw [hinv, parabolicHoriz_mul]; congr 1; push_cast; ring
  have hmap : (Matrix.SpecialLinearGroup.mapGL ℝ (parabolicHoriz lam)) ^ k =
      Matrix.SpecialLinearGroup.mapGL ℝ ((parabolicHoriz lam) ^ k) := (map_zpow _ _ _).symm
  rw [hmap, hph k]; rfl

private lemma unitri_mem_hooperGroup {lam : ℝ} (hlam : 2 ≤ lam) {B : GL (Fin 2) ℝ}
    (hB : B ∈ oneFormPosAffineDerivSet (lambdaStaircaseSurface lam hlam).form)
    (h00 : B.val 0 0 = 1) (h10 : B.val 1 0 = 0) (h11 : B.val 1 1 = 1) :
    B ∈ hooperStaircaseAffineGroup lam hlam := by
  have hr_pos : 0 < lambdaStaircaseRoot lam := lambdaStaircaseRoot_pos hlam
  have hr1 : 1 ≤ lambdaStaircaseRoot lam := one_le_lambdaStaircaseRoot hlam
  have hex_reg : ∀ {C : GL (Fin 2) ℝ},
      C ∈ oneFormPosAffineDerivSet (lambdaStaircaseSurface lam hlam).form →
      ∃ f : InfiniteStaircaseRegular ≃ₜ InfiniteStaircaseRegular,
        IsAffineOneFormHomeomorph (lambdaStaircaseSurface lam hlam).form
          (transportRegularHomeo lam hlam f) C := fun hC ↦ by
    obtain ⟨_, f, hf⟩ := (mem_oneFormPosAffineDerivSet_iff _ _).mp hC
    let e := LambdaStaircaseCarrier.homeoRegular lam hlam
    refine ⟨e.symm.trans (f.trans e), ?_⟩
    have hf_eq : transportRegularHomeo lam hlam (e.symm.trans (f.trans e)) = f := by
      ext x; change e.symm (e (f (e.symm (e x)))) = f x
      exact (e.symm_apply_apply _).trans (congrArg f (e.symm_apply_apply _))
    exact hf_eq.symm ▸ hf
  rcases eq_or_lt_of_le hr1 with hr_eq1 | hr_gt1
  · -- Case `r = 1` (`lam = 2`).
    have hlam2 : lam = 2 := by
      have hsum := lambdaStaircaseRoot_add_inv hlam
      rw [← hr_eq1, inv_one] at hsum; linarith
    have hL_eq1 : ∀ j : ℤ, lambdaStaircaseRoot lam ^ (2 * j) = 1 := fun j ↦ by
      rw [← hr_eq1, one_zpow]
    have hR_eq1 : ∀ j : ℤ, lambdaStaircaseRoot lam ^ (2 * j - 2) = 1 := fun j ↦ by
      rw [← hr_eq1, one_zpow]
    have hH_eq1 : ∀ j : ℤ, lambdaStepHeight lam j = 1 := fun j ↦ by
      rw [lambdaStepHeight_eq, ← hr_eq1, one_zpow]
    have hW_eq2 : ∀ j : ℤ, lambdaStepWidth lam j = 2 := fun j ↦ by
      rw [lambdaStepWidth_eq, hL_eq1, hR_eq1]; norm_num
    have hvCoord_iff_int : ∀ (j : ℤ) (X : ℝ),
        vCoord' lam j X ↔ ∃ z : ℤ, X = (z : ℝ) := fun j X ↦ by
      constructor
      · rintro ⟨z, h | h⟩
        · rw [hW_eq2] at h; exact ⟨2 * z, by push_cast; linarith⟩
        · rw [hW_eq2, hL_eq1] at h; exact ⟨2 * z + 1, by push_cast; linarith⟩
      · rintro ⟨z, rfl⟩
        rcases Int.even_or_odd z with ⟨m, rfl⟩ | ⟨m, rfl⟩
        · exact ⟨m, Or.inl (by rw [hW_eq2]; push_cast; ring)⟩
        · exact ⟨m, Or.inr (by rw [hW_eq2, hL_eq1]; push_cast; ring)⟩
    obtain ⟨f, hf⟩ := hex_reg hB
    obtain ⟨k, hk_img⟩ := upperTri_maps_horizCyl hlam hf h10 (by linarith) (by linarith) 0
    obtain ⟨hH_eq, _, c₀, hform⟩ :=
      upperTri_cyl_formula hlam hf h10 (by linarith) (by linarith) hk_img
    have hform' : ∀ (X Y : ℝ) (hY : Y ∈ Set.Ioo 0 (lambdaStepHeight lam 0)),
        ∃ hY' : Y ∈ Set.Ioo 0 (lambdaStepHeight lam k),
          f (cylPt hlam 0 X hY) = cylPt hlam k (c₀ + X + B.val 0 1 * Y) hY' := fun X Y hY ↦ by
      obtain ⟨hY', heq⟩ := hform X Y hY
      have hY'' : Y ∈ Set.Ioo 0 (lambdaStepHeight lam k) := by rwa [h11, one_mul] at hY'
      refine ⟨hY'', ?_⟩
      rw [heq, cylPt_eq_iff]; exact ⟨⟨0, by rw [h00]; ring⟩, by rw [h11, one_mul]⟩
    have hv := vCoord'_iff_of_unitri hlam (by rw [h11, one_mul] at hH_eq; exact hH_eq) hform'
    obtain ⟨zc, hzc⟩ : ∃ z : ℤ, c₀ = (z : ℝ) := by
      have h1 := (hv.1 0).mp ⟨0, Or.inl (by simp)⟩
      rwa [add_zero, hvCoord_iff_int] at h1
    obtain ⟨zcb, hzcb⟩ : ∃ z : ℤ, c₀ + B.val 0 1 = (z : ℝ) := by
      have h1 := (hv.2 0).mp ⟨0, Or.inl (by simp)⟩
      rwa [add_zero, hH_eq1, mul_one, hvCoord_iff_int] at h1
    let zb : ℤ := zcb - zc
    have hzb : B.val 0 1 = (zb : ℝ) := by dsimp only [zb]; push_cast; linarith
    let q_div : ℤ := zb / 2
    let S : GL (Fin 2) ℝ := (Matrix.SpecialLinearGroup.mapGL ℝ (parabolicHoriz lam)) ^ (-q_div)
    have hS_mem : S ∈ hooperStaircaseAffineGroup lam hlam :=
      (hooperStaircaseAffineGroup lam hlam).zpow_mem
        (mapGL_parabolicHoriz_mem_hooperStaircaseAffineGroup hlam) (-q_div)
    let B' : GL (Fin 2) ℝ := S * B
    have hB'_val : B'.val 0 0 = 1 ∧ B'.val 1 0 = 0 ∧ B'.val 1 1 = 1 ∧
        B'.val 0 1 = ((zb % 2 : ℤ) : ℝ) := by
      have hB'm : B'.val = S.val * B.val := rfl
      rw [mapGL_parabolicHoriz_zpow_val'] at hB'm
      have hmod : (zb : ℝ) + (-q_div : ℤ) * lam = ((zb % 2 : ℤ) : ℝ) := by
        rw [hlam2]; push_cast
        have hdiv : 2 * q_div + zb % 2 = zb := by dsimp only [q_div]; omega
        have hcast : (2 : ℝ) * (q_div : ℝ) + ((zb % 2 : ℤ) : ℝ) = (zb : ℝ) := by
          exact_mod_cast hdiv
        linarith
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [hB'm, Matrix.mul_apply, Fin.sum_univ_two]; simp [h00, h10]
      · rw [hB'm, Matrix.mul_apply, Fin.sum_univ_two]; simp [h10]
      · rw [hB'm, Matrix.mul_apply, Fin.sum_univ_two]; simp [h11]
      · rw [hB'm, Matrix.mul_apply, Fin.sum_univ_two]; simp [h11, hzb]; push_cast at hmod; linarith
    rcases (show zb % 2 = 0 ∨ zb % 2 = 1 by omega) with hrem0 | hrem1
    · have hB'_one : B' = 1 := by
        apply Units.ext; ext i j
        fin_cases i <;> fin_cases j <;> simp [hB'_val.1, hB'_val.2.1, hB'_val.2.2.1,
          hB'_val.2.2.2, hrem0]
      have hB_eq : B = S⁻¹ := eq_inv_of_mul_eq_one_right (by simpa [B'] using hB'_one)
      rw [hB_eq]; exact (hooperStaircaseAffineGroup lam hlam).inv_mem hS_mem
    · -- Rule out `B'.val 0 1 = 1` via cylinder adjacency of `C_0` and `C_1`.
      exfalso
      have hB'_in : B' ∈ oneFormPosAffineDerivSet (lambdaStaircaseSurface lam hlam).form :=
        mul_mem_oneFormPosAffineDerivSet
          (hooperStaircaseAffineGroup_subset_oneFormPosAffineDerivSet hlam hS_mem) hB
      obtain ⟨f', hf'⟩ := hex_reg hB'_in
      have hb1 : B'.val 0 1 = 1 := by rw [hB'_val.2.2.2, hrem1]; norm_num
      obtain ⟨k', hk'_img⟩ := upperTri_maps_horizCyl hlam hf' hB'_val.2.1
        (by linarith [hB'_val.1]) (by linarith [hB'_val.2.2.1]) 0
      obtain ⟨m', hm'_img⟩ := upperTri_maps_horizCyl hlam hf' hB'_val.2.1
        (by linarith [hB'_val.1]) (by linarith [hB'_val.2.2.1]) 1
      have hmk_ne : m' ≠ k' := fun hEq ↦ by
        subst hEq
        have hdisj : Disjoint (staircaseHorizCyl 0) (staircaseHorizCyl 1) :=
          staircaseHorizCyl_disjoint (by omega)
        let q0 := cylPt hlam 0 0 (show lambdaStepHeight lam 0 / 2 ∈
            Set.Ioo 0 (lambdaStepHeight lam 0) from
              ⟨half_pos (lambdaStepHeight_pos hlam 0),
                half_lt_self (lambdaStepHeight_pos hlam 0)⟩)
        have hq0 : q0 ∈ staircaseHorizCyl 0 := cylPt_mem_horizCyl hlam 0 0 _
        have hfq0_in : f' q0 ∈ staircaseHorizCyl m' := by
          rw [← hk'_img]; exact ⟨q0, hq0, rfl⟩
        rw [← hm'_img] at hfq0_in
        obtain ⟨r, hr1, hr_eq⟩ := hfq0_in
        exact Set.disjoint_left.mp hdisj hq0 (f'.injective hr_eq ▸ hr1)
      obtain ⟨hH_eq', _, c₀', hform''⟩ := upperTri_cyl_formula hlam hf' hB'_val.2.1
        (by linarith [hB'_val.1]) (by linarith [hB'_val.2.2.1]) hk'_img
      have hform2 : ∀ (X Y : ℝ) (hY : Y ∈ Set.Ioo 0 (lambdaStepHeight lam 0)),
          ∃ hY' : Y ∈ Set.Ioo 0 (lambdaStepHeight lam k'),
            f' (cylPt hlam 0 X hY) = cylPt hlam k' (c₀' + X + Y) hY' := fun X Y hY ↦ by
        obtain ⟨hY', heq⟩ := hform'' X Y hY
        have hY'' : Y ∈ Set.Ioo 0 (lambdaStepHeight lam k') := by
          rwa [hB'_val.2.2.1, one_mul] at hY'
        refine ⟨hY'', ?_⟩
        rw [heq, cylPt_eq_iff]
        exact ⟨⟨0, by rw [hB'_val.1, hb1]; ring⟩, by rw [hB'_val.2.2.1, one_mul]⟩
      have hv2 := vCoord'_iff_of_unitri (b' := 1) hlam
        (show lambdaStepHeight lam 0 = lambdaStepHeight lam k' by
          rw [hB'_val.2.2.1, one_mul] at hH_eq'; exact hH_eq')
        (fun X Y hY ↦ by
          obtain ⟨hY', heq⟩ := hform2 X Y hY; exact ⟨hY', by simpa using heq⟩)
      obtain ⟨zc', hzc'⟩ : ∃ z : ℤ, c₀' = (z : ℝ) := by
        have h1 := (hv2.1 0).mp ⟨0, Or.inl (by simp)⟩
        rwa [add_zero, hvCoord_iff_int] at h1
      have hreg_cyl : ∀ (r : ℤ) (p : StaircaseRegPt),
          staircaseRegMk p ∈ staircaseHorizCyl r → p.1.1 = r := fun r p hqr ↦ by
        obtain ⟨X, Y, hY, _, hEq⟩ := exists_cylPt_of_mem_horizCyl hlam hqr
        have ⟨_, _, _, hE⟩ := cylPt_eq_staircaseRegMk hlam r X hY; rw [hE] at hEq
        have hY0 := div_pos hY.1 (lambdaStepHeight_pos hlam r)
        have hY1 := (div_lt_one (lambdaStepHeight_pos hlam r)).mpr hY.2
        rcases staircaseRegMk_eq_iff.mp hEq with h | h | h
        · exact congrArg Prod.fst h
        · rcases generalizedStaircaseRel_iff.mp h with
            ⟨hstep, _, _, _⟩ | ⟨hy1, hy2, _⟩ | ⟨hy1, hy2, _⟩
          · exact hstep
          all_goals exact False.elim (by linarith [hy1, hy2, hY0, hY1])
        · rcases generalizedStaircaseRel_iff.mp h with
            ⟨hstep, _, _, _⟩ | ⟨hy1, hy2, _⟩ | ⟨hy1, hy2, _⟩
          · exact hstep.symm
          all_goals exact False.elim (by linarith [hy1, hy2, hY0, hY1])
      have hcl_R : ∀ q, q ∈ closure (staircaseHorizCyl m') →
          q ∈ (lambdaChartHorizR lam hlam (k' + 1)).source → m' = k' + 1 :=
        fun q hcl hsrc ↦ by
        obtain ⟨r, hr_src, hr_m⟩ := mem_closure_iff.mp hcl _
          (lambdaChartHorizR lam hlam (k' + 1)).open_source hsrc
        obtain ⟨p, rfl⟩ := staircaseRegMk_surjective r
        have hp_n := hreg_cyl m' p hr_m
        rcases (mem_lambdaChartHorizR_source_iff hlam (k' + 1) p).mp hr_src with
          ⟨h1, _, _⟩ | ⟨h1, _, _⟩ <;> omega
      have hcl_L : ∀ q, q ∈ closure (staircaseHorizCyl m') →
          q ∈ (lambdaChartHorizL lam hlam (k' - 1)).source → m' = k' - 1 :=
        fun q hcl hsrc ↦ by
        obtain ⟨r, hr_src, hr_m⟩ := mem_closure_iff.mp hcl _
          (lambdaChartHorizL lam hlam (k' - 1)).open_source hsrc
        obtain ⟨p, rfl⟩ := staircaseRegMk_surjective r
        have hp_n := hreg_cyl m' p hr_m
        rcases (mem_lambdaChartHorizL_source_iff hlam (k' - 1) p).mp hr_src with
          ⟨h1, _, _⟩ | ⟨h1, _, _⟩ <;> omega
      let pBot0 : StaircaseRegPt :=
        ⟨(0, ⟨1 / 2, by norm_num, by norm_num⟩, ⟨0, le_rfl, zero_le_one⟩),
          fun h ↦ by rcases h.1 with h0 | h0 | h0 <;> norm_num at h0⟩
      let pTop0 : StaircaseRegPt :=
        ⟨(0, ⟨1 / 2, by norm_num, by norm_num⟩, ⟨1, zero_le_one, le_rfl⟩),
          fun h ↦ by rcases h.1 with h0 | h0 | h0 <;> norm_num at h0⟩
      have hqBot_cl : staircaseRegMk pBot0 ∈ closure (staircaseHorizCyl 1) := by
        rw [mem_closure_iff]; intro U hUo hUmem
        have hp_src : staircaseRegMk pBot0 ∈ (lambdaChartHorizR lam hlam 1).source :=
          (mem_lambdaChartHorizR_source_iff hlam 1 pBot0).mpr
            (Or.inr ⟨by dsimp only [pBot0]; omega, ⟨by norm_num, by norm_num⟩,
              ⟨le_rfl, zero_lt_one⟩⟩)
        have hval :
            lambdaChartHorizR lam hlam 1 (staircaseRegMk pBot0) = ((1 / 2 : ℝ) : ℂ) := by
          rw [lambdaChartHorizR_apply_mk hlam 1
            (Or.inr ⟨by dsimp only [pBot0]; omega, ⟨by norm_num, by norm_num⟩,
              ⟨le_rfl, zero_lt_one⟩⟩)]
          simp [pBot0, -Complex.ofReal_zpow]
        have hcont_inv := (lambdaChartHorizR lam hlam 1).continuousOn_invFun.continuousAt
          ((lambdaChartHorizR lam hlam 1).open_target.mem_nhds
            (hval ▸ (lambdaChartHorizR lam hlam 1).map_source hp_src))
        have hsymm :
            (lambdaChartHorizR lam hlam 1).symm ((1 / 2 : ℝ) : ℂ) = staircaseRegMk pBot0 := by
          rw [← hval, (lambdaChartHorizR lam hlam 1).left_inv hp_src]
        let zf : ℝ → ℂ := fun t ↦ ((1 / 2 : ℝ) : ℂ) + ((-t : ℝ) : ℂ) * Complex.I
        have htend : Tendsto (fun t : ℝ ↦ (lambdaChartHorizR lam hlam 1).symm (zf t))
            (𝓝[>] 0) (𝓝 (staircaseRegMk pBot0)) := by
          have hc : Continuous zf := by fun_prop
          exact hsymm ▸ hcont_inv.tendsto.comp
            (by simpa [zf] using (hc.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds)
        have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ),
            (lambdaChartHorizR lam hlam 1).symm (zf t) ∈ U ∧ t ∈ Set.Ioo (0 : ℝ) 1 :=
          (htend.eventually (hUo.mem_nhds hUmem)).and (Ioo_mem_nhdsGT zero_lt_one)
        obtain ⟨t, htU, ht01⟩ := hev.exists
        have ht1 : 1 - t ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [ht01.2], by linarith [ht01.1]⟩
        let p1 : StaircaseRegPt :=
          ⟨(1, ⟨3 / 2, by norm_num, by norm_num⟩, ⟨1 - t, ht1.1.le, ht1.2.le⟩),
            fun h ↦ by rcases h.2 with h0 | h1 <;> linarith [ht01.1, ht01.2]⟩
        have hp1_src : staircaseRegMk p1 ∈ (lambdaChartHorizR lam hlam 1).source :=
          (mem_lambdaChartHorizR_source_iff hlam 1 p1).mpr
            (Or.inl ⟨rfl, ⟨by norm_num, by norm_num⟩, ⟨ht1.1, ht1.2.le⟩⟩)
        have hp1_val : lambdaChartHorizR lam hlam 1 (staircaseRegMk p1) = zf t := by
          rw [lambdaChartHorizR_apply_mk hlam 1
            (Or.inl ⟨rfl, ⟨by norm_num, by norm_num⟩, ⟨ht1.1, ht1.2.le⟩⟩)]
          simp only [↓reduceIte, p1, zf, hR_eq1, hH_eq1, one_mul]
          norm_num
        have hp1_eq : (lambdaChartHorizR lam hlam 1).symm (zf t) = staircaseRegMk p1 := by
          rw [← hp1_val, (lambdaChartHorizR lam hlam 1).left_inv hp1_src]
        refine ⟨staircaseRegMk p1, hp1_eq ▸ htU, ?_⟩
        rw [staircaseHorizCyl_eq_union_charts hlam 1]
        exact Or.inl ((mem_lambdaChartInt_source_iff hlam 1 p1).mpr
          ⟨rfl, ⟨by norm_num, by norm_num⟩, ht1⟩)
      have hqTop_cl : staircaseRegMk pTop0 ∈ closure (staircaseHorizCyl 1) := by
        rw [mem_closure_iff]; intro U hUo hUmem
        have hp_src : staircaseRegMk pTop0 ∈ (lambdaChartHorizL lam hlam 0).source :=
          (mem_lambdaChartHorizL_source_iff hlam 0 pTop0).mpr
            (Or.inl ⟨rfl, ⟨by norm_num, by norm_num⟩, ⟨zero_lt_one, le_rfl⟩⟩)
        have hval :
            lambdaChartHorizL lam hlam 0 (staircaseRegMk pTop0) = ((1 / 2 : ℝ) : ℂ) := by
          rw [lambdaChartHorizL_apply_mk hlam 0
            (Or.inl ⟨rfl, ⟨by norm_num, by norm_num⟩, ⟨zero_lt_one, le_rfl⟩⟩)]
          simp [pTop0, -Complex.ofReal_zpow]
        have hcont_inv := (lambdaChartHorizL lam hlam 0).continuousOn_invFun.continuousAt
          ((lambdaChartHorizL lam hlam 0).open_target.mem_nhds
            (hval ▸ (lambdaChartHorizL lam hlam 0).map_source hp_src))
        have hsymm :
            (lambdaChartHorizL lam hlam 0).symm ((1 / 2 : ℝ) : ℂ) = staircaseRegMk pTop0 := by
          rw [← hval, (lambdaChartHorizL lam hlam 0).left_inv hp_src]
        let zf : ℝ → ℂ := fun t ↦ ((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I
        have htend : Tendsto (fun t : ℝ ↦ (lambdaChartHorizL lam hlam 0).symm (zf t))
            (𝓝[>] 0) (𝓝 (staircaseRegMk pTop0)) := by
          have hc : Continuous zf := by fun_prop
          exact hsymm ▸ hcont_inv.tendsto.comp
            (by simpa [zf] using (hc.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds)
        have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ),
            (lambdaChartHorizL lam hlam 0).symm (zf t) ∈ U ∧ t ∈ Set.Ioo (0 : ℝ) 1 :=
          (htend.eventually (hUo.mem_nhds hUmem)).and (Ioo_mem_nhdsGT zero_lt_one)
        obtain ⟨t, htU, ht01⟩ := hev.exists
        let p1 : StaircaseRegPt :=
          ⟨(1, ⟨3 / 2, by norm_num, by norm_num⟩, ⟨t, ht01.1.le, ht01.2.le⟩),
            fun h ↦ by rcases h.2 with h0 | h1 <;> linarith [ht01.1, ht01.2]⟩
        have hp1_src : staircaseRegMk p1 ∈ (lambdaChartHorizL lam hlam 0).source :=
          (mem_lambdaChartHorizL_source_iff hlam 0 p1).mpr
            (Or.inr ⟨by dsimp only [p1]; omega, ⟨by norm_num, by norm_num⟩,
              ⟨ht01.1.le, ht01.2⟩⟩)
        have hp1_val : lambdaChartHorizL lam hlam 0 (staircaseRegMk p1) = zf t := by
          rw [lambdaChartHorizL_apply_mk hlam 0
            (Or.inr ⟨by dsimp only [p1]; omega, ⟨by norm_num, by norm_num⟩,
              ⟨ht01.1.le, ht01.2⟩⟩)]
          simp only [show (1 : ℤ) ≠ 0 by omega, ↓reduceIte, p1, zf, hL_eq1, hH_eq1, one_mul]
          norm_num
        have hp1_eq : (lambdaChartHorizL lam hlam 0).symm (zf t) = staircaseRegMk p1 := by
          rw [← hp1_val, (lambdaChartHorizL lam hlam 0).left_inv hp1_src]
        refine ⟨staircaseRegMk p1, hp1_eq ▸ htU, ?_⟩
        rw [staircaseHorizCyl_eq_union_charts hlam 1]
        exact Or.inl ((mem_lambdaChartInt_source_iff hlam 1 p1).mpr
          ⟨rfl, ⟨by norm_num, by norm_num⟩, ht01⟩)
      have hfqBot_cl : f' (staircaseRegMk pBot0) ∈ closure (staircaseHorizCyl m') := by
        rw [← hm'_img]
        exact image_closure_subset_closure_image f'.continuous ⟨_, hqBot_cl, rfl⟩
      have hfqTop_cl : f' (staircaseRegMk pTop0) ∈ closure (staircaseHorizCyl m') := by
        rw [← hm'_img]
        exact image_closure_subset_closure_image f'.continuous ⟨_, hqTop_cl, rfl⟩
      have htend_bot0 : Tendsto (fun Y : ℝ ↦
          if h : Y ∈ Set.Ioo 0 (lambdaStepHeight lam 0) then cylPt hlam 0 (1 / 2) h
          else staircaseRegMk pBot0) (𝓝[>] 0) (𝓝 (staircaseRegMk pBot0)) := by
        have hp_src : staircaseRegMk pBot0 ∈ (lambdaChartHorizR lam hlam 1).source :=
          (mem_lambdaChartHorizR_source_iff hlam 1 pBot0).mpr
            (Or.inr ⟨by dsimp only [pBot0]; omega, ⟨by norm_num, by norm_num⟩,
              ⟨le_rfl, zero_lt_one⟩⟩)
        have hval :
            lambdaChartHorizR lam hlam 1 (staircaseRegMk pBot0) = ((1 / 2 : ℝ) : ℂ) := by
          rw [lambdaChartHorizR_apply_mk hlam 1
            (Or.inr ⟨by dsimp only [pBot0]; omega, ⟨by norm_num, by norm_num⟩,
              ⟨le_rfl, zero_lt_one⟩⟩)]
          simp [pBot0, -Complex.ofReal_zpow]
        have hcont_inv := (lambdaChartHorizR lam hlam 1).continuousOn_invFun.continuousAt
          ((lambdaChartHorizR lam hlam 1).open_target.mem_nhds
            (hval ▸ (lambdaChartHorizR lam hlam 1).map_source hp_src))
        have hsymm :
            (lambdaChartHorizR lam hlam 1).symm ((1 / 2 : ℝ) : ℂ) = staircaseRegMk pBot0 := by
          rw [← hval, (lambdaChartHorizR lam hlam 1).left_inv hp_src]
        have htend_s : Tendsto (fun Y : ℝ ↦
            (lambdaChartHorizR lam hlam 1).symm (((1 / 2 : ℝ) : ℂ) + (Y : ℂ) * Complex.I))
            (𝓝[>] 0) (𝓝 (staircaseRegMk pBot0)) := by
          have hc : Continuous (fun Y : ℝ ↦ ((1 / 2 : ℝ) : ℂ) + (Y : ℂ) * Complex.I) := by
            fun_prop
          exact hsymm ▸ hcont_inv.tendsto.comp
            (by simpa using (hc.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds)
        refine htend_s.congr' ?_
        filter_upwards [Ioo_mem_nhdsGT (lambdaStepHeight_pos hlam 0)] with Y hY
        rw [dite_eq_left hY]
        have hY01 : Y ∈ Set.Ioo (0 : ℝ) 1 := by rwa [hH_eq1] at hY
        let pY : StaircaseRegPt :=
          ⟨(0, ⟨1 / 2, by norm_num, by norm_num⟩, ⟨Y, hY01.1.le, hY01.2.le⟩),
            fun h ↦ by rcases h.2 with h0 | h1 <;> linarith [hY01.1, hY01.2]⟩
        have hpY_src : staircaseRegMk pY ∈ (lambdaChartHorizR lam hlam 1).source :=
          (mem_lambdaChartHorizR_source_iff hlam 1 pY).mpr
            (Or.inr ⟨by dsimp only [pY]; omega, ⟨by norm_num, by norm_num⟩,
              ⟨hY01.1.le, hY01.2⟩⟩)
        have hpY_val : lambdaChartHorizR lam hlam 1 (staircaseRegMk pY) =
            ((1 / 2 : ℝ) : ℂ) + (Y : ℂ) * Complex.I := by
          rw [lambdaChartHorizR_apply_mk hlam 1
            (Or.inr ⟨by dsimp only [pY]; omega, ⟨by norm_num, by norm_num⟩,
              ⟨hY01.1.le, hY01.2⟩⟩)]
          simp [pY, hH_eq1, -Complex.ofReal_zpow]
        rw [← hpY_val, (lambdaChartHorizR lam hlam 1).left_inv hpY_src]
        have hInt_pY := (mem_lambdaChartInt_source_iff hlam 0 pY).mpr
          ⟨rfl, ⟨by norm_num, by norm_num⟩, hY01⟩
        have hpair := cylPt_mem_lambdaChartInt hlam 0 (X := 1 / 2) (by rw [hW_eq2]; norm_num) hY
        refine (lambdaChartInt lam hlam 0).injOn hInt_pY hpair.1 ?_
        rw [lambdaChartInt_apply_mk hlam 0 rfl ⟨by norm_num, by norm_num⟩ hY01, hpair.2]
        apply Complex.ext
        · simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
            Complex.ofReal_im, Complex.I_im, lambdaStaircaseStepX_eq, pY]
          norm_num
        · simp [pY, hH_eq1, -Complex.ofReal_zpow]
      have hneg_pBot0 : hooperNegOneHomeo (staircaseRegMk pBot0) = staircaseRegMk pTop0 := by
        have h := hooperNegOneHomeo_apply_mk_left (n := 0) (x := 1 / 2) (y := 0)
          ⟨by norm_num, by norm_num⟩ ⟨le_rfl, zero_le_one⟩
          (fun h ↦ by rcases h.1 with h0 | h0 | h0 <;> norm_num at h0)
          (fun h ↦ by rcases h.1 with h0 | h0 | h0 <;> norm_num at h0)
        refine h.trans ?_
        congr 1; apply Subtype.ext
        exact Prod.ext rfl (Prod.ext (Subtype.ext (by norm_num)) (Subtype.ext (by norm_num)))
      let fTop' : InfiniteStaircaseRegular ≃ₜ InfiniteStaircaseRegular :=
        hooperNegOneHomeo.trans (f'.trans hooperNegOneHomeo)
      have hneg_cyl : hooperNegOneHomeo '' staircaseHorizCyl m' ⊆ staircaseHorizCyl m' := by
        rintro _ ⟨q, hq, rfl⟩
        obtain ⟨X, Y, hY, _, rfl⟩ := exists_cylPt_of_mem_horizCyl hlam hq
        obtain ⟨hY', heq⟩ := hooperNegOne_cylPt hlam m' X hY
        rw [heq]; exact cylPt_mem_horizCyl hlam m' _ hY'
      have hfq2_cl : fTop' (staircaseRegMk pBot0) ∈ closure (staircaseHorizCyl m') := by
        have h1 : fTop' (staircaseRegMk pBot0) =
            hooperNegOneHomeo (f' (staircaseRegMk pTop0)) := by
          change hooperNegOneHomeo (f' (hooperNegOneHomeo (staircaseRegMk pBot0))) = _
          rw [hneg_pBot0]
        rw [h1]
        exact closure_mono hneg_cyl
          (image_closure_subset_closure_image hooperNegOneHomeo.continuous ⟨_, hfqTop_cl, rfl⟩)
      have hnot_v : ∀ z : ℤ, ¬ vCoord' lam k' ((z : ℝ) + 1 / 2) := fun z hv ↦ by
        rw [hvCoord_iff_int] at hv; obtain ⟨w, hw⟩ := hv
        have h2 : (2 * (w - z) : ℤ) = 1 := by
          exact_mod_cast (show ((2 * (w - z) : ℤ) : ℝ) = 1 by push_cast; linarith)
        omega
      have hu2_not : ¬ vCoord' lam k' (-(zc' : ℝ) - 1 / 2) := by
        rw [show -(zc' : ℝ) - 1 / 2 = ((-zc' - 1 : ℤ) : ℝ) + 1 / 2 by push_cast; ring]
        exact hnot_v (-zc' - 1)
      have hf1_tend : Tendsto (fun Y : ℝ ↦
          if h : Y ∈ Set.Ioo 0 (lambdaStepHeight lam k')
          then cylPt hlam k' (((zc' : ℝ) + 1 / 2) + 1 * Y) h else f' (staircaseRegMk pBot0))
          (𝓝[>] 0) (𝓝 (f' (staircaseRegMk pBot0))) := by
        refine (f'.continuous.continuousAt.tendsto.comp htend_bot0).congr' ?_
        filter_upwards [Ioo_mem_nhdsGT (lambdaStepHeight_pos hlam 0)] with Y hY
        have hYk : Y ∈ Set.Ioo 0 (lambdaStepHeight lam k') := by rw [hH_eq1] at hY ⊢; exact hY
        simp only [Function.comp_apply, dite_eq_left hY, dite_eq_left hYk]
        obtain ⟨hY', heq⟩ := hform2 (1 / 2) Y hY
        rw [heq, cylPt_eq_iff]; exact ⟨⟨0, by rw [hzc']; ring⟩, rfl⟩
      have hf2_tend : Tendsto (fun Y : ℝ ↦
          if h : Y ∈ Set.Ioo 0 (lambdaStepHeight lam k')
          then cylPt hlam k' ((-(zc' : ℝ) - 1 / 2) + 1 * Y) h else fTop' (staircaseRegMk pBot0))
          (𝓝[>] 0) (𝓝 (fTop' (staircaseRegMk pBot0))) := by
        refine (fTop'.continuous.continuousAt.tendsto.comp htend_bot0).congr' ?_
        filter_upwards [Ioo_mem_nhdsGT (lambdaStepHeight_pos hlam 0)] with Y hY
        have hYk : Y ∈ Set.Ioo 0 (lambdaStepHeight lam k') := by rw [hH_eq1] at hY ⊢; exact hY
        simp only [Function.comp_apply, dite_eq_left hY, dite_eq_left hYk]
        obtain ⟨hY1, hneg1⟩ := hooperNegOne_cylPt hlam 0 (1 / 2) hY
        obtain ⟨hY2, hf2⟩ := hform2 (lambdaStaircaseRoot lam ^ (2 * (0 : ℤ)) - 1 / 2)
          (lambdaStepHeight lam 0 - Y) hY1
        obtain ⟨hY3, hneg3⟩ := hooperNegOne_cylPt hlam k' _ hY2
        change hooperNegOneHomeo (f' (hooperNegOneHomeo (cylPt hlam 0 (1 / 2) hY))) = _
        rw [hneg1, hf2, hneg3, cylPt_eq_iff]
        exact ⟨⟨0, by rw [hL_eq1, hL_eq1, hH_eq1, hzc']; ring⟩,
          by rw [hH_eq1, hH_eq1]; ring⟩
      obtain ⟨q1, hq1_src, hq1_tend⟩ := cylPt_tendsto_zero_of_not_vCoord hlam k'
        ((zc' : ℝ) + 1 / 2) 1 (hnot_v zc') (f' (staircaseRegMk pBot0))
      obtain ⟨q2, hq2_src, hq2_tend⟩ := cylPt_tendsto_zero_of_not_vCoord hlam k'
        (-(zc' : ℝ) - 1 / 2) 1 hu2_not (fTop' (staircaseRegMk pBot0))
      rw [tendsto_nhds_unique hq1_tend hf1_tend] at hq1_src
      rw [tendsto_nhds_unique hq2_tend hf2_tend] at hq2_src
      have hfr_half : ∀ (a : ℤ) (r : ℝ), r ∈ Set.Ico (0 : ℝ) 1 →
          Int.fract ((2 * (a : ℝ) + 2 * r) / lambdaStepWidth lam k') *
            lambdaStepWidth lam k' = 2 * r := fun a r hr ↦ by
        rw [hW_eq2, show (2 * (a : ℝ) + 2 * r) / 2 = (a : ℝ) + r by ring,
          Int.fract_intCast_add, Int.fract_eq_self.mpr hr]; ring
      rcases (show zc' % 2 = 0 ∨ zc' % 2 = 1 by omega) with heven | hodd
      · have hzc_eq : (zc' : ℝ) = 2 * ((zc' / 2 : ℤ) : ℝ) := by
          exact_mod_cast (show zc' = 2 * (zc' / 2) by omega)
        have hf1_fr : Int.fract (((zc' : ℝ) + 1 / 2) / lambdaStepWidth lam k') *
            lambdaStepWidth lam k' = 1 / 2 := by
          rw [show (zc' : ℝ) + 1 / 2 = 2 * ((zc' / 2 : ℤ) : ℝ) + 2 * (1 / 4) by linarith]
          rw [hfr_half _ (1 / 4) ⟨by norm_num, by norm_num⟩]; norm_num
        have hf2_fr : Int.fract ((-(zc' : ℝ) - 1 / 2) / lambdaStepWidth lam k') *
            lambdaStepWidth lam k' = 3 / 2 := by
          rw [show -(zc' : ℝ) - 1 / 2 = 2 * ((-(zc' / 2) - 1 : ℤ) : ℝ) + 2 * (3 / 4) by
            push_cast; linarith]
          rw [hfr_half _ (3 / 4) ⟨by norm_num, by norm_num⟩]; norm_num
        simp only [hf1_fr, hL_eq1, show (1 / 2 : ℝ) < 1 by norm_num, ↓reduceIte] at hq1_src
        simp only [hf2_fr, hL_eq1, show ¬ (3 / 2 : ℝ) < 1 by norm_num, ↓reduceIte] at hq2_src
        have hm1 := hcl_R _ hfqBot_cl hq1_src
        have hm2 := hcl_L _ hfq2_cl hq2_src; omega
      · have hzc_eq : (zc' : ℝ) = 2 * ((zc' / 2 : ℤ) : ℝ) + 1 := by
          exact_mod_cast (show zc' = 2 * (zc' / 2) + 1 by omega)
        have hf1_fr : Int.fract (((zc' : ℝ) + 1 / 2) / lambdaStepWidth lam k') *
            lambdaStepWidth lam k' = 3 / 2 := by
          rw [show (zc' : ℝ) + 1 / 2 = 2 * ((zc' / 2 : ℤ) : ℝ) + 2 * (3 / 4) by linarith]
          rw [hfr_half _ (3 / 4) ⟨by norm_num, by norm_num⟩]; norm_num
        have hf2_fr : Int.fract ((-(zc' : ℝ) - 1 / 2) / lambdaStepWidth lam k') *
            lambdaStepWidth lam k' = 1 / 2 := by
          rw [show -(zc' : ℝ) - 1 / 2 = 2 * ((-(zc' / 2) - 1 : ℤ) : ℝ) + 2 * (1 / 4) by
            push_cast; linarith]
          rw [hfr_half _ (1 / 4) ⟨by norm_num, by norm_num⟩]; norm_num
        simp only [hf1_fr, hL_eq1, show ¬ (3 / 2 : ℝ) < 1 by norm_num, ↓reduceIte] at hq1_src
        simp only [hf2_fr, hL_eq1, show (1 / 2 : ℝ) < 1 by norm_num, ↓reduceIte] at hq2_src
        have hm1 := hcl_L _ hfqBot_cl hq1_src
        have hm2 := hcl_R _ hfq2_cl hq2_src; omega
  · -- Case `r > 1` (`lam > 2`).
    obtain ⟨f, hf⟩ := hex_reg hB
    obtain ⟨k, hk_img⟩ := upperTri_maps_horizCyl hlam hf h10 (by linarith) (by linarith) 0
    obtain ⟨hH_eq, _, c₀, hform⟩ :=
      upperTri_cyl_formula hlam hf h10 (by linarith) (by linarith) hk_img
    have hH_eq0 : lambdaStepHeight lam 0 = lambdaStepHeight lam k := by
      rw [h11, one_mul] at hH_eq; exact hH_eq
    have hk0 : k = 0 := by
      have hinj := (zpow_right_strictMono₀ hr_gt1).injective hH_eq0
      omega
    subst hk0
    have hform' : ∀ (X Y : ℝ) (hY : Y ∈ Set.Ioo 0 (lambdaStepHeight lam 0)),
        ∃ hY' : Y ∈ Set.Ioo 0 (lambdaStepHeight lam 0),
          f (cylPt hlam 0 X hY) = cylPt hlam 0 (c₀ + X + B.val 0 1 * Y) hY' := fun X Y hY ↦ by
      obtain ⟨hY', heq⟩ := hform X Y hY
      have hY'' : Y ∈ Set.Ioo 0 (lambdaStepHeight lam 0) := by rwa [h11, one_mul] at hY'
      refine ⟨hY'', ?_⟩
      rw [heq, cylPt_eq_iff]; exact ⟨⟨0, by rw [h00]; ring⟩, by rw [h11, one_mul]⟩
    have hv := vCoord'_iff_of_unitri hlam rfl hform'
    have htrans_mul : ∀ τ : ℝ, (∀ X : ℝ, vCoord' lam 0 X ↔ vCoord' lam 0 (τ + X)) →
        ∃ z : ℤ, τ = (z : ℝ) * lambdaStepWidth lam 0 := fun τ hτ ↦ by
      have hL0 : lambdaStaircaseRoot lam ^ (2 * (0 : ℤ)) = 1 := by simp
      have hR0_lt : lambdaStaircaseRoot lam ^ (2 * (0 : ℤ) - 2) < 1 :=
        (zpow_right_strictMono₀ hr_gt1 (show (2 * (0 : ℤ) - 2) < 0 by omega)).trans_eq (by simp)
      have hR0_pos : 0 < lambdaStaircaseRoot lam ^ (2 * (0 : ℤ) - 2) := zpow_pos hr_pos _
      have hW0_eq : lambdaStepWidth lam 0 = 1 + lambdaStaircaseRoot lam ^ (2 * (0 : ℤ) - 2) := by
        rw [lambdaStepWidth_eq, hL0]
      have hτ_in : vCoord' lam 0 τ := by
        have := (hτ 0).mp ⟨0, Or.inl (by simp)⟩; rwa [add_zero] at this
      obtain ⟨z, hz | hz⟩ := hτ_in
      · exact ⟨z, hz⟩
      · exfalso
        obtain ⟨j, hj | hj⟩ := (hτ 1).mp ⟨0, Or.inr (by simp)⟩
        · rw [hz, hL0] at hj
          have hmul : ((j - z : ℤ) : ℝ) * lambdaStepWidth lam 0 = 2 := by push_cast; linarith
          have h1' : (1 : ℤ) < j - z := by
            exact_mod_cast (by nlinarith [hW0_eq, hR0_lt] : (1 : ℝ) < ((j - z : ℤ) : ℝ))
          have h2' : j - z < 2 := by
            exact_mod_cast (by nlinarith [hW0_eq, hR0_pos] : ((j - z : ℤ) : ℝ) < 2)
          omega
        · rw [hz, hL0] at hj
          have hmul : ((j - z : ℤ) : ℝ) * lambdaStepWidth lam 0 = 1 := by push_cast; linarith
          have h1' : (0 : ℤ) < j - z := by
            exact_mod_cast (by nlinarith [hW0_eq, hR0_pos] : (0 : ℝ) < ((j - z : ℤ) : ℝ))
          have h2' : j - z < 1 := by
            exact_mod_cast (by nlinarith [hW0_eq, hR0_pos] : ((j - z : ℤ) : ℝ) < 1)
          omega
    obtain ⟨z₁, hz₁⟩ := htrans_mul c₀ hv.1
    obtain ⟨z₂, hz₂⟩ := htrans_mul (c₀ + B.val 0 1 * lambdaStepHeight lam 0) (fun X ↦ by
      have := hv.2 X; rwa [show c₀ + X + B.val 0 1 * lambdaStepHeight lam 0 =
        (c₀ + B.val 0 1 * lambdaStepHeight lam 0) + X by ring] at this)
    have hb_eq : B.val 0 1 = ((z₂ - z₁ : ℤ) : ℝ) * lam := by
      have hH0 : 0 < lambdaStepHeight lam 0 := lambdaStepHeight_pos hlam 0
      have hW0_lam := lambdaStepWidth_eq_mul_height hlam 0
      have h1 : B.val 0 1 * lambdaStepHeight lam 0 =
          ((z₂ - z₁ : ℤ) : ℝ) * (lam * lambdaStepHeight lam 0) := by
        rw [← hW0_lam]; push_cast; linarith
      exact mul_right_cancel₀ hH0.ne' (by linarith)
    have hB_eq : B =
        (Matrix.SpecialLinearGroup.mapGL ℝ (parabolicHoriz lam)) ^ (z₂ - z₁) := by
      apply Units.ext; rw [mapGL_parabolicHoriz_zpow_val']
      ext i j; fin_cases i <;> fin_cases j <;> simp [h00, h10, h11, hb_eq]
    rw [hB_eq]
    exact (hooperStaircaseAffineGroup lam hlam).zpow_mem
      (mapGL_parabolicHoriz_mem_hooperStaircaseAffineGroup hlam) (z₂ - z₁)

/-- **Full orientation-preserving affine derivative group of Hooper's `λ`-staircase**:
`oneFormPosAffineDerivSet (lambdaStaircaseSurface lam hlam).form` equals
`hooperStaircaseAffineGroup lam hlam` for every `λ ≥ 2`. -/
theorem oneFormPosAffineDerivSet_lambdaStaircaseSurface {lam : ℝ} (hlam : 2 ≤ lam) :
    oneFormPosAffineDerivSet (lambdaStaircaseSurface lam hlam).form =
      (hooperStaircaseAffineGroup lam hlam : Set (GL (Fin 2) ℝ)) := by
  refine Set.Subset.antisymm ?_ (hooperStaircaseAffineGroup_subset_oneFormPosAffineDerivSet hlam)
  intro A hA
  obtain ⟨G₁, hG₁, h10⟩ := exists_hooper_mul_lower_left_zero hlam hA
  have hB₁_in : G₁ * A ∈ oneFormPosAffineDerivSet (lambdaStaircaseSurface lam hlam).form :=
    mul_mem_oneFormPosAffineDerivSet
      (hooperStaircaseAffineGroup_subset_oneFormPosAffineDerivSet hlam hG₁) hA
  have hdet₁ : 0 < (G₁ * A).val.det := (mem_oneFormPosAffineDerivSet_iff _ _).mp hB₁_in |>.1
  have hdet_eq : (G₁ * A).val.det = (G₁ * A).val 0 0 * (G₁ * A).val 1 1 := by
    rw [Matrix.det_fin_two, h10, mul_zero, sub_zero]
  have h00_ne : (G₁ * A).val 0 0 ≠ 0 := fun h ↦ by rw [h, zero_mul] at hdet_eq; linarith
  have hpos : ∃ G₂ ∈ hooperStaircaseAffineGroup lam hlam,
      (G₂ * (G₁ * A)).val 1 0 = 0 ∧ 0 < (G₂ * (G₁ * A)).val 0 0 ∧
      0 < (G₂ * (G₁ * A)).val 1 1 := by
    rcases lt_or_gt_of_ne h00_ne with hlt | hgt
    · let neg1 : GL (Fin 2) ℝ := Matrix.SpecialLinearGroup.mapGL ℝ (-1 : SL(2, ℝ))
      have hneg_val : neg1.val = Matrix.of ![![(-1 : ℝ), 0], ![0, -1]] := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [neg1, Matrix.SpecialLinearGroup.mapGL]
      refine ⟨neg1, Subgroup.subset_closure (by simp [neg1]), ?_, ?_, ?_⟩
      · change (neg1.val * (G₁ * A).val) 1 0 = 0
        rw [hneg_val, Matrix.mul_apply, Fin.sum_univ_two]
        simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, zero_mul, zero_add,
          h10, mul_zero]
      · change 0 < (neg1.val * (G₁ * A).val) 0 0
        rw [hneg_val, Matrix.mul_apply, Fin.sum_univ_two]
        simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, zero_mul, add_zero]
        linarith
      · change 0 < (neg1.val * (G₁ * A).val) 1 1
        rw [hneg_val, Matrix.mul_apply, Fin.sum_univ_two]
        simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, zero_mul, zero_add]
        nlinarith
    · exact ⟨1, (hooperStaircaseAffineGroup lam hlam).one_mem, by rwa [one_mul],
        by rwa [one_mul], by rw [one_mul]; nlinarith⟩
  obtain ⟨G₂, hG₂, hB10, hB00, hB11⟩ := hpos
  let B : GL (Fin 2) ℝ := G₂ * (G₁ * A)
  have hB_in : B ∈ oneFormPosAffineDerivSet (lambdaStaircaseSurface lam hlam).form :=
    mul_mem_oneFormPosAffineDerivSet
      (hooperStaircaseAffineGroup_subset_oneFormPosAffineDerivSet hlam hG₂) hB₁_in
  obtain ⟨_, f, hf⟩ := (mem_oneFormPosAffineDerivSet_iff _ _).mp hB_in
  let e := LambdaStaircaseCarrier.homeoRegular lam hlam
  let fReg := e.symm.trans (f.trans e)
  have hf_eq : transportRegularHomeo lam hlam fReg = f := by
    ext x; change e.symm (e (f (e.symm (e x)))) = f x
    exact (e.symm_apply_apply _).trans (congrArg f (e.symm_apply_apply _))
  have hfReg := hf_eq.symm ▸ hf
  obtain ⟨m, hm_img⟩ := upperTri_maps_horizCyl hlam hfReg hB10 hB00 hB11 0
  obtain ⟨hH_eq, hW_eq, _⟩ := upperTri_cyl_formula hlam hfReg hB10 hB00 hB11 hm_img
  have hr_pos : 0 < lambdaStaircaseRoot lam := lambdaStaircaseRoot_pos hlam
  have hdiag : B.val 0 0 = lambdaStaircaseRoot lam ^ (2 * m) ∧
      B.val 1 1 = lambdaStaircaseRoot lam ^ (2 * m) := by
    have hH_ratio : lambdaStepHeight lam m =
        lambdaStaircaseRoot lam ^ (2 * m) * lambdaStepHeight lam 0 := by
      rw [lambdaStepHeight_eq, lambdaStepHeight_eq]
      rw [show (2 * m - 1 : ℤ) = 2 * m + (2 * (0 : ℤ) - 1) by omega, zpow_add₀ hr_pos.ne']
    have hW_ratio : lambdaStepWidth lam m =
        lambdaStaircaseRoot lam ^ (2 * m) * lambdaStepWidth lam 0 := by
      rw [lambdaStepWidth_eq_mul_height hlam m, lambdaStepWidth_eq_mul_height hlam 0, hH_ratio]
      ring
    exact ⟨mul_right_cancel₀ (lambdaStepWidth_pos hlam 0).ne' (hW_eq.trans hW_ratio),
      mul_right_cancel₀ (lambdaStepHeight_pos hlam 0).ne' (hH_eq.trans hH_ratio)⟩
  have hr2 : lambdaStaircaseRoot lam ^ 2 ≠ 0 := pow_ne_zero 2 hr_pos.ne'
  let H := hooperStaircaseAffineGroup lam hlam
  let S : GL (Fin 2) ℝ := (scalarGL2 (lambdaStaircaseRoot lam ^ 2) hr2) ^ (-m)
  have hS_mem : S ∈ H := H.zpow_mem (scalarGL2_sq_mem_hooperStaircaseAffineGroup hlam hr2) (-m)
  let B' : GL (Fin 2) ℝ := S * B
  have hB'_in : B' ∈ oneFormPosAffineDerivSet (lambdaStaircaseSurface lam hlam).form :=
    mul_mem_oneFormPosAffineDerivSet
      (hooperStaircaseAffineGroup_subset_oneFormPosAffineDerivSet hlam hS_mem) hB_in
  have hB'_00 : B'.val 0 0 = 1 := by
    change (S.val * B.val) 0 0 = 1
    rw [scalarGL2_sq_zpow_val hlam hr2 (-m), Matrix.mul_apply, Fin.sum_univ_two]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, zero_mul, add_zero,
      hdiag.1, ← zpow_add₀ hr_pos.ne']
    rw [show 2 * (-m) + 2 * m = 0 by omega, zpow_zero]
  have hB'_10 : B'.val 1 0 = 0 := by
    change (S.val * B.val) 1 0 = 0
    rw [scalarGL2_sq_zpow_val hlam hr2 (-m), Matrix.mul_apply, Fin.sum_univ_two]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, zero_mul, zero_add]
    rw [show B.val 1 0 = 0 from hB10, mul_zero]
  have hB'_11 : B'.val 1 1 = 1 := by
    change (S.val * B.val) 1 1 = 1
    rw [scalarGL2_sq_zpow_val hlam hr2 (-m), Matrix.mul_apply, Fin.sum_univ_two]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, zero_mul, zero_add,
      hdiag.2, ← zpow_add₀ hr_pos.ne']
    rw [show 2 * (-m) + 2 * m = 0 by omega, zpow_zero]
  have hB'_mem := unitri_mem_hooperGroup hlam hB'_in hB'_00 hB'_10 hB'_11
  rw [show A = (S * G₂ * G₁)⁻¹ * B' by simp [B', B, mul_assoc]]
  exact H.mul_mem (H.inv_mem (H.mul_mem (H.mul_mem hS_mem hG₂) hG₁)) hB'_mem

end PaperLib.Dynamics
