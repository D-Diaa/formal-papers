module

public import PaperLib.Analysis.HarmonicAnalysis.CurvedBilinearHilbert.Curves
public import PaperLib.Analysis.HarmonicAnalysis.CurvedBilinearHilbert.WavePacket
import PaperLib.Analysis.HarmonicAnalysis.CurvedBilinearHilbert.WavePacketOrthogonality
import PaperLib.Analysis.HarmonicAnalysis.CurvedBilinearHilbert.OscillatoryDecay
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Midpoint $L^2$ Exponential Decay for Bilinear Hilbert Transforms Along Non-Flat Smooth Curves

This module proves unconditionally (under standard Lean axioms) the unified peer-reviewed midpoint
$L^2$ exponential decay theorem underlying Victor Lie's $L^2$ and Banach-triangle theory of the
bilinear Hilbert transform along smooth non-flat curves, deduces both the positive-scale
($\mathcal{NF}_0$) and negative-scale ($\mathcal{NF}_\infty$) two-midpoint theorems via scale-set
monotonicity and $(g, h)$-swap symmetry, and records base-case, tail-nonvanishing, sharpness, and
non-degenerate witness results:

1. **General midpoint $L^2$ exponential decay**
   (`PaperLib.MeasureTheory.lie_midpoint_l2_decay`):
   for any curve $\gamma : \mathbb{R} \to \mathbb{R}$, scale subset $S \subseteq \mathbb{Z}$
   satisfying a uniform dyadic variation bound `HasDyadicVariationBound γ S M` with
   $\gamma'(2^{-j}) \ne 0$ for all $j \in S$, wave-packet cutoffs $\phi_f, \phi_g, \phi_h$,
   scale-uniform curved stationary-phase family $(r_j, r_j^{-1}, \phi_j^*)_{j \in \mathbb{Z}}$,
   and reflection flag `reflectH`, the $\ell^1(S)$ scale sum
   $\sum_{j \in S} |\Lambda_{j, m}^{(\sigma)}(f, g, h)|$ decays as $C \cdot 2^{-m / 16}$ at
   $(2, 2, \infty)$ for all $m \ge 4$ (Victor Lie, *Amer. J. Math.* **137** (2015), no. 2,
   313--364, Propositions 1 and 2, `doi:10.1353/ajm.2015.0013`).
2. **Positive-scale and negative-scale two-midpoint corollaries**
   (`PaperLib.MeasureTheory.lie_midpoint_l2_decay_pos`,
   `PaperLib.MeasureTheory.lie_midpoint_l2_decay_neg`):
   deduced cleanly from `lie_midpoint_l2_decay` at both $(2, 2, \infty)$ and $(2, \infty, 2)$ for
   $\gamma \in \mathcal{NF}_0$ ($j \ge j_0$) and $\gamma \in \mathcal{NF}_\infty$
   ($-(k + 1)$ with $k \ge k_0$).
3. **Unconditional theorems and non-degenerate witnesses (standard Lean axioms)**: monotonicity
   and negation invariance of `HasDyadicVariationBound`, tail derivative nonvanishing for
   $\mathcal{NF}_0$ and $\mathcal{NF}_\infty$ curves, unconditional empty-set and vanishing-cutoff
   base cases, logarithmic sharpness counterexample for `HasDyadicVariationBound`, affine
   sharpness counterexample for `IsNonFlatInfty`, logarithmic sharpness counterexample for
   `IsUniformCurvedStationaryPhaseFamily`, and non-degenerate joint-hypothesis witnesses.

## Main definitions

* `PaperLib.MeasureTheory.HasDyadicVariationBound`

## Main results

* `PaperLib.MeasureTheory.lie_midpoint_l2_decay`
* `PaperLib.MeasureTheory.lie_midpoint_l2_decay_pos`
* `PaperLib.MeasureTheory.lie_midpoint_l2_decay_neg`
* `PaperLib.MeasureTheory.exists_tail_deriv_pos_ne_zero_of_isNonFlatOrigin`
* `PaperLib.MeasureTheory.exists_tail_deriv_neg_ne_zero_of_isNonFlatInfty`
* `PaperLib.MeasureTheory.lie_midpoint_l2_decay_empty`
* `PaperLib.MeasureTheory.lie_midpoint_l2_decay_neg_zero_cutoff`
* `PaperLib.MeasureTheory.not_hasDyadicVariationBound_log`
* `PaperLib.MeasureTheory.not_isNonFlatInfty_affine`
* `PaperLib.MeasureTheory.not_isUniformCurvedStationaryPhaseFamily_log`

## References

* V. Lie, *On the boundedness of the bilinear Hilbert transform along "non-flat" smooth curves*,
  Amer. J. Math. **137** (2015), no. 2, 313--364, `doi:10.1353/ajm.2015.0013`.
* V. Lie, *On the boundedness of the bilinear Hilbert transform along "non-flat" smooth curves.
  The Banach triangle case ($L^r$, $1 \le r < \infty$)*, Adv. Math. **336** (2018), 296--352.
* V. Lie, *A unified approach to three themes in harmonic analysis (I & II)*, Adv. Math. **395**
  (2022), Paper No. 108150.
* C. Muscalu and W. Schlag, *Classical and Multilinear Harmonic Analysis*, Cambridge University
  Press, 2013, `doi:10.1017/cbo9781139047081`.
* E. M. Stein, *Harmonic Analysis (PMS-43)*, Princeton University Press, 1993,
  `doi:10.1515/9781400883929`.
* L. Grafakos, *Modern Fourier Analysis*, Springer, 2014, `doi:10.1007/978-1-4939-1230-8`.
-/

public section

open MeasureTheory
open scoped ENNReal NNReal

namespace PaperLib.MeasureTheory

/-- Uniform dyadic variation bound on a scale set $S \subseteq \mathbb{Z}$ for a curve
$\gamma : \mathbb{R} \to \mathbb{R}$: for every $\alpha > 0$, at most $M$ scales $j \in S$
satisfy $|2^{-j} \gamma'(2^{-j})| \in [\alpha, 2 \alpha]$. -/
def HasDyadicVariationBound (γ : ℝ → ℝ) (S : Set ℤ) (M : ℕ) : Prop :=
  ∀ α > (0 : ℝ),
    {j : ℤ | j ∈ S ∧
      |(2 : ℝ) ^ (-j) * deriv γ ((2 : ℝ) ^ (-j))| ∈ Set.Icc α (2 * α)}.Finite ∧
    Set.ncard {j : ℤ | j ∈ S ∧
      |(2 : ℝ) ^ (-j) * deriv γ ((2 : ℝ) ^ (-j))| ∈ Set.Icc α (2 * α)} ≤ M

theorem hasDyadicVariationBound_iff {γ : ℝ → ℝ} {S : Set ℤ} {M : ℕ} :
    HasDyadicVariationBound γ S M ↔
      ∀ α > (0 : ℝ),
        {j : ℤ | j ∈ S ∧
          |(2 : ℝ) ^ (-j) * deriv γ ((2 : ℝ) ^ (-j))| ∈ Set.Icc α (2 * α)}.Finite ∧
        Set.ncard {j : ℤ | j ∈ S ∧
          |(2 : ℝ) ^ (-j) * deriv γ ((2 : ℝ) ^ (-j))| ∈ Set.Icc α (2 * α)} ≤ M :=
  Iff.rfl

theorem HasDyadicVariationBound.mono {γ : ℝ → ℝ} {S₁ S₂ : Set ℤ} {M : ℕ}
    (hsub : S₁ ⊆ S₂) (h : HasDyadicVariationBound γ S₂ M) :
    HasDyadicVariationBound γ S₁ M := fun α hα ↦ by
  obtain ⟨hfin, hcard⟩ := h α hα
  have hs : {j : ℤ | j ∈ S₁ ∧
        |(2 : ℝ) ^ (-j) * deriv γ ((2 : ℝ) ^ (-j))| ∈ Set.Icc α (2 * α)} ⊆
      {j : ℤ | j ∈ S₂ ∧
        |(2 : ℝ) ^ (-j) * deriv γ ((2 : ℝ) ^ (-j))| ∈ Set.Icc α (2 * α)} :=
    fun _ hj ↦ ⟨hsub hj.1, hj.2⟩
  exact ⟨hfin.subset hs, (Set.ncard_le_ncard hs hfin).trans hcard⟩

theorem HasDyadicVariationBound.neg {γ : ℝ → ℝ} {S : Set ℤ} {M : ℕ}
    (h : HasDyadicVariationBound γ S M) :
    HasDyadicVariationBound (-γ) S M := fun α hα ↦ by
  have hset :
      {j : ℤ | j ∈ S ∧
        |(2 : ℝ) ^ (-j) * deriv (-γ) ((2 : ℝ) ^ (-j))| ∈ Set.Icc α (2 * α)} =
      {j : ℤ | j ∈ S ∧
        |(2 : ℝ) ^ (-j) * deriv γ ((2 : ℝ) ^ (-j))| ∈ Set.Icc α (2 * α)} := by
    ext j
    simp only [Set.mem_ofPred_eq, deriv.neg, mul_neg, abs_neg]
  rw [hset]
  exact h α hα

/-- **Lie's general midpoint $L^2$ exponential decay theorem** (Victor Lie, *On the boundedness of
the bilinear Hilbert transform along "non-flat" smooth curves*, *Amer. J. Math.* **137** (2015),
no. 2, 313--364, Propositions 1 and 2, `doi:10.1353/ajm.2015.0013`): for any curve
$\gamma : \mathbb{R} \to \mathbb{R}$, scale subset $S \subseteq \mathbb{Z}$, and uniform dyadic
variation bound `HasDyadicVariationBound γ S M` with $\gamma'(2^{-j}) \ne 0$ for every $j \in S$,
any wave-packet cutoffs $\phi_f, \phi_g, \phi_h$, any scale-uniform curved stationary-phase family
$(r_j, r_j^{-1}, \phi_j^*)_{j \in \mathbb{Z}}$ at parameter $C_\gamma > 1$, and any reflection flag
`reflectH`, there exists $C \ge 0$ such that for all $m \ge 4$ and all $f, g \in L^2(\mathbb{R})$,
$h \in L^\infty(\mathbb{R})$, the $\ell^1(S)$ scale sum
$\sum_{j \in S} |\Lambda_{j, m}^{(\sigma)}(f, g, h)|$ decays as
$C \cdot 2^{-m / 16} \|f\|_{L^2} \|g\|_{L^2} \|h\|_{L^\infty}$. -/
theorem lie_midpoint_l2_decay
    {γ : ℝ → ℝ} {S : Set ℤ} {M : ℕ}
    (hvar : HasDyadicVariationBound γ S M)
    (hd : ∀ j ∈ S, deriv γ ((2 : ℝ) ^ (-j)) ≠ 0)
    {Cγ : ℝ} {rFam rInvFam : ℤ → ℝ → ℝ} {ϕf ϕg ϕh : ℝ → ℂ} {ϕStarFam : ℤ → ℝ → ℂ}
    (hϕf : IsWavePacketCutoff ϕf) (hϕg : IsWavePacketCutoff ϕg) (hϕh : IsWavePacketCutoff ϕh)
    (hPhase : IsUniformCurvedStationaryPhaseFamily Cγ rFam rInvFam ϕStarFam)
    (reflectH : Bool) :
    ∃ C ≥ (0 : ℝ), ∀ ⦃m : ℕ⦄, 4 ≤ m →
      ∀ ⦃f g h : ℝ → ℂ⦄, MemLp f 2 volume → MemLp g 2 volume → MemLp h ⊤ volume →
        ∑' j : S,
          ‖generalWavePacketFamilyPiece γ rFam rInvFam ϕf ϕg ϕh ϕStarFam reflectH
              j.1 m f g h‖ₑ ≤
            ENNReal.ofReal (C * midpointL2DecayFactor m) *
              eLpNorm f 2 volume * eLpNorm g 2 volume * eLpNorm h ⊤ volume := by
  obtain ⟨C₁, hC₁, hpiece⟩ :=
    exists_norm_generalWavePacketFamilyPiece_le (γ := γ) hϕf hϕg hϕh hPhase reflectH
  obtain ⟨Mf, _, hMf⟩ :=
    exists_norm_le_of_continuous_hasCompactSupport hϕf.contDiff.continuous hϕf.hasCompactSupport
  obtain ⟨Mg, _, hMg⟩ :=
    exists_norm_le_of_continuous_hasCompactSupport hϕg.contDiff.continuous hϕg.hasCompactSupport
  let Cf : ℝ := 7 * (2 * Real.pi * Mf) ^ 2
  let Cg : ℝ := 63 * (M : ℝ) * (2 * Real.pi * Mg) ^ 2
  have hCf_nn : 0 ≤ Cf := by dsimp [Cf]; positivity
  have hCg_nn : 0 ≤ Cg := by dsimp [Cg]; positivity
  refine ⟨C₁ * Real.sqrt (Cf * Cg), by positivity, fun m hm f g h hf hg hh ↦ ?_⟩
  let a : S → ℝ≥0∞ := fun j ↦
    eLpNorm (convOp f (invFourierTransformPaper (wavePacketPhiScale ϕf ((m : ℤ) + j.1)))) 2 volume
  let b : S → ℝ≥0∞ := fun j ↦
    (∑ p₀ ∈ dyadicIndexSet m,
      eLpNorm (convOp g (invFourierTransformPaper (wavePacketPhiFreq γ ϕg j.1 (p₀ : ℝ))))
        2 volume ^ (2 : ℝ)) ^ ((1 : ℝ) / 2)
  have htsum_ab : ∑' j : S, a j * b j ≤
      (∑' j : S, a j ^ (2 : ℝ)) ^ ((1 : ℝ) / 2) * (∑' j : S, b j ^ (2 : ℝ)) ^ ((1 : ℝ) / 2) := by
    rw [tsum_eq_iSup_sum]
    refine iSup_le fun s ↦ ?_
    calc ∑ j ∈ s, a j * b j
        ≤ (∑ j ∈ s, a j ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) *
            (∑ j ∈ s, b j ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) :=
          ENNReal.inner_le_Lp_mul_Lq s a b Real.HolderConjugate.two_two
      _ ≤ (∑' j : S, a j ^ (2 : ℝ)) ^ ((1 : ℝ) / 2) *
            (∑' j : S, b j ^ (2 : ℝ)) ^ ((1 : ℝ) / 2) := by
          gcongr
          · exact sum_le_tsum s
          · exact sum_le_tsum s
  have ha_sq : ∑' j : S, a j ^ (2 : ℝ) ≤ ENNReal.ofReal Cf * eLpNorm f 2 volume ^ (2 : ℝ) :=
    tsum_eLpNorm_convOp_wavePacketPhiScale_sq_le hϕf hMf m hf
  have hb_sq : ∑' j : S, b j ^ (2 : ℝ) ≤ ENNReal.ofReal Cg * eLpNorm g 2 volume ^ (2 : ℝ) := by
    have hb_eq : ∀ j : S, b j ^ (2 : ℝ) = ∑ p₀ ∈ dyadicIndexSet m,
        eLpNorm (convOp g (invFourierTransformPaper (wavePacketPhiFreq γ ϕg j.1 (p₀ : ℝ))))
          2 volume ^ (2 : ℝ) := fun j ↦ by
      dsimp [b]
      rw [← ENNReal.rpow_mul, one_div_mul_cancel (by norm_num : (2 : ℝ) ≠ 0), ENNReal.rpow_one]
    simp_rw [hb_eq]
    exact tsum_sum_eLpNorm_convOp_wavePacketPhiFreq_sq_le hvar hd hϕg hMg hm hg
  have ha_half : (∑' j : S, a j ^ (2 : ℝ)) ^ ((1 : ℝ) / 2) ≤
      ENNReal.ofReal (Real.sqrt Cf) * eLpNorm f 2 volume := by
    calc (∑' j : S, a j ^ (2 : ℝ)) ^ ((1 : ℝ) / 2)
        ≤ (ENNReal.ofReal Cf * eLpNorm f 2 volume ^ (2 : ℝ)) ^ ((1 : ℝ) / 2) :=
          ENNReal.rpow_le_rpow ha_sq (by norm_num)
      _ = ENNReal.ofReal Cf ^ ((1 : ℝ) / 2) *
            (eLpNorm f 2 volume ^ (2 : ℝ)) ^ ((1 : ℝ) / 2) :=
          ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)
      _ = ENNReal.ofReal (Real.sqrt Cf) * eLpNorm f 2 volume := by
          rw [ENNReal.ofReal_rpow_of_nonneg hCf_nn (by norm_num), ← Real.sqrt_eq_rpow,
            ← ENNReal.rpow_mul, mul_one_div_cancel (by norm_num : (2 : ℝ) ≠ 0), ENNReal.rpow_one]
  have hb_half : (∑' j : S, b j ^ (2 : ℝ)) ^ ((1 : ℝ) / 2) ≤
      ENNReal.ofReal (Real.sqrt Cg) * eLpNorm g 2 volume := by
    calc (∑' j : S, b j ^ (2 : ℝ)) ^ ((1 : ℝ) / 2)
        ≤ (ENNReal.ofReal Cg * eLpNorm g 2 volume ^ (2 : ℝ)) ^ ((1 : ℝ) / 2) :=
          ENNReal.rpow_le_rpow hb_sq (by norm_num)
      _ = ENNReal.ofReal Cg ^ ((1 : ℝ) / 2) *
            (eLpNorm g 2 volume ^ (2 : ℝ)) ^ ((1 : ℝ) / 2) :=
          ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)
      _ = ENNReal.ofReal (Real.sqrt Cg) * eLpNorm g 2 volume := by
          rw [ENNReal.ofReal_rpow_of_nonneg hCg_nn (by norm_num), ← Real.sqrt_eq_rpow,
            ← ENNReal.rpow_mul, mul_one_div_cancel (by norm_num : (2 : ℝ) ≠ 0), ENNReal.rpow_one]
  calc ∑' j : S,
        ‖generalWavePacketFamilyPiece γ rFam rInvFam ϕf ϕg ϕh ϕStarFam reflectH
            j.1 m f g h‖ₑ
      ≤ ∑' j : S,
          ENNReal.ofReal (C₁ * midpointL2DecayFactor m) * a j * b j * eLpNorm h ⊤ volume :=
        tsum_le_tsum fun j ↦ hpiece j.1 (hd j.1 j.2) hm hf hg hh
    _ = ENNReal.ofReal (C₁ * midpointL2DecayFactor m) * (∑' j : S, a j * b j) *
          eLpNorm h ⊤ volume := by
        simp_rw [mul_assoc]
        rw [ENNReal.tsum_mul_left]
        congr 1
        simp_rw [← mul_assoc]
        exact ENNReal.tsum_mul_right
    _ ≤ ENNReal.ofReal (C₁ * midpointL2DecayFactor m) *
          ((ENNReal.ofReal (Real.sqrt Cf) * eLpNorm f 2 volume) *
            (ENNReal.ofReal (Real.sqrt Cg) * eLpNorm g 2 volume)) *
          eLpNorm h ⊤ volume := by
        gcongr
        exact htsum_ab.trans (mul_le_mul' ha_half hb_half)
    _ = ENNReal.ofReal (C₁ * Real.sqrt (Cf * Cg) * midpointL2DecayFactor m) *
          eLpNorm f 2 volume * eLpNorm g 2 volume * eLpNorm h ⊤ volume := by
        have hfac : ENNReal.ofReal (C₁ * midpointL2DecayFactor m) *
              ENNReal.ofReal (Real.sqrt Cf) * ENNReal.ofReal (Real.sqrt Cg) =
            ENNReal.ofReal (C₁ * Real.sqrt (Cf * Cg) * midpointL2DecayFactor m) := by
          rw [mul_assoc, ← ENNReal.ofReal_mul (Real.sqrt_nonneg _), ← Real.sqrt_mul hCf_nn,
            ← ENNReal.ofReal_mul (mul_nonneg hC₁ (midpointL2DecayFactor_pos m).le)]
          congr 1; ring
        rw [← hfac]; ring

private theorem lie_midpoint_l2_decay_both
    {γ : ℝ → ℝ} {S : Set ℤ} {M : ℕ}
    (hvar : HasDyadicVariationBound γ S M)
    (hd : ∀ j ∈ S, deriv γ ((2 : ℝ) ^ (-j)) ≠ 0)
    {Cγ : ℝ} {rFam rInvFam : ℤ → ℝ → ℝ} {ϕf ϕg ϕh : ℝ → ℂ} {ϕStarFam : ℤ → ℝ → ℂ}
    (hϕf : IsWavePacketCutoff ϕf) (hϕg : IsWavePacketCutoff ϕg) (hϕh : IsWavePacketCutoff ϕh)
    (hPhase : IsUniformCurvedStationaryPhaseFamily Cγ rFam rInvFam ϕStarFam)
    (reflectH : Bool) :
    ∃ C ≥ (0 : ℝ), ∀ ⦃m : ℕ⦄, 4 ≤ m →
      (∀ ⦃f g h : ℝ → ℂ⦄, MemLp f 2 volume → MemLp g 2 volume → MemLp h ⊤ volume →
        ∑' j : S,
          ‖generalWavePacketFamilyPiece γ rFam rInvFam ϕf ϕg ϕh ϕStarFam reflectH
              j.1 m f g h‖ₑ ≤
            ENNReal.ofReal (C * midpointL2DecayFactor m) *
              eLpNorm f 2 volume * eLpNorm g 2 volume * eLpNorm h ⊤ volume) ∧
      (∀ ⦃f g h : ℝ → ℂ⦄, MemLp f 2 volume → MemLp g ⊤ volume → MemLp h 2 volume →
        ∑' j : S,
          ‖generalWavePacketFamilyPiece γ rFam rInvFam ϕf ϕg ϕh ϕStarFam reflectH
              j.1 m f g h‖ₑ ≤
            ENNReal.ofReal (C * midpointL2DecayFactor m) *
              eLpNorm f 2 volume * eLpNorm g ⊤ volume * eLpNorm h 2 volume) := by
  obtain ⟨C₁, hC₁, hbd₁⟩ :=
    lie_midpoint_l2_decay hvar hd hϕf hϕg hϕh hPhase reflectH
  have hvar' : HasDyadicVariationBound (cond reflectH (-γ) γ) S M := by
    cases reflectH
    · simpa only [Bool.cond_false] using hvar
    · simpa only [Bool.cond_true] using hvar.neg
  have hd' : ∀ j ∈ S, deriv (cond reflectH (-γ) γ) ((2 : ℝ) ^ (-j)) ≠ 0 := by
    intro j hj
    cases reflectH
    · simpa only [Bool.cond_false] using hd j hj
    · simpa only [Bool.cond_true, deriv.neg, neg_ne_zero] using hd j hj
  obtain ⟨C₂, hC₂, hbd₂⟩ :=
    lie_midpoint_l2_decay hvar' hd' hϕf hϕh hϕg hPhase reflectH
  refine ⟨max C₁ C₂, le_trans hC₁ (le_max_left C₁ C₂), fun m hm ↦ ⟨?_, ?_⟩⟩
  · intro f g h hf hg hh
    refine (hbd₁ hm hf hg hh).trans ?_
    gcongr
    · exact (midpointL2DecayFactor_pos m).le
    · exact le_max_left C₁ C₂
  · intro f g h hf hg hh
    have hsw :
        (∑' j : S,
          ‖generalWavePacketFamilyPiece γ rFam rInvFam ϕf ϕg ϕh ϕStarFam reflectH
              j.1 m f g h‖ₑ) =
        ∑' j : S,
          ‖generalWavePacketFamilyPiece (cond reflectH (-γ) γ) rFam rInvFam
              ϕf ϕh ϕg ϕStarFam reflectH j.1 m f h g‖ₑ := by
      congr 1 with j
      rw [generalWavePacketFamilyPiece_comm_gh]
    rw [hsw]
    refine (hbd₂ hm hf hh hg).trans ?_
    have hcomm :
        ENNReal.ofReal (C₂ * midpointL2DecayFactor m) *
            eLpNorm f 2 volume * eLpNorm h 2 volume * eLpNorm g ⊤ volume =
          ENNReal.ofReal (C₂ * midpointL2DecayFactor m) *
            eLpNorm f 2 volume * eLpNorm g ⊤ volume * eLpNorm h 2 volume := by
      ring
    rw [hcomm]
    gcongr
    · exact (midpointL2DecayFactor_pos m).le
    · exact le_max_right C₁ C₂

/-- **Lie's positive-scale midpoint $L^2$ exponential decay theorem** (Victor Lie, *Amer. J. Math.*
**137** (2015), no. 2, 313--364, Propositions 1 and 2, `doi:10.1353/ajm.2015.0013`): for every
origin-class non-flat curve $\gamma \in \mathcal{NF}_0$, wave-packet cutoffs $\phi_f, \phi_g,
\phi_h$, uniform curved stationary-phase family $(r_j, r_j^{-1}, \phi_j^*)_{j \in \mathbb{Z}}$ at
parameter $C_\gamma > 1$, reflection flag `reflectH`, and tail index $j_0 \in \mathbb{N}$ with
$\gamma'(2^{-j}) \ne 0$ for all $j \ge j_0$, there exists $C \ge 0$ such that for all $m \ge 4$,
the positive-scale $\ell^1$ sum of pieces
$\sum_{j = 0}^\infty |\Lambda_{j + j_0, m}^{(\sigma)}(f, g, h)|$ decays as $C \cdot 2^{-m / 16}$ at
both midpoints $(2, 2, \infty)$ and $(2, \infty, 2)$. -/
theorem lie_midpoint_l2_decay_pos
    {γ : ℝ → ℝ} (hγ0 : IsNonFlatOrigin γ)
    {Cγ : ℝ} {rFam rInvFam : ℤ → ℝ → ℝ} {ϕf ϕg ϕh : ℝ → ℂ} {ϕStarFam : ℤ → ℝ → ℂ}
    (hϕf : IsWavePacketCutoff ϕf) (hϕg : IsWavePacketCutoff ϕg) (hϕh : IsWavePacketCutoff ϕh)
    (hPhase : IsUniformCurvedStationaryPhaseFamily Cγ rFam rInvFam ϕStarFam)
    (reflectH : Bool) {j₀ : ℕ}
    (hd_pos : ∀ j : ℕ, j₀ ≤ j → deriv γ ((2 : ℝ) ^ (-(j : ℤ))) ≠ 0) :
    ∃ C ≥ (0 : ℝ), ∀ ⦃m : ℕ⦄, 4 ≤ m →
      (∀ ⦃f g h : ℝ → ℂ⦄, MemLp f 2 volume → MemLp g 2 volume → MemLp h ⊤ volume →
        ∑' j : ℕ,
          ‖generalWavePacketFamilyPiece γ rFam rInvFam ϕf ϕg ϕh ϕStarFam reflectH
              (((j + j₀ : ℕ) : ℤ)) m f g h‖ₑ ≤
            ENNReal.ofReal (C * midpointL2DecayFactor m) *
              eLpNorm f 2 volume * eLpNorm g 2 volume * eLpNorm h ⊤ volume) ∧
      (∀ ⦃f g h : ℝ → ℂ⦄, MemLp f 2 volume → MemLp g ⊤ volume → MemLp h 2 volume →
        ∑' j : ℕ,
          ‖generalWavePacketFamilyPiece γ rFam rInvFam ϕf ϕg ϕh ϕStarFam reflectH
              (((j + j₀ : ℕ) : ℤ)) m f g h‖ₑ ≤
            ENNReal.ofReal (C * midpointL2DecayFactor m) *
              eLpNorm f 2 volume * eLpNorm g ⊤ volume * eLpNorm h 2 volume) := by
  rcases hγ0 with ⟨W⟩
  let S : Set ℤ := {j : ℤ | (j₀ : ℤ) ≤ j}
  have hvar : HasDyadicVariationBound γ S W.M :=
    HasDyadicVariationBound.mono
      (fun j hj ↦ by have hj' : (j₀ : ℤ) ≤ j := hj; change (0 : ℤ) ≤ j; omega) W.variation_bound
  have hd : ∀ j ∈ S, deriv γ ((2 : ℝ) ^ (-j)) ≠ 0 := fun j hj ↦ by
    have hj' : (j₀ : ℤ) ≤ j := hj
    have hj_eq : j = (j.toNat : ℤ) := by omega
    rw [hj_eq]
    exact hd_pos j.toNat (by omega)
  let e : ℕ ≃ S :=
    { toFun := fun j ↦ ⟨((j + j₀ : ℕ) : ℤ), by change (j₀ : ℤ) ≤ ((j + j₀ : ℕ) : ℤ); omega⟩
      invFun := fun s ↦ (s.1 - j₀).toNat
      left_inv := fun j ↦ by dsimp only; omega
      right_inv := fun s ↦ Subtype.ext (by have hs : (j₀ : ℤ) ≤ s.1 := s.2; dsimp only; omega) }
  obtain ⟨C, hC, hbd⟩ := lie_midpoint_l2_decay_both hvar hd hϕf hϕg hϕh hPhase reflectH
  refine ⟨C, hC, fun m hm ↦ ⟨fun f g h hf hg hh ↦ ?_, fun f g h hf hg hh ↦ ?_⟩⟩
  · have hsum :
        (∑' j : ℕ,
          ‖generalWavePacketFamilyPiece γ rFam rInvFam ϕf ϕg ϕh ϕStarFam reflectH
              (((j + j₀ : ℕ) : ℤ)) m f g h‖ₑ) =
        ∑' s : S,
          ‖generalWavePacketFamilyPiece γ rFam rInvFam ϕf ϕg ϕh ϕStarFam reflectH
              s.1 m f g h‖ₑ :=
      e.tsum_eq fun s ↦
        ‖generalWavePacketFamilyPiece γ rFam rInvFam ϕf ϕg ϕh ϕStarFam reflectH s.1 m f g h‖ₑ
    rw [hsum]
    exact (hbd hm).1 hf hg hh
  · have hsum :
        (∑' j : ℕ,
          ‖generalWavePacketFamilyPiece γ rFam rInvFam ϕf ϕg ϕh ϕStarFam reflectH
              (((j + j₀ : ℕ) : ℤ)) m f g h‖ₑ) =
        ∑' s : S,
          ‖generalWavePacketFamilyPiece γ rFam rInvFam ϕf ϕg ϕh ϕStarFam reflectH
              s.1 m f g h‖ₑ :=
      e.tsum_eq fun s ↦
        ‖generalWavePacketFamilyPiece γ rFam rInvFam ϕf ϕg ϕh ϕStarFam reflectH s.1 m f g h‖ₑ
    rw [hsum]
    exact (hbd hm).2 hf hg hh

/-- **Lie's negative-scale midpoint $L^2$ exponential decay theorem** (Victor Lie, *Amer. J. Math.*
**137** (2015), no. 2, 313--364, Propositions 1 and 2, `doi:10.1353/ajm.2015.0013`): for every
infinity-class non-flat curve $\gamma \in \mathcal{NF}_\infty$, wave-packet cutoffs $\phi_f,
\phi_g, \phi_h$, uniform curved stationary-phase family
$(r_j, r_j^{-1}, \phi_j^*)_{j \in \mathbb{Z}}$ at parameter $C_\gamma > 1$, reflection flag
`reflectH`, and tail index $k_0 \in \mathbb{N}$ with $\gamma'(2^{k+1}) \ne 0$ for all $k \ge k_0$,
there exists $C \ge 0$ such that for all $m \ge 4$, the negative-scale $\ell^1$ sum of pieces
$\sum_{k = 0}^\infty |\Lambda_{-(k + k_0 + 1), m}^{(\sigma)}(f, g, h)|$ decays as
$C \cdot 2^{-m / 16}$ at both midpoints $(2, 2, \infty)$ and $(2, \infty, 2)$. -/
theorem lie_midpoint_l2_decay_neg
    {γ : ℝ → ℝ} (hγInf : IsNonFlatInfty γ)
    {Cγ : ℝ} {rFam rInvFam : ℤ → ℝ → ℝ} {ϕf ϕg ϕh : ℝ → ℂ} {ϕStarFam : ℤ → ℝ → ℂ}
    (hϕf : IsWavePacketCutoff ϕf) (hϕg : IsWavePacketCutoff ϕg) (hϕh : IsWavePacketCutoff ϕh)
    (hPhase : IsUniformCurvedStationaryPhaseFamily Cγ rFam rInvFam ϕStarFam)
    (reflectH : Bool) {k₀ : ℕ}
    (hd_neg : ∀ k : ℕ, k₀ ≤ k → deriv γ ((2 : ℝ) ^ (((k + 1 : ℕ) : ℤ))) ≠ 0) :
    ∃ C ≥ (0 : ℝ), ∀ ⦃m : ℕ⦄, 4 ≤ m →
      (∀ ⦃f g h : ℝ → ℂ⦄, MemLp f 2 volume → MemLp g 2 volume → MemLp h ⊤ volume →
        ∑' k : ℕ,
          ‖generalWavePacketFamilyPiece γ rFam rInvFam ϕf ϕg ϕh ϕStarFam reflectH
              (-(((k + k₀ + 1 : ℕ) : ℤ))) m f g h‖ₑ ≤
            ENNReal.ofReal (C * midpointL2DecayFactor m) *
              eLpNorm f 2 volume * eLpNorm g 2 volume * eLpNorm h ⊤ volume) ∧
      (∀ ⦃f g h : ℝ → ℂ⦄, MemLp f 2 volume → MemLp g ⊤ volume → MemLp h 2 volume →
        ∑' k : ℕ,
          ‖generalWavePacketFamilyPiece γ rFam rInvFam ϕf ϕg ϕh ϕStarFam reflectH
              (-(((k + k₀ + 1 : ℕ) : ℤ))) m f g h‖ₑ ≤
            ENNReal.ofReal (C * midpointL2DecayFactor m) *
              eLpNorm f 2 volume * eLpNorm g ⊤ volume * eLpNorm h 2 volume) := by
  rcases hγInf with ⟨W⟩
  let S : Set ℤ := {j : ℤ | j ≤ -(((k₀ + 1 : ℕ) : ℤ))}
  have hvar : HasDyadicVariationBound γ S W.M :=
    HasDyadicVariationBound.mono
      (fun j hj ↦ by have hj' : j ≤ -(((k₀ + 1 : ℕ) : ℤ)) := hj; change j ≤ (0 : ℤ); omega)
      W.variation_bound
  have hd : ∀ j ∈ S, deriv γ ((2 : ℝ) ^ (-j)) ≠ 0 := fun j hj ↦ by
    let k : ℕ := (-j - 1).toNat
    have hj_eq : -j = (((k + 1 : ℕ) : ℤ)) := by
      have hs : j ≤ -(((k₀ + 1 : ℕ) : ℤ)) := hj
      dsimp only [k]
      omega
    rw [hj_eq]
    exact hd_neg k (by have hs : j ≤ -(((k₀ + 1 : ℕ) : ℤ)) := hj; dsimp only [k]; omega)
  let e : ℕ ≃ S :=
    { toFun := fun k ↦
        ⟨-(((k + k₀ + 1 : ℕ) : ℤ)),
          by change -(((k + k₀ + 1 : ℕ) : ℤ)) ≤ -(((k₀ + 1 : ℕ) : ℤ)); omega⟩
      invFun := fun s ↦ (-s.1 - (k₀ + 1)).toNat
      left_inv := fun k ↦ by dsimp only; omega
      right_inv := fun s ↦
        Subtype.ext (by have hs : s.1 ≤ -(((k₀ + 1 : ℕ) : ℤ)) := s.2; dsimp only; omega) }
  obtain ⟨C, hC, hbd⟩ := lie_midpoint_l2_decay_both hvar hd hϕf hϕg hϕh hPhase reflectH
  refine ⟨C, hC, fun m hm ↦ ⟨fun f g h hf hg hh ↦ ?_, fun f g h hf hg hh ↦ ?_⟩⟩
  · have hsum :
        (∑' k : ℕ,
          ‖generalWavePacketFamilyPiece γ rFam rInvFam ϕf ϕg ϕh ϕStarFam reflectH
              (-(((k + k₀ + 1 : ℕ) : ℤ))) m f g h‖ₑ) =
        ∑' s : S,
          ‖generalWavePacketFamilyPiece γ rFam rInvFam ϕf ϕg ϕh ϕStarFam reflectH
              s.1 m f g h‖ₑ :=
      e.tsum_eq fun s ↦
        ‖generalWavePacketFamilyPiece γ rFam rInvFam ϕf ϕg ϕh ϕStarFam reflectH s.1 m f g h‖ₑ
    rw [hsum]
    exact (hbd hm).1 hf hg hh
  · have hsum :
        (∑' k : ℕ,
          ‖generalWavePacketFamilyPiece γ rFam rInvFam ϕf ϕg ϕh ϕStarFam reflectH
              (-(((k + k₀ + 1 : ℕ) : ℤ))) m f g h‖ₑ) =
        ∑' s : S,
          ‖generalWavePacketFamilyPiece γ rFam rInvFam ϕf ϕg ϕh ϕStarFam reflectH
              s.1 m f g h‖ₑ :=
      e.tsum_eq fun s ↦
        ‖generalWavePacketFamilyPiece γ rFam rInvFam ϕf ϕg ϕh ϕStarFam reflectH s.1 m f g h‖ₑ
    rw [hsum]
    exact (hbd hm).2 hf hg hh

section StandardAxiomBaseAndSharpness

open Filter
open scoped Topology

/-- Every curve $\gamma \in \mathcal{NF}_0$ admits a tail index $j_0 \in \mathbb{N}$ beyond
which $\gamma'(2^{-j}) \ne 0$ for all $j \ge j_0$ (proved unconditionally under standard Lean
axioms). -/
theorem exists_tail_deriv_pos_ne_zero_of_isNonFlatOrigin
    {γ : ℝ → ℝ} (hγ0 : IsNonFlatOrigin γ) :
    ∃ j₀ : ℕ, ∀ j : ℕ, j₀ ≤ j → deriv γ ((2 : ℝ) ^ (-(j : ℤ))) ≠ 0 := by
  rcases hγ0 with ⟨W⟩
  have h1 : Tendsto (fun j : ℕ ↦ 4 * (2 : ℝ) ^ (-(j : ℤ))) atTop (𝓝 0) := by
    have heq : (fun j : ℕ ↦ 4 * (2 : ℝ) ^ (-(j : ℤ))) = fun j : ℕ ↦ 4 * ((2 : ℝ)⁻¹) ^ j := by
      ext j; rw [zpow_neg, zpow_natCast, inv_pow]
    rw [heq, ← mul_zero (4 : ℝ)]
    exact (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)).const_mul 4
  obtain ⟨j₀, hj₀⟩ := eventually_atTop.mp (h1.eventually (gt_mem_nhds W.δ_pos))
  refine ⟨j₀, fun j hj ↦ ?_⟩
  have hmem := zpow_mul_mem_puncturedOriginNbhd (hj₀ j hj) one_mem_annulusI
  rw [mul_one] at hmem
  exact abs_pos.mp (W.deriv_pos _ hmem)

/-- Every curve $\gamma \in \mathcal{NF}_\infty$ admits a tail index $k_0 \in \mathbb{N}$ beyond
which $\gamma'(2^{k + 1}) \ne 0$ for all $k \ge k_0$ (proved unconditionally under standard Lean
axioms). -/
theorem exists_tail_deriv_neg_ne_zero_of_isNonFlatInfty
    {γ : ℝ → ℝ} (hγInf : IsNonFlatInfty γ) :
    ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → deriv γ ((2 : ℝ) ^ (((k + 1 : ℕ) : ℤ))) ≠ 0 := by
  rcases hγInf with ⟨W⟩
  have h1 : Tendsto (fun k : ℕ ↦ (2 : ℝ) ^ (((k + 1 : ℕ) : ℤ))) atTop atTop := by
    have hpow : Tendsto (fun k : ℕ ↦ (2 : ℝ) ^ k) atTop atTop :=
      tendsto_pow_atTop_atTop_of_one_lt one_lt_two
    have hpow' : Tendsto (fun k : ℕ ↦ (2 : ℝ) ^ (k + 1)) atTop atTop :=
      hpow.comp (tendsto_add_atTop_nat 1)
    simpa only [zpow_natCast] using hpow'
  obtain ⟨k₀, hk₀⟩ := eventually_atTop.mp (h1.eventually (eventually_gt_atTop (4 * W.δ)))
  refine ⟨k₀, fun k hk ↦ ?_⟩
  have hmem := zpow_mul_mem_puncturedInftyNbhd (j := -(((k + 1 : ℕ) : ℤ)))
    (by simpa only [neg_neg] using hk₀ k hk) one_mem_annulusI
  rw [neg_neg, mul_one] at hmem
  exact abs_pos.mp (W.deriv_pos _ hmem)

/-- Unconditional base case of `lie_midpoint_l2_decay` under standard Lean axioms on the empty
scale set $S = \emptyset$. -/
theorem lie_midpoint_l2_decay_empty
    (γ : ℝ → ℝ) (rFam rInvFam : ℤ → ℝ → ℝ) (ϕf ϕg ϕh : ℝ → ℂ) (ϕStarFam : ℤ → ℝ → ℂ)
    (reflectH : Bool) :
    ∃ C ≥ (0 : ℝ), ∀ ⦃m : ℕ⦄, 4 ≤ m →
      ∀ ⦃f g h : ℝ → ℂ⦄, MemLp f 2 volume → MemLp g 2 volume → MemLp h ⊤ volume →
        ∑' j : (∅ : Set ℤ),
          ‖generalWavePacketFamilyPiece γ rFam rInvFam ϕf ϕg ϕh ϕStarFam reflectH
              j.1 m f g h‖ₑ ≤
            ENNReal.ofReal (C * midpointL2DecayFactor m) *
              eLpNorm f 2 volume * eLpNorm g 2 volume * eLpNorm h ⊤ volume :=
  ⟨0, le_rfl, fun _ _ _ _ _ _ _ _ ↦ by simp⟩

/-- Unconditional base case of `lie_midpoint_l2_decay_neg` under standard Lean axioms when the
first wave-packet cutoff vanishes (`ϕf = 0`). -/
theorem lie_midpoint_l2_decay_neg_zero_cutoff
    (γ : ℝ → ℝ) (rFam rInvFam : ℤ → ℝ → ℝ) (ϕg ϕh : ℝ → ℂ) (ϕStarFam : ℤ → ℝ → ℂ)
    (reflectH : Bool) (k₀ : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ ⦃m : ℕ⦄, 4 ≤ m →
      (∀ ⦃f g h : ℝ → ℂ⦄, MemLp f 2 volume → MemLp g 2 volume → MemLp h ⊤ volume →
        ∑' k : ℕ,
          ‖generalWavePacketFamilyPiece γ rFam rInvFam 0 ϕg ϕh ϕStarFam reflectH
              (-(((k + k₀ + 1 : ℕ) : ℤ))) m f g h‖ₑ ≤
            ENNReal.ofReal (C * midpointL2DecayFactor m) *
              eLpNorm f 2 volume * eLpNorm g 2 volume * eLpNorm h ⊤ volume) ∧
      (∀ ⦃f g h : ℝ → ℂ⦄, MemLp f 2 volume → MemLp g ⊤ volume → MemLp h 2 volume →
        ∑' k : ℕ,
          ‖generalWavePacketFamilyPiece γ rFam rInvFam 0 ϕg ϕh ϕStarFam reflectH
              (-(((k + k₀ + 1 : ℕ) : ℤ))) m f g h‖ₑ ≤
            ENNReal.ofReal (C * midpointL2DecayFactor m) *
              eLpNorm f 2 volume * eLpNorm g ⊤ volume * eLpNorm h 2 volume) := by
  have hpiece : ∀ (j : ℤ) (m : ℕ) (f g h : ℝ → ℂ),
      generalWavePacketFamilyPiece γ rFam rInvFam 0 ϕg ϕh ϕStarFam reflectH j m f g h = 0 := by
    intro j m f g h
    rw [generalWavePacketFamilyPiece_def]
    refine Finset.sum_eq_zero fun p₀ _ ↦ ?_
    have hphi : invFourierTransformPaper (wavePacketPhiScale (0 : ℝ → ℂ) ((m : ℤ) + j)) = 0 := by
      ext x
      simp [invFourierTransformPaper_def, wavePacketPhiScale_def]
    have hconv : convOp f (invFourierTransformPaper
        (wavePacketPhiScale (0 : ℝ → ℂ) ((m : ℤ) + j))) = 0 := by
      ext x
      simp [hphi]
    simp [hconv]
  refine ⟨0, le_rfl, fun m _ ↦ ⟨fun f g h _ _ _ ↦ ?_, fun f g h _ _ _ ↦ ?_⟩⟩ <;>
    simp [hpiece]

/-- Sharpness counterexample (standard Lean axioms): the logarithmic curve $\gamma(t) = \log |t|$
satisfies $\gamma'(2^{-j}) = 2^j \ne 0$ for all $j \in \mathbb{Z}_+$, yet fails
`HasDyadicVariationBound` on $\mathbb{Z}_+$ for every multiplicity $M \in \mathbb{N}$ because
$|2^{-j} \gamma'(2^{-j})| = 1$ on every scale. -/
theorem not_hasDyadicVariationBound_log (M : ℕ) :
    ¬ HasDyadicVariationBound (fun t : ℝ ↦ Real.log |t|) nonnegInt M := by
  intro hvar
  obtain ⟨hfin, _⟩ := hvar 1 one_pos
  have hlog : (fun t : ℝ ↦ Real.log |t|) = Real.log := funext Real.log_abs
  have hsub : nonnegInt ⊆ {j : ℤ | j ∈ nonnegInt ∧
      |(2 : ℝ) ^ (-j) * deriv (fun t : ℝ ↦ Real.log |t|) ((2 : ℝ) ^ (-j))| ∈
        Set.Icc 1 (2 * 1)} := by
    intro j hj
    refine ⟨hj, ?_⟩
    rw [hlog, Real.deriv_log, mul_inv_cancel₀ (zpow_pos two_pos _).ne', abs_one]
    norm_num
  have hinf : nonnegInt.Infinite :=
    Set.infinite_of_injective_forall_mem (f := fun n : ℕ ↦ (n : ℤ))
      (fun _ _ h ↦ Int.ofNat.inj h) (fun n ↦ Int.natCast_nonneg n)
  exact hinf (hfin.subset hsub)

/-- Sharpness counterexample (standard Lean axioms): no affine linear curve $\gamma(t) = a t + b$
belongs to $\mathcal{NF}_\infty$, even when $a \ne 0$ satisfies every derivative nonvanishing
condition `hd_neg`. -/
theorem not_isNonFlatInfty_affine (a b : ℝ) : ¬ IsNonFlatInfty (fun t ↦ a * t + b) := by
  rintro ⟨W⟩
  have h1 : Tendsto (fun k : ℕ ↦ (2 : ℝ) ^ (k : ℤ)) atTop atTop := by
    simpa only [zpow_natCast] using tendsto_pow_atTop_atTop_of_one_lt one_lt_two
  obtain ⟨k, hkδ, hka⟩ := ((h1.eventually (eventually_gt_atTop (4 * W.δ))).and
    (W.tendsto_a.eventually (gt_mem_nhds W.cγ_pos))).exists
  have hd1 : deriv (fun t : ℝ ↦ a * t + b) = fun _ ↦ a := by
    ext t
    rw [deriv_add_const, deriv_const_mul _ differentiableAt_id, deriv_id'', mul_one]
  have hd2 : deriv (deriv (fun t : ℝ ↦ a * t + b)) = fun _ ↦ 0 := by
    rw [hd1]; ext t; exact deriv_const t a
  have hsec := W.second_deriv_ratio_eq k hkδ one_mem_annulusIOpen
  rw [hd2] at hsec
  simp only [mul_zero, zero_div, zero_add] at hsec
  have hQ := W.second_deriv_Q_ge 1 one_mem_annulusI
  have hQk := W.abs_deriv_deriv_QSeq_le k one_mem_annulusI
  have heq : |deriv (deriv W.Q) 1| = |deriv (deriv (W.QSeq k)) 1| := by
    rw [show deriv (deriv W.Q) 1 = -deriv (deriv (W.QSeq k)) 1 by linarith, abs_neg]
  linarith

/-- Sharpness counterexample (standard Lean axioms): the logarithmic phase family
$r_j(s) = \log |s|$ fails `IsUniformCurvedStationaryPhaseFamily` for every parameter $C_\gamma$,
inverse family `rInvFam`, and cutoff family `ϕStarFam`. -/
theorem not_isUniformCurvedStationaryPhaseFamily_log
    (Cγ : ℝ) (rInvFam : ℤ → ℝ → ℝ) (ϕStarFam : ℤ → ℝ → ℂ) :
    ¬ IsUniformCurvedStationaryPhaseFamily Cγ (fun _ s ↦ Real.log |s|) rInvFam ϕStarFam :=
  fun h ↦ not_isCurvedStationaryPhase_log Cγ (rInvFam 0) (ϕStarFam 0) (h.isCurvedStationaryPhase 0)

/-! ### Non-Degenerate Joint-Hypothesis Witnesses (Standard Lean Axioms) -/

/-- Non-degenerate joint-hypothesis witness for `lie_midpoint_l2_decay` on the full integer scale
set $S = \mathbb{Z}$ with cubic curve $\gamma(t) = t^3$, multiplicity $M = 1$,
`modelWavePacketCutoff` (`modelWavePacketCutoff 1 = 1`), and `id` stationary-phase family at
$C_\gamma = 20$. -/
example :
    ∃ (γ : ℝ → ℝ) (S : Set ℤ) (M : ℕ) (Cγ : ℝ) (rFam rInvFam : ℤ → ℝ → ℝ)
      (ϕf ϕg ϕh : ℝ → ℂ) (ϕStarFam : ℤ → ℝ → ℂ),
      HasDyadicVariationBound γ S M ∧
        (∀ j ∈ S, deriv γ ((2 : ℝ) ^ (-j)) ≠ 0) ∧
        IsWavePacketCutoff ϕf ∧ IsWavePacketCutoff ϕg ∧ IsWavePacketCutoff ϕh ∧
        IsUniformCurvedStationaryPhaseFamily Cγ rFam rInvFam ϕStarFam ∧
        S = Set.univ ∧ ϕf 1 = 1 := by
  refine ⟨fun t ↦ t ^ 3, Set.univ, 1, 20, fun _ ↦ id, fun _ ↦ id,
    modelWavePacketCutoff, modelWavePacketCutoff, modelWavePacketCutoff,
    fun _ ↦ modelWavePacketCutoff, ?_, fun j _ ↦ ?_,
    isWavePacketCutoff_modelWavePacketCutoff,
    isWavePacketCutoff_modelWavePacketCutoff,
    isWavePacketCutoff_modelWavePacketCutoff,
    isCurvedStationaryPhase_id_modelWavePacketCutoff.isUniformCurvedStationaryPhaseFamily_const,
    rfl, modelWavePacketCutoff_one⟩
  · intro α hα
    have hsub : {j : ℤ | j ∈ (Set.univ : Set ℤ) ∧
        |(2 : ℝ) ^ (-j) * deriv (fun t : ℝ ↦ t ^ 3) ((2 : ℝ) ^ (-j))| ∈
          Set.Icc α (2 * α)}.Subsingleton := by
      intro j₁ hj₁ j₂ hj₂
      have hval : ∀ j : ℤ,
          |(2 : ℝ) ^ (-j) * deriv (fun t : ℝ ↦ t ^ 3) ((2 : ℝ) ^ (-j))| =
            3 * (2 : ℝ) ^ (-(3 * j)) := fun j ↦ by
        have hd : deriv (fun t : ℝ ↦ t ^ 3) ((2 : ℝ) ^ (-j)) = 3 * ((2 : ℝ) ^ (-j)) ^ 2 := by
          simp
        rw [hd]
        have hpos : 0 < (2 : ℝ) ^ (-j) := zpow_pos two_pos _
        rw [abs_of_pos (by positivity)]
        have hpow : (2 : ℝ) ^ (-j) * (3 * ((2 : ℝ) ^ (-j)) ^ 2) =
            3 * ((2 : ℝ) ^ (-j)) ^ 3 := by ring
        rw [hpow, ← zpow_natCast ((2 : ℝ) ^ (-j)) 3, ← zpow_mul]
        congr 2
        omega
      have h1 := hj₁.2
      have h2 := hj₂.2
      rw [hval] at h1 h2
      have hle : ∀ a b : ℤ,
          3 * (2 : ℝ) ^ (-(3 * a)) ∈ Set.Icc α (2 * α) →
          3 * (2 : ℝ) ^ (-(3 * b)) ∈ Set.Icc α (2 * α) → a ≤ b := fun a b ha hb ↦ by
        by_contra hlt
        push Not at hlt
        have hdiff : (3 : ℤ) ≤ 3 * (a - b) := by omega
        have hpow_ge : (8 : ℝ) ≤ (2 : ℝ) ^ (3 * (a - b)) := by
          have h3 : (2 : ℝ) ^ (3 : ℤ) ≤ (2 : ℝ) ^ (3 * (a - b)) :=
            zpow_le_zpow_right₀ one_le_two hdiff
          norm_num at h3
          exact h3
        have hratio : (2 : ℝ) ^ (3 * (a - b)) * (3 * (2 : ℝ) ^ (-(3 * a))) =
            3 * (2 : ℝ) ^ (-(3 * b)) := by
          have hsum : (2 : ℝ) ^ (3 * (a - b)) * (2 : ℝ) ^ (-(3 * a)) =
              (2 : ℝ) ^ (-(3 * b)) := by
            rw [← zpow_add₀ (two_pos.ne')]
            congr 1
            omega
          calc (2 : ℝ) ^ (3 * (a - b)) * (3 * (2 : ℝ) ^ (-(3 * a)))
              = 3 * ((2 : ℝ) ^ (3 * (a - b)) * (2 : ℝ) ^ (-(3 * a))) := by ring
            _ = 3 * (2 : ℝ) ^ (-(3 * b)) := by rw [hsum]
        have hmul : 8 * α ≤ 3 * (2 : ℝ) ^ (-(3 * b)) := by
          rw [← hratio]
          nlinarith [ha.1, hpow_ge]
        linarith [hb.2]
      exact le_antisymm (hle j₁ j₂ h1 h2) (hle j₂ j₁ h2 h1)
    refine ⟨hsub.finite, ?_⟩
    rcases hsub.eq_empty_or_singleton with h | ⟨a, h⟩ <;> rw [h] <;> simp
  · have hd : deriv (fun t : ℝ ↦ t ^ 3) ((2 : ℝ) ^ (-j)) = 3 * ((2 : ℝ) ^ (-j)) ^ 2 := by
      simp
    rw [hd]
    positivity

/-- Non-degenerate joint-hypothesis witness for `lie_midpoint_l2_decay_pos` on the cubic curve
$\gamma(t) = t^3$ with `modelWavePacketCutoff` (`modelWavePacketCutoff 1 = 1`) and
`id` stationary-phase family at $C_\gamma = 20$ and $j_0 = 0$. -/
example :
    ∃ (γ : ℝ → ℝ) (Cγ : ℝ) (rFam rInvFam : ℤ → ℝ → ℝ)
      (ϕf ϕg ϕh : ℝ → ℂ) (ϕStarFam : ℤ → ℝ → ℂ) (j₀ : ℕ),
      IsNonFlatOrigin γ ∧
        IsWavePacketCutoff ϕf ∧ IsWavePacketCutoff ϕg ∧ IsWavePacketCutoff ϕh ∧
        IsUniformCurvedStationaryPhaseFamily Cγ rFam rInvFam ϕStarFam ∧
        (∀ j : ℕ, j₀ ≤ j → deriv γ ((2 : ℝ) ^ (-(j : ℤ))) ≠ 0) ∧
        ϕf 1 = 1 := by
  refine ⟨fun t ↦ t ^ 3, 20, fun _ ↦ id, fun _ ↦ id,
    modelWavePacketCutoff, modelWavePacketCutoff, modelWavePacketCutoff,
    fun _ ↦ modelWavePacketCutoff, 0,
    isNonFlatOrigin_cube,
    isWavePacketCutoff_modelWavePacketCutoff,
    isWavePacketCutoff_modelWavePacketCutoff,
    isWavePacketCutoff_modelWavePacketCutoff,
    isCurvedStationaryPhase_id_modelWavePacketCutoff.isUniformCurvedStationaryPhaseFamily_const,
    fun j _ ↦ ?_, modelWavePacketCutoff_one⟩
  have hd : deriv (fun t : ℝ ↦ t ^ 3) ((2 : ℝ) ^ (-(j : ℤ))) =
      3 * ((2 : ℝ) ^ (-(j : ℤ))) ^ 2 := by
    simp
  rw [hd]
  positivity

/-- Non-degenerate joint-hypothesis witness for `lie_midpoint_l2_decay_neg` on the cubic curve
$\gamma(t) = t^3$ with `modelWavePacketCutoff` (`modelWavePacketCutoff 1 = 1`) and
`id` stationary-phase family at $C_\gamma = 20$ and $k_0 = 0$. -/
example :
    ∃ (γ : ℝ → ℝ) (Cγ : ℝ) (rFam rInvFam : ℤ → ℝ → ℝ)
      (ϕf ϕg ϕh : ℝ → ℂ) (ϕStarFam : ℤ → ℝ → ℂ) (k₀ : ℕ),
      IsNonFlatInfty γ ∧
        IsWavePacketCutoff ϕf ∧ IsWavePacketCutoff ϕg ∧ IsWavePacketCutoff ϕh ∧
        IsUniformCurvedStationaryPhaseFamily Cγ rFam rInvFam ϕStarFam ∧
        (∀ k : ℕ, k₀ ≤ k → deriv γ ((2 : ℝ) ^ (((k + 1 : ℕ) : ℤ))) ≠ 0) ∧
        ϕf 1 = 1 := by
  refine ⟨fun t ↦ t ^ 3, 20, fun _ ↦ id, fun _ ↦ id,
    modelWavePacketCutoff, modelWavePacketCutoff, modelWavePacketCutoff,
    fun _ ↦ modelWavePacketCutoff, 0,
    isNonFlatInfty_cube,
    isWavePacketCutoff_modelWavePacketCutoff,
    isWavePacketCutoff_modelWavePacketCutoff,
    isWavePacketCutoff_modelWavePacketCutoff,
    isCurvedStationaryPhase_id_modelWavePacketCutoff.isUniformCurvedStationaryPhaseFamily_const,
    fun k _ ↦ ?_, modelWavePacketCutoff_one⟩
  have hd : deriv (fun t : ℝ ↦ t ^ 3) ((2 : ℝ) ^ (((k + 1 : ℕ) : ℤ))) =
      3 * ((2 : ℝ) ^ (((k + 1 : ℕ) : ℤ))) ^ 2 := by
    simp
  rw [hd]
  positivity

end StandardAxiomBaseAndSharpness

end PaperLib.MeasureTheory
