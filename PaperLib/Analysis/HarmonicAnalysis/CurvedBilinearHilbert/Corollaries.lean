module

public import PaperLib.Analysis.HarmonicAnalysis.CurvedBilinearHilbert.Curves
public import PaperLib.Analysis.HarmonicAnalysis.CurvedBilinearHilbert.WavePacket

import PaperLib.Analysis.HarmonicAnalysis.CurvedBilinearHilbert.Megatheorems

/-!
# Midpoint Summability and Tail Decay Corollaries for Curved Bilinear Hilbert Transforms

Unconditional consequences of the midpoint $L^2$ exponential decay theorems in
`PaperLib.Analysis.HarmonicAnalysis.CurvedBilinearHilbert.Megatheorems`:

1. **Scale summability and tail midpoint $L^2$ bounds**
   (`PaperLib.MeasureTheory.summable_and_enorm_posTail_le_midpoint`,
   `PaperLib.MeasureTheory.summable_and_enorm_negTail_le_midpoint`,
   `PaperLib.MeasureTheory.enorm_twoSidedTail_le_midpoint`,
   `PaperLib.MeasureTheory.enorm_trilinearFormPiece_twoSidedTail_le_midpoint`): genuine
   $\mathbb{C}$-summability across dyadic scales $j$ and $2^{-m / 16}$ exponential decay at
   $(2, 2, \infty)$ and $(2, \infty, 2)$.
2. **Geometric $m$-series summability and boundedness**
   (`PaperLib.MeasureTheory.enorm_seriesTail_posTail_le_midpoint`,
   `PaperLib.MeasureTheory.enorm_seriesTail_negTail_le_midpoint`,
   `PaperLib.MeasureTheory.enorm_seriesTail_twoSidedTail_le_midpoint`): boundedness of
   $\sum_{m \ge 4} \Lambda_{m, j_0}^+$, $\sum_{m \ge 4} \Lambda_{m, k_0}^-$, and
   $\sum_{m \ge 4} \Lambda_{m, j_0, k_0}$ at $(2, 2, \infty)$ and $(2, \infty, 2)$.

## Main results

* `PaperLib.MeasureTheory.summable_and_enorm_posTail_le_midpoint`
* `PaperLib.MeasureTheory.summable_and_enorm_negTail_le_midpoint`
* `PaperLib.MeasureTheory.enorm_twoSidedTail_le_midpoint`
* `PaperLib.MeasureTheory.enorm_trilinearFormPiece_twoSidedTail_le_midpoint`
* `PaperLib.MeasureTheory.enorm_seriesTail_posTail_le_midpoint`
* `PaperLib.MeasureTheory.enorm_seriesTail_negTail_le_midpoint`
* `PaperLib.MeasureTheory.enorm_seriesTail_twoSidedTail_le_midpoint`

## References

* V. Lie, *On the boundedness of the bilinear Hilbert transform along "non-flat" smooth curves*,
  Amer. J. Math. **137** (2015), no. 2, 313--364, `doi:10.1353/ajm.2015.0013`.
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

private lemma summable_and_enorm_tsum_le_of_tsum_enorm_le {z : ℕ → ℂ} {M : ℝ≥0∞}
    (hM : M ≠ ⊤) (hsum : ∑' n : ℕ, ‖z n‖ₑ ≤ M) :
    Summable z ∧ ‖∑' n : ℕ, z n‖ₑ ≤ M := by
  have hne : ∑' n : ℕ, (‖z n‖₊ : ℝ≥0∞) ≠ ⊤ := by
    simpa only [eNorm_eq_nnNorm] using ne_top_of_le_ne_top hM hsum
  exact ⟨Summable.of_nnNorm (ENNReal.tsum_coe_ne_top_iff_summable.mp hne),
    eNorm_tsum_le_tsum_eNorm.trans hsum⟩

private lemma summable_and_enorm_seriesTail_le_of_midpoint
    {Λm : ℕ → (ℝ → ℂ) → (ℝ → ℂ) → (ℝ → ℂ) → ℂ} {C : ℝ} (hC : 0 ≤ C) {m₀ : ℕ}
    {f g h : ℝ → ℂ} {A : ℝ≥0∞} (hA : A ≠ ⊤)
    (hbd : ∀ ⦃m : ℕ⦄, m₀ ≤ m →
      ‖Λm m f g h‖ₑ ≤ ENNReal.ofReal (C * midpointL2DecayFactor m) * A) :
    let S : ℝ := ∑' n : ℕ, C * midpointL2DecayFactor (n + m₀)
    Summable (fun n : ℕ ↦ Λm (n + m₀) f g h) ∧
      ‖trilinearFormSeriesTail Λm m₀ f g h‖ₑ ≤ ENNReal.ofReal S * A := by
  intro S
  have hsum_real : Summable (fun n : ℕ ↦ C * midpointL2DecayFactor (n + m₀)) :=
    (summable_midpointL2DecayFactor_shift m₀).mul_left C
  have hnn : ∀ n : ℕ, 0 ≤ C * midpointL2DecayFactor (n + m₀) :=
    fun n ↦ mul_nonneg hC (midpointL2DecayFactor_pos _).le
  have htsum_le : ∑' n : ℕ, ‖Λm (n + m₀) f g h‖ₑ ≤ ENNReal.ofReal S * A := by
    calc ∑' n : ℕ, ‖Λm (n + m₀) f g h‖ₑ
        ≤ ∑' n : ℕ, ENNReal.ofReal (C * midpointL2DecayFactor (n + m₀)) * A :=
          tsum_le_tsum fun n ↦ hbd (Nat.le_add_left m₀ n)
      _ = (∑' n : ℕ, ENNReal.ofReal (C * midpointL2DecayFactor (n + m₀))) * A :=
          ENNReal.tsum_mul_right
      _ = ENNReal.ofReal S * A := by
          rw [ENNReal.ofReal_tsum_of_nonneg hnn hsum_real]
  exact summable_and_enorm_tsum_le_of_tsum_enorm_le
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hA) htsum_le

/-- Genuine $\mathbb{C}$-summability across $j \in \mathbb{N}$ and $2^{-m / 16}$ midpoint bounds
for the positive-scale tail form `trilinearFormPosTail` along $\gamma \in \mathcal{NF}_0$. -/
theorem summable_and_enorm_posTail_le_midpoint
    {γ : ℝ → ℝ} (hγ0 : IsNonFlatOrigin γ)
    {Cγ : ℝ} {rFam rInvFam : ℤ → ℝ → ℝ} {ϕf ϕg ϕh : ℝ → ℂ} {ϕStarFam : ℤ → ℝ → ℂ}
    (hϕf : IsWavePacketCutoff ϕf) (hϕg : IsWavePacketCutoff ϕg) (hϕh : IsWavePacketCutoff ϕh)
    (hPhase : IsUniformCurvedStationaryPhaseFamily Cγ rFam rInvFam ϕStarFam)
    (reflectH : Bool) {j₀ : ℕ}
    (hd_pos : ∀ j : ℕ, j₀ ≤ j → deriv γ ((2 : ℝ) ^ (-(j : ℤ))) ≠ 0) :
    ∃ C ≥ (0 : ℝ), ∀ ⦃m : ℕ⦄, 4 ≤ m →
      (∀ ⦃f g h : ℝ → ℂ⦄, MemLp f 2 volume → MemLp g 2 volume → MemLp h ⊤ volume →
        Summable (fun j : ℕ ↦
          generalWavePacketFamilyPiece γ rFam rInvFam ϕf ϕg ϕh ϕStarFam reflectH
            (((j + j₀ : ℕ) : ℤ)) m f g h) ∧
        ‖trilinearFormPosTail
            (generalWavePacketFamilyPiece γ rFam rInvFam ϕf ϕg ϕh ϕStarFam reflectH)
            j₀ m f g h‖ₑ ≤
          ENNReal.ofReal (C * midpointL2DecayFactor m) *
            eLpNorm f 2 volume * eLpNorm g 2 volume * eLpNorm h ⊤ volume) ∧
      (∀ ⦃f g h : ℝ → ℂ⦄, MemLp f 2 volume → MemLp g ⊤ volume → MemLp h 2 volume →
        Summable (fun j : ℕ ↦
          generalWavePacketFamilyPiece γ rFam rInvFam ϕf ϕg ϕh ϕStarFam reflectH
            (((j + j₀ : ℕ) : ℤ)) m f g h) ∧
        ‖trilinearFormPosTail
            (generalWavePacketFamilyPiece γ rFam rInvFam ϕf ϕg ϕh ϕStarFam reflectH)
            j₀ m f g h‖ₑ ≤
          ENNReal.ofReal (C * midpointL2DecayFactor m) *
            eLpNorm f 2 volume * eLpNorm g ⊤ volume * eLpNorm h 2 volume) := by
  obtain ⟨C, hC, hbd⟩ := lie_midpoint_l2_decay_pos hγ0 hϕf hϕg hϕh hPhase reflectH hd_pos
  refine ⟨C, hC, fun m hm ↦ ⟨fun f g h hf hg hh ↦ ?_, fun f g h hf hg hh ↦ ?_⟩⟩
  · have hM : ENNReal.ofReal (C * midpointL2DecayFactor m) *
        eLpNorm f 2 volume * eLpNorm g 2 volume * eLpNorm h ⊤ volume ≠ ⊤ :=
      ENNReal.mul_ne_top (ENNReal.mul_ne_top
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hf.eLpNorm_ne_top) hg.eLpNorm_ne_top)
        hh.eLpNorm_ne_top
    exact summable_and_enorm_tsum_le_of_tsum_enorm_le hM ((hbd hm).1 hf hg hh)
  · have hM : ENNReal.ofReal (C * midpointL2DecayFactor m) *
        eLpNorm f 2 volume * eLpNorm g ⊤ volume * eLpNorm h 2 volume ≠ ⊤ :=
      ENNReal.mul_ne_top (ENNReal.mul_ne_top
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hf.eLpNorm_ne_top) hg.eLpNorm_ne_top)
        hh.eLpNorm_ne_top
    exact summable_and_enorm_tsum_le_of_tsum_enorm_le hM ((hbd hm).2 hf hg hh)

/-- Genuine $\mathbb{C}$-summability across $k \in \mathbb{N}$ and $2^{-m / 16}$ midpoint bounds
for the negative-scale tail form `trilinearFormNegTail` along $\gamma \in \mathcal{NF}_\infty$. -/
theorem summable_and_enorm_negTail_le_midpoint
    {γ : ℝ → ℝ} (hγInf : IsNonFlatInfty γ)
    {Cγ : ℝ} {rFam rInvFam : ℤ → ℝ → ℝ} {ϕf ϕg ϕh : ℝ → ℂ} {ϕStarFam : ℤ → ℝ → ℂ}
    (hϕf : IsWavePacketCutoff ϕf) (hϕg : IsWavePacketCutoff ϕg) (hϕh : IsWavePacketCutoff ϕh)
    (hPhase : IsUniformCurvedStationaryPhaseFamily Cγ rFam rInvFam ϕStarFam)
    (reflectH : Bool) {k₀ : ℕ}
    (hd_neg : ∀ k : ℕ, k₀ ≤ k → deriv γ ((2 : ℝ) ^ (((k + 1 : ℕ) : ℤ))) ≠ 0) :
    ∃ C ≥ (0 : ℝ), ∀ ⦃m : ℕ⦄, 4 ≤ m →
      (∀ ⦃f g h : ℝ → ℂ⦄, MemLp f 2 volume → MemLp g 2 volume → MemLp h ⊤ volume →
        Summable (fun k : ℕ ↦
          generalWavePacketFamilyPiece γ rFam rInvFam ϕf ϕg ϕh ϕStarFam reflectH
            (-(((k + k₀ + 1 : ℕ) : ℤ))) m f g h) ∧
        ‖trilinearFormNegTail
            (generalWavePacketFamilyPiece γ rFam rInvFam ϕf ϕg ϕh ϕStarFam reflectH)
            k₀ m f g h‖ₑ ≤
          ENNReal.ofReal (C * midpointL2DecayFactor m) *
            eLpNorm f 2 volume * eLpNorm g 2 volume * eLpNorm h ⊤ volume) ∧
      (∀ ⦃f g h : ℝ → ℂ⦄, MemLp f 2 volume → MemLp g ⊤ volume → MemLp h 2 volume →
        Summable (fun k : ℕ ↦
          generalWavePacketFamilyPiece γ rFam rInvFam ϕf ϕg ϕh ϕStarFam reflectH
            (-(((k + k₀ + 1 : ℕ) : ℤ))) m f g h) ∧
        ‖trilinearFormNegTail
            (generalWavePacketFamilyPiece γ rFam rInvFam ϕf ϕg ϕh ϕStarFam reflectH)
            k₀ m f g h‖ₑ ≤
          ENNReal.ofReal (C * midpointL2DecayFactor m) *
            eLpNorm f 2 volume * eLpNorm g ⊤ volume * eLpNorm h 2 volume) := by
  obtain ⟨C, hC, hbd⟩ := lie_midpoint_l2_decay_neg hγInf hϕf hϕg hϕh hPhase reflectH hd_neg
  refine ⟨C, hC, fun m hm ↦ ⟨fun f g h hf hg hh ↦ ?_, fun f g h hf hg hh ↦ ?_⟩⟩
  · have hM : ENNReal.ofReal (C * midpointL2DecayFactor m) *
        eLpNorm f 2 volume * eLpNorm g 2 volume * eLpNorm h ⊤ volume ≠ ⊤ :=
      ENNReal.mul_ne_top (ENNReal.mul_ne_top
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hf.eLpNorm_ne_top) hg.eLpNorm_ne_top)
        hh.eLpNorm_ne_top
    exact summable_and_enorm_tsum_le_of_tsum_enorm_le hM ((hbd hm).1 hf hg hh)
  · have hM : ENNReal.ofReal (C * midpointL2DecayFactor m) *
        eLpNorm f 2 volume * eLpNorm g ⊤ volume * eLpNorm h 2 volume ≠ ⊤ :=
      ENNReal.mul_ne_top (ENNReal.mul_ne_top
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hf.eLpNorm_ne_top) hg.eLpNorm_ne_top)
        hh.eLpNorm_ne_top
    exact summable_and_enorm_tsum_le_of_tsum_enorm_le hM ((hbd hm).2 hf hg hh)

/-- Combined two-sided tail midpoint $L^2$ exponential decay ($2^{-m / 16}$ for $m \ge 4$) for
`trilinearFormTwoSidedTail` with independent positive-scale ($\gamma_+ \in \mathcal{NF}_0$) and
negative-scale ($\gamma_- \in \mathcal{NF}_\infty$) wave-packet families. -/
theorem enorm_twoSidedTail_le_midpoint
    {γPos γNeg : ℝ → ℝ} (hγ0 : IsNonFlatOrigin γPos) (hγInf : IsNonFlatInfty γNeg)
    {CγPos CγNeg : ℝ} {rPos rInvPos rNeg rInvNeg : ℤ → ℝ → ℝ}
    {ϕfPos ϕgPos ϕhPos ϕfNeg ϕgNeg ϕhNeg : ℝ → ℂ}
    {ϕStarPos ϕStarNeg : ℤ → ℝ → ℂ}
    (hϕfP : IsWavePacketCutoff ϕfPos) (hϕgP : IsWavePacketCutoff ϕgPos)
    (hϕhP : IsWavePacketCutoff ϕhPos)
    (hPhaseP : IsUniformCurvedStationaryPhaseFamily CγPos rPos rInvPos ϕStarPos)
    (reflectHP : Bool)
    (hϕfN : IsWavePacketCutoff ϕfNeg) (hϕgN : IsWavePacketCutoff ϕgNeg)
    (hϕhN : IsWavePacketCutoff ϕhNeg)
    (hPhaseN : IsUniformCurvedStationaryPhaseFamily CγNeg rNeg rInvNeg ϕStarNeg)
    (reflectHN : Bool)
    {j₀ k₀ : ℕ}
    (hd_pos : ∀ j : ℕ, j₀ ≤ j → deriv γPos ((2 : ℝ) ^ (-(j : ℤ))) ≠ 0)
    (hd_neg : ∀ k : ℕ, k₀ ≤ k → deriv γNeg ((2 : ℝ) ^ (((k + 1 : ℕ) : ℤ))) ≠ 0) :
    ∃ C ≥ (0 : ℝ), ∀ ⦃m : ℕ⦄, 4 ≤ m →
      (∀ ⦃f g h : ℝ → ℂ⦄, MemLp f 2 volume → MemLp g 2 volume → MemLp h ⊤ volume →
        ‖trilinearFormTwoSidedTail
            (generalWavePacketFamilyPiece γPos rPos rInvPos ϕfPos ϕgPos ϕhPos ϕStarPos reflectHP)
            (generalWavePacketFamilyPiece γNeg rNeg rInvNeg ϕfNeg ϕgNeg ϕhNeg ϕStarNeg reflectHN)
            j₀ k₀ m f g h‖ₑ ≤
          ENNReal.ofReal (C * midpointL2DecayFactor m) *
            eLpNorm f 2 volume * eLpNorm g 2 volume * eLpNorm h ⊤ volume) ∧
      (∀ ⦃f g h : ℝ → ℂ⦄, MemLp f 2 volume → MemLp g ⊤ volume → MemLp h 2 volume →
        ‖trilinearFormTwoSidedTail
            (generalWavePacketFamilyPiece γPos rPos rInvPos ϕfPos ϕgPos ϕhPos ϕStarPos reflectHP)
            (generalWavePacketFamilyPiece γNeg rNeg rInvNeg ϕfNeg ϕgNeg ϕhNeg ϕStarNeg reflectHN)
            j₀ k₀ m f g h‖ₑ ≤
          ENNReal.ofReal (C * midpointL2DecayFactor m) *
            eLpNorm f 2 volume * eLpNorm g ⊤ volume * eLpNorm h 2 volume) := by
  obtain ⟨CP, hCP, hbdP⟩ :=
    summable_and_enorm_posTail_le_midpoint hγ0 hϕfP hϕgP hϕhP hPhaseP reflectHP hd_pos
  obtain ⟨CN, hCN, hbdN⟩ :=
    summable_and_enorm_negTail_le_midpoint hγInf hϕfN hϕgN hϕhN hPhaseN reflectHN hd_neg
  refine ⟨CP + CN, add_nonneg hCP hCN, fun m hm ↦ ⟨fun f g h hf hg hh ↦ ?_,
    fun f g h hf hg hh ↦ ?_⟩⟩
  · have hfac : 0 ≤ midpointL2DecayFactor m := (midpointL2DecayFactor_pos m).le
    calc ‖trilinearFormTwoSidedTail _ _ j₀ k₀ m f g h‖ₑ
        ≤ ‖trilinearFormPosTail _ j₀ m f g h‖ₑ + ‖trilinearFormNegTail _ k₀ m f g h‖ₑ :=
          enorm_trilinearFormTwoSidedTail_le _ _ j₀ k₀ m f g h
      _ ≤ ENNReal.ofReal (CP * midpointL2DecayFactor m) *
            eLpNorm f 2 volume * eLpNorm g 2 volume * eLpNorm h ⊤ volume +
          ENNReal.ofReal (CN * midpointL2DecayFactor m) *
            eLpNorm f 2 volume * eLpNorm g 2 volume * eLpNorm h ⊤ volume :=
          add_le_add (((hbdP hm).1 hf hg hh).2) (((hbdN hm).1 hf hg hh).2)
      _ = ENNReal.ofReal ((CP + CN) * midpointL2DecayFactor m) *
            eLpNorm f 2 volume * eLpNorm g 2 volume * eLpNorm h ⊤ volume := by
          rw [add_mul, ENNReal.ofReal_add (mul_nonneg hCP hfac) (mul_nonneg hCN hfac)]
          ring
  · have hfac : 0 ≤ midpointL2DecayFactor m := (midpointL2DecayFactor_pos m).le
    calc ‖trilinearFormTwoSidedTail _ _ j₀ k₀ m f g h‖ₑ
        ≤ ‖trilinearFormPosTail _ j₀ m f g h‖ₑ + ‖trilinearFormNegTail _ k₀ m f g h‖ₑ :=
          enorm_trilinearFormTwoSidedTail_le _ _ j₀ k₀ m f g h
      _ ≤ ENNReal.ofReal (CP * midpointL2DecayFactor m) *
            eLpNorm f 2 volume * eLpNorm g ⊤ volume * eLpNorm h 2 volume +
          ENNReal.ofReal (CN * midpointL2DecayFactor m) *
            eLpNorm f 2 volume * eLpNorm g ⊤ volume * eLpNorm h 2 volume :=
          add_le_add (((hbdP hm).2 hf hg hh).2) (((hbdN hm).2 hf hg hh).2)
      _ = ENNReal.ofReal ((CP + CN) * midpointL2DecayFactor m) *
            eLpNorm f 2 volume * eLpNorm g ⊤ volume * eLpNorm h 2 volume := by
          rw [add_mul, ENNReal.ofReal_add (mul_nonneg hCP hfac) (mul_nonneg hCN hfac)]
          ring

/-- Constant-phase specialization of `enorm_twoSidedTail_le_midpoint` for symmetric wave-packet
pieces `trilinearFormPiece` along a curve $\gamma \in \mathcal{NF}$. -/
theorem enorm_trilinearFormPiece_twoSidedTail_le_midpoint
    {γ : ℝ → ℝ} (hγ : IsNonFlatCurve γ)
    {Cγ₀ CγInf : ℝ} {r₀ rInv₀ rInf rInvInf : ℝ → ℝ} {ϕ₀ ϕStar₀ ϕInf ϕStarInf : ℝ → ℂ}
    (hϕ₀ : IsWavePacketCutoff ϕ₀) (hPhase₀ : IsCurvedStationaryPhase Cγ₀ r₀ rInv₀ ϕStar₀)
    (hϕInf : IsWavePacketCutoff ϕInf)
    (hPhaseInf : IsCurvedStationaryPhase CγInf rInf rInvInf ϕStarInf)
    {j₀ k₀ : ℕ}
    (hd_pos : ∀ j : ℕ, j₀ ≤ j → deriv γ ((2 : ℝ) ^ (-(j : ℤ))) ≠ 0)
    (hd_neg : ∀ k : ℕ, k₀ ≤ k → deriv γ ((2 : ℝ) ^ (((k + 1 : ℕ) : ℤ))) ≠ 0) :
    ∃ C ≥ (0 : ℝ), ∀ ⦃m : ℕ⦄, 4 ≤ m →
      (∀ ⦃f g h : ℝ → ℂ⦄, MemLp f 2 volume → MemLp g 2 volume → MemLp h ⊤ volume →
        ‖trilinearFormTwoSidedTail
            (trilinearFormPiece γ r₀ rInv₀ ϕ₀ ϕStar₀)
            (trilinearFormPiece γ rInf rInvInf ϕInf ϕStarInf) j₀ k₀ m f g h‖ₑ ≤
          ENNReal.ofReal (C * midpointL2DecayFactor m) *
            eLpNorm f 2 volume * eLpNorm g 2 volume * eLpNorm h ⊤ volume) ∧
      (∀ ⦃f g h : ℝ → ℂ⦄, MemLp f 2 volume → MemLp g ⊤ volume → MemLp h 2 volume →
        ‖trilinearFormTwoSidedTail
            (trilinearFormPiece γ r₀ rInv₀ ϕ₀ ϕStar₀)
            (trilinearFormPiece γ rInf rInvInf ϕInf ϕStarInf) j₀ k₀ m f g h‖ₑ ≤
          ENNReal.ofReal (C * midpointL2DecayFactor m) *
            eLpNorm f 2 volume * eLpNorm g ⊤ volume * eLpNorm h 2 volume) := by
  simpa only [generalWavePacketFamilyPiece_const_false] using
    enorm_twoSidedTail_le_midpoint hγ.2.1 hγ.2.2 hϕ₀ hϕ₀ hϕ₀
      hPhase₀.isUniformCurvedStationaryPhaseFamily_const false
      hϕInf hϕInf hϕInf hPhaseInf.isUniformCurvedStationaryPhaseFamily_const false hd_pos hd_neg

private lemma exists_seriesTail_midpoint_bound_of_scale_bound
    (ΛM : ℕ → (ℝ → ℂ) → (ℝ → ℂ) → (ℝ → ℂ) → ℂ)
    {C₀ : ℝ} (hC₀ : 0 ≤ C₀)
    (hbd : ∀ ⦃m : ℕ⦄, 4 ≤ m →
      (∀ ⦃f g h : ℝ → ℂ⦄, MemLp f 2 volume → MemLp g 2 volume → MemLp h ⊤ volume →
        ‖ΛM m f g h‖ₑ ≤
          ENNReal.ofReal (C₀ * midpointL2DecayFactor m) *
            eLpNorm f 2 volume * eLpNorm g 2 volume * eLpNorm h ⊤ volume) ∧
      (∀ ⦃f g h : ℝ → ℂ⦄, MemLp f 2 volume → MemLp g ⊤ volume → MemLp h 2 volume →
        ‖ΛM m f g h‖ₑ ≤
          ENNReal.ofReal (C₀ * midpointL2DecayFactor m) *
            eLpNorm f 2 volume * eLpNorm g ⊤ volume * eLpNorm h 2 volume)) :
    ∃ C : ℝ≥0,
      (∀ ⦃f g h : ℝ → ℂ⦄, MemLp f 2 volume → MemLp g 2 volume → MemLp h ⊤ volume →
        Summable (fun n : ℕ ↦ ΛM (n + 4) f g h) ∧
        ‖trilinearFormSeriesTail ΛM 4 f g h‖ₑ ≤
          (C : ℝ≥0∞) * eLpNorm f 2 volume * eLpNorm g 2 volume * eLpNorm h ⊤ volume) ∧
      (∀ ⦃f g h : ℝ → ℂ⦄, MemLp f 2 volume → MemLp g ⊤ volume → MemLp h 2 volume →
        Summable (fun n : ℕ ↦ ΛM (n + 4) f g h) ∧
        ‖trilinearFormSeriesTail ΛM 4 f g h‖ₑ ≤
          (C : ℝ≥0∞) * eLpNorm f 2 volume * eLpNorm g ⊤ volume * eLpNorm h 2 volume) := by
  let S : ℝ := ∑' n : ℕ, C₀ * midpointL2DecayFactor (n + 4)
  have hS_nn : 0 ≤ S := tsum_nonneg fun n ↦ mul_nonneg hC₀ (midpointL2DecayFactor_pos _).le
  let C : ℝ≥0 := ⟨S, hS_nn⟩
  have hC_eq : ENNReal.ofReal S = (C : ℝ≥0∞) := ENNReal.ofReal_eq_coe_nnreal hS_nn
  refine ⟨C, fun f g h hf hg hh ↦ ?_, fun f g h hf hg hh ↦ ?_⟩
  · have hA : eLpNorm f 2 volume * eLpNorm g 2 volume * eLpNorm h ⊤ volume ≠ ⊤ :=
      ENNReal.mul_ne_top (ENNReal.mul_ne_top hf.eLpNorm_ne_top hg.eLpNorm_ne_top) hh.eLpNorm_ne_top
    obtain ⟨hsum, hle⟩ := summable_and_enorm_seriesTail_le_of_midpoint hC₀ (m₀ := 4) hA
      fun m hm ↦ by simpa only [mul_assoc] using (hbd hm).1 hf hg hh
    refine ⟨hsum, ?_⟩
    rw [hC_eq, ← mul_assoc, ← mul_assoc] at hle
    exact hle
  · have hA : eLpNorm f 2 volume * eLpNorm g ⊤ volume * eLpNorm h 2 volume ≠ ⊤ :=
      ENNReal.mul_ne_top (ENNReal.mul_ne_top hf.eLpNorm_ne_top hg.eLpNorm_ne_top) hh.eLpNorm_ne_top
    obtain ⟨hsum, hle⟩ := summable_and_enorm_seriesTail_le_of_midpoint hC₀ (m₀ := 4) hA
      fun m hm ↦ by simpa only [mul_assoc] using (hbd hm).2 hf hg hh
    refine ⟨hsum, ?_⟩
    rw [hC_eq, ← mul_assoc, ← mul_assoc] at hle
    exact hle

/-- Geometric $m$-series summability and $L^2 \times L^2 \times L^\infty$ /
$L^2 \times L^\infty \times L^2$ boundedness for positive-scale tail series
$\sum_{m \ge 4} \Lambda_{m, j_0}^+$. -/
theorem enorm_seriesTail_posTail_le_midpoint
    {γ : ℝ → ℝ} (hγ0 : IsNonFlatOrigin γ)
    {Cγ : ℝ} {rFam rInvFam : ℤ → ℝ → ℝ} {ϕf ϕg ϕh : ℝ → ℂ} {ϕStarFam : ℤ → ℝ → ℂ}
    (hϕf : IsWavePacketCutoff ϕf) (hϕg : IsWavePacketCutoff ϕg) (hϕh : IsWavePacketCutoff ϕh)
    (hPhase : IsUniformCurvedStationaryPhaseFamily Cγ rFam rInvFam ϕStarFam)
    (reflectH : Bool) {j₀ : ℕ}
    (hd_pos : ∀ j : ℕ, j₀ ≤ j → deriv γ ((2 : ℝ) ^ (-(j : ℤ))) ≠ 0) :
    ∃ C : ℝ≥0,
      (∀ ⦃f g h : ℝ → ℂ⦄, MemLp f 2 volume → MemLp g 2 volume → MemLp h ⊤ volume →
        Summable (fun n : ℕ ↦
          trilinearFormPosTail
            (generalWavePacketFamilyPiece γ rFam rInvFam ϕf ϕg ϕh ϕStarFam reflectH)
            j₀ (n + 4) f g h) ∧
        ‖trilinearFormSeriesTail
            (trilinearFormPosTail
              (generalWavePacketFamilyPiece γ rFam rInvFam ϕf ϕg ϕh ϕStarFam reflectH) j₀)
            4 f g h‖ₑ ≤
          (C : ℝ≥0∞) * eLpNorm f 2 volume * eLpNorm g 2 volume * eLpNorm h ⊤ volume) ∧
      (∀ ⦃f g h : ℝ → ℂ⦄, MemLp f 2 volume → MemLp g ⊤ volume → MemLp h 2 volume →
        Summable (fun n : ℕ ↦
          trilinearFormPosTail
            (generalWavePacketFamilyPiece γ rFam rInvFam ϕf ϕg ϕh ϕStarFam reflectH)
            j₀ (n + 4) f g h) ∧
        ‖trilinearFormSeriesTail
            (trilinearFormPosTail
              (generalWavePacketFamilyPiece γ rFam rInvFam ϕf ϕg ϕh ϕStarFam reflectH) j₀)
            4 f g h‖ₑ ≤
          (C : ℝ≥0∞) * eLpNorm f 2 volume * eLpNorm g ⊤ volume * eLpNorm h 2 volume) := by
  obtain ⟨C₀, hC₀, hbd⟩ :=
    summable_and_enorm_posTail_le_midpoint hγ0 hϕf hϕg hϕh hPhase reflectH hd_pos
  exact exists_seriesTail_midpoint_bound_of_scale_bound _ hC₀ fun m hm ↦
    ⟨fun f g h hf hg hh ↦ ((hbd hm).1 hf hg hh).2, fun f g h hf hg hh ↦ ((hbd hm).2 hf hg hh).2⟩

/-- Geometric $m$-series summability and $L^2 \times L^2 \times L^\infty$ /
$L^2 \times L^\infty \times L^2$ boundedness for negative-scale tail series
$\sum_{m \ge 4} \Lambda_{m, k_0}^-$. -/
theorem enorm_seriesTail_negTail_le_midpoint
    {γ : ℝ → ℝ} (hγInf : IsNonFlatInfty γ)
    {Cγ : ℝ} {rFam rInvFam : ℤ → ℝ → ℝ} {ϕf ϕg ϕh : ℝ → ℂ} {ϕStarFam : ℤ → ℝ → ℂ}
    (hϕf : IsWavePacketCutoff ϕf) (hϕg : IsWavePacketCutoff ϕg) (hϕh : IsWavePacketCutoff ϕh)
    (hPhase : IsUniformCurvedStationaryPhaseFamily Cγ rFam rInvFam ϕStarFam)
    (reflectH : Bool) {k₀ : ℕ}
    (hd_neg : ∀ k : ℕ, k₀ ≤ k → deriv γ ((2 : ℝ) ^ (((k + 1 : ℕ) : ℤ))) ≠ 0) :
    ∃ C : ℝ≥0,
      (∀ ⦃f g h : ℝ → ℂ⦄, MemLp f 2 volume → MemLp g 2 volume → MemLp h ⊤ volume →
        Summable (fun n : ℕ ↦
          trilinearFormNegTail
            (generalWavePacketFamilyPiece γ rFam rInvFam ϕf ϕg ϕh ϕStarFam reflectH)
            k₀ (n + 4) f g h) ∧
        ‖trilinearFormSeriesTail
            (trilinearFormNegTail
              (generalWavePacketFamilyPiece γ rFam rInvFam ϕf ϕg ϕh ϕStarFam reflectH) k₀)
            4 f g h‖ₑ ≤
          (C : ℝ≥0∞) * eLpNorm f 2 volume * eLpNorm g 2 volume * eLpNorm h ⊤ volume) ∧
      (∀ ⦃f g h : ℝ → ℂ⦄, MemLp f 2 volume → MemLp g ⊤ volume → MemLp h 2 volume →
        Summable (fun n : ℕ ↦
          trilinearFormNegTail
            (generalWavePacketFamilyPiece γ rFam rInvFam ϕf ϕg ϕh ϕStarFam reflectH)
            k₀ (n + 4) f g h) ∧
        ‖trilinearFormSeriesTail
            (trilinearFormNegTail
              (generalWavePacketFamilyPiece γ rFam rInvFam ϕf ϕg ϕh ϕStarFam reflectH) k₀)
            4 f g h‖ₑ ≤
          (C : ℝ≥0∞) * eLpNorm f 2 volume * eLpNorm g ⊤ volume * eLpNorm h 2 volume) := by
  obtain ⟨C₀, hC₀, hbd⟩ :=
    summable_and_enorm_negTail_le_midpoint hγInf hϕf hϕg hϕh hPhase reflectH hd_neg
  exact exists_seriesTail_midpoint_bound_of_scale_bound _ hC₀ fun m hm ↦
    ⟨fun f g h hf hg hh ↦ ((hbd hm).1 hf hg hh).2, fun f g h hf hg hh ↦ ((hbd hm).2 hf hg hh).2⟩

/-- Geometric $m$-series summability and $L^2 \times L^2 \times L^\infty$ /
$L^2 \times L^\infty \times L^2$ boundedness for two-sided tail series
$\sum_{m \ge 4} \Lambda_{m, j_0, k_0}$. -/
theorem enorm_seriesTail_twoSidedTail_le_midpoint
    {γPos γNeg : ℝ → ℝ} (hγ0 : IsNonFlatOrigin γPos) (hγInf : IsNonFlatInfty γNeg)
    {CγPos CγNeg : ℝ} {rPos rInvPos rNeg rInvNeg : ℤ → ℝ → ℝ}
    {ϕfPos ϕgPos ϕhPos ϕfNeg ϕgNeg ϕhNeg : ℝ → ℂ}
    {ϕStarPos ϕStarNeg : ℤ → ℝ → ℂ}
    (hϕfP : IsWavePacketCutoff ϕfPos) (hϕgP : IsWavePacketCutoff ϕgPos)
    (hϕhP : IsWavePacketCutoff ϕhPos)
    (hPhaseP : IsUniformCurvedStationaryPhaseFamily CγPos rPos rInvPos ϕStarPos)
    (reflectHP : Bool)
    (hϕfN : IsWavePacketCutoff ϕfNeg) (hϕgN : IsWavePacketCutoff ϕgNeg)
    (hϕhN : IsWavePacketCutoff ϕhNeg)
    (hPhaseN : IsUniformCurvedStationaryPhaseFamily CγNeg rNeg rInvNeg ϕStarNeg)
    (reflectHN : Bool)
    {j₀ k₀ : ℕ}
    (hd_pos : ∀ j : ℕ, j₀ ≤ j → deriv γPos ((2 : ℝ) ^ (-(j : ℤ))) ≠ 0)
    (hd_neg : ∀ k : ℕ, k₀ ≤ k → deriv γNeg ((2 : ℝ) ^ (((k + 1 : ℕ) : ℤ))) ≠ 0) :
    ∃ C : ℝ≥0,
      (∀ ⦃f g h : ℝ → ℂ⦄, MemLp f 2 volume → MemLp g 2 volume → MemLp h ⊤ volume →
        Summable (fun n : ℕ ↦
          trilinearFormTwoSidedTail
            (generalWavePacketFamilyPiece γPos rPos rInvPos ϕfPos ϕgPos ϕhPos ϕStarPos reflectHP)
            (generalWavePacketFamilyPiece γNeg rNeg rInvNeg ϕfNeg ϕgNeg ϕhNeg ϕStarNeg reflectHN)
            j₀ k₀ (n + 4) f g h) ∧
        ‖trilinearFormSeriesTail
            (trilinearFormTwoSidedTail
              (generalWavePacketFamilyPiece γPos rPos rInvPos ϕfPos ϕgPos ϕhPos ϕStarPos reflectHP)
              (generalWavePacketFamilyPiece γNeg rNeg rInvNeg ϕfNeg ϕgNeg ϕhNeg ϕStarNeg reflectHN)
              j₀ k₀)
            4 f g h‖ₑ ≤
          (C : ℝ≥0∞) * eLpNorm f 2 volume * eLpNorm g 2 volume * eLpNorm h ⊤ volume) ∧
      (∀ ⦃f g h : ℝ → ℂ⦄, MemLp f 2 volume → MemLp g ⊤ volume → MemLp h 2 volume →
        Summable (fun n : ℕ ↦
          trilinearFormTwoSidedTail
            (generalWavePacketFamilyPiece γPos rPos rInvPos ϕfPos ϕgPos ϕhPos ϕStarPos reflectHP)
            (generalWavePacketFamilyPiece γNeg rNeg rInvNeg ϕfNeg ϕgNeg ϕhNeg ϕStarNeg reflectHN)
            j₀ k₀ (n + 4) f g h) ∧
        ‖trilinearFormSeriesTail
            (trilinearFormTwoSidedTail
              (generalWavePacketFamilyPiece γPos rPos rInvPos ϕfPos ϕgPos ϕhPos ϕStarPos reflectHP)
              (generalWavePacketFamilyPiece γNeg rNeg rInvNeg ϕfNeg ϕgNeg ϕhNeg ϕStarNeg reflectHN)
              j₀ k₀)
            4 f g h‖ₑ ≤
          (C : ℝ≥0∞) * eLpNorm f 2 volume * eLpNorm g ⊤ volume * eLpNorm h 2 volume) := by
  obtain ⟨C₀, hC₀, hbd⟩ :=
    enorm_twoSidedTail_le_midpoint hγ0 hγInf hϕfP hϕgP hϕhP hPhaseP reflectHP
      hϕfN hϕgN hϕhN hPhaseN reflectHN hd_pos hd_neg
  exact exists_seriesTail_midpoint_bound_of_scale_bound _ hC₀ hbd

end PaperLib.MeasureTheory
