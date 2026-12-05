module

public import PaperLib.Analysis.BesovHarmonic.TriebelSobolev
public import PaperLib.Analysis.FunctionalSpaces.HomogeneousBesov.LpEmbedding

import PaperLib.Analysis.FunctionalSpaces.HomogeneousBesov.Hilbert
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import TauCeti.Analysis.Distribution.TemperedDistribution.Convolution
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.Analysis.Fourier.LittlewoodPaley
import TauCeti.Analysis.MeanInequalities
import TauCeti.Analysis.Normed.Lp.Basic
import TauCeti.Analysis.Sobolev.BesselPotential.Schwartz

/-!
# Homogeneous Riesz-Potential Sobolev Spaces `\dot{H}^{s, p}` and Square-Function Equivalence

For a finite-dimensional real inner product space `E` and complex Banach or Hilbert space `F`, we
develop under standard Lean axioms:

1. **Homogeneous Riesz-potential Sobolev spaces `\dot{H}^{s, p}_φ(E; F)`:**
   we define the dyadic Riesz symbols `TemperedDistribution.homRieszBlockSymbol`, the dyadic Riesz
   blocks `TemperedDistribution.homRieszBlock`, membership `TemperedDistribution.MemHomSobolevLp`
   (together with its partial-sum convergence characterization `memHomSobolevLp_iff_tendsto`),
   the seminorm `TemperedDistribution.homSobolevLpSeminorm`, and the complex normed space
   `TemperedDistribution.HomSobolevLpSpace F φ s p` equipped with the linear isometry
   `HomSobolevLpSpace.toLpₗᵢ`, the zero-order isometric identification
   `HomSobolevLpSpace.zeroOrderEquivLp` (with transparent compatibility alias `equivLpZero`), and
   the homogeneous Littlewood–Paley blocks `HomSobolevLpSpace.block`.
   (Note that for `s ≥ dim E / p`, realized distributions `\dot{H}^{s, p} ∩ 𝓢'_h` form a dense
   proper normed subspace of the quotient modulo polynomials.)
2. **Homogeneous Littlewood–Paley square-function characterization and zero-order comparison:**
   for `[Nontrivial E]`, `1 < p < ∞`, `s : ℝ`, and complex Hilbert `F`, combining the disjoint
   dyadic Mihlin–Hörmander residue-class multiplier machinery from
   `PaperLib.Analysis.BesovHarmonic.TriebelSobolev` with homogeneous Littlewood–Paley theory
   yields the two-sided square-function equivalences
   `TemperedDistribution.exists_homSobolevLp_squareFunction_equiv` and
   `TemperedDistribution.exists_memHomSobolevLp_squareFunction_equiv`, together with the canonical
   zero-order comparison isomorphism `HomSobolevLpSpace.equivTriebelLizorkinZero` between
   `\dot{H}^{0, p}_φ(E; F)` and `F^0_{p, 2}(E; F)` intertwining `zeroOrderEquivLp` with
   `HarmonicAnalysis.TriebelLizorkinSpace.equivLpZero`.
3. **Simultaneous non-vacuity witness:**
   `HarmonicAnalysis.TriebelLizorkinSpace.exists_nonzero_triebel_bessel_homSobolev` exhibits a
   single nonzero frequency-localized Schwartz function representing elements of `F^s_{p, 2}`,
   `H^{s, p}`, and `\dot{H}^{s, p}_φ` all with strictly positive norms.

## Main declarations

* `TemperedDistribution.homRieszBlockSymbol`, `TemperedDistribution.homRieszBlock`,
  `TemperedDistribution.MemHomSobolevLp`, `TemperedDistribution.memHomSobolevLp_iff_tendsto`,
  `TemperedDistribution.homSobolevLpSeminorm`, `TemperedDistribution.HomSobolevLpSpace`.
* `TemperedDistribution.HomSobolevLpSpace.toLpₗᵢ`,
  `TemperedDistribution.HomSobolevLpSpace.zeroOrderEquivLp`,
  `TemperedDistribution.HomSobolevLpSpace.equivTriebelLizorkinZero`,
  `TemperedDistribution.HomSobolevLpSpace.block`.
* `TemperedDistribution.exists_homSobolevLp_squareFunction_equiv`,
  `TemperedDistribution.exists_memHomSobolevLp_squareFunction_equiv`.
* `HarmonicAnalysis.TriebelLizorkinSpace.exists_nonzero_triebel_bessel_homSobolev`.
-/

public section

noncomputable section

open ContinuousLinearMap Filter FourierTransform HarmonicAnalysis MeasureTheory Metric Module Set
  TemperedDistribution Topology
open scoped BesselPotentialSpace ComplexInnerProductSpace ENNReal InnerProductSpace
  NNReal Real SchwartzMap

/-! ### 1. Private Helpers for Homogeneous Riesz Symbols and `L^p` Square Functions -/

namespace TemperedDistribution

section PrivateHelpers

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private theorem add_le_of_lt_of_emod_eq {M : ℕ} {j₁ j₂ : ℤ} (hlt : j₁ < j₂)
    (hmod : j₁ % (M : ℤ) = j₂ % (M : ℤ)) : j₁ + (M : ℤ) ≤ j₂ := by
  obtain ⟨q, hq⟩ := Int.dvd_iff_emod_eq_zero.2
    (Int.emod_eq_emod_iff_emod_sub_eq_zero.1 hmod.symm)
  have : 1 ≤ q := by nlinarith
  nlinarith

private def intModFin {M : ℕ} (hM : 0 < M) (j : ℤ) : Fin M :=
  ⟨(j % (M : ℤ)).toNat, by
    have := Int.emod_nonneg j (by positivity : (M : ℤ) ≠ 0)
    have := Int.emod_lt_of_pos j (by positivity : (0 : ℤ) < M)
    omega⟩

private theorem coe_intModFin {M : ℕ} (hM : 0 < M) (j : ℤ) :
    ((intModFin hM j : ℕ) : ℤ) = j % (M : ℤ) :=
  Int.toNat_of_nonneg (Int.emod_nonneg j (by positivity))

omit [InnerProductSpace ℝ E] in
private theorem dyadic_disjoint_lt (φ : ContDiffBump (0 : E)) {L n₀ : ℕ}
    (hn₀ : φ.rOut < (2 : ℝ) ^ n₀ * φ.rIn) {j₁ j₂ : ℤ}
    (hgap : j₁ + ((2 * L + n₀ + 3 : ℕ) : ℤ) ≤ j₂) :
    ((2 : ℝ) ^ L * φ.rOut) * (2 : ℝ) ^ j₁ < ((2 : ℝ) ^ (-(L : ℤ) - 1) * φ.rIn) * (2 : ℝ) ^ j₂ := by
  calc ((2 : ℝ) ^ L * φ.rOut) * (2 : ℝ) ^ j₁
      = (2 : ℝ) ^ (j₁ + (L : ℤ)) * φ.rOut := by rw [zpow_add₀ two_ne_zero, zpow_natCast]; ring
    _ < (2 : ℝ) ^ (j₁ + (L : ℤ)) * ((2 : ℝ) ^ n₀ * φ.rIn) :=
        mul_lt_mul_of_pos_left hn₀ (zpow_pos two_pos _)
    _ = (2 : ℝ) ^ (j₁ + (L : ℤ) + (n₀ : ℤ)) * φ.rIn := by
        rw [zpow_add₀ two_ne_zero (j₁ + (L : ℤ)) (n₀ : ℤ), zpow_natCast]; ring
    _ ≤ (2 : ℝ) ^ (j₂ - (L : ℤ) - 1) * φ.rIn :=
        mul_le_mul_of_nonneg_right (zpow_le_zpow_right₀ one_le_two (by omega)) φ.rIn_pos.le
    _ = ((2 : ℝ) ^ (-(L : ℤ) - 1) * φ.rIn) * (2 : ℝ) ^ j₂ := by
        rw [mul_right_comm, ← zpow_add₀ two_ne_zero]; congr 2; omega

private theorem contDiff_rpow_mul_of_vanish_ball {g : E → ℝ} (hg : ContDiff ℝ (⊤ : ℕ∞) g)
    {r : ℝ} (hr : 0 < r) (h0 : ∀ y ∈ ball (0 : E) r, g y = 0) (α : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun ξ : E ↦ (2 * Real.pi * ‖ξ‖) ^ α * g ξ) := by
  refine contDiff_iff_contDiffAt.2 fun ξ ↦ ?_
  by_cases hξ : ξ = 0
  · subst hξ
    exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq (Filter.eventually_of_mem
      (isOpen_ball.mem_nhds (mem_ball_self hr)) fun y hy ↦ by
        change (2 * Real.pi * ‖y‖) ^ α * g y = 0; rw [h0 y hy, mul_zero])
  · have hmul : ContDiffAt ℝ (⊤ : ℕ∞) (fun y : E ↦
        ((2 * Real.pi) ^ 2 * ‖y‖ ^ 2) ^ (α / 2) * g y) ξ :=
      ((contDiff_const.mul (contDiff_norm_sq ℝ)).contDiffAt.rpow_const_of_ne
        (by have := norm_pos_iff.2 hξ; positivity)).mul hg.contDiffAt
    refine hmul.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ ?_)
    dsimp only; congr 1; symm
    rw [← mul_pow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity), Nat.cast_ofNat,
      mul_div_cancel₀ _ two_ne_zero]

private theorem ennreal_sum_rpow_half_le_sum {ι : Type*} (s : Finset ι) (a : ι → ℝ≥0∞) :
    (∑ i ∈ s, a i) ^ (2⁻¹ : ℝ) ≤ ∑ i ∈ s, a i ^ (2⁻¹ : ℝ) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert x s hx ih =>
    rw [Finset.sum_insert hx, Finset.sum_insert hx]
    exact (ENNReal.rpow_add_le_add_rpow _ _ (by norm_num) (by norm_num)).trans
      (add_le_add le_rfl ih)

private theorem continuous_of_subadditive_le {X : Type*} [SeminormedAddCommGroup X]
    {Φ : X → ℝ} {K : ℝ} (hK : 0 ≤ K) (htri : ∀ x y, Φ (x + y) ≤ Φ x + Φ y)
    (hbd : ∀ x, Φ x ≤ K * ‖x‖) : Continuous Φ :=
  (LipschitzWith.of_dist_le_mul (K := (⟨K, hK⟩ : ℝ≥0)) fun x y ↦ by
    rw [Real.dist_eq, dist_eq_norm]; change |Φ x - Φ y| ≤ K * ‖x - y‖; rw [abs_sub_le_iff]
    exact ⟨by have := htri y (x - y); rw [add_sub_cancel] at this; linarith [hbd (x - y)],
      by have := htri x (y - x); rw [add_sub_cancel] at this
         have h2 := hbd (y - x); rw [norm_sub_rev] at h2; linarith⟩).continuous

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F]

private theorem lp_eq_of_distr_eq [NormedSpace ℂ F] [CompleteSpace F] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {f g : Lp F p (volume : Measure E)} (h : (f : 𝓢'(E, F)) = (g : 𝓢'(E, F))) : f = g :=
  LinearMap.ker_eq_bot.1 Lp.ker_toTemperedDistributionCLM_eq_bot <| by
    simpa only [ContinuousLinearMap.coe_coe, Lp.toTemperedDistributionCLM_apply] using h

private theorem continuous_eLpNorm_tsum_sq [NormedSpace ℂ F]
    {ι : Type*} [Countable ι] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (S : ι → Lp F p (volume : Measure E) →L[ℂ] Lp F p (volume : Measure E)) {K : ℝ} (hK : 0 ≤ K)
    (hbd : ∀ u : Lp F p (volume : Measure E),
      eLpNorm (fun x ↦ (∑' j, ‖S j u x‖ₑ ^ 2) ^ (2⁻¹ : ℝ)) p volume ≤
        ENNReal.ofReal K * eLpNorm u p volume) :
    Continuous (fun u : Lp F p (volume : Measure E) ↦
      (eLpNorm (fun x ↦ (∑' j, ‖S j u x‖ₑ ^ 2) ^ (2⁻¹ : ℝ)) p volume).toReal) := by
  have hfin (u : Lp F p (volume : Measure E)) :
      eLpNorm (fun x ↦ (∑' j, ‖S j u x‖ₑ ^ 2) ^ (2⁻¹ : ℝ)) p volume ≠ ∞ :=
    ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.eLpNorm_lt_top u).ne) (hbd u)
  refine continuous_of_subadditive_le hK (fun u v ↦ ?_) fun u ↦
    (ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.eLpNorm_lt_top u).ne)
      (hbd u)).trans_eq (by rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hK, Lp.norm_def])
  rw [← ENNReal.toReal_add (hfin u) (hfin v)]
  refine ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hfin u, hfin v⟩) ?_
  have htri : (fun x ↦ (∑' j, ‖S j (u + v) x‖ₑ ^ 2) ^ (2⁻¹ : ℝ)) ≤ᵐ[volume]
      (fun x ↦ (∑' j, ‖S j u x‖ₑ ^ 2) ^ (2⁻¹ : ℝ)) +
      (fun x ↦ (∑' j, ‖S j v x‖ₑ ^ 2) ^ (2⁻¹ : ℝ)) := by
    filter_upwards [ae_all_iff.2 fun j ↦ Lp.coeFn_add (S j u) (S j v)] with x hx
    have h1 : (∑' j, ‖S j (u + v) x‖ₑ ^ 2) ^ (1 / 2 : ℝ) ≤
        (∑' j, (‖S j u x‖ₑ + ‖S j v x‖ₑ) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
      simp_rw [← ENNReal.rpow_two]
      exact ENNReal.rpow_le_rpow (tsum_le_tsum fun j ↦ ENNReal.rpow_le_rpow
        (by rw [map_add, hx j, Pi.add_apply]; exact eNorm_add_le _ _) (by norm_num)) (by norm_num)
    simpa only [Pi.add_apply, ENNReal.rpow_two, one_div] using h1.trans
      (ENNReal.Lp_add_le_tsum (fun j ↦ ‖S j u x‖ₑ) (fun j ↦ ‖S j v x‖ₑ) one_le_two)
  exact (eLpNorm_mono_eNorm_ae ((AEMeasurable.tsum fun _ ↦
      (Lp.aestronglyMeasurable _).eNorm.pow_const 2).pow_const _).aestronglyMeasurable
    (htri.mono fun _ hx ↦ by rw [eNorm_eq_self, eNorm_eq_self]; exact hx)).trans
    (eLpNorm_add_le Fact.out)

private theorem lpSMul_pair_of_mul_eq {m : Lp ℂ ∞ (volume : Measure E)} {f : E → ℂ}
    (hm : (m : E → ℂ) =ᵐ[volume] f) {ψ wPos wNeg : 𝓢(E, ℂ)} {ρ : E → ℝ}
    (hPos : ∀ ξ, wPos ξ = (ρ ξ : ℂ) * ψ ξ) (hNeg : ∀ ξ, wNeg ξ = ((ρ ξ)⁻¹ : ℂ) * ψ ξ)
    (hρ : ∀ ξ, ψ ξ ≠ 0 → ρ ξ ≠ 0) (hmul : ∀ ξ, f ξ * ψ ξ = wNeg ξ) :
    (m • ψ.toLp ∞ volume : Lp ℂ ∞ (volume : Measure E)) = wNeg.toLp ∞ volume ∧
    (m • wPos.toLp ∞ volume : Lp ℂ ∞ (volume : Measure E)) = ψ.toLp ∞ volume := by
  refine ⟨Lp.ext ?_, Lp.ext ?_⟩
  · filter_upwards [Lp.coeFn_lpSMul (r := ∞) m (ψ.toLp ∞ volume), hm, ψ.coeFn_toLp ∞ volume,
      wNeg.coeFn_toLp ∞ volume] with ξ h1 h2 h3 h4
    rw [h1, Pi.smul_apply', h2, h3, h4, smul_eq_mul, hmul ξ]
  · filter_upwards [Lp.coeFn_lpSMul (r := ∞) m (wPos.toLp ∞ volume), hm, wPos.coeFn_toLp ∞ volume,
      ψ.coeFn_toLp ∞ volume] with ξ h1 h2 h3 h4
    rw [h1, Pi.smul_apply', h2, h3, h4, smul_eq_mul, hPos ξ, mul_left_comm, hmul ξ, hNeg ξ,
      ← mul_assoc]
    by_cases hψ : ψ ξ = 0
    · simp [hψ]
    · rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, mul_inv_cancel₀ (hρ ξ hψ),
        Complex.ofReal_one, one_mul]

end PrivateHelpers

/-! ### 2. Homogeneous Riesz-Potential Sobolev Space `\dot{H}^{s, p}_φ(E; F)` -/

section HomSobolevSpace

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private def homEnlargedBump (φ : ContDiffBump (0 : E)) (L : ℕ) (j : ℤ) (ξ : E) : ℝ :=
  ∑ k ∈ Finset.Icc (j - (L : ℤ)) (j + (L : ℤ)), φ.littlewoodPaley k ξ

private theorem homEnlargedBump_apply_eq_zero (φ : ContDiffBump (0 : E)) (L : ℕ) (j : ℤ) (ξ : E) :
    homEnlargedBump φ L j ξ = homEnlargedBump φ L 0 (((2 : ℝ) ^ j)⁻¹ • ξ) := by
  simp only [homEnlargedBump, zero_sub, zero_add]
  refine Finset.sum_bij (fun k _ ↦ k - j)
    (fun k hk ↦ Finset.mem_Icc.2 (by have := Finset.mem_Icc.1 hk; omega))
    (fun _ _ _ _ h ↦ by omega)
    (fun k hk ↦ ⟨k + j, Finset.mem_Icc.2 (by have := Finset.mem_Icc.1 hk; omega), by omega⟩)
    fun k _ ↦ ?_
  rw [φ.littlewoodPaley_apply_eq_zero_apply k ξ, φ.littlewoodPaley_apply_eq_zero_apply (k - j),
    smul_smul, ← mul_inv, ← zpow_add₀ two_ne_zero, sub_add_cancel]

private theorem homEnlargedBump_eq_zero_of_norm_le (φ : ContDiffBump (0 : E)) (L : ℕ) (j : ℤ)
    {ξ : E} (hξ : ‖ξ‖ ≤ (2 : ℝ) ^ (j - (L : ℤ) - 1) * φ.rIn) : homEnlargedBump φ L j ξ = 0 :=
  Finset.sum_eq_zero fun k hk ↦ φ.littlewoodPaley_eq_zero_of_norm_le (hξ.trans <|
    mul_le_mul_of_nonneg_right
      (zpow_le_zpow_right₀ one_le_two (by have := Finset.mem_Icc.1 hk; omega)) φ.rIn_pos.le)

private theorem tsupport_homEnlargedBump_subset (φ : ContDiffBump (0 : E)) (L : ℕ) (j : ℤ) :
    tsupport (homEnlargedBump φ L j) ⊆
      {ξ | (2 : ℝ) ^ (j - (L : ℤ) - 1) * φ.rIn ≤ ‖ξ‖ ∧
        ‖ξ‖ ≤ (2 : ℝ) ^ (j + (L : ℤ)) * φ.rOut} := by
  refine closure_minimal (fun ξ hξ ↦ ⟨not_lt.1 fun hlt ↦ hξ (homEnlargedBump_eq_zero_of_norm_le
      φ L j hlt.le), not_lt.1 fun hgt ↦ hξ <| Finset.sum_eq_zero fun k hk ↦
      φ.littlewoodPaley_eq_zero_of_le_norm <| (mul_le_mul_of_nonneg_right
        (zpow_le_zpow_right₀ one_le_two (by have := Finset.mem_Icc.1 hk; omega))
        φ.rOut_pos.le).trans hgt.le⟩)
    ((isClosed_le continuous_const continuous_norm).inter
      (isClosed_le continuous_norm continuous_const))

private def homRieszEnlargedSym (φ : ContDiffBump (0 : E)) (α : ℝ) (L : ℕ) (j : ℤ) : 𝓢(E, ℂ) :=
  ((HasCompactSupport.of_support_subset_isCompact
      (isCompact_closedBall (0 : E) ((2 : ℝ) ^ (j + (L : ℤ)) * φ.rOut)) fun _ hξ ↦
      mem_closedBall_zero_iff.2 (tsupport_homEnlargedBump_subset φ L j (subset_tsupport _ hξ)).2
    ).mul_left.comp_left Complex.ofReal_zero).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp (contDiff_rpow_mul_of_vanish_ball
      (ContDiff.sum fun k _ ↦ φ.contDiff_littlewoodPaley k)
      (mul_pos (zpow_pos two_pos _) φ.rIn_pos)
      (fun _ hy ↦ homEnlargedBump_eq_zero_of_norm_le φ L j (mem_ball_zero_iff.1 hy).le) α))

private theorem homRieszEnlargedSym_apply (φ : ContDiffBump (0 : E)) (α : ℝ) (L : ℕ) (j : ℤ)
    (ξ : E) :
    homRieszEnlargedSym φ α L j ξ =
      (((2 * Real.pi * ‖ξ‖) ^ α * homEnlargedBump φ L j ξ : ℝ) : ℂ) :=
  HasCompactSupport.toSchwartzMap_toFun _ _ ξ

private def homRieszWeightSym (φ : ContDiffBump (0 : E)) (α : ℝ) (L : ℕ) (j : ℤ) : 𝓢(E, ℂ) :=
  (((2 : ℝ) ^ (-α * j) : ℝ) : ℂ) • homRieszEnlargedSym φ α L j

private theorem homRieszWeightSym_apply (φ : ContDiffBump (0 : E)) (α : ℝ) (L : ℕ) (j : ℤ)
    (ξ : E) :
    homRieszWeightSym φ α L j ξ =
      (((2 : ℝ) ^ (-α * j) * ((2 * Real.pi * ‖ξ‖) ^ α * homEnlargedBump φ L j ξ) : ℝ) : ℂ) := by
  simp [homRieszWeightSym, homRieszEnlargedSym_apply]

private theorem homRieszWeightSym_apply_eq_zero (φ : ContDiffBump (0 : E)) (α : ℝ) (L : ℕ)
    (j : ℤ) (ξ : E) :
    homRieszWeightSym φ α L j ξ = homRieszWeightSym φ α L 0 (((2 : ℝ) ^ j)⁻¹ • ξ) := by
  simp only [homRieszWeightSym_apply, Int.cast_zero, mul_zero, Real.rpow_zero, one_mul,
    homEnlargedBump_apply_eq_zero φ L j ξ, norm_smul, Real.norm_of_nonneg
      (inv_nonneg.2 (zpow_nonneg zero_le_two j))]
  congr 1
  rw [mul_left_comm (2 * Real.pi), Real.mul_rpow (inv_nonneg.2 (zpow_nonneg zero_le_two j))
    (by positivity), ← mul_assoc, ← zpow_neg, ← Real.rpow_intCast,
    ← Real.rpow_mul zero_le_two, Int.cast_neg, show -α * (j : ℝ) = -(j : ℝ) * α by ring]

/-- The smooth compactly supported symbol `ξ ↦ (2π‖ξ‖)^α \dot{ψ}_j(ξ)` of the `j`-th dyadic
homogeneous Riesz-potential block `(-Δ)^{α/2} \dot{Δ}_j`. -/
def homRieszBlockSymbol (φ : ContDiffBump (0 : E)) (α : ℝ) (j : ℤ) : 𝓢(E, ℂ) :=
  homRieszEnlargedSym φ α 0 j

/-- Pointwise evaluation of `homRieszBlockSymbol`. -/
@[simp, grind =]
theorem homRieszBlockSymbol_apply (φ : ContDiffBump (0 : E)) (α : ℝ) (j : ℤ) (ξ : E) :
    homRieszBlockSymbol φ α j ξ = (((2 * Real.pi * ‖ξ‖) ^ α * φ.littlewoodPaley j ξ : ℝ) : ℂ) := by
  simp [homRieszBlockSymbol, homRieszEnlargedSym_apply, homEnlargedBump]

/-- `homRieszBlockSymbol φ α j` has temperate growth. -/
theorem hasTemperateGrowth_homRieszBlockSymbol (φ : ContDiffBump (0 : E)) (α : ℝ) (j : ℤ) :
    (homRieszBlockSymbol φ α j : E → ℂ).HasTemperateGrowth :=
  (homRieszBlockSymbol φ α j).hasTemperateGrowth

private def homLPSym (φ : ContDiffBump (0 : E)) (j : ℤ) : 𝓢(E, ℂ) :=
  ((φ.hasCompactSupport_littlewoodPaley_homogeneous_besov j).comp_left
    Complex.ofReal_zero).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp (φ.contDiff_littlewoodPaley j))

private theorem homLPSym_apply (φ : ContDiffBump (0 : E)) (j : ℤ) (ξ : E) :
    homLPSym φ j ξ = (φ.littlewoodPaley j ξ : ℂ) :=
  HasCompactSupport.toSchwartzMap_toFun _ _ ξ

variable [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℂ F]

variable (F) in
/-- The `j`-th dyadic homogeneous Riesz-potential block `(-Δ)^{α/2} \dot{Δ}_j` on `𝓢'(E, F)`. -/
def homRieszBlock (φ : ContDiffBump (0 : E)) (α : ℝ) (j : ℤ) : 𝓢'(E, F) →L[ℂ] 𝓢'(E, F) :=
  fourierMultiplierCLM F (homRieszBlockSymbol φ α j : E → ℂ)

/-- Definitional expansion of `homRieszBlock`. -/
theorem homRieszBlock_def (φ : ContDiffBump (0 : E)) (α : ℝ) (j : ℤ) :
    homRieszBlock F φ α j = fourierMultiplierCLM F (homRieszBlockSymbol φ α j : E → ℂ) := by rfl

/-- Application formula for `homRieszBlock`. -/
theorem homRieszBlock_apply (φ : ContDiffBump (0 : E)) (α : ℝ) (j : ℤ) (u : 𝓢'(E, F)) :
    homRieszBlock F φ α j u = fourierMultiplierCLM F (homRieszBlockSymbol φ α j : E → ℂ) u := by rfl

/-- At order `α = 0`, `homRieszBlock` agrees with `homLittlewoodPaleyBlock`. -/
@[simp, grind =]
theorem homRieszBlock_zero_order (φ : ContDiffBump (0 : E)) (j : ℤ) :
    homRieszBlock F φ 0 j = homLittlewoodPaleyBlock F φ j := by
  rw [homRieszBlock_def, homLittlewoodPaleyBlock_eq_fourierMultiplierCLM]; congr 1; ext ξ; simp

private theorem homLittlewoodPaleyBlock_homRieszBlock_comm (φ : ContDiffBump (0 : E)) (α : ℝ)
    (j k : ℤ) (u : 𝓢'(E, F)) :
    homLittlewoodPaleyBlock F φ k (homRieszBlock F φ α j u) =
      homRieszBlock F φ α k (homLittlewoodPaleyBlock F φ j u) := by
  rw [homLittlewoodPaleyBlock_apply, homLittlewoodPaleyBlock_apply, homRieszBlock_apply,
    homRieszBlock_apply,
    fourierMultiplierCLM_fourierMultiplierCLM_apply (hasTemperateGrowth_homRieszBlockSymbol φ α j)
      (φ.hasTemperateGrowth_ofReal_littlewoodPaley k),
    fourierMultiplierCLM_fourierMultiplierCLM_apply (φ.hasTemperateGrowth_ofReal_littlewoodPaley j)
      (hasTemperateGrowth_homRieszBlockSymbol φ α k)]
  congr 2; ext ξ; simp only [Pi.mul_apply, homRieszBlockSymbol_apply, Complex.ofReal_mul]; ring

private theorem homLittlewoodPaleyBlock_eq_homRieszBlock_neg {φ : ContDiffBump (0 : E)} {s : ℝ}
    {j : ℤ} {u v : 𝓢'(E, F)} (h : homLittlewoodPaleyBlock F φ j v = homRieszBlock F φ s j u) :
    homLittlewoodPaleyBlock F φ j u = homRieszBlock F φ (-s) j v := by
  obtain ⟨L, hL⟩ := φ.exists_littlewoodPaley_eq_sum_Icc φ
  have hmul (ξ : E) : homEnlargedBump φ L j ξ * φ.littlewoodPaley j ξ = φ.littlewoodPaley j ξ := by
    rw [homEnlargedBump, Finset.sum_mul]; simpa [mul_comm] using (hL j ξ).symm
  have happ := congrArg (fourierMultiplierCLM F (homRieszEnlargedSym φ (-s) L j : E → ℂ)) h
  rw [homLittlewoodPaleyBlock_apply, homRieszBlock_apply,
    fourierMultiplierCLM_fourierMultiplierCLM_apply (φ.hasTemperateGrowth_ofReal_littlewoodPaley j)
      (homRieszEnlargedSym φ (-s) L j).hasTemperateGrowth,
    fourierMultiplierCLM_fourierMultiplierCLM_apply (hasTemperateGrowth_homRieszBlockSymbol φ s j)
      (homRieszEnlargedSym φ (-s) L j).hasTemperateGrowth] at happ
  rw [homLittlewoodPaleyBlock_apply, homRieszBlock_apply]
  have h1 : ((fun ξ ↦ (φ.littlewoodPaley j ξ : ℂ)) * (homRieszEnlargedSym φ (-s) L j : E → ℂ)) =
      (homRieszBlockSymbol φ (-s) j : E → ℂ) := by
    ext ξ; simp only [Pi.mul_apply, homRieszEnlargedSym_apply, homRieszBlockSymbol_apply,
      ← Complex.ofReal_mul]
    congr 1; rw [mul_left_comm, mul_comm (φ.littlewoodPaley j ξ), hmul ξ]
  have h2 : ((homRieszBlockSymbol φ s j : E → ℂ) * (homRieszEnlargedSym φ (-s) L j : E → ℂ)) =
      fun ξ ↦ (φ.littlewoodPaley j ξ : ℂ) := by
    ext ξ; simp only [Pi.mul_apply, homRieszEnlargedSym_apply, homRieszBlockSymbol_apply,
      ← Complex.ofReal_mul]; congr 1
    by_cases hξ : φ.littlewoodPaley j ξ = 0
    · rw [hξ, mul_zero, zero_mul]
    · have hne : ξ ≠ 0 := fun h0 ↦ hξ (h0 ▸ φ.littlewoodPaley_eq_zero_of_norm_le
        (by simpa using mul_nonneg (zpow_nonneg zero_le_two _) φ.rIn_pos.le))
      have hr : (2 * Real.pi * ‖ξ‖) ^ s * (2 * Real.pi * ‖ξ‖) ^ (-s) = 1 := by
        rw [← Real.rpow_add (mul_pos (by positivity) (norm_pos_iff.2 hne)), add_neg_cancel,
          Real.rpow_zero]
      calc _ = ((2 * Real.pi * ‖ξ‖) ^ s * (2 * Real.pi * ‖ξ‖) ^ (-s)) *
              (homEnlargedBump φ L j ξ * φ.littlewoodPaley j ξ) := by ring
        _ = φ.littlewoodPaley j ξ := by rw [hr, hmul ξ, one_mul]
  rw [h1, h2] at happ; exact happ.symm

private theorem eq_of_isHomRealized_of_blocks_eq {φ : ContDiffBump (0 : E)} {u v : 𝓢'(E, F)}
    (hu : IsHomRealized φ u) (hv : IsHomRealized φ v)
    (h : ∀ j : ℤ, homLittlewoodPaleyBlock F φ j u = homLittlewoodPaleyBlock F φ j v) : u = v := by
  ext ψ
  have hpart (N : ℕ) : homBesovPartialSum F φ N u ψ = homBesovPartialSum F φ N v ψ := by
    simp only [homBesovPartialSum_def, sum_apply]
    exact Finset.sum_congr rfl fun j _ ↦ congrArg (· ψ) (h j)
  exact tendsto_nhds_unique (tendsto_homBesovPartialSum_of_isHomRealized hu ψ)
    ((tendsto_homBesovPartialSum_of_isHomRealized hv ψ).congr fun N ↦ (hpart N).symm)

variable [CompleteSpace F]

/-- Membership predicate for the realized homogeneous Riesz-potential Sobolev space
`\dot{H}^{s, p}_φ(E; F)`: `u` is realized at infinity and `(-Δ)^{s/2}_φ u` is represented by a
realized function `g ∈ L^p(E; F)` (every `g ∈ L^p` is realized when `dim E ≥ 1` and `p < ∞`). -/
def MemHomSobolevLp (φ : ContDiffBump (0 : E)) (s : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (u : 𝓢'(E, F)) : Prop :=
  IsHomRealized φ u ∧ ∃ g : Lp F p (volume : Measure E),
    IsHomRealized φ (g : 𝓢'(E, F)) ∧
    ∀ j : ℤ, homLittlewoodPaleyBlock F φ j (g : 𝓢'(E, F)) = homRieszBlock F φ s j u

/-- Definitional expansion of `MemHomSobolevLp`. -/
theorem memHomSobolevLp_def (φ : ContDiffBump (0 : E)) (s : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (u : 𝓢'(E, F)) :
    u.MemHomSobolevLp φ s p ↔
      IsHomRealized φ u ∧ ∃ g : Lp F p (volume : Measure E),
        IsHomRealized φ (g : 𝓢'(E, F)) ∧
        ∀ j : ℤ, homLittlewoodPaleyBlock F φ j (g : 𝓢'(E, F)) = homRieszBlock F φ s j u :=
  Iff.rfl

/-- Equivalence of `MemHomSobolevLp` with distributional convergence of the homogeneous Riesz
partial sums `∑_{|j| ≤ N} (-Δ)^{s/2} \dot{Δ}_j u → g` in `𝓢'(E, F)`. -/
theorem memHomSobolevLp_iff_tendsto (φ : ContDiffBump (0 : E)) (s : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (u : 𝓢'(E, F)) :
    u.MemHomSobolevLp φ s p ↔
      IsHomRealized φ u ∧ ∃ g : Lp F p (volume : Measure E),
        IsHomRealized φ (g : 𝓢'(E, F)) ∧
        ∀ ψ : 𝓢(E, ℂ), Tendsto (fun N : ℕ ↦
          (∑ j ∈ Finset.Icc (-(N : ℤ)) N, homRieszBlock F φ s j u) ψ)
          atTop (𝓝 ((g : 𝓢'(E, F)) ψ)) := by
  refine and_congr_right fun hu ↦ exists_congr fun g ↦ and_congr_right fun hg ↦ ⟨?_, ?_⟩
  · intro h ψ
    refine (tendsto_homBesovPartialSum_of_isHomRealized hg ψ).congr fun N ↦ ?_
    rw [homBesovPartialSum_def, sum_apply]
    exact congrArg (· ψ) (Finset.sum_congr rfl fun j _ ↦ h j)
  · intro ht k
    ext ψ
    have h1 := PointwiseConvergenceCLM.tendsto_iff_forall_tendsto.1
      (((homLittlewoodPaleyBlock F φ k).continuous.tendsto (g : 𝓢'(E, F))).comp
        (PointwiseConvergenceCLM.tendsto_iff_forall_tendsto.2 ht)) ψ
    have h2 := PointwiseConvergenceCLM.tendsto_iff_forall_tendsto.1
      (((homRieszBlock F φ s k).continuous.tendsto u).comp
        (PointwiseConvergenceCLM.tendsto_iff_forall_tendsto.2
          (tendsto_homBesovPartialSum_of_isHomRealized hu))) ψ
    refine tendsto_nhds_unique h1 (h2.congr fun N ↦ ?_)
    simp only [Function.comp_apply, homBesovPartialSum_def, sum_apply, map_sum]
    exact Finset.sum_congr rfl fun j _ ↦
      congrArg (· ψ) (homLittlewoodPaleyBlock_homRieszBlock_comm φ s j k u).symm

/-- The homogeneous Riesz-potential Sobolev norm `‖(-Δ)^{s/2}_φ u‖_{L^p}` (totalized to `0`
outside `MemHomSobolevLp φ s p`). -/
def homSobolevLpSeminorm (φ : ContDiffBump (0 : E)) (s : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (u : 𝓢'(E, F)) : ℝ :=
  @dite ℝ (u.MemHomSobolevLp φ s p) (Classical.propDecidable _)
    (fun h ↦ ‖((memHomSobolevLp_def φ s p u).1 h).2.choose‖) (fun _ ↦ 0)

/-- Definitional expansion of `homSobolevLpSeminorm`. -/
theorem homSobolevLpSeminorm_def (φ : ContDiffBump (0 : E)) (s : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (u : 𝓢'(E, F)) :
    homSobolevLpSeminorm φ s p u =
      @dite ℝ (u.MemHomSobolevLp φ s p) (Classical.propDecidable _)
        (fun h ↦ ‖((memHomSobolevLp_def φ s p u).1 h).2.choose‖) (fun _ ↦ 0) := by rfl

/-- Nonnegativity of `homSobolevLpSeminorm`. -/
theorem homSobolevLpSeminorm_nonneg (φ : ContDiffBump (0 : E)) (s : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (u : 𝓢'(E, F)) : 0 ≤ homSobolevLpSeminorm φ s p u := by
  rw [homSobolevLpSeminorm_def]
  split_ifs
  · exact norm_nonneg _
  · exact le_rfl

/-- Totalized value of `homSobolevLpSeminorm` outside `MemHomSobolevLp`. -/
theorem homSobolevLpSeminorm_eq_zero_of_not_mem {φ : ContDiffBump (0 : E)} {s : ℝ} {p : ℝ≥0∞}
    [Fact (1 ≤ p)] {u : 𝓢'(E, F)} (h : ¬u.MemHomSobolevLp φ s p) :
    homSobolevLpSeminorm φ s p u = 0 := by
  rw [homSobolevLpSeminorm_def, dite_eq_right h]

/-- If `u` and `g ∈ L^p` are realized with `\dot{Δ}_j g = (-Δ)^{s/2} \dot{Δ}_j u`, then
`homSobolevLpSeminorm φ s p u = ‖g‖`. -/
theorem homSobolevLpSeminorm_eq_norm_of_forall {φ : ContDiffBump (0 : E)} {s : ℝ} {p : ℝ≥0∞}
    [Fact (1 ≤ p)] {u : 𝓢'(E, F)} {g : Lp F p (volume : Measure E)} (hu : IsHomRealized φ u)
    (hg : IsHomRealized φ (g : 𝓢'(E, F)))
    (h : ∀ j : ℤ, homLittlewoodPaleyBlock F φ j (g : 𝓢'(E, F)) = homRieszBlock F φ s j u) :
    homSobolevLpSeminorm φ s p u = ‖g‖ := by
  have hmem : u.MemHomSobolevLp φ s p := ⟨hu, g, hg, h⟩
  rw [homSobolevLpSeminorm_def, dite_eq_left hmem]
  congr 1
  exact lp_eq_of_distr_eq <| eq_of_isHomRealized_of_blocks_eq
    ((memHomSobolevLp_def φ s p u).1 hmem).2.choose_spec.1 hg fun j ↦
      (((memHomSobolevLp_def φ s p u).1 hmem).2.choose_spec.2 j).trans (h j).symm

variable (F) in
/-- The realized homogeneous Riesz-potential Sobolev space `\dot{H}^{s, p}_φ(E; F)`, normed by
`‖u‖ = ‖(-Δ)^{s/2}_φ u‖_{L^p(E; F)}`. -/
structure HomSobolevLpSpace (φ : ContDiffBump (0 : E)) (s : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] where
  /-- The underlying realized tempered distribution. -/
  toDistr : 𝓢'(E, F)
  /-- Realization at infinity (`\lim_{j → -∞} \dot{S}_j u = 0`). -/
  isHomRealized : IsHomRealized φ toDistr
  /-- The `L^p` representative of `(-Δ)^{s/2}_φ u`. -/
  toLp : Lp F p (volume : Measure E)
  /-- Realization of `toLp` at infinity (automatic when `dim E ≥ 1` and `p < ∞`). -/
  isHomRealized_toLp : IsHomRealized φ (toLp : 𝓢'(E, F))
  /-- Dyadic Riesz relation `\dot{Δ}_j((-Δ)^{s/2}_φ u) = (-Δ)^{s/2} \dot{Δ}_j u`. -/
  homLittlewoodPaleyBlock_toLp :
    ∀ j : ℤ, homLittlewoodPaleyBlock F φ j (toLp : 𝓢'(E, F)) = homRieszBlock F φ s j toDistr

namespace HomSobolevLpSpace

variable {φ : ContDiffBump (0 : E)} {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- Elements of `HomSobolevLpSpace F φ s p` are determined by their underlying distribution. -/
@[ext]
theorem ext {u v : HomSobolevLpSpace F φ s p} (h : u.toDistr = v.toDistr) : u = v := by
  have hlp : u.toLp = v.toLp := lp_eq_of_distr_eq <|
    eq_of_isHomRealized_of_blocks_eq u.isHomRealized_toLp v.isHomRealized_toLp fun j ↦ by
      rw [u.homLittlewoodPaleyBlock_toLp j, v.homLittlewoodPaleyBlock_toLp j, h]
  cases u; cases v; simp only [mk.injEq]; exact ⟨h, hlp⟩

/-- The `L^p` Riesz-potential map `u ↦ (-Δ)^{s/2}_φ u` is injective on `HomSobolevLpSpace`. -/
theorem injective_toLp :
    Function.Injective (toLp (E := E) (F := F) (φ := φ) (s := s) (p := p)) := fun u v h ↦
  ext <| eq_of_isHomRealized_of_blocks_eq u.isHomRealized v.isHomRealized fun j ↦ by
    rw [homLittlewoodPaleyBlock_eq_homRieszBlock_neg (u.homLittlewoodPaleyBlock_toLp j),
      homLittlewoodPaleyBlock_eq_homRieszBlock_neg (v.homLittlewoodPaleyBlock_toLp j), h]

instance : Norm (HomSobolevLpSpace F φ s p) where norm u := ‖u.toLp‖

/-- Definitional formula `‖u‖ = ‖u.toLp‖` on `HomSobolevLpSpace F φ s p`. -/
theorem norm_def (u : HomSobolevLpSpace F φ s p) : ‖u‖ = ‖u.toLp‖ := by rfl

instance : Zero (HomSobolevLpSpace F φ s p) where
  zero := ⟨0, .zero, 0, by simp [IsHomRealized.zero], fun _ ↦ by simp⟩

@[simp, grind =]
theorem toDistr_zero : (0 : HomSobolevLpSpace F φ s p).toDistr = 0 := by rfl

@[simp, grind =]
theorem toLp_zero : (0 : HomSobolevLpSpace F φ s p).toLp = 0 := by rfl

instance : Add (HomSobolevLpSpace F φ s p) where
  add u v := ⟨u.toDistr + v.toDistr, u.isHomRealized.add v.isHomRealized, u.toLp + v.toLp,
    by rw [Lp.toTemperedDistribution_add]; exact u.isHomRealized_toLp.add v.isHomRealized_toLp,
    fun j ↦ by
      rw [Lp.toTemperedDistribution_add, map_add, map_add, u.homLittlewoodPaleyBlock_toLp,
        v.homLittlewoodPaleyBlock_toLp]⟩

@[simp, grind =]
theorem toDistr_add (u v : HomSobolevLpSpace F φ s p) :
    (u + v).toDistr = u.toDistr + v.toDistr := by rfl

@[simp, grind =]
theorem toLp_add (u v : HomSobolevLpSpace F φ s p) :
    (u + v).toLp = u.toLp + v.toLp := by rfl

instance : Neg (HomSobolevLpSpace F φ s p) where
  neg u := ⟨-u.toDistr, u.isHomRealized.neg, -u.toLp,
    by rw [Lp.toTemperedDistribution_neg]; exact u.isHomRealized_toLp.neg,
    fun j ↦ by rw [Lp.toTemperedDistribution_neg, map_neg, map_neg, u.homLittlewoodPaleyBlock_toLp]⟩

@[simp, grind =]
theorem toDistr_neg (u : HomSobolevLpSpace F φ s p) : (-u).toDistr = -u.toDistr := by rfl

@[simp, grind =]
theorem toLp_neg (u : HomSobolevLpSpace F φ s p) : (-u).toLp = -u.toLp := by rfl

instance : Sub (HomSobolevLpSpace F φ s p) where
  sub u v := ⟨u.toDistr - v.toDistr, u.isHomRealized.sub v.isHomRealized, u.toLp - v.toLp,
    by rw [Lp.toTemperedDistribution_sub]; exact u.isHomRealized_toLp.sub v.isHomRealized_toLp,
    fun j ↦ by
      rw [Lp.toTemperedDistribution_sub, map_sub, map_sub, u.homLittlewoodPaleyBlock_toLp,
        v.homLittlewoodPaleyBlock_toLp]⟩

@[simp, grind =]
theorem toDistr_sub (u v : HomSobolevLpSpace F φ s p) :
    (u - v).toDistr = u.toDistr - v.toDistr := by rfl

@[simp, grind =]
theorem toLp_sub (u v : HomSobolevLpSpace F φ s p) :
    (u - v).toLp = u.toLp - v.toLp := by rfl

instance : SMul ℂ (HomSobolevLpSpace F φ s p) where
  smul c u := ⟨c • u.toDistr, u.isHomRealized.smul c, c • u.toLp,
    by rw [Lp.toTemperedDistribution_smul]; exact u.isHomRealized_toLp.smul c,
    fun j ↦ by
      rw [Lp.toTemperedDistribution_smul, map_smul, map_smul, u.homLittlewoodPaleyBlock_toLp]⟩

@[simp, grind =]
theorem toDistr_smul (c : ℂ) (u : HomSobolevLpSpace F φ s p) :
    (c • u).toDistr = c • u.toDistr := by rfl

@[simp, grind =]
theorem toLp_smul (c : ℂ) (u : HomSobolevLpSpace F φ s p) :
    (c • u).toLp = c • u.toLp := by rfl

instance : AddCommGroup (HomSobolevLpSpace F φ s p) where
  nsmul := nsmulRec; zsmul := zsmulRec
  add_assoc _ _ _ := ext (add_assoc _ _ _); zero_add _ := ext (zero_add _)
  add_zero _ := ext (add_zero _); neg_add_cancel _ := ext (neg_add_cancel _)
  sub_eq_add_neg _ _ := ext (sub_eq_add_neg _ _); add_comm _ _ := ext (add_comm _ _)

instance : Module ℂ (HomSobolevLpSpace F φ s p) where
  one_smul _ := ext (one_smul _ _); mul_smul _ _ _ := ext (mul_smul _ _ _)
  smul_zero _ := ext (smul_zero _); smul_add _ _ _ := ext (smul_add _ _ _)
  add_smul _ _ _ := ext (add_smul _ _ _); zero_smul _ := ext (zero_smul ℂ _)

/-- `NormedSpace.Core` witness equipping `HomSobolevLpSpace F φ s p` with `‖u‖ = ‖u.toLp‖`. -/
theorem normedCore : NormedSpace.Core ℂ (HomSobolevLpSpace F φ s p) where
  norm_nonneg u := norm_nonneg u.toLp
  norm_eq_zero_iff u := ⟨fun h ↦ injective_toLp (norm_eq_zero.1 h), fun h ↦ by
    subst h; change ‖(0 : Lp F p (volume : Measure E))‖ = 0; exact norm_zero⟩
  norm_smul c u := norm_smul c u.toLp
  norm_triangle u v := norm_add_le u.toLp v.toLp

instance : NormedAddCommGroup (HomSobolevLpSpace F φ s p) := NormedAddCommGroup.ofCore normedCore

instance : NormedSpace ℂ (HomSobolevLpSpace F φ s p) := NormedSpace.ofCore normedCore

/-- Every `u : HomSobolevLpSpace F φ s p` satisfies `u.toDistr.MemHomSobolevLp φ s p`. -/
theorem memHomSobolevLp (u : HomSobolevLpSpace F φ s p) : u.toDistr.MemHomSobolevLp φ s p :=
  ⟨u.isHomRealized, u.toLp, u.isHomRealized_toLp, u.homLittlewoodPaleyBlock_toLp⟩

/-- The `homSobolevLpSeminorm` of `u.toDistr` equals `‖u‖`. -/
@[simp, grind =]
theorem homSobolevLpSeminorm_toDistr (u : HomSobolevLpSpace F φ s p) :
    homSobolevLpSeminorm φ s p u.toDistr = ‖u‖ :=
  homSobolevLpSeminorm_eq_norm_of_forall u.isHomRealized u.isHomRealized_toLp
    u.homLittlewoodPaleyBlock_toLp

variable (F φ s p) in
/-- The linear isometry `u ↦ (-Δ)^{s/2}_φ u` from `\dot{H}^{s, p}_φ(E; F)` into `L^p(E; F)`. -/
def toLpₗᵢ : HomSobolevLpSpace F φ s p →ₗᵢ[ℂ] Lp F p (volume : Measure E) where
  toFun := toLp; map_add' _ _ := rfl; map_smul' _ _ := rfl; norm_map' _ := rfl

/-- Evaluation of `toLpₗᵢ`. -/
@[simp, grind =]
theorem toLpₗᵢ_apply (u : HomSobolevLpSpace F φ s p) : toLpₗᵢ F φ s p u = u.toLp := by rfl

/-- At order `s = 0`, `u.toLp` represents `u.toDistr` in `𝓢'(E, F)`. -/
@[simp, grind =]
theorem toTemperedDistribution_toLp_zero (u : HomSobolevLpSpace F φ 0 p) :
    (u.toLp : 𝓢'(E, F)) = u.toDistr :=
  eq_of_isHomRealized_of_blocks_eq u.isHomRealized_toLp u.isHomRealized fun j ↦ by
    rw [u.homLittlewoodPaleyBlock_toLp j, homRieszBlock_zero_order]

variable (F φ p) in
/-- At order `s = 0` (`1 ≤ p < ∞`, `[Nontrivial E]`), `\dot{H}^{0, p}_φ(E; F) ≃ₗᵢ[ℂ] L^p(E; F)`. -/
def zeroOrderEquivLp [Nontrivial E] (hptop : p ≠ ∞) :
    HomSobolevLpSpace F φ 0 p ≃ₗᵢ[ℂ] Lp F p (volume : Measure E) where
  toFun := toLp
  invFun f := ⟨(f : 𝓢'(E, F)), IsHomRealized.of_lp hptop f, f, IsHomRealized.of_lp hptop f,
    fun _ ↦ by simp⟩
  left_inv _ := injective_toLp rfl; right_inv _ := rfl
  map_add' _ _ := rfl; map_smul' _ _ := rfl; norm_map' _ := rfl

/-- Evaluation of `zeroOrderEquivLp`. -/
@[simp, grind =]
theorem zeroOrderEquivLp_apply [Nontrivial E] (hptop : p ≠ ∞) (u : HomSobolevLpSpace F φ 0 p) :
    zeroOrderEquivLp F φ p hptop u = u.toLp := by rfl

/-- `(zeroOrderEquivLp).symm f` has underlying distribution `(f : 𝓢'(E, F))`. -/
@[simp, grind =]
theorem toDistr_zeroOrderEquivLp_symm [Nontrivial E] (hptop : p ≠ ∞)
    (f : Lp F p (volume : Measure E)) :
    ((zeroOrderEquivLp F φ p hptop).symm f).toDistr = (f : 𝓢'(E, F)) := by rfl

/-- `(zeroOrderEquivLp).symm f` has underlying `L^p` representative `f`. -/
@[simp, grind =]
theorem toLp_zeroOrderEquivLp_symm [Nontrivial E] (hptop : p ≠ ∞)
    (f : Lp F p (volume : Measure E)) :
    ((zeroOrderEquivLp F φ p hptop).symm f).toLp = f := by rfl

variable (F φ p) in
-- Compat shim (since := "2026-11-24"); retain until RUNNING+QUEUED papers < 2,000
/-- Transparent compatibility alias for `HomSobolevLpSpace.zeroOrderEquivLp`. Distinct from
`HarmonicAnalysis.TriebelLizorkinSpace.equivLpZero` (which identifies `F^0_{p, 2}(E; F)` with
`L^p(E; F)` as a continuous linear equivalence for complex Hilbert `F` and `1 < p < ∞`); see
`HomSobolevLpSpace.equivTriebelLizorkinZero` for the canonical comparison isomorphism when both
apply. -/
abbrev equivLpZero [Nontrivial E] (hptop : p ≠ ∞) :
    HomSobolevLpSpace F φ 0 p ≃ₗᵢ[ℂ] Lp F p (volume : Measure E) :=
  zeroOrderEquivLp F φ p hptop

/-- Evaluation of `equivLpZero`. -/
theorem equivLpZero_apply [Nontrivial E] (hptop : p ≠ ∞) (u : HomSobolevLpSpace F φ 0 p) :
    equivLpZero F φ p hptop u = u.toLp := by rfl

/-- `(equivLpZero).symm f` has underlying distribution `(f : 𝓢'(E, F))`. -/
theorem toDistr_equivLpZero_symm [Nontrivial E] (hptop : p ≠ ∞)
    (f : Lp F p (volume : Measure E)) :
    ((equivLpZero F φ p hptop).symm f).toDistr = (f : 𝓢'(E, F)) := by rfl

/-- `(equivLpZero).symm f` has underlying `L^p` representative `f`. -/
theorem toLp_equivLpZero_symm [Nontrivial E] (hptop : p ≠ ∞)
    (f : Lp F p (volume : Measure E)) :
    ((equivLpZero F φ p hptop).symm f).toLp = f := by rfl

end HomSobolevLpSpace

end HomSobolevSpace

/-! ### 3. Homogeneous Littlewood–Paley Square-Function Characterization of `\dot{H}^{s, p}` -/

section HomSobolevSquareFunction

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F]

private def schwartzMultiplierLp [NormedSpace ℂ F] [CompleteSpace F] (σ : 𝓢(E, ℂ)) (p : ℝ≥0∞)
    [Fact (1 ≤ p)] : Lp F p (volume : Measure E) →L[ℂ] Lp F p (volume : Measure E) :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ (exists_fourierMultiplierCLM_eq_and_norm_le σ f).choose
      map_add' := fun f₁ f₂ ↦ lp_eq_of_distr_eq <| by
        calc (((exists_fourierMultiplierCLM_eq_and_norm_le σ (f₁ + f₂)).choose :
                Lp F p (volume : Measure E)) : 𝓢'(E, F))
            = fourierMultiplierCLM F (σ : E → ℂ) ((f₁ + f₂ : Lp F p volume) : 𝓢'(E, F)) :=
              (exists_fourierMultiplierCLM_eq_and_norm_le σ (f₁ + f₂)).choose_spec.1.symm
          _ = fourierMultiplierCLM F (σ : E → ℂ) (f₁ : 𝓢'(E, F)) +
                fourierMultiplierCLM F (σ : E → ℂ) (f₂ : 𝓢'(E, F)) := by
              rw [Lp.toTemperedDistribution_add, map_add]
          _ = ((exists_fourierMultiplierCLM_eq_and_norm_le σ f₁).choose : 𝓢'(E, F)) +
                ((exists_fourierMultiplierCLM_eq_and_norm_le σ f₂).choose : 𝓢'(E, F)) :=
              congrArg₂ (· + ·) (exists_fourierMultiplierCLM_eq_and_norm_le σ f₁).choose_spec.1
                (exists_fourierMultiplierCLM_eq_and_norm_le σ f₂).choose_spec.1
          _ = (((exists_fourierMultiplierCLM_eq_and_norm_le σ f₁).choose +
                (exists_fourierMultiplierCLM_eq_and_norm_le σ f₂).choose :
                  Lp F p (volume : Measure E)) : 𝓢'(E, F)) :=
              (Lp.toTemperedDistribution_add _ _).symm
      map_smul' := fun c f ↦ lp_eq_of_distr_eq <| by
        rw [RingHom.id_apply]
        calc (((exists_fourierMultiplierCLM_eq_and_norm_le σ (c • f)).choose :
                Lp F p (volume : Measure E)) : 𝓢'(E, F))
            = fourierMultiplierCLM F (σ : E → ℂ) ((c • f : Lp F p volume) : 𝓢'(E, F)) :=
              (exists_fourierMultiplierCLM_eq_and_norm_le σ (c • f)).choose_spec.1.symm
          _ = c • fourierMultiplierCLM F (σ : E → ℂ) (f : 𝓢'(E, F)) := by
              rw [Lp.toTemperedDistribution_smul, map_smul]
          _ = c • ((exists_fourierMultiplierCLM_eq_and_norm_le σ f).choose : 𝓢'(E, F)) :=
              congrArg (c • ·) (exists_fourierMultiplierCLM_eq_and_norm_le σ f).choose_spec.1
          _ = ((c • (exists_fourierMultiplierCLM_eq_and_norm_le σ f).choose :
                Lp F p (volume : Measure E)) : 𝓢'(E, F)) :=
              (Lp.toTemperedDistribution_smul _ _).symm }
    (∫ x : E, ‖𝓕⁻ (σ : E → ℂ) x‖) fun f ↦
      (exists_fourierMultiplierCLM_eq_and_norm_le σ f).choose_spec.2

private theorem coe_schwartzMultiplierLp [NormedSpace ℂ F] [CompleteSpace F] (σ : 𝓢(E, ℂ))
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (f : Lp F p (volume : Measure E)) :
    (schwartzMultiplierLp σ p f : 𝓢'(E, F)) = fourierMultiplierCLM F (σ : E → ℂ) (f : 𝓢'(E, F)) :=
  (exists_fourierMultiplierCLM_eq_and_norm_le σ f).choose_spec.1.symm

/-- The `j`-th homogeneous Littlewood–Paley block `\dot{Δ}_j u ∈ L^p(E; F)` of
`u : HomSobolevLpSpace F φ s p`. -/
def HomSobolevLpSpace.block [NormedSpace ℂ F] [CompleteSpace F] {φ : ContDiffBump (0 : E)} {s : ℝ}
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (u : HomSobolevLpSpace F φ s p) (j : ℤ) :
    Lp F p (volume : Measure E) :=
  schwartzMultiplierLp (homRieszBlockSymbol φ (-s) j) p u.toLp

/-- Compatibility of `HomSobolevLpSpace.block` with `homLittlewoodPaleyBlock` in `𝓢'(E, F)`. -/
@[simp, grind =]
theorem HomSobolevLpSpace.coe_block [NormedSpace ℂ F] [CompleteSpace F] {φ : ContDiffBump (0 : E)}
    {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (u : HomSobolevLpSpace F φ s p) (j : ℤ) :
    (u.block j : 𝓢'(E, F)) = homLittlewoodPaleyBlock F φ j u.toDistr := by
  rw [HomSobolevLpSpace.block, coe_schwartzMultiplierLp, ← homRieszBlock_apply,
    homLittlewoodPaleyBlock_eq_homRieszBlock_neg (u.homLittlewoodPaleyBlock_toLp j)]

variable [InnerProductSpace ℂ F] [CompleteSpace F]

private theorem schwartzMultiplierLp_ae_l2 (σ : 𝓢(E, ℂ)) {p : ℝ≥0∞} [Fact (1 ≤ p)] (ψ : 𝓢(E, F)) :
    (schwartzMultiplierLp σ p (ψ.toLp p volume) : E → F) =ᵐ[volume]
      Lp.fourierMultiplierCLM F (σ.toLp ∞ volume) (ψ.toLp 2 volume) := by
  have hp_eq : schwartzMultiplierLp σ p (ψ.toLp p volume) =
      (SchwartzMap.fourierMultiplierCLM F (σ : E → ℂ) ψ).toLp p volume := lp_eq_of_distr_eq <| by
    rw [coe_schwartzMultiplierLp, Lp.toTemperedDistribution_toLp_eq,
      Lp.toTemperedDistribution_toLp_eq,
      fourierMultiplierCLM_toTemperedDistributionCLM_eq σ.hasTemperateGrowth ψ]
  have h2_eq : Lp.fourierMultiplierCLM F (σ.toLp ∞ volume) (ψ.toLp 2 volume) =
      (SchwartzMap.fourierMultiplierCLM F (σ : E → ℂ) ψ).toLp 2 volume :=
    SchwartzMap.toLp_fourierMultiplierCLM_eq σ.hasTemperateGrowth (σ.memLp ∞ volume) ψ
  rw [hp_eq, h2_eq]
  exact (SchwartzMap.coeFn_toLp _ p volume).trans (SchwartzMap.coeFn_toLp _ 2 volume).symm

private theorem exists_homRiesz_residue_mult [Nontrivial E] (φ : ContDiffBump (0 : E)) (s : ℝ)
    {p : ℝ≥0∞} (hp1 : 1 < p) (hptop : p ≠ ∞) :
    ∃ (M : ℕ) (_ : 0 < M) (mLp : Fin M → Lp ℂ ∞ (volume : Measure E)) (C : ℝ≥0),
      (∀ (r : Fin M) (G : Lp (lp (fun _ : ℤ ↦ F) 2) 2 (volume : Measure E)),
        eLpNorm (Lp.fourierMultiplierCLM (lp (fun _ : ℤ ↦ F) 2) (mLp r) G) p volume ≤
          C * eLpNorm G p volume) ∧
      (∀ (r : Fin M) (j : ℤ), j % (M : ℤ) = (r : ℤ) →
        (mLp r • (homLPSym φ j).toLp ∞ volume : Lp ℂ ∞ (volume : Measure E)) =
          (homRieszWeightSym φ (-s) 0 j).toLp ∞ volume ∧
        (mLp r • (homRieszWeightSym φ s 0 j).toLp ∞ volume : Lp ℂ ∞ (volume : Measure E)) =
          (homLPSym φ j).toLp ∞ volume) := by
  obtain ⟨L, hL_zero⟩ := φ.exists_littlewoodPaley_mul_eq_zero φ
  have hL_sum (j : ℤ) (ξ : E) :
      homEnlargedBump φ L j ξ * φ.littlewoodPaley j ξ = φ.littlewoodPaley j ξ := by
    rw [homEnlargedBump, Finset.sum_mul]
    rcases eq_or_ne ξ 0 with rfl | hξ
    · simp
    · have hsum := (φ.hasSum_littlewoodPaley hξ).mul_right (φ.littlewoodPaley j ξ)
      rw [one_mul] at hsum
      have hzero : ∀ k ∉ Finset.Icc (j - (L : ℤ)) (j + (L : ℤ)),
          φ.littlewoodPaley k ξ * φ.littlewoodPaley j ξ = 0 := fun k hk ↦ by
        rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hk
        rcases hk with hk | hk
        · exact hL_zero k j (by omega) ξ
        · rw [mul_comm]; exact hL_zero j k (by omega) ξ
      exact (hasSum_sum_of_ne_finset_zero hzero).unique hsum
  obtain ⟨n₀, hn₀⟩ := pow_unbounded_of_one_lt (φ.rOut / φ.rIn) (one_lt_two (α := ℝ))
  have hn₀' : φ.rOut < (2 : ℝ) ^ n₀ * φ.rIn := (div_lt_iff₀ φ.rIn_pos).1 hn₀
  let M : ℕ := 2 * L + n₀ + 3
  have hM : 0 < M := by omega
  let a : ℤ → 𝓢(E, ℂ) := homRieszWeightSym φ (-s) L
  set R : ℝ := (2 : ℝ) ^ L * φ.rOut
  set rlo : ℝ := (2 : ℝ) ^ (-(L : ℤ) - 1) * φ.rIn
  have ha_sub (j : ℤ) : tsupport (a j : E → ℂ) ⊆ tsupport (homEnlargedBump φ L j) :=
    closure_mono fun ξ hξ h0 ↦ hξ (by simp [a, homRieszWeightSym_apply, h0])
  have ha_hi (j : ℤ) (ξ : E) (hξ : ξ ∈ tsupport (a j : E → ℂ)) : ‖ξ‖ ≤ R * (2 : ℝ) ^ j := by
    have hle := (tsupport_homEnlargedBump_subset φ L j (ha_sub j hξ)).2
    rw [zpow_add₀ (two_ne_zero (α := ℝ)), zpow_natCast] at hle
    simpa [R, mul_comm, mul_left_comm, mul_assoc] using hle
  have ha_lo (j : ℤ) (ξ : E) (hξ : ξ ∈ tsupport (a j : E → ℂ)) : rlo * (2 : ℝ) ^ j ≤ ‖ξ‖ := by
    have hge := (tsupport_homEnlargedBump_subset φ L j (ha_sub j hξ)).1
    have hr : rlo * (2 : ℝ) ^ j = (2 : ℝ) ^ (j - (L : ℤ) - 1) * φ.rIn := by
      simp only [rlo]; rw [mul_right_comm, ← zpow_add₀ (two_ne_zero (α := ℝ))]; congr 2; omega
    rwa [hr]
  obtain ⟨mLp, C_MH, hm_ae, hm_bd⟩ := exists_mihlin_residue_lp (F := lp (fun _ : ℤ ↦ F) 2)
    hp1 hptop M a (mul_pos (zpow_pos two_pos _) φ.rIn_pos) (mul_pos (by positivity) φ.rOut_pos)
    0 ha_hi (fun j _ ↦ ha_lo j) (fun j₁ j₂ hgap ↦ Set.disjoint_left.2 fun ξ h₁ h₂ ↦ by
      linarith [ha_hi j₁ ξ h₁, ha_lo j₂ ξ h₂, dyadic_disjoint_lt φ hn₀' hgap])
    fun k _ ↦ ⟨SchwartzMap.seminorm ℝ 0 k (a 0), apply_nonneg _ _, fun j ξ ↦ by
      have hfun : (a j : E → ℂ) = fun y ↦ (a 0 : E → ℂ) (((2 : ℝ) ^ j)⁻¹ • y) :=
        funext (homRieszWeightSym_apply_eq_zero φ (-s) L j)
      rw [hfun, iteratedFDeriv_comp_const_smul (((2 : ℝ) ^ j)⁻¹) ((a 0).smooth k), norm_smul,
        norm_pow, Real.norm_of_nonneg (inv_nonneg.2 (zpow_nonneg zero_le_two j)), inv_pow,
        ← div_eq_inv_mul]
      exact div_le_div_of_nonneg_right
        (by simpa only [pow_zero, one_mul] using SchwartzMap.le_seminorm ℝ 0 k (a 0) _)
        (by positivity)⟩
  refine ⟨M, hM, mLp, C_MH, hm_bd, fun r j₀ hrj ↦ lpSMul_pair_of_mul_eq (hm_ae r)
    (ρ := fun ξ ↦ (2 : ℝ) ^ (-s * j₀) * (2 * Real.pi * ‖ξ‖) ^ s)
    (fun ξ ↦ by
      simp only [homRieszWeightSym_apply, homLPSym_apply, homEnlargedBump, Nat.cast_zero, sub_zero,
        add_zero, Finset.Icc_self, Finset.sum_singleton, ← Complex.ofReal_mul]
      congr 1; ring)
    (fun ξ ↦ by
      simp only [homRieszWeightSym_apply, homLPSym_apply, homEnlargedBump, Nat.cast_zero, sub_zero,
        add_zero, Finset.Icc_self, Finset.sum_singleton, neg_neg, ← Complex.ofReal_inv,
        ← Complex.ofReal_mul]
      congr 1; rw [mul_inv, ← Real.rpow_neg zero_le_two, neg_mul, neg_neg,
        ← Real.rpow_neg (by positivity)]; ring)
    (fun ξ hξ ↦ by
      have hne : ξ ≠ 0 := fun h0 ↦ hξ <| by
        rw [homLPSym_apply, h0, φ.littlewoodPaley_eq_zero_of_norm_le
          (by simpa using mul_nonneg (zpow_nonneg zero_le_two _) φ.rIn_pos.le), Complex.ofReal_zero]
      exact mul_ne_zero (by positivity) (Real.rpow_pos_of_pos
        (mul_pos (by positivity) (norm_pos_iff.2 hne)) s).ne')
    fun ξ ↦ ?_⟩
  rw [homLPSym_apply, ← tsum_mul_right,
    tsum_eq_single j₀ fun j hne ↦ by
      by_cases hj : j % (M : ℤ) = (r : ℤ)
      · simp only [hj, ↓reduceIte, a, homRieszWeightSym_apply, ← Complex.ofReal_mul]
        suffices homEnlargedBump φ L j ξ * φ.littlewoodPaley j₀ ξ = 0 by
          rw [Complex.ofReal_eq_zero, mul_assoc, mul_assoc, this, mul_zero, mul_zero]
        rw [homEnlargedBump, Finset.sum_mul]
        refine Finset.sum_eq_zero fun k hk ↦ ?_
        have hk' := Finset.mem_Icc.1 hk
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have := add_le_of_lt_of_emod_eq hlt (hj.trans hrj.symm); exact hL_zero k j₀ (by omega) ξ
        · have := add_le_of_lt_of_emod_eq hgt (hrj.trans hj.symm)
          rw [mul_comm]; exact hL_zero j₀ k (by omega) ξ
      · simp [hj]]
  simp only [hrj, ↓reduceIte, a, homRieszWeightSym_apply, ← Complex.ofReal_mul]
  congr 1; rw [mul_assoc, mul_assoc, hL_sum j₀ ξ, show homEnlargedBump φ 0 j₀ ξ =
    φ.littlewoodPaley j₀ ξ by simp [homEnlargedBump]]

private theorem exists_homRiesz_square_bounds_lp [Nontrivial E] (φ : ContDiffBump (0 : E)) (s : ℝ)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp1 : 1 < p) (hptop : p ≠ ∞) :
    ∃ C₁ C₂ : ℝ≥0, ∀ g : Lp F p (volume : Measure E),
      eLpNorm (fun x ↦ (∑' j : ℤ,
        ‖schwartzMultiplierLp (homRieszWeightSym φ (-s) 0 j) p g x‖ₑ ^ 2) ^ (2⁻¹ : ℝ)) p volume ≤
          C₁ * eLpNorm g p volume ∧
      eLpNorm g p volume ≤ C₂ * eLpNorm (fun x ↦ (∑' j : ℤ,
        ‖schwartzMultiplierLp (homRieszWeightSym φ (-s) 0 j) p g x‖ₑ ^ 2) ^ (2⁻¹ : ℝ)) p
        volume := by
  obtain ⟨M₁, hM₁, m₁, Cm₁, hm₁_bd, hm₁_eq⟩ := exists_homRiesz_residue_mult (F := F) φ s hp1 hptop
  obtain ⟨M₂, hM₂, m₂, Cm₂, hm₂_bd, hm₂_eq⟩ :=
    exists_homRiesz_residue_mult (F := F) φ (-s) hp1 hptop
  obtain ⟨C_LP, hC_LP⟩ := exists_eLpNorm_homSquareFunction_le (E := E) (F := F) φ hp1 hptop
  obtain ⟨C_LP', hC_LP'⟩ := exists_eLpNorm_le_homSquareFunction (E := E) (F := F) φ hp1 hptop
  let T : ℤ → Lp F p (volume : Measure E) →L[ℂ] Lp F p (volume : Measure E) :=
    fun j ↦ schwartzMultiplierLp (homRieszWeightSym φ (-s) 0 j) p
  let I : ℕ → Finset ℤ := fun n ↦ Finset.Icc (-(n : ℤ)) n
  have hImono : Monotone I := fun _ _ h ↦ Finset.Icc_subset_Icc (by omega) (by omega)
  have hIcov (j : ℤ) : ∃ n : ℕ, j ∈ I n := ⟨j.natAbs, Finset.mem_Icc.2 (by omega)⟩
  set C₁ : ℝ≥0 := M₁ * Cm₁ * C_LP
  set C₂ : ℝ≥0 := C_LP' * (M₂ * Cm₂)
  have hschwartz (ψ : 𝓢(E, F)) :
      eLpNorm (fun x ↦ (∑' j : ℤ, ‖T j (ψ.toLp p volume) x‖ₑ ^ 2) ^ (2⁻¹ : ℝ)) p volume ≤
        C₁ * eLpNorm (ψ.toLp p volume) p volume ∧
      eLpNorm (ψ.toLp p volume) p volume ≤ C₂ *
        eLpNorm (fun x ↦ (∑' j : ℤ, ‖T j (ψ.toLp p volume) x‖ₑ ^ 2) ^ (2⁻¹ : ℝ)) p volume := by
    have hΔ_eq (j : ℤ) : homLittlewoodPaleyBlockLp F φ j p (ψ.toLp p volume) =
        schwartzMultiplierLp (homLPSym φ j) p (ψ.toLp p volume) := lp_eq_of_distr_eq <| by
      rw [toTemperedDistribution_homLittlewoodPaleyBlockLp, coe_schwartzMultiplierLp,
        homLittlewoodPaleyBlock_apply]
      congr 2
    have hST_eq : eLpNorm (fun x ↦ (∑' j : ℤ, ‖T j (ψ.toLp p volume) x‖ₑ ^ 2) ^ (2⁻¹ : ℝ)) p
          volume = eLpNorm (fun x ↦ (∑' j : ℤ,
        ‖Lp.fourierMultiplierCLM F ((homRieszWeightSym φ (-s) 0 j).toLp ∞ volume)
          (ψ.toLp 2 volume) x‖ₑ ^ 2) ^ (2⁻¹ : ℝ)) p volume :=
      eLpNorm_congr_ae <| (ae_all_iff.2 fun j ↦ schwartzMultiplierLp_ae_l2 _ ψ).mono fun x hx ↦
        congrArg (· ^ (2⁻¹ : ℝ)) (tsum_congr fun j ↦ by rw [hx j])
    have hSΔ_eq : eLpNorm (fun x ↦ (∑' j : ℤ,
          ‖homLittlewoodPaleyBlockLp F φ j p (ψ.toLp p volume) x‖ₑ ^ 2) ^ (1 / 2 : ℝ)) p volume =
        eLpNorm (fun x ↦ (∑' j : ℤ,
          ‖Lp.fourierMultiplierCLM F ((homLPSym φ j).toLp ∞ volume)
            (ψ.toLp 2 volume) x‖ₑ ^ 2) ^ (2⁻¹ : ℝ)) p volume :=
      eLpNorm_congr_ae <| (ae_all_iff.2 fun j ↦ hΔ_eq j ▸ schwartzMultiplierLp_ae_l2 _ ψ).mono
        fun x hx ↦ by
          simp only [one_div]; exact congrArg (· ^ (2⁻¹ : ℝ)) (tsum_congr fun j ↦ by rw [hx j])
    rw [hST_eq]
    constructor
    · have h1 := eLpNorm_square_le_of_mihlin_residue hp1.le I hImono hIcov m₁ hm₁_bd
        (fun j ↦ Lp.fourierMultiplierCLM F ((homRieszWeightSym φ (-s) 0 j).toLp ∞ volume)
          (ψ.toLp 2 volume))
        (fun j ↦ Lp.fourierMultiplierCLM F ((homLPSym φ j).toLp ∞ volume) (ψ.toLp 2 volume))
        (intModFin hM₁) fun j ↦ by
          rw [Lp.fourierMultiplierCLM_fourierMultiplierCLM_apply,
            (hm₁_eq (intModFin hM₁ j) j (coe_intModFin hM₁ j).symm).1]
      exact (h1.trans (mul_le_mul_right (hSΔ_eq ▸ hC_LP (ψ.toLp p volume)) _)).trans_eq
        (by simp only [C₁]; push_cast; ring)
    · have h2 := eLpNorm_square_le_of_mihlin_residue hp1.le I hImono hIcov m₂ hm₂_bd
        (fun j ↦ Lp.fourierMultiplierCLM F ((homLPSym φ j).toLp ∞ volume) (ψ.toLp 2 volume))
        (fun j ↦ Lp.fourierMultiplierCLM F ((homRieszWeightSym φ (-s) 0 j).toLp ∞ volume)
          (ψ.toLp 2 volume))
        (intModFin hM₂) fun j ↦ by
          rw [Lp.fourierMultiplierCLM_fourierMultiplierCLM_apply,
            (hm₂_eq (intModFin hM₂ j) j (coe_intModFin hM₂ j).symm).2]
      exact ((hC_LP' (ψ.toLp p volume)).trans
        (mul_le_mul_right (hSΔ_eq.trans_le h2) _)).trans_eq (by simp only [C₂]; push_cast; ring)
  have hfwd (g : Lp F p (volume : Measure E)) :
      eLpNorm (fun x ↦ (∑' j : ℤ, ‖T j g x‖ₑ ^ 2) ^ (2⁻¹ : ℝ)) p volume ≤
        C₁ * eLpNorm g p volume := by
    rw [eLpNorm_tsum_sq_eq_iSup I hImono hIcov (fun j ↦ T j g)]
    refine iSup_le fun N ↦ ?_
    let SN : {j // j ∈ I N} → Lp F p (volume : Measure E) →L[ℂ] Lp F p (volume : Measure E) :=
      fun j ↦ T j.1
    have hsum_eq (u : Lp F p (volume : Measure E)) (x : E) :
        (∑ j ∈ I N, ‖T j u x‖ₑ ^ 2) ^ (2⁻¹ : ℝ) =
          (∑' j : {j // j ∈ I N}, ‖SN j u x‖ₑ ^ 2) ^ (2⁻¹ : ℝ) := by
      rw [tsum_fintype, Finset.univ_eq_attach, ← Finset.sum_attach (I N)]
    have hbdN (u : Lp F p (volume : Measure E)) :
        eLpNorm (fun x ↦ (∑' j : {j // j ∈ I N}, ‖SN j u x‖ₑ ^ 2) ^ (2⁻¹ : ℝ)) p volume ≤
          ENNReal.ofReal (∑ j ∈ I N, ‖T j‖) * eLpNorm u p volume := by
      simp_rw [← hsum_eq]
      have hpt (x : E) : (∑ j ∈ I N, ‖T j u x‖ₑ ^ 2) ^ (2⁻¹ : ℝ) ≤ ∑ j ∈ I N, ‖T j u x‖ₑ :=
        (ennreal_sum_rpow_half_le_sum _ _).trans_eq <| Finset.sum_congr rfl fun j _ ↦ by
          rw [← ENNReal.rpow_two, ← ENNReal.rpow_mul, mul_inv_cancel₀ two_ne_zero, ENNReal.rpow_one]
      calc eLpNorm (fun x ↦ (∑ j ∈ I N, ‖T j u x‖ₑ ^ 2) ^ (2⁻¹ : ℝ)) p volume
          ≤ ∑ j ∈ I N, eLpNorm (fun x ↦ ‖T j u x‖ₑ) p volume :=
            (eLpNorm_mono_eNorm ((Finset.aemeasurable_fun_sum _ fun _ _ ↦
              (Lp.aestronglyMeasurable _).eNorm.pow_const 2).pow_const _).aestronglyMeasurable
              fun x ↦ by rw [eNorm_eq_self, eNorm_eq_self, Finset.sum_apply]; exact hpt x).trans
              (eLpNorm_sum_le Fact.out)
        _ ≤ ∑ j ∈ I N, ENNReal.ofReal ‖T j‖ * eLpNorm u p volume :=
            Finset.sum_le_sum fun j _ ↦ by
              rw [eLpNorm_eNorm _ (Lp.aestronglyMeasurable _), ← Lp.eNorm_def, ← Lp.eNorm_def,
                ← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg (T j))]
              exact ENNReal.ofReal_le_ofReal (ContinuousLinearMap.le_opNorm (T j) u)
        _ = ENNReal.ofReal (∑ j ∈ I N, ‖T j‖) * eLpNorm u p volume := by
            rw [← Finset.sum_mul, ENNReal.ofReal_sum_of_nonneg fun j _ ↦ norm_nonneg (T j)]
    have hcont := continuous_eLpNorm_tsum_sq SN (Finset.sum_nonneg fun j _ ↦ norm_nonneg (T j)) hbdN
    have hfinN : eLpNorm (fun x ↦ (∑' j : {j // j ∈ I N}, ‖SN j g x‖ₑ ^ 2) ^ (2⁻¹ : ℝ)) p volume ≠
        ∞ := ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.eLpNorm_lt_top g).ne)
      (hbdN g)
    have hle : (eLpNorm (fun x ↦ (∑' j : {j // j ∈ I N}, ‖SN j g x‖ₑ ^ 2) ^ (2⁻¹ : ℝ)) p
        volume).toReal ≤ C₁ * ‖g‖ :=
      DenseRange.induction_on (SchwartzMap.denseRange_toLpCLM (E := E) (F := F) hptop) g
        (isClosed_le hcont (continuous_const.mul continuous_norm)) fun ψ ↦ by
          simp only [SchwartzMap.toLpCLM_apply, Lp.norm_def, ← hsum_eq]
          have hmono : eLpNorm (fun x ↦ (∑ j ∈ I N, ‖T j (ψ.toLp p volume) x‖ₑ ^ 2) ^ (2⁻¹ : ℝ)) p
              volume ≤ eLpNorm (fun x ↦ (∑' j : ℤ, ‖T j (ψ.toLp p volume) x‖ₑ ^ 2) ^ (2⁻¹ : ℝ)) p
              volume :=
            eLpNorm_mono_eNorm ((Finset.aemeasurable_fun_sum _ fun _ _ ↦
              (Lp.aestronglyMeasurable _).eNorm.pow_const 2).pow_const _).aestronglyMeasurable
              fun x ↦ by
                rw [eNorm_eq_self, eNorm_eq_self]
                exact ENNReal.rpow_le_rpow (sum_le_tsum _) (by norm_num)
          exact (ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top
            (Lp.eLpNorm_lt_top _).ne) (hmono.trans (hschwartz ψ).1)).trans_eq
            (by rw [ENNReal.toReal_mul, ENNReal.coe_toReal])
    simp_rw [hsum_eq g]
    rw [← ENNReal.ofReal_toReal hfinN, ← ENNReal.ofReal_toReal (Lp.eLpNorm_lt_top g).ne,
      ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul C₁.coe_nonneg]
    exact ENNReal.ofReal_le_ofReal hle
  refine ⟨C₁, C₂, fun g ↦ ⟨hfwd g, ?_⟩⟩
  have hcont := continuous_eLpNorm_tsum_sq T C₁.coe_nonneg fun u ↦ by
    simpa only [ENNReal.ofReal_coe_nnreal] using hfwd u
  have hfin (u : Lp F p (volume : Measure E)) :
      eLpNorm (fun x ↦ (∑' j : ℤ, ‖T j u x‖ₑ ^ 2) ^ (2⁻¹ : ℝ)) p volume ≠ ∞ :=
    ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top (Lp.eLpNorm_lt_top u).ne) (hfwd u)
  have hlow : ‖g‖ ≤ C₂ * (eLpNorm (fun x ↦ (∑' j : ℤ, ‖T j g x‖ₑ ^ 2) ^ (2⁻¹ : ℝ)) p
      volume).toReal :=
    DenseRange.induction_on (SchwartzMap.denseRange_toLpCLM (E := E) (F := F) hptop) g
      (isClosed_le continuous_norm (continuous_const.mul hcont)) fun ψ ↦ by
        simp only [SchwartzMap.toLpCLM_apply, Lp.norm_def]
        exact (ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top (hfin _))
          (hschwartz ψ).2).trans_eq (by rw [ENNReal.toReal_mul, ENNReal.coe_toReal])
  rw [← ENNReal.ofReal_toReal (Lp.eLpNorm_lt_top g).ne, ← ENNReal.ofReal_toReal (hfin g),
    ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul C₂.coe_nonneg]
  exact ENNReal.ofReal_le_ofReal hlow

/-- **Homogeneous Littlewood–Paley square-function characterization of `\dot{H}^{s, p}_φ(E; F)`:**
for `[Nontrivial E]`, `1 < p < ∞`, `s : ℝ`, and complex Hilbert `F`, there exist `0 < c ≤ C` such
that `c * ‖u‖ ≤ ‖(∑' j : ℤ, 2^{2 s j} ‖\dot{Δ}_j u‖²)^{1/2}‖_{L^p} ≤ C * ‖u‖` for all
`u : HomSobolevLpSpace F φ s p`. -/
theorem exists_homSobolevLp_squareFunction_equiv [Nontrivial E] (φ : ContDiffBump (0 : E)) (s : ℝ)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp1 : 1 < p) (hptop : p ≠ ∞) :
    ∃ c C : ℝ, 0 < c ∧ c ≤ C ∧ ∀ u : HomSobolevLpSpace F φ s p,
      c * ‖u‖ ≤ (eLpNorm (fun x ↦ (∑' j : ℤ,
        (2 : ℝ≥0∞) ^ (2 * s * j) * ‖u.block j x‖ₑ ^ 2) ^ (1 / 2 : ℝ)) p volume).toReal ∧
      (eLpNorm (fun x ↦ (∑' j : ℤ,
        (2 : ℝ≥0∞) ^ (2 * s * j) * ‖u.block j x‖ₑ ^ 2) ^ (1 / 2 : ℝ)) p volume).toReal ≤
          C * ‖u‖ := by
  obtain ⟨C₁, C₂, hC⟩ := exists_homRiesz_square_bounds_lp (E := E) (F := F) φ s hp1 hptop
  set C : ℝ := max (C₁ : ℝ) 1
  set c : ℝ := 1 / max (C₂ : ℝ) 1
  refine ⟨c, C, by positivity, ((div_le_one (by positivity)).2 (le_max_right _ _)).trans
    (le_max_right _ _), fun u ↦ ?_⟩
  have hwt (j : ℤ) : schwartzMultiplierLp (homRieszWeightSym φ (-s) 0 j) p u.toLp =
      (((2 : ℝ) ^ (s * j) : ℝ) : ℂ) • u.block j := lp_eq_of_distr_eq <| by
    rw [coe_schwartzMultiplierLp, Lp.toTemperedDistribution_smul, HomSobolevLpSpace.block,
      coe_schwartzMultiplierLp, ← smul_apply, ← fourierMultiplierCLM_smul
        (hasTemperateGrowth_homRieszBlockSymbol φ (-s) j)]
    congr 2; ext ξ
    simp [homRieszWeightSym_apply, homEnlargedBump, homRieszBlockSymbol_apply]
  have hsq : eLpNorm (fun x ↦ (∑' j : ℤ,
        (2 : ℝ≥0∞) ^ (2 * s * j) * ‖u.block j x‖ₑ ^ 2) ^ (1 / 2 : ℝ)) p volume =
      eLpNorm (fun x ↦ (∑' j : ℤ,
        ‖schwartzMultiplierLp (homRieszWeightSym φ (-s) 0 j) p u.toLp x‖ₑ ^ 2) ^ (2⁻¹ : ℝ)) p
        volume := by
    refine eLpNorm_congr_ae <| (ae_all_iff.2 fun j : ℤ ↦
      (hwt j ▸ Lp.coeFn_smul (((2 : ℝ) ^ (s * j) : ℝ) : ℂ) (u.block j))).mono fun x hx ↦ ?_
    simp only [one_div]; congr 1; refine tsum_congr fun j ↦ ?_
    rw [hx j, Pi.smul_apply, eNorm_smul, mul_pow,
      show ‖(((2 : ℝ) ^ (s * j) : ℝ) : ℂ)‖ₑ = (2 : ℝ≥0∞) ^ (s * j) by
        rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg (by positivity),
          ← ENNReal.ofReal_rpow_of_pos two_pos, ENNReal.ofReal_ofNat],
      show ((2 : ℝ≥0∞) ^ (s * (j : ℝ))) ^ 2 = (2 : ℝ≥0∞) ^ (2 * s * j) by
        rw [← ENNReal.rpow_two, ← ENNReal.rpow_mul, show s * (j : ℝ) * 2 = 2 * s * j by ring]]
  obtain ⟨h1, h2⟩ := hC u.toLp
  have hfin : eLpNorm (fun x ↦ (∑' j : ℤ,
      ‖schwartzMultiplierLp (homRieszWeightSym φ (-s) 0 j) p u.toLp x‖ₑ ^ 2) ^ (2⁻¹ : ℝ)) p
      volume ≠ ∞ :=
    ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top (Lp.eLpNorm_lt_top _).ne) h1
  rw [hsq]
  have h1r : (eLpNorm (fun x ↦ (∑' j : ℤ,
      ‖schwartzMultiplierLp (homRieszWeightSym φ (-s) 0 j) p u.toLp x‖ₑ ^ 2) ^ (2⁻¹ : ℝ)) p
      volume).toReal ≤ (C₁ : ℝ) * ‖u‖ :=
    (ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top (Lp.eLpNorm_lt_top _).ne)
      h1).trans_eq (by rw [ENNReal.toReal_mul, ENNReal.coe_toReal, ← Lp.norm_def]; rfl)
  have h2r : ‖u‖ ≤ (C₂ : ℝ) * (eLpNorm (fun x ↦ (∑' j : ℤ,
      ‖schwartzMultiplierLp (homRieszWeightSym φ (-s) 0 j) p u.toLp x‖ₑ ^ 2) ^ (2⁻¹ : ℝ)) p
      volume).toReal :=
    (ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top hfin) h2).trans_eq
      (by rw [ENNReal.toReal_mul, ENNReal.coe_toReal])
  refine ⟨?_, h1r.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg u))⟩
  rw [show c = (max (C₂ : ℝ) 1)⁻¹ by simp [c], inv_mul_le_iff₀ (by positivity)]
  exact h2r.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) ENNReal.toReal_nonneg)

/-- Unbundled form of `exists_homSobolevLp_squareFunction_equiv` for any `u : 𝓢'(E, F)` satisfying
`u.MemHomSobolevLp φ s p` with `L^p` homogeneous blocks `f : ℤ → Lp F p volume`. -/
theorem exists_memHomSobolevLp_squareFunction_equiv [Nontrivial E] (φ : ContDiffBump (0 : E))
    (s : ℝ) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp1 : 1 < p) (hptop : p ≠ ∞) :
    ∃ c C : ℝ, 0 < c ∧ c ≤ C ∧ ∀ (u : 𝓢'(E, F)), u.MemHomSobolevLp φ s p →
      ∀ (f : ℤ → Lp F p (volume : Measure E)), (∀ j : ℤ, homLittlewoodPaleyBlock F φ j u = f j) →
        c * homSobolevLpSeminorm φ s p u ≤ (eLpNorm (fun x ↦ (∑' j : ℤ,
          (2 : ℝ≥0∞) ^ (2 * s * j) * ‖f j x‖ₑ ^ 2) ^ (1 / 2 : ℝ)) p volume).toReal ∧
        (eLpNorm (fun x ↦ (∑' j : ℤ,
          (2 : ℝ≥0∞) ^ (2 * s * j) * ‖f j x‖ₑ ^ 2) ^ (1 / 2 : ℝ)) p volume).toReal ≤
            C * homSobolevLpSeminorm φ s p u := by
  obtain ⟨c, C, hc, hcC, h⟩ := exists_homSobolevLp_squareFunction_equiv (E := E) (F := F) φ s hp1
    hptop
  refine ⟨c, C, hc, hcC, fun u hu f hf ↦ ?_⟩
  let u' : HomSobolevLpSpace F φ s p :=
    ⟨u, hu.1, hu.2.choose, hu.2.choose_spec.1, hu.2.choose_spec.2⟩
  have hblk (j : ℤ) : u'.block j = f j := lp_eq_of_distr_eq ((u'.coe_block j).trans (hf j))
  have hsem : homSobolevLpSeminorm φ s p u = ‖u'‖ := u'.homSobolevLpSeminorm_toDistr
  rw [hsem]; simpa only [hblk] using h u'

variable (F) in
/-- **Zero-order comparison isomorphism (`\dot{H}^{0, p}_φ(E; F) ≃L[ℂ] F^0_{p, 2}(E; F)`):**
for `[Nontrivial E]`, `1 < p < ∞`, and complex Hilbert `F`, composing
`HomSobolevLpSpace.zeroOrderEquivLp` with the inverse of
`HarmonicAnalysis.TriebelLizorkinSpace.equivLpZero` identifies the two zero-order spaces
topologically while preserving underlying tempered distributions. -/
def HomSobolevLpSpace.equivTriebelLizorkinZero [Nontrivial E] (φ : ContDiffBump (0 : E))
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp1 : 1 < p) (hptop : p ≠ ∞) :
    HomSobolevLpSpace F φ 0 p ≃L[ℂ] TriebelLizorkinSpace F φ 0 p 2 :=
  (HomSobolevLpSpace.zeroOrderEquivLp F φ p hptop).toContinuousLinearEquiv.trans
    (TriebelLizorkinSpace.equivLpZero F φ p hp1 hptop).symm

/-- Definitional factorization of `HomSobolevLpSpace.equivTriebelLizorkinZero`. -/
theorem HomSobolevLpSpace.equivTriebelLizorkinZero_def [Nontrivial E]
    {φ : ContDiffBump (0 : E)} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp1 : 1 < p) (hptop : p ≠ ∞) :
    HomSobolevLpSpace.equivTriebelLizorkinZero F φ p hp1 hptop =
      (HomSobolevLpSpace.zeroOrderEquivLp F φ p hptop).toContinuousLinearEquiv.trans
        (TriebelLizorkinSpace.equivLpZero F φ p hp1 hptop).symm := by rfl

/-- `HomSobolevLpSpace.equivTriebelLizorkinZero` intertwines the two zero-order `L^p`
identifications `HomSobolevLpSpace.zeroOrderEquivLp` and `TriebelLizorkinSpace.equivLpZero`. -/
theorem HomSobolevLpSpace.equivTriebelLizorkinZero_trans_triebelEquivLpZero [Nontrivial E]
    {φ : ContDiffBump (0 : E)} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp1 : 1 < p) (hptop : p ≠ ∞) :
    (HomSobolevLpSpace.equivTriebelLizorkinZero F φ p hp1 hptop).trans
      (TriebelLizorkinSpace.equivLpZero F φ p hp1 hptop) =
      (HomSobolevLpSpace.zeroOrderEquivLp F φ p hptop).toContinuousLinearEquiv := by
  ext u
  simp [HomSobolevLpSpace.equivTriebelLizorkinZero]

/-- Applying `TriebelLizorkinSpace.equivLpZero` after
`HomSobolevLpSpace.equivTriebelLizorkinZero` recovers `u.toLp`. -/
@[simp, grind =]
theorem HomSobolevLpSpace.triebelEquivLpZero_equivTriebelLizorkinZero [Nontrivial E]
    {φ : ContDiffBump (0 : E)} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp1 : 1 < p) (hptop : p ≠ ∞)
    (u : HomSobolevLpSpace F φ 0 p) :
    TriebelLizorkinSpace.equivLpZero F φ p hp1 hptop
      (HomSobolevLpSpace.equivTriebelLizorkinZero F φ p hp1 hptop u) = u.toLp := by
  simp [HomSobolevLpSpace.equivTriebelLizorkinZero]

/-- The `L^p` representative of `(HomSobolevLpSpace.equivTriebelLizorkinZero).symm v` is
`TriebelLizorkinSpace.equivLpZero F φ p hp1 hptop v`. -/
@[simp, grind =]
theorem HomSobolevLpSpace.toLp_equivTriebelLizorkinZero_symm [Nontrivial E]
    {φ : ContDiffBump (0 : E)} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp1 : 1 < p) (hptop : p ≠ ∞)
    (v : TriebelLizorkinSpace F φ 0 p 2) :
    ((HomSobolevLpSpace.equivTriebelLizorkinZero F φ p hp1 hptop).symm v).toLp =
      TriebelLizorkinSpace.equivLpZero F φ p hp1 hptop v := by
  simp [HomSobolevLpSpace.equivTriebelLizorkinZero]

/-- `HomSobolevLpSpace.equivTriebelLizorkinZero` preserves underlying tempered distributions. -/
@[simp, grind =]
theorem HomSobolevLpSpace.toDistr_equivTriebelLizorkinZero [Nontrivial E]
    {φ : ContDiffBump (0 : E)} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp1 : 1 < p) (hptop : p ≠ ∞)
    (u : HomSobolevLpSpace F φ 0 p) :
    (HomSobolevLpSpace.equivTriebelLizorkinZero F φ p hp1 hptop u).toDistr = u.toDistr := by
  simp [HomSobolevLpSpace.equivTriebelLizorkinZero]

/-- `(HomSobolevLpSpace.equivTriebelLizorkinZero).symm` preserves underlying tempered
distributions. -/
@[simp, grind =]
theorem HomSobolevLpSpace.toDistr_equivTriebelLizorkinZero_symm [Nontrivial E]
    {φ : ContDiffBump (0 : E)} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp1 : 1 < p) (hptop : p ≠ ∞)
    (v : TriebelLizorkinSpace F φ 0 p 2) :
    ((HomSobolevLpSpace.equivTriebelLizorkinZero F φ p hp1 hptop).symm v).toDistr =
      v.toDistr := by
  simp [HomSobolevLpSpace.equivTriebelLizorkinZero]

end HomSobolevSquareFunction

end TemperedDistribution

/-! ### 4. Simultaneous Non-Vacuity Witness -/

namespace HarmonicAnalysis.TriebelLizorkinSpace

/-- **Simultaneous non-vacuity witness:** for `[Nontrivial E]`, `φ : ContDiffBump (0 : E)`,
`s : ℝ`, and `1 < p < ∞`, there exists a nonzero frequency-localized Schwartz function `ψ`
representing elements of `F^s_{p, 2}(E; ℂ)`, `H^{s, p}(E, ℂ)`, and `\dot{H}^{s, p}_φ(E; ℂ)` all
with strictly positive norms. -/
theorem exists_nonzero_triebel_bessel_homSobolev {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [Nontrivial E] (φ : ContDiffBump (0 : E)) (s : ℝ) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp1 : 1 < p)
    (hptop : p ≠ ∞) :
    ∃ (ψ : 𝓢(E, ℂ)) (uF : TriebelLizorkinSpace ℂ φ s p 2) (uH : H^{s, p}(E, ℂ))
      (uDot : TemperedDistribution.HomSobolevLpSpace ℂ φ s p),
      uF.toDistr = (ψ : 𝓢'(E, ℂ)) ∧ uH.toDistr = (ψ : 𝓢'(E, ℂ)) ∧
      uDot.toDistr = (ψ : 𝓢'(E, ℂ)) ∧ 0 < ‖uF‖ ∧ 0 < ‖uH‖ ∧ 0 < ‖uDot‖ := by
  obtain ⟨e₀, he₀⟩ := exists_ne (0 : E)
  set e : E := ‖e₀‖⁻¹ • e₀
  have he : ‖e‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 he₀)]
  set ξ₀ : E := (2 * φ.rOut) • e
  let η : ContDiffBump ξ₀ :=
    ⟨φ.rOut / 2, φ.rOut, half_pos φ.rOut_pos, half_lt_self φ.rOut_pos⟩
  let σ : 𝓢(E, ℂ) := (η.hasCompactSupport.comp_left Complex.ofReal_zero).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp η.contDiff)
  have hη0 (y : E) (hy : y ∈ ball (0 : E) (φ.rOut / 2)) : η y = 0 := by
    by_contra hne
    have hmem : y ∈ ball ξ₀ η.rOut := by rwa [← η.support_eq]
    have hnorm : ‖ξ₀‖ = 2 * φ.rOut := by
      rw [norm_smul, he, mul_one, Real.norm_of_nonneg (mul_nonneg zero_le_two φ.rOut_pos.le)]
    have h1 := norm_sub_norm_le ξ₀ y
    have hlt1 := mem_ball_zero_iff.1 hy
    have hlt2 : ‖ξ₀ - y‖ < φ.rOut := by rwa [mem_ball, dist_comm, dist_eq_norm] at hmem
    linarith [φ.rOut_pos]
  let σs : 𝓢(E, ℂ) := (η.hasCompactSupport.mul_left.comp_left Complex.ofReal_zero).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp (TemperedDistribution.contDiff_rpow_mul_of_vanish_ball
      η.contDiff (half_pos φ.rOut_pos) hη0 s))
  let ψ : 𝓢(E, ℂ) := 𝓕⁻ σ
  let gS : 𝓢(E, ℂ) := 𝓕⁻ σs
  have hψ_ne : (ψ : 𝓢'(E, ℂ)) ≠ 0 := fun h0 ↦ by
    have hlp : ψ.toLp 2 (volume : Measure E) = 0 := TemperedDistribution.lp_eq_of_distr_eq <| by
      rw [Lp.toTemperedDistribution_toLp_eq, Lp.toTemperedDistribution_zero, h0]
    have hψ0 : ψ = 0 := by
      ext x
      exact congrFun (Measure.eq_of_ae_eq ((ψ.coeFn_toLp 2 volume).symm.trans
        (hlp ▸ Lp.coeFn_zero ℂ 2 volume)) ψ.continuous continuous_const) x
    have h2 : σ ξ₀ = 0 := by
      have := congrArg (fun f : 𝓢(E, ℂ) ↦ 𝓕 f ξ₀) hψ0
      rwa [show 𝓕 ψ = σ from FourierTransform.fourier_fourierInv_eq (E := 𝓢(E, ℂ)) (F := 𝓢(E, ℂ))
        σ, FourierTransform.fourier_zero, zero_apply] at this
    rw [show σ ξ₀ = (η ξ₀ : ℂ) from HasCompactSupport.toSchwartzMap_toFun _ _ ξ₀,
      η.one_of_mem_closedBall (mem_closedBall_self η.rIn_pos.le)] at h2
    exact one_ne_zero h2
  let uH : H^{s, p}(E, ℂ) := SchwartzMap.toBesselPotentialSpaceCLM s p ψ
  let uF : TriebelLizorkinSpace ℂ φ s p 2 := (equivBesselPotentialSpace ℂ φ s p hp1 hptop).symm uH
  let uDot : TemperedDistribution.HomSobolevLpSpace ℂ φ s p :=
    { toDistr := (ψ : 𝓢'(E, ℂ))
      isHomRealized := by
        rw [← Lp.toTemperedDistribution_toLp_eq (p := p) ψ]; exact IsHomRealized.of_lp hptop _
      toLp := gS.toLp p volume
      isHomRealized_toLp := IsHomRealized.of_lp hptop _
      homLittlewoodPaleyBlock_toLp := fun j ↦ by
        rw [Lp.toTemperedDistribution_toLp_eq, homLittlewoodPaleyBlock_apply, homRieszBlock_apply,
          fourierMultiplierCLM_toTemperedDistributionCLM_eq
            (φ.hasTemperateGrowth_ofReal_littlewoodPaley j) gS,
          fourierMultiplierCLM_toTemperedDistributionCLM_eq
            (hasTemperateGrowth_homRieszBlockSymbol φ s j) ψ]
        congr 1
        have hf : 𝓕 (SchwartzMap.fourierMultiplierCLM ℂ
            (fun ξ ↦ (φ.littlewoodPaley j ξ : ℂ)) gS) =
            𝓕 (SchwartzMap.fourierMultiplierCLM ℂ (homRieszBlockSymbol φ s j : E → ℂ) ψ) := by
          ext ξ
          simp only [SchwartzMap.fourierMultiplierCLM_apply]
          simp_rw [FourierTransform.fourier_fourierInv_eq (E := 𝓢(E, ℂ)) (F := 𝓢(E, ℂ))]
          rw [SchwartzMap.smulLeftCLM_apply_apply (φ.hasTemperateGrowth_ofReal_littlewoodPaley j),
            SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_homRieszBlockSymbol φ s j),
            show 𝓕 gS = σs from FourierTransform.fourier_fourierInv_eq (E := 𝓢(E, ℂ))
              (F := 𝓢(E, ℂ)) σs,
            show 𝓕 ψ = σ from FourierTransform.fourier_fourierInv_eq (E := 𝓢(E, ℂ))
              (F := 𝓢(E, ℂ)) σ]
          simp only [smul_eq_mul, homRieszBlockSymbol_apply,
            show σ ξ = (η ξ : ℂ) from HasCompactSupport.toSchwartzMap_toFun _ _ ξ,
            show σs ξ = (((2 * Real.pi * ‖ξ‖) ^ s * η ξ : ℝ) : ℂ) from
              HasCompactSupport.toSchwartzMap_toFun _ _ ξ, Complex.ofReal_mul]
          ring
        simpa only [FourierTransform.fourierInv_fourier_eq (E := 𝓢(E, ℂ)) (F := 𝓢(E, ℂ))] using
          congrArg (𝓕⁻ ·) hf }
  have huH : uH.toDistr = (ψ : 𝓢'(E, ℂ)) := SchwartzMap.toDistr_toBesselPotentialSpaceCLM ψ
  have huF : uF.toDistr = (ψ : 𝓢'(E, ℂ)) := by rw [toDistr_equivBesselPotentialSpace_symm, huH]
  refine ⟨ψ, uF, uH, uDot, huF, huH, rfl,
    norm_pos_iff.2 fun h0 ↦ hψ_ne (huF ▸ congrArg toDistr h0),
    norm_pos_iff.2 fun h0 ↦ hψ_ne (huH ▸ congrArg BesselPotentialSpace.toDistr h0),
    norm_pos_iff.2 fun h0 ↦ hψ_ne (congrArg TemperedDistribution.HomSobolevLpSpace.toDistr h0)⟩

end HarmonicAnalysis.TriebelLizorkinSpace
