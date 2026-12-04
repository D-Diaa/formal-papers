module

public import PaperLib.Analysis.ParadifferentialPropagation.BonyDecomposition

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Normed.Lp.lpSpace
import TauCeti.Analysis.Calculus.ContDiff.Convolution
import TauCeti.Analysis.Calculus.ParametricIntegral.Basic
import TauCeti.Analysis.Convolution.Young
import TauCeti.Analysis.Distribution.SchwartzSpace.Basic
import TauCeti.Analysis.Distribution.TemperedDistribution.Bernstein
import TauCeti.Analysis.Distribution.TemperedDistribution.DyadicSymbol
import TauCeti.Analysis.Distribution.TemperedDistribution.Convolution
import TauCeti.Analysis.Distribution.TemperedDistribution.FourierMultiplier
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.Analysis.Fourier.ChangeOfVariables
import TauCeti.Analysis.Normed.Lp.Basic
import TauCeti.Analysis.Normed.Lp.Reindex
import TauCeti.Analysis.SpecialFunctions.Pow.Real

/-!
# Hölder–Bony Paraproduct, Kato–Ponce Fractional Leibniz Rule, and Meyer Smooth Composition

Let `E` be a finite-dimensional real inner product space with Lebesgue measure, `F₁, F₂, G` be
complex Banach spaces, and `φ : ContDiffBump (0 : E)` generate `TauCeti.BesovSpace`. This module
proves under standard Lean axioms:

1. **General `L^{p₁}` Hölder–Bony paraproduct (`TauCeti.BesovSpace.paraproductLpCLM`)**: for
   `s ∈ ℝ`, `1 ≤ p₁, p₂, p, q ≤ ∞` with `p₁⁻¹ + p₂⁻¹ = p⁻¹`, and continuous `ℂ`-bilinear `B`,
   `T^B_f v` is continuous bilinear `L^{p₁} × B^s_{p₂, q} → B^s_{p, q}` with norm bound
   `C(E, φ, s) ‖B‖ ‖f‖_{L^{p₁}} ‖v‖_{B^s_{p₂, q}}`.
2. **Full-exponent Besov Kato–Ponce rule (`TauCeti.BesovSpace.bonyKatoPonce`)**: for `s > 0` and
   Hölder triples `p₁⁻¹ + p₂⁻¹ = p⁻¹ = r₁⁻¹ + r₂⁻¹`, compatible `u ∈ B^s_{r₁, q} ∩ L^{p₁}` and
   `v ∈ B^s_{p₂, q} ∩ L^{r₂}` satisfy `Π^B(u, v) = B(u, v)` in `𝓢'(E, G)` with norm bound
   `C(E, φ, s) ‖B‖ (‖u‖_{L^{p₁}} ‖v‖_{B^s_{p₂, q}} + ‖u‖_{B^s_{r₁, q}} ‖v‖_{L^{r₂}})`.
3. **Meyer smooth composition (`TauCeti.BesovSpace.exists_memBesov_comp_of_linfty`)**: for `s > 0`,
   `1 ≤ p, q ≤ ∞`, and `G ∈ C^∞_ℝ(ℂ; ℂ)` with `G 0 = 0`, every `u ∈ B^s_{p, q}(E; ℂ)` with
   `‖f‖_{L^∞} ≤ R` has `G ∘ f ∈ L^p ∩ B^s_{p, q}` and `‖G ∘ f‖_{B^s_{p, q}} ≤ C ‖u‖`.
4. **Non-vacuity witnesses and necessity of `G(0) = 0`**: nonzero Schwartz witnesses for
   `z ↦ z ^ 2`, and `1 ∉ B^s_{p, q}(E; ℂ)` when `dim_ℝ E ≥ 1`, `s > 0`, and `1 ≤ p < ∞`.
-/

public section

noncomputable section

open Distribution Filter FourierTransform LineDeriv MeasureTheory Metric Module Set
  TemperedDistribution Topology
open scoped ContDiff Convolution ENNReal NNReal SchwartzMap

namespace TauCeti.BesovSpace

/-! ### 1. General `L^{p₁}` Hölder–Bony Paraproduct and Full-Exponent Kato–Ponce Rule -/

section KatoPonce

variable {E F₁ F₂ G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F₁] [NormedSpace ℂ F₁] [CompleteSpace F₁]
  [NormedAddCommGroup F₂] [NormedSpace ℂ F₂] [CompleteSpace F₂]
  [NormedAddCommGroup G] [NormedSpace ℂ G] [CompleteSpace G]

private theorem exists_annular_synthesis_local (φ : ContDiffBump (0 : E)) (σ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
      {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
      (w : ℕ → Lp F p (volume : Measure E)) (b : lp (fun _ : ℕ ↦ ℝ) q),
      w 0 = 0 →
      (∀ k : ℕ, IsVanishingOn (𝓕 (w k : 𝓢'(E, F)) : 𝓢'(E, F))
        (ball 0 ((3 / 8 : ℝ) * φ.rIn * 2 ^ k) ∪
          (closedBall 0 ((5 / 4 : ℝ) * φ.rOut * 2 ^ k))ᶜ)) →
      (∀ k : ℕ, (2 : ℝ) ^ (σ * k) * ‖w k‖ ≤ b k) →
      ∃ U : BesovSpace F φ σ p q,
        HasSum (fun k ↦ (w k : 𝓢'(E, F))) U.toDistr ∧
          ‖U‖ ≤ C * ‖b‖ := by
  obtain ⟨L₁, _, hL_lo, hL_hi⟩ := BesovSpace.exists_annular_overlap_offset
    (c₂ := (5 / 4 : ℝ) * φ.rOut) (mul_pos (by norm_num : (0 : ℝ) < 3 / 8) φ.rIn_pos) φ
  obtain ⟨K, hK0, hK⟩ := Lp.exists_lp_block_norm_le φ
  refine ⟨K * (2 : ℝ) ^ (|σ| * L₁) * (2 * L₁), by positivity,
    fun {F} _ _ _ {p q} _ _ w b hw0 hvan hwb ↦ ?_⟩
  have hq0 : q ≠ 0 := (zero_lt_one.trans_le Fact.out).ne'
  have hb_nn (k : ℕ) : 0 ≤ b k := (mul_nonneg (by positivity) (norm_nonneg _)).trans (hwb k)
  have hrpow_dist (α : ℝ) {a b' : ℕ} (h1 : a ≤ b' + L₁) (h2 : b' ≤ a + L₁) :
      (2 : ℝ) ^ (α * b') ≤ (2 : ℝ) ^ (|α| * L₁) * (2 : ℝ) ^ (α * a) := by
    refine Real.rpow_mul_le_rpow_abs_mul_mul_rpow_mul one_le_two α (abs_sub_le_iff.2 ⟨?_, ?_⟩)
    all_goals rw [sub_le_iff_le_add']; exact_mod_cast (by omega)
  have horth (j k : ℕ) (hsep : j + L₁ ≤ k ∨ k + L₁ ≤ j) :
      littlewoodPaleyBlock F φ j (w k : 𝓢'(E, F)) = 0 := by
    rcases eq_or_ne k 0 with rfl | hk0
    · simp [hw0]
    rw [littlewoodPaleyBlock_apply]
    refine BesovSpace.fourierMultiplierCLM_eq_zero_of_isVanishingOn (hvan k)
      ((tsupport_comp_subset Complex.ofReal_zero _).trans ?_)
    rcases hsep with hjk | hkj
    · exact (φ.tsupport_inhomogeneousLittlewoodPaley_subset_closedBall j).trans
        ((closedBall_subset_ball (hL_lo j k hjk)).trans Set.subset_union_left)
    · obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := Nat.exists_eq_add_one.2 (by omega)
      refine (φ.tsupport_inhomogeneousLittlewoodPaley_succ_subset j').trans fun ξ hξ ↦
        Or.inr fun hmem ↦ ?_
      have hgt := hL_hi (j' + 1) k (Nat.one_le_iff_ne_zero.2 hk0) hkj
      rw [Nat.add_sub_cancel] at hgt; linarith [mem_closedBall_zero_iff.1 hmem, hξ.1]
  have hw_rec (k : ℕ) : (w k : 𝓢'(E, F)) =
      ∑ j ∈ Finset.Ico (k - L₁) (k + L₁), littlewoodPaleyBlock F φ j (w k : 𝓢'(E, F)) :=
    tendsto_nhds_unique (tendsto_sum_littlewoodPaleyBlock φ (w k : 𝓢'(E, F)))
      (tendsto_const_nhds.congr' <| (eventually_ge_atTop (k + L₁)).mono fun N hN ↦
        Finset.sum_subset (fun j hj ↦ Finset.mem_range.2 ((Finset.mem_Ico.1 hj).2.trans_le hN))
          fun j _ hj ↦ horth j k <| by rw [Finset.mem_Ico, not_and_or, not_le, not_lt] at hj; omega)
  choose g hg hgn using fun j k ↦ hK j (w k)
  set M : ℝ := max 0 (-σ) + 2
  obtain ⟨C_J, hCJ0, hJ⟩ :=
    exists_besselPotential_littlewoodPaleyBlock_eq_and_norm_le (F := F) φ (-M)
  choose z₀ hz₀ hz₀_le using fun j k ↦ hJ j (w k : 𝓢'(E, F)) (g j k) (hg j k)
  let z (k : ℕ) : Lp F p volume := ∑ j ∈ Finset.Ico (k - L₁) (k + L₁), z₀ j k
  have hz (k : ℕ) : besselPotential E F (-M) (w k : 𝓢'(E, F)) = (z k : 𝓢'(E, F)) := by
    conv_lhs => rw [hw_rec k]
    rw [map_sum, Lp.toTemperedDistribution_sum]; exact Finset.sum_congr rfl fun j _ ↦ hz₀ j k
  set C_M : ℝ := 2 * L₁ * (C_J * K * (2 : ℝ) ^ (|-M| * L₁))
  have hz_le (k : ℕ) : ‖z k‖ ≤ C_M * (2 : ℝ) ^ (-M * k) * ‖w k‖ := by
    have hcard : ((Finset.Ico (k - L₁) (k + L₁)).card : ℝ) ≤ 2 * L₁ := by
      rw [Nat.card_Ico]; exact_mod_cast (by omega : k + L₁ - (k - L₁) ≤ 2 * L₁)
    refine (norm_sum_le _ _).trans <| (Finset.sum_le_sum fun j hj ↦ show ‖z₀ j k‖ ≤
        C_J * K * (2 : ℝ) ^ (|-M| * L₁) * (2 : ℝ) ^ (-M * k) * ‖w k‖ by
      have hj' := Finset.mem_Ico.1 hj
      exact ((hz₀_le j k).trans (mul_le_mul (mul_le_mul_of_nonneg_left
        (hrpow_dist (-M) (a := k) (by omega) (by omega)) hCJ0) (hgn j k) (norm_nonneg _)
        (by positivity))).trans_eq (by ring)).trans ?_
    simp only [Finset.sum_const, nsmul_eq_mul]
    exact (mul_le_mul_of_nonneg_right hcard (by positivity)).trans_eq (by dsimp [C_M]; ring)
  have hz_sum : Summable (fun k : ℕ ↦ ‖z k‖) := by
    have hσM : 0 < σ + M := by dsimp only [M]; linarith [le_max_right 0 (-σ)]
    refine ((summable_geometric_of_lt_one (by positivity)
      (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_neg_of_pos hσM))).mul_left
      (C_M * ‖b‖)).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun k ↦ ?_
    have hwk : ‖w k‖ ≤ (2 : ℝ) ^ (-σ * k) * ‖b‖ := by
      rw [show ‖w k‖ = (2 : ℝ) ^ (-σ * k) * ((2 : ℝ) ^ (σ * k) * ‖w k‖) by
        rw [← mul_assoc, ← Real.rpow_add two_pos]; simp]
      exact mul_le_mul_of_nonneg_left ((hwb k).trans
        ((le_abs_self _).trans (by simpa using lp.norm_apply_le_norm hq0 b k))) (by positivity)
    refine ((hz_le k).trans
      (mul_le_mul_of_nonneg_left hwk (by dsimp [C_M]; positivity))).trans_eq ?_
    rw [← Real.rpow_mul_natCast zero_le_two, show -(σ + M) * (k : ℝ) = -M * k + -σ * k by ring,
      Real.rpow_add two_pos]; ring
  set W_distr : 𝓢'(E, F) := besselPotential E F M ((∑' k, z k : Lp F p volume) : 𝓢'(E, F))
  have hsum : HasSum (fun k ↦ (w k : 𝓢'(E, F))) W_distr := by
    have hmap := hz_sum.of_norm.hasSum.map
      ((besselPotential E F M) ∘L Lp.toTemperedDistributionCLM F volume p)
      ((besselPotential E F M) ∘L Lp.toTemperedDistributionCLM F volume p).continuous
    refine hmap.congr_fun fun k ↦ ?_
    simp only [Function.comp_apply, ContinuousLinearMap.comp_apply,
      Lp.toTemperedDistributionCLM_apply, ← hz k, besselPotential_besselPotential_apply,
      neg_add_cancel, besselPotential_zero, ContinuousLinearMap.id_apply]
  have hlim : Tendsto (fun N ↦ ∑ k ∈ Finset.range N, (w k : 𝓢'(E, F))) atTop (𝓝 W_distr) :=
    hsum.tendsto_sum_nat
  let f (j : ℕ) : Lp F p volume := ∑ k ∈ Finset.Ico (j - L₁) (j + L₁), g j k
  have hf_coe (j : ℕ) : littlewoodPaleyBlock F φ j W_distr = (f j : 𝓢'(E, F)) :=
    tendsto_nhds_unique (((littlewoodPaleyBlock F φ j).continuous.tendsto W_distr).comp hlim)
      (tendsto_const_nhds.congr' <| (eventually_ge_atTop (j + L₁)).mono fun N hN ↦ by
        simp only [Function.comp_apply, f, map_sum, Lp.toTemperedDistribution_sum]
        rw [Finset.sum_congr rfl fun k _ ↦ (hg j k).symm]
        exact Finset.sum_subset
          (fun k hk ↦ Finset.mem_range.2 ((Finset.mem_Ico.1 hk).2.trans_le hN))
          fun k _ hkIco ↦ horth j k <| by
            rw [Finset.mem_Ico, not_and_or, not_le, not_lt] at hkIco; omega)
  have hf_bound (j : ℕ) : (2 : ℝ) ^ (σ * j) * ‖f j‖ ≤
      K * (2 : ℝ) ^ (|σ| * L₁) * ∑ k ∈ Finset.Ico (j - L₁) (j + L₁), b k := by
    refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)).trans ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun k hk ↦ ?_
    have hk' := Finset.mem_Ico.1 hk
    exact ((mul_le_mul (hrpow_dist σ (a := k) (by omega) (by omega)) (hgn j k) (norm_nonneg _)
      (by positivity)).trans_eq (by ring)).trans (mul_le_mul_of_nonneg_left (hwb k) (by positivity))
  let win : lp (fun _ : ℕ ↦ ℝ) q :=
    ⟨fun j ↦ ∑ k ∈ Finset.Ico (j - L₁) (j + L₁), b k, (lp.memℓp b).sum_Ico_sub_add L₁⟩
  have hmem : W_distr.MemBesov φ σ p q := memBesov_iff.2 ⟨f, hf_coe,
    ((lp.memℓp win).const_mul (K * (2 : ℝ) ^ (|σ| * L₁))).mono fun j ↦ by
      rw [Real.norm_of_nonneg (by positivity)]; exact hf_bound j⟩
  refine ⟨hmem.toBesovSpace, (MemBesov.toDistr_toBesovSpace hmem).symm ▸ hsum, ?_⟩
  rw [← norm_weightedBlocks]
  have h1 : ‖hmem.toBesovSpace.weightedBlocks‖ ≤ ‖(K * (2 : ℝ) ^ (|σ| * L₁)) • win‖ :=
    lp.norm_mono hq0 fun j ↦ by
      have hU_blk : hmem.toBesovSpace.block j = f j :=
        LinearMap.ker_eq_bot.1 Lp.ker_toTemperedDistributionCLM_eq_bot <| by
          rw [ContinuousLinearMap.coe_coe, Lp.toTemperedDistributionCLM_apply,
            Lp.toTemperedDistributionCLM_apply, coe_block, MemBesov.toDistr_toBesovSpace, hf_coe]
      have hwn : 0 ≤ win j :=
        Finset.sum_nonneg (s := Finset.Ico (j - L₁) (j + L₁)) fun k _ ↦ hb_nn k
      rw [norm_weightedBlocks_apply, hU_blk, lp.coeFn_smul, Pi.smul_apply, norm_smul,
        Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg hwn]; exact hf_bound j
  rw [norm_smul, Real.norm_of_nonneg (by positivity)] at h1
  exact (h1.trans (mul_le_mul_of_nonneg_left
    (lp.norm_le_of_forall_eq_sum_Ico_sub_add L₁ (f' := win) (f := b) fun _ ↦ rfl)
    (by positivity))).trans_eq (by ring)

private theorem exists_paraproduct_lp_besov (φ : ContDiffBump (0 : E)) (s : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {G₁ G₂ G₃ : Type*}
      [NormedAddCommGroup G₁] [NormedSpace ℂ G₁] [CompleteSpace G₁]
      [NormedAddCommGroup G₂] [NormedSpace ℂ G₂] [CompleteSpace G₂]
      [NormedAddCommGroup G₃] [NormedSpace ℂ G₃] [CompleteSpace G₃]
      {p₁ p₂ p q : ℝ≥0∞} [p₁.HolderTriple p₂ p]
      [Fact (1 ≤ p₁)] [Fact (1 ≤ p₂)] [Fact (1 ≤ p)] [Fact (1 ≤ q)]
      (B : G₁ →L[ℂ] G₂ →L[ℂ] G₃) (f : Lp G₁ p₁ (volume : Measure E))
      (v : BesovSpace G₂ φ s p₂ q),
      ∃ U : BesovSpace G₃ φ s p q,
        HasSum (fun k ↦
          ((Lp.paraproductBlock φ B p₁ p₂ p (Lp.toBesovSpaceCLM G₁ φ p₁ f).block v.block k :
            Lp G₃ p (volume : Measure E)) : 𝓢'(E, G₃))) U.toDistr ∧
          ‖U‖ ≤ C * ‖B‖ * ‖f‖ * ‖v‖ := by
  obtain ⟨C₀, hC₀, hsyn⟩ := exists_annular_synthesis_local (E := E) φ s
  obtain ⟨K₀, hK₀, hlow⟩ := Lp.exists_norm_sum_block_toBesovSpaceCLM_le φ
  refine ⟨C₀ * K₀, mul_nonneg hC₀ hK₀,
    fun {G₁ _ G₃} _ _ _ _ _ _ _ _ _ {p₁ p₂ p q} _ _ _ _ _ B f v ↦ ?_⟩
  let w := Lp.paraproductBlock φ B p₁ p₂ p (Lp.toBesovSpaceCLM G₁ φ p₁ f).block v.block
  let b : lp (fun _ : ℕ ↦ ℝ) q :=
    (K₀ * ‖B‖ * ‖f‖) • ⟨fun k ↦ ‖v.weightedBlocks k‖, (lp.memℓp v.weightedBlocks).norm⟩
  obtain ⟨U, hsum, hUnorm⟩ := hsyn w b (Lp.paraproductBlock_zero _ _)
    (isVanishingOn_fourier_paraproductBlock φ B (Lp.coe_block_toBesovSpaceCLM f) (coe_block v))
    fun k ↦ by
      change (2 : ℝ) ^ (s * k) * ‖w k‖ ≤ K₀ * ‖B‖ * ‖f‖ * ‖v.weightedBlocks k‖
      rw [norm_weightedBlocks_apply]
      by_cases hk : k < φ.bonyOffset
      · rw [show w k = 0 from Lp.paraproductBlock_of_lt _ _ hk, norm_zero, mul_zero]; positivity
      · have hwk : ‖w k‖ ≤ K₀ * ‖B‖ * ‖f‖ * ‖v.block k‖ := by
          dsimp only [w]
          rw [Lp.paraproductBlock_of_le _ _ (not_lt.1 hk), ContinuousLinearMap.holderL_apply_apply]
          exact (B.norm_holder_apply_apply_le _ _).trans ((mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (hlow _ f) (norm_nonneg B)) (norm_nonneg _)).trans_eq
            (by ring))
        exact (mul_le_mul_of_nonneg_left hwk (by positivity)).trans_eq (by ring)
  have hb_norm : ‖b‖ ≤ K₀ * ‖B‖ * ‖f‖ * ‖v‖ := by
    dsimp only [b]; rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (BesovSpace.norm_abs_weightedBlocks_le v) (by positivity)
  exact ⟨U, hsum, (hUnorm.trans (mul_le_mul_of_nonneg_left hb_norm hC₀)).trans_eq (by ring)⟩

/-- **General `L^{p₁}` Hölder–Bony paraproduct (`\label{thm:bh-kato-ponce-besov}`(i)).**
For every smoothness order `s ∈ ℝ` and exponents `1 ≤ p₁, p₂, p, q ≤ ∞` with `p₁⁻¹ + p₂⁻¹ = p⁻¹`,
`(f, v) ↦ T^B_f v` defines a continuous `ℂ`-bilinear operator
`Lp F₁ p₁ volume →L[ℂ] BesovSpace F₂ φ s p₂ q →L[ℂ] BesovSpace G φ s p q`. -/
def paraproductLpCLM (φ : ContDiffBump (0 : E)) (s : ℝ) (p₁ p₂ p q : ℝ≥0∞)
    [p₁.HolderTriple p₂ p] [Fact (1 ≤ p₁)] [Fact (1 ≤ p₂)] [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (B : F₁ →L[ℂ] F₂ →L[ℂ] G) :
    Lp F₁ p₁ (volume : Measure E) →L[ℂ] BesovSpace F₂ φ s p₂ q →L[ℂ] BesovSpace G φ s p q :=
  let ex := exists_paraproduct_lp_besov (E := E) φ s
  BesovSpace.mkBesovBilinearCLM
    (fun f v ↦ Lp.paraproductBlock φ B p₁ p₂ p (Lp.toBesovSpaceCLM F₁ φ p₁ f).block v.block)
    (fun f v ↦ (ex.choose_spec.2 (p₁ := p₁) (p₂ := p₂) (p := p) (q := q) B f v).choose)
    (ex.choose * ‖B‖)
    (fun f₁ f₂ v k ↦ if hk : k < φ.bonyOffset then by simp [hk] else by
      simp only [Lp.paraproductBlock_of_le _ _ (not_lt.1 hk), map_add, block_add,
        Finset.sum_add_distrib, _root_.add_apply])
    (fun c f v k ↦ if hk : k < φ.bonyOffset then by simp [hk] else by
      simp only [Lp.paraproductBlock_of_le _ _ (not_lt.1 hk), map_smul, block_smul,
        ← Finset.smul_sum, _root_.smul_apply])
    (fun f v₁ v₂ k ↦ if hk : k < φ.bonyOffset then by simp [hk] else by
      simp only [Lp.paraproductBlock_of_le _ _ (not_lt.1 hk), block_add, map_add])
    (fun c f v k ↦ if hk : k < φ.bonyOffset then by simp [hk] else by
      simp only [Lp.paraproductBlock_of_le _ _ (not_lt.1 hk), block_smul, map_smul])
    (fun f v ↦
      (ex.choose_spec.2 (p₁ := p₁) (p₂ := p₂) (p := p) (q :=
        q) B f v).choose_spec.1.tendsto_sum_nat)
    (fun f v ↦ (ex.choose_spec.2 (p₁ := p₁) (p₂ := p₂) (p := p) (q := q) B f v).choose_spec.2)

/-- **Unconditional distributional series convergence of `paraproductLpCLM`.** -/
theorem hasSum_paraproductBlock_lp {φ : ContDiffBump (0 : E)} {s : ℝ} {p₁ p₂ p q : ℝ≥0∞}
    [p₁.HolderTriple p₂ p] [Fact (1 ≤ p₁)] [Fact (1 ≤ p₂)] [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (B : F₁ →L[ℂ] F₂ →L[ℂ] G) (f : Lp F₁ p₁ (volume : Measure E))
    (v : BesovSpace F₂ φ s p₂ q) :
    HasSum (fun k ↦
      ((Lp.paraproductBlock φ B p₁ p₂ p (Lp.toBesovSpaceCLM F₁ φ p₁ f).block v.block k :
        Lp G p volume) : 𝓢'(E, G)))
      (paraproductLpCLM φ s p₁ p₂ p q B f v).toDistr := by
  rw [paraproductLpCLM, BesovSpace.mkBesovBilinearCLM_apply]
  exact ((exists_paraproduct_lp_besov (E := E) φ s).choose_spec.2
    (p₁ := p₁) (p₂ := p₂) (p := p) (q := q) B f v).choose_spec.1

/-- **Distributional partial-sum convergence of `paraproductLpCLM`.** -/
theorem tendsto_sum_paraproductBlock_lp {φ : ContDiffBump (0 : E)} {s : ℝ} {p₁ p₂ p q : ℝ≥0∞}
    [p₁.HolderTriple p₂ p] [Fact (1 ≤ p₁)] [Fact (1 ≤ p₂)] [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (B : F₁ →L[ℂ] F₂ →L[ℂ] G) (f : Lp F₁ p₁ (volume : Measure E))
    (v : BesovSpace F₂ φ s p₂ q) :
    Tendsto (fun N ↦ ∑ k ∈ Finset.range N,
      ((Lp.paraproductBlock φ B p₁ p₂ p (Lp.toBesovSpaceCLM F₁ φ p₁ f).block v.block k :
        Lp G p volume) : 𝓢'(E, G)))
      atTop (𝓝 (paraproductLpCLM φ s p₁ p₂ p q B f v).toDistr) :=
  (hasSum_paraproductBlock_lp B f v).tendsto_sum_nat

/-- **Uniform norm bound for `paraproductLpCLM`.** -/
theorem exists_norm_paraproductLpCLM_le (φ : ContDiffBump (0 : E)) (s : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {G₁ G₂ G₃ : Type*}
      [NormedAddCommGroup G₁] [NormedSpace ℂ G₁] [CompleteSpace G₁]
      [NormedAddCommGroup G₂] [NormedSpace ℂ G₂] [CompleteSpace G₂]
      [NormedAddCommGroup G₃] [NormedSpace ℂ G₃] [CompleteSpace G₃]
      {p₁ p₂ p q : ℝ≥0∞} [p₁.HolderTriple p₂ p]
      [Fact (1 ≤ p₁)] [Fact (1 ≤ p₂)] [Fact (1 ≤ p)] [Fact (1 ≤ q)]
      (B : G₁ →L[ℂ] G₂ →L[ℂ] G₃) (f : Lp G₁ p₁ (volume : Measure E))
      (v : BesovSpace G₂ φ s p₂ q),
      ‖paraproductLpCLM φ s p₁ p₂ p q B f v‖ ≤ C * ‖B‖ * ‖f‖ * ‖v‖ := by
  let ex := exists_paraproduct_lp_besov (E := E) φ s
  refine ⟨ex.choose, ex.choose_spec.1,
    fun {_ _ _} _ _ _ _ _ _ _ _ _ {p₁ p₂ p q} _ _ _ _ _ B f v ↦ ?_⟩
  rw [paraproductLpCLM, BesovSpace.mkBesovBilinearCLM_apply]
  exact (ex.choose_spec.2 (p₁ := p₁) (p₂ := p₂) (p := p) (q := q) B f v).choose_spec.2

/-- **Canonical `L^p` embedding of positive-smoothness Besov spaces.**
For every `0 < s` and `1 ≤ p, q ≤ ∞`, the continuous inclusion `B^s_{p, q} → B^0_{p, 1} → L^p`
assigns each `u ∈ BesovSpace F φ s p q` its unique `L^p(E; F)` representative. -/
def toLpOfPosCLM (F : Type*) [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    (φ : ContDiffBump (0 : E)) {s : ℝ} (hs : 0 < s) (p q : ℝ≥0∞)
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] :
    BesovSpace F φ s p q →L[ℂ] Lp F p (volume : Measure E) :=
  toLpCLM F φ (le_rfl : p ≤ p) ∘L
    (copyEquiv F φ p 1 (by ring)).toContinuousLinearEquiv.toContinuousLinearMap ∘L
    inclusionOfLT F φ p q 1 hs

/-- Explicit factorization of `TauCeti.BesovSpace.toLpOfPosCLM`. -/
theorem toLpOfPosCLM_def (F : Type*) [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    (φ : ContDiffBump (0 : E)) {s : ℝ} (hs : 0 < s) (p q : ℝ≥0∞)
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] :
    toLpOfPosCLM F φ hs p q =
      toLpCLM F φ (le_rfl : p ≤ p) ∘L
        (copyEquiv F φ p 1 (by ring)).toContinuousLinearEquiv.toContinuousLinearMap ∘L
        inclusionOfLT F φ p q 1 hs := by rfl

/-- Viewing `toLpOfPosCLM F φ hs p q u ∈ L^p(E; F)` as a tempered distribution recovers
`u.toDistr`. -/
@[simp, grind =]
theorem coe_toLpOfPosCLM {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    {φ : ContDiffBump (0 : E)} {s : ℝ} (hs : 0 < s) {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (u : BesovSpace F φ s p q) :
    ((toLpOfPosCLM F φ hs p q u : Lp F p (volume : Measure E)) : 𝓢'(E, F)) = u.toDistr := by
  simp [toLpOfPosCLM_def]

private theorem lp_ae_eq_of_toDistr_eq' {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [CompleteSpace F] {p₁ p₂ : ℝ≥0∞} [Fact (1 ≤ p₁)] [Fact (1 ≤ p₂)]
    (f : Lp F p₁ (volume : Measure E)) (g : Lp F p₂ (volume : Measure E))
    (h : (f : 𝓢'(E, F)) = (g : 𝓢'(E, F))) :
    (f : E → F) =ᵐ[volume] (g : E → F) :=
  Lp.ae_eq_of_toTemperedDistribution_apply_eq f ((Lp.memLp g).locallyIntegrable Fact.out)
    fun ψ ↦ by rw [h, Lp.toTemperedDistribution_apply]

omit [CompleteSpace F₁] [CompleteSpace F₂] [CompleteSpace G] in
private theorem holderL_eq_of_ae {p₁ p₂ r₁ r₂ p : ℝ≥0∞}
    [p₁.HolderTriple p₂ p] [r₁.HolderTriple r₂ p]
    [Fact (1 ≤ p₁)] [Fact (1 ≤ p₂)] [Fact (1 ≤ r₁)] [Fact (1 ≤ r₂)] [Fact (1 ≤ p)]
    (B : F₁ →L[ℂ] F₂ →L[ℂ] G)
    {a₁ : Lp F₁ p₁ (volume : Measure E)} {b₁ : Lp F₂ p₂ (volume : Measure E)}
    {a₂ : Lp F₁ r₁ (volume : Measure E)} {b₂ : Lp F₂ r₂ (volume : Measure E)}
    (ha : (a₁ : E → F₁) =ᵐ[volume] (a₂ : E → F₁))
    (hb : (b₁ : E → F₂) =ᵐ[volume] (b₂ : E → F₂)) :
    B.holderL volume p₁ p₂ p a₁ b₁ = B.holderL volume r₁ r₂ p a₂ b₂ := Lp.ext <| by
  rw [ContinuousLinearMap.holderL_apply_apply, ContinuousLinearMap.holderL_apply_apply]
  filter_upwards [B.coeFn_holder (p := p₁) (q := p₂) (r := p) (μ := volume) a₁ b₁,
    B.coeFn_holder (p := r₁) (q := r₂) (r := p) (μ := volume) a₂ b₂, ha, hb] with x h1 h2 hx₁ hx₂
  rw [h1, h2, hx₁, hx₂]

/-- **Littlewood–Paley series convergence in `L^p(E; F)` for positive-smoothness Besov elements
(`\label{thm:bh-kato-ponce-besov}`(ii)).** -/
theorem tendsto_sum_block_toLpOfPosCLM {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℂ F] [CompleteSpace F] {φ : ContDiffBump (0 : E)} {s : ℝ} (hs : 0 < s)
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] (u : BesovSpace F φ s p q) :
    Tendsto (fun N ↦ ∑ k ∈ Finset.range N, u.block k) atTop (𝓝 (toLpOfPosCLM F φ hs p q u)) := by
  let u01 : BesovSpace F φ 0 p 1 := inclusionOfLT F φ p q 1 hs u
  let E_lp : BesovSpace F φ 0 p 1 →L[ℂ] Lp F p (volume : Measure E) :=
    toLpCLM F φ (le_rfl : p ≤ p) ∘L
      (copyEquiv F φ p 1 (by ring)).toContinuousLinearEquiv.toContinuousLinearMap
  change Tendsto _ atTop (𝓝 (E_lp u01))
  refine ((E_lp.continuous.tendsto u01).comp (tendsto_truncation ENNReal.one_ne_top u01)).congr
    fun N ↦ LinearMap.ker_eq_bot.1 Lp.ker_toTemperedDistributionCLM_eq_bot (by simp [E_lp, u01])

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem tendsto_Ico_of_tendsto_range' {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {w : ℕ → 𝓢'(E, F)} {T : 𝓢'(E, F)} (M : ℕ) (hw : ∀ k < M, w k = 0)
    (hlim : Tendsto (fun N ↦ ∑ k ∈ Finset.range N, w k) atTop (𝓝 T)) :
    Tendsto (fun N ↦ ∑ k ∈ Finset.Ico M N, w k) atTop (𝓝 T) := by
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop M] with N _
  exact (Finset.sum_subset (fun k hk ↦ Finset.mem_range.2 (Finset.mem_Ico.1 hk).2) fun k hk hkIco ↦
    hw k (by rw [Finset.mem_range] at hk; rw [Finset.mem_Ico] at hkIco; omega)).symm

private theorem tendsto_sum_resonant_truncated_lp {φ : ContDiffBump (0 : E)} {s : ℝ} (hs : 0 < s)
    {r₁ r₂ p q : ℝ≥0∞} [r₁.HolderTriple r₂ p] [Fact (1 ≤ r₁)] [Fact (1 ≤ r₂)]
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] (B : F₁ →L[ℂ] F₂ →L[ℂ] G)
    (u : BesovSpace F₁ φ s r₁ q) (v₀ : BesovSpace F₂ φ 0 r₂ ∞) :
    Tendsto
      (fun N ↦ ∑ k ∈ Finset.range N,
        ∑ m ∈ (Finset.Ico (k + 1 - φ.bonyOffset) (k + φ.bonyOffset)).filter (· < N),
          ((B.holderL volume r₁ r₂ p (u.block k) (v₀.block m) : Lp G p volume) : 𝓢'(E, G)))
      atTop
      (𝓝 ((resonantRemainderCLM φ (show 0 < s + 0 by linarith) r₁ r₂ p q ∞ q B u v₀).toDistr)) := by
  classical
  set M := φ.bonyOffset
  have hfull := tendsto_sum_resonantBlock (p₁ := r₁) (p₂ := r₂) (p := p)
    (q₁ := q) (q₂ := ∞) (q := q) (show 0 < s + 0 by linarith) B u v₀
  suffices hdiff_lp : Tendsto (fun N ↦ ∑ k ∈ Finset.range N,
      (Lp.resonantBlock φ B r₁ r₂ p u.block v₀.block k -
        ∑ m ∈ (Finset.Ico (k + 1 - M) (k + M)).filter (· < N),
          B.holderL volume r₁ r₂ p (u.block k) (v₀.block m)))
      atTop (𝓝 (0 : Lp G p (volume : Measure E))) by
    have hdiff_d := ((Lp.toTemperedDistributionCLM G volume p).continuous.tendsto 0).comp hdiff_lp
    rw [map_zero] at hdiff_d
    have hsub := hfull.sub hdiff_d; rw [sub_zero] at hsub
    refine hsub.congr fun N ↦ by
      simp only [Function.comp_apply, Lp.toTemperedDistributionCLM_apply,
        Lp.toTemperedDistribution_sum, Lp.toTemperedDistribution_sub, Finset.sum_sub_distrib,
        sub_sub_cancel]
  rw [tendsto_iff_norm_sub_tendsto_zero]; simp only [sub_zero]
  set C₀ : ℝ := (M : ℝ) * (2 * M) * ‖B‖ * ‖u‖ * ‖v₀‖ * (2 : ℝ) ^ (s * M)
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun N ↦ ?_)
    (by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
      (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_neg_of_pos hs))).const_mul C₀)
  let tail (k : ℕ) : Lp G p (volume : Measure E) :=
    ∑ m ∈ (Finset.Ico (k + 1 - M) (k + M)).filter (fun m ↦ ¬m < N),
      B.holderL volume r₁ r₂ p (u.block k) (v₀.block m)
  rw [show ∑ k ∈ Finset.range N, (Lp.resonantBlock φ B r₁ r₂ p u.block v₀.block k -
      ∑ m ∈ (Finset.Ico (k + 1 - M) (k + M)).filter (· < N),
        B.holderL volume r₁ r₂ p (u.block k) (v₀.block m)) = ∑ k ∈ Finset.Ico (N - M) N, tail k by
    have hsub (k : ℕ) : Lp.resonantBlock φ B r₁ r₂ p u.block v₀.block k -
        ∑ m ∈ (Finset.Ico (k + 1 - M) (k + M)).filter (· < N),
          B.holderL volume r₁ r₂ p (u.block k) (v₀.block m) = tail k := by
      rw [Lp.resonantBlock_apply]
      exact sub_eq_of_eq_add' (Finset.sum_filter_add_sum_filter_not _ (· < N) _).symm
    simp_rw [hsub]
    refine (Finset.sum_subset (fun k hk ↦ Finset.mem_range.2 (Finset.mem_Ico.1 hk).2)
      fun k hk hkIco ↦ Finset.sum_eq_zero fun m hm ↦ ?_).symm
    have := Finset.mem_range.1 hk; rw [Finset.mem_Ico] at hkIco
    have := Finset.mem_Ico.1 (Finset.mem_filter.1 hm).1; have := (Finset.mem_filter.1 hm).2; omega]
  set K_N : ℝ := (2 * M) * ‖B‖ * ‖u‖ * ‖v₀‖ * (2 : ℝ) ^ (s * M) * ((2 : ℝ) ^ (-s)) ^ N
  have hterm (k : ℕ) (hk : k ∈ Finset.Ico (N - M) N) : ‖tail k‖ ≤ K_N := by
    have hub_k : ‖u.block k‖ ≤ ‖u‖ * (2 : ℝ) ^ (s * M) * ((2 : ℝ) ^ (-s)) ^ N := by
      have h1 : ‖u.block k‖ ≤ (2 : ℝ) ^ (-s * k) * ‖u‖ := by
        rw [show ‖u.block k‖ = (2 : ℝ) ^ (-s * k) * ((2 : ℝ) ^ (s * k) * ‖u.block k‖) by
          rw [← mul_assoc, ← Real.rpow_add two_pos]; simp]
        exact mul_le_mul_of_nonneg_left (rpow_mul_norm_block_le u k) (by positivity)
      have h2 : (2 : ℝ) ^ (-s * k) ≤ (2 : ℝ) ^ (s * M) * ((2 : ℝ) ^ (-s)) ^ N := by
        rw [← Real.rpow_mul_natCast zero_le_two, ← Real.rpow_add two_pos]
        exact Real.rpow_le_rpow_of_exponent_le one_le_two <| by
          have : (N : ℝ) ≤ (k : ℝ) + M := by
            have := (Finset.mem_Ico.1 hk).1; exact_mod_cast (by omega : N ≤ k + M)
          nlinarith
      exact h1.trans ((mul_le_mul_of_nonneg_right h2 (norm_nonneg u)).trans_eq (by ring))
    have hcm : (((Finset.Ico (k + 1 - M) (k + M)).filter (fun m ↦ ¬m < N)).card : ℝ) ≤ 2 * M := by
      exact_mod_cast (Finset.card_le_card (Finset.filter_subset _ _)).trans
        (by rw [Nat.card_Ico]; omega : (Finset.Ico (k + 1 - M) (k + M)).card ≤ 2 * M)
    refine (norm_sum_le _ _).trans <| (Finset.sum_le_sum fun m _ ↦ show
        ‖B.holderL volume r₁ r₂ p (u.block k) (v₀.block m)‖ ≤ ‖B‖ * ‖u.block k‖ * ‖v₀‖ by
      rw [ContinuousLinearMap.holderL_apply_apply]
      exact (B.norm_holder_apply_apply_le _ _).trans (mul_le_mul_of_nonneg_left
        (by simpa using rpow_mul_norm_block_le v₀ m) (by positivity))).trans ?_
    simp only [Finset.sum_const, nsmul_eq_mul]
    exact (mul_le_mul hcm (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hub_k
      (norm_nonneg B)) (norm_nonneg v₀)) (by positivity) (by positivity)).trans_eq
      (by dsimp [K_N]; ring)
  refine (norm_sum_le _ _).trans <| (Finset.sum_le_sum hterm).trans ?_
  simp only [Finset.sum_const, nsmul_eq_mul]
  have hck : ((Finset.Ico (N - M) N).card : ℝ) ≤ M := by
    rw [Nat.card_Ico]; exact_mod_cast (by omega : N - (N - M) ≤ M)
  exact (mul_le_mul_of_nonneg_right hck (by dsimp [K_N]; positivity)).trans_eq
    (by dsimp [C₀, K_N]; ring)

/-- **Full-exponent Bony–Kato–Ponce product (`\label{thm:bh-kato-ponce-besov}`(ii)).**
For `0 < s`, Hölder triples `p₁⁻¹ + p₂⁻¹ = p⁻¹` and `r₁⁻¹ + r₂⁻¹ = p⁻¹`, and compatible
`u ∈ B^s_{r₁, q} ∩ L^{p₁}`, `v ∈ B^s_{p₂, q} ∩ L^{r₂}`, this defines the Bony decomposition
`Π^B(u, v) = T^B_{u_lp} v + T^{B.flip}_{v_lp} u + R^B(u, v_lp) ∈ B^s_{p, q}(E; G)`. -/
def bonyKatoPonce (φ : ContDiffBump (0 : E)) {s : ℝ} (hs : 0 < s)
    {p₁ p₂ r₁ r₂ q : ℝ≥0∞} (p : ℝ≥0∞) [p₁.HolderTriple p₂ p] [r₁.HolderTriple r₂ p]
    [Fact (1 ≤ p₁)] [Fact (1 ≤ p₂)] [Fact (1 ≤ r₁)] [Fact (1 ≤ r₂)]
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] (B : F₁ →L[ℂ] F₂ →L[ℂ] G)
    (u_lp : Lp F₁ p₁ (volume : Measure E)) (u : BesovSpace F₁ φ s r₁ q)
    (v_lp : Lp F₂ r₂ (volume : Measure E)) (v : BesovSpace F₂ φ s p₂ q) :
    BesovSpace G φ s p q :=
  have : r₂.HolderTriple r₁ p := ‹r₁.HolderTriple r₂ p›.symm
  paraproductLpCLM φ s p₁ p₂ p q B u_lp v +
    paraproductLpCLM φ s r₂ r₁ p q B.flip v_lp u +
    copyEquiv G φ p q (add_zero s)
      (resonantRemainderCLM φ (show 0 < s + 0 by linarith) r₁ r₂ p q ∞ q B u
        (Lp.toBesovSpaceCLM F₂ φ r₂ v_lp))

/-- Explicit Bony decomposition formula for `TauCeti.BesovSpace.bonyKatoPonce`. -/
theorem bonyKatoPonce_def (φ : ContDiffBump (0 : E)) {s : ℝ} (hs : 0 < s)
    {p₁ p₂ r₁ r₂ q : ℝ≥0∞} (p : ℝ≥0∞) [p₁.HolderTriple p₂ p] [r₁.HolderTriple r₂ p]
    [Fact (1 ≤ p₁)] [Fact (1 ≤ p₂)] [Fact (1 ≤ r₁)] [Fact (1 ≤ r₂)]
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] (B : F₁ →L[ℂ] F₂ →L[ℂ] G)
    (u_lp : Lp F₁ p₁ (volume : Measure E)) (u : BesovSpace F₁ φ s r₁ q)
    (v_lp : Lp F₂ r₂ (volume : Measure E)) (v : BesovSpace F₂ φ s p₂ q) :
    have : r₂.HolderTriple r₁ p := ‹r₁.HolderTriple r₂ p›.symm
    bonyKatoPonce φ hs p B u_lp u v_lp v =
      paraproductLpCLM φ s p₁ p₂ p q B u_lp v +
        paraproductLpCLM φ s r₂ r₁ p q B.flip v_lp u +
        copyEquiv G φ p q (add_zero s)
          (resonantRemainderCLM φ (show 0 < s + 0 by linarith) r₁ r₂ p q ∞ q B u
            (Lp.toBesovSpaceCLM F₂ φ r₂ v_lp)) := by rfl

/-- **Distributional identification of `bonyKatoPonce` with the pointwise product `B(u, v)`.**
When `u_lp` represents `u` and `v_lp` represents `v` in `𝓢'`, the Bony product
`bonyKatoPonce φ hs p B u_lp u v_lp v` represents the pointwise `L^p` Hölder pairing
`B.holderL volume p₁ p₂ p u_lp (toLpOfPosCLM F₂ φ hs p₂ q v)` in `𝓢'(E, G)`. -/
theorem toDistr_bonyKatoPonce {φ : ContDiffBump (0 : E)} {s : ℝ} (hs : 0 < s)
    {p₁ p₂ r₁ r₂ p q : ℝ≥0∞} [p₁.HolderTriple p₂ p] [r₁.HolderTriple r₂ p]
    [Fact (1 ≤ p₁)] [Fact (1 ≤ p₂)] [Fact (1 ≤ r₁)] [Fact (1 ≤ r₂)]
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] (B : F₁ →L[ℂ] F₂ →L[ℂ] G)
    {u_lp : Lp F₁ p₁ (volume : Measure E)} {u : BesovSpace F₁ φ s r₁ q}
    {v_lp : Lp F₂ r₂ (volume : Measure E)} {v : BesovSpace F₂ φ s p₂ q}
    (hu : (u_lp : 𝓢'(E, F₁)) = u.toDistr) (hv : (v_lp : 𝓢'(E, F₂)) = v.toDistr) :
    (bonyKatoPonce φ hs p B u_lp u v_lp v).toDistr =
      ((B.holderL volume p₁ p₂ p u_lp (toLpOfPosCLM F₂ φ hs p₂ q v) :
        Lp G p (volume : Measure E)) : 𝓢'(E, G)) := by
  have : r₂.HolderTriple r₁ p := ‹r₁.HolderTriple r₂ p›.symm
  have : p₂.HolderTriple p₁ p := ‹p₁.HolderTriple p₂ p›.symm
  set u₀ := Lp.toBesovSpaceCLM F₁ φ p₁ u_lp; set v₀ := Lp.toBesovSpaceCLM F₂ φ r₂ v_lp
  set u_r1 := toLpOfPosCLM F₁ φ hs r₁ q u; set v_p2 := toLpOfPosCLM F₂ φ hs p₂ q v
  have hu_ae := lp_ae_eq_of_toDistr_eq' u_lp u_r1 (hu.trans (coe_toLpOfPosCLM hs u).symm)
  have hv_ae := lp_ae_eq_of_toDistr_eq' v_p2 v_lp ((coe_toLpOfPosCLM hs v).trans hv.symm)
  have hu_blk (j : ℕ) := lp_ae_eq_of_toDistr_eq' (u₀.block j) (u.block j)
    (by rw [Lp.coe_block_toBesovSpaceCLM, coe_block, hu])
  have hv_blk (m : ℕ) := lp_ae_eq_of_toDistr_eq' (v.block m) (v₀.block m)
    (by rw [coe_block, Lp.coe_block_toBesovSpaceCLM, hv])
  let Su_p1 (N : ℕ) : Lp F₁ p₁ volume := ∑ k ∈ Finset.range N, u₀.block k
  let Su_r1 (N : ℕ) : Lp F₁ r₁ volume := ∑ k ∈ Finset.range N, u.block k
  let Sv_p2 (N : ℕ) : Lp F₂ p₂ volume := ∑ m ∈ Finset.range N, v.block m
  obtain ⟨K₀, hK₀, hlow⟩ := Lp.exists_norm_sum_block_toBesovSpaceCLM_le (E := E) φ
  have hSu_bdd (N : ℕ) : ‖Su_p1 N‖ ≤ K₀ * ‖u_lp‖ :=
    match N with | 0 => by simp [Su_p1, mul_nonneg hK₀ (norm_nonneg _)] | N + 1 => hlow N u_lp
  have hprod_lim : Tendsto (fun N ↦ B.holderL volume p₁ p₂ p (Su_p1 N) (Sv_p2 N))
      atTop (𝓝 (B.holderL volume p₁ p₂ p u_lp v_p2)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun N ↦ ?_) (by simpa using
      (((tendsto_iff_norm_sub_tendsto_zero.1 (tendsto_sum_block_toLpOfPosCLM hs v)).const_mul
        (‖B‖ * (K₀ * ‖u_lp‖))).add (((tendsto_iff_norm_sub_tendsto_zero.1
        (tendsto_sum_block_toLpOfPosCLM hs u)).const_mul ‖B‖).mul_const ‖v_lp‖)))
    have hSu_ae := lp_ae_eq_of_toDistr_eq' (Su_p1 N) (Su_r1 N) <| by simp [Su_p1, Su_r1, u₀, hu]
    rw [show B.holderL volume p₁ p₂ p (Su_p1 N) (Sv_p2 N) - B.holderL volume p₁ p₂ p u_lp v_p2 =
        B.holderL volume p₁ p₂ p (Su_p1 N) (Sv_p2 N - v_p2) +
          B.holderL volume r₁ r₂ p (Su_r1 N - u_r1) v_lp by
      rw [map_sub, ContinuousLinearMap.map_sub₂, ← holderL_eq_of_ae B hSu_ae hv_ae,
        ← holderL_eq_of_ae B hu_ae hv_ae, sub_add_sub_cancel]]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [ContinuousLinearMap.holderL_apply_apply]
      exact (B.norm_holder_apply_apply_le _ _).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hSu_bdd N) (norm_nonneg B)) (norm_nonneg _))
    · rw [ContinuousLinearMap.holderL_apply_apply]; exact B.norm_holder_apply_apply_le _ _
  have hflip_eq (m : ℕ) : Lp.paraproductBlock φ B.flip p₂ p₁ p v.block u₀.block m =
      Lp.paraproductBlock φ B.flip r₂ r₁ p v₀.block u.block m := by
    by_cases hm : m < φ.bonyOffset
    · simp [hm]
    · rw [Lp.paraproductBlock_of_le _ _ (not_lt.1 hm), Lp.paraproductBlock_of_le _ _ (not_lt.1 hm)]
      exact holderL_eq_of_ae B.flip (lp_ae_eq_of_toDistr_eq' _ _ <| by
        simp [v₀, Lp.toTemperedDistribution_sum, coe_block, hv]) (hu_blk m)
  have hpara1 := tendsto_Ico_of_tendsto_range' φ.bonyOffset
    (fun k hk ↦ by simp [Lp.paraproductBlock_of_lt _ _ hk])
    (tendsto_sum_paraproductBlock_lp (p₁ := p₁) (p₂ := p₂) (p := p) (q := q) B u_lp v)
  have hpara2 : Tendsto (fun N ↦ ∑ m ∈ Finset.Ico φ.bonyOffset N,
        ((Lp.paraproductBlock φ B.flip p₂ p₁ p v.block u₀.block m : Lp G p volume) : 𝓢'(E, G)))
      atTop (𝓝 (paraproductLpCLM φ s r₂ r₁ p q B.flip v_lp u).toDistr) := by
    simp_rw [hflip_eq]
    exact tendsto_Ico_of_tendsto_range' φ.bonyOffset
      (fun k hk ↦ by simp [Lp.paraproductBlock_of_lt _ _ hk])
      (tendsto_sum_paraproductBlock_lp (p₁ := r₂) (p₂ := r₁) (p := p) (q := q) B.flip v_lp u)
  refine tendsto_nhds_unique ?_
    (((Lp.toTemperedDistributionCLM G volume p).continuous.tendsto _).comp hprod_lim)
  rw [bonyKatoPonce_def, toDistr_add, toDistr_add, toDistr_copyEquiv]
  refine ((hpara1.add hpara2).add (tendsto_sum_resonant_truncated_lp (r₁ := r₁) (r₂ := r₂)
    (p := p) (q := q) hs B u v₀)).congr fun N ↦ ?_
  dsimp only [Function.comp_apply, Su_p1, Sv_p2]
  rw [Lp.toTemperedDistributionCLM_apply, Lp.sum_holderL_eq_paraproduct_add_resonant,
    Lp.toTemperedDistribution_add, Lp.toTemperedDistribution_add, Lp.toTemperedDistribution_sum,
    Lp.toTemperedDistribution_sum, Lp.toTemperedDistribution_sum]
  congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Lp.toTemperedDistribution_sum]
  exact Finset.sum_congr rfl fun m _ ↦ by rw [holderL_eq_of_ae B (hu_blk k).symm (hv_blk m).symm]

/-- **Full-exponent Besov Kato–Ponce fractional Leibniz bound
(`\label{thm:bh-kato-ponce-besov}`(ii)).**
There exists `C ≥ 0` depending only on `E`, `φ`, and `s` (`0 < s`) such that for all Banach spaces
`G₁, G₂, G₃`, exponents `1 ≤ p₁, p₂, r₁, r₂, p, q ≤ ∞` with `p₁⁻¹ + p₂⁻¹ = p⁻¹ = r₁⁻¹ + r₂⁻¹`,
and continuous `ℂ`-bilinear `B : G₁ →L[ℂ] G₂ →L[ℂ] G₃`,
`‖bonyKatoPonce φ hs p B u_lp u v_lp v‖ ≤ C * ‖B‖ * (‖u_lp‖ * ‖v‖ + ‖u‖ * ‖v_lp‖)`. -/
theorem exists_norm_bonyKatoPonce_le (φ : ContDiffBump (0 : E)) {s : ℝ} (hs : 0 < s) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {G₁ G₂ G₃ : Type*}
      [NormedAddCommGroup G₁] [NormedSpace ℂ G₁] [CompleteSpace G₁]
      [NormedAddCommGroup G₂] [NormedSpace ℂ G₂] [CompleteSpace G₂]
      [NormedAddCommGroup G₃] [NormedSpace ℂ G₃] [CompleteSpace G₃]
      {p₁ p₂ r₁ r₂ p q : ℝ≥0∞} [p₁.HolderTriple p₂ p] [r₁.HolderTriple r₂ p]
      [Fact (1 ≤ p₁)] [Fact (1 ≤ p₂)] [Fact (1 ≤ r₁)] [Fact (1 ≤ r₂)]
      [Fact (1 ≤ p)] [Fact (1 ≤ q)] (B : G₁ →L[ℂ] G₂ →L[ℂ] G₃)
      (u_lp : Lp G₁ p₁ (volume : Measure E)) (u : BesovSpace G₁ φ s r₁ q)
      (v_lp : Lp G₂ r₂ (volume : Measure E)) (v : BesovSpace G₂ φ s p₂ q),
      ‖bonyKatoPonce φ hs p B u_lp u v_lp v‖ ≤ C * ‖B‖ * (‖u_lp‖ * ‖v‖ + ‖u‖ * ‖v_lp‖) := by
  obtain ⟨C₁, hC₁, hpara₁⟩ := exists_norm_paraproductLpCLM_le (E := E) φ s
  obtain ⟨C₁', _, hpara₂⟩ := exists_norm_paraproductLpCLM_le (E := E) φ s
  obtain ⟨C₂, hC₂, hres⟩ :=
    exists_norm_resonantRemainderCLM_le (E := E) φ (s₁ := s) (s₂ := 0) (by linarith)
  obtain ⟨K, _, htoB⟩ := Lp.exists_norm_toBesovSpaceCLM_le (E := E) φ
  refine ⟨max C₁ (C₁' + C₂ * K), le_max_of_le_left hC₁,
    fun {G₁ G₂ G₃} _ _ _ _ _ _ _ _ _ {p₁ p₂ r₁ r₂ p q} _ _ _ _ _ _ _ _ B u_lp u v_lp v ↦ ?_⟩
  have : r₂.HolderTriple r₁ p := ‹r₁.HolderTriple r₂ p›.symm
  rw [bonyKatoPonce_def]
  have hw₁ := hpara₁ (p₁ := p₁) (p₂ := p₂) (p := p) (q := q) B u_lp v
  have hw₂ := hpara₂ (p₁ := r₂) (p₂ := r₁) (p := p) (q := q) B.flip v_lp u
  rw [ContinuousLinearMap.opNorm_flip] at hw₂
  have hw₃ : ‖copyEquiv G₃ φ p q (add_zero s)
      (resonantRemainderCLM φ (show 0 < s + 0 by linarith) r₁ r₂ p q ∞ q B u
        (Lp.toBesovSpaceCLM G₂ φ r₂ v_lp))‖ ≤ (C₂ * K) * ‖B‖ * ‖u‖ * ‖v_lp‖ := by
    rw [copyEquiv_apply, norm_copy]
    exact ((hres (p₁ := r₁) (p₂ := r₂) (p := p) (q₁ := q) (q₂ := ∞) (q := q) B u _).trans
      (mul_le_mul_of_nonneg_left (htoB v_lp) (by positivity))).trans_eq (by ring)
  have h1 := norm_add₃_le (a := paraproductLpCLM φ s p₁ p₂ p q B u_lp v)
    (b := paraproductLpCLM φ s r₂ r₁ p q B.flip v_lp u)
    (c := copyEquiv G₃ φ p q (add_zero s) (resonantRemainderCLM φ (show 0 < s + 0 by linarith)
      r₁ r₂ p q ∞ q B u (Lp.toBesovSpaceCLM G₂ φ r₂ v_lp)))
  have := mul_le_mul_of_nonneg_right (le_max_left C₁ (C₁' + C₂ * K))
    (by positivity : 0 ≤ ‖B‖ * ‖u_lp‖ * ‖v‖)
  have := mul_le_mul_of_nonneg_right (le_max_right C₁ (C₁' + C₂ * K))
    (by positivity : 0 ≤ ‖B‖ * ‖u‖ * ‖v_lp‖)
  linarith

end KatoPonce

/-! ### 2. Meyer's First-Linearization Smooth Composition Theorem -/

section MeyerComposition

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private abbrev mulRC : ℂ →L[ℝ] ℂ →L[ℝ] ℂ := ContinuousLinearMap.mul ℝ ℂ

private theorem schwartz_iteratedFDeriv_dominated (K : 𝓢(E, ℂ)) (n : ℕ) :
    ∃ ψ : E → ℝ, Integrable ψ (volume : Measure E) ∧
      ∀ z h : E, ‖h‖ ≤ 1 → ‖iteratedFDeriv ℝ n K (z + h)‖ ≤ ψ z := by
  set m : ℕ := (volume : Measure E).integrablePower
  set C : ℝ := (2 : ℝ) ^ m *
    ((Finset.Iic (m, n)).sup fun idx ↦ SchwartzMap.seminorm ℝ idx.1 idx.2) K
  refine ⟨fun z ↦ C * (2 : ℝ) ^ m * (1 + ‖z‖) ^ (-(m : ℝ)),
    (Measure.integrable_pow_neg_integrablePower (volume : Measure E)).const_mul _,
    fun z h hh ↦ ?_⟩
  have hpeetre : 1 + ‖z‖ ≤ 2 * (1 + ‖z + h‖) := by
    have : ‖z‖ ≤ ‖z + h‖ + ‖h‖ := by simpa using norm_sub_le (z + h) h
    linarith [norm_nonneg (z + h)]
  have hzpos : 0 < 1 + ‖z‖ := by linarith [norm_nonneg z]
  dsimp only
  rw [Real.rpow_neg hzpos.le, Real.rpow_natCast, ← div_eq_mul_inv, le_div_iff₀ (pow_pos hzpos m)]
  calc ‖iteratedFDeriv ℝ n K (z + h)‖ * (1 + ‖z‖) ^ m
      ≤ ‖iteratedFDeriv ℝ n K (z + h)‖ * (2 * (1 + ‖z + h‖)) ^ m := by gcongr
    _ = (2 : ℝ) ^ m * ((1 + ‖z + h‖) ^ m * ‖iteratedFDeriv ℝ n K (z + h)‖) := by rw [mul_pow]; ring
    _ ≤ C * (2 : ℝ) ^ m := by
        rw [mul_comm C]; gcongr
        exact K.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (m, n)) le_rfl le_rfl (z + h)

private theorem integral_norm_iteratedFDeriv_fourierInv_comp_inv_smul_le (σ₁ σ_c : 𝓢(E, ℂ))
    {c : ℝ} (hc : 0 < c) (hcomp : (σ_c : E → ℂ) = fun ξ ↦ σ₁ (c⁻¹ • ξ)) (r : ℕ) :
    ∫ z, ‖iteratedFDeriv ℝ r (𝓕⁻ σ_c : 𝓢(E, ℂ)) z‖ ≤
      c ^ r * ∫ z, ‖iteratedFDeriv ℝ r (𝓕⁻ σ₁ : 𝓢(E, ℂ)) z‖ := by
  set K₁ : 𝓢(E, ℂ) := 𝓕⁻ σ₁; set S_c : E →L[ℝ] E := c • ContinuousLinearMap.id ℝ E
  have hEq : ((𝓕⁻ σ_c : 𝓢(E, ℂ)) : E → ℂ) =
      fun z ↦ (c ^ finrank ℝ E : ℝ) • ((K₁ : E → ℂ) ∘ S_c) z := funext fun z ↦ by
    rw [SchwartzMap.fourierInv_coe, hcomp, TauCeti.fourierInv_comp_smul]
    simp [K₁, S_c, SchwartzMap.fourierInv_coe, abs_of_pos hc]
  have hpt (z : E) : ‖iteratedFDeriv ℝ r (𝓕⁻ σ_c : 𝓢(E, ℂ)) z‖ ≤
      c ^ finrank ℝ E * c ^ r * ‖iteratedFDeriv ℝ r (K₁ : E → ℂ) (c • z)‖ := by
    rw [hEq, iteratedFDeriv_const_smul_apply'
      ((((K₁.smooth ⊤).comp S_c.contDiff).contDiffAt).of_le (mod_cast le_top)),
      norm_smul, Real.norm_of_nonneg (by positivity),
      S_c.iteratedFDeriv_comp_right (K₁.smooth ⊤) z (mod_cast le_top)]
    have h2 : (∏ _ : Fin r, ‖S_c‖) ≤ c ^ r := by
      simpa [Fintype.card_fin] using pow_le_pow_left₀ (norm_nonneg _)
        (ContinuousLinearMap.opNorm_le_bound _ hc.le fun v ↦ by
          simp [S_c, norm_smul, abs_of_pos hc]) r
    exact (mul_le_mul_of_nonneg_left
      (((iteratedFDeriv ℝ r (K₁ : E → ℂ) (S_c z)).norm_compContinuousLinearMap_le _).trans
        (mul_le_mul_of_nonneg_left h2 (norm_nonneg _))) (by positivity)).trans_eq
      (by simp [S_c]; ring)
  exact (integral_mono_of_nonneg (.of_forall fun _ ↦ norm_nonneg _)
    (((K₁.integrable_norm_iteratedFDeriv r).comp_smul hc.ne').const_mul _)
    (.of_forall hpt)).trans_eq
    (by rw [integral_const_mul, Measure.integral_comp_smul volume
          (fun z ↦ ‖iteratedFDeriv ℝ r (K₁ : E → ℂ) z‖), smul_eq_mul, abs_inv, abs_pow,
          abs_of_pos hc]
        have : c ^ finrank ℝ E ≠ 0 := pow_ne_zero _ hc.ne'; field_simp)

private theorem conv_schwartz_smooth_and_bounds (K : 𝓢(E, ℂ)) {f : E → ℂ} {R : ℝ}
    (hf : AEStronglyMeasurable f (volume : Measure E))
    (hfR : ∀ᵐ t ∂(volume : Measure E), ‖f t‖ ≤ R) :
    ContDiff ℝ (⊤ : ℕ∞) ((K : E → ℂ) ⋆[mulRC, volume] f) ∧
    (∀ (r : ℕ) (x : E), ‖iteratedFDeriv ℝ r ((K : E → ℂ) ⋆[mulRC, volume] f) x‖ ≤
        (∫ z, ‖iteratedFDeriv ℝ r (K : E → ℂ) z‖) * R) ∧
    (∀ {p : ℝ≥0∞} [Fact (1 ≤ p)] (r : ℕ),
      eLpNorm (iteratedFDeriv ℝ r ((K : E → ℂ) ⋆[mulRC, volume] f)) p (volume : Measure E) ≤
        ENNReal.ofReal (∫ z, ‖iteratedFDeriv ℝ r (K : E → ℂ) z‖) * eLpNorm f p volume) := by
  have hdom (n : ℕ) (_ : (n : ℕ∞) ≤ ⊤) := schwartz_iteratedFDeriv_dominated K n
  have hcd := contDiff_convolution_left_of_dominated mulRC (K.smooth ⊤) hdom hf hfR
  have hpt_conv (r : ℕ) (x : E) : ‖iteratedFDeriv ℝ r ((K : E → ℂ) ⋆[mulRC, volume] f) x‖ ≤
      ((fun t ↦ ‖iteratedFDeriv ℝ r (K : E → ℂ) t‖) ⋆[ContinuousLinearMap.mul ℝ ℝ, volume]
        (fun t ↦ ‖f t‖)) x := by
    rw [iteratedFDeriv_convolution_left_of_dominated mulRC (K.smooth ⊤) hdom hf hfR le_top,
      convolution_def, convolution_def]
    have hqmp := (Measure.measurePreserving_sub_left (volume : Measure E) x).quasiMeasurePreserving
    refine (norm_integral_le_integral_norm _).trans (integral_mono_of_nonneg
      (.of_forall fun _ ↦ norm_nonneg _)
      (((K.integrable_norm_iteratedFDeriv r).mul_const R).mono'
        (((K.smooth ⊤).continuous_iteratedFDeriv (mod_cast le_top)).norm.aestronglyMeasurable.mul
          (hf.comp_quasiMeasurePreserving hqmp).norm)
        ((hqmp.ae hfR).mono fun t ht ↦ by
          simp only [ContinuousLinearMap.mul_apply']
          rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
          exact mul_le_mul_of_nonneg_left ht (norm_nonneg _)))
      (.of_forall fun t ↦ ContinuousMultilinearMap.opNorm_le_bound
        (M := ‖iteratedFDeriv ℝ r (K : E → ℂ) t‖ * ‖f (x - t)‖) (by positivity) fun m ↦ by
          change ‖iteratedFDeriv ℝ r (K : E → ℂ) t m * f (x - t)‖ ≤ _
          rw [norm_mul]
          exact (mul_le_mul_of_nonneg_right ((iteratedFDeriv ℝ r (K : E → ℂ) t).le_opNorm m)
            (norm_nonneg _)).trans_eq (by ring)))
  refine ⟨hcd, fun r x ↦ (hpt_conv r x).trans ?_, fun {p} _ r ↦ ?_⟩
  · rw [convolution_def]
    exact (integral_mono_of_nonneg (.of_forall fun _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _))
      ((K.integrable_norm_iteratedFDeriv r).mul_const R)
      (((Measure.measurePreserving_sub_left (volume : Measure E) x).quasiMeasurePreserving.ae
        hfR).mono fun t ht ↦ mul_le_mul_of_nonneg_left ht (norm_nonneg _))).trans_eq
      (integral_mul_const _ _)
  · have hK_meas : AEStronglyMeasurable (fun t ↦ ‖iteratedFDeriv ℝ r (K : E → ℂ) t‖) volume :=
      ((K.smooth ⊤).continuous_iteratedFDeriv (mod_cast le_top)).norm.aestronglyMeasurable
    have hmul_en : ‖ContinuousLinearMap.mul ℝ ℝ‖ₑ ≤ 1 := by
      rw [← ofReal_norm]; exact ENNReal.ofReal_le_one.2 (ContinuousLinearMap.opNorm_mul_le ℝ ℝ)
    refine ((eLpNorm_mono_real (hcd.continuous_iteratedFDeriv (by simp)).aestronglyMeasurable
      (hpt_conv r)).trans ((eLpNorm_convolution_le _ hK_meas hf.norm Fact.out).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hmul_en bot_le) bot_le))).trans_eq ?_
    rw [one_mul, eLpNorm_one_eq_lintegral_eNorm hK_meas, eLpNorm_norm f hf,
      ofReal_integral_eq_lintegral_ofReal (K.integrable_norm_iteratedFDeriv r)
        (.of_forall fun _ ↦ norm_nonneg _)]
    congr 1; exact lintegral_congr fun z ↦ by
      rw [← ofReal_norm, Real.norm_of_nonneg (norm_nonneg _)]

private theorem lineDerivOp_toLp_of_contDiff_one {p : ℝ≥0∞} [hp : Fact (1 ≤ p)] {g : E → ℂ}
    (hg : ContDiff ℝ 1 g) (hgLp : MemLp g p (volume : Measure E)) (v : E)
    (hg'Lp : MemLp (fun x ↦ fderiv ℝ g x v) p (volume : Measure E)) :
    ∂_{v} ((hgLp.toLp g : Lp ℂ p (volume : Measure E)) : 𝓢'(E, ℂ)) =
      ((hg'Lp.toLp (fun x ↦ fderiv ℝ g x v) : Lp ℂ p (volume : Measure E)) : 𝓢'(E, ℂ)) := by
  have : (1 - p⁻¹)⁻¹.HolderConjugate p := (ENNReal.HolderConjugate.inv_one_sub_inv' hp.out).symm
  ext ψ
  rw [TemperedDistribution.lineDerivOp_apply_apply, map_neg, Lp.toTemperedDistribution_apply,
    Lp.toTemperedDistribution_apply]
  have h1 : ∫ x, (∂_{v} ψ) x • (hgLp.toLp g : E → ℂ) x = ∫ x, fderiv ℝ (ψ : E → ℂ) x v * g x :=
    integral_congr_ae <| hgLp.coeFn_toLp.mono fun x hx ↦ by
      dsimp only; rw [hx, smul_eq_mul, SchwartzMap.lineDerivOp_apply_eq_fderiv]
  have h2 : ∫ x, ψ x • (hg'Lp.toLp (fun y ↦ fderiv ℝ g y v) : E → ℂ) x =
      ∫ x, ψ x * fderiv ℝ g x v :=
    integral_congr_ae <| hg'Lp.coeFn_toLp.mono fun x hx ↦ by dsimp only; rw [hx, smul_eq_mul]
  rw [h1, h2]
  have hψ' : MemLp (fun x ↦ fderiv ℝ (ψ : E → ℂ) x v) (1 - p⁻¹)⁻¹ (volume : Measure E) := by
    simpa only [← SchwartzMap.lineDerivOp_apply_eq_fderiv] using
      (∂_{v} ψ).memLp (1 - p⁻¹)⁻¹ (μ := volume)
  exact (integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (memLp_one_iff_integrable.1 (hψ'.mul hgLp))
    (memLp_one_iff_integrable.1 ((ψ.memLp (1 - p⁻¹)⁻¹ (μ := volume)).mul hg'Lp))
    (memLp_one_iff_integrable.1 ((ψ.memLp (1 - p⁻¹)⁻¹ (μ := volume)).mul hgLp))
    (fun x _ ↦ (ψ.smooth 1).differentiable one_ne_zero x)
    (fun x _ ↦ hg.differentiable one_ne_zero x)).symm

private theorem iteratedLineDerivOp_toLp_of_contDiff {p : ℝ≥0∞} [Fact (1 ≤ p)] :
    ∀ (n : ℕ) {g : E → ℂ}, ContDiff ℝ n g → (hg0 : MemLp g p (volume : Measure E)) →
      (∀ r ≤ n, MemLp (iteratedFDeriv ℝ r g) p (volume : Measure E)) →
      ∀ (m : Fin n → E), ∃ hgm : MemLp (fun x ↦ iteratedFDeriv ℝ n g x m) p (volume : Measure E),
        ∂^{m} ((hg0.toLp g : Lp ℂ p (volume : Measure E)) : 𝓢'(E, ℂ)) =
          ((hgm.toLp (fun x ↦ iteratedFDeriv ℝ n g x m) : Lp ℂ p volume) : 𝓢'(E, ℂ)) := by
  intro n; induction n with
  | zero =>
    intro g _ hg0 _ m
    exact ⟨by simpa [iteratedFDeriv_zero_apply] using hg0, by
      simp [LineDeriv.iteratedLineDerivOp_fin_zero, iteratedFDeriv_zero_apply]⟩
  | succ n ih =>
    intro g hg hg0 hLp m
    set v : E := m (Fin.last n); let g₁ : E → ℂ := fun x ↦ fderiv ℝ g x v
    have hfd := hg.fderiv_right (m := n) (by exact_mod_cast le_rfl)
    have hg1_cd : ContDiff ℝ n g₁ := hfd.clm_apply contDiff_const
    have hg1_Lp : MemLp g₁ p volume := ((hLp 1 (by omega)).norm.const_mul ‖v‖).mono'
      hg1_cd.continuous.aestronglyMeasurable (.of_forall fun x ↦ by
        rw [norm_iteratedFDeriv_one, mul_comm]; exact (fderiv ℝ g x).le_opNorm v)
    obtain ⟨hgm', hm'eq⟩ := ih hg1_cd hg1_Lp (fun r hr ↦
      ((hLp (r + 1) (by omega)).norm.const_mul ‖v‖).mono'
        (hg1_cd.continuous_iteratedFDeriv (by exact_mod_cast hr)).aestronglyMeasurable
        (.of_forall fun x ↦ by
          have h1 := norm_iteratedFDeriv_clm_apply_const (f := fderiv ℝ g) (c := v) (x := x)
            (N := n) (n := r) hfd.contDiffAt (by exact_mod_cast hr)
          rwa [norm_iteratedFDeriv_fderiv] at h1)) (Fin.init m)
    have hfun_eq : (fun x ↦ iteratedFDeriv ℝ n g₁ x (Fin.init m)) =
        fun x ↦ iteratedFDeriv ℝ (n + 1) g x m := funext fun x ↦ by
      rw [iteratedFDeriv_succ_apply_right]
      exact congrArg (· (Fin.init m)) ((ContinuousLinearMap.apply ℝ ℂ v).iteratedFDeriv_comp_left
        (f := fderiv ℝ g) (i := n) hfd.contDiffAt le_rfl)
    refine ⟨hfun_eq ▸ hgm', ?_⟩
    rw [LineDeriv.iteratedLineDerivOp_succ_right,
      lineDerivOp_toLp_of_contDiff_one (hg.of_le (by norm_cast; omega)) hg0 v hg1_Lp, hm'eq]
    congr 1; exact Lp.ext <| by
      filter_upwards [hgm'.coeFn_toLp, (hfun_eq ▸ hgm').coeFn_toLp] with x h1 h2
      rw [h1, h2]; exact congrFun hfun_eq x

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] in
private theorem exists_lp_young_shift_le {q : ℝ≥0∞} [Fact (1 ≤ q)] {r₁ r₂ C₁ C₂ : ℝ}
    (hr₁0 : 0 ≤ r₁) (hr₁ : r₁ < 1) (hr₂0 : 0 ≤ r₂) (hr₂ : r₂ < 1)
    (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (b : lp (fun _ : ℕ ↦ ℝ) q) (hb_nn : ∀ k, 0 ≤ b k) :
    ∃ W : lp (fun _ : ℕ ↦ ℝ) q,
      (∀ j, 0 ≤ W j) ∧ ‖W‖ ≤ (C₁ * (1 - r₁)⁻¹ + C₂ * (1 - r₂)⁻¹) * ‖b‖ ∧
      ∀ j : ℕ, C₂ * ∑ k ∈ Finset.range j, r₂ ^ (j - k) * b k +
          C₁ * ∑' m : ℕ, r₁ ^ m * b (j + m) ≤ W j := by
  have mkShift (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1) (F : ℕ → lp (fun _ : ℕ ↦ ℝ) q)
      (hFn : ∀ m, ‖F m‖ ≤ ‖b‖) :
      ∃ W : lp (fun _ : ℕ ↦ ℝ) q, ‖W‖ ≤ (1 - r)⁻¹ * ‖b‖ ∧
        ∀ j, HasSum (fun m : ℕ ↦ r ^ m * F m j) (W j) := by
    have hpt (m : ℕ) : ‖r ^ m • F m‖ ≤ r ^ m * ‖b‖ := by
      rw [norm_smul, Real.norm_of_nonneg (pow_nonneg hr0 m)]
      exact mul_le_mul_of_nonneg_left (hFn m) (pow_nonneg hr0 m)
    have hsum : Summable (fun m : ℕ ↦ ‖r ^ m • F m‖) :=
      ((summable_geometric_of_lt_one hr0 hr1).mul_right ‖b‖).of_nonneg_of_le
        (fun _ ↦ norm_nonneg _) hpt
    refine ⟨∑' m, r ^ m • F m, ((norm_tsum_le_tsum_norm hsum).trans (hsum.tsum_le_tsum hpt
      ((summable_geometric_of_lt_one hr0 hr1).mul_right ‖b‖))).trans_eq
        (by rw [tsum_mul_right, tsum_geometric_of_lt_one hr0 hr1]), fun j ↦
      (hsum.of_norm.hasSum.map (lp.evalCLM ℝ (fun _ : ℕ ↦ ℝ) q j)
        (lp.evalCLM ℝ (fun _ : ℕ ↦ ℝ) q j).continuous).congr_fun fun m ↦ by
          simp [lp.evalCLM_apply]⟩
  have hinj_b (m : ℕ) : Set.univ.InjOn (fun j : ℕ ↦ j + m) := fun _ _ _ _ h ↦ by dsimp at h; omega
  have hinj_f (d : ℕ) : {j : ℕ | d ≤ j}.InjOn (fun j ↦ j - d) := fun _ h₁ _ h₂ ↦ tsub_inj_left h₁ h₂
  let T (m : ℕ) : lp (fun _ : ℕ ↦ ℝ) q :=
    ⟨Set.univ.indicator (b ∘ fun j ↦ j + m), (lp.memℓp b).indicator_comp (hinj_b m)⟩
  let S (d : ℕ) : lp (fun _ : ℕ ↦ ℝ) q :=
    ⟨{j : ℕ | d ≤ j}.indicator (b ∘ fun j ↦ j - d), (lp.memℓp b).indicator_comp (hinj_f d)⟩
  obtain ⟨W₁, hW₁_n, hW₁_s⟩ := mkShift r₁ hr₁0 hr₁ T fun m ↦
    lp.norm_le_of_forall_eq_indicator_comp (hinj_b m) fun _ ↦ rfl
  obtain ⟨W₂, hW₂_n, hW₂_s⟩ := mkShift r₂ hr₂0 hr₂ S fun d ↦
    lp.norm_le_of_forall_eq_indicator_comp (hinj_f d) fun _ ↦ rfl
  have hW₁_eq (j : ℕ) : W₁ j = ∑' m : ℕ, r₁ ^ m * b (j + m) :=
    ((hW₁_s j).congr_fun fun m ↦ by simp [T]).tsum_eq.symm
  have hW₂_ge (j : ℕ) : ∑ k ∈ Finset.range j, r₂ ^ (j - k) * b k ≤ W₂ j := by
    classical
    rw [show ∑ k ∈ Finset.range j, r₂ ^ (j - k) * b k =
        ∑ d ∈ (Finset.range j).image (fun k ↦ j - k), r₂ ^ d * S d j by
      rw [Finset.sum_image]
      · refine Finset.sum_congr rfl fun k hk ↦ by
          have hkj := (Finset.mem_range.1 hk).le
          change _ = r₂ ^ (j - k) * {n : ℕ | j - k ≤ n}.indicator (b ∘ fun n ↦ n - (j - k)) j
          rw [Set.indicator_of_mem (Nat.sub_le j k), Function.comp_apply, Nat.sub_sub_self hkj]
      · intro k₁ hk₁ k₂ hk₂ h; dsimp at h
        have := Finset.mem_range.1 hk₁; have := Finset.mem_range.1 hk₂; omega]
    refine ((hW₂_s j).summable.sum_le_tsum _ fun d _ ↦ mul_nonneg (pow_nonneg hr₂0 d) ?_).trans_eq
      (hW₂_s j).tsum_eq
    change 0 ≤ {n : ℕ | d ≤ n}.indicator (b ∘ fun n ↦ n - d) j
    by_cases hd : d ≤ j <;> simp [hd, hb_nn]
  refine ⟨C₁ • W₁ + C₂ • W₂, fun j ↦ add_nonneg (mul_nonneg hC₁ <| by
      rw [hW₁_eq]; exact tsum_nonneg fun m ↦ mul_nonneg (pow_nonneg hr₁0 m) (hb_nn _))
    (mul_nonneg hC₂ <| (Finset.sum_nonneg fun k _ ↦
      mul_nonneg (pow_nonneg hr₂0 _) (hb_nn k)).trans (hW₂_ge j)), ?_, fun j ↦ by
    change C₂ * _ + C₁ * _ ≤ C₁ * W₁ j + C₂ * W₂ j; rw [hW₁_eq, add_comm (C₁ * _)]
    exact add_le_add (mul_le_mul_of_nonneg_left (hW₂_ge j) hC₂) le_rfl⟩
  have hna := norm_add_le (C₁ • W₁) (C₂ • W₂)
  rw [norm_smul, norm_smul, Real.norm_of_nonneg hC₁, Real.norm_of_nonneg hC₂] at hna
  nlinarith [mul_le_mul_of_nonneg_left hW₁_n hC₁, mul_le_mul_of_nonneg_left hW₂_n hC₂]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem contDiff_and_iteratedFDeriv_integral_comp_le {gG : ℂ → (ℂ →L[ℝ] ℂ)}
    (hgG : ContDiff ℝ ∞ gG) {a δ : E → ℂ} (ha : ContDiff ℝ ∞ a) (hδ : ContDiff ℝ ∞ δ)
    {M : ℕ} {R₁ B_G D₀ c : ℝ}
    (hBG : ∀ i ≤ M, ∀ z ∈ closedBall (0 : ℂ) R₁, ‖iteratedFDeriv ℝ i gG z‖ ≤ B_G)
    (hconv : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x : E, a x + t • δ x ∈ closedBall (0 : ℂ) R₁)
    (hderiv : ∀ i, 1 ≤ i → i ≤ M → ∀ (t : ℝ), t ∈ Set.Icc (0 : ℝ) 1 → ∀ x : E,
      ‖iteratedFDeriv ℝ i (a + t • δ) x‖ ≤ (D₀ * c) ^ i) :
    ContDiff ℝ M (fun x ↦ ∫ t in (0 : ℝ)..1, gG (a x + t • δ x)) ∧
      ∀ r ≤ M, ∀ x : E,
        ‖iteratedFDeriv ℝ r (fun y ↦ ∫ t in (0 : ℝ)..1, gG (a y + t • δ y)) x‖ ≤
          (r.factorial : ℝ) * B_G * D₀ ^ r * c ^ r := by
  let U : ℝ → E → (ℂ →L[ℝ] ℂ) := fun t x ↦ gG (a x + t • δ x)
  have hjoint : ContDiff ℝ ∞ (fun p : ℝ × E ↦ gG (a p.2 + p.1 • δ p.2)) :=
    hgG.comp ((ha.comp contDiff_snd).add (contDiff_fst.smul (hδ.comp contDiff_snd)))
  have hU_cd (t : ℝ) : ContDiff ℝ M (U t) :=
    (hjoint.comp (contDiff_const.prodMk contDiff_id)).of_le (by simp)
  have hU_meas (r : ℕ) (_ : r ≤ M) (x : E) :
      AEStronglyMeasurable (fun t ↦ iteratedFDeriv ℝ r (U t) x)
        (volume.restrict (Set.uIoc 0 1)) := by
    have hrew (t : ℝ) : iteratedFDeriv ℝ r (U t) x =
        (iteratedFDeriv ℝ r (fun p : ℝ × E ↦ gG (a p.2 + p.1 • δ p.2))
          (t, x)).compContinuousLinearMap fun _ ↦ ContinuousLinearMap.inr ℝ ℝ E := by
      have hshift : ContDiff ℝ ∞ ((fun p : ℝ × E ↦ gG (a p.2 + p.1 • δ p.2)) ∘
          fun q : ℝ × E ↦ (t, 0) + q) := hjoint.comp (contDiff_const.add contDiff_id)
      have h1 : U t = ((fun p : ℝ × E ↦ gG (a p.2 + p.1 • δ p.2)) ∘
          fun q : ℝ × E ↦ (t, 0) + q) ∘ ContinuousLinearMap.inr ℝ ℝ E := funext fun y ↦ by simp [U]
      rw [h1, (ContinuousLinearMap.inr ℝ ℝ E).iteratedFDeriv_comp_right hshift x (mod_cast le_top)]
      congr 1
      exact (iteratedFDeriv_comp_add_left (𝕜 := ℝ) r (t, (0 : E))
        (f := fun p : ℝ × E ↦ gG (a p.2 + p.1 • δ p.2)) ((0 : ℝ), x)).trans (by simp)
    simp_rw [hrew]
    have hlip : LipschitzWith 1 (fun g : (ℝ × E) [×r]→L[ℝ] (ℂ →L[ℝ] ℂ) ↦
        g.compContinuousLinearMap fun _ ↦ ContinuousLinearMap.inr ℝ ℝ E) :=
      LipschitzWith.of_dist_le_mul fun g₁ g₂ ↦ by
        rw [dist_eq_norm, dist_eq_norm, NNReal.coe_one, one_mul,
          show g₁.compContinuousLinearMap (fun _ ↦ ContinuousLinearMap.inr ℝ ℝ E) -
            g₂.compContinuousLinearMap (fun _ ↦ ContinuousLinearMap.inr ℝ ℝ E) =
            (g₁ - g₂).compContinuousLinearMap (fun _ ↦ ContinuousLinearMap.inr ℝ ℝ E) from by
              ext; simp]
        refine ((g₁ - g₂).norm_compContinuousLinearMap_le _).trans ?_
        calc ‖g₁ - g₂‖ * ∏ _ : Fin r, ‖ContinuousLinearMap.inr ℝ ℝ E‖
            ≤ ‖g₁ - g₂‖ * ∏ _ : Fin r, (1 : ℝ) := by
              gcongr; exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by simp
          _ = ‖g₁ - g₂‖ := by simp
    exact (hlip.continuous.comp ((hjoint.continuous_iteratedFDeriv (mod_cast le_top)).comp
      (continuous_id.prodMk continuous_const))).aestronglyMeasurable
  have hU_bd (r : ℕ) (hr : r ≤ M) (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) (x : E) :
      ‖iteratedFDeriv ℝ r (U t) x‖ ≤ (r.factorial : ℝ) * B_G * D₀ ^ r * c ^ r :=
    (norm_iteratedFDeriv_comp_le hgG (ha.add (hδ.const_smul t)) (mod_cast le_top) x
      (C := B_G) (D := D₀ * c) (fun i hir ↦ hBG i (hir.trans hr) _ (hconv t ht x))
      (fun i hi1 hir ↦ hderiv i hi1 (hir.trans hr) t ht x)).trans_eq (by rw [mul_pow]; ring)
  have hIoc {t : ℝ} (ht : t ∈ Set.uIoc (0 : ℝ) 1) : t ∈ Set.Icc (0 : ℝ) 1 := by
    have h' := Set.uIoc_subset_uIcc ht; rwa [Set.uIcc_of_le zero_le_one] at h'
  have hU_ae (r : ℕ) (hr : r ≤ M) : ∀ᵐ t ∂(volume.restrict (Set.uIoc 0 1)),
      ∀ x : E, ‖iteratedFDeriv ℝ r (U t) x‖ ≤ (r.factorial : ℝ) * B_G * D₀ ^ r * c ^ r :=
    (ae_restrict_iff' measurableSet_uIoc).2 (.of_forall fun _ ht ↦ hU_bd r hr _ (hIoc ht))
  refine ⟨TauCeti.contDiff_intervalIntegral (.of_forall hU_cd) hU_meas
    (fun _ _ ↦ intervalIntegrable_const) hU_ae, fun r hr x ↦ ?_⟩
  rw [congrFun (TauCeti.iteratedFDeriv_intervalIntegral (.of_forall hU_cd) hU_meas
    (fun _ _ ↦ intervalIntegrable_const) hU_ae hr) x]
  simpa using intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
    (C := (r.factorial : ℝ) * B_G * D₀ ^ r * c ^ r) fun _ ht ↦ hU_bd r hr _ (hIoc ht) x

private theorem norm_lp_le_of_eLpNorm_le {p : ℝ≥0∞} {C : ℝ} (hC : 0 ≤ C)
    (a b : Lp ℂ p (volume : Measure E))
    (h : eLpNorm a p (volume : Measure E) ≤ ENNReal.ofReal C * eLpNorm b p (volume : Measure E)) :
    ‖a‖ ≤ C * ‖b‖ := by
  rw [Lp.norm_def, Lp.norm_def, ← ENNReal.toReal_ofReal hC, ← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.eLpNorm_lt_top b).ne) h

/-- **Meyer's first-linearization smooth composition theorem on Besov spaces
(`\label{thm:bh-meyer-composition}`).**
For `0 < s`, `G ∈ C^∞_ℝ(ℂ; ℂ)` with `G 0 = 0`, and `0 ≤ R`, there exists `C ≥ 0` depending only on
`E`, `φ`, `s`, `G`, and `R` such that for all `1 ≤ p, q ≤ ∞` and every `u ∈ B^s_{p, q}(E; ℂ)`
whose canonical `L^p` representative `f = toLpOfPosCLM ℂ φ hs p q u` satisfies
`eLpNorm (f : E → ℂ) ∞ volume ≤ ENNReal.ofReal R`, the pointwise composition `G ∘ f` lies in
`L^p(E; ℂ)` and defines an element `w ∈ B^s_{p, q}(E; ℂ)` with
`w.toDistr = ((hfG.toLp (G ∘ f) : Lp ℂ p volume) : 𝓢'(E, ℂ))` and `‖w‖ ≤ C * ‖u‖`. -/
theorem exists_memBesov_comp_of_linfty (φ : ContDiffBump (0 : E)) {s : ℝ} (hs : 0 < s)
    {G : ℂ → ℂ} (hG : ContDiff ℝ ∞ G) (hG0 : G 0 = 0) {R : ℝ} (hR : 0 ≤ R) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
      (u : BesovSpace ℂ φ s p q),
      eLpNorm (toLpOfPosCLM ℂ φ hs p q u : E → ℂ) ∞ (volume : Measure E) ≤ ENNReal.ofReal R →
      ∃ (hfG : MemLp (fun x : E ↦ G ((toLpOfPosCLM ℂ φ hs p q u : E → ℂ) x)) p
          (volume : Measure E))
        (w : BesovSpace ℂ φ s p q),
        w.toDistr =
          ((hfG.toLp (fun x : E ↦ G ((toLpOfPosCLM ℂ φ hs p q u : E → ℂ) x)) :
            Lp ℂ p (volume : Measure E)) : 𝓢'(E, ℂ)) ∧
        ‖w‖ ≤ C * ‖u‖ := by
  set M : ℕ := ⌊s⌋₊ + 1
  have hMs : s < (M : ℝ) := by exact_mod_cast Nat.lt_floor_add_one s
  have h0M : 0 ∈ Finset.range (M + 1) := Finset.mem_range.2 (Nat.succ_pos M)
  let mkBump (χ : ContDiffBump (0 : E)) (k : ℕ) : 𝓢(E, ℂ) :=
    ((χ.hasCompactSupport.comp_smul (inv_ne_zero (pow_ne_zero k two_ne_zero))).comp_left
      Complex.ofReal_zero).toSchwartzMap
      (Complex.ofRealCLM.contDiff.comp (χ.contDiff.comp (contDiff_const_smul ((2 : ℝ) ^ k)⁻¹)))
  have hmkBump (χ : ContDiffBump (0 : E)) (k : ℕ) (ξ : E) :
      mkBump χ k ξ = (χ (((2 : ℝ) ^ k)⁻¹ • ξ) : ℂ) := HasCompactSupport.toSchwartzMap_toFun _ _ ξ
  let ηBump : ContDiffBump (0 : E) :=
    ⟨2 * φ.rOut, 3 * φ.rOut, by linarith [φ.rOut_pos], by linarith [φ.rOut_pos]⟩
  let σΔ : ℕ → 𝓢(E, ℂ) := fun k ↦
    ((φ.hasCompactSupport_inhomogeneousLittlewoodPaley k).comp_left
      Complex.ofReal_zero).toSchwartzMap
      (Complex.ofRealCLM.contDiff.comp (φ.contDiff_inhomogeneousLittlewoodPaley k))
  have hσΔ_coe (k : ℕ) (ξ : E) : σΔ k ξ = (φ.inhomogeneousLittlewoodPaley k ξ : ℂ) :=
    HasCompactSupport.toSchwartzMap_toFun _ _ ξ
  let KS (k : ℕ) : 𝓢(E, ℂ) := 𝓕⁻ (mkBump φ k); let KΔ (k : ℕ) : 𝓢(E, ℂ) := 𝓕⁻ (σΔ k)
  let Kη (k : ℕ) : 𝓢(E, ℂ) := 𝓕⁻ (mkBump ηBump k)
  set C_S0 : ℝ := ∫ z, ‖(KS 0 : E → ℂ) z‖; set R₁ : ℝ := max R (C_S0 * R)
  have hCS0_nn : 0 ≤ C_S0 := integral_nonneg fun _ ↦ norm_nonneg _
  have hR₁_nn : 0 ≤ R₁ := le_max_of_le_left hR
  let gG : ℂ → (ℂ →L[ℝ] ℂ) := fderiv ℝ G
  have hgG_cd : ContDiff ℝ ∞ gG := hG.fderiv_right (m := ∞) (by simp)
  choose BG hBG_nn hBG_le using fun i : ℕ ↦ show ∃ B : ℝ, 0 ≤ B ∧
      ∀ z ∈ closedBall (0 : ℂ) R₁, ‖iteratedFDeriv ℝ i gG z‖ ≤ B by
    obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : ℂ) R₁).exists_bound_of_continuousOn
      ((hgG_cd.continuous_iteratedFDeriv (mod_cast le_top)).continuousOn)
    exact ⟨max B 0, le_max_right _ _, fun z hz ↦ (hB z hz).trans (le_max_left _ _)⟩
  set B_G : ℝ := (Finset.range (M + 1)).sup' ⟨0, h0M⟩ BG
  have hBG_le' (i : ℕ) (hi : i ≤ M) (z : ℂ) (hz : z ∈ closedBall (0 : ℂ) R₁) :
      ‖iteratedFDeriv ℝ i gG z‖ ≤ B_G :=
    (hBG_le i z hz).trans (Finset.le_sup' BG (Finset.mem_range.2 (Nat.lt_succ_of_le hi)))
  have hBG_nn' : 0 ≤ B_G := (hBG_nn 0).trans (Finset.le_sup' BG h0M)
  let CS_int (r : ℕ) : ℝ := ∫ z, ‖iteratedFDeriv ℝ r (KS 0 : E → ℂ) z‖
  let CΔ_int (r : ℕ) : ℝ := max (∫ z, ‖iteratedFDeriv ℝ r (KΔ 0 : E → ℂ) z‖)
    (∫ z, ‖iteratedFDeriv ℝ r (KΔ 1 : E → ℂ) z‖)
  let Cη_int (r : ℕ) : ℝ := ∫ z, ‖iteratedFDeriv ℝ r (Kη 0 : E → ℂ) z‖
  have hmkScale (χ : ContDiffBump (0 : E)) (k r : ℕ) :
      ∫ z, ‖iteratedFDeriv ℝ r (𝓕⁻ (mkBump χ k) : 𝓢(E, ℂ)) z‖ ≤
        ((2 : ℝ) ^ k) ^ r * ∫ z, ‖iteratedFDeriv ℝ r (𝓕⁻ (mkBump χ 0) : 𝓢(E, ℂ)) z‖ :=
    integral_norm_iteratedFDeriv_fourierInv_comp_inv_smul_le (mkBump χ 0) (mkBump χ k)
      (pow_pos two_pos k) (funext fun ξ ↦ by simp [hmkBump]) r
  have hCΔ_scale (k r : ℕ) :
      ∫ z, ‖iteratedFDeriv ℝ r (KΔ k : E → ℂ) z‖ ≤ ((2 : ℝ) ^ k) ^ r * CΔ_int r := by
    rcases k with _ | k
    · simp only [pow_zero, one_pow, one_mul]; exact le_max_left _ _
    · exact (integral_norm_iteratedFDeriv_fourierInv_comp_inv_smul_le (σΔ 1) (σΔ (k + 1))
        (pow_pos two_pos k) (funext fun ξ ↦ by
          simp [hσΔ_coe, φ.inhomogeneousLittlewoodPaley_succ_apply_eq_one_apply k]) r).trans
        (mul_le_mul (pow_le_pow_left₀ (by positivity)
          (pow_le_pow_right₀ one_le_two (Nat.le_succ k)) r) (le_max_right _ _)
          (integral_nonneg fun _ ↦ norm_nonneg _) (by positivity))
  set D₀ : ℝ := max 1 ((Finset.range (M + 1)).sup' ⟨0, h0M⟩ fun i ↦ (CS_int i + CΔ_int i) * R)
  have hD₀_ge1 : 1 ≤ D₀ := le_max_left _ _; have hD₀_nn : 0 ≤ D₀ := zero_le_one.trans hD₀_ge1
  set Cη_max : ℝ := (Finset.range (M + 1)).sup' ⟨0, h0M⟩ Cη_int
  have hCη_nn : 0 ≤ Cη_max :=
    (integral_nonneg fun _ ↦ norm_nonneg _).trans (Finset.le_sup' Cη_int h0M)
  let coeff (r i : ℕ) : ℝ := (r.choose i : ℝ) * ((i.factorial : ℝ) * B_G * D₀ ^ i)
  set C_d : ℝ := ∑ i ∈ Finset.range (M + 1), coeff M i * Cη_max
  have hCd_nn : 0 ≤ C_d := Finset.sum_nonneg fun _ _ ↦ by dsimp [coeff]; positivity
  set C_d0 : ℝ := B_G * Cη_max; have hCd0_nn : 0 ≤ C_d0 := mul_nonneg hBG_nn' hCη_nn
  obtain ⟨K_lp, hKlp_nn, hKlp⟩ := Lp.exists_lp_block_norm_le (E := E) φ
  let bE := stdOrthonormalBasis ℝ E
  obtain ⟨C_rev, hCrev_nn, hrev⟩ :=
    bE.exists_norm_le_div_pow_mul_sum_norm_of_iteratedLineDerivOp_eq (F := ℂ) (2 * φ.rOut / φ.rIn)
  set C_lo : ℝ := K_lp * C_d0; have hClo_nn : 0 ≤ C_lo := mul_nonneg hKlp_nn hCd0_nn
  set C_hi : ℝ := (2 * C_rev / φ.rIn) ^ M * ((finrank ℝ E : ℝ) ^ M) * (K_lp * C_d)
  have hChi_nn : 0 ≤ C_hi := by have := φ.rIn_pos; dsimp only [C_hi]; positivity
  set r₁ : ℝ := (2 : ℝ) ^ (-s); set r₂ : ℝ := (2 : ℝ) ^ (-((M : ℝ) - s))
  have hr₁_lt : r₁ < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_neg_of_pos hs)
  have hr₂_lt : r₂ < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_neg_of_pos (sub_pos.2 hMs))
  set C_tot : ℝ := C_lo * (1 - r₁)⁻¹ + C_hi * (1 - r₂)⁻¹
  have hCtot_nn : 0 ≤ C_tot := by
    have := sub_nonneg.2 hr₁_lt.le; have := sub_nonneg.2 hr₂_lt.le; dsimp only [C_tot]; positivity
  refine ⟨C_tot, hCtot_nn, fun {p q} _ _ u hflinf ↦ ?_⟩
  have hq0 : q ≠ 0 := (zero_lt_one.trans_le Fact.out).ne'
  set f : Lp ℂ p (volume : Measure E) := toLpOfPosCLM ℂ φ hs p q u
  have hf_aeR : ∀ᵐ t ∂(volume : Measure E), ‖(f : E → ℂ) t‖ ≤ R :=
    (by rw [eLpNorm_exponent_top (Lp.aestronglyMeasurable f)] at hflinf
        exact ae_le_eLpNormEssSup.mono fun t ht ↦ ht.trans hflinf :
      ∀ᵐ t ∂(volume : Measure E), ‖(f : E → ℂ) t‖ₑ ≤ ENNReal.ofReal R).mono fun t ht ↦ by
      rwa [← ENNReal.ofReal_le_ofReal_iff hR, ofReal_norm]
  let s_fun (k : ℕ) : E → ℂ := (KS k : E → ℂ) ⋆[mulRC, volume] (f : E → ℂ)
  let δ_fun (k : ℕ) : E → ℂ := (KΔ k : E → ℂ) ⋆[mulRC, volume] (f : E → ℂ)
  let a_fun : ℕ → E → ℂ | 0 => 0 | k' + 1 => s_fun k'
  have hs_props (k : ℕ) := conv_schwartz_smooth_and_bounds (KS k) (Lp.aestronglyMeasurable f) hf_aeR
  have hδ_props (k : ℕ) := conv_schwartz_smooth_and_bounds (KΔ k) (Lp.aestronglyMeasurable f) hf_aeR
  have ha_cd (k : ℕ) : ContDiff ℝ ∞ (a_fun k) :=
    match k with | 0 => contDiff_const | k' + 1 => (hs_props k').1
  have hs_norm0 (k : ℕ) (x : E) : ‖s_fun k x‖ ≤ C_S0 * R := by
    have h0 := (hs_props k).2.1 0 x; simp only [norm_iteratedFDeriv_zero] at h0
    have hsc := hmkScale φ k 0; simp only [pow_zero, one_mul, norm_iteratedFDeriv_zero] at hsc
    exact h0.trans (mul_le_mul_of_nonneg_right hsc hR)
  have ha_norm0 (k : ℕ) (x : E) : ‖a_fun k x‖ ≤ C_S0 * R :=
    match k with | 0 => by simp [a_fun, mul_nonneg hCS0_nn hR] | k' + 1 => hs_norm0 k' x
  have ha_deriv_le (k r : ℕ) (x : E) :
      ‖iteratedFDeriv ℝ r (a_fun k) x‖ ≤ ((2 : ℝ) ^ k) ^ r * CS_int r * R := by
    rcases k with _ | k'
    · simp only [a_fun, iteratedFDeriv_zero, Pi.zero_apply, norm_zero]
      exact mul_nonneg (mul_nonneg (by positivity) (integral_nonneg fun _ ↦ norm_nonneg _)) hR
    · exact ((hs_props k').2.1 r x).trans <| (mul_le_mul_of_nonneg_right (hmkScale φ k' r) hR).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
          (pow_le_pow_right₀ one_le_two (Nat.le_succ k')) r)
          (integral_nonneg fun _ ↦ norm_nonneg _)) hR)
  have hδ_deriv_le (k r : ℕ) (x : E) :
      ‖iteratedFDeriv ℝ r (δ_fun k) x‖ ≤ ((2 : ℝ) ^ k) ^ r * CΔ_int r * R :=
    ((hδ_props k).2.1 r x).trans (mul_le_mul_of_nonneg_right (hCΔ_scale k r) hR)
  have hδ_bdd (k : ℕ) : ∀ᵐ t ∂(volume : Measure E), ‖δ_fun k t‖ ≤ CΔ_int 0 * R := .of_forall fun t ↦
    by simpa [norm_iteratedFDeriv_zero] using hδ_deriv_le k 0 t
  have hmult_conv (σ : 𝓢(E, ℂ)) (h_lp g_lp : Lp ℂ p (volume : Measure E))
      (heq : (g_lp : 𝓢'(E, ℂ)) = TemperedDistribution.fourierMultiplierCLM ℂ σ (h_lp : 𝓢'(E, ℂ))) :
      (g_lp : E → ℂ) =ᵐ[volume] ((𝓕⁻ σ : 𝓢(E, ℂ)) : E → ℂ) ⋆[mulRC, volume] (h_lp : E → ℂ) := by
    obtain ⟨g, hg_d, hg_ae, -⟩ := exists_fourierMultiplierCLM_toTemperedDistribution_eq σ h_lp
      (q := p) (r := 1) le_rfl (by rw [inv_one, add_comm])
    have : g_lp = g := LinearMap.ker_eq_bot.1 Lp.ker_toTemperedDistributionCLM_eq_bot <| by
      simp only [ContinuousLinearMap.coe_coe, Lp.toTemperedDistributionCLM_apply, heq, hg_d]
    exact this ▸ hg_ae.trans (.of_forall fun _ ↦ by
      simp only [SchwartzMap.fourierInv_coe, convolution_def]; rfl)
  have hδ_ae_blk (k : ℕ) : (u.block k : E → ℂ) =ᵐ[volume] δ_fun k :=
    hmult_conv (σΔ k) f (u.block k) <| by
      rw [coe_block, ← coe_toLpOfPosCLM hs u, littlewoodPaleyBlock_apply,
        show (fun ξ ↦ (φ.inhomogeneousLittlewoodPaley k ξ : ℂ)) = (σΔ k : E → ℂ) from
          funext fun ξ ↦ (hσΔ_coe k ξ).symm]
  have hs_ae_sum (k : ℕ) :
      ((∑ j ∈ Finset.range (k + 1), u.block j : Lp ℂ p (volume : Measure E)) : E → ℂ) =ᵐ[volume]
        s_fun k :=
    hmult_conv (mkBump φ k) f _ <| by
      rw [Lp.toTemperedDistribution_sum]; simp_rw [coe_block]
      rw [← _root_.sum_apply, sum_littlewoodPaleyBlock_range, ← coe_toLpOfPosCLM hs u,
        show (fun ξ ↦ (φ (((2 : ℝ) ^ k)⁻¹ • ξ) : ℂ)) = (mkBump φ k : E → ℂ) from
          funext fun ξ ↦ (hmkBump φ k ξ).symm]
  have ha_add_δ (k : ℕ) (x : E) : a_fun k x + δ_fun k x = s_fun k x :=
    congrFun ((((ha_cd k).continuous.add (hδ_props k).1.continuous).ae_eq_iff_eq volume
      (hs_props k).1.continuous).1 <| by
      rcases k with _ | k'
      · have h0 := hs_ae_sum 0
        simp only [zero_add, Finset.range_one, Finset.sum_singleton] at h0
        filter_upwards [hδ_ae_blk 0, h0] with y h1 h2
        change (0 : ℂ) + δ_fun 0 y = s_fun 0 y; rw [zero_add, ← h1, h2]
      · have hsum := hs_ae_sum (k' + 1); rw [Finset.sum_range_succ] at hsum
        filter_upwards [Lp.coeFn_add (∑ j ∈ Finset.range (k' + 1), u.block j) (u.block (k' + 1)),
          hs_ae_sum k', hδ_ae_blk (k' + 1), hsum] with y hadd h1 h2 h3
        change s_fun k' y + δ_fun (k' + 1) y = s_fun (k' + 1) y
        rw [← h1, ← h2, ← Pi.add_apply, ← hadd, h3]) x
  have hδ_repro (k : ℕ) : δ_fun k = (Kη k : E → ℂ) ⋆[mulRC, volume] δ_fun k := by
    have hts : tsupport (⇑(mkBump ηBump k) - 1) ⊆ (closedBall 0 ((2 : ℝ) ^ k * φ.rOut))ᶜ :=
      (closure_minimal (t := (ball 0 (2 * ((2 : ℝ) ^ k * φ.rOut)))ᶜ) (fun ξ hξ hball ↦
        (Function.mem_support.1 hξ) <| by
          have hmem : ((2 : ℝ) ^ k)⁻¹ • ξ ∈ closedBall (0 : E) (2 * φ.rOut) := by
            rw [mem_ball_zero_iff] at hball
            rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_inv,
              abs_of_pos (pow_pos two_pos k), inv_mul_le_iff₀ (pow_pos two_pos k)]; linarith
          simp [hmkBump, ηBump.one_of_mem_closedBall hmem])
        isOpen_ball.isClosed_compl).trans (Set.compl_subset_compl.2 (closedBall_subset_ball
          (by linarith [mul_pos (pow_pos two_pos k) φ.rOut_pos])))
    have hae_u := hmult_conv (mkBump ηBump k) (u.block k) (u.block k)
      (fourierMultiplierCLM_eq_self_of_isVanishingOn
        (by rw [coe_block]; exact isVanishingOn_fourier_littlewoodPaleyBlock φ k u.toDistr)
        (mkBump ηBump k).hasTemperateGrowth hts).symm
    refine ((hδ_props k).1.continuous.ae_eq_iff_eq volume (conv_schwartz_smooth_and_bounds (Kη k)
      (hδ_props k).1.continuous.aestronglyMeasurable (hδ_bdd k)).1.continuous).1 ?_
    rw [← convolution_congr (L := mulRC) .rfl (hδ_ae_blk k)]
    exact (hδ_ae_blk k).symm.trans hae_u
  have hδ_eLpNorm (k r : ℕ) (hr : r ≤ M) :
      eLpNorm (iteratedFDeriv ℝ r (δ_fun k)) p (volume : Measure E) ≤
        ENNReal.ofReal (((2 : ℝ) ^ k) ^ r * Cη_max) * eLpNorm (u.block k) p volume := by
    have hbd := (conv_schwartz_smooth_and_bounds (Kη k)
      (hδ_props k).1.continuous.aestronglyMeasurable (hδ_bdd k)).2.2 (p := p) r
    rw [← hδ_repro k, eLpNorm_congr_ae (hδ_ae_blk k).symm] at hbd
    exact hbd.trans (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal <|
      (hmkScale ηBump k r).trans (mul_le_mul_of_nonneg_left
        (Finset.le_sup' Cη_int (Finset.mem_range.2 (by omega))) (by positivity))) bot_le)
  have hG_lip {z w : ℂ} (hz : z ∈ closedBall (0 : ℂ) R₁) (hw : w ∈ closedBall (0 : ℂ) R₁) :
      ‖G z - G w‖ ≤ B_G * ‖z - w‖ :=
    (convex_closedBall (0 : ℂ) R₁).norm_image_sub_le_of_norm_fderiv_le
      (fun y _ ↦ hG.differentiable (by simp) y)
      (fun y hy ↦ by simpa [gG, norm_iteratedFDeriv_zero] using hBG_le' 0 (Nat.zero_le M) y hy)
      hw hz
  have hf_memR1 : ∀ᵐ x ∂(volume : Measure E), (f : E → ℂ) x ∈ closedBall (0 : ℂ) R₁ :=
    hf_aeR.mono fun x hx ↦ mem_closedBall_zero_iff.2 (hx.trans (le_max_left _ _))
  have hs_memR1 (k : ℕ) (x : E) : s_fun k x ∈ closedBall (0 : ℂ) R₁ :=
    mem_closedBall_zero_iff.2 ((hs_norm0 k x).trans (le_max_right _ _))
  have hfG_mem : MemLp (fun x : E ↦ G ((f : E → ℂ) x)) p (volume : Measure E) :=
    ((Lp.memLp f).norm.const_mul B_G).mono'
      (hG.continuous.comp_aestronglyMeasurable (Lp.aestronglyMeasurable f))
      (hf_memR1.mono fun x hx ↦ by simpa [hG0] using hG_lip hx (mem_closedBall_self hR₁_nn))
  have hGs_mem (k : ℕ) : MemLp (fun x : E ↦ G (s_fun k x)) p (volume : Measure E) :=
    (((Lp.memLp (∑ j ∈ Finset.range (k + 1), u.block j)).ae_eq (hs_ae_sum k)).norm.const_mul
      B_G).mono' (hG.continuous.comp (hs_props k).1.continuous).aestronglyMeasurable
      (.of_forall fun x ↦ by simpa [hG0] using hG_lip (hs_memR1 k x) (mem_closedBall_self hR₁_nn))
  have hGs_tendsto : Tendsto (fun k ↦ (hGs_mem k).toLp (fun x ↦ G (s_fun k x))) atTop
      (𝓝 (hfG_mem.toLp (fun x ↦ G ((f : E → ℂ) x)))) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ norm_lp_le_of_eLpNorm_le hBG_nn' _ _ ?_)
      (by simpa using ((tendsto_iff_norm_sub_tendsto_zero.1
        (tendsto_sum_block_toLpOfPosCLM hs u)).comp (tendsto_add_atTop_nat 1)).const_mul B_G)
    set d_k : Lp ℂ p (volume : Measure E) := ∑ j ∈ Finset.range (k + 1), u.block j - f
    have h1 : eLpNorm (((hGs_mem k).toLp (fun x ↦ G (s_fun k x)) -
        hfG_mem.toLp (fun x ↦ G ((f : E → ℂ) x)) : Lp ℂ p volume) : E → ℂ) p volume ≤
        eLpNorm (B_G • fun x ↦ ‖(d_k : E → ℂ) x‖) p volume :=
      eLpNorm_mono_ae_real (Lp.aestronglyMeasurable _) <| by
        filter_upwards [Lp.coeFn_sub ((hGs_mem k).toLp _) (hfG_mem.toLp _), (hGs_mem k).coeFn_toLp,
          hfG_mem.coeFn_toLp, Lp.coeFn_sub (∑ j ∈ Finset.range (k + 1), u.block j) f, hs_ae_sum k,
          hf_memR1] with x hsub1 h1 h2 hsub2 hsk hfx
        rw [hsub1, Pi.sub_apply, h1, h2, Pi.smul_apply, smul_eq_mul,
          show (d_k : E → ℂ) x = ((∑ j ∈ Finset.range (k + 1), u.block j : Lp ℂ p volume) :
            E → ℂ) x - (f : E → ℂ) x from by rw [hsub2, Pi.sub_apply], hsk]
        exact hG_lip (hs_memR1 k x) hfx
    rwa [eLpNorm_const_smul, ← ofReal_norm, Real.norm_of_nonneg hBG_nn',
      eLpNorm_norm _ (Lp.aestronglyMeasurable _)] at h1
  let m_fun (k : ℕ) (x : E) : ℂ →L[ℝ] ℂ := ∫ t in (0 : ℝ)..1, gG (a_fun k x + t • δ_fun k x)
  let d_fun (k : ℕ) (x : E) : ℂ := G (s_fun k x) - G (a_fun k x)
  have hd_eq_m (k : ℕ) (x : E) : d_fun k x = m_fun k x (δ_fun k x) := by
    have hcm := hgG_cd.continuous.comp (continuous_const.add
      (continuous_id.smul continuous_const) : Continuous fun τ : ℝ ↦ a_fun k x + τ • δ_fun k x)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun τ : ℝ ↦ G (a_fun k x + τ • δ_fun k x))
      (f' := fun τ ↦ gG (a_fun k x + τ • δ_fun k x) (δ_fun k x))
      (fun t _ ↦ (hG.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t
        (by simpa using ((hasDerivAt_id t).smul_const (δ_fun k x)).const_add (a_fun k x)))
      ((hcm.clm_apply continuous_const).intervalIntegrable 0 1)
    simp only [one_smul, zero_smul, add_zero, ha_add_δ k x] at hftc
    dsimp only [d_fun, m_fun]; rw [← hftc]
    exact (ContinuousLinearMap.apply ℝ ℂ (δ_fun k x)).intervalIntegral_comp_comm
      (hcm.intervalIntegrable 0 1)
  have hm_cd_and_bound (k : ℕ) : ContDiff ℝ M (m_fun k) ∧ ∀ r ≤ M, ∀ x : E,
      ‖iteratedFDeriv ℝ r (m_fun k) x‖ ≤ (r.factorial : ℝ) * B_G * D₀ ^ r * ((2 : ℝ) ^ k) ^ r :=
    contDiff_and_iteratedFDeriv_integral_comp_le hgG_cd (ha_cd k) (hδ_props k).1 hBG_le'
      (fun t ht x ↦ by
        rw [show a_fun k x + t • δ_fun k x = (1 - t) • a_fun k x + t • s_fun k x by
            rw [← ha_add_δ k x, smul_add, sub_smul, one_smul]; abel, mem_closedBall_zero_iff]
        have h1 : ‖(1 - t) • a_fun k x + t • s_fun k x‖ ≤
            (1 - t) * ‖a_fun k x‖ + t * ‖s_fun k x‖ := (norm_add_le _ _).trans_eq <| by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.2 ht.2),
            Real.norm_of_nonneg ht.1]
        have := mul_le_mul_of_nonneg_left (ha_norm0 k x) (sub_nonneg.2 ht.2)
        have := mul_le_mul_of_nonneg_left (hs_norm0 k x) ht.1; linarith [le_max_right R (C_S0 * R)])
      (fun i hi1 hiM t ht x ↦ by
        rw [show a_fun k + t • δ_fun k = a_fun k + fun y ↦ t • δ_fun k y from rfl,
          iteratedFDeriv_add_apply ((ha_cd k).of_le (by simp)).contDiffAt
            (((hδ_props k).1.const_smul t).of_le (by simp)).contDiffAt,
          iteratedFDeriv_const_smul_apply' (((hδ_props k).1).of_le (by simp)).contDiffAt]
        have hsup : (CS_int i + CΔ_int i) * R ≤ D₀ :=
          (Finset.le_sup' (fun j ↦ (CS_int j + CΔ_int j) * R)
            (Finset.mem_range.2 (Nat.lt_succ_of_le hiM))).trans (le_max_right _ _)
        have htn : ‖t‖ ≤ 1 := by rw [Real.norm_of_nonneg ht.1]; exact ht.2
        calc ‖iteratedFDeriv ℝ i (a_fun k) x + t • iteratedFDeriv ℝ i (δ_fun k) x‖
            ≤ ‖iteratedFDeriv ℝ i (a_fun k) x‖ + ‖t‖ * ‖iteratedFDeriv ℝ i (δ_fun k) x‖ :=
              (norm_add_le _ _).trans_eq (by rw [norm_smul])
          _ ≤ ((CS_int i + CΔ_int i) * R) * ((2 : ℝ) ^ k) ^ i := by
              have := ha_deriv_le k i x
              have := mul_le_mul htn (hδ_deriv_le k i x) (norm_nonneg _) zero_le_one; linarith
          _ ≤ (D₀ * (2 : ℝ) ^ k) ^ i := by
              rw [mul_pow]; exact mul_le_mul_of_nonneg_right
                (hsup.trans (le_self_pow₀ hD₀_ge1 (by omega))) (by positivity))
  have hd_cd (k : ℕ) : ContDiff ℝ M (d_fun k) :=
    (funext (hd_eq_m k) : d_fun k = _).symm ▸
      (hm_cd_and_bound k).1.clm_apply ((hδ_props k).1.of_le (by simp))
  have hd_eLp_le (k r : ℕ) (hr : r ≤ M) :
      eLpNorm (iteratedFDeriv ℝ r (d_fun k)) p (volume : Measure E) ≤
        ENNReal.ofReal ((∑ i ∈ Finset.range (r + 1), coeff r i * Cη_max) * ((2 : ℝ) ^ k) ^ r) *
          eLpNorm (u.block k) p (volume : Measure E) := by
    have hpt (x : E) : ‖iteratedFDeriv ℝ r (d_fun k) x‖ ≤
        ∑ i ∈ Finset.range (r + 1),
          (coeff r i * ((2 : ℝ) ^ k) ^ i) * ‖iteratedFDeriv ℝ (r - i) (δ_fun k) x‖ := by
      rw [show d_fun k = fun y ↦ m_fun k y (δ_fun k y) from funext (hd_eq_m k)]
      refine (norm_iteratedFDeriv_clm_apply (hm_cd_and_bound k).1 ((hδ_props k).1.of_le (by simp))
        x (by exact_mod_cast hr)).trans (Finset.sum_le_sum fun i hi ↦ ?_)
      have h1 := (hm_cd_and_bound k).2 i ((Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)).trans hr) x
      exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _))
        (norm_nonneg _)).trans_eq (by dsimp [coeff]; ring)
    refine ((eLpNorm_mono_real
        ((hd_cd k).continuous_iteratedFDeriv (by exact_mod_cast hr)).aestronglyMeasurable
        fun x ↦ by simpa only [Finset.sum_apply] using hpt x).trans
      (eLpNorm_sum_le Fact.out)).trans ?_
    rw [Finset.sum_mul, ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ by dsimp [coeff]; positivity,
      Finset.sum_mul]
    refine Finset.sum_le_sum fun i hi ↦ ?_
    have hir : i ≤ r := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    set c_i : ℝ := coeff r i * ((2 : ℝ) ^ k) ^ i
    have hci_nn : 0 ≤ c_i := by dsimp [c_i, coeff]; positivity
    rw [show (fun x ↦ c_i * ‖iteratedFDeriv ℝ (r - i) (δ_fun k) x‖) =
        c_i • (fun x ↦ ‖iteratedFDeriv ℝ (r - i) (δ_fun k) x‖) from rfl,
      eLpNorm_const_smul, ← ofReal_norm, Real.norm_of_nonneg hci_nn,
      eLpNorm_norm (iteratedFDeriv ℝ (r - i) (δ_fun k))
        ((hδ_props k).1.continuous_iteratedFDeriv (by simp)).aestronglyMeasurable]
    refine (mul_le_mul_of_nonneg_left (hδ_eLpNorm k (r - i) ((Nat.sub_le r i).trans hr))
      bot_le).trans_eq ?_
    rw [← mul_assoc, ← ENNReal.ofReal_mul hci_nn]; congr 2
    have hpow : ((2 : ℝ) ^ k) ^ i * ((2 : ℝ) ^ k) ^ (r - i) = ((2 : ℝ) ^ k) ^ r := by
      rw [← pow_add, Nat.add_sub_of_le hir]
    dsimp only [c_i]; linear_combination (coeff r i * Cη_max) * hpow
  have hd_mem_all (k r : ℕ) (hr : r ≤ M) : MemLp (iteratedFDeriv ℝ r (d_fun k)) p volume :=
    (hd_eLp_le k r hr).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (Lp.eLpNorm_lt_top _))
  have hd_eLp0 (k : ℕ) :
      eLpNorm (d_fun k) p volume = eLpNorm (iteratedFDeriv ℝ 0 (d_fun k)) p volume := by
    rw [← eLpNorm_norm (d_fun k) (hd_cd k).continuous.aestronglyMeasurable,
      ← eLpNorm_norm (iteratedFDeriv ℝ 0 (d_fun k))
        ((hd_cd k).continuous_iteratedFDeriv (by simp)).aestronglyMeasurable]
    congr 1; ext x; exact (norm_iteratedFDeriv_zero (𝕜 := ℝ)).symm
  have hd_mem0 (k : ℕ) : MemLp (d_fun k) p volume :=
    memLp_iff.2 ((hd_eLp0 k).symm ▸ memLp_iff.1 (hd_mem_all k 0 (Nat.zero_le M)))
  let D_lp (k : ℕ) : Lp ℂ p (volume : Measure E) := (hd_mem0 k).toLp (d_fun k)
  have hD_norm_le (k : ℕ) : ‖D_lp k‖ ≤ C_d0 * ‖u.block k‖ :=
    norm_lp_le_of_eLpNorm_le hCd0_nn (D_lp k) (u.block k) <| by
      have h0 := hd_eLp_le k 0 (Nat.zero_le M)
      simp only [coeff, zero_add, Finset.range_one, Finset.sum_singleton, Nat.choose_self,
        Nat.cast_one, Nat.factorial_zero, pow_zero, one_mul, mul_one] at h0
      rwa [eLpNorm_congr_ae (hd_mem0 k).coeFn_toLp, hd_eLp0 k]
  choose g_blk hg_blk hg_blk_norm using fun j k ↦ hKlp j (D_lp k)
  have hg_lo (j k : ℕ) (hjk : j ≤ k) :
      (2 : ℝ) ^ (s * j) * ‖g_blk j k‖ ≤ C_lo * r₁ ^ (k - j) * ‖u.weightedBlocks k‖ := by
    rw [norm_weightedBlocks_apply]
    have hexp : (2 : ℝ) ^ (s * j) = r₁ ^ (k - j) * (2 : ℝ) ^ (s * k) := by
      dsimp only [r₁]
      rw [← Real.rpow_mul_natCast zero_le_two, ← Real.rpow_add two_pos, Nat.cast_sub hjk]
      congr 1; ring
    exact (mul_le_mul_of_nonneg_left ((hg_blk_norm j k).trans
      (mul_le_mul_of_nonneg_left (hD_norm_le k) hKlp_nn)) (by positivity)).trans_eq
      (by rw [hexp]; dsimp [C_lo]; ring)
  have hg_hi (j k : ℕ) (hkj : k < j) :
      (2 : ℝ) ^ (s * j) * ‖g_blk j k‖ ≤ C_hi * r₂ ^ (j - k) * ‖u.weightedBlocks k‖ := by
    obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := Nat.exists_eq_add_one.2 (by omega)
    have hvan : IsVanishingOn (𝓕 (g_blk (j' + 1) k : 𝓢'(E, ℂ)) : 𝓢'(E, ℂ))
        (ball 0 (2 ^ j' * φ.rIn) ∪ (closedBall 0 ((2 * φ.rOut / φ.rIn) * (2 ^ j' * φ.rIn)))ᶜ) := by
      rw [← hg_blk (j' + 1) k, show (2 * φ.rOut / φ.rIn) * ((2 : ℝ) ^ j' * φ.rIn) =
        (2 : ℝ) ^ (j' + 1) * φ.rOut from by have := φ.rIn_pos.ne'; rw [pow_succ]; field_simp]
      refine (isVanishingOn_fourier_littlewoodPaleyBlock_succ φ j' (D_lp k : 𝓢'(E, ℂ))).mono
        fun _ hξ ↦ ?_
      simp only [Set.mem_union, Set.mem_compl_iff, Set.mem_sdiff] at hξ ⊢; tauto
    have hcomm : ∀ (n : ℕ) (v : Fin n → E) (S : 𝓢'(E, ℂ)),
        ∂^{v} (littlewoodPaleyBlock ℂ φ (j' + 1) S) =
          littlewoodPaleyBlock ℂ φ (j' + 1) (∂^{v} S) := fun n ↦ by
      induction n with
      | zero => intro _ _; rfl
      | succ n ih =>
        intro v S
        rw [LineDeriv.iteratedLineDerivOp_succ_left, LineDeriv.iteratedLineDerivOp_succ_left,
          ih (Fin.tail v) S, lineDeriv_eq_fourierMultiplierCLM, lineDeriv_eq_fourierMultiplierCLM,
          map_smul, littlewoodPaleyBlock_fourierMultiplierCLM_comm φ (by fun_prop)]
    choose h_der hh_der hh_der_le using fun idx : Fin M → Fin (finrank ℝ E) ↦
      show ∃ h : Lp ℂ p (volume : Measure E),
          ∂^{⇑bE ∘ idx} (g_blk (j' + 1) k : 𝓢'(E, ℂ)) = h ∧
          ‖h‖ ≤ K_lp * C_d * ((2 : ℝ) ^ k) ^ M * ‖u.block k‖ by
        obtain ⟨hdm, hdm_eq⟩ := iteratedLineDerivOp_toLp_of_contDiff M (hd_cd k) (hd_mem0 k)
          (hd_mem_all k) (⇑bE ∘ idx)
        obtain ⟨h, hh_eq, hh_norm⟩ :=
          hKlp (j' + 1) (hdm.toLp fun x ↦ iteratedFDeriv ℝ M (d_fun k) x (⇑bE ∘ idx))
        refine ⟨h, by rw [← hg_blk (j' + 1) k, hcomm, hdm_eq, hh_eq], ?_⟩
        have hnorm_dm : ‖hdm.toLp (fun x ↦ iteratedFDeriv ℝ M (d_fun k) x (⇑bE ∘ idx))‖ ≤
            C_d * ((2 : ℝ) ^ k) ^ M * ‖u.block k‖ :=
          norm_lp_le_of_eLpNorm_le (by positivity) _ (u.block k) <| by
            rw [eLpNorm_congr_ae hdm.coeFn_toLp]
            exact (eLpNorm_mono hdm.aestronglyMeasurable fun x ↦
              ((iteratedFDeriv ℝ M (d_fun k) x).le_opNorm (⇑bE ∘ idx)).trans_eq <| by
                simp [Function.comp_apply, fun a ↦ bE.orthonormal.1 (idx a)]).trans
              (hd_eLp_le k M le_rfl)
        exact (hh_norm.trans (mul_le_mul_of_nonneg_left hnorm_dm hKlp_nn)).trans_eq (by ring)
    have hsum_le : ∑ idx : Fin M → Fin (finrank ℝ E), ‖h_der idx‖ ≤
        ((finrank ℝ E : ℝ) ^ M) * (K_lp * C_d * ((2 : ℝ) ^ k) ^ M * ‖u.block k‖) :=
      (Finset.sum_le_sum fun idx _ ↦ hh_der_le idx).trans_eq (by simp [Fintype.card_fin])
    have hmain : ‖g_blk (j' + 1) k‖ ≤
        C_hi * (((2 : ℝ) ^ (j' + 1))⁻¹ ^ M * ((2 : ℝ) ^ k) ^ M) * ‖u.block k‖ :=
      ((hrev M (mul_pos (pow_pos two_pos j') φ.rIn_pos) (g_blk (j' + 1) k) h_der hvan hh_der).trans
        (mul_le_mul_of_nonneg_left hsum_le (by have := φ.rIn_pos; positivity))).trans_eq
        (by rw [show C_rev / ((2 : ℝ) ^ j' * φ.rIn) = (2 * C_rev / φ.rIn) * ((2 : ℝ) ^ (j' + 1))⁻¹
              by have := φ.rIn_pos.ne'; rw [pow_succ]; field_simp, mul_pow]
            dsimp only [C_hi]; ring)
    rw [norm_weightedBlocks_apply]
    have hexp : (2 : ℝ) ^ (s * ((j' + 1 : ℕ) : ℝ)) *
        (((2 : ℝ) ^ (j' + 1))⁻¹ ^ M * ((2 : ℝ) ^ k) ^ M) = r₂ ^ (j' + 1 - k) * (2 : ℝ) ^ (s * k) :=
      by dsimp only [r₂]
         rw [← Real.rpow_mul_natCast zero_le_two, ← Real.rpow_natCast ((2 : ℝ) ^ k),
           ← Real.rpow_natCast ((2 : ℝ) ^ (j' + 1))⁻¹, ← Real.rpow_natCast (2 : ℝ) k,
           Real.inv_rpow (by positivity), ← Real.rpow_natCast (2 : ℝ) (j' + 1),
           ← Real.rpow_neg (by positivity), ← Real.rpow_mul zero_le_two,
           ← Real.rpow_mul zero_le_two, ← Real.rpow_add two_pos, ← Real.rpow_add two_pos,
           ← Real.rpow_add two_pos, Nat.cast_sub hkj.le]; congr 1; ring
    exact (mul_le_mul_of_nonneg_left hmain (by positivity)).trans_eq <| by
      linear_combination C_hi * ‖u.block k‖ * hexp
  let b : lp (fun _ : ℕ ↦ ℝ) q := ⟨fun k ↦ ‖u.weightedBlocks k‖, (lp.memℓp _).norm⟩
  have hb_le (k : ℕ) : b k ≤ ‖b‖ :=
    (le_abs_self _).trans (by simpa [b] using lp.norm_apply_le_norm hq0 b k)
  have hg_sum (j : ℕ) : Summable fun k : ℕ ↦ ‖g_blk j k‖ := by
    rw [← summable_nat_add_iff j]
    refine ((summable_geometric_of_lt_one (by positivity) hr₁_lt).mul_left
      ((2 : ℝ) ^ (-s * j) * C_lo * ‖b‖)).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun m ↦ ?_
    have h1 := hg_lo j (m + j) (Nat.le_add_left j m); rw [Nat.add_sub_cancel] at h1
    rw [show ‖g_blk j (m + j)‖ = (2 : ℝ) ^ (-s * j) * ((2 : ℝ) ^ (s * j) * ‖g_blk j (m + j)‖) by
      rw [← mul_assoc, ← Real.rpow_add two_pos]; simp]
    exact (mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left (hb_le (m + j))
      (by positivity))) (by positivity)).trans_eq (by ring)
  let F_blk (j : ℕ) : Lp ℂ p (volume : Measure E) := ∑' k, g_blk j k
  have hD_telesc (N : ℕ) :
      ∑ k ∈ Finset.range (N + 1), D_lp k = (hGs_mem N).toLp (fun x ↦ G (s_fun N x)) := by
    induction N with
    | zero =>
      refine Lp.ext ?_; simp only [zero_add, Finset.range_one, Finset.sum_singleton]
      filter_upwards [(hd_mem0 0).coeFn_toLp, (hGs_mem 0).coeFn_toLp] with x h1 h2
      rw [h1, h2]; simp [d_fun, a_fun, hG0]
    | succ N ih =>
      rw [Finset.sum_range_succ, ih]; refine Lp.ext ?_
      filter_upwards [Lp.coeFn_add ((hGs_mem N).toLp _) (D_lp (N + 1)), (hGs_mem N).coeFn_toLp,
        (hd_mem0 (N + 1)).coeFn_toLp, (hGs_mem (N + 1)).coeFn_toLp] with x hadd h1 h2 h3
      rw [hadd, Pi.add_apply, h1, h2, h3]; dsimp [d_fun, a_fun]; ring
  have hF_coe (j : ℕ) : littlewoodPaleyBlock ℂ φ j
      ((hfG_mem.toLp (fun x ↦ G ((f : E → ℂ) x)) : Lp ℂ p (volume : Measure E)) : 𝓢'(E, ℂ)) =
      (F_blk j : 𝓢'(E, ℂ)) :=
    tendsto_nhds_unique ((((littlewoodPaleyBlock ℂ φ j).continuous.tendsto _).comp
      (((Lp.toTemperedDistributionCLM ℂ volume p).continuous.tendsto _).comp hGs_tendsto)).congr
      fun N ↦ by
        simp only [Function.comp_apply, Lp.toTemperedDistributionCLM_apply]
        rw [← hD_telesc N, Lp.toTemperedDistribution_sum, map_sum]
        exact Finset.sum_congr rfl fun k _ ↦ hg_blk j k)
      ((((hg_sum j).of_norm.hasSum.map (Lp.toTemperedDistributionCLM ℂ volume p)
        (Lp.toTemperedDistributionCLM ℂ volume p).continuous).tendsto_sum_nat).comp
        (tendsto_add_atTop_nat 1))
  obtain ⟨W, hW_nn, hW_norm, hW_ge⟩ := exists_lp_young_shift_le (by positivity) hr₁_lt
    (by positivity) hr₂_lt hClo_nn hChi_nn b (fun _ ↦ norm_nonneg _)
  have hF_bound (j : ℕ) : (2 : ℝ) ^ (s * j) * ‖F_blk j‖ ≤ W j := by
    have hsum_w := (hg_sum j).mul_left ((2 : ℝ) ^ (s * j))
    have hsum_tail : Summable fun m : ℕ ↦ r₁ ^ m * b (j + m) :=
      ((summable_geometric_of_lt_one (by positivity) hr₁_lt).mul_right ‖b‖).of_nonneg_of_le
        (fun m ↦ mul_nonneg (by positivity) (norm_nonneg _)) fun m ↦
          mul_le_mul_of_nonneg_left (hb_le (j + m)) (by positivity)
    refine (mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm (hg_sum j)) (by positivity)).trans ?_
    rw [← tsum_mul_left, ← hsum_w.sum_add_tsum_nat_add j]
    refine (add_le_add (by rw [Finset.mul_sum]; exact Finset.sum_le_sum fun k hk ↦
      (hg_hi j k (Finset.mem_range.1 hk)).trans_eq (by ring)) ?_).trans (hW_ge j)
    rw [← tsum_mul_left]
    refine (hsum_w.comp_injective (add_left_injective j)).tsum_le_tsum (fun m ↦ ?_)
      (hsum_tail.mul_left C_lo)
    have h1 := hg_lo j (m + j) (Nat.le_add_left j m); rw [Nat.add_sub_cancel] at h1
    exact h1.trans_eq (by dsimp [b]; rw [add_comm m j]; ring)
  have hmem : ((hfG_mem.toLp (fun x ↦ G ((f : E → ℂ) x)) : Lp ℂ p (volume : Measure E)) :
      𝓢'(E, ℂ)).MemBesov φ s p q := memBesov_iff.2 ⟨F_blk, hF_coe, (lp.memℓp W).mono fun j ↦ by
        rw [Real.norm_of_nonneg (by positivity)]; exact hF_bound j⟩
  refine ⟨hfG_mem, hmem.toBesovSpace, MemBesov.toDistr_toBesovSpace hmem, ?_⟩
  rw [← norm_weightedBlocks]
  exact ((lp.norm_mono hq0 fun j ↦ by
    have hwj : hmem.toBesovSpace.block j = F_blk j :=
      LinearMap.ker_eq_bot.1 Lp.ker_toTemperedDistributionCLM_eq_bot <| by
        rw [ContinuousLinearMap.coe_coe, Lp.toTemperedDistributionCLM_apply,
          Lp.toTemperedDistributionCLM_apply, coe_block, MemBesov.toDistr_toBesovSpace, hF_coe]
    rw [norm_weightedBlocks_apply, hwj, Real.norm_of_nonneg (hW_nn j)]; exact hF_bound j).trans
    hW_norm).trans (mul_le_mul_of_nonneg_left (BesovSpace.norm_abs_weightedBlocks_le u) hCtot_nn)
end MeyerComposition

/-! ### 3. Non-Vacuity Witnesses and Necessity of `G(0) = 0` -/
section Witnesses
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Nonzero Schwartz composition witness (`\label{prop:bh-besov-witnesses}`(i)).**
For every bump `φ : ContDiffBump (0 : E)`, `0 < s`, and `1 ≤ p, q ≤ ∞`, there exists a nonzero
Schwartz function `f ∈ 𝓢(E, ℂ)` whose Besov class `u ∈ B^s_{p, q}(E; ℂ)` and smooth composition
`w ∈ B^s_{p, q}(E; ℂ)` representing `x ↦ (f x) ^ 2` both have strictly positive Besov norm. -/
theorem exists_ne_zero_comp_sq_schwartz (φ : ContDiffBump (0 : E)) {s : ℝ} (hs : 0 < s)
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] :
    ∃ (f : 𝓢(E, ℂ)) (u w : BesovSpace ℂ φ s p q)
      (hf2 : MemLp (fun x : E ↦ (f x) ^ 2) p (volume : Measure E)), u.toDistr = (f : 𝓢'(E, ℂ)) ∧
      w.toDistr = ((hf2.toLp (fun x : E ↦ (f x) ^ 2) : Lp ℂ p (volume : Measure E)) : 𝓢'(E, ℂ)) ∧
      0 < ‖u‖ ∧ 0 < ‖w‖ := by
  let f : 𝓢(E, ℂ) := (φ.hasCompactSupport.comp_left Complex.ofReal_zero).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp φ.contDiff)
  have hf0_ne : f 0 ≠ 0 := by
    rw [show f 0 = (φ 0 : ℂ) from HasCompactSupport.toSchwartzMap_toFun _ _ 0,
      φ.one_of_mem_closedBall (mem_closedBall_self φ.rIn_pos.le), Complex.ofReal_one]
    exact one_ne_zero
  let u : BesovSpace ℂ φ s p q := SchwartzMap.toBesovSpaceCLM ℂ φ s p q f
  have hu_distr : u.toDistr = (f : 𝓢'(E, ℂ)) := SchwartzMap.toDistr_toBesovSpaceCLM φ s p q f
  have hu_ae : (toLpOfPosCLM ℂ φ hs p q u : E → ℂ) =ᵐ[volume] (f : E → ℂ) :=
    Lp.ae_eq_of_toTemperedDistribution_apply_eq _ f.integrable.locallyIntegrable fun ψ ↦ by
      rw [coe_toLpOfPosCLM, hu_distr]; rfl
  have hf_linf : eLpNorm (toLpOfPosCLM ℂ φ hs p q u : E → ℂ) ∞ (volume : Measure E) ≤
      ENNReal.ofReal (SchwartzMap.seminorm ℝ 0 0 f) := by
    rw [eLpNorm_congr_ae hu_ae, eLpNorm_exponent_top f.continuous.aestronglyMeasurable]
    exact eLpNormEssSup_le_of_ae_eNorm_bound (.of_forall fun x ↦ by
      rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (f.norm_le_seminorm ℝ x))
  obtain ⟨_, _, hcomp⟩ := exists_memBesov_comp_of_linfty (E := E) φ hs (G := fun z : ℂ ↦ z ^ 2)
    (contDiff_id.pow 2) (by norm_num) (apply_nonneg (SchwartzMap.seminorm ℝ 0 0) f)
  obtain ⟨hfG, w, hw_distr, -⟩ := hcomp u hf_linf
  have hf2 : MemLp (fun x : E ↦ (f x) ^ 2) p (volume : Measure E) :=
    hfG.ae_eq (hu_ae.mono fun x hx ↦ by dsimp only; rw [hx])
  have hw_distr' : w.toDistr =
      ((hf2.toLp (fun x : E ↦ (f x) ^ 2) : Lp ℂ p (volume : Measure E)) : 𝓢'(E, ℂ)) := by
    rw [hw_distr]; congr 1; refine Lp.ext ?_
    filter_upwards [hfG.coeFn_toLp, hu_ae, hf2.coeFn_toLp] with x h1 h2 h3; rw [h1, h2, h3]
  refine ⟨f, u, w, hf2, hu_distr, hw_distr', norm_pos_iff.2 fun hu0 ↦ hf0_ne <| congrFun
    ((f.continuous.ae_eq_iff_eq volume continuous_zero).1
      (hu_ae.symm.trans ((show toLpOfPosCLM ℂ φ hs p q u = 0 by rw [hu0, map_zero]) ▸
        Lp.coeFn_zero ℂ p volume))) 0, norm_pos_iff.2 fun hw0 ↦ pow_ne_zero 2 hf0_ne <| by
    have hlp0 : hf2.toLp (fun x : E ↦ (f x) ^ 2) = 0 :=
      LinearMap.ker_eq_bot.1 Lp.ker_toTemperedDistributionCLM_eq_bot <| by
        rw [ContinuousLinearMap.coe_coe, map_zero, Lp.toTemperedDistributionCLM_apply, ← hw_distr',
          hw0, toDistr_zero]
    exact congrFun (((f.continuous.pow 2).ae_eq_iff_eq volume continuous_zero).1
      (hf2.coeFn_toLp.symm.trans (hlp0 ▸ Lp.coeFn_zero ℂ p volume))) 0⟩

/-- **Necessity of `G(0) = 0` in Meyer composition (`\label{prop:bh-besov-witnesses}`(ii)).**
When `dim_ℝ E ≥ 1`, `0 < s`, and `1 ≤ p < ∞`, the constant function `1` (represented as an element
of `L^∞(E; ℂ) ↪ 𝓢'(E, ℂ)`) does not belong to `B^s_{p, q}(E; ℂ)`. -/
theorem not_memBesov_const_one_of_pos [Nontrivial E] (φ : ContDiffBump (0 : E)) {s : ℝ}
    (hs : 0 < s) {p q : ℝ≥0∞} [hp : Fact (1 ≤ p)] [Fact (1 ≤ q)] (hp_top : p ≠ (∞ : ℝ≥0∞)) :
    ¬ (((memLp_top_const (1 : ℂ)).toLp (fun _ : E ↦ (1 : ℂ)) :
        Lp ℂ (∞ : ℝ≥0∞) (volume : Measure E)) : 𝓢'(E, ℂ)).MemBesov φ s p q := by
  intro hmem; let g : Lp ℂ p volume := toLpOfPosCLM ℂ φ hs p q hmem.toBesovSpace
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp.out).ne'
  have hlt : eLpNorm (fun _ : E ↦ (1 : ℂ)) p (volume : Measure E) < (∞ : ℝ≥0∞) :=
    (Lp.memLp g).ae_eq <| (lp_ae_eq_of_toDistr_eq' g ((memLp_top_const (1 : ℂ)).toLp _)
      (by rw [coe_toLpOfPosCLM, MemBesov.toDistr_toBesovSpace])).trans
      (memLp_top_const (1 : ℂ)).coeFn_toLp
  rw [eLpNorm_const' (1 : ℂ) hp0 hp_top, measure_univ_of_isAddLeftInvariant,
    ENNReal.top_rpow_of_pos (div_pos zero_lt_one (ENNReal.toReal_pos hp0 hp_top)),
    eNorm_one, one_mul] at hlt
  exact lt_irrefl (∞ : ℝ≥0∞) hlt
end Witnesses
end TauCeti.BesovSpace
end
