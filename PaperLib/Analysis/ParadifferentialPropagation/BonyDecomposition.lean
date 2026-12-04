module

public import PaperLib.Analysis.ParadifferentialPropagation.ResonantRemainder

import TauCeti.Analysis.Distribution.SchwartzSpace.Basic
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp

/-!
# Bony's Bilinear Decomposition, Moser–Bony Tame Estimate, and Supercritical Besov Algebras

Let `E` be a finite-dimensional real inner product space equipped with Lebesgue measure and let
`F`, `F₁`, `F₂`, `F₃` be complex Banach spaces. Combining the continuity of Bony's low-high
paraproduct under `L^∞` modulation with the continuity of the near-diagonal resonant remainder for
positive smoothness `s > 0`, this module proves the exact Bony decomposition
`B(u, v) = T_B(u, v) + T_{B.flip}(v, u) + R_B(u, v)` on `L^∞ ∩ B^s_{p, q}`, the Moser–Bony tame
linear-growth estimate, supercritical and critical continuous `L^∞` embeddings of `BesovSpace`, and
Banach-algebra multiplication closure with an active `(ℝ, ℂ)` non-vacuity witness.

## Main declarations

* `TauCeti.BesovSpace.bonyDecomp_toDistr`, `TauCeti.BesovSpace.memBesov_holderL_of_linfty`,
  `TauCeti.BesovSpace.bonyDecomp_eq`: distributional and `BesovSpace` Bony bilinear decomposition
  for `u, v ∈ L^∞ ∩ B^s_{p, q}` (`0 < s`).
* `TauCeti.BesovSpace.exists_norm_bony_tame_le`: Moser–Bony tame linear-growth estimate
  `‖B(u, v)‖ ≤ C * ‖B‖ * (‖u‖_{L^∞} * ‖v‖_{B^s_{p, q}} + ‖u‖_{B^s_{p, q}} * ‖v‖_{L^∞})`.
* `TauCeti.BesovSpace.toLinftyOfSupercriticalCLM`, `TauCeti.BesovSpace.bilinearCLM`,
  `TauCeti.BesovSpace.mulCLM`, `TauCeti.BesovSpace.exists_norm_mulCLM_le`,
  `TauCeti.BesovSpace.exists_ne_zero_mulCLM_real_complex`: supercritical (`s > n / p`) and critical
  (`s = n / p`, `q = 1`) `L^∞` embedding, bilinear pairing, Banach-algebra product, and `(ℝ, ℂ)`
  non-vacuity witness.
-/

public section

noncomputable section

open Filter FourierTransform MeasureTheory Metric Module TemperedDistribution Topology
open scoped ContDiff ENNReal RealInnerProductSpace SchwartzMap

namespace TauCeti.BesovSpace

/-! ### 5. Bony's Bilinear Decomposition, Moser–Bony Tame Estimate, and Supercritical Algebra -/

section BonyTameAndAlgebra

variable {E F₁ F₂ F₃ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F₁] [NormedSpace ℂ F₁] [CompleteSpace F₁]
  [NormedAddCommGroup F₂] [NormedSpace ℂ F₂] [CompleteSpace F₂]
  [NormedAddCommGroup F₃] [NormedSpace ℂ F₃] [CompleteSpace F₃]

private theorem lp_ae_eq_of_toDistr_eq {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [CompleteSpace F] {p₁ p₂ : ℝ≥0∞} [Fact (1 ≤ p₁)] [Fact (1 ≤ p₂)]
    (f : Lp F p₁ (volume : Measure E)) (g : Lp F p₂ (volume : Measure E))
    (h : (f : 𝓢'(E, F)) = (g : 𝓢'(E, F))) :
    (f : E → F) =ᵐ[volume] (g : E → F) :=
  Lp.ae_eq_of_toTemperedDistribution_apply_eq f ((Lp.memLp g).locallyIntegrable Fact.out)
    fun ψ ↦ by rw [h, Lp.toTemperedDistribution_apply]

private theorem exists_lp_tendsto_sum_block_of_pos {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℂ F] [CompleteSpace F] {φ : ContDiffBump (0 : E)} {s : ℝ} (hs : 0 < s)
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] (u : BesovSpace F φ s p q) :
    ∃ u_p : Lp F p (volume : Measure E), (u_p : 𝓢'(E, F)) = u.toDistr ∧
      Tendsto (fun N ↦ ∑ k ∈ Finset.range N, u.block k) atTop (𝓝 u_p) := by
  have h0_eq : (0 : ℝ) = finrank ℝ E * (p.toReal⁻¹ - p.toReal⁻¹) := by ring
  let u01 := inclusionOfLT F φ p q 1 hs u
  let E_lp : BesovSpace F φ 0 p 1 →L[ℂ] Lp F p (volume : Measure E) :=
    toLpCLM F φ (le_rfl : p ≤ p) ∘L
      (copyEquiv F φ p 1 h0_eq).toContinuousLinearEquiv.toContinuousLinearMap
  refine ⟨E_lp u01, by simp [E_lp, u01],
    ((E_lp.continuous.tendsto u01).comp (tendsto_truncation ENNReal.one_ne_top u01)).congr
      fun N ↦ LinearMap.ker_eq_bot.1 Lp.ker_toTemperedDistributionCLM_eq_bot ?_⟩
  simp [E_lp, u01]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem tendsto_Ico_of_tendsto_range {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {w : ℕ → 𝓢'(E, F)} {T : 𝓢'(E, F)} (M : ℕ) (hw : ∀ k < M, w k = 0)
    (hlim : Tendsto (fun N ↦ ∑ k ∈ Finset.range N, w k) atTop (𝓝 T)) :
    Tendsto (fun N ↦ ∑ k ∈ Finset.Ico M N, w k) atTop (𝓝 T) := by
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop M] with N _
  refine (Finset.sum_subset (fun k hk ↦ Finset.mem_range.2 (Finset.mem_Ico.1 hk).2)
    fun k hk hkIco ↦ ?_).symm
  have hkN := Finset.mem_range.1 hk
  exact hw k (by rw [Finset.mem_Ico] at hkIco; omega)

private theorem tendsto_sum_resonant_truncated {φ : ContDiffBump (0 : E)} {s : ℝ} (hs : 0 < s)
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] (B : F₁ →L[ℂ] F₂ →L[ℂ] F₃)
    (u_B : BesovSpace F₁ φ s p q) (v₀ : BesovSpace F₂ φ 0 ∞ ∞) :
    Tendsto
      (fun N ↦ ∑ k ∈ Finset.range N,
        ∑ m ∈ (Finset.Ico (k + 1 - φ.bonyOffset) (k + φ.bonyOffset)).filter (· < N),
          ((B.holderL volume p ∞ p (u_B.block k) (v₀.block m) :
            Lp F₃ p (volume : Measure E)) : 𝓢'(E, F₃)))
      atTop
      (𝓝 ((resonantRemainderCLM φ (show 0 < s + 0 by linarith) p ∞ p q ∞ q B u_B v₀).toDistr)) := by
  classical
  set M := φ.bonyOffset
  have hfull_distr := tendsto_sum_resonantBlock (p₁ := p) (p₂ := ∞) (p := p)
    (q₁ := q) (q₂ := ∞) (q := q) (show 0 < s + 0 by linarith) B u_B v₀
  suffices hdiff_lp : Tendsto
      (fun N ↦ ∑ k ∈ Finset.range N,
        (Lp.resonantBlock φ B p ∞ p u_B.block v₀.block k -
          ∑ m ∈ (Finset.Ico (k + 1 - M) (k + M)).filter (· < N),
            B.holderL volume p ∞ p (u_B.block k) (v₀.block m)))
      atTop (𝓝 (0 : Lp F₃ p (volume : Measure E))) by
    have hdiff_d := ((Lp.toTemperedDistributionCLM F₃ volume p).continuous.tendsto 0).comp hdiff_lp
    rw [map_zero] at hdiff_d
    have hsub := hfull_distr.sub hdiff_d
    rw [sub_zero] at hsub
    refine hsub.congr fun N ↦ ?_
    simp only [Function.comp_apply, Lp.toTemperedDistributionCLM_apply,
      Lp.toTemperedDistribution_sum, Lp.toTemperedDistribution_sub, Finset.sum_sub_distrib,
      sub_sub_cancel]
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simp only [sub_zero]
  have h2s : (2 : ℝ) ^ (-s) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_neg_of_pos hs)
  set C₀ : ℝ := (M : ℝ) * (2 * M) * ‖B‖ * ‖u_B‖ * ‖v₀‖ * (2 : ℝ) ^ (s * M)
  have hC₀_nn : 0 ≤ C₀ := mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg
    (mul_nonneg (Nat.cast_nonneg M) (by positivity)) (norm_nonneg B))
    (norm_nonneg u_B)) (norm_nonneg v₀)) (by positivity)
  have hgeom : Tendsto (fun N : ℕ ↦ C₀ * ((2 : ℝ) ^ (-s)) ^ N) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) h2s).const_mul C₀
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun N ↦ ?_) hgeom
  let fpair : ℕ → ℕ → Lp F₃ p (volume : Measure E) :=
    fun k m ↦ B.holderL volume p ∞ p (u_B.block k) (v₀.block m)
  let tail : ℕ → Lp F₃ p (volume : Measure E) := fun k ↦
    ∑ m ∈ (Finset.Ico (k + 1 - M) (k + M)).filter (fun m ↦ ¬m < N), fpair k m
  have hdiff_eq (k : ℕ) :
      Lp.resonantBlock φ B p ∞ p u_B.block v₀.block k -
        ∑ m ∈ (Finset.Ico (k + 1 - M) (k + M)).filter (· < N), fpair k m = tail k := by
    rw [Lp.resonantBlock_apply]
    exact sub_eq_of_eq_add'
      (Finset.sum_filter_add_sum_filter_not (Finset.Ico (k + 1 - M) (k + M)) (· < N)
        (fpair k)).symm
  have htail_zero (k : ℕ) (hk : k + M ≤ N) : tail k = 0 :=
    Finset.sum_eq_zero fun m hm ↦ by
      have hm1 := Finset.mem_Ico.1 (Finset.mem_filter.1 hm).1
      have hm2 := (Finset.mem_filter.1 hm).2
      omega
  have hsplit_N :
      ∑ k ∈ Finset.range N,
        (Lp.resonantBlock φ B p ∞ p u_B.block v₀.block k -
          ∑ m ∈ (Finset.Ico (k + 1 - M) (k + M)).filter (· < N), fpair k m) =
      ∑ k ∈ Finset.Ico (N - M) N, tail k := by
    simp_rw [hdiff_eq]
    refine (Finset.sum_subset (fun k hk ↦ Finset.mem_range.2 (Finset.mem_Ico.1 hk).2)
      fun k hk hkIco ↦ ?_).symm
    have hkN := Finset.mem_range.1 hk
    exact htail_zero k (by rw [Finset.mem_Ico] at hkIco; omega)
  change ‖∑ k ∈ Finset.range N,
    (Lp.resonantBlock φ B p ∞ p u_B.block v₀.block k -
      ∑ m ∈ (Finset.Ico (k + 1 - M) (k + M)).filter (· < N), fpair k m)‖ ≤ _
  rw [hsplit_N]
  set K_N : ℝ := (2 * M) * ‖B‖ * ‖u_B‖ * ‖v₀‖ * (2 : ℝ) ^ (s * M) * ((2 : ℝ) ^ (-s)) ^ N
  have hKN_nn : 0 ≤ K_N := mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg
    (mul_nonneg (by positivity) (norm_nonneg B)) (norm_nonneg u_B)) (norm_nonneg v₀))
    (by positivity)) (by positivity)
  have hterm_k (k : ℕ) (hk : k ∈ Finset.Ico (N - M) N) : ‖tail k‖ ≤ K_N := by
    have hkN : N ≤ k + M := by have := (Finset.mem_Ico.1 hk).1; omega
    have hub_k : ‖u_B.block k‖ ≤ ‖u_B‖ * (2 : ℝ) ^ (s * M) * ((2 : ℝ) ^ (-s)) ^ N := by
      have h1 : ‖u_B.block k‖ ≤ (2 : ℝ) ^ (-s * k) * ‖u_B‖ := by
        calc ‖u_B.block k‖ = (2 : ℝ) ^ (-s * k) * ((2 : ℝ) ^ (s * k) * ‖u_B.block k‖) := by
              rw [← mul_assoc, ← Real.rpow_add two_pos]; simp
          _ ≤ (2 : ℝ) ^ (-s * k) * ‖u_B‖ :=
              mul_le_mul_of_nonneg_left (rpow_mul_norm_block_le u_B k) (by positivity)
      have h2 : (2 : ℝ) ^ (-s * k) ≤ (2 : ℝ) ^ (s * M) * ((2 : ℝ) ^ (-s)) ^ N := by
        rw [← Real.rpow_mul_natCast zero_le_two, ← Real.rpow_add two_pos]
        refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
        have hNM : (N : ℝ) ≤ (k : ℝ) + (M : ℝ) := by exact_mod_cast hkN
        nlinarith
      exact h1.trans ((mul_le_mul_of_nonneg_right h2 (norm_nonneg u_B)).trans_eq (by ring))
    have hcard_m :
        (((Finset.Ico (k + 1 - M) (k + M)).filter (fun m ↦ ¬m < N)).card : ℝ) ≤ 2 * M := by
      have h1 := Finset.card_le_card (Finset.filter_subset (fun m ↦ ¬m < N)
        (Finset.Ico (k + 1 - M) (k + M)))
      have h2 : (Finset.Ico (k + 1 - M) (k + M)).card ≤ 2 * M := by rw [Nat.card_Ico]; omega
      exact_mod_cast h1.trans h2
    dsimp only [tail]
    calc ‖∑ m ∈ (Finset.Ico (k + 1 - M) (k + M)).filter (fun m ↦ ¬m < N), fpair k m‖
        ≤ ∑ _m ∈ (Finset.Ico (k + 1 - M) (k + M)).filter (fun m ↦ ¬m < N),
            ‖B‖ * ‖u_B.block k‖ * ‖v₀‖ :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ ↦ by
            dsimp only [fpair]
            rw [ContinuousLinearMap.holderL_apply_apply]
            have hv_m : ‖v₀.block m‖ ≤ ‖v₀‖ := by simpa using rpow_mul_norm_block_le v₀ m
            exact (B.norm_holder_apply_apply_le _ _).trans
              (mul_le_mul_of_nonneg_left hv_m (mul_nonneg (norm_nonneg B) (norm_nonneg _))))
      _ = (((Finset.Ico (k + 1 - M) (k + M)).filter (fun m ↦ ¬m < N)).card : ℝ) *
            (‖B‖ * ‖u_B.block k‖ * ‖v₀‖) := by simp
      _ ≤ (2 * M) * (‖B‖ * (‖u_B‖ * (2 : ℝ) ^ (s * M) * ((2 : ℝ) ^ (-s)) ^ N) * ‖v₀‖) :=
          mul_le_mul hcard_m
            (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hub_k (norm_nonneg B)) (norm_nonneg v₀))
            (mul_nonneg (mul_nonneg (norm_nonneg B) (norm_nonneg _)) (norm_nonneg v₀))
            (Nat.cast_nonneg (2 * M) |>.trans_eq (by push_cast; rfl))
      _ = K_N := by dsimp only [K_N]; ring
  have hcard_k : ((Finset.Ico (N - M) N).card : ℝ) ≤ M := by
    rw [Nat.card_Ico]; exact_mod_cast (by omega : N - (N - M) ≤ M)
  calc ‖∑ k ∈ Finset.Ico (N - M) N, tail k‖
      ≤ ∑ _k ∈ Finset.Ico (N - M) N, K_N := (norm_sum_le _ _).trans (Finset.sum_le_sum hterm_k)
    _ = ((Finset.Ico (N - M) N).card : ℝ) * K_N := by simp
    _ ≤ (M : ℝ) * K_N := mul_le_mul_of_nonneg_right hcard_k hKN_nn
    _ = C₀ * ((2 : ℝ) ^ (-s)) ^ N := by dsimp only [C₀, K_N]; ring

private theorem exists_bony_tame_besov (φ : ContDiffBump (0 : E)) {s : ℝ} (hs : 0 < s) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {G₁ G₂ G₃ : Type*}
      [NormedAddCommGroup G₁] [NormedSpace ℂ G₁] [CompleteSpace G₁]
      [NormedAddCommGroup G₂] [NormedSpace ℂ G₂] [CompleteSpace G₂]
      [NormedAddCommGroup G₃] [NormedSpace ℂ G₃] [CompleteSpace G₃]
      {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
      (B : G₁ →L[ℂ] G₂ →L[ℂ] G₃)
      (u_inf : Lp G₁ ∞ (volume : Measure E)) (u_B : BesovSpace G₁ φ s p q)
      (v_inf : Lp G₂ ∞ (volume : Measure E)) (v_B : BesovSpace G₂ φ s p q),
      (u_inf : 𝓢'(E, G₁)) = u_B.toDistr →
      (v_inf : 𝓢'(E, G₂)) = v_B.toDistr →
      let w : BesovSpace G₃ φ s p q :=
        paraproductLinftyCLM φ s p q B u_inf v_B +
          paraproductLinftyCLM φ s p q B.flip v_inf u_B +
          copyEquiv G₃ φ p q (add_zero s)
            (resonantRemainderCLM φ (show 0 < s + 0 by linarith) p ∞ p q ∞ q B u_B
              (Lp.toBesovSpaceCLM G₂ φ ∞ v_inf))
      ((B.holderL volume ∞ ∞ ∞ u_inf v_inf : Lp G₃ ∞ (volume : Measure E)) : 𝓢'(E, G₃)) =
        w.toDistr ∧
      ‖w‖ ≤ C * ‖B‖ * (‖u_inf‖ * ‖v_B‖ + ‖u_B‖ * ‖v_inf‖) := by
  obtain ⟨C₁, hC₁, hpara₁⟩ := exists_norm_paraproductLinftyCLM_le (E := E) φ s
  obtain ⟨C₁', _, hpara₂⟩ := exists_norm_paraproductLinftyCLM_le (E := E) φ s
  obtain ⟨C₂, hC₂, hres⟩ :=
    exists_norm_resonantRemainderCLM_le (E := E) φ (s₁ := s) (s₂ := 0) (by linarith)
  obtain ⟨K_inf, hK_inf, htoB⟩ := Lp.exists_norm_toBesovSpaceCLM_le (E := E) φ
  set C : ℝ := max C₁ (C₁' + C₂ * K_inf)
  have hC0 : 0 ≤ C := le_max_of_le_left hC₁
  refine ⟨C, hC0,
    fun {G₁ G₂ G₃} _ _ _ _ _ _ _ _ _ {p q} _ _ B u_inf u_B v_inf v_B hu hv ↦ ?_⟩
  dsimp only
  set w₁ := paraproductLinftyCLM φ s p q B u_inf v_B
  set w₂ := paraproductLinftyCLM φ s p q B.flip v_inf u_B
  set v₀ := Lp.toBesovSpaceCLM G₂ φ ∞ v_inf
  set w₃ := copyEquiv G₃ φ p q (add_zero s)
    (resonantRemainderCLM φ (show 0 < s + 0 by linarith) p ∞ p q ∞ q B u_B v₀)
  refine ⟨?_, ?_⟩
  · -- Distributional Bony identity via partial-sum telescoping as `N → ∞`
    have hu_blk (j : ℕ) :
        ((Lp.toBesovSpaceCLM G₁ φ ∞ u_inf).block j : E → G₁) =ᵐ[volume] (u_B.block j : E → G₁) :=
      lp_ae_eq_of_toDistr_eq _ _ (by rw [Lp.coe_block_toBesovSpaceCLM, coe_block, hu])
    have hv_blk (m : ℕ) : (v₀.block m : E → G₂) =ᵐ[volume] (v_B.block m : E → G₂) :=
      lp_ae_eq_of_toDistr_eq _ _ (by rw [Lp.coe_block_toBesovSpaceCLM, coe_block, hv])
    obtain ⟨u_p, hu_p_distr, hSu_lim⟩ := exists_lp_tendsto_sum_block_of_pos hs u_B
    obtain ⟨v_p, hv_p_distr, hSv_lim⟩ := exists_lp_tendsto_sum_block_of_pos hs v_B
    have hu_ae : (u_p : E → G₁) =ᵐ[volume] (u_inf : E → G₁) :=
      lp_ae_eq_of_toDistr_eq u_p u_inf (hu_p_distr.trans hu.symm)
    have hv_ae : (v_p : E → G₂) =ᵐ[volume] (v_inf : E → G₂) :=
      lp_ae_eq_of_toDistr_eq v_p v_inf (hv_p_distr.trans hv.symm)
    let Su_p : ℕ → Lp G₁ p (volume : Measure E) := fun N ↦ ∑ k ∈ Finset.range N, u_B.block k
    let Sv_p : ℕ → Lp G₂ p (volume : Measure E) := fun N ↦ ∑ m ∈ Finset.range N, v_B.block m
    let Su_inf : ℕ → Lp G₁ ∞ (volume : Measure E) :=
      fun N ↦ ∑ k ∈ Finset.range N, (Lp.toBesovSpaceCLM G₁ φ ∞ u_inf).block k
    let Sv_inf : ℕ → Lp G₂ ∞ (volume : Measure E) := fun N ↦ ∑ m ∈ Finset.range N, v₀.block m
    obtain ⟨K₀, hK₀, hlow⟩ := Lp.exists_norm_sum_block_toBesovSpaceCLM_le (E := E) φ
    have hSu_inf_bdd (N : ℕ) : ‖Su_inf N‖ ≤ K₀ * ‖u_inf‖ := by
      rcases N with _ | N
      · simp [Su_inf, mul_nonneg hK₀ (norm_nonneg _)]
      · exact hlow N u_inf
    have hSu_ae (N : ℕ) : (Su_p N : E → G₁) =ᵐ[volume] (Su_inf N : E → G₁) :=
      lp_ae_eq_of_toDistr_eq _ _ <| by simp [Su_p, Su_inf, hu]
    have hSv_ae (N : ℕ) : (Sv_p N : E → G₂) =ᵐ[volume] (Sv_inf N : E → G₂) :=
      lp_ae_eq_of_toDistr_eq _ _ <| by simp [Sv_p, Sv_inf, v₀, hv]
    -- Convergence of `B(Su_inf N, Sv_p N)` to `B(u_p, v_inf)` in `L^p`
    have hprod_lim : Tendsto
        (fun N ↦ B.holderL volume ∞ p p (Su_inf N) (Sv_p N))
        atTop (𝓝 (B.holderL volume p ∞ p u_p v_inf)) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      have hterm1 : Tendsto
          (fun N ↦ ‖B‖ * (K₀ * ‖u_inf‖) * ‖Sv_p N - v_p‖ +
            ‖B‖ * ‖Su_p N - u_p‖ * ‖v_inf‖)
          atTop (𝓝 0) := by
        simpa using
          (((tendsto_iff_norm_sub_tendsto_zero.1 hSv_lim).const_mul
              (‖B‖ * (K₀ * ‖u_inf‖))).add
            (((tendsto_iff_norm_sub_tendsto_zero.1 hSu_lim).const_mul ‖B‖).mul_const ‖v_inf‖))
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun N ↦ ?_) hterm1
      have hmid_eq : B.holderL volume ∞ p p (Su_inf N) v_p =
          B.holderL volume p ∞ p (Su_p N) v_inf :=
        Lp.ext <| by
          rw [ContinuousLinearMap.holderL_apply_apply, ContinuousLinearMap.holderL_apply_apply]
          filter_upwards [B.coeFn_holder (p := ∞) (q := p) (r := p) (μ := volume) (Su_inf N) v_p,
            B.coeFn_holder (p := p) (q := ∞) (r := p) (μ := volume) (Su_p N) v_inf,
            hSu_ae N, hv_ae] with x h1 h2 hx₁ hx₂
          rw [h1, h2, hx₁, hx₂]
      have hsplit : B.holderL volume ∞ p p (Su_inf N) (Sv_p N) -
          B.holderL volume p ∞ p u_p v_inf =
          B.holderL volume ∞ p p (Su_inf N) (Sv_p N - v_p) +
            B.holderL volume p ∞ p (Su_p N - u_p) v_inf := by
        rw [map_sub, ContinuousLinearMap.map_sub₂, hmid_eq, sub_add_sub_cancel]
      rw [hsplit]
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [ContinuousLinearMap.holderL_apply_apply]
        exact (B.norm_holder_apply_apply_le _ _).trans
          (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (hSu_inf_bdd N) (norm_nonneg B)) (norm_nonneg _))
      · rw [ContinuousLinearMap.holderL_apply_apply]
        exact B.norm_holder_apply_apply_le _ _
    have hprod_distr_lim : Tendsto
        (fun N ↦ ((B.holderL volume ∞ p p (Su_inf N) (Sv_p N) :
          Lp G₃ p (volume : Measure E)) : 𝓢'(E, G₃)))
        atTop (𝓝 ((B.holderL volume ∞ ∞ ∞ u_inf v_inf :
          Lp G₃ ∞ (volume : Measure E)) : 𝓢'(E, G₃))) := by
      have h_eq_distr : ((B.holderL volume p ∞ p u_p v_inf :
          Lp G₃ p (volume : Measure E)) : 𝓢'(E, G₃)) =
          ((B.holderL volume ∞ ∞ ∞ u_inf v_inf :
            Lp G₃ ∞ (volume : Measure E)) : 𝓢'(E, G₃)) := by
        ext ψ
        rw [Lp.toTemperedDistribution_apply, Lp.toTemperedDistribution_apply]
        refine integral_congr_ae ?_
        rw [ContinuousLinearMap.holderL_apply_apply, ContinuousLinearMap.holderL_apply_apply]
        filter_upwards [B.coeFn_holder (p := p) (q := ∞) (r := p) (μ := volume) u_p v_inf,
          B.coeFn_holder (p := ∞) (q := ∞) (r := ∞) (μ := volume) u_inf v_inf,
          hu_ae] with x h1 h2 hx
        rw [h1, h2, hx]
      exact h_eq_distr ▸
        (((Lp.toTemperedDistributionCLM G₃ volume p).continuous.tendsto _).comp hprod_lim)
    -- Match each of the three pieces in `Lp.sum_holderL_eq_paraproduct_add_resonant`
    have hflip_block_eq (m : ℕ) :
        Lp.paraproductBlock φ B.flip p ∞ p v_B.block
          (Lp.toBesovSpaceCLM G₁ φ ∞ u_inf).block m =
        Lp.paraproductBlock φ B.flip ∞ p p v₀.block u_B.block m := by
      by_cases hm : m < φ.bonyOffset
      · simp [hm]
      · have hmle : φ.bonyOffset ≤ m := not_lt.1 hm
        rw [Lp.paraproductBlock_of_le _ _ hmle, Lp.paraproductBlock_of_le _ _ hmle]
        refine Lp.ext ?_
        rw [ContinuousLinearMap.holderL_apply_apply, ContinuousLinearMap.holderL_apply_apply]
        have hsum_v :
            ((∑ j ∈ Finset.range (m - φ.bonyOffset + 1), v_B.block j :
              Lp G₂ p volume) : E → G₂) =ᵐ[volume]
            ((∑ j ∈ Finset.range (m - φ.bonyOffset + 1), v₀.block j :
              Lp G₂ ∞ volume) : E → G₂) :=
          lp_ae_eq_of_toDistr_eq _ _ <| by
            simp [v₀, Lp.toTemperedDistribution_sum, coe_block, hv]
        filter_upwards [B.flip.coeFn_holder (p := p) (q := ∞) (r := p) (μ := volume) _ _,
          B.flip.coeFn_holder (p := ∞) (q := p) (r := p) (μ := volume) _ _,
          hsum_v, hu_blk m] with x h1 h2 hx₁ hx₂
        rw [h1, h2, hx₁, hx₂]
    have hres_pair_eq (k m : ℕ) :
        B.holderL volume ∞ p p ((Lp.toBesovSpaceCLM G₁ φ ∞ u_inf).block k) (v_B.block m) =
        B.holderL volume p ∞ p (u_B.block k) (v₀.block m) := by
      refine Lp.ext ?_
      rw [ContinuousLinearMap.holderL_apply_apply, ContinuousLinearMap.holderL_apply_apply]
      filter_upwards [B.coeFn_holder (p := ∞) (q := p) (r := p) (μ := volume) _ _,
        B.coeFn_holder (p := p) (q := ∞) (r := p) (μ := volume) _ _,
        hu_blk k, hv_blk m] with x h1 h2 hx₁ hx₂
      rw [h1, h2, hx₁, hx₂]
    let M := φ.bonyOffset
    have hres_trunc_lim : Tendsto
        (fun N ↦ ∑ k ∈ Finset.range N,
          ∑ m ∈ (Finset.Ico (k + 1 - M) (k + M)).filter (· < N),
            ((B.holderL volume p ∞ p (u_B.block k) (v₀.block m) :
              Lp G₃ p (volume : Measure E)) : 𝓢'(E, G₃)))
        atTop (𝓝 w₃.toDistr) := by
      dsimp only [w₃]
      rw [toDistr_copyEquiv]
      exact tendsto_sum_resonant_truncated hs B u_B v₀
    have hpara1_lim := tendsto_Ico_of_tendsto_range M
      (fun k hk ↦ by simp [Lp.paraproductBlock_of_lt _ _ hk])
      (tendsto_sum_paraproductBlock_linfty B u_inf v_B)
    have hpara2_lim : Tendsto
        (fun N ↦ ∑ m ∈ Finset.Ico M N,
          ((Lp.paraproductBlock φ B.flip p ∞ p v_B.block
            (Lp.toBesovSpaceCLM G₁ φ ∞ u_inf).block m :
            Lp G₃ p (volume : Measure E)) : 𝓢'(E, G₃)))
        atTop (𝓝 w₂.toDistr) := by
      simp_rw [hflip_block_eq]
      exact tendsto_Ico_of_tendsto_range M
        (fun k hk ↦ by simp [Lp.paraproductBlock_of_lt _ _ hk])
        (tendsto_sum_paraproductBlock_linfty B.flip v_inf u_B)
    have hrhs_lim : Tendsto
        (fun N ↦ ((B.holderL volume ∞ p p (Su_inf N) (Sv_p N) :
          Lp G₃ p (volume : Measure E)) : 𝓢'(E, G₃)))
        atTop (𝓝 (w₁ + w₂ + w₃).toDistr) := by
      rw [toDistr_add, toDistr_add]
      refine ((hpara1_lim.add hpara2_lim).add hres_trunc_lim).congr fun N ↦ ?_
      dsimp only [Su_inf, Sv_p]
      rw [Lp.sum_holderL_eq_paraproduct_add_resonant, Lp.toTemperedDistribution_add,
        Lp.toTemperedDistribution_add, Lp.toTemperedDistribution_sum,
        Lp.toTemperedDistribution_sum, Lp.toTemperedDistribution_sum]
      congr 1
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Lp.toTemperedDistribution_sum]
      exact Finset.sum_congr rfl fun m _ ↦ by rw [← hres_pair_eq]
    exact tendsto_nhds_unique hprod_distr_lim hrhs_lim
  · -- Moser–Bony tame linear-growth estimate
    have hw₁_le : ‖w₁‖ ≤ C₁ * ‖B‖ * ‖u_inf‖ * ‖v_B‖ := hpara₁ B u_inf v_B
    have hw₂_le : ‖w₂‖ ≤ C₁' * ‖B‖ * ‖v_inf‖ * ‖u_B‖ := by
      have h := hpara₂ B.flip v_inf u_B
      rwa [ContinuousLinearMap.opNorm_flip] at h
    have hw₃_le : ‖w₃‖ ≤ (C₂ * K_inf) * ‖B‖ * ‖u_B‖ * ‖v_inf‖ := by
      dsimp only [w₃]
      rw [copyEquiv_apply, norm_copy]
      have h1 := hres (p₁ := p) (p₂ := ∞) (p := p) (q₁ := q) (q₂ := ∞) (q := q) B u_B v₀
      have hv₀_le : ‖v₀‖ ≤ K_inf * ‖v_inf‖ := htoB v_inf
      exact (h1.trans (mul_le_mul_of_nonneg_left hv₀_le
        (mul_nonneg (mul_nonneg hC₂ (norm_nonneg B)) (norm_nonneg u_B)))).trans_eq (by ring)
    have hnn₁ : 0 ≤ ‖B‖ * ‖u_inf‖ * ‖v_B‖ :=
      mul_nonneg (mul_nonneg (norm_nonneg B) (norm_nonneg u_inf)) (norm_nonneg v_B)
    have hnn₂ : 0 ≤ ‖B‖ * ‖u_B‖ * ‖v_inf‖ :=
      mul_nonneg (mul_nonneg (norm_nonneg B) (norm_nonneg u_B)) (norm_nonneg v_inf)
    calc ‖w₁ + w₂ + w₃‖
        ≤ ‖w₁‖ + ‖w₂‖ + ‖w₃‖ := norm_add₃_le
      _ ≤ C₁ * ‖B‖ * ‖u_inf‖ * ‖v_B‖ +
            C₁' * ‖B‖ * ‖v_inf‖ * ‖u_B‖ +
            (C₂ * K_inf) * ‖B‖ * ‖u_B‖ * ‖v_inf‖ := add_le_add (add_le_add hw₁_le hw₂_le) hw₃_le
      _ = C₁ * (‖B‖ * ‖u_inf‖ * ‖v_B‖) +
            (C₁' + C₂ * K_inf) * (‖B‖ * ‖u_B‖ * ‖v_inf‖) := by ring
      _ ≤ C * (‖B‖ * ‖u_inf‖ * ‖v_B‖) + C * (‖B‖ * ‖u_B‖ * ‖v_inf‖) :=
          add_le_add
            (mul_le_mul_of_nonneg_right (le_max_left _ _) hnn₁)
            (mul_le_mul_of_nonneg_right (le_max_right _ _) hnn₂)
      _ = C * ‖B‖ * (‖u_inf‖ * ‖v_B‖ + ‖u_B‖ * ‖v_inf‖) := by ring

/-- **Distributional Bony bilinear decomposition on `L^∞ ∩ B^s_{p, q}` (`0 < s`).**
For `0 < s`, `1 ≤ p, q ≤ ∞`, `u ∈ L^∞(E; F₁) ∩ B^s_{p, q}(E; F₁)`, and
`v ∈ L^∞(E; F₂) ∩ B^s_{p, q}(E; F₂)`, the pointwise pairing `B(u, v)` decomposes in `𝓢'(E, F₃)` as
`T_B(u, v) + T_{B.flip}(v, u) + R_B(u, v)`. -/
theorem bonyDecomp_toDistr {φ : ContDiffBump (0 : E)} {s : ℝ} (hs : 0 < s)
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] (B : F₁ →L[ℂ] F₂ →L[ℂ] F₃)
    {u_inf : Lp F₁ ∞ (volume : Measure E)} {u_B : BesovSpace F₁ φ s p q}
    {v_inf : Lp F₂ ∞ (volume : Measure E)} {v_B : BesovSpace F₂ φ s p q}
    (hu : (u_inf : 𝓢'(E, F₁)) = u_B.toDistr) (hv : (v_inf : 𝓢'(E, F₂)) = v_B.toDistr) :
    ((B.holderL volume ∞ ∞ ∞ u_inf v_inf : Lp F₃ ∞ (volume : Measure E)) : 𝓢'(E, F₃)) =
      (paraproductLinftyCLM φ s p q B u_inf v_B).toDistr +
        (paraproductLinftyCLM φ s p q B.flip v_inf u_B).toDistr +
        (resonantRemainderCLM φ (show 0 < s + 0 by linarith) p ∞ p q ∞ q B u_B
          (Lp.toBesovSpaceCLM F₂ φ ∞ v_inf)).toDistr := by
  have h := ((exists_bony_tame_besov (E := E) φ hs).choose_spec.2
    (p := p) (q := q) B u_inf u_B v_inf v_B hu hv).1
  rwa [toDistr_add, toDistr_add, toDistr_copyEquiv] at h

/-- **Membership of `B(u, v)` in `B^s_{p, q}` for `u, v ∈ L^∞ ∩ B^s_{p, q}` (`0 < s`).** -/
theorem memBesov_holderL_of_linfty {φ : ContDiffBump (0 : E)} {s : ℝ} (hs : 0 < s)
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] (B : F₁ →L[ℂ] F₂ →L[ℂ] F₃)
    {u_inf : Lp F₁ ∞ (volume : Measure E)} {u_B : BesovSpace F₁ φ s p q}
    {v_inf : Lp F₂ ∞ (volume : Measure E)} {v_B : BesovSpace F₂ φ s p q}
    (hu : (u_inf : 𝓢'(E, F₁)) = u_B.toDistr) (hv : (v_inf : 𝓢'(E, F₂)) = v_B.toDistr) :
    ((B.holderL volume ∞ ∞ ∞ u_inf v_inf : Lp F₃ ∞ (volume : Measure E)) :
      𝓢'(E, F₃)).MemBesov φ s p q := by
  have h := ((exists_bony_tame_besov (E := E) φ hs).choose_spec.2
    (p := p) (q := q) B u_inf u_B v_inf v_B hu hv).1
  rw [h]
  exact BesovSpace.memBesov_toDistr _

/-- **Exact Bony decomposition in `BesovSpace F₃ φ s p q` (`0 < s`).** -/
theorem bonyDecomp_eq {φ : ContDiffBump (0 : E)} {s : ℝ} (hs : 0 < s)
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] (B : F₁ →L[ℂ] F₂ →L[ℂ] F₃)
    {u_inf : Lp F₁ ∞ (volume : Measure E)} {u_B : BesovSpace F₁ φ s p q}
    {v_inf : Lp F₂ ∞ (volume : Measure E)} {v_B : BesovSpace F₂ φ s p q}
    (hu : (u_inf : 𝓢'(E, F₁)) = u_B.toDistr) (hv : (v_inf : 𝓢'(E, F₂)) = v_B.toDistr) :
    (memBesov_holderL_of_linfty hs B hu hv).toBesovSpace =
      paraproductLinftyCLM φ s p q B u_inf v_B +
        paraproductLinftyCLM φ s p q B.flip v_inf u_B +
        copyEquiv F₃ φ p q (add_zero s)
          (resonantRemainderCLM φ (show 0 < s + 0 by linarith) p ∞ p q ∞ q B u_B
            (Lp.toBesovSpaceCLM F₂ φ ∞ v_inf)) :=
  ext <| (MemBesov.toDistr_toBesovSpace _).trans <|
    (bonyDecomp_toDistr hs B hu hv).trans <| by simp

/-- **Moser–Bony tame linear-growth estimate on `L^∞ ∩ B^s_{p, q}` (`0 < s`).**
There exists `C ≥ 0` depending only on `E`, `φ`, and `s` (`0 < s`) such that for all
`u ∈ L^∞(E; F₁) ∩ B^s_{p, q}(E; F₁)` and `v ∈ L^∞(E; F₂) ∩ B^s_{p, q}(E; F₂)`,
`‖B(u, v)‖_{B^s_{p, q}} ≤ C * ‖B‖ * (‖u‖_{L^∞} * ‖v‖_{B^s_{p, q}} + ‖u‖_{B^s_{p, q}} * ‖v‖_{L^∞})`.
-/
theorem exists_norm_bony_tame_le (φ : ContDiffBump (0 : E)) {s : ℝ} (hs : 0 < s) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {G₁ G₂ G₃ : Type*}
      [NormedAddCommGroup G₁] [NormedSpace ℂ G₁] [CompleteSpace G₁]
      [NormedAddCommGroup G₂] [NormedSpace ℂ G₂] [CompleteSpace G₂]
      [NormedAddCommGroup G₃] [NormedSpace ℂ G₃] [CompleteSpace G₃]
      {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
      (B : G₁ →L[ℂ] G₂ →L[ℂ] G₃)
      {u_inf : Lp G₁ ∞ (volume : Measure E)} {u_B : BesovSpace G₁ φ s p q}
      {v_inf : Lp G₂ ∞ (volume : Measure E)} {v_B : BesovSpace G₂ φ s p q}
      (hu : (u_inf : 𝓢'(E, G₁)) = u_B.toDistr)
      (hv : (v_inf : 𝓢'(E, G₂)) = v_B.toDistr),
      ‖(memBesov_holderL_of_linfty hs B hu hv).toBesovSpace‖ ≤
        C * ‖B‖ * (‖u_inf‖ * ‖v_B‖ + ‖u_B‖ * ‖v_inf‖) := by
  obtain ⟨C, hC0, htame⟩ := exists_bony_tame_besov (E := E) φ hs
  refine ⟨C, hC0,
    fun {_ _ _} _ _ _ _ _ _ _ _ _ {p q} _ _ B {u_inf u_B v_inf v_B} hu hv ↦ ?_⟩
  rw [bonyDecomp_eq hs B hu hv]
  exact (htame (p := p) (q := q) B u_inf u_B v_inf v_B hu hv).2

/-- **Supercritical and critical continuous `L^∞` embedding of `BesovSpace`.**
Whenever `finrank ℝ E * p.toReal⁻¹ < s` or (`s = finrank ℝ E * p.toReal⁻¹` and `q = 1`),
`BesovSpace F φ s p q` embeds continuously into `Lp F ∞ (volume : Measure E)`. -/
def toLinftyOfSupercriticalCLM (F : Type*) [NormedAddCommGroup F] [NormedSpace ℂ F]
    [CompleteSpace F] (φ : ContDiffBump (0 : E)) {s : ℝ} {p q : ℝ≥0∞}
    [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (h : (finrank ℝ E : ℝ) * p.toReal⁻¹ < s ∨ s = (finrank ℝ E : ℝ) * p.toReal⁻¹ ∧ q = 1) :
    BesovSpace F φ s p q →L[ℂ] Lp F ∞ (volume : Measure E) :=
  if hlt : (finrank ℝ E : ℝ) * p.toReal⁻¹ < s then
    toLinftyCLM F φ p ∘L inclusionOfLT F φ p q 1 hlt
  else
    have heq : s = (finrank ℝ E : ℝ) * p.toReal⁻¹ ∧ q = 1 := h.resolve_left hlt
    toLinftyCLM F φ p ∘L
      inclusion F φ p le_rfl (le_of_eq heq.2) ∘L
      (copyEquiv F φ p q heq.1).toContinuousLinearEquiv.toContinuousLinearMap

/-- Explicit definition of `TauCeti.BesovSpace.toLinftyOfSupercriticalCLM`. -/
theorem toLinftyOfSupercriticalCLM_def (F : Type*) [NormedAddCommGroup F] [NormedSpace ℂ F]
    [CompleteSpace F] (φ : ContDiffBump (0 : E)) {s : ℝ} {p q : ℝ≥0∞}
    [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (h : (finrank ℝ E : ℝ) * p.toReal⁻¹ < s ∨ s = (finrank ℝ E : ℝ) * p.toReal⁻¹ ∧ q = 1) :
    toLinftyOfSupercriticalCLM F φ h =
      if hlt : (finrank ℝ E : ℝ) * p.toReal⁻¹ < s then
        toLinftyCLM F φ p ∘L inclusionOfLT F φ p q 1 hlt
      else
        have heq : s = (finrank ℝ E : ℝ) * p.toReal⁻¹ ∧ q = 1 := h.resolve_left hlt
        toLinftyCLM F φ p ∘L
          inclusion F φ p le_rfl (le_of_eq heq.2) ∘L
          (copyEquiv F φ p q heq.1).toContinuousLinearEquiv.toContinuousLinearMap := by
  rfl

/-- Distributional compatibility of `toLinftyOfSupercriticalCLM` with `BesovSpace.toDistr`. -/
@[simp, grind =]
theorem coe_toLinftyOfSupercriticalCLM {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [CompleteSpace F] {φ : ContDiffBump (0 : E)} {s : ℝ} {p q : ℝ≥0∞}
    [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (h : (finrank ℝ E : ℝ) * p.toReal⁻¹ < s ∨ s = (finrank ℝ E : ℝ) * p.toReal⁻¹ ∧ q = 1)
    (u : BesovSpace F φ s p q) :
    ((toLinftyOfSupercriticalCLM F φ h u : Lp F ∞ (volume : Measure E)) : 𝓢'(E, F)) =
      u.toDistr := by
  rw [toLinftyOfSupercriticalCLM_def]
  split_ifs with hlt <;> simp

/-- **Supercritical/critical continuous bilinear pairing on `BesovSpace` (`0 < s`).**
When `0 < s` and either `finrank ℝ E * p.toReal⁻¹ < s` or (`s = finrank ℝ E * p.toReal⁻¹` and
`q = 1`), any continuous bilinear map `B : F₁ →L[ℂ] F₂ →L[ℂ] F₃` induces a continuous bilinear
operator `B^s_{p, q}(E; F₁) →L[ℂ] B^s_{p, q}(E; F₂) →L[ℂ] B^s_{p, q}(E; F₃)`. -/
def bilinearCLM (φ : ContDiffBump (0 : E)) {s : ℝ} (hs : 0 < s)
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (h : (finrank ℝ E : ℝ) * p.toReal⁻¹ < s ∨ s = (finrank ℝ E : ℝ) * p.toReal⁻¹ ∧ q = 1)
    (B : F₁ →L[ℂ] F₂ →L[ℂ] F₃) :
    BesovSpace F₁ φ s p q →L[ℂ] BesovSpace F₂ φ s p q →L[ℂ] BesovSpace F₃ φ s p q :=
  let ι₁ := toLinftyOfSupercriticalCLM F₁ φ h
  let ι₂ := toLinftyOfSupercriticalCLM F₂ φ h
  let f : BesovSpace F₁ φ s p q → BesovSpace F₂ φ s p q → BesovSpace F₃ φ s p q :=
    fun u v ↦ paraproductLinftyCLM φ s p q B (ι₁ u) v +
      paraproductLinftyCLM φ s p q B.flip (ι₂ v) u +
      copyEquiv F₃ φ p q (add_zero s)
        (resonantRemainderCLM φ (show 0 < s + 0 by linarith) p ∞ p q ∞ q B u
          (Lp.toBesovSpaceCLM F₂ φ ∞ (ι₂ v)))
  let ex := exists_bony_tame_besov (E := E) φ hs
  LinearMap.mkContinuous₂
    (LinearMap.mk₂ ℂ f
      (fun u₁ u₂ v ↦ by dsimp only [f]; simp only [map_add, _root_.add_apply]; abel)
      (fun c u v ↦ by dsimp only [f]; simp only [map_smul, _root_.smul_apply, smul_add])
      (fun u v₁ v₂ ↦ by dsimp only [f]; simp only [map_add, _root_.add_apply]; abel)
      (fun c u v ↦ by dsimp only [f]; simp only [map_smul, _root_.smul_apply, smul_add]))
    (ex.choose * ‖B‖ * (‖ι₁‖ + ‖ι₂‖))
    fun u v ↦ by
      have ht := (ex.choose_spec.2 (p := p) (q := q) B (ι₁ u) u (ι₂ v) v
        (coe_toLinftyOfSupercriticalCLM h u) (coe_toLinftyOfSupercriticalCLM h v)).2
      have h1 : ‖ι₁ u‖ * ‖v‖ + ‖u‖ * ‖ι₂ v‖ ≤ (‖ι₁‖ + ‖ι₂‖) * ‖u‖ * ‖v‖ := by
        have hu1 := ι₁.le_opNorm u
        have hv2 := ι₂.le_opNorm v
        calc ‖ι₁ u‖ * ‖v‖ + ‖u‖ * ‖ι₂ v‖
            ≤ (‖ι₁‖ * ‖u‖) * ‖v‖ + ‖u‖ * (‖ι₂‖ * ‖v‖) :=
              add_le_add (mul_le_mul_of_nonneg_right hu1 (norm_nonneg v))
                (mul_le_mul_of_nonneg_left hv2 (norm_nonneg u))
          _ = (‖ι₁‖ + ‖ι₂‖) * ‖u‖ * ‖v‖ := by ring
      exact (ht.trans (mul_le_mul_of_nonneg_left h1
        (mul_nonneg ex.choose_spec.1 (norm_nonneg B)))).trans_eq (by ring)

/-- Explicit Bony decomposition formula for `bilinearCLM`. -/
theorem bilinearCLM_apply {φ : ContDiffBump (0 : E)} {s : ℝ} (hs : 0 < s)
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (h : (finrank ℝ E : ℝ) * p.toReal⁻¹ < s ∨ s = (finrank ℝ E : ℝ) * p.toReal⁻¹ ∧ q = 1)
    (B : F₁ →L[ℂ] F₂ →L[ℂ] F₃)
    (u : BesovSpace F₁ φ s p q) (v : BesovSpace F₂ φ s p q) :
    bilinearCLM φ hs h B u v =
      paraproductLinftyCLM φ s p q B (toLinftyOfSupercriticalCLM F₁ φ h u) v +
        paraproductLinftyCLM φ s p q B.flip (toLinftyOfSupercriticalCLM F₂ φ h v) u +
        copyEquiv F₃ φ p q (add_zero s)
          (resonantRemainderCLM φ (show 0 < s + 0 by linarith) p ∞ p q ∞ q B u
            (Lp.toBesovSpaceCLM F₂ φ ∞ (toLinftyOfSupercriticalCLM F₂ φ h v))) := by
  rfl

/-- Distributional identification of `bilinearCLM` with the pointwise `L^∞` Hölder pairing
`B.holderL volume ∞ ∞ ∞` of the embedded factors. -/
@[simp, grind =]
theorem toDistr_bilinearCLM {φ : ContDiffBump (0 : E)} {s : ℝ} (hs : 0 < s)
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (h : (finrank ℝ E : ℝ) * p.toReal⁻¹ < s ∨ s = (finrank ℝ E : ℝ) * p.toReal⁻¹ ∧ q = 1)
    (B : F₁ →L[ℂ] F₂ →L[ℂ] F₃)
    (u : BesovSpace F₁ φ s p q) (v : BesovSpace F₂ φ s p q) :
    (bilinearCLM φ hs h B u v).toDistr =
      ((B.holderL volume ∞ ∞ ∞ (toLinftyOfSupercriticalCLM F₁ φ h u)
        (toLinftyOfSupercriticalCLM F₂ φ h v) : Lp F₃ ∞ (volume : Measure E)) : 𝓢'(E, F₃)) := by
  symm
  exact ((exists_bony_tame_besov (E := E) φ hs).choose_spec.2 (p := p) (q := q) B
    (toLinftyOfSupercriticalCLM F₁ φ h u) u (toLinftyOfSupercriticalCLM F₂ φ h v) v
    (coe_toLinftyOfSupercriticalCLM h u) (coe_toLinftyOfSupercriticalCLM h v)).1

/-- **Supercritical/critical Banach-algebra multiplication on `BesovSpace` (`0 < s`).**
When `A` is a complex Banach algebra and `0 < s` with `finrank ℝ E * p.toReal⁻¹ < s` or
(`s = finrank ℝ E * p.toReal⁻¹` and `q = 1`), pointwise multiplication induces a continuous
`ℂ`-bilinear product on `BesovSpace A φ s p q`. -/
def mulCLM {A : Type*} [NonUnitalNormedRing A] [NormedSpace ℂ A] [IsScalarTower ℂ A A]
    [SMulCommClass ℂ A A] [CompleteSpace A]
    (φ : ContDiffBump (0 : E)) {s : ℝ} (hs : 0 < s)
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (h : (finrank ℝ E : ℝ) * p.toReal⁻¹ < s ∨ s = (finrank ℝ E : ℝ) * p.toReal⁻¹ ∧ q = 1) :
    BesovSpace A φ s p q →L[ℂ] BesovSpace A φ s p q →L[ℂ] BesovSpace A φ s p q :=
  bilinearCLM φ hs h (ContinuousLinearMap.mul ℂ A)

/-- Explicit definition of `TauCeti.BesovSpace.mulCLM`. -/
theorem mulCLM_def {A : Type*} [NonUnitalNormedRing A] [NormedSpace ℂ A] [IsScalarTower ℂ A A]
    [SMulCommClass ℂ A A] [CompleteSpace A]
    (φ : ContDiffBump (0 : E)) {s : ℝ} (hs : 0 < s)
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (h : (finrank ℝ E : ℝ) * p.toReal⁻¹ < s ∨ s = (finrank ℝ E : ℝ) * p.toReal⁻¹ ∧ q = 1) :
    mulCLM (A := A) φ hs h = bilinearCLM φ hs h (ContinuousLinearMap.mul ℂ A) := by
  rfl

/-- Evaluation formula for `TauCeti.BesovSpace.mulCLM` via `bilinearCLM`. -/
@[simp, grind =]
theorem mulCLM_apply {A : Type*} [NonUnitalNormedRing A] [NormedSpace ℂ A] [IsScalarTower ℂ A A]
    [SMulCommClass ℂ A A] [CompleteSpace A]
    {φ : ContDiffBump (0 : E)} {s : ℝ} (hs : 0 < s)
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (h : (finrank ℝ E : ℝ) * p.toReal⁻¹ < s ∨ s = (finrank ℝ E : ℝ) * p.toReal⁻¹ ∧ q = 1)
    (u v : BesovSpace A φ s p q) :
    mulCLM φ hs h u v = bilinearCLM φ hs h (ContinuousLinearMap.mul ℂ A) u v := by
  rfl

/-- **Banach-algebra norm bound on `BesovSpace A φ s p q` in the supercritical/critical regime.** -/
theorem exists_norm_mulCLM_le {A : Type*} [NonUnitalNormedRing A] [NormedSpace ℂ A]
    [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] [CompleteSpace A]
    (φ : ContDiffBump (0 : E)) {s : ℝ} (hs : 0 < s)
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (h : (finrank ℝ E : ℝ) * p.toReal⁻¹ < s ∨ s = (finrank ℝ E : ℝ) * p.toReal⁻¹ ∧ q = 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u v : BesovSpace A φ s p q,
      ‖mulCLM φ hs h u v‖ ≤ C * ‖u‖ * ‖v‖ :=
  ⟨‖mulCLM (A := A) φ hs h‖, norm_nonneg (mulCLM (A := A) φ hs h),
    fun u v ↦ (mulCLM φ hs h).le_opNorm₂ u v⟩

/-- **Active non-vacuity witness for supercritical/critical Besov algebra closure on `(ℝ, ℂ)`.**
For every bump `φ : ContDiffBump (0 : ℝ)`, `0 < s`, and `1 ≤ p, q ≤ ∞` satisfying the supercritical
or critical condition, there exists `u ∈ BesovSpace ℂ φ s p q` with `u ≠ 0` and
`mulCLM φ hs h u u ≠ 0`. -/
theorem exists_ne_zero_mulCLM_real_complex (φ : ContDiffBump (0 : ℝ)) {s : ℝ} (hs : 0 < s)
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (h : (finrank ℝ ℝ : ℝ) * p.toReal⁻¹ < s ∨ s = (finrank ℝ ℝ : ℝ) * p.toReal⁻¹ ∧ q = 1) :
    ∃ u : BesovSpace ℂ φ s p q, u ≠ 0 ∧ mulCLM φ hs h u u ≠ 0 := by
  let χ : ContDiffBump (0 : ℝ) := ⟨φ.rIn / 2, φ.rIn, half_pos φ.rIn_pos, half_lt_self φ.rIn_pos⟩
  let g : 𝓢(ℝ, ℂ) := (χ.hasCompactSupport.comp_left Complex.ofReal_zero).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp χ.contDiff)
  have hg_coe (η : ℝ) : g η = (χ η : ℂ) := HasCompactSupport.toSchwartzMap_toFun _ _ η
  let f : 𝓢(ℝ, ℂ) := 𝓕⁻ g
  have hf0_ne : f 0 ≠ 0 := by
    rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq]
    simp_rw [inner_zero_right, Real.fourierChar.map_zero_eq_one, one_smul, hg_coe]
    rw [integral_complex_ofReal]
    have hne0 : g ≠ 0 := fun h0 ↦ by
      have h10 : g 0 = 0 := by rw [h0]; rfl
      rw [hg_coe, χ.one_of_mem_closedBall (mem_closedBall_self (half_pos φ.rIn_pos).le),
        Complex.ofReal_one] at h10
      exact one_ne_zero h10
    have hint_pos : 0 < ∫ x : ℝ, ‖g x‖ ^ 2 :=
      lt_of_le_of_ne (integral_nonneg fun _ ↦ sq_nonneg _)
        (Ne.symm (mt (SchwartzMap.integral_norm_sq_eq_zero_iff (μ := volume)).1 hne0))
    have hle : ∫ x : ℝ, ‖g x‖ ^ 2 ≤ ∫ x : ℝ, χ x := by
      refine integral_mono_of_nonneg (.of_forall fun _ ↦ sq_nonneg _)
        (by simpa [hg_coe, Real.norm_of_nonneg (χ.nonneg' _)] using g.integrable.norm)
        (.of_forall fun x ↦ ?_)
      dsimp only
      rw [hg_coe, Complex.norm_real, Real.norm_of_nonneg (χ.nonneg' x)]
      nlinarith [χ.nonneg' x, (χ.le_one : χ x ≤ 1)]
    exact Complex.ofReal_ne_zero.2 (hint_pos.trans_le hle).ne'
  let u : BesovSpace ℂ φ s p q := SchwartzMap.toBesovSpaceCLM ℂ φ s p q f
  have hu_ae : (toLinftyOfSupercriticalCLM ℂ φ h u : ℝ → ℂ) =ᵐ[volume] (f : ℝ → ℂ) := by
    refine Lp.ae_eq_of_toTemperedDistribution_apply_eq _ f.integrable.locallyIntegrable fun ψ ↦ ?_
    rw [coe_toLinftyOfSupercriticalCLM, SchwartzMap.toDistr_toBesovSpaceCLM]; rfl
  have hsq_ne : mulCLM φ hs h u u ≠ 0 := fun h0 ↦ by
    have hd0 : (mulCLM φ hs h u u).toDistr = 0 := by rw [h0, toDistr_zero]
    rw [mulCLM_apply, toDistr_bilinearCLM] at hd0
    have hlp0 : (ContinuousLinearMap.mul ℂ ℂ).holderL volume ∞ ∞ ∞
        (toLinftyOfSupercriticalCLM ℂ φ h u) (toLinftyOfSupercriticalCLM ℂ φ h u) = 0 :=
      LinearMap.ker_eq_bot.1 Lp.ker_toTemperedDistributionCLM_eq_bot <| by
        rw [ContinuousLinearMap.coe_coe, map_zero, Lp.toTemperedDistributionCLM_apply, hd0]
    have hae_zero : (fun x : ℝ ↦ f x * f x) =ᵐ[volume] (0 : ℝ → ℂ) := by
      have h1 := (ContinuousLinearMap.mul ℂ ℂ).coeFn_holder (p := ∞) (q := ∞) (r := ∞)
        (μ := volume) (toLinftyOfSupercriticalCLM ℂ φ h u) (toLinftyOfSupercriticalCLM ℂ φ h u)
      rw [ ← ContinuousLinearMap.holderL_apply_apply, hlp0] at h1
      filter_upwards [(Lp.coeFn_zero ℂ ∞ volume).symm.trans h1, hu_ae] with x hx0 hxf
      dsimp only [ContinuousLinearMap.mul_apply'] at hx0 ⊢
      rw [← hxf, ← hx0]
    have hcont : Continuous (fun x : ℝ ↦ f x * f x) := f.continuous.mul f.continuous
    have hff0 := congrFun ((hcont.ae_eq_iff_eq volume continuous_zero).1 hae_zero) 0
    exact mul_ne_zero hf0_ne hf0_ne hff0
  exact ⟨u, fun hu0 ↦ hsq_ne (by rw [hu0, map_zero]), hsq_ne⟩

end BonyTameAndAlgebra

end TauCeti.BesovSpace

end
