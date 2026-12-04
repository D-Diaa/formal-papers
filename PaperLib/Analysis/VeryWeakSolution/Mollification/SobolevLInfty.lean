module

public import PaperLib.Analysis.VeryWeakSolution.Mollification.Basic
public import PaperLib.Analysis.VeryWeakSolution.SobolevSymbol
public import TauCeti.Analysis.Sobolev.BesselPotential.Schwartz

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.Analysis.Calculus.ContDiff.Convolution
import TauCeti.Analysis.Fourier.Decay

/-!
# Very Weak Solutions: Sobolev Embedding and Logarithmic `L^∞` Mollification

Reusable Layer 3 foundations connecting smooth compactly supported nets to Bessel-potential
Sobolev spaces `H^s(E, F)` and `C([0, T], H^s)`, bounded `L^∞` mollification at the logarithmic
scale `logRegScale`, and non-vacuity/negative/active witnesses.

## Main declarations

* Sobolev embedding for uniformly compactly supported nets:
  `VeryWeakSolution.norm_toBesselPotentialSpaceCLM_le_of_tsupport_subset`,
  `VeryWeakSolution.IsModerateSmoothNet.isModerateSobolevNet`,
  `VeryWeakSolution.IsNegligibleSmoothNet.isNegligibleSobolevNet`,
  `VeryWeakSolution.IsModerateTimeSmoothNet.isModerateTimeSobolevNet`,
  `VeryWeakSolution.IsNegligibleTimeSmoothNet.isNegligibleTimeSobolevNet`,
  `VeryWeakSolution.isModerateSobolevNet_distributionMollify`,
  `VeryWeakSolution.isNegligibleSobolevNet_mollifyAtScale_sub`.
* Bounded `L^∞` logarithmic mollification: `VeryWeakSolution.IsLogModerateOneAddLInftyNet`,
  `VeryWeakSolution.norm_mollifyAtScale_le_of_norm_le`,
  `VeryWeakSolution.norm_fderiv_mollifyAtScale_le_of_norm_le`,
  `VeryWeakSolution.isModerateSmoothNet_mollifyAtScale_of_norm_le`,
  `VeryWeakSolution.isLogModerateOneAddLInftyNet_fderiv_mollifyAtScale_logRegScale`,
  `VeryWeakSolution.isLogModerateOneAddLInftyNet_coordDeriv_mollifyAtScale_logRegScale`,
  `VeryWeakSolution.isModerateNet_exp_mul_norm_fderiv_mollifyAtScale_logRegScale`.
* Witnesses: `VeryWeakSolution.exists_isRegularizationScale_and_not`,
  `VeryWeakSolution.exists_isLogModerateOneAddLInftyNet_and_not`,
  `VeryWeakSolution.exists_distributionMollify_delta_witness`,
  `VeryWeakSolution.exists_heaviside_logRegScale_witness`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter TopologicalSpace TauCeti
open scoped ContDiff Topology Convolution Pointwise Distributions BesselPotentialSpace
  SchwartzMap FourierTransform

namespace VeryWeakSolution

/-! ### 1. Sobolev Embedding for Uniformly Compactly Supported Smooth Nets -/

section SmoothToSobolev

private lemma combine_moderate_finset' {ι : Type*} (s : Finset ι) {P : ι → ℕ → ℝ → Prop}
    (hmono : ∀ i ∈ s, ∀ {N N' : ℕ} {c c' : ℝ}, 0 ≤ c → N ≤ N' → c ≤ c' → P i N c → P i N' c')
    (h : ∀ i ∈ s, ∃ N : ℕ, ∃ c > 0, P i N c) : ∃ N : ℕ, ∃ c > 0, ∀ i ∈ s, P i N c := by
  classical
  choose Nf cf hcp hP using fun i (hi : i ∈ s) ↦ h i hi
  let N : ℕ := s.attach.sup fun i ↦ Nf i.1 i.2
  have hcomb : ∀ i ∈ s, ∃ c > 0, P i N c := fun i hi ↦ ⟨cf i hi, hcp i hi,
    hmono i hi (hcp i hi).le (Finset.le_sup (f := fun j : s ↦ Nf j.1 j.2)
      (Finset.mem_attach s ⟨i, hi⟩)) le_rfl (hP i hi)⟩
  choose cg hgp hPg using fun i (hi : i ∈ s) ↦ hcomb i hi
  let C : ℝ := (∑ i ∈ s.attach, cg i.1 i.2) + 1
  have hC0 : 0 ≤ ∑ i ∈ s.attach, cg i.1 i.2 := Finset.sum_nonneg fun i _ ↦ (hgp i.1 i.2).le
  refine ⟨N, C, by linarith, fun i hi ↦ ?_⟩
  have hle : cg i hi ≤ ∑ j ∈ s.attach, cg j.1 j.2 :=
    Finset.single_le_sum (f := fun j : s ↦ cg j.1 j.2)
      (fun j _ ↦ (hgp j.1 j.2).le) (Finset.mem_attach s ⟨i, hi⟩)
  exact hmono i hi (hgp i hi).le le_rfl (by linarith) (hPg i hi)

private lemma combine_negligible_finset' {ι : Type*} (s : Finset ι) {P : ι → ℝ → Prop}
    (hmono : ∀ i ∈ s, ∀ {c c' : ℝ}, 0 ≤ c → c ≤ c' → P i c → P i c')
    (h : ∀ i ∈ s, ∃ c > 0, P i c) : ∃ c > 0, ∀ i ∈ s, P i c := by
  classical
  choose cf hcp hP using fun i (hi : i ∈ s) ↦ h i hi
  have h0 : 0 ≤ ∑ i ∈ s.attach, cf i.1 i.2 := Finset.sum_nonneg fun i _ ↦ (hcp i.1 i.2).le
  refine ⟨(∑ i ∈ s.attach, cf i.1 i.2) + 1, by linarith, fun i hi ↦ ?_⟩
  have hle : cf i hi ≤ ∑ j ∈ s.attach, cf j.1 j.2 :=
    Finset.single_le_sum (f := fun j : s ↦ cf j.1 j.2)
      (fun j _ ↦ (hcp j.1 j.2).le) (Finset.mem_attach s ⟨i, hi⟩)
  exact hmono i hi (hcp i hi).le (by linarith) (hP i hi)

private lemma zpow_neg_mono' {ε : ℝ} (hε : ε ∈ Ioc (0 : ℝ) 1) {M N : ℕ} (hMN : M ≤ N) :
    ε ^ (-(M : ℤ)) ≤ ε ^ (-(N : ℤ)) := by
  rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
  exact inv_anti₀ (pow_pos hε.1 N) (pow_le_pow_of_le_one hε.1.le hε.2 hMN)

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [CompleteSpace F]

/-- **Uniform `C^∞_K → H^s` Sobolev estimate:** For a compact set `K ⊆ E` and `s : ℝ`, there is a
constant `B > 0` depending only on `E, K, s` such that every `u ∈ C^∞(E, F)` with `tsupport u ⊆ K`
and `‖D^p u(x)‖ ≤ C` for `p ≤ ⌈max s 0⌉ + dim E + 1` satisfies `‖u‖_{H^s} ≤ B * C`. -/
theorem norm_toBesselPotentialSpaceCLM_le_of_tsupport_subset {K : Set E} (hK : IsCompact K)
    (s : ℝ) :
    ∃ B > 0, ∀ {u : E → F} (hu : ContDiff ℝ ∞ u) (hu_supp : HasCompactSupport u),
      tsupport u ⊆ K → ∀ {C : ℝ}, 0 ≤ C →
      (∀ p ≤ Nat.ceil (max s 0) + Module.finrank ℝ E + 1, ∀ x ∈ K,
        ‖iteratedFDeriv ℝ p u x‖ ≤ C) →
      ‖SchwartzMap.toBesselPotentialSpaceCLM s 2 (hu_supp.toSchwartzMap hu)‖ ≤ B * C := by
  let m : ℕ := Nat.ceil (max s 0)
  let d : ℕ := Module.finrank ℝ E
  let N : ℕ := m + d + 1
  let φ : E → ℝ := fun ξ ↦ (1 + ‖ξ‖) ^ (-((d + 1 : ℕ) : ℝ))
  have hφ_int : Integrable φ (volume : Measure E) :=
    integrable_one_add_norm (r := ((d + 1 : ℕ) : ℝ)) (by push_cast; linarith)
  have hφ_nonneg : ∀ ξ : E, 0 ≤ φ ξ := fun ξ ↦ Real.rpow_nonneg (by positivity) _
  have hφ_le_one : ∀ ξ : E, φ ξ ≤ 1 := fun ξ ↦
    Real.rpow_le_one_of_one_le_of_nonpos (by linarith [norm_nonneg ξ]) (by push_cast; linarith)
  have hφ_mem : MemLp φ 2 (volume : Measure E) := by
    rw [memLp_two_iff_integrable_sq hφ_int.aestronglyMeasurable]
    refine hφ_int.mono' (hφ_int.aestronglyMeasurable.pow 2) (.of_forall fun ξ ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), sq]
    calc φ ξ * φ ξ ≤ 1 * φ ξ := mul_le_mul_of_nonneg_right (hφ_le_one ξ) (hφ_nonneg ξ)
      _ = φ ξ := one_mul _
  let I₂ : ℝ := (eLpNorm φ 2 (volume : Measure E)).toReal
  have hI₂ : 0 ≤ I₂ := ENNReal.toReal_nonneg
  let A₀ : ℝ := (2 : ℝ) ^ N * volume.real K
  have hA₀ : 0 ≤ A₀ := mul_nonneg (by positivity) ENNReal.toReal_nonneg
  refine ⟨A₀ * I₂ + 1, by positivity, fun {u} hu hu_supp huK {C} hC0 hC ↦ ?_⟩
  rw [SchwartzMap.norm_toBesselPotentialSpaceCLM]
  have hC_all : ∀ p ≤ N, ∀ x : E, ‖iteratedFDeriv ℝ p u x‖ ≤ C := fun p hp x ↦ by
    by_cases hx : x ∈ K
    · exact hC p hp x hx
    · have hx0 : iteratedFDeriv ℝ p u x = 0 := by
        by_contra hne
        exact hx (huK (support_iteratedFDeriv_subset p hne))
      rw [hx0, norm_zero]; exact hC0
  have hfour : ∀ ξ : E, (1 + ‖ξ‖) ^ N * ‖𝓕 u ξ‖ ≤ C * A₀ := fun ξ ↦ by
    have h1 := TauCeti.one_add_norm_pow_mul_norm_fourier_le_of_tsupport_subset
      (hu.of_le (WithTop.coe_le_coe.mpr le_top)) hK.measure_lt_top.ne
      huK hC_all ξ
    exact h1.trans_eq (by dsimp only [A₀]; ring)
  have hcoe : ⇑(hu_supp.toSchwartzMap hu) = u := funext (hu_supp.toSchwartzMap_toFun hu)
  have hpt : ∀ ξ : E, ‖(((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ) •
      𝓕 (hu_supp.toSchwartzMap hu) ξ‖ ≤ ‖(C * A₀) * φ ξ‖ := fun ξ ↦ by
    rw [SchwartzMap.fourier_coe, hcoe, norm_smul, Complex.norm_real,
      Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _)]
    have hs_le : (1 + ‖ξ‖ ^ 2) ^ (s / 2) ≤ (1 + ‖ξ‖) ^ m := by
      have hm_ge : s ≤ (m : ℝ) := (le_max_left s 0).trans (Nat.le_ceil (max s 0))
      calc (1 + ‖ξ‖ ^ 2) ^ (s / 2)
          ≤ (1 + ‖ξ‖ ^ 2) ^ ((m : ℝ) / 2) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith [sq_nonneg ‖ξ‖]) (by linarith)
        _ = (√(1 + ‖ξ‖ ^ 2)) ^ m := by
            rw [← Real.rpow_natCast (√(1 + ‖ξ‖ ^ 2)) m, Real.sqrt_eq_rpow,
              ← Real.rpow_mul (by positivity)]; ring_nf
        _ ≤ (1 + ‖ξ‖) ^ m := pow_le_pow_left₀ (Real.sqrt_nonneg _) (sqrt_one_add_norm_sq_le ξ) m
    have hpow_eq : (1 + ‖ξ‖) ^ m = φ ξ * (1 + ‖ξ‖) ^ N := by
      have hpos : 0 < 1 + ‖ξ‖ := by positivity
      dsimp only [φ]
      rw [← Real.rpow_natCast (1 + ‖ξ‖) m, ← Real.rpow_natCast (1 + ‖ξ‖) N,
        ← Real.rpow_add hpos]
      congr 1; simp only [N]; push_cast; ring
    rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg hC0 hA₀) (hφ_nonneg ξ))]
    calc (1 + ‖ξ‖ ^ 2) ^ (s / 2) * ‖𝓕 u ξ‖
        ≤ (1 + ‖ξ‖) ^ m * ‖𝓕 u ξ‖ := mul_le_mul_of_nonneg_right hs_le (norm_nonneg _)
      _ = φ ξ * ((1 + ‖ξ‖) ^ N * ‖𝓕 u ξ‖) := by rw [hpow_eq]; ring
      _ ≤ φ ξ * (C * A₀) := mul_le_mul_of_nonneg_left (hfour ξ) (hφ_nonneg ξ)
      _ = C * A₀ * φ ξ := by ring
  have hmem_lhs : AEStronglyMeasurable (fun ξ : E ↦
      (((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ) • 𝓕 (hu_supp.toSchwartzMap hu) ξ) (volume : Measure E) :=
    (SchwartzMap.memLp_one_add_norm_sq_rpow_smul_fourier s (hu_supp.toSchwartzMap hu)
      2).aestronglyMeasurable
  have help : eLpNorm (fun ξ : E ↦
      (((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ) • 𝓕 (hu_supp.toSchwartzMap hu) ξ) 2 volume ≤
      ENNReal.ofReal (C * A₀) * eLpNorm φ 2 (volume : Measure E) := by
    refine (eLpNorm_mono hmem_lhs hpt).trans_eq ?_
    rw [show (fun x ↦ (C * A₀) * φ x) = (C * A₀) • φ from rfl, eLpNorm_const_smul,
      Real.eNorm_eq_ofReal_abs, abs_of_nonneg (mul_nonneg hC0 hA₀)]
  have hreal : (eLpNorm (fun ξ : E ↦
      (((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ) • 𝓕 (hu_supp.toSchwartzMap hu) ξ) 2 volume).toReal ≤
      (C * A₀) * I₂ := by
    calc (eLpNorm _ 2 volume).toReal
        ≤ (ENNReal.ofReal (C * A₀) * eLpNorm φ 2 (volume : Measure E)).toReal :=
            ENNReal.toReal_mono
              (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hφ_mem.eLpNorm_ne_top) help
      _ = (C * A₀) * I₂ := by
            rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (mul_nonneg hC0 hA₀)]
  calc (eLpNorm _ 2 volume).toReal ≤ (C * A₀) * I₂ := hreal
    _ = (A₀ * I₂) * C := by ring
    _ ≤ (A₀ * I₂ + 1) * C := mul_le_mul_of_nonneg_right (by linarith) hC0

/-- Every uniformly compactly supported `C^∞`-moderate net embeds as an `H^s`-moderate net. -/
theorem IsModerateSmoothNet.isModerateSobolevNet {v : ℝ → E → F} (hv : IsModerateSmoothNet v)
    {K : Set E} (hK : IsCompact K) (hsupp : ∀ ε ∈ Ioc (0 : ℝ) 1, tsupport (v ε) ⊆ K) (s : ℝ) :
    IsModerateSobolevNet s (fun ε ↦ if hε : ε ∈ Ioc (0 : ℝ) 1 then
      SchwartzMap.toBesselPotentialSpaceCLM s 2
        ((HasCompactSupport.of_support_subset_isCompact hK
          ((subset_tsupport _).trans (hsupp ε hε))).toSchwartzMap (hv.1 ε hε))
      else 0) := by
  let N_ord : ℕ := Nat.ceil (max s 0) + Module.finrank ℝ E + 1
  obtain ⟨B, hB, hsob⟩ := norm_toBesselPotentialSpaceCLM_le_of_tsupport_subset (F := F) hK s
  obtain ⟨N, c, hc, hbd⟩ := combine_moderate_finset' (Finset.range (N_ord + 1))
    (fun p _ N N' c c' hc0 hNN hcc hP ε hε x hx ↦ (hP ε hε x hx).trans
      (mul_le_mul hcc (zpow_neg_mono' hε hNN) (zpow_nonneg hε.1.le _) (hc0.trans hcc)))
    fun p _ ↦ hv.2 K hK p
  refine isModerateSobolevNet_iff.mpr <|
    isModerateNet_iff.mpr ⟨N, B * c, by positivity, fun ε hε ↦ ?_⟩
  simp only [hε, ↓reduceDIte]
  refine (hsob (hv.1 ε hε) (HasCompactSupport.of_support_subset_isCompact hK
      ((subset_tsupport _).trans (hsupp ε hε)))
    (hsupp ε hε) (mul_nonneg hc.le (zpow_nonneg hε.1.le _)) fun p hp x hx ↦
    hbd p (Finset.mem_range.mpr (Nat.lt_succ_of_le hp)) ε hε x hx).trans_eq (by ring)

/-- Every uniformly compactly supported `C^∞`-negligible net embeds as an `H^s`-negligible net. -/
theorem IsNegligibleSmoothNet.isNegligibleSobolevNet {v : ℝ → E → F}
    (hv : IsNegligibleSmoothNet v) {K : Set E} (hK : IsCompact K)
    (hsupp : ∀ ε ∈ Ioc (0 : ℝ) 1, tsupport (v ε) ⊆ K) (s : ℝ) :
    IsNegligibleSobolevNet s (fun ε ↦ if hε : ε ∈ Ioc (0 : ℝ) 1 then
      SchwartzMap.toBesselPotentialSpaceCLM s 2
        ((HasCompactSupport.of_support_subset_isCompact hK
          ((subset_tsupport _).trans (hsupp ε hε))).toSchwartzMap (hv.1 ε hε))
      else 0) := by
  let N_ord : ℕ := Nat.ceil (max s 0) + Module.finrank ℝ E + 1
  obtain ⟨B, hB, hsob⟩ := norm_toBesselPotentialSpaceCLM_le_of_tsupport_subset (F := F) hK s
  refine isNegligibleSobolevNet_iff.mpr <| isNegligibleNet_iff.mpr fun q ↦ ?_
  obtain ⟨c, hc, hbd⟩ := combine_negligible_finset' (Finset.range (N_ord + 1))
    (fun p _ _ _ _ hcc hP ε hε x hx ↦ (hP ε hε x hx).trans
      (mul_le_mul_of_nonneg_right hcc (pow_nonneg hε.1.le q)))
    fun p _ ↦ hv.2 K hK p q
  refine ⟨B * c, by positivity, fun ε hε ↦ ?_⟩
  simp only [hε, ↓reduceDIte]
  refine (hsob (hv.1 ε hε) (HasCompactSupport.of_support_subset_isCompact hK
      ((subset_tsupport _).trans (hsupp ε hε)))
    (hsupp ε hε) (mul_nonneg hc.le (pow_nonneg hε.1.le q)) fun p hp x hx ↦
    hbd p (Finset.mem_range.mpr (Nat.lt_succ_of_le hp)) ε hε x hx).trans_eq (by ring)

private lemma continuousOn_toBesselPotentialSpaceCLM_of_timeSmooth {T : ℝ}
    {v : ℝ → E → F} (hs : ∀ t ∈ Icc 0 T, ContDiff ℝ ∞ (v t))
    (hc : ∀ k : ℕ, ContinuousOn (fun p : ℝ × E ↦ iteratedFDeriv ℝ k (v p.1) p.2) (Icc 0 T ×ˢ univ))
    {K : Set E} (hK : IsCompact K) (hsupp : ∀ t ∈ Icc 0 T, tsupport (v t) ⊆ K) (s : ℝ) :
    ContinuousOn (fun t ↦ if ht : t ∈ Icc 0 T then
      SchwartzMap.toBesselPotentialSpaceCLM s 2
        ((HasCompactSupport.of_support_subset_isCompact hK
          ((subset_tsupport _).trans (hsupp t ht))).toSchwartzMap (hs t ht))
      else 0) (Icc 0 T) := by
  let N_ord : ℕ := Nat.ceil (max s 0) + Module.finrank ℝ E + 1
  obtain ⟨B, hB, hsob⟩ := norm_toBesselPotentialSpaceCLM_le_of_tsupport_subset (F := F) hK s
  rw [Metric.continuousOn_iff]
  intro t₀ ht₀ δ hδ
  have huc : ∀ p ≤ N_ord, ∃ η > 0, ∀ t ∈ Icc 0 T, dist t t₀ < η → ∀ x ∈ K,
      ‖iteratedFDeriv ℝ p (v t) x - iteratedFDeriv ℝ p (v t₀) x‖ ≤ δ / (2 * B) := by
    intro p _
    have hcomp_uc : UniformContinuousOn (fun q : ℝ × E ↦ iteratedFDeriv ℝ p (v q.1) q.2)
        (Icc 0 T ×ˢ K) :=
      (isCompact_Icc.prod hK).uniformContinuousOn_of_continuous
        ((hc p).mono (prod_mono_right (subset_univ K)))
    obtain ⟨η, hη, hη_bd⟩ :=
      Metric.uniformContinuousOn_iff.mp hcomp_uc (δ / (2 * B)) (by positivity)
    refine ⟨η, hη, fun t ht htt₀ x hx ↦ ?_⟩
    have hdist : dist (t, x) (t₀, x) < η := by
      simpa [Prod.dist_eq, dist_self] using htt₀
    simpa only [dist_eq_norm] using (hη_bd (t, x) ⟨ht, hx⟩ (t₀, x) ⟨ht₀, hx⟩ hdist).le
  choose η hη_pos hη_bd using huc
  let ηmin : ℝ := (Finset.range (N_ord + 1)).inf'
    (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero _))
    fun p ↦ if hp : p ≤ N_ord then η p hp else 1
  have hηmin_pos : 0 < ηmin := by
    rw [show 0 < ηmin ↔ 0 < (Finset.range (N_ord + 1)).inf'
      (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero _))
      (fun p ↦ if hp : p ≤ N_ord then η p hp else 1) from Iff.rfl, Finset.lt_inf'_iff]
    intro p _; split_ifs <;> [exact hη_pos p _; exact one_pos]
  refine ⟨ηmin, hηmin_pos, fun t ht htt₀ ↦ ?_⟩
  simp only [ht, ht₀, ↓reduceDIte]
  have hsupp_sub : tsupport (v t - v t₀) ⊆ K :=
    (tsupport_sub (v t) (v t₀)).trans (union_subset (hsupp t ht) (hsupp t₀ ht₀))
  have hsm_sub : ContDiff ℝ ∞ (v t - v t₀) := (hs t ht).sub (hs t₀ ht₀)
  have hcs_sub : HasCompactSupport (v t - v t₀) :=
    HasCompactSupport.of_support_subset_isCompact hK ((subset_tsupport _).trans hsupp_sub)
  let st := (HasCompactSupport.of_support_subset_isCompact hK
    ((subset_tsupport _).trans (hsupp t ht))).toSchwartzMap (hs t ht)
  let st₀ := (HasCompactSupport.of_support_subset_isCompact hK
    ((subset_tsupport _).trans (hsupp t₀ ht₀))).toSchwartzMap (hs t₀ ht₀)
  have hsch_eq : st - st₀ = hcs_sub.toSchwartzMap hsm_sub := by
    ext x; simp [st, st₀]
  rw [dist_eq_norm, ← map_sub, hsch_eq]
  have hbd_sub : ∀ p ≤ N_ord, ∀ x ∈ K, ‖iteratedFDeriv ℝ p (v t - v t₀) x‖ ≤ δ / (2 * B) := by
    intro p hp x hx
    rw [iteratedFDeriv_sub_apply ((hs t ht).of_le (by simp)).contDiffAt
      ((hs t₀ ht₀).of_le (by simp)).contDiffAt]
    have hη_le : ηmin ≤ η p hp := by
      have hval : (if h : p ≤ N_ord then η p h else 1) = η p hp := by simp [hp]
      rw [← hval]
      exact Finset.inf'_le (fun j ↦ if hj : j ≤ N_ord then η j hj else 1)
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hp))
    exact hη_bd p hp t ht (htt₀.trans_le hη_le) x hx
  calc ‖SchwartzMap.toBesselPotentialSpaceCLM s 2 (hcs_sub.toSchwartzMap hsm_sub)‖
      ≤ B * (δ / (2 * B)) := hsob hsm_sub hcs_sub hsupp_sub (by positivity) hbd_sub
    _ = δ / 2 := by field_simp [hB.ne']
    _ < δ := half_lt_self hδ

/-- Every uniformly compactly supported `C([0, T], C^∞)`-moderate net embeds as a
`C([0, T], H^s)`-moderate net. -/
theorem IsModerateTimeSmoothNet.isModerateTimeSobolevNet {T : ℝ} {v : ℝ → ℝ → E → F}
    (hv : IsModerateTimeSmoothNet T v) {K : Set E} (hK : IsCompact K)
    (hsupp : ∀ ε ∈ Ioc (0 : ℝ) 1, ∀ t ∈ Icc 0 T, tsupport (v ε t) ⊆ K) (s : ℝ) :
    IsModerateTimeSobolevNet T s (fun ε t ↦ if h : ε ∈ Ioc (0 : ℝ) 1 ∧ t ∈ Icc 0 T then
      SchwartzMap.toBesselPotentialSpaceCLM s 2
        ((HasCompactSupport.of_support_subset_isCompact hK
          ((subset_tsupport _).trans (hsupp ε h.1 t h.2))).toSchwartzMap ((hv.1 ε h.1).1 t h.2))
      else 0) := by
  let N_ord : ℕ := Nat.ceil (max s 0) + Module.finrank ℝ E + 1
  obtain ⟨B, hB, hsob⟩ := norm_toBesselPotentialSpaceCLM_le_of_tsupport_subset (F := F) hK s
  refine ⟨fun ε hε ↦ ?_, ?_⟩
  · refine (continuousOn_toBesselPotentialSpaceCLM_of_timeSmooth (hv.1 ε hε).1 (hv.1 ε hε).2
      hK (hsupp ε hε) s).congr fun t ht ↦ ?_
    simp [hε, ht]
  · obtain ⟨N, c, hc, hbd⟩ := combine_moderate_finset' (Finset.range (N_ord + 1))
      (fun p _ N N' c c' hc0 hNN hcc hP ε hε t ht x hx ↦ (hP ε hε t ht x hx).trans
        (mul_le_mul hcc (zpow_neg_mono' hε hNN) (zpow_nonneg hε.1.le _) (hc0.trans hcc)))
      fun p _ ↦ hv.2 K hK p
    refine ⟨N, B * c, by positivity, fun ε hε t ht ↦ ?_⟩
    simp only [hε, ht, and_self, ↓reduceDIte]
    refine (hsob ((hv.1 ε hε).1 t ht) (HasCompactSupport.of_support_subset_isCompact hK
        ((subset_tsupport _).trans (hsupp ε hε t ht))) (hsupp ε hε t ht)
      (mul_nonneg hc.le (zpow_nonneg hε.1.le _)) fun p hp x hx ↦
      hbd p (Finset.mem_range.mpr (Nat.lt_succ_of_le hp)) ε hε t ht x hx).trans_eq (by ring)

/-- Every uniformly compactly supported `C([0, T], C^∞)`-negligible net embeds as a
`C([0, T], H^s)`-negligible net. -/
theorem IsNegligibleTimeSmoothNet.isNegligibleTimeSobolevNet {T : ℝ} {v : ℝ → ℝ → E → F}
    (hv : IsNegligibleTimeSmoothNet T v) {K : Set E} (hK : IsCompact K)
    (hsupp : ∀ ε ∈ Ioc (0 : ℝ) 1, ∀ t ∈ Icc 0 T, tsupport (v ε t) ⊆ K) (s : ℝ) :
    IsNegligibleTimeSobolevNet T s (fun ε t ↦ if h : ε ∈ Ioc (0 : ℝ) 1 ∧ t ∈ Icc 0 T then
      SchwartzMap.toBesselPotentialSpaceCLM s 2
        ((HasCompactSupport.of_support_subset_isCompact hK
          ((subset_tsupport _).trans (hsupp ε h.1 t h.2))).toSchwartzMap ((hv.1 ε h.1).1 t h.2))
      else 0) := by
  let N_ord : ℕ := Nat.ceil (max s 0) + Module.finrank ℝ E + 1
  obtain ⟨B, hB, hsob⟩ := norm_toBesselPotentialSpaceCLM_le_of_tsupport_subset (F := F) hK s
  refine ⟨fun ε hε ↦ ?_, fun q ↦ ?_⟩
  · refine (continuousOn_toBesselPotentialSpaceCLM_of_timeSmooth (hv.1 ε hε).1 (hv.1 ε hε).2
      hK (hsupp ε hε) s).congr fun t ht ↦ ?_
    simp [hε, ht]
  · obtain ⟨c, hc, hbd⟩ := combine_negligible_finset' (Finset.range (N_ord + 1))
      (fun p _ _ _ _ hcc hP ε hε t ht x hx ↦ (hP ε hε t ht x hx).trans
        (mul_le_mul_of_nonneg_right hcc (pow_nonneg hε.1.le q)))
      fun p _ ↦ hv.2 K hK p q
    refine ⟨B * c, by positivity, fun ε hε t ht ↦ ?_⟩
    simp only [hε, ht, and_self, ↓reduceDIte]
    refine (hsob ((hv.1 ε hε).1 t ht) (HasCompactSupport.of_support_subset_isCompact hK
        ((subset_tsupport _).trans (hsupp ε hε t ht))) (hsupp ε hε t ht)
      (mul_nonneg hc.le (pow_nonneg hε.1.le q)) fun p hp x hx ↦
      hbd p (Finset.mem_range.mpr (Nat.lt_succ_of_le hp)) ε hε t ht x hx).trans_eq (by ring)

/-- Regularization of a compactly supported distribution `u` along a bounded regularization scale
`σ` embeds as an `H^s`-moderate net for every `s : ℝ`. -/
theorem isModerateSobolevNet_distributionMollify {u : 𝓓'((⊤ : Opens E), F)}
    (hu : IsCompact (Distribution.dsupport u)) (ψ : E → ℝ) (hψ : ContDiff ℝ ∞ ψ)
    (hψc : HasCompactSupport ψ) {σ : ℝ → ℝ} (hσ : IsRegularizationScale σ) {M : ℝ}
    (hM : ∀ ε ∈ Ioc (0 : ℝ) 1, σ ε ≤ M) (s : ℝ) :
    ∃ (K : Set E) (hK : IsCompact K)
      (hsupp : ∀ ε ∈ Ioc (0 : ℝ) 1, tsupport (distributionMollify u ψ hψ hψc (σ ε)) ⊆ K),
      IsModerateSobolevNet s (fun ε ↦ if hε : ε ∈ Ioc (0 : ℝ) 1 then
        SchwartzMap.toBesselPotentialSpaceCLM s 2
          ((HasCompactSupport.of_support_subset_isCompact hK
            ((subset_tsupport _).trans (hsupp ε hε))).toSchwartzMap
              (contDiff_distributionMollify u ψ hψ hψc (σ ε)))
        else 0) := by
  obtain ⟨R, hR⟩ := hψc.isCompact.isBounded.subset_closedBall (0 : E)
  let K : Set E := Distribution.dsupport u + Metric.closedBall (0 : E) (max M 1 * max R 0)
  have hK : IsCompact K := hu.add (isCompact_closedBall 0 _)
  have hsupp : ∀ ε ∈ Ioc (0 : ℝ) 1, tsupport (distributionMollify u ψ hψ hψc (σ ε)) ⊆ K := by
    intro ε hε
    refine (tsupport_distributionMollify_subset hu ψ hψ hψc (hσ.ne_zero hε)).trans ?_
    refine add_subset_add Subset.rfl ?_
    rintro _ ⟨y, hy, rfl⟩
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (hσ.pos hε).le]
    have hyR : ‖y‖ ≤ max R 0 := (mem_closedBall_zero_iff.mp (hR hy)).trans (le_max_left R 0)
    exact mul_le_mul ((hM ε hε).trans (le_max_left M 1)) hyR (norm_nonneg y) (by positivity)
  exact ⟨K, hK, hsupp, (isModerateSmoothNet_distributionMollify hu ψ hψ hψc hσ).isModerateSobolevNet
    hK hsupp s⟩

/-- High-order vanishing-moment mollification error `f * ψ_{σ(ε)} - f` along a bounded
polynomially decaying scale embeds as an `H^s`-negligible net for every `s : ℝ`. -/
theorem isNegligibleSobolevNet_mollifyAtScale_sub {ψ : E → ℝ} (hψ : Integrable ψ volume)
    (hψc : HasCompactSupport ψ) (hψ1 : ∫ y, ψ y = 1) (hmom : HasVanishingMoments ψ)
    {f : E → F} (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f) {σ : ℝ → ℝ}
    (hσ_pos : ∀ ε ∈ Ioc (0 : ℝ) 1, 0 < σ ε)
    (hσ_le : ∃ c > (0 : ℝ), ∃ b > (0 : ℝ), ∀ ε ∈ Ioc (0 : ℝ) 1, σ ε ≤ c * ε ^ b) (s : ℝ) :
    ∃ (K : Set E) (hK : IsCompact K)
      (hsupp : ∀ ε ∈ Ioc (0 : ℝ) 1, tsupport (mollifyAtScale ψ (σ ε) f - f) ⊆ K),
      IsNegligibleSobolevNet s (fun ε ↦ if hε : ε ∈ Ioc (0 : ℝ) 1 then
        SchwartzMap.toBesselPotentialSpaceCLM s 2
          ((HasCompactSupport.of_support_subset_isCompact hK
            ((subset_tsupport _).trans (hsupp ε hε))).toSchwartzMap
              ((hfc.contDiff_convolution_right (ContinuousLinearMap.lsmul ℝ ℝ)
                (integrable_scaledMollifier hψ
                  (hσ_pos ε hε).ne').locallyIntegrable hf).sub hf))
        else 0) := by
  obtain ⟨cσ, hcσ, b, hb, hbd_σ⟩ := hσ_le
  obtain ⟨R, hR⟩ := hψc.isCompact.isBounded.subset_closedBall (0 : E)
  let K : Set E := (Metric.closedBall (0 : E) (cσ * max R 0) + tsupport f) ∪ tsupport f
  have hK : IsCompact K := ((isCompact_closedBall 0 _).add hfc.isCompact).union hfc.isCompact
  have hsupp : ∀ ε ∈ Ioc (0 : ℝ) 1, tsupport (mollifyAtScale ψ (σ ε) f - f) ⊆ K := by
    intro ε hε
    refine (tsupport_sub _ _).trans (union_subset ?_ subset_union_right)
    refine (tsupport_mollifyAtScale_subset hψc hfc (hσ_pos ε hε).ne').trans ?_
    refine (add_subset_add ?_ Subset.rfl).trans subset_union_left
    rintro _ ⟨y, hy, rfl⟩
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (hσ_pos ε hε).le]
    have hσε : σ ε ≤ cσ := by
      have hεb : ε ^ b ≤ 1 := Real.rpow_le_one hε.1.le hε.2 hb.le
      calc σ ε ≤ cσ * ε ^ b := hbd_σ ε hε
        _ ≤ cσ * 1 := mul_le_mul_of_nonneg_left hεb hcσ.le
        _ = cσ := mul_one cσ
    have hyR : ‖y‖ ≤ max R 0 := (mem_closedBall_zero_iff.mp (hR hy)).trans (le_max_left R 0)
    exact mul_le_mul hσε hyR (norm_nonneg y) hcσ.le
  exact ⟨K, hK, hsupp, (isNegligibleSmoothNet_mollifyAtScale_sub hψ hψc hψ1 hmom hf hfc
    hσ_pos ⟨cσ, hcσ, b, hb, hbd_σ⟩).isNegligibleSobolevNet hK hsupp s⟩

end SmoothToSobolev

/-! ### 2. Bounded `L^∞` Mollification at the Shifted Logarithmic Scale -/

section LInftyLogMollification

section Predicate

variable {E F : Type*} [NormedAddCommGroup F]

/-- Uniform shifted-logarithmic `L^∞`-moderateness: `‖v ε x‖ ≤ c * (1 + |Real.log ε|)`
uniformly in `x : E` on `Ioc 0 1`. -/
def IsLogModerateOneAddLInftyNet (v : ℝ → E → F) : Prop :=
  ∃ c > 0, ∀ ε ∈ Ioc (0 : ℝ) 1, ∀ x : E, ‖v ε x‖ ≤ c * (1 + |Real.log ε|)

theorem isLogModerateOneAddLInftyNet_def (v : ℝ → E → F) :
    IsLogModerateOneAddLInftyNet v =
      ∃ c > 0, ∀ ε ∈ Ioc (0 : ℝ) 1, ∀ x : E, ‖v ε x‖ ≤ c * (1 + |Real.log ε|) := rfl

@[simp, grind =]
theorem isLogModerateOneAddLInftyNet_iff {v : ℝ → E → F} :
    IsLogModerateOneAddLInftyNet v ↔
      ∃ c > 0, ∀ ε ∈ Ioc (0 : ℝ) 1, ∀ x : E, ‖v ε x‖ ≤ c * (1 + |Real.log ε|) := Iff.rfl

theorem IsLogModerateOneAddLInftyNet.eval {v : ℝ → E → F}
    (hv : IsLogModerateOneAddLInftyNet v) (x : E) :
    IsLogModerateOneAddNet (fun ε ↦ v ε x) :=
  let ⟨c, hc, hbd⟩ := hv; ⟨c, hc, fun ε hε ↦ hbd ε hε x⟩

theorem IsLogModerateLInftyNet.isLogModerateOneAddLInftyNet {v : ℝ → E → F}
    (hv : IsLogModerateLInftyNet v) : IsLogModerateOneAddLInftyNet v :=
  let ⟨c, hc, hbd⟩ := hv
  ⟨c, hc, fun ε hε x ↦ (hbd ε hε x).trans (by nlinarith [abs_nonneg (Real.log ε)])⟩

theorem isLogModerateOneAddLInftyNet_zero : IsLogModerateOneAddLInftyNet (0 : ℝ → E → F) :=
  ⟨1, one_pos, fun _ _ _ ↦ by simp only [Pi.zero_apply, norm_zero, one_mul]; positivity⟩

theorem IsLogModerateOneAddLInftyNet.add {u v : ℝ → E → F}
    (hu : IsLogModerateOneAddLInftyNet u) (hv : IsLogModerateOneAddLInftyNet v) :
    IsLogModerateOneAddLInftyNet (u + v) :=
  let ⟨c₁, hc₁, h₁⟩ := hu; let ⟨c₂, hc₂, h₂⟩ := hv
  ⟨c₁ + c₂, add_pos hc₁ hc₂, fun ε hε x ↦
    (norm_add_le _ _).trans ((add_le_add (h₁ ε hε x) (h₂ ε hε x)).trans (by rw [add_mul]))⟩

theorem IsLogModerateOneAddLInftyNet.neg {v : ℝ → E → F}
    (hv : IsLogModerateOneAddLInftyNet v) : IsLogModerateOneAddLInftyNet (-v) :=
  let ⟨c, hc, hbd⟩ := hv; ⟨c, hc, fun ε hε x ↦ by simpa using hbd ε hε x⟩

theorem IsLogModerateOneAddLInftyNet.sub {u v : ℝ → E → F}
    (hu : IsLogModerateOneAddLInftyNet u) (hv : IsLogModerateOneAddLInftyNet v) :
    IsLogModerateOneAddLInftyNet (u - v) := by
  rw [sub_eq_add_neg]; exact hu.add hv.neg

end Predicate

section LInftyBounds

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Uniform `L^∞` bound for mollifications of bounded measurable functions:
`‖(f * ψ_r)(x)‖ ≤ M * ∫ ‖ψ‖`. -/
theorem norm_mollifyAtScale_le_of_norm_le {ψ : E → ℝ} (hψ : Integrable ψ volume)
    {f : E → F} {M : ℝ} (hfM : ∀ x : E, ‖f x‖ ≤ M) {r : ℝ} (hr : 0 < r) (x : E) :
    ‖mollifyAtScale ψ r f x‖ ≤ M * ∫ y, ‖ψ y‖ := by
  rw [mollifyAtScale_apply]
  have hint : Integrable (fun y ↦ ‖scaledMollifier ψ r y‖ * M) volume :=
    (integrable_scaledMollifier hψ hr.ne').norm.mul_const M
  refine (norm_integral_le_of_norm_le hint (.of_forall fun y ↦ ?_)).trans ?_
  · rw [norm_smul]
    exact mul_le_mul_of_nonneg_left (hfM (x - y)) (norm_nonneg _)
  · rw [integral_mul_const, integral_norm_scaledMollifier ψ hr, mul_comm]

/-- Uniform `L^∞` bound on the first Fréchet derivative of a mollified bounded function:
`‖D (f * ψ_r)(x)‖ ≤ M * (∫ ‖D ψ‖) * r⁻¹` for `r > 0`. -/
theorem norm_fderiv_mollifyAtScale_le_of_norm_le {ψ : E → ℝ} (hψ : ContDiff ℝ 1 ψ)
    (hψc : HasCompactSupport ψ) {f : E → F} (hf : AEStronglyMeasurable f volume) {M : ℝ}
    (hfM : ∀ x : E, ‖f x‖ ≤ M) {r : ℝ} (hr : 0 < r) (x : E) :
    ‖fderiv ℝ (mollifyAtScale ψ r f) x‖ ≤ M * (∫ y, ‖fderiv ℝ ψ y‖) * r⁻¹ := by
  have hf_loc : LocallyIntegrable f volume :=
    (memLp_top_of_bound hf M (.of_forall hfM)).locallyIntegrable le_top
  have h1 := (hψc.scaledMollifier hr.ne').norm_fderiv_convolution_left_le (hψ.scaledMollifier r)
    hf_loc hfM x
  have hint_eq : (∫ y, ‖fderiv ℝ (scaledMollifier ψ r) y‖) = (∫ y, ‖fderiv ℝ ψ y‖) * r⁻¹ := by
    have hfd : (fun y ↦ ‖fderiv ℝ (scaledMollifier ψ r) y‖) =
        fun y ↦ r⁻¹ * scaledMollifier (fun z ↦ ‖fderiv ℝ ψ z‖) r y := by
      ext y
      have hderiv : fderiv ℝ (scaledMollifier ψ r) y =
          (r ^ (-(Module.finrank ℝ E : ℤ)) * r⁻¹) • fderiv ℝ ψ (r⁻¹ • y) := by
        have hcomp : HasFDerivAt (fun z : E ↦ ψ (r⁻¹ • z))
            (r⁻¹ • fderiv ℝ ψ (r⁻¹ • y)) y := by
          have h0 : HasFDerivAt (fun z : E ↦ ψ (r⁻¹ • z))
              (fderiv ℝ ψ (r⁻¹ • y) ∘L (r⁻¹ • ContinuousLinearMap.id ℝ E)) y :=
            (hψ.differentiable one_ne_zero (r⁻¹ • y)).hasFDerivAt.comp y
              ((hasFDerivAt_id y).const_smul r⁻¹)
          exact h0.congr_fderiv (by ext v; simp)
        have hmul : HasFDerivAt (scaledMollifier ψ r)
            ((r ^ (-(Module.finrank ℝ E : ℤ))) • (r⁻¹ • fderiv ℝ ψ (r⁻¹ • y))) y :=
          hcomp.const_mul (r ^ (-(Module.finrank ℝ E : ℤ)))
        rw [hmul.fderiv, smul_smul]
      rw [hderiv, norm_smul, Real.norm_of_nonneg (mul_nonneg (zpow_nonneg hr.le _)
        (inv_pos.mpr hr).le), scaledMollifier_apply, smul_eq_mul]
      ring
    rw [hfd, integral_const_mul, integral_scaledMollifier _ hr, mul_comm]
  rw [mollifyAtScale_def]
  calc ‖fderiv ℝ (scaledMollifier ψ r ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f) x‖
      ≤ M * ∫ y, ‖fderiv ℝ (scaledMollifier ψ r) y‖ := h1
    _ = M * (∫ y, ‖fderiv ℝ ψ y‖) * r⁻¹ := by rw [hint_eq]; ring

/-- Uniform `k`-th derivative bound for the mollification of a bounded measurable function
by a `C^∞_c` kernel: `‖D^k (f * ψ_r)(x)‖ ≤ C_k * r ^ (-k)` for `r > 0`. -/
theorem norm_iteratedFDeriv_mollifyAtScale_le_of_norm_le {ψ : E → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hψc : HasCompactSupport ψ) {f : E → F} (hf : AEStronglyMeasurable f volume) {M : ℝ}
    (hM : 0 ≤ M) (hfM : ∀ x : E, ‖f x‖ ≤ M) (k : ℕ) :
    ∃ C > 0, ∀ {r : ℝ}, 0 < r → ∀ x : E,
      ‖iteratedFDeriv ℝ k (mollifyAtScale ψ r f) x‖ ≤ C * r ^ (-(k : ℤ)) := by
  have hψk_int : Integrable (fun y ↦ ‖iteratedFDeriv ℝ k ψ y‖) volume :=
    ((hψ.continuous_iteratedFDeriv (by simp)).norm).integrable_of_hasCompactSupport
      (hψc.iteratedFDeriv k).norm
  let I : ℝ := ∫ y, ‖iteratedFDeriv ℝ k ψ y‖
  have hI : 0 ≤ I := integral_nonneg fun _ ↦ norm_nonneg _
  refine ⟨M * I + 1, by positivity, fun {r} hr x ↦ ?_⟩
  have hψr_sm : ContDiff ℝ (⊤ : ℕ∞) (scaledMollifier ψ r) :=
    (hψ.scaledMollifier r).of_le (WithTop.coe_le_coe.mpr le_top)
  have hψr_c : HasCompactSupport (scaledMollifier ψ r) := hψc.scaledMollifier hr.ne'
  have hdom : ∀ n : ℕ, (n : ℕ∞) ≤ ⊤ → ∃ φ : E → ℝ, Integrable φ volume ∧
      ∀ z h : E, ‖h‖ ≤ 1 → ‖iteratedFDeriv ℝ n (scaledMollifier ψ r) (z + h)‖ ≤ φ z := by
    intro n _
    obtain ⟨z₀, hz₀⟩ := (hψr_sm.continuous_iteratedFDeriv
      (by simp)).norm.exists_forall_ge_of_hasCompactSupport
        (hψr_c.iteratedFDeriv (𝕜 := ℝ) n).norm
    obtain ⟨R, hR⟩ :=
      (hψr_c.iteratedFDeriv (𝕜 := ℝ) n).isCompact.isBounded.subset_closedBall (0 : E)
    let S : Set E := Metric.closedBall (0 : E) (max R 0 + 1)
    let Cₙ : ℝ := ‖iteratedFDeriv ℝ n (scaledMollifier ψ r) z₀‖
    refine ⟨S.indicator (fun _ ↦ Cₙ),
      (integrableOn_const (isCompact_closedBall _ _).measure_lt_top.ne).integrable_indicator
        measurableSet_closedBall, fun z h hh ↦ ?_⟩
    by_cases hz : z ∈ S
    · rw [Set.indicator_of_mem hz]; exact hz₀ (z + h)
    · have h0 : iteratedFDeriv ℝ n (scaledMollifier ψ r) (z + h) = 0 := by
        by_contra hne
        have hmem := hR (subset_tsupport _ hne)
        rw [mem_closedBall_zero_iff] at hmem
        apply hz
        rw [mem_closedBall_zero_iff]
        calc ‖z‖ = ‖(z + h) - h‖ := by abel_nf
          _ ≤ ‖z + h‖ + ‖h‖ := norm_sub_le _ _
          _ ≤ max R 0 + 1 := add_le_add (hmem.trans (le_max_left R 0)) hh
      rw [h0, norm_zero]
      exact Set.indicator_nonneg (fun _ _ ↦ norm_nonneg _) z
  rw [mollifyAtScale_def, iteratedFDeriv_convolution_left_of_dominated
    (ContinuousLinearMap.lsmul ℝ ℝ) hψr_sm hdom hf (.of_forall hfM) (le_top : (k : ℕ∞) ≤ ⊤)]
  rw [convolution_def]
  have hint_bd : Integrable (fun y ↦ ‖iteratedFDeriv ℝ k (scaledMollifier ψ r) y‖ * M)
      volume := by
    have hcont : Continuous (iteratedFDeriv ℝ k (scaledMollifier ψ r)) :=
      hψr_sm.continuous_iteratedFDeriv (by simp)
    have hcs : HasCompactSupport (iteratedFDeriv ℝ k (scaledMollifier ψ r)) :=
      hψr_c.iteratedFDeriv (𝕜 := ℝ) k
    exact (hcont.norm.integrable_of_hasCompactSupport hcs.norm).mul_const M
  refine (norm_integral_le_of_norm_le hint_bd (.of_forall fun y ↦ ?_)).trans ?_
  · simp only [ContinuousLinearMap.flip_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.compContinuousMultilinearMapL_apply]
    refine ContinuousMultilinearMap.opNorm_le_bound (mul_nonneg (norm_nonneg _) hM) fun m ↦ ?_
    change ‖iteratedFDeriv ℝ k (scaledMollifier ψ r) y m • f (x - y)‖ ≤ _
    rw [norm_smul]
    calc ‖iteratedFDeriv ℝ k (scaledMollifier ψ r) y m‖ * ‖f (x - y)‖
        ≤ (‖iteratedFDeriv ℝ k (scaledMollifier ψ r) y‖ * ∏ i, ‖m i‖) * M :=
          mul_le_mul ((iteratedFDeriv ℝ k (scaledMollifier ψ r) y).le_opNorm m)
            (hfM (x - y)) (norm_nonneg _) (by positivity)
      _ = ‖iteratedFDeriv ℝ k (scaledMollifier ψ r) y‖ * M * ∏ i, ‖m i‖ := by ring
  · rw [integral_mul_const]
    have hnorm_sc : (fun y ↦ ‖iteratedFDeriv ℝ k (scaledMollifier ψ r) y‖) =
        fun y ↦ r ^ (-(k : ℤ)) * scaledMollifier (fun z ↦ ‖iteratedFDeriv ℝ k ψ z‖) r y := by
      ext y
      rw [iteratedFDeriv_scaledMollifier (hψ.of_le (by simp)) r y, norm_smul,
        Real.norm_of_nonneg (zpow_nonneg hr.le _), scaledMollifier_apply, smul_eq_mul,
        show (-( (Module.finrank ℝ E + k : ℕ) : ℤ)) =
          (-(k : ℤ)) + (-(Module.finrank ℝ E : ℤ)) by push_cast; ring,
        zpow_add₀ hr.ne', mul_assoc]
    rw [hnorm_sc, integral_const_mul, integral_scaledMollifier _ hr]
    calc r ^ (-(k : ℤ)) * I * M = (M * I) * r ^ (-(k : ℤ)) := by ring
      _ ≤ (M * I + 1) * r ^ (-(k : ℤ)) :=
          mul_le_mul_of_nonneg_right (by linarith) (zpow_nonneg hr.le _)

/-- **Section 4.1 (`L^∞` mollification):** Regularizing a bounded measurable function along any
regularization scale `σ` yields a `C^∞`-moderate smooth net. -/
theorem isModerateSmoothNet_mollifyAtScale_of_norm_le {ψ : E → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hψc : HasCompactSupport ψ) {f : E → F} (hf : AEStronglyMeasurable f volume) {M : ℝ}
    (hM : 0 ≤ M) (hfM : ∀ x : E, ‖f x‖ ≤ M) {σ : ℝ → ℝ} (hσ : IsRegularizationScale σ) :
    IsModerateSmoothNet (fun ε ↦ mollifyAtScale ψ (σ ε) f) := by
  have hf_loc : LocallyIntegrable f volume :=
    (memLp_top_of_bound hf M (.of_forall hfM)).locallyIntegrable le_top
  refine isModerateSmoothNet_iff.mpr ⟨fun ε hε ↦ ?_, fun _ _ k ↦ ?_⟩
  · exact (hψc.scaledMollifier (hσ.ne_zero hε)).contDiff_convolution_left
      (ContinuousLinearMap.lsmul ℝ ℝ) (hψ.scaledMollifier (σ ε)) hf_loc
  · obtain ⟨C, hC, hbd⟩ := norm_iteratedFDeriv_mollifyAtScale_le_of_norm_le hψ hψc hf hM hfM k
    obtain ⟨N, c, hc, hpow⟩ := isModerateNet_iff.mp (hσ.isModerateNet_zpow_neg k)
    refine ⟨N, C * c, by positivity, fun ε hε x _ ↦ ?_⟩
    have h1 : (σ ε) ^ (-(k : ℤ)) ≤ c * ε ^ (-(N : ℤ)) := by
      have hpow' := hpow ε hε
      rwa [Real.norm_of_nonneg (zpow_nonneg (hσ.pos hε).le _)] at hpow'
    calc ‖iteratedFDeriv ℝ k (mollifyAtScale ψ (σ ε) f) x‖
        ≤ C * (σ ε) ^ (-(k : ℤ)) := hbd (hσ.pos hε) x
      _ ≤ C * (c * ε ^ (-(N : ℤ))) := mul_le_mul_of_nonneg_left h1 hC.le
      _ = C * c * ε ^ (-(N : ℤ)) := by ring

/-- **Section 4.1 (logarithmic derivative bound):** Mollifying a bounded measurable function `f`
at the shifted logarithmic scale `logRegScale` gives `IsLogModerateOneAddLInftyNet` for
`fderiv ℝ (f * ψ_{logRegScale ε})`. -/
theorem isLogModerateOneAddLInftyNet_fderiv_mollifyAtScale_logRegScale {ψ : E → ℝ}
    (hψ : ContDiff ℝ 1 ψ) (hψc : HasCompactSupport ψ) {f : E → F}
    (hf : AEStronglyMeasurable f volume) {M : ℝ} (hM : 0 ≤ M) (hfM : ∀ x : E, ‖f x‖ ≤ M) :
    IsLogModerateOneAddLInftyNet (fun ε x ↦ fderiv ℝ (mollifyAtScale ψ (logRegScale ε) f) x) := by
  let I : ℝ := ∫ y, ‖fderiv ℝ ψ y‖
  have hI : 0 ≤ I := integral_nonneg fun _ ↦ norm_nonneg _
  refine isLogModerateOneAddLInftyNet_iff.mpr ⟨M * I + 1, by positivity, fun ε _ x ↦ ?_⟩
  have h1 := norm_fderiv_mollifyAtScale_le_of_norm_le hψ hψc hf hfM (logRegScale_pos ε) x
  rw [logRegScale_inv] at h1
  refine h1.trans ?_
  exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)

/-- **Section 4.1 (`ℝⁿ` coordinate derivative bound):** Coordinate partial derivatives
`∂_{x_k} (f * ψ_{logRegScale ε})` of a bounded measurable function satisfy
`IsLogModerateOneAddLInftyNet`. -/
theorem isLogModerateOneAddLInftyNet_coordDeriv_mollifyAtScale_logRegScale {n : ℕ}
    {ψ : CoordinateSpace n → ℝ} (hψ : ContDiff ℝ 1 ψ) (hψc : HasCompactSupport ψ)
    {f : CoordinateSpace n → F} (hf : AEStronglyMeasurable f volume) {M : ℝ} (hM : 0 ≤ M)
    (hfM : ∀ x : CoordinateSpace n, ‖f x‖ ≤ M) (k : Fin n) :
    IsLogModerateOneAddLInftyNet
      (fun ε x ↦ coordinateDeriv [k] (mollifyAtScale ψ (logRegScale ε) f) x) := by
  obtain ⟨c, hc, hbd⟩ := isLogModerateOneAddLInftyNet_fderiv_mollifyAtScale_logRegScale
    hψ hψc hf hM hfM
  refine isLogModerateOneAddLInftyNet_iff.mpr ⟨c, hc, fun ε hε x ↦ ?_⟩
  rw [coordinateDeriv_cons, coordinateDeriv_nil]
  calc ‖fderiv ℝ (mollifyAtScale ψ (logRegScale ε) f) x (EuclideanSpace.single k 1)‖
      ≤ ‖fderiv ℝ (mollifyAtScale ψ (logRegScale ε) f) x‖ *
          ‖(EuclideanSpace.single k (1 : ℝ) : CoordinateSpace n)‖ :=
        (fderiv ℝ _ x).le_opNorm _
    _ = ‖fderiv ℝ (mollifyAtScale ψ (logRegScale ε) f) x‖ := by simp
    _ ≤ c * (1 + |Real.log ε|) := hbd ε hε x

/-- Exponentiation of the `L^∞` logarithmic gradient bound yields a moderate net uniformly in `x`,
as used in Gronwall estimates for nonlinear hyperbolic/parabolic equations with discontinuous
data (`Section 4.1`, lines 1100–1104). -/
theorem isModerateNet_exp_mul_norm_fderiv_mollifyAtScale_logRegScale {ψ : E → ℝ}
    (hψ : ContDiff ℝ 1 ψ) (hψc : HasCompactSupport ψ) {f : E → F}
    (hf : AEStronglyMeasurable f volume) {M : ℝ} (hM : 0 ≤ M) (hfM : ∀ x : E, ‖f x‖ ≤ M)
    (T : ℝ) (x : E) :
    IsModerateNet
      (fun ε ↦ Real.exp (T * ‖fderiv ℝ (mollifyAtScale ψ (logRegScale ε) f) x‖)) := by
  have hlog := (isLogModerateOneAddLInftyNet_fderiv_mollifyAtScale_logRegScale hψ hψc hf hM
    hfM).eval x
  exact isModerateNet_exp_mul_norm_of_isLogModerateOneAddNet T hlog

end LInftyBounds

end LInftyLogMollification

/-! ### 3. Non-Vacuity, Negative, and Active Witnesses -/

section MollificationWitnesses

/-- Non-vacuity and negative witnesses for `IsRegularizationScale`: `logRegScale` is a
regularization scale tending to `0`, whereas the constant scale `1` fails `Tendsto · (𝓝[>] 0) (𝓝 0)`
and `ε ↦ Real.exp (-ε⁻¹)` fails the polynomial lower bound. -/
theorem exists_isRegularizationScale_and_not :
    (IsRegularizationScale logRegScale ∧ IsRegularizationScale id) ∧
      (¬ IsRegularizationScale (fun _ : ℝ ↦ (1 : ℝ))) ∧
      (¬ IsRegularizationScale (fun ε : ℝ ↦ Real.exp (-ε⁻¹))) := by
  refine ⟨⟨isRegularizationScale_logRegScale, isRegularizationScale_id⟩, fun h ↦ ?_, fun h ↦ ?_⟩
  · have hlim : (1 : ℝ) = 0 := tendsto_nhds_unique tendsto_const_nhds h.tendsto_zero
    norm_num at hlim
  · obtain ⟨c, hc, a, ha, hbd⟩ := h.exists_rpow_le
    let k : ℕ := Nat.ceil a + 1
    have hfa : ∀ ε ∈ Ioc (0 : ℝ) 1, Real.exp (-ε⁻¹) ≤ (k.factorial : ℝ) * ε ^ k := by
      intro ε hε
      have h1 := Real.pow_div_factorial_le_exp ε⁻¹ (inv_nonneg.mpr hε.1.le) k
      rw [Real.exp_neg, inv_eq_one_div, div_le_iff₀ (Real.exp_pos _)]
      have h2 : (ε⁻¹) ^ k ≤ Real.exp ε⁻¹ * (k.factorial : ℝ) :=
        (div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos k))).mp h1
      calc (1 : ℝ) = ε ^ k * (ε⁻¹) ^ k := by rw [← mul_pow, mul_inv_cancel₀ hε.1.ne', one_pow]
        _ ≤ (k.factorial : ℝ) * ε ^ k * Real.exp ε⁻¹ := by nlinarith [pow_nonneg hε.1.le k]
    let ε : ℝ := min 1 ((c / (2 * (k.factorial : ℝ))))
    have hε_pos : 0 < ε := lt_min one_pos (by positivity)
    have hε_mem : ε ∈ Ioc (0 : ℝ) 1 := ⟨hε_pos, min_le_left _ _⟩
    have h1 := (hbd ε hε_mem).trans (hfa ε hε_mem)
    have hk_ge : a + 1 ≤ (k : ℝ) := by
      have : a ≤ (Nat.ceil a : ℝ) := Nat.le_ceil a
      simp only [k]; push_cast; linarith
    have he_le : ε ^ (k : ℝ) ≤ ε ^ (a + 1) :=
      Real.rpow_le_rpow_of_exponent_ge hε_pos hε_mem.2 hk_ge
    rw [Real.rpow_natCast, Real.rpow_add hε_pos, Real.rpow_one] at he_le
    have hce : (k.factorial : ℝ) * ε ≤ c / 2 := by
      calc (k.factorial : ℝ) * ε ≤ (k.factorial : ℝ) * (c / (2 * (k.factorial : ℝ))) :=
            mul_le_mul_of_nonneg_left (min_le_right _ _) (Nat.cast_nonneg _)
        _ = c / 2 := by field_simp [(Nat.cast_pos.mpr (Nat.factorial_pos k)).ne']
    have h2 : (k.factorial : ℝ) * ε ^ k ≤ (c / 2) * ε ^ a := by
      calc (k.factorial : ℝ) * ε ^ k ≤ (k.factorial : ℝ) * (ε ^ a * ε) :=
            mul_le_mul_of_nonneg_left he_le (Nat.cast_nonneg _)
        _ = ((k.factorial : ℝ) * ε) * ε ^ a := by ring
        _ ≤ (c / 2) * ε ^ a := mul_le_mul_of_nonneg_right hce (Real.rpow_nonneg hε_pos.le a)
    have h3 := h1.trans h2
    have hpow_pos : 0 < ε ^ a := Real.rpow_pos_of_pos hε_pos a
    nlinarith

/-- Non-vacuity and negative witnesses for `IsLogModerateOneAddLInftyNet`. -/
theorem exists_isLogModerateOneAddLInftyNet_and_not {E F : Type*}
    [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedSpace ℝ F] [Nontrivial F] :
    (∃ v : ℝ → E → F, IsLogModerateOneAddLInftyNet v ∧ ∀ x, v (1 / 2) x ≠ 0) ∧
      (∃ v : ℝ → E → F, ¬ IsLogModerateOneAddLInftyNet v) := by
  obtain ⟨y, hy⟩ := exists_ne (0 : F)
  have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy
  refine ⟨⟨fun ε _ ↦ (logRegScale ε)⁻¹ • y,
    isLogModerateOneAddLInftyNet_iff.mpr ⟨‖y‖, hy_pos, fun ε _ _ ↦ by
      rw [norm_smul, logRegScale_inv, Real.norm_of_nonneg (by positivity), mul_comm]⟩,
    fun _ ↦ smul_ne_zero (inv_ne_zero (logRegScale_pos _).ne') hy⟩,
    ⟨fun ε _ ↦ ε⁻¹ • y, fun h ↦ ?_⟩⟩
  have hev := (h.eval (0 : E)).isModerateNet
  obtain ⟨c, hc, hbd⟩ := isLogModerateOneAddNet_iff.mp (h.eval (0 : E))
  let ε : ℝ := min 1 ((‖y‖ / (4 * c)) ^ 2)
  have hε_pos : 0 < ε := lt_min one_pos (by positivity)
  have hε_mem : ε ∈ Ioc (0 : ℝ) 1 := ⟨hε_pos, min_le_left _ _⟩
  have hbd_ε := hbd ε hε_mem
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hε_pos.le)] at hbd_ε
  have hlog : |Real.log ε| ≤ 2 * Real.sqrt ε⁻¹ := by
    rw [abs_of_nonpos (Real.log_nonpos hε_pos.le hε_mem.2), ← Real.log_inv]
    have hsq : Real.log ε⁻¹ = 2 * Real.log (Real.sqrt ε⁻¹) := by
      rw [← Real.log_rpow (Real.sqrt_pos.mpr (inv_pos.mpr hε_pos)), Real.sqrt_eq_rpow,
        ← Real.rpow_mul (inv_nonneg.mpr hε_pos.le)]; norm_num
    rw [hsq]; linarith [Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr (inv_pos.mpr hε_pos))]
  have h1_le : 1 ≤ Real.sqrt ε⁻¹ := Real.one_le_sqrt.mpr ((one_le_inv₀ hε_pos).mpr hε_mem.2)
  have h3 : c * (1 + |Real.log ε|) ≤ 3 * c * Real.sqrt ε⁻¹ := by nlinarith
  have h5 : Real.sqrt ε⁻¹ * ‖y‖ ≤ 3 * c := by
    have hsq_eq : ε⁻¹ = Real.sqrt ε⁻¹ * Real.sqrt ε⁻¹ :=
      (Real.mul_self_sqrt (inv_nonneg.mpr hε_pos.le)).symm
    nlinarith [hbd_ε.trans h3]
  have h6 : 4 * c / ‖y‖ ≤ Real.sqrt ε⁻¹ := by
    have hinv : (4 * c / ‖y‖) ^ 2 ≤ ε⁻¹ := by
      rw [le_inv_comm₀ (by positivity) hε_pos, ← inv_pow, inv_div]; exact min_le_right _ _
    exact (Real.sqrt_sq (by positivity)).symm.trans_le (Real.sqrt_le_sqrt hinv)
  have : 4 * c ≤ Real.sqrt ε⁻¹ * ‖y‖ := by
    calc 4 * c = (4 * c / ‖y‖) * ‖y‖ := by field_simp [hy_pos.ne']
      _ ≤ Real.sqrt ε⁻¹ * ‖y‖ := mul_le_mul_of_nonneg_right h6 hy_pos.le
  linarith

/-- Active witness for Proposition 2.1(i): mollifying the Dirac delta distribution
`Distribution.delta 0` on `CoordinateSpace 1` yields a `C^∞`-moderate (and `H^s`-moderate) net
that blows up like `ε⁻¹` at `x = 0`. -/
theorem exists_distributionMollify_delta_witness :
    ∃ (ψ : CoordinateSpace 1 → ℝ) (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ),
      IsModerateSmoothNet (fun ε ↦ distributionMollify
        (Distribution.delta (0 : CoordinateSpace 1) :
          𝓓'((⊤ : Opens (CoordinateSpace 1)), ℝ)) ψ hψ hψc ε) ∧
      distributionMollify (Distribution.delta (0 : CoordinateSpace 1) :
        𝓓'((⊤ : Opens (CoordinateSpace 1)), ℝ)) ψ hψ hψc (1 / 2) 0 ≠ 0 := by
  let b : ContDiffBump (0 : CoordinateSpace 1) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  let u : 𝓓'((⊤ : Opens (CoordinateSpace 1)), ℝ) := Distribution.delta (0 : CoordinateSpace 1)
  have hu : IsCompact (Distribution.dsupport u) := by
    rw [Distribution.dsupport_delta (0 : CoordinateSpace 1) trivial]
    exact isCompact_singleton
  refine ⟨b, b.contDiff, b.hasCompactSupport,
    isModerateSmoothNet_distributionMollify hu b b.contDiff b.hasCompactSupport
      isRegularizationScale_id, ?_⟩
  rw [distributionMollify_apply_of_ne_zero u b b.contDiff b.hasCompactSupport (by norm_num)]
  have hb_supp : HasCompactSupport (fun y ↦ b (-y)) :=
    b.hasCompactSupport.comp_homeomorph (Homeomorph.neg (CoordinateSpace 1))
  let ρ : 𝓓((⊤ : Opens (CoordinateSpace 1)), ℝ) :=
    scaledMollifierTestFunction (ψ := fun y ↦ b (-y)) (b.contDiff.comp contDiff_neg)
      hb_supp (r := (1 / 2 : ℝ)) (by norm_num)
  have hmaps : MapsTo (· + (0 : CoordinateSpace 1)) (⊤ : Opens (CoordinateSpace 1))
      (⊤ : Opens (CoordinateSpace 1)) := fun _ _ ↦ trivial
  let φ : 𝓓((⊤ : Opens (CoordinateSpace 1)), ℝ) :=
    TauCeti.translateTestFunction hmaps ρ
  change u.translatePairing ρ 0 ≠ 0
  rw [Distribution.translatePairing_eq u (ρ := ρ) (φ := φ)
    fun y ↦ TauCeti.translateTestFunction_apply hmaps ρ y]
  change Distribution.delta (0 : CoordinateSpace 1) φ ≠ 0
  rw [Distribution.delta_apply]
  have hφ0 : φ 0 = (1 / 2 : ℝ) ^ (-(1 : ℤ)) := by
    dsimp only [φ, ρ]
    rw [TauCeti.translateTestFunction_apply, sub_zero, scaledMollifierTestFunction_apply,
      scaledMollifier_apply, finrank_euclideanSpace_fin, Nat.cast_one, smul_zero, neg_zero,
      b.one_of_mem_closedBall (Metric.mem_closedBall_self (by norm_num)), smul_eq_mul, mul_one]
  rw [hφ0]
  norm_num

/-- Active witness for Section 4.1 (`L^∞` mollification at `logRegScale`): regularizing the
Heaviside step function `Set.indicator {x : CoordinateSpace 1 | 0 ≤ x 0} 1` at `logRegScale`
produces a `C^∞`-moderate net whose spatial derivative satisfies `IsLogModerateOneAddLInftyNet`. -/
theorem exists_heaviside_logRegScale_witness :
    ∃ (ψ : CoordinateSpace 1 → ℝ), ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧
      let H : CoordinateSpace 1 → ℝ := Set.indicator {x : CoordinateSpace 1 | 0 ≤ x 0} 1
      IsModerateSmoothNet (fun ε ↦ mollifyAtScale ψ (logRegScale ε) H) ∧
      IsLogModerateOneAddLInftyNet
        (fun ε x ↦ fderiv ℝ (mollifyAtScale ψ (logRegScale ε) H) x) := by
  let b : ContDiffBump (0 : CoordinateSpace 1) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  let H : CoordinateSpace 1 → ℝ := Set.indicator {x : CoordinateSpace 1 | 0 ≤ x 0} 1
  have hH_meas : AEStronglyMeasurable H volume :=
    (aestronglyMeasurable_const (b := (1 : ℝ))).indicator
      (measurableSet_le measurable_const (EuclideanSpace.proj (0 : Fin 1)).continuous.measurable)
  have hH_bd : ∀ x : CoordinateSpace 1, ‖H x‖ ≤ 1 := fun x ↦ by
    by_cases hx : 0 ≤ x 0 <;> simp [H, hx]
  refine ⟨b, b.contDiff, b.hasCompactSupport,
    isModerateSmoothNet_mollifyAtScale_of_norm_le b.contDiff b.hasCompactSupport hH_meas
      zero_le_one hH_bd isRegularizationScale_logRegScale,
    isLogModerateOneAddLInftyNet_fderiv_mollifyAtScale_logRegScale
      (b.contDiff.of_le (WithTop.coe_le_coe.mpr le_top)) b.hasCompactSupport hH_meas
      zero_le_one hH_bd⟩

end MollificationWitnesses

end VeryWeakSolution
