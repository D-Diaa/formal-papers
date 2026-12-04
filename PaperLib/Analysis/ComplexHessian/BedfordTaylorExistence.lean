/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.ComplexHessian.ChernLevineNirenberg

import Mathlib.Analysis.Calculus.BumpFunction.SmoothApprox
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Complex.LeviForm

/-!
# Bedford–Taylor Monge–Ampère Measure Existence, Weak Continuity, and Homogeneity

Constructive existence (under standard Lean axioms) of the Bedford–Taylor pluripotential
Monge–Ampère measure $(dd^c u)^n$ for every continuous plurisubharmonic function `u` on an open
subset `Ω ⊆ EuclideanSpace ℂ (Fin n)`:

1. **Weak stability and Cauchyness of smooth approximations**:
   `Complex.tendsto_sub_integral_complexHessianOp_of_tendstoLocallyUniformlyOn` and
   `Complex.cauchySeq_integral_complexHessianOp_of_tendstoLocallyUniformlyOn`.
2. **Riesz–Markov–Kakutani construction and characterization**:
   `Complex.bedfordTaylorRieszMeasure`,
   `Complex.isBedfordTaylorMeasureOn_bedfordTaylorRieszMeasure`,
   `Complex.bedfordTaylorRieszMeasure_eq_bedfordTaylorMeasure`.
3. **Weak continuity, constant translation invariance, and homogeneity**:
   `Complex.isBedfordTaylorMeasureOn_tendstoLocallyUniformlyOn`,
   `Complex.bedfordTaylorMeasure_add_const`, and `Complex.bedfordTaylorMeasure_smul`.

## Main declarations

* `Complex.tendsto_sub_integral_complexHessianOp_of_tendstoLocallyUniformlyOn`,
  `Complex.cauchySeq_integral_complexHessianOp_of_tendstoLocallyUniformlyOn`
* `Complex.bedfordTaylorRieszMeasure`,
  `Complex.isBedfordTaylorMeasureOn_bedfordTaylorRieszMeasure`,
  `Complex.bedfordTaylorRieszMeasure_eq_bedfordTaylorMeasure`
* `Complex.isBedfordTaylorMeasureOn_tendstoLocallyUniformlyOn`,
  `Complex.bedfordTaylorMeasure_add_const`, `Complex.bedfordTaylorMeasure_smul`
-/

public section

noncomputable section

open Bornology Filter Function Matrix MeasureTheory Metric Set TopologicalSpace
open scoped BigOperators CompactlySupported ComplexOrder ContDiff Convolution ENNReal
  InnerProductSpace Real Topology

namespace Complex

section WeakCauchyAndStability

variable {n : ℕ}

private lemma integrableOn_of_continuousOn_support_subset {F : Type*} [NormedAddCommGroup F]
    {U K : Set (EuclideanSpace ℂ (Fin n))} (hU : IsOpen U) (hK : IsCompact K)
    (hKU : K ⊆ U) {g : EuclideanSpace ℂ (Fin n) → F} (hg : ContinuousOn g U)
    (hsupp : ∀ z ∉ K, g z = 0) : IntegrableOn g U volume := by
  have hind : Integrable (Set.indicator K g) volume :=
    ((hg.mono hKU).integrableOn_compact hK).integrable_indicator hK.measurableSet
  refine hind.integrableOn.congr_fun (fun z _ ↦ ?_) hU.measurableSet
  by_cases hz : z ∈ K
  · exact Set.indicator_of_mem hz g
  · rw [Set.indicator_of_notMem hz, hsupp z hz]

private lemma sSup_abs_image_nonneg {f : EuclideanSpace ℂ (Fin n) → ℝ}
    {L : Set (EuclideanSpace ℂ (Fin n))} (hL : IsCompact L) (hf : ContinuousOn f L) :
    0 ≤ sSup ((fun z ↦ |f z|) '' L) := by
  rcases L.eq_empty_or_nonempty with rfl | ⟨z₀, hz₀⟩
  · simp
  · exact (abs_nonneg (f z₀)).trans
      (le_csSup (hL.image_of_continuousOn hf.abs).bddAbove (mem_image_of_mem _ hz₀))

private lemma prod_le_pow_of_bounds {ι : Type*} (s : Finset ι) {f : ι → ℝ} {C : ℝ}
    (hC : 0 ≤ C) (hf : ∀ r ∈ s, 0 ≤ f r ∧ f r ≤ C) :
    ∏ r ∈ s, f r ≤ C ^ s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, pow_succ']
    have ha' := hf a (Finset.mem_insert_self a s)
    exact mul_le_mul ha'.2 (ih fun r hr ↦ hf r (Finset.mem_insert_of_mem hr))
      (Finset.prod_nonneg fun r hr ↦ (hf r (Finset.mem_insert_of_mem hr)).1) hC

private lemma leviMatrix_eq_zero_of_notMem_tsupport {η : EuclideanSpace ℂ (Fin n) → ℝ}
    {z : EuclideanSpace ℂ (Fin n)} (hz : z ∉ tsupport η) : leviMatrix η z = 0 := by
  have h0 : η =ᶠ[𝓝 z] 0 := notMem_tsupport_iff_eventuallyEq.mp hz
  ext i j
  rw [leviMatrix_apply, TauCeti.leviForm_congr_of_eventuallyEq h0]
  apply Complex.ext <;> simp [TauCeti.re_leviForm_apply, TauCeti.im_leviForm_apply]

private lemma exists_smooth_approx_tsupport_subset
    {K K₁ : Set (EuclideanSpace ℂ (Fin n))} (hK : IsCompact K) (hKK₁ : K ⊆ interior K₁)
    (χ : C_c(EuclideanSpace ℂ (Fin n), ℝ)) (hχK : tsupport χ ⊆ K) {ε : ℝ} (hε : 0 < ε) :
    ∃ χs : EuclideanSpace ℂ (Fin n) → ℝ,
      ContDiff ℝ ∞ χs ∧ HasCompactSupport χs ∧ tsupport χs ⊆ K₁ ∧
      ∀ z, |χs z - χ z| < ε := by
  obtain ⟨g, hg_cd, hg_dist⟩ :=
    (CompactlySupportedContinuousMapClass.uniformContinuous χ).exists_contDiff_dist_le hε
  obtain ⟨η, hη_cd, hη_range, hη_one, hη_cpt, hη_ts⟩ :=
    hK.exists_contDiff_cutoff isOpen_interior hKK₁
  refine ⟨fun z ↦ η z * g z, hη_cd.mul hg_cd, hη_cpt.mul_right, ?_, fun z ↦ ?_⟩
  · exact (closure_minimal (fun w hw ↦ by
      by_contra hnot
      exact hw (by simp [image_eq_zero_of_notMem_tsupport hnot])) (isClosed_tsupport η)).trans
      (hη_ts.trans interior_subset)
  · have hη_mem := hη_range (mem_range_self z)
    dsimp only
    by_cases hz : z ∈ K
    · rw [show η z = 1 from interior_subset (hη_one hz), one_mul]
      simpa [Real.dist_eq] using hg_dist z
    · have hχ0 : χ z = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ hz (hχK h)
      rw [hχ0, sub_zero, abs_mul, abs_of_nonneg hη_mem.1]
      have hgz : |g z| < ε := by simpa [Real.dist_eq, hχ0] using hg_dist z
      exact (mul_le_of_le_one_left (abs_nonneg _) hη_mem.2).trans_lt hgz

private lemma exists_uniform_mass_bound_of_tendstoLocallyUniformlyOn
    {U K₁ L Lbig W : Set (EuclideanSpace ℂ (Fin n))} (hU : IsOpen U) (hK₁ : IsCompact K₁)
    (hL : IsCompact L) (hLbig : IsCompact Lbig) (hW : IsOpen W)
    (hK₁L : K₁ ⊆ interior L) (hLW : L ⊆ W) (hWLbig : W ⊆ Lbig) (hLbigU : Lbig ⊆ U)
    {u : EuclideanSpace ℂ (Fin n) → ℝ} {φ : ℕ → EuclideanSpace ℂ (Fin n) → ℝ}
    (hφ_reg : ∀ k, ContDiffOn ℝ 2 (φ k) U ∧ IsPlurisubharmonicOn (fun z ↦ (φ k z : EReal)) U)
    (hφ_lim : TendstoLocallyUniformlyOn φ u atTop U) :
    ∃ M > 0, ∃ N : ℕ, ∀ k ≥ N,
      ∫ z in K₁, (2 : ℝ) ^ n * complexHessianOp n (φ k) z ∂volume ≤ M := by
  obtain ⟨C_cln, hC_nn, hcln⟩ := exists_cln_bound_polarizedDet hW hK₁ hL hK₁L hLW
  have hu_cont : ContinuousOn u U :=
    hφ_lim.continuousOn (Frequently.of_forall fun k ↦ (hφ_reg k).1.continuousOn)
  have hLU : L ⊆ U := hLW.trans (hWLbig.trans hLbigU)
  obtain ⟨Mu₀, hMu₀⟩ := hL.exists_bound_of_continuousOn (hu_cont.mono hLU)
  let Mu : ℝ := max 0 Mu₀
  have hφ_unif : TendstoUniformlyOn φ u atTop L :=
    (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hL).mp (hφ_lim.mono hLU)
  obtain ⟨N, hN⟩ := eventually_atTop.mp (Metric.tendstoUniformlyOn_iff.mp hφ_unif 1 zero_lt_one)
  let M : ℝ := max 1 (((2 : ℝ) ^ n / (Nat.factorial n : ℝ)) *
    (C_cln * (Mu + 2) ^ n) + (2 : ℝ) ^ n * volume.real K₁)
  refine ⟨M, zero_lt_one.trans_le (le_max_left _ _), N, fun k hk ↦ ?_⟩
  obtain ⟨V, ψ, hV_open, hLbigV, _hVU, hψ_c3, hψ_psh, hψ_c0, hψ_hess⟩ :=
    exists_c3_psh_near_c2 hU hLbig hLbigU (hφ_reg k).1 (hφ_reg k).2 zero_lt_one
  have hWV : W ⊆ V := hWLbig.trans hLbigV
  have hK₁Lbig : K₁ ⊆ Lbig := hK₁L.trans (interior_subset.trans (hLW.trans hWLbig))
  have hψ_mass : ∫ z in K₁, (2 : ℝ) ^ n * complexHessianOp n ψ z ∂volume ≤
      ((2 : ℝ) ^ n / (Nat.factorial n : ℝ)) * (C_cln * (Mu + 2) ^ n) := by
    have hpol := hcln Finset.univ (fun _ ↦ ψ) (fun _ _ ↦ ⟨hψ_c3.mono hWV, hψ_psh.mono hWV⟩)
      (fun _ h ↦ (h (Finset.mem_univ _)).elim)
    have hsupp_le : ∀ _r ∈ (Finset.univ : Finset (Fin n)),
        sSup ((fun z ↦ |ψ z|) '' L) ≤ Mu + 2 := fun _ _ ↦ by
      rcases L.eq_empty_or_nonempty with rfl | hLne
      · simp only [image_empty, Real.sSup_empty]; positivity
      · refine csSup_le (hLne.image _) ?_
        rintro _ ⟨z, hzL, rfl⟩
        have hz_ub : |u z| ≤ Mu := (hMu₀ z hzL).trans (le_max_right 0 Mu₀)
        have hz_φ : |φ k z - u z| < 1 := by
          simpa [Real.dist_eq, abs_sub_comm] using hN k hk z hzL
        have hz_ψ : |ψ z - φ k z| < 1 := hψ_c0 z (hWLbig (hLW hzL))
        have htri1 : |ψ z| ≤ |ψ z - u z| + |u z| := by
          simpa using abs_add_le (ψ z - u z) (u z)
        have htri2 : |ψ z - u z| ≤ |ψ z - φ k z| + |φ k z - u z| := abs_sub_le _ _ _
        linarith
    have hprod_le : ∏ r ∈ (Finset.univ : Finset (Fin n)), sSup ((fun z ↦ |ψ z|) '' L) ≤
        (Mu + 2) ^ n := by
      have hMu2 : 0 ≤ Mu + 2 := by linarith [le_max_left 0 Mu₀]
      simpa only [Finset.card_univ, Fintype.card_fin] using
        prod_le_pow_of_bounds (Finset.univ : Finset (Fin n)) hMu2 fun r hr ↦
          ⟨sSup_abs_image_nonneg hL (hψ_c3.continuousOn.mono ((hLW.trans hWLbig).trans hLbigV)),
            hsupp_le r hr⟩
    have hfac_pos : (0 : ℝ) < (Nat.factorial n : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
    have heq_pol : ∫ z in K₁, (2 : ℝ) ^ n * complexHessianOp n ψ z ∂volume =
        ((2 : ℝ) ^ n / (Nat.factorial n : ℝ)) *
          ∫ z in K₁, (polarizedDet (fun _ ↦ leviMatrix ψ z)).re ∂volume := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun hK₁.measurableSet fun z _ ↦ ?_
      rw [polarizedDet_self, Fintype.card_fin, ← Complex.ofReal_natCast, Complex.re_ofReal_mul,
        complexHessianOp_def, hermitianElemSymm_self]
      field_simp [hfac_pos.ne']
    rw [heq_pol]
    exact mul_le_mul_of_nonneg_left (hpol.trans (mul_le_mul_of_nonneg_left hprod_le hC_nn))
      (by positivity)
  have hint_φ : IntegrableOn (fun z ↦ (2 : ℝ) ^ n * complexHessianOp n (φ k) z) K₁ volume :=
    (continuousOn_const.mul ((continuousOn_complexHessianOp_self hU (hφ_reg k).1).mono
      (hK₁Lbig.trans hLbigU))).integrableOn_compact hK₁
  have hint_ψ : IntegrableOn
      (fun z ↦ (2 : ℝ) ^ n * complexHessianOp n ψ z + (2 : ℝ) ^ n) K₁ volume :=
    ((continuousOn_const.mul ((continuousOn_complexHessianOp_self hV_open
      (hψ_c3.of_le (by norm_num))).mono (hK₁Lbig.trans hLbigV))).add
      continuousOn_const).integrableOn_compact hK₁
  have hmono : ∫ z in K₁, (2 : ℝ) ^ n * complexHessianOp n (φ k) z ∂volume ≤
      ∫ z in K₁, ((2 : ℝ) ^ n * complexHessianOp n ψ z + (2 : ℝ) ^ n) ∂volume := by
    refine setIntegral_mono_on hint_φ hint_ψ hK₁.measurableSet fun z hz ↦ ?_
    have hle : complexHessianOp n (φ k) z ≤ complexHessianOp n ψ z + 1 := by
      linarith [(abs_le.mp (hψ_hess z (hK₁Lbig hz)).le).1]
    have h2 : (0 : ℝ) ≤ (2 : ℝ) ^ n := by positivity
    nlinarith
  have hint_split : ∫ z in K₁, ((2 : ℝ) ^ n * complexHessianOp n ψ z + (2 : ℝ) ^ n) ∂volume =
      (∫ z in K₁, (2 : ℝ) ^ n * complexHessianOp n ψ z ∂volume) +
        (2 : ℝ) ^ n * volume.real K₁ := by
    have h1 : IntegrableOn (fun z ↦ (2 : ℝ) ^ n * complexHessianOp n ψ z) K₁ volume :=
      (continuousOn_const.mul ((continuousOn_complexHessianOp_self hV_open
        (hψ_c3.of_le (by norm_num))).mono (hK₁Lbig.trans hLbigV))).integrableOn_compact hK₁
    have h2 : IntegrableOn (fun _ : EuclideanSpace ℂ (Fin n) ↦ (2 : ℝ) ^ n) K₁ volume :=
      continuousOn_const.integrableOn_compact hK₁
    rw [integral_add h1 h2, setIntegral_const, smul_eq_mul, mul_comm (volume.real K₁)]
  have hbound : (∫ z in K₁, (2 : ℝ) ^ n * complexHessianOp n ψ z ∂volume) +
      (2 : ℝ) ^ n * volume.real K₁ ≤ M := by
    have hle := add_le_add_left hψ_mass ((2 : ℝ) ^ n * volume.real K₁)
    have hM_def : (((2 : ℝ) ^ n / (Nat.factorial n : ℝ)) * (C_cln * (Mu + 2) ^ n) +
        (2 : ℝ) ^ n * volume.real K₁) ≤ M :=
      le_max_right (1 : ℝ) (((2 : ℝ) ^ n / (Nat.factorial n : ℝ)) * (C_cln * (Mu + 2) ^ n) +
        (2 : ℝ) ^ n * volume.real K₁)
    linarith
  linarith

/-- **Weak stability of classical Monge–Ampère integrals**: for any open `U ⊆ ℂⁿ`, compact
`K ⊆ U`, sequences `φ_k, ψ_k ∈ C²(U) ∩ PSH(U)` converging locally uniformly on `U` to the same
limit `u`, and `χ ∈ C_c(ℂⁿ, ℝ)` with `tsupport χ ⊆ K`, the difference
`∫_U χ · 2^n H_n[φ_k] - ∫_U χ · 2^n H_n[ψ_k]` tends to `0`. -/
theorem tendsto_sub_integral_complexHessianOp_of_tendstoLocallyUniformlyOn
    {U K : Set (EuclideanSpace ℂ (Fin n))} (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U)
    {u : EuclideanSpace ℂ (Fin n) → ℝ} {φ ψ : ℕ → EuclideanSpace ℂ (Fin n) → ℝ}
    (hφ_reg : ∀ k, ContDiffOn ℝ 2 (φ k) U ∧ IsPlurisubharmonicOn (fun z ↦ (φ k z : EReal)) U)
    (hψ_reg : ∀ k, ContDiffOn ℝ 2 (ψ k) U ∧ IsPlurisubharmonicOn (fun z ↦ (ψ k z : EReal)) U)
    (hφ_lim : TendstoLocallyUniformlyOn φ u atTop U)
    (hψ_lim : TendstoLocallyUniformlyOn ψ u atTop U)
    (χ : C_c(EuclideanSpace ℂ (Fin n), ℝ)) (hχK : tsupport χ ⊆ K) :
    Tendsto (fun k ↦
      ∫ z in U, χ z * ((2 : ℝ) ^ n * complexHessianOp n (φ k) z) ∂volume -
      ∫ z in U, χ z * ((2 : ℝ) ^ n * complexHessianOp n (ψ k) z) ∂volume) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨δ₀, hδ₀_pos, hδ₀_sub⟩ := hK.exists_thickening_subset_open hU hKU
  let δ : ℝ := δ₀ / 4
  have hδ_pos : 0 < δ := by positivity
  let K₁ : Set (EuclideanSpace ℂ (Fin n)) := cthickening δ K
  let L : Set (EuclideanSpace ℂ (Fin n)) := cthickening (2 * δ) K
  let W : Set (EuclideanSpace ℂ (Fin n)) := thickening (3 * δ) K
  let Lbig : Set (EuclideanSpace ℂ (Fin n)) := cthickening (3 * δ) K
  have hK₁ : IsCompact K₁ := hK.cthickening
  have hL : IsCompact L := hK.cthickening
  have hLbig : IsCompact Lbig := hK.cthickening
  have hW : IsOpen W := isOpen_thickening
  have hKK₁ : K ⊆ interior K₁ := (interior_maximal (thickening_subset_cthickening δ K)
    isOpen_thickening).trans' (self_subset_thickening hδ_pos K)
  have hK₁L : K₁ ⊆ interior L := (interior_maximal
    (thickening_subset_cthickening (2 * δ) K) isOpen_thickening).trans'
    (cthickening_subset_thickening' (by positivity) (by linarith) K)
  have hLW : L ⊆ W := cthickening_subset_thickening' (by positivity) (by linarith) K
  have hWLbig : W ⊆ Lbig := thickening_subset_cthickening (3 * δ) K
  have hLbigU : Lbig ⊆ U :=
    (cthickening_subset_thickening' hδ₀_pos (by dsimp [δ]; linarith) K).trans hδ₀_sub
  have hK₁W : K₁ ⊆ W := hK₁L.trans (interior_subset.trans hLW)
  have hK₁U : K₁ ⊆ U := hK₁W.trans (hWLbig.trans hLbigU)
  have hLU : L ⊆ U := hLW.trans (hWLbig.trans hLbigU)
  have hK₁Lbig : K₁ ⊆ Lbig := hK₁W.trans hWLbig
  obtain ⟨M₁, hM₁_pos, N₁, hM₁⟩ := exists_uniform_mass_bound_of_tendstoLocallyUniformlyOn
    hU hK₁ hL hLbig hW hK₁L hLW hWLbig hLbigU hφ_reg hφ_lim
  obtain ⟨M₂, hM₂_pos, N₂, hM₂⟩ := exists_uniform_mass_bound_of_tendstoLocallyUniformlyOn
    hU hK₁ hL hLbig hW hK₁L hLW hWLbig hLbigU hψ_reg hψ_lim
  let M_mass : ℝ := max M₁ M₂
  have hM_mass_pos : 0 < M_mass := lt_max_of_lt_left hM₁_pos
  let ε₁ : ℝ := ε / (4 * M_mass)
  have hε₁_pos : 0 < ε₁ := div_pos hε (by positivity)
  obtain ⟨χs, hχs_cd, hχs_cpt, hχs_supp, hχs_dist⟩ :=
    exists_smooth_approx_tsupport_subset hK hKK₁ χ hχK hε₁_pos
  obtain ⟨C_χ, hC_χ_nn, hχ_psd⟩ :=
    leviMatrix_posSemidef_bounds_of_contDiff_hasCompactSupport
      (hχs_cd.of_le (by norm_num)) hχs_cpt
  obtain ⟨C_cln, hC_cln_nn, hcln⟩ := exists_cln_bound_polarizedDet hW hK₁ hL hK₁L hLW
  have hu_cont : ContinuousOn u U :=
    hφ_lim.continuousOn (Frequently.of_forall fun k ↦ (hφ_reg k).1.continuousOn)
  obtain ⟨Mu₀, hMu₀⟩ := hL.exists_bound_of_continuousOn (hu_cont.mono hLU)
  let Mu : ℝ := max 0 Mu₀
  have hφ_unifL : TendstoUniformlyOn φ u atTop L :=
    (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hL).mp (hφ_lim.mono hLU)
  have hψ_unifL : TendstoUniformlyOn ψ u atTop L :=
    (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hL).mp (hψ_lim.mono hLU)
  obtain ⟨N₃, hN₃⟩ := eventually_atTop.mp (Metric.tendstoUniformlyOn_iff.mp hφ_unifL 1 zero_lt_one)
  obtain ⟨N₄, hN₄⟩ := eventually_atTop.mp (Metric.tendstoUniformlyOn_iff.mp hψ_unifL 1 zero_lt_one)
  obtain ⟨Mχ₀, hMχ₀⟩ := hχs_cd.continuous.norm.bddAbove_range_of_hasCompactSupport hχs_cpt.norm
  let Mχ : ℝ := max 0 Mχ₀ * (2 : ℝ) ^ n * volume.real K₁
  have hMχ_nn : 0 ≤ Mχ := mul_nonneg (mul_nonneg (le_max_left 0 Mχ₀) (by positivity))
    MeasureTheory.measureReal_nonneg
  let A : ℝ := ((2 : ℝ) ^ n / (Nat.factorial n : ℝ)) * (n : ℝ) * C_χ * C_cln * (Mu + 2) ^ (n - 1)
  have hA_nn : 0 ≤ A := by
    have : 0 ≤ Mu + 2 := by linarith [le_max_left 0 Mu₀]
    positivity
  let δ₂ : ℝ := min 1 (ε / (16 * (Mχ + A + 1)))
  have hδ₂_pos : 0 < δ₂ := lt_min zero_lt_one (div_pos hε (by positivity))
  have hφ_unifK₁ : TendstoUniformlyOn φ u atTop K₁ :=
    (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hK₁).mp (hφ_lim.mono hK₁U)
  have hψ_unifK₁ : TendstoUniformlyOn ψ u atTop K₁ :=
    (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hK₁).mp (hψ_lim.mono hK₁U)
  let η₃ : ℝ := ε / (16 * (A + 1))
  have hη₃_pos : 0 < η₃ := div_pos hε (by positivity)
  obtain ⟨N₅, hN₅⟩ := eventually_atTop.mp (Metric.tendstoUniformlyOn_iff.mp hφ_unifK₁ η₃ hη₃_pos)
  obtain ⟨N₆, hN₆⟩ := eventually_atTop.mp (Metric.tendstoUniformlyOn_iff.mp hψ_unifK₁ η₃ hη₃_pos)
  refine ⟨max (max N₁ N₂) (max (max N₃ N₄) (max N₅ N₆)), fun k hk ↦ ?_⟩
  have hk₁ : N₁ ≤ k := (le_max_left _ _).trans ((le_max_left _ _).trans hk)
  have hk₂ : N₂ ≤ k := (le_max_right _ _).trans ((le_max_left _ _).trans hk)
  have hk₃ : N₃ ≤ k := (le_max_left _ _).trans ((le_max_left _ _).trans
    ((le_max_right _ _).trans hk))
  have hk₄ : N₄ ≤ k := (le_max_right _ _).trans ((le_max_left _ _).trans
    ((le_max_right _ _).trans hk))
  have hk₅ : N₅ ≤ k := (le_max_left _ _).trans ((le_max_right _ _).trans
    ((le_max_right _ _).trans hk))
  have hk₆ : N₆ ≤ k := (le_max_right _ _).trans ((le_max_right _ _).trans
    ((le_max_right _ _).trans hk))
  have htrunc : ∀ (g : EuclideanSpace ℂ (Fin n) → ℝ),
      ContDiffOn ℝ 2 g U → IsPlurisubharmonicOn (fun z ↦ (g z : EReal)) U →
      ∫ z in K₁, (2 : ℝ) ^ n * complexHessianOp n g z ∂volume ≤ M_mass →
      |(∫ z in U, χ z * ((2 : ℝ) ^ n * complexHessianOp n g z) ∂volume) -
          (∫ z in U, χs z * ((2 : ℝ) ^ n * complexHessianOp n g z) ∂volume)| ≤ ε / 4 := by
    intro g hg_c2 hg_psh hg_mass
    have hint_g1 : IntegrableOn (fun z ↦ χ z * ((2 : ℝ) ^ n * complexHessianOp n g z)) U volume :=
      integrableOn_of_continuousOn_support_subset hU hK₁ hK₁U
        (χ.continuous.continuousOn.mul (continuousOn_const.mul
          (continuousOn_complexHessianOp_self hU hg_c2)))
        fun z hz ↦ by
          rw [image_eq_zero_of_notMem_tsupport (fun h ↦ hz (interior_subset (hKK₁ (hχK h)))),
            zero_mul]
    have hint_g2 : IntegrableOn (fun z ↦ χs z * ((2 : ℝ) ^ n * complexHessianOp n g z))
        U volume :=
      integrableOn_of_continuousOn_support_subset hU hK₁ hK₁U
        (hχs_cd.continuous.continuousOn.mul (continuousOn_const.mul
          (continuousOn_complexHessianOp_self hU hg_c2)))
        fun z hz ↦ by rw [image_eq_zero_of_notMem_tsupport (fun h ↦ hz (hχs_supp h)), zero_mul]
    have hdiff_eq : (∫ z in U, χ z * ((2 : ℝ) ^ n * complexHessianOp n g z) ∂volume) -
        (∫ z in U, χs z * ((2 : ℝ) ^ n * complexHessianOp n g z) ∂volume) =
        ∫ z in K₁, (χ z - χs z) * ((2 : ℝ) ^ n * complexHessianOp n g z) ∂volume := by
      rw [← integral_sub hint_g1 hint_g2]
      refine (setIntegral_eq_of_subset_of_ae_sdiff_eq_zero
        (f := fun z ↦ χ z * ((2 : ℝ) ^ n * complexHessianOp n g z) -
          χs z * ((2 : ℝ) ^ n * complexHessianOp n g z))
        hU.measurableSet.nullMeasurableSet hK₁U
        (Eventually.of_forall fun z ⟨_, hzK₁⟩ ↦ ?_)).trans
        (setIntegral_congr_fun hK₁.measurableSet fun z _ ↦ (sub_mul (χ z) (χs z) _).symm)
      rw [image_eq_zero_of_notMem_tsupport (fun h ↦ hzK₁ (interior_subset (hKK₁ (hχK h)))),
        image_eq_zero_of_notMem_tsupport (fun h ↦ hzK₁ (hχs_supp h)), zero_mul, sub_self]
    rw [hdiff_eq]
    have hint_K₁ : IntegrableOn
        (fun z ↦ (χ z - χs z) * ((2 : ℝ) ^ n * complexHessianOp n g z)) K₁ volume :=
      ((hint_g1.sub hint_g2).mono_set hK₁U).congr_fun
        (fun z _ ↦ (sub_mul (χ z) (χs z) _).symm) hK₁.measurableSet
    have hint_rhs : IntegrableOn (fun z ↦ ε₁ * ((2 : ℝ) ^ n * complexHessianOp n g z))
        K₁ volume :=
      ((continuousOn_const.mul ((continuousOn_complexHessianOp_self hU hg_c2).mono
        hK₁U)).integrableOn_compact hK₁).const_mul ε₁
    calc |∫ z in K₁, (χ z - χs z) * ((2 : ℝ) ^ n * complexHessianOp n g z) ∂volume|
        ≤ ∫ z in K₁, |(χ z - χs z) * ((2 : ℝ) ^ n * complexHessianOp n g z)| ∂volume := by
          simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm
            (fun z ↦ (χ z - χs z) * ((2 : ℝ) ^ n * complexHessianOp n g z))
      _ ≤ ∫ z in K₁, ε₁ * ((2 : ℝ) ^ n * complexHessianOp n g z) ∂volume := by
          refine setIntegral_mono_on hint_K₁.abs hint_rhs hK₁.measurableSet fun z hz ↦ ?_
          have hnn : 0 ≤ (2 : ℝ) ^ n * complexHessianOp n g z := mul_nonneg (by positivity)
            (complexHessianOp_self_nonneg_of_isPlurisubharmonicOn hU hg_c2 hg_psh z (hK₁U hz))
          rw [abs_mul, abs_of_nonneg hnn, abs_sub_comm]
          exact mul_le_mul_of_nonneg_right (hχs_dist z).le hnn
      _ = ε₁ * ∫ z in K₁, (2 : ℝ) ^ n * complexHessianOp n g z ∂volume := integral_const_mul _ _
      _ ≤ ε₁ * M_mass := mul_le_mul_of_nonneg_left hg_mass hε₁_pos.le
      _ = ε / 4 := by dsimp only [ε₁]; field_simp [hM_mass_pos.ne']
  have htr_φ := htrunc (φ k) (hφ_reg k).1 (hφ_reg k).2 ((hM₁ k hk₁).trans (le_max_left _ _))
  have htr_ψ := htrunc (ψ k) (hψ_reg k).1 (hψ_reg k).2 ((hM₂ k hk₂).trans (le_max_right _ _))
  obtain ⟨Vφ, φt, hVφ, hLbigVφ, _hVφU, hφt_c3, hφt_psh, hφt_c0, hφt_hess⟩ :=
    exists_c3_psh_near_c2 hU hLbig hLbigU (hφ_reg k).1 (hφ_reg k).2 hδ₂_pos
  obtain ⟨Vψ, ψt, hVψ, hLbigVψ, _hVψU, hψt_c3, hψt_psh, hψt_c0, hψt_hess⟩ :=
    exists_c3_psh_near_c2 hU hLbig hLbigU (hψ_reg k).1 (hψ_reg k).2 hδ₂_pos
  have hWVφ : W ⊆ Vφ := hWLbig.trans hLbigVφ
  have hWVψ : W ⊆ Vψ := hWLbig.trans hLbigVψ
  have hhess_approx : ∀ (g gt : EuclideanSpace ℂ (Fin n) → ℝ) (Vg : Set (EuclideanSpace ℂ (Fin n))),
      IsOpen Vg → Lbig ⊆ Vg → ContDiffOn ℝ 2 g U → ContDiffOn ℝ 3 gt Vg →
      (∀ z ∈ Lbig, |complexHessianOp n gt z - complexHessianOp n g z| < δ₂) →
      |(∫ z in U, χs z * ((2 : ℝ) ^ n * complexHessianOp n g z) ∂volume) -
          (∫ z in K₁, χs z * ((2 : ℝ) ^ n * complexHessianOp n gt z) ∂volume)| ≤ Mχ * δ₂ := by
    intro g gt Vg hVg hLbigVg hg_c2 hgt_c3 hg_hess
    have hint1_K₁ : IntegrableOn
        (fun z ↦ χs z * ((2 : ℝ) ^ n * complexHessianOp n g z)) K₁ volume :=
      (hχs_cd.continuous.continuousOn.mul (continuousOn_const.mul
        ((continuousOn_complexHessianOp_self hU hg_c2).mono hK₁U))).integrableOn_compact hK₁
    have hint2_K₁ : IntegrableOn
        (fun z ↦ χs z * ((2 : ℝ) ^ n * complexHessianOp n gt z)) K₁ volume :=
      (hχs_cd.continuous.continuousOn.mul (continuousOn_const.mul
        ((continuousOn_complexHessianOp_self hVg (hgt_c3.of_le (by norm_num))).mono
          (hK₁Lbig.trans hLbigVg)))).integrableOn_compact hK₁
    have hU_eq_K₁ : ∫ z in U, χs z * ((2 : ℝ) ^ n * complexHessianOp n g z) ∂volume =
        ∫ z in K₁, χs z * ((2 : ℝ) ^ n * complexHessianOp n g z) ∂volume :=
      setIntegral_eq_of_subset_of_ae_sdiff_eq_zero hU.measurableSet.nullMeasurableSet hK₁U
        (Eventually.of_forall fun z ⟨_, hz⟩ ↦ by
          rw [image_eq_zero_of_notMem_tsupport (fun h ↦ hz (hχs_supp h)), zero_mul])
    rw [hU_eq_K₁, ← integral_sub hint1_K₁ hint2_K₁]
    have hint_rhs : IntegrableOn (fun _ : EuclideanSpace ℂ (Fin n) ↦
        max 0 Mχ₀ * (2 : ℝ) ^ n * δ₂) K₁ volume :=
      continuousOn_const.integrableOn_compact hK₁
    calc |∫ z in K₁, (χs z * ((2 : ℝ) ^ n * complexHessianOp n g z) -
            χs z * ((2 : ℝ) ^ n * complexHessianOp n gt z)) ∂volume|
        ≤ ∫ z in K₁, |χs z * ((2 : ℝ) ^ n * complexHessianOp n g z) -
            χs z * ((2 : ℝ) ^ n * complexHessianOp n gt z)| ∂volume := by
          simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm
            (fun z ↦ χs z * ((2 : ℝ) ^ n * complexHessianOp n g z) -
              χs z * ((2 : ℝ) ^ n * complexHessianOp n gt z))
      _ ≤ ∫ _z in K₁, max 0 Mχ₀ * (2 : ℝ) ^ n * δ₂ ∂volume := by
          refine setIntegral_mono_on (hint1_K₁.sub hint2_K₁).abs hint_rhs hK₁.measurableSet
            fun z hz ↦ ?_
          rw [← mul_sub, ← mul_sub, abs_mul, abs_mul,
            abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 ^ n)]
          have hχ_bd : |χs z| ≤ max 0 Mχ₀ := (hMχ₀ ⟨z, rfl⟩).trans (le_max_right 0 Mχ₀)
          have hhd : |complexHessianOp n g z - complexHessianOp n gt z| ≤ δ₂ := by
            rw [abs_sub_comm]; exact (hg_hess z (hK₁Lbig hz)).le
          calc |χs z| * ((2 : ℝ) ^ n * |complexHessianOp n g z - complexHessianOp n gt z|)
              ≤ max 0 Mχ₀ * ((2 : ℝ) ^ n * δ₂) :=
                mul_le_mul hχ_bd (mul_le_mul_of_nonneg_left hhd (by positivity))
                  (mul_nonneg (by positivity) (abs_nonneg _)) (le_max_left 0 Mχ₀)
            _ = max 0 Mχ₀ * (2 : ℝ) ^ n * δ₂ := by ring
      _ = Mχ * δ₂ := by
          rw [setIntegral_const, smul_eq_mul, mul_comm (volume.real K₁)]; dsimp [Mχ]; ring
  have hh_φ := hhess_approx (φ k) φt Vφ hVφ hLbigVφ (hφ_reg k).1 hφt_c3 hφt_hess
  have hh_ψ := hhess_approx (ψ k) ψt Vψ hVψ hLbigVψ (hψ_reg k).1 hψt_c3 hψt_hess
  have hsmooth_diff : |(∫ z in K₁, χs z * ((2 : ℝ) ^ n * complexHessianOp n φt z) ∂volume) -
      (∫ z in K₁, χs z * ((2 : ℝ) ^ n * complexHessianOp n ψt z) ∂volume)| ≤
      A * (2 * δ₂ + 2 * η₃) := by
    rcases Nat.eq_zero_or_pos n with rfl | _hn
    · simp [A, complexHessianOp_zero_deg]
    · have hφt_W3 : ContDiffOn ℝ 3 φt W := hφt_c3.mono hWVφ
      have hψt_W3 : ContDiffOn ℝ 3 ψt W := hψt_c3.mono hWVψ
      have hφt_W2 : ContDiffOn ℝ 2 φt W := hφt_W3.of_le (by norm_num)
      have hψt_W2 : ContDiffOn ℝ 2 ψt W := hψt_W3.of_le (by norm_num)
      have hφt_Wpsh : IsPlurisubharmonicOn (fun z ↦ (φt z : EReal)) W := hφt_psh.mono hWVφ
      have hψt_Wpsh : IsPlurisubharmonicOn (fun z ↦ (ψt z : EReal)) W := hψt_psh.mono hWVψ
      have hint_φt : IntegrableOn (fun z ↦ χs z * ((2 : ℝ) ^ n * complexHessianOp n φt z))
          K₁ volume :=
        (hχs_cd.continuous.continuousOn.mul (continuousOn_const.mul
          ((continuousOn_complexHessianOp_self hW hφt_W2).mono hK₁W))).integrableOn_compact hK₁
      have hint_ψt : IntegrableOn (fun z ↦ χs z * ((2 : ℝ) ^ n * complexHessianOp n ψt z))
          K₁ volume :=
        (hχs_cd.continuous.continuousOn.mul (continuousOn_const.mul
          ((continuousOn_complexHessianOp_self hW hψt_W2).mono hK₁W))).integrableOn_compact hK₁
      have hfac_pos : (0 : ℝ) < (Nat.factorial n : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
      have hsub_C : IntegrableOn (fun z ↦ (χs z : ℂ) *
          (polarizedDet (fun _ ↦ leviMatrix φt z) -
            polarizedDet (fun _ ↦ leviMatrix ψt z))) W volume :=
        integrableOn_of_continuousOn_support_subset hW hK₁ hK₁W
          ((Complex.continuous_ofReal.comp hχs_cd.continuous).continuousOn.mul
            ((continuousOn_polarizedDet_leviMatrix hW (fun _ ↦ hφt_W2)).sub
              (continuousOn_polarizedDet_leviMatrix hW (fun _ ↦ hψt_W2))))
          fun z hz ↦ by rw [image_eq_zero_of_notMem_tsupport (fun h ↦ hz (hχs_supp h)),
            Complex.ofReal_zero, zero_mul]
      have heq_pol : (∫ z in K₁, χs z * ((2 : ℝ) ^ n * complexHessianOp n φt z) ∂volume) -
          (∫ z in K₁, χs z * ((2 : ℝ) ^ n * complexHessianOp n ψt z) ∂volume) =
          ((2 : ℝ) ^ n / (Nat.factorial n : ℝ)) * (∫ z in W, (χs z : ℂ) *
            (polarizedDet (fun _ ↦ leviMatrix φt z) -
              polarizedDet (fun _ ↦ leviMatrix ψt z)) ∂volume).re := by
        rw [← integral_sub hint_φt hint_ψt]
        have hre := integral_re hsub_C
        simp only [RCLike.re_to_complex] at hre
        rw [← hre]
        have hW_eq_K₁ : ∫ z in W, ((χs z : ℂ) * (polarizedDet (fun _ ↦ leviMatrix φt z) -
              polarizedDet (fun _ ↦ leviMatrix ψt z))).re ∂volume =
            ∫ z in K₁, ((χs z : ℂ) * (polarizedDet (fun _ ↦ leviMatrix φt z) -
              polarizedDet (fun _ ↦ leviMatrix ψt z))).re ∂volume :=
          setIntegral_eq_of_subset_of_ae_sdiff_eq_zero
            (f := fun z ↦ ((χs z : ℂ) * (polarizedDet (fun _ ↦ leviMatrix φt z) -
              polarizedDet (fun _ ↦ leviMatrix ψt z))).re)
            hW.measurableSet.nullMeasurableSet hK₁W
            (Eventually.of_forall fun z ⟨_, hz⟩ ↦ by
              simp [image_eq_zero_of_notMem_tsupport (fun h ↦ hz (hχs_supp h))])
        rw [hW_eq_K₁, ← integral_const_mul]
        refine setIntegral_congr_fun hK₁.measurableSet fun z _ ↦ ?_
        rw [Complex.re_ofReal_mul, Complex.sub_re, polarizedDet_self, polarizedDet_self,
          Fintype.card_fin, ← Complex.ofReal_natCast, Complex.re_ofReal_mul, Complex.re_ofReal_mul,
          complexHessianOp_def, complexHessianOp_def, hermitianElemSymm_self,
          hermitianElemSymm_self]
        field_simp [hfac_pos.ne']
      have hterm_bd : ∀ r₀ : Fin n,
          |(∫ z in W, (χs z : ℂ) * polarizedDet (fun r : Fin n ↦
            if r.val < r₀.val then leviMatrix φt z
            else if r = r₀ then leviMatrix φt z - leviMatrix ψt z
            else leviMatrix ψt z) ∂volume).re| ≤
          C_χ * C_cln * (Mu + 2) ^ (n - 1) * (2 * δ₂ + 2 * η₃) := by
        intro r₀
        let u_r : Fin n → EuclideanSpace ℂ (Fin n) → ℝ := fun r ↦
          if r.val < r₀.val then φt else if r = r₀ then (fun w ↦ φt w - ψt w) else ψt
        have hu_levi : ∀ z ∈ W, (fun r ↦ leviMatrix (u_r r) z) = fun r : Fin n ↦
            if r.val < r₀.val then leviMatrix φt z
            else if r = r₀ then leviMatrix φt z - leviMatrix ψt z
            else leviMatrix ψt z := fun z hz ↦ by
          ext r i j; dsimp only [u_r]
          by_cases hlt : r.val < r₀.val
          · simp [hlt]
          · by_cases heq : r = r₀
            · subst heq
              have h1 : ContDiffAt ℝ 2 φt z := hφt_W2.contDiffAt (hW.mem_nhds hz)
              have h2 : ContDiffAt ℝ 2 (-ψt) z := (hψt_W2.contDiffAt (hW.mem_nhds hz)).neg
              have hsub : (fun w ↦ φt w - ψt w) = φt + (-ψt) := by
                ext w; simp only [Pi.add_apply, Pi.neg_apply]; ring
              have hneg : leviMatrix (-ψt) z = -leviMatrix ψt z := by
                ext a b; simp [leviMatrix_apply, TauCeti.leviForm_neg]
              simp only [lt_self_iff_false, ↓reduceIte]
              rw [hsub, leviMatrix_add h1 h2, hneg, ← sub_eq_add_neg]
            · simp [hlt, heq]
        have hu₀_c2 : ContDiffOn ℝ 2 (u_r r₀) W := by
          have : u_r r₀ = fun w ↦ φt w - ψt w := by simp [u_r]
          rw [this]; exact hφt_W2.sub hψt_W2
        have hu_rest : ∀ r ∈ Finset.univ.erase r₀, ContDiffOn ℝ 3 (u_r r) W := fun r hr ↦ by
          have hne : r ≠ r₀ := Finset.ne_of_mem_erase hr
          dsimp only [u_r]
          by_cases hlt : r.val < r₀.val
          · simp only [hlt, ↓reduceIte]; exact hφt_W3
          · simp only [hlt, ↓reduceIte, hne]; exact hψt_W3
        have hswap := integral_polarizedDet_leviMatrix_eq_swap hW r₀ hu₀_c2 hu_rest
          (hχs_cd.of_le (by norm_num)) hχs_cpt (hχs_supp.trans hK₁W)
        have heq_W : ∫ z in W, (χs z : ℂ) * polarizedDet (fun r : Fin n ↦
              if r.val < r₀.val then leviMatrix φt z
              else if r = r₀ then leviMatrix φt z - leviMatrix ψt z
              else leviMatrix ψt z) ∂volume =
            ∫ z in W, (χs z : ℂ) * polarizedDet (fun r ↦ leviMatrix (u_r r) z) ∂volume :=
          setIntegral_congr_fun hW.measurableSet fun z hz ↦ by rw [hu_levi z hz]
        have hint_swapC : IntegrableOn (fun z ↦ (u_r r₀ z : ℂ) *
            polarizedDet (Function.update (fun r ↦ leviMatrix (u_r r) z) r₀ (leviMatrix χs z)))
            W volume := by
          refine integrableOn_of_continuousOn_support_subset hW hK₁ hK₁W ?_ fun z hz ↦ by
            rw [leviMatrix_eq_zero_of_notMem_tsupport (fun h ↦ hz (hχs_supp h)),
              polarizedDet_update_zero, mul_zero]
          refine (Complex.continuous_ofReal.comp_continuousOn hu₀_c2.continuousOn).mul ?_
          have heq : (fun z ↦ polarizedDet
              (Function.update (fun r ↦ leviMatrix (u_r r) z) r₀ (leviMatrix χs z))) =
              fun z ↦ polarizedDet (fun r ↦ leviMatrix (Function.update u_r r₀ χs r) z) := by
            ext z; congr 1; ext r i j; by_cases hrr : r = r₀ <;> simp [hrr]
          rw [heq]
          exact continuousOn_polarizedDet_leviMatrix hW fun r ↦ by
            by_cases hrr : r = r₀
            · subst hrr; simpa using (hχs_cd.of_le (by norm_num)).contDiffOn
            · simpa [hrr] using (hu_rest r (Finset.mem_erase.mpr ⟨hrr, Finset.mem_univ _⟩)).of_le
                (by norm_num)
        have hre_W : (∫ z in W, (u_r r₀ z : ℂ) *
            polarizedDet (Function.update (fun r ↦ leviMatrix (u_r r) z) r₀ (leviMatrix χs z))
            ∂volume).re =
            ∫ z in K₁, u_r r₀ z * (polarizedDet (Function.update
              (fun r ↦ leviMatrix (u_r r) z) r₀ (leviMatrix χs z))).re ∂volume := by
          have hre := integral_re hint_swapC
          simp only [RCLike.re_to_complex] at hre
          rw [← hre]
          refine (setIntegral_eq_of_subset_of_ae_sdiff_eq_zero
            (f := fun z ↦ ((u_r r₀ z : ℂ) * polarizedDet (Function.update
              (fun r ↦ leviMatrix (u_r r) z) r₀ (leviMatrix χs z))).re)
            hW.measurableSet.nullMeasurableSet hK₁W
            (Eventually.of_forall fun z ⟨_, hzK₁⟩ ↦ by
              rw [leviMatrix_eq_zero_of_notMem_tsupport (fun h ↦ hzK₁ (hχs_supp h)),
                polarizedDet_update_zero, mul_zero, Complex.zero_re])).trans
            (setIntegral_congr_fun hK₁.measurableSet fun z _ ↦ by
              simp only [Complex.re_ofReal_mul])
        rw [heq_W, hswap, hre_W]
        let w_r : Fin n → EuclideanSpace ℂ (Fin n) → ℝ :=
          Function.update u_r r₀ (fun z ↦ ‖z‖ ^ 2)
        have hw_in : ∀ r ∈ Finset.univ.erase r₀, ContDiffOn ℝ 3 (w_r r) W ∧
            IsPlurisubharmonicOn (fun z ↦ (w_r r z : EReal)) W := fun r hr ↦ by
          have hne : r ≠ r₀ := Finset.ne_of_mem_erase hr
          dsimp only [w_r]
          rw [Function.update_of_ne hne]; dsimp only [u_r]
          by_cases hlt : r.val < r₀.val
          · simp only [hlt, ↓reduceIte]; exact ⟨hφt_W3, hφt_Wpsh⟩
          · simp only [hlt, ↓reduceIte, hne]; exact ⟨hψt_W3, hψt_Wpsh⟩
        have hw_out : ∀ r, r ∉ Finset.univ.erase r₀ → ∀ z, w_r r z = ‖z‖ ^ 2 := fun r hr z ↦ by
          have hrr : r = r₀ := by
            by_contra hne; exact hr (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩)
          subst hrr; simp [w_r]
        have hcln_w := hcln (Finset.univ.erase r₀) w_r hw_in hw_out
        have hsupp_w_bd : ∀ r ∈ Finset.univ.erase r₀,
            sSup ((fun z ↦ |w_r r z|) '' L) ≤ Mu + 2 := fun r hr ↦ by
          by_cases hLe : L = ∅
          · simp [hLe]; linarith [le_max_left 0 Mu₀]
          · refine csSup_le ((Set.nonempty_iff_ne_empty.mpr hLe).image _) ?_
            rintro _ ⟨z, hzL, rfl⟩
            have hne : r ≠ r₀ := Finset.ne_of_mem_erase hr
            have hz_ub : |u z| ≤ Mu := (hMu₀ z hzL).trans (le_max_right 0 Mu₀)
            dsimp only
            rw [show w_r r z = u_r r z by simp [w_r, hne]]
            dsimp only [u_r]
            by_cases hlt : r.val < r₀.val
            · simp only [hlt, ↓reduceIte]
              have h1 : |φt z - φ k z| < 1 := (hφt_c0 z (hWLbig (hLW hzL))).trans_le
                (min_le_left _ _)
              have h2 : |φ k z - u z| < 1 := by
                simpa [Real.dist_eq, abs_sub_comm] using hN₃ k hk₃ z hzL
              have htri1 : |φt z| ≤ |φt z - u z| + |u z| := by
                simpa using abs_add_le (φt z - u z) (u z)
              have htri2 : |φt z - u z| ≤ |φt z - φ k z| + |φ k z - u z| := abs_sub_le _ _ _
              linarith
            · simp only [hlt, ↓reduceIte, hne]
              have h1 : |ψt z - ψ k z| < 1 := (hψt_c0 z (hWLbig (hLW hzL))).trans_le
                (min_le_left _ _)
              have h2 : |ψ k z - u z| < 1 := by
                simpa [Real.dist_eq, abs_sub_comm] using hN₄ k hk₄ z hzL
              have htri1 : |ψt z| ≤ |ψt z - u z| + |u z| := by
                simpa using abs_add_le (ψt z - u z) (u z)
              have htri2 : |ψt z - u z| ≤ |ψt z - ψ k z| + |ψ k z - u z| := abs_sub_le _ _ _
              linarith
        have hprod_w : ∏ r ∈ Finset.univ.erase r₀, sSup ((fun z ↦ |w_r r z|) '' L) ≤
            (Mu + 2) ^ (n - 1) := by
          have hcard : (Finset.univ.erase r₀ : Finset (Fin n)).card = n - 1 := by
            rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]
          have hMu2 : 0 ≤ Mu + 2 := by linarith [le_max_left 0 Mu₀]
          simpa only [hcard] using
            prod_le_pow_of_bounds (Finset.univ.erase r₀) hMu2 fun r hr ↦
              ⟨sSup_abs_image_nonneg hL (((hw_in r hr).1.continuousOn).mono hLW), hsupp_w_bd r hr⟩
        have hint_K₁_lhs : IntegrableOn (fun z ↦ u_r r₀ z * (polarizedDet (Function.update
            (fun r ↦ leviMatrix (u_r r) z) r₀ (leviMatrix χs z))).re) K₁ volume :=
          (Complex.reCLM.integrable_comp (hint_swapC.mono_set hK₁W)).congr
            (Eventually.of_forall fun z ↦ by
              dsimp [Complex.reCLM]; rw [Complex.re_ofReal_mul])
        have hint_K₁_rhs : IntegrableOn (fun z ↦ ((2 * δ₂ + 2 * η₃) * C_χ) *
            (polarizedDet (fun r ↦ leviMatrix (w_r r) z)).re) K₁ volume :=
          ((Complex.continuous_re.comp_continuousOn (continuousOn_polarizedDet_leviMatrix hW
            fun r ↦ by
              by_cases hr : r ∈ Finset.univ.erase r₀
              · exact (hw_in r hr).1.of_le (by norm_num)
              · rw [show w_r r = fun z ↦ ‖z‖ ^ 2 from funext (hw_out r hr)]
                exact (contDiff_norm_sq ℂ).contDiffOn)).mono hK₁W).integrableOn_compact hK₁
            |>.const_mul _
        have hpt_bd : ∀ z ∈ K₁, |u_r r₀ z * (polarizedDet (Function.update
            (fun r ↦ leviMatrix (u_r r) z) r₀ (leviMatrix χs z))).re| ≤
            ((2 * δ₂ + 2 * η₃) * C_χ) * (polarizedDet (fun r ↦ leviMatrix (w_r r) z)).re := by
          intro z hz
          have hzW : z ∈ W := hK₁W hz
          have hzLbig : z ∈ Lbig := hWLbig hzW
          have hu₀_val : u_r r₀ z = φt z - ψt z := by simp [u_r]
          have hdiff_bd : |u_r r₀ z| ≤ 2 * δ₂ + 2 * η₃ := by
            rw [hu₀_val]
            have h1 := (hφt_c0 z hzLbig).le
            have h2 := (hψt_c0 z hzLbig).le
            have h3 : |φ k z - u z| < η₃ := by
              simpa [Real.dist_eq, abs_sub_comm] using hN₅ k hk₅ z hz
            have h4 : |ψ k z - u z| < η₃ := by
              simpa [Real.dist_eq, abs_sub_comm] using hN₆ k hk₆ z hz
            have h5 := abs_sub_le (φt z) (φ k z) (u z)
            have h6 := abs_sub_le (φt z) (u z) (ψ k z)
            rw [abs_sub_comm (u z) (ψ k z)] at h6
            have h7 := abs_sub_le (φt z) (ψ k z) (ψt z)
            rw [abs_sub_comm (ψ k z) (ψt z)] at h7
            linarith
          have hw_psd : ∀ r ∈ Finset.univ.erase r₀, (leviMatrix (u_r r) z).PosSemidef :=
            fun r hr ↦ by
              have hne : r ≠ r₀ := Finset.ne_of_mem_erase hr
              dsimp only [u_r]
              by_cases hlt : r.val < r₀.val
              · simp only [hlt, ↓reduceIte]
                exact posSemidef_leviMatrix_of_isPlurisubharmonicOn hW hφt_W2 hφt_Wpsh hzW
              · simp only [hlt, ↓reduceIte, hne]
                exact posSemidef_leviMatrix_of_isPlurisubharmonicOn hW hψt_W2 hψt_Wpsh hzW
          have hdet_le := abs_polarizedDet_re_update_le r₀ hw_psd hC_χ_nn
            (hχ_psd z).1 (hχ_psd z).2
          have hupd : Function.update (fun r ↦ leviMatrix (u_r r) z) r₀ 1 =
              fun r ↦ leviMatrix (w_r r) z := by
            ext r i j; by_cases hrr : r = r₀
            · subst hrr
              rw [Function.update_self, show w_r r = fun w ↦ ‖w‖ ^ 2 from funext fun _ ↦
                by simp [w_r], leviMatrix_norm_sq]
            · simp [w_r, hrr]
          rw [hupd] at hdet_le
          rw [abs_mul]
          calc |u_r r₀ z| * |(polarizedDet (Function.update (fun r ↦ leviMatrix (u_r r) z) r₀
                  (leviMatrix χs z))).re|
              ≤ (2 * δ₂ + 2 * η₃) * (C_χ * (polarizedDet (fun r ↦ leviMatrix (w_r r) z)).re) :=
                mul_le_mul hdiff_bd hdet_le (abs_nonneg _) (by positivity)
            _ = ((2 * δ₂ + 2 * η₃) * C_χ) * (polarizedDet (fun r ↦ leviMatrix (w_r r) z)).re := by
                ring
        calc |(∫ z in K₁, u_r r₀ z * (polarizedDet (Function.update
                (fun r ↦ leviMatrix (u_r r) z) r₀ (leviMatrix χs z))).re ∂volume)|
            ≤ ∫ z in K₁, |u_r r₀ z * (polarizedDet (Function.update
                (fun r ↦ leviMatrix (u_r r) z) r₀ (leviMatrix χs z))).re| ∂volume := by
              simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm
                (fun z ↦ u_r r₀ z * (polarizedDet (Function.update
                  (fun r ↦ leviMatrix (u_r r) z) r₀ (leviMatrix χs z))).re)
          _ ≤ ∫ z in K₁, ((2 * δ₂ + 2 * η₃) * C_χ) *
                (polarizedDet (fun r ↦ leviMatrix (w_r r) z)).re ∂volume :=
              setIntegral_mono_on hint_K₁_lhs.abs hint_K₁_rhs hK₁.measurableSet hpt_bd
          _ = ((2 * δ₂ + 2 * η₃) * C_χ) *
                ∫ z in K₁, (polarizedDet (fun r ↦ leviMatrix (w_r r) z)).re ∂volume :=
              integral_const_mul _ _
          _ ≤ ((2 * δ₂ + 2 * η₃) * C_χ) * (C_cln * (Mu + 2) ^ (n - 1)) :=
              mul_le_mul_of_nonneg_left (hcln_w.trans (mul_le_mul_of_nonneg_left hprod_w hC_cln_nn))
                (by positivity)
          _ = C_χ * C_cln * (Mu + 2) ^ (n - 1) * (2 * δ₂ + 2 * η₃) := by ring
      have hint_sum : ∀ r₀ : Fin n, IntegrableOn (fun z ↦ (χs z : ℂ) * polarizedDet (fun r : Fin n ↦
          if r.val < r₀.val then leviMatrix φt z
          else if r = r₀ then leviMatrix φt z - leviMatrix ψt z
          else leviMatrix ψt z)) W volume := fun r₀ ↦ by
        refine integrableOn_of_continuousOn_support_subset hW hK₁ hK₁W ?_ fun z hz ↦ by
          rw [image_eq_zero_of_notMem_tsupport (fun h ↦ hz (hχs_supp h)),
            Complex.ofReal_zero, zero_mul]
        refine (Complex.continuous_ofReal.comp hχs_cd.continuous).continuousOn.mul ?_
        let u_r : Fin n → EuclideanSpace ℂ (Fin n) → ℝ := fun r ↦
          if r.val < r₀.val then φt else if r = r₀ then (fun w ↦ φt w - ψt w) else ψt
        have hu_c2 : ∀ r, ContDiffOn ℝ 2 (u_r r) W := fun r ↦ by
          dsimp only [u_r]
          by_cases hlt : r.val < r₀.val
          · simp only [hlt, ↓reduceIte]; exact hφt_W2
          · by_cases heq : r = r₀
            · subst heq; simp only [lt_self_iff_false, ↓reduceIte]; exact hφt_W2.sub hψt_W2
            · simp only [hlt, ↓reduceIte, heq]; exact hψt_W2
        refine (continuousOn_polarizedDet_leviMatrix hW hu_c2).congr fun z hz ↦ ?_
        congr 1; ext r i j; dsimp only [u_r]
        by_cases hlt : r.val < r₀.val
        · simp [hlt]
        · by_cases heq : r = r₀
          · subst heq
            have h1 : ContDiffAt ℝ 2 φt z := hφt_W2.contDiffAt (hW.mem_nhds hz)
            have h2 : ContDiffAt ℝ 2 (-ψt) z := (hψt_W2.contDiffAt (hW.mem_nhds hz)).neg
            have hsub : (fun w ↦ φt w - ψt w) = φt + (-ψt) := by
              ext w; simp only [Pi.add_apply, Pi.neg_apply]; ring
            have hneg : leviMatrix (-ψt) z = -leviMatrix ψt z := by
              ext a b; simp [leviMatrix_apply, TauCeti.leviForm_neg]
            simp only [lt_self_iff_false, ↓reduceIte]
            rw [hsub, leviMatrix_add h1 h2, hneg, ← sub_eq_add_neg]
          · simp [hlt, heq]
      rw [heq_pol, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ n / _)]
      have htele : (∫ z in W, (χs z : ℂ) * (polarizedDet (fun _ ↦ leviMatrix φt z) -
            polarizedDet (fun _ ↦ leviMatrix ψt z)) ∂volume) =
          ∑ r₀ : Fin n, ∫ z in W, (χs z : ℂ) * polarizedDet (fun r : Fin n ↦
            if r.val < r₀.val then leviMatrix φt z
            else if r = r₀ then leviMatrix φt z - leviMatrix ψt z
            else leviMatrix ψt z) ∂volume := by
        simp_rw [polarizedDet_self_sub_self, Finset.mul_sum]
        exact integral_finsetSum _ fun r₀ _ ↦ hint_sum r₀
      rw [htele, Complex.re_sum]
      calc ((2 : ℝ) ^ n / (Nat.factorial n : ℝ)) *
            |∑ r₀ : Fin n, (∫ z in W, (χs z : ℂ) * polarizedDet (fun r : Fin n ↦
              if r.val < r₀.val then leviMatrix φt z
              else if r = r₀ then leviMatrix φt z - leviMatrix ψt z
              else leviMatrix ψt z) ∂volume).re|
          ≤ ((2 : ℝ) ^ n / (Nat.factorial n : ℝ)) *
              ∑ r₀ : Fin n, |(∫ z in W, (χs z : ℂ) * polarizedDet (fun r : Fin n ↦
                if r.val < r₀.val then leviMatrix φt z
                else if r = r₀ then leviMatrix φt z - leviMatrix ψt z
                else leviMatrix ψt z) ∂volume).re| :=
            mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
        _ ≤ ((2 : ℝ) ^ n / (Nat.factorial n : ℝ)) *
              ∑ _r₀ : Fin n, C_χ * C_cln * (Mu + 2) ^ (n - 1) * (2 * δ₂ + 2 * η₃) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun r₀ _ ↦ hterm_bd r₀) (by positivity)
        _ = A * (2 * δ₂ + 2 * η₃) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            dsimp [A]; ring
  have hMχ_err : 2 * (Mχ * δ₂) ≤ ε / 8 := by
    have h1 : δ₂ ≤ ε / (16 * (Mχ + A + 1)) := min_le_right _ _
    have h2 : Mχ ≤ Mχ + A + 1 := by linarith [hA_nn]
    calc 2 * (Mχ * δ₂) ≤ 2 * (Mχ * (ε / (16 * (Mχ + A + 1)))) := by gcongr
      _ ≤ 2 * ((Mχ + A + 1) * (ε / (16 * (Mχ + A + 1)))) := by gcongr
      _ = ε / 8 := by field_simp [(by linarith : 0 < Mχ + A + 1).ne']; norm_num
  have hA_err : A * (2 * δ₂ + 2 * η₃) ≤ ε / 4 := by
    have h1 : δ₂ ≤ ε / (16 * (Mχ + A + 1)) := min_le_right _ _
    have h2 : A ≤ Mχ + A + 1 := by linarith [hMχ_nn]
    have h3 : A ≤ A + 1 := by linarith
    calc A * (2 * δ₂ + 2 * η₃)
        ≤ A * (2 * (ε / (16 * (Mχ + A + 1))) + 2 * (ε / (16 * (A + 1)))) := by gcongr
      _ ≤ (Mχ + A + 1) * (2 * (ε / (16 * (Mχ + A + 1)))) +
            (A + 1) * (2 * (ε / (16 * (A + 1)))) := by
          rw [mul_add]; gcongr
      _ = ε / 8 + ε / 8 := by
          have ha : 0 < Mχ + A + 1 := by linarith
          have hb : 0 < A + 1 := by linarith
          field_simp [ha.ne', hb.ne']; norm_num
      _ = ε / 4 := by ring
  rw [Real.dist_eq, sub_zero]
  have htri : |(∫ z in U, χ z * ((2 : ℝ) ^ n * complexHessianOp n (φ k) z) ∂volume) -
      (∫ z in U, χ z * ((2 : ℝ) ^ n * complexHessianOp n (ψ k) z) ∂volume)| ≤
      |(∫ z in U, χ z * ((2 : ℝ) ^ n * complexHessianOp n (φ k) z) ∂volume) -
        (∫ z in U, χs z * ((2 : ℝ) ^ n * complexHessianOp n (φ k) z) ∂volume)| +
      |(∫ z in U, χs z * ((2 : ℝ) ^ n * complexHessianOp n (φ k) z) ∂volume) -
        (∫ z in K₁, χs z * ((2 : ℝ) ^ n * complexHessianOp n φt z) ∂volume)| +
      |(∫ z in K₁, χs z * ((2 : ℝ) ^ n * complexHessianOp n φt z) ∂volume) -
        (∫ z in K₁, χs z * ((2 : ℝ) ^ n * complexHessianOp n ψt z) ∂volume)| +
      |(∫ z in K₁, χs z * ((2 : ℝ) ^ n * complexHessianOp n ψt z) ∂volume) -
        (∫ z in U, χs z * ((2 : ℝ) ^ n * complexHessianOp n (ψ k) z) ∂volume)| +
      |(∫ z in U, χs z * ((2 : ℝ) ^ n * complexHessianOp n (ψ k) z) ∂volume) -
        (∫ z in U, χ z * ((2 : ℝ) ^ n * complexHessianOp n (ψ k) z) ∂volume)| := by
    have h1 := abs_sub_le
      (∫ z in U, χ z * ((2 : ℝ) ^ n * complexHessianOp n (φ k) z) ∂volume)
      (∫ z in U, χs z * ((2 : ℝ) ^ n * complexHessianOp n (φ k) z) ∂volume)
      (∫ z in U, χ z * ((2 : ℝ) ^ n * complexHessianOp n (ψ k) z) ∂volume)
    have h2 := abs_sub_le
      (∫ z in U, χs z * ((2 : ℝ) ^ n * complexHessianOp n (φ k) z) ∂volume)
      (∫ z in K₁, χs z * ((2 : ℝ) ^ n * complexHessianOp n φt z) ∂volume)
      (∫ z in U, χ z * ((2 : ℝ) ^ n * complexHessianOp n (ψ k) z) ∂volume)
    have h3 := abs_sub_le
      (∫ z in K₁, χs z * ((2 : ℝ) ^ n * complexHessianOp n φt z) ∂volume)
      (∫ z in K₁, χs z * ((2 : ℝ) ^ n * complexHessianOp n ψt z) ∂volume)
      (∫ z in U, χ z * ((2 : ℝ) ^ n * complexHessianOp n (ψ k) z) ∂volume)
    have h4 := abs_sub_le
      (∫ z in K₁, χs z * ((2 : ℝ) ^ n * complexHessianOp n ψt z) ∂volume)
      (∫ z in U, χs z * ((2 : ℝ) ^ n * complexHessianOp n (ψ k) z) ∂volume)
      (∫ z in U, χ z * ((2 : ℝ) ^ n * complexHessianOp n (ψ k) z) ∂volume)
    linarith
  have hh_ψ' : |(∫ z in K₁, χs z * ((2 : ℝ) ^ n * complexHessianOp n ψt z) ∂volume) -
      (∫ z in U, χs z * ((2 : ℝ) ^ n * complexHessianOp n (ψ k) z) ∂volume)| ≤ Mχ * δ₂ := by
    rw [abs_sub_comm]; exact hh_ψ
  have htr_ψ' : |(∫ z in U, χs z * ((2 : ℝ) ^ n * complexHessianOp n (ψ k) z) ∂volume) -
      (∫ z in U, χ z * ((2 : ℝ) ^ n * complexHessianOp n (ψ k) z) ∂volume)| ≤ ε / 4 := by
    rw [abs_sub_comm]; exact htr_ψ
  linarith

/-- **Weak Cauchyness of classical Monge–Ampère approximations**: for any open `U ⊆ ℂⁿ`,
compact `K ⊆ U`, sequence `ψ_k ∈ C²(U) ∩ PSH(U)` converging locally uniformly on `U` to `u`,
and `χ ∈ C_c(ℂⁿ, ℝ)` with `tsupport χ ⊆ K`, the sequence
`k ↦ ∫_U χ · 2^n H_n[ψ_k]` is Cauchy in `ℝ`. -/
theorem cauchySeq_integral_complexHessianOp_of_tendstoLocallyUniformlyOn
    {U K : Set (EuclideanSpace ℂ (Fin n))} (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U)
    {u : EuclideanSpace ℂ (Fin n) → ℝ} {ψ : ℕ → EuclideanSpace ℂ (Fin n) → ℝ}
    (hψ_reg : ∀ k, ContDiffOn ℝ 2 (ψ k) U ∧ IsPlurisubharmonicOn (fun z ↦ (ψ k z : EReal)) U)
    (hψ_lim : TendstoLocallyUniformlyOn ψ u atTop U)
    (χ : C_c(EuclideanSpace ℂ (Fin n), ℝ)) (hχK : tsupport χ ⊆ K) :
    CauchySeq (fun k ↦
      ∫ z in U, χ z * ((2 : ℝ) ^ n * complexHessianOp n (ψ k) z) ∂volume) := by
  let J : ℕ → ℝ := fun k ↦ ∫ z in U, χ z * ((2 : ℝ) ^ n * complexHessianOp n (ψ k) z) ∂volume
  by_contra hnc
  rw [Metric.cauchySeq_iff] at hnc
  push Not at hnc
  obtain ⟨ε, hε, hbad⟩ := hnc
  choose p hp q hq hdist using fun N ↦ hbad N
  have hreindex : ∀ r : ℕ → ℕ, Tendsto r atTop atTop →
      TendstoLocallyUniformlyOn (fun k ↦ ψ (r k)) u atTop U := fun r hr ↦ by
    rw [Metric.tendstoLocallyUniformlyOn_iff] at hψ_lim ⊢
    intro δ hδ x hx
    obtain ⟨t, ht, hev⟩ := hψ_lim δ hδ x hx
    exact ⟨t, ht, hr.eventually hev⟩
  have hp_lim := hreindex p (tendsto_atTop_atTop.mpr fun N ↦ ⟨N, fun k hk ↦ hk.trans (hp k)⟩)
  have hq_lim := hreindex q (tendsto_atTop_atTop.mpr fun N ↦ ⟨N, fun k hk ↦ hk.trans (hq k)⟩)
  have hsub := tendsto_sub_integral_complexHessianOp_of_tendstoLocallyUniformlyOn hU hK hKU
    (fun k ↦ hψ_reg (p k)) (fun k ↦ hψ_reg (q k)) hp_lim hq_lim χ hχK
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hsub ε hε
  have h1 : |J (p N) - J (q N)| < ε := by
    have hN0 := hN N le_rfl
    dsimp only [J]
    rwa [Real.dist_eq, sub_zero] at hN0
  have h2 : ε ≤ |J (p N) - J (q N)| := by
    have hdistN := hdist N
    dsimp only [J]
    rwa [Real.dist_eq] at hdistN
  linarith

end WeakCauchyAndStability

section RieszExistenceAndContinuity

variable {n : ℕ}

private def extendZeroCc {Ω : Set (EuclideanSpace ℂ (Fin n))} (hΩ : IsOpen Ω)
    (f : C_c(Ω, ℝ)) : C_c(EuclideanSpace ℂ (Fin n), ℝ) where
  toFun := fun z ↦
    have := Classical.propDecidable (z ∈ Ω)
    if hz : z ∈ Ω then f ⟨z, hz⟩ else 0
  continuous_toFun := by
    classical
    let K : Set (EuclideanSpace ℂ (Fin n)) := Subtype.val '' tsupport f
    have hK_comp : IsCompact K := f.hasCompactSupport.image continuous_subtype_val
    have hK_sub : K ⊆ Ω := Subtype.coe_image_subset Ω (tsupport f)
    refine continuous_iff_continuousAt.mpr fun z ↦ ?_
    by_cases hz : z ∈ Ω
    · rw [ContinuousAt, _root_.tendsto_nhds]
      intro s hs hzs
      have hfz : f ⟨z, hz⟩ ∈ s := by simpa [hz] using hzs
      have hV_open : IsOpen (Subtype.val '' (f ⁻¹' s)) :=
        hΩ.isOpenEmbedding_subtypeVal.isOpenMap _ (hs.preimage f.continuous)
      refine mem_of_superset (hV_open.mem_nhds ⟨⟨z, hz⟩, hfz, rfl⟩) ?_
      rintro _ ⟨⟨w, hw⟩, hws, rfl⟩
      simpa [hw] using hws
    · have hzKc : z ∈ Kᶜ := fun hzK ↦ hz (hK_sub hzK)
      have hKc_open : IsOpen Kᶜ := hK_comp.isClosed.isOpen_compl
      have hev : (fun w ↦
          have := Classical.propDecidable (w ∈ Ω)
          if hw : w ∈ Ω then f ⟨w, hw⟩ else 0) =ᶠ[𝓝 z] 0 := by
        filter_upwards [hKc_open.mem_nhds hzKc] with w hw
        by_cases hwΩ : w ∈ Ω
        · have hwts : ⟨w, hwΩ⟩ ∉ tsupport f := fun h ↦ hw ⟨⟨w, hwΩ⟩, h, rfl⟩
          simp [hwΩ, image_eq_zero_of_notMem_tsupport hwts]
        · simp [hwΩ]
      exact (continuousAt_const (y := (0 : ℝ))).congr hev.symm
  hasCompactSupport' := by
    let K : Set (EuclideanSpace ℂ (Fin n)) := Subtype.val '' tsupport f
    have hK_comp : IsCompact K := f.hasCompactSupport.image continuous_subtype_val
    refine HasCompactSupport.of_support_subset_isCompact hK_comp fun z hz ↦ ?_
    rw [Function.mem_support] at hz
    dsimp only at hz
    split_ifs at hz with hzΩ
    · exact ⟨⟨z, hzΩ⟩, subset_tsupport f (by rw [Function.mem_support]; exact hz), rfl⟩
    · exact False.elim (hz rfl)

private lemma extendZeroCc_apply {Ω : Set (EuclideanSpace ℂ (Fin n))} (hΩ : IsOpen Ω)
    (f : C_c(Ω, ℝ)) (z : EuclideanSpace ℂ (Fin n)) :
    extendZeroCc hΩ f z =
      (have := Classical.propDecidable (z ∈ Ω); if hz : z ∈ Ω then f ⟨z, hz⟩ else 0) := rfl

private lemma tsupport_extendZeroCc_subset {Ω : Set (EuclideanSpace ℂ (Fin n))} (hΩ : IsOpen Ω)
    (f : C_c(Ω, ℝ)) :
    tsupport (extendZeroCc hΩ f) ⊆ Subtype.val '' tsupport f := by
  let K : Set (EuclideanSpace ℂ (Fin n)) := Subtype.val '' tsupport f
  have hK_comp : IsCompact K := f.hasCompactSupport.image continuous_subtype_val
  refine closure_minimal (fun z hz ↦ ?_) hK_comp.isClosed
  rw [Function.mem_support, extendZeroCc_apply] at hz
  dsimp only at hz
  split_ifs at hz with hzΩ
  · exact ⟨⟨z, hzΩ⟩, subset_tsupport f (by rw [Function.mem_support]; exact hz), rfl⟩
  · exact False.elim (hz rfl)

private def restrictCc {Ω U : Set (EuclideanSpace ℂ (Fin n))} (hUΩ : U ⊆ Ω)
    (χ : C_c(EuclideanSpace ℂ (Fin n), ℝ)) (hχU : tsupport χ ⊆ U) : C_c(Ω, ℝ) where
  toFun := fun x ↦ χ x.1
  continuous_toFun := χ.continuous.comp continuous_subtype_val
  hasCompactSupport' := by
    have himg : Subtype.val '' (Subtype.val ⁻¹' tsupport χ : Set Ω) = tsupport χ :=
      Set.image_preimage_eq_of_subset (by rw [Subtype.range_coe]; exact hχU.trans hUΩ)
    have hK : IsCompact (Subtype.val ⁻¹' tsupport χ : Set Ω) :=
      Topology.IsInducing.subtypeVal.isCompact_iff.mpr (by rw [himg]; exact χ.hasCompactSupport)
    exact HasCompactSupport.of_support_subset_isCompact hK fun x hx ↦
      subset_tsupport χ (by simpa [Function.mem_support] using hx)

private lemma extendZeroCc_restrictCc {Ω U : Set (EuclideanSpace ℂ (Fin n))} (hΩ : IsOpen Ω)
    (hUΩ : U ⊆ Ω) (χ : C_c(EuclideanSpace ℂ (Fin n), ℝ)) (hχU : tsupport χ ⊆ U) :
    extendZeroCc hΩ (restrictCc hUΩ χ hχU) = χ := by
  ext z
  rw [extendZeroCc_apply]
  dsimp only
  split_ifs with hz
  · rfl
  · exact (image_eq_zero_of_notMem_tsupport fun h ↦ hz (hUΩ (hχU h))).symm

private def approxLim {Ω : Set (EuclideanSpace ℂ (Fin n))} (hΩ : IsOpen Ω)
    {u : EuclideanSpace ℂ (Fin n) → ℝ} (hu_cont : ContinuousOn u Ω)
    (hu_psh : IsPlurisubharmonicOn (fun z ↦ (u z : EReal)) Ω) (f : C_c(Ω, ℝ)) : ℝ :=
  let K : Set (EuclideanSpace ℂ (Fin n)) := Subtype.val '' tsupport f
  have hK : IsCompact K := f.hasCompactSupport.image continuous_subtype_val
  have hKΩ : K ⊆ Ω := Subtype.coe_image_subset Ω (tsupport f)
  let V₀ := (exists_c3_psh_tendstoUniformlyOn hΩ hu_cont hu_psh hK hKΩ).choose
  let φ₀ := (exists_c3_psh_tendstoUniformlyOn hΩ hu_cont hu_psh hK hKΩ).choose_spec.choose
  limUnder atTop (fun k ↦
    ∫ z in V₀, extendZeroCc hΩ f z * ((2 : ℝ) ^ n * complexHessianOp n (φ₀ k) z) ∂volume)

private lemma tendsto_approxLim {Ω : Set (EuclideanSpace ℂ (Fin n))} (hΩ : IsOpen Ω)
    {u : EuclideanSpace ℂ (Fin n) → ℝ} (hu_cont : ContinuousOn u Ω)
    (hu_psh : IsPlurisubharmonicOn (fun z ↦ (u z : EReal)) Ω) (f : C_c(Ω, ℝ))
    {V : Set (EuclideanSpace ℂ (Fin n))} (hV : IsOpen V)
    (hKV : Subtype.val '' tsupport f ⊆ V) (_hVΩ : V ⊆ Ω)
    {φ : ℕ → EuclideanSpace ℂ (Fin n) → ℝ}
    (hφ_reg : ∀ k, ContDiffOn ℝ 2 (φ k) V ∧ IsPlurisubharmonicOn (fun z ↦ (φ k z : EReal)) V)
    (hφ_lim : TendstoLocallyUniformlyOn φ u atTop V) :
    Tendsto (fun k ↦
      ∫ z in V, extendZeroCc hΩ f z * ((2 : ℝ) ^ n * complexHessianOp n (φ k) z) ∂volume)
      atTop (𝓝 (approxLim hΩ hu_cont hu_psh f)) := by
  let K : Set (EuclideanSpace ℂ (Fin n)) := Subtype.val '' tsupport f
  have hK : IsCompact K := f.hasCompactSupport.image continuous_subtype_val
  have hKΩ : K ⊆ Ω := Subtype.coe_image_subset Ω (tsupport f)
  let ex := exists_c3_psh_tendstoUniformlyOn hΩ hu_cont hu_psh hK hKΩ
  let V₀ := ex.choose
  let φ₀ := ex.choose_spec.choose
  obtain ⟨hV₀, hKV₀, _hV₀Ω, hφ₀_reg, hφ₀_lim⟩ := ex.choose_spec.choose_spec
  have hcauchy : CauchySeq (fun k ↦ ∫ z in V₀, extendZeroCc hΩ f z *
      ((2 : ℝ) ^ n * complexHessianOp n (φ₀ k) z) ∂volume) :=
    cauchySeq_integral_complexHessianOp_of_tendstoLocallyUniformlyOn hV₀ hK hKV₀
      (fun k ↦ ⟨(hφ₀_reg k).1.of_le (by norm_num), (hφ₀_reg k).2⟩) hφ₀_lim
      (extendZeroCc hΩ f) (tsupport_extendZeroCc_subset hΩ f)
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hlim₀ : Tendsto (fun k ↦ ∫ z in V₀, extendZeroCc hΩ f z *
      ((2 : ℝ) ^ n * complexHessianOp n (φ₀ k) z) ∂volume) atTop
      (𝓝 (approxLim hΩ hu_cont hu_psh f)) := by
    rw [show approxLim hΩ hu_cont hu_psh f = L from hL.limUnder_eq]
    exact hL
  have hsub := tendsto_sub_integral_complexHessianOp_of_tendstoLocallyUniformlyOn
    (hV₀.inter hV) hK (subset_inter hKV₀ hKV)
    (fun k ↦ ⟨((hφ₀_reg k).1.of_le (by norm_num)).mono inter_subset_left,
      (hφ₀_reg k).2.mono inter_subset_left⟩)
    (fun k ↦ ⟨(hφ_reg k).1.mono inter_subset_right, (hφ_reg k).2.mono inter_subset_right⟩)
    (hφ₀_lim.mono inter_subset_left) (hφ_lim.mono inter_subset_right)
    (extendZeroCc hΩ f) (tsupport_extendZeroCc_subset hΩ f)
  have heq₀ : ∀ k, ∫ z in V₀, extendZeroCc hΩ f z *
        ((2 : ℝ) ^ n * complexHessianOp n (φ₀ k) z) ∂volume =
      ∫ z in V₀ ∩ V, extendZeroCc hΩ f z *
        ((2 : ℝ) ^ n * complexHessianOp n (φ₀ k) z) ∂volume := fun k ↦
    setIntegral_eq_of_subset_of_ae_sdiff_eq_zero
      (f := fun z ↦ extendZeroCc hΩ f z * ((2 : ℝ) ^ n * complexHessianOp n (φ₀ k) z))
      hV₀.measurableSet.nullMeasurableSet inter_subset_left
      (Eventually.of_forall fun z ⟨_, hzn⟩ ↦ by
        rw [image_eq_zero_of_notMem_tsupport fun h ↦
          hzn ⟨hKV₀ (tsupport_extendZeroCc_subset hΩ f h),
            hKV (tsupport_extendZeroCc_subset hΩ f h)⟩, zero_mul])
  have heq₁ : ∀ k, ∫ z in V, extendZeroCc hΩ f z *
        ((2 : ℝ) ^ n * complexHessianOp n (φ k) z) ∂volume =
      ∫ z in V₀ ∩ V, extendZeroCc hΩ f z *
        ((2 : ℝ) ^ n * complexHessianOp n (φ k) z) ∂volume := fun k ↦
    setIntegral_eq_of_subset_of_ae_sdiff_eq_zero
      (f := fun z ↦ extendZeroCc hΩ f z * ((2 : ℝ) ^ n * complexHessianOp n (φ k) z))
      hV.measurableSet.nullMeasurableSet inter_subset_right
      (Eventually.of_forall fun z ⟨_, hzn⟩ ↦ by
        rw [image_eq_zero_of_notMem_tsupport fun h ↦
          hzn ⟨hKV₀ (tsupport_extendZeroCc_subset hΩ f h),
            hKV (tsupport_extendZeroCc_subset hΩ f h)⟩, zero_mul])
  have hsub' : Tendsto (fun k ↦
      (∫ z in V₀, extendZeroCc hΩ f z * ((2 : ℝ) ^ n * complexHessianOp n (φ₀ k) z) ∂volume) -
      (∫ z in V, extendZeroCc hΩ f z * ((2 : ℝ) ^ n * complexHessianOp n (φ k) z) ∂volume))
      atTop (𝓝 0) :=
    hsub.congr fun k ↦ by rw [← heq₀ k, ← heq₁ k]
  have hres := hlim₀.sub hsub'
  simp only [sub_sub_cancel, sub_zero] at hres
  exact hres

private def bedfordTaylorRieszFunctional {Ω : Set (EuclideanSpace ℂ (Fin n))} (hΩ : IsOpen Ω)
    {u : EuclideanSpace ℂ (Fin n) → ℝ} (hu_cont : ContinuousOn u Ω)
    (hu_psh : IsPlurisubharmonicOn (fun z ↦ (u z : EReal)) Ω) : C_c(Ω, ℝ) →ₚ[ℝ] ℝ :=
  PositiveLinearMap.mk₀
    { toFun := approxLim hΩ hu_cont hu_psh
      map_add' := fun f g ↦ by
        let K : Set (EuclideanSpace ℂ (Fin n)) :=
          (Subtype.val '' tsupport f) ∪ (Subtype.val '' tsupport g)
        have hK : IsCompact K := (f.hasCompactSupport.image continuous_subtype_val).union
          (g.hasCompactSupport.image continuous_subtype_val)
        have hKΩ : K ⊆ Ω := union_subset (Subtype.coe_image_subset Ω _)
          (Subtype.coe_image_subset Ω _)
        obtain ⟨V, φ, hV, hKV, hVΩ, hφ_reg, hφ_lim⟩ :=
          exists_c3_psh_tendstoUniformlyOn hΩ hu_cont hu_psh hK hKΩ
        have hφ2 : ∀ k, ContDiffOn ℝ 2 (φ k) V ∧ IsPlurisubharmonicOn (fun z ↦ (φ k z : EReal)) V :=
          fun k ↦ ⟨(hφ_reg k).1.of_le (by norm_num), (hφ_reg k).2⟩
        have hf_lim := tendsto_approxLim hΩ hu_cont hu_psh f hV
          (subset_union_left.trans hKV) hVΩ hφ2 hφ_lim
        have hg_lim := tendsto_approxLim hΩ hu_cont hu_psh g hV
          (subset_union_right.trans hKV) hVΩ hφ2 hφ_lim
        have hts_fg : Subtype.val '' tsupport (f + g) ⊆ K := by
          rintro z ⟨x, hx, rfl⟩
          have hsub : tsupport (f + g) ⊆ tsupport f ∪ tsupport g := by
            refine closure_minimal (fun y hy ↦ ?_)
              ((isClosed_tsupport f).union (isClosed_tsupport g))
            rw [Function.mem_support, CompactlySupportedContinuousMap.add_apply] at hy
            by_cases h1 : f y = 0
            · right; exact subset_tsupport g (by rw [Function.mem_support]; simpa [h1] using hy)
            · left; exact subset_tsupport f (by rw [Function.mem_support]; exact h1)
          rcases hsub hx with h1 | h2
          · exact Or.inl ⟨x, h1, rfl⟩
          · exact Or.inr ⟨x, h2, rfl⟩
        have hfg_lim := tendsto_approxLim hΩ hu_cont hu_psh (f + g) hV
          (hts_fg.trans hKV) hVΩ hφ2 hφ_lim
        have heq : ∀ k, ∫ z in V, extendZeroCc hΩ (f + g) z *
              ((2 : ℝ) ^ n * complexHessianOp n (φ k) z) ∂volume =
            (∫ z in V, extendZeroCc hΩ f z * ((2 : ℝ) ^ n * complexHessianOp n (φ k) z) ∂volume) +
            (∫ z in V, extendZeroCc hΩ g z * ((2 : ℝ) ^ n * complexHessianOp n (φ k) z) ∂volume) :=
          fun k ↦ by
            have hint_fun : ∀ (h : C_c(Ω, ℝ)), Subtype.val '' tsupport h ⊆ V →
                IntegrableOn (fun z ↦ extendZeroCc hΩ h z *
                  ((2 : ℝ) ^ n * complexHessianOp n (φ k) z)) V volume := fun h hhV ↦
              integrableOn_of_continuousOn_support_subset hV
                (h.hasCompactSupport.image continuous_subtype_val) hhV
                ((extendZeroCc hΩ h).continuous.continuousOn.mul (continuousOn_const.mul
                  (continuousOn_complexHessianOp_self hV (hφ2 k).1)))
                fun z hz ↦ by
                  rw [image_eq_zero_of_notMem_tsupport fun hmem ↦
                    hz (tsupport_extendZeroCc_subset hΩ h hmem), zero_mul]
            have hpt : ∀ z ∈ V, extendZeroCc hΩ (f + g) z *
                  ((2 : ℝ) ^ n * complexHessianOp n (φ k) z) =
                extendZeroCc hΩ f z * ((2 : ℝ) ^ n * complexHessianOp n (φ k) z) +
                  extendZeroCc hΩ g z * ((2 : ℝ) ^ n * complexHessianOp n (φ k) z) := fun z hz ↦ by
              rw [extendZeroCc_apply, extendZeroCc_apply, extendZeroCc_apply]
              dsimp only
              simp only [hVΩ hz, ↓reduceDIte, CompactlySupportedContinuousMap.add_apply, add_mul]
            rw [setIntegral_congr_fun hV.measurableSet hpt,
              integral_add (hint_fun f (subset_union_left.trans hKV))
                (hint_fun g (subset_union_right.trans hKV))]
        simp_rw [heq] at hfg_lim
        exact tendsto_nhds_unique hfg_lim (hf_lim.add hg_lim)
      map_smul' := fun c f ↦ by
        let K : Set (EuclideanSpace ℂ (Fin n)) := Subtype.val '' tsupport f
        have hK : IsCompact K := f.hasCompactSupport.image continuous_subtype_val
        have hKΩ : K ⊆ Ω := Subtype.coe_image_subset Ω (tsupport f)
        obtain ⟨V, φ, hV, hKV, hVΩ, hφ_reg, hφ_lim⟩ :=
          exists_c3_psh_tendstoUniformlyOn hΩ hu_cont hu_psh hK hKΩ
        have hφ2 : ∀ k, ContDiffOn ℝ 2 (φ k) V ∧ IsPlurisubharmonicOn (fun z ↦ (φ k z : EReal)) V :=
          fun k ↦ ⟨(hφ_reg k).1.of_le (by norm_num), (hφ_reg k).2⟩
        have hf_lim := tendsto_approxLim hΩ hu_cont hu_psh f hV hKV hVΩ hφ2 hφ_lim
        have hts_cf : Subtype.val '' tsupport (c • f) ⊆ K := by
          rintro z ⟨x, hx, rfl⟩
          have hsub : tsupport (c • f) ⊆ tsupport f := closure_minimal (fun y hy ↦ by
            rw [Function.mem_support, CompactlySupportedContinuousMap.smul_apply, smul_eq_mul] at hy
            exact subset_tsupport f (by rw [Function.mem_support]; exact right_ne_zero_of_mul hy))
            (isClosed_tsupport f)
          exact ⟨x, hsub hx, rfl⟩
        have hcf_lim := tendsto_approxLim hΩ hu_cont hu_psh (c • f) hV
          (hts_cf.trans hKV) hVΩ hφ2 hφ_lim
        have heq : ∀ k, ∫ z in V, extendZeroCc hΩ (c • f) z *
              ((2 : ℝ) ^ n * complexHessianOp n (φ k) z) ∂volume =
            c * ∫ z in V, extendZeroCc hΩ f z *
              ((2 : ℝ) ^ n * complexHessianOp n (φ k) z) ∂volume := fun k ↦ by
          have hpt : ∀ z ∈ V, extendZeroCc hΩ (c • f) z *
                ((2 : ℝ) ^ n * complexHessianOp n (φ k) z) =
              c * (extendZeroCc hΩ f z * ((2 : ℝ) ^ n * complexHessianOp n (φ k) z)) :=
            fun z hz ↦ by
              rw [extendZeroCc_apply, extendZeroCc_apply]
              dsimp only
              simp only [hVΩ hz, ↓reduceDIte, CompactlySupportedContinuousMap.smul_apply,
                smul_eq_mul, mul_assoc]
          rw [setIntegral_congr_fun hV.measurableSet hpt, integral_const_mul]
        simp_rw [heq] at hcf_lim
        exact tendsto_nhds_unique hcf_lim (hf_lim.const_mul c) }
    fun f hf ↦ by
      let K : Set (EuclideanSpace ℂ (Fin n)) := Subtype.val '' tsupport f
      have hK : IsCompact K := f.hasCompactSupport.image continuous_subtype_val
      have hKΩ : K ⊆ Ω := Subtype.coe_image_subset Ω (tsupport f)
      obtain ⟨V, φ, hV, hKV, hVΩ, hφ_reg, hφ_lim⟩ :=
        exists_c3_psh_tendstoUniformlyOn hΩ hu_cont hu_psh hK hKΩ
      have hφ2 : ∀ k, ContDiffOn ℝ 2 (φ k) V ∧ IsPlurisubharmonicOn (fun z ↦ (φ k z : EReal)) V :=
        fun k ↦ ⟨(hφ_reg k).1.of_le (by norm_num), (hφ_reg k).2⟩
      have hf_lim := tendsto_approxLim hΩ hu_cont hu_psh f hV hKV hVΩ hφ2 hφ_lim
      refine ge_of_tendsto hf_lim (Eventually.of_forall fun k ↦ ?_)
      refine setIntegral_nonneg hV.measurableSet fun z hz ↦ mul_nonneg ?_ ?_
      · by_cases hzΩ : z ∈ Ω
        · rw [extendZeroCc_apply]; dsimp only; simp only [hzΩ, ↓reduceDIte]
          exact hf ⟨z, hzΩ⟩
        · rw [extendZeroCc_apply]; dsimp only; simp only [hzΩ, ↓reduceDIte]; exact le_rfl
      · exact mul_nonneg (by positivity)
          (complexHessianOp_self_nonneg_of_isPlurisubharmonicOn hV (hφ2 k).1 (hφ2 k).2 z hz)

/-- **Constructive Bedford–Taylor Monge–Ampère Riesz measure**: for open `Ω ⊆ ℂⁿ` and continuous
plurisubharmonic `u : ℂⁿ → ℝ` on `Ω`, the pushforward along `Subtype.val : Ω → ℂⁿ` of the
Riesz–Markov–Kakutani Borel measure representing the positive linear functional
`f ↦ lim_k ∫ f · 2^n H_n[φ_k] dV` on `C_c(Ω, ℝ)`. -/
def bedfordTaylorRieszMeasure {Ω : Set (EuclideanSpace ℂ (Fin n))} (hΩ : IsOpen Ω)
    {u : EuclideanSpace ℂ (Fin n) → ℝ} (hu_cont : ContinuousOn u Ω)
    (hu_psh : IsPlurisubharmonicOn (fun z ↦ (u z : EReal)) Ω) :
    Measure (EuclideanSpace ℂ (Fin n)) :=
  let _ : LocallyCompactSpace Ω := hΩ.isOpenEmbedding_subtypeVal.locallyCompactSpace
  (RealRMK.rieszMeasure (bedfordTaylorRieszFunctional hΩ hu_cont hu_psh)).map Subtype.val

/-- **Constructive Bedford–Taylor existence theorem (under standard Lean axioms)**: for every open
set `Ω ⊆ ℂⁿ` and every continuous plurisubharmonic function `u` on `Ω`,
`Complex.bedfordTaylorRieszMeasure hΩ hu_cont hu_psh` satisfies
`Complex.IsBedfordTaylorMeasureOn Ω u`. -/
theorem isBedfordTaylorMeasureOn_bedfordTaylorRieszMeasure
    {Ω : Set (EuclideanSpace ℂ (Fin n))} (hΩ : IsOpen Ω)
    {u : EuclideanSpace ℂ (Fin n) → ℝ} (hu_cont : ContinuousOn u Ω)
    (hu_psh : IsPlurisubharmonicOn (fun z ↦ (u z : EReal)) Ω) :
    IsBedfordTaylorMeasureOn Ω u (bedfordTaylorRieszMeasure hΩ hu_cont hu_psh) := by
  let _ : LocallyCompactSpace Ω := hΩ.isOpenEmbedding_subtypeVal.locallyCompactSpace
  let Λ := bedfordTaylorRieszFunctional hΩ hu_cont hu_psh
  let μ_sub : Measure Ω := RealRMK.rieszMeasure Λ
  have hμ_eq : bedfordTaylorRieszMeasure hΩ hu_cont hu_psh = μ_sub.map Subtype.val := rfl
  rw [hμ_eq]
  refine ⟨?_, ?_, ?_⟩
  · ext s hs
    rw [Measure.restrict_apply hs,
      Measure.map_apply continuous_subtype_val.measurable (hs.inter hΩ.measurableSet),
      Measure.map_apply continuous_subtype_val.measurable hs]
    congr 1; ext x; simp
  · intro K hK hKΩ
    rw [Measure.map_apply continuous_subtype_val.measurable hK.measurableSet]
    have himg : Subtype.val '' (Subtype.val ⁻¹' K : Set Ω) = K :=
      Set.image_preimage_eq_of_subset (by rw [Subtype.range_coe]; exact hKΩ)
    have hK_sub : IsCompact (Subtype.val ⁻¹' K : Set Ω) :=
      Topology.IsInducing.subtypeVal.isCompact_iff.mpr (by rw [himg]; exact hK)
    exact hK_sub.measure_lt_top
  · intro U hU hUΩ φ hφ_reg hφ_lim χ hχU
    let f : C_c(Ω, ℝ) := restrictCc hUΩ χ hχU
    have hK_sub : Subtype.val '' tsupport f ⊆ U := by
      rintro z ⟨x, hx, rfl⟩
      have hts : tsupport f ⊆ Subtype.val ⁻¹' tsupport χ :=
        closure_minimal (fun y hy ↦ subset_tsupport χ (by simpa [f, restrictCc] using hy))
          ((isClosed_tsupport χ).preimage continuous_subtype_val)
      exact hχU (hts hx)
    have hlim := tendsto_approxLim hΩ hu_cont hu_psh f hU hK_sub hUΩ hφ_reg hφ_lim
    rw [extendZeroCc_restrictCc hΩ hUΩ χ hχU] at hlim
    have hint_eq : ∫ z in U, χ z ∂(μ_sub.map Subtype.val) = approxLim hΩ hu_cont hu_psh f := by
      have h1 : ∫ z in U, χ z ∂(μ_sub.map Subtype.val) = ∫ z, χ z ∂(μ_sub.map Subtype.val) :=
        setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz ↦
          image_eq_zero_of_notMem_tsupport fun h ↦ hz (hχU h)
      have h2 : ∫ z, χ z ∂(μ_sub.map Subtype.val) = ∫ x : Ω, f x ∂μ_sub :=
        integral_map continuous_subtype_val.aemeasurable χ.continuous.aestronglyMeasurable
      rw [h1, h2, RealRMK.integral_rieszMeasure Λ f]
      rfl
    simpa [hint_eq] using hlim

/-- Under standard Lean axioms, `Complex.bedfordTaylorRieszMeasure` equals the canonical
`Complex.bedfordTaylorMeasure`. -/
theorem bedfordTaylorRieszMeasure_eq_bedfordTaylorMeasure
    {Ω : Set (EuclideanSpace ℂ (Fin n))} (hΩ : IsOpen Ω)
    {u : EuclideanSpace ℂ (Fin n) → ℝ} (hu_cont : ContinuousOn u Ω)
    (hu_psh : IsPlurisubharmonicOn (fun z ↦ (u z : EReal)) Ω) :
    bedfordTaylorRieszMeasure hΩ hu_cont hu_psh = bedfordTaylorMeasure Ω u :=
  (bedfordTaylorMeasure_eq_of_isBedfordTaylorMeasureOn hΩ hu_cont hu_psh
    (isBedfordTaylorMeasureOn_bedfordTaylorRieszMeasure hΩ hu_cont hu_psh)).symm

/-- **Weak continuity of the Bedford–Taylor Monge–Ampère operator**: if `u_k` are continuous
plurisubharmonic functions on an open set `Ω ⊆ ℂⁿ` converging locally uniformly on `Ω` to a
continuous plurisubharmonic function `u₀`, then `(dd^c u_k)^n` converges weakly to `(dd^c u₀)^n`
against every `χ : C_c(ℂⁿ, ℝ)` with `tsupport χ ⊆ Ω`. -/
theorem isBedfordTaylorMeasureOn_tendstoLocallyUniformlyOn
    {Ω : Set (EuclideanSpace ℂ (Fin n))} (hΩ : IsOpen Ω)
    {u : ℕ → EuclideanSpace ℂ (Fin n) → ℝ} {u₀ : EuclideanSpace ℂ (Fin n) → ℝ}
    (hu_cont : ∀ k, ContinuousOn (u k) Ω)
    (hu_psh : ∀ k, IsPlurisubharmonicOn (fun z ↦ (u k z : EReal)) Ω)
    (hu₀_cont : ContinuousOn u₀ Ω)
    (hu₀_psh : IsPlurisubharmonicOn (fun z ↦ (u₀ z : EReal)) Ω)
    (hlim : TendstoLocallyUniformlyOn u u₀ atTop Ω)
    (χ : C_c(EuclideanSpace ℂ (Fin n), ℝ)) (hχΩ : tsupport χ ⊆ Ω) :
    Tendsto (fun k ↦ ∫ z in Ω, χ z ∂(bedfordTaylorMeasure Ω (u k))) atTop
      (𝓝 (∫ z in Ω, χ z ∂(bedfordTaylorMeasure Ω u₀))) := by
  let K : Set (EuclideanSpace ℂ (Fin n)) := tsupport χ
  have hK : IsCompact K := χ.hasCompactSupport
  obtain ⟨δ₀, hδ₀_pos, hδ₀_sub⟩ := hK.exists_thickening_subset_open hΩ hχΩ
  let δ : ℝ := δ₀ / 2
  have hδ_pos : 0 < δ := half_pos hδ₀_pos
  let Kbig : Set (EuclideanSpace ℂ (Fin n)) := cthickening δ K
  let V₀ : Set (EuclideanSpace ℂ (Fin n)) := thickening δ K
  have hKbig : IsCompact Kbig := hK.cthickening
  have hV₀ : IsOpen V₀ := isOpen_thickening
  have hKV₀ : K ⊆ V₀ := self_subset_thickening hδ_pos K
  have hV₀Kbig : V₀ ⊆ Kbig := thickening_subset_cthickening δ K
  have hKbigΩ : Kbig ⊆ Ω :=
    (cthickening_subset_thickening' hδ₀_pos (half_lt_self hδ₀_pos) K).trans hδ₀_sub
  have hV₀Ω : V₀ ⊆ Ω := hV₀Kbig.trans hKbigΩ
  have hbt_k : ∀ k, IsBedfordTaylorMeasureOn Ω (u k) (bedfordTaylorMeasure Ω (u k)) := fun k ↦
    isBedfordTaylorMeasureOn_bedfordTaylorMeasure_of_exists
      ⟨_, isBedfordTaylorMeasureOn_bedfordTaylorRieszMeasure hΩ (hu_cont k) (hu_psh k)⟩
  have hbt₀ : IsBedfordTaylorMeasureOn Ω u₀ (bedfordTaylorMeasure Ω u₀) :=
    isBedfordTaylorMeasureOn_bedfordTaylorMeasure_of_exists
      ⟨_, isBedfordTaylorMeasureOn_bedfordTaylorRieszMeasure hΩ hu₀_cont hu₀_psh⟩
  have hdiag : ∀ k : ℕ, ∃ ψ : EuclideanSpace ℂ (Fin n) → ℝ,
      ContDiffOn ℝ 2 ψ V₀ ∧ IsPlurisubharmonicOn (fun z ↦ (ψ z : EReal)) V₀ ∧
      (∀ z ∈ Kbig, |ψ z - u k z| < 1 / ((k : ℝ) + 1)) ∧
      |(∫ z in V₀, χ z * ((2 : ℝ) ^ n * complexHessianOp n ψ z) ∂volume) -
        (∫ z in Ω, χ z ∂(bedfordTaylorMeasure Ω (u k)))| < 1 / ((k : ℝ) + 1) := by
    intro k
    obtain ⟨V_k, φ_k, _hV_k, hKbigV_k, hV_kΩ, hφ_reg, hφ_lim⟩ :=
      exists_c3_psh_tendstoUniformlyOn hΩ (hu_cont k) (hu_psh k) hKbig hKbigΩ
    have hV₀V_k : V₀ ⊆ V_k := hV₀Kbig.trans hKbigV_k
    have hφ2 : ∀ j, ContDiffOn ℝ 2 (φ_k j) V₀ ∧
        IsPlurisubharmonicOn (fun z ↦ (φ_k j z : EReal)) V₀ := fun j ↦
      ⟨(hφ_reg j).1.of_le (by norm_num) |>.mono hV₀V_k, (hφ_reg j).2.mono hV₀V_k⟩
    have hφ_unif : TendstoUniformlyOn φ_k (u k) atTop Kbig :=
      (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hKbig).mp (hφ_lim.mono hKbigV_k)
    have ht_int := (hbt_k k).2.2 V₀ hV₀ hV₀Ω φ_k hφ2 (hφ_lim.mono hV₀V_k) χ hKV₀
    have hint_eq : ∫ z in V₀, χ z ∂(bedfordTaylorMeasure Ω (u k)) =
        ∫ z in Ω, χ z ∂(bedfordTaylorMeasure Ω (u k)) :=
      (setIntegral_eq_of_subset_of_ae_sdiff_eq_zero hΩ.measurableSet.nullMeasurableSet hV₀Ω
        (Eventually.of_forall fun z ⟨_, hzV₀⟩ ↦
          image_eq_zero_of_notMem_tsupport fun h ↦ hzV₀ (hKV₀ h))).symm
    rw [hint_eq] at ht_int
    have hk_pos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    have hev₁ := Metric.tendstoUniformlyOn_iff.mp hφ_unif (1 / ((k : ℝ) + 1)) hk_pos
    have hev₂ := eventually_atTop.mpr
      (Metric.tendsto_atTop.mp ht_int (1 / ((k : ℝ) + 1)) hk_pos)
    obtain ⟨j, hj⟩ := (hev₁.and hev₂).exists
    exact ⟨φ_k j, (hφ2 j).1, (hφ2 j).2,
      fun z hz ↦ by simpa [Real.dist_eq, abs_sub_comm] using hj.1 z hz,
      by simpa [Real.dist_eq] using hj.2⟩
  choose ψ hψ_c2 hψ_psh hψ_c0 hψ_int using hdiag
  have hψ_lim : TendstoLocallyUniformlyOn ψ u₀ atTop V₀ := by
    refine TendstoUniformlyOn.tendstoLocallyUniformlyOn ?_
    have hu_unif : TendstoUniformlyOn u u₀ atTop Kbig :=
      (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hKbig).mp (hlim.mono hKbigΩ)
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp
      (Metric.tendstoUniformlyOn_iff.mp hu_unif (ε / 2) (half_pos hε))
    have htend : Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)
    obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp (htend (Iio_mem_nhds (half_pos hε)))
    refine eventually_atTop.mpr ⟨max N₁ N₂, fun k hk z hzV₀ ↦ ?_⟩
    have hzKbig : z ∈ Kbig := hV₀Kbig hzV₀
    have h1 : |ψ k z - u k z| < ε / 2 := (hψ_c0 k z hzKbig).trans (hN₂ k (le_of_max_le_right hk))
    have h2 : |u k z - u₀ z| < ε / 2 := by
      simpa [Real.dist_eq, abs_sub_comm] using hN₁ k (le_of_max_le_left hk) z hzKbig
    rw [Real.dist_eq, abs_sub_comm]
    linarith [abs_sub_le (ψ k z) (u k z) (u₀ z)]
  have ht_lim := hbt₀.2.2 V₀ hV₀ hV₀Ω ψ (fun k ↦ ⟨hψ_c2 k, hψ_psh k⟩) hψ_lim χ hKV₀
  have hint_eq₀ : ∫ z in V₀, χ z ∂(bedfordTaylorMeasure Ω u₀) =
      ∫ z in Ω, χ z ∂(bedfordTaylorMeasure Ω u₀) :=
    (setIntegral_eq_of_subset_of_ae_sdiff_eq_zero hΩ.measurableSet.nullMeasurableSet hV₀Ω
      (Eventually.of_forall fun z ⟨_, hzV₀⟩ ↦
        image_eq_zero_of_notMem_tsupport fun h ↦ hzV₀ (hKV₀ h))).symm
  rw [hint_eq₀] at ht_lim
  have htend0 : Tendsto (fun k : ℕ ↦
      (∫ z in Ω, χ z ∂(bedfordTaylorMeasure Ω (u k))) -
      (∫ z in V₀, χ z * ((2 : ℝ) ^ n * complexHessianOp n (ψ k) z) ∂volume)) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have htend : Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)
    obtain ⟨N, hN⟩ := eventually_atTop.mp (htend (Iio_mem_nhds hε))
    refine ⟨N, fun k hk ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_sub_comm]
    exact (hψ_int k).trans (hN k hk)
  simpa using ht_lim.add htend0

/-- **Translation invariance in value**: adding a real constant `c` to a continuous
plurisubharmonic function `u` on an open set `Ω ⊆ ℂⁿ` preserves `Complex.bedfordTaylorMeasure`. -/
theorem bedfordTaylorMeasure_add_const {Ω : Set (EuclideanSpace ℂ (Fin n))} (hΩ : IsOpen Ω)
    {u : EuclideanSpace ℂ (Fin n) → ℝ} (hu_cont : ContinuousOn u Ω)
    (hu_psh : IsPlurisubharmonicOn (fun z ↦ (u z : EReal)) Ω) (c : ℝ) :
    bedfordTaylorMeasure Ω (fun z ↦ u z + c) = bedfordTaylorMeasure Ω u := by
  let μ := bedfordTaylorMeasure Ω u
  have hμ : IsBedfordTaylorMeasureOn Ω u μ :=
    isBedfordTaylorMeasureOn_bedfordTaylorMeasure_of_exists
      ⟨_, isBedfordTaylorMeasureOn_bedfordTaylorRieszMeasure hΩ hu_cont hu_psh⟩
  have huc_cont : ContinuousOn (fun z ↦ u z + c) Ω := hu_cont.add continuousOn_const
  have huc_psh : IsPlurisubharmonicOn (fun z ↦ ((u z + c : ℝ) : EReal)) Ω := by
    rw [show (fun z ↦ ((u z + c : ℝ) : EReal)) =
        (fun z ↦ (u z : EReal)) + (fun _ ↦ (c : EReal)) by
      ext z; simp [EReal.coe_add]]
    exact hu_psh.add (isPlurisubharmonicOn_coe_const c Ω)
  have hμc : IsBedfordTaylorMeasureOn Ω (fun z ↦ u z + c) μ := by
    refine ⟨hμ.1, hμ.2.1, fun U hU hUΩ φ hφ_reg hφ_lim χ hχU ↦ ?_⟩
    let ψ : ℕ → EuclideanSpace ℂ (Fin n) → ℝ := fun k z ↦ φ k z - c
    have hψ_reg : ∀ k, ContDiffOn ℝ 2 (ψ k) U ∧
        IsPlurisubharmonicOn (fun z ↦ (ψ k z : EReal)) U := fun k ↦ by
      refine ⟨(hφ_reg k).1.sub contDiffOn_const, ?_⟩
      rw [show (fun z ↦ (ψ k z : EReal)) =
          (fun z ↦ (φ k z : EReal)) + (fun _ ↦ ((-c : ℝ) : EReal)) by
        ext z; simp [ψ, sub_eq_add_neg, EReal.coe_add]]
      exact (hφ_reg k).2.add (isPlurisubharmonicOn_coe_const (-c) U)
    have hψ_lim : TendstoLocallyUniformlyOn ψ u atTop U := by
      have heq_u : u = fun z ↦ (u z + c) - c := by ext z; ring
      rw [heq_u]
      exact (uniformContinuous_id.sub uniformContinuous_const).comp_tendstoLocallyUniformlyOn
        hφ_lim
    have ht := hμ.2.2 U hU hUΩ ψ hψ_reg hψ_lim χ hχU
    have heq_op : ∀ k, ∫ z in U, χ z * ((2 : ℝ) ^ n * complexHessianOp n (φ k) z) ∂volume =
        ∫ z in U, χ z * ((2 : ℝ) ^ n * complexHessianOp n (ψ k) z) ∂volume := fun k ↦ by
      refine setIntegral_congr_fun hU.measurableSet fun z _ ↦ ?_
      have hφ_eq : φ k = fun w ↦ ψ k w + c := by ext w; simp [ψ]
      rw [hφ_eq, complexHessianOp_add_const]
    simpa only [heq_op] using ht
  exact bedfordTaylorMeasure_eq_of_isBedfordTaylorMeasureOn hΩ huc_cont huc_psh hμc

/-- **Homogeneity of degree `n`**: scaling a continuous plurisubharmonic function `u` on an open
set `Ω ⊆ ℂⁿ` by `c ≥ 0` scales `Complex.bedfordTaylorMeasure Ω u` by `ENNReal.ofReal (c ^ n)`. -/
theorem bedfordTaylorMeasure_smul {Ω : Set (EuclideanSpace ℂ (Fin n))} (hΩ : IsOpen Ω)
    {u : EuclideanSpace ℂ (Fin n) → ℝ} (hu_cont : ContinuousOn u Ω)
    (hu_psh : IsPlurisubharmonicOn (fun z ↦ (u z : EReal)) Ω) {c : ℝ} (hc : 0 ≤ c) :
    bedfordTaylorMeasure Ω (c • u) = ENNReal.ofReal (c ^ n) • bedfordTaylorMeasure Ω u := by
  rcases eq_or_lt_of_le hc with rfl | hc_pos
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [bedfordTaylorMeasure_zero_dim]
    · have h0_psh : IsPlurisubharmonicOn (fun z ↦ (((0 : ℝ) • u) z : EReal)) Ω := by
        simpa using isPlurisubharmonicOn_coe_const 0 Ω
      rw [bedfordTaylorMeasure_eq_withDensity_of_contDiffOn hΩ
        (by simp only [zero_smul]; exact contDiffOn_const) h0_psh]
      simp [complexHessianOp_zero hn, zero_pow hn.ne']
  · let μ := bedfordTaylorMeasure Ω u
    have hμ : IsBedfordTaylorMeasureOn Ω u μ :=
      isBedfordTaylorMeasureOn_bedfordTaylorMeasure_of_exists
        ⟨_, isBedfordTaylorMeasureOn_bedfordTaylorRieszMeasure hΩ hu_cont hu_psh⟩
    have hcu_cont : ContinuousOn (c • u) Ω := continuousOn_const.mul hu_cont
    have hcu_psh : IsPlurisubharmonicOn (fun z ↦ ((c • u) z : EReal)) Ω := by
      simpa only [Pi.smul_apply, smul_eq_mul, EReal.coe_mul] using hu_psh.const_mul hc
    have hν : IsBedfordTaylorMeasureOn Ω (c • u) (ENNReal.ofReal (c ^ n) • μ) := by
      refine ⟨by rw [Measure.restrict_smul, hμ.1], fun K hK hKΩ ↦ ?_,
        fun U hU hUΩ φ hφ_reg hφ_lim χ hχU ↦ ?_⟩
      · simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
        exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hμ.2.1 K hK hKΩ)
      · let ψ : ℕ → EuclideanSpace ℂ (Fin n) → ℝ := fun k ↦ c⁻¹ • φ k
        have hψ_reg : ∀ k, ContDiffOn ℝ 2 (ψ k) U ∧
            IsPlurisubharmonicOn (fun z ↦ (ψ k z : EReal)) U := fun k ↦ by
          refine ⟨(hφ_reg k).1.const_smul c⁻¹, ?_⟩
          have heq : (fun z ↦ (ψ k z : EReal)) = fun z ↦ ((c⁻¹ : ℝ) : EReal) * (φ k z : EReal) := by
            ext z; simp [ψ, Pi.smul_apply, smul_eq_mul, EReal.coe_mul]
          rw [heq]
          exact (hφ_reg k).2.const_mul (inv_nonneg.mpr hc)
        have hψ_lim : TendstoLocallyUniformlyOn ψ u atTop U := by
          have heq : u = c⁻¹ • (c • u) := by
            ext z; simp [Pi.smul_apply, smul_eq_mul, hc_pos.ne']
          rw [heq]
          exact (uniformContinuous_const_smul c⁻¹).comp_tendstoLocallyUniformlyOn hφ_lim
        have ht := hμ.2.2 U hU hUΩ ψ hψ_reg hψ_lim χ hχU
        have hscale : ∀ k, ∫ z in U, χ z * ((2 : ℝ) ^ n * complexHessianOp n (φ k) z) ∂volume =
            c ^ n * ∫ z in U, χ z * ((2 : ℝ) ^ n * complexHessianOp n (ψ k) z) ∂volume :=
          fun k ↦ by
            have hpt : ∀ z ∈ U, χ z * ((2 : ℝ) ^ n * complexHessianOp n (φ k) z) =
                c ^ n * (χ z * ((2 : ℝ) ^ n * complexHessianOp n (ψ k) z)) := fun z _ ↦ by
              have hφ_eq : φ k = c • ψ k := by
                ext w; simp [ψ, Pi.smul_apply, smul_eq_mul, hc_pos.ne']
              rw [hφ_eq, complexHessianOp_smul]; ring
            rw [setIntegral_congr_fun hU.measurableSet hpt, integral_const_mul]
        simp_rw [hscale]
        have hint_smul : ∫ z in U, χ z ∂(ENNReal.ofReal (c ^ n) • μ) =
            c ^ n * ∫ z in U, χ z ∂μ := by
          rw [Measure.restrict_smul, integral_smul_measure, smul_eq_mul,
            ENNReal.toReal_ofReal (pow_nonneg hc n)]
        rw [hint_smul]
        exact ht.const_mul (c ^ n)
    exact bedfordTaylorMeasure_eq_of_isBedfordTaylorMeasureOn hΩ hcu_cont hcu_psh hν

end RieszExistenceAndContinuity

end Complex
