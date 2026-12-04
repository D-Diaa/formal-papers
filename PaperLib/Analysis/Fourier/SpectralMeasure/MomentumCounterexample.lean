/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Fourier.SpectralMeasure.FugledeCorrespondence

import PaperLib.Analysis.UnboundedOperator.Multiplication

/-!
# Disconnected Momentum-Extension Counterexample and Conditional Fuglede Bridges

Proves sharpness of the connectedness hypothesis in the Fuglede–Jorgensen–Pedersen correspondence
and records conditional bridges to `MeasureTheory.FugledeConjecture`:

1. **Disconnected open counterexample**: the open union $(0, 1) \cup (2, 4) \subset \mathbb{R}^1$
   (`disconnectedOpenSlab`) satisfies `HasMomentumExtensionProperty` (by combining periodic
   Fourier bases independently on each component) yet is neither a spectral set nor a translational
   tile (`not_isSpectralSet_disconnectedOpenSlab`, `not_isTranslationalTile_disconnectedOpenSlab`,
   `hasMomentumExtensionProperty_disconnectedOpenSlab`).
2. **Conditional Fuglede conjecture bridges**: reusing the canonical (under standard Lean axioms)
   proposition
   `MeasureTheory.FugledeConjecture`, proves
   `HasMomentumExtensionProperty Ω ↔ IsTranslationalTile Ω` on connected open sets of positive
   finite volume under `FugledeConjecture d`, together with the unconditional $d = 0$ case
   (`hasMomentumExtensionProperty_iff_isTranslationalTile_zero`).

## Main declarations

* `MeasureTheory.disconnectedOpenSlab`, `MeasureTheory.mem_disconnectedOpenSlab_iff`,
  `MeasureTheory.isOpen_disconnectedOpenSlab`,
  `MeasureTheory.not_isSpectralSet_disconnectedOpenSlab`,
  `MeasureTheory.not_isTranslationalTile_disconnectedOpenSlab`,
  `MeasureTheory.hasMomentumExtensionProperty_disconnectedOpenSlab`,
  `MeasureTheory.exists_isOpen_hasMomentumExtensionProperty_not_isSpectralSet`,
  `MeasureTheory.not_forall_isOpen_isSpectralSet_of_hasMomentumExtensionProperty`,
  `MeasureTheory.exists_isOpen_hasMomentumExtensionProperty_not_isTranslationalTile`
* `MeasureTheory.hasMomentumExtensionProperty_iff_isTranslationalTile_of_fugledeConjecture`,
  `MeasureTheory.hasMomentumExtensionProperty_iff_isTranslationalTile_zero`
-/

public section

noncomputable section

open Filter Function Metric Set TopologicalSpace
open scoped ComplexConjugate ContDiff Distributions ENNReal InnerProductSpace LinearPMap
  Pointwise RealInnerProductSpace Topology

namespace MeasureTheory


section DisconnectedCounterexampleAndBridge

private def euc1Equiv : EuclideanSpace ℝ (Fin 1) ≃ᵐ ℝ :=
  (MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).symm.trans (MeasurableEquiv.funUnique (Fin 1) ℝ)

private lemma volume_preserving_euc1Equiv : MeasurePreserving euc1Equiv volume volume :=
  (MeasureTheory.volume_preserving_funUnique (Fin 1) ℝ).comp
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 1))

private lemma volume_euc1_preimage (s : Set ℝ) (hs : MeasurableSet s) :
    volume {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ s} = volume s := by
  rw [show {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ s} = euc1Equiv ⁻¹' s by ext x; rfl,
    volume_preserving_euc1Equiv.measure_preimage hs.nullMeasurableSet]

/-- The disconnected open set $(0, 1) \cup (2, 4) \subset \mathbb{R}^1$, showing that
connectedness is essential in the converse of the Fuglede–Jorgensen–Pedersen theorem. -/
def disconnectedOpenSlab : Set (EuclideanSpace ℝ (Fin 1)) :=
  {x | x 0 ∈ Ioo (0 : ℝ) 1 ∪ Ioo (2 : ℝ) 4}

@[simp] theorem mem_disconnectedOpenSlab_iff (x : EuclideanSpace ℝ (Fin 1)) :
    x ∈ disconnectedOpenSlab ↔ x 0 ∈ Ioo (0 : ℝ) 1 ∪ Ioo (2 : ℝ) 4 := Iff.rfl

theorem isOpen_disconnectedOpenSlab : IsOpen disconnectedOpenSlab :=
  (isOpen_Ioo.union isOpen_Ioo).preimage (PiLp.continuous_apply 2 _ 0)

private lemma ae_eq_disconnectedOpenSlab_halfOpen :
    (disconnectedOpenSlab : Set (EuclideanSpace ℝ (Fin 1))) =ᵐ[volume]
      ({x | x 0 ∈ Ico (0 : ℝ) 1} ∪ {x | x 0 ∈ Ico (2 : ℝ) 4}) := by
  have hnull : volume {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ ({0, 2} : Set ℝ)} = 0 := by
    rw [volume_euc1_preimage _ (by simp)]; exact Set.Finite.measure_zero (by simp) _
  refine MeasureTheory.ae_eq_set.mpr ⟨measure_mono_null (fun x hx ↦ ?_) hnull,
    measure_mono_null (fun x hx ↦ ?_) hnull⟩
  · rcases hx.1 with h1 | h2
    · exact False.elim (hx.2 (Or.inl ⟨h1.1.le, h1.2⟩))
    · exact False.elim (hx.2 (Or.inr ⟨h2.1.le, h2.2⟩))
  · rcases hx.1 with h1 | h2
    · by_cases h0 : x 0 = 0
      · exact Or.inl h0
      · exact False.elim (hx.2 (Or.inl ⟨lt_of_le_of_ne h1.1 (Ne.symm h0), h1.2⟩))
    · by_cases h20 : x 0 = 2
      · exact Or.inr h20
      · exact False.elim (hx.2 (Or.inr ⟨lt_of_le_of_ne h2.1 (Ne.symm h20), h2.2⟩))

/-- The disconnected open set $(0, 1) \cup (2, 4) \subset \mathbb{R}^1$ is NOT a spectral set. -/
theorem not_isSpectralSet_disconnectedOpenSlab : ¬ IsSpectralSet disconnectedOpenSlab := by
  let A : Set (EuclideanSpace ℝ (Fin 1)) := {x | x 0 ∈ Ico (0 : ℝ) 1}
  let B : Set (EuclideanSpace ℝ (Fin 1)) := {x | x 0 ∈ Ico (2 : ℝ) 4}
  let S : Set (EuclideanSpace ℝ (Fin 1)) := A ∪ B
  have hmeasA : MeasurableSet A :=
    measurableSet_Ico.preimage (PiLp.continuous_apply 2 _ 0).measurable
  have hmeasB : MeasurableSet B :=
    measurableSet_Ico.preimage (PiLp.continuous_apply 2 _ 0).measurable
  have hdisj : Disjoint A B := Set.disjoint_left.mpr fun x hxA hxB ↦ by linarith [hxA.2, hxB.1]
  rw [isSpectralSet_congr_ae isOpen_disconnectedOpenSlab.measurableSet (hmeasA.union hmeasB)
    ae_eq_disconnectedOpenSlab_halfOpen]
  rintro ⟨_, _, _, Λ₀, hΛ₀⟩
  have hvolA : volume A = 1 := by
    rw [volume_euc1_preimage _ measurableSet_Ico, Real.volume_Ico]; norm_num
  have hvolB : volume B = 2 := by
    rw [volume_euc1_preimage _ measurableSet_Ico, Real.volume_Ico]; norm_num
  have hvolS : volume S = 3 := by rw [measure_union hdisj hmeasB, hvolA, hvolB]; norm_num
  let μ := (volume S)⁻¹ • volume.restrict S
  let ν := (volume : Measure (EuclideanSpace ℝ (Fin 1))).restrict A
  have : IsProbabilityMeasure μ := hΛ₀.isProbabilityMeasure
  have : IsProbabilityMeasure ν := ⟨by rw [Measure.restrict_apply_univ, hvolA]⟩
  let bInt (a b u : ℝ) : ℂ := ∫ t in a..b, Complex.exp (-(2 * Real.pi * u * t : ℝ) * Complex.I)
  have hbInt_f (a b : ℝ) (hab : a ≤ b) (ξ : EuclideanSpace ℝ (Fin 1)) :
      fourierMeasure (volume.restrict {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Ico a b}) ξ =
        bInt a b (ξ 0) := by
    rw [show {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Ico a b} =
        {x : EuclideanSpace ℝ (Fin 1) | ∀ i : Fin 1, x i ∈ Ico a b} by
      ext x; simp [Fin.forall_fin_one],
      fourierMeasure_restrict_pi_Ico (fun _ ↦ a) (fun _ ↦ b) (fun _ ↦ hab)]
    simp [bInt, intervalIntegral.integral_of_le hab]
  have hbInt_div (a b : ℝ) {u : ℝ} (hu : u ≠ 0) :
      bInt a b u = (Complex.exp (-(2 * Real.pi * u * b : ℝ) * Complex.I) -
        Complex.exp (-(2 * Real.pi * u * a : ℝ) * Complex.I)) /
        (-(2 * Real.pi * u : ℝ) * Complex.I) := by
    let c : ℂ := -(2 * Real.pi * u : ℝ) * Complex.I
    have hc : c ≠ 0 := mul_ne_zero (neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr
      (mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) hu))) Complex.I_ne_zero
    have harg (t : ℝ) : c * (t : ℂ) = -(2 * Real.pi * u * t : ℝ) * Complex.I := by
      dsimp only [c]; push_cast; ring
    have hd : ∀ x ∈ uIcc a b, HasDerivAt (fun t : ℝ ↦ Complex.exp (c * (t : ℂ)) / c)
        (Complex.exp (-(2 * Real.pi * u * x : ℝ) * Complex.I)) x := fun x _ ↦ by
      simpa [mul_one, mul_div_cancel_right₀ _ hc, harg x] using
        ((Complex.ofRealCLM.hasDerivAt (x := x)).const_mul c).cexp.div_const c
    dsimp only [bInt]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      (Continuous.intervalIntegrable (by fun_prop) a b), sub_div, harg b, harg a]
  have hμ_f (ξ : EuclideanSpace ℝ (Fin 1)) :
      fourierMeasure μ ξ = (3 : ℂ)⁻¹ * (bInt 0 1 (ξ 0) + bInt 2 4 (ξ 0)) := by
    have : IsFiniteMeasure (volume.restrict A) :=
      ⟨by rw [Measure.restrict_apply_univ, hvolA]; norm_num⟩
    have : IsFiniteMeasure (volume.restrict B) :=
      ⟨by rw [Measure.restrict_apply_univ, hvolB]; norm_num⟩
    have : IsFiniteMeasure (volume.restrict S) :=
      ⟨by rw [Measure.restrict_apply_univ, hvolS]; norm_num⟩
    dsimp only [μ]; rw [hvolS, fourierMeasure_smul, Measure.restrict_union hdisj hmeasB,
      fourierMeasure_add, hbInt_f 0 1 zero_le_one, hbInt_f 2 4 (by norm_num)]
    simp [ENNReal.toReal_inv]
  have hν_f (ξ : EuclideanSpace ℝ (Fin 1)) : fourierMeasure ν ξ = bInt 0 1 (ξ 0) :=
    hbInt_f 0 1 zero_le_one ξ
  have hadd_ne : ∀ {u : ℝ}, (∀ k : ℤ, u ≠ k) → bInt 0 1 u + bInt 2 4 u ≠ 0 := by
    intro u hu
    have hu0 : u ≠ 0 := by simpa using hu 0
    let c : ℂ := -(2 * Real.pi * u : ℝ) * Complex.I
    have hc : c ≠ 0 := mul_ne_zero (neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr
      (mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) hu0))) Complex.I_ne_zero
    rw [hbInt_div 0 1 hu0, hbInt_div 2 4 hu0, ← add_div, div_ne_zero_iff]
    refine ⟨?_, hc⟩
    let z : ℂ := Complex.exp c
    have hpow (n : ℕ) : Complex.exp (-(2 * Real.pi * u * (n : ℝ) : ℝ) * Complex.I) = z ^ n := by
      rw [show (-(2 * Real.pi * u * (n : ℝ) : ℝ) * Complex.I) = (n : ℂ) * c by
        dsimp only [c]; push_cast; ring, Complex.exp_nat_mul]
    rw [show (Complex.exp (-(2 * Real.pi * u * 1 : ℝ) * Complex.I) -
        Complex.exp (-(2 * Real.pi * u * 0 : ℝ) * Complex.I)) +
        (Complex.exp (-(2 * Real.pi * u * 4 : ℝ) * Complex.I) -
        Complex.exp (-(2 * Real.pi * u * 2 : ℝ) * Complex.I)) = (z - 1) * (1 + z ^ 2 + z ^ 3) by
      have e1 : Complex.exp (-(2 * Real.pi * u * 1 : ℝ) * Complex.I) = z := by
        simpa using hpow 1
      have e2 : Complex.exp (-(2 * Real.pi * u * 2 : ℝ) * Complex.I) = z ^ 2 := by
        simpa using hpow 2
      have e4 : Complex.exp (-(2 * Real.pi * u * 4 : ℝ) * Complex.I) = z ^ 4 := by
        simpa using hpow 4
      simp only [mul_zero, Complex.ofReal_zero, neg_zero, zero_mul, Complex.exp_zero]
      rw [e1, e2, e4]; ring]
    refine mul_ne_zero (sub_ne_zero.mpr fun hz1 ↦ ?_) fun hpoly ↦ ?_
    · obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp hz1; dsimp only [c] at hn; push_cast at hn
      have hpi : (2 * Real.pi : ℂ) * Complex.I ≠ 0 := mul_ne_zero
        (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
      have hre : -u = (n : ℝ) := by
        simpa using congrArg Complex.re (mul_right_cancel₀ hpi (by linear_combination hn :
          (-(u : ℂ)) * ((2 * Real.pi : ℂ) * Complex.I) =
            (n : ℂ) * ((2 * Real.pi : ℂ) * Complex.I)))
      exact hu (-n) (by rw [Int.cast_neg]; linarith)
    · have hnz : ‖z‖ = 1 := by
        dsimp only [z, c]; rw [← Complex.ofReal_neg, Complex.norm_exp_ofReal_mul_I]
      have hn1z : ‖1 + z‖ = 1 := by
        have := congrArg (‖·‖) (show z ^ 2 * (1 + z) = -1 by linear_combination hpoly)
        rwa [norm_mul, norm_pow, hnz, one_pow, one_mul, norm_neg, norm_one] at this
      have hsq (w : ℂ) (hw : ‖w‖ = 1) : w.re ^ 2 + w.im ^ 2 = 1 := by
        have := congrArg (· ^ 2) hw
        rwa [one_pow, Complex.sq_norm, Complex.normSq_apply, ← sq, ← sq] at this
      have hre : z.re = -1 / 2 := by
        have := hsq z hnz; have : (1 + z.re) ^ 2 + z.im ^ 2 = 1 := by simpa using hsq _ hn1z
        linarith
      have hquad : z ^ 2 + z + 1 = 0 := Complex.ext
        (by have := hsq z hnz; simp [sq, Complex.mul_re]; nlinarith)
        (by simp [sq, Complex.mul_im, hre]; ring)
      have hz3 : z ^ 3 = 1 := by linear_combination (z - 1) * hquad
      have hnorm2 : ‖z ^ 2‖ = 2 := by
        rw [show z ^ 2 = -2 by linear_combination hpoly - hz3]; norm_num
      rw [norm_pow, hnz, one_pow] at hnorm2; norm_num at hnorm2
  rcases Λ₀.eq_empty_or_nonempty with rfl | ⟨l₀, hl₀⟩
  · have h0 := ((isSpectralPair_iff_spectralSum_eq_one μ ∅).mp hΛ₀) 0; simp at h0
  let Λ : Set (EuclideanSpace ℝ (Fin 1)) := (· + -l₀) '' Λ₀
  have hΛ : IsSpectralPair μ Λ := hΛ₀.image_add_right (-l₀)
  have h0Λ : (0 : EuclideanSpace ℝ (Fin 1)) ∈ Λ := ⟨l₀, hl₀, add_neg_cancel l₀⟩
  have hΛ_int : ∀ l ∈ Λ, ∃ k : ℤ, l 0 = k := fun l hl ↦ by
    by_cases hl0 : l = 0
    · exact ⟨0, by simp [hl0]⟩
    · by_contra hno; push Not at hno
      have horth : fourierMeasure μ l = 0 := by
        simpa [sub_zero] using (orthonormal_expCharLp_iff μ Λ).mp hΛ.orthonormal 0 h0Λ l hl
          (Ne.symm hl0)
      rw [hμ_f] at horth
      exact mul_ne_zero (by norm_num : (3 : ℂ)⁻¹ ≠ 0) (hadd_ne hno) horth
  let ξ₀ : EuclideanSpace ℝ (Fin 1) := (2⁻¹ : ℝ) • EuclideanSpace.single 0 1
  have hbInt_zero (a b u : ℝ) (hu : u ≠ 0) (ha : ∃ m : ℤ, u * a = m) (hb : ∃ n : ℤ, u * b = n) :
      bInt a b u = 0 := by
    obtain ⟨m, hm⟩ := ha; obtain ⟨n, hn⟩ := hb
    have hexp (r : ℝ) (k : ℤ) (hr : u * r = k) :
        Complex.exp (-(2 * Real.pi * u * r : ℝ) * Complex.I) = 1 :=
      Complex.exp_eq_one_iff.mpr ⟨-k, by
        rw [show 2 * Real.pi * u * r = 2 * Real.pi * (u * r) by ring, hr]; push_cast; ring⟩
    rw [hbInt_div a b hu, hexp b n hn, hexp a m hm, sub_self, zero_div]
  have hμ_third (l : EuclideanSpace ℝ (Fin 1)) (hl : l ∈ Λ) :
      fourierMeasure μ (ξ₀ + l) = (3 : ℂ)⁻¹ * fourierMeasure ν (ξ₀ + l) := by
    obtain ⟨k, hk⟩ := hΛ_int l hl
    have h2k : (2⁻¹ + (k : ℝ) : ℝ) ≠ 0 := fun h0 ↦ by
      have : (2 * k + 1 : ℤ) = 0 := by exact_mod_cast (by linarith : 2 * (k : ℝ) + 1 = 0)
      omega
    have h24 : bInt 2 4 ((ξ₀ + l) 0) = 0 := by
      rw [show (ξ₀ + l) 0 = 2⁻¹ + (k : ℝ) by simp [ξ₀, PiLp.add_apply, PiLp.smul_apply, hk]]
      exact hbInt_zero 2 4 _ h2k ⟨1 + 2 * k, by push_cast; ring⟩ ⟨2 + 4 * k, by push_cast; ring⟩
    rw [hμ_f, hν_f, h24, add_zero]
  have horth_ν : Orthonormal ℂ (fun l : Λ ↦ expCharLp ν l.1) := by
    rw [orthonormal_expCharLp_iff]; intro l₁ hl₁ l₂ hl₂ hne
    obtain ⟨k₁, hk₁⟩ := hΛ_int l₁ hl₁; obtain ⟨k₂, hk₂⟩ := hΛ_int l₂ hl₂
    have hk_ne : k₁ ≠ k₂ := fun hk ↦ hne (by
      ext i; fin_cases i; change l₁ 0 = l₂ 0; rw [hk₁, hk₂, hk])
    let m : ℤ := k₂ - k₁
    rw [hν_f, show (l₂ - l₁) 0 = (m : ℝ) by
      rw [PiLp.sub_apply, hk₁, hk₂]; dsimp [m]; push_cast; ring]
    exact hbInt_zero 0 1 m (Int.cast_ne_zero.mpr (sub_ne_zero.mpr (Ne.symm hk_ne)))
      ⟨0, by simp⟩ ⟨m, by ring⟩
  have hsum_one : spectralSum μ Λ ξ₀ = 1 := (isSpectralPair_iff_spectralSum_eq_one μ Λ).mp hΛ ξ₀
  have hscale : spectralSum μ Λ ξ₀ = (1 / 9 : ℝ) * spectralSum ν Λ ξ₀ := by
    rw [spectralSum_def, spectralSum_def, ← tsum_mul_left]
    exact tsum_congr fun l ↦ by
      rw [hμ_third l.1 l.2, norm_mul, show ‖(3 : ℂ)⁻¹‖ = (3 : ℝ)⁻¹ by norm_num]; ring
  linarith [spectralSum_le_one_of_orthonormal horth_ν ξ₀]

/-- The disconnected open set $(0, 1) \cup (2, 4) \subset \mathbb{R}^1$ is NOT a translational
tile. -/
theorem not_isTranslationalTile_disconnectedOpenSlab :
    ¬ IsTranslationalTile disconnectedOpenSlab := by
  let A : Set (EuclideanSpace ℝ (Fin 1)) := {x | x 0 ∈ Ico (0 : ℝ) 1}
  let B : Set (EuclideanSpace ℝ (Fin 1)) := {x | x 0 ∈ Ico (2 : ℝ) 4}
  let S : Set (EuclideanSpace ℝ (Fin 1)) := A ∪ B
  have hmeasA : MeasurableSet A :=
    measurableSet_Ico.preimage (PiLp.continuous_apply 2 _ 0).measurable
  have hmeasB : MeasurableSet B :=
    measurableSet_Ico.preimage (PiLp.continuous_apply 2 _ 0).measurable
  rw [isTranslationalTile_congr_ae isOpen_disconnectedOpenSlab.measurableSet (hmeasA.union hmeasB)
    ae_eq_disconnectedOpenSlab_halfOpen]
  intro h; obtain ⟨_, _, _, T, _, hdisj, hcov⟩ := isTranslationalTile_iff.mp h
  have hvol_Ico (a b : ℝ) (hab : a < b) :
      0 < volume {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Ico a b} := by
    rw [volume_euc1_preimage _ measurableSet_Ico, Real.volume_Ico]
    exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)
  have hTne : T.Nonempty := by
    by_contra hemp; rw [Set.not_nonempty_iff_eq_empty.mp hemp] at hcov
    simp only [Set.mem_empty_iff_false, Set.iUnion_of_empty, Set.iUnion_empty,
      Set.sdiff_empty] at hcov
    exact (hvol_Ico 0 1 zero_lt_one).ne' (measure_mono_null (Set.subset_univ _) hcov)
  obtain ⟨t₀, ht₀⟩ := hTne
  let Gap : Set (EuclideanSpace ℝ (Fin 1)) := {x | x 0 ∈ Ico (5 / 4 : ℝ) (7 / 4)}
  have hGap_pos : 0 < volume (t₀ +ᵥ Gap) := by rw [measure_vadd]; exact hvol_Ico _ _ (by norm_num)
  have hne_inter : ((t₀ +ᵥ Gap) ∩ ⋃ t ∈ T, t +ᵥ S).Nonempty := by
    by_contra hemp; exact hGap_pos.ne' (measure_mono_null
      (t := Set.univ \ ⋃ t ∈ T, t +ᵥ S)
      (fun x hx ↦ ⟨Set.mem_univ x, fun hm ↦ hemp ⟨x, hx, hm⟩⟩) hcov)
  obtain ⟨_, ⟨x, hxGap, rfl⟩, hwCov⟩ := hne_inter
  obtain ⟨t₁, ht₁, y, hy, hyx⟩ := Set.mem_iUnion₂.mp hwCov
  let t : EuclideanSpace ℝ (Fin 1) := t₁ - t₀
  have ht_ne : t₁ ≠ t₀ := by
    rintro rfl; have heq : y = x := add_left_cancel (show t₁ + y = t₁ + x from hyx)
    subst heq; rcases hy with h0 | h0 <;> linarith [hxGap.1, hxGap.2, h0.1, h0.2]
  have hyx0 : t 0 + y 0 = x 0 := by
    have hi := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) hyx
    change t₁ 0 + y 0 = t₀ 0 + x 0 at hi; change (t₁ 0 - t₀ 0) + y 0 = x 0; linarith
  let a : ℝ := if 0 < t 0 then 15 / 4 else if -3 / 2 ≤ t 0 then 2 else 1 / 2
  let Box : Set (EuclideanSpace ℝ (Fin 1)) := {z | z 0 ∈ Ico a (a + 1 / 4)}
  have hBox_pos : 0 < volume (t₀ +ᵥ Box) := by
    rw [measure_vadd]; exact hvol_Ico a (a + 1 / 4) (by linarith)
  refine hBox_pos.ne' (measure_mono_null ?_ (hdisj t₀ ht₀ t₁ ht₁ ht_ne.symm))
  rintro _ ⟨z, hz, rfl⟩
  have hx0 : 5 / 4 ≤ x 0 ∧ x 0 < 7 / 4 := hxGap
  have hz0 : a ≤ z 0 ∧ z 0 < a + 1 / 4 := hz
  refine ⟨⟨z, ?_, rfl⟩, ⟨z - t, ?_, by change t₁ + (z - (t₁ - t₀)) = t₀ + z; abel⟩⟩
  · dsimp only [a] at hz0
    by_cases h1 : 0 < t 0
    · simp only [h1, ite_true] at hz0; exact Or.inr ⟨by linarith, by linarith⟩
    · simp only [h1, ite_false] at hz0
      by_cases h2 : -3 / 2 ≤ t 0 <;> simp only [h2, ite_true, ite_false] at hz0
      · exact Or.inr ⟨by linarith, by linarith⟩
      · exact Or.inl ⟨by linarith, by linarith⟩
  · dsimp only [a] at hz0
    change (z - t) 0 ∈ Ico (0 : ℝ) 1 ∨ (z - t) 0 ∈ Ico (2 : ℝ) 4
    rw [PiLp.sub_apply]
    rcases hy with hy0 | hy0
    · have hyA : 0 ≤ y 0 ∧ y 0 < 1 := hy0
      have h1 : 0 < t 0 := by linarith
      simp only [h1, ite_true] at hz0; exact Or.inr ⟨by linarith, by linarith⟩
    · have hyB : 2 ≤ y 0 ∧ y 0 < 4 := hy0
      have h1 : ¬ 0 < t 0 := by linarith
      simp only [h1, ite_false] at hz0
      by_cases h2 : -3 / 2 ≤ t 0 <;> simp only [h2, ite_true, ite_false] at hz0 <;>
        exact Or.inr ⟨by linarith, by linarith⟩

private lemma memLp_indicator_of_subset {d : ℕ} {S Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hSm : MeasurableSet S) (hsub : S ⊆ Ω) (f : Lp ℂ 2 (volume.restrict S)) :
    MemLp (S.indicator (f : _ → ℂ)) 2 (volume.restrict Ω) := by
  have hsm : AEStronglyMeasurable (S.indicator (f : _ → ℂ)) (volume.restrict Ω) := by
    rw [aestronglyMeasurable_indicator_iff hSm, Measure.restrict_restrict hSm,
      inter_eq_self_of_subset_left hsub]
    exact Lp.aestronglyMeasurable f
  refine (memLp_two_iff_integrable_sq_norm hsm).mpr ?_
  have hint : Integrable (fun x ↦ ‖(f : _ → ℂ) x‖ ^ 2) (volume.restrict S) :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable f)).mp (Lp.memLp f)
  have heq : (fun x ↦ ‖S.indicator (f : _ → ℂ) x‖ ^ 2) =
      S.indicator (fun x ↦ ‖(f : _ → ℂ) x‖ ^ 2) := funext fun x ↦ by
    by_cases hx : x ∈ S <;> simp [hx]
  rw [heq, integrable_indicator_iff hSm]
  change Integrable (fun x ↦ ‖(f : _ → ℂ) x‖ ^ 2) ((volume.restrict Ω).restrict S)
  rwa [Measure.restrict_restrict hSm, inter_eq_self_of_subset_left hsub]

private def l2ZeroExtendFun {d : ℕ} {S Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hSm : MeasurableSet S) (hsub : S ⊆ Ω) (f : Lp ℂ 2 (volume.restrict S)) :
    Lp ℂ 2 (volume.restrict Ω) :=
  (memLp_indicator_of_subset hSm hsub f).toLp (S.indicator (f : _ → ℂ))

private lemma l2ZeroExtendFun_ae {d : ℕ} {S Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hSm : MeasurableSet S) (hsub : S ⊆ Ω) (f : Lp ℂ 2 (volume.restrict S)) :
    (l2ZeroExtendFun hSm hsub f : _ → ℂ) =ᵐ[volume.restrict Ω] S.indicator (f : _ → ℂ) :=
  (memLp_indicator_of_subset hSm hsub f).coeFn_toLp

private lemma l2ZeroExtendFun_inner {d : ℕ} {S Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hSm : MeasurableSet S) (hsub : S ⊆ Ω) (f g : Lp ℂ 2 (volume.restrict S)) :
    ⟪l2ZeroExtendFun hSm hsub f, l2ZeroExtendFun hSm hsub g⟫_ℂ = ⟪f, g⟫_ℂ := by
  rw [L2.inner_def, L2.inner_def]
  trans ∫ x in Ω, S.indicator (fun y ↦ ⟪(f : _ → ℂ) y, (g : _ → ℂ) y⟫_ℂ) x ∂volume
  · refine integral_congr_ae ?_
    filter_upwards [l2ZeroExtendFun_ae hSm hsub f, l2ZeroExtendFun_ae hSm hsub g] with x h1 h2
    rw [h1, h2]; by_cases hx : x ∈ S <;> simp [hx]
  · rw [setIntegral_indicator hSm, inter_eq_self_of_subset_right hsub]

private lemma l2ZeroExtendFun_smul {d : ℕ} {S Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hSm : MeasurableSet S) (hΩm : MeasurableSet Ω) (hsub : S ⊆ Ω)
    (c : ℂ) (f : Lp ℂ 2 (volume.restrict S)) :
    l2ZeroExtendFun hSm hsub (c • f) = c • l2ZeroExtendFun hSm hsub f := by
  refine Lp.ext ?_
  have hcf := (ae_restrict_iff' hΩm).mpr <|
    ((ae_restrict_iff' hSm).mp (Lp.coeFn_smul c f)).mono fun _ hx _ hxS ↦ hx hxS
  filter_upwards [l2ZeroExtendFun_ae hSm hsub (c • f),
    Lp.coeFn_smul c (l2ZeroExtendFun hSm hsub f), l2ZeroExtendFun_ae hSm hsub f, hcf]
    with x h1 h2 h3 h4
  rw [h1, h2, Pi.smul_apply, h3]
  by_cases hx : x ∈ S
  · simp only [indicator_of_mem hx, h4 hx, Pi.smul_apply]
  · simp [hx]

/-- Integration-by-parts identity for `coreMomentumOp (S ∪ T)` against an exponential supported on
an open clopen component `S`. -/
private lemma inner_l2ZeroExtendFun_posExpCharLp_coreMomentumOp {d : ℕ}
    {S T : Set (EuclideanSpace ℝ (Fin d))} (hSopen : IsOpen S) (hTopen : IsOpen T)
    (hST_disj : Disjoint S T) (hSfin : volume S < ⊤) (lam : EuclideanSpace ℝ (Fin d)) (j : Fin d)
    (u : (coreMomentumOp (S ∪ T) j).domain) :
    ⟪l2ZeroExtendFun (Ω := S ∪ T) hSopen.measurableSet subset_union_left (posExpCharLp S lam),
        coreMomentumOp (S ∪ T) j u⟫_ℂ =
      (lam j : ℂ) *
        ⟪l2ZeroExtendFun (Ω := S ∪ T) hSopen.measurableSet subset_union_left (posExpCharLp S lam),
          (u : _)⟫_ℂ := by
  let Ω := S ∪ T
  have hopen : IsOpen Ω := hSopen.union hTopen
  obtain ⟨φ, hφ_diff, hφ_comp, hφ_supp, hφ_ae⟩ :=
    (mem_coreMomentumOp_domain_iff hopen j (u : _)).mp u.2
  obtain ⟨hf_d, hcore_ae⟩ := coreMomentumOp_apply_ae hopen j hφ_diff hφ_comp hφ_supp hφ_ae
  change ⟪l2ZeroExtendFun (Ω := Ω) hSopen.measurableSet subset_union_left (posExpCharLp S lam),
    coreMomentumOp Ω j ⟨(u : _), hf_d⟩⟫_ℂ = _
  let φS : EuclideanSpace ℝ (Fin d) → ℂ := S.indicator φ
  have hφS_diff : ContDiff ℝ (⊤ : ℕ∞) φS := by
    rw [contDiff_iff_contDiffAt]; intro x
    by_cases hxS : x ∈ S
    · exact hφ_diff.contDiffAt.congr_of_eventuallyEq
        (Filter.mem_of_superset (hSopen.mem_nhds hxS) fun y hy ↦ indicator_of_mem hy _)
    · by_cases hxT : x ∈ T
      · exact (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
          (Filter.mem_of_superset (hTopen.mem_nhds hxT) fun y hy ↦
            indicator_of_notMem (Set.disjoint_right.mp hST_disj hy) _)
      · have hxΩ : x ∉ Ω := by rintro (h | h) <;> contradiction
        exact (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
          (Filter.mem_of_superset ((isClosed_tsupport φ).isOpen_compl.mem_nhds
            fun hc ↦ hxΩ (hφ_supp hc)) fun y hy ↦ by
              change S.indicator φ y = 0
              by_cases hyS : y ∈ S
              · rw [indicator_of_mem hyS, image_eq_zero_of_notMem_tsupport hy]
              · exact indicator_of_notMem hyS _)
  have hK_closed : IsClosed (tsupport φ ∩ S) := by
    have heq : tsupport φ ∩ S = tsupport φ \ T := by
      ext x; constructor
      · rintro ⟨hx, hxS⟩; exact ⟨hx, Set.disjoint_left.mp hST_disj hxS⟩
      · rintro ⟨hx, hxT⟩
        rcases (hφ_supp hx : x ∈ S ∪ T) with h | h
        · exact ⟨hx, h⟩
        · exact absurd h hxT
    rw [heq]; exact (isClosed_tsupport φ).sdiff hTopen
  have hφS_supp_sub : tsupport φS ⊆ tsupport φ ∩ S :=
    closure_minimal (fun x hx ↦ by
      by_cases hxS : x ∈ S
      · exact ⟨subset_tsupport φ (by simpa [φS, hxS] using hx), hxS⟩
      · exact False.elim (hx (indicator_of_notMem hxS _))) hK_closed
  have hφS_comp : HasCompactSupport φS :=
    hφ_comp.isCompact.of_isClosed_subset (isClosed_tsupport φS)
      (hφS_supp_sub.trans inter_subset_left)
  have hφS_memLp : MemLp φS 2 (volume.restrict S) :=
    (hφS_diff.continuous.memLp_of_hasCompactSupport hφS_comp).mono_measure Measure.restrict_le_self
  let uS : Lp ℂ 2 (volume.restrict S) := hφS_memLp.toLp φS
  obtain ⟨huS_d, hcoreS_ae⟩ := coreMomentumOp_apply_ae hSopen j hφS_diff hφS_comp
    (hφS_supp_sub.trans inter_subset_right) hφS_memLp.coeFn_toLp
  have hibpS := congrArg (starRingEnd ℂ)
    (inner_coreMomentumOp_posExpCharLp hSopen hSfin lam j ⟨uS, huS_d⟩)
  rw [inner_conj_symm, inner_conj_symm, inner_smul_left, Complex.conj_ofReal] at hibpS
  have hd_eq : ∀ x ∈ S, lineDeriv ℝ φS x (EuclideanSpace.single j 1) =
      lineDeriv ℝ φ x (EuclideanSpace.single j 1) := fun x hxS ↦ by
    rw [(hφS_diff.differentiable (by simp) x).lineDeriv_eq_fderiv,
      (hφ_diff.differentiable (by simp) x).lineDeriv_eq_fderiv,
      Filter.EventuallyEq.fderiv_eq (Filter.mem_of_superset (hSopen.mem_nhds hxS)
        fun y hy ↦ indicator_of_mem hy _)]
  have hL : ⟪l2ZeroExtendFun (Ω := Ω) hSopen.measurableSet subset_union_left (posExpCharLp S lam),
      coreMomentumOp Ω j ⟨(u : _), hf_d⟩⟫_ℂ =
      ⟪posExpCharLp S lam, coreMomentumOp S j ⟨uS, huS_d⟩⟫_ℂ := by
    rw [L2.inner_def, L2.inner_def]
    trans ∫ x in Ω, S.indicator (fun y ↦ ⟪(posExpCharLp S lam : _ → ℂ) y,
        (2 * Real.pi * Complex.I)⁻¹ * lineDeriv ℝ φ y (EuclideanSpace.single j 1)⟫_ℂ) x ∂volume
    · refine integral_congr_ae ?_
      filter_upwards [l2ZeroExtendFun_ae (Ω := Ω) hSopen.measurableSet subset_union_left
        (posExpCharLp S lam), hcore_ae] with x h1 h2
      rw [h1, h2]; by_cases hxS : x ∈ S <;> simp [hxS]
    · rw [setIntegral_indicator hSopen.measurableSet,
        inter_eq_self_of_subset_right subset_union_left]
      refine integral_congr_ae ?_
      filter_upwards [hcoreS_ae, ae_restrict_mem hSopen.measurableSet] with x h2 hxS
      rw [h2, hd_eq x hxS]
  have hR : ⟪l2ZeroExtendFun (Ω := Ω) hSopen.measurableSet subset_union_left (posExpCharLp S lam),
      (u : _)⟫_ℂ = ⟪posExpCharLp S lam, uS⟫_ℂ := by
    rw [L2.inner_def, L2.inner_def]
    trans ∫ x in Ω, S.indicator (fun y ↦ ⟪(posExpCharLp S lam : _ → ℂ) y, φ y⟫_ℂ) x ∂volume
    · refine integral_congr_ae ?_
      filter_upwards [l2ZeroExtendFun_ae (Ω := Ω) hSopen.measurableSet subset_union_left
        (posExpCharLp S lam), hφ_ae] with x h1 h2
      rw [h1, h2]; by_cases hxS : x ∈ S <;> simp [hxS]
    · rw [setIntegral_indicator hSopen.measurableSet,
        inter_eq_self_of_subset_right subset_union_left]
      refine integral_congr_ae ?_
      filter_upwards [hφS_memLp.coeFn_toLp, ae_restrict_mem hSopen.measurableSet] with x h2 hxS
      rw [h2]; simp only [φS, indicator_of_mem hxS]
  rw [hL, hR, hibpS]

/-- If `f ∈ L²(Ω)` is orthogonal to the zero-extended Hilbert basis of a measurable subset `S ⊆ Ω`,
then `f = 0` a.e. on `S`. -/
private lemma ae_zero_on_subset_of_orthogonal_zeroExtend_basis {d : ℕ}
    {S Ω : Set (EuclideanSpace ℝ (Fin d))} (hSm : MeasurableSet S) (hsub : S ⊆ Ω)
    {ι : Type*} (bs : HilbertBasis ι ℂ (Lp ℂ 2 (volume.restrict S)))
    (f : Lp ℂ 2 (volume.restrict Ω))
    (horth_s : ∀ i, ⟪l2ZeroExtendFun hSm hsub (bs i), f⟫_ℂ = 0) :
    ∀ᵐ x ∂volume.restrict S, (f : _ → ℂ) x = 0 := by
  have hfS_mem : MemLp (f : _ → ℂ) 2 (volume.restrict S) :=
    (Lp.memLp f).mono_measure (Measure.restrict_mono hsub le_rfl)
  let fS : Lp ℂ 2 (volume.restrict S) := hfS_mem.toLp (f : _ → ℂ)
  have hfS0 : fS = 0 := by
    apply bs.repr.injective; ext i
    rw [map_zero, lp.coeFn_zero, Pi.zero_apply, HilbertBasis.repr_apply_apply, ← horth_s i,
      L2.inner_def, L2.inner_def]
    symm
    trans ∫ x in Ω, S.indicator (fun y ↦ ⟪(bs i : _ → ℂ) y, (f : _ → ℂ) y⟫_ℂ) x ∂volume
    · refine integral_congr_ae ?_
      filter_upwards [l2ZeroExtendFun_ae hSm hsub (bs i)] with x hx
      rw [hx]; by_cases hxS : x ∈ S <;> simp [hxS]
    · rw [setIntegral_indicator hSm, inter_eq_self_of_subset_right hsub]
      refine integral_congr_ae ?_
      filter_upwards [hfS_mem.coeFn_toLp] with x hx; rw [hx]
  filter_upwards [hfS_mem.coeFn_toLp, Lp.ext_iff.mp hfS0,
    Lp.coeFn_zero ℂ 2 (volume.restrict S)] with x h1 h2 h3
  rw [← h1, h2, h3, Pi.zero_apply]

/-- Disjoint-union stability of `HasMomentumExtensionProperty` for open sets whose components each
admit a Lebesgue spectrum. -/
private lemma hasMomentumExtensionProperty_union_of_hasLebesgueSpectrum {d : ℕ}
    {Ω₁ Ω₂ Λ₁ Λ₂ : Set (EuclideanSpace ℝ (Fin d))}
    (hopen₁ : IsOpen Ω₁) (hopen₂ : IsOpen Ω₂) (hdisj : Disjoint Ω₁ Ω₂)
    (hΛ₁ : HasLebesgueSpectrum Ω₁ Λ₁) (hΛ₂ : HasLebesgueSpectrum Ω₂ Λ₂) :
    HasMomentumExtensionProperty (Ω₁ ∪ Ω₂) := by
  let Ω := Ω₁ ∪ Ω₂
  have hopen : IsOpen Ω := hopen₁.union hopen₂
  let e₁ := l2ZeroExtendFun (Ω := Ω) hopen₁.measurableSet subset_union_left
  let e₂ := l2ZeroExtendFun (Ω := Ω) hopen₂.measurableSet subset_union_right
  obtain ⟨b₁, hb₁⟩ := hasLebesgueSpectrum_exists_basis hΛ₁
  obtain ⟨b₂, hb₂⟩ := hasLebesgueSpectrum_exists_basis hΛ₂
  let v : Λ₁ ⊕ Λ₂ → Lp ℂ 2 (volume.restrict Ω) := Sum.elim (fun l ↦ e₁ (b₁ l)) (fun l ↦ e₂ (b₂ l))
  have hinner₁₂ (f₁ : Lp ℂ 2 (volume.restrict Ω₁)) (f₂ : Lp ℂ 2 (volume.restrict Ω₂)) :
      ⟪e₁ f₁, e₂ f₂⟫_ℂ = 0 := by
    rw [L2.inner_def]
    refine (integral_congr_ae ?_).trans (integral_zero (G := ℂ) (μ := volume.restrict Ω))
    filter_upwards [l2ZeroExtendFun_ae hopen₁.measurableSet subset_union_left f₁,
      l2ZeroExtendFun_ae hopen₂.measurableSet subset_union_right f₂] with x h1 h2
    rw [h1, h2]; by_cases hx₁ : x ∈ Ω₁
    · simp [hx₁, Set.disjoint_left.mp hdisj hx₁]
    · simp [hx₁]
  have horth : Orthonormal ℂ v := by
    refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩
    · rcases i with l | l
      · have h := l2ZeroExtendFun_inner (Ω := Ω) hopen₁.measurableSet subset_union_left
          (b₁ l) (b₁ l)
        rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K, b₁.orthonormal.1 l] at h
        have hsq : ‖v (Sum.inl l)‖ ^ 2 = 1 := by
          have hc : ((‖v (Sum.inl l)‖ ^ 2 : ℝ) : ℂ) = ((1 : ℝ) : ℂ) := by
            simpa [v, e₁] using h
          exact Complex.ofReal_injective hc
        exact (sq_eq_one_iff.mp hsq).resolve_right (by linarith [norm_nonneg (v (Sum.inl l))])
      · have h := l2ZeroExtendFun_inner (Ω := Ω) hopen₂.measurableSet subset_union_right
          (b₂ l) (b₂ l)
        rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K, b₂.orthonormal.1 l] at h
        have hsq : ‖v (Sum.inr l)‖ ^ 2 = 1 := by
          have hc : ((‖v (Sum.inr l)‖ ^ 2 : ℝ) : ℂ) = ((1 : ℝ) : ℂ) := by
            simpa [v, e₂] using h
          exact Complex.ofReal_injective hc
        exact (sq_eq_one_iff.mp hsq).resolve_right (by linarith [norm_nonneg (v (Sum.inr l))])
    · rcases i with l₁ | l₁ <;> rcases j with l₂ | l₂
      · simp only [v, Sum.elim_inl, e₁, l2ZeroExtendFun_inner]
        exact b₁.orthonormal.2 fun h ↦ hij (congrArg Sum.inl h)
      · exact hinner₁₂ (b₁ l₁) (b₂ l₂)
      · rw [← inner_conj_symm]; simp only [v, Sum.elim_inl, Sum.elim_inr, hinner₁₂, map_zero]
      · simp only [v, Sum.elim_inr, e₂, l2ZeroExtendFun_inner]
        exact b₂.orthonormal.2 fun h ↦ hij (congrArg Sum.inr h)
  have hcl : (⊤ : Submodule ℂ (Lp ℂ 2 (volume.restrict Ω))) ≤
      (Submodule.span ℂ (Set.range v)).topologicalClosure := by
    rw [Submodule.topologicalClosure_eq_top_iff.mpr ((Submodule.eq_bot_iff _).mpr fun f hf ↦ ?_)]
    have hae₁ := ae_zero_on_subset_of_orthogonal_zeroExtend_basis
      (Ω := Ω) hopen₁.measurableSet subset_union_left b₁ f fun l ↦
      (Submodule.mem_orthogonal _ _).mp hf _ (Submodule.subset_span ⟨Sum.inl l, rfl⟩)
    have hae₂ := ae_zero_on_subset_of_orthogonal_zeroExtend_basis
      (Ω := Ω) hopen₂.measurableSet subset_union_right b₂ f fun l ↦
      (Submodule.mem_orthogonal _ _).mp hf _ (Submodule.subset_span ⟨Sum.inr l, rfl⟩)
    refine Lp.ext ?_
    have hunion : ∀ᵐ x ∂volume.restrict Ω, (f : _ → ℂ) x = 0 :=
      (ae_restrict_union_iff Ω₁ Ω₂ (p := fun x ↦ (f : _ → ℂ) x = 0)).mpr ⟨hae₁, hae₂⟩
    filter_upwards [hunion, Lp.coeFn_zero ℂ 2 (volume.restrict Ω)] with x hx hz
    rw [hx, hz, Pi.zero_apply]
  let b := HilbertBasis.mk horth hcl
  let ev (j : Fin d) : Λ₁ ⊕ Λ₂ → ℝ := Sum.elim (fun l ↦ l.1 j) (fun l ↦ l.1 j)
  let H (j : Fin d) : Lp ℂ 2 (volume.restrict Ω) →ₗ.[ℂ] Lp ℂ 2 (volume.restrict Ω) :=
    LinearPMap.unitaryConj b.repr.symm (lpDiagonalOp fun i ↦ (ev j i : ℂ))
  rw [hasMomentumExtensionProperty_def]
  refine ⟨H, (isCommutingMomentumExtension_def Ω H).mpr
    ⟨fun j ↦ isSelfAdjoint_unitaryConj_lpDiagonalOp_ofReal (ev j) b.repr.symm,
     fun j ↦ ?_, fun j k ↦ stronglyCommute_unitaryConj_lpDiagonalOp b (ev j) (ev k)⟩⟩
  have hcore_inner (u : (coreMomentumOp Ω j).domain) (i : Λ₁ ⊕ Λ₂) :
      b.repr (coreMomentumOp Ω j u) i = (ev j i : ℂ) * b.repr (u : _) i := by
    rw [HilbertBasis.repr_apply_apply, HilbertBasis.repr_apply_apply,
      congrFun (HilbertBasis.coe_mk horth hcl) i]
    rcases i with l | l
    · simp only [v, Sum.elim_inl, ev, hb₁ l, e₁,
        l2ZeroExtendFun_smul hopen₁.measurableSet hopen.measurableSet subset_union_left,
        inner_smul_left]
      rw [inner_l2ZeroExtendFun_posExpCharLp_coreMomentumOp hopen₁ hopen₂ hdisj hΛ₁.volume_lt_top
        l.1 j u]; ring
    · simp only [v, Sum.elim_inr, ev, hb₂ l, e₂,
        l2ZeroExtendFun_smul hopen₂.measurableSet hopen.measurableSet subset_union_right,
        inner_smul_left]
      have hcomm : ∀ {A B : Set (EuclideanSpace ℝ (Fin d))} (hAB : A = B)
          (hsubA : Ω₂ ⊆ A) (hsubB : Ω₂ ⊆ B) (uA : (coreMomentumOp A j).domain)
          (uB : (coreMomentumOp B j).domain),
          (hAB ▸ uA = uB) →
          ⟪l2ZeroExtendFun (Ω := B) hopen₂.measurableSet hsubB (posExpCharLp Ω₂ l.1),
              coreMomentumOp B j uB⟫_ℂ =
            (l.1 j : ℂ) * ⟪l2ZeroExtendFun (Ω := B) hopen₂.measurableSet hsubB
              (posExpCharLp Ω₂ l.1), (uB : _)⟫_ℂ →
          ⟪l2ZeroExtendFun (Ω := A) hopen₂.measurableSet hsubA (posExpCharLp Ω₂ l.1),
              coreMomentumOp A j uA⟫_ℂ =
            (l.1 j : ℂ) * ⟪l2ZeroExtendFun (Ω := A) hopen₂.measurableSet hsubA
              (posExpCharLp Ω₂ l.1), (uA : _)⟫_ℂ := by
        rintro A _ rfl _ _ uA _ rfl h; exact h
      have heq := hcomm (union_comm Ω₁ Ω₂) subset_union_right subset_union_left u
        (union_comm Ω₁ Ω₂ ▸ u) rfl
        (inner_l2ZeroExtendFun_posExpCharLp_coreMomentumOp hopen₂ hopen₁ hdisj.symm
          hΛ₂.volume_lt_top l.1 j (union_comm Ω₁ Ω₂ ▸ u))
      rw [heq]; ring
  refine ⟨fun u hu ↦ ?_, fun u w huw ↦ ?_⟩
  · rw [LinearPMap.mem_unitaryConj_domain_iff, LinearIsometryEquiv.symm_symm,
      lpDiagonalOp_domain, mem_lpDiagonalOpDomain_iff]
    rw [show (fun i : Λ₁ ⊕ Λ₂ ↦ (ev j i : ℂ) * b.repr u i) =
        b.repr (coreMomentumOp Ω j ⟨u, hu⟩) from funext fun i ↦ (hcore_inner ⟨u, hu⟩ i).symm]
    exact lp.memℓp _
  · apply b.repr.injective; ext i
    exact (hcore_inner u i).trans <| huw ▸ (unitaryConj_lpDiagonalOp_apply_repr b (ev j) w i).symm

/-- The disconnected open set $(0, 1) \cup (2, 4) \subset \mathbb{R}^1$ satisfies
`HasMomentumExtensionProperty` (via independent periodic Fourier bases on $(0, 1)$ and $(2, 4)$),
even though it is not a spectral set. -/
theorem hasMomentumExtensionProperty_disconnectedOpenSlab :
    HasMomentumExtensionProperty disconnectedOpenSlab := by
  let Ω₁ : Set (EuclideanSpace ℝ (Fin 1)) := {x | x 0 ∈ Ioo (0 : ℝ) 1}
  let Ω₂ : Set (EuclideanSpace ℝ (Fin 1)) := {x | x 0 ∈ Ioo (2 : ℝ) 4}
  have hopen₁ : IsOpen Ω₁ := isOpen_Ioo.preimage (PiLp.continuous_apply 2 _ 0)
  have hopen₂ : IsOpen Ω₂ := isOpen_Ioo.preimage (PiLp.continuous_apply 2 _ 0)
  have hdisj : Disjoint Ω₁ Ω₂ := Set.disjoint_left.mpr fun x h1 h2 ↦ by linarith [h1.2, h2.1]
  have hspec₁ : IsSpectralSet Ω₁ := by
    refine (isSpectralSet_unitCubeIco 1).congr_ae hopen₁.measurableSet ?_
    have hnull : volume {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ ({0} : Set ℝ)} = 0 := by
      rw [volume_euc1_preimage _ (by simp)]; exact Set.Finite.measure_zero (by simp) _
    refine MeasureTheory.ae_eq_set.mpr ⟨measure_mono_null (fun x hx ↦ ?_) hnull,
      measure_mono_null (fun x hx ↦ ?_) hnull⟩
    · have h0 : x 0 ∈ Ico (0 : ℝ) 1 := hx.1 0
      by_cases h : x 0 = 0
      · exact h
      · exact False.elim (hx.2 ⟨lt_of_le_of_ne h0.1 (Ne.symm h), h0.2⟩)
    · exact False.elim (hx.2 fun i ↦ by fin_cases i; exact ⟨hx.1.1.le, hx.1.2⟩)
  have hspec₂ : IsSpectralSet Ω₂ := by
    let e0 : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single (0 : Fin 1) (1 : ℝ)
    have htrans : ((2 : ℝ) • e0) +ᵥ ((2 : ℝ) • Ω₁) = Ω₂ := by
      ext x
      rw [Set.mem_vadd_set_iff_neg_vadd_mem,
        Set.mem_smul_set_iff_inv_smul_mem₀ (two_ne_zero : (2 : ℝ) ≠ 0)]
      change (2 : ℝ)⁻¹ * (-(2 * e0 0) + x 0) ∈ Ioo (0 : ℝ) 1 ↔ x 0 ∈ Ioo (2 : ℝ) 4
      have he0 : e0 0 = 1 := by simp [e0, EuclideanSpace.single]
      rw [he0]; constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
    rw [← htrans]; exact (hspec₁.smul two_ne_zero).vadd _
  obtain ⟨Λ₁, hΛ₁⟩ := exists_hasLebesgueSpectrum_iff_isSpectralSet.mpr hspec₁
  obtain ⟨Λ₂, hΛ₂⟩ := exists_hasLebesgueSpectrum_iff_isSpectralSet.mpr hspec₂
  exact hasMomentumExtensionProperty_union_of_hasLebesgueSpectrum hopen₁ hopen₂ hdisj hΛ₁ hΛ₂

private lemma volume_disconnectedOpenSlab : volume disconnectedOpenSlab = 3 := by
  have hdisj : Disjoint (Ioo (0 : ℝ) 1) (Ioo 2 4) :=
    Set.disjoint_left.mpr fun x h1 h2 ↦ by linarith [h1.2, h2.1]
  change volume {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Ioo (0 : ℝ) 1 ∪ Ioo (2 : ℝ) 4} = 3
  rw [volume_euc1_preimage _ (measurableSet_Ioo.union measurableSet_Ioo),
    measure_union hdisj measurableSet_Ioo, Real.volume_Ioo, Real.volume_Ioo]
  norm_num

/-- Sharpness of connectedness in the Fuglede–Jorgensen–Pedersen theorem: there exists an open set
$\Omega \subseteq \mathbb{R}^1$ with $0 < \mathrm{vol}(\Omega) < \infty$ satisfying
`HasMomentumExtensionProperty` that is not a spectral set. -/
theorem exists_isOpen_hasMomentumExtensionProperty_not_isSpectralSet :
    ∃ Ω : Set (EuclideanSpace ℝ (Fin 1)),
      IsOpen Ω ∧ 0 < volume Ω ∧ volume Ω < ⊤ ∧
        HasMomentumExtensionProperty Ω ∧ ¬ IsSpectralSet Ω :=
  ⟨disconnectedOpenSlab, isOpen_disconnectedOpenSlab,
    by rw [volume_disconnectedOpenSlab]; norm_num,
    by rw [volume_disconnectedOpenSlab]; norm_num,
    hasMomentumExtensionProperty_disconnectedOpenSlab,
    not_isSpectralSet_disconnectedOpenSlab⟩

/-- Without the connectedness hypothesis, `HasMomentumExtensionProperty Ω` does not imply
`IsSpectralSet Ω` for open subsets of positive finite volume. -/
theorem not_forall_isOpen_isSpectralSet_of_hasMomentumExtensionProperty :
    ¬ ∀ Ω : Set (EuclideanSpace ℝ (Fin 1)),
        IsOpen Ω → 0 < volume Ω → volume Ω < ⊤ →
          HasMomentumExtensionProperty Ω → IsSpectralSet Ω := fun h ↦ by
  obtain ⟨Ω, hopen, hpos, hfin, hmep, hns⟩ :=
    exists_isOpen_hasMomentumExtensionProperty_not_isSpectralSet
  exact hns (h Ω hopen hpos hfin hmep)

/-- There exists a disconnected open set $\Omega \subseteq \mathbb{R}^1$ of positive finite volume
satisfying `HasMomentumExtensionProperty` that is not a translational tile. -/
theorem exists_isOpen_hasMomentumExtensionProperty_not_isTranslationalTile :
    ∃ Ω : Set (EuclideanSpace ℝ (Fin 1)),
      IsOpen Ω ∧ 0 < volume Ω ∧ volume Ω < ⊤ ∧
        HasMomentumExtensionProperty Ω ∧ ¬ IsTranslationalTile Ω :=
  ⟨disconnectedOpenSlab, isOpen_disconnectedOpenSlab,
    by rw [volume_disconnectedOpenSlab]; norm_num,
    by rw [volume_disconnectedOpenSlab]; norm_num,
    hasMomentumExtensionProperty_disconnectedOpenSlab,
    not_isTranslationalTile_disconnectedOpenSlab⟩

/-- **Conditional Fuglede bridge**: under `FugledeConjecture d`, a connected open set
$\Omega \subseteq \mathbb{R}^d$ with $0 < \mathrm{vol}(\Omega) < \infty$ satisfies the momentum
extension property if and only if $\Omega$ is a translational tile. -/
theorem hasMomentumExtensionProperty_iff_isTranslationalTile_of_fugledeConjecture {d : ℕ}
    (hFC : FugledeConjecture d) {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hopen : IsOpen Ω) (hconn : IsConnected Ω) (hpos : 0 < volume Ω) (hfin : volume Ω < ⊤) :
    HasMomentumExtensionProperty Ω ↔ IsTranslationalTile Ω :=
  (hasMomentumExtensionProperty_iff_isSpectralSet_of_isConnected hopen hconn hpos hfin).trans
    (isSpectralSet_iff_isTranslationalTile_of_fugledeConjecture hFC Ω)

/-- Unconditional $d = 0$ case of the momentum-extension / translational-tiling equivalence. -/
theorem hasMomentumExtensionProperty_iff_isTranslationalTile_zero
    {Ω : Set (EuclideanSpace ℝ (Fin 0))} (hopen : IsOpen Ω) (hconn : IsConnected Ω)
    (hpos : 0 < volume Ω) (hfin : volume Ω < ⊤) :
    HasMomentumExtensionProperty Ω ↔ IsTranslationalTile Ω :=
  hasMomentumExtensionProperty_iff_isTranslationalTile_of_fugledeConjecture fugledeConjecture_zero
    hopen hconn hpos hfin

end DisconnectedCounterexampleAndBridge

end MeasureTheory
