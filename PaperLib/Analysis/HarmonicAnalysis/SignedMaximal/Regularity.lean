module

public import PaperLib.Analysis.BoundedVariation.EssentialVariation.WholeLine
public import PaperLib.Analysis.HarmonicAnalysis.SignedMaximal.Basic
public import Mathlib.Basic.Real.Sign

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Sobolev.WeakDeriv.Interval
import TauCeti.Analysis.Sobolev.WeakDeriv.Lipschitz

/-!
# Endpoint Variation Bounds and Derivative Oscillation Contraction

Endpoint $p = 1$ total-variation bound for $|f|$ on $C^1_0(\mathbb{R})$ together with global
Lipschitz regularity, weak differentiability, almost-everywhere derivative sandwiching, and
$q = \infty$ derivative-oscillation contraction for `PaperLib.MeasureTheory.signedMaximal1D` and
`PaperLib.MeasureTheory.centeredSignedMaximal1D` on `ℝ`.

## Main results

* `PaperLib.MeasureTheory.locallyLipschitz_abs_of_contDiff_one`,
  `PaperLib.MeasureTheory.hasWeakLineDerivOn_abs_of_contDiff_one`,
  `PaperLib.MeasureTheory.totalVariationOn_sign_mul_deriv_le_two_mul`,
  `PaperLib.MeasureTheory.toReal_totalVariationOn_sign_mul_deriv_le_two_mul`: local Lipschitz
  continuity and weak differentiability of $|f|$, and the endpoint $p = 1$ variation bound
  $\mathrm{TV}(|f|') \le 2\,\mathrm{TV}(f')$ on $C^1_0(\mathbb{R})$.
* `PaperLib.MeasureTheory.lipschitzWith_signedMaximal1D`,
  `PaperLib.MeasureTheory.lipschitzWith_centeredSignedMaximal1D`,
  `PaperLib.MeasureTheory.hasWeakLineDerivOn_signedMaximal1D`,
  `PaperLib.MeasureTheory.hasWeakLineDerivOn_centeredSignedMaximal1D`,
  `PaperLib.MeasureTheory.ae_deriv_signedMaximal1D_mem_Icc_essInf_essSup`,
  `PaperLib.MeasureTheory.ae_deriv_centeredSignedMaximal1D_mem_Icc_essInf_essSup`: global Lipschitz
  regularity, weak differentiability, and almost-everywhere derivative sandwiching between
  $\mathrm{ess\,inf}\, f'$ and $\mathrm{ess\,sup}\, f'$.
* `PaperLib.MeasureTheory.eApproxOscOn_deriv_signedMaximal1D_le`,
  `PaperLib.MeasureTheory.approxOscOn_deriv_signedMaximal1D_le`,
  `PaperLib.MeasureTheory.eApproxOscOn_deriv_centeredSignedMaximal1D_le`,
  `PaperLib.MeasureTheory.approxOscOn_deriv_centeredSignedMaximal1D_le`: endpoint $q = \infty$
  approximate oscillation contraction for both uncentered and centered signed maximal operators.

## References

* J. Kinnunen, *The Hardy–Littlewood maximal function of a Sobolev function*, Israel J. Math.
  **100** (1997), 117–124, `doi:10.1007/bf02773636`.
* H. Tanaka, *A remark on the derivative of the one-dimensional Hardy–Littlewood maximal function*,
  Bull. Austral. Math. Soc. **65** (2002), 253–258, `doi:10.1017/s0004972700020293`.
* J. M. Aldaz and J. Pérez Lázaro, *Functions of bounded variation, the derivative of the one
  dimensional maximal function, and applications to inequalities*, Trans. Amer. Math. Soc. **359**
  (2006), 2443–2461, `doi:10.1090/s0002-9947-06-04347-9`.
* O. Kurka, *On the variation of the Hardy–Littlewood maximal function*, Ann. Acad. Sci. Fenn. Math.
  **40** (2015), 109–133, `doi:10.5186/aasfm.2015.4003`.
* D. J. H. Garling, *Inequalities: A Journey into Linear Analysis*, Cambridge University Press,
  2007, `doi:10.1017/cbo9780511755217`.
-/

public section

open Set Filter Topology MeasureTheory TauCeti
open scoped ContDiff ENNReal NNReal Distributions

namespace PaperLib.MeasureTheory

/-! ### Part 1: Endpoint `p = 1` variation bound for `|f|` on `C¹₀(ℝ)` -/

section AbsWeakDerivVariation

private lemma deriv_eq_zero_of_apply_eq_zero_of_isApproxContinuousAt {f : ℝ → ℝ}
    (hf : ContDiff ℝ 1 f) {x : ℝ} (hfx0 : f x = 0)
    (hac : IsApproxContinuousAt (fun z ↦ Real.sign (f z) * deriv f z) x) : deriv f x = 0 := by
  by_contra hne; let η : ℝ := |deriv f x| / 2; have hη : 0 < η := half_pos (abs_pos.mpr hne)
  obtain ⟨δ, hδ_pos, hδ⟩ :=
    Metric.continuousAt_iff.mp (hf.continuous_deriv le_rfl).continuousAt η hη
  have hbad : (1 / 2 : ℝ≥0∞) ≤ 0 := ge_of_tendsto ((hasApproxTendstoAt_iff.mp
    (isApproxContinuousAt_iff.mp hac)) (Ioo (-η / 2) (η / 2))
    (by rw [hfx0, Real.sign_zero, zero_mul]; exact Ioo_mem_nhds (by linarith) (by linarith))) <| by
    filter_upwards [Ioo_mem_nhdsGT (half_pos hδ_pos)] with r hr
    have hcov : Ioc x (x + r) ⊆
        {z | Real.sign (f z) * deriv f z ∉ Ioo (-η / 2) (η / 2)} ∩ Metric.closedBall x r :=
      fun z hz ↦ by
        have hd : ∀ t ∈ Icc x z, |deriv f t - deriv f x| < η := fun t ht ↦ by
          simpa [Real.dist_eq] using hδ (show dist t x < δ by
            rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht.1)]; linarith [ht.2, hz.2, hr.2])
        obtain ⟨ξ, hξ, hξ_eq⟩ := exists_hasDerivAt_eq_slope f (deriv f) hz.1
          hf.continuous.continuousOn fun t _ ↦ (hf.differentiable one_ne_zero t).hasDerivAt
        have hfz : f z ≠ 0 := fun h0 ↦ by
          have := hd ξ ⟨hξ.1.le, hξ.2.le⟩; rw [hfx0, h0, sub_zero, zero_div] at hξ_eq
          rw [hξ_eq, zero_sub, abs_neg] at this; dsimp [η] at this; linarith [abs_pos.mpr hne]
        have hs1 : |Real.sign (f z)| = 1 := by
          rcases hfz.lt_or_gt with h | h <;>
            [rw [Real.sign_of_neg h]; rw [Real.sign_of_pos h]] <;> norm_num
        have hgz : η < |Real.sign (f z) * deriv f z| := by
          have hdz := hd z ⟨hz.1.le, le_rfl⟩; dsimp [η] at hdz ⊢; rw [abs_mul, hs1, one_mul]
          linarith [abs_sub_abs_le_abs_sub (deriv f x) (deriv f z),
            abs_sub_comm (deriv f z) (deriv f x)]
        exact ⟨fun hm ↦ by linarith [abs_lt.mpr ⟨by linarith [hm.1], hm.2⟩], by
          rw [Metric.mem_closedBall, Real.dist_eq, abs_of_pos (sub_pos.mpr hz.1)]; linarith [hz.2]⟩
    have hvol := (by rw [Real.volume_Ioc, add_sub_cancel_left] :
        ENNReal.ofReal r = volume (Ioc x (x + r))) ▸ measure_mono hcov
    rw [Real.volume_closedBall]
    refine (?_ : (1 / 2 : ℝ≥0∞) = ENNReal.ofReal r / ENNReal.ofReal (2 * r)).trans_le
      (ENNReal.div_le_div_right hvol _)
    rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
    nth_rw 1 [← one_mul (ENNReal.ofReal r)]
    rw [ENNReal.mul_div_mul_right 1 2 (ENNReal.ofReal_pos.mpr hr.1).ne' ENNReal.ofReal_ne_top]
  norm_num at hbad

private lemma sum_run_le_var {f : ℝ → ℝ} {A B : ℝ} (hbv : BoundedVariationOn (deriv f) (Icc A B))
    {m : ℕ} {u : ℕ → ℝ} (hu_mono : ∀ ⦃i j : ℕ⦄, i ≤ j → j ≤ m → u i ≤ u j) (hA : A ≤ u 0)
    (hB : u m ≤ B) (hu_good : ∀ k ≤ m,
      (0 ≤ f (u k) → Real.sign (f (u k)) * deriv f (u k) = deriv f (u k)) ∧
      (f (u k) ≤ 0 → Real.sign (f (u k)) * deriv f (u k) = -deriv f (u k)))
    {k₁ k₂ : ℕ} (hk₁₂ : k₁ ≤ k₂) (hk₂m : k₂ ≤ m)
    (hrun : (∀ k, k₁ ≤ k → k ≤ k₂ → 0 ≤ f (u k)) ∨ (∀ k, k₁ ≤ k → k ≤ k₂ → f (u k) ≤ 0)) :
    (∑ i ∈ Finset.Ico k₁ k₂, |Real.sign (f (u (i + 1))) * deriv f (u (i + 1)) -
        Real.sign (f (u i)) * deriv f (u i)|) ≤
      (eVariationOn (deriv f) (Icc (u k₁) (u k₂))).toReal := by
  let w : ℕ → ℝ := fun j ↦ u (min (k₁ + j) k₂)
  rw [Finset.sum_congr rfl (g := fun i ↦ |deriv f (u (i + 1)) - deriv f (u i)|) fun i hi ↦ by
    obtain ⟨hi1, hi2⟩ := Finset.mem_Ico.mp hi; rcases hrun with hp | hn
    · rw [(hu_good (i + 1) (by omega)).1 (hp _ (by omega) (by omega)),
        (hu_good i (by omega)).1 (hp _ hi1 (by omega))]
    · rw [(hu_good (i + 1) (by omega)).2 (hn _ (by omega) (by omega)),
        (hu_good i (by omega)).2 (hn _ hi1 (by omega)), neg_sub_neg, abs_sub_comm],
    Finset.sum_Ico_eq_sum_range, Finset.sum_congr rfl fun j hj ↦ by
      have := Finset.mem_range.mp hj
      change |deriv f (u (k₁ + (j + 1))) - deriv f (u (k₁ + j))| =
        |deriv f (w (j + 1)) - deriv f (w j)|
      dsimp only [w]; rw [min_eq_left (by omega), min_eq_left (by omega)]]
  have htr := ENNReal.toReal_mono (ne_top_of_le_ne_top hbv (eVariationOn.mono _ (Icc_subset_Icc
    (hA.trans (hu_mono (Nat.zero_le k₁) (hk₁₂.trans hk₂m))) ((hu_mono hk₂m le_rfl).trans hB))))
    (show ENNReal.ofReal (∑ j ∈ Finset.range (k₂ - k₁), |deriv f (w (j + 1)) - deriv f (w j)|) ≤
        eVariationOn (deriv f) (Icc (u k₁) (u k₂)) by
      rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ abs_nonneg _),
        Finset.sum_congr rfl fun _ _ ↦ by rw [← Real.dist_eq, ← edist_dist]]
      exact eVariationOn.sum_le (fun _ _ hj ↦
        hu_mono (min_le_min_right k₂ (Nat.add_le_add_left hj k₁)) ((min_le_right _ _).trans hk₂m))
        fun j ↦ ⟨hu_mono (le_min (Nat.le_add_right k₁ j) hk₁₂) ((min_le_right _ _).trans hk₂m),
          hu_mono (min_le_right _ _) hk₂m⟩)
  rwa [ENNReal.toReal_ofReal (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)] at htr

private lemma eVar_Icc_add {h : ℝ → ℝ} {A B a b c : ℝ} (hbv : BoundedVariationOn h (Icc A B))
    (ha : A ≤ a) (hab : a ≤ b) (hbc : b ≤ c) (hc : c ≤ B) :
    (eVariationOn h (Icc a b)).toReal + (eVariationOn h (Icc b c)).toReal =
      (eVariationOn h (Icc a c)).toReal := by
  have heq := eVariationOn.Icc_add_Icc h (s := univ) hab hbc trivial; simp only [univ_inter] at heq
  have hfin := ne_top_of_le_ne_top hbv (eVariationOn.mono _ (Icc_subset_Icc ha hc))
  rw [← ENNReal.toReal_add
    (ne_top_of_le_ne_top hfin (eVariationOn.mono _ (Icc_subset_Icc_right hbc)))
    (ne_top_of_le_ne_top hfin (eVariationOn.mono _ (Icc_subset_Icc_left hab))), heq]

private lemma abs_sub_le_eVar {h : ℝ → ℝ} {A B a b : ℝ} (hbv : BoundedVariationOn h (Icc A B))
    (ha : A ≤ a) (hab : a ≤ b) (hb : b ≤ B) : |h b - h a| ≤ (eVariationOn h (Icc a b)).toReal := by
  have htr := ENNReal.toReal_mono (ne_top_of_le_ne_top hbv (eVariationOn.mono _
    (Icc_subset_Icc ha hb))) (eVariationOn.edist_le h ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩)
  rwa [edist_dist, Real.dist_eq, abs_sub_comm, ENNReal.toReal_ofReal (abs_nonneg _)] at htr

private lemma sum_sign_deriv_le_two_var : ∀ (m : ℕ) {f : ℝ → ℝ}, ContDiff ℝ 1 f → ∀ {A B : ℝ},
    BoundedVariationOn (deriv f) (Icc A B) → ∀ {u : ℕ → ℝ},
    (∀ ⦃i j : ℕ⦄, i ≤ j → j ≤ m → u i ≤ u j) → A ≤ u 0 → u m ≤ B → (∀ k ≤ m,
      (0 ≤ f (u k) → Real.sign (f (u k)) * deriv f (u k) = deriv f (u k)) ∧
      (f (u k) ≤ 0 → Real.sign (f (u k)) * deriv f (u k) = -deriv f (u k))) →
    (∑ i ∈ Finset.range m, |Real.sign (f (u (i + 1))) * deriv f (u (i + 1)) -
        Real.sign (f (u i)) * deriv f (u i)|) ≤
      (eVariationOn (deriv f) (Icc A (u 0))).toReal +
        2 * (eVariationOn (deriv f) (Icc (u 0) (u m))).toReal +
        (eVariationOn (deriv f) (Icc (u m) B)).toReal + |deriv f A| + |deriv f B| := by
  intro m; induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro f hf A B hbv u hu_mono hA hB hu_good
    let g := fun z ↦ Real.sign (f z) * deriv f z
    let V := fun a b ↦ (eVariationOn (deriv f) (Icc a b)).toReal
    have hVnn : ∀ a b, 0 ≤ V a b := fun _ _ ↦ ENNReal.toReal_nonneg
    have habs_g : ∀ k ≤ m, |g (u k)| ≤ |deriv f (u k)| := fun k hk ↦ by
      rcases le_total 0 (f (u k)) with h | h <;> dsimp [g] <;>
        [rw [(hu_good k hk).1 h]; rw [(hu_good k hk).2 h, abs_neg]]
    by_cases hno : (∀ k ≤ m, 0 ≤ f (u k)) ∨ (∀ k ≤ m, f (u k) ≤ 0)
    · have h1 := sum_run_le_var hbv hu_mono hA hB hu_good (Nat.zero_le m) le_rfl
        (hno.imp (fun h k _ hk ↦ h k hk) (fun h k _ hk ↦ h k hk))
      rw [← Finset.range_eq_Ico] at h1
      linarith [hVnn A (u 0), hVnn (u 0) (u m), hVnn (u m) B, abs_nonneg (deriv f A),
        abs_nonneg (deriv f B)]
    · push Not at hno; obtain ⟨⟨k_neg, hk_neg_le, hk_neg⟩, ⟨k_pos, hk_pos_le, hk_pos⟩⟩ := hno
      by_cases halt : ∃ i₀ i₁ i₂ : ℕ, i₀ < i₁ ∧ i₁ < i₂ ∧ i₂ ≤ m ∧
          ((0 < f (u i₀) ∧ f (u i₁) < 0 ∧ 0 < f (u i₂)) ∨
            (f (u i₀) < 0 ∧ 0 < f (u i₁) ∧ f (u i₂) < 0))
      · obtain ⟨i₀, i₁, i₂, hi₀₁, hi₁₂, hi₂m, hsigns⟩ := halt
        have hrolle : ∀ {h : ℝ → ℝ}, ContDiff ℝ 1 h → 0 < h (u i₀) → h (u i₁) < 0 → 0 < h (u i₂) →
            ∃ c ∈ Ioo (u i₀) (u i₂), deriv h c = 0 := fun {h} hh ha hb hc ↦ by
          obtain ⟨z₁, hz₁, hz₁0⟩ := intermediate_value_Icc' (hu_mono hi₀₁.le (by omega))
            hh.continuous.continuousOn ⟨hb.le, ha.le⟩
          obtain ⟨z₂, hz₂, hz₂0⟩ := intermediate_value_Icc (hu_mono hi₁₂.le hi₂m)
            hh.continuous.continuousOn ⟨hb.le, hc.le⟩
          obtain ⟨c, hcI, hc0⟩ := exists_deriv_eq_zero ((lt_of_le_of_ne hz₁.2 fun e ↦
            hb.ne (e ▸ hz₁0)).trans_le hz₂.1) hh.continuous.continuousOn (hz₁0.trans hz₂0.symm)
          exact ⟨c, ⟨(lt_of_le_of_ne hz₁.1 fun e ↦ ha.ne' (e ▸ hz₁0)).trans hcI.1,
            hcI.2.trans (lt_of_le_of_ne hz₂.2 fun e ↦ hc.ne' (e ▸ hz₂0))⟩, hc0⟩
        obtain ⟨c_mid, hc_Ioo, hc_d0⟩ : ∃ c ∈ Ioo (u i₀) (u i₂), deriv f c = 0 := by
          rcases hsigns with ⟨hp0, hn1, hp2⟩ | ⟨hn0, hp1, hn2⟩
          · exact hrolle hf hp0 hn1 hp2
          · obtain ⟨c, hc, h0⟩ :=
              hrolle hf.neg (neg_pos.mpr hn0) (neg_lt_zero.mpr hp1) (neg_pos.mpr hn2)
            exact ⟨c, hc, neg_eq_zero.mp (deriv.neg (f := f) (x := c) ▸ h0)⟩
        have hu0_c := (hu_mono (Nat.zero_le i₀) (by omega)).trans_lt hc_Ioo.1
        have hc_um := hc_Ioo.2.trans_le (hu_mono hi₂m le_rfl)
        let S_r := (Finset.range m).filter fun j ↦ u j ≤ c_mid
        have hSr_ne : S_r.Nonempty :=
          ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hu0_c.le⟩⟩
        let r := S_r.max' hSr_ne; have hr := Finset.mem_filter.mp (S_r.max'_mem hSr_ne)
        have hr_lt : r < m := Finset.mem_range.mp hr.1
        have hc_ur1 : c_mid ≤ u (r + 1) := by
          rcases Nat.lt_or_eq_of_le (Nat.succ_le_of_lt hr_lt) with h1 | h1
          · exact le_of_not_gt fun hgt ↦ by
              have := S_r.le_max' (r + 1)
                (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr h1, hgt.le⟩); omega
          · rw [show r + 1 = m from h1]; exact hc_um.le
        have hih_L := ih r hr_lt hf (ne_top_of_le_ne_top hbv (eVariationOn.mono _
          (Icc_subset_Icc_right (hc_um.le.trans hB))))
          (fun _ _ hij hj ↦ hu_mono hij (hj.trans hr_lt.le)) hA hr.2
          fun k hk ↦ hu_good k (hk.trans hr_lt.le)
        let uR : ℕ → ℝ := fun j ↦ u (r + 1 + j)
        have huR_end : uR (m - 1 - r) = u m := by dsimp [uR]; congr 1; omega
        have hih_R := ih (m - 1 - r) (by omega) hf (ne_top_of_le_ne_top hbv (eVariationOn.mono _
          (Icc_subset_Icc_left (hA.trans hu0_c.le)))) (u := uR)
          (fun _ _ _ _ ↦ hu_mono (by omega) (by omega)) hc_ur1 (huR_end.symm ▸ hB)
          fun j _ ↦ hu_good (r + 1 + j) (by omega)
        rw [show uR 0 = u (r + 1) from rfl, huR_end, hc_d0, abs_zero, add_zero] at hih_R
        rw [hc_d0, abs_zero, add_zero] at hih_L
        have hu0_ur := hu_mono (Nat.zero_le r) hr_lt.le; have hur1_um := hu_mono hr_lt le_rfl
        have h1 : |g (u r)| ≤ V (u r) c_mid := (habs_g r hr_lt.le).trans <| by
          simpa [hc_d0] using abs_sub_le_eVar hbv (hA.trans hu0_ur) hr.2 (hc_um.le.trans hB)
        have h2 : |g (u (r + 1))| ≤ V c_mid (u (r + 1)) := (habs_g (r + 1) hr_lt).trans <| by
          simpa [hc_d0] using abs_sub_le_eVar hbv (hA.trans hu0_c.le) hc_ur1 (hur1_um.trans hB)
        have hsum : (∑ i ∈ Finset.range m, |g (u (i + 1)) - g (u i)|) =
            (∑ i ∈ Finset.range r, |g (u (i + 1)) - g (u i)|) + |g (u (r + 1)) - g (u r)| +
              ∑ j ∈ Finset.range (m - 1 - r), |g (uR (j + 1)) - g (uR j)| := by
          conv_lhs => rw [show m = r + 1 + (m - 1 - r) by omega,
            Finset.sum_range_add, Finset.sum_range_succ]
          exact congrArg (_ + ·) (Finset.sum_congr rfl fun j _ ↦ by
            dsimp only [uR]; rw [show r + 1 + j + 1 = r + 1 + (j + 1) by omega])
        have := eVar_Icc_add hbv hA hu0_ur hr.2 (hc_um.le.trans hB)
        have := eVar_Icc_add hbv hA (hu0_ur.trans hr.2) hc_ur1 (hur1_um.trans hB)
        have := eVar_Icc_add hbv hA (hu0_c.le.trans hc_ur1) hur1_um hB
        dsimp only [g, V] at hsum h1 h2; rw [hsum]; linarith [abs_sub (g (u (r + 1))) (g (u r))]
      · have hsplit : ∀ {i₀ kp : ℕ} {v : ℕ → ℝ}, v i₀ < 0 → (∀ k < i₀, v k = 0) → kp ≤ m →
            0 < v kp → (∀ i₁ i₂, i₀ < i₁ → i₁ < i₂ → i₂ ≤ m → ¬ (0 < v i₁ ∧ v i₂ < 0)) →
            ∃ p < m, (∀ k ≤ p, v k ≤ 0) ∧ (∀ k, p + 1 ≤ k → k ≤ m → 0 ≤ v k) :=
          fun {i₀ kp v} hvi₀ hzero hkp_le hkp hno ↦ by
            let S := (Finset.range (m + 1)).filter fun k ↦ 0 < v k
            have hSne : S.Nonempty :=
              ⟨kp, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hkp⟩⟩
            let q := S.min' hSne; have hq := Finset.mem_filter.mp (S.min'_mem hSne)
            have hq_le : q ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hq.1)
            have hi₀_q : i₀ < q := lt_of_not_ge fun hle ↦ by
              rcases hle.eq_or_lt with rfl | hlt <;> [linarith [hq.2]; linarith [hzero q hlt, hq.2]]
            refine ⟨q - 1, by omega, fun k hk ↦ le_of_not_gt fun h ↦ by
              have := S.min'_le k (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), h⟩)
              omega, fun k hk1 hk2 ↦ le_of_not_gt fun h ↦ ?_⟩
            rcases eq_or_lt_of_le (show q ≤ k by omega) with rfl | hqk <;>
              [linarith [hq.2]; exact hno q k hi₀_q hqk hk2 ⟨hq.2, h⟩]
        let S := (Finset.range (m + 1)).filter fun k ↦ f (u k) ≠ 0
        have hSne : S.Nonempty :=
          ⟨k_pos, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hk_pos.ne'⟩⟩
        let i₀ := S.min' hSne; have hi₀ := Finset.mem_filter.mp (S.min'_mem hSne)
        have hi₀_lt : i₀ < m + 1 := Finset.mem_range.mp hi₀.1
        have hzero : ∀ k < i₀, f (u k) = 0 := fun k hk ↦ by_contra fun hne ↦
          hk.not_ge (S.min'_le k (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hne⟩))
        obtain ⟨p, hp_lt, hruns⟩ : ∃ p < m,
            ((∀ k ≤ p, 0 ≤ f (u k)) ∧ (∀ k, p + 1 ≤ k → k ≤ m → f (u k) ≤ 0)) ∨
            ((∀ k ≤ p, f (u k) ≤ 0) ∧ (∀ k, p + 1 ≤ k → k ≤ m → 0 ≤ f (u k))) := by
          rcases hi₀.2.lt_or_gt with hneg | hpos
          · obtain ⟨p, hp, hle, hge⟩ := hsplit (v := fun k ↦ f (u k)) hneg hzero hk_pos_le hk_pos
              fun i₁ i₂ h1 h2 h3 ⟨hq, hk⟩ ↦ halt ⟨i₀, i₁, i₂, h1, h2, h3, Or.inr ⟨hneg, hq, hk⟩⟩
            exact ⟨p, hp, Or.inr ⟨hle, hge⟩⟩
          · obtain ⟨p, hp, hle, hge⟩ := hsplit (v := fun k ↦ -f (u k)) (neg_lt_zero.mpr hpos)
              (fun k hk ↦ neg_eq_zero.mpr (hzero k hk)) hk_neg_le (neg_pos.mpr hk_neg)
              fun i₁ i₂ h1 h2 h3 ⟨hq, hk⟩ ↦
                halt ⟨i₀, i₁, i₂, h1, h2, h3, Or.inl ⟨hpos, neg_pos.mp hq, neg_lt_zero.mp hk⟩⟩
            exact ⟨p, hp, Or.inl ⟨fun k hk ↦ neg_nonpos.mp (hle k hk),
              fun k h1 h2 ↦ neg_nonneg.mp (hge k h1 h2)⟩⟩
        have := sum_run_le_var hbv hu_mono hA hB hu_good (Nat.zero_le p) hp_lt.le
          (hruns.imp (fun h k _ hk ↦ h.1 k hk) (fun h k _ hk ↦ h.1 k hk))
        have := sum_run_le_var hbv hu_mono hA hB hu_good (Nat.succ_le_of_lt hp_lt) le_rfl
          (hruns.symm.imp (fun h k hk1 hk2 ↦ h.2 k hk1 hk2) (fun h k hk1 hk2 ↦ h.2 k hk1 hk2))
        have hu0_up := hu_mono (Nat.zero_le p) hp_lt.le
        have hup_up1 := hu_mono (Nat.le_succ p) hp_lt; have hup1_um := hu_mono hp_lt le_rfl
        have h1 : |g (u p)| ≤ V A (u 0) + V (u 0) (u p) + |deriv f A| := by
          have hd := abs_sub_le_eVar hbv le_rfl (hA.trans hu0_up) ((hup_up1.trans hup1_um).trans hB)
          rw [← eVar_Icc_add hbv le_rfl hA hu0_up ((hup_up1.trans hup1_um).trans hB)] at hd
          linarith [habs_g p hp_lt.le, abs_sub_abs_le_abs_sub (deriv f (u p)) (deriv f A)]
        have h2 : |g (u (p + 1))| ≤ V (u (p + 1)) (u m) + V (u m) B + |deriv f B| := by
          have hd := abs_sub_le_eVar hbv (hA.trans (hu0_up.trans hup_up1)) (hup1_um.trans hB) le_rfl
          rw [← eVar_Icc_add hbv (hA.trans (hu0_up.trans hup_up1)) hup1_um hB le_rfl] at hd
          linarith [habs_g (p + 1) hp_lt, abs_sub_abs_le_abs_sub (deriv f (u (p + 1))) (deriv f B),
            abs_sub_comm (deriv f (u (p + 1))) (deriv f B)]
        have hsum : (∑ i ∈ Finset.range m, |g (u (i + 1)) - g (u i)|) =
            (∑ i ∈ Finset.Ico 0 p, |g (u (i + 1)) - g (u i)|) + |g (u (p + 1)) - g (u p)| +
              ∑ i ∈ Finset.Ico (p + 1) m, |g (u (i + 1)) - g (u i)| := by
          rw [Finset.range_eq_Ico, ← Finset.sum_Ico_consecutive _ (Nat.zero_le (p + 1)) hp_lt,
            Finset.sum_Ico_succ_top (Nat.zero_le p)]
        have := eVar_Icc_add hbv hA hu0_up hup_up1 (hup1_um.trans hB)
        have := eVar_Icc_add hbv hA (hu0_up.trans hup_up1) hup1_um hB
        dsimp only [g, V] at hsum h1 h2; rw [hsum]
        linarith [abs_sub (g (u (p + 1))) (g (u p)), hVnn (u p) (u (p + 1))]

/-- Local Lipschitz continuity of `|f|` on `ℝ` for every $f \in C^1(\mathbb{R})$. -/
theorem locallyLipschitz_abs_of_contDiff_one {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) :
    LocallyLipschitz (fun x ↦ |f x|) := by
  intro x
  obtain ⟨C, s, hs, hCs⟩ := (hf.contDiffOn.locallyLipschitzOn convex_univ) (mem_univ x)
  rw [nhdsWithin_univ] at hs
  exact ⟨1 * C, s, hs, by simpa only [Function.comp_def, Real.norm_eq_abs] using
    (lipschitzWith_one_norm (E := ℝ)).comp_lipschitzOnWith hCs⟩

/-- Weak differentiability of `|f|` on `ℝ` for every $f \in C^1(\mathbb{R})$. -/
theorem hasWeakLineDerivOn_abs_of_contDiff_one {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) :
    HasWeakLineDerivOn volume ⊤ (fun x ↦ |f x|) (fun x ↦ Real.sign (f x) * deriv f x) 1 := by
  have hloc := (locallyLipschitz_abs_of_contDiff_one hf).locallyLipschitzOn
    (s := (⊤ : TopologicalSpace.Opens ℝ))
  have hweak := (hloc.hasWeakFDerivOn_fderiv (μ := volume)).hasWeakLineDerivOn 1 |>.congr_ae_deriv
    (Eventually.of_forall fun _ ↦ fderiv_apply_one_eq_deriv)
  have hd_eq : deriv (fun x ↦ |f x|) = fun x ↦ Real.sign (f x) * deriv f x := funext fun x ↦ by
    rcases lt_trichotomy (f x) 0 with hneg | h0 | hpos
    · rw [Real.sign_of_neg hneg, neg_one_mul]
      exact (((hf.differentiable one_ne_zero x).hasDerivAt.neg).congr_of_eventuallyEq <|
        ((hf.continuous.tendsto x).eventually (Iio_mem_nhds hneg)).mono fun _ ↦ abs_of_neg).deriv
    · rw [h0, Real.sign_zero, zero_mul]
      by_cases hdiff : DifferentiableAt ℝ (fun z ↦ |f z|) x
      · exact IsLocalMin.hasDerivAt_eq_zero
          (Eventually.of_forall fun _ ↦ by rw [h0, abs_zero]; exact abs_nonneg _) hdiff.hasDerivAt
      · exact deriv_zero_of_not_differentiableAt hdiff
    · rw [Real.sign_of_pos hpos, one_mul]
      exact ((hf.differentiable one_ne_zero x).hasDerivAt.congr_of_eventuallyEq <|
        ((hf.continuous.tendsto x).eventually (Ioi_mem_nhds hpos)).mono fun _ ↦ abs_of_pos).deriv
  rwa [hd_eq] at hweak

/-- Endpoint $p = 1$ variation bound for $|f|$ on $C^1_0(\mathbb{R})$. -/
theorem totalVariationOn_sign_mul_deriv_le_two_mul {f : ℝ → ℝ}
    (hf : ContDiff ℝ 1 f) (hbot : Tendsto f atBot (𝓝 0)) (htop : Tendsto f atTop (𝓝 0)) :
    totalVariationOn volume ⊤ (fun x ↦ Real.sign (f x) * deriv f x) ≤
      2 * totalVariationOn volume ⊤ (deriv f) := by
  let g : ℝ → ℝ := fun x ↦ Real.sign (f x) * deriv f x
  rw [totalVariationOn_top_eq_eVariationOn_of_continuous (hf.continuous_deriv le_rfl)]
  by_cases hbv_top : eVariationOn (deriv f) univ = ⊤
  · rw [hbv_top, ENNReal.mul_top two_ne_zero]; exact le_top
  rw [totalVariationOn_top_eq_eVariationOn_approxContSet (locallyIntegrableOn_univ.mp
    (hasWeakLineDerivOn_abs_of_contDiff_one hf).locallyIntegrableOn_deriv), eVariationOn]
  refine iSup_le fun ⟨m, u, hu_mono, hu_mem⟩ ↦
    ENNReal.le_of_forall_pos_le_add fun (ε : NNReal) hε _ ↦ ?_
  have hε_pos : (0 : ℝ) < (ε : ℝ) := by exact_mod_cast hε
  have hex_left : ∀ {h : ℝ → ℝ}, ContDiff ℝ 1 h → Tendsto h atBot (𝓝 0) → ∀ c : ℝ,
      ∃ A < c, |deriv h A| ≤ (ε : ℝ) / 2 := fun {h} hh hlim c ↦ by
    obtain ⟨L₀, hL₀⟩ :=
      eventually_atBot.mp ((Metric.tendsto_nhds.mp hlim) ((ε : ℝ) / 4) (by positivity))
    let M : ℝ := min L₀ c - 2
    obtain ⟨A, hA_Ioo, hA_slope⟩ := exists_hasDerivAt_eq_slope h (deriv h) (by linarith : M < M + 1)
      hh.continuous.continuousOn fun t _ ↦ (hh.differentiable one_ne_zero t).hasDerivAt
    have hM1 : |h (M + 1)| < (ε : ℝ) / 4 := by
      simpa [Real.dist_eq] using hL₀ (M + 1) (by dsimp [M]; linarith [min_le_left L₀ c])
    have hM0 : |h M| < (ε : ℝ) / 4 := by
      simpa [Real.dist_eq] using hL₀ M (by dsimp [M]; linarith [min_le_left L₀ c])
    rw [show (M + 1) - M = 1 by ring, div_one] at hA_slope
    exact ⟨A, by dsimp [M] at hA_Ioo; linarith [hA_Ioo.2, min_le_right L₀ c],
      by rw [hA_slope]; linarith [abs_sub (h (M + 1)) (h M)]⟩
  obtain ⟨A, hA_lt, hA_d⟩ := hex_left hf hbot (u 0)
  obtain ⟨B', hB'_lt, hB'_d⟩ := hex_left (h := fun x ↦ f (-x))
    (hf.comp contDiff_neg) (htop.comp tendsto_neg_atBot_atTop) (-u m)
  rw [deriv_comp_neg, abs_neg] at hB'_d
  have hbv_AB : BoundedVariationOn (deriv f) (Icc A (-B')) :=
    ne_top_of_le_ne_top hbv_top (eVariationOn.mono _ (subset_univ _))
  have hu0_um := hu_mono (Nat.zero_le m)
  have hchain := sum_sign_deriv_le_two_var m hf hbv_AB (fun _ _ hij _ ↦ hu_mono hij)
    hA_lt.le (by linarith) fun k _ ↦ by
      have hac := (mem_approxContSet.mp (hu_mem k)).2
      refine ⟨fun hge ↦ ?_, fun hle ↦ ?_⟩
      · rcases hge.eq_or_lt with h0 | hp
        · rw [deriv_eq_zero_of_apply_eq_zero_of_isApproxContinuousAt hf h0.symm hac, mul_zero]
        · rw [Real.sign_of_pos hp, one_mul]
      · rcases hle.eq_or_lt with h0 | hn
        · rw [deriv_eq_zero_of_apply_eq_zero_of_isApproxContinuousAt hf h0 hac, mul_zero, neg_zero]
        · rw [Real.sign_of_neg hn, neg_one_mul]
  have hV_AB : (eVariationOn (deriv f) (Icc A (u 0))).toReal +
      (eVariationOn (deriv f) (Icc (u 0) (u m))).toReal +
      (eVariationOn (deriv f) (Icc (u m) (-B'))).toReal =
      (eVariationOn (deriv f) (Icc A (-B'))).toReal := by
    rw [add_assoc, eVar_Icc_add hbv_AB hA_lt.le hu0_um (by linarith) le_rfl,
      eVar_Icc_add hbv_AB le_rfl hA_lt.le (by linarith) le_rfl]
  have hV_AB_le := ENNReal.toReal_mono hbv_top
    (eVariationOn.mono (f := deriv f) (subset_univ (Icc A (-B'))))
  calc (∑ i ∈ Finset.range m, edist (g (u (i + 1))) (g (u i)))
      = ENNReal.ofReal (∑ i ∈ Finset.range m, |g (u (i + 1)) - g (u i)|) := by
        rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ abs_nonneg _)]
        exact Finset.sum_congr rfl fun _ _ ↦ by rw [edist_dist, Real.dist_eq]
    _ ≤ ENNReal.ofReal (2 * (eVariationOn (deriv f) univ).toReal + (ε : ℝ)) :=
        ENNReal.ofReal_le_ofReal (by
          linarith [ENNReal.toReal_nonneg (a := eVariationOn (deriv f) (Icc A (u 0))),
            ENNReal.toReal_nonneg (a := eVariationOn (deriv f) (Icc (u m) (-B')))])
    _ = 2 * eVariationOn (deriv f) univ + (ε : ℝ≥0∞) := by
        rw [ENNReal.ofReal_add (by positivity) hε_pos.le, ENNReal.ofReal_mul (by norm_num),
          ENNReal.ofReal_ofNat, ENNReal.ofReal_toReal hbv_top, ENNReal.ofReal_coe_nnreal]

/-- Real-valued endpoint $p = 1$ variation bound for $|f|$ on $C^1_0(\mathbb{R})$. -/
theorem toReal_totalVariationOn_sign_mul_deriv_le_two_mul {f : ℝ → ℝ}
    (hf : ContDiff ℝ 1 f) (hbot : Tendsto f atBot (𝓝 0)) (htop : Tendsto f atTop (𝓝 0))
    (hfin : totalVariationOn volume ⊤ (deriv f) ≠ ⊤) :
    (totalVariationOn volume ⊤ (fun x ↦ Real.sign (f x) * deriv f x)).toReal ≤
      2 * (totalVariationOn volume ⊤ (deriv f)).toReal := by
  have h := ENNReal.toReal_mono (ENNReal.mul_ne_top (by norm_num) hfin)
    (totalVariationOn_sign_mul_deriv_le_two_mul hf hbot htop)
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofNat] at h

end AbsWeakDerivVariation

/-! ### Part 2: `q = ∞` derivative oscillation contraction for `M` and `Mᶜ` -/

section OscillationContraction

private lemma maximal_reg_bundle {Eop : (ℝ → ℝ) → ℝ → EReal} {Op : (ℝ → ℝ) → ℝ → ℝ}
    (hOp : ∀ u x, Op u x = (Eop u x).toReal)
    (hmono : ∀ {u v : ℝ → ℝ}, LocallyIntegrable u volume → LocallyIntegrable v volume →
      u ≤ᵐ[volume] v → ∀ x, Eop u x ≤ Eop v x)
    (hadd : ∀ {u : ℝ → ℝ}, LocallyIntegrable u volume → ∀ c x,
      Eop (fun t ↦ u t + c) x = Eop u x + (c : EReal))
    (hshift : ∀ (u : ℝ → ℝ) (c x : ℝ), Eop (fun t ↦ u (t + c)) x = Eop u (x + c))
    (hcongr : ∀ {u v : ℝ → ℝ}, u =ᵐ[volume] v → ∀ x, Eop u x = Eop v x)
    (hnbot : ∀ (u : ℝ → ℝ) (x : ℝ), Eop u x ≠ ⊥)
    {f f' : ℝ → ℝ} (hweak : TauCeti.HasWeakLineDerivOn volume ⊤ f f' 1)
    (hba : IsBoundedUnder (· ≤ ·) (ae volume) f') (hbb : IsBoundedUnder (· ≥ ·) (ae volume) f')
    (hfin : ∀ x, Eop f x ≠ ⊤) :
    LipschitzWith (max |essInf f' volume| |essSup f' volume|).toNNReal (Op f) ∧
      TauCeti.HasWeakLineDerivOn volume ⊤ (Op f) (deriv (Op f)) 1 ∧
      ∀ᵐ x ∂volume, essInf f' volume ≤ deriv (Op f) x ∧ deriv (Op f) x ≤ essSup f' volume := by
  let M : ℝ → ℝ := Op f
  obtain ⟨c, hc⟩ := hweak.exists_ae_eq_add_intervalIntegral_top 0
  let ft : ℝ → ℝ := fun t ↦ c + ∫ s in (0 : ℝ)..t, f' s
  have hf'_int : ∀ a b : ℝ, IntervalIntegrable f' volume a b := fun a b ↦
    ((locallyIntegrableOn_univ.mp hweak.locallyIntegrableOn_deriv).integrableOn_isCompact
      isCompact_uIcc).intervalIntegrable
  have hft_cont : Continuous ft :=
    continuous_const.add (intervalIntegral.continuous_primitive hf'_int 0)
  have hEq : ∀ z, Eop ft z = Eop f z := fun z ↦ hcongr hc.symm z
  have hsand : ∀ x h : ℝ, 0 < h → essInf f' volume * h ≤ M (x + h) - M x ∧
      M (x + h) - M x ≤ essSup f' volume * h := fun x h hh ↦ by
    have hft_diff : ∀ t : ℝ, essInf f' volume * h ≤ ft (t + h) - ft t ∧
        ft (t + h) - ft t ≤ essSup f' volume * h := fun t ↦ by
      rw [show ft (t + h) - ft t = ∫ s in t..(t + h), f' s by
        dsimp only [ft]
        rw [add_sub_add_left_eq_sub,
          intervalIntegral.integral_interval_sub_left (hf'_int 0 (t + h)) (hf'_int 0 t)]]
      refine ⟨?_, ?_⟩
      · simpa [intervalIntegral.integral_const, smul_eq_mul, mul_comm] using
          intervalIntegral.integral_mono_ae_restrict (by linarith : t ≤ t + h)
            intervalIntegrable_const (hf'_int t (t + h)) (ae_restrict_of_ae (ae_essInf_le hbb))
      · simpa [intervalIntegral.integral_const, smul_eq_mul, mul_comm] using
          intervalIntegral.integral_mono_ae_restrict (by linarith : t ≤ t + h)
            (hf'_int t (t + h)) intervalIntegrable_const (ae_restrict_of_ae (ae_le_essSup hba))
    have hfin_ft : ∀ z, Eop ft z ≠ ⊤ := fun z ↦ (hEq z).trans_ne (hfin z)
    have hft_sloc : LocallyIntegrable (fun t ↦ ft (t + h)) volume :=
      (hft_cont.comp (continuous_id.add continuous_const)).locallyIntegrable
    have hhi_e : Eop ft (x + h) ≤ Eop ft x + ((essSup f' volume * h : ℝ) : EReal) := by
      rw [← hshift ft h x, ← hadd hft_cont.locallyIntegrable]
      exact hmono hft_sloc (hft_cont.locallyIntegrable.add (locallyIntegrable_const _))
        (Eventually.of_forall fun t ↦ by
          change ft (t + h) ≤ ft t + essSup f' volume * h; linarith [(hft_diff t).2]) x
    have hlo_e : Eop ft x + ((essInf f' volume * h : ℝ) : EReal) ≤ Eop ft (x + h) := by
      rw [← hshift ft h x, ← hadd hft_cont.locallyIntegrable]
      exact hmono (hft_cont.locallyIntegrable.add (locallyIntegrable_const _)) hft_sloc
        (Eventually.of_forall fun t ↦ by
          change ft t + essInf f' volume * h ≤ ft (t + h); linarith [(hft_diff t).1]) x
    dsimp only [M]; rw [hOp f (x + h), hOp f x, ← hEq (x + h), ← hEq x]
    rw [← EReal.coe_toReal (hfin_ft (x + h)) (hnbot ft (x + h)),
      ← EReal.coe_toReal (hfin_ft x) (hnbot ft x), ← EReal.coe_add,
      EReal.coe_le_coe_iff] at hhi_e hlo_e
    exact ⟨by linarith, by linarith⟩
  have hlip : LipschitzWith (max |essInf f' volume| |essSup f' volume|).toNNReal M :=
    LipschitzWith.of_dist_le_mul fun x y ↦ by
      rw [Real.dist_eq, Real.dist_eq,
        Real.coe_toNNReal _ (le_trans (abs_nonneg _) (le_max_left _ _))]
      let L : ℝ := max |essInf f' volume| |essSup f' volume|
      have hL1 : -L ≤ essInf f' volume := by
        have := neg_le_abs (essInf f' volume)
        have := le_max_left |essInf f' volume| |essSup f' volume|; dsimp [L]; linarith
      have hL2 : essSup f' volume ≤ L := (le_abs_self _).trans (le_max_right _ _)
      have hstep : ∀ a b : ℝ, a < b → |M b - M a| ≤ L * (b - a) := fun a b hab ↦ by
        have h := hsand a (b - a) (sub_pos.mpr hab); rw [add_sub_cancel] at h
        exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩
      rcases lt_trichotomy x y with hxy | rfl | hyx
      · rw [abs_sub_comm x y, abs_sub_comm (M x) (M y), abs_of_pos (sub_pos.mpr hxy)]
        exact hstep x y hxy
      · simp
      · rw [abs_of_pos (sub_pos.mpr hyx)]; exact hstep y x hyx
  have hloc := hlip.locallyLipschitz.locallyLipschitzOn (s := (⊤ : TopologicalSpace.Opens ℝ))
  refine ⟨hlip, (hloc.hasWeakFDerivOn_fderiv (μ := volume)).hasWeakLineDerivOn 1 |>.congr_ae_deriv
      (Eventually.of_forall fun _ ↦ fderiv_apply_one_eq_deriv),
    (hloc.ae_differentiableAt_of_mem (s := univ) isOpen_univ).mono fun x hx ↦ ?_⟩
  have ht := (hx trivial).hasDerivAt.tendsto_slope_zero_right
  refine ⟨ge_of_tendsto ht ?_, le_of_tendsto ht ?_⟩
  · filter_upwards [self_mem_nhdsWithin] with t hp
    rw [smul_eq_mul, le_inv_mul_iff₀ (mem_Ioi.mp hp)]; linarith [(hsand x t (mem_Ioi.mp hp)).1]
  · filter_upwards [self_mem_nhdsWithin] with t hp
    rw [smul_eq_mul, inv_mul_le_iff₀ (mem_Ioi.mp hp)]; linarith [(hsand x t (mem_Ioi.mp hp)).2]

private lemma signedMaximal1D_reg_bundle {f f' : ℝ → ℝ}
    (hweak : TauCeti.HasWeakLineDerivOn volume ⊤ f f' 1)
    (hba : IsBoundedUnder (· ≤ ·) (ae volume) f') (hbb : IsBoundedUnder (· ≥ ·) (ae volume) f')
    (hfin : ∀ x, eSignedMaximal1D f x ≠ ⊤) :
    LipschitzWith (max |essInf f' volume| |essSup f' volume|).toNNReal (signedMaximal1D f) ∧
      TauCeti.HasWeakLineDerivOn volume ⊤ (signedMaximal1D f) (deriv (signedMaximal1D f)) 1 ∧
      ∀ᵐ x ∂volume, essInf f' volume ≤ deriv (signedMaximal1D f) x ∧
        deriv (signedMaximal1D f) x ≤ essSup f' volume :=
  maximal_reg_bundle signedMaximal1D_def eSignedMaximal1D_mono_ae eSignedMaximal1D_add_const
    eSignedMaximal1D_comp_add eSignedMaximal1D_congr_ae eSignedMaximal1D_ne_bot hweak hba hbb hfin

private lemma centeredSignedMaximal1D_reg_bundle {f f' : ℝ → ℝ}
    (hweak : TauCeti.HasWeakLineDerivOn volume ⊤ f f' 1)
    (hba : IsBoundedUnder (· ≤ ·) (ae volume) f') (hbb : IsBoundedUnder (· ≥ ·) (ae volume) f')
    (hfin : ∀ x, eCenteredSignedMaximal1D f x ≠ ⊤) :
    LipschitzWith (max |essInf f' volume| |essSup f' volume|).toNNReal (centeredSignedMaximal1D f) ∧
      TauCeti.HasWeakLineDerivOn volume ⊤ (centeredSignedMaximal1D f)
        (deriv (centeredSignedMaximal1D f)) 1 ∧
      ∀ᵐ x ∂volume, essInf f' volume ≤ deriv (centeredSignedMaximal1D f) x ∧
        deriv (centeredSignedMaximal1D f) x ≤ essSup f' volume :=
  maximal_reg_bundle centeredSignedMaximal1D_def
    (fun hf hg hfg _ ↦ eCenteredSignedMaximal1D_le_iff.mpr fun _ hr ↦
      (EReal.coe_le_coe_iff.mpr (intervalAvg_mono_ae
        (hf.integrableOn_isCompact isCompact_Icc).intervalIntegrable
        (hg.integrableOn_isCompact isCompact_Icc).intervalIntegrable
        (hfg.mono fun _ hy _ ↦ hy))).trans (intervalAvg_le_eCenteredSignedMaximal1D hr))
    (fun {u} hu c x ↦ by
      have hle : ∀ (g : ℝ → ℝ), LocallyIntegrable g volume → ∀ d : ℝ,
          eCenteredSignedMaximal1D (fun t ↦ g t + d) x ≤
            eCenteredSignedMaximal1D g x + (d : EReal) :=
        fun g hg d ↦ eCenteredSignedMaximal1D_le_iff.mpr fun _ hr ↦ by
          rw [intervalAvg_add_const d (by linarith)
            (hg.integrableOn_isCompact isCompact_Icc).intervalIntegrable, EReal.coe_add]
          exact add_le_add_left (intervalAvg_le_eCenteredSignedMaximal1D hr) (d : EReal)
      refine le_antisymm (hle u hu c) ?_
      have hadd := add_le_add_left
        (hle (fun t ↦ u t + c) (hu.add (locallyIntegrable_const c)) (-c)) (c : EReal)
      rw [show (fun t ↦ u t + c + -c) = u by ext; ring,
        show ∀ z : EReal, z + ((-c : ℝ) : EReal) + (c : EReal) = z from fun z ↦ by
          induction z using EReal.rec with | bot => simp | coe r => norm_cast; ring | top => simp]
        at hadd; exact hadd)
    eCenteredSignedMaximal1D_comp_add eCenteredSignedMaximal1D_congr_ae
    eCenteredSignedMaximal1D_ne_bot hweak hba hbb hfin

/-- Global Lipschitz regularity of `signedMaximal1D f` for bounded weak derivative $f'$. -/
theorem lipschitzWith_signedMaximal1D {f f' : ℝ → ℝ}
    (hweak : TauCeti.HasWeakLineDerivOn volume ⊤ f f' 1)
    (hba : IsBoundedUnder (· ≤ ·) (ae volume) f') (hbb : IsBoundedUnder (· ≥ ·) (ae volume) f')
    (hfin : ∀ x, eSignedMaximal1D f x ≠ ⊤) :
    LipschitzWith (max |essInf f' volume| |essSup f' volume|).toNNReal (signedMaximal1D f) :=
  (signedMaximal1D_reg_bundle hweak hba hbb hfin).1

/-- Global Lipschitz regularity of `centeredSignedMaximal1D f` for bounded weak derivative $f'$. -/
theorem lipschitzWith_centeredSignedMaximal1D {f f' : ℝ → ℝ}
    (hweak : TauCeti.HasWeakLineDerivOn volume ⊤ f f' 1)
    (hba : IsBoundedUnder (· ≤ ·) (ae volume) f') (hbb : IsBoundedUnder (· ≥ ·) (ae volume) f')
    (hfin : ∀ x, eCenteredSignedMaximal1D f x ≠ ⊤) :
    LipschitzWith (max |essInf f' volume| |essSup f' volume|).toNNReal
      (centeredSignedMaximal1D f) :=
  (centeredSignedMaximal1D_reg_bundle hweak hba hbb hfin).1

/-- Global weak differentiability of `signedMaximal1D f` for bounded weak derivative $f'$. -/
theorem hasWeakLineDerivOn_signedMaximal1D {f f' : ℝ → ℝ}
    (hweak : TauCeti.HasWeakLineDerivOn volume ⊤ f f' 1)
    (hba : IsBoundedUnder (· ≤ ·) (ae volume) f') (hbb : IsBoundedUnder (· ≥ ·) (ae volume) f')
    (hfin : ∀ x, eSignedMaximal1D f x ≠ ⊤) :
    TauCeti.HasWeakLineDerivOn volume ⊤ (signedMaximal1D f) (deriv (signedMaximal1D f)) 1 :=
  (signedMaximal1D_reg_bundle hweak hba hbb hfin).2.1

/-- Global weak differentiability of `centeredSignedMaximal1D f`. -/
theorem hasWeakLineDerivOn_centeredSignedMaximal1D {f f' : ℝ → ℝ}
    (hweak : TauCeti.HasWeakLineDerivOn volume ⊤ f f' 1)
    (hba : IsBoundedUnder (· ≤ ·) (ae volume) f') (hbb : IsBoundedUnder (· ≥ ·) (ae volume) f')
    (hfin : ∀ x, eCenteredSignedMaximal1D f x ≠ ⊤) :
    TauCeti.HasWeakLineDerivOn volume ⊤ (centeredSignedMaximal1D f)
      (deriv (centeredSignedMaximal1D f)) 1 :=
  (centeredSignedMaximal1D_reg_bundle hweak hba hbb hfin).2.1

/-- Almost-everywhere derivative sandwich for `signedMaximal1D`. -/
theorem ae_deriv_signedMaximal1D_mem_Icc_essInf_essSup {f f' : ℝ → ℝ}
    (hweak : TauCeti.HasWeakLineDerivOn volume ⊤ f f' 1)
    (hba : IsBoundedUnder (· ≤ ·) (ae volume) f') (hbb : IsBoundedUnder (· ≥ ·) (ae volume) f')
    (hfin : ∀ x, eSignedMaximal1D f x ≠ ⊤) :
    ∀ᵐ x ∂volume, essInf f' volume ≤ deriv (signedMaximal1D f) x ∧
      deriv (signedMaximal1D f) x ≤ essSup f' volume :=
  (signedMaximal1D_reg_bundle hweak hba hbb hfin).2.2

/-- Almost-everywhere derivative sandwich for `centeredSignedMaximal1D`. -/
theorem ae_deriv_centeredSignedMaximal1D_mem_Icc_essInf_essSup {f f' : ℝ → ℝ}
    (hweak : TauCeti.HasWeakLineDerivOn volume ⊤ f f' 1)
    (hba : IsBoundedUnder (· ≤ ·) (ae volume) f') (hbb : IsBoundedUnder (· ≥ ·) (ae volume) f')
    (hfin : ∀ x, eCenteredSignedMaximal1D f x ≠ ⊤) :
    ∀ᵐ x ∂volume, essInf f' volume ≤ deriv (centeredSignedMaximal1D f) x ∧
      deriv (centeredSignedMaximal1D f) x ≤ essSup f' volume :=
  (centeredSignedMaximal1D_reg_bundle hweak hba hbb hfin).2.2

private lemma eApproxOscOn_deriv_le_of_ae_sandwich {M f' : ℝ → ℝ} (hf'_aem : AEMeasurable f' volume)
    (hsand : IsBoundedUnder (· ≤ ·) (ae volume) f' → IsBoundedUnder (· ≥ ·) (ae volume) f' →
      ∀ᵐ x ∂volume, essInf f' volume ≤ deriv M x ∧ deriv M x ≤ essSup f' volume) :
    eApproxOscOn (deriv M) univ ≤ eApproxOscOn f' univ := by
  by_cases htop : eApproxOscOn f' univ = ⊤
  · rw [htop]; exact le_top
  have hnull := hf'_aem.measure_diff_approxContSet_eq_zero univ
  obtain ⟨x₀, hx₀⟩ : (approxContSet f' univ).Nonempty := by_contra fun hemp ↦ by
    rw [not_nonempty_iff_eq_empty] at hemp; rw [hemp, sdiff_empty] at hnull
    exact absurd hnull (by simp)
  let B : ℝ := (eApproxOscOn f' univ).toReal
  have hae_bd : ∀ᵐ x ∂volume, |f' x - f' x₀| ≤ B :=
    (ae_iff.mpr (measure_mono_null (show {x | x ∉ approxContSet f' univ} ⊆
      univ \ approxContSet f' univ from fun x hx ↦ ⟨mem_univ x, hx⟩) hnull)).mono fun x hx ↦ by
      have htr := ENNReal.toReal_mono htop (show edist (f' x) (f' x₀) ≤ eApproxOscOn f' univ by
        rw [eApproxOscOn_def]; exact le_iSup₂_of_le x hx (le_iSup₂_of_le x₀ hx₀ le_rfl))
      rwa [edist_dist, Real.dist_eq, ENNReal.toReal_ofReal (abs_nonneg _)] at htr
  have hba : IsBoundedUnder (· ≤ ·) (ae volume) f' :=
    ⟨f' x₀ + B, eventually_map.mpr (hae_bd.mono fun _ h ↦ by linarith [(abs_le.mp h).2])⟩
  have hbb : IsBoundedUnder (· ≥ ·) (ae volume) f' :=
    ⟨f' x₀ - B, eventually_map.mpr (hae_bd.mono fun _ h ↦ by linarith [(abs_le.mp h).1])⟩
  have hae := hsand hba hbb
  have hae_lo := hae.mono fun _ h ↦ h.1; have hae_hi := hae.mono fun _ h ↦ h.2
  rw [eApproxOscOn_univ_eq_ofReal_essSup_sub_essInf (measurable_deriv M).aemeasurable
      ⟨essSup f' volume, hae_hi⟩ ⟨essInf f' volume, hae_lo⟩,
    eApproxOscOn_univ_eq_ofReal_essSup_sub_essInf hf'_aem hba hbb]
  exact ENNReal.ofReal_le_ofReal (sub_le_sub
    (essSup_le_of_ae_le _ hae_hi (isCoboundedUnder_le_of_eventually_le (ae volume) hae_lo))
    (le_essInf_of_ae_le _ hae_lo (isCoboundedUnder_ge_of_eventually_le (ae volume) hae_hi)))

/-- Endpoint $q = \infty$ derivative-oscillation contraction for `signedMaximal1D`. -/
theorem eApproxOscOn_deriv_signedMaximal1D_le {f f' : ℝ → ℝ}
    (hweak : TauCeti.HasWeakLineDerivOn volume ⊤ f f' 1) (hfin : ∀ x, eSignedMaximal1D f x ≠ ⊤) :
    eApproxOscOn (deriv (signedMaximal1D f)) univ ≤ eApproxOscOn f' univ :=
  eApproxOscOn_deriv_le_of_ae_sandwich
    (locallyIntegrableOn_univ.mp hweak.locallyIntegrableOn_deriv).aestronglyMeasurable.aemeasurable
    fun hba hbb ↦ ae_deriv_signedMaximal1D_mem_Icc_essInf_essSup hweak hba hbb hfin

/-- Real-valued $q = \infty$ derivative-oscillation contraction for `signedMaximal1D`. -/
theorem approxOscOn_deriv_signedMaximal1D_le {f f' : ℝ → ℝ}
    (hweak : TauCeti.HasWeakLineDerivOn volume ⊤ f f' 1)
    (hfin : ∀ x, eSignedMaximal1D f x ≠ ⊤) (hfin_osc : eApproxOscOn f' univ ≠ ⊤) :
    approxOscOn (deriv (signedMaximal1D f)) univ ≤ approxOscOn f' univ := by
  rw [approxOscOn_def, approxOscOn_def]
  exact ENNReal.toReal_mono hfin_osc (eApproxOscOn_deriv_signedMaximal1D_le hweak hfin)

/-- Endpoint $q = \infty$ derivative-oscillation contraction for `centeredSignedMaximal1D`. -/
theorem eApproxOscOn_deriv_centeredSignedMaximal1D_le {f f' : ℝ → ℝ}
    (hweak : TauCeti.HasWeakLineDerivOn volume ⊤ f f' 1)
    (hfin : ∀ x, eCenteredSignedMaximal1D f x ≠ ⊤) :
    eApproxOscOn (deriv (centeredSignedMaximal1D f)) univ ≤ eApproxOscOn f' univ :=
  eApproxOscOn_deriv_le_of_ae_sandwich
    (locallyIntegrableOn_univ.mp hweak.locallyIntegrableOn_deriv).aestronglyMeasurable.aemeasurable
    fun hba hbb ↦ ae_deriv_centeredSignedMaximal1D_mem_Icc_essInf_essSup hweak hba hbb hfin

/-- Real-valued $q = \infty$ derivative-oscillation contraction for `centeredSignedMaximal1D`. -/
theorem approxOscOn_deriv_centeredSignedMaximal1D_le {f f' : ℝ → ℝ}
    (hweak : TauCeti.HasWeakLineDerivOn volume ⊤ f f' 1)
    (hfin : ∀ x, eCenteredSignedMaximal1D f x ≠ ⊤) (hfin_osc : eApproxOscOn f' univ ≠ ⊤) :
    approxOscOn (deriv (centeredSignedMaximal1D f)) univ ≤ approxOscOn f' univ := by
  rw [approxOscOn_def, approxOscOn_def]
  exact ENNReal.toReal_mono hfin_osc (eApproxOscOn_deriv_centeredSignedMaximal1D_le hweak hfin)

end OscillationContraction

end PaperLib.MeasureTheory

end
