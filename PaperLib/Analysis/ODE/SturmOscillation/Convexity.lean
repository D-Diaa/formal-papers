module

public import PaperLib.Analysis.ODE.SturmOscillation.Basic
public import PaperLib.Analysis.ODE.SturmOscillation.Criteria

import PaperLib.Analysis.ODE.SturmOscillation.Comparison
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Monotone
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Sturm's Convexity Theorem, Global Zero Sequences, and Oscillation Witnesses

Sturm convexity comparison for zero spacing, pointwise arch magnitudes, and arch suprema of
oscillatory Sturm–Liouville equations `u' = u₁`, `u₁' = -q * u` (`p ≡ 1`), together with global
zero sequences on `(0, ∞)` and concrete oscillation/sharpness witnesses:

1. **Translation and reflection invariance**: `ODE.isSturmLiouvilleSolOn_comp_add` and
   `ODE.isSturmLiouvilleSolOn_comp_sub`.
2. **Interval Sturm convexity**: `ODE.sturm_convexity_of_monotoneOn`,
   `ODE.sturm_convexity_of_strictMonoOn`, `ODE.sturm_convexity_of_antitoneOn`, and
   `ODE.sturm_convexity_of_strictAntiOn`.
3. **Global zero sequences and Hille convexity on `(0, ∞)`**:
   `ODE.exists_zero_seq_of_kneser_zero_and_hille`, `ODE.exists_zero_seq_of_monotoneOn_of_hille`,
   and `ODE.sturm_convexity_of_monotoneOn_of_hille`.
4. **Full Sturm convexity with `u(0+) = 0`**: zero sequence `0 = ζ₀ < ζ₁ < ...`, potential
   positivity `ODE.pos_of_antitoneOn_of_isOscillatoryOn`, increasing/decreasing gap monotonicity
   and pointwise arch comparisons (`ODE.sturm_convexity_zero_of_monotoneOn`,
   `ODE.sturm_convexity_zero_of_strictMonoOn`, `ODE.sturm_convexity_zero_of_antitoneOn`,
   `ODE.sturm_convexity_zero_of_strictAntiOn`), and arch-maximum monotonicity
   (`ODE.sturm_archMax_antitone_of_pointwise_le`, `ODE.sturm_archMax_strictAnti_of_pointwise_lt`,
   `ODE.sturm_archMax_monotone_of_pointwise_le`, `ODE.sturm_archMax_strictMono_of_pointwise_lt`).
5. **Concrete oscillation and sharpness witnesses**: `ODE.isOscillatoryOn_sin_Ioi`,
   `ODE.euler_nonoscillatory_witness`, `ODE.not_isOscillatoryOn_exp`,
   `ODE.kneser_inverse_sq_witness`, and `ODE.sin_sturm_convexity_witness`.
-/

public section

noncomputable section

open Set Filter MeasureTheory
open scoped Topology ENNReal

namespace ODE

/-! ### 1. Translation, Reflection, and Interval Sturm Convexity -/

section IntervalConvexity

/-- Translation invariance of `u'' + q u = 0`: shifting `(u, u₁)` by `+ c` solves the shifted
system with potential `q (t + c)`. -/
theorem isSturmLiouvilleSolOn_comp_add {q u u₁ : ℝ → ℝ} {S T : Set ℝ} {c : ℝ}
    (hu : IsSturmLiouvilleSolOn (fun _ ↦ 1) q u u₁ S) (hmap : MapsTo (fun t ↦ t + c) T S) :
    IsSturmLiouvilleSolOn (fun _ ↦ 1) (fun t ↦ q (t + c))
      (fun t ↦ u (t + c)) (fun t ↦ u₁ (t + c)) T := by
  rw [isSturmLiouvilleSolOn_iff]; intro t ht
  have htS : t + c ∈ S := hmap ht
  have hlin : HasDerivWithinAt (fun s ↦ s + c) 1 T t :=
    ((hasDerivAt_id t).add_const c).hasDerivWithinAt
  have hu' := hu.hasDerivWithinAt_left htS; rw [div_one] at hu'
  refine ⟨zero_lt_one, ?_, ?_⟩
  · rw [div_one]; exact (hu'.comp t hlin hmap).congr_deriv (mul_one _)
  · exact ((hu.hasDerivWithinAt_right htS).comp t hlin hmap).congr_deriv (mul_one _)

/-- Reflection invariance of `u'' + q u = 0`: reflecting `(u, u₁)` across `c / 2` via
`t ↦ c - t` reverses `u₁` and yields a solution with potential `q (c - t)`. -/
theorem isSturmLiouvilleSolOn_comp_sub {q u u₁ : ℝ → ℝ} {S T : Set ℝ} {c : ℝ}
    (hu : IsSturmLiouvilleSolOn (fun _ ↦ 1) q u u₁ S) (hmap : MapsTo (fun t ↦ c - t) T S) :
    IsSturmLiouvilleSolOn (fun _ ↦ 1) (fun t ↦ q (c - t))
      (fun t ↦ u (c - t)) (fun t ↦ -u₁ (c - t)) T := by
  rw [isSturmLiouvilleSolOn_iff]; intro t ht
  have htS : c - t ∈ S := hmap ht
  have hlin : HasDerivWithinAt (fun s ↦ c - s) (-1) T t :=
    ((hasDerivAt_id t).const_sub c).hasDerivWithinAt
  have hu' := hu.hasDerivWithinAt_left htS; rw [div_one] at hu'
  refine ⟨zero_lt_one, ?_, ?_⟩
  · rw [div_one]; exact (hu'.comp t hlin hmap).congr_deriv (by ring)
  · exact ((hu.hasDerivWithinAt_right htS).comp t hlin hmap).neg.congr_deriv (by ring)

/-- **Sturm's convexity theorem (nondecreasing potential).** If `(u, u₁)` solves `u'' + q u = 0`
on `[t₀, t₂]` with `q` nondecreasing on `S ⊇ [t₀, t₂]`, `u t₀ = u t₁ = 0`, `u` nontrivial on
`[t₀, t₁]`, and `u ≠ 0` on `(t₁, t₂)`, then `t₂ - t₁ ≤ t₁ - t₀`. -/
theorem sturm_convexity_of_monotoneOn {q u u₁ : ℝ → ℝ} {S : Set ℝ} {t₀ t₁ t₂ : ℝ}
    (ht₀₁ : t₀ < t₁) (ht₁₂ : t₁ < t₂) (hsub : Icc t₀ t₂ ⊆ S)
    (hq_cont : ContinuousOn q (Icc t₀ t₂)) (hq_mono : MonotoneOn q S)
    (hu : IsSturmLiouvilleSolOn (fun _ ↦ 1) q u u₁ (Icc t₀ t₂))
    (h0 : u t₀ = 0) (h1 : u t₁ = 0)
    (hne : ∃ t ∈ Icc t₀ t₁, u t ≠ 0) (hno : ∀ t ∈ Ioo t₁ t₂, u t ≠ 0) :
    t₂ - t₁ ≤ t₁ - t₀ := by
  by_contra hlt; push Not at hlt
  set h : ℝ := t₁ - t₀
  have hh_pos : 0 < h := sub_pos.2 ht₀₁
  have hmap : MapsTo (fun t ↦ t + h) (Icc t₀ t₁) (Icc t₀ t₂) := fun t ht ↦
    ⟨ht.1.trans (by linarith [hh_pos]), by dsimp only [h]; linarith [ht.2, hlt]⟩
  have hsp := sturm_picone_comparison ht₀₁ continuousOn_const
    (hq_cont.mono (Icc_subset_Icc_right ht₁₂.le)) continuousOn_const
    (hq_cont.comp (continuousOn_id.add continuousOn_const) hmap) (fun _ _ ↦ le_rfl)
    (fun t ht ↦ hq_mono (hsub (Icc_subset_Icc_right ht₁₂.le ht)) (hsub (hmap ht))
      (le_add_of_nonneg_right hh_pos.le))
    (hu.mono (Icc_subset_Icc_right ht₁₂.le)) (isSturmLiouvilleSolOn_comp_add hu hmap) h0 h1 hne
  rcases hsp with ⟨t, ht, hvt⟩ | ⟨_, hvt₁, _⟩
  · exact hno (t + h) ⟨by dsimp only [h]; linarith [ht.1], by dsimp only [h]; linarith [ht.2, hlt]⟩
      hvt
  · exact hno (t₁ + h) ⟨by linarith [hh_pos], by dsimp only [h]; linarith [hlt]⟩ hvt₁

/-- **Sturm's convexity theorem (strictly increasing potential).** If `(u, u₁)` solves
`u'' + q u = 0` on `[t₀, t₂]` with `q` strictly increasing on `S ⊇ [t₀, t₂]`, `u t₀ = u t₁ = 0`,
`u` nontrivial on `[t₀, t₁]`, and `u ≠ 0` on `(t₁, t₂)`, then `t₂ - t₁ < t₁ - t₀`. -/
theorem sturm_convexity_of_strictMonoOn {q u u₁ : ℝ → ℝ} {S : Set ℝ} {t₀ t₁ t₂ : ℝ}
    (ht₀₁ : t₀ < t₁) (ht₁₂ : t₁ < t₂) (hsub : Icc t₀ t₂ ⊆ S)
    (hq_cont : ContinuousOn q (Icc t₀ t₂)) (hq_smono : StrictMonoOn q S)
    (hu : IsSturmLiouvilleSolOn (fun _ ↦ 1) q u u₁ (Icc t₀ t₂))
    (h0 : u t₀ = 0) (h1 : u t₁ = 0)
    (hne : ∃ t ∈ Icc t₀ t₁, u t ≠ 0) (hno : ∀ t ∈ Ioo t₁ t₂, u t ≠ 0) :
    t₂ - t₁ < t₁ - t₀ := by
  by_contra hle; push Not at hle
  set h : ℝ := t₁ - t₀
  have hh_pos : 0 < h := sub_pos.2 ht₀₁
  have hmap : MapsTo (fun t ↦ t + h) (Icc t₀ t₁) (Icc t₀ t₂) := fun t ht ↦
    ⟨ht.1.trans (by linarith [hh_pos]), by dsimp only [h]; linarith [ht.2, hle]⟩
  obtain ⟨t_ne, ht_ne, hut_ne⟩ := hne
  obtain ⟨t, ht, hvt⟩ := exists_mem_Ioo_eq_zero_of_lt_q ht₀₁ continuousOn_const
    (hq_cont.mono (Icc_subset_Icc_right ht₁₂.le)) continuousOn_const
    (hq_cont.comp (continuousOn_id.add continuousOn_const) hmap) (fun _ _ ↦ le_rfl)
    (fun t ht ↦ (hq_smono (hsub (Icc_subset_Icc_right ht₁₂.le ht)) (hsub (hmap ht))
      (lt_add_of_pos_right t hh_pos)).le)
    (hu.mono (Icc_subset_Icc_right ht₁₂.le)) (isSturmLiouvilleSolOn_comp_add hu hmap) h0 h1
    ⟨t_ne, ht_ne, hq_smono (hsub (Icc_subset_Icc_right ht₁₂.le ht_ne)) (hsub (hmap ht_ne))
      (lt_add_of_pos_right t_ne hh_pos), hut_ne⟩
  exact hno (t + h) ⟨by dsimp only [h]; linarith [ht.1], by dsimp only [h]; linarith [ht.2, hle]⟩
    hvt

/-- **Sturm's convexity theorem (nonincreasing potential).** If `(u, u₁)` solves `u'' + q u = 0`
on `[t₀, t₂]` with `q` nonincreasing on `S ⊇ [t₀, t₂]`, `u t₁ = u t₂ = 0`, `u ≠ 0` on
`(t₀, t₁)`, and `u` nontrivial on `[t₁, t₂]`, then `t₁ - t₀ ≤ t₂ - t₁`. -/
theorem sturm_convexity_of_antitoneOn {q u u₁ : ℝ → ℝ} {S : Set ℝ} {t₀ t₁ t₂ : ℝ}
    (ht₀₁ : t₀ < t₁) (ht₁₂ : t₁ < t₂) (hsub : Icc t₀ t₂ ⊆ S)
    (hq_cont : ContinuousOn q (Icc t₀ t₂)) (hq_anti : AntitoneOn q S)
    (hu : IsSturmLiouvilleSolOn (fun _ ↦ 1) q u u₁ (Icc t₀ t₂))
    (h1 : u t₁ = 0) (h2 : u t₂ = 0)
    (hno : ∀ t ∈ Ioo t₀ t₁, u t ≠ 0) (hne : ∃ t ∈ Icc t₁ t₂, u t ≠ 0) :
    t₁ - t₀ ≤ t₂ - t₁ := by
  by_contra hlt; push Not at hlt
  set h : ℝ := t₂ - t₁
  have hh_pos : 0 < h := sub_pos.2 ht₁₂
  have hmap : MapsTo (fun t ↦ t + (-h)) (Icc t₁ t₂) (Icc t₀ t₂) := fun t ht ↦
    ⟨by dsimp only [h]; linarith [ht.1, hlt], by dsimp only [h]; linarith [ht.2, hh_pos]⟩
  have hsp := sturm_picone_comparison ht₁₂ continuousOn_const
    (hq_cont.mono (Icc_subset_Icc_left ht₀₁.le)) continuousOn_const
    (hq_cont.comp (continuousOn_id.add continuousOn_const) hmap) (fun _ _ ↦ le_rfl)
    (fun t ht ↦ hq_anti (hsub (hmap ht)) (hsub (Icc_subset_Icc_left ht₀₁.le ht))
      (by linarith [hh_pos]))
    (hu.mono (Icc_subset_Icc_left ht₀₁.le)) (isSturmLiouvilleSolOn_comp_add hu hmap) h1 h2 hne
  rcases hsp with ⟨t, ht, hvt⟩ | ⟨hvt₁, _, _⟩
  · exact hno (t + (-h)) ⟨by dsimp only [h]; linarith [ht.1, hlt],
      by dsimp only [h]; linarith [ht.2]⟩ hvt
  · exact hno (t₁ + (-h)) ⟨by dsimp only [h]; linarith [hlt], by linarith [hh_pos]⟩ hvt₁

/-- **Sturm's convexity theorem (strictly decreasing potential).** If `(u, u₁)` solves
`u'' + q u = 0` on `[t₀, t₂]` with `q` strictly decreasing on `S ⊇ [t₀, t₂]`, `u t₁ = u t₂ = 0`,
`u ≠ 0` on `(t₀, t₁)`, and `u` nontrivial on `[t₁, t₂]`, then `t₁ - t₀ < t₂ - t₁`. -/
theorem sturm_convexity_of_strictAntiOn {q u u₁ : ℝ → ℝ} {S : Set ℝ} {t₀ t₁ t₂ : ℝ}
    (ht₀₁ : t₀ < t₁) (ht₁₂ : t₁ < t₂) (hsub : Icc t₀ t₂ ⊆ S)
    (hq_cont : ContinuousOn q (Icc t₀ t₂)) (hq_santi : StrictAntiOn q S)
    (hu : IsSturmLiouvilleSolOn (fun _ ↦ 1) q u u₁ (Icc t₀ t₂))
    (h1 : u t₁ = 0) (h2 : u t₂ = 0)
    (hno : ∀ t ∈ Ioo t₀ t₁, u t ≠ 0) (hne : ∃ t ∈ Icc t₁ t₂, u t ≠ 0) :
    t₁ - t₀ < t₂ - t₁ := by
  by_contra hle; push Not at hle
  set h : ℝ := t₂ - t₁
  have hh_pos : 0 < h := sub_pos.2 ht₁₂
  have hmap : MapsTo (fun t ↦ t + (-h)) (Icc t₁ t₂) (Icc t₀ t₂) := fun t ht ↦
    ⟨by dsimp only [h]; linarith [ht.1, hle], by dsimp only [h]; linarith [ht.2, hh_pos]⟩
  obtain ⟨t_ne, ht_ne, hut_ne⟩ := hne
  obtain ⟨t, ht, hvt⟩ := exists_mem_Ioo_eq_zero_of_lt_q ht₁₂ continuousOn_const
    (hq_cont.mono (Icc_subset_Icc_left ht₀₁.le)) continuousOn_const
    (hq_cont.comp (continuousOn_id.add continuousOn_const) hmap) (fun _ _ ↦ le_rfl)
    (fun t ht ↦ (hq_santi (hsub (hmap ht)) (hsub (Icc_subset_Icc_left ht₀₁.le ht))
      (sub_lt_self t hh_pos)).le)
    (hu.mono (Icc_subset_Icc_left ht₀₁.le)) (isSturmLiouvilleSolOn_comp_add hu hmap) h1 h2
    ⟨t_ne, ht_ne, hq_santi (hsub (hmap ht_ne)) (hsub (Icc_subset_Icc_left ht₀₁.le ht_ne))
      (sub_lt_self t_ne hh_pos), hut_ne⟩
  exact hno (t + (-h)) ⟨by dsimp only [h]; linarith [ht.1, hle],
    by dsimp only [h]; linarith [ht.2]⟩ hvt

end IntervalConvexity

/-! ### 2. Global Zero Sequences and Hille Convexity on `(0, ∞)` -/

section GlobalZeroSequences

/-- **Global zero sequence under Kneser non-oscillation near `0+` and Hille oscillation at `∞`.**
-/
theorem exists_zero_seq_of_kneser_zero_and_hille {q u u₁ : ℝ → ℝ} {a : ℝ}
    (ha : 0 < a) (hq : ContinuousOn q (Ioi 0))
    (hu : IsSturmLiouvilleSolOn (fun _ ↦ 1) q u u₁ (Ioi 0))
    (hzero : ∃ c < (1 / 4 : ℝ), ∃ δ > 0, ∀ t ∈ Ioo 0 δ, t ^ 2 * q t ≤ c)
    (hq_nn : ∀ t ∈ Ici a, 0 ≤ q t) (hne : ∃ t ∈ Ici a, u t ≠ 0)
    (hhille : (1 / 4 : ℝ≥0∞) <
      Filter.liminf (fun t ↦ ENNReal.ofReal t * ∫⁻ s in Ici t, ENNReal.ofReal (q s)) atTop) :
    ∃! ζ : ℕ → ℝ, StrictMono ζ ∧ Tendsto ζ atTop atTop ∧ (∀ k, 0 < ζ k) ∧
      ∀ t ∈ Ioi 0, u t = 0 ↔ ∃ k : ℕ, ζ k = t := by
  obtain ⟨c, hc, δ, hδ_pos, hq_le⟩ := hzero
  have hosc := (hu.mono (Ici_subset_Ioi.2 ha)).isOscillatoryOn_of_hille ha
    (hq.mono (Ici_subset_Ioi.2 ha)) hq_nn hne hhille
  refine existsUnique_zero_seq_of_isOscillatoryOn ha hq hu hne hosc fun b hb ↦
    finite_zeros_on_Ioc_of_kneser_zero (lt_min hδ_pos hb) (min_le_right _ _)
      (hq.mono Ioc_subset_Ioi_self)
      (fun t ht ↦ (hq_le t ⟨ht.1, ht.2.trans_le (min_le_left _ _)⟩).trans hc.le)
      (hu.mono Ioc_subset_Ioi_self) (exists_ne_zero_on_Ioc_of_Ioi ha hb hq hu hne)

/-- **Global zero sequence for monotone nondecreasing potentials satisfying Hille's criterion.** -/
theorem exists_zero_seq_of_monotoneOn_of_hille {q u u₁ : ℝ → ℝ} {a : ℝ}
    (ha : 0 < a) (hq : ContinuousOn q (Ioi 0)) (hq_mono : MonotoneOn q (Ioi 0))
    (hu : IsSturmLiouvilleSolOn (fun _ ↦ 1) q u u₁ (Ioi 0))
    (hq_nn : ∀ t ∈ Ici a, 0 ≤ q t) (hne : ∃ t ∈ Ici a, u t ≠ 0)
    (hhille : (1 / 4 : ℝ≥0∞) <
      Filter.liminf (fun t ↦ ENNReal.ofReal t * ∫⁻ s in Ici t, ENNReal.ofReal (q s)) atTop) :
    ∃! ζ : ℕ → ℝ, StrictMono ζ ∧ Tendsto ζ atTop atTop ∧ (∀ k, 0 < ζ k) ∧
      ∀ t ∈ Ioi 0, u t = 0 ↔ ∃ k : ℕ, ζ k = t :=
  existsUnique_zero_seq_of_isOscillatoryOn ha hq hu hne
    ((hu.mono (Ici_subset_Ioi.2 ha)).isOscillatoryOn_of_hille ha
      (hq.mono (Ici_subset_Ioi.2 ha)) hq_nn hne hhille)
    fun b hb ↦ finite_zeros_on_Ioc_of_bddAbove hb (hq.mono Ioc_subset_Ioi_self)
      ⟨q b, fun _ ht ↦ hq_mono ht.1 hb ht.2⟩ (hu.mono Ioc_subset_Ioi_self)
      (exists_ne_zero_on_Ioc_of_Ioi ha hb hq hu hne)

/-- **Sturm convexity for monotone potentials with Hille oscillation on `(0, ∞)`.** Returns the
unique strictly increasing zero sequence `ζ : ℕ → ℝ` in `(0, ∞)` together with nonincreasing
consecutive zero gaps `Antitone (fun k ↦ ζ (k + 1) - ζ k)`. -/
theorem sturm_convexity_of_monotoneOn_of_hille {q u u₁ : ℝ → ℝ} {a : ℝ}
    (ha : 0 < a) (hq : ContinuousOn q (Ioi 0)) (hq_mono : MonotoneOn q (Ioi 0))
    (hu : IsSturmLiouvilleSolOn (fun _ ↦ 1) q u u₁ (Ioi 0))
    (hq_nn : ∀ t ∈ Ici a, 0 ≤ q t) (hne : ∃ t ∈ Ici a, u t ≠ 0)
    (hhille : (1 / 4 : ℝ≥0∞) <
      Filter.liminf (fun t ↦ ENNReal.ofReal t * ∫⁻ s in Ici t, ENNReal.ofReal (q s)) atTop) :
    ∃! ζ : ℕ → ℝ, StrictMono ζ ∧ Tendsto ζ atTop atTop ∧ (∀ k, 0 < ζ k) ∧
      (∀ t ∈ Ioi 0, u t = 0 ↔ ∃ k : ℕ, ζ k = t) ∧
      Antitone (fun k ↦ ζ (k + 1) - ζ k) := by
  obtain ⟨ζ, ⟨hmono, hlim, hpos, hiff⟩, huniq⟩ :=
    exists_zero_seq_of_monotoneOn_of_hille ha hq hq_mono hu hq_nn hne hhille
  have hanti : Antitone (fun k ↦ ζ (k + 1) - ζ k) := antitone_nat_of_succ_le fun k ↦ by
    have hsub : Icc (ζ k) (ζ (k + 2)) ⊆ Ioi 0 := fun _ hs ↦ (hpos k).trans_le hs.1
    have h0 : u (ζ k) = 0 := (hiff _ (hpos k)).2 ⟨k, rfl⟩
    have h1 : u (ζ (k + 1)) = 0 := (hiff _ (hpos (k + 1))).2 ⟨k + 1, rfl⟩
    have hno : ∀ {m : ℕ}, ∀ t ∈ Ioo (ζ m) (ζ (m + 1)), u t ≠ 0 := fun {m} t ht hut ↦ by
      obtain ⟨j, hj⟩ := (hiff t ((hpos m).trans ht.1)).1 hut
      have h1' : m < j := hmono.lt_iff_lt.1 (hj.symm ▸ ht.1)
      have h2' : j < m + 1 := hmono.lt_iff_lt.1 (hj.symm ▸ ht.2)
      omega
    have hmid : ∃ t ∈ Icc (ζ k) (ζ (k + 1)), u t ≠ 0 := by
      let m := (ζ k + ζ (k + 1)) / 2
      have hk : ζ k < ζ (k + 1) := hmono (Nat.lt_succ_self k)
      have hm_eq : m = (ζ k + ζ (k + 1)) / 2 := rfl
      exact ⟨m, ⟨by linarith [hk, hm_eq], by linarith [hk, hm_eq]⟩,
        hno (m := k) m ⟨by linarith [hk, hm_eq], by linarith [hk, hm_eq]⟩⟩
    exact sturm_convexity_of_monotoneOn (hmono (Nat.lt_succ_self k))
      (hmono (Nat.lt_succ_self (k + 1))) hsub (hq.mono hsub) hq_mono (hu.mono hsub)
      h0 h1 hmid (hno (m := k + 1))
  exact ⟨ζ, ⟨hmono, hlim, hpos, hiff, hanti⟩, fun ζ' ⟨h1, h2, h3, h4, _⟩ ↦
    huniq ζ' ⟨h1, h2, h3, h4⟩⟩

end GlobalZeroSequences

/-! ### 3. Sturm Convexity with `u(0+) = 0` -/

section ZeroLimitConvexity

private lemma exists_ne_zero_Ici_of_isOscillatoryOn {u : ℝ → ℝ} {a : ℝ}
    (hosc : IsOscillatoryOn u (Ici a)) : ∃ t ∈ Ici a, u t ≠ 0 := by
  obtain ⟨t, _, hmem, hsign⟩ := (isOscillatoryOn_iff.1 hosc) 1
  exact ⟨t 0, hmem 0, fun h0 ↦ by simpa [h0] using hsign 0⟩

/-- **Unique zero sequence `0 = ζ 0 < ζ 1 < ...` on `[0, ∞)`** for an oscillatory
Sturm–Liouville solution on `(0, ∞)` with finitely many zeros in every `(0, b]`. -/
theorem existsUnique_zero_seq_with_zero {q u u₁ : ℝ → ℝ} {a : ℝ}
    (ha : 0 < a) (hq : ContinuousOn q (Ioi 0))
    (hu : IsSturmLiouvilleSolOn (fun _ ↦ 1) q u u₁ (Ioi 0))
    (hosc : IsOscillatoryOn u (Ici a))
    (hfin : ∀ b > 0, {t ∈ Ioc 0 b | u t = 0}.Finite) :
    ∃! ζ : ℕ → ℝ, ζ 0 = 0 ∧ StrictMono ζ ∧ Tendsto ζ atTop atTop ∧
      ∀ t ∈ Ioi 0, u t = 0 ↔ ∃ k : ℕ, 1 ≤ k ∧ ζ k = t := by
  have hne := exists_ne_zero_Ici_of_isOscillatoryOn hosc
  obtain ⟨ζp, ⟨hmono_p, hlim_p, hpos_p, hiff_p⟩, huniq_p⟩ :=
    existsUnique_zero_seq_of_isOscillatoryOn ha hq hu hne hosc hfin
  let ζ : ℕ → ℝ := fun k ↦ match k with | 0 => 0 | k + 1 => ζp k
  have hζ0 : ζ 0 = 0 := rfl
  have hmono : StrictMono ζ := strictMono_nat_of_lt_succ fun k ↦ by
    cases k with
    | zero => exact hpos_p 0
    | succ k => exact hmono_p (Nat.lt_succ_self k)
  have hlim : Tendsto ζ atTop atTop := tendsto_atTop_atTop.2 fun M ↦ by
    obtain ⟨N, hN⟩ := tendsto_atTop_atTop.1 hlim_p M
    exact ⟨N + 1, fun n hn ↦ by
      cases n with
      | zero => omega
      | succ m => exact hN m (Nat.le_of_succ_le_succ hn)⟩
  have hiff : ∀ t ∈ Ioi 0, u t = 0 ↔ ∃ k : ℕ, 1 ≤ k ∧ ζ k = t := fun t ht ↦ by
    rw [hiff_p t ht]
    refine ⟨fun ⟨k, hk⟩ ↦ ⟨k + 1, Nat.succ_pos k, hk⟩, fun ⟨k, hk, hkt⟩ ↦ ?_⟩
    cases k with
    | zero => omega
    | succ m => exact ⟨m, hkt⟩
  refine ⟨ζ, ⟨hζ0, hmono, hlim, hiff⟩, ?_⟩
  rintro ζ' ⟨hζ'0, hmono', hlim', hiff'⟩
  have heq : (fun k ↦ ζ' (k + 1)) = ζp := by
    refine huniq_p (fun k ↦ ζ' (k + 1)) ⟨fun _ _ h ↦ hmono' (Nat.succ_lt_succ h), ?_, ?_, ?_⟩
    · exact hlim'.comp (tendsto_add_atTop_nat 1)
    · intro k; rw [← hζ'0]; exact hmono' (Nat.succ_pos k)
    · intro t ht; rw [hiff' t ht]
      refine ⟨fun ⟨k, hk, hkt⟩ ↦ ?_, fun ⟨k, hk⟩ ↦ ⟨k + 1, Nat.succ_pos k, hk⟩⟩
      cases k with
      | zero => omega
      | succ m => exact ⟨m, hkt⟩
  ext k
  cases k with
  | zero => exact hζ'0
  | succ k => exact congrFun heq k

/-- A nonincreasing continuous potential on `(0, ∞)` supporting an oscillatory solution on `[a, ∞)`
is strictly positive everywhere on `(0, ∞)`. -/
theorem pos_of_antitoneOn_of_isOscillatoryOn {q u u₁ : ℝ → ℝ} {a : ℝ}
    (ha : 0 < a) (hq : ContinuousOn q (Ioi 0)) (hq_anti : AntitoneOn q (Ioi 0))
    (hu : IsSturmLiouvilleSolOn (fun _ ↦ 1) q u u₁ (Ioi 0))
    (hosc : IsOscillatoryOn u (Ici a)) :
    ∀ t ∈ Ioi 0, 0 < q t := by
  intro t₀ ht₀
  by_contra hnonpos; push Not at hnonpos
  set T : ℝ := max a t₀
  have hT_pos : 0 < T := ha.trans_le (le_max_left a t₀)
  have hq_nonpos : ∀ t ∈ Ici T, q t ≤ 0 := fun t ht ↦
    (hq_anti ht₀ (ht₀.trans_le ((le_max_right a t₀).trans ht))
      ((le_max_right a t₀).trans ht)).trans hnonpos
  have hnot : ¬ IsOscillatoryOn u (Ici T) :=
    not_isOscillatoryOn_Ici_of_kneser_const hT_pos (hq.mono (Ici_subset_Ioi.2 hT_pos))
      (hu.mono (Ici_subset_Ioi.2 hT_pos)) (c := 0) (T := T) (by norm_num) le_rfl
      fun t ht ↦ mul_nonpos_of_nonneg_of_nonpos (sq_nonneg t) (hq_nonpos t ht)
  have hne := exists_ne_zero_Ici_of_isOscillatoryOn hosc
  have hfin_aT : {t ∈ Icc a T | u t = 0}.Finite := by
    rcases eq_or_lt_of_le (le_max_left a t₀) with hEq | hlt
    · exact (Set.finite_singleton a).subset fun t ht ↦ by
        simp only [mem_ofPred_eq, mem_Icc] at ht
        exact le_antisymm (ht.1.2.trans_eq hEq.symm) ht.1.1
    · have hsub : Icc a T ⊆ Ioi 0 := fun _ hs ↦ ha.trans_le hs.1
      have hne_Icc : ∃ t ∈ Icc a T, u t ≠ 0 := by
        obtain ⟨r, hr, hur⟩ := hne
        by_contra hall; push Not at hall
        have ⟨hur0, hu₁r⟩ := eq_zero_and_quasiDeriv_eq_zero_of_nhdsWithin (hu.mono hsub)
          (left_mem_Icc.2 hlt.le) Subset.rfl ((mem_closure_iff_nhdsWithin_neBot.1
            (by rw [closure_Ioo hlt.ne]; exact left_mem_Icc.2 hlt.le)).mono
              (nhdsWithin_mono a fun _ hs ↦ ⟨Ioo_subset_Icc_self hs, hs.1.ne'⟩)) hall
        have hsub2 : Icc (min a r) (max T r) ⊆ Ioi 0 := fun _ hs ↦
          (lt_min ha (ha.trans_le hr)).trans_le hs.1
        exact hur (eq_zero_on_Icc_of_isSturmLiouvilleSolOn continuousOn_const (hq.mono hsub2)
          (hu.mono hsub2) ⟨min_le_left _ _, hlt.le.trans (le_max_left _ _)⟩ hur0 hu₁r r
          ⟨min_le_right _ _, le_max_right _ _⟩).1
      exact finite_zeros_on_Icc_of_isSturmLiouvilleSolOn (hq.mono hsub) (hu.mono hsub) hne_Icc
  have hfin_T : {t ∈ Ici T | u t = 0}.Finite := by
    by_contra hinf
    obtain ⟨r₀, hr₀, hur₀⟩ := hne
    have hsub : Ici T ⊆ Ioi 0 := Ici_subset_Ioi.2 hT_pos
    have hne_T : ∃ t ∈ Ici T, u t ≠ 0 := by
      by_contra hall; push Not at hall
      have hneBot : (𝓝[Ioi T] T).NeBot := mem_closure_iff_nhdsWithin_neBot.1
        (by rw [closure_Ioi]; exact le_rfl)
      have ⟨huT, hu₁T⟩ := eq_zero_and_quasiDeriv_eq_zero_of_nhdsWithin (hu.mono hsub)
        (mem_Ici.2 le_rfl) Subset.rfl
        (hneBot.mono (nhdsWithin_mono T fun _ (ht : T < _) ↦ ⟨ht.le, ht.ne'⟩)) hall
      have hsub2 : Icc (min T r₀) (max T r₀) ⊆ Ioi 0 := fun _ hs ↦
        (lt_min hT_pos (ha.trans_le hr₀)).trans_le hs.1
      exact hur₀ (eq_zero_on_Icc_of_isSturmLiouvilleSolOn continuousOn_const (hq.mono hsub2)
        (hu.mono hsub2) ⟨min_le_left _ _, le_max_left _ _⟩ huT hu₁T r₀
        ⟨min_le_right _ _, le_max_right _ _⟩).1
    obtain ⟨r₁, hr₁, hur₁⟩ := hne_T
    exact hnot ((isOscillatoryOn_iff_forall_exists_zero (hq.mono hsub) (hu.mono hsub)
      ⟨r₁, hr₁, hur₁⟩).2 fun M ↦ by
        set M' : ℝ := max r₁ M
        have hsubM : Icc T M' ⊆ Ioi 0 := fun _ hs ↦ hT_pos.trans_le hs.1
        have hfinM : {t ∈ Icc T M' | u t = 0}.Finite :=
          finite_zeros_on_Icc_of_isSturmLiouvilleSolOn (hq.mono hsubM) (hu.mono hsubM)
            ⟨r₁, ⟨hr₁, le_max_left r₁ M⟩, hur₁⟩
        obtain ⟨z, hz_mem, hz_not⟩ := (Set.Infinite.sdiff hinf hfinM).nonempty
        refine ⟨z, hz_mem.1, ?_, hz_mem.2⟩
        by_contra hle; push Not at hle
        exact hz_not ⟨⟨hz_mem.1, hle.trans (le_max_right r₁ M)⟩, hz_mem.2⟩)
  have hfin_a : {t ∈ Ici a | u t = 0}.Finite :=
    (hfin_aT.union hfin_T).subset fun t ht ↦
      (le_or_gt t T).imp (fun hle ↦ ⟨⟨ht.1, hle⟩, ht.2⟩) (fun hgt ↦ ⟨hgt.le, ht.2⟩)
  exact not_isOscillatoryOn_of_finite_zeros (hu.continuousOn_left.mono (Ici_subset_Ioi.2 ha))
    ordConnected_Ici hfin_a hosc

private lemma arch_constant_sign {u : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hcont : ContinuousOn u (Ioo a b)) (hno : ∀ t ∈ Ioo a b, u t ≠ 0) :
    ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ ∀ t ∈ Ioo a b, 0 < σ * u t := by
  let m : ℝ := (a + b) / 2
  have hm : m ∈ Ioo a b := ⟨by dsimp [m]; linarith, by dsimp [m]; linarith⟩
  have hume : u m ≠ 0 := hno m hm
  let σ : ℝ := if 0 < u m then 1 else -1
  have hσ_ne : σ ≠ 0 := by dsimp [σ]; split_ifs <;> norm_num
  have hm_pos : 0 < σ * u m := by
    dsimp [σ]; split_ifs with h
    · simpa using h
    · linarith [lt_of_le_of_ne (not_lt.1 h) hume]
  refine ⟨σ, by dsimp [σ]; split_ifs <;> simp, fun t ht ↦ ?_⟩
  by_contra hle; push Not at hle
  obtain ⟨c, hc, hc0⟩ := isPreconnected_Ioo.intermediate_value ht hm (hcont.const_mul σ)
    ⟨hle, hm_pos.le⟩
  exact hno c hc ((mul_eq_zero.1 hc0).resolve_left hσ_ne)

private lemma arch_pair_setup {q u u₁ : ℝ → ℝ} {ζ : ℕ → ℝ}
    (hq : ContinuousOn q (Ioi 0))
    (hu : IsSturmLiouvilleSolOn (fun _ ↦ 1) q u u₁ (Ioi 0))
    (hζ0 : ζ 0 = 0) (hmono : StrictMono ζ)
    (hiff : ∀ t ∈ Ioi 0, u t = 0 ↔ ∃ k : ℕ, 1 ≤ k ∧ ζ k = t) (k : ℕ) :
    ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
      (0 < -σ * u₁ (ζ (k + 1))) ∧
      (∀ t ∈ Ioo 0 (ζ (k + 1) - ζ k), 0 < σ * u (ζ (k + 1) - t)) ∧
      (∀ t ∈ Ioo 0 (ζ (k + 2) - ζ (k + 1)), 0 < -σ * u (ζ (k + 1) + t)) ∧
      (∀ b ∈ Ioo 0 (min (ζ (k + 1) - ζ k) (ζ (k + 2) - ζ (k + 1))),
        ContinuousOn (fun s ↦ q (ζ (k + 1) - s)) (Icc 0 b) ∧
        ContinuousOn (fun s ↦ q (ζ (k + 1) + s)) (Icc 0 b) ∧
        IsSturmLiouvilleSolOn (fun _ ↦ 1) (fun s ↦ q (ζ (k + 1) - s))
          (fun s ↦ σ * u (ζ (k + 1) - s)) (fun s ↦ -σ * u₁ (ζ (k + 1) - s)) (Icc 0 b) ∧
        IsSturmLiouvilleSolOn (fun _ ↦ 1) (fun s ↦ q (ζ (k + 1) + s))
          (fun s ↦ -σ * u (ζ (k + 1) + s)) (fun s ↦ -σ * u₁ (ζ (k + 1) + s)) (Icc 0 b)) := by
  have hζk_nn : 0 ≤ ζ k := hζ0 ▸ hmono.monotone (Nat.zero_le k)
  have hζ1_pos : 0 < ζ (k + 1) := hζ0 ▸ hmono (Nat.succ_pos k)
  have hk01 : ζ k < ζ (k + 1) := hmono (Nat.lt_succ_self k)
  have hk12 : ζ (k + 1) < ζ (k + 2) := hmono (Nat.lt_succ_self (k + 1))
  have hno : ∀ {m : ℕ}, ∀ t ∈ Ioo (ζ m) (ζ (m + 1)), u t ≠ 0 := fun {m} t ht hut ↦ by
    have hm_nn : 0 ≤ ζ m := hζ0 ▸ hmono.monotone (Nat.zero_le m)
    obtain ⟨j, _, hj⟩ := (hiff t (hm_nn.trans_lt ht.1)).1 hut
    have h1' : m < j := hmono.lt_iff_lt.1 (hj.symm ▸ ht.1)
    have h2' : j < m + 1 := hmono.lt_iff_lt.1 (hj.symm ▸ ht.2)
    omega
  have hu_k1 : u (ζ (k + 1)) = 0 := (hiff _ hζ1_pos).2 ⟨k + 1, Nat.succ_pos k, rfl⟩
  obtain ⟨σ, hσ, hpos_k⟩ := arch_constant_sign hk01
    (hu.continuousOn_left.mono fun _ ht ↦ hζk_nn.trans_lt ht.1) (hno (m := k))
  have hσ_ne : σ ≠ 0 := by rcases hσ with rfl | rfl <;> norm_num
  have hpos_v : ∀ t ∈ Ioo 0 (ζ (k + 1) - ζ k), 0 < σ * u (ζ (k + 1) - t) := fun t ht ↦
    hpos_k (ζ (k + 1) - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hmid : (ζ k + ζ (k + 1)) / 2 ∈ Ioo (ζ k) (ζ (k + 1)) := ⟨by linarith, by linarith⟩
  have hmid_pos : 0 < (ζ k + ζ (k + 1)) / 2 := hζk_nn.trans_lt hmid.1
  have hsub_mid : Icc ((ζ k + ζ (k + 1)) / 2) (ζ (k + 1)) ⊆ Ioi 0 := fun _ hs ↦
    hmid_pos.trans_le hs.1
  have hu₁_ne : u₁ (ζ (k + 1)) ≠ 0 := quasiDeriv_ne_zero_of_eq_zero continuousOn_const
    (hq.mono hsub_mid) (hu.mono hsub_mid)
    ⟨(ζ k + ζ (k + 1)) / 2, ⟨le_rfl, hmid.2.le⟩, hno _ hmid⟩
    (right_mem_Icc.2 hmid.2.le) hu_k1
  have hv_slope : Tendsto (fun t ↦ σ * u (ζ (k + 1) - t) / t) (𝓝[>] 0)
      (𝓝 (-σ * u₁ (ζ (k + 1)))) := by
    have hleft :=
      ((hu.hasDerivWithinAt_left hζ1_pos).hasDerivAt (Ioi_mem_nhds hζ1_pos)).const_mul σ
    rw [div_one] at hleft
    have hsub : HasDerivAt (fun s : ℝ ↦ ζ (k + 1) - s) (-1) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_sub (ζ (k + 1))
    have hcomp : HasDerivAt (fun s ↦ σ * u (ζ (k + 1) - s)) (-σ * u₁ (ζ (k + 1))) 0 :=
      (hleft.comp_of_eq 0 hsub (sub_zero _).symm).congr_deriv (by ring)
    refine ((hasDerivAt_iff_tendsto_slope.1 hcomp).mono_left
      (nhdsWithin_mono 0 fun _ ht ↦ ne_of_gt ht)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t _
    change slope (fun s ↦ σ * u (ζ (k + 1) - s)) 0 t = σ * u (ζ (k + 1) - t) / t
    rw [slope_def_field, sub_zero, sub_zero, hu_k1, mul_zero, sub_zero]
  have hv₁_nn : 0 ≤ -σ * u₁ (ζ (k + 1)) := ge_of_tendsto hv_slope <| by
    filter_upwards [Ioo_mem_nhdsGT (sub_pos.2 hk01)] with t ht
    exact div_nonneg (hpos_v t ht).le ht.1.le
  have hv₁_pos : 0 < -σ * u₁ (ζ (k + 1)) :=
    lt_of_le_of_ne hv₁_nn (mul_ne_zero (neg_ne_zero.2 hσ_ne) hu₁_ne).symm
  have hpos_w : ∀ t ∈ Ioo 0 (ζ (k + 2) - ζ (k + 1)), 0 < -σ * u (ζ (k + 1) + t) := by
    have hw_slope : Tendsto (fun t ↦ -σ * u (ζ (k + 1) + t) / t) (𝓝[>] 0)
        (𝓝 (-σ * u₁ (ζ (k + 1)))) := by
      have hleft :=
        ((hu.hasDerivWithinAt_left hζ1_pos).hasDerivAt (Ioi_mem_nhds hζ1_pos)).const_mul (-σ)
      rw [div_one] at hleft
      have hadd : HasDerivAt (fun s : ℝ ↦ ζ (k + 1) + s) 1 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).const_add (ζ (k + 1))
      have hcomp := (hleft.comp_of_eq 0 hadd (add_zero _).symm).congr_deriv (mul_one _)
      refine ((hasDerivAt_iff_tendsto_slope.1 hcomp).mono_left
        (nhdsWithin_mono 0 fun _ ht ↦ ne_of_gt ht)).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t _
      change slope (fun s ↦ -σ * u (ζ (k + 1) + s)) 0 t = -σ * u (ζ (k + 1) + t) / t
      rw [slope_def_field, sub_zero, add_zero, hu_k1, mul_zero, sub_zero]
    obtain ⟨t₀, ht₀_pos, ht₀_ioo⟩ :=
      ((hw_slope.eventually (Ioi_mem_nhds hv₁_pos)).and (Ioo_mem_nhdsGT (sub_pos.2 hk12))).exists
    have hwt₀_pos : 0 < -σ * u (ζ (k + 1) + t₀) := by
      simpa only [div_mul_cancel₀ _ ht₀_ioo.1.ne'] using mul_pos ht₀_pos ht₀_ioo.1
    intro t ht; by_contra hle; push Not at hle
    have hcont_w :
        ContinuousOn (fun s ↦ -σ * u (ζ (k + 1) + s)) (Ioo 0 (ζ (k + 2) - ζ (k + 1))) :=
      (hu.continuousOn_left.comp
        (continuousOn_const.add continuousOn_id :
          ContinuousOn (fun s ↦ ζ (k + 1) + s) (Ioo 0 (ζ (k + 2) - ζ (k + 1))))
        fun _ hs ↦ hζ1_pos.trans (lt_add_of_pos_right _ hs.1)).const_mul (-σ)
    obtain ⟨c, hc, hc0⟩ :=
      isPreconnected_Ioo.intermediate_value ht ht₀_ioo hcont_w ⟨hle, hwt₀_pos.le⟩
    exact hno (m := k + 1) (ζ (k + 1) + c) ⟨by linarith [hc.1], by linarith [hc.2]⟩
      ((mul_eq_zero.1 hc0).resolve_left (neg_ne_zero.2 hσ_ne))
  refine ⟨σ, hσ, hv₁_pos, hpos_v, hpos_w, fun b hb ↦ ?_⟩
  have hmap_sub : MapsTo (fun s ↦ ζ (k + 1) - s) (Icc 0 b) (Ioi 0) := fun s hs ↦ by
    have hlt : b < ζ (k + 1) - ζ k := lt_of_lt_of_le hb.2 (min_le_left _ _)
    have hs2 : s ≤ b := hs.2
    change 0 < ζ (k + 1) - s
    linarith [hs2, hlt, hζk_nn]
  have hmap_add : MapsTo (fun s ↦ ζ (k + 1) + s) (Icc 0 b) (Ioi 0) := fun s hs ↦
    hζ1_pos.trans_le (le_add_of_nonneg_right hs.1)
  have hmap_add' : MapsTo (fun s ↦ s + ζ (k + 1)) (Icc 0 b) (Ioi 0) := fun s hs ↦
    by simpa only [add_comm] using hmap_add hs
  refine ⟨hq.comp (continuousOn_const.sub continuousOn_id) hmap_sub,
    hq.comp (continuousOn_const.add continuousOn_id) hmap_add, ?_, ?_⟩
  · simpa only [neg_mul, mul_neg] using (isSturmLiouvilleSolOn_comp_sub hu hmap_sub).const_mul σ
  · have hcomp := isSturmLiouvilleSolOn_comp_add hu hmap_add'
    simpa only [add_comm _ (ζ (k + 1)), neg_mul] using hcomp.const_mul (-σ)

private lemma tendsto_arch_left_endpoint {u : ℝ → ℝ} {ζ : ℕ → ℝ}
    (hcont : ContinuousOn u (Ioi 0)) (hlim : Tendsto u (𝓝[>] 0) (𝓝 0))
    (hζ0 : ζ 0 = 0) (hmono : StrictMono ζ)
    (hiff : ∀ t ∈ Ioi 0, u t = 0 ↔ ∃ k : ℕ, 1 ≤ k ∧ ζ k = t) (σ : ℝ) (k : ℕ) :
    Tendsto (fun s ↦ σ * u (ζ (k + 1) - s)) (𝓝[<] (ζ (k + 1) - ζ k)) (𝓝 0) := by
  have hsub_lim : Tendsto (fun s ↦ ζ (k + 1) - s) (𝓝[<] (ζ (k + 1) - ζ k)) (𝓝[>] (ζ k)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨((continuousAt_const.sub continuousAt_id).tendsto.mono_left nhdsWithin_le_nhds).trans_eq
      (by simp), ?_⟩
    filter_upwards [self_mem_nhdsWithin] with s (hs : s < ζ (k + 1) - ζ k)
    change ζ k < ζ (k + 1) - s; linarith
  have hu_lim : Tendsto u (𝓝[>] (ζ k)) (𝓝 0) := by
    cases k with
    | zero => simpa only [hζ0] using hlim
    | succ k' =>
      have hpos : 0 < ζ (k' + 1) := hζ0 ▸ hmono (Nat.succ_pos k')
      have hzero : u (ζ (k' + 1)) = 0 := (hiff _ hpos).2 ⟨k' + 1, Nat.succ_pos k', rfl⟩
      rw [← hzero]
      exact (hcont (ζ (k' + 1)) hpos).tendsto.mono_left
        (nhdsWithin_mono (ζ (k' + 1)) fun _ (ht : ζ (k' + 1) < _) ↦ hpos.trans ht)
  simpa only [Function.comp_apply, mul_zero] using (hu_lim.comp hsub_lim).const_mul σ

private lemma abs_eq_of_sign_mul_pos {σ x : ℝ} (hσ : σ = 1 ∨ σ = -1) (hpos : 0 < σ * x) :
    |x| = σ * x := by
  have h1 : σ * (σ * x) = x := by rcases hσ with rfl | rfl <;> ring
  rcases hσ with rfl | rfl
  · rw [one_mul] at hpos ⊢; exact abs_of_pos hpos
  · rw [abs_of_neg (by linarith)]; ring

private lemma hasDerivAt_inverse_sub_barrier {c₀ L₂ Δ₀ x : ℝ} (hx : x < Δ₀) :
    HasDerivAt (fun s ↦ c₀ / (L₂ ^ 2 * (Δ₀ - s))) (c₀ / (L₂ ^ 2 * (Δ₀ - x) ^ 2)) x := by
  have hne : Δ₀ - x ≠ 0 := (sub_pos.2 hx).ne'
  by_cases hL : L₂ = 0
  · subst hL; simp [hasDerivAt_const]
  · have hd := (((hasDerivAt_id x).const_sub Δ₀).const_mul (L₂ ^ 2)).inv
      (mul_ne_zero (pow_ne_zero 2 hL) hne)
    refine ((hd.const_mul c₀).congr_of_eventuallyEq
      (Eventually.of_forall fun s ↦ div_eq_mul_inv c₀ (L₂ ^ 2 * (Δ₀ - s)))).congr_deriv ?_
    dsimp only [id_eq]; field_simp [hL, hne]

private lemma wronskian_lower_bound {q₁ q₂ v v₁ w w₁ : ℝ → ℝ} {b₀ Δ₀ : ℝ}
    (hb₀ : b₀ ∈ Ioo 0 Δ₀)
    (hv : ∀ b ∈ Ioo 0 Δ₀, IsSturmLiouvilleSolOn (fun _ ↦ 1) q₁ v v₁ (Icc 0 b))
    (hw : ∀ b ∈ Ioo 0 Δ₀, IsSturmLiouvilleSolOn (fun _ ↦ 1) q₂ w w₁ (Icc 0 b))
    (hv0 : v 0 = 0) (hw0 : w 0 = 0)
    (hv_pos : ∀ s ∈ Ioo 0 Δ₀, 0 < v s) (hw_pos : ∀ s ∈ Ioo 0 Δ₀, 0 < w s)
    (hq_lt : ∀ s ∈ Ioo 0 Δ₀, q₁ s < q₂ s) :
    let W : ℝ → ℝ := fun s ↦ v₁ s * w s - v s * w₁ s
    0 < W b₀ ∧ ∀ s ∈ Ico b₀ Δ₀, W b₀ ≤ W s := by
  intro W
  have hW_deriv : ∀ b ∈ Ioo 0 Δ₀, ∀ s ∈ Icc 0 b,
      HasDerivWithinAt W ((q₂ s - q₁ s) * v s * w s) (Icc 0 b) s := fun b hb s hs ↦ by
    have hvb := (hv b hb).hasDerivWithinAt_left hs; rw [div_one] at hvb
    have hwb := (hw b hb).hasDerivWithinAt_left hs; rw [div_one] at hwb
    exact (((hv b hb).hasDerivWithinAt_right hs).mul hwb |>.sub
      (hvb.mul ((hw b hb).hasDerivWithinAt_right hs))).congr_deriv (by ring)
  have hW0 : W 0 = 0 := by dsimp [W]; rw [hv0, hw0, mul_zero, zero_mul, sub_zero]
  have hW_sm : StrictMonoOn W (Icc 0 b₀) := strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc 0 b₀)
    (fun s hs ↦ (hW_deriv b₀ hb₀ s hs).continuousWithinAt)
    (fun s hs ↦ (hW_deriv b₀ hb₀ s (interior_subset hs)).mono interior_subset)
    (fun s hs ↦ by
      rw [interior_Icc] at hs
      exact mul_pos (mul_pos (sub_pos.2 (hq_lt s ⟨hs.1, hs.2.trans hb₀.2⟩))
        (hv_pos s ⟨hs.1, hs.2.trans hb₀.2⟩)) (hw_pos s ⟨hs.1, hs.2.trans hb₀.2⟩))
  have hc₀ : 0 < W b₀ := hW0 ▸ hW_sm (left_mem_Icc.2 hb₀.1.le) (right_mem_Icc.2 hb₀.1.le) hb₀.1
  refine ⟨hc₀, fun s hs ↦ ?_⟩
  rcases eq_or_lt_of_le hs.1 with rfl | hbs
  · exact le_rfl
  · have hs_ioo : s ∈ Ioo 0 Δ₀ := ⟨hb₀.1.trans hbs, hs.2⟩
    have hW_mono : MonotoneOn W (Icc b₀ s) :=
      monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc b₀ s)
        (fun t ht ↦ (hW_deriv s hs_ioo t ⟨hb₀.1.le.trans ht.1, ht.2⟩).continuousWithinAt.mono
          fun _ hr ↦ ⟨hb₀.1.le.trans hr.1, hr.2⟩)
        (fun t ht ↦ (hW_deriv s hs_ioo t ⟨hb₀.1.le.trans (interior_subset ht).1,
          (interior_subset ht).2⟩).mono (interior_subset.trans fun _ hr ↦
            ⟨hb₀.1.le.trans hr.1, hr.2⟩))
        (fun t ht ↦ by
          rw [interior_Icc] at ht
          exact mul_nonneg (mul_nonneg (sub_nonneg.2
            (hq_lt t ⟨hb₀.1.trans ht.1, ht.2.trans hs.2⟩).le)
            (hv_pos t ⟨hb₀.1.trans ht.1, ht.2.trans hs.2⟩).le)
            (hw_pos t ⟨hb₀.1.trans ht.1, ht.2.trans hs.2⟩).le)
    exact hW_mono (left_mem_Icc.2 hbs.le) (right_mem_Icc.2 hbs.le) hbs.le

private lemma monotoneOn_quotient_sub_barrier {q₁ q₂ v v₁ w w₁ : ℝ → ℝ} {b₀ Δ₀ : ℝ}
    (hb₀ : b₀ ∈ Ioo 0 Δ₀)
    (hv : ∀ b ∈ Ioo 0 Δ₀, IsSturmLiouvilleSolOn (fun _ ↦ 1) q₁ v v₁ (Icc 0 b))
    (hw : ∀ b ∈ Ioo 0 Δ₀, IsSturmLiouvilleSolOn (fun _ ↦ 1) q₂ w w₁ (Icc 0 b))
    (hw_pos : ∀ s ∈ Ioo 0 Δ₀, 0 < w s)
    {c₀ L₂ : ℝ} (hc₀ : 0 < c₀) (hL₂ : 0 < L₂)
    (hw_bd : ∀ s ∈ Ico b₀ Δ₀, w s ≤ L₂ * (Δ₀ - s))
    (hW_ge : ∀ s ∈ Ico b₀ Δ₀, c₀ ≤ v₁ s * w s - v s * w₁ s) :
    MonotoneOn (fun s ↦ v s / w s - c₀ / (L₂ ^ 2 * (Δ₀ - s))) (Ico b₀ Δ₀) := by
  intro s₁ hs₁ s₂ hs₂ hs₁₂
  rcases eq_or_lt_of_le hs₁₂ with rfl | hlt
  · exact le_rfl
  set b : ℝ := (s₂ + Δ₀) / 2
  have hb : b ∈ Ioo 0 Δ₀ :=
    ⟨by dsimp [b]; linarith [hb₀.1, hs₂.1, hs₂.2], by dsimp [b]; linarith [hs₂.2]⟩
  have hsub : Icc s₁ s₂ ⊆ Ioo 0 b := fun t ht ↦
    ⟨hb₀.1.trans_le (hs₁.1.trans ht.1), ht.2.trans_lt (by dsimp [b]; linarith [hs₂.2])⟩
  have hsub_icc : Icc s₁ s₂ ⊆ Icc 0 b := hsub.trans Ioo_subset_Icc_self
  have hG_cont : ContinuousOn (fun s ↦ v s / w s - c₀ / (L₂ ^ 2 * (Δ₀ - s))) (Icc s₁ s₂) := by
    refine ((hv b hb).continuousOn_left.mono hsub_icc |>.div
      ((hw b hb).continuousOn_left.mono hsub_icc) fun t ht ↦
        (hw_pos t ⟨(hsub ht).1, (hsub ht).2.trans hb.2⟩).ne').sub ?_
    exact continuousOn_const.div (continuousOn_const.mul (continuousOn_const.sub continuousOn_id))
      fun t ht ↦ mul_ne_zero (pow_ne_zero 2 hL₂.ne') (sub_pos.2 ((hsub ht).2.trans hb.2)).ne'
  have hG_mono : MonotoneOn (fun s ↦ v s / w s - c₀ / (L₂ ^ 2 * (Δ₀ - s))) (Icc s₁ s₂) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc s₁ s₂) hG_cont
      (f' := fun t ↦ (v₁ t * w t - v t * w₁ t) / w t ^ 2 - c₀ / (L₂ ^ 2 * (Δ₀ - t) ^ 2))
      (fun t ht ↦ ?_) fun t ht ↦ ?_
    · rw [interior_Icc] at ht
      have ht_ioo : t ∈ Ioo 0 b := hsub (Ioo_subset_Icc_self ht)
      have hnhds : Icc 0 b ∈ 𝓝 t := Icc_mem_nhds ht_ioo.1 ht_ioo.2
      have hvd : HasDerivAt v (v₁ t) t := by
        have h1 := ((hv b hb).hasDerivWithinAt_left (Ioo_subset_Icc_self ht_ioo)).hasDerivAt hnhds
        rwa [div_one] at h1
      have hwd : HasDerivAt w (w₁ t) t := by
        have h1 := ((hw b hb).hasDerivWithinAt_left (Ioo_subset_Icc_self ht_ioo)).hasDerivAt hnhds
        rwa [div_one] at h1
      have hwt_ne : w t ≠ 0 := (hw_pos t ⟨ht_ioo.1, ht_ioo.2.trans hb.2⟩).ne'
      exact ((hvd.div hwd hwt_ne).sub (hasDerivAt_inverse_sub_barrier
        (ht_ioo.2.trans hb.2))).hasDerivWithinAt
    · rw [interior_Icc] at ht
      have ht_ioo : t ∈ Ioo 0 b := hsub (Ioo_subset_Icc_self ht)
      have ht_Δ : t ∈ Ioo 0 Δ₀ := ⟨ht_ioo.1, ht_ioo.2.trans hb.2⟩
      have hwt_pos : 0 < w t := hw_pos t ht_Δ
      have hw_sq : w t ^ 2 ≤ L₂ ^ 2 * (Δ₀ - t) ^ 2 := by
        calc w t ^ 2 ≤ (L₂ * (Δ₀ - t)) ^ 2 :=
              pow_le_pow_left₀ hwt_pos.le (hw_bd t ⟨hs₁.1.trans ht.1.le, ht_Δ.2⟩) 2
          _ = L₂ ^ 2 * (Δ₀ - t) ^ 2 := by ring
      have h1 : c₀ / (L₂ ^ 2 * (Δ₀ - t) ^ 2) ≤ c₀ / w t ^ 2 :=
        div_le_div_of_nonneg_left hc₀.le (sq_pos_of_pos hwt_pos) hw_sq
      have h2 : c₀ / w t ^ 2 ≤ (v₁ t * w t - v t * w₁ t) / w t ^ 2 :=
        div_le_div_of_nonneg_right (hW_ge t ⟨hs₁.1.trans ht.1.le, ht_Δ.2⟩) (sq_nonneg _)
      linarith
  exact hG_mono (left_mem_Icc.2 hlt.le) (right_mem_Icc.2 hlt.le) hlt.le

private lemma exists_lip_upper_bound {q₂ w w₁ : ℝ → ℝ} {Δ₀ : ℝ} (hΔ₀ : 0 < Δ₀)
    (hw : IsSturmLiouvilleSolOn (fun _ ↦ 1) q₂ w w₁ (Icc 0 Δ₀))
    (hw_pos : ∀ s ∈ Ioo 0 Δ₀, 0 < w s) (hw0 : w 0 = 0) (hw_Δ : w Δ₀ = 0) :
    ∃ L₂ > 0, ∀ s ∈ Icc 0 Δ₀, w s ≤ L₂ * (Δ₀ - s) := by
  obtain ⟨xm, _, hxm⟩ := isCompact_Icc.exists_isMaxOn ⟨0, left_mem_Icc.2 hΔ₀.le⟩
    (hw.continuousOn_right.abs)
  refine ⟨max |w₁ xm| 1, zero_lt_one.trans_le (le_max_right _ _), fun s hs ↦ ?_⟩
  rcases eq_or_lt_of_le hs.2 with rfl | hs_lt
  · simp [hw_Δ]
  · obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope w w₁ hs_lt
      (hw.continuousOn_left.mono (Icc_subset_Icc hs.1 le_rfl)) fun t ht ↦ by
        have hwt := (hw.hasDerivWithinAt_left ⟨hs.1.trans ht.1.le, ht.2.le⟩).hasDerivAt
          (Icc_mem_nhds (hs.1.trans_lt ht.1) ht.2)
        rwa [div_one] at hwt
    have hbd : |w₁ ξ| ≤ max |w₁ xm| 1 :=
      (hxm ⟨hs.1.trans hξ.1.le, hξ.2.le⟩).trans (le_max_left _ _)
    have hneg_w : w Δ₀ - w s = -w s := by rw [hw_Δ, zero_sub]
    rw [hneg_w, eq_div_iff (sub_pos.2 hs_lt).ne'] at hslope
    have h1 : w s = -w₁ ξ * (Δ₀ - s) := by linarith
    have hws_nn : 0 ≤ w s := by
      rcases eq_or_lt_of_le hs.1 with rfl | hs0
      · rw [hw0]
      · exact (hw_pos s ⟨hs0, hs_lt⟩).le
    calc w s = |-w₁ ξ * (Δ₀ - s)| := by rw [← h1, abs_of_nonneg hws_nn]
      _ = |w₁ ξ| * (Δ₀ - s) := by rw [abs_mul, abs_neg, abs_of_pos (sub_pos.2 hs_lt)]
      _ ≤ max |w₁ xm| 1 * (Δ₀ - s) := mul_le_mul_of_nonneg_right hbd (sub_pos.2 hs_lt).le

private lemma gap_strictMono_contradiction {q₁ q₂ v v₁ w w₁ : ℝ → ℝ} {Δ₀ : ℝ}
    (hΔ₀ : 0 < Δ₀)
    (hv : ∀ b ∈ Ioo 0 Δ₀, IsSturmLiouvilleSolOn (fun _ ↦ 1) q₁ v v₁ (Icc 0 b))
    (hw : IsSturmLiouvilleSolOn (fun _ ↦ 1) q₂ w w₁ (Icc 0 Δ₀))
    (hv0 : v 0 = 0) (hw0 : w 0 = 0)
    (hv_pos : ∀ s ∈ Ioo 0 Δ₀, 0 < v s) (hw_pos : ∀ s ∈ Ioo 0 Δ₀, 0 < w s)
    (hw_Δ : w Δ₀ = 0) (hw₁_Δ : w₁ Δ₀ < 0)
    (hq_lt : ∀ s ∈ Ioo 0 Δ₀, q₁ s < q₂ s) (hv_lim : Tendsto v (𝓝[<] Δ₀) (𝓝 0)) : False := by
  set b₀ : ℝ := Δ₀ / 2
  have hb₀ : b₀ ∈ Ioo 0 Δ₀ := ⟨half_pos hΔ₀, half_lt_self hΔ₀⟩
  obtain ⟨hc₀_pos, hW_ge⟩ := wronskian_lower_bound hb₀ hv
    (fun b hb ↦ hw.mono (Icc_subset_Icc_right hb.2.le)) hv0 hw0 hv_pos hw_pos hq_lt
  set c₀ : ℝ := v₁ b₀ * w b₀ - v b₀ * w₁ b₀
  obtain ⟨L₂, hL₂_pos, hw_upper⟩ := exists_lip_upper_bound hΔ₀ hw hw_pos hw0 hw_Δ
  have hG_mono := monotoneOn_quotient_sub_barrier hb₀ hv
    (fun b hb ↦ hw.mono (Icc_subset_Icc_right hb.2.le)) hw_pos hc₀_pos hL₂_pos
    (fun s hs ↦ hw_upper s ⟨hb₀.1.le.trans hs.1, hs.2.le⟩) hW_ge
  set L₁ : ℝ := -w₁ Δ₀ / 2
  have hL₁_pos : 0 < L₁ := half_pos (neg_pos.2 hw₁_Δ)
  have hw_slope_lim : Tendsto (fun s ↦ w s / (Δ₀ - s)) (𝓝[<] Δ₀) (𝓝 (-w₁ Δ₀)) := by
    have hwd := hw.hasDerivWithinAt_left (right_mem_Icc.2 hΔ₀.le); rw [div_one] at hwd
    have hle_nhds : 𝓝[<] Δ₀ ≤ 𝓝[Icc 0 Δ₀ \ {Δ₀}] Δ₀ := nhdsWithin_le_iff.2
      (mem_of_superset (Ioo_mem_nhdsLT hΔ₀) fun _ hs ↦ ⟨Ioo_subset_Icc_self hs, hs.2.ne⟩)
    refine (((hasDerivWithinAt_iff_tendsto_slope.1 hwd).mono_left hle_nhds).neg).congr' ?_
    filter_upwards [Ioo_mem_nhdsLT hΔ₀] with s _
    change -slope w Δ₀ s = w s / (Δ₀ - s)
    rw [slope_def_field, hw_Δ, sub_zero, ← div_neg, neg_sub]
  obtain ⟨b₁', hb₁'_lt, hb₁'_sub⟩ := mem_nhdsLT_iff_exists_Ioo_subset.1
    (hw_slope_lim.eventually (Ioi_mem_nhds (show L₁ < -w₁ Δ₀ by dsimp [L₁]; linarith)))
  have hb₁'_lt' : b₁' < Δ₀ := hb₁'_lt
  set b₁ : ℝ := max b₀ ((b₁' + Δ₀) / 2)
  have hb₁ : b₁ ∈ Ico b₀ Δ₀ := ⟨le_max_left _ _, max_lt hb₀.2 (by linarith [hb₁'_lt'])⟩
  have hw_lower : ∀ s ∈ Ico b₁ Δ₀, L₁ * (Δ₀ - s) ≤ w s := fun s hs ↦ by
    have hs_mem : s ∈ Ioo b₁' Δ₀ :=
      ⟨lt_of_lt_of_le (by linarith [hb₁'_lt', le_max_right b₀ ((b₁' + Δ₀) / 2)]) hs.1, hs.2⟩
    exact (le_div_iff₀ (sub_pos.2 hs.2)).1 (le_of_lt (hb₁'_sub hs_mem))
  set C : ℝ := v b₁ / w b₁ - c₀ / (L₂ ^ 2 * (Δ₀ - b₁))
  have hv_lower : ∀ s ∈ Ico b₁ Δ₀, C * w s + c₀ * L₁ / L₂ ^ 2 ≤ v s := fun s hs ↦ by
    have hs_Δ : s ∈ Ioo 0 Δ₀ := ⟨hb₀.1.trans_le (hb₁.1.trans hs.1), hs.2⟩
    have hws_pos : 0 < w s := hw_pos s hs_Δ
    have hG_le : C ≤ v s / w s - c₀ / (L₂ ^ 2 * (Δ₀ - s)) :=
      hG_mono hb₁ ⟨hb₁.1.trans hs.1, hs.2⟩ hs.1
    have h1 : (C + c₀ / (L₂ ^ 2 * (Δ₀ - s))) * w s ≤ v s :=
      (le_div_iff₀ hws_pos).1 (by linarith)
    have h2 : c₀ * L₁ / L₂ ^ 2 ≤ c₀ / (L₂ ^ 2 * (Δ₀ - s)) * w s := by
      have heq : c₀ / (L₂ ^ 2 * (Δ₀ - s)) * w s = c₀ / L₂ ^ 2 * (w s / (Δ₀ - s)) := by
        field_simp
      rw [heq, show c₀ * L₁ / L₂ ^ 2 = c₀ / L₂ ^ 2 * L₁ by ring]
      exact mul_le_mul_of_nonneg_left ((le_div_iff₀ (sub_pos.2 hs.2)).2 (hw_lower s hs))
        (div_nonneg hc₀_pos.le (sq_nonneg L₂))
    linarith
  have hw_lim : Tendsto w (𝓝[<] Δ₀) (𝓝 0) := by
    have hc := (hw.continuousOn_left Δ₀ (right_mem_Icc.2 hΔ₀.le)).mono_left
      (nhdsWithin_le_iff.2 (mem_of_superset (Ioo_mem_nhdsLT hΔ₀) Ioo_subset_Icc_self))
    rwa [hw_Δ] at hc
  have hrhs_lim :
      Tendsto (fun s ↦ C * w s + c₀ * L₁ / L₂ ^ 2) (𝓝[<] Δ₀) (𝓝 (c₀ * L₁ / L₂ ^ 2)) := by
    simpa using (hw_lim.const_mul C).add_const (c₀ * L₁ / L₂ ^ 2)
  have hcontr : c₀ * L₁ / L₂ ^ 2 ≤ 0 :=
    le_of_tendsto_of_tendsto hrhs_lim hv_lim <|
      Filter.eventually_of_mem (Ioo_mem_nhdsLT hb₁.2) fun s hs ↦ hv_lower s ⟨hs.1.le, hs.2⟩
  exact hcontr.not_gt (div_pos (mul_pos hc₀_pos hL₁_pos) (sq_pos_of_pos hL₂_pos))

private lemma gap_strictAnti_contradiction {q₁ q₂ v v₁ w w₁ : ℝ → ℝ} {Δ₀ : ℝ}
    (hΔ₀ : 0 < Δ₀) (hq₁_nn : ∀ s ∈ Ioo 0 Δ₀, 0 ≤ q₁ s)
    (hv : ∀ b ∈ Ioo 0 Δ₀, IsSturmLiouvilleSolOn (fun _ ↦ 1) q₁ v v₁ (Icc 0 b))
    (hw : IsSturmLiouvilleSolOn (fun _ ↦ 1) q₂ w w₁ (Icc 0 Δ₀))
    (hv0 : v 0 = 0) (hw0 : w 0 = 0)
    (hv_pos : ∀ s ∈ Ioo 0 Δ₀, 0 < v s) (hw_pos : ∀ s ∈ Ioo 0 Δ₀, 0 < w s)
    (hw_Δ : w Δ₀ = 0) (hvw_lt : ∀ s ∈ Ioo 0 Δ₀, v s < w s)
    (hq_lt : ∀ s ∈ Ioo 0 Δ₀, q₂ s < q₁ s) (hv_lim : Tendsto v (𝓝[<] Δ₀) (𝓝 0)) : False := by
  set b₀ : ℝ := Δ₀ / 2
  have hb₀ : b₀ ∈ Ioo 0 Δ₀ := ⟨half_pos hΔ₀, half_lt_self hΔ₀⟩
  obtain ⟨hc₀_pos, hW_ge⟩ := wronskian_lower_bound hb₀
    (fun b hb ↦ hw.mono (Icc_subset_Icc_right hb.2.le)) hv hw0 hv0 hw_pos hv_pos hq_lt
  set c₀ : ℝ := w₁ b₀ * v b₀ - w b₀ * v₁ b₀
  obtain ⟨L₂, hL₂_pos, hw_upper⟩ := exists_lip_upper_bound hΔ₀ hw hw_pos hw0 hw_Δ
  have hv_upper : ∀ s ∈ Ico b₀ Δ₀, v s ≤ L₂ * (Δ₀ - s) := fun s hs ↦
    (hvw_lt s ⟨hb₀.1.trans_le hs.1, hs.2⟩).le.trans (hw_upper s ⟨hb₀.1.le.trans hs.1, hs.2.le⟩)
  have hG_mono := monotoneOn_quotient_sub_barrier hb₀
    (fun b hb ↦ hw.mono (Icc_subset_Icc_right hb.2.le)) hv hv_pos hc₀_pos hL₂_pos
    hv_upper hW_ge
  have hv_lower : ∀ s ∈ Ico b₀ Δ₀, v b₀ / (Δ₀ - b₀) * (Δ₀ - s) ≤ v s := fun s hs ↦ by
    rcases eq_or_lt_of_le hs.1 with rfl | hbs
    · field_simp [(sub_pos.2 hb₀.2).ne']; rfl
    · have hconc_t : ∀ t ∈ Ioo s Δ₀, (t - s) * v b₀ + (s - b₀) * v t ≤ (t - b₀) * v s :=
        fun t ht ↦ by
          set b : ℝ := (t + Δ₀) / 2
          have hb : b ∈ Ioo 0 Δ₀ :=
            ⟨by dsimp [b]; linarith [hb₀.1, hbs, ht.1], by dsimp [b]; linarith [ht.2]⟩
          have hsub_icc : Icc b₀ t ⊆ Ioo 0 b := fun r hr ↦
            ⟨hb₀.1.trans_le hr.1, hr.2.trans_lt (by dsimp [b]; linarith [ht.2])⟩
          have hv_b := hv b hb
          have hv₁_anti : AntitoneOn v₁ (Icc b₀ t) :=
            antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc b₀ t)
              (hv_b.continuousOn_right.mono (hsub_icc.trans Ioo_subset_Icc_self))
              (fun r hr ↦ (hv_b.hasDerivWithinAt_right (Ioo_subset_Icc_self (hsub_icc
                (interior_subset hr)))).mono (interior_subset.trans (hsub_icc.trans
                Ioo_subset_Icc_self)))
              (fun r hr ↦ by
                have hr_ioo := hsub_icc (interior_subset hr)
                have hr_Δ : r ∈ Ioo 0 Δ₀ := ⟨hr_ioo.1, hr_ioo.2.trans hb.2⟩
                exact neg_nonpos.2 (mul_nonneg (hq₁_nn r hr_Δ) (hv_pos r hr_Δ).le))
          obtain ⟨ξ₁, hξ₁, hsl₁⟩ := exists_hasDerivAt_eq_slope v v₁ hbs
            (hv_b.continuousOn_left.mono fun r hr ↦
              Ioo_subset_Icc_self (hsub_icc ⟨hr.1, hr.2.trans ht.1.le⟩))
            fun r hr ↦ by
              have h1 := (hv_b.hasDerivWithinAt_left (Ioo_subset_Icc_self
                (hsub_icc ⟨hr.1.le, hr.2.le.trans ht.1.le⟩))).hasDerivAt
                (Icc_mem_nhds (hsub_icc ⟨hr.1.le, hr.2.le.trans ht.1.le⟩).1
                  (hsub_icc ⟨hr.1.le, hr.2.le.trans ht.1.le⟩).2)
              rwa [div_one] at h1
          obtain ⟨ξ₂, hξ₂, hsl₂⟩ := exists_hasDerivAt_eq_slope v v₁ ht.1
            (hv_b.continuousOn_left.mono fun r hr ↦
              Ioo_subset_Icc_self (hsub_icc ⟨hbs.le.trans hr.1, hr.2⟩))
            fun r hr ↦ by
              have h1 := (hv_b.hasDerivWithinAt_left (Ioo_subset_Icc_self
                (hsub_icc ⟨hbs.le.trans hr.1.le, hr.2.le⟩))).hasDerivAt
                (Icc_mem_nhds (hsub_icc ⟨hbs.le.trans hr.1.le, hr.2.le⟩).1
                  (hsub_icc ⟨hbs.le.trans hr.1.le, hr.2.le⟩).2)
              rwa [div_one] at h1
          have hv₁_le : v₁ ξ₂ ≤ v₁ ξ₁ := hv₁_anti ⟨hξ₁.1.le, hξ₁.2.le.trans ht.1.le⟩
            ⟨hbs.le.trans hξ₂.1.le, hξ₂.2.le⟩ (hξ₁.2.trans hξ₂.1).le
          have hmul : (v t - v s) / (t - s) ≤ (v s - v b₀) / (s - b₀) := by linarith
          have hcross := (div_le_iff₀ (sub_pos.2 ht.1)).1 hmul
          rw [div_mul_eq_mul_div, le_div_iff₀ (sub_pos.2 hbs)] at hcross
          linarith
      have hLHS : Tendsto (fun t ↦ (t - s) * v b₀ + (s - b₀) * v t) (𝓝[<] Δ₀)
          (𝓝 ((Δ₀ - s) * v b₀)) := by
        simpa using ((tendsto_nhdsWithin_of_tendsto_nhds
          ((continuousAt_id.sub continuousAt_const).mul continuousAt_const)).add
            (hv_lim.const_mul (s - b₀)))
      have hRHS : Tendsto (fun t ↦ (t - b₀) * v s) (𝓝[<] Δ₀) (𝓝 ((Δ₀ - b₀) * v s)) :=
        tendsto_nhdsWithin_of_tendsto_nhds
          ((continuousAt_id.sub continuousAt_const).mul continuousAt_const)
      have hle_lim : (Δ₀ - s) * v b₀ ≤ (Δ₀ - b₀) * v s :=
        le_of_tendsto_of_tendsto hLHS hRHS
          (Filter.eventually_of_mem (Ioo_mem_nhdsLT hs.2) hconc_t)
      rw [div_mul_eq_mul_div, div_le_iff₀ (sub_pos.2 hb₀.2)]
      linarith
  set M_bd : ℝ := L₂ * (Δ₀ - b₀) / v b₀
  set C_anti : ℝ := w b₀ / v b₀ - c₀ / (L₂ ^ 2 * (Δ₀ - b₀))
  set B : ℝ := |M_bd| + |C_anti| + 1
  have hB_pos : 0 < B := by positivity
  set δ : ℝ := min ((Δ₀ - b₀) / 2) (c₀ / (2 * L₂ ^ 2 * B))
  have hδ_pos : 0 < δ := lt_min (half_pos (sub_pos.2 hb₀.2))
    (div_pos hc₀_pos (mul_pos (mul_pos (by norm_num) (sq_pos_of_pos hL₂_pos)) hB_pos))
  set s : ℝ := Δ₀ - δ
  have hs_ioo : s ∈ Ico b₀ Δ₀ :=
    ⟨by dsimp [s]; linarith [min_le_left ((Δ₀ - b₀) / 2) (c₀ / (2 * L₂ ^ 2 * B)), hb₀.2],
      by dsimp [s]; linarith⟩
  have hΔs_eq : Δ₀ - s = δ := by dsimp [s]; ring
  have hquo_upper : w s / v s ≤ M_bd := by
    have h1 := hw_upper s ⟨hb₀.1.le.trans hs_ioo.1, hs_ioo.2.le⟩
    have h2 : 0 < v b₀ / (Δ₀ - b₀) * (Δ₀ - s) :=
      mul_pos (div_pos (hv_pos b₀ hb₀) (sub_pos.2 hb₀.2)) (sub_pos.2 hs_ioo.2)
    have h3 : w s / v s ≤ (L₂ * (Δ₀ - s)) / (v b₀ / (Δ₀ - b₀) * (Δ₀ - s)) :=
      div_le_div₀ (mul_nonneg hL₂_pos.le (sub_pos.2 hs_ioo.2).le) h1 h2 (hv_lower s hs_ioo)
    have heq : (L₂ * (Δ₀ - s)) / (v b₀ / (Δ₀ - b₀) * (Δ₀ - s)) = M_bd := by
      dsimp [M_bd]; field_simp [(sub_pos.2 hs_ioo.2).ne', (sub_pos.2 hb₀.2).ne',
        (hv_pos b₀ hb₀).ne']
    exact h3.trans_eq heq
  have hquo_lower : C_anti + c₀ / (L₂ ^ 2 * (Δ₀ - s)) ≤ w s / v s := by
    have hG := hG_mono ⟨le_rfl, hb₀.2⟩ hs_ioo hs_ioo.1
    dsimp [C_anti] at hG ⊢; linarith
  have hbar_ge : 2 * B ≤ c₀ / (L₂ ^ 2 * (Δ₀ - s)) := by
    rw [hΔs_eq, le_div_iff₀ (mul_pos (sq_pos_of_pos hL₂_pos) hδ_pos)]
    have hδ_le : δ ≤ c₀ / (2 * L₂ ^ 2 * B) := min_le_right _ _
    have hmul : δ * (2 * L₂ ^ 2 * B) ≤ c₀ := (le_div_iff₀ (mul_pos (mul_pos (by norm_num)
      (sq_pos_of_pos hL₂_pos)) hB_pos)).1 hδ_le
    linarith
  have hcontr : 2 * B ≤ M_bd - C_anti := by linarith
  have hbound : M_bd - C_anti ≤ |M_bd| + |C_anti| := by
    calc M_bd - C_anti ≤ |M_bd - C_anti| := le_abs_self _
      _ ≤ |M_bd| + |C_anti| := abs_sub _ _
  dsimp [B] at hcontr; linarith

/-- **Sturm convexity with `u(0+) = 0` (nondecreasing potential).** For a continuous nondecreasing
potential `q` on `(0, ∞)` supporting an oscillatory solution `u` on `[a, ∞)` (`a > 0`) with
`u(0+) = 0`, the unique ascending zero sequence `0 = ζ₀ < ζ₁ < ...` satisfies nonincreasing zero
gaps `ζ (k + 2) - ζ (k + 1) ≤ ζ (k + 1) - ζ k` and pointwise arch decay
`|u (ζ (k + 1) + t)| ≤ |u (ζ (k + 1) - t)|` for `0 < t < ζ (k + 2) - ζ (k + 1)`. -/
theorem sturm_convexity_zero_of_monotoneOn {q u u₁ : ℝ → ℝ} {a : ℝ}
    (ha : 0 < a) (hq : ContinuousOn q (Ioi 0)) (hq_mono : MonotoneOn q (Ioi 0))
    (hu : IsSturmLiouvilleSolOn (fun _ ↦ 1) q u u₁ (Ioi 0))
    (hlim : Tendsto u (𝓝[>] 0) (𝓝 0)) (hosc : IsOscillatoryOn u (Ici a)) :
    ∃! ζ : ℕ → ℝ, ζ 0 = 0 ∧ StrictMono ζ ∧ Tendsto ζ atTop atTop ∧
      (∀ t ∈ Ioi 0, u t = 0 ↔ ∃ k : ℕ, 1 ≤ k ∧ ζ k = t) ∧
      (∀ k : ℕ, ζ (k + 2) - ζ (k + 1) ≤ ζ (k + 1) - ζ k) ∧
      (∀ k : ℕ, ∀ t ∈ Ioo 0 (ζ (k + 2) - ζ (k + 1)),
        |u (ζ (k + 1) + t)| ≤ |u (ζ (k + 1) - t)|) := by
  have hne := exists_ne_zero_Ici_of_isOscillatoryOn hosc
  have hfin : ∀ b > 0, {t ∈ Ioc 0 b | u t = 0}.Finite := fun b hb ↦
    finite_zeros_on_Ioc_of_bddAbove hb (hq.mono Ioc_subset_Ioi_self)
      ⟨q b, fun _ ht ↦ hq_mono ht.1 hb ht.2⟩ (hu.mono Ioc_subset_Ioi_self)
      (exists_ne_zero_on_Ioc_of_Ioi ha hb hq hu hne)
  obtain ⟨ζ, ⟨hζ0, hmono, hlim_ζ, hiff⟩, huniq⟩ :=
    existsUnique_zero_seq_with_zero ha hq hu hosc hfin
  have hgap : ∀ k : ℕ, ζ (k + 2) - ζ (k + 1) ≤ ζ (k + 1) - ζ k := fun k ↦ by
    by_contra hlt; push Not at hlt
    obtain ⟨σ, _, hv₁_pos, _, hpos_w, hsetup⟩ := arch_pair_setup hq hu hζ0 hmono hiff k
    set Δ₀ : ℝ := ζ (k + 1) - ζ k
    have hΔ₀_pos : 0 < Δ₀ := sub_pos.2 (hmono (Nat.lt_succ_self k))
    have hmin_eq : min Δ₀ (ζ (k + 2) - ζ (k + 1)) = Δ₀ := min_eq_left hlt.le
    have hvw_le : ∀ s ∈ Ioo 0 Δ₀, -σ * u (ζ (k + 1) + s) ≤ σ * u (ζ (k + 1) - s) := fun s hs ↦ by
      set b : ℝ := (s + Δ₀) / 2
      have hb : b ∈ Ioo 0 (min Δ₀ (ζ (k + 2) - ζ (k + 1))) :=
        ⟨by dsimp [b]; linarith [hs.1, hs.2], by rw [hmin_eq]; dsimp [b]; linarith [hs.2]⟩
      obtain ⟨hq₁, hq₂, hv_sol, hw_sol⟩ := hsetup b hb
      have hcmp := sturm_initial_comparison_le hb.1 hq₁ hq₂ hv_sol hw_sol
        (by simp [(hiff _ (hζ0 ▸ hmono (Nat.succ_pos k))).2 ⟨k + 1, Nat.succ_pos k, rfl⟩])
        (by simp [(hiff _ (hζ0 ▸ hmono (Nat.succ_pos k))).2 ⟨k + 1, Nat.succ_pos k, rfl⟩])
        (by simpa only [add_zero] using hv₁_pos) (by simp only [add_zero, sub_zero, le_rfl])
        (fun r hr ↦ hpos_w r ⟨hr.1, hr.2.trans (lt_of_lt_of_le hb.2 (min_le_right _ _))⟩)
        fun r hr ↦ hq_mono ((hζ0 ▸ hmono.monotone (Nat.zero_le k)).trans_lt
          (by linarith [hr.2.trans_lt (hmin_eq ▸ hb.2)]))
          ((hζ0 ▸ hmono (Nat.succ_pos k)).trans_le (le_add_of_nonneg_right hr.1))
          (by linarith [hr.1])
      exact hcmp.1 s ⟨hs.1, by dsimp [b]; linarith [hs.2]⟩
    have hw_lim : Tendsto (fun s ↦ -σ * u (ζ (k + 1) + s)) (𝓝[<] Δ₀)
        (𝓝 (-σ * u (ζ (k + 1) + Δ₀))) := by
      have hpos_arg : 0 < ζ (k + 1) + Δ₀ := add_pos (hζ0 ▸ hmono (Nat.succ_pos k)) hΔ₀_pos
      have hu_at : ContinuousAt u (ζ (k + 1) + Δ₀) :=
        (hu.continuousOn_left (ζ (k + 1) + Δ₀) hpos_arg).continuousAt (Ioi_mem_nhds hpos_arg)
      exact ((continuousAt_const.mul (hu_at.comp
        (continuousAt_const.add continuousAt_id))).tendsto).mono_left nhdsWithin_le_nhds
    have hv_lim := tendsto_arch_left_endpoint hu.continuousOn_left hlim hζ0 hmono hiff σ k
    have hle0 := le_of_tendsto_of_tendsto hw_lim hv_lim
      (Filter.eventually_of_mem (Ioo_mem_nhdsLT hΔ₀_pos) hvw_le)
    exact hle0.not_gt (hpos_w Δ₀ ⟨hΔ₀_pos, hlt⟩)
  have hpt : ∀ k : ℕ, ∀ t ∈ Ioo 0 (ζ (k + 2) - ζ (k + 1)),
      |u (ζ (k + 1) + t)| ≤ |u (ζ (k + 1) - t)| := fun k t ht ↦ by
    obtain ⟨σ, hσ, hv₁_pos, hpos_v, hpos_w, hsetup⟩ := arch_pair_setup hq hu hζ0 hmono hiff k
    have hmin_eq : min (ζ (k + 1) - ζ k) (ζ (k + 2) - ζ (k + 1)) = ζ (k + 2) - ζ (k + 1) :=
      min_eq_right (hgap k)
    set b : ℝ := (t + (ζ (k + 2) - ζ (k + 1))) / 2
    have hb : b ∈ Ioo 0 (min (ζ (k + 1) - ζ k) (ζ (k + 2) - ζ (k + 1))) :=
      ⟨by dsimp [b]; linarith [ht.1, ht.2], by rw [hmin_eq]; dsimp [b]; linarith [ht.2]⟩
    obtain ⟨hq₁, hq₂, hv_sol, hw_sol⟩ := hsetup b hb
    have hcmp := sturm_initial_comparison_le hb.1 hq₁ hq₂ hv_sol hw_sol
      (by simp [(hiff _ (hζ0 ▸ hmono (Nat.succ_pos k))).2 ⟨k + 1, Nat.succ_pos k, rfl⟩])
      (by simp [(hiff _ (hζ0 ▸ hmono (Nat.succ_pos k))).2 ⟨k + 1, Nat.succ_pos k, rfl⟩])
      (by simpa only [add_zero] using hv₁_pos) (by simp only [add_zero, sub_zero, le_rfl])
      (fun r hr ↦ hpos_w r ⟨hr.1, hr.2.trans (hmin_eq ▸ hb.2)⟩)
      fun r hr ↦ hq_mono ((hζ0 ▸ hmono.monotone (Nat.zero_le k)).trans_lt
        (by linarith [hr.2.trans_lt (lt_of_lt_of_le hb.2 (min_le_left _ _))]))
        ((hζ0 ▸ hmono (Nat.succ_pos k)).trans_le (le_add_of_nonneg_right hr.1))
        (by linarith [hr.1])
    have hvw := hcmp.1 t ⟨ht.1, by dsimp [b]; linarith [ht.2]⟩
    have hσneg : -σ = 1 ∨ -σ = -1 := by rcases hσ with rfl | rfl <;> simp
    rw [abs_eq_of_sign_mul_pos hσneg (hpos_w t ht),
      abs_eq_of_sign_mul_pos hσ (hpos_v t ⟨ht.1, ht.2.trans_le (hgap k)⟩)]
    exact hvw
  exact ⟨ζ, ⟨hζ0, hmono, hlim_ζ, hiff, hgap, hpt⟩,
    fun ζ' ⟨h1, h2, h3, h4, _, _⟩ ↦ huniq ζ' ⟨h1, h2, h3, h4⟩⟩

/-- **Sturm convexity with `u(0+) = 0` (strictly increasing potential).** Yields strict zero-gap
decrease `ζ (k + 2) - ζ (k + 1) < ζ (k + 1) - ζ k` and strict pointwise arch decay
`|u (ζ (k + 1) + t)| < |u (ζ (k + 1) - t)|` for `0 < t < ζ (k + 2) - ζ (k + 1)`. -/
theorem sturm_convexity_zero_of_strictMonoOn {q u u₁ : ℝ → ℝ} {a : ℝ}
    (ha : 0 < a) (hq : ContinuousOn q (Ioi 0)) (hq_smono : StrictMonoOn q (Ioi 0))
    (hu : IsSturmLiouvilleSolOn (fun _ ↦ 1) q u u₁ (Ioi 0))
    (hlim : Tendsto u (𝓝[>] 0) (𝓝 0)) (hosc : IsOscillatoryOn u (Ici a)) :
    ∃! ζ : ℕ → ℝ, ζ 0 = 0 ∧ StrictMono ζ ∧ Tendsto ζ atTop atTop ∧
      (∀ t ∈ Ioi 0, u t = 0 ↔ ∃ k : ℕ, 1 ≤ k ∧ ζ k = t) ∧
      (∀ k : ℕ, ζ (k + 2) - ζ (k + 1) < ζ (k + 1) - ζ k) ∧
      (∀ k : ℕ, ∀ t ∈ Ioo 0 (ζ (k + 2) - ζ (k + 1)),
        |u (ζ (k + 1) + t)| < |u (ζ (k + 1) - t)|) := by
  obtain ⟨ζ, ⟨hζ0, hmono, hlim_ζ, hiff, hgap_le, _⟩, huniq⟩ :=
    sturm_convexity_zero_of_monotoneOn ha hq hq_smono.monotoneOn hu hlim hosc
  have hgap : ∀ k : ℕ, ζ (k + 2) - ζ (k + 1) < ζ (k + 1) - ζ k := fun k ↦ by
    refine lt_of_le_of_ne (hgap_le k) fun hEq ↦ ?_
    obtain ⟨σ, hσ, hv₁_pos, hpos_v, hpos_w, hsetup⟩ := arch_pair_setup hq hu hζ0 hmono hiff k
    set Δ₀ : ℝ := ζ (k + 1) - ζ k
    have hΔ₀_pos : 0 < Δ₀ := sub_pos.2 (hmono (Nat.lt_succ_self k))
    have hmin_eq : min Δ₀ (ζ (k + 2) - ζ (k + 1)) = Δ₀ := by rw [← hEq, min_self]
    have hpos_w' : ∀ s ∈ Ioo 0 Δ₀, 0 < -σ * u (ζ (k + 1) + s) := fun s hs ↦
      hpos_w s ⟨hs.1, hEq.symm ▸ hs.2⟩
    have hmap_add : MapsTo (fun s ↦ s + ζ (k + 1)) (Icc 0 Δ₀) (Ioi 0) := fun s hs ↦
      (hζ0 ▸ hmono (Nat.succ_pos k)).trans_le (le_add_of_nonneg_left hs.1)
    have hw_sol : IsSturmLiouvilleSolOn (fun _ ↦ 1) (fun s ↦ q (ζ (k + 1) + s))
        (fun s ↦ -σ * u (ζ (k + 1) + s)) (fun s ↦ -σ * u₁ (ζ (k + 1) + s)) (Icc 0 Δ₀) := by
      have hcomp := isSturmLiouvilleSolOn_comp_add hu hmap_add
      simpa only [add_comm _ (ζ (k + 1)), neg_mul] using hcomp.const_mul (-σ)
    have hζ2_eq : ζ (k + 1) + Δ₀ = ζ (k + 2) := by dsimp [Δ₀]; linarith
    have hw_Δ : -σ * u (ζ (k + 1) + Δ₀) = 0 := by
      rw [hζ2_eq, (hiff _ (hζ0 ▸ hmono (Nat.succ_pos (k + 1)))).2 ⟨k + 2, by omega, rfl⟩,
        mul_zero]
    have hσ_ne : σ ≠ 0 := by rcases hσ with rfl | rfl <;> norm_num
    have hw₁_le : -σ * u₁ (ζ (k + 1) + Δ₀) ≤ 0 := by
      have hwd := hw_sol.hasDerivWithinAt_left (right_mem_Icc.2 hΔ₀_pos.le); rw [div_one] at hwd
      have hle_nhds : 𝓝[<] Δ₀ ≤ 𝓝[Icc 0 Δ₀ \ {Δ₀}] Δ₀ := nhdsWithin_le_iff.2
        (mem_of_superset (Ioo_mem_nhdsLT hΔ₀_pos) fun _ hs ↦ ⟨Ioo_subset_Icc_self hs, hs.2.ne⟩)
      have hsl := (hasDerivWithinAt_iff_tendsto_slope.1 hwd).mono_left hle_nhds
      refine le_of_tendsto hsl <| Filter.eventually_of_mem (Ioo_mem_nhdsLT hΔ₀_pos) fun s hs ↦ ?_
      change slope (fun r ↦ -σ * u (ζ (k + 1) + r)) Δ₀ s ≤ 0
      rw [slope_def_field, hw_Δ, sub_zero]
      exact div_nonpos_of_nonneg_of_nonpos (hpos_w' s hs).le (sub_nonpos.2 hs.2.le)
    have hw₁_ne : -σ * u₁ (ζ (k + 1) + Δ₀) ≠ 0 := by
      rw [hζ2_eq]
      have hm_mid : (ζ (k + 1) + ζ (k + 2)) / 2 ∈ Ioo (ζ (k + 1)) (ζ (k + 2)) :=
        ⟨by linarith [hmono (Nat.lt_succ_self (k + 1))],
         by linarith [hmono (Nat.lt_succ_self (k + 1))]⟩
      have hsub_mid : Icc ((ζ (k + 1) + ζ (k + 2)) / 2) (ζ (k + 2)) ⊆ Ioi 0 := fun _ hs ↦
        ((hζ0 ▸ hmono (Nat.succ_pos k)).trans hm_mid.1).trans_le hs.1
      have hne_mid : u ((ζ (k + 1) + ζ (k + 2)) / 2) ≠ 0 := by
        intro h0
        have hpos_m : 0 < -σ * u ((ζ (k + 1) + ζ (k + 2)) / 2) :=
          hpos_w ((ζ (k + 2) - ζ (k + 1)) / 2) ⟨half_pos (sub_pos.2
            (hmono (Nat.lt_succ_self (k + 1)))), half_lt_self (sub_pos.2
              (hmono (Nat.lt_succ_self (k + 1))))⟩ |>.trans_eq (by ring_nf)
        rw [h0, mul_zero] at hpos_m; exact lt_irrefl 0 hpos_m
      have hu₁2 := quasiDeriv_ne_zero_of_eq_zero continuousOn_const (hq.mono hsub_mid)
        (hu.mono hsub_mid) ⟨(ζ (k + 1) + ζ (k + 2)) / 2, ⟨le_rfl, hm_mid.2.le⟩, hne_mid⟩
        (right_mem_Icc.2 hm_mid.2.le) ((hiff _ (hζ0 ▸ hmono (Nat.succ_pos (k + 1)))).2
          ⟨k + 2, by omega, rfl⟩)
      exact mul_ne_zero (neg_ne_zero.2 hσ_ne) hu₁2
    have hq_lt : ∀ s ∈ Ioo 0 Δ₀, q (ζ (k + 1) - s) < q (ζ (k + 1) + s) := fun s hs ↦
      hq_smono ((hζ0 ▸ hmono.monotone (Nat.zero_le k)).trans_lt (by linarith [hs.2]))
        ((hζ0 ▸ hmono (Nat.succ_pos k)).trans (by linarith [hs.1])) (by linarith [hs.1])
    exact gap_strictMono_contradiction hΔ₀_pos
      (fun b hb ↦ (hsetup b ⟨hb.1, hmin_eq.symm ▸ hb.2⟩).2.2.1) hw_sol
      (by simp [(hiff _ (hζ0 ▸ hmono (Nat.succ_pos k))).2 ⟨k + 1, Nat.succ_pos k, rfl⟩])
      (by simp [(hiff _ (hζ0 ▸ hmono (Nat.succ_pos k))).2 ⟨k + 1, Nat.succ_pos k, rfl⟩])
      hpos_v hpos_w' hw_Δ (lt_of_le_of_ne hw₁_le hw₁_ne) hq_lt
      (tendsto_arch_left_endpoint hu.continuousOn_left hlim hζ0 hmono hiff σ k)
  have hpt : ∀ k : ℕ, ∀ t ∈ Ioo 0 (ζ (k + 2) - ζ (k + 1)),
      |u (ζ (k + 1) + t)| < |u (ζ (k + 1) - t)| := fun k t ht ↦ by
    obtain ⟨σ, hσ, hv₁_pos, hpos_v, hpos_w, hsetup⟩ := arch_pair_setup hq hu hζ0 hmono hiff k
    have hmin_eq : min (ζ (k + 1) - ζ k) (ζ (k + 2) - ζ (k + 1)) = ζ (k + 2) - ζ (k + 1) :=
      min_eq_right (hgap k).le
    set b : ℝ := (t + (ζ (k + 2) - ζ (k + 1))) / 2
    have hb : b ∈ Ioo 0 (min (ζ (k + 1) - ζ k) (ζ (k + 2) - ζ (k + 1))) :=
      ⟨by dsimp [b]; linarith [ht.1, ht.2], by rw [hmin_eq]; dsimp [b]; linarith [ht.2]⟩
    obtain ⟨hq₁, hq₂, hv_sol, hw_sol⟩ := hsetup b hb
    have hcmp := sturm_initial_comparison_lt hb.1 hq₁ hq₂ hv_sol hw_sol
      (by simp [(hiff _ (hζ0 ▸ hmono (Nat.succ_pos k))).2 ⟨k + 1, Nat.succ_pos k, rfl⟩])
      (by simp [(hiff _ (hζ0 ▸ hmono (Nat.succ_pos k))).2 ⟨k + 1, Nat.succ_pos k, rfl⟩])
      (by simpa only [add_zero] using hv₁_pos) (by simp only [add_zero, sub_zero, le_rfl])
      (fun r hr ↦ hpos_w r ⟨hr.1, hr.2.trans (hmin_eq ▸ hb.2)⟩)
      fun r hr ↦ hq_smono ((hζ0 ▸ hmono.monotone (Nat.zero_le k)).trans_lt
        (by linarith [hr.2.trans (lt_of_lt_of_le hb.2 (min_le_left _ _))]))
        ((hζ0 ▸ hmono (Nat.succ_pos k)).trans (by linarith [hr.1]))
        (by linarith [hr.1])
    have hvw := hcmp.1 t ⟨ht.1, by dsimp [b]; linarith [ht.2]⟩
    have hσneg : -σ = 1 ∨ -σ = -1 := by rcases hσ with rfl | rfl <;> simp
    rw [abs_eq_of_sign_mul_pos hσneg (hpos_w t ht),
      abs_eq_of_sign_mul_pos hσ (hpos_v t ⟨ht.1, ht.2.trans (hgap k)⟩)]
    exact hvw
  exact ⟨ζ, ⟨hζ0, hmono, hlim_ζ, hiff, hgap, hpt⟩,
    fun ζ' ⟨h1, h2, h3, h4, h5, h6⟩ ↦
      huniq ζ' ⟨h1, h2, h3, h4, fun k ↦ (h5 k).le, fun k t ht ↦ (h6 k t ht).le⟩⟩

/-- **Sturm convexity with `u(0+) = 0` (nonincreasing potential).** Assuming finite zeros in
every `(0, b]` (guaranteed e.g. by Kneser `(B1)` or Hille `(B2)` non-oscillation near `0+`), yields
nondecreasing zero gaps `ζ (k + 1) - ζ k ≤ ζ (k + 2) - ζ (k + 1)` and pointwise arch growth
`|u (ζ (k + 1) - t)| ≤ |u (ζ (k + 1) + t)|` for `0 < t < ζ (k + 1) - ζ k`. -/
theorem sturm_convexity_zero_of_antitoneOn {q u u₁ : ℝ → ℝ} {a : ℝ}
    (ha : 0 < a) (hq : ContinuousOn q (Ioi 0)) (hq_anti : AntitoneOn q (Ioi 0))
    (hu : IsSturmLiouvilleSolOn (fun _ ↦ 1) q u u₁ (Ioi 0))
    (hosc : IsOscillatoryOn u (Ici a))
    (hfin : ∀ b > 0, {t ∈ Ioc 0 b | u t = 0}.Finite) :
    ∃! ζ : ℕ → ℝ, ζ 0 = 0 ∧ StrictMono ζ ∧ Tendsto ζ atTop atTop ∧
      (∀ t ∈ Ioi 0, u t = 0 ↔ ∃ k : ℕ, 1 ≤ k ∧ ζ k = t) ∧
      (∀ k : ℕ, ζ (k + 1) - ζ k ≤ ζ (k + 2) - ζ (k + 1)) ∧
      (∀ k : ℕ, ∀ t ∈ Ioo 0 (ζ (k + 1) - ζ k),
        |u (ζ (k + 1) - t)| ≤ |u (ζ (k + 1) + t)|) := by
  obtain ⟨ζ, ⟨hζ0, hmono, hlim_ζ, hiff⟩, huniq⟩ :=
    existsUnique_zero_seq_with_zero ha hq hu hosc hfin
  have hgap : ∀ k : ℕ, ζ (k + 1) - ζ k ≤ ζ (k + 2) - ζ (k + 1) := fun k ↦ by
    by_contra hlt; push Not at hlt
    obtain ⟨σ, _, hv₁_pos, hpos_v, _, hsetup⟩ := arch_pair_setup hq hu hζ0 hmono hiff k
    set Δ₁ : ℝ := ζ (k + 2) - ζ (k + 1)
    have hΔ₁_pos : 0 < Δ₁ := sub_pos.2 (hmono (Nat.lt_succ_self (k + 1)))
    have hmin_eq : min (ζ (k + 1) - ζ k) Δ₁ = Δ₁ := min_eq_right hlt.le
    have hwv_le : ∀ s ∈ Ioo 0 Δ₁, σ * u (ζ (k + 1) - s) ≤ -σ * u (ζ (k + 1) + s) := fun s hs ↦ by
      set b : ℝ := (s + Δ₁) / 2
      have hb : b ∈ Ioo 0 (min (ζ (k + 1) - ζ k) Δ₁) :=
        ⟨by dsimp [b]; linarith [hs.1, hs.2], by rw [hmin_eq]; dsimp [b]; linarith [hs.2]⟩
      obtain ⟨hq₁, hq₂, hv_sol, hw_sol⟩ := hsetup b hb
      have hcmp := sturm_initial_comparison_le hb.1 hq₂ hq₁ hw_sol hv_sol
        (by simp [(hiff _ (hζ0 ▸ hmono (Nat.succ_pos k))).2 ⟨k + 1, Nat.succ_pos k, rfl⟩])
        (by simp [(hiff _ (hζ0 ▸ hmono (Nat.succ_pos k))).2 ⟨k + 1, Nat.succ_pos k, rfl⟩])
        (by simpa only [sub_zero] using hv₁_pos) (by simp only [add_zero, sub_zero, le_rfl])
        (fun r hr ↦ hpos_v r ⟨hr.1, hr.2.trans (lt_of_lt_of_le hb.2 (min_le_left _ _))⟩)
        fun r hr ↦ hq_anti ((hζ0 ▸ hmono.monotone (Nat.zero_le k)).trans_lt
          (by linarith [hr.2.trans_lt (hmin_eq ▸ hb.2), hlt]))
          ((hζ0 ▸ hmono (Nat.succ_pos k)).trans_le (le_add_of_nonneg_right hr.1))
          (by linarith [hr.1])
      exact hcmp.1 s ⟨hs.1, by dsimp [b]; linarith [hs.2]⟩
    have hv_lim : Tendsto (fun s ↦ σ * u (ζ (k + 1) - s)) (𝓝[<] Δ₁)
        (𝓝 (σ * u (ζ (k + 1) - Δ₁))) := by
      have hpos_arg : 0 < ζ (k + 1) - Δ₁ :=
        (hζ0 ▸ hmono.monotone (Nat.zero_le k)).trans_lt (by linarith [hlt])
      have hu_at : ContinuousAt u (ζ (k + 1) - Δ₁) :=
        (hu.continuousOn_left (ζ (k + 1) - Δ₁) hpos_arg).continuousAt (Ioi_mem_nhds hpos_arg)
      exact ((continuousAt_const.mul (hu_at.comp
        (continuousAt_const.sub continuousAt_id))).tendsto).mono_left nhdsWithin_le_nhds
    have hw_lim : Tendsto (fun s ↦ -σ * u (ζ (k + 1) + s)) (𝓝[<] Δ₁) (𝓝 0) := by
      have hpos_arg : 0 < ζ (k + 1) + Δ₁ := add_pos (hζ0 ▸ hmono (Nat.succ_pos k)) hΔ₁_pos
      have hΔ12 : ζ (k + 1) + Δ₁ = ζ (k + 2) := by dsimp [Δ₁]; linarith
      have hu_at : ContinuousAt u (ζ (k + 1) + Δ₁) :=
        (hu.continuousOn_left (ζ (k + 1) + Δ₁) hpos_arg).continuousAt (Ioi_mem_nhds hpos_arg)
      have hz : -σ * u (ζ (k + 1) + Δ₁) = 0 := by
        rw [hΔ12, (hiff _ (hζ0 ▸ hmono (Nat.succ_pos (k + 1)))).2 ⟨k + 2, by omega, rfl⟩,
          mul_zero]
      rw [← hz]
      exact ((continuousAt_const.mul (hu_at.comp
        (continuousAt_const.add continuousAt_id))).tendsto).mono_left nhdsWithin_le_nhds
    have hle0 := le_of_tendsto_of_tendsto hv_lim hw_lim
      (Filter.eventually_of_mem (Ioo_mem_nhdsLT hΔ₁_pos) hwv_le)
    exact hle0.not_gt (hpos_v Δ₁ ⟨hΔ₁_pos, hlt⟩)
  have hpt : ∀ k : ℕ, ∀ t ∈ Ioo 0 (ζ (k + 1) - ζ k),
      |u (ζ (k + 1) - t)| ≤ |u (ζ (k + 1) + t)| := fun k t ht ↦ by
    obtain ⟨σ, hσ, hv₁_pos, hpos_v, hpos_w, hsetup⟩ := arch_pair_setup hq hu hζ0 hmono hiff k
    have hmin_eq : min (ζ (k + 1) - ζ k) (ζ (k + 2) - ζ (k + 1)) = ζ (k + 1) - ζ k :=
      min_eq_left (hgap k)
    set b : ℝ := (t + (ζ (k + 1) - ζ k)) / 2
    have hb : b ∈ Ioo 0 (min (ζ (k + 1) - ζ k) (ζ (k + 2) - ζ (k + 1))) :=
      ⟨by dsimp [b]; linarith [ht.1, ht.2], by rw [hmin_eq]; dsimp [b]; linarith [ht.2]⟩
    obtain ⟨hq₁, hq₂, hv_sol, hw_sol⟩ := hsetup b hb
    have hcmp := sturm_initial_comparison_le hb.1 hq₂ hq₁ hw_sol hv_sol
      (by simp [(hiff _ (hζ0 ▸ hmono (Nat.succ_pos k))).2 ⟨k + 1, Nat.succ_pos k, rfl⟩])
      (by simp [(hiff _ (hζ0 ▸ hmono (Nat.succ_pos k))).2 ⟨k + 1, Nat.succ_pos k, rfl⟩])
      (by simpa only [sub_zero] using hv₁_pos) (by simp only [add_zero, sub_zero, le_rfl])
      (fun r hr ↦ hpos_v r ⟨hr.1, hr.2.trans (hmin_eq ▸ hb.2)⟩)
      fun r hr ↦ hq_anti ((hζ0 ▸ hmono.monotone (Nat.zero_le k)).trans_lt
        (by linarith [hr.2.trans_lt (hmin_eq ▸ hb.2)]))
        ((hζ0 ▸ hmono (Nat.succ_pos k)).trans_le (le_add_of_nonneg_right hr.1))
        (by linarith [hr.1])
    have hwv := hcmp.1 t ⟨ht.1, by dsimp [b]; linarith [ht.2]⟩
    have hσneg : -σ = 1 ∨ -σ = -1 := by rcases hσ with rfl | rfl <;> simp
    rw [abs_eq_of_sign_mul_pos hσ (hpos_v t ht),
      abs_eq_of_sign_mul_pos hσneg (hpos_w t ⟨ht.1, ht.2.trans_le (hgap k)⟩)]
    exact hwv
  exact ⟨ζ, ⟨hζ0, hmono, hlim_ζ, hiff, hgap, hpt⟩,
    fun ζ' ⟨h1, h2, h3, h4, _, _⟩ ↦ huniq ζ' ⟨h1, h2, h3, h4⟩⟩

/-- **Sturm convexity with `u(0+) = 0` (strictly decreasing potential).** Assuming `u(0+) = 0`
and finite zeros in every `(0, b]`, yields `q > 0` on `(0, ∞)`, strict zero-gap growth
`ζ (k + 1) - ζ k < ζ (k + 2) - ζ (k + 1)`, and strict pointwise arch growth
`|u (ζ (k + 1) - t)| < |u (ζ (k + 1) + t)|` for `0 < t < ζ (k + 1) - ζ k`. -/
theorem sturm_convexity_zero_of_strictAntiOn {q u u₁ : ℝ → ℝ} {a : ℝ}
    (ha : 0 < a) (hq : ContinuousOn q (Ioi 0)) (hq_santi : StrictAntiOn q (Ioi 0))
    (hu : IsSturmLiouvilleSolOn (fun _ ↦ 1) q u u₁ (Ioi 0))
    (hlim : Tendsto u (𝓝[>] 0) (𝓝 0)) (hosc : IsOscillatoryOn u (Ici a))
    (hfin : ∀ b > 0, {t ∈ Ioc 0 b | u t = 0}.Finite) :
    ∃! ζ : ℕ → ℝ, ζ 0 = 0 ∧ StrictMono ζ ∧ Tendsto ζ atTop atTop ∧
      (∀ t ∈ Ioi 0, u t = 0 ↔ ∃ k : ℕ, 1 ≤ k ∧ ζ k = t) ∧
      (∀ k : ℕ, ζ (k + 1) - ζ k < ζ (k + 2) - ζ (k + 1)) ∧
      (∀ k : ℕ, ∀ t ∈ Ioo 0 (ζ (k + 1) - ζ k),
        |u (ζ (k + 1) - t)| < |u (ζ (k + 1) + t)|) := by
  have hq_pos := pos_of_antitoneOn_of_isOscillatoryOn ha hq hq_santi.antitoneOn hu hosc
  obtain ⟨ζ, ⟨hζ0, hmono, hlim_ζ, hiff, hgap_le, _⟩, huniq⟩ :=
    sturm_convexity_zero_of_antitoneOn ha hq hq_santi.antitoneOn hu hosc hfin
  have hgap : ∀ k : ℕ, ζ (k + 1) - ζ k < ζ (k + 2) - ζ (k + 1) := fun k ↦ by
    refine lt_of_le_of_ne (hgap_le k) fun hEq ↦ ?_
    obtain ⟨σ, _, hv₁_pos, hpos_v, hpos_w, hsetup⟩ := arch_pair_setup hq hu hζ0 hmono hiff k
    set Δ₀ : ℝ := ζ (k + 1) - ζ k
    have hΔ₀_pos : 0 < Δ₀ := sub_pos.2 (hmono (Nat.lt_succ_self k))
    have hmin_eq : min Δ₀ (ζ (k + 2) - ζ (k + 1)) = Δ₀ := by rw [hEq, min_self]
    have hpos_w' : ∀ s ∈ Ioo 0 Δ₀, 0 < -σ * u (ζ (k + 1) + s) := fun s hs ↦
      hpos_w s ⟨hs.1, hEq ▸ hs.2⟩
    have hmap_add : MapsTo (fun s ↦ s + ζ (k + 1)) (Icc 0 Δ₀) (Ioi 0) := fun s hs ↦
      (hζ0 ▸ hmono (Nat.succ_pos k)).trans_le (le_add_of_nonneg_left hs.1)
    have hw_sol : IsSturmLiouvilleSolOn (fun _ ↦ 1) (fun s ↦ q (ζ (k + 1) + s))
        (fun s ↦ -σ * u (ζ (k + 1) + s)) (fun s ↦ -σ * u₁ (ζ (k + 1) + s)) (Icc 0 Δ₀) := by
      have hcomp := isSturmLiouvilleSolOn_comp_add hu hmap_add
      simpa only [add_comm _ (ζ (k + 1)), neg_mul] using hcomp.const_mul (-σ)
    have hζ2_eq : ζ (k + 1) + Δ₀ = ζ (k + 2) := by dsimp [Δ₀]; linarith
    have hw_Δ : -σ * u (ζ (k + 1) + Δ₀) = 0 := by
      rw [hζ2_eq, (hiff _ (hζ0 ▸ hmono (Nat.succ_pos (k + 1)))).2 ⟨k + 2, by omega, rfl⟩,
        mul_zero]
    have hvw_lt : ∀ s ∈ Ioo 0 Δ₀, σ * u (ζ (k + 1) - s) < -σ * u (ζ (k + 1) + s) := fun s hs ↦ by
      set b : ℝ := (s + Δ₀) / 2
      have hb : b ∈ Ioo 0 (min Δ₀ (ζ (k + 2) - ζ (k + 1))) :=
        ⟨by dsimp [b]; linarith [hs.1, hs.2], by rw [hmin_eq]; dsimp [b]; linarith [hs.2]⟩
      obtain ⟨hq₁, hq₂, hv_sol, hw_sol_b⟩ := hsetup b hb
      have hcmp := sturm_initial_comparison_lt hb.1 hq₂ hq₁ hw_sol_b hv_sol
        (by simp [(hiff _ (hζ0 ▸ hmono (Nat.succ_pos k))).2 ⟨k + 1, Nat.succ_pos k, rfl⟩])
        (by simp [(hiff _ (hζ0 ▸ hmono (Nat.succ_pos k))).2 ⟨k + 1, Nat.succ_pos k, rfl⟩])
        (by simpa only [sub_zero] using hv₁_pos) (by simp only [add_zero, sub_zero, le_rfl])
        (fun r hr ↦ hpos_v r ⟨hr.1, hr.2.trans (hmin_eq ▸ hb.2)⟩)
        fun r hr ↦ hq_santi ((hζ0 ▸ hmono.monotone (Nat.zero_le k)).trans_lt
          (by linarith [hr.2.trans (lt_of_lt_of_le hb.2 (min_le_left _ _))]))
          ((hζ0 ▸ hmono (Nat.succ_pos k)).trans (by linarith [hr.1])) (by linarith [hr.1])
      exact hcmp.1 s ⟨hs.1, by dsimp [b]; linarith [hs.2]⟩
    have hq₁_nn : ∀ s ∈ Ioo 0 Δ₀, 0 ≤ q (ζ (k + 1) - s) := fun s hs ↦
      (hq_pos _ ((hζ0 ▸ hmono.monotone (Nat.zero_le k)).trans_lt (by linarith [hs.2]))).le
    have hq_lt : ∀ s ∈ Ioo 0 Δ₀, q (ζ (k + 1) + s) < q (ζ (k + 1) - s) := fun s hs ↦
      hq_santi ((hζ0 ▸ hmono.monotone (Nat.zero_le k)).trans_lt (by linarith [hs.2]))
        ((hζ0 ▸ hmono (Nat.succ_pos k)).trans (by linarith [hs.1])) (by linarith [hs.1])
    exact gap_strictAnti_contradiction hΔ₀_pos hq₁_nn
      (fun b hb ↦ (hsetup b ⟨hb.1, hmin_eq.symm ▸ hb.2⟩).2.2.1) hw_sol
      (by simp [(hiff _ (hζ0 ▸ hmono (Nat.succ_pos k))).2 ⟨k + 1, Nat.succ_pos k, rfl⟩])
      (by simp [(hiff _ (hζ0 ▸ hmono (Nat.succ_pos k))).2 ⟨k + 1, Nat.succ_pos k, rfl⟩])
      hpos_v hpos_w' hw_Δ hvw_lt hq_lt
      (tendsto_arch_left_endpoint hu.continuousOn_left hlim hζ0 hmono hiff σ k)
  have hpt : ∀ k : ℕ, ∀ t ∈ Ioo 0 (ζ (k + 1) - ζ k),
      |u (ζ (k + 1) - t)| < |u (ζ (k + 1) + t)| := fun k t ht ↦ by
    obtain ⟨σ, hσ, hv₁_pos, hpos_v, hpos_w, hsetup⟩ := arch_pair_setup hq hu hζ0 hmono hiff k
    have hmin_eq : min (ζ (k + 1) - ζ k) (ζ (k + 2) - ζ (k + 1)) = ζ (k + 1) - ζ k :=
      min_eq_left (hgap k).le
    set b : ℝ := (t + (ζ (k + 1) - ζ k)) / 2
    have hb : b ∈ Ioo 0 (min (ζ (k + 1) - ζ k) (ζ (k + 2) - ζ (k + 1))) :=
      ⟨by dsimp [b]; linarith [ht.1, ht.2], by rw [hmin_eq]; dsimp [b]; linarith [ht.2]⟩
    obtain ⟨hq₁, hq₂, hv_sol, hw_sol⟩ := hsetup b hb
    have hcmp := sturm_initial_comparison_lt hb.1 hq₂ hq₁ hw_sol hv_sol
      (by simp [(hiff _ (hζ0 ▸ hmono (Nat.succ_pos k))).2 ⟨k + 1, Nat.succ_pos k, rfl⟩])
      (by simp [(hiff _ (hζ0 ▸ hmono (Nat.succ_pos k))).2 ⟨k + 1, Nat.succ_pos k, rfl⟩])
      (by simpa only [sub_zero] using hv₁_pos) (by simp only [add_zero, sub_zero, le_rfl])
      (fun r hr ↦ hpos_v r ⟨hr.1, hr.2.trans (hmin_eq ▸ hb.2)⟩)
      fun r hr ↦ hq_santi ((hζ0 ▸ hmono.monotone (Nat.zero_le k)).trans_lt
        (by linarith [hr.2.trans (hmin_eq ▸ hb.2)]))
        ((hζ0 ▸ hmono (Nat.succ_pos k)).trans (by linarith [hr.1])) (by linarith [hr.1])
    have hwv := hcmp.1 t ⟨ht.1, by dsimp [b]; linarith [ht.2]⟩
    have hσneg : -σ = 1 ∨ -σ = -1 := by rcases hσ with rfl | rfl <;> simp
    rw [abs_eq_of_sign_mul_pos hσ (hpos_v t ht),
      abs_eq_of_sign_mul_pos hσneg (hpos_w t ⟨ht.1, ht.2.trans (hgap k)⟩)]
    exact hwv
  exact ⟨ζ, ⟨hζ0, hmono, hlim_ζ, hiff, hgap, hpt⟩,
    fun ζ' ⟨h1, h2, h3, h4, h5, h6⟩ ↦
      huniq ζ' ⟨h1, h2, h3, h4, fun k ↦ (h5 k).le, fun k t ht ↦ (h6 k t ht).le⟩⟩

/-! ### 4. Arch Maximum Comparisons -/

private lemma continuousOn_arch_abs {u : ℝ → ℝ} {ζ : ℕ → ℝ}
    (hcont : ContinuousOn u (Ioi 0)) (hlim : Tendsto u (𝓝[>] 0) (𝓝 0))
    (hζ0 : ζ 0 = 0) (hmono : StrictMono ζ) (k : ℕ) :
    ContinuousOn (fun t ↦ |if t = 0 then 0 else u t|) (Icc (ζ k) (ζ (k + 1))) := by
  let f : ℝ → ℝ := fun t ↦ |if t = 0 then 0 else u t|
  have hfeq : ∀ {s : ℝ}, s ≠ 0 → f s = |u s| := fun hs ↦ by
    dsimp only [f]; rw [ite_eq_right fun h ↦ absurd h hs]
  cases k with
  | zero =>
    have hζ1 : 0 < ζ 1 := hζ0 ▸ hmono (Nat.succ_pos 0)
    intro x hx
    rw [hζ0] at hx
    rcases eq_or_lt_of_le hx.1 with rfl | hx_pos
    · have hf0 : f 0 = 0 := by simp [f]
      have hf_lim : Tendsto f (𝓝[>] 0) (𝓝 0) :=
        (by simpa only [abs_zero] using hlim.abs : Tendsto (fun t ↦ |u t|) (𝓝[>] 0) (𝓝 0)).congr'
          (eventually_of_mem self_mem_nhdsWithin fun t (ht : 0 < t) ↦ (hfeq ht.ne').symm)
      have hsing : Tendsto f (𝓝[({0} : Set ℝ)] 0) (𝓝 0) := by
        rw [nhdsWithin_singleton, tendsto_pure_left]; intro _ hs
        simpa [hf0] using mem_of_mem_nhds hs
      have hunion : Icc (0 : ℝ) (ζ 1) = {0} ∪ Ioc 0 (ζ 1) := by
        ext t; simp only [mem_Icc, mem_union, mem_singleton_iff, mem_Ioc]
        exact ⟨fun ⟨h1, h2⟩ ↦ (eq_or_lt_of_le h1).elim (fun h ↦ Or.inl h.symm)
            fun h ↦ Or.inr ⟨h, h2⟩,
          fun h ↦ h.elim (fun h0 ↦ ⟨h0 ▸ le_rfl, h0 ▸ hζ1.le⟩) fun ⟨h1, h2⟩ ↦ ⟨h1.le, h2⟩⟩
      change Tendsto f (𝓝[Icc (ζ 0) (ζ (0 + 1))] 0) (𝓝 (f 0))
      rw [hf0, hζ0, zero_add, hunion, nhdsWithin_union]
      exact hsing.sup (hf_lim.mono_left (nhdsWithin_mono 0 fun _ ht ↦ ht.1))
    · have hu_at : ContinuousAt (fun t ↦ |u t|) x :=
        ((hcont x hx_pos).continuousAt (Ioi_mem_nhds hx_pos)).abs
      refine hu_at.continuousWithinAt.congr_of_eventuallyEq
        (eventually_of_mem (nhdsWithin_le_nhds (Ioi_mem_nhds hx_pos))
          fun _ (ht : 0 < _) ↦ hfeq ht.ne')
        (hfeq hx_pos.ne')
  | succ k' =>
    have hpos : 0 < ζ (k' + 1) := hζ0 ▸ hmono (Nat.succ_pos k')
    have hsub : Icc (ζ (k' + 1)) (ζ (k' + 1 + 1)) ⊆ Ioi 0 := fun _ ht ↦ hpos.trans_le ht.1
    exact ((hcont.mono hsub).abs).congr fun _ ht ↦ hfeq (hsub ht).ne'

private lemma exists_interior_archMax {u : ℝ → ℝ} {ζ : ℕ → ℝ}
    (hcont : ContinuousOn u (Ioi 0)) (hlim : Tendsto u (𝓝[>] 0) (𝓝 0))
    (hζ0 : ζ 0 = 0) (hmono : StrictMono ζ)
    (hzero : ∀ k : ℕ, u (ζ (k + 1)) = 0)
    (hpos : ∀ k : ℕ, ∃ t ∈ Ioo (ζ k) (ζ (k + 1)), u t ≠ 0) (k : ℕ) :
    ∃ t ∈ Ioo (ζ k) (ζ (k + 1)),
      |u t| = sSup ((fun s ↦ |if s = 0 then 0 else u s|) '' Icc (ζ k) (ζ (k + 1))) := by
  let f : ℝ → ℝ := fun s ↦ |if s = 0 then 0 else u s|
  have hcont_k := continuousOn_arch_abs hcont hlim hζ0 hmono k
  have hne : (Icc (ζ k) (ζ (k + 1))).Nonempty :=
    ⟨ζ k, left_mem_Icc.2 (hmono (Nat.lt_succ_self k)).le⟩
  obtain ⟨t, ht_icc, ht_max⟩ := isCompact_Icc.exists_isMaxOn hne hcont_k
  have hbdd : BddAbove (f '' Icc (ζ k) (ζ (k + 1))) :=
    (isCompact_Icc.image_of_continuousOn hcont_k).bddAbove
  have hsSup : f t = sSup (f '' Icc (ζ k) (ζ (k + 1))) :=
    le_antisymm (le_csSup hbdd ⟨t, ht_icc, rfl⟩)
      (csSup_le (hne.image f) fun _ ⟨s, hs, hEq⟩ ↦ hEq ▸ ht_max hs)
  obtain ⟨t₀, ht₀, hut₀⟩ := hpos k
  have ht₀_pos : 0 < t₀ := (hζ0 ▸ hmono.monotone (Nat.zero_le k)).trans_lt ht₀.1
  have hft_pos : 0 < f t :=
    (abs_pos.2 hut₀).trans_le ((by simp [f, ht₀_pos.ne'] : |u t₀| = f t₀).le.trans
      (ht_max (Ioo_subset_Icc_self ht₀)))
  have ht_ne_l : t ≠ ζ k := fun hEq ↦ lt_irrefl 0 <| hEq ▸ hft_pos |>.trans_eq <| by
    cases k with
    | zero => simp [f, hζ0]
    | succ k' => simp [f, (hζ0 ▸ hmono (Nat.succ_pos k')).ne', hzero k']
  have ht_ne_r : t ≠ ζ (k + 1) := fun hEq ↦ lt_irrefl 0 <| hEq ▸ hft_pos |>.trans_eq <| by
    simp [f, (hζ0 ▸ hmono (Nat.succ_pos k)).ne', hzero k]
  have ht_ioo : t ∈ Ioo (ζ k) (ζ (k + 1)) :=
    ⟨lt_of_le_of_ne ht_icc.1 ht_ne_l.symm, lt_of_le_of_ne ht_icc.2 ht_ne_r⟩
  exact ⟨t, ht_ioo, by
    simpa [f, ((hζ0 ▸ hmono.monotone (Nat.zero_le k)).trans_lt ht_ioo.1).ne'] using hsSup⟩

private lemma le_archMax_of_mem {u : ℝ → ℝ} {ζ : ℕ → ℝ}
    (hcont : ContinuousOn u (Ioi 0)) (hlim : Tendsto u (𝓝[>] 0) (𝓝 0))
    (hζ0 : ζ 0 = 0) (hmono : StrictMono ζ) {k : ℕ} {r : ℝ}
    (hr : r ∈ Icc (ζ k) (ζ (k + 1))) (hr_pos : 0 < r) :
    |u r| ≤ sSup ((fun s ↦ |if s = 0 then 0 else u s|) '' Icc (ζ k) (ζ (k + 1))) := by
  have hbdd := (isCompact_Icc.image_of_continuousOn
    (continuousOn_arch_abs hcont hlim hζ0 hmono k)).bddAbove
  simpa [hr_pos.ne'] using le_csSup hbdd ⟨r, hr, rfl⟩

/-- Nonincreasing arch suprema from nonincreasing zero gaps and pointwise arch decay. -/
theorem sturm_archMax_antitone_of_pointwise_le {u : ℝ → ℝ} {ζ : ℕ → ℝ}
    (hcont : ContinuousOn u (Ioi 0)) (hlim : Tendsto u (𝓝[>] 0) (𝓝 0))
    (hζ0 : ζ 0 = 0) (hmono : StrictMono ζ)
    (hzero : ∀ k : ℕ, u (ζ (k + 1)) = 0)
    (hpos : ∀ k : ℕ, ∃ t ∈ Ioo (ζ k) (ζ (k + 1)), u t ≠ 0)
    (hgap : ∀ k : ℕ, ζ (k + 2) - ζ (k + 1) ≤ ζ (k + 1) - ζ k)
    (hpt : ∀ k : ℕ, ∀ t ∈ Ioo 0 (ζ (k + 2) - ζ (k + 1)),
      |u (ζ (k + 1) + t)| ≤ |u (ζ (k + 1) - t)|) :
    Antitone fun k : ℕ ↦
      sSup ((fun s ↦ |if s = 0 then 0 else u s|) '' Icc (ζ k) (ζ (k + 1))) :=
  antitone_nat_of_succ_le fun k ↦ by
    obtain ⟨t, ht_ioo, ht_eq⟩ := exists_interior_archMax hcont hlim hζ0 hmono hzero hpos (k + 1)
    set δ : ℝ := t - ζ (k + 1)
    have hδ : δ ∈ Ioo 0 (ζ (k + 2) - ζ (k + 1)) := ⟨sub_pos.2 ht_ioo.1, sub_lt_sub_right ht_ioo.2 _⟩
    have hpt_δ := (show ζ (k + 1) + δ = t by ring) ▸ hpt k δ hδ
    exact ht_eq ▸ hpt_δ.trans (le_archMax_of_mem hcont hlim hζ0 hmono
      ⟨by dsimp [δ]; linarith [hgap k, hδ.2], by linarith [hδ.1]⟩
      ((hζ0 ▸ hmono.monotone (Nat.zero_le k)).trans_lt (by dsimp [δ]; linarith [hgap k, hδ.2])))

/-- Strictly decreasing arch suprema from strictly decreasing zero gaps and strict pointwise arch
decay. -/
theorem sturm_archMax_strictAnti_of_pointwise_lt {u : ℝ → ℝ} {ζ : ℕ → ℝ}
    (hcont : ContinuousOn u (Ioi 0)) (hlim : Tendsto u (𝓝[>] 0) (𝓝 0))
    (hζ0 : ζ 0 = 0) (hmono : StrictMono ζ)
    (hzero : ∀ k : ℕ, u (ζ (k + 1)) = 0)
    (hpos : ∀ k : ℕ, ∃ t ∈ Ioo (ζ k) (ζ (k + 1)), u t ≠ 0)
    (hgap : ∀ k : ℕ, ζ (k + 2) - ζ (k + 1) < ζ (k + 1) - ζ k)
    (hpt : ∀ k : ℕ, ∀ t ∈ Ioo 0 (ζ (k + 2) - ζ (k + 1)),
      |u (ζ (k + 1) + t)| < |u (ζ (k + 1) - t)|) :
    StrictAnti fun k : ℕ ↦
      sSup ((fun s ↦ |if s = 0 then 0 else u s|) '' Icc (ζ k) (ζ (k + 1))) :=
  strictAnti_nat_of_succ_lt fun k ↦ by
    obtain ⟨t, ht_ioo, ht_eq⟩ := exists_interior_archMax hcont hlim hζ0 hmono hzero hpos (k + 1)
    set δ : ℝ := t - ζ (k + 1)
    have hδ : δ ∈ Ioo 0 (ζ (k + 2) - ζ (k + 1)) := ⟨sub_pos.2 ht_ioo.1, sub_lt_sub_right ht_ioo.2 _⟩
    have hpt_δ := (show ζ (k + 1) + δ = t by ring) ▸ hpt k δ hδ
    exact ht_eq ▸ hpt_δ.trans_le (le_archMax_of_mem hcont hlim hζ0 hmono
      ⟨by dsimp [δ]; linarith [hgap k, hδ.2], by linarith [hδ.1]⟩
      ((hζ0 ▸ hmono.monotone (Nat.zero_le k)).trans_lt (by dsimp [δ]; linarith [hgap k, hδ.2])))

/-- Nondecreasing arch suprema from nondecreasing zero gaps and pointwise arch growth. -/
theorem sturm_archMax_monotone_of_pointwise_le {u : ℝ → ℝ} {ζ : ℕ → ℝ}
    (hcont : ContinuousOn u (Ioi 0)) (hlim : Tendsto u (𝓝[>] 0) (𝓝 0))
    (hζ0 : ζ 0 = 0) (hmono : StrictMono ζ)
    (hzero : ∀ k : ℕ, u (ζ (k + 1)) = 0)
    (hpos : ∀ k : ℕ, ∃ t ∈ Ioo (ζ k) (ζ (k + 1)), u t ≠ 0)
    (hgap : ∀ k : ℕ, ζ (k + 1) - ζ k ≤ ζ (k + 2) - ζ (k + 1))
    (hpt : ∀ k : ℕ, ∀ t ∈ Ioo 0 (ζ (k + 1) - ζ k),
      |u (ζ (k + 1) - t)| ≤ |u (ζ (k + 1) + t)|) :
    Monotone fun k : ℕ ↦
      sSup ((fun s ↦ |if s = 0 then 0 else u s|) '' Icc (ζ k) (ζ (k + 1))) :=
  monotone_nat_of_le_succ fun k ↦ by
    obtain ⟨t, ht_ioo, ht_eq⟩ := exists_interior_archMax hcont hlim hζ0 hmono hzero hpos k
    set δ : ℝ := ζ (k + 1) - t
    have hδ : δ ∈ Ioo 0 (ζ (k + 1) - ζ k) := ⟨sub_pos.2 ht_ioo.2, sub_lt_sub_left ht_ioo.1 _⟩
    have hpt_δ := (show ζ (k + 1) - δ = t by ring) ▸ hpt k δ hδ
    exact ht_eq ▸ hpt_δ.trans (le_archMax_of_mem hcont hlim hζ0 hmono
      ⟨by linarith [hδ.1], by dsimp [δ]; linarith [hgap k, hδ.2]⟩
      ((hζ0 ▸ hmono (Nat.succ_pos k)).trans (by linarith [hδ.1])))

/-- Strictly increasing arch suprema from strictly increasing zero gaps and strict pointwise arch
growth. -/
theorem sturm_archMax_strictMono_of_pointwise_lt {u : ℝ → ℝ} {ζ : ℕ → ℝ}
    (hcont : ContinuousOn u (Ioi 0)) (hlim : Tendsto u (𝓝[>] 0) (𝓝 0))
    (hζ0 : ζ 0 = 0) (hmono : StrictMono ζ)
    (hzero : ∀ k : ℕ, u (ζ (k + 1)) = 0)
    (hpos : ∀ k : ℕ, ∃ t ∈ Ioo (ζ k) (ζ (k + 1)), u t ≠ 0)
    (hgap : ∀ k : ℕ, ζ (k + 1) - ζ k < ζ (k + 2) - ζ (k + 1))
    (hpt : ∀ k : ℕ, ∀ t ∈ Ioo 0 (ζ (k + 1) - ζ k),
      |u (ζ (k + 1) - t)| < |u (ζ (k + 1) + t)|) :
    StrictMono fun k : ℕ ↦
      sSup ((fun s ↦ |if s = 0 then 0 else u s|) '' Icc (ζ k) (ζ (k + 1))) :=
  strictMono_nat_of_lt_succ fun k ↦ by
    obtain ⟨t, ht_ioo, ht_eq⟩ := exists_interior_archMax hcont hlim hζ0 hmono hzero hpos k
    set δ : ℝ := ζ (k + 1) - t
    have hδ : δ ∈ Ioo 0 (ζ (k + 1) - ζ k) := ⟨sub_pos.2 ht_ioo.2, sub_lt_sub_left ht_ioo.1 _⟩
    have hpt_δ := (show ζ (k + 1) - δ = t by ring) ▸ hpt k δ hδ
    exact ht_eq ▸ hpt_δ.trans_le (le_archMax_of_mem hcont hlim hζ0 hmono
      ⟨by linarith [hδ.1], by dsimp [δ]; linarith [hgap k, hδ.2]⟩
      ((hζ0 ▸ hmono (Nat.succ_pos k)).trans (by linarith [hδ.1])))

end ZeroLimitConvexity

/-! ### 5. Concrete Oscillation and Sharpness Witnesses -/

section OscillationWitnesses

/-- `Real.sin` is oscillatory on `Ioi 0`. -/
theorem isOscillatoryOn_sin_Ioi : IsOscillatoryOn Real.sin (Ioi 0) := by
  have hsol : IsSturmLiouvilleSolOn (fun _ ↦ 1) (fun _ ↦ 1)
      Real.sin Real.cos (Ici (Real.pi / 2)) := by
    rw [isSturmLiouvilleSolOn_iff]; intro t _
    exact ⟨zero_lt_one, by simpa only [div_one] using (Real.hasDerivAt_sin t).hasDerivWithinAt,
      by simpa only [one_mul] using (Real.hasDerivAt_cos t).hasDerivWithinAt⟩
  have hlim : Tendsto (fun b ↦ ∫ _ in (Real.pi / 2)..b, (1 : ℝ)) atTop atTop := by
    have hfun : (fun b : ℝ ↦ ∫ _ in (Real.pi / 2)..b, (1 : ℝ)) = fun b ↦ b - Real.pi / 2 := by
      ext b; simp [intervalIntegral.integral_const]
    rw [hfun]; exact tendsto_atTop_add_const_right atTop (-(Real.pi / 2)) tendsto_id
  have hosc := hsol.isOscillatoryOn_of_fite_tendsto (half_pos Real.pi_pos) continuousOn_const
    (fun _ _ ↦ zero_le_one) ⟨Real.pi / 2, le_rfl, by simp⟩ hlim
  exact hosc.mono (Ici_subset_Ioi.2 (half_pos Real.pi_pos))

/-- Critical Euler witness: `t ^ (1 / 2)` solves `u'' + (1 / (4 t ^ 2)) u = 0` on `Ioi 0` and is
not oscillatory, demonstrating sharpness of the `1 / 4` threshold in Kneser's and Hille's
criteria. -/
theorem euler_nonoscillatory_witness :
    IsSturmLiouvilleSolOn (fun _ ↦ 1) (fun t ↦ 1 / (4 * t ^ 2))
      (fun t ↦ t ^ (1 / 2 : ℝ)) (fun t ↦ (1 / 2 : ℝ) * t ^ (-1 / 2 : ℝ)) (Ioi 0) ∧
    ¬ IsOscillatoryOn (fun t ↦ t ^ (1 / 2 : ℝ)) (Ioi 0) :=
  ⟨isSturmLiouvilleSolOn_sqrt (Ioi 0) Subset.rfl,
    not_isOscillatoryOn_of_finite_zeros
      ((isSturmLiouvilleSolOn_sqrt (Ioi 0) Subset.rfl).continuousOn_left) ordConnected_Ioi
      (Set.finite_empty.subset fun _ ⟨ht, h0⟩ ↦ (Real.rpow_pos_of_pos ht _).ne' h0)⟩

/-- `Real.exp` solves `u'' - u = 0` (`q ≡ -1 ≤ 0`) on `Ioi 0` and is not oscillatory. -/
theorem not_isOscillatoryOn_exp : ¬ IsOscillatoryOn Real.exp (Ioi 0) :=
  not_isOscillatoryOn_of_finite_zeros Real.continuous_exp.continuousOn ordConnected_Ioi
    (Set.finite_empty.subset fun _ ⟨_, h0⟩ ↦ (Real.exp_pos _).ne' h0)

/-- Supercritical inverse-square witness: any nontrivial solution of `u'' + (1 / t ^ 2) u = 0`
on `Ici 1` is oscillatory by Kneser's criterion (`1 > 1 / 4`). -/
theorem kneser_inverse_sq_witness {u u₁ : ℝ → ℝ}
    (hu : IsSturmLiouvilleSolOn (fun _ ↦ 1) (fun t ↦ 1 / t ^ 2) u u₁ (Ici 1))
    (hne : ∃ t ∈ Ici 1, u t ≠ 0) :
    IsOscillatoryOn u (Ici 1) := by
  have hcont : ContinuousOn (fun t : ℝ ↦ 1 / t ^ 2) (Ici 1) :=
    continuousOn_const.div (continuousOn_pow 2) fun t (ht : 1 ≤ t) ↦
      pow_ne_zero 2 (zero_lt_one.trans_le ht).ne'
  refine hu.isOscillatoryOn_of_kneser_const zero_lt_one hcont
    (fun t _ ↦ div_nonneg zero_le_one (sq_nonneg t)) hne (c := 1) (T := 1) (by norm_num) le_rfl
    fun t (ht : 1 ≤ t) ↦ ?_
  have ht_pos : 0 < t := zero_lt_one.trans_le ht
  rw [mul_one_div_cancel (sq_pos_of_pos ht_pos).ne']

/-- Harmonic-oscillator equality witness for Sturm convexity: `Real.sin` solves `u'' + u = 0`
with `u(0+) = 0`, positive zeros `ζ k = k * π`, constant zero gaps `π`, and symmetric arch
magnitudes `|sin ((k + 1) * π + t)| = |sin ((k + 1) * π - t)|`. -/
theorem sin_sturm_convexity_witness :
    let ζ : ℕ → ℝ := fun k ↦ (k : ℝ) * Real.pi
    IsSturmLiouvilleSolOn (fun _ ↦ 1) (fun _ ↦ 1) Real.sin Real.cos (Ioi 0) ∧
    Tendsto Real.sin (𝓝[>] 0) (𝓝 0) ∧
    ζ 0 = 0 ∧ StrictMono ζ ∧
    (∀ t ∈ Ioi 0, Real.sin t = 0 ↔ ∃ k : ℕ, 1 ≤ k ∧ ζ k = t) ∧
    (∀ k : ℕ, ζ (k + 1) - ζ k = Real.pi) ∧
    (∀ k : ℕ, ∀ t : ℝ, |Real.sin (ζ (k + 1) + t)| = |Real.sin (ζ (k + 1) - t)|) := by
  intro ζ
  refine ⟨?_, ?_, by simp [ζ], ?_, ?_, fun k ↦ by simp [ζ]; ring, fun k t ↦ ?_⟩
  · rw [isSturmLiouvilleSolOn_iff]; intro t _
    exact ⟨zero_lt_one, by simpa only [div_one] using (Real.hasDerivAt_sin t).hasDerivWithinAt,
      by simpa only [one_mul] using (Real.hasDerivAt_cos t).hasDerivWithinAt⟩
  · simpa using
      (Real.continuous_sin.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
  · exact strictMono_nat_of_lt_succ fun _ ↦ by dsimp [ζ]; push_cast; linarith [Real.pi_pos]
  · intro t ht
    rw [Real.sin_eq_zero_iff]
    refine ⟨?_, fun ⟨k, hk, hkt⟩ ↦ ⟨k, hkt⟩⟩
    rintro ⟨n, rfl⟩
    have hn_pos : (0 : ℤ) < n := by
      by_contra hle; push Not at hle
      have : (n : ℝ) * Real.pi ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (Int.cast_nonpos.2 hle) Real.pi_pos.le
      exact this.not_gt ht
    exact ⟨n.toNat, by omega, by
      dsimp [ζ]; rw [← Int.cast_natCast, Int.toNat_of_nonneg hn_pos.le]⟩
  · dsimp [ζ]; push_cast
    have h1 : Real.sin (((k : ℝ) + 1) * Real.pi + t) = (-1 : ℝ) ^ (k + 1) * Real.sin t := by
      rw [add_comm, ← Nat.cast_add_one, Real.sin_add_nat_mul_pi]
    have h2 :
        Real.sin (((k : ℝ) + 1) * Real.pi - t) = -((-1 : ℝ) ^ (k + 1) * Real.sin t) := by
      rw [sub_eq_add_neg, add_comm, ← Nat.cast_add_one, Real.sin_add_nat_mul_pi, Real.sin_neg]
      ring
    rw [h1, h2, abs_neg]

end OscillationWitnesses

end ODE

end
