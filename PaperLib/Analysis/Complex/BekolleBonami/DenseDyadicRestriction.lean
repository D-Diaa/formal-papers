module

public import PaperLib.Analysis.Complex.BekolleBonami.DyadicB1Extension
public import PaperLib.Analysis.Complex.BekolleBonami.GridAveraging

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Covering.BesicovitchVectorSpace
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Dense Dyadic Restriction and Top-Half Measurability Infrastructure

Develops the measurable restriction infrastructure needed to pass from arbitrary unions
$\Omega \subseteq \mathbb{D}$ of Carleson $1/2$-top halves to $1/18$-dense dyadic top-half
domains `PaperLib.Analysis.Complex.BekolleBonami.denseDyadicDomain (1 / 18) α Ω`:

1. Automatic `diskArea`-null-measurability and positivity for unions of Carleson top halves
   (`PaperLib.Analysis.Complex.BekolleBonami.IsUnionOfTopHalves.nullMeasurableSet`,
   `PaperLib.Analysis.Complex.BekolleBonami.IsUnionOfTopHalves.diskArea_pos`).
2. Tile-averaged restriction `PaperLib.Analysis.Complex.BekolleBonami.denseDyadicRestrict` onto
   `PaperLib.Analysis.Complex.BekolleBonami.denseDyadicDomain (1 / 18) α Ω`, joint
   $(\alpha, z)$-measurability
   (`PaperLib.Analysis.Complex.BekolleBonami.measurableSet_denseDyadicDomain_prod`,
   `PaperLib.Analysis.Complex.BekolleBonami.measurable_denseDyadicRestrict_prod`), and positive
   `diskArea` of dense domains.
3. Uniform dyadic bounded hyperbolic oscillation `7 * L`
   (`PaperLib.Analysis.Complex.BekolleBonami.hasDyadicBddHypOscOnWith_denseDyadicRestrict`),
   tile $L^q$-integral comparison
   (`PaperLib.Analysis.Complex.BekolleBonami.denseDyadicRestrict_rpow_lintegral_le`), and anchor
   oscillation bounds.

## Main declarations

* `PaperLib.Analysis.Complex.BekolleBonami.IsUnionOfTopHalves.subset_ball`,
  `PaperLib.Analysis.Complex.BekolleBonami.IsUnionOfTopHalves.nullMeasurableSet`,
  `PaperLib.Analysis.Complex.BekolleBonami.IsUnionOfTopHalves.diskArea_pos`.
* `PaperLib.Analysis.Complex.BekolleBonami.denseDyadicRestrict`,
  `PaperLib.Analysis.Complex.BekolleBonami.denseDyadicRestrict_def`,
  `PaperLib.Analysis.Complex.BekolleBonami.denseDyadicRestrict_apply`,
  `PaperLib.Analysis.Complex.BekolleBonami.denseDyadicRestrict_of_notMem`,
  `PaperLib.Analysis.Complex.BekolleBonami.denseDyadicRestrict_eq_of_mem_tile`.
* `PaperLib.Analysis.Complex.BekolleBonami.measurableSet_denseDyadicDomain_prod`,
  `PaperLib.Analysis.Complex.BekolleBonami.measurable_denseDyadicRestrict_prod`.
* `PaperLib.Analysis.Complex.BekolleBonami.diskArea_denseDyadicDomain_pos`,
  `PaperLib.Analysis.Complex.BekolleBonami.hasDyadicBddHypOscOnWith_denseDyadicRestrict`,
  `PaperLib.Analysis.Complex.BekolleBonami.denseDyadicRestrict_rpow_lintegral_le`,
  `PaperLib.Analysis.Complex.BekolleBonami.denseDyadicRestrict_log_diff_anchor`.
-/

public section

namespace PaperLib.Analysis.Complex.BekolleBonami

open _root_.Complex Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Pointwise Real

private lemma ennreal_le_exp_mul_of_log_sub_le {a b : ℝ≥0∞} (ha0 : 0 < a) (hatop : a < ∞)
    (hb0 : 0 < b) (hbtop : b < ∞) {C : ℝ} (h : Real.log a.toReal - Real.log b.toReal ≤ C) :
    a ≤ ENNReal.ofReal (Real.exp C) * b := by
  rw [← ENNReal.ofReal_toReal hatop.ne, ← ENNReal.ofReal_toReal hbtop.ne,
    ← ENNReal.ofReal_mul (Real.exp_pos _).le]
  refine ENNReal.ofReal_le_ofReal ?_
  calc a.toReal = Real.exp (Real.log a.toReal) :=
        (Real.exp_log (ENNReal.toReal_pos ha0.ne' hatop.ne)).symm
    _ ≤ Real.exp (Real.log b.toReal + C) := Real.exp_le_exp.mpr (by linarith)
    _ = Real.exp C * b.toReal := by
        rw [Real.exp_add, Real.exp_log (ENNReal.toReal_pos hb0.ne' hbtop.ne), mul_comm]

/-- Sandwich bounds on `a` relative to `b` from an `|log a - log b|` bound. -/
lemma ennreal_sand_of_abs_log_sub_le {a b : ℝ≥0∞} (ha0 : 0 < a) (hatop : a < ∞)
    (hb0 : 0 < b) (hbtop : b < ∞) {C : ℝ} (h : |Real.log a.toReal - Real.log b.toReal| ≤ C) :
    ENNReal.ofReal (Real.exp (-C)) * b ≤ a ∧ a ≤ ENNReal.ofReal (Real.exp C) * b := by
  have hab := abs_le.mp h
  have hlo := ennreal_le_exp_mul_of_log_sub_le hb0 hbtop ha0 hatop
    (by linarith : Real.log b.toReal - Real.log a.toReal ≤ C)
  refine ⟨?_, ennreal_le_exp_mul_of_log_sub_le ha0 hatop hb0 hbtop hab.2⟩
  calc ENNReal.ofReal (Real.exp (-C)) * b
      ≤ ENNReal.ofReal (Real.exp (-C)) * (ENNReal.ofReal (Real.exp C) * a) := by gcongr
    _ = a := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add,
          neg_add_cancel, Real.exp_zero, ENNReal.ofReal_one, one_mul]

/-- Bound `|log a - log b|` from two-sided multiplicative sandwich bounds. -/
lemma abs_log_sub_le_of_sand {a b : ℝ≥0∞} (ha0 : 0 < a) (hatop : a < ∞)
    (hb0 : 0 < b) (hbtop : b < ∞) {C : ℝ} (hlo : ENNReal.ofReal (Real.exp (-C)) * b ≤ a)
    (hhi : a ≤ ENNReal.ofReal (Real.exp C) * b) :
    |Real.log a.toReal - Real.log b.toReal| ≤ C := by
  have ha_pos := ENNReal.toReal_pos ha0.ne' hatop.ne
  have hb_pos := ENNReal.toReal_pos hb0.ne' hbtop.ne
  have hto1 := ENNReal.toReal_mono hatop.ne hlo
  have hto2 := ENNReal.toReal_mono (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hbtop).ne hhi
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le] at hto1 hto2
  have l1 := Real.log_le_log (mul_pos (Real.exp_pos _) hb_pos) hto1
  have l2 := Real.log_le_log ha_pos hto2
  rw [Real.log_mul (Real.exp_pos _).ne' hb_pos.ne', Real.log_exp] at l1 l2
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma dyadicTopHalf_subset_ball {α s : ℝ} {n k : ℕ} :
    dyadicTopHalf α s n k ⊆ ball (0 : ℂ) 1 :=
  (dyadicTopHalf_def α s n k).symm ▸
    carlesonTopHalf_subset_carlesonSquare.trans carlesonSquare_subset_ball

/-- Points in the same dyadic `1 / 2`-top half have zero dyadic hyperbolic distance. -/
lemma dyadicHyperbolicDist_eq_zero_of_mem_tile {α : ℝ} {n k : ℕ} (hk : k < 2 ^ n)
    {u z : ℂ} (hu : u ∈ dyadicTopHalf α (1 / 2) n k) (hz : z ∈ dyadicTopHalf α (1 / 2) n k) :
    dyadicHyperbolicDist α u z = 0 := by
  obtain ⟨hgu, hiu⟩ := eq_dyadicGen_and_dyadicIdx_of_mem_dyadicTopHalf hk hu
  obtain ⟨hgz, hiz⟩ := eq_dyadicGen_and_dyadicIdx_of_mem_dyadicTopHalf hk hz
  have hlca := le_dyadicLCAGen (α := α) (z := u) (ζ := z)
    (by rw [← hgu, ← hgz, min_self]) (by rw [← hgu, ← hiu, ← hgz, ← hiz, Nat.sub_self])
  have hlca_le : dyadicLCAGen α u z ≤ n :=
    hgz ▸ (dyadicLCAGen_le_min α u z).trans (min_le_right _ _)
  rw [dyadicHyperbolicDist_def, ← hgu, ← hgz, max_self, le_antisymm hlca_le hlca,
    Nat.sub_self, Nat.cast_zero]

/-! ### 1. Automatic null-measurability and area positivity for unions of top halves -/

/-- Every union of Carleson `1 / 2`-top halves is contained in `ball 0 1`. -/
lemma IsUnionOfTopHalves.subset_ball {Ω : Set ℂ} (hΩ : IsUnionOfTopHalves Ω) :
    Ω ⊆ ball (0 : ℂ) 1 := by
  rcases isUnionOfTopHalves_iff.mp hΩ with ⟨S, _, rfl⟩
  exact iUnion₂_subset fun _ _ ↦ carlesonTopHalf_subset_carlesonSquare.trans
    carlesonSquare_subset_ball

private lemma norm_argProj_sub_le_two_div {u w : ℂ} (hw : w ≠ 0) (hu : u ≠ 0) :
    ‖argProj u - argProj w‖ ≤ 2 * ‖u - w‖ / ‖w‖ := by
  rw [argProj_of_ne_zero hu, argProj_of_ne_zero hw]
  have hu0 : (‖u‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hu)
  have hw0 : (‖w‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hw)
  have hdiff : u / (‖u‖ : ℂ) - w / (‖w‖ : ℂ) =
      (u - w) / (‖w‖ : ℂ) + (u / (‖u‖ : ℂ)) * (((‖w‖ - ‖u‖ : ℝ) : ℂ) / (‖w‖ : ℂ)) := by
    push_cast; field_simp; ring
  have hn1 : ‖(u - w) / (‖w‖ : ℂ)‖ = ‖u - w‖ / ‖w‖ := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg w)]
  have hn2 : ‖(u / (‖u‖ : ℂ)) * (((‖w‖ - ‖u‖ : ℝ) : ℂ) / (‖w‖ : ℂ))‖ ≤ ‖u - w‖ / ‖w‖ := by
    rw [norm_mul, ← argProj_of_ne_zero hu, norm_argProj, one_mul, norm_div, Complex.norm_real,
      Complex.norm_real, Real.norm_of_nonneg (norm_nonneg w), Real.norm_eq_abs]
    exact div_le_div_of_nonneg_right (abs_norm_sub_norm_le w u |>.trans_eq (norm_sub_rev w u))
      (norm_nonneg w)
  rw [hdiff, two_mul, add_div]
  exact (norm_add_le _ _).trans (add_le_add hn1.le hn2)

private lemma abs_arg_le_pi_half_mul_norm_sub_one {ζ : ℂ} (hζ : ‖ζ‖ = 1) :
    |ζ.arg| ≤ (Real.pi / 2) * ‖ζ - 1‖ := by
  have hζ_eq : ζ = Complex.exp (ζ.arg * I) := by
    simpa [hζ] using (Complex.norm_mul_exp_arg_mul_I ζ).symm
  have hnorm : ‖ζ - 1‖ = 2 * |Real.sin (ζ.arg / 2)| := by
    conv_lhs => rw [hζ_eq]
    rw [show (ζ.arg : ℂ) * I = I * ((ζ.arg : ℝ) : ℂ) by ring,
      Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs, abs_mul,
      abs_of_pos (zero_lt_two : (0 : ℝ) < 2)]
  have hlo := (Complex.neg_pi_lt_arg ζ).le; have hhi := Complex.arg_le_pi ζ
  have hsin : (2 / Real.pi) * |ζ.arg / 2| ≤ |Real.sin (ζ.arg / 2)| := by
    rcases le_total 0 ζ.arg with h0 | h0
    · rw [abs_of_nonneg (by positivity), abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi
        (by linarith) (by linarith))]
      exact Real.mul_le_sin (by linarith) (by linarith)
    · rw [abs_of_nonpos (by linarith), show Real.sin (ζ.arg / 2) = -Real.sin (-(ζ.arg / 2)) by
          rw [Real.sin_neg, neg_neg], abs_neg,
        abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith))]
      exact Real.mul_le_sin (by linarith) (by linarith)
  have hpi : |ζ.arg| = (Real.pi / 2) * (2 * ((2 / Real.pi) * |ζ.arg / 2|)) := by
    rw [abs_div, abs_of_pos (zero_lt_two : (0 : ℝ) < 2)]; field_simp [Real.pi_ne_zero]
  rw [hpi, hnorm]; gcongr

private lemma exists_ball_subset_carlesonTopHalf_of_mem {a len : ℝ} (hlen0 : 0 < len)
    (hlen1 : len ≤ 1) {z : ℂ} (hz : z ∈ carlesonTopHalf (1 / 2) a len) :
    ∃ c r₀ : ℝ, 0 < c ∧ c ≤ 1 / 4 ∧ 0 < r₀ ∧ ∀ r : ℝ, 0 < r → r < r₀ →
      ∃ w : ℂ, ball w (c * r) ⊆ carlesonTopHalf (1 / 2) a len ∩ closedBall z r := by
  rcases eq_or_lt_of_le hlen1 with rfl | hlen_lt
  · obtain ⟨_, _, hz1, _⟩ := mem_carlesonTopHalf_iff.mp hz
    refine ⟨1 / 4, (1 / 2 - ‖z‖) / 2, by norm_num, le_rfl, by linarith, fun r hr0 hrr₀ ↦ ⟨z, ?_⟩⟩
    intro u hu
    have huz : ‖u - z‖ < 1 / 4 * r := by simpa [dist_eq_norm] using mem_ball.mp hu
    have htri : ‖u‖ ≤ ‖u - z‖ + ‖z‖ := by simpa using norm_add_le (u - z) z
    have hun : ‖u‖ < 1 / 2 := htri.trans_lt (by linarith)
    refine ⟨⟨mem_ball_zero_iff.mpr (by linarith), ?_, by linarith, by linarith [norm_nonneg u]⟩,
      mem_closedBall.mpr (by rw [dist_eq_norm]; nlinarith)⟩
    rw [circleArc_len_one, mem_sphere_zero_iff_norm, norm_argProj]
  · obtain ⟨_, hza, hz1, hz2⟩ := mem_carlesonTopHalf_iff.mp hz
    obtain ⟨t₀, ⟨ht₀_lo, ht₀_hi⟩, harg_z⟩ := mem_circleArc_iff.mp hza
    have h1len : 0 < 1 - len := sub_pos.mpr hlen_lt
    have hzn_pos : 0 < ‖z‖ := h1len.trans_le (by linarith)
    let c : ℝ := (1 - len) / 32
    let r₀ : ℝ := min ((1 - len / 2 - ‖z‖) / 2) ((a + len - t₀) * 2)
    refine ⟨c, r₀, by dsimp [c]; positivity, by dsimp [c]; linarith,
      lt_min (by linarith) (by linarith), fun r hr0 hrr₀ ↦ ?_⟩
    have hr_lt1 : r < (1 - len / 2 - ‖z‖) / 2 := hrr₀.trans_le (min_le_left _ _)
    have hr_lt2 : r < (a + len - t₀) * 2 := hrr₀.trans_le (min_le_right _ _)
    let ρ : ℝ := ‖z‖ + r / 2; let δ : ℝ := r / (8 * Real.pi)
    let w : ℂ := (ρ : ℂ) * Complex.exp (2 * Real.pi * I * ((t₀ + δ : ℝ) : ℂ))
    have hρ_pos : 0 < ρ := by dsimp [ρ]; linarith
    have hρ_lt1 : ρ < 1 := by dsimp [ρ]; linarith
    have hexp_w : 2 * (Real.pi : ℂ) * I * ((t₀ + δ : ℝ) : ℂ) =
        ((2 * Real.pi * (t₀ + δ) : ℝ) : ℂ) * I := by push_cast; ring
    have hw_norm : ‖w‖ = ρ := by
      dsimp [w]; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ_pos.le, hexp_w,
        norm_exp_ofReal_mul_I, mul_one]
    have hw_ne : w ≠ 0 := norm_pos_iff.mp (hw_norm ▸ hρ_pos)
    have harg_w : argProj w = Complex.exp (2 * Real.pi * I * ((t₀ + δ : ℝ) : ℂ)) := by
      dsimp [w]; rw [argProj_mul_ofReal (Complex.exp_ne_zero _) hρ_pos, hexp_w, argProj_exp_mul_I]
    have hwz_norm : ‖w - z‖ ≤ (3 / 4) * r := by
      have hz_eq : z = (‖z‖ : ℂ) * Complex.exp (2 * Real.pi * I * t₀) := by
        rw [← harg_z, argProj_of_ne_zero (norm_pos_iff.mp hzn_pos),
          mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hzn_pos.ne')]
      have hexp_t0 : 2 * (Real.pi : ℂ) * I * (t₀ : ℂ) = ((2 * Real.pi * t₀ : ℝ) : ℂ) * I := by
        push_cast; ring
      have hsplit : w - z = (ρ : ℂ) * (Complex.exp (2 * Real.pi * I * ((t₀ + δ : ℝ) : ℂ)) -
          Complex.exp (2 * Real.pi * I * t₀)) +
          (((ρ - ‖z‖ : ℝ) : ℂ) * Complex.exp (2 * Real.pi * I * t₀)) := by
        dsimp [w]; nth_rw 1 [hz_eq]; push_cast; ring
      have h1 : ‖(ρ : ℂ) * (Complex.exp (2 * Real.pi * I * ((t₀ + δ : ℝ) : ℂ)) -
          Complex.exp (2 * Real.pi * I * t₀))‖ ≤ r / 4 := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ_pos.le]
        have hsin := norm_exp_two_pi_I_sub_le (t₀ + δ) t₀
        rw [show t₀ + δ - t₀ = δ by ring, abs_of_pos (by dsimp [δ]; positivity),
          show 2 * Real.pi * δ = r / 4 by dsimp [δ]; field_simp [Real.pi_ne_zero]; norm_num] at hsin
        nlinarith [norm_nonneg (Complex.exp (2 * Real.pi * I * ((t₀ + δ : ℝ) : ℂ)) -
          Complex.exp (2 * Real.pi * I * t₀))]
      have h2 : ‖(((ρ - ‖z‖ : ℝ) : ℂ) * Complex.exp (2 * Real.pi * I * t₀))‖ = r / 2 := by
        rw [norm_mul, Complex.norm_real, hexp_t0, norm_exp_ofReal_mul_I, mul_one,
          show ρ - ‖z‖ = r / 2 by dsimp [ρ]; ring, Real.norm_of_nonneg (by positivity)]
      rw [hsplit]; linarith [norm_add_le ((ρ : ℂ) *
        (Complex.exp (2 * Real.pi * I * ((t₀ + δ : ℝ) : ℂ)) - Complex.exp (2 * Real.pi * I * t₀)))
        (((ρ - ‖z‖ : ℝ) : ℂ) * Complex.exp (2 * Real.pi * I * t₀))]
    refine ⟨w, fun u hu ↦ ?_⟩
    have huw : ‖u - w‖ < c * r := by simpa [dist_eq_norm] using mem_ball.mp hu
    have hcr32 : c * r ≤ r / 32 := by dsimp [c]; nlinarith [show 1 - len ≤ 1 by linarith]
    have htri_lo : ρ - ‖u - w‖ ≤ ‖u‖ := by
      have h := norm_add_le (w - u) u
      rw [sub_add_cancel, norm_sub_rev, hw_norm] at h; linarith
    have htri_hi : ‖u‖ ≤ ρ + ‖u - w‖ := by
      rw [← hw_norm]; simpa [add_comm] using norm_add_le (u - w) w
    have hun_lo : 1 - len < ‖u‖ := by dsimp [ρ] at htri_lo; linarith
    have hun_hi : ‖u‖ < 1 - len / 2 := by dsimp [ρ] at htri_hi; linarith
    have hu_ne : u ≠ 0 := norm_pos_iff.mp (h1len.trans hun_lo)
    have harg_diff : ‖argProj u - argProj w‖ < r / 16 := calc
      ‖argProj u - argProj w‖ ≤ 2 * ‖u - w‖ / ‖w‖ := norm_argProj_sub_le_two_div hw_ne hu_ne
      _ < 2 * (c * r) / ‖w‖ := div_lt_div_of_pos_right (by linarith) (hw_norm ▸ hρ_pos)
      _ ≤ 2 * (c * r) / (1 - len) :=
          div_le_div_of_nonneg_left (by positivity) h1len (hw_norm ▸ by dsimp [ρ]; linarith)
      _ = r / 16 := by dsimp [c]; field_simp [h1len.ne']; ring
    let ζ : ℂ := argProj u / argProj w
    have hargw_ne : argProj w ≠ 0 := norm_ne_zero_iff.mp (by rw [norm_argProj]; exact one_ne_zero)
    have hζ_norm : ‖ζ‖ = 1 := by simp [ζ, norm_argProj]
    have hζ_sub : ‖ζ - 1‖ = ‖argProj u - argProj w‖ := by
      rw [show ζ - 1 = (argProj u - argProj w) / argProj w by dsimp [ζ]; field_simp [hargw_ne],
        norm_div, norm_argProj, div_one]
    have hφ_div : |ζ.arg / (2 * Real.pi)| < r / 64 := by
      have h1 := (abs_arg_le_pi_half_mul_norm_sub_one hζ_norm).trans_lt
        (mul_lt_mul_of_pos_left (hζ_sub ▸ harg_diff) (by positivity))
      rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi), div_lt_iff₀ (by positivity)]
      linarith
    have hδ_lo : r / 32 < δ := by
      dsimp [δ]; rw [lt_div_iff₀ (by positivity)]; nlinarith [Real.pi_lt_four]
    have hδ_hi : δ < r / 16 := by
      dsimp [δ]; rw [div_lt_iff₀ (by positivity)]; nlinarith [Real.pi_gt_three]
    have hφ_abs := abs_lt.mp hφ_div
    have harg_u : argProj u =
        Complex.exp (2 * Real.pi * I * ((t₀ + (δ + ζ.arg / (2 * Real.pi)) : ℝ) : ℂ)) := by
      have hζ_eq : ζ = Complex.exp (ζ.arg * I) := by
        simpa [hζ_norm] using (Complex.norm_mul_exp_arg_mul_I ζ).symm
      rw [show argProj u = argProj w * ζ by dsimp [ζ]; field_simp [hargw_ne], harg_w]
      conv_lhs => rw [hζ_eq]
      rw [← Complex.exp_add]; congr 1; push_cast; field_simp [Real.pi_ne_zero]; ring
    exact ⟨⟨mem_ball_zero_iff.mpr (by linarith),
        mem_circleArc_iff.mpr ⟨t₀ + (δ + ζ.arg / (2 * Real.pi)),
          ⟨by linarith, by linarith⟩, harg_u⟩, by linarith, by linarith⟩,
      mem_closedBall.mpr (by rw [dist_eq_norm]; linarith [norm_sub_le_norm_sub_add_norm_sub u w z])⟩

/-- Every union of Carleson `1 / 2`-top halves is `diskArea`-null-measurable. -/
theorem IsUnionOfTopHalves.nullMeasurableSet {Ω : Set ℂ} (hΩ : IsUnionOfTopHalves Ω) :
    NullMeasurableSet Ω diskArea := by
  have hnull_vol : NullMeasurableSet Ω volume := by
    let E : Set ℂ := Ω \ interior Ω
    have hE_zero : volume E = 0 := by
      by_contra hne
      have hex : ∃ z ∈ E, Tendsto (fun r ↦ volume (E ∩ closedBall z r) / volume (closedBall z r))
          (𝓝[>] 0) (𝓝 1) := by
        by_contra hno; push Not at hno
        have hsub : E ⊆ {z | ¬ Tendsto (fun r ↦ volume (E ∩ closedBall z r) /
            volume (closedBall z r)) (𝓝[>] 0) (𝓝 1)} := hno
        have h0 : (volume.restrict E) E = 0 :=
          le_zero_iff.mp ((measure_mono hsub).trans
            (ae_iff.mp (Besicovitch.ae_tendsto_measure_inter_div volume E)).le)
        rw [Measure.restrict_apply_self] at h0; exact hne h0
      obtain ⟨z, ⟨hzΩ, _⟩, hlim⟩ := hex
      rcases isUnionOfTopHalves_iff.mp hΩ with ⟨S, hS, hΩ_union⟩
      have hz_union : z ∈ ⋃ p ∈ S, carlesonTopHalf (1 / 2) p.1 p.2 := hΩ_union ▸ hzΩ
      simp only [Set.mem_iUnion, exists_prop] at hz_union
      obtain ⟨⟨a, len⟩, hpS, hzT⟩ := hz_union
      obtain ⟨c, r₀, hc_pos, _, hr₀_pos, hball⟩ :=
        exists_ball_subset_carlesonTopHalf_of_mem (hS _ hpS).1 (hS _ hpS).2 hzT
      have hT_sub_Ω : carlesonTopHalf (1 / 2) a len ⊆ Ω := hΩ_union.symm ▸
        Set.subset_biUnion_of_mem (u := fun p : ℝ × ℝ ↦ carlesonTopHalf (1 / 2) p.1 p.2) hpS
      have hlt1 : ENNReal.ofReal (1 - c ^ 2) < 1 := by
        rw [← ENNReal.ofReal_one, ENNReal.ofReal_lt_ofReal_iff zero_lt_one]
        nlinarith [sq_pos_of_pos hc_pos]
      have hev : ∀ᶠ r in 𝓝[>] (0 : ℝ),
          volume (E ∩ closedBall z r) / volume (closedBall z r) ≤ ENNReal.ofReal (1 - c ^ 2) := by
        rw [eventually_nhdsWithin_iff]
        filter_upwards [Iio_mem_nhds hr₀_pos] with r hr_lt hr0
        obtain ⟨w, hw_sub⟩ := hball r hr0 hr_lt
        have hball_int : ball w (c * r) ⊆ interior Ω :=
          interior_maximal (fun u hu ↦ hT_sub_Ω (hw_sub hu).1) isOpen_ball
        have hE_sub : E ∩ closedBall z r ⊆ closedBall z r \ ball w (c * r) := fun u ⟨huE, hucb⟩ ↦
          ⟨hucb, fun hub ↦ huE.2 (hball_int hub)⟩
        have hvol_eq := measure_inter_add_sdiff (closedBall z r) (measurableSet_ball (x := w)
          (ε := c * r)) (μ := volume)
        rw [Set.inter_eq_right.mpr fun u hu ↦ (hw_sub hu).2] at hvol_eq
        have hvol_ball : volume (ball w (c * r)) = ENNReal.ofReal (Real.pi * (c * r) ^ 2) := by
          rw [Complex.volume_ball, ← ENNReal.ofReal_coe_nnreal, NNReal.coe_real_pi,
            ← ENNReal.ofReal_pow (mul_nonneg hc_pos.le hr0.le),
            ← ENNReal.ofReal_mul (by positivity), mul_comm _ Real.pi]
        have hvol_cb : volume (closedBall z r) = ENNReal.ofReal (Real.pi * r ^ 2) := by
          rw [Complex.volume_closedBall, ← ENNReal.ofReal_coe_nnreal, NNReal.coe_real_pi,
            ← ENNReal.ofReal_pow hr0.le, ← ENNReal.ofReal_mul (by positivity), mul_comm _ Real.pi]
        have hdiff_le : volume (E ∩ closedBall z r) + volume (ball w (c * r)) ≤
            volume (closedBall z r) :=
          (add_le_add (measure_mono hE_sub) le_rfl).trans_eq (by rw [add_comm, hvol_eq])
        have hadd : ENNReal.ofReal (1 - c ^ 2) * volume (closedBall z r) +
            volume (ball w (c * r)) = volume (closedBall z r) := by
          have hc1 : c ≤ 1 := by linarith [hc_pos]
          have hc2 : c ^ 2 ≤ 1 := by nlinarith
          rw [hvol_cb, hvol_ball, ← ENNReal.ofReal_mul (sub_nonneg.mpr hc2),
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1; ring
        have hsub_le := ENNReal.le_of_add_le_add_right
          (by rw [hvol_ball]; exact ENNReal.ofReal_ne_top) (hdiff_le.trans_eq hadd.symm)
        exact ENNReal.div_le_of_le_mul' (hsub_le.trans_eq (mul_comm _ _))
      exact hlt1.not_ge (le_of_tendsto hlim hev)
    rw [← Set.union_sdiff_cancel (interior_subset (s := Ω))]
    exact isOpen_interior.measurableSet.nullMeasurableSet.union (NullMeasurableSet.of_null hE_zero)
  exact (hnull_vol.mono_ac Measure.restrict_le_self.absolutelyContinuous).mono_ac
    Measure.smul_absolutelyContinuous

/-- Every nonempty union of Carleson `1 / 2`-top halves has strictly positive `diskArea`. -/
theorem IsUnionOfTopHalves.diskArea_pos {Ω : Set ℂ} (hΩ : IsUnionOfTopHalves Ω)
    (hΩ_ne : Ω.Nonempty) : 0 < diskArea Ω := by
  rcases isUnionOfTopHalves_iff.mp hΩ with ⟨S, hS, rfl⟩
  obtain ⟨z, hz⟩ := hΩ_ne
  simp only [Set.mem_iUnion, exists_prop] at hz
  obtain ⟨⟨a, len⟩, hpS, _⟩ := hz
  obtain ⟨hlen0, hlen1⟩ := hS _ hpS
  have hT_pos : 0 < diskArea (carlesonTopHalf (1 / 2) a len) := by
    rw [diskArea_carlesonTopHalf (by norm_num) (by norm_num) hlen0.le hlen1, ENNReal.ofReal_pos,
      show len * ((1 - (1 - 1 / 2) * len) ^ 2 - (1 - len) ^ 2) =
        len ^ 2 * (1 - 3 / 4 * len) by ring]
    exact mul_pos (sq_pos_of_pos hlen0) (by linarith)
  exact hT_pos.trans_le (measure_mono (Set.subset_biUnion_of_mem
    (u := fun p : ℝ × ℝ ↦ carlesonTopHalf (1 / 2) p.1 p.2) hpS))

/-! ### 2. Tile-averaged dense dyadic restriction and joint `(α, z)` measurability -/

/-- Tile-averaged restriction of `w` onto the $1 / 18$-dense dyadic top-half domain
`denseDyadicDomain (1 / 18) α Ω`, taking the value `1` outside `denseDyadicDomain (1 / 18) α Ω`.
-/
@[expose]
noncomputable def denseDyadicRestrict (Ω : Set ℂ) (w : ℂ → ℝ≥0∞) (α : ℝ) (z : ℂ) : ℝ≥0∞ := by
  classical
  exact if z ∈ denseDyadicDomain (1 / 18) α Ω then
    (diskArea (dyadicTopHalf α (1 / 2) (dyadicGen z) (dyadicIdx α z) ∩ Ω))⁻¹ *
      ∫⁻ u in dyadicTopHalf α (1 / 2) (dyadicGen z) (dyadicIdx α z) ∩ Ω, w u ∂diskArea
  else 1

/-- Definitional unfolding of `denseDyadicRestrict`. -/
lemma denseDyadicRestrict_def (Ω : Set ℂ) (w : ℂ → ℝ≥0∞) (α : ℝ) :
    denseDyadicRestrict Ω w α = by
      classical
      exact fun z ↦ if z ∈ denseDyadicDomain (1 / 18) α Ω then
        (diskArea (dyadicTopHalf α (1 / 2) (dyadicGen z) (dyadicIdx α z) ∩ Ω))⁻¹ *
          ∫⁻ u in dyadicTopHalf α (1 / 2) (dyadicGen z) (dyadicIdx α z) ∩ Ω, w u ∂diskArea
      else 1 := rfl

/-- Pointwise evaluation formula for `denseDyadicRestrict`. -/
lemma denseDyadicRestrict_apply (Ω : Set ℂ) (w : ℂ → ℝ≥0∞) (α : ℝ) (z : ℂ) :
    denseDyadicRestrict Ω w α z = by
      classical
      exact if z ∈ denseDyadicDomain (1 / 18) α Ω then
        (diskArea (dyadicTopHalf α (1 / 2) (dyadicGen z) (dyadicIdx α z) ∩ Ω))⁻¹ *
          ∫⁻ u in dyadicTopHalf α (1 / 2) (dyadicGen z) (dyadicIdx α z) ∩ Ω, w u ∂diskArea
      else 1 := rfl

@[simp, grind =]
lemma denseDyadicRestrict_of_notMem {Ω : Set ℂ} {w : ℂ → ℝ≥0∞} {α : ℝ} {z : ℂ}
    (hz : z ∉ denseDyadicDomain 18⁻¹ α Ω) : denseDyadicRestrict Ω w α z = 1 := by
  classical
  simp only [denseDyadicRestrict_apply, one_div, hz, ↓reduceIte]

/-- On any tile `p ∈ denseDyadicTiles (1 / 18) α Ω`, `denseDyadicRestrict Ω w α` is constant and
equal to the `Ω`-average of `w` over that tile. -/
lemma denseDyadicRestrict_eq_of_mem_tile {Ω : Set ℂ} {w : ℂ → ℝ≥0∞} {α : ℝ} {p : ℕ × ℕ}
    (hp : p ∈ denseDyadicTiles (1 / 18) α Ω) {z : ℂ} (hz : z ∈ dyadicTopHalf α (1 / 2) p.1 p.2) :
    denseDyadicRestrict Ω w α z =
      (diskArea (dyadicTopHalf α (1 / 2) p.1 p.2 ∩ Ω))⁻¹ *
        ∫⁻ u in dyadicTopHalf α (1 / 2) p.1 p.2 ∩ Ω, w u ∂diskArea := by
  classical
  have hmem : z ∈ denseDyadicDomain (1 / 18) α Ω := mem_denseDyadicDomain_iff.mpr ⟨p, hp, hz⟩
  obtain ⟨hn, hk⟩ := eq_dyadicGen_and_dyadicIdx_of_mem_dyadicTopHalf hp.1 hz
  simp only [denseDyadicRestrict_apply, hmem, ↓reduceIte, ← hn, ← hk]

private lemma measurable_argTurn : Measurable argTurn := by
  have hm := Complex.measurable_arg.comp measurable_argProj
  rw [funext argTurn_def]
  exact Measurable.ite (measurableSet_lt hm measurable_const)
    ((hm.div_const _).add_const 1) (hm.div_const _)

private lemma floor_turn_idx_mem (α t : ℝ) (n : ℕ) :
    let j := ⌊(t - α - ⌊t - α⌋) * (2 : ℝ) ^ n⌋₊
    j < 2 ^ n ∧ Complex.exp (2 * Real.pi * I * t) ∈ dyadicArc α n j := by
  intro j; set f := t - α - ⌊t - α⌋
  have hp : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have hf0 : 0 ≤ f := sub_nonneg.mpr (Int.floor_le _)
  have hf1 : f < 1 := by linarith [Int.lt_floor_add_one (t - α)]
  refine ⟨(Nat.floor_lt (mul_nonneg hf0 hp.le)).mpr (by
    calc f * (2 : ℝ) ^ n < 1 * (2 : ℝ) ^ n := mul_lt_mul_of_pos_right hf1 hp
      _ = ((2 ^ n : ℕ) : ℝ) := by push_cast; ring),
    dyadicArc_def α n j ▸ mem_circleArc_iff.mpr ⟨α + f, ⟨?_, ?_⟩,
      exp_two_pi_I_eq_iff.mpr ⟨⌊t - α⌋, by simp only [f]; ring⟩⟩⟩
  · linarith [(div_le_iff₀ hp).mpr (Nat.floor_le (mul_nonneg hf0 hp.le))]
  · have : f < (j : ℝ) / (2 : ℝ) ^ n + (2 : ℝ)⁻¹ ^ n := by
      rw [inv_pow, show (j : ℝ) / (2 : ℝ) ^ n + ((2 : ℝ) ^ n)⁻¹ =
        ((j : ℝ) + 1) / (2 : ℝ) ^ n by field_simp, lt_div_iff₀ hp]
      exact Nat.lt_floor_add_one _
    linarith

private lemma measurableSet_mem_dyadicTopHalf {n k : ℕ} (hk : k < 2 ^ n) :
    MeasurableSet {p : ℝ × ℂ | p.2 ∈ dyadicTopHalf p.1 (1 / 2) n k} := by
  have heq : {p : ℝ × ℂ | p.2 ∈ dyadicTopHalf p.1 (1 / 2) n k} =
      {p : ℝ × ℂ | p.2 ∈ ball (0 : ℂ) 1 ∧ (1 - 1 / 2 : ℝ) * (2 : ℝ)⁻¹ ^ n < 1 - ‖p.2‖ ∧
        1 - ‖p.2‖ ≤ (2 : ℝ)⁻¹ ^ n ∧
        ⌊(argTurn p.2 - p.1 - ⌊argTurn p.2 - p.1⌋) * (2 : ℝ) ^ n⌋₊ = k} := by
    ext ⟨α, z⟩
    simp only [mem_ofPred_eq, dyadicTopHalf_def, mem_carlesonTopHalf_iff, ← dyadicArc_def]
    refine ⟨fun ⟨hb, ha, hr1, hr2⟩ ↦ ⟨hb, hr1, hr2, by_contra fun hne ↦ ?_⟩,
        fun ⟨hb, hr1, hr2, hfl⟩ ↦ ⟨hb, ?_, hr1, hr2⟩⟩
    · obtain ⟨hj_lt, hmem⟩ := floor_turn_idx_mem α (argTurn z) n
      rw [exp_two_pi_I_mul_argTurn] at hmem
      exact Set.disjoint_left.mp (disjoint_dyadicArc α hj_lt hk hne) hmem ha
    · obtain ⟨_, hmem⟩ := floor_turn_idx_mem α (argTurn z) n
      rwa [exp_two_pi_I_mul_argTurn, hfl] at hmem
  rw [heq]
  have hdiff : Measurable (fun p : ℝ × ℂ ↦ argTurn p.2 - p.1) :=
    (measurable_argTurn.comp measurable_snd).sub measurable_fst
  have hidx := Nat.measurable_floor.comp ((hdiff.sub
    ((Measurable.of_discrete (f := (Int.cast : ℤ → ℝ))).comp
      (Int.measurable_floor.comp hdiff))).mul_const ((2 : ℝ) ^ n))
  have hrad : Measurable (fun p : ℝ × ℂ ↦ 1 - ‖p.2‖) :=
    measurable_const.sub (measurable_norm.comp measurable_snd)
  exact (isOpen_ball.measurableSet.preimage measurable_snd).inter <|
    (measurableSet_lt (measurable_const (a := (1 - 1 / 2 : ℝ) * (2 : ℝ)⁻¹ ^ n)) hrad).inter <|
      (measurableSet_le hrad measurable_const).inter (measurableSet_eq_fun hidx measurable_const)

private lemma circleArc_sdiff_subset_of_le {a b len : ℝ} (hab : a ≤ b) :
    circleArc a len \ circleArc b len ⊆ circleArc a (b - a) := fun _ ⟨hζa, hζb⟩ ↦ by
  obtain ⟨t, ⟨ht1, _⟩, rfl⟩ := mem_circleArc_iff.mp hζa
  exact mem_circleArc_iff.mpr ⟨t, ⟨ht1, by_contra fun hnot ↦
    hζb (mem_circleArc_iff.mpr ⟨t, ⟨by linarith, by linarith⟩, rfl⟩)⟩, rfl⟩

private lemma circleArc_sdiff_subset_of_le' {a b len : ℝ} (hab : a ≤ b) :
    circleArc b len \ circleArc a len ⊆ circleArc (a + len) (b - a) := fun _ ⟨hζb, hζa⟩ ↦ by
  obtain ⟨t, ⟨ht1, _⟩, rfl⟩ := mem_circleArc_iff.mp hζb
  exact mem_circleArc_iff.mpr ⟨t, ⟨by_contra fun hnot ↦
    hζa (mem_circleArc_iff.mpr ⟨t, ⟨hab.trans ht1, by linarith⟩, rfl⟩), by linarith⟩, rfl⟩

private noncomputable def rotIso (θ : ℝ) : ℂ ≃ₗᵢ[ℝ] ℂ where
  toFun z := Complex.exp (θ * I) * z
  invFun z := Complex.exp (-(θ * I)) * z
  left_inv z := by
    dsimp; rw [← mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, one_mul]
  right_inv z := by
    dsimp; rw [← mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_mul]
  map_add' _ _ := mul_add _ _ _
  map_smul' r z := by simp only [RingHom.id_apply, Complex.real_smul]; ring
  norm_map' z := by
    dsimp; rw [norm_mul, show (θ : ℂ) * I = ((θ : ℝ) : ℂ) * I by rfl,
      Complex.norm_exp_ofReal_mul_I, one_mul]

private lemma diskArea_sector_le {c δ : ℝ} (hδ0 : 0 ≤ δ) :
    diskArea {z ∈ ball (0 : ℂ) 1 | argProj z ∈ circleArc c δ} ≤ ENNReal.ofReal (2 * δ) := by
  by_cases hhalf : 1 / 2 < δ
  · have h1 : diskArea {z ∈ ball (0 : ℂ) 1 | argProj z ∈ circleArc c δ} ≤ 1 :=
      (measure_mono (Set.sep_subset (ball (0 : ℂ) 1) _)).trans_eq
        (by rw [← carlesonSquare_len_one 0, diskArea_carlesonSquare zero_le_one le_rfl]; norm_num)
    exact h1.trans (by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by linarith))
  · push Not at hhalf
    rcases eq_or_lt_of_le hδ0 with rfl | hδ_pos
    · simp [circleArc_empty_of_nonpos le_rfl]
    · let S₀ : Set ℂ := {z ∈ ball (0 : ℂ) 1 | z ≠ 0 ∧ argProj z ∈ circleArc c δ}
      have hS₀_meas : MeasurableSet S₀ := isOpen_ball.measurableSet.inter <|
        (measurableSet_singleton 0).compl.inter (measurable_argProj measurableSet_circleArc)
      have harea_eq : diskArea {z ∈ ball (0 : ℂ) 1 | argProj z ∈ circleArc c δ} = diskArea S₀ := by
        refine measure_congr (ae_eq_set.mpr ⟨measure_mono_null (t := {(0 : ℂ)})
            (fun z ⟨hz1, hz2⟩ ↦ by by_contra hne; exact hz2 ⟨hz1.1, hne, hz1.2⟩) ?_,
          measure_mono_null (t := ∅) (fun _ ⟨hz1, hz2⟩ ↦ (hz2 ⟨hz1.1, hz1.2.2⟩).elim)
            (measure_empty (μ := diskArea))⟩)
        rw [diskArea_def, smul_apply, smul_eq_mul,
          Measure.restrict_apply (measurableSet_singleton 0),
          Set.singleton_inter_of_mem (mem_ball_self one_pos), measure_singleton, mul_zero]
      let m : ℕ := ⌊1 / δ⌋₊
      have hm_ge2 : 2 ≤ m := Nat.le_floor (by rw [Nat.cast_ofNat, le_div_iff₀ hδ_pos]; linarith)
      have hm_pos : 0 < m := by omega
      have hm_le : (m : ℝ) * δ ≤ 1 :=
        (mul_le_mul_of_nonneg_right (Nat.floor_le (by positivity)) hδ_pos.le).trans_eq
          (div_mul_cancel₀ 1 hδ_pos.ne')
      let rot : ℕ → Set ℂ := fun j ↦ rotIso (2 * Real.pi * ((j : ℝ) * δ)) '' S₀
      have hrot_eq : ∀ j, rot j = (rotIso (2 * Real.pi * ((j : ℝ) * δ))).symm ⁻¹' S₀ :=
        fun j ↦ (rotIso _).toEquiv.image_eq_preimage_symm S₀
      have hrot_meas : ∀ j, MeasurableSet (rot j) :=
        fun j ↦ hrot_eq j ▸ hS₀_meas.preimage (rotIso _).symm.continuous.measurable
      have hrot_sub : ∀ j, rot j ⊆ ball (0 : ℂ) 1 := by
        rintro j _ ⟨z, hz, rfl⟩
        rw [mem_ball_zero_iff, (rotIso _).norm_map]; exact mem_ball_zero_iff.mp hz.1
      have hrot_area : ∀ j, diskArea (rot j) = diskArea S₀ := fun j ↦ by
        rw [diskArea_def, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
          Measure.restrict_apply (hrot_meas j), Set.inter_eq_left.mpr (hrot_sub j),
          Measure.restrict_apply hS₀_meas,
          Set.inter_eq_left.mpr (fun _ (hz : _ ∈ S₀) ↦ hz.1), hrot_eq j]
        congr 1; exact (rotIso _).symm.measurePreserving.measure_preimage hS₀_meas.nullMeasurableSet
      have hrot_mem_arc : ∀ (j : ℕ) {u : ℂ}, u ∈ rot j →
          argProj u ∈ circleArc (c + (j : ℝ) * δ) δ := by
        rintro j _ ⟨z, ⟨_, hz0, hza⟩, rfl⟩
        have heq_arg : argProj (rotIso (2 * Real.pi * ((j : ℝ) * δ)) z) =
            Complex.exp (2 * Real.pi * I * ((j : ℝ) * δ : ℝ)) * argProj z := by
          change argProj (Complex.exp ((2 * Real.pi * ((j : ℝ) * δ) : ℝ) * I) * z) = _
          rw [argProj_of_ne_zero (mul_ne_zero (Complex.exp_ne_zero _) hz0), argProj_of_ne_zero hz0,
            norm_mul, norm_exp_ofReal_mul_I, one_mul, mul_div_assoc]
          congr 2; push_cast; ring
        obtain ⟨t, ⟨ht1, ht2⟩, hza_eq⟩ := mem_circleArc_iff.mp hza
        exact mem_circleArc_iff.mpr ⟨t + (j : ℝ) * δ, ⟨by linarith, by linarith⟩, by
          rw [heq_arg, hza_eq, ← Complex.exp_add]; congr 1; push_cast; ring⟩
      have hdisj : (Finset.range m : Set ℕ).PairwiseDisjoint rot := fun j hj k hk hne ↦ by
        rw [Finset.mem_coe, Finset.mem_range] at hj hk
        rw [Function.onFun, Set.disjoint_left]
        intro u huj huk
        obtain ⟨t₁, ⟨ht₁a, ht₁b⟩, harg₁⟩ := mem_circleArc_iff.mp (hrot_mem_arc j huj)
        obtain ⟨t₂, ⟨ht₂a, ht₂b⟩, harg₂⟩ := mem_circleArc_iff.mp (hrot_mem_arc k huk)
        obtain ⟨n, hn⟩ := exp_two_pi_I_eq_iff.mp (harg₁.symm.trans harg₂)
        have hj_le : (j : ℝ) + 1 ≤ m := by exact_mod_cast hj
        have hk_le : (k : ℝ) + 1 ≤ m := by exact_mod_cast hk
        have hj_nn : (0 : ℝ) ≤ j := by positivity
        have hk_nn : (0 : ℝ) ≤ k := by positivity
        have hlt1 : |(n : ℝ)| < 1 := abs_lt.mpr ⟨by nlinarith, by nlinarith⟩
        have hn0 : n = 0 := Int.abs_lt_one_iff.mp (by exact_mod_cast hlt1)
        rw [hn0, Int.cast_zero, add_zero] at hn
        rcases Nat.lt_or_gt_of_ne hne with hjk | hkj
        · have : (j : ℝ) + 1 ≤ k := by exact_mod_cast hjk
          nlinarith
        · have : (k : ℝ) + 1 ≤ j := by exact_mod_cast hkj
          nlinarith
      have hsum_le : (m : ℝ≥0∞) * diskArea S₀ ≤ 1 := by
        calc (m : ℝ≥0∞) * diskArea S₀
            = ∑ j ∈ Finset.range m, diskArea (rot j) := by
              simp only [hrot_area, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          _ = diskArea (⋃ j ∈ Finset.range m, rot j) :=
              (measure_biUnion_finset hdisj fun j _ ↦ hrot_meas j).symm
          _ ≤ diskArea (ball (0 : ℂ) 1) := measure_mono (iUnion₂_subset fun j _ ↦ hrot_sub j)
          _ = 1 := by
              rw [← carlesonSquare_len_one 0, diskArea_carlesonSquare zero_le_one le_rfl]; norm_num
      have hS₀_le : diskArea S₀ ≤ ENNReal.ofReal (1 / (m : ℝ)) := by
        have hdiv : diskArea S₀ ≤ 1 / (m : ℝ≥0∞) :=
          (ENNReal.le_div_iff_mul_le (Or.inl (Nat.cast_ne_zero.mpr hm_pos.ne'))
            (Or.inl (ENNReal.natCast_ne_top m))).mpr (by rw [mul_comm]; exact hsum_le)
        calc diskArea S₀ ≤ (m : ℝ≥0∞)⁻¹ * 1 := by simpa [div_eq_mul_inv, mul_comm] using hdiv
          _ = ENNReal.ofReal (1 / (m : ℝ)) := by
              rw [mul_one, one_div, ENNReal.ofReal_inv_of_pos (Nat.cast_pos.mpr hm_pos),
                ENNReal.ofReal_natCast]
      have h1m_le : 1 / (m : ℝ) ≤ 2 * δ := by
        have h1 : (1 : ℝ) ≤ m := by exact_mod_cast Nat.succ_le_of_lt hm_pos
        have hlt := (Nat.lt_floor_add_one (1 / δ)).trans_le (by linarith : (m : ℝ) + 1 ≤ 2 * m)
        rw [div_le_iff₀ (Nat.cast_pos.mpr hm_pos)]
        have := mul_lt_mul_of_pos_right hlt hδ_pos
        rw [div_mul_cancel₀ 1 hδ_pos.ne'] at this; linarith
      exact harea_eq.symm ▸ hS₀_le.trans (ENNReal.ofReal_le_ofReal h1m_le)

private lemma dyadicTopHalf_sdiff_diskArea_le (n k : ℕ) (α β : ℝ) :
    diskArea (dyadicTopHalf α (1 / 2) n k \ dyadicTopHalf β (1 / 2) n k) ≤
      ENNReal.ofReal (2 * |α - β|) := by
  rcases le_total α β with hab | hba
  · refine (measure_mono (t := {z ∈ ball (0 : ℂ) 1 |
        argProj z ∈ circleArc (α + (k : ℝ) / (2 : ℝ) ^ n) |α - β|}) ?_).trans
      (diskArea_sector_le (abs_nonneg _))
    rintro z ⟨⟨hzb, hza, hz1, hz2⟩, hzβ⟩
    have harc := circleArc_sdiff_subset_of_le (by linarith : α + (k : ℝ) / (2 : ℝ) ^ n ≤
      β + (k : ℝ) / (2 : ℝ) ^ n) ⟨hza, fun h ↦ hzβ ⟨hzb, h, hz1, hz2⟩⟩
    rw [show β + (k : ℝ) / (2 : ℝ) ^ n - (α + (k : ℝ) / (2 : ℝ) ^ n) = |α - β| by
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hab)]; ring] at harc
    exact ⟨hzb, harc⟩
  · refine (measure_mono (t := {z ∈ ball (0 : ℂ) 1 |
        argProj z ∈ circleArc (β + (k : ℝ) / (2 : ℝ) ^ n + (2 : ℝ)⁻¹ ^ n) |α - β|}) ?_).trans
      (diskArea_sector_le (abs_nonneg _))
    rintro z ⟨⟨hzb, hza, hz1, hz2⟩, hzβ⟩
    have harc := circleArc_sdiff_subset_of_le' (by linarith : β + (k : ℝ) / (2 : ℝ) ^ n ≤
      α + (k : ℝ) / (2 : ℝ) ^ n) ⟨hza, fun h ↦ hzβ ⟨hzb, h, hz1, hz2⟩⟩
    rw [show α + (k : ℝ) / (2 : ℝ) ^ n - (β + (k : ℝ) / (2 : ℝ) ^ n) = |α - β| by
      rw [abs_of_nonneg (sub_nonneg.mpr hba)]; ring] at harc
    exact ⟨hzb, harc⟩

private lemma continuous_ennreal_of_toReal_sub_le {f : ℝ → ℝ≥0∞} {C : ℝ} (hC : 0 ≤ C)
    (hf_top : ∀ α, f α ≠ ∞) (hsub : ∀ α β, (f α).toReal - (f β).toReal ≤ C * |α - β|) :
    Continuous f := by
  have hcont_real : Continuous (fun α ↦ (f α).toReal) :=
    Metric.continuous_iff.mpr fun α ε hε ↦ ⟨ε / (C + 1), by positivity, fun β hβ ↦ by
      rw [Real.dist_eq] at hβ ⊢
      have h1 := hsub α β; rw [abs_sub_comm] at h1
      have h2 := (abs_le.mpr ⟨by linarith, hsub β α⟩).trans
        (mul_le_mul_of_nonneg_left hβ.le hC)
      exact h2.trans_lt (by rw [mul_div_assoc', div_lt_iff₀ (by positivity)]; nlinarith)⟩
  have heq : f = fun α ↦ ENNReal.ofReal (f α).toReal := funext fun α ↦
    (ENNReal.ofReal_toReal (hf_top α)).symm
  rw [heq]; exact ENNReal.continuous_ofReal.comp hcont_real

private lemma continuous_diskArea_dyadicTopHalf_inter (Ω : Set ℂ) (n k : ℕ) :
    Continuous (fun α : ℝ ↦ diskArea (dyadicTopHalf α (1 / 2) n k ∩ Ω)) := by
  refine continuous_ennreal_of_toReal_sub_le (C := 2) (by norm_num) (fun _ ↦ measure_ne_top _ _)
    fun α β ↦ ?_
  have hinc : dyadicTopHalf α (1 / 2) n k ∩ Ω ⊆ (dyadicTopHalf β (1 / 2) n k ∩ Ω) ∪
      (dyadicTopHalf α (1 / 2) n k \ dyadicTopHalf β (1 / 2) n k) := fun u ⟨hu1, hu2⟩ ↦ by
    by_cases hub : u ∈ dyadicTopHalf β (1 / 2) n k
    · exact Or.inl ⟨hub, hu2⟩
    · exact Or.inr ⟨hu1, hub⟩
  have hm := ((measure_mono hinc).trans (measure_union_le _ _)).trans
    (add_le_add le_rfl (dyadicTopHalf_sdiff_diskArea_le n k α β))
  have hto := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr
    ⟨measure_ne_top _ _, ENNReal.ofReal_ne_top⟩) hm
  rw [ENNReal.toReal_add (measure_ne_top _ _) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (by positivity)] at hto
  linarith

/-- Joint measurability of `(α, z) ↦ z ∈ denseDyadicDomain (1 / 18) α Ω` on `ℝ × ℂ`. -/
theorem measurableSet_denseDyadicDomain_prod {Ω : Set ℂ} :
    MeasurableSet {p : ℝ × ℂ | p.2 ∈ denseDyadicDomain (1 / 18) p.1 Ω} := by
  have heq : {p : ℝ × ℂ | p.2 ∈ denseDyadicDomain (1 / 18) p.1 Ω} =
      ⋃ n : ℕ, ⋃ k : ℕ, ⋃ (_ : k < 2 ^ n),
        ({p : ℝ × ℂ | ENNReal.ofReal (1 / 18 : ℝ) * diskArea (dyadicTopHalf p.1 (1 / 2) n k) ≤
          diskArea (dyadicTopHalf p.1 (1 / 2) n k ∩ Ω)} ∩
          {p : ℝ × ℂ | p.2 ∈ dyadicTopHalf p.1 (1 / 2) n k}) := by
    ext ⟨α, z⟩
    simp only [mem_ofPred_eq, mem_denseDyadicDomain_iff, mem_denseDyadicTiles_iff,
      mem_iUnion, mem_inter_iff, exists_prop, Prod.exists]
    exact ⟨fun ⟨n, k, ⟨hk, h⟩, hz⟩ ↦ ⟨n, k, hk, h, hz⟩,
      fun ⟨n, k, hk, h, hz⟩ ↦ ⟨n, k, ⟨hk, h⟩, hz⟩⟩
  rw [heq]
  refine MeasurableSet.iUnion fun n ↦ MeasurableSet.iUnion fun k ↦
    MeasurableSet.iUnion fun hk ↦ ?_
  have hfun : (fun α : ℝ ↦ diskArea (dyadicTopHalf α (1 / 2) n k)) =
      fun α ↦ diskArea (dyadicTopHalf α (1 / 2) n k ∩ univ) := by ext α; simp
  exact (measurableSet_le
    (((hfun ▸ (continuous_diskArea_dyadicTopHalf_inter univ n k).measurable).const_mul _).comp
      measurable_fst)
    ((continuous_diskArea_dyadicTopHalf_inter Ω n k).measurable.comp measurable_fst)).inter
    (measurableSet_mem_dyadicTopHalf hk)

private lemma continuous_setLIntegral_dyadicTopHalf_inter {Ω : Set ℂ}
    (hΩ : NullMeasurableSet Ω diskArea) {L : ℝ} {w : ℂ → ℝ≥0∞}
    (hw : HasBddHypOscOnWith Ω L w) (n k : ℕ) :
    Continuous (fun α : ℝ ↦ ∫⁻ u in dyadicTopHalf α (1 / 2) n k ∩ Ω, w u ∂diskArea) := by
  by_cases hne : (Ω ∩ ball (0 : ℂ) 1).Nonempty
  · obtain ⟨z₀, hz₀⟩ := hne
    obtain ⟨_, hfin, hosc⟩ := hasBddHypOscOnWith_iff.mp hw
    obtain ⟨hz₀0, hz₀top⟩ := hfin z₀ hz₀
    let r_n : ℝ := 1 - (2 : ℝ)⁻¹ ^ (n + 1)
    have hr_lt1 : r_n < 1 := by
      dsimp [r_n]; linarith [show (0 : ℝ) < (2 : ℝ)⁻¹ ^ (n + 1) by positivity]
    let R_n : ℝ := Real.artanh r_n + TauCeti.hyperbolicDist 0 z₀
    let M_n : ℝ := (w z₀).toReal * Real.exp (L * (1 + R_n))
    have hM_nn : 0 ≤ M_n := by dsimp [M_n]; positivity
    have hbd_u : ∀ α : ℝ, ∀ u ∈ dyadicTopHalf α (1 / 2) n k ∩ Ω, w u ≤ ENNReal.ofReal M_n := by
      intro α u ⟨huT, huΩ⟩
      obtain ⟨hub, _, hu1, _⟩ := mem_carlesonTopHalf_iff.mp huT
      have hun_lt : ‖u‖ < r_n := by
        dsimp [r_n]; rw [show (1 - 1 / 2 : ℝ) * (2 : ℝ)⁻¹ ^ n = (2 : ℝ)⁻¹ ^ (n + 1) by
          rw [pow_succ']; ring] at hu1; linarith
      have hdu0 : TauCeti.hyperbolicDist u 0 ≤ Real.artanh r_n := by
        have hpow1 : (2 : ℝ)⁻¹ ^ (n + 1) ≤ 1 := pow_le_one₀ (by positivity) (by norm_num)
        have hu1_pos : 0 < 1 - ‖u‖ := sub_pos.mpr (mem_ball_zero_iff.mp hub)
        have hr1_pos : 0 < 1 - r_n := sub_pos.mpr hr_lt1
        have hdiv : (1 + ‖u‖) / (1 - ‖u‖) ≤ (1 + r_n) / (1 - r_n) :=
          div_le_div₀ (by linarith [norm_nonneg u]) (by linarith) hr1_pos (by linarith)
        rw [TauCeti.hyperbolicDist_zero_right,
          Real.artanh_eq_half_log ⟨by linarith [norm_nonneg u], (mem_ball_zero_iff.mp hub).le⟩,
          Real.artanh_eq_half_log ⟨by dsimp [r_n]; linarith, hr_lt1.le⟩]
        linarith [Real.log_le_log (div_pos (by linarith [norm_nonneg u]) hu1_pos) hdiv]
      have hduz := (TauCeti.hyperbolicDist_triangle hub hz₀.2 (mem_ball_self one_pos)).trans
        (add_le_add hdu0 le_rfl)
      obtain ⟨hu0, hutop⟩ := hfin u ⟨huΩ, hub⟩
      have hlog : Real.log (w u).toReal - Real.log (w z₀).toReal ≤ L * (1 + R_n) :=
        (le_abs_self _).trans ((hosc u ⟨huΩ, hub⟩ z₀ hz₀).trans
          (mul_le_mul_of_nonneg_left (by linarith) (hasBddHypOscOnWith_iff.mp hw).1))
      have hreal : (w u).toReal ≤ M_n := calc
        (w u).toReal = Real.exp (Real.log (w u).toReal) :=
          (Real.exp_log (ENNReal.toReal_pos hu0.ne' hutop.ne)).symm
        _ ≤ Real.exp (Real.log (w z₀).toReal + L * (1 + R_n)) := Real.exp_le_exp.mpr (by linarith)
        _ = M_n := by rw [Real.exp_add, Real.exp_log (ENNReal.toReal_pos hz₀0.ne' hz₀top.ne)]
      rw [← ENNReal.ofReal_toReal hutop.ne]; exact ENNReal.ofReal_le_ofReal hreal
    have hT_null : ∀ α, NullMeasurableSet (dyadicTopHalf α (1 / 2) n k ∩ Ω) diskArea := fun α ↦
      (dyadicTopHalf_def α (1 / 2) n k ▸ measurableSet_carlesonTopHalf.nullMeasurableSet).inter hΩ
    have hfin_int : ∀ α, ∫⁻ u in dyadicTopHalf α (1 / 2) n k ∩ Ω, w u ∂diskArea ≠ ∞ := fun α ↦
      ((lintegral_mono_ae ((ae_restrict_mem₀ (hT_null α)).mono fun u hu ↦
        hbd_u α u hu)).trans_lt (by
          rw [setLIntegral_const]
          exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _))).ne
    refine continuous_ennreal_of_toReal_sub_le (C := 2 * M_n) (by positivity) hfin_int
      fun α β ↦ ?_
    let S₁ := dyadicTopHalf β (1 / 2) n k ∩ Ω
    let S₂ := (dyadicTopHalf α (1 / 2) n k \ dyadicTopHalf β (1 / 2) n k) ∩ Ω
    have hS₂_null : NullMeasurableSet S₂ diskArea :=
      ((dyadicTopHalf_def α (1 / 2) n k ▸ measurableSet_carlesonTopHalf).diff
        (dyadicTopHalf_def β (1 / 2) n k ▸ measurableSet_carlesonTopHalf)).nullMeasurableSet.inter
          hΩ
    have hinc : dyadicTopHalf α (1 / 2) n k ∩ Ω ⊆ S₁ ∪ S₂ := fun u ⟨hu1, hu2⟩ ↦ by
      by_cases hub : u ∈ dyadicTopHalf β (1 / 2) n k
      · exact Or.inl ⟨hub, hu2⟩
      · exact Or.inr ⟨⟨hu1, hub⟩, hu2⟩
    have hS₂_bd : ∫⁻ u in S₂, w u ∂diskArea ≤
        ENNReal.ofReal M_n * ENNReal.ofReal (2 * |α - β|) := calc
      ∫⁻ u in S₂, w u ∂diskArea ≤ ∫⁻ _ in S₂, ENNReal.ofReal M_n ∂diskArea :=
        lintegral_mono_ae ((ae_restrict_mem₀ hS₂_null).mono fun u hu ↦ hbd_u α u ⟨hu.1.1, hu.2⟩)
      _ = ENNReal.ofReal M_n * diskArea S₂ := setLIntegral_const _ _
      _ ≤ ENNReal.ofReal M_n * ENNReal.ofReal (2 * |α - β|) :=
          mul_le_mul' le_rfl ((measure_mono Set.inter_subset_left).trans
            (dyadicTopHalf_sdiff_diskArea_le n k α β))
    have hm := (lintegral_mono_set hinc).trans ((lintegral_union_le _ _ _).trans
      (add_le_add le_rfl hS₂_bd))
    have hto := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr
      ⟨hfin_int β, ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top⟩) hm
    rw [ENNReal.toReal_add (hfin_int β) (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      ENNReal.ofReal_ne_top), ENNReal.toReal_mul, ENNReal.toReal_ofReal hM_nn,
      ENNReal.toReal_ofReal (by positivity)] at hto
    linarith
  · have heq : (fun α : ℝ ↦ ∫⁻ u in dyadicTopHalf α (1 / 2) n k ∩ Ω, w u ∂diskArea) =
        fun _ ↦ 0 := funext fun α ↦ by
      have hmt : dyadicTopHalf α (1 / 2) n k ∩ Ω = ∅ := by
        ext u; simp only [mem_inter_iff, mem_empty_iff_false, iff_false, not_and]
        exact fun huT huΩ ↦ hne ⟨u, huΩ, dyadicTopHalf_subset_ball huT⟩
      rw [hmt, Measure.restrict_empty, lintegral_zero_measure]
    rw [heq]; exact continuous_const

/-- Joint measurability of `(α, z) ↦ denseDyadicRestrict Ω w α z` on `ℝ × ℂ` whenever `Ω` is
`diskArea`-null-measurable and `w` has bounded hyperbolic oscillation on `Ω`. -/
theorem measurable_denseDyadicRestrict_prod {Ω : Set ℂ} (hΩ : NullMeasurableSet Ω diskArea)
    {L : ℝ} {w : ℂ → ℝ≥0∞} (hw : HasBddHypOscOnWith Ω L w) :
    Measurable (fun x : ℝ × ℂ ↦ denseDyadicRestrict Ω w x.1 x.2) := by
  classical
  let avg : ℕ → ℕ → ℝ → ℝ≥0∞ := fun n k α ↦
    (diskArea (dyadicTopHalf α (1 / 2) n k ∩ Ω))⁻¹ *
      ∫⁻ u in dyadicTopHalf α (1 / 2) n k ∩ Ω, w u ∂diskArea
  let term : ℕ → ℕ → ℝ × ℂ → ℝ≥0∞ := fun n k p ↦
    if k < 2 ^ n ∧ p.2 ∈ dyadicTopHalf p.1 (1 / 2) n k then avg n k p.1 else 0
  have hterm_meas : ∀ n k, Measurable (term n k) := fun n k ↦ by
    by_cases hk : k < 2 ^ n
    · have heq : term n k = {p : ℝ × ℂ | p.2 ∈ dyadicTopHalf p.1 (1 / 2) n k}.indicator
          (fun p ↦ avg n k p.1) := by ext ⟨α, z⟩; simp [term, hk, Set.indicator]
      rw [heq]
      exact ((((continuous_diskArea_dyadicTopHalf_inter Ω n k).measurable.inv.mul
        (continuous_setLIntegral_dyadicTopHalf_inter hΩ hw n k).measurable)).comp
          measurable_fst).indicator (measurableSet_mem_dyadicTopHalf hk)
    · have heq : term n k = fun _ ↦ (0 : ℝ≥0∞) := by ext ⟨α, z⟩; simp [term, hk]
      rw [heq]; exact measurable_const
  have heq : (fun p : ℝ × ℂ ↦ denseDyadicRestrict Ω w p.1 p.2) = fun p ↦
      if p ∈ {p : ℝ × ℂ | p.2 ∈ denseDyadicDomain (1 / 18) p.1 Ω} then
        ⨆ n : ℕ, ⨆ k : ℕ, term n k p
      else 1 := by
    ext ⟨α, z⟩
    by_cases hmem : (α, z) ∈ {p : ℝ × ℂ | p.2 ∈ denseDyadicDomain (1 / 18) p.1 Ω}
    · obtain ⟨p, hp, hzp⟩ := mem_denseDyadicDomain_iff.mp hmem
      simp only [hmem, ↓reduceIte]; rw [denseDyadicRestrict_eq_of_mem_tile hp hzp]; symm
      refine le_antisymm (iSup₂_le fun n k ↦ ?_) (le_iSup₂_of_le p.1 p.2 (by
        dsimp [term]; split_ifs with h <;> [rfl; exact (h ⟨hp.1, hzp⟩).elim]))
      dsimp [term]; split_ifs with hnk
      · obtain ⟨hn, hk⟩ := eq_dyadicGen_and_dyadicIdx_of_mem_dyadicTopHalf hnk.1 hnk.2
        obtain ⟨hn', hk'⟩ := eq_dyadicGen_and_dyadicIdx_of_mem_dyadicTopHalf hp.1 hzp
        rw [hn, hk, ← hn', ← hk']
      · exact zero_le
    · simp only [hmem, ↓reduceIte]; exact denseDyadicRestrict_of_notMem (one_div (18 : ℝ) ▸ hmem)
  rw [heq]
  exact Measurable.ite measurableSet_denseDyadicDomain_prod
    (Measurable.iSup fun n ↦ Measurable.iSup fun k ↦ hterm_meas n k) measurable_const

/-! ### 3. Uniform dyadic oscillation, tile $L^q$ averages, and anchor bounds -/

/-- Whenever `Ω` is a nonempty union of Carleson `1 / 2`-top halves,
`denseDyadicDomain (1 / 18) α Ω` has strictly positive `diskArea` for every rotation `α : ℝ`. -/
theorem diskArea_denseDyadicDomain_pos {Ω : Set ℂ} (hΩ : IsUnionOfTopHalves Ω)
    (hΩ_ne : Ω.Nonempty) (α : ℝ) : 0 < diskArea (denseDyadicDomain (1 / 18) α Ω) := by
  rcases isUnionOfTopHalves_iff.mp hΩ with ⟨S, hS, rfl⟩
  obtain ⟨z₀, hz₀⟩ := hΩ_ne
  simp only [Set.mem_iUnion, exists_prop] at hz₀
  obtain ⟨⟨a, len⟩, hpS, _⟩ := hz₀
  obtain ⟨hlen0, hlen1⟩ := hS _ hpS
  obtain ⟨_, _, _, hanc⟩ := exists_finite_topHalf_anchors_hitting_denseDyadicTiles
    (by norm_num : (1 / 18 : ℝ) ≤ 1 / 18) α a hlen0 hlen1
  obtain ⟨_, _, hzD, _⟩ := hanc _ (Set.subset_biUnion_of_mem
    (u := fun p : ℝ × ℝ ↦ carlesonTopHalf (1 / 2) p.1 p.2) hpS)
  obtain ⟨p, hp, _⟩ := mem_denseDyadicDomain_iff.mp hzD
  exact (diskArea_dyadicTopHalf_pos (by norm_num) (by norm_num) p.1 p.2).trans_le
    (measure_mono (Set.subset_biUnion_of_mem
      (u := fun q : ℕ × ℕ ↦ dyadicTopHalf α (1 / 2) q.1 q.2) hp))

/-- Strict positivity of `diskArea (T_p ∩ Ω)` for any dense tile
`p ∈ denseDyadicTiles (1 / 18) α Ω`. -/
lemma tile_inter_diskArea_pos {Ω : Set ℂ} {α : ℝ} {p : ℕ × ℕ}
    (hp : p ∈ denseDyadicTiles (1 / 18) α Ω) :
    0 < diskArea (dyadicTopHalf α (1 / 2) p.1 p.2 ∩ Ω) :=
  (ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (by norm_num)).ne'
    (diskArea_dyadicTopHalf_pos (by norm_num) (by norm_num) p.1 p.2).ne').trans_le hp.2

/-- Upper bound for a `diskArea`-average from a pointwise upper bound on `E`. -/
lemma avg_le_of_mul_le {E : Set ℂ} (hE_null : NullMeasurableSet E diskArea)
    (hE_pos : 0 < diskArea E) (hE_top : diskArea E ≠ ∞) {f : ℂ → ℝ≥0∞} {C : ℝ≥0∞}
    (hf : ∀ u ∈ E, f u ≤ C) : (diskArea E)⁻¹ * ∫⁻ u in E, f u ∂diskArea ≤ C :=
  (mul_le_mul' le_rfl (lintegral_mono_ae ((ae_restrict_mem₀ hE_null).mono fun u hu ↦
    hf u hu))).trans_eq (by
      rw [setLIntegral_const, mul_left_comm, ENNReal.inv_mul_cancel hE_pos.ne' hE_top, mul_one])

/-- Lower bound for a `diskArea`-average from a pointwise lower bound on `E`. -/
lemma le_avg_of_le {E : Set ℂ} (hE_null : NullMeasurableSet E diskArea)
    (hE_pos : 0 < diskArea E) (hE_top : diskArea E ≠ ∞) {f : ℂ → ℝ≥0∞} {C : ℝ≥0∞}
    (hf : ∀ u ∈ E, C ≤ f u) : C ≤ (diskArea E)⁻¹ * ∫⁻ u in E, f u ∂diskArea := by
  calc C = (diskArea E)⁻¹ * (C * diskArea E) := by
        rw [mul_left_comm, ENNReal.inv_mul_cancel hE_pos.ne' hE_top, mul_one]
    _ = (diskArea E)⁻¹ * ∫⁻ _ in E, C ∂diskArea := by rw [setLIntegral_const]
    _ ≤ (diskArea E)⁻¹ * ∫⁻ u in E, f u ∂diskArea :=
        mul_le_mul' le_rfl (lintegral_mono_ae ((ae_restrict_mem₀ hE_null).mono fun u hu ↦ hf u hu))

/-- Positivity and finiteness of the tile average of `w` over `T_p ∩ Ω`. -/
lemma avg_pos_lt_top_of_osc {Ω : Set ℂ} (hΩ : NullMeasurableSet Ω diskArea) {L : ℝ}
    {w : ℂ → ℝ≥0∞} (hw : HasBddHypOscOnWith Ω L w) {α : ℝ} {p : ℕ × ℕ}
    (hp : p ∈ denseDyadicTiles (1 / 18) α Ω) :
    0 < (diskArea (dyadicTopHalf α (1 / 2) p.1 p.2 ∩ Ω))⁻¹ *
        ∫⁻ u in dyadicTopHalf α (1 / 2) p.1 p.2 ∩ Ω, w u ∂diskArea ∧
      (diskArea (dyadicTopHalf α (1 / 2) p.1 p.2 ∩ Ω))⁻¹ *
        ∫⁻ u in dyadicTopHalf α (1 / 2) p.1 p.2 ∩ Ω, w u ∂diskArea < ∞ := by
  set T := dyadicTopHalf α (1 / 2) p.1 p.2
  have hTO_null : NullMeasurableSet (T ∩ Ω) diskArea :=
    (dyadicTopHalf_def α (1 / 2) p.1 p.2 ▸
      measurableSet_carlesonTopHalf.nullMeasurableSet).inter hΩ
  have hTO_pos := tile_inter_diskArea_pos hp
  have hne : (T ∩ Ω).Nonempty := by
    by_contra hmt; rw [Set.not_nonempty_iff_eq_empty.mp hmt, measure_empty] at hTO_pos
    exact lt_irrefl _ hTO_pos
  obtain ⟨u₀, hu₀T, hu₀Ω⟩ := hne
  obtain ⟨hL0, hfin, hosc⟩ := hasBddHypOscOnWith_iff.mp hw
  obtain ⟨hw₀0, hw₀top⟩ := hfin u₀ ⟨hu₀Ω, dyadicTopHalf_subset_ball hu₀T⟩
  set C := L * (1 + (4 + 4 * Real.pi))
  have hsand : ∀ u ∈ T ∩ Ω, ENNReal.ofReal (Real.exp (-C)) * w u₀ ≤ w u ∧
      w u ≤ ENNReal.ofReal (Real.exp C) * w u₀ := fun u ⟨huT, huΩ⟩ ↦ by
    have hub := dyadicTopHalf_subset_ball huT
    obtain ⟨hwu0, hwutop⟩ := hfin u ⟨huΩ, hub⟩
    have hdist := (hyperbolicDist_le_of_mem_carlesonTopHalf (by norm_num) (by positivity) huT
      hu₀T).trans_eq (by ring : (2 + 2 * Real.pi) / (1 - (1 / 2 : ℝ)) = 4 + 4 * Real.pi)
    exact ennreal_sand_of_abs_log_sub_le hwu0 hwutop hw₀0 hw₀top
      ((hosc u ⟨huΩ, hub⟩ u₀ ⟨hu₀Ω, dyadicTopHalf_subset_ball hu₀T⟩).trans
        (mul_le_mul_of_nonneg_left (by linarith) hL0))
  exact ⟨(ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne' hw₀0.ne').trans_le
      (le_avg_of_le hTO_null hTO_pos (measure_ne_top _ _) fun u hu ↦ (hsand u hu).1),
    (avg_le_of_mul_le hTO_null hTO_pos (measure_ne_top _ _) fun u hu ↦ (hsand u hu).2).trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hw₀top)⟩

private lemma denseDyadicRestrict_le_mul_of_mem_tile {Ω : Set ℂ} (hΩ : IsUnionOfTopHalves Ω)
    {L : ℝ} {w : ℂ → ℝ≥0∞} (hw : HasBddHypOscOnWith Ω L w) {α : ℝ}
    {pz pζ : ℕ × ℕ} (hpz : pz ∈ denseDyadicTiles (1 / 18) α Ω)
    (hpζ : pζ ∈ denseDyadicTiles (1 / 18) α Ω)
    {z ζ : ℂ} (hzpz : z ∈ dyadicTopHalf α (1 / 2) pz.1 pz.2)
    (hζpζ : ζ ∈ dyadicTopHalf α (1 / 2) pζ.1 pζ.2) :
    denseDyadicRestrict Ω w α z ≤
      ENNReal.ofReal (Real.exp (7 * L * (1 + dyadicHyperbolicDist α z ζ))) *
        denseDyadicRestrict Ω w α ζ := by
  obtain ⟨hL0, hfin, hosc⟩ := hasBddHypOscOnWith_iff.mp hw
  obtain ⟨hnz, hkz⟩ := eq_dyadicGen_and_dyadicIdx_of_mem_dyadicTopHalf hpz.1 hzpz
  obtain ⟨hnζ, hkζ⟩ := eq_dyadicGen_and_dyadicIdx_of_mem_dyadicTopHalf hpζ.1 hζpζ
  let Tz := dyadicTopHalf α (1 / 2) pz.1 pz.2; let Tζ := dyadicTopHalf α (1 / 2) pζ.1 pζ.2
  have hTz_null : NullMeasurableSet (Tz ∩ Ω) diskArea :=
    (dyadicTopHalf_def α (1 / 2) pz.1 pz.2 ▸
      measurableSet_carlesonTopHalf.nullMeasurableSet).inter
        (IsUnionOfTopHalves.nullMeasurableSet hΩ)
  have hTζ_null : NullMeasurableSet (Tζ ∩ Ω) diskArea :=
    (dyadicTopHalf_def α (1 / 2) pζ.1 pζ.2 ▸
      measurableSet_carlesonTopHalf.nullMeasurableSet).inter
        (IsUnionOfTopHalves.nullMeasurableSet hΩ)
  set C : ℝ := 7 * L * (1 + dyadicHyperbolicDist α z ζ)
  have hpt : ∀ u ∈ Tz ∩ Ω, ∀ v ∈ Tζ ∩ Ω,
      w u ≤ ENNReal.ofReal (Real.exp C) * w v := fun u ⟨huT, huΩ⟩ v ⟨hvT, hvΩ⟩ ↦ by
    have hub := dyadicTopHalf_subset_ball huT; have hvb := dyadicTopHalf_subset_ball hvT
    obtain ⟨hgu, hiu⟩ := eq_dyadicGen_and_dyadicIdx_of_mem_dyadicTopHalf hpz.1 huT
    obtain ⟨hgv, hiv⟩ := eq_dyadicGen_and_dyadicIdx_of_mem_dyadicTopHalf hpζ.1 hvT
    have hd_eq : dyadicHyperbolicDist α u v = dyadicHyperbolicDist α z ζ := by
      simp only [dyadicHyperbolicDist_def, dyadicLCAGen_def, ← hgu, ← hiu, ← hgv, ← hiv,
        ← hnz, ← hkz, ← hnζ, ← hkζ]
    have hhyp := (hyperbolicDist_le_dyadicHyperbolicDist α hub hvb).trans_eq (by rw [hd_eq])
    obtain ⟨hwu0, hwutop⟩ := hfin u ⟨huΩ, hub⟩; obtain ⟨hwv0, hwvtop⟩ := hfin v ⟨hvΩ, hvb⟩
    have hlog : Real.log (w u).toReal - Real.log (w v).toReal ≤ C := by
      calc Real.log (w u).toReal - Real.log (w v).toReal
          ≤ |Real.log (w u).toReal - Real.log (w v).toReal| := le_abs_self _
        _ ≤ L * (1 + TauCeti.hyperbolicDist u v) := hosc u ⟨huΩ, hub⟩ v ⟨hvΩ, hvb⟩
        _ ≤ L * (1 + 6 * (1 + dyadicHyperbolicDist α z ζ)) :=
            mul_le_mul_of_nonneg_left (add_le_add_right hhyp 1) hL0
        _ ≤ C := by dsimp [C]; nlinarith [dyadicHyperbolicDist_nonneg α z ζ]
    exact ennreal_le_exp_mul_of_log_sub_le hwu0 hwutop hwv0 hwvtop hlog
  rw [denseDyadicRestrict_eq_of_mem_tile hpζ hζpζ]
  calc denseDyadicRestrict Ω w α z
      ≤ (diskArea (Tζ ∩ Ω))⁻¹ *
          ∫⁻ v in Tζ ∩ Ω, ENNReal.ofReal (Real.exp C) * w v ∂diskArea :=
        le_avg_of_le hTζ_null (tile_inter_diskArea_pos hpζ) (measure_ne_top _ _) fun v hv ↦ by
          rw [denseDyadicRestrict_eq_of_mem_tile hpz hzpz]
          exact avg_le_of_mul_le hTz_null (tile_inter_diskArea_pos hpz) (measure_ne_top _ _)
            fun u hu ↦ hpt u hu v hv
    _ = ENNReal.ofReal (Real.exp C) *
          ((diskArea (Tζ ∩ Ω))⁻¹ * ∫⁻ v in Tζ ∩ Ω, w v ∂diskArea) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, mul_left_comm]

/-- Uniform dyadic bounded hyperbolic oscillation `7 * L` for `denseDyadicRestrict Ω w α` on
`denseDyadicDomain (1 / 18) α Ω`. -/
theorem hasDyadicBddHypOscOnWith_denseDyadicRestrict {Ω : Set ℂ} (hΩ : IsUnionOfTopHalves Ω)
    {L : ℝ} {w : ℂ → ℝ≥0∞} (hw : HasBddHypOscOnWith Ω L w) (α : ℝ) :
    HasDyadicBddHypOscOnWith α (denseDyadicDomain (1 / 18) α Ω) (7 * L)
      (denseDyadicRestrict Ω w α) := by
  refine ⟨mul_nonneg (by norm_num) (hasBddHypOscOnWith_iff.mp hw).1, fun z ⟨hzD, _⟩ ↦ ?_,
    fun z ⟨hzD, _⟩ ζ ⟨hζD, _⟩ ↦ ?_⟩
  · obtain ⟨p, hp, hzp⟩ := mem_denseDyadicDomain_iff.mp hzD
    rw [denseDyadicRestrict_eq_of_mem_tile hp hzp]
    exact avg_pos_lt_top_of_osc (IsUnionOfTopHalves.nullMeasurableSet hΩ) hw hp
  · obtain ⟨pz, hpz, hzpz⟩ := mem_denseDyadicDomain_iff.mp hzD
    obtain ⟨pζ, hpζ, hζpζ⟩ := mem_denseDyadicDomain_iff.mp hζD
    have hz_fin := avg_pos_lt_top_of_osc (IsUnionOfTopHalves.nullMeasurableSet hΩ) hw hpz
    have hζ_fin := avg_pos_lt_top_of_osc (IsUnionOfTopHalves.nullMeasurableSet hΩ) hw hpζ
    rw [← denseDyadicRestrict_eq_of_mem_tile hpz hzpz] at hz_fin
    rw [← denseDyadicRestrict_eq_of_mem_tile hpζ hζpζ] at hζ_fin
    have h2 := dyadicHyperbolicDist_comm α ζ z ▸
      denseDyadicRestrict_le_mul_of_mem_tile hΩ hw hpζ hpz hζpζ hzpz
    rw [abs_sub_comm]
    refine abs_log_sub_le_of_sand hζ_fin.1 hζ_fin.2 hz_fin.1 hz_fin.2 ?_ h2
    calc ENNReal.ofReal (Real.exp (-(7 * L * (1 + dyadicHyperbolicDist α z ζ)))) *
            denseDyadicRestrict Ω w α z
        ≤ ENNReal.ofReal (Real.exp (-(7 * L * (1 + dyadicHyperbolicDist α z ζ)))) *
            (ENNReal.ofReal (Real.exp (7 * L * (1 + dyadicHyperbolicDist α z ζ))) *
              denseDyadicRestrict Ω w α ζ) := by
          gcongr; exact denseDyadicRestrict_le_mul_of_mem_tile hΩ hw hpz hpζ hzpz hζpζ
      _ = denseDyadicRestrict Ω w α ζ := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add,
            neg_add_cancel, Real.exp_zero, ENNReal.ofReal_one, one_mul]

/-- If a dyadic `1 / 2`-top half `dyadicTopHalf α (1 / 2) m j` meets `dyadicSquare α n k`, it
is contained in `dyadicSquare α n k`. -/
lemma dyadicTopHalf_subset_dyadicSquare_of_nonempty {α : ℝ} {m j n k : ℕ}
    (hj : j < 2 ^ m) (hk : k < 2 ^ n)
    (hne : (dyadicTopHalf α (1 / 2) m j ∩ dyadicSquare α n k).Nonempty) :
    dyadicTopHalf α (1 / 2) m j ⊆ dyadicSquare α n k := by
  obtain ⟨u, huT, huS⟩ := hne
  have hnm : n ≤ m := by
    by_contra! hmn
    have hpow : (2 : ℝ)⁻¹ ^ n ≤ (2 : ℝ)⁻¹ ^ (m + 1) :=
      pow_le_pow_of_le_one (by positivity : (0 : ℝ) ≤ 2⁻¹) (by norm_num) hmn
    have h1 : (2 : ℝ)⁻¹ ^ (m + 1) = (1 - 1 / 2 : ℝ) * (2 : ℝ)⁻¹ ^ m := by rw [pow_succ']; ring
    rw [dyadicTopHalf_def, mem_carlesonTopHalf_iff] at huT
    rw [dyadicSquare_def, mem_carlesonSquare_iff] at huS
    linarith [huT.2.2.1, huS.2.2]
  have huSmj : u ∈ dyadicSquare α m j :=
    (dyadicTopHalf_def α (1 / 2) m j ▸ carlesonTopHalf_subset_carlesonSquare) huT
  rcases dyadicSquare_subset_or_disjoint α hk hj hnm with ⟨_, hsub⟩ | hdisj
  · exact (dyadicTopHalf_def α (1 / 2) m j ▸ carlesonTopHalf_subset_carlesonSquare).trans hsub
  · exact (Set.disjoint_left.mp hdisj huS huSmj).elim

private lemma avg_rpow_le_rpow_avg {E : Set ℂ} (hE_pos : 0 < diskArea E)
    (hE_top : diskArea E ≠ ∞) {q : ℝ} (hq : 1 < q) {w : ℂ → ℝ≥0∞}
    (hw_meas : AEMeasurable w (diskArea.restrict E)) :
    ((diskArea E)⁻¹ * ∫⁻ u in E, w u ∂diskArea) ^ q ≤
      (diskArea E)⁻¹ * ∫⁻ u in E, w u ^ q ∂diskArea := by
  let μ : Measure ℂ := (diskArea E)⁻¹ • diskArea.restrict E
  have hprob : IsProbabilityMeasure μ := ⟨by
    dsimp [μ]; rw [smul_apply, smul_eq_mul, Measure.restrict_apply_univ,
      ENNReal.inv_mul_cancel hE_pos.ne' hE_top]⟩
  have hholder := ENNReal.lintegral_mul_le_Lp_mul_Lq μ (.conjExponent hq)
    (hw_meas.mono_ac Measure.smul_absolutelyContinuous)
    (aemeasurable_const : AEMeasurable (fun _ : ℂ ↦ (1 : ℝ≥0∞)) μ)
  simp only [mul_one, ENNReal.one_rpow, lintegral_const, measure_univ] at hholder
  have hpow := ENNReal.rpow_le_rpow hholder (zero_lt_one.trans hq).le
  rw [← ENNReal.rpow_mul, one_div_mul_cancel (zero_lt_one.trans hq).ne', ENNReal.rpow_one] at hpow
  simpa only [μ, lintegral_smul_measure, smul_eq_mul, Pi.mul_def, mul_one] using hpow

/-- On every dyadic Carleson square `dyadicSquare α n k`, the `L^q` integral of
`denseDyadicRestrict Ω w α` on `denseDyadicDomain (1 / 18) α Ω` is at most `18` times the `L^q`
integral of `w` on `Ω`. -/
lemma denseDyadicRestrict_rpow_lintegral_le {Ω : Set ℂ} (hΩ : NullMeasurableSet Ω diskArea)
    {q : ℝ} (hq : 1 < q) {w : ℂ → ℝ≥0∞} (hw_meas : AEMeasurable w (diskArea.restrict Ω))
    (α : ℝ) {n k : ℕ} (hk : k < 2 ^ n) :
    ∫⁻ z in dyadicSquare α n k ∩ denseDyadicDomain (1 / 18) α Ω,
        denseDyadicRestrict Ω w α z ^ q ∂diskArea ≤
      18 * ∫⁻ u in dyadicSquare α n k ∩ Ω, w u ^ q ∂diskArea := by
  classical
  let S := dyadicSquare α n k
  let G : Set (ℕ × ℕ) :=
    {p ∈ denseDyadicTiles (1 / 18) α Ω | dyadicTopHalf α (1 / 2) p.1 p.2 ⊆ S}
  have hset_eq :
      S ∩ denseDyadicDomain (1 / 18) α Ω = ⋃ p ∈ G, dyadicTopHalf α (1 / 2) p.1 p.2 := by
    ext z; simp only [S, G, mem_inter_iff, mem_denseDyadicDomain_iff, mem_iUnion, mem_sep_iff,
      exists_prop]
    exact ⟨fun ⟨hzS, p, hp, hzp⟩ ↦
        ⟨p, ⟨hp, dyadicTopHalf_subset_dyadicSquare_of_nonempty hp.1 hk ⟨z, hzp, hzS⟩⟩, hzp⟩,
      fun ⟨p, ⟨hp, hsub⟩, hzp⟩ ↦ ⟨hsub hzp, p, hp, hzp⟩⟩
  have hdisj : G.PairwiseDisjoint (fun p : ℕ × ℕ ↦ dyadicTopHalf α (1 / 2) p.1 p.2) :=
    fun p hp q' hq' hpq ↦ Set.disjoint_left.mpr fun z hzp hzq ↦ by
      obtain ⟨h1, h2⟩ := eq_dyadicGen_and_dyadicIdx_of_mem_dyadicTopHalf hp.1.1 hzp
      obtain ⟨h3, h4⟩ := eq_dyadicGen_and_dyadicIdx_of_mem_dyadicTopHalf hq'.1.1 hzq
      exact hpq (Prod.ext (h1.trans h3.symm) (h2.trans h4.symm))
  have hmeas_T : ∀ p ∈ G, MeasurableSet (dyadicTopHalf α (1 / 2) p.1 p.2) := fun p _ ↦
    dyadicTopHalf_def α (1 / 2) p.1 p.2 ▸ measurableSet_carlesonTopHalf
  have htile_le : ∀ p ∈ G, ∫⁻ z in dyadicTopHalf α (1 / 2) p.1 p.2,
      denseDyadicRestrict Ω w α z ^ q ∂diskArea ≤
        18 * ∫⁻ u in dyadicTopHalf α (1 / 2) p.1 p.2 ∩ Ω, w u ^ q ∂diskArea := fun p hp ↦ by
    let T := dyadicTopHalf α (1 / 2) p.1 p.2
    have hconst : ∫⁻ z in T, denseDyadicRestrict Ω w α z ^ q ∂diskArea =
        ∫⁻ _ in T, ((diskArea (T ∩ Ω))⁻¹ * ∫⁻ u in T ∩ Ω, w u ∂diskArea) ^ q ∂diskArea :=
      lintegral_congr_ae ((ae_restrict_mem (hmeas_T p hp)).mono fun z hz ↦ by
        dsimp only; rw [denseDyadicRestrict_eq_of_mem_tile hp.1 hz])
    rw [hconst, setLIntegral_const]
    have hjensen := avg_rpow_le_rpow_avg (tile_inter_diskArea_pos hp.1) (measure_ne_top _ _) hq
      (hw_meas.mono_measure (Measure.restrict_mono Set.inter_subset_right le_rfl))
    have hof : ENNReal.ofReal (1 / 18 : ℝ) = (1 / 18 : ℝ≥0∞) := by
      rw [ENNReal.ofReal_div_of_pos (by norm_num)]; norm_num
    have h18 : diskArea T ≤ 18 * diskArea (T ∩ Ω) := by
      calc diskArea T = 18 * ((1 / 18 : ℝ≥0∞) * diskArea T) := by
            rw [← mul_assoc, one_div, ENNReal.mul_inv_cancel (by norm_num) (by simp), one_mul]
        _ ≤ 18 * diskArea (T ∩ Ω) := mul_le_mul' le_rfl (hof ▸ hp.1.2)
    calc ((diskArea (T ∩ Ω))⁻¹ * ∫⁻ u in T ∩ Ω, w u ∂diskArea) ^ q * diskArea T
        ≤ ((diskArea (T ∩ Ω))⁻¹ * ∫⁻ u in T ∩ Ω, w u ^ q ∂diskArea) * (18 * diskArea (T ∩ Ω)) :=
          mul_le_mul' hjensen h18
      _ = 18 * ∫⁻ u in T ∩ Ω, w u ^ q ∂diskArea := by
          rw [mul_left_comm _ 18, mul_right_comm (diskArea (T ∩ Ω))⁻¹,
            ENNReal.inv_mul_cancel (tile_inter_diskArea_pos hp.1).ne' (measure_ne_top _ _), one_mul]
  calc ∫⁻ z in S ∩ denseDyadicDomain (1 / 18) α Ω,
          denseDyadicRestrict Ω w α z ^ q ∂diskArea
      = ∑' p : G, ∫⁻ z in dyadicTopHalf α (1 / 2) p.1.1 p.1.2,
          denseDyadicRestrict Ω w α z ^ q ∂diskArea := by
        rw [hset_eq, lintegral_biUnion (Set.to_countable G) hmeas_T hdisj]
    _ ≤ ∑' p : G, 18 * ∫⁻ u in dyadicTopHalf α (1 / 2) p.1.1 p.1.2 ∩ Ω, w u ^ q ∂diskArea :=
        tsum_le_tsum fun p ↦ htile_le p.1 p.2
    _ = 18 * ∫⁻ u in ⋃ p ∈ G, (dyadicTopHalf α (1 / 2) p.1 p.2 ∩ Ω), w u ^ q ∂diskArea := by
        rw [ENNReal.tsum_mul_left]
        rw [lintegral_biUnion₀ (Set.to_countable G)
          (fun p hp ↦ (hmeas_T p hp).nullMeasurableSet.inter hΩ)
          (fun p hp q' hq' hpq ↦ ((hdisj hp hq' hpq).mono Set.inter_subset_left
            Set.inter_subset_left).aedisjoint)]
    _ ≤ 18 * ∫⁻ u in S ∩ Ω, w u ^ q ∂diskArea :=
        mul_le_mul' le_rfl (lintegral_mono_set (iUnion₂_subset fun p hp ↦
          Set.inter_subset_inter_left Ω hp.2))

/-- On any dense tile `p ∈ denseDyadicTiles (1 / 18) α Ω`, any point value `w u` (`u ∈ T_p ∩ Ω`)
is controlled by `exp (L * (1 + (4 + 4 * π))) * denseDyadicRestrict Ω w α z` for `z ∈ T_p`. -/
lemma denseDyadicRestrict_tile_ratio_le {Ω : Set ℂ} (hΩ : IsUnionOfTopHalves Ω) {L : ℝ}
    {w : ℂ → ℝ≥0∞} (hw : HasBddHypOscOnWith Ω L w) {α : ℝ} {p : ℕ × ℕ}
    (hp : p ∈ denseDyadicTiles (1 / 18) α Ω) {z u : ℂ} (hz : z ∈ dyadicTopHalf α (1 / 2) p.1 p.2)
    (hu : u ∈ dyadicTopHalf α (1 / 2) p.1 p.2 ∩ Ω) :
    w u ≤ ENNReal.ofReal (Real.exp (L * (1 + (4 + 4 * Real.pi)))) *
      denseDyadicRestrict Ω w α z := by
  obtain ⟨hL0, hfin, hosc⟩ := hasBddHypOscOnWith_iff.mp hw
  let T := dyadicTopHalf α (1 / 2) p.1 p.2
  have hT_null : NullMeasurableSet (T ∩ Ω) diskArea :=
    (dyadicTopHalf_def α (1 / 2) p.1 p.2 ▸
      measurableSet_carlesonTopHalf.nullMeasurableSet).inter
        (IsUnionOfTopHalves.nullMeasurableSet hΩ)
  have hub := dyadicTopHalf_subset_ball hu.1
  obtain ⟨hwu0, hwutop⟩ := hfin u ⟨hu.2, hub⟩
  rw [denseDyadicRestrict_eq_of_mem_tile hp hz]
  calc w u ≤ (diskArea (T ∩ Ω))⁻¹ * ∫⁻ v in T ∩ Ω,
          ENNReal.ofReal (Real.exp (L * (1 + (4 + 4 * Real.pi)))) * w v ∂diskArea :=
        le_avg_of_le hT_null (tile_inter_diskArea_pos hp) (measure_ne_top _ _) fun v hv ↦ by
          have hvb := dyadicTopHalf_subset_ball hv.1
          obtain ⟨hwv0, hwvtop⟩ := hfin v ⟨hv.2, hvb⟩
          have hdist := (hyperbolicDist_le_of_mem_carlesonTopHalf (by norm_num) (by positivity) hu.1
            hv.1).trans_eq (by ring : (2 + 2 * Real.pi) / (1 - (1 / 2 : ℝ)) = 4 + 4 * Real.pi)
          exact ennreal_le_exp_mul_of_log_sub_le hwu0 hwutop hwv0 hwvtop
            ((le_abs_self _).trans ((hosc u ⟨hu.2, hub⟩ v ⟨hv.2, hvb⟩).trans
              (mul_le_mul_of_nonneg_left (add_le_add_right hdist 1) hL0)))
    _ = ENNReal.ofReal (Real.exp (L * (1 + (4 + 4 * Real.pi)))) *
        ((diskArea (T ∩ Ω))⁻¹ * ∫⁻ v in T ∩ Ω, w v ∂diskArea) := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, mul_left_comm]

/-- Anchor oscillation bound between `denseDyadicRestrict Ω w α z_α` and `w z` when `z_α` lies
within hyperbolic distance `R` of `z ∈ Ω ∩ ball 0 1`. -/
lemma denseDyadicRestrict_log_diff_anchor {Ω : Set ℂ} (hΩ : IsUnionOfTopHalves Ω)
    {L : ℝ} {w : ℂ → ℝ≥0∞} (hw : HasBddHypOscOnWith Ω L w) {α : ℝ} {z_α z : ℂ}
    (hzαD : z_α ∈ denseDyadicDomain (1 / 18) α Ω) (hz : z ∈ Ω ∩ ball (0 : ℂ) 1)
    {R : ℝ} (hd : TauCeti.hyperbolicDist z_α z ≤ R) :
    |Real.log (denseDyadicRestrict Ω w α z_α).toReal - Real.log (w z).toReal| ≤
      L * (1 + 6 + R) := by
  obtain ⟨hL0, hfin, hosc⟩ := hasBddHypOscOnWith_iff.mp hw
  obtain ⟨p, hp, hzp⟩ := mem_denseDyadicDomain_iff.mp hzαD
  let T := dyadicTopHalf α (1 / 2) p.1 p.2
  have hT_null : NullMeasurableSet (T ∩ Ω) diskArea :=
    (dyadicTopHalf_def α (1 / 2) p.1 p.2 ▸
      measurableSet_carlesonTopHalf.nullMeasurableSet).inter
        (IsUnionOfTopHalves.nullMeasurableSet hΩ)
  obtain ⟨hz0, hztop⟩ := hfin z hz
  have hα_fin := avg_pos_lt_top_of_osc (IsUnionOfTopHalves.nullMeasurableSet hΩ) hw hp
  rw [← denseDyadicRestrict_eq_of_mem_tile hp hzp] at hα_fin
  set C := L * (1 + 6 + R)
  have hsand : ∀ u ∈ T ∩ Ω,
      ENNReal.ofReal (Real.exp (-C)) * w z ≤ w u ∧ w u ≤ ENNReal.ofReal (Real.exp C) * w z :=
    fun u ⟨huT, huΩ⟩ ↦ by
      have hub := dyadicTopHalf_subset_ball huT; have hzαb := dyadicTopHalf_subset_ball hzp
      have hduα : TauCeti.hyperbolicDist u z_α ≤ 6 := by
        simpa [dyadicHyperbolicDist_eq_zero_of_mem_tile hp.1 huT hzp] using
          hyperbolicDist_le_dyadicHyperbolicDist α hub hzαb
      have hdist := (TauCeti.hyperbolicDist_triangle hub hz.2 hzαb).trans (add_le_add hduα hd)
      obtain ⟨hwu0, hwutop⟩ := hfin u ⟨huΩ, hub⟩
      exact ennreal_sand_of_abs_log_sub_le hwu0 hwutop hz0 hztop
        ((hosc u ⟨huΩ, hub⟩ z hz).trans (mul_le_mul_of_nonneg_left (by linarith) hL0))
  have havg_lo := le_avg_of_le hT_null (tile_inter_diskArea_pos hp) (measure_ne_top _ _)
    fun u hu ↦ (hsand u hu).1
  have havg_hi := avg_le_of_mul_le hT_null (tile_inter_diskArea_pos hp) (measure_ne_top _ _)
    fun u hu ↦ (hsand u hu).2
  rw [← denseDyadicRestrict_eq_of_mem_tile hp hzp] at havg_lo havg_hi
  exact abs_log_sub_le_of_sand hα_fin.1 hα_fin.2 hz0 hztop havg_lo havg_hi

end PaperLib.Analysis.Complex.BekolleBonami
