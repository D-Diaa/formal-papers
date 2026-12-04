module

public import PaperLib.Analysis.HarmonicAnalysis.MuckenhouptWeight.CoifmanFefferman
public import PaperLib.Analysis.HarmonicAnalysis.MultipleWeight.SharpMaximal

import TauCeti.Analysis.SpecialFunctions.Pow.Integral
import TauCeti.MeasureTheory.Measure.Haar.EuclideanSpace
import TauCeti.MeasureTheory.Measure.WithDensity

/-!
# Weighted Fefferman–Stein Inequality for $A_\infty$ Weights

This module proves the weighted Fefferman–Stein inequality on $\mathbb{R}^d$ (`d ≥ 1`,
`0 < p, r < ∞`, $w \in A_\infty(\mathrm{volume})$) for both the ball $r$-sharp maximal function
`TauCeti.sharpMaximalFunctionR` and the cube $r$-sharp maximal function
`TauCeti.sharpCubeMaximalFunctionR`:
$$\|f\|_{L^p(w)} \lesssim_{d, p, r, w} \|\mathscr{M}_r^\sharp f\|_{L^p(w)}$$
whenever $\mathcal{M}_r f \in L^p(\mathbb{R}^d)$, via Calderón–Zygmund good-$\lambda$ estimates
for $A_\infty$ weights on `Fin d → ℝ` and Euclidean transfer across `MeasurableEquiv.toLp 2`,
together with hypothesis-sharpness witnesses.

## Main declarations

* `TauCeti.ae_enorm_le_uncenteredMaximalFunctionR`: Lebesgue differentiation bound
  `‖f x‖ₑ ≤ uncenteredMaximalFunctionR volume r f x` a.e. on `EuclideanSpace ℝ (Fin d)` when
  `uncenteredMaximalFunctionR volume r f < ∞` a.e. (`0 < r`).
* `TauCeti.exists_eLpNorm_le_eLpNorm_sharpMaximalFunctionR_withDensity_of_eLpNorm_lt_top`:
  weighted Fefferman–Stein inequality for `sharpMaximalFunctionR` on `EuclideanSpace ℝ (Fin d)`
  (`d ≥ 1`, `0 < p, p₀, r < ∞`, `w ∈ A_∞(volume)`) under unweighted `L^{p₀}` decay of
  `uncenteredMaximalFunctionR volume r f`.
* `TauCeti.exists_eLpNorm_le_eLpNorm_sharpMaximalFunctionR_withDensity`: weighted Fefferman–Stein
  inequality for `sharpMaximalFunctionR` on `EuclideanSpace ℝ (Fin d)` (`d ≥ 1`, `0 < p, r < ∞`,
  `w ∈ A_∞(volume)`).
* `TauCeti.exists_eLpNorm_le_eLpNorm_sharpCubeMaximalFunctionR_withDensity`: weighted
  Fefferman–Stein inequality for `sharpCubeMaximalFunctionR` on `EuclideanSpace ℝ (Fin d)`
  (`d ≥ 1`, `0 < p, r < ∞`, `w ∈ A_∞(volume)`).
* `TauCeti.not_eLpNorm_le_sharpMaximalFunctionR_of_const`: hypothesis-sharpness witness showing
  `eLpNorm (uncenteredMaximalFunctionR volume r f) (ENNReal.ofReal p) volume < ∞`
  cannot be dropped.
-/

@[expose] public section

open Filter MeasureTheory Metric Module Set WithLp
open scoped BigOperators ENNReal NNReal Topology

namespace TauCeti

/-! ### 1. Dyadic Good-$\lambda$ Estimate and Weighted Fefferman–Stein on `Fin d → ℝ` -/

section WeightedFeffermanSteinPi

private def czUnionPi {d : ℕ} (g : (Fin d → ℝ) → ℝ) (t : ℝ≥0∞) : Set (Fin d → ℝ) :=
  ⋃ q ∈ calderonZygmundCubes (fun x ↦ ‖g x‖ₑ) t, dyadicCube q.1 q.2

private lemma measurableSet_czUnionPi {d : ℕ} (g : (Fin d → ℝ) → ℝ) (t : ℝ≥0∞) :
    MeasurableSet (czUnionPi g t) :=
  measurableSet_biUnion_calderonZygmundCubes (fun x ↦ ‖g x‖ₑ) t

variable {d : ℕ} [NeZero d]

private lemma exists_sibling_dyadicCube {k : ℤ} {m : Fin d → ℤ} {x : Fin d → ℝ}
    (hx : x ∈ dyadicCube k m) :
    ∃ m' : Fin d → ℤ, dyadicCube k m' ⊆ dyadicCube (k + 1) (dyadicIndex (k + 1) x) ∧
      Disjoint (dyadicCube k m') (dyadicCube k m) := by
  classical
  let i₀ : Fin d := ⟨0, NeZero.pos d⟩
  let b : ℤ := if m i₀ % 2 = 0 then m i₀ + 1 else m i₀ - 1
  have hb_div : b / 2 = m i₀ / 2 := by dsimp [b]; split_ifs <;> omega
  have hb_ne : b ≠ m i₀ := by dsimp [b]; split_ifs <;> omega
  let m' : Fin d → ℤ := Function.update m i₀ b
  obtain ⟨y, hy⟩ := dyadicCube_nonempty k m'
  refine ⟨m', ?_, disjoint_dyadicCube.mpr fun heq ↦ hb_ne (by simpa [m'] using congrFun heq i₀)⟩
  have hp : dyadicIndex (k + 1) y = dyadicIndex (k + 1) x := by
    rw [dyadicIndex_add_one, dyadicIndex_add_one, mem_dyadicCube.mp hy, mem_dyadicCube.mp hx]
    ext i; by_cases hi : i = i₀; · subst hi; simp [m', hb_div]
    · simp [m', hi]
  exact hp ▸ dyadicCube_subset_dyadicCube (lt_add_one k).le hy

private lemma exists_dyadic_parent_contraction {w : (Fin d → ℝ) → ℝ≥0∞}
    (hw : IsMuckenhouptInfty (volume : Measure (Fin d → ℝ)) w) :
    ∃ θ : ℝ, 0 ≤ θ ∧ θ < 1 ∧ ∀ (k : ℤ) (m : Fin d → ℤ) (x : Fin d → ℝ), x ∈ dyadicCube k m →
      (volume.withDensity w) (dyadicCube k m) ≤
        ENNReal.ofReal θ * (volume.withDensity w) (dyadicCube (k + 1) (dyadicIndex (k + 1) x)) := by
  obtain ⟨p, hp, hAp⟩ := isMuckenhouptInfty_iff.mp hw
  have hp_pos : 0 < p := zero_lt_one.trans hp
  have hB0_pos : 0 < (volume : Measure (Fin d → ℝ)) (ball (0 : Fin d → ℝ) 1) := by
    rw [Real.volume_pi_ball _ one_pos]; positivity
  have hB0_lt : (volume : Measure (Fin d → ℝ)) (ball (0 : Fin d → ℝ) 1) < ∞ := by
    rw [Real.volume_pi_ball _ one_pos]; exact ENNReal.ofReal_lt_top
  have hK_pos : 0 < muckenhouptConst volume p w :=
    zero_lt_one.trans_le (one_le_muckenhouptConst hp hAp.1 one_pos hB0_pos hB0_lt
      (ae_restrict_of_ae hAp.2.1))
  set κ : ℝ := (muckenhouptConst volume p w).toReal + 1
  have hκ_pos : 0 < κ := by positivity
  let c : ℝ := ((8 : ℝ) ^ d) ^ (-p) / κ
  have hc_pos : 0 < c := by positivity
  have hc_lt_one : c < 1 := (div_lt_one hκ_pos).mpr <| by
    have hK_real_pos : 0 < (muckenhouptConst volume p w).toReal :=
      ENNReal.toReal_pos hK_pos.ne' hAp.2.2.ne
    have h1 : (1 : ℝ) ≤ (8 : ℝ) ^ d := one_le_pow₀ (by norm_num)
    have h2 : ((8 : ℝ) ^ d) ^ (-p) ≤ 1 := by
      rw [Real.rpow_neg (by positivity)]
      exact inv_le_one_of_one_le₀ (Real.one_le_rpow h1 hp_pos.le)
    dsimp [κ]; linarith
  refine ⟨1 - c, by linarith, by linarith, fun k m x hx ↦ ?_⟩
  let Q := dyadicCube k m
  let P := dyadicCube (k + 1) (dyadicIndex (k + 1) x)
  have hQP : Q ⊆ P := dyadicCube_subset_dyadicCube (lt_add_one k).le hx
  obtain ⟨m', hm'P, hdisj⟩ := exists_sibling_dyadicCube hx
  let y' : Fin d → ℝ := fun i ↦ ((m' i : ℝ) + 2⁻¹) * 2 ^ k
  have hk_pos : (0 : ℝ) < 2 ^ k := zpow_pos two_pos k
  let r₁ : ℝ := 2 ^ k / 2; let r₂ : ℝ := 4 * 2 ^ k
  have hr₁ : 0 < r₁ := by positivity
  have hr₂ : 0 < r₂ := by positivity
  have hP_sub : P ⊆ ball y' r₂ := fun z hz ↦ by
    have hd := dist_lt_of_mem_dyadicCube hz (hm'P (centre_mem_dyadicCube k m'))
    rw [zpow_add_one₀ two_ne_zero] at hd; exact mem_ball.mpr (hd.trans (by dsimp [r₂]; linarith))
  have hB2_pos : 0 < volume (ball y' r₂) := by rw [Real.volume_pi_ball _ hr₂]; positivity
  have hB2_top : volume (ball y' r₂) ≠ ∞ := by
    rw [Real.volume_pi_ball _ hr₂]; exact ENNReal.ofReal_ne_top
  have hconc := hAp.rpow_div_measure_mul_withDensity_ball_le hp hr₂ hB2_pos hB2_top
    measurableSet_ball (ball_subset_ball (show r₁ ≤ r₂ by dsimp [r₁, r₂]; linarith))
  have hvol_rat : volume (ball y' r₁) / volume (ball y' r₂) = ENNReal.ofReal ((8 : ℝ)⁻¹ ^ d) := by
    rw [Real.volume_pi_ball _ hr₁, Real.volume_pi_ball _ hr₂, Fintype.card_fin,
      show 2 * r₁ = 2 ^ k by dsimp [r₁]; ring, show 2 * r₂ = 8 * 2 ^ k by dsimp [r₂]; ring,
      mul_pow, ENNReal.ofReal_mul (by positivity), ENNReal.div_eq_inv_mul,
      ENNReal.mul_inv (.inl (ENNReal.ofReal_pos.mpr (by positivity)).ne')
        (.inl ENNReal.ofReal_ne_top),
      mul_assoc, ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr (pow_pos hk_pos d)).ne'
        ENNReal.ofReal_ne_top,
      mul_one, ← ENNReal.ofReal_inv_of_pos (by positivity), inv_pow]
  have hc_le : ENNReal.ofReal c * (volume.withDensity w) P ≤
      (volume.withDensity w) (dyadicCube k m') := by
    have hK_le : muckenhouptConst volume p w ≤ ENNReal.ofReal κ := by
      dsimp [κ]; rw [ENNReal.ofReal_add ENNReal.toReal_nonneg zero_le_one,
        ENNReal.ofReal_toReal hAp.2.2.ne]; exact le_self_add
    have hcrpow : ENNReal.ofReal c * ENNReal.ofReal κ = (ENNReal.ofReal ((8 : ℝ)⁻¹ ^ d)) ^ p := by
      rw [← ENNReal.ofReal_mul hc_pos.le, div_mul_cancel₀ _ hκ_pos.ne',
        Real.rpow_neg (by positivity), ← Real.inv_rpow (by positivity), inv_pow,
        ENNReal.ofReal_rpow_of_nonneg (by positivity) hp_pos.le]
    refine (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.mpr hκ_pos).ne'
      ENNReal.ofReal_ne_top).mp ?_
    calc ENNReal.ofReal κ * (ENNReal.ofReal c * (volume.withDensity w) P)
      _ = (ENNReal.ofReal c * ENNReal.ofReal κ) * (volume.withDensity w) P := by ring
      _ = (volume (ball y' r₁) / volume (ball y' r₂)) ^ p * (volume.withDensity w) P := by
          rw [hcrpow, ← hvol_rat]
      _ ≤ muckenhouptConst volume p w * (volume.withDensity w) (ball y' r₁) :=
          (mul_le_mul_right (measure_mono hP_sub) _).trans hconc
      _ ≤ ENNReal.ofReal κ * (volume.withDensity w) (dyadicCube k m') :=
          mul_le_mul hK_le (measure_mono (ball_subset_dyadicCube k m')) zero_le zero_le
  have hP_fin : (volume.withDensity w) P < ∞ :=
    (measure_mono hP_sub).trans_lt
      (hAp.withDensity_ball_lt_top hp hr₂ (lt_top_iff_ne_top.mpr hB2_top))
  refine ENNReal.le_of_add_le_add_right (a := ENNReal.ofReal c * (volume.withDensity w) P)
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hP_fin.ne) ?_
  calc (volume.withDensity w) Q + ENNReal.ofReal c * (volume.withDensity w) P
    _ ≤ (volume.withDensity w) Q + (volume.withDensity w) (dyadicCube k m') :=
        add_le_add_right hc_le _
    _ ≤ (volume.withDensity w) P := by
        rw [← measure_union hdisj.symm (measurableSet_dyadicCube k m')]
        exact measure_mono (union_subset hQP hm'P)
    _ = ENNReal.ofReal (1 - c) * (volume.withDensity w) P +
          ENNReal.ofReal c * (volume.withDensity w) P := by
        rw [← add_mul, ← ENNReal.ofReal_add (by linarith) hc_pos.le, sub_add_cancel,
          ENNReal.ofReal_one, one_mul]

private lemma tendsto_setAverage_ancestor_zero {q : ℝ} (hq : 1 < q) {g : (Fin d → ℝ) → ℝ}
    (hg_lp : MemLp g (ENNReal.ofReal q) volume) (k₀ : ℤ) (x₀ : Fin d → ℝ) :
    Tendsto (fun j : ℕ ↦ ⨍ x in dyadicCube (k₀ + j) (dyadicIndex (k₀ + j) x₀), g x ∂volume)
      atTop (𝓝 0) := by
  have : Nonempty (Fin d) := ⟨⟨0, NeZero.pos d⟩⟩
  have hq_pos : 0 < q := zero_lt_one.trans hq
  let P : ℕ → Set (Fin d → ℝ) := fun j ↦ dyadicCube (k₀ + j) (dyadicIndex (k₀ + j) x₀)
  have hIg_fin : ∫⁻ y, ‖g y‖ₑ ^ q ∂volume ≠ ∞ := fun htop ↦ hg_lp.ne <| by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hq_pos).ne'
      ENNReal.ofReal_ne_top hg_lp.aestronglyMeasurable, ENNReal.toReal_ofReal hq_pos.le, htop,
      ENNReal.top_rpow_of_pos (by positivity)]
  let Ig : ℝ≥0∞ := ∫⁻ y, ‖g y‖ₑ ^ q ∂volume
  have hvol_inf : Tendsto (fun j : ℕ ↦ volume (P j)) atTop (𝓝 ∞) :=
    (tendsto_volume_dyadicCube_atTop fun k : ℤ ↦ dyadicIndex k x₀).comp
      (tendsto_atTop_add_const_left _ k₀ tendsto_natCast_atTop_atTop)
  have hinv_zero : Tendsto (fun j : ℕ ↦ ((volume (P j)) ^ (-q⁻¹)).toReal) atTop (𝓝 0) := by
    have ht := (ENNReal.continuous_rpow_const (y := -q⁻¹)).tendsto ∞
    rw [ENNReal.top_rpow_of_neg (neg_lt_zero.mpr (inv_pos.mpr hq_pos))] at ht
    simpa only [Function.comp_def, ENNReal.toReal_zero] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (ht.comp hvol_inf)
  refine squeeze_zero_norm' (Eventually.of_forall fun j ↦ ?_)
    (by simpa using hinv_zero.const_mul (Ig ^ q⁻¹).toReal)
  rw [Real.norm_eq_abs]
  have h1 : ‖⨍ x in P j, g x ∂volume‖ₑ ^ q ≤ (volume (P j))⁻¹ * Ig :=
    (enorm_setAverage_rpow_le (mu := volume) (s := P j) (f := g) hq.le).trans
      (mul_le_mul_right (setLIntegral_le_lintegral _ _) _)
  have h2 := ENNReal.rpow_le_rpow h1 (inv_nonneg.mpr hq_pos.le)
  rw [← ENNReal.rpow_mul, mul_inv_cancel₀ hq_pos.ne', ENNReal.rpow_one,
    ENNReal.mul_rpow_of_nonneg _ _ (inv_nonneg.mpr hq_pos.le), ENNReal.inv_rpow,
    ← ENNReal.rpow_neg, mul_comm] at h2
  have hrhs_fin : Ig ^ q⁻¹ * volume (P j) ^ (-q⁻¹) ≠ ∞ :=
    ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (inv_nonneg.mpr hq_pos.le) hIg_fin)
      (ENNReal.rpow_ne_top_of_nonneg' (volume_dyadicCube_pos _ _) (volume_dyadicCube_ne_top _ _))
  have h3 := (ENNReal.toReal_le_toReal eNorm_ne_top hrhs_fin).mpr h2
  rwa [Real.eNorm_eq_ofReal_abs, ENNReal.toReal_ofReal (abs_nonneg _), ENNReal.toReal_mul] at h3

private lemma mul_rpow_setLAverage_dyadicCube_le_lintegral_sharp {q q₁ : ℝ} (hq : 1 < q)
    (hq₁ : 1 < q₁)
    {w : (Fin d → ℝ) → ℝ≥0∞} (hw : IsMuckenhouptInfty (volume : Measure (Fin d → ℝ)) w) :
    ∃ C₁ : ℝ≥0∞, C₁ < ∞ ∧ ∀ {g : (Fin d → ℝ) → ℝ}, (∀ x, 0 ≤ g x) →
      MemLp g (ENNReal.ofReal q₁) volume → ∀ (k₀ : ℤ) (m₀ : Fin d → ℤ),
        (volume.withDensity w) (dyadicCube k₀ m₀) *
          (⨍⁻ x in dyadicCube k₀ m₀, ‖g x‖ₑ ∂volume) ^ q ≤
            C₁ * ∫⁻ x, sharpMaximalFunction volume g x ^ q ∂(volume.withDensity w) := by
  have : Nonempty (Fin d) := ⟨⟨0, NeZero.pos d⟩⟩
  have hq_pos : 0 < q := zero_lt_one.trans hq
  obtain ⟨θ, hθ0, hθ1, hθ_step⟩ := exists_dyadic_parent_contraction (d := d) hw
  let ρ : ℝ := θ ^ (1 / q)
  have hρ0 : 0 ≤ ρ := Real.rpow_nonneg hθ0 _
  have hρ1 : ρ < 1 := Real.rpow_lt_one hθ0 hθ1 (by positivity)
  let S_geom : ℝ := (1 - ρ)⁻¹; let K_osc : ℝ := (2 : ℝ) ^ (2 * d + 1)
  have hS_pos : 0 < S_geom := inv_pos.mpr (by linarith)
  have hK_pos : 0 < K_osc := by positivity
  let C₁ : ℝ≥0∞ := ENNReal.ofReal ((K_osc * S_geom) ^ q)
  refine ⟨C₁, ENNReal.ofReal_lt_top, fun {g} hg_nn hg_lp k₀ m₀ ↦ ?_⟩
  let ν := (volume : Measure (Fin d → ℝ)).withDensity w
  set J : ℝ≥0∞ := ∫⁻ x, sharpMaximalFunction volume g x ^ q ∂ν
  rcases eq_or_ne J ∞ with hJ_top | hJ_fin
  · rw [hJ_top, ENNReal.mul_top (ENNReal.ofReal_pos.mpr (by positivity)).ne']; exact le_top
  obtain ⟨x₀, hx₀⟩ := dyadicCube_nonempty k₀ m₀
  let P : ℕ → Set (Fin d → ℝ) := fun j ↦ dyadicCube (k₀ + j) (dyadicIndex (k₀ + j) x₀)
  have hP0 : P 0 = dyadicCube k₀ m₀ := by dsimp [P]; rw [Int.add_zero, mem_dyadicCube.mp hx₀]
  obtain ⟨p_w, hp_w, hAp⟩ := isMuckenhouptInfty_iff.mp hw
  have hνP_pos : ∀ j : ℕ, 0 < ν (P j) := fun j ↦
    (hAp.withDensity_ball_pos (by rw [Real.volume_pi_ball _ (by positivity)]; positivity)).trans_le
      (measure_mono (ball_subset_dyadicCube (k₀ + j) _))
  have hνP_fin : ∀ j : ℕ, ν (P j) < ∞ := fun j ↦ by
    have hrj : (0 : ℝ) < 2 ^ (k₀ + j) := zpow_pos two_pos _
    exact (measure_mono ((dyadicCube_subset_closedBall _ _).trans
      (closedBall_subset_ball (half_lt_self hrj)))).trans_lt (hAp.withDensity_ball_lt_top hp_w hrj
      (by rw [Real.volume_pi_ball _ hrj]; exact ENNReal.ofReal_lt_top))
  have hν_decay : ∀ j : ℕ, ν (P 0) ≤ ENNReal.ofReal (θ ^ j) * ν (P j) := fun j ↦ by
    induction j with
    | zero => simp
    | succ j ih =>
        have hstep :=
          hθ_step (k₀ + j) (dyadicIndex (k₀ + j) x₀) x₀ (mem_dyadicCube_dyadicIndex _ x₀)
        rw [← show P (j + 1) = dyadicCube (k₀ + j + 1) (dyadicIndex (k₀ + j + 1) x₀) by
          dsimp [P]; ring_nf] at hstep
        exact (ih.trans (mul_le_mul_right hstep _)).trans_eq <| by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (pow_nonneg hθ0 j), pow_succ]
  have hg_loc : LocallyIntegrable g volume :=
    hg_lp.locallyIntegrable (by rw [ENNReal.one_le_ofReal]; exact hq₁.le)
  let A : ℕ → ℝ := fun j ↦ ⨍ x in P j, g x ∂volume
  let B₀ : ℝ := (J ^ (1 / q) * (ν (P 0)) ^ (-(1 / q))).toReal
  have hterm_geom : ∀ j : ℕ, |A j - A (j + 1)| ≤ K_osc * B₀ * ρ ^ j := fun j ↦ by
    have hsubP : P j ⊆ P (j + 1) := by
      simpa only [P, Nat.cast_add, Nat.cast_one, add_assoc] using
        dyadicCube_subset_dyadicCube (j := k₀ + j) (k := k₀ + j + 1) (lt_add_one _).le
          (mem_dyadicCube_dyadicIndex (k₀ + j) x₀)
    have hPj_pos : volume (P j) ≠ 0 := (volume_dyadicCube_pos _ _).ne'
    have hPj_top : volume (P j) ≠ ∞ := volume_dyadicCube_ne_top _ _
    have hvol_P1 : volume (P (j + 1)) / volume (P j) = (2 : ℝ≥0∞) ^ d := by
      have hk_eq : k₀ + ((j + 1 : ℕ) : ℤ) = (k₀ + (j : ℤ)) + 1 := by push_cast; ring
      have hv : volume (P (j + 1)) = 2 ^ Fintype.card (Fin d) * volume (P j) := by
        dsimp only [P]; rw [hk_eq, volume_dyadicCube_add_one]
      rw [hv, Fintype.card_fin, ENNReal.mul_div_cancel_right hPj_pos hPj_top]
    have hosc_pt : ∀ x ∈ P j, ENNReal.ofReal |A j - A (j + 1)| ≤
        ENNReal.ofReal K_osc * sharpMaximalFunction volume g x := fun x hx ↦ by
      have hd1 : ENNReal.ofReal |A j - A (j + 1)| ≤
          (2 : ℝ≥0∞) ^ d * ⨍⁻ y in P (j + 1), ‖g y - A (j + 1)‖ₑ ∂volume := by
        rw [← Real.eNorm_eq_ofReal_abs]
        exact (enorm_setAverage_sub_le_setLAverage hg_lp.aestronglyMeasurable.restrict
          hPj_pos hPj_top (A (j + 1))).trans ((setLAverage_le_div_mul_setLAverage_of_subset hsubP
            (volume_dyadicCube_ne_top _ _)).trans_eq (by rw [hvol_P1]))
      refine (hd1.trans (mul_le_mul_right
        (setLAverage_enorm_sub_setAverage_dyadicCube_le hg_loc (hsubP hx)) _)).trans_eq ?_
      rw [← mul_assoc, Fintype.card_fin, ← pow_add, show d + (d + 1) = 2 * d + 1 by omega,
        ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat]
    have hint_q :
        ENNReal.ofReal |A j - A (j + 1)| ^ q * ν (P j) ≤ ENNReal.ofReal (K_osc ^ q) * J := by
      rw [← setLIntegral_const (P j) (ENNReal.ofReal |A j - A (j + 1)| ^ q)]
      refine (setLIntegral_mono
        (((measurable_sharpMaximalFunction volume g).pow_const q).const_mul _)
        fun x hx ↦ (ENNReal.rpow_le_rpow (hosc_pt x hx) hq_pos.le).trans_eq (by
          rw [ENNReal.mul_rpow_of_nonneg _ _ hq_pos.le,
            ENNReal.ofReal_rpow_of_pos hK_pos])).trans ?_
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      exact mul_le_mul_right (setLIntegral_le_lintegral _ _) _
    have hdiv_q : ENNReal.ofReal |A j - A (j + 1)| ≤
        ENNReal.ofReal K_osc * (J ^ (1 / q) * (ν (P j)) ^ (-(1 / q))) := by
      have hmul : ENNReal.ofReal |A j - A (j + 1)| ^ q ≤
          ENNReal.ofReal (K_osc ^ q) * J * (ν (P j))⁻¹ := by
        rw [← mul_one (ENNReal.ofReal |A j - A (j + 1)| ^ q),
          ← ENNReal.mul_inv_cancel (hνP_pos j).ne' (hνP_fin j).ne, ← mul_assoc]
        exact mul_le_mul_left hint_q _
      have hrpow := ENNReal.rpow_le_rpow hmul (by positivity : (0 : ℝ) ≤ 1 / q)
      rwa [← ENNReal.rpow_mul, mul_one_div_cancel hq_pos.ne', ENNReal.rpow_one,
        ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
        ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.ofReal_rpow_of_pos hK_pos,
        ← ENNReal.rpow_mul, mul_one_div_cancel hq_pos.ne', ENNReal.rpow_one,
        ENNReal.inv_rpow, ← ENNReal.rpow_neg, mul_assoc] at hrpow
    have hdec_pow : (ν (P j)) ^ (-(1 / q)) ≤ ENNReal.ofReal (ρ ^ j) * (ν (P 0)) ^ (-(1 / q)) := by
      rcases eq_or_lt_of_le hθ0 with rfl | hθ_pos
      · rcases j with _ | j; · simp
        · have h0 := hν_decay (j + 1)
          rw [zero_pow (Nat.succ_ne_zero j), ENNReal.ofReal_zero, zero_mul, nonpos_iff_eq_zero]
            at h0
          exact absurd h0 (hνP_pos 0).ne'
      · have hθj_pos : 0 < θ ^ j := pow_pos hθ_pos j
        have h1 : ENNReal.ofReal ((θ ^ j)⁻¹) * ν (P 0) ≤ ν (P j) :=
          (mul_le_mul_right (hν_decay j) _).trans_eq <| by
            rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), inv_mul_cancel₀ hθj_pos.ne',
              ENNReal.ofReal_one, one_mul]
        have h2 := ENNReal.rpow_le_rpow h1 (by positivity : (0 : ℝ) ≤ 1 / q)
        have hθ_rp : ENNReal.ofReal ((θ ^ j)⁻¹) ^ (1 / q) = ENNReal.ofReal ((ρ ^ j)⁻¹) := by
          rw [ENNReal.ofReal_rpow_of_pos (inv_pos.mpr hθj_pos)]; congr 1; dsimp [ρ]
          rw [Real.inv_rpow hθj_pos.le, ← Real.rpow_natCast θ j, ← Real.rpow_mul hθ0,
            mul_comm (j : ℝ) (1 / q), Real.rpow_mul hθ0, Real.rpow_natCast]
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), hθ_rp] at h2
        have hρ_pos : 0 < ρ ^ j := pow_pos (Real.rpow_pos_of_pos hθ_pos _) j
        rw [ENNReal.rpow_neg, ENNReal.rpow_neg]
        have hν0_ne : (ν (P 0)) ^ (1 / q) ≠ 0 :=
          (ENNReal.rpow_pos (hνP_pos 0) (hνP_fin 0).ne).ne'
        have hν0_top : (ν (P 0)) ^ (1 / q) ≠ ∞ :=
          ENNReal.rpow_ne_top_of_nonneg (by positivity) (hνP_fin 0).ne
        calc ((ν (P j)) ^ (1 / q))⁻¹
          _ = ENNReal.ofReal (ρ ^ j) * ((ν (P 0)) ^ (1 / q))⁻¹ *
                (((ν (P j)) ^ (1 / q))⁻¹ * (ENNReal.ofReal ((ρ ^ j)⁻¹) * (ν (P 0)) ^ (1 / q))) := by
              rw [show ENNReal.ofReal (ρ ^ j) * ((ν (P 0)) ^ (1 / q))⁻¹ *
                (((ν (P j)) ^ (1 / q))⁻¹ * (ENNReal.ofReal ((ρ ^ j)⁻¹) * (ν (P 0)) ^ (1 / q))) =
                ((ν (P j)) ^ (1 / q))⁻¹ * (ENNReal.ofReal (ρ ^ j) * ENNReal.ofReal ((ρ ^ j)⁻¹) *
                ((ν (P 0)) ^ (1 / q) * ((ν (P 0)) ^ (1 / q))⁻¹)) by ring,
                ← ENNReal.ofReal_mul hρ_pos.le, mul_inv_cancel₀ hρ_pos.ne', ENNReal.ofReal_one,
                ENNReal.mul_inv_cancel hν0_ne hν0_top, one_mul, mul_one]
          _ ≤ ENNReal.ofReal (ρ ^ j) * ((ν (P 0)) ^ (1 / q))⁻¹ *
                (((ν (P j)) ^ (1 / q))⁻¹ * (ν (P j)) ^ (1 / q)) :=
              mul_le_mul_right (mul_le_mul_right h2 _) _
          _ = ENNReal.ofReal (ρ ^ j) * ((ν (P 0)) ^ (1 / q))⁻¹ := by
              rw [ENNReal.inv_mul_cancel (ENNReal.rpow_pos (hνP_pos j) (hνP_fin j).ne).ne'
                (ENNReal.rpow_ne_top_of_nonneg (by positivity) (hνP_fin j).ne), mul_one]
    have hrhs_fin : ENNReal.ofReal K_osc *
        (ENNReal.ofReal (ρ ^ j) * (J ^ (1 / q) * (ν (P 0)) ^ (-(1 / q)))) ≠ ∞ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top <| ENNReal.mul_ne_top ENNReal.ofReal_ne_top <|
        ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by positivity) hJ_fin)
          (ENNReal.rpow_ne_top_of_nonneg' (hνP_pos 0) (hνP_fin 0).ne)
    have hto := (ENNReal.toReal_le_toReal ENNReal.ofReal_ne_top hrhs_fin).mpr
      (hdiv_q.trans (mul_le_mul_right ((mul_le_mul_right hdec_pow _).trans_eq (by ring)) _))
    rw [ENNReal.toReal_ofReal (abs_nonneg _), ENNReal.toReal_mul, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal hK_pos.le, ENNReal.toReal_ofReal (pow_nonneg hρ0 j)] at hto
    exact hto.trans_eq (by dsimp [B₀]; ring)
  have hA0_le : A 0 ≤ K_osc * S_geom * B₀ := by
    have htel : ∀ N : ℕ, A 0 - A N ≤ K_osc * S_geom * B₀ := fun N ↦ by
      have h1 : A 0 - A N ≤ ∑ j ∈ Finset.range N, |A j - A (j + 1)| := by
        induction N with
        | zero => simp
        | succ N ih => rw [Finset.sum_range_succ]; linarith [le_abs_self (A N - A (N + 1))]
      have hsum_geom : ∑ j ∈ Finset.range N, ρ ^ j ≤ S_geom :=
        ((le_div_iff₀ (by linarith : 0 < 1 - ρ)).mpr
          (by linarith [geom_sum_mul ρ N, pow_nonneg hρ0 N])).trans_eq (one_div _)
      exact (h1.trans (Finset.sum_le_sum fun j _ ↦ hterm_geom j)).trans <|
        (Finset.mul_sum _ _ _).symm.trans_le <| (mul_le_mul_of_nonneg_left hsum_geom
          (mul_nonneg hK_pos.le ENNReal.toReal_nonneg)).trans_eq (by ring)
    have htend := (tendsto_const_nhds (x := A 0)).sub
      (tendsto_setAverage_ancestor_zero hq₁ hg_lp k₀ x₀)
    rw [sub_zero] at htend; exact le_of_tendsto htend (Eventually.of_forall htel)
  have hA0_enorm : ENNReal.ofReal (A 0) = ⨍⁻ x in P 0, ‖g x‖ₑ ∂volume := by
    have hint_P0 : IntegrableOn g (P 0) volume :=
      (hg_loc.integrableOn_isCompact (isCompact_closedBall _ _)).mono_set
        (dyadicCube_subset_closedBall _ _)
    have hset : MeasurableSet (P 0) := by dsimp [P]; exact measurableSet_dyadicCube _ _
    have hnorm : A 0 = ⨍ x in P 0, ‖g x‖ ∂volume :=
      setAverage_congr_fun hset (.of_forall fun x _ ↦ (Real.norm_of_nonneg (hg_nn x)).symm)
    rw [hnorm, ← setLAverage_enorm_eq_ofReal_setAverage_norm hint_P0]
  have hA0_ofReal : ⨍⁻ x in P 0, ‖g x‖ₑ ∂volume ≤
      ENNReal.ofReal (K_osc * S_geom) * (J ^ (1 / q) * (ν (P 0)) ^ (-(1 / q))) := by
    rw [← hA0_enorm]; refine (ENNReal.ofReal_le_ofReal hA0_le).trans_eq ?_
    rw [ENNReal.ofReal_mul (mul_nonneg hK_pos.le hS_pos.le)]; congr 1
    exact ENNReal.ofReal_toReal <| ENNReal.mul_ne_top
      (ENNReal.rpow_ne_top_of_nonneg (by positivity) hJ_fin)
      (ENNReal.rpow_ne_top_of_nonneg' (hνP_pos 0) (hνP_fin 0).ne)
  rw [← hP0]
  refine (mul_le_mul_right (ENNReal.rpow_le_rpow hA0_ofReal hq_pos.le) _).trans_eq ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ hq_pos.le, ENNReal.mul_rpow_of_nonneg _ _ hq_pos.le,
    ENNReal.ofReal_rpow_of_pos (mul_pos hK_pos hS_pos), ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
    one_div_mul_cancel hq_pos.ne', ENNReal.rpow_one,
    show -(1 / q) * q = -1 by field_simp [hq_pos.ne'], ENNReal.rpow_neg_one,
    show ν (P 0) * (C₁ * (J * (ν (P 0))⁻¹)) = C₁ * J * (ν (P 0) * (ν (P 0))⁻¹) by ring,
    ENNReal.mul_inv_cancel (hνP_pos 0).ne' (hνP_fin 0).ne, mul_one]

private lemma withDensity_czUnionPi_indicator_two_mul_le
    {w : (Fin d → ℝ) → ℝ≥0∞} (hw : IsMuckenhouptInfty (volume : Measure (Fin d → ℝ)) w)
    {Cw : ℝ≥0} {δ : ℝ} (hδ : 0 < δ)
    (hsub_bd : ∀ (x : Fin d → ℝ) {r : ℝ}, 0 < r → ∀ {S : Set (Fin d → ℝ)},
      MeasurableSet S → S ⊆ ball x r →
        (volume.withDensity w) S / (volume.withDensity w) (ball x r) ≤
          (Cw : ℝ≥0∞) * (volume S / volume (ball x r)) ^ δ)
    {D_w : ℝ≥0} (hD_w : IsDoublingMeasureWith D_w ((volume : Measure (Fin d → ℝ)).withDensity w))
    {g : (Fin d → ℝ) → ℝ} (hg_loc : LocallyIntegrable g volume)
    (k₀ : ℤ) (m₀ : Fin d → ℤ) (hQ₀_int : IntegrableOn g (dyadicCube k₀ m₀) volume)
    {t : ℝ≥0∞} (ht_gt : ⨍⁻ x in dyadicCube k₀ m₀, ‖g x‖ₑ ∂volume < t) (ht_top : t ≠ ∞)
    {γ : ℝ} (hγ : 0 < γ) :
    (volume.withDensity w) (czUnionPi ((dyadicCube k₀ m₀).indicator g) (2 * t)) ≤
      (Cw : ℝ≥0∞) * (D_w : ℝ≥0∞) ^ 2 * ENNReal.ofReal (((2 : ℝ) ^ (d + 1) * γ) ^ δ) *
        (volume.withDensity w) (czUnionPi ((dyadicCube k₀ m₀).indicator g) t) +
      (volume.withDensity w) {x | ENNReal.ofReal γ * t < sharpMaximalFunction volume g x} := by
  have : Nonempty (Fin d) := ⟨⟨0, NeZero.pos d⟩⟩
  let Q₀ := dyadicCube k₀ m₀; let g₀ := Q₀.indicator g
  let ν := (volume : Measure (Fin d → ℝ)).withDensity w
  obtain ⟨p_w, hp_w, hAp⟩ := isMuckenhouptInfty_iff.mp hw
  have ht0 : t ≠ 0 := (zero_le.trans_lt ht_gt).ne'
  have hg₀_int : Integrable g₀ volume :=
    (integrable_indicator_iff (measurableSet_dyadicCube _ _)).mpr hQ₀_int
  set S_bad := {x : Fin d → ℝ | ENNReal.ofReal γ * t < sharpMaximalFunction volume g x}
  have hS_meas : MeasurableSet S_bad := measurableSet_lt measurable_const (by fun_prop)
  set K_good : ℝ≥0∞ :=
    (Cw : ℝ≥0∞) * (D_w : ℝ≥0∞) ^ 2 * ENNReal.ofReal (((2 : ℝ) ^ (d + 1) * γ) ^ δ)
  have hcube : ∀ q ∈ calderonZygmundCubes (fun x ↦ ‖g₀ x‖ₑ) t,
      ν (czUnionPi g₀ (2 * t) ∩ dyadicCube q.1 q.2) ≤
        K_good * ν (dyadicCube q.1 q.2) + ν (dyadicCube q.1 q.2 ∩ S_bad) := fun q hq ↦ by
    let Q := dyadicCube q.1 q.2
    have hQ_sub_Q₀ : Q ⊆ Q₀ := by
      have heq_ind : (fun x ↦ ‖g₀ x‖ₑ) = (dyadicCube (k₀, m₀).1 (k₀, m₀).2).indicator
          (fun y ↦ ‖g y‖ₑ) := by ext x; by_cases hx : x ∈ Q₀ <;> simp [g₀, Q₀, hx]
      exact dyadicCube_subset_of_mem_calderonZygmundCubes_indicator (q₀ := (k₀, m₀)) ht_gt.le
        (heq_ind ▸ hq)
    have hlevel_lt : q.1 < k₀ := by
      by_contra hge
      obtain ⟨x_q, hx_q⟩ := dyadicCube_nonempty q.1 q.2
      have hQ_eq : Q = Q₀ := Subset.antisymm hQ_sub_Q₀ <|
        (dyadicCube_subset_or_disjoint (not_lt.mp hge) m₀ q.2).resolve_right
          fun hdisj ↦ hdisj.le_bot ⟨hQ_sub_Q₀ hx_q, hx_q⟩
      have havg_eq : ⨍⁻ x in Q, ‖g₀ x‖ₑ ∂volume = ⨍⁻ x in Q₀, ‖g x‖ₑ ∂volume := by
        rw [hQ_eq]
        exact laverage_congr ((ae_restrict_mem (measurableSet_dyadicCube _ _)).mono fun x hx ↦ by
          dsimp [g₀]; rw [indicator_of_mem hx])
      exact (ht_gt.trans (havg_eq ▸ lt_setLAverage_of_mem_calderonZygmundCubes hq)).false
    by_cases hQS : Q ⊆ S_bad
    · rw [inter_eq_left.mpr hQS]; exact (measure_mono inter_subset_right).trans le_add_self
    · obtain ⟨x, hxQ, hxS⟩ := not_subset.mp hQS
      let Q' := dyadicCube (q.1 + 1) (dyadicIndex (q.1 + 1) x)
      have hQQ' : Q ⊆ Q' := dyadicCube_subset_dyadicCube (lt_add_one q.1).le hxQ
      have hQ'_sub_Q₀ : Q' ⊆ Q₀ :=
        (dyadicCube_subset_or_disjoint (Int.add_one_le_iff.mpr hlevel_lt)
          (dyadicIndex (q.1 + 1) x) m₀).resolve_right
          fun hdisj ↦ hdisj.le_bot ⟨hQQ' hxQ, hQ_sub_Q₀ hxQ⟩
      let a : ℝ := ⨍ z in Q', g₀ z ∂volume
      have ha_eq : a = ⨍ z in Q', g z ∂volume :=
        setAverage_congr_fun (measurableSet_dyadicCube _ _)
          (.of_forall fun z hz ↦ indicator_of_mem (hQ'_sub_Q₀ hz) g)
      have ha_le : ‖a‖ₑ ≤ t := (enorm_setAverage_le_setLAverage _ _ _).trans
        ((mem_calderonZygmundCubes.mp hq).2 _ _ (lt_add_one q.1) hQQ')
      have hkey : ∀ p ∈ calderonZygmundCubes (fun y ↦ ‖g₀ y‖ₑ) (2 * t),
          t * volume (dyadicCube p.1 p.2 ∩ Q) ≤
            ∫⁻ y in dyadicCube p.1 p.2 ∩ Q, ‖g₀ y - a‖ₑ ∂volume := fun p hp ↦ by
        rcases (dyadicCube p.1 p.2 ∩ Q).eq_empty_or_nonempty with hpQ | hpQ; · simp [hpQ]
        · rw [inter_eq_left.mpr (dyadicCube_subset_of_mem_calderonZygmundCubes_of_le
            (two_mul t ▸ le_self_add) hp hq hpQ)]
          let P_sub := dyadicCube p.1 p.2
          refine ENNReal.le_of_add_le_add_right (a := t * volume P_sub)
            (ENNReal.mul_ne_top ht_top (volume_dyadicCube_ne_top p.1 p.2)) ?_
          calc t * volume P_sub + t * volume P_sub = 2 * t * volume P_sub := by ring
            _ ≤ ∫⁻ y in P_sub, ‖g₀ y‖ₑ ∂volume :=
                (mul_volume_lt_setLIntegral_of_mem_calderonZygmundCubes hp).le
            _ ≤ ∫⁻ y in P_sub, (‖g₀ y - a‖ₑ + ‖a‖ₑ) ∂volume :=
                lintegral_mono fun y ↦ by simpa using eNorm_add_le (g₀ y - a) a
            _ = (∫⁻ y in P_sub, ‖g₀ y - a‖ₑ ∂volume) + ‖a‖ₑ * volume P_sub := by
                rw [lintegral_add_right _ measurable_const, setLIntegral_const]
            _ ≤ (∫⁻ y in P_sub, ‖g₀ y - a‖ₑ ∂volume) + t * volume P_sub :=
                add_le_add_right (mul_le_mul_left ha_le _) _
      have hdisj_p : Pairwise (Function.onFun Disjoint fun p :
          calderonZygmundCubes (fun y ↦ ‖g₀ y‖ₑ) (2 * t) ↦ dyadicCube p.1.1 p.1.2 ∩ Q) :=
        fun p p' hne ↦ (pairwiseDisjoint_calderonZygmundCubes p.2 p'.2
          (Subtype.coe_ne_coe.mpr hne)).mono inter_subset_left inter_subset_left
      have hmeas_p : ∀ p : calderonZygmundCubes (fun y ↦ ‖g₀ y‖ₑ) (2 * t),
          MeasurableSet (dyadicCube p.1.1 p.1.2 ∩ Q) :=
        fun _ ↦ (measurableSet_dyadicCube _ _).inter (measurableSet_dyadicCube _ _)
      have hvol_div : volume (czUnionPi g₀ (2 * t) ∩ Q) ≤
          ENNReal.ofReal ((2 : ℝ) ^ (2 * d + 1) * γ) * volume Q := by
        refine (ENNReal.mul_le_mul_iff_right ht0 ht_top).mp ?_
        calc t * volume (czUnionPi g₀ (2 * t) ∩ Q)
          _ = ∑' p : calderonZygmundCubes (fun y ↦ ‖g₀ y‖ₑ) (2 * t),
                t * volume (dyadicCube p.1.1 p.1.2 ∩ Q) := by
              rw [czUnionPi, biUnion_eq_iUnion, iUnion_inter, measure_iUnion hdisj_p hmeas_p,
                ENNReal.tsum_mul_left]
          _ ≤ ∫⁻ y in Q', ‖g₀ y - a‖ₑ ∂volume :=
              (tsum_le_tsum fun (p : calderonZygmundCubes (fun y ↦ ‖g₀ y‖ₑ) (2 * t)) ↦
                hkey p.1 p.2).trans <| by
              rw [← lintegral_iUnion hmeas_p hdisj_p]
              exact lintegral_mono_set (iUnion_subset fun _ ↦ inter_subset_right.trans hQQ')
          _ = volume Q' * ⨍⁻ y in Q', ‖g y - ⨍ z in Q', g z ∂volume‖ₑ ∂volume := by
              rw [← ha_eq, show ∫⁻ y in Q', ‖g₀ y - a‖ₑ ∂volume = ∫⁻ y in Q', ‖g y - a‖ₑ ∂volume
                  from setLIntegral_congr_fun (measurableSet_dyadicCube _ _) fun y hy ↦ by
                    simp only [g₀, indicator_of_mem (hQ'_sub_Q₀ hy)],
                measure_mul_setLAverage _ (volume_dyadicCube_ne_top (q.1 + 1) _)]
          _ ≤ volume Q' * (2 ^ (Fintype.card (Fin d) + 1) * (ENNReal.ofReal γ * t)) :=
              mul_le_mul_right ((setLAverage_enorm_sub_setAverage_dyadicCube_le hg_loc
                (hQQ' hxQ)).trans (mul_le_mul_right (not_lt.mp hxS) _)) _
          _ = t * (ENNReal.ofReal ((2 : ℝ) ^ (2 * d + 1) * γ) * volume Q) := by
              rw [volume_dyadicCube_add_one q.1 q.2, Fintype.card_fin,
                ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow zero_le_two,
                ENNReal.ofReal_ofNat]
              ring
      let y_q : Fin d → ℝ := fun i ↦ ((q.2 i : ℝ) + 2⁻¹) * 2 ^ q.1
      have hr_q : (0 : ℝ) < 2 ^ q.1 := zpow_pos two_pos q.1
      let B_q := ball y_q (2 ^ q.1)
      have hQ_sub_B : Q ⊆ B_q :=
        (dyadicCube_subset_closedBall q.1 q.2).trans (closedBall_subset_ball (half_lt_self hr_q))
      have hAinf := hsub_bd y_q hr_q
        ((measurableSet_czUnionPi g₀ (2 * t)).inter (measurableSet_dyadicCube _ _))
        (inter_subset_right.trans hQ_sub_B)
      have hν_Bq_pos : 0 < ν B_q :=
        hAp.withDensity_ball_pos (by rw [Real.volume_pi_ball _ hr_q]; positivity)
      have hν_Bq_fin : ν B_q < ∞ := hAp.withDensity_ball_lt_top hp_w hr_q
        (by rw [Real.volume_pi_ball _ hr_q]; exact ENNReal.ofReal_lt_top)
      have hν_Bq_le : ν B_q ≤ (D_w : ℝ≥0∞) ^ 2 * ν Q := by
        calc ν B_q ≤ ν (closedBall y_q (2 * (2 ^ q.1 / 2))) := by
              rw [mul_div_cancel₀ _ two_ne_zero]; exact measure_mono ball_subset_closedBall
          _ ≤ (D_w : ℝ≥0∞) * ((D_w : ℝ≥0∞) * ν (ball y_q (2 ^ q.1 / 2))) :=
              (hD_w y_q (by positivity)).trans
                (mul_le_mul_right (hD_w.measure_closedBall_le_mul_ball y_q (by positivity)) _)
          _ ≤ (D_w : ℝ≥0∞) ^ 2 * ν Q := by
              rw [← mul_assoc, ← sq]
              exact mul_le_mul_right (measure_mono (ball_subset_dyadicCube _ _)) _
      have hrat_vol : volume (czUnionPi g₀ (2 * t) ∩ Q) / volume B_q ≤
          ENNReal.ofReal ((2 : ℝ) ^ (d + 1) * γ) := by
        rw [show volume B_q = (2 : ℝ≥0∞) ^ d * volume Q by
          rw [Real.volume_pi_ball _ hr_q, volume_dyadicCube, Fintype.card_fin, mul_pow,
            ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow zero_le_two,
            ENNReal.ofReal_ofNat]]
        refine (ENNReal.div_le_div_right hvol_div _).trans_eq ?_
        rw [ENNReal.mul_div_mul_right _ _ (volume_dyadicCube_pos q.1 q.2).ne'
            (volume_dyadicCube_ne_top q.1 q.2),
          show (2 : ℝ≥0∞) ^ d = ENNReal.ofReal ((2 : ℝ) ^ d) by
            rw [ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat],
          ← ENNReal.ofReal_div_of_pos (by positivity)]
        congr 1; rw [show (2 : ℝ) ^ (2 * d + 1) = (2 : ℝ) ^ (d + 1) * (2 : ℝ) ^ d by
          rw [← pow_add]; congr 1; omega]
        field_simp [(by positivity : (2 : ℝ) ^ d ≠ 0)]
      refine le_add_right <| ((ENNReal.div_le_iff hν_Bq_pos.ne' hν_Bq_fin.ne).mp hAinf).trans <|
        (mul_le_mul (mul_le_mul_right (ENNReal.rpow_le_rpow hrat_vol hδ.le) _) hν_Bq_le
          zero_le zero_le).trans_eq <| by
            rw [ENNReal.ofReal_rpow_of_pos (by positivity)]; dsimp [K_good]; ring
  have hmeas_q : ∀ q : calderonZygmundCubes (fun x ↦ ‖g₀ x‖ₑ) t,
      MeasurableSet (dyadicCube q.1.1 q.1.2) := fun _ ↦ measurableSet_dyadicCube _ _
  have hU_eq : czUnionPi g₀ t = ⋃ q : calderonZygmundCubes (fun x ↦ ‖g₀ x‖ₑ) t,
      dyadicCube q.1.1 q.1.2 := by rw [czUnionPi, biUnion_eq_iUnion]
  have hdisj_q : Pairwise (Function.onFun Disjoint fun q :
      calderonZygmundCubes (fun x ↦ ‖g₀ x‖ₑ) t ↦ dyadicCube q.1.1 q.1.2) :=
    fun q q' hne ↦ pairwiseDisjoint_calderonZygmundCubes q.2 q'.2 (Subtype.coe_ne_coe.mpr hne)
  have hsub_U : czUnionPi g₀ (2 * t) ⊆ czUnionPi g₀ t :=
    biUnion_calderonZygmundCubes_subset le_rfl (by simpa using hg₀_int.2.ne) ht0
      (two_mul t ▸ le_self_add)
  calc ν (czUnionPi g₀ (2 * t))
    _ = ∑' q : calderonZygmundCubes (fun x ↦ ‖g₀ x‖ₑ) t,
          ν (czUnionPi g₀ (2 * t) ∩ dyadicCube q.1.1 q.1.2) := by
        rw [← measure_iUnion
            (fun q q' hne ↦ (hdisj_q hne).mono inter_subset_right inter_subset_right)
            (fun q ↦ (measurableSet_czUnionPi g₀ (2 * t)).inter (hmeas_q q)),
          ← inter_iUnion, ← hU_eq, inter_eq_left.mpr hsub_U]
    _ ≤ ∑' q : calderonZygmundCubes (fun x ↦ ‖g₀ x‖ₑ) t,
          (K_good * ν (dyadicCube q.1.1 q.1.2) + ν (dyadicCube q.1.1 q.1.2 ∩ S_bad)) :=
        tsum_le_tsum fun q ↦ hcube q.1 q.2
    _ ≤ K_good * ν (czUnionPi g₀ t) + ν S_bad := by
        rw [tsum_add, ENNReal.tsum_mul_left, hU_eq, measure_iUnion hdisj_q hmeas_q,
          ← measure_iUnion (fun q q' hne ↦ (hdisj_q hne).mono inter_subset_left inter_subset_left)
            fun q ↦ (hmeas_q q).inter hS_meas]
        exact add_le_add_right (measure_mono (iUnion_subset fun _ ↦ inter_subset_right)) _

private lemma lintegral_Ioi_goodLambda_le {q a₀ γ : ℝ} (hq : 1 < q) (ha₀ : 0 ≤ a₀)
    {M₀ K_good J : ℝ≥0∞} (hM₀ : M₀ < ∞) (habsorb : ENNReal.ofReal ((2 : ℝ) ^ q) * K_good ≤ 2⁻¹)
    (hK_fin : K_good ≠ ∞) {m_fn σ_fn : ℝ → ℝ≥0∞} (hσ_anti : Antitone σ_fn)
    (hm_le : ∀ {t : ℝ}, a₀ < t → m_fn t ≤ M₀)
    (hgood : ∀ {s : ℝ}, a₀ < s → m_fn (2 * s) ≤ K_good * m_fn s + σ_fn (γ * s))
    (hσ_int : ENNReal.ofReal q *
        ∫⁻ s in Ioi (0 : ℝ), σ_fn (γ * s) * ENNReal.ofReal (s ^ (q - 1)) ∂volume =
      ENNReal.ofReal (γ ^ (-q)) * J) :
    ENNReal.ofReal q * ∫⁻ t in Ioi (2 * a₀), m_fn t * ENNReal.ofReal (t ^ (q - 1)) ∂volume ≤
      M₀ * ENNReal.ofReal ((2 * a₀) ^ q) +
        2 * ENNReal.ofReal ((2 : ℝ) ^ q * γ ^ (-q)) * J := by
  have hq_pos : 0 < q := zero_lt_one.trans hq
  let wt : ℝ → ℝ≥0∞ := fun t ↦ ENNReal.ofReal (t ^ (q - 1))
  set L_low : ℝ≥0∞ := ∫⁻ s in Ioo 0 (2 * a₀), M₀ * wt s ∂volume
  set L_sharp : ℝ≥0∞ := ∫⁻ s in Ioi (0 : ℝ), σ_fn (γ * s) * wt s ∂volume
  have h_low_val : ENNReal.ofReal q * L_low = M₀ * ENNReal.ofReal ((2 * a₀) ^ q) := by
    dsimp [L_low]
    rw [lintegral_const_mul' _ _ hM₀.ne,
      lintegral_ofReal_rpow_Ioo (by linarith : -1 < q - 1) (by positivity), sub_add_cancel,
      ENNReal.ofReal_div_of_pos hq_pos, ENNReal.div_eq_inv_mul,
      show ENNReal.ofReal q * (M₀ * ((ENNReal.ofReal q)⁻¹ * ENNReal.ofReal ((2 * a₀) ^ q))) =
        M₀ * (ENNReal.ofReal q * (ENNReal.ofReal q)⁻¹ * ENNReal.ofReal ((2 * a₀) ^ q)) by ring,
      ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr hq_pos).ne' ENNReal.ofReal_ne_top, one_mul]
  have hσw_meas : Measurable fun s ↦ σ_fn (γ * s) * wt s :=
    (hσ_anti.measurable.comp (measurable_id.const_mul γ)).mul (by fun_prop)
  have htail_Ioo : ∀ N : ℝ, 2 * a₀ < N →
      ENNReal.ofReal q * ∫⁻ t in Ioo (2 * a₀) N, m_fn t * wt t ∂volume ≤
        M₀ * ENNReal.ofReal ((2 * a₀) ^ q) + 2 * ENNReal.ofReal ((2 : ℝ) ^ q * γ ^ (-q)) * J :=
    fun N hN ↦ by
      set I_N : ℝ≥0∞ := ∫⁻ t in Ioo (2 * a₀) N, m_fn t * wt t ∂volume
      have hI_fin : I_N < ∞ := by
        refine ((setLIntegral_mono_ae' measurableSet_Ioo (.of_forall fun t ht ↦
          mul_le_mul_left (hm_le (by linarith [ht.1])) _)).trans
          (lintegral_mono_set (Ioo_subset_Ioo_left (by positivity : (0 : ℝ) ≤ 2 * a₀)))).trans_lt ?_
        rw [lintegral_const_mul' _ _ hM₀.ne,
          lintegral_ofReal_rpow_Ioo (by linarith : -1 < q - 1) (by linarith : (0 : ℝ) ≤ N)]
        exact ENNReal.mul_lt_top hM₀ ENNReal.ofReal_lt_top
      have hscale := setLIntegral_comp_mul_left_mul_rpow
        ((Ioi (0 : ℝ)).indicator m_fn) two_pos measurableSet_Ioo
        (S := Ioo (2 * a₀) N) (T := Ioo a₀ (N / 2))
        (fun s ↦ by
          simp only [mem_Ioo]; constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith)
        (fun s hs ↦ (ha₀.trans_lt hs.1).le) (q - 1)
      have h1_ind : ∫⁻ t in Ioo (2 * a₀) N, (Ioi (0 : ℝ)).indicator m_fn t * wt t ∂volume = I_N :=
        setLIntegral_congr_fun measurableSet_Ioo fun t ht ↦ by
          dsimp [wt]; rw [indicator_of_mem (mem_Ioi.mpr (by linarith [ht.1]))]
      have h2_ind : ∫⁻ s in Ioo a₀ (N / 2), (Ioi (0 : ℝ)).indicator m_fn (2 * s) * wt s ∂volume =
          ∫⁻ s in Ioo a₀ (N / 2), m_fn (2 * s) * wt s ∂volume :=
        setLIntegral_congr_fun measurableSet_Ioo fun s hs ↦ by
          dsimp [wt]; rw [indicator_of_mem (mem_Ioi.mpr (by linarith [hs.1]))]
      rw [sub_add_cancel] at hscale
      change ∫⁻ s in Ioo a₀ (N / 2), (Ioi (0 : ℝ)).indicator m_fn (2 * s) * wt s ∂volume =
          ENNReal.ofReal ((2 : ℝ) ^ (-q)) *
            ∫⁻ t in Ioo (2 * a₀) N, (Ioi (0 : ℝ)).indicator m_fn t * wt t ∂volume at hscale
      rw [h1_ind, h2_ind] at hscale
      have hI_eq : I_N = ENNReal.ofReal ((2 : ℝ) ^ q) *
          ∫⁻ s in Ioo a₀ (N / 2), m_fn (2 * s) * wt s ∂volume := by
        rw [hscale, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add two_pos]
        simp
      have h_m_split : ∫⁻ s in Ioo a₀ (N / 2), m_fn s * wt s ∂volume ≤ L_low + I_N := by
        have hcov : Ioo a₀ (N / 2) ⊆ (Ioo a₀ (2 * a₀) ∪ {2 * a₀}) ∪ Ioo (2 * a₀) N := fun s hs ↦ by
          rcases lt_trichotomy s (2 * a₀) with hlt | rfl | hgt
          · exact Or.inl (Or.inl ⟨hs.1, hlt⟩)
          · exact Or.inl (Or.inr rfl)
          · exact Or.inr ⟨hgt, by linarith [hs.2]⟩
        have hu1 := (lintegral_mono_set hcov (f := fun s ↦ m_fn s * wt s) (μ := volume)).trans <|
          (lintegral_union_le _ _ _).trans (add_le_add (lintegral_union_le _ _ _) le_rfl)
        rw [setLIntegral_measure_zero _ _ (measure_singleton _), add_zero] at hu1
        have hlow_bd : ∫⁻ s in Ioo a₀ (2 * a₀), m_fn s * wt s ∂volume ≤ L_low :=
          (setLIntegral_mono_ae' measurableSet_Ioo
            (.of_forall fun s hs ↦ mul_le_mul_left (hm_le hs.1) (wt s))).trans
            (lintegral_mono_set (Ioo_subset_Ioo_left ha₀))
        exact hu1.trans (add_le_add hlow_bd le_rfl)
      have hstep_I : I_N ≤ 2⁻¹ * (L_low + I_N) + ENNReal.ofReal ((2 : ℝ) ^ q) * L_sharp := by
        calc I_N = ENNReal.ofReal ((2 : ℝ) ^ q) *
              ∫⁻ s in Ioo a₀ (N / 2), m_fn (2 * s) * wt s ∂volume := hI_eq
          _ ≤ ENNReal.ofReal ((2 : ℝ) ^ q) *
                (K_good * ∫⁻ s in Ioo a₀ (N / 2), m_fn s * wt s ∂volume +
                  ∫⁻ s in Ioo a₀ (N / 2), σ_fn (γ * s) * wt s ∂volume) := by
              rw [← lintegral_const_mul' _ _ hK_fin, ← lintegral_add_right' _ hσw_meas.aemeasurable]
              exact mul_le_mul_right (setLIntegral_mono_ae' measurableSet_Ioo (.of_forall fun s hs ↦
                by rw [← mul_assoc, ← add_mul]; exact mul_le_mul_left (hgood hs.1) _)) _
          _ ≤ ENNReal.ofReal ((2 : ℝ) ^ q) * (K_good * (L_low + I_N) + L_sharp) :=
              mul_le_mul_right (add_le_add (mul_le_mul_right h_m_split _)
                (lintegral_mono_set fun (s : ℝ) (hs : s ∈ Ioo a₀ (N / 2)) ↦
                  mem_Ioi.mpr (ha₀.trans_lt hs.1))) _
          _ = (ENNReal.ofReal ((2 : ℝ) ^ q) * K_good) * (L_low + I_N) +
                ENNReal.ofReal ((2 : ℝ) ^ q) * L_sharp := by ring
          _ ≤ _ := add_le_add (mul_le_mul_left habsorb _) le_rfl
      have habs : 2⁻¹ * I_N ≤ 2⁻¹ * L_low + ENNReal.ofReal ((2 : ℝ) ^ q) * L_sharp := by
        refine ENNReal.le_of_add_le_add_left (a := 2⁻¹ * I_N)
          (ENNReal.mul_ne_top (by simp) hI_fin.ne) ?_
        calc 2⁻¹ * I_N + 2⁻¹ * I_N = I_N := by
              rw [← add_mul, ENNReal.inv_two_add_inv_two, one_mul]
          _ ≤ 2⁻¹ * (L_low + I_N) + ENNReal.ofReal ((2 : ℝ) ^ q) * L_sharp := hstep_I
          _ = 2⁻¹ * I_N + (2⁻¹ * L_low + ENNReal.ofReal ((2 : ℝ) ^ q) * L_sharp) := by
              rw [mul_add]; ring
      have hI_le : I_N ≤ L_low + 2 * (ENNReal.ofReal ((2 : ℝ) ^ q) * L_sharp) := by
        calc I_N = 2 * (2⁻¹ * I_N) := by
              rw [← mul_assoc, ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]
          _ ≤ 2 * (2⁻¹ * L_low + ENNReal.ofReal ((2 : ℝ) ^ q) * L_sharp) := mul_le_mul_right habs 2
          _ = _ := by
              rw [mul_add, ← mul_assoc, ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top,
                one_mul]
      calc ENNReal.ofReal q * I_N
        _ ≤ ENNReal.ofReal q * L_low +
              2 * ENNReal.ofReal ((2 : ℝ) ^ q) * (ENNReal.ofReal q * L_sharp) :=
            (mul_le_mul_right hI_le _).trans_eq (by rw [mul_add]; ring)
        _ = _ := by
            rw [h_low_val, hσ_int, ENNReal.ofReal_mul (by positivity)]; ring
  have hIoi_eq : Ioi (2 * a₀) = ⋃ n : ℕ, Ioo (2 * a₀) (2 * a₀ + (n : ℝ) + 1) := by
    ext t; simp only [mem_Ioi, mem_iUnion, mem_Ioo]
    exact ⟨fun ht ↦ let ⟨n, hn⟩ := exists_nat_gt (t - 2 * a₀); ⟨n, ht, by linarith⟩,
      fun ⟨_, ht, _⟩ ↦ ht⟩
  have hdir : Directed (· ⊆ ·) fun n : ℕ ↦ Ioo (2 * a₀) (2 * a₀ + (n : ℝ) + 1) :=
    Monotone.directed_le fun n₁ n₂ h ↦
      Ioo_subset_Ioo_right (by linarith [show (n₁ : ℝ) ≤ (n₂ : ℝ) from Nat.cast_le.mpr h])
  rw [hIoi_eq, setLIntegral_iUnion_of_directed _ hdir, ENNReal.mul_iSup]
  exact iSup_le fun n ↦ htail_Ioo _ (by linarith [n.cast_nonneg (α := ℝ)])

private lemma setLIntegral_dyadicCube_rpow_le_lintegral_sharp {q q₁ : ℝ} (hq : 1 < q)
    (hq₁ : 1 < q₁)
    {w : (Fin d → ℝ) → ℝ≥0∞} (hw : IsMuckenhouptInfty (volume : Measure (Fin d → ℝ)) w) :
    ∃ C_cube : ℝ≥0∞, C_cube < ∞ ∧ ∀ {g : (Fin d → ℝ) → ℝ}, (∀ x, 0 ≤ g x) →
      MemLp g (ENNReal.ofReal q₁) volume → ∀ (k₀ : ℤ) (m₀ : Fin d → ℤ),
        ∫⁻ x in dyadicCube k₀ m₀, ‖g x‖ₑ ^ q ∂(volume.withDensity w) ≤
          C_cube * ∫⁻ x, sharpMaximalFunction volume g x ^ q ∂(volume.withDensity w) := by
  have : Nonempty (Fin d) := ⟨⟨0, NeZero.pos d⟩⟩
  have hq_pos : 0 < q := zero_lt_one.trans hq
  obtain ⟨C₁, hC₁_lt, hC₁_bd⟩ :=
    mul_rpow_setLAverage_dyadicCube_le_lintegral_sharp (d := d) hq hq₁ hw
  obtain ⟨Cw, δ, _, hδ_pos, hsub_bd⟩ := hw.exists_subset_bound
  have hvol_doubWith : IsDoublingMeasureWith ((2 : ℝ≥0) ^ d) (volume : Measure (Fin d → ℝ)) := by
    intro x r hr
    rw [Real.volume_pi_closedBall _ (by positivity), Real.volume_pi_closedBall _ hr.le,
      Fintype.card_fin, mul_pow, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow zero_le_two,
      ENNReal.ofReal_ofNat]
    rfl
  have : IsDoublingMeasure (volume : Measure (Fin d → ℝ)) := hvol_doubWith.isDoublingMeasure
  have hν_doub := hw.isDoublingMeasure_withDensity fun x _ hr ↦
    ⟨by rw [Real.volume_pi_ball _ hr]; positivity,
      by rw [Real.volume_pi_ball _ hr]; exact ENNReal.ofReal_lt_top⟩
  let D_w : ℝ≥0 := doublingMeasureConstant ((volume : Measure (Fin d → ℝ)).withDensity w)
  have hD_w : IsDoublingMeasureWith D_w ((volume : Measure (Fin d → ℝ)).withDensity w) :=
    isDoublingMeasureWith_doublingMeasureConstant _
  let B_const : ℝ := (2 : ℝ) ^ q * (Cw : ℝ) * ((D_w : ℝ) + 1) ^ 2
  have hB_pos : 0 < B_const := by positivity
  let γ : ℝ := (2 : ℝ) ^ (-(d + 1 : ℝ)) * (2 * B_const) ^ (-(1 / δ))
  have hγ_pos : 0 < γ := by positivity
  set K_good : ℝ≥0∞ :=
    (Cw : ℝ≥0∞) * (D_w : ℝ≥0∞) ^ 2 * ENNReal.ofReal (((2 : ℝ) ^ (d + 1) * γ) ^ δ)
  have hK_fin : K_good ≠ ∞ := ENNReal.mul_ne_top
    (ENNReal.mul_ne_top ENNReal.coe_ne_top (ENNReal.pow_ne_top ENNReal.coe_ne_top))
    ENNReal.ofReal_ne_top
  have habsorb : ENNReal.ofReal ((2 : ℝ) ^ q) * K_good ≤ 2⁻¹ := by
    have hD_le : (D_w : ℝ≥0∞) ^ 2 ≤ ENNReal.ofReal (((D_w : ℝ) + 1) ^ 2) := by
      rw [ENNReal.ofReal_pow (by positivity)]
      exact pow_le_pow_left' (ENNReal.ofReal_coe_nnreal ▸ ENNReal.ofReal_le_ofReal (by linarith)) 2
    have h2γ : (2 : ℝ) ^ (d + 1) * γ = (2 * B_const) ^ (-(1 / δ)) := by
      dsimp [γ]; rw [← mul_assoc, ← Real.rpow_natCast 2 (d + 1), ← Real.rpow_add two_pos]
      push_cast; simp
    calc ENNReal.ofReal ((2 : ℝ) ^ q) * K_good
      _ ≤ ENNReal.ofReal ((2 : ℝ) ^ q) *
            (ENNReal.ofReal (Cw : ℝ) * ENNReal.ofReal (((D_w : ℝ) + 1) ^ 2) *
              ENNReal.ofReal (((2 * B_const) ^ (-(1 / δ))) ^ δ)) := by
          dsimp [K_good]; rw [h2γ, ENNReal.ofReal_coe_nnreal]
          exact mul_le_mul_right (mul_le_mul_left (mul_le_mul_right hD_le _) _) _
      _ = 2⁻¹ := by
          rw [← Real.rpow_mul (by positivity), show -(1 / δ) * δ = -1 by field_simp [hδ_pos.ne'],
            Real.rpow_neg_one, ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
            show (2 : ℝ) ^ q * ((Cw : ℝ) * ((D_w : ℝ) + 1) ^ 2 * (2 * B_const)⁻¹) = 2⁻¹ by
              dsimp [B_const] at *; field_simp [hB_pos.ne'],
            ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]
  let C_tail : ℝ≥0∞ := 2 * ENNReal.ofReal ((2 : ℝ) ^ q * γ ^ (-q))
  let C_cube : ℝ≥0∞ := 2 * ENNReal.ofReal ((2 : ℝ) ^ q) * C₁ + C_tail
  refine ⟨C_cube, ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top
      (ENNReal.mul_lt_top ENNReal.ofNat_lt_top ENNReal.ofReal_lt_top) hC₁_lt,
    ENNReal.mul_lt_top ENNReal.ofNat_lt_top ENNReal.ofReal_lt_top⟩,
    fun {g} hg_nn hg_lp k₀ m₀ ↦ ?_⟩
  let Q₀ := dyadicCube k₀ m₀; let g₀ := Q₀.indicator g
  let ν := (volume : Measure (Fin d → ℝ)).withDensity w
  set J : ℝ≥0∞ := ∫⁻ x, sharpMaximalFunction volume g x ^ q ∂ν
  rcases eq_or_ne J ∞ with hJ_top | _
  · rw [hJ_top, ENNReal.mul_top (ne_of_gt <| lt_of_lt_of_le
      (ENNReal.mul_pos two_ne_zero (ENNReal.ofReal_pos.mpr (by positivity)).ne') le_add_self)]
    exact le_top
  have hg_loc : LocallyIntegrable g volume :=
    hg_lp.locallyIntegrable (by rw [ENNReal.one_le_ofReal]; exact hq₁.le)
  have hQ₀_int : IntegrableOn g Q₀ volume :=
    (hg_loc.integrableOn_isCompact (isCompact_closedBall _ _)).mono_set
      (dyadicCube_subset_closedBall _ _)
  have hg₀_int : Integrable g₀ volume :=
    (integrable_indicator_iff (measurableSet_dyadicCube _ _)).mpr hQ₀_int
  obtain ⟨p_w, hp_w, hAp⟩ := isMuckenhouptInfty_iff.mp hw
  have hνQ₀_fin : ν Q₀ < ∞ := by
    have hr₀ : (0 : ℝ) < 2 ^ k₀ := zpow_pos two_pos k₀
    exact (measure_mono ((dyadicCube_subset_closedBall _ _).trans
      (closedBall_subset_ball (half_lt_self hr₀)))).trans_lt (hAp.withDensity_ball_lt_top hp_w hr₀
      (by rw [Real.volume_pi_ball _ hr₀]; exact ENNReal.ofReal_lt_top))
  set a₀_enn : ℝ≥0∞ := ⨍⁻ x in Q₀, ‖g x‖ₑ ∂volume
  have ha₀_fin : a₀_enn < ∞ := by
    dsimp [a₀_enn]
    rw [setLAverage_eq]; exact ENNReal.div_lt_top hQ₀_int.2.ne (volume_dyadicCube_pos k₀ m₀).ne'
  let a₀ : ℝ := a₀_enn.toReal
  have ha₀_nn : 0 ≤ a₀ := ENNReal.toReal_nonneg
  have ha₀_ofReal : ENNReal.ofReal a₀ = a₀_enn := ENNReal.ofReal_toReal ha₀_fin.ne
  have hinit_bd : ν Q₀ * ENNReal.ofReal ((2 * a₀) ^ q) ≤ ENNReal.ofReal ((2 : ℝ) ^ q) * C₁ * J := by
    rw [Real.mul_rpow zero_le_two ha₀_nn, ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_rpow_of_nonneg ha₀_nn hq_pos.le, ha₀_ofReal]
    exact (by ring : ν Q₀ * (ENNReal.ofReal ((2 : ℝ) ^ q) * a₀_enn ^ q) =
      ENNReal.ofReal ((2 : ℝ) ^ q) * (ν Q₀ * a₀_enn ^ q)).trans_le
      ((mul_le_mul_right (hC₁_bd hg_nn hg_lp k₀ m₀) _).trans_eq (by ring))
  let m_fn : ℝ → ℝ≥0∞ := fun t ↦ ν (czUnionPi g₀ (ENNReal.ofReal t))
  let σ_fn : ℝ → ℝ≥0∞ := fun t ↦ ν {x | ENNReal.ofReal t < sharpMaximalFunction volume g x}
  let wt : ℝ → ℝ≥0∞ := fun t ↦ ENNReal.ofReal (t ^ (q - 1))
  have hm_le : ∀ {t : ℝ}, a₀ < t → m_fn t ≤ ν Q₀ := fun {t} ht ↦ measure_mono <| by
    simp only [czUnionPi, iUnion_subset_iff]; intro p hp
    have heq_ind : (fun x ↦ ‖g₀ x‖ₑ) = (dyadicCube (k₀, m₀).1 (k₀, m₀).2).indicator
        (fun y ↦ ‖g y‖ₑ) := by ext x; by_cases hx : x ∈ Q₀ <;> simp [g₀, Q₀, hx]
    exact dyadicCube_subset_of_mem_calderonZygmundCubes_indicator (q₀ := (k₀, m₀))
      (ha₀_ofReal ▸ ENNReal.ofReal_le_ofReal ht.le) (heq_ind ▸ hp)
  have htail := lintegral_Ioi_goodLambda_le (γ := γ) hq ha₀_nn hνQ₀_fin habsorb hK_fin
    (fun s t hst ↦ measure_mono
      (s := {x | ENNReal.ofReal t < sharpMaximalFunction volume g x})
      (t := {x | ENNReal.ofReal s < sharpMaximalFunction volume g x})
      fun x hx ↦ (ENNReal.ofReal_le_ofReal hst).trans_lt hx)
    hm_le
    (fun {s} hs ↦ by
      have hs_pos : 0 < s := ha₀_nn.trans_lt hs
      have ha₀_lt : ⨍⁻ x in dyadicCube k₀ m₀, ‖g x‖ₑ ∂volume < ENNReal.ofReal s := by
        change a₀_enn < ENNReal.ofReal s
        rw [← ha₀_ofReal]
        exact (ENNReal.ofReal_lt_ofReal_iff hs_pos).mpr hs
      simpa only [m_fn, σ_fn, ν, K_good, g₀, Q₀, ENNReal.ofReal_mul zero_le_two,
        ENNReal.ofReal_ofNat, ENNReal.ofReal_mul hγ_pos.le] using
        withDensity_czUnionPi_indicator_two_mul_le hw hδ_pos hsub_bd hD_w hg_loc k₀ m₀ hQ₀_int
          ha₀_lt ENNReal.ofReal_ne_top hγ_pos)
    (by
      rw [setLIntegral_comp_mul_left_mul_rpow σ_fn hγ_pos measurableSet_Ioi (S := Ioi 0)
          (fun s ↦ (mul_pos_iff_of_pos_left hγ_pos).symm) Ioi_subset_Ici_self, sub_add_cancel,
        ← mul_assoc, mul_comm (ENNReal.ofReal q), mul_assoc,
        ← lintegral_rpow_eq_lintegral_meas_ofReal_lt_mul ν
          (measurable_sharpMaximalFunction volume g).aemeasurable hq_pos])
  have hsuper_le : ∀ {t : ℝ}, 0 < t → ν {x | ENNReal.ofReal t < ‖g₀ x‖ₑ} ≤ m_fn t :=
    fun {t} ht ↦ measure_mono_ae <| by
      filter_upwards [(withDensity_absolutelyContinuous volume w).ae_le
        (ae_le_of_forall_notMem_calderonZygmundCubes hg₀_int.1.eNorm le_rfl
          (by simpa using hg₀_int.2.ne)
          (ENNReal.ofReal_pos.mpr ht).ne')] with x hx (hxt : ENNReal.ofReal t < ‖g₀ x‖ₑ)
      by_contra hxU; exact (hx fun q hq hxq ↦ hxU (mem_biUnion hq hxq)).not_gt hxt
  have hQ₀_lint_eq : ∫⁻ x in Q₀, ‖g x‖ₑ ^ q ∂ν = ∫⁻ x, ‖g₀ x‖ₑ ^ q ∂ν := by
    rw [← lintegral_indicator (measurableSet_dyadicCube _ _)]
    refine lintegral_congr fun x ↦ ?_
    by_cases hx : x ∈ Q₀
    · simp only [g₀, indicator_of_mem hx, indicator_of_mem (show x ∈ dyadicCube k₀ m₀ from hx)]
    · simp only [g₀, indicator_of_notMem hx,
        indicator_of_notMem (show x ∉ dyadicCube k₀ m₀ from hx), eNorm_zero,
        ENNReal.zero_rpow_of_pos hq_pos]
  change ∫⁻ x in Q₀, ‖g x‖ₑ ^ q ∂ν ≤ C_cube * J
  rw [hQ₀_lint_eq, lintegral_rpow_eq_lintegral_meas_ofReal_lt_mul ν
    (hg₀_int.1.eNorm.mono_ac (withDensity_absolutelyContinuous volume w)) hq_pos]
  have hIoi_split : Ioi (0 : ℝ) ⊆ (Ioo 0 (2 * a₀) ∪ {2 * a₀}) ∪ Ioi (2 * a₀) := fun t ht ↦ by
    rcases lt_trichotomy t (2 * a₀) with hlt | rfl | hgt
    · exact Or.inl (Or.inl ⟨ht, hlt⟩)
    · exact Or.inl (Or.inr rfl)
    · exact Or.inr hgt
  have hu := (lintegral_mono_set hIoi_split
      (f := fun t ↦ ν {x | ENNReal.ofReal t < ‖g₀ x‖ₑ} * wt t) (μ := volume)).trans <|
    (lintegral_union_le _ _ _).trans (add_le_add (lintegral_union_le _ _ _) le_rfl)
  rw [setLIntegral_measure_zero _ _ (measure_singleton _), add_zero] at hu
  have hlow_int : ENNReal.ofReal q *
      ∫⁻ t in Ioo 0 (2 * a₀), ν {x | ENNReal.ofReal t < ‖g₀ x‖ₑ} * wt t ∂volume ≤
        ENNReal.ofReal ((2 : ℝ) ^ q) * C₁ * J := by
    refine (mul_le_mul_right (setLIntegral_mono_ae' measurableSet_Ioo (.of_forall fun t _ ↦
      mul_le_mul_left (measure_mono (s := {x | ENNReal.ofReal t < ‖g₀ x‖ₑ}) (t := Q₀)
        fun x (hx : ENNReal.ofReal t < ‖g₀ x‖ₑ) ↦ by
          by_contra hxQ₀; simp [g₀, indicator_of_notMem hxQ₀] at hx) (wt t))) _).trans ?_
    rw [lintegral_const_mul' _ _ hνQ₀_fin.ne,
      lintegral_ofReal_rpow_Ioo (by linarith : -1 < q - 1) (by positivity), sub_add_cancel,
      ENNReal.ofReal_div_of_pos hq_pos, ENNReal.div_eq_inv_mul,
      show ENNReal.ofReal q * (ν Q₀ * ((ENNReal.ofReal q)⁻¹ * ENNReal.ofReal ((2 * a₀) ^ q))) =
        ν Q₀ * (ENNReal.ofReal q * (ENNReal.ofReal q)⁻¹ * ENNReal.ofReal ((2 * a₀) ^ q)) by ring,
      ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr hq_pos).ne' ENNReal.ofReal_ne_top, one_mul]
    exact hinit_bd
  have hhigh_int : ENNReal.ofReal q *
      ∫⁻ t in Ioi (2 * a₀), ν {x | ENNReal.ofReal t < ‖g₀ x‖ₑ} * wt t ∂volume ≤
        (ENNReal.ofReal ((2 : ℝ) ^ q) * C₁ + C_tail) * J :=
    (mul_le_mul_right (setLIntegral_mono_ae' measurableSet_Ioi (.of_forall fun t ht ↦
      mul_le_mul_left (hsuper_le (t := t) (by linarith [mem_Ioi.mp ht, ha₀_nn])) (wt t))) _).trans
      (htail.trans (by rw [add_mul]; exact add_le_add hinit_bd le_rfl))
  exact ((mul_le_mul_right hu _).trans_eq (mul_add _ _ _)).trans
    ((add_le_add hlow_int hhigh_int).trans_eq (by dsimp [C_cube]; ring))

private lemma lintegral_rpow_le_lintegral_sharpMaximalFunction_withDensity_pi {q q₁ : ℝ}
    (hq : 1 < q) (hq₁ : 1 < q₁)
    {w : (Fin d → ℝ) → ℝ≥0∞} (hw : IsMuckenhouptInfty (volume : Measure (Fin d → ℝ)) w) :
    ∃ C_pi : ℝ≥0∞, C_pi < ∞ ∧ ∀ {g : (Fin d → ℝ) → ℝ}, (∀ x, 0 ≤ g x) →
      MemLp g (ENNReal.ofReal q₁) volume →
        ∫⁻ x, ‖g x‖ₑ ^ q ∂(volume.withDensity w) ≤
          C_pi * ∫⁻ x, sharpMaximalFunction volume g x ^ q ∂(volume.withDensity w) := by
  obtain ⟨C_cube, hC_cube_lt, hC_cube⟩ :=
    setLIntegral_dyadicCube_rpow_le_lintegral_sharp (d := d) hq hq₁ hw
  let orthant : Bool → ℤ := fun b ↦ if b then 0 else -1
  let U : ℕ → Set (Fin d → ℝ) := fun K ↦
    ⋃ b : Fin d → Bool, dyadicCube (K : ℤ) (fun i ↦ orthant (b i))
  have hU_mono : Monotone U := fun K₁ K₂ hK x hx ↦ by
    obtain ⟨b, hxb⟩ := mem_iUnion.mp hx; refine mem_iUnion.mpr ⟨b, ?_⟩
    rw [dyadicCube_eq_pi] at hxb ⊢; intro i _
    have hi := hxb i (mem_univ i)
    have hpow : (2 : ℝ) ^ K₁ ≤ (2 : ℝ) ^ K₂ := pow_le_pow_right₀ one_le_two hK
    rcases Bool.dichotomy (b i) with hb | hb <;>
      simp only [orthant, hb, Bool.false_eq_true, ↓reduceIte, Int.cast_neg, Int.cast_one,
        Int.cast_zero, neg_add_cancel, zero_add, one_mul, neg_one_mul, zero_mul, zpow_natCast,
        mem_Ico] at hi ⊢
    · exact ⟨by linarith [hi.1], hi.2⟩
    · exact ⟨hi.1, hi.2.trans_le hpow⟩
  have hU_iUnion : ⋃ K : ℕ, U K = univ := by
    ext x; simp only [U, mem_iUnion, mem_univ, iff_true]
    obtain ⟨K, hK⟩ := exists_nat_gt (∑ i : Fin d, |x i|)
    refine ⟨K, fun i ↦ decide (0 ≤ x i), ?_⟩
    rw [dyadicCube_eq_pi]; intro i _
    have hK_lt : (K : ℝ) < (2 : ℝ) ^ K := by
      have hnat : K < 2 ^ K := Nat.lt_two_pow_self
      exact_mod_cast hnat
    have hxi := abs_lt.mp <|
      (Finset.single_le_sum (fun j _ ↦ abs_nonneg (x j)) (Finset.mem_univ i)).trans_lt
        (hK.trans hK_lt)
    by_cases h0 : 0 ≤ x i <;>
      simp [orthant, h0, zpow_natCast, hxi.1.le, hxi.2, not_le.mp]
  let C_pi : ℝ≥0∞ := (2 : ℝ≥0∞) ^ d * C_cube
  refine ⟨C_pi, ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.ofNat_lt_top) hC_cube_lt,
    fun {g} hg_nn hg_lp ↦ ?_⟩
  let ν := (volume : Measure (Fin d → ℝ)).withDensity w
  change ∫⁻ x, ‖g x‖ₑ ^ q ∂ν ≤ C_pi * ∫⁻ x, sharpMaximalFunction volume g x ^ q ∂ν
  conv_lhs => rw [← Measure.restrict_univ (μ := ν), ← hU_iUnion,
    setLIntegral_iUnion_of_directed _ hU_mono.directed_le]
  refine iSup_le fun K ↦ ?_
  calc ∫⁻ x in U K, ‖g x‖ₑ ^ q ∂ν
    _ ≤ ∑ b : Fin d → Bool, ∫⁻ x in dyadicCube (K : ℤ) (fun i ↦ orthant (b i)), ‖g x‖ₑ ^ q ∂ν := by
        simpa only [U, tsum_fintype] using
          lintegral_iUnion_le (fun b : Fin d → Bool ↦ dyadicCube (K : ℤ) (fun i ↦ orthant (b i)))
            (fun x ↦ ‖g x‖ₑ ^ q) (μ := ν)
    _ ≤ ∑ _b : Fin d → Bool, C_cube * ∫⁻ x, sharpMaximalFunction volume g x ^ q ∂ν :=
        Finset.sum_le_sum fun _ _ ↦ hC_cube hg_nn hg_lp (K : ℤ) _
    _ = C_pi * ∫⁻ x, sharpMaximalFunction volume g x ^ q ∂ν := by
        simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, Fintype.card_bool, C_pi,
          mul_assoc]

end WeightedFeffermanSteinPi

/-! ### 2. Euclidean Transfer and Weighted Fefferman–Stein Theorems -/

section WeightedFeffermanSteinEuclidean

/-- Lebesgue differentiation bound `‖f x‖ₑ ≤ uncenteredMaximalFunctionR volume r f x` a.e. on
`EuclideanSpace ℝ (Fin d)` whenever `uncenteredMaximalFunctionR volume r f < ∞` a.e. (`0 < r`). -/
theorem ae_enorm_le_uncenteredMaximalFunctionR {d : ℕ} {F : Type*} [SeminormedAddCommGroup F]
    {r : ℝ} (hr : 0 < r) {f : EuclideanSpace ℝ (Fin d) → F}
    (hfm : AEMeasurable (fun x ↦ ‖f x‖ₑ) volume)
    (hM_ae : ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin d))),
      uncenteredMaximalFunctionR volume r f x < ∞) :
    ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin d))),
      ‖f x‖ₑ ≤ uncenteredMaximalFunctionR volume r f x := by
  rcases Nat.eq_zero_or_pos d with rfl | hd_pos
  · refine .of_forall fun x ↦ ?_
    have hB_eq : ball (0 : EuclideanSpace ℝ (Fin 0)) 1 = univ := by
      ext z; simp [mem_ball, Subsingleton.elim z 0]
    have hvol_eq : (volume : Measure (EuclideanSpace ℝ (Fin 0))) = Measure.dirac 0 := by
      rw [← (PiLp.volume_preserving_toLp (Fin 0)).map_eq, Measure.volume_pi_eq_dirac 0,
        Measure.map_dirac' (f := WithLp.toLp 2) (MeasurableEquiv.toLp 2 (Fin 0 → ℝ)).measurable]
      rfl
    have havg : ⨍⁻ z in ball (0 : EuclideanSpace ℝ (Fin 0)) 1, ‖f z‖ₑ ^ r ∂volume = ‖f x‖ₑ ^ r := by
      rw [setLAverage_eq, hB_eq, Measure.restrict_univ, hvol_eq, Measure.dirac_apply' 0 .univ,
        Set.indicator_univ, Pi.one_apply, div_one, lintegral_dirac, Subsingleton.elim 0 x]
    rw [uncenteredMaximalFunctionR_def,
      show ‖f x‖ₑ = (‖f x‖ₑ ^ r) ^ r⁻¹ by
        rw [← ENNReal.rpow_mul, mul_inv_cancel₀ hr.ne', ENNReal.rpow_one], ← havg]
    exact ENNReal.rpow_le_rpow (by simpa only [eNorm_eq_self] using
      setLAverage_le_uncenteredMaximalFunction volume (fun z ↦ ‖f z‖ₑ ^ r) (hB_eq ▸ mem_univ x))
      (inv_nonneg.mpr hr.le)
  · have : Nontrivial (EuclideanSpace ℝ (Fin d)) :=
      ⟨0, WithLp.toLp 2 (fun _ ↦ (1 : ℝ)), fun h ↦
        zero_ne_one (congrFun (congrArg WithLp.ofLp h) ⟨0, hd_pos⟩)⟩
    let g : EuclideanSpace ℝ (Fin d) → ℝ≥0∞ := fun x ↦ ‖f x‖ₑ ^ r
    have hg_meas : AEMeasurable g volume := hfm.pow_const r
    have hloc_int : ∀ R : ℕ, ∫⁻ x in ball (0 : EuclideanSpace ℝ (Fin d)) (R + 1 : ℝ), g x ∂volume ≠
        ∞ := fun R ↦ by
      let B_R := ball (0 : EuclideanSpace ℝ (Fin d)) (R + 1 : ℝ)
      have hB_pos : (volume : Measure (EuclideanSpace ℝ (Fin d))) B_R ≠ 0 :=
        (measure_ball_pos volume 0 (by positivity)).ne'
      have hB_top : (volume : Measure (EuclideanSpace ℝ (Fin d))) B_R ≠ ∞ := measure_ball_lt_top.ne
      have : (ae ((volume : Measure (EuclideanSpace ℝ (Fin d))).restrict B_R)).NeBot :=
        ae_neBot.mpr (mt Measure.restrict_eq_zero.mp hB_pos)
      obtain ⟨x₀, hx₀_fin, hx₀_mem⟩ := ((ae_restrict_of_ae (s := B_R) hM_ae).and
        (ae_restrict_mem (s := B_R) measurableSet_ball)).exists
      have hMr_lt : uncenteredMaximalFunction volume g x₀ < ∞ := by
        by_contra htop; rw [not_lt, top_le_iff] at htop
        rw [uncenteredMaximalFunctionR_def, htop,
          ENNReal.top_rpow_of_pos (inv_pos.mpr hr)] at hx₀_fin
        exact lt_irrefl ∞ hx₀_fin
      rw [← measure_mul_setLAverage _ hB_top]
      have havg_le : ⨍⁻ y in B_R, g y ∂volume ≤ uncenteredMaximalFunction volume g x₀ := by
        have h1 := setLAverage_le_uncenteredMaximalFunction volume g hx₀_mem
        simpa only [eNorm_eq_self] using h1
      exact (ENNReal.mul_lt_top (lt_top_iff_ne_top.mpr hB_top) (havg_le.trans_lt hMr_lt)).ne
    have hae_on_ball : ∀ R : ℕ, ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin d))),
        x ∈ ball (0 : EuclideanSpace ℝ (Fin d)) (R + 1 : ℝ) →
          g x ≤ uncenteredMaximalFunction volume g x := fun R ↦ by
      let B₀ := ball (0 : EuclideanSpace ℝ (Fin d)) (R + 1 : ℝ)
      have hgR_int : ∫⁻ x, B₀.indicator g x ∂volume ≠ ∞ := by
        rw [lintegral_indicator measurableSet_ball]; exact hloc_int R
      filter_upwards [(IsUnifLocDoublingMeasure.vitaliFamily
        (volume : Measure (EuclideanSpace ℝ (Fin d))) 1).ae_tendsto_lintegral_div
        (hg_meas.indicator measurableSet_ball) hgR_int] with x hx hxB₀
      obtain ⟨δ₀, hδ₀_pos, hsub_B₀⟩ := Metric.isOpen_iff.mp isOpen_ball x hxB₀
      let r_seq : ℕ → ℝ := fun n ↦ δ₀ / ((n : ℝ) + 2)
      have hr_pos : ∀ n, 0 < r_seq n := fun n ↦ div_pos hδ₀_pos (by positivity)
      have hr_tend : Tendsto r_seq atTop (𝓝[>] 0) :=
        tendsto_nhdsWithin_iff.mpr ⟨tendsto_const_nhds.div_atTop
          (tendsto_atTop_add_const_right atTop (2 : ℝ) tendsto_natCast_atTop_atTop),
          Eventually.of_forall fun n ↦ mem_Ioi.mpr (hr_pos n)⟩
      have hlim := hx.comp <| IsUnifLocDoublingMeasure.tendsto_closedBall_filterAt
        (volume : Measure (EuclideanSpace ℝ (Fin d))) (fun _ : ℕ ↦ x) _ hr_tend
        (Eventually.of_forall fun n ↦ by rw [one_mul]; exact mem_closedBall_self (hr_pos n).le)
      rw [indicator_of_mem hxB₀] at hlim
      refine le_of_tendsto hlim (Eventually.of_forall fun n ↦ ?_)
      dsimp only [Function.comp_apply]
      have hcb_sub_B₀ : closedBall x (r_seq n) ⊆ B₀ :=
        (closedBall_subset_ball (div_lt_self hδ₀_pos (by linarith [n.cast_nonneg (α := ℝ)]))).trans
          hsub_B₀
      have hcb_ae : (closedBall x (r_seq n) : Set (EuclideanSpace ℝ (Fin d))) =ᵐ[volume]
          ball x (r_seq n) := by
        rw [← ball_union_sphere]
        exact union_ae_eq_left_of_ae_eq_empty
          (ae_eq_empty.mpr (Measure.addHaar_sphere volume x (r_seq n)))
      rw [setLIntegral_congr_fun measurableSet_closedBall fun y hy ↦
          indicator_of_mem (hcb_sub_B₀ hy) g,
        setLIntegral_congr hcb_ae, measure_congr hcb_ae, ← setLAverage_eq]
      have hle :=
        setLAverage_le_uncenteredMaximalFunction volume g (mem_ball_self (x := x) (hr_pos n))
      simpa only [eNorm_eq_self] using hle
    filter_upwards [ae_all_iff.mpr hae_on_ball] with x hx
    obtain ⟨R, hR⟩ := exists_nat_gt ‖x‖
    rw [show ‖f x‖ₑ = (g x) ^ r⁻¹ by
      dsimp [g]; rw [← ENNReal.rpow_mul, mul_inv_cancel₀ hr.ne', ENNReal.rpow_one]]
    exact ENNReal.rpow_le_rpow (hx R (by rw [mem_ball, dist_zero_right]; linarith))
      (inv_nonneg.mpr hr.le)

private lemma setLAverage_comp_toLp_ball_le {d : ℕ} [NeZero d]
    (u : EuclideanSpace ℝ (Fin d) → ℝ≥0∞) (x : Fin d → ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    ⨍⁻ y in ball x ρ, u (WithLp.toLp 2 y) ∂volume ≤
      ENNReal.ofReal (Real.sqrt d ^ d) *
        ⨍⁻ z in ball (WithLp.toLp 2 x) (Real.sqrt d * ρ), u z ∂volume := by
  have : Nonempty (Fin d) := ⟨⟨0, NeZero.pos d⟩⟩
  let e := MeasurableEquiv.toLp 2 (Fin d → ℝ)
  have hmp : MeasurePreserving e volume volume := PiLp.volume_preserving_toLp (Fin d)
  let xE : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 x
  have hs_pos : 0 < Real.sqrt (d : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (NeZero.pos d))
  let RE : ℝ := Real.sqrt d * ρ
  have hRE : 0 < RE := mul_pos hs_pos hρ
  have hsub_im : e '' ball x ρ ⊆ ball xE RE := by
    rintro z ⟨y, hy, rfl⟩
    have hsub := PiLp.preimage_ofLp_ball_subset_ball xE ρ
    simp only [Fintype.card_fin] at hsub
    exact hsub hy
  have him_vol : volume (e '' ball x ρ) = volume (ball x ρ) := by
    rw [← hmp.map_eq, Measure.map_apply e.measurable
      (e.measurableEmbedding.measurableSet_image.mpr measurableSet_ball), e.preimage_image]
  change ⨍⁻ y in ball x ρ, u (e y) ∂volume ≤ _
  rw [setLAverage_eq, him_vol.symm, hmp.setLIntegral_comp_emb e.measurableEmbedding,
    ← setLAverage_eq]
  refine (setLAverage_le_div_mul_setLAverage_of_subset hsub_im measure_ball_lt_top.ne).trans
    (mul_le_mul_left ?_ _)
  have hvolR : volume (ball xE ρ) =
      ENNReal.ofReal (ρ ^ d) * volume (ball (0 : EuclideanSpace ℝ (Fin d)) 1) := by
    simpa only [finrank_euclideanSpace_fin] using Measure.addHaar_ball_of_pos volume xE hρ
  have hpre_ge : volume (ball xE ρ) ≤ volume (e '' ball x ρ) := by
    rw [him_vol, ← (PiLp.volume_preserving_ofLp (Fin d)).measure_preimage
      measurableSet_ball.nullMeasurableSet]
    exact measure_mono (PiLp.ball_subset_preimage_ofLp_ball xE ρ)
  refine (ENNReal.div_le_div_left hpre_ge _).trans_eq ?_
  rw [Measure.addHaar_ball_of_pos volume xE hRE, finrank_euclideanSpace_fin,
    show RE ^ d = Real.sqrt d ^ d * ρ ^ d by dsimp [RE]; exact mul_pow _ _ _,
    ENNReal.ofReal_mul (pow_nonneg hs_pos.le _), mul_assoc, ← hvolR,
    ENNReal.mul_div_cancel_right (measure_ball_pos volume xE hρ).ne' measure_ball_lt_top.ne]

private lemma isMuckenhouptInfty_comp_toLp {d : ℕ} [NeZero d]
    {w : EuclideanSpace ℝ (Fin d) → ℝ≥0∞}
    (hw : IsMuckenhouptInfty (volume : Measure (EuclideanSpace ℝ (Fin d))) w) :
    IsMuckenhouptInfty (volume : Measure (Fin d → ℝ)) (w ∘ WithLp.toLp 2) := by
  obtain ⟨p, hp, hAp⟩ := isMuckenhouptInfty_iff.mp hw
  obtain ⟨hw_meas, hw_ae, hw_const⟩ := isMuckenhouptWeight_iff.mp hAp
  have hmp : MeasurePreserving (MeasurableEquiv.toLp 2 (Fin d → ℝ)) volume volume :=
    PiLp.volume_preserving_toLp (Fin d)
  refine isMuckenhouptInfty_iff.mpr ⟨p, hp, isMuckenhouptWeight_iff.mpr
    ⟨hw_meas.comp_quasiMeasurePreserving hmp.quasiMeasurePreserving,
      hmp.quasiMeasurePreserving.ae hw_ae, ?_⟩⟩
  set C_d : ℝ≥0∞ := ENNReal.ofReal (Real.sqrt d ^ d)
  refine (muckenhouptConst_le_iff.mpr fun x ρ hρ ↦ ?_).trans_lt
    (ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg (zero_lt_one.trans hp).le
      ENNReal.ofReal_ne_top) hw_const) (b := C_d ^ p * muckenhouptConst volume p w)
  have hs_pos : 0 < Real.sqrt (d : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (NeZero.pos d))
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hCd : C_d * C_d ^ (p - 1) = C_d ^ p := by
    have h1 := (ENNReal.rpow_add 1 (p - 1)
      (ENNReal.ofReal_pos.mpr (by positivity)).ne' ENNReal.ofReal_ne_top (x := C_d)).symm
    rwa [ENNReal.rpow_one, add_sub_cancel] at h1
  refine (mul_le_mul (setLAverage_comp_toLp_ball_le w x hρ)
    (ENNReal.rpow_le_rpow (setLAverage_comp_toLp_ball_le (fun z ↦ w z ^ (-(1 / (p - 1)))) x hρ)
      hp1.le) zero_le zero_le).trans ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ hp1.le]
  calc (C_d * ⨍⁻ z in ball (WithLp.toLp 2 x) (Real.sqrt d * ρ), w z ∂volume) *
        (C_d ^ (p - 1) *
          (⨍⁻ z in ball (WithLp.toLp 2 x) (Real.sqrt d * ρ), w z ^ (-(1 / (p - 1))) ∂volume) ^
            (p - 1))
    _ = (C_d * C_d ^ (p - 1)) *
          ((⨍⁻ z in ball (WithLp.toLp 2 x) (Real.sqrt d * ρ), w z ∂volume) *
            (⨍⁻ z in ball (WithLp.toLp 2 x) (Real.sqrt d * ρ), w z ^ (-(1 / (p - 1))) ∂volume) ^
              (p - 1)) := by ring
    _ ≤ C_d ^ p * muckenhouptConst volume p w := by
        rw [hCd]
        exact mul_le_mul_right
          (mul_rpow_setLAverage_le_muckenhouptConst volume p w
            (WithLp.toLp 2 x) (mul_pos hs_pos hρ))
          _

private lemma sharpMaximalFunction_comp_toLp_le {d : ℕ} [NeZero d]
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : AEStronglyMeasurable g volume) (x : Fin d → ℝ) :
    sharpMaximalFunction volume (g ∘ WithLp.toLp 2) x ≤
      2 * ENNReal.ofReal (Real.sqrt d ^ d) * sharpMaximalFunction volume g (WithLp.toLp 2 x) := by
  have : Nonempty (Fin d) := ⟨⟨0, NeZero.pos d⟩⟩
  have hmp : MeasurePreserving (MeasurableEquiv.toLp 2 (Fin d → ℝ)) volume volume :=
    PiLp.volume_preserving_toLp (Fin d)
  refine sharpMaximalFunction_le fun c ρ hx ↦ ?_
  have hρ : 0 < ρ := pos_of_mem_ball hx
  have hB_top : volume (ball c ρ) ≠ ∞ := by
    rw [Real.volume_pi_ball _ hρ]; exact ENNReal.ofReal_ne_top
  let RE : ℝ := Real.sqrt d * ρ
  let avgE : ℝ := ⨍ z in ball (WithLp.toLp 2 c) RE, g z ∂volume
  have hxE : WithLp.toLp 2 x ∈ ball (WithLp.toLp 2 c) RE := by
    simpa only [Fintype.card_fin, RE] using
      PiLp.preimage_ofLp_ball_subset_ball (WithLp.toLp 2 c) ρ hx
  have hosc2 : ⨍⁻ y in ball c ρ, ‖(g ∘ WithLp.toLp 2) y -
      ⨍ z in ball c ρ, (g ∘ WithLp.toLp 2) z ∂volume‖ₑ ∂volume ≤
      2 * ⨍⁻ y in ball c ρ, ‖(g ∘ WithLp.toLp 2) y - avgE‖ₑ ∂volume := by
    by_cases hint : IntegrableOn (g ∘ WithLp.toLp 2) (ball c ρ) volume
    · exact setLAverage_enorm_sub_setAverage_le hint avgE
    · have htop : ⨍⁻ y in ball c ρ, ‖(g ∘ WithLp.toLp 2) y -
          ⨍ z in ball c ρ, (g ∘ WithLp.toLp 2) z ∂volume‖ₑ ∂volume = ∞ :=
        setLAverage_enorm_sub_const_eq_top (hg.comp_measurePreserving hmp).restrict hB_top hint _
      have htop2 : ⨍⁻ y in ball c ρ, ‖(g ∘ WithLp.toLp 2) y - avgE‖ₑ ∂volume = ∞ :=
        setLAverage_enorm_sub_const_eq_top (hg.comp_measurePreserving hmp).restrict hB_top hint avgE
      rw [htop, htop2, ENNReal.mul_top two_ne_zero]
  refine (hosc2.trans (mul_le_mul_right
    (setLAverage_comp_toLp_ball_le (fun z ↦ ‖g z - avgE‖ₑ) c hρ) 2)).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_right (setLAverage_enorm_sub_setAverage_le_sharpMaximalFunction volume g hxE) _

/-- **Weighted Fefferman–Stein inequality for $A_\infty$ weights on $\mathbb{R}^d$ with
decoupled unweighted decay exponent**: for $d \ge 1$, $0 < p, p_0, r < \infty$, and
$w \in A_\infty(\mathrm{volume})$ on `EuclideanSpace ℝ (Fin d)`, there exists a positive constant
`C : ℝ≥0` (depending only on `d`, `p`, `p₀`, `r`, and `w`) such that for every
seminormed-group-valued function `f` with a.e.-measurable norm and
`eLpNorm (uncenteredMaximalFunctionR volume r f) (ENNReal.ofReal p₀) volume < ∞`,
`‖f‖_{L^p(w)} ≤ C ‖𝓜_r^# f‖_{L^p(w)}`. -/
theorem exists_eLpNorm_le_eLpNorm_sharpMaximalFunctionR_withDensity_of_eLpNorm_lt_top
    {d : ℕ} [NeZero d] {p p₀ r : ℝ} (hp : 0 < p) (hp₀ : 0 < p₀) (hr : 0 < r)
    {w : EuclideanSpace ℝ (Fin d) → ℝ≥0∞}
    (hw : IsMuckenhouptInfty (volume : Measure (EuclideanSpace ℝ (Fin d))) w)
    (F : Type*) [SeminormedAddCommGroup F] :
    ∃ C : ℝ≥0, 0 < C ∧ ∀ (f : EuclideanSpace ℝ (Fin d) → F),
      AEMeasurable (fun x ↦ ‖f x‖ₑ) volume →
      eLpNorm (uncenteredMaximalFunctionR volume r f) (ENNReal.ofReal p₀) volume < ∞ →
        eLpNorm (fun x ↦ ‖f x‖ₑ) (ENNReal.ofReal p) (volume.withDensity w) ≤
          (C : ℝ≥0∞) *
            eLpNorm (sharpMaximalFunctionR volume r f) (ENNReal.ofReal p)
              (volume.withDensity w) := by
  let r₀ : ℝ := min (min r 1) (min (p / 2) (p₀ / 2))
  have hr₀_pos : 0 < r₀ := by positivity
  have hr₀_le_r : r₀ ≤ r := (min_le_left _ _).trans (min_le_left _ _)
  have hr₀_le_one : r₀ ≤ 1 := (min_le_left _ _).trans (min_le_right _ _)
  let q : ℝ := p / r₀
  have hq : 1 < q := by
    have : 2 ≤ q := by
      dsimp [q]; rw [le_div_iff₀ hr₀_pos]
      linarith [(min_le_right (min r 1) (min (p / 2) (p₀ / 2))).trans
        (min_le_left (p / 2) (p₀ / 2))]
    linarith
  let q₁ : ℝ := p₀ / r₀
  have hq₁ : 1 < q₁ := by
    have : 2 ≤ q₁ := by
      dsimp [q₁]; rw [le_div_iff₀ hr₀_pos]
      linarith [(min_le_right (min r 1) (min (p / 2) (p₀ / 2))).trans
        (min_le_right (p / 2) (p₀ / 2))]
    linarith
  have hq_pos : 0 < q := zero_lt_one.trans hq
  have hq₁_pos : 0 < q₁ := zero_lt_one.trans hq₁
  obtain ⟨C_pi, hC_pi_lt, hC_pi⟩ :=
    lintegral_rpow_le_lintegral_sharpMaximalFunction_withDensity_pi (d := d) hq hq₁
      (isMuckenhouptInfty_comp_toLp hw)
  let K_tr : ℝ≥0∞ := 2 * ENNReal.ofReal (Real.sqrt d ^ d)
  have hK_tr_lt : K_tr < ∞ := ENNReal.mul_lt_top ENNReal.ofNat_lt_top ENNReal.ofReal_lt_top
  let C_tot : ℝ≥0∞ := (C_pi * (2 * K_tr) ^ q) ^ (1 / p) + 1
  have hC_tot_lt : C_tot < ∞ := ENNReal.add_lt_top.mpr
    ⟨ENNReal.rpow_lt_top_of_nonneg (by positivity)
      (ENNReal.mul_ne_top hC_pi_lt.ne (ENNReal.rpow_ne_top_of_nonneg hq_pos.le
        (ENNReal.mul_ne_top ENNReal.ofNat_ne_top hK_tr_lt.ne))), ENNReal.one_lt_top⟩
  let C : ℝ≥0 := C_tot.toNNReal
  refine ⟨C, ENNReal.toNNReal_pos (by dsimp [C_tot]; simp) hC_tot_lt.ne, fun f hfm hMr_lp ↦ ?_⟩
  have hp0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp).ne'
  have hp₀0 : ENNReal.ofReal p₀ ≠ 0 := (ENNReal.ofReal_pos.mpr hp₀).ne'
  have hMr_lint_lt : ∫⁻ x, uncenteredMaximalFunctionR volume r f x ^ p₀ ∂volume < ∞ := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp₀0 ENNReal.ofReal_ne_top
      (measurable_uncenteredMaximalFunctionR volume r f).aestronglyMeasurable,
      ENNReal.toReal_ofReal hp₀.le] at hMr_lp
    simp only [eNorm_eq_self] at hMr_lp
    by_contra hge; rw [not_lt, top_le_iff] at hge
    rw [hge, ENNReal.top_rpow_of_pos (by positivity)] at hMr_lp; exact lt_irrefl ∞ hMr_lp
  have hae_le := ae_enorm_le_uncenteredMaximalFunctionR hr hfm <| by
    filter_upwards [ae_lt_top ((measurable_uncenteredMaximalFunctionR volume r f).pow_const p₀)
      hMr_lint_lt.ne] with x (hx : uncenteredMaximalFunctionR volume r f x ^ p₀ < ∞)
    by_contra hge; rw [not_lt, top_le_iff] at hge
    rw [hge, ENNReal.top_rpow_of_pos hp₀] at hx; exact lt_irrefl ∞ hx
  let g : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ ‖f x‖ ^ r₀
  have hg_nn : ∀ x, 0 ≤ g x := fun x ↦ Real.rpow_nonneg (norm_nonneg _) _
  have hg_enorm : ∀ x, ‖g x‖ₑ = ‖f x‖ₑ ^ r₀ := fun x ↦ by
    rw [Real.eNorm_of_nonneg (hg_nn x), ← ofReal_norm,
      ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hr₀_pos.le]
  have hg_aesm : AEStronglyMeasurable g volume := by
    have heq : g = fun x ↦ (‖f x‖ₑ.toReal) ^ r₀ := by ext x; simp [g]
    exact (heq ▸ hfm.ennreal_toReal.pow_const r₀).aestronglyMeasurable
  let e := MeasurableEquiv.toLp 2 (Fin d → ℝ)
  have hmp : MeasurePreserving e volume volume := PiLp.volume_preserving_toLp (Fin d)
  have hg_lp_E : MemLp g (ENNReal.ofReal q₁) volume := by
    rw [memLp_iff, eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hq₁_pos).ne'
      ENNReal.ofReal_ne_top hg_aesm, ENNReal.toReal_ofReal hq₁_pos.le]
    refine ENNReal.rpow_lt_top_of_nonneg (by positivity) (lt_of_le_of_lt (lintegral_mono_ae
      (hae_le.mono fun x hx ↦ ?_)) hMr_lint_lt).ne
    rw [hg_enorm, ← ENNReal.rpow_mul, show r₀ * q₁ = p₀ by exact mul_div_cancel₀ p₀ hr₀_pos.ne']
    exact ENNReal.rpow_le_rpow hx hp₀.le
  let νE := (volume : Measure (EuclideanSpace ℝ (Fin d))).withDensity w
  let νPi := (volume : Measure (Fin d → ℝ)).withDensity (w ∘ e)
  have hmap_ν : νPi.map e = νE := by
    have h := e.map_withDensity volume (w ∘ e); rw [hmp.map_eq] at h; exact h.trans (by congr 1)
  have hlhs_eq : ∫⁻ z, ‖f z‖ₑ ^ p ∂νE = ∫⁻ x, ‖(g ∘ e) x‖ₑ ^ q ∂νPi := by
    rw [← hmap_ν, e.measurableEmbedding.lintegral_map]
    exact lintegral_congr fun x ↦ by
      dsimp [Function.comp_apply]; rw [hg_enorm, ← ENNReal.rpow_mul, mul_div_cancel₀ p hr₀_pos.ne']
  have hrhs_le : ∫⁻ x, sharpMaximalFunction volume (g ∘ e) x ^ q ∂νPi ≤
      (2 * K_tr) ^ q * ∫⁻ z, sharpMaximalFunctionR volume r f z ^ p ∂νE := by
    rw [← hmap_ν, e.measurableEmbedding.lintegral_map, ← lintegral_const_mul' _ _
      (ENNReal.rpow_ne_top_of_nonneg hq_pos.le
        (ENNReal.mul_ne_top ENNReal.ofNat_ne_top hK_tr_lt.ne))]
    refine lintegral_mono fun x ↦ ?_
    have h1 :
        sharpMaximalFunction volume (g ∘ e) x ≤ 2 * K_tr * sharpMaximalFunctionR volume 1 g (e x) :=
      (sharpMaximalFunction_comp_toLp_le hg_aesm x).trans
        ((mul_le_mul_right (sharpMaximalFunction_le_two_mul_sharpMaximalFunctionR_one hg_aesm (e x))
          _).trans_eq (by ring))
    have h2 := (rpow_sharpMaximalFunctionR_one_rpow_le volume hr₀_pos hr₀_le_one f (e x)).trans
      (sharpMaximalFunctionR_mono_exp volume hr₀_pos hr₀_le_r f (e x))
    have h1q := ENNReal.rpow_le_rpow h1 hq_pos.le
    rw [ENNReal.mul_rpow_of_nonneg _ _ hq_pos.le] at h1q
    refine h1q.trans (mul_le_mul_right ?_ _)
    calc sharpMaximalFunctionR volume 1 g (e x) ^ q
      _ = (sharpMaximalFunctionR volume 1 (fun y ↦ ‖f y‖ ^ r₀) (e x) ^ r₀⁻¹) ^ p := by
          dsimp [g]; rw [← ENNReal.rpow_mul, inv_mul_eq_div]
      _ ≤ sharpMaximalFunctionR volume r f (e x) ^ p := ENNReal.rpow_le_rpow h2 hp.le
  have hmain_lint : ∫⁻ z, ‖f z‖ₑ ^ p ∂νE ≤
      (C_pi * (2 * K_tr) ^ q) * ∫⁻ z, sharpMaximalFunctionR volume r f z ^ p ∂νE := by
    rw [hlhs_eq]
    exact (hC_pi (fun x ↦ hg_nn (e x)) (hg_lp_E.comp_measurePreserving hmp)).trans
      ((mul_le_mul_right hrhs_le _).trans_eq (by ring))
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 ENNReal.ofReal_ne_top
      (hfm.mono_ac (withDensity_absolutelyContinuous _ _)).aestronglyMeasurable,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 ENNReal.ofReal_ne_top
      (measurable_sharpMaximalFunctionR volume r f).aestronglyMeasurable,
    ENNReal.toReal_ofReal hp.le]
  simp only [eNorm_eq_self]
  refine (ENNReal.rpow_le_rpow hmain_lint (by positivity)).trans ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity)]
  exact mul_le_mul_left (by rw [ENNReal.coe_toNNReal hC_tot_lt.ne]; exact le_self_add) _

/-- **Weighted Fefferman–Stein inequality for $A_\infty$ weights on $\mathbb{R}^d$**:
for $d \ge 1$, $0 < p < \infty$, $0 < r < \infty$, and $w \in A_\infty(\mathrm{volume})$ on
`EuclideanSpace ℝ (Fin d)`, there exists a positive constant `C : ℝ≥0` (depending only on `d`, `p`,
`r`, and `w`) such that for every seminormed-group-valued function `f` with a.e.-measurable norm and
`eLpNorm (uncenteredMaximalFunctionR volume r f) (ENNReal.ofReal p) volume < ∞`,
`‖f‖_{L^p(w)} ≤ C ‖𝓜_r^# f‖_{L^p(w)}`. -/
theorem exists_eLpNorm_le_eLpNorm_sharpMaximalFunctionR_withDensity {d : ℕ} [NeZero d]
    {p r : ℝ} (hp : 0 < p) (hr : 0 < r)
    {w : EuclideanSpace ℝ (Fin d) → ℝ≥0∞}
    (hw : IsMuckenhouptInfty (volume : Measure (EuclideanSpace ℝ (Fin d))) w)
    (F : Type*) [SeminormedAddCommGroup F] :
    ∃ C : ℝ≥0, 0 < C ∧ ∀ (f : EuclideanSpace ℝ (Fin d) → F),
      AEMeasurable (fun x ↦ ‖f x‖ₑ) volume →
      eLpNorm (uncenteredMaximalFunctionR volume r f) (ENNReal.ofReal p) volume < ∞ →
        eLpNorm (fun x ↦ ‖f x‖ₑ) (ENNReal.ofReal p) (volume.withDensity w) ≤
          (C : ℝ≥0∞) *
            eLpNorm (sharpMaximalFunctionR volume r f) (ENNReal.ofReal p)
              (volume.withDensity w) :=
  exists_eLpNorm_le_eLpNorm_sharpMaximalFunctionR_withDensity_of_eLpNorm_lt_top hp hp hr hw F

/-- **Weighted Fefferman–Stein inequality for the cube $r$-sharp maximal function** on
`EuclideanSpace ℝ (Fin d)` ($d \ge 1$, $0 < p, r < \infty$, $w \in A_\infty(\mathrm{volume})$). -/
theorem exists_eLpNorm_le_eLpNorm_sharpCubeMaximalFunctionR_withDensity {d : ℕ} [NeZero d]
    {p r : ℝ} (hp : 0 < p) (hr : 0 < r)
    {w : EuclideanSpace ℝ (Fin d) → ℝ≥0∞}
    (hw : IsMuckenhouptInfty (volume : Measure (EuclideanSpace ℝ (Fin d))) w)
    (F : Type*) [SeminormedAddCommGroup F] :
    ∃ C : ℝ≥0, 0 < C ∧ ∀ (f : EuclideanSpace ℝ (Fin d) → F),
      AEMeasurable (fun x ↦ ‖f x‖ₑ) volume →
      eLpNorm (uncenteredMaximalFunctionR volume r f) (ENNReal.ofReal p) volume < ∞ →
        eLpNorm (fun x ↦ ‖f x‖ₑ) (ENNReal.ofReal p) (volume.withDensity w) ≤
          (C : ℝ≥0∞) *
            eLpNorm (sharpCubeMaximalFunctionR volume r f) (ENNReal.ofReal p)
              (volume.withDensity w) := by
  obtain ⟨C₀, hC₀_pos, hC₀⟩ :=
    exists_eLpNorm_le_eLpNorm_sharpMaximalFunctionR_withDensity hp hr hw F
  let K_cube : ℝ≥0 := Real.toNNReal (((Real.sqrt d + 1) ^ d) ^ r⁻¹) + 1
  have hp0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp).ne'
  refine ⟨C₀ * K_cube, mul_pos hC₀_pos (add_pos_of_nonneg_of_pos zero_le one_pos),
    fun f hfm hMr ↦ (hC₀ f hfm hMr).trans ?_⟩
  rw [ENNReal.coe_mul, mul_assoc]; refine mul_le_mul_right ?_ _
  have hK_ge : ENNReal.ofReal ((Real.sqrt d + 1) ^ d) ^ r⁻¹ ≤ (K_cube : ℝ≥0∞) := by
    rw [ENNReal.ofReal_rpow_of_pos (by positivity)]
    exact (ENNReal.ofReal_le_coe.mpr (le_max_left _ 0)).trans (ENNReal.coe_le_coe.mpr le_self_add)
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 ENNReal.ofReal_ne_top
      (measurable_sharpMaximalFunctionR volume r f).aestronglyMeasurable,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 ENNReal.ofReal_ne_top
      (measurable_sharpCubeMaximalFunctionR volume r f).aestronglyMeasurable,
    ENNReal.toReal_ofReal hp.le]
  simp only [eNorm_eq_self]
  have hpt : ∀ x, sharpMaximalFunctionR volume r f x ^ p ≤
      ((K_cube : ℝ≥0∞) * sharpCubeMaximalFunctionR volume r f x) ^ p := fun x ↦
    ENNReal.rpow_le_rpow
      ((sharpMaximalFunctionR_le_mul_cubeSharpMaximal volume hr f x).trans
        (mul_le_mul_left hK_ge _)) hp.le
  have hlint : ∫⁻ x, sharpMaximalFunctionR volume r f x ^ p ∂(volume.withDensity w) ≤
      (K_cube : ℝ≥0∞) ^ p *
        ∫⁻ x, sharpCubeMaximalFunctionR volume r f x ^ p ∂(volume.withDensity w) := by
    refine (lintegral_mono hpt).trans_eq ?_
    simp_rw [ENNReal.mul_rpow_of_nonneg _ _ hp.le]
    exact lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hp.le ENNReal.coe_ne_top)
  refine (ENNReal.rpow_le_rpow hlint (by positivity)).trans_eq ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
    mul_one_div_cancel hp.ne', ENNReal.rpow_one]

/-- Hypothesis-sharpness witness: without the size decay hypothesis
`eLpNorm (uncenteredMaximalFunctionR volume r f) (ENNReal.ofReal p) volume < ∞`, the nonzero
constant function `f = 1` on `EuclideanSpace ℝ (Fin d)` (`d ≥ 1`) has `𝓜_r^# f = 0` while
`‖f‖_{L^p(w)} > 0` for every $A_\infty$ weight `w`. -/
theorem not_eLpNorm_le_sharpMaximalFunctionR_of_const {d : ℕ}
    {p r : ℝ} (hp : 0 < p) (hr : 0 < r)
    {w : EuclideanSpace ℝ (Fin d) → ℝ≥0∞}
    (hw : IsMuckenhouptInfty (volume : Measure (EuclideanSpace ℝ (Fin d))) w) (C : ℝ≥0) :
    ¬ eLpNorm (fun _ : EuclideanSpace ℝ (Fin d) ↦ (1 : ℝ≥0∞)) (ENNReal.ofReal p)
        (volume.withDensity w) ≤
      (C : ℝ≥0∞) *
        eLpNorm (sharpMaximalFunctionR volume r (fun _ : EuclideanSpace ℝ (Fin d) ↦ (1 : ℝ)))
          (ENNReal.ofReal p) (volume.withDensity w) := by
  rw [sharpMaximalFunctionR_const volume hr (1 : ℝ), eLpNorm_zero, mul_zero, not_le]
  obtain ⟨_, _, hAp⟩ := isMuckenhouptInfty_iff.mp hw
  have hνB : 0 < (volume.withDensity w) (ball (0 : EuclideanSpace ℝ (Fin d)) 1) :=
    hAp.withDensity_ball_pos (measure_ball_pos volume 0 one_pos)
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top
      aestronglyMeasurable_const, ENNReal.toReal_ofReal hp.le]
  simp only [eNorm_eq_self, ENNReal.one_rpow, lintegral_const, one_mul]
  exact ENNReal.rpow_pos_of_nonneg (hνB.trans_le (measure_mono (subset_univ _))) (by positivity)

end WeightedFeffermanSteinEuclidean

end TauCeti

end
