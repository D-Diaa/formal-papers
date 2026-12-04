module

public import TauCeti.Analysis.Normed.Module.DiamFrontier
import Mathlib.Analysis.Normed.Module.Convex

/-!
# Radial Annulus Lipschitz Interpolation and Bounded-Set Frontiers

This module constructs an explicit radial interpolation `annulusInterp a b f₁ f₂` between two
maps `f₁, f₂ : X → Z` across an annulus `a < ‖x‖ < b` (`0 < a < b`) in real seminormed spaces,
establishes quantitative Lipschitz and uniform deviation bounds, provides canonical specializations
interpolating between `0` and `id`, and records boundary nonemptiness for bounded nonempty subsets
of nontrivial real normed spaces.

## Main declarations

- `annulusInterp`: explicit radial interpolation between two maps across `a < ‖x‖ < b`, with API
  `annulusInterp_def`, `annulusInterp_of_norm_le`, `annulusInterp_of_le_norm`,
  `annulusInterp_of_mem_annulus`, `annulusInterp_of_le_norm_le`, `annulusInterp_zero`, and
  `continuous_annulusInterp`.
- `lipschitzWith_annulusInterp`, `lipschitzWith_annulusInterp_of_add_le_one`: quantitative global
  Lipschitz bounds on real seminormed spaces.
- `norm_annulusInterp_sub_le`, `norm_annulusInterp_le`: uniform deviation bounds when `f₁ = 0` or
  `f₂ = 0`.
- `exists_annulusInterp`: bundled existence theorem matching all five properties of radial annulus
  Lipschitz interpolation.
- `annulusZeroToId`, `annulusIdToZero`: canonical specializations interpolating between `0` and
  `id`, with evaluation, continuity, Lipschitz, and uniform deviation APIs.
- `Bornology.IsBounded.nonempty_frontier`: every nonempty bounded subset of a nontrivial real
  normed space has nonempty frontier, via `TauCeti.exists_mem_frontier_dist_le`.
- `frontier_univ_fin_zero_eq_empty`, `annulusZeroToId_one_two_witness`,
  `annulusIdToZero_one_two_witness`: sharpness and evaluation witnesses on `Fin 0 → ℝ` and `ℝ`.
-/

@[expose] public section

open scoped NNReal

section Definition

variable {X Z : Type*} [SeminormedAddCommGroup X] [SeminormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- Radial interpolation between `f₁` (on `‖x‖ ≤ a`) and `f₂` (on `b ≤ ‖x‖`) across the annulus
`a < ‖x‖ < b`. For `a < ‖x‖ < b`, the value is
`((b - ‖x‖) / (b - a)) • f₁ x + ((b * (‖x‖ - a)) / (‖x‖ * (b - a))) • f₂ x`. -/
noncomputable def annulusInterp (a b : ℝ) (f₁ f₂ : X → Z) (x : X) : Z :=
  if ‖x‖ ≤ a then f₁ x
  else if ‖x‖ < b then
    ((b - ‖x‖) / (b - a)) • f₁ x + ((b * (‖x‖ - a)) / (‖x‖ * (b - a))) • f₂ x
  else f₂ x

theorem annulusInterp_def (a b : ℝ) (f₁ f₂ : X → Z) (x : X) :
    annulusInterp a b f₁ f₂ x =
      if ‖x‖ ≤ a then f₁ x
      else if ‖x‖ < b then
        ((b - ‖x‖) / (b - a)) • f₁ x + ((b * (‖x‖ - a)) / (‖x‖ * (b - a))) • f₂ x
      else f₂ x :=
  rfl

theorem annulusInterp_of_norm_le {a b : ℝ} {f₁ f₂ : X → Z} {x : X} (hx : ‖x‖ ≤ a) :
    annulusInterp a b f₁ f₂ x = f₁ x := by
  simp only [annulusInterp_def, hx, ↓reduceIte]

theorem annulusInterp_of_le_norm {a b : ℝ} {f₁ f₂ : X → Z} {x : X} (hab : a < b) (hx : b ≤ ‖x‖) :
    annulusInterp a b f₁ f₂ x = f₂ x := by
  have h1 : ¬‖x‖ ≤ a := not_le.mpr (lt_of_lt_of_le hab hx)
  have h2 : ¬‖x‖ < b := not_lt.mpr hx
  simp only [annulusInterp_def, h1, h2, ↓reduceIte]

theorem annulusInterp_of_mem_annulus {a b : ℝ} {f₁ f₂ : X → Z} {x : X}
    (ha : a < ‖x‖) (hb : ‖x‖ < b) :
    annulusInterp a b f₁ f₂ x =
      ((b - ‖x‖) / (b - a)) • f₁ x + ((b * (‖x‖ - a)) / (‖x‖ * (b - a))) • f₂ x := by
  have h1 : ¬‖x‖ ≤ a := not_le.mpr ha
  simp only [annulusInterp_def, h1, hb, ↓reduceIte]

/-- On the entire closed annulus `a ≤ ‖x‖ ≤ b` (for `0 < a < b`), `annulusInterp a b f₁ f₂`
agrees with the explicit radial blending formula. -/
theorem annulusInterp_of_le_norm_le {a b : ℝ} {f₁ f₂ : X → Z} {x : X}
    (ha0 : 0 < a) (hab : a < b) (ha : a ≤ ‖x‖) (hb : ‖x‖ ≤ b) :
    annulusInterp a b f₁ f₂ x =
      ((b - ‖x‖) / (b - a)) • f₁ x + ((b * (‖x‖ - a)) / (‖x‖ * (b - a))) • f₂ x := by
  have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.ne'
  rcases eq_or_lt_of_le ha with hxa | hxa
  · rw [annulusInterp_of_norm_le hxa.ge, ← hxa]; simp [div_self hba]
  · rcases eq_or_lt_of_le hb with hxb | hxb
    · rw [annulusInterp_of_le_norm hab hxb.ge, hxb]
      have hcoef : b * (b - a) / (b * (b - a)) = 1 :=
        div_self (mul_ne_zero (lt_trans ha0 hab).ne' hba)
      simp [hcoef]
    · exact annulusInterp_of_mem_annulus hxa hxb

@[simp]
theorem annulusInterp_zero {a b : ℝ} {f₁ f₂ : X → Z} (ha : 0 ≤ a) :
    annulusInterp a b f₁ f₂ 0 = f₁ 0 :=
  annulusInterp_of_norm_le (by simpa using ha)

/-- If `0 < a < b` and `f₁, f₂ : X → Z` are continuous, then `annulusInterp a b f₁ f₂` is
continuous on `X`. -/
theorem continuous_annulusInterp {a b : ℝ} {f₁ f₂ : X → Z} (ha : 0 < a) (hab : a < b)
    (hf₁ : Continuous f₁) (hf₂ : Continuous f₂) :
    Continuous (annulusInterp a b f₁ f₂) := by
  let mid : X → Z := fun x ↦
    ((b - ‖x‖) / (b - a)) • f₁ x + ((b * (‖x‖ - a)) / (max a ‖x‖ * (b - a))) • f₂ x
  have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.ne'
  have hmid_cont : Continuous mid := by
    have hden : ∀ x : X, max a ‖x‖ * (b - a) ≠ 0 := fun x ↦
      mul_ne_zero (lt_of_lt_of_le ha (le_max_left a ‖x‖)).ne' hba
    fun_prop (disch := exact hden)
  have hmid_b : ∀ x : X, ‖x‖ = b → mid x = f₂ x := fun x hx ↦ by
    have hmax : max a b = b := max_eq_right hab.le
    have hcoef : b * (b - a) / (b * (b - a)) = 1 :=
      div_self (mul_ne_zero (lt_trans ha hab).ne' hba)
    simp [mid, hx, hmax, hcoef]
  have houter_cont : Continuous (fun x : X ↦
      if ‖x‖ ≤ a then f₁ x else if ‖x‖ ≤ b then mid x else f₂ x) :=
    hf₁.if_le (hmid_cont.if_le hf₂ continuous_norm continuous_const hmid_b)
      continuous_norm continuous_const fun x hx ↦ by simp [mid, hx, hab.le, div_self hba]
  refine houter_cont.congr fun x ↦ ?_
  by_cases hxa : ‖x‖ ≤ a
  · simp [annulusInterp_of_norm_le hxa, hxa]
  · push Not at hxa
    by_cases hxb : ‖x‖ < b
    · simp [annulusInterp_of_mem_annulus hxa hxb, mid, max_eq_right hxa.le, not_le.mpr hxa, hxb.le]
    · push Not at hxb
      rcases eq_or_lt_of_le hxb with hxb_eq | hxb_lt
      · simp [annulusInterp_of_le_norm hab hxb, not_le.mpr hxa, hxb_eq.ge, hmid_b x hxb_eq.symm]
      · simp [annulusInterp_of_le_norm hab hxb, not_le.mpr hxa, not_le.mpr hxb_lt]

end Definition

section Estimates

private lemma dist_le_mul_of_norm_split {X Z : Type*} [SeminormedAddCommGroup X]
    [NormedSpace ℝ X] [PseudoMetricSpace Z] {g : X → Z} {r C : ℝ} {S : Set X}
    (hS : Convex ℝ S)
    (hle : ∀ x ∈ S, ∀ y ∈ S, ‖x‖ ≤ r → ‖y‖ ≤ r → dist (g x) (g y) ≤ C * dist x y)
    (hge : ∀ x ∈ S, ∀ y ∈ S, r ≤ ‖x‖ → r ≤ ‖y‖ → dist (g x) (g y) ≤ C * dist x y)
    {x y : X} (hx : x ∈ S) (hy : y ∈ S) :
    dist (g x) (g y) ≤ C * dist x y := by
  suffices hmain : ∀ u ∈ S, ∀ v ∈ S, ‖u‖ ≤ ‖v‖ → dist (g u) (g v) ≤ C * dist u v by
    rcases le_total ‖x‖ ‖y‖ with hxy | hyx
    · exact hmain x hx y hy hxy
    · rw [dist_comm (g x), dist_comm x]; exact hmain y hy x hx hyx
  intro u hu v hv huv
  by_cases hvr : ‖v‖ ≤ r
  · exact hle u hu v hv (le_trans huv hvr) hvr
  by_cases hur : r ≤ ‖u‖
  · exact hge u hu v hv hur (le_trans hur huv)
  push Not at hvr hur
  let γ : ℝ → X := fun t ↦ (1 - t) • u + t • v
  have hγ_cont : ContinuousOn (fun t ↦ ‖γ t‖) (Set.Icc (0 : ℝ) 1) :=
    (show Continuous (fun t : ℝ ↦ ‖γ t‖) by fun_prop).continuousOn
  have hr_mem : r ∈ Set.Icc ‖γ 0‖ ‖γ 1‖ := ⟨by simp [γ, hur.le], by simp [γ, hvr.le]⟩
  obtain ⟨t, ht, hγt⟩ := intermediate_value_Icc zero_le_one hγ_cont hr_mem
  have hγt_mem : γ t ∈ S := hS hu hv (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
  have hdu : dist u (γ t) = t * dist u v := by
    have hsub : u - γ t = t • (u - v) := by simp only [γ, sub_smul, one_smul, smul_sub]; abel
    rw [dist_eq_norm, hsub, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1, ← dist_eq_norm]
  have hdv : dist (γ t) v = (1 - t) * dist u v := by
    have hsub : γ t - v = (1 - t) • (u - v) := by simp only [γ, sub_smul, one_smul, smul_sub]; abel
    rw [dist_eq_norm, hsub, norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr ht.2),
      ← dist_eq_norm]
  calc dist (g u) (g v)
      ≤ dist (g u) (g (γ t)) + dist (g (γ t)) (g v) := dist_triangle _ _ _
    _ ≤ C * dist u (γ t) + C * dist (γ t) v :=
        add_le_add (hle u hu (γ t) hγt_mem hur.le hγt.le) (hge (γ t) hγt_mem v hv hγt.ge hvr.le)
    _ = C * (dist u (γ t) + dist (γ t) v) := by ring
    _ = C * dist u v := by rw [hdu, hdv]; ring

private lemma norm_le_mul_of_lipschitzWith {X Z : Type*} [SeminormedAddCommGroup X]
    [SeminormedAddCommGroup Z] {K : ℝ≥0} {f : X → Z} (hf : LipschitzWith K f) (hf0 : f 0 = 0)
    (x : X) : ‖f x‖ ≤ (K : ℝ) * ‖x‖ := by
  simpa [dist_eq_norm, hf0] using hf.dist_le_mul x 0

private lemma norm_smul_sub_smul_le_of_lipschitzWith {X Z : Type*} [SeminormedAddCommGroup X]
    [SeminormedAddCommGroup Z] [NormedSpace ℝ Z] {c₁ c₂ M : ℝ} {K : ℝ≥0} {f : X → Z} {x y : X}
    (hc₂ : 0 ≤ c₂) (hM : 0 ≤ M) (hd : |c₂ - c₁| ≤ M * ‖y - x‖)
    (hf : LipschitzWith K f) (hf0 : f 0 = 0) :
    ‖c₂ • f y - c₁ • f x‖ ≤ (c₂ + M * ‖x‖) * (K : ℝ) * ‖y - x‖ := by
  have h : c₂ • f y - c₁ • f x = c₂ • (f y - f x) + (c₂ - c₁) • f x := by
    rw [smul_sub, sub_smul]; abel
  calc ‖c₂ • f y - c₁ • f x‖
      ≤ ‖c₂ • (f y - f x)‖ + ‖(c₂ - c₁) • f x‖ := h ▸ norm_add_le _ _
    _ = c₂ * ‖f y - f x‖ + |c₂ - c₁| * ‖f x‖ := by
        simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg hc₂]
    _ ≤ c₂ * ((K : ℝ) * ‖y - x‖) + (M * ‖y - x‖) * ((K : ℝ) * ‖x‖) :=
        add_le_add
          (mul_le_mul_of_nonneg_left (by simpa [dist_eq_norm] using hf.dist_le_mul y x) hc₂)
          (mul_le_mul hd (norm_le_mul_of_lipschitzWith hf hf0 x) (norm_nonneg _)
            (mul_nonneg hM (norm_nonneg _)))
    _ = (c₂ + M * ‖x‖) * (K : ℝ) * ‖y - x‖ := by ring

private lemma annulusInterp_dist_le_on_annulus {X Z : Type*} [SeminormedAddCommGroup X]
    [SeminormedAddCommGroup Z] [NormedSpace ℝ Z] {a b : ℝ} {K₁ K₂ : ℝ≥0} {f₁ f₂ : X → Z}
    (ha : 0 < a) (hab : a < b) (hf₁ : LipschitzWith K₁ f₁) (hf₂ : LipschitzWith K₂ f₂)
    (hf₁0 : f₁ 0 = 0) (hf₂0 : f₂ 0 = 0) {x y : X}
    (hax : a ≤ ‖x‖) (hxy : ‖x‖ ≤ ‖y‖) (hyb : ‖y‖ ≤ b) :
    dist (annulusInterp a b f₁ f₂ y) (annulusInterp a b f₁ f₂ x) ≤
      (((K₁ : ℝ) + (K₂ : ℝ)) * (1 + a / (b - a))) * dist y x := by
  have hba : 0 < b - a := sub_pos.mpr hab
  have hx0 : 0 < ‖x‖ := lt_of_lt_of_le ha hax
  have hy0 : 0 < ‖y‖ := lt_of_lt_of_le hx0 hxy
  have hay : a ≤ ‖y‖ := le_trans hax hxy
  have hΦx := annulusInterp_of_le_norm_le ha hab hax (le_trans hxy hyb) (f₁ := f₁) (f₂ := f₂)
  have hΦy := annulusInterp_of_le_norm_le ha hab hay hyb (f₁ := f₁) (f₂ := f₂)
  let c₁ : X → ℝ := fun z ↦ (b - ‖z‖) / (b - a)
  let c₂ : X → ℝ := fun z ↦ (b * (‖z‖ - a)) / (‖z‖ * (b - a))
  have hnorm_diff : ‖y‖ - ‖x‖ ≤ ‖y - x‖ := le_trans (le_abs_self _) (abs_norm_sub_norm_le y x)
  have h1 : ‖c₁ y • f₁ y - c₁ x • f₁ x‖ ≤ (1 + a / (b - a)) * (K₁ : ℝ) * ‖y - x‖ := by
    have hc₁_diff : |c₁ y - c₁ x| ≤ (1 / (b - a)) * ‖y - x‖ := by
      have heq : c₁ y - c₁ x = -((‖y‖ - ‖x‖) / (b - a)) := by simp only [c₁]; ring
      rw [heq, abs_neg, abs_of_nonneg (div_nonneg (sub_nonneg.mpr hxy) hba.le), one_div_mul_eq_div]
      exact div_le_div_of_nonneg_right hnorm_diff hba.le
    have hcoeff : c₁ y + (1 / (b - a)) * ‖x‖ ≤ 1 + a / (b - a) := by
      calc c₁ y + (1 / (b - a)) * ‖x‖ = (b - ‖y‖ + ‖x‖) / (b - a) := by simp only [c₁]; ring
        _ ≤ b / (b - a) := div_le_div_of_nonneg_right (by linarith) hba.le
        _ = 1 + a / (b - a) := by field_simp [hba.ne']; ring
    calc ‖c₁ y • f₁ y - c₁ x • f₁ x‖
        ≤ (c₁ y + (1 / (b - a)) * ‖x‖) * (K₁ : ℝ) * ‖y - x‖ :=
          norm_smul_sub_smul_le_of_lipschitzWith (div_nonneg (sub_nonneg.mpr hyb) hba.le)
            (div_nonneg zero_le_one hba.le) hc₁_diff hf₁ hf₁0
      _ ≤ (1 + a / (b - a)) * (K₁ : ℝ) * ‖y - x‖ := by
          gcongr
  have h2 : ‖c₂ y • f₂ y - c₂ x • f₂ x‖ ≤ (1 + a / (b - a)) * (K₂ : ℝ) * ‖y - x‖ := by
    have hab_pos : 0 ≤ a * b := mul_nonneg ha.le (lt_trans ha hab).le
    have hden_pos : 0 ≤ ‖x‖ * ‖y‖ * (b - a) := mul_nonneg (mul_nonneg hx0.le hy0.le) hba.le
    have hc₂_diff : |c₂ y - c₂ x| ≤ ((a * b) / (‖x‖ * ‖y‖ * (b - a))) * ‖y - x‖ := by
      have heq : c₂ y - c₂ x = (a * b * (‖y‖ - ‖x‖)) / (‖x‖ * ‖y‖ * (b - a)) := by
        simp only [c₂]; field_simp [hx0.ne', hy0.ne', hba.ne']; ring
      rw [heq, abs_of_nonneg (div_nonneg (mul_nonneg hab_pos (sub_nonneg.mpr hxy)) hden_pos),
        div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hnorm_diff hab_pos) hden_pos
    have hcoeff : c₂ y + (a * b) / (‖x‖ * ‖y‖ * (b - a)) * ‖x‖ = 1 + a / (b - a) := by
      simp only [c₂]; field_simp [hx0.ne', hy0.ne', hba.ne']; ring
    have hc₂y : 0 ≤ c₂ y :=
      div_nonneg (mul_nonneg (lt_trans ha hab).le (sub_nonneg.mpr hay)) (mul_nonneg hy0.le hba.le)
    simpa only [hcoeff] using norm_smul_sub_smul_le_of_lipschitzWith hc₂y
      (div_nonneg hab_pos hden_pos) hc₂_diff hf₂ hf₂0
  rw [dist_eq_norm, hΦy, hΦx, dist_eq_norm]
  have hrearr : (c₁ y • f₁ y + c₂ y • f₂ y) - (c₁ x • f₁ x + c₂ x • f₂ x) =
      (c₁ y • f₁ y - c₁ x • f₁ x) + (c₂ y • f₂ y - c₂ x • f₂ x) := by abel
  calc ‖(c₁ y • f₁ y + c₂ y • f₂ y) - (c₁ x • f₁ x + c₂ x • f₂ x)‖
      ≤ ‖c₁ y • f₁ y - c₁ x • f₁ x‖ + ‖c₂ y • f₂ y - c₂ x • f₂ x‖ := hrearr ▸ norm_add_le _ _
    _ ≤ (1 + a / (b - a)) * (K₁ : ℝ) * ‖y - x‖ + (1 + a / (b - a)) * (K₂ : ℝ) * ‖y - x‖ :=
        add_le_add h1 h2
    _ = (((K₁ : ℝ) + (K₂ : ℝ)) * (1 + a / (b - a))) * ‖y - x‖ := by ring

variable {X Z : Type*} [SeminormedAddCommGroup X] [SeminormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- Quantitative global Lipschitz bound for `annulusInterp`: if `0 < a < b` and `f₁, f₂ : X → Z`
are `K₁`- and `K₂`-Lipschitz with `f₁ 0 = 0` and `f₂ 0 = 0`, then `annulusInterp a b f₁ f₂` is
Lipschitz with constant `(K₁ + K₂) * (1 + Real.toNNReal (a / (b - a)))`. -/
theorem lipschitzWith_annulusInterp [NormedSpace ℝ X] {a b : ℝ} {K₁ K₂ : ℝ≥0} {f₁ f₂ : X → Z}
    (ha : 0 < a) (hab : a < b) (hf₁ : LipschitzWith K₁ f₁) (hf₂ : LipschitzWith K₂ f₂)
    (hf₁0 : f₁ 0 = 0) (hf₂0 : f₂ 0 = 0) :
    LipschitzWith ((K₁ + K₂) * (1 + Real.toNNReal (a / (b - a)))) (annulusInterp a b f₁ f₂) := by
  have hfrac : 0 ≤ a / (b - a) := div_nonneg ha.le (sub_pos.mpr hab).le
  set C : ℝ := ((K₁ : ℝ) + (K₂ : ℝ)) * (1 + a / (b - a))
  set Φ : X → Z := annulusInterp a b f₁ f₂
  have hK₁C : (K₁ : ℝ) ≤ C := by nlinarith [K₁.coe_nonneg, K₂.coe_nonneg, hfrac]
  have hK₂C : (K₂ : ℝ) ≤ C := by nlinarith [K₁.coe_nonneg, K₂.coe_nonneg, hfrac]
  have hR1 : ∀ x y : X, ‖x‖ ≤ a → ‖y‖ ≤ a → dist (Φ x) (Φ y) ≤ C * dist x y := fun x y hx hy ↦ by
    simp only [Φ, annulusInterp_of_norm_le hx, annulusInterp_of_norm_le hy]
    exact le_trans (hf₁.dist_le_mul x y) (mul_le_mul_of_nonneg_right hK₁C dist_nonneg)
  have hR2 : ∀ x y : X, a ≤ ‖x‖ → ‖x‖ ≤ b → a ≤ ‖y‖ → ‖y‖ ≤ b →
      dist (Φ x) (Φ y) ≤ C * dist x y := fun x y hax hxb hay hyb ↦ by
    rcases le_total ‖x‖ ‖y‖ with hxy | hyx
    · rw [dist_comm, dist_comm x y]
      exact annulusInterp_dist_le_on_annulus ha hab hf₁ hf₂ hf₁0 hf₂0 hax hxy hyb
    · exact annulusInterp_dist_le_on_annulus ha hab hf₁ hf₂ hf₁0 hf₂0 hay hyx hxb
  have hR3 : ∀ x y : X, b ≤ ‖x‖ → b ≤ ‖y‖ → dist (Φ x) (Φ y) ≤ C * dist x y := fun x y hx hy ↦ by
    simp only [Φ, annulusInterp_of_le_norm hab hx, annulusInterp_of_le_norm hab hy]
    exact le_trans (hf₂.dist_le_mul x y) (mul_le_mul_of_nonneg_right hK₂C dist_nonneg)
  have hBall : ∀ x y : X, ‖x‖ ≤ b → ‖y‖ ≤ b → dist (Φ x) (Φ y) ≤ C * dist x y := fun x y hx hy ↦
    dist_le_mul_of_norm_split (convex_closedBall (0 : X) b)
      (fun u _ v _ hu hv ↦ hR1 u v hu hv)
      (fun u hu v hv hua hva ↦ hR2 u v hua (by simpa [Metric.mem_closedBall] using hu)
        hva (by simpa [Metric.mem_closedBall] using hv))
      (by simpa [Metric.mem_closedBall] using hx) (by simpa [Metric.mem_closedBall] using hy)
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [show (((K₁ + K₂) * (1 + Real.toNNReal (a / (b - a))) : ℝ≥0) : ℝ) = C by
    simp [C, Real.coe_toNNReal _ hfrac]]
  exact dist_le_mul_of_norm_split convex_univ (fun u _ v _ hu hv ↦ hBall u v hu hv)
    (fun u _ v _ hu hv ↦ hR3 u v hu hv) (Set.mem_univ x) (Set.mem_univ y)

/-- Normalized Lipschitz bound for `annulusInterp` when `K₁ + K₂ ≤ 1`: the Lipschitz constant is
bounded by `1 + Real.toNNReal (a / (b - a))`. -/
theorem lipschitzWith_annulusInterp_of_add_le_one [NormedSpace ℝ X] {a b : ℝ} {K₁ K₂ : ℝ≥0}
    {f₁ f₂ : X → Z} (ha : 0 < a) (hab : a < b) (hf₁ : LipschitzWith K₁ f₁)
    (hf₂ : LipschitzWith K₂ f₂) (hK : K₁ + K₂ ≤ 1) (hf₁0 : f₁ 0 = 0) (hf₂0 : f₂ 0 = 0) :
    LipschitzWith (1 + Real.toNNReal (a / (b - a))) (annulusInterp a b f₁ f₂) := by
  refine (lipschitzWith_annulusInterp ha hab hf₁ hf₂ hf₁0 hf₂0).weaken ?_
  calc (K₁ + K₂) * (1 + Real.toNNReal (a / (b - a)))
      ≤ 1 * (1 + Real.toNNReal (a / (b - a))) := by gcongr
    _ = 1 + Real.toNNReal (a / (b - a)) := one_mul _

/-- Uniform deviation bound when `f₁ = 0`: `annulusInterp a b 0 f₂` stays within `a * K₂` of `f₂`
everywhere on `X`. -/
theorem norm_annulusInterp_sub_le {a b : ℝ} {K₂ : ℝ≥0} {f₂ : X → Z}
    (ha : 0 < a) (hab : a < b) (hf₂ : LipschitzWith K₂ f₂) (hf₂0 : f₂ 0 = 0) (x : X) :
    ‖annulusInterp a b 0 f₂ x - f₂ x‖ ≤ a * (K₂ : ℝ) := by
  have hf₂_le : ‖f₂ x‖ ≤ (K₂ : ℝ) * ‖x‖ := norm_le_mul_of_lipschitzWith hf₂ hf₂0 x
  by_cases hxa : ‖x‖ ≤ a
  · rw [annulusInterp_of_norm_le hxa]; simp only [Pi.zero_apply, zero_sub, norm_neg]
    nlinarith [K₂.coe_nonneg]
  · push Not at hxa
    by_cases hxb : ‖x‖ < b
    · rw [annulusInterp_of_mem_annulus hxa hxb]; simp only [Pi.zero_apply, smul_zero, zero_add]
      have hx0 : 0 < ‖x‖ := lt_trans ha hxa
      have hba : 0 < b - a := sub_pos.mpr hab
      have hcoef : (b * (‖x‖ - a)) / (‖x‖ * (b - a)) - 1 =
          -(a * (b - ‖x‖) / (‖x‖ * (b - a))) := by
        field_simp [hx0.ne', hba.ne']; ring
      have hsub : ((b * (‖x‖ - a)) / (‖x‖ * (b - a))) • f₂ x - f₂ x =
          (-(a * (b - ‖x‖) / (‖x‖ * (b - a)))) • f₂ x := by rw [← hcoef, sub_smul, one_smul]
      have hfac_nonneg : 0 ≤ a * (b - ‖x‖) / (‖x‖ * (b - a)) :=
        div_nonneg (mul_nonneg ha.le (sub_nonneg.mpr hxb.le)) (mul_nonneg hx0.le hba.le)
      rw [hsub, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg hfac_nonneg]
      calc a * (b - ‖x‖) / (‖x‖ * (b - a)) * ‖f₂ x‖
          ≤ a * (b - ‖x‖) / (‖x‖ * (b - a)) * ((K₂ : ℝ) * ‖x‖) :=
            mul_le_mul_of_nonneg_left hf₂_le hfac_nonneg
        _ = a * (K₂ : ℝ) * ((b - ‖x‖) / (b - a)) := by field_simp [hx0.ne', hba.ne']
        _ ≤ a * (K₂ : ℝ) * 1 :=
            mul_le_mul_of_nonneg_left ((div_le_one hba).mpr (by linarith))
              (mul_nonneg ha.le K₂.coe_nonneg)
        _ = a * (K₂ : ℝ) := mul_one _
    · push Not at hxb
      rw [annulusInterp_of_le_norm hab hxb, sub_self, norm_zero]
      exact mul_nonneg ha.le K₂.coe_nonneg

/-- Uniform norm bound when `f₂ = 0`: `annulusInterp a b f₁ 0` has norm at most `b * K₁`
everywhere on `X`. -/
theorem norm_annulusInterp_le {a b : ℝ} {K₁ : ℝ≥0} {f₁ : X → Z}
    (ha : 0 < a) (hab : a < b) (hf₁ : LipschitzWith K₁ f₁) (hf₁0 : f₁ 0 = 0) (x : X) :
    ‖annulusInterp a b f₁ 0 x‖ ≤ b * (K₁ : ℝ) := by
  have hf₁_le : ‖f₁ x‖ ≤ (K₁ : ℝ) * ‖x‖ := norm_le_mul_of_lipschitzWith hf₁ hf₁0 x
  by_cases hxa : ‖x‖ ≤ a
  · rw [annulusInterp_of_norm_le hxa]; nlinarith [K₁.coe_nonneg]
  · push Not at hxa
    by_cases hxb : ‖x‖ < b
    · rw [annulusInterp_of_mem_annulus hxa hxb]; simp only [Pi.zero_apply, smul_zero, add_zero]
      have hba : 0 < b - a := sub_pos.mpr hab
      have hcoef_nonneg : 0 ≤ (b - ‖x‖) / (b - a) := div_nonneg (sub_nonneg.mpr hxb.le) hba.le
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hcoef_nonneg]
      have hcoef_le : (b - ‖x‖) / (b - a) ≤ 1 := (div_le_one hba).mpr (by linarith)
      nlinarith [norm_nonneg (f₁ x), K₁.coe_nonneg]
    · push Not at hxb
      rw [annulusInterp_of_le_norm hab hxb]; simp only [Pi.zero_apply, norm_zero]
      exact mul_nonneg (lt_trans ha hab).le K₁.coe_nonneg

/-- Existence of a radial annulus Lipschitz interpolant between two Lipschitz maps vanishing at `0`
whose Lipschitz constants sum to at most `1`, matching `f₁` on `closedBall 0 a`, `f₂` outside
`ball 0 b`, with Lipschitz constant `1 + Real.toNNReal (a / (b - a))` and uniform deviation bounds
when `f₁ = 0` or `f₂ = 0`. -/
theorem exists_annulusInterp [NormedSpace ℝ X] {a b : ℝ} {K₁ K₂ : ℝ≥0} {f₁ f₂ : X → Z}
    (ha : 0 < a) (hab : a < b) (hf₁ : LipschitzWith K₁ f₁) (hf₂ : LipschitzWith K₂ f₂)
    (hK : K₁ + K₂ ≤ 1) (hf₁0 : f₁ 0 = 0) (hf₂0 : f₂ 0 = 0) :
    ∃ Φ : X → Z,
      (∀ x ∈ Metric.closedBall (0 : X) a, Φ x = f₁ x) ∧
      (∀ x ∈ (Metric.ball (0 : X) b)ᶜ, Φ x = f₂ x) ∧
      LipschitzWith (1 + Real.toNNReal (a / (b - a))) Φ ∧
      (f₁ = 0 → ∀ x, ‖Φ x - f₂ x‖ ≤ a * (K₂ : ℝ)) ∧
      (f₂ = 0 → ∀ x, ‖Φ x‖ ≤ b * (K₁ : ℝ)) := by
  refine ⟨annulusInterp a b f₁ f₂,
    fun x hx ↦ annulusInterp_of_norm_le (by simpa [Metric.mem_closedBall] using hx),
    fun x hx ↦ annulusInterp_of_le_norm hab
      (by simpa [Set.mem_compl_iff, Metric.mem_ball, not_lt] using hx),
    lipschitzWith_annulusInterp_of_add_le_one ha hab hf₁ hf₂ hK hf₁0 hf₂0,
    ?_, ?_⟩
  · rintro rfl x; exact norm_annulusInterp_sub_le ha hab hf₂ hf₂0 x
  · rintro rfl x; exact norm_annulusInterp_le ha hab hf₁ hf₁0 x

end Estimates

section Specializations

variable {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]

/-- Radial annulus interpolation from `0` (on `‖x‖ ≤ a`) to `id` (on `b ≤ ‖x‖`). -/
noncomputable def annulusZeroToId (a b : ℝ) (x : X) : X := annulusInterp a b 0 id x

theorem annulusZeroToId_def (a b : ℝ) (x : X) :
    annulusZeroToId a b x = annulusInterp a b 0 id x := rfl

theorem annulusZeroToId_of_norm_le {a b : ℝ} {x : X} (hx : ‖x‖ ≤ a) :
    annulusZeroToId a b x = 0 := annulusInterp_of_norm_le hx

theorem annulusZeroToId_of_le_norm {a b : ℝ} {x : X} (hab : a < b) (hx : b ≤ ‖x‖) :
    annulusZeroToId a b x = x := annulusInterp_of_le_norm hab hx

theorem annulusZeroToId_of_mem_annulus {a b : ℝ} {x : X} (ha : a < ‖x‖) (hb : ‖x‖ < b) :
    annulusZeroToId a b x = ((b * (‖x‖ - a)) / (‖x‖ * (b - a))) • x := by
  simp [annulusZeroToId_def, annulusInterp_of_mem_annulus ha hb]

@[simp]
theorem annulusZeroToId_zero {a b : ℝ} (ha : 0 ≤ a) :
    annulusZeroToId a b (0 : X) = 0 := annulusInterp_zero ha

/-- `annulusZeroToId a b` is continuous whenever `0 < a < b`. -/
theorem continuous_annulusZeroToId {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    Continuous (annulusZeroToId a b : X → X) :=
  continuous_annulusInterp ha hab continuous_const continuous_id

/-- `annulusZeroToId a b` is `(1 + Real.toNNReal (a / (b - a)))`-Lipschitz whenever `0 < a < b`. -/
theorem lipschitzWith_annulusZeroToId {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    LipschitzWith (1 + Real.toNNReal (a / (b - a))) (annulusZeroToId a b : X → X) :=
  lipschitzWith_annulusInterp_of_add_le_one ha hab (LipschitzWith.const 0) LipschitzWith.id
    (by simp) rfl rfl

/-- `annulusZeroToId a b` differs from the identity by at most `a` everywhere on `X`. -/
theorem norm_annulusZeroToId_sub_le {a b : ℝ} (ha : 0 < a) (hab : a < b) (x : X) :
    ‖annulusZeroToId a b x - x‖ ≤ a := by
  simpa [annulusZeroToId_def] using
    norm_annulusInterp_sub_le ha hab (LipschitzWith.id (α := X)) rfl x

/-- Radial annulus interpolation from `id` (on `‖x‖ ≤ a`) to `0` (on `b ≤ ‖x‖`). -/
noncomputable def annulusIdToZero (a b : ℝ) (x : X) : X := annulusInterp a b id 0 x

theorem annulusIdToZero_def (a b : ℝ) (x : X) :
    annulusIdToZero a b x = annulusInterp a b id 0 x := rfl

theorem annulusIdToZero_of_norm_le {a b : ℝ} {x : X} (hx : ‖x‖ ≤ a) :
    annulusIdToZero a b x = x := annulusInterp_of_norm_le hx

theorem annulusIdToZero_of_le_norm {a b : ℝ} {x : X} (hab : a < b) (hx : b ≤ ‖x‖) :
    annulusIdToZero a b x = 0 := annulusInterp_of_le_norm hab hx

theorem annulusIdToZero_of_mem_annulus {a b : ℝ} {x : X} (ha : a < ‖x‖) (hb : ‖x‖ < b) :
    annulusIdToZero a b x = ((b - ‖x‖) / (b - a)) • x := by
  simp [annulusIdToZero_def, annulusInterp_of_mem_annulus ha hb]

@[simp]
theorem annulusIdToZero_zero {a b : ℝ} (ha : 0 ≤ a) :
    annulusIdToZero a b (0 : X) = 0 := annulusInterp_zero ha

/-- `annulusIdToZero a b` is continuous whenever `0 < a < b`. -/
theorem continuous_annulusIdToZero {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    Continuous (annulusIdToZero a b : X → X) :=
  continuous_annulusInterp ha hab continuous_id continuous_const

/-- `annulusIdToZero a b` is `(1 + Real.toNNReal (a / (b - a)))`-Lipschitz whenever `0 < a < b`. -/
theorem lipschitzWith_annulusIdToZero {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    LipschitzWith (1 + Real.toNNReal (a / (b - a))) (annulusIdToZero a b : X → X) :=
  lipschitzWith_annulusInterp_of_add_le_one ha hab LipschitzWith.id (LipschitzWith.const 0)
    (by simp) rfl rfl

/-- `annulusIdToZero a b` has norm bounded by `b` everywhere on `X`. -/
theorem norm_annulusIdToZero_le {a b : ℝ} (ha : 0 < a) (hab : a < b) (x : X) :
    ‖annulusIdToZero a b x‖ ≤ b := by
  simpa [annulusIdToZero_def] using
    norm_annulusInterp_le ha hab (LipschitzWith.id (α := X)) rfl x

end Specializations

section Frontier

/-- Every nonempty bounded subset of a nontrivial real normed space has nonempty frontier.
This follows directly from `TauCeti.exists_mem_frontier_dist_le` by taking any base point distinct
from a chosen element of `Q`. -/
theorem Bornology.IsBounded.nonempty_frontier {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [Nontrivial X] {Q : Set X} (hQ_ne : Q.Nonempty)
    (hQ_bdd : Bornology.IsBounded Q) : (frontier Q).Nonempty := by
  obtain ⟨x, hx⟩ := hQ_ne
  obtain ⟨y, hyx⟩ := exists_ne x
  obtain ⟨p, hp, _⟩ := TauCeti.exists_mem_frontier_dist_le hQ_bdd hx hyx
  exact ⟨p, hp⟩

/-- Sharpness witness for `Bornology.IsBounded.nonempty_frontier`: in the trivial real normed space
`Fin 0 → ℝ`, the whole space `Set.univ` is nonempty and bounded, yet its frontier is empty. -/
theorem frontier_univ_fin_zero_eq_empty :
    (Set.univ : Set (Fin 0 → ℝ)).Nonempty ∧
    Bornology.IsBounded (Set.univ : Set (Fin 0 → ℝ)) ∧
    frontier (Set.univ : Set (Fin 0 → ℝ)) = ∅ :=
  ⟨Set.univ_nonempty, (Set.toFinite _).isBounded, frontier_univ⟩

end Frontier

section Witnesses

private lemma one_add_toNNReal_one_div_eq_two :
    (1 : ℝ≥0) + Real.toNNReal ((1 : ℝ) / (2 - 1)) = 2 := by
  apply NNReal.coe_injective; norm_num

/-- Concrete evaluation and sharpness witness for `annulusZeroToId 1 2` on `ℝ`: it takes values
`0`, `1`, `2` at `1`, `3 / 2`, `2`, is `2`-Lipschitz, and fails to be `1`-Lipschitz. -/
theorem annulusZeroToId_one_two_witness :
    annulusZeroToId 1 2 (1 : ℝ) = 0 ∧
    annulusZeroToId 1 2 (3 / 2 : ℝ) = 1 ∧
    annulusZeroToId 1 2 (2 : ℝ) = 2 ∧
    LipschitzWith 2 (annulusZeroToId 1 2 : ℝ → ℝ) ∧
    ¬ LipschitzWith 1 (annulusZeroToId 1 2 : ℝ → ℝ) := by
  have h1 : annulusZeroToId 1 2 (1 : ℝ) = 0 := annulusZeroToId_of_norm_le (by norm_num)
  have hmid : annulusZeroToId 1 2 (3 / 2 : ℝ) = 1 := by
    rw [annulusZeroToId_of_mem_annulus (by norm_num) (by norm_num)]; norm_num
  have h2 : annulusZeroToId 1 2 (2 : ℝ) = 2 :=
    annulusZeroToId_of_le_norm (by norm_num) (by norm_num)
  have hlip2 : LipschitzWith 2 (annulusZeroToId 1 2 : ℝ → ℝ) :=
    one_add_toNNReal_one_div_eq_two ▸
      lipschitzWith_annulusZeroToId (X := ℝ) (a := 1) (b := 2) (by norm_num) (by norm_num)
  refine ⟨h1, hmid, h2, hlip2, fun hlip ↦ ?_⟩
  have hd := hlip.dist_le_mul (3 / 2 : ℝ) 1
  rw [hmid, h1, Real.dist_eq, Real.dist_eq] at hd; norm_num at hd

/-- Concrete evaluation and sharpness witness for `annulusIdToZero 1 2` on `ℝ`: it takes values
`1`, `3 / 4`, `0` at `1`, `3 / 2`, `2`, is `2`-Lipschitz, and fails to be `1`-Lipschitz. -/
theorem annulusIdToZero_one_two_witness :
    annulusIdToZero 1 2 (1 : ℝ) = 1 ∧
    annulusIdToZero 1 2 (3 / 2 : ℝ) = 3 / 4 ∧
    annulusIdToZero 1 2 (2 : ℝ) = 0 ∧
    LipschitzWith 2 (annulusIdToZero 1 2 : ℝ → ℝ) ∧
    ¬ LipschitzWith 1 (annulusIdToZero 1 2 : ℝ → ℝ) := by
  have h1 : annulusIdToZero 1 2 (1 : ℝ) = 1 := annulusIdToZero_of_norm_le (by norm_num)
  have hmid : annulusIdToZero 1 2 (3 / 2 : ℝ) = 3 / 4 := by
    rw [annulusIdToZero_of_mem_annulus (by norm_num) (by norm_num)]; norm_num
  have h2 : annulusIdToZero 1 2 (2 : ℝ) = 0 :=
    annulusIdToZero_of_le_norm (by norm_num) (by norm_num)
  have hlip2 : LipschitzWith 2 (annulusIdToZero 1 2 : ℝ → ℝ) :=
    one_add_toNNReal_one_div_eq_two ▸
      lipschitzWith_annulusIdToZero (X := ℝ) (a := 1) (b := 2) (by norm_num) (by norm_num)
  refine ⟨h1, hmid, h2, hlip2, fun hlip ↦ ?_⟩
  have hd := hlip.dist_le_mul (3 / 2 : ℝ) 2
  rw [hmid, h2, Real.dist_eq, Real.dist_eq] at hd; norm_num at hd

end Witnesses
