module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Analytical Bounds for Rescaled Lazutkin Twist Maps

This module collects reusable smooth-calculus, discrete Grönwall, and higher-order derivative
bounds used in the rescaled Lazutkin iterate analysis and global generating-function extension:

- `PaperLib.Dynamics.Billiard.exists_sqrt_twist_profile`: constructs a global `C^∞` monotone
  twist profile `α_sqrt : ℝ → ℝ` with `1 ≤ deriv α_sqrt y ≤ 2π` everywhere and
  `α_sqrt y = 2π √y` on `[1/2, 5]`.
- `PaperLib.Dynamics.Billiard.discrete_gronwall`: discrete Grönwall bound for `O(δ)` accumulation
  over `N` steps with `N * δ ≤ 1`.
- `PaperLib.Dynamics.Billiard.norm_iteratedFDeriv_comp_linear_top`: linear-in-top-derivative
  composition bound `‖D^m (g ∘ f) z‖ ≤ m! * C * (M ^ m + ‖D^m f z‖)`.
- `PaperLib.Dynamics.Billiard.exists_const_norm_iteratedFDeriv_comp_sub`: Lipschitz-type
  `C^m` difference bound for `h ∘ f - h ∘ g` on an open domain.
- Compact and periodic strip uniform `C^m` bounds (`exists_bound_iteratedDeriv_Icc`,
  `exists_bound_iteratedFDeriv_periodic_strip`) together with algebraic `iteratedFDeriv` norm
  bounds (`opNorm_fst_real_le_one`, `opNorm_snd_real_le_one`, `norm_iteratedFDeriv_add_le`,
  `norm_iteratedFDeriv_const_smul_eq`, `norm_iteratedFDeriv_prodMk_le`,
  `norm_iteratedFDeriv_fst_le`, `norm_iteratedFDeriv_snd_le`, `norm_iteratedFDeriv_comp_snd_le`,
  `norm_iteratedFDeriv_mul_le`, `norm_iteratedFDeriv_clm_le_opNorm`).

## References

- V. F. Lazutkin, *The existence of caustics for a billiard problem in a convex domain*,
  *Izv. Akad. Nauk SSSR Ser. Mat.* **37** (1973), 186–216; English transl.
  *Math. USSR-Izv.* **7** (1973), 185–214, §§1–3.
-/

public section

namespace PaperLib.Dynamics.Billiard

open Filter Function MeasureTheory Set Topology

/-! ### Section 1: Global smooth square-root twist profile -/

/-- **Global `C^∞` monotone twist profile agreeing with `2π √y` on `[1/2, 5]`.**
Using a `ContDiffBump` function supported inside `(3/8, 41/8)` and equal to `1` on `[1/2, 5]`,
we interpolate the derivative `π / √t` with `1` and integrate from `1/2`. -/
theorem exists_sqrt_twist_profile :
    ∃ α_sqrt : ℝ → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) α_sqrt ∧
      (∀ y : ℝ, 1 ≤ deriv α_sqrt y) ∧
      (∀ y : ℝ, deriv α_sqrt y ≤ 2 * Real.pi) ∧
      (∀ y ∈ Set.Icc (1 / 2 : ℝ) 5, α_sqrt y = 2 * Real.pi * √y) := by
  let χ : ContDiffBump (11 / 4 : ℝ) :=
    { rIn := 9 / 4
      rOut := 19 / 8
      rIn_pos := by norm_num
      rIn_lt_rOut := by norm_num }
  let g : ℝ → ℝ := fun t ↦ χ t * (Real.pi / √t) + (1 - χ t)
  have hg_cd : ContDiff ℝ (⊤ : ℕ∞) g := by
    rw [contDiff_iff_contDiffAt]
    intro t
    by_cases ht : (1 / 4 : ℝ) < t
    · have hsq : ContDiffAt ℝ (⊤ : ℕ∞) Real.sqrt t := Real.contDiffAt_sqrt (by linarith)
      have hdiv : ContDiffAt ℝ (⊤ : ℕ∞) (fun u ↦ Real.pi / √u) t :=
        (contDiffAt_const (c := Real.pi)).div hsq (Real.sqrt_pos.mpr (by linarith)).ne'
      have hχ : ContDiffAt ℝ (⊤ : ℕ∞) χ t := χ.contDiffAt
      have h := (hχ.mul hdiv).add ((contDiffAt_const (c := (1 : ℝ))).sub hχ)
      exact h
    · push Not at ht
      have hev : g =ᶠ[𝓝 t] fun _ ↦ (1 : ℝ) := by
        filter_upwards [gt_mem_nhds (show t < 3 / 8 by linarith)] with u hu
        have hdist : χ.rOut ≤ dist u (11 / 4 : ℝ) := by
          rw [Real.dist_eq, abs_of_neg (by linarith)]
          dsimp only [χ]; linarith
        simp only [g, χ.zero_of_le_dist hdist, zero_mul, sub_zero, zero_add]
      exact contDiffAt_const.congr_of_eventuallyEq hev
  have hg_bounds : ∀ t : ℝ, 1 ≤ g t ∧ g t ≤ 2 * Real.pi := by
    intro t
    by_cases hχ : χ t = 0
    · simp only [g, hχ, zero_mul, sub_zero, zero_add]
      exact ⟨le_rfl, by linarith [Real.pi_gt_three]⟩
    · have hmem : t ∈ Metric.ball (11 / 4 : ℝ) χ.rOut := by
        rw [← χ.support_eq]; exact hχ
      rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hmem
      dsimp only [χ] at hmem
      have ht_lo : (1 / 4 : ℝ) < t := by linarith
      have ht_hi : t < 6 := by linarith
      have hsq_pos : 0 < √t := Real.sqrt_pos.mpr (by linarith)
      have hsq_lo : (1 / 2 : ℝ) < √t := by
        have hhalf : (1 / 2 : ℝ) = √(1 / 4) := by
          rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
        rw [hhalf]
        exact Real.sqrt_lt_sqrt (by norm_num) ht_lo
      have hsq_hi : √t < Real.pi := by
        have h1 : √t < √9 := Real.sqrt_lt_sqrt (by linarith) (by linarith)
        have h2 : √(9 : ℝ) = 3 := by
          rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
        linarith [Real.pi_gt_three]
      have hratio_ge : 1 ≤ Real.pi / √t := (one_le_div hsq_pos).mpr hsq_hi.le
      have hratio_le : Real.pi / √t ≤ 2 * Real.pi := by
        rw [div_le_iff₀ hsq_pos]
        nlinarith [Real.pi_pos]
      have hχ0 : 0 ≤ χ t := χ.nonneg
      have hχ1 : χ t ≤ 1 := χ.le_one
      dsimp only [g]
      exact ⟨by nlinarith, by nlinarith⟩
  let α_sqrt : ℝ → ℝ := fun y ↦ 2 * Real.pi * √(1 / 2) + ∫ t in (1 / 2 : ℝ)..y, g t
  have hα_deriv : ∀ y : ℝ, HasDerivAt α_sqrt (g y) y := fun y ↦ by
    have hint := intervalIntegral.integral_hasDerivAt_right
      (hg_cd.continuous.intervalIntegrable (1 / 2) y)
      (hg_cd.continuous.stronglyMeasurableAtFilter volume (𝓝 y))
      hg_cd.continuous.continuousAt
    simpa [α_sqrt] using hint.const_add (2 * Real.pi * √(1 / 2))
  have hα_cd : ContDiff ℝ (⊤ : ℕ∞) α_sqrt := by
    rw [contDiff_infty_iff_deriv]
    refine ⟨fun y ↦ (hα_deriv y).differentiableAt, ?_⟩
    have hdeq : deriv α_sqrt = g := funext fun y ↦ (hα_deriv y).deriv
    rw [hdeq]
    exact hg_cd
  refine ⟨α_sqrt, hα_cd, fun y ↦ ?_, fun y ↦ ?_, fun y hy ↦ ?_⟩
  · rw [(hα_deriv y).deriv]; exact (hg_bounds y).1
  · rw [(hα_deriv y).deriv]; exact (hg_bounds y).2
  · have hftc : ∫ t in (1 / 2 : ℝ)..y, g t = 2 * Real.pi * √y - 2 * Real.pi * √(1 / 2) := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun u ↦ 2 * Real.pi * √u)
        (fun t ht ↦ ?_) (hg_cd.continuous.intervalIntegrable _ _)
      rw [Set.uIcc_of_le hy.1] at ht
      have ht_ball : t ∈ Metric.closedBall (11 / 4 : ℝ) χ.rIn := by
        rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
        dsimp only [χ]; constructor <;> linarith [ht.1, ht.2, hy.2]
      have hgt : g t = Real.pi / √t := by
        simp only [g, χ.one_of_mem_closedBall ht_ball, one_mul, sub_self, add_zero]
      rw [hgt]
      have ht_pos : (0 : ℝ) < t := by linarith [ht.1]
      have hd := (Real.hasDerivAt_sqrt ht_pos.ne').const_mul (2 * Real.pi)
      refine hd.congr_deriv ?_
      field_simp [(Real.sqrt_pos.mpr ht_pos).ne']
    dsimp only [α_sqrt]
    linarith

/-! ### Section 2: Discrete Grönwall and iterated-derivative bounds -/

/-- **Discrete Grönwall inequality.** If `u 0 = 0` and `u (j + 1) ≤ (1 + C * δ) * u j + D * δ^2`
with `C > 0`, `D ≥ 0`, `δ > 0`, and `N * δ ≤ 1`, then `u j ≤ (D / C) * (exp C - 1) * δ`. -/
lemma discrete_gronwall {u : ℕ → ℝ} {C D δ : ℝ} {N : ℕ}
    (hC : 0 < C) (hD : 0 ≤ D) (hδ : 0 < δ) (hN : (N : ℝ) * δ ≤ 1)
    (h0 : u 0 = 0)
    (hstep : ∀ j < N, u (j + 1) ≤ (1 + C * δ) * u j + D * δ ^ 2) :
    ∀ j ≤ N, u j ≤ (D / C) * (Real.exp C - 1) * δ := by
  have hmain : ∀ j ≤ N, u j ≤ (D / C) * ((1 + C * δ) ^ j - 1) * δ := by
    intro j hj
    induction j with
    | zero => simp [h0]
    | succ k ih =>
      have hk : k < N := Nat.lt_of_succ_le hj
      have h1 := hstep k hk
      have h2 := ih hk.le
      have hpos : 0 ≤ 1 + C * δ := by positivity
      calc u (k + 1) ≤ (1 + C * δ) * u k + D * δ ^ 2 := h1
        _ ≤ (1 + C * δ) * ((D / C) * ((1 + C * δ) ^ k - 1) * δ) + D * δ ^ 2 := by
            gcongr
        _ = (D / C) * ((1 + C * δ) ^ (k + 1) - 1) * δ := by
            rw [pow_succ']; field_simp [hC.ne']; ring
  intro j hj
  have h1 := hmain j hj
  have hpow : (1 + C * δ) ^ j ≤ Real.exp C := by
    calc (1 + C * δ) ^ j ≤ (Real.exp (C * δ)) ^ j := by
          gcongr
          linarith [Real.add_one_le_exp (C * δ)]
      _ = Real.exp ((j : ℝ) * (C * δ)) := by rw [← Real.exp_nat_mul]
      _ ≤ Real.exp C := by
          apply Real.exp_le_exp.mpr
          have hj_le : (j : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hj
          have hjd : (j : ℝ) * δ ≤ 1 := le_trans (mul_le_mul_of_nonneg_right hj_le hδ.le) hN
          nlinarith
  have hcoeff : 0 ≤ (D / C) * δ := by positivity
  calc u j ≤ (D / C) * ((1 + C * δ) ^ j - 1) * δ := h1
    _ = ((D / C) * δ) * ((1 + C * δ) ^ j - 1) := by ring
    _ ≤ ((D / C) * δ) * (Real.exp C - 1) := by gcongr
    _ = (D / C) * (Real.exp C - 1) * δ := by ring

/-- **Linear-in-top-derivative composition bound.** For `m ≥ 1`, if `g` is `C^∞` on open `V`
with `‖D^i g (f z)‖ ≤ C` (`0 ≤ i ≤ m`) and `f` is `C^∞` on open `U` mapping into `V` with
`‖D^i f z‖ ≤ M ^ i` for `1 ≤ i < m` (`M ≥ 1`), then
`‖D^m (g ∘ f) z‖ ≤ m! * C * (M ^ m + ‖D^m f z‖)`. -/
lemma norm_iteratedFDeriv_comp_linear_top
    {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {g : F → G} {f : E → F} {U : Set E} {V : Set F} {z : E} {m : ℕ}
    (hm : 1 ≤ m) (hU : IsOpen U) (hV : IsOpen V) (hz : z ∈ U) (hmaps : MapsTo f U V)
    (hg : ContDiffOn ℝ (⊤ : ℕ∞) g V) (hf : ContDiffOn ℝ (⊤ : ℕ∞) f U)
    {C M : ℝ} (hC : ∀ i ≤ m, ‖iteratedFDeriv ℝ i g (f z)‖ ≤ C)
    (hM1 : 1 ≤ M) (hM : ∀ i, 1 ≤ i → i < m → ‖iteratedFDeriv ℝ i f z‖ ≤ M ^ i) :
    ‖iteratedFDeriv ℝ m (g ∘ f) z‖ ≤
      (m.factorial : ℝ) * C * (M ^ m + ‖iteratedFDeriv ℝ m f z‖) := by
  set B : ℝ := M ^ m + ‖iteratedFDeriv ℝ m f z‖
  have hB_pos : 0 < B := add_pos_of_pos_of_nonneg (pow_pos (by linarith) m) (norm_nonneg _)
  set D : ℝ := B ^ ((1 : ℝ) / (m : ℝ))
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hDm : D ^ m = B := by
    dsimp only [D]
    rw [← Real.rpow_natCast (B ^ ((1 : ℝ) / (m : ℝ))) m, ← Real.rpow_mul hB_pos.le,
      one_div_mul_cancel hm_pos.ne', Real.rpow_one]
  have hM_le_D : M ≤ D := by
    have h1 : M ^ m ≤ B := le_add_of_nonneg_right (norm_nonneg _)
    have h2 := Real.rpow_le_rpow (pow_nonneg (by linarith) m) h1 (by positivity : (0 : ℝ) ≤ 1 / m)
    rw [← Real.rpow_natCast M m, ← Real.rpow_mul (by linarith),
      mul_one_div_cancel hm_pos.ne', Real.rpow_one] at h2
    exact h2
  have hbound := norm_iteratedFDerivWithin_comp_le (𝕜 := ℝ) (n := m) (N := ((⊤ : ℕ∞) : WithTop ℕ∞))
    hg hf (by simp) hV.uniqueDiffOn hU.uniqueDiffOn hmaps hz (C := C) (D := D)
    (fun i hi ↦ by
      rw [iteratedFDerivWithin_of_isOpen i hV (hmaps hz)]
      exact hC i hi)
    (fun i hi1 him ↦ by
      rw [iteratedFDerivWithin_of_isOpen i hU hz]
      rcases lt_or_eq_of_le him with hlt | rfl
      · exact (hM i hi1 hlt).trans (pow_le_pow_left₀ (by linarith) hM_le_D i)
      · rw [hDm]; exact le_add_of_nonneg_left (pow_nonneg (by linarith) i))
  rw [iteratedFDerivWithin_of_isOpen m hU hz, hDm] at hbound
  exact hbound

/-- **Lipschitz-type bound for `iteratedFDeriv ℝ m (h ∘ f - h ∘ g)` on an open domain.**
If `h : ℝ → ℝ` is `C^∞` on `(a, b)` with all derivatives up to order `m + 1` bounded by `Ch` on
`[a', b'] ⊂ (a, b)`, and `f, g : E → ℝ` are `C^∞` on open `U` mapping into `[a', b']` with
`‖D^i f z‖ ≤ M` (`1 ≤ i < m`) and `‖D^i g z‖ ≤ M` (`1 ≤ i ≤ m`), then
`‖D^k (h ∘ f - h ∘ g) z‖` (`k ≤ m`) is bounded by a constant depending only on `(m, Ch, M)`
times `δ` whenever `∀ i ≤ m, ‖D^i (f - g) z‖ ≤ δ`. -/
lemma exists_const_norm_iteratedFDeriv_comp_sub
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (m : ℕ) (Ch M : ℝ) (hCh : 0 ≤ Ch) (hM : 1 ≤ M) :
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ {h : ℝ → ℝ} {f g : E → ℝ} {U : Set E} {z : E} {a b a' b' : ℝ},
        IsOpen U → z ∈ U → a < a' → a' ≤ b' → b' < b →
        ContDiffOn ℝ (⊤ : ℕ∞) h (Set.Ioo a b) →
        ContDiffOn ℝ (⊤ : ℕ∞) f U →
        ContDiffOn ℝ (⊤ : ℕ∞) g U →
        (∀ w ∈ U, f w ∈ Set.Icc a' b') →
        (∀ w ∈ U, g w ∈ Set.Icc a' b') →
        (∀ j ≤ m + 1, ∀ t ∈ Set.Icc a' b', ‖iteratedDeriv j h t‖ ≤ Ch) →
        (∀ i, 1 ≤ i → i < m → ‖iteratedFDeriv ℝ i f z‖ ≤ M) →
        (∀ i, 1 ≤ i → i ≤ m → ‖iteratedFDeriv ℝ i g z‖ ≤ M) →
        ∀ {δ : ℝ}, 0 ≤ δ → (∀ i ≤ m, ‖iteratedFDeriv ℝ i (fun w ↦ f w - g w) z‖ ≤ δ) →
        ∀ k ≤ m, ‖iteratedFDeriv ℝ k (fun w ↦ h (f w) - h (g w)) z‖ ≤ K * δ := by
  induction m with
  | zero =>
    refine ⟨Ch, hCh, ?_⟩
    intro h f g U z a b a' b' hU hz haa hab hbb hh hf hg hfI hgI hhB _ _ δ hδ hdiff k hk
    have hk0 : k = 0 := Nat.eq_zero_of_le_zero hk
    subst hk0
    rw [norm_iteratedFDeriv_zero]
    have hdiff0 : ‖f z - g z‖ ≤ δ := by
      have := hdiff 0 le_rfl
      rwa [norm_iteratedFDeriv_zero] at this
    have hconv : Convex ℝ (Set.Icc a' b') := convex_Icc a' b'
    have hsub : Set.Icc a' b' ⊆ Set.Ioo a b := fun t ht ↦ ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hdiff_h : ∀ t ∈ Set.Icc a' b', DifferentiableAt ℝ h t := fun t ht ↦
      (hh.contDiffAt (isOpen_Ioo.mem_nhds (hsub ht))).differentiableAt (by simp)
    have hmv := hconv.norm_image_sub_le_of_norm_deriv_le
      (fun t ht ↦ hdiff_h t ht)
      (fun t ht ↦ by
        have := hhB 1 (by omega) t ht
        rwa [iteratedDeriv_one] at this)
      (hgI z hz) (hfI z hz)
    calc ‖h (f z) - h (g z)‖ ≤ Ch * ‖f z - g z‖ := hmv
      _ ≤ Ch * δ := by gcongr
  | succ m ih =>
    obtain ⟨K₀, hK₀_nn, hK₀⟩ := ih
    set K₁ : ℝ := ∑ i ∈ Finset.range (m + 1),
      ((m.choose i : ℝ) * ((i.factorial : ℝ) * Ch * M ^ i) +
       (m.choose i : ℝ) * (K₀ * M))
    have hK₁_nn : 0 ≤ K₁ := Finset.sum_nonneg fun i _ ↦ by positivity
    refine ⟨max K₀ K₁, le_max_of_le_left hK₀_nn, ?_⟩
    intro h f g U z a b a' b' hU hz haa hab hbb hh hf hg hfI hgI hhB hfM hgM δ hδ hdiff k hk
    rcases lt_or_eq_of_le hk with hlt | rfl
    · exact (hK₀ hU hz haa hab hbb hh hf hg hfI hgI
        (fun j hj t ht ↦ hhB j (by omega) t ht)
        (fun i hi1 him ↦ hfM i hi1 (by omega))
        (fun i hi1 him ↦ hgM i hi1 (by omega)) hδ
        (fun i hi ↦ hdiff i (by omega)) k (by omega)).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) hδ)
    · have hsub : Set.Icc a' b' ⊆ Set.Ioo a b :=
        fun t ht ↦ ⟨by linarith [ht.1], by linarith [ht.2]⟩
      have hf_maps : MapsTo f U (Set.Ioo a b) := fun w hw ↦ hsub (hfI w hw)
      have hg_maps : MapsTo g U (Set.Ioo a b) := fun w hw ↦ hsub (hgI w hw)
      have hh'_cd : ContDiffOn ℝ (⊤ : ℕ∞) (deriv h) (Set.Ioo a b) := by
        intro t ht
        have h1 : ContDiffAt ℝ (⊤ : ℕ∞) (fun u ↦ fderiv ℝ h u 1) t :=
          ((hh.contDiffAt (isOpen_Ioo.mem_nhds ht)).fderiv_right (by simp)).clm_apply
            contDiffAt_const
        have heq : deriv h = fun u ↦ fderiv ℝ h u 1 := funext fun u ↦ by
          simp only [fderiv_eq_smul_deriv, one_smul]
        rw [heq]
        exact h1.contDiffWithinAt
      have hfd_eq : ∀ w ∈ U,
          fderiv ℝ (fun u ↦ h (f u) - h (g u)) w =
            (deriv h (f w)) • fderiv ℝ (fun u ↦ f u - g u) w +
            (deriv h (f w) - deriv h (g w)) • fderiv ℝ g w := by
        intro w hw
        have hfd_f := ((hf.contDiffAt (hU.mem_nhds hw)).differentiableAt (by simp)).hasFDerivAt
        have hfd_g := ((hg.contDiffAt (hU.mem_nhds hw)).differentiableAt (by simp)).hasFDerivAt
        have hhd_f := ((hh.contDiffAt (isOpen_Ioo.mem_nhds (hf_maps hw))).differentiableAt
          (by simp)).hasDerivAt
        have hhd_g := ((hh.contDiffAt (isOpen_Ioo.mem_nhds (hg_maps hw))).differentiableAt
          (by simp)).hasDerivAt
        have h1 := (hhd_f.comp_hasFDerivAt w hfd_f).sub (hhd_g.comp_hasFDerivAt w hfd_g)
        have hfun1 : (fun u ↦ h (f u) - h (g u)) = h ∘ f - h ∘ g := rfl
        have hfun2 : (fun u ↦ f u - g u) = f - g := rfl
        rw [hfun1, hfun2, h1.fderiv, (hfd_f.sub hfd_g).fderiv]
        ext v
        simp only [sub_apply, add_apply, smul_apply, smul_eq_mul]
        ring
      have hev_fd : fderiv ℝ (fun u ↦ h (f u) - h (g u)) =ᶠ[𝓝 z]
          fun w ↦ (deriv h (f w)) • fderiv ℝ (fun u ↦ f u - g u) w +
            (deriv h (f w) - deriv h (g w)) • fderiv ℝ g w :=
        Filter.eventuallyEq_iff_exists_mem.mpr ⟨U, hU.mem_nhds hz, hfd_eq⟩
      rw [← norm_iteratedFDeriv_fderiv, (hev_fd.iteratedFDeriv ℝ m).eq_of_nhds]
      have hA_cd : ContDiffOn ℝ (⊤ : ℕ∞) (fun w ↦ deriv h (f w)) U := hh'_cd.comp hf hf_maps
      have hB_cd : ContDiffOn ℝ (⊤ : ℕ∞) (fun w ↦ fderiv ℝ (fun u ↦ f u - g u) w) U := by
        intro w hw
        exact (((hf.sub hg).contDiffAt (hU.mem_nhds hw)).fderiv_right (by simp)).contDiffWithinAt
      have hC_cd : ContDiffOn ℝ (⊤ : ℕ∞) (fun w ↦ deriv h (f w) - deriv h (g w)) U :=
        (hh'_cd.comp hf hf_maps).sub (hh'_cd.comp hg hg_maps)
      have hD_cd : ContDiffOn ℝ (⊤ : ℕ∞) (fun w ↦ fderiv ℝ g w) U := by
        intro w hw
        exact ((hg.contDiffAt (hU.mem_nhds hw)).fderiv_right (by simp)).contDiffWithinAt
      have hAB_cd : ContDiffOn ℝ (⊤ : ℕ∞)
          (fun w ↦ (deriv h (f w)) • fderiv ℝ (fun u ↦ f u - g u) w) U := hA_cd.smul hB_cd
      have hCD_cd : ContDiffOn ℝ (⊤ : ℕ∞)
          (fun w ↦ (deriv h (f w) - deriv h (g w)) • fderiv ℝ g w) U := hC_cd.smul hD_cd
      have hadd : iteratedFDeriv ℝ m
          (fun w ↦ (deriv h (f w)) • fderiv ℝ (fun u ↦ f u - g u) w +
            (deriv h (f w) - deriv h (g w)) • fderiv ℝ g w) z =
          iteratedFDeriv ℝ m (fun w ↦ (deriv h (f w)) • fderiv ℝ (fun u ↦ f u - g u) w) z +
          iteratedFDeriv ℝ m (fun w ↦ (deriv h (f w) - deriv h (g w)) • fderiv ℝ g w) z := by
        rw [← iteratedFDerivWithin_of_isOpen m hU hz, ← iteratedFDerivWithin_of_isOpen m hU hz,
          ← iteratedFDerivWithin_of_isOpen m hU hz]
        exact iteratedFDerivWithin_add_apply
          ((hAB_cd.of_le (by simp : (m : WithTop ℕ∞) ≤ (⊤ : ℕ∞))) z hz)
          ((hCD_cd.of_le (by simp : (m : WithTop ℕ∞) ≤ (⊤ : ℕ∞))) z hz)
          hU.uniqueDiffOn hz
      rw [hadd]
      have hle1 : ‖iteratedFDeriv ℝ m
          (fun w ↦ (deriv h (f w)) • fderiv ℝ (fun u ↦ f u - g u) w) z‖ ≤
          ∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) *
            ‖iteratedFDeriv ℝ i (fun w ↦ deriv h (f w)) z‖ *
            ‖iteratedFDeriv ℝ (m - i) (fun w ↦ fderiv ℝ (fun u ↦ f u - g u) w) z‖ := by
        rw [← iteratedFDerivWithin_of_isOpen m hU hz]
        have hb := (ContinuousLinearMap.lsmul ℝ ℝ (E := E →L[ℝ] ℝ))
          |>.norm_iteratedFDerivWithin_le_of_bilinear_of_le_one
          hA_cd hB_cd hU.uniqueDiffOn hz (n := m) (by simp) ContinuousLinearMap.opNorm_lsmul_le
        simpa only [iteratedFDerivWithin_of_isOpen _ hU hz,
          ContinuousLinearMap.lsmul_apply] using hb
      have hle2 : ‖iteratedFDeriv ℝ m
          (fun w ↦ (deriv h (f w) - deriv h (g w)) • fderiv ℝ g w) z‖ ≤
          ∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) *
            ‖iteratedFDeriv ℝ i (fun w ↦ deriv h (f w) - deriv h (g w)) z‖ *
            ‖iteratedFDeriv ℝ (m - i) (fun w ↦ fderiv ℝ g w) z‖ := by
        rw [← iteratedFDerivWithin_of_isOpen m hU hz]
        have hb := (ContinuousLinearMap.lsmul ℝ ℝ (E := E →L[ℝ] ℝ))
          |>.norm_iteratedFDerivWithin_le_of_bilinear_of_le_one
          hC_cd hD_cd hU.uniqueDiffOn hz (n := m) (by simp) ContinuousLinearMap.opNorm_lsmul_le
        simpa only [iteratedFDerivWithin_of_isOpen _ hU hz,
          ContinuousLinearMap.lsmul_apply] using hb
      have hA_bound : ∀ i ≤ m, ‖iteratedFDeriv ℝ i (fun w ↦ deriv h (f w)) z‖ ≤
          (i.factorial : ℝ) * Ch * M ^ i := by
        intro i hi
        have h1 := norm_iteratedFDerivWithin_comp_le (𝕜 := ℝ) (n := i)
          (N := ((⊤ : ℕ∞) : WithTop ℕ∞)) hh'_cd hf (by simp) isOpen_Ioo.uniqueDiffOn
          hU.uniqueDiffOn hf_maps hz (C := Ch) (D := M)
          (fun j hj ↦ by
            rw [iteratedFDerivWithin_of_isOpen j isOpen_Ioo (hf_maps hz),
              norm_iteratedFDeriv_eq_norm_iteratedDeriv, ← iteratedDeriv_succ']
            exact hhB (j + 1) (by omega) (f z) (hfI z hz))
          (fun j hj1 hji ↦ by
            rw [iteratedFDerivWithin_of_isOpen j hU hz]
            exact (hfM j hj1 (by omega)).trans (le_self_pow₀ hM (by omega)))
        rwa [iteratedFDerivWithin_of_isOpen i hU hz] at h1
      have hC_bound : ∀ i ≤ m, ‖iteratedFDeriv ℝ i (fun w ↦ deriv h (f w) - deriv h (g w)) z‖ ≤
          K₀ * δ := fun i hi ↦
        hK₀ hU hz haa hab hbb hh'_cd hf hg hfI hgI
          (fun j hj t ht ↦ by rw [← iteratedDeriv_succ']; exact hhB (j + 1) (by omega) t ht)
          (fun j hj1 hjm ↦ hfM j hj1 (by omega))
          (fun j hj1 hjm ↦ hgM j hj1 (by omega)) hδ (fun j hj ↦ hdiff j (by omega)) i hi
      have hsum1 : ‖iteratedFDeriv ℝ m
          (fun w ↦ (deriv h (f w)) • fderiv ℝ (fun u ↦ f u - g u) w) z‖ ≤
          ∑ i ∈ Finset.range (m + 1),
            (m.choose i : ℝ) * ((i.factorial : ℝ) * Ch * M ^ i) * δ := by
        refine hle1.trans (Finset.sum_le_sum fun i hi ↦ ?_)
        have him : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        have hB : ‖iteratedFDeriv ℝ (m - i) (fun w ↦ fderiv ℝ (fun u ↦ f u - g u) w) z‖ ≤ δ := by
          rw [norm_iteratedFDeriv_fderiv]
          exact hdiff (m - i + 1) (by omega)
        have hA := hA_bound i him
        have hchoose : (0 : ℝ) ≤ (m.choose i : ℝ) := Nat.cast_nonneg _
        have hAn : 0 ≤ ‖iteratedFDeriv ℝ i (fun w ↦ deriv h (f w)) z‖ := norm_nonneg _
        have hBn : 0 ≤ ‖iteratedFDeriv ℝ (m - i) (fun w ↦ fderiv ℝ (fun u ↦ f u - g u) w) z‖ :=
          norm_nonneg _
        gcongr
      have hsum2 : ‖iteratedFDeriv ℝ m
          (fun w ↦ (deriv h (f w) - deriv h (g w)) • fderiv ℝ g w) z‖ ≤
          ∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) * (K₀ * M) * δ := by
        refine hle2.trans (Finset.sum_le_sum fun i hi ↦ ?_)
        have him : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        have hD : ‖iteratedFDeriv ℝ (m - i) (fun w ↦ fderiv ℝ g w) z‖ ≤ M := by
          rw [norm_iteratedFDeriv_fderiv]
          exact hgM (m - i + 1) (by omega) (by omega)
        have hC := hC_bound i him
        have h1 : (m.choose i : ℝ) *
            ‖iteratedFDeriv ℝ i (fun w ↦ deriv h (f w) - deriv h (g w)) z‖ *
            ‖iteratedFDeriv ℝ (m - i) (fun w ↦ fderiv ℝ g w) z‖ ≤
            (m.choose i : ℝ) * (K₀ * δ) * M := by gcongr
        linarith
      have htot : ‖iteratedFDeriv ℝ m
            (fun w ↦ (deriv h (f w)) • fderiv ℝ (fun u ↦ f u - g u) w) z +
            iteratedFDeriv ℝ m
            (fun w ↦ (deriv h (f w) - deriv h (g w)) • fderiv ℝ g w) z‖ ≤ K₁ * δ := by
        calc ‖_ + _‖ ≤ ‖_‖ + ‖_‖ := norm_add_le _ _
          _ ≤ (∑ i ∈ Finset.range (m + 1),
                (m.choose i : ℝ) * ((i.factorial : ℝ) * Ch * M ^ i) * δ) +
              (∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) * (K₀ * M) * δ) :=
              add_le_add hsum1 hsum2
          _ = K₁ * δ := by
              rw [← Finset.sum_add_distrib, Finset.sum_mul]
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              ring
      exact htot.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hδ)

/-! ### Section 3: Compact/periodic and algebraic `iteratedFDeriv` bounds -/

/-- Operator norm bound `‖ContinuousLinearMap.fst ℝ ℝ ℝ‖ ≤ 1`. -/
lemma opNorm_fst_real_le_one : ‖ContinuousLinearMap.fst ℝ ℝ ℝ‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun p ↦ by
    simpa [one_mul] using norm_fst_le p

/-- Operator norm bound `‖ContinuousLinearMap.snd ℝ ℝ ℝ‖ ≤ 1`. -/
lemma opNorm_snd_real_le_one : ‖ContinuousLinearMap.snd ℝ ℝ ℝ‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun p ↦ by
    simpa [one_mul] using norm_snd_le p

/-- For any continuous linear map `L` and order `k ≥ 1`, `‖iteratedFDeriv ℝ k L z‖ ≤ ‖L‖`. -/
lemma norm_iteratedFDeriv_clm_le_opNorm
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : E →L[ℝ] F) {k : ℕ} (hk : 1 ≤ k) (z : E) :
    ‖iteratedFDeriv ℝ k L z‖ ≤ ‖L‖ := by
  rcases eq_or_lt_of_le hk with rfl | hgt
  · rw [norm_iteratedFDeriv_one, L.fderiv]
  · obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
    rw [← norm_iteratedFDeriv_fderiv]
    have hf : fderiv ℝ L = fun _ ↦ L := funext fun _ ↦ L.fderiv
    rw [hf, iteratedFDeriv_const_of_ne (Nat.succ_ne_zero m), Pi.zero_apply, norm_zero]
    exact norm_nonneg L

/-- Triangle inequality for `iteratedFDeriv ℝ m` of a pointwise sum on an open set. -/
lemma norm_iteratedFDeriv_add_le
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f g : E → F} {U : Set E} {z : E} (m : ℕ)
    (hU : IsOpen U) (hz : z ∈ U)
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f U) (hg : ContDiffOn ℝ (⊤ : ℕ∞) g U) :
    ‖iteratedFDeriv ℝ m (fun w ↦ f w + g w) z‖ ≤
      ‖iteratedFDeriv ℝ m f z‖ + ‖iteratedFDeriv ℝ m g z‖ := by
  have heq : (fun w ↦ f w + g w) = f + g := rfl
  rw [heq, ← iteratedFDerivWithin_of_isOpen m hU hz,
    iteratedFDerivWithin_add_apply
      ((hf.of_le (by simp : (m : WithTop ℕ∞) ≤ (⊤ : ℕ∞))) z hz)
      ((hg.of_le (by simp : (m : WithTop ℕ∞) ≤ (⊤ : ℕ∞))) z hz)
      hU.uniqueDiffOn hz,
    iteratedFDerivWithin_of_isOpen m hU hz,
    iteratedFDerivWithin_of_isOpen m hU hz]
  exact norm_add_le _ _

/-- Scalar homogeneity `‖iteratedFDeriv ℝ m (fun w ↦ c • f w) z‖ = |c| * ‖iteratedFDeriv ℝ m f z‖`
on an open set. -/
lemma norm_iteratedFDeriv_const_smul_eq
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} {U : Set E} {z : E} (c : ℝ) (m : ℕ)
    (hU : IsOpen U) (hz : z ∈ U)
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f U) :
    ‖iteratedFDeriv ℝ m (fun w ↦ c • f w) z‖ = |c| * ‖iteratedFDeriv ℝ m f z‖ := by
  have heq : (fun w ↦ c • f w) = c • f := rfl
  rw [heq, ← iteratedFDerivWithin_of_isOpen m hU hz,
    iteratedFDerivWithin_const_smul_apply
      ((hf.of_le (by simp : (m : WithTop ℕ∞) ≤ (⊤ : ℕ∞))) z hz)
      hU.uniqueDiffOn hz,
    iteratedFDerivWithin_of_isOpen m hU hz, norm_smul, Real.norm_eq_abs]

/-- Uniform bound on `iteratedDeriv k h` (`k ≤ M`) over a compact `[a', b'] ⊂ (a, b)`. -/
lemma exists_bound_iteratedDeriv_Icc {h : ℝ → ℝ} {a b a' b' : ℝ} (M : ℕ)
    (haa : a < a') (hbb : b' < b)
    (hh : ContDiffOn ℝ (⊤ : ℕ∞) h (Set.Ioo a b)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k ≤ M, ∀ t ∈ Set.Icc a' b', ‖iteratedDeriv k h t‖ ≤ C := by
  have hsub : Set.Icc a' b' ⊆ Set.Ioo a b := fun t ht ↦ ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hcont : ∀ k : ℕ, ContinuousOn (fun t ↦ ‖iteratedDeriv k h t‖) (Set.Icc a' b') := fun k ↦ by
    have h1 : ContinuousOn (iteratedFDerivWithin ℝ k h (Set.Ioo a b)) (Set.Ioo a b) :=
      hh.continuousOn_iteratedFDerivWithin (by simp) isOpen_Ioo.uniqueDiffOn
    have h2 : ContinuousOn (fun t ↦ ‖iteratedFDeriv ℝ k h t‖) (Set.Icc a' b') := by
      refine (h1.norm.mono hsub).congr fun t ht ↦ ?_
      dsimp only
      rw [iteratedFDerivWithin_of_isOpen k isOpen_Ioo (hsub ht)]
    exact h2.congr fun t _ ↦ norm_iteratedFDeriv_eq_norm_iteratedDeriv.symm
  have hex : ∀ k : ℕ, ∃ Ck : ℝ, 0 ≤ Ck ∧ ∀ t ∈ Set.Icc a' b', ‖iteratedDeriv k h t‖ ≤ Ck := by
    intro k
    obtain ⟨Ck, hCk⟩ := isCompact_Icc.exists_bound_of_continuousOn (hcont k)
    refine ⟨max Ck 0, le_max_right _ _, fun t ht ↦ ?_⟩
    have h := hCk t ht
    rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] at h
    exact h.trans (le_max_left _ _)
  choose Ck hCk_nn hCk using hex
  refine ⟨∑ k ∈ Finset.range (M + 1), Ck k,
    Finset.sum_nonneg fun k _ ↦ hCk_nn k, fun k hk t ht ↦ ?_⟩
  exact (hCk k t ht).trans (Finset.single_le_sum (fun j _ ↦ hCk_nn j)
    (Finset.mem_range.mpr (by omega)))

/-- Uniform bound on `iteratedFDeriv ℝ k f` (`k ≤ M`) over a strip `ℝ × [a', b']` for a `p`-periodic
`C^∞` function `f` on `ℝ × (a, b)`. -/
lemma exists_bound_iteratedFDeriv_periodic_strip
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : ℝ × ℝ → G} {p a b a' b' : ℝ} (M : ℕ)
    (hp : 0 < p) (haa : a < a') (hbb : b' < b)
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f ((Set.univ : Set ℝ) ×ˢ Set.Ioo a b))
    (hper : ∀ x y : ℝ, y ∈ Set.Ioo a b → f (x + p, y) = f (x, y)) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ k ≤ M, ∀ z ∈ (Set.univ : Set ℝ) ×ˢ Set.Icc a' b', ‖iteratedFDeriv ℝ k f z‖ ≤ C := by
  have hopen : IsOpen ((Set.univ : Set ℝ) ×ˢ Set.Ioo a b) := isOpen_univ.prod isOpen_Ioo
  have hsub : Set.Icc 0 p ×ˢ Set.Icc a' b' ⊆ (Set.univ : Set ℝ) ×ˢ Set.Ioo a b :=
    fun z hz ↦ ⟨trivial, by linarith [hz.2.1], by linarith [hz.2.2]⟩
  have hper_int : ∀ (n : ℤ) (x y : ℝ), y ∈ Set.Ioo a b → f (x + (n : ℝ) * p, y) = f (x, y) := by
    intro n
    have hnat : ∀ (k : ℕ) (x y : ℝ), y ∈ Set.Ioo a b → f (x + (k : ℝ) * p, y) = f (x, y) := by
      intro k
      induction k with
      | zero => intro x y _; simp
      | succ k ih =>
        intro x y hy
        have harg : x + ((k + 1 : ℕ) : ℝ) * p = (x + (k : ℝ) * p) + p := by push_cast; ring
        rw [harg, hper _ _ hy, ih _ _ hy]
    rcases Int.eq_nat_or_neg n with ⟨k, rfl | rfl⟩
    · exact hnat k
    · intro x y hy
      have h1 := hnat k (x - (k : ℝ) * p) y hy
      have harg : x - (k : ℝ) * p + (k : ℝ) * p = x := by ring
      rw [harg] at h1
      simpa [sub_eq_add_neg, neg_mul] using h1.symm
  have hcont : ∀ k : ℕ, ContinuousOn (fun z ↦ ‖iteratedFDeriv ℝ k f z‖)
      (Set.Icc 0 p ×ˢ Set.Icc a' b') := fun k ↦ by
    have h1 : ContinuousOn (iteratedFDerivWithin ℝ k f ((Set.univ : Set ℝ) ×ˢ Set.Ioo a b))
        ((Set.univ : Set ℝ) ×ˢ Set.Ioo a b) :=
      hf.continuousOn_iteratedFDerivWithin (by simp) hopen.uniqueDiffOn
    exact (h1.norm.mono hsub).congr fun z hz ↦ by
      dsimp only
      rw [iteratedFDerivWithin_of_isOpen k hopen (hsub hz)]
  have hex : ∀ k : ℕ, ∃ Ck : ℝ, 0 ≤ Ck ∧
      ∀ z ∈ Set.Icc 0 p ×ˢ Set.Icc a' b', ‖iteratedFDeriv ℝ k f z‖ ≤ Ck := by
    intro k
    obtain ⟨Ck, hCk⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn (hcont k)
    refine ⟨max Ck 0, le_max_right _ _, fun z hz ↦ ?_⟩
    have h := hCk z hz
    rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] at h
    exact h.trans (le_max_left _ _)
  choose Ck hCk_nn hCk using hex
  refine ⟨∑ k ∈ Finset.range (M + 1), Ck k,
    Finset.sum_nonneg fun k _ ↦ hCk_nn k, fun k hk z hz ↦ ?_⟩
  set n : ℤ := ⌊z.1 / p⌋
  set r : ℝ := z.1 - (n : ℝ) * p
  have hr_mem : r ∈ Set.Icc 0 p := by
    have h1 : (n : ℝ) * p ≤ z.1 := (le_div_iff₀ hp).mp (Int.floor_le _)
    have h2 : z.1 - p ≤ (n : ℝ) * p := by
      have h3 : (z.1 - p) / p ≤ (n : ℝ) := by
        rw [sub_div, div_self hp.ne']; exact (Int.sub_one_lt_floor _).le
      linarith [(div_le_iff₀ hp).mp h3]
    exact ⟨by linarith, by linarith⟩
  have hshift_eq : (fun w : ℝ × ℝ ↦ f (w + ((n : ℝ) * p, 0))) =ᶠ[𝓝 (r, z.2)] f := by
    refine Filter.eventuallyEq_iff_exists_mem.mpr
      ⟨(Set.univ : Set ℝ) ×ˢ Set.Ioo a b, hopen.mem_nhds ⟨trivial, by linarith [hz.2.1],
        by linarith [hz.2.2]⟩, fun w hw ↦ ?_⟩
    rcases w with ⟨wx, wy⟩
    simpa [Prod.add_def] using hper_int n wx wy hw.2
  have hderiv_eq : iteratedFDeriv ℝ k f z = iteratedFDeriv ℝ k f (r, z.2) := by
    have h1 := (hshift_eq.iteratedFDeriv ℝ k).eq_of_nhds
    rw [iteratedFDeriv_comp_add_right] at h1
    have hrz : (r, z.2) + ((n : ℝ) * p, 0) = z := by ext <;> simp [r]
    rwa [hrz] at h1
  rw [hderiv_eq]
  exact (hCk k (r, z.2) ⟨hr_mem, hz.2⟩).trans (Finset.single_le_sum (fun j _ ↦ hCk_nn j)
    (Finset.mem_range.mpr (by omega)))

/-- Norm of `iteratedFDeriv` of a pair `(f₁, f₂)` is bounded by the sum of component norms. -/
lemma norm_iteratedFDeriv_prodMk_le
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f₁ f₂ : E → ℝ} {U : Set E} {z : E} (m : ℕ)
    (hU : IsOpen U) (hz : z ∈ U)
    (hf₁ : ContDiffOn ℝ (⊤ : ℕ∞) f₁ U) (hf₂ : ContDiffOn ℝ (⊤ : ℕ∞) f₂ U) :
    ‖iteratedFDeriv ℝ m (fun w ↦ (f₁ w, f₂ w)) z‖ ≤
      ‖iteratedFDeriv ℝ m f₁ z‖ + ‖iteratedFDeriv ℝ m f₂ z‖ := by
  let L₁ : ℝ →L[ℝ] ℝ × ℝ := ContinuousLinearMap.inl ℝ ℝ ℝ
  let L₂ : ℝ →L[ℝ] ℝ × ℝ := ContinuousLinearMap.inr ℝ ℝ ℝ
  have heq : (fun w ↦ (f₁ w, f₂ w)) = (fun w ↦ L₁ (f₁ w) + L₂ (f₂ w)) := by
    ext w <;> simp [L₁, L₂]
  rw [heq]
  have h1 : ContDiffOn ℝ (⊤ : ℕ∞) (fun w ↦ L₁ (f₁ w)) U := L₁.contDiff.comp_contDiffOn hf₁
  have h2 : ContDiffOn ℝ (⊤ : ℕ∞) (fun w ↦ L₂ (f₂ w)) U := L₂.contDiff.comp_contDiffOn hf₂
  refine (norm_iteratedFDeriv_add_le m hU hz h1 h2).trans ?_
  have hn1 : ‖iteratedFDeriv ℝ m (fun w ↦ L₁ (f₁ w)) z‖ ≤ ‖iteratedFDeriv ℝ m f₁ z‖ := by
    have hb := L₁.norm_iteratedFDerivWithin_comp_left (hf₁ z hz) hU.uniqueDiffOn hz (n := m)
      (by simp)
    rw [iteratedFDerivWithin_of_isOpen m hU hz, iteratedFDerivWithin_of_isOpen m hU hz] at hb
    exact hb.trans (mul_le_of_le_one_left (norm_nonneg _)
      (ContinuousLinearMap.norm_inl_le_one ℝ ℝ ℝ))
  have hn2 : ‖iteratedFDeriv ℝ m (fun w ↦ L₂ (f₂ w)) z‖ ≤ ‖iteratedFDeriv ℝ m f₂ z‖ := by
    have hb := L₂.norm_iteratedFDerivWithin_comp_left (hf₂ z hz) hU.uniqueDiffOn hz (n := m)
      (by simp)
    rw [iteratedFDerivWithin_of_isOpen m hU hz, iteratedFDerivWithin_of_isOpen m hU hz] at hb
    exact hb.trans (mul_le_of_le_one_left (norm_nonneg _)
      (ContinuousLinearMap.norm_inr_le_one ℝ ℝ ℝ))
  exact add_le_add hn1 hn2

/-- Norm of `iteratedFDeriv` of `Prod.fst ∘ f` is at most the norm of `iteratedFDeriv` of `f`. -/
lemma norm_iteratedFDeriv_fst_le
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ × ℝ} {U : Set E} {z : E} (m : ℕ)
    (hU : IsOpen U) (hz : z ∈ U) (hf : ContDiffOn ℝ (⊤ : ℕ∞) f U) :
    ‖iteratedFDeriv ℝ m (fun w ↦ (f w).1) z‖ ≤ ‖iteratedFDeriv ℝ m f z‖ := by
  have hb := (ContinuousLinearMap.fst ℝ ℝ ℝ).norm_iteratedFDerivWithin_comp_left
    (hf z hz) hU.uniqueDiffOn hz (n := m) (by simp)
  rw [iteratedFDerivWithin_of_isOpen m hU hz, iteratedFDerivWithin_of_isOpen m hU hz] at hb
  exact hb.trans (mul_le_of_le_one_left (norm_nonneg _) opNorm_fst_real_le_one)

/-- Norm of `iteratedFDeriv` of `Prod.snd ∘ f` is at most the norm of `iteratedFDeriv` of `f`. -/
lemma norm_iteratedFDeriv_snd_le
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ × ℝ} {U : Set E} {z : E} (m : ℕ)
    (hU : IsOpen U) (hz : z ∈ U) (hf : ContDiffOn ℝ (⊤ : ℕ∞) f U) :
    ‖iteratedFDeriv ℝ m (fun w ↦ (f w).2) z‖ ≤ ‖iteratedFDeriv ℝ m f z‖ := by
  have hb := (ContinuousLinearMap.snd ℝ ℝ ℝ).norm_iteratedFDerivWithin_comp_left
    (hf z hz) hU.uniqueDiffOn hz (n := m) (by simp)
  rw [iteratedFDerivWithin_of_isOpen m hU hz, iteratedFDerivWithin_of_isOpen m hU hz] at hb
  exact hb.trans (mul_le_of_le_one_left (norm_nonneg _) opNorm_snd_real_le_one)

/-- Norm of `iteratedFDeriv ℝ m (h ∘ Prod.snd)` is bounded by `‖iteratedDeriv m h z.2‖`. -/
lemma norm_iteratedFDeriv_comp_snd_le
    {h : ℝ → ℝ} {a b : ℝ} {z : ℝ × ℝ} (m : ℕ)
    (hz : z.2 ∈ Set.Ioo a b) (hh : ContDiffOn ℝ (⊤ : ℕ∞) h (Set.Ioo a b)) :
    ‖iteratedFDeriv ℝ m (fun w : ℝ × ℝ ↦ h w.2) z‖ ≤ ‖iteratedDeriv m h z.2‖ := by
  let g : ℝ × ℝ →L[ℝ] ℝ := ContinuousLinearMap.snd ℝ ℝ ℝ
  have hpre_open : IsOpen (g ⁻¹' Set.Ioo a b) := isOpen_Ioo.preimage g.continuous
  have heq := g.iteratedFDerivWithin_comp_right hh isOpen_Ioo.uniqueDiffOn
    hpre_open.uniqueDiffOn hz (i := m) (by simp)
  rw [iteratedFDerivWithin_of_isOpen m hpre_open hz,
    iteratedFDerivWithin_of_isOpen m isOpen_Ioo (x := g z) hz] at heq
  have hfun : (fun w : ℝ × ℝ ↦ h w.2) = h ∘ g := rfl
  rw [hfun, heq]
  have hle := (iteratedFDeriv ℝ m h z.2).norm_compContinuousLinearMap_le (fun _ : Fin m ↦ g)
  have hprod : (∏ _ : Fin m, ‖g‖) ≤ 1 := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact pow_le_one₀ (norm_nonneg _) opNorm_snd_real_le_one
  calc ‖(iteratedFDeriv ℝ m h z.2).compContinuousLinearMap fun _ ↦ g‖
      ≤ ‖iteratedFDeriv ℝ m h z.2‖ * ∏ _ : Fin m, ‖g‖ := hle
    _ ≤ ‖iteratedFDeriv ℝ m h z.2‖ * 1 := by gcongr
    _ = ‖iteratedDeriv m h z.2‖ := by rw [mul_one, norm_iteratedFDeriv_eq_norm_iteratedDeriv]

/-- Leibniz bound for `iteratedFDeriv ℝ m` of a scalar product on an open set. -/
lemma norm_iteratedFDeriv_mul_le
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : E → ℝ} {U : Set E} {z : E} (m : ℕ)
    (hU : IsOpen U) (hz : z ∈ U)
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f U) (hg : ContDiffOn ℝ (⊤ : ℕ∞) g U) :
    ‖iteratedFDeriv ℝ m (fun w ↦ f w * g w) z‖ ≤
      ∑ i ∈ Finset.range (m + 1),
        (m.choose i : ℝ) * ‖iteratedFDeriv ℝ i f z‖ * ‖iteratedFDeriv ℝ (m - i) g z‖ := by
  rw [← iteratedFDerivWithin_of_isOpen m hU hz]
  have hb := (ContinuousLinearMap.mul ℝ ℝ).norm_iteratedFDerivWithin_le_of_bilinear_of_le_one
    hf hg hU.uniqueDiffOn hz (n := m) (by simp) (ContinuousLinearMap.opNorm_mul_le ℝ ℝ)
  simpa only [iteratedFDerivWithin_of_isOpen _ hU hz, ContinuousLinearMap.mul_apply'] using hb

end PaperLib.Dynamics.Billiard

end
