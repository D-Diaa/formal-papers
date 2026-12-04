module

public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.NumberTheory.Harmonic.Bounds

/-!
# Relative Asymptotic Proximity and Fractional Power–Logarithmic Sums

Quantitative relative asymptotic proximity (`Asymptotics.IsRelAsymptotic`) along an arbitrary
filter, fractional power sums and perturbed discrete scales, weighted harmonic and logarithmic
partial sums, subsequence-to-index transfer, and continuous-time renewal interpolation.

## Main declarations

- `Asymptotics.IsRelAsymptotic` with filter calculus and `IsRelAsymptotic.sum_range`.
- Fractional power sums & discrete scales (`isEquivalent_sum_range_rpow`,
  `isEquivalent_sum_range_of_isEquivalent_rpow`, `isEquivalent_of_diff_isEquivalent_rpow`).
- Weighted harmonic partial sums (`isEquivalent_sum_Ico_inv`,
  `isRelAsymptotic_sum_range_log_of_bounds`), subsequence-to-index transfer
  (`isRelAsymptotic_of_sandwiched_subseq`), and renewal interpolation
  (`tendsto_div_log_real_of_renewal`).
-/

open Filter Finset Set
open scoped Topology Asymptotics ENNReal

namespace Asymptotics

private lemma tendsto_log_natCast_atTop : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

private lemma eventually_ne_of_isEquivalent {α : Type*} {l : Filter α} {u v : α → ℝ}
    (huv : u ~[l] v) (hv : ∀ᶠ x in l, v x ≠ 0) : ∀ᶠ x in l, u x ≠ 0 := by
  filter_upwards [((isEquivalent_iff_tendsto_one hv).mp huv).eventually
    (lt_mem_nhds (by norm_num : (0 : ℝ) < 1))] with x hpos h0
  simp only [Pi.div_apply, h0, zero_div] at hpos; exact lt_irrefl 0 hpos

private lemma tendsto_abs_div_sub_one_of_isEquivalent {α : Type*} {l : Filter α} {u v : α → ℝ}
    (huv : u ~[l] v) (hv : ∀ᶠ x in l, v x ≠ 0) :
    Tendsto (fun x ↦ |u x / v x - 1|) l (𝓝 0) := by
  simpa [sub_self] using
    (((isEquivalent_iff_tendsto_one hv).mp huv).sub (tendsto_const_nhds (x := (1 : ℝ)))).abs

private lemma isEquivalent_nat_add_const (c : ℝ) :
    (fun j : ℕ ↦ (j : ℝ) + c) ~[atTop] fun j : ℕ ↦ (j : ℝ) :=
  (IsEquivalent.refl (u := fun j : ℕ ↦ (j : ℝ)) (l := atTop)).add_const_of_norm_tendsto_atTop
    (tendsto_norm_atTop_atTop.comp tendsto_natCast_atTop_atTop)

private lemma isEquivalent_nat_add (m : ℕ) :
    (fun j : ℕ ↦ ((j + m : ℕ) : ℝ)) ~[atTop] fun j : ℕ ↦ (j : ℝ) :=
  (isEquivalent_nat_add_const m).congr_left (Eventually.of_forall fun _ ↦ by push_cast; rfl)

private lemma isEquivalent_log_nat_sub (m : ℕ) :
    (fun j : ℕ ↦ Real.log ((j - m : ℕ) : ℝ)) ~[atTop] fun j : ℕ ↦ Real.log (j : ℝ) :=
  ((isEquivalent_nat_add_const (-(m : ℝ))).congr_left <| (eventually_ge_atTop m).mono fun j hj ↦ by
    dsimp only; rw [Nat.cast_sub hj, sub_eq_add_neg]).log tendsto_natCast_atTop_atTop

private lemma isEquivalent_log_nat_add (m : ℕ) :
    (fun j : ℕ ↦ Real.log ((j + m : ℕ) : ℝ)) ~[atTop] fun j : ℕ ↦ Real.log (j : ℝ) :=
  (isEquivalent_nat_add m).log tendsto_natCast_atTop_atTop

/-! ### 1. Relative Asymptotic Proximity -/

/-- Relative $\varepsilon$-asymptotic proximity of $f$ to $g$ along $l$: $g \ne 0$ eventually and
$\limsup_l |f(x)/g(x) - 1| \le \varepsilon$ in $\mathbb{R}_{\ge 0}^\infty$.
Note that for $\varepsilon < 0$, `ENNReal.ofReal ε = 0`, so the predicate coincides with
`IsRelAsymptotic l 0 f g`. -/
@[expose]
public def IsRelAsymptotic {α : Type*} (l : Filter α) (ε : ℝ) (f g : α → ℝ) : Prop :=
  (∀ᶠ x in l, g x ≠ 0) ∧
    Filter.limsup (fun x ↦ ENNReal.ofReal |f x / g x - 1|) l ≤ ENNReal.ofReal ε

/-- Definitional unfolding of `IsRelAsymptotic`. -/
public lemma isRelAsymptotic_def {α : Type*} (l : Filter α) (ε : ℝ) (f g : α → ℝ) :
    IsRelAsymptotic l ε f g = ((∀ᶠ x in l, g x ≠ 0) ∧
      Filter.limsup (fun x ↦ ENNReal.ofReal |f x / g x - 1|) l ≤ ENNReal.ofReal ε) := rfl

/-- Characterization of `IsRelAsymptotic` via eventual nonvanishing and `ENNReal` `limsup`. -/
public lemma isRelAsymptotic_iff {α : Type*} {l : Filter α} {ε : ℝ} {f g : α → ℝ} :
    IsRelAsymptotic l ε f g ↔ (∀ᶠ x in l, g x ≠ 0) ∧
      Filter.limsup (fun x ↦ ENNReal.ofReal |f x / g x - 1|) l ≤ ENNReal.ofReal ε := Iff.rfl

/-- For $\varepsilon \ge 0$, `IsRelAsymptotic l ε f g` holds iff $g \ne 0$ eventually and
$|f(x)/g(x) - 1| \le \delta$ eventually along $l$ for every $\delta > \varepsilon$. -/
public theorem isRelAsymptotic_iff_forall_gt {α : Type*} {l : Filter α} {ε : ℝ} {f g : α → ℝ}
    (hε : 0 ≤ ε) :
    IsRelAsymptotic l ε f g ↔ (∀ᶠ x in l, g x ≠ 0) ∧ ∀ δ > ε, ∀ᶠ x in l, |f x / g x - 1| ≤ δ := by
  rw [isRelAsymptotic_iff]
  refine and_congr_right fun _ ↦ ⟨fun h δ hδ ↦ ?_, fun h ↦ ?_⟩
  · exact (eventually_lt_of_limsup_lt (h.trans_lt
      ((ENNReal.ofReal_lt_ofReal_iff (hε.trans_lt hδ)).mpr hδ))).mono fun _ hx ↦
      (ENNReal.ofReal_le_ofReal_iff (hε.trans_lt hδ).le).mp hx.le
  · rw [limsup_le_iff]; intro b hb
    rcases eq_or_ne b ⊤ with rfl | hb_top
    · exact Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top
    · have hb_pos : 0 < b.toReal := ENNReal.toReal_pos (ne_of_gt (bot_le.trans_lt hb)) hb_top
      have hεb : ε < b.toReal :=
        (ENNReal.ofReal_lt_ofReal_iff hb_pos).mp (by rwa [ENNReal.ofReal_toReal hb_top])
      have hlt : ENNReal.ofReal ((ε + b.toReal) / 2) < b := by
        simpa [ENNReal.ofReal_toReal hb_top] using
          (ENNReal.ofReal_lt_ofReal_iff hb_pos).mpr (by linarith : (ε + b.toReal) / 2 < b.toReal)
      exact (h ((ε + b.toReal) / 2) (by linarith)).mono fun _ hx ↦
        (ENNReal.ofReal_le_ofReal hx).trans_lt hlt

/-- Relative asymptotic proximity is monotone in the tolerance $\varepsilon$. -/
theorem IsRelAsymptotic.mono {α : Type*} {l : Filter α} {ε₁ ε₂ : ℝ} {f g : α → ℝ}
    (h : IsRelAsymptotic l ε₁ f g) (hε : ε₁ ≤ ε₂) : IsRelAsymptotic l ε₂ f g :=
  ⟨h.1, h.2.trans (ENNReal.ofReal_le_ofReal hε)⟩

/-- Relative asymptotic proximity is invariant under eventual equality of both functions. -/
theorem IsRelAsymptotic.congr {α : Type*} {l : Filter α} {ε : ℝ} {f₁ f₂ g₁ g₂ : α → ℝ}
    (h : IsRelAsymptotic l ε f₁ g₁) (hf : f₁ =ᶠ[l] f₂) (hg : g₁ =ᶠ[l] g₂) :
    IsRelAsymptotic l ε f₂ g₂ :=
  ⟨by filter_upwards [h.1, hg] with x hx hgx using hgx ▸ hx,
    (limsup_congr (by filter_upwards [hf, hg] with x h1 h2 using by rw [h1, h2])).symm.trans_le h.2⟩

/-- Relative asymptotic proximity pulls back along any map satisfying `Tendsto u l l'`. -/
theorem IsRelAsymptotic.comp_tendsto {α β : Type*} {l : Filter α} {l' : Filter β} {ε : ℝ}
    {f g : β → ℝ} {u : α → β} (h : IsRelAsymptotic l' ε f g) (hu : Tendsto u l l') :
    IsRelAsymptotic l ε (f ∘ u) (g ∘ u) :=
  ⟨hu.eventually h.1,
    (hu.limsup_comp_le_limsup (u := fun y ↦ ENNReal.ofReal |f y / g y - 1|)).trans h.2⟩

/-- Asymptotically equivalent functions with eventually nonzero denominator satisfy
`IsRelAsymptotic l ε f g` for every $\varepsilon \ge 0$. -/
theorem IsRelAsymptotic.of_isEquivalent {α : Type*} {l : Filter α} {ε : ℝ} {f g : α → ℝ}
    (hε : 0 ≤ ε) (hfg : f ~[l] g) (hg : ∀ᶠ x in l, g x ≠ 0) : IsRelAsymptotic l ε f g :=
  (isRelAsymptotic_iff_forall_gt hε).mpr ⟨hg, fun _ hδ ↦
    ((tendsto_abs_div_sub_one_of_isEquivalent hfg hg).eventually
      (gt_mem_nhds (hε.trans_lt hδ))).mono fun _ hx ↦ hx.le⟩

/-- Replacing $g$ by an asymptotically equivalent function $h$ preserves `IsRelAsymptotic`
for $\varepsilon \ge 0$. -/
theorem IsRelAsymptotic.trans_isEquivalent {α : Type*} {l : Filter α} {ε : ℝ} {f g h : α → ℝ}
    (hε : 0 ≤ ε) (hfg : IsRelAsymptotic l ε f g) (hgh : g ~[l] h) : IsRelAsymptotic l ε f h := by
  have hh_ne := eventually_ne_of_isEquivalent hgh.symm hfg.1
  rw [isRelAsymptotic_iff_forall_gt hε] at hfg ⊢
  refine ⟨hh_ne, fun δ hδ ↦ ?_⟩
  set δ₁ : ℝ := (ε + δ) / 2; set η : ℝ := (δ - δ₁) / (δ₁ + 1)
  have hδ₁ : ε < δ₁ := by dsimp [δ₁]; linarith
  filter_upwards [hfg.1, hh_ne, hfg.2 δ₁ hδ₁,
    (tendsto_abs_div_sub_one_of_isEquivalent hgh hh_ne).eventually
      (gt_mem_nhds (div_pos (by dsimp [δ₁]; linarith) (by linarith) : 0 < η))]
    with x hgx hhx h1 h2
  have hident : f x / h x - 1 = (f x / g x - 1) * (g x / h x) + (g x / h x - 1) := by
    field_simp [hgx, hhx]; ring
  have habs : |g x / h x| ≤ 1 + η := by
    have := abs_sub_abs_le_abs_sub (g x / h x) 1; simp only [abs_one] at this; linarith
  have hmul := mul_le_mul h1 habs (abs_nonneg _) (hε.trans_lt hδ₁).le
  have hbd : δ₁ * (1 + η) + η = δ := by dsimp [η]; field_simp [(by linarith : δ₁ + 1 ≠ 0)]; ring
  have htri : |f x / h x - 1| ≤ |f x / g x - 1| * |g x / h x| + |g x / h x - 1| :=
    hident ▸ (abs_add_le _ _).trans (by rw [abs_mul])
  linarith

/-- Adding a constant to $f$ preserves `IsRelAsymptotic l ε f g` when $|g| \to +\infty$. -/
theorem IsRelAsymptotic.add_const_of_tendsto_abs_atTop {α : Type*} {l : Filter α} {ε : ℝ}
    {f g : α → ℝ} (hε : 0 ≤ ε) (hfg : IsRelAsymptotic l ε f g)
    (hg : Tendsto (fun x ↦ |g x|) l atTop) (c : ℝ) : IsRelAsymptotic l ε (fun x ↦ f x + c) g := by
  rw [isRelAsymptotic_iff_forall_gt hε] at hfg ⊢
  refine ⟨hfg.1, fun δ hδ ↦ ?_⟩
  filter_upwards [hfg.1, hfg.2 ((ε + δ) / 2) (by linarith),
    (tendsto_const_nhds (x := |c|).div_atTop hg).eventually
      (gt_mem_nhds (half_pos (sub_pos.mpr hδ)))] with x hgx h1 h2
  have htri : |(f x + c) / g x - 1| ≤ |f x / g x - 1| + |c| / |g x| :=
    (show (f x + c) / g x - 1 = (f x / g x - 1) + c / g x by field_simp [hgx]; ring) ▸
      (abs_add_le _ _).trans (by rw [abs_div])
  linarith

/-- Sandwich preservation: if $f_1 \le f \le f_2$ and $g > 0$ eventually, and both $f_1, f_2$
are relatively $\varepsilon$-asymptotic to $g$ ($\varepsilon \ge 0$), then so is $f$. -/
theorem IsRelAsymptotic.of_sandwiched {α : Type*} {l : Filter α} {ε : ℝ} {f₁ f f₂ g : α → ℝ}
    (hε : 0 ≤ ε) (hg : ∀ᶠ x in l, 0 < g x)
    (hf₁ : IsRelAsymptotic l ε f₁ g) (hf₂ : IsRelAsymptotic l ε f₂ g)
    (hsand : ∀ᶠ x in l, f₁ x ≤ f x ∧ f x ≤ f₂ x) : IsRelAsymptotic l ε f g := by
  rw [isRelAsymptotic_iff_forall_gt hε] at hf₁ hf₂ ⊢
  refine ⟨hg.mono fun _ hx ↦ hx.ne', fun δ hδ ↦ ?_⟩
  filter_upwards [hg, hf₁.2 δ hδ, hf₂.2 δ hδ, hsand] with x hgx h1 h2 ⟨hlo, hhi⟩
  exact abs_le.mpr
    ⟨by linarith [(abs_le.mp h1).1, div_le_div_of_nonneg_right hlo hgx.le],
     by linarith [(abs_le.mp h2).2, div_le_div_of_nonneg_right hhi hgx.le]⟩

/-- If `IsRelAsymptotic l ε f g` holds for every $\varepsilon > 0$, then $f(x)/g(x) \to 1$. -/
theorem tendsto_div_one_of_forall_isRelAsymptotic {α : Type*} {l : Filter α} {f g : α → ℝ}
    (h : ∀ ε > 0, IsRelAsymptotic l ε f g) : Tendsto (fun x ↦ f x / g x) l (𝓝 1) := by
  rw [Metric.tendsto_nhds]; intro ε hε
  exact (((isRelAsymptotic_iff_forall_gt (by positivity : (0 : ℝ) ≤ ε / 4)).mp
    (h (ε / 4) (by positivity))).2 (ε / 2) (by linarith)).mono fun _ hx ↦ by
    rw [Real.dist_eq]; linarith

/-- If `IsRelAsymptotic l ε f g` holds for every $\varepsilon > 0$, then $f \sim_l g$. -/
theorem isEquivalent_of_forall_isRelAsymptotic {α : Type*} {l : Filter α} {f g : α → ℝ}
    (h : ∀ ε > 0, IsRelAsymptotic l ε f g) : f ~[l] g :=
  (isEquivalent_iff_tendsto_one (h 1 zero_lt_one).1).mpr
    (tendsto_div_one_of_forall_isRelAsymptotic h)

/-- Eventual two-sided bounds $(1 - \varepsilon) g \le f \le (1 + \varepsilon) g$ with $g > 0$
imply `IsRelAsymptotic l ε f g` for $\varepsilon \ge 0$. -/
theorem IsRelAsymptotic.of_eventually_bounds {α : Type*} {l : Filter α} {ε : ℝ} {f g : α → ℝ}
    (hε : 0 ≤ ε) (hg : ∀ᶠ x in l, 0 < g x)
    (hfg : ∀ᶠ x in l, (1 - ε) * g x ≤ f x ∧ f x ≤ (1 + ε) * g x) : IsRelAsymptotic l ε f g := by
  rw [isRelAsymptotic_iff_forall_gt hε]
  refine ⟨hg.mono fun _ hx ↦ hx.ne', fun δ hδ ↦ ?_⟩
  filter_upwards [hg, hfg] with x hgx ⟨hlo, hhi⟩
  exact (abs_le.mpr ⟨by linarith [(le_div_iff₀ hgx).mpr hlo],
    by linarith [(div_le_iff₀ hgx).mpr hhi]⟩).trans hδ.le

/-- Cesàro–Stolz persistence for relative asymptotic proximity under partial summation. -/
theorem IsRelAsymptotic.sum_range {ε : ℝ} {f g : ℕ → ℝ} (hε : 0 ≤ ε)
    (hg_pos : ∀ᶠ k in atTop, 0 < g k)
    (hg_top : Tendsto (fun n ↦ ∑ k ∈ range n, g k) atTop atTop)
    (hfg : IsRelAsymptotic atTop ε f g) :
    IsRelAsymptotic atTop ε (fun n ↦ ∑ k ∈ range n, f k) (fun n ↦ ∑ k ∈ range n, g k) := by
  rw [isRelAsymptotic_iff_forall_gt hε] at hfg ⊢
  refine ⟨hg_top.eventually_ne_atTop 0, fun δ hδ ↦ ?_⟩
  set η : ℝ := (δ - ε) / 2; have hη : 0 < η := half_pos (sub_pos.mpr hδ)
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hg_pos.and (hfg.2 (ε + η) (by linarith)))
  set C : ℝ := |∑ k ∈ range N, (f k - g k)| + (ε + η) * |∑ k ∈ range N, g k|
  filter_upwards [eventually_ge_atTop N, hg_top.eventually_gt_atTop 0,
    hg_top.eventually_ge_atTop (C / η)] with n hn hGn_pos hGn_ge
  have htail : |∑ k ∈ Finset.Ico N n, (f k - g k)| ≤ (ε + η) * ∑ k ∈ Finset.Ico N n, g k :=
    (abs_sum_le_sum_abs _ _).trans <| (sum_le_sum fun k hk ↦ by
      obtain ⟨hgk, hk_rel⟩ := hN k (Finset.mem_Ico.mp hk).1
      rw [show f k - g k = (f k / g k - 1) * g k by field_simp [hgk.ne'], abs_mul, abs_of_pos hgk]
      exact mul_le_mul_of_nonneg_right hk_rel hgk.le).trans_eq (mul_sum _ _ _).symm
  have h1 := (abs_add_le (∑ k ∈ range N, (f k - g k))
    (∑ k ∈ Finset.Ico N n, (f k - g k))).trans (add_le_add_right htail _)
  rw [sum_range_add_sum_Ico _ hn, sum_sub_distrib] at h1
  have h2 := mul_le_mul_of_nonneg_left (neg_le_abs (∑ k ∈ range N, g k)) (by linarith : 0 ≤ ε + η)
  have h3 := sum_range_add_sum_Ico g hn
  have hC : C ≤ η * ∑ k ∈ range n, g k := (div_le_iff₀ hη).mp hGn_ge |>.trans_eq (mul_comm _ _)
  rw [show (∑ k ∈ range n, f k) / (∑ k ∈ range n, g k) - 1 =
      ((∑ k ∈ range n, f k) - (∑ k ∈ range n, g k)) / (∑ k ∈ range n, g k) by
        field_simp [hGn_pos.ne'], abs_div, abs_of_pos hGn_pos, div_le_iff₀ hGn_pos]
  dsimp [C, η] at h1 h2 hC ⊢; nlinarith

/-- Positive witness on `ℕ`: `(1 + ε) * (n + 1)` is relatively `ε`-asymptotic to `n + 1`. -/
theorem isRelAsymptotic_one_add_mul_succ {ε : ℝ} (hε : 0 ≤ ε) :
    IsRelAsymptotic atTop ε (fun n : ℕ ↦ (1 + ε) * ((n : ℝ) + 1)) (fun n : ℕ ↦ (n : ℝ) + 1) :=
  IsRelAsymptotic.of_eventually_bounds hε (Eventually.of_forall fun n ↦ by positivity)
    (Eventually.of_forall fun n ↦ ⟨by nlinarith [Nat.cast_nonneg (α := ℝ) n], le_rfl⟩)

/-- Negative witness on `ℕ`: `2 * (n + 1)` is not relatively `(1/2)`-asymptotic to `n + 1`. -/
theorem not_isRelAsymptotic_two_mul_succ :
    ¬ IsRelAsymptotic atTop (1 / 2)
      (fun n : ℕ ↦ 2 * ((n : ℝ) + 1)) (fun n : ℕ ↦ (n : ℝ) + 1) := fun h ↦ by
  obtain ⟨n, hn⟩ := (((isRelAsymptotic_iff_forall_gt (by norm_num)).mp h).2
    (3 / 4) (by norm_num)).exists
  rw [mul_div_cancel_right₀ _ (by positivity : ((n : ℝ) + 1) ≠ 0)] at hn; norm_num at hn

/-- Non-vacuity witness for `IsRelAsymptotic` on `ℕ → ℝ` for every $\varepsilon \ge 0$. -/
theorem exists_isRelAsymptotic {ε : ℝ} (hε : 0 ≤ ε) :
    ∃ f g : ℕ → ℝ, IsRelAsymptotic atTop ε f g := ⟨_, _, isRelAsymptotic_one_add_mul_succ hε⟩

/-- Non-tautology witness for `IsRelAsymptotic` on `ℕ → ℝ` for every $\varepsilon$. -/
theorem exists_not_isRelAsymptotic (ε : ℝ) :
    ∃ f g : ℕ → ℝ, ¬ IsRelAsymptotic atTop ε f g :=
  ⟨fun n : ℕ ↦ (2 + max ε 0) * ((n : ℝ) + 1), fun n : ℕ ↦ (n : ℝ) + 1, fun h ↦ by
    obtain ⟨n, hn⟩ := (((isRelAsymptotic_iff_forall_gt (le_max_right ε 0)).mp
      (h.mono (le_max_left _ _))).2 (max ε 0 + 1 / 2) (by linarith)).exists
    rw [mul_div_cancel_right₀ _ (by positivity : ((n : ℝ) + 1) ≠ 0),
      show 2 + max ε 0 - 1 = 1 + max ε 0 by ring,
      abs_of_nonneg (by linarith [le_max_right ε 0])] at hn; linarith⟩

/-! ### 2. Fractional Power Sums and Perturbed Discrete Scales -/

/-- For $\alpha \ge 0$, $\sum_{k=0}^{n-1} k^\alpha \sim n^{\alpha + 1} / (\alpha + 1)$. -/
theorem isEquivalent_sum_range_rpow {α : ℝ} (hα : 0 ≤ α) :
    (fun n : ℕ ↦ ∑ k ∈ range n, (k : ℝ) ^ α) ~[atTop]
      fun n : ℕ ↦ (n : ℝ) ^ (α + 1) / (α + 1) := by
  have hα1 : 0 < α + 1 := by linarith
  rw [isEquivalent_iff_tendsto_one <| (eventually_ge_atTop 1).mono fun n hn ↦
    (div_pos (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn) _) hα1).ne']
  have hint : ∀ n : ℕ, ∫ x in (0 : ℝ)..0 + n, x ^ α = (n : ℝ) ^ (α + 1) / (α + 1) := fun n ↦ by
    rw [zero_add, integral_rpow (Or.inl (by linarith)), Real.zero_rpow hα1.ne', sub_zero]
  have hmono : ∀ n : ℕ, MonotoneOn (fun x : ℝ ↦ x ^ α) (Set.Icc (0 : ℝ) (0 + n)) :=
    fun _ _ hx _ _ hxy ↦ Real.rpow_le_rpow hx.1 hxy hα
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (sub_zero (1 : ℝ) ▸
      (tendsto_const_nhds (x := (1 : ℝ))).sub
        ((tendsto_const_nhds (x := α + 1)).div_atTop tendsto_natCast_atTop_atTop))
    tendsto_const_nhds ((eventually_ge_atTop 1).mono fun n hn ↦ ?_)
    ((eventually_ge_atTop 1).mono fun n hn ↦ ?_)
  · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have h1 := (hmono n).integral_le_sum; rw [hint n] at h1
    have h2 := sum_range_succ (fun k : ℕ ↦ (k : ℝ) ^ α) n
    have h3 := sum_range_succ' (fun k : ℕ ↦ (k : ℝ) ^ α) n
    simp only [zero_add, Nat.cast_zero, Pi.div_apply] at h1 h3 ⊢
    rw [le_div_iff₀ (div_pos (Real.rpow_pos_of_pos hn_pos _) hα1),
      show (1 - (α + 1) / (n : ℝ)) * ((n : ℝ) ^ (α + 1) / (α + 1)) =
        (n : ℝ) ^ (α + 1) / (α + 1) - (n : ℝ) ^ α by
          rw [Real.rpow_add_one hn_pos.ne' α]; field_simp [hn_pos.ne', hα1.ne']]
    linarith [Real.rpow_nonneg (le_refl (0 : ℝ)) α]
  · exact (div_le_one (div_pos (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn) _) hα1)).mpr <| by
      simpa only [zero_add] using (hmono n).sum_le_integral.trans_eq (hint n)

private lemma isEquivalent_of_bounds_rpow {c α b₁ b₂ : ℝ} {q : ℕ → ℝ} (hc : 0 < c) (hα : 0 < α)
    (hq : ∀ᶠ k : ℕ in atTop, c * (k : ℝ) ^ α + b₁ ≤ q k ∧ q k ≤ c * (k : ℝ) ^ α + b₂) :
    q ~[atTop] fun k : ℕ ↦ c * (k : ℝ) ^ α := by
  have hB : (fun k : ℕ ↦ q k - c * (k : ℝ) ^ α) =O[atTop] fun _ : ℕ ↦ (1 : ℝ) :=
    isBigO_iff.mpr ⟨max |b₁| |b₂|, hq.mono fun k ⟨hlo, hhi⟩ ↦ by
      simp only [Real.norm_eq_abs, norm_one, mul_one]
      exact abs_le.mpr ⟨by linarith [neg_abs_le b₁, le_max_left |b₁| |b₂|],
        by linarith [le_abs_self b₂, le_max_right |b₁| |b₂|]⟩⟩
  exact IsLittleO.isEquivalent (hB.trans_isLittleO (isLittleO_const_left.mpr (Or.inr
    (tendsto_norm_atTop_atTop.comp
      (((tendsto_rpow_atTop hα).comp tendsto_natCast_atTop_atTop).const_mul_atTop hc)))))

/-- If $c k^\alpha + b_1 \le q(k) \le c k^\alpha + b_2$ eventually ($c, \alpha > 0$), then
$\sum_{k=0}^{n-1} q(k) \sim \frac{c}{\alpha + 1} n^{\alpha + 1}$. -/
theorem isEquivalent_sum_range_of_bounds_rpow {c α b₁ b₂ : ℝ} {q : ℕ → ℝ}
    (hc : 0 < c) (hα : 0 < α)
    (hq : ∀ᶠ k : ℕ in atTop, c * (k : ℝ) ^ α + b₁ ≤ q k ∧ q k ≤ c * (k : ℝ) ^ α + b₂) :
    (fun n : ℕ ↦ ∑ k ∈ range n, q k) ~[atTop]
      fun n : ℕ ↦ c / (α + 1) * (n : ℝ) ^ (α + 1) := by
  have hbase : (fun n : ℕ ↦ ∑ k ∈ range n, c * (k : ℝ) ^ α) ~[atTop]
      fun n : ℕ ↦ c / (α + 1) * (n : ℝ) ^ (α + 1) :=
    (((IsEquivalent.refl (u := fun _ : ℕ ↦ c) (l := atTop)).mul
      (isEquivalent_sum_range_rpow hα.le)).congr_left
      (Eventually.of_forall fun n ↦ by simp [mul_sum])).congr_right
      (Eventually.of_forall fun n ↦ by simp only [Pi.mul_apply, div_mul_eq_mul_div, mul_div_assoc])
  exact (IsLittleO.isEquivalent (((isEquivalent_of_bounds_rpow hc hα hq).isLittleO.sum_range
    (fun k ↦ mul_nonneg hc.le (Real.rpow_nonneg (Nat.cast_nonneg k) α))
    (hbase.tendsto_atTop_iff.mpr (((tendsto_rpow_atTop (by linarith : 0 < α + 1)).comp
      tendsto_natCast_atTop_atTop).const_mul_atTop (div_pos hc (by linarith))))).congr'
    (Eventually.of_forall fun n ↦ by simp [sum_sub_distrib]) .rfl)).trans hbase

/-- Under the hypotheses of `isEquivalent_sum_range_of_bounds_rpow`,
$q(n) / \sum_{k=0}^{n-1} q(k) \sim (\alpha + 1) / n$. -/
theorem isEquivalent_div_sum_range_of_bounds_rpow {c α b₁ b₂ : ℝ} {q : ℕ → ℝ}
    (hc : 0 < c) (hα : 0 < α)
    (hq : ∀ᶠ k : ℕ in atTop, c * (k : ℝ) ^ α + b₁ ≤ q k ∧ q k ≤ c * (k : ℝ) ^ α + b₂) :
    (fun n : ℕ ↦ q n / ∑ k ∈ range n, q k) ~[atTop] fun n : ℕ ↦ (α + 1) / (n : ℝ) := by
  refine ((isEquivalent_of_bounds_rpow hc hα hq).div
    (isEquivalent_sum_range_of_bounds_rpow hc hα hq)).congr_right <|
      (eventually_ge_atTop 1).mono fun n hn ↦ ?_
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  simp only [Pi.div_apply]; rw [Real.rpow_add_one hn_pos.ne' α]
  field_simp [hc.ne', (by linarith : α + 1 ≠ 0), (Real.rpow_pos_of_pos hn_pos α).ne', hn_pos.ne']

/-- If $f(j) \sim A j^\beta$ with $A, \beta > 0$, then $\log f(j) / \log j \to \beta$. -/
theorem tendsto_log_div_log_of_isEquivalent_const_mul_rpow {f : ℕ → ℝ} {A β : ℝ}
    (hA : 0 < A) (hβ : 0 < β) (hf : f ~[atTop] fun j : ℕ ↦ A * (j : ℝ) ^ β) :
    Tendsto (fun j : ℕ ↦ Real.log (f j) / Real.log (j : ℝ)) atTop (𝓝 β) := by
  have htop := ((tendsto_rpow_atTop hβ).comp tendsto_natCast_atTop_atTop).const_mul_atTop hA
  have hrhs : Tendsto (fun j : ℕ ↦ Real.log (A * (j : ℝ) ^ β) / Real.log (j : ℝ)) atTop (𝓝 β) := by
    refine (zero_add β ▸ ((tendsto_const_nhds (x := Real.log A)).div_atTop
      tendsto_log_natCast_atTop).add tendsto_const_nhds).congr' <|
      (eventually_ge_atTop 2).mono fun j hj ↦ ?_
    have hj_pos : (0 : ℝ) < j := Nat.cast_pos.mpr (by omega)
    dsimp only; rw [Real.log_mul hA.ne' (Real.rpow_pos_of_pos hj_pos β).ne', Real.log_rpow hj_pos,
      add_div, mul_div_cancel_right₀ _ (Real.log_pos (by exact_mod_cast (by omega : 1 < j))).ne']
  have hne := (Real.tendsto_log_atTop.comp htop).eventually_ne_atTop 0
  refine (one_mul β ▸ ((isEquivalent_iff_tendsto_one hne).mp (hf.log htop)).mul hrhs).congr' <|
    hne.mono fun j hj ↦ by simp only [Pi.div_apply, Function.comp_apply] at hj ⊢; field_simp [hj]

/-- If $f(j) \sim A j^\beta$ with $A > 0$, then $f(j + 1) / f(j) \to 1$. -/
theorem tendsto_succ_div_of_isEquivalent_const_mul_rpow {f : ℕ → ℝ} {A β : ℝ}
    (hA : 0 < A) (hf : f ~[atTop] fun j : ℕ ↦ A * (j : ℝ) ^ β) :
    Tendsto (fun j : ℕ ↦ f (j + 1) / f j) atTop (𝓝 1) := by
  have hne : ∀ᶠ j : ℕ in atTop, A * (j : ℝ) ^ β ≠ 0 :=
    (eventually_ge_atTop 1).mono fun j hj ↦
      (mul_pos hA (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hj) β)).ne'
  exact (isEquivalent_iff_tendsto_one (eventually_ne_of_isEquivalent hf hne)).mp <|
    ((hf.comp_tendsto (tendsto_add_atTop_nat 1)).trans
      ((IsEquivalent.refl (u := fun _ : ℕ ↦ A) (l := atTop)).mul
        ((isEquivalent_nat_add 1).rpow (fun j ↦ Nat.cast_nonneg j) (r := β)))).trans hf.symm

/-- If $L(k + 1) - L(k) \in [c k^\alpha + b_1, c k^\alpha + b_2]$ eventually ($c, \alpha > 0$),
then $L(j) \sim \frac{c}{\alpha + 1} j^{\alpha + 1}$. -/
theorem isEquivalent_of_diff_bounds_rpow {c α b₁ b₂ : ℝ} {L : ℕ → ℝ} (hc : 0 < c) (hα : 0 < α)
    (hL : ∀ᶠ k : ℕ in atTop,
      c * (k : ℝ) ^ α + b₁ ≤ L (k + 1) - L k ∧ L (k + 1) - L k ≤ c * (k : ℝ) ^ α + b₂) :
    L ~[atTop] fun j : ℕ ↦ c / (α + 1) * (j : ℝ) ^ (α + 1) :=
  ((isEquivalent_sum_range_of_bounds_rpow hc hα hL).const_add_of_norm_tendsto_atTop (c := L 0)
    (tendsto_norm_atTop_atTop.comp (((tendsto_rpow_atTop (by linarith : 0 < α + 1)).comp
      tendsto_natCast_atTop_atTop).const_mul_atTop (div_pos hc (by linarith))))).congr_left
    (Eventually.of_forall fun j ↦ by linarith [sum_range_sub L j])

/-- Under the bounds of `isEquivalent_of_diff_bounds_rpow`, $\log L(j) / \log j \to \alpha + 1$. -/
theorem tendsto_log_div_log_of_diff_bounds_rpow {c α b₁ b₂ : ℝ} {L : ℕ → ℝ} (hc : 0 < c)
    (hα : 0 < α) (hL : ∀ᶠ k : ℕ in atTop,
      c * (k : ℝ) ^ α + b₁ ≤ L (k + 1) - L k ∧ L (k + 1) - L k ≤ c * (k : ℝ) ^ α + b₂) :
    Tendsto (fun j : ℕ ↦ Real.log (L j) / Real.log (j : ℝ)) atTop (𝓝 (α + 1)) :=
  tendsto_log_div_log_of_isEquivalent_const_mul_rpow (div_pos hc (by linarith)) (by linarith)
    (isEquivalent_of_diff_bounds_rpow hc hα hL)

/-- Under the bounds of `isEquivalent_of_diff_bounds_rpow`, $L(j + 1) / L(j) \to 1$. -/
theorem tendsto_succ_div_of_diff_bounds_rpow {c α b₁ b₂ : ℝ} {L : ℕ → ℝ} (hc : 0 < c)
    (hα : 0 < α) (hL : ∀ᶠ k : ℕ in atTop,
      c * (k : ℝ) ^ α + b₁ ≤ L (k + 1) - L k ∧ L (k + 1) - L k ≤ c * (k : ℝ) ^ α + b₂) :
    Tendsto (fun j : ℕ ↦ L (j + 1) / L j) atTop (𝓝 1) :=
  tendsto_succ_div_of_isEquivalent_const_mul_rpow (div_pos hc (by linarith))
    (isEquivalent_of_diff_bounds_rpow hc hα hL)

/-! ### 3. Weighted Harmonic and Logarithmic Partial Sums -/

/-- The harmonic sum $\sum_{k=1}^{n-1} 1/k$ is asymptotically equivalent to $\log n$. -/
theorem isEquivalent_sum_Ico_inv :
    (fun n : ℕ ↦ ∑ k ∈ Finset.Ico 1 n, (1 : ℝ) / (k : ℝ)) ~[atTop]
      fun n : ℕ ↦ Real.log (n : ℝ) := by
  rw [isEquivalent_iff_tendsto_one (tendsto_log_natCast_atTop.eventually_ne_atTop 0)]
  have hharm : ∀ n ≥ 1, (harmonic (n - 1) : ℝ) = ∑ k ∈ Finset.Ico 1 n, (1 : ℝ) / (k : ℝ) :=
    fun n hn ↦ by
      rw [harmonic_eq_sum_Icc, Rat.cast_sum,
        show Finset.Icc 1 (n - 1) = Finset.Ico 1 n by ext k; simp; omega]
      exact sum_congr rfl fun k _ ↦ by simp [one_div]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (add_zero (1 : ℝ) ▸
      (tendsto_const_nhds (x := (1 : ℝ))).add
        ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_log_natCast_atTop))
    ((eventually_ge_atTop 2).mono fun n hn ↦ ?_) ((eventually_ge_atTop 2).mono fun n hn ↦ ?_)
  · have hlog : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    simp only [Pi.div_apply]; rw [one_le_div hlog, ← hharm n (by omega)]
    have hle := log_add_one_le_harmonic (n - 1); rwa [Nat.sub_add_cancel (by omega)] at hle
  · have hlog : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    simp only [Pi.div_apply]; rw [← hharm n (by omega), div_le_iff₀ hlog,
      show (1 + 1 / Real.log (n : ℝ)) * Real.log (n : ℝ) = Real.log (n : ℝ) + 1 by
        field_simp [hlog.ne']]
    have hle : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n 1
    linarith [harmonic_le_one_add_log (n - 1),
      Real.log_le_log (Nat.cast_pos.mpr (by omega : 0 < n - 1)) hle]

/-- If $a(k) \sim r / k$ with $r > 0$, then $\sum_{k=0}^{n-1} a(k) \sim r \log n$. -/
theorem isEquivalent_sum_range_of_isEquivalent_inv {r : ℝ} {a : ℕ → ℝ} (hr : 0 < r)
    (ha : a ~[atTop] fun k : ℕ ↦ r / (k : ℝ)) :
    (fun n : ℕ ↦ ∑ k ∈ range n, a k) ~[atTop] fun n : ℕ ↦ r * Real.log (n : ℝ) := by
  let g : ℕ → ℝ := fun k ↦ if k = 0 then 0 else r / (k : ℝ)
  have hg_sum : (fun n : ℕ ↦ ∑ k ∈ range n, g k) ~[atTop] fun n : ℕ ↦ r * Real.log (n : ℝ) := by
    refine ((IsEquivalent.refl (u := fun _ : ℕ ↦ r) (l := atTop)).mul
      isEquivalent_sum_Ico_inv).congr_left <| (eventually_ge_atTop 1).mono fun n hn ↦ ?_
    simp only [Pi.mul_apply]
    rw [mul_sum, ← sum_range_add_sum_Ico g hn, show ∑ k ∈ range 1, g k = 0 by simp [g], zero_add]
    exact sum_congr rfl fun k hk ↦ by
      dsimp [g]; rw [ite_eq_right_iff.mpr fun h ↦ by have := (Finset.mem_Ico.mp hk).1; omega,
        mul_one_div]
  have hag : a ~[atTop] g := ha.congr_right <| (eventually_ge_atTop 1).mono fun k hk ↦ by
    dsimp [g]; exact (ite_eq_right_iff.mpr fun h ↦ by omega).symm
  exact (IsLittleO.isEquivalent ((hag.isLittleO.sum_range
    (fun k ↦ by dsimp [g]; split_ifs <;> positivity)
    (hg_sum.tendsto_atTop_iff.mpr (tendsto_log_natCast_atTop.const_mul_atTop hr))).congr'
    (Eventually.of_forall fun n ↦ by simp [sum_sub_distrib]) .rfl)).trans hg_sum

private lemma isRelAsymptotic_affine_sum_log {ε r c d : ℝ} {a : ℕ → ℝ}
    (hε : 0 ≤ ε) (hr : 0 < r) (hc : |c - 1| ≤ ε) (ha : a ~[atTop] fun k : ℕ ↦ r / (k : ℝ)) :
    IsRelAsymptotic atTop ε (fun n ↦ c * (∑ k ∈ range n, a k) + d)
      (fun n ↦ r * Real.log (n : ℝ)) := by
  have hrlog_top := tendsto_log_natCast_atTop.const_mul_atTop hr
  have hrlog_ne := hrlog_top.eventually_ne_atTop 0
  have hlim : Tendsto (fun n : ℕ ↦ (c * (∑ k ∈ range n, a k) + d) / (r * Real.log (n : ℝ)))
      atTop (𝓝 c) := by
    simpa [mul_one, add_zero, add_div, mul_div_assoc] using
      (((isEquivalent_iff_tendsto_one hrlog_ne).mp
        (isEquivalent_sum_range_of_isEquivalent_inv hr ha)).const_mul c).add
        ((tendsto_const_nhds (x := d)).div_atTop hrlog_top)
  exact (isRelAsymptotic_iff_forall_gt hε).mpr ⟨hrlog_ne, fun _ hδ ↦
    ((hlim.sub (tendsto_const_nhds (x := (1 : ℝ)))).abs.eventually
      (gt_mem_nhds (hc.trans_lt hδ))).mono fun _ hx ↦ hx.le⟩

/-- Two-sided weighted logarithmic partial-sum squeeze: if $(1 - \varepsilon) a_{\mathrm{lo}}(k)
\le x(k) \le (1 + \varepsilon) a_{\mathrm{hi}}(k)$ eventually ($\varepsilon \ge 0$) with
$a_{\mathrm{lo}}(k), a_{\mathrm{hi}}(k) \sim r / k$ ($r > 0$), then
`IsRelAsymptotic atTop ε (fun n ↦ ∑ k < n, x k) (fun n ↦ r * Real.log n)`. -/
theorem isRelAsymptotic_sum_range_log_of_bounds {ε r : ℝ} {x aLo aHi : ℕ → ℝ}
    (hε : 0 ≤ ε) (hr : 0 < r)
    (hx : ∀ᶠ k in atTop, (1 - ε) * aLo k ≤ x k ∧ x k ≤ (1 + ε) * aHi k)
    (hlo : aLo ~[atTop] fun k : ℕ ↦ r / (k : ℝ))
    (hhi : aHi ~[atTop] fun k : ℕ ↦ r / (k : ℝ)) :
    IsRelAsymptotic atTop ε (fun n ↦ ∑ k ∈ range n, x k) (fun n ↦ r * Real.log (n : ℝ)) := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp hx
  refine IsRelAsymptotic.of_sandwiched hε
    ((tendsto_log_natCast_atTop.const_mul_atTop hr).eventually_gt_atTop 0)
    (isRelAsymptotic_affine_sum_log hε hr (by rw [sub_sub_cancel_left, abs_neg, abs_of_nonneg hε])
      hlo (d := (∑ k ∈ range N, x k) - (1 - ε) * ∑ k ∈ range N, aLo k))
    (isRelAsymptotic_affine_sum_log hε hr (by rw [add_sub_cancel_left, abs_of_nonneg hε])
      hhi (d := (∑ k ∈ range N, x k) - (1 + ε) * ∑ k ∈ range N, aHi k)) <|
    (eventually_ge_atTop N).mono fun n hn ↦ ⟨?_, ?_⟩
  · have := mul_sum (Finset.Ico N n) aLo (1 - ε) ▸
      sum_le_sum fun k hk ↦ (hN k (Finset.mem_Ico.mp hk).1).1
    nlinarith [sum_range_add_sum_Ico aLo hn, sum_range_add_sum_Ico x hn]
  · have := mul_sum (Finset.Ico N n) aHi (1 + ε) ▸
      sum_le_sum fun k hk ↦ (hN k (Finset.mem_Ico.mp hk).1).2
    nlinarith [sum_range_add_sum_Ico aHi hn, sum_range_add_sum_Ico x hn]

/-! ### 4. Subsequence-to-Index and Continuous-Time Logarithmic Interpolation -/

private lemma exists_index_of_tendsto_atTop {u : ℕ → ℝ} (hu : Tendsto u atTop atTop) :
    ∃ ι : ℝ → ℕ, Tendsto ι atTop atTop ∧ ∀ᶠ t : ℝ in atTop, u (ι t) ≤ t ∧ t < u (ι t + 1) := by
  classical
  have hex : ∀ t : ℝ, ∃ N : ℕ, ∀ k ≥ N, t < u k := fun t ↦
    eventually_atTop.mp (hu.eventually_gt_atTop t)
  refine ⟨fun t ↦ Nat.findGreatest (fun j ↦ u j ≤ t) (Nat.find (hex t)), ?_, ?_⟩
  · rw [tendsto_atTop_atTop]; intro M; refine ⟨u M, fun t ht ↦ Nat.le_findGreatest ?_ ht⟩
    by_contra hlt; exact not_lt_of_ge ht (Nat.find_spec (hex t) M (le_of_not_ge hlt))
  · filter_upwards [eventually_ge_atTop (u 0)] with t ht
    set N := Nat.find (hex t); set j := Nat.findGreatest (fun j ↦ u j ≤ t) N
    refine ⟨Nat.findGreatest_spec (P := fun j ↦ u j ≤ t) (Nat.zero_le N) ht, ?_⟩
    by_cases hjN : j + 1 ≤ N
    · exact not_le.mp (Nat.findGreatest_is_greatest (lt_add_one j) hjN)
    · exact Nat.find_spec (hex t) (j + 1) (le_of_not_ge hjN)

private lemma tendsto_succ_div_log {f : ℕ → ℝ} {L : ℝ}
    (hf : Tendsto (fun n : ℕ ↦ f n / Real.log (n : ℝ)) atTop (𝓝 L)) :
    Tendsto (fun n : ℕ ↦ f (n + 1) / Real.log (n : ℝ)) atTop (𝓝 L) :=
  (mul_one L ▸ (hf.comp (tendsto_add_atTop_nat 1)).mul
    ((isEquivalent_iff_tendsto_one (tendsto_log_natCast_atTop.eventually_ne_atTop 0)).mp
      (isEquivalent_log_nat_add 1))).congr' <|
    ((tendsto_log_natCast_atTop.comp (tendsto_add_atTop_nat 1)).eventually_ne_atTop 0).mono
      fun n hn ↦ by simp only [Function.comp_apply, Pi.div_apply] at hn ⊢; field_simp [hn]

private lemma tendsto_log_div_of_index_Ico {α : Type*} {l : Filter α} {u : ℕ → ℝ} {ι : α → ℕ}
    {f : α → ℝ} {β : ℝ} (hlog : Tendsto (fun j : ℕ ↦ Real.log (u j) / Real.log (j : ℝ)) atTop (𝓝 β))
    (hu_pos : ∀ᶠ j in atTop, 0 < u j) (hι : Tendsto ι l atTop)
    (hIco : ∀ᶠ x in l, u (ι x) ≤ f x ∧ f x < u (ι x + 1)) :
    Tendsto (fun x ↦ Real.log (f x) / Real.log (ι x : ℝ)) l (𝓝 β) := by
  have hlp := hι.eventually (tendsto_log_natCast_atTop.eventually_gt_atTop 0)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (hlog.comp hι)
    ((tendsto_succ_div_log hlog).comp hι) ?_ ?_
  · filter_upwards [hIco, hι.eventually hu_pos, hlp] with x ⟨h1, _⟩ hup hlp
    exact div_le_div_of_nonneg_right (Real.log_le_log hup h1) hlp.le
  · filter_upwards [hIco, hι.eventually hu_pos, hlp] with x ⟨h1, h2⟩ hup hlp
    exact div_le_div_of_nonneg_right (Real.log_le_log (hup.trans_le h1) h2.le) hlp.le

/-- Subsequence-to-index logarithmic transfer: if $\log L(j) / \log j \to \beta > 0$,
`IsRelAsymptotic atTop ε Z (fun j ↦ β * Real.log j)` ($\varepsilon \ge 0$), and
$Z(j - 1) \le S(n) \le Z(j + 1)$ whenever $L(j) \le n < L(j + 1)$ eventually in $j$, then
`IsRelAsymptotic atTop ε S (fun n ↦ Real.log n)`. -/
theorem isRelAsymptotic_of_sandwiched_subseq {L : ℕ → ℕ} {S Z : ℕ → ℝ} {β ε : ℝ}
    (hβ : 0 < β) (hε : 0 ≤ ε)
    (hL : Tendsto (fun j : ℕ ↦ Real.log (L j : ℝ) / Real.log (j : ℝ)) atTop (𝓝 β))
    (hsand : ∀ᶠ j in atTop, ∀ n, L j ≤ n → n < L (j + 1) → Z (j - 1) ≤ S n ∧ S n ≤ Z (j + 1))
    (hZ : IsRelAsymptotic atTop ε Z (fun j : ℕ ↦ β * Real.log (j : ℝ))) :
    IsRelAsymptotic atTop ε S (fun n : ℕ ↦ Real.log (n : ℝ)) := by
  have hβlog_top := tendsto_log_natCast_atTop.const_mul_atTop hβ
  have hlogL_top : Tendsto (fun j : ℕ ↦ Real.log (L j : ℝ)) atTop atTop :=
    ((isEquivalent_iff_tendsto_one (hβlog_top.eventually_ne_atTop 0)).mpr <|
      (div_self hβ.ne' ▸ hL.div_const β).congr fun j ↦ by
        simp only [Pi.div_apply]; rw [div_mul_eq_div_div, div_right_comm]).tendsto_atTop_iff.mpr
      hβlog_top
  have hL_top : Tendsto (fun j : ℕ ↦ (L j : ℝ)) atTop atTop :=
    (Real.tendsto_exp_atTop.comp hlogL_top).congr' <| (hlogL_top.eventually_gt_atTop 0).mono
      fun j hj ↦ Real.exp_log <| (Nat.cast_nonneg (L j)).lt_of_ne' fun h0 ↦ by simp [h0] at hj
  obtain ⟨ι, hι_top, hι_Ico⟩ := exists_index_of_tendsto_atTop hL_top
  let idx : ℕ → ℕ := fun n ↦ ι (n : ℝ)
  have hidx_top : Tendsto idx atTop atTop := hι_top.comp tendsto_natCast_atTop_atTop
  have hidx_Ico := tendsto_natCast_atTop_atTop.eventually hι_Ico
  have hlog_n_eq : (fun n : ℕ ↦ β * Real.log (idx n : ℝ)) ~[atTop]
      fun n : ℕ ↦ Real.log (n : ℝ) :=
    IsEquivalent.symm <| (isEquivalent_iff_tendsto_one
      (hidx_top.eventually (hβlog_top.eventually_ne_atTop 0))).mpr <|
      (div_self hβ.ne' ▸ (tendsto_log_div_of_index_Ico hL (hL_top.eventually_gt_atTop 0)
        hidx_top hidx_Ico).div_const β).congr fun n ↦ by
        simp only [Pi.div_apply]; rw [div_mul_eq_div_div, div_right_comm]
  exact (IsRelAsymptotic.of_sandwiched hε (hidx_top.eventually (hβlog_top.eventually_gt_atTop 0))
    ((hZ.comp_tendsto ((tendsto_sub_atTop_nat 1).comp hidx_top)).trans_isEquivalent hε
      (((IsEquivalent.refl (u := fun _ : ℕ ↦ β) (l := atTop)).mul
        (isEquivalent_log_nat_sub 1)).comp_tendsto hidx_top))
    ((hZ.comp_tendsto ((tendsto_add_atTop_nat 1).comp hidx_top)).trans_isEquivalent hε
      (((IsEquivalent.refl (u := fun _ : ℕ ↦ β) (l := atTop)).mul
        (isEquivalent_log_nat_add 1)).comp_tendsto hidx_top)) <| by
      filter_upwards [hidx_top.eventually hsand, hidx_Ico] with n hn ⟨h1, h2⟩ using
        hn n (by exact_mod_cast h1) (by exact_mod_cast h2)).trans_isEquivalent hε hlog_n_eq

/-- Shifted-index and additive-offset version of `isRelAsymptotic_of_sandwiched_subseq`. -/
theorem isRelAsymptotic_shift_sub_of_sandwiched_subseq {L : ℕ → ℕ} {S Z : ℕ → ℝ} {β ε S₀ : ℝ}
    {n₀ : ℕ} (hβ : 0 < β) (hε : 0 ≤ ε)
    (hL : Tendsto (fun j : ℕ ↦ Real.log (L j : ℝ) / Real.log (j : ℝ)) atTop (𝓝 β))
    (hsand : ∀ᶠ j in atTop, ∀ n, L j ≤ n → n < L (j + 1) →
      S₀ + Z (j - 1) ≤ S (n₀ + n) ∧ S (n₀ + n) ≤ S₀ + Z (j + 1))
    (hZ : IsRelAsymptotic atTop ε Z (fun j : ℕ ↦ β * Real.log (j : ℝ))) :
    IsRelAsymptotic atTop ε (fun n ↦ S (n₀ + n) - S₀) (fun n : ℕ ↦ Real.log (n : ℝ)) :=
  isRelAsymptotic_of_sandwiched_subseq hβ hε hL (hsand.mono fun _ hj n h1 h2 ↦
    ⟨by linarith [(hj n h1 h2).1], by linarith [(hj n h1 h2).2]⟩) hZ

/-- If for every $\varepsilon > 0$ there exist $S_0 \in \mathbb{R}$ and $n_0 \in \mathbb{N}$ with
$n \mapsto S(n_0 + n) - S_0$ relatively $\varepsilon$-asymptotic to $\log n$, then
$S(n) / \log n \to 1$. -/
theorem tendsto_div_log_of_forall_isRelAsymptotic {S : ℕ → ℝ}
    (h : ∀ ε > 0, ∃ (S₀ : ℝ) (n₀ : ℕ),
      IsRelAsymptotic atTop ε (fun n ↦ S (n₀ + n) - S₀) (fun n : ℕ ↦ Real.log (n : ℝ))) :
    Tendsto (fun n : ℕ ↦ S n / Real.log (n : ℝ)) atTop (𝓝 1) :=
  tendsto_div_one_of_forall_isRelAsymptotic fun ε hε ↦ by
    obtain ⟨S₀, n₀, hrel⟩ := h ε hε
    have hadd := (hrel.add_const_of_tendsto_abs_atTop hε.le
      (tendsto_abs_atTop_atTop.comp tendsto_log_natCast_atTop) S₀).congr
      (Eventually.of_forall fun _ ↦ sub_add_cancel _ _) EventuallyEq.rfl
    exact ((hadd.comp_tendsto (tendsto_sub_atTop_nat n₀)).congr
      ((eventually_ge_atTop n₀).mono fun n hn ↦ by simp [Nat.add_sub_of_le hn])
      EventuallyEq.rfl).trans_isEquivalent hε.le (isEquivalent_log_nat_sub n₀)

/-- Continuous-time logarithmic interpolation across renewal epochs: if $\tau(n) / n \to c > 0$,
$S_{\mathrm{disc}}(n) / \log n \to L$, and $S_{\mathrm{cont}}(t)$ is eventually sandwiched between
$S_{\mathrm{disc}}(n)$ and $S_{\mathrm{disc}}(n + 1)$ on $[\tau(n), \tau(n + 1))$, then
$S_{\mathrm{cont}}(t) / \log t \to L$ as $t \to +\infty$. -/
theorem tendsto_div_log_real_of_renewal {τ : ℕ → ℝ} {sDisc : ℕ → ℝ} {sCont : ℝ → ℝ}
    {c L : ℝ} (hc : 0 < c) (hτ : Tendsto (fun n : ℕ ↦ τ n / (n : ℝ)) atTop (𝓝 c))
    (hS : Tendsto (fun n : ℕ ↦ sDisc n / Real.log (n : ℝ)) atTop (𝓝 L))
    (hsand : ∀ᶠ n in atTop, ∀ t, τ n ≤ t → t < τ (n + 1) →
      min (sDisc n) (sDisc (n + 1)) ≤ sCont t ∧ sCont t ≤ max (sDisc n) (sDisc (n + 1))) :
    Tendsto (fun t : ℝ ↦ sCont t / Real.log t) atTop (𝓝 L) := by
  have hτ_eq : τ ~[atTop] fun n : ℕ ↦ c * (n : ℝ) :=
    (isEquivalent_iff_tendsto_one <| (eventually_ge_atTop 1).mono fun n hn ↦
      (mul_pos hc (Nat.cast_pos.mpr hn)).ne').mpr <| (div_self hc.ne' ▸ hτ.div_const c).congr' <|
      (eventually_ge_atTop 1).mono fun n hn ↦ by
        simp only [Pi.div_apply]; field_simp [hc.ne', (Nat.cast_pos (α := ℝ).mpr hn).ne']
  have hτ_top := hτ_eq.tendsto_atTop_iff.mpr (tendsto_natCast_atTop_atTop.const_mul_atTop hc)
  have hlogτ := tendsto_log_div_log_of_isEquivalent_const_mul_rpow hc zero_lt_one
    (hτ_eq.congr_right (Eventually.of_forall fun _ ↦ by simp only [Real.rpow_one]))
  obtain ⟨ι, hι_top, hι_Ico⟩ := exists_index_of_tendsto_atTop hτ_top
  have hlp_ev := hι_top.eventually (tendsto_log_natCast_atTop.eventually_gt_atTop 0)
  have hlog_rat := tendsto_log_div_of_index_Ico hlogτ (hτ_top.eventually_gt_atTop 0) hι_top hι_Ico
  have hS_ι : Tendsto (fun t : ℝ ↦ sCont t / Real.log (ι t : ℝ)) atTop (𝓝 L) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (min_self L ▸ (hS.comp hι_top).min ((tendsto_succ_div_log hS).comp hι_top))
      (max_self L ▸ (hS.comp hι_top).max ((tendsto_succ_div_log hS).comp hι_top))
      (by filter_upwards [hι_top.eventually hsand, hι_Ico, hlp_ev] with t ht ⟨h1, h2⟩ hlp
          simpa [min_div_div_right hlp.le] using div_le_div_of_nonneg_right (ht t h1 h2).1 hlp.le)
      (by filter_upwards [hι_top.eventually hsand, hι_Ico, hlp_ev] with t ht ⟨h1, h2⟩ hlp
          simpa [max_div_div_right hlp.le] using div_le_div_of_nonneg_right (ht t h1 h2).2 hlp.le)
  exact (div_one L ▸ hS_ι.div hlog_rat one_ne_zero).congr' <|
    (hlp_ev.mono fun _ h ↦ h.ne').mono fun t hlp ↦ by simp only [Pi.div_apply]; field_simp [hlp]

end Asymptotics
