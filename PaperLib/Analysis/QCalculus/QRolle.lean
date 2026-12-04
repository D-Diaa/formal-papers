module

public import PaperLib.Analysis.QCalculus.Basic
public import PaperLib.Analysis.QCalculus.QFractional

import Mathlib.Topology.Order.IntermediateValue

/-!
# Jackson $q$-Integration by Parts, $q$-Rolle Theorem, and $q$-Power Difference Bounds

Extends `PaperLib.Analysis.QCalculus.Basic` and `PaperLib.Analysis.QCalculus.QFractional`
with:

- `QCalculus.jacksonIntegralInterval`: the definite Jackson $q$-integral
  $\int_a^b f(t)\,\mathrm{d}_q t = \int_0^b f(t)\,\mathrm{d}_q t - \int_0^a f(t)\,\mathrm{d}_q t$
  over any normed field `𝕜`, together with interval additivity, geometric step evaluation,
  triangle inequality, and $q$-integration by parts on $[0, b]$ and $[a, b]$;
- `QCalculus.exists_qDeriv_eq_zero_of_eq`: the $q$-Rolle theorem on $q$-invariant intervals $[0, b]$
  for $0 < q < 1$ and $b > 0$;
- `QCalculus.qGammaReal_one_sub_div_rpow_le` and monotonicity, peeling, and scaling estimates for
  `QCalculus.qSubPow q t u (-α)`;
- `QCalculus.qFracIntFrom`, `QCalculus.riemannLiouvilleQDerivFrom`, and
  `QCalculus.caputoQDerivFrom`: Riemann–Liouville and Caputo $q$-fractional operators anchored at
  an arbitrary lower limit $a$, together with their reduction to `QCalculus.qFracInt` and
  `QCalculus.caputoQDeriv` at $a = 0$.

## Main declarations

* `QCalculus.jacksonIntegralInterval`, `QCalculus.jacksonIntegralInterval_geom_step`,
  `QCalculus.jacksonIntegral_mul_qDeriv_left`, `QCalculus.jacksonIntegral_mul_qDeriv_right`,
  `QCalculus.jacksonIntegralInterval_mul_qDeriv_left`,
  `QCalculus.jacksonIntegralInterval_mul_qDeriv_right`: interval Jackson $q$-integral and
  $q$-integration by parts.
* `QCalculus.exists_qDeriv_eq_zero_of_eq`: $q$-Rolle theorem on $[0, b]$.
* `QCalculus.qGammaReal_one_sub_div_rpow_le`, `QCalculus.qSubPow_peel`,
  `QCalculus.qSubPow_self_mul`, `QCalculus.qSubPow_neg_alpha_mono`,
  `QCalculus.qSubPow_neg_alpha_strictMono`, `QCalculus.qSubPow_neg_alpha_gt_rpow`: real $q$-gamma
  and asymmetric $q$-power difference estimates.
* `QCalculus.qFracIntFrom`, `QCalculus.riemannLiouvilleQDerivFrom`,
  `QCalculus.caputoQDerivFrom`, `QCalculus.caputoQDerivFrom_zero_of_lt_one`: lower-limit-$a$
  $q$-fractional operators and first-order Caputo reduction at $a = 0$.
-/

open Filter Set Topology

namespace QCalculus

private lemma tendsto_const_mul_pow_zero {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (c : ℝ) :
    Tendsto (fun n : ℕ ↦ c * q ^ n) atTop (nhds 0) := by
  have hnorm : ‖q‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_pos hq0]
    exact hq1
  simpa using (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hnorm).const_mul c

/-! ### Interval Jackson $q$-Integral and $q$-Integration by Parts -/

section IntervalIntegral

variable {𝕜 : Type*} [NormedField 𝕜]

/-- Definite Jackson $q$-integral $\int_a^b f(t)\,\mathrm{d}_q t =
\int_0^b f(t)\,\mathrm{d}_q t - \int_0^a f(t)\,\mathrm{d}_q t$ over a normed field `𝕜`. -/
@[expose]
public noncomputable def jacksonIntegralInterval (q : 𝕜) (f : 𝕜 → 𝕜) (a b : 𝕜) : 𝕜 :=
  jacksonIntegral q f b - jacksonIntegral q f a

/-- Defining formula for `QCalculus.jacksonIntegralInterval`. -/
public theorem jacksonIntegralInterval_def (q : 𝕜) (f : 𝕜 → 𝕜) (a b : 𝕜) :
    jacksonIntegralInterval q f a b = jacksonIntegral q f b - jacksonIntegral q f a := rfl

@[simp, grind =]
public theorem jacksonIntegralInterval_zero_left (q : 𝕜) (f : 𝕜 → 𝕜) (b : 𝕜) :
    jacksonIntegralInterval q f 0 b = jacksonIntegral q f b := by
  simp [jacksonIntegralInterval_def]

@[simp, grind =]
public theorem jacksonIntegralInterval_same (q : 𝕜) (f : 𝕜 → 𝕜) (a : 𝕜) :
    jacksonIntegralInterval q f a a = 0 := by
  simp [jacksonIntegralInterval_def]

/-- Interval additivity $\int_a^b f\,\mathrm{d}_q t = \int_a^c f\,\mathrm{d}_q t +
\int_c^b f\,\mathrm{d}_q t$. -/
public theorem jacksonIntegralInterval_add_adjacent (q : 𝕜) (f : 𝕜 → 𝕜) (a c b : 𝕜) :
    jacksonIntegralInterval q f a b =
      jacksonIntegralInterval q f a c + jacksonIntegralInterval q f c b := by
  simp [jacksonIntegralInterval_def]

public theorem jacksonIntegral_const_mul (q c : 𝕜) (f : 𝕜 → 𝕜) (a : 𝕜) :
    jacksonIntegral q (fun t ↦ c * f t) a = c * jacksonIntegral q f a := by
  rw [jacksonIntegral_def, jacksonIntegral_def]
  have h : (fun n : ℕ ↦ q ^ n * (c * f (a * q ^ n))) =
      fun n : ℕ ↦ c * (q ^ n * f (a * q ^ n)) := by ext n; ring
  rw [h, tsum_mul_left]
  ring

public theorem jacksonIntegralInterval_const_mul (q c : 𝕜) (f : 𝕜 → 𝕜) (a b : 𝕜) :
    jacksonIntegralInterval q (fun t ↦ c * f t) a b =
      c * jacksonIntegralInterval q f a b := by
  rw [jacksonIntegralInterval_def, jacksonIntegralInterval_def, jacksonIntegral_const_mul,
    jacksonIntegral_const_mul]
  ring

/-- Single-step geometric evaluation $\int_{qt}^t f(s)\,\mathrm{d}_q s = (1 - q) t f(t)$. -/
public theorem jacksonIntegralInterval_geom_step {q t : 𝕜} (f : 𝕜 → 𝕜)
    (hf : Summable fun n : ℕ ↦ q ^ n * f (t * q ^ n)) :
    jacksonIntegralInterval q f (q * t) t = (1 - q) * t * f t := by
  rw [jacksonIntegralInterval_def, jacksonIntegral_def, jacksonIntegral_def]
  have hshift :
      q * ∑' n : ℕ, q ^ n * f (q * t * q ^ n) =
        ∑' n : ℕ, q ^ (n + 1) * f (t * q ^ (n + 1)) := by
    rw [← tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    have h1 : q * t * q ^ n = t * (q ^ n * q) := by ring
    rw [pow_succ, h1]
    ring
  calc
    (1 - q) * t * ∑' n : ℕ, q ^ n * f (t * q ^ n) -
        (1 - q) * (q * t) * ∑' n : ℕ, q ^ n * f (q * t * q ^ n)
      = (1 - q) * t * (q ^ 0 * f (t * q ^ 0) +
          ∑' n : ℕ, q ^ (n + 1) * f (t * q ^ (n + 1))) -
          (1 - q) * t * (q * ∑' n : ℕ, q ^ n * f (q * t * q ^ n)) := by
        rw [hf.tsum_eq_zero_add]
        ring
    _ = (1 - q) * t * f t := by
        rw [hshift]
        simp only [pow_zero, one_mul]
        ring_nf

end IntervalIntegral

/-- Triangle inequality $\left|\int_0^b f(t)\,\mathrm{d}_q t\right| \le
\int_0^b |f(t)|\,\mathrm{d}_q t$ for $0 < q < 1$ and $0 \le b$. -/
public theorem abs_jacksonIntegral_le {q b : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hb : 0 ≤ b)
    {f : ℝ → ℝ} (hf : Summable fun n : ℕ ↦ q ^ n * |f (b * q ^ n)|) :
    |jacksonIntegral q f b| ≤ jacksonIntegral q (fun t ↦ |f t|) b := by
  rw [jacksonIntegral_def, jacksonIntegral_def, abs_mul, abs_mul,
    abs_of_pos (sub_pos.mpr hq1), abs_of_nonneg hb]
  refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (sub_pos.mpr hq1).le hb)
  have hnorm : Summable fun n : ℕ ↦ ‖q ^ n * f (b * q ^ n)‖ := by
    refine hf.congr fun n ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hq0.le n)]
  calc
    |∑' n : ℕ, q ^ n * f (b * q ^ n)|
      ≤ ∑' n : ℕ, |q ^ n * f (b * q ^ n)| := norm_tsum_le_tsum_norm hnorm
    _ = ∑' n : ℕ, q ^ n * |f (b * q ^ n)| := by
      congr 1
      ext n
      rw [abs_mul, abs_of_nonneg (pow_nonneg hq0.le n)]

private lemma exists_bound_geom_of_continuousAt {q b : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {u : ℝ → ℝ} (hu0 : ContinuousAt u 0) :
    ∃ M ≥ 0, ∀ n : ℕ, |u (b * q ^ n)| ≤ M := by
  have hlim : Tendsto (fun n : ℕ ↦ u (b * q ^ n)) atTop (nhds (u 0)) :=
    hu0.tendsto.comp (tendsto_const_mul_pow_zero hq0 hq1 b)
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hlim 1 zero_lt_one
  let S := Finset.range (N + 1)
  have hS : S.Nonempty := ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ N)⟩
  let M := max (|u 0| + 1) (S.sup' hS (fun n ↦ |u (b * q ^ n)|))
  refine ⟨M, le_trans (by positivity) (le_max_left _ _), fun n ↦ ?_⟩
  by_cases hn : n ≤ N
  · exact le_trans (Finset.le_sup' (fun k ↦ |u (b * q ^ k)|)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hn))) (le_max_right _ _)
  · push Not at hn
    have hdist := hN n hn.le
    rw [Real.dist_eq] at hdist
    have habs : |u (b * q ^ n)| ≤ |u 0| + 1 := by
      have := abs_sub_abs_le_abs_sub (u (b * q ^ n)) (u 0)
      linarith
    exact habs.trans (le_max_left _ _)

private lemma summable_pow_bounded {q c : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {a : ℕ → ℝ} (ha : ∀ n : ℕ, |a n| ≤ c * q ^ n) :
    Summable a :=
  Summable.of_norm_bounded ((summable_geometric_of_lt_one hq0.le hq1).mul_left c) fun n ↦ by
    simpa [Real.norm_eq_abs] using ha n

/-- Jackson $q$-integration by parts on $[0, b]$ (first form):
$\int_0^b g(t)\,D_q f(t)\,\mathrm{d}_q t = (fg)(b) - (fg)(0) -
\int_0^b f(qt)\,D_q g(t)\,\mathrm{d}_q t$. -/
public theorem jacksonIntegral_mul_qDeriv_left {q b : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hb : 0 < b)
    {f g : ℝ → ℝ} (hf0 : ContinuousAt f 0) (hg0 : ContinuousAt g 0)
    (hdf : ∃ C ≥ 0, ∀ n : ℕ, |qDeriv q f (b * q ^ n)| ≤ C)
    (hdg : ∃ C ≥ 0, ∀ n : ℕ, |qDeriv q g (b * q ^ n)| ≤ C) :
    jacksonIntegral q (fun t ↦ g t * qDeriv q f t) b =
      f b * g b - f 0 * g 0 - jacksonIntegral q (fun t ↦ f (q * t) * qDeriv q g t) b := by
  obtain ⟨Cf, _, hCf⟩ := hdf
  obtain ⟨Cg, _, hCg⟩ := hdg
  obtain ⟨Mf, hMf0, hMf⟩ := exists_bound_geom_of_continuousAt (b := b) hq0 hq1 hf0
  obtain ⟨Mg, hMg0, hMg⟩ := exists_bound_geom_of_continuousAt (b := b) hq0 hq1 hg0
  have hnorm : ‖q‖ < 1 := by rw [Real.norm_eq_abs, abs_of_pos hq0]; exact hq1
  let u : ℕ → ℝ := fun n ↦ q ^ n * (g (b * q ^ n) * qDeriv q f (b * q ^ n))
  let v : ℕ → ℝ := fun n ↦ q ^ n * (f (q * (b * q ^ n)) * qDeriv q g (b * q ^ n))
  have hu_sum : Summable u := by
    refine summable_pow_bounded (c := Mg * Cf) hq0 hq1 fun n ↦ ?_
    dsimp only [u]
    rw [abs_mul, abs_mul, abs_of_pos (pow_pos hq0 n)]
    calc
      q ^ n * (|g (b * q ^ n)| * |qDeriv q f (b * q ^ n)|)
        ≤ q ^ n * (Mg * Cf) :=
        mul_le_mul_of_nonneg_left (mul_le_mul (hMg n) (hCf n) (abs_nonneg _) hMg0)
          (pow_nonneg hq0.le n)
      _ = Mg * Cf * q ^ n := by ring
  have hv_sum : Summable v := by
    refine summable_pow_bounded (c := Mf * Cg) hq0 hq1 fun n ↦ ?_
    have hq_shift : q * (b * q ^ n) = b * q ^ (n + 1) := by rw [pow_succ']; ring
    dsimp only [v]
    rw [abs_mul, abs_mul, abs_of_pos (pow_pos hq0 n), hq_shift]
    calc
      q ^ n * (|f (b * q ^ (n + 1))| * |qDeriv q g (b * q ^ n)|)
        ≤ q ^ n * (Mf * Cg) :=
        mul_le_mul_of_nonneg_left (mul_le_mul (hMf (n + 1)) (hCg n) (abs_nonneg _) hMf0)
          (pow_nonneg hq0.le n)
      _ = Mf * Cg * q ^ n := by ring
  have hprod_sum : Summable fun n : ℕ ↦ q ^ n * qDeriv q (fun t ↦ f t * g t) (b * q ^ n) := by
    refine (hu_sum.add hv_sum).congr fun n ↦ ?_
    have hne : b * q ^ n ≠ 0 := mul_ne_zero hb.ne' (pow_ne_zero n hq0.ne')
    dsimp only [u, v]
    rw [qDeriv_mul q f g hne]
    ring
  have hftc := jacksonIntegral_qDeriv_of_continuousAt_zero hnorm (hf0.mul hg0) hprod_sum
  simp only [jacksonIntegral_def] at hftc ⊢
  have htsum_eq : (∑' n : ℕ, q ^ n * qDeriv q (fun t ↦ f t * g t) (b * q ^ n)) =
      (∑' n : ℕ, u n) + ∑' n : ℕ, v n := by
    rw [← hu_sum.tsum_add hv_sum]
    refine tsum_congr fun n ↦ ?_
    have hne : b * q ^ n ≠ 0 := mul_ne_zero hb.ne' (pow_ne_zero n hq0.ne')
    dsimp only [u, v]
    rw [qDeriv_mul q f g hne]
    ring
  have hfg : f * g = fun t ↦ f t * g t := rfl
  rw [hfg, htsum_eq] at hftc
  change (1 - q) * b * ((∑' n, u n) + ∑' n, v n) = f b * g b - f 0 * g 0 at hftc
  change (1 - q) * b * ∑' n, u n = f b * g b - f 0 * g 0 - (1 - q) * b * ∑' n, v n
  linarith

/-- Jackson $q$-integration by parts on $[0, b]$ (second form):
$\int_0^b g(qt)\,D_q f(t)\,\mathrm{d}_q t = (fg)(b) - (fg)(0) -
\int_0^b f(t)\,D_q g(t)\,\mathrm{d}_q t$. -/
public theorem jacksonIntegral_mul_qDeriv_right {q b : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hb : 0 < b)
    {f g : ℝ → ℝ} (hf0 : ContinuousAt f 0) (hg0 : ContinuousAt g 0)
    (hdf : ∃ C ≥ 0, ∀ n : ℕ, |qDeriv q f (b * q ^ n)| ≤ C)
    (hdg : ∃ C ≥ 0, ∀ n : ℕ, |qDeriv q g (b * q ^ n)| ≤ C) :
    jacksonIntegral q (fun t ↦ g (q * t) * qDeriv q f t) b =
      f b * g b - f 0 * g 0 - jacksonIntegral q (fun t ↦ f t * qDeriv q g t) b := by
  have h := jacksonIntegral_mul_qDeriv_left hq0 hq1 hb hg0 hf0 hdg hdf
  have hcomm1 : (fun t ↦ f t * qDeriv q g t) = (fun t ↦ qDeriv q g t * f t) := by
    ext t; ring
  have hcomm2 : (fun t ↦ g (q * t) * qDeriv q f t) = (fun t ↦ qDeriv q f t * g (q * t)) := by
    ext t; ring
  linarith

/-- Jackson $q$-integration by parts on $[a, b]$ ($0 \le a < b$, first form):
$\int_a^b g(t)\,D_q f(t)\,\mathrm{d}_q t = (fg)(b) - (fg)(a) -
\int_a^b f(qt)\,D_q g(t)\,\mathrm{d}_q t$. -/
theorem jacksonIntegralInterval_mul_qDeriv_left {q a b : ℝ}
    (hq0 : 0 < q) (hq1 : q < 1) (ha : 0 ≤ a) (hab : a < b)
    {f g : ℝ → ℝ} (hf0 : ContinuousAt f 0) (hg0 : ContinuousAt g 0)
    (hdf : ∀ x ∈ ({a, b} : Set ℝ), 0 < x → ∃ C ≥ 0, ∀ n : ℕ, |qDeriv q f (x * q ^ n)| ≤ C)
    (hdg : ∀ x ∈ ({a, b} : Set ℝ), 0 < x → ∃ C ≥ 0, ∀ n : ℕ, |qDeriv q g (x * q ^ n)| ≤ C) :
    jacksonIntegralInterval q (fun t ↦ g t * qDeriv q f t) a b =
      f b * g b - f a * g a -
        jacksonIntegralInterval q (fun t ↦ f (q * t) * qDeriv q g t) a b := by
  have hb_pos : 0 < b := lt_of_le_of_lt ha hab
  have hb_ibp := jacksonIntegral_mul_qDeriv_left hq0 hq1 hb_pos hf0 hg0
    (hdf b (by simp) hb_pos) (hdg b (by simp) hb_pos)
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · simpa [jacksonIntegralInterval_zero_left] using hb_ibp
  · have ha_ibp := jacksonIntegral_mul_qDeriv_left hq0 hq1 ha_pos hf0 hg0
      (hdf a (by simp) ha_pos) (hdg a (by simp) ha_pos)
    rw [jacksonIntegralInterval_def, jacksonIntegralInterval_def, hb_ibp, ha_ibp]
    ring

/-- Jackson $q$-integration by parts on $[a, b]$ ($0 \le a < b$, second form):
$\int_a^b g(qt)\,D_q f(t)\,\mathrm{d}_q t = (fg)(b) - (fg)(a) -
\int_a^b f(t)\,D_q g(t)\,\mathrm{d}_q t$. -/
theorem jacksonIntegralInterval_mul_qDeriv_right {q a b : ℝ}
    (hq0 : 0 < q) (hq1 : q < 1) (ha : 0 ≤ a) (hab : a < b)
    {f g : ℝ → ℝ} (hf0 : ContinuousAt f 0) (hg0 : ContinuousAt g 0)
    (hdf : ∀ x ∈ ({a, b} : Set ℝ), 0 < x → ∃ C ≥ 0, ∀ n : ℕ, |qDeriv q f (x * q ^ n)| ≤ C)
    (hdg : ∀ x ∈ ({a, b} : Set ℝ), 0 < x → ∃ C ≥ 0, ∀ n : ℕ, |qDeriv q g (x * q ^ n)| ≤ C) :
    jacksonIntegralInterval q (fun t ↦ g (q * t) * qDeriv q f t) a b =
      f b * g b - f a * g a -
        jacksonIntegralInterval q (fun t ↦ f t * qDeriv q g t) a b := by
  have hb_pos : 0 < b := lt_of_le_of_lt ha hab
  have hb_ibp := jacksonIntegral_mul_qDeriv_right hq0 hq1 hb_pos hf0 hg0
    (hdf b (by simp) hb_pos) (hdg b (by simp) hb_pos)
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · simpa [jacksonIntegralInterval_zero_left] using hb_ibp
  · have ha_ibp := jacksonIntegral_mul_qDeriv_right hq0 hq1 ha_pos hf0 hg0
      (hdf a (by simp) ha_pos) (hdg a (by simp) ha_pos)
    rw [jacksonIntegralInterval_def, jacksonIntegralInterval_def, hb_ibp, ha_ibp]
    ring

/-! ### The $q$-Rolle Theorem on $[0, b]$ -/

/-- The $q$-Rolle theorem on a $q$-invariant interval $[0, b]$: if $0 < q < 1$, $b > 0$,
$f$ is continuous on $[0, b]$, and $f(0) = f(b)$, then there exists $\xi \in (0, b)$ such that
$D_q f(\xi) = 0$. -/
theorem exists_qDeriv_eq_zero_of_eq {q b : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hb : 0 < b)
    {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 b)) (hfab : f 0 = f b) :
    ∃ ξ ∈ Ioo 0 b, qDeriv q f ξ = 0 := by
  let g : ℝ → ℝ := fun t ↦ f t - f (q * t)
  have hmem : ∀ {t : ℝ}, t ∈ Icc 0 b → q * t ∈ Icc 0 b := by
    intro t ⟨ht0, htb⟩
    exact ⟨mul_nonneg hq0.le ht0, by nlinarith⟩
  have hg : ContinuousOn g (Icc 0 b) :=
    hf.sub (hf.comp (continuous_const.mul continuous_id).continuousOn (fun _ ht ↦ hmem ht))
  have hgeom_mem : ∀ k : ℕ, b * q ^ k ∈ Icc 0 b := by
    intro k
    refine ⟨mul_nonneg hb.le (pow_nonneg hq0.le k), ?_⟩
    have := pow_le_one₀ hq0.le hq1.le (n := k)
    nlinarith
  have hsum_tendsto :
      Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N, g (b * q ^ k)) atTop (nhds 0) := by
    have hsum : (fun N : ℕ ↦ ∑ k ∈ Finset.range N, g (b * q ^ k)) =
        fun N : ℕ ↦ f 0 - f (b * q ^ N) := by
      ext N
      have h1 : ∀ k : ℕ, g (b * q ^ k) = f (b * q ^ k) - f (b * q ^ (k + 1)) := by
        intro k
        dsimp only [g]
        rw [pow_succ']
        ring_nf
      simp_rw [h1]
      rw [Finset.sum_range_sub' (fun k ↦ f (b * q ^ k)) N, pow_zero, mul_one, hfab]
    rw [hsum]
    have hf0 : ContinuousWithinAt f (Icc 0 b) 0 := hf 0 (left_mem_Icc.mpr hb.le)
    have hlim : Tendsto (fun N : ℕ ↦ b * q ^ N) atTop (nhdsWithin 0 (Icc 0 b)) := by
      rw [tendsto_nhdsWithin_iff]
      exact ⟨tendsto_const_mul_pow_zero hq0 hq1 b, Eventually.of_forall hgeom_mem⟩
    simpa using (tendsto_const_nhds (x := f 0)).sub (hf0.tendsto.comp hlim)
  by_cases hall : ∀ k : ℕ, g (b * q ^ k) = 0
  · refine ⟨b * q, ⟨mul_pos hb hq0, by nlinarith⟩, ?_⟩
    have hne : b * q ≠ 0 := mul_ne_zero hb.ne' hq0.ne'
    rw [qDeriv_of_ne_zero hne]
    have h1 := hall 1
    rw [pow_one] at h1
    dsimp only [g] at h1
    rw [h1, zero_div]
  · push Not at hall
    obtain ⟨k₀, hk₀⟩ := hall
    have hpos : ∃ k₁ : ℕ, 0 < g (b * q ^ k₁) := by
      by_contra! hnonpos
      have hk₀_neg : g (b * q ^ k₀) < 0 := lt_of_le_of_ne (hnonpos k₀) hk₀
      have hev : ∀ᶠ N in atTop, ∑ k ∈ Finset.range N, g (b * q ^ k) ≤ g (b * q ^ k₀) := by
        filter_upwards [eventually_ge_atTop (k₀ + 1)] with N hN
        have hle := Finset.single_le_sum (f := fun k ↦ -g (b * q ^ k))
          (fun k _ ↦ neg_nonneg.mpr (hnonpos k)) (Finset.mem_range.mpr hN)
        simp only [Finset.sum_neg_distrib] at hle
        linarith
      linarith [le_of_tendsto hsum_tendsto hev]
    have hneg : ∃ k₂ : ℕ, g (b * q ^ k₂) < 0 := by
      by_contra! hnonneg
      have hk₀_pos : 0 < g (b * q ^ k₀) := lt_of_le_of_ne (hnonneg k₀) hk₀.symm
      have hev : ∀ᶠ N in atTop, g (b * q ^ k₀) ≤ ∑ k ∈ Finset.range N, g (b * q ^ k) := by
        filter_upwards [eventually_ge_atTop (k₀ + 1)] with N hN
        exact Finset.single_le_sum (fun k _ ↦ hnonneg k) (Finset.mem_range.mpr hN)
      linarith [ge_of_tendsto hsum_tendsto hev]
    obtain ⟨k₁, hk₁⟩ := hpos
    obtain ⟨k₂, hk₂⟩ := hneg
    have hne_pts : b * q ^ k₁ ≠ b * q ^ k₂ := fun heq ↦ by
      rw [heq] at hk₁
      linarith
    have hroot : ∀ {x y : ℝ}, x ∈ Icc 0 b → y ∈ Icc 0 b → x < y →
        (g x < 0 ∧ 0 < g y ∨ 0 < g x ∧ g y < 0) → ∃ ξ ∈ Ioo 0 b, g ξ = 0 := by
      intro x y hx hy hxy hsigns
      have hg_sub : ContinuousOn g (Icc x y) := hg.mono (Icc_subset_Icc hx.1 hy.2)
      obtain ⟨ξ, hξ_mem, hξ⟩ : ∃ ξ ∈ Icc x y, g ξ = 0 := by
        rcases hsigns with ⟨hx_neg, hy_pos⟩ | ⟨hx_pos, hy_neg⟩
        · exact intermediate_value_Icc hxy.le hg_sub ⟨hx_neg.le, hy_pos.le⟩
        · exact intermediate_value_Icc' hxy.le hg_sub ⟨hy_neg.le, hx_pos.le⟩
      have hξ_ne_x : ξ ≠ x := fun h ↦ by
        rw [h] at hξ
        rcases hsigns with ⟨h1, _⟩ | ⟨h1, _⟩ <;> linarith
      have hξ_ne_y : ξ ≠ y := fun h ↦ by
        rw [h] at hξ
        rcases hsigns with ⟨_, h2⟩ | ⟨_, h2⟩ <;> linarith
      refine ⟨ξ, ⟨lt_of_le_of_lt hx.1 (lt_of_le_of_ne hξ_mem.1 hξ_ne_x.symm),
        lt_of_lt_of_le (lt_of_le_of_ne hξ_mem.2 hξ_ne_y) hy.2⟩, hξ⟩
    obtain ⟨ξ, hξ_mem, hξ⟩ : ∃ ξ ∈ Ioo 0 b, g ξ = 0 := by
      rcases lt_or_gt_of_ne hne_pts with hlt | hgt
      · exact hroot (hgeom_mem k₁) (hgeom_mem k₂) hlt (Or.inr ⟨hk₁, hk₂⟩)
      · exact hroot (hgeom_mem k₂) (hgeom_mem k₁) hgt (Or.inl ⟨hk₂, hk₁⟩)
    refine ⟨ξ, hξ_mem, ?_⟩
    rw [qDeriv_of_ne_zero hξ_mem.1.ne']
    dsimp only [g] at hξ
    rw [hξ, zero_div]

/-! ### Real $q$-Gamma and Asymmetric $q$-Power Difference Bounds -/

private lemma norm_real_lt_one {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) : ‖q‖ < 1 := by
  rw [Real.norm_of_nonneg hq0.le]
  exact hq1

private lemma qPochhammerInf_pos_of_lt_one {q a : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (ha0 : 0 ≤ a) (ha1 : a < 1) :
    0 < TauCeti.qPochhammerInf a q := by
  have hq : ‖q‖ < 1 := norm_real_lt_one hq0 hq1
  have hne : TauCeti.qPochhammerInf a q ≠ 0 := by
    refine TauCeti.qPochhammerInf_ne_zero hq fun k hk ↦ ?_
    linarith [(mul_le_of_le_one_right ha0 (pow_le_one₀ (n := k) hq0.le hq1.le)).trans_lt ha1]
  have hnn : 0 ≤ TauCeti.qPochhammerInf a q :=
    ge_of_tendsto (TauCeti.tendsto_qPochhammer hq a)
      (Eventually.of_forall fun m ↦ (TauCeti.qPochhammer_pos ha1 hq0.le hq1.le m).le)
  exact lt_of_le_of_ne hnn hne.symm

private lemma ofReal_qPochhammerInf {a q : ℝ} (hq : ‖q‖ < 1) :
    ((TauCeti.qPochhammerInf a q : ℝ) : ℂ) = TauCeti.qPochhammerInf (a : ℂ) (q : ℂ) := by
  have h1 : Tendsto (fun m : ℕ ↦ ((TauCeti.qPochhammer a q m : ℝ) : ℂ)) atTop
      (𝓝 ((TauCeti.qPochhammerInf a q : ℝ) : ℂ)) :=
    (Complex.continuous_ofReal.tendsto _).comp (TauCeti.tendsto_qPochhammer hq a)
  have h2 : Tendsto (fun m : ℕ ↦ ((TauCeti.qPochhammer a q m : ℝ) : ℂ)) atTop
      (𝓝 (TauCeti.qPochhammerInf (a : ℂ) (q : ℂ))) :=
    (TauCeti.tendsto_qPochhammer (by simpa using hq) (a : ℂ)).congr fun m ↦
      (TauCeti.map_qPochhammer Complex.ofRealHom a q m).symm
  exact tendsto_nhds_unique h1 h2

private lemma prod_range_le_prod_real {f g : ℕ → ℝ}
    (hf : ∀ k : ℕ, 0 ≤ f k) (hfg : ∀ k : ℕ, f k ≤ g k) (m : ℕ) :
    (∏ k ∈ Finset.range m, f k) ≤ ∏ k ∈ Finset.range m, g k := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.prod_range_succ, Finset.prod_range_succ]
    exact mul_le_mul ih (hfg m) (hf m)
      (Finset.prod_nonneg fun k _ ↦ (hf k).trans (hfg k))

/-- Upper bound $\Gamma_q(1 - \alpha) / (1 - q)^\alpha \le \frac{1}{1 - q^{1 - \alpha}}$ for
$0 < q, \alpha < 1$. -/
theorem qGammaReal_one_sub_div_rpow_le {q α : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hα1 : α < 1) :
    qGammaReal q (1 - α) / (1 - q) ^ α ≤ 1 / (1 - q ^ (1 - α)) := by
  have h1q : 0 < 1 - q := sub_pos.mpr hq1
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  have hrec := qGammaReal_add_one hq0 hq1 h1α
  have h2α : 1 - α + 1 = 2 - α := by ring
  rw [h2α] at hrec
  have h2_bound : qGammaReal q (2 - α) ≤ (1 - q) ^ (α - 1) := by
    have hq_norm : ‖q‖ < 1 := norm_real_lt_one hq0 hq1
    have h2_eq : qGammaReal q (2 - α) =
        (1 - q) ^ (α - 1) * TauCeti.qPochhammerInf q q /
          TauCeti.qPochhammerInf (q ^ (2 - α)) q := by
      apply Complex.ofReal_injective
      rw [qGamma_ofReal hq0 hq1 (2 - α), qGamma_def, Complex.ofReal_div, Complex.ofReal_mul]
      have hexp : (1 : ℂ) - ((2 - α : ℝ) : ℂ) = ((α - 1 : ℝ) : ℂ) := by push_cast; ring
      have h1qx : ((1 - q : ℝ) : ℂ) ^ ((1 : ℂ) - ((2 - α : ℝ) : ℂ)) =
          (((1 - q) ^ (α - 1) : ℝ) : ℂ) := by
        rw [hexp, ← Complex.ofReal_cpow h1q.le]
      have hqx : (q : ℂ) ^ ((2 - α : ℝ) : ℂ) = ((q ^ (2 - α) : ℝ) : ℂ) :=
        (Complex.ofReal_cpow hq0.le (2 - α)).symm
      rw [h1qx, hqx, ofReal_qPochhammerInf hq_norm, ofReal_qPochhammerInf hq_norm]
    rw [h2_eq]
    have hden_pos : 0 < TauCeti.qPochhammerInf (q ^ (2 - α)) q :=
      qPochhammerInf_pos_of_lt_one hq0 hq1 (Real.rpow_nonneg hq0.le _)
        (Real.rpow_lt_one hq0.le hq1 (by linarith))
    have hratio : TauCeti.qPochhammerInf q q ≤ TauCeti.qPochhammerInf (q ^ (2 - α)) q := by
      refine le_of_tendsto_of_tendsto'
        (TauCeti.tendsto_qPochhammer hq_norm q)
        (TauCeti.tendsto_qPochhammer hq_norm (q ^ (2 - α))) fun m ↦ ?_
      rw [TauCeti.qPochhammer_def, TauCeti.qPochhammer_def]
      refine prod_range_le_prod_real (fun k ↦ ?_) (fun k ↦ ?_) m
      · rw [← pow_succ']
        exact sub_nonneg.mpr (pow_le_one₀ hq0.le hq1.le)
      · have hpow_le : q ^ (2 - α) * q ^ k ≤ q * q ^ k := by
          refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hq0.le k)
          simpa using Real.rpow_le_rpow_of_exponent_ge hq0 hq1.le (by linarith : (1 : ℝ) ≤ 2 - α)
        linarith
    rw [mul_div_assoc]
    exact mul_le_of_le_one_right (Real.rpow_pos_of_pos h1q _).le
      ((div_le_one hden_pos).mpr hratio)
  have hq1α : 0 < 1 - q ^ (1 - α) := sub_pos.mpr (Real.rpow_lt_one hq0.le hq1 h1α)
  have hgam : qGammaReal q (1 - α) ≤ (1 - q) ^ α / (1 - q ^ (1 - α)) := by
    have hmul : (1 - q ^ (1 - α)) / (1 - q) * qGammaReal q (1 - α) ≤ (1 - q) ^ (α - 1) :=
      hrec ▸ h2_bound
    have h1 : (1 - q ^ (1 - α)) * qGammaReal q (1 - α) ≤ (1 - q) * (1 - q) ^ (α - 1) := by
      rw [div_mul_eq_mul_div, div_le_iff₀ h1q] at hmul
      linarith
    have hpow : (1 - q) * (1 - q) ^ (α - 1) = (1 - q) ^ α := by
      calc
        (1 - q) * (1 - q) ^ (α - 1) = (1 - q) ^ (1 : ℝ) * (1 - q) ^ (α - 1) := by
          rw [Real.rpow_one]
        _ = (1 - q) ^ (1 + (α - 1)) := (Real.rpow_add h1q 1 (α - 1)).symm
        _ = (1 - q) ^ α := by ring_nf
    rw [hpow] at h1
    exact (le_div_iff₀' hq1α).mpr h1
  calc
    qGammaReal q (1 - α) / (1 - q) ^ α
      ≤ ((1 - q) ^ α / (1 - q ^ (1 - α))) / (1 - q) ^ α :=
      div_le_div_of_nonneg_right hgam (Real.rpow_pos_of_pos h1q α).le
    _ = 1 / (1 - q ^ (1 - α)) := by
      rw [div_div, mul_comm, ← div_div, div_self (Real.rpow_pos_of_pos h1q α).ne']

@[simp, grind =]
theorem qSubPow_zero_right {q x ν : ℝ} (hx : 0 < x) :
    qSubPow q x 0 ν = x ^ ν := by
  simp [qSubPow_def, hx.not_ge]

/-- Single-step peeling identity
$(x - y)_q^{(\nu)} = \frac{x - y}{x - q^\nu y} (x - q y)_q^{(\nu)}$ for $0 < q < 1$ and $x > 0$.
-/
theorem qSubPow_peel {q x y ν : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hx : 0 < x)
    (hyx : y ≠ x) (hqν : q ^ ν * y ≠ x) :
    qSubPow q x y ν = ((x - y) / (x - q ^ ν * y)) * qSubPow q x (q * y) ν := by
  have hq_norm : ‖q‖ < 1 := norm_real_lt_one hq0 hq1
  simp only [qSubPow_def, hx.not_ge, ↓reduceIte]
  rw [TauCeti.qPochhammerInf_eq_mul_shift hq_norm (y / x),
    TauCeti.qPochhammerInf_eq_mul_shift hq_norm (q ^ ν * (y / x))]
  have h1 : y / x * q = q * y / x := by ring
  have h2 : q ^ ν * (y / x) * q = q ^ ν * (q * y / x) := by ring
  have h3 : (1 - y / x) / (1 - q ^ ν * (y / x)) = (x - y) / (x - q ^ ν * y) := by
    have hx_ne : x ≠ 0 := hx.ne'
    have hd1 : 1 - q ^ ν * (y / x) ≠ 0 := by
      intro h
      apply hqν
      have hmul := congrArg (fun z ↦ z * x) h
      field_simp [hx_ne] at hmul
      linarith
    have hd2 : x - q ^ ν * y ≠ 0 := sub_ne_zero.mpr hqν.symm
    field_simp [hx_ne, hd1, hd2]
  rw [h1, h2, mul_div_mul_comm, h3]
  ring

/-- Scaling identity
$(t - q t)_q^{(-\alpha)} = t^{-\alpha} \frac{\Gamma_q(1 - \alpha)}{(1 - q)^\alpha}$
for $0 < q < 1$ and $t > 0$. -/
theorem qSubPow_self_mul {q α t : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (ht : 0 < t) :
    qSubPow q t (q * t) (-α) = t ^ (-α) * (qGammaReal q (1 - α) / (1 - q) ^ α) := by
  have hq_norm : ‖q‖ < 1 := norm_real_lt_one hq0 hq1
  have h1q : 0 < 1 - q := sub_pos.mpr hq1
  have hgam_eq : qGammaReal q (1 - α) =
      (1 - q) ^ α * TauCeti.qPochhammerInf q q / TauCeti.qPochhammerInf (q ^ (1 - α)) q := by
    apply Complex.ofReal_injective
    rw [qGamma_ofReal hq0 hq1 (1 - α), qGamma_def, Complex.ofReal_div, Complex.ofReal_mul]
    have hexp : (1 : ℂ) - ((1 - α : ℝ) : ℂ) = (α : ℂ) := by push_cast; ring
    have h1qx : ((1 - q : ℝ) : ℂ) ^ ((1 : ℂ) - ((1 - α : ℝ) : ℂ)) =
        (((1 - q) ^ α : ℝ) : ℂ) := by
      rw [hexp, ← Complex.ofReal_cpow h1q.le]
    have hqx : (q : ℂ) ^ ((1 - α : ℝ) : ℂ) = ((q ^ (1 - α) : ℝ) : ℂ) :=
      (Complex.ofReal_cpow hq0.le (1 - α)).symm
    rw [h1qx, hqx, ofReal_qPochhammerInf hq_norm, ofReal_qPochhammerInf hq_norm]
  simp only [qSubPow_def, ht.not_ge, ↓reduceIte]
  have hdiv : q * t / t = q := mul_div_cancel_right₀ q ht.ne'
  have hexp : q ^ (-α) * q = q ^ (1 - α) := by
    calc
      q ^ (-α) * q = q ^ (-α) * q ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = q ^ (-α + 1) := (Real.rpow_add hq0 _ _).symm
      _ = q ^ (1 - α) := by ring_nf
  rw [hdiv, hexp, hgam_eq, mul_div_assoc,
    mul_div_cancel_left₀ _ (Real.rpow_pos_of_pos h1q α).ne']

/-- Monotonicity of `QCalculus.qSubPow q t u (-α)` for $0 < q, \alpha < 1$ and
$0 \le u_1 \le u_2 \le qt$. -/
theorem qSubPow_neg_alpha_mono {q α t u₁ u₂ : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hα0 : 0 < α) (hα1 : α < 1) (ht : 0 < t) (hu1 : 0 ≤ u₁) (hu12 : u₁ ≤ u₂)
    (hu2 : u₂ ≤ q * t) :
    qSubPow q t u₁ (-α) ≤ qSubPow q t u₂ (-α) := by
  have hq_norm : ‖q‖ < 1 := norm_real_lt_one hq0 hq1
  have hqα : q ^ (-α) * (u₂ / t) < 1 := by
    have h1 : u₂ / t ≤ q := (div_le_iff₀ ht).mpr hu2
    calc
      q ^ (-α) * (u₂ / t) ≤ q ^ (-α) * q :=
        mul_le_mul_of_nonneg_left h1 (Real.rpow_pos_of_pos hq0 _).le
      _ = q ^ (1 - α) := by
        rw [sub_eq_add_neg, Real.rpow_add hq0, Real.rpow_one]; ring
      _ < 1 := Real.rpow_lt_one hq0.le hq1 (sub_pos.mpr hα1)
  have hqα1 : q ^ (-α) * (u₁ / t) < 1 :=
    (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hu12 ht.le)
      (Real.rpow_pos_of_pos hq0 _).le).trans_lt hqα
  simp only [qSubPow_def, ht.not_ge, ↓reduceIte]
  refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_pos_of_pos ht (-α)).le
  have hden1 : 0 < TauCeti.qPochhammerInf (q ^ (-α) * (u₁ / t)) q :=
    qPochhammerInf_pos_of_lt_one hq0 hq1
      (mul_nonneg (Real.rpow_pos_of_pos hq0 _).le (div_nonneg hu1 ht.le)) hqα1
  have hden2 : 0 < TauCeti.qPochhammerInf (q ^ (-α) * (u₂ / t)) q :=
    qPochhammerInf_pos_of_lt_one hq0 hq1
      (mul_nonneg (Real.rpow_pos_of_pos hq0 _).le (div_nonneg (hu1.trans hu12) ht.le)) hqα
  rw [div_le_div_iff₀ hden1 hden2]
  have hlim1 : Tendsto (fun m : ℕ ↦
      TauCeti.qPochhammer (u₁ / t) q m * TauCeti.qPochhammer (q ^ (-α) * (u₂ / t)) q m)
      atTop (nhds (TauCeti.qPochhammerInf (u₁ / t) q *
        TauCeti.qPochhammerInf (q ^ (-α) * (u₂ / t)) q)) :=
    (TauCeti.tendsto_qPochhammer hq_norm _).mul (TauCeti.tendsto_qPochhammer hq_norm _)
  have hlim2 : Tendsto (fun m : ℕ ↦
      TauCeti.qPochhammer (u₂ / t) q m * TauCeti.qPochhammer (q ^ (-α) * (u₁ / t)) q m)
      atTop (nhds (TauCeti.qPochhammerInf (u₂ / t) q *
        TauCeti.qPochhammerInf (q ^ (-α) * (u₁ / t)) q)) :=
    (TauCeti.tendsto_qPochhammer hq_norm _).mul (TauCeti.tendsto_qPochhammer hq_norm _)
  refine le_of_tendsto_of_tendsto' hlim1 hlim2 fun m ↦ ?_
  rw [TauCeti.qPochhammer_def, TauCeti.qPochhammer_def, TauCeti.qPochhammer_def,
    TauCeti.qPochhammer_def, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine prod_range_le_prod_real (fun k ↦ ?_) (fun k ↦ ?_) m
  · have hqk : q ^ k ≤ 1 := pow_le_one₀ hq0.le hq1.le
    have hu1_lt : u₁ / t < 1 := ((div_lt_one ht).mpr
      (hu12.trans_lt (hu2.trans_lt (mul_lt_of_lt_one_left ht hq1))))
    have ha : 0 ≤ 1 - (u₁ / t) * q ^ k := by nlinarith [div_nonneg hu1 ht.le]
    have hb : 0 ≤ 1 - q ^ (-α) * (u₂ / t) * q ^ k := by
      have : q ^ (-α) * (u₂ / t) * q ^ k ≤ q ^ (-α) * (u₂ / t) :=
        mul_le_of_le_one_right
          (mul_nonneg (Real.rpow_pos_of_pos hq0 _).le (div_nonneg (hu1.trans hu12) ht.le)) hqk
      linarith
    exact mul_nonneg ha hb
  · have hq_gt : 1 < q ^ (-α) := by
      rw [Real.rpow_neg hq0.le]
      exact (one_lt_inv₀ (Real.rpow_pos_of_pos hq0 α)).mpr (Real.rpow_lt_one hq0.le hq1 hα0)
    have hdiff :
        (1 - (u₂ / t) * q ^ k) * (1 - q ^ (-α) * (u₁ / t) * q ^ k) -
          (1 - (u₁ / t) * q ^ k) * (1 - q ^ (-α) * (u₂ / t) * q ^ k) =
        (q ^ (-α) - 1) * ((u₂ - u₁) / t) * q ^ k := by ring
    have hpos : 0 ≤ (q ^ (-α) - 1) * ((u₂ - u₁) / t) * q ^ k :=
      mul_nonneg (mul_nonneg (sub_nonneg.mpr hq_gt.le)
        (div_nonneg (sub_nonneg.mpr hu12) ht.le)) (pow_nonneg hq0.le k)
    linarith

/-- Strict monotonicity of `QCalculus.qSubPow q t u (-α)` for $0 < q, \alpha < 1$ and
$0 \le u_1 < u_2 \le qt$. -/
theorem qSubPow_neg_alpha_strictMono {q α t u₁ u₂ : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hα0 : 0 < α) (hα1 : α < 1) (ht : 0 < t) (hu1 : 0 ≤ u₁) (hu12 : u₁ < u₂)
    (hu2 : u₂ ≤ q * t) :
    qSubPow q t u₁ (-α) < qSubPow q t u₂ (-α) := by
  have hqu1 : q * u₁ ≤ u₁ := mul_le_of_le_one_left hu1 hq1.le
  have hqu2 : q * u₂ ≤ u₂ := mul_le_of_le_one_left (hu1.trans hu12.le) hq1.le
  have hu2_lt_t : u₂ < t := hu2.trans_lt (mul_lt_of_lt_one_left ht hq1)
  have hu1_lt_t : u₁ < t := hu12.trans hu2_lt_t
  have hqα2 : q ^ (-α) * u₂ < t := by
    calc
      q ^ (-α) * u₂ ≤ q ^ (-α) * (q * t) :=
        mul_le_mul_of_nonneg_left hu2 (Real.rpow_pos_of_pos hq0 _).le
      _ = q ^ (1 - α) * t := by
        rw [sub_eq_add_neg, Real.rpow_add hq0, Real.rpow_one]; ring
      _ < 1 * t := mul_lt_mul_of_pos_right (Real.rpow_lt_one hq0.le hq1 (sub_pos.mpr hα1)) ht
      _ = t := one_mul t
  have hqα1 : q ^ (-α) * u₁ < t :=
    (mul_le_mul_of_nonneg_left hu12.le (Real.rpow_pos_of_pos hq0 _).le).trans_lt hqα2
  rw [qSubPow_peel hq0 hq1 ht hu1_lt_t.ne hqα1.ne,
    qSubPow_peel hq0 hq1 ht hu2_lt_t.ne hqα2.ne]
  have hmono := qSubPow_neg_alpha_mono hq0 hq1 hα0 hα1 ht
    (mul_nonneg hq0.le hu1) (mul_le_mul_of_nonneg_left hu12.le hq0.le) (hqu2.trans hu2)
  have hpos_tail : 0 < qSubPow q t (q * u₁) (-α) := by
    refine qSubPow_pos hq0 hq1 ht (mul_nonneg hq0.le hu1) (hqu1.trans_lt hu1_lt_t) ?_
    rw [← mul_div_assoc, div_lt_one ht]
    exact (mul_le_mul_of_nonneg_left hqu1 (Real.rpow_pos_of_pos hq0 _).le).trans_lt hqα1
  have hfac_lt : (t - u₁) / (t - q ^ (-α) * u₁) < (t - u₂) / (t - q ^ (-α) * u₂) := by
    have hd1 : 0 < t - q ^ (-α) * u₁ := sub_pos.mpr hqα1
    have hd2 : 0 < t - q ^ (-α) * u₂ := sub_pos.mpr hqα2
    rw [div_lt_div_iff₀ hd1 hd2]
    have hq_gt : 1 < q ^ (-α) := by
      rw [Real.rpow_neg hq0.le]
      exact (one_lt_inv₀ (Real.rpow_pos_of_pos hq0 α)).mpr (Real.rpow_lt_one hq0.le hq1 hα0)
    have hdiff :
        (t - u₂) * (t - q ^ (-α) * u₁) - (t - u₁) * (t - q ^ (-α) * u₂) =
        t * (q ^ (-α) - 1) * (u₂ - u₁) := by ring
    have hpos : 0 < t * (q ^ (-α) - 1) * (u₂ - u₁) :=
      mul_pos (mul_pos ht (sub_pos.mpr hq_gt)) (sub_pos.mpr hu12)
    linarith
  have hfac1_pos : 0 < (t - u₁) / (t - q ^ (-α) * u₁) :=
    div_pos (sub_pos.mpr hu1_lt_t) (sub_pos.mpr hqα1)
  exact (mul_lt_mul_of_pos_right hfac_lt hpos_tail).trans_le
    (mul_le_mul_of_nonneg_left hmono (hfac1_pos.trans hfac_lt).le)

/-- Strict lower bound $t^{-\alpha} < (t - u)_q^{(-\alpha)}$ for $0 < q, \alpha < 1$ and
$0 < u \le qt$. -/
theorem qSubPow_neg_alpha_gt_rpow {q α t u : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hα0 : 0 < α) (hα1 : α < 1) (ht : 0 < t) (hu0 : 0 < u) (hu : u ≤ q * t) :
    t ^ (-α) < qSubPow q t u (-α) := by
  simpa [qSubPow_zero_right ht] using
    qSubPow_neg_alpha_strictMono hq0 hq1 hα0 hα1 ht le_rfl hu0 hu

/-! ### Arbitrary-Basepoint Riemann–Liouville and Caputo $q$-Fractional Operators -/

/-- Riemann–Liouville $q$-fractional integral of order $\nu$ anchored at $a$:
$I_{q,a}^0 f(t) = f(t)$ and
$I_{q,a}^\nu f(t) = \frac{1}{\Gamma_q(\nu)}\int_a^t (t - qs)_q^{(\nu - 1)}
f(s)\,\mathrm{d}_q s$. -/
noncomputable def qFracIntFrom (q ν a : ℝ) (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  if ν = 0 then f t
  else (qGammaReal q ν)⁻¹ *
    jacksonIntegralInterval q (fun s ↦ qSubPow q t (q * s) (ν - 1) * f s) a t

/-- Defining formula for `QCalculus.qFracIntFrom`. -/
theorem qFracIntFrom_def (q ν a : ℝ) (f : ℝ → ℝ) (t : ℝ) :
    qFracIntFrom q ν a f t =
      if ν = 0 then f t
      else (qGammaReal q ν)⁻¹ *
        jacksonIntegralInterval q (fun s ↦ qSubPow q t (q * s) (ν - 1) * f s) a t := rfl

@[simp, grind =]
theorem qFracIntFrom_zero_order (q a : ℝ) (f : ℝ → ℝ) (t : ℝ) :
    qFracIntFrom q 0 a f t = f t := by
  simp [qFracIntFrom_def]

/-- Agreement `qFracIntFrom q ν 0 f t = qFracInt q ν f t` for `0 < t`. -/
theorem qFracIntFrom_zero_eq_qFracInt (q ν : ℝ) (f : ℝ → ℝ) {t : ℝ} (ht : 0 < t) :
    qFracIntFrom q ν 0 f t = qFracInt q ν f t := by
  by_cases hν : ν = 0
  · subst hν; simp
  · rw [qFracIntFrom_def, qFracInt_of_pos hν f ht, ite_eq_right hν,
      jacksonIntegralInterval_zero_left]

/-- Riemann–Liouville $q$-fractional derivative of order $\alpha$ anchored at $a$:
$D_{q,a}^\alpha f(t) = I_{q,a}^{-\alpha} f(t)$ for $\alpha \le 0$ and
$D_{q,a}^\alpha f(t) = D_q^{\lceil \alpha \rceil} I_{q,a}^{\lceil \alpha \rceil - \alpha} f(t)$
for $\alpha > 0$. -/
noncomputable def riemannLiouvilleQDerivFrom (q α a : ℝ) (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  if α ≤ 0 then qFracIntFrom q (-α) a f t
  else (qDeriv q)^[⌈α⌉₊] (qFracIntFrom q ((⌈α⌉₊ : ℝ) - α) a f) t

/-- Defining formula for `QCalculus.riemannLiouvilleQDerivFrom`. -/
theorem riemannLiouvilleQDerivFrom_def (q α a : ℝ) (f : ℝ → ℝ) (t : ℝ) :
    riemannLiouvilleQDerivFrom q α a f t =
      if α ≤ 0 then qFracIntFrom q (-α) a f t
      else (qDeriv q)^[⌈α⌉₊] (qFracIntFrom q ((⌈α⌉₊ : ℝ) - α) a f) t := rfl

/-- Caputo $q$-fractional derivative of order $\alpha$ anchored at $a$:
${}^c D_{q,a}^\alpha f(t) = I_{q,a}^{-\alpha} f(t)$ for $\alpha \le 0$ and
${}^c D_{q,a}^\alpha f(t) = I_{q,a}^{\lceil \alpha \rceil - \alpha} D_q^{\lceil \alpha \rceil} f(t)$
for $\alpha > 0$. -/
noncomputable def caputoQDerivFrom (q α a : ℝ) (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  if α ≤ 0 then qFracIntFrom q (-α) a f t
  else qFracIntFrom q ((⌈α⌉₊ : ℝ) - α) a ((qDeriv q)^[⌈α⌉₊] f) t

/-- Defining formula for `QCalculus.caputoQDerivFrom`. -/
theorem caputoQDerivFrom_def (q α a : ℝ) (f : ℝ → ℝ) (t : ℝ) :
    caputoQDerivFrom q α a f t =
      if α ≤ 0 then qFracIntFrom q (-α) a f t
      else qFracIntFrom q ((⌈α⌉₊ : ℝ) - α) a ((qDeriv q)^[⌈α⌉₊] f) t := rfl

/-- Agreement `caputoQDerivFrom q α 0 f t = caputoQDeriv q α f t` for `0 < α` and `0 < t`. -/
theorem caputoQDerivFrom_zero_eq_caputoQDeriv (q : ℝ) {α : ℝ} (hα : 0 < α)
    (f : ℝ → ℝ) {t : ℝ} (ht : 0 < t) :
    caputoQDerivFrom q α 0 f t = caputoQDeriv q α f t := by
  rw [caputoQDerivFrom_def, ite_eq_right (not_le.mpr hα),
    qFracIntFrom_zero_eq_qFracInt _ _ _ ht, caputoQDeriv_def]

/-- Explicit first-order Caputo $q$-fractional derivative formula for $0 < \alpha < 1$, $a = 0$,
and $0 < t$:
${}^c D_{q,0}^\alpha f(t) = \frac{1}{\Gamma_q(1 - \alpha)}\int_0^t (t - qs)_q^{(-\alpha)}
D_q f(s)\,\mathrm{d}_q s$. -/
theorem caputoQDerivFrom_zero_of_lt_one (q : ℝ) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (f : ℝ → ℝ) {t : ℝ} (ht : 0 < t) :
    caputoQDerivFrom q α 0 f t =
      (1 / qGammaReal q (1 - α)) *
        jacksonIntegral q (fun s ↦ qSubPow q t (q * s) (-α) * qDeriv q f s) t := by
  have h1α : 1 - α ≠ 0 := by linarith
  rw [caputoQDerivFrom_zero_eq_caputoQDeriv q hα0 f ht,
    caputoQDeriv_of_lt_one q hα0 hα1 f t, qFracInt_of_pos h1α _ ht, one_div]
  congr 2
  ext s
  ring_nf

end QCalculus
