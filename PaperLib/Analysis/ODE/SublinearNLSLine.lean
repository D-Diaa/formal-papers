module

public import PaperLib.Analysis.ODE.NLSSoliton
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.Algebra.Support

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Monotone
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.Calculus.ContDiff.Cutoff
import TauCeti.Analysis.Calculus.Splice

/-!
# Decay of Stable Solutions to the 1D Focusing NLS ODE Outside a Compact Interval

This module proves the Esposito–Petralla stability-outside-compact decay theorem
(`ODE.tendsto_zero_and_memLp_of_stable_outside`) for positive $C^2([0, \infty))$ solutions of
$-u'' + \lambda u = \rho u^{p - 1}$ ($p > 2$, $\lambda > 0$, $\rho > 0$) whose second variation
quadratic form is nonnegative on $C^1_c((R_0, \infty))$, and re-exports the soliton, Hamiltonian
energy, comparison, maximum principle, and $C^2_{\mathrm{loc}}$ compactness results from
`PaperLib.Analysis.ODE.NLSSoliton`.

## Main declarations

- `ODE.tendsto_zero_and_memLp_of_stable_outside`: any positive solution on $[0, \infty)$ stable
  outside $[0, R_0]$ has zero Hamiltonian energy, equals a translated soliton
  `ODE.nlsSoliton lam rho p (x - t₀)` on $[0, \infty)$, decays with its derivative to $0$ at
  $+\infty$, and lies in $H^1((0, \infty))$.
- `ODE.exists_stable_nlsSoliton_witness`: nontrivial unit-parameter witness on $[0, \infty)$ for
  $p = 4, \lambda = 1, \rho = 1$.

## Source correspondence

- Chang--Jeanjean--Soave, *Ann. Inst. H. Poincaré C Anal. Non Linéaire* 40 (2023), 711--740, Section
  4 (`\label{lem:dec_fmi}`,
  `\label{sec:blow-up}`).
-/

@[expose] public section

open Filter MeasureTheory Set Topology

namespace ODE

section StabilityHelpers

private lemma rpow_sub_one_eq_mul {y p : ℝ} (hy : 0 < y) :
    y ^ (p - 1) = y * y ^ (p - 2) := by
  have h : p - 1 = 1 + (p - 2) := by ring
  conv_lhs => rw [h]
  rw [Real.rpow_add hy, Real.rpow_one]

private lemma rpow_eq_sq_mul {y p : ℝ} (hy : 0 < y) :
    y ^ p = y ^ 2 * y ^ (p - 2) := by
  have h : p = 2 + (p - 2) := by ring
  conv_lhs => rw [h]
  rw [Real.rpow_add hy, Real.rpow_two]

private lemma eq_rpow_inv_of_rpow_eq {y c p : ℝ} (hy : 0 ≤ y) (hp : p ≠ 0) (h : y ^ p = c) :
    y = c ^ (1 / p) := by
  rw [← h, ← Real.rpow_mul hy, mul_one_div_cancel hp, Real.rpow_one]

private lemma hasDerivAt_deriv_of_contDiffOn_mem_interior {u : ℝ → ℝ} {s : Set ℝ}
    (hc2 : ContDiffOn ℝ 2 u s) {x : ℝ} (hx : x ∈ interior s) :
    HasDerivAt u (deriv u x) x ∧ HasDerivAt (deriv u) (deriv (deriv u) x) x := by
  have hcs : ContDiffAt ℝ 2 u x := hc2.contDiffAt (mem_interior_iff_mem_nhds.mp hx)
  have hd2 : DifferentiableAt ℝ (deriv u) x :=
    ((hc2.mono interior_subset).deriv_of_isOpen isOpen_interior (by norm_num)
      |>.contDiffAt (isOpen_interior.mem_nhds hx)).differentiableAt one_ne_zero
  exact ⟨(hcs.differentiableAt (by norm_num)).hasDerivAt, hd2.hasDerivAt⟩

private lemma linear_lower_of_deriv_ge {f f' : ℝ → ℝ} {a b c : ℝ} (hab : a ≤ b)
    (hf : ∀ x ∈ Icc a b, HasDerivAt f (f' x) x) (hc : ∀ x ∈ Ioo a b, c ≤ f' x) :
    f a + c * (b - a) ≤ f b := by
  have hderiv : ∀ x ∈ interior (Icc a b), c ≤ deriv f x := fun x hx ↦ by
    rw [interior_Icc] at hx; rw [(hf x (Ioo_subset_Icc_self hx)).deriv]; exact hc x hx
  linarith [(convex_Icc a b).mul_sub_le_image_sub_of_le_deriv
    (fun x hx ↦ (hf x hx).continuousAt.continuousWithinAt)
    (by rw [interior_Icc]; exact fun x hx ↦
      (hf x (Ioo_subset_Icc_self hx)).differentiableAt.differentiableWithinAt)
    hderiv a (left_mem_Icc.mpr hab) b (right_mem_Icc.mpr hab) hab]

private lemma linear_upper_of_deriv_le {f f' : ℝ → ℝ} {a b c : ℝ} (hab : a ≤ b)
    (hf : ∀ x ∈ Icc a b, HasDerivAt f (f' x) x) (hc : ∀ x ∈ Ioo a b, f' x ≤ c) :
    f b ≤ f a + c * (b - a) := by
  have h := linear_lower_of_deriv_ge (f := fun x ↦ -f x) (f' := fun x ↦ -f' x) (c := -c) hab
    (fun x hx ↦ (hf x hx).neg) (fun x hx ↦ neg_le_neg (hc x hx))
  linarith

private lemma exists_gt_of_deriv_ge {f f' : ℝ → ℝ} {T δ : ℝ} (hδ : 0 < δ) (B : ℝ)
    (hf : ∀ x ≥ T, HasDerivAt f (f' x) x) (hc : ∀ x ≥ T, δ ≤ f' x) :
    ∃ x ≥ T, B < f x := by
  let x : ℝ := max T (T + (B + 1 - f T) / δ)
  have hxT : T ≤ x := le_max_left _ _
  have hge : T + (B + 1 - f T) / δ ≤ x := le_max_right _ _
  have hlow := linear_lower_of_deriv_ge hxT (fun y hy ↦ hf y hy.1) (fun y hy ↦ hc y hy.1.le)
  have hmul : B + 1 - f T ≤ δ * (x - T) := by
    calc B + 1 - f T = δ * ((B + 1 - f T) / δ) := by field_simp [hδ.ne']
      _ ≤ δ * (x - T) := mul_le_mul_of_nonneg_left (by linarith) hδ.le
  exact ⟨x, hxT, by linarith⟩

private lemma exists_lt_of_deriv_le {f f' : ℝ → ℝ} {T δ : ℝ} (hδ : 0 < δ) (B : ℝ)
    (hf : ∀ x ≥ T, HasDerivAt f (f' x) x) (hc : ∀ x ≥ T, f' x ≤ -δ) :
    ∃ x ≥ T, f x < B := by
  obtain ⟨x, hx, hlt⟩ := exists_gt_of_deriv_ge (f := fun t ↦ -f t) (f' := fun t ↦ -f' t) hδ (-B)
    (fun t ht ↦ (hf t ht).neg) (fun t ht ↦ by linarith [hc t ht])
  exact ⟨x, hx, by linarith⟩

private lemma tendsto_of_monotoneOn_Ici_bddAbove {u : ℝ → ℝ} {T M : ℝ}
    (hm : MonotoneOn u (Ici T)) (hbd : ∀ x ≥ T, u x ≤ M) :
    ∃ L : ℝ, Tendsto u atTop (𝓝 L) ∧ u T ≤ L ∧ L ≤ M := by
  have hm' : Monotone fun x ↦ u (max x T) :=
    fun x y hxy ↦ hm (le_max_right _ _) (le_max_right _ _) (max_le_max hxy le_rfl)
  have hbdd : BddAbove (range fun x ↦ u (max x T)) :=
    ⟨M, fun _ ⟨x, hx⟩ ↦ hx ▸ hbd (max x T) (le_max_right _ _)⟩
  refine ⟨⨆ x, u (max x T), (tendsto_atTop_ciSup hm' hbdd).congr'
    (eventually_ge_atTop T |>.mono fun x hx ↦ by simp [max_eq_left hx]),
    (le_ciSup hbdd T).trans_eq' (by simp), ciSup_le fun x ↦ hbd (max x T) (le_max_right _ _)⟩

private lemma tendsto_of_antitoneOn_Ici_bddBelow {u : ℝ → ℝ} {T m : ℝ}
    (ha : AntitoneOn u (Ici T)) (hbd : ∀ x ≥ T, m ≤ u x) :
    ∃ L : ℝ, Tendsto u atTop (𝓝 L) ∧ m ≤ L ∧ L ≤ u T := by
  obtain ⟨L, ht, h1, h2⟩ := tendsto_of_monotoneOn_Ici_bddAbove (u := fun x ↦ -u x) (T := T)
    (M := -m) (fun x hx y hy hxy ↦ neg_le_neg (ha hx hy hxy)) (fun x hx ↦ neg_le_neg (hbd x hx))
  exact ⟨-L, by simpa using ht.neg, by linarith, by linarith⟩

end StabilityHelpers

section StabilityDecay

private noncomputable def step01 (t : ℝ) : ℝ :=
  if t ≤ 0 then 0 else 1 - TauCeti.spliceCutoff t

private lemma step01_of_le_one {t : ℝ} (ht : t ≤ 1) : step01 t = 0 := by
  unfold step01
  split_ifs with h0
  · rfl
  · rw [TauCeti.spliceCutoff_eq_one (abs_le.mpr ⟨by linarith, ht⟩), sub_self]

private lemma step01_of_two_le {t : ℝ} (ht : 2 ≤ t) : step01 t = 1 := by
  unfold step01
  rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr (by linarith))),
    TauCeti.spliceCutoff_eq_zero (by rw [abs_of_nonneg (by linarith)]; exact ht), sub_zero]

private lemma contDiff_step01 : ContDiff ℝ 1 step01 := by
  rw [contDiff_iff_contDiffAt]
  intro t
  rcases lt_or_ge t 1 with ht | ht
  · exact contDiffAt_const.congr_of_eventuallyEq
      (eventually_of_mem (Iio_mem_nhds ht) fun x hx ↦ step01_of_le_one hx.le)
  · refine (contDiffAt_const (c := (1 : ℝ)) |>.sub
      (TauCeti.contDiff_spliceCutoff (n := 1)).contDiffAt).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds (by linarith : (0 : ℝ) < t)] with x hx
    unfold step01
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr (mem_Ioi.mp hx)))]

private lemma step01_bounds (t : ℝ) : 0 ≤ step01 t ∧ step01 t ≤ 1 := by
  unfold step01
  split_ifs
  · exact ⟨le_rfl, zero_le_one⟩
  · exact ⟨sub_nonneg.mpr (TauCeti.spliceCutoff_le_one t),
      sub_le_self _ (TauCeti.spliceCutoff_nonneg t)⟩

private lemma deriv_step01_eq_zero_of_lt_one {t : ℝ} (ht : t < 1) : deriv step01 t = 0 := by
  have h : step01 =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) :=
    eventually_of_mem (Iio_mem_nhds ht) fun x hx ↦ step01_of_le_one hx.le
  rw [h.deriv_eq, deriv_const]

private lemma deriv_step01_eq_zero_of_two_lt {t : ℝ} (ht : 2 < t) : deriv step01 t = 0 := by
  have h : step01 =ᶠ[𝓝 t] fun _ ↦ (1 : ℝ) :=
    eventually_of_mem (Ioi_mem_nhds ht) fun x hx ↦ step01_of_two_le hx.le
  rw [h.deriv_eq, deriv_const]

private lemma abs_deriv_step01_le {B : ℝ} (hB : ∀ x, |deriv TauCeti.spliceCutoff x| ≤ B) (t : ℝ) :
    |deriv step01 t| ≤ B := by
  rcases lt_or_ge t 1 with ht | ht
  · rw [deriv_step01_eq_zero_of_lt_one ht, abs_zero]
    exact (abs_nonneg _).trans (hB 0)
  · have h : step01 =ᶠ[𝓝 t] fun x ↦ 1 - TauCeti.spliceCutoff x :=
      eventually_of_mem (Ioi_mem_nhds (by linarith : (0 : ℝ) < t)) fun x hx ↦ by
        unfold step01
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr (mem_Ioi.mp hx)))]
    rw [h.deriv_eq, deriv_const_sub, abs_neg]
    exact hB t

private lemma setIntegral_Ioi_eq_intervalIntegral_of_subset {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    {g : ℝ → ℝ} (hzero : ∀ x, x ∉ Icc a b → g x = 0) :
    ∫ x in Ioi (0 : ℝ), g x = ∫ x in a..b, g x := by
  rw [intervalIntegral.integral_of_le hab, ← integral_Icc_eq_integral_Ioc]
  exact setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
    (fun x hx ↦ ha.trans_le hx.1) fun x hx ↦ hzero x hx.2

private lemma nlsPotential_facts {lam rho p : ℝ} (hp : 2 < p) (hlam : 0 < lam) (hrho : 0 < rho) :
    let F : ℝ → ℝ := fun y ↦ -lam * y ^ 2 + (2 * rho / p) * y ^ p
    let ys : ℝ := (lam / rho) ^ (1 / (p - 2))
    let y0 : ℝ := nlsSoliton lam rho p 0
    (0 < ys ∧ ys < y0) ∧ (∀ y ≥ 0, F ys ≤ F y) ∧ (∀ y > 0, (F y ≤ 0 ↔ y ≤ y0)) ∧
    (∀ y, ys < y → lam * y - rho * y ^ (p - 1) < 0) ∧
    (∀ E : ℝ, ∃ M > y0, ∀ y ≥ M, E < F y) := by
  intro F ys y0
  have hp0 : p ≠ 0 := by linarith
  have hp2 : 0 < p - 2 := by linarith
  have hys_pos : 0 < ys := Real.rpow_pos_of_pos (div_pos hlam hrho) _
  have hy0_pos : 0 < y0 := nlsSoliton_pos hp hlam hrho 0
  have hys_pow : ys ^ (p - 2) = lam / rho := by
    dsimp [ys]; rw [← Real.rpow_mul (div_pos hlam hrho).le,
      show 1 / (p - 2) * (p - 2) = 1 by field_simp [hp2.ne'], Real.rpow_one]
  have hy0_pow : y0 ^ (p - 2) = p * lam / (2 * rho) := by
    dsimp [y0]; rw [nlsSoliton_zero, ← Real.rpow_mul (by positivity),
      show 1 / (p - 2) * (p - 2) = 1 by field_simp [hp2.ne'], Real.rpow_one]
  have hys_lt_y0 : ys < y0 := (Real.rpow_lt_rpow_iff hys_pos.le hy0_pos.le hp2).mp (by
    rw [hys_pow, hy0_pow, lt_div_iff₀ (by positivity)]
    calc lam / rho * (2 * rho) = 2 * lam := by field_simp [hrho.ne']
      _ < p * lam := mul_lt_mul_of_pos_right hp hlam)
  have hF_deriv : ∀ y ≥ 0, HasDerivAt F (2 * (rho * y ^ (p - 1) - lam * y)) y := fun y _ ↦ by
    have h1 := ((hasDerivAt_pow 2 y).const_mul (-lam))
    have h2 := ((Real.hasDerivAt_rpow_const (x := y) (p := p)
      (Or.inr (by linarith : 1 ≤ p))).const_mul (2 * rho / p))
    refine (h1.add h2).congr_deriv ?_
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
    field_simp [hp0]; ring
  have hF_anti : AntitoneOn F (Icc 0 ys) := antitoneOn_of_deriv_nonpos (convex_Icc 0 ys)
    (fun y hy ↦ (hF_deriv y hy.1).continuousAt.continuousWithinAt)
    (fun y hy ↦ (hF_deriv y (interior_subset hy).1).differentiableAt.differentiableWithinAt)
    fun y hy ↦ by
      rw [interior_Icc] at hy; rw [(hF_deriv y hy.1.le).deriv, rpow_sub_one_eq_mul hy.1]
      have hpow : y ^ (p - 2) ≤ ys ^ (p - 2) := Real.rpow_le_rpow hy.1.le hy.2.le hp2.le
      have : rho * y ^ (p - 2) ≤ lam := by rw [← le_div_iff₀' hrho]; exact hpow.trans_eq hys_pow
      nlinarith [hy.1]
  have hF_mono : StrictMonoOn F (Ici ys) := strictMonoOn_of_deriv_pos (convex_Ici ys)
    (fun y hy ↦ (hF_deriv y (hys_pos.le.trans hy)).continuousAt.continuousWithinAt)
    fun y hy ↦ by
      rw [interior_Ici] at hy; have hy_pos := hys_pos.trans hy
      rw [(hF_deriv y hy_pos.le).deriv, rpow_sub_one_eq_mul hy_pos]
      have : lam < rho * y ^ (p - 2) := by
        rw [← div_lt_iff₀' hrho, ← hys_pow]; exact Real.rpow_lt_rpow hys_pos.le hy hp2
      nlinarith [hy_pos]
  have hF_y0 : F y0 = 0 := by
    dsimp [F]; rw [rpow_eq_sq_mul hy0_pos, hy0_pow]; field_simp [hp0, hrho.ne']; ring
  refine ⟨⟨hys_pos, hys_lt_y0⟩, fun y hy ↦ ?_, fun y hy ↦ ?_, fun y hy ↦ ?_, fun E ↦ ?_⟩
  · rcases le_total y ys with hle | hge
    · exact hF_anti ⟨hy, hle⟩ ⟨hys_pos.le, le_rfl⟩ hle
    · exact hF_mono.monotoneOn le_rfl hge hge
  · refine ⟨fun hFy ↦ by_contra fun hgt ↦ by
      have := hF_mono hys_lt_y0.le (hys_lt_y0.le.trans (not_le.mp hgt).le) (not_le.mp hgt)
      linarith [hF_y0], fun hyy0 ↦ ?_⟩
    rcases le_total y ys with hle | hge
    · have hF0 : F 0 = 0 := by dsimp [F]; simp [Real.zero_rpow hp0]
      linarith [hF_anti ⟨le_rfl, hys_pos.le⟩ ⟨hy.le, hle⟩ hy.le]
    · exact (hF_mono.monotoneOn hge hys_lt_y0.le hyy0).trans_eq hF_y0
  · have hy_pos := hys_pos.trans hy
    rw [rpow_sub_one_eq_mul hy_pos]
    have : lam < rho * y ^ (p - 2) := by
      rw [← div_lt_iff₀' hrho, ← hys_pow]; exact Real.rpow_lt_rpow hys_pos.le hy hp2
    nlinarith [hy_pos]
  · have hmul_rpow : Tendsto (fun y : ℝ ↦ (2 * rho / p) * y ^ (p - 2)) atTop atTop :=
      (tendsto_rpow_atTop hp2).const_mul_atTop (by positivity)
    have hadd : Tendsto (fun y : ℝ ↦ (2 * rho / p) * y ^ (p - 2) - lam) atTop atTop := by
      simpa only [sub_eq_add_neg] using hmul_rpow.atTop_add tendsto_const_nhds
    have hlead : Tendsto (fun y : ℝ ↦ y ^ 2 * ((2 * rho / p) * y ^ (p - 2) - lam)) atTop atTop :=
      Tendsto.atTop_mul_atTop₀ (tendsto_pow_atTop (by norm_num)) hadd
    have ht : Tendsto F atTop atTop := hlead.congr' (eventually_gt_atTop 0 |>.mono fun y hy ↦ by
      dsimp [F]; rw [rpow_eq_sq_mul (p := p) hy]
      exact show y ^ 2 * (2 * rho / p * y ^ (p - 2) - lam) =
        -lam * y ^ 2 + 2 * rho / p * (y ^ 2 * y ^ (p - 2)) by ring)
    obtain ⟨N, hN⟩ := eventually_atTop.mp (ht.eventually_gt_atTop E)
    exact ⟨max (y0 + 1) N, by linarith [le_max_left (y0 + 1) N],
      fun y hy ↦ hN y (le_trans (le_max_right _ _) hy)⟩

private lemma exists_zero_deriv_or_unbounded_aux {p lam rho T B : ℝ} (hp : 2 < p) (_hlam : 0 < lam)
    (hrho : 0 < rho) {u u' : ℝ → ℝ} (hT_pos : 0 < T) (hpos : ∀ x ≥ (0 : ℝ), 0 < u x)
    (hu_diff : ∀ x > 0, HasDerivAt u (u' x) x ∧ HasDerivAt u' (lam * u x - rho * (u x) ^ (p - 1)) x)
    (hE_const : ∀ x ≥ (0 : ℝ), u' x ^ 2 + (-lam * u x ^ 2 + (2 * rho / p) * u x ^ p) =
      u' 0 ^ 2 + (-lam * u 0 ^ 2 + (2 * rho / p) * u 0 ^ p))
    (hE_ne_min : u' 0 ^ 2 + (-lam * u 0 ^ 2 + (2 * rho / p) * u 0 ^ p) ≠
      -lam * ((lam / rho) ^ (1 / (p - 2))) ^ 2 +
        (2 * rho / p) * ((lam / rho) ^ (1 / (p - 2))) ^ p)
    (hE_ne_zero : u' 0 ^ 2 + (-lam * u 0 ^ 2 + (2 * rho / p) * u 0 ^ p) ≠ 0)
    (hmon : (∀ x ≥ T, 0 ≤ u' x) ∨ (∀ x ≥ T, u' x ≤ 0)) (hu_bdd : ∀ x ≥ T, u x ≤ B) :
    False := by
  let E : ℝ := u' 0 ^ 2 + (-lam * u 0 ^ 2 + (2 * rho / p) * u 0 ^ p)
  let F : ℝ → ℝ := fun y ↦ -lam * y ^ 2 + (2 * rho / p) * y ^ p
  let ys : ℝ := (lam / rho) ^ (1 / (p - 2))
  have hL_ex : ∃ L : ℝ, Tendsto u atTop (𝓝 L) ∧ 0 ≤ L ∧ L ≤ B := by
    rcases hmon with hp' | hn'
    · have hm := monotoneOn_of_deriv_nonneg (convex_Ici T)
        (fun t ht ↦ (hu_diff t (hT_pos.trans_le ht)).1.continuousAt.continuousWithinAt)
        (fun t ht ↦ by
          rw [interior_Ici] at ht
          exact (hu_diff t (hT_pos.trans ht)).1.differentiableAt.differentiableWithinAt)
        fun t ht ↦ by
          rw [interior_Ici] at ht; rw [(hu_diff t (hT_pos.trans ht)).1.deriv]; exact hp' t ht.le
      obtain ⟨L, ht, hL1, hL2⟩ := tendsto_of_monotoneOn_Ici_bddAbove hm hu_bdd
      exact ⟨L, ht, (hpos T hT_pos.le).le.trans hL1, hL2⟩
    · have ha := antitoneOn_of_deriv_nonpos (convex_Ici T)
        (fun t ht ↦ (hu_diff t (hT_pos.trans_le ht)).1.continuousAt.continuousWithinAt)
        (fun t ht ↦ by
          rw [interior_Ici] at ht
          exact (hu_diff t (hT_pos.trans ht)).1.differentiableAt.differentiableWithinAt)
        fun t ht ↦ by
          rw [interior_Ici] at ht; rw [(hu_diff t (hT_pos.trans ht)).1.deriv]; exact hn' t ht.le
      obtain ⟨L, ht, hL1, hL2⟩ := tendsto_of_antitoneOn_Ici_bddBelow ha
        (fun x hx ↦ (hpos x (hT_pos.le.trans hx)).le)
      exact ⟨L, ht, hL1, hL2.trans (hu_bdd T le_rfl)⟩
  obtain ⟨L, hu_tend, hL_nn, _⟩ := hL_ex
  have hFc : ContinuousAt F L := ((continuous_const.mul (continuous_pow 2)).add
    (continuous_const.mul (continuous_id.rpow_const fun _ ↦ Or.inr (by linarith)))).continuousAt
  have htend_sq : Tendsto (fun x ↦ u' x ^ 2) atTop (𝓝 (E - F L)) :=
    (tendsto_const_nhds.sub (hFc.tendsto.comp hu_tend)).congr'
      (eventually_ge_atTop 0 |>.mono fun x hx ↦ by dsimp [F]; linarith [hE_const x hx])
  have hFL_eq : F L = E := by
    by_contra hne
    have hnn : 0 ≤ E - F L := ge_of_tendsto htend_sq (Eventually.of_forall fun _ ↦ sq_nonneg _)
    have hpos_d : 0 < E - F L := lt_of_le_of_ne hnn (fun h ↦ hne (by linarith))
    obtain ⟨T₁, hT₁⟩ := eventually_atTop.mp ((eventually_gt_atTop T).and
      (htend_sq.eventually (le_mem_nhds (by linarith : (E - F L) / 2 < E - F L))))
    have hd_abs : ∀ x ≥ T₁, Real.sqrt ((E - F L) / 2) ≤ |u' x| := fun x hx ↦ by
      rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (hT₁ x hx).2
    rcases hmon with hp' | hn'
    · obtain ⟨x₂, hx₂, hgt2⟩ := exists_gt_of_deriv_ge (f := u) (f' := u') (T := T₁)
        (Real.sqrt_pos.mpr (by linarith : 0 < (E - F L) / 2)) B
        (fun x hx ↦ (hu_diff x (hT_pos.trans (hT₁ x hx).1)).1)
        fun x hx ↦ by have h := hd_abs x hx; rwa [abs_of_nonneg (hp' x (hT₁ x hx).1.le)] at h
      have hT_le : T ≤ x₂ := (hT₁ x₂ hx₂).1.le
      have hB : u x₂ ≤ B := hu_bdd x₂ hT_le
      linarith
    · obtain ⟨x₂, hx₂, hlt2⟩ := exists_lt_of_deriv_le (f := u) (f' := u') (T := T₁)
        (Real.sqrt_pos.mpr (by linarith : 0 < (E - F L) / 2)) 0
        (fun x hx ↦ (hu_diff x (hT_pos.trans (hT₁ x hx).1)).1)
        fun x hx ↦ by
          have h := hd_abs x hx; rw [abs_of_nonpos (hn' x (hT₁ x hx).1.le)] at h; linarith
      have h0_le : 0 ≤ x₂ := hT_pos.le.trans (hT₁ x₂ hx₂).1.le
      have hp0 : 0 < u x₂ := hpos x₂ h0_le
      linarith
  have hL_pos : 0 < L := lt_of_le_of_ne hL_nn (fun h ↦ by
    rw [← h] at hFL_eq; dsimp [F] at hFL_eq
    simp [Real.zero_rpow (by linarith : p ≠ 0)] at hFL_eq; exact hE_ne_zero hFL_eq.symm)
  have hode_ne : lam * L - rho * L ^ (p - 1) ≠ 0 := fun h0 ↦ by
    rw [rpow_sub_one_eq_mul hL_pos] at h0
    have h2 := (mul_eq_zero.mp (by linarith : L * (lam - rho * L ^ (p - 2)) = 0)).resolve_left
      hL_pos.ne'
    have hpow : L ^ (p - 2) = lam / rho := by field_simp [hrho.ne']; linarith
    have hLys : L = ys := eq_rpow_inv_of_rpow_eq hL_pos.le (by linarith) hpow
    rw [hLys] at hFL_eq; exact hE_ne_min hFL_eq.symm
  have hode_tend : Tendsto (fun x ↦ lam * u x - rho * (u x) ^ (p - 1)) atTop
      (𝓝 (lam * L - rho * L ^ (p - 1))) :=
    (((continuous_const.mul continuous_id).sub (continuous_const.mul
      (continuous_id.rpow_const fun _ ↦ Or.inr (by linarith)))).continuousAt.tendsto).comp
      hu_tend
  have htend_sq0 : Tendsto (fun x ↦ u' x ^ 2) atTop (𝓝 0) := by simpa [hFL_eq] using htend_sq
  obtain ⟨M₁, hM₁⟩ := eventually_atTop.mp (htend_sq0.eventually (gt_mem_nhds one_pos))
  have hu'_bdd : ∀ x ≥ M₁, |u' x| ≤ 1 := fun x hx ↦ by
    rw [← Real.sqrt_sq_eq_abs]; exact (Real.sqrt_le_sqrt (hM₁ x hx).le).trans_eq Real.sqrt_one
  let c₀ : ℝ := |lam * L - rho * L ^ (p - 1)| / 2
  have hc₀_pos : 0 < c₀ := div_pos (abs_pos.mpr hode_ne) two_pos
  rcases lt_or_gt_of_ne hode_ne with hneg_lim | hpos_lim
  · have hlt_lim : lam * L - rho * L ^ (p - 1) < -c₀ := by
      rw [show c₀ = -(lam * L - rho * L ^ (p - 1)) / 2 by dsimp [c₀]; rw [abs_of_neg hneg_lim]]
      linarith
    obtain ⟨T₁, hT₁⟩ := eventually_atTop.mp ((eventually_gt_atTop T).and
      ((eventually_ge_atTop M₁).and (hode_tend.eventually (gt_mem_nhds hlt_lim))))
    obtain ⟨x₂, hx₂, hlt2⟩ := exists_lt_of_deriv_le (f := u')
      (f' := fun x ↦ lam * u x - rho * (u x) ^ (p - 1)) (T := T₁) hc₀_pos (-2)
      (fun x hx ↦ (hu_diff x (hT_pos.trans (hT₁ x hx).1)).2) fun x hx ↦ (hT₁ x hx).2.2.le
    linarith [(abs_le.mp (hu'_bdd x₂ (hT₁ x₂ hx₂).2.1)).1]
  · have hgt_lim : c₀ < lam * L - rho * L ^ (p - 1) := by
      rw [show c₀ = (lam * L - rho * L ^ (p - 1)) / 2 by dsimp [c₀]; rw [abs_of_pos hpos_lim]]
      linarith
    obtain ⟨T₁, hT₁⟩ := eventually_atTop.mp ((eventually_gt_atTop T).and
      ((eventually_ge_atTop M₁).and (hode_tend.eventually (lt_mem_nhds hgt_lim))))
    obtain ⟨x₂, hx₂, hgt2⟩ := exists_gt_of_deriv_ge (f := u')
      (f' := fun x ↦ lam * u x - rho * (u x) ^ (p - 1)) (T := T₁) hc₀_pos 2
      (fun x hx ↦ (hu_diff x (hT_pos.trans (hT₁ x hx).1)).2) fun x hx ↦ (hT₁ x hx).2.2.le
    linarith [(abs_le.mp (hu'_bdd x₂ (hT₁ x₂ hx₂).2.1)).2]

private lemma energy_ne_min_of_stable {p lam rho R₀ : ℝ} (hp : 2 < p) (hlam : 0 < lam)
    (hrho : 0 < rho) {u : ℝ → ℝ} (hpos : ∀ x ∈ Ici (0 : ℝ), 0 < u x)
    (hc2 : ContDiffOn ℝ 2 u (Ici 0))
    (hode : ∀ x ∈ Ioi (0 : ℝ), -deriv (deriv u) x + lam * u x = rho * (u x) ^ (p - 1))
    (hstab : ∀ φ : ℝ → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ Ioi R₀ →
      0 ≤ ∫ x in Ioi (0 : ℝ), ((deriv φ x) ^ 2 +
        (lam - (p - 1) * rho * (u x) ^ (p - 2)) * (φ x) ^ 2))
    (hR₀ : 0 ≤ R₀) :
    let ys : ℝ := (lam / rho) ^ (1 / (p - 2))
    nlsEnergy lam rho p (u 0) (derivWithin u (Ici 0) 0) ≠
      -lam * ys ^ 2 + (2 * rho / p) * ys ^ p := by
  intro ys hEq
  let u' : ℝ → ℝ := derivWithin u (Ici 0)
  let V : ℝ → ℝ := fun x ↦ lam - (p - 1) * rho * (u x) ^ (p - 2)
  obtain ⟨⟨hys_pos, _⟩, hF_min, _, _, _⟩ := nlsPotential_facts hp hlam hrho
  have hu'_zero : ∀ x ≥ (0 : ℝ), u' x = 0 := fun x hx ↦ by
    have heq := nlsEnergy_const_on_Ici hp hc2 hpos hode x hx 0 le_rfl
    rw [nlsEnergy_def, nlsEnergy_def] at heq; rw [nlsEnergy_def] at hEq
    have hm := hF_min (u x) (hpos x hx).le
    nlinarith [sq_nonneg (u' x)]
  have hu_const : ∀ x ≥ (0 : ℝ), u x = u 1 := fun x hx ↦ by
    have hZ : ∀ t ∈ interior (Ici (0 : ℝ)), deriv u t = 0 := fun t ht ↦ by
      rw [interior_Ici] at ht
      rw [← derivWithin_of_mem_nhds (Ici_mem_nhds ht)]; exact hu'_zero t ht.le
    have hdiff : DifferentiableOn ℝ u (interior (Ici 0)) :=
      (hc2.differentiableOn (by norm_num)).mono interior_subset
    have hm := monotoneOn_of_deriv_nonneg (convex_Ici 0) hc2.continuousOn hdiff
      fun t ht ↦ (hZ t ht).ge
    have ha := antitoneOn_of_deriv_nonpos (convex_Ici 0) hc2.continuousOn hdiff
      fun t ht ↦ (hZ t ht).le
    rcases le_total x 1 with hle | hge
    · exact le_antisymm (hm hx zero_le_one hle) (ha hx zero_le_one hle)
    · exact (le_antisymm (hm zero_le_one hx hge) (ha zero_le_one hx hge)).symm
  have hu1_eq : u 1 = ys := by
    have hce : deriv u =ᶠ[𝓝 1] fun _ ↦ 0 := eventually_of_mem (Ioi_mem_nhds zero_lt_one)
      fun t ht ↦ by rw [← derivWithin_of_mem_nhds (Ici_mem_nhds ht)]; exact hu'_zero t ht.le
    have hode1 := hode 1 zero_lt_one
    rw [Filter.EventuallyEq.deriv_eq hce, deriv_const', neg_zero, zero_add,
      rpow_sub_one_eq_mul (hpos 1 zero_le_one)] at hode1
    have h2 := (mul_eq_zero.mp (by linarith : u 1 * (lam - rho * (u 1) ^ (p - 2)) = 0)).resolve_left
      (hpos 1 zero_le_one).ne'
    exact eq_rpow_inv_of_rpow_eq (hpos 1 zero_le_one).le (by linarith)
      (by field_simp [hrho.ne']; linarith)
  have hV_const : ∀ x ≥ (0 : ℝ), V x = -(p - 2) * lam := fun x hx ↦ by
    dsimp [V]; rw [hu_const x hx, hu1_eq]
    have hpow : ys ^ (p - 2) = lam / rho := by
      dsimp [ys]; rw [← Real.rpow_mul (div_pos hlam hrho).le,
        show 1 / (p - 2) * (p - 2) = 1 by field_simp [(by linarith : p - 2 ≠ 0)], Real.rpow_one]
    rw [hpow]; field_simp [hrho.ne']; ring
  obtain ⟨B_cut, hB_cut⟩ := TauCeti.exists_abs_deriv_spliceCutoff_le
  let c : ℝ := (p - 2) * lam
  have hc_pos : 0 < c := mul_pos (by linarith) hlam
  let L : ℝ := 2 * (B_cut + 1) / Real.sqrt c + 1
  have hB_nn : 0 ≤ B_cut := (abs_nonneg _).trans (hB_cut 0)
  have hL_pos : 0 < L := by positivity
  let a : ℝ := R₀ + 1
  let m : ℝ := a + 2 * L
  have ha_pos : 0 < a := by dsimp [a]; linarith
  let φ : ℝ → ℝ := fun x ↦ TauCeti.spliceCutoff ((x - m) / L)
  have hφ_c1 : ContDiff ℝ 1 φ :=
    (TauCeti.contDiff_spliceCutoff (n := 1)).comp ((contDiff_id.sub contDiff_const).div_const L)
  have hφ_zero : ∀ x, x ∉ Icc a (a + 4 * L) → φ x = 0 := fun x hx ↦ by
    dsimp [φ, m]; apply TauCeti.spliceCutoff_eq_zero
    rw [mem_Icc, not_and_or, not_le, not_le] at hx
    rw [abs_div, abs_of_pos hL_pos, le_div_iff₀ hL_pos]
    rcases hx with hlt | hgt
    · rw [abs_of_neg (by linarith)]; linarith
    · rw [abs_of_pos (by linarith)]; linarith
  have htsup : tsupport φ ⊆ Icc a (a + 4 * L) :=
    closure_minimal (fun x hx ↦ by by_contra hnot; exact hx (hφ_zero x hnot)) isClosed_Icc
  have hQ_eq : ∫ x in Ioi (0 : ℝ), ((deriv φ x) ^ 2 + V x * (φ x) ^ 2) =
      ∫ x in a..(a + 4 * L), ((deriv φ x) ^ 2 - c * (φ x) ^ 2) := by
    rw [setIntegral_Ioi_eq_intervalIntegral_of_subset (a := a) (b := a + 4 * L) ha_pos
      (by linarith : a ≤ a + 4 * L)]
    · refine intervalIntegral.integral_congr fun x hx ↦ ?_
      rw [uIcc_of_le (by linarith)] at hx
      have hx0 : 0 ≤ x := ha_pos.le.trans hx.1
      rw [hV_const x hx0]; dsimp [c]; ring
    · intro x hx
      have hd0 := Filter.EventuallyEq.deriv_eq (eventually_of_mem
        (isClosed_Icc.isOpen_compl.mem_nhds hx) fun y hy ↦ hφ_zero y hy)
      rw [hφ_zero x hx, hd0]; simp
  have hi1 : IntervalIntegrable (fun x ↦ (deriv φ x) ^ 2) volume a (a + 4 * L) :=
    ((hφ_c1.continuous_deriv le_rfl).pow 2).intervalIntegrable _ _
  have hi2 : IntervalIntegrable (fun x ↦ c * (φ x) ^ 2) volume a (a + 4 * L) :=
    (continuous_const.mul (hφ_c1.continuous.pow 2)).intervalIntegrable _ _
  have hup : ∫ x in a..(a + 4 * L), (deriv φ x) ^ 2 ≤ 4 * (B_cut + 1) ^ 2 / L := by
    have hbd : ∀ x, (deriv φ x) ^ 2 ≤ ((B_cut + 1) / L) ^ 2 := fun x ↦ by
      have hd := ((TauCeti.contDiff_spliceCutoff (n := 1)).differentiable one_ne_zero
        ((x - m) / L)).hasDerivAt.comp x (((hasDerivAt_id x).sub_const m).div_const L)
      have hdeq : deriv φ x = deriv TauCeti.spliceCutoff ((x - m) / L) * (1 / L) := hd.deriv
      have habs : |deriv φ x| ≤ (B_cut + 1) / L := by
        rw [hdeq, abs_mul, abs_of_pos (one_div_pos.mpr hL_pos)]
        calc |deriv TauCeti.spliceCutoff ((x - m) / L)| * (1 / L)
            ≤ (B_cut + 1) * (1 / L) :=
              mul_le_mul_of_nonneg_right ((hB_cut _).trans (by linarith)) (by positivity)
          _ = (B_cut + 1) / L := by ring
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) habs 2
    have hle := intervalIntegral.integral_mono_on (by linarith) hi1 intervalIntegrable_const
      fun x _ ↦ hbd x
    have hconst : ∫ _ in a..(a + 4 * L), ((B_cut + 1) / L) ^ 2 = 4 * (B_cut + 1) ^ 2 / L := by
      simp only [intervalIntegral.integral_const, smul_eq_mul, add_sub_cancel_left]
      field_simp [hL_pos.ne']
    linarith
  have hlow : 2 * c * L ≤ ∫ x in a..(a + 4 * L), c * (φ x) ^ 2 := by
    let m₁ : ℝ := a + L
    let m₂ : ℝ := a + 3 * L
    have hm : a ≤ m₁ ∧ m₁ ≤ m₂ ∧ m₂ ≤ a + 4 * L := ⟨by linarith, by linarith, by linarith⟩
    have h1 : IntervalIntegrable (fun x ↦ c * (φ x) ^ 2) volume a m₁ :=
      hi2.mono_set (uIcc_subset_uIcc_left (by
        rw [uIcc_of_le (by linarith : a ≤ a + 4 * L), mem_Icc]; exact ⟨hm.1, by linarith⟩))
    have h2 : IntervalIntegrable (fun x ↦ c * (φ x) ^ 2) volume m₁ m₂ :=
      hi2.mono_set (by
        rw [uIcc_of_le (by linarith : a ≤ a + 4 * L), uIcc_of_le hm.2.1]
        exact fun t ht ↦ ⟨hm.1.trans (mem_Icc.mp ht).1, (mem_Icc.mp ht).2.trans hm.2.2⟩)
    have h3 : IntervalIntegrable (fun x ↦ c * (φ x) ^ 2) volume m₂ (a + 4 * L) :=
      hi2.mono_set (uIcc_subset_uIcc_right (by
        rw [uIcc_of_le (by linarith : a ≤ a + 4 * L), mem_Icc]; exact ⟨by linarith, hm.2.2⟩))
    have hmid : 2 * c * L ≤ ∫ x in m₁..m₂, c * (φ x) ^ 2 := by
      have hle : ∫ _ in m₁..m₂, c ≤ ∫ x in m₁..m₂, c * (φ x) ^ 2 :=
        intervalIntegral.integral_mono_on hm.2.1 intervalIntegrable_const h2 fun x hx ↦ by
          have h1' : φ x = 1 := TauCeti.spliceCutoff_eq_one (by
            rw [abs_div, abs_of_pos hL_pos, div_le_one hL_pos, abs_le]
            dsimp [m, m₁, m₂] at hx ⊢; constructor <;> linarith [hx.1, hx.2])
          rw [h1']; simp
      have heq : ∫ _ in m₁..m₂, c = 2 * c * L := by simp [m₁, m₂]; ring
      linarith
    have hsum := intervalIntegral.integral_add_adjacent_intervals (μ := volume) (h1.trans h2) h3
    rw [← intervalIntegral.integral_add_adjacent_intervals (μ := volume) h1 h2] at hsum
    have hnn1 : 0 ≤ ∫ x in a..m₁, c * (φ x) ^ 2 :=
      intervalIntegral.integral_nonneg hm.1 fun _ _ ↦ by positivity
    have hnn2 : 0 ≤ ∫ x in m₂..(a + 4 * L), c * (φ x) ^ 2 :=
      intervalIntegral.integral_nonneg hm.2.2 fun _ _ ↦ by positivity
    linarith
  have hlt_frac : 4 * (B_cut + 1) ^ 2 / L < 2 * c * L := by
    have hL_sq : (2 * (B_cut + 1) / Real.sqrt c) ^ 2 < L ^ 2 :=
      pow_lt_pow_left₀ (by dsimp [L]; linarith) (by positivity) (by norm_num)
    rw [div_pow, Real.sq_sqrt hc_pos.le, div_lt_iff₀ hc_pos] at hL_sq
    rw [div_lt_iff₀ hL_pos]; nlinarith
  have hneg : ∫ x in a..(a + 4 * L), ((deriv φ x) ^ 2 - c * (φ x) ^ 2) < 0 := by
    rw [intervalIntegral.integral_sub hi1 hi2]; linarith
  have hst := hstab φ hφ_c1 (isCompact_Icc.of_isClosed_subset isClosed_closure htsup)
    (htsup.trans fun x hx ↦ by
      rw [mem_Ioi]; dsimp [a] at hx; linarith [(mem_Icc.mp hx).1])
  dsimp only [V] at hQ_eq; linarith

private lemma energy_nonpos_of_pos_sol_Ici {p lam rho : ℝ} (hp : 2 < p) (hlam : 0 < lam)
    (hrho : 0 < rho) {u : ℝ → ℝ} (hpos : ∀ x ∈ Ici (0 : ℝ), 0 < u x)
    (hc2 : ContDiffOn ℝ 2 u (Ici 0))
    (hode : ∀ x ∈ Ioi (0 : ℝ), -deriv (deriv u) x + lam * u x = rho * (u x) ^ (p - 1))
    (hE_ne_min : nlsEnergy lam rho p (u 0) (derivWithin u (Ici 0) 0) ≠
      -lam * ((lam / rho) ^ (1 / (p - 2))) ^ 2 +
        (2 * rho / p) * ((lam / rho) ^ (1 / (p - 2))) ^ p) :
    nlsEnergy lam rho p (u 0) (derivWithin u (Ici 0) 0) ≤ 0 := by
  let u' : ℝ → ℝ := derivWithin u (Ici 0)
  let E : ℝ := nlsEnergy lam rho p (u 0) (u' 0)
  let y0 : ℝ := nlsSoliton lam rho p 0
  obtain ⟨⟨_, hys_lt_y0⟩, _, hF_le_0, hode_gt_ys, hF_unbdd⟩ := nlsPotential_facts hp hlam hrho
  have hE_const : ∀ x ≥ (0 : ℝ), u' x ^ 2 + (-lam * u x ^ 2 + (2 * rho / p) * u x ^ p) = E :=
    fun x hx ↦ by
      have h := nlsEnergy_const_on_Ici hp hc2 hpos hode x hx 0 le_rfl
      rw [nlsEnergy_def, nlsEnergy_def] at h; dsimp [E, u']; rw [nlsEnergy_def]; linarith
  have hu'_cont : ContinuousOn u' (Ici 0) :=
    hc2.continuousOn_derivWithin (uniqueDiffOn_Ici 0) (by norm_num)
  have hu_diff : ∀ x > 0, HasDerivAt u (u' x) x ∧
      HasDerivAt u' (lam * u x - rho * (u x) ^ (p - 1)) x := fun x hx ↦ by
    obtain ⟨hd1, hd2⟩ := hasDerivAt_deriv_of_contDiffOn_mem_interior hc2 (by rwa [interior_Ici])
    have heq : ∀ y > 0, u' y = deriv u y := fun y hy ↦ derivWithin_of_mem_nhds (Ici_mem_nhds hy)
    exact ⟨hd1.congr_deriv (heq x hx).symm, (hd2.congr_of_eventuallyEq
      (eventually_of_mem (Ioi_mem_nhds hx) heq)).congr_deriv (by linarith [hode x hx])⟩
  by_contra hE_gt; rw [not_le] at hE_gt
  by_cases hneg_ex : ∃ x₀ ≥ (0 : ℝ), u' x₀ < 0
  · obtain ⟨x₀, hx₀, hx₀_neg⟩ := hneg_ex
    have hstay_neg : ∀ x ≥ x₀, u' x < 0 := fun x hx ↦ by
      by_contra hx_nn; rw [not_lt] at hx_nn
      have hx_gt : x₀ < x := lt_of_le_of_ne hx (fun h ↦ by subst h; linarith)
      let S : Set ℝ := Icc x₀ x ∩ u' ⁻¹' Ici 0
      have hS_closed : IsClosed S :=
        (hu'_cont.mono fun t ht ↦ hx₀.trans (mem_Icc.mp ht).1).preimage_isClosed_of_isClosed
          isClosed_Icc isClosed_Ici
      let t₁ : ℝ := sInf S
      have ht₁_mem := hS_closed.csInf_mem ⟨x, right_mem_Icc.mpr hx_gt.le, hx_nn⟩
        ⟨x₀, fun _ (h : _ ∈ Icc x₀ x ∩ _) ↦ h.1.1⟩
      have ht₁_gt : x₀ < t₁ := lt_of_le_of_ne ht₁_mem.1.1 (fun h ↦ by
        have h_ge : 0 ≤ u' t₁ := ht₁_mem.2; rw [← h] at h_ge; linarith)
      have ht₁_zero : u' t₁ = 0 := by
        by_contra ht₁_pos
        have hpos' : 0 < u' t₁ := lt_of_le_of_ne ht₁_mem.2 (Ne.symm ht₁_pos)
        obtain ⟨δ, hδ, hδ_sub⟩ := Metric.nhdsWithin_basis_ball.eventually_iff.mp
          ((hu'_cont t₁ (hx₀.trans ht₁_mem.1.1)).tendsto.eventually (lt_mem_nhds hpos'))
        let s : ℝ := max x₀ (t₁ - δ / 2)
        have hs_sub : s ∈ Metric.ball t₁ δ ∩ Ici 0 :=
          ⟨by rw [Metric.mem_ball, Real.dist_eq, abs_lt]
              have hle : t₁ - δ / 2 ≤ s := le_max_right _ _
              have hle2 : s ≤ t₁ := max_le ht₁_gt.le (by linarith)
              constructor <;> linarith,
           hx₀.trans (le_max_left _ _)⟩
        have hs_mem : s ∈ S := ⟨⟨le_max_left _ _, by
          dsimp [s]; exact max_le hx_gt.le (by linarith [ht₁_mem.1.2])⟩, (hδ_sub hs_sub).le⟩
        exact not_le.mpr (max_lt ht₁_gt (by linarith))
          (csInf_le ⟨x₀, fun _ (h : _ ∈ Icc x₀ x ∩ _) ↦ h.1.1⟩ hs_mem)
      have hy0_lt : y0 < u t₁ := by
        by_contra hle; rw [not_lt] at hle
        have hF := (hF_le_0 (u t₁) (hpos t₁ (hx₀.trans ht₁_mem.1.1))).mpr hle
        have hE := hE_const t₁ (hx₀.trans ht₁_mem.1.1); rw [ht₁_zero] at hE
        dsimp only at hF; linarith
      have hu_anti : AntitoneOn u (Icc x₀ t₁) := antitoneOn_of_deriv_nonpos (convex_Icc x₀ t₁)
        (hc2.continuousOn.mono fun t ht ↦ hx₀.trans (mem_Icc.mp ht).1)
        (fun t ht ↦ by
          rw [interior_Icc] at ht
          exact (hu_diff t (hx₀.trans_lt ht.1)).1.differentiableAt.differentiableWithinAt)
        fun t ht ↦ by
          rw [interior_Icc] at ht; rw [(hu_diff t (hx₀.trans_lt ht.1)).1.deriv]
          by_contra hnn; rw [not_le] at hnn
          have hmem : t ∈ S := ⟨⟨ht.1.le, ht.2.le.trans ht₁_mem.1.2⟩, hnn.le⟩
          have hle := csInf_le ⟨x₀, fun _ (h : _ ∈ Icc x₀ x ∩ _) ↦ h.1.1⟩ hmem
          linarith [ht.2]
      have hu'_anti : AntitoneOn u' (Icc x₀ t₁) := antitoneOn_of_deriv_nonpos (convex_Icc x₀ t₁)
        (hu'_cont.mono fun t ht ↦ hx₀.trans (mem_Icc.mp ht).1)
        (fun t ht ↦ by
          rw [interior_Icc] at ht
          exact (hu_diff t (hx₀.trans_lt ht.1)).2.differentiableAt.differentiableWithinAt)
        fun t ht ↦ by
          rw [interior_Icc] at ht; rw [(hu_diff t (hx₀.trans_lt ht.1)).2.deriv]
          have hle := hu_anti ⟨ht.1.le, ht.2.le⟩ ⟨ht₁_gt.le, le_rfl⟩ ht.2.le
          exact (hode_gt_ys (u t) (hys_lt_y0.trans_le (hy0_lt.le.trans hle))).le
      have h_anti := hu'_anti ⟨le_rfl, ht₁_gt.le⟩ ⟨ht₁_gt.le, le_rfl⟩ ht₁_gt.le
      linarith
    let T₀ : ℝ := max x₀ 1
    have hT₀_pos : 0 < T₀ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    have hu_anti := antitoneOn_of_deriv_nonpos (convex_Ici T₀)
      (hc2.continuousOn.mono fun t (ht : T₀ ≤ t) ↦ hT₀_pos.le.trans ht)
      (fun t ht ↦ by
        rw [interior_Ici] at ht
        exact (hu_diff t (hT₀_pos.trans ht)).1.differentiableAt.differentiableWithinAt)
      fun t ht ↦ by
        rw [interior_Ici] at ht; rw [(hu_diff t (hT₀_pos.trans ht)).1.deriv]
        exact (hstay_neg t ((le_max_left x₀ 1).trans (mem_Ioi.mp ht).le)).le
    have hE_const' : ∀ x ≥ (0 : ℝ), u' x ^ 2 + (-lam * u x ^ 2 + (2 * rho / p) * u x ^ p) =
        u' 0 ^ 2 + (-lam * u 0 ^ 2 + (2 * rho / p) * u 0 ^ p) := fun x hx ↦ by
      rw [hE_const x hx, hE_const 0 le_rfl]
    have hE_ne' : u' 0 ^ 2 + (-lam * u 0 ^ 2 + (2 * rho / p) * u 0 ^ p) ≠
        -lam * ((lam / rho) ^ (1 / (p - 2))) ^ 2 +
          (2 * rho / p) * ((lam / rho) ^ (1 / (p - 2))) ^ p := by
      have h0 := hE_const 0 le_rfl
      rw [h0]; dsimp [E, u']; rw [nlsEnergy_def] at hE_ne_min; exact hE_ne_min
    have hE_nz' : u' 0 ^ 2 + (-lam * u 0 ^ 2 + (2 * rho / p) * u 0 ^ p) ≠ 0 := by
      have h0 := hE_const 0 le_rfl
      rw [h0]; dsimp [E, u']; exact hE_gt.ne'
    exact exists_zero_deriv_or_unbounded_aux (T := T₀) (B := u T₀) hp hlam hrho hT₀_pos hpos
      hu_diff hE_const' hE_ne' hE_nz'
      (Or.inr fun x hx ↦ (hstay_neg x ((le_max_left x₀ 1).trans hx)).le)
      fun x hx ↦ hu_anti le_rfl hx hx
  · push Not at hneg_ex
    obtain ⟨M, _, hM_F⟩ := hF_unbdd E
    have hu_bdd : ∀ x ≥ (1 : ℝ), u x ≤ M := fun x hx ↦ by
      by_contra hgt; rw [not_le] at hgt
      have := hM_F (u x) hgt.le; have := hE_const x (by linarith)
      nlinarith [sq_nonneg (u' x)]
    have hE_const' : ∀ x ≥ (0 : ℝ), u' x ^ 2 + (-lam * u x ^ 2 + (2 * rho / p) * u x ^ p) =
        u' 0 ^ 2 + (-lam * u 0 ^ 2 + (2 * rho / p) * u 0 ^ p) := fun x hx ↦ by
      rw [hE_const x hx, hE_const 0 le_rfl]
    have hE_ne' : u' 0 ^ 2 + (-lam * u 0 ^ 2 + (2 * rho / p) * u 0 ^ p) ≠
        -lam * ((lam / rho) ^ (1 / (p - 2))) ^ 2 +
          (2 * rho / p) * ((lam / rho) ^ (1 / (p - 2))) ^ p := by
      have h0 := hE_const 0 le_rfl
      rw [h0]; dsimp [E, u']; rw [nlsEnergy_def] at hE_ne_min; exact hE_ne_min
    have hE_nz' : u' 0 ^ 2 + (-lam * u 0 ^ 2 + (2 * rho / p) * u 0 ^ p) ≠ 0 := by
      have h0 := hE_const 0 le_rfl
      rw [h0]; dsimp [E, u']; exact hE_gt.ne'
    exact exists_zero_deriv_or_unbounded_aux (T := 1) (B := M) hp hlam hrho zero_lt_one hpos
      hu_diff hE_const' hE_ne' hE_nz' (Or.inl fun x hx ↦ hneg_ex x (by linarith)) hu_bdd

private lemma exists_nodal_interval_of_neg_energy {p lam rho R₀ : ℝ} (hp : 2 < p) (hlam : 0 < lam)
    (hrho : 0 < rho) (hR₀ : 0 ≤ R₀) {u : ℝ → ℝ} (hpos : ∀ x ∈ Ici (0 : ℝ), 0 < u x)
    (hc2 : ContDiffOn ℝ 2 u (Ici 0))
    (hode : ∀ x ∈ Ioi (0 : ℝ), -deriv (deriv u) x + lam * u x = rho * (u x) ^ (p - 1))
    (hE_ne_min : nlsEnergy lam rho p (u 0) (derivWithin u (Ici 0) 0) ≠
      -lam * ((lam / rho) ^ (1 / (p - 2))) ^ 2 +
        (2 * rho / p) * ((lam / rho) ^ (1 / (p - 2))) ^ p)
    (hE_neg : nlsEnergy lam rho p (u 0) (derivWithin u (Ici 0) 0) < 0) :
    ∃ a b sgn : ℝ, R₀ < a ∧ a < b ∧ (sgn = 1 ∨ sgn = -1) ∧
      (∀ x ∈ Ioo a b, 0 < sgn * derivWithin u (Ici 0) x) ∧
      derivWithin u (Ici 0) a = 0 ∧ derivWithin u (Ici 0) b = 0 ∧
      sgn * (lam * u b - rho * (u b) ^ (p - 1)) < 0 := by
  let u' : ℝ → ℝ := derivWithin u (Ici 0)
  let ys : ℝ := (lam / rho) ^ (1 / (p - 2))
  let y0 : ℝ := nlsSoliton lam rho p 0
  obtain ⟨_, _, hF_le_0, _, _⟩ := nlsPotential_facts hp hlam hrho
  have hE_const : ∀ x ≥ (0 : ℝ), u' x ^ 2 + (-lam * u x ^ 2 + (2 * rho / p) * u x ^ p) =
      u' 0 ^ 2 + (-lam * u 0 ^ 2 + (2 * rho / p) * u 0 ^ p) := fun x hx ↦ by
    have h := nlsEnergy_const_on_Ici hp hc2 hpos hode x hx 0 le_rfl
    rw [nlsEnergy_def, nlsEnergy_def] at h; linarith
  have hu'_cont : ContinuousOn u' (Ici 0) :=
    hc2.continuousOn_derivWithin (uniqueDiffOn_Ici 0) (by norm_num)
  have hu_diff : ∀ x > 0, HasDerivAt u (u' x) x ∧
      HasDerivAt u' (lam * u x - rho * (u x) ^ (p - 1)) x := fun x hx ↦ by
    obtain ⟨hd1, hd2⟩ := hasDerivAt_deriv_of_contDiffOn_mem_interior hc2 (by rwa [interior_Ici])
    have heq : ∀ y > 0, u' y = deriv u y := fun y hy ↦ derivWithin_of_mem_nhds (Ici_mem_nhds hy)
    exact ⟨hd1.congr_deriv (heq x hx).symm, (hd2.congr_of_eventuallyEq
      (eventually_of_mem (Ioi_mem_nhds hx) heq)).congr_deriv (by linarith [hode x hx])⟩
  have hu_lt_y0 : ∀ x ≥ (0 : ℝ), u x < y0 := fun x hx ↦ by
    by_contra hge; rw [not_lt] at hge
    have hF_nn : 0 ≤ -lam * u x ^ 2 + (2 * rho / p) * u x ^ p := by
      by_contra hlt; rw [not_le] at hlt
      have hle : u x ≤ y0 := (hF_le_0 (u x) (hpos x hx)).mp hlt.le
      have heq : u x = y0 := le_antisymm hle hge
      rw [heq] at hlt
      have hF0 : (fun y ↦ -lam * y ^ 2 + (2 * rho / p) * y ^ p) y0 = 0 := by
        have hp0 : p ≠ 0 := by linarith
        have hp2 : 0 < p - 2 := by linarith
        have hy0_pos : 0 < y0 := nlsSoliton_pos hp hlam hrho 0
        have hy0_pow : y0 ^ (p - 2) = p * lam / (2 * rho) := by
          dsimp [y0]; rw [nlsSoliton_zero, ← Real.rpow_mul (by positivity),
            show 1 / (p - 2) * (p - 2) = 1 by field_simp [hp2.ne'], Real.rpow_one]
        dsimp only
        rw [rpow_eq_sq_mul hy0_pos, hy0_pow]
        exact show -lam * y0 ^ 2 + 2 * rho / p * (y0 ^ 2 * (p * lam / (2 * rho))) = 0 by
          field_simp [hp0, hrho.ne']; ring
      dsimp only at hF0; linarith
    have hE' := hE_neg; rw [nlsEnergy_def] at hE'
    linarith [hE_const x hx, sq_nonneg (u' x)]
  have hz_freq : ∀ T > R₀, ∃ t ≥ T, u' t = 0 := fun T hT_gt ↦ by
    by_contra hno; push Not at hno
    have hT_pos : 0 < T := hR₀.trans_lt hT_gt
    have hsign : (∀ x ≥ T, 0 ≤ u' x) ∨ (∀ x ≥ T, u' x ≤ 0) := by
      rcases lt_or_gt_of_ne (hno T le_rfl) with hlt | hgt
      · right; intro x hx; by_contra hge; rw [not_le] at hge
        obtain ⟨c, hc, hce⟩ := intermediate_value_Icc hx
          (hu'_cont.mono fun t ht ↦ hT_pos.le.trans (mem_Icc.mp ht).1) ⟨hlt.le, hge.le⟩
        exact hno c hc.1 hce
      · left; intro x hx; by_contra hle; rw [not_le] at hle
        obtain ⟨c, hc, hce⟩ := intermediate_value_Icc' hx
          (hu'_cont.mono fun t ht ↦ hT_pos.le.trans (mem_Icc.mp ht).1) ⟨hle.le, hgt.le⟩
        exact hno c hc.1 hce
    have hE_ne' : u' 0 ^ 2 + (-lam * u 0 ^ 2 + (2 * rho / p) * u 0 ^ p) ≠
        -lam * ((lam / rho) ^ (1 / (p - 2))) ^ 2 +
          (2 * rho / p) * ((lam / rho) ^ (1 / (p - 2))) ^ p := by
      rw [nlsEnergy_def] at hE_ne_min; intro h; apply hE_ne_min; linarith
    have hE_nz' : u' 0 ^ 2 + (-lam * u 0 ^ 2 + (2 * rho / p) * u 0 ^ p) ≠ 0 := by
      rw [nlsEnergy_def] at hE_neg; linarith
    exact exists_zero_deriv_or_unbounded_aux (T := T) (B := y0) hp hlam hrho hT_pos hpos hu_diff
      hE_const hE_ne' hE_nz' hsign fun x hx ↦ (hu_lt_y0 x (hT_pos.le.trans hx)).le
  obtain ⟨a, ha_gt, ha_zero⟩ := hz_freq (R₀ + 1) (by linarith)
  have ha_lt : R₀ < a := by linarith [ha_gt]
  have ha_pos : 0 < a := hR₀.trans_lt ha_lt
  have hne_ys : ∀ t ≥ (0 : ℝ), u' t = 0 → lam * u t - rho * (u t) ^ (p - 1) ≠ 0 :=
    fun t ht hzt h0 ↦ by
      rw [rpow_sub_one_eq_mul (hpos t ht)] at h0
      have hfac : u t * (lam - rho * (u t) ^ (p - 2)) = 0 := by linarith
      have h2 := (mul_eq_zero.mp hfac).resolve_left (hpos t ht).ne'
      have hut : u t = ys := eq_rpow_inv_of_rpow_eq (hpos t ht).le (by linarith)
        (by field_simp [hrho.ne']; linarith)
      have := hE_const t ht; rw [hzt, hut] at this
      rw [nlsEnergy_def] at hE_ne_min; exact hE_ne_min (by linarith)
  have hex_nz : ∃ δ₁ > 0, ∀ t ∈ Ioo a (a + δ₁), u' t ≠ 0 := by
    obtain ⟨δ₁, hδ₁, hδ₁_sub⟩ := Metric.nhdsWithin_basis_ball.eventually_iff.mp
      ((hu_diff a ha_pos).2.tendsto_slope_zero_right.eventually_ne (hne_ys a ha_pos.le ha_zero))
    refine ⟨δ₁, hδ₁, fun t ht h0 ↦ ?_⟩
    have ht1 : a < t := ht.1
    have ht2 : t < a + δ₁ := ht.2
    have ht_in : t - a ∈ Metric.ball (0 : ℝ) δ₁ ∩ Ioi 0 :=
      ⟨by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (sub_pos.mpr ht1)]
          linarith, sub_pos.mpr ht1⟩
    have h1 := hδ₁_sub ht_in
    rw [show a + (t - a) = t by ring, ha_zero, h0, sub_zero, smul_zero] at h1
    exact h1 rfl
  obtain ⟨δ₁, hδ₁_pos, hδ₁_nz⟩ := hex_nz
  obtain ⟨t₂, ht₂_ge, ht₂_zero⟩ := hz_freq (a + δ₁) (by linarith)
  let S : Set ℝ := Icc (a + δ₁) t₂ ∩ u' ⁻¹' {0}
  have hS_closed : IsClosed S :=
    (hu'_cont.mono fun t ht ↦ by
      have ht1 : a + δ₁ ≤ t := (mem_Icc.mp ht).1
      exact show (0 : ℝ) ≤ t by linarith).preimage_isClosed_of_isClosed
      isClosed_Icc isClosed_singleton
  let b : ℝ := sInf S
  have hb_mem := hS_closed.csInf_mem ⟨t₂, right_mem_Icc.mpr ht₂_ge, ht₂_zero⟩
    ⟨a + δ₁, fun _ (h : _ ∈ Icc (a + δ₁) t₂ ∩ _) ↦ h.1.1⟩
  have hab : a < b := lt_of_lt_of_le (by linarith) hb_mem.1.1
  have hIoo_nz : ∀ t ∈ Ioo a b, u' t ≠ 0 := fun t ht h0 ↦ by
    rcases lt_or_ge t (a + δ₁) with hlt | hge
    · exact hδ₁_nz t ⟨ht.1, hlt⟩ h0
    · have hmem : t ∈ S := ⟨⟨hge, ht.2.le.trans hb_mem.1.2⟩, h0⟩
      have hle := csInf_le ⟨a + δ₁, fun _ (h : _ ∈ Icc (a + δ₁) t₂ ∩ _) ↦ h.1.1⟩ hmem
      exact not_le.mpr ht.2 hle
  let sgn : ℝ := if 0 < u' ((a + b) / 2) then 1 else -1
  have hsgn_or : sgn = 1 ∨ sgn = -1 := by dsimp [sgn]; split_ifs <;> simp
  have hsgn_ne : sgn ≠ 0 := by rcases hsgn_or with h | h <;> rw [h] <;> norm_num
  have hw_pos : ∀ x ∈ Ioo a b, 0 < sgn * u' x := fun x hx ↦ by
    have hsign : 0 < sgn * u' ((a + b) / 2) := by
      dsimp [sgn]; split_ifs with h
      · simpa using h
      · have hne := hIoo_nz ((a + b) / 2) ⟨by linarith, by linarith⟩
        linarith [lt_of_le_of_ne (not_lt.mp h) hne]
    by_contra hle; rw [not_lt] at hle
    have hlt : sgn * u' x < 0 := lt_of_le_of_ne hle (mul_ne_zero hsgn_ne (hIoo_nz x hx))
    have hw_cont : ContinuousOn (fun t ↦ sgn * u' t) (Ioi 0) :=
      continuousOn_const.mul (hu'_cont.mono Ioi_subset_Ici_self)
    rcases le_total x ((a + b) / 2) with hxl | hxr
    · obtain ⟨c, hc, hce⟩ := intermediate_value_Icc hxl
        (hw_cont.mono fun t ht ↦ lt_trans ha_pos (hx.1.trans_le (mem_Icc.mp ht).1))
        ⟨hlt.le, hsign.le⟩
      exact absurd ((mul_eq_zero.mp hce).resolve_left hsgn_ne)
        (hIoo_nz c ⟨hx.1.trans_le hc.1, hc.2.trans_lt (by linarith)⟩)
    · obtain ⟨c, hc, hce⟩ := intermediate_value_Icc' hxr
        (hw_cont.mono fun t ht ↦
          lt_trans ha_pos ((by linarith : a < (a + b) / 2).trans_le (mem_Icc.mp ht).1))
        ⟨hlt.le, hsign.le⟩
      exact absurd ((mul_eq_zero.mp hce).resolve_left hsgn_ne)
        (hIoo_nz c ⟨(by linarith : a < (a + b) / 2).trans_le hc.1, hc.2.trans_lt hx.2⟩)
  have hw'_b_le : sgn * (lam * u b - rho * (u b) ^ (p - 1)) ≤ 0 := by
    have hd := (hu_diff b (ha_pos.trans hab)).2.const_mul sgn
    have hslope := (hasDerivAt_iff_tendsto_slope.mp hd).mono_left
      (nhdsWithin_mono (s := Iio b) b fun _ hx ↦ ne_of_lt (mem_Iio.mp hx))
    refine le_of_tendsto hslope ?_
    filter_upwards [Ioo_mem_nhdsLT hab] with t ht
    rw [slope_def_field, hb_mem.2, mul_zero, sub_zero]
    exact div_nonpos_of_nonneg_of_nonpos (hw_pos t ht).le (by linarith [ht.2])
  exact ⟨a, b, sgn, ha_lt, hab, hsgn_or, hw_pos, ha_zero, hb_mem.2,
    lt_of_le_of_ne hw'_b_le (mul_ne_zero hsgn_ne (hne_ys b (ha_pos.trans hab).le hb_mem.2))⟩

private lemma contradict_stable_on_nodal_interval {p lam rho R₀ a b sgn : ℝ}
    (_hp : 2 < p) (hR₀ : 0 ≤ R₀) (ha_gt : R₀ < a) (hab : a < b)
    {u : ℝ → ℝ} (hpos : ∀ x ∈ Ici (0 : ℝ), 0 < u x) (hc2 : ContDiffOn ℝ 2 u (Ici 0))
    (hode : ∀ x ∈ Ioi (0 : ℝ), -deriv (deriv u) x + lam * u x = rho * (u x) ^ (p - 1))
    (ha0 : derivWithin u (Ici 0) a = 0) (hb0 : derivWithin u (Ici 0) b = 0)
    (hw'b : sgn * (lam * u b - rho * (u b) ^ (p - 1)) < 0)
    (hstab : ∀ φ : ℝ → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ Ioi R₀ →
      0 ≤ ∫ x in Ioi (0 : ℝ), ((deriv φ x) ^ 2 +
        (lam - (p - 1) * rho * (u x) ^ (p - 2)) * (φ x) ^ 2)) : False := by
  have ha_pos : 0 < a := hR₀.trans_lt ha_gt
  let u' : ℝ → ℝ := derivWithin u (Ici 0)
  let V : ℝ → ℝ := fun x ↦ lam - (p - 1) * rho * (u x) ^ (p - 2)
  let w : ℝ → ℝ := fun x ↦ sgn * u' x
  let w' : ℝ → ℝ := fun x ↦ sgn * (lam * u x - rho * (u x) ^ (p - 1))
  have hw_diff : ∀ x > 0, HasDerivAt w (w' x) x ∧ HasDerivAt w' (V x * w x) x := fun x hx ↦ by
    obtain ⟨hd1, hd2⟩ := hasDerivAt_deriv_of_contDiffOn_mem_interior hc2 (by rwa [interior_Ici])
    have heq : ∀ y > 0, u' y = deriv u y := fun y hy ↦ derivWithin_of_mem_nhds (Ici_mem_nhds hy)
    have hd1' := hd1.congr_deriv (heq x hx).symm
    have hd2' := (hd2.congr_of_eventuallyEq (eventually_of_mem (Ioi_mem_nhds hx) heq)).congr_deriv
      (by linarith [hode x hx])
    refine ⟨(hd2'.const_mul sgn).congr_deriv ?_, ?_⟩
    · dsimp [w']; have := hode x hx; linear_combination -sgn * this
    · have hrp := (hd1'.rpow_const (p := p - 1) (Or.inl (hpos x hx.le).ne')).const_mul rho
      convert ((hd1'.const_mul lam).sub hrp).const_mul sgn using 1
      dsimp [w, V]; rw [show p - 1 - 1 = p - 2 by ring]; ring
  have hw_a : w a = 0 := by simp [w, u', ha0]
  have hw_b : w b = 0 := by simp [w, u', hb0]
  obtain ⟨B_cut, hB_cut⟩ := TauCeti.exists_abs_deriv_spliceCutoff_le
  have hB_nn : 0 ≤ B_cut := (abs_nonneg _).trans (hB_cut 0)
  let δ : ℝ := (b - a) / 2
  have hδ_pos : 0 < δ := by dsimp [δ]; linarith
  let η : ℝ → ℝ := fun x ↦ TauCeti.spliceCutoff (2 * (x - b) / δ)
  have hη_c1 : ContDiff ℝ 1 η := (TauCeti.contDiff_spliceCutoff (n := 1)).comp
    ((contDiff_const.mul (contDiff_id.sub contDiff_const)).div_const δ)
  have hη_zero : ∀ x, x ∉ Icc (b - δ) (b + δ) → η x = 0 := fun x hx ↦ by
    dsimp [η]; apply TauCeti.spliceCutoff_eq_zero
    rw [mem_Icc, not_and_or, not_le, not_le] at hx
    rw [abs_div, abs_mul, abs_of_pos two_pos, abs_of_pos hδ_pos, le_div_iff₀ hδ_pos]
    rcases hx with hlt | hgt
    · rw [abs_of_neg (by linarith)]; linarith
    · rw [abs_of_pos (by linarith)]; linarith
  have hη_a : η a = 0 := hη_zero a (fun h ↦ by dsimp [δ] at h; linarith [h.1])
  have hη_b : η b = 1 := TauCeti.spliceCutoff_eq_one (by simp)
  have hV_Icc : ContinuousOn V (Icc a (b + δ)) := continuousOn_const.sub (continuousOn_const.mul
    ((hc2.continuousOn.mono fun x hx ↦ ha_pos.le.trans (mem_Icc.mp hx).1).rpow_const
      fun x hx ↦ Or.inl (hpos x (ha_pos.le.trans (mem_Icc.mp hx).1)).ne'))
  have hw_Icc : ContinuousOn w (Icc a (b + δ)) := continuousOn_const.mul
    ((hc2.continuousOn_derivWithin (uniqueDiffOn_Ici 0) (by norm_num)).mono
      fun x hx ↦ ha_pos.le.trans (mem_Icc.mp hx).1)
  have hw'_Icc : ContinuousOn w' (Icc a (b + δ)) := continuousOn_const.mul
    ((continuousOn_const.mul (hc2.continuousOn.mono fun x hx ↦ ha_pos.le.trans (mem_Icc.mp
hx).1)).sub
      (continuousOn_const.mul
        ((hc2.continuousOn.mono fun x hx ↦ ha_pos.le.trans (mem_Icc.mp hx).1).rpow_const
          fun x hx ↦ Or.inl (hpos x (ha_pos.le.trans (mem_Icc.mp hx).1)).ne')))
  let C₀ : ℝ := ∫ x in a..(b + δ), ((deriv η x) ^ 2 + V x * (η x) ^ 2)
  let ε : ℝ := (-w' b) / (|C₀| + 1)
  have hε_pos : 0 < ε := div_pos (neg_pos.mpr hw'b) (by positivity)
  let Q₀ : ℝ := 2 * ε * w' b + ε ^ 2 * C₀
  have hQ₀_neg : Q₀ < 0 := by
    have h1 : ε * (|C₀| + 1) = -w' b := by dsimp [ε]; field_simp [(by positivity : |C₀| + 1 ≠ 0)]
    have h2 : ε ^ 2 * C₀ ≤ ε ^ 2 * |C₀| := mul_le_mul_of_nonneg_left (le_abs_self _) (sq_nonneg _)
    have h3 : ε * |C₀| ≤ -w' b := by nlinarith [hε_pos]
    dsimp [Q₀]; nlinarith [hε_pos]
  let g₀ : ℝ → ℝ := fun x ↦
    ((if x ∈ Icc a b then w' x else 0) + ε * deriv η x) ^ 2 +
      V x * ((if x ∈ Icc a b then w x else 0) + ε * η x) ^ 2
  have hg₀_eq : ∫ x in a..(b + δ), g₀ x = Q₀ := by
    have hA₀ : ∫ x in a..b, (w' x ^ 2 + V x * w x ^ 2) = 0 := by
      have hi : IntervalIntegrable (fun x ↦ w' x ^ 2 + V x * w x ^ 2) volume a b :=
        ((hw'_Icc.mono (Icc_subset_Icc_right (by linarith))).pow 2 |>.add
          ((hV_Icc.mono (Icc_subset_Icc_right (by linarith))).mul
            ((hw_Icc.mono (Icc_subset_Icc_right (by linarith))).pow 2))).intervalIntegrable_of_Icc
          hab.le
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun x ↦ w x * w' x) (f' := fun x ↦ w' x ^ 2 + V x * w x ^ 2) (fun x hx ↦ by
          rw [uIcc_of_le hab.le] at hx
          convert (hw_diff x (ha_pos.trans_le hx.1)).1.mul (hw_diff x (ha_pos.trans_le hx.1)).2
            using 1; ring) hi
      rw [hftc, hw_a, hw_b]; ring
    have hB₀ : ∫ x in a..b, (w' x * deriv η x + V x * w x * η x) = w' b := by
      have hi : IntervalIntegrable (fun x ↦ w' x * deriv η x + V x * w x * η x) volume a b :=
        (((hw'_Icc.mono (Icc_subset_Icc_right (by linarith))).mul
          (hη_c1.continuous_deriv le_rfl).continuousOn).add
          (((hV_Icc.mono (Icc_subset_Icc_right (by linarith))).mul
            (hw_Icc.mono (Icc_subset_Icc_right (by linarith)))).mul
            hη_c1.continuous.continuousOn)).intervalIntegrable_of_Icc hab.le
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun x ↦ w' x * η x) (f' := fun x ↦ w' x * deriv η x + V x * w x * η x) (fun x hx ↦ by
          rw [uIcc_of_le hab.le] at hx
          convert (hw_diff x (ha_pos.trans_le hx.1)).2.mul
            ((hη_c1.differentiable one_ne_zero x).hasDerivAt) using 1; ring) hi
      rw [hftc, hη_a, hη_b]; ring
    have hi₀_ab : IntervalIntegrable g₀ volume a b := by
      have hi_ab : IntervalIntegrable
          (fun x ↦ (w' x + ε * deriv η x) ^ 2 + V x * (w x + ε * η x) ^ 2) volume a b :=
        ((((hw'_Icc.mono (Icc_subset_Icc_right (by linarith))).add
          (continuousOn_const.mul (hη_c1.continuous_deriv le_rfl).continuousOn)).pow 2).add
          ((hV_Icc.mono (Icc_subset_Icc_right (by linarith))).mul
            (((hw_Icc.mono (Icc_subset_Icc_right (by linarith))).add
              (continuousOn_const.mul hη_c1.continuous.continuousOn)).pow
2))).intervalIntegrable_of_Icc
          hab.le
      refine hi_ab.congr fun x hx ↦ ?_
      rw [uIoc_of_le hab.le] at hx; have hx' : x ∈ Icc a b := ⟨hx.1.le, hx.2⟩
      simp only [g₀, hx', ↓reduceIte]
    have hi₀_bd : IntervalIntegrable g₀ volume b (b + δ) := by
      have hi_bd : IntervalIntegrable
          (fun x ↦ (ε * deriv η x) ^ 2 + V x * (ε * η x) ^ 2) volume b (b + δ) :=
        (((continuousOn_const.mul (hη_c1.continuous_deriv le_rfl).continuousOn).pow 2).add
          ((hV_Icc.mono (Icc_subset_Icc_left hab.le)).mul
            ((continuousOn_const.mul
              hη_c1.continuous.continuousOn).pow 2))).intervalIntegrable_of_Icc
          (by linarith : b ≤ b + δ)
      refine hi_bd.congr fun x hx ↦ ?_
      rw [uIoc_of_le (by linarith : b ≤ b + δ)] at hx
      have hnot : x ∉ Icc a b := fun h ↦ absurd h.2 (not_le.mpr hx.1)
      simp only [g₀, hnot, ↓reduceIte, zero_add]
    have hab_ev : ∫ x in a..b, g₀ x =
        2 * ε * w' b + ε ^ 2 * ∫ x in a..b, ((deriv η x) ^ 2 + V x * (η x) ^ 2) := by
      have hiA : IntervalIntegrable (fun x ↦ w' x ^ 2 + V x * w x ^ 2) volume a b :=
        ((hw'_Icc.mono (Icc_subset_Icc_right (by linarith))).pow 2 |>.add
          ((hV_Icc.mono (Icc_subset_Icc_right (by linarith))).mul
            ((hw_Icc.mono (Icc_subset_Icc_right (by linarith))).pow 2))).intervalIntegrable_of_Icc
          hab.le
      have hiB : IntervalIntegrable
          (fun x ↦ 2 * ε * (w' x * deriv η x + V x * w x * η x)) volume a b :=
        ((((hw'_Icc.mono (Icc_subset_Icc_right (by linarith))).mul
          (hη_c1.continuous_deriv le_rfl).continuousOn).add
          (((hV_Icc.mono (Icc_subset_Icc_right (by linarith))).mul
            (hw_Icc.mono (Icc_subset_Icc_right (by linarith)))).mul
            hη_c1.continuous.continuousOn)).const_mul (2 * ε)).intervalIntegrable_of_Icc hab.le
      have hiC : IntervalIntegrable
          (fun x ↦ ε ^ 2 * ((deriv η x) ^ 2 + V x * (η x) ^ 2)) volume a b :=
        ((((hη_c1.continuous_deriv le_rfl).continuousOn.pow 2).add
          ((hV_Icc.mono (Icc_subset_Icc_right (by linarith))).mul
            (hη_c1.continuous.continuousOn.pow 2))).const_mul (ε ^ 2)).intervalIntegrable_of_Icc
          hab.le
      have hcongr : ∫ x in a..b, g₀ x = ∫ x in a..b, ((w' x ^ 2 + V x * w x ^ 2) +
          2 * ε * (w' x * deriv η x + V x * w x * η x) +
          ε ^ 2 * ((deriv η x) ^ 2 + V x * (η x) ^ 2)) :=
        intervalIntegral.integral_congr fun x hx ↦ by
          rw [uIcc_of_le hab.le] at hx; simp only [g₀, hx, ↓reduceIte]; ring
      rw [hcongr, intervalIntegral.integral_add (hiA.add hiB) hiC,
        intervalIntegral.integral_add hiA hiB, hA₀, zero_add,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hB₀]
    have hbd_ev : ∫ x in b..(b + δ), g₀ x =
        ε ^ 2 * ∫ x in b..(b + δ), ((deriv η x) ^ 2 + V x * (η x) ^ 2) := by
      have hcongr : ∫ x in b..(b + δ), g₀ x =
          ∫ x in b..(b + δ), ε ^ 2 * ((deriv η x) ^ 2 + V x * (η x) ^ 2) := by
        rw [intervalIntegral.integral_of_le (by linarith : b ≤ b + δ),
          intervalIntegral.integral_of_le (by linarith : b ≤ b + δ)]
        refine setIntegral_congr_fun measurableSet_Ioc fun x hx ↦ ?_
        have hnot : x ∉ Icc a b := fun h ↦ absurd h.2 (not_le.mpr hx.1)
        simp only [g₀, hnot, ↓reduceIte, zero_add]; ring
      rw [hcongr, intervalIntegral.integral_const_mul]
    have hiη1 : IntervalIntegrable
        (fun x ↦ (deriv η x) ^ 2 + V x * (η x) ^ 2) volume a b :=
      (((hη_c1.continuous_deriv le_rfl).continuousOn.pow 2).add
        ((hV_Icc.mono (Icc_subset_Icc_right (by linarith))).mul
          (hη_c1.continuous.continuousOn.pow 2))).intervalIntegrable_of_Icc hab.le
    have hiη2 : IntervalIntegrable
        (fun x ↦ (deriv η x) ^ 2 + V x * (η x) ^ 2) volume b (b + δ) :=
      (((hη_c1.continuous_deriv le_rfl).continuousOn.pow 2).add
        ((hV_Icc.mono (Icc_subset_Icc_left hab.le)).mul
          (hη_c1.continuous.continuousOn.pow 2))).intervalIntegrable_of_Icc
        (by linarith : b ≤ b + δ)
    rw [← intervalIntegral.integral_add_adjacent_intervals hi₀_ab hi₀_bd, hab_ev, hbd_ev]
    have hsum := intervalIntegral.integral_add_adjacent_intervals hiη1 hiη2
    dsimp [Q₀, C₀]; linear_combination ε ^ 2 * hsum
  obtain ⟨M_w, hM_w⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hw_Icc.mono (Icc_subset_Icc_right (by linarith : b ≤ b + δ)))
  obtain ⟨M_w', hM_w'⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hw'_Icc.mono (Icc_subset_Icc_right (by linarith : b ≤ b + δ)))
  obtain ⟨M_V, hM_V⟩ := isCompact_Icc.exists_bound_of_continuousOn hV_Icc
  obtain ⟨M_η, hM_η⟩ := (isCompact_Icc (a := a) (b := b + δ)).exists_bound_of_continuousOn
    hη_c1.continuous.continuousOn
  obtain ⟨M_η', hM_η'⟩ := (isCompact_Icc (a := a) (b := b + δ)).exists_bound_of_continuousOn
    (hη_c1.continuous_deriv le_rfl).continuousOn
  let M_der : ℝ := 2 * B_cut * max M_w' 0 + max M_w' 0 + ε * max M_η' 0
  let M_val : ℝ := max M_w 0 + ε * max M_η 0
  let K_dom : ℝ := M_der ^ 2 + max M_V 0 * M_val ^ 2
  let hseq : ℕ → ℝ := fun n ↦ (b - a) / (8 * ((n : ℝ) + 1))
  have hhn_pos : ∀ n, 0 < hseq n := fun n ↦ by dsimp [hseq]; positivity
  let χ : ℕ → ℝ → ℝ := fun n x ↦
    step01 ((x - a) / hseq n) * step01 ((b - x) / hseq n)
  let Φ : ℕ → ℝ → ℝ := fun n x ↦ χ n x * w x + ε * η x
  let G : ℕ → ℝ → ℝ := fun n x ↦ (deriv (Φ n) x) ^ 2 + V x * (Φ n x) ^ 2
  have hχ_zero : ∀ n x, x ∉ Icc a b → χ n x = 0 := fun n x hx ↦ by
    dsimp [χ]; rw [mem_Icc, not_and_or, not_le, not_le] at hx
    rcases hx with hlt | hgt
    · have hle : (x - a) / hseq n ≤ 1 := by
        rw [div_le_iff₀ (hhn_pos n)]; linarith [hhn_pos n]
      rw [step01_of_le_one hle, zero_mul]
    · have hle : (b - x) / hseq n ≤ 1 := by
        rw [div_le_iff₀ (hhn_pos n)]; linarith [hhn_pos n]
      rw [step01_of_le_one hle, mul_zero]
  have hχ_bounds : ∀ n x, 0 ≤ χ n x ∧ χ n x ≤ 1 := fun n x ↦ by
    have h1 := step01_bounds ((x - a) / hseq n)
    have h2 := step01_bounds ((b - x) / hseq n)
    exact ⟨mul_nonneg h1.1 h2.1, (mul_le_mul_of_nonneg_left h2.2 h1.1).trans (by linarith)⟩
  have hΦ_c1 : ∀ n, ContDiff ℝ 1 (Φ n) := fun n ↦ by
    have hχ_c1 : ContDiff ℝ 1 (χ n) :=
      (contDiff_step01.comp ((contDiff_id.sub contDiff_const).div_const (hseq n))).mul
        (contDiff_step01.comp ((contDiff_const.sub contDiff_id).div_const (hseq n)))
    refine (ContDiff.add ?_ (contDiff_const.mul hη_c1))
    rw [← contDiffOn_univ]
    refine TauCeti.contDiffOn_smul_of_eventuallyEq_zero isOpen_Ioi (fun _ _ ↦ hχ_c1.contDiffAt)
      ?_ fun _ _ hx ↦ eventually_of_mem (isClosed_Icc.isOpen_compl.mem_nhds
        fun hmem ↦ hx (ha_pos.trans_le hmem.1)) fun y hy ↦ hχ_zero n y hy
    have hw_c1 : ContDiffOn ℝ 1 (fun y ↦ sgn * deriv u y) (Ioi 0) :=
      contDiffOn_const.mul (hc2.mono Ioi_subset_Ici_self |>.deriv_of_isOpen (m := 1)
        isOpen_Ioi (by norm_num))
    exact hw_c1.congr fun y hy ↦ by
      dsimp only [w, u']; rw [derivWithin_of_mem_nhds (Ici_mem_nhds hy)]
  have hΦ_zero : ∀ n x, x ∉ Icc a (b + δ) → Φ n x = 0 := fun n x hx ↦ by
    have h1 : x ∉ Icc a b := fun h ↦ hx ⟨h.1, h.2.trans (by linarith)⟩
    have h2 : x ∉ Icc (b - δ) (b + δ) := fun h ↦ hx ⟨by dsimp [δ] at h; linarith [h.1], h.2⟩
    simp [Φ, hχ_zero n x h1, hη_zero x h2]
  have hdom : ∀ n, ∀ x ∈ Icc a (b + δ), ‖G n x‖ ≤ K_dom := fun n x hx ↦ by
    have hV_x : |V x| ≤ max M_V 0 := (hM_V x hx).trans (le_max_left _ _)
    have hη_x : |η x| ≤ max M_η 0 := (hM_η x hx).trans (le_max_left _ _)
    have hη'_x : |deriv η x| ≤ max M_η' 0 := (hM_η' x hx).trans (le_max_left _ _)
    have hΦ_val : |Φ n x| ≤ M_val := by
      dsimp only [Φ, M_val]
      by_cases hx_ab : x ∈ Icc a b
      · have h1 : |χ n x * w x| ≤ max M_w 0 := by
          rw [abs_mul, abs_of_nonneg (hχ_bounds n x).1]
          exact (mul_le_of_le_one_left (abs_nonneg _) (hχ_bounds n x).2).trans
            ((hM_w x hx_ab).trans (le_max_left _ _))
        have h2 : |ε * η x| ≤ ε * max M_η 0 := by
          rw [abs_mul, abs_of_pos hε_pos]; exact mul_le_mul_of_nonneg_left hη_x hε_pos.le
        exact (abs_add_le _ _).trans (add_le_add h1 h2)
      · rw [hχ_zero n x hx_ab, zero_mul, zero_add, abs_mul, abs_of_pos hε_pos]
        nlinarith [le_max_right M_w 0, hε_pos, hη_x]
    have hΦ_der : |deriv (Φ n) x| ≤ M_der := by
      rcases lt_or_ge b x with hbx | hxb
      · have h_ev : Φ n =ᶠ[𝓝 x] fun t ↦ ε * η t := eventually_of_mem (Ioi_mem_nhds hbx)
          fun t ht ↦ by simp [Φ, hχ_zero n t (fun h ↦ absurd h.2 (not_le.mpr ht))]
        rw [Filter.EventuallyEq.deriv_eq h_ev,
          ((hη_c1.differentiable one_ne_zero x).hasDerivAt.const_mul ε).deriv,
          abs_mul, abs_of_pos hε_pos]
        dsimp [M_der]; nlinarith [le_max_right M_w' 0, hε_pos, hη'_x, hB_nn]
      · have hx_ab : x ∈ Icc a b := ⟨hx.1, hxb⟩
        have hdχ_w : |deriv (χ n) x * w x| ≤ 2 * B_cut * max M_w' 0 := by
          have h1 : HasDerivAt (fun t ↦ step01 ((t - a) / hseq n))
              (deriv step01 ((x - a) / hseq n) * (1 / hseq n)) x :=
            (contDiff_step01.differentiable one_ne_zero _).hasDerivAt.comp x
              (((hasDerivAt_id x).sub_const a).div_const (hseq n))
          have h2 : HasDerivAt (fun t ↦ step01 ((b - t) / hseq n))
              (deriv step01 ((b - x) / hseq n) * (-1 / hseq n)) x := by
            have hl : HasDerivAt (fun t : ℝ ↦ (b - t) / hseq n) (-1 / hseq n) x :=
              (((hasDerivAt_const x b).sub (hasDerivAt_id x)).div_const (hseq n)).congr_deriv
                (by ring)
            exact (contDiff_step01.differentiable one_ne_zero _).hasDerivAt.comp x hl
          have hd_eq : deriv (χ n) x =
              deriv step01 ((x - a) / hseq n) * (1 / hseq n) * step01 ((b - x) / hseq n) +
                step01 ((x - a) / hseq n) * (deriv step01 ((b - x) / hseq n) * (-1 / hseq n)) :=
            (h1.mul h2).deriv
          have hhn_le : hseq n ≤ (b - a) / 8 := by dsimp [hseq]; gcongr; linarith
          rcases le_or_gt x (a + 2 * hseq n) with hx1 | hx1
          · have hb_gt : 2 < (b - x) / hseq n := by rw [lt_div_iff₀ (hhn_pos n)]; linarith
            rw [hd_eq, deriv_step01_eq_zero_of_two_lt hb_gt, step01_of_two_le hb_gt.le]
            simp only [zero_mul, mul_zero, add_zero, mul_one]
            have hw_le : |w x| ≤ max M_w' 0 * (2 * hseq n) := by
              have hxa : a ≤ x := hx_ab.1
              have hd_on : ∀ t ∈ Icc a x, HasDerivAt w (w' t) t := fun t ht ↦
                (hw_diff t (ha_pos.trans_le ht.1)).1
              have hhi := linear_upper_of_deriv_le hxa hd_on fun t ht ↦
                (le_abs_self _).trans ((hM_w' t ⟨ht.1.le, ht.2.le.trans hxb⟩).trans
                  (le_max_left M_w' (0 : ℝ)))
              have hlo := linear_lower_of_deriv_ge hxa hd_on fun t ht ↦
                neg_le_of_abs_le ((hM_w' t ⟨ht.1.le, ht.2.le.trans hxb⟩).trans
                  (le_max_left M_w' (0 : ℝ)))
              rw [hw_a, zero_add] at hhi hlo
              rw [neg_mul] at hlo
              have hmul_le : max M_w' 0 * (x - a) ≤ max M_w' 0 * (2 * hseq n) :=
                mul_le_mul_of_nonneg_left (by linarith) (le_max_right M_w' 0)
              exact abs_le.mpr ⟨by linarith [hlo, hmul_le], by linarith [hhi, hmul_le]⟩
            rw [abs_mul, abs_mul, abs_of_pos (one_div_pos.mpr (hhn_pos n))]
            calc |deriv step01 ((x - a) / hseq n)| * (1 / hseq n) * |w x|
                ≤ B_cut * (1 / hseq n) * (max M_w' 0 * (2 * hseq n)) := by
                  gcongr; exact abs_deriv_step01_le hB_cut _
              _ = 2 * B_cut * max M_w' 0 := by field_simp [(hhn_pos n).ne']
          · have ha_gt' : 2 < (x - a) / hseq n := by rw [lt_div_iff₀ (hhn_pos n)]; linarith
            rw [hd_eq, deriv_step01_eq_zero_of_two_lt ha_gt', step01_of_two_le ha_gt'.le]
            simp only [zero_mul, zero_add, one_mul]
            rcases le_or_gt (b - 2 * hseq n) x with hx2 | hx2
            · have hw_le : |w x| ≤ max M_w' 0 * (2 * hseq n) := by
                have hxa : a ≤ x := hx_ab.1
                have hd_on : ∀ t ∈ Icc x b, HasDerivAt w (w' t) t := fun t ht ↦
                  (hw_diff t (ha_pos.trans_le (hxa.trans ht.1))).1
                have hhi := linear_upper_of_deriv_le hxb hd_on fun t ht ↦
                  (le_abs_self _).trans ((hM_w' t ⟨hxa.trans ht.1.le, ht.2.le⟩).trans
                    (le_max_left M_w' (0 : ℝ)))
                have hlo := linear_lower_of_deriv_ge hxb hd_on fun t ht ↦
                  neg_le_of_abs_le ((hM_w' t ⟨hxa.trans ht.1.le, ht.2.le⟩).trans
                    (le_max_left M_w' (0 : ℝ)))
                rw [hw_b] at hhi hlo
                rw [neg_mul] at hlo
                have hmul_le : max M_w' 0 * (b - x) ≤ max M_w' 0 * (2 * hseq n) :=
                  mul_le_mul_of_nonneg_left (by linarith) (le_max_right M_w' 0)
                exact abs_le.mpr ⟨by linarith [hlo, hmul_le], by linarith [hhi, hmul_le]⟩
              have hinv_abs : |-1 / hseq n| = 1 / hseq n := by
                rw [neg_div, abs_neg, abs_of_pos (one_div_pos.mpr (hhn_pos n))]
              rw [abs_mul, abs_mul, hinv_abs]
              calc |deriv step01 ((b - x) / hseq n)| * (1 / hseq n) * |w x|
                  ≤ B_cut * (1 / hseq n) * (max M_w' 0 * (2 * hseq n)) := by
                    gcongr; exact abs_deriv_step01_le hB_cut _
                _ = 2 * B_cut * max M_w' 0 := by field_simp [(hhn_pos n).ne']
            · rw [deriv_step01_eq_zero_of_two_lt (by rw [lt_div_iff₀ (hhn_pos n)]; linarith),
                zero_mul, zero_mul, abs_zero]
              positivity
        have hχ_diff : DifferentiableAt ℝ (χ n) x :=
          ((contDiff_step01.comp ((contDiff_id.sub contDiff_const).div_const (hseq n))).mul
            (contDiff_step01.comp
              ((contDiff_const.sub contDiff_id).div_const (hseq n)))).differentiable
            one_ne_zero x
        have hdφ : HasDerivAt (fun t ↦ χ n t * w t)
            (deriv (χ n) x * w x + χ n x * w' x) x :=
          hχ_diff.hasDerivAt.mul (hw_diff x (ha_pos.trans_le hx_ab.1)).1
        have hder_eq : deriv (Φ n) x = deriv (χ n) x * w x + χ n x * w' x + ε * deriv η x :=
          (hdφ.add ((hη_c1.differentiable one_ne_zero x).hasDerivAt.const_mul ε)).deriv
        rw [hder_eq]
        have hcw : |χ n x * w' x| ≤ max M_w' 0 := by
          rw [abs_mul, abs_of_nonneg (hχ_bounds n x).1]
          exact (mul_le_of_le_one_left (abs_nonneg _) (hχ_bounds n x).2).trans
            ((hM_w' x hx_ab).trans (le_max_left _ _))
        dsimp [M_der]
        exact (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add hdχ_w hcw))
          (by rw [abs_mul, abs_of_pos hε_pos]; gcongr))
    rw [Real.norm_eq_abs]; dsimp [G, K_dom]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hΦ_der 2
    · rw [abs_mul, abs_pow]
      exact mul_le_mul hV_x (pow_le_pow_left₀ (abs_nonneg _) hΦ_val 2)
        (sq_nonneg _) (le_max_right _ _)
  have hlim_ae : ∀ᵐ x ∂(volume.restrict (Icc a (b + δ))),
      Tendsto (fun n ↦ G n x) atTop (𝓝 (g₀ x)) := by
    have hnot_ab : ∀ᵐ x ∂(volume.restrict (Icc a (b + δ))),
        x ∈ Icc a (b + δ) ∧ x ≠ a ∧ x ≠ b := by
      have hae_a : ∀ᵐ x ∂(volume.restrict (Icc a (b + δ))), x ≠ a :=
        ae_restrict_of_ae (ae_iff.mpr (by simp))
      have hae_b : ∀ᵐ x ∂(volume.restrict (Icc a (b + δ))), x ≠ b :=
        ae_restrict_of_ae (ae_iff.mpr (by simp))
      filter_upwards [ae_restrict_mem measurableSet_Icc, hae_a, hae_b] with x hx hxa hxb
      exact ⟨hx, hxa, hxb⟩
    filter_upwards [hnot_ab] with x ⟨hx, hxa, hxb⟩
    rcases lt_or_gt_of_ne hxb with hlt_b | hgt_b
    · have hx_ab : x ∈ Icc a b := ⟨hx.1, hlt_b.le⟩
      have hxa' : 0 < x - a := sub_pos.mpr (lt_of_le_of_ne hx.1 hxa.symm)
      have hxb' : 0 < b - x := sub_pos.mpr hlt_b
      obtain ⟨N, hN⟩ := exists_nat_gt ((b - a) / (4 * min (x - a) (b - x)))
      refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩)
      have hhn_lt : 2 * hseq n < min (x - a) (b - x) := by
        have h1 : (N : ℝ) ≤ n := Nat.cast_le.mpr hn
        have hm : 0 < min (x - a) (b - x) := lt_min hxa' hxb'
        have h2 : (b - a) / (4 * min (x - a) (b - x)) < (n : ℝ) + 1 := by linarith
        rw [div_lt_iff₀ (by positivity)] at h2
        have h3 : 2 * hseq n = (b - a) / (4 * ((n : ℝ) + 1)) := by
          dsimp [hseq]; field_simp [(by positivity : (n : ℝ) + 1 ≠ 0)]; ring
        rw [h3, div_lt_iff₀ (by positivity)]; nlinarith
      have hxa_lt : a + 2 * hseq n < x := by linarith [lt_of_lt_of_le hhn_lt (min_le_left _ _)]
      have hxb_lt : x < b - 2 * hseq n := by linarith [lt_of_lt_of_le hhn_lt (min_le_right _ _)]
      have h_ev : Φ n =ᶠ[𝓝 x] fun t ↦ w t + ε * η t := by
        filter_upwards [Ioo_mem_nhds hxa_lt hxb_lt] with t ht
        have ht1 : χ n t = 1 := by
          dsimp [χ]; rw [step01_of_two_le (by rw [le_div_iff₀ (hhn_pos n)]; linarith [ht.1]),
            step01_of_two_le (by rw [le_div_iff₀ (hhn_pos n)]; linarith [ht.2]), mul_one]
        simp [Φ, ht1]
      have hd_eq : deriv (Φ n) x = w' x + ε * deriv η x := by
        rw [Filter.EventuallyEq.deriv_eq h_ev]
        exact ((hw_diff x (ha_pos.trans_le hx_ab.1)).1.add
          ((hη_c1.differentiable one_ne_zero x).hasDerivAt.const_mul ε)).deriv
      have hx1 : χ n x = 1 := by
        dsimp [χ]; rw [step01_of_two_le (by rw [le_div_iff₀ (hhn_pos n)]; linarith),
          step01_of_two_le (by rw [le_div_iff₀ (hhn_pos n)]; linarith), mul_one]
      simp only [G, g₀, Φ, hx1, one_mul, hd_eq, hx_ab, ↓reduceIte]
    · refine tendsto_const_nhds.congr' (Eventually.of_forall fun n ↦ ?_)
      have hnot : x ∉ Icc a b := fun h ↦ absurd h.2 (not_le.mpr hgt_b)
      have h_ev : Φ n =ᶠ[𝓝 x] fun t ↦ ε * η t :=
        eventually_of_mem (Ioi_mem_nhds hgt_b) fun t ht ↦ by
          simp [Φ, hχ_zero n t (fun h ↦ absurd h.2 (not_le.mpr ht))]
      have hd_eq : deriv (Φ n) x = ε * deriv η x := by
        rw [Filter.EventuallyEq.deriv_eq h_ev]
        exact ((hη_c1.differentiable one_ne_zero x).hasDerivAt.const_mul ε).deriv
      simp only [G, g₀, Φ, hχ_zero n x hnot, zero_mul, zero_add, hd_eq, hnot, ↓reduceIte]
  have hmeas : ∀ n, AEStronglyMeasurable (G n) (volume.restrict (Icc a (b + δ))) := fun n ↦
    (((hΦ_c1 n).continuous_deriv le_rfl).continuousOn.pow 2 |>.add
      (hV_Icc.mul ((hΦ_c1 n).continuous.pow 2).continuousOn)).aestronglyMeasurable measurableSet_Icc
  have hbd_int : Integrable (fun _ : ℝ ↦ K_dom) (volume.restrict (Icc a (b + δ))) :=
    integrableOn_const measure_Icc_lt_top.ne
  have htend_int := tendsto_integral_of_dominated_convergence (fun _ ↦ K_dom) hmeas hbd_int
    (fun n ↦ (ae_restrict_mem measurableSet_Icc).mono fun x hx ↦ hdom n x hx) hlim_ae
  have hg₀_Icc : ∫ x in Icc a (b + δ), g₀ x = Q₀ := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith)]; exact hg₀_eq
  rw [hg₀_Icc] at htend_int
  obtain ⟨n, hn_neg⟩ := (htend_int.eventually (gt_mem_nhds hQ₀_neg)).exists
  have hΦn_int : ∫ x in Ioi (0 : ℝ), G n x = ∫ x in Icc a (b + δ), G n x := by
    rw [setIntegral_Ioi_eq_intervalIntegral_of_subset (a := a) (b := b + δ) ha_pos (by linarith),
      intervalIntegral.integral_of_le (by linarith), integral_Icc_eq_integral_Ioc]
    intro x hx
    have hd0 := Filter.EventuallyEq.deriv_eq
      (eventually_of_mem (isClosed_Icc.isOpen_compl.mem_nhds hx) fun y hy ↦ hΦ_zero n y hy)
    dsimp [G]; rw [hΦ_zero n x hx, hd0]; simp
  have hΦn_tsup : tsupport (Φ n) ⊆ Icc a (b + δ) :=
    closure_minimal (fun x hx ↦ by by_contra hnot; exact hx (hΦ_zero n x hnot)) isClosed_Icc
  have hstab_n : 0 ≤ ∫ x in Ioi (0 : ℝ), G n x := hstab (Φ n) (hΦ_c1 n)
    (isCompact_Icc.of_isClosed_subset isClosed_closure hΦn_tsup)
    (hΦn_tsup.trans fun x hx ↦ ha_gt.trans_le (mem_Icc.mp hx).1)
  linarith

/-- **Decay and `H^1` membership of positive solutions stable outside `[0, R₀]`**. -/
theorem tendsto_zero_and_memLp_of_stable_outside {p lam rho R₀ : ℝ} (hp : 2 < p) (hlam : 0 < lam)
    (hrho : 0 < rho) (hR₀ : 0 ≤ R₀) {u : ℝ → ℝ} (hpos : ∀ x ∈ Ici (0 : ℝ), 0 < u x)
    (hc2 : ContDiffOn ℝ 2 u (Ici 0))
    (hode : ∀ x ∈ Ioi (0 : ℝ), -deriv (deriv u) x + lam * u x = rho * (u x) ^ (p - 1))
    (hstab : ∀ φ : ℝ → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ Ioi R₀ →
      0 ≤ ∫ x in Ioi (0 : ℝ), ((deriv φ x) ^ 2 +
        (lam - (p - 1) * rho * (u x) ^ (p - 2)) * (φ x) ^ 2)) :
    nlsEnergy lam rho p (u 0) (derivWithin u (Ici 0) 0) = 0 ∧
      (∃ t₀ : ℝ, ∀ x ≥ 0, u x = nlsSoliton lam rho p (x - t₀)) ∧
      Tendsto u atTop (𝓝 0) ∧ Tendsto (deriv u) atTop (𝓝 0) ∧
      MemLp u 2 (volume.restrict (Ioi 0)) ∧
      MemLp (deriv u) 2 (volume.restrict (Ioi 0)) := by
  have hE_ne := energy_ne_min_of_stable hp hlam hrho hpos hc2 hode hstab hR₀
  have hE_le := energy_nonpos_of_pos_sol_Ici hp hlam hrho hpos hc2 hode hE_ne
  have hE_ge : 0 ≤ nlsEnergy lam rho p (u 0) (derivWithin u (Ici 0) 0) := by
    by_contra hlt; rw [not_le] at hlt
    obtain ⟨a, b, sgn, ha, hab, _, _, ha0, hb0, hw'b⟩ :=
      exists_nodal_interval_of_neg_energy hp hlam hrho hR₀ hpos hc2 hode hE_ne hlt
    exact contradict_stable_on_nodal_interval hp hR₀ ha hab hpos hc2 hode ha0 hb0 hw'b hstab
  have hE0 : nlsEnergy lam rho p (u 0) (derivWithin u (Ici 0) 0) = 0 := le_antisymm hE_le hE_ge
  exact ⟨hE0, eq_nlsSoliton_shift_of_energy_zero_Ici hp hlam hrho hc2 hpos hode hE0,
    tendsto_zero_and_memLp_of_energy_zero_Ici hp hlam hrho hc2 hpos hode hE0⟩

/-- Nontrivial witness for `tendsto_zero_and_memLp_of_stable_outside`: `ODE.nlsSoliton 1 1 4` on
`[0, ∞)` satisfies `-u'' + u = u^3`, `u > 0`, has zero energy, decays with its derivative to `0`,
and lies in `H^1((0, ∞))`. -/
theorem exists_stable_nlsSoliton_witness :
    ∃ u : ℝ → ℝ, (∀ x ∈ Ici (0 : ℝ), 0 < u x) ∧ ContDiffOn ℝ 2 u (Ici 0) ∧
      (∀ x ∈ Ioi (0 : ℝ), -deriv (deriv u) x + 1 * u x = 1 * (u x) ^ ((4 : ℝ) - 1)) ∧
      nlsEnergy 1 1 4 (u 0) (derivWithin u (Ici 0) 0) = 0 ∧
      Tendsto u atTop (𝓝 0) ∧ Tendsto (deriv u) atTop (𝓝 0) ∧
      MemLp u 2 (volume.restrict (Ioi 0)) ∧
      MemLp (deriv u) 2 (volume.restrict (Ioi 0)) := by
  have hc2 : ContDiffOn ℝ 2 (nlsSoliton 1 1 4) (Ici 0) :=
    ((contDiff_nlsSoliton 1 1 4).of_le le_top).contDiffOn
  have hpos : ∀ x ∈ Ici (0 : ℝ), 0 < nlsSoliton 1 1 4 x :=
    fun x _ ↦ nlsSoliton_pos (by norm_num) one_pos one_pos x
  have hode : ∀ x ∈ Ioi (0 : ℝ),
      -deriv (deriv (nlsSoliton 1 1 4)) x + 1 * nlsSoliton 1 1 4 x =
        1 * (nlsSoliton 1 1 4 x) ^ ((4 : ℝ) - 1) :=
    fun x _ ↦ nlsSoliton_ode (by norm_num) one_pos one_pos x
  have hd0 : derivWithin (nlsSoliton 1 1 4) (Ici 0) 0 = deriv (nlsSoliton 1 1 4) 0 := by
    rw [((hasDerivAt_nlsSoliton (by norm_num) one_pos 0).hasDerivWithinAt).derivWithin
        (uniqueDiffOn_Ici 0 0 le_rfl),
      (hasDerivAt_nlsSoliton (by norm_num) one_pos 0).deriv]
  have hE0 : nlsEnergy 1 1 4 (nlsSoliton 1 1 4 0) (derivWithin (nlsSoliton 1 1 4) (Ici 0) 0) =
      0 := by
    rw [hd0]; exact nlsSoliton_energy_zero (by norm_num) one_pos one_pos 0
  exact ⟨nlsSoliton 1 1 4, hpos, hc2, hode, hE0,
    tendsto_zero_and_memLp_of_energy_zero_Ici (by norm_num) one_pos one_pos hc2 hpos hode hE0⟩

end StabilityDecay

end ODE
