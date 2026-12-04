module

public import PaperLib.Analysis.Calculus.MonotoneFraction.ExtendedIntegral
public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.Basic.Real.Sign

import Mathlib.Analysis.Calculus.Darboux
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Convex.Deriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.MeasureTheory.Integral.Prod
import PaperLib.Analysis.Calculus.MonotoneFraction.Basic

/-!
# Higher-Order Antiderivatives, Iterated Integrals, and Taylor Remainders

This module develops higher-order antiderivatives (`PaperLib.MeasureTheory.higherAntideriv`),
recursive iterated interval integrals (`PaperLib.MeasureTheory.iteratedIntervalIntegral`), and
Taylor polynomials and remainders within real intervals
(`PaperLib.MonotoneFraction.taylorPolyWithin`, `PaperLib.MonotoneFraction.taylorRemWithin`),
establishing the Cauchy formula of repeated integration, the composition semigroup law, smoothness
and almost-everywhere `n`-th derivative recovery, the integral Taylor remainder for locally
integrable and nowhere-vanishing `n`-th derivatives, and exact zero-locus characterizations away
from the anchor `c`.

## Main definitions

* `PaperLib.MeasureTheory.higherAntideriv`, `PaperLib.MeasureTheory.iteratedIntervalIntegral`:
  higher-order antiderivative and `n`-fold iterated interval integral anchored at `c`.
* `PaperLib.MonotoneFraction.taylorPolyWithin`, `PaperLib.MonotoneFraction.taylorRemWithin`:
  Taylor polynomial and Taylor remainder within `I ⊆ ℝ`.

## Main results

* `PaperLib.MeasureTheory.higherAntideriv_eq_iteratedIntervalIntegral`,
  `PaperLib.MeasureTheory.higherAntideriv_comp_sub`: Cauchy formula of repeated integration and
  semigroup law.
* `PaperLib.MeasureTheory.contDiffOn_higherAntideriv_pred`,
  `PaperLib.MeasureTheory.ae_iteratedDerivWithin_higherAntideriv_eq`,
  `PaperLib.MeasureTheory.contDiffOn_higherAntideriv_of_continuousOn`: regularity and `n`-th
  derivative recovery for `higherAntideriv`.
* `PaperLib.MonotoneFraction.taylorRemWithin_eq_higherAntideriv`,
  `PaperLib.MonotoneFraction.locallyIntegrableOn_iteratedDerivWithin_of_forall_ne_zero`,
  `PaperLib.MonotoneFraction.locallyIntegrableOnEReal_of_hasDerivWithinAt_forall_ne_zero`,
  `PaperLib.MonotoneFraction.taylorRemWithin_eq_higherAntideriv_of_forall_ne_zero`: integral Taylor
  remainder and automatic local integrability of nowhere-vanishing derivatives.
* `PaperLib.MeasureTheory.sign_pow_mul_higherAntideriv_pos_of_ae_pos`,
  `PaperLib.MeasureTheory.higherAntideriv_eq_zero_iff`,
  `PaperLib.MonotoneFraction.iteratedDerivWithin_taylorRemWithin_eq_zero_iff`,
  `PaperLib.MonotoneFraction.taylorRemWithin_eq_zero_iff`: exact zero-locus characterizations
  away from `c`.

## References

* I. Pinelis, *L'Hospital Rules for Monotonicity and the Wilker–Anglesio Inequality*,
  Amer. Math. Monthly 111 (2004), no. 10, 905–909, doi:10.1080/00029890.2004.11920156.
* G. D. Anderson, M. K. Vamanamurthy, and M. Vuorinen, *Monotonicity Rules in Calculus*,
  Amer. Math. Monthly 113 (2006), no. 9, 805–816, doi:10.1080/00029890.2006.11920367.
* C. P. Niculescu and L.-E. Persson, *Convex Functions and Their Applications*, Springer, 2018,
  doi:10.1007/978-3-319-78337-6.
* V. I. Bogachev, *Measure Theory*, Springer, 2007, doi:10.1007/978-3-540-34514-5.
-/

public section

open Filter Set Topology

/-! ### 1. Higher-order antiderivatives and iterated interval integrals -/

namespace PaperLib.MeasureTheory

open _root_.MeasureTheory

section HigherAntideriv

/-- The antiderivative of order `n` of `f : ℝ → ℝ` anchored at `c : ℝ`, given by
`((n - 1).factorial : ℝ)⁻¹ * ∫ t in c..x, f t * (x - t) ^ (n - 1)`. -/
@[expose] noncomputable def higherAntideriv (n : ℕ) (f : ℝ → ℝ) (c x : ℝ) : ℝ :=
  ((n - 1).factorial : ℝ)⁻¹ * ∫ t in c..x, f t * (x - t) ^ (n - 1)

theorem higherAntideriv_def (n : ℕ) (f : ℝ → ℝ) (c x : ℝ) :
    higherAntideriv n f c x =
      ((n - 1).factorial : ℝ)⁻¹ * ∫ t in c..x, f t * (x - t) ^ (n - 1) := rfl

@[simp, grind =]
theorem higherAntideriv_self (n : ℕ) (f : ℝ → ℝ) (c : ℝ) :
    higherAntideriv n f c c = 0 := by simp [higherAntideriv]

@[simp, grind =]
theorem higherAntideriv_one (f : ℝ → ℝ) (c x : ℝ) :
    higherAntideriv 1 f c x = ∫ t in c..x, f t := by simp [higherAntideriv]

@[simp, grind =]
theorem higherAntideriv_zero_fun (n : ℕ) (c x : ℝ) :
    higherAntideriv n (fun _ ↦ 0) c x = 0 := by simp [higherAntideriv]

@[simp, grind =]
theorem higherAntideriv_neg (n : ℕ) (f : ℝ → ℝ) (c x : ℝ) :
    higherAntideriv n (-f) c x = -higherAntideriv n f c x := by
  simp only [higherAntideriv, Pi.neg_apply, neg_mul, intervalIntegral.integral_neg, mul_neg]

@[simp]
theorem higherAntideriv_neg' (n : ℕ) (f : ℝ → ℝ) (c x : ℝ) :
    higherAntideriv n (fun t ↦ -f t) c x = -higherAntideriv n f c x :=
  higherAntideriv_neg n f c x

/-- Scalar linearity of `higherAntideriv` under left multiplication by a constant. -/
theorem higherAntideriv_const_mul (n : ℕ) (a : ℝ) (f : ℝ → ℝ) (c x : ℝ) :
    higherAntideriv n (fun t ↦ a * f t) c x = a * higherAntideriv n f c x := by
  simp only [higherAntideriv, mul_assoc, intervalIntegral.integral_const_mul]; ring

private lemma intervalIntegrable_mul_pow_sub {I : Set ℝ} (hI : Convex ℝ I) {f : ℝ → ℝ}
    (hf : LocallyIntegrableOn f I) {c x : ℝ} (hc : c ∈ I) (hx : x ∈ I) (k : ℕ) :
    IntervalIntegrable (fun t ↦ f t * (x - t) ^ k) volume c x := by
  have hf_int := hf.integrableOn_compact_subset (hI.ordConnected.uIcc_subset hc hx) isCompact_uIcc
  have hcont : ContinuousOn (fun t : ℝ ↦ (x - t) ^ k) (Set.uIcc c x) := by fun_prop
  exact (by simpa [mul_comm] using
    hf_int.continuousOn_mul hcont isCompact_uIcc : IntegrableOn _ (Set.uIcc c x)).intervalIntegrable

/-- Additivity of `higherAntideriv` for functions locally integrable on a convex set `I`. -/
theorem higherAntideriv_add {I : Set ℝ} (hI : Convex ℝ I) {f g : ℝ → ℝ}
    (hf : LocallyIntegrableOn f I) (hg : LocallyIntegrableOn g I)
    {c x : ℝ} (hc : c ∈ I) (hx : x ∈ I) (n : ℕ) :
    higherAntideriv n (f + g) c x = higherAntideriv n f c x + higherAntideriv n g c x := by
  simp only [higherAntideriv, Pi.add_apply, add_mul]
  rw [intervalIntegral.integral_add (intervalIntegrable_mul_pow_sub hI hf hc hx (n - 1))
    (intervalIntegrable_mul_pow_sub hI hg hc hx (n - 1)), mul_add]

/-- Subtractivity of `higherAntideriv` for functions locally integrable on a convex set `I`. -/
theorem higherAntideriv_sub {I : Set ℝ} (hI : Convex ℝ I) {f g : ℝ → ℝ}
    (hf : LocallyIntegrableOn f I) (hg : LocallyIntegrableOn g I)
    {c x : ℝ} (hc : c ∈ I) (hx : x ∈ I) (n : ℕ) :
    higherAntideriv n (f - g) c x = higherAntideriv n f c x - higherAntideriv n g c x := by
  rw [sub_eq_add_neg, higherAntideriv_add hI hf hg.neg hc hx n, higherAntideriv_neg,
    sub_eq_add_neg]

/-- Constant-unit kernel identity: for `1 ≤ n`, `higherAntideriv n (fun _ ↦ 1) c x =
(x - c) ^ n / n.factorial`. -/
theorem higherAntideriv_const_one {n : ℕ} (hn : 1 ≤ n) (c x : ℝ) :
    higherAntideriv n (fun _ ↦ 1) c x = (x - c) ^ n / n.factorial := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  simp only [higherAntideriv, add_tsub_cancel_right, one_mul]
  have hd : ∀ t ∈ Set.uIcc c x,
      HasDerivAt (fun u : ℝ ↦ -((x - u) ^ (m + 1) / (m + 1 : ℝ))) ((x - t) ^ m) t := fun t _ ↦ by
    refine (((monomial_has_deriv_aux t x m).div_const (m + 1 : ℝ)).neg).congr_deriv ?_
    have hm : (m + 1 : ℝ) ≠ 0 := Nat.cast_add_one_ne_zero m; field_simp [hm]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((by fun_prop : Continuous fun t : ℝ ↦ (x - t) ^ m).intervalIntegrable c x)]
  simp only [sub_self, ne_eq, Nat.add_eq_zero_iff, one_ne_zero, and_false, not_false_eq_true,
    zero_pow, zero_div, neg_zero, zero_sub, neg_neg, Nat.factorial_succ]
  push_cast
  have hm1 : (m + 1 : ℝ) ≠ 0 := by positivity
  have hm2 : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  field_simp [hm1, hm2]

/-- Recursive `n`-fold iterated interval integral anchored at `c : ℝ`, with `0 ↦ 0`,
`1 ↦ fun x ↦ ∫ t in c..x, f t`, and
`m + 2 ↦ fun x ↦ ∫ s in c..x, iteratedIntervalIntegral (m + 1) f c s`. -/
@[expose] noncomputable def iteratedIntervalIntegral : ℕ → (ℝ → ℝ) → ℝ → ℝ → ℝ
  | 0, _, _, _ => 0
  | 1, f, c, x => ∫ t in c..x, f t
  | m + 2, f, c, x => ∫ s in c..x, iteratedIntervalIntegral (m + 1) f c s

theorem iteratedIntervalIntegral_def (n : ℕ) (f : ℝ → ℝ) (c x : ℝ) :
    iteratedIntervalIntegral n f c x =
      match n with
      | 0 => 0
      | 1 => ∫ t in c..x, f t
      | m + 2 => ∫ s in c..x, iteratedIntervalIntegral (m + 1) f c s := by
  cases n with | zero => rfl | succ k => cases k <;> rfl

@[simp, grind =]
theorem iteratedIntervalIntegral_zero (f : ℝ → ℝ) (c x : ℝ) :
    iteratedIntervalIntegral 0 f c x = 0 := rfl

@[simp, grind =]
theorem iteratedIntervalIntegral_one (f : ℝ → ℝ) (c x : ℝ) :
    iteratedIntervalIntegral 1 f c x = ∫ t in c..x, f t := rfl

@[simp, grind =]
theorem iteratedIntervalIntegral_succ_succ (m : ℕ) (f : ℝ → ℝ) (c x : ℝ) :
    iteratedIntervalIntegral (m + 2) f c x =
      ∫ s in c..x, iteratedIntervalIntegral (m + 1) f c s := rfl

/-- For `1 ≤ n`, `iteratedIntervalIntegral (n + 1) f c x` integrates
`iteratedIntervalIntegral n f c` from `c` to `x`. -/
theorem iteratedIntervalIntegral_succ {n : ℕ} (hn : 1 ≤ n) (f : ℝ → ℝ) (c x : ℝ) :
    iteratedIntervalIntegral (n + 1) f c x =
      ∫ s in c..x, iteratedIntervalIntegral n f c s := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn; rfl

@[simp, grind =]
theorem iteratedIntervalIntegral_self (n : ℕ) (f : ℝ → ℝ) (c : ℝ) :
    iteratedIntervalIntegral n f c c = 0 := by
  rcases n with _ | _ | _ <;> simp [iteratedIntervalIntegral]

end HigherAntideriv

/-! ### 2. Cauchy repeated integration, semigroup law, and iterated derivatives -/

section CauchyRepeated

private lemma ordConnected_image_coe_real {I : Set ℝ} (hI : I.OrdConnected) :
    (Real.toEReal '' I).OrdConnected := by
  refine ⟨?_⟩; rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ z ⟨hza, hzb⟩
  lift z to ℝ using ⟨ne_top_of_le_ne_top (EReal.coe_ne_top b) hzb,
    ne_bot_of_le_ne_bot (EReal.coe_ne_bot a) hza⟩
  exact Set.mem_image_of_mem _
    (hI.out ha hb ⟨EReal.coe_le_coe_iff.mp hza, EReal.coe_le_coe_iff.mp hzb⟩)

/-- Characterization of `LocallyIntegrableOn` on a convex set `I ⊆ ℝ` via compact subintervals
`Set.Icc a b ⊆ I`. -/
theorem locallyIntegrableOn_iff_Icc {I : Set ℝ} (hI : Convex ℝ I) {g : ℝ → ℝ} :
    LocallyIntegrableOn g I ↔
      ∀ ⦃a b : ℝ⦄, a ∈ I → b ∈ I → a ≤ b → IntegrableOn g (Set.Icc a b) := by
  refine ⟨fun hg a b ha hb _ ↦
    hg.integrableOn_compact_subset (hI.ordConnected.out ha hb) isCompact_Icc, fun h ↦ ?_⟩
  have hE : LocallyIntegrableOnEReal (fun z : EReal ↦ g z.toReal) (Real.toEReal '' I) := by
    rw [locallyIntegrableOnEReal_iff]; rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩ hab
    rw [show ((↑) : ℝ → EReal) ⁻¹' Set.Icc (a : EReal) (b : EReal) = Set.Icc a b by ext; simp]
    simpa using h ha hb (EReal.coe_le_coe_iff.mp hab)
  exact (locallyIntegrableOnEReal_image_coe_iff hI.ordConnected).mp hE

private lemma higherAntideriv_binomial_sum {I : Set ℝ} (hI : Convex ℝ I) {f : ℝ → ℝ}
    (hf : LocallyIntegrableOn f I) {c x : ℝ} (hc : c ∈ I) (hx : x ∈ I) (m : ℕ) :
    (∫ t in c..x, f t * (x - t) ^ m) =
      ∑ j ∈ Finset.range (m + 1),
        (m.choose j : ℝ) * x ^ j * ∫ t in c..x, f t * (-t) ^ (m - j) := by
  simp_rw [show ∀ t : ℝ, f t * (x - t) ^ m =
    ∑ j ∈ Finset.range (m + 1), (m.choose j : ℝ) * x ^ j * (f t * (-t) ^ (m - j)) from fun t ↦ by
      rw [sub_eq_add_neg, add_pow, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring]
  have hint : ∀ j ∈ Finset.range (m + 1),
      IntervalIntegrable (fun t ↦ (m.choose j : ℝ) * x ^ j * (f t * (-t) ^ (m - j)))
        volume c x := fun j _ ↦ by
    have hf_int := hf.integrableOn_compact_subset (hI.ordConnected.uIcc_subset hc hx) isCompact_uIcc
    have hcont : ContinuousOn (fun t : ℝ ↦ (-t) ^ (m - j)) (Set.uIcc c x) := by fun_prop
    exact (by simpa [mul_comm] using hf_int.continuousOn_mul hcont isCompact_uIcc :
      IntegrableOn _ (Set.uIcc c x)).intervalIntegrable.const_mul _
  rw [intervalIntegral.integral_finsetSum hint]
  exact Finset.sum_congr rfl fun _ _ ↦ intervalIntegral.integral_const_mul _ _

/-- If `f` is locally integrable on a convex set `I ⊆ ℝ` and `c ∈ I`, then for every `1 ≤ n`,
`higherAntideriv n f c` is continuous on `I`. -/
theorem continuousOn_higherAntideriv {I : Set ℝ} (hI : Convex ℝ I) {c : ℝ} (hc : c ∈ I)
    {f : ℝ → ℝ} (hf : LocallyIntegrableOn f I) {n : ℕ} (hn : 1 ≤ n) :
    ContinuousOn (higherAntideriv n f c) I := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hterm : ∀ k : ℕ, ContinuousOn (fun x ↦ ∫ t in c..x, f t * (-t) ^ k) I := fun k ↦ by
    let F : EReal → ℝ := fun z ↦ f z.toReal * (-z.toReal) ^ k
    have hloc : LocallyIntegrableOn (fun t : ℝ ↦ F t) I :=
      (locallyIntegrableOn_iff_Icc hI).mpr fun a b ha hb hab ↦ by
        have hcont : ContinuousOn (fun t : ℝ ↦ (-t) ^ k) (Set.Icc a b) := by fun_prop
        simpa [F, mul_comm] using
          ((locallyIntegrableOn_iff_Icc hI).mp hf ha hb hab).continuousOn_mul hcont isCompact_Icc
    have hF_int := (locallyIntegrableOnEReal_image_coe_iff hI.ordConnected).mpr hloc
    exact ((continuousOn_erealIntervalIntegral hF_int (Set.mem_image_of_mem _ hc)).comp
      continuous_coe_real_ereal.continuousOn fun _ hx ↦ Set.mem_image_of_mem _ hx).congr
      fun _ _ ↦ by simp [F, erealIntervalIntegral_coe_coe]
  have hsum : ContinuousOn
      (fun x ↦ ((m.factorial : ℝ)⁻¹) * ∑ j ∈ Finset.range (m + 1),
        (m.choose j : ℝ) * x ^ j * ∫ t in c..x, f t * (-t) ^ (m - j)) I :=
    continuousOn_const.mul (continuousOn_finsetSum _ fun j _ ↦
      (continuousOn_const.mul (continuousOn_id.pow j)).mul (hterm (m - j)))
  exact hsum.congr fun x hx ↦ by
    simp only [higherAntideriv, add_tsub_cancel_right, higherAntideriv_binomial_sum hI hf hc hx m]

/-- If `f` is locally integrable on a convex set `I ⊆ ℝ` and `c ∈ I`, then for every `1 ≤ n`,
`higherAntideriv n f c` is locally integrable on `I`. -/
theorem locallyIntegrableOn_higherAntideriv {I : Set ℝ} (hI : Convex ℝ I) {c : ℝ} (hc : c ∈ I)
    {f : ℝ → ℝ} (hf : LocallyIntegrableOn f I) {n : ℕ} (hn : 1 ≤ n) :
    LocallyIntegrableOn (higherAntideriv n f c) I :=
  (continuousOn_higherAntideriv hI hc hf hn).locallyIntegrableOn hI.ordConnected.measurableSet

private lemma simplex_integral_of_le {a b : ℝ} (hab : a ≤ b) {f : ℝ → ℝ}
    (hf : IntegrableOn f (Set.Icc a b)) (m : ℕ) :
    (∫ s in a..b, ∫ t in a..s, f t * (s - t) ^ m) =
      ∫ t in a..b, f t * ((b - t) ^ (m + 1) / (m + 1 : ℝ)) := by
  let K : ℝ × ℝ → ℝ := {p : ℝ × ℝ | p.2 ≤ p.1}.indicator (fun p ↦ f p.2 * (p.1 - p.2) ^ m)
  have hK_int : IntegrableOn K (Set.uIoc a b ×ˢ Set.uIoc a b) := by
    have hf_uIcc : IntegrableOn (fun p : ℝ × ℝ ↦ f p.2) (Set.uIcc a b ×ˢ Set.uIcc a b) := by
      have h1 : Integrable (fun _ : ℝ ↦ (1 : ℝ)) (volume.restrict (Set.uIcc a b)) :=
        integrableOn_const (by simp [Set.uIcc_of_le hab, Real.volume_Icc])
      have hp := h1.mul_prod (by rwa [Set.uIcc_of_le hab] :
        Integrable f (volume.restrict (Set.uIcc a b)))
      simp only [one_mul] at hp
      rwa [IntegrableOn, show (volume : Measure (ℝ × ℝ)) = volume.prod volume from
        Measure.volume_eq_prod ℝ ℝ, ← Measure.prod_restrict]
    have hcont : ContinuousOn (fun p : ℝ × ℝ ↦ (p.1 - p.2) ^ m)
        (Set.uIcc a b ×ˢ Set.uIcc a b) := by fun_prop
    have hprod : IntegrableOn (fun p : ℝ × ℝ ↦ f p.2 * (p.1 - p.2) ^ m)
        (Set.uIcc a b ×ˢ Set.uIcc a b) := by
      simpa [mul_comm] using hf_uIcc.continuousOn_mul hcont (isCompact_uIcc.prod isCompact_uIcc)
    exact (hprod.mono_set (Set.prod_mono Set.uIoc_subset_uIcc Set.uIoc_subset_uIcc)).indicator
      (measurableSet_le measurable_snd measurable_fst)
  have hswap := intervalIntegral_intervalIntegral_swap (F := fun s t ↦ K (s, t)) hK_int
  have hLHS : (∫ s in a..b, ∫ t in a..b, K (s, t)) =
      ∫ s in a..b, ∫ t in a..s, f t * (s - t) ^ m := by
    simp_rw [intervalIntegral.integral_of_le hab]
    refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
    rw [intervalIntegral.integral_of_le hs.1.le]
    change (∫ t in Set.Ioc a b, (Set.Iic s).indicator (fun t ↦ f t * (s - t) ^ m) t) = _
    rw [setIntegral_indicator measurableSet_Iic, show Set.Ioc a b ∩ Set.Iic s = Set.Ioc a s by
      ext t; simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Iic]
      exact ⟨fun ⟨⟨h1, _⟩, h3⟩ ↦ ⟨h1, h3⟩, fun ⟨h1, h2⟩ ↦ ⟨⟨h1, h2.trans hs.2⟩, h2⟩⟩]
  have hRHS : (∫ t in a..b, ∫ s in a..b, K (s, t)) =
      ∫ t in a..b, f t * ((b - t) ^ (m + 1) / (m + 1 : ℝ)) := by
    simp_rw [intervalIntegral.integral_of_le hab]
    refine setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
    change (∫ s in Set.Ioc a b, (Set.Ici t).indicator (fun s ↦ f t * (s - t) ^ m) s) = _
    rw [setIntegral_indicator measurableSet_Ici]
    have hset_ae : (Set.Ioc a b ∩ Set.Ici t : Set ℝ) =ᵐ[volume] Set.Ioc t b := by
      filter_upwards [volume.ae_ne t] with s hst
      simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Ici]
      exact ⟨fun ⟨⟨_, h2⟩, h3⟩ ↦ ⟨lt_of_le_of_ne h3 (Ne.symm hst), h2⟩,
        fun ⟨h1, h2⟩ ↦ ⟨⟨ht.1.trans h1, h2⟩, h1.le⟩⟩
    rw [setIntegral_congr_set hset_ae, ← intervalIntegral.integral_of_le ht.2,
      intervalIntegral.integral_const_mul]; congr 1
    have hd : ∀ u ∈ Set.uIcc t b,
        HasDerivAt (fun u : ℝ ↦ (u - t) ^ (m + 1) / (m + 1 : ℝ)) ((u - t) ^ m) u := fun u _ ↦ by
      have h1 : HasDerivAt (fun v : ℝ ↦ v - t) (1 : ℝ) u := (hasDerivAt_id u).sub_const t
      refine ((h1.pow (m + 1)).div_const (m + 1 : ℝ)).congr_deriv ?_
      have hm : (m + 1 : ℝ) ≠ 0 := Nat.cast_add_one_ne_zero m; field_simp [hm]; push_cast; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((by fun_prop : Continuous fun u : ℝ ↦ (u - t) ^ m).intervalIntegrable t b)]; simp
  linarith

/-- Stepping identity for `higherAntideriv`: for `1 ≤ n`, integrating `higherAntideriv n f c` from
`c` to `x` yields `higherAntideriv (n + 1) f c x`. -/
theorem integral_higherAntideriv {I : Set ℝ} (hI : Convex ℝ I) {c : ℝ} (hc : c ∈ I)
    {f : ℝ → ℝ} (hf : LocallyIntegrableOn f I) {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx : x ∈ I) :
    ∫ s in c..x, higherAntideriv n f c s = higherAntideriv (n + 1) f c x := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  simp only [higherAntideriv, add_tsub_cancel_right, intervalIntegral.integral_const_mul]
  have hfac : ∀ r : ℝ, ((m.factorial : ℝ)⁻¹) * ((m + 1 : ℝ)⁻¹ * r) =
      (((m + 1).factorial : ℝ)⁻¹) * r := fun r ↦ by
    rw [Nat.factorial_succ]; push_cast
    have hm1 : (m + 1 : ℝ) ≠ 0 := by positivity
    have hm2 : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    field_simp [hm1, hm2]
  rcases le_total c x with hcx | hxc
  · rw [simplex_integral_of_le hcx
      (hf.integrableOn_compact_subset (hI.ordConnected.out hc hx) isCompact_Icc) m]
    simp_rw [show ∀ t : ℝ, f t * ((x - t) ^ (m + 1) / (m + 1 : ℝ)) =
      (m + 1 : ℝ)⁻¹ * (f t * (x - t) ^ (m + 1)) from fun _ ↦ by ring,
      intervalIntegral.integral_const_mul]
    exact hfac _
  · let g : ℝ → ℝ := fun u ↦ (-1 : ℝ) ^ m * f (-u)
    have hg_int : IntegrableOn g (Set.Icc (-c) (-x)) := by
      have hmp := (Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
        (Homeomorph.neg ℝ).measurableEmbedding (f := f) (s := Set.Icc x c)
      have hpre : (fun u : ℝ ↦ -u) ⁻¹' Set.Icc x c = Set.Icc (-c) (-x) := by
        ext u; simp only [Set.mem_preimage, Set.mem_Icc]
        exact ⟨fun ⟨_h1, _h2⟩ ↦ ⟨by linarith, by linarith⟩,
          fun ⟨_h1, _h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
      exact (hpre ▸ hmp.mpr
        (hf.integrableOn_compact_subset (hI.ordConnected.out hx hc) isCompact_Icc)).const_mul _
    have hinner : ∀ s : ℝ, ∫ t in c..s, f t * (s - t) ^ m =
        -∫ u in (-c)..(-s), g u * ((-s) - u) ^ m := fun s ↦ by
      have hcomp := intervalIntegral.integral_comp_neg (a := -s) (b := -c)
        (fun t ↦ f t * (s - t) ^ m)
      simp only [neg_neg] at hcomp
      rw [← hcomp, intervalIntegral.integral_symm (-c) (-s)]
      exact congrArg Neg.neg (intervalIntegral.integral_congr fun u _ ↦ by
        simp only [g]; rw [show (s - -u) ^ m = (-1 : ℝ) ^ m * (-s - u) ^ m by
          rw [← mul_pow]; congr 1; ring]; ring)
    have houter : (∫ s in c..x, ∫ t in c..s, f t * (s - t) ^ m) =
        ∫ v in (-c)..(-x), ∫ u in (-c)..v, g u * (v - u) ^ m := by
      simp_rw [hinner, intervalIntegral.integral_neg]
      have hcomp := intervalIntegral.integral_comp_neg (a := -x) (b := -c)
        (fun s ↦ ∫ u in (-c)..(-s), g u * (-s - u) ^ m)
      simp only [neg_neg] at hcomp
      rw [← hcomp, intervalIntegral.integral_symm (-c) (-x), neg_neg]
    rw [houter, simplex_integral_of_le (neg_le_neg hxc) hg_int m]
    have hrhs : (∫ u in (-c)..(-x), g u * ((-x - u) ^ (m + 1) / (m + 1 : ℝ))) =
        (m + 1 : ℝ)⁻¹ * ∫ t in c..x, f t * (x - t) ^ (m + 1) := by
      have hcomp := intervalIntegral.integral_comp_neg (a := -x) (b := -c)
        (fun t ↦ f t * (x - t) ^ (m + 1))
      simp only [neg_neg] at hcomp
      rw [← hcomp, intervalIntegral.integral_symm (-c) (-x),
        ← intervalIntegral.integral_neg, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun u _ ↦ ?_
      simp only [g, div_eq_mul_inv]
      rw [show (x - -u) ^ (m + 1) = (-1 : ℝ) ^ m * (-1 : ℝ) * (-x - u) ^ (m + 1) by
        rw [← pow_succ, ← mul_pow]; congr 1; ring]; ring
    rw [hrhs]; exact hfac _

/-- **Cauchy formula of repeated integration**: for `1 ≤ n`, `higherAntideriv n f c` agrees on a
convex set `I` with the `n`-fold iterated interval integral `iteratedIntervalIntegral n f c`. -/
theorem higherAntideriv_eq_iteratedIntervalIntegral {I : Set ℝ} (hI : Convex ℝ I) {c : ℝ}
    (hc : c ∈ I) {f : ℝ → ℝ} (hf : LocallyIntegrableOn f I) {n : ℕ} (hn : 1 ≤ n)
    {x : ℝ} (hx : x ∈ I) :
    higherAntideriv n f c x = iteratedIntervalIntegral n f c x := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  induction m generalizing x with
  | zero => simp
  | succ k ih =>
    have hk1 : 1 ≤ k + 1 := Nat.succ_pos k
    rw [← integral_higherAntideriv hI hc hf hk1 hx, iteratedIntervalIntegral_succ hk1]
    exact intervalIntegral.integral_congr fun s hs ↦
      ih (hI.ordConnected.uIcc_subset hc hx hs) hk1

/-- **Composition semigroup law for higher-order antiderivatives**: for `1 ≤ k` and `k < n`,
`higherAntideriv n f c x = higherAntideriv k (higherAntideriv (n - k) f c) c x` on `I`. -/
theorem higherAntideriv_comp_sub {I : Set ℝ} (hI : Convex ℝ I) {c : ℝ} (hc : c ∈ I)
    {f : ℝ → ℝ} (hf : LocallyIntegrableOn f I) {n k : ℕ} (hk : 1 ≤ k) (hkn : k < n)
    {x : ℝ} (hx : x ∈ I) :
    higherAntideriv n f c x = higherAntideriv k (higherAntideriv (n - k) f c) c x := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
  induction d generalizing n x with
  | zero =>
    simp only [add_zero, higherAntideriv_one]
    have hstep := (integral_higherAntideriv hI hc hf (show 1 ≤ n - 1 by omega) hx).symm
    rwa [show n - 1 + 1 = n by omega] at hstep
  | succ m ih =>
    have hm1 : 1 ≤ 1 + m := by omega
    have hstep := (integral_higherAntideriv hI hc hf (show 1 ≤ n - 1 by omega) hx).symm
    rw [show n - 1 + 1 = n by omega] at hstep
    rw [hstep, intervalIntegral.integral_congr fun s hs ↦
      ih (n := n - 1) (x := s) (hk := hm1) (hkn := by omega)
        (hx := hI.ordConnected.uIcc_subset hc hx hs),
      show n - 1 - (1 + m) = n - (1 + (m + 1)) by omega,
      integral_higherAntideriv hI hc
        (locallyIntegrableOn_higherAntideriv hI hc hf (by omega)) hm1 hx,
      show 1 + m + 1 = 1 + (m + 1) by omega]

private lemma hasDerivWithinAt_higherAntideriv_one_of_continuousOn {I : Set ℝ} (hI : Convex ℝ I)
    {c : ℝ} (hc : c ∈ I) {f : ℝ → ℝ} (hf : ContinuousOn f I) {x : ℝ} (hx : x ∈ I) :
    HasDerivWithinAt (higherAntideriv 1 f c) (f x) I x := by
  set IE := Real.toEReal '' I
  have hpre : ((↑) : ℝ → EReal) ⁻¹' IE = I :=
    Function.Injective.preimage_image EReal.coe_injective I
  let F : EReal → ℝ := fun z ↦ f z.toReal
  have hd := hasDerivWithinAt_erealIntervalIntegral_of_continuousOn
    (ordConnected_image_coe_real hI.ordConnected)
    ((locallyIntegrableOnEReal_image_coe_iff hI.ordConnected).mpr
      (hf.locallyIntegrableOn hI.ordConnected.measurableSet) : LocallyIntegrableOnEReal F IE)
    (by rw [hpre]; exact hf) (Set.mem_image_of_mem _ hc) (hpre ▸ hx)
  rw [hpre] at hd
  exact hd.congr (fun _ _ ↦ by simp [F, erealIntervalIntegral_coe_coe])
    (by simp [F, erealIntervalIntegral_coe_coe])

/-- For `2 ≤ n`, `higherAntideriv n f c` has derivative `higherAntideriv (n - 1) f c x` within `I`
at every `x ∈ I`. -/
theorem hasDerivWithinAt_higherAntideriv {I : Set ℝ} (hI : Convex ℝ I) {c : ℝ} (hc : c ∈ I)
    {f : ℝ → ℝ} (hf : LocallyIntegrableOn f I) {n : ℕ} (hn : 2 ≤ n) {x : ℝ} (hx : x ∈ I) :
    HasDerivWithinAt (higherAntideriv n f c) (higherAntideriv (n - 1) f c x) I x := by
  have hn1 : 1 ≤ n - 1 := by omega
  have hd := hasDerivWithinAt_higherAntideriv_one_of_continuousOn hI hc
    (continuousOn_higherAntideriv hI hc hf hn1) hx
  have heq : Set.EqOn (higherAntideriv n f c) (higherAntideriv 1 (higherAntideriv (n - 1) f c) c)
      I := fun _ hu ↦ higherAntideriv_comp_sub hI hc hf le_rfl (by omega) hu
  exact hd.congr (fun _ hu ↦ heq hu) (heq hx)

/-- On a convex set `I ⊆ ℝ` with `UniqueDiffOn ℝ I`, for `k < n` and `x ∈ I`, the `k`-th iterated
derivative within `I` of `higherAntideriv n f c` is `higherAntideriv (n - k) f c x`. -/
theorem iteratedDerivWithin_higherAntideriv_lt {I : Set ℝ} (hI : Convex ℝ I)
    (hU : UniqueDiffOn ℝ I) {c : ℝ} (hc : c ∈ I) {f : ℝ → ℝ} (hf : LocallyIntegrableOn f I)
    {n k : ℕ} (hkn : k < n) {x : ℝ} (hx : x ∈ I) :
    iteratedDerivWithin k (higherAntideriv n f c) I x = higherAntideriv (n - k) f c x := by
  induction k generalizing x with
  | zero => simp
  | succ j ih =>
    have heq : Set.EqOn (iteratedDerivWithin j (higherAntideriv n f c) I)
        (higherAntideriv (n - j) f c) I := fun _ hy ↦ ih (Nat.lt_of_succ_lt hkn) hy
    rw [iteratedDerivWithin_succ, derivWithin_congr heq (heq hx),
      (hasDerivWithinAt_higherAntideriv hI hc hf (by omega) hx).derivWithin (hU x hx),
      show n - j - 1 = n - (j + 1) by omega]

/-- At the anchor `c`, all iterated derivatives within `I` of `higherAntideriv n f c` of order
`k < n` vanish. -/
theorem iteratedDerivWithin_higherAntideriv_self {I : Set ℝ} (hI : Convex ℝ I)
    (hU : UniqueDiffOn ℝ I) {c : ℝ} (hc : c ∈ I) {f : ℝ → ℝ} (hf : LocallyIntegrableOn f I)
    {n k : ℕ} (hkn : k < n) :
    iteratedDerivWithin k (higherAntideriv n f c) I c = 0 := by
  rw [iteratedDerivWithin_higherAntideriv_lt hI hU hc hf hkn hc, higherAntideriv_self]

private lemma contDiffOn_singleton_real (m : ℕ) (g : ℝ → ℝ) (c : ℝ) :
    ContDiffOn ℝ m g {c} :=
  (contDiff_const (c := g c)).contDiffOn.congr fun _ hx ↦ by rw [Set.mem_singleton_iff.mp hx]

/-- For `2 ≤ n`, `higherAntideriv n f c` is `C^{n - 1}` on any convex set `I ⊆ ℝ` on which `f` is
locally integrable. -/
theorem contDiffOn_higherAntideriv_pred {I : Set ℝ} (hI : Convex ℝ I) {c : ℝ} (hc : c ∈ I)
    {f : ℝ → ℝ} (hf : LocallyIntegrableOn f I) {n : ℕ} (hn : 2 ≤ n) :
    ContDiffOn ℝ (n - 1 : ℕ) (higherAntideriv n f c) I := by
  rcases I.eq_singleton_or_nontrivial hc with rfl | hnt
  · exact contDiffOn_singleton_real _ _ _
  · have hU := uniqueDiffOn_convex hI (hI.nontrivial_iff_nonempty_interior.mp hnt)
    rw [contDiffOn_nat_iff_continuousOn_differentiableOn_deriv hU]
    refine ⟨fun m hm ↦ (continuousOn_higherAntideriv hI hc hf (by omega)).congr
        fun _ hx ↦ iteratedDerivWithin_higherAntideriv_lt hI hU hc hf (by omega) hx,
      fun m hm _ hx ↦ ((hasDerivWithinAt_higherAntideriv hI hc hf (by omega) hx).congr
        (fun _ hy ↦ iteratedDerivWithin_higherAntideriv_lt hI hU hc hf (by omega) hy)
        (iteratedDerivWithin_higherAntideriv_lt hI hU hc hf (by omega) hx)).differentiableWithinAt⟩

/-- Lebesgue differentiation for `higherAntideriv 1 f c`: for almost every `x ∈ I`,
`higherAntideriv 1 f c` has derivative `f x` at `x`. -/
theorem ae_hasDerivAt_higherAntideriv_one {I : Set ℝ} (hI : Convex ℝ I) {c : ℝ} (hc : c ∈ I)
    {f : ℝ → ℝ} (hf : LocallyIntegrableOn f I) :
    ∀ᵐ x ∂volume.restrict I, HasDerivAt (higherAntideriv 1 f c) (f x) x := by
  let F : EReal → ℝ := fun z ↦ f z.toReal
  have hpre : ((↑) : ℝ → EReal) ⁻¹' (Real.toEReal '' I) = I :=
    Function.Injective.preimage_image EReal.coe_injective I
  have hF_int : LocallyIntegrableOnEReal F (Real.toEReal '' I) :=
    (locallyIntegrableOnEReal_image_coe_iff hI.ordConnected).mpr hf
  have hae := ae_hasDerivAt_erealIntervalIntegral (ordConnected_image_coe_real hI.ordConnected)
    hF_int (Set.mem_image_of_mem _ hc)
  rw [hpre] at hae; filter_upwards [hae] with x hx
  exact (by simpa [F, erealIntervalIntegral_coe_coe] using hx :
    HasDerivAt (fun t ↦ ∫ s in c..t, f s) (f x) x).congr_of_eventuallyEq
      (Eventually.of_forall fun t ↦ higherAntideriv_one f c t)

/-- Almost-everywhere `n`-th derivative of `higherAntideriv n f c` (`HasDerivAt` form): for `1 ≤ n`
on a convex set `I` with `UniqueDiffOn ℝ I`, `iteratedDerivWithin (n - 1) (higherAntideriv n f c) I`
has derivative `f x` at almost every `x ∈ I`. -/
theorem ae_hasDerivAt_iteratedDerivWithin_higherAntideriv {I : Set ℝ} (hI : Convex ℝ I)
    (hU : UniqueDiffOn ℝ I) {c : ℝ} (hc : c ∈ I) {f : ℝ → ℝ} (hf : LocallyIntegrableOn f I)
    {n : ℕ} (hn : 1 ≤ n) :
    ∀ᵐ x ∂volume.restrict I,
      HasDerivAt (iteratedDerivWithin (n - 1) (higherAntideriv n f c) I) (f x) x := by
  have heq_I : Set.EqOn (iteratedDerivWithin (n - 1) (higherAntideriv n f c) I)
      (higherAntideriv 1 f c) I := fun _ hy ↦ by
    rw [iteratedDerivWithin_higherAntideriv_lt hI hU hc hf (by omega) hy,
      show n - (n - 1) = 1 by omega]
  have hdiff_null : volume (I \ interior I) = 0 := by
    have hsub_union :
        I \ interior I ⊆ {x ∈ I | ∀ y ∈ I, x ≤ y} ∪ {x ∈ I | ∀ y ∈ I, y ≤ x} := by
      intro x ⟨hxI, hx_not_int⟩; by_contra hcontra
      simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_and] at hcontra
      obtain ⟨h1, h2⟩ := hcontra; push Not at h1 h2
      obtain ⟨a, haI, hax⟩ := h1 hxI; obtain ⟨b, hbI, hxb⟩ := h2 hxI
      exact hx_not_int (mem_interior_iff_mem_nhds.mpr <|
        Filter.mem_of_superset (Ioo_mem_nhds hax hxb)
          (Set.Ioo_subset_Icc_self.trans (hI.ordConnected.out haI hbI)))
    have hsub₁ : ({x ∈ I | ∀ y ∈ I, x ≤ y} : Set ℝ).Subsingleton :=
      fun _ hx _ hy ↦ le_antisymm (hx.2 _ hy.1) (hy.2 _ hx.1)
    have hsub₂ : ({x ∈ I | ∀ y ∈ I, y ≤ x} : Set ℝ).Subsingleton :=
      fun _ hx _ hy ↦ le_antisymm (hy.2 _ hx.1) (hx.2 _ hy.1)
    exact measure_mono_null hsub_union ((hsub₁.finite.union hsub₂.finite).measure_zero volume)
  have hint_ae : ∀ᵐ x ∂volume.restrict I, x ∈ interior I := by
    rw [ae_restrict_iff' hI.ordConnected.measurableSet]
    filter_upwards [compl_mem_ae_iff.mpr hdiff_null] with x hx hxI
    exact by_contra fun hni ↦ hx ⟨hxI, hni⟩
  filter_upwards [ae_hasDerivAt_higherAntideriv_one hI hc hf, hint_ae] with x hx hxi
  refine hx.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_interior.mem_nhds hxi] with y hy; exact heq_I (interior_subset hy)

/-- Almost-everywhere `n`-th derivative identity: for `1 ≤ n` on a convex set `I` with
`UniqueDiffOn ℝ I`, `iteratedDerivWithin n (higherAntideriv n f c) I =ᵐ[volume.restrict I] f`. -/
theorem ae_iteratedDerivWithin_higherAntideriv_eq {I : Set ℝ} (hI : Convex ℝ I)
    (hU : UniqueDiffOn ℝ I) {c : ℝ} (hc : c ∈ I) {f : ℝ → ℝ} (hf : LocallyIntegrableOn f I)
    {n : ℕ} (hn : 1 ≤ n) :
    iteratedDerivWithin n (higherAntideriv n f c) I =ᵐ[volume.restrict I] f := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hae := ae_hasDerivAt_iteratedDerivWithin_higherAntideriv hI hU hc hf (Nat.succ_pos m)
  rw [Filter.EventuallyEq, ae_restrict_iff' hI.ordConnected.measurableSet]
  rw [ae_restrict_iff' hI.ordConnected.measurableSet] at hae
  filter_upwards [hae] with x hx hxI
  rw [iteratedDerivWithin_succ]; exact (hx hxI).hasDerivWithinAt.derivWithin (hU x hxI)

/-- If `f` is continuous on a convex set `I ⊆ ℝ` with `UniqueDiffOn ℝ I`, `c ∈ I`, and `1 ≤ n`,
then `iteratedDerivWithin n (higherAntideriv n f c) I x = f x` for every `x ∈ I`. -/
theorem iteratedDerivWithin_higherAntideriv_eq_of_continuousOn {I : Set ℝ} (hI : Convex ℝ I)
    (hU : UniqueDiffOn ℝ I) {c : ℝ} (hc : c ∈ I) {f : ℝ → ℝ} (hf : ContinuousOn f I)
    {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx : x ∈ I) :
    iteratedDerivWithin n (higherAntideriv n f c) I x = f x := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hf_loc : LocallyIntegrableOn f I := hf.locallyIntegrableOn hI.ordConnected.measurableSet
  have heq_m : Set.EqOn (iteratedDerivWithin m (higherAntideriv (m + 1) f c) I)
      (higherAntideriv 1 f c) I := fun _ hy ↦ by
    rw [iteratedDerivWithin_higherAntideriv_lt hI hU hc hf_loc (Nat.lt_succ_self m) hy,
      show m + 1 - m = 1 by omega]
  rw [iteratedDerivWithin_succ, derivWithin_congr heq_m (heq_m hx)]
  exact (hasDerivWithinAt_higherAntideriv_one_of_continuousOn hI hc hf hx).derivWithin (hU x hx)

/-- Continuous-integrand regularity: if `f` is continuous on a convex set `I ⊆ ℝ`, `c ∈ I`, and
`1 ≤ n`, then `higherAntideriv n f c` is `C^n` on `I`. -/
theorem contDiffOn_higherAntideriv_of_continuousOn {I : Set ℝ} (hI : Convex ℝ I) {c : ℝ}
    (hc : c ∈ I) {f : ℝ → ℝ} (hf : ContinuousOn f I) {n : ℕ} (hn : 1 ≤ n) :
    ContDiffOn ℝ n (higherAntideriv n f c) I := by
  rcases I.eq_singleton_or_nontrivial hc with rfl | hnt
  · exact contDiffOn_singleton_real _ _ _
  · have hU := uniqueDiffOn_convex hI (hI.nontrivial_iff_nonempty_interior.mp hnt)
    have hf_loc : LocallyIntegrableOn f I := hf.locallyIntegrableOn hI.ordConnected.measurableSet
    rw [contDiffOn_nat_iff_continuousOn_differentiableOn_deriv hU]
    refine ⟨fun m hm ↦ ?_, fun m hm x hx ↦ ?_⟩
    · rcases lt_or_eq_of_le hm with hmn | rfl
      · exact (continuousOn_higherAntideriv hI hc hf_loc (by omega)).congr
          fun _ hx ↦ iteratedDerivWithin_higherAntideriv_lt hI hU hc hf_loc hmn hx
      · exact hf.congr fun _ hx ↦
          iteratedDerivWithin_higherAntideriv_eq_of_continuousOn hI hU hc hf hn hx
    · rcases eq_or_lt_of_le (Nat.le_sub_one_of_lt hm) with _ | _
      · have heq : Set.EqOn (iteratedDerivWithin m (higherAntideriv n f c) I)
            (higherAntideriv 1 f c) I := fun _ hy ↦ by
          rw [iteratedDerivWithin_higherAntideriv_lt hI hU hc hf_loc hm hy,
            show n - m = 1 by omega]
        exact ((hasDerivWithinAt_higherAntideriv_one_of_continuousOn hI hc hf hx).congr
          (fun _ hy ↦ heq hy) (heq hx)).differentiableWithinAt
      · exact ((hasDerivWithinAt_higherAntideriv hI hc hf_loc (by omega) hx).congr
          (fun _ hy ↦ iteratedDerivWithin_higherAntideriv_lt hI hU hc hf_loc hm hy)
          (iteratedDerivWithin_higherAntideriv_lt hI hU hc hf_loc hm hx)).differentiableWithinAt

/-- If `f` is continuous on a convex set `I ⊆ ℝ` with `UniqueDiffOn ℝ I`, `c ∈ I`, and `1 ≤ n`,
then `higherAntideriv n f c` is `n`-times differentiable on `I`. -/
theorem differentiableOn_iteratedDerivWithin_higherAntideriv_of_continuousOn {I : Set ℝ}
    (hI : Convex ℝ I) (hU : UniqueDiffOn ℝ I) {c : ℝ} (hc : c ∈ I) {f : ℝ → ℝ}
    (hf : ContinuousOn f I) {n : ℕ} (hn : 1 ≤ n) :
    ∀ k < n, DifferentiableOn ℝ (iteratedDerivWithin k (higherAntideriv n f c) I) I :=
  ((contDiffOn_nat_iff_continuousOn_differentiableOn_deriv hU).mp
    (contDiffOn_higherAntideriv_of_continuousOn hI hc hf hn)).2

end CauchyRepeated

end PaperLib.MeasureTheory

namespace PaperLib.MonotoneFraction

open _root_.MeasureTheory
open PaperLib PaperLib.MeasureTheory PaperLib.EReal

/-! ### 3. Pointwise `n`-times differentiability and integral Taylor remainder -/

section TaylorRemainder

/-- The Taylor polynomial of degree `m` of `f : ℝ → ℝ` within `I : Set ℝ` anchored at `c : ℝ`,
evaluated at `x : ℝ`:
`∑ k ∈ Finset.range (m + 1), (iteratedDerivWithin k f I c / k.factorial) * (x - c) ^ k`. -/
@[expose] noncomputable def taylorPolyWithin (m : ℕ) (f : ℝ → ℝ) (I : Set ℝ) (c x : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (m + 1), (iteratedDerivWithin k f I c / k.factorial) * (x - c) ^ k

/-- The Taylor remainder of order `m` of `f : ℝ → ℝ` within `I : Set ℝ` anchored at `c : ℝ`:
`f x - taylorPolyWithin m f I c x`. -/
@[expose] noncomputable def taylorRemWithin (m : ℕ) (f : ℝ → ℝ) (I : Set ℝ) (c x : ℝ) : ℝ :=
  f x - taylorPolyWithin m f I c x

theorem taylorPolyWithin_def (m : ℕ) (f : ℝ → ℝ) (I : Set ℝ) (c x : ℝ) :
    taylorPolyWithin m f I c x =
      ∑ k ∈ Finset.range (m + 1), (iteratedDerivWithin k f I c / k.factorial) * (x - c) ^ k :=
  rfl

theorem taylorRemWithin_def (m : ℕ) (f : ℝ → ℝ) (I : Set ℝ) (c x : ℝ) :
    taylorRemWithin m f I c x = f x - taylorPolyWithin m f I c x := rfl

/-- `taylorPolyWithin m f I c x` agrees with Mathlib's `taylorWithinEval f m I c x`. -/
theorem taylorPolyWithin_eq_taylorWithinEval (m : ℕ) (f : ℝ → ℝ) (I : Set ℝ) (c x : ℝ) :
    taylorPolyWithin m f I c x = taylorWithinEval f m I c x := by
  rw [taylorPolyWithin_def, taylor_within_apply]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp only [smul_eq_mul, div_eq_mul_inv]; ring

@[simp, grind =]
theorem taylorPolyWithin_zero (f : ℝ → ℝ) (I : Set ℝ) (c x : ℝ) :
    taylorPolyWithin 0 f I c x = f c := by simp [taylorPolyWithin_eq_taylorWithinEval]

@[simp, grind =]
theorem taylorRemWithin_zero (f : ℝ → ℝ) (I : Set ℝ) (c x : ℝ) :
    taylorRemWithin 0 f I c x = f x - f c := by simp [taylorRemWithin]

@[simp, grind =]
theorem taylorPolyWithin_self (m : ℕ) (f : ℝ → ℝ) (I : Set ℝ) (c : ℝ) :
    taylorPolyWithin m f I c c = f c := by simp [taylorPolyWithin_eq_taylorWithinEval]

@[simp, grind =]
theorem taylorRemWithin_self (m : ℕ) (f : ℝ → ℝ) (I : Set ℝ) (c : ℝ) :
    taylorRemWithin m f I c c = 0 := by simp [taylorRemWithin]

@[simp, grind =]
theorem taylorPolyWithin_neg (m : ℕ) (f : ℝ → ℝ) (I : Set ℝ) (c x : ℝ) :
    taylorPolyWithin m (-f) I c x = -taylorPolyWithin m f I c x := by
  simp only [taylorPolyWithin_def, iteratedDerivWithin_neg, neg_div, neg_mul,
    Finset.sum_neg_distrib]

@[simp, grind =]
theorem taylorRemWithin_neg (m : ℕ) (f : ℝ → ℝ) (I : Set ℝ) (c x : ℝ) :
    taylorRemWithin m (-f) I c x = -taylorRemWithin m f I c x := by
  simp only [taylorRemWithin, Pi.neg_apply, taylorPolyWithin_neg]; ring

/-- Scalar linearity of `taylorPolyWithin` under constant left multiplication. -/
theorem taylorPolyWithin_const_mul (m : ℕ) (a : ℝ) (f : ℝ → ℝ) (I : Set ℝ) (c x : ℝ) :
    taylorPolyWithin m (fun t ↦ a * f t) I c x = a * taylorPolyWithin m f I c x := by
  simp only [taylorPolyWithin_def, iteratedDerivWithin_const_mul_field, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Scalar linearity of `taylorRemWithin` under constant left multiplication. -/
theorem taylorRemWithin_const_mul (m : ℕ) (a : ℝ) (f : ℝ → ℝ) (I : Set ℝ) (c x : ℝ) :
    taylorRemWithin m (fun t ↦ a * f t) I c x = a * taylorRemWithin m f I c x := by
  simp only [taylorRemWithin, taylorPolyWithin_const_mul]; ring

private lemma iteratedDerivWithin_add_of_diff {I : Set ℝ} (hU : UniqueDiffOn ℝ I)
    {f g : ℝ → ℝ} {m : ℕ}
    (hf : ∀ k < m, DifferentiableOn ℝ (iteratedDerivWithin k f I) I)
    (hg : ∀ k < m, DifferentiableOn ℝ (iteratedDerivWithin k g I) I) :
    ∀ k ≤ m, ∀ x ∈ I, iteratedDerivWithin k (f + g) I x =
      iteratedDerivWithin k f I x + iteratedDerivWithin k g I x := by
  intro k hkm; induction k with
  | zero => intro _ _; simp
  | succ j ih =>
    intro x hx; have hjm : j < m := Nat.lt_of_succ_le hkm
    have heq : Set.EqOn (iteratedDerivWithin j (f + g) I)
        (fun y ↦ iteratedDerivWithin j f I y + iteratedDerivWithin j g I y) I :=
      fun y hy ↦ ih (Nat.le_of_lt hjm) y hy
    rw [iteratedDerivWithin_succ, iteratedDerivWithin_succ, iteratedDerivWithin_succ,
      derivWithin_congr heq (heq hx)]
    exact ((hf j hjm x hx).hasDerivWithinAt.add
      (hg j hjm x hx).hasDerivWithinAt).derivWithin (hU x hx)

/-- Additivity of `taylorPolyWithin` under `UniqueDiffOn` and `m`-times differentiability. -/
theorem taylorPolyWithin_add {I : Set ℝ} (hU : UniqueDiffOn ℝ I) {c : ℝ} (hc : c ∈ I)
    {f g : ℝ → ℝ} {m : ℕ}
    (hf : ∀ k < m, DifferentiableOn ℝ (iteratedDerivWithin k f I) I)
    (hg : ∀ k < m, DifferentiableOn ℝ (iteratedDerivWithin k g I) I) (x : ℝ) :
    taylorPolyWithin m (f + g) I c x =
      taylorPolyWithin m f I c x + taylorPolyWithin m g I c x := by
  simp only [taylorPolyWithin_def, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [iteratedDerivWithin_add_of_diff hU hf hg k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)) c hc]
  ring

/-- Additivity of `taylorRemWithin` under `UniqueDiffOn` and `m`-times differentiability. -/
theorem taylorRemWithin_add {I : Set ℝ} (hU : UniqueDiffOn ℝ I) {c : ℝ} (hc : c ∈ I)
    {f g : ℝ → ℝ} {m : ℕ}
    (hf : ∀ k < m, DifferentiableOn ℝ (iteratedDerivWithin k f I) I)
    (hg : ∀ k < m, DifferentiableOn ℝ (iteratedDerivWithin k g I) I) (x : ℝ) :
    taylorRemWithin m (f + g) I c x =
      taylorRemWithin m f I c x + taylorRemWithin m g I c x := by
  simp only [taylorRemWithin, Pi.add_apply, taylorPolyWithin_add hU hc hf hg x]; ring

/-- Subtractivity of `taylorRemWithin` under `UniqueDiffOn` and `m`-times differentiability. -/
theorem taylorRemWithin_sub {I : Set ℝ} (hU : UniqueDiffOn ℝ I) {c : ℝ} (hc : c ∈ I)
    {f g : ℝ → ℝ} {m : ℕ}
    (hf : ∀ k < m, DifferentiableOn ℝ (iteratedDerivWithin k f I) I)
    (hg : ∀ k < m, DifferentiableOn ℝ (iteratedDerivWithin k g I) I) (x : ℝ) :
    taylorRemWithin m (f - g) I c x =
      taylorRemWithin m f I c x - taylorRemWithin m g I c x := by
  have hg_neg : ∀ k < m, DifferentiableOn ℝ (iteratedDerivWithin k (-g) I) I :=
    fun k hk ↦ (hg k hk).neg.congr fun _ _ ↦ iteratedDerivWithin_neg g
  rw [sub_eq_add_neg, taylorRemWithin_add hU hc hf hg_neg x, taylorRemWithin_neg, sub_eq_add_neg]

/-- Differentiating `taylorPolyWithin (m + 1) f I c` gives
`taylorPolyWithin m (derivWithin f I) I c x`. -/
theorem hasDerivAt_taylorPolyWithin_succ (m : ℕ) (f : ℝ → ℝ) (I : Set ℝ) (c x : ℝ) :
    HasDerivAt (taylorPolyWithin (m + 1) f I c)
      (taylorPolyWithin m (derivWithin f I) I c x) x := by
  rw [taylorPolyWithin_eq_taylorWithinEval]
  exact (hasDerivAt_taylorWithinEval_succ f m).congr_of_eventuallyEq
    (Eventually.of_forall fun y ↦ taylorPolyWithin_eq_taylorWithinEval (m + 1) f I c y)

/-- Differentiating `taylorRemWithin (m + 1) f I c` within `I` gives
`taylorRemWithin m (derivWithin f I) I c x`. -/
theorem hasDerivWithinAt_taylorRemWithin_succ {I : Set ℝ} {f : ℝ → ℝ} {m : ℕ} {c x : ℝ}
    (hf : DifferentiableWithinAt ℝ f I x) :
    HasDerivWithinAt (taylorRemWithin (m + 1) f I c)
      (taylorRemWithin m (derivWithin f I) I c x) I x :=
  hf.hasDerivWithinAt.sub (hasDerivAt_taylorPolyWithin_succ m f I c x).hasDerivWithinAt

/-- At order `0`, `taylorRemWithin 0 f I c` has derivative `derivWithin f I x` within `I`. -/
theorem hasDerivWithinAt_taylorRemWithin_zero {I : Set ℝ} {f : ℝ → ℝ} {c x : ℝ}
    (hf : DifferentiableWithinAt ℝ f I x) :
    HasDerivWithinAt (taylorRemWithin 0 f I c) (derivWithin f I x) I x :=
  (hf.hasDerivWithinAt.sub_const (f c)).congr (fun y _ ↦ taylorRemWithin_zero f I c y)
    (taylorRemWithin_zero f I c x)

/-- On a set `I` with `UniqueDiffOn ℝ I`, if `f` is `k`-times differentiable on `I` and `k ≤ m`,
then `iteratedDerivWithin k (taylorRemWithin m f I c) I x =
taylorRemWithin (m - k) (iteratedDerivWithin k f I) I c x` for every `x ∈ I`. -/
theorem iteratedDerivWithin_taylorRemWithin_le {I : Set ℝ} (hU : UniqueDiffOn ℝ I)
    {f : ℝ → ℝ} {m k : ℕ} (hkm : k ≤ m)
    (hf : ∀ j < k, DifferentiableOn ℝ (iteratedDerivWithin j f I) I)
    (c : ℝ) {x : ℝ} (hx : x ∈ I) :
    iteratedDerivWithin k (taylorRemWithin m f I c) I x =
      taylorRemWithin (m - k) (iteratedDerivWithin k f I) I c x := by
  induction k generalizing f m x with
  | zero => simp
  | succ j ih =>
    obtain ⟨r, rfl⟩ : ∃ r, m = r + 1 := ⟨m - 1, by omega⟩
    have hf0 : DifferentiableOn ℝ f I := by simpa using hf 0 (Nat.succ_pos j)
    have hderiv_diff : ∀ i < j,
        DifferentiableOn ℝ (iteratedDerivWithin i (derivWithin f I) I) I := fun i hi ↦ by
      simpa [← iteratedDerivWithin_succ'] using hf (i + 1) (Nat.succ_lt_succ hi)
    have h1 : Set.EqOn (derivWithin (taylorRemWithin (r + 1) f I c) I)
        (taylorRemWithin r (derivWithin f I) I c) I := fun y hy ↦
      (hasDerivWithinAt_taylorRemWithin_succ (hf0 y hy)).derivWithin (hU y hy)
    rw [iteratedDerivWithin_succ', iteratedDerivWithin_congr h1 hx,
      ih (by omega) hderiv_diff hx, ← iteratedDerivWithin_succ',
      show r + 1 - (j + 1) = r - j by omega]

/-- On a set `I` with `UniqueDiffOn ℝ I`, if `f` is `(m + 1)`-times differentiable on `I`, then
`iteratedDerivWithin (m + 1) (taylorRemWithin m f I c) I x = iteratedDerivWithin (m + 1) f I x`
for every `x ∈ I`. -/
theorem iteratedDerivWithin_taylorRemWithin_succ {I : Set ℝ} (hU : UniqueDiffOn ℝ I)
    {f : ℝ → ℝ} {m : ℕ}
    (hf : ∀ j < m + 1, DifferentiableOn ℝ (iteratedDerivWithin j f I) I)
    (c : ℝ) {x : ℝ} (hx : x ∈ I) :
    iteratedDerivWithin (m + 1) (taylorRemWithin m f I c) I x =
      iteratedDerivWithin (m + 1) f I x := by
  have hle : Set.EqOn (iteratedDerivWithin m (taylorRemWithin m f I c) I)
      (taylorRemWithin 0 (iteratedDerivWithin m f I) I c) I := fun _ hy ↦ by
    simpa using iteratedDerivWithin_taylorRemWithin_le hU le_rfl
      (fun j hj ↦ hf j (Nat.lt_succ_of_lt hj)) c hy
  rw [iteratedDerivWithin_succ, derivWithin_congr hle (hle hx),
    (hasDerivWithinAt_taylorRemWithin_zero (c := c)
      (hf m (Nat.lt_succ_self m) x hx)).derivWithin (hU x hx), ← iteratedDerivWithin_succ]

/-- At the anchor `c ∈ I` (`UniqueDiffOn ℝ I`), all iterated derivatives of order `k ≤ m` of
`taylorRemWithin m f I c` vanish. -/
theorem iteratedDerivWithin_taylorRemWithin_self {I : Set ℝ} (hU : UniqueDiffOn ℝ I)
    {f : ℝ → ℝ} {m k : ℕ} (hkm : k ≤ m)
    (hf : ∀ j < k, DifferentiableOn ℝ (iteratedDerivWithin j f I) I)
    {c : ℝ} (hc : c ∈ I) :
    iteratedDerivWithin k (taylorRemWithin m f I c) I c = 0 := by
  rw [iteratedDerivWithin_taylorRemWithin_le hU hkm hf c hc, taylorRemWithin_self]

/-- **Integral Taylor remainder on `EReal` (`n = 1`)**: if `I ⊆ EReal` is order-connected, `c ∈ I`,
`f : EReal → ℝ` is continuous on `I` with derivative `f'` within `(↑) ⁻¹' I`, and `f'` is locally
integrable on `I`, then `f x - f c = erealIntervalIntegral f' c x` for all `x ∈ I`. -/
theorem sub_eq_erealIntervalIntegral_of_hasDerivWithinAt {I : Set EReal} (hI : I.OrdConnected)
    {c : EReal} (hc : c ∈ I) {f f' : EReal → ℝ} (hf_cont : ContinuousOn f I)
    (hf_deriv : ∀ t ∈ ((↑) : ℝ → EReal) ⁻¹' I,
      HasDerivWithinAt (fun s : ℝ ↦ f s) (f' t) (((↑) : ℝ → EReal) ⁻¹' I) t)
    (hf'_int : LocallyIntegrableOnEReal f' I) {x : EReal} (hx : x ∈ I) :
    f x - f c = erealIntervalIntegral f' c x :=
  (erealIntervalIntegral_eq_sub_of_hasDerivWithinAt hI hf_cont hf_deriv hf'_int hc hx).symm

private lemma sub_eq_integral_of_hasDerivWithinAt_convex {I : Set ℝ} (hI : Convex ℝ I)
    {c x : ℝ} (hc : c ∈ I) (hx : x ∈ I) {g g' : ℝ → ℝ}
    (hg_deriv : ∀ t ∈ I, HasDerivWithinAt g (g' t) I t)
    (hg'_int : LocallyIntegrableOn g' I) :
    g x - g c = ∫ t in c..x, g' t := by
  set IE := Real.toEReal '' I
  have hpre : ((↑) : ℝ → EReal) ⁻¹' IE = I :=
    Function.Injective.preimage_image EReal.coe_injective I
  let G : EReal → ℝ := fun z ↦ g z.toReal
  let G' : EReal → ℝ := fun z ↦ g' z.toReal
  have hG_cont : ContinuousOn G IE := by
    have hg_cont : ContinuousOn g I := fun t ht ↦ (hg_deriv t ht).continuousWithinAt
    refine hg_cont.comp (EReal.continuousOn_toReal.mono ?_) ?_
    · rintro _ ⟨t, _, rfl⟩; simp
    · rintro _ ⟨t, ht, rfl⟩; simpa using ht
  have hG_deriv : ∀ t ∈ ((↑) : ℝ → EReal) ⁻¹' IE,
      HasDerivWithinAt (fun s : ℝ ↦ G s) (G' t) (((↑) : ℝ → EReal) ⁻¹' IE) t := by
    rw [hpre]; intro t ht; simpa [G, G'] using hg_deriv t ht
  have hG'_int : LocallyIntegrableOnEReal G' IE :=
    (locallyIntegrableOnEReal_image_coe_iff hI.ordConnected).mpr hg'_int
  simpa [G, G', erealIntervalIntegral_coe_coe] using
    sub_eq_erealIntervalIntegral_of_hasDerivWithinAt
      (ordConnected_image_coe_real hI.ordConnected) (Set.mem_image_of_mem _ hc)
      hG_cont hG_deriv hG'_int (Set.mem_image_of_mem _ hx)

/-- **Integral Taylor remainder**: if `1 ≤ n`, `I ⊆ ℝ` is convex, `c ∈ I`, `f : ℝ → ℝ` is
`n`-times differentiable on `I`, and `iteratedDerivWithin n f I` is locally integrable on `I`, then
`taylorRemWithin (n - 1) f I c x = higherAntideriv n (iteratedDerivWithin n f I) c x` for every
`x ∈ I`. -/
theorem taylorRemWithin_eq_higherAntideriv {I : Set ℝ} (hI : Convex ℝ I) {c : ℝ} (hc : c ∈ I)
    {f : ℝ → ℝ} {n : ℕ} (hn : 1 ≤ n)
    (hf_diff : ∀ k < n, DifferentiableOn ℝ (iteratedDerivWithin k f I) I)
    (hf_int : LocallyIntegrableOn (iteratedDerivWithin n f I) I)
    {x : ℝ} (hx : x ∈ I) :
    taylorRemWithin (n - 1) f I c x = higherAntideriv n (iteratedDerivWithin n f I) c x := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  induction m generalizing f x with
  | zero =>
    simp only [zero_add, Nat.sub_self, taylorRemWithin_zero, higherAntideriv_one,
      iteratedDerivWithin_one]
    have hf0 : DifferentiableOn ℝ f I := by simpa using hf_diff 0 zero_lt_one
    exact sub_eq_integral_of_hasDerivWithinAt_convex hI hc hx
      (fun t ht ↦ (hf0 t ht).hasDerivWithinAt) (by simpa [iteratedDerivWithin_one] using hf_int)
  | succ k ih =>
    simp only [add_tsub_cancel_right]
    have hf0 : DifferentiableOn ℝ f I := by simpa using hf_diff 0 (Nat.succ_pos (k + 1))
    have hg_diff : ∀ j < k + 1,
        DifferentiableOn ℝ (iteratedDerivWithin j (derivWithin f I) I) I := fun j hj ↦ by
      simpa [← iteratedDerivWithin_succ'] using hf_diff (j + 1) (Nat.succ_lt_succ hj)
    have hih_eq : ∀ t ∈ I, taylorRemWithin k (derivWithin f I) I c t =
        higherAntideriv (k + 1) (iteratedDerivWithin (k + 2) f I) c t := fun t ht ↦ by
      simpa [← iteratedDerivWithin_succ'] using ih ht (Nat.succ_pos k) hg_diff
        (by simpa [← iteratedDerivWithin_succ'] using hf_int)
    have hR'_int :=
      (locallyIntegrableOn_higherAntideriv hI hc hf_int (Nat.succ_pos k)).congr
        (ae_restrict_of_forall_mem hI.ordConnected.measurableSet fun t ht ↦ (hih_eq t ht).symm)
    have hftc := sub_eq_integral_of_hasDerivWithinAt_convex hI hc hx
      (fun t ht ↦ hasDerivWithinAt_taylorRemWithin_succ (c := c) (m := k) (hf0 t ht)) hR'_int
    rw [taylorRemWithin_self, sub_zero] at hftc
    rw [hftc, intervalIntegral.integral_congr fun t ht ↦
      hih_eq t (hI.ordConnected.uIcc_subset hc hx ht)]
    exact integral_higherAntideriv hI hc hf_int (Nat.succ_pos k) hx

/-- **Darboux constant-sign property for nowhere-vanishing `n`-th derivatives**: if `1 ≤ n`,
`I ⊆ ℝ` is convex, `f` is `n`-times differentiable on `I`, and `iteratedDerivWithin n f I` never
vanishes on `I`, then either `0 < iteratedDerivWithin n f I x` for all `x ∈ I` or
`iteratedDerivWithin n f I x < 0` for all `x ∈ I`. -/
theorem iteratedDerivWithin_pos_or_neg_of_forall_ne_zero {I : Set ℝ} (hI : Convex ℝ I)
    {f : ℝ → ℝ} {n : ℕ} (hn : 1 ≤ n)
    (hf_diff : ∀ k < n, DifferentiableOn ℝ (iteratedDerivWithin k f I) I)
    (hf_ne : ∀ x ∈ I, iteratedDerivWithin n f I x ≠ 0) :
    (∀ x ∈ I, 0 < iteratedDerivWithin n f I x) ∨
      (∀ x ∈ I, iteratedDerivWithin n f I x < 0) := by
  by_cases hemp : I = ∅
  · subst hemp; exact Or.inl fun _ hx ↦ False.elim hx
  · obtain ⟨c, hc⟩ := Set.nonempty_iff_ne_empty.mpr hemp
    rcases I.eq_singleton_or_nontrivial hc with rfl | _
    · rcases lt_or_gt_of_ne (hf_ne c rfl) with hneg | hpos
      · exact Or.inr fun _ hx ↦ (Set.mem_singleton_iff.mp hx) ▸ hneg
      · exact Or.inl fun _ hx ↦ (Set.mem_singleton_iff.mp hx) ▸ hpos
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
      exact (hasDerivWithinAt_forall_lt_or_forall_gt_of_forall_ne hI (fun x hx ↦ by
        rw [iteratedDerivWithin_succ]
        exact (hf_diff m (Nat.lt_succ_self m) x hx).hasDerivWithinAt) hf_ne).symm

/-- **Automatic local integrability of nowhere-vanishing `n`-th derivatives**: if `1 ≤ n`, `I ⊆ ℝ`
is convex, `f` is `n`-times differentiable on `I`, and `iteratedDerivWithin n f I` never vanishes
on `I`, then `iteratedDerivWithin n f I` is locally integrable on `I` without assuming continuity of
the `n`-th derivative. -/
theorem locallyIntegrableOn_iteratedDerivWithin_of_forall_ne_zero {I : Set ℝ} (hI : Convex ℝ I)
    {f : ℝ → ℝ} {n : ℕ} (hn : 1 ≤ n)
    (hf_diff : ∀ k < n, DifferentiableOn ℝ (iteratedDerivWithin k f I) I)
    (hf_ne : ∀ x ∈ I, iteratedDerivWithin n f I x ≠ 0) :
    LocallyIntegrableOn (iteratedDerivWithin n f I) I := by
  refine (locallyIntegrableOn_iff_Icc hI).mpr fun a b ha hb hab ↦ ?_
  rcases eq_or_lt_of_le hab with rfl | _
  · rw [Set.Icc_self]; exact integrableOn_singleton (by simp) (by simp)
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    have hsub : Set.Icc a b ⊆ I := hI.ordConnected.out ha hb
    have hcont := (hf_diff m (Nat.lt_succ_self m)).continuousOn.mono hsub
    have hderiv_at : ∀ x ∈ Set.Ioo a b,
        HasDerivAt (iteratedDerivWithin m f I) (iteratedDerivWithin (m + 1) f I x) x :=
      fun x hx ↦ by
        rw [iteratedDerivWithin_succ]
        exact ((hf_diff m (Nat.lt_succ_self m) x
          (hsub (Set.Ioo_subset_Icc_self hx))).hasDerivWithinAt).hasDerivAt
          (Filter.mem_of_superset (Ioo_mem_nhds hx.1 hx.2) (Set.Ioo_subset_Icc_self.trans hsub))
    rw [integrableOn_Icc_iff_integrableOn_Ioc]
    rcases iteratedDerivWithin_pos_or_neg_of_forall_ne_zero hI (Nat.succ_pos m) hf_diff hf_ne
      with hpos | hneg
    · exact intervalIntegral.integrableOn_deriv_of_nonneg hcont hderiv_at
        fun x hx ↦ (hpos x (hsub (Set.Ioo_subset_Icc_self hx))).le
    · exact integrableOn_neg_iff.mp <|
        intervalIntegral.integrableOn_deriv_of_nonneg hcont.neg (fun x hx ↦ (hderiv_at x hx).neg)
          (fun x hx ↦ neg_nonneg.mpr (hneg x (hsub (Set.Ioo_subset_Icc_self hx))).le)

private lemma integrableOn_Ici_of_deriv_nonneg_ereal {I : Set EReal} (hI : I.OrdConnected)
    {F F' : EReal → ℝ} (hFc : ContinuousOn F I)
    (hFd : ∀ t ∈ ((↑) : ℝ → EReal) ⁻¹' I,
      HasDerivWithinAt (fun s : ℝ ↦ F s) (F' t) (((↑) : ℝ → EReal) ⁻¹' I) t)
    {a : ℝ} (haI : (a : EReal) ∈ I) (htopI : (⊤ : EReal) ∈ I)
    (hpos : ∀ t : ℝ, a ≤ t → 0 ≤ F' t) :
    IntegrableOn (fun t : ℝ ↦ F' t) (Set.Ici a) := by
  have hsub : Set.Ici a ⊆ ((↑) : ℝ → EReal) ⁻¹' I := fun t ht ↦
    hI.out haI htopI ⟨EReal.coe_le_coe_iff.mpr ht, le_top⟩
  have hcont_a : ContinuousWithinAt (fun s : ℝ ↦ F s) (Set.Ici a) a :=
    ((hFc.comp continuous_coe_real_ereal.continuousOn fun _ ht ↦ ht).mono hsub) a self_mem_Ici
  have htend : Tendsto Real.toEReal atTop (𝓝[I] (⊤ : EReal)) :=
    tendsto_nhdsWithin_iff.mpr ⟨EReal.tendsto_coe_atTop,
      (eventually_ge_atTop a).mono fun _ ht ↦ hsub ht⟩
  rw [integrableOn_Ici_iff_integrableOn_Ioi]
  exact integrableOn_Ioi_deriv_of_nonneg hcont_a
    (fun x hx ↦ (hFd x (hsub hx.out.le)).hasDerivAt
      (Filter.mem_of_superset (Ioi_mem_nhds hx) (Set.Ioi_subset_Ici_self.trans hsub)))
    (fun x hx ↦ hpos x hx.out.le) ((hFc ⊤ htopI).tendsto.comp htend)

private lemma integrableOn_Iic_of_deriv_nonneg_ereal {I : Set EReal} (hI : I.OrdConnected)
    {F F' : EReal → ℝ} (hFc : ContinuousOn F I)
    (hFd : ∀ t ∈ ((↑) : ℝ → EReal) ⁻¹' I,
      HasDerivWithinAt (fun s : ℝ ↦ F s) (F' t) (((↑) : ℝ → EReal) ⁻¹' I) t)
    {b : ℝ} (hbotI : (⊥ : EReal) ∈ I) (hbI : (b : EReal) ∈ I)
    (hpos : ∀ t : ℝ, t ≤ b → 0 ≤ F' t) :
    IntegrableOn (fun t : ℝ ↦ F' t) (Set.Iic b) := by
  have hsub : Set.Iic b ⊆ ((↑) : ℝ → EReal) ⁻¹' I := fun t ht ↦
    hI.out hbotI hbI ⟨bot_le, EReal.coe_le_coe_iff.mpr ht⟩
  let G : ℝ → ℝ := fun u ↦ -F ((-u : ℝ) : EReal)
  let G' : ℝ → ℝ := fun u ↦ F' ((-u : ℝ) : EReal)
  have hcont_G : ContinuousWithinAt G (Set.Ici (-b)) (-b) :=
    ((((hFc.comp continuous_coe_real_ereal.continuousOn fun _ ht ↦ ht).mono hsub).comp
      continuous_neg.continuousOn fun _ hu ↦ by simp only [Set.mem_Iic]; linarith [hu.out]).neg)
      (-b) self_mem_Ici
  have hd_G : ∀ u ∈ Set.Ioi (-b), HasDerivAt G (G' u) u := fun u hu ↦ by
    have hnu : -u < b := by linarith [hu.out]
    exact (((hFd (-u) (hsub hnu.le)).hasDerivAt
      (Filter.mem_of_superset (Iio_mem_nhds hnu) (Set.Iio_subset_Iic_self.trans hsub))).scomp u
        (hasDerivAt_neg u)).neg.congr_deriv (by simp [G'])
  have htend : Tendsto Real.toEReal atBot (𝓝[I] (⊥ : EReal)) :=
    tendsto_nhdsWithin_iff.mpr ⟨EReal.tendsto_coe_atBot,
      (eventually_le_atBot b).mono fun _ ht ↦ hsub ht⟩
  have hIci_G : IntegrableOn G' (Set.Ici (-b)) := by
    rw [integrableOn_Ici_iff_integrableOn_Ioi]
    exact integrableOn_Ioi_deriv_of_nonneg hcont_G hd_G
      (fun u hu ↦ hpos (-u) (by linarith [hu.out]))
      ((((hFc ⊥ hbotI).tendsto.comp htend).comp tendsto_neg_atTop_atBot).neg)
  have hmp := (Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
    (Homeomorph.neg ℝ).measurableEmbedding (f := fun t : ℝ ↦ F' t) (s := Set.Iic b)
  have hpre_neg : (fun u : ℝ ↦ -u) ⁻¹' Set.Iic b = Set.Ici (-b) := by
    ext u; simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_Ici]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  exact hmp.mp (hpre_neg.symm ▸ hIci_G)

/-- **Automatic local integrability on `EReal` (`n = 1`)**: if `I ⊆ EReal` is order-connected,
`f : EReal → ℝ` is continuous on `I` with nowhere-vanishing derivative `f'` within `(↑) ⁻¹' I`,
then `f'` (extended arbitrarily to `EReal`) is `LocallyIntegrableOnEReal` on `I`. -/
theorem locallyIntegrableOnEReal_of_hasDerivWithinAt_forall_ne_zero {I : Set EReal}
    (hI : I.OrdConnected) {f f' : EReal → ℝ} (hf_cont : ContinuousOn f I)
    (hf_deriv : ∀ t ∈ ((↑) : ℝ → EReal) ⁻¹' I,
      HasDerivWithinAt (fun s : ℝ ↦ f s) (f' t) (((↑) : ℝ → EReal) ⁻¹' I) t)
    (hf'_ne : ∀ t ∈ ((↑) : ℝ → EReal) ⁻¹' I, f' t ≠ 0) :
    LocallyIntegrableOnEReal f' I := by
  set J := ((↑) : ℝ → EReal) ⁻¹' I
  have hJ_ord : J.OrdConnected := hI.preimage_mono EReal.coe_strictMono.monotone
  have hpos_case : ∀ {F F' : EReal → ℝ}, ContinuousOn F I →
      (∀ t ∈ J, HasDerivWithinAt (fun s : ℝ ↦ F s) (F' t) J t) →
      (∀ t ∈ J, 0 < F' t) → LocallyIntegrableOnEReal F' I := by
    intro F F' hFc hFd hFpos
    have hfin : ∀ {u v : ℝ}, (u : EReal) ∈ I → (v : EReal) ∈ I → u ≤ v →
        IntegrableOn (fun t : ℝ ↦ F' t) (Set.Icc u v) := fun {u v} huI hvI huv ↦ by
      rcases eq_or_lt_of_le huv with rfl | _
      · rw [Set.Icc_self]; exact integrableOn_singleton (by simp) (by simp)
      · have hsub : Set.Icc u v ⊆ J := hJ_ord.out huI hvI
        rw [integrableOn_Icc_iff_integrableOn_Ioc]
        exact intervalIntegral.integrableOn_deriv_of_nonneg
          ((hFc.comp continuous_coe_real_ereal.continuousOn fun _ ht ↦ ht).mono hsub)
          (fun x hx ↦ (hFd x (hsub (Set.Ioo_subset_Icc_self hx))).hasDerivAt
            (Filter.mem_of_superset (Ioo_mem_nhds hx.1 hx.2) (Set.Ioo_subset_Icc_self.trans hsub)))
          fun x hx ↦ (hFpos x (hsub (Set.Ioo_subset_Icc_self hx))).le
    have htop : ∀ {a : ℝ}, (a : EReal) ∈ I → (⊤ : EReal) ∈ I →
        IntegrableOn (fun t : ℝ ↦ F' t) (Set.Ici a) := fun haI htopI ↦
      integrableOn_Ici_of_deriv_nonneg_ereal hI hFc hFd haI htopI
        fun t ht ↦ (hFpos t (hI.out haI htopI ⟨EReal.coe_le_coe_iff.mpr ht, le_top⟩)).le
    have hbot : ∀ {b : ℝ}, (⊥ : EReal) ∈ I → (b : EReal) ∈ I →
        IntegrableOn (fun t : ℝ ↦ F' t) (Set.Iic b) := fun hbotI hbI ↦
      integrableOn_Iic_of_deriv_nonneg_ereal hI hFc hFd hbotI hbI
        fun t ht ↦ (hFpos t (hI.out hbotI hbI ⟨bot_le, EReal.coe_le_coe_iff.mpr ht⟩)).le
    rw [locallyIntegrableOnEReal_iff]; intro a b ha hb hab
    rcases eq_or_lt_of_le hab with rfl | hlt
    · induction a with
      | bot => rw [show ((↑) : ℝ → EReal) ⁻¹' Set.Icc (⊥ : EReal) ⊥ = ∅ by ext; simp]; simp
      | top => rw [show ((↑) : ℝ → EReal) ⁻¹' Set.Icc (⊤ : EReal) ⊤ = ∅ by ext; simp]; simp
      | coe r =>
        rw [show ((↑) : ℝ → EReal) ⁻¹' Set.Icc (r : EReal) r = Set.Icc r r by ext; simp]
        exact hfin ha ha le_rfl
    · induction a with
      | top => exact absurd hlt (not_lt_of_ge le_top)
      | coe u =>
        induction b with
        | bot => exact absurd hlt (not_lt_of_ge bot_le)
        | coe v =>
          rw [show ((↑) : ℝ → EReal) ⁻¹' Set.Icc (u : EReal) v = Set.Icc u v by ext; simp]
          exact hfin ha hb (EReal.coe_le_coe_iff.mp hlt.le)
        | top =>
          rw [show ((↑) : ℝ → EReal) ⁻¹' Set.Icc (u : EReal) ⊤ = Set.Ici u by ext; simp]
          exact htop ha hb
      | bot =>
        induction b with
        | bot => exact absurd hlt (lt_irrefl _)
        | coe v =>
          rw [show ((↑) : ℝ → EReal) ⁻¹' Set.Icc (⊥ : EReal) v = Set.Iic v by ext; simp]
          exact hbot ha hb
        | top =>
          have h0I : ((0 : ℝ) : EReal) ∈ I := hI.out ha hb ⟨bot_le, le_top⟩
          rw [show ((↑) : ℝ → EReal) ⁻¹' Set.Icc (⊥ : EReal) ⊤ =
            Set.Iic (0 : ℝ) ∪ Set.Ici (0 : ℝ) by ext; simp]
          exact (hbot ha h0I).union (htop h0I hb)
  rcases lhopital_deriv_neg_or_pos_ereal hI (fun x hx ↦ hf_deriv x hx) (fun x hx ↦ hf'_ne x hx)
    with hneg | hpos
  · rw [← locallyIntegrableOnEReal_neg_iff]
    exact hpos_case hf_cont.neg (fun t ht ↦ (hf_deriv t ht).neg)
      (fun t ht ↦ neg_pos.mpr (hneg t ht))
  · exact hpos_case hf_cont hf_deriv hpos

/-- **Integral Taylor remainder under nowhere-vanishing `n`-th derivative**: if `1 ≤ n`, `I ⊆ ℝ` is
convex, `c ∈ I`, `f` is `n`-times differentiable on `I`, and `iteratedDerivWithin n f I` never
vanishes on `I`, then `taylorRemWithin (n - 1) f I c x =
higherAntideriv n (iteratedDerivWithin n f I) c x` for every `x ∈ I`. -/
theorem taylorRemWithin_eq_higherAntideriv_of_forall_ne_zero {I : Set ℝ} (hI : Convex ℝ I)
    {c : ℝ} (hc : c ∈ I) {f : ℝ → ℝ} {n : ℕ} (hn : 1 ≤ n)
    (hf_diff : ∀ k < n, DifferentiableOn ℝ (iteratedDerivWithin k f I) I)
    (hf_ne : ∀ x ∈ I, iteratedDerivWithin n f I x ≠ 0)
    {x : ℝ} (hx : x ∈ I) :
    taylorRemWithin (n - 1) f I c x = higherAntideriv n (iteratedDerivWithin n f I) c x :=
  taylorRemWithin_eq_higherAntideriv hI hc hn hf_diff
    (locallyIntegrableOn_iteratedDerivWithin_of_forall_ne_zero hI hn hf_diff hf_ne) hx

end TaylorRemainder

end PaperLib.MonotoneFraction

/-! ### 4. Zero-locus characterizations of higher-order antiderivatives and Taylor remainders -/

section ZeroLocus

namespace PaperLib.MeasureTheory

open _root_.MeasureTheory

/-- If `f` is locally integrable on a convex set `I ⊆ ℝ` and almost everywhere strictly positive on
`I`, then for `1 ≤ n`, `c ∈ I`, and `x ∈ I \ {c}`,
`0 < (Real.sign (x - c)) ^ n * higherAntideriv n f c x`. -/
theorem sign_pow_mul_higherAntideriv_pos_of_ae_pos {I : Set ℝ} (hI : Convex ℝ I)
    {c : ℝ} (hc : c ∈ I) {f : ℝ → ℝ} (hf_int : LocallyIntegrableOn f I)
    (hf_pos : ∀ᵐ t ∂volume.restrict I, 0 < f t) {n : ℕ} (hn : 1 ≤ n)
    {x : ℝ} (hx : x ∈ I \ {c}) :
    0 < (Real.sign (x - c)) ^ n * higherAntideriv n f c x := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hfac_pos : 0 < ((m.factorial : ℝ)⁻¹) :=
    inv_pos.mpr (Nat.cast_pos.mpr (Nat.factorial_pos m))
  have hae_all : ∀ᵐ t ∂volume, t ∈ I → 0 < f t :=
    (ae_restrict_iff' hI.ordConnected.measurableSet).mp hf_pos
  have hpos_Ioo : ∀ {a b : ℝ} {ψ : ℝ → ℝ}, a < b → IntegrableOn ψ (Set.Ioo a b) →
      (∀ᵐ t ∂volume.restrict (Set.Ioo a b), 0 < ψ t) → 0 < ∫ t in Set.Ioo a b, ψ t := by
    intro a b ψ hab hψ_int hψ_pos
    have hpre : ((↑) : ℝ → EReal) ⁻¹' Set.Ioo (a : EReal) (b : EReal) = Set.Ioo a b := by
      ext t; simp
    simpa [hpre] using setIntegral_preimage_Ioo_pos (g := fun z : EReal ↦ ψ z.toReal)
      (EReal.coe_lt_coe_iff.mpr hab) (by simpa [hpre] using hψ_int) (by simpa [hpre] using hψ_pos)
  simp only [higherAntideriv_def, add_tsub_cancel_right]
  rcases lt_or_gt_of_ne hx.2 with hlt | hgt
  · rw [Real.sign_of_neg (sub_neg.mpr hlt), intervalIntegral.integral_of_ge hlt.le,
      integral_Ioc_eq_integral_Ioo]
    have hcongr : (∫ t in Set.Ioo x c, f t * (x - t) ^ m) =
        (-1 : ℝ) ^ m * ∫ t in Set.Ioo x c, f t * (t - x) ^ m := by
      simp_rw [show ∀ t : ℝ, f t * (x - t) ^ m = (-1 : ℝ) ^ m * (f t * (t - x) ^ m) from fun t ↦ by
        rw [show (x - t) ^ m = (-1 : ℝ) ^ m * (t - x) ^ m by rw [← mul_pow]; congr 1; ring]; ring,
        integral_const_mul]
    have hsq : (-1 : ℝ) ^ m * (-1 : ℝ) ^ m = 1 := by rw [← mul_pow]; norm_num
    rw [hcongr, show (-1 : ℝ) ^ (m + 1) * (((m.factorial : ℝ)⁻¹) *
        -((-1 : ℝ) ^ m * ∫ t in Set.Ioo x c, f t * (t - x) ^ m)) =
        ((-1 : ℝ) ^ m * (-1 : ℝ) ^ m) *
          (((m.factorial : ℝ)⁻¹) * ∫ t in Set.Ioo x c, f t * (t - x) ^ m) by
      rw [pow_succ]; ring, hsq, one_mul]
    refine mul_pos hfac_pos (hpos_Ioo hlt ?_ ?_)
    · have hf_xc := hf_int.integrableOn_compact_subset (hI.ordConnected.out hx.1 hc) isCompact_Icc
      have hcont : ContinuousOn (fun t : ℝ ↦ (t - x) ^ m) (Set.Icc x c) := by fun_prop
      exact (by simpa [mul_comm] using hf_xc.continuousOn_mul hcont isCompact_Icc :
        IntegrableOn _ (Set.Icc x c)).mono_set Set.Ioo_subset_Icc_self
    · rw [ae_restrict_iff' measurableSet_Ioo]; filter_upwards [hae_all] with t ht ht_mem
      exact mul_pos (ht (hI.ordConnected.out hx.1 hc (Set.Ioo_subset_Icc_self ht_mem)))
        (pow_pos (sub_pos.mpr ht_mem.1) m)
  · rw [Real.sign_of_pos (sub_pos.mpr hgt), one_pow, one_mul,
      intervalIntegral.integral_of_le hgt.le, integral_Ioc_eq_integral_Ioo]
    refine mul_pos hfac_pos (hpos_Ioo hgt ?_ ?_)
    · have hf_cx := hf_int.integrableOn_compact_subset (hI.ordConnected.out hc hx.1) isCompact_Icc
      have hcont : ContinuousOn (fun t : ℝ ↦ (x - t) ^ m) (Set.Icc c x) := by fun_prop
      exact (by simpa [mul_comm] using hf_cx.continuousOn_mul hcont isCompact_Icc :
        IntegrableOn _ (Set.Icc c x)).mono_set Set.Ioo_subset_Icc_self
    · rw [ae_restrict_iff' measurableSet_Ioo]; filter_upwards [hae_all] with t ht ht_mem
      exact mul_pos (ht (hI.ordConnected.out hc hx.1 (Set.Ioo_subset_Icc_self ht_mem)))
        (pow_pos (sub_pos.mpr ht_mem.2) m)

/-- If `f` is locally integrable with almost-everywhere constant strict sign on a convex set
`I ⊆ ℝ`, then for `1 ≤ n`, `c ∈ I`, and `x ∈ I \ {c}`, `higherAntideriv n f c x ≠ 0`. -/
theorem higherAntideriv_ne_zero {I : Set ℝ} (hI : Convex ℝ I) {c : ℝ} (hc : c ∈ I)
    {f : ℝ → ℝ} (hf_int : LocallyIntegrableOn f I)
    (hf_sign : (∀ᵐ t ∂volume.restrict I, 0 < f t) ∨ (∀ᵐ t ∂volume.restrict I, f t < 0))
    {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx : x ∈ I \ {c}) :
    higherAntideriv n f c x ≠ 0 := by
  rcases hf_sign with hpos | hneg
  · exact fun h0 ↦ lt_irrefl 0 (by
      simpa [h0] using sign_pow_mul_higherAntideriv_pos_of_ae_pos hI hc hf_int hpos hn hx)
  · rw [← neg_ne_zero, ← higherAntideriv_neg]
    exact fun h0 ↦ lt_irrefl 0 (by
      simpa [h0] using sign_pow_mul_higherAntideriv_pos_of_ae_pos hI hc hf_int.neg
        (hneg.mono fun _ ht ↦ neg_pos.mpr ht) hn hx)

/-- **Zero-locus characterization of `higherAntideriv`**: under almost-everywhere constant strict
sign on a convex set `I ⊆ ℝ`, `higherAntideriv n f c x = 0 ↔ x = c` for every `x ∈ I` (`1 ≤ n`). -/
theorem higherAntideriv_eq_zero_iff {I : Set ℝ} (hI : Convex ℝ I) {c : ℝ}
    (hc : c ∈ I) {f : ℝ → ℝ} (hf_int : LocallyIntegrableOn f I)
    (hf_sign : (∀ᵐ t ∂volume.restrict I, 0 < f t) ∨ (∀ᵐ t ∂volume.restrict I, f t < 0))
    {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx : x ∈ I) :
    higherAntideriv n f c x = 0 ↔ x = c :=
  ⟨fun h0 ↦ by_contra fun hne ↦ higherAntideriv_ne_zero hI hc hf_int hf_sign hn ⟨hx, hne⟩ h0,
    fun hxc ↦ hxc ▸ higherAntideriv_self n f c⟩

end PaperLib.MeasureTheory

namespace PaperLib.MonotoneFraction

open _root_.MeasureTheory
open PaperLib PaperLib.MeasureTheory PaperLib.EReal

/-- **Zero-locus characterization of `iteratedDerivWithin k (taylorRemWithin (n - 1) f I c) I` via
iterated Rolle's theorem**: if `1 ≤ n`, `k < n`, `I ⊆ ℝ` is convex, `c ∈ I`, `f` is `n`-times
differentiable on `I`, and `iteratedDerivWithin n f I` never vanishes on `I`, then for every
`x ∈ I`, `iteratedDerivWithin k (taylorRemWithin (n - 1) f I c) I x = 0 ↔ x = c`. -/
theorem iteratedDerivWithin_taylorRemWithin_eq_zero_iff {I : Set ℝ} (hI : Convex ℝ I)
    {c : ℝ} (hc : c ∈ I) {f : ℝ → ℝ} {n k : ℕ} (hkn : k < n)
    (hf_diff : ∀ j < n, DifferentiableOn ℝ (iteratedDerivWithin j f I) I)
    (hf_ne : ∀ x ∈ I, iteratedDerivWithin n f I x ≠ 0)
    {x : ℝ} (hx : x ∈ I) :
    iteratedDerivWithin k (taylorRemWithin (n - 1) f I c) I x = 0 ↔ x = c := by
  rcases I.eq_singleton_or_nontrivial hc with rfl | hnt
  · rw [Set.mem_singleton_iff.mp hx]; refine ⟨fun _ ↦ rfl, fun _ ↦ ?_⟩
    rcases eq_or_ne k 0 with rfl | hk0
    · simp
    · have hnot_acc : ¬ AccPt c (𝓟 ({c} : Set ℝ)) := by rw [accPt_iff_frequently]; simp
      obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk0
      simp [iteratedDerivWithin_succ, derivWithin_zero_of_not_accPt hnot_acc]
  · have hU := uniqueDiffOn_convex hI (hI.nontrivial_iff_nonempty_interior.mp hnt)
    have hself := iteratedDerivWithin_taylorRemWithin_self hU (m := n - 1) (k := k) (by omega)
      (fun j hj ↦ hf_diff j (lt_of_lt_of_le hj hkn.le)) hc
    refine ⟨fun hzero ↦ by_contra fun hxc ↦ ?_, fun hxc ↦ hxc ▸ hself⟩
    have hstep : ∀ (d r : ℕ), n - (k + r) = d → k + r ≤ n → ∀ z ∈ I, z ≠ c →
        iteratedDerivWithin (k + r) (taylorRemWithin (n - 1) f I c) I z = 0 → False := by
      intro d; induction d with
      | zero =>
        intro r hrem hr z hzI _ hz0
        have heq_n : k + r = n := by omega
        have hrem_n := iteratedDerivWithin_taylorRemWithin_succ hU
          (m := n - 1) (by rwa [show n - 1 + 1 = n by omega]) c hzI
        rw [show n - 1 + 1 = n by omega] at hrem_n; rw [heq_n, hrem_n] at hz0
        exact hf_ne z hzI hz0
      | succ d ih =>
        intro r hrem hr z hzI hzc hz0
        have hkr_lt : k + r < n := by omega
        let g := iteratedDerivWithin (k + r) (taylorRemWithin (n - 1) f I c) I
        have hgc : g c = 0 := iteratedDerivWithin_taylorRemWithin_self hU (by omega)
          (fun j hj ↦ hf_diff j (by omega)) hc
        have hg_diff_I : DifferentiableOn ℝ g I := by
          refine DifferentiableOn.congr (f := taylorRemWithin (n - 1 - (k + r))
              (iteratedDerivWithin (k + r) f I) I c) (fun y hy ↦ ?_)
            fun y hy ↦ iteratedDerivWithin_taylorRemWithin_le hU (by omega)
              (fun j hj ↦ hf_diff j (by omega)) c hy
          rcases eq_or_ne (n - 1 - (k + r)) 0 with h0 | hpos
          · rw [h0]; exact (hasDerivWithinAt_taylorRemWithin_zero
              (hf_diff (k + r) hkr_lt y hy)).differentiableWithinAt
          · obtain ⟨q, hq⟩ := Nat.exists_eq_succ_of_ne_zero hpos
            rw [hq]; exact (hasDerivWithinAt_taylorRemWithin_succ
              (hf_diff (k + r) hkr_lt y hy)).differentiableWithinAt
        have hsub : Set.Icc (min c z) (max c z) ⊆ I := hI.ordConnected.uIcc_subset hc hzI
        have hgab : g (min c z) = g (max c z) := by
          rcases le_total c z with hcz | hzc_le
          · rw [min_eq_left hcz, max_eq_right hcz, hgc]; exact hz0.symm
          · rw [min_eq_right hzc_le, max_eq_left hzc_le, hgc]; exact hz0
        have hg_deriv : ∀ t ∈ Set.Ioo (min c z) (max c z),
            HasDerivAt g (iteratedDerivWithin (k + (r + 1)) (taylorRemWithin (n - 1) f I c) I t)
              t := fun t ht ↦ by
          have hd := (hg_diff_I t (hsub (Set.Ioo_subset_Icc_self ht))).hasDerivWithinAt
          rw [show derivWithin g I t =
            iteratedDerivWithin (k + (r + 1)) (taylorRemWithin (n - 1) f I c) I t by
            rw [show k + (r + 1) = (k + r) + 1 by omega, iteratedDerivWithin_succ]] at hd
          exact hd.hasDerivAt
            (Filter.mem_of_superset (Ioo_mem_nhds ht.1 ht.2) (Set.Ioo_subset_Icc_self.trans hsub))
        obtain ⟨ξ, hξ_mem, hξ_zero⟩ := exists_hasDerivAt_eq_zero (min_lt_max.mpr (Ne.symm hzc))
          (hg_diff_I.continuousOn.mono hsub) hgab hg_deriv
        have hξ_ne_c : ξ ≠ c := by
          rcases lt_or_gt_of_ne hzc with hlt | hgt
          · exact (max_eq_left hlt.le ▸ hξ_mem.2).ne
          · exact (min_eq_left hgt.le ▸ hξ_mem.1).ne'
        exact ih (r + 1) (by omega) (by omega) ξ (hsub (Set.Ioo_subset_Icc_self hξ_mem))
          hξ_ne_c hξ_zero
    exact hstep (n - k) 0 (by omega) (by omega) x hx hxc (by simpa using hzero)

/-- Nonvanishing of `iteratedDerivWithin k (taylorRemWithin (n - 1) f I c) I` on `I \ {c}` when
`iteratedDerivWithin n f I` never vanishes on `I`. -/
theorem iteratedDerivWithin_taylorRemWithin_ne_zero {I : Set ℝ} (hI : Convex ℝ I)
    {c : ℝ} (hc : c ∈ I) {f : ℝ → ℝ} {n k : ℕ} (hkn : k < n)
    (hf_diff : ∀ j < n, DifferentiableOn ℝ (iteratedDerivWithin j f I) I)
    (hf_ne : ∀ x ∈ I, iteratedDerivWithin n f I x ≠ 0)
    {x : ℝ} (hx : x ∈ I \ {c}) :
    iteratedDerivWithin k (taylorRemWithin (n - 1) f I c) I x ≠ 0 :=
  fun h0 ↦ hx.2 ((iteratedDerivWithin_taylorRemWithin_eq_zero_iff hI hc hkn hf_diff hf_ne
    hx.1).mp h0)

/-- **Zero-locus characterization of `taylorRemWithin (n - 1) f I c`**: when `1 ≤ n` and
`iteratedDerivWithin n f I` never vanishes on convex `I`, `taylorRemWithin (n - 1) f I c x = 0 ↔
x = c` for every `x ∈ I`. -/
theorem taylorRemWithin_eq_zero_iff {I : Set ℝ} (hI : Convex ℝ I) {c : ℝ} (hc : c ∈ I)
    {f : ℝ → ℝ} {n : ℕ} (hn : 1 ≤ n)
    (hf_diff : ∀ j < n, DifferentiableOn ℝ (iteratedDerivWithin j f I) I)
    (hf_ne : ∀ x ∈ I, iteratedDerivWithin n f I x ≠ 0)
    {x : ℝ} (hx : x ∈ I) :
    taylorRemWithin (n - 1) f I c x = 0 ↔ x = c := by
  simpa using iteratedDerivWithin_taylorRemWithin_eq_zero_iff hI hc (k := 0) hn hf_diff hf_ne hx

/-- Nonvanishing of `taylorRemWithin (n - 1) f I c` away from `c` when `iteratedDerivWithin n f I`
never vanishes on convex `I`. -/
theorem taylorRemWithin_ne_zero {I : Set ℝ} (hI : Convex ℝ I) {c : ℝ} (hc : c ∈ I)
    {f : ℝ → ℝ} {n : ℕ} (hn : 1 ≤ n)
    (hf_diff : ∀ j < n, DifferentiableOn ℝ (iteratedDerivWithin j f I) I)
    (hf_ne : ∀ x ∈ I, iteratedDerivWithin n f I x ≠ 0)
    {x : ℝ} (hx : x ∈ I \ {c}) :
    taylorRemWithin (n - 1) f I c x ≠ 0 :=
  fun h0 ↦ hx.2 ((taylorRemWithin_eq_zero_iff hI hc hn hf_diff hf_ne hx.1).mp h0)

/-- **Zero-locus characterization on `EReal` (`n = 1`)**: if `I ⊆ EReal` is order-connected,
`c ∈ I`, `f : EReal → ℝ` is continuous on `I` with nowhere-vanishing derivative `f'` within
`(↑) ⁻¹' I`, then `f x - f c = 0 ↔ x = c` for every `x ∈ I`. -/
theorem lhopital_sub_eq_zero_iff_ereal {I : Set EReal} (hI : I.OrdConnected) {c : EReal}
    (hc : c ∈ I) {f : EReal → ℝ} {f' : ℝ → ℝ} (hf_cont : ContinuousOn f I)
    (hf' : ∀ x ∈ ((↑) : ℝ → EReal) ⁻¹' I,
      HasDerivWithinAt (fun t : ℝ ↦ f t) (f' x) (((↑) : ℝ → EReal) ⁻¹' I) x)
    (hf'_ne : ∀ x ∈ ((↑) : ℝ → EReal) ⁻¹' I, f' x ≠ 0)
    {x : EReal} (hx : x ∈ I) :
    f x - f c = 0 ↔ x = c :=
  ⟨fun h0 ↦ by_contra fun hxc ↦ lhopital_sub_ne_zero_ereal hI hc hf_cont hf' hf'_ne ⟨hx, hxc⟩ h0,
    fun hxc ↦ by simp [hxc]⟩

end PaperLib.MonotoneFraction

end ZeroLocus
