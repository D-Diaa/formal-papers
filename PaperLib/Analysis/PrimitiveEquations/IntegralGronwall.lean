module

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Variable-Coefficient Integral Grönwall, Escape-Time, and Barrier Bootstrap Bounds

This module provides purely integral comparison inequalities for nonnegative functions on `[0, T]`
with general $L^1$ coefficients:

* `TauCeti.PDE.gronwall_integral_with_dissipation`: variable-coefficient integral Grönwall with
  dissipation for arbitrary nonnegative $L^1(0, T)$ coefficients $a, b, d$.
* `TauCeti.PDE.quadratic_escape_bound`: first-exit-time local bound for quadratic nonlinearities.
* `TauCeti.PDE.liTiti_barrier_bootstrap`: small-data barrier bootstrap for the Li–Titi $H^2$
  velocity difference inequality.
-/

@[expose] public section

noncomputable section

namespace TauCeti.PDE

open Filter MeasureTheory Metric Set Topology
open scoped BigOperators ENNReal

section GronwallAndBootstrap

private lemma continuousOn_primitive_Ioo {a : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (ha : IntegrableOn a (Ioo 0 t) volume) :
    ContinuousOn (fun r ↦ ∫ s in Ioo 0 r, a s) (Icc 0 t) := by
  have hpr := intervalIntegral.continuousOn_primitive_interval (μ := volume)
    (by rw [uIcc_of_le ht]; exact ha.congr_set_ae Ioo_ae_eq_Icc.symm :
      IntegrableOn a (uIcc 0 t))
  rw [uIcc_of_le ht] at hpr
  refine hpr.congr fun s hs ↦ ?_
  dsimp only
  rw [intervalIntegral.integral_of_le hs.1, integral_Ioc_eq_integral_Ioo]

private lemma integrableOn_mul_primitive_pow {a : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (ha : IntegrableOn a (Ioo 0 t) volume) (m : ℕ) :
    IntegrableOn (fun s ↦ a s * (∫ u in Ioo 0 s, a u) ^ m) (Ioo 0 t) volume := by
  let A : ℝ → ℝ := fun s ↦ ∫ u in Ioo 0 s, a u
  have hM : ∀ s ∈ Ioo 0 t, |A s| ≤ ∫ u in Ioo 0 t, |a u| := fun s hs ↦ by
    calc |∫ u in Ioo 0 s, a u|
        ≤ ∫ u in Ioo 0 s, |a u| := by
          simpa only [Real.norm_eq_abs] using
            norm_integral_le_integral_norm (μ := volume.restrict (Ioo 0 s)) a
      _ ≤ ∫ u in Ioo 0 t, |a u| :=
          setIntegral_mono_set ha.abs (ae_of_all _ fun _ ↦ abs_nonneg _)
            (Ioo_subset_Ioo_right hs.2.le).eventuallySubset
  have hA_meas : AEStronglyMeasurable A (volume.restrict (Ioo 0 t)) :=
    (continuousOn_primitive_Ioo ht ha).aestronglyMeasurable measurableSet_Icc |>.mono_measure
      (Measure.restrict_mono Ioo_subset_Icc_self le_rfl)
  refine Integrable.mono' (ha.norm.const_mul ((∫ u in Ioo 0 t, |a u|) ^ m))
    (ha.aestronglyMeasurable.mul (hA_meas.pow m)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
  rw [norm_mul, norm_pow, Real.norm_eq_abs, Real.norm_eq_abs, mul_comm]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (hM s hs) m) (abs_nonneg _)

private lemma integral_Ioo_mul_primitive_pow {a : ℝ → ℝ} {T : ℝ}
    (ha_int : IntegrableOn a (Ioo 0 T) volume) :
    ∀ (k : ℕ) (t : ℝ), 0 ≤ t → t ≤ T →
      (∫ s in Ioo 0 t, a s * (∫ u in Ioo 0 s, a u) ^ k) =
        (∫ u in Ioo 0 t, a u) ^ (k + 1) / ((k + 1 : ℕ) : ℝ) := by
  intro k
  induction k with
  | zero =>
    intro t _ _; simp
  | succ k ih =>
    intro t ht0 htT
    let A : ℝ → ℝ := fun s ↦ ∫ u in Ioo 0 s, a u
    have ha_t : IntegrableOn a (Ioo 0 t) volume := ha_int.mono_set (Ioo_subset_Ioo_right htT)
    have hAk_int : ∀ m : ℕ, IntegrableOn (fun s ↦ a s * A s ^ m) (Ioo 0 t) volume :=
      integrableOn_mul_primitive_pow ht0 ha_t
    have hsplit : ∀ u ∈ Ioo 0 t,
        (∫ s in Ioo 0 t, a s * A s ^ k) =
          (∫ s in Ioo 0 u, a s * A s ^ k) + ∫ s in Ioo u t, a s * A s ^ k := fun u hu ↦ by
      have hunion : Ioo 0 u ∪ Ico u t = Ioo 0 t := Ioo_union_Ico_eq_Ioo hu.1 hu.2.le
      have hdisj : Disjoint (Ioo 0 u) (Ico u t) :=
        Set.disjoint_left.mpr fun _ hx1 hx2 ↦ not_lt_of_ge hx2.1 hx1.2
      rw [← hunion, setIntegral_union hdisj measurableSet_Ico
        ((hAk_int k).mono_set (Ioo_subset_Ioo_right hu.2.le))
        ((hAk_int k).mono_set (fun _ hx ↦ ⟨hu.1.trans_le hx.1, hx.2⟩)),
        integral_Ico_eq_integral_Ioo]
    let μt : Measure ℝ := volume.restrict (Ioo 0 t)
    let Tset : Set (ℝ × ℝ) := {p | p.1 < p.2}
    have hTmeas : MeasurableSet Tset := (isOpen_lt continuous_fst continuous_snd).measurableSet
    let F : ℝ → ℝ → ℝ := fun u s ↦
      Tset.indicator (fun p : ℝ × ℝ ↦ a p.1 * (a p.2 * A p.2 ^ k)) (u, s)
    have hF_int : Integrable (Function.uncurry F) (μt.prod μt) :=
      (ha_t.mul_prod (hAk_int k)).indicator hTmeas
    have hrow_eq : ∀ u ∈ Ioo 0 t,
        (a u * ∫ s in Ioo u t, a s * A s ^ k) = ∫ s, F u s ∂μt := by
      intro u hu
      rw [← integral_const_mul]
      have hind : (fun s ↦ F u s) = (Ioi u).indicator (fun s ↦ a u * (a s * A s ^ k)) := by
        ext s; by_cases h : u < s <;> simp [F, Tset, h]
      rw [hind, setIntegral_indicator measurableSet_Ioi,
        show Ioo 0 t ∩ Ioi u = Ioo u t from by
          ext s; simp only [mem_inter_iff, mem_Ioo, mem_Ioi]
          exact ⟨fun ⟨⟨_, h2⟩, h3⟩ ↦ ⟨h3, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨⟨hu.1.trans h1, h2⟩, h1⟩⟩]
    have hswap : (∫ u in Ioo 0 t, a u * ∫ s in Ioo u t, a s * A s ^ k) =
        ∫ s in Ioo 0 t, a s * A s ^ (k + 1) := by
      have hlhs : (∫ u in Ioo 0 t, a u * ∫ s in Ioo u t, a s * A s ^ k) =
          ∫ u, (∫ s, F u s ∂μt) ∂μt :=
        setIntegral_congr_fun measurableSet_Ioo hrow_eq
      have hrhs : (∫ s, (∫ u, F u s ∂μt) ∂μt) = ∫ s in Ioo 0 t, a s * A s ^ (k + 1) := by
        refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
        have hind : (fun u ↦ F u s) = (Iio s).indicator (fun u ↦ a u * (a s * A s ^ k)) := by
          ext u; by_cases h : u < s <;> simp [F, Tset, h]
        rw [hind, setIntegral_indicator measurableSet_Iio,
          show Ioo 0 t ∩ Iio s = Ioo 0 s from by
            ext u; simp only [mem_inter_iff, mem_Ioo, mem_Iio]
            exact ⟨fun ⟨⟨h1, _⟩, h3⟩ ↦ ⟨h1, h3⟩, fun ⟨h1, h2⟩ ↦ ⟨⟨h1, h2.trans hs.2⟩, h2⟩⟩,
          integral_mul_const]
        dsimp [A]; rw [pow_succ]; ring
      rw [hlhs, integral_integral_swap hF_int, hrhs]
    have hprod_eq : A t * (∫ s in Ioo 0 t, a s * A s ^ k) =
        (∫ u in Ioo 0 t, a u * A u ^ (k + 1)) / ((k + 1 : ℕ) : ℝ) +
          ∫ s in Ioo 0 t, a s * A s ^ (k + 1) := by
      rw [← integral_mul_const]
      have h2 : (∫ u in Ioo 0 t, a u * ∫ s in Ioo 0 t, a s * A s ^ k) =
          ∫ u in Ioo 0 t, (a u * ∫ s in Ioo 0 u, a s * A s ^ k) +
            a u * ∫ s in Ioo u t, a s * A s ^ k :=
        setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ by rw [hsplit u hu, mul_add]
      have hint_left : IntegrableOn (fun u ↦ a u * ∫ s in Ioo 0 u, a s * A s ^ k)
          (Ioo 0 t) volume :=
        IntegrableOn.congr_fun ((hAk_int (k + 1)).div_const _)
          (fun u hu ↦ by rw [ih u hu.1.le (hu.2.le.trans htT), mul_div_assoc]) measurableSet_Ioo
      have hint_right : IntegrableOn (fun u ↦ a u * ∫ s in Ioo u t, a s * A s ^ k)
          (Ioo 0 t) volume :=
        IntegrableOn.congr_fun (Integrable.integral_prod_left hF_int)
          (fun u hu ↦ (hrow_eq u hu).symm) measurableSet_Ioo
      rw [h2, integral_add hint_left hint_right, hswap]
      congr 1
      have hleft_eq : (∫ u in Ioo 0 t, a u * ∫ s in Ioo 0 u, a s * A s ^ k) =
          ∫ u in Ioo 0 t, (a u * A u ^ (k + 1)) / ((k + 1 : ℕ) : ℝ) :=
        setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ by
          rw [ih u hu.1.le (hu.2.le.trans htT), mul_div_assoc]
      rw [hleft_eq, integral_div]
    rw [ih t ht0 htT] at hprod_eq
    have hk1 : (((k + 1 : ℕ) : ℝ)) ≠ 0 := by positivity
    have hk2 : (((k + 2 : ℕ) : ℝ)) ≠ 0 := by positivity
    have hcast : (((k + 2 : ℕ) : ℝ)) = ((k + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
    field_simp [hk1] at hprod_eq
    rw [eq_div_iff hk2, hcast]
    nlinarith [pow_succ (A t) (k + 1)]

private lemma integral_mul_iter_bound {a y : ℝ → ℝ} {r B M : ℝ} {n : ℕ} (hr : 0 ≤ r)
    (ha0 : ∀ s ∈ Ioo 0 r, 0 ≤ a s)
    (ha_r : IntegrableOn a (Ioo 0 r) volume)
    (hay_r : IntegrableOn (fun s ↦ a s * y s) (Ioo 0 r) volume)
    (hy_le : ∀ s ∈ Ioo 0 r,
      y s ≤ B * (∑ k ∈ Finset.range n, (∫ u in Ioo 0 s, a u) ^ k / (k.factorial : ℝ)) +
        M * (∫ u in Ioo 0 s, a u) ^ n / (n.factorial : ℝ)) :
    (∫ s in Ioo 0 r, a s * y s) ≤
      B * (∑ k ∈ Finset.range n, (∫ u in Ioo 0 r, a u) ^ (k + 1) / ((k + 1).factorial : ℝ)) +
        M * (∫ u in Ioo 0 r, a u) ^ (n + 1) / ((n + 1).factorial : ℝ) := by
  let A : ℝ → ℝ := fun s ↦ ∫ u in Ioo 0 s, a u
  have hA_bdd : ∀ m : ℕ, IntegrableOn (fun s ↦ a s * A s ^ m) (Ioo 0 r) volume :=
    integrableOn_mul_primitive_pow hr ha_r
  have hrhs_int : IntegrableOn (fun s ↦
      B * (∑ k ∈ Finset.range n, a s * A s ^ k / (k.factorial : ℝ)) +
        M * (a s * A s ^ n) / (n.factorial : ℝ)) (Ioo 0 r) volume :=
    ((integrable_finsetSum _ fun k _ ↦ (hA_bdd k).div_const _).const_mul B).add
      (((hA_bdd n).const_mul M).div_const _)
  have hmono : (∫ s in Ioo 0 r, a s * y s) ≤
      ∫ s in Ioo 0 r,
        (B * (∑ k ∈ Finset.range n, a s * A s ^ k / (k.factorial : ℝ)) +
          M * (a s * A s ^ n) / (n.factorial : ℝ)) := by
    refine setIntegral_mono_on hay_r hrhs_int measurableSet_Ioo fun s hs ↦ ?_
    have h1 := mul_le_mul_of_nonneg_left (hy_le s hs) (ha0 s hs)
    refine h1.trans_eq ?_
    rw [mul_add, mul_left_comm (a s) B, Finset.mul_sum]
    congr 1
    · congr 1; exact Finset.sum_congr rfl fun k _ ↦ by ring
    · ring
  refine hmono.trans_eq ?_
  rw [integral_add ((integrable_finsetSum _ fun k _ ↦ (hA_bdd k).div_const _).const_mul B)
      (((hA_bdd n).const_mul M).div_const _),
    integral_const_mul, integral_finsetSum _ (fun k _ ↦ (hA_bdd k).div_const _),
    integral_div, integral_const_mul,
    integral_Ioo_mul_primitive_pow ha_r n r hr le_rfl]
  congr 1
  · congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [integral_div, integral_Ioo_mul_primitive_pow ha_r k r hr le_rfl, div_div,
      Nat.factorial_succ, Nat.cast_mul, mul_comm ((k + 1 : ℕ) : ℝ)]
  · rw [← mul_div_assoc, div_div, Nat.factorial_succ, Nat.cast_mul, mul_comm ((n + 1 : ℕ) : ℝ)]

/-- Purely integral variable-coefficient Grönwall inequality with dissipation for general $L^1$
nonnegative coefficients $a, b, d$ on $[0, T]$. -/
theorem gronwall_integral_with_dissipation {y d a b : ℝ → ℝ} {T M : ℝ}
    (hyM : ∀ t ∈ Icc 0 T, y t ≤ M)
    (hd0 : ∀ t ∈ Icc 0 T, 0 ≤ d t) (ha0 : ∀ t ∈ Icc 0 T, 0 ≤ a t) (hb0 : ∀ t ∈ Icc 0 T, 0 ≤ b t)
    (ha_int : IntegrableOn a (Icc 0 T) volume)
    (hb_int : IntegrableOn b (Icc 0 T) volume)
    (hay_int : IntegrableOn (fun s ↦ a s * y s) (Icc 0 T) volume)
    (hineq : ∀ t ∈ Icc 0 T,
      y t + (∫ s in Ioo 0 t, d s) ≤
        y 0 + (∫ s in Ioo 0 t, b s) + ∫ s in Ioo 0 t, a s * y s) :
    ∀ t ∈ Icc 0 T,
      y t + (∫ s in Ioo 0 t, d s) ≤
        (y 0 + ∫ s in Ioo 0 t, b s) * Real.exp (∫ s in Ioo 0 t, a s) := by
  intro t ht
  let B : ℝ := y 0 + ∫ s in Ioo 0 t, b s
  let A : ℝ → ℝ := fun r ↦ ∫ s in Ioo 0 r, a s
  have ha_t : IntegrableOn a (Ioo 0 t) volume :=
    ha_int.mono_set (Ioo_subset_Icc_self.trans (Icc_subset_Icc_right ht.2))
  have hiter : ∀ n : ℕ, ∀ r ∈ Icc 0 t,
      y r ≤ B * (∑ k ∈ Finset.range n, A r ^ k / (k.factorial : ℝ)) +
        M * A r ^ n / (n.factorial : ℝ) := by
    intro n
    induction n with
    | zero =>
      intro r hr
      simp only [Finset.range_zero, Finset.sum_empty, mul_zero, pow_zero, mul_one,
        Nat.factorial_zero, Nat.cast_one, div_one, zero_add]
      exact hyM r ⟨hr.1, hr.2.trans ht.2⟩
    | succ n ih =>
      intro r hr
      have hrT : r ∈ Icc 0 T := ⟨hr.1, hr.2.trans ht.2⟩
      have hd_nn : 0 ≤ ∫ s in Ioo 0 r, d s :=
        setIntegral_nonneg measurableSet_Ioo fun s hs ↦ hd0 s ⟨hs.1.le, hs.2.le.trans hrT.2⟩
      have hb_le : ∫ s in Ioo 0 r, b s ≤ ∫ s in Ioo 0 t, b s :=
        setIntegral_mono_set
          (hb_int.mono_set (Ioo_subset_Icc_self.trans (Icc_subset_Icc_right ht.2)))
          (ae_restrict_of_forall_mem measurableSet_Ioo fun s hs ↦
            hb0 s ⟨hs.1.le, hs.2.le.trans ht.2⟩)
          (Ioo_subset_Ioo_right hr.2).eventuallySubset
      have hint_le := integral_mul_iter_bound hr.1
        (fun s hs ↦ ha0 s ⟨hs.1.le, hs.2.le.trans hrT.2⟩)
        (ha_t.mono_set (Ioo_subset_Ioo_right hr.2))
        (hay_int.mono_set (Ioo_subset_Icc_self.trans (Icc_subset_Icc_right hrT.2)))
        (fun s hs ↦ ih s ⟨hs.1.le, hs.2.le.trans hr.2⟩)
      have hsum_shift : B + B * (∑ k ∈ Finset.range n, A r ^ (k + 1) / ((k + 1).factorial : ℝ)) =
          B * (∑ k ∈ Finset.range (n + 1), A r ^ k / (k.factorial : ℝ)) := by
        rw [Finset.sum_range_succ', pow_zero, Nat.factorial_zero, Nat.cast_one, div_one]; ring
      linarith [hineq r hrT]
  have hay_le : (∫ s in Ioo 0 t, a s * y s) ≤ B * (Real.exp (A t) - 1) := by
    have hexp_has : HasSum (fun k : ℕ ↦ A t ^ k / (k.factorial : ℝ)) (Real.exp (A t)) := by
      rw [Real.exp_eq_exp_ℝ]
      exact NormedSpace.expSeries_div_hasSum_exp (A t)
    have hlim : Tendsto (fun n : ℕ ↦
        B * (∑ k ∈ Finset.range n, A t ^ (k + 1) / ((k + 1).factorial : ℝ)) +
          M * A t ^ (n + 1) / ((n + 1).factorial : ℝ)) atTop
        (𝓝 (B * (Real.exp (A t) - 1))) := by
      have h1 : Tendsto (fun n : ℕ ↦
          ∑ k ∈ Finset.range n, A t ^ (k + 1) / ((k + 1).factorial : ℝ)) atTop
          (𝓝 (Real.exp (A t) - 1)) := by
        have hsh : Tendsto (fun n : ℕ ↦ ∑ k ∈ Finset.range (n + 1), A t ^ k / (k.factorial : ℝ))
            atTop (𝓝 (Real.exp (A t))) := hexp_has.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
        simpa only [Finset.sum_range_succ', pow_zero, Nat.factorial_zero, Nat.cast_one, div_one,
          add_sub_cancel_right] using hsh.sub_const (1 : ℝ)
      have h2 : Tendsto (fun n : ℕ ↦ M * (A t ^ (n + 1) / ((n + 1).factorial : ℝ))) atTop
          (𝓝 0) := by
        simpa only [mul_zero, Function.comp_apply] using
          (hexp_has.summable.tendsto_atTop_zero.comp (tendsto_add_atTop_nat 1)).const_mul M
      simpa only [add_zero, mul_div_assoc] using (h1.const_mul B).add h2
    refine ge_of_tendsto hlim (Eventually.of_forall fun n ↦ ?_)
    exact integral_mul_iter_bound ht.1
      (fun s hs ↦ ha0 s ⟨hs.1.le, hs.2.le.trans ht.2⟩)
      ha_t
      (hay_int.mono_set (Ioo_subset_Icc_self.trans (Icc_subset_Icc_right ht.2)))
      (fun s hs ↦ hiter n s ⟨hs.1.le, hs.2.le⟩)
  linarith [hineq t ht]

private lemma exists_first_exit_time {f : ℝ → ℝ} {T R : ℝ}
    (hf : ContinuousOn f (Icc 0 T)) (hf0 : f 0 < R) (hex : ∃ t ∈ Icc 0 T, R < f t) :
    ∃ tstar ∈ Icc 0 T, f tstar = R ∧ ∀ s ∈ Icc 0 tstar, f s ≤ R := by
  let S : Set ℝ := {t ∈ Icc 0 T | R ≤ f t}
  have hS_ne : S.Nonempty := by obtain ⟨t, ht, hgt⟩ := hex; exact ⟨t, ht, hgt.le⟩
  have hS_closed : IsClosed S := hf.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  have hS_bdd : BddBelow S := ⟨0, fun _ h ↦ h.1.1⟩
  let tstar := sInf S
  have htstar_mem : tstar ∈ S := hS_closed.csInf_mem hS_ne hS_bdd
  have htstar_Icc : tstar ∈ Icc 0 T := htstar_mem.1
  have htstar_ge : R ≤ f tstar := htstar_mem.2
  have hpos : 0 < tstar := by
    by_contra h0
    have h0eq : tstar = 0 := le_antisymm (not_lt.mp h0) htstar_Icc.1
    rw [h0eq] at htstar_ge; linarith
  have hle_lt : ∀ s ∈ Ico 0 tstar, f s < R := fun s hs ↦ by
    by_contra hge; push Not at hge
    exact not_lt_of_ge (csInf_le hS_bdd ⟨⟨hs.1, hs.2.le.trans htstar_Icc.2⟩, hge⟩) hs.2
  have hftstar_le : f tstar ≤ R := by
    have harg : Tendsto (fun n : ℕ ↦ tstar * (1 - 1 / ((n : ℝ) + 2))) atTop (𝓝 tstar) := by
      have h0 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
        ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
          (tendsto_add_atTop_nat 1)).congr fun n ↦ by
          simp [add_assoc, one_add_one_eq_two]
      have h1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) - 1 / ((n : ℝ) + 2)) atTop (𝓝 (1 - 0)) :=
        tendsto_const_nhds.sub h0
      simpa using h1.const_mul tstar
    have hmem : ∀ n : ℕ, tstar * (1 - 1 / ((n : ℝ) + 2)) ∈ Ico 0 tstar := fun n ↦ by
      have hfrac : 0 < 1 / ((n : ℝ) + 2) := by positivity
      have hfrac1 : 1 / ((n : ℝ) + 2) < 1 := by
        rw [div_lt_one (by positivity : (0 : ℝ) < (n : ℝ) + 2)]; linarith
      exact ⟨by nlinarith, by nlinarith⟩
    have hlim : Tendsto (fun n : ℕ ↦ f (tstar * (1 - 1 / ((n : ℝ) + 2)))) atTop (𝓝 (f tstar)) :=
      (hf tstar htstar_Icc).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ harg
          (Eventually.of_forall fun n ↦ ⟨(hmem n).1, (hmem n).2.le.trans htstar_Icc.2⟩))
    exact le_of_tendsto hlim (Eventually.of_forall fun n ↦ (hle_lt _ (hmem n)).le)
  refine ⟨tstar, htstar_Icc, le_antisymm hftstar_le htstar_ge, fun s hs ↦ ?_⟩
  rcases hs.2.eq_or_lt with rfl | hlt
  · exact hftstar_le
  · exact (hle_lt s ⟨hs.1, hlt⟩).le

/-- Local quadratic escape-time bound via first-exit-time argument: if `y` is continuous on
`[0, T]` with `y 0 ≤ M` and `y t ≤ y 0 + C ∫₀ᵗ (1 + y)²` for `T ≤ 1 / (8 C (M + 1))`, then
`y t ≤ 2 M + 1` on `[0, T]`. -/
theorem quadratic_escape_bound {y : ℝ → ℝ} {T M C : ℝ} (hM : 0 ≤ M) (hC : 0 < C)
    (hT_le : T ≤ 1 / (8 * C * (M + 1)))
    (hy_cont : ContinuousOn y (Icc 0 T)) (hy0_nn : ∀ t ∈ Icc 0 T, 0 ≤ y t) (hy0 : y 0 ≤ M)
    (hineq : ∀ t ∈ Icc 0 T, y t ≤ y 0 + C * ∫ s in Ioo 0 t, (1 + y s) ^ 2) :
    ∀ t ∈ Icc 0 T, y t ≤ 2 * M + 1 := by
  by_contra hnot
  push Not at hnot
  obtain ⟨tstar, htstar_Icc, hytstar, hle_on⟩ :=
    exists_first_exit_time hy_cont (by linarith) hnot
  have hsq_int : IntegrableOn (fun s ↦ (1 + y s) ^ 2) (Ioo 0 tstar) volume :=
    ((continuousOn_const.add hy_cont).pow 2).integrableOn_Icc.mono_set
      (Ioo_subset_Icc_self.trans (Icc_subset_Icc_right htstar_Icc.2))
  have hint_le : (∫ s in Ioo 0 tstar, (1 + y s) ^ 2) ≤ tstar * (2 * M + 2) ^ 2 := by
    calc ∫ s in Ioo 0 tstar, (1 + y s) ^ 2
        ≤ ∫ _ in Ioo 0 tstar, (2 * M + 2) ^ 2 := by
          refine setIntegral_mono_on hsq_int (integrableOn_const (hs := by simp [Real.volume_Ioo]))
            measurableSet_Ioo fun s hs ↦ ?_
          exact pow_le_pow_left₀ (by linarith [hy0_nn s ⟨hs.1.le, hs.2.le.trans htstar_Icc.2⟩])
            (by linarith [hle_on s ⟨hs.1.le, hs.2.le⟩]) 2
      _ = tstar * (2 * M + 2) ^ 2 := by
          rw [setIntegral_const, Measure.real, Real.volume_Ioo, sub_zero,
            ENNReal.toReal_ofReal htstar_Icc.1, smul_eq_mul]
  have hbound : y tstar ≤ M + C * (tstar * (2 * M + 2) ^ 2) := by
    calc y tstar ≤ y 0 + C * ∫ s in Ioo 0 tstar, (1 + y s) ^ 2 := hineq tstar htstar_Icc
      _ ≤ M + C * (tstar * (2 * M + 2) ^ 2) := by
          linarith [mul_le_mul_of_nonneg_left hint_le hC.le]
  have hCt : C * tstar * (2 * M + 2) ^ 2 ≤ (M + 1) / 2 := by
    have h1 : tstar ≤ 1 / (8 * C * (M + 1)) := htstar_Icc.2.trans hT_le
    calc C * tstar * (2 * M + 2) ^ 2
        ≤ C * (1 / (8 * C * (M + 1))) * (2 * M + 2) ^ 2 := by gcongr
      _ = (M + 1) / 2 := by field_simp [hC.ne', (show (0 : ℝ) < M + 1 by linarith).ne']; ring
  linarith

/-- Li–Titi barrier bootstrap: if $E(0) = 0$ is continuous and nonnegative on $[0, T]$, satisfies
$E(t) + c \int_0^t D \le \int_0^t (a E + K \sqrt{E} D + b)$ on $[0, T]$, and
$(\int_0^T b)\exp(\int_0^T a) < (c / (2 K))^2$, then
$E(t) + (c / 2) \int_0^t D \le (\int_0^T b)\exp(\int_0^T a)$ for all $t \in [0, T]$. -/
theorem liTiti_barrier_bootstrap {E D a b : ℝ → ℝ} {T c K : ℝ}
    (hT : 0 ≤ T) (hc : 0 < c) (hK : 0 < K)
    (hE_cont : ContinuousOn E (Icc 0 T)) (hE0 : E 0 = 0)
    (hE_nn : ∀ t ∈ Icc 0 T, 0 ≤ E t) (hD_nn : ∀ t ∈ Icc 0 T, 0 ≤ D t)
    (ha_nn : ∀ t ∈ Icc 0 T, 0 ≤ a t) (hb_nn : ∀ t ∈ Icc 0 T, 0 ≤ b t)
    (hD_int : IntegrableOn D (Icc 0 T) volume) (ha_int : IntegrableOn a (Icc 0 T) volume)
    (hb_int : IntegrableOn b (Icc 0 T) volume)
    (hsmall : (∫ s in Ioo 0 T, b s) * Real.exp (∫ s in Ioo 0 T, a s) < (c / (2 * K)) ^ 2)
    (hineq : ∀ t ∈ Icc 0 T,
      E t + c * ∫ s in Ioo 0 t, D s ≤
        ∫ s in Ioo 0 t, (a s * E s + K * Real.sqrt (E s) * D s + b s)) :
    ∀ t ∈ Icc 0 T,
      E t + (c / 2) * ∫ s in Ioo 0 t, D s ≤
        (∫ s in Ioo 0 T, b s) * Real.exp (∫ s in Ioo 0 T, a s) := by
  let R : ℝ := (c / (2 * K)) ^ 2
  have hR_pos : 0 < R := by positivity
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hE_cont
  have hE_bdd : ∀ t ∈ Icc 0 T, E t ≤ M := fun t ht ↦ by
    have := hM t ht; rwa [Real.norm_eq_abs, abs_of_nonneg (hE_nn t ht)] at this
  have haE_int : IntegrableOn (fun s ↦ a s * E s) (Icc 0 T) volume := by
    refine Integrable.mono' (ha_int.norm.const_mul M)
      (ha_int.aestronglyMeasurable.mul (hE_cont.aestronglyMeasurable measurableSet_Icc)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    rw [norm_mul, Real.norm_of_nonneg (hE_nn s hs), mul_comm]
    exact mul_le_mul_of_nonneg_right (hE_bdd s hs) (norm_nonneg _)
  have hED_int : IntegrableOn (fun s ↦ K * Real.sqrt (E s) * D s) (Icc 0 T) volume := by
    refine Integrable.mono' (hD_int.norm.const_mul (K * Real.sqrt M))
      (((continuous_const.mul Real.continuous_sqrt).comp_continuousOn hE_cont
        |>.aestronglyMeasurable measurableSet_Icc).mul hD_int.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    rw [norm_mul, norm_mul, Real.norm_of_nonneg hK.le, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hE_bdd s hs)) hK.le) (norm_nonneg _)
  have hgron_on : ∀ T' ∈ Icc 0 T, (∀ s ∈ Icc 0 T', E s ≤ R) →
      ∀ t ∈ Icc 0 T',
        E t + (c / 2) * ∫ s in Ioo 0 t, D s ≤
          (∫ s in Ioo 0 T', b s) * Real.exp (∫ s in Ioo 0 T', a s) := by
    intro T' hT' hleR t ht
    have hineq' : ∀ r ∈ Icc 0 T',
        E r + (∫ s in Ioo 0 r, (c / 2) * D s) ≤
          E 0 + (∫ s in Ioo 0 r, b s) + ∫ s in Ioo 0 r, a s * E s := fun r hr ↦ by
      have hrT : r ∈ Icc 0 T := ⟨hr.1, hr.2.trans hT'.2⟩
      have hsub : Ioo 0 r ⊆ Icc 0 T := Ioo_subset_Icc_self.trans (Icc_subset_Icc_right hrT.2)
      have h12 : IntegrableOn (fun s ↦ a s * E s + K * Real.sqrt (E s) * D s) (Ioo 0 r) volume :=
        (haE_int.mono_set hsub).add (hED_int.mono_set hsub)
      have hbase := hineq r hrT
      rw [integral_add h12 (hb_int.mono_set hsub),
        integral_add (haE_int.mono_set hsub) (hED_int.mono_set hsub)] at hbase
      have hKD : (∫ s in Ioo 0 r, K * Real.sqrt (E s) * D s) ≤
          ∫ s in Ioo 0 r, (c / 2) * D s := by
        refine setIntegral_mono_on (hED_int.mono_set hsub)
          ((hD_int.mono_set hsub).const_mul (c / 2)) measurableSet_Ioo fun s hs ↦ ?_
        have hsqrt : K * Real.sqrt (E s) ≤ c / 2 := by
          have h1 := Real.sqrt_le_sqrt (hleR s ⟨hs.1.le, hs.2.le.trans hr.2⟩)
          rw [Real.sqrt_sq (by positivity : 0 ≤ c / (2 * K))] at h1
          have h2 := mul_le_mul_of_nonneg_left h1 hK.le
          have h3 : K * (c / (2 * K)) = c / 2 := by field_simp [hK.ne']
          linarith
        exact mul_le_mul_of_nonneg_right hsqrt (hD_nn s ⟨hs.1.le, hs.2.le.trans hrT.2⟩)
      rw [integral_const_mul] at hKD ⊢
      rw [hE0, zero_add]
      linarith
    have hgr := gronwall_integral_with_dissipation
      (fun s hs ↦ hE_bdd s ⟨hs.1, hs.2.trans hT'.2⟩)
      (fun s hs ↦ mul_nonneg (by positivity) (hD_nn s ⟨hs.1, hs.2.trans hT'.2⟩))
      (fun s hs ↦ ha_nn s ⟨hs.1, hs.2.trans hT'.2⟩)
      (fun s hs ↦ hb_nn s ⟨hs.1, hs.2.trans hT'.2⟩)
      (ha_int.mono_set (Icc_subset_Icc_right hT'.2))
      (hb_int.mono_set (Icc_subset_Icc_right hT'.2))
      (haE_int.mono_set (Icc_subset_Icc_right hT'.2))
      hineq' t ht
    rw [integral_const_mul, hE0, zero_add] at hgr
    have hb_mono : (∫ s in Ioo 0 t, b s) ≤ ∫ s in Ioo 0 T', b s :=
      setIntegral_mono_set
        (hb_int.mono_set (Ioo_subset_Icc_self.trans (Icc_subset_Icc_right hT'.2)))
        (ae_restrict_of_forall_mem measurableSet_Ioo fun s hs ↦
          hb_nn s ⟨hs.1.le, hs.2.le.trans hT'.2⟩)
        (Ioo_subset_Ioo_right ht.2).eventuallySubset
    have ha_mono : (∫ s in Ioo 0 t, a s) ≤ ∫ s in Ioo 0 T', a s :=
      setIntegral_mono_set
        (ha_int.mono_set (Ioo_subset_Icc_self.trans (Icc_subset_Icc_right hT'.2)))
        (ae_restrict_of_forall_mem measurableSet_Ioo fun s hs ↦
          ha_nn s ⟨hs.1.le, hs.2.le.trans hT'.2⟩)
        (Ioo_subset_Ioo_right ht.2).eventuallySubset
    exact hgr.trans (mul_le_mul hb_mono (Real.exp_le_exp.mpr ha_mono) (Real.exp_pos _).le
      (setIntegral_nonneg measurableSet_Ioo fun s hs ↦ hb_nn s ⟨hs.1.le, hs.2.le.trans hT'.2⟩))
  have hall_le : ∀ t ∈ Icc 0 T, E t ≤ R := by
    by_contra hnot
    push Not at hnot
    obtain ⟨tstar, htstar_Icc, hEtstar, hle_tstar⟩ :=
      exists_first_exit_time hE_cont (by linarith) hnot
    have hbd := hgron_on tstar htstar_Icc hle_tstar tstar ⟨htstar_Icc.1, le_rfl⟩
    have hD_nn_int : 0 ≤ (c / 2) * ∫ s in Ioo 0 tstar, D s :=
      mul_nonneg (by positivity)
        (setIntegral_nonneg measurableSet_Ioo fun s hs ↦
          hD_nn s ⟨hs.1.le, hs.2.le.trans htstar_Icc.2⟩)
    have hb_mono : (∫ s in Ioo 0 tstar, b s) ≤ ∫ s in Ioo 0 T, b s :=
      setIntegral_mono_set (hb_int.mono_set Ioo_subset_Icc_self)
        (ae_restrict_of_forall_mem measurableSet_Ioo fun s hs ↦ hb_nn s ⟨hs.1.le, hs.2.le⟩)
        (Ioo_subset_Ioo_right htstar_Icc.2).eventuallySubset
    have ha_mono : (∫ s in Ioo 0 tstar, a s) ≤ ∫ s in Ioo 0 T, a s :=
      setIntegral_mono_set (ha_int.mono_set Ioo_subset_Icc_self)
        (ae_restrict_of_forall_mem measurableSet_Ioo fun s hs ↦ ha_nn s ⟨hs.1.le, hs.2.le⟩)
        (Ioo_subset_Ioo_right htstar_Icc.2).eventuallySubset
    have hB_le : (∫ s in Ioo 0 tstar, b s) * Real.exp (∫ s in Ioo 0 tstar, a s) ≤
        (∫ s in Ioo 0 T, b s) * Real.exp (∫ s in Ioo 0 T, a s) :=
      mul_le_mul hb_mono (Real.exp_le_exp.mpr ha_mono) (Real.exp_pos _).le
        (setIntegral_nonneg measurableSet_Ioo fun s hs ↦ hb_nn s ⟨hs.1.le, hs.2.le⟩)
    linarith
  exact hgron_on T ⟨hT, le_rfl⟩ hall_le

end GronwallAndBootstrap

end TauCeti.PDE
