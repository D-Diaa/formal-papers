/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.NumberTheory.BernoulliPolynomials
public import Mathlib.NumberTheory.DirichletCharacter.Basic
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.RingTheory.PowerSeries.Basic
public import PaperLib.NumberTheory.Automorphic.SiegelThreefold.KlingenPadicBase

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.NumberTheory.Padics.MahlerBasis
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Regularized Mazur–Bernoulli Measures and Iwasawa Power Series $G_\chi(T)$

Textbook construction of the regularized Mazur–Bernoulli measures $\nu_{\chi, c}$, unit-group
$p$-adic integration on $\mathbb{Z}_p^\times$, and the Iwasawa power series
$G_\chi(T) \in \mathcal{O}_K\llbracket T \rrbracket$, proved unconditionally under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Valuation Integers & Power-Series Evaluation**: the valuation subring $\mathcal{O}_K$
   (`klIntSubring`) and evaluation `klSeriesEval` on the open unit disk $\|t\| < 1$, with
   Lipschitz, multiplicativity, and continuity properties (`klSeriesEval_props`).
2. **Regularized Mazur–Bernoulli Measures & Unit-Group Integration**: regularized ball masses
   $E_{1, c}^{(M)}(b)$ (`klMazurMass`, `klMazurMass_props`), pushforward character masses
   $\nu_{\chi, c}^{(N)}$ (`klCharMass`, `klCharMass_props`), and unit-group Riemann integration
   $\int_{\mathbb{Z}_p^\times} f\, d\nu$ (`klUnitRiemannSum`, `klUnitIntegral`,
   `klUnitIntegral_tendsto_and_norm_le`).
3. **Iwasawa Power Series**: regularized series $G_{\chi, c}(T)$ (`klIwasawaRegSeries`), smoothing
   series $H_{\chi, c}(T)$ (`klSmoothingSeries`), unit invertibility and evaluation at
   $T = (1 + p)^s - 1$ (`klIwasawaSeries_eval_and_unit`), and the exact Iwasawa series
   $G_\chi(T) \in \mathcal{O}_K\llbracket T \rrbracket$ (`klIwasawaSeries`, `klIwasawaSeries_mul`).

## References

* K. Iwasawa, *Lectures on $p$-Adic $L$-Functions*, Annals of Mathematics Studies **74**,
  Princeton University Press, 1972.
* L. C. Washington, *Introduction to Cyclotomic Fields*, 2nd ed., GTM **83**, Springer, 1997,
  Chapters 7 and 12.
* N. Koblitz, *$p$-adic Numbers, $p$-adic Analysis, and Zeta-Functions*, 2nd ed., GTM **58**,
  Springer, 1984, Chapter II.
-/

public section

noncomputable section

open Filter Finset Topology
open scoped BigOperators Polynomial PowerSeries

namespace PaperLib.NumberTheory.Automorphic.SiegelThreefold

/-! ### 0. Local Ultrametric and Arithmetic Helpers -/

section Helpers

private lemma ultra_sub_le {E : Type*} [SeminormedAddCommGroup E] [IsUltrametricDist E]
    (x y : E) : ‖x - y‖ ≤ max ‖x‖ ‖y‖ := by
  rw [sub_eq_add_neg]; simpa [norm_neg] using IsUltrametricDist.norm_add_le_max x (-y)

private lemma norm_pow_sub_pow_le {K : Type*} [NormedField K] [IsUltrametricDist K]
    {a b : K} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) (k : ℕ) : ‖a ^ k - b ^ k‖ ≤ ‖a - b‖ := by
  induction k with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, pow_succ, show a ^ m * a - b ^ m * b = (a ^ m - b ^ m) * a + b ^ m * (a - b) by
      ring]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
    · rw [norm_mul]; exact (mul_le_of_le_one_right (norm_nonneg _) ha).trans ih
    · rw [norm_mul, norm_pow]
      exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hb)

private lemma tendsto_sum_finset {α ι E : Type*} [AddCommMonoid E] [TopologicalSpace E]
    [ContinuousAdd E] {l : Filter α} (s : Finset ι) (f : ι → α → E) (g : ι → E)
    (h : ∀ i ∈ s, Tendsto (f i) l (𝓝 (g i))) :
    Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (𝓝 (∑ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (mem_insert_self a s)).add (ih fun i hi ↦ h i (mem_insert_of_mem hi))

private lemma sum_range_mul_eq_double {M : Type*} [AddCommMonoid M] (d m : ℕ) (hd : 0 < d)
    (f : ℕ → M) :
    ∑ a ∈ range (d * m), f a = ∑ b ∈ range d, ∑ j ∈ range m, f (b + d * j) := by
  rw [← Finset.sum_product']; symm
  refine Finset.sum_bij (fun x _ ↦ x.1 + d * x.2)
    (fun x hx ↦ by
      simp only [mem_product, mem_range] at hx ⊢
      calc x.1 + d * x.2 < d + d * x.2 := Nat.add_lt_add_right hx.1 _
        _ = d * (x.2 + 1) := by ring
        _ ≤ d * m := Nat.mul_le_mul_left d hx.2)
    (fun x₁ hx₁ x₂ hx₂ h ↦ by
      simp only [mem_product, mem_range] at hx₁ hx₂
      have h1 : (x₁.1 + d * x₁.2) % d = (x₂.1 + d * x₂.2) % d := congrArg (· % d) h
      rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt hx₁.1, Nat.mod_eq_of_lt hx₂.1] at h1
      exact Prod.ext h1 (by nlinarith))
    (fun a ha ↦ ⟨(a % d, a / d), by
      simp only [mem_product, mem_range] at ha ⊢
      exact ⟨Nat.mod_lt a hd, (Nat.div_lt_iff_lt_mul hd).mpr (by simpa [mul_comm] using ha)⟩,
      Nat.mod_add_div a d⟩)
    (fun _ _ ↦ rfl)

private lemma add_mul_lt_mul {M p a j : ℕ} (ha : a < M) (hj : j < p) :
    a + j * M < M * p := by
  calc a + j * M < M + j * M := Nat.add_lt_add_right ha _
    _ = M * (j + 1) := by ring
    _ ≤ M * p := Nat.mul_le_mul_left M hj

private lemma isOpen_padicUnit (p : ℕ) [Fact p.Prime] : IsOpen {y : ℤ_[p] | ‖y‖ = 1} := by
  have heq : {y : ℤ_[p] | ‖y‖ = 1} = {y : ℤ_[p] | (1 / 2 : ℝ) < ‖y‖} := by
    ext y; simp only [Set.mem_ofPred_eq]
    refine ⟨fun h ↦ by rw [h]; norm_num, fun h ↦ by_contra fun hne ↦ ?_⟩
    obtain ⟨z, hz⟩ :=
      (PadicInt.norm_lt_one_iff_dvd y).mp (lt_of_le_of_ne (PadicInt.norm_le_one y) hne)
    have hle : ‖y‖ ≤ (p : ℝ)⁻¹ := by
      rw [hz, norm_mul, PadicInt.norm_p]
      exact mul_le_of_le_one_right (inv_nonneg.mpr (Nat.cast_nonneg p)) (PadicInt.norm_le_one z)
    have h2 := hle.trans
      (inv_anti₀ (by norm_num : (0 : ℝ) < 2) (by exact_mod_cast (Fact.out : p.Prime).two_le))
    linarith
  rw [heq]; exact isOpen_lt continuous_const continuous_norm

private lemma padicInt_continuous_coe {p : ℕ} [Fact p.Prime] :
    Continuous (fun x : ℤ_[p] ↦ (x : ℚ_[p])) := PadicInt.isOpenEmbedding_coe.continuous

private lemma klPadicPow_summable_aux {p : ℕ} [Fact p.Prime] {u : ℤ_[p]} (hu : ‖u - 1‖ < 1)
    (s : ℤ_[p]) : Summable (fun k : ℕ ↦ mahler k s * (u - 1) ^ k) :=
  NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero <| by
    rw [tendsto_zero_iff_norm_tendsto_zero, Nat.cofinite_eq_atTop]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ by
      rw [norm_mul, norm_pow]
      exact mul_le_of_le_one_left (pow_nonneg (norm_nonneg _) k) (PadicInt.norm_le_one _))
      (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) hu)

private lemma continuous_sum_finset {α ι E : Type*} [TopologicalSpace α] [AddCommMonoid E]
    [TopologicalSpace E] [ContinuousAdd E] (s : Finset ι) (f : ι → α → E)
    (h : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (mem_insert_self a s)).add (ih fun i hi ↦ h i (mem_insert_of_mem hi))

end Helpers

/-! ### 1. Valuation Integers, Power-Series Evaluation, and Regularized Measures -/

section IwasawaPowerSeries

/-- Valuation integer subring $\mathcal{O}_K = \{x \in K : \|x\| \le 1\}$ of a complete
ultrametric normed field $K$ over $\mathbb{Q}_p$. -/
def klIntSubring (K : Type*) [NormedField K] [IsUltrametricDist K] : Subring K where
  carrier := {x : K | ‖x‖ ≤ 1}
  mul_mem' hx hy := by
    rw [Set.mem_ofPred_eq, norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) hx).trans hy
  one_mem' := by simp
  add_mem' hx hy := (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hx hy)
  zero_mem' := by simp
  neg_mem' hx := by simpa using hx

/-- Membership in `klIntSubring K` is equivalent to `‖x‖ ≤ 1`. -/
theorem mem_klIntSubring {K : Type*} [NormedField K] [IsUltrametricDist K] {x : K} :
    x ∈ klIntSubring K ↔ ‖x‖ ≤ 1 := by
  unfold klIntSubring; rfl

/-- Power-series evaluation $G(t) = \sum_{k = 0}^\infty G_k t^k$ for
$G \in \mathcal{O}_K\llbracket T \rrbracket$ on the open unit disk $\|t\| < 1$. -/
def klSeriesEval {K : Type*} [NormedField K] [IsUltrametricDist K]
    (G : PowerSeries (klIntSubring K)) (t : K) : K :=
  ∑' k : ℕ, ((PowerSeries.coeff k G : klIntSubring K) : K) * t ^ k

/-- Unfolding formula for `klSeriesEval`. -/
theorem klSeriesEval_eq {K : Type*} [NormedField K] [IsUltrametricDist K]
    (G : PowerSeries (klIntSubring K)) (t : K) :
    klSeriesEval G t = ∑' k : ℕ, ((PowerSeries.coeff k G : klIntSubring K) : K) * t ^ k := by
  unfold klSeriesEval; rfl

/-- Boundedness, Lipschitz bound, multiplicativity, and continuity for `klSeriesEval`. -/
theorem klSeriesEval_props {K : Type*} [NormedField K] [IsUltrametricDist K] [CompleteSpace K]
    (F G : PowerSeries (klIntSubring K)) :
    (∀ {t : K}, ‖t‖ < 1 → ‖klSeriesEval G t‖ ≤ 1) ∧
    (∀ {t₁ t₂ : K}, ‖t₁‖ < 1 → ‖t₂‖ < 1 → ‖klSeriesEval G t₁ - klSeriesEval G t₂‖ ≤ ‖t₁ - t₂‖) ∧
    (∀ {t : K}, ‖t‖ < 1 → klSeriesEval (F * G) t = klSeriesEval F t * klSeriesEval G t) ∧
    ContinuousOn (klSeriesEval G) {t : K | ‖t‖ < 1} := by
  have hsum : ∀ (H : PowerSeries (klIntSubring K)) {t : K}, ‖t‖ < 1 →
      Summable (fun k ↦ ((PowerSeries.coeff k H : klIntSubring K) : K) * t ^ k) := fun H {t} ht ↦
    NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero <| by
      rw [tendsto_zero_iff_norm_tendsto_zero, Nat.cofinite_eq_atTop]
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ by
        rw [norm_mul, norm_pow]; exact mul_le_of_le_one_left (pow_nonneg (norm_nonneg _) k)
          (PowerSeries.coeff k H).2)
        (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) ht)
  have hlip : ∀ {t₁ t₂ : K}, ‖t₁‖ < 1 → ‖t₂‖ < 1 →
      ‖klSeriesEval G t₁ - klSeriesEval G t₂‖ ≤ ‖t₁ - t₂‖ := fun {t₁ t₂} ht₁ ht₂ ↦ by
    rw [klSeriesEval, klSeriesEval, ← (hsum G ht₁).tsum_sub (hsum G ht₂)]
    refine IsUltrametricDist.norm_tsum_le_of_forall_le fun k ↦ ?_
    rw [← mul_sub, norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (PowerSeries.coeff k G).2).trans
      (norm_pow_sub_pow_le ht₁.le ht₂.le k)
  refine ⟨fun {t} ht ↦ IsUltrametricDist.norm_tsum_le_of_forall_le fun k ↦ by
      rw [norm_mul, norm_pow]
      exact (mul_le_of_le_one_left (pow_nonneg (norm_nonneg _) k) (PowerSeries.coeff k G).2).trans
        (pow_le_one₀ (norm_nonneg _) ht.le),
    hlip, fun {t} ht ↦ ?_, Metric.continuousOn_iff.mpr fun t₁ ht₁ ε hε ↦
      ⟨ε, hε, fun t₂ ht₂ hd ↦ by rw [dist_eq_norm] at hd ⊢; exact (hlip ht₂ ht₁).trans_lt hd⟩⟩
  have hns : ∀ H : PowerSeries (klIntSubring K),
      Summable (fun n ↦ ‖((PowerSeries.coeff n H : klIntSubring K) : K) * t ^ n‖) := fun H ↦
    (summable_geometric_of_lt_one (norm_nonneg _) ht).of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      fun n ↦ by
        rw [norm_mul, norm_pow]; exact mul_le_of_le_one_left (pow_nonneg (norm_nonneg _) _)
          (PowerSeries.coeff n H).2
  rw [klSeriesEval, klSeriesEval, klSeriesEval,
    tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm (hns F) (hns G)]
  refine tsum_congr fun n ↦ ?_
  rw [PowerSeries.coeff_mul, show ((∑ x ∈ antidiagonal n,
      PowerSeries.coeff x.1 F * PowerSeries.coeff x.2 G : klIntSubring K) : K) =
      ∑ x ∈ antidiagonal n, ((PowerSeries.coeff x.1 F * PowerSeries.coeff x.2 G :
        klIntSubring K) : K) from map_sum (klIntSubring K).subtype _ _, Finset.sum_mul]
  refine Finset.sum_congr rfl fun x hx ↦ by
    rw [mem_antidiagonal] at hx; rw [Subring.coe_mul, ← hx, pow_add]; ring

/-- Regularized Mazur–Bernoulli ball mass at arbitrary modulus $M \ge 1$ coprime to $c$:
$E_{1, c}^{(M)}(b) = B_1(b/M) - c B_1(\widetilde{c^{-1} b}/M) \in \mathbb{Q}$. -/
def klMazurMass (M c : ℕ) (b : ZMod M) : ℚ :=
  (Polynomial.bernoulli 1).eval ((b.val : ℚ) / (M : ℚ)) -
    (c : ℚ) * (Polynomial.bernoulli 1).eval ((((c : ZMod M)⁻¹ * b).val : ℚ) / (M : ℚ))

/-- Floor formula, $p$-integrality, and prime-step norm-compatibility of $E_{1, c}^{(M)}$
for any modulus $M \ge 1$ and $c$ coprime to $M p$ ($p$ odd). -/
theorem klMazurMass_props {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {M c : ℕ} [NeZero M]
    (hcM : Nat.Coprime c M) :
    (∀ b : ZMod M, klMazurMass M c b =
      ((c : ℚ) - 1) / 2 - (((c * ((c : ZMod M)⁻¹ * b).val) / M : ℕ) : ℚ)) ∧
    (∀ b : ZMod M, ‖(klMazurMass M c b : ℚ_[p])‖ ≤ 1) ∧
    (Nat.Coprime c p → ∀ b : ZMod M,
      ∑ j ∈ range p, klMazurMass (M * p) c ((b.val + j * M : ℕ) : ZMod (M * p)) =
        klMazurMass M c b) := by
  have hp : p.Prime := Fact.out
  have hfl : ∀ b : ZMod M, klMazurMass M c b =
      ((c : ℚ) - 1) / 2 - (((c * ((c : ZMod M)⁻¹ * b).val) / M : ℕ) : ℚ) := fun b ↦ by
    have hM0 : (M : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M)
    have hu : IsUnit (c : ZMod M) := (ZMod.isUnit_iff_coprime c M).mpr hcM
    set v := (c : ZMod M)⁻¹ * b
    have hcv : (c : ZMod M) * v = b := by
      simp only [v, ← mul_assoc, ZMod.mul_inv_of_unit _ hu, one_mul]
    have hmod : (c * v.val) % M = b.val := by
      rw [← (by rw [Nat.cast_mul, ZMod.natCast_zmod_val, hcv] : ((c * v.val : ℕ) : ZMod M) = b),
        ZMod.val_natCast]
    have hdiv : (b.val : ℚ) + (M : ℚ) * (((c * v.val) / M : ℕ) : ℚ) = (c : ℚ) * (v.val : ℚ) := by
      exact_mod_cast (by rw [← hmod, Nat.mod_add_div] : b.val + M * ((c * v.val) / M) = c * v.val)
    unfold klMazurMass
    simp only [Polynomial.bernoulli_one, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    change (b.val : ℚ) / (M : ℚ) - (2 : ℚ)⁻¹ - (c : ℚ) * ((v.val : ℚ) / (M : ℚ) - (2 : ℚ)⁻¹) =
      ((c : ℚ) - 1) / 2 - (((c * v.val) / M : ℕ) : ℚ)
    field_simp [hM0]; linarith
  refine ⟨hfl, fun b ↦ ?_, fun hcp b ↦ ?_⟩
  · rw [hfl]; push_cast
    refine (ultra_sub_le _ _).trans (max_le ?_
      (PadicInt.norm_le_one (((c * ((c : ZMod M)⁻¹ * b).val) / M : ℕ) : ℤ_[p])))
    rw [norm_div, show (2 : ℚ_[p]) = ((2 : ℕ) : ℚ_[p]) by norm_num,
      (Padic.norm_natCast_eq_one_iff (p := p)).mpr (hp.coprime_iff_not_dvd.mpr fun hd ↦
        hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hd)),
      div_one, show (c : ℚ_[p]) - 1 = (((c : ℤ) - 1 : ℤ) : ℚ_[p]) by push_cast; ring]
    exact PadicInt.norm_le_one (((c : ℤ) - 1 : ℤ) : ℤ_[p])
  · have _ : NeZero (M * p) := ⟨mul_ne_zero (NeZero.ne M) hp.ne_zero⟩
    have huM : IsUnit (c : ZMod M) := (ZMod.isUnit_iff_coprime c M).mpr hcM
    have huMp : IsUnit (c : ZMod (M * p)) :=
      (ZMod.isUnit_iff_coprime c (M * p)).mpr (hcM.mul_right hcp)
    have hR : ∀ x : ZMod M, ∑ j ∈ range p, (Polynomial.bernoulli 1).eval
        ((((x.val + j * M : ℕ) : ZMod (M * p)).val : ℚ) / (M * p : ℚ)) =
        (Polynomial.bernoulli 1).eval ((x.val : ℚ) / (M : ℚ)) := fun x ↦ by
      have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
      have hM0 : (M : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M)
      have h1 : ∑ j ∈ range p, (Polynomial.bernoulli 1).eval (((x.val : ℚ) / M + j) / p) =
          (Polynomial.bernoulli 1).eval ((x.val : ℚ) / M) :=
        mul_left_cancel₀ hp0 (by simpa using klBernoulli_raabe p 1 hp.pos ((x.val : ℚ) / M))
      rw [← h1]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [ZMod.val_natCast_of_lt (add_mul_lt_mul (ZMod.val_lt x) (mem_range.mp hj))]
      congr 1; push_cast; field_simp [hp0, hM0]
    unfold klMazurMass
    simp only [Nat.cast_mul]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hR b]; congr 2
    set v0 := (c : ZMod M)⁻¹ * b
    rw [← hR v0]
    have hci : ZMod.castHom (dvd_mul_right M p) (ZMod M) ((c : ZMod (M * p))⁻¹) =
        (c : ZMod M)⁻¹ :=
      huM.mul_left_cancel (by
        rw [ZMod.mul_inv_of_unit _ huM,
          ← map_natCast (ZMod.castHom (dvd_mul_right M p) (ZMod M)), ← map_mul,
          ZMod.mul_inv_of_unit _ huMp, map_one])
    have hmod_v : ∀ j, (((c : ZMod (M * p))⁻¹ *
        ((b.val + j * M : ℕ) : ZMod (M * p))).val) % M = v0.val := fun j ↦ by
      have hc1 : ZMod.castHom (dvd_mul_right M p) (ZMod M)
          ((c : ZMod (M * p))⁻¹ * ((b.val + j * M : ℕ) : ZMod (M * p))) = v0 := by
        rw [map_mul, hci, map_natCast, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self,
          mul_zero, add_zero, ZMod.natCast_zmod_val]
      rw [← (by simpa [ZMod.castHom_apply] using hc1 :
        ((((c : ZMod (M * p))⁻¹ * ((b.val + j * M : ℕ) : ZMod (M * p))).val : ℕ) : ZMod M) = v0),
        ZMod.val_natCast]
    refine Finset.sum_bij (fun j _ ↦ (((c : ZMod (M * p))⁻¹ *
        ((b.val + j * M : ℕ) : ZMod (M * p))).val) / M)
      (fun _ _ ↦ mem_range.mpr ((Nat.div_lt_iff_lt_mul (NeZero.pos M)).mpr
        (calc _ < M * p := ZMod.val_lt _
          _ = p * M := mul_comm M p)))
      (fun j₁ hj₁ j₂ hj₂ h ↦ ?_) (fun k hk ↦ ?_) (fun j _ ↦ ?_)
    · set x₁ := (c : ZMod (M * p))⁻¹ * ((b.val + j₁ * M : ℕ) : ZMod (M * p))
      set x₂ := (c : ZMod (M * p))⁻¹ * ((b.val + j₂ * M : ℕ) : ZMod (M * p))
      have hx : x₁ = x₂ :=
        ZMod.val_injective _ (by
          rw [← Nat.mod_add_div x₁.val M, ← Nat.mod_add_div x₂.val M, hmod_v j₁, hmod_v j₂, h])
      have hb_eq : ((b.val + j₁ * M : ℕ) : ZMod (M * p)) =
          ((b.val + j₂ * M : ℕ) : ZMod (M * p)) := by
        simpa [x₁, x₂, ← mul_assoc, ZMod.mul_inv_of_unit _ huMp] using
          congrArg ((c : ZMod (M * p)) * ·) hx
      have hv := congrArg ZMod.val hb_eq
      rw [ZMod.val_natCast_of_lt (add_mul_lt_mul (ZMod.val_lt b) (mem_range.mp hj₁)),
        ZMod.val_natCast_of_lt (add_mul_lt_mul (ZMod.val_lt b) (mem_range.mp hj₂))] at hv
      exact Nat.eq_of_mul_eq_mul_right (NeZero.pos M) (Nat.add_left_cancel hv)
    · set y : ZMod (M * p) := (c : ZMod (M * p)) * ((v0.val + k * M : ℕ) : _)
      have hym : y.val % M = b.val := by
        have hc1 : ZMod.castHom (dvd_mul_right M p) (ZMod M) y = b := by
          dsimp only [y]
          rw [map_mul, map_natCast, map_natCast, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self,
            mul_zero, add_zero, ZMod.natCast_zmod_val, ← mul_assoc, ZMod.mul_inv_of_unit _ huM,
            one_mul]
        rw [← (by simpa [ZMod.castHom_apply] using hc1 : ((y.val : ℕ) : ZMod M) = b),
          ZMod.val_natCast]
      refine ⟨y.val / M, mem_range.mpr ((Nat.div_lt_iff_lt_mul (NeZero.pos M)).mpr
        (calc y.val < M * p := ZMod.val_lt y
          _ = p * M := mul_comm M p)), ?_⟩
      have hby : ((b.val + (y.val / M) * M : ℕ) : ZMod (M * p)) = y := by
        rw [show b.val + (y.val / M) * M = y.val by
          rw [← hym, mul_comm (y.val / M) M, Nat.mod_add_div], ZMod.natCast_zmod_val]
      rw [hby, show (c : ZMod (M * p))⁻¹ * y = ((v0.val + k * M : ℕ) : _) by
          simp only [y, ← mul_assoc, ZMod.inv_mul_of_unit _ huMp, one_mul],
        ZMod.val_natCast_of_lt (add_mul_lt_mul (ZMod.val_lt v0) (mem_range.mp hk)),
        Nat.add_mul_div_right _ _ (NeZero.pos M), Nat.div_eq_of_lt (ZMod.val_lt v0), zero_add]
    · set x := (c : ZMod (M * p))⁻¹ * ((b.val + j * M : ℕ) : ZMod (M * p))
      have hvx : ((v0.val + (x.val / M) * M : ℕ) : ZMod (M * p)) = x := by
        rw [show v0.val + (x.val / M) * M = x.val by
          rw [← hmod_v j, mul_comm (x.val / M) M, Nat.mod_add_div], ZMod.natCast_zmod_val]
      rw [hvx]

/-- Pushforward ball mass
$\nu_{\chi, c}^{(N)}(a) = \sum_{j = 0}^{d - 1} (\chi \omega^{-1})(a + j p^N)
E_{1, c}^{(d p^N)}(a + j p^N) \in \mathcal{O}_K$ on $\mathbb{Z}/p^N\mathbb{Z}$ for a character
$\chi$ of modulus $d p$ ($\gcd(d, p) = 1$, $\gcd(c, d p) = 1$). -/
def klCharMass (p : ℕ) [Fact p.Prime] {K : Type*} [NormedField K] [NormedAlgebra ℚ_[p] K]
    (hp2 : p ≠ 2) {d : ℕ} (χ : DirichletCharacter K (d * p)) (c N : ℕ)
    (a : ZMod (p ^ N)) : K :=
  ∑ j ∈ range d,
    (χ ((a.val + j * p ^ N : ℕ) : ZMod (d * p)) *
      algebraMap ℚ_[p] K (((klTeichmullerDirichlet p hp2)⁻¹
        ((a.val + j * p ^ N : ℕ) : ZMod p) : ℤ_[p]) : ℚ_[p])) *
    algebraMap ℚ_[p] K
      (klMazurMass (d * p ^ N) c ((a.val + j * p ^ N : ℕ) : ZMod (d * p ^ N)) : ℚ_[p])

/-- Unfolding formula for the pushforward character mass $\nu_{\chi, c}^{(N)}$. -/
theorem klCharMass_eq (p : ℕ) [Fact p.Prime] {K : Type*} [NormedField K] [NormedAlgebra ℚ_[p] K]
    (hp2 : p ≠ 2) {d : ℕ} (χ : DirichletCharacter K (d * p)) (c N : ℕ) (a : ZMod (p ^ N)) :
    klCharMass p hp2 χ c N a = ∑ j ∈ range d,
      (χ ((a.val + j * p ^ N : ℕ) : ZMod (d * p)) *
        algebraMap ℚ_[p] K (((klTeichmullerDirichlet p hp2)⁻¹
          ((a.val + j * p ^ N : ℕ) : ZMod p) : ℤ_[p]) : ℚ_[p])) *
      algebraMap ℚ_[p] K
        (klMazurMass (d * p ^ N) c ((a.val + j * p ^ N : ℕ) : ZMod (d * p ^ N)) : ℚ_[p]) := by
  unfold klCharMass; rfl

/-- Boundedness and norm-compatibility (for $N \ge 1$) of $\nu_{\chi, c}^{(N)}$. -/
theorem klCharMass_props {p : ℕ} [Fact p.Prime] {K : Type*} [NormedField K] [IsUltrametricDist K]
    [NormedAlgebra ℚ_[p] K] (hp2 : p ≠ 2) {d : ℕ} [NeZero d] (χ : DirichletCharacter K (d * p))
    (hχ_int : ∀ x, ‖χ x‖ ≤ 1) {c : ℕ} (hcd : Nat.Coprime c d) (hcp : Nat.Coprime c p) :
    (∀ N a, ‖klCharMass p hp2 χ c N a‖ ≤ 1) ∧
    (∀ N ≥ 1, ∀ a : ZMod (p ^ N),
      ∑ k ∈ range p, klCharMass p hp2 χ c (N + 1)
        ((a.val + k * p ^ N : ℕ) : ZMod (p ^ (N + 1))) = klCharMass p hp2 χ c N a) := by
  have hp : p.Prime := Fact.out
  have _ : NeZero p := ⟨hp.ne_zero⟩
  refine ⟨fun N a ↦ ?_, fun N hN a ↦ ?_⟩
  · have _ : NeZero (d * p ^ N) := ⟨mul_ne_zero (NeZero.ne d) (pow_ne_zero N hp.ne_zero)⟩
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun j _ ↦ ?_
    rw [norm_mul, norm_mul, norm_algebraMap', norm_algebraMap', PadicInt.norm_coe]
    have h1 : ‖χ ((a.val + j * p ^ N : ℕ) : ZMod (d * p))‖ *
        ‖((klTeichmullerDirichlet p hp2)⁻¹ ((a.val + j * p ^ N : ℕ) : ZMod p) : ℤ_[p])‖ ≤ 1 :=
      (mul_le_of_le_one_left (norm_nonneg _) (hχ_int _)).trans (PadicInt.norm_le_one _)
    exact (mul_le_of_le_one_left (norm_nonneg _) h1).trans
      ((klMazurMass_props hp2 (hcd.mul_right (hcp.pow_right N))).2.1 _)
  · have _ : NeZero (p ^ N) := ⟨pow_ne_zero N hp.ne_zero⟩
    have _ : NeZero (p ^ (N + 1)) := ⟨pow_ne_zero (N + 1) hp.ne_zero⟩
    have _ : NeZero (d * p ^ N) := ⟨mul_ne_zero (NeZero.ne d) (pow_ne_zero N hp.ne_zero)⟩
    have _ : NeZero (d * p ^ (N + 1)) :=
      ⟨mul_ne_zero (NeZero.ne d) (pow_ne_zero (N + 1) hp.ne_zero)⟩
    unfold klCharMass
    have hlhs : ∑ k ∈ range p, ∑ j ∈ range d,
        (χ ((((a.val + k * p ^ N : ℕ) : ZMod (p ^ (N + 1))).val + j * p ^ (N + 1) : ℕ) :
            ZMod (d * p)) *
          algebraMap ℚ_[p] K (((klTeichmullerDirichlet p hp2)⁻¹
            ((((a.val + k * p ^ N : ℕ) : ZMod (p ^ (N + 1))).val + j * p ^ (N + 1) : ℕ) :
              ZMod p) : ℤ_[p]) : ℚ_[p])) *
        algebraMap ℚ_[p] K (klMazurMass (d * p ^ (N + 1)) c
          ((((a.val + k * p ^ N : ℕ) : ZMod (p ^ (N + 1))).val + j * p ^ (N + 1) : ℕ) :
            ZMod (d * p ^ (N + 1))) : ℚ_[p]) =
        ∑ m ∈ range (p * d),
          (χ ((a.val + m * p ^ N : ℕ) : ZMod (d * p)) *
            algebraMap ℚ_[p] K (((klTeichmullerDirichlet p hp2)⁻¹
              ((a.val + m * p ^ N : ℕ) : ZMod p) : ℤ_[p]) : ℚ_[p])) *
          algebraMap ℚ_[p] K (klMazurMass (d * p ^ (N + 1)) c
            ((a.val + m * p ^ N : ℕ) : ZMod (d * p ^ (N + 1))) : ℚ_[p]) := by
      rw [sum_range_mul_eq_double p d hp.pos]
      refine Finset.sum_congr rfl fun k hk ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      have hklt : a.val + k * p ^ N < p ^ (N + 1) := by
        rw [pow_succ]; exact add_mul_lt_mul (ZMod.val_lt a) (mem_range.mp hk)
      rw [ZMod.val_natCast_of_lt hklt,
        show a.val + k * p ^ N + j * p ^ (N + 1) = a.val + (k + p * j) * p ^ N by
          rw [pow_succ']; ring]
    rw [hlhs, mul_comm p d, sum_range_mul_eq_double d p (NeZero.pos d)]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    have hdp_dvd : d * p ∣ d * p ^ N := Nat.mul_dvd_mul_left d (dvd_pow_self p (by omega))
    have hmod_chi : ∀ t, χ ((a.val + (r + d * t) * p ^ N : ℕ) : ZMod (d * p)) =
        χ ((a.val + r * p ^ N : ℕ) : ZMod (d * p)) := fun t ↦ by
      congr 1; rw [ZMod.natCast_eq_natCast_iff]
      have hre : a.val + (r + d * t) * p ^ N = (a.val + r * p ^ N) + t * (d * p ^ N) := by ring
      rw [hre]
      simpa using (Nat.ModEq.add_left (a.val + r * p ^ N)
        (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right hdp_dvd t)))
    have hmod_w : ∀ t, ((a.val + (r + d * t) * p ^ N : ℕ) : ZMod p) =
        ((a.val + r * p ^ N : ℕ) : ZMod p) := fun t ↦ by
      have hpN : ((p ^ N : ℕ) : ZMod p) = 0 := by
        rw [ZMod.natCast_eq_zero_iff]; exact dvd_pow_self p (by omega)
      simp only [Nat.cast_add, Nat.cast_mul, hpN, mul_zero, add_zero]
    simp_rw [hmod_chi, hmod_w, ← Finset.mul_sum, ← map_sum, ← Rat.cast_sum]
    congr 2
    have hrlt : a.val + r * p ^ N < d * p ^ N :=
      (add_mul_lt_mul (ZMod.val_lt a) (mem_range.mp hr)).trans_eq (mul_comm _ _)
    have hcomp := (klMazurMass_props (p := p) (M := d * p ^ N) hp2
      (hcd.mul_right (hcp.pow_right N))).2.2 hcp ((a.val + r * p ^ N : ℕ) : ZMod (d * p ^ N))
    rw [ZMod.val_natCast_of_lt hrlt] at hcomp
    have hmp : d * p ^ N * p = d * p ^ (N + 1) := by rw [pow_succ, mul_assoc]
    have hcast_mm : ∀ (N₁ N₂ : ℕ), N₁ = N₂ → ∀ m : ℕ,
        klMazurMass N₁ c (m : ZMod N₁) = klMazurMass N₂ c (m : ZMod N₂) := by
      rintro N₁ _ rfl _; rfl
    have hsum_eq : ∑ t ∈ range p, klMazurMass (d * p ^ (N + 1)) c
        ((a.val + (r + d * t) * p ^ N : ℕ) : ZMod (d * p ^ (N + 1))) =
        ∑ t ∈ range p, klMazurMass (d * p ^ N * p) c
          ((a.val + r * p ^ N + t * (d * p ^ N) : ℕ) : ZMod (d * p ^ N * p)) :=
      Finset.sum_congr rfl fun t _ ↦ by
        rw [show a.val + (r + d * t) * p ^ N = a.val + r * p ^ N + t * (d * p ^ N) by ring]
        exact hcast_mm _ _ hmp.symm _
    rw [hsum_eq, hcomp]

/-- Unit-group Riemann sum on $\mathbb{Z}_p^\times$ against a family
$\nu_N : \mathbb{Z}/p^N\mathbb{Z} \to K$. -/
def klUnitRiemannSum (p : ℕ) [Fact p.Prime] {K : Type*} [CommRing K]
    (ν : ∀ N : ℕ, ZMod (p ^ N) → K) (f : ℤ_[p] → K) (N : ℕ) : K :=
  ∑ a ∈ (range (p ^ N)).filter (fun a ↦ ¬p ∣ a), f (a : ℤ_[p]) * ν N (a : ZMod (p ^ N))

/-- Unfolding formula for the unit-group Riemann sum on $\mathbb{Z}_p^\times$. -/
theorem klUnitRiemannSum_eq (p : ℕ) [Fact p.Prime] {K : Type*} [CommRing K]
    (ν : ∀ N : ℕ, ZMod (p ^ N) → K) (f : ℤ_[p] → K) (N : ℕ) :
    klUnitRiemannSum p ν f N =
      ∑ a ∈ (range (p ^ N)).filter (fun a ↦ ¬p ∣ a), f (a : ℤ_[p]) * ν N (a : ZMod (p ^ N)) := by
  unfold klUnitRiemannSum; rfl

/-- Unit-group Riemann integral $\int_{\mathbb{Z}_p^\times} f(x)\, d\nu(x) \in K$. -/
def klUnitIntegral (p : ℕ) [Fact p.Prime] {K : Type*} [NormedField K]
    (ν : ∀ N : ℕ, ZMod (p ^ N) → K) (f : ℤ_[p] → K) : K :=
  limUnder atTop (klUnitRiemannSum p ν f)

/-- Convergence and norm bound for unit-group integrals against any bounded norm-compatible
family $\nu$ (compatible for $N \ge 1$). -/
theorem klUnitIntegral_tendsto_and_norm_le {p : ℕ} [Fact p.Prime] {K : Type*} [NormedField K]
    [IsUltrametricDist K] [CompleteSpace K] {ν : ∀ N : ℕ, ZMod (p ^ N) → K}
    (hbound : ∀ N a, ‖ν N a‖ ≤ 1)
    (hcompat : ∀ N ≥ 1, ∀ a : ZMod (p ^ N),
      ∑ j ∈ range p, ν (N + 1) ((a.val + j * p ^ N : ℕ) : ZMod (p ^ (N + 1))) = ν N a)
    {f : ℤ_[p] → K} (hf : Continuous f) :
    Tendsto (klUnitRiemannSum p ν f) atTop (𝓝 (klUnitIntegral p ν f)) ∧
      ∀ {B : ℝ}, 0 ≤ B → (∀ x, ‖f x‖ ≤ B) → ‖klUnitIntegral p ν f‖ ≤ B := by
  have hp : p.Prime := Fact.out
  have hcauchy : CauchySeq (klUnitRiemannSum p ν f) := by
    have huc : UniformContinuous f := CompactSpace.uniformContinuous_of_continuous hf
    rw [Metric.cauchySeq_iff]; intro ε hε
    obtain ⟨δ, hδ, hδ_spec⟩ := Metric.uniformContinuous_iff.mp huc ε hε
    obtain ⟨N₀, hN₀⟩ := PadicInt.exists_pow_neg_lt (p := p) hδ
    have hstep : ∀ k, max N₀ 1 ≤ k →
        ‖klUnitRiemannSum p ν f (k + 1) - klUnitRiemannSum p ν f k‖ < ε := fun k hk ↦ by
      have hk1 : 1 ≤ k := le_trans (le_max_right N₀ 1) hk
      have _ : NeZero (p ^ k) := ⟨pow_ne_zero k hp.ne_zero⟩
      have _ : NeZero (p ^ (k + 1)) := ⟨pow_ne_zero (k + 1) hp.ne_zero⟩
      have hre : klUnitRiemannSum p ν f (k + 1) =
          ∑ a ∈ (range (p ^ k)).filter (fun a ↦ ¬p ∣ a), ∑ j ∈ range p,
            f ((a + j * p ^ k : ℕ) : ℤ_[p]) *
              ν (k + 1) ((a + j * p ^ k : ℕ) : ZMod (p ^ (k + 1))) := by
        unfold klUnitRiemannSum
        have hrg : range (p ^ (k + 1)) = range (p ^ k * p) := by rw [pow_succ]
        rw [hrg, Finset.sum_filter, sum_range_mul_eq_double (p ^ k) p (pow_pos hp.pos k),
          Finset.sum_filter]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        have hdvd_iff : ∀ j, p ∣ a + p ^ k * j ↔ p ∣ a := fun j ↦
          Nat.dvd_add_left (dvd_mul_of_dvd_left (dvd_pow_self p (by omega)) j)
        by_cases hpa : p ∣ a
        · rw [ite_eq_right (not_not.mpr hpa)]
          exact Finset.sum_eq_zero fun j _ ↦ ite_eq_right (not_not.mpr ((hdvd_iff j).mpr hpa))
        · rw [ite_eq_left hpa]
          exact Finset.sum_congr rfl fun j _ ↦ by
            rw [ite_eq_left (mt (hdvd_iff j).mp hpa), mul_comm (p ^ k) j]
      have hbase : klUnitRiemannSum p ν f k =
          ∑ a ∈ (range (p ^ k)).filter (fun a ↦ ¬p ∣ a), ∑ j ∈ range p,
            f (a : ℤ_[p]) * ν (k + 1) ((a + j * p ^ k : ℕ) : ZMod (p ^ (k + 1))) := by
        unfold klUnitRiemannSum
        refine Finset.sum_congr rfl fun a ha ↦ ?_
        rw [← Finset.mul_sum]; congr 1
        have hc := (hcompat k hk1 (a : ZMod (p ^ k))).symm
        rwa [ZMod.val_natCast_of_lt (mem_range.mp (mem_filter.mp ha).1)] at hc
      rw [hre, hbase, ← Finset.sum_sub_distrib]
      have hle_t : ∀ a ∈ (range (p ^ k)).filter (fun a ↦ ¬p ∣ a), ∀ j ∈ range p,
          ‖f ((a + j * p ^ k : ℕ) : ℤ_[p]) *
              ν (k + 1) ((a + j * p ^ k : ℕ) : ZMod (p ^ (k + 1))) -
            f (a : ℤ_[p]) * ν (k + 1) ((a + j * p ^ k : ℕ) : ZMod (p ^ (k + 1)))‖ < ε := by
        intro a _ j _
        rw [← sub_mul, norm_mul]
        refine (mul_le_of_le_one_right (norm_nonneg _) (hbound _ _)).trans_lt ?_
        rw [← dist_eq_norm]; apply hδ_spec
        rw [dist_eq_norm, Nat.cast_add, Nat.cast_mul, add_sub_cancel_left, norm_mul,
          Nat.cast_pow, PadicInt.norm_p_pow]
        have hkN₀ : N₀ ≤ k := le_trans (le_max_left N₀ 1) hk
        exact ((mul_le_of_le_one_left (zpow_nonneg (Nat.cast_nonneg p) _)
          (PadicInt.norm_le_one _)).trans
          (zpow_le_zpow_right₀ (by exact_mod_cast hp.one_le) (by omega))).trans_lt hN₀
      by_cases hne : ((range (p ^ k)).filter (fun a ↦ ¬p ∣ a)).Nonempty
      · obtain ⟨a₀, ha₀, hmax⟩ := Finset.exists_max_image ((range (p ^ k)).filter (fun a ↦ ¬p ∣ a))
          (fun a ↦ ‖∑ j ∈ range p, f ((a + j * p ^ k : ℕ) : ℤ_[p]) *
              ν (k + 1) ((a + j * p ^ k : ℕ) : ZMod (p ^ (k + 1))) -
            ∑ j ∈ range p, f (a : ℤ_[p]) *
              ν (k + 1) ((a + j * p ^ k : ℕ) : ZMod (p ^ (k + 1)))‖) hne
        refine (IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _)
          hmax).trans_lt ?_
        rw [← Finset.sum_sub_distrib]
        obtain ⟨j₀, hj₀, hmaxj⟩ := Finset.exists_max_image (range p)
          (fun j ↦ ‖f ((a₀ + j * p ^ k : ℕ) : ℤ_[p]) *
              ν (k + 1) ((a₀ + j * p ^ k : ℕ) : ZMod (p ^ (k + 1))) -
            f (a₀ : ℤ_[p]) * ν (k + 1) ((a₀ + j * p ^ k : ℕ) : ZMod (p ^ (k + 1)))‖)
          ⟨0, mem_range.mpr hp.pos⟩
        exact (IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _)
          hmaxj).trans_lt (hle_t a₀ ha₀ j₀ hj₀)
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty, norm_zero]; exact hε
    have htele : ∀ a b, max N₀ 1 ≤ a → a ≤ b →
        ‖klUnitRiemannSum p ν f b - klUnitRiemannSum p ν f a‖ < ε := by
      intro a b ha hab
      induction b with
      | zero => omega
      | succ k ih =>
        by_cases hka : a = k + 1
        · subst hka; simpa using hε
        · rw [show klUnitRiemannSum p ν f (k + 1) - klUnitRiemannSum p ν f a =
            (klUnitRiemannSum p ν f (k + 1) - klUnitRiemannSum p ν f k) +
            (klUnitRiemannSum p ν f k - klUnitRiemannSum p ν f a) by ring]
          exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt
            (max_lt (hstep k (ha.trans (by omega))) (ih (by omega)))
    refine ⟨max N₀ 1, fun m hm n hn ↦ ?_⟩
    rw [dist_eq_norm]
    rcases le_total m n with hmn | hnm
    · rw [← norm_neg, neg_sub]; exact htele m n hm hmn
    · exact htele n m hn hnm
  have ht := tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete hcauchy)
  refine ⟨ht, fun hB hfB ↦ le_of_tendsto ht.norm (Eventually.of_forall fun N ↦
    IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hB fun a _ ↦
      by rw [norm_mul]; exact (mul_le_of_le_one_right (norm_nonneg _) (hbound N _)).trans (hfB _))⟩

/-! ### 2. Iwasawa Power Series $G_\chi(T) \in \mathcal{O}_K\llbracket T \rrbracket$ -/

/-- The regularized Iwasawa power series $G_{\chi, c}(T) \in \mathcal{O}_K\llbracket T \rrbracket$
for a character $\chi$ of modulus $d p$ ($\gcd(d, p) = 1$, $\gcd(c, d p) = 1$):
$$[T^k] G_{\chi, c}(T) = -\int_{\mathbb{Z}_p^\times} \binom{-\gamma(x)}{k}\, d\nu_{\chi, c}(x).$$ -/
def klIwasawaRegSeries (p : ℕ) [Fact p.Prime] {K : Type*} [NormedField K] [IsUltrametricDist K]
    [CompleteSpace K] [NormedAlgebra ℚ_[p] K] (hp2 : p ≠ 2) {d : ℕ} [NeZero d]
    (χ : DirichletCharacter K (d * p)) (hχ_int : ∀ x, ‖χ x‖ ≤ 1)
    {c : ℕ} (hcd : Nat.Coprime c d) (hcp : Nat.Coprime c p) :
    PowerSeries (klIntSubring K) :=
  PowerSeries.mk fun k ↦
    ⟨-klUnitIntegral p (klCharMass p hp2 χ c) (fun x ↦
      algebraMap ℚ_[p] K ((mahler k (-(klIwasawaCoord p hp2 x)) : ℤ_[p]) : ℚ_[p])), by
      change ‖-klUnitIntegral p (klCharMass p hp2 χ c) (fun x ↦
        algebraMap ℚ_[p] K ((mahler k (-(klIwasawaCoord p hp2 x)) : ℤ_[p]) : ℚ_[p]))‖ ≤ 1
      rw [norm_neg]
      have hc_k : Continuous (fun x : ℤ_[p] ↦
          algebraMap ℚ_[p] K ((mahler k (-(klIwasawaCoord p hp2 x)) : ℤ_[p]) : ℚ_[p])) :=
        (continuous_algebraMap ℚ_[p] K).comp (padicInt_continuous_coe.comp
          ((mahler k).continuous.comp (klIwasawaCoord_props hp2).2.2.2.neg))
      have hp_m := klCharMass_props hp2 χ hχ_int hcd hcp
      exact (klUnitIntegral_tendsto_and_norm_le hp_m.1 hp_m.2 hc_k).2 zero_le_one fun x ↦ by
        rw [norm_algebraMap', PadicInt.norm_coe]; exact PadicInt.norm_le_one _⟩

/-- The smoothing power series $H_{\chi, c}(T) = 1 - \chi(c) \langle c \rangle (1 + T)^{-\gamma(c)}
\in \mathcal{O}_K\llbracket T \rrbracket$ satisfying
$H_{\chi, c}((1 + p)^s - 1) = 1 - \chi(c) \langle c \rangle^{1 - s}$. -/
def klSmoothingSeries (p : ℕ) [Fact p.Prime] {K : Type*} [NormedField K] [IsUltrametricDist K]
    [NormedAlgebra ℚ_[p] K] (hp2 : p ≠ 2) {d : ℕ} (χ : DirichletCharacter K (d * p))
    (hχ_int : ∀ x, ‖χ x‖ ≤ 1) (c : ℕ) : PowerSeries (klIntSubring K) :=
  1 - PowerSeries.C ⟨χ (c : ZMod (d * p)) *
        algebraMap ℚ_[p] K ((klDiamond p hp2 (c : ℤ_[p]) : ℤ_[p]) : ℚ_[p]), by
        change ‖χ (c : ZMod (d * p)) *
          algebraMap ℚ_[p] K ((klDiamond p hp2 (c : ℤ_[p]) : ℤ_[p]) : ℚ_[p])‖ ≤ 1
        rw [norm_mul, norm_algebraMap', PadicInt.norm_coe]
        exact (mul_le_of_le_one_left (norm_nonneg _) (hχ_int _)).trans
          (PadicInt.norm_le_one _)⟩ *
    PowerSeries.mk fun k ↦
      ⟨algebraMap ℚ_[p] K ((mahler k (-(klIwasawaCoord p hp2 (c : ℤ_[p]))) : ℤ_[p]) : ℚ_[p]), by
        change ‖algebraMap ℚ_[p] K
          ((mahler k (-(klIwasawaCoord p hp2 (c : ℤ_[p]))) : ℤ_[p]) : ℚ_[p])‖ ≤ 1
        rw [norm_algebraMap', PadicInt.norm_coe]; exact PadicInt.norm_le_one _⟩

/-- Evaluation of $G_{\chi, c}(T)$ and $H_{\chi, c}(T)$ at $T = (1 + p)^s - 1$, plus
invertibility of $H_{\chi, c}(T)$ in $\mathcal{O}_K\llbracket T \rrbracket$ whenever
$\|1 - \chi(c)\| = 1$. -/
theorem klIwasawaSeries_eval_and_unit {p : ℕ} [Fact p.Prime] {K : Type*} [NormedField K]
    [IsUltrametricDist K] [CompleteSpace K] [NormedAlgebra ℚ_[p] K] (hp2 : p ≠ 2) {d : ℕ}
    [NeZero d] (χ : DirichletCharacter K (d * p)) (hχ_int : ∀ x, ‖χ x‖ ≤ 1)
    {c : ℕ} (hcd : Nat.Coprime c d) (hcp : Nat.Coprime c p) :
    (∀ s : ℤ_[p], klSeriesEval (klIwasawaRegSeries p hp2 χ hχ_int hcd hcp)
        (algebraMap ℚ_[p] K ((klPadicPow p (klTopoGen p) s - 1 : ℤ_[p]) : ℚ_[p])) =
      -klUnitIntegral p (klCharMass p hp2 χ c)
        (fun x ↦ algebraMap ℚ_[p] K ((klPadicPow p (klDiamond p hp2 x) (-s) : ℤ_[p]) : ℚ_[p]))) ∧
    (∀ s : ℤ_[p], klSeriesEval (klSmoothingSeries p hp2 χ hχ_int c)
        (algebraMap ℚ_[p] K ((klPadicPow p (klTopoGen p) s - 1 : ℤ_[p]) : ℚ_[p])) =
      1 - χ (c : ZMod (d * p)) *
        algebraMap ℚ_[p] K
          ((klPadicPow p (klDiamond p hp2 (c : ℤ_[p])) (1 - s) : ℤ_[p]) : ℚ_[p])) ∧
    (‖1 - χ (c : ZMod (d * p))‖ = 1 → IsUnit (klSmoothingSeries p hp2 χ hχ_int c)) := by
  have hp : p.Prime := Fact.out
  have hu : ‖klTopoGen p - 1‖ ≤ (p : ℝ)⁻¹ := by rw [klTopoGen_sub_one, PadicInt.norm_p]
  have hpow_mul : ∀ a b : ℤ_[p], klPadicPow p (klPadicPow p (klTopoGen p) a) b =
      klPadicPow p (klTopoGen p) (a * b) := fun a b ↦ by
    have ha_le : ‖klPadicPow p (klTopoGen p) a - 1‖ ≤ (p : ℝ)⁻¹ := by
      have h := (klPadicPow_props hp2 hu).2.2.2 a 0
      rw [show klPadicPow p (klTopoGen p) 0 = 1 by
        simpa using (klPadicPow_props hp2 hu).2.1 0, sub_zero] at h
      exact h.trans
        (mul_le_of_le_one_right (inv_nonneg.mpr (Nat.cast_nonneg p)) (PadicInt.norm_le_one a))
    refine congrFun ((klPadicPow_props hp2 ha_le).1.ext_on PadicInt.denseRange_natCast
      ((klPadicPow_props hp2 hu).1.comp (continuous_const.mul continuous_id)) ?_) b
    rintro _ ⟨n, rfl⟩
    change klPadicPow p (klPadicPow p (klTopoGen p) a) (n : ℤ_[p]) =
      klPadicPow p (klTopoGen p) (a * (n : ℤ_[p]))
    rw [(klPadicPow_props hp2 ha_le).2.1]
    induction n with
    | zero => simpa using ((klPadicPow_props hp2 hu).2.1 0).symm
    | succ m ih =>
      rw [pow_succ, ih, ← (klPadicPow_props hp2 hu).2.2.1, Nat.cast_succ, mul_add, mul_one]
  have hexp_pt : ∀ (s x : ℤ_[p]), ‖x‖ = 1 →
      klPadicPow p (klDiamond p hp2 x) (-s) =
        ∑' k : ℕ, mahler k (-(klIwasawaCoord p hp2 x)) * (klPadicPow p (klTopoGen p) s - 1) ^ k :=
    fun s x hx ↦ by
      rw [← (klIwasawaCoord_props hp2).1 hx, hpow_mul, mul_neg, mul_comm, ← mul_neg, ← hpow_mul,
        klPadicPow_eq_tsum]
  have hc1 : ‖(c : ℤ_[p])‖ = 1 := PadicInt.norm_natCast_eq_one_iff.mpr hcp.symm
  refine ⟨fun s ↦ ?_, fun s ↦ ?_, fun h1χ ↦ ?_⟩
  · set t₀ := klPadicPow p (klTopoGen p) s - 1
    have ht₀_lt : ‖t₀‖ < 1 := by
      have h := (klPadicPow_props hp2 hu).2.2.2 s 0
      rw [show klPadicPow p (klTopoGen p) 0 = 1 by
        simpa using (klPadicPow_props hp2 hu).2.1 0, sub_zero] at h
      exact (h.trans (mul_le_of_le_one_right (inv_nonneg.mpr (Nat.cast_nonneg p))
        (PadicInt.norm_le_one s))).trans_lt (inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.one_lt))
    set t : K := algebraMap ℚ_[p] K (t₀ : ℚ_[p])
    have ht_lt : ‖t‖ < 1 := by simpa [t, norm_algebraMap', PadicInt.norm_coe] using ht₀_lt
    have hmp := klCharMass_props hp2 χ hχ_int hcd hcp
    let gk : ℕ → ℤ_[p] → K := fun k x ↦
      algebraMap ℚ_[p] K ((mahler k (-(klIwasawaCoord p hp2 x)) : ℤ_[p]) : ℚ_[p])
    have hck : ∀ k, Continuous (gk k) := fun k ↦
      (continuous_algebraMap ℚ_[p] K).comp (padicInt_continuous_coe.comp
        ((mahler k).continuous.comp (klIwasawaCoord_props hp2).2.2.2.neg))
    have hcrhs : Continuous (fun x : ℤ_[p] ↦
        algebraMap ℚ_[p] K ((klPadicPow p (klDiamond p hp2 x) (-s) : ℤ_[p]) : ℚ_[p])) := by
      refine (continuous_algebraMap ℚ_[p] K).comp (padicInt_continuous_coe.comp ?_)
      rw [continuous_iff_continuousAt]; intro x
      by_cases hx : ‖x‖ = 1
      · have hsub : Continuous (fun y : ℤ_[p] ↦
            ∑' k, mahler k (-(klIwasawaCoord p hp2 y)) * t₀ ^ k) :=
          continuous_tsum (fun k ↦ ((mahler k).continuous.comp
            (klIwasawaCoord_props hp2).2.2.2.neg).mul continuous_const)
            (summable_geometric_of_lt_one (norm_nonneg _) ht₀_lt) fun k _ ↦ by
              rw [norm_mul, norm_pow]
              exact mul_le_of_le_one_left (pow_nonneg (norm_nonneg _) _) (PadicInt.norm_le_one _)
        exact hsub.continuousAt.congr
          (Filter.eventually_of_mem ((isOpen_padicUnit p).mem_nhds hx) fun y hy ↦
            (hexp_pt s y (Set.mem_ofPred_eq.mp hy)).symm)
      · have hxlt : ‖x‖ < 1 := lt_of_le_of_ne (PadicInt.norm_le_one x) hx
        exact (continuousAt_const (y := klPadicPow p 0 (-s))).congr
          (Filter.eventually_of_mem ((isOpen_lt continuous_norm continuous_const).mem_nhds hxlt)
            fun y hy ↦ by
              dsimp only
              rw [klDiamond_eq_zero_of_lt_one hp2 (Set.mem_ofPred_eq.mp hy)])
    have hsum_t : Summable (fun k ↦ ((PowerSeries.coeff k
        (klIwasawaRegSeries p hp2 χ hχ_int hcd hcp) : klIntSubring K) : K) * t ^ k) :=
      NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero <| by
        rw [tendsto_zero_iff_norm_tendsto_zero, Nat.cofinite_eq_atTop]
        refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ by
          rw [norm_mul, norm_pow]; exact mul_le_of_le_one_left (pow_nonneg (norm_nonneg _) _)
            (PowerSeries.coeff k (klIwasawaRegSeries p hp2 χ hχ_int hcd hcp)).2)
          (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) ht_lt)
    refine tendsto_nhds_unique hsum_t.hasSum.tendsto_sum_nat ?_
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨M₀, hM₀⟩ := (Metric.tendsto_atTop.mp
      (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) ht_lt)) ε hε
    refine ⟨M₀, fun M hM ↦ ?_⟩
    have hcsum := continuous_sum_finset (range M) (fun k x ↦ gk k x * t ^ k)
      fun k _ ↦ (hck k).mul continuous_const
    have hlin : ∑ k ∈ range M, ((PowerSeries.coeff k
        (klIwasawaRegSeries p hp2 χ hχ_int hcd hcp) : klIntSubring K) : K) * t ^ k =
        -klUnitIntegral p (klCharMass p hp2 χ c) (fun x ↦ ∑ k ∈ range M, gk k x * t ^ k) := by
      have ht1 := tendsto_sum_finset (range M)
        (fun k N ↦ (-klUnitRiemannSum p (klCharMass p hp2 χ c) (gk k) N) * t ^ k)
        (fun k ↦ (-klUnitIntegral p (klCharMass p hp2 χ c) (gk k)) * t ^ k)
        fun k _ ↦ ((klUnitIntegral_tendsto_and_norm_le hmp.1 hmp.2 (hck k)).1.neg).mul_const (t ^ k)
      have ht2 := (klUnitIntegral_tendsto_and_norm_le hmp.1 hmp.2 hcsum).1.neg
      simpa [klIwasawaRegSeries, gk] using tendsto_nhds_unique ht1 (ht2.congr fun N ↦ by
        unfold klUnitRiemannSum; simp only [neg_mul, Finset.sum_neg_distrib, Finset.sum_mul]
        rw [Finset.sum_comm]; congr 1
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring)
    rw [hlin, dist_eq_norm, neg_sub_neg]
    have hsub_i : klUnitIntegral p (klCharMass p hp2 χ c)
        (fun x ↦ algebraMap ℚ_[p] K ((klPadicPow p (klDiamond p hp2 x) (-s) : ℤ_[p]) : ℚ_[p])) -
        klUnitIntegral p (klCharMass p hp2 χ c) (fun x ↦ ∑ k ∈ range M, gk k x * t ^ k) =
        klUnitIntegral p (klCharMass p hp2 χ c)
          (fun x ↦ algebraMap ℚ_[p] K ((klPadicPow p (klDiamond p hp2 x) (-s) : ℤ_[p]) : ℚ_[p]) -
            ∑ k ∈ range M, gk k x * t ^ k) :=
      tendsto_nhds_unique ((klUnitIntegral_tendsto_and_norm_le hmp.1 hmp.2 hcrhs).1.sub
          (klUnitIntegral_tendsto_and_norm_le hmp.1 hmp.2 hcsum).1)
        ((klUnitIntegral_tendsto_and_norm_le hmp.1 hmp.2 (hcrhs.sub hcsum)).1.congr fun N ↦ by
          unfold klUnitRiemannSum; rw [← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun _ _ ↦ by simp only [Pi.sub_apply]; ring)
    rw [hsub_i]
    have hM_lt : ‖t‖ ^ M < ε := by
      have h := hM₀ M hM
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg (pow_nonneg (norm_nonneg _) M)] at h
    refine (le_of_tendsto (klUnitIntegral_tendsto_and_norm_le hmp.1 hmp.2 (hcrhs.sub hcsum)).1.norm
      (Eventually.of_forall fun N ↦
        IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (pow_nonneg (norm_nonneg _) M)
          fun a ha ↦ ?_)).trans_lt hM_lt
    rw [norm_mul]
    refine (mul_le_of_le_one_right (norm_nonneg _) (hmp.1 N _)).trans ?_
    have ha1 : ‖(a : ℤ_[p])‖ = 1 :=
      PadicInt.norm_natCast_eq_one_iff.mpr (hp.coprime_iff_not_dvd.mpr (mem_filter.mp ha).2)
    have htail_e : ((klPadicPow p (klDiamond p hp2 (a : ℤ_[p])) (-s) : ℤ_[p]) : ℚ_[p]) -
        ∑ k ∈ range M, ((mahler k (-(klIwasawaCoord p hp2 (a : ℤ_[p]))) : ℤ_[p]) : ℚ_[p]) *
          (t₀ : ℚ_[p]) ^ k =
        ((∑' k, mahler (k + M) (-(klIwasawaCoord p hp2 (a : ℤ_[p]))) *
          t₀ ^ (k + M) : ℤ_[p]) : ℚ_[p]) := by
      have h1 := congrArg (fun z : ℤ_[p] ↦ (z : ℚ_[p]))
        ((hexp_pt s (a : ℤ_[p]) ha1).trans
          ((klPadicPow_summable_aux ht₀_lt _).sum_add_tsum_nat_add M).symm)
      simp only [PadicInt.coe_add, PadicInt.coe_sum, PadicInt.coe_mul, PadicInt.coe_pow] at h1
      linear_combination h1
    change ‖algebraMap ℚ_[p] K
        ((klPadicPow p (klDiamond p hp2 (a : ℤ_[p])) (-s) : ℤ_[p]) : ℚ_[p]) -
      ∑ k ∈ range M, gk k (a : ℤ_[p]) * t ^ k‖ ≤ ‖t‖ ^ M
    rw [show algebraMap ℚ_[p] K
          ((klPadicPow p (klDiamond p hp2 (a : ℤ_[p])) (-s) : ℤ_[p]) : ℚ_[p]) -
        ∑ k ∈ range M, gk k (a : ℤ_[p]) * t ^ k = algebraMap ℚ_[p] K
          ((∑' k, mahler (k + M) (-(klIwasawaCoord p hp2 (a : ℤ_[p]))) *
            t₀ ^ (k + M) : ℤ_[p]) : ℚ_[p]) by
        rw [← htail_e, map_sub, map_sum]; congr 1
        exact Finset.sum_congr rfl fun k _ ↦ by simp [gk, t],
      norm_algebraMap', PadicInt.norm_coe]
    refine IsUltrametricDist.norm_tsum_le_of_forall_le fun k ↦ ?_
    rw [norm_mul, norm_pow]
    refine (mul_le_of_le_one_left (pow_nonneg (norm_nonneg _) _) (PadicInt.norm_le_one _)).trans ?_
    rw [show ‖t₀‖ = ‖t‖ by simp [t, norm_algebraMap', PadicInt.norm_coe]]
    exact pow_le_pow_of_le_one (norm_nonneg _) ht_lt.le (Nat.le_add_left M k)
  · set t₀ := klPadicPow p (klTopoGen p) s - 1
    have ht₀_lt : ‖t₀‖ < 1 := by
      have h := (klPadicPow_props hp2 hu).2.2.2 s 0
      rw [show klPadicPow p (klTopoGen p) 0 = 1 by
        simpa using (klPadicPow_props hp2 hu).2.1 0, sub_zero] at h
      exact (h.trans (mul_le_of_le_one_right (inv_nonneg.mpr (Nat.cast_nonneg p))
        (PadicInt.norm_le_one s))).trans_lt (inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.one_lt))
    set t : K := algebraMap ℚ_[p] K (t₀ : ℚ_[p])
    have ht_lt : ‖t‖ < 1 := by simpa [t, norm_algebraMap', PadicInt.norm_coe] using ht₀_lt
    let S₁ : PowerSeries (klIntSubring K) := PowerSeries.mk fun k ↦
      ⟨algebraMap ℚ_[p] K ((mahler k (-(klIwasawaCoord p hp2 (c : ℤ_[p]))) : ℤ_[p]) : ℚ_[p]), by
        change ‖algebraMap ℚ_[p] K
          ((mahler k (-(klIwasawaCoord p hp2 (c : ℤ_[p]))) : ℤ_[p]) : ℚ_[p])‖ ≤ 1
        rw [norm_algebraMap', PadicInt.norm_coe]; exact PadicInt.norm_le_one _⟩
    have hS₁ : klSeriesEval S₁ t = algebraMap ℚ_[p] K
        ((klPadicPow p (klDiamond p hp2 (c : ℤ_[p])) (-s) : ℤ_[p]) : ℚ_[p]) := by
      rw [hexp_pt s (c : ℤ_[p]) hc1]
      have hsum_z := klPadicPow_summable_aux ht₀_lt (-(klIwasawaCoord p hp2 (c : ℤ_[p])))
      have hsum_K : Summable (fun k ↦ ((PowerSeries.coeff k S₁ : klIntSubring K) : K) * t ^ k) :=
        NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero <| by
          rw [tendsto_zero_iff_norm_tendsto_zero, Nat.cofinite_eq_atTop]
          refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ by
            rw [norm_mul, norm_pow]; exact mul_le_of_le_one_left (pow_nonneg (norm_nonneg _) _)
              (PowerSeries.coeff k S₁).2)
            (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) ht_lt)
      have hlim_z := ((continuous_algebraMap ℚ_[p] K).comp
        padicInt_continuous_coe).continuousAt.tendsto.comp hsum_z.hasSum.tendsto_sum_nat
      have hlim_z' : Tendsto (fun n ↦ ∑ k ∈ range n,
          ((PowerSeries.coeff k S₁ : klIntSubring K) : K) * t ^ k) atTop
          (𝓝 (algebraMap ℚ_[p] K ((∑' k : ℕ, mahler k (-(klIwasawaCoord p hp2 (c : ℤ_[p]))) *
            t₀ ^ k : ℤ_[p]) : ℚ_[p]))) :=
        hlim_z.congr fun n ↦ by
          simp only [Function.comp_apply, PadicInt.coe_sum, map_sum, PadicInt.coe_mul,
            PadicInt.coe_pow, map_mul, map_pow, S₁, t, t₀, PowerSeries.coeff_mk]
      exact tendsto_nhds_unique hsum_K.hasSum.tendsto_sum_nat hlim_z'
    have hpow1 : klDiamond p hp2 (c : ℤ_[p]) * klPadicPow p (klDiamond p hp2 (c : ℤ_[p])) (-s) =
        klPadicPow p (klDiamond p hp2 (c : ℤ_[p])) (1 - s) := by
      have hdc := (klDiamond_props hp2).2.1 hc1
      rw [show (1 - s : ℤ_[p]) = (1 : ℤ_[p]) + (-s) by ring, (klPadicPow_props hp2 hdc).2.2.1]
      simpa using congrArg (· * klPadicPow p (klDiamond p hp2 (c : ℤ_[p])) (-s))
        ((klPadicPow_props hp2 hdc).2.1 1).symm
    have hsub_eval : ∀ (A B : PowerSeries (klIntSubring K)),
        klSeriesEval (A - B) t = klSeriesEval A t - klSeriesEval B t := fun A B ↦ by
      have hsum : ∀ H : PowerSeries (klIntSubring K),
          Summable (fun k ↦ ((PowerSeries.coeff k H : klIntSubring K) : K) * t ^ k) := fun H ↦
        NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero <| by
          rw [tendsto_zero_iff_norm_tendsto_zero, Nat.cofinite_eq_atTop]
          refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ by
            rw [norm_mul, norm_pow]; exact mul_le_of_le_one_left (pow_nonneg (norm_nonneg _) _)
              (PowerSeries.coeff k H).2)
            (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) ht_lt)
      rw [klSeriesEval, klSeriesEval, klSeriesEval, ← (hsum A).tsum_sub (hsum B)]
      exact tsum_congr fun k ↦ by
        rw [map_sub, show ((PowerSeries.coeff k A - PowerSeries.coeff k B : klIntSubring K) : K) =
          ((PowerSeries.coeff k A : klIntSubring K) : K) -
          ((PowerSeries.coeff k B : klIntSubring K) : K) from
            map_sub (klIntSubring K).subtype _ _, sub_mul]
    have h1eval : klSeriesEval (1 : PowerSeries (klIntSubring K)) t = 1 := by
      rw [klSeriesEval, tsum_eq_single 0 (fun k hk ↦ by simp [PowerSeries.coeff_one, hk])]; simp
    have hCeval : ∀ a : klIntSubring K, klSeriesEval (PowerSeries.C a) t = (a : K) := fun a ↦ by
      rw [klSeriesEval, tsum_eq_single 0 (fun k hk ↦ by simp [PowerSeries.coeff_C, hk])]; simp
    unfold klSmoothingSeries
    rw [hsub_eval, h1eval, (klSeriesEval_props _ _).2.2.1 ht_lt, hCeval, hS₁, mul_assoc, ← map_mul,
      ← PadicInt.coe_mul, hpow1]
  · rw [PowerSeries.isUnit_iff_constantCoeff]
    have hc0 : ((PowerSeries.constantCoeff (klSmoothingSeries p hp2 χ hχ_int c) :
        klIntSubring K) : K) =
        1 - χ (c : ZMod (d * p)) *
          algebraMap ℚ_[p] K ((klDiamond p hp2 (c : ℤ_[p]) : ℤ_[p]) : ℚ_[p]) := by
      simp [klSmoothingSeries, mahler_apply]
    have hnorm0 : ‖((PowerSeries.constantCoeff (klSmoothingSeries p hp2 χ hχ_int c) :
        klIntSubring K) : K)‖ = 1 := by
      rw [hc0, show 1 - χ (c : ZMod (d * p)) * algebraMap ℚ_[p] K
          ((klDiamond p hp2 (c : ℤ_[p]) : ℤ_[p]) : ℚ_[p]) =
        (1 - χ (c : ZMod (d * p))) - χ (c : ZMod (d * p)) *
          algebraMap ℚ_[p] K (((klDiamond p hp2 (c : ℤ_[p]) - 1 : ℤ_[p]) : ℚ_[p])) by
          simp only [PadicInt.coe_sub, PadicInt.coe_one, map_sub, map_one]; ring]
      have hlt : ‖-(χ (c : ZMod (d * p)) * algebraMap ℚ_[p] K
          ((klDiamond p hp2 (c : ℤ_[p]) - 1 : ℤ_[p]) : ℚ_[p]))‖ < 1 := by
        rw [norm_neg, norm_mul, norm_algebraMap', PadicInt.norm_coe]
        exact (mul_le_of_le_one_left (norm_nonneg _) (hχ_int _)).trans_lt
          (((klDiamond_props hp2).2.1 hc1).trans_lt
            (inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.one_lt)))
      rw [sub_eq_add_neg,
        IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [h1χ]; exact hlt.ne'),
        h1χ, max_eq_left hlt.le]
    have hne : ((PowerSeries.constantCoeff (klSmoothingSeries p hp2 χ hχ_int c) :
        klIntSubring K) : K) ≠ 0 := by
      intro h0; rw [h0, norm_zero] at hnorm0; norm_num at hnorm0
    refine isUnit_iff_exists_inv.mpr ⟨⟨(((PowerSeries.constantCoeff
        (klSmoothingSeries p hp2 χ hχ_int c) : klIntSubring K) : K))⁻¹, by
          change ‖(((PowerSeries.constantCoeff
            (klSmoothingSeries p hp2 χ hχ_int c) : klIntSubring K) : K))⁻¹‖ ≤ 1
          rw [norm_inv, hnorm0, inv_one]⟩,
      Subtype.ext (mul_inv_cancel₀ hne)⟩

/-- **Exact Iwasawa Power Series $G_\chi(T) \in \mathcal{O}_K\llbracket T \rrbracket$**:
whenever $\|1 - \chi(c)\| = 1$ ($\gcd(c, d p) = 1$),
$G_\chi(T) = G_{\chi, c}(T) \cdot H_{\chi, c}(T)^{-1} \in \mathcal{O}_K\llbracket T \rrbracket$. -/
def klIwasawaSeries (p : ℕ) [Fact p.Prime] {K : Type*} [NormedField K] [IsUltrametricDist K]
    [CompleteSpace K] [NormedAlgebra ℚ_[p] K] (hp2 : p ≠ 2) {d : ℕ} [NeZero d]
    (χ : DirichletCharacter K (d * p)) (hχ_int : ∀ x, ‖χ x‖ ≤ 1)
    {c : ℕ} (hcd : Nat.Coprime c d) (hcp : Nat.Coprime c p)
    (h1χ : ‖1 - χ (c : ZMod (d * p))‖ = 1) : PowerSeries (klIntSubring K) :=
  klIwasawaRegSeries p hp2 χ hχ_int hcd hcp *
    (((klIwasawaSeries_eval_and_unit hp2 χ hχ_int hcd hcp).2.2 h1χ).unit⁻¹ :
      (PowerSeries (klIntSubring K))ˣ)

/-- Fundamental factorization $H_{\chi, c}(T) \cdot G_\chi(T) = G_{\chi, c}(T)$ in
$\mathcal{O}_K\llbracket T \rrbracket$. -/
@[simp]
theorem klIwasawaSeries_mul {p : ℕ} [Fact p.Prime] {K : Type*} [NormedField K] [IsUltrametricDist K]
    [CompleteSpace K] [NormedAlgebra ℚ_[p] K] (hp2 : p ≠ 2) {d : ℕ} [NeZero d]
    (χ : DirichletCharacter K (d * p)) (hχ_int : ∀ x, ‖χ x‖ ≤ 1)
    {c : ℕ} (hcd : Nat.Coprime c d) (hcp : Nat.Coprime c p)
    (h1χ : ‖1 - χ (c : ZMod (d * p))‖ = 1) :
    klSmoothingSeries p hp2 χ hχ_int c * klIwasawaSeries p hp2 χ hχ_int hcd hcp h1χ =
      klIwasawaRegSeries p hp2 χ hχ_int hcd hcp := by
  unfold klIwasawaSeries
  set U := ((klIwasawaSeries_eval_and_unit hp2 χ hχ_int hcd hcp).2.2 h1χ).unit
  change (U : PowerSeries (klIntSubring K)) *
    (_ * ((U⁻¹ : (PowerSeries (klIntSubring K))ˣ) : _)) = _
  rw [mul_left_comm, Units.mul_inv, mul_one]

end IwasawaPowerSeries

end PaperLib.NumberTheory.Automorphic.SiegelThreefold
