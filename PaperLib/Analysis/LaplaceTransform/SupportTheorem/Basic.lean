module

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Exp

import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Blaschke Product and Müntz Block Estimates for Laplace Support Theorems

This module establishes the finite Blaschke product interpolation and Müntz block selection
estimates underlying the Arendt–Batty–Hieber–Neubrander support theorem along separated Müntz
sequences.

## Main declarations

* `MeasureTheory.blaschke_deriv_prod_bound`: exponential upper bound on the reciprocal Blaschke
  derivative product `∏ j ∈ S.erase k, (ν k + ν j) / |ν k - ν j|` for a `1`-separated positive
  sequence `ν`.
* `MeasureTheory.exists_Icc_sum_inv_between`: selects a finite Müntz block `Finset.Icc n₀ n₁`
  above any threshold `L ≥ 1` whose reciprocal sum lies in `[b / 8 - 1 / L, b / 8]`.
* `MeasureTheory.sum_Icc_exp_neg_le`: geometric upper bound on `∑ k ∈ Finset.Icc n₀ n₁, exp (-ν k)`
  for a `1`-separated sequence.
* `MeasureTheory.norm_entire_le_of_blaschke_set`: right-half-plane Cauchy–Blaschke interpolation
  bound for an entire function bounded on `{w | 0 ≤ w.re}` in terms of its values on a finite real
  set `{ν k | k ∈ S}` lying strictly to the right of `2 * x`.
-/

public section

noncomputable section

namespace MeasureTheory

open Set Filter Complex
open scoped Topology Interval

/-! ### Elementary Blaschke Product and Müntz Block Estimates -/

section BlaschkeEstimates

private lemma sep_ge_add_nat {ν : ℕ → ℝ} {δ : ℝ} (hsep : ∀ n, ν n + δ ≤ ν (n + 1)) :
    ∀ n k : ℕ, ν n + (k : ℝ) * δ ≤ ν (n + k) := fun n k ↦ by
  induction k with
  | zero => simp
  | succ k ih => rw [← add_assoc]; push_cast; linarith [hsep (n + k)]

private lemma strictMono_of_sep {ν : ℕ → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hsep : ∀ n, ν n + δ ≤ ν (n + 1)) : StrictMono ν :=
  strictMono_nat_of_lt_succ fun n ↦ by linarith [hsep n]

private lemma pos_of_sep {ν : ℕ → ℝ} {δ : ℝ} (h0 : 0 < ν 0) (hδ : 0 < δ)
    (hsep : ∀ n, ν n + δ ≤ ν (n + 1)) (n : ℕ) : 0 < ν n := by
  have h := sep_ge_add_nat hsep 0 n; rw [zero_add] at h
  have : 0 ≤ (n : ℝ) * δ := by positivity
  linarith

private lemma prod_div_le_exp_of_pos {a : ℝ} (ha : 0 ≤ a) {D : Finset ℕ}
    (hD : ∀ d ∈ D, 0 < d) : ∏ d ∈ D, (a / (d : ℝ)) ≤ Real.exp a := by
  let n := D.card
  let e : Fin n ↪o ℕ := D.orderEmbOfFin rfl
  have he_ge : ∀ i : Fin n, i.val + 1 ≤ e i := by
    intro ⟨i, hi⟩
    induction i with
    | zero => exact hD _ (D.orderEmbOfFin_mem rfl ⟨0, hi⟩)
    | succ i ih =>
      exact Nat.succ_le_of_lt (lt_of_le_of_lt (ih (Nat.lt_of_succ_lt hi))
        (e.strictMono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self i))))
  have hfac_nat : n.factorial ≤ ∏ d ∈ D, d := by
    have hfin : ∏ i : Fin n, (i.val + 1) = n.factorial := by
      rw [← Finset.prod_range_add_one_eq_factorial, ← Fin.prod_univ_eq_prod_range (· + 1) n]
    have himg : Finset.univ.image e = D := by
      ext d; simp only [Finset.mem_image, Finset.mem_univ, true_and]
      refine ⟨fun ⟨i, hi⟩ ↦ hi ▸ D.orderEmbOfFin_mem rfl i, fun hd ↦ ?_⟩
      have hd' : d ∈ Set.range e := by rw [Finset.range_orderEmbOfFin]; exact hd
      exact hd'
    rw [← hfin, ← himg, Finset.prod_image fun _ _ _ _ h ↦ e.injective h]
    exact Finset.prod_le_prod fun i _ ↦ he_ge i
  have hfac_real : (n.factorial : ℝ) ≤ ∏ d ∈ D, (d : ℝ) := by
    rw [← Nat.cast_prod]; exact_mod_cast hfac_nat
  rw [Finset.prod_div_distrib, Finset.prod_const]
  exact (div_le_div_of_nonneg_left (pow_nonneg ha n) (by positivity) hfac_real).trans
    (Real.pow_div_factorial_le_exp a ha n)

/-- Exponential upper bound on the reciprocal Blaschke derivative product for a positive
`1`-separated sequence `ν`. -/
theorem blaschke_deriv_prod_bound {ν : ℕ → ℝ} (h0 : 0 < ν 0)
    (hsep : ∀ n, ν n + 1 ≤ ν (n + 1)) (S : Finset ℕ) (k : ℕ) :
    ∏ j ∈ S.erase k, (ν k + ν j) / |ν k - ν j| ≤
      Real.exp ((5 + 4 * ∑ j ∈ S, 1 / ν j) * ν k) := by
  classical
  have hpos : ∀ n, 0 < ν n := pos_of_sep h0 one_pos hsep
  have hsm : StrictMono ν := strictMono_of_sep one_pos hsep
  have hnn : ∀ j, 0 ≤ (ν k + ν j) / |ν k - ν j| := fun j ↦
    div_nonneg (by linarith [hpos k, hpos j]) (abs_nonneg _)
  set S₁ := (S.erase k).filter fun j ↦ 2 * ν k ≤ ν j
  set S₂ := (S.erase k).filter fun j ↦ j < k
  set S₃ := (S.erase k).filter fun j ↦ k < j ∧ ν j < 2 * ν k
  have hdisj12 : Disjoint S₁ S₂ := Finset.disjoint_left.mpr fun j hj1 hj2 ↦ by
    linarith [hsm (Finset.mem_filter.mp hj2).2, (Finset.mem_filter.mp hj1).2, hpos k]
  have hdisj12_3 : Disjoint (S₁ ∪ S₂) S₃ := Finset.disjoint_left.mpr fun j hj12 hj3 ↦ by
    rcases Finset.mem_union.mp hj12 with hj1 | hj2
    · linarith [(Finset.mem_filter.mp hj1).2, (Finset.mem_filter.mp hj3).2.2]
    · exact Nat.lt_asymm (Finset.mem_filter.mp hj2).2 (Finset.mem_filter.mp hj3).2.1
  have hunion : S.erase k = S₁ ∪ S₂ ∪ S₃ := by
    ext j; simp only [S₁, S₂, S₃, Finset.mem_union, Finset.mem_filter]
    refine ⟨fun hj ↦ ?_, fun h ↦ by rcases h with ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h⟩
    rcases lt_or_gt_of_ne (Finset.mem_erase.mp hj).1 with hlt | hgt
    · exact Or.inl (Or.inr ⟨hj, hlt⟩)
    · rcases le_or_gt (2 * ν k) (ν j) with hge | hlt2
      · exact Or.inl (Or.inl ⟨hj, hge⟩)
      · exact Or.inr ⟨hj, hgt, hlt2⟩
  have h_S₁ : ∏ j ∈ S₁, (ν k + ν j) / |ν k - ν j| ≤ Real.exp (4 * (∑ j ∈ S, 1 / ν j) * ν k) := by
    have h1 : ∏ j ∈ S₁, (ν k + ν j) / |ν k - ν j| ≤ ∏ j ∈ S₁, Real.exp (4 * ν k * (1 / ν j)) := by
      refine Finset.prod_le_prod₀ (fun j _ ↦ hnn j) fun j hj ↦ ?_
      have hge : 2 * ν k ≤ ν j := (Finset.mem_filter.mp hj).2
      have hdp : 0 < ν j - ν k := by linarith [hpos j]
      rw [abs_of_neg (by linarith : ν k - ν j < 0), neg_sub,
        show (ν k + ν j) / (ν j - ν k) = 1 + 2 * ν k / (ν j - ν k) by field_simp [hdp.ne']; ring]
      have h1' : 2 * ν k / (ν j - ν k) ≤ 2 * ν k / (ν j / 2) :=
        div_le_div_of_nonneg_left (by linarith [hpos k]) (by linarith [hpos j]) (by linarith)
      have h2' : 2 * ν k / (ν j / 2) = 4 * ν k * (1 / ν j) := by field_simp [(hpos j).ne']; ring
      linarith [Real.add_one_le_exp (4 * ν k * (1 / ν j))]
    refine h1.trans ?_
    rw [← Real.exp_sum, ← Finset.mul_sum]; apply Real.exp_le_exp.mpr
    have hsum_le : ∑ j ∈ S₁, 1 / ν j ≤ ∑ j ∈ S, 1 / ν j :=
      Finset.sum_le_sum_of_subset_of_nonneg
        ((Finset.filter_subset _ _).trans (Finset.erase_subset _ _))
        fun j _ _ ↦ by have := hpos j; positivity
    nlinarith [hpos k]
  have h_gap : ∀ (T : Finset ℕ) (a : ℝ) (g : ℕ → ℕ), 0 ≤ a → Set.InjOn g T →
      (∀ j ∈ T, 0 < g j ∧ (ν k + ν j) / |ν k - ν j| ≤ a / (g j : ℝ)) →
      ∏ j ∈ T, (ν k + ν j) / |ν k - ν j| ≤ Real.exp a := fun T a g ha hinj hb ↦ by
    refine (Finset.prod_le_prod₀ (fun j _ ↦ hnn j) fun j hj ↦ (hb j hj).2).trans ?_
    rw [← Finset.prod_image (f := fun d : ℕ ↦ a / (d : ℝ)) hinj]
    exact prod_div_le_exp_of_pos ha fun d hd ↦ by
      rcases Finset.mem_image.mp hd with ⟨j, hj, rfl⟩; exact (hb j hj).1
  have h_S₂ : ∏ j ∈ S₂, (ν k + ν j) / |ν k - ν j| ≤ Real.exp (2 * ν k) :=
    h_gap S₂ (2 * ν k) (fun j ↦ k - j) (by linarith [hpos k])
      (fun a ha b hb hab ↦ by
        dsimp only at hab; have := (Finset.mem_filter.mp ha).2
        have := (Finset.mem_filter.mp hb).2; omega) fun j hj ↦ by
      have hlt : j < k := (Finset.mem_filter.mp hj).2
      have hgap := sep_ge_add_nat hsep j (k - j); rw [Nat.add_sub_of_le hlt.le, mul_one] at hgap
      refine ⟨Nat.sub_pos_of_lt hlt, ?_⟩
      rw [abs_of_pos (by linarith [hsm hlt])]
      exact (div_le_div_of_nonneg_right (by linarith [hsm hlt]) (by linarith [hsm hlt])).trans
        (div_le_div_of_nonneg_left (by linarith [hpos k])
          (by exact_mod_cast Nat.sub_pos_of_lt hlt) (by linarith))
  have h_S₃ : ∏ j ∈ S₃, (ν k + ν j) / |ν k - ν j| ≤ Real.exp (3 * ν k) :=
    h_gap S₃ (3 * ν k) (fun j ↦ j - k) (by linarith [hpos k])
      (fun a ha b hb hab ↦ by
        dsimp only at hab; have := (Finset.mem_filter.mp ha).2.1
        have := (Finset.mem_filter.mp hb).2.1; omega) fun j hj ↦ by
      have ⟨hgt, hlt2⟩ := (Finset.mem_filter.mp hj).2
      have hgap := sep_ge_add_nat hsep k (j - k); rw [Nat.add_sub_of_le hgt.le, mul_one] at hgap
      refine ⟨Nat.sub_pos_of_lt hgt, ?_⟩
      rw [abs_of_neg (by linarith [hsm hgt]), neg_sub]
      exact (div_le_div_of_nonneg_right (by linarith) (by linarith [hsm hgt])).trans
        (div_le_div_of_nonneg_left (by linarith [hpos k])
          (by exact_mod_cast Nat.sub_pos_of_lt hgt) (by linarith))
  rw [hunion, Finset.prod_union hdisj12_3, Finset.prod_union hdisj12]
  have h12 := mul_le_mul h_S₁ h_S₂ (Finset.prod_nonneg fun j _ ↦ hnn j) (Real.exp_pos _).le
  refine (mul_le_mul h12 h_S₃ (Finset.prod_nonneg fun j _ ↦ hnn j) (by positivity)).trans_eq ?_
  rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring

/-- For a positive `1`-separated Müntz sequence `ν` with divergent reciprocal sum and parameters
`b ≥ 12`, `L ≥ 1`, there exists a finite index interval `Finset.Icc n₀ n₁` with `L ≤ ν n₀` whose
reciprocal sum lies in `[b / 8 - 1 / L, b / 8]`. -/
theorem exists_Icc_sum_inv_between {ν : ℕ → ℝ} (h0 : 0 < ν 0)
    (hsep : ∀ n, ν n + 1 ≤ ν (n + 1)) (hdiv : ¬ Summable fun n ↦ 1 / ν n)
    {b L : ℝ} (hb : 12 ≤ b) (hL : 1 ≤ L) :
    ∃ n₀ n₁ : ℕ, n₀ ≤ n₁ ∧ L ≤ ν n₀ ∧
      b / 8 - 1 / L ≤ ∑ j ∈ Finset.Icc n₀ n₁, 1 / ν j ∧
      ∑ j ∈ Finset.Icc n₀ n₁, 1 / ν j ≤ b / 8 := by
  classical
  have hpos : ∀ n, 0 < ν n := pos_of_sep h0 one_pos hsep
  let n₀ : ℕ := ⌈L⌉₊
  have hn₀_ge : L ≤ ν n₀ := by
    have h1 := sep_ge_add_nat hsep 0 n₀; rw [zero_add, mul_one] at h1; linarith [Nat.le_ceil L]
  have h_gt : ∃ m : ℕ, n₀ ≤ m ∧ b / 8 < ∑ j ∈ Finset.Icc n₀ m, 1 / ν j := by
    by_contra hno; push Not at hno; apply hdiv
    refine summable_of_sum_range_le (c := (∑ j ∈ Finset.range n₀, 1 / ν j) + b / 8)
      (fun n ↦ by have := hpos n; positivity) fun N ↦ ?_
    rcases le_or_gt N n₀ with hN | hN
    · have h1 : ∑ j ∈ Finset.range N, 1 / ν j ≤ ∑ j ∈ Finset.range n₀, 1 / ν j :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hN)
          fun j _ _ ↦ by have := hpos j; positivity
      linarith
    · have hsp : Finset.range N = Finset.range n₀ ∪ Finset.Icc n₀ (N - 1) := by
        ext j; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Icc]; omega
      have hdj : Disjoint (Finset.range n₀) (Finset.Icc n₀ (N - 1)) :=
        Finset.disjoint_left.mpr fun j h1 h2 ↦ by
          simp only [Finset.mem_range, Finset.mem_Icc] at h1 h2; omega
      rw [hsp, Finset.sum_union hdj]; linarith [hno (N - 1) (by omega)]
  set m := Nat.find h_gt with hm_def
  have hm : n₀ ≤ m ∧ b / 8 < ∑ j ∈ Finset.Icc n₀ m, 1 / ν j := hm_def ▸ Nat.find_spec h_gt
  have hbase : ∑ j ∈ Finset.Icc n₀ n₀, 1 / ν j ≤ b / 8 := by
    simp only [Finset.Icc_self, Finset.sum_singleton]
    have h1 := one_div_le_one_div_of_le (by linarith) hn₀_ge
    have h2 : 1 / L ≤ 1 := (div_le_one (by linarith)).mpr hL
    linarith
  have hm_gt : n₀ < m := lt_of_le_of_ne hm.1 fun heq ↦ by have := hm.2; rw [← heq] at this; linarith
  have hle : ∑ j ∈ Finset.Icc n₀ (m - 1), 1 / ν j ≤ b / 8 := by
    by_contra hlt; exact Nat.find_min h_gt (by omega) ⟨by omega, not_le.mp hlt⟩
  have hstep : ∑ j ∈ Finset.Icc n₀ m, 1 / ν j =
      (∑ j ∈ Finset.Icc n₀ (m - 1), 1 / ν j) + 1 / ν m := by
    rw [show m = (m - 1) + 1 by omega, Finset.sum_Icc_succ_top (by omega)]
    simp [show m - 1 + 1 = m by omega]
  have htail := one_div_le_one_div_of_le (by linarith)
    (hn₀_ge.trans ((strictMono_of_sep one_pos hsep).monotone hm.1))
  exact ⟨n₀, m - 1, by omega, hn₀_ge, by linarith [hm.2], hle⟩

/-- Geometric upper bound on the finite exponential sum `∑ k ∈ Finset.Icc n₀ n₁, Real.exp (-ν k)`
for a `1`-separated sequence `ν` with `L ≤ ν n₀`. -/
theorem sum_Icc_exp_neg_le {ν : ℕ → ℝ} (hsep : ∀ n, ν n + 1 ≤ ν (n + 1))
    {n₀ n₁ : ℕ} {L : ℝ} (hn₀ : L ≤ ν n₀) :
    ∑ k ∈ Finset.Icc n₀ n₁, Real.exp (-ν k) ≤ Real.exp (-L) / (1 - Real.exp (-1)) := by
  have hq : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have h1q : 0 < 1 - Real.exp (-1) := sub_pos.mpr hq
  rcases lt_or_ge n₁ n₀ with hlt | hle
  · rw [Finset.Icc_eq_empty (not_le.mpr hlt), Finset.sum_empty]; positivity
  · have himg : Finset.Icc n₀ n₁ = (Finset.range (n₁ - n₀ + 1)).image (n₀ + ·) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨k - n₀, by omega, by omega⟩, fun ⟨r, hr, h⟩ ↦ by omega⟩
    rw [himg, Finset.sum_image fun _ _ _ _ h ↦ by omega]
    have h1 : ∑ r ∈ Finset.range (n₁ - n₀ + 1), Real.exp (-ν (n₀ + r)) ≤
        ∑ r ∈ Finset.range (n₁ - n₀ + 1), Real.exp (-L) * (Real.exp (-1)) ^ r :=
      Finset.sum_le_sum fun r _ ↦ by
        have hge := sep_ge_add_nat hsep n₀ r; rw [mul_one] at hge
        rw [← Real.exp_nat_mul, ← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
    refine h1.trans ?_
    rw [← Finset.mul_sum, geom_sum_eq hq.ne, ← neg_div_neg_eq, neg_sub, neg_sub]
    have hgeom : (1 - (Real.exp (-1)) ^ (n₁ - n₀ + 1)) / (1 - Real.exp (-1)) ≤
        1 / (1 - Real.exp (-1)) :=
      div_le_div_of_nonneg_right (by linarith [pow_nonneg (Real.exp_pos (-1)).le (n₁ - n₀ + 1)])
        h1q.le
    calc Real.exp (-L) * ((1 - (Real.exp (-1)) ^ (n₁ - n₀ + 1)) / (1 - Real.exp (-1)))
        ≤ Real.exp (-L) * (1 / (1 - Real.exp (-1))) :=
          mul_le_mul_of_nonneg_left hgeom (Real.exp_pos _).le
      _ = Real.exp (-L) / (1 - Real.exp (-1)) := by ring

end BlaschkeEstimates

/-! ### Imaginary-Axis Rational Integral and Cauchy Residue Bound -/

section CauchyResidueEstimate

private lemma ne_zero_of_re_ne {z : ℂ} (h : z.re ≠ 0) : z ≠ 0 := fun hz ↦ h (by simp [hz])

private lemma integral_inv_add_sq_eq_pi {a : ℝ} (ha : 0 < a) :
    ∫ u : ℝ, a / (a ^ 2 + u ^ 2) = Real.pi := by
  have hcomp := Measure.integral_comp_mul_left (fun u : ℝ ↦ a / (a ^ 2 + u ^ 2)) a
  have hsimp : (fun x : ℝ ↦ a / (a ^ 2 + (a * x) ^ 2)) = fun x ↦ a⁻¹ * (1 + x ^ 2)⁻¹ := by
    ext x; have h1 : 0 < 1 + x ^ 2 := by positivity
    field_simp [ha.ne', h1.ne']
  rw [hsimp, integral_const_mul, integral_univ_inv_one_add_sq,
    abs_of_pos (inv_pos.mpr ha), smul_eq_mul] at hcomp
  exact mul_left_cancel₀ (inv_ne_zero ha.ne') hcomp.symm

private lemma integrable_inv_add_sq {a : ℝ} (ha : 0 < a) :
    Integrable (fun u : ℝ ↦ (a ^ 2 + u ^ 2)⁻¹) volume := by
  refine ((integrable_inv_one_add_sq.comp_mul_left' (inv_ne_zero ha.ne')).const_mul (a ^ 2)⁻¹).congr
    (.of_forall fun u ↦ ?_)
  dsimp only; have h1 : 0 < a ^ 2 + u ^ 2 := by positivity
  field_simp [ha.ne', h1.ne']

private lemma norm_I_mul_sub_sq (u a : ℝ) : ‖(u : ℂ) * I - (a : ℂ)‖ ^ 2 = a ^ 2 + u ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]; simp; ring

private lemma norm_I_mul_add_sq (u a : ℝ) : ‖(u : ℂ) * I + (a : ℂ)‖ ^ 2 = a ^ 2 + u ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]; simp; ring

private lemma integrable_inv_I_mul_sub_mul_add {a x : ℝ} (ha : 0 < a) (hx : 0 < x) :
    Integrable (fun u : ℝ ↦ (1 : ℂ) / (((u : ℂ) * I - (a : ℂ)) * ((u : ℂ) * I + (x : ℂ))))
      volume := by
  let c := min a x; have hc : 0 < c := lt_min ha hx
  refine (integrable_inv_add_sq hc).mono'
    (Continuous.aestronglyMeasurable (continuous_const.div (by fun_prop) fun u ↦
      mul_ne_zero (ne_zero_of_re_ne (by simp; linarith)) (ne_zero_of_re_ne (by simp; linarith))))
    (.of_forall fun u ↦ ?_)
  rw [norm_div, norm_one, norm_mul, one_div]
  have hp1 : 0 < ‖(u : ℂ) * I - (a : ℂ)‖ := norm_pos_iff.mpr (ne_zero_of_re_ne (by simp; linarith))
  have hp2 : 0 < ‖(u : ℂ) * I + (x : ℂ)‖ := norm_pos_iff.mpr (ne_zero_of_re_ne (by simp; linarith))
  refine (inv_le_inv₀ (mul_pos hp1 hp2) (by positivity)).mpr (le_of_sq_le_sq ?_ (by positivity))
  rw [mul_pow, norm_I_mul_sub_sq, norm_I_mul_add_sq, sq]
  exact mul_le_mul (by nlinarith [min_le_left a x]) (by nlinarith [min_le_right a x])
    (by positivity) (by positivity)

private lemma integral_inv_I_mul_sub_mul_add {a x : ℝ} (ha : 0 < a) (hx : 0 < x) :
    ∫ u : ℝ, (1 : ℂ) / (((u : ℂ) * I - (a : ℂ)) * ((u : ℂ) * I + (x : ℂ))) =
      (-2 * Real.pi : ℂ) / ((a + x : ℝ) : ℂ) := by
  let g₁ (u : ℝ) : ℝ := -(a / (a ^ 2 + u ^ 2) + x / (x ^ 2 + u ^ 2))
  let g₂ (u : ℝ) : ℝ := u * (a ^ 2 - x ^ 2) / ((x ^ 2 + u ^ 2) * (a ^ 2 + u ^ 2))
  have hdecomp : ∀ u : ℝ,
      (1 : ℂ) / (((u : ℂ) * I - (a : ℂ)) * ((u : ℂ) * I + (x : ℂ))) =
        ((a + x : ℝ) : ℂ)⁻¹ * ((g₁ u : ℂ) + I * (g₂ u : ℂ)) := fun u ↦ by
    have hax : ((a + x : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr (by linarith)
    have h1 : (u : ℂ) * I - (a : ℂ) ≠ 0 := ne_zero_of_re_ne (by simp; linarith)
    have h2 : (u : ℂ) * I + (x : ℂ) ≠ 0 := ne_zero_of_re_ne (by simp; linarith)
    have ha2 : ((a ^ 2 + u ^ 2 : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr (by positivity)
    have hx2 : ((x ^ 2 + u ^ 2 : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr (by positivity)
    have hpart : (1 : ℂ) / (((u : ℂ) * I - (a : ℂ)) * ((u : ℂ) * I + (x : ℂ))) =
        ((a + x : ℝ) : ℂ)⁻¹ * (((u : ℂ) * I - (a : ℂ))⁻¹ - ((u : ℂ) * I + (x : ℂ))⁻¹) := by
      rw [ofReal_add] at hax ⊢; field_simp [hax, h1, h2]; ring
    have hr1 : ((u : ℂ) * I - (a : ℂ))⁻¹ =
        (-(a : ℂ) - (u : ℂ) * I) / ((a ^ 2 + u ^ 2 : ℝ) : ℂ) := by
      rw [eq_div_iff ha2, inv_mul_eq_iff_eq_mul₀ h1]; push_cast
      linear_combination ((u : ℂ) ^ 2) * I_sq
    have hr2 : ((u : ℂ) * I + (x : ℂ))⁻¹ = ((x : ℂ) - (u : ℂ) * I) / ((x ^ 2 + u ^ 2 : ℝ) : ℂ) := by
      rw [eq_div_iff hx2, inv_mul_eq_iff_eq_mul₀ h2]; push_cast
      linear_combination ((u : ℂ) ^ 2) * I_sq
    rw [hpart, hr1, hr2]; congr 1
    simp only [g₁, g₂, ofReal_neg, ofReal_add, ofReal_div, ofReal_mul, ofReal_sub, ofReal_pow]
    push_cast at ha2 hx2; field_simp [ha2, hx2]; ring
  have hg₁_int : Integrable g₁ volume :=
    (((integrable_inv_add_sq ha).const_mul a).add
      ((integrable_inv_add_sq hx).const_mul x)).neg.congr
      (.of_forall fun u ↦ by simp [g₁, div_eq_mul_inv])
  have hg₂_int : Integrable g₂ volume := by
    refine ((integrable_inv_add_sq hx).const_mul (|a ^ 2 - x ^ 2| / (2 * a))).mono'
      (Continuous.aestronglyMeasurable
        ((continuous_id.mul continuous_const).div (by fun_prop) fun u ↦ by positivity))
      (.of_forall fun u ↦ ?_)
    rw [Real.norm_eq_abs]
    have h1 : |u| / (a ^ 2 + u ^ 2) ≤ 1 / (2 * a) :=
      (div_le_div_iff₀ (by positivity) (by positivity)).mpr
        (by nlinarith [sq_nonneg (a - |u|), sq_abs u])
    simp only [g₂, abs_div, abs_mul, abs_of_pos (by positivity : 0 < x ^ 2 + u ^ 2),
      abs_of_pos (by positivity : 0 < a ^ 2 + u ^ 2)]
    calc |u| * |a ^ 2 - x ^ 2| / ((x ^ 2 + u ^ 2) * (a ^ 2 + u ^ 2))
        = (|u| / (a ^ 2 + u ^ 2)) * |a ^ 2 - x ^ 2| * (x ^ 2 + u ^ 2)⁻¹ := by
          rw [div_eq_mul_inv, mul_inv, div_eq_mul_inv]; ring
      _ ≤ (1 / (2 * a)) * |a ^ 2 - x ^ 2| * (x ^ 2 + u ^ 2)⁻¹ := by gcongr
      _ = |a ^ 2 - x ^ 2| / (2 * a) * (x ^ 2 + u ^ 2)⁻¹ := by ring
  have hg₂_zero : ∫ u : ℝ, g₂ u = 0 := by
    have hneg := Measure.integral_comp_mul_left g₂ (-1)
    have hodd : (fun u : ℝ ↦ g₂ (-1 * u)) = fun u ↦ -g₂ u := by
      ext u; simp only [g₂, neg_one_mul, neg_sq]; ring
    rw [hodd, integral_neg, inv_neg, inv_one, abs_neg, abs_one, one_smul] at hneg; linarith
  have hg₁_val : ∫ u : ℝ, g₁ u = -(2 * Real.pi) := by
    have h1 : Integrable (fun u : ℝ ↦ a / (a ^ 2 + u ^ 2)) volume :=
      ((integrable_inv_add_sq ha).const_mul a).congr (.of_forall fun u ↦ by
        dsimp only; rw [div_eq_mul_inv])
    have h2 : Integrable (fun u : ℝ ↦ x / (x ^ 2 + u ^ 2)) volume :=
      ((integrable_inv_add_sq hx).const_mul x).congr (.of_forall fun u ↦ by
        dsimp only; rw [div_eq_mul_inv])
    dsimp only [g₁]
    rw [integral_neg, integral_add h1 h2, integral_inv_add_sq_eq_pi ha,
      integral_inv_add_sq_eq_pi hx]
    ring
  have hofR : ∀ f : ℝ → ℝ, ∫ u : ℝ, (f u : ℂ) = ((∫ u : ℝ, f u : ℝ) : ℂ) := fun f ↦
    integral_ofReal (𝕜 := ℂ)
  simp_rw [hdecomp]
  rw [integral_const_mul,
    integral_add (f := fun u ↦ (g₁ u : ℂ)) (g := fun u ↦ I * (g₂ u : ℂ))
      hg₁_int.ofReal (hg₂_int.ofReal.const_mul I),
    integral_const_mul, hofR g₁, hofR g₂, hg₁_val, hg₂_zero]
  simp only [ofReal_zero, mul_zero, add_zero, ofReal_neg, ofReal_mul, ofReal_ofNat]; ring

private def blaschke (ν : ℕ → ℝ) (S : Finset ℕ) (w : ℂ) : ℂ :=
  ∏ j ∈ S, (w - (ν j : ℂ)) / (w + (ν j : ℂ))

private def blaschkeFactor (ν : ℕ → ℝ) (S : Finset ℕ) (k : ℕ) (w : ℂ) : ℂ :=
  (w + (ν k : ℂ))⁻¹ * ∏ j ∈ S.erase k, (w - (ν j : ℂ)) / (w + (ν j : ℂ))

private lemma blaschke_eq_mul_factor {ν : ℕ → ℝ} {S : Finset ℕ} {k : ℕ} (hk : k ∈ S) (w : ℂ) :
    blaschke ν S w = (w - (ν k : ℂ)) * blaschkeFactor ν S k w := by
  classical
  simp only [blaschke, blaschkeFactor]
  rw [← Finset.mul_prod_erase S _ hk, div_eq_mul_inv, mul_assoc]

private lemma norm_blaschke_I_mul_of_pos {ν : ℕ → ℝ} {S : Finset ℕ} (hpos : ∀ j ∈ S, 0 < ν j)
    (u : ℝ) : ‖blaschke ν S ((u : ℂ) * I)‖ = 1 := by
  simp only [blaschke, norm_prod, norm_div]
  refine Finset.prod_eq_one fun j hj ↦ ?_
  have heq : ‖(u : ℂ) * I - (ν j : ℂ)‖ = ‖(u : ℂ) * I + (ν j : ℂ)‖ :=
    (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by rw [norm_I_mul_sub_sq, norm_I_mul_add_sq])
  have hne : ‖(u : ℂ) * I + (ν j : ℂ)‖ ≠ 0 := norm_ne_zero_iff.mpr
    (ne_zero_of_re_ne (by simp; linarith [hpos j hj]))
  rw [heq, div_self hne]

private lemma norm_blaschke_ofReal_pos {ν : ℕ → ℝ} {S : Finset ℕ} {x : ℝ} (hx : 0 < x)
    (hS : ∀ k ∈ S, 2 * x < ν k) :
    ‖blaschke ν S (x : ℂ)‖ = ∏ j ∈ S, (ν j - x) / (ν j + x) := by
  simp only [blaschke, norm_prod, norm_div]
  refine Finset.prod_congr rfl fun j hj ↦ ?_
  have := hS j hj
  rw [← ofReal_sub, ← ofReal_add, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_of_neg (by linarith), neg_sub, abs_of_pos (by linarith), add_comm]

private lemma blaschke_ne_zero_of_re_nonneg {ν : ℕ → ℝ} {S : Finset ℕ}
    (hpos : ∀ k ∈ S, 0 < ν k) {w : ℂ} (hre : 0 ≤ w.re) (hne : ∀ k ∈ S, w ≠ (ν k : ℂ)) :
    blaschke ν S w ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun j hj ↦
    div_ne_zero (sub_ne_zero.mpr (hne j hj)) (ne_zero_of_re_ne (by simp; linarith [hpos j hj]))

private lemma differentiableAt_finset_prod_complex {ι : Type*} (s : Finset ι)
    (f : ι → ℂ → ℂ) (w : ℂ) (hf : ∀ i ∈ s, DifferentiableAt ℂ (f i) w) :
    DifferentiableAt ℂ (fun z ↦ ∏ i ∈ s, f i z) w := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma differentiableAt_div_linear_prod (c a b w : ℂ)
    (ha : w - a ≠ 0) (hb : w + b ≠ 0) :
    DifferentiableAt ℂ (fun z : ℂ ↦ c / ((z - a) * (z + b))) w :=
  (differentiableAt_const c).div
    ((differentiableAt_id.sub (differentiableAt_const a)).mul
      (differentiableAt_id.add (differentiableAt_const b)))
    (mul_ne_zero ha hb)

private lemma differentiableAt_blaschke {ν : ℕ → ℝ} {S : Finset ℕ}
    (hpos : ∀ k ∈ S, 0 < ν k) {w : ℂ} (hre : 0 ≤ w.re) :
    DifferentiableAt ℂ (blaschke ν S) w :=
  differentiableAt_finset_prod_complex S _ w fun j hj ↦
    (differentiableAt_id.sub (differentiableAt_const _)).div
      (differentiableAt_id.add (differentiableAt_const _))
      (ne_zero_of_re_ne (by simp; linarith [hpos j hj]))

private lemma differentiableAt_blaschkeFactor {ν : ℕ → ℝ} {S : Finset ℕ} {k : ℕ}
    (hpos : ∀ j ∈ S, 0 < ν j) (hk : k ∈ S) {w : ℂ} (hre : 0 ≤ w.re) :
    DifferentiableAt ℂ (blaschkeFactor ν S k) w :=
  ((differentiableAt_id.add (differentiableAt_const _)).inv
    (ne_zero_of_re_ne (by simp; linarith [hpos k hk]))).mul
    (differentiableAt_finset_prod_complex (S.erase k) _ w fun j hj ↦
      (differentiableAt_id.sub (differentiableAt_const _)).div
        (differentiableAt_id.add (differentiableAt_const _))
        (ne_zero_of_re_ne (by simp; linarith [hpos j (Finset.mem_of_mem_erase hj)])))

private lemma blaschkeFactor_ne_zero_at {ν : ℕ → ℝ} {S : Finset ℕ} {k : ℕ}
    (hsm : StrictMono ν) (hpos : ∀ j ∈ S, 0 < ν j) (hk : k ∈ S) :
    blaschkeFactor ν S k (ν k : ℂ) ≠ 0 := by
  refine mul_ne_zero (inv_ne_zero (ne_zero_of_re_ne (by simp; linarith [hpos k hk])))
    (Finset.prod_ne_zero_iff.mpr fun j hj ↦ ?_)
  rw [← ofReal_sub, ← ofReal_add]
  exact div_ne_zero
    (ofReal_ne_zero.mpr (sub_ne_zero.mpr fun h ↦ (Finset.mem_erase.mp hj).1 (hsm.injective h.symm)))
    (ofReal_ne_zero.mpr (by linarith [hpos k hk, hpos j (Finset.mem_of_mem_erase hj)]))

private lemma norm_inv_blaschkeFactor_at {ν : ℕ → ℝ} {S : Finset ℕ} {k : ℕ}
    (hpos : ∀ j ∈ S, 0 < ν j) (hk : k ∈ S) :
    ‖(blaschkeFactor ν S k (ν k : ℂ))⁻¹‖ =
      (2 * ν k) * ∏ j ∈ S.erase k, (ν k + ν j) / |ν k - ν j| := by
  simp only [blaschkeFactor, mul_inv, inv_inv, norm_mul, norm_inv, norm_prod, norm_div]
  rw [← ofReal_add, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith [hpos k hk]),
    ← two_mul, ← Finset.prod_inv_distrib]
  refine congrArg _ (Finset.prod_congr rfl fun j hj ↦ ?_)
  rw [← ofReal_sub, ← ofReal_add, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_eq_abs, inv_div,
    abs_of_pos (by linarith [hpos k hk, hpos j (Finset.mem_of_mem_erase hj)])]

private lemma integral_im_axis_eq_zero_of_decay {f : ℂ → ℂ} {P : Set ℂ} {R₀ A : ℝ}
    (hP_fin : P.Finite) (hP_pos : ∀ p ∈ P, 0 < p.re ∧ ‖p‖ < R₀)
    (hR₀ : 0 < R₀) (hA : 0 ≤ A)
    (hf_diff : ∀ w : ℂ, 0 ≤ w.re → w ∉ P → DifferentiableAt ℂ f w)
    (hf_lim : ∀ p ∈ P, ∃ L : ℂ, Tendsto f (𝓝[≠] p) (𝓝 L))
    (hf_decay : ∀ w : ℂ, 0 ≤ w.re → R₀ ≤ ‖w‖ → ‖f w‖ ≤ A / ‖w‖ ^ 2)
    (hf_int : Integrable (fun u : ℝ ↦ f ((u : ℂ) * I)) volume) :
    ∫ u : ℝ, f ((u : ℂ) * I) = 0 := by
  classical
  let h (w : ℂ) : ℂ := if w ∈ P then limUnder (𝓝[≠] w) f else f w
  have hh_off : ∀ w ∉ P, h w = f w := fun w hw ↦ ite_eq_right hw
  have hh_cont : ContinuousOn h {w : ℂ | 0 ≤ w.re} := fun w hre ↦ by
    by_cases hw : w ∈ P
    · obtain ⟨L, hL⟩ := hf_lim w hw
      have hnhds : (P \ {w})ᶜ ∈ 𝓝 w :=
        (hP_fin.subset Set.sdiff_subset).isClosed.isOpen_compl.mem_nhds fun hx ↦ hx.2 rfl
      refine (continuousWithinAt_compl_self.mp ?_).continuousWithinAt
      have hhw : h w = L := (ite_eq_left hw).trans hL.limUnder_eq
      rw [ContinuousWithinAt, hhw]
      refine hL.congr' ?_
      filter_upwards [nhdsWithin_le_nhds hnhds, self_mem_nhdsWithin] with z hz1 hz2
      exact (hh_off z fun hzP ↦ hz1 ⟨hzP, hz2⟩).symm
    · exact ((hf_diff w hre hw).congr_of_eventuallyEq
        (Filter.eventually_of_mem (hP_fin.isClosed.isOpen_compl.mem_nhds hw)
          hh_off)).continuousAt.continuousWithinAt
  have hh_diff : ∀ w : ℂ, 0 ≤ w.re → w ∉ P → DifferentiableAt ℂ h w := fun w hre hw ↦
    (hf_diff w hre hw).congr_of_eventuallyEq
      (Filter.eventually_of_mem (hP_fin.isClosed.isOpen_compl.mem_nhds hw) hh_off)
  have hrect : ∀ R : ℝ, R₀ ≤ R → ‖∫ u in (-R)..R, f ((u : ℂ) * I)‖ ≤ 4 * A / R := by
    intro R hR
    have hR_pos : 0 < R := hR₀.trans_le hR
    have hside : ∀ (γ : ℝ → ℂ) (u v : ℝ), u ≤ v →
        (∀ t ∈ uIcc u v, 0 ≤ (γ t).re ∧ R ≤ ‖γ t‖) →
        (∫ t in u..v, h (γ t) = ∫ t in u..v, f (γ t)) ∧
        ‖∫ t in u..v, f (γ t)‖ ≤ (v - u) * (A / R ^ 2) := fun γ u v huv hγ ↦ by
      refine ⟨intervalIntegral.integral_congr fun t ht ↦ hh_off _ fun hP ↦
          not_lt.mpr (hR.trans (hγ t ht).2) (hP_pos _ hP).2,
        (intervalIntegral.norm_integral_le_of_norm_le_const (C := A / R ^ 2) fun t ht ↦ ?_).trans_eq
          (by rw [abs_of_nonneg (sub_nonneg.mpr huv), mul_comm])⟩
      have ht' := hγ t (uIoc_subset_uIcc ht)
      exact (hf_decay _ ht'.1 (hR.trans ht'.2)).trans
        (div_le_div_of_nonneg_left hA (by positivity) (sq_le_sq' (by linarith) ht'.2))
    have hre_negRI : (-(R : ℂ) * I).re = 0 := by simp
    have hre_RRI : ((R : ℂ) + (R : ℂ) * I).re = R := by simp
    have hcauchy := Complex.integral_boundary_rect_eq_zero_of_differentiable_on_off_countable
      h (-(R : ℂ) * I) ((R : ℂ) + (R : ℂ) * I) P hP_fin.countable
      (hh_cont.mono fun w hw ↦ by
        have h1 : w.re ∈ uIcc (-(R : ℂ) * I).re ((R : ℂ) + (R : ℂ) * I).re := hw.1
        rw [hre_negRI, hre_RRI, uIcc_of_le hR_pos.le] at h1
        exact h1.1)
      (fun w hw ↦ hh_diff w (by
        have h1 := hw.1.1
        rw [hre_negRI, hre_RRI, min_eq_left hR_pos.le] at h1
        exact h1.1.le) hw.2)
    simp only [hre_negRI, hre_RRI, neg_im, mul_im, ofReal_re, I_im, mul_one, ofReal_im, I_re,
      mul_zero, add_zero, neg_re, add_im, zero_add, ofReal_zero, smul_eq_mul] at hcauchy
    have hbot := hside (fun t ↦ (t : ℂ) + ((-R : ℝ) : ℂ) * I) 0 R hR_pos.le fun t ht ↦ by
      rw [uIcc_of_le hR_pos.le] at ht
      refine ⟨by simp [ht.1], ?_⟩
      simpa [abs_of_pos hR_pos] using Complex.abs_im_le_norm ((t : ℂ) + ((-R : ℝ) : ℂ) * I)
    have htop := hside (fun t ↦ (t : ℂ) + (R : ℂ) * I) 0 R hR_pos.le fun t ht ↦ by
      rw [uIcc_of_le hR_pos.le] at ht
      refine ⟨by simp [ht.1], ?_⟩
      simpa [abs_of_pos hR_pos] using Complex.abs_im_le_norm ((t : ℂ) + (R : ℂ) * I)
    have hright := hside (fun u ↦ (R : ℂ) + (u : ℂ) * I) (-R) R (by linarith) fun u _ ↦ by
      refine ⟨by simp [hR_pos.le], ?_⟩
      simpa [abs_of_pos hR_pos] using Complex.abs_re_le_norm ((R : ℂ) + (u : ℂ) * I)
    have hleft : ∫ u in (-R)..R, h ((u : ℂ) * I) = ∫ u in (-R)..R, f ((u : ℂ) * I) :=
      intervalIntegral.integral_congr fun u _ ↦ hh_off _ fun hu ↦
        (hP_pos _ hu).1.ne' (by simp)
    rw [hbot.1, htop.1, hright.1, hleft] at hcauchy
    have hsolve : I * ∫ u in (-R)..R, f ((u : ℂ) * I) =
        (∫ t in (0 : ℝ)..R, f ((t : ℂ) + ((-R : ℝ) : ℂ) * I)) -
        (∫ t in (0 : ℝ)..R, f ((t : ℂ) + (R : ℂ) * I)) +
        I * (∫ u in (-R)..R, f ((R : ℂ) + (u : ℂ) * I)) := by linear_combination -hcauchy
    rw [show ‖∫ u in (-R)..R, f ((u : ℂ) * I)‖ = ‖I * ∫ u in (-R)..R, f ((u : ℂ) * I)‖ by
      rw [norm_mul, norm_I, one_mul], hsolve]
    have hr : ‖I * ∫ u in (-R)..R, f ((R : ℂ) + (u : ℂ) * I)‖ ≤ (R - -R) * (A / R ^ 2) := by
      rw [norm_mul, norm_I, one_mul]; exact hright.2
    have hsum : (R - 0) * (A / R ^ 2) + (R - 0) * (A / R ^ 2) + (R - -R) * (A / R ^ 2) =
        4 * A / R := by field_simp [hR_pos.ne']; ring
    refine (norm_add_le _ _).trans ((add_le_add (norm_sub_le _ _) hr).trans ?_)
    linarith [hbot.2, htop.2]
  exact norm_le_zero_iff.mp (le_of_tendsto_of_tendsto
    (intervalIntegral_tendsto_integral hf_int tendsto_neg_atTop_atBot tendsto_id).norm
    (tendsto_const_nhds.div_atTop tendsto_id) (Filter.eventually_atTop.mpr ⟨R₀, hrect⟩))

private def blaschkeResidueX (φ : ℂ → ℂ) (ν : ℕ → ℝ) (S : Finset ℕ) (x : ℝ) : ℂ :=
  φ (x : ℂ) / blaschke ν S (x : ℂ)

private def blaschkeResidueNode (φ : ℂ → ℂ) (ν : ℕ → ℝ) (S : Finset ℕ) (x : ℝ) (k : ℕ) : ℂ :=
  φ (ν k : ℂ) / (blaschkeFactor ν S k (ν k : ℂ) * ((ν k : ℂ) - (x : ℂ)))

private def blaschkeAux (φ : ℂ → ℂ) (ν : ℕ → ℝ) (S : Finset ℕ) (x : ℝ) (w : ℂ) : ℂ :=
  φ w / (blaschke ν S w * (w - (x : ℂ)) * (w + (x : ℂ))) -
    blaschkeResidueX φ ν S x / ((w - (x : ℂ)) * (w + (x : ℂ))) -
    ∑ k ∈ S, blaschkeResidueNode φ ν S x k / ((w - (ν k : ℂ)) * (w + (x : ℂ)))

private lemma tendsto_inv_add_ofReal_at_pos {a x : ℝ} (ha : 0 < a) (hx : 0 < x) :
    Tendsto (fun z : ℂ ↦ (z + (x : ℂ))⁻¹) (𝓝[≠] (a : ℂ)) (𝓝 (((a : ℂ) + (x : ℂ))⁻¹)) :=
  ((differentiableAt_id (𝕜 := ℂ).add (differentiableAt_const (x : ℂ))).inv
    (ne_zero_of_re_ne (by simp; linarith))).continuousAt.tendsto.mono_left nhdsWithin_le_nhds

private lemma differentiableAt_blaschkeAux {φ : ℂ → ℂ} {ν : ℕ → ℝ} {S : Finset ℕ} {x : ℝ}
    (hφ_diff : Differentiable ℂ φ) (hx : 0 < x) (hpos : ∀ j ∈ S, 0 < ν j)
    {w : ℂ} (hre : 0 ≤ w.re) (hwx : w ≠ (x : ℂ)) (hwν : ∀ k ∈ S, w ≠ (ν k : ℂ)) :
    DifferentiableAt ℂ (blaschkeAux φ ν S x) w := by
  have hwx_add : w + (x : ℂ) ≠ 0 := ne_zero_of_re_ne (by simp; linarith)
  have hd1 : DifferentiableAt ℂ
      (fun z ↦ φ z / (blaschke ν S z * (z - (x : ℂ)) * (z + (x : ℂ)))) w :=
    (hφ_diff w).div (((differentiableAt_blaschke hpos hre).mul
      (differentiableAt_id.sub (differentiableAt_const (x : ℂ)))).mul
      (differentiableAt_id.add (differentiableAt_const (x : ℂ))))
      (mul_ne_zero (mul_ne_zero (blaschke_ne_zero_of_re_nonneg hpos hre hwν)
        (sub_ne_zero.mpr hwx)) hwx_add)
  have hd2 : DifferentiableAt ℂ
      (fun z ↦ blaschkeResidueX φ ν S x / ((z - (x : ℂ)) * (z + (x : ℂ)))) w :=
    differentiableAt_div_linear_prod _ (x : ℂ) (x : ℂ) w (sub_ne_zero.mpr hwx) hwx_add
  have hd3 : DifferentiableAt ℂ
      (fun z ↦ ∑ k ∈ S, blaschkeResidueNode φ ν S x k / ((z - (ν k : ℂ)) * (z + (x : ℂ)))) w :=
    DifferentiableAt.fun_sum fun k hk ↦
      differentiableAt_div_linear_prod _ (ν k : ℂ) (x : ℂ) w (sub_ne_zero.mpr (hwν k hk)) hwx_add
  exact (hd1.sub hd2).sub hd3

private lemma tendsto_blaschkeAux_at_x {φ : ℂ → ℂ} {ν : ℕ → ℝ} {S : Finset ℕ} {x : ℝ}
    (hφ_diff : Differentiable ℂ φ) (hx : 0 < x) (hS : ∀ k ∈ S, 2 * x < ν k) :
    ∃ L : ℂ, Tendsto (blaschkeAux φ ν S x) (𝓝[≠] (x : ℂ)) (𝓝 L) := by
  have hpos : ∀ j ∈ S, 0 < ν j := fun j hj ↦ by linarith [hS j hj]
  have hB_x_ne : blaschke ν S (x : ℂ) ≠ 0 := blaschke_ne_zero_of_re_nonneg hpos hx.le
    fun k hk h ↦ by have := ofReal_injective h; linarith [hS k hk]
  have hQ : DifferentiableAt ℂ (fun z ↦ φ z / blaschke ν S z) (x : ℂ) :=
    (hφ_diff _).div (differentiableAt_blaschke hpos hx.le) hB_x_ne
  have hsum_c : ContinuousAt
      (fun z ↦ ∑ k ∈ S, blaschkeResidueNode φ ν S x k / ((z - (ν k : ℂ)) * (z + (x : ℂ))))
      (x : ℂ) :=
    (DifferentiableAt.fun_sum fun k hk ↦
      differentiableAt_div_linear_prod _ (ν k : ℂ) (x : ℂ) (x : ℂ)
        (ne_zero_of_re_ne (by simp; linarith [hS k hk]))
        (ne_zero_of_re_ne (by simp; linarith))).continuousAt
  refine ⟨deriv (fun z ↦ φ z / blaschke ν S z) (x : ℂ) * ((x : ℂ) + (x : ℂ))⁻¹ -
      ∑ k ∈ S, blaschkeResidueNode φ ν S x k / (((x : ℂ) - (ν k : ℂ)) * ((x : ℂ) + (x : ℂ))), ?_⟩
  have hslope : Tendsto
      (fun z : ℂ ↦ (z - (x : ℂ))⁻¹ * (φ z / blaschke ν S z - blaschkeResidueX φ ν S x))
      (𝓝[≠] (x : ℂ)) (𝓝 (deriv (fun z ↦ φ z / blaschke ν S z) (x : ℂ))) :=
    (hasDerivAt_iff_tendsto_slope.mp hQ.hasDerivAt).congr'
      (.of_forall fun z ↦ by simp only [slope_def_field, blaschkeResidueX, div_eq_inv_mul])
  refine ((hslope.mul (tendsto_inv_add_ofReal_at_pos hx hx)).sub
    (hsum_c.tendsto.mono_left nhdsWithin_le_nhds)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z _
  simp only [blaschkeAux, div_eq_mul_inv, mul_inv]; ring

private lemma tendsto_blaschkeAux_at_node {φ : ℂ → ℂ} {ν : ℕ → ℝ} {S : Finset ℕ} {x : ℝ} {k : ℕ}
    (hφ_diff : Differentiable ℂ φ) (hx : 0 < x) (hsm : StrictMono ν)
    (hS : ∀ j ∈ S, 2 * x < ν j) (hk : k ∈ S) :
    ∃ L : ℂ, Tendsto (blaschkeAux φ ν S x) (𝓝[≠] (ν k : ℂ)) (𝓝 L) := by
  classical
  have hpos : ∀ j ∈ S, 0 < ν j := fun j hj ↦ by linarith [hS j hj]
  have hνx : (ν k : ℂ) - (x : ℂ) ≠ 0 := ne_zero_of_re_ne (by simp; linarith [hS k hk])
  have hνpx : (ν k : ℂ) + (x : ℂ) ≠ 0 := ne_zero_of_re_ne (by simp; linarith [hpos k hk])
  have hQ : DifferentiableAt ℂ
      (fun z ↦ φ z / (blaschkeFactor ν S k z * (z - (x : ℂ)))) (ν k : ℂ) :=
    (hφ_diff _).div ((differentiableAt_blaschkeFactor hpos hk (hpos k hk).le).mul
      (differentiableAt_id.sub (differentiableAt_const _)))
      (mul_ne_zero (blaschkeFactor_ne_zero_at hsm hpos hk) hνx)
  have hrem_d1 : DifferentiableAt ℂ
      (fun z ↦ blaschkeResidueX φ ν S x / ((z - (x : ℂ)) * (z + (x : ℂ)))) (ν k : ℂ) :=
    differentiableAt_div_linear_prod _ (x : ℂ) (x : ℂ) (ν k : ℂ) hνx hνpx
  have hrem_d2 : DifferentiableAt ℂ
      (fun z ↦ ∑ j ∈ S.erase k,
        blaschkeResidueNode φ ν S x j / ((z - (ν j : ℂ)) * (z + (x : ℂ)))) (ν k : ℂ) :=
    DifferentiableAt.fun_sum fun j hj ↦
      differentiableAt_div_linear_prod _ (ν j : ℂ) (x : ℂ) (ν k : ℂ)
        (ne_zero_of_re_ne (by
          simp only [sub_re, ofReal_re]
          exact sub_ne_zero.mpr fun h ↦ (Finset.mem_erase.mp hj).1 (hsm.injective h.symm)))
        hνpx
  refine ⟨deriv (fun z ↦ φ z / (blaschkeFactor ν S k z * (z - (x : ℂ)))) (ν k : ℂ) *
        ((ν k : ℂ) + (x : ℂ))⁻¹ -
      (blaschkeResidueX φ ν S x / (((ν k : ℂ) - (x : ℂ)) * ((ν k : ℂ) + (x : ℂ))) +
        ∑ j ∈ S.erase k, blaschkeResidueNode φ ν S x j /
          (((ν k : ℂ) - (ν j : ℂ)) * ((ν k : ℂ) + (x : ℂ)))), ?_⟩
  have hslope : Tendsto
      (fun z : ℂ ↦ (z - (ν k : ℂ))⁻¹ *
        (φ z / (blaschkeFactor ν S k z * (z - (x : ℂ))) - blaschkeResidueNode φ ν S x k))
      (𝓝[≠] (ν k : ℂ))
      (𝓝 (deriv (fun z ↦ φ z / (blaschkeFactor ν S k z * (z - (x : ℂ)))) (ν k : ℂ))) :=
    (hasDerivAt_iff_tendsto_slope.mp hQ.hasDerivAt).congr'
      (.of_forall fun z ↦ by simp only [slope_def_field, blaschkeResidueNode, div_eq_inv_mul])
  refine ((hslope.mul (tendsto_inv_add_ofReal_at_pos (hpos k hk) hx)).sub
    ((hrem_d1.add hrem_d2).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z _
  have hsp := (Finset.add_sum_erase S
    (fun j ↦ blaschkeResidueNode φ ν S x j / ((z - (ν j : ℂ)) * (z + (x : ℂ)))) hk).symm
  dsimp only [Pi.add_apply, blaschkeAux]
  rw [hsp, blaschke_eq_mul_factor hk]
  simp only [div_eq_mul_inv, mul_inv]; ring

private lemma norm_blaschkeAux_le_div_sq {φ : ℂ → ℂ} {B x : ℝ} {ν : ℕ → ℝ} {S : Finset ℕ}
    (hB : 0 ≤ B) (hφ_bdd : ∀ w : ℂ, 0 ≤ w.re → ‖φ w‖ ≤ B)
    (hx : 0 < x) (hpos : ∀ j ∈ S, 0 < ν j) {w : ℂ} (hre : 0 ≤ w.re)
    (hw : 2 * (2 * x + ∑ k ∈ S, ν k) ≤ ‖w‖) :
    ‖blaschkeAux φ ν S x w‖ ≤
      (4 * (B / (1 / 3 : ℝ) ^ S.card + ‖blaschkeResidueX φ ν S x‖ +
        ∑ k ∈ S, ‖blaschkeResidueNode φ ν S x k‖)) / ‖w‖ ^ 2 := by
  set M_S : ℝ := 2 * x + ∑ k ∈ S, ν k
  have hM_S_ge_x : x ≤ M_S := by
    have : 0 ≤ ∑ k ∈ S, ν k := Finset.sum_nonneg fun k hk ↦ (hpos k hk).le; linarith
  have hM_S_ge_ν : ∀ k ∈ S, ν k ≤ M_S := fun k hk ↦ by
    linarith [Finset.single_le_sum (fun j hj ↦ (hpos j hj).le) hk]
  have hw_pos : 0 < ‖w‖ := by linarith
  have hpm : ∀ c : ℝ, 0 < c → c ≤ M_S → ‖w‖ / 2 ≤ ‖w - (c : ℂ)‖ ∧ ‖w‖ / 2 ≤ ‖w + (c : ℂ)‖ :=
    fun c hc hcM ↦ ⟨by
      have h1 := norm_sub_norm_le w (c : ℂ)
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc] at h1; linarith, by
      have h1 : ‖w‖ - ‖(c : ℂ)‖ ≤ ‖w + (c : ℂ)‖ := by
        simpa [sub_neg_eq_add, norm_neg] using norm_sub_norm_le w (-(c : ℂ))
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc] at h1; linarith⟩
  have hB_ge : (1 / 3 : ℝ) ^ S.card ≤ ‖blaschke ν S w‖ := by
    simp only [blaschke, norm_prod, norm_div]; rw [← Finset.prod_const]
    refine Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun j hj ↦ ?_
    have hden : ‖w + (ν j : ℂ)‖ ≤ 3 / 2 * ‖w‖ := by
      have htri := norm_add_le w (ν j : ℂ)
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hpos j hj)] at htri
      linarith [hM_S_ge_ν j hj]
    calc (1 / 3 : ℝ) = (‖w‖ / 2) / (3 / 2 * ‖w‖) := by field_simp [hw_pos.ne']
      _ ≤ ‖w - (ν j : ℂ)‖ / ‖w + (ν j : ℂ)‖ := div_le_div₀ (by positivity)
          (hpm (ν j) (hpos j hj) (hM_S_ge_ν j hj)).1
          (lt_of_lt_of_le (by positivity) (hpm (ν j) (hpos j hj) (hM_S_ge_ν j hj)).2) hden
  have hprod_ge : ∀ c : ℝ, 0 < c → c ≤ M_S → ‖w‖ ^ 2 / 4 ≤ ‖(w - (c : ℂ)) * (w + (x : ℂ))‖ :=
    fun c hc hcM ↦ by rw [norm_mul]; nlinarith [(hpm c hc hcM).1, (hpm x hx hM_S_ge_x).2]
  have ht1 : ‖φ w / (blaschke ν S w * (w - (x : ℂ)) * (w + (x : ℂ)))‖ ≤
      4 * (B / (1 / 3 : ℝ) ^ S.card) / ‖w‖ ^ 2 := by
    rw [norm_div, mul_assoc, norm_mul]
    calc ‖φ w‖ / (‖blaschke ν S w‖ * ‖(w - (x : ℂ)) * (w + (x : ℂ))‖)
        ≤ B / ((1 / 3 : ℝ) ^ S.card * (‖w‖ ^ 2 / 4)) :=
          div_le_div₀ hB (hφ_bdd w hre) (by positivity)
            (mul_le_mul hB_ge (hprod_ge x hx hM_S_ge_x) (by positivity) (norm_nonneg _))
      _ = 4 * (B / (1 / 3 : ℝ) ^ S.card) / ‖w‖ ^ 2 := by field_simp [hw_pos.ne']
  have ht2 : ‖blaschkeResidueX φ ν S x / ((w - (x : ℂ)) * (w + (x : ℂ)))‖ ≤
      4 * ‖blaschkeResidueX φ ν S x‖ / ‖w‖ ^ 2 := by
    rw [norm_div]
    exact (div_le_div_of_nonneg_left (norm_nonneg _) (by positivity)
      (hprod_ge x hx hM_S_ge_x)).trans_eq (by field_simp [hw_pos.ne'])
  have ht3 : ‖∑ k ∈ S, blaschkeResidueNode φ ν S x k / ((w - (ν k : ℂ)) * (w + (x : ℂ)))‖ ≤
      4 * (∑ k ∈ S, ‖blaschkeResidueNode φ ν S x k‖) / ‖w‖ ^ 2 := by
    have hsum : ∑ k ∈ S, ‖blaschkeResidueNode φ ν S x k / ((w - (ν k : ℂ)) * (w + (x : ℂ)))‖ ≤
        ∑ k ∈ S, 4 * ‖blaschkeResidueNode φ ν S x k‖ / ‖w‖ ^ 2 :=
      Finset.sum_le_sum fun k hk ↦ by
        rw [norm_div]
        exact (div_le_div_of_nonneg_left (norm_nonneg _) (by positivity)
          (hprod_ge (ν k) (hpos k hk) (hM_S_ge_ν k hk))).trans_eq (by field_simp [hw_pos.ne'])
    exact (norm_sum_le _ _).trans (hsum.trans_eq (by rw [← Finset.sum_div, ← Finset.mul_sum]))
  dsimp only [blaschkeAux]
  have htri1 := norm_sub_le
    (φ w / (blaschke ν S w * (w - (x : ℂ)) * (w + (x : ℂ))) -
      blaschkeResidueX φ ν S x / ((w - (x : ℂ)) * (w + (x : ℂ))))
    (∑ k ∈ S, blaschkeResidueNode φ ν S x k / ((w - (ν k : ℂ)) * (w + (x : ℂ))))
  have htri2 := norm_sub_le
    (φ w / (blaschke ν S w * (w - (x : ℂ)) * (w + (x : ℂ))))
    (blaschkeResidueX φ ν S x / ((w - (x : ℂ)) * (w + (x : ℂ))))
  linarith [show 4 * (B / (1 / 3 : ℝ) ^ S.card) / ‖w‖ ^ 2 +
      4 * ‖blaschkeResidueX φ ν S x‖ / ‖w‖ ^ 2 +
      4 * (∑ k ∈ S, ‖blaschkeResidueNode φ ν S x k‖) / ‖w‖ ^ 2 =
      (4 * (B / (1 / 3 : ℝ) ^ S.card + ‖blaschkeResidueX φ ν S x‖ +
        ∑ k ∈ S, ‖blaschkeResidueNode φ ν S x k‖)) / ‖w‖ ^ 2 by ring]

/-- Right-half-plane Cauchy–Blaschke interpolation bound: if `φ` is entire and bounded by `B` on
`{w | 0 ≤ w.re}`, then for `x > 0` and any finite set `S` of indices with `2 * x < ν k` along a
strictly increasing sequence `ν`, `‖φ x‖` is bounded by `B` times the Blaschke product at `x` plus
`4` times the weighted residue sum at `{ν k | k ∈ S}`. -/
theorem norm_entire_le_of_blaschke_set {φ : ℂ → ℂ} {B x : ℝ} {ν : ℕ → ℝ} {S : Finset ℕ}
    (hφ_diff : Differentiable ℂ φ) (hB : 0 ≤ B)
    (hφ_bdd : ∀ w : ℂ, 0 ≤ w.re → ‖φ w‖ ≤ B)
    (hx : 0 < x) (hsm : StrictMono ν) (hS : ∀ k ∈ S, 2 * x < ν k) :
    ‖φ (x : ℂ)‖ ≤
      B * (∏ j ∈ S, (ν j - x) / (ν j + x)) +
      4 * ∑ k ∈ S, ‖φ (ν k : ℂ)‖ * ∏ j ∈ S.erase k, (ν k + ν j) / |ν k - ν j| := by
  classical
  have hpos : ∀ j ∈ S, 0 < ν j := fun j hj ↦ by linarith [hS j hj]
  set rx := blaschkeResidueX φ ν S x
  set rk := blaschkeResidueNode φ ν S x
  let P : Set ℂ := {(x : ℂ)} ∪ (fun k ↦ (ν k : ℂ)) '' (S : Set ℕ)
  have hP_fin : P.Finite := (Set.finite_singleton _).union (S.finite_toSet.image _)
  let M_S : ℝ := 2 * x + ∑ k ∈ S, ν k
  have hM_S_ge_x : x ≤ M_S := by
    have : 0 ≤ ∑ k ∈ S, ν k := Finset.sum_nonneg fun k hk ↦ (hpos k hk).le; linarith
  have hM_S_ge_ν : ∀ k ∈ S, ν k ≤ M_S := fun k hk ↦ by
    linarith [Finset.single_le_sum (fun j hj ↦ (hpos j hj).le) hk]
  have hB_x_ne : blaschke ν S (x : ℂ) ≠ 0 := blaschke_ne_zero_of_re_nonneg hpos hx.le
    fun k hk h ↦ by have := ofReal_injective h; linarith [hS k hk]
  have hnorm_main : ∀ u : ℝ,
      ‖φ ((u : ℂ) * I) / (blaschke ν S ((u : ℂ) * I) * ((u : ℂ) * I - (x : ℂ)) *
        ((u : ℂ) * I + (x : ℂ)))‖ ≤ B * (x ^ 2 + u ^ 2)⁻¹ := fun u ↦ by
    rw [norm_div, norm_mul, norm_mul, norm_blaschke_I_mul_of_pos hpos, one_mul]
    have hsq : ‖(u : ℂ) * I - (x : ℂ)‖ * ‖(u : ℂ) * I + (x : ℂ)‖ = x ^ 2 + u ^ 2 :=
      (sq_eq_sq₀ (by positivity) (by positivity)).mp (by
        rw [mul_pow, norm_I_mul_sub_sq, norm_I_mul_add_sq]; ring)
    rw [hsq, div_eq_mul_inv]; exact mul_le_mul_of_nonneg_right (hφ_bdd _ (by simp)) (by positivity)
  have hint_main : Integrable (fun u : ℝ ↦ φ ((u : ℂ) * I) /
      (blaschke ν S ((u : ℂ) * I) * ((u : ℂ) * I - (x : ℂ)) * ((u : ℂ) * I + (x : ℂ)))) volume := by
    have hcont : Continuous (fun u : ℝ ↦ φ ((u : ℂ) * I) /
        (blaschke ν S ((u : ℂ) * I) * ((u : ℂ) * I - (x : ℂ)) * ((u : ℂ) * I + (x : ℂ)))) :=
      continuous_iff_continuousAt.mpr fun u ↦ by
        have hB_c : ContinuousAt (fun t : ℝ ↦ blaschke ν S ((t : ℂ) * I)) u :=
          (differentiableAt_blaschke hpos (by simp)).continuousAt.comp
            (by fun_prop : Continuous fun t : ℝ ↦ (t : ℂ) * I).continuousAt
        refine ((hφ_diff.continuous.comp (by fun_prop)).continuousAt).div
          ((hB_c.mul (by fun_prop : Continuous fun t : ℝ ↦ (t : ℂ) * I - (x : ℂ)).continuousAt).mul
            (by fun_prop : Continuous fun t : ℝ ↦ (t : ℂ) * I + (x : ℂ)).continuousAt)
          (mul_ne_zero (mul_ne_zero (blaschke_ne_zero_of_re_nonneg hpos (by simp) fun j hj h ↦ by
              have := congrArg Complex.re h; simp at this; linarith [hpos j hj])
            (ne_zero_of_re_ne (by simp; linarith))) (ne_zero_of_re_ne (by simp; linarith)))
    exact ((integrable_inv_add_sq hx).const_mul B).mono' hcont.aestronglyMeasurable
      (.of_forall hnorm_main)
  have hint_c : ∀ (c : ℂ) (a : ℝ), 0 < a →
      Integrable (fun u : ℝ ↦ c / (((u : ℂ) * I - (a : ℂ)) * ((u : ℂ) * I + (x : ℂ)))) volume ∧
      ∫ u : ℝ, c / (((u : ℂ) * I - (a : ℂ)) * ((u : ℂ) * I + (x : ℂ))) =
        -c * ((2 * Real.pi / (a + x) : ℝ) : ℂ) := fun c a ha ↦ by
    have hrew : (fun u : ℝ ↦ c / (((u : ℂ) * I - (a : ℂ)) * ((u : ℂ) * I + (x : ℂ)))) =
        fun u : ℝ ↦ c * ((1 : ℂ) / (((u : ℂ) * I - (a : ℂ)) * ((u : ℂ) * I + (x : ℂ)))) := by
      ext u; ring
    refine ⟨hrew ▸ (integrable_inv_I_mul_sub_mul_add ha hx).const_mul c, ?_⟩
    rw [hrew, integral_const_mul, integral_inv_I_mul_sub_mul_add ha hx, ofReal_div]
    have hax : ((a + x : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr (by linarith)
    push_cast at hax ⊢; field_simp [hax]
  have hint_zero : ∫ u : ℝ, blaschkeAux φ ν S x ((u : ℂ) * I) = 0 :=
    integral_im_axis_eq_zero_of_decay hP_fin (by
      rintro p (rfl | ⟨k, hk, rfl⟩)
      · exact ⟨by simp [hx], by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx]; linarith⟩
      · exact ⟨by simp [hpos k hk], by
          rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hpos k hk)]
          linarith [hM_S_ge_ν k hk]⟩)
      (by linarith) (by positivity)
      (fun w hre hw ↦ differentiableAt_blaschkeAux hφ_diff hx hpos hre
        (fun h ↦ hw (Or.inl h)) (fun k hk h ↦ hw (Or.inr ⟨k, hk, h.symm⟩)))
      (by
        rintro p (rfl | ⟨k, hk, rfl⟩)
        · exact tendsto_blaschkeAux_at_x hφ_diff hx hS
        · exact tendsto_blaschkeAux_at_node hφ_diff hx hsm hS hk)
      (fun w hre hw ↦ norm_blaschkeAux_le_div_sq hB hφ_bdd hx hpos hre hw)
      ((hint_main.sub (hint_c rx x hx).1).sub (integrable_finsetSum S fun k hk ↦
        (hint_c (rk k) (ν k) (hpos k hk)).1))
  have hsplit : (∫ u : ℝ, φ ((u : ℂ) * I) / (blaschke ν S ((u : ℂ) * I) *
        ((u : ℂ) * I - (x : ℂ)) * ((u : ℂ) * I + (x : ℂ)))) +
      rx * ((Real.pi / x : ℝ) : ℂ) +
      ∑ k ∈ S, rk k * ((2 * Real.pi / (ν k + x) : ℝ) : ℂ) = 0 := by
    have h0 : ∫ u : ℝ, (((fun u : ℝ ↦ φ ((u : ℂ) * I) / (blaschke ν S ((u : ℂ) * I) *
          ((u : ℂ) * I - (x : ℂ)) * ((u : ℂ) * I + (x : ℂ)))) -
        fun u : ℝ ↦ rx / (((u : ℂ) * I - (x : ℂ)) * ((u : ℂ) * I + (x : ℂ)))) u -
        ∑ k ∈ S, rk k / (((u : ℂ) * I - (ν k : ℂ)) * ((u : ℂ) * I + (x : ℂ)))) = 0 := hint_zero
    rw [integral_sub (hint_main.sub (hint_c rx x hx).1)
        (integrable_finsetSum S fun k hk ↦ (hint_c (rk k) (ν k) (hpos k hk)).1)] at h0
    dsimp only [Pi.sub_apply] at h0
    rw [integral_sub hint_main (hint_c rx x hx).1, (hint_c rx x hx).2,
      integral_finsetSum S fun k hk ↦ (hint_c (rk k) (ν k) (hpos k hk)).1] at h0
    rw [Finset.sum_congr rfl fun k hk ↦ (hint_c (rk k) (ν k) (hpos k hk)).2] at h0
    simp only [neg_mul, Finset.sum_neg_distrib, sub_neg_eq_add] at h0
    rw [show (2 * Real.pi / (x + x) : ℝ) = Real.pi / x by field_simp [hx.ne']; ring] at h0
    exact h0
  have hφx_eq : φ (x : ℂ) =
      -(blaschke ν S (x : ℂ) * ((x / Real.pi : ℝ) : ℂ)) * (∫ u : ℝ, φ ((u : ℂ) * I) /
        (blaschke ν S ((u : ℂ) * I) * ((u : ℂ) * I - (x : ℂ)) * ((u : ℂ) * I + (x : ℂ)))) -
      blaschke ν S (x : ℂ) * ∑ k ∈ S, rk k * ((2 * x / (ν k + x) : ℝ) : ℂ) := by
    have hmul : ((x / Real.pi : ℝ) : ℂ) * ((Real.pi / x : ℝ) : ℂ) = 1 := by
      rw [← ofReal_mul, show (x / Real.pi) * (Real.pi / x) = 1 by
        field_simp [hx.ne', Real.pi_pos.ne'], ofReal_one]
    have hsum_s : ((x / Real.pi : ℝ) : ℂ) * ∑ k ∈ S, rk k * ((2 * Real.pi / (ν k + x) : ℝ) : ℂ) =
        ∑ k ∈ S, rk k * ((2 * x / (ν k + x) : ℝ) : ℂ) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [← mul_assoc, mul_comm ((x / Real.pi : ℝ) : ℂ), mul_assoc, ← ofReal_mul]; congr 2
      field_simp [Real.pi_pos.ne', (by linarith [hpos k hk] : ν k + x ≠ 0)]
    have hB_rx : blaschke ν S (x : ℂ) * rx = φ (x : ℂ) := by
      simp only [rx, blaschkeResidueX]; field_simp [hB_x_ne]
    set J := ∫ u : ℝ, φ ((u : ℂ) * I) /
      (blaschke ν S ((u : ℂ) * I) * ((u : ℂ) * I - (x : ℂ)) * ((u : ℂ) * I + (x : ℂ)))
    have h0 := congr_arg (fun z ↦ blaschke ν S (x : ℂ) * (((x / Real.pi : ℝ) : ℂ) * z)) hsplit
    rw [mul_add, mul_add, mul_add, mul_add, mul_zero, mul_zero,
      ← mul_assoc (blaschke ν S (x : ℂ)) _ J, hsum_s] at h0
    have hrx_term : blaschke ν S (x : ℂ) * (((x / Real.pi : ℝ) : ℂ) *
        (rx * ((Real.pi / x : ℝ) : ℂ))) = φ (x : ℂ) := by
      calc _ = (blaschke ν S (x : ℂ) * rx) *
              (((x / Real.pi : ℝ) : ℂ) * ((Real.pi / x : ℝ) : ℂ)) := by ring
        _ = φ (x : ℂ) := by rw [hB_rx, hmul, mul_one]
    rw [hrx_term] at h0
    linear_combination h0
  have hB_le1 : ‖blaschke ν S (x : ℂ)‖ ≤ 1 := by
    rw [norm_blaschke_ofReal_pos hx hS]
    exact Finset.prod_le_one₀
      (fun j hj ↦ div_nonneg (by linarith [hS j hj]) (by linarith [hS j hj]))
      fun j hj ↦ (div_le_one (by linarith [hS j hj])).mpr (by linarith [hS j hj])
  have hp1 : ‖-(blaschke ν S (x : ℂ) * ((x / Real.pi : ℝ) : ℂ)) * (∫ u : ℝ, φ ((u : ℂ) * I) /
      (blaschke ν S ((u : ℂ) * I) * ((u : ℂ) * I - (x : ℂ)) * ((u : ℂ) * I + (x : ℂ))))‖ ≤
      B * (∏ j ∈ S, (ν j - x) / (ν j + x)) := by
    rw [norm_mul, norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by positivity), norm_blaschke_ofReal_pos hx hS]
    have hint_le : ‖∫ u : ℝ, φ ((u : ℂ) * I) / (blaschke ν S ((u : ℂ) * I) *
        ((u : ℂ) * I - (x : ℂ)) * ((u : ℂ) * I + (x : ℂ)))‖ ≤ B * (Real.pi / x) := by
      refine (norm_integral_le_integral_norm _).trans ((integral_mono hint_main.norm
        ((integrable_inv_add_sq hx).const_mul B) hnorm_main).trans_eq ?_)
      rw [integral_const_mul, show ∫ u : ℝ, (x ^ 2 + u ^ 2)⁻¹ = Real.pi / x by
        rw [eq_div_iff hx.ne', mul_comm]
        simpa [div_eq_mul_inv, integral_const_mul] using integral_inv_add_sq_eq_pi hx]
    have hprod_nn : 0 ≤ ∏ j ∈ S, (ν j - x) / (ν j + x) :=
      Finset.prod_nonneg fun j hj ↦ div_nonneg (by linarith [hS j hj]) (by linarith [hS j hj])
    calc (∏ j ∈ S, (ν j - x) / (ν j + x)) * (x / Real.pi) * _
        ≤ (∏ j ∈ S, (ν j - x) / (ν j + x)) * (x / Real.pi) * (B * (Real.pi / x)) :=
          mul_le_mul_of_nonneg_left hint_le (mul_nonneg hprod_nn (by positivity))
      _ = B * (∏ j ∈ S, (ν j - x) / (ν j + x)) := by field_simp [hx.ne', Real.pi_pos.ne']
  have hp2 : ‖blaschke ν S (x : ℂ) * ∑ k ∈ S, rk k * ((2 * x / (ν k + x) : ℝ) : ℂ)‖ ≤
      4 * ∑ k ∈ S, ‖φ (ν k : ℂ)‖ * ∏ j ∈ S.erase k, (ν k + ν j) / |ν k - ν j| := by
    rw [norm_mul, Finset.mul_sum]
    refine (mul_le_of_le_one_left (norm_nonneg _) hB_le1).trans ((norm_sum_le _ _).trans
      (Finset.sum_le_sum fun k hk ↦ ?_))
    have hk2 := hS k hk
    have hkx : 0 < ν k - x := by linarith
    have hkpx : 0 < ν k + x := by linarith
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (div_pos (by linarith) hkpx)]
    simp only [rk, blaschkeResidueNode, norm_div, norm_mul, ← ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hkx]
    rw [div_eq_mul_inv, mul_inv, ← norm_inv, norm_inv_blaschkeFactor_at hpos hk]
    have hcoeff : (2 * ν k) * (2 * x / (ν k + x)) * (ν k - x)⁻¹ ≤ 4 := by
      rw [show (2 * ν k) * (2 * x / (ν k + x)) * (ν k - x)⁻¹ =
        (4 * ν k * x) / ((ν k + x) * (ν k - x)) by field_simp [hkx.ne', hkpx.ne']; ring,
        div_le_iff₀ (mul_pos hkpx hkx)]; nlinarith
    have hpn : 0 ≤ ∏ j ∈ S.erase k, (ν k + ν j) / |ν k - ν j| :=
      Finset.prod_nonneg fun j hj ↦
        div_nonneg (by linarith [hpos k hk, hpos j (Finset.mem_of_mem_erase hj)]) (abs_nonneg _)
    calc _ = ((2 * ν k) * (2 * x / (ν k + x)) * (ν k - x)⁻¹) *
            (‖φ (ν k : ℂ)‖ * ∏ j ∈ S.erase k, (ν k + ν j) / |ν k - ν j|) := by ring
      _ ≤ 4 * _ := mul_le_mul_of_nonneg_right hcoeff (mul_nonneg (norm_nonneg _) hpn)
  rw [hφx_eq]; exact (norm_sub_le _ _).trans (add_le_add hp1 hp2)

end CauchyResidueEstimate

end MeasureTheory

end
