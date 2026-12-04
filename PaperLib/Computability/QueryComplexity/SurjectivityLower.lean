module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import PaperLib.Computability.QueryComplexity.ApproxDegBenchmarks
public import PaperLib.Computability.QueryComplexity.ApproximateDegreeDual
public import PaperLib.Computability.QueryComplexity.FrequencyDualTruncation

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
import PaperLib.Computability.QueryComplexity.FrequencySymmetrization
import PaperLib.Computability.QueryComplexity.LagrangeGridDual
import PaperLib.Computability.QueryComplexity.ThresholdGridDual

/-!
# Approximate Degree Lower Bound for Surjectivity

This module proves unconditionally (under standard Lean axioms) the Bun–Kothari–Thaler
approximate degree lower bound $\widetilde{\deg}_{1/3}(\mathrm{SURJ}_{2^{b+1}, 2^b}) \ge
C (2^{b+1})^{3/4}$ for all $b \ge b_0$, together with reusable single-coordinate frequency-dual
composition helpers and the boundary/sharpness theorems for surjectivity and $1$-element
distinctness.

## Main results

* `PaperLib.QueryComplexity.signApproxDegree_kEDFun_one_eq_zero`: sharpness at $k = 1$.
* `PaperLib.QueryComplexity.signApproxDegree_surjFun_zero_eq_zero`: boundary at $b = 0$.
* `PaperLib.QueryComplexity.signApproxDegree_surjFun_le_mul`: trivial upper bound.
* `PaperLib.QueryComplexity.mvPureHighDegree_sherstovReweight_one`: single-coordinate Sherstov
  reweighting pure-high-degree composition on `Fin R' → Fin (T + 1)`.
* `PaperLib.QueryComplexity.bkt_surj_apdeg_lower`: $\Omega((2^{b+1})^{3/4})$ approximate degree
  lower bound for $\mathrm{SURJ}_{2^{b+1}, 2^b}$.

## References

* [M. Bun, R. Kothari, J. Thaler, *The polynomial method strikes back: tight quantum query bounds
  via dual polynomials*, Theory of Computing 16 (2020), pp. 1–71;
  DOI: 10.4086/toc.2020.v016a010]
-/

public section

open scoped BigOperators
open Finset Cslib Cslib.BitString Polynomial

namespace PaperLib.QueryComplexity

/-! ### Base and sharpness theorems -/

/-- Sharpness at $k = 1$: for $N \ge 1$, $1\mathrm{ED}_{N, 2^b}$ is identically `false`, so its
approximate degree vanishes for every $\varepsilon \ge 0$. -/
theorem signApproxDegree_kEDFun_one_eq_zero {N b : ℕ} (hN : 1 ≤ N) {ε : ℝ} (hε : 0 ≤ ε) :
    signApproxDegree ε (kEDFun 1 N b) = 0 := by
  refine Nat.le_zero.mp (signApproxDegree_le_of_mem_lowDegree
    (p := fun _ => (1 : ℝ)) (const_mem_lowDegree 0 1) fun x => ?_)
  rw [kEDFun_one_eq_false hN, signVal_false, sub_self, abs_zero]
  exact hε

/-- Boundary at $b = 0$: for $N \ge 1$, $\mathrm{SURJ}_{N, 1}$ is identically `true`, so its
approximate degree vanishes for every $\varepsilon \ge 0$. -/
theorem signApproxDegree_surjFun_zero_eq_zero {N : ℕ} (hN : 1 ≤ N) {ε : ℝ} (hε : 0 ≤ ε) :
    signApproxDegree ε (surjFun N 0) = 0 := by
  refine Nat.le_zero.mp (signApproxDegree_le_of_mem_lowDegree
    (p := fun _ => (-1 : ℝ)) (const_mem_lowDegree 0 (-1)) fun x => ?_)
  rw [surjFun_zero_bits hN, signVal_true, sub_self, abs_zero]
  exact hε

/-- Trivial upper bound: $\widetilde{\deg}_\varepsilon(\mathrm{SURJ}_{N, 2^b}) \le N b$. -/
theorem signApproxDegree_surjFun_le_mul {N b : ℕ} {ε : ℝ} (hε : 0 ≤ ε) :
    signApproxDegree ε (surjFun N b) ≤ N * b :=
  signApproxDegree_le_card hε (surjFun N b)

/-! ### Reusable analytic and single-coordinate frequency-dual helpers -/

lemma two_pow_le_exp_nat (m : ℕ) : ((2 : ℝ) ^ m) ≤ Real.exp (m : ℝ) := by
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  calc ((2 : ℝ) ^ m) ≤ (Real.exp 1) ^ m := pow_le_pow_left₀ (by norm_num) h2 m
    _ = Real.exp (m : ℝ) := by rw [← Real.exp_nat_mul, mul_one]

lemma exp_neg_two_mul_le_one_sub {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    Real.exp (-2 * x) ≤ 1 - x := by
  have h1 : 1 + 2 * x ≤ Real.exp (2 * x) := by linarith [Real.add_one_le_exp (2 * x)]
  have h2 : (1 - x) * (1 + 2 * x) ≥ 1 := by nlinarith
  have hpos : 0 < Real.exp (2 * x) := Real.exp_pos (2 * x)
  rw [show -2 * x = -(2 * x) by ring, Real.exp_neg, inv_le_comm₀ hpos (by linarith)]
  have hinv : (1 - x)⁻¹ ≤ 1 + 2 * x := by
    rw [inv_le_iff_one_le_mul₀ (by linarith)]; linarith
  exact hinv.trans h1

lemma nat_le_two_pow (n : ℕ) : n ≤ 2 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    rw [pow_succ]; omega

lemma pureHighDegree_neg {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ψ : (ι → Bool) → ℝ} {d : ℕ} (h : PureHighDegree ψ d) :
    PureHighDegree (fun y => -ψ y) d := by
  have h1 := pureHighDegree_smul h (-1 : ℝ)
  simpa using h1

lemma pureHighDegree_comp_not {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ψ : (ι → Bool) → ℝ} {d : ℕ} (h : PureHighDegree ψ d) :
    PureHighDegree (fun y => ψ (fun i => !y i)) d := by
  rw [pureHighDegree_iff_fourierCoeff] at h ⊢
  intro S hS
  have hinner : innerSum (fun y => ψ (fun i => !y i)) (chi ℝ S) = 0 := by
    let e : (ι → Bool) ≃ (ι → Bool) :=
      { toFun := fun y i => !y i
        invFun := fun y i => !y i
        left_inv := fun y => funext fun i => Bool.not_not (y i)
        right_inv := fun y => funext fun i => Bool.not_not (y i) }
    rw [innerSum_eq_sum]
    have hchi_not : ∀ y : ι → Bool, chi ℝ S (e y) = (-1 : ℝ) ^ S.card * chi ℝ S y := by
      intro y
      simp only [chi_eq_prod_signVal, e, Equiv.coe_fn_mk]
      have h1 : ∀ i ∈ S, signVal (!y i) = (-1 : ℝ) * signVal (y i) := fun i _ => by
        cases y i <;> simp
      rw [Finset.prod_congr rfl h1, Finset.prod_mul_distrib, Finset.prod_const]
    have hsum := Fintype.sum_equiv e (fun y => ψ (e y) * chi ℝ S y)
      (fun y => ψ y * chi ℝ S (e y)) (fun y => by simp [e])
    change ∑ x, ψ (e x) * chi ℝ S x = 0
    rw [hsum]
    have hrew : ∑ y, ψ y * chi ℝ S (e y) = (-1 : ℝ) ^ S.card * innerSum ψ (chi ℝ S) := by
      rw [innerSum_eq_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => by rw [hchi_not y]; ring
    rw [hrew, innerSum_chi_eq_two_pow_mul_fourierCoeff, h S hS, mul_zero, mul_zero]
  rw [innerSum_chi_eq_two_pow_mul_fourierCoeff] at hinner
  exact (mul_eq_zero.mp hinner).resolve_left (by positivity)

private lemma mvPureHighDegree_of_univariate {T d : ℕ} {ω : Fin (T + 1) → ℝ}
    (hω : ∀ u : Polynomial ℝ, u.natDegree ≤ d →
      ∑ t : Fin (T + 1), ω t * u.eval (t.1 : ℝ) = 0) :
    mvPureHighDegree (fun u : Fin 1 → Fin (T + 1) => ω (u 0)) d := by
  rw [mvPureHighDegree_iff_monomial]
  intro m hm
  have hm0 : m 0 ≤ d := by simpa using hm
  have h1 := hω (X ^ m 0) (by simp [hm0])
  let e : (Fin 1 → Fin (T + 1)) ≃ Fin (T + 1) :=
    { toFun := fun u => u 0
      invFun := fun t _ => t
      left_inv := fun u => funext fun i => by rw [Fin.eq_zero i]
      right_inv := fun _ => rfl }
  have hsum := Fintype.sum_equiv e
    (fun u : Fin 1 → Fin (T + 1) => ω (u 0) * ∏ q : Fin 1, ((u q).1 : ℝ) ^ (m q))
    (fun t : Fin (T + 1) => ω t * (X ^ m 0 : Polynomial ℝ).eval (t.1 : ℝ))
    (fun u => by simp [e])
  rw [hsum, h1]

/-- Single-coordinate (`L = 1`) specialization of `mvPureHighDegree_sherstovReweight` on
`Fin R' → Fin (T + 1)`. -/
theorem mvPureHighDegree_sherstovReweight_one {R' T d_out d_in k : ℕ} (hk : k ≤ d_out)
    (ψ : BitString R' → ℝ) (hψ : PureHighDegree ψ d_out)
    (ω : Fin (T + 1) → ℝ)
    (hω : ∀ u : Polynomial ℝ, u.natDegree ≤ d_in →
      ∑ t : Fin (T + 1), ω t * u.eval (t.1 : ℝ) = 0)
    (α : Bool → Fin (T + 1) → ℝ) :
    mvPureHighDegree (fun w : Fin R' → Fin (T + 1) =>
      ∑ y : BitString R', ψ y * (∏ r : Fin R', signedComponent ω (y r) (w r)) *
        sherstovWeightPoly k (fun r => α (y r) (w r)))
      ((d_out + 1 - k) * (d_in + 1) - 1) := by
  have h1 := mvPureHighDegree_sherstovReweight (N := R') (L := 1) (T := T) hk ψ hψ
    (fun u : Fin 1 → Fin (T + 1) => ω (u 0)) (mvPureHighDegree_of_univariate hω)
    (fun b u => α b (u 0))
  rw [mvPureHighDegree_iff_monomial] at h1 ⊢
  intro d hd
  let eR : Fin (R' * 1) ≃ Fin R' := finCongr (mul_one R')
  let d' : Fin (R' * 1) →₀ ℕ := d.equivMapDomain eR.symm
  have hd'_sum : ∑ p : Fin (R' * 1), d' p ≤ (d_out + 1 - k) * (d_in + 1) - 1 := by
    have heq : ∑ p : Fin (R' * 1), d' p = ∑ r : Fin R', d r :=
      Fintype.sum_equiv eR (fun p => d' p) (fun r => d r) (fun p => by
        simp [d', Finsupp.equivMapDomain_apply])
    rwa [heq]
  have h0 := h1 d' hd'_sum
  let eW : (Fin (R' * 1) → Fin (T + 1)) ≃ (Fin R' → Fin (T + 1)) :=
    Equiv.arrowCongr eR (Equiv.refl _)
  have hfin_eq : ∀ r : Fin R', finProdFinEquiv (r, (0 : Fin 1)) = eR.symm r := fun r =>
    Fin.ext (by simp [eR, finProdFinEquiv])
  have hsum := Fintype.sum_equiv eW
    (fun w : Fin (R' * 1) → Fin (T + 1) =>
      (∑ y : BitString R', ψ y *
        (∏ r : Fin R', signedComponent (fun u : Fin 1 → Fin (T + 1) => ω (u 0)) (y r)
          (fun q => w (finProdFinEquiv (r, q)))) *
        sherstovWeightPoly k (fun r => α (y r) (w (finProdFinEquiv (r, 0))))) *
      ∏ p : Fin (R' * 1), ((w p).1 : ℝ) ^ (d' p))
    (fun w : Fin R' → Fin (T + 1) =>
      (∑ y : BitString R', ψ y * (∏ r : Fin R', signedComponent ω (y r) (w r)) *
        sherstovWeightPoly k (fun r => α (y r) (w r))) *
      ∏ r : Fin R', ((w r).1 : ℝ) ^ (d r))
    (fun w => by
      congr 1
      · refine Finset.sum_congr rfl fun y _ => ?_
        have hcomp : ∀ r : Fin R',
            signedComponent (fun u : Fin 1 → Fin (T + 1) => ω (u 0)) (y r)
              (fun q => w (finProdFinEquiv (r, q))) =
            signedComponent ω (y r) (eW w r) := fun r => by
          rw [signedComponent_eq, signedComponent_eq]
          change |ω (w (finProdFinEquiv (r, 0)))| + signVal (y r) * ω (w (finProdFinEquiv (r, 0))) =
            |ω (w (eR.symm r))| + signVal (y r) * ω (w (eR.symm r))
          rw [hfin_eq]
        have harg : (fun r : Fin R' => α (y r) (w (finProdFinEquiv (r, 0)))) =
            fun r : Fin R' => α (y r) (eW w r) := by
          funext r
          change α (y r) (w (finProdFinEquiv (r, 0))) = α (y r) (w (eR.symm r))
          rw [hfin_eq]
        simp_rw [hcomp, harg]
      · exact Fintype.prod_equiv eR _ _ fun p => by
          simp [eW, d', Finsupp.equivMapDomain_apply])
  rw [← hsum]
  exact h0

lemma mvWeight_markov_tail {R' T W : ℕ} {μ : ℝ}
    (P : (Fin R' → Fin (T + 1)) → ℝ) (hP_nn : ∀ w, 0 ≤ P w) :
    ∑ w : Fin R' → Fin (T + 1) with mvWeight w = W, P w ≤
      Real.exp (-μ * (W : ℝ)) *
        ∑ w : Fin R' → Fin (T + 1), P w * Real.exp (μ * (mvWeight w : ℝ)) := by
  have h1 : ∑ w : Fin R' → Fin (T + 1) with mvWeight w = W, P w * Real.exp (μ * (W : ℝ)) ≤
      ∑ w : Fin R' → Fin (T + 1), P w * Real.exp (μ * (mvWeight w : ℝ)) := by
    calc ∑ w with mvWeight w = W, P w * Real.exp (μ * (W : ℝ))
        = ∑ w with mvWeight w = W, P w * Real.exp (μ * (mvWeight w : ℝ)) :=
          Finset.sum_congr rfl fun w hw => by rw [(Finset.mem_filter.mp hw).2]
      _ ≤ ∑ w : Fin R' → Fin (T + 1), P w * Real.exp (μ * (mvWeight w : ℝ)) :=
          Finset.sum_le_univ_sum_of_nonneg fun w => mul_nonneg (hP_nn w) (Real.exp_nonneg _)
  rw [← Finset.sum_mul] at h1
  have h2 := mul_le_mul_of_nonneg_left h1 (Real.exp_nonneg (-μ * (W : ℝ)))
  have hcancel : Real.exp (-μ * (W : ℝ)) *
      ((∑ w with mvWeight w = W, P w) * Real.exp (μ * (W : ℝ))) =
      ∑ w with mvWeight w = W, P w := by
    rw [mul_left_comm, ← Real.exp_add]; simp
  linarith

lemma sum_prod_exp_mvWeight {R' T : ℕ} (μ : ℝ) (g : Fin R' → Fin (T + 1) → ℝ) :
    ∑ w : Fin R' → Fin (T + 1), (∏ r : Fin R', g r (w r)) * Real.exp (μ * (mvWeight w : ℝ)) =
      ∏ r : Fin R', ∑ t : Fin (T + 1), g r t * Real.exp (μ * (t.1 : ℝ)) := by
  have hstep : ∀ w : Fin R' → Fin (T + 1),
      (∏ r : Fin R', g r (w r)) * Real.exp (μ * (mvWeight w : ℝ)) =
        ∏ r : Fin R', (g r (w r) * Real.exp (μ * ((w r).1 : ℝ))) := by
    intro w
    have hexp : Real.exp (μ * (mvWeight w : ℝ)) = ∏ r : Fin R', Real.exp (μ * ((w r).1 : ℝ)) := by
      rw [← Real.exp_sum, mvWeight_eq_sum, Nat.cast_sum, Finset.mul_sum]
    rw [hexp, Finset.prod_mul_distrib]
  simp_rw [hstep]
  exact (Fintype.prod_sum (fun r t => g r t * Real.exp (μ * (t.1 : ℝ)))).symm

lemma fin_sum_of_support_subset {T : ℕ} {S : Finset ℕ} (hS : S ⊆ Finset.range (T + 1))
    (f : ℕ → ℝ) (hf0 : ∀ t, t ∉ S → f t = 0) :
    ∑ t : Fin (T + 1), f t.1 = ∑ t ∈ S, f t := by
  have h1 : ∑ t : Fin (T + 1), f t.1 = ∑ t ∈ Finset.range (T + 1), f t := by
    rw [Fin.sum_univ_eq_sum_range f (T + 1)]
  rw [h1]
  exact (Finset.sum_subset hS fun t _ hnot => hf0 t hnot).symm

lemma signedComponent_pos_sum_eq {T : ℕ} {S : Finset ℕ} (hS : S ⊆ Finset.range (T + 1))
    {ω : ℕ → ℝ} (hω0 : ∀ t, t ∉ S → ω t = 0) (f : ℕ → ℝ) :
    ∑ t : Fin (T + 1), signedComponent (fun u : Fin (T + 1) => ω u.1) false t * f t.1 =
      2 * ∑ t ∈ S with 0 < ω t, ω t * f t := by
  have h1 : ∑ t : Fin (T + 1), signedComponent (fun u : Fin (T + 1) => ω u.1) false t * f t.1 =
      ∑ t ∈ S, (|ω t| + ω t) * f t := by
    have h := fin_sum_of_support_subset hS (fun t => (|ω t| + ω t) * f t) fun t ht => by
      simp [hω0 t ht]
    simpa only [signedComponent_eq, signVal_false, one_mul] using h
  rw [h1, ← Finset.sum_filter_add_sum_filter_not S (fun t => 0 < ω t)]
  have hnot : ∑ t ∈ S with ¬ 0 < ω t, (|ω t| + ω t) * f t = 0 :=
    Finset.sum_eq_zero fun t ht => by
      have hle : ω t ≤ 0 := not_lt.mp (Finset.mem_filter.mp ht).2
      rw [abs_of_nonpos hle]; ring
  rw [hnot, add_zero, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t ht => ?_
  rw [abs_of_pos (Finset.mem_filter.mp ht).2]; ring

lemma signedComponent_neg_sum_eq {T : ℕ} {S : Finset ℕ} (hS : S ⊆ Finset.range (T + 1))
    {ω : ℕ → ℝ} (hω0 : ∀ t, t ∉ S → ω t = 0) (f : ℕ → ℝ) :
    ∑ t : Fin (T + 1), signedComponent (fun u : Fin (T + 1) => ω u.1) true t * f t.1 =
      2 * ∑ t ∈ S with ω t < 0, |ω t| * f t := by
  have h1 : ∑ t : Fin (T + 1), signedComponent (fun u : Fin (T + 1) => ω u.1) true t * f t.1 =
      ∑ t ∈ S, (|ω t| - ω t) * f t := by
    have h := fin_sum_of_support_subset hS (fun t => (|ω t| - ω t) * f t) fun t ht => by
      simp [hω0 t ht]
    simpa only [signedComponent_eq, signVal_true, neg_one_mul, ← sub_eq_add_neg] using h
  rw [h1, ← Finset.sum_filter_add_sum_filter_not S (fun t => ω t < 0)]
  have hnot : ∑ t ∈ S with ¬ ω t < 0, (|ω t| - ω t) * f t = 0 :=
    Finset.sum_eq_zero fun t ht => by
      have hge : 0 ≤ ω t := not_lt.mp (Finset.mem_filter.mp ht).2
      rw [abs_of_nonneg hge]; ring
  rw [hnot, add_zero, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t ht => ?_
  rw [abs_of_neg (Finset.mem_filter.mp ht).2]; ring

/-! ### Bun–Kothari–Thaler lower bound for `SURJ` -/

/-- **Bun–Kothari–Thaler approximate degree lower bound for surjectivity**:
there exist constants $C > 0$, $p \in \mathbb{N}$, and $b_0 \ge 1$ such that for all $b \ge b_0$,
$\widetilde{\deg}_{1/3}(\mathrm{SURJ}_{2^{b+1}, 2^b}) \ge C (2^{b+1})^{3/4} / b^p$. -/
theorem bkt_surj_apdeg_lower :
    ∃ (C : ℝ) (p b₀ : ℕ), 0 < C ∧ 1 ≤ b₀ ∧
      ∀ b : ℕ, b₀ ≤ b →
        C * ((2 : ℝ) ^ (b + 1)) ^ (3 / 4 : ℝ) / ((b : ℝ) ^ p) ≤
          (signApproxDegree (1 / 3) (surjFun (2 ^ (b + 1)) b) : ℝ) := by
  refine ⟨(2 : ℝ) ^ (-23 : ℤ), 0, 60, by positivity, by omega, ?_⟩
  intro b hb
  simp only [pow_zero, div_one]
  set q := b / 4
  have hq15 : 15 ≤ q := by omega
  have h4q_le : 4 * q ≤ b := by omega
  have hb_lt : b + 1 ≤ 4 * (q + 1) := by omega
  set R' := 2 ^ b - 1
  set W_max := 2 ^ (b + 1) - 1
  set d_out := 2 ^ (2 * q - 8)
  set d_in := 2 ^ (q - 12)
  set T := 10000 * d_in ^ 2
  have hd_out_pos : 1 ≤ d_out := Nat.one_le_two_pow
  have hd_in_pos : 1 ≤ d_in := Nat.one_le_two_pow
  have hR'_ge : 10000 * 1 * d_out ^ 2 ≤ R' := by
    have h1 : d_out ^ 2 = 2 ^ (4 * q - 16) := by
      simp only [d_out, ← pow_mul]; congr 1; omega
    have h2 : 2 ^ (4 * q) = 2 ^ 16 * 2 ^ (4 * q - 16) := by
      rw [← pow_add]; congr 1; omega
    have h3 : 2 ^ (4 * q) ≤ 2 ^ b := Nat.pow_le_pow_right (by norm_num) h4q_le
    have h4 : 2 ^ (4 * q - 16) ≥ 1 := Nat.one_le_two_pow
    omega
  have hW_max_eq : W_max = 2 * R' + 1 := by
    have : 2 ^ (b + 1) = 2 * 2 ^ b := by rw [pow_succ]; ring
    have : 1 ≤ 2 ^ b := Nat.one_le_two_pow
    omega
  let ψ_OR := scaledOuterDual 1 d_out R'
  obtain ⟨hψ_l1, hψ_phd, _, _, hψ_corr⟩ := scaledOuterDual_spec (K := 1) le_rfl hd_out_pos hR'_ge
  let ψ : BitString R' → ℝ := fun y => -ψ_OR (fun r => !y r)
  have hψ_l1' : l1Norm ψ = 1 := by
    rw [l1Norm_eq_sum]
    let e : BitString R' ≃ BitString R' :=
      { toFun := fun y r => !y r
        invFun := fun y r => !y r
        left_inv := fun y => funext fun r => Bool.not_not (y r)
        right_inv := fun y => funext fun r => Bool.not_not (y r) }
    have hsum := Fintype.sum_equiv e (fun y => |ψ y|) (fun y => |ψ_OR y|)
      (fun y => by simp [ψ, e])
    rw [hsum, ← l1Norm_eq_sum, hψ_l1]
  have hψ_phd' : PureHighDegree ψ d_out := pureHighDegree_neg (pureHighDegree_comp_not hψ_phd)
  have hψ_corr' : 98 / 100 ≤ innerSum ψ (fun y => signVal (threshold R' R' y)) := by
    let e : BitString R' ≃ BitString R' :=
      { toFun := fun y r => !y r
        invFun := fun y r => !y r
        left_inv := fun y => funext fun r => Bool.not_not (y r)
        right_inv := fun y => funext fun r => Bool.not_not (y r) }
    have hsign : ∀ y : BitString R',
        signVal (threshold R' R' y) = -signVal (threshold R' 1 (e y)) := by
      intro y
      have hne : threshold R' R' y = !threshold R' 1 (e y) := by
        rw [Bool.eq_iff_iff]
        simp only [threshold_apply, decide_eq_true_eq, Bool.not_eq_true',
          decide_eq_false_iff_not, not_le]
        have hcomp : weight (e y) = R' - weight y := by
          have h1 : weight (e y) = #{r : Fin R' | y r = false} := by
            simp only [weight, e, Equiv.coe_fn_mk, Bool.not_eq_true']
          rw [h1]; simpa [Fintype.card_fin] using card_filter_eq_false_eq_card_sub_weight y
        have hle : weight y ≤ R' := by simpa [Fintype.card_fin] using weight_le (x := y)
        omega
      rw [hne]; cases threshold R' 1 (e y) <;> simp
    rw [innerSum_eq_sum]
    have hsum := Fintype.sum_equiv e (fun y => ψ y * signVal (threshold R' R' y))
      (fun y => ψ_OR y * signVal (threshold R' 1 y))
      (fun y => by simp only [ψ, hsign y, e, Equiv.coe_fn_mk]; ring)
    rw [hsum, ← innerSum_eq_sum]
    exact hψ_corr
  set S_in := familyASupport 100 10000 d_in
  set ω_nat := familyADual 100 10000 d_in
  obtain ⟨hω_l1, hω_orth, _, hω_os, hω_err, hω_mgf_pos, hω_mgf_neg⟩ :=
    familyADual_spec (B := 100) (c := 10000) (d := d_in) (by omega) (by omega) hd_in_pos
  have hS_sub : S_in ⊆ Finset.range (T + 1) :=
    familyASupport_subset_range (by omega) (by omega) hd_in_pos
  have hω_zero : ∀ t, t ∉ S_in → ω_nat t = 0 := fun t ht =>
    familyADual_eq_zero_of_not_mem 100 10000 d_in t ht
  let ω : Fin (T + 1) → ℝ := fun t => ω_nat t.1
  have hω_l1_fin : ∑ t : Fin (T + 1), |ω t| = 1 := by
    rw [fin_sum_of_support_subset hS_sub (fun t => |ω_nat t|) (fun t ht => by simp [hω_zero t ht])]
    exact hω_l1
  have hω_orth_fin : ∀ u : Polynomial ℝ, u.natDegree ≤ d_in + 1 →
      ∑ t : Fin (T + 1), ω t * u.eval (t.1 : ℝ) = 0 := fun u hu => by
    rw [fin_sum_of_support_subset hS_sub (fun t => ω_nat t * u.eval (t : ℝ))
      (fun t ht => by simp [hω_zero t ht])]
    exact hω_orth u hu
  have hω_bal_fin : ∑ t : Fin (T + 1), ω t = 0 := by simpa using hω_orth_fin 1 (by simp)
  let Φ₀ : (Fin R' → Fin (T + 1)) → ℝ := fun w =>
    ∑ y : BitString R', ψ y * ∏ r : Fin R', signedComponent ω (y r) (w r)
  set D := (d_out + 1) * (d_in + 2) - 1
  have hD_pos : 1 ≤ D := by
    have : 2 * 3 ≤ (d_out + 1) * (d_in + 2) := Nat.mul_le_mul (by omega) (by omega)
    omega
  have hΦ₀_phd : mvPureHighDegree Φ₀ D := by
    have h := mvPureHighDegree_sherstovReweight_one (k := 0) (Nat.zero_le d_out) ψ hψ_phd'
      ω hω_orth_fin (fun _ _ => 0)
    simpa only [Φ₀, sherstovWeightPoly_zero, mul_one, Nat.sub_zero] using h
  have hΦ₀_l1 : ∑ w : Fin R' → Fin (T + 1), |Φ₀ w| ≤ 1 := by
    calc ∑ w : Fin R' → Fin (T + 1), |Φ₀ w|
        ≤ ∑ w : Fin R' → Fin (T + 1), ∑ y : BitString R',
            |ψ y| * ∏ r : Fin R', signedComponent ω (y r) (w r) := by
          refine Finset.sum_le_sum fun w _ => (Finset.abs_sum_le_sum_abs _ _).trans ?_
          refine Finset.sum_le_sum fun y _ => ?_
          rw [abs_mul, abs_of_nonneg (Finset.prod_nonneg fun r _ => signedComponent_nonneg _ _ _)]
      _ = ∑ y : BitString R', |ψ y| *
            ∑ w : Fin R' → Fin (T + 1), ∏ r : Fin R', signedComponent ω (y r) (w r) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun y _ => (Finset.mul_sum _ _ _).symm
      _ = ∑ y : BitString R', |ψ y| * 1 := by
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [← Fintype.prod_sum (fun r t => signedComponent ω (y r) t)]
          have h1 : ∀ r : Fin R', ∑ t : Fin (T + 1), signedComponent ω (y r) t = 1 := fun r =>
            sum_signedComponent hω_l1_fin hω_bal_fin (y r)
          simp [h1]
      _ = 1 := by simpa [l1Norm_eq_sum] using hψ_l1'
  let F : (Fin R' → Fin (T + 1)) → Bool := fun w => decide (∀ r : Fin R', 1 ≤ (w r).1)
  have hΦ₀_corr : 94 / 100 ≤ ∑ w : Fin R' → Fin (T + 1), Φ₀ w * signVal (F w) := by
    have hslice : ∀ y : BitString R',
        |(∑ w : Fin R' → Fin (T + 1),
            (∏ r : Fin R', signedComponent ω (y r) (w r)) * signVal (F w)) -
          signVal (threshold R' R' y)| ≤ 1 / 25 := by
      intro y
      have hprob1 : ∑ w : Fin R' → Fin (T + 1),
          ∏ r : Fin R', signedComponent ω (y r) (w r) = 1 := by
        rw [← Fintype.prod_sum (fun r t => signedComponent ω (y r) t)]
        exact Finset.prod_eq_one fun r _ => sum_signedComponent hω_l1_fin hω_bal_fin (y r)
      by_cases hy : threshold R' R' y = true
      · have hall_y : ∀ r : Fin R', y r = true := by
          have hw : R' ≤ weight y := by simpa [threshold_apply] using hy
          have hcard : #{r : Fin R' | y r = true} = R' :=
            le_antisymm (by
              simpa [Fintype.card_fin] using
                Finset.card_le_univ (Finset.univ.filter fun r : Fin R' => y r = true)) hw
          have huniv : (Finset.univ.filter fun r : Fin R' => y r = true) = Finset.univ :=
            Finset.eq_univ_of_card _ (by simpa [Fintype.card_fin] using hcard)
          intro r; have := Finset.ext_iff.mp huniv r; simpa using this
        have hEq : ∑ w : Fin R' → Fin (T + 1),
              (∏ r : Fin R', signedComponent ω (y r) (w r)) * signVal (F w) = -1 := by
          have hcongr : ∑ w : Fin R' → Fin (T + 1),
                (∏ r : Fin R', signedComponent ω (y r) (w r)) * signVal (F w) =
              ∑ w : Fin R' → Fin (T + 1), -(∏ r : Fin R', signedComponent ω (y r) (w r)) := by
            refine Finset.sum_congr rfl fun w _ => ?_
            by_cases hFw : F w = true
            · rw [hFw, signVal_true]; ring
            · have hex : ∃ r₀ : Fin R', (w r₀).1 = 0 := by
                simp only [F, decide_eq_true_eq, not_forall, not_le] at hFw
                obtain ⟨r₀, hr₀⟩ := hFw; exact ⟨r₀, by omega⟩
              obtain ⟨r₀, hr₀⟩ := hex
              have hsc0 : signedComponent ω (y r₀) (w r₀) = 0 := by
                rw [hall_y r₀, signedComponent_eq, signVal_true, neg_one_mul]
                have hnn : 0 ≤ ω (w r₀) := by
                  by_contra hlt; push Not at hlt
                  have := hω_os (w r₀).1 hlt; omega
                rw [abs_of_nonneg hnn]; ring
              rw [Finset.prod_eq_zero (Finset.mem_univ r₀) hsc0]; ring
          rw [hcongr, Finset.sum_neg_distrib, hprob1]
        rw [hy, signVal_true, hEq, sub_self, abs_zero]; norm_num
      · have hyf : threshold R' R' y = false := Bool.eq_false_iff.mpr hy
        have hex_false : ∃ r₀ : Fin R', y r₀ = false := by
          by_contra hall; push Not at hall
          have hall' : ∀ r : Fin R', y r = true := fun r =>
            Bool.eq_true_of_not_eq_false (hall r)
          have hw : weight y = R' := by simp [weight, hall']
          have : threshold R' R' y = true := by simp [threshold_apply, hw]
          rw [this] at hyf; cases hyf
        obtain ⟨r₀, hr₀⟩ := hex_false
        have hdiff : 1 - ∑ w : Fin R' → Fin (T + 1),
              (∏ r : Fin R', signedComponent ω (y r) (w r)) * signVal (F w) =
            2 * ∑ w with F w = true, ∏ r : Fin R', signedComponent ω (y r) (w r) := by
          have h1 : 1 - ∑ w : Fin R' → Fin (T + 1),
                (∏ r : Fin R', signedComponent ω (y r) (w r)) * signVal (F w) =
              ∑ w : Fin R' → Fin (T + 1),
                (∏ r : Fin R', signedComponent ω (y r) (w r)) * (1 - signVal (F w)) := by
            calc 1 - ∑ w : Fin R' → Fin (T + 1),
                    (∏ r : Fin R', signedComponent ω (y r) (w r)) * signVal (F w)
                = (∑ w : Fin R' → Fin (T + 1), ∏ r : Fin R', signedComponent ω (y r) (w r)) -
                    ∑ w : Fin R' → Fin (T + 1),
                      (∏ r : Fin R', signedComponent ω (y r) (w r)) * signVal (F w) := by
                  rw [hprob1]
              _ = ∑ w : Fin R' → Fin (T + 1),
                    (∏ r : Fin R', signedComponent ω (y r) (w r)) * (1 - signVal (F w)) := by
                  rw [← Finset.sum_sub_distrib]
                  exact Finset.sum_congr rfl fun w _ => by ring
          rw [h1, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun w => F w = true)]
          have hfalse : ∑ w with ¬ F w = true,
                (∏ r : Fin R', signedComponent ω (y r) (w r)) * (1 - signVal (F w)) = 0 :=
            Finset.sum_eq_zero fun w hw => by
              have hwf : F w = false := Bool.eq_false_iff.mpr (Finset.mem_filter.mp hw).2
              simp [hwf]
          rw [hfalse, add_zero, Finset.mul_sum]
          refine Finset.sum_congr rfl fun w hw => by
            rw [(Finset.mem_filter.mp hw).2, signVal_true]; ring
        have hmass_le : ∑ w with F w = true, ∏ r : Fin R', signedComponent ω (y r) (w r) ≤
            2 / (100 : ℝ) := by
          have hsub : (Finset.univ.filter fun w : Fin R' → Fin (T + 1) => F w = true) ⊆
              Finset.univ.filter (fun w : Fin R' → Fin (T + 1) => 1 ≤ (w r₀).1) := fun w hw => by
            have hall := of_decide_eq_true (Finset.mem_filter.mp hw).2
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hall r₀⟩
          have hle1 := Finset.sum_le_sum_of_subset_of_nonneg hsub
            (f := fun w => ∏ r : Fin R', signedComponent ω (y r) (w r))
            fun w _ _ => Finset.prod_nonneg fun r _ => signedComponent_nonneg _ _ _
          have hmarg : ∑ w : Fin R' → Fin (T + 1) with 1 ≤ (w r₀).1,
                ∏ r : Fin R', signedComponent ω (y r) (w r) =
              ∑ t : Fin (T + 1), signedComponent ω false t * (if 1 ≤ t.1 then (1 : ℝ) else 0) := by
            rw [Finset.sum_filter]
            have hstep : ∀ w : Fin R' → Fin (T + 1),
                (if 1 ≤ (w r₀).1 then ∏ r : Fin R', signedComponent ω (y r) (w r) else 0) =
                  ∏ r : Fin R', (signedComponent ω (y r) (w r) *
                    if r = r₀ then (if 1 ≤ (w r).1 then (1 : ℝ) else 0) else 1) := by
              intro w
              rw [Finset.prod_mul_distrib, Finset.prod_ite_eq' Finset.univ r₀
                (fun r => if 1 ≤ (w r).1 then (1 : ℝ) else 0)]
              simp only [Finset.mem_univ, ↓reduceIte]
              split_ifs <;> ring
            simp_rw [hstep]
            rw [← Fintype.prod_sum (fun r t => signedComponent ω (y r) t *
              if r = r₀ then (if 1 ≤ t.1 then (1 : ℝ) else 0) else 1)]
            rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r₀)]
            have hrest : ∏ r ∈ Finset.univ.erase r₀,
                  ∑ t : Fin (T + 1), signedComponent ω (y r) t *
                    (if r = r₀ then (if 1 ≤ t.1 then (1 : ℝ) else 0) else 1) = 1 :=
              Finset.prod_eq_one fun r hr => by
                simp only [Finset.ne_of_mem_erase hr, ↓reduceIte, mul_one]
                exact sum_signedComponent hω_l1_fin hω_bal_fin (y r)
            rw [hrest, mul_one, hr₀]
            simp
          have hpos_err : ∑ t : Fin (T + 1),
                signedComponent ω false t * (if 1 ≤ t.1 then (1 : ℝ) else 0) =
              2 * ∑ t ∈ S_in with 1 ≤ t ∧ 0 < ω_nat t, ω_nat t := by
            rw [signedComponent_pos_sum_eq hS_sub hω_zero (fun t => if 1 ≤ t then (1 : ℝ) else 0)]
            congr 1
            rw [← Finset.sum_filter_add_sum_filter_not (S_in.filter fun t => 0 < ω_nat t)
              (fun t => 1 ≤ t)]
            have h0 : ∑ t ∈ (S_in.filter fun t => 0 < ω_nat t).filter (fun t => ¬ 1 ≤ t),
                ω_nat t * (if 1 ≤ t then (1 : ℝ) else 0) = 0 :=
              Finset.sum_eq_zero fun t ht => by simp [(Finset.mem_filter.mp ht).2]
            rw [h0, add_zero]
            have hfilt : (S_in.filter fun t => 0 < ω_nat t).filter (fun t => 1 ≤ t) =
                S_in.filter (fun t => 1 ≤ t ∧ 0 < ω_nat t) := by
              ext t; simp only [Finset.mem_filter]; tauto
            rw [hfilt]
            exact Finset.sum_congr rfl fun t ht => by simp [(Finset.mem_filter.mp ht).2.1]
          rw [hmarg, hpos_err] at hle1
          exact hle1.trans (by norm_num at hω_err ⊢; linarith)
        have hmass_nn : 0 ≤ ∑ w with F w = true, ∏ r : Fin R', signedComponent ω (y r) (w r) :=
          Finset.sum_nonneg fun w _ => Finset.prod_nonneg fun r _ => signedComponent_nonneg _ _ _
        rw [hyf, signVal_false, abs_sub_comm, abs_of_nonneg (by linarith)]
        linarith
    have hdiff_corr : |∑ w, Φ₀ w * signVal (F w) -
          innerSum ψ (fun y => signVal (threshold R' R' y))| ≤ 1 / 25 := by
      have hrew : ∑ w, Φ₀ w * signVal (F w) - innerSum ψ (fun y => signVal (threshold R' R' y)) =
          ∑ y : BitString R', ψ y * ((∑ w, (∏ r : Fin R', signedComponent ω (y r) (w r)) *
            signVal (F w)) - signVal (threshold R' R' y)) := by
        simp only [Φ₀, innerSum_eq_sum, Finset.sum_mul, mul_sub]
        rw [Finset.sum_comm, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun y _ => ?_
        simp_rw [mul_assoc, ← Finset.mul_sum]
      rw [hrew]
      calc |∑ y : BitString R', ψ y * _|
          ≤ ∑ y : BitString R', |ψ y * _| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ y : BitString R', |ψ y| * |_| := Finset.sum_congr rfl fun y _ => abs_mul _ _
        _ ≤ ∑ y : BitString R', |ψ y| * (1 / 25) :=
            Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hslice y) (abs_nonneg _)
        _ = l1Norm ψ * (1 / 25) := by rw [← Finset.sum_mul, l1Norm_eq_sum]
        _ = 1 / 25 := by rw [hψ_l1', one_mul]
    linarith [(abs_le.mp hdiff_corr).1]
  set lam : ℝ := 1 / (4 * (10000 : ℝ) * (d_in : ℝ))
  set γ : ℝ := lam / 3
  have hlam_pos : 0 < lam := by positivity
  have hγ_nn : 0 ≤ γ := by positivity
  have htail : ∀ W : ℕ, W_max < W →
      ∑ w : Fin R' → Fin (T + 1) with mvWeight w = W, |Φ₀ w| ≤ 1 * Real.exp (-γ * (W : ℝ)) := by
    intro W hW
    have hmgf_coord : ∀ b_sign : Bool,
        ∑ t : Fin (T + 1), signedComponent ω b_sign t * Real.exp (lam * (t.1 : ℝ)) ≤
          Real.exp ((4 / 3 : ℝ) * lam) := by
      intro b_sign; cases b_sign
      · rw [signedComponent_pos_sum_eq hS_sub hω_zero (fun t => Real.exp (lam * (t : ℝ)))]
        exact hω_mgf_pos
      · rw [signedComponent_neg_sum_eq hS_sub hω_zero (fun t => Real.exp (lam * (t : ℝ)))]
        exact hω_mgf_neg
    have hmgf_y : ∀ y : BitString R',
        ∑ w : Fin R' → Fin (T + 1),
          (∏ r : Fin R', signedComponent ω (y r) (w r)) * Real.exp (lam * (mvWeight w : ℝ)) ≤
        Real.exp ((4 / 3 : ℝ) * lam * (R' : ℝ)) := by
      intro y
      rw [sum_prod_exp_mvWeight]
      calc ∏ r : Fin R', ∑ t : Fin (T + 1),
              signedComponent ω (y r) t * Real.exp (lam * (t.1 : ℝ))
          ≤ ∏ _r : Fin R', Real.exp ((4 / 3 : ℝ) * lam) :=
            Finset.prod_le_prod₀ (fun r _ => Finset.sum_nonneg fun t _ =>
              mul_nonneg (signedComponent_nonneg _ _ _) (Real.exp_nonneg _))
              (fun r _ => hmgf_coord (y r))
        _ = Real.exp ((4 / 3 : ℝ) * lam * (R' : ℝ)) := by
            rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.exp_nat_mul]
            congr 1; ring
    have hmarkov_y : ∀ y : BitString R',
        ∑ w with mvWeight w = W, ∏ r : Fin R', signedComponent ω (y r) (w r) ≤
          Real.exp (-γ * (W : ℝ)) := by
      intro y
      have hm := mvWeight_markov_tail (W := W) (μ := lam)
        (fun w => ∏ r : Fin R', signedComponent ω (y r) (w r))
        (fun w => Finset.prod_nonneg fun r _ => signedComponent_nonneg _ _ _)
      have h1 := hm.trans (mul_le_mul_of_nonneg_left (hmgf_y y) (Real.exp_nonneg _))
      rw [← Real.exp_add] at h1
      refine h1.trans (Real.exp_le_exp.mpr ?_)
      have h2RW : 2 * (R' : ℝ) ≤ (W : ℝ) := by exact_mod_cast (show 2 * R' ≤ W by omega)
      simp only [γ]; nlinarith
    calc ∑ w with mvWeight w = W, |Φ₀ w|
        ≤ ∑ w with mvWeight w = W, ∑ y : BitString R',
            |ψ y| * ∏ r : Fin R', signedComponent ω (y r) (w r) := by
          refine Finset.sum_le_sum fun w _ => (Finset.abs_sum_le_sum_abs _ _).trans ?_
          refine Finset.sum_le_sum fun y _ => ?_
          rw [abs_mul, abs_of_nonneg (Finset.prod_nonneg fun r _ => signedComponent_nonneg _ _ _)]
      _ = ∑ y : BitString R', |ψ y| *
            ∑ w with mvWeight w = W, ∏ r : Fin R', signedComponent ω (y r) (w r) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun y _ => (Finset.mul_sum _ _ _).symm
      _ ≤ ∑ y : BitString R', |ψ y| * Real.exp (-γ * (W : ℝ)) :=
          Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hmarkov_y y) (abs_nonneg _)
      _ = 1 * Real.exp (-γ * (W : ℝ)) := by rw [← Finset.sum_mul, ← l1Norm_eq_sum, hψ_l1']
  have hD_le_prod : D ≤ 4 * d_out * d_in := by
    have h1 : d_out + 1 ≤ 2 * d_out := by omega
    have h4 : d_in + 2 ≤ 2 * d_in := by
      have : 2 ≤ d_in := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ (q - 12) := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    have h5 : (d_out + 1) * (d_in + 2) ≤ (2 * d_out) * (2 * d_in) := Nat.mul_le_mul h1 h4
    have h6 : (2 * d_out) * (2 * d_in) = 4 * d_out * d_in := by ring
    omega
  have hW_max_ge : 2 ^ (4 * q) ≤ W_max := by
    have h1 : 2 ^ (4 * q) ≤ 2 ^ b := Nat.pow_le_pow_right (by norm_num) h4q_le
    have h2 : 2 ^ (b + 1) = 2 * 2 ^ b := by rw [pow_succ]; ring
    have h3 : 1 ≤ 2 ^ b := Nat.one_le_two_pow
    omega
  have hstep_nat : 3 * D * (240000 * d_in) ≤ W_max := by
    have hpow : d_out * d_in ^ 2 = 2 ^ (4 * q - 32) := by
      simp only [d_out, d_in, ← pow_mul, ← pow_add]; congr 1; omega
    have h2_32 : 2 ^ (4 * q) = 2 ^ 32 * 2 ^ (4 * q - 32) := by
      rw [← pow_add]; congr 1; omega
    have hmul : 3 * D * (240000 * d_in) ≤ 2880000 * (d_out * d_in ^ 2) := by
      have h3D : 3 * D ≤ 12 * d_out * d_in := by
        calc 3 * D ≤ 3 * (4 * d_out * d_in) := Nat.mul_le_mul_left 3 hD_le_prod
          _ = 12 * d_out * d_in := by ring
      calc 3 * D * (240000 * d_in) ≤ (12 * d_out * d_in) * (240000 * d_in) :=
            Nat.mul_le_mul_right _ h3D
        _ = 2880000 * (d_out * d_in ^ 2) := by ring
    rw [hpow] at hmul
    have hcmp : 2880000 ≤ 2 ^ 32 := by norm_num
    have hle := (Nat.mul_le_mul_right (2 ^ (4 * q - 32)) hcmp).trans
      (by omega : 2 ^ 32 * 2 ^ (4 * q - 32) ≤ W_max)
    omega
  have hDW : 2 * D ≤ W_max := by
    have : 2 * D ≤ 3 * D * (240000 * d_in) := by
      have : 1 ≤ 240000 * d_in := by omega
      nlinarith
    omega
  have hstep : 3 * (D : ℝ) / (W_max : ℝ) ≤ γ / 2 := by
    have hWpos : (0 : ℝ) < (W_max : ℝ) := Nat.cast_pos.mpr (by omega)
    have hcast : (3 * (D : ℝ)) * (240000 * (d_in : ℝ)) ≤ (W_max : ℝ) := by
      exact_mod_cast hstep_nat
    have hγeq : γ / 2 = 1 / (240000 * (d_in : ℝ)) := by simp only [γ, lam]; ring
    rw [hγeq, div_le_div_iff₀ hWpos (by positivity)]
    linarith
  obtain ⟨Φ, hΦ_supp, hΦ_phd, hΦ_err⟩ :=
    truncate_frequency_dual hD_pos hDW zero_le_one hγ_nn hstep Φ₀ hΦ₀_phd htail
  have hΦ_err_small : ∑ w, |Φ w - Φ₀ w| ≤ 1 / 100 := by
    have hRT_le : ((R' * T + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (6 * q + 18) := by
      have hT_le : T ≤ 2 ^ (2 * q + 14) := by
        have h1 : d_in ^ 2 ≤ 2 ^ (2 * q) := by
          simp only [d_in, ← pow_mul]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
        have h2 : 10000 ≤ 2 ^ 14 := by norm_num
        calc T = 10000 * d_in ^ 2 := rfl
          _ ≤ 2 ^ 14 * 2 ^ (2 * q) := Nat.mul_le_mul h2 h1
          _ = 2 ^ (2 * q + 14) := by rw [← pow_add, add_comm]
      have hprod : R' * T + 1 ≤ 2 ^ (6 * q + 18) := by
        have hR_lt : R' < 2 ^ (4 * q + 4) := by
          have : 2 ^ b ≤ 2 ^ (4 * q + 4) := Nat.pow_le_pow_right (by norm_num) (by omega)
          have : 1 ≤ 2 ^ b := Nat.one_le_two_pow
          omega
        have hlt : R' * T < 2 ^ (4 * q + 4) * 2 ^ (2 * q + 14) :=
          Nat.mul_lt_mul_of_lt_of_le' hR_lt hT_le (by positivity)
        rw [← pow_add] at hlt
        have heq : 4 * q + 4 + (2 * q + 14) = 6 * q + 18 := by omega
        rw [heq] at hlt
        omega
      exact_mod_cast hprod
    have hexp_ge : ((6 * q + 30 : ℕ) : ℝ) ≤ (γ / 2) * (W_max : ℝ) := by
      have hγeq : γ / 2 = 1 / (240000 * (d_in : ℝ)) := by simp only [γ, lam]; ring
      rw [hγeq, one_div_mul_eq_div, le_div_iff₀ (by positivity)]
      have hnat : (6 * q + 30) * (240000 * d_in) ≤ W_max := by
        have h1 : 6 * q + 30 ≤ 2 ^ (2 * q) := by
          have := nat_le_two_pow q
          have h2q : 2 ^ (2 * q) = 2 ^ q * 2 ^ q := by rw [← pow_add, two_mul]
          have hq32 : 32 ≤ 2 ^ q := by
            calc 32 = 2 ^ 5 := by norm_num
              _ ≤ 2 ^ q := Nat.pow_le_pow_right (by norm_num) (by omega)
          nlinarith
        have h2 : 240000 ≤ 2 ^ 18 := by norm_num
        have h3 : (6 * q + 30) * (240000 * d_in) ≤ 2 ^ (2 * q) * (2 ^ 18 * 2 ^ (q - 12)) :=
          Nat.mul_le_mul h1 (Nat.mul_le_mul_right d_in h2)
        have h4 : 2 ^ (2 * q) * (2 ^ 18 * 2 ^ (q - 12)) = 2 ^ (3 * q + 6) := by
          rw [← pow_add, ← pow_add]; congr 1; omega
        have h5 : 2 ^ (3 * q + 6) ≤ 2 ^ (4 * q) :=
          Nat.pow_le_pow_right (by norm_num) (by omega)
        omega
      exact_mod_cast hnat
    have hexp_neg : Real.exp (-(γ / 2) * (W_max : ℝ)) ≤ ((2 : ℝ) ^ (6 * q + 30))⁻¹ := by
      have h1 : Real.exp ((6 * q + 30 : ℕ) : ℝ) ≤ Real.exp ((γ / 2) * (W_max : ℝ)) :=
        Real.exp_le_exp.mpr hexp_ge
      have h2 := (two_pow_le_exp_nat (6 * q + 30)).trans h1
      rw [show -(γ / 2) * (W_max : ℝ) = -((γ / 2) * (W_max : ℝ)) by ring, Real.exp_neg]
      exact inv_anti₀ (by positivity) h2
    calc ∑ w, |Φ w - Φ₀ w|
        ≤ 2 * 1 * ((R' * T + 1 : ℕ) : ℝ) * Real.exp (-(γ / 2) * (W_max : ℝ)) := hΦ_err
      _ ≤ 2 * 1 * (2 : ℝ) ^ (6 * q + 18) * ((2 : ℝ) ^ (6 * q + 30))⁻¹ :=
          mul_le_mul (mul_le_mul_of_nonneg_left hRT_le (by norm_num)) hexp_neg
            (Real.exp_nonneg _) (by positivity)
      _ = 1 / 2048 := by
          have hsplit : (2 : ℝ) ^ (6 * q + 30) = (2 : ℝ) ^ (6 * q + 18) * (2 : ℝ) ^ 12 := by
            rw [← pow_add]
          rw [hsplit]
          have hne : (2 : ℝ) ^ (6 * q + 18) ≠ 0 := by positivity
          field_simp [hne]; norm_num
      _ ≤ 1 / 100 := by norm_num
  have hD_lt : D < signApproxDegree (1 / 3) (surjFun (2 ^ (b + 1)) b) := by
    by_contra hle; push Not at hle
    obtain ⟨p, hp_deg, hp_err⟩ := exists_mem_lowDegree_signApproxDegree
      (by norm_num : (0 : ℝ) ≤ 1 / 3) (surjFun (2 ^ (b + 1)) b)
    obtain ⟨Q, hQ_deg, hQ_err⟩ :=
      surj_mvPoly_of_lowDegree (T := T) (lowDegree_mono hle hp_deg) hp_err
    have hΦ_l1 : ∑ w, |Φ w| ≤ 101 / 100 := by
      have htri : ∑ w, |Φ w| ≤ ∑ w, |Φ₀ w| + ∑ w, |Φ w - Φ₀ w| := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun w _ => ?_
        have := abs_add_le (Φ₀ w) (Φ w - Φ₀ w)
        simpa [add_sub_cancel] using this
      linarith
    have hΦ_corr : 93 / 100 ≤ ∑ w, Φ w * signVal (F w) := by
      have hdiff : |∑ w, Φ w * signVal (F w) - ∑ w, Φ₀ w * signVal (F w)| ≤ 1 / 100 := by
        have hrew : ∑ w, Φ w * signVal (F w) - ∑ w, Φ₀ w * signVal (F w) =
            ∑ w, (Φ w - Φ₀ w) * signVal (F w) := by
          rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun w _ => by ring
        rw [hrew]
        calc |∑ w, (Φ w - Φ₀ w) * signVal (F w)|
            ≤ ∑ w, |(Φ w - Φ₀ w) * signVal (F w)| := Finset.abs_sum_le_sum_abs _ _
          _ = ∑ w, |Φ w - Φ₀ w| := Finset.sum_congr rfl fun w _ => by simp [abs_mul]
          _ ≤ 1 / 100 := hΦ_err_small
      linarith [(abs_le.mp hdiff).1]
    exact mvDual_contradicts_mvApprox hΦ_supp hΦ_phd hQ_deg hQ_err
      (by linarith : (1 / 3 : ℝ) * ∑ w, |Φ w| < _)
  have hD_ge : (2 : ℝ) ^ (3 * q - 20) ≤ (D : ℝ) := by
    have h1 : 2 ^ (3 * q - 20) ≤ d_out * d_in := by
      simp only [d_out, d_in, ← pow_add]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
    have h2 : d_out * d_in ≤ D := by
      have hmul : d_out * d_in + 1 ≤ (d_out + 1) * (d_in + 2) := by nlinarith
      simp only [D]; omega
    exact_mod_cast h1.trans h2
  have hrpow : ((2 : ℝ) ^ (b + 1)) ^ (3 / 4 : ℝ) ≤ (2 : ℝ) ^ (3 * q + 3) := by
    have hle : ((2 : ℝ) ^ (b + 1)) ≤ (2 : ℝ) ^ (4 * (q + 1)) :=
      pow_le_pow_right₀ (by norm_num) hb_lt
    calc ((2 : ℝ) ^ (b + 1)) ^ (3 / 4 : ℝ)
        ≤ ((2 : ℝ) ^ (4 * (q + 1))) ^ (3 / 4 : ℝ) :=
          Real.rpow_le_rpow (by positivity) hle (by norm_num)
      _ = (2 : ℝ) ^ (((4 * (q + 1) : ℕ) : ℝ) * (3 / 4 : ℝ)) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      _ = (2 : ℝ) ^ ((3 * q + 3 : ℕ) : ℝ) := by congr 1; push_cast; ring
      _ = (2 : ℝ) ^ (3 * q + 3) := Real.rpow_natCast 2 _
  have hscale : (2 : ℝ) ^ (-23 : ℤ) * (2 : ℝ) ^ (3 * q + 3) = (2 : ℝ) ^ (3 * q - 20) := by
    have hsplit : (2 : ℝ) ^ (3 * q + 3) = (2 : ℝ) ^ 23 * (2 : ℝ) ^ (3 * q - 20) := by
      rw [← pow_add]; congr 1; omega
    rw [hsplit, zpow_neg]
    field_simp
  have hD_lt_r : (D : ℝ) ≤ (signApproxDegree (1 / 3) (surjFun (2 ^ (b + 1)) b) : ℝ) := by
    exact_mod_cast hD_lt.le
  calc (2 : ℝ) ^ (-23 : ℤ) * ((2 : ℝ) ^ (b + 1)) ^ (3 / 4 : ℝ)
      ≤ (2 : ℝ) ^ (-23 : ℤ) * (2 : ℝ) ^ (3 * q + 3) :=
        mul_le_mul_of_nonneg_left hrpow (by positivity)
    _ = (2 : ℝ) ^ (3 * q - 20) := hscale
    _ ≤ (D : ℝ) := hD_ge
    _ ≤ (signApproxDegree (1 / 3) (surjFun (2 ^ (b + 1)) b) : ℝ) := hD_lt_r

end PaperLib.QueryComplexity
