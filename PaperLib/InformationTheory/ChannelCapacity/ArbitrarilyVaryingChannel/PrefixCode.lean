module

public import PaperLib.InformationTheory.ChannelCapacity.ArbitrarilyVaryingChannel.Basic
public import PaperLib.InformationTheory.ChannelCapacity.ArbitrarilyVaryingChannel.CodingTools
public import PaperLib.InformationTheory.ChannelCapacity.ArbitrarilyVaryingChannel.Elimination

import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Csiszár–Narayan Deterministic Prefix Code for Non-Symmetrizable AVCs

This module constructs the Csiszár–Narayan (1988) subexponential deterministic prefix code for
non-symmetrizable discrete memoryless arbitrarily varying channels (AVCs), which serves as the
combinatorial key to eliminating shared randomness in Ahlswede's coding theorem.

Specifically, we develop:
1. **Supermartingale concentration on finite product spaces**: a one-sided exponential tail bound
   `pi_snoc_sum_ge_prob_le_supermartingale` for adapted $[0, 1]$-valued observables on i.i.d.
   product distributions `PMF.pi (fun _ : Fin K ↦ μ)`.
2. **Symmetrizability defect and dominance decoder**: the quantitative symmetrizability gap
   `symmDefect W` (strictly positive when `¬ IsSymmetrizable W`), the empirical conditional
   state map `symCompatPMF`, and the Csiszár–Narayan dominance decoder `domDecoder` together with
   its uniqueness contradiction lemma against `symmDefect W`.
3. **Deterministic prefix code theorem**: `exists_prefix_code_of_not_isSymmetrizable`, showing
   that for any non-symmetrizable AVC $W$ and error tolerance $\varepsilon > 0$, there exist
   constants $B_0 \ge 1$ and $K_0 \ge 2$ such that for every $K \ge K_0$, there is a
   deterministic $(m, K)$ block code of block length $m \le B_0 (\lfloor \log_2 K \rfloor + 1)$
   and worst-case average error at most $\varepsilon$.

## Main declarations

- `PaperLib.InformationTheory.symmDefect`, `PaperLib.InformationTheory.symmDefect_def`,
  `PaperLib.InformationTheory.symmDefect_of_subsingleton`: quantitative symmetrizability defect
  of an AVC.
- `PaperLib.InformationTheory.symCompatPMF`, `PaperLib.InformationTheory.symCompatPMF_def`,
  `PaperLib.InformationTheory.symCompatPMF_of_unique`: empirical conditional state distribution
  used in the symmetrizability contradiction.
- `PaperLib.InformationTheory.domDecoder`, `PaperLib.InformationTheory.domDecoder_def`,
  `PaperLib.InformationTheory.domDecoder_one`: Csiszár–Narayan dominance decoder.
- `PaperLib.InformationTheory.exists_prefix_code_of_not_isSymmetrizable`: existence of
  $O(\log K)$-length deterministic prefix codes with worst-case average error at most
  $\varepsilon$ for all $K \ge K_0$ on any non-symmetrizable AVC.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal
open InformationTheory

namespace PaperLib.InformationTheory

/-! ### Supermartingale concentration and Csiszár–Narayan prefix code -/

section CsiszarNarayanPrefix

variable {X Y S : Type*}

private lemma exp_le_one_add_add_sq_of_abs_le_one {x : ℝ} (hx : |x| ≤ 1) :
    Real.exp x ≤ 1 + x + x ^ 2 := by
  have hb := Real.exp_bound hx (by omega : 0 < 2)
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    Nat.factorial_zero, Nat.cast_one, div_one, pow_zero, Nat.factorial_one, pow_one,
    Nat.succ_eq_add_one, Nat.reduceAdd, Nat.factorial_two, Nat.cast_ofNat] at hb
  have h1 := (abs_sub_le_iff.mp hb).1; rw [sq_abs] at h1; nlinarith [sq_nonneg x]

private lemma exp_half_sub_one_le_one_add_half {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    Real.exp (t / 2) ≤ 1 + t := by
  have habs : |t / 2| ≤ 1 := by rw [abs_of_nonneg (by linarith)]; linarith
  nlinarith [exp_le_one_add_add_sq_of_abs_le_one habs]

private lemma ite_indicator_le_single {ι : Type*} [Fintype ι]
    (P : ι → Prop) [DecidablePred P] (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (i₀ : ι) (hi₀ : P i₀) :
    w i₀ ≤ ∑ i : ι, if P i then w i else 0 := by
  simpa [hi₀] using Finset.single_le_sum (f := fun i : ι ↦ if P i then w i else 0)
    (fun i _ ↦ by split_ifs; exacts [hw i, le_rfl]) (Finset.mem_univ i₀)

private lemma exists_of_prob_lt_one {α : Type*} [Fintype α] (μ : PMF α) (P : α → Prop)
    [DecidablePred P] (h : (∑ a : α, if P a then (μ a).toReal else 0) < 1) : ∃ a : α, ¬ P a := by
  by_contra hAll; push Not at hAll
  have heq : (∑ a : α, if P a then (μ a).toReal else 0) = 1 := by
    simp only [hAll, ↓reduceIte, μ.sum_toReal_eq_one]
  linarith

private lemma pi_snoc_sum_ge_prob_le_supermartingale {α : Type*} [Fintype α]
    (μ : PMF α) (K : ℕ) (g : ∀ k : ℕ, (Fin (k + 1) → α) → ℝ)
    (hg0 : ∀ k u, 0 ≤ g k u) (hg1 : ∀ k u, g k u ≤ 1)
    (p : ℝ) (hmean : ∀ (k : ℕ) (v : Fin k → α),
      (∑ u : α, (μ u).toReal * g k (Fin.snoc v u)) ≤ p) (δ : ℝ) :
    (∑ w : Fin K → α,
      if (K : ℝ) * δ ≤ ∑ i : Fin K,
          g i.1 (fun j : Fin (i.1 + 1) ↦ w ⟨j.1, lt_of_lt_of_le j.2 i.2⟩) then
        (PMF.pi (fun _ : Fin K ↦ μ) w).toReal else 0) ≤
      Real.exp (-(K : ℝ) * (δ / 2 - p)) := by
  classical
  have hmgf : ∀ n : ℕ,
      (∑ w : Fin n → α, (PMF.pi (fun _ : Fin n ↦ μ) w).toReal *
        Real.exp ((1 / 2 : ℝ) * ∑ i : Fin n,
          g i.1 (fun j : Fin (i.1 + 1) ↦ w ⟨j.1, lt_of_lt_of_le j.2 i.2⟩))) ≤
        Real.exp ((n : ℝ) * p) := by
    intro n; induction n with
    | zero =>
      simp only [Finset.univ_unique, Finset.sum_singleton, Finset.univ_eq_empty,
        Finset.sum_empty, mul_zero, Real.exp_zero, mul_one, Nat.cast_zero, zero_mul]
      have h1 := (PMF.pi (fun _ : Fin 0 ↦ μ)).sum_toReal_eq_one
      simp only [Finset.univ_unique, Finset.sum_singleton] at h1; exact h1.le
    | succ n ih =>
      let e : (Fin n → α) × α ≃ (Fin (n + 1) → α) := {
        toFun := fun x ↦ Fin.snoc x.1 x.2
        invFun := fun w ↦ (Fin.init w, w (Fin.last n))
        left_inv := fun ⟨v, u⟩ ↦ by ext <;> simp
        right_inv := fun w ↦ Fin.snoc_init_self w }
      have hpi_e : ∀ (v : Fin n → α) (u : α),
          (PMF.pi (fun _ : Fin (n + 1) ↦ μ) (Fin.snoc v u)).toReal =
            (PMF.pi (fun _ : Fin n ↦ μ) v).toReal * (μ u).toReal := fun v u ↦ by
        rw [PMF.pi_apply, PMF.pi_apply, Fin.prod_univ_castSucc]
        simp only [Fin.snoc_castSucc, Fin.snoc_last]; exact ENNReal.toReal_mul
      have hsum_e : ∀ (v : Fin n → α) (u : α),
          (∑ i : Fin (n + 1),
            g i.1 (fun j : Fin (i.1 + 1) ↦
              (Fin.snoc (α := fun _ ↦ α) v u) ⟨j.1, lt_of_lt_of_le j.2 i.2⟩)) =
          (∑ i : Fin n,
            g i.1 (fun j : Fin (i.1 + 1) ↦ v ⟨j.1, lt_of_lt_of_le j.2 i.2⟩)) +
          g n (Fin.snoc v u) := fun v u ↦ by
        rw [Fin.sum_univ_castSucc]; congr 1
        refine Finset.sum_congr rfl fun i _ ↦ ?_; congr 1; funext j
        have hj : (⟨j.1, lt_of_lt_of_le j.2 i.castSucc.2⟩ : Fin (n + 1)) =
            Fin.castSucc ⟨j.1, lt_of_lt_of_le j.2 i.2⟩ := rfl
        rw [hj, Fin.snoc_castSucc]
      have hstep : ∀ v : Fin n → α,
          (∑ u : α, (μ u).toReal * Real.exp ((1 / 2 : ℝ) * g n (Fin.snoc v u))) ≤
            Real.exp p := fun v ↦ by
        calc (∑ u : α, (μ u).toReal * Real.exp ((1 / 2 : ℝ) * g n (Fin.snoc v u)))
            ≤ ∑ u : α, (μ u).toReal * (1 + g n (Fin.snoc v u)) := by
              refine Finset.sum_le_sum fun u _ ↦ mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
              have h1 := exp_half_sub_one_le_one_add_half (hg0 n (Fin.snoc v u))
                (hg1 n (Fin.snoc v u))
              rwa [show (1 / 2 : ℝ) * g n (Fin.snoc v u) = g n (Fin.snoc v u) / 2 by ring]
          _ = 1 + ∑ u : α, (μ u).toReal * g n (Fin.snoc v u) := by
              simp_rw [mul_add, mul_one, Finset.sum_add_distrib, μ.sum_toReal_eq_one]
          _ ≤ 1 + p := by linarith [hmean n v]
          _ ≤ Real.exp p := by linarith [Real.add_one_le_exp p]
      rw [← e.sum_comp, Fintype.sum_prod_type]
      have hrw : (∑ v : Fin n → α, ∑ u : α,
            (PMF.pi (fun _ : Fin (n + 1) ↦ μ) (e (v, u))).toReal *
              Real.exp ((1 / 2 : ℝ) * ∑ i : Fin (n + 1),
                g i.1 (fun j : Fin (i.1 + 1) ↦ e (v, u) ⟨j.1, lt_of_lt_of_le j.2 i.2⟩))) =
          ∑ v : Fin n → α, ((PMF.pi (fun _ : Fin n ↦ μ) v).toReal *
            Real.exp ((1 / 2 : ℝ) * ∑ i : Fin n,
              g i.1 (fun j : Fin (i.1 + 1) ↦ v ⟨j.1, lt_of_lt_of_le j.2 i.2⟩))) *
            (∑ u : α, (μ u).toReal * Real.exp ((1 / 2 : ℝ) * g n (Fin.snoc v u))) := by
        refine Finset.sum_congr rfl fun v _ ↦ ?_; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        change (PMF.pi (fun _ : Fin (n + 1) ↦ μ) (Fin.snoc v u)).toReal *
          Real.exp ((1 / 2 : ℝ) * ∑ i : Fin (n + 1),
            g i.1 (fun j : Fin (i.1 + 1) ↦
              (Fin.snoc (α := fun _ ↦ α) v u) ⟨j.1, lt_of_lt_of_le j.2 i.2⟩)) = _
        rw [hpi_e v u, hsum_e v u, mul_add, Real.exp_add]; ring
      rw [hrw]
      calc (∑ v : Fin n → α, ((PMF.pi (fun _ : Fin n ↦ μ) v).toReal *
              Real.exp ((1 / 2 : ℝ) * ∑ i : Fin n,
                g i.1 (fun j : Fin (i.1 + 1) ↦ v ⟨j.1, lt_of_lt_of_le j.2 i.2⟩))) *
              (∑ u : α, (μ u).toReal * Real.exp ((1 / 2 : ℝ) * g n (Fin.snoc v u))))
          ≤ ∑ v : Fin n → α, ((PMF.pi (fun _ : Fin n ↦ μ) v).toReal *
              Real.exp ((1 / 2 : ℝ) * ∑ i : Fin n,
                g i.1 (fun j : Fin (i.1 + 1) ↦ v ⟨j.1, lt_of_lt_of_le j.2 i.2⟩))) *
              Real.exp p :=
            Finset.sum_le_sum fun v _ ↦ mul_le_mul_of_nonneg_left (hstep v)
              (mul_nonneg ENNReal.toReal_nonneg (Real.exp_pos _).le)
        _ = (∑ v : Fin n → α, (PMF.pi (fun _ : Fin n ↦ μ) v).toReal *
              Real.exp ((1 / 2 : ℝ) * ∑ i : Fin n,
                g i.1 (fun j : Fin (i.1 + 1) ↦ v ⟨j.1, lt_of_lt_of_le j.2 i.2⟩))) *
              Real.exp p := (Finset.sum_mul _ _ _).symm
        _ ≤ Real.exp ((n : ℝ) * p) * Real.exp p :=
            mul_le_mul_of_nonneg_right ih (Real.exp_pos _).le
        _ = Real.exp (((n + 1 : ℕ) : ℝ) * p) := by
            rw [← Real.exp_add]; congr 1; push_cast; ring
  have hmarkov :
      (∑ w : Fin K → α,
        if (K : ℝ) * δ ≤ ∑ i : Fin K,
            g i.1 (fun j : Fin (i.1 + 1) ↦ w ⟨j.1, lt_of_lt_of_le j.2 i.2⟩) then
          (PMF.pi (fun _ : Fin K ↦ μ) w).toReal else 0) *
        Real.exp ((1 / 2 : ℝ) * ((K : ℝ) * δ)) ≤ Real.exp ((K : ℝ) * p) := by
    rw [Finset.sum_mul]; refine (Finset.sum_le_sum fun w _ ↦ ?_).trans (hmgf K)
    split_ifs with hw
    · exact mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hw (by norm_num))) ENNReal.toReal_nonneg
    · rw [zero_mul]; exact mul_nonneg ENNReal.toReal_nonneg (Real.exp_pos _).le
  have hmul := mul_le_mul_of_nonneg_right hmarkov
    (Real.exp_pos (-((1 / 2 : ℝ) * ((K : ℝ) * δ)))).le
  rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one, ← Real.exp_add] at hmul
  exact hmul.trans_eq (congrArg Real.exp (by ring))

private lemma nat_log_two_le_nine_mul_sqrt (K : ℕ) :
    (Nat.log 2 K : ℝ) ≤ 9 * Real.sqrt (K : ℝ) := by
  by_cases hK : K = 0
  · subst hK; simp
  · have hpos : (0 : ℝ) < (K : ℝ) := by positivity
    have hpow : (2 : ℝ) ^ Nat.log 2 K ≤ (K : ℝ) := by exact_mod_cast Nat.pow_log_le_self 2 hK
    have hlog2 : (Nat.log 2 K : ℝ) * Real.log 2 ≤ Real.log (K : ℝ) := by
      have h := Real.log_le_log (by positivity) hpow; rwa [Real.log_pow] at h
    have hsqrt : Real.log (K : ℝ) ≤ 2 * Real.sqrt (K : ℝ) := by
      have h1 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hpos)
      have h2 : Real.log (K : ℝ) = 2 * Real.log (Real.sqrt (K : ℝ)) := by
        rw [Real.log_sqrt hpos.le]; ring
      linarith
    have hlog2_lb : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hnn : (0 : ℝ) ≤ (Nat.log 2 K : ℝ) := Nat.cast_nonneg _
    nlinarith

private lemma nat_mul_log_two_le_of_sq_le {R K : ℕ} (h : (9 * R) ^ 2 ≤ K) :
    R * Nat.log 2 K ≤ K := by
  have hR_le : (9 * (R : ℝ)) ≤ Real.sqrt (K : ℝ) := by
    rw [Real.le_sqrt (by positivity) (by positivity)]; exact_mod_cast h
  have hlog := nat_log_two_le_nine_mul_sqrt K
  have hprod : (R : ℝ) * (Nat.log 2 K : ℝ) ≤ (K : ℝ) := by
    have hR_nn : (0 : ℝ) ≤ (R : ℝ) := Nat.cast_nonneg R
    have h1 : (R : ℝ) * (Nat.log 2 K : ℝ) ≤ (9 * (R : ℝ)) * Real.sqrt (K : ℝ) := by
      nlinarith [hR_nn, Real.sqrt_nonneg (K : ℝ)]
    have h2 : (9 * (R : ℝ)) * Real.sqrt (K : ℝ) ≤ Real.sqrt (K : ℝ) * Real.sqrt (K : ℝ) :=
      mul_le_mul_of_nonneg_right hR_le (Real.sqrt_nonneg _)
    rw [Real.mul_self_sqrt (Nat.cast_nonneg K)] at h2; exact h1.trans h2
  exact_mod_cast hprod

/-- Quantitative **symmetrizability defect** of an AVC `W`: the infimum over all stochastic maps
`U : X → PMF S` of the $\ell^1$ symmetrizability discrepancy
$\sum_{x, x', y} \bigl|\sum_s W(y \mid x, s) U(s \mid x') -
\sum_s W(y \mid x', s) U(s \mid x)\bigr|$.
It is strictly positive whenever `¬ IsSymmetrizable W`. -/
def symmDefect [Fintype X] [Fintype Y] [Fintype S] (W : AVC X Y S) : ℝ :=
  sInf (Set.range fun U : X → PMF S ↦
    ∑ x : X, ∑ x' : X, ∑ y : Y,
      |(∑ s : S, (W x s y).toReal * (U x' s).toReal) -
        ∑ s : S, (W x' s y).toReal * (U x s).toReal|)

/-- Definitional unfolding of `symmDefect`. -/
lemma symmDefect_def [Fintype X] [Fintype Y] [Fintype S] (W : AVC X Y S) :
    symmDefect W =
      sInf (Set.range fun U : X → PMF S ↦
        ∑ x : X, ∑ x' : X, ∑ y : Y,
          |(∑ s : S, (W x s y).toReal * (U x' s).toReal) -
            ∑ s : S, (W x' s y).toReal * (U x s).toReal|) := by rfl

/-- On a subsingleton input alphabet `X`, `symmDefect W = 0`. -/
@[simp, grind =]
theorem symmDefect_of_subsingleton [Fintype X] [Subsingleton X] [Fintype Y] [Fintype S]
    [Nonempty S] (W : AVC X Y S) : symmDefect W = 0 := by
  have hval : ∀ U : X → PMF S,
      (∑ x : X, ∑ x' : X, ∑ y : Y,
        |(∑ s : S, (W x s y).toReal * (U x' s).toReal) -
          ∑ s : S, (W x' s y).toReal * (U x s).toReal|) = 0 := fun U ↦
    Finset.sum_eq_zero fun x _ ↦ Finset.sum_eq_zero fun x' _ ↦
      Finset.sum_eq_zero fun y _ ↦ by rw [Subsingleton.elim x x', sub_self, abs_zero]
  rw [symmDefect_def]; simp only [hval, Set.range_const, csInf_singleton]

private lemma continuous_sum_univ {α ι : Type*} [TopologicalSpace α] [Fintype ι]
    {f : ι → α → ℝ} (hf : ∀ i, Continuous (f i)) :
    Continuous (fun a ↦ ∑ i : ι, f i a) := by
  classical
  have h : ∀ s : Finset ι, Continuous (fun a ↦ ∑ i ∈ s, f i a) := fun s ↦
    Finset.induction_on s continuous_const fun i s hi ih ↦ by
      have hadd : Continuous (fun a ↦ f i a + ∑ j ∈ s, f j a) := (hf i).add ih
      simpa only [Finset.sum_insert hi] using hadd
  exact h Finset.univ

private lemma symmDefect_pos_of_not_isSymmetrizable [Fintype X] [Fintype Y] [Fintype S]
    [Nonempty S] {W : AVC X Y S} (hnsym : ¬ IsSymmetrizable W) :
    0 < symmDefect W := by
  let KS : Set (X → S → ℝ) := {u | ∀ x : X, (∀ s : S, 0 ≤ u x s) ∧ ∑ s : S, u x s = 1}
  have hKS_ne : KS.Nonempty :=
    ⟨fun _ s ↦ (PMF.uniformFintype S s).toReal,
      fun _ ↦ ⟨fun _ ↦ ENNReal.toReal_nonneg, (PMF.uniformFintype S).sum_toReal_eq_one⟩⟩
  have hKS_comp : IsCompact KS := by
    have hclosed : IsClosed KS := by
      have heq : KS = (⋂ x : X, ⋂ s : S, {u : X → S → ℝ | 0 ≤ u x s}) ∩
          (⋂ x : X, {u : X → S → ℝ | ∑ s : S, u x s = 1}) := by
        ext u; simp only [KS, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
        exact ⟨fun h ↦ ⟨fun x s ↦ (h x).1 s, fun x ↦ (h x).2⟩, fun ⟨h1, h2⟩ x ↦ ⟨h1 x, h2 x⟩⟩
      have hcoord : ∀ (x : X) (s : S), Continuous (fun u : X → S → ℝ ↦ u x s) := fun x s ↦
        (continuous_apply s).comp (continuous_apply x)
      rw [heq]
      refine (isClosed_iInter fun x ↦ isClosed_iInter fun s ↦
        isClosed_le continuous_const (hcoord x s)).inter
        (isClosed_iInter fun x ↦ isClosed_eq (continuous_sum_univ fun s ↦ hcoord x s)
          continuous_const)
    have hsub : KS ⊆ Set.Icc (0 : X → S → ℝ) (fun _ _ ↦ 1) := fun u hu ↦
      ⟨fun x s ↦ (hu x).1 s, fun x s ↦
        (Finset.single_le_sum (fun s' _ ↦ (hu x).1 s') (Finset.mem_univ s)).trans_eq (hu x).2⟩
    exact isCompact_Icc.of_isClosed_subset hclosed hsub
  let F : (X → S → ℝ) → ℝ := fun u ↦
    ∑ x : X, ∑ x' : X, ∑ y : Y,
      |(∑ s : S, (W x s y).toReal * u x' s) - ∑ s : S, (W x' s y).toReal * u x s|
  have hcoord : ∀ (x : X) (s : S), Continuous (fun u : X → S → ℝ ↦ u x s) := fun x s ↦
    (continuous_apply s).comp (continuous_apply x)
  have hF_cont : Continuous F :=
    continuous_sum_univ fun x ↦ continuous_sum_univ fun x' ↦
      continuous_sum_univ fun y ↦ Continuous.abs (Continuous.sub
        (continuous_sum_univ fun s ↦ continuous_const.mul (hcoord x' s))
        (continuous_sum_univ fun s ↦ continuous_const.mul (hcoord x s)))
  obtain ⟨uStar, huStar, huStar_min⟩ := hKS_comp.exists_isMinOn hKS_ne hF_cont.continuousOn
  let UStar : X → PMF S := fun x ↦ PMF.ofFintype (fun s ↦ ENNReal.ofReal (uStar x s)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun s _ ↦ (huStar x).1 s), (huStar x).2,
      ENNReal.ofReal_one])
  have hUStar_eq : ∀ x s, (UStar x s).toReal = uStar x s := fun x s ↦ by
    simp [UStar, ENNReal.toReal_ofReal ((huStar x).1 s)]
  have hpos : 0 < F uStar := by
    have hnn : 0 ≤ F uStar := Finset.sum_nonneg fun _ _ ↦
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    refine lt_of_le_of_ne hnn (Ne.symm fun h0 ↦ hnsym (isSymmetrizable_iff.mpr ⟨UStar, ?_⟩))
    rw [mem_symmetrizerSet_iff]
    intro x x' y
    have hsum0 : (∑ x'' : X, ∑ y' : Y,
        |(∑ s : S, (W x s y').toReal * uStar x'' s) -
          ∑ s : S, (W x'' s y').toReal * uStar x s|) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
        Finset.sum_nonneg fun _ _ ↦ abs_nonneg _).mp h0 x (Finset.mem_univ x)
    have hsum1 : (∑ y' : Y,
        |(∑ s : S, (W x s y').toReal * uStar x' s) -
          ∑ s : S, (W x' s y').toReal * uStar x s|) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦
        Finset.sum_nonneg fun _ _ ↦ abs_nonneg _).mp hsum0 x' (Finset.mem_univ x')
    have habs0 : |(∑ s : S, (W x s y).toReal * uStar x' s) -
        ∑ s : S, (W x' s y).toReal * uStar x s| = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ abs_nonneg _).mp hsum1 y (Finset.mem_univ y)
    simp_rw [hUStar_eq]
    exact sub_eq_zero.mp (abs_eq_zero.mp habs0)
  rw [symmDefect_def]
  refine hpos.trans_le (le_csInf (Set.range_nonempty _) ?_)
  rintro _ ⟨U, rfl⟩
  exact huStar_min (fun x ↦ ⟨fun _ ↦ ENNReal.toReal_nonneg, (U x).sum_toReal_eq_one⟩)

/-- Empirical symmetrizer compatibility distribution: given a joint empirical type
$P \in \mathrm{PMF}(X \times X \times S)$, `symCompatPMF P x' s` is the conditional empirical
state distribution $P(S = s \mid X_2 = x')$ when $P(X_2 = x') > 0$, and uniform on `S`
otherwise. -/
def symCompatPMF [Fintype X] [Fintype S] [Nonempty S]
    (P : PMF (X × X × S)) (x' : X) : PMF S :=
  let m : ℝ≥0∞ := ∑ a : X, ∑ s : S, P (a, x', s)
  if hm : m = 0 then PMF.uniformFintype S
  else PMF.ofFintype (fun s ↦ (∑ a : X, P (a, x', s)) / m) (by
    have hm_ne_top : m ≠ ∞ := ENNReal.sum_ne_top.mpr fun a _ ↦
      ENNReal.sum_ne_top.mpr fun s _ ↦ P.apply_ne_top _
    have hsum : (∑ s : S, (∑ a : X, P (a, x', s)) / m) = m⁻¹ * m := by
      simp_rw [ENNReal.div_eq_inv_mul, ← Finset.mul_sum]
      rw [Finset.sum_comm]
    rw [hsum]; exact ENNReal.inv_mul_cancel hm hm_ne_top)

/-- Definitional unfolding of `symCompatPMF`. -/
lemma symCompatPMF_def [Fintype X] [Fintype S] [Nonempty S]
    (P : PMF (X × X × S)) (x' : X) :
    symCompatPMF P x' =
      let m : ℝ≥0∞ := ∑ a : X, ∑ s : S, P (a, x', s)
      if hm : m = 0 then PMF.uniformFintype S
      else PMF.ofFintype (fun s ↦ (∑ a : X, P (a, x', s)) / m) (by
        have hm_ne_top : m ≠ ∞ := ENNReal.sum_ne_top.mpr fun a _ ↦
          ENNReal.sum_ne_top.mpr fun s _ ↦ P.apply_ne_top _
        have hsum : (∑ s : S, (∑ a : X, P (a, x', s)) / m) = m⁻¹ * m := by
          simp_rw [ENNReal.div_eq_inv_mul, ← Finset.mul_sum]
          rw [Finset.sum_comm]
        rw [hsum]; exact ENNReal.inv_mul_cancel hm hm_ne_top) := by rfl

/-- On a unique state alphabet `S`, `symCompatPMF P x' = PMF.pure default`. -/
@[simp, grind =]
theorem symCompatPMF_of_unique [Fintype X] [Fintype S] [Unique S]
    (P : PMF (X × X × S)) (x' : X) :
    symCompatPMF P x' = PMF.pure default := by
  ext s; rw [Subsingleton.elim s default, PMF.pure_apply_self]
  have hsum := (symCompatPMF P x').tsum_coe
  rwa [tsum_fintype, Fintype.sum_unique] at hsum

private lemma toReal_symCompatPMF_mul_marginal [Fintype X] [Fintype S] [Nonempty S]
    (P : PMF (X × X × S)) (x' : X) (s : S) :
    (∑ a : X, ∑ s' : S, (P (a, x', s')).toReal) * (symCompatPMF P x' s).toReal =
      ∑ a : X, (P (a, x', s)).toReal := by
  let m : ℝ≥0∞ := ∑ a : X, ∑ s' : S, P (a, x', s')
  have hm_ne_top : m ≠ ∞ := ENNReal.sum_ne_top.mpr fun a _ ↦
    ENNReal.sum_ne_top.mpr fun s' _ ↦ P.apply_ne_top _
  have hm_toReal : m.toReal = ∑ a : X, ∑ s' : S, (P (a, x', s')).toReal := by
    rw [ENNReal.toReal_sum fun a _ ↦ ENNReal.sum_ne_top.mpr fun s' _ ↦ P.apply_ne_top _]
    exact Finset.sum_congr rfl fun a _ ↦ ENNReal.toReal_sum fun s' _ ↦ P.apply_ne_top _
  have hnum_toReal : (∑ a : X, P (a, x', s)).toReal = ∑ a : X, (P (a, x', s)).toReal :=
    ENNReal.toReal_sum fun a _ ↦ P.apply_ne_top _
  rw [symCompatPMF_def]; dsimp only
  split_ifs with hm
  · have hm0 : (∑ a : X, ∑ s' : S, (P (a, x', s')).toReal) = 0 := by
      rw [← hm_toReal]; change (∑ a : X, ∑ s' : S, P (a, x', s')).toReal = 0; rw [hm]; simp
    have hterm0 : ∀ a : X, (P (a, x', s)).toReal = 0 := fun a ↦ by
      have h1 : (∑ s' : S, (P (a, x', s')).toReal) = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦
          Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg).mp hm0 a (Finset.mem_univ a)
      exact (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ ENNReal.toReal_nonneg).mp h1 s
        (Finset.mem_univ s)
    rw [hm0, zero_mul, Finset.sum_eq_zero fun a _ ↦ hterm0 a]
  · have hm_pos : m.toReal ≠ 0 := ENNReal.toReal_ne_zero.mpr ⟨hm, hm_ne_top⟩
    rw [PMF.ofFintype_apply, ENNReal.toReal_div, ← hm_toReal, hnum_toReal,
      mul_div_cancel₀ _ hm_pos]

/-- **Csiszár–Narayan dominance decoder**: given an AVC `W`, codebook `enc : Fin M → (Fin m → X)`,
and tolerance `η > 0`, `domDecoder W hM enc η y` declares message `i : Fin M` valid if there exists
a state sequence `s : Fin m → S` such that:
1. the joint empirical distribution of `(enc i, s, y)` is within `η` (in `ℓ^∞`) of
   `empiricalType (enc i, s) × W`; and
2. for every competing message `j ≠ i` that is itself compatible with some `s' : Fin m → S`,
   the empirical `X × X × S × Y` distribution of `(enc i, enc j, s, y)` is within `η` of
   `P_{enc i, enc j, s} × W` and the empirical `X × X × S` distribution of `(enc i, enc j, s)` is
   within `η` of the uniform-first-marginal product `U_X × P_{enc j, s}`.
If a unique message `i` satisfies this dominance condition, `domDecoder` outputs `i`; otherwise
it outputs `⟨0, hM⟩`. -/
def domDecoder {m M : ℕ} [NeZero m] [Fintype X] [Fintype Y] [Fintype S]
    [DecidableEq X] [DecidableEq Y] [DecidableEq S]
    (W : AVC X Y S) (hM : 0 < M) (enc : Fin M → (Fin m → X)) (η : ℝ)
    (y : Fin m → Y) : Fin M :=
  let compat : Fin M → (Fin m → S) → Prop := fun i s ↦
    ∀ (a : X) (s₀ : S) (b : Y),
      |(empiricalType (fun t : Fin m ↦ (enc i t, s t, y t)) (a, s₀, b)).toReal -
        (empiricalType (fun t : Fin m ↦ (enc i t, s t)) (a, s₀)).toReal *
          (W a s₀ b).toReal| ≤ η
  let valid : Fin M → Prop := fun i ↦
    ∃ s : Fin m → S, compat i s ∧ ∀ j : Fin M, j ≠ i → (∃ s', compat j s') →
      (∀ (a a' : X) (s₀ : S),
        |(empiricalType (fun t : Fin m ↦ (enc i t, enc j t, s t)) (a, a', s₀)).toReal -
          (1 / (Fintype.card X : ℝ)) *
            (empiricalType (fun t : Fin m ↦ (enc j t, s t)) (a', s₀)).toReal| ≤ η) ∧
      (∀ (a a' : X) (s₀ : S) (b : Y),
        |(empiricalType (fun t : Fin m ↦ (enc i t, enc j t, s t, y t)) (a, a', s₀, b)).toReal -
          (empiricalType (fun t : Fin m ↦ (enc i t, enc j t, s t)) (a, a', s₀)).toReal *
            (W a s₀ b).toReal| ≤ η)
  let _ := Classical.propDecidable
  if h : ∃! i : Fin M, valid i then Classical.choose h else ⟨0, hM⟩

/-- Definitional unfolding of `domDecoder`. -/
lemma domDecoder_def {m M : ℕ} [NeZero m] [Fintype X] [Fintype Y] [Fintype S]
    [DecidableEq X] [DecidableEq Y] [DecidableEq S]
    (W : AVC X Y S) (hM : 0 < M) (enc : Fin M → (Fin m → X)) (η : ℝ)
    (y : Fin m → Y) :
    domDecoder W hM enc η y =
      let compat : Fin M → (Fin m → S) → Prop := fun i s ↦
        ∀ (a : X) (s₀ : S) (b : Y),
          |(empiricalType (fun t : Fin m ↦ (enc i t, s t, y t)) (a, s₀, b)).toReal -
            (empiricalType (fun t : Fin m ↦ (enc i t, s t)) (a, s₀)).toReal *
              (W a s₀ b).toReal| ≤ η
      let valid : Fin M → Prop := fun i ↦
        ∃ s : Fin m → S, compat i s ∧ ∀ j : Fin M, j ≠ i → (∃ s', compat j s') →
          (∀ (a a' : X) (s₀ : S),
            |(empiricalType (fun t : Fin m ↦ (enc i t, enc j t, s t)) (a, a', s₀)).toReal -
              (1 / (Fintype.card X : ℝ)) *
                (empiricalType (fun t : Fin m ↦ (enc j t, s t)) (a', s₀)).toReal| ≤ η) ∧
          (∀ (a a' : X) (s₀ : S) (b : Y),
            |(empiricalType (fun t : Fin m ↦ (enc i t, enc j t, s t, y t)) (a, a', s₀, b)).toReal -
              (empiricalType (fun t : Fin m ↦ (enc i t, enc j t, s t)) (a, a', s₀)).toReal *
                (W a s₀ b).toReal| ≤ η)
      let _ := Classical.propDecidable
      if h : ∃! i : Fin M, valid i then Classical.choose h else ⟨0, hM⟩ := by rfl

/-- For a single-message codebook (`M = 1`), `domDecoder` always returns `0`. -/
@[simp, grind =]
theorem domDecoder_one {m : ℕ} [NeZero m] [Fintype X] [Fintype Y] [Fintype S]
    [DecidableEq X] [DecidableEq Y] [DecidableEq S]
    (W : AVC X Y S) (enc : Fin 1 → (Fin m → X)) (η : ℝ) (y : Fin m → Y) :
    domDecoder W Nat.one_pos enc η y = 0 :=
  Fin.eq_zero _

private lemma empiricalType_proj_sum {m : ℕ} [NeZero m] {α β : Type*}
    [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (u : Fin m → α) (v : Fin m → β) (a : α) :
    (∑ b : β, (empiricalType (fun t : Fin m ↦ (u t, v t)) (a, b)).toReal) =
      (empiricalType u a).toReal := by
  simp_rw [toReal_empiricalType_apply, ← Finset.sum_div]
  congr 1; norm_cast
  simp_rw [empiricalCount_def, Finset.card_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  by_cases hu : u t = a
  · rw [Finset.sum_eq_single (v t)]
    · simp [hu]
    · intro b _ hb; simp [hb.symm]
    · intro h; exact False.elim (h (Finset.mem_univ _))
  · simp [hu]

private lemma approx_channel_sum_of_prod_close {m : ℕ} [NeZero m]
    [Fintype X] [Fintype Y] [Fintype S] [Nonempty X] [Nonempty S]
    [DecidableEq X] [DecidableEq Y] [DecidableEq S]
    (W : AVC X Y S) (u v : Fin m → X) (s : Fin m → S) (y : Fin m → Y) {η : ℝ}
    (hprod : ∀ (a a' : X) (s₀ : S),
      |(empiricalType (fun t : Fin m ↦ (u t, v t, s t)) (a, a', s₀)).toReal -
        (1 / (Fintype.card X : ℝ)) *
          (empiricalType (fun t : Fin m ↦ (v t, s t)) (a', s₀)).toReal| ≤ η)
    (hchan : ∀ (a a' : X) (s₀ : S) (b : Y),
      |(empiricalType (fun t : Fin m ↦ (u t, v t, s t, y t)) (a, a', s₀, b)).toReal -
        (empiricalType (fun t : Fin m ↦ (u t, v t, s t)) (a, a', s₀)).toReal *
          (W a s₀ b).toReal| ≤ η)
    (hv_unif : ∀ a' : X, |(empiricalType v a').toReal - 1 / (Fintype.card X : ℝ)| ≤
      (Fintype.card X : ℝ) * (Fintype.card S : ℝ) * η) (a a' : X) (b : Y) :
    |(empiricalType (fun t : Fin m ↦ (u t, v t, y t)) (a, a', b)).toReal -
      (1 / (Fintype.card X : ℝ)) * (1 / (Fintype.card X : ℝ)) *
        ∑ s₀ : S, (W a s₀ b).toReal *
          (symCompatPMF (empiricalType (fun t : Fin m ↦ (u t, v t, s t))) a' s₀).toReal| ≤
      (2 + (Fintype.card S : ℝ)) * (Fintype.card S : ℝ) * η := by
  let P : PMF (X × X × S) := empiricalType (fun t : Fin m ↦ (u t, v t, s t))
  let Q : X → PMF S := symCompatPMF P
  let dX : ℝ := Fintype.card X
  let dS : ℝ := Fintype.card S
  have hdX_pos : 0 < dX := by positivity
  have hQ_close : ∀ s₀ : S,
      |(P (a, a', s₀)).toReal - (1 / dX) * (1 / dX) * (Q a' s₀).toReal| ≤
        (1 + dS) * η := fun s₀ ↦ by
    have hm1 : ∀ s₁ : S, (∑ x : X, (P (x, a', s₁)).toReal) =
        (empiricalType (fun t : Fin m ↦ (v t, s t)) (a', s₁)).toReal := fun s₁ ↦ by
      have h := empiricalType_proj_sum (fun t : Fin m ↦ (v t, s t)) u (a', s₁)
      rw [← h]; refine Finset.sum_congr rfl fun x _ ↦ ?_
      dsimp only [P]; rw [toReal_empiricalType_apply, toReal_empiricalType_apply]
      congr 1; norm_cast; rw [empiricalCount_def, empiricalCount_def]
      congr 1; ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq]; tauto
    have hmarg : (∑ x : X, ∑ s₁ : S, (P (x, a', s₁)).toReal) = (empiricalType v a').toReal := by
      rw [Finset.sum_comm]; simp_rw [hm1]; exact empiricalType_proj_sum v s a'
    have hmul_eq := toReal_symCompatPMF_mul_marginal P a' s₀
    rw [hm1 s₀, hmarg] at hmul_eq
    have hsub : (P (a, a', s₀)).toReal - (1 / dX) * (1 / dX) * (Q a' s₀).toReal =
        ((P (a, a', s₀)).toReal -
          (1 / dX) * (empiricalType (fun t : Fin m ↦ (v t, s t)) (a', s₀)).toReal) +
        (1 / dX) * (((empiricalType v a').toReal - 1 / dX) * (Q a' s₀).toReal) := by
      rw [← hmul_eq]; ring
    have hQ_le1 : (Q a' s₀).toReal ≤ 1 := by
      have h := Finset.single_le_sum (f := fun s₁ : S ↦ (Q a' s₁).toReal)
        (fun _ _ ↦ ENNReal.toReal_nonneg) (Finset.mem_univ s₀)
      rwa [(Q a').sum_toReal_eq_one] at h
    have hpart2 : |(1 / dX) * (((empiricalType v a').toReal - 1 / dX) * (Q a' s₀).toReal)| ≤
        dS * η := by
      rw [abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / dX),
        abs_of_nonneg ENNReal.toReal_nonneg, ← mul_assoc]
      have h1 : (1 / dX) * |(empiricalType v a').toReal - 1 / dX| ≤ dS * η := by
        have hmul := mul_le_mul_of_nonneg_left (hv_unif a') (by positivity : (0 : ℝ) ≤ 1 / dX)
        exact hmul.trans_eq (by dsimp [dX, dS]; field_simp [hdX_pos.ne'])
      exact (mul_le_of_le_one_right (by positivity) hQ_le1).trans h1
    rw [hsub]
    linarith [abs_add_le
      ((P (a, a', s₀)).toReal -
        (1 / dX) * (empiricalType (fun t : Fin m ↦ (v t, s t)) (a', s₀)).toReal)
      ((1 / dX) * (((empiricalType v a').toReal - 1 / dX) * (Q a' s₀).toReal)),
      hprod a a' s₀, hpart2]
  have hsum_y : (empiricalType (fun t : Fin m ↦ (u t, v t, y t)) (a, a', b)).toReal =
      ∑ s₀ : S, (empiricalType (fun t : Fin m ↦ (u t, v t, s t, y t)) (a, a', s₀, b)).toReal := by
    have h := empiricalType_proj_sum (fun t : Fin m ↦ (u t, v t, y t)) s (a, a', b)
    rw [← h]; refine Finset.sum_congr rfl fun s₀ _ ↦ ?_
    rw [toReal_empiricalType_apply, toReal_empiricalType_apply]
    congr 1; norm_cast; rw [empiricalCount_def, empiricalCount_def]
    congr 1; ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq]; tauto
  rw [hsum_y, Finset.mul_sum, ← Finset.sum_sub_distrib]
  have hterm : ∀ s₀ : S,
      |(empiricalType (fun t : Fin m ↦ (u t, v t, s t, y t)) (a, a', s₀, b)).toReal -
        (1 / dX) * (1 / dX) * ((W a s₀ b).toReal * (Q a' s₀).toReal)| ≤
        (2 + dS) * η := fun s₀ ↦ by
    have hsplit :
        (empiricalType (fun t : Fin m ↦ (u t, v t, s t, y t)) (a, a', s₀, b)).toReal -
          (1 / dX) * (1 / dX) * ((W a s₀ b).toReal * (Q a' s₀).toReal) =
        ((empiricalType (fun t : Fin m ↦ (u t, v t, s t, y t)) (a, a', s₀, b)).toReal -
          (P (a, a', s₀)).toReal * (W a s₀ b).toReal) +
        ((P (a, a', s₀)).toReal - (1 / dX) * (1 / dX) * (Q a' s₀).toReal) * (W a s₀ b).toReal := by
      ring
    have hW_le1 : (W a s₀ b).toReal ≤ 1 := by
      have h := Finset.single_le_sum (f := fun b' : Y ↦ (W a s₀ b').toReal)
        (fun _ _ ↦ ENNReal.toReal_nonneg) (Finset.mem_univ b)
      rwa [(W a s₀).sum_toReal_eq_one] at h
    rw [hsplit]
    have h2 : |((P (a, a', s₀)).toReal - (1 / dX) * (1 / dX) * (Q a' s₀).toReal) *
        (W a s₀ b).toReal| ≤ (1 + dS) * η := by
      rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
      nlinarith [hQ_close s₀, hW_le1, ENNReal.toReal_nonneg (a := W a s₀ b),
        abs_nonneg ((P (a, a', s₀)).toReal - (1 / dX) * (1 / dX) * (Q a' s₀).toReal)]
    linarith [abs_add_le
      ((empiricalType (fun t : Fin m ↦ (u t, v t, s t, y t)) (a, a', s₀, b)).toReal -
        (P (a, a', s₀)).toReal * (W a s₀ b).toReal)
      (((P (a, a', s₀)).toReal - (1 / dX) * (1 / dX) * (Q a' s₀).toReal) * (W a s₀ b).toReal),
      hchan a a' s₀ b, h2]
  calc |∑ s₀ : S, ((empiricalType (fun t : Fin m ↦ (u t, v t, s t, y t)) (a, a', s₀, b)).toReal -
        (1 / dX) * (1 / dX) * ((W a s₀ b).toReal * (Q a' s₀).toReal))|
      ≤ ∑ s₀ : S, |(empiricalType (fun t : Fin m ↦ (u t, v t, s t, y t)) (a, a', s₀, b)).toReal -
          (1 / dX) * (1 / dX) * ((W a s₀ b).toReal * (Q a' s₀).toReal)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _s₀ : S, (2 + dS) * η := Finset.sum_le_sum fun s₀ _ ↦ hterm s₀
    _ = (2 + dS) * dS * η := by simp [dS]; ring

private lemma empiricalType_unif_of_prod_close {m : ℕ} [NeZero m]
    [Fintype X] [Fintype S] [DecidableEq X] [DecidableEq S]
    (u v : Fin m → X) (s : Fin m → S) {η : ℝ}
    (hprod : ∀ (a a' : X) (s₀ : S),
      |(empiricalType (fun t : Fin m ↦ (u t, v t, s t)) (a, a', s₀)).toReal -
        (1 / (Fintype.card X : ℝ)) *
          (empiricalType (fun t : Fin m ↦ (v t, s t)) (a', s₀)).toReal| ≤ η) (a : X) :
    |(empiricalType u a).toReal - 1 / (Fintype.card X : ℝ)| ≤
      (Fintype.card X : ℝ) * (Fintype.card S : ℝ) * η := by
  have hsum_u : (∑ a' : X, ∑ s₀ : S,
      (empiricalType (fun t : Fin m ↦ (u t, v t, s t)) (a, a', s₀)).toReal) =
      (empiricalType u a).toReal := by
    have h := empiricalType_proj_sum u (fun t : Fin m ↦ (v t, s t)) a
    rw [← h, Fintype.sum_prod_type]
  have hsum_vs : (∑ a' : X, ∑ s₀ : S,
      (empiricalType (fun t : Fin m ↦ (v t, s t)) (a', s₀)).toReal) = 1 := by
    have h := (empiricalType (fun t : Fin m ↦ (v t, s t))).sum_toReal_eq_one
    rwa [Fintype.sum_prod_type] at h
  have hlin : (empiricalType u a).toReal - 1 / (Fintype.card X : ℝ) =
      ∑ a' : X, ∑ s₀ : S,
        ((empiricalType (fun t : Fin m ↦ (u t, v t, s t)) (a, a', s₀)).toReal -
          (1 / (Fintype.card X : ℝ)) *
            (empiricalType (fun t : Fin m ↦ (v t, s t)) (a', s₀)).toReal) := by
    simp_rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hsum_u, hsum_vs, mul_one]
  rw [hlin]
  calc |∑ a' : X, ∑ s₀ : S,
        ((empiricalType (fun t : Fin m ↦ (u t, v t, s t)) (a, a', s₀)).toReal -
          (1 / (Fintype.card X : ℝ)) *
            (empiricalType (fun t : Fin m ↦ (v t, s t)) (a', s₀)).toReal)|
      ≤ ∑ a' : X, ∑ s₀ : S,
          |(empiricalType (fun t : Fin m ↦ (u t, v t, s t)) (a, a', s₀)).toReal -
            (1 / (Fintype.card X : ℝ)) *
              (empiricalType (fun t : Fin m ↦ (v t, s t)) (a', s₀)).toReal| :=
        (Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun _ _ ↦ Finset.abs_sum_le_sum_abs _ _)
    _ ≤ ∑ _a' : X, ∑ _s₀ : S, η :=
        Finset.sum_le_sum fun a' _ ↦ Finset.sum_le_sum fun s₀ _ ↦ hprod a a' s₀
    _ = (Fintype.card X : ℝ) * (Fintype.card S : ℝ) * η := by simp; ring

private lemma domDecoder_unique_of_not_isSymmetrizable {m M : ℕ} [NeZero m]
    [Fintype X] [Fintype Y] [Fintype S] [Nonempty X] [Nonempty S]
    [DecidableEq X] [DecidableEq Y] [DecidableEq S]
    {W : AVC X Y S} {enc : Fin M → (Fin m → X)} {y : Fin m → Y} {η : ℝ}
    (hη_small : 2 * (Fintype.card X : ℝ) ^ 4 * (Fintype.card Y : ℝ) *
      (2 + (Fintype.card S : ℝ)) * (Fintype.card S : ℝ) * η < symmDefect W)
    {i j : Fin M}
    (hi_s : ∃ s : Fin m → S,
      (∀ (a a' : X) (s₀ : S),
        |(empiricalType (fun t : Fin m ↦ (enc i t, enc j t, s t)) (a, a', s₀)).toReal -
          (1 / (Fintype.card X : ℝ)) *
            (empiricalType (fun t : Fin m ↦ (enc j t, s t)) (a', s₀)).toReal| ≤ η) ∧
      (∀ (a a' : X) (s₀ : S) (b : Y),
        |(empiricalType (fun t : Fin m ↦ (enc i t, enc j t, s t, y t)) (a, a', s₀, b)).toReal -
          (empiricalType (fun t : Fin m ↦ (enc i t, enc j t, s t)) (a, a', s₀)).toReal *
            (W a s₀ b).toReal| ≤ η))
    (hj_s : ∃ s' : Fin m → S,
      (∀ (a' a : X) (s₀ : S),
        |(empiricalType (fun t : Fin m ↦ (enc j t, enc i t, s' t)) (a', a, s₀)).toReal -
          (1 / (Fintype.card X : ℝ)) *
            (empiricalType (fun t : Fin m ↦ (enc i t, s' t)) (a, s₀)).toReal| ≤ η) ∧
      (∀ (a' a : X) (s₀ : S) (b : Y),
        |(empiricalType (fun t : Fin m ↦ (enc j t, enc i t, s' t, y t)) (a', a, s₀, b)).toReal -
          (empiricalType (fun t : Fin m ↦ (enc j t, enc i t, s' t)) (a', a, s₀)).toReal *
            (W a' s₀ b).toReal| ≤ η)) :
    False := by
  obtain ⟨s, hi_prod, hi_chan⟩ := hi_s
  obtain ⟨s', hj_prod, hj_chan⟩ := hj_s
  let dX : ℝ := Fintype.card X
  let dY : ℝ := Fintype.card Y
  let dS : ℝ := Fintype.card S
  have hdX_pos : 0 < dX := by positivity
  let Q1 : X → PMF S := symCompatPMF (empiricalType (fun t : Fin m ↦ (enc i t, enc j t, s t)))
  let Q2 : X → PMF S := symCompatPMF (empiricalType (fun t : Fin m ↦ (enc j t, enc i t, s' t)))
  let half : ℝ≥0 := 1 / 2
  have hhalf : half + half = 1 := by dsimp [half]; norm_num
  let U : X → PMF S := fun x ↦ (Q1 x).mix hhalf (Q2 x)
  have hU_toReal : ∀ x s₀, (U x s₀).toReal = ((Q1 x s₀).toReal + (Q2 x s₀).toReal) / 2 :=
    fun x s₀ ↦ by
      change (↑half * Q1 x s₀ + ↑half * Q2 x s₀).toReal = _
      rw [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.coe_ne_top (PMF.apply_ne_top _ _))
        (ENNReal.mul_ne_top ENNReal.coe_ne_top (PMF.apply_ne_top _ _)),
        ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.coe_toReal]
      dsimp [half]; norm_num; ring
  have hi_unif := empiricalType_unif_of_prod_close (enc i) (enc j) s hi_prod
  have hj_unif := empiricalType_unif_of_prod_close (enc j) (enc i) s' hj_prod
  have h1 := approx_channel_sum_of_prod_close W (enc i) (enc j) s y hi_prod hi_chan hj_unif
  have h2 := approx_channel_sum_of_prod_close W (enc j) (enc i) s' y hj_prod hj_chan hi_unif
  have hdiff : ∀ (a a' : X) (b : Y),
      |(∑ s₀ : S, (W a s₀ b).toReal * (Q1 a' s₀).toReal) -
        ∑ s₀ : S, (W a' s₀ b).toReal * (Q2 a s₀).toReal| ≤
        2 * dX ^ 2 * (2 + dS) * dS * η := fun a a' b ↦ by
    have hswap : (empiricalType (fun t : Fin m ↦ (enc i t, enc j t, y t)) (a, a', b)).toReal =
        (empiricalType (fun t : Fin m ↦ (enc j t, enc i t, y t)) (a', a, b)).toReal := by
      rw [toReal_empiricalType_apply, toReal_empiricalType_apply]
      congr 1; norm_cast; rw [empiricalCount_def, empiricalCount_def]
      congr 1; ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq]; tauto
    have h1' : |(empiricalType (fun t : Fin m ↦ (enc i t, enc j t, y t)) (a, a', b)).toReal -
        (1 / dX) * (1 / dX) * ∑ s₀ : S, (W a s₀ b).toReal * (Q1 a' s₀).toReal| ≤
        (2 + dS) * dS * η := h1 a a' b
    have h2' : |(empiricalType (fun t : Fin m ↦ (enc i t, enc j t, y t)) (a, a', b)).toReal -
        (1 / dX) * (1 / dX) * ∑ s₀ : S, (W a' s₀ b).toReal * (Q2 a s₀).toReal| ≤
        (2 + dS) * dS * η := by rw [hswap]; exact h2 a' a b
    have htri := abs_sub_le
      ((1 / dX) * (1 / dX) * ∑ s₀ : S, (W a s₀ b).toReal * (Q1 a' s₀).toReal)
      (empiricalType (fun t : Fin m ↦ (enc i t, enc j t, y t)) (a, a', b)).toReal
      ((1 / dX) * (1 / dX) * ∑ s₀ : S, (W a' s₀ b).toReal * (Q2 a s₀).toReal)
    rw [abs_sub_comm _ (empiricalType (fun t : Fin m ↦ (enc i t, enc j t, y t)) (a, a', b)).toReal]
      at htri
    have hle : |(1 / dX) * (1 / dX) *
        ((∑ s₀ : S, (W a s₀ b).toReal * (Q1 a' s₀).toReal) -
          ∑ s₀ : S, (W a' s₀ b).toReal * (Q2 a s₀).toReal)| ≤ 2 * (2 + dS) * dS * η := by
      rw [mul_sub]; linarith
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (1 / dX) * (1 / dX))] at hle
    have hmul := mul_le_mul_of_nonneg_left hle (by positivity : (0 : ℝ) ≤ dX ^ 2)
    have hlhs : dX ^ 2 * ((1 / dX) * (1 / dX) *
        |(∑ s₀ : S, (W a s₀ b).toReal * (Q1 a' s₀).toReal) -
          ∑ s₀ : S, (W a' s₀ b).toReal * (Q2 a s₀).toReal|) =
        |(∑ s₀ : S, (W a s₀ b).toReal * (Q1 a' s₀).toReal) -
          ∑ s₀ : S, (W a' s₀ b).toReal * (Q2 a s₀).toReal| := by
      field_simp [hdX_pos.ne']
    linarith [hmul, hlhs]
  have hU_term : ∀ (a a' : X) (b : Y),
      |(∑ s₀ : S, (W a s₀ b).toReal * (U a' s₀).toReal) -
        ∑ s₀ : S, (W a' s₀ b).toReal * (U a s₀).toReal| ≤
        2 * dX ^ 2 * (2 + dS) * dS * η := fun a a' b ↦ by
    set A := (∑ s₀ : S, (W a s₀ b).toReal * (Q1 a' s₀).toReal) -
      ∑ s₀ : S, (W a' s₀ b).toReal * (Q2 a s₀).toReal
    set B := (∑ s₀ : S, (W a' s₀ b).toReal * (Q1 a s₀).toReal) -
      ∑ s₀ : S, (W a s₀ b).toReal * (Q2 a' s₀).toReal
    have heq : (∑ s₀ : S, (W a s₀ b).toReal * (U a' s₀).toReal) -
        ∑ s₀ : S, (W a' s₀ b).toReal * (U a s₀).toReal = (A - B) / 2 := by
      have h1u : (∑ s₀ : S, (W a s₀ b).toReal * (U a' s₀).toReal) =
          ((∑ s₀ : S, (W a s₀ b).toReal * (Q1 a' s₀).toReal) +
            ∑ s₀ : S, (W a s₀ b).toReal * (Q2 a' s₀).toReal) / 2 := by
        rw [← Finset.sum_add_distrib, Finset.sum_div]
        exact Finset.sum_congr rfl fun s₀ _ ↦ by rw [hU_toReal]; ring
      have h2u : (∑ s₀ : S, (W a' s₀ b).toReal * (U a s₀).toReal) =
          ((∑ s₀ : S, (W a' s₀ b).toReal * (Q1 a s₀).toReal) +
            ∑ s₀ : S, (W a' s₀ b).toReal * (Q2 a s₀).toReal) / 2 := by
        rw [← Finset.sum_add_distrib, Finset.sum_div]
        exact Finset.sum_congr rfl fun s₀ _ ↦ by rw [hU_toReal]; ring
      rw [h1u, h2u]; dsimp [A, B]; ring
    rw [heq, abs_div, show |(2 : ℝ)| = 2 by norm_num]
    linarith [abs_sub A B, hdiff a a' b, hdiff a' a b]
  have hdef_le : symmDefect W ≤ ∑ a : X, ∑ a' : X, ∑ b : Y,
      |(∑ s₀ : S, (W a s₀ b).toReal * (U a' s₀).toReal) -
        ∑ s₀ : S, (W a' s₀ b).toReal * (U a s₀).toReal| := by
    rw [symmDefect_def]
    refine csInf_le ⟨0, ?_⟩ ⟨U, rfl⟩
    rintro _ ⟨U', rfl⟩
    exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
      Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hsum_le : (∑ a : X, ∑ a' : X, ∑ b : Y,
      |(∑ s₀ : S, (W a s₀ b).toReal * (U a' s₀).toReal) -
        ∑ s₀ : S, (W a' s₀ b).toReal * (U a s₀).toReal|) ≤
      2 * dX ^ 4 * dY * (2 + dS) * dS * η := by
    calc (∑ a : X, ∑ a' : X, ∑ b : Y,
          |(∑ s₀ : S, (W a s₀ b).toReal * (U a' s₀).toReal) -
            ∑ s₀ : S, (W a' s₀ b).toReal * (U a s₀).toReal|)
        ≤ ∑ _a : X, ∑ _a' : X, ∑ _b : Y, (2 * dX ^ 2 * (2 + dS) * dS * η) :=
          Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun a' _ ↦
            Finset.sum_le_sum fun b _ ↦ hU_term a a' b
      _ = 2 * dX ^ 4 * dY * (2 + dS) * dS * η := by
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; dsimp [dX, dY]; ring
  have hlt : 2 * dX ^ 4 * dY * (2 + dS) * dS * η < symmDefect W := hη_small
  linarith

private lemma prob_emp_count_deviates_le {m : ℕ} [NeZero m] {α β : Type*}
    [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (μ : Fin m → PMF β) (u : Fin m → α) (p : α → β → ℝ)
    (hp : ∀ (t : Fin m) (b : β), (μ t b).toReal = p (u t) b)
    {η : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1)
    [DecidablePred fun w : Fin m → β ↦
      ∃ (a : α) (b : β),
        η < |(empiricalType (fun t : Fin m ↦ (u t, w t)) (a, b)).toReal -
          (empiricalType u a).toReal * p a b|] :
    (∑ w : Fin m → β,
      if ∃ (a : α) (b : β),
          η < |(empiricalType (fun t : Fin m ↦ (u t, w t)) (a, b)).toReal -
            (empiricalType u a).toReal * p a b| then
        (PMF.pi μ w).toReal else 0) ≤
      2 * (Fintype.card (α × β) : ℝ) * Real.exp (-(m : ℝ) * (η ^ 2 / 4)) := by
  classical
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (NeZero.pos m)
  have hsingle : ∀ z : α × β,
      (∑ w : Fin m → β,
        if η < |(empiricalType (fun t : Fin m ↦ (u t, w t)) z).toReal -
            (empiricalType u z.1).toReal * p z.1 z.2| then
          (PMF.pi μ w).toReal else 0) ≤ 2 * Real.exp (-(m : ℝ) * (η ^ 2 / 4)) := by
    rintro ⟨a, b⟩
    let f : Fin m → β → ℝ := fun t b' ↦ if u t = a ∧ b' = b then 1 else 0
    have hh := pi_sum_abs_sub_prob_le_hoeffding μ f
      (fun _ _ ↦ by dsimp [f]; split_ifs <;> norm_num)
      (fun _ _ ↦ by dsimp [f]; split_ifs <;> norm_num) hη0.le hη1
    rw [show -(m : ℝ) * η ^ 2 / 4 = -(m : ℝ) * (η ^ 2 / 4) by ring] at hh
    refine (Finset.sum_le_sum fun w _ ↦ ?_).trans hh
    have hcnt : (∑ t : Fin m, f t (w t)) =
        (empiricalCount (fun t : Fin m ↦ (u t, w t)) (a, b) : ℝ) := by
      rw [empiricalCount_def, Finset.card_filter]
      simp only [f, Finset.sum_boole, Prod.mk.injEq]; norm_cast
    have hexp : (∑ t : Fin m, ∑ b' : β, (μ t b').toReal * f t b') =
        (empiricalCount u a : ℝ) * p a b := by
      have hterm : ∀ t : Fin m, (∑ b' : β, (μ t b').toReal * f t b') =
          if u t = a then p a b else 0 := fun t ↦ by
        by_cases hu : u t = a
        · simp only [hu, ↓reduceIte]
          rw [Finset.sum_eq_single b]
          · simp [f, hu, hp t b]
          · intro b' _ hb'; simp [f, hb']
          · intro h; exact False.elim (h (Finset.mem_univ _))
        · simp only [hu, ↓reduceIte]
          exact Finset.sum_eq_zero fun b' _ ↦ by simp [f, hu]
      simp_rw [hterm, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
        nsmul_eq_mul]
      rw [empiricalCount_def]
    rw [hcnt, hexp]
    split_ifs with h1 h2 h2
    · exact le_rfl
    · have hscale : (m : ℝ) *
          |(empiricalType (fun t : Fin m ↦ (u t, w t)) (a, b)).toReal -
            (empiricalType u a).toReal * p a b| =
          |(empiricalCount (fun t : Fin m ↦ (u t, w t)) (a, b) : ℝ) -
            (empiricalCount u a : ℝ) * p a b| := by
        rw [← abs_of_pos hm_pos, ← abs_mul, mul_sub, toReal_empiricalType_apply,
          toReal_empiricalType_apply, mul_div_cancel₀ _ hm_pos.ne',
          ← mul_assoc, mul_div_cancel₀ _ hm_pos.ne']
      exact False.elim (h2 (hscale ▸ mul_lt_mul_of_pos_left h1 hm_pos))
    · exact ENNReal.toReal_nonneg
    · exact le_rfl
  calc (∑ w : Fin m → β,
        if ∃ (a : α) (b : β),
            η < |(empiricalType (fun t : Fin m ↦ (u t, w t)) (a, b)).toReal -
              (empiricalType u a).toReal * p a b| then
          (PMF.pi μ w).toReal else 0)
      ≤ ∑ z : α × β, ∑ w : Fin m → β,
          if η < |(empiricalType (fun t : Fin m ↦ (u t, w t)) z).toReal -
              (empiricalType u z.1).toReal * p z.1 z.2| then
            (PMF.pi μ w).toReal else 0 := by
        rw [Finset.sum_comm]
        refine Finset.sum_le_sum fun w _ ↦ ?_
        split_ifs with hex
        · obtain ⟨a, b, hlt⟩ := hex
          exact ite_indicator_le_single _ (fun _ ↦ (PMF.pi μ w).toReal)
            (fun _ ↦ ENNReal.toReal_nonneg) (a, b) hlt
        · exact Finset.sum_nonneg fun _ _ ↦ by
            split_ifs; exacts [ENNReal.toReal_nonneg, le_rfl]
    _ ≤ ∑ _z : α × β, (2 * Real.exp (-(m : ℝ) * (η ^ 2 / 4))) :=
        Finset.sum_le_sum fun z _ ↦ hsingle z
    _ = 2 * (Fintype.card (α × β) : ℝ) * Real.exp (-(m : ℝ) * (η ^ 2 / 4)) := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

private lemma sum_ite_le_of_iff {α : Type*} [Fintype α] {P Q : α → Prop}
    [DecidablePred P] [DecidablePred Q] {f : α → ℝ} (h : ∀ a, P a ↔ Q a) :
    (∑ a : α, if P a then f a else 0) ≤ ∑ a : α, if Q a then f a else 0 :=
  Finset.sum_le_sum fun a _ ↦ by simp only [h a, le_rfl]

private lemma prob_avc_emp_deviates_le {m : ℕ} [NeZero m] [Fintype X] [Fintype Y] [Fintype S]
    [DecidableEq X] [DecidableEq Y] [DecidableEq S]
    (W : AVC X Y S) (u v : Fin m → X) (s : Fin m → S) {η : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1)
    [DecidablePred fun y : Fin m → Y ↦
      ∃ (a a' : X) (s₀ : S) (b : Y),
        η < |(empiricalType (fun t : Fin m ↦ (u t, v t, s t, y t)) (a, a', s₀, b)).toReal -
          (empiricalType (fun t : Fin m ↦ (u t, v t, s t)) (a, a', s₀)).toReal *
            (W a s₀ b).toReal|] :
    (∑ y : Fin m → Y,
      if ∃ (a a' : X) (s₀ : S) (b : Y),
          η < |(empiricalType (fun t : Fin m ↦ (u t, v t, s t, y t)) (a, a', s₀, b)).toReal -
            (empiricalType (fun t : Fin m ↦ (u t, v t, s t)) (a, a', s₀)).toReal *
              (W a s₀ b).toReal| then
        (avcExtend m W u s y).toReal else 0) ≤
      2 * (Fintype.card (X × X × S × Y) : ℝ) * Real.exp (-(m : ℝ) * (η ^ 2 / 4)) := by
  classical
  have h := prob_emp_count_deviates_le (μ := fun t ↦ W (u t) (s t))
    (u := fun t : Fin m ↦ (u t, v t, s t))
    (p := fun z b ↦ (W z.1 z.2.2 b).toReal) (fun _ _ ↦ rfl) hη0 hη1
  rw [show Fintype.card ((X × X × S) × Y) = Fintype.card (X × X × S × Y) by
    simp [Fintype.card_prod]; ring] at h
  simp_rw [avcExtend_apply]; refine (sum_ite_le_of_iff fun y ↦ ?_).trans h
  have heq : ∀ (a a' : X) (s₀ : S) (b : Y),
      (empiricalType (fun t : Fin m ↦ (u t, v t, s t, y t)) (a, a', s₀, b)).toReal =
      (empiricalType (fun t : Fin m ↦ ((u t, v t, s t), y t)) ((a, a', s₀), b)).toReal :=
    fun a a' s₀ b ↦ by
      rw [toReal_empiricalType_apply, toReal_empiricalType_apply]; congr 1; norm_cast
      rw [empiricalCount_def, empiricalCount_def]; congr 1; ext t
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq]; tauto
  exact ⟨fun ⟨a, a', s₀, b, hlt⟩ ↦ ⟨(a, a', s₀), b, heq a a' s₀ b ▸ hlt⟩,
    fun ⟨⟨a, a', s₀⟩, b, hlt⟩ ↦ ⟨a, a', s₀, b, (heq a a' s₀ b).symm ▸ hlt⟩⟩

private lemma prob_unif_prod_deviates_le {m : ℕ} [NeZero m] [Fintype X] [Fintype S]
    [Nonempty X] [DecidableEq X] [DecidableEq S]
    (v : Fin m → X) (s : Fin m → S) {η : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1)
    [DecidablePred fun u : Fin m → X ↦
      ∃ (a a' : X) (s₀ : S),
        η < |(empiricalType (fun t : Fin m ↦ (u t, v t, s t)) (a, a', s₀)).toReal -
          (1 / (Fintype.card X : ℝ)) *
            (empiricalType (fun t : Fin m ↦ (v t, s t)) (a', s₀)).toReal|] :
    (∑ u : Fin m → X,
      if ∃ (a a' : X) (s₀ : S),
          η < |(empiricalType (fun t : Fin m ↦ (u t, v t, s t)) (a, a', s₀)).toReal -
            (1 / (Fintype.card X : ℝ)) *
              (empiricalType (fun t : Fin m ↦ (v t, s t)) (a', s₀)).toReal| then
        (PMF.pi (fun _ : Fin m ↦ PMF.uniformFintype X) u).toReal else 0) ≤
      2 * (Fintype.card (X × X × S) : ℝ) * Real.exp (-(m : ℝ) * (η ^ 2 / 4)) := by
  classical
  have hunif : ∀ a : X, (PMF.uniformFintype X a).toReal = 1 / (Fintype.card X : ℝ) := fun a ↦ by
    rw [PMF.uniformFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast, one_div]
  have h := prob_emp_count_deviates_le (μ := fun _ : Fin m ↦ PMF.uniformFintype X)
    (u := fun t : Fin m ↦ (v t, s t))
    (p := fun _ _ ↦ 1 / (Fintype.card X : ℝ)) (fun _ a ↦ hunif a) hη0 hη1
  rw [show Fintype.card ((X × S) × X) = Fintype.card (X × X × S) by
    simp [Fintype.card_prod]; ring] at h
  refine (sum_ite_le_of_iff fun u ↦ ?_).trans h
  have heq : ∀ (a a' : X) (s₀ : S),
      (empiricalType (fun t : Fin m ↦ (u t, v t, s t)) (a, a', s₀)).toReal =
      (empiricalType (fun t : Fin m ↦ ((v t, s t), u t)) ((a', s₀), a)).toReal :=
    fun a a' s₀ ↦ by
      rw [toReal_empiricalType_apply, toReal_empiricalType_apply]; congr 1; norm_cast
      rw [empiricalCount_def, empiricalCount_def]; congr 1; ext t
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq]; tauto
  exact ⟨fun ⟨a, a', s₀, hlt⟩ ↦ ⟨(a', s₀), a, by rwa [← heq a a' s₀, mul_comm]⟩,
    fun ⟨⟨a', s₀⟩, a, hlt⟩ ↦ ⟨a, a', s₀, by rwa [heq a a' s₀, mul_comm]⟩⟩

private lemma prob_avc_emp_triple_deviates_le {m : ℕ} [NeZero m]
    [Fintype X] [Fintype Y] [Fintype S] [DecidableEq X] [DecidableEq Y] [DecidableEq S]
    (W : AVC X Y S) (u : Fin m → X) (s : Fin m → S) {η : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1)
    [DecidablePred fun y : Fin m → Y ↦
      ∃ (a : X) (s₀ : S) (b : Y),
        η < |(empiricalType (fun t : Fin m ↦ (u t, s t, y t)) (a, s₀, b)).toReal -
          (empiricalType (fun t : Fin m ↦ (u t, s t)) (a, s₀)).toReal * (W a s₀ b).toReal|] :
    (∑ y : Fin m → Y,
      if ∃ (a : X) (s₀ : S) (b : Y),
          η < |(empiricalType (fun t : Fin m ↦ (u t, s t, y t)) (a, s₀, b)).toReal -
            (empiricalType (fun t : Fin m ↦ (u t, s t)) (a, s₀)).toReal * (W a s₀ b).toReal| then
        (avcExtend m W u s y).toReal else 0) ≤
      2 * (Fintype.card (X × S × Y) : ℝ) * Real.exp (-(m : ℝ) * (η ^ 2 / 4)) := by
  classical
  have h := prob_emp_count_deviates_le (μ := fun t ↦ W (u t) (s t))
    (u := fun t : Fin m ↦ (u t, s t))
    (p := fun z b ↦ (W z.1 z.2 b).toReal) (fun _ _ ↦ rfl) hη0 hη1
  rw [show Fintype.card ((X × S) × Y) = Fintype.card (X × S × Y) by
    simp [Fintype.card_prod]; ring] at h
  simp_rw [avcExtend_apply]; refine (sum_ite_le_of_iff fun y ↦ ?_).trans h
  have heq : ∀ (a : X) (s₀ : S) (b : Y),
      (empiricalType (fun t : Fin m ↦ (u t, s t, y t)) (a, s₀, b)).toReal =
      (empiricalType (fun t : Fin m ↦ ((u t, s t), y t)) ((a, s₀), b)).toReal :=
    fun a s₀ b ↦ by
      rw [toReal_empiricalType_apply, toReal_empiricalType_apply]; congr 1; norm_cast
      rw [empiricalCount_def, empiricalCount_def]; congr 1; ext t
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq]; tauto
  exact ⟨fun ⟨a, s₀, b, hlt⟩ ↦ ⟨(a, s₀), b, heq a s₀ b ▸ hlt⟩,
    fun ⟨⟨a, s₀⟩, b, hlt⟩ ↦ ⟨a, s₀, b, (heq a s₀ b).symm ▸ hlt⟩⟩

private lemma exists_good_prefix_codebook {m K : ℕ} [NeZero m]
    [Fintype X] [Fintype S] [Nonempty X] [Nonempty S] [DecidableEq X] [DecidableEq S]
    {η δ : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1)
    (hexp : (Fintype.card S : ℝ) ^ m *
      (2 * Real.exp (-(K : ℝ) * (δ / 4 -
        2 * (Fintype.card (X × X × S) : ℝ) * (K : ℝ) * Real.exp (-(m : ℝ) * (η ^ 2 / 4))))) < 1) :
    ∃ enc : Fin K → (Fin m → X),
      ∀ s : Fin m → S,
        ((Finset.univ.filter fun i : Fin K ↦
          ∃ j : Fin K, j ≠ i ∧ ∃ (a a' : X) (s₀ : S),
            η < |(empiricalType (fun t : Fin m ↦ (enc i t, enc j t, s t)) (a, a', s₀)).toReal -
              (1 / (Fintype.card X : ℝ)) *
                (empiricalType (fun t : Fin m ↦ (enc j t, s t)) (a', s₀)).toReal|).card
          : ℝ) ≤ (K : ℝ) * δ := by
  classical
  let dX : ℝ := Fintype.card X
  let c : ℝ := η ^ 2 / 4
  let A₀ : ℝ := 2 * (Fintype.card (X × X × S) : ℝ)
  let μX : PMF (Fin m → X) := PMF.pi (fun _ : Fin m ↦ PMF.uniformFintype X)
  let μC : PMF (Fin K → (Fin m → X)) := PMF.pi (fun _ : Fin K ↦ μX)
  let badPair : (Fin m → S) → (Fin m → X) → (Fin m → X) → Prop := fun s u v ↦
    ∃ (a a' : X) (s₀ : S),
      η < |(empiricalType (fun t : Fin m ↦ (u t, v t, s t)) (a, a', s₀)).toReal -
        (1 / dX) * (empiricalType (fun t : Fin m ↦ (v t, s t)) (a', s₀)).toReal|
  have hbad_prob : ∀ (s : Fin m → S) (v : Fin m → X),
      (∑ u : Fin m → X, if badPair s u v then (μX u).toReal else 0) ≤
        A₀ * Real.exp (-(m : ℝ) * c) := fun s v ↦ prob_unif_prod_deviates_le v s hη0 hη1
  have hfwd_s : ∀ s : Fin m → S,
      (∑ enc : Fin K → (Fin m → X),
        if (K : ℝ) * (δ / 2) ≤ ∑ i : Fin K,
            if (∃ j : Fin i.1, badPair s (enc i) (enc ⟨j.1, lt_trans j.2 i.2⟩)) then (1 : ℝ)
            else 0 then
          (μC enc).toReal else 0) ≤ Real.exp (-(K : ℝ) * (δ / 4 - A₀ * (K : ℝ) *
            Real.exp (-(m : ℝ) * c))) := fun s ↦ by
    let G : ∀ k : ℕ, (Fin (k + 1) → (Fin m → X)) → ℝ := fun k u ↦
      if ∃ j : Fin k, badPair s (u (Fin.last k)) (u j.castSucc) then 1 else 0
    have hmean : ∀ (k : ℕ) (v : Fin k → (Fin m → X)),
        (∑ u : Fin m → X, (μX u).toReal * G k (Fin.snoc v u)) ≤
          if k < K then A₀ * (K : ℝ) * Real.exp (-(m : ℝ) * c) else 1 := fun k v ↦ by
      split_ifs with hk
      · have hle : (∑ u : Fin m → X, (μX u).toReal * G k (Fin.snoc v u)) ≤
            ∑ j : Fin k, ∑ u : Fin m → X, if badPair s u (v j) then (μX u).toReal else 0 := by
          rw [Finset.sum_comm]
          refine Finset.sum_le_sum fun u _ ↦ ?_
          dsimp only [G]; simp only [Fin.snoc_last, Fin.snoc_castSucc]
          split_ifs with hex
          · obtain ⟨j₀, hj₀⟩ := hex; rw [mul_one]
            exact ite_indicator_le_single (ι := Fin k) (fun j : Fin k ↦ badPair s u (v j))
              (fun _ ↦ (μX u).toReal) (fun _ ↦ ENNReal.toReal_nonneg) j₀ hj₀
          · rw [mul_zero]; exact Finset.sum_nonneg fun _ _ ↦ by
              split_ifs; exacts [ENNReal.toReal_nonneg, le_rfl]
        calc (∑ u : Fin m → X, (μX u).toReal * G k (Fin.snoc v u))
            ≤ ∑ j : Fin k, (A₀ * Real.exp (-(m : ℝ) * c)) :=
              hle.trans (Finset.sum_le_sum fun j _ ↦ hbad_prob s (v j))
          _ = (k : ℝ) * (A₀ * Real.exp (-(m : ℝ) * c)) := by
              simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          _ ≤ (K : ℝ) * (A₀ * Real.exp (-(m : ℝ) * c)) :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast hk.le) (by positivity)
          _ = A₀ * (K : ℝ) * Real.exp (-(m : ℝ) * c) := by ring
      · calc (∑ u : Fin m → X, (μX u).toReal * G k (Fin.snoc v u))
            ≤ ∑ u : Fin m → X, (μX u).toReal * 1 :=
              Finset.sum_le_sum fun u _ ↦ mul_le_mul_of_nonneg_left
                (by dsimp [G]; split_ifs <;> norm_num) ENNReal.toReal_nonneg
          _ = 1 := by simp [μX.sum_toReal_eq_one]
    let G' : ∀ k : ℕ, (Fin (k + 1) → (Fin m → X)) → ℝ := fun k u ↦
      if k < K then G k u else 0
    have hsup := pi_snoc_sum_ge_prob_le_supermartingale μX K G'
      (fun k u ↦ by dsimp [G', G]; split_ifs <;> norm_num)
      (fun k u ↦ by dsimp [G', G]; split_ifs <;> norm_num)
      (A₀ * (K : ℝ) * Real.exp (-(m : ℝ) * c))
      (fun k v ↦ by
        by_cases hk : k < K
        · have hm := hmean k v; simp only [hk, ↓reduceIte] at hm
          simpa only [G', hk, ↓reduceIte] using hm
        · simp only [G', hk, ↓reduceIte, mul_zero, Finset.sum_const_zero]; positivity)
      (δ / 2)
    refine (Finset.sum_le_sum fun enc _ ↦ ?_).trans
      (hsup.trans_eq (congrArg Real.exp (by ring)))
    have heq_sum : (∑ i : Fin K,
          G' i.1 (fun j : Fin (i.1 + 1) ↦ enc ⟨j.1, lt_of_lt_of_le j.2 i.2⟩)) =
        ∑ i : Fin K,
          if (∃ j : Fin i.1, badPair s (enc i) (enc ⟨j.1, lt_trans j.2 i.2⟩)) then (1 : ℝ)
          else 0 := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [G', i.2, ↓reduceIte, G, Fin.last, Fin.castSucc, Fin.val_castAdd, Fin.eta]
    rw [heq_sum]
  have hbwd_s : ∀ s : Fin m → S,
      (∑ enc : Fin K → (Fin m → X),
        if (K : ℝ) * (δ / 2) ≤ ∑ i : Fin K,
            if (∃ j : Fin K, i.1 < j.1 ∧ badPair s (enc i) (enc j)) then (1 : ℝ) else 0 then
          (μC enc).toReal else 0) ≤ Real.exp (-(K : ℝ) * (δ / 4 - A₀ * (K : ℝ) *
            Real.exp (-(m : ℝ) * c))) := fun s ↦ by
    let rev : (Fin K → (Fin m → X)) ≃ (Fin K → (Fin m → X)) := {
      toFun := fun enc i ↦ enc (Fin.rev i)
      invFun := fun enc i ↦ enc (Fin.rev i)
      left_inv := fun enc ↦ funext fun i ↦ by simp
      right_inv := fun enc ↦ funext fun i ↦ by simp }
    have hrev_pi : ∀ enc : Fin K → (Fin m → X), (μC (rev enc)).toReal = (μC enc).toReal :=
      fun enc ↦ by
        rw [PMF.pi_apply, PMF.pi_apply, ENNReal.toReal_prod, ENNReal.toReal_prod]
        exact Fintype.prod_equiv Fin.revPerm _ _ (fun _ ↦ rfl)
    rw [← Equiv.sum_comp rev]
    refine (Finset.sum_le_sum fun enc _ ↦ ?_).trans (hfwd_s s)
    rw [hrev_pi enc]
    have hsum_eq : (∑ i : Fin K,
          if (∃ j : Fin K, i.1 < j.1 ∧ badPair s (rev enc i) (rev enc j)) then (1 : ℝ)
          else 0) =
        ∑ i : Fin K,
          if (∃ j : Fin i.1, badPair s (enc i) (enc ⟨j.1, lt_trans j.2 i.2⟩)) then (1 : ℝ)
          else 0 := by
      rw [← Equiv.sum_comp Fin.revPerm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hcond : (∃ j : Fin K, (Fin.rev i).1 < j.1 ∧
          badPair s (rev enc (Fin.rev i)) (rev enc j)) ↔
          ∃ j : Fin i.1, badPair s (enc i) (enc ⟨j.1, lt_trans j.2 i.2⟩) := by
        constructor
        · rintro ⟨j, hj, hbp⟩
          have hlt : (Fin.rev j).1 < i.1 := by simp only [Fin.val_rev] at hj ⊢; omega
          refine ⟨⟨(Fin.rev j).1, hlt⟩, ?_⟩
          have h1 : rev enc (Fin.rev i) = enc i := by dsimp [rev]; simp
          have h2 : rev enc j = enc ⟨(Fin.rev j).1, lt_trans hlt i.2⟩ := by dsimp [rev]; rfl
          rwa [h1, h2] at hbp
        · rintro ⟨j, hbp⟩
          let j' : Fin K := Fin.rev ⟨j.1, lt_trans j.2 i.2⟩
          refine ⟨j', ?_, ?_⟩
          · dsimp only [j']; simp only [Fin.val_rev]; omega
          · have h1 : rev enc (Fin.rev i) = enc i := by dsimp [rev]; simp
            have h2 : rev enc j' = enc ⟨j.1, lt_trans j.2 i.2⟩ := by
              change enc (Fin.rev (Fin.rev ⟨j.1, lt_trans j.2 i.2⟩)) = _; rw [Fin.rev_rev]
            rwa [h1, h2]
      simp only [Fin.revPerm_apply, hcond]
    rw [hsum_eq]
  have hunion :
      (∑ enc : Fin K → (Fin m → X),
        if ∃ s : Fin m → S,
            (K : ℝ) * δ < ((Finset.univ.filter fun i : Fin K ↦
              ∃ j : Fin K, j ≠ i ∧ badPair s (enc i) (enc j)).card : ℝ) then
          (μC enc).toReal else 0) < 1 := by
    have hsplit_s : ∀ s : Fin m → S,
        (∑ enc : Fin K → (Fin m → X),
          if (K : ℝ) * δ < ((Finset.univ.filter fun i : Fin K ↦
              ∃ j : Fin K, j ≠ i ∧ badPair s (enc i) (enc j)).card : ℝ) then
            (μC enc).toReal else 0) ≤
          2 * Real.exp (-(K : ℝ) * (δ / 4 - A₀ * (K : ℝ) * Real.exp (-(m : ℝ) * c))) :=
      fun s ↦ by
        have h1 := hfwd_s s; have h2 := hbwd_s s
        have hle :
            (∑ enc : Fin K → (Fin m → X),
              if (K : ℝ) * δ < ((Finset.univ.filter fun i : Fin K ↦
                  ∃ j : Fin K, j ≠ i ∧ badPair s (enc i) (enc j)).card : ℝ) then
                (μC enc).toReal else 0) ≤
            (∑ enc : Fin K → (Fin m → X),
              if (K : ℝ) * (δ / 2) ≤ ∑ i : Fin K,
                  if (∃ j : Fin i.1, badPair s (enc i) (enc ⟨j.1, lt_trans j.2 i.2⟩)) then
                    (1 : ℝ) else 0 then (μC enc).toReal else 0) +
            (∑ enc : Fin K → (Fin m → X),
              if (K : ℝ) * (δ / 2) ≤ ∑ i : Fin K,
                  if (∃ j : Fin K, i.1 < j.1 ∧ badPair s (enc i) (enc j)) then (1 : ℝ)
                  else 0 then (μC enc).toReal else 0) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_le_sum fun enc _ ↦ ?_
          have hcard_le : ((Finset.univ.filter fun i : Fin K ↦
                ∃ j : Fin K, j ≠ i ∧ badPair s (enc i) (enc j)).card : ℝ) ≤
              (∑ i : Fin K,
                if (∃ j : Fin i.1, badPair s (enc i) (enc ⟨j.1, lt_trans j.2 i.2⟩)) then
                  (1 : ℝ) else 0) +
              (∑ i : Fin K,
                if (∃ j : Fin K, i.1 < j.1 ∧ badPair s (enc i) (enc j)) then (1 : ℝ)
                else 0) := by
            rw [Finset.card_filter, Nat.cast_sum, ← Finset.sum_add_distrib]
            refine Finset.sum_le_sum fun i _ ↦ ?_
            split_ifs with h hL hR hR
            · norm_num
            · norm_num
            · norm_num
            · obtain ⟨j, hji, hbp⟩ := h
              rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hji) with hlt | hgt
              · exact False.elim (hL ⟨⟨j.1, hlt⟩, hbp⟩)
              · exact False.elim (hR ⟨j, hgt, hbp⟩)
            all_goals norm_num
          split_ifs with hlt hle1 hle2 hle2 <;>
            linarith [ENNReal.toReal_nonneg (a := μC enc)]
        linarith
    have hsum_union :
        (∑ enc : Fin K → (Fin m → X),
          if ∃ s : Fin m → S,
              (K : ℝ) * δ < ((Finset.univ.filter fun i : Fin K ↦
                ∃ j : Fin K, j ≠ i ∧ badPair s (enc i) (enc j)).card : ℝ) then
            (μC enc).toReal else 0) ≤
        ∑ s : Fin m → S, ∑ enc : Fin K → (Fin m → X),
          if (K : ℝ) * δ < ((Finset.univ.filter fun i : Fin K ↦
              ∃ j : Fin K, j ≠ i ∧ badPair s (enc i) (enc j)).card : ℝ) then
            (μC enc).toReal else 0 := by
      rw [Finset.sum_comm]; refine Finset.sum_le_sum fun enc _ ↦ ?_
      split_ifs with hex
      · obtain ⟨s₀, hs₀⟩ := hex
        exact ite_indicator_le_single _ (fun _ ↦ (μC enc).toReal)
          (fun _ ↦ ENNReal.toReal_nonneg) s₀ hs₀
      · exact Finset.sum_nonneg fun _ _ ↦ by
          split_ifs; exacts [ENNReal.toReal_nonneg, le_rfl]
    have hconst_sum : (∑ _s : Fin m → S,
          (2 * Real.exp (-(K : ℝ) * (δ / 4 - A₀ * (K : ℝ) * Real.exp (-(m : ℝ) * c))))) =
        (Fintype.card S : ℝ) ^ m *
          (2 * Real.exp (-(K : ℝ) * (δ / 4 - A₀ * (K : ℝ) * Real.exp (-(m : ℝ) * c)))) := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul,
        Nat.cast_pow]
    exact (hsum_union.trans (Finset.sum_le_sum fun s _ ↦ hsplit_s s)).trans_lt
      (hconst_sum.symm ▸ hexp)
  obtain ⟨enc, henc⟩ := exists_of_prob_lt_one μC _ hunion
  push Not at henc
  exact ⟨enc, henc⟩

private lemma domDecoder_goodIdx_cwError_le {m K : ℕ} [NeZero m]
    [Fintype X] [Fintype Y] [Fintype S] [Nonempty X] [Nonempty S]
    [DecidableEq X] [DecidableEq Y] [DecidableEq S]
    {W : AVC X Y S} (hK_pos : 0 < K) (enc : Fin K → (Fin m → X)) (s : Fin m → S)
    {η : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1)
    (hη_small : 2 * (Fintype.card X : ℝ) ^ 4 * (Fintype.card Y : ℝ) *
      (2 + (Fintype.card S : ℝ)) * (Fintype.card S : ℝ) * η < symmDefect W)
    {i : Fin K}
    (hi : ∀ j : Fin K, j ≠ i → ∀ (a a' : X) (s₀ : S),
      |(empiricalType (fun t : Fin m ↦ (enc i t, enc j t, s t)) (a, a', s₀)).toReal -
        (1 / (Fintype.card X : ℝ)) *
          (empiricalType (fun t : Fin m ↦ (enc j t, s t)) (a', s₀)).toReal| ≤ η) :
    avcCodeWordError W { encoder := enc, decoder := domDecoder W hK_pos enc η } s i ≤
      2 * (Fintype.card (X × S × Y) : ℝ) * Real.exp (-(m : ℝ) * (η ^ 2 / 4)) +
      (K : ℝ) * (2 * (Fintype.card (X × X × S × Y) : ℝ)) * Real.exp (-(m : ℝ) * (η ^ 2 / 4)) := by
  classical
  rw [avcCodeWordError_def]
  let badY₁ : (Fin m → Y) → Prop := fun y ↦
    ∃ (a : X) (s₀ : S) (b : Y),
      η < |(empiricalType (fun t : Fin m ↦ (enc i t, s t, y t)) (a, s₀, b)).toReal -
        (empiricalType (fun t : Fin m ↦ (enc i t, s t)) (a, s₀)).toReal * (W a s₀ b).toReal|
  let badY₂ : Fin K → (Fin m → Y) → Prop := fun j y ↦
    ∃ (a a' : X) (s₀ : S) (b : Y),
      η < |(empiricalType (fun t : Fin m ↦ (enc i t, enc j t, s t, y t)) (a, a', s₀, b)).toReal -
        (empiricalType (fun t : Fin m ↦ (enc i t, enc j t, s t)) (a, a', s₀)).toReal *
          (W a s₀ b).toReal|
  have hdec_ok : ∀ y : Fin m → Y, ¬ badY₁ y → (∀ j : Fin K, ¬ badY₂ j y) →
      domDecoder W hK_pos enc η y = i := fun y h1 h2 ↦ by
    have h1' : ∀ (a : X) (s₀ : S) (b : Y),
        |(empiricalType (fun t : Fin m ↦ (enc i t, s t, y t)) (a, s₀, b)).toReal -
          (empiricalType (fun t : Fin m ↦ (enc i t, s t)) (a, s₀)).toReal * (W a s₀ b).toReal| ≤
          η := by dsimp [badY₁] at h1; push Not at h1; exact h1
    have h2' : ∀ (j : Fin K) (a a' : X) (s₀ : S) (b : Y),
        |(empiricalType (fun t : Fin m ↦ (enc i t, enc j t, s t, y t)) (a, a', s₀, b)).toReal -
          (empiricalType (fun t : Fin m ↦ (enc i t, enc j t, s t)) (a, a', s₀)).toReal *
            (W a s₀ b).toReal| ≤ η := fun j ↦ by
      have hj := h2 j; dsimp [badY₂] at hj; push Not at hj; exact hj
    rw [domDecoder_def]; dsimp only
    let compat : Fin K → (Fin m → S) → Prop := fun i' s₁ ↦
      ∀ (a : X) (s₀ : S) (b : Y),
        |(empiricalType (fun t : Fin m ↦ (enc i' t, s₁ t, y t)) (a, s₀, b)).toReal -
          (empiricalType (fun t : Fin m ↦ (enc i' t, s₁ t)) (a, s₀)).toReal * (W a s₀ b).toReal| ≤
          η
    let valid : Fin K → Prop := fun i' ↦
      ∃ s₁ : Fin m → S, compat i' s₁ ∧ ∀ j : Fin K, j ≠ i' → (∃ s', compat j s') →
        (∀ (a a' : X) (s₀ : S),
          |(empiricalType (fun t : Fin m ↦ (enc i' t, enc j t, s₁ t)) (a, a', s₀)).toReal -
            (1 / (Fintype.card X : ℝ)) *
              (empiricalType (fun t : Fin m ↦ (enc j t, s₁ t)) (a', s₀)).toReal| ≤ η) ∧
        (∀ (a a' : X) (s₀ : S) (b : Y),
          |(empiricalType (fun t : Fin m ↦ (enc i' t, enc j t, s₁ t, y t))
                (a, a', s₀, b)).toReal -
            (empiricalType (fun t : Fin m ↦ (enc i' t, enc j t, s₁ t)) (a, a', s₀)).toReal *
              (W a s₀ b).toReal| ≤ η)
    have hi_valid : valid i := ⟨s, h1', fun j hji _ ↦ ⟨hi j hji, h2' j⟩⟩
    have huniq : ∃! i' : Fin K, valid i' := by
      refine ⟨i, hi_valid, fun j hj ↦ ?_⟩
      by_contra hji
      obtain ⟨s', _, hj_dom⟩ := hj
      have hji_dom := hj_dom i (Ne.symm hji) ⟨s, h1'⟩
      exact domDecoder_unique_of_not_isSymmetrizable hη_small
        ⟨s, hi j hji, h2' j⟩ ⟨s', hji_dom.1, hji_dom.2⟩
    have hd : (if h : ∃! i' : Fin K, valid i' then Classical.choose h else ⟨0, hK_pos⟩) =
        Classical.choose huniq := by rw [dite_eq_left_of_eq_true (eq_true huniq)]
    exact hd.trans ((Classical.choose_spec huniq).2 i hi_valid).symm
  have hle_sum :
      (∑ y : Fin m → Y,
        if domDecoder W hK_pos enc η y ≠ i then (avcExtend m W (enc i) s y).toReal else 0) ≤
      (∑ y : Fin m → Y, if badY₁ y then (avcExtend m W (enc i) s y).toReal else 0) +
      ∑ j : Fin K, ∑ y : Fin m → Y,
        if badY₂ j y then (avcExtend m W (enc i) s y).toReal else 0 := by
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
      (f := fun j y ↦ if badY₂ j y then (avcExtend m W (enc i) s y).toReal else 0),
      ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun y _ ↦ ?_
    split_ifs with hdec h1
    · have h2nn : 0 ≤ ∑ j : Fin K,
          if badY₂ j y then (avcExtend m W (enc i) s y).toReal else 0 :=
        Finset.sum_nonneg fun _ _ ↦ by split_ifs; exacts [ENNReal.toReal_nonneg, le_rfl]
      linarith
    · have h2 : ∃ j : Fin K, badY₂ j y := by
        by_contra! hall; exact hdec (hdec_ok y h1 hall)
      obtain ⟨j₀, hj₀⟩ := h2
      rw [zero_add]
      exact ite_indicator_le_single (fun j : Fin K ↦ badY₂ j y)
        (fun _ ↦ (avcExtend m W (enc i) s y).toReal) (fun _ ↦ ENNReal.toReal_nonneg) j₀ hj₀
    · exact add_nonneg ENNReal.toReal_nonneg
        (Finset.sum_nonneg fun _ _ ↦ by split_ifs; exacts [ENNReal.toReal_nonneg, le_rfl])
    · exact add_nonneg le_rfl
        (Finset.sum_nonneg fun _ _ ↦ by split_ifs; exacts [ENNReal.toReal_nonneg, le_rfl])
  have hb1 := prob_avc_emp_triple_deviates_le W (enc i) s hη0 hη1
  have hb2 : ∀ j : Fin K,
      (∑ y : Fin m → Y, if badY₂ j y then (avcExtend m W (enc i) s y).toReal else 0) ≤
        2 * (Fintype.card (X × X × S × Y) : ℝ) * Real.exp (-(m : ℝ) * (η ^ 2 / 4)) := fun j ↦
    prob_avc_emp_deviates_le W (enc i) (enc j) s hη0 hη1
  have hsum2 : (∑ j : Fin K, ∑ y : Fin m → Y,
      if badY₂ j y then (avcExtend m W (enc i) s y).toReal else 0) ≤
      (K : ℝ) * (2 * (Fintype.card (X × X × S × Y) : ℝ)) * Real.exp (-(m : ℝ) * (η ^ 2 / 4)) :=
    (Finset.sum_le_sum fun j _ ↦ hb2 j).trans_eq
      (by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring)
  linarith

private lemma mul_exp_neg_le_of_log_le {A T x : ℝ} (hA : 0 ≤ A) (hT : 0 < T)
    (hx : Real.log (A / T + 1) ≤ x) : A * Real.exp (-x) ≤ T := by
  have hpos : 0 < A / T + 1 := by positivity
  calc A * Real.exp (-x)
      ≤ A * Real.exp (-Real.log (A / T + 1)) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg hx)) hA
    _ = A / (A / T + 1) := by rw [Real.exp_neg, Real.exp_log hpos, ← div_eq_mul_inv]
    _ ≤ T := by
        rw [div_le_iff₀ hpos]
        have h1 : (A / T) * T = A := div_mul_cancel₀ _ hT.ne'
        nlinarith [hT]

/-- **Csiszár–Narayan deterministic prefix code for non-symmetrizable AVCs**: for any
non-symmetrizable AVC `W` on nonempty finite alphabets `X, Y, S` and any error tolerance `ε > 0`,
there exist constants `B₀ ≥ 1` and `K₀ ≥ 2` (depending only on `W` and `ε`) such that for every
message count `K ≥ K₀`, there is a deterministic `(m, K)` block code `C` of block length
`m ≤ B₀ * (Nat.log 2 K + 1)` and worst-case average error `avcAvgBlockError W C ≤ ε`. -/
theorem exists_prefix_code_of_not_isSymmetrizable [Finite X] [Fintype Y] [Fintype S]
    [Nonempty X] [Nonempty Y] [Nonempty S] {W : AVC X Y S} (hnsym : ¬ IsSymmetrizable W)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ B₀ K₀ : ℕ, 1 ≤ B₀ ∧ 2 ≤ K₀ ∧ ∀ K : ℕ, K₀ ≤ K →
      ∃ (m : ℕ) (C : ChannelBlockCode X Y m K),
        1 ≤ m ∧ m ≤ B₀ * (Nat.log 2 K + 1) ∧ avcAvgBlockError W C ≤ ε := by
  classical
  have _ : Fintype X := Fintype.ofFinite X
  have hdef : 0 < symmDefect W := symmDefect_pos_of_not_isSymmetrizable hnsym
  let dX : ℝ := Fintype.card X
  let dY : ℝ := Fintype.card Y
  let dS : ℝ := Fintype.card S
  let denom : ℝ := 4 * dX ^ 4 * dY * (2 + dS) * dS
  have hdenom_pos : 0 < denom := by dsimp [denom, dX, dY, dS]; positivity
  let η : ℝ := min 1 (symmDefect W / denom)
  have hη0 : 0 < η := lt_min zero_lt_one (div_pos hdef hdenom_pos)
  have hη1 : η ≤ 1 := min_le_left _ _
  have hη_small : 2 * dX ^ 4 * dY * (2 + dS) * dS * η < symmDefect W := by
    have hle : η ≤ symmDefect W / denom := min_le_right _ _
    have hmul := mul_le_mul_of_nonneg_left hle (by positivity :
      (0 : ℝ) ≤ 2 * dX ^ 4 * dY * (2 + dS) * dS)
    have hhalf : 2 * dX ^ 4 * dY * (2 + dS) * dS * (symmDefect W / denom) = symmDefect W / 2 := by
      have hd : 2 * dX ^ 4 * dY * (2 + dS) * dS = denom / 2 := by dsimp [denom]; ring
      rw [hd]; field_simp [hdenom_pos.ne']
    linarith
  let δ : ℝ := min (ε / 2) (1 / 2); have hδ0 : 0 < δ := lt_min (half_pos hε) (by norm_num)
  let c : ℝ := η ^ 2 / 4; have hc0 : 0 < c := by dsimp [c]; positivity
  let A₀ : ℝ := 2 * (Fintype.card (X × X × S) : ℝ)
  let A₁ : ℝ := 2 * (Fintype.card (X × S × Y) : ℝ)
  let A₂ : ℝ := 2 * (Fintype.card (X × X × S × Y) : ℝ)
  have hlogA0_nn : 0 ≤ Real.log (8 * A₀ / δ + 1) :=
    Real.log_nonneg (by linarith [show 0 ≤ 8 * A₀ / δ by positivity])
  have hlogA1_nn : 0 ≤ Real.log (4 * A₁ / ε + 1) :=
    Real.log_nonneg (by linarith [show 0 ≤ 4 * A₁ / ε by positivity])
  have hlogA2_nn : 0 ≤ Real.log (4 * A₂ / ε + 1) :=
    Real.log_nonneg (by linarith [show 0 ≤ 4 * A₂ / ε by positivity])
  have hlogS2_nn : 0 ≤ Real.log (dS + 2) :=
    Real.log_nonneg (by dsimp [dS]; linarith [Nat.cast_nonneg (α := ℝ) (Fintype.card S)])
  let C_log : ℝ := Real.log (8 * A₀ / δ + 1) + Real.log (4 * A₁ / ε + 1) +
    Real.log (4 * A₂ / ε + 1) + 2 * Real.log (dS + 2) + 8
  have hClog_pos : 0 < C_log := by dsimp [C_log]; linarith
  let B₀ : ℕ := Nat.ceil (4 * (C_log + 2 * Real.log 2) / c) + 4
  have hB0_pos : 1 ≤ B₀ := by dsimp [B₀]; omega
  let R_val : ℝ := 64 * (B₀ : ℝ) * (Real.log (dS + 2) + 2) / (δ * Real.log 2)
  let R_nat : ℕ := Nat.ceil R_val + 1
  let K₀ : ℕ := max 2 ((9 * R_nat) ^ 2 + 4)
  refine ⟨B₀, K₀, hB0_pos, le_max_left 2 _, fun K hK_ge ↦ ?_⟩
  have hK2 : 2 ≤ K := (le_max_left 2 _).trans hK_ge
  let m : ℕ := B₀ * (Nat.log 2 K + 1)
  have hm1 : 1 ≤ m := Nat.mul_pos (by omega) (Nat.succ_pos _)
  have _ : NeZero m := ⟨by omega⟩
  have hK_pos : 0 < K := by omega
  have hlogK_le : Real.log (K : ℝ) ≤ ((Nat.log 2 K : ℝ) + 1) * Real.log 2 := by
    have hK_le_pow : (K : ℝ) ≤ (2 : ℝ) ^ (Nat.log 2 K + 1) := by
      exact_mod_cast (Nat.lt_pow_succ_log_self one_lt_two K).le
    have h := Real.log_le_log (by positivity) hK_le_pow
    rwa [Real.log_pow, Nat.cast_add, Nat.cast_one] at h
  have hmc_ge : C_log + 2 * Real.log (K : ℝ) ≤ (m : ℝ) * c / 4 := by
    have hB0_le : (4 * (C_log + 2 * Real.log 2) / c) ≤ (B₀ : ℝ) := by
      dsimp [B₀]; push_cast; linarith [Nat.le_ceil (4 * (C_log + 2 * Real.log 2) / c)]
    have hmul := mul_le_mul_of_nonneg_right hB0_le (by positivity : (0 : ℝ) ≤ c / 4)
    rw [show 4 * (C_log + 2 * Real.log 2) / c * (c / 4) = C_log + 2 * Real.log 2 by
      field_simp [hc0.ne']] at hmul
    have hmc_eq : (m : ℝ) * c / 4 = ((Nat.log 2 K : ℝ) + 1) * ((B₀ : ℝ) * (c / 4)) := by
      dsimp [m]; push_cast; ring
    rw [hmc_eq]
    have h1 := mul_le_mul_of_nonneg_left hmul (by positivity : (0 : ℝ) ≤ (Nat.log 2 K : ℝ) + 1)
    have hlog1 : (1 : ℝ) ≤ (Nat.log 2 K : ℝ) + 1 := by
      linarith [Nat.cast_nonneg (α := ℝ) (Nat.log 2 K)]
    nlinarith [hClog_pos, hlogK_le, hlog1]
  have hlogK_nn : 0 ≤ Real.log (K : ℝ) := Real.log_natCast_nonneg K
  have hK_ge1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK_pos
  have hpair_exp : A₀ * (K : ℝ) * Real.exp (-(m : ℝ) * c) ≤ δ / 8 := by
    have hlog_le : Real.log (A₀ * (K : ℝ) / (δ / 8) + 1) ≤ (m : ℝ) * c := by
      have harg : A₀ * (K : ℝ) / (δ / 8) + 1 ≤ (8 * A₀ / δ + 1) * (K : ℝ) := by
        rw [show A₀ * (K : ℝ) / (δ / 8) = (8 * A₀ / δ) * (K : ℝ) by ring]; nlinarith [hK_ge1]
      have h1 := (Real.log_le_log (by positivity) harg).trans_eq
        (Real.log_mul (by positivity) (by positivity))
      dsimp [C_log] at hmc_ge; linarith
    simpa only [neg_mul] using mul_exp_neg_le_of_log_le (by positivity) (by positivity) hlog_le
  have hexp_lt :
      (Fintype.card S : ℝ) ^ m *
        (2 * Real.exp (-(K : ℝ) * (δ / 4 - A₀ * (K : ℝ) * Real.exp (-(m : ℝ) * c)))) < 1 := by
    have hR_ge : (9 * R_nat) ^ 2 ≤ K :=
      (Nat.le_add_right _ 4).trans ((le_max_right 2 _).trans hK_ge)
    have hR_log : R_nat * Nat.log 2 K ≤ K := nat_mul_log_two_le_of_sq_le hR_ge
    have hlog_ge1 : 1 ≤ Nat.log 2 K := Nat.log_pos one_lt_two hK2
    have hR_ge_val : R_val ≤ (R_nat : ℝ) := by
      dsimp [R_nat]; push_cast; linarith [Nat.le_ceil R_val]
    have hlog_add : (Nat.log 2 K : ℝ) + 1 ≤ 2 * (Nat.log 2 K : ℝ) := by
      have : (1 : ℝ) ≤ (Nat.log 2 K : ℝ) := by exact_mod_cast hlog_ge1
      linarith
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hlog2_le1 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos zero_lt_two]
    have hK_ge_R : (R_val : ℝ) * (Nat.log 2 K : ℝ) ≤ (K : ℝ) :=
      (mul_le_mul_of_nonneg_right hR_ge_val (Nat.cast_nonneg _)).trans
        (by exact_mod_cast hR_log)
    have hK_ge_m : 32 * (m : ℝ) * (Real.log (dS + 2) + 2) / δ ≤ (K : ℝ) := by
      have h1 : 32 * (m : ℝ) * (Real.log (dS + 2) + 2) / δ ≤ R_val * (Nat.log 2 K : ℝ) := by
        dsimp [m, R_val]; push_cast
        have hpos_B : 0 ≤ (B₀ : ℝ) * (Real.log (dS + 2) + 2) := by positivity
        have hnum : 32 * ((B₀ : ℝ) * ((Nat.log 2 K : ℝ) + 1)) * (Real.log (dS + 2) + 2) ≤
            64 * (B₀ : ℝ) * (Real.log (dS + 2) + 2) * (Nat.log 2 K : ℝ) := by nlinarith [hlog_add]
        have hdiv1 := div_le_div_of_nonneg_right hnum hδ0.le
        have hdiv2 :
            64 * (B₀ : ℝ) * (Real.log (dS + 2) + 2) * (Nat.log 2 K : ℝ) / δ ≤
            64 * (B₀ : ℝ) * (Real.log (dS + 2) + 2) / (δ * Real.log 2) * (Nat.log 2 K : ℝ) := by
          rw [show 64 * (B₀ : ℝ) * (Real.log (dS + 2) + 2) / (δ * Real.log 2) * (Nat.log 2 K : ℝ) =
            64 * (B₀ : ℝ) * (Real.log (dS + 2) + 2) * (Nat.log 2 K : ℝ) / (δ * Real.log 2) by
              ring]
          exact div_le_div_of_nonneg_left (by positivity) (mul_pos hδ0 hlog2_pos)
            (mul_le_of_le_one_right hδ0.le hlog2_le1)
        exact hdiv1.trans hdiv2
      exact h1.trans hK_ge_R
    have harg : (m : ℝ) * Real.log dS + Real.log 2 +
        -(K : ℝ) * (δ / 4 - A₀ * (K : ℝ) * Real.exp (-(m : ℝ) * c)) ≤ -2 := by
      have hKδ : 32 * (m : ℝ) * (Real.log (dS + 2) + 2) ≤ (K : ℝ) * δ :=
        (div_le_iff₀ hδ0).mp hK_ge_m
      have hlogS_le : Real.log dS ≤ Real.log (dS + 2) :=
        Real.log_le_log (by dsimp [dS]; positivity) (by linarith)
      have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
      have hcoef : δ / 8 ≤ δ / 4 - A₀ * (K : ℝ) * Real.exp (-(m : ℝ) * c) := by linarith
      have hK_mul : (K : ℝ) * (δ / 8) ≤
          (K : ℝ) * (δ / 4 - A₀ * (K : ℝ) * Real.exp (-(m : ℝ) * c)) :=
        mul_le_mul_of_nonneg_left hcoef (by positivity)
      have hm_log : (m : ℝ) * Real.log dS ≤ (m : ℝ) * Real.log (dS + 2) :=
        mul_le_mul_of_nonneg_left hlogS_le (by positivity)
      have hm_log_nn : 0 ≤ (m : ℝ) * Real.log (dS + 2) := mul_nonneg (by positivity) hlogS2_nn
      linarith [hKδ, hK_mul, hm_log, hm_log_nn, hm_ge1, hlog2_le1]
    have hpow : (Fintype.card S : ℝ) ^ m = Real.exp ((m : ℝ) * Real.log dS) := by
      dsimp [dS]; rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by positivity), mul_comm]
    calc (Fintype.card S : ℝ) ^ m *
          (2 * Real.exp (-(K : ℝ) * (δ / 4 - A₀ * (K : ℝ) * Real.exp (-(m : ℝ) * c))))
        = Real.exp ((m : ℝ) * Real.log dS) *
            (Real.exp (Real.log 2) *
              Real.exp (-(K : ℝ) * (δ / 4 - A₀ * (K : ℝ) * Real.exp (-(m : ℝ) * c)))) := by
          rw [hpow, Real.exp_log zero_lt_two]
      _ = Real.exp ((m : ℝ) * Real.log dS + Real.log 2 +
            -(K : ℝ) * (δ / 4 - A₀ * (K : ℝ) * Real.exp (-(m : ℝ) * c))) := by
          rw [← Real.exp_add, ← Real.exp_add, add_assoc]
      _ ≤ Real.exp (-2) := Real.exp_le_exp.mpr harg
      _ < 1 := by rw [Real.exp_lt_one_iff]; norm_num
  obtain ⟨enc, henc⟩ := exists_good_prefix_codebook (X := X) (S := S) hη0 hη1 hexp_lt
  refine ⟨m, { encoder := enc, decoder := domDecoder W hK_pos enc η }, hm1, le_rfl, ?_⟩
  rw [avcAvgBlockError_le_iff]
  intro s
  rw [avcStateAvgBlockError_def]
  let goodIdx : Fin K → Prop := fun i ↦
    ∀ j : Fin K, j ≠ i → ∀ (a a' : X) (s₀ : S),
      |(empiricalType (fun t : Fin m ↦ (enc i t, enc j t, s t)) (a, a', s₀)).toReal -
        (1 / dX) * (empiricalType (fun t : Fin m ↦ (enc j t, s t)) (a', s₀)).toReal| ≤ η
  have hA1_le : A₁ * Real.exp (-(m : ℝ) * c) ≤ ε / 4 := by
    have hlog_le : Real.log (A₁ / (ε / 4) + 1) ≤ (m : ℝ) * c := by
      rw [show A₁ / (ε / 4) = 4 * A₁ / ε by ring]
      dsimp [C_log] at hmc_ge; linarith
    simpa only [neg_mul] using mul_exp_neg_le_of_log_le (by positivity) (by positivity) hlog_le
  have hA2_le : (K : ℝ) * A₂ * Real.exp (-(m : ℝ) * c) ≤ ε / 4 := by
    have hlog_le : Real.log ((K : ℝ) * A₂ / (ε / 4) + 1) ≤ (m : ℝ) * c := by
      have harg : (K : ℝ) * A₂ / (ε / 4) + 1 ≤ (4 * A₂ / ε + 1) * (K : ℝ) := by
        rw [show (K : ℝ) * A₂ / (ε / 4) = (4 * A₂ / ε) * (K : ℝ) by ring]; nlinarith [hK_ge1]
      have h1 := (Real.log_le_log (by positivity) harg).trans_eq
        (Real.log_mul (by positivity) (by positivity))
      dsimp [C_log] at hmc_ge; linarith
    simpa only [neg_mul] using mul_exp_neg_le_of_log_le (by positivity) (by positivity) hlog_le
  have hcw_good : ∀ i : Fin K, goodIdx i →
      avcCodeWordError W { encoder := enc, decoder := domDecoder W hK_pos enc η } s i ≤
        ε / 2 := fun i hi ↦
    (domDecoder_goodIdx_cwError_le hK_pos enc s hη0 hη1 hη_small hi).trans (by
      dsimp only [A₁, A₂, c] at hA1_le hA2_le; linarith)
  have hsum_err : (∑ i : Fin K,
      avcCodeWordError W { encoder := enc, decoder := domDecoder W hK_pos enc η } s i) ≤
      (K : ℝ) * δ + (K : ℝ) * (ε / 2) := by
    have hbad_card := henc s
    have h1 : (∑ i : Fin K,
          avcCodeWordError W { encoder := enc, decoder := domDecoder W hK_pos enc η } s i) ≤
        (∑ i : Fin K, if ¬ goodIdx i then (1 : ℝ) else 0) + ∑ i : Fin K, (ε / 2) := by
      rw [← Finset.sum_add_distrib]; refine Finset.sum_le_sum fun i _ ↦ ?_
      by_cases hi : goodIdx i
      · simp only [hi, not_true_eq_false, ↓reduceIte, zero_add]; exact hcw_good i hi
      · simp only [hi, not_false_eq_true, ↓reduceIte]
        linarith [avcCodeWordError_le_one W
          { encoder := enc, decoder := domDecoder W hK_pos enc η } s i, hε]
    have hcard_eq : (∑ i : Fin K, if ¬ goodIdx i then (1 : ℝ) else 0) =
        ((Finset.univ.filter fun i : Fin K ↦
          ∃ j : Fin K, j ≠ i ∧ ∃ (a a' : X) (s₀ : S),
            η < |(empiricalType (fun t : Fin m ↦ (enc i t, enc j t, s t)) (a, a', s₀)).toReal -
              (1 / dX) * (empiricalType (fun t : Fin m ↦ (enc j t, s t)) (a', s₀)).toReal|).card
          : ℝ) := by
      rw [Finset.card_filter, Nat.cast_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hiff : ¬ goodIdx i ↔ ∃ j : Fin K, j ≠ i ∧ ∃ (a a' : X) (s₀ : S),
          η < |(empiricalType (fun t : Fin m ↦ (enc i t, enc j t, s t)) (a, a', s₀)).toReal -
            (1 / dX) * (empiricalType (fun t : Fin m ↦ (enc j t, s t)) (a', s₀)).toReal| := by
        dsimp [goodIdx]; push Not; rfl
      simp only [hiff]; split_ifs <;> simp
    have hconst : (∑ _i : Fin K, (ε / 2)) = (K : ℝ) * (ε / 2) := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [hcard_eq, hconst] at h1; linarith
  have hδ_le : δ ≤ ε / 2 := min_le_left _ _
  have hK_real_pos : (0 : ℝ) < (K : ℝ) := by positivity
  rw [div_le_iff₀ hK_real_pos]; nlinarith [hsum_err, hδ_le, hK_real_pos]

end CsiszarNarayanPrefix

end PaperLib.InformationTheory
