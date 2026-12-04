/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.InformationTheory.Entropy.Shannon

import Mathlib.Data.Fin.VecNotation
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Guiașu Weighted Entropy and Weighted-Entropy Regularized Reward Maximization

Guiașu's (1971) weighted entropy on finite probability mass functions (`PMF`), its basic
algebraic properties, concavity and strict concavity under mixtures, continuity on the
probability simplex, weighted fiber grouping and length-weighted upper bounds, and
weighted-entropy regularized expected reward maximization (existence, uniqueness, strict
positivity, and first-order reward-gap characterization). All results are proved under
standard Lean axioms.

## Main definitions

- `PaperLib.InformationTheory.weightedEntropyReal`: Guiașu's weighted Shannon entropy
  $H_w(p) = \sum_{a \in \alpha} w(a) (-p(a) \log p(a))$ for a finite type $\alpha$.
- `PaperLib.InformationTheory.weightedEntropyRewardObj`: weighted-entropy regularized expected
  reward objective $J_{w, r, \beta}(p) = \sum_{a \in \alpha} p(a)\, r(a) + \beta\, H_w(p)$.

## Main results

- `PaperLib.InformationTheory.weightedEntropyReal_ones`,
  `PaperLib.InformationTheory.weightedEntropyReal_pure`,
  `PaperLib.InformationTheory.weightedEntropyReal_const_mul`,
  `PaperLib.InformationTheory.weightedEntropyReal_nonneg`,
  `PaperLib.InformationTheory.weightedEntropyReal_eq_zero_iff`: reduction to Shannon entropy,
  vanishing on point masses, linearity in weights, nonnegativity, and Dirac characterization.
- `PaperLib.InformationTheory.add_mul_weightedEntropyReal_le_mix`,
  `PaperLib.InformationTheory.add_mul_weightedEntropyReal_lt_mix`,
  `PaperLib.InformationTheory.continuous_weightedEntropyReal_simplex`: concavity, strict concavity,
  and continuity on the probability simplex.
- `PaperLib.InformationTheory.weightedEntropyReal_grouping`,
  `PaperLib.InformationTheory.weightedEntropyReal_inv_len_le`,
  `PaperLib.InformationTheory.weightedEntropyReal_inv_len_le_log_mul`,
  `PaperLib.InformationTheory.exists_weightedEntropyReal_inv_len_gt_log_vocab`: weighted fiber
  grouping identity and sharp inverse-length weighted entropy upper bounds.
- `PaperLib.InformationTheory.weightedEntropyRewardObj_strictConcave_mix`,
  `PaperLib.InformationTheory.existsUnique_isMax_weightedEntropyRewardObj`,
  `PaperLib.InformationTheory.isMax_weightedEntropyRewardObj_pos`,
  `PaperLib.InformationTheory.isMax_weightedEntropyRewardObj_reward_gap`: strict concavity,
  unique maximizer existence, interior positivity, and first-order reward-gap identity.

## References

- S. Guiașu, *Weighted entropy*, Rep. Math. Phys. **2** (1971), 165–179,
  doi:10.1016/0034-4877(71)90002-4.
- M. Kelbert, I. Stuhl, and Y. Suhov, *Weighted entropy: basic inequalities*,
  Mod. Stoch. Theory Appl. **4** (2017), 233–252, doi:10.15559/17-vmsta85.
- G. J. Klir and M. J. Wierman, *Uncertainty-Based Information: Elements of Generalized
  Information Theory*, Physica-Verlag, Heidelberg, 1998.
- S. Boyd and L. Vandenberghe, *Convex Optimization*, Cambridge University Press, 2004,
  doi:10.1017/cbo9780511804441.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open Set
open _root_.InformationTheory (pmfShannonEntropyReal pmfShannonEntropyReal_def
  pmfShannonEntropyReal_eq_zero_iff pmfShannonEntropyReal_le_log_card
  pmfShannonEntropyReal_map_of_injective)

namespace PaperLib.InformationTheory

section Basic

variable {α : Type*}

/-- Guiașu's weighted entropy
$H_w(p) = \sum_{a \in \alpha} w(a) (-p(a) \log p(a))$
of a probability mass function $p$ on a finite type $\alpha$ with respect to weights
$w : \alpha \to \mathbb{R}$. -/
@[expose] def weightedEntropyReal [Fintype α] (w : α → ℝ) (p : PMF α) : ℝ :=
  ∑ a : α, w a * Real.negMulLog (p a).toReal

/-- Definitional unfolding of `weightedEntropyReal`. -/
lemma weightedEntropyReal_def [Fintype α] (w : α → ℝ) (p : PMF α) :
    weightedEntropyReal w p = ∑ a : α, w a * Real.negMulLog (p a).toReal := rfl

/-- With unit weights $w \equiv 1$, Guiașu's weighted entropy reduces to real-valued discrete
Shannon entropy. -/
@[simp, grind =]
theorem weightedEntropyReal_ones [Fintype α] (p : PMF α) :
    weightedEntropyReal (fun _ ↦ 1) p = pmfShannonEntropyReal p := by
  simp [weightedEntropyReal_def, pmfShannonEntropyReal_def]

/-- Guiașu's weighted entropy vanishes on every Dirac point mass `PMF.pure a`. -/
@[simp, grind =]
theorem weightedEntropyReal_pure [Fintype α] (w : α → ℝ) (a : α) :
    weightedEntropyReal w (PMF.pure a) = 0 := by
  rw [weightedEntropyReal_def]
  exact Finset.sum_eq_zero fun x _ ↦ by
    by_cases hx : x = a <;> simp [PMF.pure_apply, hx]

/-- Scaling the weight function by a constant $c \in \mathbb{R}$ scales weighted entropy by $c$. -/
theorem weightedEntropyReal_const_mul [Fintype α] (c : ℝ) (w : α → ℝ) (p : PMF α) :
    weightedEntropyReal (fun a ↦ c * w a) p = c * weightedEntropyReal w p := by
  simp only [weightedEntropyReal_def, Finset.mul_sum, mul_assoc]

private lemma negMulLog_pmf_nonneg (p : PMF α) (a : α) :
    0 ≤ Real.negMulLog (p a).toReal :=
  Real.negMulLog_nonneg ENNReal.toReal_nonneg
    (ENNReal.toReal_mono ENNReal.one_ne_top (p.coe_le_one a))

/-- For nonnegative weights $w \ge 0$, Guiașu's weighted entropy is nonnegative. -/
theorem weightedEntropyReal_nonneg [Fintype α] {w : α → ℝ} (hw : ∀ a, 0 ≤ w a) (p : PMF α) :
    0 ≤ weightedEntropyReal w p :=
  Finset.sum_nonneg fun a _ ↦ mul_nonneg (hw a) (negMulLog_pmf_nonneg p a)

/-- For strictly positive weights $w > 0$, Guiașu's weighted entropy vanishes if and only if
$p$ is a Dirac point mass. -/
theorem weightedEntropyReal_eq_zero_iff [Fintype α] {w : α → ℝ} (hw : ∀ a, 0 < w a) (p : PMF α) :
    weightedEntropyReal w p = 0 ↔ ∃ a, p = PMF.pure a := by
  rw [← pmfShannonEntropyReal_eq_zero_iff, weightedEntropyReal_def, pmfShannonEntropyReal_def,
    Finset.sum_eq_zero_iff_of_nonneg fun a _ ↦ mul_nonneg (hw a).le (negMulLog_pmf_nonneg p a),
    Finset.sum_eq_zero_iff_of_nonneg fun a _ ↦ negMulLog_pmf_nonneg p a]
  exact forall₂_congr fun a _ ↦ by simp [(hw a).ne']

end Basic

section ConcavityAndContinuity

variable {α : Type*}

private lemma mix_apply_toReal {a b : ℝ≥0} (hab : a + b = 1) (p q : PMF α) (x : α) :
    (p.mix hab q x).toReal = (a : ℝ) * (p x).toReal + (b : ℝ) * (q x).toReal := by
  rw [PMF.mix_apply,
    ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.coe_ne_top (p.apply_ne_top x))
      (ENNReal.mul_ne_top ENNReal.coe_ne_top (q.apply_ne_top x)),
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.coe_toReal, ENNReal.coe_toReal]

private lemma mul_negMulLog_mix_ge {a b : ℝ≥0} (hab : a + b = 1) (p q : PMF α)
    {w : α → ℝ} (hw : ∀ x, 0 ≤ w x) (x : α) :
    (a : ℝ) * (w x * Real.negMulLog (p x).toReal) +
        (b : ℝ) * (w x * Real.negMulLog (q x).toReal) ≤
      w x * Real.negMulLog (p.mix hab q x).toReal := by
  have hab_r : (a : ℝ) + (b : ℝ) = 1 := by exact_mod_cast hab
  rw [mix_apply_toReal hab p q x]
  have hconc := Real.concaveOn_negMulLog.2
    (Set.mem_Ici.2 (ENNReal.toReal_nonneg (a := p x)))
    (Set.mem_Ici.2 (ENNReal.toReal_nonneg (a := q x)))
    a.coe_nonneg b.coe_nonneg hab_r
  simp only [smul_eq_mul] at hconc
  have hmul := mul_le_mul_of_nonneg_left hconc (hw x)
  linarith

/-- **Concavity of Guiașu's weighted entropy**: for nonnegative weights $w \ge 0$ and convex
mixture weights $a, b \ge 0$ with $a + b = 1$,
$a H_w(p) + b H_w(q) \le H_w(a p + b q)$. -/
theorem add_mul_weightedEntropyReal_le_mix [Fintype α] {w : α → ℝ} (hw : ∀ a, 0 ≤ w a)
    {a b : ℝ≥0} (hab : a + b = 1) (p q : PMF α) :
    (a : ℝ) * weightedEntropyReal w p + (b : ℝ) * weightedEntropyReal w q ≤
      weightedEntropyReal w (p.mix hab q) := by
  simp only [weightedEntropyReal_def, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun x _ ↦ mul_negMulLog_mix_ge hab p q hw x

/-- **Strict concavity of Guiașu's weighted entropy**: for strictly positive weights $w > 0$,
strictly positive mixture weights $a, b > 0$ with $a + b = 1$, and distinct probability mass
functions $p \neq q$, one has $a H_w(p) + b H_w(q) < H_w(a p + b q)$. -/
theorem add_mul_weightedEntropyReal_lt_mix [Fintype α] {w : α → ℝ} (hw : ∀ a, 0 < w a)
    {a b : ℝ≥0} (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1) {p q : PMF α} (hpq : p ≠ q) :
    (a : ℝ) * weightedEntropyReal w p + (b : ℝ) * weightedEntropyReal w q <
      weightedEntropyReal w (p.mix hab q) := by
  have hab_r : (a : ℝ) + (b : ℝ) = 1 := by exact_mod_cast hab
  have ha_r : (0 : ℝ) < a := ha
  have hb_r : (0 : ℝ) < b := hb
  have hex : ∃ x : α, (p x).toReal ≠ (q x).toReal := by
    by_contra hall
    push Not at hall
    apply hpq
    ext x
    exact (ENNReal.toReal_eq_toReal_iff' (p.apply_ne_top x) (q.apply_ne_top x)).1 (hall x)
  obtain ⟨x₀, hx₀⟩ := hex
  simp only [weightedEntropyReal_def, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_lt_sum (fun x _ ↦ mul_negMulLog_mix_ge hab p q (fun y ↦ (hw y).le) x)
    ⟨x₀, Finset.mem_univ x₀, ?_⟩
  rw [mix_apply_toReal hab p q x₀]
  have hstrict := Real.strictConcaveOn_negMulLog.2
    (Set.mem_Ici.2 (ENNReal.toReal_nonneg (a := p x₀)))
    (Set.mem_Ici.2 (ENNReal.toReal_nonneg (a := q x₀)))
    hx₀ ha_r hb_r hab_r
  simp only [smul_eq_mul] at hstrict
  have hmul := mul_lt_mul_of_pos_left hstrict (hw x₀)
  linarith

private lemma weightedEntropyReal_ofFintype_ofReal [Fintype α] (w v : α → ℝ)
    (hv₀ : ∀ a, 0 ≤ v a) (hv₁ : ∑ a, ENNReal.ofReal (v a) = 1) :
    weightedEntropyReal w (PMF.ofFintype (fun a ↦ ENNReal.ofReal (v a)) hv₁) =
      ∑ a : α, w a * Real.negMulLog (v a) := by
  rw [weightedEntropyReal_def]
  exact Finset.sum_congr rfl fun a _ ↦ by
    rw [PMF.ofFintype_apply, ENNReal.toReal_ofReal (hv₀ a)]

/-- Continuity of Guiașu's weighted entropy on the probability simplex
$\{p : \alpha \to \mathbb{R} \mid (\forall a,\, 0 \le p(a)) \land \sum_a p(a) = 1\}$,
evaluated via the canonical embedding of simplex vectors into `PMF α`. -/
@[fun_prop]
theorem continuous_weightedEntropyReal_simplex [Fintype α] (w : α → ℝ) :
    Continuous fun v : ({p : α → ℝ | (∀ a, 0 ≤ p a) ∧ ∑ a, p a = 1} : Set (α → ℝ)) ↦
      weightedEntropyReal w (PMF.ofFintype (fun a ↦ ENNReal.ofReal (v.1 a)) (by
        rw [← ENNReal.ofReal_sum_of_nonneg (fun a _ ↦ v.2.1 a), v.2.2, ENNReal.ofReal_one])) := by
  have heq : (fun v : ({p : α → ℝ | (∀ a, 0 ≤ p a) ∧ ∑ a, p a = 1} : Set (α → ℝ)) ↦
      weightedEntropyReal w (PMF.ofFintype (fun a ↦ ENNReal.ofReal (v.1 a)) (by
        rw [← ENNReal.ofReal_sum_of_nonneg (fun a _ ↦ v.2.1 a), v.2.2, ENNReal.ofReal_one]))) =
      fun v ↦ ∑ a : α, w a * Real.negMulLog (v.1 a) := by
    ext v
    exact weightedEntropyReal_ofFintype_ofReal w v.1 v.2.1 _
  rw [heq]
  exact continuous_finsetSum _ fun a _ ↦
    continuous_const.mul
      (Real.continuous_negMulLog.comp ((continuous_apply a).comp continuous_subtype_val))

end ConcavityAndContinuity

section GroupingAndLengthBound

variable {α β : Type*}

private lemma sum_filter_negMulLog_fiber [Fintype α] [DecidableEq β]
    (f : α → β) (p : PMF α) (b : β) :
    (∑ a : α with f a = b, Real.negMulLog (p a).toReal) =
      Real.negMulLog (p.map f b).toReal +
        if hb : p.map f b ≠ 0 then
          (p.map f b).toReal * pmfShannonEntropyReal (p.fiberCond f b hb)
        else 0 := by
  have hfiber_sum : ∑ a with f a = b, p a = p.map f b := by
    rw [PMF.map_apply, tsum_fintype, Finset.sum_filter]
    exact Finset.sum_congr rfl fun a _ ↦ by
      by_cases hfa : f a = b <;> [simp [hfa]; simp [hfa, Ne.symm hfa]]
  by_cases hb : p.map f b = 0
  · have hpa0 : ∀ a : α, f a = b → p a = 0 := fun a hfa ↦ by
      have hle : p a ≤ ∑ x with f x = b, p x :=
        Finset.single_le_sum (fun _ _ ↦ zero_le) (Finset.mem_filter.2 ⟨Finset.mem_univ a, hfa⟩)
      exact le_antisymm (hle.trans_eq (hfiber_sum.trans hb)) zero_le
    have hlhs : ∑ a with f a = b, Real.negMulLog (p a).toReal = 0 :=
      Finset.sum_eq_zero fun a ha ↦ by simp [hpa0 a (Finset.mem_filter.1 ha).2]
    rw [hlhs, dite_eq_right (not_not.2 hb), hb]
    simp
  · rw [dite_eq_left hb]
    set c : PMF α := p.fiberCond f b hb
    have hpa_eq : ∀ a : α, f a = b → (p a).toReal = (p.map f b).toReal * (c a).toReal :=
      fun a hfa ↦ by
        have hc : c a = p a * (p.map f b)⁻¹ := by
          simp [c, Set.mem_preimage, Set.mem_singleton_iff, hfa]
        have hp_mul : p a = p.map f b * c a := by
          rw [hc, mul_comm (p a), ← mul_assoc,
            ENNReal.mul_inv_cancel hb ((p.map f).apply_ne_top b), one_mul]
        rw [hp_mul, ENNReal.toReal_mul]
    have hca_zero : ∀ a : α, f a ≠ b → (c a).toReal = 0 := fun a hfa ↦ by
      have hc : c a = 0 := by simp [c, Set.mem_preimage, Set.mem_singleton_iff, hfa]
      simp [hc]
    have hc_sum : ∑ a with f a = b, (c a).toReal = 1 := by
      rw [← c.sum_toReal_eq_one, Finset.sum_filter]
      exact Finset.sum_congr rfl fun a _ ↦ by
        split_ifs with hfa <;> [rfl; exact (hca_zero a hfa).symm]
    have hcond_sum : pmfShannonEntropyReal c = ∑ a with f a = b, Real.negMulLog (c a).toReal := by
      rw [pmfShannonEntropyReal_def, Finset.sum_filter]
      exact Finset.sum_congr rfl fun a _ ↦ by
        split_ifs with hfa <;> [rfl; simp [hca_zero a hfa]]
    have hlhs : ∑ a with f a = b, Real.negMulLog (p a).toReal =
        ∑ a with f a = b, ((c a).toReal * Real.negMulLog (p.map f b).toReal +
          (p.map f b).toReal * Real.negMulLog (c a).toReal) :=
      Finset.sum_congr rfl fun a ha ↦ by
        rw [hpa_eq a (Finset.mem_filter.1 ha).2, Real.negMulLog_mul]
    rw [hlhs, Finset.sum_add_distrib, ← Finset.sum_mul, hc_sum, one_mul,
      ← Finset.mul_sum, ← hcond_sum]

/-- **Weighted fiber grouping identity**: when weights factor through a map $f : \alpha \to \beta$
as $w = g \circ f$, Guiașu's weighted entropy decomposes into the weighted entropy of the
pushforward distribution $f_\# p$ plus the weighted average of the conditional Shannon entropies
on the nonempty fibers of $f$. -/
theorem weightedEntropyReal_grouping [Fintype α] [Fintype β] (f : α → β) (g : β → ℝ) (p : PMF α) :
    weightedEntropyReal (g ∘ f) p =
      weightedEntropyReal g (p.map f) +
        ∑ b : β, if hb : p.map f b ≠ 0 then
          g b * (p.map f b).toReal * pmfShannonEntropyReal (p.fiberCond f b hb)
        else 0 := by
  classical
  rw [weightedEntropyReal_def,
    ← Finset.sum_fiberwise_of_maps_to (g := f) (fun a _ ↦ Finset.mem_univ (f a)),
    weightedEntropyReal_def, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  have hpull : ∑ a with f a = b, (g ∘ f) a * Real.negMulLog (p a).toReal =
      g b * ∑ a with f a = b, Real.negMulLog (p a).toReal := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun a ha ↦ by
      simp [Function.comp_apply, (Finset.mem_filter.1 ha).2]
  rw [hpull]
  have hfib : (∑ a : α with f a = b, Real.negMulLog (p a).toReal) =
      Real.negMulLog (p.map f b).toReal +
        if hb : p.map f b ≠ 0 then
          (p.map f b).toReal * pmfShannonEntropyReal (p.fiberCond f b hb)
        else 0 := by
    convert sum_filter_negMulLog_fiber f p b
  rw [hfib]
  split_ifs <;> ring

private lemma pmfShannonEntropyReal_le_log_card_of_support_subset [Fintype α]
    (c : PMF α) (S : Finset α) (hsub : ∀ a : α, c a ≠ 0 → a ∈ S) :
    pmfShannonEntropyReal c ≤ Real.log S.card := by
  classical
  have hsum : ∑ x : S, c x.1 = 1 := by
    rw [← c.tsum_coe, tsum_fintype, Finset.sum_coe_sort S]
    refine Finset.sum_subset (Finset.subset_univ S) fun a _ ha ↦ ?_
    by_contra hne
    exact ha (hsub a hne)
  let q : PMF S := PMF.ofFintype (fun x : S ↦ c x.1) hsum
  have hmap : q.map Subtype.val = c := by
    ext a
    rw [PMF.map_apply, tsum_fintype]
    by_cases ha : a ∈ S
    · rw [Finset.sum_eq_single (⟨a, ha⟩ : S)]
      · simp [q]
      · intro x _ hne
        have hval : a ≠ x.1 := fun h ↦ hne (Subtype.ext h.symm)
        simp [hval]
      · intro hnot; exact (hnot (Finset.mem_univ _)).elim
    · have hca : c a = 0 := by
        by_contra hne
        exact ha (hsub a hne)
      rw [hca]
      exact Finset.sum_eq_zero fun x _ ↦ by
        have hval : a ≠ x.1 := fun h ↦ ha (h ▸ x.2)
        simp [hval]
  rw [← hmap, pmfShannonEntropyReal_map_of_injective q Subtype.val_injective]
  simpa [Fintype.card_coe] using pmfShannonEntropyReal_le_log_card q

/-- **Inverse-length weighted entropy upper bound**: if each outcome $a \in \alpha$ has integer
length $1 \le \mathrm{len}(a) \le L$ and at most $V^k$ outcomes have length $k$, then the
inverse-length weighted entropy satisfies
$H_{\mathrm{len}^{-1}}(p) \le \log V + \log L$. -/
theorem weightedEntropyReal_inv_len_le [Fintype α] (len : α → ℕ) (L V : ℕ)
    (hlen_pos : ∀ a, 1 ≤ len a) (hlen_le : ∀ a, len a ≤ L)
    (hcard : ∀ k ∈ Finset.Icc 1 L, (Finset.univ.filter (fun a ↦ len a = k)).card ≤ V ^ k)
    (p : PMF α) :
    weightedEntropyReal (fun a ↦ (len a : ℝ)⁻¹) p ≤ Real.log V + Real.log L := by
  classical
  let f : α → Finset.Icc 1 L := fun a ↦ ⟨len a, Finset.mem_Icc.2 ⟨hlen_pos a, hlen_le a⟩⟩
  let g : Finset.Icc 1 L → ℝ := fun k ↦ ((k.1 : ℕ) : ℝ)⁻¹
  have hcomp : (fun a ↦ (len a : ℝ)⁻¹) = g ∘ f := rfl
  rw [hcomp, weightedEntropyReal_grouping f g p]
  have hlen_term : weightedEntropyReal g (p.map f) ≤ Real.log L := by
    have hle_sh : weightedEntropyReal g (p.map f) ≤ pmfShannonEntropyReal (p.map f) := by
      rw [weightedEntropyReal_def, pmfShannonEntropyReal_def]
      refine Finset.sum_le_sum fun k _ ↦ ?_
      have hk1 : (1 : ℝ) ≤ (k.1 : ℝ) := Nat.one_le_cast.2 (Finset.mem_Icc.1 k.2).1
      have hinv : ((k.1 : ℕ) : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hk1
      calc ((k.1 : ℕ) : ℝ)⁻¹ * Real.negMulLog (p.map f k).toReal
          ≤ 1 * Real.negMulLog (p.map f k).toReal :=
            mul_le_mul_of_nonneg_right hinv (negMulLog_pmf_nonneg (p.map f) k)
        _ = Real.negMulLog (p.map f k).toReal := one_mul _
    have hcard_icc : Fintype.card (Finset.Icc 1 L) = L := by
      rw [Fintype.card_coe, Nat.card_Icc]
      omega
    exact hle_sh.trans <| by simpa [hcard_icc] using pmfShannonEntropyReal_le_log_card (p.map f)
  have hfiber_term :
      (∑ k : Finset.Icc 1 L, if hk : p.map f k ≠ 0 then
        g k * (p.map f k).toReal * pmfShannonEntropyReal (p.fiberCond f k hk) else 0) ≤
        Real.log V := by
    have hsum_le :
        (∑ k : Finset.Icc 1 L, if hk : p.map f k ≠ 0 then
          g k * (p.map f k).toReal * pmfShannonEntropyReal (p.fiberCond f k hk) else 0) ≤
          ∑ k : Finset.Icc 1 L, (p.map f k).toReal * Real.log V := by
      refine Finset.sum_le_sum fun k _ ↦ ?_
      split_ifs with hk
      · let S : Finset α := Finset.univ.filter (fun a ↦ len a = k.1)
        have hsub : ∀ a : α, p.fiberCond f k hk a ≠ 0 → a ∈ S := fun a ha ↦ by
          have hmem : a ∈ (p.fiberCond f k hk).support := (PMF.mem_support_iff _ a).2 ha
          rw [PMF.support_fiberCond, Set.mem_inter_iff, Set.mem_preimage,
            Set.mem_singleton_iff] at hmem
          exact Finset.mem_filter.2 ⟨Finset.mem_univ a, congrArg Subtype.val hmem.1⟩
        have hS_ne : S.Nonempty := by
          obtain ⟨a, ha⟩ := (p.fiberCond f k hk).support_nonempty
          exact ⟨a, hsub a ((PMF.mem_support_iff _ a).1 ha)⟩
        have hS_pos : (0 : ℝ) < S.card := Nat.cast_pos.2 hS_ne.card_pos
        have hS_le : (S.card : ℝ) ≤ (V : ℝ) ^ k.1 := by
          exact_mod_cast hcard k.1 k.2
        have hcond_le : pmfShannonEntropyReal (p.fiberCond f k hk) ≤
            (k.1 : ℝ) * Real.log V := by
          calc pmfShannonEntropyReal (p.fiberCond f k hk)
              ≤ Real.log S.card := pmfShannonEntropyReal_le_log_card_of_support_subset _ S hsub
            _ ≤ Real.log ((V : ℝ) ^ k.1) := Real.log_le_log hS_pos hS_le
            _ = (k.1 : ℝ) * Real.log V := Real.log_pow (V : ℝ) k.1
        have hk_pos : (0 : ℝ) < (k.1 : ℝ) :=
          Nat.cast_pos.2 (Nat.lt_of_lt_of_le Nat.zero_lt_one (Finset.mem_Icc.1 k.2).1)
        have hcoeff_nn : 0 ≤ g k * (p.map f k).toReal :=
          mul_nonneg (inv_nonneg.2 hk_pos.le) ENNReal.toReal_nonneg
        calc g k * (p.map f k).toReal * pmfShannonEntropyReal (p.fiberCond f k hk)
            ≤ g k * (p.map f k).toReal * ((k.1 : ℝ) * Real.log V) :=
              mul_le_mul_of_nonneg_left hcond_le hcoeff_nn
          _ = (p.map f k).toReal * Real.log V := by
              dsimp only [g]
              field_simp [hk_pos.ne']
      · push Not at hk
        simp [hk]
    calc (∑ k : Finset.Icc 1 L, if hk : p.map f k ≠ 0 then
            g k * (p.map f k).toReal * pmfShannonEntropyReal (p.fiberCond f k hk) else 0)
        ≤ ∑ k : Finset.Icc 1 L, (p.map f k).toReal * Real.log V := hsum_le
      _ = (∑ k : Finset.Icc 1 L, (p.map f k).toReal) * Real.log V := (Finset.sum_mul ..).symm
      _ = Real.log V := by rw [(p.map f).sum_toReal_eq_one, one_mul]
  linarith

/-- Product-logarithm form of the inverse-length weighted entropy upper bound:
$H_{\mathrm{len}^{-1}}(p) \le \log(L V)$. -/
theorem weightedEntropyReal_inv_len_le_log_mul [Fintype α] (len : α → ℕ) (L V : ℕ)
    (hlen_pos : ∀ a, 1 ≤ len a) (hlen_le : ∀ a, len a ≤ L)
    (hcard : ∀ k ∈ Finset.Icc 1 L, (Finset.univ.filter (fun a ↦ len a = k)).card ≤ V ^ k)
    (p : PMF α) :
    weightedEntropyReal (fun a ↦ (len a : ℝ)⁻¹) p ≤ Real.log ((L * V : ℕ) : ℝ) := by
  classical
  obtain ⟨a₀, _⟩ := p.support_nonempty
  have hL : 0 < L := lt_of_lt_of_le Nat.zero_lt_one ((hlen_pos a₀).trans (hlen_le a₀))
  have hV : 0 < V := by
    by_contra hV0
    have hV_eq : V = 0 := Nat.eq_zero_of_not_pos hV0
    have hmem : a₀ ∈ Finset.univ.filter (fun a ↦ len a = len a₀) :=
      Finset.mem_filter.2 ⟨Finset.mem_univ a₀, rfl⟩
    have hpos : 0 < (Finset.univ.filter (fun a ↦ len a = len a₀)).card :=
      Finset.card_pos.2 ⟨a₀, hmem⟩
    have hle := hcard (len a₀) (Finset.mem_Icc.2 ⟨hlen_pos a₀, hlen_le a₀⟩)
    rw [hV_eq, zero_pow (Nat.ne_of_gt (hlen_pos a₀))] at hle
    omega
  have hlog : Real.log ((L * V : ℕ) : ℝ) = Real.log V + Real.log L := by
    rw [Nat.cast_mul, Real.log_mul (Nat.cast_ne_zero.2 hL.ne') (Nat.cast_ne_zero.2 hV.ne'),
      add_comm]
  rw [hlog]
  exact weightedEntropyReal_inv_len_le len L V hlen_pos hlen_le hcard p

end GroupingAndLengthBound

section RegularizedRewardMaximization

variable {α : Type*}

/-- Weighted-entropy regularized expected reward objective
$J_{w, r, \beta}(p) = \sum_{a \in \alpha} p(a)\, r(a) + \beta\, H_w(p)$
for a probability mass function $p$ on a finite type $\alpha$, weight function
$w : \alpha \to \mathbb{R}$, reward function $r : \alpha \to \mathbb{R}$, and regularization
strength $\beta \in \mathbb{R}$. -/
@[expose] def weightedEntropyRewardObj [Fintype α] (w r : α → ℝ) (β : ℝ) (p : PMF α) : ℝ :=
  ∑ a : α, (p a).toReal * r a + β * weightedEntropyReal w p

/-- Definitional unfolding of `weightedEntropyRewardObj`. -/
lemma weightedEntropyRewardObj_def [Fintype α] (w r : α → ℝ) (β : ℝ) (p : PMF α) :
    weightedEntropyRewardObj w r β p =
      ∑ a : α, (p a).toReal * r a + β * weightedEntropyReal w p := rfl

/-- **Strict concavity of the weighted-entropy regularized reward objective**: for strictly
positive weights $w > 0$, $\beta > 0$, mixture weights $a, b > 0$ with $a + b = 1$, and distinct
probability mass functions $p \neq q$,
$a J_{w, r, \beta}(p) + b J_{w, r, \beta}(q) < J_{w, r, \beta}(a p + b q)$. -/
theorem weightedEntropyRewardObj_strictConcave_mix [Fintype α] {w : α → ℝ} (hw : ∀ a, 0 < w a)
    (r : α → ℝ) {β : ℝ} (hβ : 0 < β) {a b : ℝ≥0} (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1)
    {p q : PMF α} (hpq : p ≠ q) :
    (a : ℝ) * weightedEntropyRewardObj w r β p + (b : ℝ) * weightedEntropyRewardObj w r β q <
      weightedEntropyRewardObj w r β (p.mix hab q) := by
  have hrew :
      ∑ x : α, (p.mix hab q x).toReal * r x =
        (a : ℝ) * ∑ x : α, (p x).toReal * r x + (b : ℝ) * ∑ x : α, (q x).toReal * r x := by
    simp only [mix_apply_toReal hab p q, add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]
  have hent := mul_lt_mul_of_pos_left
    (add_mul_weightedEntropyReal_lt_mix hw ha hb hab hpq) hβ
  rw [weightedEntropyRewardObj_def, weightedEntropyRewardObj_def, weightedEntropyRewardObj_def,
    hrew]
  linarith

private lemma isCompact_probSimplex [Fintype α] :
    IsCompact ({v : α → ℝ | (∀ a, 0 ≤ v a) ∧ ∑ a, v a = 1} : Set (α → ℝ)) := by
  have hbox : IsCompact (Set.univ.pi fun _ : α ↦ Set.Icc (0 : ℝ) 1) :=
    isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hclosed : IsClosed ({v : α → ℝ | (∀ a, 0 ≤ v a) ∧ ∑ a, v a = 1} : Set (α → ℝ)) := by
    have h1 : IsClosed ({v : α → ℝ | ∀ a, 0 ≤ v a} : Set (α → ℝ)) := by
      rw [show ({v : α → ℝ | ∀ a, 0 ≤ v a} : Set (α → ℝ)) = ⋂ a : α, {v | 0 ≤ v a} by
        ext v; simp]
      exact isClosed_iInter fun a ↦ isClosed_le continuous_const (continuous_apply a)
    have h2 : IsClosed ({v : α → ℝ | ∑ a, v a = 1} : Set (α → ℝ)) :=
      isClosed_eq (continuous_finsetSum _ fun a _ ↦ continuous_apply a) continuous_const
    exact h1.inter h2
  refine hbox.of_isClosed_subset hclosed fun v hv a _ ↦ ?_
  refine ⟨hv.1 a, ?_⟩
  calc v a ≤ ∑ b : α, v b := Finset.single_le_sum (fun b _ ↦ hv.1 b) (Finset.mem_univ a)
    _ = 1 := hv.2

/-- **Existence and uniqueness of the weighted-entropy regularized reward maximizer**: on any
finite nonempty type $\alpha$ with strictly positive weights $w > 0$ and $\beta > 0$, there is a
unique probability mass function $p^\star$ maximizing $J_{w, r, \beta}$. -/
theorem existsUnique_isMax_weightedEntropyRewardObj [Fintype α] [Nonempty α]
    {w : α → ℝ} (hw : ∀ a, 0 < w a) (r : α → ℝ) {β : ℝ} (hβ : 0 < β) :
    ∃! pStar : PMF α, ∀ p : PMF α,
      weightedEntropyRewardObj w r β p ≤ weightedEntropyRewardObj w r β pStar := by
  classical
  let S : Set (α → ℝ) := {v : α → ℝ | (∀ a, 0 ≤ v a) ∧ ∑ a, v a = 1}
  have hS_ne : S.Nonempty := by
    obtain ⟨a₀⟩ := ‹Nonempty α›
    refine ⟨fun a ↦ if a = a₀ then 1 else 0, fun a ↦ by dsimp only; split_ifs <;> norm_num, ?_⟩
    simp
  let F : (α → ℝ) → ℝ := fun v ↦
    ∑ a : α, v a * r a + β * ∑ a : α, w a * Real.negMulLog (v a)
  have hF_cont : Continuous F :=
    (continuous_finsetSum _ fun a _ ↦ (continuous_apply a).mul continuous_const).add
      (continuous_const.mul <|
        continuous_finsetSum _ fun a _ ↦
          continuous_const.mul (Real.continuous_negMulLog.comp (continuous_apply a)))
  obtain ⟨vStar, hvStar_mem, hvStar_max⟩ :=
    isCompact_probSimplex.exists_isMaxOn hS_ne hF_cont.continuousOn
  have hvStar_sum : ∑ a : α, ENNReal.ofReal (vStar a) = 1 := by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun a _ ↦ hvStar_mem.1 a), hvStar_mem.2,
      ENNReal.ofReal_one]
  let pStar : PMF α := PMF.ofFintype (fun a ↦ ENNReal.ofReal (vStar a)) hvStar_sum
  have hpStar_obj : weightedEntropyRewardObj w r β pStar = F vStar := by
    rw [weightedEntropyRewardObj_def,
      weightedEntropyReal_ofFintype_ofReal w vStar hvStar_mem.1 hvStar_sum]
    congr 1
    exact Finset.sum_congr rfl fun a _ ↦ by
      rw [PMF.ofFintype_apply, ENNReal.toReal_ofReal (hvStar_mem.1 a)]
  refine ⟨pStar, fun p ↦ ?_, fun q hq ↦ ?_⟩
  · have hvp_mem : (fun a ↦ (p a).toReal) ∈ S :=
      ⟨fun a ↦ ENNReal.toReal_nonneg, p.sum_toReal_eq_one⟩
    have hp_obj : weightedEntropyRewardObj w r β p = F (fun a ↦ (p a).toReal) := by
      rw [weightedEntropyRewardObj_def, weightedEntropyReal_def]
    rw [hp_obj, hpStar_obj]
    exact hvStar_max hvp_mem
  · by_contra hne
    have hhalf : (2⁻¹ : ℝ≥0) + 2⁻¹ = 1 := by ext; norm_num
    have hpos : (0 : ℝ≥0) < 2⁻¹ := by norm_num
    have hstrict :=
      weightedEntropyRewardObj_strictConcave_mix hw r hβ hpos hpos hhalf hne
    have hq_le : weightedEntropyRewardObj w r β q ≤ weightedEntropyRewardObj w r β pStar := by
      have hp_mem : (fun a ↦ (q a).toReal) ∈ S :=
        ⟨fun a ↦ ENNReal.toReal_nonneg, q.sum_toReal_eq_one⟩
      have hq_obj : weightedEntropyRewardObj w r β q = F (fun a ↦ (q a).toReal) := by
        rw [weightedEntropyRewardObj_def, weightedEntropyReal_def]
      rw [hq_obj, hpStar_obj]
      exact hvStar_max hp_mem
    have hp_le : weightedEntropyRewardObj w r β pStar ≤ weightedEntropyRewardObj w r β q :=
      hq pStar
    have hm_le :
        weightedEntropyRewardObj w r β (q.mix hhalf pStar) ≤ weightedEntropyRewardObj w r β q :=
      hq (q.mix hhalf pStar)
    have hhalf_r : ((2⁻¹ : ℝ≥0) : ℝ) = 2⁻¹ := by norm_num
    rw [hhalf_r] at hstrict
    linarith

private lemma negMulLog_sub_ge_mul_log_half {pb t : ℝ} (hpb : 0 < pb) (ht : 0 < t)
    (ht_le : t ≤ pb / 2) :
    t * Real.log (pb / 2) ≤ Real.negMulLog (pb - t) - Real.negMulLog pb := by
  have hsub_pos : 0 < pb - t := by linarith
  have hhalf_pos : 0 < pb / 2 := half_pos hpb
  have hlog₁ : Real.log (pb - t) ≤ Real.log pb := Real.log_le_log hsub_pos (by linarith)
  have hlog₂ : Real.log (pb / 2) ≤ Real.log (pb - t) := Real.log_le_log hhalf_pos (by linarith)
  have hid : Real.negMulLog (pb - t) - Real.negMulLog pb =
      pb * (Real.log pb - Real.log (pb - t)) + t * Real.log (pb - t) := by
    rw [Real.negMulLog, Real.negMulLog]; ring
  rw [hid]
  nlinarith

private lemma sum_two_point_perturb [Fintype α] [DecidableEq α] (f : α → ℝ) {a b : α} (hab : a ≠ b)
    (p : PMF α) (t : ℝ) :
    ∑ x : α, (if x = a then (p a).toReal + t else if x = b then (p b).toReal - t
      else (p x).toReal) * f x - ∑ x : α, (p x).toReal * f x = t * (f a - f b) := by
  rw [← Finset.sum_sub_distrib]
  have hterm : ∀ x : α,
      (if x = a then (p a).toReal + t else if x = b then (p b).toReal - t
        else (p x).toReal) * f x - (p x).toReal * f x =
        (if x = a then t * f a else 0) + (if x = b then -(t * f b) else 0) := fun x ↦ by
    by_cases hxa : x = a
    · subst hxa; simp [hab]; ring
    · by_cases hxb : x = b
      · subst hxb; simp [hxa]; ring
      · simp [hxa, hxb]
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  ring

private lemma sum_two_point_perturb_entropy [Fintype α] [DecidableEq α] (w : α → ℝ) {a b : α}
    (hab : a ≠ b) (p : PMF α) (t : ℝ) :
    ∑ x : α, w x * Real.negMulLog
        (if x = a then (p a).toReal + t else if x = b then (p b).toReal - t else (p x).toReal) -
      ∑ x : α, w x * Real.negMulLog (p x).toReal =
      w a * (Real.negMulLog ((p a).toReal + t) - Real.negMulLog (p a).toReal) +
        w b * (Real.negMulLog ((p b).toReal - t) - Real.negMulLog (p b).toReal) := by
  rw [← Finset.sum_sub_distrib]
  have hterm : ∀ x : α,
      w x * Real.negMulLog
          (if x = a then (p a).toReal + t else if x = b then (p b).toReal - t else (p x).toReal) -
        w x * Real.negMulLog (p x).toReal =
        (if x = a then w a * (Real.negMulLog ((p a).toReal + t) - Real.negMulLog (p a).toReal)
          else 0) +
        (if x = b then w b * (Real.negMulLog ((p b).toReal - t) - Real.negMulLog (p b).toReal)
          else 0) := fun x ↦ by
    by_cases hxa : x = a
    · subst hxa; simp [hab]; ring
    · by_cases hxb : x = b
      · subst hxb; simp [hxa]; ring
      · simp [hxa, hxb]
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

private def twoPointTransferPMF [Fintype α] [DecidableEq α] (p : PMF α) {a b : α}
    (hab : a ≠ b) (t : ℝ) (ha : 0 ≤ (p a).toReal + t) (hb : 0 ≤ (p b).toReal - t) :
    PMF α :=
  let v : α → ℝ := fun x ↦
    if x = a then (p a).toReal + t else if x = b then (p b).toReal - t else (p x).toReal
  have hv_nn : ∀ x : α, 0 ≤ v x := fun x ↦ by
    dsimp only [v]
    split_ifs <;> [exact ha; exact hb; exact ENNReal.toReal_nonneg]
  have hv_sum_r : ∑ x : α, v x = 1 := by
    have hdiff := sum_two_point_perturb (fun _ ↦ (1 : ℝ)) hab p t
    simp only [mul_one, sub_self, mul_zero] at hdiff
    linarith [p.sum_toReal_eq_one, hdiff]
  have hv_sum : ∑ x : α, ENNReal.ofReal (v x) = 1 := by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun x _ ↦ hv_nn x), hv_sum_r, ENNReal.ofReal_one]
  PMF.ofFintype (fun x ↦ ENNReal.ofReal (v x)) hv_sum

private lemma twoPointTransferPMF_toReal [Fintype α] [DecidableEq α] (p : PMF α) {a b : α}
    (hab : a ≠ b) (t : ℝ) (ha : 0 ≤ (p a).toReal + t) (hb : 0 ≤ (p b).toReal - t)
    (x : α) :
    (twoPointTransferPMF p hab t ha hb x).toReal =
      if x = a then (p a).toReal + t else if x = b then (p b).toReal - t else (p x).toReal := by
  rw [twoPointTransferPMF, PMF.ofFintype_apply, ENNReal.toReal_ofReal]
  dsimp only
  split_ifs <;> [exact ha; exact hb; exact ENNReal.toReal_nonneg]

private lemma weightedEntropyRewardObj_twoPointTransferPMF_sub [Fintype α] [DecidableEq α]
    (w r : α → ℝ) (β : ℝ) (p : PMF α) {a b : α} (hab : a ≠ b) (t : ℝ)
    (ha : 0 ≤ (p a).toReal + t) (hb : 0 ≤ (p b).toReal - t) :
    weightedEntropyRewardObj w r β (twoPointTransferPMF p hab t ha hb) -
        weightedEntropyRewardObj w r β p =
      t * (r a - r b) +
        β * (w a * (Real.negMulLog ((p a).toReal + t) - Real.negMulLog (p a).toReal) +
          w b * (Real.negMulLog ((p b).toReal - t) - Real.negMulLog (p b).toReal)) := by
  rw [weightedEntropyRewardObj_def, weightedEntropyRewardObj_def,
    weightedEntropyReal_def, weightedEntropyReal_def]
  simp_rw [twoPointTransferPMF_toReal p hab t ha hb]
  have hrew := sum_two_point_perturb r hab p t
  have hent := sum_two_point_perturb_entropy w hab p t
  calc ∑ x : α, (if x = a then (p a).toReal + t else if x = b then (p b).toReal - t
          else (p x).toReal) * r x +
        β * ∑ x : α, w x * Real.negMulLog (if x = a then (p a).toReal + t
          else if x = b then (p b).toReal - t else (p x).toReal) -
        (∑ x : α, (p x).toReal * r x + β * ∑ x : α, w x * Real.negMulLog (p x).toReal)
      = (∑ x : α, (if x = a then (p a).toReal + t else if x = b then (p b).toReal - t
            else (p x).toReal) * r x - ∑ x : α, (p x).toReal * r x) +
          β * (∑ x : α, w x * Real.negMulLog (if x = a then (p a).toReal + t
              else if x = b then (p b).toReal - t else (p x).toReal) -
            ∑ x : α, w x * Real.negMulLog (p x).toReal) := by ring
    _ = t * (r a - r b) +
          β * (w a * (Real.negMulLog ((p a).toReal + t) - Real.negMulLog (p a).toReal) +
            w b * (Real.negMulLog ((p b).toReal - t) - Real.negMulLog (p b).toReal)) := by
        rw [hrew, hent]

/-- **Strict positivity of the maximizer**: every probability mass function $p^\star$ maximizing
$J_{w, r, \beta}$ with strictly positive weights $w > 0$ and $\beta > 0$ places strictly positive
mass on every outcome $a \in \alpha$. -/
theorem isMax_weightedEntropyRewardObj_pos [Fintype α] {w : α → ℝ} (hw : ∀ a, 0 < w a)
    {r : α → ℝ} {β : ℝ} (hβ : 0 < β) {pStar : PMF α}
    (hmax : ∀ p : PMF α, weightedEntropyRewardObj w r β p ≤ weightedEntropyRewardObj w r β pStar)
    (a : α) :
    0 < (pStar a).toReal := by
  classical
  by_contra hnot
  have hpa0 : (pStar a).toReal = 0 :=
    le_antisymm (le_of_not_gt hnot) ENNReal.toReal_nonneg
  have hex : ∃ b : α, 0 < (pStar b).toReal := by
    by_contra hall
    push Not at hall
    have hsum_le : ∑ x : α, (pStar x).toReal ≤ 0 :=
      Finset.sum_nonpos fun x _ ↦ hall x
    linarith [pStar.sum_toReal_eq_one]
  obtain ⟨b, hpb⟩ := hex
  have hab : a ≠ b := fun h ↦ by subst h; linarith
  set pb : ℝ := (pStar b).toReal
  set c : ℝ := β * w a
  have hc : 0 < c := mul_pos hβ (hw a)
  set C : ℝ := r a - r b + β * w b * Real.log (pb / 2)
  set t : ℝ := min (pb / 2) (Real.exp (C / c - 1))
  have ht_pos : 0 < t := lt_min (half_pos hpb) (Real.exp_pos _)
  have ht_le_half : t ≤ pb / 2 := min_le_left _ _
  have ht_le_exp : t ≤ Real.exp (C / c - 1) := min_le_right _ _
  let pt : PMF α := twoPointTransferPMF pStar hab t (by linarith) (by linarith)
  have hdiff_obj :
      weightedEntropyRewardObj w r β pt - weightedEntropyRewardObj w r β pStar =
        t * (r a - r b) +
          β * (w a * Real.negMulLog t + w b * (Real.negMulLog (pb - t) - Real.negMulLog pb)) := by
    have hsub := weightedEntropyRewardObj_twoPointTransferPMF_sub w r β pStar hab t
      (by linarith) (by linarith)
    change weightedEntropyRewardObj w r β pt - weightedEntropyRewardObj w r β pStar = _ at hsub
    rw [hpa0, zero_add, Real.negMulLog_zero, sub_zero] at hsub
    exact hsub
  have hlog_t : Real.log t ≤ C / c - 1 := by
    calc Real.log t ≤ Real.log (Real.exp (C / c - 1)) := Real.log_le_log ht_pos ht_le_exp
      _ = C / c - 1 := Real.log_exp _
  have hclog : c * Real.log t < C := by
    have h1 := mul_le_mul_of_nonneg_left hlog_t hc.le
    have h2 : c * (C / c - 1) = C - c := by field_simp [hc.ne']
    linarith
  have hbound_b := negMulLog_sub_ge_mul_log_half hpb ht_pos ht_le_half
  have hβwb : 0 < β * w b := mul_pos hβ (hw b)
  have hstep : t * (C - c * Real.log t) ≤
      weightedEntropyRewardObj w r β pt - weightedEntropyRewardObj w r β pStar := by
    rw [hdiff_obj, Real.negMulLog]
    have hmul := mul_le_mul_of_nonneg_left hbound_b hβwb.le
    dsimp only [C, c]
    linarith
  have hpos_gap : 0 < t * (C - c * Real.log t) := mul_pos ht_pos (by linarith)
  linarith [hmax pt]

/-- **First-order reward-gap identity**: at any maximizer $p^\star$ of $J_{w, r, \beta}$ with
strictly positive weights $w > 0$ and $\beta > 0$, every pair of outcomes $a, b \in \alpha$
satisfies
$r(a) - r(b) = \beta \bigl(w(a) \log p^\star(a) - w(b) \log p^\star(b) + w(a) - w(b)\bigr)$. -/
theorem isMax_weightedEntropyRewardObj_reward_gap [Fintype α] {w : α → ℝ} (hw : ∀ a, 0 < w a)
    {r : α → ℝ} {β : ℝ} (hβ : 0 < β) {pStar : PMF α}
    (hmax : ∀ p : PMF α, weightedEntropyRewardObj w r β p ≤ weightedEntropyRewardObj w r β pStar)
    (a b : α) :
    r a - r b =
      β * (w a * Real.log (pStar a).toReal - w b * Real.log (pStar b).toReal + (w a - w b)) := by
  classical
  by_cases hab : a = b
  · subst hab; simp
  have hpa : 0 < (pStar a).toReal := isMax_weightedEntropyRewardObj_pos hw hβ hmax a
  have hpb : 0 < (pStar b).toReal := isMax_weightedEntropyRewardObj_pos hw hβ hmax b
  set pa : ℝ := (pStar a).toReal
  set pb : ℝ := (pStar b).toReal
  let g : ℝ → ℝ := fun t ↦
    (pa + t) * r a + (pb - t) * r b +
      β * (w a * Real.negMulLog (pa + t) + w b * Real.negMulLog (pb - t))
  have hloc : IsLocalMax g 0 := by
    refine Filter.eventually_of_mem (Ioo_mem_nhds (neg_lt_zero.2 hpa) hpb) fun t ht ↦ ?_
    let pt : PMF α := twoPointTransferPMF pStar hab t (by linarith [ht.1]) (by linarith [ht.2])
    have hsub := weightedEntropyRewardObj_twoPointTransferPMF_sub w r β pStar hab t
      (by linarith [ht.1]) (by linarith [ht.2])
    change weightedEntropyRewardObj w r β pt - weightedEntropyRewardObj w r β pStar = _ at hsub
    have hdiff_obj :
        weightedEntropyRewardObj w r β pt - weightedEntropyRewardObj w r β pStar = g t - g 0 := by
      dsimp only [g]
      rw [add_zero, sub_zero, hsub]
      ring
    linarith [hmax pt]
  have hd_add : HasDerivAt (fun t : ℝ ↦ pa + t) 1 0 :=
    (hasDerivAt_const_add_iff pa).2 (hasDerivAt_id (0 : ℝ))
  have hd_sub : HasDerivAt (fun t : ℝ ↦ pb - t) (-1) 0 :=
    (hasDerivAt_id (0 : ℝ)).const_sub pb
  have hd_ra : HasDerivAt (fun t : ℝ ↦ (pa + t) * r a) (1 * r a) 0 :=
    hd_add.mul_const (r a)
  have hd_rb : HasDerivAt (fun t : ℝ ↦ (pb - t) * r b) (-1 * r b) 0 :=
    hd_sub.mul_const (r b)
  have hd_na : HasDerivAt (fun t : ℝ ↦ Real.negMulLog (pa + t)) ((-Real.log pa - 1) * 1) 0 :=
    (Real.hasDerivAt_negMulLog hpa.ne').comp_of_eq 0 hd_add (by ring)
  have hd_nb : HasDerivAt (fun t : ℝ ↦ Real.negMulLog (pb - t)) ((-Real.log pb - 1) * (-1)) 0 :=
    (Real.hasDerivAt_negMulLog hpb.ne').comp_of_eq 0 hd_sub (by ring)
  have hd_g : HasDerivAt g
      ((1 * r a + -1 * r b) +
        β * (w a * ((-Real.log pa - 1) * 1) + w b * ((-Real.log pb - 1) * (-1)))) 0 :=
    (hd_ra.fun_add hd_rb).fun_add
      (((hd_na.const_mul (w a)).fun_add (hd_nb.const_mul (w b))).const_mul β)
  have hzero :
      (1 * r a + -1 * r b) +
        β * (w a * ((-Real.log pa - 1) * 1) + w b * ((-Real.log pb - 1) * (-1))) = 0 := by
    rw [← hd_g.deriv]
    exact hloc.deriv_eq_zero
  linarith

end RegularizedRewardMaximization

section Witnesses

/-- **Sharpness of the length-entropy term**: for every positive vocabulary size $V \ge 1$, there
exists a length-graded alphabet of maximum length $L = 2$ with at most $V^k$ strings of length
$k \in \{1, 2\}$ (attained with equality) and a probability mass function $p$ whose inverse-length
weighted entropy equals $\log V + \frac{3}{4} \log 2 > \log V$, demonstrating that $\log V$ alone
is not an upper bound and that the $+\log L$ term is necessary. -/
theorem exists_weightedEntropyReal_inv_len_gt_log_vocab (V : ℕ) (hV : 0 < V) :
    ∃ (len : Fin V ⊕ Fin (V ^ 2) → ℕ) (p : PMF (Fin V ⊕ Fin (V ^ 2))),
      (∀ a, 1 ≤ len a) ∧ (∀ a, len a ≤ 2) ∧
      (∀ k ∈ Finset.Icc 1 2, (Finset.univ.filter (fun a ↦ len a = k)).card ≤ V ^ k) ∧
      weightedEntropyReal (fun a ↦ (len a : ℝ)⁻¹) p = Real.log V + (3 / 4 : ℝ) * Real.log 2 ∧
      Real.log V < weightedEntropyReal (fun a ↦ (len a : ℝ)⁻¹) p := by
  classical
  let len : Fin V ⊕ Fin (V ^ 2) → ℕ := Sum.elim (fun _ ↦ 1) (fun _ ↦ 2)
  have hV_r : (0 : ℝ) < (V : ℝ) := Nat.cast_pos.2 hV
  have hV2_r : (0 : ℝ) < (V : ℝ) ^ 2 := sq_pos_of_pos hV_r
  let v : Fin V ⊕ Fin (V ^ 2) → ℝ :=
    Sum.elim (fun _ ↦ (2 * (V : ℝ))⁻¹) (fun _ ↦ (2 * (V : ℝ) ^ 2)⁻¹)
  have hv_nn : ∀ a, 0 ≤ v a := fun a ↦ by
    cases a <;> dsimp only [v, Sum.elim] <;> positivity
  have hv_sum_r : ∑ a : Fin V ⊕ Fin (V ^ 2), v a = 1 := by
    rw [Fintype.sum_sum_type]
    simp only [v, Sum.elim_inl, Sum.elim_inr, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_pow]
    field_simp [hV_r.ne']
    ring
  have hv_sum : ∑ a : Fin V ⊕ Fin (V ^ 2), ENNReal.ofReal (v a) = 1 := by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun a _ ↦ hv_nn a), hv_sum_r, ENNReal.ofReal_one]
  let p : PMF (Fin V ⊕ Fin (V ^ 2)) := PMF.ofFintype (fun a ↦ ENNReal.ofReal (v a)) hv_sum
  have hval : weightedEntropyReal (fun a ↦ (len a : ℝ)⁻¹) p =
      Real.log V + (3 / 4 : ℝ) * Real.log 2 := by
    rw [weightedEntropyReal_ofFintype_ofReal _ v hv_nn hv_sum, Fintype.sum_sum_type]
    simp only [len, v, Sum.elim_inl, Sum.elim_inr, Nat.cast_one, inv_one, one_mul, Nat.cast_ofNat,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow]
    rw [Real.negMulLog, Real.negMulLog, Real.log_inv, Real.log_inv,
      Real.log_mul (by norm_num) hV_r.ne', Real.log_mul (by norm_num) hV2_r.ne',
      Real.log_pow (V : ℝ) 2]
    push_cast
    field_simp [hV_r.ne']
    ring
  refine ⟨len, p, fun a ↦ by cases a <;> simp [len], fun a ↦ by cases a <;> simp [len], ?_,
    hval, ?_⟩
  · intro k hk
    have hk_cases : k = 1 ∨ k = 2 := by
      have := Finset.mem_Icc.1 hk
      omega
    rcases hk_cases with rfl | rfl
    · have hfilt : Finset.univ.filter (fun a : Fin V ⊕ Fin (V ^ 2) ↦ len a = 1) =
          Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩ := by
        ext a; cases a <;> simp [len]
      rw [hfilt, Finset.card_map, Finset.card_univ, Fintype.card_fin, pow_one]
    · have hfilt : Finset.univ.filter (fun a : Fin V ⊕ Fin (V ^ 2) ↦ len a = 2) =
          Finset.univ.map ⟨Sum.inr, Sum.inr_injective⟩ := by
        ext a; cases a <;> simp [len]
      rw [hfilt, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  · rw [hval]
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    linarith

/-- **Non-degenerate weighted-entropy reward maximization witness**: on `Fin 2` with unequal
positive weights $w = (1, 2)$, rewards $r = (0, 1)$, and $\beta = 1$, there exists a unique
maximizer $p^\star$, which is strictly positive and satisfies the exact reward-gap identity. -/
private theorem exists_weightedEntropyRewardObj_max_witness :
    ∃ pStar : PMF (Fin 2),
      (∀ p : PMF (Fin 2),
        weightedEntropyRewardObj ![1, 2] ![0, 1] 1 p ≤
          weightedEntropyRewardObj ![1, 2] ![0, 1] 1 pStar) ∧
      (∀ q : PMF (Fin 2),
        (∀ p : PMF (Fin 2),
          weightedEntropyRewardObj ![1, 2] ![0, 1] 1 p ≤
            weightedEntropyRewardObj ![1, 2] ![0, 1] 1 q) → q = pStar) ∧
      (∀ a : Fin 2, 0 < (pStar a).toReal) ∧
      ((0 : ℝ) - 1 =
        (1 : ℝ) * Real.log (pStar 0).toReal - (2 : ℝ) * Real.log (pStar 1).toReal + (1 - 2)) := by
  have hw : ∀ a : Fin 2, 0 < (![(1 : ℝ), 2] a) := by
    intro a; fin_cases a <;> norm_num
  obtain ⟨pStar, hmax, huniq⟩ :=
    existsUnique_isMax_weightedEntropyRewardObj hw ![0, 1] (show (0 : ℝ) < 1 by norm_num)
  have hpos := fun a ↦ isMax_weightedEntropyRewardObj_pos hw (show (0 : ℝ) < 1 by norm_num) hmax a
  have hgap := isMax_weightedEntropyRewardObj_reward_gap hw (show (0 : ℝ) < 1 by norm_num) hmax 0 1
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hgap
  rw [one_mul] at hgap
  exact ⟨pStar, hmax, huniq, hpos, hgap⟩

end Witnesses

end PaperLib.InformationTheory

end
