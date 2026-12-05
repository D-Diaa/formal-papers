module

public import PaperLib.Analysis.QCalculus.Airy
public import PaperLib.Combinatorics.Enumerative.DyckArea
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.RCLike.Sqrt
public import Mathlib.Combinatorics.Enumerative.Catalan.Basic
public import Mathlib.Combinatorics.Enumerative.Partition.Basic
public import Mathlib.Combinatorics.Enumerative.Pentagonal.EulerFunction
public import Mathlib.RingTheory.PowerSeries.Substitution

import PaperLib.Combinatorics.Enumerative.WeightedPartitionAnalytic
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.SqrtDeriv
import Mathlib.Analysis.Normed.Ring.InfiniteProd
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.NumberTheory.ModularForms.Discriminant
import Mathlib.Tactic
import TauCeti.Analysis.Complex.Sqrt
import TauCeti.Analysis.SpecialFunctions.Pow.Complex
import TauCeti.NumberTheory.ModularForms.DedekindEta.Basic

/-!
# Staircase Co-Area Partitions, Area $q$-Catalan Polynomials, and $q$-Hypergeometric Asymptotics

Staircase co-area partition embedding on Dyck paths, Carlitz--Riordan area $q$-Catalan polynomials
$C_N(q)$, basic hypergeometric meromorphic continuation for $\lVert q \rVert < 1$, and
Fürlinger--Hofbauer / Watson modular asymptotics for $q > 1$:

1. **Staircase co-area embedding (`DyckWord`)**: `coareaSeq`, co-area identity, staircase
   bijection, and `coareaPartition`.
2. **Area $q$-Catalan polynomials (`Combinatorics`)**: `qCatalan`, `qCatalanPoly`, first-return
   recurrence, `qCatalanSeries`, and analytic $q = 1$ generating function `catalanGF`.
3. **Basic hypergeometric series**: `qCatalanHypergeom`, bridge to `PaperLib.QCalculus.ramanujanAq`,
   three-term $q$-shift, and meromorphic continuation on zero-free open discs.
4. **Watson modular identity and $q > 1$ asymptotic**: `eulerFunction` reciprocity,
   `inv_eulerFunction_exp_neg_eq`, Watson's $t \to 0^+$ asymptotic, and
   `qCatalan_isEquivalent_of_one_lt`.

## Main declarations

* `DyckWord.coareaSeq`, `DyckWord.coareaSeq_sum_add_area`, `DyckWord.coareaSeq_injective`,
  `DyckWord.exists_dyckWord_of_staircase`, `DyckWord.coareaPartition`,
  `DyckWord.coareaPartition_injOn_semilength`, `DyckWord.mem_image_coareaPartition_of_lt`.
* `Combinatorics.qCatalan`, `Combinatorics.qCatalanPoly`, `Combinatorics.qCatalan_succ`,
  `Combinatorics.qCatalan_one_right`, `Combinatorics.qCatalanSeries`,
  `Combinatorics.qCatalanSeries_functional_eq`, `Combinatorics.catalanGF`,
  `Combinatorics.hasSum_qCatalan_one`.
* `Combinatorics.qCatalanHypergeom`, `Combinatorics.qCatalanHypergeom_eq_ramanujanAq`,
  `Combinatorics.differentiable_qCatalanHypergeom`, `Combinatorics.im_qCatalanHypergeom_ofReal`,
  `Combinatorics.qCatalanHypergeom_shift`, `Combinatorics.ne_zero_of_qCatalanHypergeom_eq_zero`,
  `Combinatorics.hasSum_qCatalan_of_norm_lt_one`.
* `Combinatorics.summable_card_partition_mul_pow`, `Combinatorics.eulerFunction_pos_of_lt_one`,
  `Combinatorics.inv_eulerFunction_exp_neg_eq`,
  `Combinatorics.isEquivalent_inv_eulerFunction_exp_neg`,
  `Combinatorics.qCatalan_isEquivalent_of_one_lt`.

`\label{qcatalan:thm:staircase}`, `\label{qcatalan:def:qcatalan}`,
`\label{qcatalan:thm:recurrence-gf}`, `\label{qcatalan:thm:hypergeom}`,
`\label{qcatalan:thm:furlinger-watson}`; L. Carlitz and J. Riordan, Duke Math. J. 31 (1964),
371--388; J. Fürlinger and J. Hofbauer, J. Combin. Theory Ser. A 40 (1985), 248--264; G. E.
Andrews, *The Theory of Partitions* (1998), Ch. 7; G. N. Watson, J. London Math. Soc. 11 (1936),
55--80.
-/

public section

namespace DyckWord
section StaircaseEmbedding

/-- Non-decreasing staircase sequence counting down-steps before each up-step in `p`. -/
def coareaSeq (p : DyckWord) : List ℕ :=
  if _ : p = 0 then [] else (0 :: p.insidePart.coareaSeq) ++
    p.outsidePart.coareaSeq.map (· + (p.insidePart.semilength + 1))
termination_by p.semilength
decreasing_by · exact semilength_insidePart_lt ‹_›
              · exact semilength_outsidePart_lt ‹_›

/-- Definitional unfolding lemma for `DyckWord.coareaSeq`. -/
theorem coareaSeq_def (p : DyckWord) : p.coareaSeq = if p = 0 then [] else
    (0 :: p.insidePart.coareaSeq) ++
      p.outsidePart.coareaSeq.map (· + (p.insidePart.semilength + 1)) := by
  rw [coareaSeq]; split_ifs <;> rfl

@[simp] theorem coareaSeq_zero : coareaSeq 0 = [] := by rw [coareaSeq_def]; simp

@[simp] theorem coareaSeq_nest (p : DyckWord) : p.nest.coareaSeq = 0 :: p.coareaSeq := by
  rw [coareaSeq_def]; simp [nest_ne_zero]

@[simp] theorem coareaSeq_add (p q : DyckWord) :
    (p + q).coareaSeq = p.coareaSeq ++ q.coareaSeq.map (· + p.semilength) := by
  by_cases hp : p = 0
  · subst hp; simp
  · have hpq : p + q ≠ 0 := fun h ↦ hp (add_eq_zero.mp h).1
    have _hlt := semilength_outsidePart_lt hp
    rw [coareaSeq_def (p + q)]
    simp only [hpq, ↓reduceIte, insidePart_add hp, outsidePart_add hp,
      coareaSeq_add p.outsidePart q]
    rw [coareaSeq_def p]; simp only [hp, ↓reduceIte]
    have hlen : p.semilength = p.outsidePart.semilength + (p.insidePart.semilength + 1) := by
      have h := semilength_insidePart_add_semilength_outsidePart_add_one hp; omega
    simp only [List.cons_append, List.append_assoc, List.map_append, List.map_map,
      Function.comp_def, add_assoc, ← hlen]
termination_by p.semilength

@[simp] theorem length_coareaSeq (p : DyckWord) : p.coareaSeq.length = p.semilength := by
  by_cases hp : p = 0
  · subst hp; simp
  · have _hu := semilength_insidePart_lt hp; have _hv := semilength_outsidePart_lt hp
    rw [← nest_insidePart_add_outsidePart hp, coareaSeq_add, coareaSeq_nest, semilength_add,
      semilength_nest, List.length_append, List.length_cons, List.length_map,
      length_coareaSeq p.insidePart, length_coareaSeq p.outsidePart]
termination_by p.semilength

private lemma sum_map_add_const (l : List ℕ) (c : ℕ) :
    (l.map (· + c)).sum = l.sum + l.length * c := by
  induction l with
  | nil => simp
  | cons _ _ ih => simp only [List.map_cons, List.sum_cons, List.length_cons, ih]; ring

private lemma two_mul_coareaSeq_sum_add_area (p : DyckWord) :
    2 * p.coareaSeq.sum + 2 * p.area + p.semilength = p.semilength ^ 2 := by
  by_cases hp : p = 0
  · subst hp; simp
  · have _hu := semilength_insidePart_lt hp; have _hv := semilength_outsidePart_lt hp
    have ih_u := two_mul_coareaSeq_sum_add_area p.insidePart
    have ih_v := two_mul_coareaSeq_sum_add_area p.outsidePart
    rw [← nest_insidePart_add_outsidePart hp, coareaSeq_add, coareaSeq_nest, area_add, area_nest,
      semilength_add, semilength_nest, List.sum_append, List.sum_cons, zero_add,
      sum_map_add_const, length_coareaSeq]
    linear_combination ih_u + ih_v
termination_by p.semilength

/-- Co-area identity: `∑_{j=0}^{N-1} d_j(w) + a(w) = choose N 2`. -/
theorem coareaSeq_sum_add_area (p : DyckWord) :
    p.coareaSeq.sum + p.area = Nat.choose p.semilength 2 := by
  have h1 := two_mul_coareaSeq_sum_add_area p
  have h2 : 2 * Nat.choose p.semilength 2 + p.semilength = p.semilength ^ 2 := by
    rcases p.semilength with _ | n; · simp
    have hc : 2 * Nat.choose (n + 1) 2 = (n + 1) * n := by
      rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self (n + 1)).two_dvd,
        Nat.add_sub_cancel]
    nlinarith
  omega

/-- Every entry `d_j(w)` satisfies `d_j(w) ≤ j`. -/
theorem coareaSeq_getElem_le (p : DyckWord) (j : ℕ) (hj : j < p.coareaSeq.length) :
    p.coareaSeq[j] ≤ j := by
  induction p using firstReturnRec generalizing j with
  | h0 => simp at hj
  | hstep u v ih_u ih_v =>
    simp only [coareaSeq_add, coareaSeq_nest, List.length_append, List.length_cons,
      List.length_map, length_coareaSeq] at hj ⊢
    by_cases hjr : j < u.semilength + 1
    · rw [List.getElem_append_left (by simp; omega)]
      rcases j with _ | j'; · simp
      simp only [List.getElem_cons_succ]; have := ih_u j' (by simp; omega); omega
    · rw [List.getElem_append_right (by simp; omega), List.getElem_map]
      simp only [List.length_cons, length_coareaSeq, semilength_nest]
      have := ih_v (j - (u.semilength + 1)) (by simp; omega); omega

/-- The staircase sequence `coareaSeq p` is monotonically non-decreasing. -/
theorem coareaSeq_sorted (p : DyckWord) : p.coareaSeq.Pairwise (· ≤ ·) := by
  induction p using firstReturnRec with
  | h0 => simp
  | hstep u v ih_u ih_v =>
    rw [coareaSeq_add, coareaSeq_nest, List.pairwise_append]
    refine ⟨List.pairwise_cons.mpr ⟨fun _ _ ↦ Nat.zero_le _, ih_u⟩,
      List.pairwise_map.mpr (ih_v.imp fun {_ _} hxy ↦ Nat.add_le_add_right hxy _), ?_⟩
    intro x hx y hy; obtain ⟨_, _, rfl⟩ := List.mem_map.mp hy
    rcases List.mem_cons.mp hx with rfl | hx'; · omega
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx'
    have := coareaSeq_getElem_le u j hj; rw [length_coareaSeq] at hj; rw [semilength_nest]; omega

private lemma eq_of_coareaSeq_eq_lt_false (up vp uq vq : DyckWord)
    (hpq : (0 :: up.coareaSeq) ++ vp.coareaSeq.map (· + (up.semilength + 1)) =
      (0 :: uq.coareaSeq) ++ vq.coareaSeq.map (· + (uq.semilength + 1)))
    (hlt : up.semilength < uq.semilength) : False := by
  set rp := up.semilength; set i := rp + 1
  have hi_q : i < (0 :: uq.coareaSeq).length := by simp [i, length_coareaSeq]; omega
  have hlen_p : (0 :: up.coareaSeq).length = i := by simp [i, rp, length_coareaSeq]
  have hlen_tot := congrArg List.length hpq
  simp only [List.length_append, List.length_cons, List.length_map, length_coareaSeq] at hlen_tot
  have hi_pv : i - (0 :: up.coareaSeq).length < (vp.coareaSeq.map (· + (rp + 1))).length := by
    simp [hlen_p]; omega
  have hget := congrArg (fun l : List ℕ ↦ l[i]?) hpq
  rw [List.getElem?_append_right (by omega), List.getElem?_eq_getElem hi_pv,
    List.getElem?_append_left hi_q, List.getElem?_eq_getElem hi_q] at hget
  simp only [Option.some.injEq, List.getElem_map, hlen_p, i, List.getElem_cons_succ] at hget
  have := coareaSeq_getElem_le uq rp (by rw [length_coareaSeq]; omega); omega

private lemma eq_of_coareaSeq_eq_aux :
    ∀ n : ℕ, ∀ p q : DyckWord, p.semilength = n → p.coareaSeq = q.coareaSeq → p = q := by
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro p q hpn hpq
    have hlen : p.semilength = q.semilength := by
      rw [← length_coareaSeq p, hpq, length_coareaSeq q]
    by_cases hp : p = 0
    · subst hp; rw [semilength_zero] at hlen
      exact (toList_eq_nil.mp (List.length_eq_zero_iff.mp
        (by rw [← two_mul_semilength_eq_length, ← hlen]))).symm
    · have hq : q ≠ 0 := fun h ↦ hp (toList_eq_nil.mp (List.length_eq_zero_iff.mp
        (by subst h; rw [semilength_zero] at hlen; rw [← two_mul_semilength_eq_length, hlen])))
      have hlt_pu := semilength_insidePart_lt hp; have hlt_pv := semilength_outsidePart_lt hp
      rw [← nest_insidePart_add_outsidePart hp, ← nest_insidePart_add_outsidePart hq] at hpq ⊢
      set up := p.insidePart; set vp := p.outsidePart
      set uq := q.insidePart; set vq := q.outsidePart
      simp only [coareaSeq_add, coareaSeq_nest, semilength_nest] at hpq
      have hr : up.semilength = uq.semilength := by
        rcases Nat.lt_trichotomy up.semilength uq.semilength with hlt | heq | hgt
        · exact absurd hlt (eq_of_coareaSeq_eq_lt_false up vp uq vq hpq)
        · exact heq
        · exact absurd hgt (eq_of_coareaSeq_eq_lt_false uq vq up vp hpq.symm)
      have hleft : 0 :: up.coareaSeq = 0 :: uq.coareaSeq := by
        refine List.ext_getElem (by simp [length_coareaSeq, hr]) fun j hj1 hj2 ↦ ?_
        have h1 := congrArg (fun l : List ℕ ↦ l[j]?) hpq
        rw [List.getElem?_append_left hj1, List.getElem?_append_left hj2,
          List.getElem?_eq_getElem hj1, List.getElem?_eq_getElem hj2] at h1
        exact Option.some.inj h1
      rw [hleft, List.append_cancel_left_eq, hr] at hpq
      have hright' : vp.coareaSeq = vq.coareaSeq :=
        List.map_injective_iff.mpr (fun _ _ h ↦ by omega) hpq
      rw [ih up.semilength (hpn ▸ hlt_pu) up uq rfl (List.cons.inj hleft).2,
        ih vp.semilength (hpn ▸ hlt_pv) vp vq rfl hright']

/-- The map `p ↦ p.coareaSeq` is injective on all Dyck words. -/
theorem coareaSeq_injective : Function.Injective DyckWord.coareaSeq :=
  fun p q hpq ↦ eq_of_coareaSeq_eq_aux p.semilength p q rfl hpq

private lemma staircase_prefix_sub {d : List ℕ} (t : ℕ) (hsort : d.Pairwise (· ≤ ·))
    (ht_lt : ∀ j (hj : j < d.length), 0 < j → j < t → d[j] < j) :
    ((d.take t).drop 1).Pairwise (· ≤ ·) ∧
      ∀ j (hj : j < ((d.take t).drop 1).length), ((d.take t).drop 1)[j] ≤ j := by
  refine ⟨hsort.sublist ((List.drop_sublist 1 _).trans (List.take_sublist t d)), fun j hj ↦ ?_⟩
  simp only [List.length_drop, List.length_take] at hj
  rw [List.getElem_drop, List.getElem_take]
  have := ht_lt (1 + j) (by omega) (by omega) (by omega); omega

private lemma staircase_suffix_sub {d : List ℕ} (hsort : d.Pairwise (· ≤ ·))
    (hle : ∀ j (hj : j < d.length), d[j] ≤ j) (t : ℕ) :
    ((d.drop t).map (· - t)).Pairwise (· ≤ ·) ∧
      ∀ j (hj : j < ((d.drop t).map (· - t)).length), ((d.drop t).map (· - t))[j] ≤ j := by
  refine ⟨List.pairwise_map.mpr ((hsort.sublist (List.drop_sublist t d)).imp
    fun {_ _} hab ↦ Nat.sub_le_sub_right hab t), fun j hj ↦ ?_⟩
  simp only [List.length_map, List.length_drop] at hj
  rw [List.getElem_map, List.getElem_drop]; have := hle (t + j) (by omega); omega

/-- Every non-decreasing list `d : List ℕ` satisfying `d[j] ≤ j` for all `j < d.length` is
realized as `p.coareaSeq` for a Dyck word `p` of semilength `d.length`. -/
theorem exists_dyckWord_of_staircase (d : List ℕ) (hsort : d.Pairwise (· ≤ ·))
    (hle : ∀ j (hj : j < d.length), d[j] ≤ j) :
    ∃ p : DyckWord, p.semilength = d.length ∧ p.coareaSeq = d := by
  rcases Nat.eq_zero_or_pos d.length with h0 | hpos
  · exact ⟨0, by simp [List.eq_nil_of_length_eq_zero h0]⟩
  · have hd0 : d[0] = 0 := Nat.eq_zero_of_le_zero (hle 0 hpos)
    let pred : ℕ → Bool := fun j ↦ decide (0 < j ∧ j ≤ d[j]!)
    let t := (List.range d.length).findIdx pred
    have ht_le : t ≤ d.length := by
      simpa using List.findIdx_le_length (p := pred) (xs := List.range d.length)
    have ht_pos : 0 < t := by
      by_contra h0'; have ht0 : t = 0 := by omega
      have hp0 := List.findIdx_eq (p := pred) (xs := List.range d.length) (i := 0) (by simpa)
      have hpred0 : pred 0 = true := by simpa using (hp0.mp ht0).1
      simp [pred] at hpred0
    have ht_lt : ∀ j (hj : j < d.length), 0 < j → j < t → d[j] < j := fun j hjlen hj0 hjt ↦ by
      have hnot := List.not_of_lt_findIdx (p := pred) (xs := List.range d.length) hjt
      rw [List.getElem_range] at hnot
      simp only [pred, decide_eq_false_iff_not, not_and, not_le, hjlen,
        List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem, Option.getD_some] at hnot
      exact hnot hj0
    let u_list := (d.take t).drop 1
    obtain ⟨hu_sort, hu_le⟩ := staircase_prefix_sub t hsort ht_lt
    have _hu_lt : u_list.length < d.length := by simp [u_list]; omega
    obtain ⟨u, hu_len, hu_seq⟩ := exists_dyckWord_of_staircase u_list hu_sort hu_le
    have hu_seq_eq : 0 :: u.coareaSeq = d.take t := by
      rw [hu_seq]; refine List.ext_getElem (by simp [u_list]; omega) fun j _ _ ↦ ?_
      rcases j with _ | _ <;> simp [u_list, hd0]
    by_cases htd : t = d.length
    · refine ⟨u.nest, ?_, by rw [coareaSeq_nest, hu_seq_eq, htd, List.take_length]⟩
      simp only [semilength_nest, hu_len, u_list, List.length_drop, List.length_take, htd]; omega
    · have htd_lt : t < d.length := lt_of_le_of_ne ht_le htd
      have hpred_t : pred t = true := by
        have hp_t := List.findIdx_getElem (p := pred) (xs := List.range d.length)
          (w := by simpa using htd_lt)
        simpa only [List.getElem_range] using hp_t
      have ht_ge : t ≤ d[t] := by
        simp only [pred, decide_eq_true_eq] at hpred_t
        have : d[t]! = d[t] := by simp [htd_lt]
        omega
      let v_list := (d.drop t).map (· - t)
      obtain ⟨hv_sort, hv_le⟩ := staircase_suffix_sub hsort hle t
      have _hv_lt : v_list.length < d.length := by simp [v_list]; omega
      obtain ⟨v, hv_len, hv_seq⟩ := exists_dyckWord_of_staircase v_list hv_sort hv_le
      have hu_sem : u.semilength + 1 = t := by
        have := congrArg List.length hu_seq_eq; simp [List.length_take] at this; omega
      refine ⟨u.nest + v, by simp only [semilength_add, semilength_nest, hu_sem, hv_len, v_list,
          List.length_map, List.length_drop]; omega, ?_⟩
      rw [coareaSeq_add, coareaSeq_nest, semilength_nest, hu_seq_eq, hu_sem, hv_seq]
      have hv_eq : ((d.drop t).map (· - t)).map (· + t) = d.drop t := by
        rw [List.map_map]; refine List.ext_getElem (by simp) fun j _ hj2 ↦ ?_
        rw [List.getElem_map, Function.comp_apply, List.getElem_drop]
        rw [List.length_drop] at hj2
        have hge : t ≤ d[t + j] := by
          rcases Nat.eq_zero_or_pos j with rfl | _
          · simpa using ht_ge
          · exact ht_ge.trans
              (List.pairwise_iff_getElem.mp hsort t (t + j) htd_lt (by omega) (by omega))
        omega
      rw [hv_eq, List.take_append_drop]
termination_by d.length

/-- Sum identity `(p.coareaSeq : Multiset ℕ).sum = choose p.semilength 2 - p.area`. -/
theorem coareaSeq_sum_eq (p : DyckWord) :
    (p.coareaSeq : Multiset ℕ).sum = Nat.choose p.semilength 2 - p.area := by
  rw [Multiset.sum_coe]; exact Nat.eq_sub_of_add_eq (coareaSeq_sum_add_area p)

/-- Canonical co-area embedding sending `p` to a partition of size `choose N 2 - a(p)`. -/
def coareaPartition (p : DyckWord) : Σ m : ℕ, Nat.Partition m :=
  ⟨Nat.choose p.semilength 2 - p.area,
    Nat.Partition.ofSums (Nat.choose p.semilength 2 - p.area) (p.coareaSeq : Multiset ℕ)
      (coareaSeq_sum_eq p)⟩

/-- Definitional unfolding lemma for `DyckWord.coareaPartition`. -/
theorem coareaPartition_def (p : DyckWord) : p.coareaPartition =
    ⟨Nat.choose p.semilength 2 - p.area,
      Nat.Partition.ofSums (Nat.choose p.semilength 2 - p.area) (p.coareaSeq : Multiset ℕ)
        (coareaSeq_sum_eq p)⟩ := by rfl

@[simp] theorem coareaPartition_fst (p : DyckWord) :
    (p.coareaPartition).1 = Nat.choose p.semilength 2 - p.area := by rfl

private lemma length_eq_filter_decide_ne_zero_add_count_zero :
    ∀ l : List ℕ, l.length = (l.filter (fun x ↦ decide (x ≠ 0))).length + l.count 0
  | [] => rfl
  | x :: xs => by
    have := length_eq_filter_decide_ne_zero_add_count_zero xs
    rcases eq_or_ne x 0 with rfl | hx
    · rw [List.filter_cons_of_neg (by decide), List.count_cons_self, List.length_cons]; omega
    · rw [List.filter_cons_of_pos (by simpa using hx), List.count_cons_of_ne hx,
        List.length_cons, List.length_cons]; omega

private lemma sorted_list_eq_of_filter_ne_zero {l₁ l₂ : List ℕ}
    (hs₁ : l₁.Pairwise (· ≤ ·)) (hs₂ : l₂.Pairwise (· ≤ ·)) (hlen : l₁.length = l₂.length)
    (hfilt : (l₁ : Multiset ℕ).filter (· ≠ 0) = (l₂ : Multiset ℕ).filter (· ≠ 0)) :
    l₁ = l₂ := by
  have hcount_nz : ∀ x ≠ 0, l₁.count x = l₂.count x := fun x hx ↦ by
    have hc := congrArg (Multiset.count x) hfilt
    simp only [Multiset.count_filter, Multiset.coe_count] at hc
    rwa [ite_eq_left_iff.mpr (fun h ↦ absurd hx h),
      ite_eq_left_iff.mpr (fun h ↦ absurd hx h)] at hc
  have hlen1 := length_eq_filter_decide_ne_zero_add_count_zero l₁
  have hlen2 := length_eq_filter_decide_ne_zero_add_count_zero l₂
  have hfilt1 : (l₁ : Multiset ℕ).filter (· ≠ 0) = ↑(l₁.filter (fun x ↦ decide (x ≠ 0))) :=
    (Multiset.filter_coe (fun x : ℕ ↦ x ≠ 0) l₁).symm
  have hfilt2 : (l₂ : Multiset ℕ).filter (· ≠ 0) = ↑(l₂.filter (fun x ↦ decide (x ≠ 0))) :=
    (Multiset.filter_coe (fun x : ℕ ↦ x ≠ 0) l₂).symm
  have hflen : (l₁.filter (fun x ↦ decide (x ≠ 0))).length =
      (l₂.filter (fun x ↦ decide (x ≠ 0))).length := by
    have hc := congrArg Multiset.card hfilt
    rwa [hfilt1, hfilt2, Multiset.coe_card, Multiset.coe_card] at hc
  refine (List.perm_iff_count.mpr fun x ↦ ?_).eq_of_pairwise
    (fun {_ _} _ _ h1 h2 ↦ Nat.le_antisymm h1 h2) hs₁ hs₂
  rcases eq_or_ne x 0 with rfl | hx; · omega
  exact hcount_nz x hx

/-- On Dyck words of fixed semilength `N`, `DyckWord.coareaPartition` is injective. -/
theorem coareaPartition_injOn_semilength (N : ℕ) :
    Set.InjOn DyckWord.coareaPartition {p : DyckWord | p.semilength = N} := by
  intro p hp q hq hpq
  have hpq' : ((p.coareaPartition).2.parts : Multiset ℕ) = (q.coareaPartition).2.parts :=
    congrArg (fun x : Σ m : ℕ, Nat.Partition m ↦ x.2.parts) hpq
  rw [coareaPartition_def p, coareaPartition_def q] at hpq'; dsimp only at hpq'
  rw [Nat.Partition.ofSums_parts, Nat.Partition.ofSums_parts] at hpq'
  exact coareaSeq_injective
    (sorted_list_eq_of_filter_ne_zero p.coareaSeq_sorted q.coareaSeq_sorted
      (by rw [length_coareaSeq, length_coareaSeq, hp, hq]) hpq')

private lemma list_length_le_sum_of_pos :
    ∀ l : List ℕ, (∀ x ∈ l, 0 < x) → l.length ≤ l.sum
  | [], _ => le_rfl
  | x :: xs, hpos => by
    have := hpos x (by simp)
    have := list_length_le_sum_of_pos xs fun y hy ↦ hpos y (by simp [hy])
    simp only [List.length_cons, List.sum_cons]; omega

private lemma length_mul_le_sum_of_forall_le :
    ∀ (l : List ℕ) (c : ℕ), (∀ x ∈ l, c ≤ x) → l.length * c ≤ l.sum
  | [], _, _ => by simp
  | x :: xs, c, hc => by
    have := hc x (by simp)
    have := length_mul_le_sum_of_forall_le xs c fun y hy ↦ hc y (by simp [hy])
    simp only [List.length_cons, List.sum_cons]; nlinarith

/-- Every integer partition `μ : Nat.Partition m` with `m < N` lies in the image of
`DyckWord.coareaPartition` restricted to Dyck words of semilength `N`. -/
theorem mem_image_coareaPartition_of_lt {N m : ℕ} (hm : m < N) (μ : Nat.Partition m) :
    ∃ p : DyckWord, p.semilength = N ∧ p.coareaPartition = ⟨m, μ⟩ := by
  let L := μ.parts.sort (· ≤ ·)
  have hL_perm : (L : Multiset ℕ) = μ.parts := Multiset.sort_eq μ.parts (· ≤ ·)
  have hL_sort : L.Pairwise (· ≤ ·) := Multiset.pairwise_sort μ.parts (· ≤ ·)
  have hL_pos : ∀ x ∈ L, 0 < x := fun x hx ↦ μ.parts_pos (hL_perm ▸ hx)
  have hL_sum : L.sum = m := by simpa [μ.parts_sum] using congrArg Multiset.sum hL_perm
  have hL_len_le : L.length ≤ m := hL_sum ▸ list_length_le_sum_of_pos L hL_pos
  let z := N - L.length; let d := List.replicate z 0 ++ L
  have hd_len : d.length = N := by simp [d, z]; omega
  have hd_sort : d.Pairwise (· ≤ ·) := List.pairwise_append.mpr
    ⟨List.pairwise_replicate.mpr (Or.inr le_rfl), hL_sort, fun a ha b _ ↦ by
      rw [(List.mem_replicate.mp ha).2]; exact Nat.zero_le b⟩
  have hd_le : ∀ j (hj : j < d.length), d[j] ≤ j := by
    intro j hj; simp only [d, List.length_append, List.length_replicate] at hj ⊢
    by_cases hjz : j < z
    · rw [List.getElem_append_left (by simp [hjz]), List.getElem_replicate]; omega
    · rw [List.getElem_append_right (by simp; omega)]; simp only [List.length_replicate]
      set k := j - z; have hk_len : k < L.length := by omega
      set r := L.length - k; have hr_le : r ≤ N := by omega
      have hj_eq : j = N - r := by omega
      have hr_mul_le : r * L[k] ≤ m := by
        have hsplit := congrArg List.sum (List.take_append_drop k L)
        rw [List.sum_append, hL_sum] at hsplit
        have hlb := length_mul_le_sum_of_forall_le (L.drop k) L[k] fun x hx ↦ by
          obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
          rw [List.getElem_drop]; rw [List.length_drop] at hi
          rcases Nat.eq_zero_or_pos i with rfl | _
          · simp
          · exact List.pairwise_iff_getElem.mp hL_sort k (k + i) hk_len (by omega) (by omega)
        rw [List.length_drop] at hlb; exact hlb.trans (by omega)
      by_contra hgt
      have hmul1 := Nat.mul_le_mul_left r (show N - r + 1 ≤ L[k] by simpa [k, hj_eq] using hgt)
      have hmul2 : N ≤ r * (N - r + 1) := by
        zify [hr_le]; nlinarith [show (1 : ℤ) ≤ r by omega, show (r : ℤ) ≤ N by omega]
      linarith
  obtain ⟨p, hp_len, hp_seq⟩ := exists_dyckWord_of_staircase d hd_sort hd_le
  refine ⟨p, hp_len.trans hd_len, ?_⟩
  have hsum_p : p.coareaSeq.sum = m := by simp [hp_seq, d, hL_sum]
  have harea_p : Nat.choose p.semilength 2 - p.area = m := by
    have := p.coareaSeq_sum_add_area; omega
  rw [coareaPartition_def]; cases harea_p; congr 1; apply Nat.Partition.ext
  simp only [Nat.Partition.ofSums_parts, hp_seq, d]
  have hz_filt : ((List.replicate z (0 : ℕ) : List ℕ) : Multiset ℕ).filter (· ≠ 0) = 0 := by
    ext x; simp only [Multiset.count_filter, Multiset.coe_count, List.count_replicate,
      Multiset.count_zero]; rcases eq_or_ne x 0 with rfl | hx <;> simp [Ne.symm, *]
  rw [← hL_perm, ← Multiset.coe_add, Multiset.filter_add, hz_filt, zero_add,
    Multiset.filter_eq_self.mpr fun y hy ↦ (hL_pos y hy).ne']

end StaircaseEmbedding
end DyckWord

namespace Combinatorics
open Finset DyckWord Filter Asymptotics
open scoped Topology Asymptotics

section QCatalanPolynomials

/-- Carlitz--Riordan area `q`-Catalan polynomial `C_N(q) = ∑_{w ∈ D_N} q^{a(w)}` in `R`. -/
def qCatalan (R : Type*) [CommSemiring R] (N : ℕ) (q : R) : R :=
  ∑ w : {w : DyckWord // w.semilength = N}, q ^ w.1.area

/-- Definitional unfolding lemma for `Combinatorics.qCatalan`. -/
theorem qCatalan_def (R : Type*) [CommSemiring R] (N : ℕ) (q : R) :
    qCatalan R N q = ∑ w : {w : DyckWord // w.semilength = N}, q ^ w.1.area := by rfl

@[simp] theorem qCatalan_zero (R : Type*) [CommSemiring R] (q : R) : qCatalan R 0 q = 1 := by
  rw [qCatalan_def, Finset.sum_eq_single ⟨0, semilength_zero⟩]; · simp
  · intro w _ hw; exact absurd (Subtype.ext (DyckWord.toList_eq_nil.mp
      (List.length_eq_zero_iff.mp (by rw [← w.1.two_mul_semilength_eq_length, w.2])))) hw
  · intro h; exact absurd (Finset.mem_univ _) h

@[simp] theorem map_qCatalan {R S : Type*} [CommSemiring R] [CommSemiring S] (f : R →+* S)
    (N : ℕ) (q : R) : f (qCatalan R N q) = qCatalan S N (f q) := by simp [qCatalan_def]

/-- Carlitz--Riordan area `q`-Catalan polynomial as an integer polynomial in `Polynomial ℤ`. -/
noncomputable def qCatalanPoly (N : ℕ) : Polynomial ℤ := qCatalan (Polynomial ℤ) N Polynomial.X

/-- Definitional unfolding lemma for `Combinatorics.qCatalanPoly`. -/
theorem qCatalanPoly_def (N : ℕ) :
    qCatalanPoly N = qCatalan (Polynomial ℤ) N Polynomial.X := by rfl

@[simp] theorem eval_qCatalanPoly {R : Type*} [CommRing R] (N : ℕ) (q : R) :
    Polynomial.eval q (Polynomial.map (Int.castRingHom R) (qCatalanPoly N)) =
      qCatalan R N q := by
  rw [qCatalanPoly_def, ← Polynomial.coe_mapRingHom, map_qCatalan, Polynomial.coe_mapRingHom,
    Polynomial.map_X, ← Polynomial.coe_evalRingHom, map_qCatalan, Polynomial.coe_evalRingHom,
    Polynomial.eval_X]

private def firstReturnSplitEquiv (N : ℕ) :
    {w : DyckWord // w.semilength = N + 1} ≃ Σ k : Fin (N + 1),
      {u : DyckWord // u.semilength = N - k.1} × {v : DyckWord // v.semilength = k.1} where
  toFun w :=
    have hw_ne : w.1 ≠ 0 := fun h0 ↦ by have h := w.2; rw [h0, semilength_zero] at h; omega
    have _hlen : w.1.insidePart.semilength + w.1.outsidePart.semilength + 1 = N + 1 := by
      rw [semilength_insidePart_add_semilength_outsidePart_add_one hw_ne, w.2]
    ⟨⟨w.1.outsidePart.semilength, by omega⟩,
      ⟨w.1.insidePart, by dsimp; omega⟩, ⟨w.1.outsidePart, rfl⟩⟩
  invFun
    | ⟨k, u, v⟩ => ⟨u.1.nest + v.1, by
        rw [semilength_add, semilength_nest, u.2, v.2]; have := k.isLt; omega⟩
  left_inv w := Subtype.ext (nest_insidePart_add_outsidePart fun h0 ↦ by
    have h := w.2; rw [h0, semilength_zero] at h; omega)
  right_inv
    | ⟨⟨k, _⟩, ⟨u, _⟩, ⟨v, hv⟩⟩ => by
      have hin : (u.nest + v).insidePart = u := by
        rw [insidePart_add nest_ne_zero, insidePart_nest]
      have hout : (u.nest + v).outsidePart = v := by
        rw [outsidePart_add nest_ne_zero, outsidePart_nest, zero_add]
      have hk_eq : (u.nest + v).outsidePart.semilength = k := by rw [hout, hv]
      cases hk_eq; simp only [hin, hout]

/-- First-return recurrence `C_{N+1}(q) = ∑_{k=0}^N q^{N - k} * C_k(q) * C_{N - k}(q)`. -/
theorem qCatalan_succ (R : Type*) [CommSemiring R] (N : ℕ) (q : R) :
    qCatalan R (N + 1) q =
      ∑ k ∈ Finset.range (N + 1), q ^ (N - k) * qCatalan R k q * qCatalan R (N - k) q := by
  rw [qCatalan_def, ← (firstReturnSplitEquiv N).symm.sum_comp, Fintype.sum_sigma]
  simp_rw [Fintype.sum_prod_type]
  have hinner : ∀ k : Fin (N + 1),
      (∑ u : {u : DyckWord // u.semilength = N - k.1},
        ∑ v : {v : DyckWord // v.semilength = k.1},
          q ^ ((firstReturnSplitEquiv N).symm ⟨k, u, v⟩).1.area) =
        q ^ (N - k.1) * qCatalan R k.1 q * qCatalan R (N - k.1) q := fun k ↦ by
    rw [qCatalan_def, qCatalan_def, Finset.mul_sum]; refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [Finset.mul_sum, Finset.sum_mul]; refine Finset.sum_congr rfl fun v _ ↦ ?_
    simp only [firstReturnSplitEquiv, Equiv.coe_fn_symm_mk, area_add, area_nest, u.2]
    rw [pow_add, pow_add]; ring
  simp_rw [hinner]
  exact Fin.sum_univ_eq_sum_range
    (fun k ↦ q ^ (N - k) * qCatalan R k q * qCatalan R (N - k) q) (N + 1)

@[simp] theorem qCatalan_one (R : Type*) [CommSemiring R] (q : R) : qCatalan R 1 q = 1 := by
  rw [qCatalan_succ]; simp

@[simp] theorem qCatalan_two (R : Type*) [CommSemiring R] (q : R) : qCatalan R 2 q = q + 1 := by
  rw [qCatalan_succ, Finset.sum_range_succ, Finset.sum_range_one]; simp

@[simp] theorem qCatalan_three (R : Type*) [CommSemiring R] (q : R) :
    qCatalan R 3 q = 1 + 2 * q + q ^ 2 + q ^ 3 := by
  rw [qCatalan_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [Nat.sub_zero, qCatalan_zero, mul_one, one_mul, Nat.reduceSub, pow_one, qCatalan_one,
    Nat.sub_self, pow_zero, qCatalan_two]; ring

/-- At `q = 1`, `qCatalan R N 1` equals the `N`-th classical Catalan number `catalan N`. -/
@[simp] theorem qCatalan_one_right (R : Type*) [CommSemiring R] (N : ℕ) :
    qCatalan R N 1 = (catalan N : R) := by
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    rcases N with _ | N; · simp
    rw [qCatalan_succ, catalan_succ,
      Fin.sum_univ_eq_sum_range (fun k ↦ catalan k * catalan (N - k)) (N + 1), Nat.cast_sum]
    exact Finset.sum_congr rfl fun k hk ↦ by
      rw [Nat.cast_mul, ih k (Finset.mem_range.mp hk), ih (N - k) (by omega), one_pow, one_mul]

/-- Formal generating series `C(q, z) = ∑_{N ≥ 0} C_N(q) z^N`. -/
def qCatalanSeries (R : Type*) [CommSemiring R] (q : R) : PowerSeries R :=
  PowerSeries.mk fun N ↦ qCatalan R N q

/-- Definitional unfolding lemma for `Combinatorics.qCatalanSeries`. -/
theorem qCatalanSeries_def (R : Type*) [CommSemiring R] (q : R) :
    qCatalanSeries R q = PowerSeries.mk fun N ↦ qCatalan R N q := by rfl

@[simp] theorem coeff_qCatalanSeries (R : Type*) [CommSemiring R] (q : R) (N : ℕ) :
    PowerSeries.coeff N (qCatalanSeries R q) = qCatalan R N q := PowerSeries.coeff_mk N _

@[simp] theorem constantCoeff_qCatalanSeries (R : Type*) [CommSemiring R] (q : R) :
    PowerSeries.constantCoeff (qCatalanSeries R q) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_qCatalanSeries, qCatalan_zero]

/-- Formal `q`-functional equation `C(q, z) - 1 = z * C(q, z) * C(q, q * z)`. -/
theorem qCatalanSeries_functional_eq (R : Type*) [CommRing R] (q : R) :
    qCatalanSeries R q - 1 =
      PowerSeries.X * qCatalanSeries R q * PowerSeries.rescale q (qCatalanSeries R q) := by
  ext N; rcases N with _ | N; · simp
  rw [map_sub, coeff_qCatalanSeries, PowerSeries.coeff_one,
    ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.succ_ne_zero N)), sub_zero, qCatalan_succ,
    mul_assoc PowerSeries.X, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Nat.succ_eq_add_one]
  exact Finset.sum_congr rfl fun _ _ ↦ by
    simp only [coeff_qCatalanSeries, PowerSeries.coeff_rescale]; ring

end QCatalanPolynomials

section CatalanGeneratingFunction

/-- Singularity-free Catalan generating function `2 / (1 + √(1 - 4z))` on `‖z‖ < 1 / 4`. -/
noncomputable def catalanGF (z : ℂ) : ℂ := 2 / (1 + Complex.sqrt (1 - 4 * z))

/-- Definitional unfolding lemma for `Combinatorics.catalanGF`. -/
theorem catalanGF_def (z : ℂ) : catalanGF z = 2 / (1 + Complex.sqrt (1 - 4 * z)) := by rfl

private lemma one_sub_four_mem_slitPlane {z : ℂ} (hz : ‖z‖ < 1 / 4) :
    1 - 4 * z ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]; left; have := Complex.re_le_norm z
  simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat,
    zero_mul, sub_zero]; linarith

private lemma sqrt_one_sub_four_re_pos {z : ℂ} (hz : ‖z‖ < 1 / 4) :
    0 < (Complex.sqrt (1 - 4 * z)).re :=
  (Complex.sqrt_re_pos_iff (1 - 4 * z)).mpr (one_sub_four_mem_slitPlane hz)

private lemma one_add_sqrt_one_sub_four_ne_zero {z : ℂ} (hz : ‖z‖ < 1 / 4) :
    1 + Complex.sqrt (1 - 4 * z) ≠ 0 := fun h ↦ by
  have hre := congrArg Complex.re h; have := sqrt_one_sub_four_re_pos hz
  simp only [Complex.add_re, Complex.one_re, Complex.zero_re] at hre; linarith

/-- Product identity `z * catalanGF z = (1 - √(1 - 4z)) / 2` on `‖z‖ < 1 / 4`. -/
theorem mul_catalanGF_eq {z : ℂ} (hz : ‖z‖ < 1 / 4) :
    z * catalanGF z = (1 - Complex.sqrt (1 - 4 * z)) / 2 := by
  rw [catalanGF_def]
  have hu_ne := one_add_sqrt_one_sub_four_ne_zero hz; have hu_sq := Complex.sq_sqrt (1 - 4 * z)
  generalize Complex.sqrt (1 - 4 * z) = u at hu_ne hu_sq ⊢
  field_simp [hu_ne]; linear_combination hu_sq

/-- On `‖z‖ < 1 / 4` with `z ≠ 0`, `catalanGF z = (1 - √(1 - 4z)) / (2z)`. -/
theorem catalanGF_eq_one_sub_sqrt_div {z : ℂ} (hz : ‖z‖ < 1 / 4) (hz0 : z ≠ 0) :
    catalanGF z = (1 - Complex.sqrt (1 - 4 * z)) / (2 * z) := by
  have hzx := mul_catalanGF_eq hz; field_simp [hz0] at hzx ⊢; linear_combination hzx

/-- Quadratic functional equation `1 + z * catalanGF z ^ 2 = catalanGF z` on `‖z‖ < 1 / 4`. -/
theorem one_add_mul_catalanGF_sq {z : ℂ} (hz : ‖z‖ < 1 / 4) :
    1 + z * catalanGF z ^ 2 = catalanGF z := by
  rw [catalanGF_def]
  have hu_ne := one_add_sqrt_one_sub_four_ne_zero hz; have hu_sq := Complex.sq_sqrt (1 - 4 * z)
  generalize Complex.sqrt (1 - 4 * z) = u at hu_ne hu_sq ⊢
  field_simp [hu_ne]; linear_combination hu_sq

/-- Sharp norm bound `‖z * catalanGF z‖ < 1 / 2` on `‖z‖ < 1 / 4`. -/
theorem norm_mul_catalanGF_lt {z : ℂ} (hz : ‖z‖ < 1 / 4) : ‖z * catalanGF z‖ < 1 / 2 := by
  have hu_pos := sqrt_one_sub_four_re_pos hz; have hu_sq := Complex.sq_sqrt (1 - 4 * z)
  have hprod_eq : (1 - Complex.sqrt (1 - 4 * z)) * (1 + Complex.sqrt (1 - 4 * z)) = 4 * z := by
    linear_combination -hu_sq
  rw [mul_catalanGF_eq hz, norm_div, Complex.norm_ofNat]
  have hnorm_lt : ‖1 - Complex.sqrt (1 - 4 * z)‖ < ‖1 + Complex.sqrt (1 - 4 * z)‖ := by
    refine (abs_lt_of_sq_lt_sq' ?_ (norm_nonneg _)).2
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.one_re,
      Complex.sub_im, Complex.one_im, zero_sub, Complex.add_re, Complex.add_im, zero_add]
    nlinarith
  have hmul_lt : ‖1 - Complex.sqrt (1 - 4 * z)‖ * ‖1 + Complex.sqrt (1 - 4 * z)‖ < 1 := by
    rw [← norm_mul, hprod_eq, norm_mul, Complex.norm_ofNat]; linarith
  have h1u_lt : ‖1 - Complex.sqrt (1 - 4 * z)‖ < 1 := by
    by_contra hge; push Not at hge
    have := mul_lt_mul_of_pos_left hnorm_lt (by linarith : 0 < ‖1 - Complex.sqrt (1 - 4 * z)‖)
    nlinarith
  linarith

private lemma catalan_le_four_pow (N : ℕ) : catalan N ≤ 4 ^ N := by
  refine (catalan_eq_centralBinom_div N ▸ Nat.div_le_self _ _).trans ?_
  rw [Nat.centralBinom_eq_two_mul_choose]
  calc Nat.choose (2 * N) N ≤ ∑ k ∈ Finset.range (2 * N + 1), Nat.choose (2 * N) k :=
        Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.mpr (by omega))
    _ = 2 ^ (2 * N) := Nat.sum_range_choose (2 * N)
    _ = 4 ^ N := by rw [pow_mul]; norm_num

private lemma hasSum_range_mul {f g : ℕ → ℂ} {a b : ℂ} (hf : HasSum f a) (hg : HasSum g b) :
    HasSum (fun N : ℕ ↦ ∑ k ∈ Finset.range (N + 1), f k * g (N - k)) (a * b) := by
  rw [← hf.tsum_eq, ← hg.tsum_eq]
  exact hasSum_sum_range_mul_of_summable_norm hf.summable.norm hg.summable.norm

private lemma summable_qCatalan_one {z : ℂ} (hz : ‖z‖ < 1 / 4) :
    Summable fun N : ℕ ↦ qCatalan ℂ N 1 * z ^ N := by
  refine Summable.of_norm_bounded
    (summable_geometric_of_lt_one (by positivity) (by linarith : 4 * ‖z‖ < 1)) fun N ↦ ?_
  rw [qCatalan_one_right, norm_mul, Complex.norm_natCast, norm_pow, mul_pow]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast catalan_le_four_pow N) (by positivity)

private lemma hasFPowerSeriesOnBall_ofScalars_of_hasSum {c : ℕ → ℂ} {f : ℂ → ℂ} {r r' : ℝ}
    (hr'0 : 0 < r') (hr' : r' < r)
    (hsum : ∀ z : ℂ, ‖z‖ < r → HasSum (fun n : ℕ ↦ c n * z ^ n) (f z)) :
    HasFPowerSeriesOnBall f (FormalMultilinearSeries.ofScalars ℂ c) 0 (ENNReal.ofReal r') := by
  let r'_nn : NNReal := ⟨r', hr'0.le⟩
  have hrad : ENNReal.ofReal r' ≤ (FormalMultilinearSeries.ofScalars ℂ c).radius := by
    rw [ENNReal.ofReal_eq_coe_nnreal hr'0.le]; set r₃ : ℝ := (r' + r) / 2
    have hr₃_pos : 0 < r₃ := by dsimp [r₃]; linarith
    have hs₃ := (hsum (r₃ : ℂ) (by
      rw [Complex.norm_real, Real.norm_of_nonneg hr₃_pos.le]; dsimp [r₃]; linarith)).summable.norm
    refine FormalMultilinearSeries.le_radius_of_bound _
      (∑' n : ℕ, ‖c n * (r₃ : ℂ) ^ n‖) (r := r'_nn) fun n ↦ ?_
    rw [FormalMultilinearSeries.ofScalars_norm]
    have hle_C := hs₃.le_tsum n (fun _ _ ↦ norm_nonneg _)
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr₃_pos.le] at hle_C
    exact (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hr'0.le (by change r' ≤ (r' + r) / 2; linarith) n)
      (norm_nonneg _)).trans hle_C
  refine ⟨hrad, ENNReal.ofReal_pos.mpr hr'0, fun {y} hy ↦ ?_⟩
  have hy_lt : ‖y‖ < r' := by
    rw [Metric.mem_eball, edist_zero_right] at hy
    simpa [toReal_eNorm] using (ENNReal.lt_ofReal_iff_toReal_lt eNorm_ne_top).mp hy
  rw [zero_add]
  exact (hsum y (hy_lt.trans hr')).congr_fun fun _ ↦ by simp [FormalMultilinearSeries.ofScalars]

private lemma analyticOnNhd_ball_of_hasSum {c : ℕ → ℂ} {f : ℂ → ℂ} {r : ℝ}
    (hsum : ∀ z : ℂ, ‖z‖ < r → HasSum (fun n : ℕ ↦ c n * z ^ n) (f z)) :
    AnalyticOnNhd ℂ f (Metric.ball 0 r) := by
  intro w hw; rw [Metric.mem_ball, dist_zero_right] at hw; set r' : ℝ := (‖w‖ + r) / 2
  have hr'0 : 0 < r' := by dsimp [r']; linarith [norm_nonneg w]
  have hw_eball : w ∈ Metric.eball (0 : ℂ) (ENNReal.ofReal r') := by
    rw [Metric.mem_eball, edist_zero_right, ENNReal.lt_ofReal_iff_toReal_lt eNorm_ne_top]
    simpa [toReal_eNorm, r'] using (by linarith : ‖w‖ < (‖w‖ + r) / 2)
  exact (hasFPowerSeriesOnBall_ofScalars_of_hasSum hr'0 (by dsimp [r']; linarith) hsum
    ).analyticOnNhd w hw_eball

private lemma tsum_qCatalan_one_quadratic {z : ℂ} (hz : ‖z‖ < 1 / 4) :
    1 + z * (∑' N : ℕ, qCatalan ℂ N 1 * z ^ N) ^ 2 = ∑' N : ℕ, qCatalan ℂ N 1 * z ^ N := by
  set F := ∑' N : ℕ, qCatalan ℂ N 1 * z ^ N; have hsum := summable_qCatalan_one hz
  have hmul := (hasSum_range_mul hsum.hasSum hsum.hasSum).mul_left z
  have hsucc : HasSum (fun N : ℕ ↦ qCatalan ℂ (N + 1) 1 * z ^ (N + 1)) (z * F ^ 2) := by
    rw [sq]; refine hmul.congr_fun fun N ↦ ?_
    rw [qCatalan_succ, Finset.sum_mul, Finset.mul_sum]; refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk' : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    simp only [one_pow, one_mul, pow_succ']
    calc qCatalan ℂ k 1 * qCatalan ℂ (N - k) 1 * (z * z ^ N)
        = qCatalan ℂ k 1 * qCatalan ℂ (N - k) 1 * (z ^ k * z ^ (N - k)) * z := by
            rw [← pow_add, Nat.add_sub_cancel' hk']; ring
      _ = z * ((qCatalan ℂ k 1 * z ^ k) * (qCatalan ℂ (N - k) 1 * z ^ (N - k))) := by ring
  have hsplit := hsum.tsum_eq_zero_add; simp only [pow_zero, qCatalan_zero, mul_one] at hsplit
  rw [← hsucc.tsum_eq]; exact hsplit.symm

/-- Analytic Catalan generating function `∑' N, C_N(1) * z^N = catalanGF z` on `‖z‖ < 1 / 4`. -/
theorem hasSum_qCatalan_one {z : ℂ} (hz : ‖z‖ < 1 / 4) :
    HasSum (fun N : ℕ ↦ qCatalan ℂ N 1 * z ^ N) (catalanGF z) := by
  refine (summable_qCatalan_one hz).hasSum_iff.mpr ?_
  let F : ℂ → ℂ := fun w ↦ ∑' N : ℕ, qCatalan ℂ N 1 * w ^ N
  have hF_an : AnalyticOnNhd ℂ F (Metric.ball 0 (1 / 4)) :=
    analyticOnNhd_ball_of_hasSum fun _ hw ↦ (summable_qCatalan_one hw).hasSum
  have hG_an : AnalyticOnNhd ℂ catalanGF (Metric.ball 0 (1 / 4)) := by
    have hsqrt_diff : DifferentiableOn ℂ (fun x : ℂ ↦ Complex.sqrt (1 - 4 * x))
        (Metric.ball 0 (1 / 4)) :=
      Complex.differentiableOn_sqrt.comp (by fun_prop) fun w hw ↦
        one_sub_four_mem_slitPlane (by simpa [Metric.mem_ball, dist_zero_right] using hw)
    have hsqrt_an := hsqrt_diff.analyticOnNhd Metric.isOpen_ball
    exact fun w hw ↦ analyticAt_const.div (analyticAt_const.add (hsqrt_an w hw))
      (one_add_sqrt_one_sub_four_ne_zero (by simpa [Metric.mem_ball, dist_zero_right] using hw))
  have hev : F =ᶠ[nhds 0] catalanGF := by
    rw [Filter.eventuallyEq_iff_exists_mem]
    refine ⟨Metric.ball 0 (1 / 8), Metric.ball_mem_nhds 0 (by norm_num), fun w hw ↦ ?_⟩
    rw [Metric.mem_ball, dist_zero_right] at hw; have hw4 : ‖w‖ < 1 / 4 := by linarith
    have hprod : (F w - catalanGF w) * (1 - w * (F w + catalanGF w)) = 0 := by
      linear_combination -(tsum_qCatalan_one_quadratic hw4) + one_add_mul_catalanGF_sq hw4
    have hF_bound : ‖F w‖ < 2 := by
      have hgeom : Summable fun N : ℕ ↦ (4 * ‖w‖) ^ N :=
        summable_geometric_of_lt_one (by positivity) (by linarith)
      have hle1 := (norm_tsum_le_tsum_norm (summable_qCatalan_one hw4).norm).trans
        (Summable.tsum_le_tsum (fun N ↦ by
          rw [qCatalan_one_right, norm_mul, Complex.norm_natCast, norm_pow, mul_pow]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast catalan_le_four_pow N)
            (by positivity)) (summable_qCatalan_one hw4).norm hgeom)
      rw [tsum_geometric_of_lt_one (by positivity) (by linarith)] at hle1
      have : (1 - 4 * ‖w‖)⁻¹ < 2 := by rw [inv_lt_comm₀ (by linarith) (by norm_num)]; linarith
      linarith
    have hne : 1 - w * (F w + catalanGF w) ≠ 0 := fun h0 ↦ by
      have hnorm1 : ‖w * (F w + catalanGF w)‖ = 1 := by
        rw [show w * (F w + catalanGF w) = 1 by linear_combination -h0, norm_one]
      have h1 := mul_lt_mul' hw.le hF_bound (norm_nonneg (F w)) (by norm_num : (0 : ℝ) < 1 / 8)
      have hle : ‖w * (F w + catalanGF w)‖ ≤ ‖w‖ * ‖F w‖ + ‖w * catalanGF w‖ := by
        rw [mul_add, ← norm_mul]; exact norm_add_le _ _
      linarith [norm_mul_catalanGF_lt hw4]
    exact sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_right hne)
  exact hF_an.eqOn_of_preconnected_of_eventuallyEq hG_an
    (convex_ball (0 : ℂ) (1 / 4)).isPreconnected (Metric.mem_ball_self (by norm_num)) hev
    (by simpa [Metric.mem_ball, dist_zero_right] using hz)

end CatalanGeneratingFunction

section HypergeometricRepresentation

/-- Basic hypergeometric function `H_q(z) = ∑'_{k=0}^∞ (-1)^k q^{k^2 - k} z^k / (q; q)_k`
governing the meromorphic Carlitz--Riordan `q`-Catalan series for `‖q‖ < 1`. -/
noncomputable def qCatalanHypergeom (q z : ℂ) : ℂ :=
  ∑' k : ℕ, (-1 : ℂ) ^ k * q ^ (k ^ 2 - k) * z ^ k / TauCeti.qPochhammer q q k

/-- Definitional unfolding lemma for `Combinatorics.qCatalanHypergeom`. -/
theorem qCatalanHypergeom_def (q z : ℂ) : qCatalanHypergeom q z =
    ∑' k : ℕ, (-1 : ℂ) ^ k * q ^ (k ^ 2 - k) * z ^ k / TauCeti.qPochhammer q q k := by rfl

@[simp] theorem qCatalanHypergeom_zero_right (q : ℂ) : qCatalanHypergeom q 0 = 1 := by
  rw [qCatalanHypergeom_def, tsum_eq_single 0]; · simp
  intro k hk; simp [zero_pow hk]

@[simp] theorem qCatalanHypergeom_zero_left (z : ℂ) : qCatalanHypergeom 0 z = 1 - z := by
  rw [qCatalanHypergeom_def, tsum_eq_sum (s := ({0, 1} : Finset ℕ))]
  · rw [Finset.sum_pair zero_ne_one]; simp [TauCeti.qPochhammer_one]; ring
  · intro k hk; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    have hk2 : 2 ≤ k := by omega
    simp [zero_pow (Nat.sub_ne_zero_of_lt (by nlinarith : k < k ^ 2))]

/-- For `q ≠ 0`, `qCatalanHypergeom q z` equals `PaperLib.QCalculus.ramanujanAq q (z / q)`. -/
theorem qCatalanHypergeom_eq_ramanujanAq {q : ℂ} (hq : q ≠ 0) (z : ℂ) :
    qCatalanHypergeom q z = PaperLib.QCalculus.ramanujanAq q (z / q) := by
  rw [qCatalanHypergeom_def, PaperLib.QCalculus.ramanujanAq_eq_tsum]; refine tsum_congr fun k ↦ ?_
  have hk_le := Nat.le_self_pow two_ne_zero k; have hqk := pow_ne_zero k hq
  rw [div_pow, show q ^ (k ^ 2) = q ^ (k ^ 2 - k) * q ^ k by
    rw [← pow_add, Nat.sub_add_cancel hk_le]]; field_simp [hqk]

private lemma ofReal_qPochhammer_self (q : ℝ) :
    ∀ k : ℕ, TauCeti.qPochhammer (q : ℂ) (q : ℂ) k = ((TauCeti.qPochhammer q q k : ℝ) : ℂ)
  | 0 => by simp
  | k + 1 => by simp [TauCeti.qPochhammer_succ, ofReal_qPochhammer_self q k]

/-- On the real axes `q, x ∈ ℝ`, `qCatalanHypergeom q x` is real-valued. -/
theorem im_qCatalanHypergeom_ofReal (q x : ℝ) :
    (qCatalanHypergeom (q : ℂ) (x : ℂ)).im = 0 := by
  rw [qCatalanHypergeom_def]
  have hcast : (fun k : ℕ ↦ (-1 : ℂ) ^ k * (q : ℂ) ^ (k ^ 2 - k) * (x : ℂ) ^ k /
      TauCeti.qPochhammer (q : ℂ) (q : ℂ) k) = fun k : ℕ ↦
        (((-1 : ℝ) ^ k * q ^ (k ^ 2 - k) * x ^ k / TauCeti.qPochhammer q q k : ℝ) : ℂ) := by
    ext k; rw [ofReal_qPochhammer_self]; push_cast; rfl
  rw [hcast, ← Complex.ofReal_tsum, Complex.ofReal_im]

/-- For `‖q‖ < 1`, `z ↦ qCatalanHypergeom q z` is an entire holomorphic function on `ℂ`. -/
theorem differentiable_qCatalanHypergeom {q : ℂ} (hq : ‖q‖ < 1) :
    Differentiable ℂ (qCatalanHypergeom q) := by
  rcases eq_or_ne q 0 with rfl | hq0
  · rw [show qCatalanHypergeom 0 = fun z : ℂ ↦ 1 - z from funext qCatalanHypergeom_zero_left]
    fun_prop
  · intro z
    let c : ℕ → ℂ := fun k ↦ (-1 : ℂ) ^ k * q ^ (k ^ 2 - k) / TauCeti.qPochhammer q q k
    have hsum : ∀ w : ℂ, HasSum (fun k : ℕ ↦ c k * w ^ k) (qCatalanHypergeom q w) := fun w ↦ by
      rw [qCatalanHypergeom_eq_ramanujanAq hq0 w, PaperLib.QCalculus.ramanujanAq_eq_tsum]
      refine (PaperLib.QCalculus.summable_ramanujanAq_term hq (w / q)).hasSum.congr_fun
        fun k ↦ ?_
      dsimp only [c]; have hk_le := Nat.le_self_pow two_ne_zero k; have hqk := pow_ne_zero k hq0
      rw [div_pow, show q ^ (k ^ 2) = q ^ (k ^ 2 - k) * q ^ k by
        rw [← pow_add, Nat.sub_add_cancel hk_le]]; field_simp [hqk]
    exact (analyticOnNhd_ball_of_hasSum (r := ‖z‖ + 1) (fun w _ ↦ hsum w) z
      (by simp [Metric.mem_ball, dist_zero_right])).differentiableAt

/-- Three-term `q`-shift equation `z * H_q(q^2 * z) = -H_q(z) + H_q(q * z)` for `‖q‖ < 1`. -/
theorem qCatalanHypergeom_shift {q : ℂ} (hq : ‖q‖ < 1) (z : ℂ) :
    z * qCatalanHypergeom q (q ^ 2 * z) =
      -qCatalanHypergeom q z + qCatalanHypergeom q (q * z) := by
  rcases eq_or_ne q 0 with rfl | hq0; · simp
  have hs := PaperLib.QCalculus.ramanujanAq_shift_relation hq (z / q)
  rw [(mul_div_assoc q z q).symm, (mul_div_assoc (q ^ 2) z q).symm,
    show -q * (z / q) = -z by field_simp [hq0], ← qCatalanHypergeom_eq_ramanujanAq hq0 z,
    ← qCatalanHypergeom_eq_ramanujanAq hq0 (q * z),
    ← qCatalanHypergeom_eq_ramanujanAq hq0 (q ^ 2 * z)] at hs
  linear_combination hs

/-- For `‖q‖ < 1`, `qCatalanHypergeom q z` and `qCatalanHypergeom q (q * z)` share no zeros. -/
theorem ne_zero_of_qCatalanHypergeom_eq_zero {q z : ℂ} (hq : ‖q‖ < 1)
    (hz : qCatalanHypergeom q z = 0) : qCatalanHypergeom q (q * z) ≠ 0 := by
  intro hqz
  have hz0 : z ≠ 0 := fun h ↦ by subst h; simp at hz
  have hq0 : q ≠ 0 := fun h ↦ by subst h; simp at hqz
  have hall : ∀ n : ℕ,
      qCatalanHypergeom q (q ^ n * z) = 0 ∧ qCatalanHypergeom q (q ^ (n + 1) * z) = 0 := by
    intro n; induction n with
    | zero => simpa using ⟨hz, hqz⟩
    | succ n ih =>
      refine ⟨ih.2, ?_⟩; have hsh := qCatalanHypergeom_shift hq (q ^ n * z)
      rw [ih.1, show q * (q ^ n * z) = q ^ (n + 1) * z by ring, ih.2, neg_zero, add_zero,
        show q ^ 2 * (q ^ n * z) = q ^ (n + 1 + 1) * z by ring] at hsh
      exact (mul_eq_zero.mp hsh).resolve_left (mul_ne_zero (pow_ne_zero n hq0) hz0)
  have hlim0 : Tendsto (fun n : ℕ ↦ q ^ n * z) atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hq).mul_const z
  have hlim1 : Tendsto (fun n : ℕ ↦ qCatalanHypergeom q (q ^ n * z)) atTop (nhds 1) := by
    simpa only [Function.comp_def, qCatalanHypergeom_zero_right] using
      ((differentiable_qCatalanHypergeom hq).continuous.tendsto 0).comp hlim0
  rw [show (fun n : ℕ ↦ qCatalanHypergeom q (q ^ n * z)) = fun _ ↦ 0 from
    funext fun n ↦ (hall n).1] at hlim1
  exact zero_ne_one (tendsto_nhds_unique tendsto_const_nhds hlim1)

/-- Meromorphic basic-hypergeometric representation of the Carlitz--Riordan `q`-Catalan series
for `‖q‖ < 1` on any open disc `Metric.ball 0 R` free of zeros of `qCatalanHypergeom q`. -/
theorem hasSum_qCatalan_of_norm_lt_one {q z : ℂ} {R : ℝ} (hq : ‖q‖ < 1)
    (hzero : ∀ w : ℂ, ‖w‖ < R → qCatalanHypergeom q w ≠ 0) (hz : ‖z‖ < R) :
    HasSum (fun N : ℕ ↦ qCatalan ℂ N q * z ^ N)
      (qCatalanHypergeom q (q * z) / qCatalanHypergeom q z) := by
  set f : ℂ → ℂ := fun w ↦ qCatalanHypergeom q (q * w) / qCatalanHypergeom q w
  have hf_diff : DifferentiableOn ℂ f (Metric.ball 0 R) :=
    (((differentiable_qCatalanHypergeom hq).comp
      (differentiable_id.const_mul q)).differentiableOn).div
      (differentiable_qCatalanHypergeom hq).differentiableOn
      (fun w hw ↦ hzero w (mem_ball_zero_iff.mp hw))
  set R₁ : ℝ := (‖z‖ + R) / 2
  have hR₁_pos : 0 < R₁ := by dsimp [R₁]; linarith [norm_nonneg z]
  have hzR₁ : ‖z‖ < R₁ := by dsimp [R₁]; linarith
  have hR₁R : R₁ < R := by dsimp [R₁]; linarith
  let R₁_nn : NNReal := ⟨R₁, hR₁_pos.le⟩; set p := cauchyPowerSeries f 0 R₁_nn
  have hfps : HasFPowerSeriesOnBall f p 0 R₁_nn :=
    (hf_diff.mono (Metric.closedBall_subset_ball hR₁R)).hasFPowerSeriesOnBall hR₁_pos
  have hp_sum : ∀ {w : ℂ}, ‖w‖ < R₁ → HasSum (fun N : ℕ ↦ p.coeff N * w ^ N) (f w) := by
    intro w hw
    have hs := hfps.hasSum
      (by rw [Metric.mem_eball, edist_zero_right]; exact ENNReal.coe_lt_coe.mpr hw)
    rw [zero_add] at hs; exact hs.congr_fun fun _ ↦ by
      rw [FormalMultilinearSeries.apply_eq_pow_smul_coeff, smul_eq_mul, mul_comm]
  let b : ℕ → ℂ := fun N ↦
    if N = 0 then 1 else ∑ k ∈ Finset.range N, q ^ (N - 1 - k) * p.coeff k * p.coeff (N - 1 - k)
  have hb_sum : ∀ w : ℂ, ‖w‖ < R₁ → HasSum (fun N : ℕ ↦ b N * w ^ N) (f w) := fun w hw ↦ by
    have hqw : ‖q * w‖ < R₁ := by
      rw [norm_mul]; linarith [mul_le_mul_of_nonneg_right hq.le (norm_nonneg w)]
    have hs2 : HasSum (fun N : ℕ ↦ (p.coeff N * q ^ N) * w ^ N) (f (q * w)) :=
      (hp_sum hqw).congr_fun fun _ ↦ by rw [mul_pow]; ring
    have hprod_hasSum : HasSum (fun N : ℕ ↦ b (N + 1) * w ^ (N + 1)) (w * (f w * f (q * w))) := by
      refine ((hasSum_range_mul (hp_sum hw) hs2).mul_left w).congr_fun fun N ↦ ?_
      dsimp only [b]
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
      rw [Finset.sum_mul, Finset.mul_sum]; refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      calc q ^ (N - k) * p.coeff k * p.coeff (N - k) * w ^ (N + 1)
          = (q ^ (N - k) * p.coeff k * p.coeff (N - k)) * (w ^ k * w ^ (N - k)) * w := by
              rw [← pow_add, Nat.add_sub_cancel' hk', pow_succ']; ring
        _ = w * ((p.coeff k * w ^ k) * ((p.coeff (N - k) * q ^ (N - k)) * w ^ (N - k))) := by ring
    have hf_eq : w * (f w * f (q * w)) = f w - ∑ i ∈ Finset.range 1, b i * w ^ i := by
      have hw_ne := hzero w (hw.trans hR₁R); have hqw_ne := hzero (q * w) (hqw.trans hR₁R)
      have hsh := qCatalanHypergeom_shift hq w
      rw [Finset.sum_range_one]; dsimp only [f, b]; simp only [↓reduceIte, pow_zero, one_mul]
      rw [show q * (q * w) = q ^ 2 * w by ring]
      generalize qCatalanHypergeom q w = H0, qCatalanHypergeom q (q * w) = H1,
        qCatalanHypergeom q (q ^ 2 * w) = H2 at hw_ne hqw_ne hsh ⊢
      have hmul_div : (H1 / H0) * (H2 / H1) = H2 / H0 := by field_simp [hw_ne, hqw_ne]
      rw [hmul_div]; field_simp [hw_ne]; linear_combination hsh
    rw [hf_eq] at hprod_hasSum
    exact (hasSum_nat_add_iff' (f := fun N ↦ b N * w ^ N) 1).mp hprod_hasSum
  have hp_eq_b : ∀ N : ℕ, p.coeff N = b N := fun N ↦ by
    have h1 := hasFPowerSeriesOnBall_ofScalars_of_hasSum (half_pos hR₁_pos) (half_lt_self hR₁_pos)
      fun _ hw ↦ hp_sum hw
    have h2 := hasFPowerSeriesOnBall_ofScalars_of_hasSum (half_pos hR₁_pos) (half_lt_self hR₁_pos)
      hb_sum
    simpa [FormalMultilinearSeries.ofScalars] using congrArg
      (fun s : FormalMultilinearSeries ℂ ℂ ℂ ↦ s.coeff N)
      (h1.hasFPowerSeriesAt.eq_formalMultilinearSeries h2.hasFPowerSeriesAt)
  have hp_eq : ∀ N : ℕ, p.coeff N = qCatalan ℂ N q := fun N ↦ by
    induction N using Nat.strong_induction_on with
    | ind N ih =>
      rw [hp_eq_b N]; rcases N with _ | N; · simp [b]
      dsimp only [b]
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
      rw [qCatalan_succ]; exact Finset.sum_congr rfl fun k hk ↦ by
        rw [ih k (Finset.mem_range.mp hk), ih (N - k) (by omega)]
  simpa only [hp_eq] using hp_sum hzR₁

end HypergeometricRepresentation

section FurlingerHofbauerAndWatson

/-- For `0 ≤ x < 1`, the partition generating series `∑ m, card m.Partition * x^m` is summable. -/
theorem summable_card_partition_mul_pow {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    Summable fun m : ℕ ↦ (Fintype.card m.Partition : ℝ) * x ^ m := by
  simpa only [weightedPartitionCount_const_one] using
    summable_real_weightedPartitionCount_mul_pow hasPolyWeightGrowth_const_one
      (by rwa [abs_of_nonneg hx0])

/-- For `0 ≤ x < 1`, `eulerFunction x > 0` and the partition series sums to
`(eulerFunction x)⁻¹`. -/
theorem eulerFunction_pos_of_lt_one {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    0 < eulerFunction x ∧
      HasSum (fun m : ℕ ↦ (Fintype.card m.Partition : ℝ) * x ^ m) (eulerFunction x)⁻¹ := by
  have hx_abs : |x| < 1 := by rwa [abs_of_nonneg hx0]
  have hp1 := hasProd_eulerFunction (by rwa [Real.norm_eq_abs] : ‖x‖ < 1)
  have hp2 : HasProd (fun k : ℕ ↦ (1 - x ^ (k + 1))⁻¹)
      (∑' m : ℕ, (Fintype.card m.Partition : ℝ) * x ^ m) := by
    simpa only [weightedPartitionCount_const_one, pow_one] using
      hasProd_real_weightedPartitionCount hasPolyWeightGrowth_const_one hx_abs
  have hmul : eulerFunction x * (∑' m : ℕ, (Fintype.card m.Partition : ℝ) * x ^ m) = 1 := by
    have h1 : ∀ k : ℕ, (1 - x ^ (k + 1)) * (1 - x ^ (k + 1))⁻¹ = 1 := fun k ↦
      mul_inv_cancel₀ (sub_ne_zero.mpr (pow_lt_one₀ hx0 hx1 (Nat.succ_ne_zero k)).ne')
    simpa only [h1, tprod_one] using (hp1.mul hp2).tprod_eq.symm
  have hS_pos : 0 < ∑' m : ℕ, (Fintype.card m.Partition : ℝ) * x ^ m := by
    simpa only [weightedPartitionCount_const_one] using
      tsum_real_weightedPartitionCount_pos hasPolyWeightGrowth_const_one hx_abs
  have heul_pos : 0 < eulerFunction x := by nlinarith
  refine ⟨heul_pos, ?_⟩
  rw [show (eulerFunction x)⁻¹ = ∑' m : ℕ, (Fintype.card m.Partition : ℝ) * x ^ m by
    field_simp [heul_pos.ne']; linarith]
  exact (summable_card_partition_mul_pow hx0 hx1).hasSum

/-- **Exact modular transformation of the reciprocal Euler function** for `t > 0`. -/
theorem inv_eulerFunction_exp_neg_eq {t : ℝ} (ht : 0 < t) :
    (eulerFunction (Real.exp (-t)))⁻¹ =
      Real.sqrt (t / (2 * Real.pi)) * Real.exp (Real.pi ^ 2 / (6 * t) - t / 24) *
        (eulerFunction (Real.exp (-4 * Real.pi ^ 2 / t)))⁻¹ := by
  have hpi : 0 < Real.pi := Real.pi_pos; have hc : 0 < t / (2 * Real.pi) := by positivity
  set τ : ℂ := ((t / (2 * Real.pi) : ℝ) : ℂ) * Complex.I
  have hS : ModularForm.eta (-1 / τ) =
      (Complex.sqrt Complex.I)⁻¹ * (Complex.sqrt τ * ModularForm.eta τ) := by
    simpa using ModularForm.eta_comp_eq_csqrt_I_inv
      (by rw [Complex.mul_I_im, Complex.ofReal_re]; exact hc : 0 < τ.im)
  have hsqrt : Complex.sqrt τ = ((Real.sqrt (t / (2 * Real.pi)) : ℝ) : ℂ) *
      Complex.sqrt Complex.I := by
    have h1 := TauCeti.ofReal_mul_cpow hc.le Complex.I (2⁻¹ : ℂ)
    have h2 : (((t / (2 * Real.pi) : ℝ) : ℂ) ^ (2⁻¹ : ℂ)) =
        ((Real.sqrt (t / (2 * Real.pi)) : ℝ) : ℂ) := by
      rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow hc.le]; push_cast; norm_num
    rw [Complex.sqrt, Complex.sqrt]; exact h1.trans (congrArg (· * Complex.I ^ (2⁻¹ : ℂ)) h2)
  have hsqrtI_ne : Complex.sqrt Complex.I ≠ 0 := fun h0 ↦ by
    have hsq := Complex.sq_sqrt Complex.I
    rw [h0, zero_pow two_ne_zero] at hsq; exact Complex.I_ne_zero hsq.symm
  have hS' : ModularForm.eta (-1 / τ) =
      ((Real.sqrt (t / (2 * Real.pi)) : ℝ) : ℂ) * ModularForm.eta τ := by
    rw [hS, hsqrt]; field_simp [hsqrtI_ne]
  have heta_real : ∀ u : ℝ, 0 < u →
      ModularForm.eta (((u / (2 * Real.pi) : ℝ) : ℂ) * Complex.I) =
        ((Real.exp (-u / 24) * eulerFunction (Real.exp (-u)) : ℝ) : ℂ) := fun u hu ↦ by
    have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpi.ne'
    have h2piI : 2 * (Real.pi : ℂ) * Complex.I * (((u / (2 * Real.pi) : ℝ) : ℂ) * Complex.I) =
        -((u : ℝ) : ℂ) := by
      push_cast; rw [show 2 * (Real.pi : ℂ) * Complex.I * ((u : ℂ) / (2 * Real.pi) * Complex.I) =
        (2 * Real.pi * ((u : ℂ) / (2 * Real.pi))) * Complex.I ^ 2 by ring, Complex.I_sq]
      field_simp [hpi_ne]
    rw [TauCeti.ModularForm.eta_eq_exp_mul_tprod, h2piI]
    have hx_norm : ‖Real.exp (-u)‖ < 1 := by
      rw [Real.norm_of_nonneg (Real.exp_pos (-u)).le]
      exact Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hu)
    have hprod_c : HasProd (fun n : ℕ ↦ (1 : ℂ) - ((Real.exp (-u) : ℝ) : ℂ) ^ (n + 1))
        ((eulerFunction (Real.exp (-u)) : ℝ) : ℂ) :=
      ((hasProd_eulerFunction hx_norm).map Complex.ofRealHom Complex.continuous_ofReal).congr_fun
        fun _ ↦ by simp
    rw [show -(u : ℂ) / 24 = ((-u / 24 : ℝ) : ℂ) by push_cast; ring, ← Complex.ofReal_exp,
      ← Complex.ofReal_neg, ← Complex.ofReal_exp, hprod_c.tprod_eq, Complex.ofReal_mul]
  have hneg_inv : -1 / τ = (((4 * Real.pi ^ 2 / t) / (2 * Real.pi) : ℝ) : ℂ) * Complex.I := by
    dsimp only [τ]
    have ht_ne := Complex.ofReal_ne_zero.mpr ht.ne'
    have hpi_ne := Complex.ofReal_ne_zero.mpr hpi.ne'
    push_cast; field_simp [ht_ne, hpi_ne, Complex.I_ne_zero]; rw [Complex.I_sq]; ring
  have hu2 : 0 < 4 * Real.pi ^ 2 / t := by positivity
  rw [hneg_inv, heta_real (4 * Real.pi ^ 2 / t) hu2, heta_real t ht, ← Complex.ofReal_mul] at hS'
  have hreal_eq := Complex.ofReal_injective hS'
  have heul1_pos := (eulerFunction_pos_of_lt_one (Real.exp_pos (-t)).le
    (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ht))).1
  have heul2_pos := (eulerFunction_pos_of_lt_one (Real.exp_pos (-(4 * Real.pi ^ 2 / t))).le
    (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hu2))).1
  have hexp_quot : Real.exp (-t / 24) / Real.exp (-(4 * Real.pi ^ 2 / t) / 24) =
      Real.exp (Real.pi ^ 2 / (6 * t) - t / 24) := by
    rw [← Real.exp_sub]; congr 1; field_simp [ht.ne']; ring
  rw [show -4 * Real.pi ^ 2 / t = -(4 * Real.pi ^ 2 / t) by ring, ← hexp_quot]
  have he1 : Real.exp (-t / 24) ≠ 0 := (Real.exp_pos _).ne'
  have he2 : Real.exp (-(4 * Real.pi ^ 2 / t) / 24) ≠ 0 := (Real.exp_pos _).ne'
  have hf1 := heul1_pos.ne'; have hf2 := heul2_pos.ne'
  generalize Real.exp (-t / 24) = E1, Real.exp (-(4 * Real.pi ^ 2 / t) / 24) = E2,
    eulerFunction (Real.exp (-t)) = F1,
    eulerFunction (Real.exp (-(4 * Real.pi ^ 2 / t))) = F2 at he1 he2 hf1 hf2 hreal_eq ⊢
  field_simp [he1, he2, hf1, hf2]; linear_combination hreal_eq

/-- **Watson's modular asymptotic for the reciprocal Euler function** as `t → 0⁺`. -/
theorem isEquivalent_inv_eulerFunction_exp_neg :
    (fun t : ℝ ↦ (eulerFunction (Real.exp (-t)))⁻¹) ~[nhdsWithin 0 (Set.Ioi 0)]
      fun t : ℝ ↦ Real.sqrt (t / (2 * Real.pi)) * Real.exp (Real.pi ^ 2 / (6 * t) - t / 24) := by
  apply isEquivalent_of_tendsto_one
  have heul_cont : Tendsto (eulerFunction : ℝ → ℝ) (nhds 0) (nhds 1) := by
    have hdom := tendsto_tprod_one_add_of_dominated_convergence (𝓕 := nhds (0 : ℝ))
      (g := 0) (f := fun (q : ℝ) (n : ℕ) ↦ -q ^ (n + 1)) (bound := fun n ↦ (1 / 2 : ℝ) ^ (n + 1))
    simp only [Pi.zero_apply, norm_neg, norm_pow, add_zero, tprod_one] at hdom
    have hb_sum : Summable fun n : ℕ ↦ (1 / 2 : ℝ) ^ (n + 1) := by
      simpa only [pow_succ'] using
        (summable_geometric_of_abs_lt_one (by norm_num : |(1 / 2 : ℝ)| < 1)).mul_left _
    have htprod : Tendsto (fun q : ℝ ↦ ∏' n : ℕ, (1 - q ^ (n + 1))) (nhds 0) (nhds 1) := by
      simp_rw [sub_eq_add_neg]; refine hdom hb_sum
        (fun k ↦ by simpa using ((continuous_pow (M := ℝ) (k + 1)).tendsto 0).neg) ?_
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (by norm_num : (0 : ℝ) < 1 / 2)] with q hq _
      exact pow_le_pow_left₀ (norm_nonneg _) (mem_ball_zero_iff.mp hq).le _
    refine htprod.congr' ?_
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) zero_lt_one] with q hq
    exact (eulerFunction_eq_tprod (mem_ball_zero_iff.mp hq)).symm
  have hexp_lim : Tendsto (fun t : ℝ ↦ Real.exp (-4 * Real.pi ^ 2 / t))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have h4pi : 0 < 4 * Real.pi ^ 2 := by positivity
    refine (Real.tendsto_exp_atBot.comp
      (Tendsto.const_mul_atTop_of_neg (by linarith : -(4 * Real.pi ^ 2) < 0)
        tendsto_inv_nhdsGT_zero)).congr fun _ ↦ by simp [div_eq_mul_inv]
  have hlim_inv : Tendsto (fun t : ℝ ↦ (eulerFunction (Real.exp (-4 * Real.pi ^ 2 / t)))⁻¹)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
    simpa using (heul_cont.comp hexp_lim).inv₀ one_ne_zero
  refine hlim_inv.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  dsimp only [Pi.div_apply]; rw [inv_eulerFunction_exp_neg_eq ht]
  field_simp [(Real.sqrt_pos.mpr (by positivity : 0 < t / (2 * Real.pi))).ne',
    (Real.exp_pos (Real.pi ^ 2 / (6 * t) - t / 24)).ne']

/-- **Fürlinger--Hofbauer asymptotic for `q > 1`:**
`C_N(q) ~ (eulerFunction q⁻¹)⁻¹ * q ^ choose N 2`. -/
theorem qCatalan_isEquivalent_of_one_lt {q : ℝ} (hq : 1 < q) :
    (fun N : ℕ ↦ qCatalan ℝ N q) ~[atTop]
      fun N : ℕ ↦ (eulerFunction q⁻¹)⁻¹ * q ^ Nat.choose N 2 := by
  have hq0 : 0 < q := zero_lt_one.trans hq; set x : ℝ := q⁻¹
  have hx0 : 0 ≤ x := inv_nonneg.mpr hq0.le; have hx1 : x < 1 := inv_lt_one_of_one_lt₀ hq
  obtain ⟨heul_pos, hpart_sum⟩ := eulerFunction_pos_of_lt_one hx0 hx1
  have hterm : ∀ N : ℕ,
      let Φ : {w : DyckWord // w.semilength = N} → Σ m : ℕ, m.Partition :=
        fun w ↦ w.1.coareaPartition
      qCatalan ℝ N q / q ^ Nat.choose N 2 = ∑ σ ∈ Finset.univ.image Φ, x ^ σ.1 := by
    intro N Φ
    have hΦ_inj : Function.Injective Φ := fun w₁ w₂ h ↦
      Subtype.ext (DyckWord.coareaPartition_injOn_semilength N w₁.2 w₂.2 h)
    rw [qCatalan_def, Finset.sum_div, Finset.sum_image (fun _ _ _ _ h ↦ hΦ_inj h)]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    have hle : w.1.area ≤ Nat.choose N 2 := by
      have h := DyckWord.area_le_choose_two w.1; rwa [w.2] at h
    have hqN : q ^ Nat.choose N 2 = q ^ (Nat.choose N 2 - w.1.area) * q ^ w.1.area := by
      rw [← pow_add, Nat.sub_add_cancel hle]
    dsimp only [Φ, x]; rw [DyckWord.coareaPartition_fst, w.2, inv_pow, hqN]
    field_simp [(pow_pos hq0 w.1.area).ne', (pow_pos hq0 (Nat.choose N 2 - w.1.area)).ne']
  have hsigma_sum : ∀ K : ℕ,
      (∑ σ ∈ (Finset.range K).sigma (fun m ↦ (Finset.univ : Finset m.Partition)), x ^ σ.1) =
        ∑ m ∈ Finset.range K, (Fintype.card m.Partition : ℝ) * x ^ m := fun K ↦ by
    rw [Finset.sum_sigma]; refine Finset.sum_congr rfl fun m _ ↦ ?_
    dsimp only; rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hratio : Tendsto (fun N : ℕ ↦ qCatalan ℝ N q / q ^ Nat.choose N 2)
      atTop (nhds (eulerFunction x)⁻¹) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le hpart_sum.tendsto_sum_nat tendsto_const_nhds
      (fun N ↦ ?_) (fun N ↦ ?_)
    · rw [hterm N, ← hsigma_sum N]
      refine Finset.sum_le_sum_of_subset_of_nonneg (fun ⟨m, μ⟩ hmem ↦ ?_)
        fun _ _ _ ↦ pow_nonneg hx0 _
      rw [Finset.mem_sigma, Finset.mem_range] at hmem
      obtain ⟨p, hpN, hpμ⟩ := DyckWord.mem_image_coareaPartition_of_lt hmem.1 μ
      exact Finset.mem_image.mpr ⟨⟨p, hpN⟩, Finset.mem_univ _, hpμ⟩
    · rw [hterm N]; set M := Nat.choose N 2 + 1
      calc ∑ σ ∈ Finset.univ.image (fun w : {w : DyckWord // w.semilength = N} ↦
            w.1.coareaPartition), x ^ σ.1
          ≤ ∑ σ ∈ (Finset.range M).sigma (fun m ↦ (Finset.univ : Finset m.Partition)),
              x ^ σ.1 := Finset.sum_le_sum_of_subset_of_nonneg (fun σ hσ ↦ by
                obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp hσ
                rw [Finset.mem_sigma, Finset.mem_range]
                exact ⟨by rw [DyckWord.coareaPartition_fst, w.2]; omega, Finset.mem_univ _⟩)
              fun _ _ _ ↦ pow_nonneg hx0 _
        _ = ∑ m ∈ Finset.range M, (Fintype.card m.Partition : ℝ) * x ^ m := hsigma_sum M
        _ ≤ (eulerFunction x)⁻¹ := hpart_sum.tsum_eq ▸ hpart_sum.summable.sum_le_tsum _ fun m _ ↦
            mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hx0 m)
  apply isEquivalent_of_tendsto_one
  have hdiv := hratio.div_const (eulerFunction x)⁻¹
  rw [div_self (inv_ne_zero heul_pos.ne')] at hdiv
  refine hdiv.congr fun N ↦ ?_; dsimp only [Pi.div_apply, x]
  field_simp [(inv_ne_zero heul_pos.ne'), (pow_pos hq0 (Nat.choose N 2)).ne']

end FurlingerHofbauerAndWatson
end Combinatorics
