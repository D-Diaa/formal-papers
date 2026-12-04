module

public import PaperLib.InformationTheory.Coding.LocallyDecodableCode.Basic

import CslibFrontier.Foundations.BooleanAnalysis.Fourier
import PaperLib.InformationTheory.Coding.LocallyDecodableCode.QuantumRandomAccess
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exponential Lower Bound for Binary 2-Query Locally Decodable Codes

This module proves the Kerenidis--de Wolf exponential blocklength lower bound $m \ge 2^{c n - 1}$
for binary $2$-query locally decodable codes under standard Lean axioms.

## Main results

* `PaperLib.IsNonAdaptiveTwoQueryLDC.card_pos`: positive bias forces a nonempty codeword
  coordinate domain.
* `PaperLib.IsNonAdaptiveTwoQueryLDC.exists_linear_or_matching`: Katz--Trevisan smoothness
  and maximal-matching dichotomy for binary non-adaptive $2$-query LDCs.
* `PaperLib.exists_exponent_two_query_nonAdaptive_ldc_lower_bound`,
  `PaperLib.exists_exponent_two_query_ldc_lower_bound`,
  `PaperLib.exists_exponent_two_query_nonAdaptive_ldc_lower_bound_fintype`,
  `PaperLib.exists_exponent_two_query_ldc_lower_bound_fintype`:
  exponential blocklength lower bound $2^{c n - 1} \le m$ for non-adaptive and adaptive
  binary $2$-query LDCs via the Kerenidis--de Wolf quantum random access code / Holevo argument.
* `PaperLib.hadamardCode_lower_bound_compatible`,
  `PaperLib.not_twoQueryLowerBound_at_eps_zero`,
  `PaperLib.not_twoQueryLowerBound_at_delta_zero`: compatibility with `PaperLib.hadamardCode`
  and sharpness at $\varepsilon = 0$ and $\delta = 0$.

## References

* J. Katz and L. Trevisan, *On the efficiency of local decoding procedures for error-correcting
  codes*, STOC 2000, pp. 80--86.
* I. Kerenidis and R. de Wolf, *Exponential lower bound for 2-query locally decodable codes
  via a quantum argument*, J. Comput. System Sci. 69 (2004), no. 3, 395--420.
* A. Nayak, *Optimal lower bounds for quantum automata and random access codes*, FOCS 1999,
  pp. 369--376.
-/

public section

noncomputable section

open scoped BigOperators ENNReal

namespace PaperLib

open Cslib.BitString (chi fourierCoeff signVal signVal_false signVal_true signVal_mul_self
  abs_signVal sum_fourierCoeff_sq_signVal_le_one)

/-! ### Positive codeword blocklength -/

private lemma pmf_bool_toReal_sum (q : PMF Bool) :
    (q false).toReal + (q true).toReal = 1 := by
  have htsum : q false + q true = 1 := by
    have ht := q.tsum_coe
    rw [tsum_fintype, Fintype.sum_bool, add_comm] at ht
    exact ht
  have hreal := congrArg ENNReal.toReal htsum
  rw [ENNReal.toReal_add (q.apply_ne_top false) (q.apply_ne_top true), ENNReal.toReal_one] at hreal
  exact hreal

/-- Any binary non-adaptive $2$-query `(δ, 1 / 2 + ε')`-LDC with `0 ≤ δ`, `0 < ε'`, and a
nonempty message index type `ι` has a nonempty codeword coordinate type `κ`. -/
theorem IsNonAdaptiveTwoQueryLDC.card_pos {ι κ : Type*} [Fintype κ] [Nonempty ι]
    {C : (ι → Bool) → (κ → Bool)} {δ ε' : ℝ} (hδ : 0 ≤ δ) (hε' : 0 < ε')
    (hC : IsNonAdaptiveTwoQueryLDC C δ (1 / 2 + ε')) : 0 < Fintype.card κ := by
  by_contra h0
  rw [not_lt, Nat.le_zero, Fintype.card_eq_zero_iff] at h0
  obtain ⟨dec, hdec⟩ := hC
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  let x₀ : ι → Bool := fun _ ↦ false
  let x₁ : ι → Bool := fun _ ↦ true
  have hsub : C x₀ = C x₁ := funext fun k ↦ False.elim (h0.false k)
  have h0_eval := hdec x₀ (C x₀) (by simpa using hδ) i₀
  have h1_eval := hdec x₁ (C x₀) (by simpa [hsub] using hδ) i₀
  have hsum := pmf_bool_toReal_sum ((dec i₀).evalPMF (C x₀))
  dsimp [x₀, x₁] at h0_eval h1_eval
  linarith

/-! ### Katz--Trevisan smoothness, Fourier expansion, and maximal matching -/

private lemma expect_eq_pi_sum {n : ℕ} (f : (Fin n → Bool) → ℝ) :
    (𝔼 x : Fin n → Bool, f x) = (∑ x : Fin n → Bool, f x) / (2 : ℝ) ^ n := by
  rw [Finset.expect_eq_sum_div_card, Finset.card_univ, Fintype.card_pi, Fintype.card_bool,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]

private lemma expect_signVal_eq_zero {n : ℕ} (i : Fin n) :
    (𝔼 x : Fin n → Bool, signVal (x i)) = 0 := by
  classical
  let e : (Fin n → Bool) ≃ (Fin n → Bool) :=
    ⟨fun x ↦ Function.update x i (!x i), fun x ↦ Function.update x i (!x i),
      fun x ↦ by ext j; by_cases h : j = i <;> simp [h],
      fun x ↦ by ext j; by_cases h : j = i <;> simp [h]⟩
  have hsum : ∑ x : Fin n → Bool, signVal (x i) = 0 := by
    have hneg : ∑ x : Fin n → Bool, signVal (x i) = -(∑ x : Fin n → Bool, signVal (x i)) := by
      calc
        ∑ x : Fin n → Bool, signVal (x i)
            = ∑ x : Fin n → Bool, signVal (e x i) := (Fintype.sum_equiv e _ _ fun _ ↦ rfl).symm
        _ = ∑ x : Fin n → Bool, -signVal (x i) := by
            refine Finset.sum_congr rfl fun x _ ↦ ?_
            simp [e]
        _ = -(∑ x : Fin n → Bool, signVal (x i)) := by rw [Finset.sum_neg_distrib]
    linarith
  rw [expect_eq_pi_sum, hsum, zero_div]

private lemma bool_pmf_toReal_eq (q : PMF Bool) (b : Bool) :
    2 * (q b).toReal - 1 = signVal b * ((q false).toReal - (q true).toReal) := by
  have hsum := pmf_bool_toReal_sum q
  cases b
  · simp only [signVal_false, one_mul]
    linarith
  · simp only [signVal_true, neg_one_mul]
    linarith

private lemma two_var_fourier_expansion (h : Bool → Bool → ℝ) (a₁ a₂ : Bool) :
    let α₀ := (h false false + h false true + h true false + h true true) / 4
    let α₁ := (h false false + h false true - h true false - h true true) / 4
    let α₂ := (h false false - h false true + h true false - h true true) / 4
    let α₁₂ := (h false false - h false true - h true false + h true true) / 4
    h a₁ a₂ = α₀ + α₁ * signVal a₁ + α₂ * signVal a₂ +
      α₁₂ * (signVal a₁ * signVal a₂) := by
  cases a₁ <;> cases a₂ <;> simp [signVal_false, signVal_true] <;> ring

private def activeCoord {m : ℕ} (B : Finset (Fin m)) : Option (Fin m) → Option (Fin m)
  | none => none
  | some j => if j ∈ B then none else some j

private lemma activeCoord_elim {m : ℕ} (B : Finset (Fin m)) (q : Option (Fin m))
    (z : Fin m → Bool) :
    q.elim false (fun j ↦ if j ∈ B then false else z j) =
      (activeCoord B q).elim false z := by
  cases q with
  | none => rfl
  | some j =>
    by_cases hj : j ∈ B <;> simp [activeCoord, hj]

private lemma activeCoord_eq_some {m : ℕ} {B : Finset (Fin m)} {q : Option (Fin m)} {u : Fin m}
    (hq : activeCoord B q = some u) : q = some u ∧ u ∉ B := by
  cases q with
  | none => simp [activeCoord] at hq
  | some u' =>
    by_cases hu' : u' ∈ B
    · simp [activeCoord, hu'] at hq
    · simp only [activeCoord, hu', ↓reduceIte, Option.some.injEq] at hq
      subst hq
      exact ⟨rfl, hu'⟩

private lemma exists_maximal_disjoint_matching {m : ℕ} (S : Finset (Fin m × Fin m)) :
    ∃ P ⊆ S,
      (∀ e₁ ∈ P, ∀ e₂ ∈ P, e₁ ≠ e₂ →
        Disjoint ({e₁.1, e₁.2} : Finset (Fin m)) {e₂.1, e₂.2}) ∧
      ∀ e ∈ S, ∃ e' ∈ P, ¬ Disjoint ({e.1, e.2} : Finset (Fin m)) {e'.1, e'.2} := by
  classical
  induction S using Finset.induction with
  | empty =>
    exact ⟨∅, Finset.Subset.rfl, fun _ h ↦ False.elim (Finset.notMem_empty _ h),
      fun _ h ↦ False.elim (Finset.notMem_empty _ h)⟩
  | @insert e S he ih =>
    obtain ⟨P, hPS, hP_disj, hP_max⟩ := ih
    by_cases hhit : ∃ e' ∈ P, ¬ Disjoint ({e.1, e.2} : Finset (Fin m)) {e'.1, e'.2}
    · refine ⟨P, hPS.trans (Finset.subset_insert e S), hP_disj, fun x hx ↦ ?_⟩
      rcases Finset.mem_insert.mp hx with hxe | hxS
      · rw [hxe]; exact hhit
      · exact hP_max x hxS
    · push Not at hhit
      refine ⟨insert e P, Finset.insert_subset_insert e hPS, ?_, fun x hx ↦ ?_⟩
      · intro e₁ he₁ e₂ he₂ hne
        rcases Finset.mem_insert.mp he₁ with he₁e | he₁P <;>
          rcases Finset.mem_insert.mp he₂ with he₂e | he₂P
        · exact False.elim (hne (he₁e.trans he₂e.symm))
        · rw [he₁e]; exact hhit e₂ he₂P
        · rw [he₂e]; exact (hhit e₁ he₁P).symm
        · exact hP_disj e₁ he₁P e₂ he₂P hne
      · rcases Finset.mem_insert.mp hx with hxe | hxS
        · rw [hxe]
          refine ⟨e, Finset.mem_insert_self e P, ?_⟩
          rw [Finset.not_disjoint_iff]
          exact ⟨e.1, Finset.mem_insert_self _ _, Finset.mem_insert_self _ _⟩
        · obtain ⟨e', he'P, hnd⟩ := hP_max x hxS
          exact ⟨e', Finset.mem_insert_of_mem he'P, hnd⟩

private lemma sum_biUnion_le_sum_of_nonneg {α β : Type*} [DecidableEq β]
    (s : Finset α) (f : α → Finset β) (g : β → ℝ) (hg : ∀ b, 0 ≤ g b) :
    ∑ b ∈ s.biUnion f, g b ≤ ∑ a ∈ s, ∑ b ∈ f a, g b := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    have hunion : ∑ b ∈ f a ∪ s.biUnion f, g b ≤
        (∑ b ∈ f a, g b) + ∑ b ∈ s.biUnion f, g b := by
      have hsplit : ∑ b ∈ f a ∪ s.biUnion f, g b + ∑ b ∈ f a ∩ s.biUnion f, g b =
          (∑ b ∈ f a, g b) + ∑ b ∈ s.biUnion f, g b := Finset.sum_union_inter
      have hinter_nn : 0 ≤ ∑ b ∈ f a ∩ s.biUnion f, g b :=
        Finset.sum_nonneg fun b _ ↦ hg b
      linarith
    exact hunion.trans (add_le_add le_rfl ih)

/-- **Katz--Trevisan smoothness and maximal matching lemma** for binary non-adaptive
$2$-query LDCs: for every message coordinate `i : Fin n`, either at least
`(δ * ε' / 8) * m` codeword coordinates have linear correlation `≥ ε' / 3` with `x i`,
or there is a pairwise vertex-disjoint matching of at least `(δ * ε' / 8) * m` pairs
`{j, k}` (`j < k`) whose pairwise product has correlation `≥ ε' / 3` with `x i`. -/
theorem IsNonAdaptiveTwoQueryLDC.exists_linear_or_matching
    {n m : ℕ} {C : (Fin n → Bool) → (Fin m → Bool)}
    {δ ε' : ℝ} (hδ : 0 < δ) (hε' : 0 < ε')
    (hC : IsNonAdaptiveTwoQueryLDC C δ (1 / 2 + ε')) (i : Fin n) :
    (∃ L : Finset (Fin m),
      (δ * ε' / 8) * (m : ℝ) ≤ (L.card : ℝ) ∧
      ∀ j ∈ L, ε' / 3 ≤
        |(∑ x : Fin n → Bool,
          (if x i then (-1 : ℝ) else 1) * (if C x j then (-1 : ℝ) else 1)) /
            (2 : ℝ) ^ n|) ∨
    (∃ P : Finset (Fin m × Fin m),
      (∀ e ∈ P, e.1 < e.2) ∧
      (∀ e₁ ∈ P, ∀ e₂ ∈ P, e₁ ≠ e₂ →
        Disjoint ({e₁.1, e₁.2} : Finset (Fin m)) {e₂.1, e₂.2}) ∧
      (δ * ε' / 8) * (m : ℝ) ≤ (P.card : ℝ) ∧
      ∀ e ∈ P, ε' / 3 ≤
        |(∑ x : Fin n → Bool,
          (if x i then (-1 : ℝ) else 1) *
            (if C x e.1 then (-1 : ℝ) else 1) *
            (if C x e.2 then (-1 : ℝ) else 1)) /
            (2 : ℝ) ^ n|) := by
  classical
  have _ : Nonempty (Fin n) := ⟨i⟩
  have hm_pos : 0 < m := by simpa [Fintype.card_fin] using hC.card_pos hδ.le hε'
  have hm_rpos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
  obtain ⟨dec, hdec⟩ := hC
  let d := dec i
  let Pdist := d.pairDist
  let qprob : Fin m → ℝ := fun j ↦
    ∑ p ∈ Finset.univ.filter (fun p : Option (Fin m) × Option (Fin m) ↦
      p.1 = some j ∨ p.2 = some j), (Pdist p).toReal
  have hP_nonneg (p : Option (Fin m) × Option (Fin m)) : 0 ≤ (Pdist p).toReal :=
    ENNReal.toReal_nonneg
  have hP_sum : ∑ p : Option (Fin m) × Option (Fin m), (Pdist p).toReal = 1 := by
    have ht := Pdist.tsum_coe
    rw [tsum_fintype] at ht
    have hreal := congrArg ENNReal.toReal ht
    rwa [ENNReal.toReal_sum (fun p _ ↦ Pdist.apply_ne_top p), ENNReal.toReal_one] at hreal
  have hqprob_sum_le : ∑ j : Fin m, qprob j ≤ 2 := by
    have hswap : ∑ j : Fin m, qprob j =
        ∑ p : Option (Fin m) × Option (Fin m),
          ((Finset.univ.filter fun j : Fin m ↦ p.1 = some j ∨ p.2 = some j).card : ℝ) *
            (Pdist p).toReal := by
      simp_rw [qprob, Finset.sum_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [Finset.card_filter]
      simp_rw [Nat.cast_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> simp
    rw [hswap]
    calc
      ∑ p : Option (Fin m) × Option (Fin m),
          ((Finset.univ.filter fun j : Fin m ↦ p.1 = some j ∨ p.2 = some j).card : ℝ) *
            (Pdist p).toReal
          ≤ ∑ p : Option (Fin m) × Option (Fin m), (2 : ℝ) * (Pdist p).toReal := by
            refine Finset.sum_le_sum fun p _ ↦ mul_le_mul_of_nonneg_right ?_ (hP_nonneg p)
            have hsub : (Finset.univ.filter fun j : Fin m ↦ p.1 = some j ∨ p.2 = some j) ⊆
                p.1.toFinset ∪ p.2.toFinset := fun j hj ↦ by
              simpa only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
                Option.mem_toFinset, Option.mem_def] using hj
            have hcard :
                (Finset.univ.filter fun j : Fin m ↦ p.1 = some j ∨ p.2 = some j).card ≤ 2 :=
              (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
                (add_le_add (by cases p.1 <;> simp : p.1.toFinset.card ≤ 1)
                  (by cases p.2 <;> simp : p.2.toFinset.card ≤ 1)))
            exact_mod_cast hcard
      _ = 2 := by rw [← Finset.mul_sum, hP_sum, mul_one]
  let thresh : ℝ := 2 / (δ * (m : ℝ))
  have hthresh_pos : 0 < thresh := by positivity
  let B : Finset (Fin m) := Finset.univ.filter fun j ↦ thresh < qprob j
  have hB_card : (B.card : ℝ) ≤ δ * (m : ℝ) := by
    have hle : (B.card : ℝ) * thresh ≤ 2 := by
      calc
        (B.card : ℝ) * thresh = ∑ _j ∈ B, thresh := by simp [Finset.sum_const]
        _ ≤ ∑ j ∈ B, qprob j := Finset.sum_le_sum fun j hj ↦ (Finset.mem_filter.mp hj).2.le
        _ ≤ ∑ j : Fin m, qprob j :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ B)
              fun j _ _ ↦ Finset.sum_nonneg fun p _ ↦ hP_nonneg p
        _ ≤ 2 := hqprob_sum_le
    have hmul := mul_le_mul_of_nonneg_right hle (by positivity : 0 ≤ δ * (m : ℝ) / 2)
    have hLHS : (B.card : ℝ) * thresh * (δ * (m : ℝ) / 2) = (B.card : ℝ) := by
      dsimp only [thresh]; field_simp [hδ.ne', hm_rpos.ne']
    linarith
  let y_of : (Fin n → Bool) → (Fin m → Bool) := fun x j ↦ if j ∈ B then false else C x j
  have hy_dist (x : Fin n → Bool) : relHammingDist (y_of x) (C x) ≤ δ := by
    rw [relHammingDist_le_iff_hammingDist_le (by simpa [Fintype.card_fin] using hm_pos)]
    have hsub : (Finset.univ.filter fun j : Fin m ↦ y_of x j ≠ C x j) ⊆ B := fun j hj ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, y_of] at hj
      by_contra hjB; simp [hjB] at hj
    exact (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans
      (by simpa [Fintype.card_fin] using hB_card)
  let hfun : (Option (Fin m) × Option (Fin m)) → Bool → Bool → ℝ := fun p a₁ a₂ ↦
    (d.outputDist p.1 p.2 a₁ a₂ false).toReal - (d.outputDist p.1 p.2 a₁ a₂ true).toReal
  have hhfun_abs (p : Option (Fin m) × Option (Fin m)) (a₁ a₂ : Bool) : |hfun p a₁ a₂| ≤ 1 := by
    dsimp only [hfun]
    have hf0 : 0 ≤ (d.outputDist p.1 p.2 a₁ a₂ false).toReal := ENNReal.toReal_nonneg
    have ht0 : 0 ≤ (d.outputDist p.1 p.2 a₁ a₂ true).toReal := ENNReal.toReal_nonneg
    have hsum := pmf_bool_toReal_sum (d.outputDist p.1 p.2 a₁ a₂)
    rw [abs_le]; constructor <;> linarith
  have heval_x (x : Fin n → Bool) :
      2 * ε' ≤ ∑ p : Option (Fin m) × Option (Fin m), (Pdist p).toReal *
        (signVal (x i) * hfun p ((activeCoord B p.1).elim false (C x))
          ((activeCoord B p.2).elim false (C x))) := by
    have hdec_x := hdec x (y_of x) (hy_dist x) i
    have heval_eq : (d.evalPMF (y_of x) (x i)).toReal =
        ∑ p : Option (Fin m) × Option (Fin m), (Pdist p).toReal *
          (d.outputDist p.1 p.2 ((activeCoord B p.1).elim false (C x))
            ((activeCoord B p.2).elim false (C x)) (x i)).toReal := by
      rw [NonAdaptiveTwoQueryDecoder.evalPMF_def, PMF.bind_apply, tsum_fintype,
        ENNReal.toReal_sum fun p _ ↦
          ENNReal.mul_ne_top (Pdist.apply_ne_top p) (PMF.apply_ne_top _ _)]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [ENNReal.toReal_mul, ← activeCoord_elim B p.1 (C x), ← activeCoord_elim B p.2 (C x)]
      rfl
    have h2 : 1 + 2 * ε' ≤ 2 * (d.evalPMF (y_of x) (x i)).toReal := by linarith
    rw [heval_eq, Finset.mul_sum] at h2
    have hsub1 : 2 * ε' ≤
        ∑ p : Option (Fin m) × Option (Fin m), (Pdist p).toReal *
          (2 * (d.outputDist p.1 p.2 ((activeCoord B p.1).elim false (C x))
            ((activeCoord B p.2).elim false (C x)) (x i)).toReal - 1) := by
      have hsimp : (∑ p : Option (Fin m) × Option (Fin m), (Pdist p).toReal *
          (2 * (d.outputDist p.1 p.2 ((activeCoord B p.1).elim false (C x))
            ((activeCoord B p.2).elim false (C x)) (x i)).toReal - 1)) =
          (∑ p : Option (Fin m) × Option (Fin m), 2 * ((Pdist p).toReal *
            (d.outputDist p.1 p.2 ((activeCoord B p.1).elim false (C x))
              ((activeCoord B p.2).elim false (C x)) (x i)).toReal)) - 1 := by
        simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib, hP_sum]
        congr 1; exact Finset.sum_congr rfl fun p _ ↦ by ring
      rw [hsimp]; linarith
    exact hsub1.trans_eq (Finset.sum_congr rfl fun p _ ↦ by rw [bool_pmf_toReal_eq])
  let η : (Option (Fin m) × Option (Fin m)) → ℝ := fun p ↦
    𝔼 x : Fin n → Bool,
      signVal (x i) * hfun p ((activeCoord B p.1).elim false (C x))
        ((activeCoord B p.2).elim false (C x))
  have hη_exp : 2 * ε' ≤ ∑ p : Option (Fin m) × Option (Fin m), (Pdist p).toReal * η p := by
    have havg : 2 * ε' ≤ 𝔼 x : Fin n → Bool,
        ∑ p : Option (Fin m) × Option (Fin m), (Pdist p).toReal *
          (signVal (x i) * hfun p ((activeCoord B p.1).elim false (C x))
            ((activeCoord B p.2).elim false (C x))) := by
      calc
        2 * ε' = 𝔼 _x : Fin n → Bool, (2 * ε') :=
          (Finset.expect_const Finset.univ_nonempty _).symm
        _ ≤ _ := Finset.expect_le_expect fun x _ ↦ heval_x x
    rw [Finset.expect_sum_comm] at havg
    exact havg.trans_eq (Finset.sum_congr rfl fun p _ ↦ (Finset.mul_expect _ _ _).symm)
  have hη_le_one (p : Option (Fin m) × Option (Fin m)) : η p ≤ 1 := by
    refine (Finset.expect_le_expect fun x _ ↦ ?_).trans_eq
      (Finset.expect_const Finset.univ_nonempty 1)
    calc
      signVal (x i) * hfun p _ _ ≤ |signVal (x i) * hfun p _ _| := le_abs_self _
      _ = |signVal (x i)| * |hfun p _ _| := abs_mul _ _
      _ = |hfun p _ _| := by rw [abs_signVal, one_mul]
      _ ≤ 1 := hhfun_abs p _ _
  let Gp : Finset (Option (Fin m) × Option (Fin m)) := Finset.univ.filter fun p ↦ ε' ≤ η p
  have hGp_prob : ε' ≤ ∑ p ∈ Gp, (Pdist p).toReal := by
    have hsplit : ∑ p : Option (Fin m) × Option (Fin m), (Pdist p).toReal * η p =
        (∑ p ∈ Gp, (Pdist p).toReal * η p) + (∑ p ∈ Gpᶜ, (Pdist p).toReal * η p) :=
      (Finset.sum_add_sum_compl Gp _).symm
    have hpart1 : ∑ p ∈ Gp, (Pdist p).toReal * η p ≤ ∑ p ∈ Gp, (Pdist p).toReal :=
      Finset.sum_le_sum fun p _ ↦ mul_le_of_le_one_right (hP_nonneg p) (hη_le_one p)
    have hpart2 : ∑ p ∈ Gpᶜ, (Pdist p).toReal * η p ≤ (∑ p ∈ Gpᶜ, (Pdist p).toReal) * ε' := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun p hp ↦ ?_
      have hlt : η p < ε' := by
        simpa only [Gp, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and, not_le]
          using hp
      exact mul_le_mul_of_nonneg_left hlt.le (hP_nonneg p)
    have hc1 : ∑ p ∈ Gpᶜ, (Pdist p).toReal ≤ 1 := by
      rw [← hP_sum]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun p _ _ ↦ hP_nonneg p
    nlinarith
  let linCorr : Fin m → ℝ := fun j ↦
    𝔼 x : Fin n → Bool, signVal (x i) * signVal (C x j)
  let quadCorr : Fin m → Fin m → ℝ := fun j k ↦
    𝔼 x : Fin n → Bool, signVal (x i) * signVal (C x j) * signVal (C x k)
  let L : Finset (Fin m) := Finset.univ.filter fun j ↦ j ∉ B ∧ ε' / 3 ≤ |linCorr j|
  let E : Finset (Fin m × Fin m) :=
    Finset.univ.filter fun e ↦ e.1 < e.2 ∧ e.1 ∉ B ∧ e.2 ∉ B ∧ ε' / 3 ≤ |quadCorr e.1 e.2|
  obtain ⟨P, hPE, hP_disj, hP_max⟩ := exists_maximal_disjoint_matching E
  have hP_lt : ∀ e ∈ P, e.1 < e.2 := fun e he ↦ (Finset.mem_filter.mp (hPE he)).2.1
  let VP : Finset (Fin m) := P.biUnion fun e ↦ {e.1, e.2}
  have hLVP_notMem : ∀ u ∈ L ∪ VP, u ∉ B := by
    intro u hu
    rcases Finset.mem_union.mp hu with huL | huVP
    · exact (Finset.mem_filter.mp huL).2.1
    · obtain ⟨e, heP, hue⟩ := Finset.mem_biUnion.mp huVP
      have heE := Finset.mem_filter.mp (hPE heP)
      rcases Finset.mem_insert.mp hue with rfl | hue2
      · exact heE.2.2.1
      · rw [Finset.mem_singleton.mp hue2]; exact heE.2.2.2.1
  have hGp_cover : ∀ p ∈ Gp, ∃ u ∈ L ∪ VP, p.1 = some u ∨ p.2 = some u := by
    intro p hp
    have hη_ge : ε' ≤ η p := (Finset.mem_filter.mp hp).2
    let h := hfun p
    let α₀ := (h false false + h false true + h true false + h true true) / 4
    let α₁ := (h false false + h false true - h true false - h true true) / 4
    let α₂ := (h false false - h false true + h true false - h true true) / 4
    let α₁₂ := (h false false - h false true - h true false + h true true) / 4
    have h00 := abs_le.mp (hhfun_abs p false false)
    have h01 := abs_le.mp (hhfun_abs p false true)
    have h10 := abs_le.mp (hhfun_abs p true false)
    have h11 := abs_le.mp (hhfun_abs p true true)
    have hα₁ : |α₁| ≤ 1 := by dsimp [α₁]; rw [abs_le]; constructor <;> linarith
    have hα₂ : |α₂| ≤ 1 := by dsimp [α₂]; rw [abs_le]; constructor <;> linarith
    have hα₁₂ : |α₁₂| ≤ 1 := by dsimp [α₁₂]; rw [abs_le]; constructor <;> linarith
    have hα_left : |α₁ + α₁₂| ≤ 1 := by
      rw [show α₁ + α₁₂ = (h false false - h true false) / 2 by dsimp [α₁, α₁₂]; ring, abs_le]
      constructor <;> linarith
    have hα_right : |α₂ + α₁₂| ≤ 1 := by
      rw [show α₂ + α₁₂ = (h false false - h false true) / 2 by dsimp [α₂, α₁₂]; ring, abs_le]
      constructor <;> linarith
    cases hq1 : activeCoord B p.1 with
    | none =>
      cases hq2 : activeCoord B p.2 with
      | none =>
        have hη0 : η p = 0 := by
          dsimp only [η]; simp only [hq1, hq2, Option.elim_none]
          rw [show (fun x : Fin n → Bool ↦ signVal (x i) * hfun p false false) =
              fun x ↦ hfun p false false * signVal (x i) from funext fun x ↦ mul_comm _ _,
            ← Finset.mul_expect, expect_signVal_eq_zero, mul_zero]
        linarith
      | some k =>
        obtain ⟨hp2_eq, hkB⟩ := activeCoord_eq_some hq2
        have hη_eq : η p = (α₂ + α₁₂) * linCorr k := by
          have hfn : (fun x : Fin n → Bool ↦
              signVal (x i) * hfun p ((activeCoord B p.1).elim false (C x))
                ((activeCoord B p.2).elim false (C x))) =
              fun x ↦ (α₀ + α₁) * signVal (x i) +
                (α₂ + α₁₂) * (signVal (x i) * signVal (C x k)) := funext fun x ↦ by
            rw [hq1, hq2, Option.elim_none, Option.elim_some]
            change signVal (x i) * h false (C x k) = _
            rw [two_var_fourier_expansion h false (C x k), signVal_false]; ring
          dsimp only [η, linCorr]
          rw [hfn, Finset.expect_add_distrib, ← Finset.mul_expect,
            expect_signVal_eq_zero, mul_zero, zero_add, ← Finset.mul_expect]
        have hlin_ge : ε' / 3 ≤ |linCorr k| := by
          have hη_abs : ε' ≤ |η p| := hη_ge.trans (le_abs_self _)
          rw [hη_eq, abs_mul] at hη_abs
          have hle1 : |α₂ + α₁₂| * |linCorr k| ≤ 1 * |linCorr k| :=
            mul_le_mul_of_nonneg_right hα_right (abs_nonneg _)
          linarith
        exact ⟨k, Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hkB, hlin_ge⟩),
          Or.inr hp2_eq⟩
    | some j =>
      obtain ⟨hp1_eq, hjB⟩ := activeCoord_eq_some hq1
      cases hq2 : activeCoord B p.2 with
      | none =>
        have hη_eq : η p = (α₁ + α₁₂) * linCorr j := by
          have hfn : (fun x : Fin n → Bool ↦
              signVal (x i) * hfun p ((activeCoord B p.1).elim false (C x))
                ((activeCoord B p.2).elim false (C x))) =
              fun x ↦ (α₀ + α₂) * signVal (x i) +
                (α₁ + α₁₂) * (signVal (x i) * signVal (C x j)) := funext fun x ↦ by
            rw [hq1, hq2, Option.elim_some, Option.elim_none]
            change signVal (x i) * h (C x j) false = _
            rw [two_var_fourier_expansion h (C x j) false, signVal_false]; ring
          dsimp only [η, linCorr]
          rw [hfn, Finset.expect_add_distrib, ← Finset.mul_expect,
            expect_signVal_eq_zero, mul_zero, zero_add, ← Finset.mul_expect]
        have hlin_ge : ε' / 3 ≤ |linCorr j| := by
          have hη_abs : ε' ≤ |η p| := hη_ge.trans (le_abs_self _)
          rw [hη_eq, abs_mul] at hη_abs
          have hle1 : |α₁ + α₁₂| * |linCorr j| ≤ 1 * |linCorr j| :=
            mul_le_mul_of_nonneg_right hα_left (abs_nonneg _)
          linarith
        exact ⟨j, Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hjB, hlin_ge⟩),
          Or.inl hp1_eq⟩
      | some k =>
        obtain ⟨hp2_eq, hkB⟩ := activeCoord_eq_some hq2
        have hη_eq : η p = α₁ * linCorr j + α₂ * linCorr k + α₁₂ * quadCorr j k := by
          have hfn : (fun x : Fin n → Bool ↦
              signVal (x i) * hfun p ((activeCoord B p.1).elim false (C x))
                ((activeCoord B p.2).elim false (C x))) =
              fun x ↦ α₀ * signVal (x i) + α₁ * (signVal (x i) * signVal (C x j)) +
                α₂ * (signVal (x i) * signVal (C x k)) +
                α₁₂ * (signVal (x i) * signVal (C x j) * signVal (C x k)) := funext fun x ↦ by
            rw [hq1, hq2, Option.elim_some, Option.elim_some]
            change signVal (x i) * h (C x j) (C x k) = _
            rw [two_var_fourier_expansion h (C x j) (C x k)]; ring
          dsimp only [η, linCorr, quadCorr]
          rw [hfn, Finset.expect_add_distrib, Finset.expect_add_distrib,
            Finset.expect_add_distrib, ← Finset.mul_expect,
            ← Finset.mul_expect, ← Finset.mul_expect,
            ← Finset.mul_expect, expect_signVal_eq_zero, mul_zero, zero_add]
        have hsum_abs : ε' ≤ |linCorr j| + |linCorr k| + |quadCorr j k| := by
          have hη_abs : ε' ≤ |η p| := hη_ge.trans (le_abs_self _)
          rw [hη_eq] at hη_abs
          have htri : |α₁ * linCorr j + α₂ * linCorr k + α₁₂ * quadCorr j k| ≤
              |α₁| * |linCorr j| + |α₂| * |linCorr k| + |α₁₂| * |quadCorr j k| :=
            (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl) |>.trans_eq
              (by simp only [abs_mul])
          have hle1 : |α₁| * |linCorr j| + |α₂| * |linCorr k| + |α₁₂| * |quadCorr j k| ≤
              |linCorr j| + |linCorr k| + |quadCorr j k| := by
            nlinarith [abs_nonneg (linCorr j), abs_nonneg (linCorr k), abs_nonneg (quadCorr j k)]
          exact hη_abs.trans (htri.trans hle1)
        by_cases hjL : ε' / 3 ≤ |linCorr j|
        · exact ⟨j, Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hjB, hjL⟩),
            Or.inl hp1_eq⟩
        · by_cases hkL : ε' / 3 ≤ |linCorr k|
          · exact ⟨k, Finset.mem_union_left _
              (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hkB, hkL⟩), Or.inr hp2_eq⟩
          · have hjk_quad : ε' / 3 ≤ |quadCorr j k| := by linarith
            have hjk_ne : j ≠ k := fun hjk ↦ by
              subst hjk
              have hq0 : quadCorr j j = 0 := by
                dsimp only [quadCorr]
                have hsq_id : (fun x : Fin n → Bool ↦
                    signVal (x i) * signVal (C x j) * signVal (C x j)) =
                    fun x ↦ signVal (x i) := funext fun x ↦ by
                  rw [mul_assoc, signVal_mul_self, mul_one]
                rw [hsq_id, expect_signVal_eq_zero]
              rw [hq0, abs_zero] at hjk_quad; linarith
            let e : Fin m × Fin m := if j < k then (j, k) else (k, j)
            have he_mem : e ∈ E := by
              rcases lt_or_gt_of_ne hjk_ne with hlt | hgt
              · have heq : e = (j, k) := by simp [e, hlt]
                rw [heq]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, hjB, hkB, hjk_quad⟩
              · have heq : e = (k, j) := by simp [e, not_lt.mpr hgt.le]
                rw [heq]
                refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt, hkB, hjB, ?_⟩
                simpa only [quadCorr, mul_right_comm] using hjk_quad
            obtain ⟨e', he'P, hnd⟩ := hP_max e he_mem
            rw [Finset.not_disjoint_iff] at hnd
            obtain ⟨u, hu1, hu2⟩ := hnd
            have huVP : u ∈ VP := Finset.mem_biUnion.mpr ⟨e', he'P, hu2⟩
            have hu_jk : u = j ∨ u = k := by
              have hsub_jk : ({e.1, e.2} : Finset (Fin m)) = {j, k} := by
                rcases lt_or_gt_of_ne hjk_ne with hlt | hgt
                · simp [e, hlt]
                · simp [e, not_lt.mpr hgt.le, Finset.pair_comm]
              rw [hsub_jk] at hu1
              rcases Finset.mem_insert.mp hu1 with rfl | hu1'
              · exact Or.inl rfl
              · exact Or.inr (Finset.mem_singleton.mp hu1')
            rcases hu_jk with rfl | rfl
            · exact ⟨u, Finset.mem_union_right _ huVP, Or.inl hp1_eq⟩
            · exact ⟨u, Finset.mem_union_right _ huVP, Or.inr hp2_eq⟩
  have hVP_card : VP.card = 2 * P.card := by
    dsimp only [VP]
    rw [Finset.card_biUnion (fun e₁ he₁ e₂ he₂ hne ↦ hP_disj e₁ he₁ e₂ he₂ hne)]
    calc
      ∑ e ∈ P, ({e.1, e.2} : Finset (Fin m)).card = ∑ _e ∈ P, 2 :=
        Finset.sum_congr rfl fun e he ↦ Finset.card_pair (hP_lt e he).ne
      _ = 2 * P.card := by simp [Finset.sum_const, mul_comm]
  have hunion_bound : ε' ≤ ((L.card : ℝ) + 2 * (P.card : ℝ)) * thresh := by
    calc
      ε' ≤ ∑ p ∈ Gp, (Pdist p).toReal := hGp_prob
      _ ≤ ∑ p ∈ (L ∪ VP).biUnion (fun u ↦
            Finset.univ.filter fun p : Option (Fin m) × Option (Fin m) ↦
              p.1 = some u ∨ p.2 = some u), (Pdist p).toReal := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun p _ _ ↦ hP_nonneg p
          intro p hp; obtain ⟨u, hu, hpu⟩ := hGp_cover p hp
          exact Finset.mem_biUnion.mpr ⟨u, hu, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpu⟩⟩
      _ ≤ ∑ u ∈ L ∪ VP, qprob u :=
          sum_biUnion_le_sum_of_nonneg (L ∪ VP)
            (fun u ↦ Finset.univ.filter fun p : Option (Fin m) × Option (Fin m) ↦
              p.1 = some u ∨ p.2 = some u)
            (fun p ↦ (Pdist p).toReal) hP_nonneg
      _ ≤ ∑ _u ∈ L ∪ VP, thresh := Finset.sum_le_sum fun u hu ↦ by
          simpa only [B, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] using
            hLVP_notMem u hu
      _ = ((L ∪ VP).card : ℝ) * thresh := by simp [Finset.sum_const]
      _ ≤ ((L.card : ℝ) + (VP.card : ℝ)) * thresh :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_union_le L VP) hthresh_pos.le
      _ = ((L.card : ℝ) + 2 * (P.card : ℝ)) * thresh := by
          rw [hVP_card, Nat.cast_mul, Nat.cast_ofNat]
  have hcomb : (δ * ε' / 2) * (m : ℝ) ≤ (L.card : ℝ) + 2 * (P.card : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_right hunion_bound (by positivity : 0 ≤ δ * (m : ℝ) / 2)
    have hRHS : ((L.card : ℝ) + 2 * (P.card : ℝ)) * thresh * (δ * (m : ℝ) / 2) =
        (L.card : ℝ) + 2 * (P.card : ℝ) := by
      dsimp only [thresh]; field_simp [hδ.ne', hm_rpos.ne']
    linarith
  by_cases hL_ge : (δ * ε' / 8) * (m : ℝ) ≤ (L.card : ℝ)
  · refine Or.inl ⟨L, hL_ge, fun j hj ↦ ?_⟩
    simpa only [linCorr, expect_eq_pi_sum, signVal] using (Finset.mem_filter.mp hj).2.2
  · refine Or.inr ⟨P, hP_lt, hP_disj, by linarith, fun e he ↦ ?_⟩
    simpa only [quadCorr, expect_eq_pi_sum, signVal] using
      (Finset.mem_filter.mp (hPE he)).2.2.2.2

/-! ### Bessel / Parseval elimination and matching POVMs -/

private lemma sum_sq_linear_corr_le_one {n m : ℕ} (C : (Fin n → Bool) → (Fin m → Bool))
    (j : Fin m) :
    ∑ i : Fin n, (𝔼 x : Fin n → Bool, signVal (x i) * signVal (C x j)) ^ 2 ≤ 1 := by
  classical
  have hcoeff (i : Fin n) :
      fourierCoeff (fun x ↦ signVal (C x j)) {i} =
        𝔼 x : Fin n → Bool, signVal (x i) * signVal (C x j) := by
    simp only [fourierCoeff, chi, Finset.prod_singleton]
    refine Finset.expect_congr rfl fun x _ ↦ ?_
    cases x i <;> simp [signVal_true, signVal_false]
  simp_rw [← hcoeff]
  let g : Fin n ↪ Finset (Fin n) := ⟨fun i ↦ {i}, Finset.singleton_injective⟩
  have hmap : ∑ i : Fin n, fourierCoeff (fun x ↦ signVal (C x j)) {i} ^ 2 =
      ∑ S ∈ (Finset.univ : Finset (Fin n)).map g,
        fourierCoeff (fun x ↦ signVal (C x j)) S ^ 2 := by
    rw [Finset.sum_map]; rfl
  rw [hmap]
  exact sum_fourierCoeff_sq_signVal_le_one (fun x ↦ C x j) _

private lemma two_query_nonAdaptive_lower_bound_core
    {δ ε' : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ < 1) (hε'₀ : 0 < ε') (_hε'₁ : ε' ≤ 1 / 2) :
    ∃ c ∈ Set.Ioo (0 : ℝ) 1,
      ∀ {n m : ℕ}, 0 < n → ∀ (C : (Fin n → Bool) → (Fin m → Bool)),
        IsNonAdaptiveTwoQueryLDC C δ (1 / 2 + ε') →
        (2 : ℝ) ^ (c * (n : ℝ) - 1) ≤ (m : ℝ) := by
  classical
  let γ₀ : ℝ := δ * ε' ^ 2 / 12
  have hγ₀_pos : 0 < γ₀ := by positivity
  let c₀ : ℝ := γ₀ ^ 2 / 2
  have hc₀_pos : 0 < c₀ := by positivity
  let K₁ : ℝ := 72 / (δ * ε' ^ 3)
  have hK₁_pos : 0 < K₁ := by positivity
  let N₀ : ℝ := 1 + 2 * K₁
  have hN₀_pos : 0 < N₀ := by dsimp only [N₀]; positivity
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let c : ℝ := min (1 / N₀) (min (c₀ / (2 * Real.log 2)) (1 / 2))
  have hc_pos : 0 < c := by
    dsimp only [c]; exact lt_min (by positivity) (lt_min (by positivity) (by norm_num))
  have hc_lt_one : c < 1 := by
    have hle : c ≤ 1 / 2 := (min_le_right _ _).trans (min_le_right _ _)
    linarith
  refine ⟨c, ⟨hc_pos, hc_lt_one⟩, fun {n m} hn C hC ↦ ?_⟩
  have hm_pos : 0 < m := by
    have _ : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
    simpa [Fintype.card_fin] using hC.card_pos hδ₀.le hε'₀
  have hm_rpos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
  have hm_one : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_pos
  by_cases hn_small : (n : ℝ) ≤ N₀
  · have hcn_le : c * (n : ℝ) ≤ 1 := by
      calc
        c * (n : ℝ) ≤ (1 / N₀) * N₀ :=
          mul_le_mul (min_le_left _ _) hn_small (Nat.cast_nonneg n) (by positivity)
        _ = 1 := one_div_mul_cancel hN₀_pos.ne'
    calc
      (2 : ℝ) ^ (c * (n : ℝ) - 1) ≤ (2 : ℝ) ^ (0 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ = 1 := Real.rpow_zero 2
      _ ≤ (m : ℝ) := hm_one
  · push Not at hn_small
    have hdich (i : Fin n) := hC.exists_linear_or_matching hδ₀ hε'₀ i
    let linPred : Fin n → Prop := fun i ↦
      ∃ L : Finset (Fin m),
        (δ * ε' / 8) * (m : ℝ) ≤ (L.card : ℝ) ∧
        ∀ j ∈ L, ε' / 3 ≤
          |𝔼 x : Fin n → Bool, signVal (x i) * signVal (C x j)|
    let I₁ : Finset (Fin n) := Finset.univ.filter linPred
    let I₂ : Finset (Fin n) := Finset.univ \ I₁
    have hI₁_card : (I₁.card : ℝ) ≤ K₁ := by
      let L_of : Fin n → Finset (Fin m) := fun i ↦ Finset.univ.filter fun j : Fin m ↦
        ε' / 3 ≤ |𝔼 x : Fin n → Bool, signVal (x i) * signVal (C x j)|
      have hL_card : ∀ i ∈ I₁, (δ * ε' / 8) * (m : ℝ) ≤ ((L_of i).card : ℝ) := fun i hi ↦ by
        obtain ⟨L, hLc, hLcorr⟩ := (Finset.mem_filter.mp hi).2
        exact hLc.trans (Nat.cast_le.mpr (Finset.card_le_card fun j hj ↦
          Finset.mem_filter.mpr ⟨Finset.mem_univ j, hLcorr j hj⟩))
      have hlower : (I₁.card : ℝ) * ((δ * ε' / 8) * (m : ℝ)) * (ε' / 3) ^ 2 ≤
          ∑ i ∈ I₁, ∑ j ∈ L_of i,
            (𝔼 x : Fin n → Bool, signVal (x i) * signVal (C x j)) ^ 2 := by
        calc
          (I₁.card : ℝ) * ((δ * ε' / 8) * (m : ℝ)) * (ε' / 3) ^ 2
              = ∑ _i ∈ I₁, ((δ * ε' / 8) * (m : ℝ)) * (ε' / 3) ^ 2 := by
                simp [Finset.sum_const, mul_assoc]
          _ ≤ ∑ i ∈ I₁, ∑ _j ∈ L_of i, (ε' / 3) ^ 2 := by
              refine Finset.sum_le_sum fun i hi ↦ ?_
              simp only [Finset.sum_const, nsmul_eq_mul]
              exact mul_le_mul_of_nonneg_right (hL_card i hi) (sq_nonneg _)
          _ ≤ ∑ i ∈ I₁, ∑ j ∈ L_of i,
                (𝔼 x : Fin n → Bool, signVal (x i) * signVal (C x j)) ^ 2 := by
              refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j hj ↦ ?_
              have hge : ε' / 3 ≤
                  |𝔼 x : Fin n → Bool, signVal (x i) * signVal (C x j)| :=
                (Finset.mem_filter.mp hj).2
              nlinarith [sq_abs (𝔼 x : Fin n → Bool, signVal (x i) * signVal (C x j))]
      have hupper : ∑ i ∈ I₁, ∑ j ∈ L_of i,
            (𝔼 x : Fin n → Bool, signVal (x i) * signVal (C x j)) ^ 2 ≤ (m : ℝ) := by
        calc
          ∑ i ∈ I₁, ∑ j ∈ L_of i,
              (𝔼 x : Fin n → Bool, signVal (x i) * signVal (C x j)) ^ 2
              ≤ ∑ i ∈ I₁, ∑ j : Fin m,
                  (𝔼 x : Fin n → Bool, signVal (x i) * signVal (C x j)) ^ 2 :=
                Finset.sum_le_sum fun i _ ↦
                  Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
                    fun _ _ _ ↦ sq_nonneg _
          _ ≤ ∑ i : Fin n, ∑ j : Fin m,
                  (𝔼 x : Fin n → Bool, signVal (x i) * signVal (C x j)) ^ 2 :=
                Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
                  fun _ _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
          _ = ∑ j : Fin m, ∑ i : Fin n,
                  (𝔼 x : Fin n → Bool, signVal (x i) * signVal (C x j)) ^ 2 :=
                Finset.sum_comm
          _ ≤ ∑ _j : Fin m, (1 : ℝ) :=
                Finset.sum_le_sum fun j _ ↦ sum_sq_linear_corr_le_one C j
          _ = (m : ℝ) := by simp [Finset.sum_const]
      have hprod : (I₁.card : ℝ) * ((δ * ε' ^ 3 / 72) * (m : ℝ)) ≤ (m : ℝ) := by
        have hcomb := hlower.trans hupper; linarith
      have hdiv := (le_div_iff₀ (by positivity : 0 < (δ * ε' ^ 3 / 72) * (m : ℝ))).mpr hprod
      have heqK₁ : (m : ℝ) / ((δ * ε' ^ 3 / 72) * (m : ℝ)) = K₁ := by
        dsimp only [K₁]; field_simp [hδ₀.ne', hε'₀.ne', hm_rpos.ne']
      exact heqK₁ ▸ hdiv
    have hI₂_card_ge : (n : ℝ) - K₁ ≤ (I₂.card : ℝ) := by
      have hcard_eq : I₁.card + I₂.card = n := by
        have h := Finset.card_sdiff_add_card_inter (Finset.univ : Finset (Fin n)) I₁
        rw [Finset.univ_inter] at h
        have h1 : I₂.card + I₁.card = Fintype.card (Fin n) := h
        rw [Fintype.card_fin] at h1; omega
      have hreal : (I₁.card : ℝ) + (I₂.card : ℝ) = (n : ℝ) := by exact_mod_cast hcard_eq
      linarith
    have hquad_of : ∀ i ∈ I₂, ∃ P : Finset (Fin m × Fin m),
        (∀ e ∈ P, e.1 < e.2) ∧
        (∀ e₁ ∈ P, ∀ e₂ ∈ P, e₁ ≠ e₂ →
          Disjoint ({e₁.1, e₁.2} : Finset (Fin m)) {e₂.1, e₂.2}) ∧
        (δ * ε' / 8) * (m : ℝ) ≤ (P.card : ℝ) ∧
        ∀ e ∈ P, ε' / 3 ≤
          |𝔼 x : Fin n → Bool, signVal (x i) * signVal (C x e.1) * signVal (C x e.2)| := by
      intro i hi
      have hnlin : ¬ linPred i := fun h ↦
        (Finset.mem_sdiff.mp hi).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩)
      rcases hdich i with ⟨L, hLc, hLcorr⟩ | ⟨P, hPlt, hPdisj, hPc, hPcorr⟩
      · exfalso; apply hnlin
        exact ⟨L, hLc, fun j hj ↦ by
          simpa only [expect_eq_pi_sum, signVal] using hLcorr j hj⟩
      · exact ⟨P, hPlt, hPdisj, hPc, fun e he ↦ by
          simpa only [expect_eq_pi_sum, signVal] using hPcorr e he⟩
    let P_of : Fin n → Finset (Fin m × Fin m) := fun i ↦
      if hi : i ∈ I₂ then (hquad_of i hi).choose else ∅
    have hP_lt (i : Fin n) : ∀ e ∈ P_of i, e.1 < e.2 := fun e he ↦ by
      by_cases hi : i ∈ I₂
      · simp only [P_of, dite_eq_left hi] at he; exact (hquad_of i hi).choose_spec.1 e he
      · simp [P_of, hi] at he
    have hP_disj (i : Fin n) : ∀ e₁ ∈ P_of i, ∀ e₂ ∈ P_of i, e₁ ≠ e₂ →
        Disjoint ({e₁.1, e₁.2} : Finset (Fin m)) {e₂.1, e₂.2} := fun e₁ he₁ e₂ he₂ hne ↦ by
      by_cases hi : i ∈ I₂
      · simp only [P_of, dite_eq_left hi] at he₁ he₂
        exact (hquad_of i hi).choose_spec.2.1 e₁ he₁ e₂ he₂ hne
      · simp [P_of, hi] at he₁
    let sgn_of : Fin n → Fin m × Fin m → ℝ := fun i e ↦
      if 0 ≤ 𝔼 x : Fin n → Bool, signVal (x i) * signVal (C x e.1) * signVal (C x e.2)
      then 1 else -1
    have hsgn_sq (i : Fin n) (e : Fin m × Fin m) : sgn_of i e ^ 2 = 1 := by
      dsimp only [sgn_of]; split_ifs <;> norm_num
    have hquad_i : ∀ i ∈ I₂, γ₀ * (m : ℝ) ≤
        ∑ e ∈ P_of i, 2 * sgn_of i e *
          𝔼 x : Fin n → Bool, signVal (x i) * signVal (C x e.1) * signVal (C x e.2) := by
      intro i hi
      have hPc : (δ * ε' / 8) * (m : ℝ) ≤ ((P_of i).card : ℝ) := by
        simp only [P_of, dite_eq_left hi]; exact (hquad_of i hi).choose_spec.2.2.1
      have hPcorr : ∀ e ∈ P_of i, ε' / 3 ≤
          |𝔼 x : Fin n → Bool, signVal (x i) * signVal (C x e.1) * signVal (C x e.2)| :=
        fun e he ↦ by
          simp only [P_of, dite_eq_left hi] at he; exact (hquad_of i hi).choose_spec.2.2.2 e he
      have hsgn_mul (e : Fin m × Fin m) :
          sgn_of i e * (𝔼 x : Fin n → Bool,
            signVal (x i) * signVal (C x e.1) * signVal (C x e.2)) =
            |𝔼 x : Fin n → Bool, signVal (x i) * signVal (C x e.1) * signVal (C x e.2)| := by
        dsimp only [sgn_of]
        split_ifs with h0
        · rw [one_mul, abs_of_nonneg h0]
        · rw [neg_one_mul, abs_of_neg (lt_of_not_ge h0)]
      calc
        γ₀ * (m : ℝ) = 2 * ((δ * ε' / 8) * (m : ℝ)) * (ε' / 3) := by dsimp only [γ₀]; ring
        _ ≤ 2 * ((P_of i).card : ℝ) * (ε' / 3) := by nlinarith
        _ = ∑ _e ∈ P_of i, 2 * (ε' / 3) := by
            simp [Finset.sum_const, mul_assoc, mul_comm, mul_left_comm]
        _ ≤ ∑ e ∈ P_of i, 2 * sgn_of i e *
              𝔼 x : Fin n → Bool, signVal (x i) * signVal (C x e.1) * signVal (C x e.2) := by
            refine Finset.sum_le_sum fun e he ↦ ?_
            rw [mul_assoc, hsgn_mul]
            exact mul_le_mul_of_nonneg_left (hPcorr e he) (by norm_num)
    have hm_exp_bound : Real.exp (c₀ * (I₂.card : ℝ)) ≤ (m : ℝ) :=
      holevo_matching_bound hm_pos C I₂ P_of hP_lt hP_disj sgn_of hsgn_sq hγ₀_pos hquad_i
    have hexp_diff : (c₀ / 2) * (n : ℝ) ≤ c₀ * (I₂.card : ℝ) := by
      have hN₀_le : 2 * K₁ ≤ (n : ℝ) := by
        have : 2 * K₁ ≤ N₀ := by dsimp only [N₀]; linarith
        exact this.trans hn_small.le
      nlinarith [hI₂_card_ge]
    calc
      (2 : ℝ) ^ (c * (n : ℝ) - 1)
          ≤ (2 : ℝ) ^ (c * (n : ℝ)) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ = Real.exp (Real.log 2 * (c * (n : ℝ))) :=
          Real.rpow_def_of_pos (by norm_num) (c * (n : ℝ))
      _ ≤ Real.exp ((c₀ / 2) * (n : ℝ)) := by
          refine Real.exp_le_exp.mpr ?_
          have hc2 : c ≤ c₀ / (2 * Real.log 2) := (min_le_right _ _).trans (min_le_left _ _)
          have hmul : Real.log 2 * c ≤ c₀ / 2 := by
            have := mul_le_mul_of_nonneg_left hc2 hlog2_pos.le
            rwa [show Real.log 2 * (c₀ / (2 * Real.log 2)) = c₀ / 2 by
              field_simp [hlog2_pos.ne']] at this
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_right hmul (Nat.cast_nonneg n)
      _ ≤ Real.exp (c₀ * (I₂.card : ℝ)) := Real.exp_le_exp.mpr hexp_diff
      _ ≤ (m : ℝ) := hm_exp_bound

/-! ### Main two-query LDC lower bounds (`Fin` and general `[Fintype ι] [Fintype κ]`) -/

/-- **Kerenidis--de Wolf $2$-query lower bound (non-adaptive)**:
for `δ, ε' ∈ (0, 1 / 2)`, there exists `c ∈ (0, 1)` depending only on `δ, ε'` such that every
non-adaptive $2$-query `(δ, 1 / 2 + ε')`-LDC `C : (Fin n → Bool) → (Fin m → Bool)` with `0 < n`
satisfies `2 ^ (c * n - 1) ≤ m`. -/
theorem exists_exponent_two_query_nonAdaptive_ldc_lower_bound
    {δ ε' : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) (1 / 2)) (hε' : ε' ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    ∃ c ∈ Set.Ioo (0 : ℝ) 1,
      ∀ {n m : ℕ}, 0 < n → ∀ (C : (Fin n → Bool) → (Fin m → Bool)),
        IsNonAdaptiveTwoQueryLDC C δ (1 / 2 + ε') →
        (2 : ℝ) ^ (c * (n : ℝ) - 1) ≤ (m : ℝ) :=
  two_query_nonAdaptive_lower_bound_core hδ.1 (by linarith [hδ.2]) hε'.1 hε'.2.le

/-- **Kerenidis--de Wolf $2$-query lower bound (adaptive)**:
for `δ, ε ∈ (0, 1 / 2)`, there exists `c ∈ (0, 1)` depending only on `δ, ε` such that every
(possibly adaptive) $2$-query `(δ, 1 / 2 + ε)`-LDC `C : (Fin n → Bool) → (Fin m → Bool)` with
`0 < n` satisfies `2 ^ (c * n - 1) ≤ m`. -/
theorem exists_exponent_two_query_ldc_lower_bound
    {δ ε : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) (1 / 2)) (hε : ε ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    ∃ c ∈ Set.Ioo (0 : ℝ) 1,
      ∀ {n m : ℕ}, 0 < n → ∀ (C : (Fin n → Bool) → (Fin m → Bool)),
        IsLDC C 2 δ (1 / 2 + ε) →
        (2 : ℝ) ^ (c * (n : ℝ) - 1) ≤ (m : ℝ) := by
  have hε' : ε / 2 ∈ Set.Ioo (0 : ℝ) (1 / 2) := ⟨by linarith [hε.1], by linarith [hε.2]⟩
  obtain ⟨c, hc, hbound⟩ := exists_exponent_two_query_nonAdaptive_ldc_lower_bound hδ hε'
  exact ⟨c, hc, fun hn C hC ↦ hbound hn C hC.isNonAdaptiveTwoQueryLDC_half_add_div_two⟩

private lemma isNonAdaptiveTwoQueryLDC_equiv {ι ι' κ κ' : Type*} [Fintype κ] [Fintype κ']
    (e₁ : ι' ≃ ι) (e₂ : κ ≃ κ') {C : (ι → Bool) → (κ → Bool)} {δ α : ℝ}
    (hC : IsNonAdaptiveTwoQueryLDC C δ α) :
    IsNonAdaptiveTwoQueryLDC (fun x' : ι' → Bool ↦ (C (x' ∘ e₁.symm)) ∘ e₂.symm) δ α := by
  obtain ⟨dec, hdec⟩ := hC
  refine ⟨fun i' ↦ {
    pairDist := (dec (e₁ i')).pairDist.map (Prod.map (Option.map e₂) (Option.map e₂))
    outputDist := fun q₁' q₂' a₁ a₂ ↦
      (dec (e₁ i')).outputDist (q₁'.map e₂.symm) (q₂'.map e₂.symm) a₁ a₂
  }, fun x' y' hy' i' ↦ ?_⟩
  have hcomp : ((C (x' ∘ e₁.symm)) ∘ e₂.symm) ∘ e₂ = C (x' ∘ e₁.symm) := funext fun k ↦ by simp
  have hy_dist : relHammingDist (y' ∘ e₂) (C (x' ∘ e₁.symm)) ≤ δ := by
    rw [← hcomp, relHammingDist_comp e₂]
    exact hy'
  have heval :
      ({ pairDist := (dec (e₁ i')).pairDist.map (Prod.map (Option.map e₂) (Option.map e₂)),
         outputDist := fun q₁' q₂' a₁ a₂ ↦
           (dec (e₁ i')).outputDist (q₁'.map e₂.symm) (q₂'.map e₂.symm) a₁ a₂ } :
         NonAdaptiveTwoQueryDecoder κ' Bool Bool).evalPMF y' =
        (dec (e₁ i')).evalPMF (y' ∘ e₂) := by
    simp only [NonAdaptiveTwoQueryDecoder.evalPMF_def, PMF.bind_map, Function.comp_def, Prod.map]
    refine congrArg (dec (e₁ i')).pairDist.bind (funext fun p ↦ ?_)
    have hopt (q : Option κ) : (q.map e₂).map e₂.symm = q := by cases q <;> simp
    have helim (q : Option κ) :
        (q.map e₂).elim default y' = q.elim default (fun x ↦ y' (e₂ x)) := by
      cases q <;> simp
    rw [hopt p.1, hopt p.2, helim p.1, helim p.2]
  rw [heval]
  simpa using hdec (x' ∘ e₁.symm) (y' ∘ e₂) hy_dist (e₁ i')

/-- **Kerenidis--de Wolf $2$-query lower bound (non-adaptive, general finite types)**:
for `δ, ε' ∈ (0, 1 / 2)`, there exists `c ∈ (0, 1)` depending only on `δ, ε'` such that for any
`[Fintype ι] [Fintype κ]` with `0 < Fintype.card ι`, every non-adaptive $2$-query
`(δ, 1 / 2 + ε')`-LDC `C : (ι → Bool) → (κ → Bool)` satisfies
`2 ^ (c * Fintype.card ι - 1) ≤ Fintype.card κ`. -/
theorem exists_exponent_two_query_nonAdaptive_ldc_lower_bound_fintype
    {δ ε' : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) (1 / 2)) (hε' : ε' ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    ∃ c ∈ Set.Ioo (0 : ℝ) 1,
      ∀ {ι κ : Type*} [Fintype ι] [Fintype κ], 0 < Fintype.card ι →
        ∀ (C : (ι → Bool) → (κ → Bool)),
          IsNonAdaptiveTwoQueryLDC C δ (1 / 2 + ε') →
          (2 : ℝ) ^ (c * (Fintype.card ι : ℝ) - 1) ≤ (Fintype.card κ : ℝ) := by
  obtain ⟨c, hc, hbound⟩ := exists_exponent_two_query_nonAdaptive_ldc_lower_bound hδ hε'
  refine ⟨c, hc, fun {ι κ} _ _ hι C hC ↦ ?_⟩
  let e₁ : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  let e₂ : κ ≃ Fin (Fintype.card κ) := Fintype.equivFin κ
  exact hbound hι _ (isNonAdaptiveTwoQueryLDC_equiv e₁ e₂ hC)

/-- **Kerenidis--de Wolf $2$-query lower bound (adaptive, general finite types)**:
for `δ, ε ∈ (0, 1 / 2)`, there exists `c ∈ (0, 1)` depending only on `δ, ε` such that for any
`[Fintype ι] [Fintype κ]` with `0 < Fintype.card ι`, every (possibly adaptive) $2$-query
`(δ, 1 / 2 + ε)`-LDC `C : (ι → Bool) → (κ → Bool)` satisfies
`2 ^ (c * Fintype.card ι - 1) ≤ Fintype.card κ`. -/
theorem exists_exponent_two_query_ldc_lower_bound_fintype
    {δ ε : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) (1 / 2)) (hε : ε ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    ∃ c ∈ Set.Ioo (0 : ℝ) 1,
      ∀ {ι κ : Type*} [Fintype ι] [Fintype κ], 0 < Fintype.card ι →
        ∀ (C : (ι → Bool) → (κ → Bool)),
          IsLDC C 2 δ (1 / 2 + ε) →
          (2 : ℝ) ^ (c * (Fintype.card ι : ℝ) - 1) ≤ (Fintype.card κ : ℝ) := by
  have hε' : ε / 2 ∈ Set.Ioo (0 : ℝ) (1 / 2) := ⟨by linarith [hε.1], by linarith [hε.2]⟩
  obtain ⟨c, hc, hbound⟩ := exists_exponent_two_query_nonAdaptive_ldc_lower_bound_fintype hδ hε'
  exact ⟨c, hc, fun hι C hC ↦ hbound hι C hC.isNonAdaptiveTwoQueryLDC_half_add_div_two⟩

/-! ### Hadamard code compatibility and sharpness -/

/-- Compatibility with `PaperLib.hadamardCode`: for any `δ ∈ (0, 1 / 4)`, setting
`ε := 1 / 2 - 2 * δ ∈ (0, 1 / 2)`, the binary Hadamard code `hadamardCode n` of blocklength
`2 ^ n` is both a non-adaptive and an adaptive $2$-query `(δ, 1 / 2 + ε)`-LDC, and its
blocklength `2 ^ n` strictly dominates `2 ^ (c * n - 1)` for every `c ∈ (0, 1)` and `n > 0`. -/
theorem hadamardCode_lower_bound_compatible {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ < 1 / 4) :
    let ε : ℝ := 1 / 2 - 2 * δ
    ε ∈ Set.Ioo (0 : ℝ) (1 / 2) ∧
      (∀ n : ℕ, IsNonAdaptiveTwoQueryLDC (hadamardCode n) δ (1 / 2 + ε) ∧
        IsLDC (hadamardCode n) 2 δ (1 / 2 + ε)) ∧
      (∀ c ∈ Set.Ioo (0 : ℝ) 1, ∀ n : ℕ, 0 < n →
        (2 : ℝ) ^ (c * (n : ℝ) - 1) < (Fintype.card (Fin n → Bool) : ℝ)) := by
  refine ⟨⟨by linarith, by linarith⟩, fun n ↦ ?_, fun c hc n hn ↦ ?_⟩
  · have heq : 1 / 2 + (1 / 2 - 2 * δ) = 1 - 2 * δ := by ring
    rw [heq]
    exact ⟨isNonAdaptiveTwoQueryLDC_hadamardCode n δ, isLDC_hadamardCode n δ⟩
  · have hcard : (Fintype.card (Fin n → Bool) : ℝ) = (2 : ℝ) ^ (n : ℝ) := by
      simp [Fintype.card_pi, Fintype.card_bool]
    rw [hcard]
    have hexp_lt : c * (n : ℝ) - 1 < (n : ℝ) := by
      have hcn : c * (n : ℝ) ≤ (n : ℝ) := by
        nlinarith [hc.2, (Nat.cast_pos.mpr hn : (0 : ℝ) < (n : ℝ))]
      linarith
    exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hexp_lt

/-- The length-`1` constant encoder `fun _ _ ↦ false` is a non-adaptive $2$-query
`(δ, 1 / 2)`-LDC (and hence `(2, δ, 1 / 2 + 0)`-LDC) for every `n : ℕ` and `δ : ℝ`. -/
theorem isNonAdaptiveTwoQueryLDC_const_false_half (n : ℕ) (δ : ℝ) :
    IsNonAdaptiveTwoQueryLDC (fun (_ : Fin n → Bool) (_ : Fin 1) ↦ false) δ (1 / 2) := by
  refine ⟨fun _ ↦ { pairDist := PMF.pure (none, none), outputDist := fun _ _ _ _ ↦ uniformBoolPMF },
    fun x y _ i ↦ ?_⟩
  simp [NonAdaptiveTwoQueryDecoder.evalPMF_def]

/-- Sharpness at `ε = 0`: for every `δ : ℝ` and every `c > 0`, there exist `n > 0` and an encoder
`C : (Fin n → Bool) → (Fin 1 → Bool)` that is a non-adaptive $2$-query `(δ, 1 / 2 + 0)`-LDC (and
adaptive `(2, δ, 1 / 2 + 0)`-LDC) yet violates `2 ^ (c * n - 1) ≤ 1`. -/
theorem not_twoQueryLowerBound_at_eps_zero {δ c : ℝ} (hc : 0 < c) :
    ∃ n : ℕ, 0 < n ∧
      ∃ C : (Fin n → Bool) → (Fin 1 → Bool),
        IsNonAdaptiveTwoQueryLDC C δ (1 / 2 + 0) ∧
        IsLDC C 2 δ (1 / 2 + 0) ∧
        ¬ ((2 : ℝ) ^ (c * (n : ℝ) - 1) ≤ (1 : ℝ)) := by
  obtain ⟨k, hk⟩ := exists_nat_gt (1 / c)
  let n : ℕ := k + 1
  have hn_pos : 0 < n := Nat.succ_pos k
  have hcn_gt : 1 < c * (n : ℝ) := by
    have hk' : 1 / c < (n : ℝ) := hk.trans (by exact_mod_cast Nat.lt_succ_self k)
    calc
      1 = c * (1 / c) := (mul_div_cancel₀ 1 hc.ne').symm
      _ < c * (n : ℝ) := mul_lt_mul_of_pos_left hk' hc
  have hgt1 : (1 : ℝ) < (2 : ℝ) ^ (c * (n : ℝ) - 1) := by
    rw [← Real.rpow_zero (2 : ℝ)]
    exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)
  let C : (Fin n → Bool) → (Fin 1 → Bool) := fun _ _ ↦ false
  have hna : IsNonAdaptiveTwoQueryLDC C δ (1 / 2 + 0) := by
    dsimp only [C]
    simpa only [add_zero] using isNonAdaptiveTwoQueryLDC_const_false_half n δ
  exact ⟨n, hn_pos, C, hna, hna.isLDC, not_le.mpr hgt1⟩

/-- The identity encoder `id : (Fin n → Bool) → (Fin n → Bool)` is a non-adaptive $2$-query
`(0, 1)`-LDC for every `n : ℕ`. -/
theorem isNonAdaptiveTwoQueryLDC_id_zero_one (n : ℕ) :
    IsNonAdaptiveTwoQueryLDC (id : (Fin n → Bool) → (Fin n → Bool)) 0 1 := by
  refine ⟨fun i ↦ {
      pairDist := PMF.pure (some i, some i)
      outputDist := fun _ _ a₁ _ ↦ PMF.pure a₁
    }, fun x y hy i ↦ ?_⟩
  have hn : 0 < Fintype.card (Fin n) := by rw [Fintype.card_fin]; exact Fin.pos i
  have hyx : y = x := by
    rw [← relHammingDist_eq_zero_iff hn]; exact le_antisymm hy (relHammingDist_nonneg y x)
  subst hyx
  simp [NonAdaptiveTwoQueryDecoder.evalPMF_def]

/-- Sharpness at `δ = 0`: for every `ε ≤ 1 / 2` and every `c > 0`, there exists `n > 0`
such that the identity encoder `id : (Fin n → Bool) → (Fin n → Bool)` is a non-adaptive $2$-query
`(0, 1 / 2 + ε)`-LDC (and adaptive `(2, 0, 1 / 2 + ε)`-LDC) yet violates `2 ^ (c * n - 1) ≤ n`. -/
theorem not_twoQueryLowerBound_at_delta_zero {ε c : ℝ} (hε : ε ≤ 1 / 2) (hc : 0 < c) :
    ∃ n : ℕ, 0 < n ∧
      IsNonAdaptiveTwoQueryLDC (id : (Fin n → Bool) → (Fin n → Bool)) 0 (1 / 2 + ε) ∧
      IsLDC (id : (Fin n → Bool) → (Fin n → Bool)) 2 0 (1 / 2 + ε) ∧
      ¬ ((2 : ℝ) ^ (c * (n : ℝ) - 1) ≤ (n : ℝ)) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let a : ℝ := c * Real.log 2
  have ha_pos : 0 < a := by positivity
  obtain ⟨k, hk⟩ := exists_nat_gt (Real.exp (Real.log 2) * (2 / a ^ 2))
  let n : ℕ := k + 1
  have hn_pos : 0 < n := Nat.succ_pos k
  have hn_rpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
  have hlt : (n : ℝ) < (2 : ℝ) ^ (c * (n : ℝ) - 1) := by
    have hpow : (2 : ℝ) ^ (c * (n : ℝ) - 1) = Real.exp (a * (n : ℝ)) / 2 := by
      rw [Real.rpow_def_of_pos (by norm_num), mul_sub, mul_one, Real.exp_sub,
        Real.exp_log (by norm_num)]
      have heq : Real.log 2 * (c * (n : ℝ)) = a * (n : ℝ) := by dsimp only [a]; ring
      rw [heq]
    rw [hpow]
    have hquad : (a * (n : ℝ)) ^ 2 / 2 ≤ Real.exp (a * (n : ℝ)) := by
      have hsum := Real.sum_le_exp_of_nonneg (show 0 ≤ a * (n : ℝ) by positivity) 3
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hsum
      norm_num at hsum
      have han : 0 ≤ a * (n : ℝ) := by positivity
      linarith
    have hgt : (n : ℝ) < (a * (n : ℝ)) ^ 2 / 4 := by
      have hk' : Real.exp (Real.log 2) * (2 / a ^ 2) < (n : ℝ) :=
        hk.trans (by exact_mod_cast Nat.lt_succ_self k)
      have hexp2 : Real.exp (Real.log 2) = 2 := Real.exp_log (by norm_num)
      rw [hexp2] at hk'
      have hmul : 4 / a ^ 2 < (n : ℝ) := by
        rw [show (4 : ℝ) / a ^ 2 = 2 * (2 / a ^ 2) by ring]
        exact hk'
      have h4 : 4 < a ^ 2 * (n : ℝ) := by
        have := mul_lt_mul_of_pos_left hmul (by positivity : 0 < a ^ 2)
        have hcancel : a ^ 2 * (4 / a ^ 2) = 4 := by field_simp [ha_pos.ne']
        linarith
      nlinarith
    linarith
  have hna : IsNonAdaptiveTwoQueryLDC (id : (Fin n → Bool) → (Fin n → Bool)) 0 (1 / 2 + ε) := by
    obtain ⟨dec, hdec⟩ := isNonAdaptiveTwoQueryLDC_id_zero_one n
    exact ⟨dec, fun x y hy i ↦ (by linarith : (1 / 2 + ε : ℝ) ≤ 1).trans (hdec x y hy i)⟩
  exact ⟨n, hn_pos, hna, hna.isLDC, not_le.mpr hlt⟩

end PaperLib
