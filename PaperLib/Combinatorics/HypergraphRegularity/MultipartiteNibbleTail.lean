/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.HypergraphRegularity.MultipartiteConcentration
import PaperLib.Probability.Concentration.BernoulliFreedman

/-!
# Single-Round Tail Bounds for the Weighted Rödl Nibble

Proves the three single-round concentration bounds for the weighted Rödl nibble on `k`-uniform
hypergraphs with test sets: surviving vertex degrees (`nibble_deg_tail`), surviving test-set
elements (`nibble_test_survival_tail`), and colliding waste elements (`nibble_waste_tail`), using
the predictable multiplicative Freedman inequality from
`PaperLib.Probability.Concentration.BernoulliFreedman` and index reversal.
-/

namespace SimpleGraph

section NibbleTailHelpers

private lemma sum_union_le_of_nonneg {ι : Type*} [DecidableEq ι] {s t : Finset ι} {f : ι → ℝ}
    (hf : ∀ x ∈ s ∪ t, 0 ≤ f x) :
    ∑ x ∈ s ∪ t, f x ≤ ∑ x ∈ s, f x + ∑ x ∈ t, f x := by
  have h := Finset.sum_union_inter (s₁ := s) (s₂ := t) (f := f)
  have hinter : 0 ≤ ∑ x ∈ s ∩ t, f x :=
    Finset.sum_nonneg fun x hx ↦ hf x (Finset.mem_union_left _ (Finset.mem_inter.mp hx).1)
  linarith

private lemma sum_biUnion_le_of_nonneg {ι β : Type*} [DecidableEq β] {s : Finset ι}
    {t : ι → Finset β} {f : β → ℝ} (hf : ∀ x ∈ s.biUnion t, 0 ≤ f x) :
    ∑ x ∈ s.biUnion t, f x ≤ ∑ i ∈ s, ∑ x ∈ t i, f x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    have h1 := sum_union_le_of_nonneg (s := t a) (t := s.biUnion t) (f := f)
      (fun x hx ↦ hf x (by rwa [Finset.biUnion_insert]))
    have h2 := ih fun x hx ↦
      hf x (by rw [Finset.biUnion_insert]; exact Finset.mem_union_right _ hx)
    linarith

private lemma prod_le_prod_of_nonneg {ι : Type*} {s : Finset ι} {f g : ι → ℝ}
    (hf0 : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hf0_s : ∀ i ∈ s, 0 ≤ f i := fun i hi ↦ hf0 i (Finset.mem_insert_of_mem hi)
    have hfg_s : ∀ i ∈ s, f i ≤ g i := fun i hi ↦ hfg i (Finset.mem_insert_of_mem hi)
    have hfa : 0 ≤ f a := hf0 a (Finset.mem_insert_self a s)
    have hga : 0 ≤ g a := hfa.trans (hfg a (Finset.mem_insert_self a s))
    exact mul_le_mul (hfg a (Finset.mem_insert_self a s)) (ih hf0_s hfg_s)
      (Finset.prod_nonneg hf0_s) hga

private lemma exp_neg_sub_two_sq_le {t : ℝ} (ht1 : t ≤ 1 / 2) :
    Real.exp (-t - 2 * t ^ 2) ≤ 1 - t := by
  have h1 : 1 + t + 2 * t ^ 2 ≤ Real.exp (t + 2 * t ^ 2) := by
    linarith [Real.add_one_le_exp (t + 2 * t ^ 2)]
  have hprod : 1 ≤ (1 - t) * Real.exp (t + 2 * t ^ 2) := by
    have hpoly : 1 ≤ (1 - t) * (1 + t + 2 * t ^ 2) := by nlinarith
    exact hpoly.trans (mul_le_mul_of_nonneg_left h1 (by linarith))
  have hpos : 0 < Real.exp (t + 2 * t ^ 2) := Real.exp_pos _
  have hdiv : 1 / Real.exp (t + 2 * t ^ 2) ≤ 1 - t :=
    (div_le_iff₀ hpos).mpr (by linarith)
  refine le_trans ?_ hdiv
  rw [one_div, ← Real.exp_neg]
  exact Real.exp_le_exp.mpr (by ring_nf; exact le_rfl)

private lemma sum_prodDistWeight_bernoulli_all_false {M : ℕ} (q : Fin M → ℝ) (A : Finset (Fin M)) :
    let w : ∀ _ : Fin M, Bool → ℝ := fun e ↦ bernoulliBoolWeight (q e)
    ∑ ω : Fin M → Bool, prodDistWeight w ω * (if ∀ e ∈ A, ω e = false then (1 : ℝ) else 0) =
      ∏ e ∈ A, (1 - q e) := by
  intro w
  let g (e : Fin M) (b : Bool) : ℝ :=
    if e ∈ A then (if b = false then 1 - q e else 0) else w e b
  have hterm : ∀ ω : Fin M → Bool,
      prodDistWeight w ω * (if ∀ e ∈ A, ω e = false then (1 : ℝ) else 0) =
        ∏ e : Fin M, g e (ω e) := fun ω ↦ by
    by_cases hall : ∀ e ∈ A, ω e = false
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hall), mul_one, prodDistWeight_def]
      refine Finset.prod_congr rfl fun e _ ↦ ?_
      dsimp only [g, w]
      split_ifs with heA hbf
      · simp [bernoulliBoolWeight_def, hbf]
      · exact (hbf (hall e heA)).elim
      · rfl
    · simp only [hall, ite_false, mul_zero]
      push Not at hall
      rcases hall with ⟨e₀, he₀A, hne⟩
      exact (Finset.prod_eq_zero (Finset.mem_univ e₀) (by simp [g, he₀A, hne])).symm
  simp_rw [hterm]
  rw [(Fintype.prod_sum g).symm]
  have hval : ∀ e : Fin M, ∑ b : Bool, g e b = if e ∈ A then 1 - q e else 1 := fun e ↦ by
    by_cases heA : e ∈ A
    · simp [g, heA]
    · have h1 : (∑ b : Bool, g e b) = ∑ b : Bool, bernoulliBoolWeight (q e) b :=
        Finset.sum_congr rfl fun b _ ↦ by simp [g, heA, w]
      rw [h1, sum_bernoulliBoolWeight]
      simp [heA]
  simp_rw [hval, Finset.prod_ite, Finset.prod_const_one, mul_one]
  congr 1; ext e; simp

private lemma prod_one_sub_bounds {ι : Type*} (s : Finset ι) {p : ι → ℝ} {γ : ℝ}
    (hp0 : ∀ i ∈ s, 0 ≤ p i) (hp_half : ∀ i ∈ s, p i ≤ 1 / 2) (hpγ : ∀ i ∈ s, p i ≤ γ) :
    Real.exp (-(∑ i ∈ s, p i) - 2 * γ * (∑ i ∈ s, p i)) ≤ ∏ i ∈ s, (1 - p i) ∧
    ∏ i ∈ s, (1 - p i) ≤ Real.exp (-∑ i ∈ s, p i) := by
  constructor
  · have hsq : ∑ i ∈ s, p i ^ 2 ≤ γ * ∑ i ∈ s, p i := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun i hi ↦ by
        rw [sq]; exact mul_le_mul_of_nonneg_right (hpγ i hi) (hp0 i hi)
    calc Real.exp (-(∑ i ∈ s, p i) - 2 * γ * (∑ i ∈ s, p i))
        ≤ Real.exp (∑ i ∈ s, (-p i - 2 * p i ^ 2)) := by
          refine Real.exp_le_exp.mpr ?_
          rw [Finset.sum_sub_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum]
          linarith
      _ = ∏ i ∈ s, Real.exp (-p i - 2 * p i ^ 2) := Real.exp_sum _ _
      _ ≤ ∏ i ∈ s, (1 - p i) :=
          prod_le_prod_of_nonneg (fun i _ ↦ Real.exp_nonneg _)
            (fun i hi ↦ exp_neg_sub_two_sq_le (hp_half i hi))
  · calc ∏ i ∈ s, (1 - p i)
        ≤ ∏ i ∈ s, Real.exp (-p i) :=
          prod_le_prod_of_nonneg (fun i hi ↦ by linarith [hp_half i hi])
            (fun i _ ↦ by linarith [Real.add_one_le_exp (-p i)])
      _ = Real.exp (∑ i ∈ s, -p i) := (Real.exp_sum _ _).symm
      _ = Real.exp (-∑ i ∈ s, p i) := by rw [Finset.sum_neg_distrib]


private lemma nibble_prob_le_half {α : Type*} [DecidableEq α] {k M : ℕ} (hk : 2 ≤ k)
    (X : Finset α) (inc : Fin M → Finset α) (hinc_sub : ∀ e, inc e ⊆ X)
    (hinc_card : ∀ e, (inc e).card = k) (w : Fin M → ℝ) (hw0 : ∀ e, 0 ≤ w e)
    {ε_d δ : ℝ} (hεd_le : ε_d ≤ 1 / 4) (hδ0 : 0 < δ) (hδk : 10 * (k : ℝ) * δ ≤ 1)
    (hdeg : ∀ x ∈ X, 1 - ε_d ≤ ∑ e ∈ Finset.univ.filter (fun e ↦ x ∈ inc e), w e ∧
      ∑ e ∈ Finset.univ.filter (fun e ↦ x ∈ inc e), w e ≤ 1 + ε_d)
    (e : Fin M) : δ * w e ≤ 1 / 2 := by
  have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hne : (inc e).Nonempty := Finset.card_pos.mp (by rw [hinc_card e]; omega)
  rcases hne with ⟨y, hy⟩
  have hwy : w e ≤ ∑ f ∈ Finset.univ.filter (fun f ↦ y ∈ inc f), w f :=
    Finset.single_le_sum (fun f _ ↦ hw0 f) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy⟩)
  have hdy := (hdeg y (hinc_sub e hy)).2
  nlinarith

/-- Upper tail for the forward colliding edge count `W_fwd` hitting a test set `S`, proved via the
predictable multiplicative Freedman tail with `L = 1`. -/
private lemma nibble_fwd_waste_tail {α : Type*} [DecidableEq α] {k M : ℕ} (hk : 2 ≤ k)
    (X : Finset α) (inc : Fin M → Finset α) (hinc_sub : ∀ e, inc e ⊆ X)
    (hinc_card : ∀ e, (inc e).card = k) (w : Fin M → ℝ) (hw0 : ∀ e, 0 ≤ w e)
    {ε_d δ γ N_S : ℝ} (hεd0 : 0 < ε_d) (hεd_le : ε_d ≤ 1 / 4)
    (hδ0 : 0 < δ) (hδk : 10 * (k : ℝ) * δ ≤ 1) (hγ0 : 0 < γ) (hNS : 1 ≤ N_S)
    (hdeg : ∀ x ∈ X, 1 - ε_d ≤ ∑ e ∈ Finset.univ.filter (fun e ↦ x ∈ inc e), w e ∧
      ∑ e ∈ Finset.univ.filter (fun e ↦ x ∈ inc e), w e ≤ 1 + ε_d)
    (hcodeg : ∀ x ∈ X, ∀ y ∈ X, x ≠ y →
      ∑ e ∈ Finset.univ.filter (fun e ↦ x ∈ inc e ∧ y ∈ inc e), w e ≤ γ)
    (S : Finset α) (hSX : S ⊆ X) (hS_card : (S.card : ℝ) ≤ N_S)
    (hS_inter : ∀ e, (inc e ∩ S).card ≤ 1) :
    let q : Fin M → ℝ := fun e ↦ δ * w e
    let bw : ∀ _ : Fin M, Bool → ℝ := fun e ↦ bernoulliBoolWeight (q e)
    let Wfwd (ω : Fin M → Bool) : ℝ :=
      ∑ j : Fin M, if ω j = true ∧ (inc j ∩ S).Nonempty ∧
        (∃ i : Fin M, i < j ∧ ω i = true ∧ ¬ Disjoint (inc i) (inc j)) then (1 : ℝ) else 0
    ∑ ω ∈ Finset.univ.filter (fun ω ↦ 9 * (k : ℝ) * δ ^ 2 * N_S < Wfwd ω),
        prodDistWeight bw ω ≤
      2 * Real.exp (-(k : ℝ) * δ * N_S / (18 * (2 + (k : ℝ) * N_S * γ))) +
        Real.exp (-(k : ℝ) * δ ^ 2 * N_S / 2) := by
  classical
  intro q bw Wfwd
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hq0 : ∀ e, 0 ≤ q e := fun e ↦ mul_nonneg hδ0.le (hw0 e)
  have hq_half : ∀ e, q e ≤ 1 / 2 :=
    nibble_prob_le_half hk X inc hinc_sub hinc_card w hw0 hεd_le hδ0 hδk hdeg
  have hq1 : ∀ e, q e ≤ 1 := fun e ↦ (hq_half e).trans (by norm_num)
  let prefixOf : (j : Fin M) → (Fin M → Bool) → (Fin j.1 → Bool) :=
    fun j ω r ↦ ω ⟨r.1, lt_trans r.2 j.2⟩
  let c : (j : Fin M) → (Fin j.1 → Bool) → ℝ := fun j h ↦
    if (inc j ∩ S).Nonempty ∧
      (∃ i : Fin j.1, h i = true ∧ ¬ Disjoint (inc ⟨i.1, lt_trans i.2 j.2⟩) (inc j))
    then 1 else 0
  have hc0 : ∀ j h, 0 ≤ c j h := fun j h ↦ by dsimp only [c]; split_ifs <;> norm_num
  have hc1 : ∀ j h, c j h ≤ 1 := fun j h ↦ by dsimp only [c]; split_ifs <;> norm_num
  have hWfwd_eq : ∀ ω, Wfwd ω = ∑ j : Fin M, if ω j then c j (prefixOf j ω) else 0 := fun ω ↦ by
    dsimp only [Wfwd, c, prefixOf]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hωj : ω j = true
    · simp only [hωj, true_and, ite_true]
      have hiff : (∃ i : Fin M, i < j ∧ ω i = true ∧ ¬ Disjoint (inc i) (inc j)) ↔
          (∃ i : Fin j.1, ω ⟨i.1, lt_trans i.2 j.2⟩ = true ∧
            ¬ Disjoint (inc ⟨i.1, lt_trans i.2 j.2⟩) (inc j)) :=
        ⟨fun ⟨i, hij, h1, h2⟩ ↦ ⟨⟨i.1, hij⟩, h1, h2⟩,
         fun ⟨i, h1, h2⟩ ↦ ⟨⟨i.1, lt_trans i.2 j.2⟩, i.2, h1, h2⟩⟩
      simp [hiff]
    · simp [hωj]
  let A (ω : Fin M → Bool) : ℝ := ∑ j : Fin M, q j * c j (prefixOf j ω)
  let a (i : Fin M) : ℝ :=
    ∑ j ∈ Finset.univ.filter (fun j : Fin M ↦ (inc j ∩ S).Nonempty ∧ ¬ Disjoint (inc i) (inc j)),
      q j
  let A' (ω : Fin M → Bool) : ℝ := ∑ i : Fin M, if ω i then a i else 0
  have hA_le_A' : ∀ ω, A ω ≤ A' ω := fun ω ↦ by
    have hstep : ∀ j : Fin M, c j (prefixOf j ω) ≤
        if (inc j ∩ S).Nonempty then
          ∑ i ∈ Finset.univ.filter (fun i : Fin M ↦ ¬ Disjoint (inc i) (inc j)),
            if ω i then (1 : ℝ) else 0
        else 0 := fun j ↦ by
      dsimp only [c, prefixOf]
      by_cases hne : (inc j ∩ S).Nonempty
      · simp only [hne, true_and, ite_true]
        split_ifs with hex
        · rcases hex with ⟨i, hi1, hi2⟩
          let i' : Fin M := ⟨i.1, lt_trans i.2 j.2⟩
          calc (1 : ℝ) = if ω i' then (1 : ℝ) else 0 := by simp [i', hi1]
            _ ≤ ∑ i₀ ∈ Finset.univ.filter (fun i₀ : Fin M ↦ ¬ Disjoint (inc i₀) (inc j)),
                  if ω i₀ then (1 : ℝ) else 0 :=
                Finset.single_le_sum (f := fun i₀ : Fin M ↦ if ω i₀ then (1 : ℝ) else 0)
                  (fun i₀ _ ↦ by split_ifs <;> norm_num)
                  (Finset.mem_filter.mpr ⟨Finset.mem_univ i', hi2⟩)
        · exact Finset.sum_nonneg fun i₀ _ ↦ by split_ifs <;> norm_num
      · simp [hne]
    calc A ω ≤ ∑ j : Fin M, q j * (if (inc j ∩ S).Nonempty then
            ∑ i ∈ Finset.univ.filter (fun i : Fin M ↦ ¬ Disjoint (inc i) (inc j)),
              if ω i then (1 : ℝ) else 0
          else 0) := Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hstep j) (hq0 j)
      _ = ∑ j : Fin M, ∑ i : Fin M,
            if ω i = true ∧ (inc j ∩ S).Nonempty ∧ ¬ Disjoint (inc i) (inc j) then q j else 0 := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          by_cases hne : (inc j ∩ S).Nonempty
          · simp only [hne, true_and, ite_true, Finset.mul_sum, Finset.sum_filter]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            by_cases hnd : ¬ Disjoint (inc i) (inc j) <;> cases ω i <;> simp [hnd]
          · simp [hne]
      _ = ∑ i : Fin M, ∑ j : Fin M,
            if ω i = true ∧ (inc j ∩ S).Nonempty ∧ ¬ Disjoint (inc i) (inc j) then q j else 0 :=
          Finset.sum_comm
      _ = A' ω := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          dsimp only [a]
          by_cases hωi : ω i = true
          · simp only [hωi, true_and, ite_true, Finset.sum_filter]
          · simp [hωi]
  have ha0 : ∀ i, 0 ≤ a i := fun i ↦ Finset.sum_nonneg fun j _ ↦ hq0 j
  have ha_le : ∀ i, a i ≤ δ * (2 + (k : ℝ) * N_S * γ) := fun i ↦ by
    let T1 : Finset (Fin M) :=
      (inc i ∩ S).biUnion (fun y ↦ Finset.univ.filter fun j : Fin M ↦ y ∈ inc j)
    let T2 : Finset (Fin M) :=
      (inc i).biUnion (fun y ↦ (S.erase y).biUnion
        (fun z ↦ Finset.univ.filter fun j : Fin M ↦ y ∈ inc j ∧ z ∈ inc j))
    have hsub : Finset.univ.filter (fun j : Fin M ↦ (inc j ∩ S).Nonempty ∧
        ¬ Disjoint (inc i) (inc j)) ⊆ T1 ∪ T2 := by
      intro j hj
      rcases (Finset.mem_filter.mp hj).2 with ⟨⟨z, hz⟩, hnd⟩
      rcases Finset.mem_inter.mp hz with ⟨hzj, hzS⟩
      rcases Finset.not_disjoint_iff.mp hnd with ⟨y, hyi, hyj⟩
      by_cases hyz : y = z
      · subst hyz
        exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr
          ⟨y, Finset.mem_inter.mpr ⟨hyi, hzS⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyj⟩⟩)
      · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
          ⟨y, hyi, Finset.mem_biUnion.mpr ⟨z, Finset.mem_erase.mpr ⟨Ne.symm hyz, hzS⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyj, hzj⟩⟩⟩)
    have hT1 : ∑ j ∈ T1, q j ≤ 2 * δ := by
      calc ∑ j ∈ T1, q j
          ≤ ∑ y ∈ inc i ∩ S, ∑ j ∈ Finset.univ.filter (fun j ↦ y ∈ inc j), q j :=
            sum_biUnion_le_of_nonneg fun j _ ↦ hq0 j
        _ ≤ ∑ _y ∈ inc i ∩ S, 2 * δ := Finset.sum_le_sum fun y hy ↦ by
            have hsum_q : ∑ j ∈ Finset.univ.filter (fun j ↦ y ∈ inc j), q j =
                δ * ∑ j ∈ Finset.univ.filter (fun j ↦ y ∈ inc j), w j := by
              dsimp only [q]; rw [Finset.mul_sum]
            rw [hsum_q]; nlinarith [(hdeg y (hinc_sub i (Finset.mem_inter.mp hy).1)).2]
        _ = ((inc i ∩ S).card : ℝ) * (2 * δ) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ 1 * (2 * δ) := mul_le_mul_of_nonneg_right (by exact_mod_cast hS_inter i) (by positivity)
        _ = 2 * δ := one_mul _
    have hT2 : ∑ j ∈ T2, q j ≤ (k : ℝ) * N_S * δ * γ := by
      calc ∑ j ∈ T2, q j
          ≤ ∑ y ∈ inc i, ∑ j ∈ (S.erase y).biUnion
              (fun z ↦ Finset.univ.filter fun j : Fin M ↦ y ∈ inc j ∧ z ∈ inc j), q j :=
            sum_biUnion_le_of_nonneg fun j _ ↦ hq0 j
        _ ≤ ∑ y ∈ inc i, ∑ z ∈ S.erase y,
              ∑ j ∈ Finset.univ.filter (fun j ↦ y ∈ inc j ∧ z ∈ inc j), q j :=
            Finset.sum_le_sum fun y _ ↦ sum_biUnion_le_of_nonneg fun j _ ↦ hq0 j
        _ ≤ ∑ y ∈ inc i, ∑ _z ∈ S.erase y, δ * γ := Finset.sum_le_sum fun y hy ↦
            Finset.sum_le_sum fun z hz ↦ by
              have hsum_q : ∑ j ∈ Finset.univ.filter (fun j ↦ y ∈ inc j ∧ z ∈ inc j), q j =
                  δ * ∑ j ∈ Finset.univ.filter (fun j ↦ y ∈ inc j ∧ z ∈ inc j), w j := by
                dsimp only [q]; rw [Finset.mul_sum]
              rw [hsum_q]
              exact mul_le_mul_of_nonneg_left
                (hcodeg y (hinc_sub i hy) z (hSX (Finset.mem_of_mem_erase hz))
                  (Finset.mem_erase.mp hz).1.symm) hδ0.le
        _ ≤ ∑ _y ∈ inc i, N_S * (δ * γ) := Finset.sum_le_sum fun y _ ↦ by
            rw [Finset.sum_const, nsmul_eq_mul]
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            exact le_trans (by exact_mod_cast Finset.card_erase_le) hS_card
        _ = (k : ℝ) * (N_S * (δ * γ)) := by rw [Finset.sum_const, hinc_card i, nsmul_eq_mul]
        _ = (k : ℝ) * N_S * δ * γ := by ring
    calc a i ≤ ∑ j ∈ T1 ∪ T2, q j :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun j _ _ ↦ hq0 j
      _ ≤ ∑ j ∈ T1, q j + ∑ j ∈ T2, q j :=
          sum_union_le_of_nonneg (fun j _ ↦ hq0 j)
      _ ≤ 2 * δ + (k : ℝ) * N_S * δ * γ := add_le_add hT1 hT2
      _ = δ * (2 + (k : ℝ) * N_S * γ) := by ring
  let μA : ℝ := ∑ ω : Fin M → Bool, prodDistWeight bw ω * A' ω
  have hμA_eq : μA = ∑ i : Fin M, q i * a i := by
    dsimp only [μA, A']
    exact sum_prodDistWeight_bernoulli_sum q Finset.univ a
  have hμA_le : μA ≤ 4 * (k : ℝ) * δ ^ 2 * N_S := by
    rw [hμA_eq]
    have hswap : ∑ i : Fin M, q i * a i =
        ∑ j ∈ Finset.univ.filter (fun j : Fin M ↦ (inc j ∩ S).Nonempty),
          q j * ∑ i ∈ Finset.univ.filter (fun i : Fin M ↦ ¬ Disjoint (inc i) (inc j)), q i := by
      simp_rw [a, Finset.mul_sum, Finset.sum_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hne : (inc j ∩ S).Nonempty
      · simp only [hne, true_and, ite_true]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        split_ifs <;> ring
      · simp [hne]
    rw [hswap]
    have hinner : ∀ j : Fin M,
        ∑ i ∈ Finset.univ.filter (fun i : Fin M ↦ ¬ Disjoint (inc i) (inc j)), q i ≤
          2 * (k : ℝ) * δ := fun j ↦ by
      have hsub : Finset.univ.filter (fun i : Fin M ↦ ¬ Disjoint (inc i) (inc j)) ⊆
          (inc j).biUnion (fun y ↦ Finset.univ.filter fun i : Fin M ↦ y ∈ inc i) := by
        intro i hi
        rcases Finset.not_disjoint_iff.mp (Finset.mem_filter.mp hi).2 with ⟨y, hyi, hyj⟩
        exact Finset.mem_biUnion.mpr ⟨y, hyj, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyi⟩⟩
      calc ∑ i ∈ Finset.univ.filter (fun i : Fin M ↦ ¬ Disjoint (inc i) (inc j)), q i
          ≤ ∑ i ∈ (inc j).biUnion (fun y ↦ Finset.univ.filter fun i : Fin M ↦ y ∈ inc i), q i :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun i _ _ ↦ hq0 i
        _ ≤ ∑ y ∈ inc j, ∑ i ∈ Finset.univ.filter (fun i ↦ y ∈ inc i), q i :=
            sum_biUnion_le_of_nonneg fun i _ ↦ hq0 i
        _ ≤ ∑ _y ∈ inc j, 2 * δ := Finset.sum_le_sum fun y hy ↦ by
            have hsum_q : ∑ i ∈ Finset.univ.filter (fun i ↦ y ∈ inc i), q i =
                δ * ∑ i ∈ Finset.univ.filter (fun i ↦ y ∈ inc i), w i := by
              dsimp only [q]; rw [Finset.mul_sum]
            rw [hsum_q]; nlinarith [(hdeg y (hinc_sub j hy)).2]
        _ = (k : ℝ) * (2 * δ) := by rw [Finset.sum_const, hinc_card j, nsmul_eq_mul]
        _ = 2 * (k : ℝ) * δ := by ring
    have houter : ∑ j ∈ Finset.univ.filter (fun j : Fin M ↦ (inc j ∩ S).Nonempty), q j ≤
        2 * δ * N_S := by
      have hsub : Finset.univ.filter (fun j : Fin M ↦ (inc j ∩ S).Nonempty) ⊆
          S.biUnion (fun z ↦ Finset.univ.filter fun j : Fin M ↦ z ∈ inc j) := by
        intro j hj
        rcases (Finset.mem_filter.mp hj).2 with ⟨z, hz⟩
        rcases Finset.mem_inter.mp hz with ⟨hzj, hzS⟩
        exact Finset.mem_biUnion.mpr ⟨z, hzS, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzj⟩⟩
      calc ∑ j ∈ Finset.univ.filter (fun j : Fin M ↦ (inc j ∩ S).Nonempty), q j
          ≤ ∑ j ∈ S.biUnion (fun z ↦ Finset.univ.filter fun j : Fin M ↦ z ∈ inc j), q j :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun j _ _ ↦ hq0 j
        _ ≤ ∑ z ∈ S, ∑ j ∈ Finset.univ.filter (fun j ↦ z ∈ inc j), q j :=
            sum_biUnion_le_of_nonneg fun j _ ↦ hq0 j
        _ ≤ ∑ _z ∈ S, 2 * δ := Finset.sum_le_sum fun z hz ↦ by
            have hsum_q : ∑ j ∈ Finset.univ.filter (fun j ↦ z ∈ inc j), q j =
                δ * ∑ j ∈ Finset.univ.filter (fun j ↦ z ∈ inc j), w j := by
              dsimp only [q]; rw [Finset.mul_sum]
            rw [hsum_q]; nlinarith [(hdeg z (hSX hz)).2]
        _ = (S.card : ℝ) * (2 * δ) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ 2 * δ * N_S := by nlinarith
    calc ∑ j ∈ Finset.univ.filter (fun j : Fin M ↦ (inc j ∩ S).Nonempty),
            q j * ∑ i ∈ Finset.univ.filter (fun i : Fin M ↦ ¬ Disjoint (inc i) (inc j)), q i
        ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin M ↦ (inc j ∩ S).Nonempty),
            q j * (2 * (k : ℝ) * δ) :=
          Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hinner j) (hq0 j)
      _ = (∑ j ∈ Finset.univ.filter (fun j : Fin M ↦ (inc j ∩ S).Nonempty), q j) *
            (2 * (k : ℝ) * δ) := (Finset.sum_mul _ _ _).symm
      _ ≤ (2 * δ * N_S) * (2 * (k : ℝ) * δ) :=
          mul_le_mul_of_nonneg_right houter (by positivity)
      _ = 4 * (k : ℝ) * δ ^ 2 * N_S := by ring
  let bA : ℝ := δ * (2 + (k : ℝ) * N_S * γ)
  have hbA_pos : 0 < bA := by positivity
  have hVA : ∑ i : Fin M, q i * (a i) ^ 2 ≤ 4 * (k : ℝ) * δ ^ 2 * N_S * bA := by
    calc ∑ i : Fin M, q i * (a i) ^ 2
        ≤ ∑ i : Fin M, q i * (bA * a i) := Finset.sum_le_sum fun i _ ↦ by
          rw [sq]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (ha_le i) (ha0 i)) (hq0 i)
      _ = bA * ∑ i : Fin M, q i * a i := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ by ring
      _ ≤ bA * (4 * (k : ℝ) * δ ^ 2 * N_S) :=
          mul_le_mul_of_nonneg_left (hμA_eq ▸ hμA_le) hbA_pos.le
      _ = 4 * (k : ℝ) * δ ^ 2 * N_S * bA := by ring
  have hlipA : ∀ (i : Fin M) (ω : Fin M → Bool),
      |A' (Function.update ω i true) - A' (Function.update ω i false)| ≤ a i := fun i ω ↦ by
    dsimp only [A']
    rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i]
    · simp [abs_of_nonneg (ha0 i)]
    · intro j _ hji; simp [Function.update_of_ne hji]
    · intro hi; exact (hi (Finset.mem_univ _)).elim
  have htailA := bernoulliBool_abs_tail hq0 hq1 A' a (b := bA)
    (V := 4 * (k : ℝ) * δ ^ 2 * N_S * bA) (u := (k : ℝ) * δ ^ 2 * N_S)
    ha0 ha_le hbA_pos.le hVA (by positivity) hlipA (by positivity)
  have htailF := PaperLib.ProbabilityTheory.bernoulliProd_predictable_upper_tail hq0 hq1 c
    (L := 1) (δ := 1 / 2) (by norm_num) (by norm_num) (by norm_num) hc0 hc1
    ((k : ℝ) * δ ^ 2 * N_S)
  let E1 := Finset.univ.filter (fun ω : Fin M → Bool ↦ (k : ℝ) * δ ^ 2 * N_S ≤ |A' ω - μA|)
  let E2 := Finset.univ.filter (fun ω : Fin M → Bool ↦
    (3 / 2 : ℝ) * A ω + (k : ℝ) * δ ^ 2 * N_S ≤ ∑ j : Fin M, if ω j then c j (prefixOf j ω) else 0)
  have hsub : Finset.univ.filter (fun ω : Fin M → Bool ↦ 9 * (k : ℝ) * δ ^ 2 * N_S < Wfwd ω) ⊆
      E1 ∪ E2 := by
    intro ω hω
    have hlt := (Finset.mem_filter.mp hω).2
    by_cases hA5 : 5 * (k : ℝ) * δ ^ 2 * N_S ≤ A' ω
    · refine Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩)
      exact le_trans (by linarith) (le_abs_self (A' ω - μA))
    · push Not at hA5
      refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩)
      rw [← hWfwd_eq ω]
      have hAle := hA_le_A' ω
      have hpos : 0 < (k : ℝ) * δ ^ 2 * N_S := by positivity
      linarith
  have hrat : ((k : ℝ) * δ ^ 2 * N_S) ^ 2 /
      (4 * (4 * (k : ℝ) * δ ^ 2 * N_S * bA) + 2 * bA * ((k : ℝ) * δ ^ 2 * N_S)) =
      (k : ℝ) * δ * N_S / (18 * (2 + (k : ℝ) * N_S * γ)) := by
    dsimp only [bA]
    have hkne : (k : ℝ) ≠ 0 := hk_pos.ne'
    have hδne : δ ≠ 0 := hδ0.ne'
    have hNne : N_S ≠ 0 := by linarith
    have h2ne : (2 + (k : ℝ) * N_S * γ) ≠ 0 := by positivity
    field_simp; ring
  have htailA' : ∑ ω ∈ E1, prodDistWeight bw ω ≤
      2 * Real.exp (-(k : ℝ) * δ * N_S / (18 * (2 + (k : ℝ) * N_S * γ))) := by
    refine htailA.trans_eq ?_
    congr 1; rw [neg_div, hrat]; congr 1; ring
  have htailF' : ∑ ω ∈ E2, prodDistWeight bw ω ≤ Real.exp (-(k : ℝ) * δ ^ 2 * N_S / 2) := by
    have h12 : (1 + (1 / 2 : ℝ)) = (3 / 2 : ℝ) := by norm_num
    have hE2 : E2 = Finset.univ.filter (fun ω : Fin M → Bool ↦
        (1 + (1 / 2 : ℝ)) * A ω + (k : ℝ) * δ ^ 2 * N_S ≤
          ∑ j : Fin M, if ω j then c j (prefixOf j ω) else 0) := by
      ext ω
      simp only [E2, Finset.mem_filter, Finset.mem_univ, true_and, h12]
    have hsum : ∑ ω ∈ E2, prodDistWeight bw ω =
        ∑ ω ∈ Finset.univ.filter (fun ω : Fin M → Bool ↦
          (1 + (1 / 2 : ℝ)) * A ω + (k : ℝ) * δ ^ 2 * N_S ≤
            ∑ j : Fin M, if ω j then c j (prefixOf j ω) else 0),
          ∏ j : Fin M, if ω j then q j else 1 - q j := by
      rw [hE2]
      refine Finset.sum_congr rfl fun ω _ ↦ ?_
      simp only [prodDistWeight_def, bw, bernoulliBoolWeight_def]
    rw [hsum]
    refine htailF.trans_eq ?_
    congr 1; ring
  calc ∑ ω ∈ Finset.univ.filter (fun ω ↦ 9 * (k : ℝ) * δ ^ 2 * N_S < Wfwd ω),
        prodDistWeight bw ω
      ≤ ∑ ω ∈ E1 ∪ E2, prodDistWeight bw ω :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun ω _ _ ↦
          prodDistWeight_nonneg (fun e b ↦ bernoulliBoolWeight_nonneg (hq0 e) (hq1 e) b) ω
    _ ≤ ∑ ω ∈ E1, prodDistWeight bw ω + ∑ ω ∈ E2, prodDistWeight bw ω :=
        sum_union_le_of_nonneg fun ω _ ↦
          prodDistWeight_nonneg (fun e b ↦ bernoulliBoolWeight_nonneg (hq0 e) (hq1 e) b) ω
    _ ≤ _ := add_le_add htailA' htailF'


end NibbleTailHelpers

public section

/-- Concentration of surviving vertex degree `Z_x(ω)` in a single nibble round. -/
theorem nibble_deg_tail {α : Type*} [DecidableEq α] {k M : ℕ} (hk : 2 ≤ k)
    (X : Finset α) (inc : Fin M → Finset α) (hinc_sub : ∀ e, inc e ⊆ X)
    (hinc_card : ∀ e, (inc e).card = k) (w : Fin M → ℝ) (hw0 : ∀ e, 0 ≤ w e)
    {ε_d δ γ : ℝ} (hεd0 : 0 < ε_d) (hεd_le : ε_d ≤ 1 / 4)
    (hδ0 : 0 < δ) (hδk : 10 * (k : ℝ) * δ ≤ 1) (hγ0 : 0 < γ)
    (hγ_w : ∀ e, w e ≤ γ)
    (hγ_ε : (k : ℝ) ^ 2 * γ ≤ ε_d) (hγ_δ : 4 * δ * (k : ℝ) * γ ≤ ε_d)
    (hdeg : ∀ x ∈ X, 1 - ε_d ≤ ∑ e ∈ Finset.univ.filter (fun e ↦ x ∈ inc e), w e ∧
      ∑ e ∈ Finset.univ.filter (fun e ↦ x ∈ inc e), w e ≤ 1 + ε_d)
    (hcodeg : ∀ x ∈ X, ∀ y ∈ X, x ≠ y →
      ∑ e ∈ Finset.univ.filter (fun e ↦ x ∈ inc e ∧ y ∈ inc e), w e ≤ γ)
    (x : α) (hx : x ∈ X) :
    let q : Fin M → ℝ := fun e ↦ δ * w e
    let bw : ∀ _ : Fin M, Bool → ℝ := fun e ↦ bernoulliBoolWeight (q e)
    let surv (ω : Fin M → Bool) (y : α) : Prop := ∀ f : Fin M, y ∈ inc f → ω f = false
    let Z (ω : Fin M → Bool) : ℝ :=
      ∑ e ∈ Finset.univ.filter (fun e ↦ x ∈ inc e ∧ ∀ y ∈ (inc e).erase x, surv ω y), w e
    let d' (ω : Fin M → Bool) : ℝ := Real.exp (((k - 1 : ℕ) : ℝ) * δ) * Z ω
    ∑ ω ∈ Finset.univ.filter (fun ω ↦
        (1 + 10 * (k : ℝ) * δ) * ε_d < |d' ω - 1|), prodDistWeight bw ω ≤
      2 * Real.exp (-((k : ℝ) * δ * ε_d) ^ 2 / (20 * (k : ℝ) ^ 2 * δ * γ)) := by
  classical
  intro q bw surv Z d'
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hq0 : ∀ e, 0 ≤ q e := fun e ↦ mul_nonneg hδ0.le (hw0 e)
  have hq_half : ∀ e, q e ≤ 1 / 2 :=
    nibble_prob_le_half hk X inc hinc_sub hinc_card w hw0 hεd_le hδ0 hδk hdeg
  have hq1 : ∀ e, q e ≤ 1 := fun e ↦ (hq_half e).trans (by norm_num)
  have hqγ : ∀ e, q e ≤ δ * γ := fun e ↦ mul_le_mul_of_nonneg_left (hγ_w e) hδ0.le
  let E_x := Finset.univ.filter (fun e : Fin M ↦ x ∈ inc e)
  let N_e (e : Fin M) : Finset (Fin M) :=
    Finset.univ.filter fun f ↦ ¬ Disjoint ((inc e).erase x) (inc f)
  have hZ_eq : ∀ ω, Z ω = ∑ e ∈ E_x, if ∀ f ∈ N_e e, ω f = false then w e else 0 := fun ω ↦ by
    dsimp only [Z, E_x]
    rw [Finset.sum_filter]
    have : ∀ e : Fin M, (if x ∈ inc e ∧ ∀ y ∈ (inc e).erase x, surv ω y then w e else 0) =
        if x ∈ inc e then (if ∀ f ∈ N_e e, ω f = false then w e else 0) else 0 := fun e ↦ by
      by_cases hxe : x ∈ inc e
      · simp only [hxe, true_and, ite_true]
        have hiff : (∀ y ∈ (inc e).erase x, surv ω y) ↔ (∀ f ∈ N_e e, ω f = false) := by
          simp only [surv, N_e, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.not_disjoint_iff]
          exact ⟨fun h f ⟨y, hy1, hy2⟩ ↦ h y hy1 f hy2, fun h y hy f hf ↦ h f ⟨y, hy, hf⟩⟩
        simp only [hiff]
      · simp [hxe]
    simp_rw [this, ← Finset.sum_filter]
  let μ : ℝ := ∑ ω : Fin M → Bool, prodDistWeight bw ω * Z ω
  have hμ_eq : μ = ∑ e ∈ E_x, w e * ∏ f ∈ N_e e, (1 - q f) := by
    dsimp only [μ]
    simp_rw [hZ_eq, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    have hfactor : ∀ ω : Fin M → Bool,
        prodDistWeight bw ω * (if ∀ f ∈ N_e e, ω f = false then w e else 0) =
          w e * (prodDistWeight bw ω * (if ∀ f ∈ N_e e, ω f = false then (1 : ℝ) else 0)) := by
      intro ω; split_ifs <;> ring
    simp_rw [hfactor, ← Finset.mul_sum]
    exact congrArg (w e * ·) (sum_prodDistWeight_bernoulli_all_false q (N_e e))
  have hNe_bounds : ∀ e ∈ E_x,
      ((k - 1 : ℕ) : ℝ) * (1 - ε_d) - (k : ℝ) ^ 2 * γ ≤ ∑ f ∈ N_e e, w f ∧
      ∑ f ∈ N_e e, w f ≤ ((k - 1 : ℕ) : ℝ) * (1 + ε_d) := by
    intro e he
    have hxe : x ∈ inc e := (Finset.mem_filter.mp he).2
    let S := (inc e).erase x
    have hScard : S.card = k - 1 := by rw [Finset.card_erase_of_mem hxe, hinc_card e]
    have hNe_eq : N_e e = S.biUnion (fun y ↦ Finset.univ.filter fun f : Fin M ↦ y ∈ inc f) := by
      ext f; simp only [N_e, S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
        Finset.not_disjoint_iff]
    constructor
    · have hbonf : ∑ y ∈ S, ∑ f ∈ Finset.univ.filter (fun f ↦ y ∈ inc f), w f -
          ∑ y ∈ S, ∑ z ∈ S.erase y,
            ∑ f ∈ Finset.univ.filter (fun f ↦ y ∈ inc f ∧ z ∈ inc f), w f ≤
          ∑ f ∈ N_e e, w f := by
        have hpt : ∀ f : Fin M,
            (∑ y ∈ S, if y ∈ inc f then w f else 0) -
            (∑ y ∈ S, ∑ z ∈ S.erase y, if y ∈ inc f ∧ z ∈ inc f then w f else 0) ≤
            if f ∈ N_e e then w f else 0 := fun f ↦ by
          let m_f := (S.filter fun y ↦ y ∈ inc f).card
          have hs1 : (∑ y ∈ S, if y ∈ inc f then w f else 0) = (m_f : ℝ) * w f := by
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
          have hs2 : (∑ y ∈ S, ∑ z ∈ S.erase y, if y ∈ inc f ∧ z ∈ inc f then w f else 0) =
              ((m_f * (m_f - 1) : ℕ) : ℝ) * w f := by
            have hinner : ∀ y ∈ S, (∑ z ∈ S.erase y, if y ∈ inc f ∧ z ∈ inc f then w f else 0) =
                if y ∈ inc f then ((m_f - 1 : ℕ) : ℝ) * w f else 0 := fun y hy ↦ by
              by_cases hyf : y ∈ inc f
              · simp only [hyf, true_and, ite_true]
                rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
                have hfeq : (S.erase y).filter (fun z ↦ z ∈ inc f) =
                    (S.filter fun z ↦ z ∈ inc f).erase y := by
                  ext z; simp only [Finset.mem_filter, Finset.mem_erase]; tauto
                rw [hfeq, Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hy, hyf⟩)]
              · simp [hyf]
            rw [Finset.sum_congr rfl hinner, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
            push_cast [Nat.cast_mul]; ring
          rw [hs1, hs2]
          by_cases hm0 : m_f = 0
          · have hnot : f ∉ N_e e := by
              rw [hNe_eq, Finset.mem_biUnion]; push Not
              intro y hy; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              intro hyf
              have : 0 < m_f := Finset.card_pos.mpr ⟨y, Finset.mem_filter.mpr ⟨hy, hyf⟩⟩
              omega
            simp [hm0, hnot]
          · have hmem : f ∈ N_e e := by
              rcases Finset.card_pos.mp (Nat.pos_of_ne_zero hm0) with ⟨y, hy⟩
              rw [hNe_eq]; exact Finset.mem_biUnion.mpr
                ⟨y, (Finset.mem_filter.mp hy).1,
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hy).2⟩⟩
            simp only [hmem, ite_true]
            have hnat : m_f ≤ 1 + m_f * (m_f - 1) := by
              rcases m_f with _ | m'
              · omega
              · simp only [Nat.add_sub_cancel]; nlinarith
            have hR : (m_f : ℝ) ≤ 1 + ((m_f * (m_f - 1) : ℕ) : ℝ) := by exact_mod_cast hnat
            nlinarith [hw0 f]
        have hsum := Finset.sum_le_sum fun f (_ : f ∈ (Finset.univ : Finset (Fin M))) ↦ hpt f
        rw [Finset.sum_sub_distrib, ← Finset.sum_filter] at hsum
        have h1 : (∑ f : Fin M, ∑ y ∈ S, if y ∈ inc f then w f else 0) =
            ∑ y ∈ S, ∑ f ∈ Finset.univ.filter (fun f ↦ y ∈ inc f), w f := by
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun y _ ↦ by rw [Finset.sum_filter]
        have h2 : (∑ f : Fin M, ∑ y ∈ S, ∑ z ∈ S.erase y,
              if y ∈ inc f ∧ z ∈ inc f then w f else 0) =
            ∑ y ∈ S, ∑ z ∈ S.erase y,
              ∑ f ∈ Finset.univ.filter (fun f ↦ y ∈ inc f ∧ z ∈ inc f), w f := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun y _ ↦ ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun z _ ↦ by rw [Finset.sum_filter]
        have h3 : (∑ f ∈ Finset.univ.filter (· ∈ N_e e), w f) = ∑ f ∈ N_e e, w f := by
          congr 1; ext f; simp
        linarith
      have hdeg_sum : ((k - 1 : ℕ) : ℝ) * (1 - ε_d) ≤
          ∑ y ∈ S, ∑ f ∈ Finset.univ.filter (fun f ↦ y ∈ inc f), w f := by
        calc ((k - 1 : ℕ) : ℝ) * (1 - ε_d) = ∑ _ ∈ S, (1 - ε_d) := by
              rw [Finset.sum_const, hScard, nsmul_eq_mul]
          _ ≤ ∑ y ∈ S, ∑ f ∈ Finset.univ.filter (fun f ↦ y ∈ inc f), w f :=
              Finset.sum_le_sum fun y hy ↦ (hdeg y (hinc_sub e (Finset.mem_of_mem_erase hy))).1
      have hcod_sum : ∑ y ∈ S, ∑ z ∈ S.erase y,
            ∑ f ∈ Finset.univ.filter (fun f ↦ y ∈ inc f ∧ z ∈ inc f), w f ≤ (k : ℝ) ^ 2 * γ := by
        calc ∑ y ∈ S, ∑ z ∈ S.erase y,
              ∑ f ∈ Finset.univ.filter (fun f ↦ y ∈ inc f ∧ z ∈ inc f), w f
            ≤ ∑ y ∈ S, ∑ _ ∈ S.erase y, γ := Finset.sum_le_sum fun y hy ↦
                Finset.sum_le_sum fun z hz ↦
                  hcodeg y (hinc_sub e (Finset.mem_of_mem_erase hy))
                    z (hinc_sub e (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hz)))
                    (Finset.mem_erase.mp hz).1.symm
          _ = ((S.card * (S.card - 1) : ℕ) : ℝ) * γ := by
              have hinner : ∀ y ∈ S, (∑ _ ∈ S.erase y, γ) = ((S.card - 1 : ℕ) : ℝ) * γ :=
                fun y hy ↦ by rw [Finset.sum_const, Finset.card_erase_of_mem hy, nsmul_eq_mul]
              rw [Finset.sum_congr rfl hinner, Finset.sum_const, nsmul_eq_mul]
              push_cast [Nat.cast_mul]; ring
          _ ≤ (k : ℝ) ^ 2 * γ := by
              refine mul_le_mul_of_nonneg_right ?_ hγ0.le
              have : S.card * (S.card - 1) ≤ k * k := by
                rw [hScard]; exact Nat.mul_le_mul (by omega) (by omega)
              rw [sq]; exact_mod_cast this
      linarith
    · rw [hNe_eq]
      calc ∑ f ∈ S.biUnion (fun y ↦ Finset.univ.filter fun f : Fin M ↦ y ∈ inc f), w f
          ≤ ∑ y ∈ S, ∑ f ∈ Finset.univ.filter (fun f ↦ y ∈ inc f), w f :=
            sum_biUnion_le_of_nonneg fun f _ ↦ hw0 f
        _ ≤ ∑ _ ∈ S, (1 + ε_d) :=
            Finset.sum_le_sum fun y hy ↦ (hdeg y (hinc_sub e (Finset.mem_of_mem_erase hy))).2
        _ = ((k - 1 : ℕ) : ℝ) * (1 + ε_d) := by rw [Finset.sum_const, hScard, nsmul_eq_mul]
  have hμ_renorm : |Real.exp (((k - 1 : ℕ) : ℝ) * δ) * μ - 1| ≤
      (1 + 8 * (k : ℝ) * δ) * ε_d := by
    have hprod_bd : ∀ e ∈ E_x,
        1 - 2 * (k : ℝ) * δ * ε_d ≤
          Real.exp (((k - 1 : ℕ) : ℝ) * δ) * ∏ f ∈ N_e e, (1 - q f) ∧
        Real.exp (((k - 1 : ℕ) : ℝ) * δ) * ∏ f ∈ N_e e, (1 - q f) ≤
          1 + 4 * (k : ℝ) * δ * ε_d := by
      intro e he
      have hpb := prod_one_sub_bounds (N_e e) (fun f _ ↦ hq0 f) (fun f _ ↦ hq_half f)
        (fun f _ ↦ hqγ f)
      have hW := hNe_bounds e he
      have hsum_q : ∑ f ∈ N_e e, q f = δ * ∑ f ∈ N_e e, w f := by
        dsimp only [q]; rw [Finset.mul_sum]
      have hk1 : ((k - 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.sub_le k 1
      constructor
      · have hW2 : ∑ f ∈ N_e e, w f ≤ 2 * (k : ℝ) := by nlinarith
        have hexp_arg : - (2 * (k : ℝ) * δ * ε_d) ≤
            ((k - 1 : ℕ) : ℝ) * δ + (-(∑ f ∈ N_e e, q f) - 2 * (δ * γ) * (∑ f ∈ N_e e, q f)) := by
          rw [hsum_q]
          have h1 : 2 * (δ * γ) * (δ * ∑ f ∈ N_e e, w f) ≤ 4 * δ ^ 2 * (k : ℝ) * γ := by
            calc 2 * (δ * γ) * (δ * ∑ f ∈ N_e e, w f)
                ≤ 2 * (δ * γ) * (δ * (2 * (k : ℝ))) :=
                  mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hW2 hδ0.le) (by positivity)
              _ = 4 * δ ^ 2 * (k : ℝ) * γ := by ring
          have h2 : 4 * δ ^ 2 * (k : ℝ) * γ ≤ δ * ε_d := by
            have := mul_le_mul_of_nonneg_left hγ_δ hδ0.le; linarith
          have h3 : δ * ∑ f ∈ N_e e, w f ≤ δ * (((k - 1 : ℕ) : ℝ) * (1 + ε_d)) :=
            mul_le_mul_of_nonneg_left hW.2 hδ0.le
          have h4 : ((k - 1 : ℕ) : ℝ) * (δ * ε_d) ≤ (k : ℝ) * (δ * ε_d) :=
            mul_le_mul_of_nonneg_right hk1 (by positivity)
          have h5 : δ * ε_d ≤ (k : ℝ) * δ * ε_d := by
            have := mul_le_mul_of_nonneg_right (by linarith : (1 : ℝ) ≤ (k : ℝ))
              (mul_nonneg hδ0.le hεd0.le)
            linarith
          linarith
        calc 1 - 2 * (k : ℝ) * δ * ε_d ≤ Real.exp (-(2 * (k : ℝ) * δ * ε_d)) := by
              linarith [Real.add_one_le_exp (-(2 * (k : ℝ) * δ * ε_d))]
          _ ≤ Real.exp (((k - 1 : ℕ) : ℝ) * δ +
                (-(∑ f ∈ N_e e, q f) - 2 * (δ * γ) * (∑ f ∈ N_e e, q f))) :=
              Real.exp_le_exp.mpr hexp_arg
          _ = Real.exp (((k - 1 : ℕ) : ℝ) * δ) *
                Real.exp (-(∑ f ∈ N_e e, q f) - 2 * (δ * γ) * (∑ f ∈ N_e e, q f)) :=
              Real.exp_add _ _
          _ ≤ Real.exp (((k - 1 : ℕ) : ℝ) * δ) * ∏ f ∈ N_e e, (1 - q f) :=
              mul_le_mul_of_nonneg_left hpb.1 (Real.exp_nonneg _)
      · have hexp_arg : ((k - 1 : ℕ) : ℝ) * δ + (-∑ f ∈ N_e e, q f) ≤
            2 * (k : ℝ) * δ * ε_d := by
          rw [hsum_q]
          have h1 : δ * (((k - 1 : ℕ) : ℝ) * (1 - ε_d) - (k : ℝ) ^ 2 * γ) ≤
              δ * ∑ f ∈ N_e e, w f := mul_le_mul_of_nonneg_left hW.1 hδ0.le
          have h2 : δ * ((k : ℝ) ^ 2 * γ) ≤ δ * ε_d := mul_le_mul_of_nonneg_left hγ_ε hδ0.le
          have h3 : ((k - 1 : ℕ) : ℝ) * (δ * ε_d) ≤ (k : ℝ) * (δ * ε_d) :=
            mul_le_mul_of_nonneg_right hk1 (by positivity)
          have h4 : δ * ε_d ≤ (k : ℝ) * δ * ε_d := by
            have := mul_le_mul_of_nonneg_right (by linarith : (1 : ℝ) ≤ (k : ℝ))
              (mul_nonneg hδ0.le hεd0.le)
            linarith
          linarith
        have hsmall : 2 * (k : ℝ) * δ * ε_d ≤ 1 / 2 := by nlinarith
        have hlin : Real.exp (2 * (k : ℝ) * δ * ε_d) ≤ 1 + 4 * (k : ℝ) * δ * ε_d := by
          have h1 := real_exp_le_one_add_add_sq (x := 2 * (k : ℝ) * δ * ε_d)
            (by rw [abs_of_nonneg (by positivity)]; linarith)
          have hsq : (2 * (k : ℝ) * δ * ε_d) ^ 2 ≤ 2 * (k : ℝ) * δ * ε_d := by
            have h0 : 0 ≤ 2 * (k : ℝ) * δ * ε_d := by positivity
            nlinarith
          linarith
        calc Real.exp (((k - 1 : ℕ) : ℝ) * δ) * ∏ f ∈ N_e e, (1 - q f)
            ≤ Real.exp (((k - 1 : ℕ) : ℝ) * δ) * Real.exp (-∑ f ∈ N_e e, q f) :=
              mul_le_mul_of_nonneg_left hpb.2 (Real.exp_nonneg _)
          _ = Real.exp (((k - 1 : ℕ) : ℝ) * δ + (-∑ f ∈ N_e e, q f)) := (Real.exp_add _ _).symm
          _ ≤ Real.exp (2 * (k : ℝ) * δ * ε_d) := Real.exp_le_exp.mpr hexp_arg
          _ ≤ 1 + 4 * (k : ℝ) * δ * ε_d := hlin
    rw [hμ_eq, Finset.mul_sum]
    have hdx := hdeg x hx
    rw [abs_le]
    constructor
    · have hlo : (1 - ε_d) * (1 - 2 * (k : ℝ) * δ * ε_d) ≤
          ∑ e ∈ E_x, Real.exp (((k - 1 : ℕ) : ℝ) * δ) * (w e * ∏ f ∈ N_e e, (1 - q f)) := by
        calc (1 - ε_d) * (1 - 2 * (k : ℝ) * δ * ε_d)
            ≤ (∑ e ∈ E_x, w e) * (1 - 2 * (k : ℝ) * δ * ε_d) :=
              mul_le_mul_of_nonneg_right hdx.1 (by nlinarith)
          _ = ∑ e ∈ E_x, w e * (1 - 2 * (k : ℝ) * δ * ε_d) := Finset.sum_mul _ _ _
          _ ≤ ∑ e ∈ E_x, w e * (Real.exp (((k - 1 : ℕ) : ℝ) * δ) * ∏ f ∈ N_e e, (1 - q f)) :=
              Finset.sum_le_sum fun e he ↦ mul_le_mul_of_nonneg_left (hprod_bd e he).1 (hw0 e)
          _ = _ := Finset.sum_congr rfl fun e _ ↦ by ring
      have hpos : 0 ≤ (k : ℝ) * δ * ε_d := by positivity
      nlinarith
    · have hhi : ∑ e ∈ E_x, Real.exp (((k - 1 : ℕ) : ℝ) * δ) * (w e * ∏ f ∈ N_e e, (1 - q f)) ≤
          (1 + ε_d) * (1 + 4 * (k : ℝ) * δ * ε_d) := by
        calc ∑ e ∈ E_x, Real.exp (((k - 1 : ℕ) : ℝ) * δ) * (w e * ∏ f ∈ N_e e, (1 - q f))
            = ∑ e ∈ E_x, w e * (Real.exp (((k - 1 : ℕ) : ℝ) * δ) * ∏ f ∈ N_e e, (1 - q f)) :=
              Finset.sum_congr rfl fun e _ ↦ by ring
          _ ≤ ∑ e ∈ E_x, w e * (1 + 4 * (k : ℝ) * δ * ε_d) :=
              Finset.sum_le_sum fun e he ↦ mul_le_mul_of_nonneg_left (hprod_bd e he).2 (hw0 e)
          _ = (∑ e ∈ E_x, w e) * (1 + 4 * (k : ℝ) * δ * ε_d) := (Finset.sum_mul _ _ _).symm
          _ ≤ (1 + ε_d) * (1 + 4 * (k : ℝ) * δ * ε_d) :=
              mul_le_mul_of_nonneg_right hdx.2 (by positivity)
      have hpos : 0 ≤ (k : ℝ) * δ * ε_d := by positivity
      nlinarith
  let c_lip (f : Fin M) : ℝ :=
    ∑ e ∈ E_x.filter (fun e ↦ ¬ Disjoint ((inc e).erase x) (inc f)), w e
  have hclip_0 : ∀ f, 0 ≤ c_lip f := fun f ↦ Finset.sum_nonneg fun e _ ↦ hw0 e
  have hclip_le : ∀ f, c_lip f ≤ (k : ℝ) * γ := fun f ↦ by
    have hsub : E_x.filter (fun e ↦ ¬ Disjoint ((inc e).erase x) (inc f)) ⊆
        ((inc f).erase x).biUnion (fun y ↦ Finset.univ.filter fun e ↦ x ∈ inc e ∧ y ∈ inc e) := by
      intro e he
      rcases Finset.mem_filter.mp he with ⟨heEx, hnd⟩
      rcases Finset.not_disjoint_iff.mp hnd with ⟨y, hy1, hy2⟩
      exact Finset.mem_biUnion.mpr ⟨y, Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hy1).1, hy2⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp heEx).2,
          (Finset.mem_erase.mp hy1).2⟩⟩
    calc c_lip f ≤ ∑ e ∈ ((inc f).erase x).biUnion
            (fun y ↦ Finset.univ.filter fun e ↦ x ∈ inc e ∧ y ∈ inc e), w e :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun e _ _ ↦ hw0 e
      _ ≤ ∑ y ∈ (inc f).erase x,
            ∑ e ∈ Finset.univ.filter (fun e ↦ x ∈ inc e ∧ y ∈ inc e), w e :=
          sum_biUnion_le_of_nonneg fun e _ ↦ hw0 e
      _ ≤ ∑ _ ∈ (inc f).erase x, γ := Finset.sum_le_sum fun y hy ↦
          hcodeg x hx y (hinc_sub f (Finset.mem_of_mem_erase hy)) (Finset.mem_erase.mp hy).1.symm
      _ = (((inc f).erase x).card : ℝ) * γ := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (k : ℝ) * γ := by
          refine mul_le_mul_of_nonneg_right ?_ hγ0.le
          have : ((inc f).erase x).card ≤ k := (Finset.card_erase_le).trans_eq (hinc_card f)
          exact_mod_cast this
  have hV_le : ∑ f : Fin M, q f * (c_lip f) ^ 2 ≤ 4 * (k : ℝ) ^ 2 * δ * γ := by
    have hsum_c : ∑ f : Fin M, w f * c_lip f ≤ 4 * (k : ℝ) := by
      have hswap : ∑ f : Fin M, w f * c_lip f =
          ∑ e ∈ E_x, w e * ∑ f ∈ N_e e, w f := by
        simp_rw [c_lip, Finset.mul_sum]
        have h1 : ∀ f : Fin M, ∑ e ∈ E_x.filter (fun e ↦ ¬ Disjoint ((inc e).erase x) (inc f)),
            w f * w e = ∑ e ∈ E_x, if f ∈ N_e e then w e * w f else 0 := fun f ↦ by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun e _ ↦ ?_
          simp only [N_e, Finset.mem_filter, Finset.mem_univ, true_and]
          split_ifs <;> ring
        have h2 : ∑ f : Fin M, ∑ e ∈ E_x.filter (fun e ↦ ¬ Disjoint ((inc e).erase x) (inc f)),
            w f * w e = ∑ e ∈ E_x, ∑ f : Fin M, if f ∈ N_e e then w e * w f else 0 := by
          simp_rw [h1]; exact Finset.sum_comm
        rw [h2]
        refine Finset.sum_congr rfl fun e _ ↦ by
          rw [← Finset.sum_filter]; congr 1; ext f; simp
      rw [hswap]
      calc ∑ e ∈ E_x, w e * ∑ f ∈ N_e e, w f
          ≤ ∑ e ∈ E_x, w e * (2 * (k : ℝ)) := Finset.sum_le_sum fun e he ↦
            mul_le_mul_of_nonneg_left (by
              have h1 := (hNe_bounds e he).2
              have h2 : ((k - 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.sub_le k 1
              nlinarith) (hw0 e)
        _ = (∑ e ∈ E_x, w e) * (2 * (k : ℝ)) := (Finset.sum_mul _ _ _).symm
        _ ≤ 2 * (2 * (k : ℝ)) :=
            mul_le_mul_of_nonneg_right (by linarith [(hdeg x hx).2]) (by positivity)
        _ = 4 * (k : ℝ) := by ring
    calc ∑ f : Fin M, q f * (c_lip f) ^ 2
        ≤ ∑ f : Fin M, (δ * w f) * (((k : ℝ) * γ) * c_lip f) :=
          Finset.sum_le_sum fun f _ ↦ by
            rw [sq]
            exact mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right (hclip_le f) (hclip_0 f)) (hq0 f)
      _ = ((k : ℝ) * δ * γ) * ∑ f : Fin M, w f * c_lip f := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun f _ ↦ by ring
      _ ≤ ((k : ℝ) * δ * γ) * (4 * (k : ℝ)) := mul_le_mul_of_nonneg_left hsum_c (by positivity)
      _ = 4 * (k : ℝ) ^ 2 * δ * γ := by ring
  have hlip : ∀ (f : Fin M) (ω : Fin M → Bool),
      |Z (Function.update ω f true) - Z (Function.update ω f false)| ≤ c_lip f := fun f ω ↦ by
    rw [hZ_eq, hZ_eq, ← Finset.sum_sub_distrib]
    have htri : |∑ e ∈ E_x, ((if ∀ g ∈ N_e e, Function.update ω f true g = false then w e else 0) -
        (if ∀ g ∈ N_e e, Function.update ω f false g = false then w e else 0))| ≤
        ∑ e ∈ E_x, |(if ∀ g ∈ N_e e, Function.update ω f true g = false then w e else 0) -
        (if ∀ g ∈ N_e e, Function.update ω f false g = false then w e else 0)| :=
      Finset.abs_sum_le_sum_abs _ _
    refine htri.trans ?_
    have hterm : ∀ e ∈ E_x,
        |(if ∀ g ∈ N_e e, Function.update ω f true g = false then w e else 0) -
          (if ∀ g ∈ N_e e, Function.update ω f false g = false then w e else 0)| ≤
        if ¬ Disjoint ((inc e).erase x) (inc f) then w e else 0 := fun e _ ↦ by
      by_cases hnd : ¬ Disjoint ((inc e).erase x) (inc f)
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hnd)]
        split_ifs <;> simp [abs_of_nonneg (hw0 e), hw0 e]
      · simp only [hnd, ite_false]
        have hnotf : f ∉ N_e e := by simp [N_e, hnd]
        have hiff : (∀ g ∈ N_e e, Function.update ω f true g = false) ↔
            (∀ g ∈ N_e e, Function.update ω f false g = false) := by
          refine forall₂_congr fun g hg ↦ ?_
          have hgf : g ≠ f := fun h ↦ hnotf (h ▸ hg)
          simp [Function.update_of_ne hgf]
        simp [hiff]
    exact (Finset.sum_le_sum hterm).trans_eq (Finset.sum_filter _ _).symm
  have htail := bernoulliBool_abs_tail hq0 hq1 Z c_lip (b := (k : ℝ) * γ)
    (V := 4 * (k : ℝ) ^ 2 * δ * γ) (u := (k : ℝ) * δ * ε_d)
    hclip_0 hclip_le (by positivity) hV_le (by positivity) hlip (by positivity)
  have hexp_k1 : Real.exp (((k - 1 : ℕ) : ℝ) * δ) ≤ 2 := by
    have hk1 : ((k - 1 : ℕ) : ℝ) * δ ≤ 1 / 2 := by
      have : ((k - 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.sub_le k 1
      nlinarith
    have h1 := real_exp_le_one_add_add_sq (x := ((k - 1 : ℕ) : ℝ) * δ)
      (by rw [abs_of_nonneg (by positivity)]; linarith)
    have h0 : 0 ≤ ((k - 1 : ℕ) : ℝ) * δ := by positivity
    nlinarith
  have hsub : Finset.univ.filter (fun ω ↦ (1 + 10 * (k : ℝ) * δ) * ε_d < |d' ω - 1|) ⊆
      Finset.univ.filter (fun ω ↦ (k : ℝ) * δ * ε_d ≤ |Z ω - μ|) := by
    intro ω hω
    have hcond := (Finset.mem_filter.mp hω).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    have htri : |d' ω - 1| ≤ |d' ω - Real.exp (((k - 1 : ℕ) : ℝ) * δ) * μ| +
        |Real.exp (((k - 1 : ℕ) : ℝ) * δ) * μ - 1| := by
      have := abs_add_le (d' ω - Real.exp (((k - 1 : ℕ) : ℝ) * δ) * μ)
        (Real.exp (((k - 1 : ℕ) : ℝ) * δ) * μ - 1)
      simpa only [sub_add_sub_cancel] using this
    have hmul_abs : |d' ω - Real.exp (((k - 1 : ℕ) : ℝ) * δ) * μ| =
        Real.exp (((k - 1 : ℕ) : ℝ) * δ) * |Z ω - μ| := by
      dsimp only [d']; rw [← mul_sub, abs_mul, abs_of_pos (Real.exp_pos _)]
    have hbd : Real.exp (((k - 1 : ℕ) : ℝ) * δ) * |Z ω - μ| ≤ 2 * |Z ω - μ| :=
      mul_le_mul_of_nonneg_right hexp_k1 (abs_nonneg _)
    linarith
  have hden_le : 4 * (4 * (k : ℝ) ^ 2 * δ * γ) + 2 * ((k : ℝ) * γ) * ((k : ℝ) * δ * ε_d) ≤
      20 * (k : ℝ) ^ 2 * δ * γ := by
    have hpos : 0 ≤ (k : ℝ) ^ 2 * δ * γ := by positivity
    nlinarith
  have hexp_tail : Real.exp (-((k : ℝ) * δ * ε_d) ^ 2 /
      (4 * (4 * (k : ℝ) ^ 2 * δ * γ) + 2 * ((k : ℝ) * γ) * ((k : ℝ) * δ * ε_d))) ≤
      Real.exp (-((k : ℝ) * δ * ε_d) ^ 2 / (20 * (k : ℝ) ^ 2 * δ * γ)) := by
    refine Real.exp_le_exp.mpr ?_
    have hdiv := div_le_div_of_nonneg_left (sq_nonneg ((k : ℝ) * δ * ε_d))
      (by positivity : (0 : ℝ) < 4 * (4 * (k : ℝ) ^ 2 * δ * γ) +
        2 * ((k : ℝ) * γ) * ((k : ℝ) * δ * ε_d)) hden_le
    simpa [neg_div] using neg_le_neg hdiv
  calc ∑ ω ∈ Finset.univ.filter (fun ω ↦ (1 + 10 * (k : ℝ) * δ) * ε_d < |d' ω - 1|),
        prodDistWeight bw ω
      ≤ ∑ ω ∈ Finset.univ.filter (fun ω ↦ (k : ℝ) * δ * ε_d ≤ |Z ω - μ|),
          prodDistWeight bw ω :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun ω _ _ ↦
          prodDistWeight_nonneg (fun e b ↦ bernoulliBoolWeight_nonneg (hq0 e) (hq1 e) b) ω
    _ ≤ 2 * Real.exp (-((k : ℝ) * δ * ε_d) ^ 2 /
          (4 * (4 * (k : ℝ) ^ 2 * δ * γ) + 2 * ((k : ℝ) * γ) * ((k : ℝ) * δ * ε_d))) := htail
    _ ≤ 2 * Real.exp (-((k : ℝ) * δ * ε_d) ^ 2 / (20 * (k : ℝ) ^ 2 * δ * γ)) := by linarith


/-- Upper tail for the surviving elements of a test set `S` in a single nibble round. -/
theorem nibble_test_survival_tail {α : Type*} [DecidableEq α] {k M : ℕ} (hk : 2 ≤ k)
    (X : Finset α) (inc : Fin M → Finset α) (hinc_sub : ∀ e, inc e ⊆ X)
    (hinc_card : ∀ e, (inc e).card = k) (w : Fin M → ℝ) (hw0 : ∀ e, 0 ≤ w e)
    {ε_d δ N_S : ℝ} (hεd0 : 0 < ε_d) (hεd_le : ε_d ≤ 1 / 4)
    (hδ0 : 0 < δ) (hδk : 10 * (k : ℝ) * δ ≤ 1) (hNS : 1 ≤ N_S)
    (hdeg : ∀ x ∈ X, 1 - ε_d ≤ ∑ e ∈ Finset.univ.filter (fun e ↦ x ∈ inc e), w e ∧
      ∑ e ∈ Finset.univ.filter (fun e ↦ x ∈ inc e), w e ≤ 1 + ε_d)
    (S : Finset α) (hSX : S ⊆ X) (hS_card : (S.card : ℝ) ≤ N_S)
    (hS_inter : ∀ e, (inc e ∩ S).card ≤ 1) :
    let q : Fin M → ℝ := fun e ↦ δ * w e
    let bw : ∀ _ : Fin M, Bool → ℝ := fun e ↦ bernoulliBoolWeight (q e)
    let surv (ω : Fin M → Bool) (y : α) : Prop := ∀ f : Fin M, y ∈ inc f → ω f = false
    let Xsurv (ω : Fin M → Bool) : ℝ := ∑ x ∈ S, if surv ω x then (1 : ℝ) else 0
    ∑ ω ∈ Finset.univ.filter (fun ω ↦
        Real.exp (- δ * (1 - ε_d)) * (S.card : ℝ) + δ ^ 2 * N_S < Xsurv ω),
        prodDistWeight bw ω ≤
      2 * Real.exp (- δ ^ 3 * N_S / 10) := by
  classical
  intro q bw surv Xsurv
  have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hδ_le : δ ≤ 1 / 20 := by nlinarith
  have hq0 : ∀ e, 0 ≤ q e := fun e ↦ mul_nonneg hδ0.le (hw0 e)
  have hq_half : ∀ e, q e ≤ 1 / 2 :=
    nibble_prob_le_half hk X inc hinc_sub hinc_card w hw0 hεd_le hδ0 hδk hdeg
  have hq1 : ∀ e, q e ≤ 1 := fun e ↦ (hq_half e).trans (by norm_num)
  let μ : ℝ := ∑ ω : Fin M → Bool, prodDistWeight bw ω * Xsurv ω
  have hμ_le : μ ≤ Real.exp (- δ * (1 - ε_d)) * (S.card : ℝ) := by
    have hμ_eq : μ = ∑ x ∈ S, ∏ e ∈ Finset.univ.filter (fun e ↦ x ∈ inc e), (1 - q e) := by
      dsimp only [μ, Xsurv]
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      have hiff : ∀ ω : Fin M → Bool,
          surv ω x ↔ ∀ e ∈ Finset.univ.filter (fun e ↦ x ∈ inc e), ω e = false := fun ω ↦ by
        simp [surv]
      simp_rw [hiff]
      exact sum_prodDistWeight_bernoulli_all_false q _
    rw [hμ_eq]
    calc ∑ x ∈ S, ∏ e ∈ Finset.univ.filter (fun e ↦ x ∈ inc e), (1 - q e)
        ≤ ∑ _x ∈ S, Real.exp (- δ * (1 - ε_d)) := by
          refine Finset.sum_le_sum fun x hx ↦ ?_
          have hpb := (prod_one_sub_bounds (Finset.univ.filter fun e ↦ x ∈ inc e)
            (fun e _ ↦ hq0 e) (fun e _ ↦ hq_half e) (fun e _ ↦ hq1 e)).2
          refine hpb.trans (Real.exp_le_exp.mpr ?_)
          have hsum_q : ∑ e ∈ Finset.univ.filter (fun e ↦ x ∈ inc e), q e =
              δ * ∑ e ∈ Finset.univ.filter (fun e ↦ x ∈ inc e), w e := by
            dsimp only [q]; rw [Finset.mul_sum]
          have hdx := (hdeg x (hSX hx)).1
          rw [hsum_q]; nlinarith
      _ = Real.exp (- δ * (1 - ε_d)) * (S.card : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
  let c_lip (f : Fin M) : ℝ := if (inc f ∩ S).Nonempty then 1 else 0
  have hclip_0 : ∀ f, 0 ≤ c_lip f := fun f ↦ by dsimp only [c_lip]; split_ifs <;> norm_num
  have hclip_1 : ∀ f, c_lip f ≤ 1 := fun f ↦ by dsimp only [c_lip]; split_ifs <;> norm_num
  have hlip : ∀ (f : Fin M) (ω : Fin M → Bool),
      |Xsurv (Function.update ω f true) - Xsurv (Function.update ω f false)| ≤ c_lip f :=
    fun f ω ↦ by
    dsimp only [Xsurv]
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hterm : ∀ x ∈ S,
        |(if surv (Function.update ω f true) x then (1 : ℝ) else 0) -
          (if surv (Function.update ω f false) x then (1 : ℝ) else 0)| ≤
        if x ∈ inc f then 1 else 0 := fun x _ ↦ by
      by_cases hxf : x ∈ inc f
      · simp only [hxf, ite_true]; split_ifs <;> norm_num
      · simp only [hxf, ite_false]
        have hiff : surv (Function.update ω f true) x ↔ surv (Function.update ω f false) x := by
          refine forall_congr' fun g ↦ imp_congr_right fun hxg ↦ ?_
          have hgf : g ≠ f := fun h ↦ hxf (h ▸ hxg)
          simp [Function.update_of_ne hgf]
        simp [hiff]
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hfeq : S.filter (fun x ↦ x ∈ inc f) = inc f ∩ S := by
      ext x; simp only [Finset.mem_filter, Finset.mem_inter, and_comm]
    rw [hfeq]
    dsimp only [c_lip]
    by_cases hne : (inc f ∩ S).Nonempty
    · simp only [hne, ite_true]; exact_mod_cast hS_inter f
    · simp only [Finset.not_nonempty_iff_eq_empty.mp hne]; simp
  have hV_le : ∑ f : Fin M, q f * (c_lip f) ^ 2 ≤ 2 * δ * N_S := by
    have hsub : Finset.univ.filter (fun f : Fin M ↦ (inc f ∩ S).Nonempty) ⊆
        S.biUnion (fun x ↦ Finset.univ.filter fun f : Fin M ↦ x ∈ inc f) := by
      intro f hf
      rcases (Finset.mem_filter.mp hf).2 with ⟨x, hx⟩
      rcases Finset.mem_inter.mp hx with ⟨hx1, hx2⟩
      exact Finset.mem_biUnion.mpr ⟨x, hx2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx1⟩⟩
    have hsq : ∀ f : Fin M, q f * (c_lip f) ^ 2 =
        if (inc f ∩ S).Nonempty then q f else 0 := fun f ↦ by
      dsimp only [c_lip]; split_ifs <;> ring
    simp_rw [hsq, ← Finset.sum_filter]
    calc ∑ f ∈ Finset.univ.filter (fun f : Fin M ↦ (inc f ∩ S).Nonempty), q f
        ≤ ∑ f ∈ S.biUnion (fun x ↦ Finset.univ.filter fun f : Fin M ↦ x ∈ inc f), q f :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun f _ _ ↦ hq0 f
      _ ≤ ∑ x ∈ S, ∑ f ∈ Finset.univ.filter (fun f ↦ x ∈ inc f), q f :=
          sum_biUnion_le_of_nonneg fun f _ ↦ hq0 f
      _ ≤ ∑ _x ∈ S, 2 * δ := Finset.sum_le_sum fun x hx ↦ by
          have hsum_q : ∑ f ∈ Finset.univ.filter (fun f ↦ x ∈ inc f), q f =
              δ * ∑ f ∈ Finset.univ.filter (fun f ↦ x ∈ inc f), w f := by
            dsimp only [q]; rw [Finset.mul_sum]
          rw [hsum_q]; nlinarith [(hdeg x (hSX hx)).2]
      _ = (S.card : ℝ) * (2 * δ) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 2 * δ * N_S := by nlinarith
  have htail := bernoulliBool_abs_tail hq0 hq1 Xsurv c_lip (b := 1) (V := 2 * δ * N_S)
    (u := δ ^ 2 * N_S) hclip_0 hclip_1 (by norm_num) hV_le (by positivity) hlip (by positivity)
  have hsub : Finset.univ.filter (fun ω ↦
        Real.exp (- δ * (1 - ε_d)) * (S.card : ℝ) + δ ^ 2 * N_S < Xsurv ω) ⊆
      Finset.univ.filter (fun ω ↦ δ ^ 2 * N_S ≤ |Xsurv ω - μ|) := by
    intro ω hω
    have hlt := (Finset.mem_filter.mp hω).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    exact le_trans (by linarith) (le_abs_self (Xsurv ω - μ))
  have hden_le : 4 * (2 * δ * N_S) + 2 * 1 * (δ ^ 2 * N_S) ≤ 10 * δ * N_S := by
    have hpos : 0 ≤ δ * N_S := by positivity
    nlinarith
  have hexp_le : Real.exp (-(δ ^ 2 * N_S) ^ 2 / (4 * (2 * δ * N_S) + 2 * 1 * (δ ^ 2 * N_S))) ≤
      Real.exp (- δ ^ 3 * N_S / 10) := by
    refine Real.exp_le_exp.mpr ?_
    have h1 := div_le_div_of_nonneg_left (sq_nonneg (δ ^ 2 * N_S))
      (by positivity : (0 : ℝ) < 4 * (2 * δ * N_S) + 2 * 1 * (δ ^ 2 * N_S)) hden_le
    have heq : (δ ^ 2 * N_S) ^ 2 / (10 * δ * N_S) = δ ^ 3 * N_S / 10 := by
      have hδne : δ ≠ 0 := hδ0.ne'
      have hNne : N_S ≠ 0 := by linarith
      field_simp
    rw [heq] at h1
    simpa [neg_div] using neg_le_neg h1
  calc ∑ ω ∈ Finset.univ.filter (fun ω ↦
          Real.exp (- δ * (1 - ε_d)) * (S.card : ℝ) + δ ^ 2 * N_S < Xsurv ω),
        prodDistWeight bw ω
      ≤ ∑ ω ∈ Finset.univ.filter (fun ω ↦ δ ^ 2 * N_S ≤ |Xsurv ω - μ|), prodDistWeight bw ω :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun ω _ _ ↦
          prodDistWeight_nonneg (fun e b ↦ bernoulliBoolWeight_nonneg (hq0 e) (hq1 e) b) ω
    _ ≤ 2 * Real.exp (-(δ ^ 2 * N_S) ^ 2 / (4 * (2 * δ * N_S) + 2 * 1 * (δ ^ 2 * N_S))) := htail
    _ ≤ 2 * Real.exp (- δ ^ 3 * N_S / 10) := by linarith


/-- Upper tail for the waste elements `S ∩ W(ω)` (covered by colliding chosen hyperedges) in a
single nibble round, obtained by applying `nibble_fwd_waste_tail` in both index orders via
`Fin.rev`. -/
theorem nibble_waste_tail {α : Type*} [DecidableEq α] {k M : ℕ} (hk : 2 ≤ k)
    (X : Finset α) (inc : Fin M → Finset α) (hinc_sub : ∀ e, inc e ⊆ X)
    (hinc_card : ∀ e, (inc e).card = k) (w : Fin M → ℝ) (hw0 : ∀ e, 0 ≤ w e)
    {ε_d δ γ N_S : ℝ} (hεd0 : 0 < ε_d) (hεd_le : ε_d ≤ 1 / 4)
    (hδ0 : 0 < δ) (hδk : 10 * (k : ℝ) * δ ≤ 1) (hγ0 : 0 < γ) (hNS : 1 ≤ N_S)
    (hdeg : ∀ x ∈ X, 1 - ε_d ≤ ∑ e ∈ Finset.univ.filter (fun e ↦ x ∈ inc e), w e ∧
      ∑ e ∈ Finset.univ.filter (fun e ↦ x ∈ inc e), w e ≤ 1 + ε_d)
    (hcodeg : ∀ x ∈ X, ∀ y ∈ X, x ≠ y →
      ∑ e ∈ Finset.univ.filter (fun e ↦ x ∈ inc e ∧ y ∈ inc e), w e ≤ γ)
    (S : Finset α) (hSX : S ⊆ X) (hS_card : (S.card : ℝ) ≤ N_S)
    (hS_inter : ∀ e, (inc e ∩ S).card ≤ 1) :
    let q : Fin M → ℝ := fun e ↦ δ * w e
    let bw : ∀ _ : Fin M, Bool → ℝ := fun e ↦ bernoulliBoolWeight (q e)
    let waste (ω : Fin M → Bool) (x : α) : Prop :=
      ∃ e : Fin M, ω e = true ∧ x ∈ inc e ∧
        ∃ f : Fin M, f ≠ e ∧ ω f = true ∧ ¬ Disjoint (inc e) (inc f)
    ∑ ω ∈ Finset.univ.filter (fun ω ↦
        18 * (k : ℝ) * δ ^ 2 * N_S < ((S.filter (waste ω)).card : ℝ)),
        prodDistWeight bw ω ≤
      4 * Real.exp (-(k : ℝ) * δ * N_S / (18 * (2 + (k : ℝ) * N_S * γ))) +
        2 * Real.exp (-(k : ℝ) * δ ^ 2 * N_S / 2) := by
  classical
  intro q bw waste
  have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hq0 : ∀ e, 0 ≤ q e := fun e ↦ mul_nonneg hδ0.le (hw0 e)
  have hq1 : ∀ e, q e ≤ 1 := fun e ↦
    (nibble_prob_le_half hk X inc hinc_sub hinc_card w hw0 hεd_le hδ0 hδk hdeg e).trans
      (by norm_num)
  let Wfwd (inc' : Fin M → Finset α) (ω : Fin M → Bool) : ℝ :=
    ∑ j : Fin M, if ω j = true ∧ (inc' j ∩ S).Nonempty ∧
      (∃ i : Fin M, i < j ∧ ω i = true ∧ ¬ Disjoint (inc' i) (inc' j)) then (1 : ℝ) else 0
  have hcard_le : ∀ ω : Fin M → Bool,
      ((S.filter (waste ω)).card : ℝ) ≤
        Wfwd inc ω + Wfwd (fun e ↦ inc (Fin.rev e)) (fun e ↦ ω (Fin.rev e)) := fun ω ↦ by
    let S1 := S.filter fun x ↦ ∃ j : Fin M, ω j = true ∧ x ∈ inc j ∧
      ∃ i : Fin M, i < j ∧ ω i = true ∧ ¬ Disjoint (inc i) (inc j)
    let S2 := S.filter fun x ↦ ∃ j : Fin M, ω j = true ∧ x ∈ inc j ∧
      ∃ i : Fin M, j < i ∧ ω i = true ∧ ¬ Disjoint (inc i) (inc j)
    have hsub : S.filter (waste ω) ⊆ S1 ∪ S2 := by
      intro x hx
      rcases Finset.mem_filter.mp hx with ⟨hxS, e, hωe, hxe, f, hfe, hωf, hnd⟩
      rcases lt_or_gt_of_ne hfe with hlt | hgt
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr
          ⟨hxS, e, hωe, hxe, f, hlt, hωf, fun hd ↦ hnd hd.symm⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr
          ⟨hxS, e, hωe, hxe, f, hgt, hωf, fun hd ↦ hnd hd.symm⟩)
    have hS1_le : (S1.card : ℝ) ≤ Wfwd inc ω := by
      let J1 := Finset.univ.filter fun j : Fin M ↦ ω j = true ∧ (inc j ∩ S).Nonempty ∧
        (∃ i : Fin M, i < j ∧ ω i = true ∧ ¬ Disjoint (inc i) (inc j))
      have hJ1_eq : Wfwd inc ω = (J1.card : ℝ) := by
        dsimp only [Wfwd, J1]
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      rw [hJ1_eq]
      suffices hnat : S1.card ≤ J1.card by exact_mod_cast hnat
      have hex : ∀ x : α, x ∈ S1 → ∃ j ∈ J1, x ∈ inc j := fun x hx ↦ by
        rcases Finset.mem_filter.mp hx with ⟨hxS, j, hωj, hxj, i, hij, hωi, hnd⟩
        exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hωj,
          ⟨x, Finset.mem_inter.mpr ⟨hxj, hxS⟩⟩, i, hij, hωi, hnd⟩, hxj⟩
      choose f hfJ hfx using hex
      by_cases hS1ne : S1.Nonempty
      · rcases hS1ne with ⟨x₀, hx₀⟩
        refine Finset.card_le_card_of_injOn
          (fun x ↦ if hx : x ∈ S1 then f x hx else f x₀ hx₀) ?_ ?_
        · intro x hx
          have hx' : x ∈ S1 := hx
          simp only [hx', dite_true]; exact hfJ x hx'
        · intro x₁ hx₁ x₂ hx₂ heq
          have hx₁' : x₁ ∈ S1 := hx₁
          have hx₂' : x₂ ∈ S1 := hx₂
          simp only [hx₁', hx₂', dite_true] at heq
          have h1 : x₁ ∈ inc (f x₁ hx₁') ∩ S :=
            Finset.mem_inter.mpr ⟨hfx x₁ hx₁', (Finset.mem_filter.mp hx₁').1⟩
          have h2 : x₂ ∈ inc (f x₁ hx₁') ∩ S :=
            Finset.mem_inter.mpr ⟨heq ▸ hfx x₂ hx₂', (Finset.mem_filter.mp hx₂').1⟩
          exact Finset.card_le_one.mp (hS_inter (f x₁ hx₁')) x₁ h1 x₂ h2
      · rw [Finset.not_nonempty_iff_eq_empty.mp hS1ne]; simp
    have hS2_le : (S2.card : ℝ) ≤ Wfwd (fun e ↦ inc (Fin.rev e)) (fun e ↦ ω (Fin.rev e)) := by
      let J2 := Finset.univ.filter fun j : Fin M ↦ ω (Fin.rev j) = true ∧
        (inc (Fin.rev j) ∩ S).Nonempty ∧
        (∃ i : Fin M, i < j ∧ ω (Fin.rev i) = true ∧
          ¬ Disjoint (inc (Fin.rev i)) (inc (Fin.rev j)))
      have hJ2_eq : Wfwd (fun e ↦ inc (Fin.rev e)) (fun e ↦ ω (Fin.rev e)) = (J2.card : ℝ) := by
        dsimp only [Wfwd, J2]
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      rw [hJ2_eq]
      suffices hnat : S2.card ≤ J2.card by exact_mod_cast hnat
      have hex : ∀ x : α, x ∈ S2 → ∃ j ∈ J2, x ∈ inc (Fin.rev j) := fun x hx ↦ by
        rcases Finset.mem_filter.mp hx with ⟨hxS, j, hωj, hxj, i, hji, hωi, hnd⟩
        refine ⟨Fin.rev j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hωj,
          ⟨x, Finset.mem_inter.mpr ⟨by simpa using hxj, hxS⟩⟩, Fin.rev i,
          Fin.rev_lt_rev.mpr hji, by simpa using hωi, by simpa using hnd⟩, by simpa using hxj⟩
      choose f hfJ hfx using hex
      by_cases hS2ne : S2.Nonempty
      · rcases hS2ne with ⟨x₀, hx₀⟩
        refine Finset.card_le_card_of_injOn
          (fun x ↦ if hx : x ∈ S2 then f x hx else f x₀ hx₀) ?_ ?_
        · intro x hx
          have hx' : x ∈ S2 := hx
          simp only [hx', dite_true]; exact hfJ x hx'
        · intro x₁ hx₁ x₂ hx₂ heq
          have hx₁' : x₁ ∈ S2 := hx₁
          have hx₂' : x₂ ∈ S2 := hx₂
          simp only [hx₁', hx₂', dite_true] at heq
          have h1 : x₁ ∈ inc (Fin.rev (f x₁ hx₁')) ∩ S :=
            Finset.mem_inter.mpr ⟨hfx x₁ hx₁', (Finset.mem_filter.mp hx₁').1⟩
          have h2 : x₂ ∈ inc (Fin.rev (f x₁ hx₁')) ∩ S :=
            Finset.mem_inter.mpr ⟨heq ▸ hfx x₂ hx₂', (Finset.mem_filter.mp hx₂').1⟩
          exact Finset.card_le_one.mp (hS_inter (Fin.rev (f x₁ hx₁'))) x₁ h1 x₂ h2
      · rw [Finset.not_nonempty_iff_eq_empty.mp hS2ne]; simp
    have hnat : (S.filter (waste ω)).card ≤ S1.card + S2.card :=
      (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have hR : ((S.filter (waste ω)).card : ℝ) ≤ (S1.card : ℝ) + (S2.card : ℝ) := by
      exact_mod_cast hnat
    linarith
  have h1 := nibble_fwd_waste_tail hk X inc hinc_sub hinc_card w hw0 hεd0 hεd_le hδ0 hδk hγ0 hNS
    hdeg hcodeg S hSX hS_card hS_inter
  have hdeg_rev : ∀ x ∈ X,
      1 - ε_d ≤ ∑ e ∈ Finset.univ.filter (fun e ↦ x ∈ inc (Fin.rev e)), w (Fin.rev e) ∧
      ∑ e ∈ Finset.univ.filter (fun e ↦ x ∈ inc (Fin.rev e)), w (Fin.rev e) ≤ 1 + ε_d := by
    intro x hx
    have hsum_eq : ∑ e ∈ Finset.univ.filter (fun e ↦ x ∈ inc (Fin.rev e)), w (Fin.rev e) =
        ∑ e ∈ Finset.univ.filter (fun e ↦ x ∈ inc e), w e := by
      rw [Finset.sum_filter, Finset.sum_filter]
      exact Fintype.sum_equiv Fin.revPerm _ _ fun _ ↦ rfl
    rw [hsum_eq]; exact hdeg x hx
  have hcodeg_rev : ∀ x ∈ X, ∀ y ∈ X, x ≠ y →
      ∑ e ∈ Finset.univ.filter (fun e ↦ x ∈ inc (Fin.rev e) ∧ y ∈ inc (Fin.rev e)),
        w (Fin.rev e) ≤ γ := by
    intro x hx y hy hxy
    have hsum_eq : ∑ e ∈ Finset.univ.filter (fun e ↦ x ∈ inc (Fin.rev e) ∧ y ∈ inc (Fin.rev e)),
          w (Fin.rev e) =
        ∑ e ∈ Finset.univ.filter (fun e ↦ x ∈ inc e ∧ y ∈ inc e), w e := by
      rw [Finset.sum_filter, Finset.sum_filter]
      exact Fintype.sum_equiv Fin.revPerm _ _ fun _ ↦ rfl
    rw [hsum_eq]; exact hcodeg x hx y hy hxy
  have h2 := nibble_fwd_waste_tail hk X (fun e ↦ inc (Fin.rev e)) (fun e ↦ hinc_sub (Fin.rev e))
    (fun e ↦ hinc_card (Fin.rev e)) (fun e ↦ w (Fin.rev e)) (fun e ↦ hw0 (Fin.rev e))
    hεd0 hεd_le hδ0 hδk hγ0 hNS hdeg_rev hcodeg_rev S hSX hS_card (fun e ↦ hS_inter (Fin.rev e))
  let revΩ : (Fin M → Bool) ≃ (Fin M → Bool) :=
    { toFun := fun ω e ↦ ω (Fin.rev e)
      invFun := fun ω e ↦ ω (Fin.rev e)
      left_inv := fun ω ↦ by funext e; simp
      right_inv := fun ω ↦ by funext e; simp }
  let E1 := Finset.univ.filter (fun ω : Fin M → Bool ↦ 9 * (k : ℝ) * δ ^ 2 * N_S < Wfwd inc ω)
  let E2 := Finset.univ.filter (fun ω : Fin M → Bool ↦
    9 * (k : ℝ) * δ ^ 2 * N_S < Wfwd (fun e ↦ inc (Fin.rev e)) (revΩ ω))
  have hE2_eq : ∑ ω ∈ E2, prodDistWeight bw ω =
      ∑ ω ∈ Finset.univ.filter (fun ω : Fin M → Bool ↦
        9 * (k : ℝ) * δ ^ 2 * N_S < Wfwd (fun e ↦ inc (Fin.rev e)) ω),
        prodDistWeight (fun e ↦ bernoulliBoolWeight (δ * w (Fin.rev e))) ω := by
    rw [Finset.sum_filter, Finset.sum_filter]
    refine Fintype.sum_equiv revΩ _ _ fun ω ↦ ?_
    have hwt : prodDistWeight bw ω =
        prodDistWeight (fun e ↦ bernoulliBoolWeight (δ * w (Fin.rev e))) (revΩ ω) := by
      simp only [prodDistWeight_def, bw, q, revΩ, Equiv.coe_fn_mk]
      exact (Fintype.prod_equiv Fin.revPerm _ _ fun _ ↦ rfl).symm
    simp only [hwt]
  have hsub : Finset.univ.filter (fun ω ↦
        18 * (k : ℝ) * δ ^ 2 * N_S < ((S.filter (waste ω)).card : ℝ)) ⊆ E1 ∪ E2 := by
    intro ω hω
    have hlt := (Finset.mem_filter.mp hω).2
    have hbd := hcard_le ω
    by_cases hA : 9 * (k : ℝ) * δ ^ 2 * N_S < Wfwd inc ω
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hA⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        dsimp only [revΩ, Equiv.coe_fn_mk]; linarith⟩)
  calc ∑ ω ∈ Finset.univ.filter (fun ω ↦
          18 * (k : ℝ) * δ ^ 2 * N_S < ((S.filter (waste ω)).card : ℝ)),
        prodDistWeight bw ω
      ≤ ∑ ω ∈ E1 ∪ E2, prodDistWeight bw ω :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun ω _ _ ↦
          prodDistWeight_nonneg (fun e b ↦ bernoulliBoolWeight_nonneg (hq0 e) (hq1 e) b) ω
    _ ≤ ∑ ω ∈ E1, prodDistWeight bw ω + ∑ ω ∈ E2, prodDistWeight bw ω :=
        sum_union_le_of_nonneg fun ω _ ↦
          prodDistWeight_nonneg (fun e b ↦ bernoulliBoolWeight_nonneg (hq0 e) (hq1 e) b) ω
    _ ≤ (2 * Real.exp (-(k : ℝ) * δ * N_S / (18 * (2 + (k : ℝ) * N_S * γ))) +
          Real.exp (-(k : ℝ) * δ ^ 2 * N_S / 2)) +
        (2 * Real.exp (-(k : ℝ) * δ * N_S / (18 * (2 + (k : ℝ) * N_S * γ))) +
          Real.exp (-(k : ℝ) * δ ^ 2 * N_S / 2)) :=
        add_le_add h1 (hE2_eq ▸ h2)
    _ = 4 * Real.exp (-(k : ℝ) * δ * N_S / (18 * (2 + (k : ℝ) * N_S * γ))) +
        2 * Real.exp (-(k : ℝ) * δ ^ 2 * N_S / 2) := by ring


end

end SimpleGraph
