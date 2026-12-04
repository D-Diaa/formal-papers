module

public import PaperLib.Combinatorics.Hypergraph.EdgeColoring

import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Near-Perfect Matchings in Nearly-Regular Uniform Hypergraphs (Frankl–Rödl)

This module proves the **Frankl–Rödl / Pippenger–Spencer near-perfect matching theorem** for
nearly-regular uniform hypergraphs with small pair codegrees on `TauCeti.UniformHypergraph`
(Frankl and Rödl 1985; Pippenger and Spencer 1989), using an elementary multi-round Rödl nibble on
finite product Bernoulli spaces combined with conditional second-moment (Chebyshev) degree
concentration and vertex-marginal linearity of expectation.

## Main declarations

- `TauCeti.UniformHypergraph.exists_nearPerfectMatching_of_nearlyRegular`: for every uniformity
  `t : ℕ` and error parameter `μ > 0`, there exist `D₀ > 0` and `δ > 0` such that every finite
  `t`-uniform hypergraph with vertex degrees in `[(1 - δ) D, (1 + δ) D]` (`D ≥ D₀`) and
  distinct-pair codegrees at most `δ D` admits a matching covering all but at most `μ |V|`
  vertices.
- `TauCeti.UniformHypergraph.exists_matching_card_ge_of_nearlyRegular`: cardinality form yielding a
  matching `M` with `(1 - μ) |V| ≤ t #M`.
- `TauCeti.UniformHypergraph.exists_nearPerfectMatching_of_regular_isLinear`: specialization to
  `d`-regular linear `t`-uniform hypergraphs of sufficiently large degree `d ≥ d₀`.
- `TauCeti.UniformHypergraph.exists_nearlyRegular_matching_witness`: concrete non-vacuity witness
  constructing, for every `t ≥ 2` and `μ ∈ (0, 1)`, a nonempty finite `t`-uniform hypergraph
  satisfying all hypotheses of the Frankl–Rödl theorem whose yielded matching is nonempty.
-/

@[expose] public section

open Finset

namespace TauCeti.UniformHypergraph

/-! ### 1. Classical Indicators, Analytic Bounds, and Finset Helpers -/

section AnalyticAndFinsetHelpers

private noncomputable def propInd (P : Prop) : ℝ := @ite ℝ P (Classical.propDecidable P) 1 0

private lemma propInd_pos {P : Prop} (h : P) : propInd P = 1 := by
  dsimp only [propInd]; cases Classical.propDecidable P with
  | isFalse h' => exact (h' h).elim | isTrue _ => rfl
private lemma propInd_neg {P : Prop} (h : ¬ P) : propInd P = 0 := by
  dsimp only [propInd]; cases Classical.propDecidable P with
  | isFalse _ => rfl | isTrue h' => exact (h h').elim
private lemma propInd_nonneg (P : Prop) : 0 ≤ propInd P := by
  by_cases h : P <;> simp [propInd_pos, propInd_neg, h]
private lemma propInd_le_one (P : Prop) : propInd P ≤ 1 := by
  by_cases h : P <;> simp [propInd_pos, propInd_neg, h]
private lemma propInd_mono {P Q : Prop} (h : P → Q) : propInd P ≤ propInd Q := by
  by_cases hp : P
  · rw [propInd_pos hp, propInd_pos (h hp)]
  · rw [propInd_neg hp]; exact propInd_nonneg Q
private lemma propInd_and (P Q : Prop) : propInd (P ∧ Q) = propInd P * propInd Q := by
  by_cases hp : P <;> by_cases hq : Q <;> simp [propInd_pos, propInd_neg, hp, hq]
private lemma propInd_or_le (P Q : Prop) : propInd (P ∨ Q) ≤ propInd P + propInd Q := by
  by_cases hp : P <;> by_cases hq : Q <;> simp [propInd_pos, propInd_neg, hp, hq]
private lemma propInd_add_not (P : Prop) : propInd P + propInd (¬ P) = 1 := by
  by_cases hp : P <;> simp [propInd_pos, propInd_neg, hp]

private lemma card_filter_eq_sum_propInd {α : Type*} (s : Finset α) (P : α → Prop)
    [DecidablePred P] : (#(s.filter P) : ℝ) = ∑ x ∈ s, propInd (P x) := by
  rw [Finset.card_eq_sum_ones, Finset.sum_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  by_cases hx : P x
  · rw [ite_eq_left_iff.mpr fun h' ↦ (h' hx).elim, Nat.cast_one, propInd_pos hx]
  · rw [ite_eq_right_iff.mpr fun h' ↦ (hx h').elim, Nat.cast_zero, propInd_neg hx]

private lemma bernoulli_pow_ge {q : ℝ} (hq1 : q ≤ 1) (n : ℕ) :
    1 - (n : ℝ) * q ≤ (1 - q) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Nat.cast_add, Nat.cast_one]
    have hmul := mul_le_mul_of_nonneg_right ih (show 0 ≤ 1 - q by linarith)
    nlinarith [mul_nonneg (Nat.cast_nonneg n) (sq_nonneg q)]

private lemma exp_le_one_add_two_mul {u : ℝ} (hu0 : 0 ≤ u) (hu_half : u ≤ 1 / 2) :
    Real.exp u ≤ 1 + 2 * u := by
  have h1 : 1 ≤ Real.exp (-u) * (1 + 2 * u) :=
    (show 1 ≤ (1 - u) * (1 + 2 * u) by nlinarith).trans
      (mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (-u)]) (by linarith))
  calc Real.exp u ≤ Real.exp u * (Real.exp (-u) * (1 + 2 * u)) :=
        (mul_one _).symm.trans_le (mul_le_mul_of_nonneg_left h1 (Real.exp_nonneg u))
    _ = (Real.exp u * Real.exp (-u)) * (1 + 2 * u) := by ring
    _ = 1 + 2 * u := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]

private lemma one_sub_pow_bounds {q : ℝ} (hq_half : q ≤ 1 / 2) (m : ℕ) :
    Real.exp (-((m : ℝ) * q) - 2 * q * ((m : ℝ) * q)) ≤ (1 - q) ^ m ∧
      (1 - q) ^ m ≤ Real.exp (-((m : ℝ) * q)) := by
  have hexp_lo : Real.exp (-q - 2 * q ^ 2) ≤ 1 - q := by
    have h1 : 1 ≤ (1 - q) * Real.exp (q + 2 * q ^ 2) :=
      (show 1 ≤ (1 - q) * (1 + q + 2 * q ^ 2) by nlinarith).trans
        (mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (q + 2 * q ^ 2)])
          (by linarith))
    calc Real.exp (-q - 2 * q ^ 2)
        ≤ Real.exp (-q - 2 * q ^ 2) * ((1 - q) * Real.exp (q + 2 * q ^ 2)) :=
          (mul_one _).symm.trans_le (mul_le_mul_of_nonneg_left h1 (Real.exp_nonneg _))
      _ = (1 - q) * (Real.exp (-q - 2 * q ^ 2) * Real.exp (q + 2 * q ^ 2)) := by ring
      _ = 1 - q := by
        rw [← Real.exp_add, show (-q - 2 * q ^ 2) + (q + 2 * q ^ 2) = 0 by ring,
          Real.exp_zero, mul_one]
  refine ⟨?_, ?_⟩
  · calc Real.exp (-((m : ℝ) * q) - 2 * q * ((m : ℝ) * q))
        = Real.exp (-q - 2 * q ^ 2) ^ m := by rw [← Real.exp_nat_mul]; congr 1; ring
      _ ≤ (1 - q) ^ m := pow_le_pow_left₀ (Real.exp_nonneg _) hexp_lo m
  · calc (1 - q) ^ m ≤ Real.exp (-q) ^ m :=
          pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp (-q)]) m
      _ = Real.exp (-((m : ℝ) * q)) := by rw [← Real.exp_nat_mul]; congr 1; ring

private lemma sum_card_le_card_biUnion_add_pairs {α β : Type*} [DecidableEq α] [DecidableEq β]
    (S : Finset α) (A : α → Finset β) :
    ∑ y ∈ S, #(A y) ≤ #(S.biUnion A) + ∑ y₁ ∈ S, ∑ y₂ ∈ S.erase y₁, #(A y₁ ∩ A y₂) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha, Finset.sum_insert ha, Finset.erase_insert ha]
    have hunion := Finset.card_union_add_card_inter (A a) (S.biUnion A)
    have hinter : #(A a ∩ S.biUnion A) ≤ ∑ y ∈ S, #(A a ∩ A y) := by
      rw [Finset.inter_biUnion]; exact Finset.card_biUnion_le
    have hsub : ∑ y₁ ∈ S, ∑ y₂ ∈ S.erase y₁, #(A y₁ ∩ A y₂) ≤
        ∑ y₁ ∈ S, ∑ y₂ ∈ (insert a S).erase y₁, #(A y₁ ∩ A y₂) :=
      Finset.sum_le_sum fun y₁ _ ↦ Finset.sum_le_sum_of_subset
        (Finset.erase_subset_erase y₁ (Finset.subset_insert a S))
    omega

private lemma survMean_real_bounds {tr α η E_max D D_cur D_next K₁ ε_cur δ θ cC cB sC sB : ℝ}
    (ht2 : 2 ≤ tr) (hα0 : 0 ≤ α) (hα_le : α ≤ tr * η) (hη0 : 0 < η) (hηt : 10 * tr * η ≤ 1)
    (hE1 : 1 ≤ E_max) (hD : 0 < D) (hDcur4 : 4 ≤ D_cur) (hD_le_cur : D ≤ E_max * D_cur)
    (hD_le_next : D ≤ E_max * D_next) (hexp_eq : D_next = D_cur * Real.exp (-α))
    (hK_eq : K₁ = 3 * tr ^ 2 * E_max) (hε0 : 0 < ε_cur) (hε_qtr : ε_cur ≤ 1 / 4)
    (hδ0 : 0 < δ) (hθ0 : 0 < θ) (hcB0 : 0 ≤ cB) (hcB_hi : cB ≤ 2 * tr * D * θ)
    (hc_lo : (1 - ε_cur) * D_cur ≤ cC + cB) (hc_hi : cC + cB ≤ (1 + ε_cur) * D_cur)
    (hsB_lo : 0 ≤ sB) (hsB_hi : sB ≤ cB)
    (hsC_lo : cC * (Real.exp (-α) * (1 - (α * ε_cur + 2 * (η / D_cur)))) ≤ sC)
    (hsC_hi : sC ≤ cC * (Real.exp (-α) * (1 + 2 * (α * ε_cur + tr ^ 2 * η * E_max * δ)))) :
    |sC + sB - D_next| ≤ ((1 + 3 * tr * η) * ε_cur + K₁ * (δ + 1 / D + θ)) * D_next := by
  have hDcur_pos : 0 < D_cur := by linarith
  have hDnext_pos : 0 < D_next := hexp_eq ▸ mul_pos hDcur_pos (Real.exp_pos _)
  have hη1 : η ≤ 1 := by nlinarith only [ht2, hηt]
  have h2t_le_3t2 : 2 * tr ≤ 3 * tr ^ 2 := by nlinarith only [ht2]
  have hClean_hi : cC ≤ (1 + ε_cur) * D_cur := by linarith only [hc_hi, hcB0]
  have hClean_lo : (1 - ε_cur) * D_cur - 2 * tr * D * θ ≤ cC := by linarith only [hc_lo, hcB_hi]
  have hKE : 2 * tr * E_max ≤ K₁ := by
    rw [hK_eq]; exact mul_le_mul_of_nonneg_right h2t_le_3t2 (by positivity)
  have hsB_next : sB ≤ 2 * tr * E_max * θ * D_next :=
    ((show sB ≤ (2 * tr * θ) * D by linarith only [hsB_hi, hcB_hi]).trans
      (mul_le_mul_of_nonneg_left hD_le_next (by positivity))).trans_eq (by ring)
  rw [abs_le]; refine ⟨?_, ?_⟩
  · let u_lo := α * ε_cur + 2 * (η / D_cur); have hu_lo0 : 0 ≤ u_lo := by positivity
    have hq_small : η / D_cur ≤ 1 / 4 := by rw [div_le_iff₀ hDcur_pos]; linarith only [hη1, hDcur4]
    have hu_lo1 : u_lo ≤ 1 := by
      have := mul_le_mul hα_le hε_qtr hε0.le (mul_nonneg (by linarith) hη0.le)
      dsimp only [u_lo]; linarith only [this, hηt, hq_small]
    have hhexp1 : Real.exp (-α) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith only [hα0])
    have hq_invD : 2 * (η / D_cur) ≤ K₁ * (1 / D) := by
      have hq_le : η / D_cur ≤ E_max / D := (div_le_div_iff₀ hDcur_pos hD).mpr
        ((mul_le_mul hη1 hD_le_cur hD.le zero_le_one).trans_eq (one_mul _))
      have h2leK : 2 * E_max ≤ K₁ := by
        rw [hK_eq]; exact mul_le_mul_of_nonneg_right (by nlinarith only [ht2]) (by positivity)
      exact (show 2 * (η / D_cur) ≤ (2 * E_max) * (1 / D) by
        linarith [show 2 * (E_max / D) = (2 * E_max) * (1 / D) by ring]).trans
        (mul_le_mul_of_nonneg_right h2leK (by positivity))
    have hsub : (1 - ε_cur) * D_cur * (1 - u_lo) - 2 * tr * D * θ ≤ cC * (1 - u_lo) := by
      nlinarith only [hClean_lo, hu_lo0, hu_lo1, show 0 ≤ 2 * tr * D * θ by positivity]
    have h1 : ((1 - ε_cur) * D_cur * (1 - u_lo) - 2 * tr * D * θ) * Real.exp (-α) ≤ sC :=
      ((mul_le_mul_of_nonneg_right hsub (Real.exp_nonneg _)).trans_eq (by ring)).trans hsC_lo
    have h2 : 2 * tr * D * θ * Real.exp (-α) ≤ K₁ * θ * D_next := by
      calc 2 * tr * D * θ * Real.exp (-α)
          ≤ 2 * tr * D * θ * 1 := mul_le_mul_of_nonneg_left hhexp1 (by positivity)
        _ ≤ (2 * tr * θ) * (E_max * D_next) := by
            rw [mul_one, show 2 * tr * D * θ = (2 * tr * θ) * D by ring]
            exact mul_le_mul_of_nonneg_left hD_le_next (by positivity)
        _ ≤ K₁ * θ * D_next := by
            rw [show (2 * tr * θ) * (E_max * D_next) = (2 * tr * E_max) * (θ * D_next) by ring,
              mul_assoc K₁]
            exact mul_le_mul_of_nonneg_right hKE (by positivity)
    have h3 : u_lo ≤ 3 * tr * η * ε_cur + K₁ * (1 / D) := by
      have ha1 := mul_le_mul_of_nonneg_right hα_le hε0.le
      have hnn : 0 ≤ tr * η * ε_cur := by positivity
      dsimp only [u_lo]; linarith only [ha1, hnn, hq_invD]
    have hKδ0 : 0 ≤ K₁ * δ * D_next := by rw [hK_eq]; positivity
    have hp1 : 1 - ε_cur - u_lo ≤ (1 - ε_cur) * (1 - u_lo) := by nlinarith only [hε0, hu_lo0]
    have hmain : D_next - ((1 + 3 * tr * η) * ε_cur + K₁ * (δ + 1 / D + θ)) * D_next ≤
        ((1 - ε_cur) * D_cur * (1 - u_lo) - 2 * tr * D * θ) * Real.exp (-α) := by
      calc D_next - ((1 + 3 * tr * η) * ε_cur + K₁ * (δ + 1 / D + θ)) * D_next
          ≤ (1 - ε_cur) * (1 - u_lo) * D_next - 2 * tr * D * θ * Real.exp (-α) := by
            linarith only [mul_le_mul_of_nonneg_right hp1 hDnext_pos.le,
              mul_le_mul_of_nonneg_right h3 hDnext_pos.le, h2, hKδ0]
        _ = ((1 - ε_cur) * D_cur * (1 - u_lo) - 2 * tr * D * θ) * Real.exp (-α) := by
            rw [hexp_eq]; ring
    linarith only [hmain, h1, hsB_lo]
  · let u_hi := α * ε_cur + tr ^ 2 * η * E_max * δ
    have hu_hi0 : 0 ≤ u_hi := by positivity
    have hsC_next : sC ≤ ((1 + ε_cur) * (1 + 2 * u_hi)) * D_next := by
      calc sC ≤ ((1 + ε_cur) * D_cur) * (Real.exp (-α) * (1 + 2 * u_hi)) :=
            hsC_hi.trans (mul_le_mul_of_nonneg_right hClean_hi (by positivity))
        _ = ((1 + ε_cur) * (1 + 2 * u_hi)) * D_next := by rw [hexp_eq]; ring
    have h3uhi : 3 * u_hi ≤ 3 * tr * η * ε_cur + K₁ * δ := by
      have ha1 := mul_le_mul_of_nonneg_right hα_le hε0.le
      have ha2 : tr ^ 2 * η * E_max * δ ≤ tr ^ 2 * 1 * E_max * δ := by
        linarith only [mul_le_mul_of_nonneg_right hη1 (show 0 ≤ tr ^ 2 * E_max * δ by positivity)]
      dsimp only [u_hi]; rw [hK_eq]; linarith only [ha1, ha2]
    have hprod_hi : (1 + ε_cur) * (1 + 2 * u_hi) ≤ 1 + ε_cur + 3 * u_hi := by
      nlinarith only [hε_qtr, hu_hi0]
    have h2t_K : 2 * tr * E_max * θ ≤ K₁ * θ := mul_le_mul_of_nonneg_right hKE hθ0.le
    have hKD0 : 0 ≤ K₁ * (1 / D) * D_next := by rw [hK_eq]; positivity
    linarith only [hsC_next, hsB_next, mul_le_mul_of_nonneg_right hprod_hi hDnext_pos.le,
      mul_le_mul_of_nonneg_right h3uhi hDnext_pos.le,
      mul_le_mul_of_nonneg_right h2t_K hDnext_pos.le, hKD0]

end AnalyticAndFinsetHelpers

/-! ### 2. Finite Product Bernoulli Expectation -/

section FiniteBernoulliSpace

universe u

private def bernoulliVal (q : ℝ) (b : Bool) : ℝ := if b then q else 1 - q
private lemma bernoulliVal_nonneg {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (b : Bool) :
    0 ≤ bernoulliVal q b := by
  cases b
  · change 0 ≤ 1 - q; linarith
  · change 0 ≤ q; exact hq0
private lemma sum_bernoulliVal (q : ℝ) : ∑ b : Bool, bernoulliVal q b = 1 := by simp [bernoulliVal]
private def roundWeight {ι : Type u} [Fintype ι] (q : ℝ) (σ : ι → Bool) : ℝ :=
  ∏ i : ι, bernoulliVal q (σ i)
private lemma roundWeight_nonneg {ι : Type u} [Fintype ι] {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (σ : ι → Bool) : 0 ≤ roundWeight q σ :=
  Finset.prod_nonneg fun i _ ↦ bernoulliVal_nonneg hq0 hq1 (σ i)
private noncomputable def roundExpect {ι : Type u} [Fintype ι] (q : ℝ) (f : (ι → Bool) → ℝ) : ℝ :=
  by classical exact ∑ σ : ι → Bool, roundWeight q σ * f σ

private lemma roundExpect_fixed {ι : Type u} [Fintype ι] (q : ℝ)
    (A : Finset ι) (target : ι → Bool) :
    roundExpect q (fun σ ↦ propInd (∀ i ∈ A, σ i = target i)) =
      ∏ i ∈ A, bernoulliVal q (target i) := by
  classical
  dsimp only [roundExpect]
  let g (i : ι) (b : Bool) : ℝ :=
    if i ∈ A then (if b = target i then bernoulliVal q (target i) else 0) else bernoulliVal q b
  have hterm : ∀ σ : ι → Bool,
      roundWeight q σ * propInd (∀ i ∈ A, σ i = target i) = ∏ i : ι, g i (σ i) := fun σ ↦ by
    by_cases hall : ∀ i ∈ A, σ i = target i
    · rw [propInd_pos hall, mul_one]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      dsimp only [g]; by_cases hiA : i ∈ A <;> simp [hiA, hall]
    · rw [propInd_neg hall, mul_zero]; push Not at hall
      rcases hall with ⟨i₀, hi₀, hne⟩
      exact (Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [g, hi₀, hne])).symm
  simp_rw [hterm]; rw [(Fintype.prod_sum g).symm]
  have hval : ∀ i : ι, ∑ b : Bool, g i b = if i ∈ A then bernoulliVal q (target i) else 1 :=
    fun i ↦ by
      by_cases hiA : i ∈ A
      · cases ht : target i <;> simp [g, hiA, ht]
      · simpa [g, hiA] using sum_bernoulliVal q
  simp_rw [hval, Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.filter_mem_eq_inter,
    Finset.univ_inter]

private lemma roundExpect_one {ι : Type u} [Fintype ι] (q : ℝ) :
    roundExpect (ι := ι) q (fun _ ↦ 1) = 1 := by
  have h := roundExpect_fixed q (∅ : Finset ι) (fun _ ↦ false)
  have htr : ∀ σ : ι → Bool, propInd (∀ i ∈ (∅ : Finset ι), σ i = false) = 1 :=
    fun _ ↦ propInd_pos (by simp)
  simpa only [htr, Finset.prod_empty] using h
private lemma roundExpect_const {ι : Type u} [Fintype ι] (q c : ℝ) :
    roundExpect (ι := ι) q (fun _ ↦ c) = c := by
  classical have h1 := roundExpect_one (ι := ι) q
  dsimp only [roundExpect] at h1 ⊢; simp_rw [mul_one] at h1; rw [← Finset.sum_mul, h1, one_mul]
private lemma roundExpect_add {ι : Type u} [Fintype ι] (q : ℝ) (f g : (ι → Bool) → ℝ) :
    roundExpect q (fun σ ↦ f σ + g σ) = roundExpect q f + roundExpect q g := by
  classical dsimp only [roundExpect]; simp_rw [mul_add, Finset.sum_add_distrib]
private lemma roundExpect_const_mul {ι : Type u} [Fintype ι] (q c : ℝ) (f : (ι → Bool) → ℝ) :
    roundExpect q (fun σ ↦ c * f σ) = c * roundExpect q f := by
  classical dsimp only [roundExpect]; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
  ring
private lemma roundExpect_sum {ι : Type u} {α : Type*} [Fintype ι] (q : ℝ) (s : Finset α)
    (f : α → (ι → Bool) → ℝ) :
    roundExpect q (fun σ ↦ ∑ x ∈ s, f x σ) = ∑ x ∈ s, roundExpect q (f x) := by
  classical induction s using Finset.induction_on with
  | empty => simpa using roundExpect_const (ι := ι) q 0
  | @insert a s ha ih => simp_rw [Finset.sum_insert ha]; rw [roundExpect_add, ih]
private lemma roundExpect_mono {ι : Type u} [Fintype ι] {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    {f g : (ι → Bool) → ℝ} (hle : ∀ σ, f σ ≤ g σ) : roundExpect q f ≤ roundExpect q g := by
  classical dsimp only [roundExpect]
  exact Finset.sum_le_sum fun σ _ ↦ mul_le_mul_of_nonneg_left (hle σ) (roundWeight_nonneg hq0 hq1 σ)
private lemma roundExpect_all_false {ι : Type u} [Fintype ι] (q : ℝ) (A : Finset ι) :
    roundExpect q (fun σ ↦ propInd (∀ i ∈ A, σ i = false)) = (1 - q) ^ #A := by
  rw [roundExpect_fixed q A (fun _ ↦ false)]; simp [bernoulliVal]
private lemma roundExpect_two_true {ι : Type u} [Fintype ι] (q : ℝ) {i j : ι} (hij : i ≠ j) :
    roundExpect q (fun σ ↦ propInd (σ i = true ∧ σ j = true)) = q ^ 2 := by
  classical
  have hiff : ∀ σ : ι → Bool,
      propInd (σ i = true ∧ σ j = true) = propInd (∀ k ∈ ({i, j} : Finset ι), σ k = true) :=
    fun σ ↦ congrArg propInd (propext (by simp))
  simp_rw [hiff]; rw [roundExpect_fixed q ({i, j} : Finset ι) (fun _ ↦ true), Finset.prod_pair hij]
  change q * q = q ^ 2; ring

private lemma exists_of_roundExpect_le {ι : Type u} [Fintype ι] {q : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (g : (ι → Bool) → ℝ) {B : ℝ} (hsum : roundExpect q g ≤ B) :
    ∃ σ : ι → Bool, g σ ≤ B := by
  classical
  by_contra! hlt
  have h1 := roundExpect_one (ι := ι) q
  dsimp only [roundExpect] at h1 hsum; simp_rw [mul_one] at h1
  have hex_pos : ∃ σ₀ ∈ (Finset.univ : Finset (ι → Bool)), 0 < roundWeight q σ₀ := by
    by_contra! hnonpos
    have h0 : ∑ σ : ι → Bool, roundWeight q σ = 0 := Finset.sum_eq_zero fun σ _ ↦
      le_antisymm (hnonpos σ (Finset.mem_univ σ)) (roundWeight_nonneg hq0 hq1 σ)
    linarith
  rcases hex_pos with ⟨σ₀, hσ₀, hpos⟩
  have hstrict : B * 1 < ∑ σ : ι → Bool, roundWeight q σ * g σ := by
    rw [← h1, Finset.mul_sum]
    exact Finset.sum_lt_sum
      (fun σ _ ↦ by
        rw [mul_comm B]; exact mul_le_mul_of_nonneg_left (hlt σ).le (roundWeight_nonneg hq0 hq1 σ))
      ⟨σ₀, hσ₀, by rw [mul_comm B]; exact mul_lt_mul_of_pos_left (hlt σ₀) hpos⟩
  linarith

private def NibbleSpace (ι : Type u) : ℕ → Type u
  | 0 => PUnit.{u + 1} | r + 1 => NibbleSpace ι r × (ι → Bool)
private noncomputable def nibbleExpect {ι : Type u} [Fintype ι] (q_seq : ℕ → ℝ) :
    (r : ℕ) → (NibbleSpace ι r → ℝ) → ℝ
  | 0, F => F PUnit.unit
  | r + 1, F => nibbleExpect q_seq r fun ω ↦ roundExpect (q_seq r) (fun σ ↦ F (ω, σ))
private lemma nibbleExpect_const {ι : Type u} [Fintype ι] (q_seq : ℕ → ℝ)
    (c : ℝ) : ∀ r : ℕ, nibbleExpect (ι := ι) q_seq r (fun _ ↦ c) = c
  | 0 => rfl
  | r + 1 => by
    dsimp only [nibbleExpect]; simp_rw [roundExpect_const]; exact nibbleExpect_const q_seq c r
private lemma nibbleExpect_add {ι : Type u} [Fintype ι] (q_seq : ℕ → ℝ) :
    ∀ (r : ℕ) (F G : NibbleSpace ι r → ℝ),
      nibbleExpect q_seq r (fun ω ↦ F ω + G ω) = nibbleExpect q_seq r F + nibbleExpect q_seq r G
  | 0, _, _ => rfl
  | r + 1, _, _ => by
    dsimp only [nibbleExpect]; simp_rw [roundExpect_add]; exact nibbleExpect_add q_seq r _ _
private lemma nibbleExpect_const_mul {ι : Type u} [Fintype ι] (q_seq : ℕ → ℝ)
    (c : ℝ) : ∀ (r : ℕ) (F : NibbleSpace ι r → ℝ),
      nibbleExpect q_seq r (fun ω ↦ c * F ω) = c * nibbleExpect q_seq r F
  | 0, _ => rfl
  | r + 1, _ => by
    dsimp only [nibbleExpect]; simp_rw [roundExpect_const_mul]
    exact nibbleExpect_const_mul q_seq c r _
private lemma nibbleExpect_sum {ι : Type u} {α : Type*} [Fintype ι]
    (q_seq : ℕ → ℝ) (r : ℕ) (s : Finset α) (F : α → NibbleSpace ι r → ℝ) :
    nibbleExpect q_seq r (fun ω ↦ ∑ x ∈ s, F x ω) = ∑ x ∈ s, nibbleExpect q_seq r (F x) := by
  classical induction s using Finset.induction_on with
  | empty => simpa using nibbleExpect_const (ι := ι) q_seq 0 r
  | @insert a s ha ih => simp_rw [Finset.sum_insert ha]; rw [nibbleExpect_add, ih]
private lemma nibbleExpect_mono {ι : Type u} [Fintype ι] {q_seq : ℕ → ℝ}
    (hq0 : ∀ r, 0 ≤ q_seq r) (hq1 : ∀ r, q_seq r ≤ 1) :
    ∀ (r : ℕ) {F G : NibbleSpace ι r → ℝ}, (∀ ω, F ω ≤ G ω) →
      nibbleExpect q_seq r F ≤ nibbleExpect q_seq r G
  | 0, _, _, hle => hle PUnit.unit
  | r + 1, _, _, hle =>
    nibbleExpect_mono hq0 hq1 r fun ω ↦ roundExpect_mono (hq0 r) (hq1 r) (fun σ ↦ hle (ω, σ))
private lemma nibbleExpect_markov {ι : Type u} [Fintype ι] {q_seq : ℕ → ℝ}
    (hq0 : ∀ r, 0 ≤ q_seq r) (hq1 : ∀ r, q_seq r ≤ 1) (r : ℕ)
    {F : NibbleSpace ι r → ℝ} (hF0 : ∀ ω, 0 ≤ F ω) {a : ℝ} (ha : 0 < a) :
    nibbleExpect q_seq r (fun ω ↦ propInd (a < F ω)) ≤ nibbleExpect q_seq r F / a := by
  rw [le_div_iff₀ ha, mul_comm, ← nibbleExpect_const_mul]
  refine nibbleExpect_mono hq0 hq1 r fun ω ↦ ?_
  by_cases hlt : a < F ω
  · rw [propInd_pos hlt]; linarith
  · rw [propInd_neg hlt, mul_zero]; exact hF0 ω

private lemma exists_of_nibbleExpect_le {ι : Type u} [Fintype ι]
    {q_seq : ℕ → ℝ} (hq0 : ∀ r, 0 ≤ q_seq r) (hq1 : ∀ r, q_seq r ≤ 1) :
    ∀ (r : ℕ) (G : NibbleSpace ι r → ℝ) {B : ℝ},
      nibbleExpect q_seq r G ≤ B → ∃ ω : NibbleSpace ι r, G ω ≤ B
  | 0, G, _, hle => ⟨PUnit.unit, hle⟩
  | r + 1, G, B, hle => by
    have hle' : nibbleExpect q_seq r (fun ω ↦ roundExpect (q_seq r) (fun σ ↦ G (ω, σ))) ≤ B := hle
    obtain ⟨ω₀, hω₀⟩ := exists_of_nibbleExpect_le hq0 hq1 r _ hle'
    obtain ⟨σ₀, hσ₀⟩ := exists_of_roundExpect_le (hq0 r) (hq1 r) (fun σ ↦ G (ω₀, σ)) hω₀
    exact ⟨(ω₀, σ₀), hσ₀⟩

end FiniteBernoulliSpace

/-! ### 3. Static Hypergraph Combinatorics and Mean Concentration -/

section StaticHypergraph

variable {t : ℕ} {V : Type*} [DecidableEq V]

private def actEdges (H : UniformHypergraph t V) (X : Finset V) : Finset (Finset V) :=
  H.edges.filter (· ⊆ X)
private def incAct (H : UniformHypergraph t V) (X : Finset V) (x : V) : Finset (Finset V) :=
  (actEdges H X).filter (x ∈ ·)
private def blockerSet (H : UniformHypergraph t V) (X : Finset V) (x : V) (e : Finset V) :
    Finset (Finset V) := (actEdges H X).filter fun f ↦ ¬ Disjoint (e.erase x) f
private noncomputable def survDeg (H : UniformHypergraph t V) (X : Finset V) (x : V)
    (σ : Finset V → Bool) : ℝ :=
  ∑ e ∈ incAct H X x, propInd (∀ f ∈ blockerSet H X x e, σ f = false)
private def survMean (H : UniformHypergraph t V) (X : Finset V) (x : V) (q : ℝ) : ℝ :=
  ∑ e ∈ incAct H X x, (1 - q) ^ #(blockerSet H X x e)
private def degGood (H : UniformHypergraph t V) (X : Finset V) (D_cur ε_cur : ℝ) (v : V) : Prop :=
  v ∈ X → |(#(incAct H X v) : ℝ) - D_cur| ≤ ε_cur * D_cur
private lemma degree_le_two_D {H : UniformHypergraph t V} {D δ : ℝ} (hD : 0 < D) (hδ1 : δ ≤ 1)
    (hdeg : ∀ v : V, (1 - δ) * D ≤ (H.degree v : ℝ) ∧ (H.degree v : ℝ) ≤ (1 + δ) * D)
    (v : V) : (H.degree v : ℝ) ≤ 2 * D := (hdeg v).2.trans (by nlinarith)

private lemma card_biUnion_incEdges_le {H : UniformHypergraph t V} {D δ : ℝ} (hD : 0 < D)
    (hδ1 : δ ≤ 1) (hdeg : ∀ v : V, (1 - δ) * D ≤ (H.degree v : ℝ) ∧ (H.degree v : ℝ) ≤ (1 + δ) * D)
    {e : Finset V} (he : e ∈ H.edges) : (#(e.biUnion H.incEdges) : ℝ) ≤ 2 * (t : ℝ) * D := by
  have hnat : #(e.biUnion H.incEdges) ≤ ∑ y ∈ e, H.degree y := by
    simpa only [← degree_def] using Finset.card_biUnion_le (s := e) (t := H.incEdges)
  have hle : (#(e.biUnion H.incEdges) : ℝ) ≤ ∑ y ∈ e, (H.degree y : ℝ) := by
    rw [← Nat.cast_sum]; exact_mod_cast hnat
  exact (hle.trans (Finset.sum_le_sum fun y _ ↦ degree_le_two_D hD hδ1 hdeg y)).trans_eq
    (by simp [H.edge_card e he]; ring)

private lemma degree_le_one_of_t_le_one (ht : t ≤ 1) (H : UniformHypergraph t V) (v : V) :
    H.degree v ≤ 1 := by
  rw [degree_def]; refine Finset.card_le_one.mpr fun e₁ he₁ e₂ he₂ ↦ ?_
  have h1 := mem_incEdges_iff.mp he₁; have h2 := mem_incEdges_iff.mp he₂
  have hc1 := H.edge_card e₁ h1.1; have hc2 := H.edge_card e₂ h2.1
  interval_cases t
  · rw [Finset.card_eq_zero.mp hc1, Finset.card_eq_zero.mp hc2]
  · obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hc1; obtain ⟨b, hb⟩ := Finset.card_eq_one.mp hc2
    have h1a : v ∈ ({a} : Finset V) := by rw [← ha]; exact h1.2
    have h2b : v ∈ ({b} : Finset V) := by rw [← hb]; exact h2.2
    rw [ha, hb, ← Finset.mem_singleton.mp h1a, ← Finset.mem_singleton.mp h2b]

private lemma codegree_pair_le_one_of_isLinear {H : UniformHypergraph t V} (hlin : H.IsLinear)
    {u v : V} (huv : u ≠ v) : H.codegree {u, v} ≤ 1 := by
  rw [codegree_def]; refine Finset.card_le_one.mpr fun e₁ he₁ e₂ he₂ ↦ by_contra fun hne ↦ ?_
  have hcard2 : 2 ≤ #(e₁ ∩ e₂) := by
    simpa [Finset.card_pair huv] using Finset.card_le_card
      (Finset.subset_inter (Finset.mem_filter.mp he₁).2 (Finset.mem_filter.mp he₂).2)
  have hle1 := isLinear_iff.mp hlin (Finset.mem_filter.mp he₁).1 (Finset.mem_filter.mp he₂).1 hne
  omega

private lemma blockerSet_eq_biUnion_incAct (H : UniformHypergraph t V) (X : Finset V) (x : V)
    (e : Finset V) : blockerSet H X x e = (e.erase x).biUnion (incAct H X) := by
  ext f; simp only [blockerSet, incAct, Finset.mem_filter, Finset.mem_biUnion,
    Finset.not_disjoint_iff]
  exact ⟨fun ⟨hfX, y, hye, hyf⟩ ↦ ⟨y, hye, hfX, hyf⟩, fun ⟨y, hye, hfX, hyf⟩ ↦ ⟨hfX, y, hye, hyf⟩⟩

private lemma sum_inter_blockerSet_le {H : UniformHypergraph t V} {D δ : ℝ}
    (hD : 0 < D) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hdeg : ∀ v : V, (1 - δ) * D ≤ (H.degree v : ℝ) ∧ (H.degree v : ℝ) ≤ (1 + δ) * D)
    (hcod : ∀ u v : V, u ≠ v → (H.codegree {u, v} : ℝ) ≤ δ * D)
    (X : Finset V) (x : V) :
    ∑ e₁ ∈ incAct H X x, ∑ e₂ ∈ incAct H X x,
      (#(blockerSet H X x e₁ ∩ blockerSet H X x e₂) : ℝ) ≤ 4 * (t : ℝ) ^ 2 * δ * D ^ 3 := by
  let E_x := incAct H X x
  let c (f : Finset V) : ℝ := (#(E_x.filter fun e ↦ ¬ Disjoint (e.erase x) f) : ℝ)
  have hswap : ∑ e₁ ∈ E_x, ∑ e₂ ∈ E_x, (#(blockerSet H X x e₁ ∩ blockerSet H X x e₂) : ℝ) =
      ∑ f ∈ actEdges H X, c f ^ 2 := by
    have hterm : ∀ (e₁ e₂ : Finset V),
        (#(blockerSet H X x e₁ ∩ blockerSet H X x e₂) : ℝ) =
        ∑ f ∈ actEdges H X, propInd (¬ Disjoint (e₁.erase x) f) *
          propInd (¬ Disjoint (e₂.erase x) f) := fun e₁ e₂ ↦ by
      have hfilter : blockerSet H X x e₁ ∩ blockerSet H X x e₂ =
          (actEdges H X).filter fun f ↦
            ¬ Disjoint (e₁.erase x) f ∧ ¬ Disjoint (e₂.erase x) f := by
        ext f; simp [blockerSet, and_assoc, and_left_comm]
      rw [hfilter, card_filter_eq_sum_propInd]; exact Finset.sum_congr rfl fun _ _ ↦ propInd_and _ _
    simp_rw [hterm]
    have hinner : ∀ e₁ : Finset V, (∑ e₂ ∈ E_x, ∑ f ∈ actEdges H X,
        propInd (¬ Disjoint (e₁.erase x) f) * propInd (¬ Disjoint (e₂.erase x) f)) =
      ∑ f ∈ actEdges H X, ∑ e₂ ∈ E_x,
        propInd (¬ Disjoint (e₁.erase x) f) * propInd (¬ Disjoint (e₂.erase x) f) :=
      fun _ ↦ Finset.sum_comm
    simp_rw [hinner]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun f _ ↦ ?_
    simp_rw [← Finset.mul_sum, ← Finset.sum_mul, ← sq, c, card_filter_eq_sum_propInd]
  have hc_max : ∀ f ∈ actEdges H X, c f ≤ (t : ℝ) * δ * D := fun f hf ↦ by
    have hfH : f ∈ H.edges := (Finset.mem_filter.mp hf).1
    have hsub : (E_x.filter fun e ↦ ¬ Disjoint (e.erase x) f) ⊆
        (f.erase x).biUnion fun y ↦ H.edges.filter ({x, y} ⊆ ·) := fun e he ↦ by
      rcases Finset.mem_filter.mp he with ⟨heEx, hnd⟩
      have heH : e ∈ H.edges := (Finset.mem_filter.mp (Finset.mem_filter.mp heEx).1).1
      rcases Finset.not_disjoint_iff.mp hnd with ⟨y, hye, hyf⟩
      refine Finset.mem_biUnion.mpr ⟨y, Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hye).1, hyf⟩,
        Finset.mem_filter.mpr ⟨heH, fun z hz ↦ ?_⟩⟩
      rcases Finset.mem_insert.mp hz with rfl | hzy
      · exact (Finset.mem_filter.mp heEx).2
      · exact Finset.mem_singleton.mp hzy ▸ (Finset.mem_erase.mp hye).2
    have hnat : #(E_x.filter fun e ↦ ¬ Disjoint (e.erase x) f) ≤
        ∑ y ∈ f.erase x, H.codegree {x, y} := by
      simpa only [← codegree_def] using (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    have hreal : c f ≤ ∑ y ∈ f.erase x, (H.codegree {x, y} : ℝ) := by
      dsimp only [c]; rw [← Nat.cast_sum]; exact_mod_cast hnat
    have hcard_er : (#(f.erase x) : ℝ) ≤ (t : ℝ) := by
      exact_mod_cast (Finset.card_erase_le (s := f) (a := x)).trans_eq (H.edge_card f hfH)
    have hsum_le := hreal.trans (Finset.sum_le_sum fun y hy ↦
      hcod x y (Finset.ne_of_mem_erase hy).symm)
    rw [Finset.sum_const, nsmul_eq_mul] at hsum_le
    nlinarith [mul_le_mul_of_nonneg_right hcard_er (show 0 ≤ δ * D by positivity)]
  have hc_sum : ∑ f ∈ actEdges H X, c f ≤ 4 * (t : ℝ) * D ^ 2 := by
    have hswap1 : ∑ f ∈ actEdges H X, c f = ∑ e ∈ E_x, (#(blockerSet H X x e) : ℝ) := by
      simp_rw [c, blockerSet, card_filter_eq_sum_propInd]; exact Finset.sum_comm
    have hEx_le : (#E_x : ℝ) ≤ 2 * D := by
      have hsub : E_x ⊆ H.incEdges x := fun e he ↦ mem_incEdges_iff.mpr
        ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp he).1).1, (Finset.mem_filter.mp he).2⟩
      exact (show (#E_x : ℝ) ≤ (H.degree x : ℝ) by
        rw [degree_def]; exact_mod_cast Finset.card_le_card hsub).trans
        (degree_le_two_D hD hδ1 hdeg x)
    rw [hswap1]
    have hb_sum : ∑ e ∈ E_x, (#(blockerSet H X x e) : ℝ) ≤ (#E_x : ℝ) * (2 * (t : ℝ) * D) := by
      refine (Finset.sum_le_sum fun e he ↦ ?_).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul])
      have heH : e ∈ H.edges := (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).1
      have hsub_b : blockerSet H X x e ⊆ e.biUnion H.incEdges := fun f hf ↦ by
        have hfH : f ∈ H.edges := (Finset.mem_filter.mp (Finset.mem_filter.mp hf).1).1
        rcases Finset.not_disjoint_iff.mp (Finset.mem_filter.mp hf).2 with ⟨y, hye, hyf⟩
        exact Finset.mem_biUnion.mpr
          ⟨y, Finset.mem_of_mem_erase hye, mem_incEdges_iff.mpr ⟨hfH, hyf⟩⟩
      exact (show (#(blockerSet H X x e) : ℝ) ≤ (#(e.biUnion H.incEdges) : ℝ) by
        exact_mod_cast Finset.card_le_card hsub_b).trans
        (card_biUnion_incEdges_le hD hδ1 hdeg heH)
    nlinarith [mul_le_mul_of_nonneg_right hEx_le (show 0 ≤ 2 * (t : ℝ) * D by positivity)]
  rw [hswap]
  have hsq_le : ∑ f ∈ actEdges H X, c f ^ 2 ≤ ((t : ℝ) * δ * D) * ∑ f ∈ actEdges H X, c f := by
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun f hf ↦ ?_
    rw [sq]; exact mul_le_mul_of_nonneg_right (hc_max f hf) (Nat.cast_nonneg _)
  nlinarith [mul_le_mul_of_nonneg_left hc_sum (show 0 ≤ (t : ℝ) * δ * D by positivity)]

private lemma clean_edge_surv_bounds {H : UniformHypergraph t V} (ht : 2 ≤ t)
    {D δ η E_max D_cur ε_cur : ℝ} (hD : 0 < D) (hδ0 : 0 < δ) (hη0 : 0 < η)
    (hηt : 10 * (t : ℝ) * η ≤ 1) (hE1 : 1 ≤ E_max) (hDcur4 : 4 ≤ D_cur) (hD_le : D ≤ E_max * D_cur)
    (hε0 : 0 < ε_cur) (hε_qtr : ε_cur ≤ 1 / 4) (hδ_prod : (t : ℝ) ^ 2 * η * E_max * δ ≤ 1 / 4)
    (hcod : ∀ u v : V, u ≠ v → (H.codegree {u, v} : ℝ) ≤ δ * D)
    {X : Finset V} {x : V} {e : Finset V} (he : e ∈ incAct H X x)
    (hclean : ∀ y ∈ e.erase x, degGood H X D_cur ε_cur y) :
    Real.exp (-(((t - 1 : ℕ) : ℝ) * η)) *
        (1 - (((t - 1 : ℕ) : ℝ) * η * ε_cur + 2 * (η / D_cur))) ≤
      (1 - η / D_cur) ^ #(blockerSet H X x e) ∧
    (1 - η / D_cur) ^ #(blockerSet H X x e) ≤
      Real.exp (-(((t - 1 : ℕ) : ℝ) * η)) *
        (1 + 2 * (((t - 1 : ℕ) : ℝ) * η * ε_cur + (t : ℝ) ^ 2 * η * E_max * δ)) := by
  have ht2 : (2 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
  have ht1_le : ((t - 1 : ℕ) : ℝ) ≤ (t : ℝ) := by exact_mod_cast Nat.sub_le t 1
  have hDcur_pos : 0 < D_cur := by linarith
  let α := ((t - 1 : ℕ) : ℝ) * η; let q := η / D_cur; have hq0 : 0 < q := div_pos hη0 hDcur_pos
  have hq_half : q ≤ 1 / 2 := by dsimp only [q]; rw [div_le_iff₀ hDcur_pos]; nlinarith
  have heH : e ∈ H.edges := (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).1
  have heX : e ⊆ X := (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).2
  have hcard_er : #(e.erase x) = t - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_filter.mp he).2, H.edge_card e heH]
  let m := #(blockerSet H X x e)
  have hm_hi : (m : ℝ) ≤ ((t - 1 : ℕ) : ℝ) * ((1 + ε_cur) * D_cur) := by
    have hnat : m ≤ ∑ y ∈ e.erase x, #(incAct H X y) := by
      dsimp only [m]; rw [blockerSet_eq_biUnion_incAct]; exact Finset.card_biUnion_le
    have hreal : (m : ℝ) ≤ ∑ y ∈ e.erase x, (#(incAct H X y) : ℝ) := by
      rw [← Nat.cast_sum]; exact_mod_cast hnat
    calc (m : ℝ)
        ≤ ∑ _y ∈ e.erase x, (1 + ε_cur) * D_cur := hreal.trans <| Finset.sum_le_sum fun y hy ↦ by
          linarith [(abs_le.mp (hclean y hy (heX (Finset.mem_of_mem_erase hy)))).2]
      _ = ((t - 1 : ℕ) : ℝ) * ((1 + ε_cur) * D_cur) := by simp [hcard_er]
  have hm_lo : ((t - 1 : ℕ) : ℝ) * ((1 - ε_cur) * D_cur) - (t : ℝ) ^ 2 * δ * D ≤ (m : ℝ) := by
    have hbonf : (∑ y ∈ e.erase x, (#(incAct H X y) : ℝ)) ≤
        (m : ℝ) + ∑ y₁ ∈ e.erase x, ∑ y₂ ∈ (e.erase x).erase y₁,
          (#(incAct H X y₁ ∩ incAct H X y₂) : ℝ) := by
      dsimp only [m]; rw [blockerSet_eq_biUnion_incAct]
      exact_mod_cast sum_card_le_card_biUnion_add_pairs (e.erase x) (incAct H X)
    have hsum1 : ((t - 1 : ℕ) : ℝ) * ((1 - ε_cur) * D_cur) ≤
        ∑ y ∈ e.erase x, (#(incAct H X y) : ℝ) := by
      calc ((t - 1 : ℕ) : ℝ) * ((1 - ε_cur) * D_cur)
          = ∑ _y ∈ e.erase x, (1 - ε_cur) * D_cur := by simp [hcard_er]
        _ ≤ ∑ y ∈ e.erase x, (#(incAct H X y) : ℝ) := Finset.sum_le_sum fun y hy ↦ by
            linarith [(abs_le.mp (hclean y hy (heX (Finset.mem_of_mem_erase hy)))).1]
    have hpairs : ∑ y₁ ∈ e.erase x, ∑ y₂ ∈ (e.erase x).erase y₁,
        (#(incAct H X y₁ ∩ incAct H X y₂) : ℝ) ≤ (t : ℝ) ^ 2 * δ * D := by
      have hcard_er_le : (#(e.erase x) : ℝ) ≤ (t : ℝ) := by rw [hcard_er]; exact ht1_le
      calc ∑ y₁ ∈ e.erase x, ∑ y₂ ∈ (e.erase x).erase y₁,
              (#(incAct H X y₁ ∩ incAct H X y₂) : ℝ)
          ≤ ∑ y₁ ∈ e.erase x, ∑ _y₂ ∈ (e.erase x).erase y₁, δ * D :=
            Finset.sum_le_sum fun y₁ _ ↦ Finset.sum_le_sum fun y₂ hy₂ ↦ by
              have hsub : incAct H X y₁ ∩ incAct H X y₂ ⊆ H.edges.filter ({y₁, y₂} ⊆ ·) :=
                fun f hf ↦ by
                  rcases Finset.mem_inter.mp hf with ⟨hf1, hf2⟩
                  refine Finset.mem_filter.mpr
                    ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hf1).1).1, fun z hz ↦ ?_⟩
                  rcases Finset.mem_insert.mp hz with rfl | hzy
                  · exact (Finset.mem_filter.mp hf1).2
                  · exact Finset.mem_singleton.mp hzy ▸ (Finset.mem_filter.mp hf2).2
              exact (show (#(incAct H X y₁ ∩ incAct H X y₂) : ℝ) ≤ (H.codegree {y₁, y₂} : ℝ) by
                rw [codegree_def]; exact_mod_cast Finset.card_le_card hsub).trans
                (hcod y₁ y₂ (Finset.ne_of_mem_erase hy₂).symm)
        _ ≤ ∑ _y₁ ∈ e.erase x, (t : ℝ) * (δ * D) := Finset.sum_le_sum fun y₁ _ ↦ by
            simp only [Finset.sum_const, nsmul_eq_mul]
            exact mul_le_mul_of_nonneg_right
              ((show (#((e.erase x).erase y₁) : ℝ) ≤ (#(e.erase x) : ℝ) by
                exact_mod_cast Finset.card_erase_le).trans hcard_er_le) (by positivity)
        _ ≤ (t : ℝ) ^ 2 * δ * D := by
            simp only [Finset.sum_const, nsmul_eq_mul]
            nlinarith [mul_le_mul_of_nonneg_right hcard_er_le (show 0 ≤ (t : ℝ) * (δ * D) by
              positivity)]
    linarith
  have hs_hi : (m : ℝ) * q ≤ α + α * ε_cur := by
    calc (m : ℝ) * q ≤ (((t - 1 : ℕ) : ℝ) * ((1 + ε_cur) * D_cur)) * (η / D_cur) :=
          mul_le_mul_of_nonneg_right hm_hi hq0.le
      _ = α + α * ε_cur := by dsimp only [α]; field_simp [hDcur_pos.ne']
  have hs_lo : α - α * ε_cur - (t : ℝ) ^ 2 * η * E_max * δ ≤ (m : ℝ) * q := by
    have hDq : D * q ≤ E_max * η := (mul_le_mul_of_nonneg_right hD_le hq0.le).trans_eq
      (by dsimp only [q]; field_simp [hDcur_pos.ne'])
    have hmul := mul_le_mul_of_nonneg_right hm_lo hq0.le
    rw [sub_mul, show (((t - 1 : ℕ) : ℝ) * ((1 - ε_cur) * D_cur)) * q = α - α * ε_cur by
      dsimp only [q, α]; field_simp [hDcur_pos.ne']] at hmul
    have h2 : ((t : ℝ) ^ 2 * δ * D) * q ≤ (t : ℝ) ^ 2 * η * E_max * δ := by
      rw [show ((t : ℝ) ^ 2 * δ * D) * q = ((t : ℝ) ^ 2 * δ) * (D * q) by ring]
      exact (mul_le_mul_of_nonneg_left hDq (by positivity)).trans_eq (by ring)
    linarith
  obtain ⟨hpow_lo, hpow_hi⟩ := one_sub_pow_bounds hq_half m
  have hα_small : α ≤ 1 / 10 := by
    dsimp only [α]; nlinarith [mul_le_mul_of_nonneg_right ht1_le hη0.le]
  refine ⟨?_, ?_⟩
  · have hmq1 : (m : ℝ) * q ≤ 1 := by nlinarith
    have hq_mq : 2 * q * ((m : ℝ) * q) ≤ 2 * q := by nlinarith
    calc Real.exp (-α) * (1 - (α * ε_cur + 2 * q))
        ≤ Real.exp (-α) * Real.exp (-(α * ε_cur + 2 * q)) := mul_le_mul_of_nonneg_left
            (by linarith [Real.add_one_le_exp (-(α * ε_cur + 2 * q))]) (Real.exp_nonneg _)
      _ = Real.exp (-α + (-(α * ε_cur + 2 * q))) := (Real.exp_add _ _).symm
      _ ≤ (1 - q) ^ m := (Real.exp_le_exp.mpr (by linarith)).trans hpow_lo
  · let u_hi := α * ε_cur + (t : ℝ) ^ 2 * η * E_max * δ
    have hu0 : 0 ≤ u_hi := by positivity
    have hu_half : u_hi ≤ 1 / 2 := by dsimp only [u_hi]; nlinarith
    calc (1 - q) ^ m ≤ Real.exp (-α) * Real.exp u_hi :=
          (hpow_hi.trans (Real.exp_le_exp.mpr (by dsimp only [u_hi]; linarith))).trans_eq
            (Real.exp_add _ _)
      _ ≤ Real.exp (-α) * (1 + 2 * u_hi) :=
          mul_le_mul_of_nonneg_left (exp_le_one_add_two_mul hu0 hu_half) (Real.exp_nonneg _)

private lemma survMean_approx {H : UniformHypergraph t V} (ht : 2 ≤ t)
    {D δ η E_max D_cur D_next K₁ ε_cur θ : ℝ} (hD : 0 < D) (hδ0 : 0 < δ) (hη0 : 0 < η)
    (hηt : 10 * (t : ℝ) * η ≤ 1) (hE1 : 1 ≤ E_max) (hDcur4 : 4 ≤ D_cur)
    (hD_le_cur : D ≤ E_max * D_cur)
    (hDnext_eq : D_next = D_cur * Real.exp (-(((t - 1 : ℕ) : ℝ) * η)))
    (hK_eq : K₁ = 3 * (t : ℝ) ^ 2 * E_max) (hε0 : 0 < ε_cur) (hε_qtr : ε_cur ≤ 1 / 4) (hθ0 : 0 < θ)
    (hδ_le_θ : δ ≤ θ) (hKθ : K₁ * θ ≤ 1 / 4)
    (hcod : ∀ u v : V, u ≠ v → (H.codegree {u, v} : ℝ) ≤ δ * D)
    {X : Finset V} {x : V} (hx : x ∈ X) (hx_good : degGood H X D_cur ε_cur x)
    (hbad : (∑ e ∈ incAct H X x, propInd (¬ ∀ y ∈ e.erase x, degGood H X D_cur ε_cur y)) ≤
      2 * (t : ℝ) * D * θ) (hD_le_next : D ≤ E_max * D_next) :
    |survMean H X x (η / D_cur) - D_next| ≤
      ((1 + 3 * (t : ℝ) * η) * ε_cur + K₁ * (δ + 1 / D + θ)) * D_next := by
  have ht2 : (2 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
  have ht1_le : ((t - 1 : ℕ) : ℝ) ≤ (t : ℝ) := by exact_mod_cast Nat.sub_le t 1
  have hDcur_pos : 0 < D_cur := by linarith
  have hq0 : 0 < η / D_cur := div_pos hη0 hDcur_pos
  have hq1 : η / D_cur ≤ 1 := by rw [div_le_one hDcur_pos]; nlinarith
  have hδ_prod : (t : ℝ) ^ 2 * η * E_max * δ ≤ 1 / 4 := by
    have hle2 := mul_le_mul_of_nonneg_left hδ_le_θ (show 0 ≤ (t : ℝ) ^ 2 * E_max by positivity)
    have hle3 : 0 ≤ (t : ℝ) ^ 2 * E_max * δ := by positivity
    rw [hK_eq] at hKθ; nlinarith
  let isCl (e : Finset V) : Prop := ∀ y ∈ e.erase x, degGood H X D_cur ε_cur y
  let cC := ∑ e ∈ incAct H X x, propInd (isCl e); let cB := ∑ e ∈ incAct H X x, propInd (¬ isCl e)
  let sC := ∑ e ∈ incAct H X x, propInd (isCl e) * (1 - η / D_cur) ^ #(blockerSet H X x e)
  let sB := ∑ e ∈ incAct H X x, propInd (¬ isCl e) * (1 - η / D_cur) ^ #(blockerSet H X x e)
  have hc_sum : cC + cB = (#(incAct H X x) : ℝ) := by
    dsimp only [cC, cB]; rw [← Finset.sum_add_distrib]; simp_rw [propInd_add_not]; simp
  have hsplit_mean : survMean H X x (η / D_cur) = sC + sB := by
    dsimp only [survMean, sC, sB]; rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun e _ ↦ ?_; rw [← add_mul, propInd_add_not, one_mul]
  obtain ⟨hx_lo, hx_hi⟩ := abs_le.mp (hx_good hx); rw [hsplit_mean]
  refine survMean_real_bounds (cC := cC) ht2 (by positivity)
    (mul_le_mul_of_nonneg_right ht1_le hη0.le) hη0 hηt hE1 hD hDcur4 hD_le_cur hD_le_next
    hDnext_eq hK_eq hε0 hε_qtr hδ0 hθ0 (Finset.sum_nonneg fun _ _ ↦ propInd_nonneg _) hbad
    (by linarith) (by linarith)
    (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (propInd_nonneg _) (pow_nonneg (by linarith) _))
    (Finset.sum_le_sum fun e _ ↦ (mul_le_mul_of_nonneg_left
      (pow_le_one₀ (by linarith) (by linarith)) (propInd_nonneg _)).trans_eq (mul_one _)) ?_ ?_
  · dsimp only [cC, sC]; rw [Finset.sum_mul]; refine Finset.sum_le_sum fun e he ↦ ?_
    by_cases hcl : isCl e
    · rw [propInd_pos hcl, one_mul, one_mul]
      exact (clean_edge_surv_bounds ht hD hδ0 hη0 hηt hE1 hDcur4 hD_le_cur hε0 hε_qtr hδ_prod
        hcod he hcl).1
    · rw [propInd_neg hcl, zero_mul, zero_mul]
  · dsimp only [cC, sC]; rw [Finset.sum_mul]; refine Finset.sum_le_sum fun e he ↦ ?_
    by_cases hcl : isCl e
    · rw [propInd_pos hcl, one_mul, one_mul]
      exact (clean_edge_surv_bounds ht hD hδ0 hη0 hηt hE1 hDcur4 hD_le_cur hε0 hε_qtr hδ_prod
        hcod he hcl).2
    · rw [propInd_neg hcl, zero_mul, zero_mul]

end StaticHypergraph

/-! ### 4. Fintype Nibble Process and Probabilistic Moments -/

section FintypeNibble

variable {t : ℕ} {V : Type*} [Fintype V] [DecidableEq V]

private def sampledEdges (H : UniformHypergraph t V) (X : Finset V) (σ : Finset V → Bool) :
    Finset (Finset V) := (actEdges H X).filter fun e ↦ σ e = true
private def roundMatching (H : UniformHypergraph t V) (X : Finset V) (σ : Finset V → Bool) :
    Finset (Finset V) :=
  (sampledEdges H X σ).filter fun e ↦ ∀ f ∈ sampledEdges H X σ, f ≠ e → Disjoint e f
private def roundWaste (H : UniformHypergraph t V) (X : Finset V) (σ : Finset V → Bool) :
    Finset V :=
  X.filter fun v ↦ ∃ e ∈ sampledEdges H X σ, v ∈ e ∧
    ∃ f ∈ sampledEdges H X σ, f ≠ e ∧ ¬ Disjoint e f
private def nextVerts (H : UniformHypergraph t V) (X : Finset V) (σ : Finset V → Bool) :
    Finset V := X.filter fun v ↦ ∀ e ∈ sampledEdges H X σ, v ∉ e
private lemma nextVerts_subset (H : UniformHypergraph t V) (X : Finset V)
    (σ : Finset V → Bool) : nextVerts H X σ ⊆ X := Finset.filter_subset _ _
private lemma roundMatching_subset_edges (H : UniformHypergraph t V) (X : Finset V)
    (σ : Finset V → Bool) : roundMatching H X σ ⊆ H.edges :=
  fun _ he ↦ (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).1).1
private lemma roundMatching_subset_X {H : UniformHypergraph t V} {X : Finset V}
    {σ : Finset V → Bool} {e : Finset V} (he : e ∈ roundMatching H X σ) : e ⊆ X :=
  (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).1).2

private lemma incAct_nextVerts_eq (H : UniformHypergraph t V) (X : Finset V)
    (σ : Finset V → Bool) {x : V} (hx : x ∈ nextVerts H X σ) :
    incAct H (nextVerts H X σ) x =
      (incAct H X x).filter fun e ↦ ∀ f ∈ blockerSet H X x e, σ f = false := by
  ext e; rw [Finset.mem_filter]; simp only [incAct, actEdges, blockerSet, Finset.mem_filter]
  refine ⟨?_, ?_⟩
  · rintro ⟨⟨heH, heX'⟩, hxe⟩
    refine ⟨⟨⟨heH, heX'.trans (nextVerts_subset H X σ)⟩, hxe⟩, fun f ⟨hfX, hnd⟩ ↦ ?_⟩
    rcases Finset.not_disjoint_iff.mp hnd with ⟨y, hye, hyf⟩; by_contra hsf
    exact (Finset.mem_filter.mp (heX' (Finset.mem_of_mem_erase hye))).2 f
      (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr hfX, Bool.eq_true_of_not_eq_false hsf⟩) hyf
  · rintro ⟨⟨⟨heH, heX⟩, hxe⟩, hall⟩; refine ⟨⟨heH, fun y hye ↦ ?_⟩, hxe⟩
    by_cases hyx : y = x
    · exact hyx ▸ hx
    · refine Finset.mem_filter.mpr ⟨heX hye, fun f hfS hyf ↦ ?_⟩
      have hnd := Finset.not_disjoint_iff.mpr ⟨y, Finset.mem_erase.mpr ⟨hyx, hye⟩, hyf⟩
      have hfalse := hall f ⟨Finset.mem_filter.mp (Finset.mem_filter.mp hfS).1, hnd⟩
      exact Bool.false_ne_true (hfalse.symm.trans (Finset.mem_filter.mp hfS).2)

private lemma card_incAct_eq_survDeg_of_mem_nextVerts (H : UniformHypergraph t V) (X : Finset V)
    (σ : Finset V → Bool) {x : V} (hx : x ∈ nextVerts H X σ) :
    (#(incAct H (nextVerts H X σ) x) : ℝ) = survDeg H X x σ := by
  rw [incAct_nextVerts_eq H X σ hx, card_filter_eq_sum_propInd]; rfl

private def activeVerts (H : UniformHypergraph t V) :
    (r : ℕ) → NibbleSpace (Finset V) r → Finset V
  | 0, _ => Finset.univ | r + 1, (ω, σ) => nextVerts H (activeVerts H r ω) σ
private def accMatching (H : UniformHypergraph t V) :
    (r : ℕ) → NibbleSpace (Finset V) r → Finset (Finset V)
  | 0, _ => ∅ | r + 1, (ω, σ) => accMatching H r ω ∪ roundMatching H (activeVerts H r ω) σ
private def accWaste (H : UniformHypergraph t V) :
    (r : ℕ) → NibbleSpace (Finset V) r → Finset V
  | 0, _ => ∅ | r + 1, (ω, σ) => accWaste H r ω ∪ roundWaste H (activeVerts H r ω) σ
private lemma accMatching_subset_edges (H : UniformHypergraph t V) :
    ∀ (r : ℕ) (ω : NibbleSpace (Finset V) r), accMatching H r ω ⊆ H.edges
  | 0, _ => Finset.empty_subset _
  | r + 1, (ω, σ) => Finset.union_subset (accMatching_subset_edges H r ω)
      (roundMatching_subset_edges H (activeVerts H r ω) σ)

private lemma disjoint_accMatching_activeVerts (H : UniformHypergraph t V) :
    ∀ (r : ℕ) (ω : NibbleSpace (Finset V) r),
      Disjoint ((accMatching H r ω).biUnion id) (activeVerts H r ω)
  | 0, _ => by simp [accMatching]
  | r + 1, (ω, σ) => by
    change Disjoint ((accMatching H r ω ∪ roundMatching H (activeVerts H r ω) σ).biUnion id)
      (nextVerts H (activeVerts H r ω) σ)
    rw [Finset.union_biUnion, Finset.disjoint_union_left]
    refine ⟨Disjoint.mono_right (nextVerts_subset H _ σ)
      (disjoint_accMatching_activeVerts H r ω), Finset.disjoint_left.mpr fun v hv₁ hv₂ ↦ ?_⟩
    rcases Finset.mem_biUnion.mp hv₁ with ⟨e, he, hve⟩
    exact (Finset.mem_filter.mp hv₂).2 e (Finset.mem_filter.mp he).1 hve

private lemma pairwiseDisjoint_accMatching (H : UniformHypergraph t V) :
    ∀ (r : ℕ) (ω : NibbleSpace (Finset V) r),
      (accMatching H r ω : Set (Finset V)).PairwiseDisjoint id
  | 0, _ => by simp [accMatching]
  | r + 1, (ω, σ) => by
    intro e₁ he₁ e₂ he₂ hne
    have hdisj_prev := disjoint_accMatching_activeVerts H r ω
    rcases Finset.mem_union.mp (Finset.mem_coe.mp he₁) with h1 | h1 <;>
      rcases Finset.mem_union.mp (Finset.mem_coe.mp he₂) with h2 | h2
    · exact pairwiseDisjoint_accMatching H r ω h1 h2 hne
    · exact Disjoint.mono (fun _ hv ↦ Finset.mem_biUnion.mpr ⟨e₁, h1, hv⟩)
        (roundMatching_subset_X h2) hdisj_prev
    · exact (Disjoint.mono (fun _ hv ↦ Finset.mem_biUnion.mpr ⟨e₂, h2, hv⟩)
        (roundMatching_subset_X h1) hdisj_prev).symm
    · exact (Finset.mem_filter.mp h1).2 e₂ (Finset.mem_filter.mp h2).1 hne.symm

private lemma uncovered_subset_activeVerts_union_accWaste (H : UniformHypergraph t V) :
    ∀ (r : ℕ) (ω : NibbleSpace (Finset V) r),
      Finset.univ \ (accMatching H r ω).biUnion id ⊆ activeVerts H r ω ∪ accWaste H r ω
  | 0, _ => by simp [accMatching, activeVerts, accWaste]
  | r + 1, (ω, σ) => by
    intro v hv; rw [Finset.mem_sdiff] at hv
    have hv_prev : v ∈ Finset.univ \ (accMatching H r ω).biUnion id :=
      Finset.mem_sdiff.mpr ⟨hv.1, fun hm ↦ hv.2 <| by
        rcases Finset.mem_biUnion.mp hm with ⟨e, he, hve⟩
        exact Finset.mem_biUnion.mpr ⟨e, Finset.mem_union_left _ he, hve⟩⟩
    have hv_not_cur : v ∉ (roundMatching H (activeVerts H r ω) σ).biUnion id := fun hm ↦ hv.2 <| by
      rcases Finset.mem_biUnion.mp hm with ⟨e, he, hve⟩
      exact Finset.mem_biUnion.mpr ⟨e, Finset.mem_union_right _ he, hve⟩
    rcases Finset.mem_union.mp (uncovered_subset_activeVerts_union_accWaste H r ω hv_prev) with
      hvX | hvW
    · by_cases hall : ∀ e ∈ sampledEdges H (activeVerts H r ω) σ, v ∉ e
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hvX, hall⟩)
      · push Not at hall; rcases hall with ⟨e, heS, hve⟩
        have hcoll : ¬ ∀ f ∈ sampledEdges H (activeVerts H r ω) σ, f ≠ e → Disjoint e f :=
          fun h ↦ hv_not_cur (Finset.mem_biUnion.mpr ⟨e, Finset.mem_filter.mpr ⟨heS, h⟩, hve⟩)
        push Not at hcoll; rcases hcoll with ⟨f, hfS, hfe, hnd⟩
        exact Finset.mem_union_right _ (Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨hvX, e, heS, hve, f, hfS, hfe, hnd⟩))
    · exact Finset.mem_union_right _ (Finset.mem_union_left _ hvW)

private lemma roundWaste_prob_le {H : UniformHypergraph t V} {D δ q : ℝ}
    (hD : 0 < D) (hδ1 : δ ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hdeg : ∀ v : V, (1 - δ) * D ≤ (H.degree v : ℝ) ∧ (H.degree v : ℝ) ≤ (1 + δ) * D)
    (X : Finset V) (x : V) :
    roundExpect q (fun σ ↦ propInd (x ∈ roundWaste H X σ)) ≤ 4 * (t : ℝ) * D ^ 2 * q ^ 2 := by
  let pairs : Finset (Finset V × Finset V) :=
    ((H.incEdges x).biUnion fun e ↦ (e.biUnion H.incEdges).image fun f ↦ (e, f)).filter
      fun p ↦ p.1 ≠ p.2
  have hpairs_card : (#pairs : ℝ) ≤ 4 * (t : ℝ) * D ^ 2 := by
    have hnat : #pairs ≤ ∑ e ∈ H.incEdges x, #(e.biUnion H.incEdges) :=
      (Finset.card_le_card (Finset.filter_subset _ _)).trans
        (Finset.card_biUnion_le.trans (Finset.sum_le_sum fun _ _ ↦ Finset.card_image_le))
    have hreal : (#pairs : ℝ) ≤ ∑ e ∈ H.incEdges x, (#(e.biUnion H.incEdges) : ℝ) := by
      rw [← Nat.cast_sum]; exact_mod_cast hnat
    have hinc : (#(H.incEdges x) : ℝ) ≤ 2 * D := by
      rw [← degree_def]; exact degree_le_two_D hD hδ1 hdeg x
    calc (#pairs : ℝ)
        ≤ ∑ _e ∈ H.incEdges x, 2 * (t : ℝ) * D := hreal.trans <| Finset.sum_le_sum fun e he ↦
          card_biUnion_incEdges_le hD hδ1 hdeg (mem_incEdges_iff.mp he).1
      _ = (#(H.incEdges x) : ℝ) * (2 * (t : ℝ) * D) := by simp
      _ ≤ (2 * D) * (2 * (t : ℝ) * D) := mul_le_mul_of_nonneg_right hinc (by positivity)
      _ = 4 * (t : ℝ) * D ^ 2 := by ring
  have hind : ∀ σ : Finset V → Bool, propInd (x ∈ roundWaste H X σ) ≤
      ∑ p ∈ pairs, propInd (σ p.1 = true ∧ σ p.2 = true) := fun σ ↦ by
    by_cases hx : x ∈ roundWaste H X σ
    · rw [propInd_pos hx]
      rcases (Finset.mem_filter.mp hx).2 with ⟨e, heS, hxe, f, hfS, hfe, hnd⟩
      have heH : e ∈ H.edges := (Finset.mem_filter.mp (Finset.mem_filter.mp heS).1).1
      have hfH : f ∈ H.edges := (Finset.mem_filter.mp (Finset.mem_filter.mp hfS).1).1
      rcases Finset.not_disjoint_iff.mp hnd with ⟨y, hye, hyf⟩
      have hp_mem : (e, f) ∈ pairs := Finset.mem_filter.mpr
        ⟨Finset.mem_biUnion.mpr ⟨e, mem_incEdges_iff.mpr ⟨heH, hxe⟩,
          Finset.mem_image.mpr ⟨f, Finset.mem_biUnion.mpr ⟨y, hye,
            mem_incEdges_iff.mpr ⟨hfH, hyf⟩⟩, rfl⟩⟩, hfe.symm⟩
      rw [← propInd_pos (P := σ (e, f).1 = true ∧ σ (e, f).2 = true)
        ⟨(Finset.mem_filter.mp heS).2, (Finset.mem_filter.mp hfS).2⟩]
      exact Finset.single_le_sum (f := fun p ↦ propInd (σ p.1 = true ∧ σ p.2 = true))
        (fun _ _ ↦ propInd_nonneg _) hp_mem
    · rw [propInd_neg hx]; exact Finset.sum_nonneg fun _ _ ↦ propInd_nonneg _
  calc roundExpect q (fun σ ↦ propInd (x ∈ roundWaste H X σ))
      ≤ ∑ p ∈ pairs, roundExpect q (fun σ ↦ propInd (σ p.1 = true ∧ σ p.2 = true)) :=
        (roundExpect_mono hq0 hq1 hind).trans_eq (roundExpect_sum q pairs _)
    _ = (#pairs : ℝ) * q ^ 2 := by
        rw [Finset.sum_congr rfl fun p hp ↦
          roundExpect_two_true q (Finset.mem_filter.mp hp).2, Finset.sum_const, nsmul_eq_mul]
    _ ≤ 4 * (t : ℝ) * D ^ 2 * q ^ 2 := mul_le_mul_of_nonneg_right hpairs_card (sq_nonneg q)

private lemma roundExpect_survDeg (H : UniformHypergraph t V) (X : Finset V) (x : V) (q : ℝ) :
    roundExpect q (fun σ ↦ survDeg H X x σ) = survMean H X x q := by
  dsimp only [survDeg, survMean]; rw [roundExpect_sum]
  exact Finset.sum_congr rfl fun e _ ↦ roundExpect_all_false q (blockerSet H X x e)

private lemma roundExpect_survDeg_sub_sq {H : UniformHypergraph t V} (X : Finset V) (x : V)
    {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    roundExpect q (fun σ ↦ (survDeg H X x σ - survMean H X x q) ^ 2) ≤
      q * ∑ e₁ ∈ incAct H X x, ∑ e₂ ∈ incAct H X x,
        (#(blockerSet H X x e₁ ∩ blockerSet H X x e₂) : ℝ) := by
  let E_x := incAct H X x; let B := blockerSet H X x; let μ := survMean H X x q
  have hexp_sq : roundExpect q (fun σ ↦ (survDeg H X x σ - μ) ^ 2) =
      roundExpect q (fun σ ↦ survDeg H X x σ ^ 2) - μ ^ 2 := by
    have hsplit : (fun σ ↦ (survDeg H X x σ - μ) ^ 2) =
        fun σ ↦ (survDeg H X x σ ^ 2 + (-2 * μ) * survDeg H X x σ) + μ ^ 2 := by funext _; ring
    rw [hsplit, roundExpect_add, roundExpect_add, roundExpect_const_mul, roundExpect_survDeg,
      roundExpect_const]; dsimp only [μ]; ring
  have hsecond : roundExpect q (fun σ ↦ survDeg H X x σ ^ 2) =
      ∑ e₁ ∈ E_x, ∑ e₂ ∈ E_x, (1 - q) ^ #(B e₁ ∪ B e₂) := by
    have hsq_sum : (fun σ ↦ survDeg H X x σ ^ 2) = fun σ ↦ ∑ e₁ ∈ E_x, ∑ e₂ ∈ E_x,
        propInd (∀ f ∈ B e₁ ∪ B e₂, σ f = false) := by
      funext σ; dsimp only [survDeg, E_x, B]; rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun e₁ _ ↦ ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun e₂ _ ↦ ?_
      rw [← propInd_and]
      exact congrArg propInd (propext ⟨fun ⟨h1, h2⟩ f hf ↦ (Finset.mem_union.mp hf).elim (h1 f)
        (h2 f), fun hu ↦ ⟨fun f hf ↦ hu f (Finset.mem_union_left _ hf),
          fun f hf ↦ hu f (Finset.mem_union_right _ hf)⟩⟩)
    rw [hsq_sum, roundExpect_sum]; refine Finset.sum_congr rfl fun e₁ _ ↦ ?_
    rw [roundExpect_sum]
    exact Finset.sum_congr rfl fun e₂ _ ↦ roundExpect_all_false q (B e₁ ∪ B e₂)
  have hmean_sq : μ ^ 2 = ∑ e₁ ∈ E_x, ∑ e₂ ∈ E_x, (1 - q) ^ (#(B e₁) + #(B e₂)) := by
    dsimp only [μ, survMean, E_x, B]; rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun e₁ _ ↦ ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun e₂ _ ↦ (pow_add (1 - q) _ _).symm
  rw [hexp_sq, hsecond, hmean_sq, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_le_sum fun e₁ _ ↦ ?_
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]; refine Finset.sum_le_sum fun e₂ _ ↦ ?_
  let a := #(B e₁ ∪ B e₂); let b := #(B e₁ ∩ B e₂)
  rw [(Finset.card_union_add_card_inter (B e₁) (B e₂)).symm, pow_add]
  have ha1 : (1 - q) ^ a ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
  have hb_nn : 0 ≤ 1 - (1 - q) ^ b := sub_nonneg.mpr (pow_le_one₀ (by linarith) (by linarith))
  calc (1 - q) ^ a - (1 - q) ^ a * (1 - q) ^ b
      ≤ 1 * (1 - (1 - q) ^ b) := by
        rw [show (1 - q) ^ a - (1 - q) ^ a * (1 - q) ^ b = (1 - q) ^ a * (1 - (1 - q) ^ b) by ring]
        exact mul_le_mul_of_nonneg_right ha1 hb_nn
    _ ≤ q * (b : ℝ) := by linarith [bernoulli_pow_ge hq1 b]

private lemma chebyshev_survDeg {H : UniformHypergraph t V} {D δ q u : ℝ}
    (hD : 0 < D) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hu : 0 < u)
    (hdeg : ∀ v : V, (1 - δ) * D ≤ (H.degree v : ℝ) ∧ (H.degree v : ℝ) ≤ (1 + δ) * D)
    (hcod : ∀ u v : V, u ≠ v → (H.codegree {u, v} : ℝ) ≤ δ * D)
    (X : Finset V) (x : V) :
    roundExpect q (fun σ ↦ propInd (u < |survDeg H X x σ - survMean H X x q|)) ≤
      4 * (t : ℝ) ^ 2 * δ * D ^ 3 * q / u ^ 2 := by
  rw [le_div_iff₀ (sq_pos_of_pos hu), mul_comm, ← roundExpect_const_mul]
  have h1 : roundExpect q (fun σ ↦ u ^ 2 * propInd (u < |survDeg H X x σ - survMean H X x q|)) ≤
      roundExpect q (fun σ ↦ (survDeg H X x σ - survMean H X x q) ^ 2) :=
    roundExpect_mono hq0 hq1 fun σ ↦ by
      by_cases hlt : u < |survDeg H X x σ - survMean H X x q|
      · rw [propInd_pos hlt, mul_one, ← sq_abs (survDeg H X x σ - survMean H X x q)]
        exact pow_le_pow_left₀ hu.le hlt.le 2
      · rw [propInd_neg hlt, mul_zero]; exact sq_nonneg _
  have hv := (roundExpect_survDeg_sub_sq X x hq0 hq1).trans
    (mul_le_mul_of_nonneg_left (sum_inter_blockerSet_le hD hδ0 hδ1 hdeg hcod X x) hq0)
  linarith

end FintypeNibble

/-! ### 5. Multi-Round Induction and the Frankl–Rödl Theorem -/

section MainTheorem

private def epsSeq (K₁ θ : ℝ) : ℕ → ℝ | 0 => θ | r + 1 => 2 * epsSeq K₁ θ r + (3 * K₁ + 1) * θ
private lemma epsSeq_pos {K₁ θ : ℝ} (hK : 0 ≤ K₁) (hθ : 0 < θ) : ∀ r : ℕ, θ ≤ epsSeq K₁ θ r
  | 0 => le_rfl | r + 1 => by have ih := epsSeq_pos hK hθ r; dsimp only [epsSeq]; nlinarith
private lemma epsSeq_upper {K₁ θ : ℝ} (hK : 0 ≤ K₁) (hθ : 0 ≤ θ) (r : ℕ) :
    epsSeq K₁ θ r ≤ (2 : ℝ) ^ r * (3 * K₁ + 2) * θ := by
  have heq : ∀ n : ℕ, epsSeq K₁ θ n + (3 * K₁ + 1) * θ = (2 : ℝ) ^ n * (3 * K₁ + 2) * θ := by
    intro n; induction n with
    | zero => dsimp only [epsSeq]; ring
    | succ n ih =>
      calc epsSeq K₁ θ (n + 1) + (3 * K₁ + 1) * θ
          = 2 * (epsSeq K₁ θ n + (3 * K₁ + 1) * θ) := by dsimp only [epsSeq]; ring
        _ = (2 : ℝ) ^ (n + 1) * (3 * K₁ + 2) * θ := by rw [ih]; ring
  linarith [heq r, show 0 ≤ (3 * K₁ + 1) * θ by positivity]
private def probSeq (A B δ : ℝ) : ℕ → ℝ | 0 => 0 | r + 1 => A * probSeq A B δ r + B * δ
private lemma probSeq_nonneg {A B δ : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hδ : 0 ≤ δ) :
    ∀ r : ℕ, 0 ≤ probSeq A B δ r
  | 0 => le_rfl
  | r + 1 => add_nonneg (mul_nonneg hA (probSeq_nonneg hA hB hδ r)) (mul_nonneg hB hδ)
private lemma probSeq_mono {A B δ : ℝ} (hA1 : 1 ≤ A) (hB : 0 ≤ B) (hδ : 0 ≤ δ)
    {i j : ℕ} (hij : i ≤ j) : probSeq A B δ i ≤ probSeq A B δ j := by
  induction hij with
  | refl => exact le_rfl
  | @step m _ ih =>
    have hm0 := probSeq_nonneg (zero_le_one.trans hA1) hB hδ m
    calc probSeq A B δ i ≤ 1 * probSeq A B δ m + 0 := by linarith
      _ ≤ A * probSeq A B δ m + B * δ :=
          add_le_add (mul_le_mul_of_nonneg_right hA1 hm0) (mul_nonneg hB hδ)
private lemma probSeq_upper {A B δ : ℝ} (hA1 : 1 ≤ A) (hB : 0 ≤ B) (hδ : 0 ≤ δ) :
    ∀ r : ℕ, probSeq A B δ r ≤ (r : ℝ) * A ^ r * B * δ
  | 0 => by simp [probSeq]
  | r + 1 => by
    have ih := probSeq_upper hA1 hB hδ r; have hpow1 : 1 ≤ A ^ (r + 1) := one_le_pow₀ hA1
    calc probSeq A B δ (r + 1)
        ≤ A * ((r : ℝ) * A ^ r * B * δ) + A ^ (r + 1) * (B * δ) := by
          dsimp only [probSeq]
          linarith [mul_le_mul_of_nonneg_left ih (zero_le_one.trans hA1),
            mul_le_mul_of_nonneg_right hpow1 (mul_nonneg hB hδ)]
      _ = ((r + 1 : ℕ) : ℝ) * A ^ (r + 1) * B * δ := by push_cast; ring

private lemma nibble_step_good {t : ℕ} (ht : 2 ≤ t) {V : Type*} [Fintype V] [DecidableEq V]
    {H : UniformHypergraph t V} {D δ η E_max K₁ θ A B : ℝ} {r : ℕ} (hD : 0 < D) (hδ0 : 0 < δ)
    (hδ_le_θ : δ ≤ θ) (hinvD : 1 / D ≤ θ) (hη0 : 0 < η) (hηt : 10 * (t : ℝ) * η ≤ 1)
    (hE1 : 1 ≤ E_max) (hK_eq : K₁ = 3 * (t : ℝ) ^ 2 * E_max) (hθ0 : 0 < θ) (hθ_le : θ ≤ 1 / 8)
    (hKθ : K₁ * θ ≤ 1 / 4) (hA_eq : A = 1 + 1 / θ) (hB_eq : B = 4 * (t : ℝ) ^ 2 * E_max ^ 3 / θ ^ 2)
    (hdeg : ∀ v : V, (1 - δ) * D ≤ (H.degree v : ℝ) ∧ (H.degree v : ℝ) ≤ (1 + δ) * D)
    (hcod : ∀ u v : V, u ≠ v → (H.codegree {u, v} : ℝ) ≤ δ * D)
    {D_seq q_seq : ℕ → ℝ} (hDr4 : 4 ≤ D_seq r) (hD_le_r : D ≤ E_max * D_seq r)
    (hDr1_4 : 4 ≤ D_seq (r + 1)) (hD_le_r1 : D ≤ E_max * D_seq (r + 1))
    (hqr_eq : q_seq r = η / D_seq r)
    (hDnext_eq : D_seq (r + 1) = D_seq r * Real.exp (-(((t - 1 : ℕ) : ℝ) * η)))
    (hq0_all : ∀ s, 0 ≤ q_seq s) (hq1_all : ∀ s, q_seq s ≤ 1) (hε_r : epsSeq K₁ θ r ≤ 1 / 4)
    (ih_good : ∀ y : V, nibbleExpect q_seq r (fun ω ↦
      propInd (¬ degGood H (activeVerts H r ω) (D_seq r) (epsSeq K₁ θ r) y)) ≤ probSeq A B δ r)
    (x : V) : nibbleExpect q_seq (r + 1) (fun ω ↦
      propInd (¬ degGood H (activeVerts H (r + 1) ω) (D_seq (r + 1)) (epsSeq K₁ θ (r + 1)) x)) ≤
      probSeq A B δ (r + 1) := by
  have ht2 : (2 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
  have hδ1 : δ ≤ 1 := hδ_le_θ.trans (hθ_le.trans (by norm_num))
  have hE_pos : 0 < E_max := zero_lt_one.trans_le hE1
  have hK0 : 0 ≤ K₁ := by rw [hK_eq]; positivity
  have hDr_pos : 0 < D_seq r := by linarith only [hDr4]
  have hDr1_pos : 0 < D_seq (r + 1) := by linarith only [hDr1_4]
  have hB0 : 0 ≤ B := by rw [hB_eq]; positivity
  have hpr0 : 0 ≤ probSeq A B δ r := probSeq_nonneg (by rw [hA_eq]; positivity) hB0 hδ0.le r
  let badCnt (ω : NibbleSpace (Finset V) r) : ℝ := ∑ e ∈ incAct H (activeVerts H r ω) x,
    propInd (¬ ∀ y ∈ e.erase x, degGood H (activeVerts H r ω) (D_seq r) (epsSeq K₁ θ r) y)
  have hbadCnt_exp : nibbleExpect q_seq r badCnt ≤ 2 * (t : ℝ) * D * probSeq A B δ r := by
    have hbad_le : ∀ ω, badCnt ω ≤ ∑ e ∈ H.incEdges x, ∑ y ∈ e.erase x,
        propInd (¬ degGood H (activeVerts H r ω) (D_seq r) (epsSeq K₁ θ r) y) := fun ω ↦ by
      have hsub : incAct H (activeVerts H r ω) x ⊆ H.incEdges x := fun e he ↦
        mem_incEdges_iff.mpr ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp he).1).1,
          (Finset.mem_filter.mp he).2⟩
      refine (Finset.sum_le_sum_of_subset_of_nonneg hsub
        (fun _ _ _ ↦ propInd_nonneg _)).trans (Finset.sum_le_sum fun e _ ↦ ?_)
      by_cases hnot : ¬ ∀ y ∈ e.erase x, degGood H (activeVerts H r ω) (D_seq r) (epsSeq K₁ θ r) y
      · rw [propInd_pos hnot]; push Not at hnot; rcases hnot with ⟨y₀, hy₀, hny₀⟩
        rw [← propInd_pos hny₀]; exact Finset.single_le_sum
          (f := fun y ↦ propInd (¬ degGood H (activeVerts H r ω) (D_seq r) (epsSeq K₁ θ r) y))
          (fun _ _ ↦ propInd_nonneg _) hy₀
      · rw [propInd_neg hnot]; exact Finset.sum_nonneg fun _ _ ↦ propInd_nonneg _
    have hstep1 : nibbleExpect q_seq r badCnt ≤
        ∑ _e ∈ H.incEdges x, (t : ℝ) * probSeq A B δ r := by
      refine (nibbleExpect_mono hq0_all hq1_all r hbad_le).trans ?_
      rw [nibbleExpect_sum]; refine Finset.sum_le_sum fun e he ↦ ?_
      rw [nibbleExpect_sum]; refine (Finset.sum_le_sum fun y _ ↦ ih_good y).trans ?_
      simp only [Finset.sum_const, nsmul_eq_mul]
      have hce_nat : #(e.erase x) ≤ t :=
        (Finset.card_erase_le (s := e) (a := x)).trans_eq (H.edge_card e (mem_incEdges_iff.mp he).1)
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hce_nat) hpr0
    refine hstep1.trans ?_; rw [Finset.sum_const, nsmul_eq_mul, ← degree_def]
    exact (mul_le_mul_of_nonneg_right (degree_le_two_D hD hδ1 hdeg x) (by positivity)).trans_eq
      (by ring)
  have hmarkov_bad : nibbleExpect q_seq r (fun ω ↦ propInd (2 * (t : ℝ) * D * θ < badCnt ω)) ≤
      probSeq A B δ r / θ := by
    have hpos_thr : 0 < 2 * (t : ℝ) * D * θ := by positivity
    refine ((nibbleExpect_markov hq0_all hq1_all r
      (fun _ ↦ Finset.sum_nonneg fun _ _ ↦ propInd_nonneg _) hpos_thr).trans
      (div_le_div_of_nonneg_right hbadCnt_exp hpos_thr.le)).trans_eq ?_
    field_simp [show 2 * (t : ℝ) * D ≠ 0 by positivity, hθ0.ne']
  have dinner_bound : ∀ ω : NibbleSpace (Finset V) r,
      roundExpect (q_seq r) (fun σ ↦ propInd (¬ degGood H (activeVerts H (r + 1) (ω, σ))
        (D_seq (r + 1)) (epsSeq K₁ θ (r + 1)) x)) ≤
      propInd (¬ degGood H (activeVerts H r ω) (D_seq r) (epsSeq K₁ θ r) x) +
        propInd (2 * (t : ℝ) * D * θ < badCnt ω) + B * δ := fun ω ↦ by
    let X := activeVerts H r ω
    have htriv : roundExpect (q_seq r) (fun σ ↦ propInd (¬ degGood H (activeVerts H (r + 1) (ω, σ))
        (D_seq (r + 1)) (epsSeq K₁ θ (r + 1)) x)) ≤ 1 :=
      (roundExpect_mono (hq0_all r) (hq1_all r) fun _ ↦ propInd_le_one _).trans_eq
        (roundExpect_one (q_seq r))
    by_cases hxX : x ∈ X
    · by_cases hxg : degGood H X (D_seq r) (epsSeq K₁ θ r) x
      · by_cases hbc : 2 * (t : ℝ) * D * θ < badCnt ω
        · rw [propInd_pos hbc]
          linarith [htriv, propInd_nonneg (¬ degGood H X (D_seq r) (epsSeq K₁ θ r) x),
            mul_nonneg hB0 hδ0.le]
        · rw [propInd_neg (not_not.mpr hxg), propInd_neg hbc, zero_add, zero_add]; push Not at hbc
          have hmean := survMean_approx ht hD hδ0 hη0 hηt hE1 hDr4 hD_le_r hDnext_eq hK_eq
            (hθ0.trans_le (epsSeq_pos hK0 hθ0 r)) hε_r hθ0 hδ_le_θ hKθ hcod hxX hxg hbc hD_le_r1
          rw [← hqr_eq] at hmean
          have hmean_slack : |survMean H X x (q_seq r) - D_seq (r + 1)| ≤
              (epsSeq K₁ θ (r + 1) - θ) * D_seq (r + 1) := by
            refine hmean.trans (mul_le_mul_of_nonneg_right ?_ hDr1_pos.le)
            have hε_nn : 0 ≤ epsSeq K₁ θ r := (hθ0.trans_le (epsSeq_pos hK0 hθ0 r)).le
            dsimp only [epsSeq]; nlinarith
          have hind_cheb : ∀ σ : Finset V → Bool,
              propInd (¬ degGood H (nextVerts H X σ) (D_seq (r + 1)) (epsSeq K₁ θ (r + 1)) x) ≤
              propInd (θ * D_seq (r + 1) < |survDeg H X x σ - survMean H X x (q_seq r)|) :=
            fun σ ↦ propInd_mono fun hng ↦ by
              dsimp only [degGood] at hng; push Not at hng; rcases hng with ⟨hx_next, hdev⟩
              rw [card_incAct_eq_survDeg_of_mem_nextVerts H X σ hx_next] at hdev
              have htri := abs_sub_abs_le_abs_sub
                (survDeg H X x σ - D_seq (r + 1)) (survMean H X x (q_seq r) - D_seq (r + 1))
              rw [show (survDeg H X x σ - D_seq (r + 1)) -
                (survMean H X x (q_seq r) - D_seq (r + 1)) =
                  survDeg H X x σ - survMean H X x (q_seq r) by ring] at htri
              linarith
          calc roundExpect (q_seq r) (fun σ ↦
                propInd (¬ degGood H (nextVerts H X σ) (D_seq (r + 1)) (epsSeq K₁ θ (r + 1)) x))
              ≤ 4 * (t : ℝ) ^ 2 * δ * D ^ 3 * q_seq r / (θ * D_seq (r + 1)) ^ 2 :=
                (roundExpect_mono (hq0_all r) (hq1_all r) hind_cheb).trans
                  (chebyshev_survDeg hD hδ0 hδ1 (hq0_all r) (hq1_all r) (mul_pos hθ0 hDr1_pos)
                    hdeg hcod X x)
            _ ≤ B * δ := by
                rw [hqr_eq, hB_eq, mul_pow]
                have hDr_inv : η / D_seq r ≤ E_max / D := (div_le_div_iff₀ hDr_pos hD).mpr
                  (by nlinarith)
                have hnum : 4 * (t : ℝ) ^ 2 * δ * D ^ 3 * (η / D_seq r) ≤
                    4 * (t : ℝ) ^ 2 * E_max * δ * D ^ 2 :=
                  (mul_le_mul_of_nonneg_left hDr_inv (by positivity)).trans_eq
                    (by field_simp [hD.ne'])
                have hden : (D / E_max) ^ 2 ≤ D_seq (r + 1) ^ 2 :=
                  pow_le_pow_left₀ (by positivity) ((div_le_iff₀ hE_pos).mpr (by linarith)) 2
                refine (div_le_div₀ (by positivity) hnum (by positivity)
                  (mul_le_mul_of_nonneg_left hden (sq_nonneg θ))).trans_eq ?_
                field_simp [hD.ne', hE_pos.ne', hθ0.ne']
      · rw [propInd_pos hxg]
        linarith [htriv, propInd_nonneg (2 * (t : ℝ) * D * θ < badCnt ω), mul_nonneg hB0 hδ0.le]
    · have hzero : (fun σ ↦ propInd (¬ degGood H (nextVerts H X σ) (D_seq (r + 1))
          (epsSeq K₁ θ (r + 1)) x)) = fun _ ↦ 0 :=
        funext fun σ ↦ propInd_neg (not_not.mpr fun hx' ↦ (hxX (nextVerts_subset H X σ hx')).elim)
      change roundExpect (q_seq r) (fun σ ↦
        propInd (¬ degGood H (nextVerts H X σ) (D_seq (r + 1)) (epsSeq K₁ θ (r + 1)) x)) ≤ _
      rw [hzero, roundExpect_const]
      linarith [propInd_nonneg (¬ degGood H X (D_seq r) (epsSeq K₁ θ r) x),
        propInd_nonneg (2 * (t : ℝ) * D * θ < badCnt ω), mul_nonneg hB0 hδ0.le]
  dsimp only [nibbleExpect]
  have hexp_sum := (nibbleExpect_mono hq0_all hq1_all r dinner_bound).trans_eq <| by
    rw [nibbleExpect_add, nibbleExpect_add, nibbleExpect_const]
  have h_eq : probSeq A B δ r + probSeq A B δ r / θ + B * δ = probSeq A B δ (r + 1) := by
    dsimp only [probSeq]; rw [hA_eq]; field_simp [hθ0.ne']
  linarith [ih_good x, hmarkov_bad]

private lemma nibble_step_surv {t : ℕ} (ht : 2 ≤ t) {V : Type*} [Fintype V] [DecidableEq V]
    {H : UniformHypergraph t V} {δ η K₁ θ A B : ℝ} {r : ℕ}
    (hδ0 : 0 < δ) (hη0 : 0 < η) (hηt : 10 * (t : ℝ) * η ≤ 1) (hA0 : 0 ≤ A) (hB0 : 0 ≤ B)
    {D_seq q_seq : ℕ → ℝ} (hDr4 : 4 ≤ D_seq r) (hqr_eq : q_seq r = η / D_seq r)
    (hq0_all : ∀ s, 0 ≤ q_seq s) (hq1_all : ∀ s, q_seq s ≤ 1) (hε_r : epsSeq K₁ θ r ≤ 1 / 4)
    (ih_good : ∀ y : V, nibbleExpect q_seq r (fun ω ↦
      propInd (¬ degGood H (activeVerts H r ω) (D_seq r) (epsSeq K₁ θ r) y)) ≤ probSeq A B δ r)
    (ih_surv : ∀ y : V, nibbleExpect q_seq r (fun ω ↦ propInd (y ∈ activeVerts H r ω)) ≤
      Real.exp (-(3 / 4 : ℝ) * (r : ℝ) * η) + ∑ i ∈ Finset.range r, probSeq A B δ i)
    (x : V) : nibbleExpect q_seq (r + 1) (fun ω ↦ propInd (x ∈ activeVerts H (r + 1) ω)) ≤
      Real.exp (-(3 / 4 : ℝ) * ((r + 1 : ℕ) : ℝ) * η) +
        ∑ i ∈ Finset.range (r + 1), probSeq A B δ i := by
  have ht2 : (2 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
  have hDr_pos : 0 < D_seq r := by linarith
  have hpt : ∀ ω : NibbleSpace (Finset V) r,
      roundExpect (q_seq r) (fun σ ↦ propInd (x ∈ activeVerts H (r + 1) (ω, σ))) ≤
      Real.exp (-(3 / 4 : ℝ) * η) * propInd (x ∈ activeVerts H r ω) +
        propInd (¬ degGood H (activeVerts H r ω) (D_seq r) (epsSeq K₁ θ r) x) := fun ω ↦ by
    let X := activeVerts H r ω
    by_cases hxX : x ∈ X
    · have hiff : (fun σ : Finset V → Bool ↦ propInd (x ∈ nextVerts H X σ)) =
          fun σ ↦ propInd (∀ f ∈ incAct H X x, σ f = false) :=
        funext fun σ ↦ congrArg propInd <| propext <| by
          simp only [nextVerts, sampledEdges, incAct, Finset.mem_filter, hxX, true_and]
          exact ⟨fun h f ⟨hfA, hxf⟩ ↦ Bool.eq_false_iff.mpr fun ht ↦ h f ⟨hfA, ht⟩ hxf,
            fun h f ⟨hfA, ht⟩ hxf ↦ Bool.false_ne_true ((h f ⟨hfA, hxf⟩).symm.trans ht)⟩
      change roundExpect (q_seq r) (fun σ ↦ propInd (x ∈ nextVerts H X σ)) ≤ _
      rw [hiff, roundExpect_all_false, propInd_pos hxX, mul_one]
      by_cases hxg : degGood H X (D_seq r) (epsSeq K₁ θ r) x
      · rw [propInd_neg (not_not.mpr hxg), add_zero]
        have hεD := mul_le_mul_of_nonneg_right hε_r hDr_pos.le
        have hcard_ge : (3 / 4 : ℝ) * D_seq r ≤ (#(incAct H X x) : ℝ) := by
          linarith [(abs_le.mp (hxg hxX)).1, hεD]
        have hq_half : q_seq r ≤ 1 / 2 := by rw [hqr_eq, div_le_iff₀ hDr_pos]; nlinarith
        refine (one_sub_pow_bounds hq_half #(incAct H X x)).2.trans (Real.exp_le_exp.mpr ?_)
        have hmul : (3 / 4 : ℝ) * η ≤ (#(incAct H X x) : ℝ) * q_seq r := by
          rw [hqr_eq]
          calc (3 / 4 : ℝ) * η = ((3 / 4 : ℝ) * D_seq r) * (η / D_seq r) := by
                field_simp [hDr_pos.ne']
            _ ≤ (#(incAct H X x) : ℝ) * (η / D_seq r) :=
                mul_le_mul_of_nonneg_right hcard_ge (by positivity)
        linarith
      · rw [propInd_pos hxg]
        have hp1 : (1 - q_seq r) ^ #(incAct H X x) ≤ 1 :=
          pow_le_one₀ (by linarith [hq1_all r]) (by linarith [hq0_all r])
        linarith [Real.exp_nonneg (-(3 / 4 : ℝ) * η)]
    · have hnot : (fun σ : Finset V → Bool ↦ propInd (x ∈ nextVerts H X σ)) = fun _ ↦ 0 :=
        funext fun σ ↦ propInd_neg fun h ↦ hxX (nextVerts_subset H X σ h)
      change roundExpect (q_seq r) (fun σ ↦ propInd (x ∈ nextVerts H X σ)) ≤ _
      rw [hnot, roundExpect_const, propInd_neg hxX, mul_zero, zero_add]; exact propInd_nonneg _
  have hexp_le1 : Real.exp (-(3 / 4 : ℝ) * η) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hsum_pr_nn : 0 ≤ ∑ i ∈ Finset.range r, probSeq A B δ i :=
    Finset.sum_nonneg fun i _ ↦ probSeq_nonneg hA0 hB0 hδ0.le i
  have hexp_add : -(3 / 4 : ℝ) * η + -(3 / 4 : ℝ) * (r : ℝ) * η =
      -(3 / 4 : ℝ) * ((r + 1 : ℕ) : ℝ) * η := by push_cast; ring
  dsimp only [nibbleExpect]
  have h1 : nibbleExpect q_seq r (fun ω ↦
      roundExpect (q_seq r) (fun σ ↦ propInd (x ∈ activeVerts H (r + 1) (ω, σ)))) ≤
      Real.exp (-(3 / 4 : ℝ) * η) *
        (Real.exp (-(3 / 4 : ℝ) * (r : ℝ) * η) + ∑ i ∈ Finset.range r, probSeq A B δ i) +
      probSeq A B δ r := by
    refine (nibbleExpect_mono hq0_all hq1_all r hpt).trans ?_
    rw [nibbleExpect_add, nibbleExpect_const_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left (ih_surv x) (Real.exp_nonneg _)) (ih_good x)
  have h2 : Real.exp (-(3 / 4 : ℝ) * η) * Real.exp (-(3 / 4 : ℝ) * (r : ℝ) * η) +
      (∑ i ∈ Finset.range r, probSeq A B δ i + probSeq A B δ r) =
      Real.exp (-(3 / 4 : ℝ) * ((r + 1 : ℕ) : ℝ) * η) +
        ∑ i ∈ Finset.range (r + 1), probSeq A B δ i := by
    rw [← Real.exp_add, hexp_add, Finset.sum_range_succ]
  linarith [mul_le_mul_of_nonneg_right hexp_le1 hsum_pr_nn]

private lemma nibble_step_waste {t : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    {H : UniformHypergraph t V} {D δ L_tot η E_max : ℝ} {r : ℕ}
    (hD : 0 < D) (hδ1 : δ ≤ 1) (hη0 : 0 < η) (hE_eq : E_max = Real.exp ((t : ℝ) * L_tot))
    (hdeg : ∀ v : V, (1 - δ) * D ≤ (H.degree v : ℝ) ∧ (H.degree v : ℝ) ≤ (1 + δ) * D)
    {D_seq q_seq : ℕ → ℝ} (hDr_pos : 0 < D_seq r) (hD_le_r : D ≤ E_max * D_seq r)
    (hqr_eq : q_seq r = η / D_seq r) (hq0_all : ∀ s, 0 ≤ q_seq s) (hq1_all : ∀ s, q_seq s ≤ 1)
    (ih_waste : ∀ y : V, nibbleExpect q_seq r (fun ω ↦ propInd (y ∈ accWaste H r ω)) ≤
      (r : ℝ) * (4 * (t : ℝ) * Real.exp (2 * (t : ℝ) * L_tot) * η ^ 2))
    (x : V) : nibbleExpect q_seq (r + 1) (fun ω ↦ propInd (x ∈ accWaste H (r + 1) ω)) ≤
      ((r + 1 : ℕ) : ℝ) * (4 * (t : ℝ) * Real.exp (2 * (t : ℝ) * L_tot) * η ^ 2) := by
  let stepW := 4 * (t : ℝ) * Real.exp (2 * (t : ℝ) * L_tot) * η ^ 2
  have hDq_sq : D ^ 2 * (q_seq r) ^ 2 ≤ Real.exp (2 * (t : ℝ) * L_tot) * η ^ 2 := by
    have hDq : D * q_seq r ≤ E_max * η := by
      rw [hqr_eq]; exact (mul_le_mul_of_nonneg_right hD_le_r (by positivity)).trans_eq
        (by field_simp [hDr_pos.ne'])
    calc D ^ 2 * (q_seq r) ^ 2 ≤ (E_max * η) ^ 2 := (mul_pow _ _ _).symm.trans_le
          (pow_le_pow_left₀ (mul_nonneg hD.le (hq0_all r)) hDq 2)
      _ = Real.exp (2 * (t : ℝ) * L_tot) * η ^ 2 := by
          rw [mul_pow, hE_eq, ← Real.exp_nat_mul]; congr 2; push_cast; ring
  have hptW : ∀ ω : NibbleSpace (Finset V) r,
      roundExpect (q_seq r) (fun σ ↦ propInd (x ∈ accWaste H (r + 1) (ω, σ))) ≤
      propInd (x ∈ accWaste H r ω) + stepW := fun ω ↦ by
    have hind_u : ∀ σ, propInd (x ∈ accWaste H (r + 1) (ω, σ)) ≤
        propInd (x ∈ accWaste H r ω) + propInd (x ∈ roundWaste H (activeVerts H r ω) σ) :=
      fun σ ↦ by simpa only [accWaste, Finset.mem_union] using
        propInd_or_le (x ∈ accWaste H r ω) (x ∈ roundWaste H (activeVerts H r ω) σ)
    have h1 := (roundExpect_mono (hq0_all r) (hq1_all r) hind_u).trans_eq
      (by rw [roundExpect_add, roundExpect_const])
    have hw := roundWaste_prob_le hD hδ1 (hq0_all r) (hq1_all r) hdeg (activeVerts H r ω) x
    have h2 := mul_le_mul_of_nonneg_left hDq_sq (show 0 ≤ 4 * (t : ℝ) by positivity)
    dsimp only [stepW]; linarith
  dsimp only [nibbleExpect]
  have hw1 := (nibbleExpect_mono hq0_all hq1_all r hptW).trans_eq
    (by rw [nibbleExpect_add, nibbleExpect_const])
  linarith [ih_waste x, show (r : ℝ) * stepW + stepW = ((r + 1 : ℕ) : ℝ) * stepW by push_cast; ring]

private lemma exists_nibble_schedule (t : ℕ) {μ' : ℝ} (hμ'0 : 0 < μ') (hμ'1 : μ' ≤ 1) :
    ∃ (L_tot η : ℝ) (T : ℕ), 0 < L_tot ∧ 0 < η ∧ (T : ℝ) * η = L_tot ∧
      Real.exp (-(3 / 4 : ℝ) * L_tot) ≤ μ' / 3 ∧ 10 * (t : ℝ) * η ≤ 1 ∧
      (T : ℝ) * (4 * (t : ℝ) * Real.exp (2 * (t : ℝ) * L_tot) * η ^ 2) ≤ μ' / 3 := by
  let L_tot : ℝ := (4 / 3 : ℝ) * Real.log (3 / μ') + 1
  have hlog_pos : 0 < Real.log (3 / μ') :=
    Real.log_pos (by linarith [div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 3) hμ'0 hμ'1])
  have hL_pos : 0 < L_tot := by positivity
  have hexp_L : Real.exp (-(3 / 4 : ℝ) * L_tot) ≤ μ' / 3 := by
    calc Real.exp (-(3 / 4 : ℝ) * L_tot)
        ≤ Real.exp (-Real.log (3 / μ')) := Real.exp_le_exp.mpr (by dsimp only [L_tot]; linarith)
      _ = μ' / 3 := by rw [Real.exp_neg, Real.exp_log (by positivity), inv_div]
  let T_bound : ℝ := max (10 * (t : ℝ) * L_tot)
    (12 * (t : ℝ) * L_tot ^ 2 * Real.exp (2 * (t : ℝ) * L_tot) / μ')
  let T : ℕ := Nat.ceil T_bound + 1
  have hT_pos : 0 < (T : ℝ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le _)
  have hT_gt : T_bound < (T : ℝ) := by dsimp only [T]; push_cast; linarith [Nat.le_ceil T_bound]
  let η : ℝ := L_tot / (T : ℝ)
  refine ⟨L_tot, η, T, hL_pos, div_pos hL_pos hT_pos, mul_div_cancel₀ L_tot hT_pos.ne', hexp_L,
    ?_, ?_⟩
  · dsimp only [η]; rw [← mul_div_assoc, div_le_one hT_pos]; exact (le_max_left _ _).trans hT_gt.le
  · rw [show (T : ℝ) * (4 * (t : ℝ) * Real.exp (2 * (t : ℝ) * L_tot) * η ^ 2) =
      (4 * (t : ℝ) * L_tot ^ 2 * Real.exp (2 * (t : ℝ) * L_tot)) / (T : ℝ) by
        dsimp only [η]; field_simp [hT_pos.ne'], div_le_iff₀ hT_pos]
    linarith [(div_le_iff₀ hμ'0).mp ((le_max_right _ _).trans hT_gt.le)]

private lemma exists_nearPerfectMatching_of_two_le {t : ℕ} (ht : 2 ≤ t) {μ : ℝ} (hμ : 0 < μ) :
    ∃ D₀ > 0, ∃ δ > 0,
      ∀ {V : Type*} [Fintype V] [DecidableEq V] {D : ℝ} (H : UniformHypergraph t V),
        D₀ ≤ D →
        (∀ v : V, (1 - δ) * D ≤ (H.degree v : ℝ) ∧ (H.degree v : ℝ) ≤ (1 + δ) * D) →
        (∀ u v : V, u ≠ v → (H.codegree {u, v} : ℝ) ≤ δ * D) →
        ∃ M : Finset (Finset V), M ⊆ H.edges ∧ (M : Set (Finset V)).PairwiseDisjoint id ∧
          ((Finset.univ \ M.biUnion id).card : ℝ) ≤ μ * (Fintype.card V : ℝ) := by
  have ht2 : (2 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
  let μ' : ℝ := min μ 1; have hμ'0 : 0 < μ' := lt_min hμ zero_lt_one
  obtain ⟨L_tot, η, T, hL_pos, hη0, hTη, hexp_L, hηt, hη_waste⟩ :=
    exists_nibble_schedule t hμ'0 (min_le_right μ 1)
  let E_max : ℝ := Real.exp ((t : ℝ) * L_tot)
  have hE1 : 1 ≤ E_max := Real.one_le_exp (by positivity)
  let K₁ : ℝ := 3 * (t : ℝ) ^ 2 * E_max; have hK0 : 0 ≤ K₁ := by positivity
  let θ : ℝ := 1 / (8 * (2 : ℝ) ^ T * (3 * K₁ + 2)); have hθ0 : 0 < θ := by positivity
  have hθ_prod : (2 : ℝ) ^ T * (3 * K₁ + 2) * θ = 1 / 8 := by
    have h3K_ne : 3 * K₁ + 2 ≠ 0 := by positivity
    dsimp only [θ]; field_simp [h3K_ne]
  have h2T_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ T := one_le_pow₀ (by norm_num)
  have hθ_le : θ ≤ 1 / 8 := by
    nlinarith [mul_le_mul_of_nonneg_right (show 1 ≤ (2 : ℝ) ^ T * (3 * K₁ + 2) by nlinarith) hθ0.le]
  have hKθ : K₁ * θ ≤ 1 / 4 := by
    have hK_le : K₁ ≤ (2 : ℝ) ^ T * (3 * K₁ + 2) := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right hK_le hθ0.le]
  let A : ℝ := 1 + 1 / θ; have hA1 : 1 ≤ A := by dsimp only [A]; linarith [div_pos one_pos hθ0]
  let B : ℝ := 4 * (t : ℝ) ^ 2 * E_max ^ 3 / θ ^ 2; have hB0 : 0 < B := by positivity
  let probDen : ℝ := (T : ℝ) ^ 2 * A ^ T * B + 1; have hprobDen_pos : 0 < probDen := by positivity
  refine ⟨max (4 * E_max) (1 / θ), lt_of_lt_of_le (by positivity) (le_max_left _ _),
    min θ ((μ' / 3) / probDen), lt_min hθ0 (by positivity), fun {V} _ _ {D} H hD0_le hdeg hcod ↦ ?_⟩
  have hD0_E : 4 * E_max ≤ D := (le_max_left _ _).trans hD0_le
  have hD : 0 < D := lt_of_lt_of_le (by positivity) hD0_E
  have hinvD : 1 / D ≤ θ := (div_le_iff₀ hD).mpr
    (((div_le_iff₀ hθ0).mp ((le_max_right _ _).trans hD0_le)).trans_eq (mul_comm _ _))
  let δ := min θ ((μ' / 3) / probDen); have hδ0 : 0 < δ := lt_min hθ0 (by positivity)
  have hδ_le_θ : δ ≤ θ := min_le_left _ _
  let D_seq (s : ℕ) : ℝ := D * Real.exp (-((t - 1 : ℕ) : ℝ) * (s : ℝ) * η)
  let q_seq (s : ℕ) : ℝ := if s < T then η / D_seq s else 0
  have hD_bound : ∀ s ≤ T, D ≤ E_max * D_seq s ∧ 4 ≤ D_seq s := fun s hsT ↦ by
    have ht1_le : ((t - 1 : ℕ) : ℝ) ≤ (t : ℝ) := by exact_mod_cast Nat.sub_le t 1
    have hs_le : ((t - 1 : ℕ) : ℝ) * (s : ℝ) * η ≤ (t : ℝ) * L_tot := by
      rw [← hTη, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul ht1_le (by exact_mod_cast hsT) (Nat.cast_nonneg s) (Nat.cast_nonneg t)) hη0.le
    have hexp_prod : 1 ≤ E_max * Real.exp (-((t - 1 : ℕ) : ℝ) * (s : ℝ) * η) := by
      dsimp only [E_max]; rw [← Real.exp_add]; exact Real.one_le_exp (by linarith)
    have h1 : D ≤ E_max * D_seq s := by
      dsimp only [D_seq]; nlinarith [mul_le_mul_of_nonneg_left hexp_prod hD.le]
    exact ⟨h1, le_of_mul_le_mul_left (show E_max * 4 ≤ E_max * D_seq s by linarith)
      (Real.exp_pos _)⟩
  have hq_bounds : ∀ s, 0 ≤ q_seq s ∧ q_seq s ≤ 1 := fun s ↦ by
    dsimp only [q_seq]; split_ifs with hs
    · have hDs4 := (hD_bound s hs.le).2
      exact ⟨by positivity, (div_le_one (by linarith)).mpr (by nlinarith)⟩
    · exact ⟨le_rfl, zero_le_one⟩
  have hq0_all : ∀ s, 0 ≤ q_seq s := fun s ↦ (hq_bounds s).1
  have hq1_all : ∀ s, q_seq s ≤ 1 := fun s ↦ (hq_bounds s).2
  have hind_rounds : ∀ r ≤ T,
      (∀ x : V, nibbleExpect q_seq r (fun ω ↦
        propInd (¬ degGood H (activeVerts H r ω) (D_seq r) (epsSeq K₁ θ r) x)) ≤
          probSeq A B δ r) ∧
      (∀ x : V, nibbleExpect q_seq r (fun ω ↦ propInd (x ∈ activeVerts H r ω)) ≤
        Real.exp (-(3 / 4 : ℝ) * (r : ℝ) * η) + ∑ i ∈ Finset.range r, probSeq A B δ i) ∧
      (∀ x : V, nibbleExpect q_seq r (fun ω ↦ propInd (x ∈ accWaste H r ω)) ≤
        (r : ℝ) * (4 * (t : ℝ) * Real.exp (2 * (t : ℝ) * L_tot) * η ^ 2)) := by
    intro r hrT; induction r with
    | zero =>
      refine ⟨fun x ↦ ?_, fun x ↦ ?_, fun x ↦ ?_⟩
      · dsimp only [nibbleExpect, probSeq]
        have hg0 : degGood H (activeVerts H 0 PUnit.unit) (D_seq 0) (epsSeq K₁ θ 0) x := fun _ ↦ by
          have heq : incAct H (activeVerts H 0 PUnit.unit) x = H.incEdges x := by
            ext e; simp [incAct, actEdges, activeVerts, mem_incEdges_iff]
          rw [heq, ← degree_def, show D_seq 0 = D by simp [D_seq]]; dsimp only [epsSeq]
          exact abs_le.mpr ⟨by nlinarith [(hdeg x).1], by nlinarith [(hdeg x).2]⟩
        rw [propInd_neg (not_not.mpr hg0)]
      · dsimp only [nibbleExpect, activeVerts]; rw [propInd_pos (Finset.mem_univ x)]; simp
      · dsimp only [nibbleExpect, accWaste]; rw [propInd_neg (Finset.notMem_empty x)]; simp
    | succ r ih =>
      obtain ⟨ih1, ih2, ih3⟩ := ih (Nat.le_of_succ_le hrT)
      obtain ⟨hD_le_r, hDr4⟩ := hD_bound r (Nat.le_of_succ_le hrT)
      obtain ⟨hD_le_r1, hDr1_4⟩ := hD_bound (r + 1) hrT
      have hqr_eq : q_seq r = η / D_seq r := by
        dsimp only [q_seq]; exact ite_eq_left_iff.mpr fun h' ↦ (h' hrT).elim
      have hDnext_eq : D_seq (r + 1) = D_seq r * Real.exp (-(((t - 1 : ℕ) : ℝ) * η)) := by
        dsimp only [D_seq]; rw [Nat.cast_add, Nat.cast_one]
        rw [show -((t - 1 : ℕ) : ℝ) * ((r : ℝ) + 1) * η =
          (-((t - 1 : ℕ) : ℝ) * (r : ℝ) * η) + (-(((t - 1 : ℕ) : ℝ) * η)) by ring, Real.exp_add]
        ring
      have hε_r : epsSeq K₁ θ r ≤ 1 / 4 := by
        have hpow : (2 : ℝ) ^ r ≤ (2 : ℝ) ^ T :=
          pow_le_pow_right₀ (by norm_num) (Nat.le_of_succ_le hrT)
        calc epsSeq K₁ θ r ≤ (2 : ℝ) ^ r * (3 * K₁ + 2) * θ := epsSeq_upper hK0 hθ0.le r
          _ ≤ (2 : ℝ) ^ T * (3 * K₁ + 2) * θ :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hpow (by positivity)) hθ0.le
          _ ≤ 1 / 4 := by linarith
      exact ⟨nibble_step_good ht hD hδ0 hδ_le_θ hinvD hη0 hηt hE1 rfl hθ0 hθ_le hKθ rfl rfl
          hdeg hcod hDr4 hD_le_r hDr1_4 hD_le_r1 hqr_eq hDnext_eq hq0_all hq1_all hε_r ih1,
        nibble_step_surv ht hδ0 hη0 hηt (zero_le_one.trans hA1) hB0.le hDr4 hqr_eq hq0_all hq1_all
          hε_r ih1 ih2,
        nibble_step_waste hD (hδ_le_θ.trans (hθ_le.trans (by norm_num))) hη0 rfl hdeg
          (by linarith) hD_le_r hqr_eq hq0_all hq1_all ih3⟩
  obtain ⟨_, hsurv_T, hwaste_T⟩ := hind_rounds T le_rfl
  have hsum_pr_T : ∑ i ∈ Finset.range T, probSeq A B δ i ≤ μ' / 3 := by
    have hδ_le_p : δ ≤ (μ' / 3) / probDen := min_le_right θ ((μ' / 3) / probDen)
    have hδ_prob : probDen * δ ≤ μ' / 3 :=
      (mul_comm probDen δ).trans_le ((le_div_iff₀ hprobDen_pos).mp hδ_le_p)
    have hsub_eq : (T : ℝ) * ((T : ℝ) * A ^ T * B * δ) = probDen * δ - δ := by
      dsimp only [probDen]; ring
    calc ∑ i ∈ Finset.range T, probSeq A B δ i
        ≤ ∑ _i ∈ Finset.range T, probSeq A B δ T := Finset.sum_le_sum fun i hi ↦
          probSeq_mono hA1 hB0.le hδ0.le (Finset.mem_range.mp hi).le
      _ = (T : ℝ) * probSeq A B δ T := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ (T : ℝ) * ((T : ℝ) * A ^ T * B * δ) :=
          mul_le_mul_of_nonneg_left (probSeq_upper hA1 hB0.le hδ0.le T) (Nat.cast_nonneg T)
      _ ≤ μ' / 3 := by linarith only [hsub_eq, hδ_prob, hδ0]
  have huncov_exp : nibbleExpect q_seq T
      (fun ω ↦ ((Finset.univ \ (accMatching H T ω).biUnion id).card : ℝ)) ≤
        μ * (Fintype.card V : ℝ) := by
    have hcard_le : ∀ ω : NibbleSpace (Finset V) T,
        ((Finset.univ \ (accMatching H T ω).biUnion id).card : ℝ) ≤
          ∑ x : V, (propInd (x ∈ activeVerts H T ω) + propInd (x ∈ accWaste H T ω)) := fun ω ↦ by
      have hfilter : Finset.univ \ (accMatching H T ω).biUnion id =
          Finset.univ.filter (· ∈ Finset.univ \ (accMatching H T ω).biUnion id) := by
        rw [Finset.filter_mem_eq_inter, Finset.univ_inter]
      rw [hfilter, card_filter_eq_sum_propInd]
      exact Finset.sum_le_sum fun x _ ↦ (propInd_mono fun hx ↦ Finset.mem_union.mp
        (uncovered_subset_activeVerts_union_accWaste H T ω hx)).trans (propInd_or_le _ _)
    have hexp_sum : nibbleExpect q_seq T
        (fun ω ↦ ∑ x : V, (propInd (x ∈ activeVerts H T ω) + propInd (x ∈ accWaste H T ω))) =
        ∑ x : V, (nibbleExpect q_seq T (fun ω ↦ propInd (x ∈ activeVerts H T ω)) +
          nibbleExpect q_seq T (fun ω ↦ propInd (x ∈ accWaste H T ω))) := by
      rw [nibbleExpect_sum q_seq T Finset.univ
        (fun x ω ↦ propInd (x ∈ activeVerts H T ω) + propInd (x ∈ accWaste H T ω))]
      exact Finset.sum_congr rfl fun x _ ↦ nibbleExpect_add q_seq T _ _
    calc nibbleExpect q_seq T (fun ω ↦ ((Finset.univ \ (accMatching H T ω).biUnion id).card : ℝ))
        ≤ ∑ x : V, (nibbleExpect q_seq T (fun ω ↦ propInd (x ∈ activeVerts H T ω)) +
            nibbleExpect q_seq T (fun ω ↦ propInd (x ∈ accWaste H T ω))) :=
          (nibbleExpect_mono hq0_all hq1_all T hcard_le).trans_eq hexp_sum
      _ ≤ ∑ _x : V, μ := Finset.sum_le_sum fun x _ ↦ by
          have hsx := hsurv_T x
          rw [show -(3 / 4 : ℝ) * (T : ℝ) * η = -(3 / 4 : ℝ) * L_tot by rw [← hTη]; ring] at hsx
          linarith [hwaste_T x, hexp_L, hsum_pr_T, hη_waste, min_le_left μ 1]
      _ = μ * (Fintype.card V : ℝ) := by simp [mul_comm]
  obtain ⟨ω₀, hω₀⟩ := exists_of_nibbleExpect_le hq0_all hq1_all T _ huncov_exp
  exact ⟨accMatching H T ω₀, accMatching_subset_edges H T ω₀,
    pairwiseDisjoint_accMatching H T ω₀, hω₀⟩

/-- **Frankl–Rödl / Pippenger–Spencer near-perfect matching theorem**: for every uniformity `t : ℕ`
and error tolerance `μ > 0`, there exist `D₀ > 0` and `δ > 0` such that any `t`-uniform hypergraph
`H` on a finite vertex type `V` whose vertex degrees lie in `[(1 - δ) D, (1 + δ) D]` for some
`D ≥ D₀` and whose distinct-pair codegrees are at most `δ D` admits a matching `M ⊆ H.edges`
covering all but at most `μ |V|` vertices. -/
theorem exists_nearPerfectMatching_of_nearlyRegular (t : ℕ) {μ : ℝ} (hμ : 0 < μ) :
    ∃ D₀ > 0, ∃ δ > 0,
      ∀ {V : Type*} [Fintype V] [DecidableEq V] {D : ℝ} (H : UniformHypergraph t V),
        D₀ ≤ D →
        (∀ v : V, (1 - δ) * D ≤ (H.degree v : ℝ) ∧ (H.degree v : ℝ) ≤ (1 + δ) * D) →
        (∀ u v : V, u ≠ v → (H.codegree {u, v} : ℝ) ≤ δ * D) →
        ∃ M : Finset (Finset V), M ⊆ H.edges ∧ (M : Set (Finset V)).PairwiseDisjoint id ∧
          ((Finset.univ \ M.biUnion id).card : ℝ) ≤ μ * (Fintype.card V : ℝ) := by
  by_cases ht1 : t ≤ 1
  · refine ⟨3, by norm_num, 1 / 2, by norm_num, fun {V} _ _ {_} H hD hdeg _ ↦ ?_⟩
    by_cases hV : Nonempty V
    · obtain ⟨v⟩ := hV
      have hdeg_le : (H.degree v : ℝ) ≤ 1 := by exact_mod_cast degree_le_one_of_t_le_one ht1 H v
      linarith [(hdeg v).1]
    · rw [not_nonempty_iff] at hV
      exact ⟨∅, Finset.empty_subset _, by simp, by simp [Fintype.card_eq_zero]⟩
  · exact exists_nearPerfectMatching_of_two_le (by omega) hμ

/-- **Matching-cardinality form of the Frankl–Rödl theorem**: for every uniformity `t : ℕ` and
`μ > 0`, there exist `D₀ > 0` and `δ > 0` such that any nearly `D`-regular `t`-uniform hypergraph
`H` (`D ≥ D₀`) with distinct-pair codegrees at most `δ D` contains a matching `M ⊆ H.edges`
satisfying `(1 - μ) * |V| ≤ t * #M`. -/
theorem exists_matching_card_ge_of_nearlyRegular (t : ℕ) {μ : ℝ} (hμ : 0 < μ) :
    ∃ D₀ > 0, ∃ δ > 0,
      ∀ {V : Type*} [Fintype V] [DecidableEq V] {D : ℝ} (H : UniformHypergraph t V),
        D₀ ≤ D →
        (∀ v : V, (1 - δ) * D ≤ (H.degree v : ℝ) ∧ (H.degree v : ℝ) ≤ (1 + δ) * D) →
        (∀ u v : V, u ≠ v → (H.codegree {u, v} : ℝ) ≤ δ * D) →
        ∃ M : Finset (Finset V), M ⊆ H.edges ∧ (M : Set (Finset V)).PairwiseDisjoint id ∧
          (1 - μ) * (Fintype.card V : ℝ) ≤ (t : ℝ) * (M.card : ℝ) := by
  obtain ⟨D₀, hD₀, δ, hδ, hfr⟩ := exists_nearPerfectMatching_of_nearlyRegular t hμ
  refine ⟨D₀, hD₀, δ, hδ, fun {V} _ _ {_} H hD hdeg hcod ↦ ?_⟩
  obtain ⟨M, hM, hdisj, huncov⟩ := hfr H hD hdeg hcod
  have hcast : ((Finset.univ \ M.biUnion id).card : ℝ) =
      (Fintype.card V : ℝ) - (t : ℝ) * (M.card : ℝ) := by
    rw [card_sdiff_biUnion_of_pairwiseDisjoint hM hdisj,
      Nat.cast_sub (mul_card_le_card_of_pairwiseDisjoint hM hdisj), Nat.cast_mul]
  exact ⟨M, hM, hdisj, by linarith⟩

/-- **Near-perfect matchings in regular linear uniform hypergraphs**: for every uniformity `t : ℕ`
and `μ > 0`, there exists `d₀ ≥ 1` such that every finite `d`-regular linear `t`-uniform hypergraph
with `d ≥ d₀` admits a matching covering all but at most `μ |V|` vertices. -/
theorem exists_nearPerfectMatching_of_regular_isLinear (t : ℕ) {μ : ℝ} (hμ : 0 < μ) :
    ∃ d₀ : ℕ, 1 ≤ d₀ ∧
      ∀ {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ} (H : UniformHypergraph t V),
        d₀ ≤ d → H.IsLinear → (∀ v : V, H.degree v = d) →
        ∃ M : Finset (Finset V), M ⊆ H.edges ∧ (M : Set (Finset V)).PairwiseDisjoint id ∧
          ((Finset.univ \ M.biUnion id).card : ℝ) ≤ μ * (Fintype.card V : ℝ) := by
  obtain ⟨D₀, hD₀, δ, hδ, hfr⟩ := exists_nearPerfectMatching_of_nearlyRegular t hμ
  refine ⟨Nat.ceil (max D₀ (1 / δ)) + 1, Nat.succ_le_succ (Nat.zero_le _),
    fun {_} _ _ {d} H hd hlin hreg ↦ ?_⟩
  have hd0 : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
  have hd_real : max D₀ (1 / δ) ≤ (d : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (Nat.le_succ _).trans hd)
  have h1_δd : 1 ≤ δ * (d : ℝ) :=
    ((div_le_iff₀ hδ).mp ((le_max_right _ _).trans hd_real)).trans_eq (mul_comm _ _)
  refine hfr (D := (d : ℝ)) H ((le_max_left _ _).trans hd_real) (fun v ↦ ?_) (fun u v huv ↦ ?_)
  · rw [hreg v]; exact ⟨by nlinarith, by nlinarith⟩
  · exact (show (H.codegree {u, v} : ℝ) ≤ 1 by
      exact_mod_cast codegree_pair_le_one_of_isLinear hlin huv).trans h1_δd

/-- **Joint intended-domain non-vacuity witness**: for every uniformity `t ≥ 2` and error tolerance
`μ ∈ (0, 1)`, the thresholds `(D₀, δ)` produced by `exists_nearPerfectMatching_of_nearlyRegular`
are jointly inhabited by a nonempty finite `t`-uniform hypergraph `H` on `Fin n` (`n ≥ 1`), and any
matching `M` satisfying the Frankl–Rödl conclusion on `H` is nonempty. -/
theorem exists_nearlyRegular_matching_witness {t : ℕ} (ht : 2 ≤ t) {μ : ℝ}
    (hμ0 : 0 < μ) (hμ1 : μ < 1) :
    ∃ (D₀ δ : ℝ) (n : ℕ) (D : ℝ) (H : UniformHypergraph t (Fin n))
      (M : Finset (Finset (Fin n))),
      0 < D₀ ∧ 0 < δ ∧ 1 ≤ n ∧ H.edges.Nonempty ∧ D₀ ≤ D ∧
      (∀ v : Fin n, (1 - δ) * D ≤ (H.degree v : ℝ) ∧ (H.degree v : ℝ) ≤ (1 + δ) * D) ∧
      (∀ u v : Fin n, u ≠ v → (H.codegree {u, v} : ℝ) ≤ δ * D) ∧
      M.Nonempty ∧ M ⊆ H.edges ∧ (M : Set (Finset (Fin n))).PairwiseDisjoint id ∧
      ((Finset.univ \ M.biUnion id).card : ℝ) ≤ μ * (Fintype.card (Fin n) : ℝ) := by
  obtain ⟨D₀, hD₀, δ, hδ, hfr⟩ := exists_nearPerfectMatching_of_nearlyRegular.{0} t hμ0
  let d : ℕ := Nat.ceil (max D₀ (1 / δ)) + 1
  obtain ⟨n, H, hn1, hH_ne, hlin, hreg, _⟩ :=
    exists_regular_linear_uniformHypergraph t d ht (Nat.succ_le_succ (Nat.zero_le _))
  have hd0 : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
  have hd_ge : max D₀ (1 / δ) ≤ (d : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_succ _)
  have hD₀_d : D₀ ≤ (d : ℝ) := (le_max_left _ _).trans hd_ge
  have h1_δd : 1 ≤ δ * (d : ℝ) :=
    ((div_le_iff₀ hδ).mp ((le_max_right _ _).trans hd_ge)).trans_eq (mul_comm _ _)
  have hdeg : ∀ v : Fin n,
      (1 - δ) * (d : ℝ) ≤ (H.degree v : ℝ) ∧ (H.degree v : ℝ) ≤ (1 + δ) * (d : ℝ) := fun v ↦ by
    rw [hreg v]; exact ⟨by nlinarith, by nlinarith⟩
  have hcod : ∀ u v : Fin n, u ≠ v → (H.codegree {u, v} : ℝ) ≤ δ * (d : ℝ) := fun u v huv ↦
    (show (H.codegree {u, v} : ℝ) ≤ 1 by
      exact_mod_cast codegree_pair_le_one_of_isLinear hlin huv).trans h1_δd
  obtain ⟨M, hM, hdisj, huncov⟩ := hfr H hD₀_d hdeg hcod
  have hM_ne : M.Nonempty := by
    by_contra hM_emp; rw [Finset.not_nonempty_iff_eq_empty.mp hM_emp] at huncov
    simp only [Finset.biUnion_empty, Finset.sdiff_empty, Finset.card_univ,
      Fintype.card_fin] at huncov
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
    nlinarith
  exact ⟨D₀, δ, n, (d : ℝ), H, M, hD₀, hδ, hn1, hH_ne, hD₀_d, hdeg, hcod, hM_ne, hM, hdisj, huncov⟩

end MainTheorem

end TauCeti.UniformHypergraph
