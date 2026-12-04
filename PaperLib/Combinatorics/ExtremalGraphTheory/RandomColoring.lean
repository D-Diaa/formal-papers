module

public import PaperLib.Combinatorics.GirthRamseyTheory.BernoulliGraph
public import PaperLib.Combinatorics.HypergraphRegularity.ContainerTransference

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Additive Bernoulli Chernoff Bounds and Random `k`-Coloring Stochastic Dominance

This module provides graph-independent probabilistic tools on finite sets in
`namespace PaperLib.Finset`:

1. **Additive Bernoulli Chernoff tail** (`bernoulliWeight_chernoff_tail`): a two-sided MGF
   Chernoff bound for `Finset.bernoulliWeight` via disjoint-subset moment generating functions.
2. **Random `k`-colorings and conditional stochastic dominance**: product weights
   (`multiColorWeight`), color classes (`multiColorClass`), and color supports (`multiColorSupp`),
   together with exact marginal and conditional Bernoulli distributions (`sum_multiColorWeight`,
   `sum_multiColorWeight_colorSupp`, `sum_multiColorWeight_colorClass_given_supp`) and conditional
   product domination for monotone increasing events across disjoint color classes
   (`sum_multiColorWeight_forall_le`).
-/

public section

open Finset

namespace PaperLib.Finset

/-! ### Section 1: Additive Bernoulli Chernoff Tail -/

section BernoulliChernoff

private lemma exp_le_one_add_add_two_mul_sq {x : ℝ} (hx : x ≤ 1 / 2) :
    Real.exp x ≤ 1 + x + 2 * x ^ 2 := by
  have h1 : (1 - x) * Real.exp x ≤ 1 := by
    have := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-x)) (Real.exp_pos x).le
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at this; linarith
  have h2 : 1 ≤ (1 - x) * (1 + x + 2 * x ^ 2) := by nlinarith [sq_nonneg x]
  exact le_of_mul_le_mul_left (h1.trans h2) (by linarith)

/-- **Additive Bernoulli Chernoff tail**: for `T ⊆ U`, `0 ≤ q ≤ 1`, and any tilt `s ≤ 1 / 2`
(positive for the upper tail, negative for the lower tail),
`P[s * #(T ∩ E) ≥ s * q * #T + t] ≤ exp (2 * q * #T * s ^ 2 - t)`. -/
theorem bernoulliWeight_chernoff_tail {α : Type*} [DecidableEq α] {U T : Finset α}
    (hTU : T ⊆ U) {q s t : ℝ} (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1) (hs : s ≤ 1 / 2) :
    ∑ E ∈ U.powerset.filter (fun E ↦ s * (q * (#T : ℝ)) + t ≤ s * (#(T ∩ E) : ℝ)),
        Finset.bernoulliWeight q U E ≤
      Real.exp (2 * q * (#T : ℝ) * s ^ 2 - t) := by
  have hmgf := TauCeti.UniformHypergraph.sum_bernoulliWeight_disjoint_mgf (empty_subset U)
    (by simpa using hTU) q (Real.exp s)
  simp only [empty_subset, ↓reduceIte, card_empty, pow_zero, one_mul] at hmgf
  have hmarkov : Real.exp (s * (q * (#T : ℝ)) + t) *
      ∑ E ∈ U.powerset.filter (fun E ↦ s * (q * (#T : ℝ)) + t ≤ s * (#(T ∩ E) : ℝ)),
        Finset.bernoulliWeight q U E ≤
      (1 - q + q * Real.exp s) ^ #T := by
    rw [mul_sum, ← hmgf]
    refine (sum_le_sum fun E hE ↦ ?_).trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      fun E _ _ ↦ mul_nonneg (Finset.bernoulliWeight_nonneg hq₀ hq₁ U E) (by positivity))
    rw [mul_comm]
    refine mul_le_mul_of_nonneg_left ?_ (Finset.bernoulliWeight_nonneg hq₀ hq₁ U E)
    rw [← Real.exp_nat_mul]
    exact Real.exp_le_exp.mpr (by linarith [(mem_filter.mp hE).2])
  have hbase : 1 - q + q * Real.exp s ≤ Real.exp (q * (s + 2 * s ^ 2)) := by
    have h1 : 1 - q + q * Real.exp s ≤ 1 + q * (s + 2 * s ^ 2) := by
      nlinarith [exp_le_one_add_add_two_mul_sq hs]
    linarith [Real.add_one_le_exp (q * (s + 2 * s ^ 2))]
  have hpow : (1 - q + q * Real.exp s) ^ #T ≤ Real.exp ((#T : ℝ) * (q * (s + 2 * s ^ 2))) :=
    (pow_le_pow_left₀ (by nlinarith [Real.exp_pos s]) hbase #T).trans_eq
      (by rw [← Real.exp_nat_mul])
  calc ∑ E ∈ U.powerset.filter (fun E ↦ s * (q * (#T : ℝ)) + t ≤ s * (#(T ∩ E) : ℝ)),
          Finset.bernoulliWeight q U E
      ≤ Real.exp (-(s * (q * (#T : ℝ)) + t)) * Real.exp ((#T : ℝ) * (q * (s + 2 * s ^ 2))) := by
        have h := mul_le_mul_of_nonneg_left (hmarkov.trans hpow)
          (Real.exp_pos (-(s * (q * (#T : ℝ)) + t))).le
        rwa [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul] at h
    _ = Real.exp (2 * q * (#T : ℝ) * s ^ 2 - t) := by rw [← Real.exp_add]; congr 1; ring

end BernoulliChernoff

/-! ### Section 2: Random `k`-Colorings and Conditional Stochastic Dominance -/

section MultiColoring

/-- Product weight for an independent coloring `g : ↥U → Option (Fin k)` assigning each color in
`S` probability `r` and `none` probability `1 - #S * r`. -/
noncomputable def multiColorWeight {α : Type*} {k : ℕ} (r : ℝ) (S : Finset (Fin k))
    (U : Finset α) (g : ↥U → Option (Fin k)) : ℝ :=
  ∏ e : ↥U, Option.elim' (1 - (#S : ℝ) * r) (fun _ ↦ r) (g e)

/-- Definitional unfolding of `multiColorWeight`. -/
lemma multiColorWeight_def {α : Type*} {k : ℕ} (r : ℝ) (S : Finset (Fin k))
    (U : Finset α) (g : ↥U → Option (Fin k)) :
    multiColorWeight r S U g =
      ∏ e : ↥U, Option.elim' (1 - (#S : ℝ) * r) (fun _ ↦ r) (g e) := by
  unfold multiColorWeight; rfl

/-- The elements of `U` assigned color `c` under `g : ↥U → Option (Fin k)`. -/
def multiColorClass {α : Type*} [DecidableEq α] {k : ℕ} {U : Finset α}
    (g : ↥U → Option (Fin k)) (c : Fin k) : Finset α :=
  (U.attach.filter fun e ↦ g e = some c).image Subtype.val

/-- Membership characterization for `multiColorClass`. -/
lemma mem_multiColorClass_iff {α : Type*} [DecidableEq α] {k : ℕ} {U : Finset α}
    {g : ↥U → Option (Fin k)} {c : Fin k} {a : α} :
    a ∈ multiColorClass g c ↔ ∃ ha : a ∈ U, g ⟨a, ha⟩ = some c := by
  unfold multiColorClass
  simp only [mem_image, mem_filter, mem_attach, true_and, Subtype.exists]
  exact ⟨fun ⟨b, hb, h, hba⟩ ↦ hba ▸ ⟨hb, h⟩, fun ⟨ha, h⟩ ↦ ⟨a, ha, h, rfl⟩⟩

/-- The support of `g : ↥U → Option (Fin k)`, consisting of elements assigned `some _`. -/
def multiColorSupp {α : Type*} [DecidableEq α] {k : ℕ} {U : Finset α}
    (g : ↥U → Option (Fin k)) : Finset α :=
  (U.attach.filter fun e ↦ (g e).isSome).image Subtype.val

/-- Membership characterization for `multiColorSupp`. -/
lemma mem_multiColorSupp_iff {α : Type*} [DecidableEq α] {k : ℕ} {U : Finset α}
    {g : ↥U → Option (Fin k)} {a : α} :
    a ∈ multiColorSupp g ↔ ∃ ha : a ∈ U, (g ⟨a, ha⟩).isSome := by
  unfold multiColorSupp
  simp only [mem_image, mem_filter, mem_attach, true_and, Subtype.exists]
  exact ⟨fun ⟨b, hb, h, hba⟩ ↦ hba ▸ ⟨hb, h⟩, fun ⟨ha, h⟩ ↦ ⟨a, ha, h, rfl⟩⟩

/-- Nonnegativity of `multiColorWeight` when `0 ≤ r` and `#S * r ≤ 1`. -/
lemma multiColorWeight_nonneg {α : Type*} {k : ℕ} {r : ℝ} {S : Finset (Fin k)} {U : Finset α}
    (hr : 0 ≤ r) (hSr : (#S : ℝ) * r ≤ 1) (g : ↥U → Option (Fin k)) :
    0 ≤ multiColorWeight r S U g := by
  rw [multiColorWeight_def]
  exact prod_nonneg fun e _ ↦ by cases g e <;> [simpa using (sub_nonneg.mpr hSr); exact hr]

private lemma sum_piFinset_prod {ι β : Type*} [Fintype ι] [DecidableEq ι]
    (T : ι → Finset β) (f : ι → β → ℝ) :
    ∑ g ∈ Fintype.piFinset T, ∏ i : ι, f i (g i) = ∏ i : ι, ∑ x ∈ T i, f i x := by
  let e : (∀ i : ι, ↥(T i)) ≃ ↥(Fintype.piFinset T) :=
    { toFun := fun h ↦ ⟨fun i ↦ (h i).1, Fintype.mem_piFinset.mpr fun i ↦ (h i).2⟩
      invFun := fun g i ↦ ⟨g.1 i, (Fintype.mem_piFinset.mp g.2) i⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ Subtype.ext rfl }
  calc ∑ g ∈ Fintype.piFinset T, ∏ i : ι, f i (g i)
      = ∑ g : ↥(Fintype.piFinset T), ∏ i : ι, f i (g.1 i) := (Finset.sum_coe_sort _ _).symm
    _ = ∑ h : (∀ i : ι, ↥(T i)), ∏ i : ι, f i (h i).1 :=
        (Fintype.sum_equiv e _ _ fun _ ↦ rfl).symm
    _ = ∏ i : ι, ∑ x : ↥(T i), f i x.1 := (Fintype.prod_sum fun i (x : ↥(T i)) ↦ f i x.1).symm
    _ = ∏ i : ι, ∑ x ∈ T i, f i x := prod_congr rfl fun i _ ↦ Finset.sum_coe_sort (T i) (f i)

private def colorOpt {k : ℕ} (S : Finset (Fin k)) : Finset (Option (Fin k)) :=
  insert none (S.image some)

private def colorSpace {α : Type*} [DecidableEq α] {k : ℕ} (S : Finset (Fin k)) (U : Finset α) :
    Finset (↥U → Option (Fin k)) :=
  Fintype.piFinset fun _ : ↥U ↦ colorOpt S

private lemma colorSpace_univ {α : Type*} [DecidableEq α] {k : ℕ} (U : Finset α) :
    colorSpace (univ : Finset (Fin k)) U = univ := by
  ext g; simp only [colorSpace, Fintype.mem_piFinset, mem_univ, iff_true]
  intro e; cases h : g e with
  | none => exact mem_insert_self none _
  | some c => exact mem_insert_of_mem (mem_image.mpr ⟨c, mem_univ _, rfl⟩)

private lemma sum_colorSpace_multiColorWeight {α : Type*} [DecidableEq α] {k : ℕ} (r : ℝ)
    (S : Finset (Fin k)) (U : Finset α) :
    ∑ g ∈ colorSpace S U, multiColorWeight r S U g = 1 := by
  simp_rw [multiColorWeight_def]
  rw [colorSpace, sum_piFinset_prod]
  refine prod_eq_one fun _ _ ↦ ?_
  rw [colorOpt, sum_insert (by simp), sum_image (fun _ _ _ _ h ↦ Option.some.inj h)]
  simp only [Option.elim'_none, Option.elim'_some, sum_const, nsmul_eq_mul]; ring

/-- Total probability mass of `multiColorWeight` over all `k`-colorings equals `1`. -/
@[simp]
theorem sum_multiColorWeight {α : Type*} [DecidableEq α] {k : ℕ} (r : ℝ) (U : Finset α) :
    ∑ g : ↥U → Option (Fin k), multiColorWeight r univ U g = 1 := by
  rw [← colorSpace_univ U]; exact sum_colorSpace_multiColorWeight r univ U

/-- The marginal distribution of `multiColorSupp` under a uniform `k`-coloring with total
probability `p` equals `Finset.bernoulliWeight p U`. -/
theorem sum_multiColorWeight_colorSupp {α : Type*} [DecidableEq α] {k : ℕ} (hk : 1 ≤ k)
    (p : ℝ) (U E : Finset α) (hEU : E ⊆ U) :
    ∑ g : ↥U → Option (Fin k) with multiColorSupp g = E,
        multiColorWeight (p / k) univ U g = Finset.bernoulliWeight p U E := by
  let T : ↥U → Finset (Option (Fin k)) := fun e ↦
    if e.1 ∈ E then univ.image some else {none}
  have hmem : ∀ g : ↥U → Option (Fin k),
      multiColorSupp g = E ↔ g ∈ Fintype.piFinset T := fun g ↦ by
    rw [Fintype.mem_piFinset, Finset.ext_iff]
    constructor
    · intro h e; dsimp only [T]
      by_cases he : e.1 ∈ E
      · rw [ite_eq_left he]
        obtain ⟨_, hsome⟩ := mem_multiColorSupp_iff.mp ((h e.1).mpr he)
        cases hx : g e with
        | none => simp [hx] at hsome
        | some c => exact mem_image.mpr ⟨c, mem_univ _, rfl⟩
      · rw [ite_eq_right he, mem_singleton]
        cases hx : g e with
        | none => rfl
        | some _ => exact absurd ((h e.1).mp (mem_multiColorSupp_iff.mpr ⟨e.2, by simp [hx]⟩)) he
    · intro hg x; rw [mem_multiColorSupp_iff]
      constructor
      · rintro ⟨haU, hsome⟩; have h1 := hg ⟨x, haU⟩; dsimp only [T] at h1
        by_contra hnot; rw [ite_eq_right hnot, mem_singleton] at h1; simp [h1] at hsome
      · intro hx; refine ⟨hEU hx, ?_⟩
        have h1 := hg ⟨x, hEU hx⟩; dsimp only [T] at h1; rw [ite_eq_left hx] at h1
        rcases mem_image.mp h1 with ⟨_, _, hc⟩; simp [← hc]
  rw [show univ.filter (fun g : ↥U → Option (Fin k) ↦ multiColorSupp g = E) =
      Fintype.piFinset T by ext g; simp [hmem g]]
  simp_rw [multiColorWeight_def]
  rw [sum_piFinset_prod]
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hterm : ∀ e : ↥U,
      (∑ x ∈ T e, Option.elim' (1 - (#(univ : Finset (Fin k)) : ℝ) * (p / k)) (fun _ ↦ p / k) x) =
      if e.1 ∈ E then p else 1 - p := fun e ↦ by
    dsimp only [T]; split_ifs
    · rw [sum_image fun _ _ _ _ h ↦ Option.some.inj h]
      simp only [Option.elim'_some, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp [hk0]
    · rw [sum_singleton]; simp only [Option.elim'_none, card_univ, Fintype.card_fin]
      field_simp [hk0]
  simp_rw [hterm, Finset.prod_ite, prod_const, Finset.bernoulliWeight_def]
  congr 1
  · congr 1; refine card_bij (fun e _ ↦ e.1) (fun _ h ↦ (mem_filter.mp h).2)
      (fun _ _ _ _ h ↦ Subtype.ext h) fun x hx ↦ ⟨⟨x, hEU hx⟩, mem_filter.mpr ⟨mem_univ _, hx⟩, rfl⟩
  · congr 1; refine card_bij (fun e _ ↦ e.1) (fun e h ↦ mem_sdiff.mpr ⟨e.2, (mem_filter.mp h).2⟩)
      (fun _ _ _ _ h ↦ Subtype.ext h) fun x hx ↦
        ⟨⟨x, (mem_sdiff.mp hx).1⟩, mem_filter.mpr ⟨mem_univ _, (mem_sdiff.mp hx).2⟩, rfl⟩

/-- Conditional on `multiColorSupp g = E`, each color class `multiColorClass g c` has distribution
`Finset.bernoulliWeight (1 / k) E`. -/
theorem sum_multiColorWeight_colorClass_given_supp {α : Type*} [DecidableEq α] {k : ℕ}
    (hk : 1 ≤ k) (p : ℝ) (U E Ec : Finset α) (hEU : E ⊆ U) (hEcE : Ec ⊆ E) (c : Fin k) :
    ∑ g : ↥U → Option (Fin k) with multiColorSupp g = E ∧ multiColorClass g c = Ec,
        multiColorWeight (p / k) univ U g =
      Finset.bernoulliWeight p U E * Finset.bernoulliWeight (1 / k) E Ec := by
  let T : ↥U → Finset (Option (Fin k)) := fun e ↦
    if e.1 ∈ Ec then {some c}
    else if e.1 ∈ E then (univ.filter (· ≠ c)).image some
    else {none}
  have hmem : ∀ g : ↥U → Option (Fin k),
      (multiColorSupp g = E ∧ multiColorClass g c = Ec) ↔ g ∈ Fintype.piFinset T := fun g ↦ by
    rw [Fintype.mem_piFinset, Finset.ext_iff, Finset.ext_iff]
    constructor
    · rintro ⟨hS, hC⟩ e; dsimp only [T]
      by_cases hec : e.1 ∈ Ec
      · rw [ite_eq_left hec, mem_singleton]
        exact (mem_multiColorClass_iff.mp ((hC e.1).mpr hec)).2
      · rw [ite_eq_right hec]
        by_cases he : e.1 ∈ E
        · rw [ite_eq_left he]
          obtain ⟨_, hsome⟩ := mem_multiColorSupp_iff.mp ((hS e.1).mpr he)
          cases hx : g e with
          | none => simp [hx] at hsome
          | some d =>
            refine mem_image.mpr ⟨d, mem_filter.mpr ⟨mem_univ _, fun hdc ↦ hec ((hC e.1).mp ?_)⟩,
              rfl⟩
            exact mem_multiColorClass_iff.mpr ⟨e.2, by simp [hx, hdc]⟩
        · rw [ite_eq_right he, mem_singleton]
          cases hx : g e with
          | none => rfl
          | some _ => exact absurd ((hS e.1).mp (mem_multiColorSupp_iff.mpr ⟨e.2, by simp [hx]⟩)) he
    · intro hg; refine ⟨fun x ↦ ?_, fun x ↦ ?_⟩
      · rw [mem_multiColorSupp_iff]
        refine ⟨fun ⟨haU, hsome⟩ ↦ ?_, fun hx ↦ ⟨hEU hx, ?_⟩⟩
        · have h1 := hg ⟨x, haU⟩; dsimp only [T] at h1
          by_cases hxc : x ∈ Ec
          · exact hEcE hxc
          · by_contra hnx; rw [ite_eq_right hxc, ite_eq_right hnx, mem_singleton] at h1
            simp [h1] at hsome
        · have h1 := hg ⟨x, hEU hx⟩; dsimp only [T] at h1
          by_cases hxc : x ∈ Ec
          · rw [ite_eq_left hxc, mem_singleton] at h1; simp [h1]
          · rw [ite_eq_right hxc, ite_eq_left hx] at h1
            rcases mem_image.mp h1 with ⟨_, _, hc⟩; simp [← hc]
      · rw [mem_multiColorClass_iff]
        refine ⟨fun ⟨haU, hc⟩ ↦ ?_, fun hx ↦ ⟨hEU (hEcE hx), ?_⟩⟩
        · have h1 := hg ⟨x, haU⟩; dsimp only [T] at h1
          by_contra hnxc; rw [ite_eq_right hnxc] at h1
          split_ifs at h1
          · rcases mem_image.mp h1 with ⟨d, hd, hdg⟩
            rw [← hdg] at hc; exact (mem_filter.mp hd).2 (Option.some.inj hc)
          · rw [mem_singleton] at h1; simp [h1] at hc
        · have h1 := hg ⟨x, hEU (hEcE hx)⟩; dsimp only [T] at h1
          rw [ite_eq_left hx, mem_singleton] at h1; exact h1
  rw [show univ.filter (fun g : ↥U → Option (Fin k) ↦
      multiColorSupp g = E ∧ multiColorClass g c = Ec) = Fintype.piFinset T by ext g; simp [hmem g]]
  simp_rw [multiColorWeight_def]
  rw [sum_piFinset_prod]
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hcard_ne : #(univ.filter (· ≠ c)) = k - 1 := by
    have h1 := card_filter_add_card_filter_not (s := (univ : Finset (Fin k))) (p := (· = c))
    rw [card_univ, Fintype.card_fin, show #(univ.filter fun x : Fin k ↦ x = c) = 1 by
      simp [filter_eq']] at h1
    change 1 + #(univ.filter (· ≠ c)) = k at h1; omega
  have hterm : ∀ e : ↥U,
      (∑ x ∈ T e, Option.elim' (1 - (#(univ : Finset (Fin k)) : ℝ) * (p / k)) (fun _ ↦ p / k) x) =
      if e.1 ∈ Ec then p * (1 / k)
      else if e.1 ∈ E then p * (1 - 1 / k) else 1 - p := fun e ↦ by
    dsimp only [T]; split_ifs
    · rw [sum_singleton]; simp only [Option.elim'_some]; ring
    · rw [sum_image fun _ _ _ _ h ↦ Option.some.inj h]
      simp only [Option.elim'_some, sum_const, hcard_ne, nsmul_eq_mul, Nat.cast_sub hk,
        Nat.cast_one]
      field_simp [hk0]
    · rw [sum_singleton]; simp only [Option.elim'_none, card_univ, Fintype.card_fin]
      field_simp [hk0]
  simp_rw [hterm]
  have hprod_split : (∏ e : ↥U, if e.1 ∈ Ec then p * (1 / (k : ℝ))
      else if e.1 ∈ E then p * (1 - 1 / (k : ℝ)) else 1 - p) =
      (p * (1 / (k : ℝ))) ^ #Ec * (p * (1 - 1 / (k : ℝ))) ^ #(E \ Ec) * (1 - p) ^ #(U \ E) := by
    rw [Finset.prod_ite, prod_const, Finset.prod_ite, prod_const, prod_const, mul_assoc]
    have hc1 : #(univ.filter fun e : ↥U ↦ e.1 ∈ Ec) = #Ec :=
      card_bij (fun e _ ↦ e.1) (fun _ h ↦ (mem_filter.mp h).2) (fun _ _ _ _ h ↦ Subtype.ext h)
        fun x hx ↦ ⟨⟨x, hEU (hEcE hx)⟩, mem_filter.mpr ⟨mem_univ _, hx⟩, rfl⟩
    have hc2 : #((univ.filter fun e : ↥U ↦ e.1 ∉ Ec).filter fun e : ↥U ↦ e.1 ∈ E) = #(E \ Ec) :=
      card_bij (fun e _ ↦ e.1)
        (fun _ h ↦ mem_sdiff.mpr ⟨(mem_filter.mp h).2, (mem_filter.mp (mem_filter.mp h).1).2⟩)
        (fun _ _ _ _ h ↦ Subtype.ext h) fun x hx ↦
          ⟨⟨x, hEU (mem_sdiff.mp hx).1⟩, mem_filter.mpr ⟨mem_filter.mpr
            ⟨mem_univ _, (mem_sdiff.mp hx).2⟩, (mem_sdiff.mp hx).1⟩, rfl⟩
    have hc3 : #((univ.filter fun e : ↥U ↦ e.1 ∉ Ec).filter fun e : ↥U ↦ e.1 ∉ E) = #(U \ E) :=
      card_bij (fun e _ ↦ e.1) (fun e h ↦ mem_sdiff.mpr ⟨e.2, (mem_filter.mp h).2⟩)
        (fun _ _ _ _ h ↦ Subtype.ext h) fun x hx ↦
          ⟨⟨x, (mem_sdiff.mp hx).1⟩, mem_filter.mpr ⟨mem_filter.mpr
            ⟨mem_univ _, fun hxc ↦ (mem_sdiff.mp hx).2 (hEcE hxc)⟩, (mem_sdiff.mp hx).2⟩, rfl⟩
    rw [hc1, hc2, hc3]
  rw [hprod_split, Finset.bernoulliWeight_def, Finset.bernoulliWeight_def, mul_pow, mul_pow]
  have hadd : #Ec + #(E \ Ec) = #E := by
    have := card_le_card hEcE; rw [card_sdiff_of_subset hEcE]; omega
  rw [show p ^ #Ec * (1 / (k : ℝ)) ^ #Ec * (p ^ #(E \ Ec) * (1 - 1 / (k : ℝ)) ^ #(E \ Ec)) *
      (1 - p) ^ #(U \ E) =
      (p ^ #Ec * p ^ #(E \ Ec)) * (1 - p) ^ #(U \ E) *
        ((1 / (k : ℝ)) ^ #Ec * (1 - 1 / (k : ℝ)) ^ #(E \ Ec)) by ring, ← pow_add, hadd]

private lemma sum_multiColorWeight_restrict {α : Type*} [DecidableEq α] {k : ℕ} (r : ℝ)
    (S : Finset (Fin k)) (U : Finset α) (P : Finset α → Prop) [DecidablePred P] :
    ∑ g : ↥U → Option (Fin k) with ∀ c ∈ S, P (multiColorClass g c),
        multiColorWeight r univ U g =
      ∑ h ∈ (colorSpace S U).filter (fun h ↦ ∀ c ∈ S, P (multiColorClass h c)),
        multiColorWeight r S U h := by
  let proj : Option (Fin k) → Option (Fin k) := fun x ↦
    match x with | none => none | some c => if c ∈ S then some c else none
  have hproj_mem : ∀ g : ↥U → Option (Fin k), proj ∘ g ∈ colorSpace S U := fun g ↦ by
    rw [colorSpace, Fintype.mem_piFinset]; intro e; dsimp only [Function.comp_apply, proj, colorOpt]
    cases g e with
    | none => exact mem_insert_self none _
    | some c =>
      dsimp only
      by_cases hc : c ∈ S
      · rw [ite_eq_left hc]; exact mem_insert_of_mem (mem_image.mpr ⟨c, hc, rfl⟩)
      · rw [ite_eq_right hc]; exact mem_insert_self none _
  have hcls : ∀ (g : ↥U → Option (Fin k)) (c : Fin k), c ∈ S →
      multiColorClass (proj ∘ g) c = multiColorClass g c := fun g c hc ↦ by
    ext a; rw [mem_multiColorClass_iff, mem_multiColorClass_iff]
    refine exists_congr fun ha ↦ ?_
    dsimp only [Function.comp_apply, proj]
    cases g ⟨a, ha⟩ with
    | none => simp
    | some d =>
      by_cases hd : d ∈ S
      · simp [hd]
      · simp only [hd, ↓reduceIte, Option.some.injEq, false_iff, reduceCtorEq]
        rintro rfl; exact hd hc
  have hfib_sum : ∀ y ∈ colorOpt S,
      ∑ x ∈ univ.filter (fun x : Option (Fin k) ↦ proj x = y),
        Option.elim' (1 - (#(univ : Finset (Fin k)) : ℝ) * r) (fun _ ↦ r) x =
      Option.elim' (1 - (#S : ℝ) * r) (fun _ ↦ r) y := fun y hy ↦ by
    cases y with
    | none =>
      have hf : univ.filter (fun x : Option (Fin k) ↦ proj x = none) =
          insert none ((univ.filter fun c : Fin k ↦ c ∉ S).image some) := by
        ext x; simp only [mem_filter, mem_univ, true_and, mem_insert, mem_image]
        cases x with
        | none => simp [proj]
        | some c => by_cases hc : c ∈ S <;> simp [proj, hc]
      rw [hf, sum_insert (by simp), sum_image (fun _ _ _ _ h ↦ Option.some.inj h)]
      simp only [Option.elim'_none, Option.elim'_some, sum_const, nsmul_eq_mul]
      have hcard : #(univ.filter fun c : Fin k ↦ c ∉ S) = k - #S := by
        have h1 := card_filter_add_card_filter_not (s := (univ : Finset (Fin k))) (p := (· ∈ S))
        rw [card_univ, Fintype.card_fin, show univ.filter (· ∈ S) = S by ext; simp] at h1; omega
      rw [hcard, card_univ, Fintype.card_fin, Nat.cast_sub (by simpa using card_le_univ S)]; ring
    | some d =>
      have hd : d ∈ S := by
        rcases mem_insert.mp hy with h | h
        · cases h
        · rcases mem_image.mp h with ⟨c, hc, hEq⟩; exact Option.some.inj hEq ▸ hc
      have hf : univ.filter (fun x : Option (Fin k) ↦ proj x = some d) = {some d} := by
        ext x; simp only [mem_filter, mem_univ, true_and, mem_singleton]
        cases x with
        | none => simp [proj]
        | some c =>
          by_cases hc : c ∈ S
          · simp [proj, hc]
          · simp only [proj, hc, ↓reduceIte, Option.some.injEq, false_iff, reduceCtorEq]
            rintro rfl; exact hc hd
      rw [hf, sum_singleton]; simp
  have hsplit : ∀ h ∈ colorSpace S U,
      ∑ g ∈ univ.filter (fun g : ↥U → Option (Fin k) ↦ proj ∘ g = h),
        (if ∀ c ∈ S, P (multiColorClass g c) then multiColorWeight r univ U g else 0) =
      if ∀ c ∈ S, P (multiColorClass h c) then multiColorWeight r S U h else 0 := fun h hh ↦ by
    have heq : ∀ g ∈ univ.filter (fun g : ↥U → Option (Fin k) ↦ proj ∘ g = h),
        (∀ c ∈ S, P (multiColorClass g c)) ↔ (∀ c ∈ S, P (multiColorClass h c)) := fun g hg ↦
      forall₂_congr fun c hc ↦ by rw [← hcls g c hc, (mem_filter.mp hg).2]
    by_cases hP : ∀ c ∈ S, P (multiColorClass h c)
    · rw [ite_eq_left hP, sum_congr rfl fun g hg ↦ ite_eq_left ((heq g hg).mpr hP)]
      have hfil : univ.filter (fun g : ↥U → Option (Fin k) ↦ proj ∘ g = h) =
          Fintype.piFinset fun e : ↥U ↦ univ.filter fun x ↦ proj x = h e := by
        ext g; simp [Fintype.mem_piFinset, funext_iff]
      rw [hfil]; simp_rw [multiColorWeight_def]; rw [sum_piFinset_prod]
      exact prod_congr rfl fun e _ ↦ hfib_sum (h e) ((Fintype.mem_piFinset.mp hh) e)
    · rw [ite_eq_right hP, sum_eq_zero fun g hg ↦ ite_eq_right (mt (heq g hg).mp hP)]
  simp_rw [sum_filter]
  rw [← Finset.sum_fiberwise_of_maps_to (s := (univ : Finset (↥U → Option (Fin k))))
    (t := colorSpace S U) (g := fun g : ↥U → Option (Fin k) ↦ proj ∘ g)
    (fun g _ ↦ hproj_mem g)]
  exact sum_congr rfl hsplit

private lemma sum_multiColorWeight_mono_ground {α : Type*} [DecidableEq α] {k : ℕ} {r : ℝ}
    {S : Finset (Fin k)} {U₁ U₂ : Finset α} (hU : U₁ ⊆ U₂) (hr : 0 ≤ r) (hSr : (#S : ℝ) * r ≤ 1)
    {P : Finset α → Prop} [DecidablePred P] (hP : ∀ A B, A ⊆ B → P A → P B) :
    ∑ g ∈ (colorSpace S U₁).filter (fun g ↦ ∀ c ∈ S, P (multiColorClass g c)),
        multiColorWeight r S U₁ g ≤
      ∑ h ∈ (colorSpace S U₂).filter (fun h ↦ ∀ c ∈ S, P (multiColorClass h c)),
        multiColorWeight r S U₂ h := by
  let e : (↥U₂ → Option (Fin k)) ≃ (↥U₁ → Option (Fin k)) × (↥(U₂ \ U₁) → Option (Fin k)) :=
    { toFun := fun h ↦ (fun x ↦ h ⟨x.1, hU x.2⟩, fun y ↦ h ⟨y.1, (mem_sdiff.mp y.2).1⟩)
      invFun := fun p x ↦ if hx : x.1 ∈ U₁ then p.1 ⟨x.1, hx⟩
        else p.2 ⟨x.1, mem_sdiff.mpr ⟨x.2, hx⟩⟩
      left_inv := fun h ↦ funext fun x ↦ by by_cases hx : x.1 ∈ U₁ <;> simp [hx]
      right_inv := fun ⟨g₁, g₂⟩ ↦ Prod.ext (funext fun x ↦ by simp [x.2])
        (funext fun y ↦ by simp [(mem_sdiff.mp y.2).2]) }
  have he_mem : ∀ h : ↥U₂ → Option (Fin k),
      h ∈ colorSpace S U₂ ↔ (e h).1 ∈ colorSpace S U₁ ∧ (e h).2 ∈ colorSpace S (U₂ \ U₁) := by
    intro h; simp only [colorSpace, Fintype.mem_piFinset, e, Equiv.coe_fn_mk]
    exact ⟨fun hh ↦ ⟨fun x ↦ hh ⟨x.1, hU x.2⟩, fun y ↦ hh ⟨y.1, (mem_sdiff.mp y.2).1⟩⟩,
      fun ⟨h1, h2⟩ x ↦ by
        by_cases hx : x.1 ∈ U₁
        · exact h1 ⟨x.1, hx⟩
        · exact h2 ⟨x.1, mem_sdiff.mpr ⟨x.2, hx⟩⟩⟩
  have hw_eq : ∀ h : ↥U₂ → Option (Fin k),
      multiColorWeight r S U₂ h =
        multiColorWeight r S U₁ (e h).1 * multiColorWeight r S (U₂ \ U₁) (e h).2 := fun h ↦ by
    let f : α → ℝ := fun x ↦ if hx : x ∈ U₂ then
      Option.elim' (1 - (#S : ℝ) * r) (fun _ ↦ r) (h ⟨x, hx⟩) else 1
    have hU2 : multiColorWeight r S U₂ h = ∏ x ∈ U₂, f x := by
      rw [multiColorWeight_def]
      exact (prod_congr rfl fun x _ ↦ by simp [f, x.2]).trans (Finset.prod_coe_sort U₂ f)
    have hU1 : multiColorWeight r S U₁ (e h).1 = ∏ x ∈ U₁, f x := by
      rw [multiColorWeight_def]
      exact (prod_congr rfl fun x _ ↦ by simp [f, e, hU x.2]).trans (Finset.prod_coe_sort U₁ f)
    have hUd : multiColorWeight r S (U₂ \ U₁) (e h).2 = ∏ x ∈ U₂ \ U₁, f x := by
      rw [multiColorWeight_def]
      exact (prod_congr rfl fun x _ ↦ by simp [f, e, (mem_sdiff.mp x.2).1]).trans
        (Finset.prod_coe_sort (U₂ \ U₁) f)
    rw [hU2, hU1, hUd, mul_comm, Finset.prod_sdiff hU]
  have hsub : ∀ (h : ↥U₂ → Option (Fin k)) (c : Fin k),
      multiColorClass (e h).1 c ⊆ multiColorClass h c := fun h c a ha ↦ by
    obtain ⟨hb, hEq⟩ := mem_multiColorClass_iff.mp ha
    exact mem_multiColorClass_iff.mpr ⟨hU hb, hEq⟩
  calc ∑ g ∈ (colorSpace S U₁).filter (fun g ↦ ∀ c ∈ S, P (multiColorClass g c)),
          multiColorWeight r S U₁ g
      = ∑ g ∈ (colorSpace S U₁).filter (fun g ↦ ∀ c ∈ S, P (multiColorClass g c)),
          multiColorWeight r S U₁ g *
            ∑ g₂ ∈ colorSpace S (U₂ \ U₁), multiColorWeight r S (U₂ \ U₁) g₂ := by
        simp_rw [sum_colorSpace_multiColorWeight, mul_one]
    _ = ∑ p ∈ colorSpace S U₁ ×ˢ colorSpace S (U₂ \ U₁),
          if ∀ c ∈ S, P (multiColorClass p.1 c) then
            multiColorWeight r S U₁ p.1 * multiColorWeight r S (U₂ \ U₁) p.2 else 0 := by
        rw [sum_product, sum_filter]
        refine sum_congr rfl fun g₁ _ ↦ ?_
        split_ifs
        · rw [mul_sum]
        · simp
    _ ≤ ∑ p ∈ colorSpace S U₁ ×ˢ colorSpace S (U₂ \ U₁),
          if ∀ c ∈ S, P (multiColorClass (e.symm p) c) then
            multiColorWeight r S U₁ p.1 * multiColorWeight r S (U₂ \ U₁) p.2 else 0 := by
        refine sum_le_sum fun p _ ↦ ?_
        split_ifs with h1 h2
        · exact le_rfl
        · exfalso; refine h2 fun c hc ↦ hP _ _ ?_ (h1 c hc)
          simpa using hsub (e.symm p) c
        · exact mul_nonneg (multiColorWeight_nonneg hr hSr _) (multiColorWeight_nonneg hr hSr _)
        · exact le_rfl
    _ = ∑ h ∈ (colorSpace S U₂).filter (fun h ↦ ∀ c ∈ S, P (multiColorClass h c)),
          multiColorWeight r S U₂ h := by
        rw [sum_filter]
        refine Finset.sum_bij (fun p _ ↦ e.symm p)
          (fun p hp ↦ (he_mem (e.symm p)).mpr (by simpa using mem_product.mp hp))
          (fun _ _ _ _ h ↦ e.symm.injective h)
          (fun h hh ↦ ⟨e h, mem_product.mpr ((he_mem h).mp hh), e.symm_apply_apply h⟩)
          fun p _ ↦ by
            have h1 := hw_eq (e.symm p); simp only [Equiv.apply_symm_apply] at h1; rw [h1]

private lemma sum_multiColorWeight_forall_le_aux {α : Type*} [DecidableEq α] {k : ℕ} :
    ∀ (m : ℕ) (S : Finset (Fin k)), #S = m →
      ∀ (U : Finset α) {r B : ℝ}, 0 < r → (#S : ℝ) * r < 1 → 0 ≤ B →
        ∀ {P : Finset α → Prop} [DecidablePred P],
          (∀ A B, A ⊆ B → P A → P B) →
          (∀ q : ℝ, r ≤ q → q ≤ r / (1 - (#S : ℝ) * r) →
            ∑ E ∈ U.powerset.filter P, Finset.bernoulliWeight q U E ≤ B) →
          ∑ g ∈ (colorSpace S U).filter (fun g ↦ ∀ c ∈ S, P (multiColorClass g c)),
              multiColorWeight r S U g ≤ B ^ m := by
  intro m
  induction m with
  | zero =>
    intro S hS U r B _ _ _ P _ _ _
    have hSe : S = ∅ := card_eq_zero.mp hS
    subst hSe
    rw [pow_zero]
    have h0 := sum_colorSpace_multiColorWeight r (∅ : Finset (Fin k)) U
    simpa using h0.le
  | succ m ih =>
    intro S hS U r B hr hSr hB P _ hP hbound
    have hSne : S.Nonempty := card_pos.mp (by omega)
    obtain ⟨c₀, hc₀⟩ := hSne
    let S' := S.erase c₀
    have hS'card : #S' = m := by rw [card_erase_of_mem hc₀, hS]; omega
    have hSreal : (#S : ℝ) = (#S' : ℝ) + 1 := by
      have : #S' + 1 = #S := by rw [card_erase_of_mem hc₀]; omega
      exact_mod_cast this.symm
    have h1mr : 0 < 1 - r := by
      have : (1 : ℝ) ≤ (#S : ℝ) := by exact_mod_cast (by omega : 1 ≤ #S)
      nlinarith
    let r' : ℝ := r / (1 - r)
    have hr'pos : 0 < r' := div_pos hr h1mr
    have hS'r' : (#S' : ℝ) * r' < 1 := by
      rw [hS'card]; have hSm : (#S : ℝ) = (m : ℝ) + 1 := by exact_mod_cast hS
      rw [mul_div_assoc', div_lt_one h1mr]; nlinarith
    have hr'_cap : r' / (1 - (#S' : ℝ) * r') = r / (1 - (#S : ℝ) * r) := by
      dsimp only [r']
      field_simp [h1mr.ne', (show 1 - (#S : ℝ) * r ≠ 0 by linarith)]; rw [hSreal]; ring
    have hr_le_r' : r ≤ r' := (le_div_iff₀ h1mr).mpr (by nlinarith)
    have hbound' : ∀ q : ℝ, r' ≤ q → q ≤ r' / (1 - (#S' : ℝ) * r') →
        ∑ E ∈ U.powerset.filter P, Finset.bernoulliWeight q U E ≤ B := fun q hq1 hq2 ↦
      hbound q (hr_le_r'.trans hq1) (hr'_cap ▸ hq2)
    have hsupp_sub : ∀ g : ↥U → Option (Fin k), multiColorClass g c₀ ∈ U.powerset := fun g ↦
      mem_powerset.mpr fun x hx ↦ (mem_multiColorClass_iff.mp hx).1
    have hfib_eq : ∑ g ∈ (colorSpace S U).filter (fun g ↦ ∀ c ∈ S, P (multiColorClass g c)),
          multiColorWeight r S U g =
        ∑ E₀ ∈ U.powerset,
          ∑ g ∈ (colorSpace S U).filter (fun g ↦ multiColorClass g c₀ = E₀),
            if ∀ c ∈ S, P (multiColorClass g c) then multiColorWeight r S U g else 0 := by
      rw [sum_filter]
      exact (Finset.sum_fiberwise_of_maps_to (s := colorSpace S U) (t := U.powerset)
        (g := fun g ↦ multiColorClass g c₀) (fun g _ ↦ hsupp_sub g)
        (fun g ↦ if ∀ c ∈ S, P (multiColorClass g c) then multiColorWeight r S U g else 0)).symm
    rw [hfib_eq]
    have hfib_le : ∀ E₀ ∈ U.powerset,
        ∑ g ∈ (colorSpace S U).filter (fun g ↦ multiColorClass g c₀ = E₀),
          (if ∀ c ∈ S, P (multiColorClass g c) then multiColorWeight r S U g else 0) ≤
        if P E₀ then Finset.bernoulliWeight r U E₀ * B ^ m else 0 := fun E₀ hE₀p ↦ by
      have hE₀U : E₀ ⊆ U := mem_powerset.mp hE₀p
      by_cases hPE₀ : P E₀
      · rw [ite_eq_left hPE₀]
        let lift : (↥(U \ E₀) → Option (Fin k)) → (↥U → Option (Fin k)) := fun g' x ↦
          if hx : x.1 ∈ E₀ then some c₀ else g' ⟨x.1, mem_sdiff.mpr ⟨x.2, hx⟩⟩
        let proj' : (↥U → Option (Fin k)) → (↥(U \ E₀) → Option (Fin k)) := fun g x ↦
          g ⟨x.1, (mem_sdiff.mp x.2).1⟩
        have hlift_mem : ∀ g' ∈ colorSpace S' (U \ E₀), lift g' ∈ colorSpace S U := fun g' hg' ↦ by
          rw [colorSpace, Fintype.mem_piFinset]; intro x; dsimp only [lift]
          by_cases hx : x.1 ∈ E₀
          · rw [dite_eq_left hx]; exact mem_insert_of_mem (mem_image.mpr ⟨c₀, hc₀, rfl⟩)
          · rw [dite_eq_right hx]
            have h1 := (Fintype.mem_piFinset.mp hg') ⟨x.1, mem_sdiff.mpr ⟨x.2, hx⟩⟩
            rcases mem_insert.mp h1 with h | h
            · exact h ▸ mem_insert_self none _
            · rcases mem_image.mp h with ⟨d, hd, hEq⟩
              exact hEq ▸ mem_insert_of_mem (mem_image.mpr ⟨d, erase_subset c₀ S hd, rfl⟩)
        have hlift_cls0 : ∀ g' ∈ colorSpace S' (U \ E₀), multiColorClass (lift g') c₀ = E₀ :=
          fun g' hg' ↦ by
            ext a; rw [mem_multiColorClass_iff]
            constructor
            · rintro ⟨haU, hEq⟩; dsimp only [lift] at hEq
              by_cases ha0 : a ∈ E₀
              · exact ha0
              · rw [dite_eq_right ha0] at hEq
                have h1 := (Fintype.mem_piFinset.mp hg') ⟨a, mem_sdiff.mpr ⟨haU, ha0⟩⟩
                rw [hEq] at h1
                rcases mem_insert.mp h1 with h | h
                · cases h
                · rcases mem_image.mp h with ⟨d, hd, hde⟩
                  exact absurd (Option.some.inj hde) (ne_of_mem_erase hd)
            · intro ha; exact ⟨hE₀U ha, by simp [lift, ha]⟩
        have hlift_cls' : ∀ g' c, c ∈ S' → multiColorClass (lift g') c = multiColorClass g' c :=
          fun g' c hc ↦ by
            have hne : c ≠ c₀ := ne_of_mem_erase hc
            ext a; rw [mem_multiColorClass_iff, mem_multiColorClass_iff]
            constructor
            · rintro ⟨haU, hEq⟩; dsimp only [lift] at hEq
              by_cases ha0 : a ∈ E₀
              · rw [dite_eq_left ha0] at hEq; exact absurd (Option.some.inj hEq).symm hne
              · rw [dite_eq_right ha0] at hEq; exact ⟨mem_sdiff.mpr ⟨haU, ha0⟩, hEq⟩
            · rintro ⟨haD, hEq⟩
              exact ⟨(mem_sdiff.mp haD).1, by
                dsimp only [lift]; rw [dite_eq_right (mem_sdiff.mp haD).2]; exact hEq⟩
        have hproj_mem : ∀ g ∈ (colorSpace S U).filter (fun g ↦ multiColorClass g c₀ = E₀),
            proj' g ∈ colorSpace S' (U \ E₀) := fun g hg ↦ by
          rcases mem_filter.mp hg with ⟨hgS, hcls0⟩
          rw [colorSpace, Fintype.mem_piFinset]; intro x; dsimp only [proj']
          have h1 := (Fintype.mem_piFinset.mp hgS) ⟨x.1, (mem_sdiff.mp x.2).1⟩
          rcases mem_insert.mp h1 with h | h
          · exact h ▸ mem_insert_self none _
          · rcases mem_image.mp h with ⟨d, hd, hEq⟩
            have hne : d ≠ c₀ := fun hdc ↦ (mem_sdiff.mp x.2).2
              (hcls0 ▸ mem_multiColorClass_iff.mpr ⟨(mem_sdiff.mp x.2).1, by rw [← hEq, hdc]⟩)
            exact hEq ▸ mem_insert_of_mem (mem_image.mpr ⟨d, mem_erase.mpr ⟨hne, hd⟩, rfl⟩)
        have hlift_proj : ∀ g, multiColorClass g c₀ = E₀ → lift (proj' g) = g := fun g h1 ↦ by
          funext x; dsimp only [lift, proj']
          by_cases hx : x.1 ∈ E₀
          · rw [dite_eq_left hx]; exact (mem_multiColorClass_iff.mp (h1.symm ▸ hx)).2.symm
          · rw [dite_eq_right hx]
        have hproj_lift : ∀ g', proj' (lift g') = g' := fun g' ↦ by
          funext x; dsimp only [proj', lift]; rw [dite_eq_right (mem_sdiff.mp x.2).2]
        have hlift_w : ∀ g', multiColorWeight r S U (lift g') =
            Finset.bernoulliWeight r U E₀ * multiColorWeight r' S' (U \ E₀) g' := fun g' ↦ by
          let f : α → ℝ := fun x ↦ if hx : x ∈ U then
            Option.elim' (1 - (#S : ℝ) * r) (fun _ ↦ r) (lift g' ⟨x, hx⟩) else 1
          have hL : multiColorWeight r S U (lift g') = ∏ x ∈ U, f x := by
            rw [multiColorWeight_def]
            exact (prod_congr rfl fun x _ ↦ by dsimp only [f]; rw [dite_eq_left x.2]).trans
              (Finset.prod_coe_sort U f)
          have hE0 : ∏ x ∈ E₀, f x = r ^ #E₀ := by
            rw [← prod_const]; exact prod_congr rfl fun x hx ↦ by simp [f, hE₀U hx, lift, hx]
          have hRest : ∏ x ∈ U \ E₀, f x =
              (1 - r) ^ #(U \ E₀) * multiColorWeight r' S' (U \ E₀) g' := by
            let f' : α → ℝ := fun x ↦ if hx : x ∈ U \ E₀ then
              Option.elim' (1 - (#S' : ℝ) * r') (fun _ ↦ r') (g' ⟨x, hx⟩) else 1
            have hfac : ∀ x ∈ U \ E₀, f x = (1 - r) * f' x := fun x hx ↦ by
              have hxU := (mem_sdiff.mp hx).1; have hxn := (mem_sdiff.mp hx).2
              simp only [f, f', hxU, ↓reduceDIte, lift, hxn, hx]
              cases g' ⟨x, hx⟩ with
              | none =>
                simp only [Option.elim'_none]; dsimp only [r']
                field_simp [h1mr.ne']; rw [hSreal]; ring
              | some _ =>
                simp only [Option.elim'_some]; dsimp only [r']; field_simp [h1mr.ne']
            rw [prod_congr rfl hfac, prod_mul_distrib, prod_const]
            congr 1; rw [multiColorWeight_def]
            exact ((prod_congr rfl fun x _ ↦ by dsimp only [f']; rw [dite_eq_left x.2]).trans
              (Finset.prod_coe_sort (U \ E₀) f')).symm
          rw [hL, ← Finset.prod_sdiff hE₀U, hE0, hRest, Finset.bernoulliWeight_def]; ring
        have hbij : ∑ g ∈ (colorSpace S U).filter (fun g ↦ multiColorClass g c₀ = E₀),
              (if ∀ c ∈ S, P (multiColorClass g c) then multiColorWeight r S U g else 0) =
            Finset.bernoulliWeight r U E₀ *
              ∑ g' ∈ (colorSpace S' (U \ E₀)).filter (fun g' ↦ ∀ c ∈ S', P (multiColorClass g' c)),
                multiColorWeight r' S' (U \ E₀) g' := by
          rw [sum_filter (s := colorSpace S' (U \ E₀)), mul_sum]
          refine Finset.sum_bij (fun g _ ↦ proj' g) hproj_mem
            (fun g₁ hg₁ g₂ hg₂ hEq ↦ by
              rw [← hlift_proj g₁ (mem_filter.mp hg₁).2,
                ← hlift_proj g₂ (mem_filter.mp hg₂).2, hEq])
            (fun g' hg' ↦ ⟨lift g', mem_filter.mpr ⟨hlift_mem g' hg', hlift_cls0 g' hg'⟩,
              hproj_lift g'⟩)
            fun g hg ↦ ?_
          set g' := proj' g
          have hg'mem : g' ∈ colorSpace S' (U \ E₀) := hproj_mem g hg
          have hgl : g = lift g' := (hlift_proj g (mem_filter.mp hg).2).symm
          have hiff : (∀ c ∈ S, P (multiColorClass g c)) ↔
              (∀ c ∈ S', P (multiColorClass g' c)) := by
            rw [hgl]; constructor
            · intro h c hc; rw [← hlift_cls' g' c hc]; exact h c (erase_subset c₀ S hc)
            · intro h c hc
              by_cases hcc : c = c₀
              · subst hcc; rwa [hlift_cls0 g' hg'mem]
              · rw [hlift_cls' g' c (mem_erase.mpr ⟨hcc, hc⟩)]
                exact h c (mem_erase.mpr ⟨hcc, hc⟩)
          have hwg : multiColorWeight r S U g =
              Finset.bernoulliWeight r U E₀ * multiColorWeight r' S' (U \ E₀) g' := by
            rw [hgl, hlift_w g']
          by_cases hP' : ∀ c ∈ S', P (multiColorClass g' c)
          · rw [ite_eq_left (hiff.mpr hP'), ite_eq_left hP', hwg]
          · rw [ite_eq_right (mt hiff.mp hP'), ite_eq_right hP', mul_zero]
        rw [hbij]
        have hmono := sum_multiColorWeight_mono_ground (sdiff_subset (s := U) (t := E₀))
          hr'pos.le hS'r'.le hP
        have hih := ih S' hS'card U hr'pos hS'r' hB hP hbound'
        exact mul_le_mul_of_nonneg_left (hmono.trans hih)
          (Finset.bernoulliWeight_nonneg hr.le (by linarith) U E₀)
      · rw [ite_eq_right hPE₀]
        refine (sum_eq_zero fun g hg ↦ ?_).le
        have hgE := (mem_filter.mp hg).2
        rw [ite_eq_right]
        intro hAll; exact hPE₀ (hgE ▸ hAll c₀ hc₀)
    calc ∑ E₀ ∈ U.powerset,
            ∑ g ∈ (colorSpace S U).filter (fun g ↦ multiColorClass g c₀ = E₀),
              (if ∀ c ∈ S, P (multiColorClass g c) then multiColorWeight r S U g else 0)
        ≤ ∑ E₀ ∈ U.powerset, if P E₀ then Finset.bernoulliWeight r U E₀ * B ^ m else 0 :=
          sum_le_sum hfib_le
      _ = (∑ E₀ ∈ U.powerset.filter P, Finset.bernoulliWeight r U E₀) * B ^ m := by
          rw [← sum_filter, sum_mul]
      _ ≤ B * B ^ m := mul_le_mul_of_nonneg_right
          (hbound r le_rfl ((le_div_iff₀ (by linarith)).mpr
            (mul_le_of_le_one_right hr.le (by
              have : 0 ≤ (#S : ℝ) * r := by positivity
              linarith)))) (pow_nonneg hB m)
      _ = B ^ (m + 1) := (pow_succ' B m).symm

/-- **Conditional stochastic dominance for disjoint random color classes**: if `P` is monotone
increasing, `0 < r`, `#S * r ≤ 1 / 2`, and `P` has `Bernoulli(q)` probability at most `B` for every
`q ∈ [r, 2 * r]`, then the joint probability under a uniform `k`-coloring (`r = p / k`) that `P`
holds simultaneously on all color classes in `S` is at most `B ^ #S`. -/
theorem sum_multiColorWeight_forall_le {α : Type*} [DecidableEq α] {k : ℕ}
    (S : Finset (Fin k)) (U : Finset α) {r B : ℝ} (hr : 0 < r) (hSr : (#S : ℝ) * r ≤ 1 / 2)
    (hB : 0 ≤ B) {P : Finset α → Prop} [DecidablePred P] (hP : ∀ A B, A ⊆ B → P A → P B)
    (hbound : ∀ q : ℝ, r ≤ q → q ≤ 2 * r →
      ∑ E ∈ U.powerset.filter P, Finset.bernoulliWeight q U E ≤ B) :
    ∑ g : ↥U → Option (Fin k) with ∀ c ∈ S, P (multiColorClass g c),
        multiColorWeight r univ U g ≤ B ^ #S := by
  rw [sum_multiColorWeight_restrict]
  refine sum_multiColorWeight_forall_le_aux #S S rfl U hr (by linarith) hB hP fun q hq1 hq2 ↦
    hbound q hq1 (hq2.trans ?_)
  rw [div_le_iff₀ (by linarith)]; nlinarith

end MultiColoring

end PaperLib.Finset
