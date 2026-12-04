module

public import PaperLib.InformationTheory.Coding.PlotkinGriesmer
public import Mathlib.Analysis.SpecialFunctions.Log.Base

import TauCeti.InformationTheory.Coding.Hexacode.WeightEnumerator

/-!
# Non-Asymptotic $q$-ary and Binary Plotkin Rate Bounds

This module proves non-asymptotic rate upper bounds `CodingTheory.plotkin_rate_bound` from the
integer $q$-ary Plotkin bound `TauCeti.plotkin_natCard_le` via prefix-coordinate pigeonhole
partitioning, together with sharp sub-threshold specializations and explicit counterexamples
demonstrating that neither the Plotkin threshold guard (`max 0` or `q * d ≤ (q - 1) * n`) nor the
`+ 2` remainder constant can be omitted for general alphabet sizes.

## Main declarations

* `CodingTheory.plotkin_rate_bound_of_lt`: large-distance bound `(1 + logb q n) / n` when
  `(q - 1) * n < q * d`.
* `CodingTheory.plotkin_rate_bound_of_le`: sub-threshold bound
  `1 - (q / (q - 1)) * (d / n) + (2 + logb q n) / n` when `q * d ≤ (q - 1) * n`.
* `CodingTheory.plotkin_rate_bound`: universal bound
  `max 0 (1 - (q / (q - 1)) * (d / n)) + (2 + logb q n) / n`.
* `CodingTheory.plotkin_rate_bound_binary_of_le`: sharp binary bound with `(1 + logb 2 n) / n`
  when `q = 2` and `2 * d ≤ n`.
* `CodingTheory.not_plotkin_rate_bound_univ_fin_one`,
  `CodingTheory.not_plotkin_rate_bound_repetition_fin_four`,
  `CodingTheory.not_plotkin_rate_bound_hexacode`: sharpness witnesses on `Set.univ` over
  `Fin 1 → Fin 2`, length-`4` binary repetition codes, and the quaternary `[6, 3, 4]_4` hexacode.
-/

@[expose] public section

namespace CodingTheory

section PlotkinRateBound

private lemma plotkin_natCard_le_mul_of_lt {ι α : Type*} [Fintype ι] [Fintype α] [DecidableEq α]
    {C : Set (ι → α)}
    (h : (Fintype.card α - 1) * Fintype.card ι < Fintype.card α * C.hammingMinDist) :
    Nat.card C ≤ Fintype.card α * Fintype.card ι := by
  have hd_le : C.hammingMinDist ≤ Fintype.card ι := Set.hammingMinDist_le_card
  exact (TauCeti.plotkin_natCard_le h).trans
    ((Nat.div_le_self _ _).trans (Nat.mul_le_mul_left _ hd_le))

/-- Large-distance regime of the Plotkin rate bound: when
`(Fintype.card α - 1) * n < Fintype.card α * C.hammingMinDist`,
`logb q |C| / n ≤ (1 + logb q n) / n`. -/
theorem plotkin_rate_bound_of_lt {α : Type*} [Fintype α] [DecidableEq α]
    (hq : 2 ≤ Fintype.card α) {n : ℕ} (hn : 1 ≤ n) (C : Set (Fin n → α))
    (hd : 1 ≤ C.hammingMinDist)
    (h : (Fintype.card α - 1) * n < Fintype.card α * C.hammingMinDist) :
    Real.logb (Fintype.card α) (Nat.card C) / n ≤ (1 + Real.logb (Fintype.card α) n) / n := by
  have hq1 : (1 : ℝ) < Fintype.card α := by exact_mod_cast (by omega : 1 < Fintype.card α)
  have hC_pos : 0 < Nat.card C := by
    obtain ⟨x, hx, _, _, _⟩ := Set.hammingMinDist_pos_iff.mp (by omega : 0 < C.hammingMinDist)
    exact Nat.card_pos_iff.mpr ⟨⟨x, hx⟩, Set.toFinite C⟩
  have hcard_le : Nat.card C ≤ Fintype.card α * n := by
    simpa [Fintype.card_fin] using
      plotkin_natCard_le_mul_of_lt (C := C) (by simpa [Fintype.card_fin] using h)
  have hlog := Real.logb_le_logb_of_le hq1 (by exact_mod_cast hC_pos)
    (by exact_mod_cast hcard_le : (Nat.card C : ℝ) ≤ (Fintype.card α : ℝ) * (n : ℝ))
  rw [Real.logb_mul (by positivity) (by positivity), Real.logb_self_eq_one hq1] at hlog
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  exact div_le_div_of_nonneg_right hlog hn0.le

private lemma natCard_fiber_le_of_prefix {α : Type*} [Fintype α] [DecidableEq α]
    (hα : 0 < Fintype.card α) {n m : ℕ} (hm : m ≤ n) (C : Set (Fin n → α)) :
    ∃ u : Fin (n - m) → α,
      let Cu : Set (Fin m → α) :=
        {v | (fun i ↦ Fin.append u v (Fin.cast (Nat.sub_add_cancel hm).symm i)) ∈ C}
      Nat.card C ≤ Fintype.card α ^ (n - m) * Nat.card Cu ∧
        (Cu.Nontrivial → C.hammingMinDist ≤ Cu.hammingMinDist) := by
  classical
  have : Nonempty α := Fintype.card_pos_iff.mp hα
  let k := n - m
  have hkn : k + m = n := Nat.sub_add_cancel hm
  let e : (Fin k → α) × (Fin m → α) ≃ (Fin n → α) :=
    { toFun := fun p i ↦ Fin.append p.1 p.2 (Fin.cast hkn.symm i)
      invFun := fun x ↦ (fun i ↦ x (Fin.cast hkn (Fin.castAdd m i)),
        fun j ↦ x (Fin.cast hkn (Fin.natAdd k j)))
      left_inv := fun p ↦ by ext i <;> simp [Fin.append_left, Fin.append_right]
      right_inv := fun x ↦ by
        ext i
        let j : Fin (k + m) := Fin.cast hkn.symm i
        have hj : Fin.cast hkn j = i := by simp [j]
        rw [← hj]
        refine Fin.addCases (fun a ↦ by simp [Fin.append_left])
          (fun b ↦ by simp [Fin.append_right]) j }
  let S : Finset ((Fin k → α) × (Fin m → α)) := Finset.univ.filter fun p ↦ e p ∈ C
  have hScard : S.card = Nat.card C := by
    have himg : S.image e = C.toFinset := by
      ext x; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
        Set.mem_toFinset, S]
      exact ⟨by rintro ⟨p, hp, rfl⟩; exact hp, fun hx ↦ ⟨e.symm x, by simpa using hx, by simp⟩⟩
    rw [← Finset.card_image_of_injective S e.injective, himg, Set.toFinset_card,
      Nat.card_eq_fintype_card]
  let fiber : (Fin k → α) → Finset (Fin m → α) :=
    fun u ↦ (Finset.univ : Finset (Fin m → α)).filter fun v ↦ (u, v) ∈ S
  have hsum : ∑ u : Fin k → α, (fiber u).card = S.card := by
    have hbi : (Finset.univ : Finset (Fin k → α)).biUnion (fun u ↦ (fiber u).map
        ⟨fun v ↦ (u, v), fun _ _ h ↦ (Prod.ext_iff.mp h).2⟩) = S := by
      ext p; simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_map, fiber,
        Finset.mem_filter, true_and]
      exact ⟨by rintro ⟨u, v, hv, rfl⟩; exact hv, fun hp ↦ ⟨p.1, p.2, hp, rfl⟩⟩
    rw [← hbi, Finset.card_biUnion]
    · exact Finset.sum_congr rfl fun u _ ↦ (Finset.card_map _).symm
    · intro u₁ _ u₂ _ hne
      refine Finset.disjoint_left.mpr fun p hp₁ hp₂ ↦ hne ?_
      simp only [Finset.mem_map] at hp₁ hp₂
      rcases hp₁ with ⟨v₁, _, rfl⟩; rcases hp₂ with ⟨v₂, _, hEq⟩
      exact (congrArg Prod.fst hEq).symm
  obtain ⟨u, _, hu_max⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin k → α))
    (fun u ↦ (fiber u).card) Finset.univ_nonempty
  have havg : S.card ≤ (Fintype.card α) ^ k * (fiber u).card := by
    calc
      S.card = ∑ u' : Fin k → α, (fiber u').card := hsum.symm
      _ ≤ ∑ _u' : Fin k → α, (fiber u).card := Finset.sum_le_sum fun u' hu' ↦ hu_max u' hu'
      _ = (Fintype.card α) ^ k * (fiber u).card := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
              smul_eq_mul]
  let Cu : Set (Fin m → α) := {v | e (u, v) ∈ C}
  have hCu_eq : Cu = {v | (fun i ↦ Fin.append u v (Fin.cast hkn.symm i)) ∈ C} := rfl
  have hCu_card : Nat.card Cu = (fiber u).card := by
    rw [← show Cu.toFinset = fiber u by ext v; simp [Cu, fiber, S],
      Set.toFinset_card, Nat.card_eq_fintype_card]
  have hdist : ∀ v₁ v₂ : Fin m → α, hammingDist (e (u, v₁)) (e (u, v₂)) = hammingDist v₁ v₂ := by
    intro v₁ v₂
    have heq1 : e (u, v₁) = (Fin.append u v₁) ∘ (finCongr hkn.symm) := rfl
    have heq2 : e (u, v₂) = (Fin.append u v₂) ∘ (finCongr hkn.symm) := rfl
    rw [heq1, heq2, Equiv.hammingDist_comp (finCongr hkn.symm)]
    simp only [hammingDist, Finset.card_filter, Fin.sum_univ_add, Fin.append_left,
      Fin.append_right, ne_eq, not_true_eq_false, ↓reduceIte, Finset.sum_const_zero, zero_add]
  refine ⟨u, ?_, ?_⟩
  · rw [← hCu_eq, hCu_card, ← hScard]; exact havg
  · intro hCu_nt
    rw [← hCu_eq] at hCu_nt ⊢
    rw [Set.le_hammingMinDist_iff hCu_nt]
    intro v₁ hv₁ v₂ hv₂ hvne
    have hne' : e (u, v₁) ≠ e (u, v₂) := fun h ↦ hvne (Prod.ext_iff.mp (e.injective h)).2
    rw [← hdist v₁ v₂]
    exact Set.hammingMinDist_le hv₁ hv₂ hne'

/-- Sub-threshold $q$-ary Plotkin rate bound: whenever `2 ≤ Fintype.card α`, `1 ≤ n`,
`1 ≤ C.hammingMinDist`, and `Fintype.card α * C.hammingMinDist ≤ (Fintype.card α - 1) * n`,
`logb q |C| / n ≤ 1 - (q / (q - 1)) * (d / n) + (2 + logb q n) / n`. -/
theorem plotkin_rate_bound_of_le {α : Type*} [Fintype α] [DecidableEq α]
    (hq : 2 ≤ Fintype.card α) {n : ℕ} (hn : 1 ≤ n) (C : Set (Fin n → α))
    (hd : 1 ≤ C.hammingMinDist)
    (hsub : Fintype.card α * C.hammingMinDist ≤ (Fintype.card α - 1) * n) :
    Real.logb (Fintype.card α) (Nat.card C) / n ≤
      1 - ((Fintype.card α : ℝ) / ((Fintype.card α : ℝ) - 1)) *
        ((C.hammingMinDist : ℝ) / n) +
      (2 + Real.logb (Fintype.card α) n) / n := by
  set q := Fintype.card α
  set d := C.hammingMinDist
  have hq1_nat : 1 ≤ q - 1 := by omega
  set m := (q * d - 1) / (q - 1)
  have hqm_lt : (q - 1) * m < q * d := by
    have hmul : (q - 1) * m ≤ q * d - 1 := by rw [mul_comm]; exact Nat.div_mul_le_self _ _
    have hqd_pos : 1 ≤ q * d := Nat.mul_pos (by omega) hd
    omega
  have hm_le_n : m ≤ n :=
    (Nat.lt_of_mul_lt_mul_left (hqm_lt.trans_le hsub : (q - 1) * m < (q - 1) * n)).le
  have hqd_le_succ : q * d ≤ (q - 1) * (m + 1) := by
    have hlt := Nat.lt_div_mul_add (a := q * d - 1) (b := q - 1) hq1_nat
    change q * d - 1 < m * (q - 1) + (q - 1) at hlt
    have hqd_pos : 1 ≤ q * d := Nat.mul_pos (by omega) hd
    have h1 : q * d ≤ m * (q - 1) + (q - 1) := by omega
    nlinarith
  obtain ⟨u, hcard_le, hdist_le⟩ := natCard_fiber_le_of_prefix (by omega) hm_le_n C
  set Cu : Set (Fin m → α) :=
    {v | (fun i ↦ Fin.append u v (Fin.cast (Nat.sub_add_cancel hm_le_n).symm i)) ∈ C}
  have hCu_le : Nat.card Cu ≤ q * n := by
    rcases Cu.subsingleton_or_nontrivial with hss | hnt
    · have h1 : Nat.card Cu ≤ 1 :=
        Finite.card_le_one_iff_subsingleton.mpr ⟨fun ⟨a, ha⟩ ⟨b, hb⟩ ↦ Subtype.ext (hss ha hb)⟩
      exact h1.trans (Nat.le_mul_of_pos_right _ hn |>.trans' (by omega))
    · have hlt' : (q - 1) * Fintype.card (Fin m) < q * Cu.hammingMinDist := by
        rw [Fintype.card_fin]
        exact hqm_lt.trans_le (Nat.mul_le_mul_left q (hdist_le hnt))
      exact (plotkin_natCard_le_mul_of_lt hlt').trans
        (by rw [Fintype.card_fin]; exact Nat.mul_le_mul_left q hm_le_n)
  have hC_pos : 0 < Nat.card C := by
    obtain ⟨x, hx, _, _, _⟩ := Set.hammingMinDist_pos_iff.mp (by omega : 0 < C.hammingMinDist)
    exact Nat.card_pos_iff.mpr ⟨⟨x, hx⟩, Set.toFinite C⟩
  have hC_ub : Nat.card C ≤ q ^ (n - m + 1) * n := by
    calc
      Nat.card C ≤ q ^ (n - m) * Nat.card Cu := hcard_le
      _ ≤ q ^ (n - m) * (q * n) := Nat.mul_le_mul_left _ hCu_le
      _ = q ^ (n - m + 1) * n := by rw [pow_succ]; ring
  have hq1_real : (1 : ℝ) < q := by exact_mod_cast (by omega : 1 < q)
  have hlog := Real.logb_le_logb_of_le hq1_real (by exact_mod_cast hC_pos)
    (by exact_mod_cast hC_ub : (Nat.card C : ℝ) ≤ (q : ℝ) ^ (n - m + 1) * (n : ℝ))
  have hn0 : (0 : ℝ) < n := by positivity
  rw [Real.logb_mul (by positivity) (by positivity), Real.logb_pow,
    Real.logb_self_eq_one hq1_real, mul_one, Nat.cast_add, Nat.cast_one,
    Nat.cast_sub hm_le_n] at hlog
  have hqm1_pos : (0 : ℝ) < (q : ℝ) - 1 := by linarith
  have hm_ge : ((q : ℝ) / ((q : ℝ) - 1)) * (d : ℝ) - 1 ≤ (m : ℝ) := by
    have hreal : (q : ℝ) * (d : ℝ) ≤ ((q : ℝ) - 1) * ((m : ℝ) + 1) := by
      have hcast : ((q * d : ℕ) : ℝ) ≤ (((q - 1) * (m + 1) : ℕ) : ℝ) :=
        by exact_mod_cast hqd_le_succ
      push_cast [Nat.cast_sub (by omega : 1 ≤ q)] at hcast; linarith
    have hdiv : ((q : ℝ) / ((q : ℝ) - 1)) * (d : ℝ) ≤ (m : ℝ) + 1 := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hqm1_pos]; linarith
    linarith
  have hlog_ub : Real.logb (q : ℝ) (Nat.card C) ≤
      (n : ℝ) - ((q : ℝ) / ((q : ℝ) - 1)) * (d : ℝ) + 2 + Real.logb (q : ℝ) n := by linarith
  refine (div_le_div_of_nonneg_right hlog_ub hn0.le).trans_eq ?_
  field_simp [hn0.ne']; ring

/-- **Universal non-asymptotic $q$-ary Plotkin rate bound**: for every nonempty nontrivial code
`C : Set (Fin n → α)` (`1 ≤ C.hammingMinDist`, `1 ≤ n`, `2 ≤ Fintype.card α`),
`logb q |C| / n ≤ max 0 (1 - (q / (q - 1)) * (d / n)) + (2 + logb q n) / n`. -/
theorem plotkin_rate_bound {α : Type*} [Fintype α] [DecidableEq α]
    (hq : 2 ≤ Fintype.card α) {n : ℕ} (hn : 1 ≤ n) (C : Set (Fin n → α))
    (hd : 1 ≤ C.hammingMinDist) :
    Real.logb (Fintype.card α) (Nat.card C) / n ≤
      max 0 (1 - ((Fintype.card α : ℝ) / ((Fintype.card α : ℝ) - 1)) *
        ((C.hammingMinDist : ℝ) / n)) +
      (2 + Real.logb (Fintype.card α) n) / n := by
  by_cases hsub : Fintype.card α * C.hammingMinDist ≤ (Fintype.card α - 1) * n
  · exact (plotkin_rate_bound_of_le hq hn C hd hsub).trans (by gcongr; exact le_max_right _ _)
  · have hlt : (Fintype.card α - 1) * n < Fintype.card α * C.hammingMinDist := by omega
    have h2 : (1 + Real.logb (Fintype.card α) n) / n ≤ (2 + Real.logb (Fintype.card α) n) / n :=
      div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg n)
    exact ((plotkin_rate_bound_of_lt hq hn C hd hlt).trans h2).trans
      (le_add_of_nonneg_of_le (le_max_left 0 _) le_rfl)

/-- Sharp binary Plotkin rate bound (`1 + logb 2 n` remainder): when `Fintype.card α = 2`,
`1 ≤ n`, `1 ≤ C.hammingMinDist`, and `2 * C.hammingMinDist ≤ n`,
`logb 2 |C| / n ≤ 1 - 2 * (d / n) + (1 + logb 2 n) / n`. -/
theorem plotkin_rate_bound_binary_of_le {α : Type*} [Fintype α] [DecidableEq α]
    (hα : Fintype.card α = 2) {n : ℕ} (hn : 1 ≤ n) (C : Set (Fin n → α))
    (hd : 1 ≤ C.hammingMinDist) (hsub : 2 * C.hammingMinDist ≤ n) :
    Real.logb (Fintype.card α) (Nat.card C) / n ≤
      1 - ((Fintype.card α : ℝ) / ((Fintype.card α : ℝ) - 1)) *
        ((C.hammingMinDist : ℝ) / n) +
      (1 + Real.logb (Fintype.card α) n) / n := by
  set d := C.hammingMinDist
  set m := 2 * d - 1
  have hm_le_n : m ≤ n := by omega
  obtain ⟨u, hcard_le, hdist_le⟩ := natCard_fiber_le_of_prefix (by omega) hm_le_n C
  set Cu : Set (Fin m → α) :=
    {v | (fun i ↦ Fin.append u v (Fin.cast (Nat.sub_add_cancel hm_le_n).symm i)) ∈ C}
  have hCu_le : Nat.card Cu ≤ n := by
    rcases Cu.subsingleton_or_nontrivial with hss | hnt
    · exact (Finite.card_le_one_iff_subsingleton.mpr
        ⟨fun ⟨a, ha⟩ ⟨b, hb⟩ ↦ Subtype.ext (hss ha hb)⟩).trans hn
    · have hd' : d ≤ Cu.hammingMinDist := hdist_le hnt
      have hlt' : (Fintype.card α - 1) * Fintype.card (Fin m) <
          Fintype.card α * Cu.hammingMinDist := by rw [hα, Fintype.card_fin]; omega
      have hplot := TauCeti.plotkin_natCard_le hlt'
      rw [hα, Fintype.card_fin] at hplot
      have hdiv : (2 * Cu.hammingMinDist) / (2 * Cu.hammingMinDist - (2 - 1) * m) ≤ 2 * d := by
        refine Nat.div_le_of_le_mul ?_
        have h1 : 2 * Cu.hammingMinDist = 2 * d + 2 * (Cu.hammingMinDist - d) := by omega
        have h2 : 2 * d * (2 * Cu.hammingMinDist - (2 - 1) * m) =
            2 * d + 4 * d * (Cu.hammingMinDist - d) := by
          have : 2 * Cu.hammingMinDist - (2 - 1) * m = 1 + 2 * (Cu.hammingMinDist - d) := by omega
          rw [this]; ring
        nlinarith
      exact hplot.trans (hdiv.trans hsub)
  have hC_pos : 0 < Nat.card C := by
    obtain ⟨x, hx, _, _, _⟩ := Set.hammingMinDist_pos_iff.mp (by omega : 0 < C.hammingMinDist)
    exact Nat.card_pos_iff.mpr ⟨⟨x, hx⟩, Set.toFinite C⟩
  have hC_ub : Nat.card C ≤ 2 ^ (n - m) * n :=
    hcard_le.trans (by rw [hα]; exact Nat.mul_le_mul_left _ hCu_le)
  have h2_gt1 : (1 : ℝ) < 2 := by norm_num
  have hlog := Real.logb_le_logb_of_le h2_gt1 (by exact_mod_cast hC_pos)
    (by exact_mod_cast hC_ub : (Nat.card C : ℝ) ≤ (2 : ℝ) ^ (n - m) * (n : ℝ))
  have hn0 : (0 : ℝ) < n := by positivity
  rw [Real.logb_mul (by positivity) (by positivity), Real.logb_pow,
    Real.logb_self_eq_one h2_gt1, mul_one, Nat.cast_sub hm_le_n,
    show (m : ℝ) = 2 * (d : ℝ) - 1 by rw [Nat.cast_sub (by omega : 1 ≤ 2 * d)]; push_cast; rfl]
    at hlog
  rw [hα]; push_cast
  refine (div_le_div_of_nonneg_right hlog hn0.le).trans_eq ?_
  field_simp [hn0.ne']; ring

/-- **Sharpness witness (1)**: without the Plotkin threshold guard `q * d ≤ (q - 1) * n` (or
`max 0`), the unguarded Plotkin rate inequality fails at `α = Fin 2`, `n = 1`, `C = Set.univ`
(`LHS = 1 > 0 = RHS`). -/
theorem not_plotkin_rate_bound_univ_fin_one :
    ¬ (∀ (α : Type) [Fintype α] [DecidableEq α], 2 ≤ Fintype.card α → ∀ (n : ℕ), 1 ≤ n →
        ∀ (C : Set (Fin n → α)), 1 ≤ C.hammingMinDist →
          Real.logb (Fintype.card α) (Nat.card C) / n ≤
            1 - ((Fintype.card α : ℝ) / ((Fintype.card α : ℝ) - 1)) *
              ((C.hammingMinDist : ℝ) / n) +
            (1 + Real.logb (Fintype.card α) n) / n) := by
  intro h
  have hnt : (Set.univ : Set (Fin 1 → Fin 2)).Nontrivial :=
    ⟨fun _ ↦ 0, Set.mem_univ _, fun _ ↦ 1, Set.mem_univ _,
      fun heq ↦ by have := congrFun heq 0; simp at this⟩
  have hinst := h (Fin 2) (by decide) 1 le_rfl (Set.univ : Set (Fin 1 → Fin 2))
    (Nat.succ_le_of_lt (Set.hammingMinDist_pos_iff.mpr hnt))
  have hcard : Nat.card (Set.univ : Set (Fin 1 → Fin 2)) = 2 := by
    simp [Nat.card_eq_fintype_card]
  have hd : (Set.univ : Set (Fin 1 → Fin 2)).hammingMinDist = 1 := by
    have hle := Set.hammingMinDist_le_card (C := (Set.univ : Set (Fin 1 → Fin 2)))
    rw [Fintype.card_fin] at hle
    exact le_antisymm hle ((Set.le_hammingMinDist_iff hnt).mpr fun x _ y _ hxy ↦
      hammingDist_pos.mpr hxy)
  rw [Fintype.card_fin, hcard, hd] at hinst
  norm_num [Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)] at hinst

/-- **Sharpness witness (2)**: without `max 0` or `q * d ≤ (q - 1) * n`, even with `+ 2` in the
remainder term, the binary repetition code of length `4` violates `LHS ≤ RHS` (`1 / 4 > 0`). -/
theorem not_plotkin_rate_bound_repetition_fin_four :
    ¬ (∀ (α : Type) [Fintype α] [DecidableEq α], 2 ≤ Fintype.card α → ∀ (n : ℕ), 1 ≤ n →
        ∀ (C : Set (Fin n → α)), 1 ≤ C.hammingMinDist →
          Real.logb (Fintype.card α) (Nat.card C) / n ≤
            1 - ((Fintype.card α : ℝ) / ((Fintype.card α : ℝ) - 1)) *
              ((C.hammingMinDist : ℝ) / n) +
            (2 + Real.logb (Fintype.card α) n) / n) := by
  intro h
  let x₀ : Fin 4 → Fin 2 := fun _ ↦ 0
  let x₁ : Fin 4 → Fin 2 := fun _ ↦ 1
  have hne : x₀ ≠ x₁ := fun heq ↦ by have := congrFun heq 0; simp [x₀, x₁] at this
  have hd : ({x₀, x₁} : Set (Fin 4 → Fin 2)).hammingMinDist = 4 := by
    rw [Set.hammingMinDist_pair]; simp [x₀, x₁, hammingDist]
  have hinst := h (Fin 2) (by decide) 4 (by decide) ({x₀, x₁} : Set (Fin 4 → Fin 2))
    (by rw [hd]; decide)
  have hcard : Nat.card ({x₀, x₁} : Set (Fin 4 → Fin 2)) = 2 := by
    classical
    rw [Nat.card_eq_fintype_card, ← Set.toFinset_card]; simp [Finset.card_pair hne]
  have hlog4 : Real.logb 2 4 = 2 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.logb_pow,
      Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one]; norm_num
  rw [Fintype.card_fin, hcard, hd] at hinst
  push_cast at hinst
  norm_num [Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), hlog4] at hinst

/-- **Sharpness witness (3)**: even under
`Fintype.card α * C.hammingMinDist ≤ (Fintype.card α - 1) * n`, the quaternary `[6, 3, 4]_4`
hexacode (`TauCeti.Hexacode.galoisFieldCode`) refutes the strengthening with `(1 + logb q n) / n`,
since `LHS = 1 / 2 > (5 / 3 + logb 4 6) / 6`. -/
theorem not_plotkin_rate_bound_hexacode :
    ¬ (∀ (α : Type) [Fintype α] [DecidableEq α], 2 ≤ Fintype.card α → ∀ (n : ℕ), 1 ≤ n →
        ∀ (C : Set (Fin n → α)), 1 ≤ C.hammingMinDist →
          Fintype.card α * C.hammingMinDist ≤ (Fintype.card α - 1) * n →
          Real.logb (Fintype.card α) (Nat.card C) / n ≤
            1 - ((Fintype.card α : ℝ) / ((Fintype.card α : ℝ) - 1)) *
              ((C.hammingMinDist : ℝ) / n) +
            (1 + Real.logb (Fintype.card α) n) / n) := by
  classical
  let := Fintype.ofFinite (GaloisField 2 2)
  intro h
  let C : Set (Fin 6 → GaloisField 2 2) :=
    (TauCeti.Hexacode.galoisFieldCode : Set (Fin 6 → GaloisField 2 2))
  have hq : Fintype.card (GaloisField 2 2) = 4 := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 2 2 (by decide)]; decide
  have hd : C.hammingMinDist = 4 := TauCeti.Hexacode.hammingMinDist_galoisFieldCode
  have hcard : Nat.card C = 64 := TauCeti.Hexacode.natCard_galoisFieldCode
  have hinst := h (GaloisField 2 2) (by rw [hq]; decide) 6 (by decide) C
    (by rw [hd]; decide) (by rw [hq, hd]; decide)
  have hlog64 : Real.logb 4 64 = 3 := by
    rw [show (64 : ℝ) = (4 : ℝ) ^ (3 : ℕ) by norm_num, Real.logb_pow,
      Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 4), mul_one]; norm_num
  have hlog6_lt : Real.logb 4 6 < 4 / 3 := by
    have h4gt1 : (1 : ℝ) < 4 := by norm_num
    rw [Real.logb_lt_iff_lt_rpow h4gt1 (by norm_num : (0 : ℝ) < 6)]
    have hpow : (6 : ℝ) ^ (3 : ℕ) < ((4 : ℝ) ^ ((4 : ℝ) / 3)) ^ (3 : ℕ) := by
      rw [← Real.rpow_natCast ((4 : ℝ) ^ ((4 : ℝ) / 3)) 3, ← Real.rpow_mul (by norm_num)]
      norm_num
    exact lt_of_pow_lt_pow_left₀ 3 (by positivity) hpow
  rw [hq, hcard, hd] at hinst
  push_cast at hinst
  norm_num [hlog64] at hinst
  linarith

end PlotkinRateBound

end CodingTheory
