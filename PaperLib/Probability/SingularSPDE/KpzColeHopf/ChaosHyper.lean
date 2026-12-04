module

public import PaperLib.Probability.SingularSPDE.KpzColeHopf.WickExpansion

import PaperLib.Analysis.BooleanFunction.Hypercontractivity
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Data.Nat.Factorial.DoubleFactorial
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Distributions.Gaussian.PolynomialMemLp

/-!
# Hypercontractivity for Ordered Multiple Wiener–Itô Integrals

Establishes Nelson's Gaussian hypercontractivity moment bounds for ordered multiple Wiener–Itô
integrals `orderedWienerIntegral hW n f` via the Boolean Bonami–Beckner inequality
(`BooleanFunction.HasFourierDegreeLE.cubeLpNorm_le_two`), Rademacher CLT moment convergence,
common space-time refinement of `OrderedRect n`, and $L^2$ density with Fatou's lemma.

## Main declarations

* `memLp_orderedWienerIntegral_two_mul`, `integral_orderedWienerIntegral_pow_two_mul_le`,
  `eLpNorm_orderedWienerIntegral_two_mul_le`.
* `chaos_series_memLp_two_mul`: $L^{2k}(\mu)$ membership and norm/moment bounds for $L^2(\mu)$
  orthogonal Wiener chaos series with summable hypercontractive majorant.
-/

@[expose] public section

open Filter MeasureTheory Set Topology UnitAddTorus
open scoped ENNReal Nat NNReal RealInnerProductSpace

namespace ProbabilityTheory.KpzColeHopf

section RademacherMoments

open BooleanFunction
open CommunicationComplexity (boolSign boolSign_not boolSign_sq)

/-- Normalized Rademacher sum $R^{-1/2} \sum_{r=0}^{R-1} \sigma(y_r)$ on $\{0, 1\}^R$. -/
private noncomputable def radSum (R : ℕ) (y : Fin R → Bool) : ℝ :=
  (Real.sqrt R)⁻¹ * ∑ r : Fin R, boolSign (y r)

private lemma radSum_not (R : ℕ) (y : Fin R → Bool) :
    radSum R (fun r ↦ !y r) = -radSum R y := by
  simp only [radSum, boolSign_not, Finset.sum_neg_distrib, mul_neg]

private lemma cubeExpect_radSum_pow_odd (R d : ℕ) :
    cubeExpect (fun y : Fin R → Bool ↦ (radSum R y) ^ (2 * d + 1)) = 0 := by
  let e : (Fin R → Bool) ≃ (Fin R → Bool) :=
    { toFun := fun y r ↦ !y r
      invFun := fun y r ↦ !y r
      left_inv := fun y ↦ funext fun r ↦ Bool.not_not (y r)
      right_inv := fun y ↦ funext fun r ↦ Bool.not_not (y r) }
  have hflip := cubeExpect_comp_equiv e (fun y : Fin R → Bool ↦ (radSum R y) ^ (2 * d + 1))
  have hneg : (fun y : Fin R → Bool ↦ (radSum R (e y)) ^ (2 * d + 1)) =
      fun y ↦ -((radSum R y) ^ (2 * d + 1)) := funext fun y ↦ by
    change (radSum R (fun r ↦ !y r)) ^ (2 * d + 1) = _
    rw [radSum_not, Odd.neg_pow (odd_two_mul_add_one d)]
  rw [hneg, cubeExpect_neg] at hflip
  linarith

private lemma boolSign_pow_eq (b : Bool) (k : ℕ) :
    (boolSign b) ^ k = if Odd k then boolSign b else 1 := by
  rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · rw [← two_mul]
    have hnot : ¬ Odd (2 * m) := by
      rw [Nat.not_odd_iff_even]; exact ⟨m, two_mul m⟩
    simp only [hnot, ↓reduceIte, pow_mul, boolSign_sq, one_pow]
  · simp only [odd_two_mul_add_one, ↓reduceIte, pow_succ, pow_mul, boolSign_sq, one_pow, one_mul]

/-- Tuples `u : Fin (2 * d) → α` taking values in `S` in which every value occurs either `0` or `2`
times. -/
private def pairTuples {α : Type*} [DecidableEq α] (S : Finset α) (d : ℕ) :
    Finset (Fin (2 * d) → α) :=
  (Fintype.piFinset fun _ : Fin (2 * d) ↦ S).filter fun u ↦
    ∀ a ∈ S, (Finset.univ.filter fun j : Fin (2 * d) ↦ u j = a).card = 0 ∨
      (Finset.univ.filter fun j : Fin (2 * d) ↦ u j = a).card = 2

private lemma mult_cons_insertNth {α : Type*} [DecidableEq α] {d : ℕ} (a₀ : α)
    (j₁ : Fin (2 * d + 1)) (v : Fin (2 * d) → α) (a : α) :
    (Finset.univ.filter fun i : Fin (2 * (d + 1)) ↦
        Fin.cons (α := fun _ ↦ α) a₀ (Fin.insertNth j₁ a₀ v) i = a).card =
      (if a₀ = a then 2 else 0) +
        (Finset.univ.filter fun k : Fin (2 * d) ↦ v k = a).card := by
  simp only [Finset.card_filter]
  change (∑ i : Fin (2 * d + 1 + 1),
      if Fin.cons (α := fun _ ↦ α) a₀ (Fin.insertNth j₁ a₀ v) i = a then 1 else 0) = _
  rw [Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ]
  rw [Fin.sum_univ_succAbove _ j₁]
  simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
  split_ifs <;> omega

private lemma card_pairTuples {α : Type*} [DecidableEq α] (d : ℕ) :
    ∀ S : Finset α, (pairTuples S d).card = (2 * d - 1)‼ * S.card.descFactorial d := by
  induction d with
  | zero =>
    intro S
    have hcard : (pairTuples S 0).card = 1 := by
      have hsing : pairTuples S 0 = {Fin.elim0} := by
        ext u
        simp only [pairTuples, Finset.mem_filter, Finset.mem_singleton, Fintype.mem_piFinset]
        refine ⟨fun _ ↦ funext fun i ↦ Fin.elim0 i, fun _ ↦ ⟨fun i ↦ Fin.elim0 i, fun _ _ ↦
          Or.inl (Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun j _ ↦ Fin.elim0 j))⟩⟩
      rw [hsing, Finset.card_singleton]
    simp [hcard, Nat.doubleFactorial]
  | succ d ih =>
    intro S
    let T : Finset (Σ a₀ : α, Fin (2 * d + 1) × (Fin (2 * d) → α)) :=
      S.sigma fun a₀ ↦ (Finset.univ : Finset (Fin (2 * d + 1))) ×ˢ pairTuples (S.erase a₀) d
    have hT_card : T.card = (2 * (d + 1) - 1)‼ * S.card.descFactorial (d + 1) := by
      rw [Finset.card_sigma]
      have hterm : ∀ a₀ ∈ S, ((Finset.univ : Finset (Fin (2 * d + 1))) ×ˢ
            pairTuples (S.erase a₀) d).card =
          (2 * d + 1) * ((2 * d - 1)‼ * (S.card - 1).descFactorial d) := fun a₀ ha₀ ↦ by
        rw [Finset.card_product, Finset.card_univ, Fintype.card_fin, ih (S.erase a₀),
          Finset.card_erase_of_mem ha₀]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul]
      have hdf : (2 * (d + 1) - 1)‼ = (2 * d + 1) * (2 * d - 1)‼ := by
        cases d with
        | zero => simp [Nat.doubleFactorial]
        | succ d' =>
          have h1 : 2 * (d' + 1 + 1) - 1 = (2 * (d' + 1) - 1) + 2 := by omega
          rw [h1, Nat.doubleFactorial_add_two]
          congr 1
      have hdesc : S.card * (S.card - 1).descFactorial d = S.card.descFactorial (d + 1) := by
        cases hS : S.card with
        | zero => simp
        | succ m =>
          simp only [Nat.add_sub_cancel]
          exact (Nat.succ_descFactorial_succ m d).symm
      rw [hdf, ← hdesc]; ring
    rw [← hT_card]
    refine (Finset.card_bij
      (fun (x : Σ a₀ : α, Fin (2 * d + 1) × (Fin (2 * d) → α)) _ ↦
        Fin.cons x.1 (Fin.insertNth x.2.1 x.1 x.2.2)) ?_ ?_ ?_).symm
    · intro x hx
      rcases x with ⟨a₀, j₁, v⟩
      simp only [T, Finset.mem_sigma, Finset.mem_product, Finset.mem_univ, true_and] at hx
      rcases hx with ⟨ha₀, hv⟩
      simp only [pairTuples, Finset.mem_filter, Fintype.mem_piFinset] at hv ⊢
      have hv_ne : ∀ k : Fin (2 * d), v k ≠ a₀ := fun k ↦ (Finset.mem_erase.mp (hv.1 k)).1
      refine ⟨fun i ↦ ?_, fun a ha ↦ ?_⟩
      · refine Fin.cases ha₀ (fun j ↦ ?_) i
        by_cases hj : j = j₁
        · subst hj; simpa only [Fin.cons_succ, Fin.insertNth_apply_same] using ha₀
        · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hj
          simp only [Fin.cons_succ, Fin.insertNth_apply_succAbove]
          exact Finset.mem_of_mem_erase (hv.1 k)
      · rw [mult_cons_insertNth]
        by_cases haa₀ : a₀ = a
        · subst haa₀
          have h0 : (Finset.univ.filter fun k : Fin (2 * d) ↦ v k = a₀).card = 0 := by
            rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
            exact fun k _ ↦ hv_ne k
          simp [h0]
        · simp only [haa₀, ↓reduceIte, zero_add]
          exact hv.2 a (Finset.mem_erase.mpr ⟨Ne.symm haa₀, ha⟩)
    · intro x₁ hx₁ x₂ hx₂ heq
      rcases x₁ with ⟨a₁, j₁, v₁⟩
      rcases x₂ with ⟨a₂, j₂, v₂⟩
      simp only [T, Finset.mem_sigma, Finset.mem_product, Finset.mem_univ, true_and] at hx₁ hx₂
      have ha : a₁ = a₂ := by
        have h0 := congrFun heq 0
        simpa only [Fin.cons_zero] using h0
      subst ha
      have hv₂_ne : ∀ k : Fin (2 * d), v₂ k ≠ a₁ := fun k ↦ by
        simp only [pairTuples, Finset.mem_filter, Fintype.mem_piFinset] at hx₂
        exact (Finset.mem_erase.mp (hx₂.2.1 k)).1
      have hj : j₁ = j₂ := by
        by_contra hne
        obtain ⟨k, hk⟩ := Fin.exists_succAbove_eq hne
        have h1 := congrFun heq j₁.succ
        simp only [Fin.cons_succ, Fin.insertNth_apply_same] at h1
        rw [← hk, Fin.insertNth_apply_succAbove] at h1
        exact hv₂_ne k h1.symm
      subst hj
      have hv : v₁ = v₂ := funext fun k ↦ by
        have h1 := congrFun heq (j₁.succAbove k).succ
        simpa only [Fin.cons_succ, Fin.insertNth_apply_succAbove] using h1
      subst hv; rfl
    · intro u hu
      simp only [pairTuples, Finset.mem_filter, Fintype.mem_piFinset] at hu
      let a₀ : α := u 0
      have ha₀ : a₀ ∈ S := hu.1 0
      have hmult : (Finset.univ.filter fun i : Fin (2 * (d + 1)) ↦ u i = a₀).card = 2 := by
        have hpos : 0 < (Finset.univ.filter fun i : Fin (2 * (d + 1)) ↦ u i = a₀).card :=
          Finset.card_pos.mpr ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
        rcases hu.2 a₀ ha₀ with h0 | h2
        · omega
        · exact h2
      have htail_card : (Finset.univ.filter fun j : Fin (2 * d + 1) ↦ u j.succ = a₀).card = 1 := by
        rw [Finset.card_filter] at hmult
        change (∑ i : Fin (2 * d + 1 + 1), if u i = a₀ then 1 else 0) = 2 at hmult
        rw [Fin.sum_univ_succ] at hmult
        have h0 : u 0 = a₀ := rfl
        simp only [h0, ↓reduceIte] at hmult
        rw [Finset.card_filter]; omega
      obtain ⟨j₁, hj₁_eq⟩ := Finset.card_eq_one.mp htail_card
      have hj₁_in : j₁ ∈ Finset.univ.filter (fun j : Fin (2 * d + 1) ↦ u j.succ = a₀) :=
        hj₁_eq.symm ▸ Finset.mem_singleton_self j₁
      have hj₁_mem : u j₁.succ = a₀ := (Finset.mem_filter.mp hj₁_in).2
      have hj₁_uniq : ∀ j : Fin (2 * d + 1), u j.succ = a₀ → j = j₁ := fun j hj ↦ by
        have hmem : j ∈ ({j₁} : Finset (Fin (2 * d + 1))) :=
          hj₁_eq ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩
        exact Finset.mem_singleton.mp hmem
      let v : Fin (2 * d) → α := fun k ↦ u (j₁.succAbove k).succ
      have hu_eq : Fin.cons a₀ (Fin.insertNth j₁ a₀ v) = u := funext fun i ↦ by
        refine Fin.cases rfl (fun j ↦ ?_) i
        by_cases hj : j = j₁
        · subst hj; simp only [Fin.cons_succ, Fin.insertNth_apply_same, hj₁_mem]
        · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hj
          simp only [Fin.cons_succ, Fin.insertNth_apply_succAbove, v]
      have hv_mem : v ∈ pairTuples (S.erase a₀) d := by
        simp only [pairTuples, Finset.mem_filter, Fintype.mem_piFinset]
        refine ⟨fun k ↦ Finset.mem_erase.mpr ⟨fun h ↦ Fin.succAbove_ne j₁ k (hj₁_uniq _ h),
          hu.1 _⟩, fun a ha ↦ ?_⟩
        obtain ⟨hne, haS⟩ := Finset.mem_erase.mp ha
        have hm := mult_cons_insertNth a₀ j₁ v a
        rw [hu_eq] at hm
        have hne' : a₀ ≠ a := Ne.symm hne
        simp only [hne', ↓reduceIte, zero_add] at hm
        rw [← hm]; exact hu.2 a haS
      exact ⟨⟨a₀, j₁, v⟩, Finset.mem_sigma.mpr ⟨ha₀, Finset.mem_product.mpr
        ⟨Finset.mem_univ j₁, hv_mem⟩⟩, hu_eq⟩

private lemma tendsto_cubeExpect_radSum_pow_even (d : ℕ) :
    Tendsto (fun R : ℕ ↦ cubeExpect (fun y : Fin R → Bool ↦ (radSum R y) ^ (2 * d)))
      atTop (𝓝 (((2 * d - 1 : ℕ)‼ : ℝ))) := by
  let mult : ∀ {R : ℕ}, (Fin (2 * d) → Fin R) → Fin R → ℕ :=
    fun u r ↦ (Finset.univ.filter fun j : Fin (2 * d) ↦ u j = r).card
  let E : ∀ R : ℕ, Finset (Fin (2 * d) → Fin R) := fun R ↦
    Finset.univ.filter fun u ↦ ∀ r : Fin R, Even (mult u r)
  let P : ∀ R : ℕ, Finset (Fin (2 * d) → Fin R) := fun R ↦
    pairTuples (Finset.univ : Finset (Fin R)) d
  let Q : ∀ R : ℕ, Finset (Fin (2 * d) → Fin R) := fun R ↦
    (E R).filter fun u ↦ ¬ ∀ r : Fin R, mult u r = 0 ∨ mult u r = 2
  have hexpect_eq : ∀ R : ℕ, 1 ≤ R →
      cubeExpect (fun y : Fin R → Bool ↦ (radSum R y) ^ (2 * d)) =
        ((P R).card : ℝ) / (R : ℝ) ^ d + ((Q R).card : ℝ) / (R : ℝ) ^ d := fun R hR ↦ by
    have hRpos : (0 : ℝ) < R := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
    have hscale : ((Real.sqrt R)⁻¹) ^ (2 * d) = ((R : ℝ) ^ d)⁻¹ := by
      rw [pow_mul, inv_pow, Real.sq_sqrt hRpos.le, ← inv_pow]
    have hpow : (fun y : Fin R → Bool ↦ (radSum R y) ^ (2 * d)) =
        fun y ↦ ((R : ℝ) ^ d)⁻¹ * ∑ u : Fin (2 * d) → Fin R,
          walshChar (Finset.univ.filter fun r : Fin R ↦ Odd (mult u r)) y := funext fun y ↦ by
      dsimp only [radSum]
      rw [mul_pow, hscale]
      congr 1
      rw [Finset.sum_pow']
      have hpi : Fintype.piFinset (fun _ : Fin (2 * d) ↦ (Finset.univ : Finset (Fin R))) =
          Finset.univ := by ext u; simp
      rw [hpi]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [← Finset.prod_fiberwise_of_maps_to (g := u) (t := Finset.univ)
        (fun _ _ ↦ Finset.mem_univ _)]
      have hinner : ∀ r : Fin R,
          ∏ j ∈ Finset.univ.filter (fun j : Fin (2 * d) ↦ u j = r), boolSign (y (u j)) =
            if Odd (mult u r) then boolSign (y r) else 1 := fun r ↦ by
        have hcongr : ∏ j ∈ Finset.univ.filter (fun j : Fin (2 * d) ↦ u j = r),
              boolSign (y (u j)) =
            ∏ _j ∈ Finset.univ.filter (fun j : Fin (2 * d) ↦ u j = r), boolSign (y r) :=
          Finset.prod_congr rfl fun j hj ↦ by rw [(Finset.mem_filter.mp hj).2]
        rw [hcongr, Finset.prod_const, boolSign_pow_eq]
      simp_rw [hinner, Finset.prod_ite, Finset.prod_const_one, mul_one, walshChar_def]
    rw [hpow, cubeExpect_smul, cubeExpect_sum]
    simp_rw [cubeExpect_walshChar]
    have hcardE : (∑ u : Fin (2 * d) → Fin R,
        if (Finset.univ.filter fun r : Fin R ↦ Odd (mult u r)).Nonempty then (0 : ℝ) else 1) =
        ((E R).card : ℝ) := by
      have hite : ∀ u : Fin (2 * d) → Fin R,
          (if (Finset.univ.filter fun r : Fin R ↦ Odd (mult u r)).Nonempty then (0 : ℝ) else 1) =
            if ∀ r : Fin R, Even (mult u r) then 1 else 0 := fun u ↦ by
        have hiff : ¬ (Finset.univ.filter fun r : Fin R ↦ Odd (mult u r)).Nonempty ↔
            ∀ r : Fin R, Even (mult u r) := by
          simp only [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff,
            Finset.mem_univ, true_implies, Nat.not_odd_iff_even]
        by_cases h1 : (Finset.univ.filter fun r : Fin R ↦ Odd (mult u r)).Nonempty
        · simp [h1, ← hiff]
        · simp [h1, ← hiff]
      simp_rw [hite, Finset.sum_boole, E]
    rw [hcardE, inv_mul_eq_div]
    have hPE : (E R).filter (fun u ↦ ∀ r : Fin R, mult u r = 0 ∨ mult u r = 2) = P R := by
      ext u
      simp only [E, P, pairTuples, Finset.mem_filter, Finset.mem_univ, true_and,
        Fintype.mem_piFinset, true_implies, implies_true]
      refine ⟨fun h ↦ h.2, fun h ↦ ⟨fun r ↦ ?_, h⟩⟩
      rcases h r with h0 | h2
      · dsimp only [mult]; rw [h0]; exact ⟨0, rfl⟩
      · dsimp only [mult]; rw [h2]; exact ⟨1, rfl⟩
    have hsplit : (E R).card = (P R).card + (Q R).card := by
      rw [← hPE]; exact (Finset.card_filter_add_card_filter_not _).symm
    rw [hsplit, Nat.cast_add, add_div]
  have hP_tend : Tendsto (fun R : ℕ ↦ ((P R).card : ℝ) / (R : ℝ) ^ d)
      atTop (𝓝 (((2 * d - 1 : ℕ)‼ : ℝ))) := by
    have hprod_tend : Tendsto (fun R : ℕ ↦ ∏ j ∈ Finset.range d, (1 - (j : ℝ) / (R : ℝ)))
        atTop (𝓝 (∏ _j ∈ Finset.range d, (1 : ℝ))) :=
      tendsto_finsetProd _ fun j _ ↦ by
        have h1 : Tendsto (fun R : ℕ ↦ (1 : ℝ) - (j : ℝ) / (R : ℝ)) atTop (𝓝 (1 - 0)) :=
          tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
        simpa only [sub_zero] using h1
    simp only [Finset.prod_const_one] at hprod_tend
    have hmul := hprod_tend.const_mul (((2 * d - 1 : ℕ)‼ : ℝ))
    rw [mul_one] at hmul
    refine hmul.congr' ?_
    filter_upwards [eventually_ge_atTop (max 1 d)] with R hR
    have hR1 : 1 ≤ R := (le_max_left 1 d).trans hR
    have hRd : d ≤ R := (le_max_right 1 d).trans hR
    have hRpos : (0 : ℝ) < R := Nat.cast_pos.mpr (by omega)
    have hPcard : (P R).card = (2 * d - 1)‼ * R.descFactorial d := by
      simpa [P] using card_pairTuples d (Finset.univ : Finset (Fin R))
    rw [hPcard, Nat.cast_mul, mul_div_assoc, Nat.descFactorial_eq_prod_range, Nat.cast_prod]
    congr 1
    have hpow : (R : ℝ) ^ d = ∏ _j ∈ Finset.range d, (R : ℝ) := by
      rw [Finset.prod_const, Finset.card_range]
    rw [hpow, ← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun j hj ↦ ?_
    have hjR : j ≤ R := (Finset.mem_range.mp hj).le.trans hRd
    rw [Nat.cast_sub hjR, sub_div, div_self hRpos.ne']
  have hQ_tend : Tendsto (fun R : ℕ ↦ ((Q R).card : ℝ) / (R : ℝ) ^ d) atTop (𝓝 0) := by
    cases d with
    | zero =>
      refine tendsto_const_nhds.congr fun R ↦ ?_
      have hQ0 : Q R = ∅ := by
        ext u; simp only [Q, E, mult, Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
        intro _; push Not; intro r; left
        exact Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun j _ ↦ Fin.elim0 j)
      simp [hQ0]
    | succ d' =>
      have hbound : ∀ᶠ R : ℕ in atTop,
          ((Q R).card : ℝ) / (R : ℝ) ^ (d' + 1) ≤ ((d' : ℝ) ^ (2 * (d' + 1))) / (R : ℝ) := by
        filter_upwards [eventually_ge_atTop (d' + 1)] with R hR
        have hRpos : (0 : ℝ) < R := Nat.cast_pos.mpr (by omega)
        have hsub : Q R ⊆ ((Finset.univ : Finset (Fin R)).powersetCard d').biUnion
            (fun T ↦ Fintype.piFinset fun _ : Fin (2 * (d' + 1)) ↦ T) := by
          intro u hu
          simp only [Q, E, Finset.mem_filter, Finset.mem_univ, true_and] at hu
          rcases hu with ⟨heven, hnot⟩
          push Not at hnot
          obtain ⟨r₀, hr0, hr2⟩ := hnot
          have hr4 : 4 ≤ mult u r₀ := by
            obtain ⟨k, hk⟩ := heven r₀; omega
          have hr0_img : r₀ ∈ Finset.univ.image u := by
            have hpos : 0 < mult u r₀ := by omega
            obtain ⟨j, hj⟩ := Finset.card_pos.mp hpos
            exact Finset.mem_image.mpr ⟨j, Finset.mem_univ j, (Finset.mem_filter.mp hj).2⟩
          have hsum_mult : ∑ r ∈ Finset.univ.image u, mult u r = 2 * (d' + 1) := by
            have hfib := Finset.sum_card_fiberwise_eq_card_filter
              (s := (Finset.univ : Finset (Fin (2 * (d' + 1))))) (t := Finset.univ.image u) (g := u)
            have hfilt : (Finset.univ.filter fun j : Fin (2 * (d' + 1)) ↦
                u j ∈ Finset.univ.image u) = Finset.univ :=
              Finset.filter_true_of_mem fun j _ ↦ Finset.mem_image_of_mem u (Finset.mem_univ j)
            simpa only [mult, hfilt, Finset.card_univ, Fintype.card_fin] using hfib
          have hge2 : ∀ r ∈ (Finset.univ.image u).erase r₀, 2 ≤ mult u r := fun r hr ↦ by
            obtain ⟨j, _, hj⟩ := Finset.mem_image.mp (Finset.mem_of_mem_erase hr)
            have hpos : 0 < mult u r :=
              Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩
            obtain ⟨k, hk⟩ := heven r; omega
          have hsum_ge : 4 + 2 * ((Finset.univ.image u).card - 1) ≤ 2 * (d' + 1) := by
            have hsplit_sum : mult u r₀ + ∑ r ∈ (Finset.univ.image u).erase r₀, mult u r =
                ∑ r ∈ Finset.univ.image u, mult u r := Finset.add_sum_erase _ _ hr0_img
            have htail : 2 * ((Finset.univ.image u).card - 1) ≤
                ∑ r ∈ (Finset.univ.image u).erase r₀, mult u r := by
              calc 2 * ((Finset.univ.image u).card - 1)
                  = ∑ _r ∈ (Finset.univ.image u).erase r₀, 2 := by
                    rw [Finset.sum_const, Finset.card_erase_of_mem hr0_img, smul_eq_mul, mul_comm]
                _ ≤ ∑ r ∈ (Finset.univ.image u).erase r₀, mult u r := Finset.sum_le_sum hge2
            omega
          have himg_le : (Finset.univ.image u).card ≤ d' := by
            have hpos : 1 ≤ (Finset.univ.image u).card := Finset.card_pos.mpr ⟨r₀, hr0_img⟩
            omega
          obtain ⟨T, himgT, _, hTcard⟩ := Finset.exists_subsuperset_card_eq
            (Finset.subset_univ (Finset.univ.image u)) himg_le
            (by simpa [Finset.card_univ, Fintype.card_fin] using Nat.le_of_succ_le hR)
          refine Finset.mem_biUnion.mpr ⟨T, Finset.mem_powersetCard.mpr
            ⟨Finset.subset_univ T, hTcard⟩, Fintype.mem_piFinset.mpr fun j ↦
            himgT (Finset.mem_image_of_mem u (Finset.mem_univ j))⟩
        have hQ_card : (Q R).card ≤ R.choose d' * d' ^ (2 * (d' + 1)) := by
          calc (Q R).card
              ≤ (((Finset.univ : Finset (Fin R)).powersetCard d').biUnion
                  (fun T ↦ Fintype.piFinset fun _ : Fin (2 * (d' + 1)) ↦ T)).card :=
                Finset.card_le_card hsub
            _ ≤ ∑ T ∈ (Finset.univ : Finset (Fin R)).powersetCard d',
                  (Fintype.piFinset fun _ : Fin (2 * (d' + 1)) ↦ T).card :=
                Finset.card_biUnion_le
            _ = ∑ _T ∈ (Finset.univ : Finset (Fin R)).powersetCard d', d' ^ (2 * (d' + 1)) := by
                refine Finset.sum_congr rfl fun T hT ↦ ?_
                rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
                  (Finset.mem_powersetCard.mp hT).2]
            _ = R.choose d' * d' ^ (2 * (d' + 1)) := by
                rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
                  smul_eq_mul]
        have hch : (R.choose d' : ℝ) ≤ (R : ℝ) ^ d' := by
          have h1 : (R.choose d' : ℝ) ≤ (R : ℝ) ^ d' / (Nat.factorial d' : ℝ) :=
            Nat.choose_le_pow_div d' R
          have hfac : (1 : ℝ) ≤ (Nat.factorial d' : ℝ) := by
            exact_mod_cast Nat.factorial_pos d'
          exact h1.trans (div_le_self (by positivity) hfac)
        have hnum : ((Q R).card : ℝ) ≤ (R : ℝ) ^ d' * (d' : ℝ) ^ (2 * (d' + 1)) := by
          have hcast : ((Q R).card : ℝ) ≤ (R.choose d' : ℝ) * (d' : ℝ) ^ (2 * (d' + 1)) := by
            exact_mod_cast hQ_card
          exact hcast.trans (mul_le_mul_of_nonneg_right hch (by positivity))
        calc ((Q R).card : ℝ) / (R : ℝ) ^ (d' + 1)
            ≤ ((R : ℝ) ^ d' * (d' : ℝ) ^ (2 * (d' + 1))) / (R : ℝ) ^ (d' + 1) :=
              div_le_div_of_nonneg_right hnum (by positivity)
          _ = ((d' : ℝ) ^ (2 * (d' + 1))) / (R : ℝ) := by
              rw [pow_succ, mul_div_mul_left _ _ (by positivity)]
      refine squeeze_zero' (Eventually.of_forall fun R ↦ by positivity) hbound ?_
      exact tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hsum := hP_tend.add hQ_tend
  rw [add_zero] at hsum
  refine hsum.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with R hR
  exact (hexpect_eq R hR).symm

private lemma tendsto_cubeExpect_radSum_pow (m : ℕ) :
    Tendsto (fun R : ℕ ↦ cubeExpect (fun y : Fin R → Bool ↦ (radSum R y) ^ m))
      atTop (𝓝 (∫ x : ℝ, x ^ m ∂gaussianReal 0 1)) := by
  rcases Nat.even_or_odd m with ⟨d, rfl⟩ | ⟨d, rfl⟩
  · rw [← two_mul]
    have hgauss : ∫ x : ℝ, x ^ (2 * d) ∂gaussianReal 0 1 = ((2 * d - 1 : ℕ)‼ : ℝ) := by
      simpa only [sub_zero, NNReal.coe_one, one_pow, one_mul] using
        TauCeti.Probability.integral_sub_pow_two_mul_gaussianReal 0 1 d
    rw [hgauss]; exact tendsto_cubeExpect_radSum_pow_even d
  · have hgauss : ∫ x : ℝ, x ^ (2 * d + 1) ∂gaussianReal 0 1 = 0 := by
      have h := TauCeti.Probability.centralMoment_id_two_mul_add_one_gaussianReal 0 1 d
      simpa only [centralMoment, Pi.sub_apply, Pi.pow_apply, id_eq, integral_id_gaussianReal,
        sub_zero] using h
    rw [hgauss]
    exact tendsto_const_nhds.congr fun R ↦ (cubeExpect_radSum_pow_odd R d).symm

end RademacherMoments

section MultilinearHyper

open BooleanFunction
open CommunicationComplexity (boolSign)

/-- Multilinear polynomial of degree at most `n` in `ι`-indexed variables. -/
private def mlPoly {ι : Type*} [Fintype ι] (n : ℕ)
    (coeff : Finset ι → ℝ) (x : ι → ℝ) : ℝ :=
  ∑ A ∈ Finset.univ.filter (fun A : Finset ι ↦ A.card ≤ n), coeff A * ∏ i ∈ A, x i

private lemma mlPoly_pow_eq {ι : Type*} [Fintype ι] [DecidableEq ι] (n m : ℕ)
    (coeff : Finset ι → ℝ) (x : ι → ℝ) :
    (mlPoly n coeff x) ^ m =
      ∑ α ∈ Fintype.piFinset (fun _ : Fin m ↦ Finset.univ.filter (fun A : Finset ι ↦ A.card ≤ n)),
        (∏ j : Fin m, coeff (α j)) *
          ∏ i : ι, (x i) ^ (Finset.univ.filter fun j : Fin m ↦ i ∈ α j).card := by
  dsimp only [mlPoly]
  rw [Finset.sum_pow']
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [Finset.prod_mul_distrib]
  congr 1
  have h1 : ∀ j : Fin m, ∏ i ∈ α j, x i = ∏ i : ι, if i ∈ α j then x i else 1 := fun j ↦ by
    rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.filter_mem_eq_inter,
      Finset.univ_inter]
  simp_rw [h1]
  rw [Finset.prod_comm]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]

private lemma cubeExpect_prod_curry {ι : Type*} [Fintype ι] (R : ℕ)
    (f : ι → (Fin R → Bool) → ℝ) :
    cubeExpect (fun y : ι × Fin R → Bool ↦ ∏ i : ι, f i (fun r ↦ y (i, r))) =
      ∏ i : ι, cubeExpect (f i) := by
  classical
  simp only [cubeExpect_def, Fintype.card_prod, Fintype.card_fin, pow_mul]
  have hden : ((2 : ℝ) ^ Fintype.card ι) ^ R = ∏ _i : ι, (2 : ℝ) ^ R := by
    rw [Finset.prod_const, Finset.card_univ, ← pow_mul, mul_comm, pow_mul]
  rw [hden, Finset.prod_div_distrib]
  congr 1
  let e : (ι × Fin R → Bool) ≃ (ι → Fin R → Bool) := Equiv.curry ι (Fin R) Bool
  trans ∑ z : ι → Fin R → Bool, ∏ i : ι, f i (z i)
  · convert Fintype.sum_equiv e (fun y : ι × Fin R → Bool ↦ ∏ i : ι, f i (fun r ↦ y (i, r)))
      (fun z : ι → Fin R → Bool ↦ ∏ i : ι, f i (z i)) (fun _ ↦ rfl)
  · have hpi : (Finset.univ : Finset (ι → Fin R → Bool)) =
        Fintype.piFinset (fun _ : ι ↦ (Finset.univ : Finset (Fin R → Bool))) := by
      ext z; simp
    rw [hpi, Finset.sum_prod_piFinset]
    convert rfl

private lemma hasFourierDegreeLE_radCoord {ι : Type*} [Fintype ι] (R : ℕ) (i : ι) :
    HasFourierDegreeLE 1 (fun y : ι × Fin R → Bool ↦ radSum R (fun r ↦ y (i, r))) := by
  classical
  have heq : (fun y : ι × Fin R → Bool ↦ radSum R (fun r ↦ y (i, r))) =
      fun y ↦ (Real.sqrt R)⁻¹ * ∑ r : Fin R, walshChar ({(i, r)} : Finset (ι × Fin R)) y :=
    funext fun y ↦ by simp [radSum, walshChar_def]
  rw [heq]
  refine HasFourierDegreeLE.smul _ ?_
  have hsum : ∀ s : Finset (Fin R),
      HasFourierDegreeLE 1 (fun y : ι × Fin R → Bool ↦
        ∑ r ∈ s, walshChar ({(i, r)} : Finset (ι × Fin R)) y) := fun s ↦ by
    induction s using Finset.cons_induction with
    | empty =>
      simp only [Finset.sum_empty]
      exact hasFourierDegreeLE_zero (ι := ι × Fin R) 1
    | cons r s hrs ih =>
      simp_rw [Finset.sum_cons]
      exact (hasFourierDegreeLE_walshChar (d := 1) (S := {(i, r)}) (by simp)).add ih
  exact hsum Finset.univ

private lemma hasFourierDegreeLE_mlPoly_rad {ι : Type*} [Fintype ι]
    (n R : ℕ) (coeff : Finset ι → ℝ) :
    HasFourierDegreeLE n (fun y : ι × Fin R → Bool ↦
      mlPoly n coeff (fun i ↦ radSum R (fun r ↦ y (i, r)))) := by
  have hprod : ∀ A : Finset ι,
      HasFourierDegreeLE A.card (fun y : ι × Fin R → Bool ↦
        ∏ i ∈ A, radSum R (fun r ↦ y (i, r))) := fun A ↦ by
    induction A using Finset.cons_induction with
    | empty =>
      simp only [Finset.prod_empty, Finset.card_empty]
      exact hasFourierDegreeLE_const (ι := ι × Fin R) 0 1
    | cons i A hiA ih =>
      simp_rw [Finset.prod_cons, Finset.card_cons, add_comm A.card 1]
      exact (hasFourierDegreeLE_radCoord R i).mul ih
  have hsum : ∀ s : Finset (Finset ι), (∀ A ∈ s, A.card ≤ n) →
      HasFourierDegreeLE n (fun y : ι × Fin R → Bool ↦
        ∑ A ∈ s, coeff A * ∏ i ∈ A, radSum R (fun r ↦ y (i, r))) := fun s hs ↦ by
    induction s using Finset.cons_induction with
    | empty =>
      simp only [Finset.sum_empty]
      exact hasFourierDegreeLE_zero (ι := ι × Fin R) n
    | cons A s hAs ih =>
      simp_rw [Finset.sum_cons]
      have hA : A.card ≤ n := hs A (Finset.mem_cons_self A s)
      have hs' : ∀ B ∈ s, B.card ≤ n := fun B hB ↦ hs B (Finset.mem_cons_of_mem hB)
      exact ((hprod A).mono hA).smul (coeff A) |>.add (ih hs')
  exact hsum _ fun A hA ↦ (Finset.mem_filter.mp hA).2

private lemma memLp_mlPoly_and_integral_pow_two_mul_le {Ω ι : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [Fintype ι] {G : ι → Ω → ℝ}
    (hG_ind : iIndepFun G μ) (hG_law : ∀ i, HasLaw (G i) (gaussianReal 0 1) μ)
    (n k : ℕ) (hk : 1 ≤ k) (coeff : Finset ι → ℝ) :
    MemLp (fun om ↦ mlPoly n coeff (fun i ↦ G i om)) (2 * k : ℕ) μ ∧
      ∫ om, (mlPoly n coeff (fun i ↦ G i om)) ^ (2 * k) ∂μ ≤
        ((2 * k - 1 : ℝ) ^ (k * n)) *
          (∫ om, (mlPoly n coeff (fun i ↦ G i om)) ^ 2 ∂μ) ^ k := by
  classical
  have : IsProbabilityMeasure μ := hG_ind.isProbabilityMeasure
  have hG_aem : ∀ i, AEMeasurable (G i) μ := fun i ↦ (hG_law i).aemeasurable
  have hG_pi_aem : AEMeasurable (fun om i ↦ G i om) μ := aemeasurable_pi_iff.mpr hG_aem
  have hmap_pi : μ.map (fun om i ↦ G i om) = Measure.pi (fun _ : ι ↦ gaussianReal 0 1) := by
    rw [hG_ind.map_fun_eq_pi_map hG_aem]
    congr 1; funext i; exact (hG_law i).map_eq
  have hprod_int_and_eq : ∀ (e : ι → ℕ),
      Integrable (fun om ↦ ∏ i : ι, (G i om) ^ (e i)) μ ∧
        ∫ om, (∏ i : ι, (G i om) ^ (e i)) ∂μ =
          ∏ i : ι, ∫ x : ℝ, x ^ (e i) ∂gaussianReal 0 1 := fun e ↦ by
    let F : (ι → ℝ) → ℝ := fun x ↦ ∏ i : ι, (x i) ^ (e i)
    have hF_int : Integrable F (Measure.pi fun _ : ι ↦ gaussianReal 0 1) :=
      Integrable.fintype_prod (f := fun i x ↦ x ^ (e i))
        (fun i ↦ TauCeti.integrable_pow_gaussianReal 0 1 (e i))
    have hF_meas : AEStronglyMeasurable F (μ.map (fun om i ↦ G i om)) := by
      rw [hmap_pi]; exact hF_int.aestronglyMeasurable
    have hint : Integrable (fun om ↦ F (fun i ↦ G i om)) μ := by
      have h1 : Integrable (F ∘ fun om i ↦ G i om) μ :=
        (integrable_map_measure hF_meas hG_pi_aem).mp (hmap_pi.symm ▸ hF_int)
      exact h1
    have heq : ∫ om, (∏ i : ι, (G i om) ^ (e i)) ∂μ =
        ∏ i : ι, ∫ x : ℝ, x ^ (e i) ∂gaussianReal 0 1 := by
      have h1 := integral_map hG_pi_aem hF_meas
      rw [hmap_pi] at h1
      dsimp only [F, Function.comp_apply] at h1
      rw [← h1]
      exact integral_fintype_prod_eq_prod (f := fun i x ↦ x ^ (e i))
    exact ⟨hint, heq⟩
  have hpow_int_and_tend : ∀ m : ℕ,
      Integrable (fun om ↦ (mlPoly n coeff (fun i ↦ G i om)) ^ m) μ ∧
        Tendsto (fun R : ℕ ↦ cubeExpect (fun y : ι × Fin R → Bool ↦
            (mlPoly n coeff (fun i ↦ radSum R (fun r ↦ y (i, r)))) ^ m))
          atTop (𝓝 (∫ om, (mlPoly n coeff (fun i ↦ G i om)) ^ m ∂μ)) := fun m ↦ by
    have hG_exp : (fun om ↦ (mlPoly n coeff (fun i ↦ G i om)) ^ m) =
        fun om ↦ ∑ α ∈ Fintype.piFinset (fun _ : Fin m ↦
            Finset.univ.filter (fun A : Finset ι ↦ A.card ≤ n)),
          (∏ j : Fin m, coeff (α j)) *
            ∏ i : ι, (G i om) ^ (Finset.univ.filter fun j : Fin m ↦ i ∈ α j).card :=
      funext fun om ↦ mlPoly_pow_eq n m coeff (fun i ↦ G i om)
    have hterm_int : ∀ α : Fin m → Finset ι,
        Integrable (fun om ↦ (∏ j : Fin m, coeff (α j)) *
            ∏ i : ι, (G i om) ^ (Finset.univ.filter fun j : Fin m ↦ i ∈ α j).card) μ :=
      fun α ↦ (hprod_int_and_eq _).1.const_mul _
    have hint : Integrable (fun om ↦ (mlPoly n coeff (fun i ↦ G i om)) ^ m) μ := by
      rw [hG_exp]; exact integrable_finsetSum _ fun α _ ↦ hterm_int α
    have hG_val : ∫ om, (mlPoly n coeff (fun i ↦ G i om)) ^ m ∂μ =
        ∑ α ∈ Fintype.piFinset (fun _ : Fin m ↦
            Finset.univ.filter (fun A : Finset ι ↦ A.card ≤ n)),
          (∏ j : Fin m, coeff (α j)) *
            ∏ i : ι, ∫ x : ℝ, x ^ (Finset.univ.filter fun j : Fin m ↦ i ∈ α j).card
              ∂gaussianReal 0 1 := by
      rw [hG_exp, integral_finsetSum _ fun α _ ↦ hterm_int α]
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      rw [integral_const_mul, (hprod_int_and_eq _).2]
    have hrad_val : ∀ R : ℕ,
        cubeExpect (fun y : ι × Fin R → Bool ↦
            (mlPoly n coeff (fun i ↦ radSum R (fun r ↦ y (i, r)))) ^ m) =
          ∑ α ∈ Fintype.piFinset (fun _ : Fin m ↦
              Finset.univ.filter (fun A : Finset ι ↦ A.card ≤ n)),
            (∏ j : Fin m, coeff (α j)) *
              ∏ i : ι, cubeExpect (fun w : Fin R → Bool ↦
                (radSum R w) ^ (Finset.univ.filter fun j : Fin m ↦ i ∈ α j).card) := fun R ↦ by
      have hexp : (fun y : ι × Fin R → Bool ↦
            (mlPoly n coeff (fun i ↦ radSum R (fun r ↦ y (i, r)))) ^ m) =
          fun y ↦ ∑ α ∈ Fintype.piFinset (fun _ : Fin m ↦
              Finset.univ.filter (fun A : Finset ι ↦ A.card ≤ n)),
            (∏ j : Fin m, coeff (α j)) *
              ∏ i : ι, (radSum R (fun r ↦ y (i, r))) ^
                (Finset.univ.filter fun j : Fin m ↦ i ∈ α j).card :=
        funext fun y ↦ mlPoly_pow_eq n m coeff (fun i ↦ radSum R (fun r ↦ y (i, r)))
      rw [hexp, cubeExpect_sum]
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      rw [cubeExpect_smul, cubeExpect_prod_curry R
        (fun i w ↦ (radSum R w) ^ (Finset.univ.filter fun j : Fin m ↦ i ∈ α j).card)]
    refine ⟨hint, ?_⟩
    rw [hG_val]
    simp_rw [hrad_val]
    refine tendsto_finsetSum _ fun α _ ↦ ?_
    exact (tendsto_finsetProd _ fun i _ ↦ tendsto_cubeExpect_radSum_pow _).const_mul _
  have hmemLp : MemLp (fun om ↦ mlPoly n coeff (fun i ↦ G i om)) (2 * k : ℕ) μ := by
    have haesm : AEStronglyMeasurable (fun om ↦ mlPoly n coeff (fun i ↦ G i om)) μ := by
      dsimp only [mlPoly]
      refine Finset.aestronglyMeasurable_fun_sum _ fun A _ ↦ ?_
      exact (Finset.aestronglyMeasurable_fun_prod A fun i _ ↦
        (hG_aem i).aestronglyMeasurable).const_mul (coeff A)
    have h2k_pos : (0 : ℝ) < (2 * k : ℕ) := by exact_mod_cast (by omega : 0 < 2 * k)
    have h2k_ne0 : ((2 * k : ℕ) : ℝ≥0∞) ≠ 0 := by exact_mod_cast (by omega : 2 * k ≠ 0)
    have h2k_top : ((2 * k : ℕ) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top (2 * k)
    rw [MemLp, eLpNorm_eq_lintegral_rpow_eNorm_toReal h2k_ne0 h2k_top haesm, ENNReal.toReal_natCast]
    have hfin : (∫⁻ om, ‖mlPoly n coeff (fun i ↦ G i om)‖ₑ ^ ((2 * k : ℕ) : ℝ) ∂μ) < ⊤ := by
      have heq : (fun om ↦ ‖mlPoly n coeff (fun i ↦ G i om)‖ₑ ^ ((2 * k : ℕ) : ℝ)) =
          fun om ↦ ENNReal.ofReal ((mlPoly n coeff (fun i ↦ G i om)) ^ (2 * k)) :=
        funext fun om ↦ by
        rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) h2k_pos.le,
          Real.rpow_natCast, pow_mul, sq_abs, ← pow_mul]
      rw [heq, ← ofReal_integral_eq_lintegral_ofReal (hpow_int_and_tend (2 * k)).1
        (.of_forall fun om ↦ by dsimp only; rw [pow_mul]; positivity)]
      exact ENNReal.ofReal_lt_top
    exact ENNReal.rpow_lt_top_of_nonneg (by positivity) hfin.ne
  refine ⟨hmemLp, ?_⟩
  have hR_bound : ∀ R : ℕ,
      cubeExpect (fun y : ι × Fin R → Bool ↦
          (mlPoly n coeff (fun i ↦ radSum R (fun r ↦ y (i, r)))) ^ (2 * k)) ≤
        ((2 * k - 1 : ℝ) ^ (k * n)) *
          (cubeExpect (fun y : ι × Fin R → Bool ↦
            (mlPoly n coeff (fun i ↦ radSum R (fun r ↦ y (i, r)))) ^ 2)) ^ k := fun R ↦ by
    let F : (ι × Fin R → Bool) → ℝ := fun y ↦ mlPoly n coeff (fun i ↦ radSum R (fun r ↦ y (i, r)))
    have hdeg : HasFourierDegreeLE n F := hasFourierDegreeLE_mlPoly_rad n R coeff
    have hq2 : (2 : ℝ) ≤ (2 * k : ℕ) := by exact_mod_cast (by omega : 2 ≤ 2 * k)
    have hq0 : (0 : ℝ) < (2 * k : ℕ) := by linarith
    have hbb := hdeg.cubeLpNorm_le_two hq2
    have hpow := pow_le_pow_left₀ (cubeLpNorm_nonneg _ F) hbb (2 * k)
    have hlhs : cubeLpNorm ((2 * k : ℕ) : ℝ) F ^ (2 * k) =
        cubeExpect (fun y ↦ (F y) ^ (2 * k)) := by
      rw [← Real.rpow_natCast (cubeLpNorm _ F), cubeLpNorm_rpow hq0 F]
      refine congrArg cubeExpect (funext fun y ↦ ?_)
      rw [Real.rpow_natCast, pow_mul, sq_abs, ← pow_mul]
    have h2k_cast : ((2 * k : ℕ) : ℝ) - 1 = (2 * k - 1 : ℝ) := by push_cast; ring
    have h2k1_nn : (0 : ℝ) ≤ 2 * k - 1 := by
      have : (1 : ℝ) ≤ k := by exact_mod_cast hk
      linarith
    have hconst : ((((2 * k : ℕ) : ℝ) - 1) ^ ((n : ℝ) / 2)) ^ (2 * k) =
        (2 * k - 1 : ℝ) ^ (k * n) := by
      rw [h2k_cast, ← Real.rpow_natCast, ← Real.rpow_mul h2k1_nn]
      have hexp : (n : ℝ) / 2 * ((2 * k : ℕ) : ℝ) = ((k * n : ℕ) : ℝ) := by push_cast; ring
      rw [hexp, Real.rpow_natCast]
    have hrhs : (cubeLpNorm 2 F) ^ (2 * k) = (cubeExpect (fun y ↦ (F y) ^ 2)) ^ k := by
      rw [pow_mul, cubeLpNorm_two_sq]
    rw [hlhs, mul_pow, hconst, hrhs] at hpow
    exact hpow
  exact le_of_tendsto_of_tendsto (hpow_int_and_tend (2 * k)).2
    (((hpow_int_and_tend 2).2.pow k).const_mul _) (Eventually.of_forall hR_bound)

end MultilinearHyper

section OrderedRectHyper

private lemma exists_orthonormal_of_finDim
    (V : Submodule ℝ (Lp ℝ 2 (volume : Measure (UnitAddTorus (Fin 1)))))
    [FiniteDimensional ℝ V] :
    ∃ (M : ℕ) (ψ : Fin M → UnitAddTorus (Fin 1) → ℝ),
      (∀ q, MemLp (ψ q) 2 (volume : Measure (UnitAddTorus (Fin 1)))) ∧
      (∀ q₁ q₂, ∫ x, ψ q₁ x * ψ q₂ x ∂(volume : Measure (UnitAddTorus (Fin 1))) =
        if q₁ = q₂ then 1 else 0) ∧
      (∀ v : V, ∃ α : Fin M → ℝ,
        ((v : Lp ℝ 2 (volume : Measure (UnitAddTorus (Fin 1)))) : UnitAddTorus (Fin 1) → ℝ)
          =ᵐ[volume] fun x ↦ ∑ q : Fin M, α q * ψ q x) := by
  let b := stdOrthonormalBasis ℝ V
  let M : ℕ := Module.finrank ℝ V
  let ψ : Fin M → UnitAddTorus (Fin 1) → ℝ := fun q ↦
    ((b q : V) : Lp ℝ 2 (volume : Measure (UnitAddTorus (Fin 1))))
  refine ⟨M, ψ, fun q ↦ Lp.memLp _, fun q₁ q₂ ↦ ?_, fun v ↦ ?_⟩
  · have h1 : ∫ x, ψ q₁ x * ψ q₂ x ∂(volume : Measure (UnitAddTorus (Fin 1))) =
        ⟪((b q₁ : V) : Lp ℝ 2 (volume : Measure (UnitAddTorus (Fin 1)))),
          ((b q₂ : V) : Lp ℝ 2 (volume : Measure (UnitAddTorus (Fin 1))))⟫ := by
      rw [L2.inner_def]; exact integral_congr_ae (.of_forall fun x ↦ (Real.inner_apply _ _).symm)
    rw [h1]
    change ⟪b q₁, b q₂⟫ = _
    rw [orthonormal_iff_ite.mp b.orthonormal q₁ q₂]
  · refine ⟨fun q ↦ ⟪b q, v⟫, ?_⟩
    have hv : (v : Lp ℝ 2 (volume : Measure (UnitAddTorus (Fin 1)))) =
        ∑ q : Fin M, ⟪b q, v⟫ • ((b q : V) : Lp ℝ 2 (volume : Measure (UnitAddTorus (Fin 1)))) := by
      have hrepr := (b.sum_repr' v).symm
      exact (congrArg (Subtype.val : V → Lp ℝ 2 (volume : Measure (UnitAddTorus (Fin 1))))
        hrepr).trans (by simp [SetLike.val_smul]; rfl)
    have hs := Lp.coeFn_finsetSum (Finset.univ : Finset (Fin M))
      (fun q ↦ ⟪b q, v⟫ • ((b q : V) : Lp ℝ 2 (volume : Measure (UnitAddTorus (Fin 1)))))
    have hsm : ∀ q : Fin M,
        (⟪b q, v⟫ • ((b q : V) : Lp ℝ 2 (volume : Measure (UnitAddTorus (Fin 1))))) =ᵐ[volume]
          fun x ↦ ⟪b q, v⟫ * ψ q x := fun q ↦ by
      filter_upwards [Lp.coeFn_smul (⟪b q, v⟫)
        ((b q : V) : Lp ℝ 2 (volume : Measure (UnitAddTorus (Fin 1))))] with x hx
      simpa only [Pi.smul_apply, smul_eq_mul] using hx
    rw [hv]
    filter_upwards [hs, ae_all_iff.mpr hsm] with x hx1 hx2
    rw [hx1, Finset.sum_apply]
    exact Finset.sum_congr rfl fun q _ ↦ hx2 q

private lemma indicator_Ioc_partition {L : List ℝ} (hL : L.Pairwise (· < ·))
    {i₀ i₁ : ℕ} (h01 : i₀ ≤ i₁) (hi₁ : i₁ < L.length) (t : ℝ) :
    (∑ p ∈ Finset.Ico i₀ i₁,
        if L.getD p 0 < t ∧ t ≤ L.getD (p + 1) 0 then (1 : ℝ) else 0) =
      if L.getD i₀ 0 < t ∧ t ≤ L.getD i₁ 0 then 1 else 0 := by
  induction i₁, h01 using Nat.le_induction with
  | base =>
    simp only [Finset.Ico_self, Finset.sum_empty]
    split_ifs with h
    · linarith
    · rfl
  | succ k h0k ih =>
    have hk : k < L.length := Nat.lt_of_succ_lt hi₁
    have hi₀ : i₀ < L.length := lt_of_le_of_lt h0k hk
    have hord1 : L.getD i₀ 0 ≤ L.getD k 0 := by
      rw [List.getD_eq_getElem _ _ hi₀, List.getD_eq_getElem _ _ hk]
      rcases eq_or_lt_of_le h0k with rfl | hlt
      · exact le_rfl
      · exact (List.pairwise_iff_getElem.mp hL i₀ k hi₀ hk hlt).le
    have hord2 : L.getD k 0 < L.getD (k + 1) 0 := by
      rw [List.getD_eq_getElem _ _ hk, List.getD_eq_getElem _ _ hi₁]
      exact List.pairwise_iff_getElem.mp hL k (k + 1) hk hi₁ (Nat.lt_succ_self k)
    rw [Finset.sum_Ico_succ_top h0k, ih hk]
    by_cases h1 : L.getD i₀ 0 < t <;> by_cases h2 : t ≤ L.getD k 0 <;>
      by_cases h3 : t ≤ L.getD (k + 1) 0 <;> simp_all [not_le, not_lt] <;> linarith

private lemma whiteNoise_sum_ae {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {W : (ℝ × UnitAddTorus (Fin 1) → ℝ) → Ω → ℝ} (hW : IsTorusSpaceTimeWhiteNoise 1 μ W)
    (s : Finset ι) (f : ι → ℝ × UnitAddTorus (Fin 1) → ℝ)
    (hf : ∀ i ∈ s, MemLp (f i) 2 (torusSpaceTimeMeasure 1)) :
    W (fun z ↦ ∑ i ∈ s, f i z) =ᵐ[μ] fun om ↦ ∑ i ∈ s, W (f i) om := by
  induction s using Finset.cons_induction with
  | empty =>
    have hz : (fun _ : ℝ × UnitAddTorus (Fin 1) ↦ (0 : ℝ)) = 0 := rfl
    filter_upwards [hW.map_zero] with om hom
    simpa only [Finset.sum_empty, hz, Pi.zero_apply] using hom
  | cons a s has ih =>
    have ha : MemLp (f a) 2 (torusSpaceTimeMeasure 1) := hf a (Finset.mem_cons_self a s)
    have hs : ∀ i ∈ s, MemLp (f i) 2 (torusSpaceTimeMeasure 1) :=
      fun i hi ↦ hf i (Finset.mem_cons_of_mem hi)
    have h1 : (fun z ↦ ∑ i ∈ Finset.cons a s has, f i z) = f a + fun z ↦ ∑ i ∈ s, f i z := by
      ext z; simp only [Finset.sum_cons, Pi.add_apply]
    rw [h1]
    filter_upwards [hW.map_add (f a) _ ha (memLp_finsetSum s hs), ih hs] with om hadd hsum
    simp only [hadd, Pi.add_apply, hsum, Finset.sum_cons]

private lemma whiteNoise_congr_ae {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {W : (ℝ × UnitAddTorus (Fin 1) → ℝ) → Ω → ℝ} (hW : IsTorusSpaceTimeWhiteNoise 1 μ W)
    {f g : ℝ × UnitAddTorus (Fin 1) → ℝ} (hf : MemLp f 2 (torusSpaceTimeMeasure 1))
    (hg : MemLp g 2 (torusSpaceTimeMeasure 1)) (hfg : f =ᵐ[torusSpaceTimeMeasure 1] g) :
    W f =ᵐ[μ] W g := by
  have hsub_lp : MemLp (f - g) 2 (torusSpaceTimeMeasure 1) := hf.sub hg
  have h0 : ∫ om, (W (f - g) om) ^ 2 ∂μ = 0 := by
    have hsq := hW.integral_mul_eq (f - g) (f - g) hsub_lp hsub_lp
    have h1 : (fun om ↦ (W (f - g) om) ^ 2) = fun om ↦ W (f - g) om * W (f - g) om :=
      funext fun om ↦ sq _
    rw [h1, hsq]
    exact integral_eq_zero_of_ae (hfg.mono fun z hz ↦ by simp [hz])
  have hint : Integrable (fun om ↦ (W (f - g) om) ^ 2) μ := (hW.memLp_two (f - g)).integrable_sq
  have hae0 : (fun om ↦ (W (f - g) om) ^ 2) =ᵐ[μ] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun om ↦ sq_nonneg _) hint).mp h0
  have hfg_eq : f = (f - g) + g := by ext z; simp
  have hadd := hW.map_add (f - g) g hsub_lp hg
  rw [← hfg_eq] at hadd
  filter_upwards [hadd, hae0] with om h1 h2
  have h3 : W (f - g) om = 0 := sq_eq_zero_iff.mp h2
  simp only [h1, Pi.add_apply, h3, zero_add]

private lemma memLp_orderedRectSpan_and_integral_pow_two_mul_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {W : (ℝ × UnitAddTorus (Fin 1) → ℝ) → Ω → ℝ}
    (hW : IsTorusSpaceTimeWhiteNoise 1 μ W) (n k : ℕ) (hk : 1 ≤ k)
    (c : OrderedRect n →₀ ℝ) :
    let u := Finsupp.linearCombination ℝ (orderedRectLp n) c
    let X := orderedWienerIntegral hW n u
    MemLp X (2 * k : ℕ) μ ∧
      ∫ om, (X om) ^ (2 * k) ∂μ ≤ ((2 * k - 1 : ℝ) ^ (k * n)) * (‖u‖ ^ 2) ^ k := by
  classical
  have : IsProbabilityMeasure μ := hW.isProbabilityMeasure
  intro u X
  have hX_ae : X =ᵐ[μ] fun om ↦ ∑ r ∈ c.support, c r * orderedRectOutFun W r om := by
    have hu : X = ∑ r ∈ c.support, c r • orderedRectOutLp hW n r := by
      simp only [X, u, Finsupp.linearCombination_apply, Finsupp.sum, map_sum, map_smul,
        orderedWienerIntegral_orderedRectLp]
    have hs := Lp.coeFn_finsetSum c.support (fun r ↦ c r • orderedRectOutLp hW n r)
    have hsm : ∀ r ∈ c.support,
        (c r • orderedRectOutLp hW n r : Lp ℝ 2 μ) =ᵐ[μ]
          fun om ↦ c r * orderedRectOutFun W r om := fun r _ ↦ by
      filter_upwards [Lp.coeFn_smul (c r) (orderedRectOutLp hW n r),
        orderedRectOutLp_coeFn hW n r] with om h1 h2
      simp only [h1, h2, Pi.smul_apply, smul_eq_mul]
    rw [hu]
    filter_upwards [hs, (ae_ball_iff c.support.countable_toSet).mpr hsm] with om h1 h2
    rw [h1, Finset.sum_apply]
    exact Finset.sum_congr rfl fun r hr ↦ h2 r hr
  have hX_sq : ∫ om, (X om) ^ 2 ∂μ = ‖u‖ ^ 2 := by
    have h1 : ‖X‖ ^ 2 = ∫ om, (X om) ^ 2 ∂μ := by
      have hlp := Lp.memLp X
      have heq : hlp.toLp X = X := Lp.ext hlp.coeFn_toLp
      conv_lhs => rw [← heq]
      exact norm_sq_toLp_eq_integral_sq hlp
    rw [← h1]; simp only [X, LinearIsometry.norm_map]
  -- Collect all time endpoints and sort strictly
  let pts : Finset ℝ := c.support.biUnion fun r ↦
    Finset.univ.image r.a ∪ Finset.univ.image r.b
  let L : List ℝ := pts.sort (· ≤ ·)
  have hL_lt : L.Pairwise (· < ·) :=
    ((pts.pairwise_sort (· ≤ ·)).and (pts.sort_nodup (· ≤ ·))).imp fun h ↦ lt_of_le_of_ne h.1 h.2
  let m : ℕ := L.length - 1
  let τ₀ : Fin m → ℝ := fun p ↦ L.getD p.1 0
  let τ₁ : Fin m → ℝ := fun p ↦ L.getD (p.1 + 1) 0
  have hτ_lt : ∀ p : Fin m, τ₀ p < τ₁ p := fun p ↦ by
    dsimp only [τ₀, τ₁]
    rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)]
    exact List.pairwise_iff_getElem.mp hL_lt p.1 (p.1 + 1) (by omega) (by omega)
      (Nat.lt_succ_self p.1)
  have hτ_ord : ∀ p₁ p₂ : Fin m, p₁ < p₂ → τ₁ p₁ ≤ τ₀ p₂ := fun p₁ p₂ hlt ↦ by
    dsimp only [τ₀, τ₁]
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt hlt) with heq | hlt'
    · rw [Nat.succ_eq_add_one] at heq; rw [heq]
    · rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)]
      exact (List.pairwise_iff_getElem.mp hL_lt (p₁.1 + 1) p₂.1 (by omega) (by omega) hlt').le
  -- Finite-dimensional spatial span and orthonormal basis
  let S : Finset (Lp ℝ 2 (volume : Measure (UnitAddTorus (Fin 1)))) :=
    c.support.biUnion fun r ↦ Finset.univ.image fun j : Fin n ↦ (r.hφ j).toLp (r.φ j)
  let V : Submodule ℝ (Lp ℝ 2 (volume : Measure (UnitAddTorus (Fin 1)))) :=
    Submodule.span ℝ (S : Set _)
  obtain ⟨M, ψ, hψ_lp, hψ_orth, hψ_span⟩ :=
    @exists_orthonormal_of_finDim V (FiniteDimensional.span_of_finite ℝ S.finite_toSet)
  -- Express every r.φ j in the orthonormal basis ψ
  have hφ_repr : ∀ r ∈ c.support, ∀ j : Fin n, ∃ α : Fin M → ℝ,
      r.φ j =ᵐ[volume] fun x ↦ ∑ q : Fin M, α q * ψ q x := fun r hr j ↦ by
    have hmem : (r.hφ j).toLp (r.φ j) ∈ S :=
      Finset.mem_biUnion.mpr ⟨r, hr, Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩⟩
    obtain ⟨α, hα⟩ := hψ_span ⟨(r.hφ j).toLp (r.φ j), Submodule.subset_span hmem⟩
    exact ⟨α, (r.hφ j).coeFn_toLp.symm.trans hα⟩
  let α : OrderedRect n → Fin n → Fin M → ℝ := fun r j ↦
    if hr : r ∈ c.support then (hφ_repr r hr j).choose else 0
  have hα_ae : ∀ r ∈ c.support, ∀ j : Fin n,
      r.φ j =ᵐ[volume] fun x ↦ ∑ q : Fin M, α r j q * ψ q x := fun r hr j ↦ by
    simp only [α, hr, ↓reduceDIte]; exact (hφ_repr r hr j).choose_spec
  -- Orthonormal space-time white noise family G : Fin m × Fin M → Ω → ℝ
  let g : Fin m × Fin M → ℝ × UnitAddTorus (Fin 1) → ℝ := fun idx ↦
    (Real.sqrt (τ₁ idx.1 - τ₀ idx.1))⁻¹ • rectKernel (τ₀ idx.1) (τ₁ idx.1) (ψ idx.2)
  have hg_lp : ∀ idx, MemLp (g idx) 2 (torusSpaceTimeMeasure 1) := fun idx ↦
    (memLp_rectKernel _ _ (hψ_lp idx.2)).const_smul _
  have hg_inner : ∀ i₁ i₂ : Fin m × Fin M,
      ∫ z, g i₁ z * g i₂ z ∂torusSpaceTimeMeasure 1 = if i₁ = i₂ then 1 else 0 := fun i₁ i₂ ↦ by
    rcases i₁ with ⟨p₁, q₁⟩
    rcases i₂ with ⟨p₂, q₂⟩
    have hmul : (fun z ↦ g (p₁, q₁) z * g (p₂, q₂) z) =
        fun z ↦ ((Real.sqrt (τ₁ p₁ - τ₀ p₁))⁻¹ * (Real.sqrt (τ₁ p₂ - τ₀ p₂))⁻¹) *
          (rectKernel (τ₀ p₁) (τ₁ p₁) (ψ q₁) z * rectKernel (τ₀ p₂) (τ₁ p₂) (ψ q₂) z) := by
      ext z; simp only [g, Pi.smul_apply, smul_eq_mul]; ring
    rw [hmul, integral_const_mul]
    by_cases hp : p₁ = p₂
    · subst hp
      have hpos : 0 < τ₁ p₁ - τ₀ p₁ := sub_pos.mpr (hτ_lt p₁)
      have hprod : (fun z : ℝ × UnitAddTorus (Fin 1) ↦
            rectKernel (τ₀ p₁) (τ₁ p₁) (ψ q₁) z * rectKernel (τ₀ p₁) (τ₁ p₁) (ψ q₂) z) =
          fun z ↦ (Set.Ioc (τ₀ p₁) (τ₁ p₁)).indicator (1 : ℝ → ℝ) z.1 *
            (ψ q₁ z.2 * ψ q₂ z.2) := by
        ext ⟨t, x⟩; simp only [rectKernel_apply, Set.indicator, Set.mem_Ioc, Pi.one_apply]
        split_ifs <;> ring
      have hmeas : torusSpaceTimeMeasure 1 = (volume : Measure ℝ).prod volume := rfl
      rw [hprod, hmeas,
        integral_prod_mul (f := (Set.Ioc (τ₀ p₁) (τ₁ p₁)).indicator (1 : ℝ → ℝ))
          (g := fun x ↦ ψ q₁ x * ψ q₂ x),
        integral_indicator_one measurableSet_Ioc,
        Real.volume_real_Ioc_of_le (hτ_lt p₁).le, hψ_orth q₁ q₂]
      have hinv : (Real.sqrt (τ₁ p₁ - τ₀ p₁))⁻¹ * (Real.sqrt (τ₁ p₁ - τ₀ p₁))⁻¹ *
          (τ₁ p₁ - τ₀ p₁) = 1 := by
        rw [← mul_inv, Real.mul_self_sqrt hpos.le, inv_mul_cancel₀ hpos.ne']
      simp only [Prod.mk.injEq, true_and]
      split_ifs
      · rw [mul_one, hinv]
      · simp
    · have hne : (p₁, q₁) ≠ (p₂, q₂) := fun h ↦ hp (Prod.mk.inj h).1
      simp only [hne, ↓reduceIte]
      rcases lt_or_gt_of_ne hp with hlt | hgt
      · rw [rectKernel_disjoint_integral (hτ_ord p₁ p₂ hlt) (ψ q₁) (ψ q₂), mul_zero]
      · simp_rw [mul_comm (rectKernel (τ₀ p₁) (τ₁ p₁) (ψ q₁) _)]
        rw [rectKernel_disjoint_integral (hτ_ord p₂ p₁ hgt) (ψ q₂) (ψ q₁), mul_zero]
  let G : Fin m × Fin M → Ω → ℝ := fun idx om ↦ W (g idx) om
  have hG_ind : iIndepFun G μ :=
    iIndepFun_whiteNoise hW g hg_lp fun i₁ i₂ hne ↦ by simpa [hne] using hg_inner i₁ i₂
  have hG_law : ∀ idx, HasLaw (G idx) (gaussianReal 0 1) μ := fun idx ↦ by
    have hlaw := hasLaw_whiteNoise hW (hg_lp idx)
    have h1 : ∫ z, (g idx z) ^ 2 ∂torusSpaceTimeMeasure 1 = 1 := by
      simpa only [sq, ↓reduceIte] using hg_inner idx idx
    simpa only [h1, Real.toNNReal_one] using hlaw
  -- Interval index sets I(r, j) for each r ∈ c.support and j : Fin n
  let I : OrderedRect n → Fin n → Finset (Fin m) := fun r j ↦
    Finset.univ.filter fun p : Fin m ↦ r.a j ≤ τ₀ p ∧ τ₁ p ≤ r.b j
  have hI_part : ∀ r ∈ c.support, ∀ j : Fin n, ∀ t : ℝ,
      (if r.a j < t ∧ t ≤ r.b j then (1 : ℝ) else 0) =
        ∑ p ∈ I r j, if τ₀ p < t ∧ t ≤ τ₁ p then 1 else 0 := fun r hr j t ↦ by
    have ha_mem : r.a j ∈ L := (Finset.mem_sort (· ≤ ·)).mpr
      (Finset.mem_biUnion.mpr ⟨r, hr, Finset.mem_union_left _ (Finset.mem_image_of_mem _
        (Finset.mem_univ j))⟩)
    have hb_mem : r.b j ∈ L := (Finset.mem_sort (· ≤ ·)).mpr
      (Finset.mem_biUnion.mpr ⟨r, hr, Finset.mem_union_right _ (Finset.mem_image_of_mem _
        (Finset.mem_univ j))⟩)
    obtain ⟨i₀, hi₀, ha_eq⟩ := List.getElem_of_mem ha_mem
    obtain ⟨i₁, hi₁, hb_eq⟩ := List.getElem_of_mem hb_mem
    have h01 : i₀ ≤ i₁ := by
      by_contra hlt
      have hgt : i₁ < i₀ := Nat.lt_of_not_ge hlt
      have hstr := List.pairwise_iff_getElem.mp hL_lt i₁ i₀ hi₁ hi₀ hgt
      linarith [r.hab j]
    have hsum_eq : (∑ p ∈ I r j, if τ₀ p < t ∧ t ≤ τ₁ p then (1 : ℝ) else 0) =
        ∑ p ∈ Finset.Ico i₀ i₁,
          if L.getD p 0 < t ∧ t ≤ L.getD (p + 1) 0 then (1 : ℝ) else 0 := by
      refine Finset.sum_bij (fun (p : Fin m) _ ↦ p.1) ?_ ?_ ?_ ?_
      · intro p hp
        obtain ⟨ha_le, hb_le⟩ := (Finset.mem_filter.mp hp).2
        refine Finset.mem_Ico.mpr ⟨?_, ?_⟩
        · by_contra hlt
          have hstr := List.pairwise_iff_getElem.mp hL_lt p.1 i₀ (by omega) hi₀ (by omega)
          dsimp only [τ₀] at ha_le
          rw [List.getD_eq_getElem _ _ (by omega)] at ha_le
          linarith
        · by_contra hge
          have hgt : i₁ < p.1 + 1 := by omega
          have hstr := List.pairwise_iff_getElem.mp hL_lt i₁ (p.1 + 1) hi₁ (by omega) hgt
          dsimp only [τ₁] at hb_le
          rw [List.getD_eq_getElem _ _ (by omega)] at hb_le
          linarith
      · intro p₁ _ p₂ _ h; exact Fin.ext h
      · intro p hp
        obtain ⟨hge, hlt⟩ := Finset.mem_Ico.mp hp
        refine ⟨⟨p, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, rfl⟩
        · dsimp only [τ₀]
          rw [List.getD_eq_getElem _ _ (by omega), ← ha_eq]
          rcases eq_or_lt_of_le hge with rfl | hlt'
          · exact le_rfl
          · exact (List.pairwise_iff_getElem.mp hL_lt i₀ p hi₀ (by omega) hlt').le
        · dsimp only [τ₁]
          rw [List.getD_eq_getElem _ _ (by omega), ← hb_eq]
          rcases eq_or_lt_of_le (Nat.succ_le_of_lt hlt) with heq | hlt'
          · rw [Nat.succ_eq_add_one] at heq; simp only [heq]; exact le_rfl
          · exact (List.pairwise_iff_getElem.mp hL_lt (p + 1) i₁ (by omega) hi₁ hlt').le
      · intro p _; rfl
    rw [hsum_eq, indicator_Ioc_partition hL_lt h01 hi₁ t,
      List.getD_eq_getElem _ _ hi₀, List.getD_eq_getElem _ _ hi₁, ha_eq, hb_eq]
  -- Expand each white-noise evaluation in G
  let β : OrderedRect n → Fin n → Fin m × Fin M → ℝ := fun r j idx ↦
    α r j idx.2 * Real.sqrt (τ₁ idx.1 - τ₀ idx.1)
  have hW_rect : ∀ r ∈ c.support, ∀ j : Fin n,
      W (rectKernel (r.a j) (r.b j) (r.φ j)) =ᵐ[μ]
        fun om ↦ ∑ idx ∈ I r j ×ˢ (Finset.univ : Finset (Fin M)), β r j idx * G idx om :=
    fun r hr j ↦ by
      have hae_k : rectKernel (r.a j) (r.b j) (r.φ j) =ᵐ[torusSpaceTimeMeasure 1]
          fun z ↦ ∑ idx ∈ I r j ×ˢ (Finset.univ : Finset (Fin M)), β r j idx * g idx z := by
        have hprod_ae : ∀ᵐ z : ℝ × UnitAddTorus (Fin 1) ∂torusSpaceTimeMeasure 1,
            r.φ j z.2 = ∑ q : Fin M, α r j q * ψ q z.2 := by
          have hmeas : torusSpaceTimeMeasure 1 = (volume : Measure ℝ).prod volume := rfl
          rw [hmeas]; exact Measure.quasiMeasurePreserving_snd.ae (hα_ae r hr j)
        filter_upwards [hprod_ae] with z hz
        rw [rectKernel_apply, hz, Finset.sum_product]
        have h1 : (if r.a j < z.1 ∧ z.1 ≤ r.b j then ∑ q : Fin M, α r j q * ψ q z.2 else 0) =
            (if r.a j < z.1 ∧ z.1 ≤ r.b j then (1 : ℝ) else 0) *
              ∑ q : Fin M, α r j q * ψ q z.2 := by split_ifs <;> ring
        rw [h1, hI_part r hr j z.1, Finset.sum_mul]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun q _ ↦ ?_
        have hpos : 0 < τ₁ p - τ₀ p := sub_pos.mpr (hτ_lt p)
        dsimp only [β, g]
        simp only [Pi.smul_apply, smul_eq_mul, rectKernel_apply]
        have hcancel : Real.sqrt (τ₁ p - τ₀ p) * (Real.sqrt (τ₁ p - τ₀ p))⁻¹ = 1 :=
          mul_inv_cancel₀ (Real.sqrt_ne_zero'.mpr hpos)
        split_ifs
        · linear_combination α r j q * ψ q z.2 * hcancel.symm
        · ring
      have hsum_lp : ∀ idx ∈ I r j ×ˢ (Finset.univ : Finset (Fin M)),
          MemLp (fun z ↦ β r j idx * g idx z) 2 (torusSpaceTimeMeasure 1) :=
        fun idx _ ↦ (hg_lp idx).const_mul (β r j idx)
      have hW_congr := whiteNoise_congr_ae hW (memLp_rectKernel _ _ (r.hφ j))
        (memLp_finsetSum _ hsum_lp) hae_k
      have hW_sum := whiteNoise_sum_ae hW (I r j ×ˢ (Finset.univ : Finset (Fin M)))
        (fun idx z ↦ β r j idx * g idx z) hsum_lp
      have hW_smul : ∀ idx ∈ I r j ×ˢ (Finset.univ : Finset (Fin M)),
          W (fun z ↦ β r j idx * g idx z) =ᵐ[μ] fun om ↦ β r j idx * G idx om := fun idx _ ↦ by
        have hsm : (fun z ↦ β r j idx * g idx z) = β r j idx • g idx := rfl
        rw [hsm]
        filter_upwards [hW.map_smul (β r j idx) (g idx) (hg_lp idx)] with om hom
        simpa only [Pi.smul_apply, smul_eq_mul] using hom
      filter_upwards [hW_congr, hW_sum,
        (ae_ball_iff (I r j ×ˢ (Finset.univ : Finset (Fin M))).countable_toSet).mpr hW_smul]
        with om h1 h2 h3
      rw [h1, h2]
      exact Finset.sum_congr rfl fun idx hidx ↦ h3 idx hidx
  -- Collect multilinear coefficients
  let coeff : Finset (Fin m × Fin M) → ℝ := fun A ↦
    ∑ r ∈ c.support, c r *
      ∑ s ∈ (Fintype.piFinset fun j : Fin n ↦ I r j ×ˢ (Finset.univ : Finset (Fin M))).filter
          (fun s ↦ Finset.univ.image s = A),
        ∏ j : Fin n, β r j (s j)
  have hX_poly : X =ᵐ[μ] fun om ↦ mlPoly n coeff (fun idx ↦ G idx om) := by
    have hrect_all : ∀ r ∈ c.support, orderedRectOutFun W r =ᵐ[μ]
        fun om ↦ ∑ A ∈ Finset.univ.filter (fun A : Finset (Fin m × Fin M) ↦ A.card ≤ n),
          (∑ s ∈ (Fintype.piFinset fun j : Fin n ↦ I r j ×ˢ (Finset.univ : Finset (Fin M))).filter
              (fun s ↦ Finset.univ.image s = A), ∏ j : Fin n, β r j (s j)) *
            ∏ idx ∈ A, G idx om := fun r hr ↦ by
      filter_upwards [ae_all_iff.mpr (hW_rect r hr)] with om hom
      rw [orderedRectOutFun_apply]
      have hprod1 : (∏ j : Fin n, W (rectKernel (r.a j) (r.b j) (r.φ j)) om) =
          ∏ j : Fin n, ∑ idx ∈ I r j ×ˢ (Finset.univ : Finset (Fin M)), β r j idx * G idx om :=
        Finset.prod_congr rfl fun j _ ↦ hom j
      rw [hprod1, Finset.prod_univ_sum]
      have hmaps : ∀ s ∈ Fintype.piFinset (fun j : Fin n ↦ I r j ×ˢ (Finset.univ : Finset (Fin M))),
          Finset.univ.image s ∈
            Finset.univ.filter (fun A : Finset (Fin m × Fin M) ↦ A.card ≤ n) := fun s _ ↦
        Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          Finset.card_image_le.trans (by simp [Finset.card_univ, Fintype.card_fin])⟩
      rw [← Finset.sum_fiberwise_of_maps_to hmaps]
      refine Finset.sum_congr rfl fun A _ ↦ ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun s hs ↦ ?_
      obtain ⟨hs_pi, hs_img⟩ := Finset.mem_filter.mp hs
      rw [Finset.prod_mul_distrib]
      congr 1
      have hs_inj : Function.Injective s := by
        intro j₁ j₂ h12
        by_contra hne
        have hlt_ord : ∀ i j : Fin n, i < j → (s i).1 < (s j).1 := fun i j hij ↦ by
          have hi := (Finset.mem_filter.mp (Finset.mem_product.mp
            (Fintype.mem_piFinset.mp hs_pi i)).1).2
          have hj := (Finset.mem_filter.mp (Finset.mem_product.mp
            (Fintype.mem_piFinset.mp hs_pi j)).1).2
          have hle : τ₁ (s i).1 ≤ τ₀ (s j).1 := hi.2.trans ((r.hord i j hij).trans hj.1)
          by_contra hnot
          have hge : (s j).1 ≤ (s i).1 := le_of_not_gt hnot
          rcases eq_or_lt_of_le hge with heq | hgt
          · linarith [hτ_lt (s i).1, heq ▸ hle]
          · linarith [hτ_ord (s j).1 (s i).1 hgt, hτ_lt (s j).1, hτ_lt (s i).1]
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact (hlt_ord j₁ j₂ hlt).ne (congrArg Prod.fst h12)
        · exact (hlt_ord j₂ j₁ hgt).ne (congrArg Prod.fst h12.symm)
      rw [← hs_img, Finset.prod_image fun _ _ _ _ h ↦ hs_inj h]
    filter_upwards [hX_ae, (ae_ball_iff c.support.countable_toSet).mpr hrect_all] with om h1 h2
    rw [h1]
    dsimp only [mlPoly, coeff]
    have h3 : (∑ r ∈ c.support, c r * orderedRectOutFun W r om) =
        ∑ r ∈ c.support, ∑ A ∈ Finset.univ.filter (fun A : Finset (Fin m × Fin M) ↦ A.card ≤ n),
          (c r * ∑ s ∈ (Fintype.piFinset fun j : Fin n ↦
              I r j ×ˢ (Finset.univ : Finset (Fin M))).filter (fun s ↦ Finset.univ.image s = A),
            ∏ j : Fin n, β r j (s j)) * ∏ idx ∈ A, G idx om := by
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      rw [h2 r hr, Finset.mul_sum]
      exact Finset.sum_congr rfl fun A _ ↦ by ring
    rw [h3, Finset.sum_comm]
    refine Finset.sum_congr rfl fun A _ ↦ ?_
    rw [Finset.sum_mul]
  obtain ⟨hmem_poly, hbd_poly⟩ :=
    memLp_mlPoly_and_integral_pow_two_mul_le hG_ind hG_law n k hk coeff
  refine ⟨hmem_poly.ae_eq hX_poly.symm, ?_⟩
  have heq2k : ∫ om, (X om) ^ (2 * k) ∂μ =
      ∫ om, (mlPoly n coeff (fun idx ↦ G idx om)) ^ (2 * k) ∂μ :=
    integral_congr_ae (hX_poly.mono fun om hom ↦ by dsimp only; rw [hom])
  have heq2 : ∫ om, (X om) ^ 2 ∂μ = ∫ om, (mlPoly n coeff (fun idx ↦ G idx om)) ^ 2 ∂μ :=
    integral_congr_ae (hX_poly.mono fun om hom ↦ by dsimp only; rw [hom])
  rw [heq2k, ← hX_sq, heq2]
  exact hbd_poly

end OrderedRectHyper

section WienerChaosHyper

/-- Nelson's Gaussian hypercontractivity moment bound for ordered multiple Wiener–Itô integrals:
for every $k \ge 1$ and $f \in L^2(\Delta_n)$, $I_n^{\mathrm{ord}}(f) \in L^{2k}(\mu)$ with
$\mathbb{E}[I_n^{\mathrm{ord}}(f)^{2k}] \le (2k - 1)^{kn} \|f\|_{L^2(\Delta_n)}^{2k}$. -/
theorem memLp_and_integral_orderedWienerIntegral_pow_two_mul_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {W : (ℝ × UnitAddTorus (Fin 1) → ℝ) → Ω → ℝ}
    (hW : IsTorusSpaceTimeWhiteNoise 1 μ W) (n k : ℕ) (hk : 1 ≤ k)
    (f : Lp ℝ 2 (orderedSimplexMeasure n)) :
    MemLp (orderedWienerIntegral hW n f) (2 * k : ℕ) μ ∧
      ∫ om, (orderedWienerIntegral hW n f om) ^ (2 * k) ∂μ ≤
        ((2 * k - 1 : ℝ) ^ (k * n)) * (‖f‖ ^ 2) ^ k := by
  have : IsProbabilityMeasure μ := hW.isProbabilityMeasure
  let Y : Lp ℝ 2 μ := orderedWienerIntegral hW n f
  have happrox : ∀ j : ℕ, ∃ c : OrderedRect n →₀ ℝ,
      ‖Finsupp.linearCombination ℝ (orderedRectLp n) c - f‖ < ((j : ℝ) + 1)⁻¹ := fun j ↦ by
    obtain ⟨_, ⟨c, rfl⟩, hdist⟩ :=
      Metric.mem_closure_iff.mp (denseRange_orderedRectSpan n f) ((j : ℝ) + 1)⁻¹ (by positivity)
    exact ⟨c, by rwa [dist_comm, dist_eq_norm] at hdist⟩
  choose c hc using happrox
  let u : ℕ → Lp ℝ 2 (orderedSimplexMeasure n) := fun j ↦
    Finsupp.linearCombination ℝ (orderedRectLp n) (c j)
  have hu_tend : Tendsto u atTop (𝓝 f) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun j ↦ norm_nonneg _) (fun j ↦ (hc j).le) ?_
    simpa only [one_div] using
      (tendsto_const_nhds (x := (1 : ℝ))).div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hY_tend : Tendsto (fun j ↦ orderedWienerIntegral hW n (u j)) atTop (𝓝 Y) :=
    ((orderedWienerIntegral hW n).continuous.tendsto f).comp hu_tend
  have hmeas_tend : TendstoInMeasure μ (fun j ↦ (orderedWienerIntegral hW n (u j) : Ω → ℝ))
      atTop (Y : Ω → ℝ) :=
    tendstoInMeasure_of_tendsto_Lp hY_tend
  obtain ⟨ns, hns_mono, hae_tend⟩ := hmeas_tend.exists_seq_tendsto_ae
  let h : ℕ → Ω → ℝ≥0∞ := fun j om ↦
    ENNReal.ofReal ((orderedWienerIntegral hW n (u (ns j)) om) ^ (2 * k))
  have hh_aem : ∀ j, AEMeasurable (h j) μ := fun j ↦
    ENNReal.continuous_ofReal.measurable.comp_aemeasurable
      (((Lp.aestronglyMeasurable _).aemeasurable).pow_const (2 * k))
  have hfatou : ∫⁻ om, liminf (fun j ↦ h j om) atTop ∂μ ≤
      liminf (fun j ↦ ∫⁻ om, h j om ∂μ) atTop :=
    lintegral_liminf_le' hh_aem
  have hliminf_eq : ∫⁻ om, ENNReal.ofReal ((Y om) ^ (2 * k)) ∂μ =
      ∫⁻ om, liminf (fun j ↦ h j om) atTop ∂μ := by
    refine lintegral_congr_ae ?_
    filter_upwards [hae_tend] with om hom
    have ht : Tendsto (fun j ↦ h j om) atTop (𝓝 (ENNReal.ofReal ((Y om) ^ (2 * k)))) :=
      (ENNReal.continuous_ofReal.tendsto _).comp (hom.pow (2 * k))
    exact ht.liminf_eq.symm
  have hbound_j : ∀ j : ℕ, ∫⁻ om, h j om ∂μ ≤
      ENNReal.ofReal (((2 * k - 1 : ℝ) ^ (k * n)) * (‖u (ns j)‖ ^ 2) ^ k) := fun j ↦ by
    obtain ⟨hmem_j, hbd_j⟩ :=
      memLp_orderedRectSpan_and_integral_pow_two_mul_le hW n k hk (c (ns j))
    have hint_j : Integrable (fun om ↦ (orderedWienerIntegral hW n (u (ns j)) om) ^ (2 * k)) μ := by
      have h1 := hmem_j.integrable_norm_pow (by exact_mod_cast (by omega : 2 * k ≠ 0))
      refine h1.congr (.of_forall fun om ↦ ?_)
      dsimp only; rw [Real.norm_eq_abs, pow_mul, sq_abs, ← pow_mul]
    rw [← ofReal_integral_eq_lintegral_ofReal hint_j
      (.of_forall fun om ↦ by dsimp only; rw [pow_mul]; positivity)]
    exact ENNReal.ofReal_le_ofReal hbd_j
  have hrhs_tend : Tendsto (fun j ↦
        ENNReal.ofReal (((2 * k - 1 : ℝ) ^ (k * n)) * (‖u (ns j)‖ ^ 2) ^ k))
      atTop (𝓝 (ENNReal.ofReal (((2 * k - 1 : ℝ) ^ (k * n)) * (‖f‖ ^ 2) ^ k))) := by
    refine (ENNReal.continuous_ofReal.tendsto _).comp ?_
    exact (((((hu_tend.comp hns_mono.tendsto_atTop).norm).pow 2).pow k).const_mul _)
  have hlint_le : ∫⁻ om, ENNReal.ofReal ((Y om) ^ (2 * k)) ∂μ ≤
      ENNReal.ofReal (((2 * k - 1 : ℝ) ^ (k * n)) * (‖f‖ ^ 2) ^ k) := by
    rw [hliminf_eq]
    calc ∫⁻ om, liminf (fun j ↦ h j om) atTop ∂μ
        ≤ liminf (fun j ↦ ∫⁻ om, h j om ∂μ) atTop := hfatou
      _ ≤ liminf (fun j ↦
            ENNReal.ofReal (((2 * k - 1 : ℝ) ^ (k * n)) * (‖u (ns j)‖ ^ 2) ^ k)) atTop :=
          liminf_le_liminf (Eventually.of_forall hbound_j)
      _ = ENNReal.ofReal (((2 * k - 1 : ℝ) ^ (k * n)) * (‖f‖ ^ 2) ^ k) := hrhs_tend.liminf_eq
  have h2k_pos : (0 : ℝ) < (2 * k : ℕ) := by exact_mod_cast (by omega : 0 < 2 * k)
  have h2k_ne0 : ((2 * k : ℕ) : ℝ≥0∞) ≠ 0 := by exact_mod_cast (by omega : 2 * k ≠ 0)
  have h2k_top : ((2 * k : ℕ) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top (2 * k)
  have hen_eq : (fun om ↦ ‖Y om‖ₑ ^ ((2 * k : ℕ) : ℝ)) =
      fun om ↦ ENNReal.ofReal ((Y om) ^ (2 * k)) := funext fun om ↦ by
    rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) h2k_pos.le,
      Real.rpow_natCast, pow_mul, sq_abs, ← pow_mul]
  have hmem : MemLp Y (2 * k : ℕ) μ := by
    rw [MemLp, eLpNorm_eq_lintegral_rpow_eNorm_toReal h2k_ne0 h2k_top (Lp.aestronglyMeasurable Y),
      ENNReal.toReal_natCast, hen_eq]
    exact ENNReal.rpow_lt_top_of_nonneg (by positivity)
      (lt_of_le_of_lt hlint_le ENNReal.ofReal_lt_top).ne
  have hint_Y : Integrable (fun om ↦ (Y om) ^ (2 * k)) μ := by
    have h1 := hmem.integrable_norm_pow (by exact_mod_cast (by omega : 2 * k ≠ 0))
    refine h1.congr (.of_forall fun om ↦ ?_)
    dsimp only; rw [Real.norm_eq_abs, pow_mul, sq_abs, ← pow_mul]
  refine ⟨hmem, ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hint_Y
    (.of_forall fun om ↦ by dsimp only; rw [pow_mul]; positivity)] at hlint_le
  have hrhs_nn : 0 ≤ ((2 * k - 1 : ℝ) ^ (k * n)) * (‖f‖ ^ 2) ^ k := by
    have : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have h1 : (0 : ℝ) ≤ 2 * k - 1 := by linarith
    positivity
  exact (ENNReal.ofReal_le_ofReal_iff hrhs_nn).mp hlint_le

/-- $L^{2k}(\mu)$ membership of ordered multiple Wiener–Itô integrals for every $k \ge 1$. -/
theorem memLp_orderedWienerIntegral_two_mul {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {W : (ℝ × UnitAddTorus (Fin 1) → ℝ) → Ω → ℝ} (hW : IsTorusSpaceTimeWhiteNoise 1 μ W)
    (n k : ℕ) (hk : 1 ≤ k) (f : Lp ℝ 2 (orderedSimplexMeasure n)) :
    MemLp (orderedWienerIntegral hW n f) (2 * k : ℕ) μ :=
  (memLp_and_integral_orderedWienerIntegral_pow_two_mul_le hW n k hk f).1

/-- $2k$-th moment hypercontractive bound for ordered multiple Wiener–Itô integrals. -/
theorem integral_orderedWienerIntegral_pow_two_mul_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {W : (ℝ × UnitAddTorus (Fin 1) → ℝ) → Ω → ℝ}
    (hW : IsTorusSpaceTimeWhiteNoise 1 μ W) (n k : ℕ) (hk : 1 ≤ k)
    (f : Lp ℝ 2 (orderedSimplexMeasure n)) :
    ∫ om, (orderedWienerIntegral hW n f om) ^ (2 * k) ∂μ ≤
      ((2 * k - 1 : ℝ) ^ (k * n)) * (‖f‖ ^ 2) ^ k :=
  (memLp_and_integral_orderedWienerIntegral_pow_two_mul_le hW n k hk f).2

/-- $L^{2k}(\mu)$ norm hypercontractive bound for ordered multiple Wiener–Itô integrals:
$\|I_n^{\mathrm{ord}}(f)\|_{L^{2k}(\mu)} \le (2k - 1)^{n/2} \|f\|_{L^2(\Delta_n)}$. -/
theorem eLpNorm_orderedWienerIntegral_two_mul_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {W : (ℝ × UnitAddTorus (Fin 1) → ℝ) → Ω → ℝ} (hW : IsTorusSpaceTimeWhiteNoise 1 μ W)
    (n k : ℕ) (hk : 1 ≤ k) (f : Lp ℝ 2 (orderedSimplexMeasure n)) :
    eLpNorm (orderedWienerIntegral hW n f) (2 * k : ℕ) μ ≤
      ENNReal.ofReal (((2 * k - 1 : ℝ) ^ ((n : ℝ) / 2)) * ‖f‖) := by
  obtain ⟨hmem, hbd⟩ := memLp_and_integral_orderedWienerIntegral_pow_two_mul_le hW n k hk f
  have h2k_pos : (0 : ℝ) < (2 * k : ℕ) := by exact_mod_cast (by omega : 0 < 2 * k)
  have h2k_ne0 : ((2 * k : ℕ) : ℝ≥0∞) ≠ 0 := by exact_mod_cast (by omega : 2 * k ≠ 0)
  have h2k_top : ((2 * k : ℕ) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top (2 * k)
  have hint : Integrable (fun om ↦ (orderedWienerIntegral hW n f om) ^ (2 * k)) μ := by
    have h1 := hmem.integrable_norm_pow (by exact_mod_cast (by omega : 2 * k ≠ 0))
    refine h1.congr (.of_forall fun om ↦ ?_)
    dsimp only; rw [Real.norm_eq_abs, pow_mul, sq_abs, ← pow_mul]
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal h2k_ne0 h2k_top (Lp.aestronglyMeasurable _),
    ENNReal.toReal_natCast]
  have hen : (fun om ↦ ‖orderedWienerIntegral hW n f om‖ₑ ^ ((2 * k : ℕ) : ℝ)) =
      fun om ↦ ENNReal.ofReal ((orderedWienerIntegral hW n f om) ^ (2 * k)) := funext fun om ↦ by
    rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) h2k_pos.le,
      Real.rpow_natCast, pow_mul, sq_abs, ← pow_mul]
  rw [hen, ← ofReal_integral_eq_lintegral_ofReal hint
    (.of_forall fun om ↦ by dsimp only; rw [pow_mul]; positivity)]
  have h2k1_nn : (0 : ℝ) ≤ 2 * k - 1 := by
    have : (1 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  have hbase_nn : 0 ≤ ((2 * k - 1 : ℝ) ^ ((n : ℝ) / 2)) * ‖f‖ :=
    mul_nonneg (Real.rpow_nonneg h2k1_nn _) (norm_nonneg f)
  have hrhs_pow : (((2 * k - 1 : ℝ) ^ ((n : ℝ) / 2)) * ‖f‖) ^ (2 * k) =
      ((2 * k - 1 : ℝ) ^ (k * n)) * (‖f‖ ^ 2) ^ k := by
    rw [mul_pow, ← Real.rpow_natCast ((2 * k - 1 : ℝ) ^ _), ← Real.rpow_mul h2k1_nn, pow_mul]
    congr 1
    have hexp : (n : ℝ) / 2 * ((2 * k : ℕ) : ℝ) = ((k * n : ℕ) : ℝ) := by push_cast; ring
    rw [hexp, Real.rpow_natCast]
  calc (ENNReal.ofReal (∫ om, (orderedWienerIntegral hW n f om) ^ (2 * k) ∂μ)) ^
          (1 / ((2 * k : ℕ) : ℝ))
      ≤ (ENNReal.ofReal ((((2 * k - 1 : ℝ) ^ ((n : ℝ) / 2)) * ‖f‖) ^ (2 * k))) ^
          (1 / ((2 * k : ℕ) : ℝ)) := by
        rw [hrhs_pow]
        exact ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hbd) (by positivity)
    _ = ENNReal.ofReal (((2 * k - 1 : ℝ) ^ ((n : ℝ) / 2)) * ‖f‖) := by
        rw [ENNReal.ofReal_rpow_of_nonneg (pow_nonneg hbase_nn _) (by positivity),
          ← Real.rpow_natCast, ← Real.rpow_mul hbase_nn, mul_one_div_cancel h2k_pos.ne',
          Real.rpow_one]

/-- Hypercontractive $L^{2k}(\mu)$ membership and moment bound for an $L^2(\mu)$ Wiener chaos
series $X = \sum_{n=0}^\infty I_n^{\mathrm{ord}}(f_n)$ whose weighted majorant
$\sum_{n=0}^\infty (2k - 1)^{n/2} \|f_n\|_{L^2(\Delta_n)}$ converges. -/
theorem chaos_series_memLp_two_mul {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {W : (ℝ × UnitAddTorus (Fin 1) → ℝ) → Ω → ℝ} (hW : IsTorusSpaceTimeWhiteNoise 1 μ W)
    (k : ℕ) (hk : 1 ≤ k) (f : ∀ n : ℕ, Lp ℝ 2 (orderedSimplexMeasure n))
    (X : Lp ℝ 2 μ) (hsum : HasSum (fun n ↦ orderedWienerIntegral hW n (f n)) X)
    (hsumm : Summable (fun n : ℕ ↦ ((2 * k - 1 : ℝ) ^ ((n : ℝ) / 2)) * ‖f n‖)) :
    MemLp X (2 * k : ℕ) μ ∧
      eLpNorm X (2 * k : ℕ) μ ≤
        ENNReal.ofReal (∑' n : ℕ, ((2 * k - 1 : ℝ) ^ ((n : ℝ) / 2)) * ‖f n‖) ∧
      ∫ om, (X om) ^ (2 * k) ∂μ ≤
        (∑' n : ℕ, ((2 * k - 1 : ℝ) ^ ((n : ℝ) / 2)) * ‖f n‖) ^ (2 * k) := by
  have : IsProbabilityMeasure μ := hW.isProbabilityMeasure
  let S : ℕ → Lp ℝ 2 μ := fun N ↦ ∑ n ∈ Finset.range N, orderedWienerIntegral hW n (f n)
  have hS_tend : Tendsto S atTop (𝓝 X) := hsum.tendsto_sum_nat
  have hmeas_tend : TendstoInMeasure μ (fun N ↦ (S N : Ω → ℝ)) atTop (X : Ω → ℝ) :=
    tendstoInMeasure_of_tendsto_Lp hS_tend
  obtain ⟨ns, _, hae_tend⟩ := hmeas_tend.exists_seq_tendsto_ae
  have h2k_ge1 : (1 : ℝ≥0∞) ≤ (2 * k : ℕ) := by exact_mod_cast (by omega : 1 ≤ 2 * k)
  have h2k_pos : (0 : ℝ) < (2 * k : ℕ) := by exact_mod_cast (by omega : 0 < 2 * k)
  have h2k_ne0 : ((2 * k : ℕ) : ℝ≥0∞) ≠ 0 := by exact_mod_cast (by omega : 2 * k ≠ 0)
  have h2k_top : ((2 * k : ℕ) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top (2 * k)
  have h2k1_nn : (0 : ℝ) ≤ 2 * k - 1 := by
    have : (1 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  let M : ℝ := ∑' n : ℕ, ((2 * k - 1 : ℝ) ^ ((n : ℝ) / 2)) * ‖f n‖
  have hM_nn : 0 ≤ M := tsum_nonneg fun n ↦ mul_nonneg (Real.rpow_nonneg h2k1_nn _) (norm_nonneg _)
  have hS_bd : ∀ N : ℕ, eLpNorm (S N) (2 * k : ℕ) μ ≤ ENNReal.ofReal M := fun N ↦ by
    have hae_N : (S N : Ω → ℝ) =ᵐ[μ]
        ∑ n ∈ Finset.range N, (orderedWienerIntegral hW n (f n) : Ω → ℝ) := by
      filter_upwards [Lp.coeFn_finsetSum (Finset.range N)
        (fun n ↦ orderedWienerIntegral hW n (f n))] with om hom
      rw [hom]
    rw [eLpNorm_congr_ae hae_N]
    calc eLpNorm (∑ n ∈ Finset.range N, (orderedWienerIntegral hW n (f n) : Ω → ℝ)) (2 * k : ℕ) μ
        ≤ ∑ n ∈ Finset.range N, eLpNorm (orderedWienerIntegral hW n (f n)) (2 * k : ℕ) μ :=
          eLpNorm_sum_le h2k_ge1
      _ ≤ ∑ n ∈ Finset.range N, ENNReal.ofReal (((2 * k - 1 : ℝ) ^ ((n : ℝ) / 2)) * ‖f n‖) :=
          Finset.sum_le_sum fun n _ ↦ eLpNorm_orderedWienerIntegral_two_mul_le hW n k hk (f n)
      _ = ENNReal.ofReal (∑ n ∈ Finset.range N, ((2 * k - 1 : ℝ) ^ ((n : ℝ) / 2)) * ‖f n‖) :=
          (ENNReal.ofReal_sum_of_nonneg fun n _ ↦
            mul_nonneg (Real.rpow_nonneg h2k1_nn _) (norm_nonneg _)).symm
      _ ≤ ENNReal.ofReal M := ENNReal.ofReal_le_ofReal
          (hsumm.sum_le_tsum (Finset.range N) fun n _ ↦
            mul_nonneg (Real.rpow_nonneg h2k1_nn _) (norm_nonneg _))
  have hlint_N : ∀ N : ℕ,
      ∫⁻ om, ENNReal.ofReal ((S N om) ^ (2 * k)) ∂μ ≤ ENNReal.ofReal (M ^ (2 * k)) := fun N ↦ by
    have h1 := hS_bd N
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal h2k_ne0 h2k_top (Lp.aestronglyMeasurable _),
      ENNReal.toReal_natCast] at h1
    have h2 := ENNReal.rpow_le_rpow h1 h2k_pos.le
    rw [← ENNReal.rpow_mul, one_div_mul_cancel h2k_pos.ne', ENNReal.rpow_one,
      ENNReal.ofReal_rpow_of_nonneg hM_nn h2k_pos.le, Real.rpow_natCast] at h2
    have hen : (fun om ↦ ‖S N om‖ₑ ^ ((2 * k : ℕ) : ℝ)) =
        fun om ↦ ENNReal.ofReal ((S N om) ^ (2 * k)) := funext fun om ↦ by
      rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) h2k_pos.le,
        Real.rpow_natCast, pow_mul, sq_abs, ← pow_mul]
    rwa [hen] at h2
  let h : ℕ → Ω → ℝ≥0∞ := fun j om ↦ ENNReal.ofReal ((S (ns j) om) ^ (2 * k))
  have hfatou : ∫⁻ om, liminf (fun j ↦ h j om) atTop ∂μ ≤
      liminf (fun j ↦ ∫⁻ om, h j om ∂μ) atTop :=
    lintegral_liminf_le' fun j ↦
      ENNReal.continuous_ofReal.measurable.comp_aemeasurable
        (((Lp.aestronglyMeasurable _).aemeasurable).pow_const (2 * k))
  have hliminf_eq : ∫⁻ om, ENNReal.ofReal ((X om) ^ (2 * k)) ∂μ =
      ∫⁻ om, liminf (fun j ↦ h j om) atTop ∂μ := by
    refine lintegral_congr_ae ?_
    filter_upwards [hae_tend] with om hom
    exact ((ENNReal.continuous_ofReal.tendsto _).comp (hom.pow (2 * k))).liminf_eq.symm
  have hlint_X : ∫⁻ om, ENNReal.ofReal ((X om) ^ (2 * k)) ∂μ ≤ ENNReal.ofReal (M ^ (2 * k)) := by
    rw [hliminf_eq]
    calc ∫⁻ om, liminf (fun j ↦ h j om) atTop ∂μ
        ≤ liminf (fun j ↦ ∫⁻ om, h j om ∂μ) atTop := hfatou
      _ ≤ liminf (fun _ : ℕ ↦ ENNReal.ofReal (M ^ (2 * k))) atTop :=
          liminf_le_liminf (Eventually.of_forall fun j ↦ hlint_N (ns j))
      _ = ENNReal.ofReal (M ^ (2 * k)) := tendsto_const_nhds.liminf_eq
  have hen_X : (fun om ↦ ‖X om‖ₑ ^ ((2 * k : ℕ) : ℝ)) =
      fun om ↦ ENNReal.ofReal ((X om) ^ (2 * k)) := funext fun om ↦ by
    rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) h2k_pos.le,
      Real.rpow_natCast, pow_mul, sq_abs, ← pow_mul]
  have hmem : MemLp X (2 * k : ℕ) μ := by
    rw [MemLp, eLpNorm_eq_lintegral_rpow_eNorm_toReal h2k_ne0 h2k_top (Lp.aestronglyMeasurable X),
      ENNReal.toReal_natCast, hen_X]
    exact ENNReal.rpow_lt_top_of_nonneg (by positivity)
      (lt_of_le_of_lt hlint_X ENNReal.ofReal_lt_top).ne
  have heLp_X : eLpNorm X (2 * k : ℕ) μ ≤ ENNReal.ofReal M := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal h2k_ne0 h2k_top (Lp.aestronglyMeasurable X),
      ENNReal.toReal_natCast, hen_X]
    calc (∫⁻ om, ENNReal.ofReal ((X om) ^ (2 * k)) ∂μ) ^ (1 / ((2 * k : ℕ) : ℝ))
        ≤ (ENNReal.ofReal (M ^ (2 * k))) ^ (1 / ((2 * k : ℕ) : ℝ)) :=
          ENNReal.rpow_le_rpow hlint_X (by positivity)
      _ = ENNReal.ofReal M := by
          rw [ENNReal.ofReal_rpow_of_nonneg (pow_nonneg hM_nn _) (by positivity),
            ← Real.rpow_natCast, ← Real.rpow_mul hM_nn, mul_one_div_cancel h2k_pos.ne',
            Real.rpow_one]
  have hint_X : Integrable (fun om ↦ (X om) ^ (2 * k)) μ := by
    have h1 := hmem.integrable_norm_pow (by exact_mod_cast (by omega : 2 * k ≠ 0))
    refine h1.congr (.of_forall fun om ↦ ?_)
    dsimp only; rw [Real.norm_eq_abs, pow_mul, sq_abs, ← pow_mul]
  rw [← ofReal_integral_eq_lintegral_ofReal hint_X
    (.of_forall fun om ↦ by dsimp only; rw [pow_mul]; positivity)] at hlint_X
  exact ⟨hmem, heLp_X, (ENNReal.ofReal_le_ofReal_iff (pow_nonneg hM_nn _)).mp hlint_X⟩

end WienerChaosHyper

end ProbabilityTheory.KpzColeHopf
