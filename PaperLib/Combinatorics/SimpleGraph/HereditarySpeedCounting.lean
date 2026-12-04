module

public import PaperLib.Combinatorics.SimpleGraph.HereditarySpeedRamsey
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Speed Bounds for the Nine Minimal Factorial Families

This module proves factorial vs. Bell arithmetic bounds and the enumerative speed upper/lower
bounds and generator embedding lemmas for the nine minimal factorial hereditary graph families of
Alekseev (1997), Scheinerman (1999), and Balogh–Bollobás–Weinreich (2000).

## Main definitions

* `PaperLib.SimpleGraph.minimalFactorialGenerator`: canonical `2m`-vertex generator graph for each
  of the nine `MinimalFactorialKind` families.

## Main results

* `PaperLib.SimpleGraph.exists_bell_mul_pow_lt_factorial`: for every `K : ℕ`,
  `2 * K ^ n * Nat.bell n < n!` for all sufficiently large `n`.
* `PaperLib.SimpleGraph.not_hasAtMostExponentialSpeed_minimalFactorialFamily`: every minimal
  factorial family has superexponential speed.
* `PaperLib.SimpleGraph.hasAtMostFactorialSpeed_minimalFactorialFamily`: every minimal factorial
  family has at most factorial speed.
* `PaperLib.SimpleGraph.exists_embedding_minimalFactorialGenerator`: every graph in
  `minimalFactorialFamily kind` on `Fin n` embeds into `minimalFactorialGenerator kind n`.

## References

* V. E. Alekseev, "On Lower Layers of a Lattice of Hereditary Classes of Graphs",
  *Diskret. Anal. Issled. Oper.* **4**:1 (1997), 3–12, `MR1465596`.
* J. Balogh, B. Bollobás, and D. Weinreich, "The Speed of Hereditary Graph Properties",
  *J. Combin. Theory Ser. B* **79**:2 (2000), 131–156, `doi:10.1006/jctb.2000.1952`.
-/

public section

namespace PaperLib.SimpleGraph

open Finset
open scoped BigOperators Nat

/-! ### 1. Factorial vs. Exponential and Bell Arithmetic Bounds -/

private lemma pow_le_factorial_two_mul (k : ℕ) : k ^ k ≤ (2 * k)! := by
  have hprod : ∀ r : ℕ, k ^ r ≤ ∏ i ∈ Finset.range r, (k + 1 + i) := by
    intro r
    induction r with
    | zero => simp
    | succ r ih =>
      rw [pow_succ, Finset.prod_range_succ]
      exact Nat.mul_le_mul ih (by omega)
  have hfact : (k ! * ∏ i ∈ Finset.range k, (k + 1 + i)) = (2 * k)! := by
    have haux : ∀ r : ℕ, k ! * ∏ i ∈ Finset.range r, (k + 1 + i) = (k + r)! := by
      intro r
      induction r with
      | zero => simp
      | succ r ih =>
        rw [Finset.prod_range_succ, ← mul_assoc, ih, ← Nat.add_assoc, Nat.factorial_succ]
        ring
    simpa [two_mul] using haux k
  calc k ^ k ≤ ∏ i ∈ Finset.range k, (k + 1 + i) := hprod k
    _ ≤ k ! * ∏ i ∈ Finset.range k, (k + 1 + i) := Nat.le_mul_of_pos_left _ (Nat.factorial_pos k)
    _ = (2 * k)! := hfact

private lemma exists_two_pow_lt_factorial (C : ℕ) :
    ∃ m : ℕ, 2 ^ (C * (2 * m) + C) < m ! := by
  let k := 2 ^ (4 * C + 3)
  refine ⟨2 * k, ?_⟩
  have hk_pos : 1 ≤ k := Nat.one_le_two_pow
  have hpow : (2 ^ (4 * C + 3)) ^ k ≤ (2 * k)! := pow_le_factorial_two_mul k
  rw [← Nat.pow_mul] at hpow
  have hexp : C * (2 * (2 * k)) + C < (4 * C + 3) * k := by
    have hCk : C < k := lt_of_le_of_lt (by omega : C ≤ 4 * C + 3) Nat.lt_two_pow_self
    nlinarith
  exact lt_of_lt_of_le (Nat.pow_lt_pow_right (by decide) hexp) hpow

/-- For every integer `K ≥ 1`, `Nat.bell n * (2 * K ^ n) < n !` for all sufficiently large `n`. -/
theorem exists_bell_mul_pow_lt_factorial (K : ℕ) :
    ∃ N : ℕ, ∀ n ≥ N, Nat.bell n * (2 * K ^ n) < n ! := by
  let M : ℕ := 2 * max K 1
  have hMpos : 0 < (M : ℝ) := by positivity
  let E : ℝ := Real.exp (M : ℝ)
  have hEpos : 0 < E := Real.exp_pos _
  let N₀ : ℕ := Nat.ceil ((M : ℝ) * E) + 1
  let A : ℝ := (Finset.range (N₀ + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ _)⟩
    (fun k ↦ (Nat.bell k : ℝ) * (M : ℝ) ^ k / (k ! : ℝ)) + 1
  have hApos : 0 < A := by
    have h0 : 0 ≤ (Nat.bell 0 : ℝ) * (M : ℝ) ^ 0 / ((0 : ℕ)! : ℝ) := by positivity
    have hle : (Nat.bell 0 : ℝ) * (M : ℝ) ^ 0 / ((0 : ℕ)! : ℝ) ≤
        (Finset.range (N₀ + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ _)⟩
          (fun k ↦ (Nat.bell k : ℝ) * (M : ℝ) ^ k / (k ! : ℝ)) :=
      Finset.le_sup' (f := fun k ↦ (Nat.bell k : ℝ) * (M : ℝ) ^ k / (k ! : ℝ))
        (Finset.mem_range.mpr (Nat.zero_lt_succ _))
    linarith
  have hbound : ∀ n : ℕ, (Nat.bell n : ℝ) * (M : ℝ) ^ n / (n ! : ℝ) ≤ A := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      by_cases hn : n ≤ N₀
      · have hle : (Nat.bell n : ℝ) * (M : ℝ) ^ n / (n ! : ℝ) ≤
            (Finset.range (N₀ + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ _)⟩
              (fun k ↦ (Nat.bell k : ℝ) * (M : ℝ) ^ k / (k ! : ℝ)) :=
          Finset.le_sup' (f := fun k ↦ (Nat.bell k : ℝ) * (M : ℝ) ^ k / (k ! : ℝ))
            (Finset.mem_range.mpr (by omega))
        linarith
      · rcases n with _ | m
        · omega
        · have hm_ge : (M : ℝ) * E ≤ ((m + 1 : ℕ) : ℝ) := by
            have h1 : N₀ ≤ m + 1 := by omega
            have h2 : (M : ℝ) * E ≤ (Nat.ceil ((M : ℝ) * E) : ℝ) := Nat.le_ceil _
            have h3 : (Nat.ceil ((M : ℝ) * E) : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by
              exact_mod_cast (by omega : Nat.ceil ((M : ℝ) * E) ≤ m + 1)
            linarith
          have hbell_cast : ((Nat.bell (m + 1) : ℕ) : ℝ) =
              ∑ i ∈ Finset.range (m + 1), (Nat.choose m i : ℝ) * (Nat.bell (m - i) : ℝ) := by
            rw [Nat.bell_succ, ← Nat.range_succ_eq_Iic]
            push_cast; rfl
          have hterm : ∀ i ∈ Finset.range (m + 1),
              (Nat.choose m i : ℝ) * (Nat.bell (m - i) : ℝ) * (M : ℝ) ^ (m + 1) /
                (((m + 1)! : ℕ) : ℝ) =
              ((M : ℝ) / ((m + 1 : ℕ) : ℝ)) *
                ((Nat.bell (m - i) : ℝ) * (M : ℝ) ^ (m - i) / (((m - i)! : ℕ) : ℝ)) *
                ((M : ℝ) ^ i / ((i ! : ℕ) : ℝ)) := by
            intro i hi
            have him : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
            have hchoose : (Nat.choose m i : ℝ) * ((i ! : ℕ) : ℝ) * (((m - i)! : ℕ) : ℝ) =
                ((m ! : ℕ) : ℝ) := by
              exact_mod_cast Nat.choose_mul_factorial_mul_factorial him
            have hpow_split : (M : ℝ) ^ (m + 1) = (M : ℝ) * (M : ℝ) ^ (m - i) * (M : ℝ) ^ i := by
              rw [mul_assoc, ← pow_add, ← pow_succ', show (m - i) + i = m by omega]
            have hfact_succ : (((m + 1)! : ℕ) : ℝ) = ((m + 1 : ℕ) : ℝ) * ((m ! : ℕ) : ℝ) := by
              rw [Nat.factorial_succ]; push_cast; rfl
            have hm_pos : ((m ! : ℕ) : ℝ) ≠ 0 := by positivity
            have hi_pos : ((i ! : ℕ) : ℝ) ≠ 0 := by positivity
            have hmi_pos : (((m - i)! : ℕ) : ℝ) ≠ 0 := by positivity
            have hm1_pos : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
            have hch_pos : (Nat.choose m i : ℝ) ≠ 0 := by
              exact_mod_cast (Nat.choose_pos him).ne'
            rw [hpow_split, hfact_succ, ← hchoose]
            field_simp
          have hsum_eq : (Nat.bell (m + 1) : ℝ) * (M : ℝ) ^ (m + 1) / (((m + 1)! : ℕ) : ℝ) =
              ∑ i ∈ Finset.range (m + 1),
                ((M : ℝ) / ((m + 1 : ℕ) : ℝ)) *
                ((Nat.bell (m - i) : ℝ) * (M : ℝ) ^ (m - i) / (((m - i)! : ℕ) : ℝ)) *
                ((M : ℝ) ^ i / ((i ! : ℕ) : ℝ)) := by
            rw [hbell_cast, Finset.sum_mul, div_eq_mul_inv, Finset.sum_mul]
            refine Finset.sum_congr rfl fun i hi ↦ ?_
            rw [← div_eq_mul_inv]
            exact hterm i hi
          have hsum_le : (∑ i ∈ Finset.range (m + 1),
              ((M : ℝ) / ((m + 1 : ℕ) : ℝ)) *
              ((Nat.bell (m - i) : ℝ) * (M : ℝ) ^ (m - i) / (((m - i)! : ℕ) : ℝ)) *
              ((M : ℝ) ^ i / ((i ! : ℕ) : ℝ))) ≤
              ((M : ℝ) / ((m + 1 : ℕ) : ℝ)) * A *
                ∑ i ∈ Finset.range (m + 1), (M : ℝ) ^ i / ((i ! : ℕ) : ℝ) := by
            rw [Finset.mul_sum]
            refine Finset.sum_le_sum fun i hi ↦ ?_
            have him : m - i < m + 1 := by
              have := Finset.mem_range.mp hi; omega
            have hih := ih (m - i) him
            have hfac : 0 ≤ (M : ℝ) / ((m + 1 : ℕ) : ℝ) := by positivity
            have hfac2 : 0 ≤ (M : ℝ) ^ i / ((i ! : ℕ) : ℝ) := by positivity
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hih hfac) hfac2
          have hexp_le : ∑ i ∈ Finset.range (m + 1), (M : ℝ) ^ i / ((i ! : ℕ) : ℝ) ≤ E :=
            Real.sum_le_exp_of_nonneg (le_of_lt hMpos) (m + 1)
          have hratio : (M : ℝ) / ((m + 1 : ℕ) : ℝ) * E ≤ 1 := by
            rw [div_mul_eq_mul_div, div_le_one (by positivity)]
            exact hm_ge
          calc (Nat.bell (m + 1) : ℝ) * (M : ℝ) ^ (m + 1) / (((m + 1)! : ℕ) : ℝ)
              ≤ ((M : ℝ) / ((m + 1 : ℕ) : ℝ)) * A *
                ∑ i ∈ Finset.range (m + 1), (M : ℝ) ^ i / ((i ! : ℕ) : ℝ) := hsum_eq ▸ hsum_le
            _ ≤ ((M : ℝ) / ((m + 1 : ℕ) : ℝ)) * A * E :=
                mul_le_mul_of_nonneg_left hexp_le (by positivity)
            _ = ((M : ℝ) / ((m + 1 : ℕ) : ℝ) * E) * A := by ring
            _ ≤ 1 * A := mul_le_mul_of_nonneg_right hratio (le_of_lt hApos)
            _ = A := one_mul A
  let N := Nat.ceil (2 * A) + 2
  refine ⟨N, fun n hn ↦ ?_⟩
  have h1 := hbound n
  have hfact_pos : (0 : ℝ) < (n ! : ℝ) := by positivity
  have hmul : (Nat.bell n : ℝ) * (M : ℝ) ^ n ≤ A * (n ! : ℝ) := (div_le_iff₀ hfact_pos).mp h1
  have h2pow : 2 * A < (2 : ℝ) ^ n := by
    have hlt : 2 * A < (n : ℝ) := by
      have hceil : 2 * A ≤ (Nat.ceil (2 * A) : ℝ) := Nat.le_ceil _
      have hle : (Nat.ceil (2 * A) : ℝ) + 1 ≤ (n : ℝ) := by
        exact_mod_cast (by omega : Nat.ceil (2 * A) + 1 ≤ n)
      linarith
    have hpow : (n : ℝ) < (2 : ℝ) ^ n := by exact_mod_cast Nat.lt_two_pow_self
    linarith
  have hKM : (K : ℝ) ^ n * (2 : ℝ) ^ n ≤ (M : ℝ) ^ n := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (by
      have : K ≤ max K 1 := le_max_left _ _
      have hcast : (K : ℝ) * 2 ≤ (M : ℝ) := by
        dsimp [M]; exact_mod_cast (by omega : K * 2 ≤ 2 * max K 1)
      exact hcast) n
  have hreal : ((Nat.bell n * (2 * K ^ n) : ℕ) : ℝ) < ((n ! : ℕ) : ℝ) := by
    push_cast
    have hstep1 : (Nat.bell n : ℝ) * (2 * (K : ℝ) ^ n) * (2 : ℝ) ^ n ≤
        2 * (Nat.bell n : ℝ) * (M : ℝ) ^ n := by
      calc (Nat.bell n : ℝ) * (2 * (K : ℝ) ^ n) * (2 : ℝ) ^ n
          = 2 * (Nat.bell n : ℝ) * ((K : ℝ) ^ n * (2 : ℝ) ^ n) := by ring
        _ ≤ 2 * (Nat.bell n : ℝ) * (M : ℝ) ^ n :=
            mul_le_mul_of_nonneg_left hKM (by positivity)
    have hstep2 : 2 * (Nat.bell n : ℝ) * (M : ℝ) ^ n ≤ 2 * A * (n ! : ℝ) := by
      linarith [mul_le_mul_of_nonneg_left hmul (by norm_num : (0 : ℝ) ≤ 2)]
    have hstep3 : 2 * A * (n ! : ℝ) < (n ! : ℝ) * (2 : ℝ) ^ n := by
      rw [mul_comm (n ! : ℝ)]
      exact mul_lt_mul_of_pos_right h2pow hfact_pos
    have hcomb : (Nat.bell n : ℝ) * (2 * (K : ℝ) ^ n) * (2 : ℝ) ^ n < (n ! : ℝ) * (2 : ℝ) ^ n :=
      lt_of_le_of_lt (hstep1.trans hstep2) hstep3
    exact lt_of_mul_lt_mul_right hcomb (by positivity)
  exact_mod_cast hreal

/-! ### 2. Minimal Factorial Families: Speed Bounds and Mutual Separation -/

private lemma canonical_mem_minimalFactorialFamily_cross (lc rc cm : Bool) (m : ℕ) :
    ∀ kind : MinimalFactorialKind,
      (kind = .matchingBipartite ∧ lc = false ∧ rc = false ∧ cm = false) ∨
      (kind = .matchingSplit ∧ lc = true ∧ rc = false ∧ cm = false) ∨
      (kind = .matchingCobipartite ∧ lc = true ∧ rc = true ∧ cm = false) ∨
      (kind = .coMatchingBipartite ∧ lc = false ∧ rc = false ∧ cm = true) ∨
      (kind = .coMatchingSplit ∧ lc = true ∧ rc = false ∧ cm = true) ∨
      (kind = .coMatchingCobipartite ∧ lc = true ∧ rc = true ∧ cm = true) →
      (minimalFactorialFamily kind).Mem (canonicalCrossGraph lc rc cm m) := by
  intro kind hkind
  let e : Fin m ⊕ Fin m ≃ Fin (2 * m) :=
    { toFun := fun s ↦ match s with
        | Sum.inl i => ⟨i.1, by have := i.2; omega⟩
        | Sum.inr j => ⟨m + j.1, by have := j.2; omega⟩
      invFun := fun u ↦ if h : u.1 < m then Sum.inl ⟨u.1, h⟩
        else Sum.inr ⟨u.1 - m, by have := u.2; omega⟩
      left_inv := by
        rintro (i | j)
        · simp [i.2]
        · simp [show ¬(m + j.1 < m) by omega]
      right_inv := by
        intro u; apply Fin.ext; dsimp only
        split_ifs with h
        · rfl
        · dsimp only; omega }
  let H : SimpleGraph (Fin (2 * m)) := (canonicalCrossGraph lc rc cm m).comap e.symm
  have hiso : canonicalCrossGraph lc rc cm m ≃g H :=
    { toEquiv := e, map_rel_iff' := fun {u v} ↦ by simp [H] }
  have hpart : HasBoundedCrossDegreePartition H lc rc cm := by
    have h0 := hasBoundedCrossDegreePartition_canonicalCrossGraph lc rc cm m
    classical
    obtain ⟨side, hL, hR, hdeg⟩ := h0
    refine ⟨fun u ↦ side (e.symm u),
      fun u v huv hu hv ↦ hL _ _ (e.symm.injective.ne huv) hu hv,
      fun u v huv hu hv ↦ hR _ _ (e.symm.injective.ne huv) hu hv,
      fun u ↦ (Finset.card_le_card_of_injOn e.symm (fun v hv ↦ ?_)
        (fun _ _ _ _ h ↦ e.symm.injective h)).trans (hdeg (e.symm u))⟩
    obtain ⟨_, hside, hcond⟩ := Finset.mem_filter.mp hv
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hside, hcond⟩
  refine ⟨2 * m, H, ?_, ⟨hiso⟩⟩
  rcases hkind with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;> exact hpart

/-- Every `minimalFactorialFamily kind` has superexponential speed. -/
theorem not_hasAtMostExponentialSpeed_minimalFactorialFamily (kind : MinimalFactorialKind) :
    ¬(minimalFactorialFamily kind).HasAtMostExponentialSpeed := by
  rintro ⟨C, hC⟩
  obtain ⟨m, hm⟩ := exists_two_pow_lt_factorial C
  -- Define an injection `Equiv.Perm (Fin m) → {G : SimpleGraph (Fin (2 * m)) // G ∈ slice (2*m)}`
  let mkPermGraph (lc rc : Bool) (cross : Fin m → Fin m → Prop) (π : Equiv.Perm (Fin m)) :
      SimpleGraph (Fin (2 * m)) :=
    { Adj := fun u v ↦
        if hu : u.1 < m then
          if hv : v.1 < m then u ≠ v ∧ lc = true
          else cross (π ⟨u.1, hu⟩) ⟨v.1 - m, by have := v.2; omega⟩
        else
          if hv : v.1 < m then cross (π ⟨v.1, hv⟩) ⟨u.1 - m, by have := u.2; omega⟩
          else u ≠ v ∧ rc = true
      symm := ⟨fun u v h ↦ by
        split_ifs at h ⊢ <;> first | exact ⟨h.1.symm, h.2⟩ | exact h⟩
      loopless := ⟨fun u h ↦ by split_ifs at h <;> exact h.1 rfl⟩ }
  have hlower : m ! ≤ (minimalFactorialFamily kind).speed (2 * m) := by
    classical
    suffices ∃ f : Equiv.Perm (Fin m) → SimpleGraph (Fin (2 * m)),
        Function.Injective f ∧ ∀ π, f π ∈ (minimalFactorialFamily kind).slice (2 * m) by
      obtain ⟨f, hf_inj, hf_mem⟩ := this
      let S := Finset.univ.filter fun G : SimpleGraph (Fin (2 * m)) ↦
        G ∈ (minimalFactorialFamily kind).slice (2 * m)
      have hsub : (Finset.univ : Finset (Equiv.Perm (Fin m))).image f ⊆ S := fun G hG ↦ by
        obtain ⟨π, _, rfl⟩ := Finset.mem_image.mp hG
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf_mem π⟩
      calc m ! = Fintype.card (Equiv.Perm (Fin m)) := by rw [Fintype.card_perm, Fintype.card_fin]
        _ = ((Finset.univ : Finset (Equiv.Perm (Fin m))).image f).card := by
            rw [Finset.card_image_of_injective _ hf_inj, Finset.card_univ]
        _ ≤ S.card := Finset.card_le_card hsub
        _ = (minimalFactorialFamily kind).speed (2 * m) := rfl
    have hcross_case : ∀ (lc rc cm : Bool),
        (∀ G : SimpleGraph (Fin (2 * m)),
          HasBoundedCrossDegreePartition G lc rc cm →
            G ∈ (minimalFactorialFamily kind).slice (2 * m)) →
        ∃ f : Equiv.Perm (Fin m) → SimpleGraph (Fin (2 * m)),
          Function.Injective f ∧ ∀ π, f π ∈ (minimalFactorialFamily kind).slice (2 * m) := by
      intro lc rc cm hmem_fn
      let cross : Fin m → Fin m → Prop := fun i j ↦ if cm then i ≠ j else i = j
      refine ⟨mkPermGraph lc rc cross, ?_, fun π ↦ hmem_fn _ ?_⟩
      · intro π₁ π₂ heq
        ext i
        have hiff : ∀ j : Fin m, cross (π₁ i) j ↔ cross (π₂ i) j := fun j ↦ by
          have := congrArg (fun G : SimpleGraph (Fin (2 * m)) ↦
            G.Adj ⟨i.1, by have := i.2; omega⟩ ⟨m + j.1, by have := j.2; omega⟩) heq
          have h1 : (mkPermGraph lc rc cross π₁).Adj ⟨i.1, by have := i.2; omega⟩
              ⟨m + j.1, by have := j.2; omega⟩ ↔ cross (π₁ i) j := by
            simp [mkPermGraph, i.2, show ¬(m + j.1 < m) by omega]
          have h2 : (mkPermGraph lc rc cross π₂).Adj ⟨i.1, by have := i.2; omega⟩
              ⟨m + j.1, by have := j.2; omega⟩ ↔ cross (π₂ i) j := by
            simp [mkPermGraph, i.2, show ¬(m + j.1 < m) by omega]
          exact h1.symm.trans ((eq_iff_iff.mp this).trans h2)
        have hj := hiff (π₁ i)
        dsimp only [cross] at hj
        cases cm
        · simp only [Bool.false_eq_true, ↓reduceIte] at hj
          exact congrArg Fin.val (hj.mp trivial).symm
        · simp only [↓reduceIte, ne_eq, not_true_eq_false, false_iff, Classical.not_not] at hj
          exact congrArg Fin.val hj.symm
      · refine ⟨fun u ↦ decide (m ≤ u.1), ?_, ?_, ?_⟩
        · intro u v huv hu hv
          have hu' : u.1 < m := by simp at hu; omega
          have hv' : v.1 < m := by simp at hv; omega
          simp [mkPermGraph, hu', hv', huv]
        · intro u v huv hu hv
          have hu' : ¬(u.1 < m) := by simp at hu; omega
          have hv' : ¬(v.1 < m) := by simp at hv; omega
          simp [mkPermGraph, hu', hv', huv]
        · intro u
          by_cases hu : u.1 < m
          · let j₀ : Fin (2 * m) := ⟨m + (π ⟨u.1, hu⟩).1, by have := (π ⟨u.1, hu⟩).2; omega⟩
            have hsub : (Finset.univ.filter fun v : Fin (2 * m) ↦
                decide (m ≤ v.1) = !decide (m ≤ u.1) ∧
                (if cm then ¬(mkPermGraph lc rc cross π).Adj u v
                  else (mkPermGraph lc rc cross π).Adj u v)) ⊆ {j₀} := by
              intro v hv
              have hv' := (Finset.mem_filter.mp hv).2
              have hvm : ¬(v.1 < m) := by simp [show ¬(m ≤ u.1) by omega] at hv'; omega
              simp only [Finset.mem_singleton, mkPermGraph, hu, hvm, ↓reduceDIte, cross] at hv' ⊢
              apply Fin.ext
              have hval : π ⟨u.1, hu⟩ = ⟨v.1 - m, by have := v.2; omega⟩ := by
                cases cm <;> simpa using hv'.2
              have hval' := congrArg Fin.val hval; dsimp only [j₀] at hval' ⊢; omega
            have hle1 : (Finset.univ.filter fun v : Fin (2 * m) ↦
                decide (m ≤ v.1) = !decide (m ≤ u.1) ∧
                (if cm then ¬(mkPermGraph lc rc cross π).Adj u v
                  else (mkPermGraph lc rc cross π).Adj u v)).card ≤ 1 :=
              (Finset.card_le_card hsub).trans (by simp)
            exact le_of_eq_of_le (by congr 1; ext v; simp) hle1
          · let i₀ : Fin (2 * m) := ⟨(π.symm ⟨u.1 - m, by have := u.2; omega⟩).1,
              by have := (π.symm ⟨u.1 - m, by have := u.2; omega⟩).2; omega⟩
            have hsub : (Finset.univ.filter fun v : Fin (2 * m) ↦
                decide (m ≤ v.1) = !decide (m ≤ u.1) ∧
                (if cm then ¬(mkPermGraph lc rc cross π).Adj u v
                  else (mkPermGraph lc rc cross π).Adj u v)) ⊆ {i₀} := by
              intro v hv
              have hv' := (Finset.mem_filter.mp hv).2
              have hvm : v.1 < m := by simp [show m ≤ u.1 by omega] at hv'; omega
              simp only [Finset.mem_singleton, mkPermGraph, hu, hvm, ↓reduceDIte, cross] at hv' ⊢
              apply Fin.ext
              have hval : π ⟨v.1, hvm⟩ = ⟨u.1 - m, by have := u.2; omega⟩ := by
                cases cm <;> simpa using hv'.2
              have hval2 : (⟨v.1, hvm⟩ : Fin m) = π.symm ⟨u.1 - m, by have := u.2; omega⟩ := by
                rw [← hval, Equiv.symm_apply_apply]
              simpa [i₀] using congrArg Fin.val hval2
            have hle1 : (Finset.univ.filter fun v : Fin (2 * m) ↦
                decide (m ≤ v.1) = !decide (m ≤ u.1) ∧
                (if cm then ¬(mkPermGraph lc rc cross π).Adj u v
                  else (mkPermGraph lc rc cross π).Adj u v)).card ≤ 1 :=
              (Finset.card_le_card hsub).trans (by simp)
            exact le_of_eq_of_le (by congr 1; ext v; simp) hle1
    have hchain_case : ∀ (lc rc : Bool) (T : SimpleGraph (Fin m ⊕ Fin m)),
        (∀ i j, T.Adj (Sum.inl i) (Sum.inl j) ↔ i ≠ j ∧ lc = true) →
        (∀ i j, T.Adj (Sum.inr i) (Sum.inr j) ↔ i ≠ j ∧ rc = true) →
        (∀ i j, T.Adj (Sum.inl i) (Sum.inr j) ↔ i ≤ j) →
        (∀ G : SimpleGraph (Fin (2 * m)), Nonempty (G ↪g T) →
          G ∈ (minimalFactorialFamily kind).slice (2 * m)) →
        ∃ f : Equiv.Perm (Fin m) → SimpleGraph (Fin (2 * m)),
          Function.Injective f ∧ ∀ π, f π ∈ (minimalFactorialFamily kind).slice (2 * m) := by
      intro lc rc T hLL hRR hLR hmem_fn
      refine ⟨mkPermGraph lc rc (· ≤ ·), ?_, fun π ↦ hmem_fn _ ?_⟩
      · intro π₁ π₂ heq
        ext i
        have hiff : ∀ j : Fin m, π₁ i ≤ j ↔ π₂ i ≤ j := fun j ↦ by
          have := congrArg (fun G : SimpleGraph (Fin (2 * m)) ↦
            G.Adj ⟨i.1, by have := i.2; omega⟩ ⟨m + j.1, by have := j.2; omega⟩) heq
          have h1 : (mkPermGraph lc rc (· ≤ ·) π₁).Adj ⟨i.1, by have := i.2; omega⟩
              ⟨m + j.1, by have := j.2; omega⟩ ↔ π₁ i ≤ j := by
            simp [mkPermGraph, i.2, show ¬(m + j.1 < m) by omega]
          have h2 : (mkPermGraph lc rc (· ≤ ·) π₂).Adj ⟨i.1, by have := i.2; omega⟩
              ⟨m + j.1, by have := j.2; omega⟩ ↔ π₂ i ≤ j := by
            simp [mkPermGraph, i.2, show ¬(m + j.1 < m) by omega]
          exact h1.symm.trans ((eq_iff_iff.mp this).trans h2)
        exact le_antisymm ((hiff (π₂ i)).mpr le_rfl) ((hiff (π₁ i)).mp le_rfl)
      · let toT (u : Fin (2 * m)) : Fin m ⊕ Fin m :=
          if h : u.1 < m then Sum.inl (π ⟨u.1, h⟩) else Sum.inr ⟨u.1 - m, by have := u.2; omega⟩
        refine ⟨{
          toFun := toT
          inj' := fun u v heq ↦ by
            dsimp only [toT] at heq
            by_cases hu : u.1 < m <;> by_cases hv : v.1 < m <;>
              simp only [hu, hv, ↓reduceDIte] at heq
            · have := congrArg Fin.val (π.injective (Sum.inl.inj heq)); exact Fin.ext this
            · cases heq
            · cases heq
            · have hval := congrArg Fin.val (Sum.inr.inj heq)
              dsimp only at hval
              exact Fin.ext (by omega)
          map_rel_iff' := fun {u v} ↦ by
            change T.Adj (toT u) (toT v) ↔ (mkPermGraph lc rc (· ≤ ·) π).Adj u v
            dsimp only [toT, mkPermGraph]
            split_ifs with hu hv hv
            · rw [hLL]; exact ⟨fun ⟨h1, h2⟩ ↦ ⟨fun h ↦ h1 (by subst h; rfl), h2⟩,
                fun ⟨h1, h2⟩ ↦ ⟨π.injective.ne (fun h ↦ h1 (Fin.ext (Fin.mk.inj h))), h2⟩⟩
            · exact hLR _ _
            · rw [T.adj_comm]; exact hLR _ _
            · rw [hRR]; exact ⟨fun ⟨h1, h2⟩ ↦ ⟨fun h ↦ h1 (by subst h; rfl), h2⟩,
                fun ⟨h1, h2⟩ ↦ ⟨fun h ↦ h1 (Fin.ext (by
                  have hval := congrArg Fin.val h; dsimp only at hval; omega)), h2⟩⟩ }⟩
    cases kind
    · exact hcross_case false false false (fun _ h ↦ h)
    · exact hcross_case true false false (fun _ h ↦ h)
    · exact hcross_case true true false (fun _ h ↦ h)
    · exact hcross_case false false true (fun _ h ↦ h)
    · exact hcross_case true false true (fun _ h ↦ h)
    · exact hcross_case true true true (fun _ h ↦ h)
    · exact hchain_case false false (halfGraph m) (fun _ _ ↦ by simp) (fun _ _ ↦ by simp)
        (fun _ _ ↦ Iff.rfl) (fun G h ↦ ⟨2 * m, G, ⟨m, h⟩, ⟨SimpleGraph.Embedding.refl⟩⟩)
    · exact hchain_case true false (thresholdChainGraph m) (fun _ _ ↦ by simp) (fun _ _ ↦ by simp)
        (fun _ _ ↦ Iff.rfl) (fun G h ↦ ⟨2 * m, G, ⟨m, h⟩, ⟨SimpleGraph.Embedding.refl⟩⟩)
    · exact hchain_case true true (coHalfGraph m) (fun _ _ ↦ by simp) (fun _ _ ↦ by simp)
        (fun _ _ ↦ Iff.rfl) (fun G h ↦ ⟨2 * m, G, ⟨m, h⟩, ⟨SimpleGraph.Embedding.refl⟩⟩)
  have hupper := hC (2 * m)
  omega

/-- Every `minimalFactorialFamily kind` has at most factorial speed. -/
theorem hasAtMostFactorialSpeed_minimalFactorialFamily (kind : MinimalFactorialKind) :
    (minimalFactorialFamily kind).HasAtMostFactorialSpeed := by
  classical
  have hlog_bound : ∀ n : ℕ, 2 ^ n * (n + 1) ^ n ≤ 2 ^ (3 * n * Nat.log 2 (n + 2) + 3) := by
    intro n
    have hlog : 1 ≤ Nat.log 2 (n + 2) := Nat.le_log_of_pow_le (by decide) (by omega)
    have hlt : n + 1 ≤ 2 ^ (Nat.log 2 (n + 2) + 1) :=
      le_of_lt ((Nat.lt_pow_succ_log_self (by decide) (n + 2)).trans_le' (by omega))
    calc 2 ^ n * (n + 1) ^ n
        ≤ 2 ^ n * (2 ^ (Nat.log 2 (n + 2) + 1)) ^ n :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hlt n)
      _ = 2 ^ (n + (Nat.log 2 (n + 2) + 1) * n) := by rw [← Nat.pow_mul, ← Nat.pow_add]
      _ ≤ 2 ^ (3 * n * Nat.log 2 (n + 2) + 3) :=
          Nat.pow_le_pow_right (by decide) (by nlinarith)
  have hcross_fac : ∀ (lc rc cm : Bool) (n : ℕ),
      (Finset.univ.filter fun G : SimpleGraph (Fin n) ↦
        HasBoundedCrossDegreePartition G lc rc cm).card ≤ 2 ^ n * (n + 1) ^ n := by
    intro lc rc cm n
    let S := Finset.univ.filter fun G : SimpleGraph (Fin n) ↦
      HasBoundedCrossDegreePartition G lc rc cm
    have hcode : ∀ G : {G : SimpleGraph (Fin n) // G ∈ S},
        ∃ p : (Fin n → Bool) × (Fin n → Fin (n + 1)),
          ∀ u v : Fin n, u ≠ v →
            (G.1.Adj u v ↔
              if p.1 u = false ∧ p.1 v = false then lc = true
              else if p.1 u = true ∧ p.1 v = true then rc = true
              else if cm then (p.2 u).1 ≠ v.1 else (p.2 u).1 = v.1) := by
      rintro ⟨G, hG⟩
      obtain ⟨side, h0, h1, hdeg⟩ := (Finset.mem_filter.mp hG).2
      let nbr (u : Fin n) : Finset (Fin n) := Finset.univ.filter fun v : Fin n ↦
        side v = !side u ∧ (if cm then ¬G.Adj u v else G.Adj u v)
      let partner (u : Fin n) : Fin (n + 1) :=
        if hne : (nbr u).Nonempty then
          ⟨(Classical.choose hne).1, by have := (Classical.choose hne).2; omega⟩
        else ⟨n, Nat.lt_succ_self n⟩
      refine ⟨(side, partner), fun u v huv ↦ ?_⟩
      by_cases hu : side u = false <;> by_cases hv : side v = false
      · simp [hu, hv, h0 u v huv hu hv]
      · have hv1 : side v = true := Bool.eq_true_of_not_eq_false hv
        simp only [hu, hv1, Bool.true_eq_false, Bool.false_eq_true, and_false, false_and,
          ↓reduceIte]
        have hmem_iff : v ∈ nbr u ↔ (if cm then ¬G.Adj u v else G.Adj u v) := by
          simp [nbr, hu, hv1]
        have hcard1 : (nbr u).card ≤ 1 := by convert hdeg u
        have heq_iff : (partner u).1 = v.1 ↔ v ∈ nbr u := by
          dsimp only [partner]
          split_ifs with hne
          · constructor
            · intro h; have : v = Classical.choose hne := Fin.ext h.symm
              exact this ▸ Classical.choose_spec hne
            · intro hv_mem
              exact congrArg Fin.val
                (Finset.card_le_one.mp hcard1 _ (Classical.choose_spec hne) _ hv_mem)
          · constructor
            · intro h; dsimp only at h; have := v.2; omega
            · intro hv_mem; exact False.elim (hne ⟨v, hv_mem⟩)
        cases cm <;> simp [heq_iff, hmem_iff]
      · have hu1 : side u = true := Bool.eq_true_of_not_eq_false hu
        simp only [hu1, hv, Bool.true_eq_false, Bool.false_eq_true, and_false, false_and,
          ↓reduceIte]
        have hmem_iff : v ∈ nbr u ↔ (if cm then ¬G.Adj u v else G.Adj u v) := by
          simp [nbr, hu1, hv]
        have hcard1 : (nbr u).card ≤ 1 := by convert hdeg u
        have heq_iff : (partner u).1 = v.1 ↔ v ∈ nbr u := by
          dsimp only [partner]
          split_ifs with hne
          · constructor
            · intro h; have : v = Classical.choose hne := Fin.ext h.symm
              exact this ▸ Classical.choose_spec hne
            · intro hv_mem
              exact congrArg Fin.val
                (Finset.card_le_one.mp hcard1 _ (Classical.choose_spec hne) _ hv_mem)
          · constructor
            · intro h; dsimp only at h; have := v.2; omega
            · intro hv_mem; exact False.elim (hne ⟨v, hv_mem⟩)
        cases cm <;> simp [heq_iff, hmem_iff]
      · have hu1 : side u = true := Bool.eq_true_of_not_eq_false hu
        have hv1 : side v = true := Bool.eq_true_of_not_eq_false hv
        simp [hu1, hv1, h1 u v huv hu1 hv1]
    choose f hf using hcode
    have hinj : Function.Injective f := fun G₁ G₂ heq ↦ by
      apply Subtype.ext; ext u v
      by_cases huv : u = v
      · subst huv; simp
      · rw [hf G₁ u v huv, hf G₂ u v huv, heq]
    have hcard := Fintype.card_le_of_injective f hinj
    simpa [Fintype.card_prod, Fintype.card_fun] using hcard
  have hchain_fac : ∀ (lc rc : Bool) (T : ∀ k : ℕ, SimpleGraph (Fin k ⊕ Fin k)),
      (∀ k (i j : Fin k), (T k).Adj (Sum.inl i) (Sum.inl j) ↔ i ≠ j ∧ lc = true) →
      (∀ k (i j : Fin k), (T k).Adj (Sum.inr i) (Sum.inr j) ↔ i ≠ j ∧ rc = true) →
      (∀ k (i j : Fin k), (T k).Adj (Sum.inl i) (Sum.inr j) ↔ i ≤ j) →
      ∀ n : ℕ, (Finset.univ.filter fun G : SimpleGraph (Fin n) ↦
        ∃ k : ℕ, Nonempty (G ↪g T k)).card ≤ 2 ^ n * (n + 1) ^ n := by
    intro lc rc T hLL hRR hLR n
    let S := Finset.univ.filter fun G : SimpleGraph (Fin n) ↦ ∃ k : ℕ, Nonempty (G ↪g T k)
    have hcode : ∀ G : {G : SimpleGraph (Fin n) // G ∈ S},
        ∃ p : (Fin n → Bool) × (Fin n → Fin (n + 1)),
          ∀ u v : Fin n, u ≠ v →
            (G.1.Adj u v ↔
              if p.1 u = false ∧ p.1 v = false then lc = true
              else if p.1 u = true ∧ p.1 v = true then rc = true
              else if p.1 u = false then p.2 u ≤ p.2 v
              else p.2 v ≤ p.2 u) := by
      rintro ⟨G, hG⟩
      obtain ⟨k, ⟨emb⟩⟩ := (Finset.mem_filter.mp hG).2
      let side (u : Fin n) : Bool := match emb u with | Sum.inl _ => false | Sum.inr _ => true
      let val (u : Fin n) : ℕ := match emb u with | Sum.inl i => i.1 | Sum.inr j => j.1
      let rank (u : Fin n) : Fin (n + 1) :=
        ⟨(Finset.univ.filter fun w : Fin n ↦ val w < val u).card,
          Nat.lt_succ_of_le ((Finset.card_le_univ _).trans_eq (by simp))⟩
      have hrank_le : ∀ u v : Fin n, rank u ≤ rank v ↔ val u ≤ val v := by
        intro u v
        simp only [Fin.le_def, rank]
        constructor
        · intro hle
          by_contra hgt
          push Not at hgt
          have hss : (Finset.univ.filter fun w : Fin n ↦ val w < val v) ⊂
              (Finset.univ.filter fun w : Fin n ↦ val w < val u) := by
            rw [Finset.ssubset_iff_of_subset]
            · exact ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩,
                fun h ↦ lt_irrefl _ (Finset.mem_filter.mp h).2⟩
            · intro w hw; exact Finset.mem_filter.mpr
                ⟨Finset.mem_univ _, lt_trans (Finset.mem_filter.mp hw).2 hgt⟩
          have := Finset.card_lt_card hss; omega
        · intro hle
          exact Finset.card_le_card fun w hw ↦ Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, lt_of_lt_of_le (Finset.mem_filter.mp hw).2 hle⟩
      refine ⟨(side, rank), fun u v huv ↦ ?_⟩
      rw [← emb.map_adj_iff]
      cases hu : emb u with
      | inl i =>
        cases hv : emb v with
        | inl j =>
          have hij : i ≠ j := fun h ↦ huv (emb.injective (by rw [hu, hv, h]))
          simp [side, hu, hv, hLL, hij]
        | inr j =>
          simp [side, hu, hv, hLR, hrank_le, val]
      | inr i =>
        cases hv : emb v with
        | inl j =>
          rw [(T k).adj_comm]
          simp [side, hu, hv, hLR, hrank_le, val]
        | inr j =>
          have hij : i ≠ j := fun h ↦ huv (emb.injective (by rw [hu, hv, h]))
          simp [side, hu, hv, hRR, hij]
    choose f hf using hcode
    have hinj : Function.Injective f := fun G₁ G₂ heq ↦ by
      apply Subtype.ext; ext u v
      by_cases huv : u = v
      · subst huv; simp
      · rw [hf G₁ u v huv, hf G₂ u v huv, heq]
    have hcard := Fintype.card_le_of_injective f hinj
    simpa [Fintype.card_prod, Fintype.card_fun] using hcard
  refine ⟨3, fun n ↦ (?_ : (minimalFactorialFamily kind).speed n ≤ 2 ^ n * (n + 1) ^ n).trans
    (hlog_bound n)⟩
  cases kind
  · exact hcross_fac false false false n
  · exact hcross_fac true false false n
  · exact hcross_fac true true false n
  · exact hcross_fac false false true n
  · exact hcross_fac true false true n
  · exact hcross_fac true true true n
  · refine (Finset.card_le_card fun G hG ↦ ?_).trans
      (hchain_fac false false halfGraph (fun _ _ _ ↦ by simp)
        (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ Iff.rfl) n)
    obtain ⟨_, ⟨m, H, ⟨k, ⟨e1⟩⟩, ⟨e2⟩⟩⟩ := Finset.mem_filter.mp hG
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, k, ⟨e2.trans e1⟩⟩
  · refine (Finset.card_le_card fun G hG ↦ ?_).trans
      (hchain_fac true false thresholdChainGraph (fun _ _ _ ↦ by simp)
        (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ Iff.rfl) n)
    obtain ⟨_, ⟨m, H, ⟨k, ⟨e1⟩⟩, ⟨e2⟩⟩⟩ := Finset.mem_filter.mp hG
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, k, ⟨e2.trans e1⟩⟩
  · refine (Finset.card_le_card fun G hG ↦ ?_).trans
      (hchain_fac true true coHalfGraph (fun _ _ _ ↦ by simp)
        (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ Iff.rfl) n)
    obtain ⟨_, ⟨m, H, ⟨k, ⟨e1⟩⟩, ⟨e2⟩⟩⟩ := Finset.mem_filter.mp hG
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, k, ⟨e2.trans e1⟩⟩

/-- Canonical generator graph of parameter `m` for each of the nine minimal factorial kinds. -/
@[expose]
def minimalFactorialGenerator : MinimalFactorialKind → (m : ℕ) → SimpleGraph (Fin m ⊕ Fin m)
  | .matchingBipartite, m => canonicalCrossGraph false false false m
  | .matchingSplit, m => canonicalCrossGraph true false false m
  | .matchingCobipartite, m => canonicalCrossGraph true true false m
  | .coMatchingBipartite, m => canonicalCrossGraph false false true m
  | .coMatchingSplit, m => canonicalCrossGraph true false true m
  | .coMatchingCobipartite, m => canonicalCrossGraph true true true m
  | .chainBipartite, m => halfGraph m
  | .chainThreshold, m => thresholdChainGraph m
  | .chainCobipartite, m => coHalfGraph m

@[simp]
theorem minimalFactorialGenerator_matchingBipartite (m : ℕ) :
    minimalFactorialGenerator .matchingBipartite m = canonicalCrossGraph false false false m := rfl

@[simp]
theorem minimalFactorialGenerator_matchingSplit (m : ℕ) :
    minimalFactorialGenerator .matchingSplit m = canonicalCrossGraph true false false m := rfl

@[simp]
theorem minimalFactorialGenerator_matchingCobipartite (m : ℕ) :
    minimalFactorialGenerator .matchingCobipartite m = canonicalCrossGraph true true false m := rfl

@[simp]
theorem minimalFactorialGenerator_coMatchingBipartite (m : ℕ) :
    minimalFactorialGenerator .coMatchingBipartite m =
      canonicalCrossGraph false false true m := rfl

@[simp]
theorem minimalFactorialGenerator_coMatchingSplit (m : ℕ) :
    minimalFactorialGenerator .coMatchingSplit m = canonicalCrossGraph true false true m := rfl

@[simp]
theorem minimalFactorialGenerator_coMatchingCobipartite (m : ℕ) :
    minimalFactorialGenerator .coMatchingCobipartite m =
      canonicalCrossGraph true true true m := rfl

@[simp]
theorem minimalFactorialGenerator_chainBipartite (m : ℕ) :
    minimalFactorialGenerator .chainBipartite m = halfGraph m := rfl

@[simp]
theorem minimalFactorialGenerator_chainThreshold (m : ℕ) :
    minimalFactorialGenerator .chainThreshold m = thresholdChainGraph m := rfl

@[simp]
theorem minimalFactorialGenerator_chainCobipartite (m : ℕ) :
    minimalFactorialGenerator .chainCobipartite m = coHalfGraph m := rfl

/-- Every member of `minimalFactorialFamily kind` on `Fin n` embeds into
`minimalFactorialGenerator kind n`. -/
theorem exists_embedding_minimalFactorialGenerator {kind : MinimalFactorialKind} {n : ℕ}
    {G : SimpleGraph (Fin n)} (hG : G ∈ (minimalFactorialFamily kind).slice n) :
    Nonempty (G ↪g minimalFactorialGenerator kind n) := by
  classical
  have hcross : ∀ (lc rc cm : Bool), HasBoundedCrossDegreePartition G lc rc cm →
      Nonempty (G ↪g canonicalCrossGraph lc rc cm n) := by
    intro lc rc cm ⟨side, h0, h1, hdeg⟩
    let L := Finset.univ.filter fun u : Fin n ↦ side u = false
    let R := Finset.univ.filter fun u : Fin n ↦ side u = true
    -- Pair each vertex in `L` with its unique cross-neighbor (or cross-non-neighbor) in `R`
    let hasP (u : Fin n) : Prop :=
      ∃ v : Fin n, side v = !side u ∧ (if cm then ¬G.Adj u v else G.Adj u v)
    let matchedL := L.filter hasP
    let unmL := L \ matchedL
    let matchedR := R.filter hasP
    let unmR := R \ matchedR
    -- Bijection between `matchedL` and `matchedR`: match `u ∈ matchedL` to its unique partner `v`
    have hpartner_uniq : ∀ u : Fin n, ∀ v₁ v₂ : Fin n,
        side v₁ = !side u → (if cm then ¬G.Adj u v₁ else G.Adj u v₁) →
        side v₂ = !side u → (if cm then ¬G.Adj u v₂ else G.Adj u v₂) → v₁ = v₂ := by
      intro u v₁ v₂ hs1 hc1 hs2 hc2
      let Su := Finset.univ.filter fun v : Fin n ↦
        side v = !side u ∧ (if cm then ¬G.Adj u v else G.Adj u v)
      have hdeg' : Su.card ≤ 1 := by convert hdeg u
      have hv1 : v₁ ∈ Su := Finset.mem_filter.mpr ⟨Finset.mem_univ v₁, hs1, hc1⟩
      have hv2 : v₂ ∈ Su := Finset.mem_filter.mpr ⟨Finset.mem_univ v₂, hs2, hc2⟩
      exact Finset.card_le_one.mp hdeg' _ hv1 _ hv2
    -- Assign indices in `Fin n`: matched pairs get `0 .. mL - 1`, `unmL` gets `mL .. mL + uL - 1`,
    -- `unmR` gets `mL + uL .. mL + uL + uR - 1` (all `< n` since `mL + uL + uR ≤ |L| + |R| = n`!)
    have hcard_sum : matchedL.card + unmL.card + unmR.card ≤ n := by
      have h1 : unmL.card + matchedL.card = L.card :=
        Finset.card_sdiff_add_card_eq_card (Finset.filter_subset hasP L)
      have h2 : L.card + R.card = n := by
        rw [← Finset.card_union_of_disjoint]
        · have heq : L ∪ R = Finset.univ := by
            ext u; simp only [L, R, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
            cases side u <;> simp
          rw [heq, Finset.card_univ, Fintype.card_fin]
        · rw [Finset.disjoint_left]; intro u hL hR
          have h1' := (Finset.mem_filter.mp hL).2
          have h2' := (Finset.mem_filter.mp hR).2
          rw [h1'] at h2'; cases h2'
      have h3 : unmR.card ≤ R.card := Finset.card_le_card Finset.sdiff_subset
      omega
    obtain ⟨eML⟩ : Nonempty (matchedL ≃ Fin matchedL.card) := ⟨Fintype.equivFinOfCardEq (by simp)⟩
    obtain ⟨eUL⟩ : Nonempty (unmL ≃ Fin unmL.card) := ⟨Fintype.equivFinOfCardEq (by simp)⟩
    obtain ⟨eUR⟩ : Nonempty (unmR ≃ Fin unmR.card) := ⟨Fintype.equivFinOfCardEq (by simp)⟩
    have hmatchR_mem : ∀ u (hMR : u ∈ matchedR),
        Classical.choose (Finset.mem_filter.mp hMR).2 ∈ matchedL := by
      intro u hMR
      have hwspec := Classical.choose_spec (Finset.mem_filter.mp hMR).2
      have huR : side u = true := (Finset.mem_filter.mp (Finset.mem_filter.mp hMR).1).2
      have hwL : side (Classical.choose (Finset.mem_filter.mp hMR).2) = false := by
        simpa [huR] using hwspec.1
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwL⟩, u,
        huR.trans (by rw [hwL]; rfl), ?_⟩
      cases cm <;> simpa [G.adj_comm] using hwspec.2
    let toF (u : Fin n) : Fin n ⊕ Fin n :=
      if hL : u ∈ matchedL then Sum.inl ⟨(eML ⟨u, hL⟩).1, by have := (eML ⟨u, hL⟩).2; omega⟩
      else if hUL : u ∈ unmL then
        Sum.inl ⟨matchedL.card + (eUL ⟨u, hUL⟩).1, by have := (eUL ⟨u, hUL⟩).2; omega⟩
      else if hMR : u ∈ matchedR then
        let w := Classical.choose (Finset.mem_filter.mp hMR).2
        Sum.inr ⟨(eML ⟨w, hmatchR_mem u hMR⟩).1,
          by have := (eML ⟨w, hmatchR_mem u hMR⟩).2; omega⟩
      else
        have hUR : u ∈ unmR := by
          have huR : u ∈ R := by
            by_contra hnR
            have huL : u ∈ L := by
              simp only [L, R, Finset.mem_filter, Finset.mem_univ, true_and] at hnR ⊢
              cases hs : side u <;> simp_all
            exact hUL (Finset.mem_sdiff.mpr ⟨huL, hL⟩)
          exact Finset.mem_sdiff.mpr ⟨huR, hMR⟩
        Sum.inr ⟨matchedL.card + unmL.card + (eUR ⟨u, hUR⟩).1, by have := (eUR ⟨u, hUR⟩).2; omega⟩
    have htoF_side : ∀ u : Fin n, (side u = false → ∃ i, toF u = Sum.inl i) ∧
        (side u = true → ∃ j, toF u = Sum.inr j) := by
      intro u
      constructor
      · intro hu
        have huL : u ∈ L := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩
        dsimp only [toF]
        split_ifs with h1 h2
        · exact ⟨_, rfl⟩
        · exact ⟨_, rfl⟩
        · exact False.elim (h2 (Finset.mem_sdiff.mpr ⟨huL, h1⟩))
        · exact False.elim (h2 (Finset.mem_sdiff.mpr ⟨huL, h1⟩))
      · intro hu
        have hnL : u ∉ matchedL := fun h ↦ by
          have := (Finset.mem_filter.mp (Finset.mem_filter.mp h).1).2; rw [hu] at this; cases this
        have hnUL : u ∉ unmL := fun h ↦ by
          have := (Finset.mem_filter.mp (Finset.mem_sdiff.mp h).1).2; rw [hu] at this; cases this
        dsimp only [toF]; simp only [hnL, hnUL, ↓reduceDIte]
        split_ifs <;> exact ⟨_, rfl⟩
    have htoF_inj : Function.Injective toF := by
      intro u₁ u₂ heq
      dsimp only [toF] at heq
      by_cases h1 : u₁ ∈ matchedL
      · simp only [h1, ↓reduceDIte] at heq
        by_cases h2 : u₂ ∈ matchedL
        · simp only [h2, ↓reduceDIte] at heq
          have hv := congrArg Fin.val (Sum.inl.inj heq); dsimp only at hv
          exact congrArg Subtype.val (eML.injective (Fin.ext hv))
        · simp only [h2, ↓reduceDIte] at heq
          by_cases h2u : u₂ ∈ unmL
          · simp only [h2u, ↓reduceDIte] at heq
            have hv := congrArg Fin.val (Sum.inl.inj heq); dsimp only at hv
            have := (eML ⟨u₁, h1⟩).2; omega
          · simp only [h2u, ↓reduceDIte] at heq; split_ifs at heq
      · simp only [h1, ↓reduceDIte] at heq
        by_cases h1u : u₁ ∈ unmL
        · simp only [h1u, ↓reduceDIte] at heq
          by_cases h2 : u₂ ∈ matchedL
          · simp only [h2, ↓reduceDIte] at heq
            have hv := congrArg Fin.val (Sum.inl.inj heq); dsimp only at hv
            have := (eML ⟨u₂, h2⟩).2; omega
          · simp only [h2, ↓reduceDIte] at heq
            by_cases h2u : u₂ ∈ unmL
            · simp only [h2u, ↓reduceDIte] at heq
              have hv := congrArg Fin.val (Sum.inl.inj heq); dsimp only at hv
              have hfin : eUL ⟨u₁, h1u⟩ = eUL ⟨u₂, h2u⟩ := Fin.ext (by omega)
              exact congrArg Subtype.val (eUL.injective hfin)
            · simp only [h2u, ↓reduceDIte] at heq; split_ifs at heq
        · simp only [h1u, ↓reduceDIte] at heq
          by_cases h2 : u₂ ∈ matchedL
          · simp only [h2, ↓reduceDIte] at heq; split_ifs at heq
          · simp only [h2, ↓reduceDIte] at heq
            by_cases h2u : u₂ ∈ unmL
            · simp only [h2u, ↓reduceDIte] at heq; split_ifs at heq
            · simp only [h2u, ↓reduceDIte] at heq
              by_cases h1m : u₁ ∈ matchedR <;> by_cases h2m : u₂ ∈ matchedR
              · simp only [h1m, h2m, ↓reduceDIte] at heq
                have hv := congrArg Fin.val (Sum.inr.inj heq); dsimp only at hv
                have hfin : eML ⟨Classical.choose (Finset.mem_filter.mp h1m).2,
                    hmatchR_mem u₁ h1m⟩ =
                    eML ⟨Classical.choose (Finset.mem_filter.mp h2m).2, hmatchR_mem u₂ h2m⟩ :=
                  Fin.ext hv
                have hw : Classical.choose (Finset.mem_filter.mp h1m).2 =
                    Classical.choose (Finset.mem_filter.mp h2m).2 :=
                  congrArg Subtype.val (eML.injective hfin)
                have hs1 := Classical.choose_spec (Finset.mem_filter.mp h1m).2
                have hs2 := Classical.choose_spec (Finset.mem_filter.mp h2m).2
                have hu1R : side u₁ = true := (Finset.mem_filter.mp (Finset.mem_filter.mp h1m).1).2
                have hu2R : side u₂ = true := (Finset.mem_filter.mp (Finset.mem_filter.mp h2m).1).2
                have hwL : side (Classical.choose (Finset.mem_filter.mp h1m).2) = false := by
                  simpa [hu1R] using hs1.1
                rw [← hw] at hs2
                exact hpartner_uniq (Classical.choose (Finset.mem_filter.mp h1m).2) u₁ u₂
                  (hu1R.trans (by rw [hwL]; rfl)) (by cases cm <;> simpa [G.adj_comm] using hs1.2)
                  (hu2R.trans (by rw [hwL]; rfl)) (by cases cm <;> simpa [G.adj_comm] using hs2.2)
              · simp only [h1m, h2m, ↓reduceDIte] at heq
                have hv := congrArg Fin.val (Sum.inr.inj heq); dsimp only at hv
                have := (eML ⟨Classical.choose (Finset.mem_filter.mp h1m).2,
                  hmatchR_mem u₁ h1m⟩).2
                omega
              · simp only [h1m, h2m, ↓reduceDIte] at heq
                have hv := congrArg Fin.val (Sum.inr.inj heq); dsimp only at hv
                have := (eML ⟨Classical.choose (Finset.mem_filter.mp h2m).2,
                  hmatchR_mem u₂ h2m⟩).2
                omega
              · simp only [h1m, h2m, ↓reduceDIte] at heq
                have hv := congrArg Fin.val (Sum.inr.inj heq); dsimp only at hv
                have hfin : eUR ⟨u₁, by
                    have huR : u₁ ∈ R := by
                      by_contra hnR
                      have huL : u₁ ∈ L := by
                        simp only [L, R, Finset.mem_filter, Finset.mem_univ, true_and] at hnR ⊢
                        cases hs : side u₁ <;> simp_all
                      exact h1u (Finset.mem_sdiff.mpr ⟨huL, h1⟩)
                    exact Finset.mem_sdiff.mpr ⟨huR, h1m⟩⟩ =
                    eUR ⟨u₂, by
                    have huR : u₂ ∈ R := by
                      by_contra hnR
                      have huL : u₂ ∈ L := by
                        simp only [L, R, Finset.mem_filter, Finset.mem_univ, true_and] at hnR ⊢
                        cases hs : side u₂ <;> simp_all
                      exact h2u (Finset.mem_sdiff.mpr ⟨huL, h2⟩)
                    exact Finset.mem_sdiff.mpr ⟨huR, h2m⟩⟩ := Fin.ext (by omega)
                exact congrArg Subtype.val (eUR.injective hfin)
    refine ⟨{
      toFun := toF
      inj' := htoF_inj
      map_rel_iff' := fun {u v} ↦ by
        change (canonicalCrossGraph lc rc cm n).Adj (toF u) (toF v) ↔ G.Adj u v
        by_cases huv : u = v
        · subst huv; simp
        · have hcross_dir : ∀ x y : Fin n, side x = false → side y = true →
              ((canonicalCrossGraph lc rc cm n).Adj (toF x) (toF y) ↔ G.Adj x y) := by
            intro x y hx hy
            have hxL : x ∈ L := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩
            have hyR : y ∈ R := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy⟩
            have hynML : y ∉ matchedL := fun h ↦ by
              have h' := (Finset.mem_filter.mp (Finset.mem_filter.mp h).1).2
              rw [hy] at h'; cases h'
            have hynUL : y ∉ unmL := fun h ↦ by
              have h' := (Finset.mem_filter.mp (Finset.mem_sdiff.mp h).1).2
              rw [hy] at h'; cases h'
            dsimp only [toF]
            simp only [hynML, hynUL, ↓reduceDIte]
            by_cases hxM : x ∈ matchedL <;> by_cases hyM : y ∈ matchedR
            · simp only [hxM, hyM, ↓reduceDIte, canonicalCrossGraph_adj_inl_inr]
              have hval_eq : (⟨(eML ⟨x, hxM⟩).1, by have := (eML ⟨x, hxM⟩).2; omega⟩ : Fin n) =
                  ⟨(eML ⟨Classical.choose (Finset.mem_filter.mp hyM).2,
                    hmatchR_mem y hyM⟩).1,
                    by have := (eML ⟨Classical.choose (Finset.mem_filter.mp hyM).2,
                      hmatchR_mem y hyM⟩).2; omega⟩ ↔
                  x = Classical.choose (Finset.mem_filter.mp hyM).2 := by
                constructor
                · intro h
                  have hv : (eML ⟨x, hxM⟩).1 =
                      (eML ⟨Classical.choose (Finset.mem_filter.mp hyM).2,
                        hmatchR_mem y hyM⟩).1 := Fin.mk.inj h
                  exact congrArg Subtype.val (eML.injective (Fin.ext hv))
                · intro h; apply Fin.ext; dsimp
                  congr 2; exact Subtype.ext h
              have hw_iff : x = Classical.choose (Finset.mem_filter.mp hyM).2 ↔
                  (if cm then ¬G.Adj x y else G.Adj x y) := by
                have hspec := Classical.choose_spec (Finset.mem_filter.mp hyM).2
                constructor
                · rintro rfl; cases cm <;> simpa [G.adj_comm] using hspec.2
                · intro hcond
                  exact hpartner_uniq y x _ (by simp [hx, hy])
                    (by cases cm <;> simpa [G.adj_comm] using hcond) hspec.1 hspec.2
              cases cm <;> simp [hval_eq, hw_iff]
            · simp only [hxM, hyM, ↓reduceDIte, canonicalCrossGraph_adj_inl_inr, Fin.ext_iff]
              have hne : (eML ⟨x, hxM⟩).1 ≠
                  matchedL.card + unmL.card +
                    (eUR ⟨y, Finset.mem_sdiff.mpr ⟨hyR, hyM⟩⟩).1 := by
                have := (eML ⟨x, hxM⟩).2; omega
              have hncond : ¬(if cm then ¬G.Adj x y else G.Adj x y) := fun hcond ↦
                hyM (Finset.mem_filter.mpr ⟨hyR, x, by simp [hx, hy],
                  by cases cm <;> simpa [G.adj_comm] using hcond⟩)
              cases cm <;> simp_all
            · have hxU : x ∈ unmL := Finset.mem_sdiff.mpr ⟨hxL, hxM⟩
              simp only [hxM, hxU, hyM, ↓reduceDIte, canonicalCrossGraph_adj_inl_inr, Fin.ext_iff]
              have hne : matchedL.card + (eUL ⟨x, hxU⟩).1 ≠
                  (eML ⟨Classical.choose (Finset.mem_filter.mp hyM).2,
                    hmatchR_mem y hyM⟩).1 := by
                have := (eML ⟨Classical.choose (Finset.mem_filter.mp hyM).2,
                  hmatchR_mem y hyM⟩).2
                omega
              have hncond : ¬(if cm then ¬G.Adj x y else G.Adj x y) := fun hcond ↦
                hxM (Finset.mem_filter.mpr ⟨hxL, y, by simp [hx, hy], hcond⟩)
              cases cm <;> simp_all
            · have hxU : x ∈ unmL := Finset.mem_sdiff.mpr ⟨hxL, hxM⟩
              simp only [hxM, hxU, hyM, ↓reduceDIte, canonicalCrossGraph_adj_inl_inr, Fin.ext_iff]
              have hne : matchedL.card + (eUL ⟨x, hxU⟩).1 ≠
                  matchedL.card + unmL.card +
                    (eUR ⟨y, Finset.mem_sdiff.mpr ⟨hyR, hyM⟩⟩).1 := by
                have := (eUL ⟨x, hxU⟩).2; omega
              have hncond : ¬(if cm then ¬G.Adj x y else G.Adj x y) := fun hcond ↦
                hxM (Finset.mem_filter.mpr ⟨hxL, y, by simp [hx, hy], hcond⟩)
              cases cm <;> simp_all
          cases hu : side u <;> cases hv : side v
          · obtain ⟨i, hi⟩ := (htoF_side u).1 hu; obtain ⟨j, hj⟩ := (htoF_side v).1 hv
            rw [hi, hj, h0 u v huv hu hv]
            have hij : i ≠ j := fun h ↦ huv (htoF_inj (by rw [hi, hj, h]))
            simp [canonicalCrossGraph_adj_inl_inl, hij]
          · exact hcross_dir u v hu hv
          · rw [(canonicalCrossGraph lc rc cm n).adj_comm, G.adj_comm]
            exact hcross_dir v u hv hu
          · obtain ⟨i, hi⟩ := (htoF_side u).2 hu; obtain ⟨j, hj⟩ := (htoF_side v).2 hv
            rw [hi, hj, h1 u v huv hu hv]
            have hij : i ≠ j := fun h ↦ huv (htoF_inj (by rw [hi, hj, h]))
            simp [canonicalCrossGraph_adj_inr_inr, hij] }⟩
  have hchain : ∀ (lc rc : Bool) (T : ∀ k : ℕ, SimpleGraph (Fin k ⊕ Fin k)),
      (∀ k (i j : Fin k), (T k).Adj (Sum.inl i) (Sum.inl j) ↔ i ≠ j ∧ lc = true) →
      (∀ k (i j : Fin k), (T k).Adj (Sum.inr i) (Sum.inr j) ↔ i ≠ j ∧ rc = true) →
      (∀ k (i j : Fin k), (T k).Adj (Sum.inl i) (Sum.inr j) ↔ i ≤ j) →
      (∃ k : ℕ, Nonempty (G ↪g T k)) → Nonempty (G ↪g T n) := by
    intro lc rc T hLL hRR hLR ⟨k, ⟨emb⟩⟩
    let val (u : Fin n) : ℕ := match emb u with | Sum.inl i => i.1 | Sum.inr j => j.1
    let idxSet : Finset ℕ := Finset.univ.image val
    have hidx_le : idxSet.card ≤ n := (Finset.card_image_le).trans (by simp)
    let rank (u : Fin n) : Fin n :=
      ⟨(idxSet.filter fun x ↦ x < val u).card, by
        have hss : (idxSet.filter fun x ↦ x < val u) ⊂ idxSet := by
          rw [Finset.ssubset_iff_of_subset (Finset.filter_subset _ _)]
          exact ⟨val u, Finset.mem_image_of_mem val (Finset.mem_univ u),
            fun h ↦ lt_irrefl _ (Finset.mem_filter.mp h).2⟩
        exact lt_of_lt_of_le (Finset.card_lt_card hss) hidx_le⟩
    have hrank_le : ∀ u v : Fin n, rank u ≤ rank v ↔ val u ≤ val v := by
      intro u v
      simp only [Fin.le_def, rank]
      constructor
      · intro hle; by_contra hgt; push Not at hgt
        have hss : (idxSet.filter fun x ↦ x < val v) ⊂ (idxSet.filter fun x ↦ x < val u) := by
          rw [Finset.ssubset_iff_of_subset]
          · exact ⟨val v, Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _),
            hgt⟩,
              fun h ↦ lt_irrefl _ (Finset.mem_filter.mp h).2⟩
          · intro x hx; exact Finset.mem_filter.mpr
              ⟨(Finset.mem_filter.mp hx).1, lt_trans (Finset.mem_filter.mp hx).2 hgt⟩
        have := Finset.card_lt_card hss; omega
      · intro hle
        exact Finset.card_le_card fun x hx ↦ Finset.mem_filter.mpr
          ⟨(Finset.mem_filter.mp hx).1, lt_of_lt_of_le (Finset.mem_filter.mp hx).2 hle⟩
    have hrank_inj : ∀ u v : Fin n, val u = val v ↔ rank u = rank v := fun u v ↦
      ⟨fun h ↦ le_antisymm ((hrank_le u v).mpr h.le) ((hrank_le v u).mpr h.ge),
       fun h ↦ le_antisymm ((hrank_le u v).mp h.le) ((hrank_le v u).mp h.ge)⟩
    let toT (u : Fin n) : Fin n ⊕ Fin n :=
      match emb u with
      | Sum.inl _ => Sum.inl (rank u)
      | Sum.inr _ => Sum.inr (rank u)
    refine ⟨{
      toFun := toT
      inj' := fun u v heq ↦ by
        dsimp only [toT] at heq
        cases hu : emb u <;> cases hv : emb v <;> rw [hu, hv] at heq
        · have hveq := (hrank_inj u v).mpr (Sum.inl.inj heq)
          exact emb.injective (by
            rw [hu, hv]; congr 1; exact Fin.ext (by simpa [val, hu, hv] using hveq))
        · cases heq
        · cases heq
        · have hveq := (hrank_inj u v).mpr (Sum.inr.inj heq)
          exact emb.injective (by
            rw [hu, hv]; congr 1; exact Fin.ext (by simpa [val, hu, hv] using hveq))
      map_rel_iff' := fun {u v} ↦ by
        change (T n).Adj (toT u) (toT v) ↔ G.Adj u v
        rw [← emb.map_adj_iff]
        dsimp only [toT]
        cases hu : emb u <;> cases hv : emb v
        · simp only [hLL]
          exact ⟨fun ⟨hne, hlc⟩ ↦ ⟨fun h ↦ hne ((hrank_inj u v).mp (by simp [val, hu, hv, h])),
            hlc⟩,
            fun ⟨hne, hlc⟩ ↦ ⟨fun h ↦ hne (Fin.ext (by
              simpa [val, hu, hv] using (hrank_inj u v).mpr h)), hlc⟩⟩
        · simp only [hLR, hrank_le, val, hu, hv, Fin.le_def]
        · rw [(T n).adj_comm, (T k).adj_comm]; simp only [hLR, hrank_le, val, hu, hv, Fin.le_def]
        · simp only [hRR]
          exact ⟨fun ⟨hne, hrc⟩ ↦ ⟨fun h ↦ hne ((hrank_inj u v).mp (by simp [val, hu, hv, h])),
            hrc⟩,
            fun ⟨hne, hrc⟩ ↦ ⟨fun h ↦ hne (Fin.ext (by
              simpa [val, hu, hv] using (hrank_inj u v).mpr h)), hrc⟩⟩ }⟩
  cases kind
  · exact hcross false false false hG
  · exact hcross true false false hG
  · exact hcross true true false hG
  · exact hcross false false true hG
  · exact hcross true false true hG
  · exact hcross true true true hG
  · obtain ⟨m, H, ⟨k, ⟨e1⟩⟩, ⟨e2⟩⟩ := hG
    exact hchain false false halfGraph (fun _ _ _ ↦ by simp)
      (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ Iff.rfl) ⟨k, ⟨e2.trans e1⟩⟩
  · obtain ⟨m, H, ⟨k, ⟨e1⟩⟩, ⟨e2⟩⟩ := hG
    exact hchain true false thresholdChainGraph (fun _ _ _ ↦ by simp)
      (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ Iff.rfl) ⟨k, ⟨e2.trans e1⟩⟩
  · obtain ⟨m, H, ⟨k, ⟨e1⟩⟩, ⟨e2⟩⟩ := hG
    exact hchain true true coHalfGraph (fun _ _ _ ↦ by simp)
      (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ Iff.rfl) ⟨k, ⟨e2.trans e1⟩⟩


end PaperLib.SimpleGraph
