module

public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.ZMod.Basic

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.Group.Unbundled.Int
import Mathlib.Algebra.Order.Ring.Cast
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Polynomial Finite-Sums Negative Cosine Average

This module (in `namespace PaperLib`) establishes a finitary negative-correlation cosine-average
theorem for arbitrary integer polynomials `p : Polynomial ℤ` satisfying `p.eval 0 = 0` and
`1 < p.natDegree`. Given `r ≥ 1`, `D ≥ 1`, and `δ > 0`, there exists a denominator `Q ≥ 1`, a
strictly monotone generator sequence `x : Fin r → ℤ` divisible by `D`, and `2 ^ (2 * r + 1)`
integer numerators `num` with frequency shifts `|num ω / Q| ≤ δ` and at most half mass
(`≤ 2 ^ (2 * r)`) on any single residue, such that the uniform cosine average over `ω` along every
nonempty finite sum `p.eval (∑ i ∈ s, x i)` is at most `-1 / 3`.

All theorems are proved under standard Lean axioms.

## Main results

- `PaperLib.Nat.sum_fin_mul_pow_inj`: uniqueness of finite base-`b` expansions with digits `< b`.
- `PaperLib.ZMod.two_or_add_xor_and_eq_quadratic`, `PaperLib.ZMod.two_quadratic_eq_zero_iff`, and
  `PaperLib.ZMod.two_mul_card_filter_sum_eq_zero`: the `𝔽₂` quadratic cancellation identity and
  exact half-mass parity count.
- `PaperLib.Polynomial.exists_finset_fs_cos_average_le_neg_one_third`: finitary polynomial
  finite-sums negative cosine average bound.
- `PaperLib.Polynomial.exists_finset_fs_cos_average_sq_le_neg_one_third` (concrete quadratic
  specialization for `X ^ 2`), `PaperLib.Polynomial.not_exists_finset_fs_cos_average_linear`, and
  `PaperLib.Polynomial.not_exists_finset_fs_cos_average_const_one`: specialization and sharpness
  checks showing necessity of both `1 < p.natDegree` and `p.eval 0 = 0`.

## References

- R. Zelada, *Failure of Khintchine-type results along the polynomial image of $\mathrm{IP}_0$
  sets*, Discrete Contin. Dyn. Syst. **44** (2024), no. 5, 1475–1494.
-/

public section

namespace PaperLib.Nat

/-- Uniqueness of finite base-`b` expansions whose digits are all strictly less than `b`. -/
theorem sum_fin_mul_pow_inj {r b : ℕ} {c₁ c₂ : Fin r → ℕ}
    (h₁ : ∀ i, c₁ i < b) (h₂ : ∀ i, c₂ i < b)
    (heq : ∑ i : Fin r, c₁ i * b ^ (i : ℕ) = ∑ i : Fin r, c₂ i * b ^ (i : ℕ)) :
    c₁ = c₂ := by
  induction r with
  | zero => exact Subsingleton.elim _ _
  | succ r ih =>
    have hb : 0 < b := Nat.lt_of_le_of_lt (Nat.zero_le _) (h₁ 0)
    have hsplit (c : Fin (r + 1) → ℕ) :
        ∑ i : Fin (r + 1), c i * b ^ (i : ℕ) =
          c 0 + b * ∑ i : Fin r, c i.succ * b ^ (i : ℕ) := by
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ']
      rw [Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hsplit c₁, hsplit c₂] at heq
    have hmod := congrArg (· % b) heq
    simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (h₁ 0),
      Nat.mod_eq_of_lt (h₂ 0)] at hmod
    have hmul : b * ∑ i : Fin r, c₁ i.succ * b ^ (i : ℕ) =
        b * ∑ i : Fin r, c₂ i.succ * b ^ (i : ℕ) := by omega
    have htail : (fun i : Fin r ↦ c₁ i.succ) = fun i : Fin r ↦ c₂ i.succ :=
      ih (fun i ↦ h₁ i.succ) (fun i ↦ h₂ i.succ) (Nat.mul_left_cancel hb hmul)
    exact funext fun i ↦ Fin.cases hmod (fun j ↦ congrFun htail j) i

end PaperLib.Nat

namespace PaperLib.ZMod

private lemma bool_or_toInt_zmod2 (x y : Bool) :
    (((x || y).toNat : ℤ) : ZMod 2) =
      ((x.toNat : ℤ) : ZMod 2) + ((y.toNat : ℤ) : ZMod 2) +
        ((x.toNat : ℤ) : ZMod 2) * ((y.toNat : ℤ) : ZMod 2) := by
  cases x <;> cases y <;> decide

private lemma bool_xor_and_toInt_zmod2 (x y z w : Bool) :
    (((xor (x && y) (z && w)).toNat : ℤ) : ZMod 2) =
      ((x.toNat : ℤ) : ZMod 2) * ((y.toNat : ℤ) : ZMod 2) +
        ((z.toNat : ℤ) : ZMod 2) * ((w.toNat : ℤ) : ZMod 2) := by
  cases x <;> cases y <;> cases z <;> cases w <;> decide

/-- Over `ZMod 2`, the sum of indicator-`OR` diagonal terms and indicator-`XOR`-`AND` upper
triangular pairs reduces to `u + v + u * v` in `u = ∑ i ∈ s, a i` and `v = ∑ i ∈ s, b i`. -/
theorem two_or_add_xor_and_eq_quadratic {ι : Type*} [LinearOrder ι]
    (s : Finset ι) (a b : ι → Bool) :
    (((∑ i ∈ s, ((a i || b i).toNat : ℤ)) +
      ∑ i ∈ s, ∑ j ∈ s.filter (i < ·),
        ((xor (a i && b j) (a j && b i)).toNat : ℤ) : ℤ) : ZMod 2) =
      (∑ i ∈ s, ((a i).toNat : ZMod 2)) +
        (∑ i ∈ s, ((b i).toNat : ZMod 2)) +
        (∑ i ∈ s, ((a i).toNat : ZMod 2)) *
          (∑ i ∈ s, ((b i).toNat : ZMod 2)) := by
  let A : ι → ZMod 2 := fun i ↦ ((a i).toNat : ZMod 2)
  let B : ι → ZMod 2 := fun i ↦ ((b i).toNat : ZMod 2)
  have hsplit : (∑ i ∈ s, A i) * (∑ j ∈ s, B j) =
      (∑ i ∈ s, A i * B i) +
        ∑ i ∈ s, ∑ j ∈ s.filter (i < ·), (A i * B j + A j * B i) := by
    have hdiag_ab : (∑ i ∈ s, A i) * (∑ j ∈ s, B j) = ∑ i ∈ s, ∑ j ∈ s, A i * B j := by
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ ↦ Finset.mul_sum _ _ _
    have htri : ∑ i ∈ s, ∑ j ∈ s, A i * B j =
        (∑ i ∈ s, A i * B i) + (∑ i ∈ s, ∑ j ∈ s.filter (i < ·), A i * B j) +
          ∑ i ∈ s, ∑ j ∈ s.filter (· < i), A i * B j := by
      simp_rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have h1 : s = insert i (s.erase i) := (Finset.insert_erase hi).symm
      have h2 : s.erase i = s.filter (i < ·) ∪ s.filter (· < i) := by
        ext j; simp only [Finset.mem_erase, Finset.mem_union, Finset.mem_filter]
        exact ⟨fun ⟨hn, hm⟩ ↦ (lt_or_gt_of_ne hn.symm).imp (⟨hm, ·⟩) (⟨hm, ·⟩),
          fun h ↦ h.elim (fun ⟨hm, hl⟩ ↦ ⟨hl.ne', hm⟩) (fun ⟨hm, hg⟩ ↦ ⟨hg.ne, hm⟩)⟩
      have hdisj : Disjoint (s.filter (i < ·)) (s.filter (· < i)) :=
        Finset.disjoint_left.mpr fun j h₁ h₂ ↦
          lt_asymm (Finset.mem_filter.mp h₁).2 (Finset.mem_filter.mp h₂).2
      conv_lhs => rw [h1, Finset.sum_insert (Finset.notMem_erase i s), h2, Finset.sum_union hdisj]
      ring
    have hswap : ∑ i ∈ s, ∑ j ∈ s.filter (· < i), A i * B j =
        ∑ i ∈ s, ∑ j ∈ s.filter (i < ·), A j * B i := by
      simp_rw [Finset.sum_filter]; rw [Finset.sum_comm]
    rw [hdiag_ab, htri, hswap]; simp_rw [Finset.sum_add_distrib]; ring
  push_cast
  have h1 : ∀ i ∈ s, (((a i || b i).toNat : ZMod 2)) = A i + B i + A i * B i := fun i _ ↦ by
    simpa [A, B] using bool_or_toInt_zmod2 (a i) (b i)
  have h2 : ∀ i ∈ s, ∀ j ∈ s.filter (i < ·),
      (((xor (a i && b j) (a j && b i)).toNat : ZMod 2)) = A i * B j + A j * B i :=
    fun i _ j _ ↦ by simpa [A, B] using bool_xor_and_toInt_zmod2 (a i) (b j) (a j) (b i)
  rw [Finset.sum_congr rfl h1, Finset.sum_congr rfl fun i hi ↦ Finset.sum_congr rfl (h2 i hi),
    hsplit]
  simp only [Finset.sum_add_distrib]
  ring

private lemma zmod2_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by
  have hx : x.val < 2 := ZMod.val_lt x
  rcases (by omega : x.val = 0 ∨ x.val = 1) with h | h <;>
    rw [← ZMod.natCast_zmod_val x, h] <;> simp

/-- In `ZMod 2`, `u + v + u * v = 0` holds if and only if both `u = 0` and `v = 0`. -/
theorem two_quadratic_eq_zero_iff (u v : ZMod 2) :
    u + v + u * v = 0 ↔ u = 0 ∧ v = 0 := by
  rcases zmod2_eq_zero_or_one u with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one v with rfl | rfl <;>
    decide

/-- Exactly half of the boolean vectors `a : Fin r → Bool` have even parity over any nonempty
subset `s : Finset (Fin r)`. -/
theorem two_mul_card_filter_sum_eq_zero {r : ℕ} {s : Finset (Fin r)} (hs : s.Nonempty) :
    2 * (Finset.univ.filter fun a : Fin r → Bool ↦
      (∑ i ∈ s, ((a i).toNat : ZMod 2)) = 0).card = 2 ^ r := by
  rcases hs with ⟨i₀, hi₀⟩
  let flip : (Fin r → Bool) → (Fin r → Bool) := fun a i ↦ if i = i₀ then !a i else a i
  have hflip_sum (a : Fin r → Bool) :
      (∑ i ∈ s, ((flip a i).toNat : ZMod 2)) = (∑ i ∈ s, ((a i).toNat : ZMod 2)) + 1 := by
    rw [← Finset.insert_erase hi₀, Finset.sum_insert (Finset.notMem_erase i₀ s),
      Finset.sum_insert (Finset.notMem_erase i₀ s)]
    have hrest : ∑ i ∈ s.erase i₀, ((flip a i).toNat : ZMod 2) =
        ∑ i ∈ s.erase i₀, ((a i).toNat : ZMod 2) :=
      Finset.sum_congr rfl fun i hi ↦ by simp [flip, (Finset.mem_erase.mp hi).1]
    have h0 : (((!a i₀).toNat : ZMod 2)) = ((a i₀).toNat : ZMod 2) + 1 := by
      cases a i₀ <;> decide
    simp only [flip, ↓reduceIte]; rw [hrest, h0]; ring
  let S0 := Finset.univ.filter fun a : Fin r → Bool ↦ (∑ i ∈ s, ((a i).toNat : ZMod 2)) = 0
  let S1 := Finset.univ.filter fun a : Fin r → Bool ↦ (∑ i ∈ s, ((a i).toNat : ZMod 2)) = 1
  have hcard_eq : S0.card = S1.card := by
    refine Finset.card_bij (fun a _ ↦ flip a) ?_ ?_ ?_
    · intro a ha; simp only [S0, S1, Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
      rw [hflip_sum, ha, zero_add]
    · intro a₁ _ a₂ _ h; funext i; have hi := congrFun h i
      by_cases h' : i = i₀
      · subst h'; simp only [flip, ↓reduceIte] at hi; revert hi; cases a₁ i <;> cases a₂ i <;> simp
      · simp only [flip, h', ↓reduceIte] at hi; exact hi
    · intro b hb
      refine ⟨flip b, ?_, funext fun i ↦ by by_cases h' : i = i₀ <;> simp [flip, h']⟩
      simp only [S0, S1, Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
      rw [hflip_sum, hb]; decide
  have hunion : S0 ∪ S1 = Finset.univ := by
    ext a; simp only [S0, S1, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      iff_true]
    exact zmod2_eq_zero_or_one _
  have hdisj : Disjoint S0 S1 := Finset.disjoint_left.mpr fun a ha₀ ha₁ ↦ by
    simp only [S0, S1,
      Finset.mem_filter] at ha₀ ha₁; rw [ha₀.2] at ha₁; exact absurd ha₁.2 (by decide)
  have htot : S0.card + S1.card = 2 ^ r := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fun,
      Fintype.card_bool, Fintype.card_fin]
  dsimp only [S0] at hcard_eq htot
  omega

end PaperLib.ZMod

end

section Helpers

private def eExp {r : ℕ} (d : ℕ) : Fin r ⊕ (Fin r × Fin r) → ℕ
  | Sum.inl i => d * (d + 1) ^ (i : ℕ)
  | Sum.inr (i, j) => if i < j then (d + 1) ^ (i : ℕ) + (d - 1) * (d + 1) ^ (j : ℕ) else 1

private def eFun {m r : ℕ} (d : ℕ) (φ : Fin m → Fin r) : ℕ :=
  ∑ k : Fin m, (d + 1) ^ (φ k : ℕ)

private def coeffZero {r : ℕ} (d : ℕ) (a b : Fin r → Bool) : Fin r ⊕ (Fin r × Fin r) → ℤ
  | Sum.inl i => if a i || b i then (d : ℤ) else 0
  | Sum.inr (i, j) => if i < j then ((xor (a i && b j) (a j && b i)).toNat : ℤ) else 0

private def numZero {r : ℕ} (d B Emax : ℕ) (a b : Fin r → Bool) : ℤ :=
  ∑ u : Fin r ⊕ (Fin r × Fin r), coeffZero d a b u * (B : ℤ) ^ (2 * (Emax - eExp d u))

private lemma eExp_pos {r d : ℕ} (hd : 1 < d) (u : Fin r ⊕ (Fin r × Fin r)) : 1 ≤ eExp d u := by
  rcases u with i | ⟨i, j⟩
  · exact Nat.mul_pos (by omega) (Nat.one_le_pow _ _ (by omega))
  · by_cases hij : i < j
    · have h1 : 1 ≤ (d + 1) ^ (i : ℕ) := Nat.one_le_pow _ _ (by omega)
      simp only [eExp, hij, ↓reduceIte]; omega
    · simp [eExp, hij]

private lemma eExp_le {r d : ℕ} (hr : 1 ≤ r) (hd : 1 < d) (u : Fin r ⊕ (Fin r × Fin r)) :
    eExp d u ≤ d * (d + 1) ^ (r - 1) := by
  have hE : 1 ≤ d * (d + 1) ^ (r - 1) := by
    have hpow : 1 ≤ (d + 1) ^ (r - 1) := Nat.one_le_pow _ _ (by omega)
    nlinarith
  rcases u with i | ⟨i, j⟩
  · exact Nat.mul_le_mul_left d (Nat.pow_le_pow_right (by omega) (by omega))
  · by_cases hij : i < j
    · simp only [eExp, hij, ↓reduceIte]
      have hi : (d + 1) ^ (i : ℕ) ≤ (d + 1) ^ (j : ℕ) :=
        Nat.pow_le_pow_right (by omega) hij.le
      have hj : (d + 1) ^ (j : ℕ) ≤ (d + 1) ^ (r - 1) :=
        Nat.pow_le_pow_right (by omega) (by omega)
      have hfac : (d + 1) ^ (j : ℕ) + (d - 1) * (d + 1) ^ (j : ℕ) = d * (d + 1) ^ (j : ℕ) := by
        calc (d + 1) ^ (j : ℕ) + (d - 1) * (d + 1) ^ (j : ℕ)
            = (1 + (d - 1)) * (d + 1) ^ (j : ℕ) := by ring
          _ = d * (d + 1) ^ (j : ℕ) := by congr 1; omega
      exact le_trans (by omega) (le_trans (le_of_eq hfac) (Nat.mul_le_mul_left d hj))
    · simp [eExp, hij, hE]

private lemma coeffZero_nonneg {r d : ℕ} (a b : Fin r → Bool)
    (u : Fin r ⊕ (Fin r × Fin r)) : 0 ≤ coeffZero d a b u := by
  rcases u with i | ⟨i, j⟩ <;> simp only [coeffZero] <;> split_ifs <;> positivity

private lemma numZero_nonneg {r d B Emax : ℕ} (a b : Fin r → Bool) :
    0 ≤ numZero d B Emax a b :=
  Finset.sum_nonneg fun u _ ↦ mul_nonneg (coeffZero_nonneg a b u) (by positivity)

private lemma sum_abs_coeffZero_le {r d : ℕ} (hd : 1 ≤ d) (a b : Fin r → Bool) :
    ∑ u : Fin r ⊕ (Fin r × Fin r), |coeffZero d a b u| ≤ ((r + r ^ 2 + 1) * d : ℤ) := by
  rw [Fintype.sum_sum_type]
  have h1 : ∑ i : Fin r, |coeffZero d a b (Sum.inl i)| ≤ (r * d : ℤ) := by
    calc ∑ i : Fin r, |coeffZero d a b (Sum.inl i)| ≤ ∑ _i : Fin r, (d : ℤ) :=
          Finset.sum_le_sum fun i _ ↦ by simp only [coeffZero]; split_ifs <;> simp
      _ = (r * d : ℤ) := by simp [Finset.sum_const]
  have h2 : ∑ p : Fin r × Fin r, |coeffZero d a b (Sum.inr p)| ≤ (r ^ 2 : ℤ) := by
    calc ∑ p : Fin r × Fin r, |coeffZero d a b (Sum.inr p)| ≤ ∑ _p : Fin r × Fin r, (1 : ℤ) :=
          Finset.sum_le_sum fun ⟨i, j⟩ _ ↦ by
            simp only [coeffZero]; split_ifs
            · cases xor (a i && b j) (a j && b i) <;> simp
            · simp
      _ = (r ^ 2 : ℤ) := by simp [Finset.sum_const, Fintype.card_prod, sq]
  nlinarith [Int.ofNat_le.mpr hd]

private lemma numZero_le {r d B Emax : ℕ} (hd : 1 < d) (hB : 1 ≤ B) (a b : Fin r → Bool) :
    numZero d B Emax a b ≤ ((r + r ^ 2 + 1) * d : ℤ) * (B : ℤ) ^ (2 * (Emax - 1)) := by
  have hpow_le (u : Fin r ⊕ (Fin r × Fin r)) :
      (B : ℤ) ^ (2 * (Emax - eExp d u)) ≤ (B : ℤ) ^ (2 * (Emax - 1)) :=
    pow_le_pow_right₀ (by exact_mod_cast hB)
      (Nat.mul_le_mul_left 2 (Nat.sub_le_sub_left (eExp_pos hd u) Emax))
  calc numZero d B Emax a b
      ≤ ∑ u : Fin r ⊕ (Fin r × Fin r), |coeffZero d a b u| * (B : ℤ) ^ (2 * (Emax - 1)) :=
        Finset.sum_le_sum fun u _ ↦ by
          rw [abs_of_nonneg (coeffZero_nonneg a b u)]
          exact mul_le_mul_of_nonneg_left (hpow_le u) (coeffZero_nonneg a b u)
    _ = (∑ u : Fin r ⊕ (Fin r × Fin r), |coeffZero d a b u|) * (B : ℤ) ^ (2 * (Emax - 1)) :=
        (Finset.sum_mul _ _ _).symm
    _ ≤ ((r + r ^ 2 + 1) * d : ℤ) * (B : ℤ) ^ (2 * (Emax - 1)) := by
        gcongr; exact sum_abs_coeffZero_le (by omega) a b

private lemma numZero_eq_zero_iff {r d B Emax : ℕ} (hd : 1 < d) (hB : 1 ≤ B)
    (a b : Fin r → Bool) :
    numZero d B Emax a b = 0 ↔ a = (fun _ ↦ false) ∧ b = (fun _ ↦ false) := by
  constructor
  · intro h
    have hsum := (Finset.sum_eq_zero_iff_of_nonneg (s := Finset.univ) fun u _ ↦
      mul_nonneg (coeffZero_nonneg a b u) (by positivity :
        0 ≤ (B : ℤ) ^ (2 * (Emax - eExp d u)))).mp h
    have hab : ∀ i : Fin r, a i = false ∧ b i = false := fun i ↦ by
      have hc : coeffZero d a b (Sum.inl i) = 0 :=
        (mul_eq_zero.mp (hsum (Sum.inl i) (Finset.mem_univ _))).resolve_right (by positivity)
      simp only [coeffZero] at hc
      split_ifs at hc with hor
      · exact absurd hc (by positivity)
      · exact Bool.or_eq_false_iff.mp (Bool.eq_false_iff.mpr hor)
    exact ⟨funext fun i ↦ (hab i).1, funext fun i ↦ (hab i).2⟩
  · rintro ⟨rfl, rfl⟩
    exact Finset.sum_eq_zero fun u _ ↦ by rcases u with i | ⟨i, j⟩ <;> simp [coeffZero]

private lemma card_filter_num_le {r d B Emax : ℕ} (hr : 1 ≤ r) (hd : 1 < d) (hB : 1 ≤ B)
    (c : ℤ) :
    (Finset.univ.filter fun ω : Bool × (Fin r → Bool) × (Fin r → Bool) ↦
      (if ω.1 then numZero d B Emax ω.2.1 ω.2.2 else -numZero d B Emax ω.2.1 ω.2.2) = c).card ≤
      2 ^ (2 * r) := by
  let numFn : Bool × (Fin r → Bool) × (Fin r → Bool) → ℤ :=
    fun ω ↦ if ω.1 then numZero d B Emax ω.2.1 ω.2.2 else -numZero d B Emax ω.2.1 ω.2.2
  have hcard_half (η₀ : Bool) :
      (Finset.univ.filter fun ω : Bool × (Fin r → Bool) × (Fin r → Bool) ↦ ω.1 = η₀).card =
        2 ^ (2 * r) := by
    have hbij : (Finset.univ.filter fun ω : Bool × (Fin r → Bool) × (Fin r → Bool) ↦
        ω.1 = η₀).card = (Finset.univ : Finset ((Fin r → Bool) × (Fin r → Bool))).card :=
      Finset.card_bij (fun ω _ ↦ ω.2) (fun _ _ ↦ Finset.mem_univ _)
        (fun _ h₁ _ h₂ heq ↦ Prod.ext
          ((Finset.mem_filter.mp h₁).2.trans (Finset.mem_filter.mp h₂).2.symm) heq)
        (fun ab _ ↦ ⟨(η₀, ab), by simp, rfl⟩)
    rw [hbij, Finset.card_univ, Fintype.card_prod, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin]; ring
  rcases lt_trichotomy c 0 with hc_neg | rfl | hc_pos
  · refine (Finset.card_le_card fun ω hω ↦ ?_).trans_eq (hcard_half false)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hω ⊢
    by_contra hη; simp only [Bool.eq_true_of_not_eq_false hη, ↓reduceIte] at hω
    linarith [numZero_nonneg (d := d) (B := B) (Emax := Emax) ω.2.1 ω.2.2]
  · have hsub : Finset.univ.filter (fun ω ↦ numFn ω = 0) ⊆
        Finset.univ.filter (fun ω : Bool × (Fin r → Bool) × (Fin r → Bool) ↦
          ω.2 = (fun _ ↦ false, fun _ ↦ false)) := fun ω hω ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hω ⊢
      have h0 : numZero d B Emax ω.2.1 ω.2.2 = 0 := by
        cases hη : ω.1
        · simp only [numFn, hη, Bool.false_eq_true, ↓reduceIte, neg_eq_zero] at hω; exact hω
        · simp only [numFn, hη, ↓reduceIte] at hω; exact hω
      rw [numZero_eq_zero_iff hd hB] at h0; exact Prod.ext h0.1 h0.2
    have hcard_zero : (Finset.univ.filter fun ω : Bool × (Fin r → Bool) × (Fin r → Bool) ↦
        ω.2 = (fun _ ↦ false, fun _ ↦ false)).card = 2 := by
      rw [show (Finset.univ.filter fun ω : Bool × (Fin r → Bool) × (Fin r → Bool) ↦
          ω.2 = (fun _ ↦ false, fun _ ↦ false)).card = (Finset.univ : Finset Bool).card from
        Finset.card_bij (fun ω _ ↦ ω.1) (fun _ _ ↦ Finset.mem_univ _)
          (fun _ h₁ _ h₂ heq ↦ Prod.ext heq
            ((Finset.mem_filter.mp h₁).2.trans (Finset.mem_filter.mp h₂).2.symm))
          (fun η _ ↦ ⟨(η, fun _ ↦ false, fun _ ↦ false), by simp, rfl⟩)]
      simp
    have h2_le : 2 ≤ 2 ^ (2 * r) := by
      simpa using Nat.pow_le_pow_right (by omega : 0 < 2) (by omega : 1 ≤ 2 * r)
    exact (Finset.card_le_card hsub).trans (hcard_zero ▸ h2_le)
  · refine (Finset.card_le_card fun ω hω ↦ ?_).trans_eq (hcard_half true)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hω ⊢
    by_contra hη; simp [Bool.eq_false_of_not_eq_true hη] at hω
    linarith [numZero_nonneg (d := d) (B := B) (Emax := Emax) ω.2.1 ω.2.2]

private def digitCount {m r : ℕ} (φ : Fin m → Fin r) (u : Fin r) : ℕ :=
  (Finset.univ.filter fun k : Fin m ↦ φ k = u).card

private lemma sum_digitCount {m r : ℕ} (φ : Fin m → Fin r) :
    ∑ u : Fin r, digitCount φ u = m := by
  unfold digitCount
  rw [← Finset.card_eq_sum_card_fiberwise (f := φ) (s := Finset.univ) (t := Finset.univ)]
  · simp
  · intro _ _; exact Finset.mem_univ _

private lemma digitCount_le {m r : ℕ} (φ : Fin m → Fin r) (u : Fin r) : digitCount φ u ≤ m :=
  (Finset.card_filter_le _ _).trans_eq (Finset.card_fin m)

private lemma eFun_eq_sum_digitCount {m r : ℕ} (d : ℕ) (φ : Fin m → Fin r) :
    eFun d φ = ∑ u : Fin r, digitCount φ u * (d + 1) ^ (u : ℕ) := by
  unfold eFun digitCount
  calc ∑ k : Fin m, (d + 1) ^ (φ k : ℕ)
      = ∑ u : Fin r, ∑ k ∈ Finset.univ.filter (fun k : Fin m ↦ φ k = u),
          (d + 1) ^ (φ k : ℕ) :=
        (Finset.sum_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _) _).symm
    _ = ∑ u : Fin r, (Finset.univ.filter fun k : Fin m ↦ φ k = u).card * (d + 1) ^ (u : ℕ) :=
        Finset.sum_congr rfl fun u _ ↦ by
          rw [← smul_eq_mul, ← Finset.sum_const]
          exact Finset.sum_congr rfl fun k hk ↦ by rw [(Finset.mem_filter.mp hk).2]

private lemma eFun_eq_e₁_deg {m r d : ℕ} (hmd : m ≤ d) (i : Fin r) (φ : Fin m → Fin r)
    (heq : eFun d φ = d * (d + 1) ^ (i : ℕ)) : m = d := by
  have htarget : d * (d + 1) ^ (i : ℕ) =
      ∑ u : Fin r, (if u = i then d else 0) * (d + 1) ^ (u : ℕ) := by simp [Finset.sum_ite_eq']
  rw [eFun_eq_sum_digitCount, htarget] at heq
  have hc := PaperLib.Nat.sum_fin_mul_pow_inj
    (fun u ↦ Nat.lt_succ_of_le ((digitCount_le φ u).trans hmd))
    (fun u ↦ by split_ifs <;> omega) heq
  rw [← sum_digitCount φ, hc]; simp

private lemma eFun_eq_e₁_iff_fun {r d : ℕ} (i : Fin r) (φ : Fin d → Fin r) :
    eFun d φ = d * (d + 1) ^ (i : ℕ) ↔ φ = fun _ ↦ i := by
  constructor
  · intro heq
    have htarget : d * (d + 1) ^ (i : ℕ) =
        ∑ u : Fin r, (if u = i then d else 0) * (d + 1) ^ (u : ℕ) := by simp [Finset.sum_ite_eq']
    rw [eFun_eq_sum_digitCount, htarget] at heq
    have hc := PaperLib.Nat.sum_fin_mul_pow_inj (fun u ↦ Nat.lt_succ_of_le (digitCount_le φ u))
      (fun u ↦ by split_ifs <;> omega) heq
    have hcard : (Finset.univ.filter fun k : Fin d ↦ φ k = i).card =
        (Finset.univ : Finset (Fin d)).card := by simpa [digitCount] using congrFun hc i
    have hfilt := Finset.filter_eq_self.mp (Finset.eq_of_subset_of_card_le
      (Finset.filter_subset _ _) (le_of_eq hcard.symm))
    exact funext fun k ↦ hfilt k (Finset.mem_univ k)
  · rintro rfl; simp [eFun, Finset.sum_const]

private lemma e₂_eq_sum_digits {r d : ℕ} {i j : Fin r} (hij : i < j) :
    (d + 1) ^ (i : ℕ) + (d - 1) * (d + 1) ^ (j : ℕ) =
      ∑ u : Fin r, (if u = i then 1 else if u = j then d - 1 else 0) * (d + 1) ^ (u : ℕ) := by
  have h1 (u : Fin r) : (if u = i then 1 else if u = j then d - 1 else 0) * (d + 1) ^ (u : ℕ) =
      (if u = i then (d + 1) ^ (u : ℕ) else 0) +
        (if u = j then (d - 1) * (d + 1) ^ (u : ℕ) else 0) := by
    by_cases hui : u = i
    · subst hui; simp [hij.ne]
    · by_cases huj : u = j
      · subst huj; simp [hij.ne.symm]
      · simp [hui, huj]
  simp_rw [h1, Finset.sum_add_distrib, Finset.sum_ite_eq']; simp

private lemma eFun_eq_e₂_deg {m r d : ℕ} (hd : 1 < d) (hmd : m ≤ d) {i j : Fin r}
    (hij : i < j) (φ : Fin m → Fin r)
    (heq : eFun d φ = (d + 1) ^ (i : ℕ) + (d - 1) * (d + 1) ^ (j : ℕ)) : m = d := by
  rw [eFun_eq_sum_digitCount, e₂_eq_sum_digits hij] at heq
  have hc := PaperLib.Nat.sum_fin_mul_pow_inj
    (fun u ↦ Nat.lt_succ_of_le ((digitCount_le φ u).trans hmd))
    (fun u ↦ by split_ifs <;> omega) heq
  rw [← sum_digitCount φ, hc]
  have h1 (u : Fin r) : (if u = i then 1 else if u = j then d - 1 else 0) =
      (if u = i then 1 else 0) + (if u = j then d - 1 else 0) := by
    by_cases hui : u = i
    · subst hui; simp [hij.ne]
    · by_cases huj : u = j <;> simp [hui, hij.ne.symm, huj]
  simp_rw [h1, Finset.sum_add_distrib, Finset.sum_ite_eq']
  simp only [Finset.mem_univ, ↓reduceIte]; omega

private lemma eFun_eq_e₂_iff_exists {r d : ℕ} (hd : 1 < d) {i j : Fin r} (hij : i < j)
    (φ : Fin d → Fin r) :
    eFun d φ = (d + 1) ^ (i : ℕ) + (d - 1) * (d + 1) ^ (j : ℕ) ↔
      ∃ k₀ : Fin d, φ = fun k ↦ if k = k₀ then i else j := by
  constructor
  · intro heq
    rw [eFun_eq_sum_digitCount, e₂_eq_sum_digits hij] at heq
    have hc := PaperLib.Nat.sum_fin_mul_pow_inj (fun u ↦ Nat.lt_succ_of_le (digitCount_le φ u))
      (fun u ↦ by split_ifs <;> omega) heq
    have hcard_i : (Finset.univ.filter fun k : Fin d ↦ φ k = i).card = 1 := by
      simpa [digitCount] using congrFun hc i
    rcases Finset.card_eq_one.mp hcard_i with ⟨k₀, hk₀⟩
    refine ⟨k₀, funext fun k ↦ ?_⟩
    by_cases hkk₀ : k = k₀
    · subst hkk₀
      have hmem : k ∈ Finset.univ.filter (fun k : Fin d ↦ φ k = i) := by rw [hk₀]; simp
      simp [(Finset.mem_filter.mp hmem).2]
    · have hk_not_i : φ k ≠ i := fun hfi ↦ hkk₀ <| by
        have hmem : k ∈ Finset.univ.filter (fun k : Fin d ↦ φ k = i) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ k, hfi⟩
        rw [hk₀, Finset.mem_singleton] at hmem; exact hmem
      have hpos : 0 < digitCount φ (φ k) :=
        Finset.card_pos.mpr ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, rfl⟩⟩
      rw [congrFun hc (φ k)] at hpos
      by_cases hkj : φ k = j
      · simp [hkk₀, hkj]
      · exfalso; simp [hk_not_i, hkj] at hpos
  · rintro ⟨k₀, rfl⟩
    unfold eFun
    have hval (k : Fin d) : (d + 1) ^ (((if k = k₀ then i else j) : Fin r) : ℕ) =
        if k = k₀ then (d + 1) ^ (i : ℕ) else (d + 1) ^ (j : ℕ) := by split_ifs <;> rfl
    simp_rw [hval]
    rw [← Finset.insert_erase (Finset.mem_univ k₀),
      Finset.sum_insert (Finset.notMem_erase k₀ Finset.univ)]
    have hrest : ∑ k ∈ Finset.univ.erase k₀,
        (if k = k₀ then (d + 1) ^ (i : ℕ) else (d + 1) ^ (j : ℕ)) =
        (d - 1) * (d + 1) ^ (j : ℕ) := by
      calc ∑ k ∈ Finset.univ.erase k₀,
            (if k = k₀ then (d + 1) ^ (i : ℕ) else (d + 1) ^ (j : ℕ))
          = ∑ _k ∈ Finset.univ.erase k₀, (d + 1) ^ (j : ℕ) :=
            Finset.sum_congr rfl fun k hk ↦ by simp [(Finset.mem_erase.mp hk).1]
        _ = (d - 1) * (d + 1) ^ (j : ℕ) := by
            rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ k₀),
              Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    simp [hrest]

private lemma eval_sub_eq_sum {p : Polynomial ℤ} (hp0 : p.eval 0 = 0) {r d D B : ℕ}
    (hd : d = p.natDegree) (s : Finset (Fin r)) :
    p.eval (∑ i ∈ s, (D : ℤ) * (B : ℤ) ^ (2 * (d + 1) ^ (i : ℕ))) =
      ∑ m ∈ Finset.Icc 1 d, ∑ φ : Fin m → Fin r,
        p.coeff m * (∏ k : Fin m, (if φ k ∈ s then (1 : ℤ) else 0)) *
          (D : ℤ) ^ m * (B : ℤ) ^ (2 * eFun d φ) := by
  let x : Fin r → ℤ := fun i ↦ (D : ℤ) * (B : ℤ) ^ (2 * (d + 1) ^ (i : ℕ))
  let z : Fin r → ℤ := fun i ↦ if i ∈ s then 1 else 0
  have hx_sum : ∑ i ∈ s, x i = ∑ i : Fin r, z i * x i := by
    simp_rw [z, ite_mul, one_mul, zero_mul, Finset.sum_ite_mem, Finset.univ_inter]
  rw [Polynomial.eval_eq_sum_range, ← hd, Finset.sum_range_succ']
  have hc0 : p.coeff 0 = 0 := by rw [Polynomial.coeff_zero_eq_eval_zero, hp0]
  simp only [hc0, pow_zero, mul_one, add_zero]
  have hIcc : Finset.Icc 1 d = (Finset.range d).image (· + 1) := by
    ext m; simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
    exact ⟨fun hm ↦ ⟨m - 1,
        Nat.sub_lt_left_of_lt_add hm.1 (Nat.add_comm d 1 ▸ Nat.lt_succ_of_le hm.2),
        Nat.sub_add_cancel hm.1⟩,
      fun ⟨k, hk, h⟩ ↦ ⟨h ▸ Nat.le_add_left 1 k, h ▸ Nat.succ_le_of_lt hk⟩⟩
  rw [hIcc, Finset.sum_image (fun _ _ _ _ h ↦ Nat.succ_injective h)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [hx_sum, Fintype.sum_pow, Finset.mul_sum]
  refine Finset.sum_congr rfl fun φ _ ↦ ?_
  have hpow : (∏ j : Fin (k + 1), (B : ℤ) ^ (2 * (d + 1) ^ (φ j : ℕ))) =
      (B : ℤ) ^ (2 * eFun d φ) := by
    rw [Finset.prod_pow_eq_pow_sum]; congr 1; unfold eFun; rw [Finset.mul_sum]
  simp only [x, z, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin, hpow,
    Nat.succ_eq_add_one]
  ring

private lemma real_cos_two_pi_mul_shift_le {M : ℤ} {err : ℝ} (herr : |err| ≤ 1 / 100)
    (hodd : Bool) :
    Real.cos (2 * Real.pi * ((M : ℝ) + (if hodd then (1 / 2 : ℝ) else 0) + err)) ≤
      if hodd then -(9 / 10 : ℝ) else 1 := by
  by_cases h : hodd
  · subst h; simp only [↓reduceIte]
    have harg : 2 * Real.pi * ((M : ℝ) + 1 / 2 + err) =
        (2 * Real.pi * err + Real.pi) + (M : ℤ) * (2 * Real.pi) := by ring
    rw [harg, Real.cos_add_int_mul_two_pi, Real.cos_add_pi]
    have hlip := Real.abs_cos_sub_cos_le (2 * Real.pi * err) 0
    simp only [Real.cos_zero, sub_zero] at hlip
    have hpi : |2 * Real.pi * err| ≤ 8 / 100 := by
      rw [abs_mul, abs_mul, abs_of_pos (by positivity), abs_of_pos Real.pi_pos]
      nlinarith [Real.pi_lt_four, Real.pi_pos, abs_nonneg err]
    linarith [(abs_le.mp (hlip.trans hpi)).1]
  · simp only [h, Bool.false_eq_true, ↓reduceIte]; exact Real.cos_le_one _

private lemma real_sum_sq_cos_sin_nonneg {n : ℕ} (y : Fin n → ℝ) :
    0 ≤ (n : ℝ) + 2 * ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (i < ·),
      Real.cos (y j - y i) := by
  have hsq : 0 ≤ (∑ i : Fin n, Real.cos (y i)) ^ 2 + (∑ i : Fin n, Real.sin (y i)) ^ 2 := by
    positivity
  have hexp : (∑ i : Fin n, Real.cos (y i)) ^ 2 + (∑ i : Fin n, Real.sin (y i)) ^ 2 =
      ∑ i : Fin n, ∑ j : Fin n, Real.cos (y j - y i) := by
    simp only [sq, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by rw [Real.cos_sub]
  have hrow (i : Fin n) : (∑ j : Fin n, Real.cos (y j - y i)) =
      1 + ∑ j ∈ Finset.univ.filter (i < ·), Real.cos (y j - y i) +
        ∑ j ∈ Finset.univ.filter (· < i), Real.cos (y j - y i) := by
    have h1 : (Finset.univ : Finset (Fin n)) = insert i (Finset.univ.erase i) :=
      (Finset.insert_erase (Finset.mem_univ i)).symm
    have h2 : Finset.univ.erase i =
        Finset.univ.filter (i < ·) ∪ Finset.univ.filter (· < i) := by
      ext j; simp only [Finset.mem_erase, Finset.mem_univ, ne_eq, and_true, Finset.mem_union,
        Finset.mem_filter, true_and]
      exact ne_iff_lt_or_gt.trans or_comm
    have hdisj : Disjoint (Finset.univ.filter (i < ·)) (Finset.univ.filter (· < i)) :=
      Finset.disjoint_left.mpr fun j h₁ h₂ ↦
        lt_asymm (Finset.mem_filter.mp h₁).2 (Finset.mem_filter.mp h₂).2
    conv_lhs => rw [h1, Finset.sum_insert (Finset.notMem_erase i Finset.univ),
      sub_self, Real.cos_zero, h2, Finset.sum_union hdisj]
    ring
  have hswap : (∑ i : Fin n, ∑ j ∈ Finset.univ.filter (· < i), Real.cos (y j - y i)) =
      ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (i < ·), Real.cos (y j - y i) := by
    simp_rw [Finset.sum_filter]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs
    · rw [← Real.cos_neg (y i - y j), neg_sub]
    · rfl
  have hsplit : ∑ i : Fin n, ∑ j : Fin n, Real.cos (y j - y i) =
      (n : ℝ) + 2 * ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (i < ·), Real.cos (y j - y i) := by
    calc ∑ i : Fin n, ∑ j : Fin n, Real.cos (y j - y i)
        = ∑ i : Fin n, (1 + ∑ j ∈ Finset.univ.filter (i < ·), Real.cos (y j - y i) +
            ∑ j ∈ Finset.univ.filter (· < i), Real.cos (y j - y i)) :=
          Finset.sum_congr rfl fun i _ ↦ hrow i
      _ = (n : ℝ) + ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (i < ·), Real.cos (y j - y i) +
            ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (· < i), Real.cos (y j - y i) := by
          simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul, mul_one]
      _ = (n : ℝ) + 2 * ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (i < ·), Real.cos (y j - y i) := by
          rw [hswap]; ring
  linarith [hsq, hexp, hsplit]

private lemma term_split_eq {a b c termInt : ℝ} {e_u e_φ Emax K R₀ B Q : ℕ}
    (hu_le : e_u ≤ Emax) (hK_ne : (K : ℝ) ≠ 0) (hB_ne : (B : ℝ) ≠ 0)
    (hB_eq : B = K * R₀) (hQ_eq : Q = K * B ^ (2 * Emax))
    (hterm : termInt = a * b * c) :
    (a * b * (B : ℝ) ^ (2 * e_φ)) * ((c * (B : ℝ) ^ (2 * (Emax - e_u))) / (Q : ℝ)) =
      (if e_u < e_φ then termInt * (R₀ : ℝ) * (B : ℝ) ^ (2 * (e_φ - e_u) - 1) else 0) +
      (if e_φ = e_u then termInt / (K : ℝ) else 0) +
      (if e_φ < e_u then termInt / ((K : ℝ) * (B : ℝ) ^ (2 * (e_u - e_φ))) else 0) := by
  have hQ_cast : (Q : ℝ) = (K : ℝ) * (B : ℝ) ^ (2 * Emax) := by rw [hQ_eq]; push_cast; rfl
  have hB_cast : (B : ℝ) = (K : ℝ) * (R₀ : ℝ) := by rw [hB_eq]; push_cast; rfl
  have hB2_ne : (B : ℝ) ^ (2 * Emax) ≠ 0 := pow_ne_zero _ hB_ne
  rcases lt_trichotomy e_u e_φ with hlt | heq' | hgt
  · have h1 : ¬ e_φ = e_u := hlt.ne'
    have h2 : ¬ e_φ < e_u := not_lt.mpr hlt.le
    simp only [hlt, ↓reduceIte, h1, h2, add_zero]
    have hexp : 2 * e_φ + 2 * (Emax - e_u) = 2 * Emax + 1 + (2 * (e_φ - e_u) - 1) := by omega
    rw [hQ_cast, show (a * b * (B : ℝ) ^ (2 * e_φ)) * ((c * (B : ℝ) ^ (2 * (Emax - e_u))) /
        ((K : ℝ) * (B : ℝ) ^ (2 * Emax))) = termInt * ((B : ℝ) ^ (2 * e_φ + 2 * (Emax - e_u)) /
          ((K : ℝ) * (B : ℝ) ^ (2 * Emax))) by rw [hterm, pow_add]; ring]
    rw [hexp, pow_add, pow_add, pow_one,
      show (B : ℝ) ^ (2 * Emax) * (B : ℝ) * (B : ℝ) ^ (2 * (e_φ - e_u) - 1) /
        ((K : ℝ) * (B : ℝ) ^ (2 * Emax)) = (B : ℝ) * (B : ℝ) ^ (2 * (e_φ - e_u) - 1) / (K : ℝ) by
        rw [div_eq_div_iff (mul_ne_zero hK_ne hB2_ne) hK_ne]; ring]
    rw [show termInt * ((B : ℝ) * (B : ℝ) ^ (2 * (e_φ - e_u) - 1) / (K : ℝ)) =
        termInt * (R₀ : ℝ) * (B : ℝ) ^ (2 * (e_φ - e_u) - 1) by
        rw [mul_div_assoc', div_eq_iff hK_ne, hB_cast]; ring]
  · subst heq'
    simp only [lt_self_iff_false, ↓reduceIte, zero_add, add_zero]
    have hexp : 2 * e_u + 2 * (Emax - e_u) = 2 * Emax := by omega
    rw [hQ_cast, show (a * b * (B : ℝ) ^ (2 * e_u)) * ((c * (B : ℝ) ^ (2 * (Emax - e_u))) /
        ((K : ℝ) * (B : ℝ) ^ (2 * Emax))) = termInt * ((B : ℝ) ^ (2 * e_u + 2 * (Emax - e_u)) /
          ((K : ℝ) * (B : ℝ) ^ (2 * Emax))) by rw [hterm, pow_add]; ring]
    rw [hexp]; field_simp [hK_ne, hB2_ne]
  · have h1 : ¬ e_u < e_φ := by omega
    have h2 : ¬ e_φ = e_u := hgt.ne
    simp only [h1, ↓reduceIte, h2, hgt, zero_add]
    have hexp : 2 * e_φ + 2 * (Emax - e_u) + 2 * (e_u - e_φ) = 2 * Emax := by omega
    rw [hQ_cast, show (a * b * (B : ℝ) ^ (2 * e_φ)) * ((c * (B : ℝ) ^ (2 * (Emax - e_u))) /
        ((K : ℝ) * (B : ℝ) ^ (2 * Emax))) =
        termInt * (((B : ℝ) ^ (2 * e_φ) * (B : ℝ) ^ (2 * (Emax - e_u))) /
          ((K : ℝ) * (B : ℝ) ^ (2 * Emax))) by rw [hterm]; ring]
    have hpow_eq : (B : ℝ) ^ (2 * e_φ) * (B : ℝ) ^ (2 * (Emax - e_u)) /
        ((K : ℝ) * (B : ℝ) ^ (2 * Emax)) =
        1 / ((K : ℝ) * (B : ℝ) ^ (2 * (e_u - e_φ))) := by
      rw [div_eq_div_iff (mul_ne_zero hK_ne hB2_ne) (mul_ne_zero hK_ne (pow_ne_zero _ hB_ne)),
        ← pow_add, mul_left_comm _ (K : ℝ), ← pow_add, ← hexp]; ring
    rw [hpow_eq, mul_one_div]

private def termInt (p : Polynomial ℤ) {r : ℕ} (d D : ℕ) (s : Finset (Fin r))
    (a b : Fin r → Bool) (m : ℕ) (φ : Fin m → Fin r) (u : Fin r ⊕ (Fin r × Fin r)) : ℤ :=
  p.coeff m * (∏ k : Fin m, (if φ k ∈ s then (1 : ℤ) else 0)) * (D : ℤ) ^ m * coeffZero d a b u

private def intPart (p : Polynomial ℤ) {r : ℕ} (d D R₀ B : ℕ) (s : Finset (Fin r))
    (a b : Fin r → Bool) : ℤ :=
  ∑ m ∈ Finset.Icc 1 d, ∑ φ : Fin m → Fin r, ∑ u : Fin r ⊕ (Fin r × Fin r),
    if eExp d u < eFun d φ then
      termInt p d D s a b m φ u * (R₀ : ℤ) * (B : ℤ) ^ (2 * (eFun d φ - eExp d u) - 1)
    else 0

private noncomputable def eqSum (p : Polynomial ℤ) {r : ℕ} (d D K : ℕ) (s : Finset (Fin r))
    (a b : Fin r → Bool) : ℝ :=
  ∑ m ∈ Finset.Icc 1 d, ∑ φ : Fin m → Fin r, ∑ u : Fin r ⊕ (Fin r × Fin r),
    if eFun d φ = eExp d u then (termInt p d D s a b m φ u : ℝ) / (K : ℝ) else 0

private noncomputable def errPart (p : Polynomial ℤ) {r : ℕ} (d D K B : ℕ) (s : Finset (Fin r))
    (a b : Fin r → Bool) : ℝ :=
  ∑ m ∈ Finset.Icc 1 d, ∑ φ : Fin m → Fin r, ∑ u : Fin r ⊕ (Fin r × Fin r),
    if eFun d φ < eExp d u then
      (termInt p d D s a b m φ u : ℝ) / ((K : ℝ) * (B : ℝ) ^ (2 * (eExp d u - eFun d φ)))
    else 0

private lemma prod_decomp_eq {p : Polynomial ℤ} (hp0 : p.eval 0 = 0)
    {r d D K R₀ B Emax Q : ℕ} (hr : 1 ≤ r) (hd : d = p.natDegree) (hd_gt : 1 < d)
    (hK_pos : 1 ≤ K) (hR₀_pos : 1 ≤ R₀) (hB_eq : B = K * R₀)
    (hEmax : Emax = d * (d + 1) ^ (r - 1)) (hQ_eq : Q = K * B ^ (2 * Emax))
    (s : Finset (Fin r)) (a b : Fin r → Bool) :
    ((p.eval (∑ i ∈ s, (D : ℤ) * (B : ℤ) ^ (2 * (d + 1) ^ (i : ℕ))) : ℤ) : ℝ) *
      ((numZero d B Emax a b : ℝ) / (Q : ℝ)) =
      (intPart p d D R₀ B s a b : ℝ) + eqSum p d D K s a b + errPart p d D K B s a b := by
  have hB_pos : 1 ≤ B := hB_eq ▸ Nat.mul_pos hK_pos hR₀_pos
  rw [eval_sub_eq_sum hp0 hd s]
  simp only [numZero]; push_cast
  rw [Finset.sum_mul]; simp_rw [← mul_div_assoc]
  have hsum_terms :
      ∑ m ∈ Finset.Icc 1 d, (∑ φ : Fin m → Fin r, (p.coeff m : ℝ) *
        (∏ k : Fin m, (if φ k ∈ s then (1 : ℝ) else 0)) * (D : ℝ) ^ m * (B : ℝ) ^ (2 * eFun d φ)) *
        (∑ u : Fin r ⊕ (Fin r × Fin r),
          (coeffZero d a b u : ℝ) * (B : ℝ) ^ (2 * (Emax - eExp d u))) / (Q : ℝ) =
      ∑ m ∈ Finset.Icc 1 d, ∑ φ : Fin m → Fin r, ∑ u : Fin r ⊕ (Fin r × Fin r),
        ((if eExp d u < eFun d φ then
          ((termInt p d D s a b m φ u * (R₀ : ℤ) *
            (B : ℤ) ^ (2 * (eFun d φ - eExp d u) - 1) : ℤ) : ℝ) else 0) +
        (if eFun d φ = eExp d u then (termInt p d D s a b m φ u : ℝ) / (K : ℝ) else 0) +
        (if eFun d φ < eExp d u then
          (termInt p d D s a b m φ u : ℝ) / ((K : ℝ) * (B : ℝ) ^ (2 * (eExp d u - eFun d φ)))
          else 0)) := by
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Finset.sum_mul, Finset.sum_div]
    refine Finset.sum_congr rfl fun φ _ ↦ ?_
    rw [mul_div_assoc, Finset.sum_div, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    have hu_le : eExp d u ≤ Emax := hEmax ▸ eExp_le hr hd_gt u
    have h := term_split_eq (e_φ := eFun d φ) (Emax := Emax)
      (K := K) (R₀ := R₀) (B := B) (Q := Q) hu_le (by positivity) (by positivity) hB_eq hQ_eq
      (show (termInt p d D s a b m φ u : ℝ) =
        ((p.coeff m : ℝ) * (∏ k : Fin m, (if φ k ∈ s then (1 : ℝ) else 0))) *
        (D : ℝ) ^ m * (coeffZero d a b u : ℝ) by
        simp only [termInt]; push_cast; ring)
    simpa only [mul_assoc, Int.cast_mul, Int.cast_pow, Int.cast_natCast] using h
  rw [hsum_terms]
  simp only [intPart, eqSum, errPart, Finset.sum_add_distrib]
  push_cast; rfl

private lemma eqSum_inl_eq {p : Polynomial ℤ} {r d D K : ℕ} (hd_pos : 1 ≤ d)
    (hD : 1 ≤ D) (c_d_nat : ℕ) (sgn : ℤ)
    (hcd_real : (p.coeff d : ℝ) = (sgn : ℝ) * (c_d_nat : ℝ)) (hc_ne : c_d_nat ≠ 0)
    (hK_real : (K : ℝ) = 2 * (c_d_nat : ℝ) * (d : ℝ) * (D : ℝ) ^ d)
    (s : Finset (Fin r)) (a b : Fin r → Bool) (i : Fin r) :
    (∑ m ∈ Finset.Icc 1 d, ∑ φ : Fin m → Fin r,
      if eFun d φ = eExp d (Sum.inl i) then
        (termInt p d D s a b m φ (Sum.inl i) : ℝ) / (K : ℝ) else 0) =
    ((sgn : ℝ) / 2) * (if i ∈ s then (1 : ℝ) else 0) * ((a i || b i).toNat : ℝ) := by
  have honly_m : ∀ m ∈ Finset.Icc 1 d,
      (∑ φ : Fin m → Fin r, if eFun d φ = eExp d (Sum.inl i) then
        (termInt p d D s a b m φ (Sum.inl i) : ℝ) / (K : ℝ) else 0) =
      if m = d then ∑ φ : Fin m → Fin r, if eFun d φ = eExp d (Sum.inl i) then
        (termInt p d D s a b m φ (Sum.inl i) : ℝ) / (K : ℝ) else 0 else 0 := fun m hm ↦ by
    by_cases hmd : m = d
    · simp [hmd]
    · simp only [hmd, ↓reduceIte]
      exact Finset.sum_eq_zero fun φ _ ↦ by
        split_ifs with heq'
        · exact absurd (eFun_eq_e₁_deg (Finset.mem_Icc.mp hm).2 i φ heq') hmd
        · rfl
  rw [Finset.sum_congr rfl honly_m, Finset.sum_ite_eq']
  simp only [Finset.mem_Icc, hd_pos, le_refl, and_self, ↓reduceIte]
  have hconv : ∀ φ : Fin d → Fin r,
      (if eFun d φ = d * (d + 1) ^ (i : ℕ) then
        (termInt p d D s a b d φ (Sum.inl i) : ℝ) / (K : ℝ) else 0) =
      if φ = fun _ ↦ i then (termInt p d D s a b d φ (Sum.inl i) : ℝ) / (K : ℝ) else 0 :=
    fun φ ↦ by
      split_ifs with h1 h2 h2
      · rfl
      · exact absurd ((eFun_eq_e₁_iff_fun i φ).mp h1) h2
      · exact absurd ((eFun_eq_e₁_iff_fun i φ).mpr h2) h1
      · rfl
  change (∑ φ : Fin d → Fin r, if eFun d φ = d * (d + 1) ^ (i : ℕ) then
      (termInt p d D s a b d φ (Sum.inl i) : ℝ) / (K : ℝ) else 0) = _
  simp only [hconv, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hprod_z : ∏ _k : Fin d, (if i ∈ s then (1 : ℤ) else 0) =
      if i ∈ s then (1 : ℤ) else 0 := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    split_ifs <;> simp [show d ≠ 0 by omega]
  have hc_val : (coeffZero d a b (Sum.inl i) : ℝ) = (d : ℝ) * ((a i || b i).toNat : ℝ) := by
    simp only [coeffZero]; cases a i || b i <;> simp
  simp only [termInt, hprod_z]; push_cast
  rw [hc_val, hK_real, hcd_real]; field_simp

private lemma eqSum_inr_eq {p : Polynomial ℤ} {r d D K : ℕ} (hd_gt : 1 < d)
    (hD : 1 ≤ D) (c_d_nat : ℕ) (sgn : ℤ)
    (hcd_real : (p.coeff d : ℝ) = (sgn : ℝ) * (c_d_nat : ℝ)) (hc_ne : c_d_nat ≠ 0)
    (hK_real : (K : ℝ) = 2 * (c_d_nat : ℝ) * (d : ℝ) * (D : ℝ) ^ d)
    (s : Finset (Fin r)) (a b : Fin r → Bool) (i j : Fin r) :
    (∑ m ∈ Finset.Icc 1 d, ∑ φ : Fin m → Fin r,
      if eFun d φ = eExp d (Sum.inr (i, j)) then
        (termInt p d D s a b m φ (Sum.inr (i, j)) : ℝ) / (K : ℝ) else 0) =
    if i < j then ((sgn : ℝ) / 2) * (if i ∈ s then (1 : ℝ) else 0) *
      (if j ∈ s then (1 : ℝ) else 0) * ((xor (a i && b j) (a j && b i)).toNat : ℝ) else 0 := by
  have hd_pos : 1 ≤ d := by omega
  by_cases hij : i < j
  · simp only [hij, ↓reduceIte]
    have honly_m : ∀ m ∈ Finset.Icc 1 d,
        (∑ φ : Fin m → Fin r, if eFun d φ = eExp d (Sum.inr (i, j)) then
          (termInt p d D s a b m φ (Sum.inr (i, j)) : ℝ) / (K : ℝ) else 0) =
        if m = d then ∑ φ : Fin m → Fin r, if eFun d φ = eExp d (Sum.inr (i, j)) then
          (termInt p d D s a b m φ (Sum.inr (i, j)) : ℝ) / (K : ℝ) else 0 else 0 :=
      fun m hm ↦ by
        by_cases hmd : m = d
        · simp [hmd]
        · simp only [hmd, ↓reduceIte]
          exact Finset.sum_eq_zero fun φ _ ↦ by
            split_ifs with heq'
            · simp only [eExp, hij, ↓reduceIte] at heq'
              exact absurd (eFun_eq_e₂_deg hd_gt (Finset.mem_Icc.mp hm).2 hij φ heq') hmd
            · rfl
    rw [Finset.sum_congr rfl honly_m, Finset.sum_ite_eq']
    simp only [Finset.mem_Icc, hd_pos, le_refl, and_self, ↓reduceIte]
    let fam : Fin d → (Fin d → Fin r) := fun k₀ k ↦ if k = k₀ then i else j
    have hfam_inj : Function.Injective fam := fun k₁ k₂ h ↦ by
      by_contra hne; have hev := congrFun h k₁
      simp only [fam, ↓reduceIte, hne] at hev; exact hij.ne hev
    let famSet : Finset (Fin d → Fin r) := Finset.univ.image fam
    have hmem_famSet (φ : Fin d → Fin r) :
        eFun d φ = (d + 1) ^ (i : ℕ) + (d - 1) * (d + 1) ^ (j : ℕ) ↔ φ ∈ famSet := by
      rw [eFun_eq_e₂_iff_exists hd_gt hij φ]
      simp only [famSet, Finset.mem_image, Finset.mem_univ, true_and]
      exact ⟨fun ⟨k₀, h⟩ ↦ ⟨k₀, h.symm⟩, fun ⟨k₀, h⟩ ↦ ⟨k₀, h.symm⟩⟩
    have hconv : ∑ φ : Fin d → Fin r,
        (if eFun d φ = eExp d (Sum.inr (i, j)) then
          (termInt p d D s a b d φ (Sum.inr (i, j)) : ℝ) / (K : ℝ) else 0) =
        ∑ φ ∈ famSet, (termInt p d D s a b d φ (Sum.inr (i, j)) : ℝ) / (K : ℝ) := by
      have : ∀ φ : Fin d → Fin r,
          (if eFun d φ = eExp d (Sum.inr (i, j)) then
            (termInt p d D s a b d φ (Sum.inr (i, j)) : ℝ) / (K : ℝ) else 0) =
          if φ ∈ famSet then (termInt p d D s a b d φ (Sum.inr (i, j)) : ℝ) / (K : ℝ) else 0 :=
        fun φ ↦ by simp only [eExp, hij, ↓reduceIte, hmem_famSet]
      simp_rw [this, Finset.sum_ite_mem, Finset.univ_inter]
    rw [hconv, Finset.sum_image (fun k₁ _ k₂ _ h ↦ hfam_inj h)]
    have hterm_fam (k₀ : Fin d) :
        (termInt p d D s a b d (fam k₀) (Sum.inr (i, j)) : ℝ) / (K : ℝ) =
          ((p.coeff d : ℝ) * (if i ∈ s then (1 : ℝ) else 0) *
            (if j ∈ s then (1 : ℝ) else 0) * (D : ℝ) ^ d *
            ((xor (a i && b j) (a j && b i)).toNat : ℝ)) / (K : ℝ) := by
      have hprod : ∏ k : Fin d, (if fam k₀ k ∈ s then (1 : ℤ) else 0) =
          (if i ∈ s then (1 : ℤ) else 0) * (if j ∈ s then (1 : ℤ) else 0) := by
        rw [← Finset.insert_erase (Finset.mem_univ k₀),
          Finset.prod_insert (Finset.notMem_erase k₀ Finset.univ)]
        have hrest : ∏ k ∈ Finset.univ.erase k₀, (if fam k₀ k ∈ s then (1 : ℤ) else 0) =
            (if j ∈ s then (1 : ℤ) else 0) ^ (d - 1) := by
          calc ∏ k ∈ Finset.univ.erase k₀, (if fam k₀ k ∈ s then (1 : ℤ) else 0)
              = ∏ _k ∈ Finset.univ.erase k₀, (if j ∈ s then (1 : ℤ) else 0) :=
                Finset.prod_congr rfl fun k hk ↦ by simp [fam, (Finset.mem_erase.mp hk).1]
            _ = (if j ∈ s then (1 : ℤ) else 0) ^ (d - 1) := by
                rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ k₀),
                  Finset.card_univ, Fintype.card_fin]
        have hzj_pow : (if j ∈ s then (1 : ℤ) else 0) ^ (d - 1) =
            if j ∈ s then (1 : ℤ) else 0 := by
          have hd1 : d - 1 ≠ 0 := by omega
          split_ifs <;> simp [hd1]
        simp [fam, hrest, hzj_pow]
      simp only [termInt, hprod, coeffZero, hij, ↓reduceIte]; push_cast; ring
    simp_rw [hterm_fam, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [hK_real, hcd_real]; field_simp
  · simp only [hij, ↓reduceIte]
    exact Finset.sum_eq_zero fun m _ ↦ Finset.sum_eq_zero fun φ _ ↦ by
      split_ifs <;> simp [termInt, coeffZero, hij]

private lemma eqSum_eq_half_intSum {p : Polynomial ℤ} {r d D K : ℕ} (hd_gt : 1 < d)
    (hD : 1 ≤ D) (c_d_nat : ℕ) (sgn : ℤ)
    (hcd_real : (p.coeff d : ℝ) = (sgn : ℝ) * (c_d_nat : ℝ)) (hc_ne : c_d_nat ≠ 0)
    (hK_real : (K : ℝ) = 2 * (c_d_nat : ℝ) * (d : ℝ) * (D : ℝ) ^ d)
    (s : Finset (Fin r)) (a b : Fin r → Bool) :
    eqSum p d D K s a b = ((sgn : ℝ) / 2) *
      (((∑ i ∈ s, ((a i || b i).toNat : ℤ)) +
        ∑ i ∈ s, ∑ j ∈ s.filter (i < ·), ((xor (a i && b j) (a j && b i)).toNat : ℤ) : ℤ) : ℝ) := by
  have hd_pos : 1 ≤ d := by omega
  have hswap : eqSum p d D K s a b = ∑ u : Fin r ⊕ (Fin r × Fin r),
      ∑ m ∈ Finset.Icc 1 d, ∑ φ : Fin m → Fin r,
        if eFun d φ = eExp d u then (termInt p d D s a b m φ u : ℝ) / (K : ℝ) else 0 := by
    dsimp [eqSum]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
  rw [hswap, Fintype.sum_sum_type, Fintype.sum_prod_type]
  have hL : ∑ i : Fin r, ∑ m ∈ Finset.Icc 1 d, ∑ φ : Fin m → Fin r,
      (if eFun d φ = eExp d (Sum.inl i) then
        (termInt p d D s a b m φ (Sum.inl i) : ℝ) / (K : ℝ) else 0) =
      ∑ i : Fin r, ((sgn : ℝ) / 2) * (if i ∈ s then (1 : ℝ) else 0) * ((a i || b i).toNat : ℝ) :=
    Finset.sum_congr rfl fun i _ ↦
      eqSum_inl_eq hd_pos hD c_d_nat sgn hcd_real hc_ne hK_real s a b i
  have hR : ∑ i : Fin r, ∑ j : Fin r, ∑ m ∈ Finset.Icc 1 d, ∑ φ : Fin m → Fin r,
      (if eFun d φ = eExp d (Sum.inr (i, j)) then
        (termInt p d D s a b m φ (Sum.inr (i, j)) : ℝ) / (K : ℝ) else 0) =
      ∑ i : Fin r, ∑ j : Fin r,
        if i < j then ((sgn : ℝ) / 2) * (if i ∈ s then (1 : ℝ) else 0) *
          (if j ∈ s then (1 : ℝ) else 0) * ((xor (a i && b j) (a j && b i)).toNat : ℝ) else 0 :=
    Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
      eqSum_inr_eq hd_gt hD c_d_nat sgn hcd_real hc_ne hK_real s a b i j
  rw [hL, hR]
  have hsum_inl : (∑ i : Fin r,
      ((sgn : ℝ) / 2) * (if i ∈ s then (1 : ℝ) else 0) * ((a i || b i).toNat : ℝ)) =
      ((sgn : ℝ) / 2) * ∑ i ∈ s, ((a i || b i).toNat : ℝ) := by
    simp_rw [mul_assoc, ← Finset.mul_sum]; congr 1
    simp [ite_mul, Finset.sum_ite_mem]
  have hsum_inr : (∑ i : Fin r, ∑ j : Fin r,
      if i < j then ((sgn : ℝ) / 2) * (if i ∈ s then (1 : ℝ) else 0) *
        (if j ∈ s then (1 : ℝ) else 0) * ((xor (a i && b j) (a j && b i)).toNat : ℝ) else 0) =
      ((sgn : ℝ) / 2) * ∑ i ∈ s, ∑ j ∈ s.filter (i < ·),
        ((xor (a i && b j) (a j && b i)).toNat : ℝ) := by
    have h1 (i j : Fin r) :
        (if i < j then ((sgn : ℝ) / 2) * (if i ∈ s then (1 : ℝ) else 0) *
          (if j ∈ s then (1 : ℝ) else 0) *
          ((xor (a i && b j) (a j && b i)).toNat : ℝ) else 0) =
        ((sgn : ℝ) / 2) * ((if i ∈ s then (1 : ℝ) else 0) *
          (if j ∈ s then (1 : ℝ) else 0) *
          (if i < j then ((xor (a i && b j) (a j && b i)).toNat : ℝ) else 0)) := by
      split_ifs <;> ring
    simp_rw [h1, ← Finset.mul_sum]; congr 1
    have h2 (i : Fin r) : (∑ j : Fin r, (if i ∈ s then (1 : ℝ) else 0) *
        (if j ∈ s then (1 : ℝ) else 0) *
        (if i < j then ((xor (a i && b j) (a j && b i)).toNat : ℝ) else 0)) =
        if i ∈ s then ∑ j ∈ s.filter (i < ·),
          ((xor (a i && b j) (a j && b i)).toNat : ℝ) else 0 := by
      by_cases hi : i ∈ s
      · simp only [hi, ↓reduceIte, one_mul, Finset.sum_filter]
        have h_ite (j : Fin r) : (if j ∈ s then (1 : ℝ) else 0) *
            (if i < j then ((xor (a i && b j) (a j && b i)).toNat : ℝ) else 0) =
            if j ∈ s then if i < j then
              ((xor (a i && b j) (a j && b i)).toNat : ℝ) else 0 else 0 := by
          split_ifs <;> simp
        simp only [h_ite, Finset.sum_ite_mem, Finset.univ_inter]
      · simp [hi]
    rw [Finset.sum_congr rfl fun i _ ↦ h2 i, Finset.sum_ite_mem, Finset.univ_inter]
  rw [hsum_inl, hsum_inr]; push_cast; ring

private lemma errPart_abs_le {p : Polynomial ℤ} {r d D K M_bound R₀ B : ℕ}
    (hr : 1 ≤ r) (hd_pos : 1 ≤ d) (hD : 1 ≤ D) (hK_pos : 1 ≤ K) (hB_pos : 1 ≤ B)
    (hB_ge_R₀ : R₀ ≤ B) (hR₀_R₁ : 100 * (r + r ^ 2 + 1) * d * M_bound ≤ R₀)
    (hM_bound : (∑ m ∈ Finset.Icc 1 d, (p.coeff m).natAbs) * r ^ d * D ^ d ≤ M_bound)
    (s : Finset (Fin r)) (a b : Fin r → Bool) :
    |errPart p d D K B s a b| ≤ 1 / 100 := by
  have hterm_abs : ∀ m ∈ Finset.Icc 1 d, ∀ φ : Fin m → Fin r,
      ∀ u : Fin r ⊕ (Fin r × Fin r),
      |(if eFun d φ < eExp d u then
        (termInt p d D s a b m φ u : ℝ) / ((K : ℝ) * (B : ℝ) ^ (2 * (eExp d u - eFun d φ)))
        else 0)| ≤
        ((p.coeff m).natAbs : ℝ) * (D : ℝ) ^ d * |(coeffZero d a b u : ℝ)| /
          ((K : ℝ) * (B : ℝ) ^ 2) := by
    intro m hm φ u; have hmd : m ≤ d := (Finset.mem_Icc.mp hm).2
    by_cases hlt : eFun d φ < eExp d u
    · simp only [hlt, ↓reduceIte, abs_div, abs_of_pos (by positivity :
        (0 : ℝ) < (K : ℝ) * (B : ℝ) ^ (2 * (eExp d u - eFun d φ)))]
      have hpow_ge : (K : ℝ) * (B : ℝ) ^ 2 ≤
          (K : ℝ) * (B : ℝ) ^ (2 * (eExp d u - eFun d φ)) := by
        gcongr
        · exact_mod_cast hB_pos
        · omega
      have hz_le : |∏ k : Fin m, (if φ k ∈ s then (1 : ℝ) else 0)| ≤ 1 := by
        rw [Finset.abs_prod]
        exact Finset.prod_le_one₀ (fun _ _ ↦ abs_nonneg _) fun k _ ↦ by split_ifs <;> simp
      have hD_le : (D : ℝ) ^ m ≤ (D : ℝ) ^ d := by gcongr; exact_mod_cast hD
      have hcoeff_abs : |(p.coeff m : ℝ)| = ((p.coeff m).natAbs : ℝ) := by
        rw [← Int.cast_abs (a := p.coeff m), Int.abs_eq_natAbs, Int.cast_natCast]
      have hnum_le : |(termInt p d D s a b m φ u : ℝ)| ≤
          ((p.coeff m).natAbs : ℝ) * (D : ℝ) ^ d * |(coeffZero d a b u : ℝ)| := by
        simp only [termInt]; push_cast
        rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (D : ℝ) ^ m),
          hcoeff_abs]
        calc ((p.coeff m).natAbs : ℝ) * |∏ k : Fin m, (if φ k ∈ s then (1 : ℝ) else 0)| *
              (D : ℝ) ^ m * |(coeffZero d a b u : ℝ)|
            ≤ ((p.coeff m).natAbs : ℝ) * 1 * (D : ℝ) ^ d * |(coeffZero d a b u : ℝ)| := by gcongr
          _ = ((p.coeff m).natAbs : ℝ) * (D : ℝ) ^ d * |(coeffZero d a b u : ℝ)| := by ring
      exact div_le_div₀ (by positivity) hnum_le (by positivity) hpow_ge
    · simp only [hlt, ↓reduceIte, abs_zero]; positivity
  have hsum_φ : ∀ m ∈ Finset.Icc 1 d,
      ∑ φ : Fin m → Fin r, ∑ u : Fin r ⊕ (Fin r × Fin r),
        ((p.coeff m).natAbs : ℝ) * (D : ℝ) ^ d * |(coeffZero d a b u : ℝ)| /
          ((K : ℝ) * (B : ℝ) ^ 2) ≤
      ((p.coeff m).natAbs : ℝ) * (r : ℝ) ^ d * (D : ℝ) ^ d *
        (((r + r ^ 2 + 1) * d : ℕ) : ℝ) / ((K : ℝ) * (B : ℝ) ^ 2) := by
    intro m hm; have hmd : m ≤ d := (Finset.mem_Icc.mp hm).2
    have hr_pow : (r : ℝ) ^ m ≤ (r : ℝ) ^ d := by gcongr; exact_mod_cast hr
    have hcoef_sum : ∑ u : Fin r ⊕ (Fin r × Fin r), |(coeffZero d a b u : ℝ)| ≤
        (((r + r ^ 2 + 1) * d : ℕ) : ℝ) := by exact_mod_cast sum_abs_coeffZero_le hd_pos a b
    calc ∑ φ : Fin m → Fin r, ∑ u : Fin r ⊕ (Fin r × Fin r),
          ((p.coeff m).natAbs : ℝ) * (D : ℝ) ^ d * |(coeffZero d a b u : ℝ)| /
            ((K : ℝ) * (B : ℝ) ^ 2)
        = (r : ℝ) ^ m * (((p.coeff m).natAbs : ℝ) * (D : ℝ) ^ d *
            (∑ u : Fin r ⊕ (Fin r × Fin r), |(coeffZero d a b u : ℝ)|) /
              ((K : ℝ) * (B : ℝ) ^ 2)) := by
          simp_rw [← Finset.sum_div, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
            Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring
      _ ≤ (r : ℝ) ^ d * (((p.coeff m).natAbs : ℝ) * (D : ℝ) ^ d *
            (((r + r ^ 2 + 1) * d : ℕ) : ℝ) / ((K : ℝ) * (B : ℝ) ^ 2)) := by gcongr
      _ = ((p.coeff m).natAbs : ℝ) * (r : ℝ) ^ d * (D : ℝ) ^ d *
            (((r + r ^ 2 + 1) * d : ℕ) : ℝ) / ((K : ℝ) * (B : ℝ) ^ 2) := by ring
  calc |errPart p d D K B s a b|
      ≤ ∑ m ∈ Finset.Icc 1 d, ∑ φ : Fin m → Fin r, ∑ u : Fin r ⊕ (Fin r × Fin r),
          |(if eFun d φ < eExp d u then
            (termInt p d D s a b m φ u : ℝ) / ((K : ℝ) * (B : ℝ) ^ (2 * (eExp d u - eFun d φ)))
            else 0)| :=
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun _ _ ↦
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun _ _ ↦
            Finset.abs_sum_le_sum_abs _ _))
    _ ≤ ∑ m ∈ Finset.Icc 1 d, ∑ φ : Fin m → Fin r, ∑ u : Fin r ⊕ (Fin r × Fin r),
          ((p.coeff m).natAbs : ℝ) * (D : ℝ) ^ d * |(coeffZero d a b u : ℝ)| /
            ((K : ℝ) * (B : ℝ) ^ 2) :=
        Finset.sum_le_sum fun m hm ↦ Finset.sum_le_sum fun φ _ ↦
          Finset.sum_le_sum fun u _ ↦ hterm_abs m hm φ u
    _ ≤ ∑ m ∈ Finset.Icc 1 d,
          ((p.coeff m).natAbs : ℝ) * (r : ℝ) ^ d * (D : ℝ) ^ d *
            (((r + r ^ 2 + 1) * d : ℕ) : ℝ) / ((K : ℝ) * (B : ℝ) ^ 2) :=
        Finset.sum_le_sum hsum_φ
    _ ≤ (M_bound : ℝ) * (((r + r ^ 2 + 1) * d : ℕ) : ℝ) / ((K : ℝ) * (B : ℝ) ^ 2) := by
        rw [← Finset.sum_div, ← Finset.sum_mul]; gcongr
        calc ∑ m ∈ Finset.Icc 1 d, ((p.coeff m).natAbs : ℝ) * (r : ℝ) ^ d * (D : ℝ) ^ d
              = ((∑ m ∈ Finset.Icc 1 d, (p.coeff m).natAbs) * r ^ d * D ^ d : ℕ) := by
                push_cast; simp_rw [← Finset.sum_mul]
          _ ≤ (M_bound : ℝ) := by exact_mod_cast hM_bound
    _ ≤ 1 / 100 := by
        have hKB2 : (100 * (r + r ^ 2 + 1) * d * M_bound : ℝ) ≤ (K : ℝ) * (B : ℝ) ^ 2 := by
          have hR₁_le : (100 * (r + r ^ 2 + 1) * d * M_bound : ℝ) ≤ (R₀ : ℝ) := by
            exact_mod_cast hR₀_R₁
          have hB_le : (R₀ : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB_ge_R₀
          have h1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK_pos
          have h2 : (1 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB_pos
          nlinarith
        rw [div_le_div_iff₀ (by positivity) (by positivity)]; push_cast; linarith

private lemma eval_mul_numZero_decomp {p : Polynomial ℤ} (hp0 : p.eval 0 = 0)
    {r d D K M_bound R₀ B Emax Q : ℕ} (hr : 1 ≤ r) (hd : d = p.natDegree) (hd_gt : 1 < d)
    (hD : 1 ≤ D) (hK_pos : 1 ≤ K) (hR₀_pos : 1 ≤ R₀) (hB_eq : B = K * R₀)
    (hEmax : Emax = d * (d + 1) ^ (r - 1)) (hQ_eq : Q = K * B ^ (2 * Emax))
    (hR₀_R₁ : 100 * (r + r ^ 2 + 1) * d * M_bound ≤ R₀)
    (hM_bound : (∑ m ∈ Finset.Icc 1 d, (p.coeff m).natAbs) * r ^ d * D ^ d ≤ M_bound)
    (hc_ne : (p.coeff d).natAbs ≠ 0) (sgn : ℤ)
    (hsgn_eq : p.coeff d = sgn * ((p.coeff d).natAbs : ℤ))
    (hsgn_cases : sgn = 1 ∨ sgn = -1)
    (hK_real : (K : ℝ) = 2 * ((p.coeff d).natAbs : ℝ) * (d : ℝ) * (D : ℝ) ^ d)
    (s : Finset (Fin r)) (a b : Fin r → Bool) :
    ∃ (M : ℤ) (err : ℝ), |err| ≤ 1 / 100 ∧
      ((p.eval (∑ i ∈ s, (D : ℤ) * (B : ℤ) ^ (2 * (d + 1) ^ (i : ℕ))) : ℤ) : ℝ) *
        ((numZero d B Emax a b : ℝ) / (Q : ℝ)) =
        (M : ℝ) + (if ((((∑ i ∈ s, ((a i || b i).toNat : ℤ)) +
          ∑ i ∈ s, ∑ j ∈ s.filter (i < ·),
            ((xor (a i && b j) (a j && b i)).toNat : ℤ) : ℤ) : ZMod 2)) = 0
          then (0 : ℝ) else 1 / 2) + err := by
  have hB_pos : 1 ≤ B := hB_eq ▸ Nat.mul_pos hK_pos hR₀_pos
  have hB_ge_R₀ : R₀ ≤ B := hB_eq ▸ Nat.le_mul_of_pos_left R₀ hK_pos
  have hcd_real : (p.coeff d : ℝ) = (sgn : ℝ) * ((p.coeff d).natAbs : ℝ) := by
    conv_lhs => rw [hsgn_eq, Int.cast_mul, Int.cast_natCast]
  have hprod := prod_decomp_eq (D := D) hp0 hr hd hd_gt hK_pos hR₀_pos hB_eq hEmax hQ_eq s a b
  have heqSum := eqSum_eq_half_intSum hd_gt hD (p.coeff d).natAbs sgn hcd_real hc_ne hK_real s a b
  have herr := errPart_abs_le hr (by omega) hD hK_pos hB_pos hB_ge_R₀ hR₀_R₁ hM_bound s a b
  let intSum : ℤ := (∑ i ∈ s, ((a i || b i).toNat : ℤ)) +
    ∑ i ∈ s, ∑ j ∈ s.filter (i < ·), ((xor (a i && b j) (a j && b i)).toNat : ℤ)
  let q : ℤ := intSum / 2
  have hmod2 : intSum % 2 = 0 ∨ intSum % 2 = 1 := by omega
  have hdiv2 : intSum = 2 * q + intSum % 2 := (Int.mul_ediv_add_emod intSum 2).symm
  have hzmod_iff : ((intSum : ZMod 2) = 0) ↔ intSum % 2 = 0 := by
    have h2z : (2 : ZMod 2) = 0 := by decide
    rw [hdiv2]; rcases hmod2 with h0 | h1 <;> [rw [h0]; rw [h1]] <;> [skip; skip] <;>
      [push_cast; push_cast] <;> simp [h2z]
  rcases hmod2 with h0 | h1
  · have hz0 : (intSum : ZMod 2) = 0 := hzmod_iff.mpr h0
    refine ⟨intPart p d D R₀ B s a b + sgn * q, errPart p d D K B s a b, herr, ?_⟩
    rw [hprod, heqSum]; change _ + ((sgn : ℝ) / 2) * (intSum : ℝ) + _ = _
    rw [hdiv2, h0]
    split_ifs with hcond
    · push_cast; ring
    · exfalso; exact hcond hz0
  · have hz1 : (intSum : ZMod 2) ≠ 0 := by intro h; rw [hzmod_iff] at h; omega
    rcases hsgn_cases with rfl | rfl
    · refine ⟨intPart p d D R₀ B s a b + q, errPart p d D K B s a b, herr, ?_⟩
      rw [hprod, heqSum]; change _ + (((1 : ℤ) : ℝ) / 2) * (intSum : ℝ) + _ = _
      rw [hdiv2, h1]
      split_ifs with hcond
      · exfalso; exact hz1 hcond
      · push_cast; ring
    · refine ⟨intPart p d D R₀ B s a b + (-q - 1), errPart p d D K B s a b, herr, ?_⟩
      rw [hprod, heqSum]; change _ + (((-1 : ℤ) : ℝ) / 2) * (intSum : ℝ) + _ = _
      rw [hdiv2, h1]
      split_ifs with hcond
      · exfalso; exact hz1 hcond
      · push_cast; ring

private lemma sum_cos_ab_le {p : Polynomial ℤ} (hp0 : p.eval 0 = 0)
    {r d D K M_bound R₀ B Emax Q : ℕ} (hr : 1 ≤ r) (hd : d = p.natDegree) (hd_gt : 1 < d)
    (hD : 1 ≤ D) (hK_pos : 1 ≤ K) (hR₀_pos : 1 ≤ R₀) (hB_eq : B = K * R₀)
    (hEmax : Emax = d * (d + 1) ^ (r - 1)) (hQ_eq : Q = K * B ^ (2 * Emax))
    (hR₀_R₁ : 100 * (r + r ^ 2 + 1) * d * M_bound ≤ R₀)
    (hM_bound : (∑ m ∈ Finset.Icc 1 d, (p.coeff m).natAbs) * r ^ d * D ^ d ≤ M_bound)
    (hc_ne : (p.coeff d).natAbs ≠ 0) (sgn : ℤ)
    (hsgn_eq : p.coeff d = sgn * ((p.coeff d).natAbs : ℤ))
    (hsgn_cases : sgn = 1 ∨ sgn = -1)
    (hK_real : (K : ℝ) = 2 * ((p.coeff d).natAbs : ℝ) * (d : ℝ) * (D : ℝ) ^ d)
    {s : Finset (Fin r)} (hs : s.Nonempty) :
    ∑ ab : (Fin r → Bool) × (Fin r → Bool),
      Real.cos (2 * Real.pi *
        ((p.eval (∑ i ∈ s, (D : ℤ) * (B : ℤ) ^ (2 * (d + 1) ^ (i : ℕ))) : ℤ) : ℝ) *
        ((numZero d B Emax ab.1 ab.2 : ℝ) / (Q : ℝ))) ≤
      -(17 / 40 : ℝ) * (2 ^ (2 * r) : ℝ) := by
  let isGood : (Fin r → Bool) × (Fin r → Bool) → Bool := fun ab ↦
    decide ((∑ i ∈ s, ((ab.1 i).toNat : ZMod 2)) = 0 ∧ (∑ i ∈ s, ((ab.2 i).toNat : ZMod 2)) = 0)
  have hcos_le_piece (ab : (Fin r → Bool) × (Fin r → Bool)) :
      Real.cos (2 * Real.pi *
        ((p.eval (∑ i ∈ s, (D : ℤ) * (B : ℤ) ^ (2 * (d + 1) ^ (i : ℕ))) : ℤ) : ℝ) *
        ((numZero d B Emax ab.1 ab.2 : ℝ) / (Q : ℝ))) ≤
        if isGood ab then (1 : ℝ) else -(9 / 10 : ℝ) := by
    rcases eval_mul_numZero_decomp hp0 hr hd hd_gt hD hK_pos hR₀_pos hB_eq hEmax hQ_eq
      hR₀_R₁ hM_bound hc_ne sgn hsgn_eq hsgn_cases hK_real s ab.1 ab.2 with ⟨M, err, herr, heq_ab⟩
    rw [mul_assoc, heq_ab]
    have hzero_iff : ((((∑ i ∈ s, ((ab.1 i || ab.2 i).toNat : ℤ)) +
        ∑ i ∈ s, ∑ j ∈ s.filter (i < ·),
          ((xor (ab.1 i && ab.2 j) (ab.1 j && ab.2 i)).toNat : ℤ) : ℤ) : ZMod 2) = 0) ↔
        isGood ab = true := by
      rw [PaperLib.ZMod.two_or_add_xor_and_eq_quadratic s ab.1 ab.2,
        PaperLib.ZMod.two_quadratic_eq_zero_iff]
      simp [isGood]
    have hcos := real_cos_two_pi_mul_shift_le (M := M) herr (!isGood ab)
    by_cases hg : isGood ab = true
    · have hz := hzero_iff.mpr hg
      simp only [hg, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hz] at hcos ⊢; exact hcos
    · have hg' : isGood ab = false := Bool.eq_false_iff.mpr hg
      have hnz : ¬ ((((∑ i ∈ s, ((ab.1 i || ab.2 i).toNat : ℤ)) +
          ∑ i ∈ s, ∑ j ∈ s.filter (i < ·),
            ((xor (ab.1 i && ab.2 j) (ab.1 j && ab.2 i)).toNat : ℤ) : ℤ) : ZMod 2) = 0) :=
        fun h ↦ hg (hzero_iff.mp h)
      simp only [hg', Bool.not_false, ↓reduceIte, hnz] at hcos ⊢; exact hcos
  let S₀ := Finset.univ.filter fun a : Fin r → Bool ↦ (∑ i ∈ s, ((a i).toNat : ZMod 2)) = 0
  let S_good := Finset.univ.filter fun ab : (Fin r → Bool) × (Fin r → Bool) ↦ isGood ab = true
  have hS_good_eq : S_good = S₀ ×ˢ S₀ := by ext ⟨a, b⟩; simp [S_good, S₀, isGood]
  have h4g : 4 * S_good.card = 2 ^ (2 * r) := by
    rw [hS_good_eq, Finset.card_product]
    have h2 := PaperLib.ZMod.two_mul_card_filter_sum_eq_zero hs
    change 2 * S₀.card = 2 ^ r at h2
    calc 4 * (S₀.card * S₀.card) = (2 * S₀.card) * (2 * S₀.card) := by ring
      _ = 2 ^ r * 2 ^ r := by rw [h2]
      _ = 2 ^ (2 * r) := by rw [← pow_add]; ring_nf
  have h1 : _ ≤ ∑ ab : (Fin r → Bool) × (Fin r → Bool),
      (if isGood ab then (1 : ℝ) else -(9 / 10 : ℝ)) :=
    Finset.sum_le_sum fun ab _ ↦ hcos_le_piece ab
  have hcard_univ : (Finset.univ : Finset ((Fin r → Bool) × (Fin r → Bool))).card =
      2 ^ (2 * r) := by
    simp [Fintype.card_prod, Fintype.card_bool, Fintype.card_fin, ← pow_add]; ring
  have hsub : S_good.card ≤ 2 ^ (2 * r) := hcard_univ ▸ Finset.card_le_univ S_good
  have hpart : (Finset.univ : Finset ((Fin r → Bool) × (Fin r → Bool))) =
      S_good ∪ (Finset.univ \ S_good) :=
    (Finset.union_sdiff_of_subset (Finset.filter_subset _ _)).symm
  have hs1 : ∑ ab ∈ S_good, (if isGood ab then (1 : ℝ) else -(9 / 10 : ℝ)) =
      (S_good.card : ℝ) * 1 := by
    calc ∑ ab ∈ S_good, (if isGood ab then (1 : ℝ) else -(9 / 10 : ℝ))
        = ∑ _ab ∈ S_good, (1 : ℝ) :=
          Finset.sum_congr rfl fun ab hab ↦ by simp [(Finset.mem_filter.mp hab).2]
      _ = (S_good.card : ℝ) * 1 := by simp [Finset.sum_const]
  have hs2 : ∑ ab ∈ Finset.univ \ S_good, (if isGood ab then (1 : ℝ) else -(9 / 10 : ℝ)) =
      ((2 ^ (2 * r) : ℝ) - (S_good.card : ℝ)) * -(9 / 10 : ℝ) := by
    calc ∑ ab ∈ Finset.univ \ S_good, (if isGood ab then (1 : ℝ) else -(9 / 10 : ℝ))
        = ∑ _ab ∈ Finset.univ \ S_good, -(9 / 10 : ℝ) := Finset.sum_congr rfl fun ab hab ↦ by
          have hnot : ¬ isGood ab = true := fun h ↦
            (Finset.mem_sdiff.mp hab).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ ab, h⟩)
          simp [hnot]
      _ = ((Finset.univ \ S_good).card : ℝ) * -(9 / 10 : ℝ) := by simp [Finset.sum_const]
      _ = ((2 ^ (2 * r) : ℝ) - (S_good.card : ℝ)) * -(9 / 10 : ℝ) := by
          rw [Finset.card_sdiff, Finset.inter_univ, hcard_univ, Nat.cast_sub hsub]; push_cast; rfl
  have h2 : ∑ ab : (Fin r → Bool) × (Fin r → Bool),
      (if isGood ab then (1 : ℝ) else -(9 / 10 : ℝ)) =
      (S_good.card : ℝ) * 1 + ((2 ^ (2 * r) : ℝ) - (S_good.card : ℝ)) * -(9 / 10 : ℝ) := by
    conv_lhs => rw [hpart, Finset.sum_union disjoint_sdiff_self_right]
    rw [hs1, hs2]
  have h4g_real : 4 * (S_good.card : ℝ) = (2 ^ (2 * r) : ℝ) := by exact_mod_cast h4g
  linarith

end Helpers

public section

namespace PaperLib.Polynomial

/-- For any integer polynomial `p` with `p.eval 0 = 0` and `1 < p.natDegree`, and any
`r ≥ 1`, `D ≥ 1`, `δ > 0`, there exist a denominator `Q ≥ 1`, strictly monotone generators
`x : Fin r → ℤ` divisible by `D`, and `2 ^ (2 * r + 1)` integer frequency numerators `num`
satisfying `|num ω / Q| ≤ δ` and the half-mass anti-concentration bound, such that the uniform
cosine average of `2 * π * p.eval (∑ i ∈ s, x i) * (num ω / Q)` is at most `-1 / 3` for every
nonempty subset `s : Finset (Fin r)`. -/
theorem exists_finset_fs_cos_average_le_neg_one_third {p : Polynomial ℤ}
    (hp0 : p.eval 0 = 0) (hdeg : 1 < p.natDegree) {r D : ℕ} (hr : 1 ≤ r) (hD : 1 ≤ D)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ (Q : ℕ) (x : Fin r → ℤ) (num : Fin (2 ^ (2 * r + 1)) → ℤ),
      1 ≤ Q ∧ StrictMono x ∧ (∀ i, (D : ℤ) ∣ x i) ∧
        (∀ ω, |((num ω : ℝ) / (Q : ℝ))| ≤ δ) ∧
        (∀ c : ℤ, (Finset.univ.filter fun ω ↦ num ω = c).card ≤ 2 ^ (2 * r)) ∧
        ∀ s : Finset (Fin r), s.Nonempty →
          ((2 ^ (2 * r + 1) : ℝ)⁻¹ * ∑ ω : Fin (2 ^ (2 * r + 1)),
            Real.cos (2 * Real.pi * ((p.eval (∑ i ∈ s, x i) : ℤ) : ℝ) *
              ((num ω : ℝ) / (Q : ℝ)))) ≤ -1 / 3 := by
  let d : ℕ := p.natDegree
  have hd_gt : 1 < d := hdeg
  have hd_pos : 1 ≤ d := by omega
  have hp_ne : p ≠ 0 := fun h0 ↦ by simp [d, h0] at hd_gt
  have hcd_ne : p.coeff d ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hp_ne
  let c_d : ℤ := p.coeff d
  have hc_d_abs : 1 ≤ c_d.natAbs := Int.natAbs_pos.mpr hcd_ne
  let K : ℕ := 2 * c_d.natAbs * d * D ^ d
  have hK_pos : 1 ≤ K := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) hc_d_abs) hd_pos)
    (Nat.one_le_pow _ _ hD)
  let M_bound : ℕ := (∑ m ∈ Finset.Icc 1 d, (p.coeff m).natAbs) * r ^ d * D ^ d + 1
  have hM_pos : 1 ≤ M_bound := by omega
  let R₁ : ℕ := 100 * (r + r ^ 2 + 1) * d * M_bound
  obtain ⟨R₂, hR₂⟩ := exists_nat_gt (((r + r ^ 2 + 1 : ℕ) * d : ℝ) / (δ * (K : ℝ)))
  let R₀ : ℕ := R₁ + R₂ + 1
  have hR₀_pos : 1 ≤ R₀ := by omega
  have hR₀_R₁ : R₁ ≤ R₀ := by omega
  have hR₀_δ : (((r + r ^ 2 + 1) * d : ℕ) : ℝ) < δ * ((K * R₀ : ℕ) : ℝ) := by
    have hδK : 0 < δ * (K : ℝ) := mul_pos hδ (by positivity)
    have hR₂_lt : (((r + r ^ 2 + 1) * d : ℕ) : ℝ) / (δ * (K : ℝ)) < (R₀ : ℝ) := by
      have hR₂_le : (R₂ : ℝ) ≤ (R₀ : ℝ) := by exact_mod_cast (by omega : R₂ ≤ R₀)
      push_cast at hR₂ ⊢; exact lt_of_lt_of_le hR₂ hR₂_le
    have hmul := (div_lt_iff₀ hδK).mp hR₂_lt
    push_cast at hmul ⊢; linarith
  let B : ℕ := K * R₀
  have hB_pos : 1 ≤ B := Nat.mul_pos hK_pos hR₀_pos
  have hB_ge_R₀ : R₀ ≤ B := Nat.le_mul_of_pos_left R₀ hK_pos
  let Emax : ℕ := d * (d + 1) ^ (r - 1)
  let Q : ℕ := K * B ^ (2 * Emax)
  have hQ_pos : 1 ≤ Q := Nat.mul_pos hK_pos (Nat.one_le_pow _ _ hB_pos)
  let x : Fin r → ℤ := fun i ↦ (D : ℤ) * (B : ℤ) ^ (2 * (d + 1) ^ (i : ℕ))
  have hx_strict : StrictMono x := fun i j hij ↦ by
    have h100 : 100 ≤ R₁ := by
      have hpos : 1 ≤ (r + r ^ 2 + 1) * d * M_bound :=
        Nat.mul_pos (Nat.mul_pos (by omega) hd_pos) hM_pos
      change 100 ≤ 100 * (r + r ^ 2 + 1) * d * M_bound; nlinarith
    have hB_gt1 : 1 < B := lt_of_lt_of_le (by omega) (le_trans h100 (le_trans hR₀_R₁ hB_ge_R₀))
    have hexp_lt : 2 * (d + 1) ^ (i : ℕ) < 2 * (d + 1) ^ (j : ℕ) :=
      Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_right (by omega) hij) (by omega)
    exact mul_lt_mul_of_pos_left (pow_lt_pow_right₀ (by exact_mod_cast hB_gt1) hexp_lt)
      (by positivity)
  have hx_dvd : ∀ i, (D : ℤ) ∣ x i := fun i ↦ dvd_mul_right _ _
  let Ω := Bool × (Fin r → Bool) × (Fin r → Bool)
  have hcard_Ω : Fintype.card Ω = 2 ^ (2 * r + 1) := by
    simp only [Ω, Fintype.card_prod, Fintype.card_bool, Fintype.card_fun, Fintype.card_fin]; ring
  let e : Ω ≃ Fin (2 ^ (2 * r + 1)) := Fintype.equivFinOfCardEq hcard_Ω
  let numΩ : Ω → ℤ :=
    fun ω ↦ if ω.1 then numZero d B Emax ω.2.1 ω.2.2 else -numZero d B Emax ω.2.1 ω.2.2
  let num : Fin (2 ^ (2 * r + 1)) → ℤ := fun ω ↦ numΩ (e.symm ω)
  refine ⟨Q, x, num, hQ_pos, hx_strict, hx_dvd, ?_, ?_, ?_⟩
  · intro ω
    have hnum_abs : |num ω| = numZero d B Emax (e.symm ω).2.1 (e.symm ω).2.2 := by
      dsimp [num, numΩ]
      have hnn := numZero_nonneg (d := d) (B := B) (Emax := Emax) (e.symm ω).2.1 (e.symm ω).2.2
      cases (e.symm ω).1 <;> simp [abs_of_nonneg hnn]
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < Q)]
    have hnum_le_real : ((|num ω| : ℤ) : ℝ) ≤
        (((r + r ^ 2 + 1) * d : ℕ) : ℝ) * (B : ℝ) ^ (2 * (Emax - 1)) := by
      exact_mod_cast hnum_abs ▸ numZero_le (Emax := Emax) hd_gt hB_pos (e.symm ω).2.1 (e.symm ω).2.2
    have hEmax_pos : 1 ≤ Emax := Nat.mul_pos hd_pos (Nat.one_le_pow _ _ (by omega))
    have hQ_eq : (Q : ℝ) = (K : ℝ) * (B : ℝ) ^ (2 * (Emax - 1)) * (B : ℝ) ^ 2 := by
      have hexp : 2 * Emax = 2 * (Emax - 1) + 2 := by omega
      simp only [Q]; push_cast; rw [hexp, pow_add]; ring
    have hKB2 : ((K * R₀ : ℕ) : ℝ) ≤ (K : ℝ) * (B : ℝ) ^ 2 := by
      have hB_le_sq : (R₀ : ℝ) ≤ (B : ℝ) ^ 2 := by
        have h1 : (R₀ : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB_ge_R₀
        have h2 : (1 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB_pos
        nlinarith
      push_cast; gcongr
    have hBpow_pos : (0 : ℝ) < (B : ℝ) ^ (2 * (Emax - 1)) := by positivity
    have hnum_div : ((|num ω| : ℤ) : ℝ) / (Q : ℝ) ≤
        (((r + r ^ 2 + 1) * d : ℕ) : ℝ) / ((K * R₀ : ℕ) : ℝ) := by
      rw [hQ_eq]
      calc ((|num ω| : ℤ) : ℝ) / ((K : ℝ) * (B : ℝ) ^ (2 * (Emax - 1)) * (B : ℝ) ^ 2)
          ≤ ((((r + r ^ 2 + 1) * d : ℕ) : ℝ) * (B : ℝ) ^ (2 * (Emax - 1))) /
              ((K : ℝ) * (B : ℝ) ^ (2 * (Emax - 1)) * (B : ℝ) ^ 2) := by gcongr
        _ = (((r + r ^ 2 + 1) * d : ℕ) : ℝ) / ((K : ℝ) * (B : ℝ) ^ 2) := by
              field_simp [hBpow_pos.ne']
        _ ≤ (((r + r ^ 2 + 1) * d : ℕ) : ℝ) / ((K * R₀ : ℕ) : ℝ) := by gcongr
    have hlt_δ := (div_lt_iff₀ (by positivity : (0 : ℝ) < ((K * R₀ : ℕ) : ℝ))).mpr hR₀_δ
    have habs_cast : |(num ω : ℝ)| = ((|num ω| : ℤ) : ℝ) := by push_cast; rfl
    rw [habs_cast]; exact hnum_div.trans hlt_δ.le
  · intro c
    have hcard_eq : (Finset.univ.filter fun ω : Fin (2 ^ (2 * r + 1)) ↦ num ω = c).card =
        (Finset.univ.filter fun ω : Ω ↦ numΩ ω = c).card :=
      Finset.card_bij (fun ω _ ↦ e.symm ω) (fun _ hω ↦ by simpa [num] using hω)
        (fun _ _ _ _ h ↦ e.symm.injective h) (fun ω hω ↦ ⟨e ω, by simpa [num] using hω, by simp⟩)
    rw [hcard_eq]; exact card_filter_num_le hr hd_gt hB_pos c
  · intro s hs
    let sgn : ℤ := if 0 < c_d then 1 else -1
    have hsgn_eq : p.coeff d = sgn * ((p.coeff d).natAbs : ℤ) := by
      dsimp [sgn]; split_ifs with hc
      · rw [one_mul, Int.natAbs_of_nonneg hc.le]
      · rw [neg_one_mul, Int.ofNat_natAbs_of_nonpos (not_lt.mp hc), neg_neg]
    have hsgn_cases : sgn = 1 ∨ sgn = -1 := by dsimp [sgn]; split_ifs <;> simp
    have hK_real : (K : ℝ) = 2 * ((p.coeff d).natAbs : ℝ) * (d : ℝ) * (D : ℝ) ^ d := by
      simp only [K]; push_cast; ring
    have hsum_ω : (∑ ω : Fin (2 ^ (2 * r + 1)),
        Real.cos (2 * Real.pi * ((p.eval (∑ i ∈ s, x i) : ℤ) : ℝ) *
          ((num ω : ℝ) / (Q : ℝ)))) =
        2 * ∑ ab : (Fin r → Bool) × (Fin r → Bool),
          Real.cos (2 * Real.pi * ((p.eval (∑ i ∈ s, x i) : ℤ) : ℝ) *
            ((numZero d B Emax ab.1 ab.2 : ℝ) / (Q : ℝ))) := by
      dsimp only [num]
      rw [Equiv.sum_comp e.symm (fun ω : Ω ↦
        Real.cos (2 * Real.pi * ((p.eval (∑ i ∈ s, x i) : ℤ) : ℝ) *
          ((numΩ ω : ℝ) / (Q : ℝ))))]
      rw [Fintype.sum_prod_type, Fintype.sum_bool]
      have hfalse (ab : (Fin r → Bool) × (Fin r → Bool)) :
          Real.cos (2 * Real.pi * ((p.eval (∑ i ∈ s, x i) : ℤ) : ℝ) *
            ((numΩ (false, ab) : ℝ) / (Q : ℝ))) =
          Real.cos (2 * Real.pi * ((p.eval (∑ i ∈ s, x i) : ℤ) : ℝ) *
            ((numZero d B Emax ab.1 ab.2 : ℝ) / (Q : ℝ))) := by
        simp only [numΩ, Bool.false_eq_true, ↓reduceIte, Int.cast_neg, neg_div, mul_neg]
        exact Real.cos_neg _
      have htrue (ab : (Fin r → Bool) × (Fin r → Bool)) :
          Real.cos (2 * Real.pi * ((p.eval (∑ i ∈ s, x i) : ℤ) : ℝ) *
            ((numΩ (true, ab) : ℝ) / (Q : ℝ))) =
          Real.cos (2 * Real.pi * ((p.eval (∑ i ∈ s, x i) : ℤ) : ℝ) *
            ((numZero d B Emax ab.1 ab.2 : ℝ) / (Q : ℝ))) := by simp [numΩ]
      simp_rw [htrue, hfalse, two_mul]
    have hsum_ab := sum_cos_ab_le hp0 hr (rfl : d = p.natDegree) hd_gt hD hK_pos hR₀_pos rfl rfl rfl
      hR₀_R₁ (by simp [M_bound]) (by omega) sgn hsgn_eq hsgn_cases hK_real hs
    rw [hsum_ω, show (2 ^ (2 * r + 1) : ℝ) = 2 * (2 ^ (2 * r) : ℝ) by rw [pow_succ']]
    have hmul : (2 * (2 ^ (2 * r) : ℝ))⁻¹ * (2 * ∑ ab : (Fin r → Bool) × (Fin r → Bool),
        Real.cos (2 * Real.pi * ((p.eval (∑ i ∈ s, x i) : ℤ) : ℝ) *
          ((numZero d B Emax ab.1 ab.2 : ℝ) / (Q : ℝ)))) ≤
        (2 * (2 ^ (2 * r) : ℝ))⁻¹ * (2 * (-(17 / 40 : ℝ) * (2 ^ (2 * r) : ℝ))) := by
      gcongr
    have hpos : (2 ^ (2 * r) : ℝ) ≠ 0 := by positivity
    have hval : (2 * (2 ^ (2 * r) : ℝ))⁻¹ * (2 * (-(17 / 40 : ℝ) * (2 ^ (2 * r) : ℝ))) =
        -(17 / 40 : ℝ) := by field_simp [hpos]
    linarith

/-- Concrete quadratic specialization (`p = X ^ 2`) of
`PaperLib.Polynomial.exists_finset_fs_cos_average_le_neg_one_third`. -/
theorem exists_finset_fs_cos_average_sq_le_neg_one_third {r D : ℕ} (hr : 1 ≤ r) (hD : 1 ≤ D)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ (Q : ℕ) (x : Fin r → ℤ) (num : Fin (2 ^ (2 * r + 1)) → ℤ),
      1 ≤ Q ∧ StrictMono x ∧ (∀ i, (D : ℤ) ∣ x i) ∧
        (∀ ω, |((num ω : ℝ) / (Q : ℝ))| ≤ δ) ∧
        (∀ c : ℤ, (Finset.univ.filter fun ω ↦ num ω = c).card ≤ 2 ^ (2 * r)) ∧
        ∀ s : Finset (Fin r), s.Nonempty →
          ((2 ^ (2 * r + 1) : ℝ)⁻¹ * ∑ ω : Fin (2 ^ (2 * r + 1)),
            Real.cos (2 * Real.pi * ((((Polynomial.X ^ 2 : Polynomial ℤ).eval
              (∑ i ∈ s, x i) : ℤ)) : ℝ) * ((num ω : ℝ) / (Q : ℝ)))) ≤ -1 / 3 :=
  exists_finset_fs_cos_average_le_neg_one_third (p := (Polynomial.X : Polynomial ℤ) ^ 2)
    (by simp) (by simp) hr hD hδ

/-- Sharpness of `1 < p.natDegree`: for the linear polynomial `p = X` (`p.eval 0 = 0` but
`p.natDegree = 1`), at `r = 4` no choice of `Q ≥ 1`, `x : Fin 4 → ℤ`, and
`num : Fin (2 ^ (2 * 4 + 1)) → ℤ` can make every nonempty-subset cosine average `≤ -1 / 3`. -/
theorem not_exists_finset_fs_cos_average_linear :
    ¬ ∃ (Q : ℕ) (x : Fin 4 → ℤ) (num : Fin (2 ^ (2 * 4 + 1)) → ℤ),
      1 ≤ Q ∧ ∀ s : Finset (Fin 4), s.Nonempty →
        ((2 ^ (2 * 4 + 1) : ℝ)⁻¹ * ∑ ω : Fin (2 ^ (2 * 4 + 1)),
          Real.cos (2 * Real.pi * (((Polynomial.X : Polynomial ℤ).eval
            (∑ i ∈ s, x i) : ℤ) : ℝ) * ((num ω : ℝ) / (Q : ℝ)))) ≤ -1 / 3 := by
  rintro ⟨Q, x, num, _, havg⟩
  let y : Fin 5 → ℤ := fun j ↦ ∑ k ∈ Finset.univ.filter (fun k : Fin 4 ↦ (k : ℕ) < (j : ℕ)), x k
  let seg : Fin 5 → Fin 5 → Finset (Fin 4) :=
    fun i j ↦ Finset.univ.filter (fun k : Fin 4 ↦ (i : ℕ) ≤ (k : ℕ) ∧ (k : ℕ) < (j : ℕ))
  have hseg_ne {i j : Fin 5} (hij : i < j) : (seg i j).Nonempty :=
    ⟨⟨(i : ℕ), by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hij]⟩⟩
  have hseg_sum {i j : Fin 5} (hij : i < j) : ∑ k ∈ seg i j, x k = y j - y i := by
    have hunion : Finset.univ.filter (fun k : Fin 4 ↦ (k : ℕ) < (j : ℕ)) =
        Finset.univ.filter (fun k : Fin 4 ↦ (k : ℕ) < (i : ℕ)) ∪ seg i j := by
      ext k; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, seg]; omega
    have hdisj : Disjoint (Finset.univ.filter (fun k : Fin 4 ↦ (k : ℕ) < (i : ℕ))) (seg i j) :=
      Finset.disjoint_left.mpr fun k h₁ h₂ ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, seg] at h₁ h₂; omega
    dsimp [y]; rw [hunion, Finset.sum_union hdisj]; ring
  have hpos_ω (ω : Fin (2 ^ (2 * 4 + 1))) :
      0 ≤ (5 : ℝ) + 2 * ∑ i : Fin 5, ∑ j ∈ Finset.univ.filter (i < ·),
        Real.cos (2 * Real.pi * ((y j - y i : ℤ) : ℝ) * ((num ω : ℝ) / (Q : ℝ))) := by
    have h := real_sum_sq_cos_sin_nonneg
      (fun j : Fin 5 ↦ 2 * Real.pi * (y j : ℝ) * ((num ω : ℝ) / (Q : ℝ)))
    refine h.trans_eq ?_; congr 1; congr 1
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    congr 1; push_cast; ring
  have hpos_avg : 0 ≤ (5 : ℝ) + 2 * ∑ i : Fin 5, ∑ j ∈ Finset.univ.filter (i < ·),
      ((2 ^ (2 * 4 + 1) : ℝ)⁻¹ * ∑ ω : Fin (2 ^ (2 * 4 + 1)),
        Real.cos (2 * Real.pi * ((y j - y i : ℤ) : ℝ) * ((num ω : ℝ) / (Q : ℝ)))) := by
    have hsum := Finset.sum_nonneg (s := (Finset.univ : Finset (Fin (2 ^ (2 * 4 + 1)))))
      fun ω _ ↦ hpos_ω ω
    have hmul := mul_nonneg (by positivity : (0 : ℝ) ≤ (2 ^ (2 * 4 + 1) : ℝ)⁻¹) hsum
    simp_rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← Finset.mul_sum, mul_add] at hmul
    have hcard_inv : (2 ^ (2 * 4 + 1) : ℝ)⁻¹ * ((2 ^ (2 * 4 + 1) : ℕ) : ℝ) = 1 := by norm_num
    have hswap : (2 ^ (2 * 4 + 1) : ℝ)⁻¹ * (2 * ∑ ω : Fin (2 ^ (2 * 4 + 1)),
        ∑ i : Fin 5, ∑ j ∈ Finset.univ.filter (i < ·),
          Real.cos (2 * Real.pi * ((y j - y i : ℤ) : ℝ) * ((num ω : ℝ) / (Q : ℝ)))) =
        2 * ∑ i : Fin 5, ∑ j ∈ Finset.univ.filter (i < ·),
          ((2 ^ (2 * 4 + 1) : ℝ)⁻¹ * ∑ ω : Fin (2 ^ (2 * 4 + 1)),
            Real.cos (2 * Real.pi * ((y j - y i : ℤ) : ℝ) * ((num ω : ℝ) / (Q : ℝ)))) := by
      simp_rw [Finset.mul_sum, Finset.sum_filter]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      split_ifs
      · exact Finset.sum_congr rfl fun ω _ ↦ mul_left_comm ((2 ^ (2 * 4 + 1) : ℝ)⁻¹) 2 _
      · simp
    linarith [hmul, hcard_inv, hswap]
  have hle_neg : ∑ i : Fin 5, ∑ j ∈ Finset.univ.filter (i < ·),
      ((2 ^ (2 * 4 + 1) : ℝ)⁻¹ * ∑ ω : Fin (2 ^ (2 * 4 + 1)),
        Real.cos (2 * Real.pi * ((y j - y i : ℤ) : ℝ) * ((num ω : ℝ) / (Q : ℝ)))) ≤
      ∑ i : Fin 5, ∑ _j ∈ Finset.univ.filter (i < ·), (-1 / 3 : ℝ) := by
    refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j hj ↦ ?_
    have hij : i < j := (Finset.mem_filter.mp hj).2
    simpa [Polynomial.eval_X, hseg_sum hij] using havg (seg i j) (hseg_ne hij)
  have hnat : ∑ i : Fin 5, (Finset.univ.filter (i < ·)).card = 10 := by decide
  have hcount : ∑ i : Fin 5, ∑ _j ∈ Finset.univ.filter (i < ·), (-1 / 3 : ℝ) = -(10 / 3 : ℝ) := by
    calc ∑ i : Fin 5, ∑ _j ∈ Finset.univ.filter (i < ·), (-1 / 3 : ℝ)
        = ((∑ i : Fin 5, (Finset.univ.filter (i < ·)).card : ℕ) : ℝ) * (-1 / 3 : ℝ) := by
          simp only [Finset.sum_const, nsmul_eq_mul, ← Finset.sum_mul]; push_cast; rfl
      _ = -(10 / 3 : ℝ) := by rw [hnat]; norm_num
  linarith

/-- Sharpness of `p.eval 0 = 0`: for `p = Polynomial.C 1` (`p.eval 0 = 1 ≠ 0`) and `δ = 1 / 8`,
for any `r ≥ 1` no choice of `Q ≥ 1`, `x : Fin r → ℤ`, and `num` with `|num ω / Q| ≤ 1 / 8`
can make every nonempty-subset cosine average `≤ -1 / 3`. -/
theorem not_exists_finset_fs_cos_average_const_one {r : ℕ} (hr : 1 ≤ r) :
    ¬ ∃ (Q : ℕ) (x : Fin r → ℤ) (num : Fin (2 ^ (2 * r + 1)) → ℤ),
      1 ≤ Q ∧ (∀ ω, |((num ω : ℝ) / (Q : ℝ))| ≤ 1 / 8) ∧
        ∀ s : Finset (Fin r), s.Nonempty →
          ((2 ^ (2 * r + 1) : ℝ)⁻¹ * ∑ ω : Fin (2 ^ (2 * r + 1)),
            Real.cos (2 * Real.pi * (((Polynomial.C 1 : Polynomial ℤ).eval
              (∑ i ∈ s, x i) : ℤ) : ℝ) * ((num ω : ℝ) / (Q : ℝ)))) ≤ -1 / 3 := by
  rintro ⟨Q, x, num, _, hδ, havg⟩
  let s : Finset (Fin r) := {⟨0, hr⟩}
  have hs := havg s ⟨⟨0, hr⟩, Finset.mem_singleton_self _⟩
  simp only [Polynomial.eval_C, Int.cast_one, mul_one] at hs
  have hcos_nn (ω : Fin (2 ^ (2 * r + 1))) :
      0 ≤ Real.cos (2 * Real.pi * ((num ω : ℝ) / (Q : ℝ))) := by
    have hlip := Real.abs_cos_sub_cos_le (2 * Real.pi * ((num ω : ℝ) / (Q : ℝ))) 0
    simp only [Real.cos_zero, sub_zero] at hlip
    have hbd : |2 * Real.pi * ((num ω : ℝ) / (Q : ℝ))| ≤ 1 := by
      rw [abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2), abs_of_pos Real.pi_pos]
      nlinarith [Real.pi_lt_four, Real.pi_pos, hδ ω]
    linarith [(abs_le.mp (hlip.trans hbd)).1]
  have havg_nn : 0 ≤ (2 ^ (2 * r + 1) : ℝ)⁻¹ * ∑ ω : Fin (2 ^ (2 * r + 1)),
      Real.cos (2 * Real.pi * ((num ω : ℝ) / (Q : ℝ))) :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun ω _ ↦ hcos_nn ω)
  linarith

end PaperLib.Polynomial

end
