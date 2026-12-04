module

public import PaperLib.Combinatorics.SimpleGraph.IntersectionNumber
public import PaperLib.Combinatorics.SimpleGraph.Pseudoquotient

import PaperLib.Combinatorics.SimpleGraph.LeonardRecurrence
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Terwilliger Balanced Sets and Palindromic Leonard Extensions

Under standard Lean axioms, this module develops Terwilliger's balanced-set identity for
$Q$-polynomial distance-regular graphs (Terwilliger 1987, *J. Combin. Theory Ser. B* **42**,
64–76; Brouwer–Cohen–Neumaier 1989, §8.3) and applies it to establish:
1. Terwilliger's general balanced-set identity (`SimpleGraph.IsQSequence.terwilliger_balanced_eq`)
   and its $(r, s) = (1, 2)$, $\mathrm{dist}(u, v) = 3$ specialization
   (`SimpleGraph.IsQSequence.terwilliger_balanced_one_two`).
2. Sphere-intersection counts `SimpleGraph.IsDistanceRegular.card_distSphereFinset_inter_one_two`
   and `SimpleGraph.IsDistanceRegular.card_distSphereFinset_inter_two_one`.
3. Exact algebraic characterizations of `SatisfiesLeonardRecurrence` on symmetric extensions
   `extendQSequence d (2 * d)` and `extendQSequence d (2 * d + 1)`.

## Main declarations

- `SimpleGraph.IsQSequence.terwilliger_balanced_eq`
- `SimpleGraph.IsQSequence.terwilliger_balanced_one_two`
- `SimpleGraph.IsDistanceRegular.card_distSphereFinset_inter_one_two`
- `SimpleGraph.IsDistanceRegular.card_distSphereFinset_inter_two_one`
- `SimpleGraph.satisfiesLeonardRecurrence_extend_two_mul_iff`
- `SimpleGraph.satisfiesLeonardRecurrence_extend_two_mul_add_one_iff`
-/

public section

namespace SimpleGraph

open PaperLib.SimpleGraph

/-! ### 1. Terwilliger's Balanced-Set Identity -/

section TerwilligerBalancedSet

private lemma kreinParam_eq_zero_of_one_eq_zero {V : Type*} [Fintype V] {G : SimpleGraph V}
    {d : ℕ} (hconn : G.Connected) (hd : 0 < d)
    {E : Fin (d + 1) → Matrix V V ℝ} {P Q : Fin (d + 1) → Fin (d + 1) → ℝ}
    (hBM : G.IsBoseMesnerBasis d E P Q) (i j : Fin (d + 1))
    (h : G.kreinParam d E Q ⟨1, Nat.succ_lt_succ hd⟩ i j = 0) :
    G.kreinParam d E Q i j ⟨1, Nat.succ_lt_succ hd⟩ = 0 := by
  have _ : Nonempty V := hconn.nonempty
  have hqj : 0 < Q ⟨0, Nat.zero_lt_succ d⟩ j := hBM.Q_zero_row_pos j
  rw [kreinParam_def] at h ⊢
  have hdiv : (Fintype.card V : ℝ) / Q ⟨0, Nat.zero_lt_succ d⟩ j ≠ 0 :=
    (div_pos (Nat.cast_pos.mpr Fintype.card_pos) hqj).ne'
  have hsum0 : ∑ u : V, ∑ v : V,
      E ⟨1, Nat.succ_lt_succ hd⟩ u v * E i u v * E j u v = 0 :=
    (mul_eq_zero.mp h).resolve_left hdiv
  have hsum1 : ∑ u : V, ∑ v : V,
      E i u v * E j u v * E ⟨1, Nat.succ_lt_succ hd⟩ u v = 0 := by
    rw [← hsum0]
    refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ by ring
  rw [hsum1, mul_zero]

private lemma idemp_mul_diag_idemp_eq_zero {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {k d : ℕ} {arr : IntersectionArray d}
    (hDR : G.IsDistanceRegular k d arr) (hd : 0 < d)
    {E : Fin (d + 1) → Matrix V V ℝ} {P Q : Fin (d + 1) → Fin (d + 1) → ℝ}
    (hBM : G.IsBoseMesnerBasis d E P Q)
    (hpoly : ∀ j : Fin (d + 1), ∃ q : Polynomial ℝ, q.natDegree = j.val ∧
      ∀ i : Fin (d + 1), Q i j = q.eval (Q i ⟨1, Nat.succ_lt_succ hd⟩))
    {i j : Fin (d + 1)} (hjl : 1 < |(i.val : ℤ) - j.val|) (x : V) :
    let D : Matrix V V ℝ := Matrix.of fun u v ↦
      if u = v then E ⟨1, Nat.succ_lt_succ hd⟩ x u else 0
    E i * D * E j = 0 := by
  intro D
  let i1 : Fin (d + 1) := ⟨1, Nat.succ_lt_succ hd⟩
  let M : Matrix V V ℝ := E i * D * E j
  have hM_apply : ∀ u v : V, M u v = ∑ w : V, E i u w * E i1 x w * E j w v := by
    intro u v
    have hrow : ∀ w : V, (E i * D) u w = E i u w * E i1 x w := fun w ↦ by
      rw [Matrix.mul_apply, Finset.sum_eq_single w]
      · simp [D, i1]
      · intro z _ hzw; simp [D, hzw]
      · intro hm; exact (hm (Finset.mem_univ w)).elim
    rw [show M = (E i * D) * E j from rfl, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun w _ ↦ by rw [hrow w]
  have hEi_sym : ∀ u w : V, E i u w = E i w u := fun u w ↦ by
    simpa [Matrix.transpose_apply] using congrFun (congrFun (hBM.idemp_transpose i) w) u
  have hEi_sq : ∀ w w' : V, ∑ u : V, E i u w * E i u w' = E i w w' := fun w w' ↦ by
    have hm := congrFun (congrFun (hBM.idemp_mul i i) w) w'
    rw [ite_eq_left rfl] at hm; rw [← hm, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun u _ ↦ by rw [hEi_sym u w]
  have hEj_sym : ∀ v w' : V, E j w' v = E j v w' := fun v w' ↦ by
    simpa [Matrix.transpose_apply] using congrFun (congrFun (hBM.idemp_transpose j) v) w'
  have hEj_sq : ∀ w w' : V, ∑ v : V, E j w v * E j w' v = E j w w' := fun w w' ↦ by
    have hm := congrFun (congrFun (hBM.idemp_mul j j) w) w'
    rw [ite_eq_left rfl] at hm; rw [← hm, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun v _ ↦ by rw [hEj_sym v w']
  have hE1_sym : ∀ w' : V, E i1 x w' = E i1 w' x := fun w' ↦ by
    simpa [Matrix.transpose_apply] using congrFun (congrFun (hBM.idemp_transpose i1) w') x
  have hkrein0 := kreinParam_eq_zero_of_one_eq_zero hDR.connected hd hBM i j
    (hDR.kreinParam_one_eq_zero_of_dist_gt_one hBM hd hpoly hjl)
  have hsum_sq : ∑ u : V, ∑ v : V, (M u v) ^ 2 = 0 := by
    have h1 : ∀ u v : V, (M u v) ^ 2 = ∑ w : V, ∑ w' : V,
        (E i u w * E i u w') * (E i1 x w * E i1 x w') * (E j w v * E j w' v) := by
      intro u v; rw [hM_apply u v, sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun w' _ ↦ by ring
    simp_rw [h1]
    calc ∑ u : V, ∑ v : V, ∑ w : V, ∑ w' : V,
            (E i u w * E i u w') * (E i1 x w * E i1 x w') * (E j w v * E j w' v)
        = ∑ u : V, ∑ w : V, ∑ w' : V, ∑ v : V,
            (E i u w * E i u w') * (E i1 x w * E i1 x w') * (E j w v * E j w' v) := by
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun w _ ↦ Finset.sum_comm
      _ = ∑ u : V, ∑ w : V, ∑ w' : V,
            (E i u w * E i u w') * (E i1 x w * E i1 x w') * E j w w' := by
          refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun w _ ↦
            Finset.sum_congr rfl fun w' _ ↦ ?_
          rw [← Finset.mul_sum, hEj_sq w w']
      _ = ∑ w : V, ∑ w' : V, E i1 x w * (E i w w' * E j w w') * E i1 w' x := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun w _ ↦ ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun w' _ ↦ ?_
          simp_rw [← Finset.sum_mul, hEi_sq w w']
          rw [hE1_sym w']; ring
      _ = ∑ w : V, ∑ w' : V, ∑ l : Fin (d + 1),
            (Fintype.card V : ℝ)⁻¹ * G.kreinParam d E Q i j l *
              (E i1 x w * E l w w' * E i1 w' x) := by
          refine Finset.sum_congr rfl fun w _ ↦ Finset.sum_congr rfl fun w' _ ↦ ?_
          rw [hBM.hadamard_idemp hDR i j w w', Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun l _ ↦ by ring
      _ = ∑ l : Fin (d + 1), (Fintype.card V : ℝ)⁻¹ * G.kreinParam d E Q i j l *
            ∑ w : V, ∑ w' : V, E i1 x w * E l w w' * E i1 w' x := by
          have hswap : ∀ w : V, (∑ w' : V, ∑ l : Fin (d + 1),
              (Fintype.card V : ℝ)⁻¹ * G.kreinParam d E Q i j l *
                (E i1 x w * E l w w' * E i1 w' x)) =
              ∑ l : Fin (d + 1), ∑ w' : V,
                (Fintype.card V : ℝ)⁻¹ * G.kreinParam d E Q i j l *
                  (E i1 x w * E l w w' * E i1 w' x) := fun w ↦ Finset.sum_comm
          simp_rw [hswap]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun w _ ↦ (Finset.mul_sum _ _ _).symm
      _ = ∑ l : Fin (d + 1), (Fintype.card V : ℝ)⁻¹ * G.kreinParam d E Q i j l *
            ((E i1 * E l * E i1) x x) := by
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          congr 1
          simp only [Matrix.mul_apply, Finset.sum_mul]
          exact Finset.sum_comm
      _ = (Fintype.card V : ℝ)⁻¹ * G.kreinParam d E Q i j i1 * E i1 x x := by
          rw [Finset.sum_eq_single i1]
          · rw [hBM.idemp_mul i1 i1, ite_eq_left rfl, hBM.idemp_mul i1 i1, ite_eq_left rfl]
          · intro l _ hl
            rw [hBM.idemp_mul i1 l, ite_eq_right (Ne.symm hl), Matrix.zero_mul,
              Matrix.zero_apply, mul_zero]
          · intro hm; exact (hm (Finset.mem_univ i1)).elim
      _ = 0 := by rw [show i1 = ⟨1, Nat.succ_lt_succ hd⟩ from rfl, hkrein0]; simp
  have hall := (Finset.sum_eq_zero_iff_of_nonneg fun u _ ↦
    Finset.sum_nonneg fun v _ ↦ sq_nonneg (M u v)).mp hsum_sq
  ext u v
  have hrow := (Finset.sum_eq_zero_iff_of_nonneg fun v _ ↦ sq_nonneg (M u v)).mp
    (hall u (Finset.mem_univ u)) v (Finset.mem_univ v)
  exact sq_eq_zero_iff.mp hrow

private lemma idemp_comm_tail {V : Type*} [Fintype V] {G : SimpleGraph V}
    {d : ℕ} {E : Fin (d + 1) → Matrix V V ℝ}
    {P Q : Fin (d + 1) → Fin (d + 1) → ℝ} (hBM : G.IsBoseMesnerBasis d E P Q)
    (D : Matrix V V ℝ)
    (hzero : ∀ i j : Fin (d + 1), 1 < |(i.val : ℤ) - j.val| → E i * D * E j = 0)
    (a : ℕ) (ha : a + 1 ≤ d) :
    let Ca := ∑ k : Fin (d + 1), if a < k.val then E k else 0
    D * Ca - Ca * D = E ⟨a, by omega⟩ * D * E ⟨a + 1, by omega⟩ -
      E ⟨a + 1, by omega⟩ * D * E ⟨a, by omega⟩ := by
  classical
  intro Ca
  have hsumI : ∑ i : Fin (d + 1), E i = 1 := by rw [hBM.sum_idemp, distMatrix_zero]
  have hL : D * Ca = ∑ i : Fin (d + 1), ∑ k : Fin (d + 1),
      if a < k.val then E i * D * E k else 0 := by
    calc D * Ca = (∑ i : Fin (d + 1), E i) * D * Ca := by rw [hsumI, Matrix.one_mul]
      _ = ∑ i : Fin (d + 1), E i * D * Ca := by rw [Finset.sum_mul, Finset.sum_mul]
      _ = ∑ i : Fin (d + 1), ∑ k : Fin (d + 1),
            if a < k.val then E i * D * E k else 0 := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          dsimp only [Ca]; rw [Matrix.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ ?_; split_ifs <;> simp
  have hR : Ca * D = ∑ i : Fin (d + 1), ∑ k : Fin (d + 1),
      if a < i.val then E i * D * E k else 0 := by
    calc Ca * D = Ca * D * (∑ k : Fin (d + 1), E k) := by rw [hsumI, Matrix.mul_one]
      _ = ∑ i : Fin (d + 1), (if a < i.val then E i else 0) * D *
            (∑ k : Fin (d + 1), E k) := by
          dsimp only [Ca]; rw [Finset.sum_mul, Finset.sum_mul]
      _ = ∑ i : Fin (d + 1), ∑ k : Fin (d + 1),
            if a < i.val then E i * D * E k else 0 := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Matrix.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ ?_; split_ifs <;> simp
  rw [hL, hR, ← Finset.sum_sub_distrib]
  simp_rw [← Finset.sum_sub_distrib]
  let i0 : Fin (d + 1) := ⟨a, by omega⟩
  let i1 : Fin (d + 1) := ⟨a + 1, by omega⟩
  have hi01 : i0 ≠ i1 := Fin.ne_of_val_ne (by dsimp [i0, i1]; omega)
  have hsplit : ∀ i k : Fin (d + 1),
      (if a < k.val then E i * D * E k else 0) - (if a < i.val then E i * D * E k else 0) =
      (if i = i0 ∧ k = i1 then E i0 * D * E i1 else 0) -
        (if i = i1 ∧ k = i0 then E i1 * D * E i0 else 0) := fun i k ↦ by
    by_cases hi : a < i.val <;> by_cases hk : a < k.val
    · have h1 : ¬ (i = i0 ∧ k = i1) := fun h ↦ by
        have := congrArg Fin.val h.1; dsimp only [i0] at this; omega
      have h2 : ¬ (i = i1 ∧ k = i0) := fun h ↦ by
        have := congrArg Fin.val h.2; dsimp only [i0] at this; omega
      simp [hi, hk, h1, h2]
    · have hle : k.val ≤ a := Nat.not_lt.mp hk
      by_cases hij : i.val = a + 1 ∧ k.val = a
      · have hi' : i = i1 := Fin.ext hij.1
        have hk' : k = i0 := Fin.ext hij.2
        rw [hi', hk']
        simp [i0, i1, hi01.symm]
      · have hgt : 1 < |(i.val : ℤ) - k.val| := by rw [abs_of_nonneg (by omega)]; omega
        have hz := hzero i k hgt
        have h1 : ¬ (i = i0 ∧ k = i1) := fun h ↦ by
          have := congrArg Fin.val h.1; dsimp only [i0] at this; omega
        have h2 : ¬ (i = i1 ∧ k = i0) := fun h ↦ hij
          ⟨(congrArg Fin.val h.1).trans rfl, (congrArg Fin.val h.2).trans rfl⟩
        simp [hi, hk, hz, h1, h2]
    · have hle : i.val ≤ a := Nat.not_lt.mp hi
      by_cases hij : i.val = a ∧ k.val = a + 1
      · have hi' : i = i0 := Fin.ext hij.1
        have hk' : k = i1 := Fin.ext hij.2
        rw [hi', hk']
        simp [i0, i1, hi01]
      · have hgt : 1 < |(i.val : ℤ) - k.val| := by rw [abs_of_neg (by omega)]; omega
        have hz := hzero i k hgt
        have h1 : ¬ (i = i0 ∧ k = i1) := fun h ↦ hij
          ⟨(congrArg Fin.val h.1).trans rfl, (congrArg Fin.val h.2).trans rfl⟩
        have h2 : ¬ (i = i1 ∧ k = i0) := fun h ↦ by
          have := congrArg Fin.val h.1; dsimp only [i1] at this; omega
        simp [hi, hk, hz, h1, h2]
    · have h1 : ¬ (i = i0 ∧ k = i1) := fun h ↦ by
        have := congrArg Fin.val h.2; dsimp only [i1] at this; omega
      have h2 : ¬ (i = i1 ∧ k = i0) := fun h ↦ by
        have := congrArg Fin.val h.1; dsimp only [i1] at this; omega
      simp [hi, hk, h1, h2]
  simp_rw [hsplit, Finset.sum_sub_distrib]
  have hs1 : (∑ i : Fin (d + 1), ∑ k : Fin (d + 1),
      if i = i0 ∧ k = i1 then E i0 * D * E i1 else 0) = E i0 * D * E i1 := by
    rw [Finset.sum_eq_single i0]
    · rw [Finset.sum_eq_single i1]
      · simp
      · intro k _ hk; simp [hk]
      · intro hm; exact (hm (Finset.mem_univ i1)).elim
    · intro i _ hi
      exact Finset.sum_eq_zero fun k _ ↦ by simp [hi]
    · intro hm; exact (hm (Finset.mem_univ i0)).elim
  have hs2 : (∑ i : Fin (d + 1), ∑ k : Fin (d + 1),
      if i = i1 ∧ k = i0 then E i1 * D * E i0 else 0) = E i1 * D * E i0 := by
    rw [Finset.sum_eq_single i1]
    · rw [Finset.sum_eq_single i0]
      · simp
      · intro k _ hk; simp [hk]
      · intro hm; exact (hm (Finset.mem_univ i0)).elim
    · intro i _ hi
      exact Finset.sum_eq_zero fun k _ ↦ by simp [hi]
    · intro hm; exact (hm (Finset.mem_univ i1)).elim
  rw [hs1, hs2]

private lemma distMatrix_mul_diag_sub_symm_eq {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {k d : ℕ} {arr : IntersectionArray d}
    (hDR : G.IsDistanceRegular k d arr) (hd : 0 < d)
    {E : Fin (d + 1) → Matrix V V ℝ} {P Q : Fin (d + 1) → Fin (d + 1) → ℝ}
    (hBM : G.IsBoseMesnerBasis d E P Q)
    (hpoly : ∀ j : Fin (d + 1), ∃ q : Polynomial ℝ, q.natDegree = j.val ∧
      ∀ i : Fin (d + 1), Q i j = q.eval (Q i ⟨1, Nat.succ_lt_succ hd⟩))
    {r s : ℕ} (hr : r ≤ d) (hs : s ≤ d) :
    ∃ M : Matrix V V ℝ, ∀ x : V,
      let D : Matrix V V ℝ := Matrix.of fun u v ↦
        if u = v then E ⟨1, Nat.succ_lt_succ hd⟩ x u else 0
      G.distMatrix r * D * G.distMatrix s - G.distMatrix s * D * G.distMatrix r =
        D * M - M * D := by
  let Ca : ℕ → Matrix V V ℝ := fun a ↦ ∑ m : Fin (d + 1), if a < m.val then E m else 0
  let M : Matrix V V ℝ := ∑ a : Fin (d + 1),
    if ha : a.val + 1 ≤ d then
      (P a ⟨r, Nat.lt_succ_of_le hr⟩ * P ⟨a.val + 1, by omega⟩ ⟨s, Nat.lt_succ_of_le hs⟩ -
        P ⟨a.val + 1, by omega⟩ ⟨r, Nat.lt_succ_of_le hr⟩ * P a ⟨s, Nat.lt_succ_of_le hs⟩) •
      Ca a.val
    else 0
  refine ⟨M, fun x ↦ ?_⟩
  intro D
  have hzero : ∀ i j : Fin (d + 1), 1 < |(i.val : ℤ) - j.val| → E i * D * E j = 0 :=
    fun i j hjl ↦ idemp_mul_diag_idemp_eq_zero hDR hd hBM hpoly hjl x
  have hAr := hBM.distMatrix_eq_sum ⟨r, Nat.lt_succ_of_le hr⟩
  have hAs := hBM.distMatrix_eq_sum ⟨s, Nat.lt_succ_of_le hs⟩
  change G.distMatrix (⟨r, Nat.lt_succ_of_le hr⟩ : Fin (d + 1)).val = _ at hAr
  change G.distMatrix (⟨s, Nat.lt_succ_of_le hs⟩ : Fin (d + 1)).val = _ at hAs
  have hLHS : G.distMatrix r * D * G.distMatrix s - G.distMatrix s * D * G.distMatrix r =
      ∑ i : Fin (d + 1), ∑ j : Fin (d + 1),
        (P i ⟨r, Nat.lt_succ_of_le hr⟩ * P j ⟨s, Nat.lt_succ_of_le hs⟩) •
          (E i * D * E j - E j * D * E i) := by
    rw [hAr, hAs]
    have h1 : (∑ i : Fin (d + 1), P i ⟨r, Nat.lt_succ_of_le hr⟩ • E i) * D *
        (∑ j : Fin (d + 1), P j ⟨s, Nat.lt_succ_of_le hs⟩ • E j) =
        ∑ i : Fin (d + 1), ∑ j : Fin (d + 1),
          (P i ⟨r, Nat.lt_succ_of_le hr⟩ * P j ⟨s, Nat.lt_succ_of_le hs⟩) •
            (E i * D * E j) := by
      rw [Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Matrix.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [smul_mul_assoc, smul_mul_assoc, mul_smul_comm, smul_smul]
    have h2 : (∑ j : Fin (d + 1), P j ⟨s, Nat.lt_succ_of_le hs⟩ • E j) * D *
        (∑ i : Fin (d + 1), P i ⟨r, Nat.lt_succ_of_le hr⟩ • E i) =
        ∑ i : Fin (d + 1), ∑ j : Fin (d + 1),
          (P i ⟨r, Nat.lt_succ_of_le hr⟩ * P j ⟨s, Nat.lt_succ_of_le hs⟩) •
            (E j * D * E i) := by
      rw [Finset.sum_mul, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Matrix.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [smul_mul_assoc, smul_mul_assoc, mul_smul_comm, smul_smul, mul_comm]
    rw [h1, h2, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ (smul_sub _ _ _).symm
  have hRHS : D * M - M * D = ∑ a : Fin (d + 1),
      if ha : a.val + 1 ≤ d then
        (P a ⟨r, Nat.lt_succ_of_le hr⟩ * P ⟨a.val + 1, by omega⟩ ⟨s, Nat.lt_succ_of_le hs⟩ -
          P ⟨a.val + 1, by omega⟩ ⟨r, Nat.lt_succ_of_le hr⟩ * P a ⟨s, Nat.lt_succ_of_le hs⟩) •
        (E ⟨a.val, by omega⟩ * D * E ⟨a.val + 1, by omega⟩ -
          E ⟨a.val + 1, by omega⟩ * D * E ⟨a.val, by omega⟩)
      else 0 := by
    dsimp only [M]
    rw [Matrix.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    by_cases ha : a.val + 1 ≤ d
    · simp only [ha, ↓reduceDIte]
      rw [Matrix.mul_smul, Matrix.smul_mul, ← smul_sub, idemp_comm_tail hBM D hzero a.val ha]
    · simp only [ha, ↓reduceDIte, Matrix.mul_zero, Matrix.zero_mul, sub_self]
  rw [hLHS, hRHS]
  have hterm : ∀ i j : Fin (d + 1),
      (P i ⟨r, Nat.lt_succ_of_le hr⟩ * P j ⟨s, Nat.lt_succ_of_le hs⟩) •
        (E i * D * E j - E j * D * E i) =
      (if j.val = i.val + 1 then
        (P i ⟨r, Nat.lt_succ_of_le hr⟩ * P j ⟨s, Nat.lt_succ_of_le hs⟩) •
          (E i * D * E j - E j * D * E i) else 0) +
      (if i.val = j.val + 1 then
        -(P i ⟨r, Nat.lt_succ_of_le hr⟩ * P j ⟨s, Nat.lt_succ_of_le hs⟩) •
          (E j * D * E i - E i * D * E j) else 0) := fun i j ↦ by
    split_ifs with h1 h2 h2
    · omega
    · rw [add_zero]
    · rw [zero_add, neg_smul, ← smul_neg, neg_sub]
    · by_cases heq : i = j
      · subst heq; rw [sub_self, smul_zero, add_zero]
      · have hgt : 1 < |(i.val : ℤ) - j.val| := by
          have hne : i.val ≠ j.val := fun h ↦ heq (Fin.ext h)
          rcases Nat.lt_or_gt_of_ne hne with h | h
          · rw [abs_of_neg (by omega)]; omega
          · rw [abs_of_nonneg (by omega)]; omega
        have hgt' : 1 < |(j.val : ℤ) - i.val| := by rw [abs_sub_comm]; exact hgt
        rw [hzero i j hgt, hzero j i hgt', sub_self, smul_zero, add_zero]
  have hLHS_split : (∑ i : Fin (d + 1), ∑ j : Fin (d + 1),
      (P i ⟨r, Nat.lt_succ_of_le hr⟩ * P j ⟨s, Nat.lt_succ_of_le hs⟩) •
        (E i * D * E j - E j * D * E i)) =
      (∑ i : Fin (d + 1), ∑ j : Fin (d + 1),
        if j.val = i.val + 1 then
          (P i ⟨r, Nat.lt_succ_of_le hr⟩ * P j ⟨s, Nat.lt_succ_of_le hs⟩) •
            (E i * D * E j - E j * D * E i) else 0) +
      (∑ i : Fin (d + 1), ∑ j : Fin (d + 1),
        if i.val = j.val + 1 then
          -(P i ⟨r, Nat.lt_succ_of_le hr⟩ * P j ⟨s, Nat.lt_succ_of_le hs⟩) •
            (E j * D * E i - E i * D * E j) else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ hterm i j
  rw [hLHS_split]
  have hpart1 : (∑ i : Fin (d + 1), ∑ j : Fin (d + 1),
      if j.val = i.val + 1 then
        (P i ⟨r, Nat.lt_succ_of_le hr⟩ * P j ⟨s, Nat.lt_succ_of_le hs⟩) •
          (E i * D * E j - E j * D * E i) else 0) =
      ∑ a : Fin (d + 1), if ha : a.val + 1 ≤ d then
        (P a ⟨r, Nat.lt_succ_of_le hr⟩ * P ⟨a.val + 1, by omega⟩ ⟨s, Nat.lt_succ_of_le hs⟩) •
          (E ⟨a.val, by omega⟩ * D * E ⟨a.val + 1, by omega⟩ -
            E ⟨a.val + 1, by omega⟩ * D * E ⟨a.val, by omega⟩) else 0 := by
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    by_cases ha : a.val + 1 ≤ d
    · simp only [ha, ↓reduceDIte]
      rw [Finset.sum_eq_single ⟨a.val + 1, by omega⟩]
      · simp
      · intro j _ hj
        exact ite_eq_right fun heq ↦ absurd (Fin.ext heq) hj
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    · simp only [ha, ↓reduceDIte]
      exact Finset.sum_eq_zero fun j _ ↦
        ite_eq_right fun heq ↦ absurd j.isLt (by omega)
  have hpart2 : (∑ i : Fin (d + 1), ∑ j : Fin (d + 1),
      if i.val = j.val + 1 then
        -(P i ⟨r, Nat.lt_succ_of_le hr⟩ * P j ⟨s, Nat.lt_succ_of_le hs⟩) •
          (E j * D * E i - E i * D * E j) else 0) =
      ∑ a : Fin (d + 1), if ha : a.val + 1 ≤ d then
        -(P ⟨a.val + 1, by omega⟩ ⟨r, Nat.lt_succ_of_le hr⟩ * P a ⟨s, Nat.lt_succ_of_le hs⟩) •
          (E ⟨a.val, by omega⟩ * D * E ⟨a.val + 1, by omega⟩ -
            E ⟨a.val + 1, by omega⟩ * D * E ⟨a.val, by omega⟩) else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    by_cases ha : a.val + 1 ≤ d
    · simp only [ha, ↓reduceDIte]
      rw [Finset.sum_eq_single ⟨a.val + 1, by omega⟩]
      · simp
      · intro i _ hi
        exact ite_eq_right fun heq ↦ absurd (Fin.ext heq) hi
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    · simp only [ha, ↓reduceDIte]
      exact Finset.sum_eq_zero fun i _ ↦
        ite_eq_right fun heq ↦ absurd i.isLt (by omega)
  rw [hpart1, hpart2, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  by_cases ha : a.val + 1 ≤ d
  · simp only [ha, ↓reduceDIte]
    rw [sub_smul, neg_smul]; exact (sub_eq_add_neg _ _).symm
  · simp only [ha, ↓reduceDIte, add_zero]

private lemma idemp_one_apply {V : Type*} [Finite V] {G : SimpleGraph V}
    {d : ℕ} (hconn : G.Connected) (hdiam : G.diam = d) (hd : 0 < d)
    {E : Fin (d + 1) → Matrix V V ℝ} {θ : Fin (d + 1) → ℝ}
    (hE1 : E ⟨1, Nat.succ_lt_succ hd⟩ = ∑ i : Fin (d + 1), θ i • G.distMatrix i.val)
    (u v : V) :
    E ⟨1, Nat.succ_lt_succ hd⟩ u v =
      θ ⟨G.dist u v, Nat.lt_succ_of_le (hdiam ▸ hconn.dist_le_diam_of_finite u v)⟩ := by
  rw [hE1, Matrix.sum_apply]
  have hed : G.edist u v = (G.dist u v : ℕ∞) := (hconn u v).coe_dist_eq_edist.symm
  let idx : Fin (d + 1) :=
    ⟨G.dist u v, Nat.lt_succ_of_le (hdiam ▸ hconn.dist_le_diam_of_finite u v)⟩
  rw [Finset.sum_eq_single idx]
  · simp [idx, distMatrix_apply_of_edist_eq hed]
  · intro i _ hi
    have hne : G.edist u v ≠ (i.val : ℕ∞) := by
      rw [hed]; intro heq; exact hi (Fin.ext (Nat.cast_injective heq).symm)
    simp [distMatrix_apply_of_edist_ne hne]
  · intro hm; exact (hm (Finset.mem_univ idx)).elim

private lemma distMatrix_mul_diag_distMatrix_apply {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {d : ℕ} (hconn : G.Connected) (hdiam : G.diam = d)
    (hd : 0 < d) {E : Fin (d + 1) → Matrix V V ℝ} {θ : Fin (d + 1) → ℝ}
    (hE1 : E ⟨1, Nat.succ_lt_succ hd⟩ = ∑ i : Fin (d + 1), θ i • G.distMatrix i.val)
    (r s : ℕ) (u v x : V) :
    let D : Matrix V V ℝ := Matrix.of fun a b ↦
      if a = b then E ⟨1, Nat.succ_lt_succ hd⟩ x a else 0
    (G.distMatrix r * D * G.distMatrix s) u v =
      ∑ w ∈ G.distSphereFinset u r ∩ G.distSphereFinset v s,
        θ ⟨G.dist x w, Nat.lt_succ_of_le (hdiam ▸ hconn.dist_le_diam_of_finite x w)⟩ := by
  intro D
  have hrow : ∀ w : V, (G.distMatrix r * D) u w =
      G.distMatrix r u w * E ⟨1, Nat.succ_lt_succ hd⟩ x w := fun w ↦ by
    rw [Matrix.mul_apply, Finset.sum_eq_single w]
    · simp [D]
    · intro z _ hzw; simp [D, hzw]
    · intro hm; exact (hm (Finset.mem_univ w)).elim
  have hsummand : ∀ w : V,
      G.distMatrix r u w * E ⟨1, Nat.succ_lt_succ hd⟩ x w * G.distMatrix s w v =
        if w ∈ G.distSphereFinset u r ∩ G.distSphereFinset v s then
          θ ⟨G.dist x w, Nat.lt_succ_of_le (hdiam ▸ hconn.dist_le_diam_of_finite x w)⟩
        else 0 := fun w ↦ by
    by_cases hw : w ∈ G.distSphereFinset u r ∩ G.distSphereFinset v s
    · simp only [hw, ↓reduceIte]
      rw [Finset.mem_inter, mem_distSphereFinset, mem_distSphereFinset] at hw
      have hw2 : G.edist w v = (s : ℕ∞) := SimpleGraph.edist_comm.trans hw.2
      rw [distMatrix_apply_of_edist_eq hw.1, distMatrix_apply_of_edist_eq hw2, one_mul, mul_one,
        idemp_one_apply hconn hdiam hd hE1 x w]
    · simp only [hw, ↓reduceIte]
      rw [Finset.mem_inter, mem_distSphereFinset, mem_distSphereFinset, not_and_or] at hw
      rcases hw with h1 | h2
      · rw [distMatrix_apply_of_edist_ne h1, zero_mul, zero_mul]
      · have h2' : G.edist w v ≠ (s : ℕ∞) := by rwa [SimpleGraph.edist_comm]
        rw [distMatrix_apply_of_edist_ne h2', mul_zero]
  rw [Matrix.mul_apply]
  simp_rw [hrow, hsummand]
  rw [← Finset.sum_filter (s := Finset.univ)
    (p := fun w ↦ w ∈ G.distSphereFinset u r ∩ G.distSphereFinset v s)]
  congr 1; ext w; simp

private lemma isQSequence_injective {V : Type*} [Fintype V] {G : SimpleGraph V}
    {d : ℕ} {θ : Fin (d + 1) → ℝ} (hd : 0 < d) (hθ : IsQSequence G d θ) :
    Function.Injective θ := by
  have hdef := hθ; rw [isQSequence_def] at hdef
  rcases hdef with ⟨hconn, hdiam, E, Q, hord, hE1⟩
  rw [qPolynomialOrdering_def] at hord
  rcases hord with ⟨hne, htr, horth, hsum, hE0, hExp, hpoly⟩
  obtain ⟨P, hBM⟩ := IsBoseMesnerBasis.exists_of_idemp hconn hdiam E Q hne htr horth hsum hE0 hExp
  have _ : Nonempty V := hconn.nonempty
  have hcard_ne : (Fintype.card V : ℝ) ≠ 0 := (Nat.cast_pos.mpr Fintype.card_pos).ne'
  have hE1' : E ⟨1, Nat.succ_lt_succ hd⟩ = ∑ i : Fin (d + 1), θ i • G.distMatrix i.val := by
    have hidx : (⟨min 1 d, Nat.lt_succ_of_le (Nat.min_le_right 1 d)⟩ : Fin (d + 1)) =
        ⟨1, Nat.succ_lt_succ hd⟩ := Fin.ext (Nat.min_eq_left (by omega))
    rwa [hidx] at hE1
  intro i₁ i₂ heq
  have hq1 : Q i₁ ⟨1, Nat.succ_lt_succ hd⟩ = Q i₂ ⟨1, Nat.succ_lt_succ hd⟩ := by
    have h1 := eq_div_card_of_distMatrix hconn hdiam hE1' (hExp ⟨1, Nat.succ_lt_succ hd⟩) i₁
    have h2 := eq_div_card_of_distMatrix hconn hdiam hE1' (hExp ⟨1, Nat.succ_lt_succ hd⟩) i₂
    exact (div_left_inj₀ hcard_ne).mp (by rw [← h1, ← h2, heq])
  have hrow : ∀ j : Fin (d + 1), Q i₁ j = Q i₂ j := fun j ↦ by
    obtain ⟨q, _, hq⟩ := hpoly hd j
    rw [hq i₁, hq i₂, hq1]
  have hm1 := hBM.Q_mul_P i₁ i₁
  have hm2 := hBM.Q_mul_P i₂ i₁
  rw [ite_eq_left rfl] at hm1
  simp_rw [← hrow] at hm2
  rw [hm1] at hm2
  by_contra hne_i
  rw [ite_eq_right (Ne.symm hne_i)] at hm2
  exact hcard_ne hm2

/-- **Terwilliger's Balanced-Set Identity** for $Q$-sequences of finite distance-regular graphs:
for any $u, v, x \in V$ and $r, s \le d$,
$$ (\theta_0 - \theta_{\mathrm{dist}(u, v)}) \left(
    \sum_{w \in D_r^s(u, v)} \theta_{\mathrm{dist}(x, w)}
    - \sum_{w \in D_s^r(u, v)} \theta_{\mathrm{dist}(x, w)} \right)
  = p_{r, s}^{\mathrm{dist}(u, v)} (\theta_r - \theta_s)
    (\theta_{\mathrm{dist}(x, u)} - \theta_{\mathrm{dist}(x, v)}). $$ -/
theorem IsQSequence.terwilliger_balanced_eq {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {k d : ℕ} {arr : IntersectionArray d}
    {θ : Fin (d + 1) → ℝ} (hDR : G.IsDistanceRegular k d arr) (hd : 0 < d)
    (hθ : IsQSequence G d θ) {u v x : V} {r s : ℕ} (hr : r ≤ d) (hs : s ≤ d) :
    (θ 0 - θ ⟨G.dist u v, Nat.lt_succ_of_le (hDR.diam_eq ▸
      hDR.connected.dist_le_diam_of_finite u v)⟩) *
      ((∑ w ∈ G.distSphereFinset u r ∩ G.distSphereFinset v s,
          θ ⟨G.dist x w, Nat.lt_succ_of_le (hDR.diam_eq ▸
            hDR.connected.dist_le_diam_of_finite x w)⟩) -
       (∑ w ∈ G.distSphereFinset u s ∩ G.distSphereFinset v r,
          θ ⟨G.dist x w, Nat.lt_succ_of_le (hDR.diam_eq ▸
            hDR.connected.dist_le_diam_of_finite x w)⟩)) =
      (G.commonSphereCount u v r s : ℝ) *
        (θ ⟨r, Nat.lt_succ_of_le hr⟩ - θ ⟨s, Nat.lt_succ_of_le hs⟩) *
        (θ ⟨G.dist x u, Nat.lt_succ_of_le (hDR.diam_eq ▸
            hDR.connected.dist_le_diam_of_finite x u)⟩ -
         θ ⟨G.dist x v, Nat.lt_succ_of_le (hDR.diam_eq ▸
            hDR.connected.dist_le_diam_of_finite x v)⟩) := by
  have hdef := hθ; rw [isQSequence_def] at hdef
  rcases hdef with ⟨hconn, hdiam, E, Q, hord, hE1⟩
  rw [qPolynomialOrdering_def] at hord
  rcases hord with ⟨hne, htr, horth, hsum, hE0, hExp, hpoly⟩
  obtain ⟨P, hBM⟩ := IsBoseMesnerBasis.exists_of_idemp hconn hdiam E Q hne htr horth hsum hE0 hExp
  have hE1' : E ⟨1, Nat.succ_lt_succ hd⟩ = ∑ i : Fin (d + 1), θ i • G.distMatrix i.val := by
    have hidx : (⟨min 1 d, Nat.lt_succ_of_le (Nat.min_le_right 1 d)⟩ : Fin (d + 1)) =
        ⟨1, Nat.succ_lt_succ hd⟩ := Fin.ext (Nat.min_eq_left (by omega))
    rwa [hidx] at hE1
  obtain ⟨M, hM⟩ := distMatrix_mul_diag_sub_symm_eq hDR hd hBM (hpoly hd) hr hs
  have hcomm_at : ∀ z : V,
      (∑ w ∈ G.distSphereFinset u r ∩ G.distSphereFinset v s,
          θ ⟨G.dist z w, Nat.lt_succ_of_le (hdiam ▸ hconn.dist_le_diam_of_finite z w)⟩) -
        (∑ w ∈ G.distSphereFinset u s ∩ G.distSphereFinset v r,
          θ ⟨G.dist z w, Nat.lt_succ_of_le (hdiam ▸ hconn.dist_le_diam_of_finite z w)⟩) =
        M u v * (θ ⟨G.dist z u, Nat.lt_succ_of_le (hdiam ▸ hconn.dist_le_diam_of_finite z u)⟩ -
          θ ⟨G.dist z v, Nat.lt_succ_of_le (hdiam ▸ hconn.dist_le_diam_of_finite z v)⟩) :=
    fun z ↦ by
      let D : Matrix V V ℝ := Matrix.of fun a b ↦
        if a = b then E ⟨1, Nat.succ_lt_succ hd⟩ z a else 0
      have hz := congrFun (congrFun (hM z :
        G.distMatrix r * D * G.distMatrix s - G.distMatrix s * D * G.distMatrix r =
          D * M - M * D) u) v
      rw [Matrix.sub_apply, Matrix.sub_apply,
        distMatrix_mul_diag_distMatrix_apply hconn hdiam hd hE1' r s u v z,
        distMatrix_mul_diag_distMatrix_apply hconn hdiam hd hE1' s r u v z] at hz
      have hDM : (Matrix.of (fun a b ↦
          if a = b then E ⟨1, Nat.succ_lt_succ hd⟩ z a else 0) * M) u v =
          E ⟨1, Nat.succ_lt_succ hd⟩ z u * M u v := by
        rw [Matrix.mul_apply, Finset.sum_eq_single u]
        · simp
        · intro b _ hbu; simp [Ne.symm hbu]
        · intro hm; exact (hm (Finset.mem_univ u)).elim
      have hMD : (M * Matrix.of (fun a b ↦
          if a = b then E ⟨1, Nat.succ_lt_succ hd⟩ z a else 0)) u v =
          M u v * E ⟨1, Nat.succ_lt_succ hd⟩ z v := by
        rw [Matrix.mul_apply, Finset.sum_eq_single v]
        · simp
        · intro b _ hbv; simp [hbv]
        · intro hm; exact (hm (Finset.mem_univ v)).elim
      rw [hDM, hMD, idemp_one_apply hconn hdiam hd hE1' z u,
        idemp_one_apply hconn hdiam hd hE1' z v] at hz
      linarith
  have hAtU := hcomm_at u
  have hcard_eq : (G.distSphereFinset u s ∩ G.distSphereFinset v r).card =
      (G.distSphereFinset u r ∩ G.distSphereFinset v s).card := by
    have huv_comm : G.distMatrix r * G.distMatrix s = G.distMatrix s * G.distMatrix r := by
      have hm1 := hDR.distMatrix_mul hr hs
      have hsym : (∑ h ∈ Finset.range (d + 1),
          (arr.intersectionNumberQ k h r s : ℝ) • G.distMatrix h).transpose =
          ∑ h ∈ Finset.range (d + 1), (arr.intersectionNumberQ k h r s : ℝ) • G.distMatrix h := by
        simp [Matrix.transpose_sum, Matrix.transpose_smul, distMatrix_transpose]
      have htr1 :
          (G.distMatrix r * G.distMatrix s).transpose = G.distMatrix r * G.distMatrix s := by
        rw [hm1]; exact hsym
      rw [Matrix.transpose_mul, distMatrix_transpose, distMatrix_transpose] at htr1
      exact htr1.symm
    have happly := congrFun (congrFun huv_comm u) v
    rw [distMatrix_mul_apply, distMatrix_mul_apply] at happly
    have hcast : ∀ a b : ℕ, (Finset.univ.filter fun w : V ↦
        G.edist u w = (a : ℕ∞) ∧ G.edist w v = (b : ℕ∞)).card =
        (G.distSphereFinset u a ∩ G.distSphereFinset v b).card := fun a b ↦ by
      congr 1; ext w
      simp [mem_distSphereFinset, edist_comm]
    rw [hcast r s, hcast s r] at happly
    exact (Nat.cast_injective (R := ℝ) happly).symm
  have hcommon : (G.distSphereFinset u r ∩ G.distSphereFinset v s).card =
      G.commonSphereCount u v r s := by
    rw [commonSphereCount_def, ← coe_distSphereFinset, ← coe_distSphereFinset,
      ← Finset.coe_inter, Set.ncard_coe_finset]
  have hsum1 : (∑ w ∈ G.distSphereFinset u r ∩ G.distSphereFinset v s,
      θ ⟨G.dist u w, Nat.lt_succ_of_le (hdiam ▸ hconn.dist_le_diam_of_finite u w)⟩) =
      (G.commonSphereCount u v r s : ℝ) * θ ⟨r, Nat.lt_succ_of_le hr⟩ := by
    have hconst : ∀ w ∈ G.distSphereFinset u r ∩ G.distSphereFinset v s,
        θ ⟨G.dist u w, Nat.lt_succ_of_le (hdiam ▸ hconn.dist_le_diam_of_finite u w)⟩ =
          θ ⟨r, Nat.lt_succ_of_le hr⟩ := fun w hw ↦ by
      rw [Finset.mem_inter, hconn.mem_distSphereFinset_iff] at hw
      exact congrArg θ (Fin.ext hw.1)
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, hcommon]
  have hsum2 : (∑ w ∈ G.distSphereFinset u s ∩ G.distSphereFinset v r,
      θ ⟨G.dist u w, Nat.lt_succ_of_le (hdiam ▸ hconn.dist_le_diam_of_finite u w)⟩) =
      (G.commonSphereCount u v r s : ℝ) * θ ⟨s, Nat.lt_succ_of_le hs⟩ := by
    have hconst : ∀ w ∈ G.distSphereFinset u s ∩ G.distSphereFinset v r,
        θ ⟨G.dist u w, Nat.lt_succ_of_le (hdiam ▸ hconn.dist_le_diam_of_finite u w)⟩ =
          θ ⟨s, Nat.lt_succ_of_le hs⟩ := fun w hw ↦ by
      rw [Finset.mem_inter, hconn.mem_distSphereFinset_iff] at hw
      exact congrArg θ (Fin.ext hw.1)
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, hcard_eq, hcommon]
  have h0u : (⟨G.dist u u, Nat.lt_succ_of_le (hdiam ▸ hconn.dist_le_diam_of_finite u u)⟩ :
      Fin (d + 1)) = 0 := Fin.ext (by simp)
  rw [hsum1, hsum2, h0u] at hAtU
  have hx := hcomm_at x
  calc (θ 0 - θ ⟨G.dist u v, _⟩) * _
      = (θ 0 - θ ⟨G.dist u v, _⟩) *
          (M u v * (θ ⟨G.dist x u, _⟩ - θ ⟨G.dist x v, _⟩)) := by rw [hx]
    _ = (M u v * (θ 0 - θ ⟨G.dist u v, _⟩)) * (θ ⟨G.dist x u, _⟩ - θ ⟨G.dist x v, _⟩) := by
        ring
    _ = ((G.commonSphereCount u v r s : ℝ) * θ ⟨r, _⟩ -
          (G.commonSphereCount u v r s : ℝ) * θ ⟨s, _⟩) *
          (θ ⟨G.dist x u, _⟩ - θ ⟨G.dist x v, _⟩) := by rw [← hAtU]
    _ = (G.commonSphereCount u v r s : ℝ) * (θ ⟨r, _⟩ - θ ⟨s, _⟩) *
          (θ ⟨G.dist x u, _⟩ - θ ⟨G.dist x v, _⟩) := by ring

/-- Specialization of Terwilliger's balanced-set identity to $(r, s) = (1, 2)$ and
$\mathrm{dist}(u, v) = 3$:
$$ \sum_{w \in D_1^2(u, v)} \theta_{\mathrm{dist}(x, w)}
    - \sum_{w \in D_2^1(u, v)} \theta_{\mathrm{dist}(x, w)}
  = c_3 \lambda (\theta_{\mathrm{dist}(x, u)} - \theta_{\mathrm{dist}(x, v)}). $$ -/
theorem IsQSequence.terwilliger_balanced_one_two {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {k d : ℕ} {arr : IntersectionArray d}
    {θ : Fin (d + 1) → ℝ} {lam : ℝ} (hDR : G.IsDistanceRegular k d arr) (hd : 3 ≤ d)
    (hθ : IsQSequence G d θ) (hrec : SatisfiesLeonardRecurrence d θ lam)
    {u v : V} (huv : G.dist u v = 3) (x : V) :
    (∑ w ∈ G.distSphereFinset u 1 ∩ G.distSphereFinset v 2,
        θ ⟨G.dist x w, Nat.lt_succ_of_le (hDR.diam_eq ▸
          hDR.connected.dist_le_diam_of_finite x w)⟩) -
      (∑ w ∈ G.distSphereFinset u 2 ∩ G.distSphereFinset v 1,
        θ ⟨G.dist x w, Nat.lt_succ_of_le (hDR.diam_eq ▸
          hDR.connected.dist_le_diam_of_finite x w)⟩) =
      (arr.cVal 3 : ℝ) * lam *
        (θ ⟨G.dist x u, Nat.lt_succ_of_le (hDR.diam_eq ▸
            hDR.connected.dist_le_diam_of_finite x u)⟩ -
         θ ⟨G.dist x v, Nat.lt_succ_of_le (hDR.diam_eq ▸
            hDR.connected.dist_le_diam_of_finite x v)⟩) := by
  have hbal := IsQSequence.terwilliger_balanced_eq hDR (by omega) hθ (u := u) (v := v) (x := x)
    (r := 1) (s := 2) (by omega) (by omega)
  have h03_ne : θ 0 - θ ⟨3, Nat.lt_succ_of_le hd⟩ ≠ 0 :=
    sub_ne_zero.mpr ((isQSequence_injective (by omega) hθ).ne (Fin.ne_of_val_ne (by norm_num)))
  have h12 : θ ⟨1, by omega⟩ - θ ⟨2, by omega⟩ =
      lam * (θ 0 - θ ⟨3, Nat.lt_succ_of_le hd⟩) := by
    simpa using hrec.2 3 le_rfl hd
  have hcomm : G.commonSphereCount u v 1 2 = arr.cVal 3 := by
    have hns : G.commonSphereCount u v 1 2 = G.neighborSphereCount v u 2 := by
      rw [commonSphereCount_def, neighborSphereCount_def]
      congr 1; ext w
      simp only [Set.mem_inter_iff, mem_distSphere, mem_neighborSet]
      constructor
      · rintro ⟨hwu, hwv⟩
        refine ⟨?_, hwv⟩
        rw [← (hDR.connected u w).coe_dist_eq_edist] at hwu
        exact (dist_eq_one_iff_adj).mp (Nat.cast_injective hwu)
      · rintro ⟨hwu, hwv⟩
        refine ⟨?_, hwv⟩
        rw [← (hDR.connected u w).coe_dist_eq_edist, (dist_eq_one_iff_adj).mpr hwu]
    rw [hns, hDR.cVal_spec (l := 3) (by omega) (SimpleGraph.dist_comm.trans huv)]
  have huv_fin : (⟨G.dist u v, Nat.lt_succ_of_le (hDR.diam_eq ▸
      hDR.connected.dist_le_diam_of_finite u v)⟩ : Fin (d + 1)) =
      ⟨3, Nat.lt_succ_of_le hd⟩ := Fin.ext huv
  rw [huv_fin, hcomm, h12] at hbal
  exact mul_left_cancel₀ h03_ne (by linear_combination hbal)

end TerwilligerBalancedSet

/-! ### 2. Sphere-Intersection Counts -/

section SphereIntersection

/-- In a finite distance-regular graph, for any `u, v` with `G.dist u v = 3`, the sphere
intersection `D_1^2(u, v)` has cardinality `arr.cVal 3`. -/
theorem IsDistanceRegular.card_distSphereFinset_inter_one_two {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} {k d : ℕ} {arr : IntersectionArray d}
    (hDR : G.IsDistanceRegular k d arr) {u v : V} (huv : G.dist u v = 3) :
    (G.distSphereFinset u 1 ∩ G.distSphereFinset v 2).card = arr.cVal 3 := by
  have hcommon : (G.distSphereFinset u 1 ∩ G.distSphereFinset v 2).card =
      G.commonSphereCount u v 1 2 := by
    rw [commonSphereCount_def, ← coe_distSphereFinset, ← coe_distSphereFinset,
      ← Finset.coe_inter, Set.ncard_coe_finset]
  have hns : G.commonSphereCount u v 1 2 = G.neighborSphereCount v u 2 := by
    rw [commonSphereCount_def, neighborSphereCount_def]
    congr 1; ext w
    simp only [Set.mem_inter_iff, mem_distSphere, mem_neighborSet]
    constructor
    · rintro ⟨hwu, hwv⟩
      refine ⟨?_, hwv⟩
      rw [← (hDR.connected u w).coe_dist_eq_edist] at hwu
      exact (dist_eq_one_iff_adj).mp (Nat.cast_injective hwu)
    · rintro ⟨hwu, hwv⟩
      refine ⟨?_, hwv⟩
      rw [← (hDR.connected u w).coe_dist_eq_edist, (dist_eq_one_iff_adj).mpr hwu]
  rw [hcommon, hns, hDR.cVal_spec (l := 3) (by omega) (SimpleGraph.dist_comm.trans huv)]

/-- In a finite distance-regular graph, for any `u, v` with `G.dist u v = 3`, the sphere
intersection `D_2^1(u, v)` has cardinality `arr.cVal 3`. -/
theorem IsDistanceRegular.card_distSphereFinset_inter_two_one {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} {k d : ℕ} {arr : IntersectionArray d}
    (hDR : G.IsDistanceRegular k d arr) {u v : V} (huv : G.dist u v = 3) :
    (G.distSphereFinset u 2 ∩ G.distSphereFinset v 1).card = arr.cVal 3 := by
  rw [Finset.inter_comm]
  exact hDR.card_distSphereFinset_inter_one_two (SimpleGraph.dist_comm.trans huv)

end SphereIntersection

/-! ### 3. Algebraic Characterizations of Palindromic Leonard Extensions -/

section LeonardExtensionEquiv

private lemma extendQSequence_mirror_step {d D : ℕ} (hD : D = 2 * d ∨ D = 2 * d + 1)
    (θ : Fin (d + 1) → ℝ) {lam : ℝ}
    (hstep : ∀ j : ℕ, 3 ≤ j → j ≤ d + 1 →
      ∀ (h0 : j - 2 < D + 1) (h1 : j - 1 < D + 1) (h2 : j - 3 < D + 1) (h3 : j < D + 1),
      extendQSequence d D hD θ ⟨j - 2, h0⟩ - extendQSequence d D hD θ ⟨j - 1, h1⟩ =
        lam * (extendQSequence d D hD θ ⟨j - 3, h2⟩ - extendQSequence d D hD θ ⟨j, h3⟩))
    {i : ℕ} (hi_ge : d + 2 ≤ i) (hi_le : i ≤ D) (hmir : D + 3 - i ≤ d + 1)
    (h0 : i - 2 < D + 1) (h1 : i - 1 < D + 1) (h2 : i - 3 < D + 1) (h3 : i < D + 1) :
    extendQSequence d D hD θ ⟨i - 2, h0⟩ - extendQSequence d D hD θ ⟨i - 1, h1⟩ =
      lam * (extendQSequence d D hD θ ⟨i - 3, h2⟩ - extendQSequence d D hD θ ⟨i, h3⟩) := by
  let j := D + 3 - i
  have hDd : 2 * d ≤ D := by rcases hD with rfl | rfl <;> omega
  have hj := hstep j (by omega) hmir (by omega) (by omega) (by omega) (by omega)
  have s0 : extendQSequence d D hD θ ⟨j - 2, by omega⟩ =
      extendQSequence d D hD θ ⟨i - 1, h1⟩ :=
    (congrArg (extendQSequence d D hD θ) (Fin.ext (by dsimp only [j]; omega))).trans
      (extendQSequence_symm d D hD θ ⟨i - 1, h1⟩)
  have s1 : extendQSequence d D hD θ ⟨j - 1, by omega⟩ =
      extendQSequence d D hD θ ⟨i - 2, h0⟩ :=
    (congrArg (extendQSequence d D hD θ) (Fin.ext (by dsimp only [j]; omega))).trans
      (extendQSequence_symm d D hD θ ⟨i - 2, h0⟩)
  have s2 : extendQSequence d D hD θ ⟨j - 3, by omega⟩ =
      extendQSequence d D hD θ ⟨i, h3⟩ :=
    (congrArg (extendQSequence d D hD θ) (Fin.ext (by dsimp only [j]; omega))).trans
      (extendQSequence_symm d D hD θ ⟨i, h3⟩)
  have s3 : extendQSequence d D hD θ ⟨j, by omega⟩ =
      extendQSequence d D hD θ ⟨i - 3, h2⟩ :=
    (congrArg (extendQSequence d D hD θ) (Fin.ext (by dsimp only [j]; omega))).trans
      (extendQSequence_symm d D hD θ ⟨i - 3, h2⟩)
  rw [s0, s1, s2, s3] at hj
  linarith

/-- Given `SatisfiesLeonardRecurrence d θ lam` for `3 ≤ d`, the symmetric extension
`extendQSequence d (2 * d) (Or.inl rfl) θ` satisfies the Leonard recurrence if and only if the
single boundary equation at `i = d + 1` holds. -/
theorem satisfiesLeonardRecurrence_extend_two_mul_iff {d : ℕ} (hd : 3 ≤ d)
    {θ : Fin (d + 1) → ℝ} {lam : ℝ} (hrec : SatisfiesLeonardRecurrence d θ lam) :
    SatisfiesLeonardRecurrence (2 * d) (extendQSequence d (2 * d) (Or.inl rfl) θ) lam ↔
      θ ⟨d - 1, by omega⟩ - θ ⟨d, by omega⟩ =
        lam * (θ ⟨d - 2, by omega⟩ - θ ⟨d - 1, by omega⟩) := by
  rw [satisfiesLeonardRecurrence_def]
  constructor
  · intro ⟨_, h⟩
    have hd1 := h (d + 1) (by omega) (by omega)
    rw [extendQSequence_of_le _ _ _ _ ⟨d + 1 - 2, by omega⟩ (by dsimp only; omega),
      extendQSequence_of_le _ _ _ _ ⟨d + 1 - 1, by omega⟩ (by dsimp only; omega),
      extendQSequence_of_le _ _ _ _ ⟨d + 1 - 3, by omega⟩ (by dsimp only; omega),
      extendQSequence_of_gt _ _ _ _ ⟨d + 1, by omega⟩ (by dsimp only; omega)] at hd1
    have i0 : (⟨d + 1 - 2, by omega⟩ : Fin (d + 1)) = ⟨d - 1, by omega⟩ :=
      Fin.ext (by dsimp only; omega)
    have i1 : (⟨d + 1 - 1, by omega⟩ : Fin (d + 1)) = ⟨d, by omega⟩ :=
      Fin.ext (by dsimp only; omega)
    have i2 : (⟨d + 1 - 3, by omega⟩ : Fin (d + 1)) = ⟨d - 2, by omega⟩ :=
      Fin.ext (by dsimp only; omega)
    have i3 : (⟨2 * d - (d + 1), by omega⟩ : Fin (d + 1)) = ⟨d - 1, by omega⟩ :=
      Fin.ext (by dsimp only; omega)
    rwa [i0, i1, i2, i3] at hd1
  · intro heq
    refine ⟨hrec.ne_zero, ?_⟩
    have hstep : ∀ j : ℕ, 3 ≤ j → j ≤ d + 1 →
        ∀ (h0 : j - 2 < 2 * d + 1) (h1 : j - 1 < 2 * d + 1)
          (h2 : j - 3 < 2 * d + 1) (h3 : j < 2 * d + 1),
        extendQSequence d (2 * d) (Or.inl rfl) θ ⟨j - 2, h0⟩ -
          extendQSequence d (2 * d) (Or.inl rfl) θ ⟨j - 1, h1⟩ =
        lam * (extendQSequence d (2 * d) (Or.inl rfl) θ ⟨j - 3, h2⟩ -
          extendQSequence d (2 * d) (Or.inl rfl) θ ⟨j, h3⟩) := by
      intro j hj3 hjd1 h0 h1 h2 h3
      by_cases hjd : j ≤ d
      · rw [extendQSequence_of_le _ _ _ _ ⟨j - 2, h0⟩ (by dsimp only; omega),
          extendQSequence_of_le _ _ _ _ ⟨j - 1, h1⟩ (by dsimp only; omega),
          extendQSequence_of_le _ _ _ _ ⟨j - 3, h2⟩ (by dsimp only; omega),
          extendQSequence_of_le _ _ _ _ ⟨j, h3⟩ (by dsimp only; omega)]
        exact hrec.2 j hj3 hjd
      · obtain rfl : j = d + 1 := by omega
        rw [extendQSequence_of_le _ _ _ _ ⟨d + 1 - 2, h0⟩ (by dsimp only; omega),
          extendQSequence_of_le _ _ _ _ ⟨d + 1 - 1, h1⟩ (by dsimp only; omega),
          extendQSequence_of_le _ _ _ _ ⟨d + 1 - 3, h2⟩ (by dsimp only; omega),
          extendQSequence_of_gt _ _ _ _ ⟨d + 1, h3⟩ (by dsimp only; omega)]
        have i0 : (⟨d + 1 - 2, by omega⟩ : Fin (d + 1)) = ⟨d - 1, by omega⟩ :=
          Fin.ext (by dsimp only; omega)
        have i1 : (⟨d + 1 - 1, by omega⟩ : Fin (d + 1)) = ⟨d, by omega⟩ :=
          Fin.ext (by dsimp only; omega)
        have i2 : (⟨d + 1 - 3, by omega⟩ : Fin (d + 1)) = ⟨d - 2, by omega⟩ :=
          Fin.ext (by dsimp only; omega)
        have i3 : (⟨2 * d - (d + 1), by omega⟩ : Fin (d + 1)) = ⟨d - 1, by omega⟩ :=
          Fin.ext (by dsimp only; omega)
        rwa [i0, i1, i2, i3]
    intro i hi3 hi2d
    by_cases hid1 : i ≤ d + 1
    · exact hstep i hi3 hid1 (by omega) (by omega) (by omega) (by omega)
    · exact extendQSequence_mirror_step (Or.inl rfl) θ hstep (by omega) hi2d (by omega)
        (by omega) (by omega) (by omega) (by omega)

/-- Given `SatisfiesLeonardRecurrence d θ lam` for `3 ≤ d`, the symmetric extension
`extendQSequence d (2 * d + 1) (Or.inr rfl) θ` satisfies the Leonard recurrence if and only if the
single boundary equation at `i = d + 1` holds. -/
theorem satisfiesLeonardRecurrence_extend_two_mul_add_one_iff {d : ℕ} (hd : 3 ≤ d)
    {θ : Fin (d + 1) → ℝ} {lam : ℝ} (hrec : SatisfiesLeonardRecurrence d θ lam) :
    SatisfiesLeonardRecurrence (2 * d + 1)
        (extendQSequence d (2 * d + 1) (Or.inr rfl) θ) lam ↔
      θ ⟨d - 1, by omega⟩ - θ ⟨d, by omega⟩ =
        lam * (θ ⟨d - 2, by omega⟩ - θ ⟨d, by omega⟩) := by
  rw [satisfiesLeonardRecurrence_def]
  constructor
  · intro ⟨_, h⟩
    have hd1 := h (d + 1) (by omega) (by omega)
    rw [extendQSequence_of_le _ _ _ _ ⟨d + 1 - 2, by omega⟩ (by dsimp only; omega),
      extendQSequence_of_le _ _ _ _ ⟨d + 1 - 1, by omega⟩ (by dsimp only; omega),
      extendQSequence_of_le _ _ _ _ ⟨d + 1 - 3, by omega⟩ (by dsimp only; omega),
      extendQSequence_of_gt _ _ _ _ ⟨d + 1, by omega⟩ (by dsimp only; omega)] at hd1
    have i0 : (⟨d + 1 - 2, by omega⟩ : Fin (d + 1)) = ⟨d - 1, by omega⟩ :=
      Fin.ext (by dsimp only; omega)
    have i1 : (⟨d + 1 - 1, by omega⟩ : Fin (d + 1)) = ⟨d, by omega⟩ :=
      Fin.ext (by dsimp only; omega)
    have i2 : (⟨d + 1 - 3, by omega⟩ : Fin (d + 1)) = ⟨d - 2, by omega⟩ :=
      Fin.ext (by dsimp only; omega)
    have i3 : (⟨2 * d + 1 - (d + 1), by omega⟩ : Fin (d + 1)) = ⟨d, by omega⟩ :=
      Fin.ext (by dsimp only; omega)
    rwa [i0, i1, i2, i3] at hd1
  · intro heq
    refine ⟨hrec.ne_zero, ?_⟩
    have hstep : ∀ j : ℕ, 3 ≤ j → j ≤ d + 1 →
        ∀ (h0 : j - 2 < 2 * d + 1 + 1) (h1 : j - 1 < 2 * d + 1 + 1)
          (h2 : j - 3 < 2 * d + 1 + 1) (h3 : j < 2 * d + 1 + 1),
        extendQSequence d (2 * d + 1) (Or.inr rfl) θ ⟨j - 2, h0⟩ -
          extendQSequence d (2 * d + 1) (Or.inr rfl) θ ⟨j - 1, h1⟩ =
        lam * (extendQSequence d (2 * d + 1) (Or.inr rfl) θ ⟨j - 3, h2⟩ -
          extendQSequence d (2 * d + 1) (Or.inr rfl) θ ⟨j, h3⟩) := by
      intro j hj3 hjd1 h0 h1 h2 h3
      by_cases hjd : j ≤ d
      · rw [extendQSequence_of_le _ _ _ _ ⟨j - 2, h0⟩ (by dsimp only; omega),
          extendQSequence_of_le _ _ _ _ ⟨j - 1, h1⟩ (by dsimp only; omega),
          extendQSequence_of_le _ _ _ _ ⟨j - 3, h2⟩ (by dsimp only; omega),
          extendQSequence_of_le _ _ _ _ ⟨j, h3⟩ (by dsimp only; omega)]
        exact hrec.2 j hj3 hjd
      · obtain rfl : j = d + 1 := by omega
        rw [extendQSequence_of_le _ _ _ _ ⟨d + 1 - 2, h0⟩ (by dsimp only; omega),
          extendQSequence_of_le _ _ _ _ ⟨d + 1 - 1, h1⟩ (by dsimp only; omega),
          extendQSequence_of_le _ _ _ _ ⟨d + 1 - 3, h2⟩ (by dsimp only; omega),
          extendQSequence_of_gt _ _ _ _ ⟨d + 1, h3⟩ (by dsimp only; omega)]
        have i0 : (⟨d + 1 - 2, by omega⟩ : Fin (d + 1)) = ⟨d - 1, by omega⟩ :=
          Fin.ext (by dsimp only; omega)
        have i1 : (⟨d + 1 - 1, by omega⟩ : Fin (d + 1)) = ⟨d, by omega⟩ :=
          Fin.ext (by dsimp only; omega)
        have i2 : (⟨d + 1 - 3, by omega⟩ : Fin (d + 1)) = ⟨d - 2, by omega⟩ :=
          Fin.ext (by dsimp only; omega)
        have i3 : (⟨2 * d + 1 - (d + 1), by omega⟩ : Fin (d + 1)) = ⟨d, by omega⟩ :=
          Fin.ext (by dsimp only; omega)
        rwa [i0, i1, i2, i3]
    intro i hi3 hi2d1
    by_cases hid1 : i ≤ d + 1
    · exact hstep i hi3 hid1 (by omega) (by omega) (by omega) (by omega)
    · by_cases hid2 : i = d + 2
      · subst hid2
        rw [extendQSequence_of_le _ _ _ _ ⟨d + 2 - 2, by omega⟩ (by dsimp only; omega),
          extendQSequence_of_gt _ _ _ _ ⟨d + 2 - 1, by omega⟩ (by dsimp only; omega),
          extendQSequence_of_le _ _ _ _ ⟨d + 2 - 3, by omega⟩ (by dsimp only; omega),
          extendQSequence_of_gt _ _ _ _ ⟨d + 2, by omega⟩ (by dsimp only; omega)]
        have i0 : (⟨d + 2 - 2, by omega⟩ : Fin (d + 1)) = ⟨d, by omega⟩ :=
          Fin.ext (by dsimp only; omega)
        have i1 : (⟨2 * d + 1 - (d + 2 - 1), by omega⟩ : Fin (d + 1)) = ⟨d, by omega⟩ :=
          Fin.ext (by dsimp only; omega)
        have i2 : (⟨d + 2 - 3, by omega⟩ : Fin (d + 1)) = ⟨d - 1, by omega⟩ :=
          Fin.ext (by dsimp only; omega)
        have i3 : (⟨2 * d + 1 - (d + 2), by omega⟩ : Fin (d + 1)) = ⟨d - 1, by omega⟩ :=
          Fin.ext (by dsimp only; omega)
        rw [i0, i1, i2, i3, sub_self, sub_self, mul_zero]
      · exact extendQSequence_mirror_step (Or.inr rfl) θ hstep (by omega) hi2d1 (by omega)
          (by omega) (by omega) (by omega) (by omega)

end LeonardExtensionEquiv

end SimpleGraph

end
