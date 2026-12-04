module

public import PaperLib.RepresentationTheory.BanachPropertyT.SLRealRigidity

import Mathlib.Data.Int.GCD
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.ModularGroup

/-!
# Poly-Logarithmic Word-Length Bounds in `SL(n, ℤ)` (`3 ≤ n`)

This module proves under standard Lean axioms, without appealing to Carter--Keller bounded
generation or
Linnik's theorem, that for every `n ≥ 3`, every matrix `γ ∈ SL(n, ℤ)` factors as a product of
at most `C * (Nat.log 2 (‖γ‖₁ + 2) + 1) ^ 5` unit elementary transvections `e_{ij}(±1)` (`i ≠ j`).
Consequently, every affine isometric cocycle of `Dynamics.specialLinearIntSubgroup n` grows at
most poly-logarithmically in the matrix `L¹`-norm.

## Main declarations

- `BanachPropertyT.exists_polylog_unitTransvection_list_slInt`
- `BanachPropertyT.norm_cocycle_slInt_le`
- `BanachPropertyT.exists_polylog_unitTransvection_list_sl3Int`
- `BanachPropertyT.unbounded_unitTransvection_length_slInt`
-/

public section

open Filter Function
open scoped Matrix MatrixGroups commutatorElement

namespace BanachPropertyT

section PolyLogWordLength

private def matL1 {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) : ℕ :=
  ∑ i : Fin n, ∑ j : Fin n, (A i j).natAbs

private lemma matL1_mul_le {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℤ) :
    matL1 (A * B) ≤ matL1 A * matL1 B := by
  dsimp only [matL1]
  calc ∑ i : Fin n, ∑ j : Fin n, ((A * B) i j).natAbs
      ≤ ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, (A i k).natAbs * (B k j).natAbs := by
        refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
        rw [Matrix.mul_apply]
        refine (Int.natAbs_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
        rw [Int.natAbs_mul]
    _ = ∑ i : Fin n, ∑ k : Fin n, (A i k).natAbs * ∑ j : Fin n, (B k j).natAbs := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun k _ ↦ (Finset.mul_sum _ _ _).symm
    _ ≤ ∑ i : Fin n, ∑ k : Fin n, (A i k).natAbs * ∑ r : Fin n, ∑ j : Fin n, (B r j).natAbs := by
        refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun k _ ↦
          Nat.mul_le_mul_left _
            (Finset.single_le_sum (f := fun r ↦ ∑ j : Fin n, (B r j).natAbs)
              (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ k))
    _ = (∑ i : Fin n, ∑ k : Fin n, (A i k).natAbs) *
          ∑ r : Fin n, ∑ j : Fin n, (B r j).natAbs := by
        simp_rw [← Finset.sum_mul]

private lemma matL1_add_le {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℤ) :
    matL1 (A + B) ≤ matL1 A + matL1 B := by
  dsimp only [matL1]
  calc ∑ i : Fin n, ∑ j : Fin n, (A i j + B i j).natAbs
      ≤ ∑ i : Fin n, ∑ j : Fin n, ((A i j).natAbs + (B i j).natAbs) :=
        Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ Int.natAbs_add_le _ _
    _ = matL1 A + matL1 B := by simp only [Finset.sum_add_distrib]; rfl

private lemma matL1_single_le {n : ℕ} (a b : Fin n) (c : ℤ) :
    matL1 (Matrix.single a b c) ≤ c.natAbs := by
  dsimp only [matL1]
  calc ∑ i : Fin n, ∑ j : Fin n, (Matrix.single a b c i j).natAbs
      = ∑ i : Fin n, (if i = a then c.natAbs else 0) :=
        Finset.sum_congr rfl fun i _ ↦ by
          rw [Finset.sum_eq_single b (fun j _ hjb ↦ by simp [hjb.symm])
            (fun hb ↦ False.elim (hb (Finset.mem_univ b)))]
          by_cases h : i = a <;> simp [h, Ne.symm]
    _ ≤ c.natAbs := by simp [Finset.sum_ite_eq']

private def logB (x : ℕ) : ℕ := Nat.log 2 (x + 2) + 1

private lemma one_le_logB (x : ℕ) : 1 ≤ logB x := Nat.le_add_left 1 _

private lemma logB_mono {x y : ℕ} (hxy : x ≤ y) : logB x ≤ logB y :=
  Nat.add_le_add_right (Nat.log_mono_right (Nat.add_le_add_right hxy 2)) 1

private lemma logB_poly_bound (K D m : ℕ) :
    logB (K * (m + 2) ^ D) ≤ (D + 2) * (logB K + logB m) := by
  have hm_lt := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (m + 2)
  have hK_lt := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (K + 2)
  have h1K := one_le_logB K
  have h1m := one_le_logB m
  have hpow : K * (m + 2) ^ D + 2 ≤ 2 ^ (logB K + D * logB m + 1) := by
    have hK_le : K ≤ 2 ^ logB K := by dsimp only [logB]; omega
    have h2 : K * (m + 2) ^ D ≤ 2 ^ logB K * (2 ^ logB m) ^ D :=
      Nat.mul_le_mul hK_le (Nat.pow_le_pow_left hm_lt.le D)
    have hK2 : 2 ≤ 2 ^ logB K := by simpa using Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) h1K
    have hm1 : 1 ≤ (2 ^ logB m) ^ D := Nat.one_le_pow _ _ (by norm_num)
    have h3 : 2 ≤ 2 ^ logB K * (2 ^ logB m) ^ D := by nlinarith
    calc K * (m + 2) ^ D + 2 ≤ 2 ^ logB K * (2 ^ logB m) ^ D + 2 ^ logB K * (2 ^ logB m) ^ D :=
          by omega
      _ = 2 * (2 ^ logB K * 2 ^ (D * logB m)) := by rw [← pow_mul, mul_comm (logB m)]; ring
      _ = 2 ^ (logB K + D * logB m + 1) := by rw [← pow_add, ← pow_succ']
  have hlt : K * (m + 2) ^ D + 2 < 2 ^ (logB K + D * logB m + 2) :=
    lt_of_le_of_lt hpow (Nat.pow_lt_pow_right (by norm_num) (by omega))
  have hle : Nat.log 2 (K * (m + 2) ^ D + 2) ≤ logB K + D * logB m + 1 :=
    Nat.lt_succ_iff.mp ((Nat.log_lt_iff_lt_pow (by norm_num) (by omega)).mpr hlt)
  dsimp only [logB] at hle h1K h1m ⊢; nlinarith

private def IsElemProd {n : ℕ} (L : ℕ) (g : Matrix.SpecialLinearGroup (Fin n) ℤ) : Prop :=
  ∃ ts : List (Matrix.SpecialLinearGroup (Fin n) ℤ), ts.length ≤ L ∧
    (∀ t ∈ ts, ∃ (i j : Fin n) (hij : i ≠ j) (s : Bool),
      t = Matrix.SpecialLinearGroup.transvection hij (if s then 1 else -1)) ∧ g = ts.prod

private lemma isElemProd_mono {n : ℕ} {L₁ L₂ : ℕ} {g : Matrix.SpecialLinearGroup (Fin n) ℤ}
    (hL : L₁ ≤ L₂) (hg : IsElemProd L₁ g) : IsElemProd L₂ g :=
  let ⟨ts, hlen, hmem, heq⟩ := hg; ⟨ts, hlen.trans hL, hmem, heq⟩

private lemma isElemProd_one {n : ℕ} : IsElemProd 0 (1 : Matrix.SpecialLinearGroup (Fin n) ℤ) :=
  ⟨[], le_rfl, fun _ h ↦ by simp at h, rfl⟩

private lemma isElemProd_mul {n : ℕ} {L₁ L₂ : ℕ} {g₁ g₂ : Matrix.SpecialLinearGroup (Fin n) ℤ}
    (h₁ : IsElemProd L₁ g₁) (h₂ : IsElemProd L₂ g₂) : IsElemProd (L₁ + L₂) (g₁ * g₂) := by
  rcases h₁ with ⟨ts₁, hlen₁, hmem₁, rfl⟩; rcases h₂ with ⟨ts₂, hlen₂, hmem₂, rfl⟩
  refine ⟨ts₁ ++ ts₂, by simp; omega, fun t ht ↦ ?_, by simp⟩
  rcases List.mem_append.mp ht with ht | ht <;> [exact hmem₁ t ht; exact hmem₂ t ht]

private lemma isElemProd_inv {n : ℕ} {L : ℕ} {g : Matrix.SpecialLinearGroup (Fin n) ℤ}
    (hg : IsElemProd L g) : IsElemProd L g⁻¹ := by
  rcases hg with ⟨ts, hlen, hmem, rfl⟩
  refine ⟨ts.reverse.map Inv.inv, by simp [hlen], fun t ht ↦ ?_, by
    rw [List.prod_inv_reverse, List.map_reverse]⟩
  obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ht
  obtain ⟨i, j, hij, s, rfl⟩ := hmem u (List.mem_reverse.mp hu)
  refine ⟨i, j, hij, !s, inv_eq_of_mul_eq_one_right ?_⟩
  rw [← Matrix.SpecialLinearGroup.transvection_add]; cases s <;> simp

private lemma isElemProd_commutator {n : ℕ} {L₁ L₂ : ℕ}
    {g₁ g₂ : Matrix.SpecialLinearGroup (Fin n) ℤ}
    (h₁ : IsElemProd L₁ g₁) (h₂ : IsElemProd L₂ g₂) :
    IsElemProd (2 * L₁ + 2 * L₂) ⁅g₁, g₂⁆ := by
  rw [commutatorElement_def]
  exact isElemProd_mono (by omega)
    (isElemProd_mul (isElemProd_mul (isElemProd_mul h₁ h₂) (isElemProd_inv h₁)) (isElemProd_inv h₂))

private lemma isElemProd_transvection_nat_le {n : ℕ} {i j : Fin n} (hij : i ≠ j) (m : ℕ) :
    IsElemProd m (Matrix.SpecialLinearGroup.transvection hij (m : ℤ)) := by
  induction m with
  | zero => simpa using isElemProd_one
  | succ m ih =>
    have h1 : IsElemProd 1 (Matrix.SpecialLinearGroup.transvection hij (1 : ℤ)) :=
      ⟨[Matrix.SpecialLinearGroup.transvection hij 1], le_rfl,
        fun t ht ↦ ⟨i, j, hij, true, by simpa using ht⟩, by simp⟩
    have heq : Matrix.SpecialLinearGroup.transvection hij ((m + 1 : ℕ) : ℤ) =
        Matrix.SpecialLinearGroup.transvection hij (m : ℤ) *
          Matrix.SpecialLinearGroup.transvection hij 1 := by
      rw [← Matrix.SpecialLinearGroup.transvection_add]; push_cast; rfl
    rw [heq]; exact isElemProd_mul ih h1

private lemma logB_step_transvection {x m a : ℕ} (ha : 16 ≤ a) (ha2 : a * a ≤ m) (hx : x ≤ a + 2) :
    3 * logB x ≤ 2 * logB m := by
  have h1 : 4 * (x + 2) ^ 3 ≤ (m + 2) ^ 2 := by
    have hxa : 4 * (x + 2) ≤ 5 * a := by omega
    have hpow : (4 * (x + 2)) ^ 3 ≤ (5 * a) ^ 3 := Nat.pow_le_pow_left hxa 3
    have ha4 : 4 * (5 * a) ^ 3 ≤ 64 * a ^ 4 := by
      have h16 : 16 * a ^ 3 ≤ a ^ 4 := by
        calc 16 * a ^ 3 ≤ a * a ^ 3 := Nat.mul_le_mul_right _ ha
          _ = a ^ 4 := by ring
      calc 4 * (5 * a) ^ 3 = 500 * a ^ 3 := by ring
        _ ≤ 64 * (16 * a ^ 3) := by omega
        _ ≤ 64 * a ^ 4 := Nat.mul_le_mul_left 64 h16
    have hm4 : a ^ 4 ≤ (m + 2) ^ 2 := by
      have hma : a ^ 2 ≤ m + 2 := by nlinarith
      calc a ^ 4 = (a ^ 2) ^ 2 := by ring
        _ ≤ (m + 2) ^ 2 := Nat.pow_le_pow_left hma 2
    have h4 : 64 * (4 * (x + 2) ^ 3) = 4 * (4 * (x + 2)) ^ 3 := by ring
    nlinarith
  have hpow2 : 2 ^ (3 * Nat.log 2 (x + 2) + 2) < 2 ^ (2 * Nat.log 2 (m + 2) + 2) := by
    have hx_le : 2 ^ Nat.log 2 (x + 2) ≤ x + 2 := Nat.pow_log_le_self 2 (by omega)
    have hm_lt : m + 2 < 2 ^ (Nat.log 2 (m + 2) + 1) :=
      Nat.lt_pow_succ_log_self (by norm_num) (m + 2)
    calc 2 ^ (3 * Nat.log 2 (x + 2) + 2)
        = 4 * (2 ^ Nat.log 2 (x + 2)) ^ 3 := by
          rw [pow_add, mul_comm 3, pow_mul, mul_comm]; norm_num
      _ ≤ 4 * (x + 2) ^ 3 := Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left hx_le 3)
      _ ≤ (m + 2) ^ 2 := h1
      _ < (2 ^ (Nat.log 2 (m + 2) + 1)) ^ 2 := Nat.pow_lt_pow_left hm_lt (by norm_num)
      _ = 2 ^ (2 * Nat.log 2 (m + 2) + 2) := by rw [← pow_mul]; congr 1; omega
  have hlt : 3 * Nat.log 2 (x + 2) + 2 < 2 * Nat.log 2 (m + 2) + 2 :=
    (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp hpow2
  dsimp only [logB]; omega

private lemma isElemProd_transvection_nat {n : ℕ} (hn : 3 ≤ n) (m : ℕ) :
    ∀ {i j : Fin n} (hij : i ≠ j),
      IsElemProd (256 * logB m ^ 4) (Matrix.SpecialLinearGroup.transvection hij (m : ℤ)) := by
  induction m using Nat.strongRecOn with
  | _ m ih =>
  intro i j hij
  by_cases hm : m < 256
  · have hpow : 1 ≤ logB m ^ 4 := Nat.one_le_pow 4 _ (one_le_logB m)
    exact isElemProd_mono (by nlinarith) (isElemProd_transvection_nat_le hij m)
  · have hm_ge : 256 ≤ m := by omega
    let a := Nat.sqrt m
    have ha16 : 16 ≤ a := Nat.le_sqrt.mpr (by omega)
    have ha_le : a * a ≤ m := Nat.sqrt_le m
    have hm_lt : m < (a + 1) * (a + 1) := Nat.lt_succ_sqrt m
    let q := m / a
    let r := m % a
    have hq_le : q ≤ a + 2 := Nat.lt_succ_iff.mp (Nat.div_lt_of_lt_mul (by nlinarith))
    have hr_lt : r < a := Nat.mod_lt m (by omega)
    have ha_lt_m : a < m := by nlinarith
    have hq_lt_m : q < m := by nlinarith
    have hr_lt_m : r < m := lt_of_lt_of_le hr_lt ha_lt_m.le
    obtain ⟨k, hki, hkj⟩ : ∃ k : Fin n, i ≠ k ∧ k ≠ j := by
      have hcard : 2 < (Finset.univ : Finset (Fin n)).card := by simp; omega
      obtain ⟨k, hk⟩ := Finset.exists_mem_ne (s := (Finset.univ.erase i)) (by
        rw [Finset.card_erase_of_mem (Finset.mem_univ i)]; omega) j
      exact ⟨k, (Finset.mem_erase.mp hk.1).1.symm, hk.2⟩
    have hdecomp : Matrix.SpecialLinearGroup.transvection hij (m : ℤ) =
        ⁅Matrix.SpecialLinearGroup.transvection hki (a : ℤ),
          Matrix.SpecialLinearGroup.transvection hkj (q : ℤ)⁆ *
        Matrix.SpecialLinearGroup.transvection hij (r : ℤ) := by
      rw [Matrix.SpecialLinearGroup.commutatorElement_transvection hki hkj hij,
        ← Matrix.SpecialLinearGroup.transvection_add]
      congr 1
      have hdm : (a : ℤ) * (q : ℤ) + (r : ℤ) = (m : ℤ) := by
        exact_mod_cast Nat.div_add_mod m a
      exact hdm.symm
    rw [hdecomp]
    have hstep := isElemProd_mul
      (isElemProd_commutator (ih a ha_lt_m hki) (ih q hq_lt_m hkj)) (ih r hr_lt_m hij)
    have hp4 : ∀ x, x ≤ a + 2 → 81 * logB x ^ 4 ≤ 16 * logB m ^ 4 := fun x hx ↦ by
      have h1 : (3 * logB x) ^ 4 ≤ (2 * logB m) ^ 4 :=
        Nat.pow_le_pow_left (logB_step_transvection ha16 ha_le hx) 4
      linarith
    have hlen : 2 * (256 * logB a ^ 4) + 2 * (256 * logB q ^ 4) + 256 * logB r ^ 4 ≤
        256 * logB m ^ 4 := by
      have hpa := hp4 a (by omega)
      have hpq := hp4 q hq_le
      have hpr := hp4 r (by omega)
      have h81 : 81 * (2 * (256 * logB a ^ 4) + 2 * (256 * logB q ^ 4) + 256 * logB r ^ 4) ≤
          80 * (256 * logB m ^ 4) := by
        calc 81 * (2 * (256 * logB a ^ 4) + 2 * (256 * logB q ^ 4) + 256 * logB r ^ 4)
            = 512 * (81 * logB a ^ 4) + 512 * (81 * logB q ^ 4) + 256 * (81 * logB r ^ 4) := by
              ring
          _ ≤ 512 * (16 * logB m ^ 4) + 512 * (16 * logB m ^ 4) + 256 * (16 * logB m ^ 4) := by
              gcongr
          _ = 80 * (256 * logB m ^ 4) := by ring
      omega
    exact isElemProd_mono hlen hstep

private lemma isElemProd_transvection_int {n : ℕ} (hn : 3 ≤ n) {i j : Fin n} (hij : i ≠ j)
    (c : ℤ) : IsElemProd (256 * logB c.natAbs ^ 4)
      (Matrix.SpecialLinearGroup.transvection hij c) := by
  by_cases hc : 0 ≤ c
  · have hcast : (c.natAbs : ℤ) = c := Int.natAbs_of_nonneg hc
    simpa [hcast] using isElemProd_transvection_nat hn c.natAbs hij
  · have hinv : Matrix.SpecialLinearGroup.transvection hij c =
        (Matrix.SpecialLinearGroup.transvection hij (c.natAbs : ℤ))⁻¹ := by
      refine (inv_eq_of_mul_eq_one_right ?_).symm
      rw [← Matrix.SpecialLinearGroup.transvection_add]
      have hsum : (c.natAbs : ℤ) + c = 0 := by omega
      rw [hsum, Matrix.SpecialLinearGroup.transvection_coeff_zero]
    rw [hinv]
    exact isElemProd_inv (isElemProd_transvection_nat hn c.natAbs hij)

private lemma int_halving_quotient {a b : ℤ} (hb : b ≠ 0) (hle : b.natAbs ≤ a.natAbs) :
    ∃ q : ℤ, q.natAbs ≤ 2 * a.natAbs ∧ 2 * (a - q * b).natAbs ≤ a.natAbs ∧
      (a - q * b).natAbs < b.natAbs := by
  let r0 := a % b
  have hr0_nn : 0 ≤ r0 := Int.emod_nonneg a hb
  have hr0_lt : r0 < |b| := by
    dsimp only [r0]; rw [← Int.emod_abs]; exact Int.emod_lt_of_pos a (abs_pos.mpr hb)
  have hq_bound : ∀ q : ℤ, 2 * (a - q * b).natAbs ≤ a.natAbs → q.natAbs ≤ 2 * a.natAbs := by
    intro q hq
    have hqb : q.natAbs * b.natAbs ≤ 2 * a.natAbs := by
      rw [← Int.natAbs_mul, show q * b = a - (a - q * b) by ring]
      have := Int.natAbs_sub_le a (a - q * b); omega
    exact le_trans (Nat.le_mul_of_pos_right _ (Int.natAbs_pos.mpr hb)) hqb
  by_cases h2 : 2 * r0.natAbs ≤ b.natAbs
  · have heq : a - (a / b) * b = r0 := by have := Int.mul_ediv_add_emod a b; linarith
    have hhalf : 2 * (a - (a / b) * b).natAbs ≤ a.natAbs := by rw [heq]; omega
    exact ⟨a / b, hq_bound _ hhalf, hhalf, by rw [heq]; omega⟩
  · let q := if 0 < b then a / b + 1 else a / b - 1
    have heq : a - q * b = r0 - |b| := by
      have hdm := Int.mul_ediv_add_emod a b
      dsimp only [q]; split_ifs with hbp
      · rw [abs_of_pos hbp]; linarith
      · rw [abs_of_neg (lt_of_le_of_ne (not_lt.mp hbp) hb)]; linarith
    rw [Int.abs_eq_natAbs] at heq hr0_lt
    have hhalf : 2 * (a - q * b).natAbs ≤ a.natAbs := by rw [heq]; omega
    exact ⟨q, hq_bound q hhalf, hhalf, by rw [heq]; omega⟩

private lemma matL1_mul_transvection01 (B : Matrix (Fin 2) (Fin 2) ℤ) (c : ℤ) :
    matL1 (B * (Matrix.SpecialLinearGroup.transvection (by decide : (0 : Fin 2) ≠ 1) c).1) ≤
      (1 + c.natAbs) * matL1 B := by
  simp only [matL1, Fin.sum_univ_two, Matrix.mul_apply, Matrix.SpecialLinearGroup.transvection_coe,
    Matrix.add_apply, Matrix.one_apply, Matrix.single_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte,
    mul_one, mul_zero, add_zero, zero_add, and_self, and_true, and_false]
  have h0 : (B 0 0 * c + B 0 1).natAbs ≤ c.natAbs * (B 0 0).natAbs + (B 0 1).natAbs := by
    simpa [Int.natAbs_mul, mul_comm] using Int.natAbs_add_le (B 0 0 * c) (B 0 1)
  have h1 : (B 1 0 * c + B 1 1).natAbs ≤ c.natAbs * (B 1 0).natAbs + (B 1 1).natAbs := by
    simpa [Int.natAbs_mul, mul_comm] using Int.natAbs_add_le (B 1 0 * c) (B 1 1)
  have hle : (B 0 1).natAbs + (B 1 1).natAbs ≤
      (1 + c.natAbs) * ((B 0 1).natAbs + (B 1 1).natAbs) := Nat.le_mul_of_pos_left _ (by omega)
  nlinarith

private lemma matL1_mul_transvection10 (B : Matrix (Fin 2) (Fin 2) ℤ) (c : ℤ) :
    matL1 (B * (Matrix.SpecialLinearGroup.transvection (by decide : (1 : Fin 2) ≠ 0) c).1) ≤
      (1 + c.natAbs) * matL1 B := by
  simp only [matL1, Fin.sum_univ_two, Matrix.mul_apply, Matrix.SpecialLinearGroup.transvection_coe,
    Matrix.add_apply, Matrix.one_apply, Matrix.single_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte,
    mul_one, mul_zero, add_zero, zero_add, and_self, and_true, and_false]
  have h0 : (B 0 0 + B 0 1 * c).natAbs ≤ (B 0 0).natAbs + c.natAbs * (B 0 1).natAbs := by
    simpa [Int.natAbs_mul, mul_comm] using Int.natAbs_add_le (B 0 0) (B 0 1 * c)
  have h1 : (B 1 0 + B 1 1 * c).natAbs ≤ (B 1 0).natAbs + c.natAbs * (B 1 1).natAbs := by
    simpa [Int.natAbs_mul, mul_comm] using Int.natAbs_add_le (B 1 0) (B 1 1 * c)
  have hle : (B 0 0).natAbs + (B 1 0).natAbs ≤
      (1 + c.natAbs) * ((B 0 0).natAbs + (B 1 0).natAbs) := Nat.le_mul_of_pos_left _ (by omega)
  nlinarith

private def evalSL2 : List (Bool × ℤ) → Matrix.SpecialLinearGroup (Fin 2) ℤ
  | [] => 1
  | (b, c) :: rest =>
    (if b then Matrix.SpecialLinearGroup.transvection (by decide : (0 : Fin 2) ≠ 1) c
     else Matrix.SpecialLinearGroup.transvection (by decide : (1 : Fin 2) ≠ 0) c) * evalSL2 rest

private lemma evalSL2_append (l₁ l₂ : List (Bool × ℤ)) :
    evalSL2 (l₁ ++ l₂) = evalSL2 l₁ * evalSL2 l₂ := by
  induction l₁ with
  | nil => simp [evalSL2]
  | cons a l₁ ih => simp [evalSL2, ih, mul_assoc]

private lemma euclid_sl2_bound_aux (N : ℕ) :
    ∀ x y : ℤ, (2 * x.natAbs + 1) * (2 * y.natAbs + 1) ≤ N →
      x ≠ 0 ∨ y ≠ 0 →
      ∃ (ts : List (Bool × ℤ)) (T : ℕ),
        ((evalSL2 ts).1.mulVec ![x, y]) 1 = 0 ∧
        (3 : ℕ) ^ T ≤ ((2 * x.natAbs + 1) * (2 * y.natAbs + 1)) ^ 4 ∧
        matL1 (evalSL2 ts).1 ≤ 4 * 3 ^ T * max x.natAbs y.natAbs ∧
        ts.length ≤ T + 3 ∧
        (∀ p ∈ ts, p.2.natAbs ≤ 2 * (x.natAbs + y.natAbs) + 1) := by
  induction N using Nat.strongRecOn with
  | _ N ih =>
  intro x y hN hxy
  by_cases hy0 : y = 0
  · subst hy0
    have hx0 : x ≠ 0 := hxy.resolve_right (by simp)
    refine ⟨[], 0, by simp [evalSL2, Matrix.mulVec, dotProduct, Fin.sum_univ_two],
      Nat.one_le_pow 4 _ (Nat.succ_pos _), ?_, by simp, fun _ h ↦ by simp at h⟩
    have hx1 : 1 ≤ x.natAbs := Int.natAbs_pos.mpr hx0
    have hL1 : matL1 (1 : Matrix (Fin 2) (Fin 2) ℤ) = 2 := by
      simp [matL1, Fin.sum_univ_two, Matrix.one_apply]
    simp [evalSL2, hL1]; omega
  by_cases hx0 : x = 0
  · subst hx0
    have hS : (ModularGroup.S : SL(2, ℤ)) =
        evalSL2 [(true, -1), (false, 1), (true, -1)] := by
      apply Subtype.ext; ext i j
      fin_cases i <;> fin_cases j <;> simp [evalSL2, ModularGroup.coe_S,
        Matrix.SpecialLinearGroup.transvection_coe, Matrix.mul_apply, Fin.sum_univ_two]
    refine ⟨[(true, -1), (false, 1), (true, -1)], 0, ?_,
      Nat.one_le_pow 4 _ (Nat.succ_pos _), ?_, by simp, ?_⟩
    · rw [← hS]; simp [ModularGroup.coe_S, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    · have hy1 : 1 ≤ y.natAbs := Int.natAbs_pos.mpr hy0
      have hL1 : matL1 (ModularGroup.S : SL(2, ℤ)).1 = 2 := by
        simp [matL1, ModularGroup.coe_S, Fin.sum_univ_two]
      rw [← hS, hL1]; simp; omega
    · intro p hp
      rcases List.mem_cons.mp hp with rfl | hp
      · simp
      · rcases List.mem_cons.mp hp with rfl | hp
        · simp
        · have hp' : p = (true, -1) := by simpa using hp
          simp [hp']
  have hx1 : 1 ≤ x.natAbs := Int.natAbs_pos.mpr hx0
  have hy1 : 1 ≤ y.natAbs := Int.natAbs_pos.mpr hy0
  have hpow_step : ∀ (T' u' u v : ℕ), 3 * u' ≤ 2 * u →
      3 ^ T' ≤ (u' * v) ^ 4 → 3 ^ (T' + 1) ≤ (u * v) ^ 4 := fun T' u' u v h3 h4 ↦ by
    have h81 : 81 * (u' * v) ^ 4 ≤ 16 * (u * v) ^ 4 := by
      calc 81 * (u' * v) ^ 4 = ((3 * u') * v) ^ 4 := by ring
        _ ≤ ((2 * u) * v) ^ 4 := Nat.pow_le_pow_left (Nat.mul_le_mul_right v h3) 4
        _ = 16 * (u * v) ^ 4 := by ring
    have h48 : 16 * (3 * (u' * v) ^ 4) ≤ 16 * (u * v) ^ 4 := by omega
    have hle : 3 * (u' * v) ^ 4 ≤ (u * v) ^ 4 := Nat.le_of_mul_le_mul_left h48 (by norm_num)
    calc 3 ^ (T' + 1) = 3 * 3 ^ T' := by ring
      _ ≤ 3 * (u' * v) ^ 4 := Nat.mul_le_mul_left 3 h4
      _ ≤ (u * v) ^ 4 := hle
  by_cases hle : y.natAbs ≤ x.natAbs
  · obtain ⟨q, hq_le, hhalf, hrem⟩ := int_halving_quotient hy0 hle
    let x' := x - q * y
    let T₀ := Matrix.SpecialLinearGroup.transvection (by decide : (0 : Fin 2) ≠ 1) (-q)
    have hx'_lt : 2 * x'.natAbs + 1 < 2 * x.natAbs + 1 := by omega
    have hN' : (2 * x'.natAbs + 1) * (2 * y.natAbs + 1) < N :=
      lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hx'_lt (by omega)) hN
    obtain ⟨ts', T', hE'_vec, hE'_T, hE'_L1, hts'_len, hts'_mem⟩ :=
      ih _ hN' x' y le_rfl (Or.inr hy0)
    have heval : evalSL2 (ts' ++ [(true, -q)]) = evalSL2 ts' * T₀ := by
      rw [evalSL2_append]; simp [evalSL2, T₀]
    refine ⟨ts' ++ [(true, -q)], T' + 1, ?_, ?_, ?_, by simp; omega, ?_⟩
    · rw [heval, Matrix.SpecialLinearGroup.coe_mul, ← Matrix.mulVec_mulVec]
      have hvec : T₀.1.mulVec ![x, y] = ![x', y] := by
        ext i; fin_cases i <;> simp [T₀, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
          Matrix.SpecialLinearGroup.transvection_coe, Matrix.single_apply, x']; ring
      rw [hvec]; exact hE'_vec
    · exact hpow_step T' _ _ _ (by omega) hE'_T
    · have hmax' : max x'.natAbs y.natAbs = y.natAbs := max_eq_right hrem.le
      have hmax : max x.natAbs y.natAbs = x.natAbs := max_eq_left hle
      have hqy : q.natAbs * y.natAbs ≤ 2 * x.natAbs := by
        rw [← Int.natAbs_mul]
        have hsub : q * y = x - x' := by dsimp [x']; ring
        rw [hsub]; exact (Int.natAbs_sub_le x x').trans (by omega)
      rw [heval]
      calc matL1 (evalSL2 ts' * T₀).1
          ≤ (1 + (-q).natAbs) * matL1 (evalSL2 ts').1 := matL1_mul_transvection01 _ (-q)
        _ = (1 + q.natAbs) * matL1 (evalSL2 ts').1 := by rw [Int.natAbs_neg]
        _ ≤ (1 + q.natAbs) * (4 * 3 ^ T' * y.natAbs) := by
            rw [hmax'] at hE'_L1; exact Nat.mul_le_mul_left _ hE'_L1
        _ = 4 * 3 ^ T' * (y.natAbs + q.natAbs * y.natAbs) := by ring
        _ ≤ 4 * 3 ^ T' * (3 * x.natAbs) := Nat.mul_le_mul_left _ (by omega)
        _ = 4 * 3 ^ (T' + 1) * max x.natAbs y.natAbs := by rw [hmax]; ring
    · intro p hp
      rcases List.mem_append.mp hp with hp | hp
      · exact (hts'_mem p hp).trans (by omega)
      · have hp' : p = (true, -q) := by simpa using hp
        rw [hp']; dsimp only; rw [Int.natAbs_neg]; omega
  · have hlt : x.natAbs < y.natAbs := Nat.lt_of_not_le hle
    obtain ⟨q, hq_le, hhalf, hrem⟩ := int_halving_quotient hx0 hlt.le
    let y' := y - q * x
    let T₀ := Matrix.SpecialLinearGroup.transvection (by decide : (1 : Fin 2) ≠ 0) (-q)
    have hy'_lt : 2 * y'.natAbs + 1 < 2 * y.natAbs + 1 := by omega
    have hN' : (2 * x.natAbs + 1) * (2 * y'.natAbs + 1) < N :=
      lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left hy'_lt (by omega)) hN
    obtain ⟨ts', T', hE'_vec, hE'_T, hE'_L1, hts'_len, hts'_mem⟩ :=
      ih _ hN' x y' le_rfl (Or.inl hx0)
    have heval : evalSL2 (ts' ++ [(false, -q)]) = evalSL2 ts' * T₀ := by
      rw [evalSL2_append]; simp [evalSL2, T₀]
    refine ⟨ts' ++ [(false, -q)], T' + 1, ?_, ?_, ?_, by simp; omega, ?_⟩
    · rw [heval, Matrix.SpecialLinearGroup.coe_mul, ← Matrix.mulVec_mulVec]
      have hvec : T₀.1.mulVec ![x, y] = ![x, y'] := by
        ext i; fin_cases i <;> simp [T₀, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
          Matrix.SpecialLinearGroup.transvection_coe, Matrix.single_apply, y']; ring
      rw [hvec]; exact hE'_vec
    · rw [mul_comm (2 * x.natAbs + 1)] at hE'_T
      rw [mul_comm (2 * x.natAbs + 1)]
      exact hpow_step T' _ _ _ (by omega) hE'_T
    · have hmax' : max x.natAbs y'.natAbs = x.natAbs := max_eq_left hrem.le
      have hmax : max x.natAbs y.natAbs = y.natAbs := max_eq_right hlt.le
      have hqx : q.natAbs * x.natAbs ≤ 2 * y.natAbs := by
        rw [← Int.natAbs_mul]
        have hsub : q * x = y - y' := by dsimp [y']; ring
        rw [hsub]; exact (Int.natAbs_sub_le y y').trans (by omega)
      rw [heval]
      calc matL1 (evalSL2 ts' * T₀).1
          ≤ (1 + (-q).natAbs) * matL1 (evalSL2 ts').1 := matL1_mul_transvection10 _ (-q)
        _ = (1 + q.natAbs) * matL1 (evalSL2 ts').1 := by rw [Int.natAbs_neg]
        _ ≤ (1 + q.natAbs) * (4 * 3 ^ T' * x.natAbs) := by
            rw [hmax'] at hE'_L1; exact Nat.mul_le_mul_left _ hE'_L1
        _ = 4 * 3 ^ T' * (x.natAbs + q.natAbs * x.natAbs) := by ring
        _ ≤ 4 * 3 ^ T' * (3 * y.natAbs) := Nat.mul_le_mul_left _ (by omega)
        _ = 4 * 3 ^ (T' + 1) * max x.natAbs y.natAbs := by rw [hmax]; ring
    · intro p hp
      rcases List.mem_append.mp hp with hp | hp
      · exact (hts'_mem p hp).trans (by omega)
      · have hp' : p = (false, -q) := by simpa using hp
        rw [hp']; dsimp only; rw [Int.natAbs_neg]; omega

private def toMat2Int {n : ℕ} (i j : Fin n) (A : Matrix (Fin 2) (Fin 2) ℤ) :
    Matrix (Fin n) (Fin n) ℤ :=
  1 + Matrix.single i i (A 0 0 - 1) + Matrix.single i j (A 0 1) +
    Matrix.single j i (A 1 0) + Matrix.single j j (A 1 1 - 1)

private lemma toMat2Int_mul {n : ℕ} {i j : Fin n} (hij : i ≠ j)
    (A B : Matrix (Fin 2) (Fin 2) ℤ) :
    toMat2Int i j (A * B) = toMat2Int i j A * toMat2Int i j B := by
  dsimp only [toMat2Int]
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one,
    Matrix.single_mul_single_same, Matrix.single_mul_single_of_ne _ _ _ _ hij,
    Matrix.single_mul_single_of_ne _ _ _ _ hij.symm, add_zero]
  have h00 : (A * B) 0 0 - 1 = (A 0 0 - 1) + (B 0 0 - 1) +
      ((A 0 0 - 1) * (B 0 0 - 1) + A 0 1 * B 1 0) := by
    simp [Matrix.mul_apply, Fin.sum_univ_two]; ring
  have h01 : (A * B) 0 1 = B 0 1 + A 0 1 + ((A 0 0 - 1) * B 0 1 + A 0 1 * (B 1 1 - 1)) := by
    simp [Matrix.mul_apply, Fin.sum_univ_two]; ring
  have h10 : (A * B) 1 0 = A 1 0 + B 1 0 + (A 1 0 * (B 0 0 - 1) + (A 1 1 - 1) * B 1 0) := by
    simp [Matrix.mul_apply, Fin.sum_univ_two]; ring
  have h11 : (A * B) 1 1 - 1 = (A 1 1 - 1) + (B 1 1 - 1) +
      (A 1 0 * B 0 1 + (A 1 1 - 1) * (B 1 1 - 1)) := by
    simp [Matrix.mul_apply, Fin.sum_univ_two]; ring
  rw [h00, h01, h10, h11]; simp only [Matrix.single_add]; abel

private lemma toMat2Int_apply_of_ne {n : ℕ} {i j : Fin n} (A : Matrix (Fin 2) (Fin 2) ℤ)
    {r s : Fin n} (hr : r ≠ i ∧ r ≠ j) :
    toMat2Int i j A r s = (1 : Matrix (Fin n) (Fin n) ℤ) r s := by
  simp [toMat2Int, hr.1.symm, hr.2.symm]

private lemma toMat2Int_apply_row_i {n : ℕ} {i j : Fin n} (hij : i ≠ j)
    (A : Matrix (Fin 2) (Fin 2) ℤ) (s : Fin n) :
    toMat2Int i j A i s = if s = i then A 0 0 else if s = j then A 0 1 else 0 := by
  by_cases hsi : s = i <;> by_cases hsj : s = j
  · exact False.elim (hij (hsi.symm.trans hsj))
  · subst hsi; simp [toMat2Int, hij.symm]
  · subst hsj; simp [toMat2Int, hij, hij.symm]
  · simp [toMat2Int, hsi, hsj, Ne.symm hsi, Ne.symm hsj]

private lemma toMat2Int_apply_row_j {n : ℕ} {i j : Fin n} (hij : i ≠ j)
    (A : Matrix (Fin 2) (Fin 2) ℤ) (s : Fin n) :
    toMat2Int i j A j s = if s = i then A 1 0 else if s = j then A 1 1 else 0 := by
  by_cases hsi : s = i <;> by_cases hsj : s = j
  · exact False.elim (hij (hsi.symm.trans hsj))
  · subst hsi; simp [toMat2Int, hij, hij.symm]
  · subst hsj; simp [toMat2Int, hij, hij.symm]
  · simp [toMat2Int, hsi, hsj, Ne.symm hsi, Ne.symm hsj]

private lemma matL1_toMat2Int_le {n : ℕ} (i j : Fin n) (A : Matrix (Fin 2) (Fin 2) ℤ) :
    matL1 (toMat2Int i j A) ≤ matL1 A + n + 2 := by
  have h1 : matL1 (1 : Matrix (Fin n) (Fin n) ℤ) = n := by
    simp [matL1, Matrix.one_apply, apply_ite Int.natAbs]
  have ha := matL1_add_le (1 + Matrix.single i i (A 0 0 - 1) + Matrix.single i j (A 0 1) +
    Matrix.single j i (A 1 0)) (Matrix.single j j (A 1 1 - 1))
  have hb := matL1_add_le (1 + Matrix.single i i (A 0 0 - 1) + Matrix.single i j (A 0 1))
    (Matrix.single j i (A 1 0))
  have hc := matL1_add_le (1 + Matrix.single i i (A 0 0 - 1)) (Matrix.single i j (A 0 1))
  have hd := matL1_add_le (1 : Matrix (Fin n) (Fin n) ℤ) (Matrix.single i i (A 0 0 - 1))
  have hA : matL1 A = (A 0 0).natAbs + (A 0 1).natAbs + (A 1 0).natAbs + (A 1 1).natAbs := by
    simp [matL1, Fin.sum_univ_two]; ring
  have s1 := (matL1_single_le i i (A 0 0 - 1)).trans (Int.natAbs_sub_le _ _)
  have s4 := (matL1_single_le j j (A 1 1 - 1)).trans (Int.natAbs_sub_le _ _)
  have s2 := matL1_single_le i j (A 0 1)
  have s3 := matL1_single_le j i (A 1 0)
  change matL1 (_ + _ + _ + _ + _) ≤ _; omega

private def evalSLn {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    List (Bool × ℤ) → Matrix.SpecialLinearGroup (Fin n) ℤ
  | [] => 1
  | (b, c) :: rest =>
    (if b then Matrix.SpecialLinearGroup.transvection hij c
     else Matrix.SpecialLinearGroup.transvection hij.symm c) * evalSLn hij rest

private lemma evalSLn_coe {n : ℕ} {i j : Fin n} (hij : i ≠ j) (ts : List (Bool × ℤ)) :
    (evalSLn hij ts).1 = toMat2Int i j (evalSL2 ts).1 := by
  induction ts with
  | nil => simp [evalSLn, evalSL2, toMat2Int]
  | cons p ts ih =>
    rcases p with ⟨b, c⟩
    rw [evalSLn, evalSL2, Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul,
      toMat2Int_mul hij, ih]
    congr 1
    cases b <;> simp [toMat2Int, Matrix.SpecialLinearGroup.transvection_coe]

private lemma isElemProd_evalSLn {n : ℕ} (hn : 3 ≤ n) {i j : Fin n} (hij : i ≠ j)
    (ts : List (Bool × ℤ)) (B : ℕ) (hB : ∀ p ∈ ts, p.2.natAbs ≤ B) :
    IsElemProd (ts.length * (256 * logB B ^ 4)) (evalSLn hij ts) := by
  induction ts with
  | nil => simpa [evalSLn] using isElemProd_one
  | cons p ts ih =>
    rcases p with ⟨b, c⟩
    have hc : c.natAbs ≤ B := hB (b, c) (List.mem_cons_self)
    have hrest := ih fun q hq ↦ hB q (List.mem_cons_of_mem _ hq)
    have hhead : IsElemProd (256 * logB B ^ 4)
        (if b then Matrix.SpecialLinearGroup.transvection hij c
         else Matrix.SpecialLinearGroup.transvection hij.symm c) := by
      have hlog : 256 * logB c.natAbs ^ 4 ≤ 256 * logB B ^ 4 :=
        Nat.mul_le_mul_left 256 (Nat.pow_le_pow_left (logB_mono hc) 4)
      cases b
      · exact isElemProd_mono hlog (isElemProd_transvection_int hn hij.symm c)
      · exact isElemProd_mono hlog (isElemProd_transvection_int hn hij c)
    rw [evalSLn, List.length_cons, Nat.succ_mul, add_comm (ts.length * _)]
    exact isElemProd_mul hhead hrest

private lemma euclid_sl2_in_slN {n : ℕ} (hn : 3 ≤ n) {k i : Fin n} (hki : k ≠ i)
    (M : Matrix.SpecialLinearGroup (Fin n) ℤ) (hkk : M.1 k k ≠ 0) :
    ∃ E : Matrix.SpecialLinearGroup (Fin n) ℤ,
      (E * M).1 i k = 0 ∧ (E * M).1 k k ≠ 0 ∧
      (∀ r s : Fin n, r ≠ k → r ≠ i → (E * M).1 r s = M.1 r s) ∧
      (∀ r : Fin n, M.1 k r = 0 → M.1 i r = 0 → (E * M).1 k r = 0 ∧ (E * M).1 i r = 0) ∧
      IsElemProd (1250000 * logB (matL1 M.1) ^ 5) E ∧
      matL1 (E * M).1 ≤ (4 * (2 * matL1 M.1 + 2) ^ 9 + (n + 2)) * matL1 M.1 := by
  let x := M.1 k k
  let y := M.1 i k
  obtain ⟨ts, T, hE₀_vec, hE₀_T, hE₀_L1, hts_len, hts_mem⟩ :=
    euclid_sl2_bound_aux ((2 * x.natAbs + 1) * (2 * y.natAbs + 1)) x y le_rfl (Or.inl hkk)
  let E := evalSLn hki ts
  have hE_coe : E.1 = toMat2Int k i (evalSL2 ts).1 := evalSLn_coe hki ts
  have hx_le : x.natAbs ≤ matL1 M.1 :=
    (Finset.single_le_sum (f := fun j ↦ (M.1 k j).natAbs)
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ k)).trans
      (Finset.single_le_sum (f := fun i ↦ ∑ j : Fin n, (M.1 i j).natAbs)
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ k))
  have hy_le : y.natAbs ≤ matL1 M.1 :=
    (Finset.single_le_sum (f := fun j ↦ (M.1 i j).natAbs)
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ k)).trans
      (Finset.single_le_sum (f := fun r ↦ ∑ j : Fin n, (M.1 r j).natAbs)
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i))
  have h3T : 3 ^ T ≤ (2 * matL1 M.1 + 1) ^ 8 := by
    calc 3 ^ T ≤ ((2 * x.natAbs + 1) * (2 * y.natAbs + 1)) ^ 4 := hE₀_T
      _ ≤ ((2 * matL1 M.1 + 1) * (2 * matL1 M.1 + 1)) ^ 4 :=
          Nat.pow_le_pow_left (Nat.mul_le_mul (by omega) (by omega)) 4
      _ = (2 * matL1 M.1 + 1) ^ 8 := by ring
  have hT_log : T ≤ 16 * logB (matL1 M.1) := by
    have hm1 : 2 * matL1 M.1 + 1 < 2 ^ (2 * logB (matL1 M.1)) := by
      have hm_lt := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (matL1 M.1 + 2)
      dsimp only [logB]
      calc 2 * matL1 M.1 + 1 ≤ 2 * (matL1 M.1 + 2) := by omega
        _ < 2 * 2 ^ (Nat.log 2 (matL1 M.1 + 2) + 1) :=
            Nat.mul_lt_mul_of_pos_left hm_lt (by norm_num)
        _ = 2 ^ (Nat.log 2 (matL1 M.1 + 2) + 2) := by rw [← pow_succ']
        _ ≤ 2 ^ (2 * (Nat.log 2 (matL1 M.1 + 2) + 1)) :=
            Nat.pow_le_pow_right (by norm_num) (by omega)
    have h2T : 2 ^ T < 2 ^ (16 * logB (matL1 M.1)) := by
      calc 2 ^ T ≤ 3 ^ T := Nat.pow_le_pow_left (by norm_num) T
        _ ≤ (2 * matL1 M.1 + 1) ^ 8 := h3T
        _ < (2 ^ (2 * logB (matL1 M.1))) ^ 8 := Nat.pow_lt_pow_left hm1 (by norm_num)
        _ = 2 ^ (16 * logB (matL1 M.1)) := by rw [← pow_mul]; congr 1; ring
    exact ((Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp h2T).le
  have hB_log : logB (4 * matL1 M.1 + 1) ≤ 3 * logB (matL1 M.1) := by
    have hm_lt := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (matL1 M.1 + 2)
    have hlt : 4 * matL1 M.1 + 1 + 2 < 2 ^ (Nat.log 2 (matL1 M.1 + 2) + 3) := by
      calc 4 * matL1 M.1 + 1 + 2 ≤ 4 * (matL1 M.1 + 2) := by omega
        _ < 4 * 2 ^ (Nat.log 2 (matL1 M.1 + 2) + 1) :=
            Nat.mul_lt_mul_of_pos_left hm_lt (by norm_num)
        _ = 2 ^ (Nat.log 2 (matL1 M.1 + 2) + 3) := by
            rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_add]; congr 1; omega
    have hle : Nat.log 2 (4 * matL1 M.1 + 1 + 2) ≤ Nat.log 2 (matL1 M.1 + 2) + 2 :=
      Nat.lt_succ_iff.mp ((Nat.log_lt_iff_lt_pow (by norm_num) (by omega)).mpr hlt)
    have h1 := one_le_logB (matL1 M.1)
    dsimp only [logB] at h1 ⊢; omega
  have hE_elem : IsElemProd (1250000 * logB (matL1 M.1) ^ 5) E := by
    have hts_ep := isElemProd_evalSLn hn hki ts (4 * matL1 M.1 + 1) fun p hp ↦ by
      have := hts_mem p hp; omega
    have hlen1 : ts.length ≤ 19 * logB (matL1 M.1) := by
      have := one_le_logB (matL1 M.1); omega
    have hpow4 : logB (4 * matL1 M.1 + 1) ^ 4 ≤ (3 * logB (matL1 M.1)) ^ 4 :=
      Nat.pow_le_pow_left hB_log 4
    have hbound : ts.length * (256 * logB (4 * matL1 M.1 + 1) ^ 4) ≤
        1250000 * logB (matL1 M.1) ^ 5 := by
      calc ts.length * (256 * logB (4 * matL1 M.1 + 1) ^ 4)
          ≤ (19 * logB (matL1 M.1)) * (256 * (3 * logB (matL1 M.1)) ^ 4) :=
            Nat.mul_le_mul hlen1 (Nat.mul_le_mul_left 256 hpow4)
        _ = 393984 * logB (matL1 M.1) ^ 5 := by ring
        _ ≤ 1250000 * logB (matL1 M.1) ^ 5 := Nat.mul_le_mul_right _ (by norm_num)
    exact isElemProd_mono hbound hts_ep
  have hrow_mul : ∀ (row : Fin 2) (r' c : Fin n)
      (hrow : ∀ s, toMat2Int k i (evalSL2 ts).1 r' s =
        if s = k then (evalSL2 ts).1 row 0 else if s = i then (evalSL2 ts).1 row 1 else 0),
      (E * M).1 r' c = (evalSL2 ts).1 row 0 * M.1 k c + (evalSL2 ts).1 row 1 * M.1 i c := by
    intro row r' c hrow
    rw [Matrix.SpecialLinearGroup.coe_mul, hE_coe, Matrix.mul_apply,
      ← Finset.add_sum_erase _ _ (Finset.mem_univ k),
      ← Finset.add_sum_erase (Finset.univ.erase k) _
        (Finset.mem_erase.mpr ⟨hki.symm, Finset.mem_univ i⟩)]
    have h0s : ∑ s ∈ (Finset.univ.erase k).erase i,
        toMat2Int k i (evalSL2 ts).1 r' s * M.1 s c = 0 :=
      Finset.sum_eq_zero fun s hs ↦ by
        rw [hrow s]
        simp [(Finset.mem_erase.mp (Finset.mem_erase.mp hs).2).1, (Finset.mem_erase.mp hs).1]
    rw [h0s, hrow k, hrow i, ite_eq_left rfl, ite_eq_right hki.symm, ite_eq_left rfl, add_zero]
  have hE_zero : (E * M).1 i k = 0 := by
    have hmul : (E * M).1 i k = ((evalSL2 ts).1.mulVec ![x, y]) 1 := by
      rw [hrow_mul 1 i k (toMat2Int_apply_row_j hki _)]
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, x, y]
    rw [hmul]; exact hE₀_vec
  refine ⟨E, hE_zero, ?_, ?_, ?_, hE_elem, ?_⟩
  · intro h0
    have hgcd : (evalSL2 ts).1.det = 1 := (evalSL2 ts).2
    have h00 : (evalSL2 ts).1.mulVec ![x, y] 0 = 0 := by
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue,
        Matrix.cons_val_zero, Matrix.cons_val_one, x, y]
      rw [← hrow_mul 0 k k (toMat2Int_apply_row_i hki _), h0]
    have h01 : (evalSL2 ts).1.mulVec ![x, y] 1 = 0 := by
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue,
        Matrix.cons_val_zero, Matrix.cons_val_one, x, y]
      rw [← hrow_mul 1 i k (toMat2Int_apply_row_j hki _), hE_zero]
    have hmul_eq : (evalSL2 ts).1.mulVec ![x, y] = 0 := by
      ext r; fin_cases r <;> [exact h00; exact h01]
    have hx0 := Matrix.eq_zero_of_mulVec_eq_zero (M := (evalSL2 ts).1)
      (by rw [hgcd]; norm_num) hmul_eq
    exact hkk (congrFun hx0 0)
  · intro r s hrk hri
    rw [Matrix.SpecialLinearGroup.coe_mul, hE_coe, Matrix.mul_apply,
      Finset.sum_eq_single r _ (fun h ↦ False.elim (h (Finset.mem_univ r)))]
    · rw [toMat2Int_apply_of_ne _ ⟨hrk, hri⟩]; simp
    · intro u _ hur; rw [toMat2Int_apply_of_ne _ ⟨hrk, hri⟩]; simp [hur.symm]
  · intro r hkr hir
    refine ⟨?_, ?_⟩
    · rw [hrow_mul 0 k r (toMat2Int_apply_row_i hki _), hkr, hir]; simp
    · rw [hrow_mul 1 i r (toMat2Int_apply_row_j hki _), hkr, hir]; simp
  · have hE_L1 : matL1 E.1 ≤ 4 * (2 * matL1 M.1 + 2) ^ 9 + (n + 2) := by
      have hmax : max x.natAbs y.natAbs ≤ matL1 M.1 + 1 := by omega
      have hL1_2 : matL1 (evalSL2 ts).1 ≤ 4 * (2 * matL1 M.1 + 2) ^ 9 := by
        calc matL1 (evalSL2 ts).1 ≤ 4 * 3 ^ T * max x.natAbs y.natAbs := hE₀_L1
          _ ≤ 4 * (2 * matL1 M.1 + 1) ^ 8 * (matL1 M.1 + 1) :=
              Nat.mul_le_mul (Nat.mul_le_mul_left 4 h3T) hmax
          _ ≤ 4 * (2 * matL1 M.1 + 2) ^ 8 * (2 * matL1 M.1 + 2) := by gcongr <;> omega
          _ = 4 * (2 * matL1 M.1 + 2) ^ 9 := by ring
      rw [hE_coe]
      exact (matL1_toMat2Int_le k i _).trans (by omega)
    calc matL1 (E * M).1 ≤ matL1 E.1 * matL1 M.1 := matL1_mul_le E.1 M.1
      _ ≤ (4 * (2 * matL1 M.1 + 2) ^ 9 + (n + 2)) * matL1 M.1 := Nat.mul_le_mul_right _ hE_L1

private def AgreesIdBelow {n : ℕ} (k : ℕ) (M : Matrix.SpecialLinearGroup (Fin n) ℤ) : Prop :=
  (∀ i j : Fin n, i.val < k → M.1 i j = if i = j then 1 else 0) ∧
  (∀ i j : Fin n, j.val < k → M.1 i j = if i = j then 1 else 0)

private lemma sweep_col_k {n : ℕ} (hn : 3 ≤ n) {k : ℕ} (hk : k + 1 < n) :
    ∀ s : ℕ, k + 1 ≤ s → s ≤ n →
      ∃ C D K : ℕ, 1 ≤ K ∧ ∀ M : Matrix.SpecialLinearGroup (Fin n) ℤ,
        AgreesIdBelow k M → M.1 ⟨k, by omega⟩ ⟨k, by omega⟩ ≠ 0 →
        ∃ L : Matrix.SpecialLinearGroup (Fin n) ℤ,
          AgreesIdBelow k (L * M) ∧
          (L * M).1 ⟨k, by omega⟩ ⟨k, by omega⟩ ≠ 0 ∧
          (∀ i : Fin n, k < i.val → i.val < s → (L * M).1 i ⟨k, by omega⟩ = 0) ∧
          IsElemProd (C * logB (matL1 M.1) ^ 5) L ∧
          matL1 (L * M).1 ≤ K * (matL1 M.1 + 2) ^ D := by
  let k₀ : Fin n := ⟨k, by omega⟩
  intro s hs_lo hs_hi
  induction s with
  | zero => omega
  | succ s ih =>
    by_cases hs_eq : s = k
    · refine ⟨0, 1, 1, le_rfl, fun M hM hkk ↦ ⟨1, by simpa using hM, by simpa using hkk,
        fun i hi1 hi2 ↦ by omega, by simpa using isElemProd_one, by simp⟩⟩
    · have hs_lo' : k + 1 ≤ s := by omega
      obtain ⟨C₀, D₀, K₀, hK₀, ihs⟩ := ih hs_lo' (by omega)
      have hs_lt : s < n := hs_hi
      let i₀ : Fin n := ⟨s, hs_lt⟩
      have hki : k₀ ≠ i₀ := Fin.ne_of_lt (by change k < s; omega)
      let C_step := 1250000 * ((D₀ + 2) * (logB K₀ + 1)) ^ 5
      refine ⟨C₀ + C_step, 10 * D₀ + 1, (4 * (2 * K₀ + 2) ^ 9 + (n + 2)) * K₀,
        Nat.succ_le_of_lt (Nat.mul_pos (by omega) hK₀), fun M hM hkk ↦ ?_⟩
      obtain ⟨L₀, hL₀_agr, hL₀_kk, hL₀_zero, hL₀_ep, hL₀_L1⟩ := ihs M hM hkk
      let M₁ := L₀ * M
      have hmat_le : logB (matL1 M₁.1) ≤ (D₀ + 2) * (logB K₀ + 1) * logB (matL1 M.1) := by
        have h1 : logB (matL1 M₁.1) ≤ logB (K₀ * (matL1 M.1 + 2) ^ D₀) := logB_mono hL₀_L1
        have h2 := logB_poly_bound K₀ D₀ (matL1 M.1)
        have h1m := one_le_logB (matL1 M.1)
        have h1K := one_le_logB K₀
        have hle_sum : logB K₀ + logB (matL1 M.1) ≤ (logB K₀ + 1) * logB (matL1 M.1) := by
          nlinarith
        calc logB (matL1 M₁.1) ≤ (D₀ + 2) * (logB K₀ + logB (matL1 M.1)) := h1.trans h2
          _ ≤ (D₀ + 2) * ((logB K₀ + 1) * logB (matL1 M.1)) :=
              Nat.mul_le_mul_left _ hle_sum
          _ = (D₀ + 2) * (logB K₀ + 1) * logB (matL1 M.1) := by ring
      obtain ⟨E, hE_zero, hE_kk, hE_other, hE_cols, hE_ep, hE_L1⟩ :=
        euclid_sl2_in_slN hn hki M₁ hL₀_kk
      refine ⟨E * L₀, ?_, ?_, ?_, ?_, ?_⟩
      · rw [mul_assoc]
        refine ⟨fun r c hr ↦ ?_, fun r c hc ↦ ?_⟩
        · have hrk : r ≠ k₀ := Fin.ne_of_lt hr
          have hri : r ≠ i₀ := Fin.ne_of_lt (by change r.val < s; omega)
          rw [hE_other r c hrk hri]; exact hL₀_agr.1 r c hr
        · have hkr : M₁.1 k₀ c = 0 := by
            have h := hL₀_agr.2 k₀ c hc
            rwa [ite_eq_right (Fin.ne_of_gt hc)] at h
          have hir : M₁.1 i₀ c = 0 := by
            have h := hL₀_agr.2 i₀ c hc
            rwa [ite_eq_right (Fin.ne_of_gt (by change c.val < s; omega))] at h
          by_cases hrk : r = k₀
          · subst hrk
            rw [ite_eq_right (Fin.ne_of_gt hc)]
            exact (hE_cols c hkr hir).1
          · by_cases hri : r = i₀
            · subst hri
              rw [ite_eq_right (Fin.ne_of_gt (by change c.val < s; omega))]
              exact (hE_cols c hkr hir).2
            · rw [hE_other r c hrk hri]; exact hL₀_agr.2 r c hc
      · rw [mul_assoc]; exact hE_kk
      · intro i hi1 hi2
        rw [mul_assoc]
        by_cases his : i = i₀
        · subst his; exact hE_zero
        · have hik : i ≠ k₀ := Fin.ne_of_lt (by change k < i.val; omega) |>.symm
          rw [hE_other i k₀ hik his]
          exact hL₀_zero i hi1 (by have : i.val ≠ s := fun h ↦ his (Fin.ext h); omega)
      · have hE_ep' : IsElemProd (C_step * logB (matL1 M.1) ^ 5) E := by
          have hpow5 : logB (matL1 M₁.1) ^ 5 ≤
              ((D₀ + 2) * (logB K₀ + 1) * logB (matL1 M.1)) ^ 5 :=
            Nat.pow_le_pow_left hmat_le 5
          have hmul : 1250000 * logB (matL1 M₁.1) ^ 5 ≤ C_step * logB (matL1 M.1) ^ 5 := by
            calc 1250000 * logB (matL1 M₁.1) ^ 5
                ≤ 1250000 * (((D₀ + 2) * (logB K₀ + 1) * logB (matL1 M.1)) ^ 5) :=
                  Nat.mul_le_mul_left _ hpow5
              _ = C_step * logB (matL1 M.1) ^ 5 := by dsimp [C_step]; ring
          exact isElemProd_mono hmul hE_ep
        rw [add_mul, add_comm]
        exact isElemProd_mul hE_ep' hL₀_ep
      · rw [mul_assoc]
        have hM₁_le : matL1 M₁.1 ≤ K₀ * (matL1 M.1 + 2) ^ D₀ := hL₀_L1
        have h1 : 2 * matL1 M₁.1 + 2 ≤ (2 * K₀ + 2) * (matL1 M.1 + 2) ^ D₀ := by
          have hpow1 : 1 ≤ (matL1 M.1 + 2) ^ D₀ := Nat.one_le_pow _ _ (by omega)
          calc 2 * matL1 M₁.1 + 2 ≤ 2 * (K₀ * (matL1 M.1 + 2) ^ D₀) + 2 := by omega
            _ ≤ 2 * K₀ * (matL1 M.1 + 2) ^ D₀ + 2 * (matL1 M.1 + 2) ^ D₀ := by nlinarith
            _ = (2 * K₀ + 2) * (matL1 M.1 + 2) ^ D₀ := by ring
        calc matL1 (E * M₁).1 ≤ (4 * (2 * matL1 M₁.1 + 2) ^ 9 + (n + 2)) * matL1 M₁.1 := hE_L1
          _ ≤ (4 * ((2 * K₀ + 2) * (matL1 M.1 + 2) ^ D₀) ^ 9 + (n + 2)) *
                (K₀ * (matL1 M.1 + 2) ^ D₀) :=
              Nat.mul_le_mul (Nat.add_le_add_right (Nat.mul_le_mul_left 4
                (Nat.pow_le_pow_left h1 9)) _) hL₀_L1
          _ = (4 * (2 * K₀ + 2) ^ 9 * ((matL1 M.1 + 2) ^ D₀) ^ 9 + (n + 2)) *
                (K₀ * (matL1 M.1 + 2) ^ D₀) := by ring
          _ ≤ (4 * (2 * K₀ + 2) ^ 9 * (matL1 M.1 + 2) ^ (9 * D₀) +
                (n + 2) * (matL1 M.1 + 2) ^ (9 * D₀)) * (K₀ * (matL1 M.1 + 2) ^ D₀) := by
              have hpow1 : 1 ≤ (matL1 M.1 + 2) ^ (9 * D₀) := Nat.one_le_pow _ _ (by omega)
              rw [← pow_mul, mul_comm D₀ 9]
              gcongr
              exact Nat.le_mul_of_pos_right _ hpow1
          _ = (4 * (2 * K₀ + 2) ^ 9 + (n + 2)) * K₀ *
                ((matL1 M.1 + 2) ^ (9 * D₀) * (matL1 M.1 + 2) ^ D₀) := by ring
          _ = (4 * (2 * K₀ + 2) ^ 9 + (n + 2)) * K₀ * (matL1 M.1 + 2) ^ (10 * D₀) := by
              rw [← pow_add, show 9 * D₀ + D₀ = 10 * D₀ by ring]
          _ ≤ (4 * (2 * K₀ + 2) ^ 9 + (n + 2)) * K₀ * (matL1 M.1 + 2) ^ (10 * D₀ + 1) := by
              gcongr; omega

private lemma step_agreesIdBelow {n : ℕ} (hn : 3 ≤ n) {k : ℕ} (hk : k < n) :
    ∃ C D K : ℕ, 1 ≤ K ∧ ∀ M : Matrix.SpecialLinearGroup (Fin n) ℤ,
      AgreesIdBelow k M →
      ∃ L R : Matrix.SpecialLinearGroup (Fin n) ℤ,
        AgreesIdBelow (k + 1) (L * M * R) ∧
        IsElemProd (C * logB (matL1 M.1) ^ 5) L ∧
        IsElemProd (C * logB (matL1 M.1) ^ 5) R ∧
        matL1 (L * M * R).1 ≤ K * (matL1 M.1 + 2) ^ D := by
  by_cases hlast : k = n - 1
  · refine ⟨0, 1, 1, le_rfl, fun M hM ↦ ⟨1, 1, ?_, by simpa using isElemProd_one,
        by simpa using isElemProd_one, by simp⟩⟩
    subst hlast
    have hdiag : M.1 = Matrix.diagonal (fun r : Fin n ↦ if r.val = n - 1 then M.1 r r else 1) := by
      ext i j
      by_cases hi : i.val < n - 1
      · rw [hM.1 i j hi, Matrix.diagonal_apply]; split_ifs with hij <;> simp_all
      · by_cases hj : j.val < n - 1
        · rw [hM.2 i j hj, Matrix.diagonal_apply]; split_ifs with hij <;> simp_all
        · have hij : i = j := Fin.ext (by omega)
          subst hij; simp [show i.val = n - 1 by omega]
    have hdet : M.1 ⟨n - 1, hk⟩ ⟨n - 1, hk⟩ = 1 := by
      have h1 := M.2
      rw [hdiag, Matrix.det_diagonal] at h1
      rw [Finset.prod_eq_single ⟨n - 1, hk⟩] at h1
      · simpa using h1
      · intro b _ hb
        have hb' : b.val ≠ n - 1 := fun h ↦ hb (Fin.ext h)
        simp [hb']
      · intro h; exact False.elim (h (Finset.mem_univ _))
    have hMeq : M = 1 := Subtype.ext (by
      rw [hdiag]; ext i j; rw [Matrix.diagonal_apply, Matrix.SpecialLinearGroup.coe_one,
        Matrix.one_apply]
      split_ifs with hij hval
      · subst hij; have hi' : i = ⟨n - 1, hk⟩ := Fin.ext hval; rw [hi', hdet]
      · rfl
      · rfl)
    simp only [mul_one, hMeq]
    exact ⟨fun i j _ ↦ by simp [Matrix.one_apply], fun i j _ ↦ by simp [Matrix.one_apply]⟩
  · have hk1 : k + 1 < n := by omega
    let k₀ : Fin n := ⟨k, hk⟩
    let k₁ : Fin n := ⟨k + 1, hk1⟩
    have hkk₁ : k₀ ≠ k₁ := Fin.ne_of_lt (by change k < k + 1; omega)
    obtain ⟨C_sw, D_sw, K_sw, hK_sw, hsw⟩ := sweep_col_k hn hk1 n (by omega) le_rfl
    let C_step := 1 + C_sw * (3 * (logB 2 + 1)) ^ 5 + 6 +
      n * 256 * ((D_sw + 2) * (logB (K_sw * 2 ^ D_sw) + 1)) ^ 4
    refine ⟨C_step, D_sw + 1, K_sw * 2 ^ D_sw,
      Nat.succ_le_of_lt (Nat.mul_pos hK_sw (Nat.pow_pos (by norm_num))), fun M hM ↦ ?_⟩
    have hprep : ∃ L₁ : Matrix.SpecialLinearGroup (Fin n) ℤ,
        AgreesIdBelow k (L₁ * M) ∧ (L₁ * M).1 k₀ k₀ ≠ 0 ∧
        IsElemProd 1 L₁ ∧ matL1 (L₁ * M).1 ≤ 2 * matL1 M.1 := by
      by_cases hkk0 : M.1 k₀ k₀ ≠ 0
      · exact ⟨1, by simpa using hM, by simpa using hkk0,
          isElemProd_mono (by omega) isElemProd_one, by simp; omega⟩
      · push Not at hkk0
        have hex : ∃ j : Fin n, M.1 j k₀ ≠ 0 := by
          by_contra! hall
          have hd0 : M.1.det = 0 := Matrix.det_eq_zero_of_column_eq_zero k₀ hall
          rw [M.2] at hd0; norm_num at hd0
        obtain ⟨j, hj_nz⟩ := hex
        have hjk : j ≠ k₀ := fun h ↦ hj_nz (h ▸ hkk0)
        have hkj : k₀ ≠ j := hjk.symm
        have hk_le_j : k ≤ j.val := by
          by_contra! hjlt
          have h0 := hM.1 j k₀ hjlt
          rw [ite_eq_right hjk] at h0
          exact hj_nz h0
        let E₁ := Matrix.SpecialLinearGroup.transvection hkj (1 : ℤ)
        have hE₁_mul : ∀ r c : Fin n, (E₁ * M).1 r c =
            if r = k₀ then M.1 k₀ c + M.1 j c else M.1 r c := fun r c ↦ by
          change (_root_.Matrix.transvection k₀ j (1 : ℤ) * M.1) r c = _
          rw [_root_.Matrix.transvection, Matrix.add_mul, Matrix.one_mul, Matrix.add_apply,
            Matrix.mul_apply]
          by_cases hr : r = k₀
          · subst hr; simp [Matrix.single_apply]
          · simp [hr, Ne.symm hr]
        refine ⟨E₁, ⟨fun r c hr ↦ ?_, fun r c hc ↦ ?_⟩, ?_, ?_, ?_⟩
        · rw [hE₁_mul r c, ite_eq_right (Fin.ne_of_lt hr)]; exact hM.1 r c hr
        · rw [hE₁_mul r c]
          by_cases hr : r = k₀
          · subst hr; simp only [↓reduceIte]
            have hkc : k₀ ≠ c := Fin.ne_of_gt hc
            have hjc : j ≠ c := Fin.ne_of_gt (by change c.val < j.val; omega)
            rw [hM.2 k₀ c hc, hM.2 j c hc, ite_eq_right hkc, ite_eq_right hjc, add_zero]
          · rw [ite_eq_right hr]; exact hM.2 r c hc
        · rw [hE₁_mul k₀ k₀, ite_eq_left rfl, hkk0, zero_add]; exact hj_nz
        · exact ⟨[E₁], le_rfl, fun t ht ↦ ⟨k₀, j, hkj, true, by
            simp only [List.mem_singleton] at ht; exact ht⟩, by simp⟩
        · dsimp only [matL1]
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k₀)]
          have hM_split : ∑ r : Fin n, ∑ c : Fin n, (M.1 r c).natAbs =
              ∑ c : Fin n, (M.1 k₀ c).natAbs +
                ∑ r ∈ Finset.univ.erase k₀, ∑ c : Fin n, (M.1 r c).natAbs :=
            (Finset.add_sum_erase Finset.univ (fun r ↦ ∑ c : Fin n, (M.1 r c).natAbs)
              (Finset.mem_univ k₀)).symm
          have hother : ∑ r ∈ Finset.univ.erase k₀, ∑ c : Fin n, ((E₁ * M).1 r c).natAbs =
              ∑ r ∈ Finset.univ.erase k₀, ∑ c : Fin n, (M.1 r c).natAbs :=
            Finset.sum_congr rfl fun r hr ↦ Finset.sum_congr rfl fun c _ ↦ by
              rw [hE₁_mul r c, ite_eq_right (Finset.mem_erase.mp hr).1]
          have hrow_k0 : ∑ c : Fin n, ((E₁ * M).1 k₀ c).natAbs ≤
              ∑ c : Fin n, (M.1 k₀ c).natAbs + ∑ c : Fin n, (M.1 j c).natAbs := by
            calc ∑ c : Fin n, ((E₁ * M).1 k₀ c).natAbs
                ≤ ∑ c : Fin n, ((M.1 k₀ c).natAbs + (M.1 j c).natAbs) :=
                  Finset.sum_le_sum fun c _ ↦ by
                    rw [hE₁_mul k₀ c, ite_eq_left rfl]; exact Int.natAbs_add_le _ _
              _ = _ := Finset.sum_add_distrib
          have hj_le : ∑ c : Fin n, (M.1 j c).natAbs ≤
              ∑ r : Fin n, ∑ c : Fin n, (M.1 r c).natAbs :=
            Finset.single_le_sum (f := fun r ↦ ∑ c : Fin n, (M.1 r c).natAbs)
              (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
          have hsum_le : ∑ c : Fin n, ((E₁ * M).1 k₀ c).natAbs +
                ∑ r ∈ Finset.univ.erase k₀, ∑ c : Fin n, ((E₁ * M).1 r c).natAbs ≤
              (∑ c : Fin n, (M.1 k₀ c).natAbs + ∑ c : Fin n, (M.1 j c).natAbs) +
                ∑ r ∈ Finset.univ.erase k₀, ∑ c : Fin n, (M.1 r c).natAbs := by
            rw [hother]; omega
          rw [hM_split] at hj_le ⊢; omega
    obtain ⟨L₁, hL₁_agr, hL₁_kk, hL₁_ep, hL₁_L1⟩ := hprep
    let M₁ := L₁ * M
    obtain ⟨L₂, hL₂_agr, hL₂_kk, hL₂_zero, hL₂_ep, hL₂_L1⟩ := hsw M₁ hL₁_agr hL₁_kk
    let M₂ := L₂ * M₁
    have hM₂_col : ∀ i : Fin n, i ≠ k₀ → M₂.1 i k₀ = 0 := fun i hik ↦ by
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hik) with hi | hi
      · have h1 := hL₂_agr.1 i k₀ hi; rwa [ite_eq_right hik] at h1
      · exact hL₂_zero i hi i.isLt
    have hdvd : M₂.1 k₀ k₀ ∣ M₂.1.det := by
      rw [Matrix.det_apply']
      refine Finset.dvd_sum fun σ _ ↦ dvd_mul_of_dvd_right ?_ _
      by_cases hσ : σ k₀ = k₀
      · nth_rw 1 [← hσ]
        exact Finset.dvd_prod_of_mem (fun i ↦ M₂.1 (σ i) i) (Finset.mem_univ k₀)
      · rw [Finset.prod_eq_zero (Finset.mem_univ k₀) (by rw [hM₂_col (σ k₀) hσ])]
        exact dvd_zero _
    rw [M₂.2] at hdvd
    have hunit : M₂.1 k₀ k₀ = 1 ∨ M₂.1 k₀ k₀ = -1 := Int.isUnit_iff.mp (isUnit_of_dvd_one hdvd)
    have hL₃ : ∃ L₃ : Matrix.SpecialLinearGroup (Fin n) ℤ,
        AgreesIdBelow k (L₃ * M₂) ∧ (L₃ * M₂).1 k₀ k₀ = 1 ∧
        (∀ i : Fin n, i ≠ k₀ → (L₃ * M₂).1 i k₀ = 0) ∧
        IsElemProd 6 L₃ ∧ matL1 (L₃ * M₂).1 = matL1 M₂.1 := by
      rcases hunit with h1 | hm1
      · exact ⟨1, by simpa using hL₂_agr, by simpa using h1, by simpa using hM₂_col,
          isElemProd_mono (by omega) isElemProd_one, by simp⟩
      · let tsS : List (Bool × ℤ) :=
          [(true, -1), (false, 1), (true, -1), (true, -1), (false, 1), (true, -1)]
        let L₃ := evalSLn hkk₁ tsS
        have hS2 : evalSL2 tsS = (-1 : SL(2, ℤ)) := by
          have hS : evalSL2 [(true, -1), (false, 1), (true, -1)] = (ModularGroup.S : SL(2, ℤ)) := by
            apply Subtype.ext; ext i j
            fin_cases i <;> fin_cases j <;> simp [evalSL2, ModularGroup.coe_S,
              Matrix.SpecialLinearGroup.transvection_coe, Matrix.mul_apply, Fin.sum_univ_two]
          have heq : tsS = [(true, -1), (false, 1), (true, -1)] ++
              [(true, -1), (false, 1), (true, -1)] := rfl
          rw [heq, evalSL2_append, hS, ← sq, TauCeti.ModularGroup.S_sq]
        have hL₃_coe : ∀ r c : Fin n, (L₃ * M₂).1 r c =
            if r = k₀ ∨ r = k₁ then -M₂.1 r c else M₂.1 r c := fun r c ↦ by
          rw [Matrix.SpecialLinearGroup.coe_mul, evalSLn_coe hkk₁ tsS, hS2, Matrix.mul_apply]
          by_cases hr0 : r = k₀
          · subst hr0
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k₀),
              Finset.sum_eq_zero fun s hs ↦ by
                rw [toMat2Int_apply_row_i hkk₁]
                split_ifs with h1 h2
                · exact False.elim ((Finset.mem_erase.mp hs).1 h1)
                · simp
                · simp, add_zero, toMat2Int_apply_row_i hkk₁]
            simp [hkk₁]
          · by_cases hr1 : r = k₁
            · subst hr1
              rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k₁),
                Finset.sum_eq_zero fun s hs ↦ by
                  rw [toMat2Int_apply_row_j hkk₁]
                  split_ifs with h1 h2
                  · simp
                  · exact False.elim ((Finset.mem_erase.mp hs).1 h2)
                  · simp, add_zero, toMat2Int_apply_row_j hkk₁]
              simp [hkk₁.symm]
            · rw [Finset.sum_eq_single r]
              · rw [toMat2Int_apply_of_ne _ ⟨hr0, hr1⟩]; simp [hr0, hr1]
              · intro s _ hsr; rw [toMat2Int_apply_of_ne _ ⟨hr0, hr1⟩]; simp [hsr.symm]
              · intro hr; exact False.elim (hr (Finset.mem_univ r))
        have hL₃_ep : IsElemProd 6 L₃ := by
          have htr : ∀ (i j : Fin n) (hij : i ≠ j) (s : Bool),
              IsElemProd 1
                (Matrix.SpecialLinearGroup.transvection hij (if s then (1 : ℤ) else -1)) :=
            fun i j hij s ↦
              ⟨[Matrix.SpecialLinearGroup.transvection hij (if s then (1 : ℤ) else -1)],
                le_rfl, fun t ht ↦ ⟨i, j, hij, s, by
                  simp only [List.mem_singleton] at ht; exact ht⟩, by simp⟩
          dsimp only [L₃, tsS, evalSLn]; simp only [↓reduceIte, mul_one]
          have hm1 : IsElemProd 1 (Matrix.SpecialLinearGroup.transvection hkk₁ (-1)) :=
            htr k₀ k₁ hkk₁ false
          have hp1 : IsElemProd 1 (Matrix.SpecialLinearGroup.transvection hkk₁.symm 1) :=
            htr k₁ k₀ hkk₁.symm true
          exact isElemProd_mono (by norm_num : 1 + (1 + (1 + (1 + (1 + 1)))) ≤ 6)
            (isElemProd_mul hm1 (isElemProd_mul hp1 (isElemProd_mul hm1
              (isElemProd_mul hm1 (isElemProd_mul hp1 hm1)))))
        refine ⟨L₃, ⟨fun r c hr ↦ ?_, fun r c hc ↦ ?_⟩, ?_, fun i hi ↦ ?_, hL₃_ep, ?_⟩
        · have hr0 : r ≠ k₀ := Fin.ne_of_lt hr
          have hr1 : r ≠ k₁ := Fin.ne_of_lt (by change r.val < k + 1; omega)
          rw [hL₃_coe r c, ite_eq_right (not_or.mpr ⟨hr0, hr1⟩)]; exact hL₂_agr.1 r c hr
        · rw [hL₃_coe r c, hL₂_agr.2 r c hc]
          rcases eq_or_ne r k₀ with rfl | hr0
          · simp [Fin.ne_of_gt (show c < k₀ from hc)]
          · rcases eq_or_ne r k₁ with rfl | hr1
            · simp [Fin.ne_of_gt (show c < k₁ from Nat.lt_succ_of_lt hc)]
            · simp [hr0, hr1]
        · rw [hL₃_coe k₀ k₀, ite_eq_left (Or.inl rfl), hm1]; norm_num
        · rw [hL₃_coe i k₀, hM₂_col i hi]; split_ifs <;> simp
        · dsimp only [matL1]
          refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun c _ ↦ ?_
          rw [hL₃_coe r c]; split_ifs <;> simp [Int.natAbs_neg]
    obtain ⟨L₃, hL₃_agr, hL₃_kk, hL₃_col, hL₃_ep, hL₃_L1⟩ := hL₃
    let M₃ := L₃ * M₂
    have hrow_clear : ∀ s : ℕ, k + 1 ≤ s → s ≤ n →
        ∃ R : Matrix.SpecialLinearGroup (Fin n) ℤ,
          AgreesIdBelow k (M₃ * R) ∧ (∀ i : Fin n, (M₃ * R).1 i k₀ = M₃.1 i k₀) ∧
          (∀ j : Fin n, k < j.val → j.val < s → (M₃ * R).1 k₀ j = 0) ∧
          IsElemProd ((s - (k + 1)) * (256 * logB (matL1 M₃.1) ^ 4)) R ∧
          matL1 (M₃ * R).1 ≤ matL1 M₃.1 := by
      intro s hs_lo hs_hi
      induction s with
      | zero => omega
      | succ s ih =>
        by_cases hs_eq : s = k
        · subst hs_eq
          exact ⟨1, by simpa using hL₃_agr, fun _ ↦ by simp, fun j hj1 hj2 ↦ by omega,
            by simpa using isElemProd_one, by simp⟩
        · obtain ⟨R₀, hR₀_agr, hR₀_col, hR₀_row, hR₀_ep, hR₀_L1⟩ := ih (by omega) (by omega)
          let j₀ : Fin n := ⟨s, hs_hi⟩
          have hkj : k₀ ≠ j₀ := Fin.ne_of_lt (by change k < s; omega)
          let c := -(M₃ * R₀).1 k₀ j₀
          let E_r := Matrix.SpecialLinearGroup.transvection hkj c
          have hmul_r : ∀ a b : Fin n, ((M₃ * R₀) * E_r).1 a b =
              if b = j₀ then (M₃ * R₀).1 a j₀ + c * (M₃ * R₀).1 a k₀ else (M₃ * R₀).1 a b := by
            intro a b
            change ((M₃ * R₀).1 * _root_.Matrix.transvection k₀ j₀ c) a b = _
            rw [_root_.Matrix.transvection, Matrix.mul_add, Matrix.mul_one, Matrix.add_apply,
              Matrix.mul_apply]
            by_cases hb : b = j₀
            · subst hb; simp [Matrix.single_apply, mul_comm]
            · simp [hb, Ne.symm hb]
          have hcol_k : ∀ a : Fin n, (M₃ * R₀).1 a k₀ = if a = k₀ then 1 else 0 := fun a ↦ by
            rw [hR₀_col a]
            by_cases ha : a = k₀
            · subst ha; simp only [↓reduceIte]; exact hL₃_kk
            · simp only [ha, ↓reduceIte]; exact hL₃_col a ha
          have honly : ∀ a b : Fin n, ((M₃ * R₀) * E_r).1 a b =
              if a = k₀ ∧ b = j₀ then 0 else (M₃ * R₀).1 a b := fun a b ↦ by
            rw [hmul_r a b]
            by_cases hb : b = j₀
            · subst hb; rw [ite_eq_left rfl, hcol_k a]
              by_cases ha : a = k₀
              · subst ha; simp [c]
              · simp [ha]
            · rw [ite_eq_right hb, ite_eq_right (fun h ↦ hb h.2)]
          have hc_le : c.natAbs ≤ matL1 M₃.1 := by
            have h1 : c.natAbs ≤ matL1 (M₃ * R₀).1 := by
              rw [Int.natAbs_neg]
              exact (Finset.single_le_sum (f := fun j ↦ ((M₃ * R₀).1 k₀ j).natAbs)
                  (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j₀)).trans
                (Finset.single_le_sum (f := fun i ↦ ∑ j : Fin n, ((M₃ * R₀).1 i j).natAbs)
                  (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ k₀))
            exact h1.trans hR₀_L1
          have hE_ep := isElemProd_mono
            (Nat.mul_le_mul_left 256 (Nat.pow_le_pow_left (logB_mono hc_le) 4))
            (isElemProd_transvection_int hn hkj c)
          refine ⟨R₀ * E_r, ⟨fun a b ha ↦ ?_, fun a b hb ↦ ?_⟩, fun i ↦ ?_, fun j hj1 hj2 ↦ ?_,
            ?_, ?_⟩
          · rw [← mul_assoc, honly a b, ite_eq_right (fun h ↦ (Fin.ne_of_lt ha) h.1)]
            exact hR₀_agr.1 a b ha
          · rw [← mul_assoc, honly a b,
              ite_eq_right (fun h ↦ (Fin.ne_of_lt (by change b.val < s; omega)) h.2)]
            exact hR₀_agr.2 a b hb
          · rw [← mul_assoc, honly i k₀, ite_eq_right (fun h ↦ hkj h.2)]; exact hR₀_col i
          · rw [← mul_assoc, honly k₀ j]
            by_cases hj : j = j₀
            · subst hj; simp
            · rw [ite_eq_right (fun h ↦ hj h.2)]
              exact hR₀_row j hj1 (by have : j.val ≠ s := fun h ↦ hj (Fin.ext h); omega)
          · have hsub : s + 1 - (k + 1) = (s - (k + 1)) + 1 := by omega
            rw [hsub, Nat.succ_mul]
            exact isElemProd_mul hR₀_ep hE_ep
          · rw [← mul_assoc]
            refine (Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun b _ ↦ ?_).trans hR₀_L1
            rw [honly a b]; split_ifs <;> simp
    obtain ⟨R, hR_agr, hR_col, hR_row, hR_ep, hR_L1⟩ := hrow_clear n (by omega) le_rfl
    have hM₂_le : matL1 M₂.1 ≤ K_sw * 2 ^ D_sw * (matL1 M.1 + 2) ^ D_sw := by
      have h1 : matL1 M₁.1 + 2 ≤ 2 * (matL1 M.1 + 2) := by
        dsimp only [M₁]; linarith [hL₁_L1]
      calc matL1 M₂.1 ≤ K_sw * (matL1 M₁.1 + 2) ^ D_sw := hL₂_L1
        _ ≤ K_sw * (2 * (matL1 M.1 + 2)) ^ D_sw :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h1 _)
        _ = K_sw * 2 ^ D_sw * (matL1 M.1 + 2) ^ D_sw := by rw [mul_pow, mul_assoc]
    have hM₃_le : matL1 M₃.1 ≤ K_sw * 2 ^ D_sw * (matL1 M.1 + 2) ^ D_sw := hL₃_L1 ▸ hM₂_le
    have hlogM₁ : logB (matL1 M₁.1) ≤ 3 * logB (matL1 M.1) := by
      have hm_lt := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (matL1 M.1 + 2)
      have h1M : matL1 M₁.1 + 2 ≤ 2 * (matL1 M.1 + 2) := by dsimp only [M₁]; linarith [hL₁_L1]
      have hlt : matL1 M₁.1 + 2 < 2 ^ (Nat.log 2 (matL1 M.1 + 2) + 2) := by
        calc matL1 M₁.1 + 2 ≤ 2 * (matL1 M.1 + 2) := h1M
          _ < 2 * 2 ^ (Nat.log 2 (matL1 M.1 + 2) + 1) :=
              Nat.mul_lt_mul_of_pos_left hm_lt (by norm_num)
          _ = 2 ^ (Nat.log 2 (matL1 M.1 + 2) + 2) := by rw [← pow_succ']
      have hle : Nat.log 2 (matL1 M₁.1 + 2) ≤ Nat.log 2 (matL1 M.1 + 2) + 1 :=
        Nat.lt_succ_iff.mp ((Nat.log_lt_iff_lt_pow (by norm_num) (by omega)).mpr hlt)
      have h1 := one_le_logB (matL1 M.1)
      dsimp only [logB] at h1 ⊢; omega
    have hlogM₃ : logB (matL1 M₃.1) ≤
        (D_sw + 2) * (logB (K_sw * 2 ^ D_sw) + 1) * logB (matL1 M.1) := by
      have h1 := (logB_mono hM₃_le).trans (logB_poly_bound (K_sw * 2 ^ D_sw) D_sw (matL1 M.1))
      have h1m := one_le_logB (matL1 M.1)
      have h1K := one_le_logB (K_sw * 2 ^ D_sw)
      have hle_sum : logB (K_sw * 2 ^ D_sw) + logB (matL1 M.1) ≤
          (logB (K_sw * 2 ^ D_sw) + 1) * logB (matL1 M.1) := by nlinarith
      calc logB (matL1 M₃.1)
          ≤ (D_sw + 2) * (logB (K_sw * 2 ^ D_sw) + logB (matL1 M.1)) := h1
        _ ≤ (D_sw + 2) * ((logB (K_sw * 2 ^ D_sw) + 1) * logB (matL1 M.1)) :=
            Nat.mul_le_mul_left _ hle_sum
        _ = (D_sw + 2) * (logB (K_sw * 2 ^ D_sw) + 1) * logB (matL1 M.1) := by ring
    have h1m := one_le_logB (matL1 M.1)
    have hpow5 := Nat.one_le_pow 5 _ h1m
    have hL_ep : IsElemProd (C_step * logB (matL1 M.1) ^ 5) (L₃ * L₂ * L₁) := by
      have hL₁_ep' := isElemProd_mono (by nlinarith : 1 ≤ 1 * logB (matL1 M.1) ^ 5) hL₁_ep
      have hL₂_ep' : IsElemProd (C_sw * (3 * (logB 2 + 1)) ^ 5 * logB (matL1 M.1) ^ 5) L₂ := by
        have h3 : logB (matL1 M₁.1) ≤ 3 * (logB 2 + 1) * logB (matL1 M.1) := by
          have : 1 ≤ logB 2 + 1 := by omega
          calc logB (matL1 M₁.1) ≤ 3 * logB (matL1 M.1) := hlogM₁
            _ ≤ 3 * (logB 2 + 1) * logB (matL1 M.1) := by nlinarith
        have hmul : C_sw * logB (matL1 M₁.1) ^ 5 ≤
            C_sw * (3 * (logB 2 + 1)) ^ 5 * logB (matL1 M.1) ^ 5 := by
          calc C_sw * logB (matL1 M₁.1) ^ 5
              ≤ C_sw * (3 * (logB 2 + 1) * logB (matL1 M.1)) ^ 5 :=
                Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h3 5)
            _ = _ := by ring
        exact isElemProd_mono hmul hL₂_ep
      have hL₃_ep' := isElemProd_mono (by nlinarith : 6 ≤ 6 * logB (matL1 M.1) ^ 5) hL₃_ep
      refine isElemProd_mono ?_ (isElemProd_mul (isElemProd_mul hL₃_ep' hL₂_ep') hL₁_ep')
      dsimp only [C_step]
      have : 0 ≤ n * 256 * ((D_sw + 2) * (logB (K_sw * 2 ^ D_sw) + 1)) ^ 4 *
          logB (matL1 M.1) ^ 5 := Nat.zero_le _
      nlinarith
    have hR_ep' : IsElemProd (C_step * logB (matL1 M.1) ^ 5) R := by
      have hsub_le : n - (k + 1) ≤ n := Nat.sub_le _ _
      have hmul : (n - (k + 1)) * (256 * logB (matL1 M₃.1) ^ 4) ≤
          C_step * logB (matL1 M.1) ^ 5 := by
        calc (n - (k + 1)) * (256 * logB (matL1 M₃.1) ^ 4)
            ≤ n * (256 * ((D_sw + 2) * (logB (K_sw * 2 ^ D_sw) + 1) * logB (matL1 M.1)) ^ 4) :=
              Nat.mul_le_mul hsub_le (Nat.mul_le_mul_left 256 (Nat.pow_le_pow_left hlogM₃ 4))
          _ = n * 256 * ((D_sw + 2) * (logB (K_sw * 2 ^ D_sw) + 1)) ^ 4 * logB (matL1 M.1) ^ 4 := by
              ring
          _ ≤ n * 256 * ((D_sw + 2) * (logB (K_sw * 2 ^ D_sw) + 1)) ^ 4 * logB (matL1 M.1) ^ 5 :=
              Nat.mul_le_mul_left _ (Nat.pow_le_pow_right h1m (by omega))
          _ ≤ C_step * logB (matL1 M.1) ^ 5 := by
              dsimp only [C_step]; rw [add_mul, add_mul, add_mul]; exact Nat.le_add_left _ _
      exact isElemProd_mono hmul hR_ep
    refine ⟨L₃ * L₂ * L₁, R, ?_, hL_ep, hR_ep', ?_⟩
    · have heq : L₃ * L₂ * L₁ * M * R = M₃ * R := by simp [M₃, M₂, M₁, mul_assoc]
      rw [heq]
      refine ⟨fun r c hr ↦ ?_, fun r c hc ↦ ?_⟩
      · by_cases hrk : r.val < k
        · exact hR_agr.1 r c hrk
        · have hr0 : r = k₀ := Fin.ext (by dsimp only [k₀]; have : r.val < k + 1 := hr; omega)
          subst hr0
          rcases lt_trichotomy c.val k with hc1 | hc2 | hc3
          · exact hR_agr.2 k₀ c hc1
          · have hc0 : c = k₀ := Fin.ext hc2
            subst hc0; rw [hR_col k₀, hL₃_kk]; simp
          · rw [hR_row c hc3 c.isLt, ite_eq_right (Fin.ne_of_lt hc3)]
      · by_cases hck : c.val < k
        · exact hR_agr.2 r c hck
        · have hc0 : c = k₀ := Fin.ext (by dsimp only [k₀]; have : c.val < k + 1 := hc; omega)
          subst hc0; rw [hR_col r]
          by_cases hr0 : r = k₀
          · subst hr0; simp only [↓reduceIte]; exact hL₃_kk
          · simp only [hr0, ↓reduceIte]; exact hL₃_col r hr0
    · have heq : L₃ * L₂ * L₁ * M * R = M₃ * R := by simp [M₃, M₂, M₁, mul_assoc]
      rw [heq]
      calc matL1 (M₃ * R).1 ≤ matL1 M₃.1 := hR_L1
        _ ≤ K_sw * 2 ^ D_sw * (matL1 M.1 + 2) ^ D_sw := hM₃_le
        _ ≤ K_sw * 2 ^ D_sw * (matL1 M.1 + 2) ^ (D_sw + 1) := by gcongr; omega

private lemma agreesIdBelow_reduce {n : ℕ} (hn : 3 ≤ n) :
    ∀ m : ℕ, m ≤ n →
      ∃ C D K : ℕ, 1 ≤ K ∧ ∀ M : Matrix.SpecialLinearGroup (Fin n) ℤ,
        ∃ L R : Matrix.SpecialLinearGroup (Fin n) ℤ,
          AgreesIdBelow m (L * M * R) ∧
          IsElemProd (C * logB (matL1 M.1) ^ 5) L ∧
          IsElemProd (C * logB (matL1 M.1) ^ 5) R ∧
          matL1 (L * M * R).1 ≤ K * (matL1 M.1 + 2) ^ D := by
  intro m hm
  induction m with
  | zero =>
    exact ⟨0, 1, 1, le_rfl, fun M ↦ ⟨1, 1, ⟨fun _ _ h ↦ by omega, fun _ _ h ↦ by omega⟩,
      by simpa using isElemProd_one, by simpa using isElemProd_one, by simp⟩⟩
  | succ m ih =>
    obtain ⟨C₀, D₀, K₀, hK₀, ihM⟩ := ih (by omega)
    obtain ⟨C₁, D₁, K₁, hK₁, hstep⟩ := step_agreesIdBelow hn (k := m) hm
    let mult := (D₀ + 2) * (logB K₀ + 1)
    refine ⟨C₀ + C₁ * mult ^ 5, D₀ * D₁, K₁ * (K₀ + 2) ^ D₁,
      Nat.succ_le_of_lt (Nat.mul_pos hK₁ (Nat.one_le_pow _ _ (by omega))), fun M ↦ ?_⟩
    obtain ⟨L₀, R₀, hagr0, hL₀, hR₀, hL1_0⟩ := ihM M
    let M' := L₀ * M * R₀
    obtain ⟨L₁, R₁, hagr1, hL₁, hR₁, hL1_1⟩ := hstep M' hagr0
    have hlogM' : logB (matL1 M'.1) ≤ mult * logB (matL1 M.1) := by
      have h1 := (logB_mono hL1_0).trans (logB_poly_bound K₀ D₀ (matL1 M.1))
      have h1m := one_le_logB (matL1 M.1)
      have h1K := one_le_logB K₀
      have hle_sum : logB K₀ + logB (matL1 M.1) ≤ (logB K₀ + 1) * logB (matL1 M.1) := by
        nlinarith
      dsimp only [mult]
      calc logB (matL1 M'.1) ≤ (D₀ + 2) * (logB K₀ + logB (matL1 M.1)) := h1
        _ ≤ (D₀ + 2) * ((logB K₀ + 1) * logB (matL1 M.1)) := Nat.mul_le_mul_left _ hle_sum
        _ = (D₀ + 2) * (logB K₀ + 1) * logB (matL1 M.1) := by ring
    have hmul_ep : C₁ * logB (matL1 M'.1) ^ 5 ≤ C₁ * mult ^ 5 * logB (matL1 M.1) ^ 5 := by
      calc C₁ * logB (matL1 M'.1) ^ 5 ≤ C₁ * (mult * logB (matL1 M.1)) ^ 5 :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hlogM' 5)
        _ = C₁ * mult ^ 5 * logB (matL1 M.1) ^ 5 := by ring
    refine ⟨L₁ * L₀, R₀ * R₁, ?_, ?_, ?_, ?_⟩
    · simpa [M', mul_assoc] using hagr1
    · rw [add_mul, add_comm]
      exact isElemProd_mul (isElemProd_mono hmul_ep hL₁) hL₀
    · rw [add_mul]
      exact isElemProd_mul hR₀ (isElemProd_mono hmul_ep hR₁)
    · have heq : (L₁ * L₀) * M * (R₀ * R₁) = L₁ * M' * R₁ := by simp [M', mul_assoc]
      rw [heq]
      have hbase : matL1 M'.1 + 2 ≤ (K₀ + 2) * (matL1 M.1 + 2) ^ D₀ := by
        have h1 : 1 ≤ (matL1 M.1 + 2) ^ D₀ := Nat.one_le_pow _ _ (by omega)
        have hM' : matL1 M'.1 + 2 ≤ K₀ * (matL1 M.1 + 2) ^ D₀ + 2 := Nat.add_le_add_right hL1_0 2
        calc matL1 M'.1 + 2 ≤ K₀ * (matL1 M.1 + 2) ^ D₀ + 2 := hM'
          _ ≤ K₀ * (matL1 M.1 + 2) ^ D₀ + 2 * (matL1 M.1 + 2) ^ D₀ := by nlinarith
          _ = (K₀ + 2) * (matL1 M.1 + 2) ^ D₀ := by ring
      calc matL1 (L₁ * M' * R₁).1 ≤ K₁ * (matL1 M'.1 + 2) ^ D₁ := hL1_1
        _ ≤ K₁ * ((K₀ + 2) * (matL1 M.1 + 2) ^ D₀) ^ D₁ :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hbase _)
        _ = K₁ * ((K₀ + 2) ^ D₁ * ((matL1 M.1 + 2) ^ D₀) ^ D₁) := by rw [mul_pow]
        _ = K₁ * (K₀ + 2) ^ D₁ * (matL1 M.1 + 2) ^ (D₀ * D₁) := by rw [← pow_mul]; ring

/-- **Poly-logarithmic elementary word-length bound in `SL(n, ℤ)` (`3 ≤ n`)**: every matrix
`γ : SL(n, ℤ)` factors as a product of at most `C * (Nat.log 2 (‖γ‖₁ + 2) + 1) ^ 5`
unit transvections `e_{ij}(±1)` (`i ≠ j`). -/
theorem exists_polylog_unitTransvection_list_slInt {n : ℕ} (hn : 3 ≤ n) :
    ∃ C : ℕ, ∀ γ : Matrix.SpecialLinearGroup (Fin n) ℤ,
      ∃ ts : List (Matrix.SpecialLinearGroup (Fin n) ℤ),
        ts.length ≤ C * (Nat.log 2 (∑ i : Fin n, ∑ j : Fin n, (γ.1 i j).natAbs + 2) + 1) ^ 5 ∧
        (∀ t ∈ ts, ∃ (i j : Fin n) (hij : i ≠ j) (s : Bool),
          t = Matrix.SpecialLinearGroup.transvection hij (if s then 1 else -1)) ∧
        γ = ts.prod := by
  obtain ⟨C, _, _, _, hred⟩ := agreesIdBelow_reduce hn n le_rfl
  refine ⟨2 * C, fun γ ↦ ?_⟩
  obtain ⟨L, R, hagr, hL, hR, -⟩ := hred γ
  have hid : L * γ * R = 1 := Subtype.ext (by
    ext i j; rw [hagr.1 i j i.isLt]; simp [Matrix.one_apply])
  have hγ : γ = L⁻¹ * R⁻¹ := by
    calc γ = L⁻¹ * (L * γ * R) * R⁻¹ := by group
      _ = L⁻¹ * 1 * R⁻¹ := by rw [hid]
      _ = L⁻¹ * R⁻¹ := by simp
  have hep : IsElemProd (2 * C * logB (matL1 γ.1) ^ 5) (L⁻¹ * R⁻¹) := by
    rw [two_mul, add_mul]
    exact isElemProd_mul (isElemProd_inv hL) (isElemProd_inv hR)
  rw [← hγ] at hep
  exact hep

/-- **Poly-logarithmic cocycle growth for `SL(n, ℤ)` (`3 ≤ n`)**: for every affine isometric
action `ρ` of `Dynamics.specialLinearIntSubgroup n` on a real normed space `E`, the translation
cocycle grows at most as `A * (1 + Real.log (2 + ∑ i j, |γ i j|)) ^ 5`. -/
theorem norm_cocycle_slInt_le {n : ℕ} (hn : 3 ≤ n) {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ρ : Dynamics.specialLinearIntSubgroup n →* (E ≃ᵃⁱ[ℝ] E)) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ γ : Dynamics.specialLinearIntSubgroup n,
      ‖AffineIsometryEquiv.cocycle ρ γ‖ ≤
        A * (1 + Real.log (2 + ∑ i : Fin n, ∑ j : Fin n, |γ.1.1 i j|)) ^ 5 := by
  obtain ⟨C, hC⟩ := exists_polylog_unitTransvection_list_slInt hn
  let toSub : Matrix.SpecialLinearGroup (Fin n) ℤ →* Dynamics.specialLinearIntSubgroup n :=
    { toFun := fun g ↦ ⟨Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) g,
        (Dynamics.mem_specialLinearIntSubgroup_iff _).mpr ⟨g, rfl⟩⟩
      map_one' := Subtype.ext (by simp)
      map_mul' := fun a b ↦ Subtype.ext (by simp) }
  let M : ℝ := ∑ i : Fin n, ∑ j : Fin n,
    if hij : i ≠ j then
      ‖AffineIsometryEquiv.cocycle ρ (toSub (Matrix.SpecialLinearGroup.transvection hij 1))‖ +
      ‖AffineIsometryEquiv.cocycle ρ (toSub (Matrix.SpecialLinearGroup.transvection hij (-1)))‖
    else 0
  have hM_nn : 0 ≤ M :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> positivity
  have hgen_le : ∀ (i j : Fin n) (hij : i ≠ j) (s : Bool),
      ‖AffineIsometryEquiv.cocycle ρ
        (toSub (Matrix.SpecialLinearGroup.transvection hij (if s then 1 else -1)))‖ ≤ M := by
    intro i j hij s
    refine le_trans ?_ (Finset.single_le_sum (fun a _ ↦ Finset.sum_nonneg fun b _ ↦ by
      split_ifs <;> positivity) (Finset.mem_univ i))
    refine le_trans ?_ (Finset.single_le_sum (fun b _ ↦ by
      split_ifs <;> positivity) (Finset.mem_univ j))
    rw [dite_eq_left hij]
    cases s <;> simp
  have hprod_le : ∀ ts : List (Matrix.SpecialLinearGroup (Fin n) ℤ),
      (∀ t ∈ ts, ∃ (i j : Fin n) (hij : i ≠ j) (s : Bool),
        t = Matrix.SpecialLinearGroup.transvection hij (if s then 1 else -1)) →
      ‖AffineIsometryEquiv.cocycle ρ (toSub ts.prod)‖ ≤ (ts.length : ℝ) * M := by
    intro ts hts
    induction ts with
    | nil => simp
    | cons t ts ih =>
      obtain ⟨i, j, hij, s, rfl⟩ := hts t (List.mem_cons_self)
      have h1 := hgen_le i j hij s
      have h2 := ih fun u hu ↦ hts u (List.mem_cons_of_mem _ hu)
      rw [List.prod_cons, map_mul]
      have htri := AffineIsometryEquiv.norm_cocycle_mul_le ρ
        (toSub (Matrix.SpecialLinearGroup.transvection hij (if s then 1 else -1)))
        (toSub ts.prod)
      rw [List.length_cons, Nat.cast_succ, add_mul, one_mul]
      linarith
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_le : Real.log 2 ≤ 1 := by
    rw [← Real.exp_le_exp, Real.exp_log (by norm_num)]
    linarith [Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)]
  refine ⟨(C : ℝ) * (Real.log 2)⁻¹ ^ 5 * M, by positivity, fun γ ↦ ?_⟩
  obtain ⟨γ₀, hγ₀⟩ := (Dynamics.mem_specialLinearIntSubgroup_iff γ.1).mp γ.2
  have hγ_eq : toSub γ₀ = γ := Subtype.ext hγ₀
  obtain ⟨ts, hts_len, hts_mem, rfl⟩ := hC γ₀
  have hsum_eq : ((∑ i : Fin n, ∑ j : Fin n, (ts.prod.1 i j).natAbs : ℕ) : ℝ) =
      ∑ i : Fin n, ∑ j : Fin n, |γ.1.1 i j| := by
    rw [← hγ_eq]; push_cast
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    change ((ts.prod.1 i j).natAbs : ℝ) = |(ts.prod.1 i j : ℝ)|
    rw [← Int.cast_abs, Int.abs_eq_natAbs]; simp
  let S : ℕ := ∑ i : Fin n, ∑ j : Fin n, (ts.prod.1 i j).natAbs
  have hnat_log : (Nat.log 2 (S + 2) + 1 : ℝ) ≤
      (Real.log 2)⁻¹ * (1 + Real.log (2 + ∑ i : Fin n, ∑ j : Fin n, |γ.1.1 i j|)) := by
    have hpow : ((2 ^ Nat.log 2 (S + 2) : ℕ) : ℝ) ≤ (S + 2 : ℝ) := by
      exact_mod_cast Nat.pow_log_le_self 2 (by omega)
    have hlog_le : (Nat.log 2 (S + 2) : ℝ) * Real.log 2 ≤ Real.log (2 + (S : ℝ)) := by
      have h1 : Real.log ((2 : ℝ) ^ Nat.log 2 (S + 2)) ≤ Real.log (2 + (S : ℝ)) :=
        Real.log_le_log (by positivity) (by push_cast at hpow ⊢; linarith)
      simpa [Real.log_pow] using h1
    have hdiv : (Nat.log 2 (S + 2) : ℝ) ≤ (Real.log 2)⁻¹ * Real.log (2 + (S : ℝ)) := by
      rw [inv_mul_eq_div, le_div_iff₀ hlog2_pos]; exact hlog_le
    have h1_le : (1 : ℝ) ≤ (Real.log 2)⁻¹ := (one_le_inv₀ hlog2_pos).mpr hlog2_le
    have hS : (S : ℝ) = ∑ i : Fin n, ∑ j : Fin n, |γ.1.1 i j| := hsum_eq
    rw [hS] at hdiv; nlinarith
  have hlen_real : (ts.length : ℝ) ≤
      (C : ℝ) * (Real.log 2)⁻¹ ^ 5 *
        (1 + Real.log (2 + ∑ i : Fin n, ∑ j : Fin n, |γ.1.1 i j|)) ^ 5 := by
    have hlen1 : (ts.length : ℝ) ≤ (C : ℝ) * ((Nat.log 2 (S + 2) + 1 : ℕ) : ℝ) ^ 5 := by
      exact_mod_cast hts_len
    have hpow5 : ((Nat.log 2 (S + 2) + 1 : ℕ) : ℝ) ^ 5 ≤
        ((Real.log 2)⁻¹ * (1 + Real.log (2 + ∑ i : Fin n, ∑ j : Fin n, |γ.1.1 i j|))) ^ 5 := by
      push_cast; exact pow_le_pow_left₀ (by positivity) hnat_log 5
    calc (ts.length : ℝ)
        ≤ (C : ℝ) * ((Real.log 2)⁻¹ *
            (1 + Real.log (2 + ∑ i : Fin n, ∑ j : Fin n, |γ.1.1 i j|))) ^ 5 :=
          hlen1.trans (mul_le_mul_of_nonneg_left hpow5 (Nat.cast_nonneg C))
      _ = _ := by ring
  calc ‖AffineIsometryEquiv.cocycle ρ γ‖
      = ‖AffineIsometryEquiv.cocycle ρ (toSub ts.prod)‖ := by rw [hγ_eq]
    _ ≤ (ts.length : ℝ) * M := hprod_le ts hts_mem
    _ ≤ _ := mul_le_mul_of_nonneg_right hlen_real hM_nn
    _ = _ := by ring

end PolyLogWordLength

section Witnesses

/-- Positive `[Nontrivial]` witness: `SL(3, ℤ)` admits poly-logarithmic unit-transvection
factorizations. -/
theorem exists_polylog_unitTransvection_list_sl3Int :
    ∃ C : ℕ, ∀ γ : Matrix.SpecialLinearGroup (Fin 3) ℤ,
      ∃ ts : List (Matrix.SpecialLinearGroup (Fin 3) ℤ),
        ts.length ≤ C * (Nat.log 2 (∑ i : Fin 3, ∑ j : Fin 3, (γ.1 i j).natAbs + 2) + 1) ^ 5 ∧
        (∀ t ∈ ts, ∃ (i j : Fin 3) (hij : i ≠ j) (s : Bool),
          t = Matrix.SpecialLinearGroup.transvection hij (if s then 1 else -1)) ∧
        γ = ts.prod :=
  exists_polylog_unitTransvection_list_slInt (by norm_num)

/-- Negative / sharpness `[Nontrivial]` witness: for every `n ≥ 2`, the unit-transvection word
length on `SL(n, ℤ)` is unbounded (no constant bound suffices). -/
theorem unbounded_unitTransvection_length_slInt {n : ℕ} (hn : 2 ≤ n) (L : ℕ) :
    ∃ γ : Matrix.SpecialLinearGroup (Fin n) ℤ,
      ∀ ts : List (Matrix.SpecialLinearGroup (Fin n) ℤ),
        (∀ t ∈ ts, ∃ (i j : Fin n) (hij : i ≠ j) (s : Bool),
          t = Matrix.SpecialLinearGroup.transvection hij (if s then 1 else -1)) →
        γ = ts.prod → L < ts.length := by
  have hmat_step : ∀ (t A : Matrix (Fin n) (Fin n) ℤ),
      (∃ (i j : Fin n) (hij : i ≠ j) (s : Bool),
        t = (Matrix.SpecialLinearGroup.transvection hij (if s then 1 else -1)).1) →
      matL1 (t * A) ≤ 2 * matL1 A := by
    rintro t A ⟨i, j, hij, s, rfl⟩
    have ht_mul : ∀ r c : Fin n,
        ((Matrix.SpecialLinearGroup.transvection hij (if s then (1 : ℤ) else -1)).1 * A) r c =
          if r = i then A i c + (if s then 1 else -1) * A j c else A r c := fun r c ↦ by
      change (_root_.Matrix.transvection i j (if s then (1 : ℤ) else -1) * A) r c = _
      rw [_root_.Matrix.transvection, Matrix.add_mul, Matrix.one_mul, Matrix.add_apply,
        Matrix.mul_apply]
      by_cases hr : r = i
      · subst hr; simp [Matrix.single_apply]
      · simp [hr, Ne.symm hr]
    dsimp only [matL1]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    have hA_split : ∑ r : Fin n, ∑ c : Fin n, (A r c).natAbs =
        ∑ c : Fin n, (A i c).natAbs +
          ∑ r ∈ Finset.univ.erase i, ∑ c : Fin n, (A r c).natAbs :=
      (Finset.add_sum_erase Finset.univ (fun r ↦ ∑ c : Fin n, (A r c).natAbs)
        (Finset.mem_univ i)).symm
    have hother : ∑ r ∈ Finset.univ.erase i,
        ∑ c : Fin n, (((Matrix.SpecialLinearGroup.transvection hij
          (if s then (1 : ℤ) else -1)).1 * A) r c).natAbs =
        ∑ r ∈ Finset.univ.erase i, ∑ c : Fin n, (A r c).natAbs :=
      Finset.sum_congr rfl fun r hr ↦ Finset.sum_congr rfl fun c _ ↦ by
        rw [ht_mul r c, ite_eq_right (Finset.mem_erase.mp hr).1]
    have hrow : ∑ c : Fin n, (((Matrix.SpecialLinearGroup.transvection hij
          (if s then (1 : ℤ) else -1)).1 * A) i c).natAbs ≤
        ∑ c : Fin n, (A i c).natAbs + ∑ c : Fin n, (A j c).natAbs := by
      calc ∑ c : Fin n, (((Matrix.SpecialLinearGroup.transvection hij
            (if s then (1 : ℤ) else -1)).1 * A) i c).natAbs
          ≤ ∑ c : Fin n, ((A i c).natAbs + (A j c).natAbs) :=
            Finset.sum_le_sum fun c _ ↦ by
              rw [ht_mul i c, ite_eq_left rfl]
              exact (Int.natAbs_add_le _ _).trans_eq (by cases s <;> simp)
        _ = _ := Finset.sum_add_distrib
    have hj_le : ∑ c : Fin n, (A j c).natAbs ≤ ∑ r : Fin n, ∑ c : Fin n, (A r c).natAbs :=
      Finset.single_le_sum (f := fun r ↦ ∑ c : Fin n, (A r c).natAbs)
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
    have hsum_le : ∑ c : Fin n, (((Matrix.SpecialLinearGroup.transvection hij
            (if s then (1 : ℤ) else -1)).1 * A) i c).natAbs +
          ∑ r ∈ Finset.univ.erase i, ∑ c : Fin n, (((Matrix.SpecialLinearGroup.transvection hij
            (if s then (1 : ℤ) else -1)).1 * A) r c).natAbs ≤
        (∑ c : Fin n, (A i c).natAbs + ∑ c : Fin n, (A j c).natAbs) +
          ∑ r ∈ Finset.univ.erase i, ∑ c : Fin n, (A r c).natAbs := by
      rw [hother]; omega
    rw [hA_split] at hj_le ⊢; omega
  have hprod_le : ∀ ts : List (Matrix.SpecialLinearGroup (Fin n) ℤ),
      (∀ t ∈ ts, ∃ (i j : Fin n) (hij : i ≠ j) (s : Bool),
        t = Matrix.SpecialLinearGroup.transvection hij (if s then 1 else -1)) →
      matL1 ts.prod.1 ≤ n * 2 ^ ts.length := by
    intro ts hts
    induction ts with
    | nil => simp [matL1, Matrix.one_apply, apply_ite Int.natAbs]
    | cons t ts ih =>
      obtain ⟨i, j, hij, s, rfl⟩ := hts t (List.mem_cons_self)
      have h1 := hmat_step _ ts.prod.1 ⟨i, j, hij, s, rfl⟩
      have h2 := ih fun u hu ↦ hts u (List.mem_cons_of_mem _ hu)
      rw [List.prod_cons, Matrix.SpecialLinearGroup.coe_mul, List.length_cons, pow_succ']
      calc matL1 ((Matrix.SpecialLinearGroup.transvection hij (if s then 1 else -1)).1 *
              ts.prod.1)
          ≤ 2 * matL1 ts.prod.1 := h1
        _ ≤ 2 * (n * 2 ^ ts.length) := by omega
        _ = n * (2 * 2 ^ ts.length) := by ring
  let i₀ : Fin n := ⟨0, by omega⟩; let j₀ : Fin n := ⟨1, by omega⟩
  have hij₀ : i₀ ≠ j₀ := Fin.ne_of_lt (show i₀ < j₀ by simp [i₀, j₀])
  let M : ℕ := n * 2 ^ L + 1
  refine ⟨Matrix.SpecialLinearGroup.transvection hij₀ (M : ℤ), fun ts hts heq ↦ ?_⟩
  have hM_le : M ≤ matL1 (Matrix.SpecialLinearGroup.transvection hij₀ (M : ℤ)).1 := by
    have h01 : M = ((Matrix.SpecialLinearGroup.transvection hij₀ (M : ℤ)).1 i₀ j₀).natAbs := by
      simp [Matrix.SpecialLinearGroup.transvection_coe, hij₀]
    calc M = ((Matrix.SpecialLinearGroup.transvection hij₀ (M : ℤ)).1 i₀ j₀).natAbs := h01
      _ ≤ ∑ j : Fin n, ((Matrix.SpecialLinearGroup.transvection hij₀ (M : ℤ)).1 i₀ j).natAbs :=
          Finset.single_le_sum (f := fun j ↦
            ((Matrix.SpecialLinearGroup.transvection hij₀ (M : ℤ)).1 i₀ j).natAbs)
            (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j₀)
      _ ≤ matL1 (Matrix.SpecialLinearGroup.transvection hij₀ (M : ℤ)).1 :=
          Finset.single_le_sum (f := fun i ↦ ∑ j : Fin n,
            ((Matrix.SpecialLinearGroup.transvection hij₀ (M : ℤ)).1 i j).natAbs)
            (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i₀)
  have hpow : n * 2 ^ L + 1 ≤ n * 2 ^ ts.length :=
    hM_le.trans ((congrArg (fun x : SL(n, ℤ) ↦ matL1 x.1) heq).symm ▸ hprod_le ts hts)
  by_contra! hle
  have h2le : n * 2 ^ ts.length ≤ n * 2 ^ L :=
    Nat.mul_le_mul_left n (Nat.pow_le_pow_right (by norm_num) hle)
  omega

end Witnesses

end BanachPropertyT
