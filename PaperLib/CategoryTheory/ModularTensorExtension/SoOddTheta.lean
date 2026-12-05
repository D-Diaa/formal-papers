/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.CategoryTheory.ModularTensorExtension.SoOddLift

/-!
# Type-$B_r$ Quasi-$R$-Matrix Factor $\Theta_{M, S}$ and Swap-Diagonal Intertwining

This file establishes Block-1 $q$-commutativity (`soOddB1Op_qComm_soOddB1Op`), constructs the
explicit rank-$r$ spinor quasi-$R$-matrix factor
$\Theta_{M, S} = \Theta^{(0)} \Theta^{(1)} \cdots \Theta^{(r-1)}$ on $M \otimes S$ (with
$\Theta^{(i)} = 1 + \Delta^{(i)}$, $(\Delta^{(i)})^2 = 0$, explicit inverse `thetaMSInv`,
rank-lift compatibility, base-change compatibility, and weight preservation), and defines the
diagonal weight-pairing matrix `soOddDiagPlus` and swap-diagonal matrix `soOddSwapDiag`,
proving that `soOddSwapDiag` intertwines the $S \otimes M$ action of $E_k, F_k$ with the
twisted coproducts $\widetilde{\Delta}(E_k), \widetilde{\Delta}(F_k)$ (`soOddTdE`, `soOddTdF`).
-/

@[expose] public section

namespace CategoryTheory

open scoped Matrix Kronecker

/-! ### 1. Block-1 $q$-Commutativity (`soOddB1Op_qComm_soOddB1Op`) -/

section Block1QComm

variable {R : Type*} [CommRing R] {s : Rˣ}

private lemma qComm_zero_of_comm_mid {A : Type*} [Ring A] [Algebra R A]
    (u v : R) {a b c : A} (hac : qComm u a c = 0) (hbc : b * c = c * b) :
    qComm u (qComm v a b) c = 0 := by
  have heq : qComm u (qComm v a b) c = qComm v (qComm u a c) b := by
    simp only [qComm_def, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, smul_sub, smul_smul,
      mul_assoc]
    have h2 : a * (b * c) = a * (c * b) := by rw [hbc]
    have h4 : b * (c * a) = c * (b * a) := by rw [← mul_assoc, hbc, mul_assoc]
    rw [h2, h4, mul_comm u v]
    abel
  rw [heq, hac, qComm_zero_left]

private lemma soOddEm_step_right_aux {r : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (M : SoOddQMod r R s ι) :
    ∀ {i j : ℕ}, i < j → j + 1 < r →
      soOddEm M i (j + 1) = qComm (((s⁻¹ ^ 4 : Rˣ) : R)) (soOddEm M i j) (soOddE M j) := by
  intro i j hij hjr
  obtain ⟨d, hd⟩ : ∃ d, j = i + d + 1 := ⟨j - i - 1, by omega⟩
  subst hd
  induction d generalizing i with
  | zero =>
    rw [soOddEm_step M (by omega) hjr, soOddEm_succ M (by omega), soOddEm_succ M (by omega)]
  | succ d ih =>
    rw [soOddEm_step M (i := i) (j := i + (d + 1) + 1 + 1) (by omega) hjr,
      show i + (d + 1) + 1 + 1 = (i + 1) + d + 1 + 1 by omega,
      ih (i := i + 1) (by omega) (by omega),
      soOddEm_step M (i := i) (j := i + (d + 1) + 1) (by omega) (by omega),
      show i + (d + 1) + 1 = (i + 1) + d + 1 by omega]
    exact qComm_comm_right _ _ (soOddE_comm_of_far M (by omega) (by omega) (Or.inl (by omega)))

private lemma soOddEs_step_right_aux {r : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (M : SoOddQMod r R s ι) {i : ℕ} (hi : i + 1 < r) :
    soOddEs M i = qComm (((s⁻¹ ^ 4 : Rˣ) : R)) (soOddEm M i (r - 1)) (soOddE M (r - 1)) := by
  obtain ⟨d, hd, hle⟩ : ∃ d, i = r - 2 - d ∧ d ≤ r - 2 := ⟨r - 2 - i, by omega, by omega⟩
  subst hd
  induction d with
  | zero =>
    simp only [Nat.sub_zero]
    have h1 := soOddEm_succ M (i := r - 2) (by omega)
    rw [show r - 2 + 1 = r - 1 by omega] at h1
    rw [soOddEs_step M (by omega), show r - 2 + 1 = r - 1 by omega, soOddEs_last M (by omega), h1]
  | succ d ih =>
    rw [soOddEs_step M (by omega), show r - 2 - (d + 1) + 1 = r - 2 - d by omega,
      ih (by omega) (by omega), soOddEm_step M (i := r - 2 - (d + 1)) (by omega) (by omega),
      show r - 2 - (d + 1) + 1 = r - 2 - d by omega]
    exact qComm_comm_right _ _ (soOddE_comm_of_far M (by omega) (by omega) (Or.inl (by omega)))

private lemma b2_serre_qComm_id {A : Type*} [Ring A] [Algebra R A] (u : Rˣ) (a b : A)
    (hS1 : qComm (u : R) a (qComm ((u⁻¹ : Rˣ) : R) a b) = 0)
    (hS2 : qComm (u : R) (qComm (1 : R) (qComm ((u⁻¹ : Rˣ) : R) a b) b) b = 0) :
    qComm (u : R) (qComm ((u⁻¹ : Rˣ) : R) a b)
      (qComm (1 : R) (qComm ((u⁻¹ : Rˣ) : R) a b) b) = 0 := by
  set uR : R := (u : R)
  set uiR : R := ((u⁻¹ : Rˣ) : R)
  have hu : uR * uiR = 1 := by exact_mod_cast u.mul_inv
  have hui : uiR * uR = 1 := by exact_mod_cast u.inv_mul
  set c := qComm uiR a b
  set p := qComm (1 : R) c b
  set S1 := qComm uR a c
  set S2 := qComm uR p b
  have h1 : qComm uR c p -
      (uiR • (b * b * S1) - (1 + uiR) • (b * S1 * b) + S1 * b * b - a * S2 + uiR • (S2 * a)) =
      0 := by
    simp only [S1, S2, p, c, qComm_def, one_smul, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc,
      smul_sub, smul_smul, add_smul, mul_assoc, one_mul]
    have hs2 : uR * (uiR * uiR) = uiR := by rw [← mul_assoc, hu, one_mul]
    have hs3 : (1 + uiR) * uR = uR + 1 := by rw [add_mul, one_mul, hui]
    have hs4 : (1 + uiR) * uiR = uiR + uiR * uiR := by rw [add_mul, one_mul]
    simp only [hs2, hs3, hs4, hu, hui, mul_one, add_smul, one_smul]
    abel
  have hzero : uiR • (b * b * S1) - (1 + uiR) • (b * S1 * b) + S1 * b * b -
      a * S2 + uiR • (S2 * a) = 0 := by
    rw [show S1 = 0 from hS1, show S2 = 0 from hS2]; simp
  rw [hzero, sub_zero] at h1
  exact h1

/-- Rank-$2$ Serre identity: $[E_s(0), E_p(0, 1)]_{q^2} = 0$. -/
lemma soOddEs_qComm_soOddEp_last {ι : Type} [Fintype ι] [DecidableEq ι]
    (M : SoOddQMod 2 R s ι) :
    qComm ((s ^ 4 : Rˣ) : R) (soOddEs M 0) (soOddEp M 0 1) = 0 := by
  have hc : soOddEs M 0 = qComm (((s ^ 4)⁻¹ : Rˣ) : R) (soOddE M 0) (soOddE M 1) := by
    rw [soOddEs_step M (by omega), soOddEs_last M (by omega), inv_pow]
  have hp : soOddEp M 0 1 =
      qComm (1 : R) (qComm (((s ^ 4)⁻¹ : Rˣ) : R) (soOddE M 0) (soOddE M 1)) (soOddE M 1) := by
    rw [show (1 : ℕ) = 2 - 1 by rfl, soOddEp_last M (by omega), hc]
  have hS1 : qComm ((s ^ 4 : Rˣ) : R) (soOddE M 0)
      (qComm (((s ^ 4)⁻¹ : Rˣ) : R) (soOddE M 0) (soOddE M 1)) = 0 := by
    have h := soOddE_serre1_left M (i := 0) (j := 1) (by omega) (by omega) (Or.inl rfl)
    simpa [inv_pow] using h
  have hS2 : qComm ((s ^ 4 : Rˣ) : R)
      (qComm (1 : R) (qComm (((s ^ 4)⁻¹ : Rˣ) : R) (soOddE M 0) (soOddE M 1)) (soOddE M 1))
      (soOddE M 1) = 0 := by
    have h := qComm_serre2 (s ^ 4) (M.e_serre2 ⟨1, by omega⟩ ⟨0, by omega⟩ (by simp) (by simp))
    simpa [soOddE_of_lt] using h
  rw [hc, hp]
  exact b2_serre_qComm_id (s ^ 4) (soOddE M 0) (soOddE M 1) hS1 hS2

private lemma b3_serre_qComm_id {A : Type*} [Ring A] [Algebra R A] (u : Rˣ) (a b p : A)
    (hRMB : qComm (u : R) (qComm ((u⁻¹ : Rˣ) : R) a b) b = 0)
    (hRAP : qComm (u : R) a p = 0)
    (hRQB : qComm (u : R) (qComm ((u⁻¹ : Rˣ) : R) p b) b = 0) :
    ((u : R) + ((u⁻¹ : Rˣ) : R)) •
      qComm (u : R) (qComm ((u⁻¹ : Rˣ) : R) a b) (qComm ((u⁻¹ : Rˣ) : R) p b) = 0 := by
  set uR : R := (u : R)
  set uiR : R := ((u⁻¹ : Rˣ) : R)
  have hu : uR * uiR = 1 := by exact_mod_cast u.mul_inv
  have hui : uiR * uR = 1 := by exact_mod_cast u.inv_mul
  set M := qComm uiR a b
  set Q := qComm uiR p b
  set RMB := qComm uR M b
  set RAP := qComm uR a p
  set RQB := qComm uR Q b
  have hid : (uR + uiR) • qComm uR M Q -
      (uR • (p * RMB) - (uiR * uiR) • (RMB * p) + (uiR * uiR) • (b * b * RAP) -
        (1 + uiR * uiR) • (b * RAP * b) + RAP * b * b - a * RQB + uiR • (RQB * a)) = 0 := by
    simp only [RMB, RAP, RQB, M, Q, qComm_def, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc,
      smul_sub, smul_smul, add_smul, mul_assoc]
    have h1 : uR * (uiR * uiR) = uiR := by rw [← mul_assoc, hu, one_mul]
    have h2 : uiR * uiR * uR = uiR := by rw [mul_assoc, hui, mul_one]
    have h7 : (uR + uiR) * uR = uR * uR + 1 := by rw [add_mul, hui]
    have h8 : (uR + uiR) * uiR = 1 + uiR * uiR := by rw [add_mul, hu]
    have h10 : (uR + uiR) * (uiR * uiR) = uiR + uiR * (uiR * uiR) := by
      rw [add_mul, ← mul_assoc uR uiR uiR, hu, one_mul]
    have h12 : (1 + uiR * uiR) * uR = uR + uiR := by rw [add_mul, one_mul, h2]
    simp only [h1, h7, h8, h10, h12, hu, hui, mul_one, add_smul, one_smul]
    abel
  have hzero : uR • (p * RMB) - (uiR * uiR) • (RMB * p) + (uiR * uiR) • (b * b * RAP) -
      (1 + uiR * uiR) • (b * RAP * b) + RAP * b * b - a * RQB + uiR • (RQB * a) = 0 := by
    rw [show RMB = 0 from hRMB, show RAP = 0 from hRAP, show RQB = 0 from hRQB]; simp
  rw [hzero, sub_zero] at hid
  exact hid

/-- Rank $\ge 3$ Serre identity: $[E_m(0, 2), E_p(0, 1)]_{q^2} = 0$ under `SoOddQReg s`. -/
lemma soOddEm02_qComm_soOddEp01 {r : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (M : SoOddQMod r R s ι) (hreg : SoOddQReg s) (hr : 3 ≤ r) :
    qComm ((s ^ 4 : Rˣ) : R) (soOddEm M 0 2) (soOddEp M 0 1) = 0 := by
  have hM : soOddEm M 0 2 = qComm (((s ^ 4)⁻¹ : Rˣ) : R) (soOddE M 0) (soOddE M 1) := by
    rw [soOddEm_step M (by omega) (by omega), soOddEm_succ M (by omega), inv_pow]
  have hQ : soOddEp M 0 1 = qComm (((s ^ 4)⁻¹ : Rˣ) : R) (soOddEp M 0 2) (soOddE M 1) := by
    rw [soOddEp_step M (by omega) (by omega), inv_pow]
  have hRMB : qComm ((s ^ 4 : Rˣ) : R)
      (qComm (((s ^ 4)⁻¹ : Rˣ) : R) (soOddE M 0) (soOddE M 1)) (soOddE M 1) = 0 := by
    simpa [inv_pow] using soOddE_serre1_right M (i := 1) (j := 0) (by omega) (by omega) (Or.inr rfl)
  have hRAP : qComm ((s ^ 4 : Rˣ) : R) (soOddE M 0) (soOddEp M 0 2) = 0 := by
    have h0 := soOddEp_qComm_e0 M (j := 2) (by omega) (by omega)
    have h1 := qComm_eq_zero_swap (s ^ 4)⁻¹ (by rw [← inv_pow]; exact h0)
    simpa [inv_inv] using h1
  have hRQB : qComm ((s ^ 4 : Rˣ) : R)
      (qComm (((s ^ 4)⁻¹ : Rˣ) : R) (soOddEp M 0 2) (soOddE M 1)) (soOddE M 1) = 0 := by
    rw [← hQ]; exact (soOddBlock0E M hreg).ep_e_self 1 (by omega) (by omega)
  rw [hM, hQ]
  apply hreg.matrix_cancel2
  simpa [inv_pow] using b3_serre_qComm_id (s ^ 4) (soOddE M 0) (soOddE M 1) (soOddEp M 0 2)
    hRMB hRAP hRQB

/-- Every interior Block-0 root vector $q$-commutes with $E_p(0, 1)$:
$[X_t^{(0)}, E_p(0, 1)]_{q^2} = 0$. -/
lemma soOddB0Op_qComm_soOddEp01 {r : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (M : SoOddQMod r R s ι) (hreg : SoOddQReg s) (hr : 2 ≤ r) (t : Fin (2 * r - 3)) :
    qComm ((s ^ 4 : Rˣ) : R) (soOddB0Op M t) (soOddEp M 0 1) = 0 := by
  by_cases hr2 : r = 2
  · subst hr2
    have ht0 : t.1 = 0 := by omega
    rw [soOddB0Op_mid M ht0]
    exact soOddEs_qComm_soOddEp_last M
  have hr3 : 3 ≤ r := by omega
  have hb0 := soOddBlock0E M hreg
  have hcomm : ∀ k, 2 ≤ k → k < r → soOddE M k * soOddEp M 0 1 = soOddEp M 0 1 * soOddE M k :=
    fun k hk2 hkr ↦ ((qComm_one_eq_zero_iff _ _).mp
      (hb0.ep_e_far 1 k (by omega) (by omega) (by omega) hkr (by omega) (by omega))).symm
  have hem : ∀ j, 2 ≤ j → j < r →
      qComm ((s ^ 4 : Rˣ) : R) (soOddEm M 0 j) (soOddEp M 0 1) = 0 := by
    intro j hj2 hjr
    induction j with
    | zero => omega
    | succ j ih =>
      by_cases hj1 : j = 1
      · subst hj1; exact soOddEm02_qComm_soOddEp01 M hreg hr3
      · rw [soOddEm_step_right_aux M (by omega) hjr]
        exact qComm_zero_of_comm_mid _ _ (ih (by omega) (by omega)) (hcomm j (by omega) (by omega))
  have hes : qComm ((s ^ 4 : Rˣ) : R) (soOddEs M 0) (soOddEp M 0 1) = 0 := by
    rw [soOddEs_step_right_aux M (by omega)]
    exact qComm_zero_of_comm_mid _ _ (hem (r - 1) (by omega) (by omega))
      (hcomm (r - 1) (by omega) (by omega))
  have hep : ∀ j, 2 ≤ j → j < r →
      qComm ((s ^ 4 : Rˣ) : R) (soOddEp M 0 j) (soOddEp M 0 1) = 0 := by
    intro j hj2 hjr
    obtain ⟨d, hd, hle⟩ : ∃ d, j = r - 1 - d ∧ d ≤ r - 3 := ⟨r - 1 - j, by omega, by omega⟩
    subst hd
    induction d with
    | zero =>
      simp only [Nat.sub_zero]
      rw [soOddEp_last M (by omega)]
      exact qComm_zero_of_comm_mid _ _ hes (hcomm (r - 1) (by omega) (by omega))
    | succ d ih =>
      rw [soOddEp_step M (by omega) (by omega), show r - 1 - (d + 1) + 1 = r - 1 - d by omega]
      exact qComm_zero_of_comm_mid _ _ (ih (by omega) (by omega) (by omega))
        (hcomm (r - 1 - (d + 1)) (by omega) (by omega))
  by_cases h1 : t.1 < r - 2
  · rw [soOddB0Op_of_lt M h1]
    exact hem (t.1 + 2) (by omega) (by omega)
  · by_cases h2 : t.1 = r - 2
    · rw [soOddB0Op_mid M h2]; exact hes
    · rw [soOddB0Op_of_gt M (by omega)]
      exact hep (2 * r - 2 - t.1) (by omega) (by omega)

/-- For every non-complementary ordered pair $a < b$ in `Fin (2 * r - 3)`, the Block-1 operators
satisfy $[X_a^{(1)}, X_b^{(1)}]_{q^2} = 0$. -/
theorem soOddB1Op_qComm_soOddB1Op {r : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (M : SoOddQMod r R s ι) (hreg : SoOddQReg s) (hr : 2 ≤ r)
    (a b : Fin (2 * r - 3)) (hab : a.1 < b.1) (hnc : a.1 + b.1 ≠ 2 * r - 4) :
    qComm ((s ^ 4 : Rˣ) : R) (soOddB1Op M a) (soOddB1Op M b) = 0 := by
  cases r with
  | zero => omega
  | succ r =>
    by_cases hr1 : r = 1
    · omega
    have hr2 : 2 ≤ r := by omega
    by_cases ha0 : a.1 = 0
    · have hB1a : soOddB1Op M a = soOddE M.tail 0 := by
        rw [soOddB1Op_of_lt M (by omega), ha0, zero_add, soOddEm_succ M (by omega), soOddE_tail]
      let b' : Fin (2 * r - 3) := ⟨b.1 - 1, by omega⟩
      have hB1b : soOddB1Op M b = soOddB0Op M.tail b' := by
        have h := soOddB0Op_tail M hr2 b'
        have hbeq : (⟨b'.1 + 1, by omega⟩ : Fin (2 * (r + 1) - 3)) = b :=
          Fin.ext (by simp [b']; omega)
        rw [hbeq] at h; exact h.symm
      rw [hB1a, hB1b]
      have h0 := soOddB0Op_qComm_e0 M.tail hr2 b'
      have h1 := qComm_eq_zero_swap (s ^ 4)⁻¹ (by rw [← inv_pow]; exact h0)
      simpa [inv_inv] using h1
    · let a' : Fin (2 * r - 3) := ⟨a.1 - 1, by omega⟩
      have hB1a : soOddB1Op M a = soOddB0Op M.tail a' := by
        have h := soOddB0Op_tail M hr2 a'
        have haeq : (⟨a'.1 + 1, by omega⟩ : Fin (2 * (r + 1) - 3)) = a :=
          Fin.ext (by simp [a']; omega)
        rw [haeq] at h; exact h.symm
      by_cases hblast : b.1 = 2 * r - 2
      · have hB1b : soOddB1Op M b = soOddEp M.tail 0 1 := by
          rw [soOddB1Op_of_gt M (by omega), show 2 * (r + 1) - 2 - b.1 = 2 by omega, soOddEp_tail]
        rw [hB1a, hB1b]
        exact soOddB0Op_qComm_soOddEp01 M.tail hreg hr2 a'
      · let b' : Fin (2 * r - 3) := ⟨b.1 - 1, by omega⟩
        have hB1b : soOddB1Op M b = soOddB0Op M.tail b' := by
          have h := soOddB0Op_tail M hr2 b'
          have hbeq : (⟨b'.1 + 1, by omega⟩ : Fin (2 * (r + 1) - 3)) = b :=
            Fin.ext (by simp [b']; omega)
          rw [hbeq] at h; exact h.symm
        rw [hB1a, hB1b]
        exact soOddB0Op_qComm_soOddB0Op M.tail hreg hr2 a' b'
          (by simp [a', b']; omega) (by simp [a', b']; omega)

end Block1QComm

/-! ### 2. Block Quasi-$R$-Matrix $\Theta^{(i)}$ and Full Product $\Theta_{M, S}$ -/

section ThetaDefs

variable {R : Type*} [CommRing R]

/-- Long-root difference coefficient $c_m = s^4 - s^{-4}$. -/
def soOddCm (s : Rˣ) : R := ((s ^ 4 : Rˣ) : R) - ((s⁻¹ ^ 4 : Rˣ) : R)

/-- Short-root coefficient $c_s = s^2 - s^{-2}$. -/
def soOddCs (s : Rˣ) : R := ((s ^ 2 : Rˣ) : R) - ((s⁻¹ ^ 2 : Rˣ) : R)

/-- Long-root sum coefficient $c_p = 1 - s^4$. -/
def soOddCp (s : Rˣ) : R := (1 : R) - ((s ^ 4 : Rˣ) : R)

/-- Interior Block-0/1 coefficient for `t : Fin (2 * r - 3)`. -/
def soOddBCoef (r : ℕ) (s : Rˣ) (t : Fin (2 * r - 3)) : R :=
  if t.1 < r - 2 then soOddCm s
  else if t.1 = r - 2 then soOddCs s
  else soOddCp s

@[simp] lemma soOddCm_map {R' : Type*} [CommRing R'] (φ : R →+* R') (s : Rˣ) :
    φ (soOddCm s) = soOddCm (Units.map φ.toMonoidHom s) := by
  simp only [soOddCm, map_sub, Units.val_pow_eq_pow_val, map_pow]; rfl

@[simp] lemma soOddCs_map {R' : Type*} [CommRing R'] (φ : R →+* R') (s : Rˣ) :
    φ (soOddCs s) = soOddCs (Units.map φ.toMonoidHom s) := by
  simp only [soOddCs, map_sub, Units.val_pow_eq_pow_val, map_pow]; rfl

@[simp] lemma soOddCp_map {R' : Type*} [CommRing R'] (φ : R →+* R') (s : Rˣ) :
    φ (soOddCp s) = soOddCp (Units.map φ.toMonoidHom s) := by
  simp only [soOddCp, map_sub, map_one, Units.val_pow_eq_pow_val, map_pow]; rfl

lemma soOddBCoef_of_lt {r : ℕ} (s : Rˣ) {t : Fin (2 * r - 3)} (ht : t.1 < r - 2) :
    soOddBCoef r s t = soOddCm s := by simp [soOddBCoef, ht]

lemma soOddBCoef_mid {r : ℕ} (s : Rˣ) {t : Fin (2 * r - 3)} (ht : t.1 = r - 2) :
    soOddBCoef r s t = soOddCs s := by simp [soOddBCoef, ht]

lemma soOddBCoef_of_gt {r : ℕ} (s : Rˣ) {t : Fin (2 * r - 3)} (ht : r - 2 < t.1) :
    soOddBCoef r s t = soOddCp s := by
  simp [soOddBCoef, show ¬(t.1 < r - 2) by omega, show t.1 ≠ r - 2 by omega]

lemma neg_s4_mul_soOddCm (s : Rˣ) :
    -((s ^ 4 : Rˣ) : R) * soOddCm s = (1 : R) - ((s ^ 4 : Rˣ) : R) * ((s ^ 4 : Rˣ) : R) := by
  have hu : ((s ^ 4 : Rˣ) : R) * ((s⁻¹ ^ 4 : Rˣ) : R) = 1 := by
    rw [← Units.val_mul, ← Units.val_one]; congr 1; rw [inv_pow, mul_inv_cancel]
  unfold soOddCm; linear_combination hu

lemma neg_s4_mul_soOddCs_sq (s : Rˣ) :
    -((s ^ 4 : Rˣ) : R) * (soOddCs s * soOddCs s) = -(soOddCp s * soOddCp s) := by
  have h2 : ((s ^ 2 : Rˣ) : R) * ((s ^ 2 : Rˣ) : R) = ((s ^ 4 : Rˣ) : R) := by
    rw [← Units.val_mul]; congr 1; rw [← pow_add]
  have hu : ((s ^ 2 : Rˣ) : R) * ((s⁻¹ ^ 2 : Rˣ) : R) = 1 := by
    rw [← Units.val_mul, ← Units.val_one]; congr 1; rw [inv_pow, mul_inv_cancel]
  have h4 : ((s ^ 4 : Rˣ) : R) * (((s⁻¹ ^ 2 : Rˣ) : R) * ((s⁻¹ ^ 2 : Rˣ) : R)) = 1 := by
    rw [← h2]; linear_combination (((s ^ 2 : Rˣ) : R) * ((s⁻¹ ^ 2 : Rˣ) : R) + 1) * hu
  unfold soOddCs soOddCp
  linear_combination -((s ^ 4 : Rˣ) : R) * h2 + 2 * ((s ^ 4 : Rˣ) : R) * hu - h4

lemma soOddCs_add_soOddCp_mul_inv_s2 (s : Rˣ) :
    soOddCs s + soOddCp s * ((s⁻¹ ^ 2 : Rˣ) : R) = 0 := by
  have h : ((s ^ 4 : Rˣ) : R) * ((s⁻¹ ^ 2 : Rˣ) : R) = ((s ^ 2 : Rˣ) : R) := by
    rw [← Units.val_mul]; congr 1
    rw [show (4 : ℕ) = 2 + 2 by rfl, pow_add, mul_assoc, inv_pow, mul_inv_cancel, mul_one]
  unfold soOddCs soOddCp; linear_combination -h

/-- The nilpotent Block-$i$ difference operator $\Delta^{(i)}$ on $M \otimes S$. -/
def thetaBlockDiff {r : ℕ} {s : Rˣ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (M : SoOddQMod r R s ι) (i : ℕ) :
    Matrix (ι × (Fin r → Bool)) (ι × (Fin r → Bool)) R :=
  (∑ j ∈ Finset.Ioo i r, soOddCm s • (soOddEm M i j ⊗ₖ spinorFm r R s i j)) +
  soOddCs s • (soOddEs M i ⊗ₖ spinorFs r R s i) +
  (∑ j ∈ Finset.Ioo i r, soOddCp s • (soOddEp M i j ⊗ₖ spinorFpHat r R s i j))

/-- Block-$i$ quasi-$R$-matrix factor $\Theta^{(i)} = 1 + \Delta^{(i)}$ on $M \otimes S$. -/
def thetaBlock {r : ℕ} {s : Rˣ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (M : SoOddQMod r R s ι) (i : ℕ) :
    Matrix (ι × (Fin r → Bool)) (ι × (Fin r → Bool)) R :=
  1 + thetaBlockDiff M i

/-- Inverse Block-$i$ factor $(\Theta^{(i)})^{-1} = 1 - \Delta^{(i)}$. -/
def thetaBlockInv {r : ℕ} {s : Rˣ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (M : SoOddQMod r R s ι) (i : ℕ) :
    Matrix (ι × (Fin r → Bool)) (ι × (Fin r → Bool)) R :=
  1 - thetaBlockDiff M i

/-- Full spinor quasi-$R$-matrix factor
$\Theta_{M, S} = \Theta^{(0)} \Theta^{(1)} \cdots \Theta^{(r-1)}$. -/
def thetaMS {r : ℕ} {s : Rˣ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (M : SoOddQMod r R s ι) :
    Matrix (ι × (Fin r → Bool)) (ι × (Fin r → Bool)) R :=
  ((List.range r).map (thetaBlock M)).prod

/-- Explicit inverse $\Theta_{M, S}^{-1} = (\Theta^{(r-1)})^{-1} \cdots (\Theta^{(0)})^{-1}$. -/
def thetaMSInv {r : ℕ} {s : Rˣ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (M : SoOddQMod r R s ι) :
    Matrix (ι × (Fin r → Bool)) (ι × (Fin r → Bool)) R :=
  (((List.range r).map (thetaBlockInv M)).reverse).prod

lemma thetaBlockDiff_sq_eq_zero {r : ℕ} {s : Rˣ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (M : SoOddQMod r R s ι) (i : ℕ) :
    thetaBlockDiff M i * thetaBlockDiff M i = 0 := by
  have hblock : ∀ y x : ι × (Fin r → Bool), thetaBlockDiff M i y x ≠ 0 →
      ∃ hi : i < r, x.2 ⟨i, hi⟩ = true ∧ y.2 ⟨i, hi⟩ = false := by
    intro y x hne
    have hD : ∀ (A : Matrix ι ι R) (B : Matrix (Fin r → Bool) (Fin r → Bool) R),
        IsBlockIOp r i B → (A ⊗ₖ B) y x ≠ 0 →
        ∃ hi : i < r, x.2 ⟨i, hi⟩ = true ∧ y.2 ⟨i, hi⟩ = false := fun A B hB h ↦
      hB y.2 x.2 (right_ne_zero_of_mul (by simpa [Matrix.kroneckerMap_apply] using h))
    unfold thetaBlockDiff at hne
    simp only [Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] at hne
    by_contra hnot
    apply hne
    have hz1 : ∑ j ∈ Finset.Ioo i r,
        soOddCm s * (soOddEm M i j ⊗ₖ spinorFm r R s i j) y x = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by
        by_cases h0 : (soOddEm M i j ⊗ₖ spinorFm r R s i j) y x = 0
        · rw [h0, mul_zero]
        · exact (hnot (hD _ _ (isBlockIOp_spinorFm r i j s) h0)).elim
    have hz2 : (soOddEs M i ⊗ₖ spinorFs r R s i) y x = 0 := by
      by_contra h0; exact hnot (hD _ _ (isBlockIOp_spinorFs r i s) h0)
    have hz3 : ∑ j ∈ Finset.Ioo i r,
        soOddCp s * (soOddEp M i j ⊗ₖ spinorFpHat r R s i j) y x = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by
        by_cases h0 : (soOddEp M i j ⊗ₖ spinorFpHat r R s i j) y x = 0
        · rw [h0, mul_zero]
        · exact (hnot (hD _ _ (isBlockIOp_spinorFpHat r i j s) h0)).elim
    rw [hz1, hz2, hz3]; ring
  ext y x
  simp only [Matrix.mul_apply, Matrix.zero_apply]
  apply Finset.sum_eq_zero; intro z _
  by_contra hnz
  obtain ⟨hi, hz1, _⟩ := hblock y z (left_ne_zero_of_mul hnz)
  obtain ⟨_, _, hz0⟩ := hblock z x (right_ne_zero_of_mul hnz)
  exact Bool.noConfusion (hz1.symm.trans hz0)

lemma thetaBlock_mul_inv {r : ℕ} {s : Rˣ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (M : SoOddQMod r R s ι) (i : ℕ) :
    thetaBlock M i * thetaBlockInv M i = 1 := by
  unfold thetaBlock thetaBlockInv
  rw [add_mul, mul_sub, mul_sub, one_mul, one_mul, mul_one, thetaBlockDiff_sq_eq_zero, sub_zero,
    sub_add_cancel]

lemma thetaBlockInv_mul {r : ℕ} {s : Rˣ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (M : SoOddQMod r R s ι) (i : ℕ) :
    thetaBlockInv M i * thetaBlock M i = 1 := by
  unfold thetaBlock thetaBlockInv
  rw [sub_mul, mul_add, mul_add, one_mul, one_mul, mul_one, thetaBlockDiff_sq_eq_zero, add_zero,
    add_sub_cancel_right]

private lemma list_prod_mul_reverse_inv {A : Type*} [Monoid A] (f g : ℕ → A)
    (hfg : ∀ i, f i * g i = 1) (l : List ℕ) :
    (l.map f).prod * ((l.map g).reverse).prod = 1 := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.prod_cons, List.reverse_cons, List.prod_append, List.prod_nil,
      mul_one]
    rw [mul_assoc, ← mul_assoc (t.map f).prod, ih, one_mul, hfg a]

private lemma list_reverse_inv_mul_prod {A : Type*} [Monoid A] (f g : ℕ → A)
    (hgf : ∀ i, g i * f i = 1) (l : List ℕ) :
    ((l.map g).reverse).prod * (l.map f).prod = 1 := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.prod_cons, List.reverse_cons, List.prod_append, List.prod_nil,
      mul_one]
    rw [mul_assoc, ← mul_assoc (g a), hgf a, one_mul, ih]

lemma thetaMS_mul_inv {r : ℕ} {s : Rˣ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (M : SoOddQMod r R s ι) :
    thetaMS M * thetaMSInv M = 1 :=
  list_prod_mul_reverse_inv (thetaBlock M) (thetaBlockInv M) (thetaBlock_mul_inv M) (List.range r)

lemma thetaMSInv_mul {r : ℕ} {s : Rˣ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (M : SoOddQMod r R s ι) :
    thetaMSInv M * thetaMS M = 1 :=
  list_reverse_inv_mul_prod (thetaBlock M) (thetaBlockInv M) (thetaBlockInv_mul M) (List.range r)

lemma spinorLift_thetaBlockDiff {r : ℕ} {s : Rˣ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (M : SoOddQMod (r + 1) R s ι) {i : ℕ} (hi : i < r) :
    spinorLift r (thetaBlockDiff M.tail i) = thetaBlockDiff M (i + 1) := by
  unfold thetaBlockDiff
  rw [spinorLift_add, spinorLift_add, spinorLift_sum, spinorLift_sum, spinorLift_smul,
    spinorLift_kronecker, soOddEs_tail, spinorLiftMat_spinorFs s hi]
  have hsum1 :
      ∑ j ∈ Finset.Ioo i r,
          spinorLift r (soOddCm s • (soOddEm M.tail i j ⊗ₖ spinorFm r R s i j)) =
        ∑ j ∈ Finset.Ioo (i + 1) (r + 1),
          soOddCm s • (soOddEm M (i + 1) j ⊗ₖ spinorFm (r + 1) R s (i + 1) j) := by
    refine Finset.sum_bij (fun j _ ↦ j + 1) (fun j hj ↦ by simp at hj ⊢; omega)
      (fun _ _ _ _ h ↦ by omega)
      (fun j hj ↦ ⟨j - 1, by simp at hj ⊢; omega, by simp at hj; omega⟩) fun j hj ↦ ?_
    simp only [Finset.mem_Ioo] at hj
    rw [spinorLift_smul, spinorLift_kronecker, soOddEm_tail, spinorLiftMat_spinorFm s hj.1 hj.2]
  have hsum2 :
      ∑ j ∈ Finset.Ioo i r,
          spinorLift r (soOddCp s • (soOddEp M.tail i j ⊗ₖ spinorFpHat r R s i j)) =
        ∑ j ∈ Finset.Ioo (i + 1) (r + 1),
          soOddCp s • (soOddEp M (i + 1) j ⊗ₖ spinorFpHat (r + 1) R s (i + 1) j) := by
    refine Finset.sum_bij (fun j _ ↦ j + 1) (fun j hj ↦ by simp at hj ⊢; omega)
      (fun _ _ _ _ h ↦ by omega)
      (fun j hj ↦ ⟨j - 1, by simp at hj ⊢; omega, by simp at hj; omega⟩) fun j hj ↦ ?_
    simp only [Finset.mem_Ioo] at hj
    rw [spinorLift_smul, spinorLift_kronecker, soOddEp_tail, spinorLiftMat_spinorFpHat s hj.1 hj.2]
  rw [hsum1, hsum2]

lemma spinorLift_thetaBlock {r : ℕ} {s : Rˣ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (M : SoOddQMod (r + 1) R s ι) {i : ℕ} (hi : i < r) :
    spinorLift r (thetaBlock M.tail i) = thetaBlock M (i + 1) := by
  unfold thetaBlock
  rw [spinorLift_add, spinorLift_one, spinorLift_thetaBlockDiff M hi]

lemma thetaMS_succ {r : ℕ} {s : Rˣ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (M : SoOddQMod (r + 1) R s ι) :
    thetaMS M = thetaBlock M 0 * spinorLift r (thetaMS M.tail) := by
  unfold thetaMS
  rw [List.range_succ_eq_map, List.map_cons, List.prod_cons, List.map_map,
    spinorLift_listProd, List.map_map]
  congr 2
  refine List.map_congr_left fun i hi ↦ ?_
  exact (spinorLift_thetaBlock M (List.mem_range.mp hi)).symm

lemma thetaBlockDiff_baseChange {R' : Type*} [CommRing R'] (φ : R →+* R')
    {r : ℕ} {s : Rˣ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (M : SoOddQMod r R s ι) (i : ℕ) :
    (thetaBlockDiff M i).map φ = thetaBlockDiff (M.baseChange φ) i := by
  ext y x
  have hfm : ∀ c, φ (spinorFm r R s i c y.2 x.2) =
      spinorFm r R' (Units.map φ s) i c y.2 x.2 := fun c ↦ by
    simpa only [Matrix.map_apply] using congr_fun (congr_fun (spinorFm_map φ r s i c) y.2) x.2
  have hfs : φ (spinorFs r R s i y.2 x.2) =
      spinorFs r R' (Units.map φ s) i y.2 x.2 := by
    simpa only [Matrix.map_apply] using congr_fun (congr_fun (spinorFs_map φ r s i) y.2) x.2
  have hfp : ∀ c, φ (spinorFpHat r R s i c y.2 x.2) =
      spinorFpHat r R' (Units.map φ s) i c y.2 x.2 := fun c ↦ by
    simpa only [Matrix.map_apply] using congr_fun (congr_fun (spinorFpHat_map φ r s i c) y.2) x.2
  simp only [thetaBlockDiff, Matrix.map_apply, Matrix.add_apply, Matrix.sum_apply,
    Matrix.smul_apply, Matrix.kroneckerMap_apply, smul_eq_mul, map_add, map_sum, map_mul,
    soOddCm_map, soOddCs_map, soOddCp_map, soOddEm_baseChange, soOddEs_baseChange,
    soOddEp_baseChange, hfm, hfs, hfp]
  rfl

lemma thetaBlock_baseChange {R' : Type*} [CommRing R'] (φ : R →+* R')
    {r : ℕ} {s : Rˣ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (M : SoOddQMod r R s ι) (i : ℕ) :
    (thetaBlock M i).map φ = thetaBlock (M.baseChange φ) i := by
  ext y x
  simp only [thetaBlock, Matrix.map_apply, Matrix.add_apply, map_add, Matrix.one_apply,
    apply_ite φ, map_one, map_zero, ← thetaBlockDiff_baseChange]

lemma thetaBlockInv_baseChange {R' : Type*} [CommRing R'] (φ : R →+* R')
    {r : ℕ} {s : Rˣ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (M : SoOddQMod r R s ι) (i : ℕ) :
    (thetaBlockInv M i).map φ = thetaBlockInv (M.baseChange φ) i := by
  ext y x
  simp only [thetaBlockInv, Matrix.map_apply, Matrix.sub_apply, map_sub, Matrix.one_apply,
    apply_ite φ, map_one, map_zero, ← thetaBlockDiff_baseChange]

private lemma matrix_map_listProd {R' : Type*} [CommRing R'] (φ : R →+* R')
    {α : Type*} [Fintype α] [DecidableEq α] (l : List (Matrix α α R)) :
    l.prod.map φ = (l.map (Matrix.map · φ)).prod := by
  induction l with
  | nil => exact Matrix.map_one φ (map_zero φ) (map_one φ)
  | cons A t ih =>
    simp only [List.prod_cons, List.map_cons, Matrix.map_mul, ih]

lemma thetaMS_baseChange {R' : Type*} [CommRing R'] (φ : R →+* R')
    {r : ℕ} {s : Rˣ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (M : SoOddQMod r R s ι) :
    (thetaMS M).map φ = thetaMS (M.baseChange φ) := by
  unfold thetaMS
  rw [matrix_map_listProd, List.map_map]
  congr 1
  exact List.map_congr_left fun i _ ↦ thetaBlock_baseChange φ M i

lemma thetaMSInv_baseChange {R' : Type*} [CommRing R'] (φ : R →+* R')
    {r : ℕ} {s : Rˣ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (M : SoOddQMod r R s ι) :
    (thetaMSInv M).map φ = thetaMSInv (M.baseChange φ) := by
  unfold thetaMSInv
  rw [matrix_map_listProd, List.map_reverse, List.map_map]
  congr 2
  exact List.map_congr_left fun i _ ↦ thetaBlockInv_baseChange φ M i

/-- Weight preservation of `thetaBlockDiff M i` on $M \otimes S$. -/
lemma thetaBlockDiff_wt {r : ℕ} {s : Rˣ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (M : SoOddQMod r R s ι) {i : ℕ} (hi : i < r) (y x : ι × (Fin r → Bool))
    (hne : thetaBlockDiff M i y x ≠ 0) :
    (M.tensor (SoOddQMod.spinor r R s)).wt y = (M.tensor (SoOddQMod.spinor r R s)).wt x := by
  have hk : ∀ {w : Fin r → ℤ} {A : Matrix ι ι R}
      {B : Matrix (Fin r → Bool) (Fin r → Bool) R},
      ShiftsWt M w A → ShiftsWt (SoOddQMod.spinor r R s) (-w) B →
      (A ⊗ₖ B) y x ≠ 0 →
      (M.tensor (SoOddQMod.spinor r R s)).wt y = (M.tensor (SoOddQMod.spinor r R s)).wt x := by
    intro w A B hA hB h
    have h1 := hA y.1 x.1 (left_ne_zero_of_mul (by simpa [Matrix.kroneckerMap_apply] using h))
    have h2 := hB y.2 x.2 (right_ne_zero_of_mul (by simpa [Matrix.kroneckerMap_apply] using h))
    simp only [SoOddQMod.tensor_wt, h1, h2]
    abel
  by_contra hwt
  apply hne
  unfold thetaBlockDiff
  simp only [Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  have hz1 : ∑ j ∈ Finset.Ioo i r,
      soOddCm s * (soOddEm M i j ⊗ₖ spinorFm r R s i j) y x = 0 :=
    Finset.sum_eq_zero fun j hj ↦ by
      simp only [Finset.mem_Ioo] at hj
      by_cases h0 : (soOddEm M i j ⊗ₖ spinorFm r R s i j) y x = 0
      · rw [h0, mul_zero]
      · exact (hwt (hk (shiftsWt_soOddEm M hj.1 hj.2) (shiftsWt_spinorFm s hj.1 hj.2) h0)).elim
  have hz2 : (soOddEs M i ⊗ₖ spinorFs r R s i) y x = 0 := by
    by_contra h0
    exact hwt (hk (shiftsWt_soOddEs M hi) (shiftsWt_spinorFs s hi) h0)
  have hz3 : ∑ j ∈ Finset.Ioo i r,
      soOddCp s * (soOddEp M i j ⊗ₖ spinorFpHat r R s i j) y x = 0 :=
    Finset.sum_eq_zero fun j hj ↦ by
      simp only [Finset.mem_Ioo] at hj
      by_cases h0 : (soOddEp M i j ⊗ₖ spinorFpHat r R s i j) y x = 0
      · rw [h0, mul_zero]
      · exact (hwt (hk (shiftsWt_soOddEp M hj.1 hj.2) (shiftsWt_spinorFpHat s hj.1 hj.2) h0)).elim
  rw [hz1, hz2, hz3]; ring

lemma thetaBlock_wt {r : ℕ} {s : Rˣ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (M : SoOddQMod r R s ι) {i : ℕ} (hi : i < r) (y x : ι × (Fin r → Bool))
    (hne : thetaBlock M i y x ≠ 0) :
    (M.tensor (SoOddQMod.spinor r R s)).wt y = (M.tensor (SoOddQMod.spinor r R s)).wt x := by
  by_cases hyx : y = x
  · rw [hyx]
  · refine thetaBlockDiff_wt M hi y x fun h0 ↦ hne ?_
    simp [thetaBlock, hyx, h0]

lemma thetaMS_wt {r : ℕ} {s : Rˣ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (M : SoOddQMod r R s ι) (y x : ι × (Fin r → Bool))
    (hne : thetaMS M y x ≠ 0) :
    (M.tensor (SoOddQMod.spinor r R s)).wt y = (M.tensor (SoOddQMod.spinor r R s)).wt x := by
  have hprod : ∀ (l : List ℕ), (∀ i ∈ l, i < r) → ∀ (y x : ι × (Fin r → Bool)),
      (l.map (thetaBlock M)).prod y x ≠ 0 →
      (M.tensor (SoOddQMod.spinor r R s)).wt y = (M.tensor (SoOddQMod.spinor r R s)).wt x := by
    intro l hl
    induction l with
    | nil =>
      intro y x h
      have hyx : y = x := by
        by_contra hne; apply h; simp [hne]
      rw [hyx]
    | cons a t ih =>
      intro y x h
      simp only [List.map_cons, List.prod_cons, Matrix.mul_apply] at h
      obtain ⟨z, _, hz⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
      exact (thetaBlock_wt M (hl a List.mem_cons_self) y z (left_ne_zero_of_mul hz)).trans
        (ih (fun i hi ↦ hl i (List.mem_cons_of_mem a hi)) z x (right_ne_zero_of_mul hz))
  exact hprod (List.range r) (fun _ hi ↦ List.mem_range.mp hi) y x hne

end ThetaDefs

/-! ### 3. Coproduct Shorthands, `soOddDiagPlus`, `soOddSwapDiag`, and Rank-Lift Compatibility -/

section CoproductAndDiag

variable {R : Type*} [CommRing R] {s : Rˣ}

/-- Standard coproduct $\Delta(E_k) = E_k \otimes K_k + 1 \otimes e_k$ on $M \otimes S$. -/
def soOddDE {r : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (M : SoOddQMod r R s ι) (k : ℕ) :
    Matrix (ι × (Fin r → Bool)) (ι × (Fin r → Bool)) R :=
  soOddE M k ⊗ₖ soOddK (SoOddQMod.spinor r R s) k +
    (1 : Matrix ι ι R) ⊗ₖ soOddE (SoOddQMod.spinor r R s) k

/-- Twisted coproduct $\widetilde{\Delta}(E_k) = E_k \otimes K_k^{-1} + 1 \otimes e_k$. -/
def soOddTdE {r : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (M : SoOddQMod r R s ι) (k : ℕ) :
    Matrix (ι × (Fin r → Bool)) (ι × (Fin r → Bool)) R :=
  soOddE M k ⊗ₖ soOddKInv (SoOddQMod.spinor r R s) k +
    (1 : Matrix ι ι R) ⊗ₖ soOddE (SoOddQMod.spinor r R s) k

/-- Standard coproduct $\Delta(F_k) = F_k \otimes 1 + K_k^{-1} \otimes f_k$ on $M \otimes S$. -/
def soOddDF {r : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (M : SoOddQMod r R s ι) (k : ℕ) :
    Matrix (ι × (Fin r → Bool)) (ι × (Fin r → Bool)) R :=
  soOddF M k ⊗ₖ (1 : Matrix (Fin r → Bool) (Fin r → Bool) R) +
    soOddKInv M k ⊗ₖ soOddF (SoOddQMod.spinor r R s) k

/-- Twisted coproduct $\widetilde{\Delta}(F_k) = F_k \otimes 1 + K_k \otimes f_k$. -/
def soOddTdF {r : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (M : SoOddQMod r R s ι) (k : ℕ) :
    Matrix (ι × (Fin r → Bool)) (ι × (Fin r → Bool)) R :=
  soOddF M k ⊗ₖ (1 : Matrix (Fin r → Bool) (Fin r → Bool) R) +
    soOddK M k ⊗ₖ soOddF (SoOddQMod.spinor r R s) k

lemma soOddDE_of_lt {r : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (M : SoOddQMod r R s ι) {k : ℕ} (hk : k < r) :
    soOddDE M k = (M.tensor (SoOddQMod.spinor r R s)).eOp ⟨k, hk⟩ := by
  rw [soOddDE, soOddE_of_lt M hk, soOddK_of_lt (SoOddQMod.spinor r R s) hk,
    soOddE_of_lt (SoOddQMod.spinor r R s) hk, SoOddQMod.tensor_eOp]

lemma soOddDF_of_lt {r : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (M : SoOddQMod r R s ι) {k : ℕ} (hk : k < r) :
    soOddDF M k = (M.tensor (SoOddQMod.spinor r R s)).fOp ⟨k, hk⟩ := by
  rw [soOddDF, soOddF_of_lt M hk, soOddKInv_of_lt M hk,
    soOddF_of_lt (SoOddQMod.spinor r R s) hk, SoOddQMod.tensor_fOp]

private lemma soOddF_tail {r : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (M : SoOddQMod (r + 1) R s ι) {k : ℕ} (hk : k < r) :
    soOddF M.tail k = soOddF M (k + 1) := by
  rw [soOddF_of_lt M.tail hk, soOddF_of_lt M (Nat.succ_lt_succ hk)]
  rfl

private lemma soOddK_tail {r : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (M : SoOddQMod (r + 1) R s ι) {k : ℕ} (hk : k < r) :
    soOddK M.tail k = soOddK M (k + 1) := by
  rw [soOddK_of_lt M.tail hk, soOddK_of_lt M (Nat.succ_lt_succ hk)]
  ext y x
  rw [SoOddQMod.kOp_apply, SoOddQMod.kOp_apply]
  have h := soOddKExp_succ r ⟨k, hk⟩ (M.wt y)
  change (if y = x then (((s ^ 2) ^ soOddKExp r ⟨k, hk⟩ (fun j ↦ M.wt y j.succ) : Rˣ) : R) else 0) =
    if y = x then (((s ^ 2) ^ soOddKExp (r + 1) ⟨k + 1, Nat.succ_lt_succ hk⟩ (M.wt y) : Rˣ) : R)
    else 0
  rw [show (⟨k + 1, Nat.succ_lt_succ hk⟩ : Fin (r + 1)) = (⟨k, hk⟩ : Fin r).succ from rfl, h]

private lemma soOddKInv_tail {r : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (M : SoOddQMod (r + 1) R s ι) {k : ℕ} (hk : k < r) :
    soOddKInv M.tail k = soOddKInv M (k + 1) := by
  rw [soOddKInv_of_lt M.tail hk, soOddKInv_of_lt M (Nat.succ_lt_succ hk)]
  ext y x
  rw [SoOddQMod.kInvOp_apply, SoOddQMod.kInvOp_apply]
  have h := soOddKExp_succ r ⟨k, hk⟩ (M.wt y)
  change (if y = x then
      (((s ^ 2) ^ (-soOddKExp r ⟨k, hk⟩ (fun j ↦ M.wt y j.succ)) : Rˣ) : R) else 0) =
    if y = x then
      (((s ^ 2) ^ (-soOddKExp (r + 1) ⟨k + 1, Nat.succ_lt_succ hk⟩ (M.wt y)) : Rˣ) : R) else 0
  rw [show (⟨k + 1, Nat.succ_lt_succ hk⟩ : Fin (r + 1)) = (⟨k, hk⟩ : Fin r).succ from rfl, h]

lemma spinorLift_soOddDE {r k : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (M : SoOddQMod (r + 1) R s ι) (hk : k < r) :
    spinorLift r (soOddDE M.tail k) = soOddDE M (k + 1) := by
  unfold soOddDE
  rw [spinorLift_add, spinorLift_kronecker, spinorLift_kronecker, soOddE_tail,
    spinorLiftMat_soOddK s hk, spinorLiftMat_soOddE s hk]

lemma spinorLift_soOddTdE {r k : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (M : SoOddQMod (r + 1) R s ι) (hk : k < r) :
    spinorLift r (soOddTdE M.tail k) = soOddTdE M (k + 1) := by
  unfold soOddTdE
  rw [spinorLift_add, spinorLift_kronecker, spinorLift_kronecker, soOddE_tail,
    spinorLiftMat_soOddKInv s hk, spinorLiftMat_soOddE s hk]

lemma spinorLift_soOddDF {r k : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (M : SoOddQMod (r + 1) R s ι) (hk : k < r) :
    spinorLift r (soOddDF M.tail k) = soOddDF M (k + 1) := by
  unfold soOddDF
  rw [spinorLift_add, spinorLift_kronecker, spinorLift_kronecker, soOddF_tail M hk,
    soOddKInv_tail M hk, spinorLiftMat_one, spinorLiftMat_soOddF s hk]

lemma spinorLift_soOddTdF {r k : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (M : SoOddQMod (r + 1) R s ι) (hk : k < r) :
    spinorLift r (soOddTdF M.tail k) = soOddTdF M (k + 1) := by
  unfold soOddTdF
  rw [spinorLift_add, spinorLift_kronecker, spinorLift_kronecker, soOddF_tail M hk,
    soOddK_tail M hk, spinorLiftMat_one, spinorLiftMat_soOddF s hk]

/-- Diagonal weight-pairing matrix $D_{M, N} = \mathrm{diag}(s^{\langle w_M(x), w_N(y) \rangle})$
on $M \otimes N$. -/
def soOddDiagPlus {r : ℕ} {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (M : SoOddQMod r R s ι) (N : SoOddQMod r R s κ) : Matrix (ι × κ) (ι × κ) R :=
  Matrix.diagonal fun p ↦ ((s ^ soOddWeightDot r (M.wt p.1) (N.wt p.2) : Rˣ) : R)

/-- Inverse diagonal weight-pairing matrix
$D_{M, N}^{-1} = \mathrm{diag}(s^{-\langle w_M(x), w_N(y) \rangle})$ on $M \otimes N$. -/
def soOddDiagPlusInv {r : ℕ} {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (M : SoOddQMod r R s ι) (N : SoOddQMod r R s κ) : Matrix (ι × κ) (ι × κ) R :=
  Matrix.diagonal fun p ↦ ((s ^ (-soOddWeightDot r (M.wt p.1) (N.wt p.2)) : Rˣ) : R)

@[simp] lemma soOddDiagPlus_apply {r : ℕ} {ι κ : Type} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (M : SoOddQMod r R s ι) (N : SoOddQMod r R s κ)
    (y x : ι × κ) :
    soOddDiagPlus M N y x =
      if y = x then ((s ^ soOddWeightDot r (M.wt y.1) (N.wt y.2) : Rˣ) : R) else 0 :=
  Matrix.diagonal_apply _ y x

lemma soOddDiagPlus_mul_inv {r : ℕ} {ι κ : Type} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (M : SoOddQMod r R s ι) (N : SoOddQMod r R s κ) :
    soOddDiagPlus M N * soOddDiagPlusInv M N = 1 := by
  ext y x
  simp only [soOddDiagPlus, soOddDiagPlusInv, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply,
    Matrix.one_apply]
  split_ifs
  · rw [← Units.val_mul, ← zpow_add, add_neg_cancel, zpow_zero, Units.val_one]
  · rfl

lemma soOddDiagPlusInv_mul {r : ℕ} {ι κ : Type} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (M : SoOddQMod r R s ι) (N : SoOddQMod r R s κ) :
    soOddDiagPlusInv M N * soOddDiagPlus M N = 1 := by
  ext y x
  simp only [soOddDiagPlus, soOddDiagPlusInv, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply,
    Matrix.one_apply]
  split_ifs
  · rw [← Units.val_mul, ← zpow_add, neg_add_cancel, zpow_zero, Units.val_one]
  · rfl

private lemma map_units_zpow {R' : Type*} [CommRing R'] (φ : R →+* R') (u : Rˣ) (n : ℤ) :
    φ ((u ^ n : Rˣ) : R) = (((Units.map φ u) ^ n : R'ˣ) : R') := by
  exact congrArg Units.val (map_zpow (Units.map φ.toMonoidHom) u n)

lemma soOddDiagPlus_baseChange {R' : Type*} [CommRing R'] (φ : R →+* R')
    {r : ℕ} {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (M : SoOddQMod r R s ι) (N : SoOddQMod r R s κ) :
    (soOddDiagPlus M N).map φ = soOddDiagPlus (M.baseChange φ) (N.baseChange φ) := by
  ext y x
  simp only [Matrix.map_apply, soOddDiagPlus_apply]
  split_ifs
  · exact map_units_zpow φ s _
  · exact map_zero φ

/-- Swap-diagonal matrix $\tau_{M, N} D_{M, N} : M \otimes N \to N \otimes M$ sending
$x \otimes y \mapsto s^{\langle w_M(x), w_N(y) \rangle} y \otimes x$. -/
def soOddSwapDiag {r : ℕ} {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (M : SoOddQMod r R s ι) (N : SoOddQMod r R s κ) : Matrix (κ × ι) (ι × κ) R :=
  Matrix.of fun y x ↦
    if y = x.swap then ((s ^ soOddWeightDot r (M.wt x.1) (N.wt x.2) : Rˣ) : R) else 0

/-- Inverse swap-diagonal matrix $D_{M, N}^{-1} \tau_{N, M} : N \otimes M \to M \otimes N$. -/
def soOddSwapDiagInv {r : ℕ} {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (M : SoOddQMod r R s ι) (N : SoOddQMod r R s κ) : Matrix (ι × κ) (κ × ι) R :=
  Matrix.of fun y x ↦
    if y = x.swap then ((s ^ (-soOddWeightDot r (M.wt y.1) (N.wt y.2)) : Rˣ) : R) else 0

@[simp] lemma soOddSwapDiag_apply {r : ℕ} {ι κ : Type} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (M : SoOddQMod r R s ι) (N : SoOddQMod r R s κ)
    (y : κ × ι) (x : ι × κ) :
    soOddSwapDiag M N y x =
      if y = x.swap then ((s ^ soOddWeightDot r (M.wt x.1) (N.wt x.2) : Rˣ) : R) else 0 := rfl

@[simp] lemma soOddSwapDiagInv_apply {r : ℕ} {ι κ : Type} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (M : SoOddQMod r R s ι) (N : SoOddQMod r R s κ)
    (y : ι × κ) (x : κ × ι) :
    soOddSwapDiagInv M N y x =
      if y = x.swap then ((s ^ (-soOddWeightDot r (M.wt y.1) (N.wt y.2)) : Rˣ) : R) else 0 := rfl

lemma mul_soOddSwapDiag_apply {r : ℕ} {ι κ : Type} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (M : SoOddQMod r R s ι) (N : SoOddQMod r R s κ)
    (A : Matrix (κ × ι) (κ × ι) R) (y : κ × ι) (x : ι × κ) :
    (A * soOddSwapDiag M N) y x =
      A y x.swap * ((s ^ soOddWeightDot r (M.wt x.1) (N.wt x.2) : Rˣ) : R) := by
  simp only [Matrix.mul_apply, soOddSwapDiag_apply]
  rw [Finset.sum_eq_single x.swap]
  · simp
  · intro z _ hzx; simp [hzx]
  · intro h; exact (h (Finset.mem_univ _)).elim

lemma soOddSwapDiag_mul_apply {r : ℕ} {ι κ : Type} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (M : SoOddQMod r R s ι) (N : SoOddQMod r R s κ)
    (B : Matrix (ι × κ) (ι × κ) R) (y : κ × ι) (x : ι × κ) :
    (soOddSwapDiag M N * B) y x =
      ((s ^ soOddWeightDot r (M.wt y.2) (N.wt y.1) : Rˣ) : R) * B y.swap x := by
  simp only [Matrix.mul_apply, soOddSwapDiag_apply]
  rw [Finset.sum_eq_single y.swap]
  · simp [Prod.swap_swap]
  · intro z _ hzy
    have hne : y ≠ z.swap := fun h ↦ hzy (by rw [h, Prod.swap_swap])
    simp [hne]
  · intro h; exact (h (Finset.mem_univ _)).elim

lemma soOddSwapDiag_mul_inv {r : ℕ} {ι κ : Type} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (M : SoOddQMod r R s ι) (N : SoOddQMod r R s κ) :
    soOddSwapDiag M N * soOddSwapDiagInv M N = 1 := by
  ext y x
  simp only [Matrix.mul_apply, soOddSwapDiag_apply, soOddSwapDiagInv_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single y.swap]
  · by_cases hyx : y = x
    · subst hyx
      simp only [Prod.swap_swap, ↓reduceIte, Prod.fst_swap, Prod.snd_swap]
      rw [← Units.val_mul, ← zpow_add, add_neg_cancel, zpow_zero, Units.val_one]
    · have hne : y.swap ≠ x.swap := fun h ↦ hyx (Prod.swap_injective h)
      simp [hyx, hne]
  · intro z _ hzy
    have hne : y ≠ z.swap := fun h ↦ hzy (by rw [h, Prod.swap_swap])
    simp [hne]
  · intro h; exact (h (Finset.mem_univ _)).elim

lemma soOddSwapDiagInv_mul {r : ℕ} {ι κ : Type} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (M : SoOddQMod r R s ι) (N : SoOddQMod r R s κ) :
    soOddSwapDiagInv M N * soOddSwapDiag M N = 1 := by
  ext y x
  simp only [Matrix.mul_apply, soOddSwapDiag_apply, soOddSwapDiagInv_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single x.swap]
  · by_cases hyx : y = x
    · subst hyx
      simp only [Prod.swap_swap, ↓reduceIte]
      rw [← Units.val_mul, ← zpow_add, neg_add_cancel, zpow_zero, Units.val_one]
    · simp [hyx]
  · intro z _ hzx; simp [hzx]
  · intro h; exact (h (Finset.mem_univ _)).elim

lemma soOddSwapDiag_baseChange {R' : Type*} [CommRing R'] (φ : R →+* R')
    {r : ℕ} {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (M : SoOddQMod r R s ι) (N : SoOddQMod r R s κ) :
    (soOddSwapDiag M N).map φ = soOddSwapDiag (M.baseChange φ) (N.baseChange φ) := by
  ext y x
  simp only [Matrix.map_apply, soOddSwapDiag_apply]
  split_ifs
  · exact map_units_zpow φ s _
  · exact map_zero φ

lemma soOddSwapDiag_wt {r : ℕ} {ι κ : Type} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (M : SoOddQMod r R s ι) (N : SoOddQMod r R s κ)
    (y : κ × ι) (x : ι × κ) (h : soOddSwapDiag M N y x ≠ 0) :
    (N.tensor M).wt y = (M.tensor N).wt x := by
  simp only [soOddSwapDiag_apply, ne_eq, ite_eq_right_iff, Classical.not_imp] at h
  rcases h with ⟨hxy, _⟩
  subst hxy
  simp only [SoOddQMod.tensor_wt, Prod.fst_swap, Prod.snd_swap, add_comm]

lemma soOddSwapDiag_intertwine_eOp {r : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (M : SoOddQMod r R s ι) (k : Fin r) :
    ((SoOddQMod.spinor r R s).tensor M).eOp k * soOddSwapDiag M (SoOddQMod.spinor r R s) =
      soOddSwapDiag M (SoOddQMod.spinor r R s) * soOddTdE M k.1 := by
  ext ⟨y1, y2⟩ ⟨x1, x2⟩
  rw [mul_soOddSwapDiag_apply, soOddSwapDiag_mul_apply]
  simp only [SoOddQMod.tensor_eOp_apply, soOddTdE, soOddE_of_lt M k.isLt,
    soOddE_of_lt (SoOddQMod.spinor r R s) k.isLt,
    soOddKInv_of_lt (SoOddQMod.spinor r R s) k.isLt, Fin.eta,
    Matrix.add_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, SoOddQMod.kOp_apply,
    SoOddQMod.kInvOp_apply, Prod.fst_swap, Prod.snd_swap]
  have hs2 : ∀ n : ℤ, (((s ^ 2 : Rˣ) ^ n : Rˣ) : R) = ((s ^ (2 * n) : Rˣ) : R) := fun n ↦ by
    congr 1; rw [← zpow_natCast, ← zpow_mul]; rfl
  have hterm1 : (SoOddQMod.spinor r R s).eOp k y1 x2 *
      (if y2 = x1 then (((s ^ 2) ^ soOddKExp r k (M.wt y2) : Rˣ) : R) else 0) *
      ((s ^ soOddWeightDot r (M.wt x1) ((SoOddQMod.spinor r R s).wt x2) : Rˣ) : R) =
      ((s ^ soOddWeightDot r (M.wt y2) ((SoOddQMod.spinor r R s).wt y1) : Rˣ) : R) *
      ((if y2 = x1 then (1 : R) else 0) * (SoOddQMod.spinor r R s).eOp k y1 x2) := by
    by_cases h1 : y2 = x1
    · subst h1
      by_cases he : (SoOddQMod.spinor r R s).eOp k y1 x2 = 0
      · simp [he]
      · have hwt := (SoOddQMod.spinor r R s).eOp_wt k y1 x2 he
        simp only [↓reduceIte, one_mul, hs2]
        rw [hwt, soOddWeightDot_add_right,
          soOddWeightDot_symm r (M.wt y2) (soOddSimpleRoot r k),
          soOddWeightDot_simpleRoot, zpow_add, Units.val_mul]
        ring
    · simp [h1]
  have hterm2 : (if y1 = x2 then (1 : R) else 0) * M.eOp k y2 x1 *
      ((s ^ soOddWeightDot r (M.wt x1) ((SoOddQMod.spinor r R s).wt x2) : Rˣ) : R) =
      ((s ^ soOddWeightDot r (M.wt y2) ((SoOddQMod.spinor r R s).wt y1) : Rˣ) : R) *
      (M.eOp k y2 x1 *
        if y1 = x2 then
          (((s ^ 2) ^ (-soOddKExp r k ((SoOddQMod.spinor r R s).wt y1)) : Rˣ) : R)
        else 0) := by
    by_cases h2 : y1 = x2
    · subst h2
      by_cases he : M.eOp k y2 x1 = 0
      · simp [he]
      · have hwt := M.eOp_wt k y2 x1 he
        simp only [↓reduceIte, one_mul, hs2]
        rw [hwt, soOddWeightDot_add_left, soOddWeightDot_simpleRoot, zpow_add, Units.val_mul]
        have hc : ((s ^ (2 * soOddKExp r k ((SoOddQMod.spinor r R s).wt y1)) : Rˣ) : R) *
            ((s ^ (2 * -soOddKExp r k ((SoOddQMod.spinor r R s).wt y1)) : Rˣ) : R) = 1 := by
          rw [← Units.val_mul, ← Units.val_one, ← zpow_add]; congr 1
          rw [show 2 * soOddKExp r k ((SoOddQMod.spinor r R s).wt y1) +
            2 * -soOddKExp r k ((SoOddQMod.spinor r R s).wt y1) = 0 by ring, zpow_zero]
        calc M.eOp k y2 x1 *
              ((s ^ soOddWeightDot r (M.wt x1) ((SoOddQMod.spinor r R s).wt y1) : Rˣ) : R)
            = M.eOp k y2 x1 *
              ((s ^ soOddWeightDot r (M.wt x1) ((SoOddQMod.spinor r R s).wt y1) : Rˣ) : R) *
              (((s ^ (2 * soOddKExp r k ((SoOddQMod.spinor r R s).wt y1)) : Rˣ) : R) *
                ((s ^ (2 * -soOddKExp r k ((SoOddQMod.spinor r R s).wt y1)) : Rˣ) : R)) := by
              rw [hc, mul_one]
          _ = ((s ^ soOddWeightDot r (M.wt x1) ((SoOddQMod.spinor r R s).wt y1) : Rˣ) : R) *
                ((s ^ (2 * soOddKExp r k ((SoOddQMod.spinor r R s).wt y1)) : Rˣ) : R) *
                (M.eOp k y2 x1 *
                  ((s ^ (2 * -soOddKExp r k ((SoOddQMod.spinor r R s).wt y1)) : Rˣ) : R)) := by
              ring
    · simp [h2]
  rw [add_mul, mul_add, hterm1, hterm2, add_comm]

lemma soOddSwapDiag_intertwine_fOp {r : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (M : SoOddQMod r R s ι) (k : Fin r) :
    ((SoOddQMod.spinor r R s).tensor M).fOp k * soOddSwapDiag M (SoOddQMod.spinor r R s) =
      soOddSwapDiag M (SoOddQMod.spinor r R s) * soOddTdF M k.1 := by
  ext ⟨y1, y2⟩ ⟨x1, x2⟩
  rw [mul_soOddSwapDiag_apply, soOddSwapDiag_mul_apply]
  simp only [SoOddQMod.tensor_fOp_apply, soOddTdF, soOddF_of_lt M k.isLt,
    soOddF_of_lt (SoOddQMod.spinor r R s) k.isLt, soOddK_of_lt M k.isLt, Fin.eta,
    Matrix.add_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, SoOddQMod.kOp_apply,
    SoOddQMod.kInvOp_apply, Prod.fst_swap, Prod.snd_swap]
  have hs2 : ∀ n : ℤ, (((s ^ 2 : Rˣ) ^ n : Rˣ) : R) = ((s ^ (2 * n) : Rˣ) : R) := fun n ↦ by
    congr 1; rw [← zpow_natCast, ← zpow_mul]; rfl
  have hterm1 : (SoOddQMod.spinor r R s).fOp k y1 x2 *
      (if y2 = x1 then (1 : R) else 0) *
      ((s ^ soOddWeightDot r (M.wt x1) ((SoOddQMod.spinor r R s).wt x2) : Rˣ) : R) =
      ((s ^ soOddWeightDot r (M.wt y2) ((SoOddQMod.spinor r R s).wt y1) : Rˣ) : R) *
      ((if y2 = x1 then (((s ^ 2) ^ soOddKExp r k (M.wt y2) : Rˣ) : R) else 0) *
        (SoOddQMod.spinor r R s).fOp k y1 x2) := by
    by_cases h1 : y2 = x1
    · subst h1
      by_cases hf : (SoOddQMod.spinor r R s).fOp k y1 x2 = 0
      · simp [hf]
      · have hwt := (SoOddQMod.spinor r R s).fOp_wt k y1 x2 hf
        simp only [↓reduceIte, mul_one, hs2]
        rw [← hwt, soOddWeightDot_add_right,
          soOddWeightDot_symm r (M.wt y2) (soOddSimpleRoot r k),
          soOddWeightDot_simpleRoot, zpow_add, Units.val_mul]
        ring
    · simp [h1]
  have hterm2 : (if y1 = x2 then
        (((s ^ 2) ^ (-soOddKExp r k ((SoOddQMod.spinor r R s).wt y1)) : Rˣ) : R)
      else 0) * M.fOp k y2 x1 *
      ((s ^ soOddWeightDot r (M.wt x1) ((SoOddQMod.spinor r R s).wt x2) : Rˣ) : R) =
      ((s ^ soOddWeightDot r (M.wt y2) ((SoOddQMod.spinor r R s).wt y1) : Rˣ) : R) *
      (M.fOp k y2 x1 * (if y1 = x2 then (1 : R) else 0)) := by
    by_cases h2 : y1 = x2
    · subst h2
      by_cases hf : M.fOp k y2 x1 = 0
      · simp [hf]
      · have hwt := M.fOp_wt k y2 x1 hf
        simp only [↓reduceIte, mul_one, hs2]
        rw [← hwt, soOddWeightDot_add_left, soOddWeightDot_simpleRoot, zpow_add, Units.val_mul]
        have hc : ((s ^ (2 * -soOddKExp r k ((SoOddQMod.spinor r R s).wt y1)) : Rˣ) : R) *
            ((s ^ (2 * soOddKExp r k ((SoOddQMod.spinor r R s).wt y1)) : Rˣ) : R) = 1 := by
          rw [← Units.val_mul, ← Units.val_one, ← zpow_add]; congr 1
          rw [show 2 * -soOddKExp r k ((SoOddQMod.spinor r R s).wt y1) +
            2 * soOddKExp r k ((SoOddQMod.spinor r R s).wt y1) = 0 by ring, zpow_zero]
        calc ((s ^ (2 * -soOddKExp r k ((SoOddQMod.spinor r R s).wt y1)) : Rˣ) : R) *
              M.fOp k y2 x1 *
              (((s ^ soOddWeightDot r (M.wt y2) ((SoOddQMod.spinor r R s).wt y1) : Rˣ) : R) *
                ((s ^ (2 * soOddKExp r k ((SoOddQMod.spinor r R s).wt y1)) : Rˣ) : R))
            = (((s ^ (2 * -soOddKExp r k ((SoOddQMod.spinor r R s).wt y1)) : Rˣ) : R) *
                ((s ^ (2 * soOddKExp r k ((SoOddQMod.spinor r R s).wt y1)) : Rˣ) : R)) *
              (((s ^ soOddWeightDot r (M.wt y2) ((SoOddQMod.spinor r R s).wt y1) : Rˣ) : R) *
                M.fOp k y2 x1) := by ring
          _ = ((s ^ soOddWeightDot r (M.wt y2) ((SoOddQMod.spinor r R s).wt y1) : Rˣ) : R) *
                M.fOp k y2 x1 := by rw [hc, one_mul]
    · simp [h2]
  rw [add_mul, mul_add, hterm1, hterm2, add_comm]

end CoproductAndDiag

end CategoryTheory
