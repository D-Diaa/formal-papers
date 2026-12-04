/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.CategoryTheory.ModularTensorExtension.SoOddRoots

/-!
# Type-$B_r$ Block-0 Root-Vector Commutation and Telescoping Relations

This file proves the complete suite of $U_q(\mathfrak{so}_{2r+1})$ root-vector commutation
identities on any module `SoOddQMod` satisfying `SoOddQReg s`:
- Block-0 commutators and $q$-commutators with all Chevalley generators $E_k$ and $F_k$;
- Block-0 vs Block-1 commutators $[X_b^{(0)}, X_a^{(1)}]_1 = 0$ and Block-0 vs Block-0
  $q$-commutators $[X_a^{(0)}, X_b^{(0)}]_{q^2} = 0$ for all non-complementary pairs $a < b$;
- Exact telescoping recurrences for $[E_m(0, j), E_p(0, j)]_1$ and $[E_p(0, 1), F_0]_1$.
-/

@[expose] public section

namespace CategoryTheory

section Block0Commutators

variable {R : Type*} [CommRing R] {s : Rˣ}

/-! ### 1. General Closure Helpers Under $q$-Commutators -/

lemma soOddE_comm_of_far {r : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (M : SoOddQMod r R s ι) {i j : ℕ} (hi : i < r) (hj : j < r)
    (h : i + 2 ≤ j ∨ j + 2 ≤ i) :
    soOddE M i * soOddE M j = soOddE M j * soOddE M i := by
  rw [soOddE_of_lt M hi, soOddE_of_lt M hj]
  exact M.e_serre0 ⟨i, hi⟩ ⟨j, hj⟩ (by simp; omega)

lemma soOddE_serre1_left {r : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (M : SoOddQMod r R s ι) {i j : ℕ} (hi : i + 1 < r) (hj : j < r)
    (hadj : i + 1 = j ∨ j + 1 = i) :
    qComm ((s ^ 4 : Rˣ) : R) (soOddE M i)
      (qComm (((s⁻¹ ^ 4 : Rˣ) : R)) (soOddE M i) (soOddE M j)) = 0 := by
  rw [soOddE_of_lt M (by omega), soOddE_of_lt M hj]
  have hs := qComm_serre1_left (s ^ 4)
    (M.e_serre1 ⟨i, by omega⟩ ⟨j, hj⟩ hi (by simp; omega))
  simpa [inv_pow] using hs

lemma soOddE_serre1_right {r : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (M : SoOddQMod r R s ι) {i j : ℕ} (hi : i + 1 < r) (hj : j < r)
    (hadj : i + 1 = j ∨ j + 1 = i) :
    qComm ((s ^ 4 : Rˣ) : R)
      (qComm (((s⁻¹ ^ 4 : Rˣ) : R)) (soOddE M j) (soOddE M i)) (soOddE M i) = 0 := by
  rw [soOddE_of_lt M hj, soOddE_of_lt M (k := i) (by omega)]
  have hs := qComm_serre1_right (s ^ 4)
    (M.e_serre1 ⟨i, by omega⟩ ⟨j, hj⟩ hi (by simp; omega))
  simpa [inv_pow] using hs

lemma comm_soOddEm_of_comm_ge {r : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (M : SoOddQMod r R s ι) (X : Matrix ι ι R) (lo : ℕ)
    (hX : ∀ t, lo ≤ t → t < r → X * soOddE M t = soOddE M t * X) :
    ∀ {i j}, lo ≤ i → i < j → j < r → X * soOddEm M i j = soOddEm M i j * X := by
  intro i j hlo hij hj
  obtain ⟨d, hd⟩ : ∃ d, j = i + d + 1 := ⟨j - i - 1, by omega⟩
  subst hd
  induction d generalizing i with
  | zero =>
    rw [soOddEm_succ M (by omega)]
    exact hX i hlo (by omega)
  | succ d ih =>
    rw [soOddEm_step M (by omega) hj, show i + (d + 1) + 1 = (i + 1) + d + 1 by omega]
    exact comm_qComm_both _ (hX i hlo (by omega)) (ih (by omega) (by omega) (by omega))

lemma comm_soOddEs_of_comm_ge {r : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (M : SoOddQMod r R s ι) (X : Matrix ι ι R) (lo : ℕ)
    (hX : ∀ t, lo ≤ t → t < r → X * soOddE M t = soOddE M t * X) :
    ∀ {i}, lo ≤ i → i < r → X * soOddEs M i = soOddEs M i * X := by
  intro i hlo hi
  obtain ⟨d, hd, hle⟩ : ∃ d, i = r - 1 - d ∧ d ≤ r - 1 - lo := ⟨r - 1 - i, by omega, by omega⟩
  subst hd
  induction d with
  | zero =>
    simp only [Nat.sub_zero]
    rw [soOddEs_last M (by omega)]
    exact hX (r - 1) (by omega) (by omega)
  | succ d ih =>
    rw [soOddEs_step M (by omega)]
    have hsucc : r - 1 - (d + 1) + 1 = r - 1 - d := by omega
    rw [hsucc]
    exact comm_qComm_both _ (hX (r - 1 - (d + 1)) (by omega) (by omega))
      (ih (by omega) (by omega) (by omega))

lemma comm_soOddEp_of_comm_ge {r : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (M : SoOddQMod r R s ι) (X : Matrix ι ι R) (lo : ℕ)
    (hX : ∀ t, lo ≤ t → t < r → X * soOddE M t = soOddE M t * X) :
    ∀ {i j}, lo ≤ i → i < j → j < r → X * soOddEp M i j = soOddEp M i j * X := by
  intro i j hlo hij hj
  obtain ⟨d, hd⟩ : ∃ d, j = r - 1 - d := ⟨r - 1 - j, by omega⟩
  have hlt : i < r - 1 - d := by omega
  subst hd
  induction d with
  | zero =>
    simp only [Nat.sub_zero]
    rw [soOddEp_last M (by omega)]
    exact comm_qComm_both _ (comm_soOddEs_of_comm_ge M X lo hX hlo (by omega))
      (hX (r - 1) (by omega) (by omega))
  | succ d ih =>
    rw [soOddEp_step M hlt (by omega)]
    have hsucc : r - 1 - (d + 1) + 1 = r - 1 - d := by omega
    rw [hsucc]
    exact comm_qComm_both _ (ih (by omega) (by omega) (by omega))
      (hX (r - 1 - (d + 1)) (by omega) (by omega))

lemma qComm_f_zero_of_comm {r : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (M : SoOddQMod r R s ι) (k lo : ℕ) (hk : k < lo) :
    (∀ {i j}, lo ≤ i → i < j → j < r → qComm (1 : R) (soOddEm M i j) (soOddF M k) = 0) ∧
    (∀ {i}, lo ≤ i → i < r → qComm (1 : R) (soOddEs M i) (soOddF M k) = 0) ∧
    (∀ {i j}, lo ≤ i → i < j → j < r → qComm (1 : R) (soOddEp M i j) (soOddF M k) = 0) := by
  have hX : ∀ t, lo ≤ t → t < r → soOddF M k * soOddE M t = soOddE M t * soOddF M k := by
    intro t ht _
    exact ((qComm_one_eq_zero_iff _ _).mp (qComm_eOp_fOp_ne M (by omega))).symm
  refine ⟨fun h1 h2 h3 ↦ (qComm_one_eq_zero_iff _ _).mpr
      (comm_soOddEm_of_comm_ge M (soOddF M k) lo hX h1 h2 h3).symm,
    fun h1 h2 ↦ (qComm_one_eq_zero_iff _ _).mpr
      (comm_soOddEs_of_comm_ge M (soOddF M k) lo hX h1 h2).symm,
    fun h1 h2 h3 ↦ (qComm_one_eq_zero_iff _ _).mpr
      (comm_soOddEp_of_comm_ge M (soOddF M k) lo hX h1 h2 h3).symm⟩

/-! ### 2. Forward Recursions and $E_0$ Relations -/

/-- Forward recursion: $[E_m(0, j), E_j]_{q^{-2}} = E_m(0, j + 1)$ for $1 \le j < r - 1$. -/
lemma soOddEm_qComm_e {r : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (M : SoOddQMod r R s ι) {j : ℕ} (hj1 : 1 ≤ j) (hjr : j + 1 < r) :
    qComm (((s⁻¹ ^ 4 : Rˣ) : R)) (soOddEm M 0 j) (soOddE M j) = soOddEm M 0 (j + 1) := by
  induction r generalizing j with
  | zero => omega
  | succ r ih =>
    by_cases hj : j = 1
    · subst hj
      rw [soOddEm_succ M (by omega), soOddEm_step M (by omega) hjr, soOddEm_succ M hjr]
    · rw [soOddEm_step M (by omega) (by omega), soOddEm_step M (by omega) hjr]
      have hcomm := soOddE_comm_of_far M (i := 0) (j := j) (by omega) (by omega) (Or.inl (by omega))
      rw [← qComm_comm_right _ _ hcomm]
      have ht := ih M.tail (j := j - 1) (by omega) (by omega)
      rw [soOddEm_tail, soOddEm_tail, soOddE_tail] at ht
      have heq : j - 1 + 1 = j := by omega
      rw [heq] at ht
      rw [ht]

/-- Forward recursion at the short root: $[E_m(0, r - 1), E_{r - 1}]_{q^{-2}} = E_s(0)$. -/
lemma soOddEm_qComm_e_last {r : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (M : SoOddQMod r R s ι) (hr : 2 ≤ r) :
    qComm (((s⁻¹ ^ 4 : Rˣ) : R)) (soOddEm M 0 (r - 1)) (soOddE M (r - 1)) = soOddEs M 0 := by
  induction r with
  | zero => omega
  | succ r ih =>
    by_cases hr1 : r = 1
    · subst hr1
      rw [soOddEm_succ M (by omega), soOddEs_step M (by omega), soOddEs_last M (by omega)]
    · rw [show r + 1 - 1 = r by omega]
      rw [soOddEm_step M (by omega) (by omega), soOddEs_step M (by omega)]
      have hcomm := soOddE_comm_of_far M (i := 0) (j := r) (by omega) (by omega) (Or.inl (by omega))
      rw [← qComm_comm_right _ _ hcomm]
      have ht := ih M.tail (by omega)
      rw [soOddEm_tail, soOddE_tail, soOddEs_tail, show r - 1 + 1 = r by omega] at ht
      rw [ht]

/-- Block-0 $E_p(0, j)$ ($j \ge 2$) equals $[E_0, E_p(1, j)]_{q^{-2}}$. -/
lemma soOddEp_zero_eq_qComm {r : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (M : SoOddQMod r R s ι) {j : ℕ} (hj2 : 2 ≤ j) (hjr : j < r) :
    soOddEp M 0 j = qComm (((s⁻¹ ^ 4 : Rˣ) : R)) (soOddE M 0) (soOddEp M 1 j) := by
  obtain ⟨d, hd⟩ : ∃ d, j = r - 1 - d := ⟨r - 1 - j, by omega⟩
  have h2 : 2 ≤ r - 1 - d := by omega
  subst hd
  induction d with
  | zero =>
    simp only [Nat.sub_zero]
    rw [soOddEp_last M (by omega), soOddEp_last M (by omega), soOddEs_step M (by omega)]
    have hcomm := soOddE_comm_of_far M (i := 0) (j := r - 1) (by omega) (by omega)
      (Or.inl (by omega))
    exact (qComm_comm_right _ _ hcomm).symm
  | succ d ih =>
    rw [soOddEp_step M (i := 0) (by omega) (by omega),
      soOddEp_step M (i := 1) (by omega) (by omega)]
    have hsucc : r - 1 - (d + 1) + 1 = r - 1 - d := by omega
    rw [hsucc, ih (by omega) (by omega) (by omega)]
    have hcomm := soOddE_comm_of_far M (i := 0) (j := r - 1 - (d + 1)) (by omega) (by omega)
      (Or.inl (by omega))
    exact (qComm_comm_right _ _ hcomm).symm

/-- $[E_m(0, j), E_0]_{q^{-2}} = 0$ for all $2 \le j < r$. -/
lemma soOddEm_qComm_e0 {r : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (M : SoOddQMod r R s ι) {j : ℕ} (hj2 : 2 ≤ j) (hjr : j < r) :
    qComm (((s⁻¹ ^ 4 : Rˣ) : R)) (soOddEm M 0 j) (soOddE M 0) = 0 := by
  induction j with
  | zero => omega
  | succ j ih =>
    by_cases hj : j = 1
    · subst hj
      rw [soOddEm_step M (by omega) hjr, soOddEm_succ M hjr]
      have hs := soOddE_serre1_left M (i := 0) (j := 1) (by omega) (by omega) (Or.inl rfl)
      simpa [inv_pow] using qComm_eq_zero_swap (s ^ 4) hs
    · rw [← soOddEm_qComm_e M (by omega) hjr]
      have hcomm := soOddE_comm_of_far M (i := 0) (j := j) (by omega) (by omega) (Or.inl (by omega))
      have h0 : qComm ((s ^ 4 : Rˣ) : R) (soOddE M 0) (soOddEm M 0 j) = 0 := by
        have h := qComm_eq_zero_swap (s ^ 4)⁻¹ (by rw [← inv_pow]; exact ih (by omega) (by omega))
        rwa [inv_inv] at h
      have h1 := qComm_zero_of_comm_right ((s ^ 4 : Rˣ) : R) (((s⁻¹ ^ 4 : Rˣ) : R)) h0 hcomm
      have h2 := qComm_eq_zero_swap (s ^ 4) h1
      rwa [← inv_pow] at h2

/-- $[E_s(0), E_0]_{q^{-2}} = 0$ for $r \ge 2$. -/
lemma soOddEs_qComm_e0 {r : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (M : SoOddQMod r R s ι) (hr : 2 ≤ r) :
    qComm (((s⁻¹ ^ 4 : Rˣ) : R)) (soOddEs M 0) (soOddE M 0) = 0 := by
  by_cases hr2 : r = 2
  · subst hr2
    rw [soOddEs_step M (by omega), soOddEs_last M (by omega)]
    have hs := soOddE_serre1_left M (i := 0) (j := 1) (by omega) (by omega) (Or.inl rfl)
    simpa [inv_pow] using qComm_eq_zero_swap (s ^ 4) hs
  · rw [← soOddEm_qComm_e_last M hr]
    have hcomm := soOddE_comm_of_far M (i := 0) (j := r - 1) (by omega) (by omega)
      (Or.inl (by omega))
    have h0 : qComm ((s ^ 4 : Rˣ) : R) (soOddE M 0) (soOddEm M 0 (r - 1)) = 0 := by
      have h := qComm_eq_zero_swap (s ^ 4)⁻¹
        (by simpa [inv_pow] using soOddEm_qComm_e0 M (j := r - 1) (by omega) (by omega))
      simpa [inv_inv] using h
    have h1 := qComm_zero_of_comm_right ((s ^ 4 : Rˣ) : R) (((s⁻¹ ^ 4 : Rˣ) : R)) h0 hcomm
    simpa [inv_pow] using qComm_eq_zero_swap (s ^ 4) h1

/-- $[E_p(0, j), E_0]_{q^{-2}} = 0$ for $2 \le j < r$. -/
lemma soOddEp_qComm_e0 {r : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (M : SoOddQMod r R s ι) {j : ℕ} (hj2 : 2 ≤ j) (hjr : j < r) :
    qComm (((s⁻¹ ^ 4 : Rˣ) : R)) (soOddEp M 0 j) (soOddE M 0) = 0 := by
  suffices h : qComm ((s ^ 4 : Rˣ) : R) (soOddE M 0) (soOddEp M 0 j) = 0 by
    simpa [inv_pow] using qComm_eq_zero_swap (s ^ 4) h
  obtain ⟨d, hd⟩ : ∃ d, j = r - 1 - d := ⟨r - 1 - j, by omega⟩
  have h2 : 2 ≤ r - 1 - d := by omega
  subst hd
  induction d with
  | zero =>
    simp only [Nat.sub_zero]
    rw [soOddEp_last M (by omega)]
    have h0 : qComm ((s ^ 4 : Rˣ) : R) (soOddE M 0) (soOddEs M 0) = 0 := by
      have h := qComm_eq_zero_swap (s ^ 4)⁻¹
        (by simpa [inv_pow] using soOddEs_qComm_e0 M (by omega))
      simpa [inv_inv] using h
    exact qComm_zero_of_comm_right _ _ h0
      (soOddE_comm_of_far M (by omega) (by omega) (Or.inl (by omega)))
  | succ d ih =>
    rw [soOddEp_step M (by omega) (by omega), show r - 1 - (d + 1) + 1 = r - 1 - d by omega]
    exact qComm_zero_of_comm_right _ _ (ih (by omega) (by omega) (by omega))
      (soOddE_comm_of_far M (by omega) (by omega) (Or.inl (by omega)))

/-! ### 3. Block-0 Commutation Relations with $E_k$ ($1 \le k < r$) -/

/-- Bundled Block-0 commutation relations with $E_k$ ($1 \le k < r$). -/
structure SoOddBlock0E {r : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (M : SoOddQMod r R s ι) : Prop where
  em_e_prev : ∀ j, 2 ≤ j → j < r →
    qComm ((s ^ 4 : Rˣ) : R) (soOddEm M 0 j) (soOddE M (j - 1)) = 0
  em_e_far : ∀ j k, 1 ≤ j → j < r → 1 ≤ k → k < r → k ≠ j - 1 → k ≠ j →
    qComm (1 : R) (soOddEm M 0 j) (soOddE M k) = 0
  es_e_lt : ∀ k, 1 ≤ k → k + 1 < r →
    qComm (1 : R) (soOddEs M 0) (soOddE M k) = 0
  ep_e_last : 2 ≤ r →
    qComm ((s ^ 4 : Rˣ) : R) (soOddEp M 0 (r - 1)) (soOddE M (r - 1)) = 0
  ep_e_self : ∀ j, 1 ≤ j → j + 1 < r →
    qComm ((s ^ 4 : Rˣ) : R) (soOddEp M 0 j) (soOddE M j) = 0
  ep_e_far : ∀ j k, 1 ≤ j → j < r → 1 ≤ k → k < r → k ≠ j - 1 → k ≠ j →
    qComm (1 : R) (soOddEp M 0 j) (soOddE M k) = 0

private lemma lift_e_from_tail {r : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (M : SoOddQMod (r + 1) R s ι) (u : R) (X : Matrix ι ι R) {k : ℕ}
    (hk2 : 2 ≤ k) (hkr : k < r + 1) (hX : qComm u X (soOddE M k) = 0) :
    qComm u (qComm (((s⁻¹ ^ 4 : Rˣ) : R)) (soOddE M 0) X) (soOddE M k) = 0 :=
  qComm_zero_of_comm_left u _ hX
    (soOddE_comm_of_far M (by omega) hkr (Or.inl (by omega)))

private lemma comm_e1_from_block2 {r : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (M : SoOddQMod r R s ι) (hreg : SoOddQReg s) (hr : 3 ≤ r) (Y : Matrix ι ι R)
    (h0Y : soOddE M 0 * Y = Y * soOddE M 0)
    (h1Y : qComm ((s ^ 4 : Rˣ) : R) (soOddE M 1)
      (qComm (((s⁻¹ ^ 4 : Rˣ) : R)) (soOddE M 1) Y) = 0) :
    qComm (1 : R)
      (qComm (((s⁻¹ ^ 4 : Rˣ) : R)) (soOddE M 0)
        (qComm (((s⁻¹ ^ 4 : Rˣ) : R)) (soOddE M 1) Y))
      (soOddE M 1) = 0 := by
  have h10 := soOddE_serre1_right M (i := 1) (j := 0) (by omega) (by omega) (Or.inr rfl)
  have hmul := serre1_comm_middle_mul (s ^ 4) h0Y (by simpa [inv_pow] using h10)
    (by simpa [inv_pow] using h1Y)
  rw [← qComm_comm_right _ _ h0Y] at hmul
  exact hreg.matrix_cancel2 (by simpa [inv_pow] using hmul)

/-- All Block-0 $E_k$-commutation relations hold on every $U_q(B_r)$-module under `SoOddQReg s`. -/
theorem soOddBlock0E {r : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (M : SoOddQMod r R s ι) (hreg : SoOddQReg s) : SoOddBlock0E M := by
  induction r with
  | zero =>
    exact ⟨fun _ _ h ↦ by omega, fun _ _ _ h ↦ by omega, fun _ _ h ↦ by omega,
      fun h ↦ by omega, fun _ _ h ↦ by omega, fun _ _ _ h ↦ by omega⟩
  | succ r ih =>
    have htail := ih M.tail
    have h0_ge2 : ∀ t, 2 ≤ t → t < r + 1 → soOddE M 0 * soOddE M t = soOddE M t * soOddE M 0 :=
      fun t ht htr ↦ soOddE_comm_of_far M (by omega) htr (Or.inl (by omega))
    -- 1. em_e_prev
    have hem_prev : ∀ j, 2 ≤ j → j < r + 1 →
        qComm ((s ^ 4 : Rˣ) : R) (soOddEm M 0 j) (soOddE M (j - 1)) = 0 := by
      intro j hj2 hjr
      by_cases hj : j = 2
      · subst hj
        rw [soOddEm_step M (by omega) hjr, soOddEm_succ M hjr]
        exact soOddE_serre1_right M (i := 1) (j := 0) (by omega) (by omega) (Or.inr rfl)
      · rw [soOddEm_step M (by omega) hjr]
        have ht := htail.em_e_prev (j - 1) (by omega) (by omega)
        rw [soOddEm_tail, soOddE_tail, show j - 1 + 1 = j by omega,
          show j - 1 - 1 + 1 = j - 1 by omega] at ht
        exact lift_e_from_tail M _ _ (by omega) (by omega) ht
    -- 2. em_e_far
    have hem_far : ∀ j k, 1 ≤ j → j < r + 1 → 1 ≤ k → k < r + 1 → k ≠ j - 1 → k ≠ j →
        qComm (1 : R) (soOddEm M 0 j) (soOddE M k) = 0 := by
      intro j k hj1 hjr hk1 hkr hne1 hne2
      by_cases hj : j = 1
      · subst hj
        rw [soOddEm_succ M hjr, qComm_one_eq_zero_iff]
        exact soOddE_comm_of_far M (by omega) hkr (Or.inl (by omega))
      · by_cases hk : k = 1
        · subst hk
          rw [soOddEm_step M (by omega) hjr, soOddEm_step M (by omega) hjr]
          have h0Y := comm_soOddEm_of_comm_ge M (soOddE M 0) 2 h0_ge2 le_rfl (by omega) hjr
          have h1Y : qComm ((s ^ 4 : Rˣ) : R) (soOddE M 1)
              (qComm (((s⁻¹ ^ 4 : Rˣ) : R)) (soOddE M 1) (soOddEm M 2 j)) = 0 := by
            rw [← soOddEm_step M (by omega) hjr]
            have h0 := soOddEm_qComm_e0 M.tail (j := j - 1) (by omega) (by omega)
            rw [soOddEm_tail, soOddE_tail, show j - 1 + 1 = j by omega] at h0
            have h1 := qComm_eq_zero_swap (s ^ 4)⁻¹ (by rw [← inv_pow]; exact h0)
            rwa [inv_inv] at h1
          exact comm_e1_from_block2 M hreg (by omega) _ h0Y h1Y
        · rw [soOddEm_step M (by omega) hjr]
          have ht := htail.em_e_far (j - 1) (k - 1) (by omega) (by omega) (by omega) (by omega)
            (by omega) (by omega)
          rw [soOddEm_tail, soOddE_tail, show j - 1 + 1 = j by omega,
            show k - 1 + 1 = k by omega] at ht
          exact lift_e_from_tail M _ _ (by omega) hkr ht
    -- 3. es_e_lt
    have hes_lt : ∀ k, 1 ≤ k → k + 1 < r + 1 →
        qComm (1 : R) (soOddEs M 0) (soOddE M k) = 0 := by
      intro k hk1 hkr
      by_cases hk : k = 1
      · subst hk
        rw [soOddEs_step M (by omega), soOddEs_step M (by omega)]
        have h0Y := comm_soOddEs_of_comm_ge M (soOddE M 0) 2 h0_ge2 le_rfl (by omega)
        have h1Y : qComm ((s ^ 4 : Rˣ) : R) (soOddE M 1)
            (qComm (((s⁻¹ ^ 4 : Rˣ) : R)) (soOddE M 1) (soOddEs M 2)) = 0 := by
          rw [← soOddEs_step M (by omega)]
          have h0 := soOddEs_qComm_e0 M.tail (by omega)
          rw [soOddEs_tail, soOddE_tail] at h0
          have h1 := qComm_eq_zero_swap (s ^ 4)⁻¹ (by rw [← inv_pow]; exact h0)
          rwa [inv_inv] at h1
        exact comm_e1_from_block2 M hreg (by omega) _ h0Y h1Y
      · rw [soOddEs_step M (by omega)]
        have ht := htail.es_e_lt (k - 1) (by omega) (by omega)
        rw [soOddEs_tail, soOddE_tail, show k - 1 + 1 = k by omega] at ht
        exact lift_e_from_tail M _ _ (by omega) (by omega) ht
    -- 4. ep_e_last
    have hep_last : 2 ≤ r + 1 →
        qComm ((s ^ 4 : Rˣ) : R) (soOddEp M 0 r) (soOddE M r) = 0 := by
      intro hr2
      by_cases hr1 : r = 1
      · subst hr1
        rw [soOddEp_last M (by omega), show (1 : ℕ) + 1 - 1 = 1 by omega,
          soOddEs_step M (by omega), soOddEs_last M (by omega)]
        rw [soOddE_of_lt M (by omega), soOddE_of_lt M (by omega)]
        have hs := qComm_serre2 (s ^ 4) (M.e_serre2 ⟨1, by omega⟩ ⟨0, by omega⟩ (by simp) (by simp))
        simpa [inv_pow] using hs
      · rw [soOddEp_zero_eq_qComm M (by omega) (by omega)]
        have ht := htail.ep_e_last (by omega)
        rw [soOddEp_tail, soOddE_tail, show r - 1 + 1 = r by omega] at ht
        exact lift_e_from_tail M _ _ (by omega) (by omega) ht
    -- 5. ep_e_far for j ≥ 2
    have hep_far_ge2 : ∀ j k, 2 ≤ j → j < r + 1 → 1 ≤ k → k < r + 1 → k ≠ j - 1 → k ≠ j →
        qComm (1 : R) (soOddEp M 0 j) (soOddE M k) = 0 := by
      intro j k hj2 hjr hk1 hkr hne1 hne2
      by_cases hk : k = 1
      · subst hk
        rw [soOddEp_zero_eq_qComm M hj2 hjr]
        have h1j : soOddEp M 1 j = qComm (((s⁻¹ ^ 4 : Rˣ) : R)) (soOddE M 1) (soOddEp M 2 j) := by
          have h := soOddEp_zero_eq_qComm M.tail (j := j - 1) (by omega) (by omega)
          rw [soOddEp_tail, soOddEp_tail, soOddE_tail, show j - 1 + 1 = j by omega] at h
          exact h
        rw [h1j]
        have h0Y := comm_soOddEp_of_comm_ge M (soOddE M 0) 2 h0_ge2 le_rfl (by omega) hjr
        have h1Y : qComm ((s ^ 4 : Rˣ) : R) (soOddE M 1)
            (qComm (((s⁻¹ ^ 4 : Rˣ) : R)) (soOddE M 1) (soOddEp M 2 j)) = 0 := by
          rw [← h1j]
          have h0 := soOddEp_qComm_e0 M.tail (j := j - 1) (by omega) (by omega)
          rw [soOddEp_tail, soOddE_tail, show j - 1 + 1 = j by omega] at h0
          have h1 := qComm_eq_zero_swap (s ^ 4)⁻¹ (by rw [← inv_pow]; exact h0)
          rwa [inv_inv] at h1
        exact comm_e1_from_block2 M hreg (by omega) _ h0Y h1Y
      · rw [soOddEp_zero_eq_qComm M hj2 hjr]
        have ht := htail.ep_e_far (j - 1) (k - 1) (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega)
        rw [soOddEp_tail, soOddE_tail, show j - 1 + 1 = j by omega,
          show k - 1 + 1 = k by omega] at ht
        exact lift_e_from_tail M _ _ (by omega) hkr ht
    -- 6. ep_e_self
    have hep_self : ∀ j, 1 ≤ j → j + 1 < r + 1 →
        qComm ((s ^ 4 : Rˣ) : R) (soOddEp M 0 j) (soOddE M j) = 0 := by
      intro j hj1 hjr
      by_cases hj : j = 1
      · subst hj
        rw [soOddEp_step M (by omega) hjr]
        have hser := soOddE_serre1_right M (i := 1) (j := 2) (by omega) (by omega) (Or.inl rfl)
        by_cases hr2 : r = 2
        · subst hr2
          rw [soOddEp_last M (i := 0) (by omega)]
          have hs1 : soOddEs M 0 * soOddE M 1 = soOddE M 1 * soOddEs M 0 :=
            (qComm_one_eq_zero_iff _ _).mp (hes_lt 1 (by omega) (by omega))
          rw [← qComm_comm_right _ _ hs1]
          exact qComm_zero_of_comm_left _ _ hser hs1
        · rw [soOddEp_step M (by omega) (by omega)]
          have hcomm : soOddEp M 0 3 * soOddE M 1 = soOddE M 1 * soOddEp M 0 3 :=
            (qComm_one_eq_zero_iff _ _).mp
              (hep_far_ge2 3 1 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
          rw [← qComm_comm_right _ _ hcomm]
          exact qComm_zero_of_comm_left _ _ hser hcomm
      · rw [soOddEp_zero_eq_qComm M (by omega) (by omega)]
        have ht := htail.ep_e_self (j - 1) (by omega) (by omega)
        rw [soOddEp_tail, soOddE_tail, show j - 1 + 1 = j by omega] at ht
        exact lift_e_from_tail M _ _ (by omega) (by omega) ht
    -- 7. ep_e_far
    have hep_far : ∀ j k, 1 ≤ j → j < r + 1 → 1 ≤ k → k < r + 1 → k ≠ j - 1 → k ≠ j →
        qComm (1 : R) (soOddEp M 0 j) (soOddE M k) = 0 := by
      intro j k hj1 hjr hk1 hkr hne1 hne2
      by_cases hj : j = 1
      · subst hj
        by_cases hk2 : k = 2
        · subst hk2
          rw [soOddEp_step M (by omega) hkr]
          by_cases hr2 : r = 2
          · subst hr2
            -- Rank-3 boundary case via serre2_ep01_comm_mul + hreg.matrix_cancel3
            rw [soOddEp_last M (i := 0) (by omega), ← soOddEm_qComm_e_last M (by omega)]
            have hr1 : soOddEm M 0 2 * soOddE M 1 -
                ((s ^ 4 : Rˣ) : R) • (soOddE M 1 * soOddEm M 0 2) = 0 :=
              hem_prev 2 (by omega) (by omega)
            have hr2' : qComm (1 : R) (qComm (((s⁻¹ ^ 4 : Rˣ) : R))
                (soOddEm M 0 2) (soOddE M 2)) (soOddE M 1) = 0 := by
              rw [soOddEm_qComm_e_last M (by omega)]
              exact hes_lt 1 (by omega) (by omega)
            have hr4 : soOddE M 2 * soOddE M 2 * soOddE M 2 * soOddE M 1 -
                (((s ^ 4 : Rˣ) : R) + 1 + ((s⁻¹ ^ 4 : Rˣ) : R)) •
                  (soOddE M 2 * soOddE M 2 * soOddE M 1 * soOddE M 2) +
                (((s ^ 4 : Rˣ) : R) + 1 + ((s⁻¹ ^ 4 : Rˣ) : R)) •
                  (soOddE M 2 * soOddE M 1 * soOddE M 2 * soOddE M 2) -
                soOddE M 1 * soOddE M 2 * soOddE M 2 * soOddE M 2 = 0 := by
              rw [soOddE_of_lt M (by omega), soOddE_of_lt M (by omega)]
              exact M.e_serre2 ⟨2, by omega⟩ ⟨1, by omega⟩ (by simp) (by simp)
            have hr3 : soOddE M 2 * soOddE M 2 * soOddE M 2 * soOddEm M 0 2 -
                (((s ^ 4 : Rˣ) : R) + 1 + ((s⁻¹ ^ 4 : Rˣ) : R)) •
                  (soOddE M 2 * soOddE M 2 * soOddEm M 0 2 * soOddE M 2) +
                (((s ^ 4 : Rˣ) : R) + 1 + ((s⁻¹ ^ 4 : Rˣ) : R)) •
                  (soOddE M 2 * soOddEm M 0 2 * soOddE M 2 * soOddE M 2) -
                soOddEm M 0 2 * soOddE M 2 * soOddE M 2 * soOddE M 2 = 0 := by
              set A := soOddE M 0
              set B := soOddE M 2
              set C := soOddE M 1
              set c3 : R := ((s ^ 4 : Rˣ) : R) + 1 + ((s⁻¹ ^ 4 : Rˣ) : R)
              have hAB : A * B = B * A :=
                soOddE_comm_of_far M (by omega) (by omega) (Or.inl (by omega))
              have hEm : soOddEm M 0 2 = qComm (((s⁻¹ ^ 4 : Rˣ) : R)) A C := by
                rw [soOddEm_step M (by omega) (by omega), soOddEm_succ M (by omega)]
              rw [hEm]
              have hzero : qComm (((s⁻¹ ^ 4 : Rˣ) : R)) A
                  (B * B * B * C - c3 • (B * B * C * B) + c3 • (B * C * B * B) -
                    C * B * B * B) = 0 := by
                rw [hr4]; simp [qComm_def]
              rw [← hzero]
              have hL1 : A * (B * (B * (B * C))) = B * (B * (B * (A * C))) := by
                rw [← mul_assoc A B, hAB, mul_assoc B A, ← mul_assoc A B, hAB, mul_assoc B A,
                  ← mul_assoc A B, hAB, mul_assoc]
              have hL2 : A * (B * (B * (C * B))) = B * (B * ((A * C) * B)) := by
                rw [← mul_assoc A B, hAB, mul_assoc B A, ← mul_assoc A B, hAB, mul_assoc, mul_assoc]
              have hL3 : A * (B * (C * (B * B))) = B * ((A * C) * (B * B)) := by
                rw [← mul_assoc A B, hAB, mul_assoc, mul_assoc]
              have hR1 : B * (B * (B * (C * A))) = B * (B * (B * C)) * A := by simp only [mul_assoc]
              have hR2 : B * (B * (C * (A * B))) = B * (B * (C * B)) * A := by
                rw [hAB]; simp only [mul_assoc]
              have hR3 : B * (C * (A * (B * B))) = B * (C * (B * B)) * A := by
                rw [← mul_assoc A B, hAB, mul_assoc B A, hAB]; simp only [mul_assoc]
              have hR4 : C * (A * (B * (B * B))) = C * (B * (B * B)) * A := by
                rw [← mul_assoc A B, hAB, mul_assoc B A, ← mul_assoc A B, hAB, mul_assoc B A, hAB]
                simp only [mul_assoc]
              simp only [qComm_def, mul_sub, sub_mul, mul_add, add_mul, mul_smul_comm,
                smul_mul_assoc, smul_sub, smul_add, mul_assoc, hL1, hL2, hL3, hR2, hR3, hR4]
              module
            have hmul := serre2_ep01_comm_mul (s ^ 4) hr1 (by simpa [inv_pow] using hr2')
              (by simpa [inv_pow] using hr3) (by simpa [inv_pow] using hr4)
            exact hreg.matrix_cancel3 (by simpa [inv_pow] using hmul)
          · -- r ≥ 3: serre1_comm_middle_mul on A = Ep(0, 3), B = E_2, C = E_1
            rw [soOddEp_step M (by omega) (by omega)]
            have hAC : soOddEp M 0 3 * soOddE M 1 = soOddE M 1 * soOddEp M 0 3 :=
              (qComm_one_eq_zero_iff _ _).mp
                (hep_far_ge2 3 1 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
            have hBA : qComm ((s ^ 4 : Rˣ) : R)
                (qComm (((s⁻¹ ^ 4 : Rˣ) : R)) (soOddEp M 0 3) (soOddE M 2)) (soOddE M 2) = 0 := by
              rw [← soOddEp_step M (by omega) (by omega)]
              exact hep_self 2 (by omega) (by omega)
            have hBC := soOddE_serre1_left M (i := 2) (j := 1) (by omega) (by omega) (Or.inr rfl)
            have hmul := serre1_comm_middle_mul (s ^ 4) hAC (by simpa [inv_pow] using hBA)
              (by simpa [inv_pow] using hBC)
            exact hreg.matrix_cancel2 (by simpa [inv_pow] using hmul)
        · -- j = 1, k ≥ 3
          rw [soOddEp_step M (by omega) (by omega)]
          have h1 := hep_far_ge2 2 k (by omega) (by omega) hk1 hkr (by omega) (by omega)
          have h2 := soOddE_comm_of_far M (i := 1) (j := k) (by omega) hkr (Or.inl (by omega))
          rw [qComm_deriv, h1, (qComm_one_eq_zero_iff _ _).mpr h2]
          simp [qComm_def]
      · exact hep_far_ge2 j k (by omega) hjr hk1 hkr hne1 hne2
    exact ⟨hem_prev, hem_far, hes_lt, hep_last, hep_self, hep_far⟩

/-! ### 4. Block-0 Commutation Relations with $F_k$ ($0 \le k < r$) -/

lemma soOddEm_comm_f_zero {r : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (M : SoOddQMod r R s ι) {j : ℕ} (hj2 : 2 ≤ j) (hjr : j < r) :
    qComm (1 : R) (soOddEm M 0 j) (soOddF M 0) = -(soOddEm M 1 j * soOddKInv M 0) := by
  have hf1 := (qComm_f_zero_of_comm M 0 1 (by omega)).1 le_rfl (by omega) hjr
  rw [soOddEm_step M (by omega) hjr, qComm_deriv, qComm_eOp_fOp_self M (by omega), hf1,
    soOddKInv_of_lt M (by omega)]
  simp only [qComm_def, mul_zero, zero_mul, smul_zero, sub_self, add_zero]
  exact qComm_hOp_left_long (shiftsWt_soOddEm M (by omega) hjr) ⟨0, by omega⟩ (by simp; omega)
    (soOddRootM_even r 1 j ⟨0, by omega⟩ (by simp; omega))
    (by simp [soOddKExp_apply, soOddRootM_apply, show 0 + 1 < r by omega, show ¬(0 = j) by omega,
      show ¬(1 = j) by omega])

lemma soOddEs_comm_f_zero {r : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (M : SoOddQMod r R s ι) (hr2 : 2 ≤ r) :
    qComm (1 : R) (soOddEs M 0) (soOddF M 0) = -(soOddEs M 1 * soOddKInv M 0) := by
  have hf1 := (qComm_f_zero_of_comm M 0 1 (by omega)).2.1 le_rfl (by omega)
  rw [soOddEs_step M (by omega), qComm_deriv, qComm_eOp_fOp_self M (by omega), hf1,
    soOddKInv_of_lt M (by omega)]
  simp only [qComm_def, mul_zero, zero_mul, smul_zero, sub_self, add_zero]
  exact qComm_hOp_left_long (shiftsWt_soOddEs M (by omega)) ⟨0, by omega⟩ (by simp; omega)
    (soOddRootS_even r 1 ⟨0, by omega⟩ (by simp; omega))
    (by simp [soOddKExp_apply, soOddRootS_apply, show 0 + 1 < r by omega])

lemma soOddEp_comm_f_zero_ge2 {r : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (M : SoOddQMod r R s ι) {j : ℕ} (hj2 : 2 ≤ j) (hjr : j < r) :
    qComm (1 : R) (soOddEp M 0 j) (soOddF M 0) = -(soOddEp M 1 j * soOddKInv M 0) := by
  have hf1 := (qComm_f_zero_of_comm M 0 1 (by omega)).2.2 le_rfl (by omega) hjr
  rw [soOddEp_zero_eq_qComm M hj2 hjr, qComm_deriv, qComm_eOp_fOp_self M (by omega), hf1,
    soOddKInv_of_lt M (by omega)]
  simp only [qComm_def, mul_zero, zero_mul, smul_zero, sub_self, add_zero]
  exact qComm_hOp_left_long (shiftsWt_soOddEp M (by omega) hjr) ⟨0, by omega⟩ (by simp; omega)
    (soOddRootP_even r 1 j ⟨0, by omega⟩ (by simp; omega))
    (by simp [soOddKExp_apply, soOddRootP_apply, show 0 + 1 < r by omega, show ¬(0 = j) by omega,
      show ¬(1 = j) by omega])

lemma soOddEm_comm_f_lt {r : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (M : SoOddQMod r R s ι) {j k : ℕ} (hj1 : 1 ≤ j) (hjk : j ≤ k) (hkr : k < r) :
    qComm (1 : R) (soOddEm M 0 j) (soOddF M k) = 0 := by
  induction j with
  | zero => omega
  | succ j ih =>
    by_cases hj0 : j = 0
    · subst hj0
      rw [soOddEm_succ M (by omega)]
      exact qComm_eOp_fOp_ne M (by omega)
    · rw [← soOddEm_qComm_e M (by omega) (by omega), qComm_deriv, ih (by omega) (by omega),
        qComm_eOp_fOp_ne M (by omega)]
      simp [qComm_def]

lemma soOddEm_comm_f_eq {r : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (M : SoOddQMod r R s ι) {k : ℕ} (hk1 : 1 ≤ k) (hkr : k + 1 < r) :
    qComm (1 : R) (soOddEm M 0 (k + 1)) (soOddF M k) = soOddK M k * soOddEm M 0 k := by
  have hf := soOddEm_comm_f_lt M hk1 le_rfl (by omega)
  rw [← soOddEm_qComm_e M hk1 hkr, qComm_deriv, hf, qComm_eOp_fOp_self M (by omega),
    soOddK_of_lt M (by omega)]
  simp only [qComm_def, mul_zero, zero_mul, smul_zero, sub_self, zero_add]
  exact qComm_hOp_right_long (shiftsWt_soOddEm M (by omega) (by omega)) ⟨k, by omega⟩
    (by simp; omega) (soOddRootM_even r 0 k ⟨k, by omega⟩ (by simp; omega))
    (by simp [soOddKExp_apply, soOddRootM_apply, show k + 1 < r by omega, show ¬(k = 0) by omega])

private lemma soOddK_mul_e_adj {r : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (M : SoOddQMod r R s ι) {i j : ℕ} (hi : i < r) (hj : j < r) (hadj : i + 1 = j ∨ j + 1 = i) :
    soOddK M i * soOddE M j = (((s⁻¹ ^ 4 : Rˣ) : R)) • (soOddE M j * soOddK M i) := by
  rw [soOddK_of_lt M hi, soOddE_of_lt M hj]
  have hke := M.kOp_mul_eOp ⟨i, hi⟩ ⟨j, hj⟩
  have hcar : soOddCartan r ⟨i, hi⟩ ⟨j, hj⟩ = -2 :=
    soOddCartan_adj r ⟨i, hi⟩ ⟨j, hj⟩ (by simp; omega)
  have hinv : (((s ^ 2) ^ (-2 : ℤ) : Rˣ) : R) = ((s⁻¹ ^ 4 : Rˣ) : R) := by
    congr 1; rw [zpow_neg]; change ((s ^ 2) ^ (2 : ℕ))⁻¹ = s⁻¹ ^ 4
    rw [← pow_mul, inv_pow]
  rwa [hcar, hinv] at hke

private lemma soOddEm_comm_e_gt {r : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (M : SoOddQMod r R s ι) {j k : ℕ} (hj1 : 1 ≤ j) (hjk : j < k) (hkr : k < r) :
    soOddEm M 0 j * soOddE M k = soOddE M k * soOddEm M 0 j := by
  induction j with
  | zero => omega
  | succ j ih =>
    by_cases hj0 : j = 0
    · subst hj0; rw [soOddEm_succ M (by omega)]
      exact soOddE_comm_of_far M (by omega) hkr (Or.inl (by omega))
    · rw [← soOddEm_qComm_e M (by omega) (by omega)]
      exact (comm_qComm_both _ (ih (by omega) (by omega)).symm
        (soOddE_comm_of_far M (by omega) hkr (Or.inl (by omega))).symm).symm

lemma soOddEm_comm_f_ne {r : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (M : SoOddQMod r R s ι) {j k : ℕ} (hj1 : 1 ≤ j) (hjr : j < r) (hk1 : 1 ≤ k) (hkr : k < r)
    (hne : k ≠ j - 1) :
    qComm (1 : R) (soOddEm M 0 j) (soOddF M k) = 0 := by
  by_cases hlt : j ≤ k
  · exact soOddEm_comm_f_lt M hj1 hlt hkr
  · obtain ⟨d, hd⟩ : ∃ d, j = k + 2 + d := ⟨j - k - 2, by omega⟩
    subst hd
    induction d with
    | zero =>
      simp only [Nat.add_zero]
      rw [← soOddEm_qComm_e M (by omega) hjr, qComm_deriv, soOddEm_comm_f_eq M hk1 (by omega),
        qComm_eOp_fOp_ne M (by omega)]
      simp only [qComm_def, mul_zero, zero_mul, smul_zero, sub_self, add_zero]
      have hke := soOddK_mul_e_adj M hkr (by omega) (Or.inl rfl)
      have hce := soOddEm_comm_e_gt M hk1 (Nat.lt_succ_self k) (by omega)
      rw [mul_assoc, hce, ← mul_assoc, hke, smul_mul_assoc, mul_assoc, sub_self]
    | succ d ih =>
      rw [show k + 2 + (d + 1) = (k + 2 + d) + 1 by omega]
      rw [← soOddEm_qComm_e M (by omega) (by omega), qComm_deriv,
        ih (by omega) (by omega) (by omega) (by omega), qComm_eOp_fOp_ne M (by omega)]
      simp [qComm_def]

lemma soOddEs_comm_f_last {r : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (M : SoOddQMod r R s ι) (hr2 : 2 ≤ r) :
    qComm (1 : R) (soOddEs M 0) (soOddF M (r - 1)) =
      (((s ^ 2 : Rˣ) : R) + ((s⁻¹ ^ 2 : Rˣ) : R)) • (soOddK M (r - 1) * soOddEm M 0 (r - 1)) := by
  have hf := soOddEm_comm_f_ne M (j := r - 1) (k := r - 1) (by omega) (by omega) (by omega)
    (by omega) (by omega)
  rw [← soOddEm_qComm_e_last M hr2, qComm_deriv, hf, qComm_eOp_fOp_self M (by omega),
    soOddK_of_lt M (by omega)]
  simp only [qComm_def, mul_zero, zero_mul, smul_zero, sub_self, zero_add]
  exact qComm_hOp_right_short (shiftsWt_soOddEm M (by omega) (by omega))
    ⟨r - 1, by omega⟩ (by simp; omega)
    (by simp [soOddKExp_apply, soOddRootM_apply, show ¬(r - 1 + 1 < r) by omega,
      show ¬(r - 1 = 0) by omega])

lemma soOddEs_comm_f_lt {r : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (M : SoOddQMod r R s ι) {k : ℕ} (hk1 : 1 ≤ k) (hkr : k + 1 < r) :
    qComm (1 : R) (soOddEs M 0) (soOddF M k) = 0 := by
  rw [← soOddEm_qComm_e_last M (by omega), qComm_deriv, qComm_eOp_fOp_ne M (by omega)]
  by_cases hlast : k = r - 2
  · have hrm : r - 1 = k + 1 := by omega
    rw [hrm, soOddEm_comm_f_eq M hk1 hkr]
    simp only [qComm_def, mul_zero, zero_mul, smul_zero, sub_self, add_zero]
    have hke := soOddK_mul_e_adj M (by omega) hkr (Or.inl rfl)
    have hce := soOddEm_comm_e_gt M hk1 (Nat.lt_succ_self k) hkr
    rw [mul_assoc, hce, ← mul_assoc, hke, smul_mul_assoc, mul_assoc, sub_self]
  · rw [soOddEm_comm_f_ne M (by omega) (by omega) hk1 (by omega) (by omega)]
    simp [qComm_def]

lemma soOddEp_comm_f_last {r : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (M : SoOddQMod r R s ι) (hr2 : 2 ≤ r) :
    qComm (1 : R) (soOddEp M 0 (r - 1)) (soOddF M (r - 1)) =
      (((s ^ 2 : Rˣ) : R) + ((s⁻¹ ^ 2 : Rˣ) : R)) • (soOddK M (r - 1) * soOddEs M 0) := by
  rw [soOddEp_last M (by omega), qComm_deriv, soOddEs_comm_f_last M hr2,
    qComm_eOp_fOp_self M (by omega)]
  have hz : qComm (1 : R) (soOddEs M 0) (hOp M ⟨r - 1, by omega⟩) = 0 :=
    qComm_hOp_zero (shiftsWt_soOddEs M (by omega)) ⟨r - 1, by omega⟩
      (fun h ↦ absurd h (by simp; omega))
      (by simp [soOddKExp_apply, soOddRootS_apply, show ¬(r - 1 + 1 < r) by omega,
        show ¬(r - 1 = 0) by omega])
  rw [hz, add_zero]
  have hke : soOddE M (r - 1) * soOddK M (r - 1) =
      (((s⁻¹ ^ 4 : Rˣ) : R)) • (soOddK M (r - 1) * soOddE M (r - 1)) := by
    rw [soOddE_of_lt M (by omega), soOddK_of_lt M (by omega)]
    have h := M.kOp_mul_eOp ⟨r - 1, by omega⟩ ⟨r - 1, by omega⟩
    have hcar : soOddCartan r ⟨r - 1, by omega⟩ ⟨r - 1, by omega⟩ = 2 := by
      rw [soOddCartan_self]; simp; omega
    rw [hcar] at h
    have hinv : ((s⁻¹ ^ 4 : Rˣ) : R) * (((s ^ 2) ^ (2 : ℤ) : Rˣ) : R) = 1 := by
      rw [← Units.val_mul, ← Units.val_one]; congr 1
      change s⁻¹ ^ 4 * (s ^ 2) ^ (2 : ℕ) = 1
      rw [← pow_mul, inv_pow, inv_mul_cancel]
    calc M.eOp ⟨r - 1, by omega⟩ * M.kOp ⟨r - 1, by omega⟩
        = (((s⁻¹ ^ 4 : Rˣ) : R) * (((s ^ 2) ^ (2 : ℤ) : Rˣ) : R)) •
            (M.eOp ⟨r - 1, by omega⟩ * M.kOp ⟨r - 1, by omega⟩) := by rw [hinv, one_smul]
      _ = ((s⁻¹ ^ 4 : Rˣ) : R) • (M.kOp ⟨r - 1, by omega⟩ * M.eOp ⟨r - 1, by omega⟩) := by
          rw [mul_smul, ← h]
  rw [qComm_def, one_smul, smul_mul_assoc, mul_smul_comm, ← smul_sub, ← mul_assoc, hke,
    smul_mul_assoc, mul_assoc, mul_assoc, ← mul_smul_comm, ← mul_sub, ← qComm_def,
    soOddEm_qComm_e_last M hr2]

lemma soOddEp_comm_f_lt {r : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (M : SoOddQMod r R s ι) {j k : ℕ} (hk1 : 1 ≤ k) (hkj : k < j) (hjr : j < r) :
    qComm (1 : R) (soOddEp M 0 j) (soOddF M k) = 0 := by
  obtain ⟨d, hd⟩ : ∃ d, j = r - 1 - d := ⟨r - 1 - j, by omega⟩
  have hkl : k < r - 1 - d := by omega
  subst hd
  induction d with
  | zero =>
    simp only [Nat.sub_zero]
    rw [soOddEp_last M (by omega), qComm_deriv, soOddEs_comm_f_lt M hk1 (by omega),
      qComm_eOp_fOp_ne M (by omega)]
    simp [qComm_def]
  | succ d ih =>
    rw [soOddEp_step M (by omega) (by omega), show r - 1 - (d + 1) + 1 = r - 1 - d by omega,
      qComm_deriv, ih (by omega) (by omega) (by omega), qComm_eOp_fOp_ne M (by omega)]
    simp [qComm_def]

lemma soOddEp_comm_f_eq {r : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (M : SoOddQMod r R s ι) {k : ℕ} (hk1 : 1 ≤ k) (hkr : k + 1 < r) :
    qComm (1 : R) (soOddEp M 0 k) (soOddF M k) = soOddK M k * soOddEp M 0 (k + 1) := by
  have hf := soOddEp_comm_f_lt M hk1 (Nat.lt_succ_self k) hkr
  rw [soOddEp_step M (by omega) hkr, qComm_deriv, hf, qComm_eOp_fOp_self M (by omega),
    soOddK_of_lt M (by omega)]
  simp only [qComm_def, mul_zero, zero_mul, smul_zero, sub_self, zero_add]
  exact qComm_hOp_right_long (shiftsWt_soOddEp M (by omega) hkr) ⟨k, by omega⟩
    (by simp; omega) (soOddRootP_even r 0 (k + 1) ⟨k, by omega⟩ (by simp; omega))
    (by simp [soOddKExp_apply, soOddRootP_apply, show k + 1 < r by omega, show ¬(k = 0) by omega])

lemma soOddEp_comm_f_ne {r : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (M : SoOddQMod r R s ι) (hreg : SoOddQReg s) {j k : ℕ} (hj1 : 1 ≤ j) (hjr : j < r)
    (hk1 : 1 ≤ k) (hkr : k < r) (hne : k ≠ j) :
    qComm (1 : R) (soOddEp M 0 j) (soOddF M k) = 0 := by
  by_cases hlt : k < j
  · exact soOddEp_comm_f_lt M hk1 hlt hjr
  · have hb0 := soOddBlock0E M hreg
    obtain ⟨d, hd⟩ : ∃ d, j = k - 1 - d := ⟨k - 1 - j, by omega⟩
    have h1 : 1 ≤ k - 1 - d := by omega
    subst hd
    induction d with
    | zero =>
      simp only [Nat.sub_zero]
      rw [soOddEp_step M (by omega) (by omega), show k - 1 + 1 = k by omega, qComm_deriv,
        qComm_eOp_fOp_ne M (by omega)]
      have hke := soOddK_mul_e_adj M hkr (j := k - 1) (by omega) (Or.inr (by omega))
      by_cases hklast : k + 1 < r
      · rw [soOddEp_comm_f_eq M hk1 hklast]
        simp only [qComm_def, mul_zero, zero_mul, smul_zero, sub_self, add_zero]
        have hce : soOddEp M 0 (k + 1) * soOddE M (k - 1) =
            soOddE M (k - 1) * soOddEp M 0 (k + 1) :=
          (qComm_one_eq_zero_iff _ _).mp
            (hb0.ep_e_far (k + 1) (k - 1) (by omega) hklast (by omega) (by omega)
              (by omega) (by omega))
        rw [mul_assoc, hce, ← mul_assoc, hke, smul_mul_assoc, mul_assoc, sub_self]
      · have hkeq : k = r - 1 := by omega
        rw [hkeq, soOddEp_comm_f_last M (by omega)]
        simp only [qComm_def, mul_zero, zero_mul, smul_zero, sub_self, add_zero, smul_mul_assoc,
          mul_smul_comm]
        have hce : soOddEs M 0 * soOddE M (r - 1 - 1) = soOddE M (r - 1 - 1) * soOddEs M 0 :=
          (qComm_one_eq_zero_iff _ _).mp (hb0.es_e_lt (r - 1 - 1) (by omega) (by omega))
        rw [hkeq] at hke
        rw [mul_assoc, hce, ← mul_assoc, hke, smul_mul_assoc, mul_assoc, smul_comm, sub_self]
    | succ d ih =>
      rw [soOddEp_step M (by omega) (by omega), show k - 1 - (d + 1) + 1 = k - 1 - d by omega,
        qComm_deriv, ih (by omega) (by omega) (by omega) (by omega) (by omega),
        qComm_eOp_fOp_ne M (by omega)]
      simp [qComm_def]

/-- $[E_p(0, 1), F_0]_1$ at rank $r = 2$: equals $-(q^2 - 1) E_s(1)^2 K_0^{-1}$. -/
lemma soOddEp_comm_f_zero_one_r2 {ι : Type} [Fintype ι] [DecidableEq ι]
    (M : SoOddQMod 2 R s ι) :
    qComm (1 : R) (soOddEp M 0 1) (soOddF M 0) =
      -((((s ^ 4 : Rˣ) : R) - 1) • (soOddEs M 1 * soOddEs M 1 * soOddKInv M 0)) := by
  rw [show (1 : ℕ) = 2 - 1 by rfl, soOddEp_last M (by omega), qComm_deriv,
    soOddEs_comm_f_zero M (by omega), qComm_eOp_fOp_ne M (by omega)]
  have he1 : soOddE M 1 = soOddEs M 1 := (soOddEs_last M (by omega)).symm
  have hke : soOddKInv M 0 * soOddE M 1 = ((s ^ 4 : Rˣ) : R) • (soOddE M 1 * soOddKInv M 0) := by
    rw [soOddKInv_of_lt M (by omega), soOddE_of_lt M (by omega)]
    have h := M.kInvOp_mul_eOp ⟨0, by omega⟩ ⟨1, by omega⟩
    have hcar : soOddCartan 2 ⟨0, by omega⟩ ⟨1, by omega⟩ = -2 :=
      soOddCartan_adj 2 ⟨0, by omega⟩ ⟨1, by omega⟩ (by simp)
    have hq : (((s ^ 2) ^ (-(-2 : ℤ)) : Rˣ) : R) = ((s ^ 4 : Rˣ) : R) := by
      congr 1; change (s ^ 2) ^ (2 : ℕ) = s ^ 4; rw [← pow_mul]
    rwa [hcar, hq] at h
  simp only [qComm_def, one_smul, mul_zero, zero_mul, sub_self, add_zero, neg_mul, mul_neg,
    sub_neg_eq_add, sub_smul, neg_sub]
  rw [he1] at hke ⊢
  rw [mul_assoc, hke, mul_smul_comm, ← mul_assoc]
  abel

/-- $[E_p(0, 1), F_0]_1$ at rank $r \ge 3$: equals
$-(q^2 E_p(1, 2) E_m(1, 2) - q^{-2} E_m(1, 2) E_p(1, 2)) K_0^{-1}$. -/
lemma soOddEp_comm_f_zero_one_ge3 {r : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (M : SoOddQMod r R s ι) (hr : 3 ≤ r) :
    qComm (1 : R) (soOddEp M 0 1) (soOddF M 0) =
      -((((s ^ 4 : Rˣ) : R) • (soOddEp M 1 2 * soOddEm M 1 2) -
        ((s⁻¹ ^ 4 : Rˣ) : R) • (soOddEm M 1 2 * soOddEp M 1 2)) * soOddKInv M 0) := by
  rw [soOddEp_step M (by omega) (by omega), qComm_deriv,
    soOddEp_comm_f_zero_ge2 M (by omega) (by omega), qComm_eOp_fOp_ne M (by omega)]
  have he1 : soOddE M 1 = soOddEm M 1 2 := (soOddEm_succ M (by omega)).symm
  have hke : soOddKInv M 0 * soOddE M 1 = ((s ^ 4 : Rˣ) : R) • (soOddE M 1 * soOddKInv M 0) := by
    rw [soOddKInv_of_lt M (by omega), soOddE_of_lt M (by omega)]
    have h := M.kInvOp_mul_eOp ⟨0, by omega⟩ ⟨1, by omega⟩
    have hcar : soOddCartan r ⟨0, by omega⟩ ⟨1, by omega⟩ = -2 :=
      soOddCartan_adj r ⟨0, by omega⟩ ⟨1, by omega⟩ (by simp)
    have hq : (((s ^ 2) ^ (-(-2 : ℤ)) : Rˣ) : R) = ((s ^ 4 : Rˣ) : R) := by
      congr 1; change (s ^ 2) ^ (2 : ℕ) = s ^ 4; rw [← pow_mul]
    rwa [hcar, hq] at h
  simp only [qComm_def, mul_zero, zero_mul, smul_zero, sub_self, add_zero, neg_mul, mul_neg,
    smul_neg, sub_neg_eq_add, sub_mul, smul_mul_assoc, neg_sub]
  rw [he1] at hke ⊢
  rw [mul_assoc, hke, mul_smul_comm, ← mul_assoc, ← mul_assoc]
  abel

/-! ### 5. Ordered Block-0 / Block-1 Pairs and Telescoping Recurrences -/

/-- Ordered index `t : Fin (2 * r - 3)` (for $r \ge 2$) enumerating the $2r - 3$ interior Block-0
root vectors: `m(2) < m(3) < ... < m(r-1) < s < p(r-1) < ... < p(2)`. -/
def soOddB0Op {r : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (M : SoOddQMod r R s ι) (t : Fin (2 * r - 3)) : Matrix ι ι R :=
  if t.1 < r - 2 then soOddEm M 0 (t.1 + 2)
  else if t.1 = r - 2 then soOddEs M 0
  else soOddEp M 0 (2 * r - 2 - t.1)

/-- Corresponding Block-1 root vector for `t : Fin (2 * r - 3)`. -/
def soOddB1Op {r : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (M : SoOddQMod r R s ι) (t : Fin (2 * r - 3)) : Matrix ι ι R :=
  if t.1 < r - 2 then soOddEm M 1 (t.1 + 2)
  else if t.1 = r - 2 then soOddEs M 1
  else soOddEp M 1 (2 * r - 2 - t.1)

@[simp] lemma soOddB0Op_of_lt {r : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (M : SoOddQMod r R s ι) {t : Fin (2 * r - 3)} (ht : t.1 < r - 2) :
    soOddB0Op M t = soOddEm M 0 (t.1 + 2) := by
  simp [soOddB0Op, ht]

@[simp] lemma soOddB0Op_mid {r : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (M : SoOddQMod r R s ι) {t : Fin (2 * r - 3)} (ht : t.1 = r - 2) :
    soOddB0Op M t = soOddEs M 0 := by
  simp [soOddB0Op, ht]

@[simp] lemma soOddB0Op_of_gt {r : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (M : SoOddQMod r R s ι) {t : Fin (2 * r - 3)} (ht : r - 2 < t.1) :
    soOddB0Op M t = soOddEp M 0 (2 * r - 2 - t.1) := by
  simp [soOddB0Op, show ¬(t.1 < r - 2) by omega, show t.1 ≠ r - 2 by omega]

@[simp] lemma soOddB1Op_of_lt {r : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (M : SoOddQMod r R s ι) {t : Fin (2 * r - 3)} (ht : t.1 < r - 2) :
    soOddB1Op M t = soOddEm M 1 (t.1 + 2) := by
  simp [soOddB1Op, ht]

@[simp] lemma soOddB1Op_mid {r : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (M : SoOddQMod r R s ι) {t : Fin (2 * r - 3)} (ht : t.1 = r - 2) :
    soOddB1Op M t = soOddEs M 1 := by
  simp [soOddB1Op, ht]

@[simp] lemma soOddB1Op_of_gt {r : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (M : SoOddQMod r R s ι) {t : Fin (2 * r - 3)} (ht : r - 2 < t.1) :
    soOddB1Op M t = soOddEp M 1 (2 * r - 2 - t.1) := by
  simp [soOddB1Op, show ¬(t.1 < r - 2) by omega, show t.1 ≠ r - 2 by omega]

lemma soOddB0Op_eq_qComm {r : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (M : SoOddQMod r R s ι) (hr : 2 ≤ r) (t : Fin (2 * r - 3)) :
    soOddB0Op M t = qComm (((s⁻¹ ^ 4 : Rˣ) : R)) (soOddE M 0) (soOddB1Op M t) := by
  unfold soOddB0Op soOddB1Op
  split_ifs with h1 h2
  · exact soOddEm_step M (by omega) (by omega)
  · exact soOddEs_step M (by omega)
  · exact soOddEp_zero_eq_qComm M (by omega) (by omega)

lemma soOddB0Op_qComm_e0 {r : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (M : SoOddQMod r R s ι) (hr : 2 ≤ r) (t : Fin (2 * r - 3)) :
    qComm (((s⁻¹ ^ 4 : Rˣ) : R)) (soOddB0Op M t) (soOddE M 0) = 0 := by
  unfold soOddB0Op
  split_ifs with h1 h2
  · exact soOddEm_qComm_e0 M (by omega) (by omega)
  · exact soOddEs_qComm_e0 M hr
  · exact soOddEp_qComm_e0 M (by omega) (by omega)

lemma soOddB0Op_comm_f0 {r : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (M : SoOddQMod r R s ι) (hr : 2 ≤ r) (t : Fin (2 * r - 3)) :
    qComm (1 : R) (soOddB0Op M t) (soOddF M 0) = -(soOddB1Op M t * soOddKInv M 0) := by
  unfold soOddB0Op soOddB1Op
  split_ifs with h1 h2
  · exact soOddEm_comm_f_zero M (by omega) (by omega)
  · exact soOddEs_comm_f_zero M hr
  · exact soOddEp_comm_f_zero_ge2 M (by omega) (by omega)

lemma soOddB1Op_comm_f0 {r : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (M : SoOddQMod r R s ι) (hr : 2 ≤ r) (t : Fin (2 * r - 3)) :
    qComm (1 : R) (soOddB1Op M t) (soOddF M 0) = 0 := by
  have h := qComm_f_zero_of_comm M 0 1 (by omega)
  unfold soOddB1Op
  split_ifs with h1 h2
  · exact h.1 le_rfl (by omega) (by omega)
  · exact h.2.1 le_rfl (by omega)
  · exact h.2.2 le_rfl (by omega) (by omega)

lemma kInvOp_zero_mul_soOddB1Op {r : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (M : SoOddQMod r R s ι) (hr : 2 ≤ r) (t : Fin (2 * r - 3)) :
    soOddKInv M 0 * soOddB1Op M t = ((s ^ 4 : Rˣ) : R) • (soOddB1Op M t * soOddKInv M 0) := by
  rw [soOddKInv_of_lt M (by omega)]
  have hq : (((s ^ 2) ^ (-(-2 : ℤ)) : Rˣ) : R) = ((s ^ 4 : Rˣ) : R) := by
    congr 1; change (s ^ 2) ^ (2 : ℕ) = s ^ 4; rw [← pow_mul]
  unfold soOddB1Op
  split_ifs with h1 h2
  · have h := kInvOp_mul_of_shiftsWt (shiftsWt_soOddEm M (i := 1) (j := t.1 + 2)
      (by omega) (by omega)) ⟨0, by omega⟩
    have hk : soOddKExp r ⟨0, by omega⟩ (soOddRootM r 1 (t.1 + 2)) = -2 := by
      simp [soOddKExp_apply, soOddRootM_apply, show 0 + 1 < r by omega]
    rwa [hk, hq] at h
  · have h := kInvOp_mul_of_shiftsWt (shiftsWt_soOddEs M (i := 1) (by omega)) ⟨0, by omega⟩
    have hk : soOddKExp r ⟨0, by omega⟩ (soOddRootS r 1) = -2 := by
      simp [soOddKExp_apply, soOddRootS_apply, show 0 + 1 < r by omega]
    rwa [hk, hq] at h
  · have h := kInvOp_mul_of_shiftsWt
      (shiftsWt_soOddEp M (i := 1) (j := 2 * r - 2 - t.1) (by omega) (by omega)) ⟨0, by omega⟩
    have hk : soOddKExp r ⟨0, by omega⟩ (soOddRootP r 1 (2 * r - 2 - t.1)) = -2 := by
      simp [soOddKExp_apply, soOddRootP_apply, show 0 + 1 < r by omega,
        show ¬(0 = 2 * r - 2 - t.1) by omega, show ¬(1 = 2 * r - 2 - t.1) by omega]
    rwa [hk, hq] at h

lemma soOddB0Op_tail {r : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (M : SoOddQMod (r + 1) R s ι) (hr : 2 ≤ r) (t : Fin (2 * r - 3)) :
    soOddB0Op M.tail t = soOddB1Op M ⟨t.1 + 1, by omega⟩ := by
  unfold soOddB0Op soOddB1Op
  dsimp only
  split_ifs with h1 h2 h3 h4 h5
  · rw [soOddEm_tail]
  · omega
  · omega
  · omega
  · rw [soOddEs_tail]
  · omega
  · omega
  · omega
  · rw [soOddEp_tail]; congr 1; omega

private lemma comm_soOddB1Op_tail {r : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (M : SoOddQMod (r + 1) R s ι) (hr : 2 ≤ r) (X : Matrix ι ι R)
    (hX : ∀ t, 2 ≤ t → t < r + 1 → X * soOddE M t = soOddE M t * X) (a : Fin (2 * r - 3)) :
    X * soOddB1Op M.tail a = soOddB1Op M.tail a * X := by
  unfold soOddB1Op
  split_ifs with h1 h2
  · rw [soOddEm_tail]
    exact comm_soOddEm_of_comm_ge M X 2 hX le_rfl (by omega) (by omega)
  · rw [soOddEs_tail]
    exact comm_soOddEs_of_comm_ge M X 2 hX le_rfl (by omega)
  · rw [soOddEp_tail]
    exact comm_soOddEp_of_comm_ge M X 2 hX le_rfl (by omega) (by omega)

private lemma soOddEm_step_right {r : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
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

private lemma soOddEs_step_right {r : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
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

/-- For every non-complementary ordered pair $a < b$ in `Fin (2 * r - 3)`, the Block-0 operator
$X_b^{(0)}$ commutes with the Block-1 operator $X_a^{(1)}$. -/
theorem soOddB0Op_comm_soOddB1Op {r : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (M : SoOddQMod r R s ι) (hreg : SoOddQReg s) (hr : 2 ≤ r) :
    ∀ a b : Fin (2 * r - 3), a.1 < b.1 → a.1 + b.1 ≠ 2 * r - 4 →
      soOddB0Op M b * soOddB1Op M a = soOddB1Op M a * soOddB0Op M b := by
  induction r with
  | zero => omega
  | succ r ih =>
    intro a b hab hnc
    have hb0 := soOddBlock0E M hreg
    by_cases hr1 : r = 1
    · omega
    have hr2 : 2 ≤ r := by omega
    by_cases ha0 : a.1 = 0
    · have hB1a : soOddB1Op M a = soOddE M 1 := by
        simp only [soOddB1Op, ha0, show 0 < r + 1 - 2 by omega, ↓reduceIte, zero_add]
        exact soOddEm_succ M (i := 1) (by omega)
      rw [hB1a]
      apply (qComm_one_eq_zero_iff (R := R) _ _).mp
      unfold soOddB0Op
      split_ifs with h1 h2
      · exact hb0.em_e_far (b.1 + 2) 1 (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega)
      · exact hb0.es_e_lt 1 (by omega) (by omega)
      · exact hb0.ep_e_far (2 * (r + 1) - 2 - b.1) 1 (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega)
    · let a' : Fin (2 * r - 3) := ⟨a.1 - 1, by omega⟩
      have hB1a : soOddB1Op M a =
          qComm (((s⁻¹ ^ 4 : Rˣ) : R)) (soOddE M 1) (soOddB1Op M.tail a') := by
        have h1 : soOddB1Op M a = soOddB0Op M.tail a' := by
          have h := soOddB0Op_tail M hr2 a'
          have haeq : (⟨a'.1 + 1, by omega⟩ : Fin (2 * (r + 1) - 3)) = a :=
            Fin.ext (by simp [a']; omega)
          rw [haeq] at h; exact h.symm
        rw [h1, soOddB0Op_eq_qComm M.tail hr2 a', soOddE_tail]
      by_cases hblast : b.1 = 2 * r - 2
      · have hB0b : soOddB0Op M b = soOddEp M 0 2 := by
          unfold soOddB0Op
          have h1 : ¬b.1 < r + 1 - 2 := by omega
          have h2 : ¬b.1 = r + 1 - 2 := by omega
          simp only [h1, h2, ↓reduceIte, show 2 * (r + 1) - 2 - b.1 = 2 by omega]
        rw [hB1a, hB0b]
        have hpx : qComm (((s⁻¹ ^ 4 : Rˣ) : R)) (soOddEp M 0 2) (soOddE M 1) = soOddEp M 0 1 :=
          (soOddEp_step M (by omega) (by omega)).symm
        have hpxy : soOddEp M 0 1 * soOddB1Op M.tail a' = soOddB1Op M.tail a' * soOddEp M 0 1 :=
          comm_soOddB1Op_tail M hr2 (soOddEp M 0 1) (fun k hk2 hkr ↦
            (qComm_one_eq_zero_iff _ _).mp
              (hb0.ep_e_far 1 k (by omega) (by omega) (by omega) hkr (by omega) (by omega))) a'
        have hpy : qComm ((s ^ 4 : Rˣ) : R) (soOddEp M 0 2) (soOddB1Op M.tail a') = 0 := by
          have hep2_e2 : qComm ((s ^ 4 : Rˣ) : R) (soOddEp M 0 2) (soOddE M 2) = 0 := by
            by_cases hr2eq : r = 2
            · subst hr2eq; exact hb0.ep_e_last (by omega)
            · exact hb0.ep_e_self 2 (by omega) (by omega)
          have hep2_ek : ∀ k, 3 ≤ k → k < r + 1 →
              soOddEp M 0 2 * soOddE M k = soOddE M k * soOddEp M 0 2 := fun k hk3 hkr ↦
            (qComm_one_eq_zero_iff _ _).mp
              (hb0.ep_e_far 2 k (by omega) (by omega) (by omega) hkr (by omega) (by omega))
          have h_em2 : ∀ j, 3 ≤ j → j < r + 1 →
              qComm ((s ^ 4 : Rˣ) : R) (soOddEp M 0 2) (soOddEm M 2 j) = 0 := by
            intro j hj3 hjr
            induction j with
            | zero => omega
            | succ j ihj =>
              by_cases hj2 : j = 2
              · subst hj2; rw [soOddEm_succ M hjr]; exact hep2_e2
              · rw [soOddEm_step_right M (by omega) hjr]
                exact qComm_zero_of_comm_right _ _ (ihj (by omega) (by omega))
                  (hep2_ek j (by omega) (by omega))
          have h_es2 : qComm ((s ^ 4 : Rˣ) : R) (soOddEp M 0 2) (soOddEs M 2) = 0 := by
            by_cases hr2eq : r = 2
            · subst hr2eq; rw [soOddEs_last M (by omega)]; exact hep2_e2
            · rw [soOddEs_step_right M (by omega)]
              exact qComm_zero_of_comm_right _ _ (h_em2 r (by omega) (by omega))
                (hep2_ek r (by omega) (by omega))
          unfold soOddB1Op
          split_ifs with h1 h2
          · rw [soOddEm_tail]; exact h_em2 (a'.1 + 2 + 1) (by omega) (by omega)
          · rw [soOddEs_tail]; exact h_es2
          · rw [soOddEp_tail]
            obtain ⟨d, hd, hle⟩ : ∃ d, 2 * r - 2 - a'.1 + 1 = r - d ∧ d ≤ r - 3 :=
              ⟨r - (2 * r - 2 - a'.1 + 1), by omega, by omega⟩
            rw [hd]; clear hd
            induction d with
            | zero =>
              simp only [Nat.sub_zero]
              have hlast := soOddEp_last M (i := 1 + 1) (by omega)
              simp only [Nat.add_sub_cancel] at hlast
              rw [hlast]
              exact qComm_zero_of_comm_right _ _ h_es2 (hep2_ek r (by omega) (by omega))
            | succ d ihd =>
              rw [soOddEp_step M (i := 1 + 1) (by omega) (by omega),
                show r - (d + 1) + 1 = r - d by omega]
              exact qComm_zero_of_comm_right _ _ (ihd (by omega))
                (hep2_ek (r - (d + 1)) (by omega) (by omega))
        exact comm_qComm_of_qComm_comm (s ^ 4) hpy (by rw [← inv_pow, hpx]; exact hpxy)
      · let b' : Fin (2 * r - 3) := ⟨b.1 - 1, by omega⟩
        have hB0b_e1 : soOddB0Op M b * soOddE M 1 = soOddE M 1 * soOddB0Op M b := by
          apply (qComm_one_eq_zero_iff (R := R) _ _).mp
          unfold soOddB0Op
          split_ifs with h1 h2
          · exact hb0.em_e_far (b.1 + 2) 1 (by omega) (by omega) (by omega) (by omega)
              (by omega) (by omega)
          · exact hb0.es_e_lt 1 (by omega) (by omega)
          · exact hb0.ep_e_far (2 * (r + 1) - 2 - b.1) 1 (by omega) (by omega) (by omega)
              (by omega) (by omega) (by omega)
        have hB0b_eq : soOddB0Op M b =
            qComm (((s⁻¹ ^ 4 : Rˣ) : R)) (soOddE M 0) (soOddB0Op M.tail b') := by
          rw [soOddB0Op_eq_qComm M hr b, soOddB0Op_tail M hr2 b']
          congr 2; exact Fin.ext (by simp [b']; omega)
        have hB0b_Y : soOddB0Op M b * soOddB1Op M.tail a' =
            soOddB1Op M.tail a' * soOddB0Op M b := by
          rw [hB0b_eq]
          have h1 := comm_soOddB1Op_tail M hr2 (soOddE M 0)
            (fun t ht htr ↦ soOddE_comm_of_far M (by omega) htr (Or.inl (by omega))) a'
          have h2 := ih M.tail hr2 a' b' (by simp [a', b']; omega) (by simp [a', b']; omega)
          exact (comm_qComm_both _ h1.symm h2.symm).symm
        rw [hB1a]
        exact comm_qComm_both _ hB0b_e1 hB0b_Y

/-- For every non-complementary ordered pair $a < b$ in `Fin (2 * r - 3)`, the Block-0 operators
satisfy $[X_a^{(0)}, X_b^{(0)}]_{q^2} = 0$. -/
theorem soOddB0Op_qComm_soOddB0Op {r : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (M : SoOddQMod r R s ι) (hreg : SoOddQReg s) (hr : 2 ≤ r)
    (a b : Fin (2 * r - 3)) (hab : a.1 < b.1) (hnc : a.1 + b.1 ≠ 2 * r - 4) :
    qComm ((s ^ 4 : Rˣ) : R) (soOddB0Op M a) (soOddB0Op M b) = 0 := by
  rw [soOddB0Op_eq_qComm M hr a]
  have h1 := soOddB0Op_qComm_e0 M hr b
  have h2 := soOddB0Op_comm_soOddB1Op M hreg hr a b hab hnc
  rw [inv_pow] at h1 ⊢
  exact qComm_zero_of_qComm_comm (s ^ 4) h1 h2

/-- Key telescoping prerequisite: $[E_m(0, j), E_p(0, j + 1)]_{q^2} = 0$ for $1 \le j \le r - 2$. -/
lemma soOddEm_qComm_soOddEp_next {r : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (M : SoOddQMod r R s ι) (hreg : SoOddQReg s) {j : ℕ} (hj1 : 1 ≤ j) (hjr : j + 1 < r) :
    qComm ((s ^ 4 : Rˣ) : R) (soOddEm M 0 j) (soOddEp M 0 (j + 1)) = 0 := by
  by_cases hj : j = 1
  · subst hj
    rw [soOddEm_succ M (by omega)]
    have h0 := soOddEp_qComm_e0 M (j := 2) (by omega) hjr
    have h1 := qComm_eq_zero_swap (s ^ 4)⁻¹ (by rw [← inv_pow]; exact h0)
    rwa [inv_inv] at h1
  · let a : Fin (2 * r - 3) := ⟨j - 2, by omega⟩
    let b : Fin (2 * r - 3) := ⟨2 * r - 2 - (j + 1), by omega⟩
    have h := soOddB0Op_qComm_soOddB0Op M hreg (by omega) a b (by simp [a, b]; omega)
      (by simp [a, b]; omega)
    have ha : soOddB0Op M a = soOddEm M 0 j := by
      unfold soOddB0Op
      simp only [show a.1 < r - 2 by simp [a]; omega, ↓reduceIte,
        show a.1 + 2 = j by simp [a]; omega]
    have hb : soOddB0Op M b = soOddEp M 0 (j + 1) := by
      unfold soOddB0Op
      simp only [show ¬b.1 < r - 2 by simp [b]; omega, show ¬b.1 = r - 2 by simp [b]; omega,
        ↓reduceIte, show 2 * r - 2 - b.1 = j + 1 by simp [b]; omega]
    rwa [ha, hb] at h

/-- Base telescoping recurrence: $[E_m(0, r - 1), E_p(0, r - 1)]_1 = (q^2 - 1) E_s(0)^2$. -/
theorem soOdd_telescope_base {r : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (M : SoOddQMod r R s ι) (hreg : SoOddQReg s) (hr : 2 ≤ r) :
    qComm (1 : R) (soOddEm M 0 (r - 1)) (soOddEp M 0 (r - 1)) =
      (((s ^ 4 : Rˣ) : R) - 1) • (soOddEs M 0 * soOddEs M 0) := by
  have has : qComm ((s ^ 4 : Rˣ) : R) (soOddEm M 0 (r - 1)) (soOddEs M 0) = 0 := by
    by_cases hr2 : r = 2
    · subst hr2
      rw [soOddEm_succ M (by omega)]
      have h0 := soOddEs_qComm_e0 M (by omega)
      have h1 := qComm_eq_zero_swap (s ^ 4)⁻¹ (by rw [← inv_pow]; exact h0)
      rwa [inv_inv] at h1
    · let a : Fin (2 * r - 3) := ⟨r - 3, by omega⟩
      let b : Fin (2 * r - 3) := ⟨r - 2, by omega⟩
      have h := soOddB0Op_qComm_soOddB0Op M hreg hr a b (by simp [a, b]; omega)
        (by simp [a, b]; omega)
      have ha : soOddB0Op M a = soOddEm M 0 (r - 1) := by
        unfold soOddB0Op
        simp only [show a.1 < r - 2 by simp [a]; omega, ↓reduceIte,
          show a.1 + 2 = r - 1 by simp [a]; omega]
      have hb : soOddB0Op M b = soOddEs M 0 := by
        simp [soOddB0Op, b]
      rwa [ha, hb] at h
  rw [soOddEp_last M (by omega)]
  rw [← soOddEm_qComm_e_last M hr] at has ⊢
  rw [inv_pow] at has ⊢
  exact telescoping_base (s ^ 4) has

/-- Inductive telescoping step ($1 \le j \le r - 2$):
$[E_m(0, j), E_p(0, j)]_1 = q^2 E_p(0, j+1) E_m(0, j+1) - q^{-2} E_m(0, j+1) E_p(0, j+1)$. -/
theorem soOdd_telescope_step {r : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (M : SoOddQMod r R s ι) (hreg : SoOddQReg s) {j : ℕ} (hj1 : 1 ≤ j) (hjr : j + 1 < r) :
    qComm (1 : R) (soOddEm M 0 j) (soOddEp M 0 j) =
      ((s ^ 4 : Rˣ) : R) • (soOddEp M 0 (j + 1) * soOddEm M 0 (j + 1)) -
        ((s⁻¹ ^ 4 : Rˣ) : R) • (soOddEm M 0 (j + 1) * soOddEp M 0 (j + 1)) := by
  have haq := soOddEm_qComm_soOddEp_next M hreg hj1 hjr
  rw [soOddEp_step M (by omega) hjr, ← soOddEm_qComm_e M hj1 hjr, inv_pow]
  exact telescoping_step (s ^ 4) haq

end Block0Commutators

end CategoryTheory
