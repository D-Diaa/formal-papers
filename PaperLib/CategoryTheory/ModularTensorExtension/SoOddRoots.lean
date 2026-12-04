/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.CategoryTheory.ModularTensorExtension.SoOddDuality

/-!
# Type-$B_r$ Quantum Root Vectors, $q$-Commutator Algebra, and Tail Restriction

This file provides associative $q$-commutator identities (including the type-$B_r$ Serre and
telescoping lemmas), the tail restriction `SoOddQMod.tail` ($B_{r+1} \to B_r$), and the total
positive root vector operators `soOddEm`, `soOddEs`, `soOddEp` together with their weight-shift
and Cartan commutation formulas.
-/

@[expose] public section

namespace CategoryTheory

/-! ### 1. Associative $q$-Commutator Algebra and Regularity Hypothesis -/

section QCommAlgebra

variable {R : Type*} [CommRing R] {A : Type*} [Ring A] [Algebra R A]

/-- Skew commutator $[a, b]_u = a b - u \cdot b a$ in an $R$-algebra. -/
def qComm (u : R) (a b : A) : A :=
  a * b - u • (b * a)

lemma qComm_def (u : R) (a b : A) : qComm u a b = a * b - u • (b * a) := rfl

@[simp] lemma qComm_zero_left (u : R) (b : A) : qComm u (0 : A) b = 0 := by
  simp [qComm]

@[simp] lemma qComm_zero_right (u : R) (a : A) : qComm u a (0 : A) = 0 := by
  simp [qComm]

lemma qComm_eq_zero_iff (u : R) (a b : A) : qComm u a b = 0 ↔ a * b = u • (b * a) :=
  sub_eq_zero

lemma qComm_one_eq_zero_iff (a b : A) : qComm (1 : R) a b = 0 ↔ a * b = b * a := by
  simp [qComm, sub_eq_zero]

lemma qComm_swap_unit (u : Rˣ) (a b : A) :
    qComm (u : R) a b = -((u : R) • qComm ((u⁻¹ : Rˣ) : R) b a) := by
  have hu : (u : R) * ((u⁻¹ : Rˣ) : R) = 1 := by exact_mod_cast u.mul_inv
  simp only [qComm, smul_sub, smul_smul, hu, one_smul, neg_sub]

lemma qComm_eq_zero_swap (u : Rˣ) {a b : A} (h : qComm (u : R) a b = 0) :
    qComm ((u⁻¹ : Rˣ) : R) b a = 0 := by
  have h1 := qComm_swap_unit u⁻¹ b a
  rw [inv_inv, h, smul_zero, neg_zero] at h1
  exact h1

lemma comm_qComm_both (u : R) {x a b : A} (ha : x * a = a * x) (hb : x * b = b * x) :
    x * qComm u a b = qComm u a b * x := by
  simp only [qComm, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc]
  rw [← mul_assoc x a b, ha, mul_assoc a x b, hb, ← mul_assoc a b x,
    ← mul_assoc x b a, hb, mul_assoc b x a, ha, ← mul_assoc b a x]

lemma qComm_comm_right (u v : R) {a b c : A} (hac : a * c = c * a) :
    qComm u a (qComm v b c) = qComm v (qComm u a b) c := by
  simp only [qComm, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, smul_sub, smul_smul]
  have h1 : a * (c * b) = c * (a * b) := by rw [← mul_assoc, hac, mul_assoc]
  have h2 : b * c * a = b * (a * c) := by rw [mul_assoc, ← hac]
  have h3 : c * b * a = c * (b * a) := mul_assoc c b a
  rw [h1, h2, h3, ← mul_assoc b a c, ← mul_assoc a b c, mul_comm u v]
  abel

lemma qComm_zero_of_comm_right (u v : R) {a b c : A} (hab : qComm u a b = 0)
    (hac : a * c = c * a) : qComm u a (qComm v b c) = 0 := by
  rw [qComm_comm_right u v hac, hab]
  simp [qComm]

lemma qComm_zero_of_comm_left (u v : R) {a b c : A} (hbc : qComm u b c = 0)
    (hac : a * c = c * a) : qComm u (qComm v a b) c = 0 := by
  rw [← qComm_comm_right v u hac, hbc]
  simp [qComm]

/-- If $b e = u^{-1} e b$ and $b a = a b$, then $[[e, a]_{u^{-1}}, b]_u = 0$. -/
lemma qComm_zero_of_qComm_comm (u : Rˣ) {e a b : A}
    (hbe : qComm ((u⁻¹ : Rˣ) : R) b e = 0) (hba : b * a = a * b) :
    qComm (u : R) (qComm ((u⁻¹ : Rˣ) : R) e a) b = 0 := by
  have h1 : e * b = (u : R) • (b * e) := by
    have h := (qComm_eq_zero_iff _ _ _).mp (qComm_eq_zero_swap u⁻¹ hbe)
    simpa [inv_inv] using h
  have hu : ((u⁻¹ : Rˣ) : R) * (u : R) = 1 := by exact_mod_cast u.inv_mul
  rw [qComm_eq_zero_iff]
  calc (e * a - ((u⁻¹ : Rˣ) : R) • (a * e)) * b
      = e * (a * b) - ((u⁻¹ : Rˣ) : R) • (a * (e * b)) := by
        simp only [sub_mul, smul_mul_assoc, mul_assoc]
    _ = e * (b * a) - ((u⁻¹ : Rˣ) : R) • (a * ((u : R) • (b * e))) := by rw [← hba, h1]
    _ = (e * b) * a - a * (b * e) := by
        rw [mul_assoc, mul_smul_comm, smul_smul, hu, one_smul]
    _ = ((u : R) • (b * e)) * a - (a * b) * e := by rw [h1, mul_assoc]
    _ = (u : R) • (b * (e * a - ((u⁻¹ : Rˣ) : R) • (a * e))) := by
        rw [← hba, smul_mul_assoc, mul_sub, mul_smul_comm, smul_sub, smul_smul,
          mul_comm (u : R), hu, one_smul, mul_assoc, mul_assoc]

/-- If $p y = u y p$ and $[p, x]_{u^{-1}}$ commutes with $y$, then $p$ commutes with
$[x, y]_{u^{-1}}$. -/
lemma comm_qComm_of_qComm_comm (u : Rˣ) {p x y : A}
    (hpy : qComm (u : R) p y = 0)
    (hpxy : qComm ((u⁻¹ : Rˣ) : R) p x * y = y * qComm ((u⁻¹ : Rˣ) : R) p x) :
    p * qComm ((u⁻¹ : Rˣ) : R) x y = qComm ((u⁻¹ : Rˣ) : R) x y * p := by
  have hyp' : y * p = ((u⁻¹ : Rˣ) : R) • (p * y) :=
    (qComm_eq_zero_iff _ _ _).mp (qComm_eq_zero_swap u hpy)
  have hdiff : qComm ((u⁻¹ : Rˣ) : R) p x * y - y * qComm ((u⁻¹ : Rˣ) : R) p x = 0 :=
    sub_eq_zero.mpr hpxy
  apply sub_eq_zero.mp
  calc p * qComm ((u⁻¹ : Rˣ) : R) x y - qComm ((u⁻¹ : Rˣ) : R) x y * p
      = p * (x * y) - ((u⁻¹ : Rˣ) : R) • (p * y * x) -
          (x * (y * p) - ((u⁻¹ : Rˣ) : R) • (y * (x * p))) := by
        simp only [qComm, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, mul_assoc]
    _ = p * (x * y) - y * p * x -
          (((u⁻¹ : Rˣ) : R) • (x * (p * y)) - ((u⁻¹ : Rˣ) : R) • (y * (x * p))) := by
        rw [hyp', smul_mul_assoc, mul_smul_comm]
    _ = (p * x - ((u⁻¹ : Rˣ) : R) • (x * p)) * y -
          y * (p * x - ((u⁻¹ : Rˣ) : R) • (x * p)) := by
        simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, mul_assoc]
        abel
    _ = 0 := hdiff

lemma qComm_deriv (u : R) (a b f : A) :
    qComm (1 : R) (qComm u a b) f =
      qComm u (qComm (1 : R) a f) b + qComm u a (qComm (1 : R) b f) := by
  simp only [qComm, one_smul, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, smul_sub,
    mul_assoc]
  abel

lemma qComm_serre1_left (u : Rˣ) {a b : A}
    (h : a * a * b - ((u : R) + ((u⁻¹ : Rˣ) : R)) • (a * b * a) + b * a * a = 0) :
    qComm (u : R) a (qComm ((u⁻¹ : Rˣ) : R) a b) = 0 := by
  have hu : (u : R) * ((u⁻¹ : Rˣ) : R) = 1 := by exact_mod_cast u.mul_inv
  calc qComm (u : R) a (qComm ((u⁻¹ : Rˣ) : R) a b)
      = a * a * b - ((u : R) + ((u⁻¹ : Rˣ) : R)) • (a * b * a) + b * a * a := by
        simp only [qComm, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, smul_sub, smul_smul,
          add_smul, hu, one_smul, mul_assoc]
        abel
    _ = 0 := h

lemma qComm_serre1_right (u : Rˣ) {a b : A}
    (h : a * a * b - ((u : R) + ((u⁻¹ : Rˣ) : R)) • (a * b * a) + b * a * a = 0) :
    qComm (u : R) (qComm ((u⁻¹ : Rˣ) : R) b a) a = 0 := by
  have hu : (u : R) * ((u⁻¹ : Rˣ) : R) = 1 := by exact_mod_cast u.mul_inv
  calc qComm (u : R) (qComm ((u⁻¹ : Rˣ) : R) b a) a
      = a * a * b - ((u : R) + ((u⁻¹ : Rˣ) : R)) • (a * b * a) + b * a * a := by
        simp only [qComm, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, smul_sub, smul_smul,
          add_smul, hu, one_smul, mul_assoc]
        abel
    _ = 0 := h

lemma qComm_serre2 (u : Rˣ) {a b : A}
    (h : a * a * a * b - ((u : R) + 1 + ((u⁻¹ : Rˣ) : R)) • (a * a * b * a) +
        ((u : R) + 1 + ((u⁻¹ : Rˣ) : R)) • (a * b * a * a) - b * a * a * a = 0) :
    qComm (u : R) (qComm (1 : R) (qComm ((u⁻¹ : Rˣ) : R) b a) a) a = 0 := by
  have hu : (u : R) * ((u⁻¹ : Rˣ) : R) = 1 := by exact_mod_cast u.mul_inv
  have h1 : qComm (u : R) (qComm (1 : R) (qComm ((u⁻¹ : Rˣ) : R) b a) a) a =
      -(a * a * a * b - ((u : R) + 1 + ((u⁻¹ : Rˣ) : R)) • (a * a * b * a) +
        ((u : R) + 1 + ((u⁻¹ : Rˣ) : R)) • (a * b * a * a) - b * a * a * a) := by
    simp only [qComm, one_smul, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, smul_sub,
      smul_smul, add_smul, one_mul, hu, mul_assoc]
    abel
  rw [h1, h, neg_zero]

/-- Regularity hypothesis on the two type-$B_r$ quantum Serre coefficients $[2]_{q^2}$ and
$[3]_{q^2}$. -/
structure SoOddQReg (s : Rˣ) : Prop where
  reg2 : ∀ a : R, (((s ^ 4 : Rˣ) : R) + ((s⁻¹ ^ 4 : Rˣ) : R)) * a = 0 → a = 0
  reg3 : ∀ a : R, (((s ^ 4 : Rˣ) : R) + 1 + ((s⁻¹ ^ 4 : Rˣ) : R)) * a = 0 → a = 0

lemma SoOddQReg.matrix_cancel2 {s : Rˣ} (hreg : SoOddQReg s) {ι : Type}
    {M : Matrix ι ι R}
    (h : (((s ^ 4 : Rˣ) : R) + ((s⁻¹ ^ 4 : Rˣ) : R)) • M = 0) : M = 0 := by
  ext y x
  exact hreg.reg2 (M y x) (by simpa using congrArg (fun X : Matrix ι ι R ↦ X y x) h)

lemma SoOddQReg.matrix_cancel3 {s : Rˣ} (hreg : SoOddQReg s) {ι : Type}
    {M : Matrix ι ι R}
    (h : (((s ^ 4 : Rˣ) : R) + 1 + ((s⁻¹ ^ 4 : Rˣ) : R)) • M = 0) : M = 0 := by
  ext y x
  exact hreg.reg3 (M y x) (by simpa using congrArg (fun X : Matrix ι ι R ↦ X y x) h)

/-- Key 3-generator Serre cancellation: if $a c = c a$ and $b$ satisfies the two long-root
$q$-Serre relations with $a$ and $c$, then $(u + u^{-1}) [[[a, b]_{u^{-1}}, c]_{u^{-1}}, b]_1 = 0$.
-/
lemma serre1_comm_middle_mul (u : Rˣ) {a b c : A}
    (hac : a * c = c * a)
    (hba : qComm (u : R) (qComm ((u⁻¹ : Rˣ) : R) a b) b = 0)
    (hbc : qComm (u : R) b (qComm ((u⁻¹ : Rˣ) : R) b c) = 0) :
    ((u : R) + ((u⁻¹ : Rˣ) : R)) •
      qComm (1 : R) (qComm ((u⁻¹ : Rˣ) : R) (qComm ((u⁻¹ : Rˣ) : R) a b) c) b = 0 := by
  set uR : R := (u : R)
  set uiR : R := ((u⁻¹ : Rˣ) : R)
  have hu : uR * uiR = 1 := by exact_mod_cast u.mul_inv
  have hui : uiR * uR = 1 := by exact_mod_cast u.inv_mul
  have hab_serre : b * b * a + a * b * b = (uR + uiR) • (b * a * b) := by
    have h0 : a * b * b - (uR + uiR) • (b * a * b) + b * b * a = 0 := by
      have h' : qComm uR (qComm uiR a b) b =
          a * b * b - (uR + uiR) • (b * a * b) + b * b * a := by
        simp only [qComm, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, smul_sub, smul_smul,
          add_smul, hu, one_smul, mul_assoc]
        abel
      rw [← h']; exact hba
    exact eq_of_sub_eq_zero (by rw [← h0]; abel)
  have hbc_serre : b * b * c + c * b * b = (uR + uiR) • (b * c * b) := by
    have h0 : b * b * c - (uR + uiR) • (b * c * b) + c * b * b = 0 := by
      have h' : qComm uR b (qComm uiR b c) =
          b * b * c - (uR + uiR) • (b * c * b) + c * b * b := by
        simp only [qComm, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, smul_sub, smul_smul,
          add_smul, hu, one_smul, mul_assoc]
        abel
      rw [← h']; exact hbc
    exact eq_of_sub_eq_zero (by rw [← h0]; abel)
  set m := qComm uiR a b
  set n := qComm uiR b c
  have hmb : uiR • (m * b) = b * m := by
    have h := (qComm_eq_zero_iff _ _ _).mp hba
    calc uiR • (m * b) = uiR • (uR • (b * m)) := by rw [h]
      _ = b * m := by rw [smul_smul, hui, one_smul]
  have hbn : uiR • (b * n) = n * b := by
    have h := (qComm_eq_zero_iff _ _ _).mp hbc
    calc uiR • (b * n) = uiR • (uR • (n * b)) := by rw [h]
      _ = n * b := by rw [smul_smul, hui, one_smul]
  have hmn : qComm uiR m c = qComm uiR a n := (qComm_comm_right uiR uiR hac).symm
  have hstep1 : qComm (1 : R) (qComm uiR m c) b =
      a * (b * c * b) - (b * a * b) * c + (b * c * b) * a - c * (b * a * b) := by
    have hL : qComm uiR m c * b = m * c * b - c * (b * m) := by
      simp only [qComm, sub_mul, smul_mul_assoc]
      rw [mul_assoc c m b, ← mul_smul_comm, hmb]
    have hR : b * qComm uiR m c = b * a * n - n * b * a := by
      rw [hmn]
      simp only [qComm, mul_sub, mul_smul_comm]
      rw [← mul_assoc b a n, ← mul_assoc b n a, ← smul_mul_assoc, hbn]
    rw [qComm_def, one_smul, hL, hR]
    simp only [m, n, qComm, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, mul_assoc]
    abel
  have ht1 : (uR + uiR) • (a * (b * c * b)) = a * (b * b * c + c * b * b) := by
    rw [← mul_smul_comm, ← hbc_serre]
  have ht2 : (uR + uiR) • (b * a * b * c) = (b * b * a + a * b * b) * c := by
    rw [← smul_mul_assoc, ← hab_serre]
  have ht3 : (uR + uiR) • (b * c * b * a) = (b * b * c + c * b * b) * a := by
    rw [← smul_mul_assoc, ← hbc_serre]
  have ht4 : (uR + uiR) • (c * (b * a * b)) = c * (b * b * a + a * b * b) := by
    rw [← mul_smul_comm, ← hab_serre]
  rw [hstep1, smul_sub, smul_add, smul_sub, ht1, ht2, ht3, ht4]
  simp only [mul_add, add_mul, mul_assoc]
  have h1 : a * (c * (b * b)) = c * (a * (b * b)) := by rw [← mul_assoc, hac, mul_assoc]
  have h2 : b * (b * (c * a)) = b * (b * (a * c)) := by rw [hac]
  rw [h1, h2]
  abel

/-- Exact polynomial identity for the rank-3 boundary relation
$(q^2 + 1 + q^{-2}) [E_p(0, 1), E_2]_1 = 0$ in terms of $M = E_m(0, 2)$, $C = E_1$, $B = E_2$. -/
lemma serre2_ep01_comm_mul (u : Rˣ) {m b c : A}
    (hr1 : m * c - (u : R) • (c * m) = 0)
    (hr2 : qComm (1 : R) (qComm ((u⁻¹ : Rˣ) : R) m b) c = 0)
    (hr3 : b * b * b * m - ((u : R) + 1 + ((u⁻¹ : Rˣ) : R)) • (b * b * m * b) +
        ((u : R) + 1 + ((u⁻¹ : Rˣ) : R)) • (b * m * b * b) - m * b * b * b = 0)
    (hr4 : b * b * b * c - ((u : R) + 1 + ((u⁻¹ : Rˣ) : R)) • (b * b * c * b) +
        ((u : R) + 1 + ((u⁻¹ : Rˣ) : R)) • (b * c * b * b) - c * b * b * b = 0) :
    ((u : R) + 1 + ((u⁻¹ : Rˣ) : R)) •
      qComm (1 : R) (qComm ((u⁻¹ : Rˣ) : R)
        (qComm (1 : R) (qComm ((u⁻¹ : Rˣ) : R) m b) b) c) b = 0 := by
  set uR : R := (u : R)
  set ui : R := ((u⁻¹ : Rˣ) : R)
  set c3 : R := uR + 1 + ui
  have hu : uR * ui = 1 := by exact_mod_cast u.mul_inv
  have hui : ui * uR = 1 := by exact_mod_cast u.inv_mul
  set r1 : A := m * c - uR • (c * m)
  set r2 : A := qComm (1 : R) (qComm ui m b) c
  set r3 : A := b * b * b * m - c3 • (b * b * m * b) + c3 • (b * m * b * b) - m * b * b * b
  set r4 : A := b * b * b * c - c3 • (b * b * c * b) + c3 • (b * c * b * b) - c * b * b * b
  have hcomb :
      -(r1 * b * b * b) + (1 + ui + ui ^ 2) • (b * r1 * b * b) -
      (ui + ui ^ 2 + ui ^ 3) • (b * b * r1 * b) + (ui ^ 3) • (b * b * b * r1) +
      c3 • (r2 * b * b) - (uR + 2 + 2 * ui + ui ^ 2) • (b * r2 * b) +
      (1 + ui + ui ^ 2) • (b * b * r2) - r3 * c + (ui ^ 2) • (c * r3) +
      (ui ^ 2) • (r4 * m) - m * r4 = 0 := by
    have h1 : r1 = 0 := hr1
    have h2 : r2 = 0 := hr2
    have h3 : r3 = 0 := hr3
    have h4 : r4 = 0 := hr4
    simp [h1, h2, h3, h4]
  have hid :
      c3 • qComm (1 : R) (qComm ui (qComm (1 : R) (qComm ui m b) b) c) b =
      -(r1 * b * b * b) + (1 + ui + ui ^ 2) • (b * r1 * b * b) -
      (ui + ui ^ 2 + ui ^ 3) • (b * b * r1 * b) + (ui ^ 3) • (b * b * b * r1) +
      c3 • (r2 * b * b) - (uR + 2 + 2 * ui + ui ^ 2) • (b * r2 * b) +
      (1 + ui + ui ^ 2) • (b * b * r2) - r3 * c + (ui ^ 2) • (c * r3) +
      (ui ^ 2) • (r4 * m) - m * r4 := by
    have h1 : (1 + ui + ui ^ 2) * uR = uR + 1 + ui := by
      calc (1 + ui + ui ^ 2) * uR = uR + ui * uR + ui * (ui * uR) := by ring
        _ = uR + 1 + ui := by rw [hui]; ring
    have h2 : (ui + ui ^ 2 + ui ^ 3) * uR = 1 + ui + ui ^ 2 := by
      calc (ui + ui ^ 2 + ui ^ 3) * uR = ui * uR + ui * (ui * uR) + ui ^ 2 * (ui * uR) := by ring
        _ = 1 + ui + ui ^ 2 := by rw [hui]; ring
    have h3 : ui ^ 3 * uR = ui ^ 2 := by
      calc ui ^ 3 * uR = ui ^ 2 * (ui * uR) := by ring
        _ = ui ^ 2 := by rw [hui, mul_one]
    have h4 : c3 * ui = 1 + ui + ui ^ 2 := by
      calc c3 * ui = uR * ui + ui + ui ^ 2 := by simp only [c3]; ring
        _ = 1 + ui + ui ^ 2 := by rw [hu]
    have h5 : (uR + 2 + 2 * ui + ui ^ 2) * ui = 1 + 2 * ui + 2 * ui ^ 2 + ui ^ 3 := by
      calc (uR + 2 + 2 * ui + ui ^ 2) * ui = uR * ui + 2 * ui + 2 * ui ^ 2 + ui ^ 3 := by ring
        _ = 1 + 2 * ui + 2 * ui ^ 2 + ui ^ 3 := by rw [hu]
    have h6 : ui ^ 2 * c3 = ui + ui ^ 2 + ui ^ 3 := by
      calc ui ^ 2 * c3 = ui * (ui * uR) + ui ^ 2 + ui ^ 3 := by simp only [c3]; ring
        _ = ui + ui ^ 2 + ui ^ 3 := by rw [hui]; ring
    have h8 : c3 * (ui * ui) = ui + ui ^ 2 + ui ^ 3 := by rw [← sq, mul_comm, h6]
    simp only [r1, r2, r3, r4, qComm, one_smul, one_mul, mul_sub, sub_mul, mul_add, add_mul,
      mul_smul_comm, smul_mul_assoc, smul_sub, smul_add, smul_smul, mul_assoc,
      h1, h2, h3, h4, h5, h6, h8]
    simp only [c3]
    module
  rw [hid, hcomb]

/-- Base telescoping identity: if $a s = u s a$, $s = [a, b]_{u^{-1}}$, $p = [s, b]_1$, then
$[a, p]_1 = (u - 1) s^2$. -/
lemma telescoping_base (u : Rˣ) {a b : A}
    (has : qComm (u : R) a (qComm ((u⁻¹ : Rˣ) : R) a b) = 0) :
    qComm (1 : R) a (qComm (1 : R) (qComm ((u⁻¹ : Rˣ) : R) a b) b) =
      ((u : R) - 1) • (qComm ((u⁻¹ : Rˣ) : R) a b * qComm ((u⁻¹ : Rˣ) : R) a b) := by
  set uR : R := (u : R)
  set ui : R := ((u⁻¹ : Rˣ) : R)
  set s := qComm ui a b
  have hu : ui * uR = 1 := by exact_mod_cast u.inv_mul
  have hab : a * b = s + ui • (b * a) := eq_add_of_sub_eq rfl
  have has' : a * s = uR • (s * a) := (qComm_eq_zero_iff _ _ _).mp has
  have h1 : a * (s * b) = uR • (s * s) + s * b * a := by
    calc a * (s * b) = (a * s) * b := by rw [mul_assoc]
      _ = uR • (s * (a * b)) := by rw [has', smul_mul_assoc, mul_assoc]
      _ = uR • (s * (s + ui • (b * a))) := by rw [hab]
      _ = uR • (s * s) + (uR * ui) • (s * (b * a)) := by
          rw [mul_add, mul_smul_comm, smul_add, smul_smul]
      _ = uR • (s * s) + s * b * a := by
          rw [mul_comm uR ui, hu, one_smul, mul_assoc]
  have h2 : a * (b * s) = s * s + b * s * a := by
    calc a * (b * s) = (a * b) * s := by rw [mul_assoc]
      _ = (s + ui • (b * a)) * s := by rw [hab]
      _ = s * s + ui • (b * (a * s)) := by rw [add_mul, smul_mul_assoc, mul_assoc]
      _ = s * s + (ui * uR) • (b * (s * a)) := by
          rw [has', mul_smul_comm, smul_smul]
      _ = s * s + b * s * a := by rw [hu, one_smul, mul_assoc]
  simp only [qComm, one_smul, mul_sub, sub_mul, sub_smul, h1, h2, mul_assoc]
  abel

/-- Inductive telescoping step: if $a q = u q a$, $m = [a, b]_{u^{-1}}$, $p = [q, b]_{u^{-1}}$,
then $[a, p]_1 = u q m - u^{-1} m q$. -/
lemma telescoping_step (u : Rˣ) {a b q : A}
    (haq : qComm (u : R) a q = 0) :
    qComm (1 : R) a (qComm ((u⁻¹ : Rˣ) : R) q b) =
      (u : R) • (q * qComm ((u⁻¹ : Rˣ) : R) a b) -
        ((u⁻¹ : Rˣ) : R) • (qComm ((u⁻¹ : Rˣ) : R) a b * q) := by
  set uR : R := (u : R)
  set ui : R := ((u⁻¹ : Rˣ) : R)
  set m := qComm ui a b
  have hu : uR * ui = 1 := by exact_mod_cast u.mul_inv
  have hui : ui * uR = 1 := by exact_mod_cast u.inv_mul
  have hab : a * b = m + ui • (b * a) := eq_add_of_sub_eq rfl
  have haq' : a * q = uR • (q * a) := (qComm_eq_zero_iff _ _ _).mp haq
  have h1 : a * (q * b) = uR • (q * m) + q * b * a := by
    calc a * (q * b) = (a * q) * b := by rw [mul_assoc]
      _ = uR • (q * (a * b)) := by rw [haq', smul_mul_assoc, mul_assoc]
      _ = uR • (q * (m + ui • (b * a))) := by rw [hab]
      _ = uR • (q * m) + (uR * ui) • (q * (b * a)) := by
          rw [mul_add, mul_smul_comm, smul_add, smul_smul]
      _ = uR • (q * m) + q * b * a := by rw [hu, one_smul, mul_assoc]
  have h2 : ui • (a * (b * q)) = ui • (m * q) + ui • (b * (q * a)) := by
    calc ui • (a * (b * q)) = ui • ((a * b) * q) := by rw [mul_assoc]
      _ = ui • ((m + ui • (b * a)) * q) := by rw [hab]
      _ = ui • (m * q) + (ui * ui) • (b * (a * q)) := by
          rw [add_mul, smul_mul_assoc, smul_add, smul_smul, mul_assoc]
      _ = ui • (m * q) + (ui * (ui * uR)) • (b * (q * a)) := by
          rw [haq', mul_smul_comm, smul_smul, mul_assoc ui ui uR]
      _ = ui • (m * q) + ui • (b * (q * a)) := by rw [hui, mul_one]
  simp only [qComm, one_smul, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, h1, h2, mul_assoc]
  abel

end QCommAlgebra

/-! ### 2. Tail Restriction $U_q(B_{r+1}) \to U_q(B_r)$ -/

section TailRestriction

variable {r : ℕ} {R : Type*} [CommRing R] {s : Rˣ} {ι : Type} [Fintype ι] [DecidableEq ι]

lemma soOddSimpleRoot_succ (r : ℕ) (i j : Fin r) :
    soOddSimpleRoot (r + 1) i.succ j.succ = soOddSimpleRoot r i j := by
  simp only [soOddSimpleRoot_apply, Fin.val_succ, Nat.add_lt_add_iff_right,
    Nat.add_right_cancel_iff]

lemma soOddSimpleRoot_succ_zero (r : ℕ) (i : Fin r) :
    soOddSimpleRoot (r + 1) i.succ 0 = 0 := by
  simp only [soOddSimpleRoot_apply, Fin.val_succ, Fin.val_zero]
  have h1 : ¬0 = i.1 + 1 := Nat.succ_ne_zero _ |>.symm
  have h2 : ¬0 = i.1 + 1 + 1 := Nat.succ_ne_zero _ |>.symm
  simp only [h1, h2, ↓reduceIte, ite_self]

lemma soOddCoroot_succ (r : ℕ) (i : Fin r) (w : Fin (r + 1) → ℤ) :
    soOddCoroot (r + 1) i.succ w = soOddCoroot r i (fun a ↦ w a.succ) := by
  simp only [soOddCoroot_apply, Fin.val_succ, Nat.add_lt_add_iff_right]
  rfl

lemma soOddKExp_succ (r : ℕ) (i : Fin r) (w : Fin (r + 1) → ℤ) :
    soOddKExp (r + 1) i.succ w = soOddKExp r i (fun a ↦ w a.succ) := by
  simp only [soOddKExp_apply, Fin.val_succ, Nat.add_lt_add_iff_right]
  rfl

lemma soOddQi_succ (r : ℕ) (s : Rˣ) (i : Fin r) :
    soOddQi (r + 1) s i.succ = soOddQi r s i := by
  simp only [soOddQi_apply, Fin.val_succ, Nat.add_lt_add_iff_right]

/-- Restriction of a $U_q(B_{r+1})$-module to the $U_q(B_r)$ subalgebra generated by nodes
$1, \dots, r$. -/
def SoOddQMod.tail (M : SoOddQMod (r + 1) R s ι) : SoOddQMod r R s ι where
  wt x a := M.wt x a.succ
  wt_even x i h := M.wt_even x i.succ (Nat.add_lt_add_right h 1)
  eOp i := M.eOp i.succ
  fOp i := M.fOp i.succ
  eOp_wt i y x h := by
    funext a
    have hw := congrFun (M.eOp_wt i.succ y x h) a.succ
    simpa [Pi.add_apply, soOddSimpleRoot_succ] using hw
  fOp_wt i y x h := by
    funext a
    have hw := congrFun (M.fOp_wt i.succ y x h) a.succ
    simpa [Pi.add_apply, soOddSimpleRoot_succ] using hw
  comm_eq i j := by
    have h := M.comm_eq i.succ j.succ
    simp only [Fin.succ_inj] at h
    rw [h]
    split_ifs with hij
    · congr 1; funext x
      rw [soOddQi_succ, soOddCoroot_succ]
    · rfl
  e_serre0 i j h := M.e_serre0 i.succ j.succ (by simpa [Fin.val_succ] using h)
  f_serre0 i j h := M.f_serre0 i.succ j.succ (by simpa [Fin.val_succ] using h)
  e_serre1 i j hi h :=
    M.e_serre1 i.succ j.succ (Nat.add_lt_add_right hi 1) (by simpa [Fin.val_succ] using h)
  f_serre1 i j hi h :=
    M.f_serre1 i.succ j.succ (Nat.add_lt_add_right hi 1) (by simpa [Fin.val_succ] using h)
  e_serre2 i j hi hij :=
    M.e_serre2 i.succ j.succ (by simp [Fin.val_succ, hi]) (by simp [Fin.val_succ, hij])
  f_serre2 i j hi hij :=
    M.f_serre2 i.succ j.succ (by simp [Fin.val_succ, hi]) (by simp [Fin.val_succ, hij])

lemma SoOddQMod.kOp_tail (M : SoOddQMod (r + 1) R s ι) (i : Fin r) :
    M.tail.kOp i = M.kOp i.succ := by
  ext y x
  simp only [SoOddQMod.kOp_apply]
  split_ifs with h
  · rw [soOddKExp_succ]; rfl
  · rfl

lemma SoOddQMod.kInvOp_tail (M : SoOddQMod (r + 1) R s ι) (i : Fin r) :
    M.tail.kInvOp i = M.kInvOp i.succ := by
  ext y x
  simp only [SoOddQMod.kInvOp_apply]
  split_ifs with h
  · rw [soOddKExp_succ]; rfl
  · rfl

end TailRestriction

/-! ### 3. Total Type-$B_r$ Positive Root Vectors and Weight-Shift Commutation -/

section RootVectors

variable {r : ℕ} {R : Type*} [CommRing R] {s : Rˣ} {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Total Chevalley raising operator $E_k$ indexed by $k \in \mathbb{N}$ (zero if $k \ge r$). -/
def soOddE (M : SoOddQMod r R s ι) (k : ℕ) : Matrix ι ι R :=
  if h : k < r then M.eOp ⟨k, h⟩ else 0

/-- Total Chevalley lowering operator $F_k$ indexed by $k \in \mathbb{N}$ (zero if $k \ge r$). -/
def soOddF (M : SoOddQMod r R s ι) (k : ℕ) : Matrix ι ι R :=
  if h : k < r then M.fOp ⟨k, h⟩ else 0

/-- Total Cartan operator $K_k$ indexed by $k \in \mathbb{N}$ (zero if $k \ge r$). -/
def soOddK (M : SoOddQMod r R s ι) (k : ℕ) : Matrix ι ι R :=
  if h : k < r then M.kOp ⟨k, h⟩ else 0

/-- Total inverse Cartan operator $K_k^{-1}$ indexed by $k \in \mathbb{N}$ (zero if $k \ge r$). -/
def soOddKInv (M : SoOddQMod r R s ι) (k : ℕ) : Matrix ι ι R :=
  if h : k < r then M.kInvOp ⟨k, h⟩ else 0

lemma soOddE_of_lt (M : SoOddQMod r R s ι) {k : ℕ} (hk : k < r) :
    soOddE M k = M.eOp ⟨k, hk⟩ := by simp [soOddE, hk]

lemma soOddF_of_lt (M : SoOddQMod r R s ι) {k : ℕ} (hk : k < r) :
    soOddF M k = M.fOp ⟨k, hk⟩ := by simp [soOddF, hk]

lemma soOddK_of_lt (M : SoOddQMod r R s ι) {k : ℕ} (hk : k < r) :
    soOddK M k = M.kOp ⟨k, hk⟩ := by simp [soOddK, hk]

lemma soOddKInv_of_lt (M : SoOddQMod r R s ι) {k : ℕ} (hk : k < r) :
    soOddKInv M k = M.kInvOp ⟨k, hk⟩ := by simp [soOddKInv, hk]

lemma soOddE_tail (M : SoOddQMod (r + 1) R s ι) (k : ℕ) :
    soOddE M.tail k = soOddE M (k + 1) := by
  unfold soOddE
  by_cases hk : k < r
  · have hk1 : k + 1 < r + 1 := Nat.add_lt_add_right hk 1
    simp only [hk, hk1, ↓reduceDIte]; rfl
  · have hk1 : ¬(k + 1 < r + 1) := fun h ↦ hk (Nat.lt_of_add_lt_add_right h)
    simp only [hk, hk1, ↓reduceDIte]

lemma soOddE_baseChange {R' : Type*} [CommRing R'] (φ : R →+* R') (M : SoOddQMod r R s ι)
    (k : ℕ) : soOddE (M.baseChange φ) k = (soOddE M k).map φ := by
  unfold soOddE
  split_ifs with h
  · rfl
  · simp

/-- Auxiliary recursion for $E_m(i, i + d + 1)$ of root $\epsilon_i - \epsilon_{i+d+1}$. -/
def soOddEmAux (M : SoOddQMod r R s ι) (i : ℕ) : ℕ → Matrix ι ι R
  | 0 => soOddE M i
  | d + 1 => qComm (((s⁻¹ ^ 4 : Rˣ) : R)) (soOddE M i) (soOddEmAux M (i + 1) d)

/-- Total long positive root vector $E_m(i, j)$ (valid for $0 \le i < j < r$, zero otherwise). -/
def soOddEm (M : SoOddQMod r R s ι) (i j : ℕ) : Matrix ι ι R :=
  if i < j ∧ j < r then soOddEmAux M i (j - i - 1) else 0

/-- Auxiliary downward recursion for short root vector $E_s(r - 1 - d)$. -/
def soOddEsAux (M : SoOddQMod r R s ι) : ℕ → Matrix ι ι R
  | 0 => soOddE M (r - 1)
  | d + 1 => qComm (((s⁻¹ ^ 4 : Rˣ) : R)) (soOddE M (r - 2 - d)) (soOddEsAux M d)

/-- Total short positive root vector $E_s(i)$ (valid for $0 \le i < r$, zero otherwise). -/
def soOddEs (M : SoOddQMod r R s ι) (i : ℕ) : Matrix ι ι R :=
  if i < r then soOddEsAux M (r - 1 - i) else 0

/-- Auxiliary downward recursion for $E_p(i, r - 1 - d)$. -/
def soOddEpAux (M : SoOddQMod r R s ι) (i : ℕ) : ℕ → Matrix ι ι R
  | 0 => qComm (1 : R) (soOddEs M i) (soOddE M (r - 1))
  | d + 1 => qComm (((s⁻¹ ^ 4 : Rˣ) : R)) (soOddEpAux M i d) (soOddE M (r - 2 - d))

/-- Total long positive root vector $E_p(i, j)$ (valid for $0 \le i < j < r$, zero otherwise). -/
def soOddEp (M : SoOddQMod r R s ι) (i j : ℕ) : Matrix ι ι R :=
  if i < j ∧ j < r then soOddEpAux M i (r - 1 - j) else 0

lemma soOddEm_succ (M : SoOddQMod r R s ι) {i : ℕ} (hi : i + 1 < r) :
    soOddEm M i (i + 1) = soOddE M i := by
  unfold soOddEm
  have hcond : i < i + 1 ∧ i + 1 < r := ⟨Nat.lt_succ_self i, hi⟩
  have hd : i + 1 - i - 1 = 0 := by omega
  simp only [hcond, and_self, ↓reduceIte, hd, soOddEmAux]

lemma soOddEm_step (M : SoOddQMod r R s ι) {i j : ℕ} (hij : i + 1 < j) (hj : j < r) :
    soOddEm M i j = qComm (((s⁻¹ ^ 4 : Rˣ) : R)) (soOddE M i) (soOddEm M (i + 1) j) := by
  unfold soOddEm
  have hc1 : i < j ∧ j < r := ⟨by omega, hj⟩
  have hc2 : i + 1 < j ∧ j < r := ⟨hij, hj⟩
  have hd : j - i - 1 = (j - (i + 1) - 1) + 1 := by omega
  simp only [hc1, hc2, and_self, ↓reduceIte, hd, soOddEmAux]

lemma soOddEs_last (M : SoOddQMod r R s ι) (hr : 0 < r) :
    soOddEs M (r - 1) = soOddE M (r - 1) := by
  unfold soOddEs
  have hlt : r - 1 < r := by omega
  simp only [hlt, ↓reduceIte, Nat.sub_self, soOddEsAux]

lemma soOddEs_step (M : SoOddQMod r R s ι) {i : ℕ} (hi : i + 1 < r) :
    soOddEs M i = qComm (((s⁻¹ ^ 4 : Rˣ) : R)) (soOddE M i) (soOddEs M (i + 1)) := by
  unfold soOddEs
  have h1 : i < r := by omega
  have hd : r - 1 - i = (r - 1 - (i + 1)) + 1 := by omega
  have hidx : r - 2 - (r - 1 - (i + 1)) = i := by omega
  simp only [h1, hi, ↓reduceIte, hd, soOddEsAux, hidx]

lemma soOddEp_last (M : SoOddQMod r R s ι) {i : ℕ} (hi : i + 1 < r) :
    soOddEp M i (r - 1) = qComm (1 : R) (soOddEs M i) (soOddE M (r - 1)) := by
  unfold soOddEp
  have hc : i < r - 1 ∧ r - 1 < r := ⟨by omega, by omega⟩
  simp only [hc, and_self, ↓reduceIte, Nat.sub_self, soOddEpAux]

lemma soOddEp_step (M : SoOddQMod r R s ι) {i j : ℕ} (hij : i < j) (hj : j + 1 < r) :
    soOddEp M i j = qComm (((s⁻¹ ^ 4 : Rˣ) : R)) (soOddEp M i (j + 1)) (soOddE M j) := by
  unfold soOddEp
  have hc1 : i < j ∧ j < r := ⟨hij, by omega⟩
  have hc2 : i < j + 1 ∧ j + 1 < r := ⟨by omega, hj⟩
  have hd : r - 1 - j = (r - 1 - (j + 1)) + 1 := by omega
  have hidx : r - 2 - (r - 1 - (j + 1)) = j := by omega
  simp only [hc1, hc2, and_self, ↓reduceIte, hd, soOddEpAux, hidx]

lemma soOddEmAux_tail (M : SoOddQMod (r + 1) R s ι) (i d : ℕ) :
    soOddEmAux M.tail i d = soOddEmAux M (i + 1) d := by
  induction d generalizing i with
  | zero => exact soOddE_tail M i
  | succ d ih =>
    simp only [soOddEmAux, soOddE_tail, ih (i + 1)]

lemma soOddEm_tail (M : SoOddQMod (r + 1) R s ι) (i j : ℕ) :
    soOddEm M.tail i j = soOddEm M (i + 1) (j + 1) := by
  unfold soOddEm
  have hiff : (i < j ∧ j < r) ↔ (i + 1 < j + 1 ∧ j + 1 < r + 1) := by omega
  have hd : j + 1 - (i + 1) - 1 = j - i - 1 := by omega
  simp only [hiff, hd, soOddEmAux_tail]

lemma soOddEsAux_tail (M : SoOddQMod (r + 1) R s ι) (d : ℕ) (hd : d < r) :
    soOddEsAux M.tail d = soOddEsAux M d := by
  induction d with
  | zero =>
    simp only [soOddEsAux, soOddE_tail]
    congr 1; omega
  | succ d ih =>
    simp only [soOddEsAux, soOddE_tail, ih (by omega)]
    congr 2; omega

lemma soOddEs_tail (M : SoOddQMod (r + 1) R s ι) (i : ℕ) :
    soOddEs M.tail i = soOddEs M (i + 1) := by
  unfold soOddEs
  by_cases hi : i < r
  · have hi1 : i + 1 < r + 1 := by omega
    have hd : r + 1 - 1 - (i + 1) = r - 1 - i := by omega
    simp only [hi, hi1, ↓reduceIte, hd]
    exact soOddEsAux_tail M (r - 1 - i) (by omega)
  · have hi1 : ¬(i + 1 < r + 1) := by omega
    simp only [hi, hi1, ↓reduceIte]

lemma soOddEpAux_tail (M : SoOddQMod (r + 1) R s ι) (i d : ℕ) (hd : d < r) :
    soOddEpAux M.tail i d = soOddEpAux M (i + 1) d := by
  induction d with
  | zero =>
    simp only [soOddEpAux, soOddEs_tail, soOddE_tail]
    congr 2; omega
  | succ d ih =>
    simp only [soOddEpAux, ih (by omega), soOddE_tail]
    congr 2; omega

lemma soOddEp_tail (M : SoOddQMod (r + 1) R s ι) (i j : ℕ) :
    soOddEp M.tail i j = soOddEp M (i + 1) (j + 1) := by
  unfold soOddEp
  by_cases hc : i < j ∧ j < r
  · have hc1 : i + 1 < j + 1 ∧ j + 1 < r + 1 := by omega
    have hd : r + 1 - 1 - (j + 1) = r - 1 - j := by omega
    simp only [hc, hc1, and_self, ↓reduceIte, hd]
    exact soOddEpAux_tail M i (r - 1 - j) (by omega)
  · have hc1 : ¬(i + 1 < j + 1 ∧ j + 1 < r + 1) := by omega
    simp only [hc, hc1, ↓reduceIte]

lemma qComm_matrix_map {R' : Type*} [CommRing R'] (φ : R →+* R') (u : R)
    (A B : Matrix ι ι R) :
    (qComm u A B).map φ = qComm (φ u) (A.map φ) (B.map φ) := by
  ext y x
  simp only [qComm, Matrix.map_apply, Matrix.sub_apply, Matrix.mul_apply, Matrix.smul_apply,
    smul_eq_mul, map_sub, map_sum, map_mul]

private lemma inv_pow4_map {R' : Type*} [CommRing R'] (φ : R →+* R') (s : Rˣ) :
    φ (((s⁻¹ ^ 4 : Rˣ) : R)) = (((Units.map φ.toMonoidHom s)⁻¹ ^ 4 : R'ˣ) : R') := by
  rw [Units.val_pow_eq_pow_val, map_pow, Units.val_pow_eq_pow_val]; rfl

lemma soOddEm_baseChange {R' : Type*} [CommRing R'] (φ : R →+* R') (M : SoOddQMod r R s ι)
    (i j : ℕ) : soOddEm (M.baseChange φ) i j = (soOddEm M i j).map φ := by
  have haux : ∀ i d, soOddEmAux (M.baseChange φ) i d = (soOddEmAux M i d).map φ := by
    intro i d
    induction d generalizing i with
    | zero => exact soOddE_baseChange φ M i
    | succ d ih =>
      simp only [soOddEmAux, soOddE_baseChange, ih (i + 1), qComm_matrix_map, inv_pow4_map]
  unfold soOddEm
  split_ifs
  · exact haux i (j - i - 1)
  · simp

lemma soOddEs_baseChange {R' : Type*} [CommRing R'] (φ : R →+* R') (M : SoOddQMod r R s ι)
    (i : ℕ) : soOddEs (M.baseChange φ) i = (soOddEs M i).map φ := by
  have haux : ∀ d, soOddEsAux (M.baseChange φ) d = (soOddEsAux M d).map φ := by
    intro d
    induction d with
    | zero => exact soOddE_baseChange φ M (r - 1)
    | succ d ih =>
      simp only [soOddEsAux, soOddE_baseChange, ih, qComm_matrix_map, inv_pow4_map]
  unfold soOddEs
  split_ifs
  · exact haux (r - 1 - i)
  · simp

lemma soOddEp_baseChange {R' : Type*} [CommRing R'] (φ : R →+* R') (M : SoOddQMod r R s ι)
    (i j : ℕ) : soOddEp (M.baseChange φ) i j = (soOddEp M i j).map φ := by
  have haux : ∀ d, soOddEpAux (M.baseChange φ) i d = (soOddEpAux M i d).map φ := by
    intro d
    induction d with
    | zero =>
      simp only [soOddEpAux, soOddEs_baseChange, soOddE_baseChange, qComm_matrix_map, map_one]
    | succ d ih =>
      simp only [soOddEpAux, soOddE_baseChange, ih, qComm_matrix_map, inv_pow4_map]
  unfold soOddEp
  split_ifs
  · exact haux (r - 1 - j)
  · simp

/-! #### Weight Shifts, Cartan Commutations, and $H_k$ Identities -/

/-- Matrix $A$ shifts doubled weight by $w$ on $M$. -/
def ShiftsWt (M : SoOddQMod r R s ι) (w : Fin r → ℤ) (A : Matrix ι ι R) : Prop :=
  ∀ y x, A y x ≠ 0 → M.wt y = M.wt x + w

lemma shiftsWt_eOp (M : SoOddQMod r R s ι) (k : Fin r) :
    ShiftsWt M (soOddSimpleRoot r k) (M.eOp k) :=
  M.eOp_wt k

lemma shiftsWt_soOddE (M : SoOddQMod r R s ι) {k : ℕ} (hk : k < r) :
    ShiftsWt M (soOddSimpleRoot r ⟨k, hk⟩) (soOddE M k) := by
  rw [soOddE_of_lt M hk]; exact M.eOp_wt ⟨k, hk⟩

lemma shiftsWt_mul {M : SoOddQMod r R s ι} {w₁ w₂ : Fin r → ℤ} {A B : Matrix ι ι R}
    (hA : ShiftsWt M w₁ A) (hB : ShiftsWt M w₂ B) :
    ShiftsWt M (w₁ + w₂) (A * B) := by
  intro y x hne
  rw [Matrix.mul_apply] at hne
  obtain ⟨z, _, hz⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  have h1 := hA y z (left_ne_zero_of_mul hz)
  have h2 := hB z x (right_ne_zero_of_mul hz)
  rw [h1, h2, add_assoc, add_comm w₂ w₁]

lemma shiftsWt_qComm {M : SoOddQMod r R s ι} {w₁ w₂ : Fin r → ℤ} {A B : Matrix ι ι R}
    (u : R) (hA : ShiftsWt M w₁ A) (hB : ShiftsWt M w₂ B) :
    ShiftsWt M (w₁ + w₂) (qComm u A B) := by
  intro y x hne
  by_cases h1 : (A * B) y x ≠ 0
  · exact shiftsWt_mul hA hB y x h1
  · push Not at h1
    have h2 : (B * A) y x ≠ 0 := by
      intro h0; apply hne; simp [qComm, h1, h0]
    have hw := shiftsWt_mul hB hA y x h2
    rwa [add_comm w₂ w₁] at hw

lemma kOp_mul_of_shiftsWt {M : SoOddQMod r R s ι} {w : Fin r → ℤ} {A : Matrix ι ι R}
    (hA : ShiftsWt M w A) (k : Fin r) :
    M.kOp k * A = (((s ^ 2) ^ soOddKExp r k w : Rˣ) : R) • (A * M.kOp k) := by
  ext y x
  simp only [Matrix.mul_apply, SoOddQMod.kOp_apply, Matrix.smul_apply, smul_eq_mul,
    ite_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte]
  by_cases h : A y x = 0
  · simp [h]
  · rw [hA y x h, soOddKExp_add, zpow_add, Units.val_mul]; ring

lemma kInvOp_mul_of_shiftsWt {M : SoOddQMod r R s ι} {w : Fin r → ℤ} {A : Matrix ι ι R}
    (hA : ShiftsWt M w A) (k : Fin r) :
    M.kInvOp k * A = (((s ^ 2) ^ (-soOddKExp r k w) : Rˣ) : R) • (A * M.kInvOp k) := by
  ext y x
  simp only [Matrix.mul_apply, SoOddQMod.kInvOp_apply, Matrix.smul_apply, smul_eq_mul,
    ite_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte]
  by_cases h : A y x = 0
  · simp [h]
  · rw [hA y x h, soOddKExp_add, neg_add, zpow_add, Units.val_mul]; ring

/-- Cartan diagonal $H_k = [E_k, F_k]_1$ on $M$. -/
def hOp (M : SoOddQMod r R s ι) (k : Fin r) : Matrix ι ι R :=
  M.qCorootDiag k 0

lemma hOp_apply (M : SoOddQMod r R s ι) (k : Fin r) (y x : ι) :
    hOp M k y x = if y = x then qInt (soOddQi r s k) (soOddCoroot r k (M.wt x)) else 0 := by
  change Matrix.diagonal (fun z ↦ qInt (soOddQi r s k) (soOddCoroot r k (M.wt z) + 0)) y x = _
  by_cases hyx : y = x <;> simp [hyx]

lemma qComm_eOp_fOp_self (M : SoOddQMod r R s ι) {k : ℕ} (hk : k < r) :
    qComm (1 : R) (soOddE M k) (soOddF M k) = hOp M ⟨k, hk⟩ := by
  rw [soOddE_of_lt M hk, soOddF_of_lt M hk]
  have h := M.comm_eq ⟨k, hk⟩ ⟨k, hk⟩
  simp only [↓reduceIte] at h
  ext y x
  have h' := congrArg (fun X : Matrix ι ι R ↦ X y x) h
  by_cases hyx : y = x <;> simpa [qComm, hOp_apply, Matrix.diagonal_apply, hyx] using h'

lemma qComm_eOp_fOp_ne (M : SoOddQMod r R s ι) {i j : ℕ} (hij : i ≠ j) :
    qComm (1 : R) (soOddE M i) (soOddF M j) = 0 := by
  by_cases hi : i < r
  · by_cases hj : j < r
    · rw [soOddE_of_lt M hi, soOddF_of_lt M hj]
      have hne : (⟨i, hi⟩ : Fin r) ≠ ⟨j, hj⟩ := fun h ↦ hij (congrArg Fin.val h)
      have h := M.comm_eq ⟨i, hi⟩ ⟨j, hj⟩
      simp only [hne, ↓reduceIte] at h
      simpa [qComm] using h
    · simp [soOddF, hj, qComm]
  · simp [soOddE, hi, qComm]

lemma qComm_hOp_left_long {M : SoOddQMod r R s ι} {w : Fin r → ℤ} {A : Matrix ι ι R}
    (hA : ShiftsWt M w A) (k : Fin r) (hk : k.1 + 1 < r)
    (heven : Even (w k - w ⟨k.1 + 1, hk⟩)) (hkexp : soOddKExp r k w = -2) :
    qComm (((s⁻¹ ^ 4 : Rˣ) : R)) (hOp M k) A = -(A * M.kInvOp k) := by
  ext y x
  simp only [qComm, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.mul_apply, hOp_apply, SoOddQMod.kInvOp_apply, ite_mul, zero_mul, mul_ite, mul_zero,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  by_cases h : A y x = 0
  · simp [h]
  · have hcor : soOddCoroot r k (M.wt y) = soOddCoroot r k (M.wt x) + (-1) := by
      have hadd := soOddCoroot_add_of_even r k (M.wt x) w (M.wt_even x k) (fun _ ↦ heven)
      rw [← hA y x h] at hadd
      have hcw : soOddCoroot r k w = -1 := by
        rw [soOddCoroot_apply]; simp only [hk, ↓reduceDIte]
        rw [soOddKExp_apply] at hkexp; simp only [hk, ↓reduceDIte] at hkexp
        omega
      rw [hadd, hcw]
    have hqi : soOddQi r s k = s ^ 4 := by rw [soOddQi_apply]; simp only [hk, ↓reduceIte]
    have hadd_q := qInt_add (s ^ 4) (soOddCoroot r k (M.wt x)) (-1)
    have hpow : ((s ^ 4 : Rˣ) ^ (-soOddCoroot r k (M.wt x)) : Rˣ) =
        (s ^ 2) ^ (-soOddKExp r k (M.wt x)) := by
      rw [zpow_neg, zpow_neg, ← hqi, soOddQi_zpow_coroot r s k (M.wt x) (M.wt_even x k)]
    have hinv : (((s ^ 4 : Rˣ) ^ (-1 : ℤ) : Rˣ) : R) = ((s⁻¹ ^ 4 : Rˣ) : R) := by
      congr 1; simp [inv_pow]
    rw [hcor, hqi, hadd_q, qInt_neg_one, hinv, hpow]; ring

lemma qComm_hOp_right_long {M : SoOddQMod r R s ι} {w : Fin r → ℤ} {A : Matrix ι ι R}
    (hA : ShiftsWt M w A) (k : Fin r) (hk : k.1 + 1 < r)
    (heven : Even (w k - w ⟨k.1 + 1, hk⟩)) (hkexp : soOddKExp r k w = -2) :
    qComm (((s⁻¹ ^ 4 : Rˣ) : R)) A (hOp M k) = M.kOp k * A := by
  ext y x
  simp only [qComm, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.mul_apply, hOp_apply, SoOddQMod.kOp_apply, ite_mul, zero_mul, mul_ite, mul_zero,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  by_cases h : A y x = 0
  · simp [h]
  · have hcor : soOddCoroot r k (M.wt x) = soOddCoroot r k (M.wt y) + 1 := by
      have hadd := soOddCoroot_add_of_even r k (M.wt x) w (M.wt_even x k) (fun _ ↦ heven)
      rw [← hA y x h] at hadd
      have hcw : soOddCoroot r k w = -1 := by
        rw [soOddCoroot_apply]; simp only [hk, ↓reduceDIte]
        rw [soOddKExp_apply] at hkexp; simp only [hk, ↓reduceDIte] at hkexp
        omega
      omega
    have hqi : soOddQi r s k = s ^ 4 := by rw [soOddQi_apply]; simp only [hk, ↓reduceIte]
    have hadd_q := qInt_add (s ^ 4)⁻¹ (soOddCoroot r k (M.wt y)) 1
    rw [qInt_inv, qInt_inv, qInt_one] at hadd_q
    have hpow : (((s ^ 4)⁻¹ ^ (-soOddCoroot r k (M.wt y)) : Rˣ) : R) =
        (((s ^ 2) ^ soOddKExp r k (M.wt y) : Rˣ) : R) := by
      congr 1
      rw [inv_zpow, zpow_neg, inv_inv, ← hqi, soOddQi_zpow_coroot r s k (M.wt y) (M.wt_even y k)]
    have hinv : ((((s ^ 4)⁻¹ ^ (1 : ℤ) : Rˣ) : R)) = ((s⁻¹ ^ 4 : Rˣ) : R) := by
      congr 1; simp [inv_pow]
    rw [hcor, hqi, hadd_q, hinv, hpow]; ring

lemma qComm_hOp_right_short {M : SoOddQMod r R s ι} {w : Fin r → ℤ} {A : Matrix ι ι R}
    (hA : ShiftsWt M w A) (k : Fin r) (hk : ¬k.1 + 1 < r) (hkexp : soOddKExp r k w = -2) :
    qComm (((s⁻¹ ^ 4 : Rˣ) : R)) A (hOp M k) =
      (((s ^ 2 : Rˣ) : R) + ((s⁻¹ ^ 2 : Rˣ) : R)) • (M.kOp k * A) := by
  ext y x
  simp only [qComm, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.mul_apply, hOp_apply, SoOddQMod.kOp_apply, ite_mul, zero_mul, mul_ite, mul_zero,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  by_cases h : A y x = 0
  · simp [h]
  · have hcor : soOddCoroot r k (M.wt x) = soOddCoroot r k (M.wt y) + 2 := by
      have hadd := soOddCoroot_add_of_even r k (M.wt x) w (M.wt_even x k) (fun h' ↦ absurd h' hk)
      rw [← hA y x h] at hadd
      have hcw : soOddCoroot r k w = -2 := by
        rw [soOddCoroot_apply]; simp only [hk, ↓reduceDIte]
        rw [soOddKExp_apply] at hkexp; simp only [hk, ↓reduceDIte] at hkexp
        exact hkexp
      omega
    have hqi : soOddQi r s k = s ^ 2 := by rw [soOddQi_apply]; simp only [hk, ↓reduceIte]
    have hadd_q := qInt_add (s ^ 2)⁻¹ (soOddCoroot r k (M.wt y)) 2
    rw [qInt_inv, qInt_inv, qInt_inv] at hadd_q
    have hq2 : qInt (s ^ 2) 2 = ((s ^ 2 : Rˣ) : R) + ((s⁻¹ ^ 2 : Rˣ) : R) := by
      have h2 := qInt_add (s ^ 2) 1 1
      have h1 : (1 : ℤ) + 1 = 2 := rfl
      rw [h1, qInt_one] at h2
      rw [h2]; simp [inv_pow]
    have hpow : (((s ^ 2)⁻¹ ^ (-soOddCoroot r k (M.wt y)) : Rˣ) : R) =
        (((s ^ 2) ^ soOddKExp r k (M.wt y) : Rˣ) : R) := by
      congr 1
      calc (s ^ 2)⁻¹ ^ (-soOddCoroot r k (M.wt y))
          = (s ^ 2) ^ soOddCoroot r k (M.wt y) := by rw [inv_zpow, zpow_neg, inv_inv]
        _ = soOddQi r s k ^ soOddCoroot r k (M.wt y) := by rw [hqi]
        _ = (s ^ 2) ^ soOddKExp r k (M.wt y) := soOddQi_zpow_coroot r s k (M.wt y) (M.wt_even y k)
    have hinv : ((((s ^ 2)⁻¹ ^ (2 : ℤ) : Rˣ) : R)) = ((s⁻¹ ^ 4 : Rˣ) : R) := by
      congr 1
      have h2 : (2 : ℤ) = (2 : ℕ) := rfl
      rw [h2, zpow_natCast, ← inv_pow, ← pow_mul]
    rw [hcor, hqi, hadd_q, hq2, hinv, hpow]; ring

lemma qComm_hOp_zero {M : SoOddQMod r R s ι} {w : Fin r → ℤ} {A : Matrix ι ι R}
    (hA : ShiftsWt M w A) (k : Fin r)
    (heven : ∀ hk : k.1 + 1 < r, Even (w k - w ⟨k.1 + 1, hk⟩)) (hkexp : soOddKExp r k w = 0) :
    qComm (1 : R) A (hOp M k) = 0 := by
  ext y x
  simp only [qComm, one_smul, Matrix.sub_apply, Matrix.zero_apply,
    Matrix.mul_apply, hOp_apply, ite_mul, zero_mul, mul_ite, mul_zero,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  by_cases h : A y x = 0
  · simp [h]
  · have hcor : soOddCoroot r k (M.wt y) = soOddCoroot r k (M.wt x) := by
      have hadd := soOddCoroot_add_of_even r k (M.wt x) w (M.wt_even x k) heven
      rw [← hA y x h] at hadd
      have hcw : soOddCoroot r k w = 0 := by
        rw [soOddCoroot_apply]
        rw [soOddKExp_apply] at hkexp
        split_ifs with hk
        · simp only [hk, ↓reduceDIte] at hkexp; omega
        · simp only [hk, ↓reduceDIte] at hkexp; exact hkexp
      rw [hadd, hcw, add_zero]
    rw [hcor]; ring

/-- Doubled long root weight $2(\epsilon_i - \epsilon_j)$. -/
def soOddRootM (r i j : ℕ) : Fin r → ℤ :=
  fun a ↦ (if a.1 = i then 2 else 0) - (if a.1 = j then 2 else 0)

/-- Doubled short root weight $2\epsilon_i$. -/
def soOddRootS (r i : ℕ) : Fin r → ℤ :=
  fun a ↦ if a.1 = i then 2 else 0

/-- Doubled long root weight $2(\epsilon_i + \epsilon_j)$. -/
def soOddRootP (r i j : ℕ) : Fin r → ℤ :=
  fun a ↦ (if a.1 = i then 2 else 0) + (if a.1 = j then 2 else 0)

@[simp] lemma soOddRootM_apply (r i j : ℕ) (a : Fin r) :
    soOddRootM r i j a = (if a.1 = i then 2 else 0) - (if a.1 = j then 2 else 0) := rfl

@[simp] lemma soOddRootS_apply (r i : ℕ) (a : Fin r) :
    soOddRootS r i a = if a.1 = i then 2 else 0 := rfl

@[simp] lemma soOddRootP_apply (r i j : ℕ) (a : Fin r) :
    soOddRootP r i j a = (if a.1 = i then 2 else 0) + (if a.1 = j then 2 else 0) := rfl

lemma soOddRootM_even (r i j : ℕ) (k : Fin r) (hk : k.1 + 1 < r) :
    Even (soOddRootM r i j k - soOddRootM r i j ⟨k.1 + 1, hk⟩) := by
  simp only [soOddRootM]; split_ifs <;> decide

lemma soOddRootS_even (r i : ℕ) (k : Fin r) (hk : k.1 + 1 < r) :
    Even (soOddRootS r i k - soOddRootS r i ⟨k.1 + 1, hk⟩) := by
  simp only [soOddRootS]; split_ifs <;> decide

lemma soOddRootP_even (r i j : ℕ) (k : Fin r) (hk : k.1 + 1 < r) :
    Even (soOddRootP r i j k - soOddRootP r i j ⟨k.1 + 1, hk⟩) := by
  simp only [soOddRootP]; split_ifs <;> decide

lemma shiftsWt_soOddEm (M : SoOddQMod r R s ι) {i j : ℕ} (hij : i < j) (hj : j < r) :
    ShiftsWt M (soOddRootM r i j) (soOddEm M i j) := by
  have haux : ∀ d i, i + d + 1 < r →
      ShiftsWt M (soOddRootM r i (i + d + 1)) (soOddEmAux M i d) := by
    intro d
    induction d with
    | zero =>
      intro i h
      have hw : soOddSimpleRoot r ⟨i, by omega⟩ = soOddRootM r i (i + 0 + 1) := by
        funext a
        simp only [soOddSimpleRoot_apply, soOddRootM, show i + 1 < r by omega, ↓reduceIte]
        split_ifs <;> omega
      rw [← hw]; exact shiftsWt_soOddE M (by omega)
    | succ d ih =>
      intro i h
      have hw : soOddSimpleRoot r ⟨i, by omega⟩ + soOddRootM r (i + 1) (i + 1 + d + 1) =
          soOddRootM r i (i + (d + 1) + 1) := by
        funext a
        simp only [Pi.add_apply, soOddSimpleRoot_apply, soOddRootM, show i + 1 < r by omega,
          ↓reduceIte]
        split_ifs <;> omega
      rw [← hw]
      exact shiftsWt_qComm _ (shiftsWt_soOddE M (by omega)) (ih (i + 1) (by omega))
  unfold soOddEm
  have hc : i < j ∧ j < r := ⟨hij, hj⟩
  have heq : i + (j - i - 1) + 1 = j := by omega
  simp only [hc, and_self, ↓reduceIte]
  simpa only [heq] using haux (j - i - 1) i (by omega)

lemma shiftsWt_soOddEs (M : SoOddQMod r R s ι) {i : ℕ} (hi : i < r) :
    ShiftsWt M (soOddRootS r i) (soOddEs M i) := by
  have haux : ∀ d, d < r → ShiftsWt M (soOddRootS r (r - 1 - d)) (soOddEsAux M d) := by
    intro d
    induction d with
    | zero =>
      intro h
      have hw : soOddSimpleRoot r ⟨r - 1, by omega⟩ = soOddRootS r (r - 1 - 0) := by
        funext a
        simp only [soOddSimpleRoot_apply, soOddRootS, show ¬(r - 1 + 1 < r) by omega, ↓reduceIte,
          Nat.sub_zero]
      rw [← hw]; exact shiftsWt_soOddE M (by omega)
    | succ d ih =>
      intro h
      have hw : soOddSimpleRoot r ⟨r - 2 - d, by omega⟩ + soOddRootS r (r - 1 - d) =
          soOddRootS r (r - 1 - (d + 1)) := by
        funext a
        simp only [Pi.add_apply, soOddSimpleRoot_apply, soOddRootS,
          show r - 2 - d + 1 < r by omega, ↓reduceIte]
        split_ifs <;> omega
      rw [← hw]
      exact shiftsWt_qComm _ (shiftsWt_soOddE M (by omega)) (ih (by omega))
  unfold soOddEs
  have heq : r - 1 - (r - 1 - i) = i := by omega
  simp only [hi, ↓reduceIte]
  simpa only [heq] using haux (r - 1 - i) (by omega)

lemma shiftsWt_soOddEp (M : SoOddQMod r R s ι) {i j : ℕ} (hij : i < j) (hj : j < r) :
    ShiftsWt M (soOddRootP r i j) (soOddEp M i j) := by
  have haux : ∀ d, d < r → i < r - 1 - d →
      ShiftsWt M (soOddRootP r i (r - 1 - d)) (soOddEpAux M i d) := by
    intro d
    induction d with
    | zero =>
      intro h hi
      have hw : soOddRootS r i + soOddSimpleRoot r ⟨r - 1, by omega⟩ =
          soOddRootP r i (r - 1 - 0) := by
        funext a
        simp only [Pi.add_apply, soOddRootS, soOddSimpleRoot_apply, soOddRootP,
          show ¬(r - 1 + 1 < r) by omega, ↓reduceIte, Nat.sub_zero]
      rw [← hw]
      exact shiftsWt_qComm _ (shiftsWt_soOddEs M (by omega)) (shiftsWt_soOddE M (by omega))
    | succ d ih =>
      intro h hi
      have hw : soOddRootP r i (r - 1 - d) + soOddSimpleRoot r ⟨r - 2 - d, by omega⟩ =
          soOddRootP r i (r - 1 - (d + 1)) := by
        funext a
        simp only [Pi.add_apply, soOddRootP, soOddSimpleRoot_apply,
          show r - 2 - d + 1 < r by omega, ↓reduceIte]
        split_ifs <;> omega
      rw [← hw]
      exact shiftsWt_qComm _ (ih (by omega) (by omega)) (shiftsWt_soOddE M (by omega))
  unfold soOddEp
  have hc : i < j ∧ j < r := ⟨hij, hj⟩
  have heq : r - 1 - (r - 1 - j) = j := by omega
  simp only [hc, and_self, ↓reduceIte]
  simpa only [heq] using haux (r - 1 - j) (by omega) (by omega)

end RootVectors

end CategoryTheory
