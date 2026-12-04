module

public import PaperLib.GroupTheory.ArithmeticHypergeometric.HeisenbergTransvections

import PaperLib.LinearAlgebra.Matrix.CompanionInvariantSubspace
import PaperLib.GroupTheory.ArithmeticHypergeometric.HeckeDichotomy
import TauCeti.LinearAlgebra.BilinearForm.Orthogonal
import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Basic

/-!
# Symplectic Transvection Arithmeticity and the Singh–Venkataramana Theorems

Pure-formalization under standard Lean axioms of Singh–Venkataramana (2014) on top of
`HeisenbergTransvections`,
`SymplecticCongruence`, `ZariskiDensity`, `HeckeDichotomy`, and `InvariantForm`:

- **Singh–Venkataramana Theorem 1.2**:
  `Matrix.isFormArithmetic_of_three_transvections_and_unipotent_radical` — three symplectic
  transvections generating a nontrivial element of the Heisenberg radical $N_W$ inside a
  Zariski-dense integral symplectic subgroup force relative form-arithmeticity.
- **Singh–Venkataramana Proposition 1**:
  `Matrix.isFormArithmetic_hypergeometricGroup_of_transvection_witness` — general even-degree
  arithmeticity from an explicit group element witness $\gamma$ with $|(\gamma v)_d| \in \{1, 2\}$
  and linearly independent $v, \gamma v, \gamma^{-1} v$.
- **Singh–Venkataramana Lemma 4.2, Theorem 1.1, and degree-$4$ witness**:
  `Matrix.exists_pow_witness_of_isSignReciprocal`,
  `Matrix.isFormArithmetic_hypergeometricGroup_of_leadingCoeff_sub_le_two`, and
  `Matrix.exists_isFormArithmetic_hypergeometricGroup_phi3sq_phi4sq`.

## Source correspondence

- Singh–Venkataramana (2014), *Arithmeticity of certain symplectic hypergeometric groups*,
  Duke Math. J. 163 (3), 591–617: Theorem 1.2, Proposition 1, Lemma 4.2, Theorem 1.1.
-/

public section


open PaperLib PaperLib.Matrix
open Polynomial Matrix Finset
open scoped commutatorElement Pointwise

namespace Matrix

/-! ### 1. Singh–Venkataramana Theorem 1.2 -/

section TheoremOneTwo

private lemma pos_natAbs_num {q : ℚ} (hq : q ≠ 0) : 0 < q.num.natAbs :=
  Int.natAbs_pos.mpr (Rat.num_ne_zero.mpr hq)

private lemma exists_zmul_eq_natCast {q : ℚ} {N : ℕ} (hdvd : q.num.natAbs ∣ N) :
    ∃ t : ℤ, (t : ℚ) * q = (N : ℚ) := by
  obtain ⟨k, rfl⟩ := hdvd; let s : ℤ := if 0 ≤ q.num then 1 else -1
  have hs : (s : ℚ) * (q.num : ℚ) = (q.num.natAbs : ℚ) := by
    have hz : s * q.num = (q.num.natAbs : ℤ) := by dsimp [s]; split_ifs <;> omega
    rw [← Int.cast_mul, hz, Int.cast_natCast]
  have hmul : (q.num : ℚ) = q * (q.den : ℚ) :=
    (div_eq_iff (Nat.cast_ne_zero.mpr q.den_nz)).mp (Rat.num_div_den q)
  refine ⟨s * (k : ℤ) * (q.den : ℤ), ?_⟩
  push_cast; linear_combination -(s : ℚ) * (k : ℚ) * hmul + (k : ℚ) * hs

private lemma transv_natCast_mem {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℚ}
    (hQ : (Matrix.toBilin' Q).IsAlt) {H : Subgroup (GL (Fin n) ℚ)} {v : Fin n → ℚ} {q : ℚ}
    (hmem : formTransvectionGL Q hQ v q ∈ H) (N : ℕ) (hdvd : q.num.natAbs ∣ N) :
    formTransvectionGL Q hQ v (N : ℚ) ∈ H := by
  obtain ⟨k, hk⟩ := exists_zmul_eq_natCast hdvd
  rw [← hk, ← formTransvectionGL_zpow]; exact zpow_mem hmem k

private lemma pairTransv_natCast_mem {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℚ}
    (hQ : (Matrix.toBilin' Q).IsAlt) {H : Subgroup (GL (Fin n) ℚ)} {u w : Fin n → ℚ}
    (huw : u ⬝ᵥ (Q *ᵥ w) = 0) {q : ℚ} (hmem : formPairTransv Q hQ u w q ∈ H)
    (N : ℕ) (hdvd : q.num.natAbs ∣ N) : formPairTransv Q hQ u w (N : ℚ) ∈ H := by
  obtain ⟨k, hk⟩ := exists_zmul_eq_natCast hdvd
  rw [← hk, ← formPairTransv_zpow hQ huw]; exact zpow_mem hmem k

private lemma clear_central_part {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℚ}
    (hQ : (Matrix.toBilin' Q).IsAlt) {H : Subgroup (GL (Fin n) ℚ)}
    {e₀ v : Fin n → ℚ} (hev : e₀ ⬝ᵥ (Q *ᵥ v) = 0) {a₀ c : ℚ} (ha₀ : a₀ ≠ 0) (hc : c ≠ 0)
    (t : ℚ) (hZ : formTransvectionGL Q hQ e₀ a₀ ∈ H)
    (hP : formPairTransv Q hQ e₀ v c * formTransvectionGL Q hQ e₀ t ∈ H) :
    ∃ c' : ℚ, c' ≠ 0 ∧ formPairTransv Q hQ e₀ v c' ∈ H := by
  set r : ℚ := t / a₀; set k : ℤ := (r.den : ℤ); set l : ℤ := -r.num
  have hkt : (k : ℚ) * t + (l : ℚ) * a₀ = 0 := by
    have h1 := (div_eq_iff (Nat.cast_ne_zero.mpr r.den_nz)).mp (Rat.num_div_den r)
    simp only [k, l, Int.cast_natCast, Int.cast_neg, h1, r]; field_simp [ha₀]; ring
  have hmem := mul_mem (zpow_mem hP k) (zpow_mem hZ l)
  rw [(commute_formPairTransv_formTransvectionGL hQ hev c t).mul_zpow, formPairTransv_zpow hQ hev,
    formTransvectionGL_zpow, formTransvectionGL_zpow, mul_assoc, formTransvectionGL_mul, hkt,
    formTransvectionGL_zero_right, mul_one] at hmem
  exact ⟨(k : ℚ) * c, mul_ne_zero (by simp [k, r.den_nz]) hc, hmem⟩

private lemma eq_smul_of_forall_orth_eq_zero {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℚ}
    (hdet : Q.det ≠ 0) {e₀ f₀ d : Fin n → ℚ} (hef : e₀ ⬝ᵥ (Q *ᵥ f₀) = -1)
    (hd : ∀ y, e₀ ⬝ᵥ (Q *ᵥ y) = 0 → d ⬝ᵥ (Q *ᵥ y) = 0) : d = (-(d ⬝ᵥ (Q *ᵥ f₀))) • e₀ := by
  have hzero : d + (d ⬝ᵥ (Q *ᵥ f₀)) • e₀ = 0 :=
    (LinearMap.BilinForm.nondegenerate_toBilin'_iff_det_ne_zero.mpr hdet).1 _ fun z ↦ by
      have hdy := hd (z + (e₀ ⬝ᵥ (Q *ᵥ z)) • f₀) (by
        simp only [mulVec_add, mulVec_smul, dotProduct_add, dotProduct_smul, hef, smul_eq_mul]
        ring)
      simp only [mulVec_add, mulVec_smul, dotProduct_add, dotProduct_smul, smul_eq_mul] at hdy
      rw [Matrix.toBilin'_apply', add_dotProduct, smul_dotProduct, smul_eq_mul]
      linear_combination hdy
  exact (eq_neg_of_add_eq_zero_left hzero).trans (neg_smul _ _).symm

private noncomputable def mvOmega {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℚ) (u w : Fin n → ℚ) :
    MvPolynomial (Fin n × Fin n) ℚ :=
  ∑ i : Fin n, ∑ j : Fin n, MvPolynomial.C ((u ᵥ* Q) i * w j) * MvPolynomial.X (i, j)

private lemma eval_mvOmega {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℚ) (u w : Fin n → ℚ)
    (M : Matrix (Fin n) (Fin n) ℚ) :
    MvPolynomial.eval (fun ij ↦ M ij.1 ij.2) (mvOmega Q u w) = u ⬝ᵥ (Q *ᵥ (M *ᵥ w)) := by
  rw [dotProduct_mulVec]
  simp only [mvOmega, map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X, dotProduct,
    mulVec, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

private lemma unipotent_radical_decomp {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℚ}
    (hQ : (Matrix.toBilin' Q).IsAlt) (hdet : Q.det ≠ 0)
    {w₁ w₂ w₃ : Fin n → ℚ} (hw12 : w₁ ⬝ᵥ (Q *ᵥ w₂) ≠ 0) {c₁ c₂ c₃ : ℚ} {u : GL (Fin n) ℚ}
    (hu_mem : u ∈ Subgroup.closure
      ({formTransvectionGL Q hQ w₁ c₁, formTransvectionGL Q hQ w₂ c₂,
        formTransvectionGL Q hQ w₃ c₃} : Set (GL (Fin n) ℚ)))
    (hu_rad : ∀ w ∈ Submodule.span ℚ ({w₁, w₂, w₃} : Set (Fin n → ℚ)),
      (u : Matrix (Fin n) (Fin n) ℚ) *ᵥ w - w ∈ Submodule.span ℚ
        ({(w₁ ⬝ᵥ (Q *ᵥ w₂)) • w₃ + (w₂ ⬝ᵥ (Q *ᵥ w₃)) • w₁ + (w₃ ⬝ᵥ (Q *ᵥ w₁)) • w₂} :
          Set (Fin n → ℚ)))
    (hu_ne : ∃ w ∈ Submodule.span ℚ ({w₁, w₂, w₃} : Set (Fin n → ℚ)),
      (u : Matrix (Fin n) (Fin n) ℚ) *ᵥ w ≠ w) :
    let e₀ := (w₁ ⬝ᵥ (Q *ᵥ w₂)) • w₃ + (w₂ ⬝ᵥ (Q *ᵥ w₃)) • w₁ + (w₃ ⬝ᵥ (Q *ᵥ w₁)) • w₂
    ∃ v f₀ : Fin n → ℚ, ∃ t : ℚ, e₀ ⬝ᵥ (Q *ᵥ f₀) = -1 ∧ e₀ ⬝ᵥ (Q *ᵥ w₁) = 0 ∧
      e₀ ⬝ᵥ (Q *ᵥ w₂) = 0 ∧ e₀ ⬝ᵥ (Q *ᵥ v) = 0 ∧
      (w₁ ⬝ᵥ (Q *ᵥ v) ≠ 0 ∨ w₂ ⬝ᵥ (Q *ᵥ v) ≠ 0) ∧
      u = formPairTransv Q hQ e₀ v 1 * formTransvectionGL Q hQ e₀ t := by
  set e₀ := (w₁ ⬝ᵥ (Q *ᵥ w₂)) • w₃ + (w₂ ⬝ᵥ (Q *ᵥ w₃)) • w₁ + (w₃ ⬝ᵥ (Q *ᵥ w₁)) • w₂
  have he_orth1 : e₀ ⬝ᵥ (Q *ᵥ w₁) = 0 := by
    simp only [e₀, add_dotProduct, smul_dotProduct, dotProduct_mulVec_self_of_isAlt hQ,
      smul_eq_mul, mul_zero, dotProduct_mulVec_antisymm_of_isAlt hQ w₁ w₂,
      dotProduct_mulVec_antisymm_of_isAlt hQ w₁ w₃]; ring
  have he_orth2 : e₀ ⬝ᵥ (Q *ᵥ w₂) = 0 := by
    simp only [e₀, add_dotProduct, smul_dotProduct, dotProduct_mulVec_self_of_isAlt hQ,
      smul_eq_mul, mul_zero, dotProduct_mulVec_antisymm_of_isAlt hQ w₂ w₃]; ring
  have he_orth3 : e₀ ⬝ᵥ (Q *ᵥ w₃) = 0 := by
    simp only [e₀, add_dotProduct, smul_dotProduct, dotProduct_mulVec_self_of_isAlt hQ,
      smul_eq_mul, mul_zero, dotProduct_mulVec_antisymm_of_isAlt hQ w₃ w₁]; ring
  have hu_iso : u ∈ GeneralLinearGroup.formIsometrySubgroup Q := (Subgroup.closure_le _).mpr
    (by rintro _ (rfl | rfl | rfl) <;> exact formTransvectionGL_mem_formIsometrySubgroup Q hQ _ _)
    hu_mem
  have hu_fix_orth : ∀ x, w₁ ⬝ᵥ (Q *ᵥ x) = 0 → w₂ ⬝ᵥ (Q *ᵥ x) = 0 → w₃ ⬝ᵥ (Q *ᵥ x) = 0 →
      (u : Matrix (Fin n) (Fin n) ℚ) *ᵥ x = x := fun x hx1 hx2 hx3 ↦ by
    suffices ∀ g ∈ Subgroup.closure ({formTransvectionGL Q hQ w₁ c₁, formTransvectionGL Q hQ w₂ c₂,
        formTransvectionGL Q hQ w₃ c₃} : Set (GL (Fin n) ℚ)),
        (g : Matrix (Fin n) (Fin n) ℚ) *ᵥ x = x from this u hu_mem
    intro g hg; induction hg using Subgroup.closure_induction with
    | mem _ h => rcases h with rfl | rfl | rfl <;>
        simp [coe_formTransvectionGL, formTransvection_mulVec, hx1, hx2, hx3]
    | one => simp
    | mul _ _ _ _ iha ihb => rw [Units.val_mul, ← mulVec_mulVec, ihb, iha]
    | inv a _ iha =>
      simpa [mulVec_mulVec] using (congrArg ((↑a⁻¹ : Matrix (Fin n) (Fin n) ℚ) *ᵥ ·) iha).symm
  have hue : (u : Matrix (Fin n) (Fin n) ℚ) *ᵥ e₀ = e₀ := hu_fix_orth e₀
    (dotProduct_mulVec_eq_zero_symm_of_isAlt hQ he_orth1)
    (dotProduct_mulVec_eq_zero_symm_of_isAlt hQ he_orth2)
    (dotProduct_mulVec_eq_zero_symm_of_isAlt hQ he_orth3)
  obtain ⟨α₁, hα₁⟩ := Submodule.mem_span_singleton.mp (hu_rad w₁ (Submodule.subset_span (by simp)))
  obtain ⟨α₂, hα₂⟩ := Submodule.mem_span_singleton.mp (hu_rad w₂ (Submodule.subset_span (by simp)))
  have huw1 : (u : Matrix (Fin n) (Fin n) ℚ) *ᵥ w₁ = w₁ + α₁ • e₀ := eq_add_of_sub_eq' hα₁.symm
  have huw2 : (u : Matrix (Fin n) (Fin n) ℚ) *ᵥ w₂ = w₂ + α₂ • e₀ := eq_add_of_sub_eq' hα₂.symm
  set v : Fin n → ℚ := (w₁ ⬝ᵥ (Q *ᵥ w₂))⁻¹ • (α₂ • w₁ - α₁ • w₂)
  have hev : e₀ ⬝ᵥ (Q *ᵥ v) = 0 := by
    simp [v, mulVec_smul, mulVec_sub, dotProduct_smul, dotProduct_sub, he_orth1, he_orth2]
  have hvw1 : v ⬝ᵥ (Q *ᵥ w₁) = α₁ := by
    simp only [v, smul_dotProduct, sub_dotProduct, dotProduct_mulVec_self_of_isAlt hQ,
      dotProduct_mulVec_antisymm_of_isAlt hQ w₁ w₂, smul_eq_mul]
    field_simp [hw12]; ring
  have hvw2 : v ⬝ᵥ (Q *ᵥ w₂) = α₂ := by
    simp only [v, smul_dotProduct, sub_dotProduct, dotProduct_mulVec_self_of_isAlt hQ, smul_eq_mul]
    field_simp [hw12]; ring
  have hv_pair : w₁ ⬝ᵥ (Q *ᵥ v) ≠ 0 ∨ w₂ ⬝ᵥ (Q *ᵥ v) ≠ 0 := by
    rw [dotProduct_mulVec_antisymm_of_isAlt hQ v w₁, dotProduct_mulVec_antisymm_of_isAlt hQ v w₂,
      hvw1, hvw2, neg_ne_zero, neg_ne_zero]
    by_contra! hboth; rcases hboth with ⟨h1, h2⟩; obtain ⟨w, hwW, hne⟩ := hu_ne
    have hfix : Submodule.span ℚ ({w₁, w₂, w₃} : Set (Fin n → ℚ)) ≤
        LinearMap.ker ((u : Matrix (Fin n) (Fin n) ℚ) - 1).mulVecLin := by
      rw [Submodule.span_le]; rintro x (rfl | rfl | hx)
      · simp [LinearMap.mem_ker, huw1, h1]
      · simp [LinearMap.mem_ker, huw2, h2]
      · rw [hx, show w₃ = (w₁ ⬝ᵥ (Q *ᵥ w₂))⁻¹ •
            (e₀ - (w₂ ⬝ᵥ (Q *ᵥ w₃)) • w₁ - (w₃ ⬝ᵥ (Q *ᵥ w₁)) • w₂) by
          ext i; simp only [e₀, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          field_simp [hw12]; ring]
        simp [LinearMap.mem_ker, mulVec_smul, mulVec_sub, hue, huw1, huw2, h1, h2]
    exact hne (by simpa [LinearMap.mem_ker, sub_mulVec, sub_eq_zero] using hfix hwW)
  set g₀ := formPairTransv Q hQ e₀ v 1; set h := g₀⁻¹ * u
  have hh_iso := mul_mem (inv_mem (formPairTransv_mem_formIsometrySubgroup Q hQ e₀ v 1)) hu_iso
  have hh_fix : ∀ y, e₀ ⬝ᵥ (Q *ᵥ y) = 0 → (h : Matrix (Fin n) (Fin n) ℚ) *ᵥ y = y := fun y hy ↦ by
    set p := (w₁ ⬝ᵥ (Q *ᵥ w₂))⁻¹ • ((w₁ ⬝ᵥ (Q *ᵥ y)) • w₂ - (w₂ ⬝ᵥ (Q *ᵥ y)) • w₁); set q := y - p
    have hq1 : w₁ ⬝ᵥ (Q *ᵥ q) = 0 := by
      simp only [q, p, mulVec_sub, mulVec_smul, dotProduct_sub, dotProduct_smul,
        dotProduct_mulVec_self_of_isAlt hQ, smul_eq_mul]; field_simp [hw12]; ring
    have hq2 : w₂ ⬝ᵥ (Q *ᵥ q) = 0 := by
      simp only [q, p, mulVec_sub, mulVec_smul, dotProduct_sub, dotProduct_smul,
        dotProduct_mulVec_self_of_isAlt hQ, dotProduct_mulVec_antisymm_of_isAlt hQ w₁ w₂,
        smul_eq_mul]; field_simp [hw12]; ring
    have hqe : e₀ ⬝ᵥ (Q *ᵥ q) = 0 := by
      simp [q, p, mulVec_sub, mulVec_smul, dotProduct_sub, dotProduct_smul, hy, he_orth1, he_orth2]
    have hq3 : w₃ ⬝ᵥ (Q *ᵥ q) = 0 := (mul_eq_zero.mp (by
      simpa only [e₀, add_dotProduct, smul_dotProduct, smul_eq_mul, hq1, hq2, mul_zero,
        add_zero] using hqe)).resolve_left hw12
    have hgu : (g₀ : Matrix (Fin n) (Fin n) ℚ) *ᵥ y = (u : Matrix (Fin n) (Fin n) ℚ) *ᵥ y := by
      rw [show y = p + q by simp [q], mulVec_add, mulVec_add, hu_fix_orth q hq1 hq2 hq3,
        show (g₀ : Matrix (Fin n) (Fin n) ℚ) *ᵥ q = q by
          rw [formPairTransv_mulVec hQ hev,
            show v ⬝ᵥ (Q *ᵥ q) = 0 by simp [v, smul_dotProduct, sub_dotProduct, hq1, hq2], hqe]
          simp]
      simp only [p, mulVec_smul, mulVec_sub, huw1, huw2,
        show (g₀ : Matrix (Fin n) (Fin n) ℚ) *ᵥ w₁ = w₁ + α₁ • e₀ by
          rw [formPairTransv_mulVec hQ hev, hvw1, he_orth1]; simp,
        show (g₀ : Matrix (Fin n) (Fin n) ℚ) *ᵥ w₂ = w₂ + α₂ • e₀ by
          rw [formPairTransv_mulVec hQ hev, hvw2, he_orth2]; simp]
    change ((g₀⁻¹ * u : GL (Fin n) ℚ) : Matrix (Fin n) (Fin n) ℚ) *ᵥ y = y
    rw [Units.val_mul, ← mulVec_mulVec, ← hgu, mulVec_mulVec, Units.inv_mul, one_mulVec]
  obtain ⟨f_raw, hf_raw⟩ : ∃ f, e₀ ⬝ᵥ (Q *ᵥ f) ≠ 0 := by
    by_contra! hall; obtain ⟨w, hwW, hne⟩ := hu_ne
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp (hu_rad w hwW)
    have he0 := (LinearMap.BilinForm.nondegenerate_toBilin'_iff_det_ne_zero.mpr hdet).1 e₀
      fun y ↦ by rw [Matrix.toBilin'_apply']; exact hall y
    rw [he0, smul_zero] at ha; exact hne (sub_eq_zero.mp ha.symm)
  set f₀ := (-(e₀ ⬝ᵥ (Q *ᵥ f_raw))⁻¹) • f_raw
  have hef : e₀ ⬝ᵥ (Q *ᵥ f₀) = -1 := by
    simp only [f₀, mulVec_smul, dotProduct_smul, smul_eq_mul, neg_mul, inv_mul_cancel₀ hf_raw]
  set d := (h : Matrix (Fin n) (Fin n) ℚ) *ᵥ f₀ - f₀
  have hd_eq := eq_smul_of_forall_orth_eq_zero (d := d) hdet hef fun y hy ↦ by
    have hiso : ((h : Matrix _ _ ℚ) *ᵥ f₀) ⬝ᵥ (Q *ᵥ y) = f₀ ⬝ᵥ (Q *ᵥ y) := by
      conv_lhs => rw [← hh_fix y hy]
      rw [dotProduct_mulVec, ← vecMul_transpose, vecMul_vecMul, ← dotProduct_mulVec,
        mulVec_mulVec, GeneralLinearGroup.mem_formIsometrySubgroup_iff.mp hh_iso]
    rw [show d = (h : Matrix _ _ ℚ) *ᵥ f₀ - f₀ from rfl, sub_dotProduct, hiso, sub_self]
  set t : ℚ := d ⬝ᵥ (Q *ᵥ f₀)
  have hh_eq : h = formTransvectionGL Q hQ e₀ t := Units.ext <| Matrix.ext fun i j ↦ by
    suffices ∀ z, (h : Matrix _ _ ℚ) *ᵥ z = (formTransvectionGL Q hQ e₀ t : Matrix _ _ ℚ) *ᵥ z by
      simpa only [mulVec_single_one, Matrix.col_apply] using congrFun (this (Pi.single j 1)) i
    intro z; set y := z + (e₀ ⬝ᵥ (Q *ᵥ z)) • f₀
    have hy : e₀ ⬝ᵥ (Q *ᵥ y) = 0 := by
      simp only [y, mulVec_add, mulVec_smul, dotProduct_add, dotProduct_smul, hef, smul_eq_mul]
      ring
    have hz_eq : z = y - (e₀ ⬝ᵥ (Q *ᵥ z)) • f₀ := by simp [y]
    rw [hz_eq, mulVec_sub, mulVec_smul, hh_fix y hy,
      show (h : Matrix _ _ ℚ) *ᵥ f₀ = f₀ + (-t) • e₀ by rw [← hd_eq]; simp [d],
      coe_formTransvectionGL, formTransvection_mulVec,
      show y - (e₀ ⬝ᵥ (Q *ᵥ z)) • f₀ = z from hz_eq.symm, smul_add, sub_add_eq_sub_sub, ← hz_eq,
      neg_smul, smul_neg, sub_neg_eq_add, smul_smul, mul_comm t]
  exact ⟨v, f₀, t, hef, he_orth1, he_orth2, hev, hv_pair, by rw [← hh_eq]; dsimp [h, g₀]; group⟩

/-- Mapping a skew-symmetric integer matrix `Q` to `ℚ` defines an alternating bilinear form. -/
lemma isAlt_toBilin'_map_intCast_rat {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℤ} (hQ_skew : Qᵀ = -Q) :
    (Matrix.toBilin' (Q.map (Int.castRingHom ℚ))).IsAlt :=
  isAlt_toBilin'_of_transpose_eq_neg (by rw [← transpose_map, hQ_skew]; ext i j; simp)

/-- **Singh–Venkataramana Theorem 1.2**: let $m \ge 2$, let $Q \in M_{2m}(\mathbb{Z})$ be a
nondegenerate skew-symmetric form, and let $\Gamma \le \mathrm{Isom}_{\mathbb{Z}}(Q)$ be a subgroup
whose image in $\mathrm{GL}_{2m}(\mathbb{Q})$ is Zariski-dense in $\mathrm{Sp}(Q_{\mathbb{Q}})$.
If $\Gamma$ contains three symplectic transvections along linearly independent vectors
$w_1, w_2, w_3 \in \mathbb{Q}^{2m}$ with $w_1^\top Q_{\mathbb{Q}} w_2 \ne 0$ whose generated
subgroup contains a nontrivial element of the unipotent radical $N_W$ on
$W = \mathrm{span}_{\mathbb{Q}}\{w_1, w_2, w_3\}$, then $\Gamma$ is form-arithmetic relative to $Q$.
-/
theorem isFormArithmetic_of_three_transvections_and_unipotent_radical {m : ℕ} (hm : 2 ≤ m)
    {Q : Matrix (Fin (m + m)) (Fin (m + m)) ℤ} (hQ_skew : Qᵀ = -Q) (hQ_det : Q.det ≠ 0)
    {Γ : Subgroup (GL (Fin (m + m)) ℤ)} (hΓ : Γ ≤ GeneralLinearGroup.formIsometrySubgroup Q)
    (hdense : IsZariskiDenseIn
      (Units.val '' (Γ.map (GeneralLinearGroup.map (Int.castRingHom ℚ)) :
        Set (GL (Fin (m + m)) ℚ)))
      (Units.val '' (GeneralLinearGroup.formIsometrySubgroup (Q.map (Int.castRingHom ℚ)) :
        Set (GL (Fin (m + m)) ℚ))))
    {w₁ w₂ w₃ : Fin (m + m) → ℚ} (hli : LinearIndependent ℚ ![w₁, w₂, w₃])
    (hw12 : w₁ ⬝ᵥ (Q.map (Int.castRingHom ℚ) *ᵥ w₂) ≠ 0)
    {c₁ c₂ c₃ : ℚ} (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0)
    (hC₁ : formTransvectionGL (Q.map (Int.castRingHom ℚ))
        (isAlt_toBilin'_map_intCast_rat hQ_skew) w₁ c₁ ∈
      Γ.map (GeneralLinearGroup.map (Int.castRingHom ℚ)))
    (hC₂ : formTransvectionGL (Q.map (Int.castRingHom ℚ))
        (isAlt_toBilin'_map_intCast_rat hQ_skew) w₂ c₂ ∈
      Γ.map (GeneralLinearGroup.map (Int.castRingHom ℚ)))
    (hC₃ : formTransvectionGL (Q.map (Int.castRingHom ℚ))
        (isAlt_toBilin'_map_intCast_rat hQ_skew) w₃ c₃ ∈
      Γ.map (GeneralLinearGroup.map (Int.castRingHom ℚ)))
    {u : GL (Fin (m + m)) ℚ}
    (hu_mem : u ∈ Subgroup.closure
      ({formTransvectionGL (Q.map (Int.castRingHom ℚ))
          (isAlt_toBilin'_map_intCast_rat hQ_skew) w₁ c₁,
        formTransvectionGL (Q.map (Int.castRingHom ℚ))
          (isAlt_toBilin'_map_intCast_rat hQ_skew) w₂ c₂,
        formTransvectionGL (Q.map (Int.castRingHom ℚ))
          (isAlt_toBilin'_map_intCast_rat hQ_skew) w₃ c₃} :
          Set (GL (Fin (m + m)) ℚ)))
    (hu_rad : ∀ w ∈ Submodule.span ℚ ({w₁, w₂, w₃} : Set (Fin (m + m) → ℚ)),
      (u : Matrix (Fin (m + m)) (Fin (m + m)) ℚ) *ᵥ w - w ∈ Submodule.span ℚ
        ({(w₁ ⬝ᵥ (Q.map (Int.castRingHom ℚ) *ᵥ w₂)) • w₃ +
          (w₂ ⬝ᵥ (Q.map (Int.castRingHom ℚ) *ᵥ w₃)) • w₁ +
          (w₃ ⬝ᵥ (Q.map (Int.castRingHom ℚ) *ᵥ w₁)) • w₂} : Set (Fin (m + m) → ℚ)))
    (hu_ne : ∃ w ∈ Submodule.span ℚ ({w₁, w₂, w₃} : Set (Fin (m + m) → ℚ)),
      (u : Matrix (Fin (m + m)) (Fin (m + m)) ℚ) *ᵥ w ≠ w) :
    GeneralLinearGroup.IsFormArithmetic Q Γ := by
  classical
  set Qℚ := Q.map (Int.castRingHom ℚ); set Γℚ := Γ.map (GeneralLinearGroup.map (Int.castRingHom ℚ))
  have hQ : (Matrix.toBilin' Qℚ).IsAlt := isAlt_toBilin'_map_intCast_rat hQ_skew
  have hQ_detℚ : Qℚ.det ≠ 0 := by
    rw [show Qℚ = (Int.castRingHom ℚ).mapMatrix Q from rfl, ← RingHom.map_det]
    exact Int.cast_ne_zero.mpr hQ_det
  have hnd := LinearMap.BilinForm.nondegenerate_toBilin'_iff_det_ne_zero.mpr hQ_detℚ
  have hΓℚ : Γℚ ≤ GeneralLinearGroup.formIsometrySubgroup Qℚ := by
    rintro _ ⟨g, hg, rfl⟩; exact GeneralLinearGroup.map_mem_formIsometrySubgroup _ (hΓ hg)
  set e₀ := (w₁ ⬝ᵥ (Qℚ *ᵥ w₂)) • w₃ + (w₂ ⬝ᵥ (Qℚ *ᵥ w₃)) • w₁ + (w₃ ⬝ᵥ (Qℚ *ᵥ w₁)) • w₂
  have he_ne : e₀ ≠ 0 := fun h0 ↦ hw12 <| (Fintype.linearIndependent_iff.mp hli)
    ![w₂ ⬝ᵥ (Qℚ *ᵥ w₃), w₃ ⬝ᵥ (Qℚ *ᵥ w₁), w₁ ⬝ᵥ (Qℚ *ᵥ w₂)]
    (by rw [Fin.sum_univ_three]; simpa [e₀, add_comm, add_left_comm, add_assoc] using h0) 2
  have hu_Γ : u ∈ Γℚ :=
    (Subgroup.closure_le _).mpr (by rintro _ (rfl | rfl | rfl) <;> assumption) hu_mem
  obtain ⟨v, f₀, t_u, hef₀, he_orth1, he_orth2, hev, hv_pair, hu_eq⟩ :=
    unipotent_radical_decomp hQ hQ_detℚ hw12 hu_mem hu_rad hu_ne
  change e₀ ⬝ᵥ (Qℚ *ᵥ f₀) = -1 at hef₀; change e₀ ⬝ᵥ (Qℚ *ᵥ v) = 0 at hev
  obtain ⟨wA, wB, cA, cB, hcA, hcB, hCA, hCB, heA, heB, hwAB, hwAv⟩ :
      ∃ wA wB cA cB, cA ≠ 0 ∧ cB ≠ 0 ∧ formTransvectionGL Qℚ hQ wA cA ∈ Γℚ ∧
        formTransvectionGL Qℚ hQ wB cB ∈ Γℚ ∧ e₀ ⬝ᵥ (Qℚ *ᵥ wA) = 0 ∧ e₀ ⬝ᵥ (Qℚ *ᵥ wB) = 0 ∧
        wA ⬝ᵥ (Qℚ *ᵥ wB) ≠ 0 ∧ wA ⬝ᵥ (Qℚ *ᵥ v) ≠ 0 := hv_pair.elim
    (fun h1 ↦ ⟨w₁, w₂, c₁, c₂, hc₁, hc₂, hC₁, hC₂, he_orth1, he_orth2, hw12, h1⟩)
    (fun h2 ↦ ⟨w₂, w₁, c₂, c₁, hc₂, hc₁, hC₂, hC₁, he_orth2, he_orth1,
      by rw [dotProduct_mulVec_antisymm_of_isAlt hQ w₁ w₂]; exact neg_ne_zero.mpr hw12, h2⟩)
  have hcomm : ∀ {x y : GL (Fin (m + m)) ℚ}, x ∈ Γℚ → y ∈ Γℚ → ⁅x, y⁆ ∈ Γℚ := fun hx hy ↦ by
    rw [commutatorElement_def]; exact mul_mem (mul_mem (mul_mem hx hy) (inv_mem hx)) (inv_mem hy)
  set d₁ := cA * 1 * (wA ⬝ᵥ (Qℚ *ᵥ v)); set t₁ := -(1 ^ 2 * cA * (wA ⬝ᵥ (Qℚ *ᵥ v)) ^ 2)
  have hd₁ : d₁ ≠ 0 := mul_ne_zero (mul_ne_zero hcA one_ne_zero) hwAv
  have hh₁ : formPairTransv Qℚ hQ e₀ wA d₁ * formTransvectionGL Qℚ hQ e₀ t₁ ∈ Γℚ := by
    rw [← commutator_formTransvectionGL_formPairTransv_mul hQ heA hev cA 1 t_u, ← hu_eq]
    exact hcomm hCA hu_Γ
  set d₂ := cB * d₁ * (wB ⬝ᵥ (Qℚ *ᵥ wA)); set t₂ := -(d₁ ^ 2 * cB * (wB ⬝ᵥ (Qℚ *ᵥ wA)) ^ 2)
  have hd₂ : d₂ ≠ 0 :=
    mul_ne_zero (mul_ne_zero hcB hd₁)
      (by rw [dotProduct_mulVec_antisymm_of_isAlt hQ wA wB]; exact neg_ne_zero.mpr hwAB)
  have hh₂ : formPairTransv Qℚ hQ e₀ wB d₂ * formTransvectionGL Qℚ hQ e₀ t₂ ∈ Γℚ := by
    rw [← commutator_formTransvectionGL_formPairTransv_mul hQ heB heA cB d₁ t₁]; exact hcomm hCB hh₁
  set a₀ : ℚ := 2 * d₁ * d₂ * (wA ⬝ᵥ (Qℚ *ᵥ wB))
  have ha₀ : a₀ ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hd₁) hd₂) hwAB
  have hZ₀ : formTransvectionGL Qℚ hQ e₀ a₀ ∈ Γℚ := by
    rw [← commutator_formPairTransv_mul_same_left hQ heA heB d₁ d₂ t₁ t₂]; exact hcomm hh₁ hh₂
  obtain ⟨d₁', hd₁', hPwA⟩ := clear_central_part hQ heA ha₀ hd₁ t₁ hZ₀ hh₁
  set N₁ : ℕ := a₀.num.natAbs * cA.num.natAbs * d₁'.num.natAbs
  have hN₁_ne : (N₁ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr
    (Nat.mul_pos (Nat.mul_pos (pos_natAbs_num ha₀) (pos_natAbs_num hcA)) (pos_natAbs_num hd₁')).ne'
  have hTe_N₁ := transv_natCast_mem hQ hZ₀ N₁ (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
  have hTwA_N₁ := transv_natCast_mem hQ hCA N₁ (dvd_mul_of_dvd_left (dvd_mul_left _ _) _)
  have hPewA_N₁ := pairTransv_natCast_mem hQ heA hPwA N₁ (dvd_mul_left _ _)
  have hplane_transv : ∀ p q : ℤ,
      formTransvectionGL Qℚ hQ ((p : ℚ) • e₀ + (q : ℚ) • wA) (N₁ : ℚ) ∈ Γℚ := fun p q ↦ by
    rw [show formTransvectionGL Qℚ hQ ((p : ℚ) • e₀ + (q : ℚ) • wA) (N₁ : ℚ) =
        formPairTransv Qℚ hQ ((p : ℚ) • e₀) ((q : ℚ) • wA) (N₁ : ℚ) *
          formTransvectionGL Qℚ hQ ((q : ℚ) • wA) (N₁ : ℚ) *
          formTransvectionGL Qℚ hQ ((p : ℚ) • e₀) (N₁ : ℚ) by
        rw [formPairTransv_def, ← formTransvectionGL_inv, ← formTransvectionGL_inv]; group,
      formPairTransv_smul_right hQ (by rw [smul_dotProduct, heA, smul_zero]),
      formPairTransv_smul_left hQ heA, formTransvectionGL_smul_left, formTransvectionGL_smul_left,
      show (p : ℚ) * ((q : ℚ) * (N₁ : ℚ)) = ((p * q : ℤ) : ℚ) * (N₁ : ℚ) by push_cast; ring,
      show (q : ℚ) ^ 2 * (N₁ : ℚ) = ((q ^ 2 : ℤ) : ℚ) * (N₁ : ℚ) by push_cast; ring,
      show (p : ℚ) ^ 2 * (N₁ : ℚ) = ((p ^ 2 : ℤ) : ℚ) * (N₁ : ℚ) by push_cast; ring,
      ← formPairTransv_zpow hQ heA, ← formTransvectionGL_zpow, ← formTransvectionGL_zpow]
    exact mul_mem (mul_mem (zpow_mem hPewA_N₁ _) (zpow_mem hTwA_N₁ _)) (zpow_mem hTe_N₁ _)
  let Good : Submodule ℚ (Fin (m + m) → ℚ) :=
    { carrier := {z | e₀ ⬝ᵥ (Qℚ *ᵥ z) = 0 ∧ ∃ b : ℚ, b ≠ 0 ∧ formPairTransv Qℚ hQ e₀ z b ∈ Γℚ}
      zero_mem' := ⟨by simp, 1, one_ne_zero, by simp [one_mem]⟩
      add_mem' := fun {z₁ z₂} ⟨hz₁, b₁, hb₁, hP₁⟩ ⟨hz₂, b₂, hb₂, hP₂⟩ ↦ by
        have hz12 : e₀ ⬝ᵥ (Qℚ *ᵥ (z₁ + z₂)) = 0 := by
          rw [mulVec_add, dotProduct_add, hz₁, hz₂, add_zero]
        set M : ℕ := b₁.num.natAbs * b₂.num.natAbs
        have hprod := formPairTransv_mul_same_left hQ hz₁ hz₂ 1 1 (M : ℚ)
        simp only [mul_one, one_smul] at hprod
        exact ⟨hz12, clear_central_part hQ hz12 ha₀ (Nat.cast_ne_zero.mpr
          (Nat.mul_pos (pos_natAbs_num hb₁) (pos_natAbs_num hb₂)).ne') _ hZ₀ (hprod ▸ mul_mem
            (pairTransv_natCast_mem hQ hz₁ hP₁ M (dvd_mul_right _ _))
            (pairTransv_natCast_mem hQ hz₂ hP₂ M (dvd_mul_left _ _)))⟩
      smul_mem' := fun c z ⟨hz, b, hb, hP⟩ ↦ ⟨by rw [mulVec_smul, dotProduct_smul, hz, smul_zero],
        if hc0 : c = 0 then ⟨1, one_ne_zero, by simp [hc0, one_mem]⟩
        else ⟨c⁻¹ * b, mul_ne_zero (inv_ne_zero hc0) hb, by
          rwa [formPairTransv_smul_right hQ hz, ← mul_assoc, mul_inv_cancel₀ hc0, one_mul]⟩⟩ }
  have he_Good : e₀ ∈ Good :=
    ⟨dotProduct_mulVec_self_of_isAlt hQ e₀, a₀ / 2, div_ne_zero ha₀ (by norm_num), by
      rwa [show formPairTransv Qℚ hQ e₀ e₀ (a₀ / 2) = formTransvectionGL Qℚ hQ e₀ a₀ by
        rw [formPairTransv_def, show e₀ + e₀ = (2 : ℚ) • e₀ by module, formTransvectionGL_smul_left,
          formTransvectionGL_mul, formTransvectionGL_mul]; congr 1; ring]⟩
  have hy_Good : ∀ γ ∈ Γℚ,
      let y := (e₀ ⬝ᵥ (Qℚ *ᵥ ((γ : Matrix _ _ ℚ) *ᵥ wA))) • ((γ : Matrix _ _ ℚ) *ᵥ e₀) -
        (e₀ ⬝ᵥ (Qℚ *ᵥ ((γ : Matrix _ _ ℚ) *ᵥ e₀))) • ((γ : Matrix _ _ ℚ) *ᵥ wA)
      y ⬝ᵥ (Qℚ *ᵥ v) ≠ 0 → y ∈ Good := by
    intro γ hγ y hyv
    have hey : e₀ ⬝ᵥ (Qℚ *ᵥ y) = 0 := by
      simp only [y, mulVec_sub, mulVec_smul, dotProduct_sub, dotProduct_smul, smul_eq_mul]; ring
    set r₁ := e₀ ⬝ᵥ (Qℚ *ᵥ ((γ : Matrix _ _ ℚ) *ᵥ wA))
    set r₂ := -(e₀ ⬝ᵥ (Qℚ *ᵥ ((γ : Matrix _ _ ℚ) *ᵥ e₀)))
    set D : ℕ := r₁.den * r₂.den
    have hD_ne : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.mul_pos r₁.pos r₂.pos).ne'
    set p : ℤ := r₁.num * (r₂.den : ℤ); set q : ℤ := r₂.num * (r₁.den : ℤ)
    have hDy : (D : ℚ) • y = (γ : Matrix _ _ ℚ) *ᵥ ((p : ℚ) • e₀ + (q : ℚ) • wA) := by
      have h1 := (div_eq_iff (Nat.cast_ne_zero.mpr r₁.den_nz)).mp (Rat.num_div_den r₁)
      have h2 := (div_eq_iff (Nat.cast_ne_zero.mpr r₂.den_nz)).mp (Rat.num_div_den r₂)
      rw [mulVec_add, mulVec_smul, mulVec_smul, show (p : ℚ) = (D : ℚ) * r₁ by
          simp only [p, D, Int.cast_mul, Int.cast_natCast, Nat.cast_mul, h1]; ring,
        show (q : ℚ) = (D : ℚ) * r₂ by
          simp only [q, D, Int.cast_mul, Int.cast_natCast, Nat.cast_mul, h2]; ring,
        ← smul_smul, ← smul_smul, ← smul_add]; congr 1; simp [y, r₁, r₂, sub_eq_add_neg]
    have hTy : formTransvectionGL Qℚ hQ y ((D : ℚ) ^ 2 * (N₁ : ℚ)) ∈ Γℚ := by
      rw [← formTransvectionGL_smul_left, hDy,
        ← conj_formTransvectionGL_of_mem_formIsometrySubgroup hQ (hΓℚ hγ)]
      exact mul_mem (mul_mem hγ (hplane_transv p q)) (inv_mem hγ)
    have hcomm_y := commutator_formTransvectionGL_formPairTransv_mul hQ hey hev
      ((D : ℚ) ^ 2 * (N₁ : ℚ)) 1 t_u; rw [← hu_eq] at hcomm_y
    exact ⟨hey, clear_central_part hQ hey ha₀
      (mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hD_ne) hN₁_ne) one_ne_zero) hyv)
      _ hZ₀ (hcomm_y ▸ hcomm hTy hu_Γ)⟩
  have hGood_all : ∀ z : Fin (m + m) → ℚ, e₀ ⬝ᵥ (Qℚ *ᵥ z) = 0 → z ∈ Good := by
    by_contra! hnot; obtain ⟨z_out, hz_out_o, hz_out_n⟩ := hnot
    have hGood_lt : Good < (Matrix.toBilin' Qℚ).orthogonal (Submodule.span ℚ {e₀}) := lt_of_le_of_ne
      (fun z hz ↦ LinearMap.BilinForm.mem_orthogonal_iff.mpr fun x hx ↦ by
        obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hx; simp [Matrix.toBilin'_apply', hz.1])
      (fun heq ↦ hz_out_n (heq ▸ LinearMap.BilinForm.mem_orthogonal_iff.mpr fun x hx ↦ by
        obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hx
        simp [Matrix.toBilin'_apply', hz_out_o]))
    have hfin_G := LinearMap.BilinForm.finrank_add_finrank_orthogonal hQ.isRefl Good
    have hfin_e := LinearMap.BilinForm.finrank_add_finrank_orthogonal hQ.isRefl
      (Submodule.span ℚ ({e₀} : Set (Fin (m + m) → ℚ)))
    rw [LinearMap.BilinForm.orthogonal_top_eq_bot hnd, inf_bot_eq, finrank_bot, add_zero]
      at hfin_G hfin_e
    have := Submodule.finrank_lt_finrank_of_lt hGood_lt
    have := finrank_span_singleton (K := ℚ) he_ne
    obtain ⟨ξ, hξ_mem, hξ_not⟩ : ∃ ξ ∈ (Matrix.toBilin' Qℚ).orthogonal Good,
        ξ ∉ Submodule.span ℚ ({e₀} : Set (Fin (m + m) → ℚ)) := by
      by_contra! hsub; have := Submodule.finrank_mono hsub; omega
    have heξ : e₀ ⬝ᵥ (Qℚ *ᵥ ξ) = 0 := by
      simpa [Matrix.toBilin'_apply'] using
        (LinearMap.BilinForm.mem_orthogonal_iff.mp hξ_mem) e₀ he_Good
    obtain ⟨z₁, hz₁_o, hz₁_ξ⟩ : ∃ z₁, e₀ ⬝ᵥ (Qℚ *ᵥ z₁) = 0 ∧ z₁ ⬝ᵥ (Qℚ *ᵥ ξ) ≠ 0 := by
      by_contra! hall
      exact hξ_not ((eq_smul_of_forall_orth_eq_zero hQ_detℚ hef₀ fun y hy ↦ by
        rw [dotProduct_mulVec_antisymm_of_isAlt hQ y ξ, hall y hy, neg_zero]) ▸
          Submodule.smul_mem _ _ (Submodule.subset_span rfl))
    have hfe₀ : f₀ ⬝ᵥ (Qℚ *ᵥ e₀) = 1 := by
      rw [dotProduct_mulVec_antisymm_of_isAlt hQ e₀ f₀, hef₀, neg_neg]
    have hproj : ∀ x, e₀ ⬝ᵥ (Qℚ *ᵥ x) = 0 →
        e₀ ⬝ᵥ (Qℚ *ᵥ (x - (f₀ ⬝ᵥ (Qℚ *ᵥ x)) • e₀)) = 0 ∧
        f₀ ⬝ᵥ (Qℚ *ᵥ (x - (f₀ ⬝ᵥ (Qℚ *ᵥ x)) • e₀)) = 0 := fun x hx ↦
      ⟨by simp [mulVec_sub, mulVec_smul, dotProduct_sub, dotProduct_smul, hx,
          dotProduct_mulVec_self_of_isAlt hQ],
       by simp [mulVec_sub, mulVec_smul, dotProduct_sub, dotProduct_smul, hfe₀]⟩
    set z₁' := z₁ - (f₀ ⬝ᵥ (Qℚ *ᵥ z₁)) • e₀; set z₂' := wA - (f₀ ⬝ᵥ (Qℚ *ᵥ wA)) • e₀
    have hz₁'_o := hproj z₁ hz₁_o; have hz₂'_o := hproj wA heA
    have hz₁'_ξ : z₁' ⬝ᵥ (Qℚ *ᵥ ξ) ≠ 0 := by
      simpa [z₁', sub_dotProduct, smul_dotProduct, heξ] using hz₁_ξ
    have hz₂'_v : z₂' ⬝ᵥ (Qℚ *ᵥ v) ≠ 0 := by
      simpa [z₂', sub_dotProduct, smul_dotProduct, hev] using hwAv
    obtain ⟨z, hze, hzf, hzv, hzξ⟩ : ∃ z, e₀ ⬝ᵥ (Qℚ *ᵥ z) = 0 ∧ f₀ ⬝ᵥ (Qℚ *ᵥ z) = 0 ∧
        z ⬝ᵥ (Qℚ *ᵥ v) ≠ 0 ∧ z ⬝ᵥ (Qℚ *ᵥ ξ) ≠ 0 := by
      by_cases h1 : z₁' ⬝ᵥ (Qℚ *ᵥ v) ≠ 0
      · exact ⟨z₁', hz₁'_o.1, hz₁'_o.2, h1, hz₁'_ξ⟩
      · by_cases h2 : z₂' ⬝ᵥ (Qℚ *ᵥ ξ) ≠ 0
        · exact ⟨z₂', hz₂'_o.1, hz₂'_o.2, hz₂'_v, h2⟩
        · push Not at h1 h2
          exact ⟨z₁' + z₂', by rw [mulVec_add, dotProduct_add, hz₁'_o.1, hz₂'_o.1, add_zero],
            by rw [mulVec_add, dotProduct_add, hz₁'_o.2, hz₂'_o.2, add_zero],
            by rw [add_dotProduct, h1, zero_add]; exact hz₂'_v,
            by rw [add_dotProduct, h2, add_zero]; exact hz₁'_ξ⟩
    have hli_ew : LinearIndependent ℚ ![e₀, wA] := LinearIndependent.pair_iff.mpr fun a b hab ↦ by
      have hdot := congrArg (fun x ↦ x ⬝ᵥ (Qℚ *ᵥ wB)) hab
      have hb0 : b = 0 := (mul_eq_zero.mp (by
        simpa [add_dotProduct, smul_dotProduct, heB] using hdot)).resolve_right hwAB
      subst hb0; simp only [zero_smul, add_zero, smul_eq_zero] at hab
      exact ⟨hab.resolve_right he_ne, rfl⟩
    have hli_fz : LinearIndependent ℚ ![f₀, z] := LinearIndependent.pair_iff.mpr fun a b hab ↦ by
      have ha0 : a = 0 := by
        simpa [mulVec_add, mulVec_smul, dotProduct_add, dotProduct_smul, hef₀, hze] using
          congrArg (fun x ↦ e₀ ⬝ᵥ (Qℚ *ᵥ x)) hab
      subst ha0; simp only [zero_smul, zero_add, smul_eq_zero] at hab
      exact ⟨rfl, hab.resolve_right fun hz0 ↦ hzv (by rw [hz0, zero_dotProduct])⟩
    obtain ⟨g, hg_Sp, hge, hgw⟩ :=
      exists_mem_formIsometrySubgroup_mulVec_pair hm hQ hQ_detℚ hli_ew heA hli_fz hzf
    have heval_y : ∀ (M : Matrix (Fin (m + m)) (Fin (m + m)) ℚ) (u' : Fin (m + m) → ℚ),
        MvPolynomial.eval (fun ij ↦ M ij.1 ij.2)
          (mvOmega Qℚ e₀ e₀ * mvOmega Qℚ u' wA - mvOmega Qℚ e₀ wA * mvOmega Qℚ u' e₀) =
        ((e₀ ⬝ᵥ (Qℚ *ᵥ (M *ᵥ wA))) • (M *ᵥ e₀) - (e₀ ⬝ᵥ (Qℚ *ᵥ (M *ᵥ e₀))) • (M *ᵥ wA)) ⬝ᵥ
          (Qℚ *ᵥ u') := fun M u' ↦ by
      simp only [map_sub, map_mul, eval_mvOmega, sub_dotProduct, smul_dotProduct, smul_eq_mul,
        dotProduct_mulVec_antisymm_of_isAlt hQ u' (M *ᵥ e₀),
        dotProduct_mulVec_antisymm_of_isAlt hQ u' (M *ᵥ wA)]; ring
    obtain ⟨γ, hγ, hPγ⟩ :=
      GeneralLinearGroup.exists_mem_eval_ne_zero_of_isZariskiDenseIn_formIsometrySubgroup hdense
        hg_Sp (P := (mvOmega Qℚ e₀ e₀ * mvOmega Qℚ v wA - mvOmega Qℚ e₀ wA * mvOmega Qℚ v e₀) *
          (mvOmega Qℚ e₀ e₀ * mvOmega Qℚ ξ wA - mvOmega Qℚ e₀ wA * mvOmega Qℚ ξ e₀)) (by
        rw [map_mul, heval_y, heval_y, hge, hgw, hze, hef₀, zero_smul, zero_sub, neg_one_smul,
          neg_neg]; exact mul_ne_zero hzv hzξ)
    rw [map_mul, heval_y, heval_y] at hPγ
    have h0 := (LinearMap.BilinForm.mem_orthogonal_iff.mp hξ_mem) _
      (hy_Good γ hγ (left_ne_zero_of_mul hPγ))
    rw [Matrix.toBilin'_apply'] at h0; exact right_ne_zero_of_mul hPγ h0
  have h0_lt : 0 < m := by omega
  obtain ⟨P₁, hP₁J, hP₁e, _⟩ := exists_gl_symplecticBasis_pair h0_lt hQ hQ_detℚ hef₀
  obtain ⟨P₂, hP₂J, hP₂e, _⟩ := exists_gl_symplecticBasis_pair h0_lt hQ hQ_detℚ (e₀ := f₀)
    (f₀ := -e₀) (by rw [mulVec_neg, dotProduct_neg, dotProduct_mulVec_antisymm_of_isAlt hQ e₀ f₀,
      hef₀, neg_neg])
  have hP21 : ((P₂ * P₁⁻¹ : GL _ ℚ) : Matrix _ _ ℚ) *ᵥ e₀ = f₀ := by
    rw [Units.val_mul, ← hP₁e, mulVec_mulVec, Matrix.mul_assoc, Units.inv_mul, Matrix.mul_one, hP₂e]
  obtain ⟨δ, hδ, hδ_ne⟩ :=
    GeneralLinearGroup.exists_mem_eval_ne_zero_of_isZariskiDenseIn_formIsometrySubgroup hdense
      (mul_inv_mem_formIsometrySubgroup_of_congr hP₁J hP₂J) (P := mvOmega Qℚ e₀ e₀)
      (by rw [eval_mvOmega, hP21, hef₀]; norm_num)
  rw [eval_mvOmega] at hδ_ne
  set s : ℚ := -(e₀ ⬝ᵥ (Qℚ *ᵥ ((δ : Matrix _ _ ℚ) *ᵥ e₀)))⁻¹
  have hs_ne : s ≠ 0 := neg_ne_zero.mpr (inv_ne_zero hδ_ne)
  set f₀' : Fin (m + m) → ℚ := s • ((δ : Matrix (Fin (m + m)) (Fin (m + m)) ℚ) *ᵥ e₀)
  have hef' : e₀ ⬝ᵥ (Qℚ *ᵥ f₀') = -1 := by
    simp only [f₀', s, mulVec_smul, dotProduct_smul, smul_eq_mul, neg_mul, inv_mul_cancel₀ hδ_ne]
  have hδe : (δ : Matrix _ _ ℚ) *ᵥ e₀ = s⁻¹ • f₀' := by simp [f₀', smul_smul, inv_mul_cancel₀ hs_ne]
  obtain ⟨P, hPJ, hPe₀, hPf₀⟩ := exists_gl_symplecticBasis_pair h0_lt hQ hQ_detℚ hef'
  let eB : Fin m → Fin (m + m) → ℚ :=
    fun j ↦ (P : Matrix _ _ ℚ) *ᵥ Pi.single (TauCeti.GLSymplecticFin.inlIdx m j) 1
  let fB : Fin m → Fin (m + m) → ℚ :=
    fun j ↦ (P : Matrix _ _ ℚ) *ᵥ Pi.single (TauCeti.GLSymplecticFin.inrIdx m j) 1
  have heB_orth : ∀ j : Fin m, ⟨0, h0_lt⟩ ≠ j → e₀ ⬝ᵥ (Qℚ *ᵥ eB j) = 0 ∧
      e₀ ⬝ᵥ (Qℚ *ᵥ fB j) = 0 ∧ f₀' ⬝ᵥ (Qℚ *ᵥ eB j) = 0 ∧ f₀' ⬝ᵥ (Qℚ *ᵥ fB j) = 0 := fun j hj ↦ by
    rw [← hPe₀, ← hPf₀]
    exact ⟨dotProduct_mulVec_single_eq_zero_of_congr_JFin hPJ _ _ (JFin_inlIdx_inlIdx _ _),
      dotProduct_mulVec_single_eq_zero_of_congr_JFin hPJ _ _ (JFin_inlIdx_inrIdx hj),
      dotProduct_mulVec_eq_zero_symm_of_isAlt hQ
        (dotProduct_mulVec_single_eq_zero_of_congr_JFin hPJ _ _ (JFin_inlIdx_inrIdx hj.symm)),
      dotProduct_mulVec_single_eq_zero_of_congr_JFin hPJ _ _ (JFin_inrIdx_inrIdx _ _)⟩
  have hTf₀' : formTransvectionGL Qℚ hQ f₀' (s⁻¹ ^ 2 * a₀) ∈ Γℚ := by
    have hconj := conj_formTransvectionGL_of_mem_formIsometrySubgroup hQ (hΓℚ hδ) e₀ a₀
    rw [hδe, formTransvectionGL_smul_left] at hconj
    exact hconj ▸ mul_mem (mul_mem hδ hZ₀) (inv_mem hδ)
  have hneg_pair : ∀ z : Fin (m + m) → ℚ, f₀' ⬝ᵥ (Qℚ *ᵥ z) = 0 →
      ∃ b : ℚ, b ≠ 0 ∧ formPairTransv Qℚ hQ f₀' z b ∈ Γℚ := fun z hz ↦ by
    set δi : Matrix _ _ ℚ := (δ⁻¹ : GL (Fin (m + m)) ℚ).val
    have hδi : (δ : Matrix _ _ ℚ) *ᵥ (δi *ᵥ z) = z := by
      rw [mulVec_mulVec, Units.mul_inv, one_mulVec]
    have hδz : e₀ ⬝ᵥ (Qℚ *ᵥ (δi *ᵥ z)) = 0 := by
      have hiso : ((δ : Matrix _ _ ℚ) *ᵥ e₀) ⬝ᵥ (Qℚ *ᵥ ((δ : Matrix _ _ ℚ) *ᵥ (δi *ᵥ z))) =
          e₀ ⬝ᵥ (Qℚ *ᵥ (δi *ᵥ z)) := by
        rw [dotProduct_mulVec, ← vecMul_transpose, vecMul_vecMul, ← dotProduct_mulVec,
          mulVec_mulVec, GeneralLinearGroup.mem_formIsometrySubgroup_iff.mp (hΓℚ hδ)]
      rw [← hiso, hδi]
      exact (mul_eq_zero.mp (by simpa [f₀', smul_dotProduct, smul_eq_mul] using hz)).resolve_left
        hs_ne
    obtain ⟨b, hb, hPb⟩ := (hGood_all (δi *ᵥ z) hδz).2
    have hconj := conj_formPairTransv_of_mem_formIsometrySubgroup hQ (hΓℚ hδ) e₀ (δi *ᵥ z) b
    rw [hδi, hδe, formPairTransv_smul_left hQ hz] at hconj
    exact ⟨s⁻¹ * b, mul_ne_zero (inv_ne_zero hs_ne) hb,
      hconj ▸ mul_mem (mul_mem hδ hPb) (inv_mem hδ)⟩
  have hq4 : ∀ j : Fin m, ∃ b : Fin 4 → ℚ, (∀ k, b k ≠ 0) ∧ (⟨0, h0_lt⟩ ≠ j →
      formPairTransv Qℚ hQ e₀ (eB j) (b 0) ∈ Γℚ ∧ formPairTransv Qℚ hQ e₀ (fB j) (b 1) ∈ Γℚ ∧
      formPairTransv Qℚ hQ f₀' (eB j) (b 2) ∈ Γℚ ∧ formPairTransv Qℚ hQ f₀' (fB j) (b 3) ∈ Γℚ) := by
    intro j; by_cases hj : ⟨0, h0_lt⟩ ≠ j
    · obtain ⟨o1, o2, o3, o4⟩ := heB_orth j hj
      obtain ⟨b0, hb0, h0⟩ := (hGood_all _ o1).2; obtain ⟨b1, hb1, h1⟩ := (hGood_all _ o2).2
      obtain ⟨b2, hb2, h2⟩ := hneg_pair _ o3; obtain ⟨b3, hb3, h3⟩ := hneg_pair _ o4
      exact ⟨![b0, b1, b2, b3], fun k ↦ by fin_cases k <;> assumption, fun _ ↦ ⟨h0, h1, h2, h3⟩⟩
    · exact ⟨fun _ ↦ 1, fun _ ↦ one_ne_zero, fun h ↦ absurd h hj⟩
  choose b hb hbm using hq4
  set N : ℕ := a₀.num.natAbs * (s⁻¹ ^ 2 * a₀).num.natAbs *
    ∏ j : Fin m, ∏ k : Fin 4, (b j k).num.natAbs
  have hN_pos : 0 < N := Nat.mul_pos (Nat.mul_pos (pos_natAbs_num ha₀)
    (pos_natAbs_num (mul_ne_zero (pow_ne_zero 2 (inv_ne_zero hs_ne)) ha₀)))
    (Finset.prod_pos fun j _ ↦ Finset.prod_pos fun k _ ↦ pos_natAbs_num (hb j k))
  have hdvd : ∀ j k, (b j k).num.natAbs ∣ N := fun j k ↦ dvd_mul_of_dvd_right
    (dvd_trans (Finset.dvd_prod_of_mem _ (Finset.mem_univ k))
      (Finset.dvd_prod_of_mem _ (Finset.mem_univ j))) _
  have hpos_le := posHeisenbergPowerSubgroup_le_comap_of_mem (N := N) hQ P hPJ (H := Γℚ)
    (fun _ ↦ hPe₀.symm ▸ transv_natCast_mem hQ hZ₀ N (dvd_mul_of_dvd_left (dvd_mul_right _ _) _))
    (fun _ j hj ↦ hPe₀.symm ▸ pairTransv_natCast_mem hQ (heB_orth j hj).2.1
      (hbm j hj).2.1 N (hdvd j 1))
    (fun _ j hj ↦ hPe₀.symm ▸ pairTransv_natCast_mem hQ (heB_orth j hj).1
      (hbm j hj).1 N (hdvd j 0))
  have hneg_le := negHeisenbergPowerSubgroup_le_comap_of_mem (N := N) hQ P hPJ (H := Γℚ)
    (fun _ ↦ hPf₀.symm ▸ transv_natCast_mem hQ hTf₀' N (dvd_mul_of_dvd_left (dvd_mul_left _ _) _))
    (fun _ j hj ↦ hPf₀.symm ▸ pairTransv_natCast_mem hQ (heB_orth j hj.symm).2.2.1
      (hbm j hj.symm).2.2.1 N (hdvd j 2))
    (fun _ j hj ↦ hPf₀.symm ▸ pairTransv_natCast_mem hQ (heB_orth j hj).2.2.2
      (hbm j hj).2.2.2 N (hdvd j 3))
  have := TauCeti.GLSymplecticFin.finiteIndex_sup_heisenbergPowerSubgroup hm hN_pos
  exact GeneralLinearGroup.isFormArithmetic_of_rat_conj_finiteIndex hΓ P hPJ
    (Subgroup.finiteIndex_of_le (sup_le hpos_le hneg_le))

end TheoremOneTwo

/-! ### 2. General even-degree transvection-witness arithmeticity (Proposition 1) -/

section PropositionOne

open Matrix.SpecialLinearGroup CongruenceSubgroup
open scoped MatrixGroups

private lemma linearIndependent_rat_of_int {n : ℕ} {u : Fin 3 → Fin n → ℤ}
    (hli : LinearIndependent ℤ u) : LinearIndependent ℚ (fun j i ↦ (u j i : ℚ)) := by
  rw [Fintype.linearIndependent_iff] at hli ⊢; intro a ha j
  set D : ℕ := ∏ k : Fin 3, (a k).den
  have hD : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun k _ ↦ (a k).den_nz)
  let c : Fin 3 → ℤ := fun k ↦ (a k).num * (∏ l ∈ Finset.univ.erase k, (a l).den : ℤ)
  have hc : ∀ k, (c k : ℚ) = (D : ℚ) * a k := fun k ↦ by
    have hprod : (D : ℚ) = ((a k).den : ℚ) * ∏ l ∈ Finset.univ.erase k, ((a l).den : ℚ) := by
      simp only [D, Nat.cast_prod]; exact (Finset.mul_prod_erase _ _ (Finset.mem_univ k)).symm
    have hnum := (div_eq_iff (Nat.cast_ne_zero.mpr (a k).den_nz)).mp (Rat.num_div_den (a k))
    simp only [c, Int.cast_mul, Int.cast_prod, Int.cast_natCast, hprod]
    linear_combination (∏ l ∈ Finset.univ.erase k, ((a l).den : ℚ)) * hnum
  have hsum0 : ∑ k : Fin 3, c k • u k = 0 := by
    ext i; apply Int.cast_injective (α := ℚ); have hi := congrFun ha i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, Int.cast_sum,
      Int.cast_mul, Int.cast_zero, hc, mul_assoc, ← Finset.mul_sum] at hi ⊢
    rw [hi, mul_zero]
  exact (mul_eq_zero.mp ((hc j).symm.trans (by simp [hli c hsum0 j]))).resolve_left hD

private lemma isFormArithmetic_of_three_transvections_eq {n m : ℕ} (hnm : n = m + m) (hm : 2 ≤ m)
    {Q : Matrix (Fin n) (Fin n) ℤ} (hQ_skew : Qᵀ = -Q) (hQ_det : Q.det ≠ 0)
    {Γ : Subgroup (GL (Fin n) ℤ)} (hΓ : Γ ≤ GeneralLinearGroup.formIsometrySubgroup Q)
    (hdense : IsZariskiDenseIn
      (Units.val '' (Γ.map (GeneralLinearGroup.map (Int.castRingHom ℚ)) : Set (GL (Fin n) ℚ)))
      (Units.val '' (GeneralLinearGroup.formIsometrySubgroup (Q.map (Int.castRingHom ℚ)) :
        Set (GL (Fin n) ℚ))))
    {w₁ w₂ w₃ : Fin n → ℚ} (hli : LinearIndependent ℚ ![w₁, w₂, w₃])
    (hw12 : w₁ ⬝ᵥ (Q.map (Int.castRingHom ℚ) *ᵥ w₂) ≠ 0) {c₀ : ℚ} (hc₀ : c₀ ≠ 0)
    (hC₁ : formTransvectionGL (Q.map (Int.castRingHom ℚ)) (isAlt_toBilin'_map_intCast_rat hQ_skew)
      w₁ c₀ ∈ Γ.map (GeneralLinearGroup.map (Int.castRingHom ℚ)))
    (hC₂ : formTransvectionGL (Q.map (Int.castRingHom ℚ)) (isAlt_toBilin'_map_intCast_rat hQ_skew)
      w₂ c₀ ∈ Γ.map (GeneralLinearGroup.map (Int.castRingHom ℚ)))
    (hC₃ : formTransvectionGL (Q.map (Int.castRingHom ℚ)) (isAlt_toBilin'_map_intCast_rat hQ_skew)
      w₃ c₀ ∈ Γ.map (GeneralLinearGroup.map (Int.castRingHom ℚ)))
    {u : GL (Fin n) ℚ} (hu_mem : u ∈ Subgroup.closure
      ({formTransvectionGL (Q.map (Int.castRingHom ℚ))
          (isAlt_toBilin'_map_intCast_rat hQ_skew) w₁ c₀,
        formTransvectionGL (Q.map (Int.castRingHom ℚ))
          (isAlt_toBilin'_map_intCast_rat hQ_skew) w₂ c₀,
        formTransvectionGL (Q.map (Int.castRingHom ℚ))
          (isAlt_toBilin'_map_intCast_rat hQ_skew) w₃ c₀} : Set (GL (Fin n) ℚ)))
    (hu_rad : ∀ w ∈ Submodule.span ℚ ({w₁, w₂, w₃} : Set (Fin n → ℚ)),
      (u : Matrix (Fin n) (Fin n) ℚ) *ᵥ w - w ∈ Submodule.span ℚ
        ({(w₁ ⬝ᵥ (Q.map (Int.castRingHom ℚ) *ᵥ w₂)) • w₃ +
          (w₂ ⬝ᵥ (Q.map (Int.castRingHom ℚ) *ᵥ w₃)) • w₁ +
          (w₃ ⬝ᵥ (Q.map (Int.castRingHom ℚ) *ᵥ w₁)) • w₂} : Set (Fin n → ℚ)))
    (hu_ne : ∃ w ∈ Submodule.span ℚ ({w₁, w₂, w₃} : Set (Fin n → ℚ)),
      (u : Matrix (Fin n) (Fin n) ℚ) *ᵥ w ≠ w) :
    GeneralLinearGroup.IsFormArithmetic Q Γ := by
  subst hnm
  exact isFormArithmetic_of_three_transvections_and_unipotent_radical hm hQ_skew hQ_det hΓ hdense
    hli hw12 hc₀ hc₀ hC₁ hC₂ hC₃ hu_mem hu_rad hu_ne

private lemma closure_preserves_submodule {n : ℕ} {S : Set (GL (Fin n) ℚ)}
    {V : Submodule ℚ (Fin n → ℚ)}
    (hS : ∀ g ∈ S, ∀ w ∈ V, (g : Matrix (Fin n) (Fin n) ℚ) *ᵥ w ∈ V) :
    ∀ h ∈ Subgroup.closure S, ∀ w ∈ V, (h : Matrix (Fin n) (Fin n) ℚ) *ᵥ w ∈ V := by
  intro h hh; induction hh using Subgroup.closure_induction with
  | mem x hx => exact hS x hx
  | one => intro w hw; simpa using hw
  | mul x y _ _ ihx ihy => intro w hw; rw [Units.val_mul, ← mulVec_mulVec]; exact ihx _ (ihy _ hw)
  | inv x _ ihx =>
    intro w hw
    have hle : V.map (x : Matrix (Fin n) (Fin n) ℚ).mulVecLin ≤ V := by
      rintro _ ⟨y, hy, rfl⟩; exact ihx y hy
    obtain ⟨y, hy, hyx⟩ := (Submodule.eq_of_le_of_finrank_eq hle
      (V.equivMapOfInjective (x : Matrix (Fin n) (Fin n) ℚ).mulVecLin
        (mulVec_injective_iff_isUnit.mpr x.isUnit)).finrank_eq.symm).symm ▸ hw
    rwa [show (↑x⁻¹ : Matrix (Fin n) (Fin n) ℚ) *ᵥ w = y by
      rw [← hyx, mulVecLin_apply, mulVec_mulVec, Units.inv_mul, one_mulVec]]

private lemma exists_hecke_unipotent_of_transvections {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℚ}
    (hQ : (Matrix.toBilin' Q).IsAlt) {w₁ w₂ w₃ : Fin n → ℚ}
    (hli : LinearIndependent ℚ ![w₁, w₂, w₃]) {c₀ : ℚ} (hc₀ : c₀ ≠ 0) {c b : ℤ}
    (hc : c.natAbs = 1 ∨ c.natAbs = 2)
    (h12 : c₀ * (w₁ ⬝ᵥ (Q *ᵥ w₂)) = -(c : ℚ)) (h31 : c₀ * (w₃ ⬝ᵥ (Q *ᵥ w₁)) = -(c : ℚ))
    (h23 : c₀ * (w₂ ⬝ᵥ (Q *ᵥ w₃)) = -(b : ℚ)) :
    let C₁ := formTransvectionGL Q hQ w₁ c₀
    let C₂ := formTransvectionGL Q hQ w₂ c₀
    let C₃ := formTransvectionGL Q hQ w₃ c₀
    ∃ u ∈ Subgroup.closure ({C₁, C₂, C₃} : Set (GL (Fin n) ℚ)),
      (∀ w ∈ Submodule.span ℚ ({w₁, w₂, w₃} : Set (Fin n → ℚ)),
        (u : Matrix (Fin n) (Fin n) ℚ) *ᵥ w - w ∈ Submodule.span ℚ
          ({(w₁ ⬝ᵥ (Q *ᵥ w₂)) • w₃ + (w₂ ⬝ᵥ (Q *ᵥ w₃)) • w₁ +
            (w₃ ⬝ᵥ (Q *ᵥ w₁)) • w₂} : Set (Fin n → ℚ))) ∧
      ∃ w ∈ Submodule.span ℚ ({w₁, w₂, w₃} : Set (Fin n → ℚ)),
        (u : Matrix (Fin n) (Fin n) ℚ) *ᵥ w ≠ w := by
  intro C₁ C₂ C₃
  have hc_ne : (c : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (by rcases hc with h | h <;> omega)
  have hw12 : w₁ ⬝ᵥ (Q *ᵥ w₂) ≠ 0 := fun h0 ↦ hc_ne (by rw [h0, mul_zero] at h12; linarith)
  set e₀ := (w₁ ⬝ᵥ (Q *ᵥ w₂)) • w₃ + (w₂ ⬝ᵥ (Q *ᵥ w₃)) • w₁ + (w₃ ⬝ᵥ (Q *ᵥ w₁)) • w₂
  let π : (Fin n → ℚ) →ₗ[ℚ] (Fin 2 → ℚ) :=
    { toFun := fun x ↦ ![-(w₂ ⬝ᵥ (Q *ᵥ x)) / (w₁ ⬝ᵥ (Q *ᵥ w₂)),
        (w₁ ⬝ᵥ (Q *ᵥ x)) / (w₁ ⬝ᵥ (Q *ᵥ w₂))]
      map_add' := fun x y ↦ by ext i; fin_cases i <;> simp [mulVec_add, dotProduct_add] <;> ring
      map_smul' := fun r x ↦ by
        ext i; fin_cases i <;> simp [mulVec_smul, dotProduct_smul, smul_eq_mul] <;> ring }
  have hπ1 : π w₁ = ![1, 0] := by
    ext i; fin_cases i <;>
      simp [π, dotProduct_mulVec_self_of_isAlt hQ,
        dotProduct_mulVec_antisymm_of_isAlt hQ w₁ w₂, div_self hw12]
  have hπ2 : π w₂ = ![0, 1] := by
    ext i; fin_cases i <;> simp [π, dotProduct_mulVec_self_of_isAlt hQ, div_self hw12]
  have hπ3 : π w₃ = ![-(b : ℚ) / (c : ℚ), -1] := by
    ext i; fin_cases i
    · change -(w₂ ⬝ᵥ (Q *ᵥ w₃)) / (w₁ ⬝ᵥ (Q *ᵥ w₂)) = -(b : ℚ) / (c : ℚ)
      rw [div_eq_div_iff hw12 hc_ne]; apply mul_left_cancel₀ hc₀
      linear_combination -(c : ℚ) * h23 + (b : ℚ) * h12
    · change (w₁ ⬝ᵥ (Q *ᵥ w₃)) / (w₁ ⬝ᵥ (Q *ᵥ w₂)) = -1
      rw [div_eq_iff hw12, dotProduct_mulVec_antisymm_of_isAlt hQ w₃ w₁]; apply mul_left_cancel₀ hc₀
      linear_combination -h31 + h12
  have hπ_ker : ∀ w ∈ Submodule.span ℚ ({w₁, w₂, w₃} : Set (Fin n → ℚ)),
      π w = 0 → w ∈ Submodule.span ℚ ({e₀} : Set (Fin n → ℚ)) := fun w hw hπw ↦ by
    rcases Submodule.mem_span_insert.mp hw with ⟨a₁, w', hw', rfl⟩
    rcases Submodule.mem_span_insert.mp hw' with ⟨a₂, w'', hw'', rfl⟩
    obtain ⟨a₃, rfl⟩ := Submodule.mem_span_singleton.mp hw''
    have hdecomp : a₁ • w₁ + (a₂ • w₂ + a₃ • w₃) - (a₃ / (w₁ ⬝ᵥ (Q *ᵥ w₂))) • e₀ =
        (a₁ - a₃ * (w₂ ⬝ᵥ (Q *ᵥ w₃)) / (w₁ ⬝ᵥ (Q *ᵥ w₂))) • w₁ +
        (a₂ - a₃ * (w₃ ⬝ᵥ (Q *ᵥ w₁)) / (w₁ ⬝ᵥ (Q *ᵥ w₂))) • w₂ := by
      ext i; simp only [e₀, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      field_simp [hw12]; ring
    have hπe : π e₀ = 0 := by
      ext i; fin_cases i
      · change -(w₂ ⬝ᵥ (Q *ᵥ e₀)) / (w₁ ⬝ᵥ (Q *ᵥ w₂)) = 0
        rw [show w₂ ⬝ᵥ (Q *ᵥ e₀) = 0 by
          simp only [e₀, mulVec_add, mulVec_smul, dotProduct_add, dotProduct_smul,
            dotProduct_mulVec_self_of_isAlt hQ, dotProduct_mulVec_antisymm_of_isAlt hQ w₁ w₂,
            smul_eq_mul]; ring, neg_zero, zero_div]
      · change (w₁ ⬝ᵥ (Q *ᵥ e₀)) / (w₁ ⬝ᵥ (Q *ᵥ w₂)) = 0
        rw [show w₁ ⬝ᵥ (Q *ᵥ e₀) = 0 by
          simp only [e₀, mulVec_add, mulVec_smul, dotProduct_add, dotProduct_smul,
            dotProduct_mulVec_self_of_isAlt hQ, dotProduct_mulVec_antisymm_of_isAlt hQ w₃ w₁,
            smul_eq_mul]; ring, zero_div]
    have h0 := congrArg π hdecomp
    rw [map_sub, map_smul, hπw, hπe, smul_zero, sub_zero, map_add, map_smul, map_smul, hπ1,
      hπ2] at h0
    have hc1 : a₁ - a₃ * (w₂ ⬝ᵥ (Q *ᵥ w₃)) / (w₁ ⬝ᵥ (Q *ᵥ w₂)) = 0 := by
      simpa using (congrFun h0 0).symm
    have hc2 : a₂ - a₃ * (w₃ ⬝ᵥ (Q *ᵥ w₁)) / (w₁ ⬝ᵥ (Q *ᵥ w₂)) = 0 := by
      simpa using (congrFun h0 1).symm
    rw [hc1, hc2, zero_smul, zero_smul, add_zero, sub_eq_zero] at hdecomp
    rw [hdecomp]; exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
  let φ : SL(2, ℤ) → Matrix (Fin 2) (Fin 2) ℚ := fun A ↦ Matrix.of
    ![![(A 0 0 : ℚ), (c : ℚ) * (A 0 1 : ℚ)], ![(c : ℚ)⁻¹ * (A 1 0 : ℚ), (A 1 1 : ℚ)]]
  have hφ_one : φ 1 = 1 := by ext i j; fin_cases i <;> fin_cases j <;> simp [φ]
  have hφ_mul : ∀ A B, φ (A * B) = φ A * φ B := fun A B ↦ by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [φ, SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two] <;>
      field_simp [hc_ne]
  let S : Subgroup SL(2, ℤ) :=
    { carrier := {A | ∃ g ∈ Subgroup.closure ({C₁, C₂} : Set (GL (Fin n) ℚ)),
        ∀ x : Fin n → ℚ, π ((g : Matrix (Fin n) (Fin n) ℚ) *ᵥ x) = φ A *ᵥ π x}
      one_mem' := ⟨1, one_mem _, fun x ↦ by simp [hφ_one]⟩
      mul_mem' := fun {A B} ⟨g₁, hg₁, h₁⟩ ⟨g₂, hg₂, h₂⟩ ↦ ⟨g₁ * g₂, mul_mem hg₁ hg₂, fun x ↦ by
        rw [Units.val_mul, ← mulVec_mulVec, h₁, h₂, mulVec_mulVec, hφ_mul]⟩
      inv_mem' := fun {A} ⟨g, hg, h⟩ ↦ ⟨g⁻¹, inv_mem hg, fun x ↦ by
        have hx := h ((↑g⁻¹ : Matrix (Fin n) (Fin n) ℚ) *ᵥ x)
        rw [mulVec_mulVec, Units.mul_inv, one_mulVec] at hx
        rw [hx, mulVec_mulVec, ← hφ_mul, inv_mul_cancel, hφ_one, one_mulVec]⟩ }
  have hHecke_le : heckeParabolicSubgroup (c ^ 2) ≤ S := by
    rw [heckeParabolicSubgroup_def, Subgroup.closure_le, Set.pair_subset_iff]
    refine ⟨⟨C₁⁻¹, inv_mem (Subgroup.subset_closure (Or.inl rfl)), fun x ↦ by
        rw [show C₁⁻¹ = formTransvectionGL Q hQ w₁ (-c₀) from formTransvectionGL_inv Q hQ w₁ c₀,
          coe_formTransvectionGL, formTransvection_mulVec, map_add, map_smul, hπ1]
        ext i; fin_cases i
        · simp only [φ, Fin.zero_eta, Fin.isValue, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
            Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply, ModularGroup.coe_T,
            Matrix.cons_val_zero, Matrix.cons_val_one, Int.cast_one, Int.cast_zero, mul_one,
            mul_zero, one_mul]
          change -(w₂ ⬝ᵥ (Q *ᵥ x)) / (w₁ ⬝ᵥ (Q *ᵥ w₂)) + -c₀ * (w₁ ⬝ᵥ (Q *ᵥ x)) =
            -(w₂ ⬝ᵥ (Q *ᵥ x)) / (w₁ ⬝ᵥ (Q *ᵥ w₂)) +
              (c : ℚ) * ((w₁ ⬝ᵥ (Q *ᵥ x)) / (w₁ ⬝ᵥ (Q *ᵥ w₂)))
          field_simp [hw12]; linear_combination -(w₁ ⬝ᵥ (Q *ᵥ x)) * h12
        · simp [φ, Matrix.mulVec, dotProduct, Fin.sum_univ_two]⟩,
      ⟨C₂, Subgroup.subset_closure (Or.inr rfl), fun x ↦ by
        rw [coe_formTransvectionGL, formTransvection_mulVec, map_add, map_smul, hπ2]
        ext i; fin_cases i
        · simp [φ, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
        · simp only [φ, Fin.mk_one, Fin.isValue, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
            Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply, coe_heckeLowerGen,
            Matrix.cons_val_zero, Matrix.cons_val_one, Int.cast_one, Int.cast_pow, mul_one, one_mul]
          change (w₁ ⬝ᵥ (Q *ᵥ x)) / (w₁ ⬝ᵥ (Q *ᵥ w₂)) + c₀ * (w₂ ⬝ᵥ (Q *ᵥ x)) =
            (c : ℚ)⁻¹ * (c : ℚ) ^ 2 * (-(w₂ ⬝ᵥ (Q *ᵥ x)) / (w₁ ⬝ᵥ (Q *ᵥ w₂))) +
              (w₁ ⬝ᵥ (Q *ᵥ x)) / (w₁ ⬝ᵥ (Q *ᵥ w₂))
          field_simp [hc_ne, hw12]; linear_combination (w₂ ⬝ᵥ (Q *ᵥ x)) * h12⟩⟩
  set k : ℕ := c.natAbs ^ 2
  have hk_pos : 0 < k := by rcases hc with h | h <;> simp [k, h]
  have hcsqQ : (c : ℚ) ^ 2 = (k : ℚ) := by
    have : c ^ 2 = (k : ℤ) := by rw [← Int.natAbs_sq c]; simp [k]
    exact_mod_cast this
  let A₃ : SL(2, ℤ) := ⟨Matrix.of ![![1 + (k : ℤ) * b, -(b ^ 2)],
    ![(k : ℤ) ^ 2, 1 - (k : ℤ) * b]], by simp [Matrix.det_fin_two]; ring⟩
  have hA₃_S : A₃ ∈ S := hHecke_le <| by
    rcases hc with h | h
    · have hcsq : c ^ 2 = 1 := by rw [← Int.natAbs_sq c, h]; rfl
      rw [hcsq, heckeParabolicSubgroup_one]; trivial
    · have hcsq : c ^ 2 = 4 := by rw [← Int.natAbs_sq c, h]; rfl
      rw [hcsq, heckeParabolicSubgroup_four]
      exact mem_Gamma1_iff_dvd_lowerRow.mpr ⟨⟨4, by simp [A₃, k, h]⟩, ⟨-b, by simp [A₃, k, h]⟩⟩
  have hA₃_eq : φ A₃ = Matrix.of ![![1 + (k : ℚ) * (b : ℚ), -((k : ℚ) * (b : ℚ) ^ 2 / (c : ℚ))],
      ![(k : ℚ) * (c : ℚ), 1 - (k : ℚ) * (b : ℚ)]] := by
    ext i j; fin_cases i <;> fin_cases j
    · simp [φ, A₃]
    · simp only [φ, A₃, Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Int.cast_neg, Int.cast_pow]
      rw [← hcsqQ]; field_simp [hc_ne]
    · simp only [φ, A₃, Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Int.cast_pow, Int.cast_natCast]
      rw [← hcsqQ]; field_simp [hc_ne]
    · simp [φ, A₃]
  obtain ⟨g, hg_cl, hg_π⟩ := hA₃_S
  have hcl_sub : Subgroup.closure ({C₁, C₂} : Set (GL (Fin n) ℚ)) ≤
      Subgroup.closure ({C₁, C₂, C₃} : Set (GL (Fin n) ℚ)) :=
    Subgroup.closure_mono (by rintro x (rfl | rfl) <;> simp)
  have hW_pres := closure_preserves_submodule (S := {C₁, C₂, C₃})
    (V := Submodule.span ℚ ({w₁, w₂, w₃} : Set (Fin n → ℚ))) (by
      rintro x (rfl | rfl | rfl) w hw <;> rw [coe_formTransvectionGL, formTransvection_mulVec] <;>
        exact Submodule.add_mem _ hw (Submodule.smul_mem _ _ (Submodule.subset_span (by simp))))
  have h12_pres := closure_preserves_submodule (S := {C₁, C₂})
    (V := Submodule.span ℚ ({w₁, w₂} : Set (Fin n → ℚ))) (by
      rintro x (rfl | rfl) w hw <;> rw [coe_formTransvectionGL, formTransvection_mulVec] <;>
        exact Submodule.add_mem _ hw (Submodule.smul_mem _ _ (Submodule.subset_span (by simp))))
  refine ⟨g⁻¹ * C₃ ^ k, mul_mem (inv_mem (hcl_sub hg_cl))
    (pow_mem (Subgroup.subset_closure (by simp)) k), fun w hw ↦ ?_, w₁,
    Submodule.subset_span (by simp), fun hfix ↦ ?_⟩
  · refine hπ_ker _ (Submodule.sub_mem _ (hW_pres _ (mul_mem (inv_mem (hcl_sub hg_cl))
      (pow_mem (Subgroup.subset_closure (by simp)) k)) w hw) hw) ?_
    rw [map_sub, sub_eq_zero, Units.val_mul, ← mulVec_mulVec]
    have hg_inv_π : ∀ x, π ((↑g⁻¹ : Matrix (Fin n) (Fin n) ℚ) *ᵥ x) = φ A₃⁻¹ *ᵥ π x := fun x ↦ by
      have hx := hg_π ((↑g⁻¹ : Matrix (Fin n) (Fin n) ℚ) *ᵥ x)
      rw [mulVec_mulVec, Units.mul_inv, one_mulVec] at hx
      rw [hx, mulVec_mulVec, ← hφ_mul, inv_mul_cancel, hφ_one, one_mulVec]
    have hC3_π : π (((C₃ ^ k : GL (Fin n) ℚ) : Matrix (Fin n) (Fin n) ℚ) *ᵥ w) = φ A₃ *ᵥ π w := by
      have hw3w : c₀ * (w₃ ⬝ᵥ (Q *ᵥ w)) = -(c : ℚ) * π w 0 + (b : ℚ) * π w 1 := by
        obtain ⟨α, hα⟩ := Submodule.mem_span_singleton.mp <|
          hπ_ker (w - (π w 0) • w₁ - (π w 1) • w₂)
            (Submodule.sub_mem _ (Submodule.sub_mem _ hw
              (Submodule.smul_mem _ _ (Submodule.subset_span (by simp))))
              (Submodule.smul_mem _ _ (Submodule.subset_span (by simp))))
            (by ext i; fin_cases i <;> simp [hπ1, hπ2, vecHead, vecTail])
        have hw_eq : w = (π w 0) • w₁ + (π w 1) • w₂ + α • e₀ := by
          ext i; have hi := congrFun hα i
          simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hi ⊢; linarith
        have h3e : w₃ ⬝ᵥ (Q *ᵥ e₀) = 0 := by
          simp only [e₀, mulVec_add, mulVec_smul, dotProduct_add, dotProduct_smul,
            dotProduct_mulVec_self_of_isAlt hQ, dotProduct_mulVec_antisymm_of_isAlt hQ w₂ w₃,
            smul_eq_mul]; ring
        conv_lhs => rw [hw_eq]
        rw [mulVec_add, mulVec_add, mulVec_smul, mulVec_smul, mulVec_smul, dotProduct_add,
          dotProduct_add, dotProduct_smul, dotProduct_smul, dotProduct_smul, h3e, smul_zero,
          add_zero, dotProduct_mulVec_antisymm_of_isAlt hQ w₂ w₃]
        simp only [smul_eq_mul]; linear_combination (π w 0) * h31 - (π w 1) * h23
      rw [formTransvectionGL_pow, coe_formTransvectionGL, formTransvection_mulVec, map_add,
        map_smul, mul_assoc, hw3w, hπ3, hA₃_eq]
      ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      · field_simp [hc_ne]; ring
      · ring
    rw [hg_inv_π, hC3_π, mulVec_mulVec, ← hφ_mul, inv_mul_cancel, hφ_one, one_mulVec]
  · have hC3_mem : (((C₃ ^ k : GL (Fin n) ℚ) : Matrix (Fin n) (Fin n) ℚ) *ᵥ w₁) ∈
        Submodule.span ℚ ({w₁, w₂} : Set (Fin n → ℚ)) := by
      have heq := congrArg ((g : Matrix (Fin n) (Fin n) ℚ) *ᵥ ·) hfix
      rw [Units.val_mul, mulVec_mulVec, ← Matrix.mul_assoc, Units.mul_inv, Matrix.one_mul] at heq
      rw [heq]; exact h12_pres _ hg_cl w₁ (Submodule.subset_span (by simp))
    rw [formTransvectionGL_pow, coe_formTransvectionGL, formTransvection_mulVec, mul_assoc,
      h31] at hC3_mem
    rcases Submodule.mem_span_pair.mp (show ((k : ℚ) * -(c : ℚ)) • w₃ ∈
        Submodule.span ℚ ({w₁, w₂} : Set (Fin n → ℚ)) by
      simpa using Submodule.sub_mem _ hC3_mem (Submodule.subset_span (Or.inl rfl))) with
      ⟨a₁, a₂, ha⟩
    have h0 := (Fintype.linearIndependent_iff.mp hli) ![a₁, a₂, -((k : ℚ) * -(c : ℚ))]
      (by rw [Fin.sum_univ_three]
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
            Matrix.tail_cons, Matrix.head_cons, neg_smul]; rw [ha, add_neg_cancel]) 2
    exact mul_ne_zero (Nat.cast_ne_zero.mpr hk_pos.ne') (neg_ne_zero.mpr hc_ne)
      (neg_eq_zero.mp (by simpa using h0))

/-- **Singh–Venkataramana Proposition 1 (General Even-Degree Transvection-Witness Arithmeticity)**:
if a primitive coprime integral symplectic hypergeometric group `hypergeometricGroup d f g hf0 hg0`
(`d + 1 ≥ 4`, `f(0) = g(0)`) preserving a nonzero integral form `Q` contains an element `γ` whose
action on the reflection vector `v = hypergeometricReflVec d f g hf0` has `|(γ *ᵥ v)_d| ∈ {1, 2}`
and such that `v, γ *ᵥ v, γ⁻¹ *ᵥ v` are linearly independent, then the hypergeometric group is
form-arithmetic relative to `Q`. -/
theorem isFormArithmetic_hypergeometricGroup_of_transvection_witness {d : ℕ} (hd : 4 ≤ d + 1)
    {f g : ℤ[X]}
    (hcop : IsCoprime (f.map (Int.castRingHom ℚ)) (g.map (Int.castRingHom ℚ)))
    (hprim : Polynomial.IsPrimitivePair f g)
    (hf : f.Monic) (hfdeg : f.degree = (d + 1 : ℕ))
    (hg : g.Monic) (hgdeg : g.degree = (d + 1 : ℕ))
    (hf0 : IsUnit (f.coeff 0)) (hg0 : IsUnit (g.coeff 0)) (h0 : f.coeff 0 = g.coeff 0)
    {Q : Matrix (Fin (d + 1)) (Fin (d + 1)) ℤ} (hQ_ne : Q ≠ 0)
    (hQ : hypergeometricGroup d f g hf0 hg0 ≤ GeneralLinearGroup.formIsometrySubgroup Q)
    {γ : GL (Fin (d + 1)) ℤ} (hγ : γ ∈ hypergeometricGroup d f g hf0 hg0)
    (hc : (((γ : Matrix (Fin (d + 1)) (Fin (d + 1)) ℤ) *ᵥ
        hypergeometricReflVec d f g hf0) (Fin.last d)).natAbs = 1 ∨
      (((γ : Matrix (Fin (d + 1)) (Fin (d + 1)) ℤ) *ᵥ
        hypergeometricReflVec d f g hf0) (Fin.last d)).natAbs = 2)
    (hli : LinearIndependent ℤ ![hypergeometricReflVec d f g hf0,
      (γ : Matrix (Fin (d + 1)) (Fin (d + 1)) ℤ) *ᵥ hypergeometricReflVec d f g hf0,
      (↑γ⁻¹ : Matrix (Fin (d + 1)) (Fin (d + 1)) ℤ) *ᵥ hypergeometricReflVec d f g hf0]) :
    GeneralLinearGroup.IsFormArithmetic Q (hypergeometricGroup d f g hf0 hg0) := by
  let φ := Int.castRingHom ℚ; set fℚ := f.map φ; set gℚ := g.map φ; set Qℚ := Q.map φ
  have hfℚ : fℚ.Monic := hf.map φ; have hgℚ : gℚ.Monic := hg.map φ
  have hfℚ_deg : fℚ.degree = (d + 1 : ℕ) := by
    rw [degree_map_eq_of_leadingCoeff_ne_zero _ (by simp [hf.leadingCoeff]), hfdeg]
  have hgℚ_deg : gℚ.degree = (d + 1 : ℕ) := by
    rw [degree_map_eq_of_leadingCoeff_ne_zero _ (by simp [hg.leadingCoeff]), hgdeg]
  have hfℚ0 : IsUnit (fℚ.coeff 0) := coeff_map φ 0 ▸ hf0.map φ
  have hgℚ0 : IsUnit (gℚ.coeff 0) := coeff_map φ 0 ▸ hg0.map φ
  have h0ℚ : fℚ.coeff 0 = gℚ.coeff 0 := by rw [coeff_map, coeff_map, h0]
  have hQ_neℚ : Qℚ ≠ 0 := fun h ↦ hQ_ne <| Matrix.map_injective (Int.cast_injective (α := ℚ))
    (h.trans (Matrix.map_zero φ (map_zero _)).symm)
  have hcomp_map : ∀ {p : ℤ[X]} (hp0 : IsUnit (p.coeff 0)),
      GeneralLinearGroup.map φ (companionGL d p hp0) =
        companionGL d (p.map φ) (coeff_map φ 0 ▸ hp0.map φ) := fun {p} hp0 ↦ Units.ext (by
    rw [coe_companionGL, ← companion_map]; ext i j; exact GeneralLinearGroup.map_apply _ i j _)
  have hΓ_map : (hypergeometricGroup d f g hf0 hg0).map (GeneralLinearGroup.map φ) =
      hypergeometricGroup d fℚ gℚ hfℚ0 hgℚ0 := by
    rw [hypergeometricGroup_def, hypergeometricGroup_def, MonoidHom.map_closure, Set.image_pair,
      hcomp_map hf0, hcomp_map hg0]
  have hQℚ : hypergeometricGroup d fℚ gℚ hfℚ0 hgℚ0 ≤
      GeneralLinearGroup.formIsometrySubgroup Qℚ := by
    rw [← hΓ_map]; rintro _ ⟨g', hg', rfl⟩
    exact GeneralLinearGroup.map_mem_formIsometrySubgroup φ (hQ hg')
  have hQ_skew : Qᵀ = -Q := Matrix.map_injective (f := φ) (Int.cast_injective (α := ℚ)) (by
    dsimp only; rw [Matrix.transpose_map,
      transpose_eq_neg_of_hypergeometricGroup_le_formIsometrySubgroup
        hcop hfℚ hfℚ_deg hgℚ hgℚ_deg hfℚ0 hgℚ0 h0ℚ hQ_neℚ hQℚ, Matrix.map_neg _ (map_neg φ)])
  have hQ_det : Q.det ≠ 0 := fun h0' ↦
    det_ne_zero_of_hypergeometricGroup_le_formIsometrySubgroup
      hcop hfℚ hfℚ_deg hgℚ hgℚ_deg hfℚ0 hgℚ0 hQ_neℚ hQℚ (by
        rw [show Qℚ = φ.mapMatrix Q from rfl, ← RingHom.map_det, h0', map_zero])
  obtain ⟨_, ⟨m, hm_eq⟩, _, _, _⟩ :=
    alternating_and_even_of_hypergeometricGroup_le_formIsometrySubgroup
      hcop hfℚ hfℚ_deg hgℚ hgℚ_deg hfℚ0 hgℚ0 h0ℚ hQ_neℚ hQℚ
  have hQ_alt : (Matrix.toBilin' Qℚ).IsAlt := isAlt_toBilin'_map_intCast_rat hQ_skew
  obtain ⟨c₀, hc₀, hh1_eq⟩ := exists_formTransvectionGL_eq_leveltOne
    hcop hfℚ hfℚ_deg hgℚ hgℚ_deg hfℚ0 hgℚ0 hQ_neℚ hQℚ hQ_alt
  set v := hypergeometricReflVec d f g hf0
  set w₁ : Fin (d + 1) → ℚ := hypergeometricReflVec d fℚ gℚ hfℚ0
  have hw₁_eq : w₁ = fun i ↦ (v i : ℚ) := by
    ext i; refine Fin.lastCases (by rw [show w₁ (Fin.last d) = 0 from
        hypergeometricReflVec_last_of_coeff_zero_eq hfℚ0 h0ℚ, show v (Fin.last d) = 0 from
        hypergeometricReflVec_last_of_coeff_zero_eq hf0 h0, Int.cast_zero])
      (fun j ↦ by rw [show w₁ j.castSucc = gℚ.coeff (j.1 + 1) - fℚ.coeff (j.1 + 1) from
        hypergeometricReflVec_castSucc_of_coeff_zero_eq hfℚ0 h0ℚ j, show v j.castSucc =
        g.coeff (j.1 + 1) - f.coeff (j.1 + 1) from
        hypergeometricReflVec_castSucc_of_coeff_zero_eq hf0 h0 j]; simp [fℚ, gℚ, φ, coeff_map]) i
  set γℚ := GeneralLinearGroup.map φ γ
  have hγℚ_mem : γℚ ∈ hypergeometricGroup d fℚ gℚ hfℚ0 hgℚ0 := by rw [← hΓ_map]; exact ⟨γ, hγ, rfl⟩
  have hγℚ_Sp : γℚ ∈ GeneralLinearGroup.formIsometrySubgroup Qℚ := hQℚ hγℚ_mem
  have hmulVec_cast : ∀ (g' : GL (Fin (d + 1)) ℤ) (x : Fin (d + 1) → ℤ),
      (GeneralLinearGroup.map φ g' : Matrix (Fin (d + 1)) (Fin (d + 1)) ℚ) *ᵥ
        (fun i ↦ (x i : ℚ)) =
        fun i ↦ (((g' : Matrix (Fin (d + 1)) (Fin (d + 1)) ℤ) *ᵥ x) i : ℚ) := fun g' x ↦ by
    ext i; simp [Matrix.mulVec, dotProduct, GeneralLinearGroup.map_apply, φ]
  set w₂ : Fin (d + 1) → ℚ := (γℚ : Matrix _ _ ℚ) *ᵥ w₁
  set w₃ : Fin (d + 1) → ℚ := (↑γℚ⁻¹ : Matrix _ _ ℚ) *ᵥ w₁
  have hw₂_eq : w₂ = fun i ↦ (((γ : Matrix _ _ ℤ) *ᵥ v) i : ℚ) := by
    simpa [w₂, γℚ, hw₁_eq] using hmulVec_cast γ v
  have hw₃_eq : w₃ = fun i ↦ (((↑γ⁻¹ : Matrix _ _ ℤ) *ᵥ v) i : ℚ) := by
    have hinv : γℚ⁻¹ = GeneralLinearGroup.map φ γ⁻¹ := (map_inv _ γ).symm
    simpa [w₃, hinv, hw₁_eq] using hmulVec_cast γ⁻¹ v
  have hliℚ : LinearIndependent ℚ ![w₁, w₂, w₃] := by
    convert linearIndependent_rat_of_int hli using 1; ext j i; fin_cases j
    · exact congrFun hw₁_eq i
    · exact congrFun hw₂_eq i
    · exact congrFun hw₃_eq i
  set c : ℤ := ((γ : Matrix _ _ ℤ) *ᵥ v) (Fin.last d)
  set b : ℤ := ((↑(γ⁻¹ * γ⁻¹) : Matrix _ _ ℤ) *ᵥ v) (Fin.last d)
  have hc_ne : (c : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (by rcases hc with h | h <;> omega)
  have hw₁_ne : w₁ ≠ 0 := fun h0' ↦ hc_ne (by
    have := congrFun hw₂_eq (Fin.last d)
    simp only [w₂, h0', mulVec_zero, Pi.zero_apply] at this; exact this.symm)
  have hpair_last : ∀ x : Fin (d + 1) → ℚ, c₀ * (w₁ ⬝ᵥ (Qℚ *ᵥ x)) = -(x (Fin.last d)) := fun x ↦ by
    have hact := congrArg (· *ᵥ x) (congrArg Units.val hh1_eq)
    rw [coe_leveltOne_eq_one_sub_vecMulVec, sub_mulVec, one_mulVec, vecMulVec_mulVec,
      single_dotProduct, one_mul, op_smul_eq_smul, coe_formTransvectionGL, formTransvection_mulVec,
      sub_eq_add_neg, ← neg_smul] at hact
    exact smul_left_injective ℚ hw₁_ne (add_left_cancel hact.symm)
  have h12 : c₀ * (w₁ ⬝ᵥ (Qℚ *ᵥ w₂)) = -(c : ℚ) := by rw [hpair_last, congrFun hw₂_eq (Fin.last d)]
  have h31 : c₀ * (w₃ ⬝ᵥ (Qℚ *ᵥ w₁)) = -(c : ℚ) := by
    have htr := GeneralLinearGroup.transpose_mul_eq_mul_inv_of_mem_formIsometrySubgroup
      (inv_mem hγℚ_Sp); rw [inv_inv] at htr
    rwa [show w₃ ⬝ᵥ (Qℚ *ᵥ w₁) = w₁ ⬝ᵥ (Qℚ *ᵥ w₂) by
      rw [dotProduct_mulVec, vecMul_mulVec, htr, ← dotProduct_mulVec, ← mulVec_mulVec]]
  have h23 : c₀ * (w₂ ⬝ᵥ (Qℚ *ᵥ w₃)) = -(b : ℚ) := by
    have htr := GeneralLinearGroup.transpose_mul_eq_mul_inv_of_mem_formIsometrySubgroup hγℚ_Sp
    rw [show w₂ ⬝ᵥ (Qℚ *ᵥ w₃) = w₁ ⬝ᵥ (Qℚ *ᵥ ((↑(γℚ⁻¹ * γℚ⁻¹) : Matrix _ _ ℚ) *ᵥ w₁)) by
      rw [dotProduct_mulVec, vecMul_mulVec, htr, ← dotProduct_mulVec, ← mulVec_mulVec,
        Units.val_mul, ← mulVec_mulVec], hpair_last]
    congr 1; rw [show γℚ⁻¹ * γℚ⁻¹ = GeneralLinearGroup.map φ (γ⁻¹ * γ⁻¹) by rw [map_mul, map_inv],
      hw₁_eq]; exact congrFun (hmulVec_cast (γ⁻¹ * γ⁻¹) v) (Fin.last d)
  have hC₁ : formTransvectionGL Qℚ hQ_alt w₁ c₀ ∈
      (hypergeometricGroup d f g hf0 hg0).map (GeneralLinearGroup.map φ) := by
    rw [hΓ_map, ← hh1_eq]; exact leveltOne_mem_hypergeometricGroup d fℚ gℚ hfℚ0 hgℚ0
  have hC₂ : formTransvectionGL Qℚ hQ_alt w₂ c₀ ∈
      (hypergeometricGroup d f g hf0 hg0).map (GeneralLinearGroup.map φ) := by
    rw [← conj_formTransvectionGL_of_mem_formIsometrySubgroup hQ_alt hγℚ_Sp w₁ c₀, hΓ_map]
    rw [hΓ_map] at hC₁; exact mul_mem (mul_mem hγℚ_mem hC₁) (inv_mem hγℚ_mem)
  have hC₃ : formTransvectionGL Qℚ hQ_alt w₃ c₀ ∈
      (hypergeometricGroup d f g hf0 hg0).map (GeneralLinearGroup.map φ) := by
    rw [← conj_formTransvectionGL_of_mem_formIsometrySubgroup hQ_alt (inv_mem hγℚ_Sp) w₁ c₀, hΓ_map]
    rw [hΓ_map] at hC₁; exact mul_mem (mul_mem (inv_mem hγℚ_mem) hC₁) (by simpa using hγℚ_mem)
  obtain ⟨u, hu_mem, hu_rad, hu_ne⟩ :=
    exists_hecke_unipotent_of_transvections hQ_alt hliℚ hc₀ hc h12 h31 h23
  have hdense := isZariskiDenseIn_formIsometrySubgroup_rat_of_int
    hcop hprim hf hfdeg hg hgdeg hf0 hg0 h0 hQ_ne hQ
  rw [← hΓ_map] at hdense
  exact isFormArithmetic_of_three_transvections_eq hm_eq (by omega) hQ_skew hQ_det hQ hdense hliℚ
    (fun h0' ↦ hc_ne (by rw [h0', mul_zero] at h12; linarith)) hc₀ hC₁ hC₂ hC₃ hu_mem hu_rad hu_ne

end PropositionOne

/-! ### 3. Singh–Venkataramana Lemma 4.2, Theorem 1.1, and degree-4 witness -/

section TheoremOneOne

/-- **Singh–Venkataramana Lemma 4.2**: for a primitive coprime monic sign-reciprocal pair `f, g`
of degree `d + 1 ≥ 4` with `f(0) = g(0)` and `|(f - g).leadingCoeff| ≤ 2`, the companion power
`γ = companionGL d f hf0 ^ (d + 1 - (f - g).natDegree)` satisfies `|(γ *ᵥ v)_d| ∈ {1, 2}` and
linear independence of `v, γ *ᵥ v, γ⁻¹ *ᵥ v`. -/
theorem exists_pow_witness_of_isSignReciprocal {d : ℕ} (hd : 4 ≤ d + 1) {f g : ℤ[X]}
    (hcop : IsCoprime (f.map (Int.castRingHom ℚ)) (g.map (Int.castRingHom ℚ)))
    (hprim : Polynomial.IsPrimitivePair f g)
    (hf : f.Monic) (hfdeg : f.degree = (d + 1 : ℕ))
    (hg : g.Monic) (hgdeg : g.degree = (d + 1 : ℕ))
    (hf0 : IsUnit (f.coeff 0)) (h0 : f.coeff 0 = g.coeff 0)
    (hfsr : ∃ εf : ℤ, f.IsSignReciprocal (d + 1) εf)
    (hgsr : ∃ εg : ℤ, g.IsSignReciprocal (d + 1) εg)
    (hlc : (f - g).leadingCoeff.natAbs ≤ 2) :
    ∃ k : ℕ, 1 ≤ k ∧
      let γ := companionGL d f hf0 ^ k
      let v := hypergeometricReflVec d f g hf0
      ((((γ : Matrix (Fin (d + 1)) (Fin (d + 1)) ℤ) *ᵥ v) (Fin.last d)).natAbs = 1 ∨
        (((γ : Matrix (Fin (d + 1)) (Fin (d + 1)) ℤ) *ᵥ v) (Fin.last d)).natAbs = 2) ∧
      LinearIndependent ℤ ![v, (γ : Matrix (Fin (d + 1)) (Fin (d + 1)) ℤ) *ᵥ v,
        (↑γ⁻¹ : Matrix (Fin (d + 1)) (Fin (d + 1)) ℤ) *ᵥ v] := by
  let φ := Int.castRingHom ℚ; set fℚ := f.map φ; set gℚ := g.map φ; set p := f - g
  have hfℚ : fℚ.Monic := hf.map φ
  have hfℚ_deg : fℚ.degree = (d + 1 : ℕ) := by
    rw [degree_map_eq_of_leadingCoeff_ne_zero _ (by simp [hf.leadingCoeff]), hfdeg]
  have hf_top : f.coeff (d + 1) = 1 := natDegree_eq_of_degree_eq_some hfdeg ▸ hf.coeff_natDegree
  have hg_top : g.coeff (d + 1) = 1 := natDegree_eq_of_degree_eq_some hgdeg ▸ hg.coeff_natDegree
  have hp_ne : p ≠ 0 := fun hp0 ↦ by
    have hfg : fℚ = gℚ := by
      rw [← sub_eq_zero, ← Polynomial.map_sub, show f - g = 0 from hp0, Polynomial.map_zero]
    exact Nat.succ_ne_zero d <| WithBot.coe_inj.mp <|
      hfℚ_deg.symm.trans (degree_eq_zero_of_isUnit (isCoprime_self.mp (hfg ▸ hcop)))
  obtain ⟨εf, hfsr⟩ := hfsr; obtain ⟨εg, hgsr⟩ := hgsr
  have hp_sr : ∀ i ≤ d + 1, p.coeff (d + 1 - i) = f.coeff 0 * p.coeff i := fun i hi ↦ by
    simp only [p, coeff_sub, hfsr.coeff_sub hi, hgsr.coeff_sub hi,
      ← hfsr.coeff_zero_eq hf_top, ← hgsr.coeff_zero_eq hg_top, h0, mul_sub]
  have hp_deg_le : p.natDegree ≤ d + 1 :=
    natDegree_le_iff_degree_le.mpr ((degree_sub_le f g).trans (max_le hfdeg.le hgdeg.le))
  have hp_top0 : p.coeff (d + 1) = 0 := by simp [p, hf_top, hg_top]
  have hp_lt : p.natDegree < d + 1 := lt_of_le_of_ne hp_deg_le fun h ↦
    leadingCoeff_ne_zero.mpr hp_ne (by rw [← coeff_natDegree, h, hp_top0])
  set k : ℕ := d + 1 - p.natDegree
  have hp_low0 : ∀ j < k, p.coeff j = 0 := fun j hj ↦ by
    have hsym := hp_sr j (by omega)
    rw [coeff_eq_zero_of_natDegree_lt (by omega)] at hsym
    exact (mul_eq_zero.mp hsym.symm).resolve_left hf0.ne_zero
  have h2k : 2 * k ≤ d + 1 := by
    have : k ≤ p.natDegree := le_natDegree_of_ne_zero fun h0' ↦ leadingCoeff_ne_zero.mpr hp_ne (by
      have hsym := hp_sr k (by omega); rw [h0', mul_zero] at hsym
      rwa [← coeff_natDegree, show p.natDegree = d + 1 - k by omega])
    omega
  set v := hypergeometricReflVec d f g hf0
  have hv_apply : ∀ i : Fin (d + 1), v i = -p.coeff (i.1 + 1) := fun i ↦
    Fin.lastCases (by rw [show v (Fin.last d) = 0 from
        hypergeometricReflVec_last_of_coeff_zero_eq hf0 h0, Fin.val_last, hp_top0, neg_zero])
      (fun j ↦ by rw [show v j.castSucc = g.coeff (j.1 + 1) - f.coeff (j.1 + 1) from
        hypergeometricReflVec_castSucc_of_coeff_zero_eq hf0 h0 j]; simp [p]) i
  have hshift : ∀ r ≤ k, ∀ i : Fin (d + 1),
      ((companion (d + 1) f ^ r) *ᵥ v) i = if r ≤ i.1 then -p.coeff (i.1 - r + 1) else 0 := by
    intro r; induction r with
    | zero => intro _ i; simp [hv_apply]
    | succ r ih =>
      intro hr i
      have hlast : ((companion (d + 1) f ^ r) *ᵥ v) (Fin.last d) = 0 := by
        rw [ih (by omega) (Fin.last d), Fin.val_last, ite_eq_left (by omega),
          coeff_eq_zero_of_natDegree_lt (by omega), neg_zero]
      rw [pow_succ', ← mulVec_mulVec]
      refine Fin.cases (by rw [companion_mulVec_zero_of_last_eq_zero f hlast, Fin.val_zero,
          ite_eq_right (by omega)])
        (fun j ↦ by rw [companion_mulVec_succ_of_last_eq_zero f hlast j, ih (by omega) j.castSucc]
                    simp only [Fin.val_castSucc, Fin.val_succ, Nat.succ_le_succ_iff,
                      Nat.succ_sub_succ_eq_sub]) i
  refine ⟨k, by omega, ?_, ?_⟩
  · have hlast : (((companionGL d f hf0 ^ k : GL (Fin (d + 1)) ℤ) : Matrix _ _ ℤ) *ᵥ v)
        (Fin.last d) = -p.leadingCoeff := by
      rw [Units.val_pow_eq_pow_val, coe_companionGL, hshift k le_rfl (Fin.last d), Fin.val_last,
        ite_eq_left (by omega), show d - k + 1 = p.natDegree by omega, coeff_natDegree]
    rw [hlast, Int.natAbs_neg]
    have := Int.natAbs_pos.mpr (leadingCoeff_ne_zero.mpr hp_ne); omega
  · rw [Fintype.linearIndependent_iff]; intro a ha
    set γ := companionGL d f hf0 ^ k; set Aℚ := companion (d + 1) fℚ
    set q : ℚ[X] := C (a 2 : ℚ) + C (a 0 : ℚ) * X ^ k + C (a 1 : ℚ) * X ^ (2 * k)
    set r : ℚ[X] := -(p.map φ).divX
    have hmul : a 2 • v + a 0 • ((γ : Matrix _ _ ℤ) *ᵥ v) +
        a 1 • (((γ ^ 2 : GL (Fin (d + 1)) ℤ) : Matrix _ _ ℤ) *ᵥ v) = 0 := by
      have h1 := congrArg ((γ : Matrix (Fin (d + 1)) (Fin (d + 1)) ℤ) *ᵥ ·) ha
      rw [Fin.sum_univ_three, mulVec_add, mulVec_add, mulVec_smul, mulVec_smul, mulVec_smul,
        mulVec_zero] at h1
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.tail_cons, Matrix.head_cons, mulVec_mulVec, Units.mul_inv, one_mulVec,
        ← sq, ← Units.val_pow_eq_pow_val] at h1
      convert h1 using 1; abel
    have hr_deg : r.degree < (d + 1 : ℕ) :=
      (degree_le_natDegree.trans <| WithBot.coe_le_coe.mpr <|
        natDegree_le_iff_coeff_eq_zero.mpr fun m hm ↦ by
          simp only [r, coeff_neg, coeff_divX, coeff_map, φ, Int.coe_castRingHom]
          rw [coeff_eq_zero_of_natDegree_lt (by omega), Int.cast_zero, neg_zero]).trans_lt
        (WithBot.coe_lt_coe.mpr (Nat.lt_succ_self d))
    have hpow_cast : ∀ m : ℕ, (fun i : Fin (d + 1) ↦ (((companion (d + 1) f ^ m) *ᵥ v) i : ℚ)) =
        (Aℚ ^ m) *ᵥ (fun i ↦ (v i : ℚ)) := fun m ↦ by
      have hmap : (companion (d + 1) f ^ m).map φ = Aℚ ^ m := by
        rw [← RingHom.mapMatrix_apply, map_pow, RingHom.mapMatrix_apply, companion_map]
      ext i; rw [← hmap]; simp [Matrix.mulVec, dotProduct, φ]
    have hq_v : Polynomial.aeval Aℚ q *ᵥ (fun i ↦ (v i : ℚ)) = 0 := by
      simp only [q, map_add, map_mul, map_pow, aeval_C, aeval_X, Algebra.algebraMap_eq_smul_one,
        smul_mul_assoc, Matrix.one_mul, add_mulVec, smul_mulVec, one_mulVec]
      ext i; have hi := congrFun hmul i
      have hγ1 : (γ : Matrix _ _ ℤ) = companion (d + 1) f ^ k := by simp [γ]
      have hγ2 : ((γ ^ 2 : GL _ ℤ) : Matrix _ _ ℤ) = companion (d + 1) f ^ (2 * k) := by
        rw [Units.val_pow_eq_pow_val, hγ1, ← pow_mul, mul_comm]
      rw [hγ1, hγ2] at hi
      have hcast := congrArg (Int.cast (R := ℚ)) hi
      simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul, Int.cast_add,
        Int.cast_mul, Int.cast_zero] at hcast ⊢
      rwa [← congrFun (hpow_cast k) i, ← congrFun (hpow_cast (2 * k)) i]
    have hqr_zero : Polynomial.aeval Aℚ (q * r) = 0 := by
      have hvℚ : (fun i : Fin (d + 1) ↦ (v i : ℚ)) = Polynomial.aeval Aℚ r *ᵥ Pi.single 0 1 := by
        ext i; rw [aeval_companion_mulVec_single_zero_of_degree_lt fℚ hr_deg i, hv_apply]
        simp [r, coeff_divX, coeff_map, φ]
      have h0e : Polynomial.aeval Aℚ (q * r) *ᵥ Pi.single 0 1 = 0 := by
        rw [map_mul, ← mulVec_mulVec, ← hvℚ, hq_v]
      ext i j; obtain ⟨s, hs⟩ := surjective_aeval_companion_mulVec_single_zero d fℚ (Pi.single j 1)
      have hall : Polynomial.aeval Aℚ (q * r) *ᵥ Pi.single j 1 = 0 := by
        rw [← hs, mulVec_mulVec, ← map_mul, mul_comm (q * r) s, map_mul, ← mulVec_mulVec, h0e,
          mulVec_zero]
      simpa [mulVec_single_one] using congrFun hall i
    have hcop_r : IsCoprime fℚ r := by
      obtain ⟨u₁, v₁, huv⟩ := hcop
      have hXr : X * (-r) = fℚ - gℚ := by
        have hp0 : (p.map φ).coeff 0 = 0 := by simp [p, φ, h0]
        rw [neg_neg, ← add_zero (X * (p.map φ).divX), ← C_0, ← hp0, X_mul_divX_add,
          Polynomial.map_sub]
      exact ⟨u₁ + v₁, v₁ * X, by linear_combination huv - v₁ * hXr⟩
    have hf_dvd_q : fℚ ∣ q := hcop_r.dvd_of_dvd_mul_right
      ((aeval_companion_eq_zero_iff_dvd hfℚ hfℚ_deg (q * r)).mp hqr_zero)
    have hq_coeff : ∀ j : ℕ, q.coeff j = (if j = 0 then (a 2 : ℚ) else 0) +
        (if j = k then (a 0 : ℚ) else 0) + (if j = 2 * k then (a 1 : ℚ) else 0) := fun j ↦ by
      simp only [q, coeff_add, coeff_C, coeff_C_mul_X_pow]
    have hq_zero : q = 0 := by
      by_contra hq_ne; obtain ⟨s, hs⟩ := hf_dvd_q
      have hs_ne : s ≠ 0 := fun h ↦ hq_ne (by rw [hs, h, mul_zero])
      have hq_deg : q.natDegree ≤ 2 * k := natDegree_le_iff_coeff_eq_zero.mpr fun m hm ↦ by
        simp [hq_coeff, show m ≠ 0 by omega, show m ≠ k by omega, show m ≠ 2 * k by omega]
      have hfn : fℚ.natDegree = d + 1 := natDegree_eq_of_degree_eq_some hfℚ_deg
      have hmul_deg : q.natDegree = fℚ.natDegree + s.natDegree := by
        rw [hs, natDegree_mul hfℚ.ne_zero hs_ne]
      have hsC : s = C (s.coeff 0) := eq_C_of_natDegree_eq_zero (by omega)
      have hs_c_ne : s.coeff 0 ≠ 0 := fun h ↦ hs_ne (by rw [hsC, h, map_zero])
      obtain ⟨j, hjk, hfg_j⟩ :=
        (Polynomial.isPrimitivePair_iff_exists_coeff_ne_zero.mp hprim) k (by omega)
      have hqj0 : q.coeff j = 0 := by
        simp [hq_coeff, show j ≠ 0 from fun h ↦ hjk (h ▸ dvd_zero k),
          show j ≠ k from fun h ↦ hjk (h ▸ dvd_refl k),
          show j ≠ 2 * k from fun h ↦ hjk (h ▸ dvd_mul_left k 2)]
      have hfj0 : f.coeff j = 0 := Int.cast_injective (α := ℚ) <| by
        have h1 : fℚ.coeff j * s.coeff 0 = 0 := by
          rw [← hqj0, hs, hsC, coeff_mul_C, coeff_C_zero]
        simpa [fℚ, φ, coeff_map] using (mul_eq_zero.mp h1).resolve_right hs_c_ne
      have hpj0 : p.coeff j = 0 := by
        rcases lt_trichotomy j k with hlt | rfl | hgt
        · exact hp_low0 j hlt
        · exact absurd (dvd_refl k) hjk
        · exact coeff_eq_zero_of_natDegree_lt (by omega)
      have hgj0 : g.coeff j = 0 := by
        rw [show p.coeff j = f.coeff j - g.coeff j from coeff_sub f g j, hfj0] at hpj0; linarith
      exact hfg_j.elim (fun h ↦ h hfj0) (fun h ↦ h hgj0)
    intro j; apply Int.cast_injective (α := ℚ); fin_cases j
    · have h := congrArg (fun r : ℚ[X] ↦ r.coeff k) hq_zero
      rw [hq_coeff, coeff_zero, ite_eq_right (by omega), ite_eq_left rfl,
        ite_eq_right (by omega)] at h; simpa using h
    · have h := congrArg (fun r : ℚ[X] ↦ r.coeff (2 * k)) hq_zero
      rw [hq_coeff, coeff_zero, ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_left rfl] at h; simpa using h
    · have h := congrArg (fun r : ℚ[X] ↦ r.coeff 0) hq_zero
      rw [hq_coeff, coeff_zero, ite_eq_left rfl, ite_eq_right (by omega),
        ite_eq_right (by omega)] at h; simpa using h

/-- **Singh–Venkataramana Theorem 1.1**: every primitive coprime monic sign-reciprocal symplectic
hypergeometric group `hypergeometricGroup d f g hf0 hg0` (`d + 1 ≥ 4`, `f(0) = g(0)`) with
`|(f - g).leadingCoeff| ≤ 2` is form-arithmetic relative to any nonzero invariant integral
form `Q`. -/
theorem isFormArithmetic_hypergeometricGroup_of_leadingCoeff_sub_le_two {d : ℕ} (hd : 4 ≤ d + 1)
    {f g : ℤ[X]}
    (hcop : IsCoprime (f.map (Int.castRingHom ℚ)) (g.map (Int.castRingHom ℚ)))
    (hprim : Polynomial.IsPrimitivePair f g)
    (hf : f.Monic) (hfdeg : f.degree = (d + 1 : ℕ))
    (hg : g.Monic) (hgdeg : g.degree = (d + 1 : ℕ))
    (hf0 : IsUnit (f.coeff 0)) (hg0 : IsUnit (g.coeff 0)) (h0 : f.coeff 0 = g.coeff 0)
    (hfsr : ∃ εf : ℤ, f.IsSignReciprocal (d + 1) εf)
    (hgsr : ∃ εg : ℤ, g.IsSignReciprocal (d + 1) εg)
    (hlc : (f - g).leadingCoeff.natAbs ≤ 2)
    {Q : Matrix (Fin (d + 1)) (Fin (d + 1)) ℤ} (hQ_ne : Q ≠ 0)
    (hQ : hypergeometricGroup d f g hf0 hg0 ≤ GeneralLinearGroup.formIsometrySubgroup Q) :
    GeneralLinearGroup.IsFormArithmetic Q (hypergeometricGroup d f g hf0 hg0) := by
  obtain ⟨k, _, hc, hli⟩ := exists_pow_witness_of_isSignReciprocal hd hcop hprim hf hfdeg hg hgdeg
    hf0 h0 hfsr hgsr hlc
  exact isFormArithmetic_hypergeometricGroup_of_transvection_witness hd hcop hprim hf hfdeg hg hgdeg
    hf0 hg0 h0 hQ_ne hQ
    (pow_mem (companionGL_left_mem_hypergeometricGroup d f g hf0 hg0) k) hc hli

/-- Concrete degree-$4$ arithmeticity witness for the hypergeometric group
$\mathcal{H}_4\bigl((X^2 + X + 1)^2, (X^2 + 1)^2\bigr) \le \mathrm{GL}_4(\mathbb{Z})$: there exists
a nondegenerate alternating integral form $Q$ with respect to which the group is form-arithmetic. -/
theorem exists_isFormArithmetic_hypergeometricGroup_phi3sq_phi4sq :
    ∃ (hf0 : IsUnit (((X ^ 2 + X + 1 : ℤ[X]) ^ 2).coeff 0))
      (hg0 : IsUnit (((X ^ 2 + 1 : ℤ[X]) ^ 2).coeff 0))
      (Q : Matrix (Fin 4) (Fin 4) ℤ),
      Q.det ≠ 0 ∧ Qᵀ = -Q ∧
        GeneralLinearGroup.IsFormArithmetic Q
          (hypergeometricGroup 3 ((X ^ 2 + X + 1 : ℤ[X]) ^ 2)
            ((X ^ 2 + 1 : ℤ[X]) ^ 2) hf0 hg0) := by
  set f : ℤ[X] := (X ^ 2 + X + 1) ^ 2; set g : ℤ[X] := (X ^ 2 + 1) ^ 2
  have hf_exp : f = X ^ 4 + C 2 * X ^ 3 + C 3 * X ^ 2 + C 2 * X + 1 := by
    simp only [f, map_ofNat]; ring
  have hg_exp : g = X ^ 4 + C 2 * X ^ 2 + 1 := by simp only [g, map_ofNat]; ring
  have hsub_exp : f - g = C 2 * X ^ 3 + X ^ 2 + C 2 * X := by
    rw [hf_exp, hg_exp]; simp only [map_ofNat]; ring
  have hdeg_lt : (X + 1 : ℤ[X]).degree < (X ^ 2 : ℤ[X]).degree :=
    (degree_add_le _ _).trans_lt <| max_lt (by rw [degree_X, degree_X_pow]; decide)
      (by rw [degree_one, degree_X_pow]; decide)
  have hf_m : f.Monic := Monic.pow (by rw [add_assoc]; exact (monic_X_pow 2).add_of_left hdeg_lt) 2
  have hg_m : g.Monic :=
    Monic.pow ((monic_X_pow 2).add_of_left (by rw [degree_one, degree_X_pow]; decide)) 2
  have hf_deg : f.degree = (3 + 1 : ℕ) := by
    rw [show f = (X ^ 2 + X + 1) ^ 2 from rfl, degree_pow, add_assoc,
      degree_add_eq_left_of_degree_lt hdeg_lt, degree_X_pow]; rfl
  have hg_deg : g.degree = (3 + 1 : ℕ) := by
    rw [show g = (X ^ 2 + 1) ^ 2 from rfl, degree_pow,
      degree_add_eq_left_of_degree_lt (by rw [degree_one, degree_X_pow]; decide), degree_X_pow]; rfl
  have hf_c0 : f.coeff 0 = 1 := by rw [hf_exp]; simp [coeff_X_pow]
  have hg_c0 : g.coeff 0 = 1 := by rw [hg_exp]; simp [coeff_X_pow]
  have hf0 : IsUnit (f.coeff 0) := hf_c0 ▸ isUnit_one
  have hg0 : IsUnit (g.coeff 0) := hg_c0 ▸ isUnit_one
  have hfsr : f.IsSignReciprocal 4 1 := Polynomial.isSignReciprocal_iff_coeff.mpr
    ⟨fun k hk ↦ coeff_eq_zero_of_degree_lt (hf_deg.trans_lt (WithBot.coe_lt_coe.mpr hk)),
     fun i hi ↦ by interval_cases i <;> simp [hf_exp, coeff_X_pow, coeff_X, coeff_one]⟩
  have hgsr : g.IsSignReciprocal 4 1 := Polynomial.isSignReciprocal_iff_coeff.mpr
    ⟨fun k hk ↦ coeff_eq_zero_of_degree_lt (hg_deg.trans_lt (WithBot.coe_lt_coe.mpr hk)),
     fun i hi ↦ by interval_cases i <;> simp [hg_exp, coeff_X_pow, coeff_one]⟩
  have hcop : IsCoprime (f.map (Int.castRingHom ℚ)) (g.map (Int.castRingHom ℚ)) := by
    rw [show f.map (Int.castRingHom ℚ) = (X ^ 2 + X + 1 : ℚ[X]) ^ 2 by simp [f],
      show g.map (Int.castRingHom ℚ) = (X ^ 2 + 1 : ℚ[X]) ^ 2 by simp [g]]
    exact IsCoprime.pow (⟨-X, X + 1, by ring⟩ : IsCoprime (X ^ 2 + X + 1 : ℚ[X]) (X ^ 2 + 1 : ℚ[X]))
  have hprim : Polynomial.IsPrimitivePair f g :=
    Polynomial.isPrimitivePair_iff_exists_coeff_ne_zero.mpr fun k hk ↦
      ⟨1, Nat.not_dvd_of_pos_of_lt one_pos (by omega),
        Or.inl (by rw [hf_exp]; simp [coeff_X_pow, coeff_one])⟩
  have hlc : (f - g).leadingCoeff.natAbs ≤ 2 := by
    have hnd : (f - g).natDegree = 3 := le_antisymm
      (natDegree_le_iff_coeff_eq_zero.mpr fun m hm ↦ by
        rw [hsub_exp]
        simp [coeff_X_pow, coeff_X, show m ≠ 3 by omega, show m ≠ 2 by omega, show 1 ≠ m by omega])
      (le_natDegree_of_ne_zero (by rw [hsub_exp]; simp [coeff_X_pow, coeff_X]))
    rw [← coeff_natDegree, hnd, hsub_exp]; simp [coeff_X_pow, coeff_X]
  obtain ⟨Q, hQ_det, hQ_le, hQ_alt, _⟩ :=
    exists_int_form_of_isCoprime_rat_of_isSignReciprocal hf_m hf_deg hg_m hg_deg hcop
      ⟨1, hfsr⟩ ⟨1, hgsr⟩ hf0 hg0
  exact ⟨hf0, hg0, Q, hQ_det, (hQ_alt (hf_c0.trans hg_c0.symm)).1,
    isFormArithmetic_hypergeometricGroup_of_leadingCoeff_sub_le_two (by decide) hcop hprim
      hf_m hf_deg hg_m hg_deg hf0 hg0 (hf_c0.trans hg_c0.symm) ⟨1, hfsr⟩ ⟨1, hgsr⟩ hlc
      (fun h0' ↦ hQ_det (by rw [h0', det_zero])) hQ_le⟩

end TheoremOneOne

end Matrix
