module

public import PaperLib.Dynamics.MoralesRamisIntegrability.KimuraTable
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.LinearAlgebra.Matrix.Trace

import PaperLib.Dynamics.MoralesRamisIntegrability.KleinSubgroups
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Kimura Classification for Virtually Abelian $\mathrm{SL}_2(\mathbb{C})$ Monodromy

This module proves the algebraic heart of Kimura's hypergeometric solvability theorem for
two-generator subgroups of $\mathrm{SL}_2(\mathbb{C})$ arising from Yoshida's normal variational
equation at degree $k \in \mathbb{Z} \setminus \{0, 2, -2\}$.

Given $M_0, M_1 \in \mathrm{SL}_2(\mathbb{C})$ with
$\mathrm{tr}(M_0) = 2\cos(\pi / k)$, $\mathrm{tr}(M_1) = 0$, and
$\mathrm{tr}(M_0 M_1) = 2\cos(\pi \nu)$, if the generated subgroup
$H = \langle M_0, M_1 \rangle \le \mathrm{SL}_2(\mathbb{C})$ admits a finite-index abelian
subgroup, then $(k, \nu)$ satisfies Kimura's reducible, dihedral, or Schwarz finite-group
condition (`Dynamics.kimura_of_sl2_virtuallyAbelian`).

The proof combines three geometric cases with the $\mathrm{SU}(2)$ unitarization and Klein
pole-counting machinery from `PaperLib.Dynamics.MoralesRamisIntegrability.KleinSubgroups`:
1. **Reducible case** (common eigenvector): simultaneous upper-triangularization forces
   $\cos(\pi \nu) = \pm \sin(\pi / k)$, yielding `Dynamics.IsKimuraReducibleExponent`.
2. **Imprimitive dihedral case** (preserved pair of lines): $M_0$ fixes each line since
   $\mathrm{tr}(M_0) \ne 0$, while $M_1$ swaps them, forcing $\mathrm{tr}(M_0 M_1) = 0$ and
   `Dynamics.IsKimuraDihedralExponent`.
3. **Primitive finite case**: the normal core of the finite-index abelian subgroup lies in
   $\{\pm I\}$, so $H$ is finite; unitarization into $\mathrm{SU}(2)$ and Klein's pole-counting
   element-order bounds force $(k, \nu)$ into `Dynamics.IsKimuraDihedralExponent` or
   `Dynamics.IsKimuraFiniteGroupExponent`.

## Main declarations

- `Dynamics.kimura_of_sl2_virtuallyAbelian`: virtually abelian two-generator
  $\mathrm{SL}_2(\mathbb{C})$ monodromy with traces $(2\cos(\pi/k), 0, 2\cos(\pi\nu))$ forces
  $(k, \nu)$ into Kimura's reducible, dihedral, or finite-group table.
-/

public section

namespace Dynamics

private abbrev SL2C := Matrix.SpecialLinearGroup (Fin 2) ℂ

private abbrev Mat2C := Matrix (Fin 2) (Fin 2) ℂ

section GeometricCases

private lemma complex_cos_pi_div_int_ne_zero {k : ℤ} (hk : k ≠ 0) (hk2 : k ≠ 2) (hkn2 : k ≠ -2) :
    Complex.cos (Real.pi / (k : ℂ)) ≠ 0 := by
  intro h
  rw [Complex.cos_eq_zero_iff] at h
  obtain ⟨m, hm⟩ := h
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hkC : (k : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hk
  have heq : (2 : ℂ) = (2 * (m : ℂ) + 1) * (k : ℂ) := by
    have h1 := congr_arg (fun z ↦ z * (2 * (k : ℂ))) hm
    field_simp [hkC, hpi] at h1
    linear_combination h1
  have hint : (2 : ℤ) = (2 * m + 1) * k := by exact_mod_cast heq
  have hdiv : k ∣ 2 := ⟨2 * m + 1, by linarith⟩
  have hle : k.natAbs ∣ 2 := Int.natAbs_dvd_natAbs.mpr hdiv
  have hpos : 0 < k.natAbs := Int.natAbs_pos.mpr hk
  have hle2 : k.natAbs ≤ 2 := Nat.le_of_dvd (by decide) hle
  have hcases : k.natAbs = 1 ∨ k.natAbs = 2 := by omega
  rcases hcases with h1 | h2
  · rcases Int.natAbs_eq_iff.mp h1 with rfl | rfl <;> omega
  · rcases Int.natAbs_eq_iff.mp h2 with rfl | rfl
    · exact hk2 rfl
    · exact hkn2 rfl

private lemma reducible_of_hasCommonEigenvector {k : ℤ} (hk : k ≠ 0) {nu : ℂ}
    {M₀ M₁ : SL2C}
    (htr₀ : M₀.1.trace = 2 * Complex.cos (Real.pi / (k : ℂ)))
    (htr₁ : M₁.1.trace = 0)
    (htr₀₁ : (M₀.1 * M₁.1).trace = 2 * Complex.cos (Real.pi * nu))
    (hred : Sl2HasCommonEigenvector (Subgroup.closure ({M₀, M₁} : Set SL2C))) :
    IsKimuraReducibleExponent k nu := by
  obtain ⟨v, hv, heig⟩ := sl2HasCommonEigenvector_iff.mp hred
  obtain ⟨a, ha⟩ := heig M₀ (Subgroup.subset_closure (by simp))
  obtain ⟨b, hb⟩ := heig M₁ (Subgroup.subset_closure (by simp))
  obtain ⟨w, hdet⟩ : ∃ w : Fin 2 → ℂ, (Matrix.of ![v, w]).det ≠ 0 := by
    by_cases hv0 : v 0 ≠ 0
    · exact ⟨![0, 1], by simp [Matrix.det_fin_two, hv0]⟩
    · push Not at hv0
      have hv1 : v 1 ≠ 0 := fun h1 ↦ hv (by ext i; fin_cases i <;> assumption)
      exact ⟨![1, 0], by simp [Matrix.det_fin_two, hv0, hv1]⟩
  let P : Mat2C := (Matrix.of ![v, w]).transpose
  have hPdet : P.det ≠ 0 := by rwa [Matrix.det_transpose]
  have hPinv : P⁻¹ * P = 1 := Matrix.nonsing_inv_mul P (isUnit_iff_ne_zero.mpr hPdet)
  have hPinv' : P * P⁻¹ = 1 := Matrix.mul_nonsing_inv P (isUnit_iff_ne_zero.mpr hPdet)
  have hconj_upper : ∀ (M : SL2C) (c : ℂ), M.1.mulVec v = c • v →
      (P⁻¹ * M.1 * P) 0 0 = c ∧ (P⁻¹ * M.1 * P) 1 0 = 0 ∧
      (P⁻¹ * M.1 * P) 1 1 = c⁻¹ ∧ c ≠ 0 := by
    intro M c hc
    have hcol0 : (P⁻¹ * M.1 * P).mulVec ![1, 0] = c • ![1, 0] := by
      have hPe0 : P.mulVec ![1, 0] = v := by
        ext i; simp [P, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        hPe0, hc, Matrix.mulVec_smul, ← hPe0, Matrix.mulVec_mulVec, hPinv, Matrix.one_mulVec]
    have h00 : (P⁻¹ * M.1 * P) 0 0 = c := by
      have := congr_fun hcol0 0
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using this
    have h10 : (P⁻¹ * M.1 * P) 1 0 = 0 := by
      have := congr_fun hcol0 1
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using this
    have hdetM : (P⁻¹ * M.1 * P).det = 1 := by
      rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_nonsing_inv, M.2, mul_one,
        Ring.inverse_mul_cancel _ (isUnit_iff_ne_zero.mpr hPdet)]
    have hdet_eq : c * (P⁻¹ * M.1 * P) 1 1 = 1 := by
      rw [Matrix.det_fin_two, h00, h10] at hdetM
      simpa using hdetM
    have hcne : c ≠ 0 := by
      intro h0; rw [h0, zero_mul] at hdet_eq; exact zero_ne_one hdet_eq
    have h11 : (P⁻¹ * M.1 * P) 1 1 = c⁻¹ :=
      mul_left_cancel₀ hcne (by rw [hdet_eq, mul_inv_cancel₀ hcne])
    exact ⟨h00, h10, h11, hcne⟩
  obtain ⟨h0_00, h0_10, h0_11, hane⟩ := hconj_upper M₀ a ha
  obtain ⟨h1_00, h1_10, h1_11, hbne⟩ := hconj_upper M₁ b hb
  have htr_conj : ∀ A : Mat2C, (P⁻¹ * A * P).trace = A.trace := fun A ↦ by
    rw [Matrix.trace_mul_cycle, hPinv', Matrix.one_mul]
  have ha_sum : a + a⁻¹ = 2 * Complex.cos (Real.pi / (k : ℂ)) := by
    have h := htr_conj M₀.1
    rw [htr₀, Matrix.trace_fin_two, h0_00, h0_11] at h
    exact h
  have hb_sum : b + b⁻¹ = 0 := by
    have h := htr_conj M₁.1
    rw [htr₁, Matrix.trace_fin_two, h1_00, h1_11] at h
    exact h
  have hab_sum : a * b + (a * b)⁻¹ = 2 * Complex.cos (Real.pi * nu) := by
    have hprod : P⁻¹ * (M₀.1 * M₁.1) * P = (P⁻¹ * M₀.1 * P) * (P⁻¹ * M₁.1 * P) := by
      calc P⁻¹ * (M₀.1 * M₁.1) * P
          = P⁻¹ * M₀.1 * (P * P⁻¹) * M₁.1 * P := by
            rw [hPinv', Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = (P⁻¹ * M₀.1 * P) * (P⁻¹ * M₁.1 * P) := by simp only [Matrix.mul_assoc]
    have h := htr_conj (M₀.1 * M₁.1)
    rw [htr₀₁, hprod, Matrix.trace_fin_two] at h
    have hm00 : ((P⁻¹ * M₀.1 * P) * (P⁻¹ * M₁.1 * P)) 0 0 = a * b := by
      rw [Matrix.mul_apply, Fin.sum_univ_two, h0_00, h1_00, h1_10, mul_zero, add_zero]
    have hm11 : ((P⁻¹ * M₀.1 * P) * (P⁻¹ * M₁.1 * P)) 1 1 = a⁻¹ * b⁻¹ := by
      rw [Matrix.mul_apply, Fin.sum_univ_two, h0_10, h0_11, h1_11, zero_mul, zero_add]
    rw [hm00, hm11] at h
    rw [mul_inv]
    exact h
  have ha_exp : ∃ ε₁ : ℤ, (ε₁ = 1 ∨ ε₁ = -1) ∧
      a = Complex.exp ((ε₁ : ℂ) * Real.pi * Complex.I / (k : ℂ)) := by
    set w := Complex.exp (Real.pi * Complex.I / (k : ℂ))
    have hcos : 2 * Complex.cos (Real.pi / (k : ℂ)) = w + w⁻¹ := by
      rw [Complex.cos, ← Complex.exp_neg]
      have h1 : (Real.pi : ℂ) / (k : ℂ) * Complex.I = Real.pi * Complex.I / (k : ℂ) := by ring
      have h2 : -((Real.pi : ℂ) / (k : ℂ)) * Complex.I = -(Real.pi * Complex.I / (k : ℂ)) := by
        ring
      rw [h1, h2]; ring
    have hfac : (a - w) * (a - w⁻¹) = 0 := by
      have hw : w ≠ 0 := Complex.exp_ne_zero _
      have h1 : a + a⁻¹ = w + w⁻¹ := ha_sum.trans hcos
      have h2 : a * (a + a⁻¹) = a * (w + w⁻¹) := congr_arg (a * ·) h1
      rw [mul_add, mul_inv_cancel₀ hane] at h2
      have h3 : w * w⁻¹ = 1 := mul_inv_cancel₀ hw
      linear_combination h2 + h3
    rcases mul_eq_zero.mp hfac with h1 | h2
    · exact ⟨1, Or.inl rfl, by rw [sub_eq_zero.mp h1]; simp [w]⟩
    · refine ⟨-1, Or.inr rfl, ?_⟩
      rw [sub_eq_zero.mp h2, ← Complex.exp_neg]
      congr 1; push_cast; ring
  have hb_exp : ∃ ε₂ : ℤ, (ε₂ = 1 ∨ ε₂ = -1) ∧
      b = Complex.exp ((ε₂ : ℂ) * Real.pi * Complex.I / 2) := by
    have hb2 : b ^ 2 = -1 := by
      have h1 : b * (b + b⁻¹) = 0 := by rw [hb_sum, mul_zero]
      rw [mul_add, mul_inv_cancel₀ hbne] at h1
      linear_combination h1
    have hfac : (b - Complex.I) * (b + Complex.I) = 0 := by
      linear_combination hb2 - Complex.I_sq
    rcases mul_eq_zero.mp hfac with h1 | h2
    · refine ⟨1, Or.inl rfl, ?_⟩
      rw [sub_eq_zero.mp h1]
      push_cast
      have harg : (1 : ℂ) * Real.pi * Complex.I / 2 = Real.pi / 2 * Complex.I := by ring
      rw [harg, Complex.exp_mul_I]
      simp [Complex.cos_pi_div_two, Complex.sin_pi_div_two]
    · refine ⟨-1, Or.inr rfl, ?_⟩
      have hb_eq : b = -Complex.I := eq_neg_of_add_eq_zero_left h2
      rw [hb_eq]
      have harg : ((-1 : ℤ) : ℂ) * Real.pi * Complex.I / 2 = -(Real.pi / 2 * Complex.I) := by
        push_cast; ring
      rw [harg, Complex.exp_neg, Complex.exp_mul_I]
      simp [Complex.cos_pi_div_two, Complex.sin_pi_div_two]
  obtain ⟨ε₁, hε₁, ha_eq⟩ := ha_exp
  obtain ⟨ε₂, hε₂, hb_eq⟩ := hb_exp
  have hcos_eq : Complex.cos (Real.pi * nu) =
      Complex.cos (Real.pi * ((ε₁ : ℂ) / (k : ℂ) + (ε₂ : ℂ) / 2)) := by
    have hab : a * b =
        Complex.exp (Real.pi * ((ε₁ : ℂ) / (k : ℂ) + (ε₂ : ℂ) / 2) * Complex.I) := by
      rw [ha_eq, hb_eq, ← Complex.exp_add]
      congr 1; ring
    have h1 : 2 * Complex.cos (Real.pi * ((ε₁ : ℂ) / (k : ℂ) + (ε₂ : ℂ) / 2)) =
        a * b + (a * b)⁻¹ := by
      have hneg : -(Real.pi * ((ε₁ : ℂ) / (k : ℂ) + (ε₂ : ℂ) / 2)) * Complex.I =
          -(Real.pi * ((ε₁ : ℂ) / (k : ℂ) + (ε₂ : ℂ) / 2) * Complex.I) := by ring
      rw [Complex.cos, hneg, hab, ← Complex.exp_neg]; ring
    linear_combination (hab_sum.symm.trans h1.symm) / 2
  rw [Complex.cos_eq_cos_iff] at hcos_eq
  obtain ⟨m, hm⟩ := hcos_eq
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [isKimuraReducibleExponent_iff_odd_sum hk]
  rcases hm with hm | hm
  · have hdiv : (ε₁ : ℂ) / (k : ℂ) + (ε₂ : ℂ) / 2 - nu = 2 * (m : ℂ) := by
      apply mul_left_cancel₀ hpi
      linear_combination hm
    rcases hε₂ with rfl | rfl
    · refine ⟨ε₁, -1, -1, m - 1, hε₁, Or.inr rfl, Or.inr rfl, ?_⟩
      push_cast at hdiv ⊢; linear_combination hdiv
    · refine ⟨ε₁, 1, -1, m, hε₁, Or.inl rfl, Or.inr rfl, ?_⟩
      push_cast at hdiv ⊢; linear_combination hdiv
  · have hdiv : (ε₁ : ℂ) / (k : ℂ) + (ε₂ : ℂ) / 2 + nu = 2 * (m : ℂ) := by
      apply mul_left_cancel₀ hpi
      linear_combination hm
    rcases hε₂ with rfl | rfl
    · refine ⟨ε₁, -1, 1, m - 1, hε₁, Or.inr rfl, Or.inl rfl, ?_⟩
      push_cast at hdiv ⊢; linear_combination hdiv
    · refine ⟨ε₁, 1, 1, m, hε₁, Or.inl rfl, Or.inl rfl, ?_⟩
      push_cast at hdiv ⊢; linear_combination hdiv

private lemma dihedral_of_preservesLinePair {k : ℤ} (hk : k ≠ 0) (hk2 : k ≠ 2) (hkn2 : k ≠ -2)
    {nu : ℂ} {M₀ M₁ : SL2C}
    (htr₀ : M₀.1.trace = 2 * Complex.cos (Real.pi / (k : ℂ)))
    (htr₀₁ : (M₀.1 * M₁.1).trace = 2 * Complex.cos (Real.pi * nu))
    (hnred : ¬ Sl2HasCommonEigenvector (Subgroup.closure ({M₀, M₁} : Set SL2C)))
    (hdih : Sl2PreservesLinePair (Subgroup.closure ({M₀, M₁} : Set SL2C))) :
    IsKimuraDihedralExponent k nu := by
  obtain ⟨v₁, v₂, hdet, hpres⟩ := sl2PreservesLinePair_iff.mp hdih
  have hv₁ : v₁ ≠ 0 := fun h ↦ hdet (by simp [h, Matrix.det_fin_two])
  have hM₀ := hpres M₀ (Subgroup.subset_closure (by simp))
  have hM₁ := hpres M₁ (Subgroup.subset_closure (by simp))
  let P : Mat2C := (Matrix.of ![v₁, v₂]).transpose
  have hPdet : P.det ≠ 0 := by rwa [Matrix.det_transpose]
  have hPinv : P⁻¹ * P = 1 := Matrix.nonsing_inv_mul P (isUnit_iff_ne_zero.mpr hPdet)
  have hPinv' : P * P⁻¹ = 1 := Matrix.mul_nonsing_inv P (isUnit_iff_ne_zero.mpr hPdet)
  have hswap_tr : ∀ (A : Mat2C) (c₁ c₂ : ℂ),
      A.mulVec v₁ = c₁ • v₂ → A.mulVec v₂ = c₂ • v₁ → A.trace = 0 := by
    intro A c₁ c₂ h1 h2
    have hAP : A * P = P * !![0, c₂; c₁, 0] := by
      ext i j; fin_cases j
      · have := congr_fun h1 i
        simpa [P, Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, mul_comm]
          using this
      · have := congr_fun h2 i
        simpa [P, Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, mul_comm]
          using this
    have hconj : P⁻¹ * A * P = !![0, c₂; c₁, 0] := by
      rw [Matrix.mul_assoc, hAP, ← Matrix.mul_assoc, hPinv, Matrix.one_mul]
    have htr : (P⁻¹ * A * P).trace = A.trace := by
      rw [Matrix.trace_mul_cycle, hPinv', Matrix.one_mul]
    rw [← htr, hconj]; simp [Matrix.trace, Fin.sum_univ_two]
  have hM₀_diag : ∃ c₁ c₂ : ℂ, M₀.1.mulVec v₁ = c₁ • v₁ ∧ M₀.1.mulVec v₂ = c₂ • v₂ := by
    rcases hM₀ with hd | ⟨c₁, c₂, h1, h2⟩
    · exact hd
    · exfalso
      have h0 : M₀.1.trace = 0 := hswap_tr M₀.1 c₁ c₂ h1 h2
      rw [htr₀] at h0
      exact complex_cos_pi_div_int_ne_zero hk hk2 hkn2 (by linear_combination h0 / 2)
  obtain ⟨a₁, a₂, ha₁, ha₂⟩ := hM₀_diag
  have hM₁_swap : ∃ c₁ c₂ : ℂ, M₁.1.mulVec v₁ = c₁ • v₂ ∧ M₁.1.mulVec v₂ = c₂ • v₁ := by
    rcases hM₁ with ⟨b₁, b₂, hb₁, _⟩ | hs
    · exfalso
      apply hnred
      rw [sl2HasCommonEigenvector_iff]
      refine ⟨v₁, hv₁, ?_⟩
      intro g hg
      induction hg using Subgroup.closure_induction with
      | mem x hx =>
        rcases hx with rfl | rfl
        · exact ⟨a₁, ha₁⟩
        · exact ⟨b₁, hb₁⟩
      | one => exact ⟨1, by simp⟩
      | mul x y _ _ hx hy =>
        obtain ⟨cx, hcx⟩ := hx
        obtain ⟨cy, hcy⟩ := hy
        exact ⟨cx * cy, by
          change (x.1 * y.1).mulVec v₁ = _
          rw [← Matrix.mulVec_mulVec, hcy, Matrix.mulVec_smul, hcx, smul_smul, mul_comm]⟩
      | inv x _ hx =>
        obtain ⟨cx, hcx⟩ := hx
        have h1 : x⁻¹.1.mulVec (x.1.mulVec v₁) = v₁ := by
          rw [Matrix.mulVec_mulVec]
          change (x⁻¹ * x).1.mulVec v₁ = v₁
          rw [inv_mul_cancel]; simp
        have hcxne : cx ≠ 0 := by
          intro h0; rw [h0, zero_smul] at hcx; rw [hcx, Matrix.mulVec_zero] at h1; exact hv₁ h1.symm
        rw [hcx, Matrix.mulVec_smul] at h1
        refine ⟨cx⁻¹, ?_⟩
        calc x⁻¹.1.mulVec v₁ = cx⁻¹ • (cx • x⁻¹.1.mulVec v₁) := by
              rw [smul_smul, inv_mul_cancel₀ hcxne, one_smul]
          _ = cx⁻¹ • v₁ := by rw [h1]
    · exact hs
  obtain ⟨b₁, b₂, hb₁, hb₂⟩ := hM₁_swap
  have htr0 : (M₀.1 * M₁.1).trace = 0 := by
    apply hswap_tr (M₀.1 * M₁.1) (b₁ * a₂) (b₂ * a₁)
    · rw [← Matrix.mulVec_mulVec, hb₁, Matrix.mulVec_smul, ha₂, smul_smul]
    · rw [← Matrix.mulVec_mulVec, hb₂, Matrix.mulVec_smul, ha₁, smul_smul]
  rw [htr₀₁] at htr0
  have hcos0 : Complex.cos (Real.pi * nu) = 0 := by linear_combination htr0 / 2
  rw [Complex.cos_eq_zero_iff] at hcos0
  obtain ⟨p, hp⟩ := hcos0
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [isKimuraDihedralExponent_iff]
  right; right
  refine ⟨p, ?_⟩
  apply mul_left_cancel₀ hpi
  linear_combination hp

end GeometricCases

section FiniteReduction

private lemma normal_abelian_subset_pm_one {H : Subgroup SL2C}
    (hnred : ¬ Sl2HasCommonEigenvector H) (hndih : ¬ Sl2PreservesLinePair H)
    {N : Subgroup H} (hNnorm : N.Normal) (hNab : ∀ x ∈ N, ∀ y ∈ N, x * y = y * x) :
    ∀ x ∈ N, x.1.1 = 1 ∨ x.1.1 = -1 := by
  intro x hx
  by_contra hne
  push Not at hne
  obtain ⟨hne1, hnen1⟩ := hne
  by_cases htr4 : x.1.1.trace ^ 2 = 4
  · obtain ⟨lam, hlam_sq, hlam_tr⟩ : ∃ lam : ℂ, (lam = 1 ∨ lam = -1) ∧ x.1.1.trace = 2 * lam := by
      have hfac : (x.1.1.trace - 2) * (x.1.1.trace + 2) = 0 := by linear_combination htr4
      rcases mul_eq_zero.mp hfac with h1 | h2
      · exact ⟨1, Or.inl rfl, by linear_combination h1⟩
      · exact ⟨-1, Or.inr rfl, by linear_combination h2⟩
    have hxne : x.1.1 ≠ lam • (1 : Mat2C) := by
      rcases hlam_sq with rfl | rfl
      · simpa using hne1
      · simpa using hnen1
    have hnil : (x.1.1 - lam • (1 : Mat2C)) * (x.1.1 - lam • (1 : Mat2C)) = 0 := by
      have hch := mat2_cayley_hamilton x.1.1
      rw [hlam_tr, x.1.2] at hch
      have hl2 : lam ^ 2 = 1 := by rcases hlam_sq with rfl | rfl <;> norm_num
      have hexp : (x.1.1 - lam • (1 : Mat2C)) * (x.1.1 - lam • (1 : Mat2C)) =
          x.1.1 * x.1.1 - (2 * lam) • x.1.1 + (lam ^ 2) • (1 : Mat2C) := by
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring
      rw [hexp, hl2]; exact hch
    obtain ⟨u, hu⟩ := exists_ne_zero_mulVec (sub_ne_zero.mpr hxne)
    set v := (x.1.1 - lam • (1 : Mat2C)).mulVec u
    have hxv : x.1.1.mulVec v = lam • v := by
      have h0 : (x.1.1 - lam • (1 : Mat2C)).mulVec v = 0 := by
        simp only [v, Matrix.mulVec_mulVec, hnil, Matrix.zero_mulVec]
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec] at h0
      exact sub_eq_zero.mp h0
    apply hnred
    rw [sl2HasCommonEigenvector_iff]
    refine ⟨v, hu, ?_⟩
    intro g hg
    let gH : H := ⟨g, hg⟩
    let y : H := gH⁻¹ * x * gH
    have hyN : y ∈ N := by
      have := hNnorm.conj_mem x hx gH⁻¹
      simpa [y, mul_assoc] using this
    have hcomm : x.1.1 * y.1.1 = y.1.1 * x.1.1 := by
      have hc := congr_arg (fun z : H ↦ z.1.1) (hNab x hx y hyN)
      simpa using hc
    have hxyv : x.1.1.mulVec (y.1.1.mulVec v) = lam • (y.1.1.mulVec v) := by
      rw [Matrix.mulVec_mulVec, hcomm, ← Matrix.mulVec_mulVec, hxv, Matrix.mulVec_smul]
    obtain ⟨mu, hmu⟩ := mem_span_of_mulVec_eq_smul_unique hxne hu hxv hxyv
    have hynil : (y.1.1 - lam • (1 : Mat2C)) * (y.1.1 - lam • (1 : Mat2C)) = 0 := by
      have hymat : y.1.1 = g⁻¹.1 * x.1.1 * g.1 := rfl
      have hgg : g.1 * g⁻¹.1 = 1 := by
        change (g * g⁻¹).1 = 1; rw [mul_inv_cancel]; rfl
      have hgi : g⁻¹.1 * g.1 = 1 := by
        change (g⁻¹ * g).1 = 1; rw [inv_mul_cancel]; rfl
      have h1 : y.1.1 - lam • (1 : Mat2C) = g⁻¹.1 * (x.1.1 - lam • (1 : Mat2C)) * g.1 := by
        rw [hymat, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
          Matrix.mul_one, hgi]
      rw [h1]
      calc (g⁻¹.1 * (x.1.1 - lam • (1 : Mat2C)) * g.1) *
              (g⁻¹.1 * (x.1.1 - lam • (1 : Mat2C)) * g.1)
          = g⁻¹.1 * (x.1.1 - lam • (1 : Mat2C)) * (g.1 * g⁻¹.1) *
              (x.1.1 - lam • (1 : Mat2C)) * g.1 := by simp only [Matrix.mul_assoc]
        _ = g⁻¹.1 * ((x.1.1 - lam • (1 : Mat2C)) * (x.1.1 - lam • (1 : Mat2C))) * g.1 := by
            rw [hgg, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = 0 := by rw [hnil, Matrix.mul_zero, Matrix.zero_mul]
    have hmu_eq : mu = lam := by
      have h0 : (y.1.1 - lam • (1 : Mat2C)).mulVec ((y.1.1 - lam • (1 : Mat2C)).mulVec v) = 0 := by
        rw [Matrix.mulVec_mulVec, hynil, Matrix.zero_mulVec]
      have h1 : (y.1.1 - lam • (1 : Mat2C)).mulVec v = (mu - lam) • v := by
        rw [Matrix.sub_mulVec, hmu, Matrix.smul_mulVec, Matrix.one_mulVec, sub_smul]
      rw [h1, Matrix.mulVec_smul, h1, smul_smul] at h0
      have hsq0 : (mu - lam) * (mu - lam) = 0 := (smul_eq_zero.mp h0).resolve_right hu
      exact sub_eq_zero.mp (mul_self_eq_zero.mp hsq0)
    have hgx : x.1.1.mulVec (g.1.mulVec v) = lam • (g.1.mulVec v) := by
      have hy_eq : g⁻¹.1.mulVec (x.1.1.mulVec (g.1.mulVec v)) = lam • v := by
        rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
        change y.1.1.mulVec v = lam • v
        rw [hmu, hmu_eq]
      have hgg : g.1 * g⁻¹.1 = 1 := by
        change (g * g⁻¹).1 = 1; rw [mul_inv_cancel]; rfl
      calc x.1.1.mulVec (g.1.mulVec v)
          = (g.1 * g⁻¹.1).mulVec (x.1.1.mulVec (g.1.mulVec v)) := by rw [hgg, Matrix.one_mulVec]
        _ = g.1.mulVec (g⁻¹.1.mulVec (x.1.1.mulVec (g.1.mulVec v))) := by
            rw [← Matrix.mulVec_mulVec]
        _ = g.1.mulVec (lam • v) := by rw [hy_eq]
        _ = lam • (g.1.mulVec v) := Matrix.mulVec_smul _ _ _
    exact mem_span_of_mulVec_eq_smul_unique hxne hu hxv hgx
  · obtain ⟨l₁, l₂, hsum, hprod⟩ := exists_roots_charpoly_sl2 x.1.1.trace
    have hlne : l₁ ≠ l₂ := by
      intro h; apply htr4; rw [← hsum, h]; rw [h] at hprod; linear_combination 4 * hprod
    have hdet_prod : x.1.1.det = l₁ * l₂ := x.1.2.trans hprod.symm
    have hfac : (x.1.1 - l₁ • (1 : Mat2C)) * (x.1.1 - l₂ • (1 : Mat2C)) = 0 := by
      have hch := mat2_cayley_hamilton x.1.1
      rw [← hsum, hdet_prod] at hch
      have hexp : (x.1.1 - l₁ • (1 : Mat2C)) * (x.1.1 - l₂ • (1 : Mat2C)) =
          x.1.1 * x.1.1 - (l₁ + l₂) • x.1.1 + (l₁ * l₂) • (1 : Mat2C) := by
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring
      rw [hexp]; exact hch
    have hne_l₁ : x.1.1 ≠ l₁ • (1 : Mat2C) := by
      intro h
      have ht : x.1.1.trace = 2 * l₁ := by rw [Matrix.trace_fin_two, h]; simp; ring
      exact hlne (by linear_combination -ht - hsum)
    have hne_l₂ : x.1.1 ≠ l₂ • (1 : Mat2C) := by
      intro h
      have ht : x.1.1.trace = 2 * l₂ := by rw [Matrix.trace_fin_two, h]; simp; ring
      exact hlne (by linear_combination ht + hsum)
    obtain ⟨u₁, hu₁⟩ := exists_ne_zero_mulVec (sub_ne_zero.mpr hne_l₂)
    set v₁ := (x.1.1 - l₂ • (1 : Mat2C)).mulVec u₁
    have hxv₁ : x.1.1.mulVec v₁ = l₁ • v₁ := by
      have h0 : (x.1.1 - l₁ • (1 : Mat2C)).mulVec v₁ = 0 := by
        simp only [v₁, Matrix.mulVec_mulVec, hfac, Matrix.zero_mulVec]
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec] at h0
      exact sub_eq_zero.mp h0
    have hfac2 : (x.1.1 - l₂ • (1 : Mat2C)) * (x.1.1 - l₁ • (1 : Mat2C)) = 0 := by
      have hch := mat2_cayley_hamilton x.1.1
      rw [← hsum, hdet_prod] at hch
      have hexp : (x.1.1 - l₂ • (1 : Mat2C)) * (x.1.1 - l₁ • (1 : Mat2C)) =
          x.1.1 * x.1.1 - (l₁ + l₂) • x.1.1 + (l₁ * l₂) • (1 : Mat2C) := by
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring
      rw [hexp]; exact hch
    obtain ⟨u₂, hu₂⟩ := exists_ne_zero_mulVec (sub_ne_zero.mpr hne_l₁)
    set v₂ := (x.1.1 - l₁ • (1 : Mat2C)).mulVec u₂
    have hxv₂ : x.1.1.mulVec v₂ = l₂ • v₂ := by
      have h0 : (x.1.1 - l₂ • (1 : Mat2C)).mulVec v₂ = 0 := by
        simp only [v₂, Matrix.mulVec_mulVec, hfac2, Matrix.zero_mulVec]
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec] at h0
      exact sub_eq_zero.mp h0
    have hdet : (Matrix.of ![v₁, v₂]).det ≠ 0 :=
      vec_basis_det_ne_zero_of_eigenvectors hlne hu₁ hu₂ hxv₁ hxv₂
    apply hndih
    rw [sl2PreservesLinePair_iff]
    refine ⟨v₁, v₂, hdet, ?_⟩
    intro g hg
    let gH : H := ⟨g, hg⟩
    let y : H := gH⁻¹ * x * gH
    have hyN : y ∈ N := by
      have := hNnorm.conj_mem x hx gH⁻¹
      simpa [y, mul_assoc] using this
    have hcomm : x.1.1 * y.1.1 = y.1.1 * x.1.1 := by
      have hc := congr_arg (fun z : H ↦ z.1.1) (hNab x hx y hyN)
      simpa using hc
    have hxy₁ : x.1.1.mulVec (y.1.1.mulVec v₁) = l₁ • (y.1.1.mulVec v₁) := by
      rw [Matrix.mulVec_mulVec, hcomm, ← Matrix.mulVec_mulVec, hxv₁, Matrix.mulVec_smul]
    have hxy₂ : x.1.1.mulVec (y.1.1.mulVec v₂) = l₂ • (y.1.1.mulVec v₂) := by
      rw [Matrix.mulVec_mulVec, hcomm, ← Matrix.mulVec_mulVec, hxv₂, Matrix.mulVec_smul]
    obtain ⟨m₁, hm₁⟩ := mem_span_of_mulVec_eq_smul_unique hne_l₁ hu₁ hxv₁ hxy₁
    obtain ⟨m₂, hm₂⟩ := mem_span_of_mulVec_eq_smul_unique hne_l₂ hu₂ hxv₂ hxy₂
    have hyfac : (y.1.1 - l₁ • (1 : Mat2C)) * (y.1.1 - l₂ • (1 : Mat2C)) = 0 := by
      have hymat : y.1.1 = g⁻¹.1 * x.1.1 * g.1 := rfl
      have hgg : g.1 * g⁻¹.1 = 1 := by
        change (g * g⁻¹).1 = 1; rw [mul_inv_cancel]; rfl
      have hgi : g⁻¹.1 * g.1 = 1 := by
        change (g⁻¹ * g).1 = 1; rw [inv_mul_cancel]; rfl
      have h1 : ∀ l : ℂ, y.1.1 - l • (1 : Mat2C) = g⁻¹.1 * (x.1.1 - l • (1 : Mat2C)) * g.1 :=
        fun l ↦ by
          rw [hymat, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
            Matrix.mul_one, hgi]
      rw [h1 l₁, h1 l₂]
      calc (g⁻¹.1 * (x.1.1 - l₁ • (1 : Mat2C)) * g.1) *
              (g⁻¹.1 * (x.1.1 - l₂ • (1 : Mat2C)) * g.1)
          = g⁻¹.1 * (x.1.1 - l₁ • (1 : Mat2C)) * (g.1 * g⁻¹.1) *
              (x.1.1 - l₂ • (1 : Mat2C)) * g.1 := by simp only [Matrix.mul_assoc]
        _ = g⁻¹.1 * ((x.1.1 - l₁ • (1 : Mat2C)) * (x.1.1 - l₂ • (1 : Mat2C))) * g.1 := by
            rw [hgg, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = 0 := by rw [hfac, Matrix.mul_zero, Matrix.zero_mul]
    have hm₁_cases : m₁ = l₁ ∨ m₁ = l₂ := by
      have h0 : (y.1.1 - l₁ • (1 : Mat2C)).mulVec ((y.1.1 - l₂ • (1 : Mat2C)).mulVec v₁) = 0 := by
        rw [Matrix.mulVec_mulVec, hyfac, Matrix.zero_mulVec]
      have h2 : (y.1.1 - l₂ • (1 : Mat2C)).mulVec v₁ = (m₁ - l₂) • v₁ := by
        rw [Matrix.sub_mulVec, hm₁, Matrix.smul_mulVec, Matrix.one_mulVec, sub_smul]
      have h1 : (y.1.1 - l₁ • (1 : Mat2C)).mulVec v₁ = (m₁ - l₁) • v₁ := by
        rw [Matrix.sub_mulVec, hm₁, Matrix.smul_mulVec, Matrix.one_mulVec, sub_smul]
      rw [h2, Matrix.mulVec_smul, h1, smul_smul] at h0
      have hmul0 := (smul_eq_zero.mp h0).resolve_right hu₁
      rcases mul_eq_zero.mp hmul0 with h | h
      · exact Or.inr (sub_eq_zero.mp h)
      · exact Or.inl (sub_eq_zero.mp h)
    have htr_y : y.1.1.trace = x.1.1.trace := by
      change (g⁻¹.1 * x.1.1 * g.1).trace = x.1.1.trace
      have hgi : g.1 * g⁻¹.1 = 1 := by
        change (g * g⁻¹).1 = 1; rw [mul_inv_cancel]; rfl
      rw [Matrix.trace_mul_cycle, hgi, Matrix.one_mul]
    have hm_sum : m₁ + m₂ = l₁ + l₂ := by
      rw [← trace_eq_sum_of_eigenvectors hdet hm₁ hm₂, htr_y, hsum]
    have hgg : g.1 * g⁻¹.1 = 1 := by
      change (g * g⁻¹).1 = 1; rw [mul_inv_cancel]; rfl
    have hgx_of : ∀ (v : Fin 2 → ℂ) (m : ℂ), y.1.1.mulVec v = m • v →
        x.1.1.mulVec (g.1.mulVec v) = m • (g.1.mulVec v) := by
      intro v m hm
      have hy_eq : g⁻¹.1.mulVec (x.1.1.mulVec (g.1.mulVec v)) = m • v := by
        rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]; exact hm
      calc x.1.1.mulVec (g.1.mulVec v)
          = (g.1 * g⁻¹.1).mulVec (x.1.1.mulVec (g.1.mulVec v)) := by rw [hgg, Matrix.one_mulVec]
        _ = g.1.mulVec (g⁻¹.1.mulVec (x.1.1.mulVec (g.1.mulVec v))) := by
            rw [← Matrix.mulVec_mulVec]
        _ = g.1.mulVec (m • v) := by rw [hy_eq]
        _ = m • (g.1.mulVec v) := Matrix.mulVec_smul _ _ _
    rcases hm₁_cases with hm₁_eq | hm₁_eq
    · have hm₂_eq : m₂ = l₂ := by rw [hm₁_eq] at hm_sum; linear_combination hm_sum
      left
      obtain ⟨c₁, hc₁⟩ :=
        mem_span_of_mulVec_eq_smul_unique hne_l₁ hu₁ hxv₁ (hgx_of v₁ l₁ (hm₁_eq ▸ hm₁))
      obtain ⟨c₂, hc₂⟩ :=
        mem_span_of_mulVec_eq_smul_unique hne_l₂ hu₂ hxv₂ (hgx_of v₂ l₂ (hm₂_eq ▸ hm₂))
      exact ⟨c₁, c₂, hc₁, hc₂⟩
    · have hm₂_eq : m₂ = l₁ := by rw [hm₁_eq] at hm_sum; linear_combination hm_sum
      right
      obtain ⟨c₁, hc₁⟩ :=
        mem_span_of_mulVec_eq_smul_unique hne_l₂ hu₂ hxv₂ (hgx_of v₁ l₂ (hm₁_eq ▸ hm₁))
      obtain ⟨c₂, hc₂⟩ :=
        mem_span_of_mulVec_eq_smul_unique hne_l₁ hu₁ hxv₁ (hgx_of v₂ l₁ (hm₂_eq ▸ hm₂))
      exact ⟨c₁, c₂, hc₁, hc₂⟩

private lemma finite_of_virtuallyAbelian_primitive {H : Subgroup SL2C}
    (hnred : ¬ Sl2HasCommonEigenvector H) (hndih : ¬ Sl2PreservesLinePair H)
    (hva : ∃ A : Subgroup H, (∀ x ∈ A, ∀ y ∈ A, x * y = y * x) ∧ Finite (H ⧸ A)) :
    Finite H := by
  classical
  obtain ⟨A, hAab, hAfin⟩ := hva
  let φ : H →* Equiv.Perm (H ⧸ A) := MulAction.toPermHom H (H ⧸ A)
  let N : Subgroup H := φ.ker
  have hNsub : N ≤ A := by
    intro x hx
    have hact : x • (QuotientGroup.mk 1 : H ⧸ A) = QuotientGroup.mk 1 := by
      have h1 : φ x = 1 := hx
      exact congr_arg (fun e : Equiv.Perm (H ⧸ A) ↦ e (QuotientGroup.mk 1)) h1
    change QuotientGroup.mk (x * 1) = QuotientGroup.mk 1 at hact
    rw [mul_one] at hact
    simpa [QuotientGroup.eq] using hact
  have hNnorm : N.Normal := φ.normal_ker
  have hNab : ∀ x ∈ N, ∀ y ∈ N, x * y = y * x :=
    fun x hx y hy ↦ hAab x (hNsub hx) y (hNsub hy)
  have hNpm : ∀ x ∈ N, x.1.1 = 1 ∨ x.1.1 = -1 :=
    normal_abelian_subset_pm_one hnred hndih hNnorm hNab
  have hNfin : Finite N := by
    refine Finite.of_injective (fun x : N ↦ decide (x.1.1.1 = 1)) ?_
    intro x y hxy
    have h1 := hNpm x.1 x.2
    have h2 := hNpm y.1 y.2
    have hmat : x.1.1.1 = y.1.1.1 := by
      have hne1 : (1 : Mat2C) ≠ -1 := by
        intro h; have := congr_fun (congr_fun h 0) 0; norm_num at this
      rcases h1 with hx1 | hx2 <;> rcases h2 with hy1 | hy2
      · rw [hx1, hy1]
      · simp only [hx1, hy2, decide_true, decide_eq_false_iff_not.mpr hne1.symm] at hxy
        exact Bool.noConfusion hxy
      · simp only [hx2, hy1, decide_true, decide_eq_false_iff_not.mpr hne1.symm] at hxy
        exact Bool.noConfusion hxy
      · rw [hx2, hy2]
    exact Subtype.ext (Subtype.ext (Subtype.ext hmat))
  have hQfin : Finite (H ⧸ N) :=
    Finite.of_injective (QuotientGroup.kerLift φ) (QuotientGroup.kerLift_injective φ)
  exact Finite.of_equiv ((H ⧸ N) × N) N.groupEquivQuotientProdSubgroup.symm

end FiniteReduction

section OrderToKimura

private lemma sl2_trace_of_pow_pm_one {A : Mat2C} (hdet : A.det = 1) {d : ℕ} (hd : 0 < d)
    (hpow : A ^ d = 1 ∨ A ^ d = -1) :
    ∃ m : ℤ, A.trace = 2 * Complex.cos ((m : ℂ) * Real.pi / (d : ℂ)) := by
  obtain ⟨l₁, l₂, hsum, hprod⟩ := exists_roots_charpoly_sl2 A.trace
  have hdet0 : (A - l₁ • (1 : Mat2C)).det = 0 := by
    have h1 : (A - l₁ • (1 : Mat2C)).det = l₁ ^ 2 - A.trace * l₁ + A.det := by
      simp [Matrix.det_fin_two, Matrix.trace, Fin.sum_univ_two]; ring
    rw [h1, ← hsum, hdet, ← hprod]; ring
  obtain ⟨v, hvne, hv0⟩ := exists_eigenvector_of_det_zero hdet0
  have hAv : A.mulVec v = l₁ • v := by
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec] at hv0
    exact sub_eq_zero.mp hv0
  have hApow : ∀ n : ℕ, (A ^ n).mulVec v = (l₁ ^ n) • v := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, hAv, smul_smul, mul_comm,
        ← pow_succ']
  have hl1_pow : l₁ ^ d = 1 ∨ l₁ ^ d = -1 := by
    rcases hpow with h | h
    · left
      have h1 := hApow d; rw [h, Matrix.one_mulVec] at h1
      have h2 : (l₁ ^ d - 1) • v = 0 := by rw [sub_smul, one_smul, h1.symm, sub_self]
      exact sub_eq_zero.mp ((smul_eq_zero.mp h2).resolve_right hvne)
    · right
      have h1 := hApow d; rw [h, Matrix.neg_mulVec, Matrix.one_mulVec] at h1
      have h2 : (l₁ ^ d + 1) • v = 0 := by rw [add_smul, one_smul, h1.symm, neg_add_cancel]
      exact eq_neg_of_add_eq_zero_left ((smul_eq_zero.mp h2).resolve_right hvne)
  have hl1_2d : l₁ ^ (2 * d) = 1 := by
    rw [mul_comm, pow_mul]; rcases hl1_pow with h | h <;> simp [h]
  have hl1_ne : l₁ ≠ 0 := fun h0 ↦ by
    rw [h0, zero_pow (by omega)] at hl1_2d; exact zero_ne_one hl1_2d
  have hexp : Complex.exp ((2 * (d : ℂ)) * Complex.log l₁) = 1 := by
    have h1 : Complex.exp ((2 * d : ℕ) * Complex.log l₁) =
        (Complex.exp (Complex.log l₁)) ^ (2 * d) :=
      Complex.exp_nat_mul (Complex.log l₁) (2 * d)
    push_cast at h1
    rw [h1, Complex.exp_log hl1_ne, hl1_2d]
  rw [Complex.exp_eq_one_iff] at hexp
  obtain ⟨m, hm⟩ := hexp
  have hdC : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hlog : Complex.log l₁ = (m : ℂ) * Real.pi / (d : ℂ) * Complex.I := by
    field_simp [hdC]; linear_combination hm / 2
  have hl1_eq : l₁ = Complex.exp ((m : ℂ) * Real.pi / (d : ℂ) * Complex.I) := by
    rw [← hlog, Complex.exp_log hl1_ne]
  have hl2_eq : l₂ = Complex.exp (-((m : ℂ) * Real.pi / (d : ℂ) * Complex.I)) := by
    rw [Complex.exp_neg, ← hl1_eq]
    exact mul_left_cancel₀ hl1_ne (by rw [hprod, mul_inv_cancel₀ hl1_ne])
  refine ⟨m, ?_⟩
  have hneg : -((m : ℂ) * Real.pi / (d : ℂ)) * Complex.I =
      -((m : ℂ) * Real.pi / (d : ℂ) * Complex.I) := by ring
  rw [← hsum, hl1_eq, hl2_eq, Complex.cos, hneg]; ring

private lemma sl2_proj_order_M0 {k : ℤ} (hk : 3 ≤ k.natAbs) {M₀ : Mat2C}
    (hdet : M₀.det = 1) (htr : M₀.trace = 2 * Complex.cos (Real.pi / (k : ℂ)))
    {d : ℕ} (hpow : M₀ ^ d = 1 ∨ M₀ ^ d = -1) :
    k.natAbs ∣ d := by
  set z₀ : ℂ := Complex.exp (Real.pi * Complex.I / (k : ℂ))
  have hcos : 2 * Complex.cos (Real.pi / (k : ℂ)) = z₀ + z₀⁻¹ := by
    rw [Complex.cos, ← Complex.exp_neg]
    have ha : (Real.pi : ℂ) / (k : ℂ) * Complex.I = Real.pi * Complex.I / (k : ℂ) := by ring
    have hb : -((Real.pi : ℂ) / (k : ℂ)) * Complex.I = -(Real.pi * Complex.I / (k : ℂ)) := by ring
    rw [ha, hb]; ring
  have hdet0 : (M₀ - z₀ • (1 : Mat2C)).det = 0 := by
    have h1 : (M₀ - z₀ • (1 : Mat2C)).det = z₀ ^ 2 - M₀.trace * z₀ + M₀.det := by
      simp [Matrix.det_fin_two, Matrix.trace, Fin.sum_univ_two]; ring
    rw [h1, htr, hcos, hdet]
    have hzi : z₀⁻¹ * z₀ = 1 := inv_mul_cancel₀ (Complex.exp_ne_zero _)
    linear_combination -hzi
  obtain ⟨v, hvne, hv0⟩ := exists_eigenvector_of_det_zero hdet0
  have hMv : M₀.mulVec v = z₀ • v := by
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec] at hv0
    exact sub_eq_zero.mp hv0
  have hMpow : ∀ n : ℕ, (M₀ ^ n).mulVec v = (z₀ ^ n) • v := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, hMv, smul_smul, mul_comm,
        ← pow_succ']
  have hzpow : z₀ ^ d = 1 ∨ z₀ ^ d = -1 := by
    rcases hpow with h | h
    · left
      have h1 := hMpow d; rw [h, Matrix.one_mulVec] at h1
      have h2 : (z₀ ^ d - 1) • v = 0 := by rw [sub_smul, one_smul, h1.symm, sub_self]
      exact sub_eq_zero.mp ((smul_eq_zero.mp h2).resolve_right hvne)
    · right
      have h1 := hMpow d; rw [h, Matrix.neg_mulVec, Matrix.one_mulVec] at h1
      have h2 : (z₀ ^ d + 1) • v = 0 := by rw [add_smul, one_smul, h1.symm, neg_add_cancel]
      exact eq_neg_of_add_eq_zero_left ((smul_eq_zero.mp h2).resolve_right hvne)
  have hz2d : z₀ ^ (2 * d) = 1 := by
    rw [mul_comm, pow_mul]; rcases hzpow with h | h <;> simp [h]
  have hexp1 : Complex.exp ((2 * d : ℕ) * (Real.pi * Complex.I / (k : ℂ))) = 1 := by
    rw [Complex.exp_nat_mul]; exact hz2d
  rw [Complex.exp_eq_one_iff] at hexp1
  obtain ⟨m, hm⟩ := hexp1
  have hkC : (k : ℂ) ≠ 0 := Int.cast_ne_zero.mpr (by omega)
  have hd_eq : ((d : ℤ) : ℂ) = (m : ℂ) * (k : ℂ) := by
    have h1 := congr_arg (· * (k : ℂ)) hm
    push_cast at h1 ⊢
    field_simp [hkC] at h1
    linear_combination h1
  have hd_int : (d : ℤ) = m * k := by exact_mod_cast hd_eq
  have hdvd_int : k ∣ (d : ℤ) := ⟨m, by linarith⟩
  simpa using Int.natAbs_dvd_natAbs.mpr hdvd_int

private lemma exists_abs_cos_frac {nu : ℂ} {m : ℤ} {d : ℕ} (hd : 0 < d)
    (h : Complex.cos (Real.pi * nu) = Complex.cos ((m : ℂ) * Real.pi / (d : ℂ))) :
    ∃ j : ℕ, j < d ∧
      |Real.cos (Real.pi * (j : ℝ) / (d : ℝ))| = |Real.cos ((m : ℝ) * Real.pi / (d : ℝ))| ∧
      (∃ p : ℤ, nu = (j : ℂ) / (d : ℂ) + (p : ℂ) ∨ -nu = (j : ℂ) / (d : ℂ) + (p : ℂ)) := by
  set rem := m % (d : ℤ)
  have hrem_nn : 0 ≤ rem := Int.emod_nonneg m (by omega)
  have hrem_lt : rem < (d : ℤ) := Int.emod_lt_of_pos m (by omega)
  set j : ℕ := rem.toNat
  have hj_eq : (j : ℤ) = rem := Int.toNat_of_nonneg hrem_nn
  have hj_lt : j < d := by omega
  set q : ℤ := m / (d : ℤ)
  have hm_eq : m = (d : ℤ) * q + (j : ℤ) := by
    rw [hj_eq]; exact (Int.mul_ediv_add_emod m (d : ℤ)).symm
  have hdC : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hdR : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [Complex.cos_eq_cos_iff] at h
  obtain ⟨t, ht⟩ := h
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hfrac : (m : ℂ) / (d : ℂ) = (j : ℂ) / (d : ℂ) + (q : ℂ) := by
    rw [hm_eq]; push_cast; field_simp [hdC]; ring
  refine ⟨j, hj_lt, ?_, ?_⟩
  · have harg : (m : ℝ) * Real.pi / (d : ℝ) = Real.pi * (j : ℝ) / (d : ℝ) + (q : ℝ) * Real.pi := by
      rw [hm_eq]; push_cast; field_simp [hdR]; ring
    rw [harg, Real.cos_add_int_mul_pi, abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul]
  · rcases ht with ht | ht
    · refine ⟨q - 2 * t, Or.inl ?_⟩
      have h1 : nu = (m : ℂ) / (d : ℂ) - 2 * (t : ℂ) := by
        apply mul_left_cancel₀ hpi; linear_combination -ht
      rw [h1, hfrac]; push_cast; ring
    · refine ⟨q - 2 * t, Or.inr ?_⟩
      have h1 : -nu = (m : ℂ) / (d : ℂ) - 2 * (t : ℂ) := by
        apply mul_left_cancel₀ hpi; linear_combination -ht
      rw [h1, hfrac]; push_cast; ring

private lemma abs_sin_pi_div_int_eq_natAbs (k : ℤ) :
    |Real.sin (Real.pi / (k : ℝ))| = |Real.sin (Real.pi / (k.natAbs : ℝ))| := by
  rcases Int.natAbs_eq k with hk | hk
  · have hc : (k : ℝ) = (k.natAbs : ℝ) := by
      simpa only [Int.cast_natCast] using congr_arg (Int.cast (R := ℝ)) hk
    rw [hc]
  · have hc : (k : ℝ) = -(k.natAbs : ℝ) := by
      simpa only [Int.cast_neg, Int.cast_natCast] using congr_arg (Int.cast (R := ℝ)) hk
    rw [hc, div_neg, Real.sin_neg, abs_neg]

private lemma finite_kimura_of_orders {k : ℤ} (hk3 : 3 ≤ k.natAbs) {nu : ℂ}
    {r : ℝ} (hr : |r| < 1)
    (hcos_r : Complex.cos (Real.pi * nu) = ((-r * Real.sin (Real.pi / (k : ℝ)) : ℝ) : ℂ))
    {d : ℕ} (hd : d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5)
    (hk_in : (d = 2 ∧ (k.natAbs = 3 ∨ k.natAbs = 4 ∨ k.natAbs = 5)) ∨
      (d = 3 ∧ (k.natAbs = 3 ∨ k.natAbs = 4 ∨ k.natAbs = 5)) ∨
      (d = 4 ∧ (k.natAbs = 3 ∨ k.natAbs = 4)) ∨
      (d = 5 ∧ (k.natAbs = 3 ∨ k.natAbs = 5)))
    {m : ℤ} (hcos_m : Complex.cos (Real.pi * nu) = Complex.cos ((m : ℂ) * Real.pi / (d : ℂ))) :
    IsKimuraDihedralExponent k nu ∨ IsKimuraFiniteGroupExponent k nu := by
  have hd_pos : 0 < d := by rcases hd with rfl | rfl | rfl | rfl <;> omega
  obtain ⟨j, hj_lt, habs_cos, ⟨p, hp⟩⟩ := exists_abs_cos_frac hd_pos hcos_m
  have hcos_real : Real.cos ((m : ℝ) * Real.pi / (d : ℝ)) = -r * Real.sin (Real.pi / (k : ℝ)) := by
    have h1 := hcos_r.symm.trans hcos_m
    have hcast : Complex.cos ((m : ℂ) * Real.pi / (d : ℂ)) =
        ((Real.cos ((m : ℝ) * Real.pi / (d : ℝ)) : ℝ) : ℂ) := by
      rw [Complex.ofReal_cos]; congr 1; push_cast; ring
    rw [hcast] at h1
    exact (Complex.ofReal_inj.mp h1).symm
  have hstrict :
      |Real.cos (Real.pi * (j : ℝ) / (d : ℝ))| < |Real.sin (Real.pi / (k.natAbs : ℝ))| := by
    rw [habs_cos, hcos_real, abs_mul, abs_neg, ← abs_sin_pi_div_int_eq_natAbs]
    have hsin_pos : 0 < |Real.sin (Real.pi / (k : ℝ))| := by
      rw [abs_sin_pi_div_int_eq_natAbs, abs_pos]
      apply ne_of_gt
      apply Real.sin_pos_of_pos_of_lt_pi
      · exact div_pos Real.pi_pos (Nat.cast_pos.mpr (by omega))
      · have h1 : (1 : ℝ) < (k.natAbs : ℝ) := by exact_mod_cast (by omega : 1 < k.natAbs)
        exact div_lt_self Real.pi_pos h1
    calc |r| * |Real.sin (Real.pi / (k : ℝ))| < 1 * |Real.sin (Real.pi / (k : ℝ))| :=
          mul_lt_mul_of_pos_right hr hsin_pos
      _ = |Real.sin (Real.pi / (k : ℝ))| := one_mul _
  have hj_ne0 : j ≠ 0 := by
    intro h0
    rw [h0] at hstrict
    simp only [Nat.cast_zero, mul_zero, zero_div, Real.cos_zero, abs_one] at hstrict
    have hle1 : |Real.sin (Real.pi / (k.natAbs : ℝ))| ≤ 1 := Real.abs_sin_le_one _
    linarith
  have hdihedral_of_half : (∃ q : ℤ, nu = (1 / 2 : ℂ) + (q : ℂ) ∨ -nu = (1 / 2 : ℂ) + (q : ℂ)) →
      IsKimuraDihedralExponent k nu := by
    rintro ⟨q, hq | hq⟩
    · rw [isKimuraDihedralExponent_iff]; right; right; exact ⟨q, by linear_combination hq⟩
    · rw [isKimuraDihedralExponent_iff]; right; right
      refine ⟨-q - 1, ?_⟩; push_cast; linear_combination -hq
  have hk_cases : ∀ n : ℕ, k.natAbs = n → k = (n : ℤ) ∨ k = -(n : ℤ) := fun n hn ↦
    Int.natAbs_eq_iff.mp hn
  rcases hk_in with ⟨rfl, hk345⟩ | ⟨rfl, hk345⟩ | ⟨rfl, hk34⟩ | ⟨rfl, hk35⟩
  · have hj1 : j = 1 := by omega
    subst hj1
    left; apply hdihedral_of_half
    exact ⟨p, by simpa using hp⟩
  · have h13 : ∃ q : ℤ, nu = (1 / 3 : ℂ) + (q : ℂ) ∨ -nu = (1 / 3 : ℂ) + (q : ℂ) := by
      have hj12 : j = 1 ∨ j = 2 := by omega
      rcases hj12 with rfl | rfl
      · exact ⟨p, by simpa using hp⟩
      · refine ⟨-p - 1, ?_⟩
        rcases hp with h | h
        · right; push_cast at h ⊢; linear_combination -h
        · left; push_cast at h ⊢; linear_combination -h
    right; rw [isKimuraFiniteGroupExponent_iff]
    rcases hk345 with h3 | h4 | h5
    · left; exact ⟨hk_cases 3 h3, Or.inl h13⟩
    · right; left; exact ⟨hk_cases 4 h4, h13⟩
    · right; right; exact ⟨hk_cases 5 h5, Or.inl h13⟩
  · have hj123 : j = 1 ∨ j = 2 ∨ j = 3 := by omega
    rcases hj123 with rfl | rfl | rfl
    · rcases hk34 with h3 | h4
      · right; rw [isKimuraFiniteGroupExponent_iff]
        left; exact ⟨hk_cases 3 h3, Or.inr (Or.inl ⟨p, by simpa using hp⟩)⟩
      · exfalso
        rw [h4] at hstrict
        have heq : Real.cos (Real.pi * (1 : ℝ) / 4) = Real.sin (Real.pi / 4) := by
          rw [mul_one, Real.cos_pi_div_four, Real.sin_pi_div_four]
        simp only [Nat.cast_one, Nat.cast_ofNat] at hstrict
        rw [heq] at hstrict
        exact lt_irrefl _ hstrict
    · left; apply hdihedral_of_half
      refine ⟨p, ?_⟩
      rcases hp with h | h
      · left; push_cast at h ⊢; linear_combination h
      · right; push_cast at h ⊢; linear_combination h
    · rcases hk34 with h3 | h4
      · right; rw [isKimuraFiniteGroupExponent_iff]
        left; refine ⟨hk_cases 3 h3, Or.inr (Or.inl ⟨-p - 1, ?_⟩)⟩
        rcases hp with h | h
        · right; push_cast at h ⊢; linear_combination -h
        · left; push_cast at h ⊢; linear_combination -h
      · exfalso
        rw [h4] at hstrict
        have heq : |Real.cos (Real.pi * (3 : ℝ) / 4)| = |Real.sin (Real.pi / 4)| := by
          have h1 : Real.pi * (3 : ℝ) / 4 = Real.pi - Real.pi / 4 := by ring
          rw [h1, Real.cos_pi_sub, abs_neg, Real.cos_pi_div_four, Real.sin_pi_div_four]
        simp only [Nat.cast_ofNat] at hstrict
        rw [heq] at hstrict
        exact lt_irrefl _ hstrict
  · have hj1234 : j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by omega
    have hcos_gt_sin5 : Real.sin (Real.pi / 5) < Real.cos (Real.pi / 5) := by
      rw [← Real.sin_pi_div_two_sub]
      have harg : Real.pi / 2 - Real.pi / 5 = 3 * Real.pi / 10 := by ring
      rw [harg]
      exact Real.strictMonoOn_sin
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
        (by linarith [Real.pi_pos])
    have hsin5_pos : 0 < Real.sin (Real.pi / 5) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
    rcases hj1234 with rfl | rfl | rfl | rfl
    · rcases hk35 with h3 | h5
      · right; rw [isKimuraFiniteGroupExponent_iff]
        left; exact ⟨hk_cases 3 h3, Or.inr (Or.inr (Or.inl ⟨p, by simpa using hp⟩))⟩
      · exfalso
        rw [h5] at hstrict
        simp only [Nat.cast_one, mul_one, Nat.cast_ofNat] at hstrict
        rw [abs_of_pos hsin5_pos, abs_of_pos (lt_trans hsin5_pos hcos_gt_sin5)] at hstrict
        linarith
    · have h25 : ∃ q : ℤ, nu = (2 / 5 : ℂ) + (q : ℂ) ∨ -nu = (2 / 5 : ℂ) + (q : ℂ) :=
        ⟨p, by simpa using hp⟩
      right; rw [isKimuraFiniteGroupExponent_iff]
      rcases hk35 with h3 | h5
      · left; exact ⟨hk_cases 3 h3, Or.inr (Or.inr (Or.inr h25))⟩
      · right; right; exact ⟨hk_cases 5 h5, Or.inr h25⟩
    · have h25 : ∃ q : ℤ, nu = (2 / 5 : ℂ) + (q : ℂ) ∨ -nu = (2 / 5 : ℂ) + (q : ℂ) := by
        refine ⟨-p - 1, ?_⟩
        rcases hp with h | h
        · right; push_cast at h ⊢; linear_combination -h
        · left; push_cast at h ⊢; linear_combination -h
      right; rw [isKimuraFiniteGroupExponent_iff]
      rcases hk35 with h3 | h5
      · left; exact ⟨hk_cases 3 h3, Or.inr (Or.inr (Or.inr h25))⟩
      · right; right; exact ⟨hk_cases 5 h5, Or.inr h25⟩
    · rcases hk35 with h3 | h5
      · right; rw [isKimuraFiniteGroupExponent_iff]
        left; refine ⟨hk_cases 3 h3, Or.inr (Or.inr (Or.inl ⟨-p - 1, ?_⟩))⟩
        rcases hp with h | h
        · right; push_cast at h ⊢; linear_combination -h
        · left; push_cast at h ⊢; linear_combination -h
      · exfalso
        rw [h5] at hstrict
        simp only [Nat.cast_ofNat] at hstrict
        have h45 : Real.pi * 4 / 5 = Real.pi - Real.pi / 5 := by ring
        rw [h45, Real.cos_pi_sub, abs_neg, abs_of_pos hsin5_pos,
          abs_of_pos (lt_trans hsin5_pos hcos_gt_sin5)] at hstrict
        linarith

private lemma finite_su2_case {k : ℤ} (hk : k ≠ 0) (hk2 : k ≠ 2) (hkn2 : k ≠ -2) {nu : ℂ}
    {M₀ M₁ : SL2C}
    (htr₀ : M₀.1.trace = 2 * Complex.cos (Real.pi / (k : ℂ)))
    (htr₁ : M₁.1.trace = 0)
    (htr₀₁ : (M₀.1 * M₁.1).trace = 2 * Complex.cos (Real.pi * nu))
    (hnred : ¬ Sl2HasCommonEigenvector (Subgroup.closure ({M₀, M₁} : Set SL2C)))
    (hndih : ¬ Sl2PreservesLinePair (Subgroup.closure ({M₀, M₁} : Set SL2C)))
    [Finite (Subgroup.closure ({M₀, M₁} : Set SL2C))] :
    IsKimuraDihedralExponent k nu ∨ IsKimuraFiniteGroupExponent k nu := by
  set H := Subgroup.closure ({M₀, M₁} : Set SL2C)
  obtain ⟨R, hRdet, hRsu2⟩ := su2_unitarize (H := H)
  have hRinv : R * R⁻¹ = 1 := Matrix.mul_nonsing_inv R (isUnit_iff_ne_zero.mpr hRdet)
  have hRinv' : R⁻¹ * R = 1 := Matrix.nonsing_inv_mul R (isUnit_iff_ne_zero.mpr hRdet)
  let conjSL : SL2C →* SL2C :=
    { toFun := fun g ↦ ⟨R * g.1 * R⁻¹, by
        rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_nonsing_inv, g.2, mul_one,
          Ring.mul_inverse_cancel _ (isUnit_iff_ne_zero.mpr hRdet)]⟩
      map_one' := by apply Subtype.ext; change R * 1 * R⁻¹ = 1; rw [Matrix.mul_one, hRinv]
      map_mul' := fun x y ↦ by
        apply Subtype.ext
        change R * (x.1 * y.1) * R⁻¹ = (R * x.1 * R⁻¹) * (R * y.1 * R⁻¹)
        calc R * (x.1 * y.1) * R⁻¹ = R * x.1 * (R⁻¹ * R) * y.1 * R⁻¹ := by
              rw [hRinv', Matrix.mul_one]; simp only [Matrix.mul_assoc]
          _ = (R * x.1 * R⁻¹) * (R * y.1 * R⁻¹) := by simp only [Matrix.mul_assoc] }
  let U : Subgroup SL2C := H.map conjSL
  have hUfin : Finite U := by
    refine Finite.of_surjective (fun g : H ↦ (⟨conjSL g.1, ⟨g.1, g.2, rfl⟩⟩ : U)) ?_
    rintro ⟨_, g, hg, rfl⟩; exact ⟨⟨g, hg⟩, rfl⟩
  have hUsu2 : ∀ g ∈ U, IsSU2Matrix g.1 := by
    rintro _ ⟨g, hg, rfl⟩; exact hRsu2 g hg
  have hUnred : ¬ Sl2HasCommonEigenvector U := by
    intro h
    obtain ⟨v, hv, heig⟩ := sl2HasCommonEigenvector_iff.mp h
    apply hnred
    rw [sl2HasCommonEigenvector_iff]
    refine ⟨R⁻¹.mulVec v, fun h0 ↦ hv (by
      calc v = (R * R⁻¹).mulVec v := by rw [hRinv, Matrix.one_mulVec]
        _ = R.mulVec (R⁻¹.mulVec v) := by rw [← Matrix.mulVec_mulVec]
        _ = 0 := by rw [h0, Matrix.mulVec_zero]), fun g hg ↦ ?_⟩
    obtain ⟨c, hc⟩ := heig (conjSL g) ⟨g, hg, rfl⟩
    refine ⟨c, ?_⟩
    have hc' : R.mulVec (g.1.mulVec (R⁻¹.mulVec v)) = c • v := by
      change (R * g.1 * R⁻¹).mulVec v = c • v at hc
      rwa [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec] at hc
    calc g.1.mulVec (R⁻¹.mulVec v)
        = (R⁻¹ * R).mulVec (g.1.mulVec (R⁻¹.mulVec v)) := by rw [hRinv', Matrix.one_mulVec]
      _ = R⁻¹.mulVec (R.mulVec (g.1.mulVec (R⁻¹.mulVec v))) := by rw [← Matrix.mulVec_mulVec]
      _ = R⁻¹.mulVec (c • v) := by rw [hc']
      _ = c • R⁻¹.mulVec v := Matrix.mulVec_smul _ _ _
  have hUndih : ¬ Sl2PreservesLinePair U := by
    intro h
    obtain ⟨v₁, v₂, hdet, hpres⟩ := sl2PreservesLinePair_iff.mp h
    apply hndih
    rw [sl2PreservesLinePair_iff]
    have hdet' : (Matrix.of ![R⁻¹.mulVec v₁, R⁻¹.mulVec v₂]).det ≠ 0 := by
      have hmat : (Matrix.of ![R⁻¹.mulVec v₁, R⁻¹.mulVec v₂]).transpose =
          R⁻¹ * (Matrix.of ![v₁, v₂]).transpose := by
        ext i j; fin_cases j <;>
          simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      rw [← Matrix.det_transpose, hmat, Matrix.det_mul, Matrix.det_nonsing_inv,
        Matrix.det_transpose, Ring.inverse_eq_inv']
      exact mul_ne_zero (inv_ne_zero hRdet) hdet
    refine ⟨R⁻¹.mulVec v₁, R⁻¹.mulVec v₂, hdet', fun g hg ↦ ?_⟩
    have hpull : ∀ (u w : Fin 2 → ℂ) (c : ℂ), (conjSL g).1.mulVec u = c • w →
        g.1.mulVec (R⁻¹.mulVec u) = c • (R⁻¹.mulVec w) := by
      intro u w c hc
      have hc' : R.mulVec (g.1.mulVec (R⁻¹.mulVec u)) = c • w := by
        change (R * g.1 * R⁻¹).mulVec u = c • w at hc
        rwa [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec] at hc
      calc g.1.mulVec (R⁻¹.mulVec u)
          = (R⁻¹ * R).mulVec (g.1.mulVec (R⁻¹.mulVec u)) := by rw [hRinv', Matrix.one_mulVec]
        _ = R⁻¹.mulVec (R.mulVec (g.1.mulVec (R⁻¹.mulVec u))) := by rw [← Matrix.mulVec_mulVec]
        _ = R⁻¹.mulVec (c • w) := by rw [hc']
        _ = c • R⁻¹.mulVec w := Matrix.mulVec_smul _ _ _
    rcases hpres (conjSL g) ⟨g, hg, rfl⟩ with ⟨c₁, c₂, h1, h2⟩ | ⟨c₁, c₂, h1, h2⟩
    · exact Or.inl ⟨c₁, c₂, hpull v₁ v₁ c₁ h1, hpull v₂ v₂ c₂ h2⟩
    · exact Or.inr ⟨c₁, c₂, hpull v₁ v₂ c₁ h1, hpull v₂ v₁ c₂ h2⟩
  let U₀ : SL2C := conjSL M₀
  let U₁ : SL2C := conjSL M₁
  have hU₀mem : U₀ ∈ U := ⟨M₀, Subgroup.subset_closure (by simp), rfl⟩
  have hU₁mem : U₁ ∈ U := ⟨M₁, Subgroup.subset_closure (by simp), rfl⟩
  have hU₀tr : U₀.1.trace = 2 * Complex.cos (Real.pi / (k : ℂ)) := by
    change (R * M₀.1 * R⁻¹).trace = _
    rw [Matrix.trace_mul_cycle, hRinv', Matrix.one_mul, htr₀]
  have hU₁tr : U₁.1.trace = 0 := by
    change (R * M₁.1 * R⁻¹).trace = _
    rw [Matrix.trace_mul_cycle, hRinv', Matrix.one_mul, htr₁]
  have hU₀₁tr : (U₀.1 * U₁.1).trace = 2 * Complex.cos (Real.pi * nu) := by
    have hprod : U₀.1 * U₁.1 = (conjSL (M₀ * M₁)).1 := by rw [map_mul]; rfl
    rw [hprod]
    change (R * (M₀.1 * M₁.1) * R⁻¹).trace = _
    rw [Matrix.trace_mul_cycle, hRinv', Matrix.one_mul, htr₀₁]
  have hUnred2 : ¬ ∃ v : Fin 2 → ℂ, v ≠ 0 ∧ (∃ c₀ : ℂ, U₀.1.mulVec v = c₀ • v) ∧
      (∃ c₁ : ℂ, U₁.1.mulVec v = c₁ • v) := by
    rintro ⟨v, hv, ⟨c₀, hc₀⟩, ⟨c₁, hc₁⟩⟩
    apply hUnred
    rw [sl2HasCommonEigenvector_iff]
    refine ⟨v, hv, ?_⟩
    rintro _ ⟨g, hg, rfl⟩
    induction hg using Subgroup.closure_induction with
    | mem x hx =>
      rcases hx with rfl | rfl
      · exact ⟨c₀, hc₀⟩
      · exact ⟨c₁, hc₁⟩
    | one => exact ⟨1, by rw [map_one]; simp⟩
    | mul x y _ _ hx hy =>
      obtain ⟨cx, hcx⟩ := hx
      obtain ⟨cy, hcy⟩ := hy
      refine ⟨cx * cy, ?_⟩
      rw [map_mul]
      change ((conjSL x).1 * (conjSL y).1).mulVec v = _
      rw [← Matrix.mulVec_mulVec, hcy, Matrix.mulVec_smul, hcx, smul_smul, mul_comm]
    | inv x _ hx =>
      obtain ⟨cx, hcx⟩ := hx
      have h1 : (conjSL x⁻¹).1.mulVec ((conjSL x).1.mulVec v) = v := by
        rw [Matrix.mulVec_mulVec]
        change (conjSL x⁻¹ * conjSL x).1.mulVec v = v
        rw [← map_mul, inv_mul_cancel, map_one]; simp
      have hcxne : cx ≠ 0 := fun h0 ↦ by
        rw [h0, zero_smul] at hcx; rw [hcx, Matrix.mulVec_zero] at h1; exact hv h1.symm
      rw [hcx, Matrix.mulVec_smul] at h1
      refine ⟨cx⁻¹, ?_⟩
      calc (conjSL x⁻¹).1.mulVec v = cx⁻¹ • (cx • (conjSL x⁻¹).1.mulVec v) := by
            rw [smul_smul, inv_mul_cancel₀ hcxne, one_smul]
        _ = cx⁻¹ • v := by rw [h1]
  obtain ⟨r, hr_lt, hcos_r⟩ := su2_angle_bound (hUsu2 U₀ hU₀mem) (hUsu2 U₁ hU₁mem)
    hU₀tr hU₁tr hU₀₁tr hUnred2
  have hk3 : 3 ≤ k.natAbs := by
    have hsin_ne : Real.sin (Real.pi / (k : ℝ)) ≠ 0 := by
      intro h0
      have hk1 : k = 1 ∨ k = -1 := by
        rw [Real.sin_eq_zero_iff] at h0
        obtain ⟨n, hn⟩ := h0
        have hkR : (k : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hk
        have h1 : (1 : ℝ) = (n : ℝ) * (k : ℝ) := by
          field_simp [hkR] at hn
          linarith
        have h1Z : (1 : ℤ) = n * k := by exact_mod_cast h1
        have hdvd : k ∣ 1 := ⟨n, by linarith⟩
        exact Int.isUnit_iff.mp (isUnit_of_dvd_one hdvd)
      have hU₀pm : U₀.1 = 1 ∨ U₀.1 = -1 := by
        obtain ⟨h11, h10, hnorm⟩ := su2_entries (hUsu2 U₀ hU₀mem)
        have htr_pm : U₀.1.trace = -2 := by
          rw [hU₀tr]
          rcases hk1 with rfl | rfl
          · simp [Complex.cos_pi]
          · rw [show (Real.pi : ℂ) / ((-1 : ℤ) : ℂ) = -Real.pi by push_cast; ring,
              Complex.cos_neg, Complex.cos_pi]; ring
        have hre : (U₀.1 0 0).re = -1 := by
          rw [Matrix.trace_fin_two, h11] at htr_pm
          have := congr_arg Complex.re htr_pm
          simp at this; linarith
        have him : (U₀.1 0 0).im = 0 := by
          nlinarith [sq_nonneg (U₀.1 0 1).re, sq_nonneg (U₀.1 0 1).im]
        have hbr : (U₀.1 0 1).re = 0 := by
          nlinarith [sq_nonneg (U₀.1 0 0).im, sq_nonneg (U₀.1 0 1).im]
        have hbi : (U₀.1 0 1).im = 0 := by
          nlinarith [sq_nonneg (U₀.1 0 0).im, sq_nonneg (U₀.1 0 1).re]
        have hb0 : U₀.1 0 1 = 0 := Complex.ext hbr hbi
        right; ext i j; fin_cases i <;> fin_cases j <;> dsimp
        · exact Complex.ext (by simp [hre]) (by simp [him])
        · simpa using hb0
        · simp [h10, hb0]
        · change U₀.1 1 1 = -1
          rw [h11]; exact Complex.ext (by simp [hre]) (by simp [him])
      apply hUnred2
      have hdetI : (U₁.1 - Complex.I • (1 : Mat2C)).det = 0 := by
        have h1 : (U₁.1 - Complex.I • (1 : Mat2C)).det =
            Complex.I ^ 2 - U₁.1.trace * Complex.I + U₁.1.det := by
          rw [Matrix.det_fin_two, Matrix.trace_fin_two, Matrix.det_fin_two]
          simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
            mul_one, mul_zero, sub_zero, ↓reduceIte, zero_ne_one, one_ne_zero]
          ring
        rw [h1, hU₁tr, U₁.2, Complex.I_sq]; ring
      obtain ⟨v, hvne, hv1⟩ := exists_eigenvector_of_det_zero hdetI
      have hU₁v : U₁.1.mulVec v = Complex.I • v := by
        rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec] at hv1
        exact sub_eq_zero.mp hv1
      rcases hU₀pm with h1 | h1
      · exact ⟨v, hvne, ⟨1, by simp [h1]⟩, ⟨Complex.I, hU₁v⟩⟩
      · exact ⟨v, hvne, ⟨-1, by rw [h1, Matrix.neg_mulVec, Matrix.one_mulVec, neg_one_smul]⟩,
          ⟨Complex.I, hU₁v⟩⟩
    have hkne1 : k ≠ 1 := fun h ↦ hsin_ne (by simp [h])
    have hknen1 : k ≠ -1 := fun h ↦ hsin_ne (by
      rw [h, show Real.pi / ((-1 : ℤ) : ℝ) = -Real.pi by push_cast; ring,
        Real.sin_neg, Real.sin_pi, neg_zero])
    have hnat_ne : k.natAbs ≠ 0 ∧ k.natAbs ≠ 1 ∧ k.natAbs ≠ 2 := by
      refine ⟨Int.natAbs_ne_zero.mpr hk, ?_, ?_⟩
      · intro h; rcases Int.natAbs_eq_iff.mp h with rfl | rfl <;> contradiction
      · intro h; rcases Int.natAbs_eq_iff.mp h with rfl | rfl <;> contradiction
    omega
  have hU₀ne_pm : U₀.1 ≠ 1 ∧ U₀.1 ≠ -1 := by
    have hcos_lt1 : |Real.cos (Real.pi / (k.natAbs : ℝ))| < 1 := by
      have hpos : 0 < Real.pi / (k.natAbs : ℝ) := div_pos Real.pi_pos (Nat.cast_pos.mpr (by omega))
      have hlt : Real.pi / (k.natAbs : ℝ) < Real.pi :=
        div_lt_self Real.pi_pos (by exact_mod_cast (by omega : 1 < k.natAbs))
      have hlt1 : Real.cos (Real.pi / (k.natAbs : ℝ)) < 1 := by
        rw [← Real.cos_zero]
        exact Real.strictAntiOn_cos ⟨le_refl 0, le_of_lt Real.pi_pos⟩
          ⟨le_of_lt hpos, le_of_lt hlt⟩ hpos
      have hgt1 : -1 < Real.cos (Real.pi / (k.natAbs : ℝ)) := by
        rw [← Real.cos_pi]
        exact Real.strictAntiOn_cos ⟨le_of_lt hpos, le_of_lt hlt⟩
          ⟨le_of_lt Real.pi_pos, le_refl Real.pi⟩ hlt
      exact abs_lt.mpr ⟨hgt1, hlt1⟩
    have hcos_k : Real.cos (Real.pi / (k : ℝ)) = Real.cos (Real.pi / (k.natAbs : ℝ)) := by
      rcases Int.natAbs_eq k with h | h
      · have hc : (k : ℝ) = (k.natAbs : ℝ) := by
          simpa only [Int.cast_natCast] using congr_arg (Int.cast (R := ℝ)) h
        rw [hc]
      · have hc : (k : ℝ) = -(k.natAbs : ℝ) := by
          simpa only [Int.cast_neg, Int.cast_natCast] using congr_arg (Int.cast (R := ℝ)) h
        rw [hc, div_neg, Real.cos_neg]
    constructor
    · intro h1
      have ht := hU₀tr
      rw [h1] at ht
      have h1t : (1 : Mat2C).trace = 2 := by rw [Matrix.trace_fin_two]; simp; ring
      rw [h1t] at ht
      have hc1 : Complex.cos (Real.pi / (k : ℂ)) = 1 := by linear_combination -ht / 2
      have hre : Real.cos (Real.pi / (k : ℝ)) = 1 := by
        have hcast : Complex.cos (Real.pi / (k : ℂ)) =
            ((Real.cos (Real.pi / (k : ℝ)) : ℝ) : ℂ) := by
          rw [Complex.ofReal_cos]; congr 1; push_cast; ring
        rw [hcast] at hc1; exact Complex.ofReal_inj.mp (by simpa using hc1)
      rw [hcos_k] at hre; rw [hre, abs_one] at hcos_lt1; exact lt_irrefl _ hcos_lt1
    · intro h1
      have ht := hU₀tr
      rw [h1] at ht
      have h1t : (-1 : Mat2C).trace = -2 := by rw [Matrix.trace_fin_two]; simp; ring
      rw [h1t] at ht
      have hc1 : Complex.cos (Real.pi / (k : ℂ)) = -1 := by linear_combination -ht / 2
      have hre : Real.cos (Real.pi / (k : ℝ)) = -1 := by
        have hcast : Complex.cos (Real.pi / (k : ℂ)) =
            ((Real.cos (Real.pi / (k : ℝ)) : ℝ) : ℂ) := by
          rw [Complex.ofReal_cos]; congr 1; push_cast; ring
        rw [hcast] at hc1; exact Complex.ofReal_inj.mp (by simpa using hc1)
      rw [hcos_k] at hre; rw [hre, abs_neg, abs_one] at hcos_lt1; exact lt_irrefl _ hcos_lt1
  have horders := @pole_counting_orders U hUfin hUsu2 hUnred hUndih ⟨U₀, hU₀mem, hU₀ne_pm⟩
  let q₀ : U ⧸ sl2CenterSubgroup U := QuotientGroup.mk ⟨U₀, hU₀mem⟩
  let q₀₁ : U ⧸ sl2CenterSubgroup U := QuotientGroup.mk ⟨U₀ * U₁, U.mul_mem hU₀mem hU₁mem⟩
  have hpow_of_dvd : ∀ (g : U) {d : ℕ},
      orderOf (QuotientGroup.mk (s := sl2CenterSubgroup U) g) ∣ d →
      g.1.1 ^ d = 1 ∨ g.1.1 ^ d = -1 := by
    intro g d hdvd
    have hq1 : (QuotientGroup.mk (s := sl2CenterSubgroup U) g) ^ d = 1 :=
      orderOf_dvd_iff_pow_eq_one.mp hdvd
    have hmem : g ^ d ∈ sl2CenterSubgroup U := by
      have hq' : QuotientGroup.mk (s := sl2CenterSubgroup U) (g ^ d) =
          QuotientGroup.mk (s := sl2CenterSubgroup U) 1 := by
        simpa [QuotientGroup.mk_pow] using hq1
      rwa [QuotientGroup.eq, mul_one, inv_mem_iff] at hq'
    have hval : ∀ m : ℕ, (g ^ m).1.1 = g.1.1 ^ m := fun m ↦ by
      induction m with
      | zero => rfl
      | succ n ih =>
        rw [pow_succ, pow_succ]
        change (g ^ n).1.1 * g.1.1 = _
        rw [ih]
    rw [← hval d]
    exact mem_sl2CenterSubgroup_iff.mp hmem
  have hq₀_dvd : ∀ d : ℕ, orderOf q₀ ∣ d → k.natAbs ∣ d := fun d hdvd ↦
    sl2_proj_order_M0 hk3 U₀.2 hU₀tr (hpow_of_dvd ⟨U₀, hU₀mem⟩ hdvd)
  have hq₀₁_cos : ∀ d : ℕ, 0 < d → orderOf q₀₁ ∣ d →
      ∃ m : ℤ, Complex.cos (Real.pi * nu) = Complex.cos ((m : ℂ) * Real.pi / (d : ℂ)) := by
    intro d hd hdvd
    have hpow := hpow_of_dvd ⟨U₀ * U₁, U.mul_mem hU₀mem hU₁mem⟩ hdvd
    obtain ⟨m, hm⟩ := sl2_trace_of_pow_pm_one (U₀ * U₁).2 hd hpow
    change (U₀.1 * U₁.1).trace = _ at hm
    rw [hU₀₁tr] at hm
    exact ⟨m, by linear_combination hm / 2⟩
  rcases horders with hA4 | hS4 | hA5
  · have hk_eq3 : k.natAbs = 3 := by
      rcases hA4 q₀ with h2 | h3
      · have hd := hq₀_dvd 2 h2
        have hle := Nat.le_of_dvd (by decide) hd; omega
      · have hd := hq₀_dvd 3 h3
        have hle := Nat.le_of_dvd (by decide) hd; omega
    rcases hA4 q₀₁ with h2 | h3
    · obtain ⟨m, hm⟩ := hq₀₁_cos 2 (by decide) h2
      exact finite_kimura_of_orders hk3 hr_lt hcos_r (Or.inl rfl)
        (Or.inl ⟨rfl, Or.inl hk_eq3⟩) hm
    · obtain ⟨m, hm⟩ := hq₀₁_cos 3 (by decide) h3
      exact finite_kimura_of_orders hk3 hr_lt hcos_r (Or.inr (Or.inl rfl))
        (Or.inr (Or.inl ⟨rfl, Or.inl hk_eq3⟩)) hm
  · have hk_34 : k.natAbs = 3 ∨ k.natAbs = 4 := by
      rcases hS4 q₀ with h2 | h3 | h4
      · have hd := hq₀_dvd 2 h2
        have hle := Nat.le_of_dvd (by decide) hd; omega
      · have hd := hq₀_dvd 3 h3
        have hle := Nat.le_of_dvd (by decide) hd; omega
      · have hd := hq₀_dvd 4 h4
        have hle := Nat.le_of_dvd (by decide) hd
        have : k.natAbs = 3 ∨ k.natAbs = 4 := by omega
        rcases this with h | h
        · rw [h] at hd; omega
        · exact Or.inr h
    rcases hS4 q₀₁ with h2 | h3 | h4
    · obtain ⟨m, hm⟩ := hq₀₁_cos 2 (by decide) h2
      exact finite_kimura_of_orders hk3 hr_lt hcos_r (Or.inl rfl)
        (Or.inl ⟨rfl, hk_34.imp id Or.inl⟩) hm
    · obtain ⟨m, hm⟩ := hq₀₁_cos 3 (by decide) h3
      exact finite_kimura_of_orders hk3 hr_lt hcos_r (Or.inr (Or.inl rfl))
        (Or.inr (Or.inl ⟨rfl, hk_34.imp id Or.inl⟩)) hm
    · obtain ⟨m, hm⟩ := hq₀₁_cos 4 (by decide) h4
      exact finite_kimura_of_orders hk3 hr_lt hcos_r (Or.inr (Or.inr (Or.inl rfl)))
        (Or.inr (Or.inr (Or.inl ⟨rfl, hk_34⟩))) hm
  · have hk_35 : k.natAbs = 3 ∨ k.natAbs = 5 := by
      rcases hA5 q₀ with h2 | h3 | h5
      · have hd := hq₀_dvd 2 h2
        have hle := Nat.le_of_dvd (by decide) hd; omega
      · have hd := hq₀_dvd 3 h3
        have hle := Nat.le_of_dvd (by decide) hd; omega
      · have hd := hq₀_dvd 5 h5
        have hle := Nat.le_of_dvd (by decide) hd
        have : k.natAbs = 3 ∨ k.natAbs = 4 ∨ k.natAbs = 5 := by omega
        rcases this with h | h | h
        · rw [h] at hd; omega
        · rw [h] at hd; omega
        · exact Or.inr h
    rcases hA5 q₀₁ with h2 | h3 | h5
    · obtain ⟨m, hm⟩ := hq₀₁_cos 2 (by decide) h2
      exact finite_kimura_of_orders hk3 hr_lt hcos_r (Or.inl rfl)
        (Or.inl ⟨rfl, hk_35.imp id Or.inr⟩) hm
    · obtain ⟨m, hm⟩ := hq₀₁_cos 3 (by decide) h3
      exact finite_kimura_of_orders hk3 hr_lt hcos_r (Or.inr (Or.inl rfl))
        (Or.inr (Or.inl ⟨rfl, hk_35.imp id Or.inr⟩)) hm
    · obtain ⟨m, hm⟩ := hq₀₁_cos 5 (by decide) h5
      exact finite_kimura_of_orders hk3 hr_lt hcos_r (Or.inr (Or.inr (Or.inr rfl)))
        (Or.inr (Or.inr (Or.inr ⟨rfl, hk_35⟩))) hm

end OrderToKimura

section MainTheorem

/-- **Kimura Classification for Virtually Abelian $\mathrm{SL}_2(\mathbb{C})$ Monodromy**:
if $k \in \mathbb{Z} \setminus \{0, 2, -2\}$, $\nu \in \mathbb{C}$, and
$M_0, M_1 \in \mathrm{SL}_2(\mathbb{C})$ satisfy $\mathrm{tr}(M_0) = 2\cos(\pi / k)$,
$\mathrm{tr}(M_1) = 0$, and $\mathrm{tr}(M_0 M_1) = 2\cos(\pi \nu)$, and the generated subgroup
$H = \langle M_0, M_1 \rangle \le \mathrm{SL}_2(\mathbb{C})$ contains an abelian subgroup of
finite index, then $(k, \nu)$ satisfies Kimura's reducible, dihedral, or Schwarz finite-group
condition. -/
theorem kimura_of_sl2_virtuallyAbelian
    {k : ℤ} (hk : k ≠ 0) (hk2 : k ≠ 2) (hkn2 : k ≠ -2) {nu : ℂ}
    {M₀ M₁ : Matrix.SpecialLinearGroup (Fin 2) ℂ}
    (htr₀ : M₀.1.trace = 2 * Complex.cos (Real.pi / (k : ℂ)))
    (htr₁ : M₁.1.trace = 0)
    (htr₀₁ : (M₀.1 * M₁.1).trace = 2 * Complex.cos (Real.pi * nu))
    (hva : ∃ A : Subgroup (Subgroup.closure ({M₀, M₁} : Set (Matrix.SpecialLinearGroup (Fin 2) ℂ))),
      (∀ x ∈ A, ∀ y ∈ A, x * y = y * x) ∧
      Finite ((Subgroup.closure ({M₀, M₁} : Set (Matrix.SpecialLinearGroup (Fin 2) ℂ))) ⧸ A)) :
    IsKimuraReducibleExponent k nu ∨
      IsKimuraDihedralExponent k nu ∨
      IsKimuraFiniteGroupExponent k nu := by
  by_cases hred : Sl2HasCommonEigenvector (Subgroup.closure ({M₀, M₁} : Set SL2C))
  · exact Or.inl (reducible_of_hasCommonEigenvector hk htr₀ htr₁ htr₀₁ hred)
  · by_cases hdih : Sl2PreservesLinePair (Subgroup.closure ({M₀, M₁} : Set SL2C))
    · exact Or.inr (Or.inl (dihedral_of_preservesLinePair hk hk2 hkn2 htr₀ htr₀₁ hred hdih))
    · have hfin : Finite (Subgroup.closure ({M₀, M₁} : Set SL2C)) :=
        finite_of_virtuallyAbelian_primitive hred hdih hva
      exact Or.inr (@finite_su2_case k hk hk2 hkn2 nu M₀ M₁ htr₀ htr₁ htr₀₁ hred hdih hfin)

end MainTheorem

end Dynamics
