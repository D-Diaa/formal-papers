module

public import PaperLib.KnotTheory.TwoBridge.DoubleTwist
public import Mathlib.Basic.Complex.Basic
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.RingTheory.IntegralClosure.IsIntegral.Defs

import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group
import Mathlib.Tactic.LinearCombination

/-!
# Parabolic Representations and Riley Normal Form for Double-Twist Groups

Conjugation of irreducible trace-equal $\mathrm{SL}_2(F)$ pairs to Riley normal form,
commutativity of reducible parabolic representations of $G(J(k, 2n))$, conjugation of
non-abelian parabolic representations to parabolic Riley pairs, integral polynomial model
$P_{k, n}(Y) \in \mathbb{Z}[Y]$, root integrality and existence, and trefoil non-injectivity.
-/

@[expose] public section

open PaperLib.KnotTheory Matrix Polynomial
open scoped commutatorElement MatrixGroups

namespace KnotTheory.TwoBridge

/-! ### 1. Conjugation to Riley Normal Form and Parabolic Dichotomy -/

section RileyConjugation

private lemma mulVec_eq_smul_two {F : Type*} [CommRing F] (A : Matrix (Fin 2) (Fin 2) F)
    (v : Fin 2 → F) (μ : F) (h0 : A 0 0 * v 0 + A 0 1 * v 1 = μ * v 0)
    (h1 : A 1 0 * v 0 + A 1 1 * v 1 = μ * v 1) : A.mulVec v = μ • v :=
  funext fun i ↦ by fin_cases i <;> simpa [mulVec, dotProduct, Fin.sum_univ_two]

private lemma exists_eigenvector_sl2 {F : Type*} [Field F] (M : SL(2, F)) (μ : F)
    (hchar : μ ^ 2 - (M : Matrix (Fin 2) (Fin 2) F).trace * μ + 1 = 0) :
    ∃ v : Fin 2 → F, v ≠ 0 ∧ (M : Matrix (Fin 2) (Fin 2) F).mulVec v = μ • v := by
  set A := (M : Matrix (Fin 2) (Fin 2) F)
  have hdet : A 0 0 * A 1 1 - A 0 1 * A 1 0 = 1 := by have hd := M.2; rwa [det_fin_two] at hd
  rw [trace_fin_two] at hchar
  by_cases h1 : (![A 0 1, μ - A 0 0] : Fin 2 → F) ≠ 0
  · exact ⟨_, h1, mulVec_eq_smul_two A _ μ (by simp; ring)
      (by simp; linear_combination -hchar - hdet)⟩
  · by_cases h2 : (![μ - A 1 1, A 1 0] : Fin 2 → F) ≠ 0
    · exact ⟨_, h2, mulVec_eq_smul_two A _ μ (by simp; linear_combination -hchar - hdet)
        (by simp; ring)⟩
    · push Not at h1 h2
      exact ⟨![1, 0], fun h ↦ one_ne_zero (congr_fun h 0), mulVec_eq_smul_two A _ μ
        (by simp [(sub_eq_zero.mp (congr_fun h1 1)).symm]) (by simpa using congr_fun h2 1)⟩

private lemma det_ne_zero_of_not_isReducible_eigenvectors {F : Type*} [Field F] {A B : SL(2, F)}
    (hirr : ¬ Riley.IsReducibleSL2Family ![A, B]) {v₁ v₂ : Fin 2 → F}
    (hv₁ : v₁ ≠ 0) (hv₂ : v₂ ≠ 0) {c₁ c₂ : F}
    (hA : (A : Matrix (Fin 2) (Fin 2) F).mulVec v₁ = c₁ • v₁)
    (hB : (B : Matrix (Fin 2) (Fin 2) F).mulVec v₂ = c₂ • v₂) :
    v₁ 0 * v₂ 1 - v₁ 1 * v₂ 0 ≠ 0 := by
  intro hdet0; apply hirr; obtain ⟨c, hc, hv₂_eq⟩ : ∃ c : F, c ≠ 0 ∧ v₂ = c • v₁ := by
    by_cases h10 : v₁ 0 = 0
    · have h11 : v₁ 1 ≠ 0 := fun h ↦ hv₁ <| funext fun i ↦ by fin_cases i <;> assumption
      have h20 : v₂ 0 = 0 :=
        (mul_eq_zero.mp (by linear_combination -hdet0 + v₂ 1 * h10)).resolve_left h11
      have h21 : v₂ 1 ≠ 0 := fun h ↦ hv₂ <| funext fun i ↦ by fin_cases i <;> assumption
      exact ⟨v₂ 1 / v₁ 1, div_ne_zero h21 h11,
        funext fun i ↦ by fin_cases i <;> simp [h10, h20, div_mul_cancel₀ _ h11]⟩
    · have h20 : v₂ 0 ≠ 0 := fun h20' ↦ hv₂ <| funext fun i ↦ by
        rw [h20', mul_zero, sub_zero] at hdet0
        have h21 := (mul_eq_zero.mp hdet0).resolve_left h10; fin_cases i <;> assumption
      exact ⟨v₂ 0 / v₁ 0, div_ne_zero h20 h10, funext fun i ↦ by
        fin_cases i
        · simp [div_mul_cancel₀ _ h10]
        · simp only [Fin.mk_one, Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div]
          exact ((div_eq_iff h10).mpr (by linear_combination -hdet0)).symm⟩
  rw [Riley.isReducibleSL2Family_iff]; refine ⟨v₁, hv₁, fun i ↦ ?_⟩; fin_cases i
  · exact ⟨c₁, by simpa using hA⟩
  · refine ⟨c₂, ?_⟩; rw [hv₂_eq, mulVec_smul, smul_comm] at hB
    simpa [inv_smul_smul₀ hc] using congr_arg (fun w ↦ c⁻¹ • w) hB

private lemma exists_root_quadratic {F : Type*} [Field F] [IsAlgClosed F] (b c : F) :
    ∃ r : F, r ^ 2 + b * r + c = 0 := by
  let f : F[X] := X ^ 2 + (C b * X + C c)
  have hlt : (C b * X + C c : F[X]).degree < (X ^ 2 : F[X]).degree := by
    rw [degree_X_pow]; exact lt_of_le_of_lt (degree_add_le _ _) (max_lt (lt_of_le_of_lt
      (degree_mul_le _ _) (lt_of_le_of_lt (add_le_add degree_C_le (by rw [degree_X]))
      (by norm_num))) (lt_of_le_of_lt degree_C_le (by norm_num)))
  rcases IsAlgClosed.exists_root f
    (by rw [degree_add_eq_left_of_degree_lt hlt, degree_X_pow]; norm_num) with ⟨r, hr⟩
  rw [IsRoot.def] at hr; simp only [f, eval_add, eval_pow, eval_mul, eval_C, eval_X] at hr
  exact ⟨r, by linear_combination hr⟩

private lemma exists_sl2_conj_of_inv_matrix {F : Type*} [Field F] [IsAlgClosed F]
    (P₀ P₀inv : Matrix (Fin 2) (Fin 2) F) (hP₀ : P₀ * P₀inv = 1) :
    ∃ P : SL(2, F), ∀ M : SL(2, F),
      ((P * M * P⁻¹ : SL(2, F)) : Matrix (Fin 2) (Fin 2) F) =
        P₀ * (M : Matrix (Fin 2) (Fin 2) F) * P₀inv := by
  have hdet : P₀.det ≠ 0 := left_ne_zero_of_mul_eq_one (by rw [← det_mul, hP₀, det_one])
  rcases exists_root_quadratic 0 (-P₀.det) with ⟨s, hs0'⟩
  have hs : s ^ 2 = P₀.det := by linear_combination hs0'
  have hs0 : s ≠ 0 := fun h0 ↦ hdet (by rw [← hs, h0, zero_pow two_ne_zero])
  let P : SL(2, F) :=
    ⟨s⁻¹ • P₀, by rw [det_smul, Fintype.card_fin, inv_pow, hs, inv_mul_cancel₀ hdet]⟩
  let Q : SL(2, F) :=
    ⟨s • P₀inv, by rw [det_smul, Fintype.card_fin, hs, ← det_mul, hP₀, det_one]⟩
  have hPinv : P⁻¹ = Q := inv_eq_of_mul_eq_one_right <| Subtype.ext <| by
    change (s⁻¹ • P₀) * (s • P₀inv) = 1
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hs0, one_smul, hP₀]
  refine ⟨P, fun M ↦ ?_⟩; rw [hPinv, SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_mul]
  change (s⁻¹ • P₀) * (M : Matrix (Fin 2) (Fin 2) F) * (s • P₀inv) = _
  rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul, mul_inv_cancel₀ hs0, one_smul]

private lemma conj_sl2_col0 {F : Type*} [Field F] {Q Qinv : Matrix (Fin 2) (Fin 2) F}
    (hQ : Qinv * Q = 1) (M : SL(2, F)) {v : Fin 2 → F} (hQv : Q.mulVec ![1, 0] = v)
    {c : F} (hMv : (M : Matrix (Fin 2) (Fin 2) F).mulVec v = c • v) :
    (Qinv * M * Q) 0 0 = c ∧ (Qinv * M * Q) 1 0 = 0 ∧ (Qinv * M * Q) 1 1 = c⁻¹ ∧ c ≠ 0 := by
  have h : (Qinv * M * Q).mulVec ![1, 0] = c • ![1, 0] := by
    rw [← mulVec_mulVec, ← mulVec_mulVec, hQv, hMv, mulVec_smul, ← hQv, mulVec_mulVec,
      hQ, one_mulVec]
  obtain ⟨h00, h10⟩ : (Qinv * M * Q) 0 0 = c ∧ (Qinv * M * Q) 1 0 = 0 :=
    ⟨by simpa [mulVec, dotProduct] using congr_fun h 0,
     by simpa [mulVec, dotProduct] using congr_fun h 1⟩
  have hd : (Qinv * M * Q).det = 1 := by
    rw [det_mul, det_mul, M.2, mul_one, ← det_mul, hQ, det_one]
  rw [det_fin_two, h00, h10, mul_zero, sub_zero] at hd
  have hc : c ≠ 0 := fun h0 ↦ by rw [h0, zero_mul] at hd; exact zero_ne_one hd
  exact ⟨h00, h10, mul_left_cancel₀ hc (by rw [hd, mul_inv_cancel₀ hc]), hc⟩

private lemma conj_sl2_col1 {F : Type*} [Field F] {Q Qinv : Matrix (Fin 2) (Fin 2) F}
    (hQ : Qinv * Q = 1) (M : SL(2, F)) {v : Fin 2 → F} (hQv : Q.mulVec ![0, 1] = v)
    {c : F} (hMv : (M : Matrix (Fin 2) (Fin 2) F).mulVec v = c • v) :
    (Qinv * M * Q) 0 1 = 0 ∧ (Qinv * M * Q) 1 1 = c ∧ (Qinv * M * Q) 0 0 = c⁻¹ := by
  have h : (Qinv * M * Q).mulVec ![0, 1] = c • ![0, 1] := by
    rw [← mulVec_mulVec, ← mulVec_mulVec, hQv, hMv, mulVec_smul, ← hQv, mulVec_mulVec,
      hQ, one_mulVec]
  obtain ⟨h01, h11⟩ : (Qinv * M * Q) 0 1 = 0 ∧ (Qinv * M * Q) 1 1 = c :=
    ⟨by simpa [mulVec, dotProduct] using congr_fun h 0,
     by simpa [mulVec, dotProduct] using congr_fun h 1⟩
  have hd : (Qinv * M * Q).det = 1 := by
    rw [det_mul, det_mul, M.2, mul_one, ← det_mul, hQ, det_one]
  rw [det_fin_two, h01, h11, zero_mul, sub_zero] at hd
  have hc : c ≠ 0 := fun h0 ↦ by rw [h0, mul_zero] at hd; exact zero_ne_one hd
  exact ⟨h01, h11, mul_right_cancel₀ hc (by rw [hd, inv_mul_cancel₀ hc])⟩

private lemma of_cols_mulVec {F : Type*} [CommRing F] (u w : Fin 2 → F) :
    (Matrix.of ![![u 0, w 0], ![u 1, w 1]]).mulVec ![1, 0] = u ∧
      (Matrix.of ![![u 0, w 0], ![u 1, w 1]]).mulVec ![0, 1] = w :=
  ⟨funext fun i ↦ by fin_cases i <;> simp [mulVec, dotProduct],
   funext fun i ↦ by fin_cases i <;> simp [mulVec, dotProduct]⟩

/-- Over an algebraically closed field $F$, any irreducible trace-equal pair in $\mathrm{SL}_2(F)$
is $\mathrm{SL}_2(F)$-conjugate to $(G(m), H(m, u))$. -/
theorem exists_conj_riley_of_trace_eq {F : Type*} [Field F] [IsAlgClosed F] (A B : SL(2, F))
    (htr : (B : Matrix (Fin 2) (Fin 2) F).trace = (A : Matrix (Fin 2) (Fin 2) F).trace)
    (hirr : ¬ Riley.IsReducibleSL2Family ![A, B]) :
    ∃ (P : SL(2, F)) (m : Fˣ) (u : F),
      P * A * P⁻¹ = Riley.rileyG m ∧ P * B * P⁻¹ = Riley.rileyH m u := by
  obtain ⟨m, hm⟩ : ∃ m : Fˣ, (m : F) + (↑m⁻¹ : F) = (A : Matrix (Fin 2) (Fin 2) F).trace := by
    rcases exists_root_quadratic (-(A : Matrix (Fin 2) (Fin 2) F).trace) 1 with ⟨r, hr⟩
    have hr0 : r ≠ 0 := fun h0 ↦ by rw [h0] at hr; norm_num at hr
    refine ⟨Units.mk0 r hr0, mul_right_cancel₀ hr0 ?_⟩
    simp only [Units.val_mk0, Units.val_inv_eq_inv_val, add_mul, inv_mul_cancel₀ hr0]
    linear_combination hr
  have hm_mul := Units.mul_inv m
  rcases exists_eigenvector_sl2 A (m : F) (by rw [← hm]; linear_combination -hm_mul) with
    ⟨v₁, hv₁, hAv₁⟩
  rcases exists_eigenvector_sl2 B (↑m⁻¹ : F)
      (by rw [htr, ← hm]; linear_combination -hm_mul) with ⟨v₂, hv₂, hBv₂⟩
  let Q₀ : Matrix (Fin 2) (Fin 2) F := Matrix.of ![![v₁ 0, v₂ 0], ![v₁ 1, v₂ 1]]
  have hQ₀_det : Q₀.det ≠ 0 := by
    simpa [Q₀, det_fin_two, mul_comm (v₂ 0)] using
      det_ne_zero_of_not_isReducible_eigenvectors hirr hv₁ hv₂ hAv₁ hBv₂
  let Q₀inv := Q₀.det⁻¹ • Q₀.adjugate
  have hQ₀_mul : Q₀inv * Q₀ = 1 := by
    rw [Matrix.smul_mul, adjugate_mul, smul_smul, inv_mul_cancel₀ hQ₀_det, one_smul]
  have hQ₀_mul' : Q₀ * Q₀inv = 1 := by
    rw [Matrix.mul_smul, mul_adjugate, smul_smul, inv_mul_cancel₀ hQ₀_det, one_smul]
  let A' := Q₀inv * (A : Matrix (Fin 2) (Fin 2) F) * Q₀
  let B' := Q₀inv * (B : Matrix (Fin 2) (Fin 2) F) * Q₀
  obtain ⟨hQv1, hQv2⟩ := of_cols_mulVec v₁ v₂
  obtain ⟨hA'00, hA'10, hA'11, _⟩ : A' 0 0 = (m : F) ∧ A' 1 0 = 0 ∧ A' 1 1 = (↑m⁻¹ : F) ∧
      (m : F) ≠ 0 := by simpa [A', Units.val_inv_eq_inv_val] using conj_sl2_col0 hQ₀_mul A hQv1 hAv₁
  obtain ⟨hB'01, hB'11, hB'00⟩ : B' 0 1 = 0 ∧ B' 1 1 = (↑m⁻¹ : F) ∧ B' 0 0 = (m : F) := by
    simpa [B', Units.val_inv_eq_inv_val] using conj_sl2_col1 hQ₀_mul B hQv2 hBv₂
  set α : F := A' 0 1; set β : F := B' 1 0
  have hα : α ≠ 0 := fun hα0 ↦ hirr <| Riley.isReducibleSL2Family_iff.mpr ⟨v₂, hv₂, fun i ↦ by
    fin_cases i
    · have h1 := congr_arg Q₀.mulVec (funext fun k ↦ by fin_cases k <;>
        simp [mulVec, dotProduct, hA'11, show A' 0 1 = 0 from hα0] :
        A'.mulVec ![0, 1] = (↑m⁻¹ : F) • ![0, 1])
      rw [mulVec_smul, hQv2, mulVec_mulVec, show Q₀ * A' = (A : Matrix (Fin 2) (Fin 2) F) * Q₀
        by simp only [A', ← Matrix.mul_assoc, hQ₀_mul', Matrix.one_mul],
        ← mulVec_mulVec, hQv2] at h1
      exact ⟨(↑m⁻¹ : F), by simpa using h1⟩
    · exact ⟨(↑m⁻¹ : F), by simpa using hBv₂⟩⟩
  let D : Matrix (Fin 2) (Fin 2) F := Matrix.of ![![1, 0], ![0, α]]
  let Dinv : Matrix (Fin 2) (Fin 2) F := Matrix.of ![![1, 0], ![0, α⁻¹]]
  have hD_mul : D * Dinv = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [D, Dinv, Matrix.mul_apply, Fin.sum_univ_two, mul_inv_cancel₀ hα]
  rcases exists_sl2_conj_of_inv_matrix (D * Q₀inv) (Q₀ * Dinv)
    (by rw [Matrix.mul_assoc, ← Matrix.mul_assoc Q₀inv, hQ₀_mul, Matrix.one_mul, hD_mul])
    with ⟨P, hP⟩
  have hαm : α * (m : F)⁻¹ * α⁻¹ = (m : F)⁻¹ := by
    rw [mul_right_comm, mul_inv_cancel₀ hα, one_mul]
  refine ⟨P, m, α * β, ?_, ?_⟩
  · ext i j
    rw [show ((P * A * P⁻¹ : SL(2, F)) : Matrix (Fin 2) (Fin 2) F) = D * A' * Dinv
      by rw [hP A]; simp only [A', Matrix.mul_assoc],
      show A' = Matrix.of ![![(m : F), α], ![0, (↑m⁻¹ : F)]] from Matrix.ext fun r c ↦ by
        fin_cases r <;> fin_cases c <;> simp [hA'00, hA'10, hA'11, α]]
    fin_cases i <;> fin_cases j <;> simp [D, Dinv, Matrix.mul_apply, Fin.sum_univ_two,
      Units.val_inv_eq_inv_val, mul_inv_cancel₀ hα, hαm]
  · ext i j
    rw [show ((P * B * P⁻¹ : SL(2, F)) : Matrix (Fin 2) (Fin 2) F) = D * B' * Dinv
      by rw [hP B]; simp only [B', Matrix.mul_assoc],
      show B' = Matrix.of ![![(m : F), 0], ![β, (↑m⁻¹ : F)]] from Matrix.ext fun r c ↦ by
        fin_cases r <;> fin_cases c <;> simp [hB'00, hB'01, hB'11, β]]
    fin_cases i <;> fin_cases j <;> simp [D, Dinv, Matrix.mul_apply, Fin.sum_univ_two,
      Units.val_inv_eq_inv_val, hαm]

private lemma trace_conj_sl2 {R : Type*} [CommRing R] (P M : SL(2, R)) :
    ((P * M * P⁻¹ : SL(2, R)) : Matrix (Fin 2) (Fin 2) R).trace =
      (M : Matrix (Fin 2) (Fin 2) R).trace := by
  rw [SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_mul, trace_mul_comm,
    ← Matrix.mul_assoc, ← SpecialLinearGroup.coe_mul, inv_mul_cancel,
    SpecialLinearGroup.coe_one, Matrix.one_mul]

private lemma trace_genB_eq_genA {R : Type*} [CommRing R] {k : ℕ} {n : ℤ}
    (ρ : DoubleTwistGroup k n →* SL(2, R)) :
    (ρ (DoubleTwistGroup.genB k n) : Matrix (Fin 2) (Fin 2) R).trace =
      (ρ (DoubleTwistGroup.genA k n) : Matrix (Fin 2) (Fin 2) R).trace := by
  have h := congr_arg ρ (DoubleTwistGroup.genA_conjugate_genB k n)
  simp only [map_mul, map_inv] at h; rw [h, trace_conj_sl2]

private lemma commute_of_upper_tri_eq_diag {F : Type*} [Field F] (A B : SL(2, F)) {c : F}
    (hA : (A : Matrix (Fin 2) (Fin 2) F) 0 0 = c ∧
      (A : Matrix (Fin 2) (Fin 2) F) 1 0 = 0 ∧ (A : Matrix (Fin 2) (Fin 2) F) 1 1 = c)
    (hB : (B : Matrix (Fin 2) (Fin 2) F) 0 0 = c ∧
      (B : Matrix (Fin 2) (Fin 2) F) 1 0 = 0 ∧ (B : Matrix (Fin 2) (Fin 2) F) 1 1 = c) :
    A * B = B * A := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, SpecialLinearGroup.coe_mul, Matrix.mul_apply,
      Fin.sum_univ_two, hA.1, hA.2.1, hA.2.2, hB.1, hB.2.1, hB.2.2] <;> ring

/-- Over any field $F$, every reducible parabolic representation of $G(J(k, 2n))$ with
$\mathrm{tr}(\rho(a))^2 = 4$ has commuting meridian images. -/
theorem commute_of_isReducibleSL2Rep_parabolic {F : Type*} [Field F] {k : ℕ} {n : ℤ}
    (ρ : DoubleTwistGroup k n →* SL(2, F)) (hred : Riley.IsReducibleSL2Rep ρ)
    (hpar : (ρ (DoubleTwistGroup.genA k n) : Matrix (Fin 2) (Fin 2) F).trace ^ 2 = 4) :
    ρ (DoubleTwistGroup.genA k n) * ρ (DoubleTwistGroup.genB k n) =
      ρ (DoubleTwistGroup.genB k n) * ρ (DoubleTwistGroup.genA k n) := by
  let a := DoubleTwistGroup.genA k n; let b := DoubleTwistGroup.genB k n
  rcases Riley.isReducibleSL2Rep_iff.mp hred with ⟨v, hv, heig⟩
  rcases heig a with ⟨c₁, hc₁⟩; rcases heig b with ⟨c₂, hc₂⟩
  obtain ⟨w, hw⟩ : ∃ w : Fin 2 → F, v 0 * w 1 - w 0 * v 1 = 1 := by
    by_cases hv0 : v 0 = 0
    · have hv1 : v 1 ≠ 0 := fun h ↦ hv (funext fun i ↦ by fin_cases i <;> assumption)
      exact ⟨![-(v 1)⁻¹, 0], by simp [hv0, inv_mul_cancel₀ hv1]⟩
    · exact ⟨![0, (v 0)⁻¹], by simp [mul_inv_cancel₀ hv0]⟩
  let Q : SL(2, F) := ⟨Matrix.of ![![v 0, w 0], ![v 1, w 1]], by rw [det_fin_two_of]; exact hw⟩
  have hQ : ((Q⁻¹ * Q : SL(2, F)) : Matrix (Fin 2) (Fin 2) F) = 1 := by
    rw [inv_mul_cancel, SpecialLinearGroup.coe_one]
  let A' := Q⁻¹ * ρ a * Q; let B' := Q⁻¹ * ρ b * Q
  obtain ⟨hA00, hA10, hA11, hc₁_ne⟩ := conj_sl2_col0 hQ (ρ a) (of_cols_mulVec v w).1 hc₁
  obtain ⟨hB00, hB10, hB11, hc₂_ne⟩ := conj_sl2_col0 hQ (ρ b) (of_cols_mulVec v w).1 hc₂
  have htr : ∀ (M : SL(2, F)) (c : F),
      ((Q⁻¹ * M * Q : SL(2, F)) : Matrix (Fin 2) (Fin 2) F) 0 0 = c →
      ((Q⁻¹ * M * Q : SL(2, F)) : Matrix (Fin 2) (Fin 2) F) 1 1 = c⁻¹ →
      (M : Matrix (Fin 2) (Fin 2) F).trace = c + c⁻¹ := fun M c h0 h1 ↦ by
    have ht := trace_conj_sl2 Q⁻¹ M; rw [inv_inv] at ht
    rw [← ht, trace_fin_two]; exact congrArg₂ (· + ·) h0 h1
  have htrA := htr (ρ a) c₁ hA00 hA11; have htrB := htr (ρ b) c₂ hB00 hB11
  have hc₁_inv : c₁⁻¹ = c₁ := (sub_eq_zero.mp (sq_eq_zero_iff.mp (by
    linear_combination (by rw [← htrA]; exact hpar : (c₁ + c₁⁻¹) ^ 2 = 4) -
      4 * mul_inv_cancel₀ hc₁_ne))).symm
  have hc₂_eq : c₂ = c₁ := sub_eq_zero.mp (sq_eq_zero_iff.mp (by
    linear_combination c₂ * (by rw [← htrB, trace_genB_eq_genA ρ, htrA, hc₁_inv, two_mul] :
      c₂ + c₂⁻¹ = 2 * c₁) - mul_inv_cancel₀ hc₂_ne +
      (by simpa [hc₁_inv] using mul_inv_cancel₀ hc₁_ne : c₁ * c₁ = 1)))
  have hcomm := commute_of_upper_tri_eq_diag A' B' ⟨hA00, hA10, hA11.trans hc₁_inv⟩
    ⟨hB00.trans hc₂_eq, hB10, hB11.trans (hc₂_eq ▸ hc₁_inv)⟩
  simpa [A', B', mul_assoc, a, b] using congr_arg (fun X ↦ Q * X * Q⁻¹) hcomm

/-- Over an algebraically closed field $F$, every irreducible parabolic representation of
$G(J(k, 2n))$ is conjugate to $(G(M), H(M, 2 - y))$ with $M^2 = 1$ and
$R_{J(k, 2n)}(M + M^{-1}, y) = 0$. -/
theorem exists_conj_riley_of_parabolic_irred {F : Type*} [Field F] [IsAlgClosed F]
    {k : ℕ} {n : ℤ} (ρ : DoubleTwistGroup k n →* SL(2, F))
    (hirr : ¬ Riley.IsReducibleSL2Rep ρ)
    (hpar : (ρ (DoubleTwistGroup.genA k n) : Matrix (Fin 2) (Fin 2) F).trace ^ 2 = 4) :
    ∃ (P : SL(2, F)) (M : Fˣ) (y : F),
      M ^ 2 = 1 ∧ rileyPoly k n ((M : F) + (↑M⁻¹ : F)) y = 0 ∧
        P * ρ (DoubleTwistGroup.genA k n) * P⁻¹ = Riley.rileyG M ∧
        P * ρ (DoubleTwistGroup.genB k n) * P⁻¹ = Riley.rileyH M (2 - y) := by
  have hfam : ¬ Riley.IsReducibleSL2Family
      ![ρ (DoubleTwistGroup.genA k n), ρ (DoubleTwistGroup.genB k n)] :=
    fun h ↦ hirr ((isReducibleSL2Rep_doubleTwistGroup_iff k n ρ).mpr h)
  rcases exists_conj_riley_of_trace_eq (ρ (DoubleTwistGroup.genA k n))
      (ρ (DoubleTwistGroup.genB k n)) (trace_genB_eq_genA ρ) hfam with ⟨P, M, u, hA, hB⟩
  have htrM : (M : F) + (↑M⁻¹ : F) =
      (ρ (DoubleTwistGroup.genA k n) : Matrix (Fin 2) (Fin 2) F).trace := by
    rw [← trace_conj_sl2 P (ρ (DoubleTwistGroup.genA k n)), hA, Riley.coe_rileyG,
      trace_fin_two]; simp
  have hM2 : M ^ 2 = 1 := by
    have hm := Units.mul_inv M
    have heq : (M : F) = (↑M⁻¹ : F) := sub_eq_zero.mp (sq_eq_zero_iff.mp (by
      linear_combination (by rw [htrM]; exact hpar : ((M : F) + (↑M⁻¹ : F)) ^ 2 = 4) - 4 * hm))
    ext; rw [sq, Units.val_mul]; nth_rw 2 [heq]; rw [hm, Units.val_one]
  set y : F := 2 - u; have hy_sub : 2 - y = u := by ring
  let ρ' : DoubleTwistGroup k n →* SL(2, F) := (MulAut.conj P).toMonoidHom.comp ρ
  have hrel := congr_arg ρ' (DoubleTwistGroup.rel_eq k n)
  simp only [map_mul, map_zpow, DoubleTwistGroup.map_mk ρ',
    show ρ' (DoubleTwistGroup.genA k n) = Riley.rileyG M from hA,
    show ρ' (DoubleTwistGroup.genB k n) = Riley.rileyH M (2 - y)
      by change P * ρ (DoubleTwistGroup.genB k n) * P⁻¹ = _; rw [hy_sub, hB]] at hrel
  exact ⟨P, M, y, hM2, (rileyRep_doubleTwistRel_iff k n M y).mp (by simpa using hrel),
    hA, by rw [hy_sub, hB]⟩

/-- Over an algebraically closed field $F$, every non-abelian parabolic representation of
$G(J(k, 2n))$ is conjugate to $(G(M), H(M, 2 - y))$ with $M^2 = 1$ and
$R_{J(k, 2n)}(M + M^{-1}, y) = 0$. -/
theorem exists_conj_riley_of_parabolic_nonabelian {F : Type*} [Field F] [IsAlgClosed F]
    {k : ℕ} {n : ℤ} (ρ : DoubleTwistGroup k n →* SL(2, F))
    (hnonab : ρ (DoubleTwistGroup.genA k n) * ρ (DoubleTwistGroup.genB k n) ≠
      ρ (DoubleTwistGroup.genB k n) * ρ (DoubleTwistGroup.genA k n))
    (hpar : (ρ (DoubleTwistGroup.genA k n) : Matrix (Fin 2) (Fin 2) F).trace ^ 2 = 4) :
    ∃ (P : SL(2, F)) (M : Fˣ) (y : F),
      M ^ 2 = 1 ∧ rileyPoly k n ((M : F) + (↑M⁻¹ : F)) y = 0 ∧
        P * ρ (DoubleTwistGroup.genA k n) * P⁻¹ = Riley.rileyG M ∧
        P * ρ (DoubleTwistGroup.genB k n) * P⁻¹ = Riley.rileyH M (2 - y) :=
  exists_conj_riley_of_parabolic_irred ρ
    (fun hred ↦ hnonab (commute_of_isReducibleSL2Rep_parabolic ρ hred hpar)) hpar

end RileyConjugation

/-! ### 2. Integral Parabolic Riley Polynomial and Root Integrality -/

section ParabolicRileyRoots

/-- Integral longitude trace polynomial $z_k(\pm 2, Y) \in \mathbb{Z}[Y]$. -/
noncomputable def rileyTraceZInt (k : ℕ) : ℤ[X] :=
  let m : ℤ := ↑(k / 2); if k % 2 = 0 then C 2 + (X - C 2) ^ 2 * Chebyshev.S ℤ (m - 1) ^ 2
  else C 2 - (X - C 2) * (Chebyshev.S ℤ m - Chebyshev.S ℤ (m - 1)) ^ 2

/-- Integral auxiliary factor $t_k(\pm 2, Y) \in \mathbb{Z}[Y]$. -/
noncomputable def rileyFactorTInt (k : ℕ) : ℤ[X] :=
  let m : ℤ := ↑(k / 2); if k % 2 = 0 then
    1 - (X - C 2) * Chebyshev.S ℤ (m - 1) * (Chebyshev.S ℤ m - (X - 1) * Chebyshev.S ℤ (m - 1))
  else
    1 + (X - C 2) * Chebyshev.S ℤ (m - 1) * (Chebyshev.S ℤ m - Chebyshev.S ℤ (m - 1))

/-- Integral parabolic Riley polynomial $P_{k, n}(Y) \in \mathbb{Z}[Y]$. -/
noncomputable def rileyPolyInt (k : ℕ) (n : ℤ) : ℤ[X] :=
  let z := rileyTraceZInt k
  rileyFactorTInt k * (Chebyshev.S ℤ (n - 1)).comp z - (Chebyshev.S ℤ (n - 2)).comp z

/-- Definitional unfolding of `rileyPolyInt`. -/
@[simp] lemma rileyPolyInt_def (k : ℕ) (n : ℤ) :
    rileyPolyInt k n =
      rileyFactorTInt k * (Chebyshev.S ℤ (n - 1)).comp (rileyTraceZInt k) -
        (Chebyshev.S ℤ (n - 2)).comp (rileyTraceZInt k) := rfl

/-- Evaluation of `rileyTraceZInt` at even indices `2 * m`. -/
@[simp] lemma rileyTraceZInt_even (m : ℕ) :
    rileyTraceZInt (2 * m) = C 2 + (X - C 2) ^ 2 * Chebyshev.S ℤ ((m : ℤ) - 1) ^ 2 := by
  simp [rileyTraceZInt, Nat.mul_div_right m two_pos]

/-- Evaluation of `rileyFactorTInt` at even indices `2 * m`. -/
@[simp] lemma rileyFactorTInt_even (m : ℕ) :
    rileyFactorTInt (2 * m) = 1 - (X - C 2) * Chebyshev.S ℤ ((m : ℤ) - 1) *
      (Chebyshev.S ℤ (m : ℤ) - (X - 1) * Chebyshev.S ℤ ((m : ℤ) - 1)) := by
  simp [rileyFactorTInt, Nat.mul_div_right m two_pos]

/-- Evaluation of `rileyTraceZInt` at odd indices `2 * m + 1`. -/
@[simp] lemma rileyTraceZInt_odd (m : ℕ) :
    rileyTraceZInt (2 * m + 1) =
      C 2 - (X - C 2) * (Chebyshev.S ℤ (m : ℤ) - Chebyshev.S ℤ ((m : ℤ) - 1)) ^ 2 := by
  simp [rileyTraceZInt, show (2 * m + 1) / 2 = m by omega]

/-- Evaluation of `rileyFactorTInt` at odd indices `2 * m + 1`. -/
@[simp] lemma rileyFactorTInt_odd (m : ℕ) :
    rileyFactorTInt (2 * m + 1) = 1 + (X - C 2) * Chebyshev.S ℤ ((m : ℤ) - 1) *
      (Chebyshev.S ℤ (m : ℤ) - Chebyshev.S ℤ ((m : ℤ) - 1)) := by
  simp [rileyFactorTInt, show (2 * m + 1) / 2 = m by omega]

private lemma riley_int_even (m : ℕ) :
    rileyTraceZInt (2 * m) = C 2 + (X - C 2) ^ 2 * Chebyshev.S ℤ ((m : ℤ) - 1) ^ 2 ∧
    rileyFactorTInt (2 * m) = 1 - (X - C 2) * Chebyshev.S ℤ ((m : ℤ) - 1) *
      (Chebyshev.S ℤ (m : ℤ) - (X - 1) * Chebyshev.S ℤ ((m : ℤ) - 1)) :=
  ⟨rileyTraceZInt_even m, rileyFactorTInt_even m⟩

private lemma riley_int_odd (m : ℕ) :
    rileyTraceZInt (2 * m + 1) =
      C 2 - (X - C 2) * (Chebyshev.S ℤ (m : ℤ) - Chebyshev.S ℤ ((m : ℤ) - 1)) ^ 2 ∧
    rileyFactorTInt (2 * m + 1) = 1 + (X - C 2) * Chebyshev.S ℤ ((m : ℤ) - 1) *
      (Chebyshev.S ℤ (m : ℤ) - Chebyshev.S ℤ ((m : ℤ) - 1)) :=
  ⟨rileyTraceZInt_odd m, rileyFactorTInt_odd m⟩

/-- Evaluating `rileyPolyInt k n` at $y \in R$ equals `rileyPoly k n (2 * s) y` when $s^2 = 1$. -/
theorem eval_map_rileyPolyInt {R : Type*} [CommRing R] (k : ℕ) (n s : ℤ) (hs : s ^ 2 = 1)
    (y : R) :
    ((rileyPolyInt k n).map (Int.castRingHom R)).eval y = rileyPoly k n (2 * (s : R)) y := by
  have hs2 : (s : R) ^ 2 = 1 := by simpa using congr_arg (Int.castRingHom R) hs
  have hsR : y + 2 - (2 * (s : R)) ^ 2 = y - 2 := by linear_combination -4 * hs2
  let φ := eval₂RingHom (Int.castRingHom R) y
  have hS : ∀ m : ℤ, φ (Chebyshev.S ℤ m) = (Chebyshev.S R m).eval y :=
    fun m ↦ by rw [coe_eval₂RingHom, ← eval_map, Chebyshev.map_S]
  have hCX : φ (C (2 : ℤ)) = 2 ∧ φ X = y := ⟨by simp [φ], by simp [φ]⟩
  have hz : φ (rileyTraceZInt k) = rileyTraceZ k (2 * (s : R)) y := by
    rcases Nat.even_or_odd' k with ⟨m, rfl | rfl⟩
    · simp only [(riley_int_even m).1, map_add, map_sub, map_mul, map_pow, hS, hCX.1, hCX.2,
        rileyTraceZ_even, hsR]; ring
    · simp only [(riley_int_odd m).1, map_sub, map_mul, map_pow, hS, hCX.1, hCX.2,
        rileyTraceZ_odd, hsR]
  have ht : φ (rileyFactorTInt k) = rileyFactorT k (2 * (s : R)) y := by
    rcases Nat.even_or_odd' k with ⟨m, rfl | rfl⟩ <;> simp only [(riley_int_even m).2,
      (riley_int_odd m).2, map_add, map_sub, map_one, map_mul, hS, hCX.1, hCX.2,
      rileyFactorT_even, rileyFactorT_odd, hsR]
  have hcomp : ∀ m : ℤ, φ ((Chebyshev.S ℤ m).comp (rileyTraceZInt k)) =
      (Chebyshev.S R m).eval (rileyTraceZ k (2 * (s : R)) y) := fun m ↦ by
    rw [coe_eval₂RingHom, ← eval_map, map_comp, Chebyshev.map_S, eval_comp,
      eval_map, ← coe_eval₂RingHom, hz]
  rw [eval_map]; change φ (rileyPolyInt k n) = _
  rw [rileyPolyInt, map_sub, map_mul, ht, hcomp, hcomp, rileyPoly_def]

private lemma degree_lt_of_natDegree_lt {R : Type*} [Semiring R] {p q : R[X]} (hp : p ≠ 0)
    (h : q.natDegree < p.natDegree) : q.degree < p.degree := by
  by_cases hq : q = 0
  · rw [hq, degree_zero, degree_eq_natDegree hp]; exact WithBot.bot_lt_coe _
  · rw [degree_eq_natDegree hq, degree_eq_natDegree hp]; exact Nat.cast_lt.mpr h

private lemma sub_lt_natDegree_and_lc {p q : ℤ[X]} (hp : p ≠ 0) (hlt : q.natDegree < p.natDegree) :
    (p - q).natDegree = p.natDegree ∧ (p - q).leadingCoeff = p.leadingCoeff :=
  ⟨natDegree_sub_eq_left_of_natDegree_lt hlt,
   leadingCoeff_sub_of_degree_lt (degree_lt_of_natDegree_lt hp hlt)⟩

private lemma monic_const_add_sub_deg {p : ℤ[X]} (hp : p.Monic) (hpos : 0 < p.natDegree)
    (c : ℤ) : ((C c + p).natDegree = p.natDegree ∧ (C c + p).leadingCoeff = 1) ∧
      ((C c - p).natDegree = p.natDegree ∧ (C c - p).leadingCoeff = -1) :=
  have hlt : (C c).natDegree < p.natDegree := by rw [natDegree_C]; exact hpos
  have hd := degree_lt_of_natDegree_lt hp.ne_zero hlt
  ⟨⟨natDegree_add_eq_right_of_natDegree_lt hlt, by rw [leadingCoeff_add_of_degree_lt hd, hp]⟩,
   ⟨natDegree_sub_eq_right_of_natDegree_lt hlt, by rw [leadingCoeff_sub_of_degree_lt' hd, hp]⟩⟩

private lemma chebyshevS_natCast_monic_and_natDegree (d : ℕ) :
    (Chebyshev.S ℤ (d : ℤ)).Monic ∧ (Chebyshev.S ℤ (d : ℤ)).natDegree = d := by
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    rcases d with _ | _ | d
    · simp [Chebyshev.S_zero]
    · simp
    · obtain ⟨hm1, hd1⟩ := ih (d + 1) (by omega); obtain ⟨_, hd0⟩ := ih d (by omega)
      have hxd : (X * Chebyshev.S ℤ ((d + 1 : ℕ) : ℤ)).natDegree = d + 2 := by
        rw [natDegree_X_mul hm1.ne_zero, hd1]
      rw [show Chebyshev.S ℤ ((d + 2 : ℕ) : ℤ) =
        X * Chebyshev.S ℤ ((d + 1 : ℕ) : ℤ) - Chebyshev.S ℤ (d : ℤ)
        by push_cast; exact Chebyshev.S_add_two ℤ d, ← hxd]
      have h := sub_lt_natDegree_and_lc (monic_X.mul hm1).ne_zero (by rw [hd0, hxd]; omega)
      exact ⟨by rw [Monic, h.2]; exact (monic_X.mul hm1).leadingCoeff, h.1⟩

private lemma chebyshevS_diff_monic_and_natDegree (m : ℕ) :
    (Chebyshev.S ℤ (m : ℤ) - Chebyshev.S ℤ ((m : ℤ) - 1)).Monic ∧
      (Chebyshev.S ℤ (m : ℤ) - Chebyshev.S ℤ ((m : ℤ) - 1)).natDegree = m := by
  rcases m with _ | m
  · simp [Chebyshev.S_zero, Chebyshev.S_neg_one]
  · obtain ⟨hm1, hd1⟩ := chebyshevS_natCast_monic_and_natDegree (m + 1)
    obtain ⟨_, hd0⟩ := chebyshevS_natCast_monic_and_natDegree m
    have h := sub_lt_natDegree_and_lc hm1.ne_zero (by rw [hd0, hd1]; omega)
    rw [show ((m + 1 : ℕ) : ℤ) - 1 = (m : ℤ) by push_cast; ring]
    exact ⟨by rw [Monic, h.2]; exact hm1.leadingCoeff, by rw [h.1, hd1]⟩

private lemma monic_X_sub_two_mul_prod {p q : ℤ[X]} (hp : p.Monic) (hq : q.Monic) :
    ((X - C (2 : ℤ)) * p * q).Monic ∧
      ((X - C (2 : ℤ)) * p * q).natDegree = p.natDegree + q.natDegree + 1 := by
  have h1 := (monic_X_sub_C (2 : ℤ)).mul hp
  have d1 : ((X - C (2 : ℤ)) * p).natDegree = p.natDegree + 1 := by
    rw [natDegree_mul (monic_X_sub_C 2).ne_zero hp.ne_zero, natDegree_X_sub_C, add_comm]
  exact ⟨h1.mul hq, by rw [natDegree_mul h1.ne_zero hq.ne_zero, d1]; omega⟩

private lemma rileyTraceZInt_and_factorTInt_deg (k : ℕ) (hk : 1 ≤ k) :
    (rileyTraceZInt k).natDegree = k ∧
      ((rileyTraceZInt k).leadingCoeff = 1 ∨ (rileyTraceZInt k).leadingCoeff = -1) ∧
      (rileyFactorTInt k).natDegree = k - 1 ∧
      ((rileyFactorTInt k).leadingCoeff = 1 ∨ (rileyFactorTInt k).leadingCoeff = -1) := by
  rcases Nat.even_or_odd' k with ⟨m, rfl | rfl⟩
  · obtain ⟨r, rfl⟩ : ∃ r, m = r + 1 := ⟨m - 1, by omega⟩
    obtain ⟨hmr, hdr⟩ := chebyshevS_natCast_monic_and_natDegree r
    obtain ⟨hdm, hdd⟩ := chebyshevS_diff_monic_and_natDegree r
    obtain ⟨hqzm, hqzd⟩ := monic_X_sub_two_mul_prod (monic_X_sub_C 2) (hmr.pow 2)
    obtain ⟨hqtm, hqtd⟩ := monic_X_sub_two_mul_prod hmr hdm; rw [natDegree_X_sub_C] at hqzd
    rw [(riley_int_even (r + 1)).1, (riley_int_even (r + 1)).2, sq,
      show Chebyshev.S ℤ (((r + 1 : ℕ) : ℤ) - 1) = Chebyshev.S ℤ (r : ℤ)
        by congr 1; push_cast; ring,
      show Chebyshev.S ℤ ((r + 1 : ℕ) : ℤ) - (X - 1) * Chebyshev.S ℤ (r : ℤ) =
        Chebyshev.S ℤ (r : ℤ) - Chebyshev.S ℤ ((r : ℤ) - 1)
        by push_cast; rw [Chebyshev.S_add_one ℤ (r : ℤ)]; ring]
    obtain ⟨hdz, hlcz⟩ := (monic_const_add_sub_deg hqzm (by rw [hqzd]; omega) 2).1
    obtain ⟨hdt, hlct⟩ := (monic_const_add_sub_deg hqtm (by rw [hqtd]; omega) 1).2
    simp only [map_one] at hdt hlct; rw [hqzd, natDegree_pow, hdr] at hdz
    rw [hqtd, hdr, hdd] at hdt; exact ⟨by omega, Or.inl hlcz, by omega, Or.inr hlct⟩
  · obtain ⟨hdm, hdd⟩ := chebyshevS_diff_monic_and_natDegree m
    have hqzm := (monic_X_sub_C (2 : ℤ)).mul (hdm.pow 2)
    have hqzd : ((X - C (2 : ℤ)) *
        (Chebyshev.S ℤ (m : ℤ) - Chebyshev.S ℤ ((m : ℤ) - 1)) ^ 2).natDegree = 2 * m + 1 := by
      rw [natDegree_mul (monic_X_sub_C 2).ne_zero (hdm.pow 2).ne_zero, natDegree_X_sub_C,
        natDegree_pow, hdd]; omega
    rw [(riley_int_odd m).1]
    obtain ⟨hdz, hlcz⟩ := (monic_const_add_sub_deg hqzm (by rw [hqzd]; omega) 2).2
    rw [hqzd] at hdz; refine ⟨hdz, Or.inr hlcz, ?_⟩
    rcases m with _ | r
    · rw [(riley_int_odd 0).2]; simp [Chebyshev.S_neg_one]
    · obtain ⟨hmr, hdr⟩ := chebyshevS_natCast_monic_and_natDegree r
      have hdr1 := chebyshevS_diff_monic_and_natDegree (r + 1)
      rw [Nat.cast_add, Nat.cast_one, add_sub_cancel_right] at hdr1
      obtain ⟨hqtm, hqtd⟩ := monic_X_sub_two_mul_prod hmr hdr1.1
      rw [(riley_int_odd (r + 1)).2, show ((r + 1 : ℕ) : ℤ) - 1 = (r : ℤ) by push_cast; ring,
        show ((r + 1 : ℕ) : ℤ) = (r : ℤ) + 1 by push_cast; ring]
      obtain ⟨hdt, hlct⟩ := (monic_const_add_sub_deg hqtm (by rw [hqtd]; omega) 1).1
      simp only [map_one] at hdt hlct; rw [hqtd, hdr, hdr1.2] at hdt
      exact ⟨by omega, Or.inl hlct⟩

private lemma pm_one_mul {a b : ℤ} (ha : a = 1 ∨ a = -1) (hb : b = 1 ∨ b = -1) :
    a * b = 1 ∨ a * b = -1 := by rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> decide

private lemma pm_one_pow {a : ℤ} (ha : a = 1 ∨ a = -1) (d : ℕ) : a ^ d = 1 ∨ a ^ d = -1 := by
  induction d with | zero => simp | succ d ih => rw [pow_succ]; exact pm_one_mul ih ha

/-- For $k \ge 1$, $n \neq 0$, and $(k, n) \neq (1, 1)$, `rileyPolyInt k n` has
positive degree and leading coefficient $\pm 1$. -/
theorem rileyPolyInt_natDegree_pos_and_leadingCoeff (k : ℕ) (n : ℤ) (hk : 1 ≤ k)
    (hn : n ≠ 0) (hkn : ¬(k = 1 ∧ n = 1)) :
    1 ≤ (rileyPolyInt k n).natDegree ∧
      ((rileyPolyInt k n).leadingCoeff = 1 ∨ (rileyPolyInt k n).leadingCoeff = -1) := by
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  obtain ⟨hdz, hlcz, hdt, hlct⟩ := rileyTraceZInt_and_factorTInt_deg (k' + 1) hk
  rw [Nat.add_sub_cancel] at hdt; set z := rileyTraceZInt (k' + 1)
  set t := rileyFactorTInt (k' + 1)
  have ht_ne : t ≠ 0 := leadingCoeff_ne_zero.mp (by rcases hlct with h | h <;> simp [h])
  have hdeg : ∀ d : ℕ, ((Chebyshev.S ℤ (d : ℤ)).comp z).natDegree = d * (k' + 1) :=
    fun d ↦ by rw [natDegree_comp, (chebyshevS_natCast_monic_and_natDegree d).2, hdz]
  have hlc : ∀ d : ℕ, ((Chebyshev.S ℤ (d : ℤ)).comp z).leadingCoeff = 1 ∨
      ((Chebyshev.S ℤ (d : ℤ)).comp z).leadingCoeff = -1 := fun d ↦ by
    rw [leadingCoeff_comp (by omega : z.natDegree ≠ 0),
      (chebyshevS_natCast_monic_and_natDegree d).1, (chebyshevS_natCast_monic_and_natDegree d).2,
      one_mul]; exact pm_one_pow hlcz d
  have hne : ∀ d : ℕ, (Chebyshev.S ℤ (d : ℤ)).comp z ≠ 0 :=
    fun d ↦ leadingCoeff_ne_zero.mp (by rcases hlc d with h | h <;> simp [h])
  rcases lt_trichotomy n 0 with hn_neg | rfl | hn_pos
  · obtain ⟨r, rfl⟩ : ∃ r : ℕ, n = -((r + 1 : ℕ) : ℤ) := ⟨(-n - 1).toNat, by omega⟩
    have hp : rileyPolyInt (k' + 1) (-((r + 1 : ℕ) : ℤ)) =
        (Chebyshev.S ℤ ((r + 1 : ℕ) : ℤ)).comp z - t * (Chebyshev.S ℤ (r : ℤ)).comp z := by
      rw [rileyPolyInt, show Chebyshev.S ℤ (-((r + 1 : ℕ) : ℤ) - 1) = -Chebyshev.S ℤ (r : ℤ)
        by rw [Chebyshev.S_neg_sub_one]; simp, Chebyshev.S_neg_sub_two ℤ _, neg_comp, neg_comp]
      ring
    have h := sub_lt_natDegree_and_lc (hne (r + 1))
      (by rw [natDegree_mul ht_ne (hne r), hdt, hdeg r, hdeg (r + 1)]; nlinarith)
    rw [hp, h.1, h.2, hdeg (r + 1)]; exact ⟨by nlinarith, hlc (r + 1)⟩
  · exact absurd rfl hn
  · rcases eq_or_ne n 1 with rfl | hn1_ne
    · rw [show rileyPolyInt (k' + 1) 1 = t
        by simp [rileyPolyInt, Chebyshev.S_zero, Chebyshev.S_neg_one, t], hdt]
      exact ⟨by omega, hlct⟩
    · obtain ⟨r, rfl⟩ : ∃ r : ℕ, n = ((r + 2 : ℕ) : ℤ) := ⟨(n - 2).toNat, by omega⟩
      have hp : rileyPolyInt (k' + 1) ((r + 2 : ℕ) : ℤ) =
          t * (Chebyshev.S ℤ ((r + 1 : ℕ) : ℤ)).comp z - (Chebyshev.S ℤ (r : ℤ)).comp z := by
        rw [rileyPolyInt, show ((r + 2 : ℕ) : ℤ) - 1 = ((r + 1 : ℕ) : ℤ) by push_cast; ring,
          show ((r + 2 : ℕ) : ℤ) - 2 = (r : ℤ) by push_cast; ring]
      have hm : (t * (Chebyshev.S ℤ ((r + 1 : ℕ) : ℤ)).comp z).natDegree =
          k' + (r + 1) * (k' + 1) := by
        rw [natDegree_mul ht_ne (hne (r + 1)), hdt, hdeg (r + 1)]
      have h := sub_lt_natDegree_and_lc (mul_ne_zero ht_ne (hne (r + 1)))
        (by rw [hdeg r, hm]; nlinarith)
      rw [hp, h.1, h.2, hm, leadingCoeff_mul]
      exact ⟨by nlinarith, pm_one_mul hlct (by simpa using hlc (r + 1))⟩

private lemma exists_sign_sq_eq_one {R : Type*} [CommRing R] [IsDomain R] {x : R}
    (hx : x ^ 2 = 4) : ∃ s : ℤ, s ^ 2 = 1 ∧ x = 2 * (s : R) := by
  rcases mul_eq_zero.mp (by linear_combination hx : (x - 2) * (x + 2) = 0) with h | h
  · exact ⟨1, by decide, by simp [sub_eq_zero.mp h]⟩
  · exact ⟨-1, by decide, by rw [add_eq_zero_iff_eq_neg.mp h]; norm_num⟩

/-- Every complex root $y \in \mathbb{C}$ of $R_{J(k, 2n)}(x, y) = 0$ with $x^2 = 4$, $k \ge 1$,
$n \neq 0$, and $(k, n) \neq (1, 1)$ is an algebraic integer. -/
theorem isIntegral_of_parabolic_rileyPoly_eq_zero (k : ℕ) (n : ℤ) (hk : 1 ≤ k) (hn : n ≠ 0)
    (hkn : ¬(k = 1 ∧ n = 1)) {x y : ℂ} (hx : x ^ 2 = 4) (hpoly : rileyPoly k n x y = 0) :
    IsIntegral ℤ y := by
  obtain ⟨s, hs, hxs⟩ := exists_sign_sq_eq_one hx
  obtain ⟨_, hlc⟩ := rileyPolyInt_natDegree_pos_and_leadingCoeff k n hk hn hkn
  have heval : ((rileyPolyInt k n).map (Int.castRingHom ℂ)).eval y = 0 := by
    rw [eval_map_rileyPolyInt k n s hs y, ← hxs, hpoly]
  rcases hlc with hlc1 | hlc_neg1
  · exact ⟨rileyPolyInt k n, hlc1, by simpa [aeval_def, eval_map] using heval⟩
  · refine ⟨-rileyPolyInt k n, by rw [Monic, leadingCoeff_neg, hlc_neg1, neg_neg], ?_⟩
    change eval₂ (Int.castRingHom ℂ) y (-rileyPolyInt k n) = 0
    rw [eval₂_neg, ← eval_map, heval, neg_zero]

private lemma units_add_inv_sq_eq_four {R : Type*} [CommRing R] (M : Rˣ) (hM : M ^ 2 = 1) :
    ((M : R) + (↑M⁻¹ : R)) ^ 2 = 4 := by
  have hM2 : (M : R) ^ 2 = 1 := by simpa using congr_arg Units.val hM
  have hm := Units.mul_inv M; have hMinv2 : (↑M⁻¹ : R) ^ 2 = 1 := by
    have h := congr_arg (fun z ↦ z * (↑M⁻¹ : R) ^ 2) hM2
    rw [← mul_pow, hm, one_pow, one_mul] at h; exact h.symm
  linear_combination hM2 + 2 * hm + hMinv2

/-- Over any algebraically closed field $F$, for $k \ge 1$, $n \neq 0$, $(k, n) \neq (1, 1)$, and
$M^2 = 1$, there exists $y \in F$ with $R_{J(k, 2n)}(M + M^{-1}, y) = 0$. -/
theorem exists_parabolic_rileyRoot {F : Type*} [Field F] [IsAlgClosed F] (k : ℕ) (n : ℤ)
    (hk : 1 ≤ k) (hn : n ≠ 0) (hkn : ¬(k = 1 ∧ n = 1)) (M : Fˣ) (hM : M ^ 2 = 1) :
    ∃ y : F, rileyPoly k n ((M : F) + (↑M⁻¹ : F)) y = 0 := by
  obtain ⟨s, hs, hMs⟩ := exists_sign_sq_eq_one (units_add_inv_sq_eq_four M hM)
  obtain ⟨hdeg_pos, hlc⟩ := rileyPolyInt_natDegree_pos_and_leadingCoeff k n hk hn hkn
  set q : F[X] := (rileyPolyInt k n).map (Int.castRingHom F)
  have hlc_ne : (Int.castRingHom F) (rileyPolyInt k n).leadingCoeff ≠ 0 := by
    rcases hlc with h | h <;> rw [h] <;> simp
  have hnat : q.natDegree = (rileyPolyInt k n).natDegree :=
    natDegree_map_of_leadingCoeff_ne_zero (Int.castRingHom F) hlc_ne
  have hq_ne : q ≠ 0 := fun h0 ↦ by rw [h0, natDegree_zero] at hnat; omega
  rcases IsAlgClosed.exists_root q
    (by rw [degree_eq_natDegree hq_ne, hnat]; exact Nat.cast_ne_zero.mpr (by omega)) with ⟨y, hy⟩
  rw [IsRoot.def, eval_map_rileyPolyInt k n s hs y, ← hMs] at hy; exact ⟨y, hy⟩

private lemma chebyshevS_eval_two (R : Type*) [CommRing R] (m : ℤ) :
    (Chebyshev.S R m).eval 2 = (m : R) + 1 := by
  have hnat : ∀ d : ℕ, (Chebyshev.S R (d : ℤ)).eval 2 = (d : R) + 1 := fun d ↦ by
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      rcases d with _ | _ | d
      · simp [Chebyshev.S_zero]
      · simp; norm_num
      · have h := congr_arg (eval (2 : R)) (Chebyshev.S_add_two R d)
        rw [show (d : ℤ) + 2 = ((d + 2 : ℕ) : ℤ) by push_cast; ring,
          show (d : ℤ) + 1 = ((d + 1 : ℕ) : ℤ) by push_cast; ring, eval_sub, eval_mul, eval_X,
          ih (d + 1) (by omega), ih d (by omega)] at h
        rw [h]; push_cast; ring
  rcases m with d | _ | d
  · rw [Int.ofNat_eq_natCast, hnat d, Int.cast_natCast]
  · simp [Chebyshev.S_neg_one]
  · have h := congr_arg (eval (2 : R)) (Chebyshev.S_neg_sub_two R d)
    rw [show Int.negSucc (d + 1) = -(d : ℤ) - 2 by omega, h, eval_neg, hnat d]; push_cast; ring

/-- Over an algebraically closed field $F$ of characteristic zero, for $k \ge 1$, $n \neq 0$,
$(k, n) \neq (1, 1)$, and $M^2 = 1$, there exists $y \in F$ with
$R_{J(k, 2n)}(M + M^{-1}, y) = 0$ and $y \neq 2$. -/
theorem exists_parabolic_rileyRoot_ne_two {F : Type*} [Field F] [IsAlgClosed F] [CharZero F]
    (k : ℕ) (n : ℤ) (hk : 1 ≤ k) (hn : n ≠ 0) (hkn : ¬(k = 1 ∧ n = 1))
    (M : Fˣ) (hM : M ^ 2 = 1) :
    ∃ y : F, rileyPoly k n ((M : F) + (↑M⁻¹ : F)) y = 0 ∧ y ≠ 2 := by
  obtain ⟨y, hy⟩ := exists_parabolic_rileyRoot k n hk hn hkn M hM
  refine ⟨y, hy, fun hy2 ↦ ?_⟩; subst hy2
  have hx2 : 2 + 2 - ((M : F) + (↑M⁻¹ : F)) ^ 2 = 0 := by
    rw [units_add_inv_sq_eq_four M hM]; ring
  have hz2 : rileyTraceZ k ((M : F) + (↑M⁻¹ : F)) 2 = 2 := by
    rcases Nat.even_or_odd' k with ⟨m, rfl | rfl⟩ <;>
      [rw [rileyTraceZ_even, hx2]; rw [rileyTraceZ_odd, hx2]] <;> ring
  have ht2 : rileyFactorT k ((M : F) + (↑M⁻¹ : F)) 2 = 1 := by
    rcases Nat.even_or_odd' k with ⟨m, rfl | rfl⟩ <;>
      [rw [rileyFactorT_even, hx2]; rw [rileyFactorT_odd, hx2]] <;> ring
  rw [rileyPoly_def] at hy; dsimp only at hy
  rw [hz2, ht2, chebyshevS_eval_two, chebyshevS_eval_two] at hy; push_cast at hy
  exact one_ne_zero (by linear_combination hy : (1 : F) = 0)

end ParabolicRileyRoots

/-! ### 3. Non-Injectivity for the Trefoil Group and Unknot Collapse -/

section TrefoilAndUnknot

/-- For $(k, n) = (2, 1)$ and $M^2 = 1$ over a commutative ring $R$,
$R_{J(2, 2)}(M + M^{-1}, y) = 0 \iff y = 3$. -/
theorem rileyPoly_two_one_parabolic_iff {R : Type*} [CommRing R] (M : Rˣ) (hM : M ^ 2 = 1)
    (y : R) : rileyPoly 2 1 ((M : R) + (↑M⁻¹ : R)) y = 0 ↔ y = 3 := by
  have hx2 := units_add_inv_sq_eq_four M hM
  have hz : rileyTraceZ 2 ((M : R) + (↑M⁻¹ : R)) y = 2 + (y - 2) ^ 2 := by
    simpa [rileyTraceZ_even 1, Chebyshev.S_zero, hx2] using
      (by ring : 2 + (y - 2) * (y + 2 - 4) * 1 ^ 2 = 2 + (y - 2) ^ 2)
  have ht : rileyFactorT 2 ((M : R) + (↑M⁻¹ : R)) y = 3 - y := by
    simpa [rileyFactorT_even 1, Chebyshev.S_zero, Chebyshev.S_one, hx2]
      using (by ring : 1 - (y + 2 - 4) * 1 * (y - (y - 1) * 1) = 3 - y)
  rw [rileyPoly_def, hz, ht, show (1 : ℤ) - 1 = 0 by ring, show (1 : ℤ) - 2 = -1 by ring,
    Chebyshev.S_zero, Chebyshev.S_neg_one]
  simp only [eval_one, mul_one, eval_zero, sub_zero, sub_eq_zero]; exact eq_comm

private lemma riley_trefoil_braid_pow_four {F : Type*} [Field F] (M : Fˣ) (hM : M ^ 2 = 1) :
    (Riley.rileyG M * Riley.rileyH M (-1) * Riley.rileyG M) ^ 4 = 1 := by
  set m : F := (M : F); have hm2 : m ^ 2 = 1 := by simpa [m] using congr_arg Units.val hM
  have hm3 : m ^ 3 = m := by rw [pow_succ, hm2, one_mul]
  have hminv : (↑M⁻¹ : F) = m := mul_left_cancel₀ (Units.ne_zero M)
    (by change m * (↑M⁻¹ : F) = m * m; rw [Units.mul_inv M, ← sq, hm2])
  set U : SL(2, F) := Riley.rileyG M * Riley.rileyH M (-1) * Riley.rileyG M
  have hU : (U : Matrix (Fin 2) (Fin 2) F) = Matrix.of ![![0, 1], ![-1, 0]] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp only [U, Fin.zero_eta, Fin.mk_one, SpecialLinearGroup.coe_mul,
        Riley.coe_rileyG, Riley.coe_rileyH, Matrix.mul_apply, Fin.sum_univ_two, of_apply,
        cons_val_zero, cons_val_one, hminv, show (M : F) = m from rfl] <;>
      ring_nf <;> simp only [hm3, hm2] <;> ring
  have hU2 : (U ^ 2 : SL(2, F)) = -1 := by
    ext i j; rw [sq, SpecialLinearGroup.coe_mul, hU]
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hU2, neg_one_sq]

/-- Over any algebraically closed field $F$, no parabolic representation of $G(J(2, 2))$ with
$\mathrm{tr}(\rho(a))^2 = 4$ is injective. -/
theorem not_exists_injective_parabolic_sl2_trefoil {F : Type*} [Field F] [IsAlgClosed F]
    (ρ : DoubleTwistGroup 2 1 →* SL(2, F))
    (hpar : (ρ (DoubleTwistGroup.genA 2 1) : Matrix (Fin 2) (Fin 2) F).trace ^ 2 = 4) :
    ¬ Function.Injective ρ := by
  intro hinj; set a := DoubleTwistGroup.genA 2 1; set b := DoubleTwistGroup.genB 2 1
  by_cases hred : Riley.IsReducibleSL2Rep ρ
  · have h1 : a * b * a⁻¹ * b⁻¹ = 1 := hinj <| by
      simp only [map_mul, map_inv, map_one]
      rw [commute_of_isReducibleSL2Rep_parabolic ρ hred hpar, mul_inv_cancel_right, mul_inv_cancel]
    let σ₀ : Equiv.Perm (Fin 3) := Equiv.swap 0 1; let σ₁ : Equiv.Perm (Fin 3) := Equiv.swap 1 2
    have hrel_s3 : FreeGroup.lift ![σ₀, σ₁] (doubleTwistWord 2) ^ (1 : ℤ) * σ₀ =
        σ₁ * FreeGroup.lift ![σ₀, σ₁] (doubleTwistWord 2) ^ (1 : ℤ) := by
      rw [show (2 : ℕ) = 2 * 1 by rfl, doubleTwistWord_even]
      simp only [map_mul, map_inv, FreeGroup.lift_apply_of, cons_val_zero,
        cons_val_one, zpow_one, pow_one]; decide
    let ψ : DoubleTwistGroup 2 1 →* Equiv.Perm (Fin 3) := DoubleTwistGroup.lift σ₀ σ₁ hrel_s3
    exact (by simp only [ψ, a, b, map_mul, map_inv, DoubleTwistGroup.lift_genA,
      DoubleTwistGroup.lift_genB]; decide : ψ (a * b * a⁻¹ * b⁻¹) ≠ 1) (by rw [h1, map_one])
  · rcases exists_conj_riley_of_parabolic_irred ρ hred hpar with ⟨P, M, y, hM, hpoly, hA, hB⟩
    have hy : y = 3 := (rileyPoly_two_one_parabolic_iff M hM y).mp hpoly
    have hA' : P * ρ a * P⁻¹ = Riley.rileyG M := hA
    have hB' : P * ρ b * P⁻¹ = Riley.rileyH M (-1) := by rw [hB, hy]; norm_num
    have hconj_pow : P * ρ ((a * b * a) ^ 4) * P⁻¹ = 1 := by
      rw [show P * ρ ((a * b * a) ^ 4) * P⁻¹ = (P * ρ (a * b * a) * P⁻¹) ^ 4
        by rw [map_pow]; simp only [pow_succ, pow_zero]; group,
        show P * ρ (a * b * a) * P⁻¹ = Riley.rileyG M * Riley.rileyH M (-1) * Riley.rileyG M
        by rw [← hA', ← hB']; simp only [map_mul]; group, riley_trefoil_braid_pow_four M hM]
    have h1 : (a * b * a) ^ 4 = 1 := hinj <| by
      simpa [mul_assoc] using congr_arg (fun X ↦ P⁻¹ * X * P) hconj_pow
    let φ : DoubleTwistGroup 2 1 →* Multiplicative ℤ := DoubleTwistGroup.lift
      (Multiplicative.ofAdd (1 : ℤ)) (Multiplicative.ofAdd 1) (mul_comm _ _)
    have hφ := congr_arg (Multiplicative.toAdd ∘ φ) h1
    simp only [Function.comp_apply, map_pow, map_mul, map_one, toAdd_one, toAdd_pow, toAdd_mul,
      φ, a, b, DoubleTwistGroup.lift_genA, DoubleTwistGroup.lift_genB, toAdd_ofAdd] at hφ
    norm_num at hφ

/-- In the unknot group $G(J(1, 2))$, the two meridian generators coincide: $a = b$. -/
theorem genA_one_one_eq_genB : DoubleTwistGroup.genA 1 1 = DoubleTwistGroup.genB 1 1 := by
  have hrel := DoubleTwistGroup.rel_eq 1 1
  rw [show doubleTwistWord 1 = FreeGroup.of (1 : Fin 2) * FreeGroup.of (0 : Fin 2)
    by simpa using doubleTwistWord_odd 0, map_mul, DoubleTwistGroup.mk_of_one,
    DoubleTwistGroup.mk_of_zero, zpow_one] at hrel
  exact mul_right_cancel (mul_left_cancel (by simpa [mul_assoc] using hrel :
    DoubleTwistGroup.genB 1 1 * (DoubleTwistGroup.genA 1 1 * DoubleTwistGroup.genA 1 1) =
      DoubleTwistGroup.genB 1 1 * (DoubleTwistGroup.genB 1 1 * DoubleTwistGroup.genA 1 1)))

end TrefoilAndUnknot

end KnotTheory.TwoBridge
