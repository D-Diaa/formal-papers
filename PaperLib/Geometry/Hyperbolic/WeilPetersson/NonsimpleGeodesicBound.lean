module

public import PaperLib.Geometry.Hyperbolic.WeilPetersson.Defs

import PaperLib.Geometry.Hyperbolic.GeodesicReflection
import TauCeti.Analysis.Complex.UpperHalfPlane.Rotation
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Basic
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.ConjAct

/-! # Standard-Axiom Proof of Buser's `4 arsinh 1` Non-Simple Closed Geodesic Lower Bound

Provides a complete standard-Lean-axiom proof of P. Buser's lower bound on the length of a
non-simple primitive closed geodesic on a closed hyperbolic surface `X : ModuliSpace g`:

* `PaperLib.WeilPetersson.nonsimple_geodesicLength_ge_four_arsinh_one` (Buser 1992, Theorem 4.2.2):
  every non-simple primitive closed geodesic `γ` on `X` satisfies
  `4 * Real.arsinh 1 ≤ geodesicLength γ`, proved via Fricke trace descent in `SL(2, ℝ)`.

## References

* P. Buser, *Geometry and Spectra of Compact Riemann Surfaces*, Progress in Mathematics **106**,
  Birkhäuser, Boston, 1992, Theorem 4.2.2, DOI `10.1007/978-0-8176-4992-0`.
-/

public section

noncomputable section

open Matrix.SpecialLinearGroup Set TauCeti.UpperHalfPlane UpperHalfPlane WeilPetersson
open scoped MatrixGroups Pointwise

namespace PaperLib.WeilPetersson

private lemma trace_inv_sl2 (A : SL(2, ℝ)) :
    ((A⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ).trace =
      (A : Matrix (Fin 2) (Fin 2) ℝ).trace := by
  simp [Matrix.trace_fin_two, Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]
  ring

private lemma sl2_add_inv_eq_trace_smul_one (A : SL(2, ℝ)) :
    (A : Matrix (Fin 2) (Fin 2) ℝ) + ((A⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) =
      (A : Matrix (Fin 2) (Fin 2) ℝ).trace • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two, Matrix.trace_fin_two,
      add_comm]

private lemma sl2_inv_eq_trace_sub (A : SL(2, ℝ)) :
    ((A⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) =
      (A : Matrix (Fin 2) (Fin 2) ℝ).trace • (1 : Matrix (Fin 2) (Fin 2) ℝ) -
        (A : Matrix (Fin 2) (Fin 2) ℝ) :=
  eq_sub_of_add_eq' (sl2_add_inv_eq_trace_smul_one A)

private lemma sl2_mul_self_eq (A : SL(2, ℝ)) :
    (A : Matrix (Fin 2) (Fin 2) ℝ) * (A : Matrix (Fin 2) (Fin 2) ℝ) =
      (A : Matrix (Fin 2) (Fin 2) ℝ).trace • (A : Matrix (Fin 2) (Fin 2) ℝ) -
        (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  have h1 := congrArg ((A : Matrix (Fin 2) (Fin 2) ℝ) * ·) (sl2_inv_eq_trace_sub A)
  have hmul : (A : Matrix (Fin 2) (Fin 2) ℝ) *
      ((A⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) = 1 := by
    rw [← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel, Matrix.SpecialLinearGroup.coe_one]
  rw [hmul, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one] at h1
  exact eq_sub_of_add_eq (eq_add_of_sub_eq' h1.symm).symm

private lemma trace_mul_add_trace_mul_inv (A B : SL(2, ℝ)) :
    ((A * B : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ).trace +
      ((A * B⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ).trace =
      (A : Matrix (Fin 2) (Fin 2) ℝ).trace * (B : Matrix (Fin 2) (Fin 2) ℝ).trace := by
  have h1 := congrArg ((A : Matrix (Fin 2) (Fin 2) ℝ) * ·) (sl2_add_inv_eq_trace_smul_one B)
  rw [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one, ← Matrix.SpecialLinearGroup.coe_mul,
    ← Matrix.SpecialLinearGroup.coe_mul] at h1
  have htr := congrArg Matrix.trace h1
  simpa [Matrix.trace_add, Matrix.trace_smul, smul_eq_mul, mul_comm] using htr

private lemma trace_comm_fricke (A B : SL(2, ℝ)) :
    ((A * B * A⁻¹ * B⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ).trace =
      (A : Matrix (Fin 2) (Fin 2) ℝ).trace ^ 2 +
      (B : Matrix (Fin 2) (Fin 2) ℝ).trace ^ 2 +
      ((A * B : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ).trace ^ 2 -
      (A : Matrix (Fin 2) (Fin 2) ℝ).trace *
        (B : Matrix (Fin 2) (Fin 2) ℝ).trace *
        ((A * B : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ).trace - 2 := by
  set a : Matrix (Fin 2) (Fin 2) ℝ := (A : Matrix (Fin 2) (Fin 2) ℝ)
  set b : Matrix (Fin 2) (Fin 2) ℝ := (B : Matrix (Fin 2) (Fin 2) ℝ)
  have ha2 : a * a = a.trace • a - 1 := sl2_mul_self_eq A
  have hb2 : b * b = b.trace • b - 1 := sl2_mul_self_eq B
  have hab2 : (a * b) * (a * b) = (a * b).trace • (a * b) - 1 := by
    simpa [a, b, Matrix.SpecialLinearGroup.coe_mul] using sl2_mul_self_eq (A * B)
  have htr1 : (1 : Matrix (Fin 2) (Fin 2) ℝ).trace = 2 := by simp
  have hcomm : ((A * B * A⁻¹ * B⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) =
      a * b * (a.trace • 1 - a) * (b.trace • 1 - b) := by
    simp only [Matrix.SpecialLinearGroup.coe_mul, sl2_inv_eq_trace_sub, a, b]
  rw [hcomm]
  have hexp : a * b * (a.trace • 1 - a) * (b.trace • 1 - b) =
      (a.trace * b.trace) • (a * b) - a.trace • (a * (b * b)) -
        b.trace • ((a * b) * a) + (a * b) * (a * b) := by
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_one, smul_sub, smul_smul, Matrix.mul_assoc, mul_comm b.trace a.trace]
    abel
  rw [hexp, hb2, hab2]
  have haba : ((a * b) * a).trace = a.trace * (a * b).trace - b.trace := by
    rw [Matrix.trace_mul_comm (a * b) a, ← Matrix.mul_assoc, ha2, Matrix.sub_mul, Matrix.smul_mul,
      Matrix.one_mul, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul]
  have habb : (a * (b.trace • b - 1)).trace = b.trace * (a * b).trace - a.trace := by
    rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_sub, Matrix.trace_smul,
      smul_eq_mul]
  simp only [Matrix.trace_add, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul, htr1, haba, habb,
    Matrix.SpecialLinearGroup.coe_mul, a, b]
  ring

private lemma trace_comm_inv_right (A B : SL(2, ℝ)) :
    ((A * B⁻¹ * A⁻¹ * (B⁻¹)⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ).trace =
      ((A * B * A⁻¹ * B⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ).trace := by
  have h1 : (A * B⁻¹ * A⁻¹ * (B⁻¹)⁻¹ : SL(2, ℝ)) = B⁻¹ * (B * A * B⁻¹ * A⁻¹) * (B⁻¹)⁻¹ := by
    group
  have h2 : (B * A * B⁻¹ * A⁻¹ : SL(2, ℝ)) = (A * B * A⁻¹ * B⁻¹)⁻¹ := by group
  rw [h1, Matrix.SpecialLinearGroup.trace_mul_mul_inv, h2, trace_inv_sl2]

private lemma trace_comm_mul_right (A B : SL(2, ℝ)) :
    (((A * B) * B⁻¹ * (A * B)⁻¹ * (B⁻¹)⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ).trace =
      ((A * B * A⁻¹ * B⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ).trace := by
  have h1 : ((A * B) * B⁻¹ * (A * B)⁻¹ * (B⁻¹)⁻¹ : SL(2, ℝ)) =
      A * B⁻¹ * A⁻¹ * (B⁻¹)⁻¹ := by group
  rw [h1]
  exact trace_comm_inv_right A B

private lemma trace_comm_mul_left (A B : SL(2, ℝ)) :
    ((A⁻¹ * (A * B) * (A⁻¹)⁻¹ * (A * B)⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ).trace =
      ((A * B * A⁻¹ * B⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ).trace := by
  have h1 : (A⁻¹ * (A * B) * (A⁻¹)⁻¹ * (A * B)⁻¹ : SL(2, ℝ)) = B * A * B⁻¹ * A⁻¹ := by group
  have h2 : (B * A * B⁻¹ * A⁻¹ : SL(2, ℝ)) = (A * B * A⁻¹ * B⁻¹)⁻¹ := by group
  rw [h1, h2, trace_inv_sl2]

private lemma fricke_descent_ineq {x y z : ℝ} (hx : 2 < x) (hxy : x ≤ y) (hyz : y ≤ z)
    (hcomm : 4 < x ^ 2 + y ^ 2 + z ^ 2 - x * y * z) : x * y - z < z := by
  by_contra hge
  push Not at hge
  have h1 : 0 ≤ (z - y) * (x * y - z - y) := by nlinarith
  have h2 : x ^ 2 + y ^ 2 + z ^ 2 - x * y * z ≤ x ^ 2 + (2 - x) * y ^ 2 := by nlinarith
  have h3 : (2 - x) * y ^ 2 ≤ (2 - x) * x ^ 2 := by nlinarith
  have h4 : 4 - (3 - x) * x ^ 2 = (x - 2) ^ 2 * (x + 1) := by ring
  have h5 : 0 < (x - 2) ^ 2 * (x + 1) := by positivity
  linarith

private lemma trace_dilation_mul_rotation (s φ : ℝ) :
    ((dilation s * rotation φ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ).trace =
      2 * Real.cosh (s / 2) * Real.cos φ := by
  simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.trace_fin_two, Matrix.mul_apply,
    Fin.sum_univ_two, Matrix.SpecialLinearGroup.coe_dilation, coe_rotation,
    Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Real.cosh_eq]
  ring

private lemma trace_rotation_mul_dilation (φ s : ℝ) :
    ((rotation φ * dilation s : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ).trace =
      2 * Real.cosh (s / 2) * Real.cos φ := by
  simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.trace_fin_two, Matrix.mul_apply,
    Fin.sum_univ_two, Matrix.SpecialLinearGroup.coe_dilation, coe_rotation,
    Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Real.cosh_eq]
  ring

private lemma trace_comm_dilation_sl2 (ℓ : ℝ) (Y : SL(2, ℝ)) :
    ((dilation ℓ * Y * (dilation ℓ)⁻¹ * Y⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ).trace =
      2 - 4 * Real.sinh (ℓ / 2) ^ 2 *
        ((Y : Matrix (Fin 2) (Fin 2) ℝ) 0 1 * (Y : Matrix (Fin 2) (Fin 2) ℝ) 1 0) := by
  have hdet := Y.det_coe
  rw [Matrix.det_fin_two] at hdet
  have hexp : Real.exp (ℓ / 2) * Real.exp (-(ℓ / 2)) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hsinh : (Real.exp (ℓ / 2) - Real.exp (-(ℓ / 2))) ^ 2 = 4 * Real.sinh (ℓ / 2) ^ 2 := by
    rw [Real.sinh_eq]; ring
  rw [dilation_inv]
  simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_inv,
    Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two, Matrix.adjugate_fin_two,
    Matrix.SpecialLinearGroup.coe_dilation, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_zero, Matrix.cons_val_one, neg_div, neg_neg]
  rw [← hsinh]
  linear_combination
    2 * (Y 0 0 * Y 1 1) * hexp + 2 * hdet - 2 * (Y 0 1 * Y 1 0) * hexp

private lemma trace_comm_dilation_rotation (ℓ s φ : ℝ) :
    ((dilation ℓ * (dilation s * rotation φ)⁻¹ * (dilation ℓ)⁻¹ *
        (dilation s * rotation φ) : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ).trace =
      2 + 4 * Real.sinh (ℓ / 2) ^ 2 * Real.sin φ ^ 2 := by
  let Y : SL(2, ℝ) := (dilation s * rotation φ)⁻¹
  have hY : Y = rotation (-φ) * dilation (-s) := by
    simp only [Y, mul_inv_rev, rotation_inv, dilation_inv]
  have heq : (dilation ℓ * (dilation s * rotation φ)⁻¹ * (dilation ℓ)⁻¹ *
      (dilation s * rotation φ) : SL(2, ℝ)) = dilation ℓ * Y * (dilation ℓ)⁻¹ * Y⁻¹ := by
    simp only [Y, inv_inv]
  rw [heq, trace_comm_dilation_sl2, hY]
  have h01 : ((rotation (-φ) * dilation (-s) : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) 0 1 =
      -(Real.sin φ * Real.exp (s / 2)) := by
    simp [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two,
      coe_rotation, Matrix.SpecialLinearGroup.coe_dilation, Real.sin_neg, neg_div]
  have h10 : ((rotation (-φ) * dilation (-s) : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) 1 0 =
      Real.sin φ * Real.exp (-(s / 2)) := by
    simp [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two,
      coe_rotation, Matrix.SpecialLinearGroup.coe_dilation, Real.sin_neg, neg_div]
  rw [h01, h10]
  have hes : Real.exp (s / 2) * Real.exp (-(s / 2)) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  linear_combination 4 * Real.sinh (ℓ / 2) ^ 2 * Real.sin φ ^ 2 * hes

private lemma abs_trace_eq_two_cosh_half_length {M : SL(2, ℝ)} {σ : PSL(2, ℝ)} {s : ℝ}
    (hM : (M : PSL(2, ℝ)) = σ * ↑(dilation s) * σ⁻¹) :
    |(M : Matrix (Fin 2) (Fin 2) ℝ).trace| = 2 * Real.cosh (s / 2) := by
  obtain ⟨G, hG⟩ := QuotientGroup.mk_surjective σ
  have hker : M⁻¹ * (G * dilation s * G⁻¹) ∈ Subgroup.center SL(2, ℝ) := by
    refine (QuotientGroup.eq_one_iff _).mp ?_
    rw [QuotientGroup.mk_mul, QuotientGroup.mk_inv, hM, QuotientGroup.mk_mul,
      QuotientGroup.mk_mul, QuotientGroup.mk_inv, hG]
    group
  have htr_conj : ((G * dilation s * G⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ).trace =
      2 * Real.cosh (s / 2) := by
    rw [Matrix.SpecialLinearGroup.trace_mul_mul_inv, Matrix.SpecialLinearGroup.trace_dilation,
      Real.cosh_eq]
    ring
  have hpos : 0 < 2 * Real.cosh (s / 2) := by positivity
  rcases Matrix.SpecialLinearGroup.mem_center_iff_eq_one_or_eq_neg_one.mp hker with h1 | hneg1
  · rw [inv_mul_eq_one.mp h1, htr_conj, abs_of_pos hpos]
  · have hMeq : G * dilation s * G⁻¹ = -M := by simpa using congrArg (M * ·) hneg1
    have htr_neg : ((-M : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ).trace =
        -(M : Matrix (Fin 2) (Fin 2) ℝ).trace := by
      rw [Matrix.SpecialLinearGroup.coe_neg, Matrix.trace_neg]
    rw [← abs_neg, ← htr_neg, ← hMeq, htr_conj, abs_of_pos hpos]

private lemma pslTranslationLength_pow_of_ne_one {g : ℕ} (X : ModuliSpace g)
    {u : moduliGroup X} (hu : u ≠ 1) (m : ℕ) :
    pslTranslationLength (u.1 ^ m) = (m : ℝ) * pslTranslationLength u.1 := by
  obtain ⟨σ, s, hs, hEq⟩ := exists_eq_conj_dilation_of_isClosedFuchsianGroup (moduliIsClosed X) hu
  have hu_val : u.1 = σ * ↑(dilation s) * σ⁻¹ := hEq
  rw [hu_val, ← zpow_natCast, pslTranslationLength_zpow_conj_dilation, pslTranslationLength_conj,
    pslTranslationLength_dilation, abs_of_pos hs]
  simp

private lemma exists_primitive_pow_eq {g : ℕ} (X : ModuliSpace g)
    {γ : moduliGroup X} (hγ : γ ≠ 1) :
    ∃ (p : {u : moduliGroup X // IsPrimitiveIn u}) (k : ℕ), 1 ≤ k ∧ γ = p.1 ^ k := by
  have hsys_pos : 0 < systole X := systole_pos X
  suffices h : ∀ N : ℕ, ∀ u : moduliGroup X, u ≠ 1 →
      pslTranslationLength u.1 < (N : ℝ) * systole X →
      ∃ (p : {w : moduliGroup X // IsPrimitiveIn w}) (k : ℕ), 1 ≤ k ∧ u = p.1 ^ k by
    obtain ⟨N, hN⟩ := exists_nat_gt (pslTranslationLength γ.1 / systole X)
    exact h N γ hγ ((div_lt_iff₀ hsys_pos).mp hN)
  intro N
  induction N using Nat.strong_induction_on with | ind N ih =>
  intro u hu hlt
  by_cases hprim : IsPrimitiveIn u
  · exact ⟨⟨u, hprim⟩, 1, le_rfl, (pow_one u).symm⟩
  · have hnot : ¬ (∀ d : moduliGroup X, ∀ m : ℕ, 2 ≤ m → u ≠ d ^ m) := fun hall ↦
      hprim ⟨hu, hall⟩
    push Not at hnot
    obtain ⟨d, m, hm, rfl⟩ := hnot
    have hd_ne : d ≠ 1 := fun h1 ↦ hu (by rw [h1, one_pow])
    have hd_pos : 0 < pslTranslationLength d.1 :=
      (systole_pos X).trans_le (systole_le_pslTranslationLength X hd_ne)
    have hpow_len : pslTranslationLength (d ^ m : moduliGroup X).1 =
        (m : ℝ) * pslTranslationLength d.1 := by
      change pslTranslationLength (d.1 ^ m) = _
      exact pslTranslationLength_pow_of_ne_one X hd_ne m
    have hsys_d : systole X ≤ pslTranslationLength d.1 := systole_le_pslTranslationLength X hd_ne
    have hm_real : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have hN_ge2 : 2 ≤ N := by
      have h1 : 2 * systole X ≤ (m : ℝ) * pslTranslationLength d.1 := by nlinarith
      have h2 : (2 : ℝ) < (N : ℝ) := by nlinarith [hpow_len]
      have : 2 < N := by exact_mod_cast h2
      omega
    have hd_lt : pslTranslationLength d.1 < ((N - 1 : ℕ) : ℝ) * systole X := by
      have hcast : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
        simpa using Nat.cast_sub (R := ℝ) (by omega : 1 ≤ N)
      rw [hpow_len] at hlt
      rw [hcast]
      nlinarith
    obtain ⟨p, k, hk, hpk⟩ := ih (N - 1) (by omega) d hd_ne hd_lt
    exact ⟨p, k * m, by nlinarith, by rw [hpk, pow_mul]⟩

private lemma finite_traces_of_isClosedFuchsianGroup {g : ℕ} (X : ModuliSpace g)
    (τ : PSL(2, ℝ)) (L : ℝ) :
    {t : ℝ | ∃ M : SL(2, ℝ),
      (M : PSL(2, ℝ)) ∈ (moduliGroup X).map (MulAut.conj τ).toMonoidHom ∧
      2 < (M : Matrix (Fin 2) (Fin 2) ℝ).trace ∧
      (M : Matrix (Fin 2) (Fin 2) ℝ).trace ≤ 2 * Real.cosh (L / 2) ∧
      (M : Matrix (Fin 2) (Fin 2) ℝ).trace = t}.Finite := by
  have hfin_c := finite_unorientedClosedGeodesic_length_le X |L|
  refine (hfin_c.image
    (fun c : UnorientedClosedGeodesic X ↦ 2 * Real.cosh (c.length / 2))).subset ?_
  rintro t ⟨M, ⟨γ, hγ, hM_eq⟩, hM_gt, hM_le, rfl⟩
  have hM_conj : τ * γ * τ⁻¹ = (M : PSL(2, ℝ)) := by
    simpa [MulAut.conj_apply] using hM_eq
  have hγ_ne : (⟨γ, hγ⟩ : moduliGroup X) ≠ 1 := by
    intro h1
    have hM1 : (M : PSL(2, ℝ)) = 1 := by
      have : γ = 1 := congrArg Subtype.val h1
      rw [← hM_conj, this, mul_one, mul_inv_cancel]
    rcases Matrix.SpecialLinearGroup.mem_center_iff_eq_one_or_eq_neg_one.mp
        ((QuotientGroup.eq_one_iff M).mp hM1) with rfl | rfl
    · simp at hM_gt
    · rw [Matrix.SpecialLinearGroup.coe_neg, Matrix.trace_neg, Matrix.SpecialLinearGroup.coe_one,
        Matrix.trace_one] at hM_gt
      norm_num at hM_gt
  obtain ⟨σ, s, hs, hγ_dil⟩ :=
    exists_eq_conj_dilation_of_isClosedFuchsianGroup (moduliIsClosed X) hγ_ne
  have hγ_val : γ = σ * ↑(dilation s) * σ⁻¹ := hγ_dil
  have hM_dil : (M : PSL(2, ℝ)) = (τ * σ) * ↑(dilation s) * (τ * σ)⁻¹ := by
    rw [← hM_conj, hγ_val]; group
  have htr_eq : (M : Matrix (Fin 2) (Fin 2) ℝ).trace = 2 * Real.cosh (s / 2) := by
    have habs := abs_trace_eq_two_cosh_half_length hM_dil
    rwa [abs_of_pos (by linarith)] at habs
  have hs_le : s ≤ |L| := by
    have hch : Real.cosh (s / 2) ≤ Real.cosh (L / 2) := by linarith
    have hle_abs : |s / 2| ≤ |L / 2| := Real.cosh_le_cosh.mp hch
    rw [abs_of_pos (half_pos hs), abs_div, abs_of_pos (two_pos : (0 : ℝ) < 2)] at hle_abs
    linarith
  obtain ⟨p, k, hk, hpk⟩ := exists_primitive_pow_eq X hγ_ne
  let c : UnorientedClosedGeodesic X :=
    ⟨Quotient.mk (unorientedPrimitiveSetoid X) (Quotient.mk _ p), k, hk⟩
  have hclen : c.length = s := by
    change (k : ℝ) * pslTranslationLength p.1.1 = s
    have hlen_γ : pslTranslationLength γ = s := by
      rw [hγ_val, pslTranslationLength_conj, pslTranslationLength_dilation, abs_of_pos hs]
    have hlen_pk : pslTranslationLength γ = (k : ℝ) * pslTranslationLength p.1.1 := by
      have hval : γ = p.1.1 ^ k := by simpa using congrArg Subtype.val hpk
      rw [hval, pslTranslationLength_pow_of_ne_one X p.2.1 k]
    linarith
  exact ⟨c, by change c.length ≤ |L|; linarith, by dsimp only; rw [hclen, ← htr_eq]⟩

/-- **Buser's Collar Length Lower Bound for Non-Simple Closed Geodesics** (Buser 1992, Theorem
4.2.2), proved under standard Lean axioms via Fricke trace descent in `SL(2, ℝ)`:
every non-simple primitive closed geodesic `γ` on `X : ModuliSpace g` has length
`4 * Real.arsinh 1 ≤ geodesicLength γ`. -/
theorem nonsimple_geodesicLength_ge_four_arsinh_one (g : ℕ) (X : ModuliSpace g)
    (γ : PrimitiveGeodesic X) (h : IsNonsimple γ) :
    4 * Real.arsinh 1 ≤ geodesicLength γ := by
  induction γ using Quotient.inductionOn with | h a =>
  change ¬ (∀ δ : moduliGroup X, δ.1 • pslAxis a.1.1 = pslAxis a.1.1 ∨
    Disjoint (δ.1 • pslAxis a.1.1) (pslAxis a.1.1)) at h
  push Not at h
  obtain ⟨δ₀, hδ₀_ne, hδ₀_ndisj⟩ := h
  obtain ⟨σ, ℓ, hℓ, ha_dil⟩ :=
    exists_eq_conj_dilation_of_isClosedFuchsianGroup (moduliIsClosed X) a.2.1
  have hlen_eq : geodesicLength (Quotient.mk _ a) = ℓ := by
    change pslTranslationLength a.1.1 = ℓ
    rw [ha_dil, pslTranslationLength_conj, pslTranslationLength_dilation, abs_of_pos hℓ]
  rw [hlen_eq]
  have hax_a : pslAxis a.1.1 = σ • Set.range (geodesicLine (1 : PSL(2, ℝ))) := by
    rw [ha_dil, pslAxis_conj_dilation σ hℓ.ne', smul_range_geodesicLine, mul_one]
  rw [Set.not_disjoint_iff] at hδ₀_ndisj
  obtain ⟨w₁, ⟨w₀, hw₀, hw₁_eq⟩, hw₁_ax⟩ := hδ₀_ndisj
  rw [hax_a] at hw₀ hw₁_ax
  obtain ⟨_, ⟨t₀, rfl⟩, rfl⟩ := hw₀
  obtain ⟨_, ⟨t₁, rfl⟩, hw₁_t1⟩ := hw₁_ax
  dsimp only at hw₁_eq hw₁_t1
  let τ : PSL(2, ℝ) := ↑(dilation (-t₀)) * σ⁻¹
  let Γ' : Subgroup PSL(2, ℝ) := (moduliGroup X).map (MulAut.conj τ).toMonoidHom
  have hΓ'_hyp : ∀ u : PSL(2, ℝ), u ∈ Γ' → u ≠ 1 →
      ∃ (σ' : PSL(2, ℝ)) (s' : ℝ), 0 < s' ∧ u = σ' * ↑(dilation s') * σ'⁻¹ := by
    rintro _ ⟨u₀, hu₀, rfl⟩ hu_ne
    have hu₀_ne : (⟨u₀, hu₀⟩ : moduliGroup X) ≠ 1 := by
      intro h1; apply hu_ne
      have : u₀ = 1 := congrArg Subtype.val h1
      simp [MulAut.conj_apply, this]
    obtain ⟨σ', s', hs', hEq⟩ :=
      exists_eq_conj_dilation_of_isClosedFuchsianGroup (moduliIsClosed X) hu₀_ne
    have hu₀_eq : u₀ = σ' * ↑(dilation s') * σ'⁻¹ := hEq
    refine ⟨τ * σ', s', hs', ?_⟩
    rw [MulEquiv.coe_toMonoidHom, MulAut.conj_apply, hu₀_eq]
    group
  have hΓ'_tr_gt : ∀ M : SL(2, ℝ), (M : PSL(2, ℝ)) ∈ Γ' → (M : PSL(2, ℝ)) ≠ 1 →
      2 < |(M : Matrix (Fin 2) (Fin 2) ℝ).trace| := by
    intro M hM hM_ne
    obtain ⟨σ', s', hs', hEq⟩ := hΓ'_hyp _ hM hM_ne
    rw [abs_trace_eq_two_cosh_half_length hEq]
    linarith [Real.one_lt_cosh.mpr (half_pos hs').ne']
  have hD_mem : (↑(dilation ℓ) : PSL(2, ℝ)) ∈ Γ' := by
    refine ⟨a.1.1, a.1.2, ?_⟩
    change τ * a.1.1 * τ⁻¹ = ↑(dilation ℓ)
    rw [ha_dil]
    have hcomm : (↑(dilation (-t₀)) : PSL(2, ℝ)) * ↑(dilation ℓ) * (↑(dilation (-t₀)))⁻¹ =
        ↑(dilation ℓ) := by
      rw [← QuotientGroup.mk_inv, ← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul,
        dilation_inv, ← dilation_add, ← dilation_add]
      congr 2; ring
    calc τ * (σ * ↑(dilation ℓ) * σ⁻¹) * τ⁻¹
        = ↑(dilation (-t₀)) * ↑(dilation ℓ) * (↑(dilation (-t₀)))⁻¹ := by
          dsimp only [τ]; group
      _ = ↑(dilation ℓ) := hcomm
  let k : ℤ := Int.floor ((t₁ - t₀) / ℓ)
  let s₁ : ℝ := t₁ - t₀ - (k : ℝ) * ℓ
  have hs₁_nn : 0 ≤ s₁ := by
    have hk := Int.floor_le ((t₁ - t₀) / ℓ)
    have : (k : ℝ) * ℓ ≤ t₁ - t₀ := (le_div_iff₀ hℓ).mp hk
    dsimp only [s₁]; linarith
  have hs₁_lt : s₁ < ℓ := by
    have hk := Int.lt_floor_add_one ((t₁ - t₀) / ℓ)
    have : t₁ - t₀ < ((k : ℝ) + 1) * ℓ := (div_lt_iff₀ hℓ).mp hk
    dsimp only [s₁]; linarith
  let δ : PSL(2, ℝ) := (↑(dilation ℓ) : PSL(2, ℝ)) ^ (-k) * (τ * δ₀.1 * τ⁻¹)
  have hδ_mem : δ ∈ Γ' :=
    Γ'.mul_mem (Γ'.zpow_mem hD_mem (-k)) ⟨δ₀.1, δ₀.2, rfl⟩
  have hδ_smul_I : δ • UpperHalfPlane.I = (↑(dilation s₁) : PSL(2, ℝ)) • UpperHalfPlane.I := by
    have h1 : (τ * δ₀.1 * τ⁻¹) • UpperHalfPlane.I =
        (↑(dilation (t₁ - t₀)) : PSL(2, ℝ)) • UpperHalfPlane.I := by
      have hτinv : τ⁻¹ • UpperHalfPlane.I = σ • geodesicLine (1 : PSL(2, ℝ)) t₀ := by
        simp only [τ, mul_inv_rev, inv_inv, mul_smul, ← QuotientGroup.mk_inv, dilation_inv,
          neg_neg, geodesicLine_one_eq_dilation_smul_I, UpperHalfPlane.pslMk_smul]
      rw [mul_smul, mul_smul, hτinv, hw₁_eq, ← hw₁_t1]
      dsimp only [τ]
      rw [mul_smul, inv_smul_smul, geodesicLine_one_eq_dilation_smul_I,
        ← UpperHalfPlane.pslMk_smul, ← mul_smul, ← QuotientGroup.mk_mul, ← dilation_add,
        show -t₀ + t₁ = t₁ - t₀ by ring]
    have hpow : (↑(dilation ℓ) : PSL(2, ℝ)) ^ (-k) = ↑(dilation (-(k : ℝ) * ℓ)) := by
      rw [← QuotientGroup.mk_zpow, dilation_zpow]; congr 2; push_cast; ring
    rw [show δ • UpperHalfPlane.I = ((↑(dilation ℓ) : PSL(2, ℝ)) ^ (-k)) •
        ((τ * δ₀.1 * τ⁻¹) • UpperHalfPlane.I) by simp [δ, mul_smul],
      h1, hpow, ← mul_smul, ← QuotientGroup.mk_mul, ← dilation_add,
      show -(k : ℝ) * ℓ + (t₁ - t₀) = s₁ by dsimp only [s₁]; ring]
  have hst : ∀ r : ℝ, (↑(dilation r) : PSL(2, ℝ)) • Set.range (geodesicLine (1 : PSL(2, ℝ))) =
      Set.range (geodesicLine (1 : PSL(2, ℝ))) := fun r ↦ by
    rw [smul_range_geodesicLine, mul_one, ← one_mul (↑(dilation r) : PSL(2, ℝ)),
      range_geodesicLine_mul_dilation]
  have hδ_ax_ne : δ • Set.range (geodesicLine (1 : PSL(2, ℝ))) ≠
      Set.range (geodesicLine (1 : PSL(2, ℝ))) := by
    intro heq
    apply hδ₀_ne
    rw [hax_a]
    have hpow : (↑(dilation ℓ) : PSL(2, ℝ)) ^ (-k) = ↑(dilation (-(k : ℝ) * ℓ)) := by
      rw [← QuotientGroup.mk_zpow, dilation_zpow]; congr 2; push_cast; ring
    have h2 : (τ * δ₀.1 * τ⁻¹) • Set.range (geodesicLine (1 : PSL(2, ℝ))) =
        Set.range (geodesicLine (1 : PSL(2, ℝ))) := by
      have h3 := congrArg ((↑(dilation ((k : ℝ) * ℓ)) : PSL(2, ℝ)) • ·) heq
      rw [hst] at h3
      have h4 : (↑(dilation ((k : ℝ) * ℓ)) : PSL(2, ℝ)) * δ = τ * δ₀.1 * τ⁻¹ := by
        simp only [δ, hpow, ← mul_assoc, ← QuotientGroup.mk_mul, ← dilation_add]
        have : (k : ℝ) * ℓ + -(k : ℝ) * ℓ = 0 := by ring
        rw [this, dilation_zero, QuotientGroup.mk_one, one_mul]
      rwa [← mul_smul, h4] at h3
    have h5 := congrArg ((σ * ↑(dilation t₀)) • ·) h2
    have h6 : (σ * ↑(dilation t₀)) * (τ * δ₀.1 * τ⁻¹) = δ₀.1 * (σ * ↑(dilation t₀)) := by
      simp only [τ, mul_inv_rev, inv_inv, ← QuotientGroup.mk_inv, dilation_inv, neg_neg]
      have hd : (↑(dilation t₀) : PSL(2, ℝ)) * ↑(dilation (-t₀)) = 1 := by
        rw [← QuotientGroup.mk_mul, ← dilation_add, add_neg_cancel, dilation_zero,
          QuotientGroup.mk_one]
      calc σ * ↑(dilation t₀) * (↑(dilation (-t₀)) * σ⁻¹ * δ₀.1 * (σ * ↑(dilation t₀)))
          = σ * (↑(dilation t₀) * ↑(dilation (-t₀))) * σ⁻¹ * δ₀.1 * (σ * ↑(dilation t₀)) := by
            group
        _ = δ₀.1 * (σ * ↑(dilation t₀)) := by rw [hd]; group
    rw [← mul_smul, h6, mul_smul, mul_smul, hst] at h5
    exact h5
  have hfix : ((↑(dilation s₁) : PSL(2, ℝ))⁻¹ * δ) • UpperHalfPlane.I = UpperHalfPlane.I := by
    rw [mul_smul, hδ_smul_I, inv_smul_smul]
  obtain ⟨φ, hφ_le, hφ_eq⟩ := exists_rotation_abs_le_pi_div_two_of_smul_I_eq_I hfix
  have hδ_eq : δ = ↑(dilation s₁ * rotation φ) := by
    rw [QuotientGroup.mk_mul, ← hφ_eq]; group
  have hs₁_pos : 0 < s₁ := by
    rcases hs₁_nn.eq_or_lt with h0 | hpos
    · exfalso
      have hδ_rot : δ = ↑(rotation φ) := by
        rw [hδ_eq, ← h0, dilation_zero, one_mul]
      have htr_le : |(rotation φ : Matrix (Fin 2) (Fin 2) ℝ).trace| ≤ 2 := by
        have htr : (rotation φ : Matrix (Fin 2) (Fin 2) ℝ).trace = 2 * Real.cos φ := by
          simp [Matrix.trace_fin_two, coe_rotation]; ring
        rw [htr, abs_mul, abs_of_pos two_pos]
        linarith [Real.abs_cos_le_one φ]
      have hδ_ne : δ ≠ 1 := fun h1 ↦ hδ_ax_ne (by rw [h1, one_smul])
      linarith [hΓ'_tr_gt (rotation φ) (hδ_rot ▸ hδ_mem) (hδ_rot ▸ hδ_ne)]
    · exact hpos
  let s₂ : ℝ := ℓ - s₁
  have hs₂_pos : 0 < s₂ := by dsimp only [s₂]; linarith
  let A₀ : SL(2, ℝ) := dilation s₁ * rotation φ
  let D : SL(2, ℝ) := dilation ℓ
  let B₀ : SL(2, ℝ) := A₀⁻¹ * D
  have hA₀_psl : (A₀ : PSL(2, ℝ)) = δ := hδ_eq.symm
  have hA₀_ne : (A₀ : PSL(2, ℝ)) ≠ 1 := fun h1 ↦ hδ_ax_ne (by rw [← hA₀_psl, h1, one_smul])
  have hB₀_mem : (B₀ : PSL(2, ℝ)) ∈ Γ' := by
    rw [show (B₀ : PSL(2, ℝ)) = δ⁻¹ * ↑D by
      simp only [B₀, QuotientGroup.mk_mul, QuotientGroup.mk_inv, hA₀_psl]]
    exact Γ'.mul_mem (Γ'.inv_mem hδ_mem) hD_mem
  have hB₀_eq : B₀ = rotation (-φ) * dilation s₂ := by
    simp only [B₀, A₀, D, mul_inv_rev, rotation_inv, dilation_inv, mul_assoc, ← dilation_add]
    congr 2; dsimp only [s₂]; ring
  have hB₀_ne : (B₀ : PSL(2, ℝ)) ≠ 1 := by
    intro h1
    have hδD : δ = ↑D := by
      have : (A₀ : PSL(2, ℝ))⁻¹ * ↑D = 1 := by
        simpa only [B₀, QuotientGroup.mk_mul, QuotientGroup.mk_inv] using h1
      rw [← hA₀_psl]; exact inv_mul_eq_one.mp this
    apply hδ_ax_ne
    rw [hδD]; exact hst ℓ
  have hA₀_tr_gt : 2 < |(A₀ : Matrix (Fin 2) (Fin 2) ℝ).trace| :=
    hΓ'_tr_gt A₀ (hA₀_psl ▸ hδ_mem) hA₀_ne
  have hB₀_tr_gt : 2 < |(B₀ : Matrix (Fin 2) (Fin 2) ℝ).trace| :=
    hΓ'_tr_gt B₀ hB₀_mem hB₀_ne
  have hcos_pos : 0 < Real.cos φ := by
    have hnn : 0 ≤ Real.cos φ := Real.cos_nonneg_of_mem_Icc (abs_le.mp hφ_le)
    rcases hnn.eq_or_lt with h0 | hpos
    · exfalso
      rw [trace_dilation_mul_rotation, ← h0, mul_zero, abs_zero] at hA₀_tr_gt
      linarith
    · exact hpos
  have hsin_ne : Real.sin φ ≠ 0 := by
    intro hsin0
    have hφ0 : φ = 0 := by
      rcases Real.sin_eq_zero_iff.mp hsin0 with ⟨n, hn⟩
      have hpi : 0 < Real.pi := Real.pi_pos
      have hn0 : n = 0 := by
        have habs := abs_le.mp hφ_le
        have hlt1 : (n : ℝ) < 1 := by nlinarith
        have hgt1 : (-1 : ℝ) < n := by nlinarith
        have : n < 1 := by exact_mod_cast hlt1
        have : -1 < n := by exact_mod_cast hgt1
        omega
      rw [hn0] at hn; simp at hn; exact hn.symm
    apply hδ_ax_ne
    rw [hδ_eq, hφ0, rotation_zero, mul_one]; exact hst s₁
  have htrD : (D : Matrix (Fin 2) (Fin 2) ℝ).trace = 2 * Real.cosh (ℓ / 2) := by
    rw [show D = dilation ℓ from rfl, Matrix.SpecialLinearGroup.trace_dilation, Real.cosh_eq]
    ring
  have htrA₀ : 2 < (A₀ : Matrix (Fin 2) (Fin 2) ℝ).trace ∧
      (A₀ : Matrix (Fin 2) (Fin 2) ℝ).trace ≤ (D : Matrix (Fin 2) (Fin 2) ℝ).trace := by
    have htr := trace_dilation_mul_rotation s₁ φ
    have hpos : 0 < (A₀ : Matrix (Fin 2) (Fin 2) ℝ).trace := by
      rw [htr]; positivity
    rw [abs_of_pos hpos] at hA₀_tr_gt
    refine ⟨hA₀_tr_gt, ?_⟩
    rw [htr, htrD]
    have hc1 : Real.cos φ ≤ 1 := Real.cos_le_one φ
    have hc2 : Real.cosh (s₁ / 2) ≤ Real.cosh (ℓ / 2) :=
      Real.cosh_le_cosh.mpr
        (by rw [abs_of_pos (half_pos hs₁_pos), abs_of_pos (half_pos hℓ)]; linarith)
    nlinarith [Real.cosh_pos (s₁ / 2)]
  have htrB₀ : 2 < (B₀ : Matrix (Fin 2) (Fin 2) ℝ).trace ∧
      (B₀ : Matrix (Fin 2) (Fin 2) ℝ).trace ≤ (D : Matrix (Fin 2) (Fin 2) ℝ).trace := by
    have htr : (B₀ : Matrix (Fin 2) (Fin 2) ℝ).trace = 2 * Real.cosh (s₂ / 2) * Real.cos φ := by
      rw [hB₀_eq, trace_rotation_mul_dilation, Real.cos_neg]
    have hpos : 0 < (B₀ : Matrix (Fin 2) (Fin 2) ℝ).trace := by
      rw [htr]; positivity
    rw [abs_of_pos hpos] at hB₀_tr_gt
    refine ⟨hB₀_tr_gt, ?_⟩
    rw [htr, htrD]
    have hc1 : Real.cos φ ≤ 1 := Real.cos_le_one φ
    have hc2 : Real.cosh (s₂ / 2) ≤ Real.cosh (ℓ / 2) :=
      Real.cosh_le_cosh.mpr
        (by rw [abs_of_pos (half_pos hs₂_pos), abs_of_pos (half_pos hℓ)]; dsimp [s₂]; linarith)
    nlinarith [Real.cosh_pos (s₂ / 2)]
  have htrD_gt : 2 < (D : Matrix (Fin 2) (Fin 2) ℝ).trace := by
    rw [htrD]; linarith [Real.one_lt_cosh.mpr (half_pos hℓ).ne']
  have hcomm₀_gt : 2 < ((A₀ * B₀ * A₀⁻¹ * B₀⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ).trace := by
    have hAB : A₀ * B₀ = D := by simp [B₀]
    have heq : (A₀ * B₀ * A₀⁻¹ * B₀⁻¹ : SL(2, ℝ)) = D * A₀⁻¹ * D⁻¹ * A₀ := by
      calc A₀ * B₀ * A₀⁻¹ * B₀⁻¹ = D * A₀⁻¹ * (A₀⁻¹ * D)⁻¹ := by rw [hAB]
        _ = D * A₀⁻¹ * D⁻¹ * A₀ := by group
    rw [heq, trace_comm_dilation_rotation]
    have h1 : 0 < Real.sinh (ℓ / 2) ^ 2 := sq_pos_of_pos (Real.sinh_pos_iff.mpr (half_pos hℓ))
    have h2 : 0 < Real.sin φ ^ 2 := sq_pos_of_ne_zero hsin_ne
    nlinarith
  let Tbound : ℝ := (D : Matrix (Fin 2) (Fin 2) ℝ).trace
  let S : Set (SL(2, ℝ) × SL(2, ℝ) × SL(2, ℝ)) :=
    {p | (p.1 : PSL(2, ℝ)) ∈ Γ' ∧ (p.2.1 : PSL(2, ℝ)) ∈ Γ' ∧ p.1 * p.2.1 = p.2.2 ∧
      2 < (p.1 : Matrix (Fin 2) (Fin 2) ℝ).trace ∧
      2 < (p.2.1 : Matrix (Fin 2) (Fin 2) ℝ).trace ∧
      2 < (p.2.2 : Matrix (Fin 2) (Fin 2) ℝ).trace ∧
      (p.1 : Matrix (Fin 2) (Fin 2) ℝ).trace ≤ Tbound ∧
      (p.2.1 : Matrix (Fin 2) (Fin 2) ℝ).trace ≤ Tbound ∧
      (p.2.2 : Matrix (Fin 2) (Fin 2) ℝ).trace ≤ Tbound ∧
      2 < ((p.1 * p.2.1 * p.1⁻¹ * p.2.1⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ).trace}
  have hp₀ : (A₀, B₀, D) ∈ S :=
    ⟨hA₀_psl ▸ hδ_mem, hB₀_mem, by simp [B₀], htrA₀.1, htrB₀.1, htrD_gt,
      htrA₀.2, htrB₀.2, le_rfl, hcomm₀_gt⟩
  let sumFn : SL(2, ℝ) × SL(2, ℝ) × SL(2, ℝ) → ℝ := fun p ↦
    (p.1 : Matrix (Fin 2) (Fin 2) ℝ).trace +
    (p.2.1 : Matrix (Fin 2) (Fin 2) ℝ).trace +
    (p.2.2 : Matrix (Fin 2) (Fin 2) ℝ).trace
  have hfin_vals : (sumFn '' S).Finite := by
    have hTfin := finite_traces_of_isClosedFuchsianGroup X τ ℓ
    refine ((hTfin.prod (hTfin.prod hTfin)).image
      (fun q : ℝ × ℝ × ℝ ↦ q.1 + q.2.1 + q.2.2)).subset ?_
    rintro _ ⟨⟨M₁, M₂, M₃⟩, hmem, rfl⟩
    dsimp only [S, Set.mem_ofPred_eq] at hmem
    refine ⟨((M₁ : Matrix (Fin 2) (Fin 2) ℝ).trace,
      (M₂ : Matrix (Fin 2) (Fin 2) ℝ).trace,
      (M₃ : Matrix (Fin 2) (Fin 2) ℝ).trace), ⟨?_, ?_, ?_⟩, rfl⟩
    · exact ⟨M₁, hmem.1, hmem.2.2.2.1, by rw [← htrD]; exact hmem.2.2.2.2.2.2.1, rfl⟩
    · exact ⟨M₂, hmem.2.1, hmem.2.2.2.2.1, by rw [← htrD]; exact hmem.2.2.2.2.2.2.2.1, rfl⟩
    · refine ⟨M₃, ?_, hmem.2.2.2.2.2.1, by rw [← htrD]; exact hmem.2.2.2.2.2.2.2.2.1, rfl⟩
      rw [← hmem.2.2.1, QuotientGroup.mk_mul]; exact Γ'.mul_mem hmem.1 hmem.2.1
  have hne_vals : (sumFn '' S).Nonempty := ⟨sumFn (A₀, B₀, D), ⟨(A₀, B₀, D), hp₀, rfl⟩⟩
  obtain ⟨m_min, hm_mem_fin, hm_le_fin⟩ :=
    hfin_vals.toFinset.exists_min_image id (by simpa [Set.Finite.mem_toFinset] using hne_vals)
  have hm_mem : m_min ∈ sumFn '' S := (Set.Finite.mem_toFinset hfin_vals).mp hm_mem_fin
  have hm_le : ∀ v ∈ sumFn '' S, m_min ≤ v := fun v hv ↦
    hm_le_fin v ((Set.Finite.mem_toFinset hfin_vals).mpr hv)
  obtain ⟨⟨X₀, Y₀, Z₀⟩, hS₀, hsum_eq⟩ := hm_mem
  have hnorm : ∃ X₁ Y₁ Z₁ : SL(2, ℝ), (X₁, Y₁, Z₁) ∈ S ∧ sumFn (X₁, Y₁, Z₁) = m_min ∧
      (X₁ : Matrix (Fin 2) (Fin 2) ℝ).trace ≤ (Z₁ : Matrix (Fin 2) (Fin 2) ℝ).trace ∧
      (Y₁ : Matrix (Fin 2) (Fin 2) ℝ).trace ≤ (Z₁ : Matrix (Fin 2) (Fin 2) ℝ).trace := by
    dsimp only [S, Set.mem_ofPred_eq] at hS₀
    set x := (X₀ : Matrix (Fin 2) (Fin 2) ℝ).trace
    set y := (Y₀ : Matrix (Fin 2) (Fin 2) ℝ).trace
    set z := (Z₀ : Matrix (Fin 2) (Fin 2) ℝ).trace
    have hZ₀_mem : (Z₀ : PSL(2, ℝ)) ∈ Γ' := by
      rw [← hS₀.2.2.1, QuotientGroup.mk_mul]; exact Γ'.mul_mem hS₀.1 hS₀.2.1
    by_cases hxz : x ≤ z
    · by_cases hyz : y ≤ z
      · exact ⟨X₀, Y₀, Z₀, hS₀, hsum_eq, hxz, hyz⟩
      · refine ⟨X₀⁻¹, Z₀, Y₀, ?_, ?_, ?_, ?_⟩
        · dsimp only [S, Set.mem_ofPred_eq]
          refine ⟨?_, hZ₀_mem, ?_, ?_, hS₀.2.2.2.2.2.1, hS₀.2.2.2.2.1,
            ?_, hS₀.2.2.2.2.2.2.2.2.1, hS₀.2.2.2.2.2.2.2.1, ?_⟩
          · rw [QuotientGroup.mk_inv]; exact Γ'.inv_mem hS₀.1
          · rw [← hS₀.2.2.1]; group
          · rw [trace_inv_sl2]; exact hS₀.2.2.2.1
          · rw [trace_inv_sl2]; exact hS₀.2.2.2.2.2.2.1
          · rw [← hS₀.2.2.1, trace_comm_mul_left]; exact hS₀.2.2.2.2.2.2.2.2.2
        · dsimp only [sumFn]; rw [trace_inv_sl2]; linarith [hsum_eq]
        · rw [trace_inv_sl2]; linarith
        · linarith
    · by_cases hxy : y ≤ x
      · refine ⟨Z₀, Y₀⁻¹, X₀, ?_, ?_, ?_, ?_⟩
        · dsimp only [S, Set.mem_ofPred_eq]
          refine ⟨hZ₀_mem, ?_, ?_, hS₀.2.2.2.2.2.1, ?_, hS₀.2.2.2.1,
            hS₀.2.2.2.2.2.2.2.2.1, ?_, hS₀.2.2.2.2.2.2.1, ?_⟩
          · rw [QuotientGroup.mk_inv]; exact Γ'.inv_mem hS₀.2.1
          · rw [← hS₀.2.2.1]; group
          · rw [trace_inv_sl2]; exact hS₀.2.2.2.2.1
          · rw [trace_inv_sl2]; exact hS₀.2.2.2.2.2.2.2.1
          · rw [← hS₀.2.2.1, trace_comm_mul_right]; exact hS₀.2.2.2.2.2.2.2.2.2
        · dsimp only [sumFn]; rw [trace_inv_sl2]; linarith [hsum_eq]
        · linarith
        · rw [trace_inv_sl2]; exact hxy
      · refine ⟨X₀⁻¹, Z₀, Y₀, ?_, ?_, ?_, ?_⟩
        · dsimp only [S, Set.mem_ofPred_eq]
          refine ⟨?_, hZ₀_mem, ?_, ?_, hS₀.2.2.2.2.2.1, hS₀.2.2.2.2.1,
            ?_, hS₀.2.2.2.2.2.2.2.2.1, hS₀.2.2.2.2.2.2.2.1, ?_⟩
          · rw [QuotientGroup.mk_inv]; exact Γ'.inv_mem hS₀.1
          · rw [← hS₀.2.2.1]; group
          · rw [trace_inv_sl2]; exact hS₀.2.2.2.1
          · rw [trace_inv_sl2]; exact hS₀.2.2.2.2.2.2.1
          · rw [← hS₀.2.2.1, trace_comm_mul_left]; exact hS₀.2.2.2.2.2.2.2.2.2
        · dsimp only [sumFn]; rw [trace_inv_sl2]; linarith [hsum_eq]
        · rw [trace_inv_sl2]; linarith
        · linarith
  obtain ⟨X₁, Y₁, Z₁, hS₁, hsum₁, hxz₁, hyz₁⟩ := hnorm
  dsimp only [S, Set.mem_ofPred_eq] at hS₁
  set x := (X₁ : Matrix (Fin 2) (Fin 2) ℝ).trace
  set y := (Y₁ : Matrix (Fin 2) (Fin 2) ℝ).trace
  set z := (Z₁ : Matrix (Fin 2) (Fin 2) ℝ).trace
  have hfricke : 4 < x ^ 2 + y ^ 2 + z ^ 2 - x * y * z := by
    have h1 := trace_comm_fricke X₁ Y₁
    have h2 : ((X₁ * Y₁ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ).trace = z := by
      rw [hS₁.2.2.1]
    rw [h2] at h1
    linarith [hS₁.2.2.2.2.2.2.2.2.2]
  have hxy_lt : x * y - z < z := by
    rcases le_total x y with hle | hle
    · exact fricke_descent_ineq hS₁.2.2.2.1 hle hyz₁ hfricke
    · have hfricke' : 4 < y ^ 2 + x ^ 2 + z ^ 2 - y * x * z := by linarith
      simpa [mul_comm] using fricke_descent_ineq hS₁.2.2.2.2.1 hle hxz₁ hfricke'
  let Z' : SL(2, ℝ) := X₁ * Y₁⁻¹
  have hZ'_tr : (Z' : Matrix (Fin 2) (Fin 2) ℝ).trace = x * y - z := by
    have hadd := trace_mul_add_trace_mul_inv X₁ Y₁
    rw [hS₁.2.2.1] at hadd
    linarith
  have hZ'_mem : (Z' : PSL(2, ℝ)) ∈ Γ' := by
    rw [show (Z' : PSL(2, ℝ)) = (X₁ : PSL(2, ℝ)) * (Y₁ : PSL(2, ℝ))⁻¹ by
      simp [Z', QuotientGroup.mk_mul, QuotientGroup.mk_inv]]
    exact Γ'.mul_mem hS₁.1 (Γ'.inv_mem hS₁.2.1)
  have hZ'_ne : (Z' : PSL(2, ℝ)) ≠ 1 := by
    intro h1
    have hker : X₁ * Y₁⁻¹ ∈ Subgroup.center SL(2, ℝ) := (QuotientGroup.eq_one_iff _).mp h1
    rcases Matrix.SpecialLinearGroup.mem_center_iff_eq_one_or_eq_neg_one.mp hker with hq | hq
    · have hXeqY : X₁ = Y₁ := mul_inv_eq_one.mp hq
      have hc1 : X₁ * Y₁ * X₁⁻¹ * Y₁⁻¹ = 1 := by rw [hXeqY]; group
      have htr2 : ((X₁ * Y₁ * X₁⁻¹ * Y₁⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ).trace = 2 := by
        rw [hc1]; simp
      linarith [hS₁.2.2.2.2.2.2.2.2.2]
    · have hXeqY : X₁ = -Y₁ := by
        have := congrArg (· * Y₁) hq
        simpa [mul_assoc] using this
      have hc1 : X₁ * Y₁ * X₁⁻¹ * Y₁⁻¹ = 1 := by
        rw [hXeqY]
        calc (-Y₁) * Y₁ * (-Y₁)⁻¹ * Y₁⁻¹
            = (-(Y₁ * Y₁) * -(Y₁⁻¹)) * Y₁⁻¹ := by rw [neg_mul, inv_neg]
          _ = (Y₁ * Y₁) * Y₁⁻¹ * Y₁⁻¹ := by rw [neg_mul_neg]
          _ = 1 := by group
      have htr2 : ((X₁ * Y₁ * X₁⁻¹ * Y₁⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ).trace = 2 := by
        rw [hc1]; simp
      linarith [hS₁.2.2.2.2.2.2.2.2.2]
  have hZ'_abs : 2 < |(Z' : Matrix (Fin 2) (Fin 2) ℝ).trace| := hΓ'_tr_gt Z' hZ'_mem hZ'_ne
  have hZ'_lt_neg2 : (Z' : Matrix (Fin 2) (Fin 2) ℝ).trace < -2 := by
    by_contra hge
    push Not at hge
    have hZ'_gt2 : 2 < (Z' : Matrix (Fin 2) (Fin 2) ℝ).trace := by
      rcases lt_or_ge (Z' : Matrix (Fin 2) (Fin 2) ℝ).trace 0 with hneg | hnn
      · rw [abs_of_neg hneg] at hZ'_abs; linarith
      · rw [abs_of_nonneg hnn] at hZ'_abs; linarith
    have hS' : (X₁, Y₁⁻¹, Z') ∈ S := by
      refine ⟨hS₁.1, ?_, rfl, hS₁.2.2.2.1, ?_, hZ'_gt2,
        hS₁.2.2.2.2.2.2.1, ?_, ?_, ?_⟩
      · rw [QuotientGroup.mk_inv]; exact Γ'.inv_mem hS₁.2.1
      · rw [trace_inv_sl2]; exact hS₁.2.2.2.2.1
      · rw [trace_inv_sl2]; exact hS₁.2.2.2.2.2.2.2.1
      · linarith [hZ'_tr, hxy_lt, hS₁.2.2.2.2.2.2.2.2.1]
      · rw [trace_comm_inv_right]; exact hS₁.2.2.2.2.2.2.2.2.2
    have hle := hm_le (sumFn (X₁, Y₁⁻¹, Z')) ⟨(X₁, Y₁⁻¹, Z'), hS', rfl⟩
    dsimp only [sumFn] at hle hsum₁
    rw [trace_inv_sl2, hZ'_tr] at hle
    linarith
  have hz_gt_6 : 6 < z := by nlinarith [hS₁.2.2.2.1, hS₁.2.2.2.2.1, hZ'_tr, hZ'_lt_neg2]
  have hcosh_gt : Real.cosh (2 * Real.arsinh 1) < Real.cosh (ℓ / 2) := by
    have hc3 : Real.cosh (2 * Real.arsinh 1) = 3 := by
      rw [Real.cosh_two_mul, Real.cosh_arsinh, Real.sinh_arsinh,
        Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 1 + 1 ^ 2)]
      norm_num
    rw [hc3]
    linarith [hS₁.2.2.2.2.2.2.2.2.1, htrD]
  have harsinh_pos : 0 < Real.arsinh 1 := by simp
  have habs := Real.cosh_lt_cosh.mp hcosh_gt
  rw [abs_of_pos (by positivity), abs_of_pos (half_pos hℓ)] at habs
  linarith

end PaperLib.WeilPetersson
