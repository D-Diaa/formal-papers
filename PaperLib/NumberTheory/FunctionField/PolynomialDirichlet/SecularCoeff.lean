/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RepresentationTheory.ClassicalGroups.UnitaryWeylIntegration
public import TauCeti.RepresentationTheory.ClassicalGroups.ExteriorPower
public import TauCeti.RepresentationTheory.ClassicalGroups.SymmetricPower.Basic

import TauCeti.Analysis.Matrix.UnitaryGroup.Weyl
import TauCeti.RepresentationTheory.ClassicalGroups.UnitaryTrick
import TauCeti.RingTheory.MvPolynomial.Homogeneous
import TauCeti.RingTheory.MvPolynomial.Symmetric.Complete.Elementary

/-!
# Secular Coefficients, Symmetric-Power Traces, and Unitary Conjugacy

This module develops the theory of secular coefficients $\mathrm{Sc}_n(U)$ and symmetric-power
traces $\mathrm{Tr}\,\mathrm{Sym}^n(U)$ for matrices $U \in \mathrm{U}(N)$ in
`Matrix.unitaryGroup (Fin N) ℂ`, together with the formal power-series inverse of the reverse
characteristic polynomial $\det(I_N - s X U)$ in `PowerSeries ℂ` and the characteristic-polynomial
criterion for unitary conjugacy.

## Main declarations

* **Secular coefficients and polynomial expansions**: `PaperLib.Matrix.unitaryGroup.secularCoeff`,
  `PaperLib.Matrix.unitaryGroup.secularCoeff_def`,
  `PaperLib.Matrix.unitaryGroup.secularCoeff_zero`,
  `PaperLib.Matrix.unitaryGroup.secularCoeff_eq_zero_of_gt`,
  `PaperLib.Matrix.unitaryGroup.secularCoeff_one`,
  `PaperLib.Matrix.unitaryGroup.secularCoeff_self`,
  `PaperLib.Matrix.unitaryGroup.det_X_smul_one_add_map_C`,
  `PaperLib.Matrix.unitaryGroup.det_smul_one_add_eq_sum_secularCoeff`,
  `PaperLib.Matrix.unitaryGroup.det_one_sub_X_smul_map_C`,
  `PaperLib.Matrix.unitaryGroup.coeff_det_one_sub_X_smul_map_C`,
  `PaperLib.Matrix.unitaryGroup.det_one_sub_C_mul_X_smul_map_C`,
  `PaperLib.Matrix.unitaryGroup.coeff_det_one_sub_C_mul_X_smul_map_C`.
* **Conjugacy invariance, torus evaluation, and exterior-power characters**:
  `PaperLib.Matrix.unitaryGroup.secularCoeff_conj`,
  `PaperLib.Matrix.unitaryGroup.secularCoeff_eq_of_isConj`,
  `PaperLib.Matrix.unitaryGroup.secularCoeff_unitaryTorusHom`,
  `PaperLib.Matrix.unitaryGroup.secularCoeff_unitaryTorusDiag`,
  `PaperLib.Matrix.unitaryGroup.secularCoeff_eq_char_extPowerRep`,
  `PaperLib.Matrix.unitaryGroup.star_secularCoeff`,
  `PaperLib.Matrix.unitaryGroup.secularCoeff_unitaryTorusHom_const_mul`,
  `PaperLib.Matrix.unitaryGroup.continuous_secularCoeff`,
  `PaperLib.Matrix.unitaryGroup.norm_secularCoeff_le`.
* **Symmetric-power traces and formal power-series inverse**:
  `PaperLib.Matrix.unitaryGroup.symPowerTrace`, `PaperLib.Matrix.unitaryGroup.symPowerTrace_def`,
  `PaperLib.Matrix.unitaryGroup.symPowerTrace_zero`,
  `PaperLib.Matrix.unitaryGroup.symPowerTrace_one`,
  `PaperLib.Matrix.unitaryGroup.symPowerTrace_of_zero_dim`,
  `PaperLib.Matrix.unitaryGroup.symPowerTrace_conj`,
  `PaperLib.Matrix.unitaryGroup.symPowerTrace_eq_of_isConj`,
  `PaperLib.Matrix.unitaryGroup.symPowerTrace_unitaryTorusHom`,
  `PaperLib.Matrix.unitaryGroup.symPowerTrace_unitaryTorusDiag`,
  `PaperLib.Matrix.unitaryGroup.star_symPowerTrace`,
  `PaperLib.Matrix.unitaryGroup.symPowerTrace_unitaryTorusHom_const_mul`,
  `PaperLib.Matrix.unitaryGroup.continuous_symPowerTrace`,
  `PaperLib.Matrix.unitaryGroup.norm_symPowerTrace_le`,
  `PaperLib.Matrix.unitaryGroup.norm_symPowerTrace_le_pow`,
  `PaperLib.Matrix.unitaryGroup.coe_det_one_sub_C_mul_X_smul_mul_mk_symPowerTrace`,
  `PaperLib.Matrix.unitaryGroup.coe_det_one_sub_X_smul_mul_mk_symPowerTrace`.
* **Unitary conjugacy criteria**: `PaperLib.Matrix.unitaryGroup.isConj_iff_forall_secularCoeff_eq`,
  `PaperLib.Matrix.unitaryGroup.isConj_iff_det_X_smul_one_add_eq`,
  `PaperLib.Matrix.unitaryGroup.isConj_iff_det_one_sub_X_smul_eq`,
  `PaperLib.Matrix.unitaryGroup.isConj_iff_det_one_sub_C_mul_X_smul_eq`.
-/

public section

open Finset
open scoped Polynomial

namespace PaperLib.Matrix.unitaryGroup

/-! ### Private algebraic and analytic helpers -/

private theorem det_smul_one_add_smul_map_C_conj {N : ℕ} (p q : ℂ[X])
    (g U : Matrix.unitaryGroup (Fin N) ℂ) :
    Matrix.det (p • (1 : Matrix (Fin N) (Fin N) ℂ[X]) +
      q • ((g * U * g⁻¹ : Matrix.unitaryGroup (Fin N) ℂ) :
        Matrix (Fin N) (Fin N) ℂ).map Polynomial.C) =
    Matrix.det (p • (1 : Matrix (Fin N) (Fin N) ℂ[X]) +
      q • (U : Matrix (Fin N) (Fin N) ℂ).map Polynomial.C) := by
  let φ : Matrix (Fin N) (Fin N) ℂ →+* Matrix (Fin N) (Fin N) ℂ[X] := Polynomial.C.mapMatrix
  have hmul : (g : Matrix (Fin N) (Fin N) ℂ) *
      ((g⁻¹ : Matrix.unitaryGroup (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ) = 1 :=
    congrArg Subtype.val (mul_inv_cancel g)
  have hGG' : φ (g : Matrix (Fin N) (Fin N) ℂ) *
      φ ((g⁻¹ : Matrix.unitaryGroup (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ) = 1 := by
    rw [← map_mul, hmul, map_one]
  have hmat :
      p • (1 : Matrix (Fin N) (Fin N) ℂ[X]) +
        q • ((g * U * g⁻¹ : Matrix.unitaryGroup (Fin N) ℂ) :
          Matrix (Fin N) (Fin N) ℂ).map Polynomial.C =
      φ (g : Matrix (Fin N) (Fin N) ℂ) *
        (p • (1 : Matrix (Fin N) (Fin N) ℂ[X]) +
          q • (U : Matrix (Fin N) (Fin N) ℂ).map Polynomial.C) *
        φ ((g⁻¹ : Matrix.unitaryGroup (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ) := by
    change p • 1 + q • φ ↑(g * U * g⁻¹) = φ ↑g * (p • 1 + q • φ ↑U) * φ ↑g⁻¹
    rw [Submonoid.coe_mul, Submonoid.coe_mul, map_mul, map_mul, mul_add, add_mul,
      mul_smul_comm, smul_mul_assoc, Matrix.mul_one, hGG', mul_smul_comm, smul_mul_assoc]
  rw [hmat, Matrix.det_mul, Matrix.det_mul, mul_right_comm, ← Matrix.det_mul, hGG',
    Matrix.det_one, one_mul]

private theorem det_X_smul_one_add_map_C_conj {N : ℕ} (g U : Matrix.unitaryGroup (Fin N) ℂ) :
    Matrix.det ((Polynomial.X : ℂ[X]) • (1 : Matrix (Fin N) (Fin N) ℂ[X]) +
      ((g * U * g⁻¹ : Matrix.unitaryGroup (Fin N) ℂ) :
        Matrix (Fin N) (Fin N) ℂ).map Polynomial.C) =
    Matrix.det ((Polynomial.X : ℂ[X]) • (1 : Matrix (Fin N) (Fin N) ℂ[X]) +
      (U : Matrix (Fin N) (Fin N) ℂ).map Polynomial.C) := by
  simpa only [one_smul] using det_smul_one_add_smul_map_C_conj (Polynomial.X : ℂ[X]) 1 g U

private theorem det_one_sub_smul_map_C_conj {N : ℕ} (q : ℂ[X])
    (g U : Matrix.unitaryGroup (Fin N) ℂ) :
    Matrix.det ((1 : Matrix (Fin N) (Fin N) ℂ[X]) -
      q • ((g * U * g⁻¹ : Matrix.unitaryGroup (Fin N) ℂ) :
        Matrix (Fin N) (Fin N) ℂ).map Polynomial.C) =
    Matrix.det ((1 : Matrix (Fin N) (Fin N) ℂ[X]) -
      q • (U : Matrix (Fin N) (Fin N) ℂ).map Polynomial.C) := by
  simpa only [one_smul, neg_smul, ← sub_eq_add_neg] using
    det_smul_one_add_smul_map_C_conj 1 (-q) g U

private theorem det_X_smul_one_add_unitaryTorusHom {N : ℕ} (z : Fin N → Circle) :
    Matrix.det ((Polynomial.X : ℂ[X]) • (1 : Matrix (Fin N) (Fin N) ℂ[X]) +
      (TauCeti.unitaryTorusHom (Fin N) z : Matrix (Fin N) (Fin N) ℂ).map Polynomial.C) =
    ∏ i : Fin N, (Polynomial.X + Polynomial.C (z i : ℂ)) := by
  have hdiag : (Polynomial.X : ℂ[X]) • (1 : Matrix (Fin N) (Fin N) ℂ[X]) +
      (TauCeti.unitaryTorusHom (Fin N) z : Matrix (Fin N) (Fin N) ℂ).map Polynomial.C =
      Matrix.diagonal (fun i : Fin N ↦ Polynomial.X + Polynomial.C (z i : ℂ)) := by
    ext i j; by_cases hij : i = j <;> simp [hij]
  rw [hdiag, Matrix.det_diagonal]

private theorem det_one_sub_C_mul_X_smul_unitaryTorusHom {N : ℕ} (z : Fin N → Circle) (s : ℂ) :
    Matrix.det ((1 : Matrix (Fin N) (Fin N) ℂ[X]) - (Polynomial.C s * Polynomial.X) •
      (TauCeti.unitaryTorusHom (Fin N) z : Matrix (Fin N) (Fin N) ℂ).map Polynomial.C) =
    ∏ i : Fin N, (1 - Polynomial.C (s * (z i : ℂ)) * Polynomial.X) := by
  have hdiag : (1 : Matrix (Fin N) (Fin N) ℂ[X]) - (Polynomial.C s * Polynomial.X) •
      (TauCeti.unitaryTorusHom (Fin N) z : Matrix (Fin N) (Fin N) ℂ).map Polynomial.C =
      Matrix.diagonal (fun i : Fin N ↦ 1 - Polynomial.C (s * (z i : ℂ)) * Polynomial.X) := by
    ext i j; by_cases hij : i = j
    · subst hij; simp only [TauCeti.coe_unitaryTorusHom, Matrix.sub_apply, Matrix.one_apply_eq,
        Matrix.smul_apply, Matrix.map_apply, Matrix.diagonal_apply_eq, smul_eq_mul, map_mul,
        mul_right_comm]
    · simp [hij]
  rw [hdiag, Matrix.det_diagonal]

private theorem unitaryTorusHom_const_comm {N : ℕ} (ζ : Circle)
    (g : Matrix.unitaryGroup (Fin N) ℂ) :
    TauCeti.unitaryTorusHom (Fin N) (fun _ ↦ ζ) * g =
      g * TauCeti.unitaryTorusHom (Fin N) (fun _ ↦ ζ) := by
  apply Subtype.ext
  rw [Submonoid.coe_mul, Submonoid.coe_mul, TauCeti.coe_unitaryTorusHom_const]
  simp only [smul_mul_assoc, Matrix.one_mul, mul_smul_comm, Matrix.mul_one]

private theorem isConj_inv_unitaryTorusHom {N : ℕ} {U : Matrix.unitaryGroup (Fin N) ℂ}
    {z : Fin N → Circle} (h : IsConj U (TauCeti.unitaryTorusHom (Fin N) z)) :
    IsConj U⁻¹ (TauCeti.unitaryTorusHom (Fin N) z⁻¹) := by
  obtain ⟨g, hg⟩ := isConj_iff.mp h
  exact isConj_iff.mpr ⟨g, by rw [show g * U⁻¹ * g⁻¹ = (g * U * g⁻¹)⁻¹ by group, hg, ← map_inv]⟩

private theorem isConj_const_mul_unitaryTorusHom {N : ℕ} (ζ : Circle)
    {U : Matrix.unitaryGroup (Fin N) ℂ} {z : Fin N → Circle}
    (h : IsConj U (TauCeti.unitaryTorusHom (Fin N) z)) :
    IsConj (TauCeti.unitaryTorusHom (Fin N) (fun _ ↦ ζ) * U)
      (TauCeti.unitaryTorusHom (Fin N) (fun i ↦ ζ * z i)) := by
  obtain ⟨g, hg⟩ := isConj_iff.mp h
  refine isConj_iff.mpr ⟨g, ?_⟩
  calc g * (TauCeti.unitaryTorusHom (Fin N) (fun _ ↦ ζ) * U) * g⁻¹
      = (g * TauCeti.unitaryTorusHom (Fin N) (fun _ ↦ ζ)) * U * g⁻¹ := by group
    _ = (TauCeti.unitaryTorusHom (Fin N) (fun _ ↦ ζ) * g) * U * g⁻¹ := by
        rw [unitaryTorusHom_const_comm]
    _ = TauCeti.unitaryTorusHom (Fin N) (fun _ ↦ ζ) * (g * U * g⁻¹) := by group
    _ = TauCeti.unitaryTorusHom (Fin N) (fun i ↦ ζ * z i) := by rw [hg, ← map_mul]; rfl

private theorem continuous_character_toUnits_of_isRationalRep {N : ℕ} {W : Type*}
    [AddCommGroup W] [Module ℂ W] {ρ : Representation ℂ (Matrix.GeneralLinearGroup (Fin N) ℂ) W}
    (hρ : TauCeti.IsRationalRep ρ) :
    Continuous (fun U : Matrix.unitaryGroup (Fin N) ℂ ↦ ρ.character (Unitary.toUnits U)) := by
  have : Module.Finite ℂ W := hρ.finite
  let b := Module.finBasis ℂ W
  have heq : (fun U : Matrix.unitaryGroup (Fin N) ℂ ↦ ρ.character (Unitary.toUnits U)) =
      fun U ↦ ∑ i, b.coord i (ρ (Unitary.toUnits U) (b i)) := by
    funext U
    rw [Representation.character, LinearMap.trace_eq_matrix_trace ℂ b, Matrix.trace]
    simp only [Matrix.diag_apply, LinearMap.toMatrix_apply, Module.Basis.coord_apply]
  rw [heq]
  have hcont : ∀ i, Continuous (fun U : Matrix.unitaryGroup (Fin N) ℂ ↦
      b.coord i (ρ (Unitary.toUnits U) (b i))) :=
    fun i ↦ hρ.continuous_dual_apply_toUnits (b.coord i) (b i)
  fun_prop

/-! ### Secular coefficients and characteristic polynomial expansions -/

/-- The `n`-th secular coefficient $\mathrm{Sc}_n(U)$ of $U \in \mathrm{U}(N)$, defined as the
coefficient of $X^{N - n}$ in $\det(X I_N + U)$ for $n \le N$ and $0$ for $n > N$. -/
noncomputable def secularCoeff {N : ℕ} (U : Matrix.unitaryGroup (Fin N) ℂ) (n : ℕ) : ℂ :=
  if n ≤ N then
    (Matrix.det ((Polynomial.X : ℂ[X]) • (1 : Matrix (Fin N) (Fin N) ℂ[X]) +
      (U : Matrix (Fin N) (Fin N) ℂ).map Polynomial.C)).coeff (N - n)
  else 0

theorem secularCoeff_def {N : ℕ} (U : Matrix.unitaryGroup (Fin N) ℂ) (n : ℕ) :
    secularCoeff U n = if n ≤ N then
      (Matrix.det ((Polynomial.X : ℂ[X]) • (1 : Matrix (Fin N) (Fin N) ℂ[X]) +
        (U : Matrix (Fin N) (Fin N) ℂ).map Polynomial.C)).coeff (N - n) else 0 := by rfl

/-- Secular coefficients vanish in degree strictly exceeding the matrix size `N`. -/
theorem secularCoeff_eq_zero_of_gt {N : ℕ} (U : Matrix.unitaryGroup (Fin N) ℂ) {n : ℕ}
    (h : N < n) : secularCoeff U n = 0 := by
  rw [secularCoeff_def, ite_eq_right (not_le.mpr h)]

/-- Conjugacy invariance of secular coefficients on `U(N)`. -/
theorem secularCoeff_conj {N : ℕ} (g U : Matrix.unitaryGroup (Fin N) ℂ) (n : ℕ) :
    secularCoeff (g * U * g⁻¹) n = secularCoeff U n := by
  simp only [secularCoeff_def, det_X_smul_one_add_map_C_conj]

/-- Unitary matrices in the same `U(N)`-conjugacy class have identical secular coefficients. -/
theorem secularCoeff_eq_of_isConj {N : ℕ} {U₁ U₂ : Matrix.unitaryGroup (Fin N) ℂ}
    (h : IsConj U₁ U₂) (n : ℕ) : secularCoeff U₁ n = secularCoeff U₂ n := by
  obtain ⟨g, rfl⟩ := isConj_iff.mp h
  exact (secularCoeff_conj g U₁ n).symm

/-- On the diagonal maximal torus of `U(N)`, the `n`-th secular coefficient evaluates the `n`-th
elementary symmetric polynomial in the diagonal entries. -/
@[simp, grind =]
theorem secularCoeff_unitaryTorusHom {N : ℕ} (z : Fin N → Circle) (n : ℕ) :
    secularCoeff (TauCeti.unitaryTorusHom (Fin N) z) n =
      MvPolynomial.eval (fun i ↦ (z i : ℂ)) (MvPolynomial.esymm (Fin N) ℂ n) := by
  by_cases hn : n ≤ N
  · rw [secularCoeff_def, ite_eq_left hn, det_X_smul_one_add_unitaryTorusHom]
    have hcomm : (∏ i : Fin N, (Polynomial.X + Polynomial.C (z i : ℂ))) =
        ∏ i ∈ (Finset.univ : Finset (Fin N)), (Polynomial.C (z i : ℂ) + Polynomial.X) :=
      Finset.prod_congr rfl fun i _ ↦ add_comm _ _
    rw [hcomm, Finset.prod_add, Polynomial.finsetSum_coeff]
    have hterm : ∀ t ∈ (Finset.univ : Finset (Fin N)).powerset,
        ((∏ i ∈ t, Polynomial.C (z i : ℂ)) *
          ∏ i ∈ (Finset.univ : Finset (Fin N)) \ t, (Polynomial.X : ℂ[X])).coeff (N - n) =
        if t.card = n then ∏ i ∈ t, (z i : ℂ) else 0 := by
      intro t _
      have htcard : ((Finset.univ : Finset (Fin N)) \ t).card = N - t.card := by
        rw [← Finset.compl_eq_univ_sdiff, Finset.card_compl, Fintype.card_fin]
      have htle : t.card ≤ N := by simpa only [Fintype.card_fin] using t.card_le_univ
      rw [← map_prod, Finset.prod_const, htcard, Polynomial.coeff_C_mul_X_pow]
      by_cases hcard : t.card = n
      · subst hcard; simp
      · have hne : N - n ≠ N - t.card := by omega
        simp [hcard, hne]
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter, ← Finset.powersetCard_eq_filter]
    simp [MvPolynomial.esymm]
  · have hgt : N < n := not_le.mp hn
    rw [secularCoeff_eq_zero_of_gt _ hgt, MvPolynomial.esymm,
      Finset.powersetCard_eq_empty.mpr (by simpa only [Finset.card_fin] using hgt),
      Finset.sum_empty, map_zero]

/-- On `TauCeti.unitaryTorusDiag N θ`, the `n`-th secular coefficient is the `n`-th elementary
symmetric polynomial in $(e^{i\theta_0}, \dots, e^{i\theta_{N-1}})$. -/
theorem secularCoeff_unitaryTorusDiag (N : ℕ) (θ : Fin N → ℝ) (n : ℕ) :
    secularCoeff (TauCeti.unitaryTorusDiag N θ) n =
      MvPolynomial.eval (fun i ↦ Complex.exp (Complex.I * (θ i : ℂ)))
        (MvPolynomial.esymm (Fin N) ℂ n) := by
  rw [TauCeti.unitaryTorusDiag_def, secularCoeff_unitaryTorusHom]
  rw [show (fun i : Fin N ↦ (Circle.exp (θ i) : ℂ)) =
    fun i ↦ Complex.exp (Complex.I * (θ i : ℂ)) from
      funext fun i ↦ by rw [Circle.coe_exp, mul_comm]]

/-- **Exterior-power character formula**: for every $U \in \mathrm{U}(N)$ and $n \in \mathbb{N}$,
the secular coefficient $\mathrm{Sc}_n(U)$ equals the character $\mathrm{Tr}\,\Lambda^n(U)$ of the
$n$-th exterior power representation `TauCeti.extPowerRep ℂ N n`. -/
theorem secularCoeff_eq_char_extPowerRep {N : ℕ} (U : Matrix.unitaryGroup (Fin N) ℂ) (n : ℕ) :
    secularCoeff U n = (TauCeti.extPowerRep ℂ N n).character (Unitary.toUnits U) := by
  obtain ⟨z, hz⟩ := TauCeti.exists_isConj_unitaryTorusHom U
  obtain ⟨g, hg⟩ := isConj_iff.mp hz
  rw [secularCoeff_eq_of_isConj hz, secularCoeff_unitaryTorusHom,
    ← (TauCeti.extPowerRep ℂ N n).char_conj (Unitary.toUnits U) (Unitary.toUnits g),
    ← map_inv, ← map_mul, ← map_mul, hg, TauCeti.toUnits_unitaryTorusHom,
    TauCeti.char_extPowerRep_diagonal]
  rfl

/-- The zeroth secular coefficient of any unitary matrix is `1`. -/
@[simp, grind =]
theorem secularCoeff_zero {N : ℕ} (U : Matrix.unitaryGroup (Fin N) ℂ) :
    secularCoeff U 0 = 1 := by
  obtain ⟨z, hz⟩ := TauCeti.exists_isConj_unitaryTorusHom U
  rw [secularCoeff_eq_of_isConj hz, secularCoeff_unitaryTorusHom, MvPolynomial.esymm_zero, map_one]

/-- The first secular coefficient of $U \in \mathrm{U}(N)$ equals $\mathrm{Tr}(U)$ for all `N`. -/
theorem secularCoeff_one {N : ℕ} (U : Matrix.unitaryGroup (Fin N) ℂ) :
    secularCoeff U 1 = Matrix.trace (U : Matrix (Fin N) (Fin N) ℂ) := by
  rw [secularCoeff_eq_char_extPowerRep,
    Representation.char_iso (TauCeti.stdRep ℂ N).exteriorPowerOneEquiv, TauCeti.char_stdRep,
    Unitary.val_toUnits_apply]

/-- The top secular coefficient $\mathrm{Sc}_N(U)$ of $U \in \mathrm{U}(N)$ equals $\det(U)$. -/
theorem secularCoeff_self {N : ℕ} (U : Matrix.unitaryGroup (Fin N) ℂ) :
    secularCoeff U N = Matrix.det (U : Matrix (Fin N) (Fin N) ℂ) := by
  rw [secularCoeff_eq_char_extPowerRep, TauCeti.char_extPowerRep_self, Unitary.val_toUnits_apply]

/-- Expansion of $\det(X I_N + U) \in \mathbb{C}[X]$ in secular coefficients:
$\det(X I_N + U) = \sum_{n=0}^N \mathrm{Sc}_n(U)\,X^{N - n}$. -/
theorem det_X_smul_one_add_map_C {N : ℕ} (U : Matrix.unitaryGroup (Fin N) ℂ) :
    Matrix.det ((Polynomial.X : ℂ[X]) • (1 : Matrix (Fin N) (Fin N) ℂ[X]) +
      (U : Matrix (Fin N) (Fin N) ℂ).map Polynomial.C) =
    ∑ n ∈ Finset.range (N + 1), Polynomial.C (secularCoeff U n) * Polynomial.X ^ (N - n) := by
  set P : ℂ[X] := Matrix.det ((Polynomial.X : ℂ[X]) • (1 : Matrix (Fin N) (Fin N) ℂ[X]) +
    (U : Matrix (Fin N) (Fin N) ℂ).map Polynomial.C)
  have hdeg : P.natDegree ≤ N := by
    obtain ⟨z, hz⟩ := TauCeti.exists_isConj_unitaryTorusHom U
    obtain ⟨g, hg⟩ := isConj_iff.mp hz
    have hP : P = ∏ i : Fin N, (Polynomial.X + Polynomial.C (z i : ℂ)) := by
      dsimp only [P]
      rw [← det_X_smul_one_add_map_C_conj g U, hg, det_X_smul_one_add_unitaryTorusHom]
    rw [hP]
    refine (Polynomial.natDegree_prod_le _ _).trans ?_
    simpa only [Finset.sum_const, Finset.card_fin, smul_eq_mul, mul_one] using
      Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦
        (Polynomial.natDegree_X_add_C (z i : ℂ)).le
  ext k
  rw [Polynomial.finsetSum_coeff]
  by_cases hk : k ≤ N
  · have hmem : N - k ∈ Finset.range (N + 1) := Finset.mem_range.mpr (by omega)
    rw [Finset.sum_eq_single (N - k)]
    · have hsub : N - (N - k) = k := by omega
      have hle : N - k ≤ N := by omega
      rw [hsub, Polynomial.coeff_C_mul_X_pow, ite_eq_left rfl, secularCoeff_def, ite_eq_left hle,
        hsub]
    · intro m hm hne
      have hmle : m ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
      have hkne : k ≠ N - m := by omega
      rw [Polynomial.coeff_C_mul_X_pow, ite_eq_right hkne]
    · intro hnot; exact absurd hmem hnot
  · have hgt : N < k := not_le.mp hk
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hdeg.trans_lt hgt), eq_comm]
    refine Finset.sum_eq_zero fun m _ ↦ ?_
    have hkne : k ≠ N - m := by omega
    rw [Polynomial.coeff_C_mul_X_pow, ite_eq_right hkne]

/-- Pointwise expansion $\det(z I_N + U) = \sum_{n=0}^N z^{N - n} \mathrm{Sc}_n(U)$ for every
$z \in \mathbb{C}$ and $U \in \mathrm{U}(N)$. -/
theorem det_smul_one_add_eq_sum_secularCoeff {N : ℕ} (U : Matrix.unitaryGroup (Fin N) ℂ)
    (z : ℂ) :
    Matrix.det (z • (1 : Matrix (Fin N) (Fin N) ℂ) + (U : Matrix (Fin N) (Fin N) ℂ)) =
    ∑ n ∈ Finset.range (N + 1), z ^ (N - n) * secularCoeff U n := by
  have heval := congrArg (Polynomial.evalRingHom z) (det_X_smul_one_add_map_C U)
  have hmat :
      (Polynomial.evalRingHom z).mapMatrix
        ((Polynomial.X : ℂ[X]) • (1 : Matrix (Fin N) (Fin N) ℂ[X]) +
          (U : Matrix (Fin N) (Fin N) ℂ).map Polynomial.C) =
      z • (1 : Matrix (Fin N) (Fin N) ℂ) + (U : Matrix (Fin N) (Fin N) ℂ) := by
    ext i j; by_cases hij : i = j <;> simp [hij]
  rw [RingHom.map_det, hmat] at heval
  rw [heval, map_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X, mul_comm]

/-- For every $U \in \mathrm{U}(N)$, $s \in \mathbb{C}$, and $n \in \mathbb{N}$ (including
$n > N$), the $n$-th coefficient of $\det(I_N - s X U)$ is $(-1)^n s^n \mathrm{Sc}_n(U)$. -/
theorem coeff_det_one_sub_C_mul_X_smul_map_C {N : ℕ} (U : Matrix.unitaryGroup (Fin N) ℂ)
    (s : ℂ) (n : ℕ) :
    (Matrix.det ((1 : Matrix (Fin N) (Fin N) ℂ[X]) -
      (Polynomial.C s * Polynomial.X) •
        (U : Matrix (Fin N) (Fin N) ℂ).map Polynomial.C)).coeff n =
    (-1 : ℂ) ^ n * s ^ n * secularCoeff U n := by
  obtain ⟨z, hz⟩ := TauCeti.exists_isConj_unitaryTorusHom U
  obtain ⟨g, hg⟩ := isConj_iff.mp hz
  rw [← det_one_sub_smul_map_C_conj (Polynomial.C s * Polynomial.X) g U, hg,
    det_one_sub_C_mul_X_smul_unitaryTorusHom, secularCoeff_eq_of_isConj hz,
    secularCoeff_unitaryTorusHom]
  have hprod :
      (∏ i : Fin N, (1 - Polynomial.C (s * (z i : ℂ)) * Polynomial.X)) =
      ∏ i ∈ (Finset.univ : Finset (Fin N)),
        (1 + Polynomial.C (-(s * (z i : ℂ))) * Polynomial.X) := by
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [map_neg, neg_mul, sub_eq_add_neg]
  rw [hprod, Finset.prod_one_add, Polynomial.finsetSum_coeff]
  have hterm : ∀ t ∈ (Finset.univ : Finset (Fin N)).powerset,
      (∏ i ∈ t, (Polynomial.C (-(s * (z i : ℂ))) * Polynomial.X)).coeff n =
      if t.card = n then (-1 : ℂ) ^ n * s ^ n * ∏ i ∈ t, (z i : ℂ) else 0 := by
    intro t _
    have hpt : (∏ i ∈ t, (Polynomial.C (-(s * (z i : ℂ))) * Polynomial.X)) =
        Polynomial.C ((-1 : ℂ) ^ t.card * s ^ t.card * ∏ i ∈ t, (z i : ℂ)) *
          Polynomial.X ^ t.card := by
      rw [Finset.prod_mul_distrib, ← map_prod, Finset.prod_const]
      congr 2
      have hneg : ∀ i : Fin N, -(s * (z i : ℂ)) = (-1 : ℂ) * (s * (z i : ℂ)) := fun _ ↦ by ring
      simp_rw [hneg, Finset.prod_mul_distrib, Finset.prod_const, mul_assoc]
    rw [hpt, Polynomial.coeff_C_mul_X_pow]
    by_cases hcard : t.card = n
    · subst hcard; simp
    · have hne : n ≠ t.card := fun h ↦ hcard h.symm
      simp [hcard, hne]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter, ← Finset.powersetCard_eq_filter,
    ← Finset.mul_sum]
  simp [MvPolynomial.esymm]

/-- Scaled reverse characteristic polynomial expansion in $\mathbb{C}[X]$:
$\det(I_N - s X U) = \sum_{n=0}^N (-1)^n s^n \mathrm{Sc}_n(U)\,X^n$. -/
theorem det_one_sub_C_mul_X_smul_map_C {N : ℕ} (U : Matrix.unitaryGroup (Fin N) ℂ) (s : ℂ) :
    Matrix.det ((1 : Matrix (Fin N) (Fin N) ℂ[X]) -
      (Polynomial.C s * Polynomial.X) • (U : Matrix (Fin N) (Fin N) ℂ).map Polynomial.C) =
    ∑ n ∈ Finset.range (N + 1),
      Polynomial.C ((-1 : ℂ) ^ n * s ^ n * secularCoeff U n) * Polynomial.X ^ n := by
  ext k
  rw [coeff_det_one_sub_C_mul_X_smul_map_C, Polynomial.finsetSum_coeff]
  by_cases hk : k ≤ N
  · have hmem : k ∈ Finset.range (N + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hk)
    rw [Finset.sum_eq_single k]
    · rw [Polynomial.coeff_C_mul_X_pow, ite_eq_left rfl]
    · intro m _ hne
      rw [Polynomial.coeff_C_mul_X_pow, ite_eq_right hne.symm]
    · intro hnot; exact absurd hmem hnot
  · rw [secularCoeff_eq_zero_of_gt U (not_le.mp hk), mul_zero, eq_comm]
    refine Finset.sum_eq_zero fun m hm ↦ ?_
    have hkne : k ≠ m := by
      have := Finset.mem_range.mp hm
      omega
    rw [Polynomial.coeff_C_mul_X_pow, ite_eq_right hkne]

/-- For every $U \in \mathrm{U}(N)$ and $n \in \mathbb{N}$, the $n$-th coefficient of the reverse
characteristic polynomial $\det(I_N - X U)$ is $(-1)^n \mathrm{Sc}_n(U)$. -/
theorem coeff_det_one_sub_X_smul_map_C {N : ℕ} (U : Matrix.unitaryGroup (Fin N) ℂ) (n : ℕ) :
    (Matrix.det ((1 : Matrix (Fin N) (Fin N) ℂ[X]) -
      (Polynomial.X : ℂ[X]) • (U : Matrix (Fin N) (Fin N) ℂ).map Polynomial.C)).coeff n =
    (-1 : ℂ) ^ n * secularCoeff U n := by
  simpa only [map_one, one_mul, one_pow, mul_one] using
    coeff_det_one_sub_C_mul_X_smul_map_C U 1 n

/-- Reverse characteristic polynomial expansion in $\mathbb{C}[X]$:
$\det(I_N - X U) = \sum_{n=0}^N (-1)^n \mathrm{Sc}_n(U)\,X^n$. -/
theorem det_one_sub_X_smul_map_C {N : ℕ} (U : Matrix.unitaryGroup (Fin N) ℂ) :
    Matrix.det ((1 : Matrix (Fin N) (Fin N) ℂ[X]) -
      (Polynomial.X : ℂ[X]) • (U : Matrix (Fin N) (Fin N) ℂ).map Polynomial.C) =
    ∑ n ∈ Finset.range (N + 1),
      Polynomial.C ((-1 : ℂ) ^ n * secularCoeff U n) * Polynomial.X ^ n := by
  simpa only [map_one, one_mul, one_pow, mul_one] using det_one_sub_C_mul_X_smul_map_C U 1

/-- Complex conjugation sends $\mathrm{Sc}_n(U)$ to $\mathrm{Sc}_n(U^{-1})$. -/
theorem star_secularCoeff {N : ℕ} (U : Matrix.unitaryGroup (Fin N) ℂ) (n : ℕ) :
    starRingEnd ℂ (secularCoeff U n) = secularCoeff U⁻¹ n := by
  obtain ⟨z, hz⟩ := TauCeti.exists_isConj_unitaryTorusHom U
  rw [secularCoeff_eq_of_isConj hz, secularCoeff_eq_of_isConj (isConj_inv_unitaryTorusHom hz),
    secularCoeff_unitaryTorusHom, secularCoeff_unitaryTorusHom]
  simp only [MvPolynomial.esymm, map_sum, map_prod, MvPolynomial.eval_X, Pi.inv_apply]
  refine Finset.sum_congr rfl fun t _ ↦ Finset.prod_congr rfl fun i _ ↦ ?_
  rw [← Circle.coe_inv_eq_conj, Circle.coe_inv]

/-- Scalar twist homogeneity of secular coefficients: multiplying $U \in \mathrm{U}(N)$ by the
central scalar matrix $\zeta I_N$ (`ζ : Circle`) scales $\mathrm{Sc}_n(U)$ by $\zeta^n$. -/
theorem secularCoeff_unitaryTorusHom_const_mul {N : ℕ} (ζ : Circle)
    (U : Matrix.unitaryGroup (Fin N) ℂ) (n : ℕ) :
    secularCoeff (TauCeti.unitaryTorusHom (Fin N) (fun _ ↦ ζ) * U) n =
      (ζ : ℂ) ^ n * secularCoeff U n := by
  obtain ⟨z, hz⟩ := TauCeti.exists_isConj_unitaryTorusHom U
  rw [secularCoeff_eq_of_isConj (isConj_const_mul_unitaryTorusHom ζ hz),
    secularCoeff_eq_of_isConj hz, secularCoeff_unitaryTorusHom, secularCoeff_unitaryTorusHom]
  simpa only [Circle.coe_mul, MvPolynomial.eval, MvPolynomial.coe_eval₂Hom] using
    (MvPolynomial.isHomogeneous_esymm (σ := Fin N) (R := ℂ) n).eval₂_const_mul
      (RingHom.id ℂ) (fun i ↦ (z i : ℂ)) (ζ : ℂ)

/-- Continuity of the `n`-th secular coefficient on `Matrix.unitaryGroup (Fin N) ℂ`. -/
@[fun_prop]
theorem continuous_secularCoeff (N n : ℕ) :
    Continuous (fun U : Matrix.unitaryGroup (Fin N) ℂ ↦ secularCoeff U n) := by
  have heq : (fun U : Matrix.unitaryGroup (Fin N) ℂ ↦ secularCoeff U n) =
      fun U ↦ (TauCeti.extPowerRep ℂ N n).character (Unitary.toUnits U) :=
    funext fun U ↦ secularCoeff_eq_char_extPowerRep U n
  rw [heq]
  exact continuous_character_toUnits_of_isRationalRep
    (TauCeti.isPolynomialRep_extPowerRep N n).isRationalRep

/-- Sharp binomial bound $|\mathrm{Sc}_n(U)| \le \binom{N}{n}$ for every $U \in \mathrm{U}(N)$
and $n \in \mathbb{N}$. -/
theorem norm_secularCoeff_le {N : ℕ} (U : Matrix.unitaryGroup (Fin N) ℂ) (n : ℕ) :
    ‖secularCoeff U n‖ ≤ (N.choose n : ℝ) := by
  obtain ⟨z, hz⟩ := TauCeti.exists_isConj_unitaryTorusHom U
  rw [secularCoeff_eq_of_isConj hz, secularCoeff_unitaryTorusHom]
  simp only [MvPolynomial.esymm, map_sum, map_prod, MvPolynomial.eval_X]
  refine (norm_sum_le _ _).trans ?_
  have h1 : ∀ t ∈ Finset.powersetCard n (Finset.univ : Finset (Fin N)),
      ‖∏ i ∈ t, (z i : ℂ)‖ = (1 : ℝ) := fun t _ ↦ by
    rw [norm_prod]
    exact Finset.prod_eq_one fun i _ ↦ Circle.norm_coe (z i)
  rw [Finset.sum_congr rfl h1, Finset.sum_const, Finset.card_powersetCard, Finset.card_fin,
    nsmul_eq_mul, mul_one]

/-! ### Symmetric-power traces and formal power-series inverse -/

/-- The `n`-th symmetric-power trace $\mathrm{Tr}\,\mathrm{Sym}^n(U)$ of $U \in \mathrm{U}(N)$,
defined as the character of `TauCeti.symPowerRep ℂ N n` on `U`. -/
noncomputable def symPowerTrace {N : ℕ} (U : Matrix.unitaryGroup (Fin N) ℂ) (n : ℕ) : ℂ :=
  (TauCeti.symPowerRep ℂ N n).character (Unitary.toUnits U)

theorem symPowerTrace_def {N : ℕ} (U : Matrix.unitaryGroup (Fin N) ℂ) (n : ℕ) :
    symPowerTrace U n = (TauCeti.symPowerRep ℂ N n).character (Unitary.toUnits U) := by rfl

/-- Conjugacy invariance of symmetric-power traces on `U(N)`. -/
theorem symPowerTrace_conj {N : ℕ} (g U : Matrix.unitaryGroup (Fin N) ℂ) (n : ℕ) :
    symPowerTrace (g * U * g⁻¹) n = symPowerTrace U n := by
  rw [symPowerTrace_def, symPowerTrace_def, map_mul, map_mul, map_inv,
    (TauCeti.symPowerRep ℂ N n).char_conj]

/-- Unitary matrices in the same `U(N)`-conjugacy class have identical symmetric-power traces. -/
theorem symPowerTrace_eq_of_isConj {N : ℕ} {U₁ U₂ : Matrix.unitaryGroup (Fin N) ℂ}
    (h : IsConj U₁ U₂) (n : ℕ) : symPowerTrace U₁ n = symPowerTrace U₂ n := by
  obtain ⟨g, rfl⟩ := isConj_iff.mp h; exact (symPowerTrace_conj g U₁ n).symm

/-- On the diagonal maximal torus of `U(N)`, the `n`-th symmetric-power trace evaluates the `n`-th
complete homogeneous symmetric polynomial in the diagonal entries. -/
@[simp, grind =]
theorem symPowerTrace_unitaryTorusHom {N : ℕ} (z : Fin N → Circle) (n : ℕ) :
    symPowerTrace (TauCeti.unitaryTorusHom (Fin N) z) n =
      MvPolynomial.eval (fun i ↦ (z i : ℂ)) (MvPolynomial.hsymm (Fin N) ℂ n) := by
  rw [symPowerTrace_def, TauCeti.toUnits_unitaryTorusHom, TauCeti.char_symPowerRep_diagonal]; rfl

/-- On `TauCeti.unitaryTorusDiag N θ`, the `n`-th symmetric-power trace is the `n`-th complete
homogeneous symmetric polynomial in $(e^{i\theta_0}, \dots, e^{i\theta_{N-1}})$. -/
theorem symPowerTrace_unitaryTorusDiag (N : ℕ) (θ : Fin N → ℝ) (n : ℕ) :
    symPowerTrace (TauCeti.unitaryTorusDiag N θ) n =
      MvPolynomial.eval (fun i ↦ Complex.exp (Complex.I * (θ i : ℂ)))
        (MvPolynomial.hsymm (Fin N) ℂ n) := by
  rw [TauCeti.unitaryTorusDiag_def, symPowerTrace_unitaryTorusHom]
  rw [show (fun i : Fin N ↦ (Circle.exp (θ i) : ℂ)) =
    fun i ↦ Complex.exp (Complex.I * (θ i : ℂ)) from
      funext fun i ↦ by rw [Circle.coe_exp, mul_comm]]

/-- The zeroth symmetric-power trace of any unitary matrix is `1`. -/
@[simp, grind =]
theorem symPowerTrace_zero {N : ℕ} (U : Matrix.unitaryGroup (Fin N) ℂ) :
    symPowerTrace U 0 = 1 := by
  obtain ⟨z, hz⟩ := TauCeti.exists_isConj_unitaryTorusHom U
  rw [symPowerTrace_eq_of_isConj hz, symPowerTrace_unitaryTorusHom, MvPolynomial.hsymm_zero,
    map_one]

/-- The first symmetric-power trace of $U \in \mathrm{U}(N)$ equals $\mathrm{Tr}(U)$ for all `N`. -/
theorem symPowerTrace_one {N : ℕ} (U : Matrix.unitaryGroup (Fin N) ℂ) :
    symPowerTrace U 1 = Matrix.trace (U : Matrix (Fin N) (Fin N) ℂ) := by
  obtain ⟨z, hz⟩ := TauCeti.exists_isConj_unitaryTorusHom U
  rw [symPowerTrace_eq_of_isConj hz, symPowerTrace_unitaryTorusHom, MvPolynomial.hsymm_one,
    ← MvPolynomial.esymm_one, ← secularCoeff_unitaryTorusHom, ← secularCoeff_eq_of_isConj hz,
    secularCoeff_one]

/-- In dimension `N = 0`, all positive-degree symmetric-power traces vanish. -/
theorem symPowerTrace_of_zero_dim {N : ℕ} (U : Matrix.unitaryGroup (Fin N) ℂ) {n : ℕ}
    (hN : N = 0) (hn : 1 ≤ n) : symPowerTrace U n = 0 := by
  subst hN
  obtain ⟨z, hz⟩ := TauCeti.exists_isConj_unitaryTorusHom U
  rw [symPowerTrace_eq_of_isConj hz, symPowerTrace_unitaryTorusHom, TauCeti.eval_hsymm]
  have hemp : IsEmpty (Sym (Fin 0) n) := ⟨fun s ↦ by
    obtain ⟨f, _⟩ := Sym.ofFn_surjective s
    have hpos : 0 < n := by omega
    exact Fin.elim0 (f ⟨0, hpos⟩)⟩
  exact Fintype.sum_empty _

/-- Complex conjugation sends $\mathrm{Tr}\,\mathrm{Sym}^n(U)$ to
$\mathrm{Tr}\,\mathrm{Sym}^n(U^{-1})$. -/
theorem star_symPowerTrace {N : ℕ} (U : Matrix.unitaryGroup (Fin N) ℂ) (n : ℕ) :
    starRingEnd ℂ (symPowerTrace U n) = symPowerTrace U⁻¹ n := by
  obtain ⟨z, hz⟩ := TauCeti.exists_isConj_unitaryTorusHom U
  rw [symPowerTrace_eq_of_isConj hz, symPowerTrace_eq_of_isConj (isConj_inv_unitaryTorusHom hz),
    symPowerTrace_unitaryTorusHom, symPowerTrace_unitaryTorusHom, TauCeti.eval_hsymm,
    TauCeti.eval_hsymm, map_sum]
  refine Fintype.sum_congr _ _ fun s ↦ ?_
  rw [map_multiset_prod, Multiset.map_map, Multiset.map_congr rfl fun i _ ↦ ?_]
  simp only [Function.comp_apply, Pi.inv_apply, ← Circle.coe_inv_eq_conj, Circle.coe_inv]

/-- Scalar twist homogeneity of symmetric-power traces: multiplying $U \in \mathrm{U}(N)$ by the
central scalar matrix $\zeta I_N$ (`ζ : Circle`) scales $\mathrm{Tr}\,\mathrm{Sym}^n(U)$ by
$\zeta^n$. -/
theorem symPowerTrace_unitaryTorusHom_const_mul {N : ℕ} (ζ : Circle)
    (U : Matrix.unitaryGroup (Fin N) ℂ) (n : ℕ) :
    symPowerTrace (TauCeti.unitaryTorusHom (Fin N) (fun _ ↦ ζ) * U) n =
      (ζ : ℂ) ^ n * symPowerTrace U n := by
  obtain ⟨z, hz⟩ := TauCeti.exists_isConj_unitaryTorusHom U
  rw [symPowerTrace_eq_of_isConj (isConj_const_mul_unitaryTorusHom ζ hz),
    symPowerTrace_eq_of_isConj hz, symPowerTrace_unitaryTorusHom, symPowerTrace_unitaryTorusHom]
  simpa only [Circle.coe_mul, MvPolynomial.eval, MvPolynomial.coe_eval₂Hom] using
    (MvPolynomial.isHomogeneous_hsymm (σ := Fin N) (R := ℂ) n).eval₂_const_mul
      (RingHom.id ℂ) (fun i ↦ (z i : ℂ)) (ζ : ℂ)

/-- Continuity of the `n`-th symmetric-power trace on `Matrix.unitaryGroup (Fin N) ℂ`. -/
@[fun_prop]
theorem continuous_symPowerTrace (N n : ℕ) :
    Continuous (fun U : Matrix.unitaryGroup (Fin N) ℂ ↦ symPowerTrace U n) :=
  continuous_character_toUnits_of_isRationalRep
    (TauCeti.isPolynomialRep_symPowerRep N n).isRationalRep

/-- Sharp multichoose bound $|\mathrm{Tr}\,\mathrm{Sym}^n(U)| \le \left(\!\binom{N}{n}\!\right)$
for every $U \in \mathrm{U}(N)$ and $n \in \mathbb{N}$. -/
theorem norm_symPowerTrace_le {N : ℕ} (U : Matrix.unitaryGroup (Fin N) ℂ) (n : ℕ) :
    ‖symPowerTrace U n‖ ≤ (N.multichoose n : ℝ) := by
  obtain ⟨z, hz⟩ := TauCeti.exists_isConj_unitaryTorusHom U
  rw [symPowerTrace_eq_of_isConj hz, symPowerTrace_unitaryTorusHom, TauCeti.eval_hsymm]
  refine (norm_sum_le _ _).trans ?_
  have h1 : ∀ s : Sym (Fin N) n,
      ‖((s : Multiset (Fin N)).map fun i ↦ (z i : ℂ)).prod‖ = (1 : ℝ) := fun s ↦ by
    obtain ⟨f, rfl⟩ := Sym.ofFn_surjective s
    rw [Sym.coe_ofFn, Multiset.map_coe, Multiset.prod_coe, List.map_ofFn, List.prod_ofFn,
      norm_prod]
    exact Finset.prod_eq_one fun j _ ↦ Circle.norm_coe (z (f j))
  have hcard : Fintype.card (Sym (Fin N) n) = N.multichoose n := by
    rw [← Nat.card_eq_fintype_card, Sym.natCard_sym_eq_multichoose, Nat.card_fin]
  simp only [h1, Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul, mul_one, le_refl]

/-- Elementary polynomial-growth bound $|\mathrm{Tr}\,\mathrm{Sym}^n(U)| \le (n + 1)^N$ for every
$U \in \mathrm{U}(N)$ and $n \in \mathbb{N}$. -/
theorem norm_symPowerTrace_le_pow {N : ℕ} (U : Matrix.unitaryGroup (Fin N) ℂ) (n : ℕ) :
    ‖symPowerTrace U n‖ ≤ ((n + 1) ^ N : ℝ) := by
  refine (norm_symPowerTrace_le U n).trans ?_
  have hcard : N.multichoose n = Fintype.card (Sym (Fin N) n) := by
    rw [← Nat.card_eq_fintype_card, Sym.natCard_sym_eq_multichoose, Nat.card_fin]
  have hinj : Function.Injective (fun (s : Sym (Fin N) n) (i : Fin N) ↦
      (⟨Multiset.count i (s : Multiset (Fin N)), by
        have hle := Multiset.count_le_card i (s : Multiset (Fin N))
        have hs : (s : Multiset (Fin N)).card = n := s.2
        omega⟩ : Fin (n + 1))) := by
    intro s₁ s₂ h
    refine Subtype.ext (Multiset.ext.mpr fun i ↦ ?_)
    exact congrArg Fin.val (congrFun h i)
  have hle : N.multichoose n ≤ (n + 1) ^ N := by
    rw [hcard]
    simpa only [Fintype.card_pi, Finset.prod_const, Finset.card_fin, Fintype.card_fin] using
      Fintype.card_le_of_injective _ hinj
  exact_mod_cast hle

/-- **Formal power-series inverse of the scaled reverse characteristic polynomial**: in
`PowerSeries ℂ`, $\det(I_N - s X U) \cdot \sum_{n=0}^\infty s^n \mathrm{Tr}\,\mathrm{Sym}^n(U)\,X^n
= 1$ for every $U \in \mathrm{U}(N)$ and $s \in \mathbb{C}$. -/
theorem coe_det_one_sub_C_mul_X_smul_mul_mk_symPowerTrace {N : ℕ}
    (U : Matrix.unitaryGroup (Fin N) ℂ) (s : ℂ) :
    ((Matrix.det ((1 : Matrix (Fin N) (Fin N) ℂ[X]) -
      (Polynomial.C s * Polynomial.X) •
        (U : Matrix (Fin N) (Fin N) ℂ).map Polynomial.C) : ℂ[X]) : PowerSeries ℂ) *
      PowerSeries.mk (fun n ↦ s ^ n * symPowerTrace U n) = 1 := by
  obtain ⟨z, hz⟩ := TauCeti.exists_isConj_unitaryTorusHom U
  ext m
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_one, ← Finset.Nat.sum_antidiagonal_swap]
  have hterm : ∀ p ∈ Finset.antidiagonal m,
      (((Matrix.det ((1 : Matrix (Fin N) (Fin N) ℂ[X]) -
          (Polynomial.C s * Polynomial.X) •
            (U : Matrix (Fin N) (Fin N) ℂ).map Polynomial.C) : ℂ[X]) :
            PowerSeries ℂ).coeff p.swap.1 *
        (PowerSeries.mk fun n ↦ s ^ n * symPowerTrace U n).coeff p.swap.2) =
      s ^ m * MvPolynomial.eval (fun i ↦ (z i : ℂ))
        (MvPolynomial.hsymm (Fin N) ℂ p.1 *
          ((-1 : MvPolynomial (Fin N) ℂ) ^ p.2 * MvPolynomial.esymm (Fin N) ℂ p.2)) := by
    intro p hp
    have hpm : p.1 + p.2 = m := Finset.mem_antidiagonal.mp hp
    simp only [Prod.fst_swap, Prod.snd_swap]
    rw [Polynomial.coeff_coe, coeff_det_one_sub_C_mul_X_smul_map_C, PowerSeries.coeff_mk,
      secularCoeff_eq_of_isConj hz, symPowerTrace_eq_of_isConj hz,
      secularCoeff_unitaryTorusHom, symPowerTrace_unitaryTorusHom, ← hpm, pow_add]
    simp only [map_mul, map_pow, map_neg, map_one]
    ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, ← map_sum,
    TauCeti.sum_antidiagonal_hsymm_mul_neg_one_pow_mul_esymm (σ := Fin N) ℂ m]
  by_cases hm : m = 0
  · subst hm; simp
  · simp [hm]

/-- Unscaled formal power-series inverse in `PowerSeries ℂ`:
$\det(I_N - X U) \cdot \sum_{n=0}^\infty \mathrm{Tr}\,\mathrm{Sym}^n(U)\,X^n = 1$. -/
theorem coe_det_one_sub_X_smul_mul_mk_symPowerTrace {N : ℕ}
    (U : Matrix.unitaryGroup (Fin N) ℂ) :
    ((Matrix.det ((1 : Matrix (Fin N) (Fin N) ℂ[X]) -
      (Polynomial.X : ℂ[X]) • (U : Matrix (Fin N) (Fin N) ℂ).map Polynomial.C) : ℂ[X]) :
        PowerSeries ℂ) *
      PowerSeries.mk (fun n ↦ symPowerTrace U n) = 1 := by
  simpa only [map_one, one_mul, one_pow] using
    coe_det_one_sub_C_mul_X_smul_mul_mk_symPowerTrace U 1

/-! ### Unitary conjugacy criteria -/

private theorem roots_multiset_prod_X_sub_C (m : Multiset ℂ) :
    (m.map fun c : ℂ ↦ Polynomial.X - Polynomial.C c).prod.roots = m := by
  induction m using Multiset.induction_on with
  | empty => simp
  | @cons a t ih =>
    have hne : (Polynomial.X - Polynomial.C a) *
        (t.map fun c : ℂ ↦ Polynomial.X - Polynomial.C c).prod ≠ 0 :=
      mul_ne_zero (Polynomial.X_sub_C_ne_zero a) <| Multiset.prod_ne_zero fun h0 ↦ by
        obtain ⟨c, _, hc⟩ := Multiset.mem_map.mp h0
        exact Polynomial.X_sub_C_ne_zero c hc
    rw [Multiset.map_cons, Multiset.prod_cons, Polynomial.roots_mul hne,
      Polynomial.roots_X_sub_C, ih, Multiset.singleton_add]

private theorem isConj_unitaryTorusHom_of_prod_X_add_C_eq {N : ℕ} {z₁ z₂ : Fin N → Circle}
    (hprod : (∏ i : Fin N, (Polynomial.X + Polynomial.C (z₁ i : ℂ))) =
      ∏ i : Fin N, (Polynomial.X + Polynomial.C (z₂ i : ℂ))) :
    IsConj (TauCeti.unitaryTorusHom (Fin N) z₁) (TauCeti.unitaryTorusHom (Fin N) z₂) := by
  have hmult : ∀ z : Fin N → Circle,
      (∏ i : Fin N, (Polynomial.X + Polynomial.C (z i : ℂ))) =
        ((((Sym.ofFn z : Sym Circle N) : Multiset Circle).map fun c : Circle ↦ -(c : ℂ)).map
          fun x : ℂ ↦ Polynomial.X - Polynomial.C x).prod := fun z ↦ by
    rw [Multiset.map_map, Sym.coe_ofFn, Multiset.map_coe, Multiset.prod_coe, List.map_ofFn,
      Fin.prod_univ_def, List.ofFn_eq_map]
    congr 1; refine List.map_congr_left fun i _ ↦ ?_
    simp [sub_neg_eq_add]
  rw [hmult z₁, hmult z₂] at hprod
  have hroots := congrArg Polynomial.roots hprod
  rw [roots_multiset_prod_X_sub_C, roots_multiset_prod_X_sub_C] at hroots
  have hinj : Function.Injective (fun c : Circle ↦ -(c : ℂ)) :=
    neg_injective.comp Subtype.val_injective
  have hsym : Sym.ofFn z₁ = Sym.ofFn z₂ :=
    Sym.coe_injective (Multiset.map_injective hinj hroots)
  obtain ⟨σ, hσ⟩ := Sym.ofFn_eq_ofFn_iff.mp hsym
  have hz₂ : z₂ = fun i ↦ z₁ (σ i) := hσ.symm
  refine isConj_iff.mpr ⟨Matrix.permutationUnitary (R := ℂ) σ⁻¹, ?_⟩
  have hconj := TauCeti.unitaryTorusNormalizer_mul_unitaryTorusHom_mul_inv
    ⟨Matrix.permutationUnitary (R := ℂ) σ⁻¹, TauCeti.permutationUnitary_mem_normalizer σ⁻¹⟩ z₁
  simpa only [TauCeti.unitaryTorusNormalizerPerm_permutationUnitary, inv_inv,
    Equiv.Perm.inv_def, Equiv.symm_symm, hz₂] using hconj

/-- Two unitary matrices in `U(N)` are conjugate if and only if all of their secular coefficients
coincide. -/
theorem isConj_iff_forall_secularCoeff_eq {N : ℕ} {U₁ U₂ : Matrix.unitaryGroup (Fin N) ℂ} :
    IsConj U₁ U₂ ↔ ∀ n, secularCoeff U₁ n = secularCoeff U₂ n := by
  refine ⟨fun h n ↦ secularCoeff_eq_of_isConj h n, fun h ↦ ?_⟩
  obtain ⟨z₁, hz₁⟩ := TauCeti.exists_isConj_unitaryTorusHom U₁
  obtain ⟨z₂, hz₂⟩ := TauCeti.exists_isConj_unitaryTorusHom U₂
  have hprod : (∏ i : Fin N, (Polynomial.X + Polynomial.C (z₁ i : ℂ))) =
      ∏ i : Fin N, (Polynomial.X + Polynomial.C (z₂ i : ℂ)) := by
    rw [← det_X_smul_one_add_unitaryTorusHom, ← det_X_smul_one_add_unitaryTorusHom,
      det_X_smul_one_add_map_C, det_X_smul_one_add_map_C]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [← secularCoeff_eq_of_isConj hz₁, ← secularCoeff_eq_of_isConj hz₂, h n]
  exact hz₁.trans ((isConj_unitaryTorusHom_of_prod_X_add_C_eq hprod).trans hz₂.symm)

/-- Two unitary matrices in `U(N)` are conjugate if and only if they have the same secular
polynomial $\det(X I_N + U) \in \mathbb{C}[X]$. -/
theorem isConj_iff_det_X_smul_one_add_eq {N : ℕ} {U₁ U₂ : Matrix.unitaryGroup (Fin N) ℂ} :
    IsConj U₁ U₂ ↔
      Matrix.det ((Polynomial.X : ℂ[X]) • (1 : Matrix (Fin N) (Fin N) ℂ[X]) +
        (U₁ : Matrix (Fin N) (Fin N) ℂ).map Polynomial.C) =
      Matrix.det ((Polynomial.X : ℂ[X]) • (1 : Matrix (Fin N) (Fin N) ℂ[X]) +
        (U₂ : Matrix (Fin N) (Fin N) ℂ).map Polynomial.C) := by
  rw [isConj_iff_forall_secularCoeff_eq]
  refine ⟨fun h ↦ ?_, fun h n ↦ ?_⟩
  · rw [det_X_smul_one_add_map_C, det_X_smul_one_add_map_C]
    exact Finset.sum_congr rfl fun n _ ↦ by rw [h n]
  · simp only [secularCoeff_def, h]

/-- **Unitary conjugacy criterion via reverse characteristic polynomials**: two unitary matrices
$U_1, U_2 \in \mathrm{U}(N)$ are conjugate in `Matrix.unitaryGroup (Fin N) ℂ` if and only if
$\det(I_N - X U_1) = \det(I_N - X U_2)$ in $\mathbb{C}[X]$. -/
theorem isConj_iff_det_one_sub_X_smul_eq {N : ℕ} {U₁ U₂ : Matrix.unitaryGroup (Fin N) ℂ} :
    IsConj U₁ U₂ ↔
      Matrix.det ((1 : Matrix (Fin N) (Fin N) ℂ[X]) -
        (Polynomial.X : ℂ[X]) • (U₁ : Matrix (Fin N) (Fin N) ℂ).map Polynomial.C) =
      Matrix.det ((1 : Matrix (Fin N) (Fin N) ℂ[X]) -
        (Polynomial.X : ℂ[X]) • (U₂ : Matrix (Fin N) (Fin N) ℂ).map Polynomial.C) := by
  rw [isConj_iff_forall_secularCoeff_eq]
  refine ⟨fun h ↦ ?_, fun h n ↦ ?_⟩
  · rw [det_one_sub_X_smul_map_C, det_one_sub_X_smul_map_C]
    exact Finset.sum_congr rfl fun n _ ↦ by rw [h n]
  · have hc := congrArg (fun p : ℂ[X] ↦ p.coeff n) h
    rw [coeff_det_one_sub_X_smul_map_C, coeff_det_one_sub_X_smul_map_C] at hc
    exact mul_left_cancel₀ (pow_ne_zero n (by norm_num : (-1 : ℂ) ≠ 0)) hc

/-- Scaled unitary conjugacy criterion: for any nonzero scalar $s \in \mathbb{C}^\times$
(such as $s = \sqrt{q}$), two unitary matrices $U_1, U_2 \in \mathrm{U}(N)$ are conjugate if and
only if $\det(I_N - s X U_1) = \det(I_N - s X U_2)$ in $\mathbb{C}[X]$. -/
theorem isConj_iff_det_one_sub_C_mul_X_smul_eq {N : ℕ} {U₁ U₂ : Matrix.unitaryGroup (Fin N) ℂ}
    {s : ℂ} (hs : s ≠ 0) :
    IsConj U₁ U₂ ↔
      Matrix.det ((1 : Matrix (Fin N) (Fin N) ℂ[X]) -
        (Polynomial.C s * Polynomial.X) • (U₁ : Matrix (Fin N) (Fin N) ℂ).map Polynomial.C) =
      Matrix.det ((1 : Matrix (Fin N) (Fin N) ℂ[X]) -
        (Polynomial.C s * Polynomial.X) • (U₂ : Matrix (Fin N) (Fin N) ℂ).map Polynomial.C) := by
  rw [isConj_iff_forall_secularCoeff_eq]
  refine ⟨fun h ↦ ?_, fun h n ↦ ?_⟩
  · rw [det_one_sub_C_mul_X_smul_map_C, det_one_sub_C_mul_X_smul_map_C]
    exact Finset.sum_congr rfl fun n _ ↦ by rw [h n]
  · have hc := congrArg (fun p : ℂ[X] ↦ p.coeff n) h
    rw [coeff_det_one_sub_C_mul_X_smul_map_C, coeff_det_one_sub_C_mul_X_smul_map_C] at hc
    have hne : (-1 : ℂ) ^ n * s ^ n ≠ 0 :=
      mul_ne_zero (pow_ne_zero n (by norm_num)) (pow_ne_zero n hs)
    exact mul_left_cancel₀ hne hc

end PaperLib.Matrix.unitaryGroup
