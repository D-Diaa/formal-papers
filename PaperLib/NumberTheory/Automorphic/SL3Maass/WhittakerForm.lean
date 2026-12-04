module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Linear
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# $\mathrm{SL}_3$ Fourier–Whittaker Integrals, Hecke–Maass Forms, and Rankin–Selberg Averages

On $\mathrm{SL}_3(\mathbb{Z})\backslash\mathrm{SL}_3(\mathbb{R})/\mathrm{SO}_3(\mathbb{R})$,
automorphic forms are governed by Langlands parameters $(\alpha_0, \alpha_1, \alpha_2) \in
\mathbb{C}^3$ summing to zero and double Fourier–Whittaker coefficients $\lambda(m, n)$ along the
Heisenberg unipotent subgroup, formalized under standard Lean axioms.

## Main definitions

- `PaperLib.AutomorphicForm.upperUnipotentSL3`,
  `PaperLib.AutomorphicForm.unipotentIntSubgroupSL3`,
  `PaperLib.AutomorphicForm.specialLinearOuterInvolution`,
  `PaperLib.AutomorphicForm.dualWeylSL3`, `PaperLib.AutomorphicForm.dualAutomorphicWave`,
  `PaperLib.AutomorphicForm.unipotentAddChar`,
  `PaperLib.AutomorphicForm.whittakerFourierIntegral`,
  `PaperLib.AutomorphicForm.unipotentFourierMode`,
  `PaperLib.AutomorphicForm.unipotentPacketWave`: $\mathrm{SL}_3$ Heisenberg unipotent matrices,
  Cartan–Weyl duality, and three-fold Fourier–Whittaker integrals.
- `PaperLib.AutomorphicForm.HeckeWhittakerForm`,
  `PaperLib.AutomorphicForm.HeckeWhittakerForm.HasWhittakerModeCoupling`,
  `PaperLib.AutomorphicForm.SatisfiesJacquetShalika`,
  `PaperLib.AutomorphicForm.SatisfiesRamanujanSelberg`,
  `PaperLib.AutomorphicForm.HasExactPrimeHeckeRecurrence`,
  `PaperLib.AutomorphicForm.IsSL3HeckeMaassCuspForm`: $\mathrm{SL}_3(\mathbb{Z})$
  Hecke–Whittaker forms, spectral bounds, exact prime Hecke recurrence, and normalized Hecke–Maass
  cusp forms.
- `PaperLib.AutomorphicForm.gl3WeightedIndexFinset`,
  `PaperLib.AutomorphicForm.HeckeWhittakerForm.ramanujanSum`,
  `PaperLib.AutomorphicForm.HeckeWhittakerForm.dualRamanujanSum`,
  `PaperLib.AutomorphicForm.HasGL3RamanujanOnAverage`: $\mathrm{GL}_3$ Rankin–Selberg quadratic
  sums and the Ramanujan-on-average property.

## Main results

- `PaperLib.AutomorphicForm.upperUnipotentSL3_mul`,
  `PaperLib.AutomorphicForm.upperUnipotentSL3_inv`,
  `PaperLib.AutomorphicForm.dualWeylSL3_conj_upperUnipotent`,
  `PaperLib.AutomorphicForm.whittakerFourierIntegral_unipotentPacketWave`: Heisenberg group laws,
  Weyl root swap, and Fourier mode orthogonality.
- `PaperLib.AutomorphicForm.HeckeWhittakerForm.sum_langlandsParam`,
  `PaperLib.AutomorphicForm.HeckeWhittakerForm.dual_langlandsParam`,
  `PaperLib.AutomorphicForm.HeckeWhittakerForm.dual_conj`,
  `PaperLib.AutomorphicForm.HasExactPrimeHeckeRecurrence.norm_coeff_mul_prime_le`,
  `PaperLib.AutomorphicForm.IsSL3HeckeMaassCuspForm.coeff_eq_mul_of_coprime`: Langlands parameter
  duality, prime Hecke norm bounds, and coprime multiplicativity.
- `PaperLib.AutomorphicForm.HeckeWhittakerForm.ramanujanSum_dual`,
  `PaperLib.AutomorphicForm.hasGL3RamanujanOnAverage_dual_iff`,
  `PaperLib.AutomorphicForm.HeckeWhittakerForm.sum_norm_coeff_one_le_rpow_ramanujanSum`,
  `PaperLib.AutomorphicForm.HasGL3RamanujanOnAverage.exists_uniform_bounds`: duality invariance
  and simultaneous $L^1$, dyadic, and individual coefficient bounds.

## References

- D. Goldfeld, *Automorphic Forms and L-Functions for the Group GL(n, R)*, Cambridge Univ. Press
  (2006).
- D. Bump, *Automorphic Forms on $\mathrm{GL}(3, \mathbb{R})$*, Springer (1984),
  doi:10.1007/bfb0100147.
- H. Jacquet, I. I. Piatetski-Shapiro, and J. A. Shalika, *Automorphic Forms on GL(3) I*,
  Ann. of Math. 109 (1979), 169–212, doi:10.2307/1971270.
- X. Li, *Upper Bounds on L-Functions at the Edge of the Critical Strip*, Int. Math. Res. Not.
  (2010), 727–755, doi:10.1093/imrn/rnp148.
-/

public section

namespace PaperLib.AutomorphicForm

open scoped MatrixGroups

/-! ### 1. $\mathrm{SL}_3$ Heisenberg Unipotent Matrices and Fourier–Whittaker Integrals -/

section UnipotentWhittakerGeometry

/-- Upper-triangular Heisenberg unipotent matrix $u(x_1, x_2, x_3) \in \mathrm{SL}_3(R)$. -/
@[expose] def upperUnipotentSL3 {R : Type*} [CommRing R] (x₁ x₂ x₃ : R) : SL(3, R) :=
  ⟨Matrix.of fun | 0, 0 => 1 | 0, 1 => x₁ | 0, 2 => x₃
                 | 1, 0 => 0 | 1, 1 => 1  | 1, 2 => x₂
                 | 2, 0 => 0 | 2, 1 => 0  | 2, 2 => 1, by
    rw [Matrix.det_fin_three]; simp [Matrix.of_apply]⟩
/-- Definitional equation for `PaperLib.AutomorphicForm.upperUnipotentSL3`. -/
lemma upperUnipotentSL3_def {R : Type*} [CommRing R] (x₁ x₂ x₃ : R) :
    upperUnipotentSL3 x₁ x₂ x₃ =
      ⟨Matrix.of fun | 0, 0 => 1 | 0, 1 => x₁ | 0, 2 => x₃
                     | 1, 0 => 0 | 1, 1 => 1  | 1, 2 => x₂
                     | 2, 0 => 0 | 2, 1 => 0  | 2, 2 => 1, by
        rw [Matrix.det_fin_three]; simp [Matrix.of_apply]⟩ := rfl
/-- The zero parameters yield the identity matrix in $\mathrm{SL}_3(R)$. -/
@[simp, grind =] lemma upperUnipotentSL3_zero {R : Type*} [CommRing R] :
    upperUnipotentSL3 (0 : R) 0 0 = 1 := by
  apply Subtype.ext; ext i j; fin_cases i <;> fin_cases j <;> simp [upperUnipotentSL3]
/-- Heisenberg multiplication law for `PaperLib.AutomorphicForm.upperUnipotentSL3` in
$\mathrm{SL}_3(R)$. -/
@[simp, grind =] theorem upperUnipotentSL3_mul {R : Type*} [CommRing R] (x₁ x₂ x₃ y₁ y₂ y₃ : R) :
    upperUnipotentSL3 x₁ x₂ x₃ * upperUnipotentSL3 y₁ y₂ y₃ =
      upperUnipotentSL3 (x₁ + y₁) (x₂ + y₂) (x₃ + y₃ + x₁ * y₂) := by
  apply Subtype.ext; ext i j
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_three]
  fin_cases i <;> fin_cases j <;> simp [upperUnipotentSL3] <;> ring
/-- Inverse $u(x_1, x_2, x_3)^{-1} = u(-x_1, -x_2, x_1 x_2 - x_3)$ in $\mathrm{SL}_3(R)$. -/
@[simp, grind =] theorem upperUnipotentSL3_inv {R : Type*} [CommRing R] (x₁ x₂ x₃ : R) :
    (upperUnipotentSL3 x₁ x₂ x₃)⁻¹ = upperUnipotentSL3 (-x₁) (-x₂) (x₁ * x₂ - x₃) := by
  apply inv_eq_of_mul_eq_one_right; rw [upperUnipotentSL3_mul]
  convert upperUnipotentSL3_zero (R := R) using 2 <;> ring
/-- Ring-homomorphism functoriality of `PaperLib.AutomorphicForm.upperUnipotentSL3`. -/
@[simp, grind =] theorem map_upperUnipotentSL3 {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (x₁ x₂ x₃ : R) : Matrix.SpecialLinearGroup.map f (upperUnipotentSL3 x₁ x₂ x₃) =
      upperUnipotentSL3 (f x₁) (f x₂) (f x₃) := by
  ext i j
  rw [Matrix.SpecialLinearGroup.map_apply_coe, Matrix.map_apply]
  fin_cases i <;> fin_cases j <;> simp [upperUnipotentSL3]
/-- Integral upper-triangular unipotent subgroup $U(\mathbb{Z}) \le \mathrm{SL}_3(\mathbb{Z})$. -/
@[expose] def unipotentIntSubgroupSL3 : Subgroup SL(3, ℤ) where
  carrier := Set.range (fun p : ℤ × ℤ × ℤ ↦ upperUnipotentSL3 p.1 p.2.1 p.2.2)
  mul_mem' := by
    rintro _ _ ⟨⟨x₁, x₂, x₃⟩, rfl⟩ ⟨⟨y₁, y₂, y₃⟩, rfl⟩
    exact ⟨⟨x₁ + y₁, x₂ + y₂, x₃ + y₃ + x₁ * y₂⟩, (upperUnipotentSL3_mul _ _ _ _ _ _).symm⟩
  one_mem' := ⟨⟨0, 0, 0⟩, upperUnipotentSL3_zero⟩
  inv_mem' := by
    rintro _ ⟨⟨x₁, x₂, x₃⟩, rfl⟩
    exact ⟨⟨-x₁, -x₂, x₁ * x₂ - x₃⟩, (upperUnipotentSL3_inv _ _ _).symm⟩
/-- Carrier formula for `PaperLib.AutomorphicForm.unipotentIntSubgroupSL3`. -/
lemma unipotentIntSubgroupSL3_def : unipotentIntSubgroupSL3.carrier =
    Set.range (fun p : ℤ × ℤ × ℤ ↦ upperUnipotentSL3 p.1 p.2.1 p.2.2) := rfl
/-- Membership criterion for `PaperLib.AutomorphicForm.unipotentIntSubgroupSL3`. -/
@[grind =] lemma mem_unipotentIntSubgroupSL3_iff (γ : SL(3, ℤ)) :
    γ ∈ unipotentIntSubgroupSL3 ↔ ∃ x₁ x₂ x₃ : ℤ, upperUnipotentSL3 x₁ x₂ x₃ = γ := by
  change γ ∈ Set.range (fun p : ℤ × ℤ × ℤ ↦ upperUnipotentSL3 p.1 p.2.1 p.2.2) ↔ _
  simp [Prod.exists]
/-- Cartan outer involution $\iota(g) = (g^{-1})^{\mathsf{T}}$ on $\mathrm{SL}_n(R)$. -/
@[expose, simps] def specialLinearOuterInvolution {n R : Type*} [DecidableEq n] [Fintype n]
    [CommRing R] : Matrix.SpecialLinearGroup n R →* Matrix.SpecialLinearGroup n R where
  toFun g := (g⁻¹).transpose
  map_one' := Subtype.ext (by simp)
  map_mul' g h := Subtype.ext <| by
    rw [Matrix.SpecialLinearGroup.coe_transpose, mul_inv_rev, Matrix.SpecialLinearGroup.coe_mul,
      Matrix.transpose_mul, ← Matrix.SpecialLinearGroup.coe_transpose,
      ← Matrix.SpecialLinearGroup.coe_transpose, ← Matrix.SpecialLinearGroup.coe_mul]
/-- `PaperLib.AutomorphicForm.specialLinearOuterInvolution` is an involution. -/
theorem specialLinearOuterInvolution_involutive {n R : Type*} [DecidableEq n] [Fintype n]
    [CommRing R] (g : Matrix.SpecialLinearGroup n R) :
    specialLinearOuterInvolution (specialLinearOuterInvolution g) = g := by
  have htr : (g⁻¹).transpose⁻¹ = (g⁻¹)⁻¹.transpose :=
    Subtype.ext (Matrix.adjugate_transpose _).symm
  rw [specialLinearOuterInvolution_apply, specialLinearOuterInvolution_apply, htr, inv_inv]
  exact Subtype.ext (Matrix.transpose_transpose _)
private lemma map_specialLinearOuterInvolution {n R S : Type*} [DecidableEq n] [Fintype n]
    [CommRing R] [CommRing S] (f : R →+* S) (g : Matrix.SpecialLinearGroup n R) :
    Matrix.SpecialLinearGroup.map f (specialLinearOuterInvolution g) =
      specialLinearOuterInvolution (Matrix.SpecialLinearGroup.map f g) := by
  rw [specialLinearOuterInvolution_apply, specialLinearOuterInvolution_apply,
    ← map_inv (Matrix.SpecialLinearGroup.map f) g]; rfl
/-- Signed long-Weyl element $w_0 \in \mathrm{SL}_3(R)$ of order $2$. -/
@[expose] def dualWeylSL3 {R : Type*} [CommRing R] : SL(3, R) :=
  ⟨Matrix.of ![![0, 0, 1], ![0, -1, 0], ![1, 0, 0]], by
    rw [Matrix.det_fin_three]; simp [Matrix.of_apply]⟩
/-- Definitional matrix formula for `PaperLib.AutomorphicForm.dualWeylSL3`. -/
lemma dualWeylSL3_def {R : Type*} [CommRing R] : (dualWeylSL3 : SL(3, R)) =
    ⟨Matrix.of ![![0, 0, 1], ![0, -1, 0], ![1, 0, 0]], by
      rw [Matrix.det_fin_three]; simp [Matrix.of_apply]⟩ := rfl
/-- The signed long-Weyl element `PaperLib.AutomorphicForm.dualWeylSL3` satisfies $w_0^2 = 1$. -/
@[simp, grind =] theorem dualWeylSL3_mul_self {R : Type*} [CommRing R] :
    (dualWeylSL3 : SL(3, R)) * dualWeylSL3 = 1 := by
  apply Subtype.ext; ext i j
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_three]
  fin_cases i <;> fin_cases j <;> simp [dualWeylSL3]
private lemma specialLinearOuterInvolution_dualWeylSL3 {R : Type*} [CommRing R] :
    specialLinearOuterInvolution (dualWeylSL3 : SL(3, R)) = dualWeylSL3 := by
  rw [specialLinearOuterInvolution_apply, inv_eq_of_mul_eq_one_right dualWeylSL3_mul_self]
  apply Subtype.ext; ext i j; fin_cases i <;> fin_cases j <;> rfl
private lemma map_dualWeylSL3 {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) :
    Matrix.SpecialLinearGroup.map f (dualWeylSL3 : SL(3, R)) = dualWeylSL3 := by
  ext i j
  rw [Matrix.SpecialLinearGroup.map_apply_coe, Matrix.map_apply]
  fin_cases i <;> fin_cases j <;> simp [dualWeylSL3]
/-- Weyl root swap: $w_0 \iota(u(x_1, x_2, x_3)) w_0 = u(x_2, x_1, x_1 x_2 - x_3)$. -/
theorem dualWeylSL3_conj_upperUnipotent {R : Type*} [CommRing R] (x₁ x₂ x₃ : R) :
    dualWeylSL3 * specialLinearOuterInvolution (upperUnipotentSL3 x₁ x₂ x₃) * dualWeylSL3 =
      upperUnipotentSL3 x₂ x₁ (x₁ * x₂ - x₃) := by
  rw [specialLinearOuterInvolution_apply, upperUnipotentSL3_inv]
  apply Subtype.ext; ext i j
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul,
    Matrix.SpecialLinearGroup.coe_transpose, Matrix.mul_apply, Fin.sum_univ_three]
  fin_cases i <;> fin_cases j <;>
    simp [dualWeylSL3, upperUnipotentSL3, Matrix.mul_apply, Fin.sum_univ_three]
/-- Contragredient dual wave function $\tilde{f}(g) = f(w_0 \iota(g))$ on $\mathrm{SL}_3(S)$. -/
@[expose] def dualAutomorphicWave {S α : Type*} [CommRing S] (f : SL(3, S) → α)
    (g : SL(3, S)) : α :=
  f (dualWeylSL3 * specialLinearOuterInvolution g)
/-- Definitional equation for `PaperLib.AutomorphicForm.dualAutomorphicWave`. -/
lemma dualAutomorphicWave_def {S α : Type*} [CommRing S] (f : SL(3, S) → α) :
    dualAutomorphicWave f = fun g ↦ f (dualWeylSL3 * specialLinearOuterInvolution g) := rfl
/-- Pointwise evaluation formula for `PaperLib.AutomorphicForm.dualAutomorphicWave`. -/
@[simp, grind =] lemma dualAutomorphicWave_apply {S α : Type*} [CommRing S] (f : SL(3, S) → α)
    (g : SL(3, S)) :
    dualAutomorphicWave f g = f (dualWeylSL3 * specialLinearOuterInvolution g) := rfl
/-- `PaperLib.AutomorphicForm.dualAutomorphicWave` is an involution on wave functions. -/
@[simp] theorem dualAutomorphicWave_dualAutomorphicWave {S α : Type*} [CommRing S]
    (f : SL(3, S) → α) : dualAutomorphicWave (dualAutomorphicWave f) = f := by
  ext g
  simp only [dualAutomorphicWave_apply, map_mul, specialLinearOuterInvolution_dualWeylSL3,
    specialLinearOuterInvolution_involutive, ← mul_assoc, dualWeylSL3_mul_self, one_mul]
/-- `PaperLib.AutomorphicForm.dualAutomorphicWave` preserves left invariance under
$\mathrm{SL}_3(R)$. -/
lemma dualAutomorphicWave_left_invariant {R S α : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    {f : SL(3, S) → α}
    (hf : ∀ (γ : SL(3, R)) (g : SL(3, S)), f (Matrix.SpecialLinearGroup.map φ γ * g) = f g)
    (γ : SL(3, R)) (g : SL(3, S)) :
    dualAutomorphicWave f (Matrix.SpecialLinearGroup.map φ γ * g) = dualAutomorphicWave f g := by
  let γ' : SL(3, R) := dualWeylSL3 * specialLinearOuterInvolution γ * dualWeylSL3
  have hmap : dualWeylSL3 * specialLinearOuterInvolution (Matrix.SpecialLinearGroup.map φ γ) =
      Matrix.SpecialLinearGroup.map φ γ' * dualWeylSL3 := by
    simp only [γ', map_mul, map_dualWeylSL3, map_specialLinearOuterInvolution, mul_assoc,
      dualWeylSL3_mul_self, mul_one]
  rw [dualAutomorphicWave_apply, dualAutomorphicWave_apply, map_mul, ← mul_assoc, hmap, mul_assoc,
    hf γ']
/-- Unipotent additive character $\psi_{m_1, m_2}(x_1, x_2) = \exp(2\pi i(m_1 x_1 + m_2 x_2))$. -/
@[expose] noncomputable def unipotentAddChar (m₁ m₂ : ℤ) (x₁ x₂ : ℝ) : ℂ :=
  Complex.exp (2 * Real.pi * ((m₁ : ℂ) * x₁ + (m₂ : ℂ) * x₂) * Complex.I)
/-- Definitional equation for `PaperLib.AutomorphicForm.unipotentAddChar`. -/
lemma unipotentAddChar_def (m₁ m₂ : ℤ) : unipotentAddChar m₁ m₂ = fun x₁ x₂ : ℝ ↦
    Complex.exp (2 * Real.pi * ((m₁ : ℂ) * x₁ + (m₂ : ℂ) * x₂) * Complex.I) := rfl
/-- Pointwise evaluation formula for `PaperLib.AutomorphicForm.unipotentAddChar`. -/
@[simp, grind =] lemma unipotentAddChar_apply (m₁ m₂ : ℤ) (x₁ x₂ : ℝ) :
    unipotentAddChar m₁ m₂ x₁ x₂ =
      Complex.exp (2 * Real.pi * ((m₁ : ℂ) * x₁ + (m₂ : ℂ) * x₂) * Complex.I) := rfl
/-- Additivity $\psi_{m_1, m_2}(x + y) = \psi_{m_1, m_2}(x)\psi_{m_1, m_2}(y)$. -/
theorem unipotentAddChar_add (m₁ m₂ : ℤ) (x₁ x₂ y₁ y₂ : ℝ) :
    unipotentAddChar m₁ m₂ (x₁ + y₁) (x₂ + y₂) =
      unipotentAddChar m₁ m₂ x₁ x₂ * unipotentAddChar m₁ m₂ y₁ y₂ := by
  rw [unipotentAddChar_apply, unipotentAddChar_apply, unipotentAddChar_apply, ← Complex.exp_add]
  congr 1; push_cast; ring
/-- Periodicity $\psi_{m_1, m_2}(k_1, k_2) = 1$ at integer shifts $k_1, k_2 \in \mathbb{Z}$. -/
theorem unipotentAddChar_int (m₁ m₂ k₁ k₂ : ℤ) : unipotentAddChar m₁ m₂ (k₁ : ℝ) (k₂ : ℝ) = 1 := by
  rw [unipotentAddChar_apply, show (2 : ℂ) * Real.pi * ((m₁ : ℂ) * (k₁ : ℝ) + (m₂ : ℂ) * (k₂ : ℝ)) *
      Complex.I = ((m₁ * k₁ + m₂ * k₂ : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring,
    Complex.exp_int_mul_two_pi_mul_I]
/-- Three-fold unipotent Fourier–Whittaker integral $\mathcal{W}_{m_1, m_2}(f, g)$. -/
@[expose] noncomputable def whittakerFourierIntegral (f : SL(3, ℝ) → ℂ) (m₁ m₂ : ℤ)
    (g : SL(3, ℝ)) : ℂ :=
  ∫ x₁ in (0 : ℝ)..1, ∫ x₂ in (0 : ℝ)..1, ∫ x₃ in (0 : ℝ)..1,
    f (upperUnipotentSL3 x₁ x₂ x₃ * g) * unipotentAddChar (-m₁) (-m₂) x₁ x₂
/-- Definitional equation for `PaperLib.AutomorphicForm.whittakerFourierIntegral`. -/
lemma whittakerFourierIntegral_def (f : SL(3, ℝ) → ℂ) (m₁ m₂ : ℤ) :
    whittakerFourierIntegral f m₁ m₂ = fun g ↦
      ∫ x₁ in (0 : ℝ)..1, ∫ x₂ in (0 : ℝ)..1, ∫ x₃ in (0 : ℝ)..1,
        f (upperUnipotentSL3 x₁ x₂ x₃ * g) * unipotentAddChar (-m₁) (-m₂) x₁ x₂ := rfl
/-- Pointwise evaluation formula for `PaperLib.AutomorphicForm.whittakerFourierIntegral`. -/
@[simp, grind =] lemma whittakerFourierIntegral_apply (f : SL(3, ℝ) → ℂ) (m₁ m₂ : ℤ)
    (g : SL(3, ℝ)) : whittakerFourierIntegral f m₁ m₂ g =
      ∫ x₁ in (0 : ℝ)..1, ∫ x₂ in (0 : ℝ)..1, ∫ x₃ in (0 : ℝ)..1,
        f (upperUnipotentSL3 x₁ x₂ x₃ * g) * unipotentAddChar (-m₁) (-m₂) x₁ x₂ := rfl
private lemma integral_exp_two_pi_mul_int (k : ℤ) :
    ∫ x in (0 : ℝ)..1, Complex.exp (2 * Real.pi * (k : ℂ) * x * Complex.I) =
      if k = 0 then 1 else 0 := by
  by_cases hk : k = 0; · subst hk; simp
  simp only [hk, ↓reduceIte]
  let c : ℂ := 2 * Real.pi * (k : ℂ) * Complex.I
  have hc_ne : c ≠ 0 := by simp [c, Real.pi_ne_zero, hk, Complex.I_ne_zero]
  have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun t : ℝ ↦ Complex.exp (c * t) / c) (Complex.exp (c * x)) x := fun x _ ↦ by
    have hlin : HasDerivAt (fun t : ℝ ↦ c * (t : ℂ)) c x := by
      simpa using HasDerivAt.const_mul c (Complex.ofRealCLM.hasDerivAt (x := x))
    exact (HasDerivAt.cexp hlin).div_const c |>.congr_deriv (mul_div_cancel_right₀ _ hc_ne)
  have hint : IntervalIntegrable (fun t : ℝ ↦ Complex.exp (c * t)) MeasureTheory.volume 0 1 :=
    (by fun_prop : Continuous _).intervalIntegrable 0 1
  have hcongr : (fun t : ℝ ↦ Complex.exp (2 * Real.pi * (k : ℂ) * t * Complex.I)) =
      (fun t : ℝ ↦ Complex.exp (c * t)) := by ext t; dsimp [c]; ring_nf
  rw [hcongr, intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint,
    show Complex.exp (c * ((1 : ℝ) : ℂ)) = 1 by
      rw [show c * ((1 : ℝ) : ℂ) = (k : ℂ) * (2 * Real.pi * Complex.I) by dsimp [c]; norm_num; ring,
        Complex.exp_int_mul_two_pi_mul_I],
    show Complex.exp (c * ((0 : ℝ) : ℂ)) = 1 by simp, sub_self]
/-- Superdiagonal Fourier mode $g \mapsto \psi_{m_1, m_2}(g_{0, 1}, g_{1, 2})$. -/
@[expose] noncomputable def unipotentFourierMode (m₁ m₂ : ℤ) (g : SL(3, ℝ)) : ℂ :=
  unipotentAddChar m₁ m₂ ((g : Matrix (Fin 3) (Fin 3) ℝ) 0 1) ((g : Matrix (Fin 3) (Fin 3) ℝ) 1 2)
/-- Definitional equation for `PaperLib.AutomorphicForm.unipotentFourierMode`. -/
lemma unipotentFourierMode_def (m₁ m₂ : ℤ) : unipotentFourierMode m₁ m₂ = fun g : SL(3, ℝ) ↦
    unipotentAddChar m₁ m₂ ((g : Matrix (Fin 3) (Fin 3) ℝ) 0 1)
      ((g : Matrix (Fin 3) (Fin 3) ℝ) 1 2) := rfl
/-- Pointwise evaluation formula for `PaperLib.AutomorphicForm.unipotentFourierMode`. -/
@[simp, grind =] lemma unipotentFourierMode_apply (m₁ m₂ : ℤ) (g : SL(3, ℝ)) :
    unipotentFourierMode m₁ m₂ g = unipotentAddChar m₁ m₂ ((g : Matrix (Fin 3) (Fin 3) ℝ) 0 1)
      ((g : Matrix (Fin 3) (Fin 3) ℝ) 1 2) := rfl
private lemma mem_range_upperUnipotentSL3_mul_iff {R : Type*} [CommRing R] (x₁ x₂ x₃ : R)
    (g : SL(3, R)) :
    upperUnipotentSL3 x₁ x₂ x₃ * g ∈
      Set.range (fun p : R × R × R ↦ upperUnipotentSL3 p.1 p.2.1 p.2.2) ↔
      g ∈ Set.range (fun p : R × R × R ↦ upperUnipotentSL3 p.1 p.2.1 p.2.2) := by
  constructor
  · rintro ⟨⟨y₁, y₂, y₃⟩, hy⟩
    refine ⟨⟨-x₁ + y₁, -x₂ + y₂, x₁ * x₂ - x₃ + y₃ + -x₁ * y₂⟩, ?_⟩
    dsimp only at hy ⊢
    rw [← upperUnipotentSL3_mul, ← upperUnipotentSL3_inv, hy, inv_mul_cancel_left]
  · rintro ⟨⟨y₁, y₂, y₃⟩, rfl⟩
    exact ⟨⟨x₁ + y₁, x₂ + y₂, x₃ + y₃ + x₁ * y₂⟩, (upperUnipotentSL3_mul _ _ _ _ _ _).symm⟩
/-- Unipotent packet wave $\mathbf{1}_{U(\mathbb{R})}(g)\,\psi_{n_1, n_2}(g_{0,1}, g_{1,2})$. -/
@[expose] noncomputable def unipotentPacketWave (n₁ n₂ : ℤ) (g : SL(3, ℝ)) : ℂ := by
  classical
  exact (if g ∈ Set.range (fun p : ℝ × ℝ × ℝ ↦ upperUnipotentSL3 p.1 p.2.1 p.2.2) then 1 else 0) *
    unipotentFourierMode n₁ n₂ g
/-- Definitional formula for `PaperLib.AutomorphicForm.unipotentPacketWave` with any `Decidable`
instance. -/
lemma unipotentPacketWave_def (n₁ n₂ : ℤ) (g : SL(3, ℝ))
    [Decidable (g ∈ Set.range (fun p : ℝ × ℝ × ℝ ↦ upperUnipotentSL3 p.1 p.2.1 p.2.2))] :
    unipotentPacketWave n₁ n₂ g =
      (if g ∈ Set.range (fun p : ℝ × ℝ × ℝ ↦ upperUnipotentSL3 p.1 p.2.1 p.2.2) then 1 else 0) *
        unipotentFourierMode n₁ n₂ g := by dsimp only [unipotentPacketWave]; congr
/-- Fourier mode orthogonality of `whittakerFourierIntegral` on `unipotentPacketWave`. -/
theorem whittakerFourierIntegral_unipotentPacketWave (n₁ n₂ m₁ m₂ : ℤ) (g : SL(3, ℝ)) :
    whittakerFourierIntegral (unipotentPacketWave n₁ n₂) m₁ m₂ g =
      (if n₁ = m₁ ∧ n₂ = m₂ then 1 else 0) * unipotentPacketWave n₁ n₂ g := by
  classical
  rw [whittakerFourierIntegral_apply]; simp_rw [unipotentPacketWave_def]
  by_cases hg : g ∈ Set.range (fun p : ℝ × ℝ × ℝ ↦ upperUnipotentSL3 p.1 p.2.1 p.2.2)
  · have hcond : ∀ x₁ x₂ x₃ : ℝ, upperUnipotentSL3 x₁ x₂ x₃ * g ∈
        Set.range (fun p : ℝ × ℝ × ℝ ↦ upperUnipotentSL3 p.1 p.2.1 p.2.2) :=
      fun x₁ x₂ x₃ ↦ (mem_range_upperUnipotentSL3_mul_iff x₁ x₂ x₃ g).mpr hg
    simp only [hg, hcond, ↓reduceIte, one_mul, unipotentFourierMode_apply]
    rcases hg with ⟨⟨y₁, y₂, y₃⟩, rfl⟩
    have hterm (x₁ x₂ x₃ : ℝ) :
        unipotentAddChar n₁ n₂
          (((upperUnipotentSL3 x₁ x₂ x₃ * upperUnipotentSL3 y₁ y₂ y₃ : SL(3, ℝ)) :
            Matrix (Fin 3) (Fin 3) ℝ) 0 1)
          (((upperUnipotentSL3 x₁ x₂ x₃ * upperUnipotentSL3 y₁ y₂ y₃ : SL(3, ℝ)) :
            Matrix (Fin 3) (Fin 3) ℝ) 1 2) * unipotentAddChar (-m₁) (-m₂) x₁ x₂ =
        unipotentAddChar n₁ n₂ ((upperUnipotentSL3 y₁ y₂ y₃ : Matrix (Fin 3) (Fin 3) ℝ) 0 1)
          ((upperUnipotentSL3 y₁ y₂ y₃ : Matrix (Fin 3) (Fin 3) ℝ) 1 2) *
          Complex.exp (2 * Real.pi * ((n₁ - m₁ : ℤ) : ℂ) * x₁ * Complex.I) *
          Complex.exp (2 * Real.pi * ((n₂ - m₂ : ℤ) : ℂ) * x₂ * Complex.I) := by
      rw [upperUnipotentSL3_mul]
      simp only [upperUnipotentSL3, Matrix.of_apply, unipotentAddChar_apply]
      rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
    simp only [hterm, intervalIntegral.integral_const, sub_zero, one_smul]
    simp only [intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul,
      integral_exp_two_pi_mul_int, sub_eq_zero]
    by_cases h1 : n₁ = m₁ <;> by_cases h2 : n₂ = m₂ <;> simp [h1, h2]
  · have hcond : ∀ x₁ x₂ x₃ : ℝ, upperUnipotentSL3 x₁ x₂ x₃ * g ∉
        Set.range (fun p : ℝ × ℝ × ℝ ↦ upperUnipotentSL3 p.1 p.2.1 p.2.2) :=
      fun x₁ x₂ x₃ ↦ mt (mem_range_upperUnipotentSL3_mul_iff x₁ x₂ x₃ g).mp hg
    simp only [hg, hcond, ↓reduceIte, zero_mul, mul_zero, intervalIntegral.integral_zero]
/-- Constant-function evaluation of `PaperLib.AutomorphicForm.whittakerFourierIntegral`. -/
theorem whittakerFourierIntegral_const (c : ℂ) (m₁ m₂ : ℤ) (g : SL(3, ℝ)) :
    whittakerFourierIntegral (fun _ ↦ c) m₁ m₂ g = if m₁ = 0 ∧ m₂ = 0 then c else 0 := by
  simp_rw [whittakerFourierIntegral_apply, unipotentAddChar_apply]
  have hfac (x₁ x₂ : ℝ) :
      Complex.exp (2 * Real.pi * (((-m₁ : ℤ) : ℂ) * x₁ + ((-m₂ : ℤ) : ℂ) * x₂) * Complex.I) =
        Complex.exp (2 * Real.pi * ((-m₁ : ℤ) : ℂ) * x₁ * Complex.I) *
          Complex.exp (2 * Real.pi * ((-m₂ : ℤ) : ℂ) * x₂ * Complex.I) := by
    rw [← Complex.exp_add]; congr 1; ring
  simp only [intervalIntegral.integral_const, sub_zero, one_smul, hfac]
  simp only [← mul_assoc, intervalIntegral.integral_const_mul, intervalIntegral.integral_mul_const,
    integral_exp_two_pi_mul_int, neg_eq_zero]
  by_cases hm₁ : m₁ = 0 <;> by_cases hm₂ : m₂ = 0 <;> simp [hm₁, hm₂]
end UnipotentWhittakerGeometry

/-! ### 2. $\mathrm{SL}_3(\mathbb{Z})$ Hecke–Whittaker Forms and Hecke–Maass Cusp Forms -/

section GL3HeckeCombinatorics

/-- An $\mathrm{SL}_3(\mathbb{Z})$ Hecke–Whittaker form $\pi = (f_\pi, \nu_1, \nu_2, \lambda)$. -/
@[ext] structure HeckeWhittakerForm where
  /-- Underlying automorphic wave function $f_\pi : \mathrm{SL}_3(\mathbb{R}) \to \mathbb{C}$. -/
  waveFn : SL(3, ℝ) → ℂ
  /-- Left $\mathrm{SL}_3(\mathbb{Z})$-invariance $f_\pi(\gamma g) = f_\pi(g)$. -/
  left_invariant : ∀ (γ : SL(3, ℤ)) (g : SL(3, ℝ)),
    waveFn (Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) γ * g) = waveFn g
  /-- First spectral parameter $\nu_1 \in \mathbb{C}$. -/
  ν₁ : ℂ
  /-- Second spectral parameter $\nu_2 \in \mathbb{C}$. -/
  ν₂ : ℂ
  /-- Double Fourier–Whittaker coefficient sequence $\lambda(m, n) \in \mathbb{C}$. -/
  coeff : ℕ → ℕ → ℂ

namespace HeckeWhittakerForm

/-- Fourier–Whittaker mode-coupling mixin on `HeckeWhittakerForm` for $m_1, m_2 \ge 1$. -/
class HasWhittakerModeCoupling (π : HeckeWhittakerForm)
    (radialW : ℂ → ℂ → ℕ → ℕ → SL(3, ℝ) → ℂ) : Prop where
  /-- Factorization of the $(m_1, m_2)$ unipotent Fourier–Whittaker integral. -/
  whittaker_eq : ∀ {m₁ m₂ : ℕ}, 1 ≤ m₁ → 1 ≤ m₂ → ∀ g : SL(3, ℝ),
    whittakerFourierIntegral π.waveFn (m₁ : ℤ) (m₂ : ℤ) g =
      π.coeff m₁ m₂ * radialW π.ν₁ π.ν₂ m₁ m₂ g
/-- Characterization of `HeckeWhittakerForm.HasWhittakerModeCoupling`. -/
@[grind =] lemma hasWhittakerModeCoupling_iff (π : HeckeWhittakerForm)
    (radialW : ℂ → ℂ → ℕ → ℕ → SL(3, ℝ) → ℂ) : π.HasWhittakerModeCoupling radialW ↔
      ∀ {m₁ m₂ : ℕ}, 1 ≤ m₁ → 1 ≤ m₂ → ∀ g : SL(3, ℝ),
        whittakerFourierIntegral π.waveFn (m₁ : ℤ) (m₂ : ℤ) g =
          π.coeff m₁ m₂ * radialW π.ν₁ π.ν₂ m₁ m₂ g := ⟨fun h ↦ h.whittaker_eq, fun h ↦ ⟨h⟩⟩
/-- First Langlands parameter $\alpha_0(\pi) = -\nu_1 - 2\nu_2 + 1$. -/
@[expose] noncomputable def langlandsParam0 (π : HeckeWhittakerForm) : ℂ := -π.ν₁ - 2 * π.ν₂ + 1
/-- Evaluation formula for `HeckeWhittakerForm.langlandsParam0`. -/
@[simp, grind =] lemma langlandsParam0_apply (π : HeckeWhittakerForm) :
    π.langlandsParam0 = -π.ν₁ - 2 * π.ν₂ + 1 := rfl
/-- Second Langlands parameter $\alpha_1(\pi) = -\nu_1 + \nu_2$. -/
@[expose] noncomputable def langlandsParam1 (π : HeckeWhittakerForm) : ℂ := -π.ν₁ + π.ν₂
/-- Evaluation formula for `HeckeWhittakerForm.langlandsParam1`. -/
@[simp, grind =] lemma langlandsParam1_apply (π : HeckeWhittakerForm) :
    π.langlandsParam1 = -π.ν₁ + π.ν₂ := rfl
/-- Third Langlands parameter $\alpha_2(\pi) = 2\nu_1 + \nu_2 - 1$. -/
@[expose] noncomputable def langlandsParam2 (π : HeckeWhittakerForm) : ℂ := 2 * π.ν₁ + π.ν₂ - 1
/-- Evaluation formula for `HeckeWhittakerForm.langlandsParam2`. -/
@[simp, grind =] lemma langlandsParam2_apply (π : HeckeWhittakerForm) :
    π.langlandsParam2 = 2 * π.ν₁ + π.ν₂ - 1 := rfl
/-- Indexed family of Langlands parameters $\alpha : \mathrm{Fin}\,3 \to \mathbb{C}$ of $\pi$. -/
@[expose] noncomputable def langlandsParam (π : HeckeWhittakerForm) : Fin 3 → ℂ
  | ⟨0, _⟩ => π.langlandsParam0 | ⟨1, _⟩ => π.langlandsParam1 | ⟨2, _⟩ => π.langlandsParam2
/-- Definitional equation for `HeckeWhittakerForm.langlandsParam`. -/
lemma langlandsParam_def (π : HeckeWhittakerForm) : π.langlandsParam = fun
    | ⟨0, _⟩ => π.langlandsParam0 | ⟨1, _⟩ => π.langlandsParam1 | ⟨2, _⟩ => π.langlandsParam2 := rfl
/-- Value of `HeckeWhittakerForm.langlandsParam` at index $0$. -/
@[simp, grind =] lemma langlandsParam_zero (π : HeckeWhittakerForm) :
    π.langlandsParam 0 = π.langlandsParam0 := rfl
/-- Value of `HeckeWhittakerForm.langlandsParam` at index $1$. -/
@[simp, grind =] lemma langlandsParam_one (π : HeckeWhittakerForm) :
    π.langlandsParam 1 = π.langlandsParam1 := rfl
/-- Value of `HeckeWhittakerForm.langlandsParam` at index $2$. -/
@[simp, grind =] lemma langlandsParam_two (π : HeckeWhittakerForm) :
    π.langlandsParam 2 = π.langlandsParam2 := rfl
/-- Action of $\sigma \in S_3$ on the Langlands parameters: $i \mapsto \alpha_{\sigma(i)}(\pi)$. -/
@[expose] noncomputable def permLanglandsParam (π : HeckeWhittakerForm) (σ : Equiv.Perm (Fin 3))
    (i : Fin 3) : ℂ := π.langlandsParam (σ i)
/-- Definitional equation for `HeckeWhittakerForm.permLanglandsParam`. -/
lemma permLanglandsParam_def (π : HeckeWhittakerForm) (σ : Equiv.Perm (Fin 3)) :
    π.permLanglandsParam σ = fun i ↦ π.langlandsParam (σ i) := rfl
/-- Pointwise evaluation formula for `HeckeWhittakerForm.permLanglandsParam`. -/
@[simp, grind =] lemma permLanglandsParam_apply (π : HeckeWhittakerForm) (σ : Equiv.Perm (Fin 3))
    (i : Fin 3) : π.permLanglandsParam σ i = π.langlandsParam (σ i) := rfl
/-- Trace-zero relation $\alpha_0(\pi) + \alpha_1(\pi) + \alpha_2(\pi) = 0$. -/
theorem add_langlandsParam (π : HeckeWhittakerForm) :
    π.langlandsParam0 + π.langlandsParam1 + π.langlandsParam2 = 0 := by
  rw [langlandsParam0_apply, langlandsParam1_apply, langlandsParam2_apply]; ring
/-- The sum of the Langlands parameters over $\mathrm{Fin}\,3$ vanishes. -/
theorem sum_langlandsParam (π : HeckeWhittakerForm) : ∑ i : Fin 3, π.langlandsParam i = 0 := by
  rw [Fin.sum_univ_three]; exact π.add_langlandsParam
/-- Weyl group $S_3$ invariance of the trace-zero relation. -/
theorem sum_permLanglandsParam (π : HeckeWhittakerForm) (σ : Equiv.Perm (Fin 3)) :
    ∑ i : Fin 3, π.permLanglandsParam σ i = 0 := by
  simp_rw [permLanglandsParam_apply]; rw [Equiv.sum_comp σ, π.sum_langlandsParam]
/-- Weyl group $S_3$ invariance of symmetric products over the Langlands parameters. -/
theorem prod_comp_permLanglandsParam {M : Type*} [CommMonoid M] (π : HeckeWhittakerForm)
    (σ : Equiv.Perm (Fin 3)) (f : ℂ → M) :
    ∏ i : Fin 3, f (π.permLanglandsParam σ i) = ∏ i : Fin 3, f (π.langlandsParam i) :=
  Equiv.prod_comp σ (fun i ↦ f (π.langlandsParam i))
/-- Linear inversion $\nu_1 = (\alpha_2(\pi) - \alpha_1(\pi) + 1) / 3$. -/
theorem ν₁_eq_of_langlandsParam (π : HeckeWhittakerForm) :
    π.ν₁ = (π.langlandsParam2 - π.langlandsParam1 + 1) / 3 := by
  rw [langlandsParam1_apply, langlandsParam2_apply]; ring
/-- Linear inversion $\nu_2 = (\alpha_1(\pi) - \alpha_0(\pi) + 1) / 3$. -/
theorem ν₂_eq_of_langlandsParam (π : HeckeWhittakerForm) :
    π.ν₂ = (π.langlandsParam1 - π.langlandsParam0 + 1) / 3 := by
  rw [langlandsParam0_apply, langlandsParam1_apply]; ring
/-- Contragredient dual Hecke–Whittaker form $\tilde{\pi}$. -/
@[expose, simps] def dual (π : HeckeWhittakerForm) : HeckeWhittakerForm :=
  ⟨dualAutomorphicWave π.waveFn,
    dualAutomorphicWave_left_invariant (Int.castRingHom ℝ) π.left_invariant,
    π.ν₂, π.ν₁, fun m n ↦ π.coeff n m⟩
/-- Contragredient duality `HeckeWhittakerForm.dual` is an involution. -/
@[simp] theorem dual_dual (π : HeckeWhittakerForm) : π.dual.dual = π := by
  ext g; exacts [congr_fun (dualAutomorphicWave_dualAutomorphicWave π.waveFn) g, rfl, rfl, rfl]
/-- Contragredient dual packaged as a self-inverse equivalence. -/
@[expose, simps] def dualEquiv : HeckeWhittakerForm ≃ HeckeWhittakerForm :=
  ⟨dual, dual, dual_dual, dual_dual⟩
/-- Contragredient dual action $\alpha_i(\tilde{\pi}) = -\alpha_{2 - i}(\pi)$. -/
theorem dual_langlandsParam (π : HeckeWhittakerForm) (i : Fin 3) :
    π.dual.langlandsParam i = -π.langlandsParam (Fin.rev i) := by
  fin_cases i <;>
    (dsimp [langlandsParam, langlandsParam0, langlandsParam1, langlandsParam2, dual, Fin.rev]; ring)
/-- Complex-conjugate Hecke–Whittaker form $\bar{\pi}$. -/
@[expose, simps] noncomputable def conj (π : HeckeWhittakerForm) : HeckeWhittakerForm :=
  ⟨fun g ↦ star (π.waveFn g), fun γ g ↦ congr_arg star (π.left_invariant γ g),
    star π.ν₁, star π.ν₂, fun m n ↦ star (π.coeff m n)⟩
/-- Complex conjugation `HeckeWhittakerForm.conj` is an involution. -/
@[simp] theorem conj_conj (π : HeckeWhittakerForm) : π.conj.conj = π := by ext <;> simp [conj]
/-- Complex conjugation packaged as a self-inverse equivalence. -/
@[expose, simps] noncomputable def conjEquiv : HeckeWhittakerForm ≃ HeckeWhittakerForm :=
  ⟨conj, conj, conj_conj, conj_conj⟩
/-- Duality and conjugation commute: $\widetilde{\bar{\pi}} = \overline{\tilde{\pi}}$. -/
theorem dual_conj (π : HeckeWhittakerForm) : π.conj.dual = π.dual.conj := by ext <;> rfl
/-- The equivalences `dualEquiv` and `conjEquiv` commute. -/
theorem dualEquiv_trans_conjEquiv : dualEquiv.trans conjEquiv = conjEquiv.trans dualEquiv := by
  ext π : 1; exact (π.dual_conj).symm
/-- Conjugation on Langlands parameters: $\alpha_i(\bar{\pi}) = \overline{\alpha_i(\pi)}$. -/
theorem conj_langlandsParam (π : HeckeWhittakerForm) (i : Fin 3) :
    π.conj.langlandsParam i = star (π.langlandsParam i) := by
  fin_cases i <;> simp [langlandsParam, langlandsParam0, langlandsParam1, langlandsParam2, conj]
/-- Complex conjugation preserves the real parts of the Langlands parameters. -/
@[simp] theorem re_conj_langlandsParam (π : HeckeWhittakerForm) (i : Fin 3) :
    (π.conj.langlandsParam i).re = (π.langlandsParam i).re := by
  rw [conj_langlandsParam, Complex.star_def, Complex.conj_re]
/-- Tempered unit witness ($f \equiv 1$, $\nu_1 = \nu_2 = 1/3$, $\lambda = \delta_{1, 1}$). -/
@[expose, simps] noncomputable def unit : HeckeWhittakerForm :=
  ⟨fun _ ↦ 1, fun _ _ ↦ rfl, 1 / 3, 1 / 3, fun m n ↦ if m = 1 ∧ n = 1 then 1 else 0⟩
/-- All Langlands parameters of `HeckeWhittakerForm.unit` vanish. -/
@[simp] theorem unit_langlandsParam (i : Fin 3) : unit.langlandsParam i = 0 := by
  fin_cases i <;> simp only [unit, Fin.zero_eta, langlandsParam_zero, langlandsParam0_apply,
    Fin.mk_one, langlandsParam_one, langlandsParam1_apply, Fin.reduceFinMk,
    langlandsParam_two, langlandsParam2_apply] <;> ring
/-- `HeckeWhittakerForm.unit` satisfies `HasWhittakerModeCoupling` with the zero radial kernel. -/
@[expose] instance instHasWhittakerModeCouplingUnit :
    unit.HasWhittakerModeCoupling (fun _ _ _ _ _ ↦ 0) where
  whittaker_eq {m₁ _} hm₁ _ g := by
    have hw : unit.waveFn = fun _ ↦ (1 : ℂ) := rfl
    rw [hw, whittakerFourierIntegral_const]; simp [Nat.pos_iff_ne_zero.mp hm₁]
/-- Positive witness for `HeckeWhittakerForm.HasWhittakerModeCoupling`. -/
theorem exists_hasWhittakerModeCoupling :
    ∃ (π : HeckeWhittakerForm) (radialW : ℂ → ℂ → ℕ → ℕ → SL(3, ℝ) → ℂ),
      π.HasWhittakerModeCoupling radialW := ⟨unit, fun _ _ _ _ _ ↦ 0, inferInstance⟩
/-- Negative witness for `HeckeWhittakerForm.HasWhittakerModeCoupling`. -/
theorem exists_not_hasWhittakerModeCoupling :
    ∃ (π : HeckeWhittakerForm) (radialW : ℂ → ℂ → ℕ → ℕ → SL(3, ℝ) → ℂ),
      ¬ π.HasWhittakerModeCoupling radialW := by
  refine ⟨unit, fun _ _ _ _ _ ↦ 1, fun h ↦ ?_⟩
  have heq := h.whittaker_eq (m₁ := 1) (m₂ := 1) le_rfl le_rfl 1
  have hw : unit.waveFn = fun _ ↦ (1 : ℂ) := rfl
  rw [hw, whittakerFourierIntegral_const] at heq; simp [unit] at heq
/-- Trivial zero witness with $f \equiv 0$, $\nu_1 = \nu_2 = 0$, and $\lambda \equiv 0$. -/
@[expose, simps] def zero : HeckeWhittakerForm :=
  ⟨fun _ ↦ 0, fun _ _ ↦ rfl, 0, 0, fun _ _ ↦ 0⟩
/-- The zeroth Langlands parameter of `HeckeWhittakerForm.zero` equals $1$. -/
theorem zero_langlandsParam_zero : zero.langlandsParam 0 = 1 := by simp
/-- `HeckeWhittakerForm` is nontrivial (`unit ≠ zero`). -/
@[expose] instance instNontrivial : Nontrivial HeckeWhittakerForm :=
  ⟨⟨unit, zero, fun h ↦ by have h1 := congr_fun₂ (congr_arg coeff h) 1 1; simp [unit, zero] at h1⟩⟩
end HeckeWhittakerForm

export HeckeWhittakerForm (HasWhittakerModeCoupling)
/-- Archimedean Jacquet–Shalika bound $|\mathrm{Re}(\alpha_i(\pi))| < 1/2$. -/
@[expose] def SatisfiesJacquetShalika (π : HeckeWhittakerForm) : Prop :=
  ∀ i : Fin 3, |(π.langlandsParam i).re| < 1 / 2
/-- Definitional equation for `PaperLib.AutomorphicForm.SatisfiesJacquetShalika`. -/
lemma satisfiesJacquetShalika_def (π : HeckeWhittakerForm) :
    SatisfiesJacquetShalika π = ∀ i : Fin 3, |(π.langlandsParam i).re| < 1 / 2 := rfl
/-- Characterization of `PaperLib.AutomorphicForm.SatisfiesJacquetShalika`. -/
@[grind =] lemma satisfiesJacquetShalika_iff (π : HeckeWhittakerForm) :
    SatisfiesJacquetShalika π ↔ ∀ i : Fin 3, |(π.langlandsParam i).re| < 1 / 2 := Iff.rfl
/-- Archimedean Ramanujan–Selberg bound $\mathrm{Re}(\alpha_i(\pi)) = 0$. -/
@[expose] def SatisfiesRamanujanSelberg (π : HeckeWhittakerForm) : Prop :=
  ∀ i : Fin 3, (π.langlandsParam i).re = 0
/-- Definitional equation for `PaperLib.AutomorphicForm.SatisfiesRamanujanSelberg`. -/
lemma satisfiesRamanujanSelberg_def (π : HeckeWhittakerForm) :
    SatisfiesRamanujanSelberg π = ∀ i : Fin 3, (π.langlandsParam i).re = 0 := rfl
/-- Characterization of `PaperLib.AutomorphicForm.SatisfiesRamanujanSelberg`. -/
@[grind =] lemma satisfiesRamanujanSelberg_iff (π : HeckeWhittakerForm) :
    SatisfiesRamanujanSelberg π ↔ ∀ i : Fin 3, (π.langlandsParam i).re = 0 := Iff.rfl
/-- Under `SatisfiesRamanujanSelberg`, $|\mathrm{Re}(\alpha_i(\pi))| < 1/2$. -/
theorem SatisfiesRamanujanSelberg.abs_re_langlandsParam_lt_half {π : HeckeWhittakerForm}
    (h : SatisfiesRamanujanSelberg π) (i : Fin 3) : |(π.langlandsParam i).re| < 1 / 2 := by
  rw [h i, abs_zero]; norm_num
/-- `SatisfiesRamanujanSelberg` implies `SatisfiesJacquetShalika`. -/
theorem SatisfiesRamanujanSelberg.satisfiesJacquetShalika {π : HeckeWhittakerForm}
    (h : SatisfiesRamanujanSelberg π) : SatisfiesJacquetShalika π :=
  fun i ↦ h.abs_re_langlandsParam_lt_half i
/-- Contragredient dual invariance of `SatisfiesJacquetShalika`. -/
theorem satisfiesJacquetShalika_dual_iff (π : HeckeWhittakerForm) :
    SatisfiesJacquetShalika π.dual ↔ SatisfiesJacquetShalika π := by
  refine ⟨fun h i ↦ ?_, fun h i ↦ ?_⟩
  · have hi := h (Fin.rev i)
    rwa [HeckeWhittakerForm.dual_langlandsParam, Fin.rev_rev, Complex.neg_re, abs_neg] at hi
  · rw [HeckeWhittakerForm.dual_langlandsParam, Complex.neg_re, abs_neg]; exact h (Fin.rev i)
/-- Contragredient dual invariance of `SatisfiesRamanujanSelberg`. -/
theorem satisfiesRamanujanSelberg_dual_iff (π : HeckeWhittakerForm) :
    SatisfiesRamanujanSelberg π.dual ↔ SatisfiesRamanujanSelberg π := by
  refine ⟨fun h i ↦ ?_, fun h i ↦ ?_⟩
  · have hi := h (Fin.rev i)
    rwa [HeckeWhittakerForm.dual_langlandsParam, Fin.rev_rev, Complex.neg_re, neg_eq_zero] at hi
  · rw [HeckeWhittakerForm.dual_langlandsParam, Complex.neg_re, neg_eq_zero]; exact h (Fin.rev i)
/-- Complex-conjugation invariance of `SatisfiesJacquetShalika`. -/
theorem satisfiesJacquetShalika_conj_iff (π : HeckeWhittakerForm) :
    SatisfiesJacquetShalika π.conj ↔ SatisfiesJacquetShalika π := by simp [SatisfiesJacquetShalika]
/-- Complex-conjugation invariance of `SatisfiesRamanujanSelberg`. -/
theorem satisfiesRamanujanSelberg_conj_iff (π : HeckeWhittakerForm) :
    SatisfiesRamanujanSelberg π.conj ↔ SatisfiesRamanujanSelberg π := by
  simp [SatisfiesRamanujanSelberg]
/-- Exact prime Hecke recurrence on $\pi$ for all $n_1, n_2 \in \mathbb{N}$ and prime $p$. -/
@[expose] def HasExactPrimeHeckeRecurrence (π : HeckeWhittakerForm) : Prop :=
  ∀ (n₁ n₂ : ℕ) {p : ℕ}, Nat.Prime p →
    π.coeff n₂ n₁ * π.coeff 1 p = π.coeff n₂ (p * n₁) +
      (if p ∣ n₁ then π.coeff (p * n₂) (n₁ / p) else 0) +
      (if p ∣ n₂ then π.coeff (n₂ / p) n₁ else 0)
/-- Definitional equation for `PaperLib.AutomorphicForm.HasExactPrimeHeckeRecurrence`. -/
lemma hasExactPrimeHeckeRecurrence_def (π : HeckeWhittakerForm) :
    HasExactPrimeHeckeRecurrence π =
      ∀ (n₁ n₂ : ℕ) {p : ℕ}, Nat.Prime p →
        π.coeff n₂ n₁ * π.coeff 1 p = π.coeff n₂ (p * n₁) +
          (if p ∣ n₁ then π.coeff (p * n₂) (n₁ / p) else 0) +
          (if p ∣ n₂ then π.coeff (n₂ / p) n₁ else 0) := rfl
/-- Characterization of `PaperLib.AutomorphicForm.HasExactPrimeHeckeRecurrence`. -/
@[grind =] lemma hasExactPrimeHeckeRecurrence_iff (π : HeckeWhittakerForm) :
    HasExactPrimeHeckeRecurrence π ↔
      ∀ (n₁ n₂ : ℕ) {p : ℕ}, Nat.Prime p →
        π.coeff n₂ n₁ * π.coeff 1 p = π.coeff n₂ (p * n₁) +
          (if p ∣ n₁ then π.coeff (p * n₂) (n₁ / p) else 0) +
          (if p ∣ n₂ then π.coeff (n₂ / p) n₁ else 0) := Iff.rfl
/-- `HasExactPrimeHeckeRecurrence` implies the divisibility-guarded prime Hecke norm bound. -/
theorem HasExactPrimeHeckeRecurrence.norm_coeff_mul_prime_le {π : HeckeWhittakerForm}
    (h : HasExactPrimeHeckeRecurrence π) (n₁ n₂ : ℕ) {p : ℕ} (hp : Nat.Prime p) :
    ‖π.coeff n₂ (p * n₁)‖ ≤ ‖π.coeff n₂ n₁‖ * ‖π.coeff 1 p‖ +
      (if p ∣ n₁ then ‖π.coeff (p * n₂) (n₁ / p)‖ else 0) +
      (if p ∣ n₂ then ‖π.coeff (n₂ / p) n₁‖ else 0) := by
  set t₁ : ℂ := if p ∣ n₁ then π.coeff (p * n₂) (n₁ / p) else 0
  set t₂ : ℂ := if p ∣ n₂ then π.coeff (n₂ / p) n₁ else 0
  have heq : π.coeff n₂ (p * n₁) = π.coeff n₂ n₁ * π.coeff 1 p - t₁ - t₂ := by
    have hrec := h n₁ n₂ hp; dsimp [t₁, t₂]; linear_combination -hrec
  have h1 := norm_sub_le (π.coeff n₂ n₁ * π.coeff 1 p - t₁) t₂
  have h2 := norm_sub_le (π.coeff n₂ n₁ * π.coeff 1 p) t₁
  rw [norm_mul] at h2
  have hn1 : ‖t₁‖ = if p ∣ n₁ then ‖π.coeff (p * n₂) (n₁ / p)‖ else 0 := by
    dsimp [t₁]; split_ifs <;> simp
  have hn2 : ‖t₂‖ = if p ∣ n₂ then ‖π.coeff (n₂ / p) n₁‖ else 0 := by
    dsimp [t₂]; split_ifs <;> simp
  rw [heq]; linarith
/-- Complex conjugation preserves `HasExactPrimeHeckeRecurrence`. -/
theorem hasExactPrimeHeckeRecurrence_conj_iff (π : HeckeWhittakerForm) :
    HasExactPrimeHeckeRecurrence π.conj ↔ HasExactPrimeHeckeRecurrence π := by
  refine ⟨fun h n₁ n₂ {p} hp ↦ ?_, fun h n₁ n₂ {p} hp ↦ ?_⟩ <;>
    simpa [HeckeWhittakerForm.conj, apply_ite star] using congr_arg star (h n₁ n₂ hp)
/-- `HeckeWhittakerForm.zero` satisfies `HasExactPrimeHeckeRecurrence`. -/
theorem hasExactPrimeHeckeRecurrence_zero :
    HasExactPrimeHeckeRecurrence HeckeWhittakerForm.zero := fun _ _ {_} _ ↦ by simp
/-- Positive witness for `HasExactPrimeHeckeRecurrence`. -/
theorem exists_hasExactPrimeHeckeRecurrence :
    ∃ π : HeckeWhittakerForm, HasExactPrimeHeckeRecurrence π :=
  ⟨HeckeWhittakerForm.zero, hasExactPrimeHeckeRecurrence_zero⟩
/-- Negative witness for `HasExactPrimeHeckeRecurrence`. -/
theorem exists_not_hasExactPrimeHeckeRecurrence :
    ∃ π : HeckeWhittakerForm, ¬ HasExactPrimeHeckeRecurrence π :=
  ⟨⟨fun _ ↦ 1, fun _ _ ↦ rfl, 0, 0, fun _ _ ↦ 1⟩, fun h ↦ by
    have h2 := h 0 0 Nat.prime_two; norm_num at h2⟩
/-- Mixin class characterizing a normalized $\mathrm{SL}_3(\mathbb{Z})$ Hecke–Maass cusp form. -/
class IsSL3HeckeMaassCuspForm (π : HeckeWhittakerForm) : Prop where
  /-- Normalization $\lambda(1, 1) = 1$. -/
  coeff_one_one : π.coeff 1 1 = 1
  /-- Vanishing $\lambda(0, m) = 0$ at $0$ in the first index. -/
  coeff_zero_left : ∀ m : ℕ, π.coeff 0 m = 0
  /-- Vanishing $\lambda(n, 0) = 0$ at $0$ in the second index. -/
  coeff_zero_right : ∀ n : ℕ, π.coeff n 0 = 0
  /-- Coprime multiplicativity $\lambda(m_1 m_2, n_1 n_2) = \lambda(m_1, n_1)\lambda(m_2, n_2)$
  whenever $\gcd(m_1 n_1, m_2 n_2) = 1$. -/
  coeff_mul_of_coprime : ∀ {m₁ n₁ m₂ n₂ : ℕ}, Nat.Coprime (m₁ * n₁) (m₂ * n₂) →
    π.coeff (m₁ * m₂) (n₁ * n₂) = π.coeff m₁ n₁ * π.coeff m₂ n₂
  /-- Divisibility-guarded prime Hecke norm bound for $\lambda(n_2, p n_1)$. -/
  norm_coeff_mul_prime_le : ∀ (n₁ n₂ : ℕ) {p : ℕ}, Nat.Prime p →
    ‖π.coeff n₂ (p * n₁)‖ ≤ ‖π.coeff n₂ n₁‖ * ‖π.coeff 1 p‖ +
      (if p ∣ n₁ then ‖π.coeff (p * n₂) (n₁ / p)‖ else 0) +
      (if p ∣ n₂ then ‖π.coeff (n₂ / p) n₁‖ else 0)
  /-- Archimedean Jacquet–Shalika bound $|\mathrm{Re}(\alpha_i(\pi))| < 1/2$. -/
  satisfiesJacquetShalika : SatisfiesJacquetShalika π
/-- Unpacked characterization of `PaperLib.AutomorphicForm.IsSL3HeckeMaassCuspForm`. -/
@[grind =] lemma isSL3HeckeMaassCuspForm_iff (π : HeckeWhittakerForm) :
    IsSL3HeckeMaassCuspForm π ↔
      π.coeff 1 1 = 1 ∧ (∀ m : ℕ, π.coeff 0 m = 0) ∧ (∀ n : ℕ, π.coeff n 0 = 0) ∧
        (∀ m₁ n₁ m₂ n₂ : ℕ, Nat.Coprime (m₁ * n₁) (m₂ * n₂) →
          π.coeff (m₁ * m₂) (n₁ * n₂) = π.coeff m₁ n₁ * π.coeff m₂ n₂) ∧
        (∀ n₁ n₂ p : ℕ, Nat.Prime p →
          ‖π.coeff n₂ (p * n₁)‖ ≤ ‖π.coeff n₂ n₁‖ * ‖π.coeff 1 p‖ +
            (if p ∣ n₁ then ‖π.coeff (p * n₂) (n₁ / p)‖ else 0) +
            (if p ∣ n₂ then ‖π.coeff (n₂ / p) n₁‖ else 0)) ∧
        (∀ i : Fin 3, |(π.langlandsParam i).re| < 1 / 2) :=
  ⟨fun h ↦ ⟨h.coeff_one_one, h.coeff_zero_left, h.coeff_zero_right,
    fun _ _ _ _ hcop ↦ h.coeff_mul_of_coprime hcop,
    fun n₁ n₂ _ hp ↦ h.norm_coeff_mul_prime_le n₁ n₂ hp, h.satisfiesJacquetShalika⟩,
   fun ⟨h11, h0l, h0r, hmul, hprime, hjs⟩ ↦
    ⟨h11, h0l, h0r, fun hcop ↦ hmul _ _ _ _ hcop, fun n₁ n₂ {p} hp ↦ hprime n₁ n₂ p hp, hjs⟩⟩

namespace IsSL3HeckeMaassCuspForm
variable {π : HeckeWhittakerForm}
/-- Coprime factorization $\lambda(m, n) = \lambda(m, 1)\lambda(1, n)$ when $\gcd(m, n) = 1$. -/
theorem coeff_eq_mul_of_coprime (h : IsSL3HeckeMaassCuspForm π) {m n : ℕ}
    (hcop : Nat.Coprime m n) : π.coeff m n = π.coeff m 1 * π.coeff 1 n := by
  simpa using h.coeff_mul_of_coprime (m₁ := m) (n₁ := 1) (m₂ := 1) (n₂ := n) (by simpa using hcop)
end IsSL3HeckeMaassCuspForm
/-- Complex conjugation preserves `IsSL3HeckeMaassCuspForm`. -/
theorem isSL3HeckeMaassCuspForm_conj {π : HeckeWhittakerForm}
    (hπ : IsSL3HeckeMaassCuspForm π) : IsSL3HeckeMaassCuspForm π.conj := by
  refine ⟨by simp [hπ.coeff_one_one], fun m ↦ by simp [hπ.coeff_zero_left m],
    fun n ↦ by simp [hπ.coeff_zero_right n], fun hcop ↦ by simp [hπ.coeff_mul_of_coprime hcop],
    fun n₁ n₂ _ hp ↦ ?_, fun i ↦ ?_⟩
  · simpa only [HeckeWhittakerForm.conj_coeff, norm_star] using hπ.norm_coeff_mul_prime_le n₁ n₂ hp
  · rw [HeckeWhittakerForm.re_conj_langlandsParam]; exact hπ.satisfiesJacquetShalika i
/-- `HeckeWhittakerForm.unit` satisfies `SatisfiesRamanujanSelberg`. -/
theorem satisfiesRamanujanSelberg_unit : SatisfiesRamanujanSelberg HeckeWhittakerForm.unit :=
  fun _ ↦ by simp
/-- `HeckeWhittakerForm.unit` satisfies `SatisfiesJacquetShalika`. -/
theorem satisfiesJacquetShalika_unit : SatisfiesJacquetShalika HeckeWhittakerForm.unit :=
  satisfiesRamanujanSelberg_unit.satisfiesJacquetShalika
/-- `HeckeWhittakerForm.unit` satisfies `IsSL3HeckeMaassCuspForm`. -/
@[expose] instance instIsSL3HeckeMaassCuspFormUnit :
    IsSL3HeckeMaassCuspForm HeckeWhittakerForm.unit where
  coeff_one_one := by simp [HeckeWhittakerForm.unit]
  coeff_zero_left _ := by simp [HeckeWhittakerForm.unit]
  coeff_zero_right _ := by simp [HeckeWhittakerForm.unit]
  coeff_mul_of_coprime {m₁ n₁ m₂ n₂} _ := by
    simp only [HeckeWhittakerForm.unit, mul_eq_one]
    by_cases hm₁ : m₁ = 1 <;> by_cases hn₁ : n₁ = 1 <;>
      by_cases hm₂ : m₂ = 1 <;> by_cases hn₂ : n₂ = 1 <;> simp [hm₁, hn₁, hm₂, hn₂]
  norm_coeff_mul_prime_le n₁ n₂ {p} hp := by
    have hp1 : p * n₁ ≠ 1 := fun hmul ↦ hp.ne_one (mul_eq_one.mp hmul).1
    simp only [HeckeWhittakerForm.unit, hp1, and_false, ↓reduceIte, norm_zero]
    have : 0 ≤ (if p ∣ n₁ then ‖HeckeWhittakerForm.unit.coeff (p * n₂) (n₁ / p)‖ else 0) := by
      split_ifs <;> positivity
    have : 0 ≤ (if p ∣ n₂ then ‖HeckeWhittakerForm.unit.coeff (n₂ / p) n₁‖ else 0) := by
      split_ifs <;> positivity
    positivity
  satisfiesJacquetShalika := satisfiesJacquetShalika_unit
/-- `HeckeWhittakerForm.zero` violates `SatisfiesJacquetShalika`. -/
theorem not_satisfiesJacquetShalika_zero : ¬ SatisfiesJacquetShalika HeckeWhittakerForm.zero := by
  intro h; have h0 := h 0
  rw [HeckeWhittakerForm.zero_langlandsParam_zero, Complex.one_re, abs_one] at h0; linarith
/-- `HeckeWhittakerForm.zero` violates `SatisfiesRamanujanSelberg`. -/
theorem not_satisfiesRamanujanSelberg_zero :
    ¬ SatisfiesRamanujanSelberg HeckeWhittakerForm.zero :=
  fun h ↦ not_satisfiesJacquetShalika_zero h.satisfiesJacquetShalika
/-- `HeckeWhittakerForm.zero` violates `IsSL3HeckeMaassCuspForm`. -/
theorem not_isSL3HeckeMaassCuspForm_zero : ¬ IsSL3HeckeMaassCuspForm HeckeWhittakerForm.zero :=
  fun h ↦ zero_ne_one h.coeff_one_one
/-- Positive witness for `SatisfiesJacquetShalika`. -/
theorem exists_satisfiesJacquetShalika : ∃ π : HeckeWhittakerForm, SatisfiesJacquetShalika π :=
  ⟨HeckeWhittakerForm.unit, satisfiesJacquetShalika_unit⟩
/-- Negative witness for `SatisfiesJacquetShalika`. -/
theorem exists_not_satisfiesJacquetShalika :
    ∃ π : HeckeWhittakerForm, ¬ SatisfiesJacquetShalika π :=
  ⟨HeckeWhittakerForm.zero, not_satisfiesJacquetShalika_zero⟩
/-- Positive witness for `SatisfiesRamanujanSelberg`. -/
theorem exists_satisfiesRamanujanSelberg : ∃ π : HeckeWhittakerForm, SatisfiesRamanujanSelberg π :=
  ⟨HeckeWhittakerForm.unit, satisfiesRamanujanSelberg_unit⟩
/-- Negative witness for `SatisfiesRamanujanSelberg`. -/
theorem exists_not_satisfiesRamanujanSelberg :
    ∃ π : HeckeWhittakerForm, ¬ SatisfiesRamanujanSelberg π :=
  ⟨HeckeWhittakerForm.zero, not_satisfiesRamanujanSelberg_zero⟩
/-- Positive witness for `IsSL3HeckeMaassCuspForm`. -/
theorem exists_isSL3HeckeMaassCuspForm : ∃ π : HeckeWhittakerForm, IsSL3HeckeMaassCuspForm π :=
  ⟨HeckeWhittakerForm.unit, inferInstance⟩
/-- Negative witness for `IsSL3HeckeMaassCuspForm`. -/
theorem exists_not_isSL3HeckeMaassCuspForm :
    ∃ π : HeckeWhittakerForm, ¬ IsSL3HeckeMaassCuspForm π :=
  ⟨HeckeWhittakerForm.zero, not_isSL3HeckeMaassCuspForm_zero⟩
end GL3HeckeCombinatorics

/-! ### 3. $\mathrm{GL}_3$ Rankin–Selberg Quadratic Sums and Ramanujan on Average -/

section GL3RamanujanOnAverage

/-- Weighted $\mathrm{GL}_3$ index set $\mathcal{I}(X) = \{(m, n) \ge 1 : m^2 n \le X\}$. -/
@[expose] def gl3WeightedIndexFinset (X : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.Icc 1 X) ×ˢ (Finset.Icc 1 X)).filter (fun p ↦ p.1 ^ 2 * p.2 ≤ X)
/-- Definitional equation for `PaperLib.AutomorphicForm.gl3WeightedIndexFinset`. -/
lemma gl3WeightedIndexFinset_def (X : ℕ) : gl3WeightedIndexFinset X =
    ((Finset.Icc 1 X) ×ˢ (Finset.Icc 1 X)).filter (fun p ↦ p.1 ^ 2 * p.2 ≤ X) := rfl
/-- Membership criterion $(m, n) \in \mathcal{I}(X) \iff 1 \le m \land 1 \le n \land m^2 n \le X$.
-/
@[grind =] lemma mem_gl3WeightedIndexFinset_iff {X m n : ℕ} :
    (m, n) ∈ gl3WeightedIndexFinset X ↔ 1 ≤ m ∧ 1 ≤ n ∧ m ^ 2 * n ≤ X := by
  simp only [gl3WeightedIndexFinset, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
  refine ⟨fun ⟨⟨⟨hm, _⟩, ⟨hn, _⟩⟩, hle⟩ ↦ ⟨hm, hn, hle⟩,
    fun ⟨hm, hn, hle⟩ ↦ ⟨⟨⟨hm, ?_⟩, ⟨hn, ?_⟩⟩, hle⟩⟩
  · exact (Nat.le_mul_of_pos_right m (Nat.mul_pos hm hn)).trans (by simpa [sq, mul_assoc] using hle)
  · exact (Nat.le_mul_of_pos_left n (Nat.pow_pos hm)).trans hle

namespace HeckeWhittakerForm

/-- Primal Rankin–Selberg quadratic sum $\Sigma_1(\pi, X)$. -/
@[expose] noncomputable def ramanujanSum (π : HeckeWhittakerForm) (X : ℕ) : ℝ :=
  ∑ p ∈ gl3WeightedIndexFinset X, ‖π.coeff p.1 p.2‖ ^ 2
/-- Definitional equation for `HeckeWhittakerForm.ramanujanSum`. -/
lemma ramanujanSum_def (π : HeckeWhittakerForm) (X : ℕ) :
    π.ramanujanSum X = ∑ p ∈ gl3WeightedIndexFinset X, ‖π.coeff p.1 p.2‖ ^ 2 := rfl
/-- The primal Rankin–Selberg sum vanishes at $X = 0$. -/
@[simp, grind =] lemma ramanujanSum_zero (π : HeckeWhittakerForm) : π.ramanujanSum 0 = 0 := by
  simp [ramanujanSum, gl3WeightedIndexFinset]
/-- Nonnegativity of `HeckeWhittakerForm.ramanujanSum`. -/
theorem ramanujanSum_nonneg (π : HeckeWhittakerForm) (X : ℕ) : 0 ≤ π.ramanujanSum X :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
/-- Dual Rankin–Selberg quadratic sum $\Sigma_2(\pi, X)$. -/
@[expose] noncomputable def dualRamanujanSum (π : HeckeWhittakerForm) (X : ℕ) : ℝ :=
  ∑ p ∈ gl3WeightedIndexFinset X, ‖π.coeff p.2 p.1‖ ^ 2
/-- Definitional equation for `HeckeWhittakerForm.dualRamanujanSum`. -/
lemma dualRamanujanSum_def (π : HeckeWhittakerForm) (X : ℕ) :
    π.dualRamanujanSum X = ∑ p ∈ gl3WeightedIndexFinset X, ‖π.coeff p.2 p.1‖ ^ 2 := rfl
/-- The dual Rankin–Selberg sum vanishes at $X = 0$. -/
@[simp, grind =] lemma dualRamanujanSum_zero (π : HeckeWhittakerForm) :
    π.dualRamanujanSum 0 = 0 := by simp [dualRamanujanSum, gl3WeightedIndexFinset]
/-- Duality $\Sigma_1(\tilde{\pi}, X) = \Sigma_2(\pi, X)$. -/
@[simp, grind =] theorem ramanujanSum_dual (π : HeckeWhittakerForm) (X : ℕ) :
    π.dual.ramanujanSum X = π.dualRamanujanSum X := rfl
/-- Duality $\Sigma_2(\tilde{\pi}, X) = \Sigma_1(\pi, X)$. -/
@[simp, grind =] theorem dualRamanujanSum_dual (π : HeckeWhittakerForm) (X : ℕ) :
    π.dual.dualRamanujanSum X = π.ramanujanSum X := rfl
/-- Growing witness $\lambda(m, n) = n^2$ violating `HasGL3RamanujanOnAverage`. -/
@[expose, simps] noncomputable def growing : HeckeWhittakerForm :=
  ⟨fun _ ↦ 0, fun _ _ ↦ rfl, 0, 0, fun _ n ↦ (n : ℂ) ^ 2⟩
/-- For $X \ge 1$, $\Sigma_1(\mathrm{unit}, X) = 1$. -/
theorem unit_ramanujanSum {X : ℕ} (hX : 1 ≤ X) : unit.ramanujanSum X = 1 := by
  rw [ramanujanSum_def, Finset.sum_eq_single (1, 1)]
  · simp [unit_coeff]
  · rintro ⟨m, n⟩ _ hp
    have hnot : ¬ (m = 1 ∧ n = 1) := by rintro ⟨rfl, rfl⟩; exact hp rfl
    simp [unit_coeff, hnot]
  · intro hnot; exact (hnot (mem_gl3WeightedIndexFinset_iff.mpr ⟨le_rfl, le_rfl, hX⟩)).elim
/-- For $X \ge 1$, $\Sigma_2(\mathrm{unit}, X) = 1$. -/
theorem unit_dualRamanujanSum {X : ℕ} (hX : 1 ≤ X) : unit.dualRamanujanSum X = 1 := by
  rw [show unit.dualRamanujanSum X = unit.ramanujanSum X from
    Finset.sum_congr rfl fun ⟨_, _⟩ _ ↦ by simp [unit_coeff, and_comm], unit_ramanujanSum hX]
/-- Single-index $L^2$ bound $\sum_{1 \le n \le X} \|\lambda(1, n)\|^2 \le \Sigma_1(\pi, X)$. -/
theorem sum_norm_coeff_one_sq_le_ramanujanSum (π : HeckeWhittakerForm) (X : ℕ) :
    ∑ n ∈ Finset.Icc 1 X, ‖π.coeff 1 n‖ ^ 2 ≤ π.ramanujanSum X := by
  rw [ramanujanSum_def]
  let emb : ℕ ↪ ℕ × ℕ := ⟨fun n ↦ (1, n), fun _ _ h ↦ (Prod.mk.inj h).2⟩
  have hsub : (Finset.Icc 1 X).map emb ⊆ gl3WeightedIndexFinset X := by
    intro p hp; rcases Finset.mem_map.mp hp with ⟨n, hn, rfl⟩; rw [Finset.mem_Icc] at hn
    exact mem_gl3WeightedIndexFinset_iff.mpr ⟨le_rfl, hn.1, by simpa [emb] using hn.2⟩
  calc ∑ n ∈ Finset.Icc 1 X, ‖π.coeff 1 n‖ ^ 2 =
      ∑ p ∈ (Finset.Icc 1 X).map emb, ‖π.coeff p.1 p.2‖ ^ 2 := by rw [Finset.sum_map]; rfl
    _ ≤ ∑ p ∈ gl3WeightedIndexFinset X, ‖π.coeff p.1 p.2‖ ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ sq_nonneg _
/-- Cauchy–Schwarz $L^1$ bound against $X^{1/2}\Sigma_1(\pi, X)^{1/2}$ for $X \ge 1$. -/
theorem sum_norm_coeff_one_le_rpow_ramanujanSum (π : HeckeWhittakerForm) {X : ℕ} (hX : 1 ≤ X) :
    ∑ n ∈ Finset.Icc 1 X, ‖π.coeff 1 n‖ ≤
      (X : ℝ) ^ (1 / 2 : ℝ) * (π.ramanujanSum X) ^ (1 / 2 : ℝ) := by
  have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast hX
  have hS_nn : 0 ≤ π.ramanujanSum X := π.ramanujanSum_nonneg X
  have hcard : (Finset.Icc 1 X).card = X := by rw [Nat.card_Icc]; omega
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.Icc 1 X) (fun n ↦ ‖π.coeff 1 n‖) (fun _ ↦ 1)
  simp only [mul_one, one_pow, Finset.sum_const, hcard, nsmul_eq_mul] at hcs
  have hx' : ((X : ℝ) ^ (1 / 2 : ℝ)) ^ 2 = (X : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hX_pos.le]; norm_num
  have hy' : ((π.ramanujanSum X) ^ (1 / 2 : ℝ)) ^ 2 = π.ramanujanSum X := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hS_nn]; norm_num
  refine le_of_pow_le_pow_left₀ (n := 2) (by decide)
    (mul_nonneg (Real.rpow_nonneg hX_pos.le _) (Real.rpow_nonneg hS_nn _)) ?_
  calc (∑ n ∈ Finset.Icc 1 X, ‖π.coeff 1 n‖) ^ 2 ≤
      (∑ n ∈ Finset.Icc 1 X, ‖π.coeff 1 n‖ ^ 2) * (X : ℝ) := hcs
    _ ≤ π.ramanujanSum X * (X : ℝ) :=
        mul_le_mul_of_nonneg_right (π.sum_norm_coeff_one_sq_le_ramanujanSum X) hX_pos.le
    _ = ((X : ℝ) ^ (1 / 2 : ℝ) * (π.ramanujanSum X) ^ (1 / 2 : ℝ)) ^ 2 := by
        rw [mul_pow, hx', hy', mul_comm]
/-- `Real.sqrt` Cauchy–Schwarz bound for $X \ge 1$. -/
theorem sum_norm_coeff_one_le_sqrt_ramanujanSum (π : HeckeWhittakerForm) {X : ℕ} (hX : 1 ≤ X) :
    ∑ n ∈ Finset.Icc 1 X, ‖π.coeff 1 n‖ ≤ Real.sqrt (X : ℝ) * Real.sqrt (π.ramanujanSum X) := by
  rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow]; exact π.sum_norm_coeff_one_le_rpow_ramanujanSum hX

end HeckeWhittakerForm
/-- $\mathrm{GL}_3$ Ramanujan-on-average bound $\Sigma_1, \Sigma_2 \le C X^{1+\varepsilon}$. -/
@[expose] def HasGL3RamanujanOnAverage (π : HeckeWhittakerForm) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 1 ≤ X →
    π.ramanujanSum X ≤ C * (X : ℝ) ^ (1 + ε) ∧ π.dualRamanujanSum X ≤ C * (X : ℝ) ^ (1 + ε)
/-- Definitional equation for `PaperLib.AutomorphicForm.HasGL3RamanujanOnAverage`. -/
lemma hasGL3RamanujanOnAverage_def (π : HeckeWhittakerForm) :
    HasGL3RamanujanOnAverage π =
      (∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 1 ≤ X →
        π.ramanujanSum X ≤ C * (X : ℝ) ^ (1 + ε) ∧
          π.dualRamanujanSum X ≤ C * (X : ℝ) ^ (1 + ε)) := rfl
/-- Characterization of `PaperLib.AutomorphicForm.HasGL3RamanujanOnAverage`. -/
@[grind =] lemma hasGL3RamanujanOnAverage_iff (π : HeckeWhittakerForm) :
    HasGL3RamanujanOnAverage π ↔ ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 1 ≤ X →
      π.ramanujanSum X ≤ C * (X : ℝ) ^ (1 + ε) ∧
      π.dualRamanujanSum X ≤ C * (X : ℝ) ^ (1 + ε) := Iff.rfl
/-- Contragredient duality preserves `HasGL3RamanujanOnAverage`. -/
theorem hasGL3RamanujanOnAverage_dual_iff (π : HeckeWhittakerForm) :
    HasGL3RamanujanOnAverage π.dual ↔ HasGL3RamanujanOnAverage π := by
  simp only [HasGL3RamanujanOnAverage, HeckeWhittakerForm.ramanujanSum_dual,
    HeckeWhittakerForm.dualRamanujanSum_dual, and_comm]
/-- Complex conjugation preserves `HasGL3RamanujanOnAverage`. -/
theorem hasGL3RamanujanOnAverage_conj_iff (π : HeckeWhittakerForm) :
    HasGL3RamanujanOnAverage π.conj ↔ HasGL3RamanujanOnAverage π := by
  simp [HasGL3RamanujanOnAverage, HeckeWhittakerForm.ramanujanSum,
    HeckeWhittakerForm.dualRamanujanSum]
/-- `HeckeWhittakerForm.unit` satisfies `HasGL3RamanujanOnAverage`. -/
theorem hasGL3RamanujanOnAverage_unit : HasGL3RamanujanOnAverage HeckeWhittakerForm.unit := by
  intro ε hε; refine ⟨1, one_pos, fun X hX ↦ ?_⟩
  rw [HeckeWhittakerForm.unit_ramanujanSum hX, HeckeWhittakerForm.unit_dualRamanujanSum hX, one_mul]
  exact ⟨Real.one_le_rpow (Nat.one_le_cast.mpr hX) (by linarith),
    Real.one_le_rpow (Nat.one_le_cast.mpr hX) (by linarith)⟩
/-- `HeckeWhittakerForm.growing` ($\lambda(m, n) = n^2$) violates `HasGL3RamanujanOnAverage`. -/
theorem not_hasGL3RamanujanOnAverage_growing :
    ¬ HasGL3RamanujanOnAverage HeckeWhittakerForm.growing := by
  intro h; rcases h 1 one_pos with ⟨C, _, hbound⟩
  let K : ℕ := Nat.ceil C + 1
  have hK1 : 1 ≤ K := by omega
  have hsingle : (K : ℝ) ^ 4 ≤ HeckeWhittakerForm.growing.ramanujanSum K := by
    have hs := Finset.single_le_sum
      (f := fun p : ℕ × ℕ ↦ ‖HeckeWhittakerForm.growing.coeff p.1 p.2‖ ^ 2) (fun _ _ ↦ sq_nonneg _)
      ((mem_gl3WeightedIndexFinset_iff (X := K)).mpr ⟨le_rfl, hK1, by simp⟩)
    have heval : ‖HeckeWhittakerForm.growing.coeff 1 K‖ ^ 2 = (K : ℝ) ^ 4 := by
      simp only [HeckeWhittakerForm.growing_coeff, norm_pow, Complex.norm_natCast]; ring
    rw [HeckeWhittakerForm.ramanujanSum_def]; linarith
  have hCK : HeckeWhittakerForm.growing.ramanujanSum K ≤ C * (K : ℝ) ^ 2 := by
    simpa only [show (1 : ℝ) + 1 = 2 by norm_num, Real.rpow_two] using (hbound K hK1).1
  have hK1R : (1 : ℝ) ≤ (K : ℝ) := Nat.one_le_cast.mpr hK1
  have hCle : C + 1 ≤ (K : ℝ) ^ 2 := by push_cast [K]; nlinarith [Nat.le_ceil C]
  nlinarith [show (K : ℝ) ^ 4 = (K : ℝ) ^ 2 * (K : ℝ) ^ 2 by ring,
    pow_pos (zero_lt_one.trans_le hK1R) 2]
/-- Positive witness for `HasGL3RamanujanOnAverage`. -/
theorem exists_hasGL3RamanujanOnAverage : ∃ π : HeckeWhittakerForm, HasGL3RamanujanOnAverage π :=
  ⟨HeckeWhittakerForm.unit, hasGL3RamanujanOnAverage_unit⟩
/-- Negative witness for `HasGL3RamanujanOnAverage`. -/
theorem exists_not_hasGL3RamanujanOnAverage :
    ∃ π : HeckeWhittakerForm, ¬ HasGL3RamanujanOnAverage π :=
  ⟨HeckeWhittakerForm.growing, not_hasGL3RamanujanOnAverage_growing⟩
/-- Uniform $L^1$, dyadic weighted, and individual bounds under `HasGL3RamanujanOnAverage`. -/
theorem HasGL3RamanujanOnAverage.exists_uniform_bounds {π : HeckeWhittakerForm}
    (h : HasGL3RamanujanOnAverage π) {ε : ℝ} (hε : 0 < ε) :
    ∃ C' : ℝ, 0 < C' ∧ ∀ X : ℕ, 1 ≤ X →
      (∑ n ∈ Finset.Icc 1 X, ‖π.coeff 1 n‖ ≤ C' * (X : ℝ) ^ (1 + ε / 2)) ∧
      (∑ n ∈ Finset.Ioc X (2 * X), (n : ℝ) ^ (-1 / 2 : ℝ) * ‖π.coeff 1 n‖ ≤
        C' * (X : ℝ) ^ (1 / 2 + ε / 2)) ∧
      (‖π.coeff 1 X‖ ≤ C' * (X : ℝ) ^ (1 / 2 + ε / 2)) := by
  rcases h ε hε with ⟨C, hC, hbound⟩
  let C' : ℝ := C ^ (1 / 2 : ℝ) * (2 : ℝ) ^ (1 + ε / 2)
  have hC12_pos : 0 < C ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hC _
  have hC_le_C' : C ^ (1 / 2 : ℝ) ≤ C' :=
    le_mul_of_one_le_right hC12_pos.le (Real.one_le_rpow (by norm_num) (by linarith))
  refine ⟨C', mul_pos hC12_pos (Real.rpow_pos_of_pos two_pos _), fun X hX ↦ ?_⟩
  have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast hX
  have hL1_aux (Y : ℕ) (hY : 1 ≤ Y) :
      ∑ n ∈ Finset.Icc 1 Y, ‖π.coeff 1 n‖ ≤ C ^ (1 / 2 : ℝ) * (Y : ℝ) ^ (1 + ε / 2) := by
    have hY_pos : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast hY
    calc ∑ n ∈ Finset.Icc 1 Y, ‖π.coeff 1 n‖
        ≤ (Y : ℝ) ^ (1 / 2 : ℝ) * (π.ramanujanSum Y) ^ (1 / 2 : ℝ) :=
          π.sum_norm_coeff_one_le_rpow_ramanujanSum hY
      _ ≤ (Y : ℝ) ^ (1 / 2 : ℝ) * (C * (Y : ℝ) ^ (1 + ε)) ^ (1 / 2 : ℝ) :=
          mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow (π.ramanujanSum_nonneg Y) (hbound Y hY).1 (by norm_num))
            (Real.rpow_nonneg hY_pos.le _)
      _ = C ^ (1 / 2 : ℝ) * ((Y : ℝ) ^ (1 / 2 : ℝ) * ((Y : ℝ) ^ (1 + ε)) ^ (1 / 2 : ℝ)) := by
          rw [Real.mul_rpow hC.le (Real.rpow_nonneg hY_pos.le _)]; ring
      _ = C ^ (1 / 2 : ℝ) * (Y : ℝ) ^ (1 + ε / 2) := by
          rw [← Real.rpow_mul hY_pos.le, ← Real.rpow_add hY_pos]; ring_nf
  have h1 : ∑ n ∈ Finset.Icc 1 X, ‖π.coeff 1 n‖ ≤ C' * (X : ℝ) ^ (1 + ε / 2) :=
    (hL1_aux X hX).trans (mul_le_mul_of_nonneg_right hC_le_C' (Real.rpow_nonneg hX_pos.le _))
  have h2 : ∑ n ∈ Finset.Ioc X (2 * X), (n : ℝ) ^ (-1 / 2 : ℝ) * ‖π.coeff 1 n‖ ≤
      C' * (X : ℝ) ^ (1 / 2 + ε / 2) := by
    have hterm : ∀ n ∈ Finset.Ioc X (2 * X),
        (n : ℝ) ^ (-1 / 2 : ℝ) * ‖π.coeff 1 n‖ ≤ (X : ℝ) ^ (-1 / 2 : ℝ) * ‖π.coeff 1 n‖ :=
      fun n hn ↦ mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_nonpos hX_pos
        (Nat.cast_le.mpr (Finset.mem_Ioc.mp hn).1.le) (by norm_num)) (norm_nonneg _)
    have hsub : Finset.Ioc X (2 * X) ⊆ Finset.Icc 1 (2 * X) := fun n hn ↦
      Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Ioc.mp hn).1; omega, (Finset.mem_Ioc.mp hn).2⟩
    calc ∑ n ∈ Finset.Ioc X (2 * X), (n : ℝ) ^ (-1 / 2 : ℝ) * ‖π.coeff 1 n‖
        ≤ ∑ n ∈ Finset.Ioc X (2 * X), (X : ℝ) ^ (-1 / 2 : ℝ) * ‖π.coeff 1 n‖ :=
          Finset.sum_le_sum hterm
      _ ≤ ∑ n ∈ Finset.Icc 1 (2 * X), (X : ℝ) ^ (-1 / 2 : ℝ) * ‖π.coeff 1 n‖ :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub
            (fun _ _ _ ↦ mul_nonneg (Real.rpow_nonneg hX_pos.le _) (norm_nonneg _))
      _ = (X : ℝ) ^ (-1 / 2 : ℝ) * ∑ n ∈ Finset.Icc 1 (2 * X), ‖π.coeff 1 n‖ :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ (X : ℝ) ^ (-1 / 2 : ℝ) * (C ^ (1 / 2 : ℝ) * ((2 * X : ℕ) : ℝ) ^ (1 + ε / 2)) :=
          mul_le_mul_of_nonneg_left (hL1_aux (2 * X) (by omega)) (Real.rpow_nonneg hX_pos.le _)
      _ = C' * ((X : ℝ) ^ (-1 / 2 : ℝ) * (X : ℝ) ^ (1 + ε / 2)) := by
          dsimp [C']; rw [Nat.cast_mul, Nat.cast_ofNat, Real.mul_rpow two_pos.le hX_pos.le]; ring
      _ = C' * (X : ℝ) ^ (1 / 2 + ε / 2) := by rw [← Real.rpow_add hX_pos]; ring_nf
  have h3 : ‖π.coeff 1 X‖ ≤ C' * (X : ℝ) ^ (1 / 2 + ε / 2) := by
    have hsingle : ‖π.coeff 1 X‖ ^ 2 ≤ π.ramanujanSum X :=
      Finset.single_le_sum (f := fun p : ℕ × ℕ ↦ ‖π.coeff p.1 p.2‖ ^ 2)
        (fun _ _ ↦ sq_nonneg _) (mem_gl3WeightedIndexFinset_iff.mpr ⟨le_rfl, hX, by simp⟩)
    have hC' : (C ^ (1 / 2 : ℝ)) ^ 2 = C := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hC.le]; norm_num
    have hX' : ((X : ℝ) ^ (1 / 2 + ε / 2)) ^ 2 = (X : ℝ) ^ (1 + ε) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hX_pos.le]; congr 1; push_cast; ring
    have hpt : ‖π.coeff 1 X‖ ≤ C ^ (1 / 2 : ℝ) * (X : ℝ) ^ (1 / 2 + ε / 2) := by
      refine le_of_pow_le_pow_left₀ (n := 2) (by decide)
        (mul_nonneg hC12_pos.le (Real.rpow_nonneg hX_pos.le _)) ?_
      calc ‖π.coeff 1 X‖ ^ 2 ≤ C * (X : ℝ) ^ (1 + ε) := hsingle.trans (hbound X hX).1
        _ = (C ^ (1 / 2 : ℝ) * (X : ℝ) ^ (1 / 2 + ε / 2)) ^ 2 := by rw [mul_pow, hC', hX']
    exact hpt.trans (mul_le_mul_of_nonneg_right hC_le_C' (Real.rpow_nonneg hX_pos.le _))
  exact ⟨h1, h2, h3⟩
/-- Unpacked uniform $L^1$ bound under `HasGL3RamanujanOnAverage`. -/
theorem HasGL3RamanujanOnAverage.exists_sum_norm_coeff_one_le {π : HeckeWhittakerForm}
    (h : HasGL3RamanujanOnAverage π) {ε : ℝ} (hε : 0 < ε) :
    ∃ C' : ℝ, 0 < C' ∧ ∀ X : ℕ, 1 ≤ X →
      ∑ n ∈ Finset.Icc 1 X, ‖π.coeff 1 n‖ ≤ C' * (X : ℝ) ^ (1 + ε / 2) := by
  rcases h.exists_uniform_bounds hε with ⟨C', hC', hb⟩; exact ⟨C', hC', fun X hX ↦ (hb X hX).1⟩
/-- Unpacked dyadic weighted bound under `HasGL3RamanujanOnAverage`. -/
theorem HasGL3RamanujanOnAverage.exists_dyadic_weighted_sum_le {π : HeckeWhittakerForm}
    (h : HasGL3RamanujanOnAverage π) {ε : ℝ} (hε : 0 < ε) :
    ∃ C' : ℝ, 0 < C' ∧ ∀ X : ℕ, 1 ≤ X →
      ∑ n ∈ Finset.Ioc X (2 * X), (n : ℝ) ^ (-1 / 2 : ℝ) * ‖π.coeff 1 n‖ ≤
        C' * (X : ℝ) ^ (1 / 2 + ε / 2) := by
  rcases h.exists_uniform_bounds hε with ⟨C', hC', hb⟩; exact ⟨C', hC', fun X hX ↦ (hb X hX).2.1⟩
/-- Unpacked individual coefficient bound under `HasGL3RamanujanOnAverage`. -/
theorem HasGL3RamanujanOnAverage.exists_norm_coeff_one_le {π : HeckeWhittakerForm}
    (h : HasGL3RamanujanOnAverage π) {ε : ℝ} (hε : 0 < ε) :
    ∃ C' : ℝ, 0 < C' ∧ ∀ X : ℕ, 1 ≤ X →
      ‖π.coeff 1 X‖ ≤ C' * (X : ℝ) ^ (1 / 2 + ε / 2) := by
  rcases h.exists_uniform_bounds hε with ⟨C', hC', hb⟩; exact ⟨C', hC', fun X hX ↦ (hb X hX).2.2⟩
end GL3RamanujanOnAverage
end PaperLib.AutomorphicForm
