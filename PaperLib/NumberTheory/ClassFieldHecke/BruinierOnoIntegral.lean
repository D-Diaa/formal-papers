module

public import PaperLib.NumberTheory.ClassFieldHecke.BruinierOnoAction
public import PaperLib.NumberTheory.ClassFieldHecke.ModularPolyIntegral

import Mathlib.LinearAlgebra.Matrix.FixedDetMatrices
import Mathlib.NumberTheory.ModularForms.EisensteinSeries.E2.MDifferentiable
import Mathlib.NumberTheory.ModularForms.EisensteinSeries.E2.Transform
import Mathlib.NumberTheory.ModularForms.SlashActions
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-!
# Algebraic Integrality of Bruinier–Ono Singular Moduli

Pure-proof under standard Lean axioms of Part 1c of the Bruinier–Ono partition-trace theorem:
for every $n \ge 1$ and every level-$6$ quadratic form $Q = [a, b, c]$ satisfying
`IsBruinierOnoForm n Q` with upper half-plane root $\tau_Q = (-b + i\sqrt{24n - 1}) / (2a)$,
the scaled singular modulus
$$
  (24n - 1)\,\mathcal{P}(\tau_Q)
$$
is an algebraic integer (`IsIntegral ℤ`).

## Proof Structure

1. **All upper-triangular representatives `UpperTriMat D`**: left-$\mathrm{SL}_2(\mathbb{Z})$
   Hermite normal form for *all* (not necessarily primitive) $2 \times 2$ integer matrices of
   determinant $D > 0$, together with the right-multiplication bijection
   `upperTriMatRightEquiv : UpperTriMat D ≃ UpperTriMat D`.
2. **CM integrality of $j$**: `isIntegral_j_of_quad_root` deduces `IsIntegral ℤ (j τ)` for every
   CM point $\tau \in \mathbb{H}$ solving $A\tau^2 + B\tau + C = 0$ ($A > 0$, $B^2 - 4AC < 0$) by
   constructing an explicit primitive fixing matrix $M_t = \begin{pmatrix} t & -c_0 \\ a_0 &
   t + b_0 \end{pmatrix}$ of non-square positive determinant and applying
   `isIntegral_j_of_fixed_primMat`.
3. **Holomorphic modular family `bruinierOnoIntFn`**: for $D = 24n - 1$ and
   $T = \begin{pmatrix} a_T & b_T \\ 0 & d_T \end{pmatrix} \in \mathrm{UpperTriMat}\,D$,
   $$
     F_T(z) := -D\,(DG)(z) - \frac{D\,E_2(z) + a_T^2\,E_2(T \cdot z)}{12}\,G(z).
   $$
   Under any $g \in \mathrm{SL}_2(\mathbb{Z})$ with $T \cdot g = \mu \cdot T'$, the weight-$2$
   quasi-modular defects of $E_2$ cancel the weight-$-2$ derivative defect of $D(G)$ identically.
   On the $12$ right cosets of $\Gamma_0(6) \backslash \mathrm{SL}_2(\mathbb{Z})$ crossed with
   `UpperTriMat D`, the monic polynomial $\Phi_D(z) = \prod_{i, T} (X - F_T(R_i z))$ is
   holomorphic, $\mathrm{SL}_2(\mathbb{Z})$-invariant, and has fractional $q$-expansions of level
   $6D$ with algebraic-integer coefficients (since $a_T \mid 24n - 1 \implies 12 \mid (D + a_T^2)$).
4. **CM evaluation & integrality**: for $M_Q = \begin{pmatrix} b & 2c \\ -2a & -b \end{pmatrix}$
   of determinant $D = 24n - 1$ fixing $\tau_Q$ with $\mathrm{denom}(M_Q, \tau_Q) =
   -i\sqrt{D}$, writing $M_Q = \gamma_0 T_0$ yields $D\,E_2^*(\tau_Q) + a_{T_0}^2 E_2^*(T_0
   \tau_Q) = 0$, hence $F_{T_0}(\tau_Q) = D\,\mathcal{P}(\tau_Q)$. Applying
   `isIntegral_of_eval_poly_eq_zero` to $\Phi_D$ proves `isIntegral_bruinierOnoP_root` and
   `isIntegral_bruinierOnoPClass`.
-/

public section

open Filter Finset Polynomial Topology UpperHalfPlane
open scoped ArithmeticFunction.sigma BigOperators Manifold MatrixGroups ModularForm

local notation "𝕢" => Function.Periodic.qParam

namespace TauCeti

/-! ### 1. Upper-Triangular Integer Matrices of Fixed Positive Determinant -/

section UpperTriMatSection

/-- Canonical upper-triangular integer matrices $\begin{pmatrix} a & b \\ 0 & d \end{pmatrix}$
of determinant $m$ with $a, d > 0$ and $0 \le b < d$ (not necessarily primitive). -/
@[ext]
structure UpperTriMat (m : ℕ) where
  /-- Upper-left entry $a > 0$. -/
  a : ℕ
  /-- Upper-right entry $0 \le b < d$. -/
  b : ℕ
  /-- Lower-right entry $d > 0$. -/
  d : ℕ
  /-- Determinant relation $a \cdot d = m$. -/
  mul_eq : a * d = m
  /-- Positivity of $a$. -/
  a_pos : 0 < a
  /-- Positivity of $d$. -/
  d_pos : 0 < d
  /-- Reduced upper-right entry $b < d$. -/
  b_lt : b < d

/-- The $2 \times 2$ integer matrix $\begin{pmatrix} a & b \\ 0 & d \end{pmatrix}$. -/
def UpperTriMat.toMatrix {m : ℕ} (T : UpperTriMat m) : Matrix (Fin 2) (Fin 2) ℤ :=
  !![(T.a : ℤ), (T.b : ℤ); 0, (T.d : ℤ)]

@[simp] theorem UpperTriMat.toMatrix_eq {m : ℕ} (T : UpperTriMat m) :
    T.toMatrix = !![(T.a : ℤ), (T.b : ℤ); 0, (T.d : ℤ)] := by
  rfl

theorem UpperTriMat.det_toMatrix {m : ℕ} (T : UpperTriMat m) :
    T.toMatrix.det = (m : ℤ) := by
  rw [UpperTriMat.toMatrix_eq, Matrix.det_fin_two_of]
  simp only [mul_zero, sub_zero]
  exact_mod_cast T.mul_eq

theorem UpperTriMat.det_toMatrix_pos {m : ℕ} (hm : 0 < m) (T : UpperTriMat m) :
    0 < T.toMatrix.det := by
  rw [T.det_toMatrix]; exact_mod_cast hm

/-- `DecidableEq` on `UpperTriMat m` via its three natural-number entries. -/
instance instDecidableEqUpperTriMat (m : ℕ) : DecidableEq (UpperTriMat m) := fun T₁ T₂ ↦
  decidable_of_iff (T₁.a = T₂.a ∧ T₁.b = T₂.b ∧ T₁.d = T₂.d)
    ⟨fun ⟨ha, hb, hd⟩ ↦ UpperTriMat.ext ha hb hd, fun h ↦ h ▸ ⟨rfl, rfl, rfl⟩⟩

/-- `Fintype` instance on `UpperTriMat m`. -/
noncomputable instance instFintypeUpperTriMat (m : ℕ) : Fintype (UpperTriMat m) := by
  let f : UpperTriMat m → Fin (m + 1) × Fin (m + 1) × Fin (m + 1) := fun T ↦
    (⟨T.a, Nat.lt_succ_of_le (by have := T.mul_eq; have := T.d_pos; nlinarith)⟩,
     ⟨T.b, Nat.lt_succ_of_le (by have := T.mul_eq; have := T.a_pos; have := T.b_lt; nlinarith)⟩,
     ⟨T.d, Nat.lt_succ_of_le (by have := T.mul_eq; have := T.a_pos; nlinarith)⟩)
  have hf : Function.Injective f := fun T₁ T₂ h ↦
    UpperTriMat.ext (congrArg (fun x ↦ x.1.1) h) (congrArg (fun x ↦ x.2.1.1) h)
      (congrArg (fun x ↦ x.2.2.1) h)
  exact Fintype.ofInjective f hf

private lemma exists_SL2Z_mul_upperTri_raw {m : ℕ} (hm : 0 < m) (M : Matrix (Fin 2) (Fin 2) ℤ)
    (hdet : M.det = (m : ℤ)) :
    ∃ (γ : SL(2, ℤ)) (T : UpperTriMat m), M = (γ : Matrix (Fin 2) (Fin 2) ℤ) * T.toMatrix := by
  let A : _root_.FixedDetMatrix (Fin 2) ℤ (m : ℤ) := ⟨M, hdet⟩
  suffices h : ∃ (γ : SL(2, ℤ)) (T : UpperTriMat m),
      A.1 = (γ : Matrix (Fin 2) (Fin 2) ℤ) * T.toMatrix from h
  induction A using FixedDetMatrices.induction_on (Int.natCast_ne_zero.mpr hm.ne') with
  | h0 B h10 h00 h01 hlt =>
    have hdetB : B.1 0 0 * B.1 1 1 = (m : ℤ) := by
      have h := B.2; rw [Matrix.det_fin_two, h10, mul_zero, sub_zero] at h; exact h
    have h11 : 0 < B.1 1 1 := by
      by_contra hle; push Not at hle
      have hmul : B.1 0 0 * B.1 1 1 ≤ 0 := mul_nonpos_of_nonneg_of_nonpos h00.le hle
      omega
    have hblt : B.1 0 1 < B.1 1 1 := by
      rw [abs_of_nonneg h01, abs_of_pos h11] at hlt; exact hlt
    have hmulNat : (B.1 0 0).toNat * (B.1 1 1).toNat = m := by
      have ha' : ((B.1 0 0).toNat : ℤ) = B.1 0 0 := Int.toNat_of_nonneg h00.le
      have hd' : ((B.1 1 1).toNat : ℤ) = B.1 1 1 := Int.toNat_of_nonneg h11.le
      exact_mod_cast (show ((B.1 0 0).toNat : ℤ) * ((B.1 1 1).toNat : ℤ) = (m : ℤ) by
        rw [ha', hd']; exact hdetB)
    refine ⟨1, ⟨(B.1 0 0).toNat, (B.1 0 1).toNat, (B.1 1 1).toNat, hmulNat, by omega, by omega,
      by omega⟩, ?_⟩
    rw [Matrix.SpecialLinearGroup.coe_one, Matrix.one_mul, UpperTriMat.toMatrix_eq]
    ext i j; fin_cases i <;> fin_cases j <;> simp [h10, h00.le, h01, h11.le]
  | hS B ih =>
    rcases ih with ⟨γ, T, hB⟩
    refine ⟨ModularGroup.S * γ, T, ?_⟩
    change (ModularGroup.S : Matrix (Fin 2) (Fin 2) ℤ) * B.1 = _
    rw [hB, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_assoc]
  | hT B ih =>
    rcases ih with ⟨γ, T, hB⟩
    refine ⟨ModularGroup.T * γ, T, ?_⟩
    change (ModularGroup.T : Matrix (Fin 2) (Fin 2) ℤ) * B.1 = _
    rw [hB, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_assoc]

/-- Left-$\mathrm{SL}_2(\mathbb{Z})$ Hermite normal form for all $2 \times 2$ integer matrices
of determinant $m > 0$. -/
theorem existsUnique_SL2Z_mul_upperTriMat {m : ℕ} (hm : 0 < m) (M : Matrix (Fin 2) (Fin 2) ℤ)
    (hdet : M.det = (m : ℤ)) :
    ∃! T : UpperTriMat m,
      ∃ γ : SL(2, ℤ), M = (γ : Matrix (Fin 2) (Fin 2) ℤ) * T.toMatrix := by
  obtain ⟨γ, T, hMT⟩ := exists_SL2Z_mul_upperTri_raw hm M hdet
  refine ⟨T, ⟨γ, hMT⟩, fun T' ⟨γ', hMT'⟩ ↦ ?_⟩
  let u : SL(2, ℤ) := γ⁻¹ * γ'
  have hu : (u : Matrix (Fin 2) (Fin 2) ℤ) * T'.toMatrix = T.toMatrix := by
    change ((γ⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) *
        (γ' : Matrix (Fin 2) (Fin 2) ℤ) * T'.toMatrix = T.toMatrix
    rw [Matrix.mul_assoc, ← hMT', hMT, ← Matrix.mul_assoc, ← Matrix.SpecialLinearGroup.coe_mul,
      inv_mul_cancel, Matrix.SpecialLinearGroup.coe_one, Matrix.one_mul]
  have hu10 : u 1 0 = 0 := by
    have h := congrFun (congrFun hu 1) 0
    simp only [Matrix.mul_apply, Fin.sum_univ_two, UpperTriMat.toMatrix_eq, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, add_zero] at h
    exact (mul_eq_zero.mp h).resolve_right (Int.natCast_ne_zero.mpr T'.a_pos.ne')
  have hdetu : u 0 0 * u 1 1 = 1 := by
    have h := u.2; rw [Matrix.det_fin_two, hu10, mul_zero, sub_zero] at h; exact h
  have hu00_pos : 0 < u 0 0 := by
    have h := congrFun (congrFun hu 0) 0
    simp only [Matrix.mul_apply, Fin.sum_univ_two, UpperTriMat.toMatrix_eq, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, add_zero] at h
    have ha : (0 : ℤ) < (T.a : ℤ) := Int.natCast_pos.mpr T.a_pos
    have ha' : (0 : ℤ) < (T'.a : ℤ) := Int.natCast_pos.mpr T'.a_pos
    nlinarith
  have hu00 : u 0 0 = 1 := by
    have hd : u 0 0 ∣ 1 := ⟨u 1 1, hdetu.symm⟩
    have := Int.isUnit_iff.mp (isUnit_of_dvd_one hd)
    omega
  have hu11 : u 1 1 = 1 := by rw [hu00, one_mul] at hdetu; exact hdetu
  have ha_eq : T'.a = T.a := by
    have h := congrFun (congrFun hu 0) 0
    simp only [Matrix.mul_apply, Fin.sum_univ_two, UpperTriMat.toMatrix_eq, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, hu00, one_mul, mul_zero, add_zero] at h
    exact_mod_cast h
  have hd_eq : T'.d = T.d := by
    have h := congrFun (congrFun hu 1) 1
    simp only [Matrix.mul_apply, Fin.sum_univ_two, UpperTriMat.toMatrix_eq, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, hu10, zero_mul, zero_add, hu11, one_mul] at h
    exact_mod_cast h
  have hb_eq : T'.b = T.b := by
    have h := congrFun (congrFun hu 0) 1
    simp only [Matrix.mul_apply, Fin.sum_univ_two, UpperTriMat.toMatrix_eq, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, hu00, one_mul] at h
    have h1 : (T'.b : ℤ) + u 0 1 * (T'.d : ℤ) = (T.b : ℤ) := h
    have hlt1 : (T'.b : ℤ) < (T'.d : ℤ) := Int.ofNat_lt.mpr T'.b_lt
    have hlt2 : (T.b : ℤ) < (T'.d : ℤ) := hd_eq ▸ Int.ofNat_lt.mpr T.b_lt
    have hu01 : u 0 1 = 0 := by nlinarith
    rw [hu01, zero_mul, add_zero] at h1
    exact_mod_cast h1
  exact UpperTriMat.ext ha_eq hb_eq hd_eq

/-- Unique canonical upper-triangular representative of a determinant-$m$ integer matrix. -/
noncomputable def upperTriMatOfMatrix {m : ℕ} (hm : 0 < m) (M : Matrix (Fin 2) (Fin 2) ℤ)
    (hdet : M.det = (m : ℤ)) : UpperTriMat m :=
  (existsUnique_SL2Z_mul_upperTriMat hm M hdet).choose

theorem exists_SL2Z_mul_upperTriMatOfMatrix {m : ℕ} (hm : 0 < m) (M : Matrix (Fin 2) (Fin 2) ℤ)
    (hdet : M.det = (m : ℤ)) :
    ∃ γ : SL(2, ℤ),
      M = (γ : Matrix (Fin 2) (Fin 2) ℤ) * (upperTriMatOfMatrix hm M hdet).toMatrix :=
  (existsUnique_SL2Z_mul_upperTriMat hm M hdet).choose_spec.1

theorem eq_upperTriMatOfMatrix {m : ℕ} (hm : 0 < m) {M : Matrix (Fin 2) (Fin 2) ℤ}
    (hdet : M.det = (m : ℤ)) {T : UpperTriMat m} {γ : SL(2, ℤ)}
    (h : M = (γ : Matrix (Fin 2) (Fin 2) ℤ) * T.toMatrix) :
    T = upperTriMatOfMatrix hm M hdet :=
  (existsUnique_SL2Z_mul_upperTriMat hm M hdet).choose_spec.2 T ⟨γ, h⟩

private lemma det_upperTriMat_mul_SL {m : ℕ} (T : UpperTriMat m) (g : SL(2, ℤ)) :
    (T.toMatrix * (g : Matrix (Fin 2) (Fin 2) ℤ)).det = (m : ℤ) := by
  rw [Matrix.det_mul, T.det_toMatrix, g.2, mul_one]

/-- Right-multiplication permutation of `UpperTriMat m` induced by
$g \in \mathrm{SL}_2(\mathbb{Z})$. -/
noncomputable def upperTriMatRightEquiv {m : ℕ} (hm : 0 < m) (g : SL(2, ℤ)) :
    UpperTriMat m ≃ UpperTriMat m where
  toFun T := upperTriMatOfMatrix hm (T.toMatrix * g) (det_upperTriMat_mul_SL T g)
  invFun T := upperTriMatOfMatrix hm (T.toMatrix * g⁻¹) (det_upperTriMat_mul_SL T g⁻¹)
  left_inv T := by
    let T₁ := upperTriMatOfMatrix hm (T.toMatrix * g) (det_upperTriMat_mul_SL T g)
    let T₂ := upperTriMatOfMatrix hm (T₁.toMatrix * g⁻¹) (det_upperTriMat_mul_SL T₁ g⁻¹)
    obtain ⟨γ₁, h₁⟩ := exists_SL2Z_mul_upperTriMatOfMatrix hm (T.toMatrix * g)
      (det_upperTriMat_mul_SL T g)
    obtain ⟨γ₂, h₂⟩ := exists_SL2Z_mul_upperTriMatOfMatrix hm (T₁.toMatrix * g⁻¹)
      (det_upperTriMat_mul_SL T₁ g⁻¹)
    have hmul : T.toMatrix = ((γ₁ * γ₂ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) * T₂.toMatrix := by
      calc T.toMatrix
          = T.toMatrix * ((g * g⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) := by
            rw [mul_inv_cancel, Matrix.SpecialLinearGroup.coe_one, Matrix.mul_one]
        _ = (T.toMatrix * (g : Matrix (Fin 2) (Fin 2) ℤ)) *
              ((g⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) := by
            rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_assoc]
        _ = (γ₁ : Matrix (Fin 2) (Fin 2) ℤ) *
              (T₁.toMatrix * ((g⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ)) := by
            rw [h₁, Matrix.mul_assoc]
        _ = ((γ₁ * γ₂ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) * T₂.toMatrix := by
            rw [h₂, ← Matrix.mul_assoc, Matrix.SpecialLinearGroup.coe_mul]
    have hT := eq_upperTriMatOfMatrix hm T.det_toMatrix (γ := 1)
      (by rw [Matrix.SpecialLinearGroup.coe_one, Matrix.one_mul])
    have hT' := eq_upperTriMatOfMatrix hm T.det_toMatrix hmul
    exact hT'.trans hT.symm
  right_inv T := by
    let T₁ := upperTriMatOfMatrix hm (T.toMatrix * g⁻¹) (det_upperTriMat_mul_SL T g⁻¹)
    let T₂ := upperTriMatOfMatrix hm (T₁.toMatrix * g) (det_upperTriMat_mul_SL T₁ g)
    obtain ⟨γ₁, h₁⟩ := exists_SL2Z_mul_upperTriMatOfMatrix hm (T.toMatrix * g⁻¹)
      (det_upperTriMat_mul_SL T g⁻¹)
    obtain ⟨γ₂, h₂⟩ := exists_SL2Z_mul_upperTriMatOfMatrix hm (T₁.toMatrix * g)
      (det_upperTriMat_mul_SL T₁ g)
    have hmul : T.toMatrix = ((γ₁ * γ₂ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) * T₂.toMatrix := by
      calc T.toMatrix
          = T.toMatrix * ((g⁻¹ * g : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) := by
            rw [inv_mul_cancel, Matrix.SpecialLinearGroup.coe_one, Matrix.mul_one]
        _ = (T.toMatrix * ((g⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ)) *
              (g : Matrix (Fin 2) (Fin 2) ℤ) := by
            rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_assoc]
        _ = (γ₁ : Matrix (Fin 2) (Fin 2) ℤ) *
              (T₁.toMatrix * (g : Matrix (Fin 2) (Fin 2) ℤ)) := by
            rw [h₁, Matrix.mul_assoc]
        _ = ((γ₁ * γ₂ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) * T₂.toMatrix := by
            rw [h₂, ← Matrix.mul_assoc, Matrix.SpecialLinearGroup.coe_mul]
    have hT := eq_upperTriMatOfMatrix hm T.det_toMatrix (γ := 1)
      (by rw [Matrix.SpecialLinearGroup.coe_one, Matrix.one_mul])
    have hT' := eq_upperTriMatOfMatrix hm T.det_toMatrix hmul
    exact hT'.trans hT.symm

theorem exists_SL2Z_mul_upperTriMatRightEquiv {m : ℕ} (hm : 0 < m) (g : SL(2, ℤ))
    (T : UpperTriMat m) :
    ∃ γ : SL(2, ℤ),
      T.toMatrix * (g : Matrix (Fin 2) (Fin 2) ℤ) =
        (γ : Matrix (Fin 2) (Fin 2) ℤ) * (upperTriMatRightEquiv hm g T).toMatrix :=
  exists_SL2Z_mul_upperTriMatOfMatrix hm (T.toMatrix * g) (det_upperTriMat_mul_SL T g)

end UpperTriMatSection

/-! ### 2. CM Integrality of `j(τ)` for Quadratic Roots and Bruinier–Ono Forms -/

section CMJIntegralityQuad

/-- Every CM point $\tau \in \mathbb{H}$ solving an integer quadratic equation
$A\tau^2 + B\tau + C = 0$ ($A > 0$, $B^2 - 4AC < 0$) has algebraic-integer $j$-invariant. -/
theorem isIntegral_j_of_quad_root {A B C : ℤ} (hA : 0 < A) (hdisc : B ^ 2 - 4 * A * C < 0)
    {τ : ℍ} (hroot : (A : ℂ) * (τ : ℂ) ^ 2 + (B : ℂ) * (τ : ℂ) + (C : ℂ) = 0) :
    IsIntegral ℤ (TauCeti.ModularForm.j τ) := by
  let g : ℕ := Nat.gcd A.natAbs (Nat.gcd B.natAbs C.natAbs)
  have hg_pos : 0 < g := Nat.pos_of_ne_zero fun h0 ↦ by
    have hA0 : A.natAbs = 0 := (Nat.gcd_eq_zero_iff.mp h0).1
    omega
  have hgA : (g : ℤ) ∣ A := Int.natCast_dvd.mpr (Nat.gcd_dvd_left _ _)
  have hgB : (g : ℤ) ∣ B :=
    Int.natCast_dvd.mpr ((Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_left _ _))
  have hgC : (g : ℤ) ∣ C :=
    Int.natCast_dvd.mpr ((Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_right _ _))
  rcases hgA with ⟨a₀, ha₀⟩
  rcases hgB with ⟨b₀, hb₀⟩
  rcases hgC with ⟨c₀, hc₀⟩
  have hgZ : (0 : ℤ) < (g : ℤ) := Int.natCast_pos.mpr hg_pos
  have ha₀_pos : 0 < a₀ := by nlinarith
  have hD₀_pos : 0 < 4 * a₀ * c₀ - b₀ ^ 2 := by
    have h : B ^ 2 - 4 * A * C = (g : ℤ) ^ 2 * (b₀ ^ 2 - 4 * a₀ * c₀) := by
      rw [ha₀, hb₀, hc₀]; ring
    nlinarith [sq_pos_of_pos hgZ]
  have hroot₀ : (a₀ : ℂ) * (τ : ℂ) ^ 2 + (b₀ : ℂ) * (τ : ℂ) + (c₀ : ℂ) = 0 := by
    have h1 : ((g : ℤ) : ℂ) * ((a₀ : ℂ) * (τ : ℂ) ^ 2 + (b₀ : ℂ) * (τ : ℂ) + (c₀ : ℂ)) = 0 := by
      rw [← hroot, ha₀, hb₀, hc₀]; push_cast; ring
    exact (mul_eq_zero.mp h1).resolve_left (Int.cast_ne_zero.mpr hgZ.ne')
  have hcop : ∀ p : ℕ, p.Prime → ¬ ((p : ℤ) ∣ a₀ ∧ (p : ℤ) ∣ b₀ ∧ (p : ℤ) ∣ c₀) := by
    intro p hp ⟨hpa, hpb, hpc⟩
    have hpa' : p * g ∣ A.natAbs := Int.natCast_dvd.mp (by
      rw [Nat.cast_mul, ha₀, mul_comm]; exact mul_dvd_mul_left _ hpa)
    have hpb' : p * g ∣ B.natAbs := Int.natCast_dvd.mp (by
      rw [Nat.cast_mul, hb₀, mul_comm]; exact mul_dvd_mul_left _ hpb)
    have hpc' : p * g ∣ C.natAbs := Int.natCast_dvd.mp (by
      rw [Nat.cast_mul, hc₀, mul_comm]; exact mul_dvd_mul_left _ hpc)
    have hpg : p * g ∣ g := Nat.dvd_gcd hpa' (Nat.dvd_gcd hpb' hpc')
    have hle : p * g ≤ g := Nat.le_of_dvd hg_pos hpg
    nlinarith [hp.two_le]
  let D₀ : ℤ := 4 * a₀ * c₀ - b₀ ^ 2
  let t : ℤ := D₀ + |b₀| + 1
  let M : Matrix (Fin 2) (Fin 2) ℤ := !![t, -c₀; a₀, t + b₀]
  have hdet_eq : 4 * M.det = (2 * t + b₀) ^ 2 + D₀ := by
    rw [Matrix.det_fin_two_of]; simp only [D₀]; ring
  have hu_gt : D₀ < 2 * t + b₀ := by
    have ht : t = D₀ + |b₀| + 1 := rfl
    have habs : -|b₀| ≤ b₀ := neg_abs_le b₀
    have habs0 : 0 ≤ |b₀| := abs_nonneg b₀
    linarith
  have hdet_pos : 0 < M.det := by nlinarith
  let m : ℕ := M.det.toNat
  have hm_eq : M.det = (m : ℤ) := (Int.toNat_of_nonneg hdet_pos.le).symm
  have hm_pos : 0 < m := by omega
  have hnsq : ¬ IsSquare m := by
    rintro ⟨s, hs⟩
    have h4m : (2 * (s : ℤ)) ^ 2 = (2 * t + b₀) ^ 2 + D₀ := by
      have : (m : ℤ) = (s : ℤ) * (s : ℤ) := by exact_mod_cast hs
      linarith
    have hlt1 : (2 * t + b₀) ^ 2 < (2 * (s : ℤ)) ^ 2 := by linarith
    have hlt2 : (2 * (s : ℤ)) ^ 2 < (2 * t + b₀ + 1) ^ 2 := by nlinarith
    have h1 : 2 * t + b₀ < 2 * (s : ℤ) := by nlinarith
    have h2 : 2 * (s : ℤ) < 2 * t + b₀ + 1 := by nlinarith
    omega
  have hprim : MatrixIsPrim M := by
    rw [matrixIsPrim_iff]
    intro p hp ⟨h00, h01, h10, h11⟩
    simp only [M, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at h00 h01 h10 h11
    have hpb : (p : ℤ) ∣ b₀ := by simpa using dvd_sub h11 h00
    have hpc : (p : ℤ) ∣ c₀ := dvd_neg.mp h01
    exact hcop p hp ⟨h10, hpb, hpc⟩
  have hfix : toGLIntMatrix (M := M) (by rw [hm_eq]; exact_mod_cast hm_pos) • τ = τ := by
    apply UpperHalfPlane.ext
    rw [coe_toGLIntMatrix_smul]
    simp only [M, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Int.cast_neg,
      Int.cast_add]
    have hden : (a₀ : ℂ) * (τ : ℂ) + ((t : ℂ) + (b₀ : ℂ)) ≠ 0 := by
      intro h0
      have him := congrArg Complex.im h0
      simp only [Complex.add_im, Complex.mul_im, Complex.intCast_re, Complex.intCast_im, zero_mul,
        add_zero, Complex.zero_im] at him
      have haR : (0 : ℝ) < (a₀ : ℝ) := Int.cast_pos.mpr ha₀_pos
      have hτim : (0 : ℝ) < (τ : ℂ).im := τ.im_pos
      nlinarith
    rw [div_eq_iff hden]
    linear_combination -hroot₀
  exact isIntegral_j_of_fixed_primMat hm_pos hnsq hm_eq hprim hfix

/-- CM integrality of $j(\tau_Q)$ for every Bruinier–Ono form $Q$ ($n \ge 1$). -/
theorem isIntegral_j_bruinierOnoForm_root {n : ℕ} (hn : 1 ≤ n) {Q : BinaryQuadraticForm ℤ}
    (hQ : IsBruinierOnoForm n Q) :
    IsIntegral ℤ (TauCeti.ModularForm.j (hQ.root hn)) := by
  obtain ⟨ha_pos, hdisc_eq, _, _⟩ := (isBruinierOnoForm_iff n Q).mp hQ
  have : NeZero (24 * n - 1) := ⟨by omega⟩
  have hdisc : Q.b ^ 2 - 4 * Q.a * Q.c < 0 := by
    rw [BinaryQuadraticForm.discrim_def, discrim] at hdisc_eq; omega
  have hroot : (Q.a : ℂ) * (hQ.root hn : ℂ) ^ 2 + (Q.b : ℂ) * (hQ.root hn : ℂ) + (Q.c : ℂ) = 0 := by
    rw [hQ.root_eq hn, BinaryQuadraticForm.coe_root]
    have ha0 : (Q.a : ℂ) ≠ 0 := Int.cast_ne_zero.mpr ha_pos.ne'
    have hD_nonneg : (0 : ℝ) ≤ ((24 * n - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    have hsq : ((Real.sqrt ((24 * n - 1 : ℕ) : ℝ) : ℂ)) ^ 2 = ((24 * n - 1 : ℕ) : ℂ) := by
      exact_mod_cast Real.sq_sqrt hD_nonneg
    have hdiscC : (Q.b : ℂ) ^ 2 - 4 * (Q.a : ℂ) * (Q.c : ℂ) = -((24 * n - 1 : ℕ) : ℂ) := by
      rw [BinaryQuadraticForm.discrim_def, discrim] at hdisc_eq
      have hZ : Q.b ^ 2 - 4 * Q.a * Q.c = -((24 * n - 1 : ℕ) : ℤ) := by omega
      exact_mod_cast hZ
    field_simp [ha0]
    have hsqI : ((Real.sqrt ((24 * n - 1 : ℕ) : ℝ) : ℂ) * Complex.I) ^ 2 =
        -((24 * n - 1 : ℕ) : ℂ) := by
      rw [mul_pow, hsq, Complex.I_sq]; ring
    linear_combination hsqI - hdiscC
  exact isIntegral_j_of_quad_root ha_pos hdisc hroot

end CMJIntegralityQuad

/-! ### 3. Holomorphic Modular Family `bruinierOnoIntFn` and $\mathrm{SL}_2(\mathbb{Z})$-Action -/

section HolomorphicFamily

/-- Holomorphic modular function attached to $D > 0$ and $T \in \mathrm{UpperTriMat}\,D$:
$$
  F_T(z) := -D\,(DG)(z) - \frac{D\,E_2(z) + a_T^2\,E_2(T \cdot z)}{12}\,G(z).
$$ -/
noncomputable def bruinierOnoIntFn {D : ℕ} (hD : 0 < D) (T : UpperTriMat D) (z : ℍ) : ℂ :=
  -(D : ℂ) * Derivative.normalizedDerivOfComplex bruinierOnoG z -
    (((D : ℂ) * EisensteinSeries.E2 z +
      ((T.a : ℂ) ^ 2) * EisensteinSeries.E2 (toGLIntMatrix (T.det_toMatrix_pos hD) • z)) / 12) *
      bruinierOnoG z

theorem bruinierOnoIntFn_def {D : ℕ} (hD : 0 < D) (T : UpperTriMat D) (z : ℍ) :
    bruinierOnoIntFn hD T z =
      -(D : ℂ) * Derivative.normalizedDerivOfComplex bruinierOnoG z -
        (((D : ℂ) * EisensteinSeries.E2 z +
          ((T.a : ℂ) ^ 2) *
            EisensteinSeries.E2 (toGLIntMatrix (T.det_toMatrix_pos hD) • z)) / 12) *
          bruinierOnoG z := by
  rfl

private lemma mdifferentiable_bruinierOnoIntFn {D : ℕ} (hD : 0 < D) (T : UpperTriMat D) :
    MDiff (bruinierOnoIntFn hD T) := by
  have hfun : bruinierOnoIntFn hD T = fun z : ℍ ↦
      -(D : ℂ) * Derivative.normalizedDerivOfComplex bruinierOnoG z -
        (((D : ℂ) * EisensteinSeries.E2 z +
          ((T.a : ℂ) ^ 2) *
            EisensteinSeries.E2 (toGLIntMatrix (T.det_toMatrix_pos hD) • z)) * (12 : ℂ)⁻¹) *
          bruinierOnoG z := funext fun z ↦ by rw [bruinierOnoIntFn_def, div_eq_mul_inv]
  rw [hfun]
  have hE2T : MDiff (fun z : ℍ ↦
      EisensteinSeries.E2 (toGLIntMatrix (T.det_toMatrix_pos hD) • z)) :=
    E2_mdifferentiable.comp
      (UpperHalfPlane.mdifferentiable_smul (det_toGLIntMatrix_pos (T.det_toMatrix_pos hD)))
  exact ((mdifferentiable_const (c := -(D : ℂ))).mul
      mdifferentiable_normalizedDerivOfComplex_bruinierOnoG).sub
    (((((mdifferentiable_const (c := (D : ℂ))).mul E2_mdifferentiable).add
      ((mdifferentiable_const (c := ((T.a : ℂ) ^ 2))).mul hE2T)).mul
      (mdifferentiable_const (c := (12 : ℂ)⁻¹))).mul mdifferentiable_bruinierOnoG)

private lemma E2_smul_SL2Z (γ : SL(2, ℤ)) (z : ℍ) :
    EisensteinSeries.E2 (γ • z) =
      (UpperHalfPlane.denom γ z) ^ 2 * EisensteinSeries.E2 z -
        6 * Complex.I * (γ 1 0 : ℂ) * UpperHalfPlane.denom γ z / (Real.pi : ℂ) := by
  have h := congrFun (EisensteinSeries.E2_slash_action γ) z
  rw [ModularForm.SL_slash_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, EisensteinSeries.D2,
    riemannZeta_two] at h
  have hden : UpperHalfPlane.denom γ z ≠ 0 := UpperHalfPlane.denom_ne_zero γ z
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [show -(2 : ℤ) = -(2 : ℕ) by decide, zpow_neg, zpow_natCast] at h
  have h2 : EisensteinSeries.E2 (γ • z) =
      (EisensteinSeries.E2 z -
        1 / (2 * ((Real.pi : ℂ) ^ 2 / 6)) *
          (2 * (Real.pi : ℂ) * Complex.I * (γ 1 0 : ℂ) / UpperHalfPlane.denom γ z)) *
        (UpperHalfPlane.denom γ z) ^ 2 := by
    have hmul := congrArg (· * (UpperHalfPlane.denom γ z) ^ 2) h
    rw [mul_assoc, inv_mul_cancel₀ (pow_ne_zero 2 hden), mul_one] at hmul
    exact hmul
  rw [h2]; field_simp [hden, hpi]

private lemma normalizedDeriv_bruinierOnoG_smul_SL2Z (g : SL(2, ℤ)) (z : ℍ) :
    Derivative.normalizedDerivOfComplex bruinierOnoG (g • z) =
      Derivative.normalizedDerivOfComplex (bruinierOnoG ∣[(-2 : ℤ)] g) z +
        (Complex.I * (g 1 0 : ℂ) / ((Real.pi : ℂ) * UpperHalfPlane.denom g z)) *
          (bruinierOnoG ∣[(-2 : ℤ)] g) z := by
  set F : ℂ → ℂ := fun w ↦ bruinierOnoG (UpperHalfPlane.ofComplex w)
  set c : ℂ := (g 1 0 : ℂ)
  set d : ℂ := (g 1 1 : ℂ)
  set a : ℂ := (g 0 0 : ℂ)
  set b : ℂ := (g 0 1 : ℂ)
  have hden : UpperHalfPlane.denom g z = c * (z : ℂ) + d := by
    simp [UpperHalfPlane.denom, c, d]
  have hden0 : c * (z : ℂ) + d ≠ 0 := hden ▸ UpperHalfPlane.denom_ne_zero g z
  have hdet1 : a * d - b * c = 1 := by
    have h := g.2; rw [Matrix.det_fin_two] at h
    change ((g 0 0 : ℤ) : ℂ) * ((g 1 1 : ℤ) : ℂ) - ((g 0 1 : ℤ) : ℂ) * ((g 1 0 : ℤ) : ℂ) = 1
    exact_mod_cast h
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hm_deriv : HasDerivAt (fun w : ℂ ↦ (a * w + b) / (c * w + d))
      (1 / (c * (z : ℂ) + d) ^ 2) (z : ℂ) := by
    have hnum : HasDerivAt (fun w : ℂ ↦ a * w + b) a (z : ℂ) := by
      simpa using ((hasDerivAt_id (z : ℂ)).const_mul a).add_const b
    have hcd : HasDerivAt (fun w : ℂ ↦ c * w + d) c (z : ℂ) := by
      simpa using ((hasDerivAt_id (z : ℂ)).const_mul c).add_const d
    convert hnum.div hcd hden0 using 1
    field_simp [hden0]; linear_combination -hdet1
  have hF_deriv : HasDerivAt F (deriv F ((g • z : ℍ) : ℂ)) ((g • z : ℍ) : ℂ) :=
    (differentiableOn_bruinierOnoG_ofComplex.differentiableAt
      (UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds (g • z).im_pos)).hasDerivAt
  have hcoe_smul : ((g • z : ℍ) : ℂ) = (a * (z : ℂ) + b) / (c * (z : ℂ) + d) := by
    rw [UpperHalfPlane.specialLinearGroup_apply]
    simp [a, b, c, d]
  have hcomp : HasDerivAt (fun w : ℂ ↦ F ((a * w + b) / (c * w + d)))
      (deriv F ((g • z : ℍ) : ℂ) * (1 / (c * (z : ℂ) + d) ^ 2)) (z : ℂ) := by
    have hF' : HasDerivAt F (deriv F ((g • z : ℍ) : ℂ)) ((a * (z : ℂ) + b) / (c * (z : ℂ) + d)) :=
      by rw [← hcoe_smul]; exact hF_deriv
    exact hF'.comp (z : ℂ) hm_deriv
  have hsq_deriv : HasDerivAt (fun w : ℂ ↦ (c * w + d) ^ 2)
      (2 * (c * (z : ℂ) + d) * c) (z : ℂ) := by
    have hcd : HasDerivAt (fun w : ℂ ↦ c * w + d) c (z : ℂ) := by
      simpa using ((hasDerivAt_id (z : ℂ)).const_mul c).add_const d
    convert hcd.mul hcd using 1
    · funext w; dsimp only [Pi.mul_apply]; ring
    · ring
  have hprod_deriv := hsq_deriv.mul hcomp
  have hev : (fun w : ℂ ↦ (bruinierOnoG ∣[(-2 : ℤ)] g) (UpperHalfPlane.ofComplex w)) =ᶠ[𝓝 (z : ℂ)]
      fun w : ℂ ↦ (c * w + d) ^ 2 * F ((a * w + b) / (c * w + d)) := by
    filter_upwards [UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds z.im_pos] with w hw
    let τ : ℍ := ⟨w, hw⟩
    rw [UpperHalfPlane.ofComplex_apply_of_im_pos hw, ModularForm.SL_slash_apply,
      show -(-2 : ℤ) = (2 : ℤ) by decide, zpow_ofNat]
    have hτden : UpperHalfPlane.denom g τ = c * w + d := by simp [UpperHalfPlane.denom, τ, c, d]
    have hτsmul : ((g • τ : ℍ) : ℂ) = (a * w + b) / (c * w + d) := by
      rw [UpperHalfPlane.specialLinearGroup_apply]
      simp [τ, a, b, c, d]
    rw [hτden, ← hτsmul, show F ((g • τ : ℍ) : ℂ) = bruinierOnoG (g • τ) by
      simp [F, UpperHalfPlane.ofComplex_apply]]
    ring
  have hderiv_eq : deriv (fun w : ℂ ↦ (bruinierOnoG ∣[(-2 : ℤ)] g) (UpperHalfPlane.ofComplex w))
        (z : ℂ) =
      2 * (c * (z : ℂ) + d) * c * bruinierOnoG (g • z) + deriv F ((g • z : ℍ) : ℂ) := by
    rw [(hprod_deriv.congr_of_eventuallyEq hev).deriv, ← hcoe_smul,
      show F ((g • z : ℍ) : ℂ) = bruinierOnoG (g • z) by simp [F, UpperHalfPlane.ofComplex_apply]]
    field_simp [hden0]
  have hslash_val : (bruinierOnoG ∣[(-2 : ℤ)] g) z = (c * (z : ℂ) + d) ^ 2 * bruinierOnoG (g • z) :=
    by rw [ModularForm.SL_slash_apply, show -(-2 : ℤ) = (2 : ℤ) by decide, zpow_ofNat, hden]; ring
  rw [Derivative.normalizedDerivOfComplex, Derivative.normalizedDerivOfComplex]
  change (2 * (Real.pi : ℂ) * Complex.I)⁻¹ * deriv F ((g • z : ℍ) : ℂ) =
    (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
      deriv (fun w : ℂ ↦ (bruinierOnoG ∣[(-2 : ℤ)] g) (UpperHalfPlane.ofComplex w)) (z : ℂ) +
    (Complex.I * c / ((Real.pi : ℂ) * UpperHalfPlane.denom g z)) * (bruinierOnoG ∣[(-2 : ℤ)] g) z
  rw [hderiv_eq, hslash_val, hden]
  field_simp [hpi, hden0, Complex.I_ne_zero]
  linear_combination -2 * c * (c * (z : ℂ) + d) * bruinierOnoG (g • z) * Complex.I_sq

private lemma bruinierOnoIntFn_smul_SL2Z {D : ℕ} (hD : 0 < D) (T : UpperTriMat D)
    (g : SL(2, ℤ)) (z : ℍ) :
    bruinierOnoIntFn hD T (g • z) =
      -(D : ℂ) * Derivative.normalizedDerivOfComplex (bruinierOnoG ∣[(-2 : ℤ)] g) z -
        (((D : ℂ) * EisensteinSeries.E2 z +
          ((upperTriMatRightEquiv hD g T).a : ℂ) ^ 2 *
            EisensteinSeries.E2
              (toGLIntMatrix ((upperTriMatRightEquiv hD g T).det_toMatrix_pos hD) • z)) / 12) *
          (bruinierOnoG ∣[(-2 : ℤ)] g) z := by
  set T' : UpperTriMat D := upperTriMatRightEquiv hD g T
  obtain ⟨μ, hμ⟩ := exists_SL2Z_mul_upperTriMatRightEquiv hD g T
  have hgl : toGLIntMatrix (T.det_toMatrix_pos hD) * Matrix.SpecialLinearGroup.mapGL ℝ g =
      Matrix.SpecialLinearGroup.mapGL ℝ μ * toGLIntMatrix (T'.det_toMatrix_pos hD) := by
    rw [← toGLIntMatrix_SL g, ← toGLIntMatrix_SL μ, ← toGLIntMatrix_mul, ← toGLIntMatrix_mul]
    exact toGLIntMatrix_eq_of_eq hμ
  have hTact : toGLIntMatrix (T.det_toMatrix_pos hD) • (g • z) =
      μ • (toGLIntMatrix (T'.det_toMatrix_pos hD) • z) := by
    change toGLIntMatrix (T.det_toMatrix_pos hD) • (Matrix.SpecialLinearGroup.mapGL ℝ g • z) =
      Matrix.SpecialLinearGroup.mapGL ℝ μ • (toGLIntMatrix (T'.det_toMatrix_pos hD) • z)
    rw [← mul_smul, ← mul_smul, hgl]
  have hbot0 : (T.d : ℤ) * g 1 0 = μ 1 0 * (T'.a : ℤ) := by
    have h := congrFun (congrFun hμ 1) 0
    simp only [Matrix.mul_apply, Fin.sum_univ_two, UpperTriMat.toMatrix_eq, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, zero_mul, zero_add, mul_zero, add_zero] at h
    exact h
  have hbot1 : (T.d : ℤ) * g 1 1 = μ 1 0 * (T'.b : ℤ) + μ 1 1 * (T'.d : ℤ) := by
    have h := congrFun (congrFun hμ 1) 1
    simp only [Matrix.mul_apply, Fin.sum_univ_two, UpperTriMat.toMatrix_eq, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, zero_mul, zero_add] at h
    exact h
  have hd'_ne : (T'.d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr T'.d_pos.ne'
  have ha_ne : (T.a : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr T.a_pos.ne'
  have hmulT : (T.a : ℂ) * (T.d : ℂ) = (D : ℂ) := by exact_mod_cast T.mul_eq
  have hmulT' : (T'.a : ℂ) * (T'.d : ℂ) = (D : ℂ) := by exact_mod_cast T'.mul_eq
  have hdenom_μ : UpperHalfPlane.denom μ (toGLIntMatrix (T'.det_toMatrix_pos hD) • z : ℍ) =
      ((T'.a : ℂ) / (T.a : ℂ)) * UpperHalfPlane.denom g z := by
    rw [UpperHalfPlane.denom, UpperHalfPlane.denom, coe_toGLIntMatrix_smul]
    simp only [UpperTriMat.toMatrix_eq, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Int.cast_natCast, Int.cast_zero, zero_mul, zero_add]
    have hbot0C : (T.d : ℂ) * (g 1 0 : ℂ) = (μ 1 0 : ℂ) * (T'.a : ℂ) := by exact_mod_cast hbot0
    have hbot1C : (T.d : ℂ) * (g 1 1 : ℂ) = (μ 1 0 : ℂ) * (T'.b : ℂ) + (μ 1 1 : ℂ) * (T'.d : ℂ) :=
      by exact_mod_cast hbot1
    change ((μ 1 0 : ℤ) : ℂ) * (((T'.a : ℂ) * (z : ℂ) + (T'.b : ℂ)) / (T'.d : ℂ)) +
        ((μ 1 1 : ℤ) : ℂ) =
      ((T'.a : ℂ) / (T.a : ℂ)) * (((g 1 0 : ℤ) : ℂ) * (z : ℂ) + ((g 1 1 : ℤ) : ℂ))
    field_simp [hd'_ne, ha_ne]
    calc (((μ 1 0 : ℂ) * ((T'.a : ℂ) * (z : ℂ) + (T'.b : ℂ)) + (T'.d : ℂ) * (μ 1 1 : ℂ)) *
            (T.a : ℂ))
        = (((μ 1 0 : ℂ) * (T'.a : ℂ)) * (z : ℂ) +
            ((μ 1 0 : ℂ) * (T'.b : ℂ) + (μ 1 1 : ℂ) * (T'.d : ℂ))) * (T.a : ℂ) := by ring
      _ = ((T.d : ℂ) * (g 1 0 : ℂ) * (z : ℂ) + (T.d : ℂ) * (g 1 1 : ℂ)) * (T.a : ℂ) := by
          rw [← hbot0C, ← hbot1C]
      _ = ((T.a : ℂ) * (T.d : ℂ)) * ((z : ℂ) * (g 1 0 : ℂ) + (g 1 1 : ℂ)) := by ring
      _ = (T'.a : ℂ) * (T'.d : ℂ) * ((z : ℂ) * (g 1 0 : ℂ) + (g 1 1 : ℂ)) := by
          rw [hmulT, ← hmulT']
  have hE2_T : ((T.a : ℂ) ^ 2) *
        EisensteinSeries.E2 (toGLIntMatrix (T.det_toMatrix_pos hD) • (g • z)) =
      ((T'.a : ℂ) ^ 2) * (UpperHalfPlane.denom g z) ^ 2 *
          EisensteinSeries.E2 (toGLIntMatrix (T'.det_toMatrix_pos hD) • z) -
        6 * Complex.I * (D : ℂ) * (g 1 0 : ℂ) * UpperHalfPlane.denom g z / (Real.pi : ℂ) := by
    rw [hTact, E2_smul_SL2Z, hdenom_μ, mul_sub]
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hbot0C : (T.d : ℂ) * (g 1 0 : ℂ) = (μ 1 0 : ℂ) * (T'.a : ℂ) := by exact_mod_cast hbot0
    have h1 : (T.a : ℂ) ^ 2 *
        (((T'.a : ℂ) / (T.a : ℂ) * UpperHalfPlane.denom g z) ^ 2 *
          EisensteinSeries.E2 (toGLIntMatrix (T'.det_toMatrix_pos hD) • z)) =
        (T'.a : ℂ) ^ 2 * (UpperHalfPlane.denom g z) ^ 2 *
          EisensteinSeries.E2 (toGLIntMatrix (T'.det_toMatrix_pos hD) • z) := by
      field_simp [ha_ne]
    have h2 : (T.a : ℂ) ^ 2 *
        (6 * Complex.I * (μ 1 0 : ℂ) * ((T'.a : ℂ) / (T.a : ℂ) * UpperHalfPlane.denom g z) /
          (Real.pi : ℂ)) =
        6 * Complex.I * (D : ℂ) * (g 1 0 : ℂ) * UpperHalfPlane.denom g z / (Real.pi : ℂ) := by
      have hprod : (T.a : ℂ) * ((μ 1 0 : ℂ) * (T'.a : ℂ)) = (D : ℂ) * (g 1 0 : ℂ) := by
        rw [← hbot0C]; linear_combination (g 1 0 : ℂ) * hmulT
      field_simp [ha_ne, hpi]
      linear_combination hprod
    rw [h1, h2]
  have hG_smul : bruinierOnoG (g • z) =
      ((UpperHalfPlane.denom g z) ^ 2)⁻¹ * (bruinierOnoG ∣[(-2 : ℤ)] g) z := by
    have hden0 := UpperHalfPlane.denom_ne_zero g z
    rw [ModularForm.SL_slash_apply, show -(-2 : ℤ) = (2 : ℤ) by decide, zpow_ofNat]
    field_simp [hden0]
  have hden0 := UpperHalfPlane.denom_ne_zero g z
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [bruinierOnoIntFn_def, normalizedDeriv_bruinierOnoG_smul_SL2Z, E2_smul_SL2Z, hE2_T, hG_smul]
  field_simp [hden0, hpi]
  ring

private lemma bruinierOnoIntFn_smul_gamma0 {D : ℕ} (hD : 0 < D) (T : UpperTriMat D)
    {h : SL(2, ℤ)} (hh : h ∈ CongruenceSubgroup.Gamma0 6) (z : ℍ) :
    bruinierOnoIntFn hD T (h • z) = bruinierOnoIntFn hD (upperTriMatRightEquiv hD h T) z := by
  rw [bruinierOnoIntFn_smul_SL2Z, bruinierOnoG_slash_gamma0 hh, bruinierOnoIntFn_def]

/-! #### Right Coset Permutation on $\Gamma_0(6) \backslash \mathrm{SL}_2(\mathbb{Z})$ -/

private def boCuspMat3 : SL(2, ℤ) := ⟨!![1, 0; 3, 1], by decide⟩

private def boCuspMat2 : SL(2, ℤ) := ⟨!![1, 0; 2, 1], by decide⟩

private lemma boCuspMat3_eq : boCuspMat3 = cuspMat3 :=
  Subtype.ext coe_cuspMat3.symm

private lemma boCuspMat2_eq : boCuspMat2 = cuspMat2 :=
  Subtype.ext coe_cuspMat2.symm

private def boCuspRep : Fin 12 → SL(2, ℤ)
  | 0 => 1
  | 1 => ModularGroup.S
  | 2 => ModularGroup.S * ModularGroup.T
  | 3 => ModularGroup.S * ModularGroup.T ^ 2
  | 4 => ModularGroup.S * ModularGroup.T ^ 3
  | 5 => ModularGroup.S * ModularGroup.T ^ 4
  | 6 => ModularGroup.S * ModularGroup.T ^ 5
  | 7 => boCuspMat3
  | 8 => boCuspMat3 * ModularGroup.T
  | 9 => boCuspMat2
  | 10 => boCuspMat2 * ModularGroup.T
  | 11 => boCuspMat2 * ModularGroup.T ^ 2

private lemma boCuspRep_zero : boCuspRep 0 = 1 :=
  rfl

private lemma boCuspRep_coset_disjoint {i j : Fin 12}
    (h : boCuspRep i * (boCuspRep j)⁻¹ ∈ CongruenceSubgroup.Gamma0 6) : i = j := by
  have hdvd : (6 : ℤ) ∣ (boCuspRep i * (boCuspRep j)⁻¹) 1 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ 6).mp (CongruenceSubgroup.Gamma0_mem.mp h)
  have hmod : (boCuspRep i * (boCuspRep j)⁻¹) 1 0 % 6 = 0 := Int.emod_eq_zero_of_dvd hdvd
  clear h hdvd
  revert i j hmod
  decide

private lemma exists_mem_gamma0Six_mul_boCuspRep (γ : SL(2, ℤ)) :
    ∃ (h : SL(2, ℤ)) (i : Fin 12),
      h ∈ CongruenceSubgroup.Gamma0 6 ∧ γ = h * boCuspRep i := by
  obtain ⟨h, k, hh, rfl⟩ := exists_mem_gamma0Six_mul_cuspRep γ
  rcases gamma0SixCuspRep_eq k with ⟨-, hR⟩ | ⟨m, hm, hR⟩ | ⟨m, hm, hR⟩ | ⟨m, hm, hR⟩
  · exact ⟨h, 0, hh, by rw [hR, boCuspRep_zero]⟩
  · interval_cases m
    · exact ⟨h, 1, hh, by rw [hR, pow_zero, mul_one]; rfl⟩
    · exact ⟨h, 2, hh, by rw [hR, pow_one]; rfl⟩
    · exact ⟨h, 3, hh, by rw [hR]; rfl⟩
    · exact ⟨h, 4, hh, by rw [hR]; rfl⟩
    · exact ⟨h, 5, hh, by rw [hR]; rfl⟩
    · exact ⟨h, 6, hh, by rw [hR]; rfl⟩
  · interval_cases m
    · exact ⟨h, 7, hh, by rw [hR, pow_zero, mul_one, ← boCuspMat3_eq]; rfl⟩
    · exact ⟨h, 8, hh, by rw [hR, pow_one, ← boCuspMat3_eq]; rfl⟩
  · interval_cases m
    · exact ⟨h, 9, hh, by rw [hR, pow_zero, mul_one, ← boCuspMat2_eq]; rfl⟩
    · exact ⟨h, 10, hh, by rw [hR, pow_one, ← boCuspMat2_eq]; rfl⟩
    · exact ⟨h, 11, hh, by rw [hR, ← boCuspMat2_eq]; rfl⟩

private lemma existsUnique_boCuspRep (γ : SL(2, ℤ)) :
    ∃! i : Fin 12, γ * (boCuspRep i)⁻¹ ∈ CongruenceSubgroup.Gamma0 6 := by
  obtain ⟨h, i, hh, rfl⟩ := exists_mem_gamma0Six_mul_boCuspRep γ
  refine ⟨i, by simpa [mul_assoc] using hh, fun j hj ↦ ?_⟩
  have h1 : boCuspRep i * (boCuspRep j)⁻¹ ∈ CongruenceSubgroup.Gamma0 6 := by
    have := Subgroup.mul_mem _ (Subgroup.inv_mem _ hh) hj
    simpa [mul_assoc] using this
  exact (boCuspRep_coset_disjoint h1).symm

private noncomputable def boCuspIndex (γ : SL(2, ℤ)) : Fin 12 :=
  (existsUnique_boCuspRep γ).choose

private lemma boCuspIndex_mem (γ : SL(2, ℤ)) :
    γ * (boCuspRep (boCuspIndex γ))⁻¹ ∈ CongruenceSubgroup.Gamma0 6 :=
  (existsUnique_boCuspRep γ).choose_spec.1

private lemma boCuspIndex_eq {γ : SL(2, ℤ)} {i : Fin 12}
    (h : γ * (boCuspRep i)⁻¹ ∈ CongruenceSubgroup.Gamma0 6) : boCuspIndex γ = i :=
  ((existsUnique_boCuspRep γ).choose_spec.2 i h).symm

private noncomputable def boCuspRightEquiv (g : SL(2, ℤ)) : Fin 12 ≃ Fin 12 where
  toFun i := boCuspIndex (boCuspRep i * g)
  invFun i := boCuspIndex (boCuspRep i * g⁻¹)
  left_inv i := by
    set j := boCuspIndex (boCuspRep i * g)
    have hj : boCuspRep i * g * (boCuspRep j)⁻¹ ∈ CongruenceSubgroup.Gamma0 6 :=
      boCuspIndex_mem (boCuspRep i * g)
    have hinv : boCuspRep j * g⁻¹ * (boCuspRep i)⁻¹ ∈ CongruenceSubgroup.Gamma0 6 := by
      have := Subgroup.inv_mem _ hj
      simpa [mul_inv_rev, mul_assoc] using this
    exact boCuspIndex_eq hinv
  right_inv i := by
    set j := boCuspIndex (boCuspRep i * g⁻¹)
    have hj : boCuspRep i * g⁻¹ * (boCuspRep j)⁻¹ ∈ CongruenceSubgroup.Gamma0 6 :=
      boCuspIndex_mem (boCuspRep i * g⁻¹)
    have hinv : boCuspRep j * g * (boCuspRep i)⁻¹ ∈ CongruenceSubgroup.Gamma0 6 := by
      have := Subgroup.inv_mem _ hj
      simpa [mul_inv_rev, mul_assoc] using this
    exact boCuspIndex_eq hinv

private noncomputable def boPairEquiv {D : ℕ} (hD : 0 < D) (g : SL(2, ℤ)) :
    Fin 12 × UpperTriMat D ≃ Fin 12 × UpperTriMat D :=
  let hOf : Fin 12 → SL(2, ℤ) := fun i ↦ boCuspRep i * g * (boCuspRep (boCuspRightEquiv g i))⁻¹
  { toFun := fun p ↦ (boCuspRightEquiv g p.1, upperTriMatRightEquiv hD (hOf p.1) p.2)
    invFun := fun q ↦
      let i := (boCuspRightEquiv g).symm q.1
      (i, (upperTriMatRightEquiv hD (hOf i)).symm q.2)
    left_inv := fun ⟨i, T⟩ ↦ by simp
    right_inv := fun ⟨j, T⟩ ↦ by simp }

/-- The monic $\mathrm{SL}_2(\mathbb{Z})$-invariant polynomial family
$\Phi_D(z) = \prod_{(i, T)} (X - F_T(R_i z))$ of degree $12 \cdot \#\mathrm{UpperTriMat}\,D$. -/
private noncomputable def bruinierOnoIntPoly {D : ℕ} (hD : 0 < D) (z : ℍ) : Polynomial ℂ :=
  ∏ p : Fin 12 × UpperTriMat D, ((Polynomial.X : ℂ[X]) -
    Polynomial.C (bruinierOnoIntFn hD p.2 (boCuspRep p.1 • z)))

private lemma bruinierOnoIntPoly_smul {D : ℕ} (hD : 0 < D) (g : SL(2, ℤ)) (z : ℍ) :
    bruinierOnoIntPoly hD (g • z) = bruinierOnoIntPoly hD z := by
  unfold bruinierOnoIntPoly
  refine Fintype.prod_equiv (boPairEquiv hD g) _ _ fun ⟨i, T⟩ ↦ ?_
  set j : Fin 12 := boCuspRightEquiv g i
  set h : SL(2, ℤ) := boCuspRep i * g * (boCuspRep j)⁻¹
  have hh : h ∈ CongruenceSubgroup.Gamma0 6 := boCuspIndex_mem (boCuspRep i * g)
  have hmul : boCuspRep i * g = h * boCuspRep j := by simp [h, mul_assoc]
  have hact : boCuspRep i • (g • z) = h • (boCuspRep j • z) := by
    rw [← mul_smul, ← mul_smul, hmul]
  change (Polynomial.X : ℂ[X]) - Polynomial.C (bruinierOnoIntFn hD T (boCuspRep i • (g • z))) =
    (Polynomial.X : ℂ[X]) -
      Polynomial.C (bruinierOnoIntFn hD (upperTriMatRightEquiv hD h T) (boCuspRep j • z))
  rw [hact, bruinierOnoIntFn_smul_gamma0 hD T hh]

end HolomorphicFamily

/-! ### 4. Fractional $q$-Expansions, CM Evaluation, and Main Integrality Theorems -/

section QExpAndMainTheorems

private lemma qParam_one_shiftDiv {d : ℕ} (hd : 0 < d) (r : ℤ) (z : ℍ) :
    𝕢 (1 : ℝ) ((shiftDivUpperHalfPlane r d hd z : ℍ) : ℂ) =
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (r : ℂ) / (d : ℂ)) *
        𝕢 (d : ℝ) (z : ℂ) := by
  rw [coe_shiftDivUpperHalfPlane, Function.Periodic.qParam, Function.Periodic.qParam,
    ← Complex.exp_add]
  congr 1
  simp only [Complex.ofReal_one, div_one, Complex.ofReal_natCast]
  have hd0 : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  field_simp [hd0]; ring

private lemma hasFracQExpansion_of_hasSum_shiftDiv {d : ℕ} (hd : 0 < d) (r : ℤ)
    {f : ℍ → ℂ} {c : ℕ → ℤ} {eps : ℤ}
    (hsum : ∀ τ : ℍ, HasSum (fun k : ℕ ↦ (c k : ℂ) * 𝕢 (1 : ℝ) (τ : ℂ) ^ k)
      (f τ - (eps : ℂ) * (𝕢 (1 : ℝ) (τ : ℂ))⁻¹)) :
    HasFracQExpansion (integralClosure ℤ ℂ) d
      (fun z : ℍ ↦ f (shiftDivUpperHalfPlane r d hd z)) := by
  rw [hasFracQExpansion_iff]
  let S : Subalgebra ℤ ℂ := integralClosure ℤ ℂ
  set ζ : ℂ := Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (r : ℂ) / (d : ℂ))
  have hζ : ζ ∈ S := isIntegral_exp_two_pi_I_mul_div r hd.ne'
  have hζinv_eq : ζ⁻¹ =
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((-r : ℤ) : ℂ) / (d : ℂ)) := by
    rw [← Complex.exp_neg]; congr 1; push_cast; ring
  have hζinv : ζ⁻¹ ∈ S := by rw [hζinv_eq]; exact isIntegral_exp_two_pi_I_mul_div (-r) hd.ne'
  have hζ0 : ζ ≠ 0 := Complex.exp_ne_zero _
  refine ⟨1, fun k ↦ if k = 0 then (eps : ℂ) * ζ⁻¹ else (c (k - 1) : ℂ) * ζ ^ (k - 1),
    fun k ↦ by
      dsimp only; split_ifs
      · exact S.mul_mem (S.intCast_mem eps) hζinv
      · exact S.mul_mem (S.intCast_mem _) (S.pow_mem hζ _),
    fun z ↦ ?_⟩
  have h1 := (hsum (shiftDivUpperHalfPlane r d hd z)).mul_left (𝕢 (d : ℝ) (z : ℂ))
  have hq1 := qParam_one_shiftDiv hd r z
  have hq_ne : 𝕢 (d : ℝ) (z : ℂ) ≠ 0 := Function.Periodic.qParam_ne_zero _
  have hmul_rhs : 𝕢 (d : ℝ) (z : ℂ) *
      (f (shiftDivUpperHalfPlane r d hd z) -
        (eps : ℂ) * (𝕢 (1 : ℝ) ((shiftDivUpperHalfPlane r d hd z : ℍ) : ℂ))⁻¹) =
      𝕢 (d : ℝ) (z : ℂ) * f (shiftDivUpperHalfPlane r d hd z) - (eps : ℂ) * ζ⁻¹ := by
    rw [hq1, show Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (r : ℂ) / (d : ℂ)) = ζ from rfl]
    field_simp [hζ0, hq_ne]
  rw [hmul_rhs] at h1
  have hshift : HasSum (fun k : ℕ ↦
        (if k = 0 then (eps : ℂ) * ζ⁻¹ else (c (k - 1) : ℂ) * ζ ^ (k - 1)) *
          𝕢 (d : ℝ) (z : ℂ) ^ k)
      ((𝕢 (d : ℝ) (z : ℂ) * f (shiftDivUpperHalfPlane r d hd z) - (eps : ℂ) * ζ⁻¹) +
        ∑ i ∈ Finset.range 1,
          (if i = 0 then (eps : ℂ) * ζ⁻¹ else (c (i - 1) : ℂ) * ζ ^ (i - 1)) *
            𝕢 (d : ℝ) (z : ℂ) ^ i) := by
    rw [← hasSum_nat_add_iff' 1, add_sub_cancel_right]
    refine h1.congr_fun fun k ↦ ?_
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false, Nat.add_sub_cancel,
      hq1, mul_pow, pow_succ']
    ring
  rw [pow_one]
  simpa only [Finset.sum_range_one, ite_true, pow_zero, mul_one, sub_add_cancel] using hshift

private lemma hasFracQExpansion_bruinierOnoG_shiftDiv {D d : ℕ} (hD : 0 < D) (hd : 0 < d)
    (hd6 : d ∣ 6) (r : ℤ) :
    HasFracQExpansion (integralClosure ℤ ℂ) (6 * D)
      (fun z : ℍ ↦ bruinierOnoG (shiftDivUpperHalfPlane r d hd z)) := by
  have h1 := hasFracQExpansion_of_hasSum_shiftDiv hd r (c := bruinierOnoGCoeff) (eps := 1)
    (fun τ ↦ by simpa using bruinierOnoG_hasSum_qExpansion τ)
  rcases hd6 with ⟨k, hk⟩
  have hk_pos : 0 < k := by
    by_contra h0; push Not at h0; have : k = 0 := by omega
    rw [this, mul_zero] at hk; omega
  rw [show 6 * D = d * (k * D) by rw [hk]; ring]
  exact h1.refine_level hd (mul_pos hk_pos hD)

private lemma hasFracQExpansion_normalizedDeriv_bruinierOnoG_shiftDiv {D d : ℕ} (hD : 0 < D)
    (hd : 0 < d) (hd6 : d ∣ 6) (r : ℤ) :
    HasFracQExpansion (integralClosure ℤ ℂ) (6 * D)
      (fun z : ℍ ↦ Derivative.normalizedDerivOfComplex bruinierOnoG
        (shiftDivUpperHalfPlane r d hd z)) := by
  have h1 := hasFracQExpansion_of_hasSum_shiftDiv hd r
    (c := fun k ↦ (k : ℤ) * bruinierOnoGCoeff k) (eps := -1) (fun τ ↦ by
      simpa only [Int.cast_mul, Int.cast_natCast, Int.cast_neg, Int.cast_one, neg_one_mul,
        sub_neg_eq_add] using normalizedDerivOfComplex_bruinierOnoG_hasSum_qExpansion τ)
  rcases hd6 with ⟨k, hk⟩
  have hk_pos : 0 < k := by
    by_contra h0; push Not at h0; have : k = 0 := by omega
    rw [this, mul_zero] at hk; omega
  rw [show 6 * D = d * (k * D) by rw [hk]; ring]
  exact h1.refine_level hd (mul_pos hk_pos hD)

private lemma qParam_one_upperTriMat_smul {D : ℕ} (hD : 0 < D) (T : UpperTriMat D) (z : ℍ) :
    𝕢 (1 : ℝ) ((toGLIntMatrix (T.det_toMatrix_pos hD) • z : ℍ) : ℂ) =
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (T.b : ℂ) / (T.d : ℂ)) *
        𝕢 (D : ℝ) (z : ℂ) ^ (T.a ^ 2) := by
  rw [coe_toGLIntMatrix_smul, Function.Periodic.qParam, Function.Periodic.qParam,
    ← Complex.exp_nat_mul, ← Complex.exp_add]
  congr 1
  simp only [UpperTriMat.toMatrix_eq, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Int.cast_natCast, Int.cast_zero, zero_mul, zero_add, Complex.ofReal_one, div_one,
    Complex.ofReal_natCast]
  have hd0 : (T.d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr T.d_pos.ne'
  have ha0 : (T.a : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr T.a_pos.ne'
  have hmul : (T.a : ℂ) * (T.d : ℂ) = (D : ℂ) := by exact_mod_cast T.mul_eq
  push_cast; rw [← hmul]; field_simp [hd0, ha0]; ring

private lemma hasFracQExpansion_E2_sub_one_div_twelve {D : ℕ} (hD : 0 < D) (T : UpperTriMat D) :
    HasFracQExpansion (integralClosure ℤ ℂ) D
      (fun z : ℍ ↦ (EisensteinSeries.E2 (toGLIntMatrix (T.det_toMatrix_pos hD) • z) - 1) / 12) := by
  rw [hasFracQExpansion_iff]
  let S : Subalgebra ℤ ℂ := integralClosure ℤ ℂ
  set ζ : ℂ := Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (T.b : ℂ) / (T.d : ℂ))
  have hζ : ζ ∈ S := by
    change IsIntegral ℤ ζ
    simpa [ζ] using isIntegral_exp_two_pi_I_mul_div (T.b : ℤ) T.d_pos.ne'
  have ha2_pos : 0 < T.a ^ 2 := pow_pos T.a_pos 2
  refine ⟨0, fun r ↦ if r = 0 then 0 else if T.a ^ 2 ∣ r then
      (-2 : ℂ) * ((σ 1 (r / T.a ^ 2) : ℕ) : ℂ) * ζ ^ (r / T.a ^ 2) else 0,
    fun r ↦ by
      dsimp only; split_ifs
      · exact S.zero_mem
      · exact S.mul_mem
          (S.mul_mem (by simp) (S.natCast_mem _)) (S.pow_mem hζ _)
      · exact S.zero_mem,
    fun z ↦ ?_⟩
  rw [pow_zero, one_mul]
  have hE2 := EisensteinSeries.hasSum_qExpansion_E2 (z := toGLIntMatrix (T.det_toMatrix_pos hD) • z)
  have h0 : HasSum (fun k : ℕ ↦ (if k = 0 then (0 : ℂ) else -2 * (σ 1 k : ℂ)) *
        𝕢 (1 : ℝ) ((toGLIntMatrix (T.det_toMatrix_pos hD) • z : ℍ) : ℂ) ^ k)
      ((EisensteinSeries.E2 (toGLIntMatrix (T.det_toMatrix_pos hD) • z) - 1) / 12) := by
    have hs1 := (hasSum_nat_add_iff' 1).mpr hE2
    simp only [Finset.sum_range_one, ite_true, pow_zero, smul_eq_mul, mul_one] at hs1
    rw [← hasSum_nat_add_iff' 1]
    simp only [Finset.sum_range_one, ite_true, zero_mul, sub_zero]
    refine (hs1.div_const (12 : ℂ)).congr_fun fun k ↦ ?_
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false,
      Function.Periodic.qParam, Complex.ofReal_one, div_one]
    ring
  refine (Function.Injective.hasSum_iff (mul_right_injective₀ ha2_pos.ne') ?_).mp ?_
  · intro r hr
    dsimp only
    split_ifs with h0r hdvd
    · rw [zero_mul]
    · exfalso; rcases hdvd with ⟨k, rfl⟩; exact hr ⟨k, rfl⟩
    · rw [zero_mul]
  · refine h0.congr_fun fun k ↦ ?_
    dsimp only [Function.comp_apply]
    by_cases hk : k = 0
    · subst hk; simp
    · have hk' : T.a ^ 2 * k ≠ 0 := mul_ne_zero ha2_pos.ne' hk
      rw [ite_eq_right hk, ite_eq_right hk', ite_eq_left (dvd_mul_right _ _),
        Nat.mul_div_right _ ha2_pos, qParam_one_upperTriMat_smul hD T z, mul_pow, pow_mul]
      ring

private lemma hasFracQExpansion_E2_sub_one_div_twelve_self :
    HasFracQExpansion (integralClosure ℤ ℂ) 1
      (fun z : ℍ ↦ (EisensteinSeries.E2 z - 1) / 12) := by
  rw [hasFracQExpansion_iff]
  let S : Subalgebra ℤ ℂ := integralClosure ℤ ℂ
  refine ⟨0, fun k ↦ if k = 0 then 0 else (-2 : ℂ) * ((σ 1 k : ℕ) : ℂ),
    fun k ↦ by
      dsimp only; split_ifs
      · exact S.zero_mem
      · exact S.mul_mem (by simp) (S.natCast_mem _),
    fun z ↦ ?_⟩
  rw [pow_zero, one_mul, Nat.cast_one]
  have hs1 := (hasSum_nat_add_iff' 1).mpr (EisensteinSeries.hasSum_qExpansion_E2 (z := z))
  simp only [Finset.sum_range_one, ite_true, pow_zero, smul_eq_mul, mul_one] at hs1
  rw [← hasSum_nat_add_iff' 1]
  simp only [Finset.sum_range_one, ite_true, zero_mul, sub_zero]
  refine (hs1.div_const (12 : ℂ)).congr_fun fun k ↦ ?_
  simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false,
    Function.Periodic.qParam, Complex.ofReal_one, div_one]
  ring

private lemma twelve_dvd_add_sq_of_dvd {n : ℕ} (hn : 1 ≤ n) {a : ℕ} (ha : a ∣ 24 * n - 1) :
    12 ∣ (24 * n - 1) + a ^ 2 := by
  have hmodD : (24 * n - 1) % 12 = 11 := by omega
  have h2 : a % 2 ≠ 0 := by
    intro h0
    have h2a : 2 ∣ a := Nat.dvd_of_mod_eq_zero h0
    have h2D : 2 ∣ 24 * n - 1 := h2a.trans ha
    omega
  have h3 : a % 3 ≠ 0 := by
    intro h0
    have h3a : 3 ∣ a := Nat.dvd_of_mod_eq_zero h0
    have h3D : 3 ∣ 24 * n - 1 := h3a.trans ha
    omega
  have ha12 : a % 12 = 1 ∨ a % 12 = 5 ∨ a % 12 = 7 ∨ a % 12 = 11 := by omega
  have hsq : a ^ 2 % 12 = 1 := by
    rw [Nat.pow_mod]
    rcases ha12 with h | h | h | h <;> simp [h]
  omega

private lemma hasFracQExpansion_E2_combo {n : ℕ} (hn : 1 ≤ n) (T : UpperTriMat (24 * n - 1)) :
    HasFracQExpansion (integralClosure ℤ ℂ) (6 * (24 * n - 1))
      (fun z : ℍ ↦
        (((24 * n - 1 : ℕ) : ℂ) * EisensteinSeries.E2 z +
          ((T.a : ℂ) ^ 2) *
            EisensteinSeries.E2 (toGLIntMatrix (T.det_toMatrix_pos (by omega)) • z)) / 12) := by
  let D : ℕ := 24 * n - 1
  have hD : 0 < D := by omega
  have h6D : 0 < 6 * D := mul_pos (by decide) hD
  let S : Subalgebra ℤ ℂ := integralClosure ℤ ℂ
  obtain ⟨q, hq⟩ := twelve_dvd_add_sq_of_dvd hn ⟨T.d, T.mul_eq.symm⟩
  have hqC : (((D : ℂ) + (T.a : ℂ) ^ 2) / 12) = (q : ℂ) := by
    have hZ : (D : ℂ) + (T.a : ℂ) ^ 2 = 12 * (q : ℂ) := by exact_mod_cast hq
    rw [hZ]; ring
  have hfun : (fun z : ℍ ↦ ((D : ℂ) * EisensteinSeries.E2 z +
        ((T.a : ℂ) ^ 2) * EisensteinSeries.E2 (toGLIntMatrix (T.det_toMatrix_pos hD) • z)) / 12) =
      fun z : ℍ ↦ (q : ℂ) +
        (D : ℂ) * ((EisensteinSeries.E2 z - 1) / 12) +
        ((T.a : ℂ) ^ 2) *
          ((EisensteinSeries.E2 (toGLIntMatrix (T.det_toMatrix_pos hD) • z) - 1) / 12) := by
    funext z; rw [← hqC]; ring
  rw [hfun]
  have hc : HasFracQExpansion S (6 * D) (fun _ : ℍ ↦ (q : ℂ)) :=
    HasFracQExpansion.const (S.natCast_mem q)
  have h1 : HasFracQExpansion S (6 * D)
      (fun z : ℍ ↦ (D : ℂ) * ((EisensteinSeries.E2 z - 1) / 12)) := by
    have h1' : HasFracQExpansion S (6 * D) (fun z : ℍ ↦ (EisensteinSeries.E2 z - 1) / 12) := by
      rw [show 6 * D = 1 * (6 * D) by ring]
      exact hasFracQExpansion_E2_sub_one_div_twelve_self.refine_level one_pos h6D
    exact h1'.smul_mem h6D (S.natCast_mem D)
  have h2 : HasFracQExpansion S (6 * D) (fun z : ℍ ↦ ((T.a : ℂ) ^ 2) *
      ((EisensteinSeries.E2 (toGLIntMatrix (T.det_toMatrix_pos hD) • z) - 1) / 12)) := by
    have h2' : HasFracQExpansion S (6 * D)
        (fun z : ℍ ↦ (EisensteinSeries.E2 (toGLIntMatrix (T.det_toMatrix_pos hD) • z) - 1) / 12) :=
      by rw [show 6 * D = D * 6 by ring]
         exact (hasFracQExpansion_E2_sub_one_div_twelve hD T).refine_level hD (by decide)
    exact h2'.smul_mem h6D (S.pow_mem (S.natCast_mem T.a) 2)
  exact (hc.add h1).add h2

private lemma normalizedDeriv_comp_shiftDiv {d : ℕ} (hd : 0 < d) (r : ℤ) (c : ℂ) (z : ℍ) :
    Derivative.normalizedDerivOfComplex
        (fun τ : ℍ ↦ c * (d : ℂ) * bruinierOnoG (shiftDivUpperHalfPlane r d hd τ)) z =
      c * Derivative.normalizedDerivOfComplex bruinierOnoG (shiftDivUpperHalfPlane r d hd z) := by
  set F : ℂ → ℂ := fun w ↦ bruinierOnoG (UpperHalfPlane.ofComplex w)
  have hd0 : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  have hlin : HasDerivAt (fun w : ℂ ↦ (w + (r : ℂ)) / (d : ℂ)) (1 / (d : ℂ)) (z : ℂ) := by
    simpa using ((hasDerivAt_id (z : ℂ)).add_const (r : ℂ)).div_const (d : ℂ)
  have hF : HasDerivAt F (deriv F ((shiftDivUpperHalfPlane r d hd z : ℍ) : ℂ))
      (((z : ℂ) + (r : ℂ)) / (d : ℂ)) := by
    rw [← coe_shiftDivUpperHalfPlane r d hd z]
    exact (differentiableOn_bruinierOnoG_ofComplex.differentiableAt
      (UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds
        (shiftDivUpperHalfPlane r d hd z).im_pos)).hasDerivAt
  have hcomp : HasDerivAt (fun w : ℂ ↦ c * (d : ℂ) * F ((w + (r : ℂ)) / (d : ℂ)))
      (c * (d : ℂ) * (deriv F ((shiftDivUpperHalfPlane r d hd z : ℍ) : ℂ) * (1 / (d : ℂ))))
      (z : ℂ) :=
    (hF.comp (z : ℂ) hlin).const_mul (c * (d : ℂ))
  have hev : (fun w : ℂ ↦ c * (d : ℂ) *
        bruinierOnoG (shiftDivUpperHalfPlane r d hd (UpperHalfPlane.ofComplex w))) =ᶠ[𝓝 (z : ℂ)]
      fun w : ℂ ↦ c * (d : ℂ) * F ((w + (r : ℂ)) / (d : ℂ)) := by
    filter_upwards [UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds z.im_pos] with w hw
    rw [UpperHalfPlane.ofComplex_apply_of_im_pos hw]
    dsimp only [F]
    congr 2
    let τ : ℍ := ⟨w, hw⟩
    rw [show (w + (r : ℂ)) / (d : ℂ) = ((shiftDivUpperHalfPlane r d hd τ : ℍ) : ℂ) from
      (coe_shiftDivUpperHalfPlane r d hd τ).symm, UpperHalfPlane.ofComplex_apply]
  rw [Derivative.normalizedDerivOfComplex, Derivative.normalizedDerivOfComplex]
  change (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
      deriv (fun w : ℂ ↦ c * (d : ℂ) *
        bruinierOnoG (shiftDivUpperHalfPlane r d hd (UpperHalfPlane.ofComplex w))) (z : ℂ) =
    c * ((2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
      deriv F ((shiftDivUpperHalfPlane r d hd z : ℍ) : ℂ))
  rw [(hcomp.congr_of_eventuallyEq hev).deriv]
  field_simp [hd0]

private lemma hasFracQExpansion_bruinierOnoIntFn_cuspRep {n : ℕ} (hn : 1 ≤ n) (i : Fin 12)
    (T : UpperTriMat (24 * n - 1)) :
    HasFracQExpansion (integralClosure ℤ ℂ) (6 * (24 * n - 1))
      (fun z : ℍ ↦ bruinierOnoIntFn (by omega) T (boCuspRep i • z)) := by
  let D : ℕ := 24 * n - 1
  have hD : 0 < D := by omega
  have h6D : 0 < 6 * D := mul_pos (by decide) hD
  let S : Subalgebra ℤ ℂ := integralClosure ℤ ℂ
  obtain ⟨ε, d, hd, r, hcases, hslash⟩ := exists_bruinierOnoG_slash_eq (boCuspRep i)
  have hd6 : d ∣ 6 := by
    rcases hcases with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> decide
  set T' : UpperTriMat D := upperTriMatRightEquiv hD (boCuspRep i) T
  have hslash_fun : (bruinierOnoG ∣[(-2 : ℤ)] boCuspRep i) =
      fun z : ℍ ↦ (ε : ℂ) * (d : ℂ) * bruinierOnoG (shiftDivUpperHalfPlane r d hd z) :=
    funext hslash
  have hfun : (fun z : ℍ ↦ bruinierOnoIntFn hD T (boCuspRep i • z)) =
      fun z : ℍ ↦ (-(D : ℂ) * (ε : ℂ)) *
          Derivative.normalizedDerivOfComplex bruinierOnoG (shiftDivUpperHalfPlane r d hd z) -
        ((ε : ℂ) * (d : ℂ)) *
          ((((D : ℂ) * EisensteinSeries.E2 z +
            ((T'.a : ℂ) ^ 2) *
              EisensteinSeries.E2 (toGLIntMatrix (T'.det_toMatrix_pos hD) • z)) / 12) *
            bruinierOnoG (shiftDivUpperHalfPlane r d hd z)) := by
    funext z
    rw [bruinierOnoIntFn_smul_SL2Z, hslash_fun, normalizedDeriv_comp_shiftDiv]
    ring
  rw [hfun]
  have h1 : HasFracQExpansion S (6 * D) (fun z : ℍ ↦ (-(D : ℂ) * (ε : ℂ)) *
      Derivative.normalizedDerivOfComplex bruinierOnoG (shiftDivUpperHalfPlane r d hd z)) :=
    (hasFracQExpansion_normalizedDeriv_bruinierOnoG_shiftDiv hD hd hd6 r).smul_mem h6D
      (S.mul_mem (S.neg_mem (S.natCast_mem D)) (S.intCast_mem ε))
  have h2 : HasFracQExpansion S (6 * D) (fun z : ℍ ↦ ((ε : ℂ) * (d : ℂ)) *
      ((((D : ℂ) * EisensteinSeries.E2 z +
        ((T'.a : ℂ) ^ 2) *
          EisensteinSeries.E2 (toGLIntMatrix (T'.det_toMatrix_pos hD) • z)) / 12) *
        bruinierOnoG (shiftDivUpperHalfPlane r d hd z))) :=
    ((hasFracQExpansion_E2_combo hn T').mul h6D
      (hasFracQExpansion_bruinierOnoG_shiftDiv hD hd hd6 r)).smul_mem h6D
      (S.mul_mem (S.intCast_mem ε) (S.natCast_mem d))
  exact h1.sub h2

private lemma E2Star_smul_SL2Z (γ : SL(2, ℤ)) (z : ℍ) :
    EisensteinSeries.E2 (γ • z) - 3 / ((Real.pi : ℂ) * ((γ • z).im : ℂ)) =
      (UpperHalfPlane.denom γ z) ^ 2 *
        (EisensteinSeries.E2 z - 3 / ((Real.pi : ℂ) * (z.im : ℂ))) := by
  have hden := UpperHalfPlane.denom_ne_zero γ z
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have him : (z.im : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr z.im_pos.ne'
  have him_smul : ((γ • z).im : ℂ) = (z.im : ℂ) / (UpperHalfPlane.denom γ z *
      starRingEnd ℂ (UpperHalfPlane.denom γ z)) := by
    have h := UpperHalfPlane.im_smul_eq_div_normSq (Matrix.SpecialLinearGroup.mapGL ℝ γ) z
    have hdet : ((Matrix.SpecialLinearGroup.mapGL ℝ γ).det : ℝ) = 1 := by
      rw [Matrix.GeneralLinearGroup.val_det_apply, Matrix.SpecialLinearGroup.mapGL_coe_matrix]
      exact (Matrix.SpecialLinearGroup.map (algebraMap ℤ ℝ) γ).2
    have hden' : UpperHalfPlane.denom (Matrix.SpecialLinearGroup.mapGL ℝ γ) z =
        UpperHalfPlane.denom γ z := rfl
    rw [hdet, abs_one, one_mul, hden'] at h
    have hnsq : (Complex.normSq (UpperHalfPlane.denom γ z) : ℂ) =
        UpperHalfPlane.denom γ z * starRingEnd ℂ (UpperHalfPlane.denom γ z) :=
      (Complex.mul_conj (UpperHalfPlane.denom γ z)).symm
    have h1 : (γ • z).im = z.im / Complex.normSq (UpperHalfPlane.denom γ z) := h
    rw [h1]; push_cast; rw [hnsq]
  have hconj : starRingEnd ℂ (UpperHalfPlane.denom γ z) =
      UpperHalfPlane.denom γ z - 2 * Complex.I * (γ 1 0 : ℂ) * (z.im : ℂ) := by
    rw [UpperHalfPlane.denom]
    change starRingEnd ℂ (((γ 1 0 : ℤ) : ℂ) * (z : ℂ) + ((γ 1 1 : ℤ) : ℂ)) =
      ((γ 1 0 : ℤ) : ℂ) * (z : ℂ) + ((γ 1 1 : ℤ) : ℂ) -
        2 * Complex.I * (γ 1 0 : ℂ) * (z.im : ℂ)
    simp only [map_add, map_mul, map_intCast]
    have hz : starRingEnd ℂ (z : ℂ) = (z : ℂ) - 2 * Complex.I * (z.im : ℂ) := by
      apply Complex.ext
      · simp
      · simp; ring
    rw [hz]; ring
  rw [E2_smul_SL2Z, him_smul, hconj]
  field_simp [hden, hpi, him]
  ring

private lemma bruinierOnoIntFn_eq_mul_bruinierOnoP_at_root {n : ℕ} (hn : 1 ≤ n)
    {Q : BinaryQuadraticForm ℤ} (hQ : IsBruinierOnoForm n Q) :
    ∃ T₀ : UpperTriMat (24 * n - 1),
      bruinierOnoIntFn (by omega) T₀ (hQ.root hn) =
        ((24 * n - 1 : ℕ) : ℂ) * bruinierOnoP (hQ.root hn) := by
  obtain ⟨ha_pos, hdisc_eq, _, _⟩ := (isBruinierOnoForm_iff n Q).mp hQ
  let D : ℕ := 24 * n - 1
  have hD : 0 < D := by omega
  have : NeZero D := ⟨hD.ne'⟩
  set τ : ℍ := hQ.root hn
  let M : Matrix (Fin 2) (Fin 2) ℤ := !![Q.b, 2 * Q.c; -2 * Q.a, -Q.b]
  have hdetM : M.det = (D : ℤ) := by
    rw [Matrix.det_fin_two_of]
    rw [BinaryQuadraticForm.discrim_def, discrim] at hdisc_eq
    have h1 : Q.b * -Q.b - 2 * Q.c * (-2 * Q.a) = -(Q.b ^ 2 - 4 * Q.a * Q.c) := by ring
    rw [h1, hdisc_eq]; omega
  have hdetM_pos : 0 < M.det := by rw [hdetM]; exact_mod_cast hD
  let T₀ : UpperTriMat D := upperTriMatOfMatrix hD M hdetM
  obtain ⟨γ, hγ⟩ := exists_SL2Z_mul_upperTriMatOfMatrix hD M hdetM
  refine ⟨T₀, ?_⟩
  have ha0 : (Q.a : ℂ) ≠ 0 := Int.cast_ne_zero.mpr ha_pos.ne'
  have hD_nonneg : (0 : ℝ) ≤ (D : ℝ) := Nat.cast_nonneg D
  have hsq : ((Real.sqrt (D : ℝ) : ℂ)) ^ 2 = (D : ℂ) := by
    exact_mod_cast Real.sq_sqrt hD_nonneg
  have hτ_val : (τ : ℂ) =
      (-(Q.b : ℂ) + (Real.sqrt (D : ℝ) : ℂ) * Complex.I) / (2 * (Q.a : ℂ)) := by
    rw [show τ = BinaryQuadraticForm.root (D := D) ⟨Q, hQ.mem_posDef hn⟩ from hQ.root_eq hn,
      BinaryQuadraticForm.coe_root]
  have hdenM : (-2 * (Q.a : ℂ)) * (τ : ℂ) + (-(Q.b : ℂ)) =
      -(Real.sqrt (D : ℝ) : ℂ) * Complex.I := by
    rw [hτ_val]; field_simp [ha0]; ring
  have hMfix : toGLIntMatrix hdetM_pos • τ = τ := by
    apply UpperHalfPlane.ext
    rw [coe_toGLIntMatrix_smul]
    simp only [M, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Int.cast_mul,
      Int.cast_ofNat, Int.cast_neg]
    have hden0 : -2 * (Q.a : ℂ) * (τ : ℂ) + -(Q.b : ℂ) ≠ 0 := by
      rw [hdenM]
      exact mul_ne_zero (neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr
        (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hD)).ne')) Complex.I_ne_zero
    have hdiscC : (Q.b : ℂ) ^ 2 - 4 * (Q.a : ℂ) * (Q.c : ℂ) = -(D : ℂ) := by
      rw [BinaryQuadraticForm.discrim_def, discrim] at hdisc_eq
      have hZ : Q.b ^ 2 - 4 * Q.a * Q.c = -(D : ℤ) := by omega
      exact_mod_cast hZ
    rw [div_eq_iff hden0, hτ_val]
    field_simp [ha0]
    have hsqI : ((Real.sqrt (D : ℝ) : ℂ) * Complex.I) ^ 2 = -(D : ℂ) := by
      rw [mul_pow, hsq, Complex.I_sq]; ring
    linear_combination hsqI - hdiscC
  have hgl : toGLIntMatrix hdetM_pos =
      Matrix.SpecialLinearGroup.mapGL ℝ γ * toGLIntMatrix (T₀.det_toMatrix_pos hD) := by
    rw [← toGLIntMatrix_SL γ, ← toGLIntMatrix_mul]
    exact toGLIntMatrix_eq_of_eq hγ
  have hγT : γ • (toGLIntMatrix (T₀.det_toMatrix_pos hD) • τ) = τ := by
    change Matrix.SpecialLinearGroup.mapGL ℝ γ • (toGLIntMatrix (T₀.det_toMatrix_pos hD) • τ) = τ
    rw [← mul_smul, ← hgl, hMfix]
  have hd₀_ne : (T₀.d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr T₀.d_pos.ne'
  have hden_γ : UpperHalfPlane.denom γ (toGLIntMatrix (T₀.det_toMatrix_pos hD) • τ : ℍ) =
      (-(Real.sqrt (D : ℝ) : ℂ) * Complex.I) / (T₀.d : ℂ) := by
    have hbot0 : -2 * Q.a = γ 1 0 * (T₀.a : ℤ) := by
      have h := congrFun (congrFun hγ 1) 0
      simp only [M, Matrix.mul_apply, Fin.sum_univ_two, UpperTriMat.toMatrix_eq, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, add_zero] at h
      exact h
    have hbot1 : -Q.b = γ 1 0 * (T₀.b : ℤ) + γ 1 1 * (T₀.d : ℤ) := by
      have h := congrFun (congrFun hγ 1) 1
      simp only [M, Matrix.mul_apply, Fin.sum_univ_two, UpperTriMat.toMatrix_eq, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one] at h
      exact h
    have hbot0C : -2 * (Q.a : ℂ) = (γ 1 0 : ℂ) * (T₀.a : ℂ) := by exact_mod_cast hbot0
    have hbot1C : -(Q.b : ℂ) = (γ 1 0 : ℂ) * (T₀.b : ℂ) + (γ 1 1 : ℂ) * (T₀.d : ℂ) := by
      exact_mod_cast hbot1
    rw [UpperHalfPlane.denom, coe_toGLIntMatrix_smul]
    simp only [UpperTriMat.toMatrix_eq, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Int.cast_natCast, Int.cast_zero, zero_mul, zero_add]
    change ((γ 1 0 : ℤ) : ℂ) * (((T₀.a : ℂ) * (τ : ℂ) + (T₀.b : ℂ)) / (T₀.d : ℂ)) +
        ((γ 1 1 : ℤ) : ℂ) =
      (-(Real.sqrt (D : ℝ) : ℂ) * Complex.I) / (T₀.d : ℂ)
    rw [← hdenM]
    field_simp [hd₀_ne]
    linear_combination -(τ : ℂ) * hbot0C - hbot1C
  have hE2Star_sum : (D : ℂ) * (EisensteinSeries.E2 τ - 3 / ((Real.pi : ℂ) * (τ.im : ℂ))) +
      ((T₀.a : ℂ) ^ 2) *
        (EisensteinSeries.E2 (toGLIntMatrix (T₀.det_toMatrix_pos hD) • τ) -
          3 / ((Real.pi : ℂ) * ((toGLIntMatrix (T₀.det_toMatrix_pos hD) • τ).im : ℂ))) = 0 := by
    have h1 := E2Star_smul_SL2Z γ (toGLIntMatrix (T₀.det_toMatrix_pos hD) • τ)
    rw [hγT, hden_γ] at h1
    have hden_sq : ((-(Real.sqrt (D : ℝ) : ℂ) * Complex.I) / (T₀.d : ℂ)) ^ 2 =
        -(D : ℂ) / (T₀.d : ℂ) ^ 2 := by
      rw [div_pow, mul_pow, neg_sq, hsq, Complex.I_sq]; ring
    rw [hden_sq] at h1
    have hmul : (T₀.a : ℂ) * (T₀.d : ℂ) = (D : ℂ) := by exact_mod_cast T₀.mul_eq
    have hcoeff : (D : ℂ) * (-(D : ℂ) / (T₀.d : ℂ) ^ 2) + (T₀.a : ℂ) ^ 2 = 0 := by
      rw [← hmul]; field_simp [hd₀_ne]; ring
    rw [h1]
    linear_combination
      (EisensteinSeries.E2 (toGLIntMatrix (T₀.det_toMatrix_pos hD) • τ) -
        3 / ((Real.pi : ℂ) * ((toGLIntMatrix (T₀.det_toMatrix_pos hD) • τ).im : ℂ))) * hcoeff
  have him_T₀ : ((toGLIntMatrix (T₀.det_toMatrix_pos hD) • τ).im : ℂ) =
      ((T₀.a : ℂ) / (T₀.d : ℂ)) * (τ.im : ℂ) := by
    have h := congrArg Complex.im (coe_toGLIntMatrix_smul (T₀.det_toMatrix_pos hD) τ)
    simp only [UpperTriMat.toMatrix_eq, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Int.cast_natCast, Int.cast_zero, zero_mul, zero_add] at h
    rw [show (T₀.d : ℂ) = ((T₀.d : ℝ) : ℂ) by norm_cast, Complex.div_ofReal_im, Complex.add_im,
      show (T₀.a : ℂ) = ((T₀.a : ℝ) : ℂ) by norm_cast, Complex.im_ofReal_mul,
      show (T₀.b : ℂ) = ((T₀.b : ℝ) : ℂ) by norm_cast, Complex.ofReal_im, add_zero] at h
    have hR : (toGLIntMatrix (T₀.det_toMatrix_pos hD) • τ).im =
        ((T₀.a : ℝ) / (T₀.d : ℝ)) * τ.im := by
      have h1 : (toGLIntMatrix (T₀.det_toMatrix_pos hD) • τ).im =
          (T₀.a : ℝ) * τ.im / (T₀.d : ℝ) := h
      rw [h1]; ring
    rw [hR]; push_cast; rfl
  have hE2_comb : ((D : ℂ) * EisensteinSeries.E2 τ +
        ((T₀.a : ℂ) ^ 2) * EisensteinSeries.E2 (toGLIntMatrix (T₀.det_toMatrix_pos hD) • τ)) / 12 =
      (D : ℂ) / (2 * (Real.pi : ℂ) * (τ.im : ℂ)) := by
    rw [him_T₀] at hE2Star_sum
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have him : (τ.im : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr τ.im_pos.ne'
    have ha₀_ne : (T₀.a : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr T₀.a_pos.ne'
    have hmul : (T₀.a : ℂ) * (T₀.d : ℂ) = (D : ℂ) := by exact_mod_cast T₀.mul_eq
    have hterm : ((T₀.a : ℂ) ^ 2) *
        (3 / ((Real.pi : ℂ) * (((T₀.a : ℂ) / (T₀.d : ℂ)) * (τ.im : ℂ)))) =
        (D : ℂ) * (3 / ((Real.pi : ℂ) * (τ.im : ℂ))) := by
      rw [← hmul]; field_simp [ha₀_ne, hd₀_ne, hpi, him]
    rw [mul_sub, mul_sub, hterm] at hE2Star_sum
    field_simp [hpi, him] at hE2Star_sum ⊢
    simp only [mul_zero] at hE2Star_sum
    linear_combination 2 * hE2Star_sum
  rw [bruinierOnoIntFn_def, bruinierOnoP_eq_neg_normalizedDeriv_sub, hE2_comb]
  ring

private lemma mdifferentiable_bruinierOnoIntPoly_coeff {D : ℕ} (hD : 0 < D) (k : ℕ) :
    MDiff (fun z : ℍ ↦ (bruinierOnoIntPoly hD z).coeff k) := by
  let f : Fin 12 × UpperTriMat D → ℍ → ℂ :=
    fun p z ↦ bruinierOnoIntFn hD p.2 (boCuspRep p.1 • z)
  exact mdifferentiable_coeff_prod_X_sub_C Finset.univ f (fun p _ ↦ by
    have hpos : 0 < (Matrix.SpecialLinearGroup.mapGL ℝ (boCuspRep p.1)).det.val := by
      rw [Matrix.GeneralLinearGroup.val_det_apply, Matrix.SpecialLinearGroup.mapGL_coe_matrix]
      rw [(Matrix.SpecialLinearGroup.map (algebraMap ℤ ℝ) (boCuspRep p.1)).2]
      exact zero_lt_one
    exact (mdifferentiable_bruinierOnoIntFn hD p.2).comp (UpperHalfPlane.mdifferentiable_smul hpos))
    k

private lemma hasFracQExpansion_bruinierOnoIntPoly_coeff {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    HasFracQExpansion (integralClosure ℤ ℂ) (6 * (24 * n - 1))
      (fun z : ℍ ↦ (bruinierOnoIntPoly (by omega : 0 < 24 * n - 1) z).coeff k) := by
  have hD : 0 < 24 * n - 1 := by omega
  have h6D : 0 < 6 * (24 * n - 1) := mul_pos (by decide) hD
  let f : Fin 12 × UpperTriMat (24 * n - 1) → ℍ → ℂ :=
    fun p z ↦ bruinierOnoIntFn hD p.2 (boCuspRep p.1 • z)
  exact hasFracQExpansion_coeff_prod_X_sub_C h6D Finset.univ f
    (fun p _ ↦ hasFracQExpansion_bruinierOnoIntFn_cuspRep hn p.1 p.2) k

/-- **Part 1c (Form-Level Algebraic Integrality)**: for every $n \ge 1$ and every Bruinier–Ono
level-$6$ quadratic form $Q$ (`IsBruinierOnoForm n Q`), the scaled singular modulus
$(24n - 1)\,\mathcal{P}(\tau_Q)$ is an algebraic integer over $\mathbb{Z}$. -/
theorem isIntegral_bruinierOnoP_root {n : ℕ} (hn : 1 ≤ n) {Q : BinaryQuadraticForm ℤ}
    (hQ : IsBruinierOnoForm n Q) :
    IsIntegral ℤ (((24 * n - 1 : ℕ) : ℂ) * bruinierOnoP (hQ.root hn)) := by
  have hD : 0 < 24 * n - 1 := by omega
  have h6D : 0 < 6 * (24 * n - 1) := mul_pos (by decide) hD
  obtain ⟨T₀, hT₀⟩ := bruinierOnoIntFn_eq_mul_bruinierOnoP_at_root hn hQ
  have hmonic : (bruinierOnoIntPoly hD (hQ.root hn)).Monic :=
    Polynomial.monic_prod_of_monic _ _ fun _ _ ↦ Polynomial.monic_X_sub_C _
  have heval : (bruinierOnoIntPoly hD (hQ.root hn)).eval
      (((24 * n - 1 : ℕ) : ℂ) * bruinierOnoP (hQ.root hn)) = 0 := by
    unfold bruinierOnoIntPoly
    rw [Polynomial.eval_prod]
    refine Finset.prod_eq_zero (Finset.mem_univ ((0 : Fin 12), T₀)) ?_
    rw [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, boCuspRep_zero, one_smul, hT₀,
      sub_self]
  exact isIntegral_of_eval_poly_eq_zero h6D (bruinierOnoIntPoly hD)
    (mdifferentiable_bruinierOnoIntPoly_coeff hD) (bruinierOnoIntPoly_smul hD)
    (hasFracQExpansion_bruinierOnoIntPoly_coeff hn) (isIntegral_j_bruinierOnoForm_root hn hQ)
    hmonic heval

/-- **Part 1c (Class-Level Algebraic Integrality)**: for every $n \ge 1$ and every $\Gamma_0(6)$
equivalence class $q \in \mathcal{Q}_n = \mathrm{BruinierOnoClassSet}\,n$, the scaled singular
modulus $(24n - 1)\,\mathrm{bruinierOnoPClass}\,hn\,q$ is an algebraic integer over $\mathbb{Z}$. -/
theorem isIntegral_bruinierOnoPClass {n : ℕ} (hn : 1 ≤ n) (q : BruinierOnoClassSet n) :
    IsIntegral ℤ (((24 * n - 1 : ℕ) : ℂ) * bruinierOnoPClass hn q) :=
  Quotient.inductionOn' q fun Q ↦ by
    rw [bruinierOnoPClass_mk]
    exact isIntegral_bruinierOnoP_root hn Q.2

end QExpAndMainTheorems

end TauCeti
end
