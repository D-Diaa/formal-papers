module

public import PaperLib.NumberTheory.VectorValuedModular.Basic
public import PaperLib.NumberTheory.VectorValuedModular.SpectralAlpha

import PaperLib.NumberTheory.ModularForms.VectorValuedModular.DimensionFormulaProof
import Mathlib.NumberTheory.ModularForms.LevelOne.DimensionFormula
import Mathlib.NumberTheory.ModularForms.NormTrace
import Mathlib.NumberTheory.ModularForms.OrderAtInfty

/-!
# The Skoruppa–Borcherds–Freitag Dimension Formula for Vector-Valued Modular Forms

For a finite-dimensional complex vector space $V$, a finite-image representation
$\rho : \mathrm{SL}_2(\mathbb{Z}) \to \mathrm{End}_{\mathbb{C}}(V)$, and an integer weight
$k \ge 2$ satisfying $\rho(-1) = (-1)^k \cdot 1$, this module proves the
Skoruppa–Borcherds–Freitag dimension formula for `ModularForm.VectorValuedModularForm` and
`ModularForm.VectorValuedCuspForm`, derives its trace-form, weight-$2$, Eisenstein-codimension,
and parity-unrestricted corollaries, and proves unconditional base cases (under standard Lean
axioms) and
hypothesis-sharpness counterexamples.

## Main declarations

* `ModularForm.sq_exp_quarter_smul_map_S`, `ModularForm.cube_exp_neg_sixth_smul_map_ST_inv`,
  `ModularForm.sq_exp_neg_sixth_smul_map_ST_inv`, `ModularForm.exists_pos_pow_map_T_eq_one`,
  `ModularForm.isOfFinOrder_map_T`, `ModularForm.modularDimensionRhs`,
  `ModularForm.cuspDimensionRhs`, `ModularForm.modularDimensionRhs_eq_alphaOrder`,
  `ModularForm.cuspDimensionRhs_eq_alphaOrder`, `ModularForm.invariantsCentralParityTwoEquiv`,
  `ModularForm.finrank_centralParitySubmodule`: monodromy orders and standard Lean axioms trace
  reductions.
* `ModularForm.finrank_vectorValuedModularForm_and_cuspForm`: canonical
  Skoruppa–Borcherds–Freitag dimension theorem for $M_k(\rho)$ and $S_k(\rho)$ ($k \ge 2$).
* `ModularForm.finrank_vectorValuedModularForm`, `ModularForm.finrank_vectorValuedCuspForm`,
  `ModularForm.finrank_vectorValuedCuspForm_two`,
  `ModularForm.finrank_vectorValuedCuspForm_two_eq_alphaOrder`,
  `ModularForm.finrank_vectorValuedModularForm_sub_cuspForm`,
  `ModularForm.finrank_vectorValuedModularForm_unrestricted`,
  `ModularForm.finrank_vectorValuedCuspForm_unrestricted`: dimension corollaries.
* `ModularForm.finrank_vectorValuedModularForm_one_of_even`,
  `ModularForm.finrank_vectorValuedModularForm_one_eq_rhs`,
  `ModularForm.finrank_vectorValuedCuspForm_one_eq_rhs`,
  `ModularForm.subsingleton_cuspForm_gamma_two_of_le_five`,
  `ModularForm.subsingleton_vectorValuedCuspForm_two_of_gamma_le_ker`,
  `ModularForm.finrank_vectorValuedCuspForm_two_eq_zero_of_gamma_le_ker`: base cases (under standard
  Lean axioms).
* `ModularForm.finrank_vectorValuedModularForm_one_thirteen_ne_rhs`,
  `ModularForm.finrank_vectorValuedModularForm_one_neg_twentyFour_ne_rhs`,
  `ModularForm.symSqRep`, `ModularForm.not_isOfFinOrder_symSqRep_T`,
  `ModularForm.not_finite_range_symSqRep`,
  `ModularForm.subsingleton_vectorValuedModularForm_symSqRep`,
  `ModularForm.subsingleton_vectorValuedCuspForm_symSqRep`,
  `ModularForm.finrank_vectorValuedModularForm_symSqRep_twelve_ne_rhs`: sharpness (under standard
  Lean axioms).
-/

public noncomputable section

universe u

open Matrix.SpecialLinearGroup UpperHalfPlane
open scoped MatrixGroups ModularForm Pointwise Topology Manifold

namespace ModularForm

/-! ### 1. Elliptic and Parabolic Monodromy Orders and Spectral Right-Hand Sides -/

section EllipticOrdersAndRhs

private lemma modularGroup_S_sq : (ModularGroup.S : SL(2, ℤ)) ^ 2 = -1 := by
  ext i j; fin_cases i <;> fin_cases j <;> decide

private lemma modularGroup_ST_inv_cube :
    ((ModularGroup.S * ModularGroup.T)⁻¹ : SL(2, ℤ)) ^ 3 = -1 := by
  have hST : (ModularGroup.S * ModularGroup.T : SL(2, ℤ)) ^ 3 = -1 := by
    ext i j; fin_cases i <;> fin_cases j <;> decide
  rw [inv_pow, hST]; ext i j; fin_cases i <;> fin_cases j <;> decide

private lemma neg_one_zpow_mul_self_complex (k : ℤ) :
    ((-1 : ℂ) ^ k) * ((-1 : ℂ) ^ k) = 1 := by rw [← mul_zpow]; norm_num

private lemma exp_quarter_sq (k : ℤ) :
    Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / 4) ^ 2 = (-1 : ℂ) ^ k := by
  rw [← Complex.exp_nat_mul]
  have harg : (2 : ℕ) * (2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) / 4) =
      (k : ℂ) * (Real.pi * Complex.I) := by push_cast; ring
  rw [harg, Complex.exp_int_mul, Complex.exp_pi_mul_I]

private lemma exp_neg_sixth_cube (k : ℤ) :
    Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) / 6) ^ 3 = (-1 : ℂ) ^ k := by
  rw [← Complex.exp_nat_mul]
  have harg : (3 : ℕ) * (-2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) / 6) =
      ((-k : ℤ) : ℂ) * (Real.pi * Complex.I) := by push_cast; ring
  rw [harg, Complex.exp_int_mul, Complex.exp_pi_mul_I, zpow_neg, ← inv_zpow, inv_neg, inv_one]

variable {V : Type u} [AddCommGroup V] [Module ℂ V]

/-- Under $\rho(-1) = (-1)^k \cdot 1$, $(\exp(2\pi i k / 4) \rho(S))^2 = 1$. -/
theorem sq_exp_quarter_smul_map_S {ρ : SL(2, ℤ) →* Module.End ℂ V} {k : ℤ}
    (hZ : ρ (-1 : SL(2, ℤ)) = ((-1 : ℂ) ^ k) • (1 : Module.End ℂ V)) :
    (Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / 4) • ρ ModularGroup.S) ^ 2 = 1 := by
  rw [smul_pow, exp_quarter_sq, ← map_pow, modularGroup_S_sq, hZ, smul_smul,
    neg_one_zpow_mul_self_complex, one_smul]

/-- Under $\rho(-1) = (-1)^k \cdot 1$, $(\exp(-2\pi i k / 6) \rho((S T)^{-1}))^3 = 1$. -/
theorem cube_exp_neg_sixth_smul_map_ST_inv {ρ : SL(2, ℤ) →* Module.End ℂ V} {k : ℤ}
    (hZ : ρ (-1 : SL(2, ℤ)) = ((-1 : ℂ) ^ k) • (1 : Module.End ℂ V)) :
    (Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) / 6) •
      ρ (ModularGroup.S * ModularGroup.T)⁻¹) ^ 3 = 1 := by
  rw [smul_pow, exp_neg_sixth_cube, ← map_pow, modularGroup_ST_inv_cube, hZ, smul_smul,
    neg_one_zpow_mul_self_complex, one_smul]

/-- Under $\rho(-1) = (-1)^k \cdot 1$, the square of $\exp(-2\pi i k / 6) \rho((S T)^{-1})$
equals $\exp(2\pi i k / 6) \rho(S T)$. -/
theorem sq_exp_neg_sixth_smul_map_ST_inv {ρ : SL(2, ℤ) →* Module.End ℂ V} {k : ℤ}
    (hZ : ρ (-1 : SL(2, ℤ)) = ((-1 : ℂ) ^ k) • (1 : Module.End ℂ V)) :
    (Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) / 6) •
      ρ (ModularGroup.S * ModularGroup.T)⁻¹) ^ 2 =
      Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / 6) •
        ρ (ModularGroup.S * ModularGroup.T) := by
  set B := Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) / 6) •
    ρ (ModularGroup.S * ModularGroup.T)⁻¹
  set C := Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / 6) • ρ (ModularGroup.S * ModularGroup.T)
  have hBC : B * C = 1 := by
    dsimp only [B, C]
    rw [smul_mul_smul_comm, ← Complex.exp_add, ← map_mul, inv_mul_cancel, map_one]
    have h0 : -2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) / 6 +
        2 * Real.pi * Complex.I * (k : ℂ) / 6 = 0 := by ring
    rw [h0, Complex.exp_zero, one_smul]
  calc
    B ^ 2 = B ^ 2 * (B * C) := by rw [hBC, mul_one]
    _ = B ^ 3 * C := by rw [← mul_assoc, ← pow_succ]
    _ = C := by rw [cube_exp_neg_sixth_smul_map_ST_inv hZ, one_mul]

/-- If $\rho$ has finite image, there exists $N > 0$ such that $\rho(T)^N = 1$. -/
theorem exists_pos_pow_map_T_eq_one {ρ : SL(2, ℤ) →* Module.End ℂ V}
    (hfin : (Set.range ρ).Finite) : ∃ N > 0, ρ ModularGroup.T ^ N = 1 := by
  have : Finite (Set.range ρ) := hfin.to_subtype
  obtain ⟨i, j, hij, heq⟩ := Finite.exists_ne_map_eq_of_infinite
    (fun n : ℕ ↦ (⟨ρ (ModularGroup.T ^ n), ModularGroup.T ^ n, rfl⟩ : Set.range ρ))
  wlog hlt : i < j generalizing i j
  · exact this j i hij.symm heq.symm (Nat.lt_of_le_of_ne (le_of_not_gt hlt) hij.symm)
  refine ⟨j - i, Nat.sub_pos_of_lt hlt, ?_⟩
  have hval : ρ (ModularGroup.T ^ i) = ρ (ModularGroup.T ^ j) := congr_arg Subtype.val heq
  have hsub : (ModularGroup.T : SL(2, ℤ)) ^ (j - i) =
      (ModularGroup.T ^ i)⁻¹ * ModularGroup.T ^ j := by
    rw [eq_inv_mul_iff_mul_eq, ← pow_add, Nat.add_sub_of_le hlt.le]
  rw [← map_pow, hsub, map_mul, ← hval, ← map_mul, inv_mul_cancel, map_one]

/-- If $\rho$ has finite image, $\rho(T)$ has finite multiplicative order. -/
theorem isOfFinOrder_map_T {ρ : SL(2, ℤ) →* Module.End ℂ V} (hfin : (Set.range ρ).Finite) :
    IsOfFinOrder (ρ ModularGroup.T) :=
  let ⟨N, hN, hpow⟩ := exists_pos_pow_map_T_eq_one hfin
  isOfFinOrder_iff_pow_eq_one.mpr ⟨N, hN, hpow⟩

/-- The Skoruppa–Borcherds–Freitag spectral expression for $\dim_{\mathbb{C}} M_k(\rho)$. -/
def modularDimensionRhs (ρ : SL(2, ℤ) →* Module.End ℂ V) (k : ℤ) : ℂ :=
  (Module.finrank ℂ V : ℂ) + (Module.finrank ℂ V : ℂ) * (k : ℂ) / 12 -
    LinearMap.spectralAlpha (Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / 4) • ρ ModularGroup.S)
    - LinearMap.spectralAlpha (Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) / 6) •
        ρ (ModularGroup.S * ModularGroup.T)⁻¹) - LinearMap.spectralAlpha (ρ ModularGroup.T)

theorem modularDimensionRhs_def (ρ : SL(2, ℤ) →* Module.End ℂ V) (k : ℤ) :
    modularDimensionRhs ρ k =
      (Module.finrank ℂ V : ℂ) + (Module.finrank ℂ V : ℂ) * (k : ℂ) / 12 -
        LinearMap.spectralAlpha
          (Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / 4) • ρ ModularGroup.S) -
        LinearMap.spectralAlpha (Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) / 6) •
          ρ (ModularGroup.S * ModularGroup.T)⁻¹) - LinearMap.spectralAlpha (ρ ModularGroup.T) := by
  rfl

/-- The Skoruppa–Borcherds–Freitag spectral expression for $\dim_{\mathbb{C}} S_k(\rho)$. -/
def cuspDimensionRhs (ρ : SL(2, ℤ) →* Module.End ℂ V) (k : ℤ) : ℂ :=
  modularDimensionRhs ρ k - (Module.finrank ℂ (LinearMap.ker (ρ ModularGroup.T - 1)) : ℂ) +
    if k = 2 then (Module.finrank ℂ (Representation.invariants ρ) : ℂ) else 0

theorem cuspDimensionRhs_def (ρ : SL(2, ℤ) →* Module.End ℂ V) (k : ℤ) :
    cuspDimensionRhs ρ k = modularDimensionRhs ρ k -
      (Module.finrank ℂ (LinearMap.ker (ρ ModularGroup.T - 1)) : ℂ) +
      if k = 2 then (Module.finrank ℂ (Representation.invariants ρ) : ℂ) else 0 := by rfl

/-- Under $\rho(-1) = (-1)^k \cdot 1$ on finite-dimensional $V$, `ModularForm.modularDimensionRhs`
rewrites via `LinearMap.alphaOrderTwo` and `LinearMap.alphaOrderThree`. -/
theorem modularDimensionRhs_eq_alphaOrder [FiniteDimensional ℂ V]
    {ρ : SL(2, ℤ) →* Module.End ℂ V} {k : ℤ}
    (hZ : ρ (-1 : SL(2, ℤ)) = ((-1 : ℂ) ^ k) • (1 : Module.End ℂ V)) :
    modularDimensionRhs ρ k = (Module.finrank ℂ V : ℂ) + (Module.finrank ℂ V : ℂ) * (k : ℂ) / 12 -
      LinearMap.alphaOrderTwo (Module.finrank ℂ V : ℂ) (LinearMap.trace ℂ V
        (Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / 4) • ρ ModularGroup.S)) -
      LinearMap.alphaOrderThree (Module.finrank ℂ V : ℂ) (LinearMap.trace ℂ V
        (Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / 6) •
          ρ (ModularGroup.S * ModularGroup.T))) - LinearMap.spectralAlpha (ρ ModularGroup.T) := by
  rw [modularDimensionRhs_def,
    LinearMap.spectralAlpha_of_pow_two_eq_one (sq_exp_quarter_smul_map_S hZ),
    LinearMap.spectralAlpha_of_pow_three_eq_one (cube_exp_neg_sixth_smul_map_ST_inv hZ),
    sq_exp_neg_sixth_smul_map_ST_inv hZ]

/-- Under $\rho(-1) = (-1)^k \cdot 1$ on finite-dimensional $V$, `ModularForm.cuspDimensionRhs`
rewrites via `LinearMap.alphaOrderTwo` and `LinearMap.alphaOrderThree`. -/
theorem cuspDimensionRhs_eq_alphaOrder [FiniteDimensional ℂ V]
    {ρ : SL(2, ℤ) →* Module.End ℂ V} {k : ℤ}
    (hZ : ρ (-1 : SL(2, ℤ)) = ((-1 : ℂ) ^ k) • (1 : Module.End ℂ V)) :
    cuspDimensionRhs ρ k = (Module.finrank ℂ V : ℂ) + (Module.finrank ℂ V : ℂ) * (k : ℂ) / 12 -
      LinearMap.alphaOrderTwo (Module.finrank ℂ V : ℂ) (LinearMap.trace ℂ V
        (Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / 4) • ρ ModularGroup.S)) -
      LinearMap.alphaOrderThree (Module.finrank ℂ V : ℂ) (LinearMap.trace ℂ V
        (Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / 6) •
          ρ (ModularGroup.S * ModularGroup.T))) - LinearMap.spectralAlpha (ρ ModularGroup.T) -
      (Module.finrank ℂ (LinearMap.ker (ρ ModularGroup.T - 1)) : ℂ) +
      if k = 2 then (Module.finrank ℂ (Representation.invariants ρ) : ℂ) else 0 := by
  rw [cuspDimensionRhs_def, modularDimensionRhs_eq_alphaOrder hZ]

/-- Canonical $\mathbb{C}$-linear equivalence identifying the global invariants of
`centralParityRep ρ 2` with `Representation.invariants ρ` at weight $k = 2$. -/
def invariantsCentralParityTwoEquiv (ρ : SL(2, ℤ) →* Module.End ℂ V) :
    Representation.invariants (centralParityRep ρ 2) ≃ₗ[ℂ] Representation.invariants ρ where
  toFun v := ⟨(v.1 : V), Representation.mem_invariants _ _ |>.mpr fun M ↦
    (coe_centralParityRep_apply ρ 2 M v.1).symm.trans (congr_arg Subtype.val (v.2 M))⟩
  invFun w := ⟨⟨(w : V), mem_centralParitySubmodule_iff.mpr <| by
      simpa using w.2 (-1 : SL(2, ℤ))⟩,
    Representation.mem_invariants _ _ |>.mpr fun M ↦
      Subtype.ext ((coe_centralParityRep_apply ρ 2 M _).trans (w.2 M))⟩
  left_inv _ := by ext; rfl
  right_inv _ := by ext; rfl
  map_add' _ _ := by ext; rfl
  map_smul' _ _ := by ext; rfl

theorem invariantsCentralParityTwoEquiv_def (ρ : SL(2, ℤ) →* Module.End ℂ V)
    (v : Representation.invariants (centralParityRep ρ 2)) :
    (invariantsCentralParityTwoEquiv ρ v : V) = (v.1 : V) := by rfl

@[simp, grind =] theorem coe_invariantsCentralParityTwoEquiv_apply
    (ρ : SL(2, ℤ) →* Module.End ℂ V) (v : Representation.invariants (centralParityRep ρ 2)) :
    (invariantsCentralParityTwoEquiv ρ v : V) = (v.1 : V) := by rfl

@[simp, grind =] theorem coe_invariantsCentralParityTwoEquiv_symm_apply
    (ρ : SL(2, ℤ) →* Module.End ℂ V) (w : Representation.invariants ρ) :
    (((invariantsCentralParityTwoEquiv ρ).symm w :
      Representation.invariants (centralParityRep ρ 2)).1 : V) = (w : V) := by rfl

/-- Closed-form trace formula $\dim_{\mathbb{C}} V_k^+ = \frac{1}{2}(\dim_{\mathbb{C}} V +
(-1)^k \mathrm{tr}(\rho(-1)))$ for `centralParitySubmodule ρ k`. -/
theorem finrank_centralParitySubmodule [FiniteDimensional ℂ V]
    (ρ : SL(2, ℤ) →* Module.End ℂ V) (k : ℤ) :
    (Module.finrank ℂ (centralParitySubmodule ρ k) : ℂ) =
      ((Module.finrank ℂ V : ℂ) + ((-1 : ℂ) ^ k) * LinearMap.trace ℂ V (ρ (-1 : SL(2, ℤ)))) /
        2 := by
  set M : Module.End ℂ V := ((-1 : ℂ) ^ k) • ρ (-1 : SL(2, ℤ))
  have hM2 : M ^ 2 = 1 := by
    dsimp only [M]
    rw [smul_pow, sq ((-1 : ℂ) ^ k), neg_one_zpow_mul_self_complex, one_smul, ← map_pow,
      show (-1 : SL(2, ℤ)) ^ 2 = 1 by decide, map_one]
  have hker : centralParitySubmodule ρ k = LinearMap.ker (M - 1) := by
    ext v
    rw [mem_centralParitySubmodule_iff, LinearMap.mem_ker, LinearMap.sub_apply,
      one_apply_eq_self, sub_eq_zero]
    dsimp only [M]; rw [LinearMap.smul_apply]
    refine ⟨fun hv ↦ by rw [hv, smul_smul, neg_one_zpow_mul_self_complex, one_smul], fun hv ↦ ?_⟩
    calc
      ρ (-1 : SL(2, ℤ)) v = (((-1 : ℂ) ^ k) * ((-1 : ℂ) ^ k)) • ρ (-1 : SL(2, ℤ)) v := by
        rw [neg_one_zpow_mul_self_complex, one_smul]
      _ = ((-1 : ℂ) ^ k) • v := by rw [mul_smul, hv]
  have hdim : (Module.finrank ℂ V : ℂ) = (Module.finrank ℂ (LinearMap.ker (M - 1)) : ℂ) +
      (Module.finrank ℂ (LinearMap.ker (M + 1)) : ℂ) := by
    exact_mod_cast LinearMap.finrank_eq_finrank_ker_sub_one_add_ker_add_one hM2
  have htr := LinearMap.trace_eq_finrank_sub_of_pow_two_eq_one hM2
  have htrM : LinearMap.trace ℂ V M = ((-1 : ℂ) ^ k) * LinearMap.trace ℂ V (ρ (-1 : SL(2, ℤ))) := by
    dsimp only [M]; rw [map_smul, smul_eq_mul]
  rw [hker]; linear_combination (-(1 / 2 : ℂ)) * hdim - (1 / 2 : ℂ) * htr + (1 / 2 : ℂ) * htrM

end EllipticOrdersAndRhs

/-! ### 2. The Skoruppa–Borcherds–Freitag Dimension Theorem -/

/-- **Skoruppa–Borcherds–Freitag Dimension Formula**: for a finite-dimensional complex vector
space $V$, a homomorphism $\rho : \mathrm{SL}_2(\mathbb{Z}) \to \mathrm{End}_{\mathbb{C}}(V)$ with
finite image, and an integer weight $k \ge 2$ satisfying $\rho(-1) = (-1)^k \cdot 1$, the complex
dimensions of $M_k(\rho)$ and $S_k(\rho)$ are given in terms of $d = \dim_{\mathbb{C}} V$, the
elliptic and parabolic spectral phase invariants $\alpha$, $\ker(\rho(T) - 1)$, and (when $k = 2$)
$V^{\mathrm{SL}_2(\mathbb{Z})}$, following Skoruppa (1985), Eholzer–Skoruppa (1995), Borcherds
(2000), and Freitag (2012). -/
theorem finrank_vectorValuedModularForm_and_cuspForm
    {V : Type u} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : SL(2, ℤ) →* Module.End ℂ V) (hfin : (Set.range ρ).Finite)
    {k : ℤ} (hk : 2 ≤ k)
    (hZ : ρ (-1 : SL(2, ℤ)) = ((-1 : ℂ) ^ k) • (1 : Module.End ℂ V)) :
    ((Module.finrank ℂ (VectorValuedModularForm ρ k) : ℂ) =
      (Module.finrank ℂ V : ℂ) + (Module.finrank ℂ V : ℂ) * (k : ℂ) / 12 -
        LinearMap.spectralAlpha
          (Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / 4) • ρ ModularGroup.S) -
        LinearMap.spectralAlpha
          (Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) / 6) •
            ρ (ModularGroup.S * ModularGroup.T)⁻¹) -
        LinearMap.spectralAlpha (ρ ModularGroup.T)) ∧
    ((Module.finrank ℂ (VectorValuedCuspForm ρ k) : ℂ) =
      (Module.finrank ℂ V : ℂ) + (Module.finrank ℂ V : ℂ) * (k : ℂ) / 12 -
        LinearMap.spectralAlpha
          (Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / 4) • ρ ModularGroup.S) -
        LinearMap.spectralAlpha
          (Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) / 6) •
            ρ (ModularGroup.S * ModularGroup.T)⁻¹) -
        LinearMap.spectralAlpha (ρ ModularGroup.T) -
        (Module.finrank ℂ (LinearMap.ker (ρ ModularGroup.T - 1)) : ℂ) +
        if k = 2 then (Module.finrank ℂ (Representation.invariants ρ) : ℂ) else 0) :=
  PaperLib.VectorValuedModular.finrank_vectorValuedModularForm_and_cuspForm_proof ρ hfin hk hZ

/-! ### 3. Trace Formulas, Weight-$2$ Specializations, and Unrestricted Parity Corollaries -/

section Corollaries

variable {V : Type u} [AddCommGroup V] [Module ℂ V]

private lemma exp_quarter_two :
    Complex.exp (2 * Real.pi * Complex.I * ((2 : ℤ) : ℂ) / 4) = -1 := by
  have h : 2 * (Real.pi : ℂ) * Complex.I * ((2 : ℤ) : ℂ) / 4 = Real.pi * Complex.I := by
    push_cast; ring
  rw [h, Complex.exp_pi_mul_I]

private lemma exp_neg_sixth_two :
    Complex.exp (-2 * Real.pi * Complex.I * ((2 : ℤ) : ℂ) / 6) =
      Complex.exp (-2 * Real.pi * Complex.I / 3) := by congr 1; push_cast; ring

private lemma exp_sixth_two :
    Complex.exp (2 * Real.pi * Complex.I * ((2 : ℤ) : ℂ) / 6) =
      Complex.exp (2 * Real.pi * Complex.I / 3) := by congr 1; push_cast; ring

private lemma parity_two_of_eq_one {ρ : SL(2, ℤ) →* Module.End ℂ V}
    (hZ : ρ (-1 : SL(2, ℤ)) = 1) :
    ρ (-1 : SL(2, ℤ)) = ((-1 : ℂ) ^ (2 : ℤ)) • (1 : Module.End ℂ V) := by simpa using hZ

variable [FiniteDimensional ℂ V]

/-- Dimension formula for $M_k(\rho)$ ($k \ge 2$) when $\rho(\mathrm{SL}_2(\mathbb{Z}))$ is finite
and $\rho(-1) = (-1)^k \cdot 1$. -/
theorem finrank_vectorValuedModularForm (ρ : SL(2, ℤ) →* Module.End ℂ V)
    (hfin : (Set.range ρ).Finite) {k : ℤ} (hk : 2 ≤ k)
    (hZ : ρ (-1 : SL(2, ℤ)) = ((-1 : ℂ) ^ k) • (1 : Module.End ℂ V)) :
    (Module.finrank ℂ (VectorValuedModularForm ρ k) : ℂ) =
      (Module.finrank ℂ V : ℂ) + (Module.finrank ℂ V : ℂ) * (k : ℂ) / 12 -
        LinearMap.spectralAlpha
          (Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / 4) • ρ ModularGroup.S) -
        LinearMap.spectralAlpha (Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) / 6) •
          ρ (ModularGroup.S * ModularGroup.T)⁻¹) - LinearMap.spectralAlpha (ρ ModularGroup.T) :=
  (finrank_vectorValuedModularForm_and_cuspForm ρ hfin hk hZ).1

/-- Dimension formula for $S_k(\rho)$ ($k \ge 2$) when $\rho(\mathrm{SL}_2(\mathbb{Z}))$ is finite
and $\rho(-1) = (-1)^k \cdot 1$. -/
theorem finrank_vectorValuedCuspForm (ρ : SL(2, ℤ) →* Module.End ℂ V)
    (hfin : (Set.range ρ).Finite) {k : ℤ} (hk : 2 ≤ k)
    (hZ : ρ (-1 : SL(2, ℤ)) = ((-1 : ℂ) ^ k) • (1 : Module.End ℂ V)) :
    (Module.finrank ℂ (VectorValuedCuspForm ρ k) : ℂ) =
      (Module.finrank ℂ V : ℂ) + (Module.finrank ℂ V : ℂ) * (k : ℂ) / 12 -
        LinearMap.spectralAlpha
          (Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / 4) • ρ ModularGroup.S) -
        LinearMap.spectralAlpha (Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) / 6) •
          ρ (ModularGroup.S * ModularGroup.T)⁻¹) - LinearMap.spectralAlpha (ρ ModularGroup.T) -
        (Module.finrank ℂ (LinearMap.ker (ρ ModularGroup.T - 1)) : ℂ) +
        if k = 2 then (Module.finrank ℂ (Representation.invariants ρ) : ℂ) else 0 :=
  (finrank_vectorValuedModularForm_and_cuspForm ρ hfin hk hZ).2

/-- Weight-$2$ specialization of `ModularForm.finrank_vectorValuedCuspForm` when $\rho(-1) = 1$. -/
theorem finrank_vectorValuedCuspForm_two (ρ : SL(2, ℤ) →* Module.End ℂ V)
    (hfin : (Set.range ρ).Finite) (hZ : ρ (-1 : SL(2, ℤ)) = 1) :
    (Module.finrank ℂ (VectorValuedCuspForm ρ 2) : ℂ) =
      (Module.finrank ℂ V : ℂ) + (Module.finrank ℂ V : ℂ) / 6 -
        LinearMap.spectralAlpha ((-1 : ℂ) • ρ ModularGroup.S) -
        LinearMap.spectralAlpha (Complex.exp (-2 * Real.pi * Complex.I / 3) •
          ρ (ModularGroup.S * ModularGroup.T)⁻¹) - LinearMap.spectralAlpha (ρ ModularGroup.T) -
        (Module.finrank ℂ (LinearMap.ker (ρ ModularGroup.T - 1)) : ℂ) +
        (Module.finrank ℂ (Representation.invariants ρ) : ℂ) := by
  have h := finrank_vectorValuedCuspForm ρ hfin (le_refl 2) (parity_two_of_eq_one hZ)
  rw [exp_quarter_two, exp_neg_sixth_two] at h; simp only [↓reduceIte] at h; rw [h]; push_cast; ring

/-- Freitag's weight-$2$ cusp-form dimension formula in terms of `LinearMap.alphaOrderTwo` and
`LinearMap.alphaOrderThree` when $\rho(-1) = 1$. -/
theorem finrank_vectorValuedCuspForm_two_eq_alphaOrder
    (ρ : SL(2, ℤ) →* Module.End ℂ V) (hfin : (Set.range ρ).Finite) (hZ : ρ (-1 : SL(2, ℤ)) = 1) :
    (Module.finrank ℂ (VectorValuedCuspForm ρ 2) : ℂ) =
      (Module.finrank ℂ V : ℂ) + (Module.finrank ℂ V : ℂ) / 6 -
        LinearMap.alphaOrderTwo (Module.finrank ℂ V : ℂ)
          (LinearMap.trace ℂ V ((-1 : ℂ) • ρ ModularGroup.S)) -
        LinearMap.alphaOrderThree (Module.finrank ℂ V : ℂ) (LinearMap.trace ℂ V
          (Complex.exp (2 * Real.pi * Complex.I / 3) • ρ (ModularGroup.S * ModularGroup.T))) -
        LinearMap.spectralAlpha (ρ ModularGroup.T) -
        (Module.finrank ℂ (LinearMap.ker (ρ ModularGroup.T - 1)) : ℂ) +
        (Module.finrank ℂ (Representation.invariants ρ) : ℂ) := by
  have h := (finrank_vectorValuedCuspForm ρ hfin (le_refl 2) (parity_two_of_eq_one hZ)).trans
    (cuspDimensionRhs_eq_alphaOrder (parity_two_of_eq_one hZ))
  rw [exp_quarter_two, exp_sixth_two] at h; simp only [↓reduceIte] at h; rw [h]; push_cast; ring

/-- **Eisenstein codimension formula**: for finite-image $\rho$, $k \ge 2$, and
$\rho(-1) = (-1)^k \cdot 1$, the codimension $\dim_{\mathbb{C}} M_k(\rho) -
\dim_{\mathbb{C}} S_k(\rho)$ equals $\dim_{\mathbb{C}} \ker(\rho(T) - 1) -
\delta_{k, 2} \dim_{\mathbb{C}} V^{\mathrm{SL}_2(\mathbb{Z})}$. -/
theorem finrank_vectorValuedModularForm_sub_cuspForm
    (ρ : SL(2, ℤ) →* Module.End ℂ V) (hfin : (Set.range ρ).Finite) {k : ℤ} (hk : 2 ≤ k)
    (hZ : ρ (-1 : SL(2, ℤ)) = ((-1 : ℂ) ^ k) • (1 : Module.End ℂ V)) :
    (Module.finrank ℂ (VectorValuedModularForm ρ k) : ℂ) -
        (Module.finrank ℂ (VectorValuedCuspForm ρ k) : ℂ) =
      (Module.finrank ℂ (LinearMap.ker (ρ ModularGroup.T - 1)) : ℂ) -
        if k = 2 then (Module.finrank ℂ (Representation.invariants ρ) : ℂ) else 0 := by
  rw [finrank_vectorValuedModularForm ρ hfin hk hZ, finrank_vectorValuedCuspForm ρ hfin hk hZ]; ring

/-- **Unrestricted modular-form dimension formula** for any finite-image $\rho$ and weight $k \ge 2$
(without assuming $\rho(-1) = (-1)^k \cdot 1$), via `centralParityRep ρ k`. -/
theorem finrank_vectorValuedModularForm_unrestricted
    (ρ : SL(2, ℤ) →* Module.End ℂ V) (hfin : (Set.range ρ).Finite) {k : ℤ} (hk : 2 ≤ k) :
    (Module.finrank ℂ (VectorValuedModularForm ρ k) : ℂ) =
      (Module.finrank ℂ (centralParitySubmodule ρ k) : ℂ) +
        (Module.finrank ℂ (centralParitySubmodule ρ k) : ℂ) * (k : ℂ) / 12 -
        LinearMap.spectralAlpha (Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / 4) •
          centralParityRep ρ k ModularGroup.S) -
        LinearMap.spectralAlpha (Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) / 6) •
          centralParityRep ρ k (ModularGroup.S * ModularGroup.T)⁻¹) -
        LinearMap.spectralAlpha (centralParityRep ρ k ModularGroup.T) := by
  rw [centralParityModularFormEquiv.finrank_eq]
  exact finrank_vectorValuedModularForm (centralParityRep ρ k)
    (finite_range_centralParityRep k hfin) hk (centralParityRep_neg_one ρ k)

/-- **Unrestricted cusp-form dimension formula** for any finite-image $\rho$ and weight $k \ge 2$
(without assuming $\rho(-1) = (-1)^k \cdot 1$), via `centralParityRep ρ k` and
`Representation.invariants ρ`. -/
theorem finrank_vectorValuedCuspForm_unrestricted
    (ρ : SL(2, ℤ) →* Module.End ℂ V) (hfin : (Set.range ρ).Finite) {k : ℤ} (hk : 2 ≤ k) :
    (Module.finrank ℂ (VectorValuedCuspForm ρ k) : ℂ) =
      (Module.finrank ℂ (centralParitySubmodule ρ k) : ℂ) +
        (Module.finrank ℂ (centralParitySubmodule ρ k) : ℂ) * (k : ℂ) / 12 -
        LinearMap.spectralAlpha (Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / 4) •
          centralParityRep ρ k ModularGroup.S) -
        LinearMap.spectralAlpha (Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) / 6) •
          centralParityRep ρ k (ModularGroup.S * ModularGroup.T)⁻¹) -
        LinearMap.spectralAlpha (centralParityRep ρ k ModularGroup.T) -
        (Module.finrank ℂ (LinearMap.ker (centralParityRep ρ k ModularGroup.T - 1)) : ℂ) +
        if k = 2 then (Module.finrank ℂ (Representation.invariants ρ) : ℂ) else 0 := by
  rw [centralParityCuspFormEquiv.finrank_eq,
    finrank_vectorValuedCuspForm (centralParityRep ρ k)
      (finite_range_centralParityRep k hfin) hk (centralParityRep_neg_one ρ k)]
  by_cases hk2 : k = 2
  · subst hk2; simp only [↓reduceIte, (invariantsCentralParityTwoEquiv ρ).finrank_eq]
  · simp only [hk2, ↓reduceIte]

end Corollaries

/-! ### 4. Unconditional Base Cases (under standard Lean axioms) -/

section BaseCases

private lemma spectralAlpha_exp_int_div_smul_one {m : ℕ} (hm : 0 < m) (a : ℤ) :
    LinearMap.spectralAlpha (Complex.exp (2 * Real.pi * Complex.I * (a : ℂ) / (m : ℂ)) •
      (1 : Module.End ℂ ℂ)) = (((a % (m : ℤ)).toNat : ℂ) / (m : ℂ)) := by
  have hmZ : (0 : ℤ) < (m : ℤ) := Nat.cast_pos.mpr hm
  have hmC : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  set j : ℕ := (a % (m : ℤ)).toNat
  have hj_cast : (j : ℤ) = a % (m : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg a hmZ.ne')
  have hj_lt : j < m := Nat.cast_lt.mp (hj_cast ▸ Int.emod_lt_of_pos a hmZ)
  have ha_eq : (a : ℂ) = (j : ℂ) + (m : ℂ) * ((a / (m : ℤ) : ℤ) : ℂ) := by
    have hZ := (Int.emod_add_mul_ediv a (m : ℤ)).symm
    rw [← hj_cast] at hZ; exact_mod_cast hZ
  have hexp : Complex.exp (2 * Real.pi * Complex.I * (a : ℂ) / (m : ℂ)) =
      Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) / (m : ℂ)) := by
    have hsplit : 2 * (Real.pi : ℂ) * Complex.I * (a : ℂ) / (m : ℂ) =
        ((a / (m : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) +
          2 * Real.pi * Complex.I * (j : ℂ) / (m : ℂ) := by rw [ha_eq]; field_simp [hmC]; ring
    rw [hsplit, Complex.exp_add, Complex.exp_int_mul, Complex.exp_two_pi_mul_I, one_zpow, one_mul]
  rw [hexp, LinearMap.spectralAlpha_exp_smul_one hj_lt, Module.finrank_self, Nat.cast_one, mul_one]

private lemma finrank_ker_trivial_T_sub_one :
    Module.finrank ℂ
      (LinearMap.ker ((1 : SL(2, ℤ) →* Module.End ℂ ℂ) ModularGroup.T - 1)) = 1 := by
  rw [MonoidHom.one_apply, sub_self, LinearMap.ker_zero, finrank_top, Module.finrank_self]

private lemma finrank_invariants_trivial :
    Module.finrank ℂ (Representation.invariants (1 : SL(2, ℤ) →* Module.End ℂ ℂ)) = 1 := by
  have htop : Representation.invariants (1 : SL(2, ℤ) →* Module.End ℂ ℂ) = ⊤ := by
    rw [eq_top_iff]; intro v _; exact Representation.mem_invariants _ _ |>.mpr fun _ ↦ rfl
  rw [htop, finrank_top, Module.finrank_self]

private lemma finrank_modularForm_levelOne_nat (n : ℕ) (hn : Even n) :
    Module.finrank ℂ (ModularForm 𝒮ℒ (n : ℤ)) =
      if n % 12 = 2 then n / 12 else n / 12 + 1 := by
  have hrank := ModularForm.dimension_level_one n hn
  have hmod : (n ≡ 2 [MOD 12]) ↔ n % 12 = 2 := Iff.rfl
  rw [if_congr hmod rfl rfl] at hrank
  apply Module.finrank_eq_of_rank_eq
  split_ifs at hrank ⊢ <;> simpa using hrank

/-- **Unconditional level-$1$ scalar dimension formula**: for every even integer weight $k \ge 2$,
`VectorValuedModularForm 1 k` on $V = \mathbb{C}$ has dimension $\lfloor k / 12 \rfloor$ when
$k \equiv 2 \pmod{12}$ and $\lfloor k / 12 \rfloor + 1$ otherwise, proved under standard Lean
axioms. -/
theorem finrank_vectorValuedModularForm_one_of_even {k : ℤ} (hk : 2 ≤ k) (heven : Even k) :
    Module.finrank ℂ (VectorValuedModularForm (1 : SL(2, ℤ) →* Module.End ℂ ℂ) k) =
      if k % 12 = 2 then (k / 12).toNat else (k / 12).toNat + 1 := by
  have hk0 : 0 ≤ k := by omega
  lift k to ℕ using hk0
  have hn : Even k := by rcases heven with ⟨m, hm⟩; refine ⟨m.toNat, ?_⟩; omega
  rw [vectorValuedModularFormOneEquiv.finrank_eq, finrank_modularForm_levelOne_nat k hn]
  have hmod : ((k : ℤ) % 12 = 2) ↔ k % 12 = 2 := by omega
  have hdiv : ((k : ℤ) / 12).toNat = k / 12 := by omega
  rw [if_congr hmod rfl rfl, hdiv]

/-- **Unconditional verification of the modular-form dimension formula on $V = \mathbb{C}$,
$\rho = 1$** for all even weights $k \ge 2$ under standard Lean axioms. -/
theorem finrank_vectorValuedModularForm_one_eq_rhs {k : ℤ} (hk : 2 ≤ k) (heven : Even k) :
    (Module.finrank ℂ (VectorValuedModularForm (1 : SL(2, ℤ) →* Module.End ℂ ℂ) k) : ℂ) =
      modularDimensionRhs (1 : SL(2, ℤ) →* Module.End ℂ ℂ) k := by
  rw [finrank_vectorValuedModularForm_one_of_even hk heven, modularDimensionRhs_def,
    MonoidHom.one_apply, MonoidHom.one_apply, MonoidHom.one_apply, LinearMap.spectralAlpha_one,
    Module.finrank_self, Nat.cast_one]
  have hneg : -2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) / 6 =
      2 * Real.pi * Complex.I * ((-k : ℤ) : ℂ) / ((6 : ℕ) : ℂ) := by push_cast; ring
  have hpos : 2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) / 4 =
      2 * Real.pi * Complex.I * (k : ℂ) / ((4 : ℕ) : ℂ) := by push_cast; ring
  rw [hpos, hneg, spectralAlpha_exp_int_div_smul_one (by norm_num : 0 < 4) k,
    spectralAlpha_exp_int_div_smul_one (by norm_num : 0 < 6) (-k)]
  norm_num only [Nat.cast_ofNat]
  set q : ℕ := (k / 12).toNat
  have hq : (q : ℤ) = k / 12 := Int.toNat_of_nonneg (by omega)
  rcases heven with ⟨m, hm⟩
  have hrem : k % 12 = 0 ∨ k % 12 = 2 ∨ k % 12 = 4 ∨ k % 12 = 6 ∨ k % 12 = 8 ∨ k % 12 = 10 := by
    omega
  rcases hrem with hr | hr | hr | hr | hr | hr
  all_goals
    have hk_eq : (k : ℂ) = 12 * (q : ℂ) + ((k % 12 : ℤ) : ℂ) := by
      have hdiv : k = 12 * (q : ℤ) + k % 12 := by omega
      exact_mod_cast hdiv
    have h4 : (k % 4).toNat = ((k % 12) % 4).toNat := by omega
    have h6 : (-k % 6).toNat = (-(k % 12) % 6).toNat := by omega
    rw [hr] at hk_eq h4 h6 ⊢; rw [h4, h6, hk_eq]; norm_num; ring

/-- **Unconditional verification of the cusp-form dimension formula on $V = \mathbb{C}$,
$\rho = 1$** for all even weights $k \ge 2$ under standard Lean axioms. -/
theorem finrank_vectorValuedCuspForm_one_eq_rhs {k : ℤ} (hk : 2 ≤ k) (heven : Even k) :
    (Module.finrank ℂ (VectorValuedCuspForm (1 : SL(2, ℤ) →* Module.End ℂ ℂ) k) : ℂ) =
      cuspDimensionRhs (1 : SL(2, ℤ) →* Module.End ℂ ℂ) k := by
  rw [cuspDimensionRhs_def, ← finrank_vectorValuedModularForm_one_eq_rhs hk heven,
    finrank_ker_trivial_T_sub_one, finrank_invariants_trivial,
    vectorValuedCuspFormOneEquiv.finrank_eq, vectorValuedModularFormOneEquiv.finrank_eq]
  have hk0 : 0 ≤ k := by omega
  lift k to ℕ using hk0
  have hn : Even k := by rcases heven with ⟨m, hm⟩; refine ⟨m.toNat, ?_⟩; omega
  by_cases hk2 : k = 2
  · subst hk2
    have hlt12 : (2 : ℤ) < 12 := by norm_num
    have hr0 : Module.finrank ℂ (CuspForm 𝒮ℒ 2) = 0 :=
      Module.finrank_eq_of_rank_eq (by simpa using CuspForm.rank_eq_zero_of_weight_lt_twelve hlt12)
    have hm0 : Module.finrank ℂ (ModularForm 𝒮ℒ 2) = 0 := by
      simpa using finrank_modularForm_levelOne_nat 2 (by decide)
    norm_num; rw [Nat.cast_ofNat, hr0, hm0]
  · have hk3 : 3 ≤ k := by rcases hn with ⟨m, rfl⟩; omega
    have : FiniteDimensional ℂ (CuspForm 𝒮ℒ (k : ℤ)) :=
      FiniteDimensional.of_injective CuspForm.discriminantEquiv.toLinearMap
        CuspForm.discriminantEquiv.injective
    have hrank := ModularForm.rank_eq_one_add_rank_cuspForm hk3 hn
    rw [← Module.finrank_eq_rank ℂ (ModularForm 𝒮ℒ (k : ℤ)),
      ← Module.finrank_eq_rank ℂ (CuspForm 𝒮ℒ (k : ℤ))] at hrank
    have hnat : Module.finrank ℂ (ModularForm 𝒮ℒ (k : ℤ)) =
        1 + Module.finrank ℂ (CuspForm 𝒮ℒ (k : ℤ)) := by exact_mod_cast hrank
    have hk2' : (k : ℤ) ≠ 2 := by omega
    simp only [hk2', ↓reduceIte]; rw [hnat]; push_cast; ring

private lemma conjAct_gamma_eq_self (N : ℕ) (r : 𝒮ℒ) :
    ConjAct.toConjAct r.val • (CongruenceSubgroup.Gamma N : Subgroup (GL (Fin 2) ℝ)) =
      (CongruenceSubgroup.Gamma N : Subgroup (GL (Fin 2) ℝ)) := by
  obtain ⟨γ, hγ⟩ := r.2; ext x
  rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ConjAct.smul_def, ConjAct.ofConjAct_inv,
    ConjAct.ofConjAct_toConjAct, ← hγ]
  refine ⟨fun ⟨δ, hδ, hδeq⟩ ↦ ⟨γ * δ * γ⁻¹, (CongruenceSubgroup.Gamma_normal N).conj_mem δ hδ γ,
    by simp only [map_mul, map_inv]; rw [hδeq, inv_inv]; group⟩,
    fun ⟨δ, hδ, h⟩ ↦ ⟨γ⁻¹ * δ * γ, (CongruenceSubgroup.Gamma_normal N).conj_mem' δ hδ γ,
      by subst h; simp only [map_mul, map_inv, inv_inv]⟩⟩

/-- **Unconditional vanishing of scalar weight-$2$ cusp forms on $\Gamma(N)$ for $1 \le N \le 5$**:
every cusp form in `CuspForm (CongruenceSubgroup.Gamma N) 2` vanishes identically, proved in pure
ZFC via `ModularForm.norm`, `UpperHalfPlane.orderAtInfty`, and `ModularForm.sturm_bound_levelOne`.
-/
theorem subsingleton_cuspForm_gamma_two_of_le_five {N : ℕ} (hN1 : 1 ≤ N) (hN5 : N ≤ 5) :
    Subsingleton (CuspForm (CongruenceSubgroup.Gamma N) 2) := by
  have : NeZero N := ⟨by omega⟩
  refine subsingleton_of_forall_eq 0 fun f ↦ ?_
  let 𝒢 : Subgroup (GL (Fin 2) ℝ) := CongruenceSubgroup.Gamma N
  let 𝒬 := 𝒮ℒ ⧸ 𝒢.subgroupOf 𝒮ℒ
  let : Fintype 𝒬 := Fintype.ofFinite 𝒬
  let m : ℕ := Nat.card 𝒬
  have hm_pos : 0 < m := by
    have hne : 𝒢.relIndex 𝒮ℒ ≠ 0 := Subgroup.relIndex_ne_zero
    exact Nat.pos_of_ne_zero (by simpa only [Subgroup.relIndex, Subgroup.index_eq_card] using hne)
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  let F : ModularForm 𝒮ℒ (2 * (m : ℤ)) := ModularForm.norm 𝒮ℒ f
  have hper : ∀ r : 𝒮ℒ, (N : ℝ) ∈ (ConjAct.toConjAct (r.val⁻¹)⁻¹ • 𝒢).strictPeriods := fun r ↦ by
    rw [inv_inv, conjAct_gamma_eq_self N r]; simp [AddSubgroup.mem_zmultiples]
  have hq_per : ∀ q : 𝒬,
      Function.Periodic ((SlashInvariantForm.quotientFunc f q) ∘ UpperHalfPlane.ofComplex)
        (N : ℝ) :=
    Quotient.ind fun r ↦ SlashInvariantFormClass.periodic_comp_ofComplex
      (CuspForm.translate f r.val⁻¹) (hper r)
  have hq_hol : ∀ q : 𝒬, MDiff (SlashInvariantForm.quotientFunc f q) :=
    Quotient.ind fun r ↦ (CuspForm.translate f r.val⁻¹).holo'
  have hq_bdd : ∀ q : 𝒬, UpperHalfPlane.IsBoundedAtImInfty (SlashInvariantForm.quotientFunc f q) :=
    Quotient.ind fun r ↦ by
      have : Fact (IsCusp OnePoint.infty (ConjAct.toConjAct (r.val⁻¹)⁻¹ • 𝒢)) :=
        ⟨Subgroup.isCusp_of_mem_strictPeriods hNpos (hper r)⟩
      exact ModularFormClass.bdd_at_infty (CuspForm.translate f r.val⁻¹)
  have hq_ord : ∀ q : 𝒬, ((1 / (N : ℝ) : ℝ) : EReal) ≤
      UpperHalfPlane.orderAtInfty (SlashInvariantForm.quotientFunc f q) :=
    Quotient.ind fun r ↦ by
      have hdecay := CuspFormClass.exp_decay_atImInfty (CuspForm.translate f r.val⁻¹) hNpos (hper r)
      refine UpperHalfPlane.le_orderAtInfty_of_isBigO ?_
      have hfun : (fun τ : ℍ ↦ Real.exp (-2 * Real.pi * τ.im / (N : ℝ))) =
          (fun τ : ℍ ↦ Real.exp (-(2 * Real.pi * τ.im * (1 / (N : ℝ))))) := by
        funext τ; congr 1; ring
      rwa [← hfun]
  have hF_ord_ge :
      (((m : ℝ) / (N : ℝ) : ℝ) : EReal) ≤ UpperHalfPlane.orderAtInfty (F : ℍ → ℂ) := by
    have hprod := UpperHalfPlane.orderAtInfty_prod_of_holo (s := (Finset.univ : Finset 𝒬))
      (f := fun q ↦ SlashInvariantForm.quotientFunc f q) (h := fun _ ↦ (N : ℝ))
      (fun _ _ ↦ hNpos) (fun q _ ↦ hq_per q) (fun q _ ↦ hq_hol q) (fun q _ ↦ hq_bdd q)
    have hF_coe : (F : ℍ → ℂ) = ∏ q : 𝒬, SlashInvariantForm.quotientFunc f q := by
      ext τ; change (ModularForm.norm 𝒮ℒ f : ℍ → ℂ) τ = _
      rw [ModularForm.coe_norm, Finset.prod_apply]
    rw [hF_coe, hprod]
    calc
      (((m : ℝ) / (N : ℝ) : ℝ) : EReal) = ∑ _q : 𝒬, ((1 / (N : ℝ) : ℝ) : EReal) := by
        rw [← Real.coe_toERealAddHom, ← map_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
          ← Nat.card_eq_fintype_card, mul_one_div]
      _ ≤ ∑ q : 𝒬, UpperHalfPlane.orderAtInfty (SlashInvariantForm.quotientFunc f q) :=
        Finset.sum_le_sum fun q _ ↦ hq_ord q
  have hF_qexp_eq : UpperHalfPlane.orderAtInfty (F : ℍ → ℂ) =
      ((UpperHalfPlane.qExpansion 1 (F : ℍ → ℂ)).order : EReal) := by
    have hFper : Function.Periodic ((F : ℍ → ℂ) ∘ UpperHalfPlane.ofComplex) 1 :=
      SlashInvariantFormClass.periodic_comp_ofComplex F one_mem_strictPeriods_SL
    simpa using UpperHalfPlane.orderAtInfty_eq_qExpansion_order one_pos hFper F.holo'
      (ModularFormClass.bdd_at_infty F)
  have hk_nat : (2 * m) / 12 * N < m := by
    have hq6 : (2 * m) / 12 * 6 ≤ m := by have := (Nat.div_add_mod (2 * m) 12).symm; omega
    rcases Nat.eq_zero_or_pos ((2 * m) / 12) with hq0 | hqpos
    · rw [hq0, zero_mul]; exact hm_pos
    · exact (Nat.mul_le_mul_left _ hN5).trans_lt
        ((Nat.mul_lt_mul_of_pos_left (by decide) hqpos).trans_le hq6)
  have hk_ereal : (((2 * m) / 12 : ℕ) : EReal) <
      ((UpperHalfPlane.qExpansion 1 (F : ℍ → ℂ)).order : EReal) := by
    have hk_real : (((2 * m) / 12 : ℕ) : ℝ) < (m : ℝ) / (N : ℝ) := by
      rw [lt_div_iff₀ hNpos]; exact_mod_cast hk_nat
    exact (EReal.coe_lt_coe hk_real).trans_le (hF_ord_ge.trans_eq hF_qexp_eq)
  have hk_enat : (↑((2 * (m : ℤ)).toNat / 12) : ℕ∞) < (UpperHalfPlane.qExpansion 1 F).order := by
    rw [show (2 * (m : ℤ)).toNat = 2 * m by omega]; exact_mod_cast hk_ereal
  exact DFunLike.coe_injective
    ((ModularForm.norm_eq_zero_iff 𝒮ℒ (f := f)).mp (ModularForm.sturm_bound_levelOne hk_enat))

private def dualGammaCuspForm {V : Type u} [AddCommGroup V] [Module ℂ V]
    {ρ : SL(2, ℤ) →* Module.End ℂ V} {k : ℤ} {N : ℕ}
    (hker : CongruenceSubgroup.Gamma N ≤ ρ.ker) (ℓ : Module.Dual ℂ V)
    (F : VectorValuedCuspForm ρ k) : CuspForm (CongruenceSubgroup.Gamma N) k where
  toFun τ := ℓ (F τ)
  slash_action_eq' := by
    rintro _ ⟨M, hM, rfl⟩
    rw [F.slash_mapGL_comp_dual ℓ M]; ext τ; simp [MonoidHom.mem_ker.mp (hker hM)]
  holo' := F.holo ℓ
  zero_at_cusps' hc :=
    (OnePoint.isZeroAt_iff_forall_SL2Z
      (hc.mono (Subgroup.map_le_range (mapGL ℝ) (CongruenceSubgroup.Gamma N)))).mpr
      fun M _ ↦ F.slash_comp_dual ℓ M ▸ F.zero_at_infty (ℓ.comp (ρ M))

/-- **Unconditional vanishing of vector-valued weight-$2$ cusp forms at levels $1 \le N \le 5$**:
if $\Gamma(N) \le \ker \rho$ with $1 \le N \le 5$, `VectorValuedCuspForm ρ 2` is a subsingleton. -/
theorem subsingleton_vectorValuedCuspForm_two_of_gamma_le_ker
    {V : Type u} [AddCommGroup V] [Module ℂ V] {ρ : SL(2, ℤ) →* Module.End ℂ V}
    {N : ℕ} (hN1 : 1 ≤ N) (hN5 : N ≤ 5) (hker : CongruenceSubgroup.Gamma N ≤ ρ.ker) :
    Subsingleton (VectorValuedCuspForm ρ 2) := by
  have := subsingleton_cuspForm_gamma_two_of_le_five hN1 hN5
  refine subsingleton_of_forall_eq 0 fun F ↦ VectorValuedCuspForm.ext_dual fun ℓ τ ↦ ?_
  have hzero : dualGammaCuspForm hker ℓ F = 0 := Subsingleton.elim _ 0
  rw [VectorValuedCuspForm.zero_apply, map_zero]; exact DFunLike.congr_fun hzero τ

/-- Dimension corollary: whenever $\Gamma(N) \le \ker \rho$ with $1 \le N \le 5$,
$\dim_{\mathbb{C}} S_2(\rho) = 0$. -/
theorem finrank_vectorValuedCuspForm_two_eq_zero_of_gamma_le_ker
    {V : Type u} [AddCommGroup V] [Module ℂ V] {ρ : SL(2, ℤ) →* Module.End ℂ V}
    {N : ℕ} (hN1 : 1 ≤ N) (hN5 : N ≤ 5) (hker : CongruenceSubgroup.Gamma N ≤ ρ.ker) :
    Module.finrank ℂ (VectorValuedCuspForm ρ 2) = 0 := by
  have := subsingleton_vectorValuedCuspForm_two_of_gamma_le_ker hN1 hN5 hker
  exact Module.finrank_zero_of_subsingleton

end BaseCases

/-! ### 5. Unconditional Hypothesis-Sharpness Counterexamples (under standard Lean axioms) -/

section Sharpness

local notation "ρ₁" => (1 : SL(2, ℤ) →* Module.End ℂ ℂ)

private lemma finite_range_trivial_rep : (Set.range ρ₁).Finite :=
  (Set.finite_singleton (1 : Module.End ℂ ℂ)).subset (by rintro _ ⟨_, rfl⟩; exact rfl)

private lemma modularDimensionRhs_trivial (k : ℤ) :
    modularDimensionRhs ρ₁ k =
      1 + 1 * (k : ℂ) / 12 - (((k % 4).toNat : ℂ) / 4) - (((-k % 6).toNat : ℂ) / 6) - 0 := by
  rw [modularDimensionRhs_def, MonoidHom.one_apply, MonoidHom.one_apply, MonoidHom.one_apply,
    LinearMap.spectralAlpha_one, Module.finrank_self, Nat.cast_one]
  have h4 : 2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) / 4 =
      2 * Real.pi * Complex.I * (k : ℂ) / ((4 : ℕ) : ℂ) := by push_cast; ring
  have h6 : -2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) / 6 =
      2 * Real.pi * Complex.I * ((-k : ℤ) : ℂ) / ((6 : ℕ) : ℂ) := by push_cast; ring
  rw [h4, h6, spectralAlpha_exp_int_div_smul_one (by norm_num : 0 < 4) k,
    spectralAlpha_exp_int_div_smul_one (by norm_num : 0 < 6) (-k)]
  norm_num only [Nat.cast_ofNat]

/-- **Sharpness of central parity $\rho(-1) = (-1)^k \cdot 1$**: at $V = \mathbb{C}$, $\rho = 1$,
$k = 13$, finiteness of $\rho(\mathrm{SL}_2(\mathbb{Z}))$ and $2 \le k$ hold while central parity
fails, and $\dim_{\mathbb{C}} M_{13}(1) = 0 \neq 1 = \mathrm{modularDimensionRhs}\;1\;13$. -/
theorem finrank_vectorValuedModularForm_one_thirteen_ne_rhs :
    (2 : ℤ) ≤ 13 ∧ (Set.range ρ₁).Finite ∧
      ρ₁ (-1 : SL(2, ℤ)) ≠ ((-1 : ℂ) ^ (13 : ℤ)) • (1 : Module.End ℂ ℂ) ∧
      (Module.finrank ℂ (VectorValuedModularForm ρ₁ 13) : ℂ) = 0 ∧
      modularDimensionRhs ρ₁ 13 = 1 ∧
      (Module.finrank ℂ (VectorValuedModularForm ρ₁ 13) : ℂ) ≠ modularDimensionRhs ρ₁ 13 := by
  have hnotZ : ρ₁ (-1 : SL(2, ℤ)) ≠ ((-1 : ℂ) ^ (13 : ℤ)) • (1 : Module.End ℂ ℂ) := fun h ↦ by
    have h1 := congr_arg (fun f : Module.End ℂ ℂ ↦ f 1) h; norm_num at h1
  have : Subsingleton (VectorValuedModularForm ρ₁ 13) :=
    subsingleton_vectorValuedModularForm_of_neg_central (LinearMap.ext fun _ ↦ by norm_num)
  have hlhs : (Module.finrank ℂ (VectorValuedModularForm ρ₁ 13) : ℂ) = 0 := by
    rw [Module.finrank_zero_of_subsingleton, Nat.cast_zero]
  have hrhs : modularDimensionRhs ρ₁ 13 = 1 := by rw [modularDimensionRhs_trivial]; norm_num
  exact ⟨by norm_num, finite_range_trivial_rep, hnotZ, hlhs, hrhs, by rw [hlhs, hrhs]; norm_num⟩

/-- **Sharpness of the weight bound $2 \le k$**: at $V = \mathbb{C}$, $\rho = 1$, $k = -24$,
finiteness of $\rho(\mathrm{SL}_2(\mathbb{Z}))$ and central parity hold while $2 \le k$ fails, and
$\dim_{\mathbb{C}} M_{-24}(1) = 0 \neq -1 = \mathrm{modularDimensionRhs}\;1\;(-24)$. -/
theorem finrank_vectorValuedModularForm_one_neg_twentyFour_ne_rhs :
    (Set.range ρ₁).Finite ∧
      ρ₁ (-1 : SL(2, ℤ)) = ((-1 : ℂ) ^ (-24 : ℤ)) • (1 : Module.End ℂ ℂ) ∧ ¬ ((2 : ℤ) ≤ -24) ∧
      (Module.finrank ℂ (VectorValuedModularForm ρ₁ (-24)) : ℂ) = 0 ∧
      modularDimensionRhs ρ₁ (-24) = -1 ∧
      (Module.finrank ℂ (VectorValuedModularForm ρ₁ (-24)) : ℂ) ≠
        modularDimensionRhs ρ₁ (-24) := by
  have hZ : ρ₁ (-1 : SL(2, ℤ)) = ((-1 : ℂ) ^ (-24 : ℤ)) • (1 : Module.End ℂ ℂ) :=
    LinearMap.ext fun _ ↦ by norm_num
  have : Subsingleton (VectorValuedModularForm ρ₁ (-24)) :=
    subsingleton_vectorValuedModularForm_of_neg finite_range_trivial_rep (by norm_num)
  have hlhs : (Module.finrank ℂ (VectorValuedModularForm ρ₁ (-24)) : ℂ) = 0 := by
    rw [Module.finrank_zero_of_subsingleton, Nat.cast_zero]
  have hrhs : modularDimensionRhs ρ₁ (-24) = -1 := by rw [modularDimensionRhs_trivial]; norm_num
  exact ⟨finite_range_trivial_rep, hZ, by norm_num, hlhs, hrhs, by rw [hlhs, hrhs]; norm_num⟩

private lemma entry_S : (ModularGroup.S : SL(2, ℤ)) 0 0 = 0 ∧
    (ModularGroup.S : SL(2, ℤ)) 0 1 = -1 ∧ (ModularGroup.S : SL(2, ℤ)) 1 0 = 1 ∧
    (ModularGroup.S : SL(2, ℤ)) 1 1 = 0 := by decide

private lemma entry_T : (ModularGroup.T : SL(2, ℤ)) 0 0 = 1 ∧
    (ModularGroup.T : SL(2, ℤ)) 0 1 = 1 ∧ (ModularGroup.T : SL(2, ℤ)) 1 0 = 0 ∧
    (ModularGroup.T : SL(2, ℤ)) 1 1 = 1 := by decide

private lemma entry_ST : (ModularGroup.S * ModularGroup.T : SL(2, ℤ)) 0 0 = 0 ∧
    (ModularGroup.S * ModularGroup.T : SL(2, ℤ)) 0 1 = -1 ∧
    (ModularGroup.S * ModularGroup.T : SL(2, ℤ)) 1 0 = 1 ∧
    (ModularGroup.S * ModularGroup.T : SL(2, ℤ)) 1 1 = 1 := by decide

private def symSqEnd (M : Matrix (Fin 2) (Fin 2) ℤ) : Module.End ℂ (Fin 3 → ℂ) where
  toFun v i := match i with
    | 0 => (M 0 0 : ℂ) ^ 2 * v 0 + (M 0 0 : ℂ) * (M 0 1 : ℂ) * v 1 + (M 0 1 : ℂ) ^ 2 * v 2
    | 1 => 2 * (M 0 0 : ℂ) * (M 1 0 : ℂ) * v 0 +
        ((M 0 0 : ℂ) * (M 1 1 : ℂ) + (M 0 1 : ℂ) * (M 1 0 : ℂ)) * v 1 +
        2 * (M 0 1 : ℂ) * (M 1 1 : ℂ) * v 2
    | 2 => (M 1 0 : ℂ) ^ 2 * v 0 + (M 1 0 : ℂ) * (M 1 1 : ℂ) * v 1 + (M 1 1 : ℂ) ^ 2 * v 2
  map_add' _ _ := funext fun i ↦ by fin_cases i <;> simp <;> ring
  map_smul' _ _ := funext fun i ↦ by fin_cases i <;> simp <;> ring

/-- The $3$-dimensional algebraic symmetric-square representation
$\mathrm{Sym}^2(\rho_{\mathrm{std}}) : \mathrm{SL}_2(\mathbb{Z}) \to
\mathrm{End}_{\mathbb{C}}(\mathrm{Fin}\;3 \to \mathbb{C})$ in the basis $(e_1^2, e_1 e_2, e_2^2)$.
-/
def symSqRep : SL(2, ℤ) →* Module.End ℂ (Fin 3 → ℂ) where
  toFun M := symSqEnd M.1
  map_one' := LinearMap.ext fun v ↦ funext fun i ↦ by fin_cases i <;> simp [symSqEnd]
  map_mul' A B := LinearMap.ext fun v ↦ funext fun i ↦ by
    fin_cases i <;> simp [symSqEnd, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

theorem symSqRep_def (M : SL(2, ℤ)) (v : Fin 3 → ℂ) :
    symSqRep M v 0 =
        (M 0 0 : ℂ) ^ 2 * v 0 + (M 0 0 : ℂ) * (M 0 1 : ℂ) * v 1 + (M 0 1 : ℂ) ^ 2 * v 2 ∧
      symSqRep M v 1 =
        2 * (M 0 0 : ℂ) * (M 1 0 : ℂ) * v 0 +
          ((M 0 0 : ℂ) * (M 1 1 : ℂ) + (M 0 1 : ℂ) * (M 1 0 : ℂ)) * v 1 +
          2 * (M 0 1 : ℂ) * (M 1 1 : ℂ) * v 2 ∧
      symSqRep M v 2 =
        (M 1 0 : ℂ) ^ 2 * v 0 + (M 1 0 : ℂ) * (M 1 1 : ℂ) * v 1 + (M 1 1 : ℂ) ^ 2 * v 2 :=
  ⟨rfl, rfl, rfl⟩

/-- The central element $-1 \in \mathrm{SL}_2(\mathbb{Z})$ acts trivially on `symSqRep`. -/
@[simp, grind =]
theorem symSqRep_neg_one : symSqRep (-1 : SL(2, ℤ)) = 1 :=
  LinearMap.ext fun v ↦ funext fun i ↦ by
    rcases symSqRep_def (-1 : SL(2, ℤ)) v with ⟨h0, h1, h2⟩
    fin_cases i
    · simpa using h0
    · simpa using h1
    · simpa using h2

private lemma symSqRep_T_pow_apply (n : ℕ) (v : Fin 3 → ℂ) :
    (symSqRep ModularGroup.T ^ n) v 0 = v 0 + (n : ℂ) * v 1 + (n : ℂ) ^ 2 * v 2 ∧
      (symSqRep ModularGroup.T ^ n) v 1 = v 1 + 2 * (n : ℂ) * v 2 ∧
      (symSqRep ModularGroup.T ^ n) v 2 = v 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rcases ih with ⟨ih0, ih1, ih2⟩
    rcases symSqRep_def ModularGroup.T ((symSqRep ModularGroup.T ^ n) v) with ⟨h0, h1, h2⟩
    rw [pow_succ', mul_apply_eq_comp, h0, h1, h2, entry_T.1, entry_T.2.1, entry_T.2.2.1,
      entry_T.2.2.2, ih0, ih1, ih2]
    refine ⟨?_, ?_, ?_⟩ <;> (push_cast; ring)

/-- The parabolic operator `symSqRep ModularGroup.T` has infinite multiplicative order. -/
theorem not_isOfFinOrder_symSqRep_T : ¬ IsOfFinOrder (symSqRep ModularGroup.T) := by
  rw [isOfFinOrder_iff_pow_eq_one]; rintro ⟨n, hn, hpow⟩
  let e₁ : Fin 3 → ℂ := fun i ↦ if i = 1 then 1 else 0
  have hval := congr_fun (congr_arg (fun f : Module.End ℂ (Fin 3 → ℂ) ↦ f e₁) hpow) 0
  rw [(symSqRep_T_pow_apply n e₁).1, one_apply_eq_self] at hval
  dsimp only [e₁] at hval; norm_num at hval; exact hn.ne' hval

/-- The symmetric-square representation `symSqRep` has infinite image. -/
theorem not_finite_range_symSqRep : ¬ (Set.range symSqRep).Finite :=
  fun hfin ↦ not_isOfFinOrder_symSqRep_T (isOfFinOrder_map_T hfin)

private lemma eq_zero_of_quadratic_nat_bounded {c₀ c₁ c₂ : ℂ} {B : ℝ}
    (hbdd : ∀ n : ℕ, ‖c₀ + (n : ℂ) * c₁ + (n : ℂ) ^ 2 * c₂‖ ≤ B) : c₁ = 0 ∧ c₂ = 0 := by
  let P : ℕ → ℂ := fun n ↦ c₀ + (n : ℂ) * c₁ + (n : ℂ) ^ 2 * c₂
  have hP : ∀ n : ℕ, ‖P n‖ ≤ B := hbdd
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hP 0)
  have hc₂ : c₂ = 0 := by
    by_contra hc₂_ne
    have hpos : 0 < ‖c₂‖ := norm_pos_iff.mpr hc₂_ne
    obtain ⟨N, hN⟩ := exists_nat_gt (2 * B / ‖c₂‖ + 1)
    have hring : P (2 * N) - 2 * P N + P 0 = (2 * (N : ℂ) ^ 2) * c₂ := by
      dsimp only [P]; push_cast; ring
    have h1 := norm_add_le (P (2 * N) - 2 * P N) (P 0)
    have h2 := norm_sub_le (P (2 * N)) ((2 : ℂ) * P N)
    rw [hring, norm_mul, norm_mul, Complex.norm_ofNat, norm_pow, Complex.norm_natCast] at h1
    rw [norm_mul, Complex.norm_ofNat] at h2
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := by linarith [div_nonneg (by linarith : 0 ≤ 2 * B) hpos.le]
    nlinarith [hP (2 * N), hP N, hP 0,
      (div_lt_iff₀ hpos).mp (by linarith : 2 * B / ‖c₂‖ < (N : ℝ) - 1)]
  refine ⟨?_, hc₂⟩; by_contra hc₁_ne
  have hpos : 0 < ‖c₁‖ := norm_pos_iff.mpr hc₁_ne
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * B / ‖c₁‖)
  have hring : P N - P 0 = (N : ℂ) * c₁ := by dsimp only [P]; rw [hc₂]; push_cast; ring
  have h1 := norm_sub_le (P N) (P 0)
  rw [hring, norm_mul, Complex.norm_natCast] at h1
  linarith [hP N, hP 0, (div_lt_iff₀ hpos).mp hN]

private lemma eq_zero_of_mdiff_of_eq_zero_above {f : ℍ → ℂ} (hf : MDiff f) {A : ℝ}
    (hzero : ∀ τ : ℍ, A ≤ τ.im → f τ = 0) : ∀ τ : ℍ, f τ = 0 := by
  let U : Set ℂ := {z : ℂ | 0 < z.im}
  have han : AnalyticOnNhd ℂ (f ∘ UpperHalfPlane.ofComplex) U :=
    (UpperHalfPlane.mdifferentiable_iff.mp hf).analyticOnNhd
      (isOpen_lt continuous_const Complex.continuous_im)
  let B : ℝ := max 1 A
  let z₀ : ℂ := ((B + 1 : ℝ) : ℂ) * Complex.I
  have hz₀_im : z₀.im = B + 1 := by simp [z₀]
  have hz₀U : z₀ ∈ U := by change 0 < z₀.im; rw [hz₀_im]; positivity
  have hev : (fun z : ℂ ↦ (f ∘ UpperHalfPlane.ofComplex) z) =ᶠ[𝓝[≠] z₀] fun _ ↦ (0 : ℂ) := by
    have hV : {z : ℂ | B < z.im} ∈ 𝓝 z₀ :=
      (isOpen_lt continuous_const Complex.continuous_im).mem_nhds
        (show B < z₀.im by rw [hz₀_im]; linarith)
    filter_upwards [nhdsWithin_le_nhds hV] with z hz
    have hz_pos : 0 < z.im := lt_of_lt_of_le zero_lt_one ((le_max_left 1 A).trans hz.le)
    change f (UpperHalfPlane.ofComplex z) = 0
    rw [UpperHalfPlane.ofComplex_apply_of_im_pos hz_pos]
    exact hzero ⟨z, hz_pos⟩ ((le_max_right 1 A).trans hz.le)
  have hEqOn := han.eqOn_zero_of_preconnected_of_frequently_eq_zero
    (convex_halfSpace_im_gt 0).isPreconnected hz₀U hev.frequently
  intro τ; simpa [Function.comp_def, UpperHalfPlane.ofComplex_apply] using hEqOn τ.im_pos

private lemma denom_modularGroup_T (z : ℂ) : UpperHalfPlane.denom ModularGroup.T z = 1 := by
  simp [UpperHalfPlane.denom, toGL]

private lemma T_pow_smul_im_and_apply {k : ℤ} (F : VectorValuedModularForm symSqRep k)
    (n : ℕ) (τ : ℍ) :
    ((ModularGroup.T ^ n) • τ).im = τ.im ∧
      F ((ModularGroup.T ^ n) • τ) = (symSqRep ModularGroup.T ^ n) (F τ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rcases ih with ⟨him, hF⟩
    rw [pow_succ', mul_smul]
    refine ⟨(ModularGroup.im_T_smul _).trans him, ?_⟩
    rw [F.apply_smul, denom_modularGroup_T, one_zpow, one_smul, hF, pow_succ', mul_apply_eq_comp]

/-- Every holomorphic vector-valued modular form of any integer weight $k \in \mathbb{Z}$ for
`symSqRep` vanishes identically. -/
theorem subsingleton_vectorValuedModularForm_symSqRep (k : ℤ) :
    Subsingleton (VectorValuedModularForm symSqRep k) := by
  refine subsingleton_of_forall_eq 0 fun F ↦ ?_
  obtain ⟨B, A, hBA⟩ := UpperHalfPlane.isBoundedAtImInfty_iff.mp (F.bdd_at_infty (LinearMap.proj 0))
  have h12_above : ∀ τ : ℍ, A ≤ τ.im → F τ 1 = 0 ∧ F τ 2 = 0 := fun τ hτ ↦
    eq_zero_of_quadratic_nat_bounded (B := B) fun n ↦ by
      rcases T_pow_smul_im_and_apply F n τ with ⟨him, hFn⟩
      have hb := hBA ((ModularGroup.T ^ n) • τ) (him.symm ▸ hτ)
      rwa [LinearMap.proj_apply, hFn, (symSqRep_T_pow_apply n (F τ)).1] at hb
  have hF1 : ∀ τ : ℍ, F τ 1 = 0 :=
    eq_zero_of_mdiff_of_eq_zero_above (F.holo (LinearMap.proj 1)) fun τ hτ ↦ (h12_above τ hτ).1
  have hF2 : ∀ τ : ℍ, F τ 2 = 0 :=
    eq_zero_of_mdiff_of_eq_zero_above (F.holo (LinearMap.proj 2)) fun τ hτ ↦ (h12_above τ hτ).2
  have hF0 : ∀ τ : ℍ, F τ 0 = 0 := fun τ ↦ by
    have hS := congr_fun (F.apply_smul ModularGroup.S τ) 2
    rw [hF2 (ModularGroup.S • τ), Pi.smul_apply, (symSqRep_def ModularGroup.S (F τ)).2.2,
      hF1 τ, hF2 τ, entry_S.2.2.1, entry_S.2.2.2] at hS
    simp only [Int.cast_one, Int.cast_zero, one_pow, one_mul, mul_zero, add_zero,
      smul_eq_mul] at hS
    exact (mul_eq_zero.mp hS.symm).resolve_left
      (zpow_ne_zero k (UpperHalfPlane.denom_ne_zero ModularGroup.S τ))
  ext τ i; fin_cases i
  · exact hF0 τ
  · exact hF1 τ
  · exact hF2 τ

/-- Every holomorphic vector-valued cusp form of any integer weight $k \in \mathbb{Z}$ for
`symSqRep` vanishes identically. -/
theorem subsingleton_vectorValuedCuspForm_symSqRep (k : ℤ) :
    Subsingleton (VectorValuedCuspForm symSqRep k) := by
  have := subsingleton_vectorValuedModularForm_symSqRep k
  exact VectorValuedCuspForm.toModularForm_injective.subsingleton

private lemma trace_fin_three_eq (M : Module.End ℂ (Fin 3 → ℂ)) :
    LinearMap.trace ℂ (Fin 3 → ℂ) M =
      M (Pi.single 0 1) 0 + M (Pi.single 1 1) 1 + M (Pi.single 2 1) 2 := by
  rw [LinearMap.trace_eq_matrix_trace ℂ (Pi.basisFun ℂ (Fin 3)) M, Matrix.trace,
    Fin.sum_univ_three]; rfl

private lemma trace_symSqRep_S :
    LinearMap.trace ℂ (Fin 3 → ℂ) (symSqRep ModularGroup.S) = -1 := by
  rw [trace_fin_three_eq, (symSqRep_def ModularGroup.S (Pi.single 0 1)).1,
    (symSqRep_def ModularGroup.S (Pi.single 1 1)).2.1,
    (symSqRep_def ModularGroup.S (Pi.single 2 1)).2.2,
    entry_S.1, entry_S.2.1, entry_S.2.2.1, entry_S.2.2.2]; simp

private lemma trace_symSqRep_ST :
    LinearMap.trace ℂ (Fin 3 → ℂ) (symSqRep (ModularGroup.S * ModularGroup.T)) = 0 := by
  rw [trace_fin_three_eq, (symSqRep_def (ModularGroup.S * ModularGroup.T) (Pi.single 0 1)).1,
    (symSqRep_def (ModularGroup.S * ModularGroup.T) (Pi.single 1 1)).2.1,
    (symSqRep_def (ModularGroup.S * ModularGroup.T) (Pi.single 2 1)).2.2,
    entry_ST.1, entry_ST.2.1, entry_ST.2.2.1, entry_ST.2.2.2]; simp

/-- **Sharpness of finite image $\rho(\mathrm{SL}_2(\mathbb{Z}))$**: for `symSqRep` at weight
$k = 12$, both $2 \le 12$ and $\rho(-1) = (-1)^{12} \cdot 1$ hold while
$\rho(\mathrm{SL}_2(\mathbb{Z}))$ is infinite, and
$\dim_{\mathbb{C}} M_{12}(\mathrm{symSqRep}) = 0 \neq 4 =
\mathrm{modularDimensionRhs}\;\mathrm{symSqRep}\;12$. -/
theorem finrank_vectorValuedModularForm_symSqRep_twelve_ne_rhs :
    (2 : ℤ) ≤ 12 ∧
      symSqRep (-1 : SL(2, ℤ)) = ((-1 : ℂ) ^ (12 : ℤ)) • (1 : Module.End ℂ (Fin 3 → ℂ)) ∧
      ¬ (Set.range symSqRep).Finite ∧
      (Module.finrank ℂ (VectorValuedModularForm symSqRep 12) : ℂ) = 0 ∧
      modularDimensionRhs symSqRep 12 = 4 ∧
      (Module.finrank ℂ (VectorValuedModularForm symSqRep 12) : ℂ) ≠
        modularDimensionRhs symSqRep 12 := by
  have hZ : symSqRep (-1 : SL(2, ℤ)) =
      ((-1 : ℂ) ^ (12 : ℤ)) • (1 : Module.End ℂ (Fin 3 → ℂ)) := by rw [symSqRep_neg_one]; norm_num
  have := subsingleton_vectorValuedModularForm_symSqRep 12
  have hlhs : (Module.finrank ℂ (VectorValuedModularForm symSqRep 12) : ℂ) = 0 := by
    rw [Module.finrank_zero_of_subsingleton, Nat.cast_zero]
  have hrhs : modularDimensionRhs symSqRep 12 = 4 := by
    rw [modularDimensionRhs_eq_alphaOrder hZ,
      LinearMap.spectralAlpha_of_not_isOfFinOrder not_isOfFinOrder_symSqRep_T,
      Module.finrank_fin_fun, map_smul, map_smul, trace_symSqRep_S, trace_symSqRep_ST,
      smul_eq_mul, smul_eq_mul, mul_zero, LinearMap.alphaOrderThree_def]
    have hexp4 : Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((12 : ℤ) : ℂ) / 4) = 1 := by
      have h : 2 * (Real.pi : ℂ) * Complex.I * ((12 : ℤ) : ℂ) / 4 =
          (3 : ℕ) * (2 * Real.pi * Complex.I) := by push_cast; ring
      rw [h, Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow]
    rw [hexp4, one_mul, LinearMap.alphaOrderTwo_neg_one]
    simp only [Complex.zero_re, Complex.zero_im, Complex.ofReal_zero]; norm_num
  exact ⟨by norm_num, hZ, not_finite_range_symSqRep, hlhs, hrhs, by rw [hlhs, hrhs]; norm_num⟩
end Sharpness
end ModularForm
