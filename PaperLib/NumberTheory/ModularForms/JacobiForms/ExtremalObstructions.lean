module

public import PaperLib.NumberTheory.ClassFieldHecke.ExtremalModular
public import PaperLib.NumberTheory.ModularForms.JacobiForms.ExtremalMoments
import Mathlib.Analysis.Complex.TaylorSeries
import TauCeti.Analysis.SpecialFunctions.QPochhammer
import TauCeti.NumberTheory.ModularForms.DedekindEta.Basic

/-!
# Weight-Two Modular Obstructions for Extremal Weak Jacobi Forms

This module develops general weight-$2$ level-$N$ modular obstruction identities for extremal weak
Jacobi forms of weight $0$ and index $m \ge 1$ evaluated at torsion points $z = 1 / N$, and
specializes them to six concrete super-Virasoro obstruction identities at levels $2$, $3$, and $4$:

## Main definitions and general results

- `PaperLib.JacobiForm.IsExtremalWeakJacobiForm`: canonical predicate characterizing weight-$0$,
  index-$m$ weak Jacobi forms whose polar Fourier coefficients match
  `TauCeti.superVirasoroVacuumCoeff m n l`.
- `PaperLib.JacobiForm.torsionEval_holomorphic_and_periodic`,
  `PaperLib.JacobiForm.laurentQExpansion_coeff_zero_torsionEval_infty`,
  `PaperLib.JacobiForm.laurentQExpansion_coeff_zero_torsionEval_cuspZero`: general level-$N$
  holomorphicity, cusp periodicity, and constant-term evaluations at $\infty$ and $0$.
- `PaperLib.JacobiForm.weight_two_levelN_torsion_obstruction`,
  `PaperLib.JacobiForm.weight_two_level2_torsion_obstruction`,
  `PaperLib.JacobiForm.weight_two_level3_torsion_obstruction`,
  `PaperLib.JacobiForm.weight_two_level4_torsion_obstruction`: general weight-$2$ torsion-point
  modular obstruction theorems at levels $N$, $2$, $3$, and $4$.

## Main specializations

1. `PaperLib.JacobiForm.extremal_odd_obstruction` ($m = 2k + 1$, level $2$,
   $\eta(\tau)^8/\eta(2\tau)^4$): $[s^k] P_{\mathrm{odd}}(s) = 3k + 1$.
2. `PaperLib.JacobiForm.extremal_even_mod2_obstruction` ($m = 2k$ with $k$ odd, level $2$,
   $E_2^{(2)}$): $[s^k] P_1(s) = 24k$.
3. `PaperLib.JacobiForm.extremal_level3_div_obstruction` ($m = 3r$ with $3 \nmid r$, level $3$,
   $E_2^{(3)}$): $[s^{2r}] P_3(s) = 36r$.
4. `PaperLib.JacobiForm.extremal_level3_mod1_obstruction` ($m = 3r + 1$, level $3$,
   $\eta(\tau)^6/\eta(3\tau)^2$): $9 [s^{2r}] P_{31}(s) = 36r + 9$.
5. `PaperLib.JacobiForm.extremal_even_obstruction` ($m = 2k \ge 2$, level $2$, second-moment
   weight-$2$ obstruction):
   $3 [s^k] D_{2,\mathrm{neg}}(s) - k [s^k] P_1(s) -
   k [s^k](E_2(s^2) A_{\mathrm{neg}}(s)) = 24 k^2 (-1)^k$.
6. `PaperLib.JacobiForm.extremal_level4_mod1_obstruction` ($m = 4r + 1$, level $4$,
   $\eta(\tau)^4\eta(2\tau)^2/\eta(4\tau)^2$):
   $8 [s^{3r}] P_{40}(s) + 2 (-1)^r [q^r] P_{4h}(q) = 48r + 10$.

## References

- M. Eichler and D. Zagier, *The Theory of Jacobi Forms*, Progress in Mathematics, Vol. 55,
  Birkhäuser, 1985 (`doi:10.1007/978-1-4684-9162-3`).
- F. Diamond and J. Shurman, *A First Course in Modular Forms*, Graduate Texts in Mathematics,
  Vol. 228, Springer, 2005 (`doi:10.1007/b138781`).
- T. Kawai, Y. Yamada, and S.-K. Yang, *Elliptic genera and N = 2 superconformal field theory*,
  Nuclear Physics B 414 (1994), 191–212 (`doi:10.1016/0550-3213(94)90428-6`).
- M. R. Gaberdiel, S. Gukov, C. A. Keller, G. W. Moore, and H. Ooguri, *Extremal N=(2,2) 2D
  conformal field theories and constraints of modularity*, Communications in Number Theory and
  Physics 2 (2008), 743–801 (`doi:10.4310/cntp.2008.v2.n4.a3`).
-/

public section

open Complex Filter Finset Topology
open UpperHalfPlane hiding I
open TauCeti
open TauCeti.UpperHalfPlane
open scoped BigOperators MatrixGroups ModularForm Real PowerSeries Manifold

local notation "𝕢" => Function.Periodic.qParam

namespace PaperLib.JacobiForm

/-! ### 1. Extremal Weak Jacobi Forms -/

section ExtremalPredicate

/-- Predicate characterizing an extremal weak Jacobi form of weight `0` and index `m`:
every polar Fourier coefficient (`-m ≤ l ≤ -1` with `4 * m * n - l ^ 2 < 0`) equals the
super-Virasoro vacuum character coefficient `TauCeti.superVirasoroVacuumCoeff m n l`. -/
def IsExtremalWeakJacobiForm {m : ℕ} (φ : weakJacobiSubmodule m) : Prop :=
  ∀ (n : ℕ) (l : ℤ), -(m : ℤ) ≤ l → l ≤ -1 → 4 * (m : ℤ) * (n : ℤ) - l ^ 2 < 0 →
    weakJacobiCoeffMap m φ n l = (superVirasoroVacuumCoeff m n l : ℂ)

/-- Equivalence unfolding `IsExtremalWeakJacobiForm`. -/
theorem isExtremalWeakJacobiForm_iff {m : ℕ} (φ : weakJacobiSubmodule m) :
    IsExtremalWeakJacobiForm φ ↔
      ∀ (n : ℕ) (l : ℤ), -(m : ℤ) ≤ l → l ≤ -1 → 4 * (m : ℤ) * (n : ℤ) - l ^ 2 < 0 →
        weakJacobiCoeffMap m φ n l = (superVirasoroVacuumCoeff m n l : ℂ) :=
  Iff.rfl

/-- Polar Fourier coefficient evaluation for an extremal weak Jacobi form. -/
theorem isExtremalWeakJacobiForm_apply {m : ℕ} {φ : weakJacobiSubmodule m}
    (hφ : IsExtremalWeakJacobiForm φ) {n : ℕ} {l : ℤ}
    (hlm : -(m : ℤ) ≤ l) (hl1 : l ≤ -1) (hdisc : 4 * (m : ℤ) * (n : ℤ) - l ^ 2 < 0) :
    weakJacobiCoeffMap m φ n l = (superVirasoroVacuumCoeff m n l : ℂ) :=
  hφ n l hlm hl1 hdisc

/-- An extremal elliptic genus of index `m` exists if and only if `weakJacobiSubmodule m`
contains an extremal weak Jacobi form. -/
theorem hasExtremalEllipticGenus_iff_exists_isExtremalWeakJacobiForm (m : ℕ) :
    HasExtremalEllipticGenus m ↔ ∃ φ : weakJacobiSubmodule m, IsExtremalWeakJacobiForm φ := by
  constructor
  · rintro ⟨φ_fn, c, hφ, hc, hext⟩
    refine ⟨⟨φ_fn, mem_weakJacobiSubmodule_iff.mpr hφ⟩, fun n l h1 h2 h3 ↦ ?_⟩
    rw [weakJacobiCoeffMap_eq _ hc]
    exact hext n l h1 h2 h3
  · rintro ⟨φ, hφ⟩
    exact ⟨φ.1, weakJacobiCoeffMap m φ, mem_weakJacobiSubmodule_iff.mp φ.2,
      isWeakJacobiExpansion_weakJacobiCoeffMap φ, hφ⟩

example : ∃ φ : weakJacobiSubmodule 1, IsExtremalWeakJacobiForm φ :=
  (hasExtremalEllipticGenus_iff_exists_isExtremalWeakJacobiForm 1).mp
    (hasExtremalEllipticGenus_of_mem_ggkmo (by decide))

end ExtremalPredicate

/-! ### 2. Shared Modular, Eta, and Torsion-Line Helpers -/

section SharedObstructionHelpers

private lemma svSubPow_one_eq (P : ℤ⟦X⟧) : svSubPow 1 P = P := by
  ext n; simp [coeff_svSubPow]

private lemma svPartSeries_coeff_zero : svPartSeries.coeff 0 = 1 := by
  rw [coeff_svPartSeries]; simp

private lemma svPhiSeries_coeff_zero : svPhiSeries.coeff 0 = 1 := by
  have h := congrArg (PowerSeries.coeff 0) svPhiSeries_mul_svPartSeries
  rw [PowerSeries.coeff_zero_eq_constantCoeff, map_mul, ← PowerSeries.coeff_zero_eq_constantCoeff,
    svPartSeries_coeff_zero, mul_one] at h
  simpa using h

private lemma svFormE2Level2_vadd_one (τ : ℍ) :
    svFormE2Level2 ((1 : ℝ) +ᵥ τ) = svFormE2Level2 τ :=
  svFormE2Level_vadd_one 2 (by decide) τ

private lemma svFormE2Level3_vadd_one (τ : ℍ) :
    svFormE2Level3 ((1 : ℝ) +ᵥ τ) = svFormE2Level3 τ :=
  svFormE2Level_vadd_one 3 (by decide) τ

private lemma svFormE2Level2_S_slash (τ : ℍ) :
    (svFormE2Level2 ∣[(2 : ℤ)] ModularGroup.S) τ =
      -((2 : ℂ)⁻¹) * svFormE2Level2 (divH 2 (by decide) τ) :=
  svFormE2Level_S_slash 2 (by decide) τ

private lemma meromorphicAt_eulerProd_triple {h : ℝ} (hh : 0 < h) (k₁ k₂ k₃ a b c : ℕ)
    (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) (hk₃ : 1 ≤ k₃) :
    MeromorphicAt (cuspFunction h (fun τ : ℍ ↦
      ((∏' n : ℕ, (1 - 𝕢 h (τ : ℂ) ^ (k₁ * (n + 1)))) ^ a *
        (∏' n : ℕ, (1 - 𝕢 h (τ : ℂ) ^ (k₂ * (n + 1)))) ^ b) *
        ((∏' n : ℕ, (1 - 𝕢 h (τ : ℂ) ^ (k₃ * (n + 1))))⁻¹) ^ c)) 0 ∧
    laurentQExpansion h (fun τ : ℍ ↦
      ((∏' n : ℕ, (1 - 𝕢 h (τ : ℂ) ^ (k₁ * (n + 1)))) ^ a *
        (∏' n : ℕ, (1 - 𝕢 h (τ : ℂ) ^ (k₂ * (n + 1)))) ^ b) *
        ((∏' n : ℕ, (1 - 𝕢 h (τ : ℂ) ^ (k₃ * (n + 1))))⁻¹) ^ c) =
      intSeriesToLaurent ((svSubPow k₁ svPhiSeries) ^ a * (svSubPow k₂ svPhiSeries) ^ b *
        (svSubPow k₃ svPartSeries) ^ c) := by
  obtain ⟨m1, e1⟩ := meromorphicAt_and_laurentQExpansion_eulerProd hh hk₁
  obtain ⟨m2, e2⟩ := meromorphicAt_and_laurentQExpansion_eulerProd hh hk₂
  obtain ⟨m3, e3⟩ := meromorphicAt_and_laurentQExpansion_eulerProd_inv hh hk₃
  have hm1 := meromorphicAt_cuspFunction_pow m1 a
  have hm2 := meromorphicAt_cuspFunction_pow m2 b
  have hm3 := meromorphicAt_cuspFunction_pow m3 c
  have hm12 := meromorphicAt_cuspFunction_mul hm1 hm2
  refine ⟨meromorphicAt_cuspFunction_mul hm12 hm3, ?_⟩
  change laurentQExpansion h (((fun τ : ℍ ↦ ∏' n : ℕ, (1 - 𝕢 h (τ : ℂ) ^ (k₁ * (n + 1)))) ^ a *
    (fun τ : ℍ ↦ ∏' n : ℕ, (1 - 𝕢 h (τ : ℂ) ^ (k₂ * (n + 1)))) ^ b) *
    (fun τ : ℍ ↦ (∏' n : ℕ, (1 - 𝕢 h (τ : ℂ) ^ (k₃ * (n + 1))))⁻¹) ^ c) = _
  rw [laurentQExpansion_mul hm12 hm3, laurentQExpansion_mul hm1 hm2,
    laurentQExpansion_pow m1 a, laurentQExpansion_pow m2 b,
    laurentQExpansion_pow m3 c, e1, e2, e3]; simp

private lemma meromorphicAt_eulerProd_pow_mul {h : ℝ} (hh : 0 < h) (k₁ k₂ a b : ℕ)
    (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) :
    MeromorphicAt (cuspFunction h (fun τ : ℍ ↦
      (∏' n : ℕ, (1 - 𝕢 h (τ : ℂ) ^ (k₁ * (n + 1)))) ^ a *
        ((∏' n : ℕ, (1 - 𝕢 h (τ : ℂ) ^ (k₂ * (n + 1))))⁻¹) ^ b)) 0 ∧
    laurentQExpansion h (fun τ : ℍ ↦
      (∏' n : ℕ, (1 - 𝕢 h (τ : ℂ) ^ (k₁ * (n + 1)))) ^ a *
        ((∏' n : ℕ, (1 - 𝕢 h (τ : ℂ) ^ (k₂ * (n + 1))))⁻¹) ^ b) =
      intSeriesToLaurent ((svSubPow k₁ svPhiSeries) ^ a * (svSubPow k₂ svPartSeries) ^ b) := by
  simpa only [pow_zero, mul_one] using
    meromorphicAt_eulerProd_triple hh k₁ 1 k₂ a 0 b hk₁ le_rfl hk₂

private lemma jacobi_vadd_one {m : ℕ} (φ : weakJacobiSubmodule m) (τ : ℍ) (z : ℂ) :
    φ.1 ((1 : ℝ) +ᵥ τ) z = φ.1 τ z := by
  have hφ := (isWeakJacobiFormZero_iff m φ.1).mp (mem_weakJacobiSubmodule_iff.mp φ.2)
  have hmT := hφ.2.2.1 ModularGroup.T τ z
  rw [UpperHalfPlane.modular_T_smul] at hmT
  simpa [ModularGroup.T] using hmT

private lemma jacobi_vadd_nat {m : ℕ} (φ : weakJacobiSubmodule m) (k : ℕ) (τ : ℍ) (z : ℂ) :
    φ.1 ((k : ℝ) +ᵥ τ) z = φ.1 τ z := by
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.cast_add, Nat.cast_one, add_comm, add_vadd, jacobi_vadd_one, ih]

private lemma jacobi_elliptic_one {m : ℕ} (φ : weakJacobiSubmodule m) (τ : ℍ) (z : ℂ) :
    φ.1 τ (z + 1) = φ.1 τ z := by
  simpa using ((isWeakJacobiFormZero_iff m φ.1).mp (mem_weakJacobiSubmodule_iff.mp φ.2)).2.2.2.1
    0 1 τ z

private lemma jacobi_neg_z {m : ℕ} (φ : weakJacobiSubmodule m) (τ : ℍ) (z : ℂ) :
    φ.1 τ (-z) = φ.1 τ z := (mem_weakJacobiSubmodule_iff.mp φ.2).even τ z

private lemma jacobi_eval_div_S {m N : ℕ} (hN : 1 ≤ N) (φ : weakJacobiSubmodule m) (τ : ℍ) :
    φ.1 (ModularGroup.S • τ) (1 / (N : ℂ)) =
      exp (2 * π * I * (m : ℂ) * (τ : ℂ) / ((N : ℂ) ^ 2)) * φ.1 τ ((τ : ℂ) / (N : ℂ)) := by
  have hφ := (isWeakJacobiFormZero_iff m φ.1).mp (mem_weakJacobiSubmodule_iff.mp φ.2)
  have hτ : (τ : ℂ) ≠ 0 := UpperHalfPlane.ne_zero τ
  have hNC : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hS := hφ.2.2.1 ModularGroup.S τ ((τ : ℂ) / (N : ℂ))
  have h10 : ((ModularGroup.S : Matrix (Fin 2) (Fin 2) ℤ) 1 0) = 1 := rfl
  have h11 : ((ModularGroup.S : Matrix (Fin 2) (Fin 2) ℤ) 1 1) = 0 := rfl
  simp only [h10, h11, Int.cast_one, Int.cast_zero, one_mul, add_zero, mul_one] at hS
  rw [show ((τ : ℂ) / (N : ℂ)) / (τ : ℂ) = 1 / (N : ℂ) by field_simp [hτ, hNC]] at hS
  rw [hS]; congr 2; field_simp [hτ, hNC]

private lemma jacobi_line_vadd_N {m N : ℕ} (hN : 1 ≤ N) (φ : weakJacobiSubmodule m) (τ : ℍ) :
    φ.1 ((N : ℝ) +ᵥ τ) ((((N : ℝ) +ᵥ τ : ℍ) : ℂ) / (N : ℂ)) = φ.1 τ ((τ : ℂ) / (N : ℂ)) := by
  have hNC : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [UpperHalfPlane.coe_vadd, show ((N : ℝ) : ℂ) = (N : ℂ) by norm_cast,
    show ((N : ℂ) + (τ : ℂ)) / (N : ℂ) = (τ : ℂ) / (N : ℂ) + 1 by field_simp [hNC]; ring,
    jacobi_vadd_nat, jacobi_elliptic_one]

private lemma qParam_vadd_nat {N : ℕ} (hN : 1 ≤ N) (τ : ℍ) :
    𝕢 (N : ℝ) ((((N : ℝ) +ᵥ τ : ℍ) : ℂ)) = 𝕢 (N : ℝ) (τ : ℂ) := by
  have hNC : ((N : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Nat.cast_ne_zero.mpr (by omega))
  simp only [Function.Periodic.qParam, UpperHalfPlane.coe_vadd]
  rw [show 2 * π * I * (((N : ℝ) : ℂ) + (τ : ℂ)) / ((N : ℝ) : ℂ) =
      2 * π * I * (τ : ℂ) / ((N : ℝ) : ℂ) + (1 : ℤ) * (2 * π * I) by
    field_simp [hNC]; ring, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

private lemma E2_vadd_one (τ : ℍ) :
    EisensteinSeries.E2 ((1 : ℝ) +ᵥ τ) = EisensteinSeries.E2 τ := by
  have h := congrFun (EisensteinSeries.E2_slash_action ModularGroup.T) τ
  rw [ModularForm.SL_slash_apply, UpperHalfPlane.modular_T_smul] at h
  have hden : UpperHalfPlane.denom ModularGroup.T τ = 1 := by
    rw [ModularGroup.denom_apply]; simp [ModularGroup.T]
  simpa [hden, EisensteinSeries.D2_T] using h

private lemma mdifferentiable_jacobi_const {m : ℕ} (φ : weakJacobiSubmodule m) (z₀ : ℂ) :
    MDiff (fun τ : ℍ ↦ φ.1 τ z₀) :=
  UpperHalfPlane.mdifferentiable_iff.mpr
    (((isWeakJacobiFormZero_iff m φ.1).mp (mem_weakJacobiSubmodule_iff.mp φ.2)).1 z₀)

private lemma mdifferentiable_eta_scale (k : ℕ) (hk : 0 < k) :
    MDiff (fun τ : ℍ ↦ η ((k : ℂ) * (τ : ℂ))) := by
  rw [UpperHalfPlane.mdifferentiable_iff]; intro z hz
  have hkz : (k : ℂ) * z ∈ upperHalfPlaneSet := by
    change 0 < ((k : ℂ) * z).im
    rw [show (k : ℂ) = ((k : ℝ) : ℂ) by norm_cast, Complex.im_ofReal_mul]
    exact mul_pos (Nat.cast_pos.mpr hk) hz
  have hdiff := (_root_.ModularForm.differentiableAt_eta_of_mem_upperHalfPlaneSet hkz).comp z
    (differentiableAt_const _ |>.mul differentiableAt_id)
  refine hdiff.differentiableWithinAt.congr_of_eventuallyEq ?_
    (by simp [UpperHalfPlane.ofComplex_apply_of_im_pos hz])
  filter_upwards [nhdsWithin_le_nhds (UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds hz)]
    with w hw
  simp [UpperHalfPlane.ofComplex_apply_of_im_pos hw]

private lemma eta_scale_ne_zero (k : ℕ) (hk : 0 < k) (τ : ℍ) : η ((k : ℂ) * (τ : ℂ)) ≠ 0 := by
  apply _root_.ModularForm.eta_ne_zero; change 0 < ((k : ℂ) * (τ : ℂ)).im
  rw [show (k : ℂ) = ((k : ℝ) : ℂ) by norm_cast, Complex.im_ofReal_mul]
  exact mul_pos (Nat.cast_pos.mpr hk) τ.im_pos

private lemma meromorphicAt_and_laurentQExpansion_qParam_zpow_neg {h : ℝ} (hh : 0 < h) (r : ℕ) :
    MeromorphicAt (cuspFunction h (fun τ : ℍ ↦ 𝕢 h (τ : ℂ) ^ (-(r : ℤ)))) 0 ∧
      laurentQExpansion h (fun τ : ℍ ↦ 𝕢 h (τ : ℂ) ^ (-(r : ℤ))) =
        HahnSeries.single (-(r : ℤ)) (1 : ℂ) := by
  obtain ⟨hmer, hexp⟩ := meromorphicAt_and_laurentQExpansion_of_hasSum_qParam
    (a := fun n : ℕ ↦ if n = r then (1 : ℂ) else 0) hh
    (Eventually.of_forall fun τ : ℍ ↦ (hasSum_ite_eq r (𝕢 h (τ : ℂ) ^ r)).congr_fun fun n ↦ by
      split_ifs with h <;> simp [h])
  have hsingle : laurentQExpansion h (fun τ : ℍ ↦ 𝕢 h (τ : ℂ) ^ r) =
      HahnSeries.single (r : ℤ) (1 : ℂ) := by
    rw [hexp]; ext k; rcases k with n | n
    · rw [Int.ofNat_eq_natCast, HahnSeries.ofPowerSeries_apply_coeff, PowerSeries.coeff_mk,
        HahnSeries.coeff_single]; by_cases hnr : n = r <;> simp [hnr, Ne.symm]
    · rw [HahnSeries.ofPowerSeries_apply, HahnSeries.embDomain_of_notMem_range
        (by rintro ⟨m, hm⟩; exact absurd hm (by simp)), HahnSeries.coeff_single,
        ite_eq_right (by omega)]
  rw [show (fun τ : ℍ ↦ 𝕢 h (τ : ℂ) ^ (-(r : ℤ))) = (fun τ : ℍ ↦ 𝕢 h (τ : ℂ) ^ r)⁻¹ by
    funext τ; simp [zpow_neg]]
  refine ⟨meromorphicAt_cuspFunction_inv hmer, ?_⟩
  rw [laurentQExpansion_inv hmer, hsingle]; exact inv_eq_of_mul_eq_one_right
    (by rw [HahnSeries.single_mul_single, add_neg_cancel, mul_one]; rfl)

private lemma eulerProd_vadd_nat {N k : ℕ} (hN : 1 ≤ N) (τ : ℍ) :
    (∏' n : ℕ, (1 - 𝕢 (N : ℝ) ((((N : ℝ) +ᵥ τ : ℍ) : ℂ)) ^ (k * (n + 1)))) =
      ∏' n : ℕ, (1 - 𝕢 (N : ℝ) (τ : ℂ) ^ (k * (n + 1))) := by
  simp only [qParam_vadd_nat hN]

private lemma eta_eq_exp_mul_eulerProd (k : ℕ) (N : ℕ) (hN : 1 ≤ N) (τ : ℍ) :
    η (((k : ℂ) / (N : ℂ)) * (τ : ℂ)) =
      exp (2 * π * I * (k : ℂ) * (τ : ℂ) / (24 * (N : ℂ))) *
        ∏' n : ℕ, (1 - 𝕢 (N : ℝ) (τ : ℂ) ^ (k * (n + 1))) := by
  have hNC : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [TauCeti.ModularForm.eta_eq_exp_mul_tprod]; congr 1
  · congr 1; field_simp [hNC]
  · refine tprod_congr fun n ↦ ?_; congr 1
    simp only [Function.Periodic.qParam, Complex.ofReal_natCast, ← Complex.exp_nat_mul]
    congr 1; push_cast; field_simp [hNC]

private lemma denom_S (τ : ℍ) : UpperHalfPlane.denom ModularGroup.S τ = (τ : ℂ) := by
  rw [ModularGroup.denom_apply]; simp [ModularGroup.S]

private lemma S_smul_eq_neg_one_div (τ : ℍ) :
    ((ModularGroup.S • τ : ℍ) : ℂ) = -1 / (τ : ℂ) := by
  rw [UpperHalfPlane.modular_S_smul]; simp [div_eq_mul_inv]

private lemma eta_neg_one_div_mul_sq (k : ℕ) (hk : 0 < k) (τ : ℍ) :
    η ((k : ℂ) * (-1 / (τ : ℂ))) ^ 2 =
      -I * ((τ : ℂ) / (k : ℂ)) * η ((τ : ℂ) / (k : ℂ)) ^ 2 := by
  have hτ : (τ : ℂ) ≠ 0 := UpperHalfPlane.ne_zero τ
  have hkC : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have him : 0 < ((τ : ℂ) / (k : ℂ)).im := by
    rw [show (k : ℂ) = ((k : ℝ) : ℂ) by norm_cast, Complex.div_ofReal_im]
    exact div_pos τ.im_pos (Nat.cast_pos.mpr hk)
  rw [show (k : ℂ) * (-1 / (τ : ℂ)) = -1 / ((τ : ℂ) / (k : ℂ)) by field_simp [hτ, hkC]]
  exact TauCeti.ModularForm.eta_neg_one_div_sq him

end SharedObstructionHelpers

/-! ### 3. General Weight-Two Level-N Torsion Obstruction API -/

section GeneralTorsionObstruction

private lemma torsionEval_S_slash_eq {m N r : ℕ} (hN : 2 ≤ N)
    (φ : weakJacobiSubmodule m) {E F₀ : ℍ → ℂ} {c₀ : ℂ}
    (hES : ∀ τ : ℍ, (E ∣[(2 : ℤ)] ModularGroup.S) τ *
        exp (2 * π * I * (m : ℂ) * (τ : ℂ) / (N : ℂ) ^ 2) =
      c₀ * (F₀ τ * (𝕢 (N : ℝ) (τ : ℂ) ^ (-(r : ℤ)) * 𝕢 (N : ℝ) (τ : ℂ) ^ m))) :
    ((fun τ : ℍ ↦ E τ * φ.1 τ ((1 / (N : ℝ) : ℝ) : ℂ)) ∣[(2 : ℤ)] ModularGroup.S) =
      fun τ : ℍ ↦ c₀ * (F₀ τ * (𝕢 (N : ℝ) (τ : ℂ) ^ (-(r : ℤ)) *
        (𝕢 (N : ℝ) (τ : ℂ) ^ m * φ.1 τ ((τ : ℂ) / (N : ℂ))))) := by
  funext τ
  have hJ := jacobi_eval_div_S (N := N) (by omega) φ τ
  have hmul : ((fun τ : ℍ ↦ E τ * φ.1 τ ((1 / (N : ℝ) : ℝ) : ℂ)) ∣[(2 : ℤ)] ModularGroup.S) τ =
      (E ∣[(2 : ℤ)] ModularGroup.S) τ * φ.1 (ModularGroup.S • τ) (1 / (N : ℂ)) := by
    simp only [ModularForm.SL_slash_apply]; push_cast; ring
  rw [hmul, hJ, ← mul_assoc, hES τ]; ring

/-- Holomorphicity on `ℍ`, `1`-periodicity at `∞`, and `N`-periodicity of `(f ∣[2] S)` at
cusp `0` for `f τ = E τ * φ.1 τ (1 / N)` under a weight-`2` modular multiplier `(E, F₀, c₀)`. -/
theorem torsionEval_holomorphic_and_periodic {m N r : ℕ} (hN : 2 ≤ N)
    (φ : weakJacobiSubmodule m) {E F₀ : ℍ → ℂ} {c₀ : ℂ}
    (hE_hol : MDiff E) (hE_1 : ∀ τ : ℍ, E ((1 : ℝ) +ᵥ τ) = E τ)
    (hF0_per : ∀ τ : ℍ, F₀ ((N : ℝ) +ᵥ τ) = F₀ τ)
    (hES : ∀ τ : ℍ, (E ∣[(2 : ℤ)] ModularGroup.S) τ *
        exp (2 * π * I * (m : ℂ) * (τ : ℂ) / (N : ℂ) ^ 2) =
      c₀ * (F₀ τ * (𝕢 (N : ℝ) (τ : ℂ) ^ (-(r : ℤ)) * 𝕢 (N : ℝ) (τ : ℂ) ^ m))) :
    let f : ℍ → ℂ := fun τ ↦ E τ * φ.1 τ ((1 / (N : ℝ) : ℝ) : ℂ)
    MDiff f ∧
      (∀ τ : ℍ, f ((1 : ℝ) +ᵥ τ) = f τ) ∧
      (∀ τ : ℍ, (f ∣[(2 : ℤ)] ModularGroup.S) ((N : ℝ) +ᵥ τ) =
        (f ∣[(2 : ℤ)] ModularGroup.S) τ) := by
  intro f
  have hS_eq := torsionEval_S_slash_eq hN φ hES
  refine ⟨hE_hol.mul (mdifferentiable_jacobi_const φ _), fun τ ↦ ?_, fun τ ↦ ?_⟩
  · dsimp only [f]; rw [hE_1, jacobi_vadd_one]
  · rw [hS_eq]; dsimp only
    rw [hF0_per, qParam_vadd_nat (by omega), jacobi_line_vadd_N (by omega) φ τ]

/-- Cusp-`∞` meromorphicity and constant-term evaluation of `f τ = E τ * φ.1 τ (z₀ : ℂ)` for an
extremal weak Jacobi form `φ` and a multiplier `E` with constant term `1`. -/
theorem laurentQExpansion_coeff_zero_torsionEval_infty {m : ℕ} (hm : 1 ≤ m)
    (φ : weakJacobiSubmodule m) (hφ : IsExtremalWeakJacobiForm φ) (z₀ : ℝ)
    {E : ℍ → ℂ} {PF : ℤ⟦X⟧}
    (hE_mer : MeromorphicAt (cuspFunction 1 E) 0)
    (hE_exp : laurentQExpansion 1 E = intSeriesToLaurent PF)
    (hPF0 : PF.coeff 0 = 1) :
    MeromorphicAt (cuspFunction 1 (fun τ : ℍ ↦ E τ * φ.1 τ (z₀ : ℂ))) 0 ∧
      (laurentQExpansion 1 (fun τ : ℍ ↦ E τ * φ.1 τ (z₀ : ℂ))).coeff 0 =
        12 * (m : ℂ) - 2 + exp (2 * π * I * (m : ℂ) * (z₀ : ℂ)) +
          exp (-2 * π * I * (m : ℂ) * (z₀ : ℂ)) := by
  obtain ⟨hJ_mer, hJ_exp⟩ := meromorphicAt_and_laurentQExpansion_jacobi_const hm φ (z₀ : ℂ)
  refine ⟨meromorphicAt_cuspFunction_mul hE_mer hJ_mer, ?_⟩
  have hmul := laurentQExpansion_mul hE_mer hJ_mer
  change (laurentQExpansion 1 (E * fun τ : ℍ ↦ φ.1 τ (z₀ : ℂ))).coeff 0 = _
  rw [hmul, hE_exp, intSeriesToLaurent_def, hJ_exp, ← map_mul,
    show (0 : ℤ) = ((0 : ℕ) : ℤ) by rfl, HahnSeries.ofPowerSeries_apply_coeff,
    PowerSeries.coeff_zero_eq_constantCoeff, map_mul,
    ← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_map, hPF0, map_one, one_mul,
    PowerSeries.coeff_mk, extremal_f0_eval hm φ hφ (z₀ : ℂ), extremal_coeff_zero_zero hm φ hφ]

private lemma coeff_zero_laurentQExpansion_mul_qParam_zpow_jacobi_line
    {m N r : ℕ} (hm : 1 ≤ m) (hN : 2 ≤ N) (hr : N * r ≤ (N - 1) * m)
    (hnonpolar : N * r = (N - 1) * m → ∀ n : ℕ, N ^ 2 * n ≠ m)
    (φ : weakJacobiSubmodule m) (hφ : IsExtremalWeakJacobiForm φ)
    {F : ℍ → ℂ} {PF : ℤ⟦X⟧}
    (hF_mer : MeromorphicAt (cuspFunction (N : ℝ) F) 0)
    (hF_exp : laurentQExpansion (N : ℝ) F = intSeriesToLaurent PF) :
    MeromorphicAt (cuspFunction (N : ℝ) (fun τ : ℍ ↦
        F τ * (𝕢 (N : ℝ) (τ : ℂ) ^ (-(r : ℤ)) *
          (𝕢 (N : ℝ) (τ : ℂ) ^ m * φ.1 τ ((τ : ℂ) / (N : ℂ)))))) 0 ∧
      (laurentQExpansion (N : ℝ) (fun τ : ℍ ↦
        F τ * (𝕢 (N : ℝ) (τ : ℂ) ^ (-(r : ℤ)) *
          (𝕢 (N : ℝ) (τ : ℂ) ^ m * φ.1 τ ((τ : ℂ) / (N : ℂ)))))).coeff 0 =
        ((PF * svSeriesAN N).coeff r : ℂ) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsum := hasSum_jacobi_torsion_line hm hN φ 0
  simp only [Complex.ofReal_zero, add_zero, mul_zero, Complex.exp_zero, mul_one] at hsum
  obtain ⟨hL_mer, hL_exp⟩ := meromorphicAt_and_laurentQExpansion_of_hasSum_qParam hNpos hsum
  obtain ⟨hq_mer, hq_exp⟩ := meromorphicAt_and_laurentQExpansion_qParam_zpow_neg hNpos r
  have hqL_mer := meromorphicAt_cuspFunction_mul hq_mer hL_mer
  refine ⟨meromorphicAt_cuspFunction_mul hF_mer hqL_mer, ?_⟩
  let Q : PowerSeries ℂ := PowerSeries.mk fun j : ℕ ↦
    ∑ n ∈ Finset.range (j + m + 1),
      weakJacobiCoeffMap m φ n ((j : ℤ) - (m : ℤ) - (N : ℤ) * (n : ℤ))
  have hF_mul := laurentQExpansion_mul hF_mer hqL_mer
  have hqL_mul := laurentQExpansion_mul hq_mer hL_mer
  change (laurentQExpansion (N : ℝ) (F * ((fun τ : ℍ ↦ 𝕢 (N : ℝ) (τ : ℂ) ^ (-(r : ℤ))) *
    fun τ : ℍ ↦ 𝕢 (N : ℝ) (τ : ℂ) ^ m * φ.1 τ ((τ : ℂ) / (N : ℂ))))).coeff 0 = _
  rw [hF_mul, hqL_mul, hF_exp, intSeriesToLaurent_def, hq_exp, hL_exp]
  have hQ_eq : ∀ j ≤ r, Q.coeff j = ((svSeriesAN N).coeff j : ℂ) := fun j hj ↦ by
    rw [PowerSeries.coeff_mk, coeff_svSeriesAN hN j]
    have hsub : Finset.range (j + 1) ⊆ Finset.range (j + m + 1) := Finset.range_mono (by omega)
    have hcond_of : ∀ n : ℕ, N * j < (N - 1) * m ∨ (N * j = (N - 1) * m ∧ N ^ 2 * n ≠ m) :=
      fun n ↦ (lt_or_eq_of_le (by nlinarith : N * j ≤ (N - 1) * m)).imp id fun heq ↦
        ⟨heq, hnonpolar (by nlinarith) n⟩
    rw [← Finset.sum_subset hsub]
    · push_cast
      exact Finset.sum_congr rfl fun n _ ↦ extremal_coeff_line hm hN φ hφ n (hcond_of n)
    · intro n hn hnot; simp only [Finset.mem_range] at hn hnot
      rw [extremal_coeff_line hm hN φ hφ n (hcond_of n)]
      have hgt : n < ((j : ℤ) - (N : ℤ) * (n : ℤ)).natAbs := by
        have hN2 : (2 : ℤ) ≤ (N : ℤ) := by exact_mod_cast hN
        have hjn : (j : ℤ) + 1 ≤ (n : ℤ) := by omega
        have hneg : (j : ℤ) - (N : ℤ) * (n : ℤ) < -(n : ℤ) := by nlinarith
        omega
      rw [superVirasoroVacuumCoeff_eq_zero_of_lt_natAbs (by omega), Int.cast_zero]
  rw [← mul_assoc, mul_comm _ (HahnSeries.single (-(r : ℤ)) (1 : ℂ)), mul_assoc,
    ← map_mul, show (0 : ℤ) = ((r : ℕ) : ℤ) + -(r : ℤ) by ring,
    HahnSeries.coeff_single_mul_add, one_mul, HahnSeries.ofPowerSeries_apply_coeff,
    PowerSeries.coeff_mul, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  push_cast; refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [Finset.mem_range] at hi; rw [PowerSeries.coeff_map, eq_intCast, hQ_eq (r - i) (by omega)]

/-- Cusp-`0` meromorphicity and constant-term evaluation of `(f ∣[2] S)` in `q_{1/N}` for
`f τ = E τ * φ.1 τ (1 / N)` under an extremal weak Jacobi form `φ` and multiplier `(E, F₀, PF₀,
c₀)`. -/
theorem laurentQExpansion_coeff_zero_torsionEval_cuspZero {m N r : ℕ} (hm : 1 ≤ m) (hN : 2 ≤ N)
    (hr : N * r ≤ (N - 1) * m) (hnonpolar : N * r = (N - 1) * m → ∀ n : ℕ, N ^ 2 * n ≠ m)
    (φ : weakJacobiSubmodule m) (hφ : IsExtremalWeakJacobiForm φ)
    {E F₀ : ℍ → ℂ} {PF₀ : ℤ⟦X⟧} {c₀ : ℂ}
    (hF0_mer : MeromorphicAt (cuspFunction (N : ℝ) F₀) 0)
    (hF0_exp : laurentQExpansion (N : ℝ) F₀ = intSeriesToLaurent PF₀)
    (hES : ∀ τ : ℍ, (E ∣[(2 : ℤ)] ModularGroup.S) τ *
        exp (2 * π * I * (m : ℂ) * (τ : ℂ) / (N : ℂ) ^ 2) =
      c₀ * (F₀ τ * (𝕢 (N : ℝ) (τ : ℂ) ^ (-(r : ℤ)) * 𝕢 (N : ℝ) (τ : ℂ) ^ m))) :
    let f : ℍ → ℂ := fun τ ↦ E τ * φ.1 τ ((1 / (N : ℝ) : ℝ) : ℂ)
    MeromorphicAt (cuspFunction (N : ℝ) (f ∣[(2 : ℤ)] ModularGroup.S)) 0 ∧
      (laurentQExpansion (N : ℝ) (f ∣[(2 : ℤ)] ModularGroup.S)).coeff 0 =
        c₀ * ((PF₀ * svSeriesAN N).coeff r : ℂ) := by
  intro f
  have hS_eq := torsionEval_S_slash_eq hN φ hES
  obtain ⟨hS_mer, hS_c0⟩ := coeff_zero_laurentQExpansion_mul_qParam_zpow_jacobi_line
    hm hN hr hnonpolar φ hφ hF0_mer hF0_exp
  refine ⟨by
    rw [hS_eq]
    exact meromorphicAt_cuspFunction_mul (meromorphicAt_cuspFunction_const _) hS_mer, ?_⟩
  rw [hS_eq]; change (laurentQExpansion (N : ℝ) (c₀ • _)).coeff 0 = _
  rw [laurentQExpansion_smul hS_mer, HahnSeries.coeff_smul, smul_eq_mul, hS_c0]

/-- **General level-`N` weight-`2` torsion obstruction theorem**: combines the cusp-`∞` and
cusp-`0` constant-term evaluations of `f τ = E τ * φ.1 τ (1 / N)` with any level-`N` weight-`2`
residue-sum identity `[q^0] g + N * [q_{1/N}^0] (g ∣[2] S) = 0`. -/
theorem weight_two_levelN_torsion_obstruction {m N r : ℕ} (hm : 1 ≤ m) (hN : 2 ≤ N)
    (hr : N * r ≤ (N - 1) * m) (hnonpolar : N * r = (N - 1) * m → ∀ n : ℕ, N ^ 2 * n ≠ m)
    (φ : weakJacobiSubmodule m) (hφ : IsExtremalWeakJacobiForm φ)
    {E F₀ : ℍ → ℂ} {PF PF₀ : ℤ⟦X⟧} {c₀ : ℂ}
    (hE_hol : MDiff E) (hE_1 : ∀ τ : ℍ, E ((1 : ℝ) +ᵥ τ) = E τ)
    (hE_mer : MeromorphicAt (cuspFunction 1 E) 0)
    (hE_exp : laurentQExpansion 1 E = intSeriesToLaurent PF) (hPF0 : PF.coeff 0 = 1)
    (hF0_per : ∀ τ : ℍ, F₀ ((N : ℝ) +ᵥ τ) = F₀ τ)
    (hF0_mer : MeromorphicAt (cuspFunction (N : ℝ) F₀) 0)
    (hF0_exp : laurentQExpansion (N : ℝ) F₀ = intSeriesToLaurent PF₀)
    (hES : ∀ τ : ℍ, (E ∣[(2 : ℤ)] ModularGroup.S) τ *
        exp (2 * π * I * (m : ℂ) * (τ : ℂ) / (N : ℂ) ^ 2) =
      c₀ * (F₀ τ * (𝕢 (N : ℝ) (τ : ℂ) ^ (-(r : ℤ)) * 𝕢 (N : ℝ) (τ : ℂ) ^ m)))
    (hres : ∀ {f : ℍ → ℂ}, MDiff f →
      (∀ τ : ℍ, f ((1 : ℝ) +ᵥ τ) = f τ) →
      (∀ τ : ℍ, (f ∣[(2 : ℤ)] ModularGroup.S) ((N : ℝ) +ᵥ τ) =
        (f ∣[(2 : ℤ)] ModularGroup.S) τ) →
      MeromorphicAt (cuspFunction 1 f) 0 →
      MeromorphicAt (cuspFunction (N : ℝ) (f ∣[(2 : ℤ)] ModularGroup.S)) 0 →
      (laurentQExpansion 1 f).coeff 0 +
        (N : ℂ) * (laurentQExpansion (N : ℝ) (f ∣[(2 : ℤ)] ModularGroup.S)).coeff 0 = 0) :
    12 * (m : ℂ) - 2 + exp (2 * π * I * (m : ℂ) / (N : ℂ)) +
        exp (-2 * π * I * (m : ℂ) / (N : ℂ)) +
        (N : ℂ) * c₀ * ((PF₀ * svSeriesAN N).coeff r : ℂ) = 0 := by
  obtain ⟨hf_hol, hf1, hfSN⟩ := torsionEval_holomorphic_and_periodic hN φ hE_hol hE_1 hF0_per hES
  obtain ⟨hf_mer, hf_c0⟩ := laurentQExpansion_coeff_zero_torsionEval_infty hm φ hφ (1 / (N : ℝ))
    hE_mer hE_exp hPF0
  obtain ⟨hfS_mer, hfS_c0⟩ := laurentQExpansion_coeff_zero_torsionEval_cuspZero hm hN hr hnonpolar
    φ hφ hF0_mer hF0_exp hES
  have hsum := hres hf_hol hf1 hfSN hf_mer hfS_mer
  rw [hf_c0, hfS_c0, show 2 * π * I * (m : ℂ) * ((1 / (N : ℝ) : ℝ) : ℂ) =
      2 * π * I * (m : ℂ) / (N : ℂ) by push_cast; ring,
    show -2 * π * I * (m : ℂ) * ((1 / (N : ℝ) : ℝ) : ℂ) =
      -2 * π * I * (m : ℂ) / (N : ℂ) by push_cast; ring] at hsum
  linear_combination hsum

/-- Unconditional **level-`2` weight-`2` torsion obstruction theorem** at `z = 1 / 2`. -/
theorem weight_two_level2_torsion_obstruction {m r : ℕ} (hm : 1 ≤ m)
    (hr : 2 * r ≤ m) (hnonpolar : 2 * r = m → ∀ n : ℕ, 4 * n ≠ m)
    (φ : weakJacobiSubmodule m) (hφ : IsExtremalWeakJacobiForm φ)
    {E F₀ : ℍ → ℂ} {PF PF₀ : ℤ⟦X⟧} {c₀ : ℂ}
    (hE_hol : MDiff E) (hE_1 : ∀ τ : ℍ, E ((1 : ℝ) +ᵥ τ) = E τ)
    (hE_mer : MeromorphicAt (cuspFunction 1 E) 0)
    (hE_exp : laurentQExpansion 1 E = intSeriesToLaurent PF) (hPF0 : PF.coeff 0 = 1)
    (hF0_per : ∀ τ : ℍ, F₀ ((2 : ℝ) +ᵥ τ) = F₀ τ)
    (hF0_mer : MeromorphicAt (cuspFunction 2 F₀) 0)
    (hF0_exp : laurentQExpansion 2 F₀ = intSeriesToLaurent PF₀)
    (hES : ∀ τ : ℍ, (E ∣[(2 : ℤ)] ModularGroup.S) τ *
        exp (2 * π * I * (m : ℂ) * (τ : ℂ) / (2 : ℂ) ^ 2) =
      c₀ * (F₀ τ * (𝕢 2 (τ : ℂ) ^ (-(r : ℤ)) * 𝕢 2 (τ : ℂ) ^ m))) :
    12 * (m : ℂ) - 2 + exp (π * I * (m : ℂ)) + exp (-π * I * (m : ℂ)) +
        2 * c₀ * ((PF₀ * svSeriesAN 2).coeff r : ℂ) = 0 := by
  have h := weight_two_levelN_torsion_obstruction (m := m) (N := 2) (r := r) hm (by decide)
    (by omega) (by simpa using hnonpolar) φ hφ hE_hol hE_1 hE_mer hE_exp hPF0
    (by simpa using hF0_per) (by simpa using hF0_mer) (by simpa using hF0_exp)
    (by simpa using hES) (fun h1 h2 h3 h4 h5 ↦ by
      simpa using weight_two_residue_sum_level2 h1 h2 (by simpa using h3) h4 (by simpa using h5))
  simpa only [Nat.cast_ofNat, show 2 * π * I * (m : ℂ) / (2 : ℂ) = π * I * (m : ℂ) by ring,
    show -2 * π * I * (m : ℂ) / (2 : ℂ) = -π * I * (m : ℂ) by ring] using h

/-- Unconditional **level-`3` weight-`2` torsion obstruction theorem** at `z = 1 / 3`. -/
theorem weight_two_level3_torsion_obstruction {m r : ℕ} (hm : 1 ≤ m)
    (hr : 3 * r ≤ 2 * m) (hnonpolar : 3 * r = 2 * m → ∀ n : ℕ, 9 * n ≠ m)
    (φ : weakJacobiSubmodule m) (hφ : IsExtremalWeakJacobiForm φ)
    {E F₀ : ℍ → ℂ} {PF PF₀ : ℤ⟦X⟧} {c₀ : ℂ}
    (hE_hol : MDiff E) (hE_1 : ∀ τ : ℍ, E ((1 : ℝ) +ᵥ τ) = E τ)
    (hE_mer : MeromorphicAt (cuspFunction 1 E) 0)
    (hE_exp : laurentQExpansion 1 E = intSeriesToLaurent PF) (hPF0 : PF.coeff 0 = 1)
    (hF0_per : ∀ τ : ℍ, F₀ ((3 : ℝ) +ᵥ τ) = F₀ τ)
    (hF0_mer : MeromorphicAt (cuspFunction 3 F₀) 0)
    (hF0_exp : laurentQExpansion 3 F₀ = intSeriesToLaurent PF₀)
    (hES : ∀ τ : ℍ, (E ∣[(2 : ℤ)] ModularGroup.S) τ *
        exp (2 * π * I * (m : ℂ) * (τ : ℂ) / (3 : ℂ) ^ 2) =
      c₀ * (F₀ τ * (𝕢 3 (τ : ℂ) ^ (-(r : ℤ)) * 𝕢 3 (τ : ℂ) ^ m))) :
    12 * (m : ℂ) - 2 + exp (2 * π * I * (m : ℂ) / 3) + exp (-2 * π * I * (m : ℂ) / 3) +
        3 * c₀ * ((PF₀ * svSeriesAN 3).coeff r : ℂ) = 0 := by
  have h := weight_two_levelN_torsion_obstruction (m := m) (N := 3) (r := r) hm (by decide)
    (by omega) (by simpa using hnonpolar) φ hφ hE_hol hE_1 hE_mer hE_exp hPF0
    (by simpa using hF0_per) (by simpa using hF0_mer) (by simpa using hF0_exp)
    (by simpa using hES) (fun h1 h2 h3 h4 h5 ↦ by
      simpa using weight_two_residue_sum_level3 h1 h2 (by simpa using h3) h4 (by simpa using h5))
  simpa only [Nat.cast_ofNat] using h

/-- Unconditional **level-`4` weight-`2` torsion obstruction theorem** at `z = 1 / 4`, including
the cusp-`1 / 2` contribution `[q^0] (f ∣[2] cuspMatHalf)`. -/
theorem weight_two_level4_torsion_obstruction {m r : ℕ} (hm : 1 ≤ m)
    (hr : 4 * r ≤ 3 * m) (hnonpolar : 4 * r = 3 * m → ∀ n : ℕ, 16 * n ≠ m)
    (φ : weakJacobiSubmodule m) (hφ : IsExtremalWeakJacobiForm φ)
    {E F₀ : ℍ → ℂ} {PF PF₀ : ℤ⟦X⟧} {c₀ : ℂ}
    (hE_hol : MDiff E) (hE_1 : ∀ τ : ℍ, E ((1 : ℝ) +ᵥ τ) = E τ)
    (hE_mer : MeromorphicAt (cuspFunction 1 E) 0)
    (hE_exp : laurentQExpansion 1 E = intSeriesToLaurent PF) (hPF0 : PF.coeff 0 = 1)
    (hF0_per : ∀ τ : ℍ, F₀ ((4 : ℝ) +ᵥ τ) = F₀ τ)
    (hF0_mer : MeromorphicAt (cuspFunction 4 F₀) 0)
    (hF0_exp : laurentQExpansion 4 F₀ = intSeriesToLaurent PF₀)
    (hES : ∀ τ : ℍ, (E ∣[(2 : ℤ)] ModularGroup.S) τ *
        exp (2 * π * I * (m : ℂ) * (τ : ℂ) / (4 : ℂ) ^ 2) =
      c₀ * (F₀ τ * (𝕢 4 (τ : ℂ) ^ (-(r : ℤ)) * 𝕢 4 (τ : ℂ) ^ m)))
    (hfM_mer : MeromorphicAt (cuspFunction 1
      ((fun τ : ℍ ↦ E τ * φ.1 τ ((1 / 4 : ℝ) : ℂ)) ∣[(2 : ℤ)] cuspMatHalf)) 0) :
    12 * (m : ℂ) - 2 + exp (π * I * (m : ℂ) / 2) + exp (-π * I * (m : ℂ) / 2) +
        4 * c₀ * ((PF₀ * svSeriesAN 4).coeff r : ℂ) +
        (laurentQExpansion 1
          ((fun τ : ℍ ↦ E τ * φ.1 τ ((1 / 4 : ℝ) : ℂ)) ∣[(2 : ℤ)] cuspMatHalf)).coeff 0 = 0 := by
  let f : ℍ → ℂ := fun τ ↦ E τ * φ.1 τ ((1 / 4 : ℝ) : ℂ)
  obtain ⟨hf_hol, hf1, hfS4⟩ := torsionEval_holomorphic_and_periodic (N := 4) (by decide) φ
    hE_hol hE_1 (by simpa using hF0_per) (by simpa using hES)
  obtain ⟨hf_mer, hf_c0⟩ := laurentQExpansion_coeff_zero_torsionEval_infty hm φ hφ (1 / 4)
    hE_mer hE_exp hPF0
  obtain ⟨hfS_mer, hfS_c0⟩ := laurentQExpansion_coeff_zero_torsionEval_cuspZero (N := 4) hm
    (by decide) (by omega) (by simpa using hnonpolar) φ hφ (by simpa using hF0_mer)
    (by simpa using hF0_exp) (by simpa using hES)
  simp only [Nat.cast_ofNat] at hf_hol hf1 hfS4 hfS_mer hfS_c0
  have hres := weight_two_residue_sum_level4 hf_hol hf1 hfS4 hf_mer hfS_mer hfM_mer
  rw [hf_c0, hfS_c0, show 2 * π * I * (m : ℂ) * ((1 / 4 : ℝ) : ℂ) = π * I * (m : ℂ) / 2 by
        push_cast; ring,
      show -2 * π * I * (m : ℂ) * ((1 / 4 : ℝ) : ℂ) = -π * I * (m : ℂ) / 2 by
        push_cast; ring] at hres
  linear_combination hres

end GeneralTorsionObstruction

/-! ### 4. First Four Super-Virasoro Obstruction Specializations -/

section FirstFourObstructions

private lemma eta_quot2_torsion_data {N b' m r : ℕ} (hN : 2 ≤ N) (_hb : 1 ≤ b')
    (haN : b' + 2 = N * b') (hm : 1 ≤ m) (hr : N * r ≤ (N - 1) * m)
    (hnonpolar : N * r = (N - 1) * m → ∀ n : ℕ, N ^ 2 * n ≠ m)
    (hbal : (2 * ((b' + 2 : ℕ) : ℂ) * (N : ℂ) - 2 * (b' : ℂ)) * (N : ℂ) + 24 * (m : ℂ) =
      24 * (N : ℂ) * ((m : ℂ) - (r : ℂ)))
    (φ : weakJacobiSubmodule m) (hφ : IsExtremalWeakJacobiForm φ)
    (hres : ∀ {f : ℍ → ℂ}, MDiff f →
      (∀ τ : ℍ, f ((1 : ℝ) +ᵥ τ) = f τ) →
      (∀ τ : ℍ, (f ∣[(2 : ℤ)] ModularGroup.S) ((N : ℝ) +ᵥ τ) =
        (f ∣[(2 : ℤ)] ModularGroup.S) τ) →
      MeromorphicAt (cuspFunction 1 f) 0 →
      MeromorphicAt (cuspFunction (N : ℝ) (f ∣[(2 : ℤ)] ModularGroup.S)) 0 →
      (laurentQExpansion 1 f).coeff 0 +
        (N : ℂ) * (laurentQExpansion (N : ℝ) (f ∣[(2 : ℤ)] ModularGroup.S)).coeff 0 = 0) :
    12 * (m : ℂ) - 2 + exp (2 * π * I * (m : ℂ) / (N : ℂ)) +
        exp (-2 * π * I * (m : ℂ) / (N : ℂ)) -
        (N : ℂ) ^ (b' + 1) *
          (((svSubPow N svPhiSeries ^ (2 * (b' + 2)) * svPartSeries ^ (2 * b') *
            svSeriesAN N).coeff r : ℂ)) = 0 := by
  let a' : ℕ := b' + 2
  let E : ℍ → ℂ := fun τ ↦ η (τ : ℂ) ^ (2 * a') / η ((N : ℂ) * (τ : ℂ)) ^ (2 * b')
  let F₀ : ℍ → ℂ := fun τ ↦
    (∏' n : ℕ, (1 - 𝕢 (N : ℝ) (τ : ℂ) ^ (N * (n + 1)))) ^ (2 * a') *
      ((∏' n : ℕ, (1 - 𝕢 (N : ℝ) (τ : ℂ) ^ (1 * (n + 1))))⁻¹) ^ (2 * b')
  have hE_inf : ∀ τ : ℍ, E τ =
      (∏' n : ℕ, (1 - 𝕢 1 (τ : ℂ) ^ (1 * (n + 1)))) ^ (2 * a') *
        ((∏' n : ℕ, (1 - 𝕢 1 (τ : ℂ) ^ (N * (n + 1))))⁻¹) ^ (2 * b') := fun τ ↦ by
    have h1 := eta_eq_exp_mul_eulerProd 1 1 le_rfl τ
    have hN1 := eta_eq_exp_mul_eulerProd N 1 le_rfl τ
    simp only [Nat.cast_one, div_one] at h1 hN1
    rw [show (1 : ℂ) * (τ : ℂ) = (τ : ℂ) by ring] at h1
    dsimp only [E]; rw [h1, hN1, mul_pow, mul_pow, div_eq_mul_inv, mul_inv, ← inv_pow]
    have hexp : exp (2 * π * I * 1 * (τ : ℂ) / (24 * 1)) ^ (2 * a') *
        (exp (2 * π * I * (N : ℂ) * (τ : ℂ) / (24 * 1)) ^ (2 * b'))⁻¹ = 1 := by
      rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_neg, ← Complex.exp_add]
      convert Complex.exp_zero using 2
      have haNC : (a' : ℂ) = (N : ℂ) * (b' : ℂ) := by exact_mod_cast haN
      push_cast; rw [haNC]; ring
    linear_combination ((∏' n : ℕ, (1 - 𝕢 1 (τ : ℂ) ^ (1 * (n + 1)))) ^ (2 * a') *
      ((∏' n : ℕ, (1 - 𝕢 1 (τ : ℂ) ^ (N * (n + 1))))⁻¹) ^ (2 * b')) * hexp
  have hE_S : ∀ τ : ℍ, (E ∣[(2 : ℤ)] ModularGroup.S) τ =
      -((N : ℂ) ^ b') * (η (τ : ℂ) ^ (2 * a') / η ((τ : ℂ) / (N : ℂ)) ^ (2 * b')) := fun τ ↦ by
    have hτ : (τ : ℂ) ≠ 0 := UpperHalfPlane.ne_zero τ
    have hNC : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have h1 := eta_neg_one_div_mul_sq 1 one_pos τ
    have hN2 := eta_neg_one_div_mul_sq N (by omega) τ
    simp only [Nat.cast_one, one_mul, div_one] at h1 hN2
    rw [ModularForm.SL_slash_apply, denom_S, zpow_neg, zpow_ofNat]
    dsimp only [E]; rw [S_smul_eq_neg_one_div,
      show η (-1 / (τ : ℂ)) ^ (2 * a') = (η (-1 / (τ : ℂ)) ^ 2) ^ a' by ring,
      show η ((N : ℂ) * (-1 / (τ : ℂ))) ^ (2 * b') =
        (η ((N : ℂ) * (-1 / (τ : ℂ))) ^ 2) ^ b' by ring, h1, hN2]
    have hne : η ((τ : ℂ) / (N : ℂ)) ≠ 0 := _root_.ModularForm.eta_ne_zero (by
      change 0 < ((τ : ℂ) / (N : ℂ)).im
      rw [show (N : ℂ) = ((N : ℝ) : ℂ) by norm_cast, Complex.div_ofReal_im]
      exact div_pos τ.im_pos (Nat.cast_pos.mpr (by omega)))
    have ha_pow : (-I * (τ : ℂ) * η (τ : ℂ) ^ 2) ^ a' =
        (-I * (τ : ℂ)) ^ 2 * (-I * (τ : ℂ)) ^ b' * (η (τ : ℂ) ^ 2) ^ a' := by
      rw [mul_pow, show a' = b' + 2 by rfl, pow_add]; ring
    have hb_pow : (-I * ((τ : ℂ) / (N : ℂ)) * η ((τ : ℂ) / (N : ℂ)) ^ 2) ^ b' =
        (-I * (τ : ℂ)) ^ b' * ((N : ℂ) ^ b')⁻¹ * (η ((τ : ℂ) / (N : ℂ)) ^ 2) ^ b' := by
      rw [div_eq_mul_inv, mul_pow, mul_pow, mul_pow, inv_pow]; ring
    have hI2 : (-I * (τ : ℂ)) ^ 2 = -((τ : ℂ) ^ 2) := by rw [mul_pow, neg_sq, Complex.I_sq]; ring
    have hb_ne : (-I * (τ : ℂ)) ^ b' ≠ 0 :=
      pow_ne_zero _ (mul_ne_zero (neg_ne_zero.mpr I_ne_zero) hτ)
    rw [ha_pow, hb_pow, hI2, show (η (τ : ℂ) ^ 2) ^ a' = η (τ : ℂ) ^ (2 * a') by ring,
      show (η ((τ : ℂ) / (N : ℂ)) ^ 2) ^ b' = η ((τ : ℂ) / (N : ℂ)) ^ (2 * b') by ring]
    field_simp [hτ, hNC, hne, hb_ne]
  have hES : ∀ τ : ℍ, (E ∣[(2 : ℤ)] ModularGroup.S) τ *
        exp (2 * π * I * (m : ℂ) * (τ : ℂ) / (N : ℂ) ^ 2) =
      (-((N : ℂ) ^ b')) * (F₀ τ * (𝕢 (N : ℝ) (τ : ℂ) ^ (-(r : ℤ)) *
        𝕢 (N : ℝ) (τ : ℂ) ^ m)) := fun τ ↦ by
    rw [hE_S]
    have hNN := eta_eq_exp_mul_eulerProd N N (by omega) τ
    have h1N := eta_eq_exp_mul_eulerProd 1 N (by omega) τ
    have hNC : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [div_self hNC, one_mul] at hNN; rw [Nat.cast_one, one_div, inv_mul_eq_div] at h1N
    rw [hNN, h1N, mul_pow, mul_pow, div_eq_mul_inv, mul_inv, ← inv_pow]
    have hpow : exp (2 * π * I * (N : ℂ) * (τ : ℂ) / (24 * (N : ℂ))) ^ (2 * a') *
        (exp (2 * π * I * 1 * (τ : ℂ) / (24 * (N : ℂ))) ^ (2 * b'))⁻¹ *
        exp (2 * π * I * (m : ℂ) * (τ : ℂ) / (N : ℂ) ^ 2) =
        𝕢 (N : ℝ) (τ : ℂ) ^ (-(r : ℤ)) * 𝕢 (N : ℝ) (τ : ℂ) ^ m := by
      rw [Function.Periodic.qParam, zpow_neg, zpow_natCast]
      simp only [Complex.ofReal_natCast, ← Complex.exp_nat_mul, ← Complex.exp_neg,
        ← Complex.exp_add]
      congr 1; dsimp only [a']; push_cast
      calc (2 * ((b' : ℂ) + 2)) * (2 * π * I * (N : ℂ) * (τ : ℂ) / (24 * (N : ℂ))) +
            -(2 * (b' : ℂ) * (2 * π * I * 1 * (τ : ℂ) / (24 * (N : ℂ)))) +
            2 * π * I * (m : ℂ) * (τ : ℂ) / (N : ℂ) ^ 2
          = ((2 * ((b' + 2 : ℕ) : ℂ) * (N : ℂ) - 2 * (b' : ℂ)) * (N : ℂ) + 24 * (m : ℂ)) *
              (2 * π * I * (τ : ℂ) / (24 * (N : ℂ) ^ 2)) := by push_cast; field_simp [hNC]; ring
        _ = 24 * (N : ℂ) * ((m : ℂ) - (r : ℂ)) *
              (2 * π * I * (τ : ℂ) / (24 * (N : ℂ) ^ 2)) := by rw [hbal]
        _ = _ := by field_simp [hNC]; ring
    dsimp only [F₀]; linear_combination (-((N : ℂ) ^ b') * F₀ τ) * hpow
  have hE_hol : MDiff E :=
    ((by simpa only [Nat.cast_one, one_mul] using mdifferentiable_eta_scale 1 one_pos :
        MDiff (fun τ : ℍ ↦ η (τ : ℂ))).pow (2 * a')).div
      ((mdifferentiable_eta_scale N (by omega)).pow (2 * b'))
      fun τ ↦ pow_ne_zero (2 * b') (eta_scale_ne_zero N (by omega) τ)
  have hE_1 : ∀ τ : ℍ, E ((1 : ℝ) +ᵥ τ) = E τ := fun τ ↦ by
    rw [hE_inf, hE_inf]
    simpa only [Nat.cast_one] using congrArg₂ (· * ·)
      (congrArg (· ^ (2 * a')) (eulerProd_vadd_nat (N := 1) (k := 1) le_rfl τ))
      (congrArg (fun x ↦ (x⁻¹) ^ (2 * b')) (eulerProd_vadd_nat (N := 1) (k := N) le_rfl τ))
  have hF0_per : ∀ τ : ℍ, F₀ ((N : ℝ) +ᵥ τ) = F₀ τ := fun τ ↦ by
    dsimp only [F₀]; simp only [qParam_vadd_nat (N := N) (by omega)]
  obtain ⟨hE_mer, hE_exp⟩ :=
    meromorphicAt_eulerProd_pow_mul (h := 1) one_pos 1 N (2 * a') (2 * b') le_rfl (by omega)
  rw [← funext hE_inf] at hE_mer hE_exp; rw [svSubPow_one_eq] at hE_exp
  have hPF0 : (svPhiSeries ^ (2 * a') * (svSubPow N svPartSeries) ^ (2 * b')).coeff 0 = 1 := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff]
    simp [map_mul, map_pow, ← PowerSeries.coeff_zero_eq_constantCoeff, svPhiSeries_coeff_zero,
      coeff_svSubPow, svPartSeries_coeff_zero]
  obtain ⟨hF0_mer, hF0_exp⟩ := meromorphicAt_eulerProd_pow_mul
    (h := N) (Nat.cast_pos.mpr (by omega)) N 1 (2 * a') (2 * b') (by omega) le_rfl
  rw [svSubPow_one_eq] at hF0_exp
  linear_combination weight_two_levelN_torsion_obstruction (m := m) (N := N) (r := r) hm hN hr
    hnonpolar φ hφ hE_hol hE_1 hE_mer hE_exp hPF0 hF0_per hF0_mer hF0_exp hES hres

private lemma e2Level_torsion_data {N t r : ℕ} (hN : 2 ≤ N) (ht : 1 ≤ t)
    (hr : N * r ≤ (N - 1) * (N * t))
    (hnonpolar : N * r = (N - 1) * (N * t) → ∀ n : ℕ, N ^ 2 * n ≠ N * t)
    (hr_eq : r + t = N * t) (φ : weakJacobiSubmodule (N * t)) (hφ : IsExtremalWeakJacobiForm φ)
    {E : ℍ → ℂ} {PE : ℤ⟦X⟧} (hE_eq : E = svFormE2Level N hN)
    (hE_mer : MeromorphicAt (cuspFunction 1 E) 0)
    (hE_exp : laurentQExpansion 1 E = intSeriesToLaurent PE)
    (hF0_mer : MeromorphicAt (cuspFunction (N : ℝ) (fun τ : ℍ ↦ E (divH N (by omega) τ))) 0)
    (hF0_exp : laurentQExpansion (N : ℝ) (fun τ : ℍ ↦ E (divH N (by omega) τ)) =
      intSeriesToLaurent PE) (hPE0 : PE.coeff 0 = 1)
    (hres : ∀ {f : ℍ → ℂ}, MDiff f → (∀ τ : ℍ, f ((1 : ℝ) +ᵥ τ) = f τ) →
      (∀ τ : ℍ, (f ∣[(2 : ℤ)] ModularGroup.S) ((N : ℝ) +ᵥ τ) =
        (f ∣[(2 : ℤ)] ModularGroup.S) τ) →
      MeromorphicAt (cuspFunction 1 f) 0 →
      MeromorphicAt (cuspFunction (N : ℝ) (f ∣[(2 : ℤ)] ModularGroup.S)) 0 →
      (laurentQExpansion 1 f).coeff 0 +
        (N : ℂ) * (laurentQExpansion (N : ℝ) (f ∣[(2 : ℤ)] ModularGroup.S)).coeff 0 = 0) :
    ((PE * svSeriesAN N).coeff r : ℂ) = 12 * ((N * t : ℕ) : ℂ) := by
  subst hE_eq; let m : ℕ := N * t
  have hm : 1 ≤ m := Nat.mul_pos (by omega) ht
  have hNC : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let F₀ : ℍ → ℂ := fun τ ↦ svFormE2Level N hN (divH N (by omega) τ)
  have hE_1 := svFormE2Level_vadd_one N hN
  have hF0_per : ∀ τ : ℍ, F₀ ((N : ℝ) +ᵥ τ) = F₀ τ := fun τ ↦ by
    dsimp only [F₀]
    rw [show divH N (by omega) ((N : ℝ) +ᵥ τ) = (1 : ℝ) +ᵥ divH N (by omega) τ by
      ext; simp [UpperHalfPlane.coe_vadd]; field_simp [hNC], hE_1]
  have hES : ∀ τ : ℍ, (svFormE2Level N hN ∣[(2 : ℤ)] ModularGroup.S) τ *
        exp (2 * π * I * (m : ℂ) * (τ : ℂ) / (N : ℂ) ^ 2) =
      (-((N : ℂ)⁻¹)) * (F₀ τ * (𝕢 (N : ℝ) (τ : ℂ) ^ (-(r : ℤ)) *
        𝕢 (N : ℝ) (τ : ℂ) ^ m)) := fun τ ↦ by
    rw [svFormE2Level_S_slash N hN τ]
    have hpow : exp (2 * π * I * (m : ℂ) * (τ : ℂ) / (N : ℂ) ^ 2) =
        𝕢 (N : ℝ) (τ : ℂ) ^ (-(r : ℤ)) * 𝕢 (N : ℝ) (τ : ℂ) ^ m := by
      rw [Function.Periodic.qParam, zpow_neg, zpow_natCast, ← Complex.exp_nat_mul,
        ← Complex.exp_nat_mul, ← Complex.exp_neg, ← Complex.exp_add]
      congr 1; have hrt : (r : ℂ) + (t : ℂ) = (N : ℂ) * (t : ℂ) := by exact_mod_cast hr_eq
      simp only [Complex.ofReal_natCast, m]; push_cast
      rw [show -((r : ℂ) * (2 * π * I * (τ : ℂ) / (N : ℂ))) +
          (N : ℂ) * (t : ℂ) * (2 * π * I * (τ : ℂ) / (N : ℂ)) =
          ((N : ℂ) * (t : ℂ) - (r : ℂ)) * (2 * π * I * (τ : ℂ) / (N : ℂ)) by ring,
        show (N : ℂ) * (t : ℂ) - (r : ℂ) = (t : ℂ) by rw [← hrt]; ring]
      field_simp [hNC]
    rw [hpow]; dsimp only [F₀]; ring
  have hobs := weight_two_levelN_torsion_obstruction (m := m) (N := N) (r := r) hm hN hr
    hnonpolar φ hφ (mdifferentiable_svFormE2Level N hN) hE_1 hE_mer hE_exp hPE0
    hF0_per hF0_mer hF0_exp hES hres
  rw [show 2 * π * I * (m : ℂ) / (N : ℂ) = ((t : ℤ) : ℂ) * (2 * π * I) by
        simp only [m]; push_cast; field_simp [hNC],
      show -2 * π * I * (m : ℂ) / (N : ℂ) = ((-(t : ℤ) : ℤ) : ℂ) * (2 * π * I) by
        simp only [m]; push_cast; field_simp [hNC],
      Complex.exp_int_mul_two_pi_mul_I, Complex.exp_int_mul_two_pi_mul_I] at hobs
  have hc : (N : ℂ) * (-((N : ℂ)⁻¹)) = -1 := by field_simp [hNC]
  linear_combination -hobs + ((PE * svSeriesAN N).coeff r : ℂ) * hc

/-- Level-$2$ odd-index modular obstruction ($m = 2k + 1$):
for every extremal weak Jacobi form of odd index $m = 2k + 1$,
$[s^k] P_{\mathrm{odd}}(s) = 3k + 1$. -/
theorem extremal_odd_obstruction {k : ℕ} (φ : weakJacobiSubmodule (2 * k + 1))
    (hφ : IsExtremalWeakJacobiForm φ) :
    svSeriesPodd.coeff k = 3 * (k : ℤ) + 1 := by
  let m : ℕ := 2 * k + 1
  have hobs := eta_quot2_torsion_data (N := 2) (b' := 2) (m := m) (r := k)
    (by decide) (by decide) (by decide) (by omega) (by omega) (fun h _ ↦ by omega)
    (by simp only [m]; push_cast; ring) φ hφ
    (fun h1 h2 h3 h4 h5 ↦ by
      simpa using weight_two_residue_sum_level2 h1 h2 (by simpa using h3) h4 (by simpa using h5))
  rw [← svSeriesA_def, ← svSeriesPodd_def] at hobs; simp only [Nat.cast_ofNat] at hobs
  rw [show 2 * π * I * (m : ℂ) / 2 = ((k : ℤ) : ℂ) * (2 * π * I) + π * I by
        simp only [m]; push_cast; ring,
      show -2 * π * I * (m : ℂ) / 2 = ((-(k : ℤ) - 1 : ℤ) : ℂ) * (2 * π * I) + π * I by
        simp only [m]; push_cast; ring,
      Complex.exp_add, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I,
      Complex.exp_int_mul_two_pi_mul_I, one_mul, Complex.exp_pi_mul_I] at hobs
  exact_mod_cast (show (svSeriesPodd.coeff k : ℂ) = ((3 * (k : ℤ) + 1 : ℤ) : ℂ) by
    simp only [m] at hobs; push_cast at hobs ⊢; linear_combination -(1 / 8 : ℂ) * hobs)

/-- Level-$2$ obstruction for $m = 2k$ with $k$ odd ($m \equiv 2 \pmod 4$):
for every extremal weak Jacobi form of index $m = 2k$ with $k$ odd,
$[s^k] P_1(s) = 24k$. -/
theorem extremal_even_mod2_obstruction {k : ℕ} (hk : Odd k) (φ : weakJacobiSubmodule (2 * k))
    (hφ : IsExtremalWeakJacobiForm φ) :
    svSeriesP1.coeff k = 24 * (k : ℤ) := by
  have hk1 : 1 ≤ k := by obtain ⟨t, rfl⟩ := hk; omega
  have hE2 := meromorphicAt_and_laurentQExpansion_svFormE2Level2
  have hobs := e2Level_torsion_data (N := 2) (t := k) (r := k) (by decide) hk1 (by omega)
    (fun _ n ↦ by obtain ⟨t, rfl⟩ := hk; omega) (by omega) φ hφ rfl
    hE2.1.1 hE2.1.2 (by simpa using hE2.2.1) (by simpa using hE2.2.2) (by simp [coeff_svE2Level2])
    (fun h1 h2 h3 h4 h5 ↦ by
      simpa using weight_two_residue_sum_level2 h1 h2 (by simpa using h3) h4 (by simpa using h5))
  rw [show (svE2Level2 * svSeriesAN 2).coeff k = svSeriesP1.coeff k by
    rw [show svSeriesP1 = -(svNegX (svE2Level2 * svSeriesAN 2)) by
        rw [svSeriesP1_def, svSeriesAneg_def, svSeriesA_def, svNegX_mul]; ring,
      map_neg, coeff_svNegX, Odd.neg_one_pow hk]; ring] at hobs
  exact_mod_cast (show (svSeriesP1.coeff k : ℂ) = ((24 * (k : ℤ) : ℤ) : ℂ) by
    push_cast at hobs ⊢; linear_combination hobs)

/-- Level-$3$ obstruction for $m = 3r$ with $3 \nmid r$:
for every extremal weak Jacobi form of index $m = 3r$ with $3 \nmid r$,
$[s^{2r}] P_3(s) = 36r$. -/
theorem extremal_level3_div_obstruction {r : ℕ} (hr : r % 3 ≠ 0) (φ : weakJacobiSubmodule (3 * r))
    (hφ : IsExtremalWeakJacobiForm φ) :
    svSeriesP3.coeff (2 * r) = 36 * (r : ℤ) := by
  have hr1 : 1 ≤ r := by omega
  have hE3 := meromorphicAt_and_laurentQExpansion_svFormE2Level3
  have hobs := e2Level_torsion_data (N := 3) (t := r) (r := 2 * r) (by decide) hr1 (by omega)
    (fun _ n ↦ by omega) (by omega) φ hφ rfl
    hE3.1.1 hE3.1.2 (by simpa using hE3.2.1) (by simpa using hE3.2.2)
    (by simp [coeff_svSeriesE2Level3])
    (fun h1 h2 h3 h4 h5 ↦ by
      simpa using weight_two_residue_sum_level3 h1 h2 (by simpa using h3) h4 (by simpa using h5))
  rw [← svSeriesP3_def] at hobs
  exact_mod_cast (show (svSeriesP3.coeff (2 * r) : ℂ) = ((36 * (r : ℤ) : ℤ) : ℂ) by
    push_cast at hobs ⊢; linear_combination hobs)

/-- Level-$3$ obstruction for $m = 3r + 1$:
for every extremal weak Jacobi form of index $m = 3r + 1$,
$9 [s^{2r}] P_{31}(s) = 36r + 9$. -/
theorem extremal_level3_mod1_obstruction {r : ℕ} (φ : weakJacobiSubmodule (3 * r + 1))
    (hφ : IsExtremalWeakJacobiForm φ) :
    9 * svSeriesP31.coeff (2 * r) = 36 * (r : ℤ) + 9 := by
  let m : ℕ := 3 * r + 1
  have hobs := eta_quot2_torsion_data (N := 3) (b' := 1) (m := m) (r := 2 * r)
    (by decide) le_rfl (by decide) (by omega) (by omega) (fun h _ ↦ by omega)
    (by simp only [m]; push_cast; ring) φ hφ
    (fun h1 h2 h3 h4 h5 ↦ by
      simpa using weight_two_residue_sum_level3 h1 h2 (by simpa using h3) h4 (by simpa using h5))
  rw [← svSeriesP31_def] at hobs; simp only [Nat.cast_ofNat] at hobs
  rw [add_assoc (12 * (m : ℂ) - 2), show exp (2 * π * I * (m : ℂ) / 3) +
      exp (-2 * π * I * (m : ℂ) / 3) = -1 by
    rw [show 2 * π * I * (m : ℂ) / 3 =
          ((r : ℤ) : ℂ) * (2 * π * I) + ((2 * π / 3 : ℝ) : ℂ) * I by simp only [m]; push_cast; ring,
        show -2 * π * I * (m : ℂ) / 3 =
          ((-(r : ℤ) : ℤ) : ℂ) * (2 * π * I) + ((-(2 * π / 3) : ℝ) : ℂ) * I by
          simp only [m]; push_cast; ring,
        Complex.exp_add, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I,
        Complex.exp_int_mul_two_pi_mul_I, one_mul, one_mul, Complex.exp_mul_I, Complex.exp_mul_I,
        ← Complex.ofReal_cos, ← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        Real.cos_neg, Real.sin_neg, show (2 * π / 3 : ℝ) = π - π / 3 by ring, Real.cos_pi_sub,
        Real.cos_pi_div_three]
    push_cast; ring] at hobs
  exact_mod_cast (show ((9 * svSeriesP31.coeff (2 * r) : ℤ) : ℂ) = ((36 * (r : ℤ) + 9 : ℤ) : ℂ) by
    simp only [m] at hobs; push_cast at hobs ⊢; linear_combination -hobs)

end FirstFourObstructions

/-! ### 5. Universal Level-2 Second-Moment Obstruction -/

section UniversalEvenObstruction

/-- Universal level-$2$ second-moment obstruction for all even indices $m = 2k \ge 2$:
$3 [s^k] D_{2,\mathrm{neg}}(s) - k [s^k] P_1(s) -
k [s^k](E_2(s^2) A_{\mathrm{neg}}(s)) = 24 k^2 (-1)^k$. -/
theorem extremal_even_obstruction {k : ℕ} (hk : 1 ≤ k) (φ : weakJacobiSubmodule (2 * k))
    (hφ : IsExtremalWeakJacobiForm φ) :
    3 * svSeriesD2neg.coeff k - (k : ℤ) * svSeriesP1.coeff k -
        (k : ℤ) * (svSubPow 2 svE2Series * svSeriesAneg).coeff k =
      24 * (k : ℤ) ^ 2 * (-1 : ℤ) ^ k := by
  let m : ℕ := 2 * k
  have hm : 1 ≤ m := by omega
  let h₂ : ℍ → ℂ := fun τ ↦ jacobiD2 φ ((1 / 2 : ℝ) : ℂ) τ -
    ((k : ℂ) / 3) * (EisensteinSeries.E2 τ + 2 * svFormE2Level2 τ) * φ.1 τ ((1 / 2 : ℝ) : ℂ)
  let ψ₂ : ℍ → ℂ := fun τ ↦ 𝕢 2 (τ : ℂ) ^ (-(k : ℤ)) * (𝕢 2 (τ : ℂ) ^ m *
    (2 * π * I) ^ (-2 : ℤ) * iteratedDeriv 2 (fun u : ℂ ↦
      exp (2 * π * I * (m : ℂ) * u) * φ.1 τ ((τ : ℂ) / 2 + u)) 0)
  let F_E : ℍ → ℂ := fun τ ↦ EisensteinSeries.E2 τ - svFormE2Level2 (divH 2 (by decide) τ)
  have hh₂_S_eq : (h₂ ∣[(2 : ℤ)] ModularGroup.S) = fun τ : ℍ ↦ ψ₂ τ - ((k : ℂ) / 3) *
      (F_E τ * (𝕢 2 (τ : ℂ) ^ (-(k : ℤ)) * (𝕢 2 (τ : ℂ) ^ m * φ.1 τ ((τ : ℂ) / 2)))) := by
    funext τ
    have hD_s := jacobiD2_S_slash_half φ τ
    have hE2_s := E2_S_slash_apply τ
    have hE22_s := svFormE2Level2_S_slash τ
    have hJ_s := jacobi_eval_div_S (N := 2) (by decide) φ τ
    simp only [Nat.cast_ofNat] at hJ_s
    rw [ModularForm.SL_slash_apply] at hD_s hE2_s hE22_s ⊢
    have hpow : exp (π * I * (m : ℂ) * (τ : ℂ) / 2) =
        𝕢 2 (τ : ℂ) ^ (-(k : ℤ)) * 𝕢 2 (τ : ℂ) ^ m := by
      rw [Function.Periodic.qParam, zpow_neg, zpow_natCast, ← Complex.exp_nat_mul,
        ← Complex.exp_nat_mul, ← Complex.exp_neg, ← Complex.exp_add]
      congr 1; simp only [m, Complex.ofReal_ofNat]; push_cast; ring
    have hpow2 : exp (2 * π * I * (m : ℂ) * (τ : ℂ) / (2 : ℂ) ^ 2) =
        exp (π * I * (m : ℂ) * (τ : ℂ) / 2) := by congr 1; ring
    dsimp only [h₂, ψ₂, F_E]
    rw [sub_mul, hD_s,
      show ((k : ℂ) / 3) * (EisensteinSeries.E2 (ModularGroup.S • τ) +
          2 * svFormE2Level2 (ModularGroup.S • τ)) *
          φ.1 (ModularGroup.S • τ) ((1 / 2 : ℝ) : ℂ) *
          UpperHalfPlane.denom ModularGroup.S τ ^ (-2 : ℤ) =
        ((k : ℂ) / 3) * ((EisensteinSeries.E2 (ModularGroup.S • τ) *
            UpperHalfPlane.denom ModularGroup.S τ ^ (-2 : ℤ)) +
          2 * (svFormE2Level2 (ModularGroup.S • τ) *
            UpperHalfPlane.denom ModularGroup.S τ ^ (-2 : ℤ))) *
          φ.1 (ModularGroup.S • τ) (1 / (2 : ℂ)) by push_cast; ring,
      hE2_s, hE22_s, hJ_s, hpow2, hpow]
    have hmC : (m : ℂ) = 2 * (k : ℂ) := by simp [m]
    rw [hmC]; ring
  have hh₂_hol : MDiff h₂ :=
    (mdifferentiable_jacobiD2_real φ (1 / 2)).sub
      ((mdifferentiable_const.mul (_root_.E2_mdifferentiable.add
        (mdifferentiable_const.mul (mdifferentiable_svFormE2Level 2 (by decide))))).mul
        (mdifferentiable_jacobi_const φ _))
  have hh₂_1 : ∀ τ : ℍ, h₂ ((1 : ℝ) +ᵥ τ) = h₂ τ := fun τ ↦ by
    dsimp only [h₂]
    have hD1 : jacobiD2 φ ((1 / 2 : ℝ) : ℂ) ((1 : ℝ) +ᵥ τ) = jacobiD2 φ ((1 / 2 : ℝ) : ℂ) τ := by
      simp only [jacobiD2_def]; congr 1
      exact congrArg (fun F : ℂ → ℂ ↦ iteratedDeriv 2 F ((1 / 2 : ℝ) : ℂ))
        (funext fun u ↦ jacobi_vadd_one φ τ u)
    rw [hD1, E2_vadd_one, svFormE2Level2_vadd_one, jacobi_vadd_one]
  have hh₂_S2 : ∀ τ : ℍ, (h₂ ∣[(2 : ℤ)] ModularGroup.S) ((2 : ℝ) +ᵥ τ) =
      (h₂ ∣[(2 : ℤ)] ModularGroup.S) τ := fun τ ↦ by
    rw [hh₂_S_eq]; dsimp only [ψ₂, F_E]
    have hq := qParam_vadd_nat (N := 2) (by decide) τ
    have hJ := jacobi_line_vadd_N (N := 2) (by decide) φ τ
    simp only [Nat.cast_ofNat] at hq hJ
    have hdiv : divH 2 (by decide) ((2 : ℝ) +ᵥ τ) = (1 : ℝ) +ᵥ divH 2 (by decide) τ := by
      ext; simp [UpperHalfPlane.coe_vadd]; ring
    have hE2_2 : EisensteinSeries.E2 ((2 : ℝ) +ᵥ τ) = EisensteinSeries.E2 τ := by
      rw [show (2 : ℝ) = (1 : ℝ) + (1 : ℝ) by norm_num, add_vadd, E2_vadd_one, E2_vadd_one]
    have hH2 : (fun u : ℂ ↦ exp (2 * π * I * (m : ℂ) * u) *
        φ.1 ((2 : ℝ) +ᵥ τ) ((((2 : ℝ) +ᵥ τ : ℍ) : ℂ) / 2 + u)) =
        fun u : ℂ ↦ exp (2 * π * I * (m : ℂ) * u) * φ.1 τ ((τ : ℂ) / 2 + u) := funext fun u ↦ by
      rw [UpperHalfPlane.coe_vadd,
        show (((2 : ℝ) : ℂ) + (τ : ℂ)) / 2 + u = ((τ : ℂ) / 2 + u) + 1 by push_cast; ring,
        show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, jacobi_vadd_nat, jacobi_elliptic_one]
    rw [hq, hJ, hdiv, svFormE2Level2_vadd_one, hE2_2, hH2]
  obtain ⟨hD_mer, hD_exp⟩ := meromorphicAt_and_laurentQExpansion_jacobiD2_real hm φ (1 / 2)
  obtain ⟨hE2_mer, hE2_exp⟩ := meromorphicAt_and_laurentQExpansion_E2
  have hE22_info := meromorphicAt_and_laurentQExpansion_svFormE2Level2
  have h2m : MeromorphicAt (cuspFunction 1 (fun τ : ℍ ↦ (2 : ℂ) * svFormE2Level2 τ)) 0 :=
    meromorphicAt_cuspFunction_mul (meromorphicAt_cuspFunction_const 2) hE22_info.1.1
  have hsumE_mer : MeromorphicAt (cuspFunction 1
      (fun τ : ℍ ↦ EisensteinSeries.E2 τ + 2 * svFormE2Level2 τ)) 0 :=
    meromorphicAt_cuspFunction_add hE2_mer h2m
  have hsumE_exp : laurentQExpansion 1
      (fun τ : ℍ ↦ EisensteinSeries.E2 τ + 2 * svFormE2Level2 τ) =
      intSeriesToLaurent (svE2Series + PowerSeries.C (2 : ℤ) * svE2Level2) := by
    have h2 : laurentQExpansion 1 (fun τ : ℍ ↦ (2 : ℂ) * svFormE2Level2 τ) =
        intSeriesToLaurent (PowerSeries.C (2 : ℤ) * svE2Level2) := by
      have hC2 : PowerSeries.C (2 : ℤ) * svE2Level2 = svE2Level2 + svE2Level2 := by
        rw [show (2 : ℤ) = 1 + 1 by rfl, map_add, map_one, add_mul, one_mul]
      change laurentQExpansion 1 ((2 : ℂ) • svFormE2Level2) = _
      rw [laurentQExpansion_smul hE22_info.1.1, hE22_info.1.2, hC2, intSeriesToLaurent_add,
        show (2 : ℂ) • intSeriesToLaurent svE2Level2 =
          intSeriesToLaurent svE2Level2 + intSeriesToLaurent svE2Level2 by
          simpa [one_smul, one_add_one_eq_two] using
            add_smul (1 : ℂ) (1 : ℂ) (intSeriesToLaurent svE2Level2)]
    change laurentQExpansion 1 (EisensteinSeries.E2 + fun τ : ℍ ↦ (2 : ℂ) * svFormE2Level2 τ) = _
    rw [laurentQExpansion_add hE2_mer h2m, hE2_exp, h2, intSeriesToLaurent_add]
  obtain ⟨hJ_mer, hJ_exp⟩ := meromorphicAt_and_laurentQExpansion_jacobi_const hm φ ((1 / 2 : ℝ) : ℂ)
  have hterm2_mer : MeromorphicAt (cuspFunction 1 (fun τ : ℍ ↦
      ((k : ℂ) / 3) * (EisensteinSeries.E2 τ + 2 * svFormE2Level2 τ) *
        φ.1 τ ((1 / 2 : ℝ) : ℂ))) 0 :=
    meromorphicAt_cuspFunction_mul
      (meromorphicAt_cuspFunction_mul (meromorphicAt_cuspFunction_const _) hsumE_mer) hJ_mer
  have hh₂_mer : MeromorphicAt (cuspFunction 1 h₂) 0 :=
    meromorphicAt_cuspFunction_sub hD_mer hterm2_mer
  have hexp_half : exp (2 * π * I * (m : ℂ) * ((1 / 2 : ℝ) : ℂ)) = 1 ∧
      exp (-2 * π * I * (m : ℂ) * ((1 / 2 : ℝ) : ℂ)) = 1 :=
    ⟨by rw [show 2 * π * I * (m : ℂ) * ((1 / 2 : ℝ) : ℂ) = ((k : ℤ) : ℂ) * (2 * π * I) by
          simp only [m]; push_cast; ring, Complex.exp_int_mul_two_pi_mul_I],
      by rw [show -2 * π * I * (m : ℂ) * ((1 / 2 : ℝ) : ℂ) = ((-(k : ℤ) : ℤ) : ℂ) * (2 * π * I) by
          simp only [m]; push_cast; ring, Complex.exp_int_mul_two_pi_mul_I]⟩
  have hh₂_c0 : (laurentQExpansion 1 h₂).coeff 0 = -16 * (k : ℂ) ^ 2 := by
    change (laurentQExpansion 1 (jacobiD2 φ ((1 / 2 : ℝ) : ℂ) - _)).coeff 0 = _
    rw [laurentQExpansion_sub hD_mer hterm2_mer, HahnSeries.coeff_sub]
    have hcD : (laurentQExpansion 1 (jacobiD2 φ ((1 / 2 : ℝ) : ℂ))).coeff 0 = 8 * (k : ℂ) ^ 2 := by
      rw [hD_exp, show (0 : ℤ) = ((0 : ℕ) : ℤ) by rfl, HahnSeries.ofPowerSeries_apply_coeff,
        PowerSeries.coeff_mk, extremal_f0_second_deriv_eval hm φ hφ ((1 / 2 : ℝ) : ℂ),
        hexp_half.1, hexp_half.2]; simp only [m]; push_cast; ring
    have hc2 : (laurentQExpansion 1 (fun τ : ℍ ↦
        ((k : ℂ) / 3) * (EisensteinSeries.E2 τ + 2 * svFormE2Level2 τ) *
          φ.1 τ ((1 / 2 : ℝ) : ℂ))).coeff 0 = 24 * (k : ℂ) ^ 2 := by
      have hre : (fun τ : ℍ ↦ ((k : ℂ) / 3) * (EisensteinSeries.E2 τ + 2 * svFormE2Level2 τ) *
          φ.1 τ ((1 / 2 : ℝ) : ℂ)) = ((k : ℂ) / 3) •
          ((fun τ : ℍ ↦ EisensteinSeries.E2 τ + 2 * svFormE2Level2 τ) *
            fun τ : ℍ ↦ φ.1 τ ((1 / 2 : ℝ) : ℂ)) := funext fun τ ↦ by simp [mul_assoc]
      rw [hre, laurentQExpansion_smul (meromorphicAt_cuspFunction_mul hsumE_mer hJ_mer),
        HahnSeries.coeff_smul, smul_eq_mul, laurentQExpansion_mul hsumE_mer hJ_mer,
        hsumE_exp, intSeriesToLaurent_def, hJ_exp, ← map_mul,
        show (0 : ℤ) = ((0 : ℕ) : ℤ) by rfl, HahnSeries.ofPowerSeries_apply_coeff,
        PowerSeries.coeff_zero_eq_constantCoeff, map_mul,
        ← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_map, map_add,
        PowerSeries.coeff_C_mul, coeff_svE2Series, coeff_svE2Level2, PowerSeries.coeff_mk,
        extremal_f0_eval hm φ hφ ((1 / 2 : ℝ) : ℂ), extremal_coeff_zero_zero hm φ hφ,
        hexp_half.1, hexp_half.2]; simp only [m]; norm_num; ring
    rw [hcD, hc2]; ring
  obtain ⟨hD2L_mer, hD2L_exp⟩ :=
    meromorphicAt_and_laurentQExpansion_of_hasSum_qParam two_pos (hasSum_jacobiD2_half_line hm φ)
  obtain ⟨hq_mer, hq_exp⟩ := meromorphicAt_and_laurentQExpansion_qParam_zpow_neg two_pos k
  have hψ₂_mer : MeromorphicAt (cuspFunction 2 ψ₂) 0 :=
    meromorphicAt_cuspFunction_mul hq_mer hD2L_mer
  have hψ₂_c0 : (laurentQExpansion 2 ψ₂).coeff 0 = (svSeriesD2.coeff k : ℂ) := by
    change (laurentQExpansion 2 ((fun τ : ℍ ↦ 𝕢 2 (τ : ℂ) ^ (-(k : ℤ))) * _)).coeff 0 = _
    rw [laurentQExpansion_mul hq_mer hD2L_mer, hq_exp, hD2L_exp,
      show (0 : ℤ) = ((k : ℕ) : ℤ) + -(k : ℤ) by ring, HahnSeries.coeff_single_mul_add, one_mul,
      HahnSeries.ofPowerSeries_apply_coeff, PowerSeries.coeff_mk, coeff_svSeriesD2]
    have hsub : Finset.range (k + 1) ⊆ Finset.range (k + m + 1) := Finset.range_mono (by omega)
    rw [← Finset.sum_subset hsub]
    · push_cast; refine Finset.sum_congr rfl fun n _ ↦ ?_
      by_cases hn0 : 2 ^ 2 * n = m
      · have hzeroC : (k : ℂ) - 2 * (n : ℂ) = 0 := by
          exact_mod_cast (show ((k : ℤ) - 2 * (n : ℤ)) = 0 by simp only [m] at hn0; omega)
        simp [hzeroC]
      · have hl := extremal_coeff_line hm (N := 2) (by decide) φ hφ (j := k) n
          (Or.inr ⟨by simp [m], hn0⟩)
        simp only [Nat.cast_ofNat] at hl; rw [hl]
    · intro n hn hnot; rw [Finset.mem_range] at hn hnot
      have hl := extremal_coeff_line hm (N := 2) (by decide) φ hφ (j := k) n
        (Or.inr ⟨by simp [m], by simp only [m]; omega⟩)
      simp only [Nat.cast_ofNat] at hl
      rw [hl, superVirasoroVacuumCoeff_eq_zero_of_lt_natAbs (by omega), Int.cast_zero, mul_zero]
  obtain ⟨hE2p2_mer, hE2p2_exp⟩ := meromorphicAt_and_laurentQExpansion_E2_period2
  have hFE_mer : MeromorphicAt (cuspFunction 2 F_E) 0 :=
    meromorphicAt_cuspFunction_sub hE2p2_mer hE22_info.2.1
  have hFE_exp : laurentQExpansion 2 F_E =
      intSeriesToLaurent (svSubPow 2 svE2Series - svE2Level2) := by
    change laurentQExpansion 2 (EisensteinSeries.E2 - _) = _
    rw [laurentQExpansion_sub hE2p2_mer hE22_info.2.1, hE2p2_exp, hE22_info.2.2,
      intSeriesToLaurent_sub]
  have hsumL := hasSum_jacobi_torsion_line hm (N := 2) (by decide) φ 0
  simp only [Complex.ofReal_zero, add_zero, mul_zero, Complex.exp_zero, mul_one,
    Nat.cast_ofNat] at hsumL
  obtain ⟨hL_mer, hL_exp⟩ := meromorphicAt_and_laurentQExpansion_of_hasSum_qParam two_pos hsumL
  have hqL_mer := meromorphicAt_cuspFunction_mul hq_mer hL_mer
  have hS2_mer : MeromorphicAt (cuspFunction 2 (fun τ : ℍ ↦
      F_E τ * (𝕢 2 (τ : ℂ) ^ (-(k : ℤ)) * (𝕢 2 (τ : ℂ) ^ m * φ.1 τ ((τ : ℂ) / 2))))) 0 :=
    meromorphicAt_cuspFunction_mul hFE_mer hqL_mer
  have hS2_c0 : (laurentQExpansion 2 (fun τ : ℍ ↦
      F_E τ * (𝕢 2 (τ : ℂ) ^ (-(k : ℤ)) * (𝕢 2 (τ : ℂ) ^ m * φ.1 τ ((τ : ℂ) / 2))))).coeff 0 =
      (((svSubPow 2 svE2Series - svE2Level2) * svSeriesA).coeff k : ℂ) := by
    let Q : PowerSeries ℂ := PowerSeries.mk fun j : ℕ ↦
      ∑ n ∈ Finset.range (j + m + 1), weakJacobiCoeffMap m φ n ((j : ℤ) - (m : ℤ) - 2 * (n : ℤ))
    have hQ_eq : ∀ j < k, Q.coeff j = (svSeriesA.coeff j : ℂ) := fun j hj ↦ by
      rw [PowerSeries.coeff_mk, svSeriesA_def, coeff_svSeriesAN (by decide) j]
      rw [← Finset.sum_subset (Finset.range_mono (by omega) :
          Finset.range (j + 1) ⊆ Finset.range (j + m + 1))]
      · push_cast; refine Finset.sum_congr rfl fun n _ ↦ ?_
        have hl := extremal_coeff_line hm (N := 2) (by decide) φ hφ (j := j) n
          (Or.inl (by simp only [m]; omega))
        simp only [Nat.cast_ofNat] at hl; exact hl
      · intro n hn hnot; rw [Finset.mem_range] at hn hnot
        have hl := extremal_coeff_line hm (N := 2) (by decide) φ hφ (j := j) n
          (Or.inl (by simp only [m]; omega))
        simp only [Nat.cast_ofNat] at hl
        rw [hl, superVirasoroVacuumCoeff_eq_zero_of_lt_natAbs (by omega), Int.cast_zero]
    change (laurentQExpansion 2 (F_E * ((fun τ : ℍ ↦ 𝕢 2 (τ : ℂ) ^ (-(k : ℤ))) * _))).coeff 0 = _
    rw [laurentQExpansion_mul hFE_mer hqL_mer, laurentQExpansion_mul hq_mer hL_mer,
      hFE_exp, intSeriesToLaurent_def, hq_exp, hL_exp, ← mul_assoc,
      mul_comm _ (HahnSeries.single (-(k : ℤ)) (1 : ℂ)), mul_assoc, ← map_mul,
      show (0 : ℤ) = ((k : ℕ) : ℤ) + -(k : ℤ) by ring,
      HahnSeries.coeff_single_mul_add, one_mul, HahnSeries.ofPowerSeries_apply_coeff,
      PowerSeries.coeff_mul, PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    push_cast; refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.mem_range] at hi
    by_cases hi0 : i = 0
    · subst hi0
      have hc0 : (svSubPow 2 svE2Series - svE2Level2).coeff 0 = 0 := by
        simp [map_sub, coeff_svSubPow, coeff_svE2Series, coeff_svE2Level2]
      rw [PowerSeries.coeff_map, eq_intCast, hc0]; simp
    · rw [PowerSeries.coeff_map, eq_intCast, hQ_eq (k - i) (by omega)]
  have hh₂_S_mer : MeromorphicAt (cuspFunction 2 (h₂ ∣[(2 : ℤ)] ModularGroup.S)) 0 := by
    rw [hh₂_S_eq]; exact meromorphicAt_cuspFunction_sub hψ₂_mer
      (meromorphicAt_cuspFunction_mul (meromorphicAt_cuspFunction_const _) hS2_mer)
  have hres := weight_two_residue_sum_level2 hh₂_hol hh₂_1 hh₂_S2 hh₂_mer hh₂_S_mer
  have hS_val : (laurentQExpansion 2 (h₂ ∣[(2 : ℤ)] ModularGroup.S)).coeff 0 =
      (svSeriesD2.coeff k : ℂ) -
        ((k : ℂ) / 3) * (((svSubPow 2 svE2Series - svE2Level2) * svSeriesA).coeff k : ℂ) := by
    rw [hh₂_S_eq]
    have hsm : MeromorphicAt (cuspFunction 2 (((k : ℂ) / 3) • fun τ : ℍ ↦
        F_E τ * (𝕢 2 (τ : ℂ) ^ (-(k : ℤ)) * (𝕢 2 (τ : ℂ) ^ m * φ.1 τ ((τ : ℂ) / 2))))) 0 :=
      meromorphicAt_cuspFunction_mul (meromorphicAt_cuspFunction_const _) hS2_mer
    change (laurentQExpansion 2 (ψ₂ - ((k : ℂ) / 3) • _)).coeff 0 = _
    rw [laurentQExpansion_sub hψ₂_mer hsm, HahnSeries.coeff_sub, hψ₂_c0,
      laurentQExpansion_smul hS2_mer, HahnSeries.coeff_smul, smul_eq_mul, hS2_c0]
  rw [hh₂_c0, hS_val] at hres
  have hZ_raw : 3 * svSeriesD2.coeff k -
      (k : ℤ) * ((svSubPow 2 svE2Series - svE2Level2) * svSeriesA).coeff k = 24 * (k : ℤ) ^ 2 := by
    exact_mod_cast (show ((3 * svSeriesD2.coeff k -
        (k : ℤ) * ((svSubPow 2 svE2Series - svE2Level2) * svSeriesA).coeff k : ℤ) : ℂ) =
      ((24 * (k : ℤ) ^ 2 : ℤ) : ℂ) by push_cast; linear_combination (3 / 2 : ℂ) * hres)
  have hneg_sub : svNegX ((svSubPow 2 svE2Series - svE2Level2) * svSeriesA) =
      svSubPow 2 svE2Series * svSeriesAneg + svSeriesP1 := by
    have hevE2 : svNegX (svSubPow 2 svE2Series) = svSubPow 2 svE2Series := by
      ext n; rw [coeff_svNegX, coeff_svSubPow]
      by_cases h2 : 2 ∣ n
      · obtain ⟨t, rfl⟩ := h2; simp [pow_mul]
      · simp [h2]
    rw [svNegX_mul, svNegX_sub, hevE2, ← svSeriesAneg_def, sub_mul, svSeriesP1_def]; ring
  have hneg_c := congrArg (PowerSeries.coeff k) hneg_sub
  rw [coeff_svNegX, map_add] at hneg_c; rw [svSeriesD2neg_def, coeff_svNegX]
  linear_combination (-1 : ℤ) ^ k * hZ_raw + (k : ℤ) * hneg_c

end UniversalEvenObstruction

/-! ### 6. Level-4 Obstruction Specialization -/

section Level4Mod1Obstruction

private lemma eta_add_int (n : ℤ) (τ : ℂ) :
    η (τ + (n : ℂ)) = exp (π * I * (n : ℂ) / 12) * η τ := by
  simp only [TauCeti.ModularForm.eta_eq_exp_mul_tprod]
  have hq : exp (2 * π * I * (τ + (n : ℂ))) = exp (2 * π * I * τ) := by
    rw [mul_add, Complex.exp_add, show 2 * π * I * (n : ℂ) = (n : ℂ) * (2 * π * I) by ring,
      Complex.exp_int_mul_two_pi_mul_I, mul_one]
  rw [hq, ← mul_assoc, ← Complex.exp_add]; congr 2; ring

private lemma eta_neg_one_div_pow4 {w : ℂ} (hw : 0 < w.im) :
    η (-1 / w) ^ 4 = (-I * w) ^ 2 * η w ^ 4 := by
  rw [show η (-1 / w) ^ 4 = (η (-1 / w) ^ 2) ^ 2 by ring,
    TauCeti.ModularForm.eta_neg_one_div_sq hw]; ring

private lemma eta_124_euler (τ : ℍ) :
    η (τ : ℂ) = exp (2 * π * I * 1 * (τ : ℂ) / (24 * 1)) *
        (∏' n : ℕ, (1 - 𝕢 1 (τ : ℂ) ^ (1 * (n + 1)))) ∧
    η (2 * (τ : ℂ)) = exp (2 * π * I * ((2 : ℕ) : ℂ) * (τ : ℂ) / (24 * 1)) *
        (∏' n : ℕ, (1 - 𝕢 1 (τ : ℂ) ^ (2 * (n + 1)))) ∧
    η (4 * (τ : ℂ)) = exp (2 * π * I * ((4 : ℕ) : ℂ) * (τ : ℂ) / (24 * 1)) *
        (∏' n : ℕ, (1 - 𝕢 1 (τ : ℂ) ^ (4 * (n + 1)))) := by
  have h1 := eta_eq_exp_mul_eulerProd 1 1 le_rfl τ
  rw [show ((1 : ℕ) : ℂ) / ((1 : ℕ) : ℂ) * (τ : ℂ) = (τ : ℂ) by push_cast; ring] at h1
  exact ⟨by simpa only [Nat.cast_one, div_one] using h1,
    by simpa [Nat.cast_one, div_one] using eta_eq_exp_mul_eulerProd 2 1 le_rfl τ,
    by simpa [Nat.cast_one, div_one] using eta_eq_exp_mul_eulerProd 4 1 le_rfl τ⟩

private lemma eta_add_half (τ : ℍ) :
    η ((τ : ℂ) + 1 / 2) * η (τ : ℂ) * η (4 * (τ : ℂ)) =
      exp (π * I / 24) * η (2 * (τ : ℂ)) ^ 3 := by
  have h1 := TauCeti.ModularForm.eta_add_one_div_two (show 0 < (2 * (τ : ℂ)).im by simp [τ.im_pos])
  have h2 := TauCeti.ModularForm.eta_div_two (show 0 < (2 * (τ : ℂ)).im by simp [τ.im_pos])
  have h3 := TauCeti.ModularForm.eta_div_two (show 0 < (4 * (τ : ℂ)).im by simp [τ.im_pos])
  rw [show (2 * (τ : ℂ) + 1) / 2 = (τ : ℂ) + 1 / 2 by ring] at h1
  rw [show 2 * (τ : ℂ) / 2 = (τ : ℂ) by ring] at h2
  rw [show 4 * (τ : ℂ) / 2 = 2 * (τ : ℂ) by ring] at h3
  have hprod := tprod_one_sub_pow_odd_mul_tprod_one_add_pow_odd (q := exp (π * I * (2 * (τ : ℂ))))
    (by rw [Complex.norm_exp]; apply Real.exp_lt_one_iff.mpr
        simp [Complex.mul_re]; nlinarith [τ.im_pos, Real.pi_pos])
  rw [show exp (π * I * (2 * (τ : ℂ))) ^ 2 = exp (π * I * (4 * (τ : ℂ))) by
    rw [sq, ← Complex.exp_add]; congr 1; ring] at hprod
  have he : exp (-(π * I * (2 * (τ : ℂ)) / 24)) * exp (-(π * I * (2 * (τ : ℂ)) / 24)) =
      exp (-(π * I * (4 * (τ : ℂ)) / 24)) := by rw [← Complex.exp_add]; congr 1; ring
  rw [show η (2 * (τ : ℂ)) ^ 3 = η (2 * (τ : ℂ)) ^ 2 * η (2 * (τ : ℂ)) by ring]
  nth_rw 2 [h3]; rw [h1, h2, ← hprod]
  linear_combination (exp (π * I / 24) * η (2 * (τ : ℂ)) ^ 2 * η (4 * (τ : ℂ)) *
    (∏' n : ℕ, (1 - exp (π * I * (2 * (τ : ℂ))) ^ (2 * n + 1))) *
    (∏' n : ℕ, (1 + exp (π * I * (2 * (τ : ℂ))) ^ (2 * n + 1)))) * he

/-- Level-$4$ obstruction for $m = 4r + 1$:
$8 [s^{3r}] P_{40}(s) + 2 (-1)^r [q^r] P_{4h}(q) = 48r + 10$. -/
theorem extremal_level4_mod1_obstruction {r : ℕ} (φ : weakJacobiSubmodule (4 * r + 1))
    (hφ : IsExtremalWeakJacobiForm φ) :
    8 * svSeriesP40.coeff (3 * r) + 2 * (-1 : ℤ) ^ r * svSeriesP4h.coeff r = 48 * (r : ℤ) + 10 := by
  let m : ℕ := 4 * r + 1
  have hm : 1 ≤ m := by omega
  let E : ℍ → ℂ := fun τ ↦ η (τ : ℂ) ^ 4 * η (2 * (τ : ℂ)) ^ 2 / η (4 * (τ : ℂ)) ^ 2
  let f : ℍ → ℂ := fun τ ↦ E τ * φ.1 τ ((1 / 4 : ℝ) : ℂ)
  have hE_inf : ∀ τ : ℍ, E τ =
      ((∏' n : ℕ, (1 - 𝕢 1 (τ : ℂ) ^ (1 * (n + 1)))) ^ 4 *
        (∏' n : ℕ, (1 - 𝕢 1 (τ : ℂ) ^ (2 * (n + 1)))) ^ 2) *
        ((∏' n : ℕ, (1 - 𝕢 1 (τ : ℂ) ^ (4 * (n + 1))))⁻¹) ^ 2 := fun τ ↦ by
    obtain ⟨h1, h2, h4⟩ := eta_124_euler τ
    dsimp only [E]; rw [h1, h2, h4, mul_pow, mul_pow, mul_pow, div_eq_mul_inv, mul_inv, ← inv_pow]
    have hexp : exp (2 * π * I * 1 * (τ : ℂ) / (24 * 1)) ^ 4 *
        exp (2 * π * I * ((2 : ℕ) : ℂ) * (τ : ℂ) / (24 * 1)) ^ 2 *
        (exp (2 * π * I * ((4 : ℕ) : ℂ) * (τ : ℂ) / (24 * 1)) ^ 2)⁻¹ = 1 := by
      simp only [← Complex.exp_nat_mul, ← Complex.exp_neg, ← Complex.exp_add]
      convert Complex.exp_zero using 2; push_cast; ring
    linear_combination ((∏' n : ℕ, (1 - 𝕢 1 (τ : ℂ) ^ (1 * (n + 1)))) ^ 4 *
      (∏' n : ℕ, (1 - 𝕢 1 (τ : ℂ) ^ (2 * (n + 1)))) ^ 2 *
      ((∏' n : ℕ, (1 - 𝕢 1 (τ : ℂ) ^ (4 * (n + 1))))⁻¹) ^ 2) * hexp
  have hE_S : ∀ τ : ℍ, (E ∣[(2 : ℤ)] ModularGroup.S) τ =
      -2 * (η (τ : ℂ) ^ 4 * η ((τ : ℂ) / 2) ^ 2 / η ((τ : ℂ) / 4) ^ 2) := fun τ ↦ by
    rw [ModularForm.SL_slash_apply, denom_S, zpow_neg, zpow_ofNat]; dsimp only [E]
    have h2 := eta_neg_one_div_mul_sq 2 (by decide) τ
    have h4 := eta_neg_one_div_mul_sq 4 (by decide) τ
    simp only [Nat.cast_ofNat] at h2 h4
    have hτ : (τ : ℂ) ≠ 0 := UpperHalfPlane.ne_zero τ
    have hne : η ((τ : ℂ) / 4) ≠ 0 :=
      _root_.ModularForm.eta_ne_zero (show 0 < ((τ : ℂ) / 4).im by simp [τ.im_pos])
    rw [S_smul_eq_neg_one_div, eta_neg_one_div_pow4 τ.im_pos, h2, h4]
    field_simp [hτ, Complex.I_ne_zero, hne]; simp only [Complex.I_sq]; ring
  let F₀ : ℍ → ℂ := fun τ ↦
    ((∏' n : ℕ, (1 - 𝕢 4 (τ : ℂ) ^ (4 * (n + 1)))) ^ 4 *
      (∏' n : ℕ, (1 - 𝕢 4 (τ : ℂ) ^ (2 * (n + 1)))) ^ 2) *
      ((∏' n : ℕ, (1 - 𝕢 4 (τ : ℂ) ^ (1 * (n + 1))))⁻¹) ^ 2
  have hES : ∀ τ : ℍ, (E ∣[(2 : ℤ)] ModularGroup.S) τ *
        exp (2 * π * I * (m : ℂ) * (τ : ℂ) / (4 : ℂ) ^ 2) =
      (-2 : ℂ) * (F₀ τ * (𝕢 4 (τ : ℂ) ^ (-((3 * r : ℕ) : ℤ)) * 𝕢 4 (τ : ℂ) ^ m)) := fun τ ↦ by
    rw [hE_S]
    have h1 := eta_eq_exp_mul_eulerProd 4 4 (by decide) τ
    have h2 := eta_eq_exp_mul_eulerProd 2 4 (by decide) τ
    have h4 := eta_eq_exp_mul_eulerProd 1 4 (by decide) τ
    simp only [Nat.cast_ofNat] at h1 h2 h4
    rw [show (4 : ℂ) / 4 * (τ : ℂ) = (τ : ℂ) by norm_num] at h1
    rw [show (2 : ℂ) / 4 * (τ : ℂ) = (τ : ℂ) / 2 by ring] at h2
    rw [show ((1 : ℕ) : ℂ) / 4 * (τ : ℂ) = (τ : ℂ) / 4 by push_cast; ring] at h4
    rw [h1, h2, h4, mul_pow, mul_pow, mul_pow, div_eq_mul_inv, mul_inv, ← inv_pow]
    have hexp : exp (2 * π * I * 4 * (τ : ℂ) / (24 * 4)) ^ 4 *
        exp (2 * π * I * 2 * (τ : ℂ) / (24 * 4)) ^ 2 *
        (exp (2 * π * I * ((1 : ℕ) : ℂ) * (τ : ℂ) / (24 * 4)) ^ 2)⁻¹ *
        exp (2 * π * I * (m : ℂ) * (τ : ℂ) / (4 : ℂ) ^ 2) =
        𝕢 4 (τ : ℂ) ^ (-((3 * r : ℕ) : ℤ)) * 𝕢 4 (τ : ℂ) ^ m := by
      rw [Function.Periodic.qParam, zpow_neg, zpow_natCast]
      simp only [Complex.ofReal_ofNat, ← Complex.exp_nat_mul, ← Complex.exp_neg, ← Complex.exp_add]
      congr 1; simp only [m]; push_cast; ring
    dsimp only [F₀]; linear_combination (-2 * F₀ τ) * hexp
  have hE_M : ∀ τ : ℍ, (E ∣[(2 : ℤ)] cuspMatHalf) τ =
      2 * exp (-3 * π * I / 4) *
        (η (τ : ℂ) ^ 6 * η (4 * (τ : ℂ)) ^ 2 / η (2 * (τ : ℂ)) ^ 4) := fun τ ↦ by
    have hτ : (τ : ℂ) ≠ 0 := UpperHalfPlane.ne_zero τ
    have h2t1_im : 0 < (2 * (τ : ℂ) + 1).im := by simp [τ.im_pos]
    have h2t1 : 2 * (τ : ℂ) + 1 ≠ 0 := fun h ↦ by
      have := congrArg Complex.im h; simp at this; linarith [τ.im_pos]
    have hhalf_im : 0 < ((τ : ℂ) + 1 / 2).im := by simp [τ.im_pos]
    have hhalf_ne : (τ : ℂ) + 1 / 2 ≠ 0 := fun h ↦ h2t1 (by linear_combination 2 * h)
    have hMden : UpperHalfPlane.denom cuspMatHalf τ = 2 * (τ : ℂ) + 1 := by
      rw [ModularGroup.denom_apply, coe_cuspMatHalf]; simp
    have hMval : ((cuspMatHalf • τ : ℍ) : ℂ) = (τ : ℂ) / (2 * (τ : ℂ) + 1) := by
      simp [UpperHalfPlane.specialLinearGroup_apply, coe_cuspMatHalf]
    have hM4 : η ((cuspMatHalf • τ : ℍ) : ℂ) ^ 4 =
        exp (-2 * π * I / 3) * (2 * (τ : ℂ) + 1) ^ 2 * η (τ : ℂ) ^ 4 := by
      set w : ℂ := ((ModularGroup.S • τ : ℍ) : ℂ) + ((-2 : ℤ) : ℂ)
      have hw_im : 0 < w.im := by simpa [w] using (ModularGroup.S • τ).im_pos
      have hw_eq : w = -(2 * (τ : ℂ) + 1) / (τ : ℂ) := by
        dsimp only [w]; rw [S_smul_eq_neg_one_div]; push_cast; field_simp [hτ]; ring
      have hMw : ((cuspMatHalf • τ : ℍ) : ℂ) = -1 / w := by rw [hMval, hw_eq]; field_simp [hτ, h2t1]
      rw [hMw, eta_neg_one_div_pow4 hw_im, eta_add_int (-2), mul_pow, mul_pow,
        S_smul_eq_neg_one_div, eta_neg_one_div_pow4 τ.im_pos, hw_eq,
        show exp (π * I * ((-2 : ℤ) : ℂ) / 12) ^ 4 = exp (-2 * π * I / 3) by
          rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring]
      simp only [mul_pow, show (-I : ℂ) ^ 2 = -1 by rw [neg_sq, Complex.I_sq]]; field_simp [hτ]
    have h2M2 : η (2 * ((cuspMatHalf • τ : ℍ) : ℂ)) ^ 2 =
        exp (π * I / 3) * (-I * (2 * (τ : ℂ) + 1)) * η (2 * (τ : ℂ)) ^ 2 := by
      rw [show 2 * ((cuspMatHalf • τ : ℍ) : ℂ) = (-1 / (2 * (τ : ℂ) + 1)) + ((1 : ℤ) : ℂ) by
          rw [hMval]; push_cast; field_simp [h2t1]; ring,
        eta_add_int 1, mul_pow, TauCeti.ModularForm.eta_neg_one_div_sq h2t1_im,
        show 2 * (τ : ℂ) + 1 = 2 * (τ : ℂ) + ((1 : ℤ) : ℂ) by push_cast; ring, eta_add_int 1,
        mul_pow]
      have hexp : exp (π * I * ((1 : ℤ) : ℂ) / 12) ^ 2 * exp (π * I * ((1 : ℤ) : ℂ) / 12) ^ 2 =
          exp (π * I / 3) := by
        simp only [← Complex.exp_nat_mul, ← Complex.exp_add]; congr 1; push_cast; ring
      linear_combination (-I * (2 * (τ : ℂ) + 1) * η (2 * (τ : ℂ)) ^ 2) * hexp
    have h4M2 : η (4 * ((cuspMatHalf • τ : ℍ) : ℂ)) ^ 2 =
        exp (π * I / 3) * (-I * ((τ : ℂ) + 1 / 2)) * η ((τ : ℂ) + 1 / 2) ^ 2 := by
      rw [show 4 * ((cuspMatHalf • τ : ℍ) : ℂ) = (-1 / ((τ : ℂ) + 1 / 2)) + ((2 : ℤ) : ℂ) by
          rw [hMval]; push_cast
          rw [← mul_div_assoc, div_add' _ _ _ hhalf_ne, div_eq_div_iff h2t1 hhalf_ne]; ring,
        eta_add_int 2, mul_pow, TauCeti.ModularForm.eta_neg_one_div_sq hhalf_im,
        show exp (π * I * ((2 : ℤ) : ℂ) / 12) ^ 2 = exp (π * I / 3) by
          rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring]; ring
    have hne_1 : η (τ : ℂ) ≠ 0 := _root_.ModularForm.eta_ne_zero τ.im_pos
    have hne_2 : η (2 * (τ : ℂ)) ≠ 0 :=
      _root_.ModularForm.eta_ne_zero (show 0 < (2 * (τ : ℂ)).im by simp [τ.im_pos])
    have hne_4 : η (4 * (τ : ℂ)) ≠ 0 :=
      _root_.ModularForm.eta_ne_zero (show 0 < (4 * (τ : ℂ)).im by simp [τ.im_pos])
    have hhalf_sq : η ((τ : ℂ) + 1 / 2) ^ 2 =
        exp (π * I / 12) * η (2 * (τ : ℂ)) ^ 6 / (η (τ : ℂ) ^ 2 * η (4 * (τ : ℂ)) ^ 2) := by
      rw [eq_div_iff (mul_ne_zero (pow_ne_zero 2 hne_1) (pow_ne_zero 2 hne_4)),
        show exp (π * I / 12) = exp (π * I / 24) ^ 2 by
          rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring]
      linear_combination congrArg (· ^ 2) (eta_add_half τ)
    rw [ModularForm.SL_slash_apply, hMden, zpow_neg, zpow_ofNat]; dsimp only [E]
    rw [hM4, h2M2, h4M2, hhalf_sq, show exp (-3 * π * I / 4) =
        exp (-2 * π * I / 3) * exp (π * I / 3) / (exp (π * I / 3) * exp (π * I / 12)) by
          symm; rw [div_eq_mul_inv, mul_inv, ← Complex.exp_neg, ← Complex.exp_neg]
          simp only [← Complex.exp_add]; congr 1; ring]
    field_simp [h2t1, hhalf_ne, Complex.I_ne_zero, hne_1, hne_2, hne_4, Complex.exp_ne_zero]
  let Fh : ℍ → ℂ := fun τ ↦
    ((∏' n : ℕ, (1 - 𝕢 1 (τ : ℂ) ^ (1 * (n + 1)))) ^ 6 *
      (∏' n : ℕ, (1 - 𝕢 1 (τ : ℂ) ^ (4 * (n + 1)))) ^ 2) *
      ((∏' n : ℕ, (1 - 𝕢 1 (τ : ℂ) ^ (2 * (n + 1))))⁻¹) ^ 4
  let Gh : ℍ → ℂ := fun τ ↦ I * (𝕢 2 (τ : ℂ) ^ m * φ.1 τ ((τ : ℂ) / 2 + ((1 / 4 : ℝ) : ℂ)))
  have hf_M_eq : (f ∣[(2 : ℤ)] cuspMatHalf) = fun τ : ℍ ↦
      (-2 * (-1 : ℂ) ^ r) * (Fh τ * (𝕢 1 (τ : ℂ) ^ (-(r : ℤ)) * Gh τ)) := by
    funext τ
    have hφ_form := (isWeakJacobiFormZero_iff m φ.1).mp (mem_weakJacobiSubmodule_iff.mp φ.2)
    have h2t1 : 2 * (τ : ℂ) + 1 ≠ 0 := fun h ↦ by
      have := congrArg Complex.im h; simp at this; linarith [τ.im_pos]
    have hJ : φ.1 (cuspMatHalf • τ) ((1 / 4 : ℝ) : ℂ) =
        exp (π * I * (m : ℂ) * (2 * (τ : ℂ) + 1) / 4) *
          φ.1 τ ((τ : ℂ) / 2 + ((1 / 4 : ℝ) : ℂ)) := by
      have hM := hφ_form.2.2.1 cuspMatHalf τ ((τ : ℂ) / 2 + ((1 / 4 : ℝ) : ℂ))
      have h10 : ((cuspMatHalf : Matrix (Fin 2) (Fin 2) ℤ) 1 0) = 2 := by rw [coe_cuspMatHalf]; rfl
      have h11 : ((cuspMatHalf : Matrix (Fin 2) (Fin 2) ℤ) 1 1) = 1 := by rw [coe_cuspMatHalf]; rfl
      simp only [h10, h11, Int.cast_ofNat, Int.cast_one] at hM
      rw [show ((τ : ℂ) / 2 + ((1 / 4 : ℝ) : ℂ)) / (2 * (τ : ℂ) + 1) = ((1 / 4 : ℝ) : ℂ) by
        rw [div_eq_iff h2t1]; push_cast; ring] at hM
      rw [hM]; congr 2; rw [div_eq_div_iff h2t1 (by norm_num : (4 : ℂ) ≠ 0)]; push_cast; ring
    obtain ⟨h1, h2, h4⟩ := eta_124_euler τ
    rw [show (f ∣[(2 : ℤ)] cuspMatHalf) τ =
        (E ∣[(2 : ℤ)] cuspMatHalf) τ * φ.1 (cuspMatHalf • τ) ((1 / 4 : ℝ) : ℂ) by
          simp only [ModularForm.SL_slash_apply, f]; ring,
      hE_M, hJ, div_eq_mul_inv (η (τ : ℂ) ^ 6 * η (4 * (τ : ℂ)) ^ 2), h1, h2, h4,
      mul_pow, mul_pow, mul_pow, mul_inv, ← inv_pow]
    have hexp_tot : 2 * exp (-3 * π * I / 4) *
        (exp (2 * π * I * 1 * (τ : ℂ) / (24 * 1)) ^ 6 *
          exp (2 * π * I * ((4 : ℕ) : ℂ) * (τ : ℂ) / (24 * 1)) ^ 2 *
          (exp (2 * π * I * ((2 : ℕ) : ℂ) * (τ : ℂ) / (24 * 1)) ^ 4)⁻¹) *
        exp (π * I * (m : ℂ) * (2 * (τ : ℂ) + 1) / 4) =
        (-2 * (-1 : ℂ) ^ r) * (𝕢 1 (τ : ℂ) ^ (-(r : ℤ)) * (I * 𝕢 2 (τ : ℂ) ^ m)) := by
      have hphase : exp (-3 * π * I / 4) * exp (π * I * (m : ℂ) / 4) = -((-1 : ℂ) ^ r) * I := by
        rw [← Complex.exp_add, show -3 * π * I / 4 + π * I * (m : ℂ) / 4 =
            ((r : ℤ) : ℂ) * (π * I) + -(π / 2 * I) by simp only [m]; push_cast; ring,
          Complex.exp_add, Complex.exp_int_mul, Complex.exp_pi_mul_I, zpow_natCast,
          Complex.exp_neg, Complex.exp_pi_div_two_mul_I, inv_I]; ring
      have htau : exp (2 * π * I * 1 * (τ : ℂ) / (24 * 1)) ^ 6 *
          exp (2 * π * I * ((4 : ℕ) : ℂ) * (τ : ℂ) / (24 * 1)) ^ 2 *
          (exp (2 * π * I * ((2 : ℕ) : ℂ) * (τ : ℂ) / (24 * 1)) ^ 4)⁻¹ *
          exp (π * I * (m : ℂ) * (τ : ℂ) / 2) =
          𝕢 1 (τ : ℂ) ^ (-(r : ℤ)) * 𝕢 2 (τ : ℂ) ^ m := by
        rw [Function.Periodic.qParam, Function.Periodic.qParam, zpow_neg, zpow_natCast]
        simp only [Complex.ofReal_one, Complex.ofReal_ofNat, div_one, ← Complex.exp_nat_mul,
          ← Complex.exp_neg, ← Complex.exp_add]; congr 1; simp only [m]; push_cast; ring
      rw [show π * I * (m : ℂ) * (2 * (τ : ℂ) + 1) / 4 =
        π * I * (m : ℂ) * (τ : ℂ) / 2 + π * I * (m : ℂ) / 4 by ring, Complex.exp_add]
      linear_combination (2 * (exp (2 * π * I * 1 * (τ : ℂ) / (24 * 1)) ^ 6 *
        exp (2 * π * I * ((4 : ℕ) : ℂ) * (τ : ℂ) / (24 * 1)) ^ 2 *
        (exp (2 * π * I * ((2 : ℕ) : ℂ) * (τ : ℂ) / (24 * 1)) ^ 4)⁻¹ *
        exp (π * I * (m : ℂ) * (τ : ℂ) / 2))) * hphase + (-2 * (-1 : ℂ) ^ r * I) * htau
    dsimp only [Fh, Gh]
    linear_combination (Fh τ * φ.1 τ ((τ : ℂ) / 2 + ((1 / 4 : ℝ) : ℂ))) * hexp_tot
  have hE_hol : MDiff E :=
    (((by simpa only [Nat.cast_one, one_mul] using mdifferentiable_eta_scale 1 one_pos :
        MDiff (fun τ : ℍ ↦ η (τ : ℂ))).pow 4).mul
      ((mdifferentiable_eta_scale 2 (by decide)).pow 2)).div
        ((mdifferentiable_eta_scale 4 (by decide)).pow 2)
        fun τ ↦ pow_ne_zero 2 (eta_scale_ne_zero 4 (by decide) τ)
  have hE_1 : ∀ τ : ℍ, E ((1 : ℝ) +ᵥ τ) = E τ := fun τ ↦ by
    rw [hE_inf, hE_inf, show (1 : ℝ) = ((1 : ℕ) : ℝ) by norm_num,
      eulerProd_vadd_nat (N := 1) (k := 1) le_rfl,
      eulerProd_vadd_nat (N := 1) (k := 2) le_rfl, eulerProd_vadd_nat (N := 1) (k := 4) le_rfl]
  have hF0_per : ∀ τ : ℍ, F₀ ((4 : ℝ) +ᵥ τ) = F₀ τ := fun τ ↦ by
    dsimp only [F₀]
    simp only [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, qParam_vadd_nat (N := 4) (by decide)]
  obtain ⟨hE_mer, hE_exp⟩ :=
    meromorphicAt_eulerProd_triple (h := 1) one_pos 1 2 4 4 2 2 le_rfl (by decide) (by decide)
  rw [← funext hE_inf] at hE_mer hE_exp; rw [svSubPow_one_eq] at hE_exp
  have hE_c0 : (svPhiSeries ^ 4 * (svSubPow 2 svPhiSeries) ^ 2 *
      (svSubPow 4 svPartSeries) ^ 2).coeff 0 = 1 := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff]
    simp [map_mul, map_pow, ← PowerSeries.coeff_zero_eq_constantCoeff, svPhiSeries_coeff_zero,
      coeff_svSubPow, svPartSeries_coeff_zero]
  obtain ⟨hF0_mer, hF0_exp⟩ :=
    meromorphicAt_eulerProd_triple (h := 4) (by norm_num) 4 2 1 4 2 2 (by decide) (by decide) le_rfl
  rw [svSubPow_one_eq] at hF0_exp
  have hGh_1 : ∀ τ : ℍ, Gh ((1 : ℝ) +ᵥ τ) = Gh τ := fun τ ↦ by
    have hφ_form := (isWeakJacobiFormZero_iff m φ.1).mp (mem_weakJacobiSubmodule_iff.mp φ.2)
    have hodd : (-1 : ℂ) ^ m = -1 := by simp only [m, pow_add, pow_mul]; norm_num
    have hq2 : 𝕢 2 (((1 : ℝ) +ᵥ τ : ℍ) : ℂ) ^ m = -(𝕢 2 (τ : ℂ) ^ m) := by
      rw [Function.Periodic.qParam, Function.Periodic.qParam, UpperHalfPlane.coe_vadd]
      simp only [Complex.ofReal_one, Complex.ofReal_ofNat, ← Complex.exp_nat_mul]
      rw [show (m : ℂ) * (2 * π * I * (1 + (τ : ℂ)) / 2) =
          (m : ℂ) * (2 * π * I * (τ : ℂ) / 2) + ((m : ℤ) : ℂ) * (π * I) by push_cast; ring,
        Complex.exp_add, Complex.exp_int_mul, Complex.exp_pi_mul_I, zpow_natCast, hodd]; ring
    have hell := hφ_form.2.2.2.1 1 1 τ (-((τ : ℂ) / 2 + ((1 / 4 : ℝ) : ℂ)))
    simp only [Int.cast_one, one_mul, mul_one, one_pow] at hell
    rw [show -((τ : ℂ) / 2 + ((1 / 4 : ℝ) : ℂ)) + (τ : ℂ) + 1 =
        (τ : ℂ) / 2 + ((3 / 4 : ℝ) : ℂ) by push_cast; ring,
      show exp (-2 * π * I * (m : ℂ) * ((τ : ℂ) + 2 * -((τ : ℂ) / 2 + ((1 / 4 : ℝ) : ℂ)))) =
          -1 by
        rw [show -2 * π * I * (m : ℂ) * ((τ : ℂ) + 2 * -((τ : ℂ) / 2 + ((1 / 4 : ℝ) : ℂ))) =
            ((m : ℤ) : ℂ) * (π * I) by push_cast; ring,
          Complex.exp_int_mul, Complex.exp_pi_mul_I, zpow_natCast, hodd], jacobi_neg_z] at hell
    dsimp only [Gh]
    rw [hq2, UpperHalfPlane.coe_vadd, jacobi_vadd_one,
      show (((1 : ℝ) : ℂ) + (τ : ℂ)) / 2 + ((1 / 4 : ℝ) : ℂ) =
        (τ : ℂ) / 2 + ((3 / 4 : ℝ) : ℂ) by push_cast; ring, hell]; ring
  have hGh_hasSum : ∀ᶠ τ : ℍ in atImInfty,
      HasSum (fun j : ℕ ↦
        (I * ∑ n ∈ Finset.range (2 * j + m + 1),
          weakJacobiCoeffMap m φ n ((2 * j : ℤ) - (m : ℤ) - 2 * (n : ℤ)) *
            exp (2 * π * I * ((2 * j : ℤ) - (m : ℤ) - 2 * (n : ℤ)) * ((1 / 4 : ℝ) : ℂ))) *
          𝕢 1 (τ : ℂ) ^ j) (Gh τ) := by
    have hsum2 := hasSum_jacobi_torsion_line hm (N := 2) (by decide) φ (1 / 4)
    simp only [Nat.cast_ofNat] at hsum2
    rw [Filter.Eventually, UpperHalfPlane.atImInfty_mem] at hsum2 ⊢
    obtain ⟨Y, hY⟩ := hsum2; refine ⟨Y, fun τ hτY ↦ ?_⟩
    have havg := (((hY τ hτY).mul_left I).add
      ((hY ((1 : ℝ) +ᵥ τ) (by simpa [UpperHalfPlane.coe_vadd] using hτY)).mul_left I)).mul_left
      ((1 / 2 : ℂ))
    rw [show (1 / 2 : ℂ) * (Gh τ + Gh ((1 : ℝ) +ᵥ τ)) = Gh τ by rw [hGh_1]; ring] at havg
    have hq2_1 : 𝕢 2 (((1 : ℝ) +ᵥ τ : ℍ) : ℂ) = -𝕢 2 (τ : ℂ) := by
      rw [Function.Periodic.qParam, Function.Periodic.qParam, UpperHalfPlane.coe_vadd]
      simp only [Complex.ofReal_one, Complex.ofReal_ofNat]
      rw [show 2 * π * I * (1 + (τ : ℂ)) / 2 = 2 * π * I * (τ : ℂ) / 2 + π * I by ring,
        Complex.exp_add, Complex.exp_pi_mul_I]; ring
    have havg' : HasSum (fun J : ℕ ↦
        ((1 + (-1 : ℂ) ^ J) / 2) * (I * ∑ n ∈ Finset.range (J + m + 1),
          weakJacobiCoeffMap m φ n ((J : ℤ) - (m : ℤ) - 2 * (n : ℤ)) *
            exp (2 * π * I * ((J : ℤ) - (m : ℤ) - 2 * (n : ℤ)) * ((1 / 4 : ℝ) : ℂ))) *
          𝕢 2 (τ : ℂ) ^ J) (Gh τ) := by
      refine havg.congr_fun fun J ↦ ?_; rw [hq2_1, neg_eq_neg_one_mul, mul_pow]; push_cast; ring
    have heven := (Function.Injective.hasSum_iff (g := fun j : ℕ ↦ 2 * j)
      (fun _ _ h ↦ by dsimp only at h; omega) (fun J hJ ↦ ?_)).mpr havg'
    · refine heven.congr_fun fun j ↦ ?_
      have hq12 : 𝕢 2 (τ : ℂ) ^ (2 * j) = 𝕢 1 (τ : ℂ) ^ j := by
        rw [Function.Periodic.qParam, Function.Periodic.qParam]
        simp only [Complex.ofReal_ofNat, Complex.ofReal_one, div_one, ← Complex.exp_nat_mul]
        congr 1; push_cast; ring
      have hev : (1 + (-1 : ℂ) ^ (2 * j)) / 2 = 1 := by rw [pow_mul]; norm_num
      simp only [Function.comp_apply, Nat.cast_mul, Nat.cast_ofNat, hev, one_mul, hq12]
    · have hodd : Odd J := by
        rcases Nat.even_or_odd J with ⟨t, _⟩ | ho
        · exfalso; exact hJ ⟨t, by dsimp only; omega⟩
        · exact ho
      rw [hodd.neg_one_pow]; simp
  obtain ⟨hGh_mer, hGh_exp⟩ :=
    meromorphicAt_and_laurentQExpansion_of_hasSum_qParam one_pos hGh_hasSum
  obtain ⟨hqr_mer, hqr_exp⟩ := meromorphicAt_and_laurentQExpansion_qParam_zpow_neg one_pos r
  obtain ⟨hFh_mer, hFh_exp⟩ :=
    meromorphicAt_eulerProd_triple (h := 1) one_pos 1 4 2 6 2 4 le_rfl (by decide) (by decide)
  rw [svSubPow_one_eq] at hFh_exp
  have hM_mer_inner : MeromorphicAt (cuspFunction 1 (fun τ : ℍ ↦
      Fh τ * (𝕢 1 (τ : ℂ) ^ (-(r : ℤ)) * Gh τ))) 0 :=
    meromorphicAt_cuspFunction_mul hFh_mer (meromorphicAt_cuspFunction_mul hqr_mer hGh_mer)
  have hfM_mer : MeromorphicAt (cuspFunction 1 (f ∣[(2 : ℤ)] cuspMatHalf)) 0 := by
    rw [hf_M_eq]
    exact meromorphicAt_cuspFunction_mul (meromorphicAt_cuspFunction_const _) hM_mer_inner
  have hM_val : (laurentQExpansion 1 (f ∣[(2 : ℤ)] cuspMatHalf)).coeff 0 =
      (-2 * (-1 : ℂ) ^ r) * (svSeriesP4h.coeff r : ℂ) := by
    rw [hf_M_eq]; change (laurentQExpansion 1 ((-2 * (-1 : ℂ) ^ r) • _)).coeff 0 = _
    rw [laurentQExpansion_smul hM_mer_inner, HahnSeries.coeff_smul, smul_eq_mul]; congr 1
    change (laurentQExpansion 1 (Fh * ((fun τ : ℍ ↦ 𝕢 1 (τ : ℂ) ^ (-(r : ℤ))) * Gh))).coeff 0 = _
    rw [laurentQExpansion_mul hFh_mer (meromorphicAt_cuspFunction_mul hqr_mer hGh_mer),
      laurentQExpansion_mul hqr_mer hGh_mer, hFh_exp, intSeriesToLaurent_def, hqr_exp,
      hGh_exp, ← mul_assoc, mul_comm _ (HahnSeries.single (-(r : ℤ)) (1 : ℂ)), mul_assoc,
      ← map_mul, show (0 : ℤ) = ((r : ℕ) : ℤ) + -(r : ℤ) by ring,
      HahnSeries.coeff_single_mul_add, one_mul, HahnSeries.ofPowerSeries_apply_coeff,
      svSeriesP4h_def, PowerSeries.coeff_mul, PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    push_cast; refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.mem_range] at hi; rw [PowerSeries.coeff_map, eq_intCast]; congr 1
    set j : ℕ := r - i; rw [PowerSeries.coeff_mk, coeff_svSeriesAh, Finset.mul_sum]
    rw [← Finset.sum_subset (Finset.range_mono (by omega) :
        Finset.range (2 * j + 1) ⊆ Finset.range (2 * j + m + 1))]
    · push_cast; refine Finset.sum_congr rfl fun n _ ↦ ?_
      have hl := extremal_coeff_line hm (N := 2) (by decide) φ hφ (j := 2 * j) n
        (Or.inl (by simp only [m]; omega))
      simp only [Nat.cast_ofNat, Nat.cast_mul] at hl
      have hphase : I * exp (2 * π * I * (2 * (j : ℂ) - (m : ℂ) - 2 * (n : ℂ)) * (1 / 4 : ℂ)) =
          (-1 : ℂ) ^ (j + n) := by
        rw [show 2 * π * I * (2 * (j : ℂ) - (m : ℂ) - 2 * (n : ℂ)) * (1 / 4 : ℂ) =
            (((j + n : ℕ) : ℤ) : ℂ) * (π * I) +
              (((-(n + r : ℤ) : ℤ) : ℂ)) * (2 * π * I) + (-(π / 2 * I)) by
          simp only [m]; push_cast; ring, Complex.exp_add, Complex.exp_add, Complex.exp_int_mul,
          Complex.exp_pi_mul_I, Complex.exp_int_mul_two_pi_mul_I, Complex.exp_neg,
          Complex.exp_pi_div_two_mul_I, inv_I, zpow_natCast]
        have hI2 : (I : ℂ) ^ 2 = -1 := Complex.I_sq
        linear_combination -((-1 : ℂ) ^ (j + n)) * hI2
      rw [show ((2 * j : ℤ) - (m : ℤ) - 2 * (n : ℤ)) =
          (2 * (j : ℤ) - (m : ℤ) - 2 * (n : ℤ)) by ring,
        hl, show (2 * (j : ℤ) - 2 * (n : ℤ)) = 2 * ((j : ℤ) - (n : ℤ)) by ring]
      linear_combination (superVirasoroVacuumCoeff 0 n (2 * ((j : ℤ) - (n : ℤ))) : ℂ) * hphase
    · intro n hn hnot; rw [Finset.mem_range] at hn hnot
      have hl := extremal_coeff_line hm (N := 2) (by decide) φ hφ (j := 2 * j) n
        (Or.inl (by simp only [m]; omega))
      simp only [Nat.cast_ofNat, Nat.cast_mul] at hl
      rw [show ((2 * j : ℤ) - (m : ℤ) - 2 * (n : ℤ)) =
          (2 * (j : ℤ) - (m : ℤ) - 2 * (n : ℤ)) by ring,
        hl, superVirasoroVacuumCoeff_eq_zero_of_lt_natAbs (by omega), Int.cast_zero,
        zero_mul, mul_zero]
  have hres := weight_two_level4_torsion_obstruction (m := m) (r := 3 * r) hm
    (by simp only [m]; omega) (fun h ↦ by simp only [m] at h; omega) φ hφ hE_hol hE_1
    hE_mer hE_exp hE_c0 hF0_per hF0_mer hF0_exp hES hfM_mer
  rw [← svSeriesP40_def, hM_val,
    show π * I * (m : ℂ) / 2 = ((r : ℤ) : ℂ) * (2 * π * I) + π / 2 * I by
      simp only [m]; push_cast; ring,
    show -π * I * (m : ℂ) / 2 = ((-(r : ℤ) : ℤ) : ℂ) * (2 * π * I) + -(π / 2 * I) by
      simp only [m]; push_cast; ring,
    Complex.exp_add, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I,
    Complex.exp_int_mul_two_pi_mul_I, one_mul, one_mul, Complex.exp_neg,
    Complex.exp_pi_div_two_mul_I, inv_I] at hres
  exact_mod_cast (show ((8 * svSeriesP40.coeff (3 * r) +
      2 * (-1 : ℤ) ^ r * svSeriesP4h.coeff r : ℤ) : ℂ) = ((48 * (r : ℤ) + 10 : ℤ) : ℂ) by
    simp only [m] at hres; push_cast at hres ⊢; linear_combination -hres)

end Level4Mod1Obstruction
end PaperLib.JacobiForm
