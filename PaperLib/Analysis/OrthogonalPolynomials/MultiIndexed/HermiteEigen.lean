module

public import PaperLib.Analysis.ODE.CrumDarboux
public import PaperLib.Analysis.OrthogonalPolynomials.MultiIndexed.Hermite
public import Mathlib.MeasureTheory.Function.L2Space

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.LinearAlgebra.Vandermonde
import TauCeti.LinearAlgebra.Matrix.Polynomial
import TauCeti.Probability.Distributions.Gaussian.PolynomialMemLp

/-!
# Exceptional Hermite Eigenfunctions, Wronskian Degrees, and `L²(ℝ)` Orthogonality

Establishes exact polynomial degrees and positive leading coefficients for the denominator and
seed-indexed exceptional Hermite polynomials `H_λ^ℝ` and `P_{λ, m}^{seed, ℝ}`, defines the
associated `L²(ℝ)` eigenfunctions `Polynomial.exceptionalHermiteEigen`, proves their smoothness,
Schrödinger eigenvalue equation via Darboux–Crum gauge reduction, square-integrability, pairwise
orthogonality, and positive `L²` norm off the seed degrees.

## Main declarations

* `Polynomial.natDegree_exceptionalHermiteDenomPolyR`,
  `Polynomial.leadingCoeff_exceptionalHermiteDenomPolyR_pos`,
  `Polynomial.natDegree_exceptionalHermitePolyBySeedR`,
  `Polynomial.leadingCoeff_exceptionalHermitePolyBySeedR_pos`: exact polynomial degrees and
  strictly positive leading coefficients for `H_λ^ℝ` and `P_{λ, m}^{seed, ℝ}`.
* `Polynomial.exceptionalHermiteEigen`, `Polynomial.exceptionalHermiteEigen_def`,
  `Polynomial.exceptionalHermiteEigen_eq_zero_of_mem_range`,
  `Polynomial.contDiff_exceptionalHermiteEigen`,
  `Polynomial.schrodingerOp_exceptionalHermiteEigen`: exceptional Hermite eigenfunctions, `C^∞`
  regularity away from denominator roots, and the Darboux-transformed Schrödinger eigenvalue ODE.
* `Polynomial.memLp_two_exceptionalHermiteEigen`,
  `Polynomial.integral_exceptionalHermiteEigen_mul`,
  `Polynomial.normSq_exceptionalHermiteEigen_pos`: `L²(ℝ)` membership, pairwise orthogonality, and
  positivity of the squared `L²(ℝ)` norm off the seed degrees.
-/

public section

open PaperLib.Polynomial

noncomputable section

open Finset Filter MeasureTheory Set
open scoped ContDiff Matrix Nat Topology

namespace Polynomial

/-! ### 1. Wronskian Degree, Nonvanishing, and Leading-Coefficient Positivity -/

section WronskianDegreeAndSign

private lemma wronskian_physicistsHermiteR_props {s : ℕ} {d : Fin s → ℕ}
    (hd : Function.Injective d) :
    let W := (derivative' : Derivation ℝ ℝ[X] ℝ[X]).wronskian
      (fun i ↦ physicistsHermiteR (d i))
    W ≠ 0 ∧
      W.natDegree + ∑ k : Fin s, (k : ℕ) = ∑ l : Fin s, d l ∧
      W.leadingCoeff =
        (∏ l : Fin s, (2 : ℝ) ^ d l) * (Matrix.vandermonde (fun l ↦ (d l : ℝ))).det := by
  dsimp only
  let g : Fin s → ℝ[X] := fun i ↦ physicistsHermiteR (d i)
  let W := (derivative' : Derivation ℝ ℝ[X] ℝ[X]).wronskian g
  have hcoeff (k : ℕ) (p : ℝ[X]) (n : ℕ) :
      (X ^ k * derivative^[k] p).coeff n = (n.descFactorial k : ℝ) * p.coeff n := by
    rw [coeff_X_pow_mul']
    split_ifs with h
    · rw [coeff_iterate_derivative, Nat.sub_add_cancel h, nsmul_eq_mul]
    · rw [Nat.descFactorial_eq_zero_iff_lt.mpr (by omega), Nat.cast_zero, zero_mul]
  let A : Matrix (Fin s) (Fin s) ℝ[X] := Matrix.of fun k l ↦ X ^ (k : ℕ) * derivative^[k] (g l)
  have hdeg (k l : Fin s) : (A k l).natDegree ≤ d l :=
    natDegree_le_iff_coeff_eq_zero.mpr fun n hn ↦ by
      have hn' : (g l).natDegree < n := by rwa [natDegree_physicistsHermiteR]
      simp [A, hcoeff, coeff_eq_zero_of_natDegree_lt hn']
  have hA_deg : A.det.natDegree ≤ ∑ l : Fin s, d l := by
    rw [Matrix.det_apply]
    refine (natDegree_sum_le _ _).trans (Finset.sup_le fun σ _ ↦ ?_)
    dsimp only [Function.comp_apply]
    rw [Units.smul_def, zsmul_eq_mul, ← C_eq_intCast]
    refine (natDegree_C_mul_le _ _).trans ?_
    exact (natDegree_prod_le _ _).trans (Finset.sum_le_sum fun i _ ↦ hdeg (σ i) i)
  have htop_coeff : A.det.coeff (∑ l : Fin s, d l) =
      (∏ l : Fin s, (2 : ℝ) ^ d l) * (Matrix.vandermonde (fun l ↦ (d l : ℝ))).det := by
    rw [Matrix.coeff_det_sum_eq_of_natDegree_le A d hdeg]
    have hvan : (Matrix.of fun k l : Fin s ↦
          (descPochhammer ℝ (k : ℕ)).eval (d l : ℝ)).det =
        (Matrix.vandermonde (fun l ↦ (d l : ℝ))).det := by
      rw [Matrix.det_eval_matrixOfPolynomials_eq_det_vandermonde
        (fun l ↦ (d l : ℝ)) (fun j ↦ descPochhammer ℝ (j : ℕ))
        (fun j ↦ descPochhammer_natDegree ℝ (j : ℕ)) (fun j ↦ monic_descPochhammer ℝ (j : ℕ)),
        ← Matrix.det_transpose]
      congr 1
    rw [← hvan, ← Matrix.det_mul_row]
    congr 1
    ext k l
    have hgl : (g l).coeff (d l) = (2 : ℝ) ^ d l := by
      have hlc : (g l).leadingCoeff = (2 : ℝ) ^ d l := by
        simp [g]
      rw [leadingCoeff, natDegree_physicistsHermiteR] at hlc
      exact hlc
    simp only [A, Matrix.of_apply, hcoeff, descPochhammer_eval_eq_descFactorial, hgl]
    ring
  have hvan_ne : (Matrix.vandermonde (fun l ↦ (d l : ℝ))).det ≠ 0 :=
    Matrix.det_vandermonde_ne_zero_iff.mpr (Nat.cast_injective.comp hd)
  have hcoeff_ne : A.det.coeff (∑ l : Fin s, d l) ≠ 0 := by
    rw [htop_coeff]
    exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun _ _ ↦ pow_ne_zero _ two_ne_zero) hvan_ne
  have hAdet_ne : A.det ≠ 0 := fun h0 ↦ hcoeff_ne (by simp [h0])
  have hAdet_deg : A.det.natDegree = ∑ l : Fin s, d l :=
    le_antisymm hA_deg (le_natDegree_of_ne_zero hcoeff_ne)
  have hAdet_lc : A.det.leadingCoeff =
      (∏ l : Fin s, (2 : ℝ) ^ d l) * (Matrix.vandermonde (fun l ↦ (d l : ℝ))).det := by
    rw [leadingCoeff, hAdet_deg, htop_coeff]
  have hprodX : (∏ k : Fin s, (X : ℝ[X]) ^ (k : ℕ)) = X ^ ∑ k : Fin s, (k : ℕ) := by
    simp [Finset.prod_pow_eq_pow_sum]
  have hA_eq : A.det = X ^ (∑ k : Fin s, (k : ℕ)) * W := by
    dsimp only [W]
    rw [← hprodX, Derivation.wronskian_def, ← Matrix.det_mul_column]
    simp [A, coe_derivative']
  have hW_ne : W ≠ 0 := fun h0 ↦ hAdet_ne (by rw [hA_eq, h0, mul_zero])
  refine ⟨hW_ne, ?_, ?_⟩
  · rw [← hAdet_deg, hA_eq, natDegree_mul (pow_ne_zero _ X_ne_zero) hW_ne,
      natDegree_X_pow, add_comm]
  · rw [← hAdet_lc, hA_eq, leadingCoeff_mul, leadingCoeff_X_pow, one_mul]

private lemma wronskian_physicistsHermiteR_leadingCoeff_pos {s : ℕ} {d : Fin s → ℕ}
    (hd : StrictMono d) :
    0 < ((derivative' : Derivation ℝ ℝ[X] ℝ[X]).wronskian
      (fun i ↦ physicistsHermiteR (d i))).leadingCoeff := by
  rw [(wronskian_physicistsHermiteR_props hd.injective).2.2, Matrix.det_vandermonde]
  refine mul_pos (Finset.prod_pos fun _ _ ↦ by positivity)
    (Finset.prod_pos fun i _ ↦ Finset.prod_pos fun j hj ↦ ?_)
  exact sub_pos.mpr (Nat.cast_lt.mpr (hd (Finset.mem_Ioi.mp hj)))

private lemma wronskian_int_map_real' {m : ℕ} (g : Fin m → ℤ[X]) :
    ((derivative' : Derivation ℤ ℤ[X] ℤ[X]).wronskian g).map (Int.castRingHom ℝ) =
      (derivative' : Derivation ℝ ℝ[X] ℝ[X]).wronskian
        (fun j ↦ (g j).map (Int.castRingHom ℝ)) := by
  rw [Derivation.wronskian_def, Derivation.wronskian_def, ← coe_mapRingHom, RingHom.map_det]
  congr 1; ext i j
  simp [Matrix.map, coe_mapRingHom, coe_derivative', iterate_derivative_map]

private lemma sum_partitionSeedDeg (lam : List ℕ) :
    ∑ l : Fin lam.length, partitionSeedDeg lam l =
      lam.sum + ∑ k : Fin lam.length, (k : ℕ) := by
  simp_rw [partitionSeedDeg_def, Finset.sum_add_distrib]
  congr 1
  have hof : List.ofFn (fun l : Fin lam.length ↦ lam.reverse[l.val]'(by simp)) = lam.reverse :=
    List.ext_getElem (by simp) fun i hi _ ↦ by simp
  have hs : (List.ofFn fun l : Fin lam.length ↦ lam.reverse[l.val]'(by simp)).sum =
      ∑ l : Fin lam.length, lam.reverse[l.val]'(by simp) := List.sum_ofFn
  rw [← hs, hof, List.sum_reverse]

/-- Exact natural degree `(exceptionalHermiteDenomPolyR lam).natDegree = lam.sum` for any
decreasing partition `lam`. -/
theorem natDegree_exceptionalHermiteDenomPolyR {lam : List ℕ}
    (hlam : IsDecreasingPartition lam) :
    (exceptionalHermiteDenomPolyR lam).natDegree = lam.sum := by
  have hp := (wronskian_physicistsHermiteR_props (injective_partitionSeedDeg hlam)).2.1
  rw [exceptionalHermiteDenomPolyR_def, exceptionalHermiteDenomPoly_def, wronskian_int_map_real']
  have hfun : (fun j : Fin lam.length ↦ (physicistsHermiteTuple lam j).map (Int.castRingHom ℝ)) =
      fun j ↦ physicistsHermiteR (partitionSeedDeg lam j) :=
    _root_.funext fun j ↦ by simp [physicistsHermiteTuple_apply, physicistsHermiteR_def]
  rw [hfun]
  have hp' : ((derivative' : Derivation ℝ ℝ[X] ℝ[X]).wronskian
      (fun i ↦ physicistsHermiteR (partitionSeedDeg lam i))).natDegree +
        ∑ k : Fin lam.length, (k : ℕ) =
      lam.sum + ∑ k : Fin lam.length, (k : ℕ) := by
    rw [hp, sum_partitionSeedDeg]
  omega

/-- Strict positivity of the leading coefficient of `exceptionalHermiteDenomPolyR lam` for every
decreasing partition `lam`. -/
theorem leadingCoeff_exceptionalHermiteDenomPolyR_pos {lam : List ℕ}
    (hlam : IsDecreasingPartition lam) :
    0 < (exceptionalHermiteDenomPolyR lam).leadingCoeff := by
  rw [exceptionalHermiteDenomPolyR_def, exceptionalHermiteDenomPoly_def, wronskian_int_map_real']
  have hfun : (fun j : Fin lam.length ↦ (physicistsHermiteTuple lam j).map (Int.castRingHom ℝ)) =
      fun j ↦ physicistsHermiteR (partitionSeedDeg lam j) :=
    _root_.funext fun j ↦ by simp [physicistsHermiteTuple_apply, physicistsHermiteR_def]
  rw [hfun]
  exact wronskian_physicistsHermiteR_leadingCoeff_pos (strictMono_partitionSeedDeg hlam)

/-- Exact degree `(exceptionalHermitePolyBySeedR lam m).natDegree = lam.sum + m - lam.length`
for any decreasing partition `lam` and non-seed degree `m`. -/
theorem natDegree_exceptionalHermitePolyBySeedR {lam : List ℕ}
    (hlam : IsDecreasingPartition lam) {m : ℕ} (hm : m ∉ Set.range (partitionSeedDeg lam)) :
    (exceptionalHermitePolyBySeedR lam m).natDegree = lam.sum + m - lam.length := by
  let d : Fin (lam.length + 1) → ℕ := Fin.snoc (partitionSeedDeg lam) m
  have hd : Function.Injective d := by
    intro a b hab
    refine Fin.lastCases (fun b hab ↦ ?_) (fun i b hab ↦ ?_) a b hab
    · refine Fin.lastCases (fun _ ↦ rfl) (fun j hab ↦ ?_) b hab
      exact absurd ⟨j, by simpa [d] using hab.symm⟩ hm
    · refine Fin.lastCases (fun hab ↦ ?_) (fun j hab ↦ ?_) b hab
      · exact absurd ⟨i, by simpa [d] using hab⟩ hm
      · exact congrArg Fin.castSucc
          (injective_partitionSeedDeg hlam (by simpa [d] using hab))
  have hp := (wronskian_physicistsHermiteR_props hd).2.1
  rw [exceptionalHermitePolyBySeedR_def, exceptionalHermitePolyBySeed_def, wronskian_int_map_real']
  have hfun : (fun j : Fin (lam.length + 1) ↦
        (Fin.snoc (α := fun _ ↦ ℤ[X]) (physicistsHermiteTuple lam) (physicistsHermite m) j).map
          (Int.castRingHom ℝ)) =
      fun j ↦ physicistsHermiteR (d j) := _root_.funext fun j ↦
    Fin.lastCases (by simp [d, physicistsHermiteR_def])
      (fun i ↦ by simp [d, physicistsHermiteR_def]) j
  rw [hfun]
  have hsum1 : ∑ l : Fin (lam.length + 1), d l =
      lam.sum + ∑ k : Fin lam.length, (k : ℕ) + m := by
    rw [Fin.sum_univ_castSucc]
    simp [d, sum_partitionSeedDeg]
  have hsum2 : ∑ k : Fin (lam.length + 1), (k : ℕ) =
      (∑ k : Fin lam.length, (k : ℕ)) + lam.length := by
    rw [Fin.sum_univ_castSucc]; simp
  have hle : lam.length ≤ lam.sum := length_le_sum_of_isDecreasingPartition hlam
  rw [hsum1, hsum2] at hp
  omega

/-- Strict positivity of the leading coefficient of `exceptionalHermitePolyBySeedR lam m` when
`m` lies strictly above all seed degrees of `lam`. -/
theorem leadingCoeff_exceptionalHermitePolyBySeedR_pos {lam : List ℕ}
    (hlam : IsDecreasingPartition lam) {m : ℕ}
    (hm : ∀ j : Fin lam.length, partitionSeedDeg lam j < m) :
    0 < (exceptionalHermitePolyBySeedR lam m).leadingCoeff := by
  let d : Fin (lam.length + 1) → ℕ := Fin.snoc (partitionSeedDeg lam) m
  have hd : StrictMono d := by
    refine Fin.strictMono_iff_lt_succ.mpr fun j ↦ ?_
    by_cases hlast : j.succ = Fin.last lam.length
    · rw [hlast]
      simp only [d, Fin.snoc_castSucc, Fin.snoc_last]
      exact hm j
    · obtain ⟨k, hk⟩ := Fin.exists_castSucc_eq.mpr hlast
      rw [← hk]
      simp only [d, Fin.snoc_castSucc]
      have hjk : j < k := by
        rw [Fin.lt_def]
        have hval := congrArg Fin.val hk
        simp only [Fin.val_castSucc, Fin.val_succ] at hval
        omega
      exact strictMono_partitionSeedDeg hlam hjk
  rw [exceptionalHermitePolyBySeedR_def, exceptionalHermitePolyBySeed_def, wronskian_int_map_real']
  have hfun : (fun j : Fin (lam.length + 1) ↦
        (Fin.snoc (α := fun _ ↦ ℤ[X]) (physicistsHermiteTuple lam) (physicistsHermite m) j).map
          (Int.castRingHom ℝ)) =
      fun j ↦ physicistsHermiteR (d j) := _root_.funext fun j ↦
    Fin.lastCases (by simp [d, physicistsHermiteR_def])
      (fun i ↦ by simp [d, physicistsHermiteR_def]) j
  rw [hfun]
  exact wronskian_physicistsHermiteR_leadingCoeff_pos hd

end WronskianDegreeAndSign

/-! ### 2. Exceptional Hermite Eigenfunctions, Schrödinger Equation, and Orthogonality -/

section Eigenfunctions

/-- The seed-indexed exceptional Hermite eigenfunction
`φ_{λ, m}(x) = exp(-x^2 / 2) * P_{λ, m}^{seed, ℝ}(x) / H_λ^ℝ(x)`. -/
def exceptionalHermiteEigen (lam : List ℕ) (m : ℕ) (x : ℝ) : ℝ :=
  Real.exp (-x ^ 2 / 2) * (exceptionalHermitePolyBySeedR lam m).eval x /
    (exceptionalHermiteDenomPolyR lam).eval x

/-- Definitional expansion of `Polynomial.exceptionalHermiteEigen`. -/
theorem exceptionalHermiteEigen_def (lam : List ℕ) (m : ℕ) (x : ℝ) :
    exceptionalHermiteEigen lam m x =
      Real.exp (-x ^ 2 / 2) * (exceptionalHermitePolyBySeedR lam m).eval x /
        (exceptionalHermiteDenomPolyR lam).eval x := (rfl)

/-- Vanishing of `exceptionalHermiteEigen lam m` when `m` is a seed degree of `lam`. -/
theorem exceptionalHermiteEigen_eq_zero_of_mem_range (lam : List ℕ) {m : ℕ}
    (hm : m ∈ Set.range (partitionSeedDeg lam)) (x : ℝ) :
    exceptionalHermiteEigen lam m x = 0 := by
  simp [exceptionalHermiteEigen_def, exceptionalHermitePolyBySeedR_eq_zero_of_mem_range lam hm]

private lemma contDiff_exp_neg_half_sq' : ContDiff ℝ ⊤ (fun t : ℝ ↦ Real.exp (-t ^ 2 / 2)) :=
  Real.contDiff_exp.comp (((contDiff_id.pow 2).neg).div_const 2)

private lemma contDiff_poly_eval' (p : ℝ[X]) : ContDiff ℝ ⊤ (fun t : ℝ ↦ p.eval t) := by
  rw [show (fun t : ℝ ↦ p.eval t) = fun t ↦ ∑ i ∈ Finset.range (p.natDegree + 1),
      p.coeff i * t ^ i from _root_.funext fun t ↦ p.eval_eq_sum_range t]
  exact ContDiff.sum fun i _ ↦ contDiff_const.mul (contDiff_id.pow i)

private lemma hasDerivAt_exp_neg_half_sq' (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Real.exp (-t ^ 2 / 2)) (-x * Real.exp (-x ^ 2 / 2)) x := by
  have h1 : HasDerivAt (fun t : ℝ ↦ -t ^ 2 / 2) (-x) x := by
    simpa using (((hasDerivAt_pow 2 x).neg).div_const 2).congr_deriv (by ring)
  simpa [mul_comm] using h1.exp

/-- Smoothness (`C^∞`) of `exceptionalHermiteEigen lam m` when `H_λ^ℝ` has no real roots. -/
theorem contDiff_exceptionalHermiteEigen {lam : List ℕ}
    (hH : ∀ x : ℝ, (exceptionalHermiteDenomPolyR lam).eval x ≠ 0) (m : ℕ) :
    ContDiff ℝ ∞ (exceptionalHermiteEigen lam m) :=
  ((contDiff_exp_neg_half_sq'.mul (contDiff_poly_eval' _)).div
    (contDiff_poly_eval' _) hH).of_le le_top

/-- The Crum–Darboux Schrödinger eigenvalue equation for `exceptionalHermiteEigen lam m`:
at every `x` where `H_λ^ℝ(x) ≠ 0`,
`(-d²/dx² + x² + 2r - 2(log |H_λ^ℝ|)''(x)) φ_{λ, m} = (2m + 1) φ_{λ, m}`. -/
theorem schrodingerOp_exceptionalHermiteEigen {lam : List ℕ} (hlam : IsDecreasingPartition lam)
    (m : ℕ) {x : ℝ} (hx : (exceptionalHermiteDenomPolyR lam).eval x ≠ 0) :
    ODE.schrodingerOp
        (ODE.darbouxPotential (fun t ↦ t ^ 2 + 2 * (lam.length : ℝ))
          (fun t ↦ (exceptionalHermiteDenomPolyR lam).eval t))
        (exceptionalHermiteEigen lam m) x =
      (2 * (m : ℝ) + 1) * exceptionalHermiteEigen lam m x := by
  let H := exceptionalHermiteDenomPolyR lam
  let P := exceptionalHermitePolyBySeedR lam m
  let phi0 : ℝ → ℝ := fun t ↦ Real.exp (-t ^ 2 / 2)
  have hphi0x : phi0 x ≠ 0 := Real.exp_ne_zero _
  have hfn : exceptionalHermiteEigen lam m = fun t ↦ (phi0 t / H.eval (id t)) * P.eval (id t) :=
    _root_.funext fun t ↦ by simp only [exceptionalHermiteEigen_def, phi0, id_eq, H, P]; ring
  have hgauge := ODE.schrodingerOp_gauge_div_comp_eq (U := fun t ↦ t ^ 2 + 2 * (lam.length : ℝ))
    (φ₀ := phi0) (η := id) (Ξ := fun t ↦ H.eval t) (P := fun t ↦ P.eval t)
    (contDiff_exp_neg_half_sq'.contDiffAt.of_le le_top)
    (contDiff_id.contDiffAt.of_le le_top)
    ((contDiff_poly_eval' H).contDiffAt.of_le le_top)
    ((contDiff_poly_eval' P).contDiffAt.of_le le_top) hphi0x hx
  have hUphi0 : ODE.schrodingerOp (fun t ↦ t ^ 2 + 2 * (lam.length : ℝ)) phi0 x =
      (2 * (lam.length : ℝ) + 1) * phi0 x := by
    have h0 := schrodingerOp_hermiteOscillatorEigen 0 x
    rw [show hermiteOscillatorEigen 0 = phi0 from _root_.funext hermiteOscillatorEigen_zero] at h0
    simp only [ODE.schrodingerOp_def, Nat.cast_zero, mul_zero, zero_add, one_mul] at h0 ⊢
    linear_combination h0
  have hd_phi0 : deriv phi0 x = -x * phi0 x := (hasDerivAt_exp_neg_half_sq' x).deriv
  have hd_id : deriv (id : ℝ → ℝ) = fun _ ↦ 1 := deriv_id''
  have hd_P : deriv (fun t ↦ P.eval t) x = P.derivative.eval x := (P.hasDerivAt x).deriv
  have hdd_P : deriv (deriv (fun t ↦ P.eval t)) x = P.derivative.derivative.eval x := by
    have hdP : deriv (fun t ↦ P.eval t) = fun t ↦ P.derivative.eval t :=
      _root_.funext fun t ↦ (P.hasDerivAt t).deriv
    rw [hdP, (P.derivative.hasDerivAt x).deriv]
  have hd_H : deriv (fun t ↦ H.eval t) x = H.derivative.eval x := (H.hasDerivAt x).deriv
  have hdd_H : deriv (deriv (fun t ↦ H.eval t)) x = H.derivative.derivative.eval x := by
    have hdH : deriv (fun t ↦ H.eval t) = fun t ↦ H.derivative.eval t :=
      _root_.funext fun t ↦ (H.hasDerivAt t).deriv
    rw [hdH, (H.derivative.hasDerivAt x).deriv]
  simp only [id_eq] at hgauge
  have hgauge' := hgauge
  rw [hUphi0, hd_phi0, hd_P, hdd_P, hd_H, hdd_H,
    show deriv (id : ℝ → ℝ) x = 1 from congrFun hd_id x,
    show deriv (deriv (id : ℝ → ℝ)) x = 0 from by rw [hd_id, deriv_const']] at hgauge'
  have hode := exceptionalHermite_ode_at hlam m hx
  dsimp only at hode
  have hLHS : (phi0 x / H.eval x)⁻¹ *
      ODE.schrodingerOp (ODE.darbouxPotential (fun t ↦ t ^ 2 + 2 * (lam.length : ℝ))
        (fun t ↦ H.eval t)) (fun t ↦ (phi0 t / H.eval t) * P.eval t) x =
      (2 * (m : ℝ) + 1) * P.eval x := by
    rw [hgauge', mul_div_cancel_right₀ _ hphi0x, mul_div_cancel_right₀ _ hphi0x]
    change _ = (2 * (m : ℝ) + 1) * (exceptionalHermitePolyBySeedR lam m).eval x
    dsimp only [H, P]
    field_simp [hx] at hode ⊢
    linear_combination -hode
  have hLHS' := congrArg (fun v ↦ (phi0 x / H.eval x) * v) hLHS
  rw [← mul_assoc, mul_inv_cancel₀ (div_ne_zero hphi0x hx), one_mul] at hLHS'
  rw [hfn]
  simpa only [id_eq, phi0, H, P, mul_comm, mul_assoc, mul_left_comm] using hLHS'

private lemma exceptionalHermiteEigen_mul_eq (lam : List ℕ) (m₁ m₂ : ℕ) (x : ℝ) :
    exceptionalHermiteEigen lam m₁ x * exceptionalHermiteEigen lam m₂ x =
      (exceptionalHermitePolyBySeedR lam m₁).eval x *
        (exceptionalHermitePolyBySeedR lam m₂).eval x * exceptionalHermiteWeight lam x := by
  simp only [exceptionalHermiteEigen_def, exceptionalHermiteWeight_def]
  have hexp : Real.exp (-x ^ 2 / 2) * Real.exp (-x ^ 2 / 2) = Real.exp (-x ^ 2) := by
    rw [← Real.exp_add]; congr 1; ring
  calc (Real.exp (-x ^ 2 / 2) * (exceptionalHermitePolyBySeedR lam m₁).eval x /
          (exceptionalHermiteDenomPolyR lam).eval x) *
        (Real.exp (-x ^ 2 / 2) * (exceptionalHermitePolyBySeedR lam m₂).eval x /
          (exceptionalHermiteDenomPolyR lam).eval x)
      = (exceptionalHermitePolyBySeedR lam m₁).eval x *
          (exceptionalHermitePolyBySeedR lam m₂).eval x *
          (Real.exp (-x ^ 2 / 2) * Real.exp (-x ^ 2 / 2)) /
          ((exceptionalHermiteDenomPolyR lam).eval x) ^ 2 := by ring
    _ = (exceptionalHermitePolyBySeedR lam m₁).eval x *
          (exceptionalHermitePolyBySeedR lam m₂).eval x *
          (Real.exp (-x ^ 2) / ((exceptionalHermiteDenomPolyR lam).eval x) ^ 2) := by
        rw [hexp]; ring

/-- Square-integrability (`L²(ℝ)`) of `exceptionalHermiteEigen lam m` whenever `H_λ^ℝ` has no real
roots. -/
theorem memLp_two_exceptionalHermiteEigen {lam : List ℕ}
    (hH : ∀ x : ℝ, (exceptionalHermiteDenomPolyR lam).eval x ≠ 0) (m : ℕ) :
    MemLp (exceptionalHermiteEigen lam m) 2 volume := by
  refine (memLp_two_iff_integrable_sq
    (contDiff_exceptionalHermiteEigen hH m).continuous.aestronglyMeasurable).mpr ?_
  have hint := integrable_poly_mul_exceptionalHermiteWeight hH
    (exceptionalHermitePolyBySeedR lam m * exceptionalHermitePolyBySeedR lam m)
  refine hint.congr (Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [eval_mul, ← exceptionalHermiteEigen_mul_eq, sq]

/-- Pairwise `L²(ℝ)` orthogonality of `exceptionalHermiteEigen lam m₁` and
`exceptionalHermiteEigen lam m₂` for distinct seed degrees `m₁ ≠ m₂`. -/
theorem integral_exceptionalHermiteEigen_mul {lam : List ℕ}
    (hlam : IsDecreasingPartition lam)
    (hH : ∀ x : ℝ, (exceptionalHermiteDenomPolyR lam).eval x ≠ 0)
    {m₁ m₂ : ℕ} (hm : m₁ ≠ m₂) :
    ∫ x : ℝ, exceptionalHermiteEigen lam m₁ x * exceptionalHermiteEigen lam m₂ x = 0 := by
  simp_rw [exceptionalHermiteEigen_mul_eq]
  exact integral_exceptionalHermiteBySeed_mul_weight_eq_zero hlam hH hm

/-- Strictly positive squared `L²(ℝ)` norm of `exceptionalHermiteEigen lam m` whenever `m` is not a
seed degree of `lam`. -/
theorem normSq_exceptionalHermiteEigen_pos {lam : List ℕ}
    (hlam : IsDecreasingPartition lam)
    (hH : ∀ x : ℝ, (exceptionalHermiteDenomPolyR lam).eval x ≠ 0)
    {m : ℕ} (hm : m ∉ Set.range (partitionSeedDeg lam)) :
    0 < ∫ x : ℝ, exceptionalHermiteEigen lam m x ^ 2 := by
  have hp_ne : exceptionalHermitePolyBySeedR lam m ≠ 0 :=
    exceptionalHermitePolyBySeedR_ne_zero hlam hm
  have hne_zero : ∃ x₀ : ℝ, exceptionalHermiteEigen lam m x₀ ^ 2 ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hp_ne
    refine Polynomial.funext fun x ↦ ?_
    have hx := hall x
    rw [sq_eq_zero_iff, exceptionalHermiteEigen_def] at hx
    rcases div_eq_zero_iff.mp hx with hnum | hden
    · simpa using (mul_eq_zero.mp hnum).resolve_left (Real.exp_ne_zero _)
    · exact absurd hden (hH x)
  obtain ⟨x₀, hx₀⟩ := hne_zero
  have hint := (memLp_two_exceptionalHermiteEigen hH m).integrable_sq
  have hcont : Continuous (fun x : ℝ ↦ exceptionalHermiteEigen lam m x ^ 2) :=
    (contDiff_exceptionalHermiteEigen hH m).continuous.pow 2
  exact integral_pos_of_integrable_nonneg_ne_zero hcont hint (fun x ↦ sq_nonneg _) hx₀

end Eigenfunctions

end Polynomial

end
