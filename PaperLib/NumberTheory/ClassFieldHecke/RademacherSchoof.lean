module

public import PaperLib.NumberTheory.Sieve.Kloosterman
public import Mathlib.Analysis.SpecialFunctions.Bessel
public import Mathlib.RingTheory.Polynomial.Dickson
public import TauCeti.AlgebraicGeometry.EllipticCurve.PointCount
public import TauCeti.Analysis.SpecialFunctions.BesselI
public import TauCeti.NumberTheory.HurwitzClassNumber
public import TauCeti.NumberTheory.ModularForms.LevelOne.QExpansion

import PaperLib.NumberTheory.ClassFieldHecke.PeterssonPoincare
import PaperLib.NumberTheory.ClassFieldHecke.RademacherExpansion
import PaperLib.NumberTheory.ClassFieldHecke.RademacherFord
import PaperLib.NumberTheory.ClassFieldHecke.SchoofCount
import Mathlib.Analysis.PSeries
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.VariableChange
import TauCeti.AlgebraicGeometry.EllipticCurve.HasseBound
import TauCeti.NumberTheory.ModularForms.LevelOne.DiscriminantEigenform
import TauCeti.NumberTheory.ModularForms.LevelOne.TraceFormula.EichlerSelberg

/-!
# Rademacher and Petersson Expansions, Eichler–Selberg `τ(n)`, and Schoof Elliptic Counts

Modular-form Fourier coefficient expansions and finite-field elliptic-curve counting results:
1. **Inverse-Delta series, Kloosterman–Bessel summability, and Eichler–Selberg `τ(n)`**:
   `deltaDivQ`, `deltaDivQInv`, `inverseDeltaCoeff` (`a(0) = 24`, `a(1) = 324`), unconditionally
   summable Rademacher `I₁₃` and Petersson `J₁₁` summands (`rademacherInverseDeltaTerm`,
   `peterssonTauTerm`) with `n = 0, 1` sharpness, and the weight-12 Eichler–Selberg identity
   `ramanujanTau_eq_eichlerSelbergTrace` (from `TauCeti.discriminantEigenform` and
   `TauCeti.trace_heckeTCuspLevelOne_eq_neg_hurwitzClassNumber_sub_min`) evaluated at `n = 1, 2`.
2. **Elliptic isomorphism classes, torsion, Kronecker class numbers, and witnesses**:
   `EllipticCurveOver`, `ellipticIsoSetoid`, `EllipticIsoClass`, `EllipticIsoClass.frobeniusTrace`,
   `EllipticIsoClass.HasFullNTorsion`, `ellipticIsoClassCount`, `ellipticTorsionIsoClassCount`,
   `kroneckerClassNumber`, `hurwitzClassNumber_eq_kroneckerClassNumber`, `ZMod 3` witnesses,
   Hasse-bound vanishing, and `ZMod 7` congruence sharpness.
3. **Rademacher, Petersson, and Schoof counting theorems and corollaries**:
   - `hasSum_rademacherInverseDeltaTerm`, `inverseDeltaCoeff_eq_tsum`: Rademacher's convergent
     Kloosterman–Bessel expansion for `1 / Δ(q)`.
   - `exists_hasSum_peterssonTauTerm`, `qExpansion_discriminant_coeff_eq_tsum_peterssonTauTerm`:
     Petersson's Poincaré-series Kloosterman–Bessel expansion for `τ(n)`.
   - `ellipticIsoClassCount_eq_kroneckerClassNumber`,
     `ellipticTorsionIsoClassCount_eq_kroneckerClassNumber`, and the supersingular trace-zero
     corollaries `ellipticIsoClassCount_zero_eq_kroneckerClassNumber`,
     `ellipticIsoClassCount_zmod_zero_eq_kroneckerClassNumber`,
     `ellipticIsoClassCount_zmod_zero_eq_hurwitzClassNumber`.

## Main declarations

- `PaperLib.deltaDivQ`, `PaperLib.isUnit_deltaDivQ`, `PaperLib.deltaDivQInv`,
  `PaperLib.inverseDeltaCoeff`, `PaperLib.inverseDeltaCoeff_zero`, `PaperLib.inverseDeltaCoeff_one`,
  `PaperLib.rademacherInverseDeltaTerm`, `PaperLib.peterssonTauTerm`,
  `PaperLib.summable_rademacherInverseDeltaTerm`, `PaperLib.summable_peterssonTauTerm`,
  `PaperLib.eq_of_hasSum_peterssonTauTerm_one`,
  `PaperLib.not_hasSum_rademacherInverseDeltaTerm_zero`,
  `PaperLib.not_hasSum_peterssonTauTerm_one_div`, `PaperLib.ramanujanTau_eq_eichlerSelbergTrace`,
  `PaperLib.eichlerSelbergTrace_twelve_one`, `PaperLib.eichlerSelbergTrace_twelve_two`.
- `PaperLib.EllipticCurveOver`, `PaperLib.ellipticIsoSetoid`, `PaperLib.EllipticIsoClass`,
  `PaperLib.finite_ellipticIsoClass`, `PaperLib.EllipticIsoClass.frobeniusTrace`,
  `PaperLib.EllipticIsoClass.HasFullNTorsion`, `PaperLib.ellipticIsoClassCount`,
  `PaperLib.ellipticTorsionIsoClassCount`, `PaperLib.kroneckerClassNumber`,
  `PaperLib.hurwitzClassNumber_eq_kroneckerClassNumber`,
  `PaperLib.exists_nontrivial_hasFullNTorsion`, `PaperLib.exists_not_hasFullNTorsion`,
  `PaperLib.ellipticIsoClassCount_eq_zero_of_four_mul_card_lt_sq`,
  `PaperLib.ellipticTorsionIsoClassCount_one`,
  `PaperLib.ellipticTorsionIsoClassCount_le_ellipticIsoClassCount`,
  `PaperLib.ellipticTorsionIsoClassCount_zmod_three_one_ne_kronecker`.
- `PaperLib.hasSum_rademacherInverseDeltaTerm`, `PaperLib.inverseDeltaCoeff_eq_tsum`,
  `PaperLib.exists_hasSum_peterssonTauTerm`,
  `PaperLib.qExpansion_discriminant_coeff_eq_tsum_peterssonTauTerm`,
  `PaperLib.ellipticIsoClassCount_eq_kroneckerClassNumber`,
  `PaperLib.ellipticTorsionIsoClassCount_eq_kroneckerClassNumber`,
  `PaperLib.ellipticIsoClassCount_zero_eq_kroneckerClassNumber`,
  `PaperLib.ellipticIsoClassCount_zmod_zero_eq_kroneckerClassNumber`,
  `PaperLib.ellipticIsoClassCount_zmod_zero_eq_hurwitzClassNumber`.

## References

- H. Petersson, *Über die Entwicklungskoeffizienten der automorphen Formen*, Acta Math. **58**
  (1932), 169–215.
- H. Rademacher and H. S. Zuckerman, *On the Fourier coefficients of certain modular forms of
  positive dimension*, Ann. of Math. **39** (1938), 433–462.
- H. Rademacher, *The Fourier coefficients and the functional equation of the absolute modular
  invariant `j(τ)`*, Amer. J. Math. **61** (1939), 237–248.
- R. Schoof, *Nonsingular plane cubic curves over finite fields*, J. Combin. Theory Ser. A **46**
  (1987), 183–211.
- T. M. Apostol, *Modular Functions and Dirichlet Series in Number Theory*, Springer, 1990.
- H. Iwaniec, *Topics in Classical Automorphic Forms*, AMS, 1997.
- J. H. Silverman, *The Arithmetic of Elliptic Curves*, Springer, 2009.
-/

open scoped BigOperators MatrixGroups ModularForm Topology

namespace PaperLib

open TauCeti

/-! ### 1. Inverse-Delta Power Series and Kloosterman–Bessel Summability -/

section InverseDeltaAndSummability

/-- Shifted formal power series `Δ(q) / q = ∑_{n ≥ 0} τ(n + 1) qⁿ ∈ ℂ⟦q⟧` with constant term
`τ(1) = 1`. -/
public noncomputable def deltaDivQ : PowerSeries ℂ :=
  PowerSeries.mk fun n : ℕ ↦
    (UpperHalfPlane.qExpansion 1 _root_.ModularForm.discriminant).coeff (n + 1)

/-- Unfolding identity for `deltaDivQ`. -/
public theorem deltaDivQ_def :
    deltaDivQ =
      PowerSeries.mk fun n : ℕ ↦
        (UpperHalfPlane.qExpansion 1 _root_.ModularForm.discriminant).coeff (n + 1) := by
  rfl

/-- Extracting the `n`-th coefficient of `deltaDivQ` returns `τ(n + 1)`. -/
@[simp, grind =]
public theorem coeff_deltaDivQ (n : ℕ) :
    PowerSeries.coeff n deltaDivQ =
      (UpperHalfPlane.qExpansion 1 _root_.ModularForm.discriminant).coeff (n + 1) :=
  PowerSeries.coeff_mk n _

/-- The constant coefficient of `deltaDivQ` is `τ(1) = 1`. -/
@[simp, grind =]
public theorem constantCoeff_deltaDivQ : PowerSeries.constantCoeff deltaDivQ = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_deltaDivQ, zero_add]
  exact _root_.ModularForm.discriminant_qExpansion_coeff_one

/-- Formal invertibility of `Δ(q) / q` in `ℂ⟦q⟧`. -/
public theorem isUnit_deltaDivQ : IsUnit deltaDivQ :=
  PowerSeries.isUnit_iff_constantCoeff.mpr (by rw [constantCoeff_deltaDivQ]; exact isUnit_one)

/-- Formal reciprocal `(Δ(q) / q)⁻¹ ∈ ℂ⟦q⟧`. -/
public noncomputable def deltaDivQInv : PowerSeries ℂ := ↑(isUnit_deltaDivQ.unit⁻¹)

/-- Unfolding identity for `deltaDivQInv`. -/
public theorem deltaDivQInv_def : deltaDivQInv = ↑(isUnit_deltaDivQ.unit⁻¹) := by rfl

/-- Multiplicative inverse identity `(Δ(q) / q) * (Δ(q) / q)⁻¹ = 1` in `ℂ⟦q⟧`. -/
public theorem deltaDivQ_mul_deltaDivQInv : deltaDivQ * deltaDivQInv = 1 :=
  isUnit_deltaDivQ.mul_val_inv

/-- The constant coefficient of `deltaDivQInv` is `1`. -/
@[simp, grind =]
public theorem constantCoeff_deltaDivQInv : PowerSeries.constantCoeff deltaDivQInv = 1 := by
  have h := congrArg PowerSeries.constantCoeff deltaDivQ_mul_deltaDivQInv
  simpa [map_mul, constantCoeff_deltaDivQ] using h

/-- Fourier coefficient `a(n)` (`n ≥ 0`) in `1 / Δ(q) = q⁻¹ + ∑_{n ≥ 0} a(n) qⁿ`. -/
public noncomputable def inverseDeltaCoeff (n : ℕ) : ℂ := PowerSeries.coeff (n + 1) deltaDivQInv

/-- Unfolding identity for `inverseDeltaCoeff`. -/
public theorem inverseDeltaCoeff_def (n : ℕ) :
    inverseDeltaCoeff n = PowerSeries.coeff (n + 1) deltaDivQInv := by rfl

/-- Constant Fourier term `a(0) = -τ(2) = 24` of `1 / Δ(q)`. -/
@[simp, grind =]
public theorem inverseDeltaCoeff_zero : inverseDeltaCoeff 0 = 24 := by
  have h1 := congrArg (PowerSeries.coeff 1) deltaDivQ_mul_deltaDivQInv
  have hanti : Finset.antidiagonal (1 : ℕ) = {(0, 1), (1, 0)} := by decide
  have hrhs : (PowerSeries.coeff 1) (1 : PowerSeries ℂ) = 0 := by simp [PowerSeries.coeff_one]
  rw [hrhs, PowerSeries.coeff_mul, hanti, Finset.sum_pair (by decide), coeff_deltaDivQ,
    coeff_deltaDivQ, zero_add, _root_.ModularForm.discriminant_qExpansion_coeff_one,
    TauCeti.ModularForm.discriminant_qExpansion_coeff_two,
    PowerSeries.coeff_zero_eq_constantCoeff, constantCoeff_deltaDivQInv] at h1
  rw [inverseDeltaCoeff_def, zero_add]
  linear_combination h1

/-- First positive Fourier coefficient `a(1) = τ(2)² - τ(3) = 324` of `1 / Δ(q)`. -/
public theorem inverseDeltaCoeff_one : inverseDeltaCoeff 1 = 324 := by
  have h2 := congrArg (PowerSeries.coeff 2) deltaDivQ_mul_deltaDivQInv
  have hanti : Finset.antidiagonal (2 : ℕ) = {(0, 2), (1, 1), (2, 0)} := by decide
  have hrhs : (PowerSeries.coeff 2) (1 : PowerSeries ℂ) = 0 := by simp [PowerSeries.coeff_one]
  rw [hrhs, PowerSeries.coeff_mul, hanti, Finset.sum_insert (by decide),
    Finset.sum_pair (by decide), coeff_deltaDivQ, coeff_deltaDivQ, coeff_deltaDivQ, zero_add,
    _root_.ModularForm.discriminant_qExpansion_coeff_one,
    TauCeti.ModularForm.discriminant_qExpansion_coeff_two,
    TauCeti.ModularForm.discriminant_qExpansion_coeff_three,
    PowerSeries.coeff_zero_eq_constantCoeff, constantCoeff_deltaDivQInv] at h2
  have h0 := inverseDeltaCoeff_zero
  rw [inverseDeltaCoeff_def, zero_add] at h0
  rw [h0] at h2
  rw [inverseDeltaCoeff_def]
  linear_combination h2

/-- The `(c + 1)`-st Rademacher Kloosterman–Bessel summand for `1 / Δ(q)`:
`(2π / n^{13/2}) * (S(-1, n; c + 1) / (c + 1)) * I₁₃(4π √n / (c + 1))`. -/
public noncomputable def rademacherInverseDeltaTerm (n c : ℕ) : ℂ :=
  ((2 * Real.pi / (n : ℝ) ^ ((13 : ℝ) / 2) : ℝ) : ℂ) *
    (Int.kloostermanSum (-1) (n : ℤ) (c + 1) / ((c + 1 : ℕ) : ℂ)) *
    (Real.besselI 13 (4 * Real.pi * Real.sqrt (n : ℝ) / ((c + 1 : ℕ) : ℝ)) : ℂ)

/-- Unfolding identity for `rademacherInverseDeltaTerm`. -/
public theorem rademacherInverseDeltaTerm_def (n c : ℕ) :
    rademacherInverseDeltaTerm n c =
      ((2 * Real.pi / (n : ℝ) ^ ((13 : ℝ) / 2) : ℝ) : ℂ) *
        (Int.kloostermanSum (-1) (n : ℤ) (c + 1) / ((c + 1 : ℕ) : ℂ)) *
        (Real.besselI 13 (4 * Real.pi * Real.sqrt (n : ℝ) / ((c + 1 : ℕ) : ℝ)) : ℂ) := by
  rfl

/-- At `n = 0`, `rademacherInverseDeltaTerm 0 c` vanishes. -/
@[simp, grind =]
public theorem rademacherInverseDeltaTerm_zero_left (c : ℕ) :
    rademacherInverseDeltaTerm 0 c = 0 := by
  simp [rademacherInverseDeltaTerm_def]

/-- The `(c + 1)`-st normalized Petersson–Poincaré Kloosterman–Bessel summand for `τ(n)`:
`2π n^{11/2} * (S(1, n; c + 1) / (c + 1)) * J₁₁(4π √n / (c + 1))`. -/
public noncomputable def peterssonTauTerm (n c : ℕ) : ℂ :=
  ((2 * Real.pi * (n : ℝ) ^ ((11 : ℝ) / 2) : ℝ) : ℂ) *
    (Int.kloostermanSum 1 (n : ℤ) (c + 1) / ((c + 1 : ℕ) : ℂ)) *
    Complex.besselJ 11 ((4 * Real.pi * Real.sqrt (n : ℝ) / ((c + 1 : ℕ) : ℝ) : ℝ) : ℂ)

/-- Unfolding identity for `peterssonTauTerm`. -/
public theorem peterssonTauTerm_def (n c : ℕ) :
    peterssonTauTerm n c =
      ((2 * Real.pi * (n : ℝ) ^ ((11 : ℝ) / 2) : ℝ) : ℂ) *
        (Int.kloostermanSum 1 (n : ℤ) (c + 1) / ((c + 1 : ℕ) : ℂ)) *
        Complex.besselJ 11 ((4 * Real.pi * Real.sqrt (n : ℝ) / ((c + 1 : ℕ) : ℝ) : ℝ) : ℂ) := by
  rfl

/-- At `n = 0`, `peterssonTauTerm 0 c` vanishes. -/
@[simp, grind =]
public theorem peterssonTauTerm_zero_left (c : ℕ) : peterssonTauTerm 0 c = 0 := by
  simp [peterssonTauTerm_def, Complex.besselJ_zero]

private lemma norm_intKloostermanSum_div_le_one (a b : ℤ) (c : ℕ) :
    ‖Int.kloostermanSum a b (c + 1) / ((c + 1 : ℕ) : ℂ)‖ ≤ 1 := by
  rw [norm_div, Complex.norm_natCast]
  exact (div_le_one (by positivity)).mpr (Int.norm_kloostermanSum_le a b (c + 1))

private lemma pow_div_succ_le_inv_sq {R : ℝ} (hR : 0 ≤ R) {m : ℕ} (hm : 2 ≤ m) (c : ℕ) :
    (R / ((c + 1 : ℕ) : ℝ)) ^ m ≤ R ^ m * (1 / ((c + 1 : ℕ) : ℝ) ^ 2) := by
  rw [div_pow, mul_one_div]
  exact div_le_div_of_nonneg_left (pow_nonneg hR m) (by positivity)
    (pow_le_pow_right₀ (Nat.one_le_cast.mpr (Nat.succ_pos c)) hm)

private lemma summable_const_mul_inv_succ_sq (M : ℝ) :
    Summable (fun c : ℕ ↦ M * (1 / ((c + 1 : ℕ) : ℝ) ^ 2)) :=
  ((summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr (by norm_num))).mul_left M

private lemma hasSum_pow_div_factorial_exp (y : ℝ) :
    HasSum (fun j : ℕ ↦ y ^ j / (j.factorial : ℝ)) (Real.exp y) := by
  rw [Real.exp_eq_exp_ℝ]
  exact NormedSpace.expSeries_div_hasSum_exp y

private lemma bessel_series_term_le {x M : ℝ} (hx0 : 0 ≤ x) (hxM : x ≤ M) (k j : ℕ) :
    ((x / 2) ^ 2) ^ j / ((j.factorial : ℝ) * (k.factorial : ℝ)) ≤
      ((M / 2) ^ 2) ^ j / (j.factorial : ℝ) := by
  have hxsq : ((x / 2) ^ 2) ^ j ≤ ((M / 2) ^ 2) ^ j :=
    pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ (by positivity) (by linarith) 2) j
  have hden : (j.factorial : ℝ) ≤ (j.factorial : ℝ) * (k.factorial : ℝ) :=
    le_mul_of_one_le_right (by positivity) (Nat.one_le_cast.mpr (Nat.factorial_pos k))
  exact (div_le_div_of_nonneg_left (by positivity) (by positivity) hden).trans
    (div_le_div_of_nonneg_right hxsq (by positivity))

private lemma norm_besselI_natCast_le {m : ℕ} {x M : ℝ} (hx0 : 0 ≤ x) (hxM : x ≤ M) :
    ‖(Real.besselI m x : ℂ)‖ ≤ (x / 2) ^ m * Real.exp ((M / 2) ^ 2) := by
  have hsum := Real.hasSum_besselI_natCast m x
  have hb_nn : 0 ≤ Real.besselI m x := hsum.nonneg fun j ↦ by positivity
  have hle : Real.besselI m x ≤ (x / 2) ^ m * Real.exp ((M / 2) ^ 2) := by
    refine hasSum_le (fun j ↦ ?_) hsum
      ((hasSum_pow_div_factorial_exp ((M / 2) ^ 2)).mul_left ((x / 2) ^ m))
    rw [show (x / 2) ^ (2 * j + m) = (x / 2) ^ m * ((x / 2) ^ 2) ^ j by
      rw [pow_add, pow_mul, mul_comm], mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (bessel_series_term_le hx0 hxM (j + m) j)
      (pow_nonneg (by positivity) m)
  rwa [Complex.norm_real, Real.norm_of_nonneg hb_nn]

private lemma norm_besselJ_natCast_le {m : ℕ} {x M : ℝ} (hx0 : 0 ≤ x) (hxM : x ≤ M) :
    ‖Complex.besselJ (m : ℂ) (x : ℂ)‖ ≤ (x / 2) ^ m * Real.exp ((M / 2) ^ 2) := by
  rw [Complex.besselJ_def, norm_mul, Complex.cpow_natCast, norm_pow, norm_div, Complex.norm_real,
    Real.norm_of_nonneg hx0, Complex.norm_ofNat]
  refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (by positivity) m)
  have hcard : (0 : Multiset ℂ).card ≤ ({((m : ℂ) + 1)} : Multiset ℂ).card := by simp
  have hsum := Complex.hasSum_regularizedHGFun hcard (-((x : ℂ) / 2) ^ 2)
  have hnorm_sum := Complex.summable_norm_regularizedHGFun hcard (-((x : ℂ) / 2) ^ 2)
  rw [← hsum.tsum_eq]
  refine (norm_tsum_le_tsum_norm hnorm_sum).trans
    (hasSum_le (fun j ↦ ?_) hnorm_sum.hasSum (hasSum_pow_div_factorial_exp ((M / 2) ^ 2)))
  rw [Complex.regularizedHGFunCoeff_zero_singleton, norm_mul, norm_inv, norm_mul,
    Complex.norm_natCast, norm_pow, norm_neg, norm_pow, norm_div, Complex.norm_real,
    Real.norm_of_nonneg hx0, Complex.norm_ofNat]
  have hgam : Complex.Gamma ((m : ℂ) + 1 + j) = (((m + j).factorial : ℕ) : ℂ) := by
    rw [show (m : ℂ) + 1 + j = ((m + j : ℕ) : ℂ) + 1 by push_cast; ring,
      Complex.Gamma_nat_eq_factorial]
  rw [hgam, Complex.norm_natCast, ← div_eq_inv_mul]
  exact bessel_series_term_le hx0 hxM (m + j) j

private lemma summable_kloosterman_bessel_core {a : ℤ} {S : ℝ} {m : ℕ} (hm : 2 ≤ m) (n : ℕ)
    {g : ℝ → ℂ} (hg : ∀ {x M : ℝ}, 0 ≤ x → x ≤ M → ‖g x‖ ≤ (x / 2) ^ m * Real.exp ((M / 2) ^ 2)) :
    Summable fun c : ℕ ↦
      (S : ℂ) * (Int.kloostermanSum a (n : ℤ) (c + 1) / ((c + 1 : ℕ) : ℂ)) *
        g (4 * Real.pi * Real.sqrt (n : ℝ) / ((c + 1 : ℕ) : ℝ)) := by
  let R : ℝ := 2 * Real.pi * Real.sqrt (n : ℝ)
  let C : ℝ := |S| * R ^ m * Real.exp (R ^ 2)
  refine Summable.of_norm (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun c ↦ ?_)
    (summable_const_mul_inv_succ_sq C))
  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  let xc : ℝ := 4 * Real.pi * Real.sqrt (n : ℝ) / ((c + 1 : ℕ) : ℝ)
  have hbes := hg (x := xc) (M := 4 * Real.pi * Real.sqrt (n : ℝ)) (by positivity)
    (div_le_self (by positivity) (Nat.one_le_cast.mpr (Nat.succ_pos c)))
  rw [show xc / 2 = R / ((c + 1 : ℕ) : ℝ) by dsimp [xc, R]; ring,
    show (4 * Real.pi * Real.sqrt (n : ℝ) / 2) ^ 2 = R ^ 2 by dsimp [R]; ring] at hbes
  have hbes' : ‖g xc‖ ≤ (R ^ m * Real.exp (R ^ 2)) * (1 / ((c + 1 : ℕ) : ℝ) ^ 2) :=
    hbes.trans ((mul_le_mul_of_nonneg_right (pow_div_succ_le_inv_sq (by positivity) hm c)
      (Real.exp_nonneg _)).trans_eq (by ring))
  calc |S| * ‖Int.kloostermanSum a (n : ℤ) (c + 1) / ((c + 1 : ℕ) : ℂ)‖ * ‖g xc‖
      ≤ (|S| * 1) * ((R ^ m * Real.exp (R ^ 2)) * (1 / ((c + 1 : ℕ) : ℝ) ^ 2)) :=
        mul_le_mul
          (mul_le_mul_of_nonneg_left (norm_intKloostermanSum_div_le_one a (n : ℤ) c)
            (abs_nonneg _))
          hbes' (norm_nonneg _) (mul_nonneg (abs_nonneg _) zero_le_one)
    _ = C * (1 / ((c + 1 : ℕ) : ℝ) ^ 2) := by dsimp [C]; ring

/-- Unconditional absolute summability of `rademacherInverseDeltaTerm n` for every `n : ℕ`. -/
public theorem summable_rademacherInverseDeltaTerm (n : ℕ) :
    Summable (rademacherInverseDeltaTerm n) := by
  have h := summable_kloosterman_bessel_core (a := -1)
    (S := 2 * Real.pi / (n : ℝ) ^ ((13 : ℝ) / 2)) (m := 13) (by omega) n
    (g := fun x ↦ (Real.besselI 13 x : ℂ))
    (fun hx0 hxM ↦ by simpa using norm_besselI_natCast_le (m := 13) hx0 hxM)
  convert h using 1; ext c; exact rademacherInverseDeltaTerm_def n c

/-- Unconditional absolute summability of `peterssonTauTerm n` for every `n : ℕ`. -/
public theorem summable_peterssonTauTerm (n : ℕ) : Summable (peterssonTauTerm n) := by
  have h := summable_kloosterman_bessel_core (a := 1)
    (S := 2 * Real.pi * (n : ℝ) ^ ((11 : ℝ) / 2)) (m := 11) (by omega) n
    (g := fun x ↦ Complex.besselJ 11 (x : ℂ))
    (fun hx0 hxM ↦ by simpa using norm_besselJ_natCast_le (m := 11) hx0 hxM)
  convert h using 1; ext c; exact peterssonTauTerm_def n c

/-- Uniqueness of the Petersson–Poincaré normalization constant `β ∈ ℝ` pinned by the `n = 1`
Kloosterman–Bessel sum. -/
public theorem eq_of_hasSum_peterssonTauTerm_one {β₁ β₂ : ℝ}
    (h₁ : HasSum (peterssonTauTerm 1) ((β₁ : ℂ) - 1))
    (h₂ : HasSum (peterssonTauTerm 1) ((β₂ : ℂ) - 1)) : β₁ = β₂ :=
  Complex.ofReal_injective (sub_left_inj.mp (h₁.unique h₂))

/-- **Sharpness at `n = 0` for Rademacher's `1 / Δ` expansion:**
`rademacherInverseDeltaTerm 0` vanishes identically and therefore sums to `0 ≠ 24 = a(0)`,
showing that `1 ≤ n` is sharp in `hasSum_rademacherInverseDeltaTerm`. -/
public theorem not_hasSum_rademacherInverseDeltaTerm_zero :
    ¬ HasSum (rademacherInverseDeltaTerm 0) (inverseDeltaCoeff 0) := by
  intro h
  have h0 : HasSum (rademacherInverseDeltaTerm 0) 0 := by
    rw [show rademacherInverseDeltaTerm 0 = 0 from funext rademacherInverseDeltaTerm_zero_left]
    exact hasSum_zero
  have heq := h0.unique h
  rw [inverseDeltaCoeff_zero] at heq
  norm_num at heq

/-- **Sharpness at `n = 1` for Petersson's `τ(n)` expansion:**
for every `β > 0` pinned by `HasSum (peterssonTauTerm 1) (β - 1)`, the normalized series
`peterssonTauTerm 1 c / β` sums to `1 - β⁻¹ ≠ 1 = τ(1)`, showing that `2 ≤ n` is sharp in
`exists_hasSum_peterssonTauTerm`. -/
public theorem not_hasSum_peterssonTauTerm_one_div {β : ℝ} (hβ : 0 < β)
    (h1 : HasSum (peterssonTauTerm 1) ((β : ℂ) - 1)) :
    ¬ HasSum (fun c ↦ peterssonTauTerm 1 c / (β : ℂ))
      ((UpperHalfPlane.qExpansion 1 _root_.ModularForm.discriminant).coeff 1) := by
  intro h
  have heq := (h1.div_const (β : ℂ)).unique h
  rw [_root_.ModularForm.discriminant_qExpansion_coeff_one] at heq
  rw [div_eq_iff (Complex.ofReal_ne_zero.mpr hβ.ne'), one_mul] at heq
  have : (-1 : ℂ) = 0 := by linear_combination heq
  norm_num at this

end InverseDeltaAndSummability

/-! ### 2. Weight-12 Eichler–Selberg Formula for Ramanujan's `τ(n)` -/

section EichlerSelbergTau

/-- **Weight-12 Eichler–Selberg trace formula for Ramanujan's `τ(n)`.**
For every `n ≥ 1`, the `n`-th Fourier coefficient of `Δ` equals the level-one weight-12
Eichler–Selberg trace expression in terms of `TauCeti.hurwitzClassNumber` and
`Polynomial.dickson`. -/
public theorem ramanujanTau_eq_eichlerSelbergTrace {n : ℕ} (hn : 1 ≤ n) :
    (UpperHalfPlane.qExpansion 1 _root_.ModularForm.discriminant).coeff n =
      -(∑ t ∈ (Finset.Icc (-4 * (n : ℤ)) (4 * n)).filter (fun t ↦ t ^ 2 ≤ 4 * (n : ℤ)),
          (hurwitzClassNumber (4 * (n : ℤ) - t ^ 2).toNat : ℂ) *
            (Polynomial.dickson 2 (n : ℂ) 10).eval (t : ℂ)) / 2 -
        (∑ p ∈ n.divisorsAntidiagonal, ((min p.1 p.2 : ℕ) : ℂ) ^ 11) / 2 := by
  have : NeZero n := ⟨by omega⟩
  have htr := trace_heckeTCuspLevelOne_eq_neg_hurwitzClassNumber_sub_min
    (k := 12) (w := 10) (by norm_num) ⟨5, rfl⟩ (by decide) n
  have hΔ_eq : cuspFormGamma1OneEquiv 12 discriminantEigenform.toCuspForm =
      CuspForm.discriminant := by ext z; simp
  have hΔ_eig : heckeTCuspLevelOne 12 n CuspForm.discriminant =
      (UpperHalfPlane.qExpansion 1 _root_.ModularForm.discriminant).coeff n •
        CuspForm.discriminant := by
    rw [← hΔ_eq, heckeTCuspLevelOne_cuspFormGamma1OneEquiv]
    have key : ∀ (χ : (ZMod 1)ˣ →* ℂˣ)
        (hF : discriminantEigenform.toCuspForm ∈ cuspFormCharSpace 12 χ),
        ((HeckeRing.GL2.heckeRingHomCuspCharSpace 12 χ (HeckeRing.GL2.heckeTCompositeGamma0 1 n)
          ⟨discriminantEigenform.toCuspForm, hF⟩ : cuspFormCharSpace 12 χ) :
          CuspForm ((CongruenceSubgroup.Gamma1 1).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 12) =
          (UpperHalfPlane.qExpansion 1 _root_.ModularForm.discriminant).coeff n •
            discriminantEigenform.toCuspForm := by
      intro χ hF
      obtain rfl : χ = discriminantEigenform.χ := Subsingleton.elim _ _
      let np : ℕ+ := ⟨n, by omega⟩
      have heig := congrArg Subtype.val (discriminantEigenform.isEigen np)
      rw [Submodule.coe_smul, discriminantEigenform_eigenvalue_eq_qExpansion_coeff] at heig
      exact heig
    rw [key _ _, map_smul]
  have hΔ_ne : (CuspForm.discriminant : CuspForm 𝒮ℒ 12) ≠ 0 := fun h ↦
    _root_.ModularForm.discriminant_ne_zero UpperHalfPlane.I
      (by simpa using congrArg (fun f : CuspForm 𝒮ℒ 12 ↦ f UpperHalfPlane.I) h)
  have hli : LinearIndependent ℂ (fun _ : Fin 1 ↦ (CuspForm.discriminant : CuspForm 𝒮ℒ 12)) := by
    rw [Fintype.linearIndependent_iff]; intro g hg i; fin_cases i
    rw [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton] at hg
    exact (smul_eq_zero.mp hg).resolve_right hΔ_ne
  have htop : ⊤ ≤ Submodule.span ℂ
      (Set.range (fun _ : Fin 1 ↦ (CuspForm.discriminant : CuspForm 𝒮ℒ 12))) := fun f _ ↦ by
    obtain ⟨c, hc⟩ := CuspForm.exists_smul_discriminant_of_weight_eq_twelve f
    rw [← hc]; exact Submodule.smul_mem _ c (Submodule.subset_span ⟨0, rfl⟩)
  let b : Module.Basis (Fin 1) ℂ (CuspForm 𝒮ℒ 12) := Module.Basis.mk hli htop
  have hb0 : b 0 = CuspForm.discriminant := Module.Basis.mk_apply hli htop 0
  have htr_tau : LinearMap.trace ℂ (CuspForm 𝒮ℒ 12) (heckeTCuspLevelOne 12 n) =
      (UpperHalfPlane.qExpansion 1 _root_.ModularForm.discriminant).coeff n := by
    rw [LinearMap.trace_eq_matrix_trace ℂ b, Matrix.trace_fin_one, LinearMap.toMatrix_apply,
      hb0, hΔ_eig, map_smul, ← hb0, b.repr_self, Finsupp.smul_single, smul_eq_mul, mul_one,
      Finsupp.single_eq_same]
  exact htr_tau.symm.trans htr

/-- Concrete weight-12 Eichler–Selberg evaluation at `n = 1` yielding `τ(1) = 1`. -/
public theorem eichlerSelbergTrace_twelve_one :
    -(∑ t ∈ (Finset.Icc (-4 * (1 : ℤ)) (4 * 1)).filter (fun t ↦ t ^ 2 ≤ 4 * (1 : ℤ)),
        (hurwitzClassNumber (4 * (1 : ℤ) - t ^ 2).toNat : ℂ) *
          (Polynomial.dickson 2 (1 : ℂ) 10).eval (t : ℂ)) / 2 -
      (∑ p ∈ (1 : ℕ).divisorsAntidiagonal, ((min p.1 p.2 : ℕ) : ℂ) ^ 11) / 2 = 1 := by
  have h := ramanujanTau_eq_eichlerSelbergTrace (n := 1) le_rfl
  rw [_root_.ModularForm.discriminant_qExpansion_coeff_one] at h
  simpa using h.symm

/-- Concrete weight-12 Eichler–Selberg evaluation at `n = 2` yielding `τ(2) = -24`. -/
public theorem eichlerSelbergTrace_twelve_two :
    -(∑ t ∈ (Finset.Icc (-4 * (2 : ℤ)) (4 * 2)).filter (fun t ↦ t ^ 2 ≤ 4 * (2 : ℤ)),
        (hurwitzClassNumber (4 * (2 : ℤ) - t ^ 2).toNat : ℂ) *
          (Polynomial.dickson 2 (2 : ℂ) 10).eval (t : ℂ)) / 2 -
      (∑ p ∈ (2 : ℕ).divisorsAntidiagonal, ((min p.1 p.2 : ℕ) : ℂ) ^ 11) / 2 = -24 := by
  have h := ramanujanTau_eq_eichlerSelbergTrace (n := 2) (by decide)
  rw [TauCeti.ModularForm.discriminant_qExpansion_coeff_two] at h
  simpa using h.symm

end EichlerSelbergTau

/-! ### 3. Elliptic Curve Isomorphism Classes, Torsion, and Kronecker Class Numbers -/

section EllipticIsoClassesAndKronecker

/-- Bundled subtype of elliptic curves (`WeierstrassCurve.IsElliptic`) over a field `F`. -/
public abbrev EllipticCurveOver (F : Type*) [Field F] :=
  {W : WeierstrassCurve F // W.IsElliptic}

/-- Equivalence relation of `F`-isomorphism (`WeierstrassCurve.VariableChange`) on
`EllipticCurveOver F`. -/
@[expose] public def ellipticIsoSetoid (F : Type*) [Field F] : Setoid (EllipticCurveOver F) where
  r E₁ E₂ := ∃ C : WeierstrassCurve.VariableChange F, C • E₁.1 = E₂.1
  iseqv :=
    { refl := fun E ↦ ⟨1, one_smul _ E.1⟩
      symm := fun ⟨C, hC⟩ ↦ ⟨C⁻¹, by rw [← hC, inv_smul_smul]⟩
      trans := fun ⟨C₁, h₁⟩ ⟨C₂, h₂⟩ ↦ ⟨C₂ * C₁, by rw [mul_smul, h₁, h₂]⟩ }

/-- Unfolding identity for `ellipticIsoSetoid`. -/
public theorem ellipticIsoSetoid_def (F : Type*) [Field F] :
    ellipticIsoSetoid F =
      { r := fun E₁ E₂ ↦ ∃ C : WeierstrassCurve.VariableChange F, C • E₁.1 = E₂.1
        iseqv := (ellipticIsoSetoid F).iseqv } := by rfl

/-- Characterization of the equivalence relation `ellipticIsoSetoid F`. -/
public theorem ellipticIsoSetoid_r_iff {F : Type*} [Field F] (E₁ E₂ : EllipticCurveOver F) :
    (ellipticIsoSetoid F).r E₁ E₂ ↔
      ∃ C : WeierstrassCurve.VariableChange F, C • E₁.1 = E₂.1 := Iff.rfl

/-- Quotient type of `F`-isomorphism classes of elliptic curves over a field `F`. -/
@[expose] public def EllipticIsoClass (F : Type*) [Field F] : Type _ :=
  Quotient (ellipticIsoSetoid F)

/-- Unfolding identity for `EllipticIsoClass`. -/
public theorem ellipticIsoClass_def (F : Type*) [Field F] :
    EllipticIsoClass F = Quotient (ellipticIsoSetoid F) := by rfl

/-- Equality of isomorphism classes in `EllipticIsoClass F` corresponds to `F`-isomorphism. -/
public theorem ellipticIsoSetoid_mk_eq_iff {F : Type*} [Field F] (E₁ E₂ : EllipticCurveOver F) :
    Quotient.mk (ellipticIsoSetoid F) E₁ = Quotient.mk (ellipticIsoSetoid F) E₂ ↔
      ∃ C : WeierstrassCurve.VariableChange F, C • E₁.1 = E₂.1 := Quotient.eq

/-- Finiteness of `EllipticIsoClass F` over any finite field `F`. -/
public theorem finite_ellipticIsoClass (F : Type*) [Field F] [Finite F] :
    Finite (EllipticIsoClass F) := by
  let paramEquiv : WeierstrassCurve F ≃ (F × F × F × F × F) :=
    { toFun := fun W ↦ (W.a₁, W.a₂, W.a₃, W.a₄, W.a₆)
      invFun := fun p ↦ ⟨p.1, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2⟩
      left_inv := fun W ↦ by cases W; rfl
      right_inv := fun ⟨_, _, _, _, _⟩ ↦ rfl }
  have : Finite (WeierstrassCurve F) := Finite.of_equiv _ paramEquiv.symm
  have : Finite (EllipticCurveOver F) := Subtype.finite
  exact Quotient.finite (ellipticIsoSetoid F)

/-- Trace of Frobenius `t = |F| + 1 - |E(F)|` descended to `EllipticIsoClass F`. -/
public noncomputable def EllipticIsoClass.frobeniusTrace {F : Type*} [Field F] [Finite F] :
    EllipticIsoClass F → ℤ :=
  Quotient.lift (fun E : EllipticCurveOver F ↦ E.1.frobeniusTrace) fun E₁ E₂ ⟨C, hC⟩ ↦ by
    rw [← hC, WeierstrassCurve.variableChange_frobeniusTrace]

/-- Unfolding identity for `EllipticIsoClass.frobeniusTrace`. -/
public theorem EllipticIsoClass.frobeniusTrace_def {F : Type*} [Field F] [Finite F] :
    EllipticIsoClass.frobeniusTrace (F := F) =
      Quotient.lift (s := ellipticIsoSetoid F)
        (fun E : EllipticCurveOver F ↦ E.1.frobeniusTrace)
        (fun E₁ E₂ ⟨C, hC⟩ ↦ by rw [← hC, WeierstrassCurve.variableChange_frobeniusTrace]) := by rfl

/-- Evaluating `EllipticIsoClass.frobeniusTrace` on a class representative `E`. -/
@[simp, grind =]
public theorem EllipticIsoClass.frobeniusTrace_mk {F : Type*} [Field F] [Finite F]
    (E : EllipticCurveOver F) :
    EllipticIsoClass.frobeniusTrace (Quotient.mk (ellipticIsoSetoid F) E) =
      E.1.frobeniusTrace := by rfl

/-- Predicate on `EllipticIsoClass F` asserting that `E(F)[n] ≃+ ZMod n × ZMod n`. -/
public def EllipticIsoClass.HasFullNTorsion {F : Type*} [Field F] [DecidableEq F] (n : ℕ) :
    EllipticIsoClass F → Prop :=
  Quotient.lift (s := ellipticIsoSetoid F)
    (fun E : EllipticCurveOver F ↦
      Nonempty (AddSubgroup.torsionBy E.1.toAffine.Point (n : ℤ) ≃+ (ZMod n × ZMod n)))
    fun E₁ E₂ ⟨C, hC⟩ ↦ propext <| by
      rcases E₁ with ⟨W₁, hW₁⟩; rcases E₂ with ⟨W₂, hW₂⟩
      dsimp only at hC ⊢; subst hC
      let e := WeierstrassCurve.Affine.Point.addEquivVariableChange W₁ C
      let etors :
          AddSubgroup.torsionBy (C • W₁).toAffine.Point (n : ℤ) ≃+
            AddSubgroup.torsionBy W₁.toAffine.Point (n : ℤ) :=
        { toFun := fun P ↦ ⟨e P.1, AddSubgroup.torsionBy.nsmul_iff.mpr <| by
            rw [← map_nsmul, AddSubgroup.torsionBy.nsmul_iff.mp P.2, map_zero]⟩
          invFun := fun Q ↦ ⟨e.symm Q.1, AddSubgroup.torsionBy.nsmul_iff.mpr <| by
            rw [← map_nsmul, AddSubgroup.torsionBy.nsmul_iff.mp Q.2, map_zero]⟩
          left_inv := fun P ↦ Subtype.ext (e.symm_apply_apply P.1)
          right_inv := fun Q ↦ Subtype.ext (e.apply_symm_apply Q.1)
          map_add' := fun P₁ P₂ ↦ Subtype.ext (map_add e P₁.1 P₂.1) }
      exact ⟨fun ⟨φ⟩ ↦ ⟨etors.trans φ⟩, fun ⟨ψ⟩ ↦ ⟨etors.symm.trans ψ⟩⟩

/-- Characterization of `EllipticIsoClass.HasFullNTorsion` on a class representative `E`. -/
public theorem EllipticIsoClass.hasFullNTorsion_mk_iff {F : Type*} [Field F] [DecidableEq F]
    (n : ℕ) (E : EllipticCurveOver F) :
    EllipticIsoClass.HasFullNTorsion n (Quotient.mk (ellipticIsoSetoid F) E) ↔
      Nonempty (AddSubgroup.torsionBy E.1.toAffine.Point (n : ℤ) ≃+ (ZMod n × ZMod n)) :=
  Iff.rfl

/-- Representative-level characterization of `EllipticIsoClass.HasFullNTorsion`. -/
public theorem EllipticIsoClass.hasFullNTorsion_iff {F : Type*} [Field F] [DecidableEq F]
    (n : ℕ) (c : EllipticIsoClass F) :
    c.HasFullNTorsion n ↔
      ∃ E : EllipticCurveOver F,
        Quotient.mk (ellipticIsoSetoid F) E = c ∧
          Nonempty (AddSubgroup.torsionBy E.1.toAffine.Point (n : ℤ) ≃+ (ZMod n × ZMod n)) := by
  refine Quotient.inductionOn c fun E₀ ↦ ⟨fun h ↦ ⟨E₀, rfl, (hasFullNTorsion_mk_iff n E₀).mp h⟩, ?_⟩
  rintro ⟨E, heq, hE⟩; rw [← heq]; exact (hasFullNTorsion_mk_iff n E).mpr hE

/-- Every elliptic curve isomorphism class satisfies `HasFullNTorsion` at `n = 1`. -/
@[simp]
public theorem EllipticIsoClass.hasFullNTorsion_one {F : Type*} [Field F] [DecidableEq F]
    (c : EllipticIsoClass F) :
    c.HasFullNTorsion 1 := by
  refine Quotient.inductionOn c fun E ↦ ?_
  rw [hasFullNTorsion_mk_iff]
  refine ⟨{ toFun := fun _ ↦ 0, invFun := fun _ ↦ ⟨0, zero_mem _⟩, left_inv := fun P ↦ ?_,
            right_inv := fun _ ↦ Subsingleton.elim _ _, map_add' := fun _ _ ↦ rfl }⟩
  have h1 := AddSubgroup.torsionBy.nsmul_iff.mp P.2
  rw [one_nsmul] at h1
  exact Subtype.ext h1.symm

/-- Number `N_F(t)` of `F`-isomorphism classes of elliptic curves over `F` with Frobenius trace
`t`. -/
public noncomputable def ellipticIsoClassCount (F : Type*) [Field F] [Finite F] (t : ℤ) : ℕ :=
  {c : EllipticIsoClass F | c.frobeniusTrace = t}.ncard

/-- Unfolding identity for `ellipticIsoClassCount`. -/
public theorem ellipticIsoClassCount_def (F : Type*) [Field F] [Finite F] (t : ℤ) :
    ellipticIsoClassCount F t = {c : EllipticIsoClass F | c.frobeniusTrace = t}.ncard := by rfl

/-- Number of `F`-isomorphism classes of elliptic curves over `F` with Frobenius trace `t` and
full `n`-torsion `E(F)[n] ≃+ (ZMod n)²`. -/
public noncomputable def ellipticTorsionIsoClassCount (F : Type*) [Field F] [Finite F]
    [DecidableEq F] (n : ℕ) (t : ℤ) : ℕ :=
  {c : EllipticIsoClass F | c.frobeniusTrace = t ∧ c.HasFullNTorsion n}.ncard

/-- Unfolding identity for `ellipticTorsionIsoClassCount`. -/
public theorem ellipticTorsionIsoClassCount_def (F : Type*) [Field F] [Finite F] [DecidableEq F]
    (n : ℕ) (t : ℤ) :
    ellipticTorsionIsoClassCount F n t =
      {c : EllipticIsoClass F | c.frobeniusTrace = t ∧ c.HasFullNTorsion n}.ncard := by rfl

/-- At `n = 1`, `ellipticTorsionIsoClassCount F 1 t` equals `ellipticIsoClassCount F t`. -/
@[simp, grind =]
public theorem ellipticTorsionIsoClassCount_one (F : Type*) [Field F] [Finite F] [DecidableEq F]
    (t : ℤ) :
    ellipticTorsionIsoClassCount F 1 t = ellipticIsoClassCount F t := by
  simp [ellipticTorsionIsoClassCount_def, ellipticIsoClassCount_def]

/-- Monotonicity `ellipticTorsionIsoClassCount F n t ≤ ellipticIsoClassCount F t`. -/
public theorem ellipticTorsionIsoClassCount_le_ellipticIsoClassCount (F : Type*) [Field F]
    [Finite F] [DecidableEq F] (n : ℕ) (t : ℤ) :
    ellipticTorsionIsoClassCount F n t ≤ ellipticIsoClassCount F t := by
  have : Finite (EllipticIsoClass F) := finite_ellipticIsoClass F
  exact Set.ncard_le_ncard (fun _ h ↦ h.1) (Set.toFinite _)

/-- **Hasse-bound sharpness:** whenever `4 |F| < t²`, no elliptic curve over `F` has
Frobenius trace `t`, so `ellipticIsoClassCount F t = 0`. -/
public theorem ellipticIsoClassCount_eq_zero_of_four_mul_card_lt_sq (F : Type*) [Field F]
    [Finite F] {t : ℤ} (ht : 4 * (Nat.card F : ℤ) < t ^ 2) :
    ellipticIsoClassCount F t = 0 := by
  rw [ellipticIsoClassCount_def, show {c : EllipticIsoClass F | c.frobeniusTrace = t} = ∅ by
    ext c; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    refine Quotient.inductionOn c fun E heq ↦ ?_
    have hhasse := E.1.frobeniusTrace_sq_le_four_mul_card
    rw [EllipticIsoClass.frobeniusTrace_mk] at heq; rw [heq] at hhasse; omega, Set.ncard_empty]

/-- Kronecker's unweighted class number `K(N) = #(TauCeti.reducedForms N)`. -/
public def kroneckerClassNumber (N : ℕ) : ℕ := (TauCeti.reducedForms N).card

/-- Unfolding identity for `kroneckerClassNumber`. -/
public theorem kroneckerClassNumber_def (N : ℕ) :
    kroneckerClassNumber N = (TauCeti.reducedForms N).card := by rfl

/-- At `N = 0`, `kroneckerClassNumber 0` vanishes. -/
@[simp, grind =]
public theorem kroneckerClassNumber_zero : kroneckerClassNumber 0 = 0 := by rfl

/-- Whenever `N ≠ 0` is not of the form `3 f²` or `4 f²` (`f ≥ 1`), the orbifold Hurwitz class
number `hurwitzClassNumber N` coincides with Kronecker's unweighted class number
`kroneckerClassNumber N`. -/
public theorem hurwitzClassNumber_eq_kroneckerClassNumber {N : ℕ} (hN : N ≠ 0)
    (hno3 : ∀ f : ℕ, 1 ≤ f → N ≠ 3 * f ^ 2) (hno4 : ∀ f : ℕ, 1 ≤ f → N ≠ 4 * f ^ 2) :
    hurwitzClassNumber N = (kroneckerClassNumber N : ℚ) := by
  rw [hurwitzClassNumber_of_ne_zero hN, kroneckerClassNumber_def]
  have hw1 : ∀ Q ∈ reducedForms N, reducedFormWeight Q = 1 := by
    intro Q hQ
    obtain ⟨hdisc, _⟩ := (mem_reducedForms hN).mp hQ
    have ha_pos : 0 < Q.a := a_pos_of_mem_reducedForms hQ
    refine reducedFormWeight_eq_one ?_ ?_
    · rintro ⟨hb0, hac⟩
      have hd : Q.discrim = -4 * Q.a ^ 2 := by
        rw [BinaryQuadraticForm.discrim_def, discrim, hb0, hac]; ring
      have hN4 : (N : ℤ) = 4 * (Q.a.toNat : ℤ) ^ 2 := by rw [Int.toNat_of_nonneg ha_pos.le]; omega
      exact hno4 Q.a.toNat (by omega) (by exact_mod_cast hN4)
    · rintro ⟨hab, hbc⟩
      have hd : Q.discrim = -3 * Q.a ^ 2 := by
        rw [BinaryQuadraticForm.discrim_def, discrim, ← hab, ← hbc, ← hab]; ring
      have hN3 : (N : ℤ) = 3 * (Q.a.toNat : ℤ) ^ 2 := by rw [Int.toNat_of_nonneg ha_pos.le]; omega
      exact hno3 Q.a.toNat (by omega) (by exact_mod_cast hN3)
  rw [Finset.sum_congr rfl hw1, Finset.sum_const, nsmul_eq_mul, mul_one]

end EllipticIsoClassesAndKronecker

/-! ### 4. Concrete Witnesses and Sharpness Counterexamples for Schoof Counts -/

section SchoofWitnesses

private def witnessCurveF3A : WeierstrassCurve (ZMod 3) := ⟨0, 0, 0, -1, 0⟩

private def witnessCurveF3B : WeierstrassCurve (ZMod 3) := ⟨0, 0, 0, -1, 1⟩

private def toKleinFourF3A : witnessCurveF3A.toAffine.Point → ZMod 2 × ZMod 2
  | 0 => 0
  | .some x _ _ => if x = 0 then (1, 0) else if x = 1 then (0, 1) else (1, 1)

private lemma witnessCurveF3A_y_eq_zero {x y : ZMod 3}
    (h : witnessCurveF3A.toAffine.Nonsingular x y) : y = 0 := by
  have hall : ∀ a b : ZMod 3, a ^ 2 + 0 * b * a + 0 * a = b ^ 3 + 0 * b ^ 2 + (-1) * b + 0 →
      a = 0 := by decide
  exact hall y x ((witnessCurveF3A.toAffine.equation_iff x y).mp h.1)

private lemma toKleinFourF3A_map_add (P Q : witnessCurveF3A.toAffine.Point) :
    toKleinFourF3A (P + Q) = toKleinFourF3A P + toKleinFourF3A Q := by
  rcases P with _ | @⟨x₁, y₁, h₁⟩
  · exact (zero_add (toKleinFourF3A Q)).symm
  · rcases Q with _ | @⟨x₂, y₂, h₂⟩
    · exact (add_zero _).symm
    · have hy₁ := witnessCurveF3A_y_eq_zero h₁
      have hy₂ := witnessCurveF3A_y_eq_zero h₂
      subst hy₁ hy₂
      by_cases hx : x₁ = x₂
      · subst hx
        have hneg : (0 : ZMod 3) = witnessCurveF3A.toAffine.negY x₁ 0 := by
          dsimp [WeierstrassCurve.Affine.negY, witnessCurveF3A]; ring
        rw [WeierstrassCurve.Affine.Point.add_self_of_Y_eq hneg]
        have hdiag : ∀ a : ZMod 3, (0 : ZMod 2 × ZMod 2) =
            (if a = 0 then ((1 : ZMod 2), (0 : ZMod 2)) else if a = 1 then (0, 1) else (1, 1)) +
            (if a = 0 then (1, 0) else if a = 1 then (0, 1) else (1, 1)) := by decide
        exact hdiag x₁
      · rw [WeierstrassCurve.Affine.Point.add_some (fun h ↦ hx h.1)]
        have haddX :
            witnessCurveF3A.toAffine.addX x₁ x₂ (witnessCurveF3A.toAffine.slope x₁ x₂ 0 0) =
              -x₁ - x₂ := by
          rw [WeierstrassCurve.Affine.slope_of_X_ne hx]
          simp [WeierstrassCurve.Affine.addX, witnessCurveF3A]
        simp only [toKleinFourF3A, haddX]
        have hoff : ∀ a b : ZMod 3, a ≠ b →
            (if -a - b = 0 then ((1 : ZMod 2), (0 : ZMod 2))
             else if -a - b = 1 then (0, 1) else (1, 1)) =
            (if a = 0 then (1, 0) else if a = 1 then (0, 1) else (1, 1)) +
            (if b = 0 then (1, 0) else if b = 1 then (0, 1) else (1, 1)) := by decide
        exact hoff x₁ x₂ hx

private lemma witnessCurveF3A_isElliptic : witnessCurveF3A.IsElliptic :=
  ⟨isUnit_iff_ne_zero.mpr (by decide)⟩

private lemma witnessCurveF3B_isElliptic : witnessCurveF3B.IsElliptic :=
  ⟨isUnit_iff_ne_zero.mpr (by decide)⟩

private lemma witnessCurveF3_pointCount (c : ZMod 3) (k : ℕ)
    (hk : (Finset.univ.filter fun p : ZMod 3 × ZMod 3 ↦
      p.2 ^ 2 + 0 * p.1 * p.2 + 0 * p.2 = p.1 ^ 3 + 0 * p.1 ^ 2 + (-1) * p.1 + c).card = k) :
    (WeierstrassCurve.mk (0 : ZMod 3) 0 0 (-1) c).pointCount = k + 1 := by
  classical
  rw [WeierstrassCurve.pointCount_def, Nat.card_eq_fintype_card, Fintype.card_subtype]
  congr 1; refine Eq.trans ?_ hk
  congr 1; ext p; simp [WeierstrassCurve.Affine.equation_iff]

private lemma witnessCurveF3A_pointCount : witnessCurveF3A.pointCount = 4 :=
  witnessCurveF3_pointCount 0 3 (by decide)

private lemma witnessCurveF3B_pointCount : witnessCurveF3B.pointCount = 7 :=
  witnessCurveF3_pointCount 1 6 (by decide)

private lemma witnessCurveF3A_frobeniusTrace : witnessCurveF3A.frobeniusTrace = 0 := by
  rw [WeierstrassCurve.frobeniusTrace_def, Nat.card_zmod, witnessCurveF3A_pointCount]; norm_num

private lemma witnessCurveF3B_frobeniusTrace : witnessCurveF3B.frobeniusTrace = -3 := by
  rw [WeierstrassCurve.frobeniusTrace_def, Nat.card_zmod, witnessCurveF3B_pointCount]; norm_num

private lemma witnessCurveF3A_nonsingular_zero (x : ZMod 3) :
    witnessCurveF3A.toAffine.Nonsingular x 0 := by
  rw [← WeierstrassCurve.Affine.equation_iff_nonsingular_of_Δ_ne_zero
    witnessCurveF3A_isElliptic.1.ne_zero, WeierstrassCurve.Affine.equation_iff]
  exact (by decide : ∀ a : ZMod 3,
    (0 : ZMod 3) ^ 2 + 0 * a * 0 + 0 * 0 = a ^ 3 + 0 * a ^ 2 + (-1) * a + 0) x

private lemma sq_le_natCard_point_of_hasFullNTorsion {F : Type*} [Field F] [Finite F]
    [DecidableEq F] {E : EllipticCurveOver F} {n : ℕ}
    (htors : EllipticIsoClass.HasFullNTorsion n (Quotient.mk (ellipticIsoSetoid F) E)) :
    n ^ 2 ≤ Nat.card E.1.toAffine.Point := by
  obtain ⟨φ⟩ := (EllipticIsoClass.hasFullNTorsion_mk_iff n E).mp htors
  have : E.1.IsElliptic := E.2
  have : Finite (WithZero {xy : F × F // E.1.toAffine.Equation xy.1 xy.2}) :=
    inferInstanceAs (Finite (Option {xy : F × F // E.1.toAffine.Equation xy.1 xy.2}))
  have : Finite E.1.toAffine.Point := Finite.of_equiv _ E.1.toAffine.pointEquiv.symm
  have hcard : Nat.card (AddSubgroup.torsionBy E.1.toAffine.Point (n : ℤ)) = n ^ 2 := by
    rw [Nat.card_congr φ.toEquiv, Nat.card_prod, Nat.card_zmod, sq]
  exact hcard ▸ Nat.card_le_card_of_injective Subtype.val Subtype.val_injective

/-- **Positive witness over `ZMod 3`:**
`EllipticIsoClass (ZMod 3)` is nontrivial, and `y² = x³ - x` over `ZMod 3` has `frobeniusTrace = 0`
and full `2`-torsion `E(𝔽₃)[2] ≃+ (ZMod 2)²`. -/
public theorem exists_nontrivial_hasFullNTorsion :
    ∃ (_ : Nontrivial (EllipticIsoClass (ZMod 3))) (c : EllipticIsoClass (ZMod 3)),
      c.frobeniusTrace = 0 ∧ c.HasFullNTorsion 2 := by
  let E₁ : EllipticCurveOver (ZMod 3) := ⟨witnessCurveF3A, witnessCurveF3A_isElliptic⟩
  let E₂ : EllipticCurveOver (ZMod 3) := ⟨witnessCurveF3B, witnessCurveF3B_isElliptic⟩
  let c₁ : EllipticIsoClass (ZMod 3) := Quotient.mk (ellipticIsoSetoid (ZMod 3)) E₁
  let c₂ : EllipticIsoClass (ZMod 3) := Quotient.mk (ellipticIsoSetoid (ZMod 3)) E₂
  have hne : c₁ ≠ c₂ := fun heq ↦ by
    have htr := congrArg EllipticIsoClass.frobeniusTrace heq
    rw [EllipticIsoClass.frobeniusTrace_mk, EllipticIsoClass.frobeniusTrace_mk,
      witnessCurveF3A_frobeniusTrace, witnessCurveF3B_frobeniusTrace] at htr
    omega
  have hbij : Function.Bijective toKleinFourF3A := by
    refine ⟨?_, ?_⟩
    · rintro (_ | ⟨x₁, y₁, h₁⟩) (_ | ⟨x₂, y₂, h₂⟩) h
      · rfl
      · exact False.elim ((by decide : ∀ x : ZMod 3, (0 : ZMod 2 × ZMod 2) ≠
          (if x = 0 then (1, 0) else if x = 1 then (0, 1) else (1, 1))) x₂ h)
      · exact False.elim ((by decide : ∀ x : ZMod 3,
          (if x = 0 then ((1 : ZMod 2), (0 : ZMod 2)) else if x = 1 then (0, 1) else (1, 1)) ≠
            0) x₁ h)
      · have hy₁ := witnessCurveF3A_y_eq_zero h₁; have hy₂ := witnessCurveF3A_y_eq_zero h₂
        subst hy₁ hy₂
        have hx : x₁ = x₂ := (by decide : ∀ a b : ZMod 3,
          (if a = 0 then ((1 : ZMod 2), (0 : ZMod 2)) else if a = 1 then (0, 1) else (1, 1)) =
          (if b = 0 then (1, 0) else if b = 1 then (0, 1) else (1, 1)) → a = b) x₁ x₂ h
        subst hx; rfl
    · rintro ⟨a, b⟩; fin_cases a <;> fin_cases b
      · exact ⟨0, rfl⟩
      · exact ⟨.some 1 0 (witnessCurveF3A_nonsingular_zero 1), by decide⟩
      · exact ⟨.some 0 0 (witnessCurveF3A_nonsingular_zero 0), by decide⟩
      · exact ⟨.some 2 0 (witnessCurveF3A_nonsingular_zero 2), by decide⟩
  let hom : witnessCurveF3A.toAffine.Point →+ (ZMod 2 × ZMod 2) :=
    { toFun := toKleinFourF3A, map_zero' := rfl, map_add' := toKleinFourF3A_map_add }
  let e : witnessCurveF3A.toAffine.Point ≃+ (ZMod 2 × ZMod 2) := AddEquiv.ofBijective hom hbij
  have h2tors : ∀ P : witnessCurveF3A.toAffine.Point,
      P ∈ AddSubgroup.torsionBy witnessCurveF3A.toAffine.Point ((2 : ℕ) : ℤ) := fun P ↦ by
    rw [AddSubgroup.torsionBy.nsmul_iff]; refine e.injective ?_
    rw [map_nsmul, map_zero]; exact (by decide : ∀ q : ZMod 2 × ZMod 2, 2 • q = 0) (e P)
  let subEquiv :
      AddSubgroup.torsionBy witnessCurveF3A.toAffine.Point ((2 : ℕ) : ℤ) ≃+
        witnessCurveF3A.toAffine.Point :=
    { toFun := Subtype.val, invFun := fun P ↦ ⟨P, h2tors P⟩,
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl, map_add' := fun _ _ ↦ rfl }
  exact ⟨⟨⟨c₁, c₂, hne⟩⟩, c₁, witnessCurveF3A_frobeniusTrace,
    (EllipticIsoClass.hasFullNTorsion_mk_iff 2 E₁).mpr ⟨subEquiv.trans e⟩⟩

/-- **Negative torsion witness over `ZMod 3`:**
`y² = x³ - x` over `ZMod 3` has `|E(𝔽₃)| = 4 < 9`, so `E(𝔽₃)[3]` is not isomorphic to
`(ZMod 3)²`. -/
public theorem exists_not_hasFullNTorsion :
    ∃ c : EllipticIsoClass (ZMod 3), ¬ c.HasFullNTorsion 3 := by
  let E₁ : EllipticCurveOver (ZMod 3) := ⟨witnessCurveF3A, witnessCurveF3A_isElliptic⟩
  refine ⟨Quotient.mk (ellipticIsoSetoid (ZMod 3)) E₁, fun htors ↦ ?_⟩
  have hle := sq_le_natCard_point_of_hasFullNTorsion htors
  have : E₁.1.IsElliptic := E₁.2
  have hpts : Nat.card E₁.1.toAffine.Point = 4 := by
    rw [← WeierstrassCurve.pointCount_eq_card_point]; exact witnessCurveF3A_pointCount
  omega

/-- **Congruence sharpness for Schoof's torsion count:**
at `p = 7`, `n = 3`, `t = 1`, every hypothesis of
`ellipticTorsionIsoClassCount_eq_kroneckerClassNumber` holds except `3² ∣ 1 - (7 + 1)`, and
`ellipticTorsionIsoClassCount (ZMod 7) 3 1 = 0 ≠ 1 =`
`kroneckerClassNumber ((4 * 7 - 1²) / 3²).toNat`. -/
public theorem ellipticTorsionIsoClassCount_zmod_three_one_ne_kronecker {p : ℕ} [Fact p.Prime]
    (hp : p = 7) :
    ellipticTorsionIsoClassCount (ZMod p) 3 1 ≠
      kroneckerClassNumber ((4 * (Fintype.card (ZMod p) : ℤ) - 1 ^ 2) / (3 : ℤ) ^ 2).toNat := by
  subst hp
  have hzero : ellipticTorsionIsoClassCount (ZMod 7) 3 1 = 0 := by
    rw [ellipticTorsionIsoClassCount_def,
      show {c : EllipticIsoClass (ZMod 7) | c.frobeniusTrace = 1 ∧ c.HasFullNTorsion 3} = ∅ by
        ext c; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        refine Quotient.inductionOn c fun E ⟨htr, htors⟩ ↦ ?_
        have hle := sq_le_natCard_point_of_hasFullNTorsion htors
        have : E.1.IsElliptic := E.2
        rw [EllipticIsoClass.frobeniusTrace_mk, WeierstrassCurve.frobeniusTrace_eq_card_point,
          Nat.card_zmod] at htr
        omega, Set.ncard_empty]
  have hkr :
      kroneckerClassNumber ((4 * (Fintype.card (ZMod 7) : ℤ) - 1 ^ 2) / (3 : ℤ) ^ 2).toNat = 1 := by
    have h3 : ((4 * ((7 : ℕ) : ℤ) - 1 ^ 2) / (3 : ℤ) ^ 2).toNat = 3 := by decide
    rw [ZMod.card 7, h3, kroneckerClassNumber_def]; decide +kernel
  omega

end SchoofWitnesses

/-! ### 5. Rademacher, Petersson, and Schoof Counting Theorems and Corollaries -/

section RademacherPeterssonSchoofTheorems

private def burnsideIsoClassEquiv (F : Type*) [Field F] :
    BurnsideMass.IsoClass F ≃ EllipticIsoClass F where
  toFun := Quotient.lift (fun E ↦ Quotient.mk (ellipticIsoSetoid F) E)
    fun _ _ h ↦ Quotient.sound h
  invFun := Quotient.lift (fun E ↦ Quotient.mk (BurnsideMass.isoSetoid F) E)
    fun _ _ h ↦ Quotient.sound h
  left_inv := fun c ↦ Quotient.inductionOn c fun _ ↦ rfl
  right_inv := fun c ↦ Quotient.inductionOn c fun _ ↦ rfl

private lemma burnsideIsoClassEquiv_frobeniusTrace {F : Type*} [Field F] [Finite F]
    (c : BurnsideMass.IsoClass F) :
    (burnsideIsoClassEquiv F c).frobeniusTrace = c.frobeniusTrace :=
  Quotient.inductionOn c fun E ↦ by
    change EllipticIsoClass.frobeniusTrace (Quotient.mk (ellipticIsoSetoid F) E) =
      BurnsideMass.IsoClass.frobeniusTrace (Quotient.mk (BurnsideMass.isoSetoid F) E)
    rw [EllipticIsoClass.frobeniusTrace_mk, BurnsideMass.IsoClass.frobeniusTrace_mk]

private lemma burnsideIsoClassEquiv_hasFullNTorsion {F : Type*} [Field F] [DecidableEq F]
    (n : ℕ) (c : BurnsideMass.IsoClass F) :
    (burnsideIsoClassEquiv F c).HasFullNTorsion n ↔ SchoofCount.hasFullNTorsion n c := by
  refine Quotient.inductionOn c fun E ↦ ?_
  change EllipticIsoClass.HasFullNTorsion n (Quotient.mk (ellipticIsoSetoid F) E) ↔
    SchoofCount.hasFullNTorsion n (Quotient.mk (BurnsideMass.isoSetoid F) E)
  rw [EllipticIsoClass.hasFullNTorsion_mk_iff, SchoofCount.hasFullNTorsion_mk_iff]

private lemma ncard_congr_equiv {α β : Type*} (e : α ≃ β) (s : Set α) (t : Set β)
    (h : ∀ x, x ∈ s ↔ e x ∈ t) : t.ncard = s.ncard := by
  have himg : e '' s = t := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩; exact (h x).mp hx
    · intro hy
      exact ⟨e.symm y, (h (e.symm y)).mpr (by simpa only [Equiv.apply_symm_apply] using hy),
        e.apply_symm_apply y⟩
  rw [← himg, Set.ncard_image_of_injective _ e.injective]

/-- **Rademacher's `1 / Δ(q)` expansion** (Rademacher 1939; Rademacher–Zuckerman 1938):
for every `n ≥ 1`, `inverseDeltaCoeff n` is the sum of the Kloosterman–Bessel series
`rademacherInverseDeltaTerm n`. -/
public theorem hasSum_rademacherInverseDeltaTerm {n : ℕ} (hn : 1 ≤ n) :
    HasSum (rademacherInverseDeltaTerm n) (inverseDeltaCoeff n) := by
  have hinv : deltaDivQInv = PowerSeries.mk RademacherProof.invDeltaCoeffTaylor := by
    have h1 : deltaDivQ * PowerSeries.mk RademacherProof.invDeltaCoeffTaylor = 1 := by
      simpa only [deltaDivQ_def] using RademacherProof.powerSeries_mul_invDeltaCoeffTaylor_eq_one
    calc deltaDivQInv = deltaDivQInv * 1 := (mul_one _).symm
      _ = deltaDivQInv * (deltaDivQ * PowerSeries.mk RademacherProof.invDeltaCoeffTaylor) := by
            rw [h1]
      _ = (deltaDivQ * deltaDivQInv) * PowerSeries.mk RademacherProof.invDeltaCoeffTaylor := by
            ring
      _ = PowerSeries.mk RademacherProof.invDeltaCoeffTaylor := by
            rw [deltaDivQ_mul_deltaDivQInv, one_mul]
  have hcoeff : inverseDeltaCoeff n = RademacherProof.invDeltaCoeffTaylor (n + 1) := by
    rw [inverseDeltaCoeff_def, hinv, PowerSeries.coeff_mk]
  have hsum := (summable_rademacherInverseDeltaTerm n).hasSum
  have htend1 := hsum.tendsto_sum_nat
  have htend2 : Filter.Tendsto
      (fun N : ℕ ↦ ∑ c ∈ Finset.range N, rademacherInverseDeltaTerm n c)
      Filter.atTop (nhds (RademacherProof.invDeltaCoeffTaylor (n + 1))) := by
    simpa only [rademacherInverseDeltaTerm_def] using
      RademacherProof.tendsto_sum_rademacherInverseDeltaTerm hn
  rw [hcoeff, ← tendsto_nhds_unique htend1 htend2]
  exact hsum

/-- Topological `tsum` form of Rademacher's `1 / Δ(q)` expansion for `n ≥ 1`. -/
public theorem inverseDeltaCoeff_eq_tsum {n : ℕ} (hn : 1 ≤ n) :
    inverseDeltaCoeff n = ∑' c : ℕ, rademacherInverseDeltaTerm n c :=
  (hasSum_rademacherInverseDeltaTerm hn).tsum_eq.symm

/-- **Petersson's `τ(n)` expansion** (Petersson 1932, *Acta Math.* 58, 169–215):
there exists a positive real constant `β > 0` such that `HasSum (peterssonTauTerm 1) (β - 1)`
and, for every `n ≥ 2`, `τ(n)` is the sum of `peterssonTauTerm n c / β`. -/
public theorem exists_hasSum_peterssonTauTerm :
    ∃ β : ℝ, 0 < β ∧
      HasSum (peterssonTauTerm 1) ((β : ℂ) - 1) ∧
      ∀ {n : ℕ}, 2 ≤ n →
        HasSum (fun c ↦ peterssonTauTerm n c / (β : ℂ))
          ((UpperHalfPlane.qExpansion 1 _root_.ModularForm.discriminant).coeff n) := by
  obtain ⟨β, hβ, h1, h2⟩ := PeterssonProof.petersson_tau_expansion
  refine ⟨β, hβ, ?_, fun {n} hn ↦ ?_⟩
  · exact (funext (peterssonTauTerm_def 1)).symm ▸ h1
  · simpa only [peterssonTauTerm_def] using h2 hn

/-- Topological `tsum` ratio identity for Ramanujan's `τ(n)` (`n ≥ 2`) from Petersson's
Poincaré-series expansion. -/
public theorem qExpansion_discriminant_coeff_eq_tsum_peterssonTauTerm {n : ℕ} (hn : 2 ≤ n) :
    (UpperHalfPlane.qExpansion 1 _root_.ModularForm.discriminant).coeff n =
      (∑' c : ℕ, peterssonTauTerm n c) / (1 + ∑' c : ℕ, peterssonTauTerm 1 c) := by
  obtain ⟨β, _, h1, h2⟩ := exists_hasSum_peterssonTauTerm
  have hβeq : 1 + ∑' c : ℕ, peterssonTauTerm 1 c = (β : ℂ) := by rw [h1.tsum_eq]; ring
  rw [hβeq, ← ((summable_peterssonTauTerm n).hasSum.div_const (β : ℂ)).unique (h2 hn)]

/-- **Schoof's isomorphism-class counting theorem** (Schoof 1987, *J. Combin. Theory Ser. A* 46,
Theorem 4.6): for any finite field `F` of prime characteristic `p = ringChar F` and Frobenius trace
`t` with `t² < 4 |F|` (either ordinary `p ∤ t`, or `t = 0` with non-square `|F|`),
`ellipticIsoClassCount F t` equals `kroneckerClassNumber (4p)` if `t = 0` and
`kroneckerClassNumber (4 |F| - t²)` otherwise. -/
public theorem ellipticIsoClassCount_eq_kroneckerClassNumber.{u} {F : Type u} [Field F] [Fintype F]
    (hp : (ringChar F).Prime) {t : ℤ} (ht : t ^ 2 < 4 * (Fintype.card F : ℤ))
    (hcase : ¬ (ringChar F : ℤ) ∣ t ∨ (t = 0 ∧ ¬ IsSquare (Fintype.card F))) :
    ellipticIsoClassCount F t =
      if t = 0 then kroneckerClassNumber (4 * ringChar F)
      else kroneckerClassNumber (4 * (Fintype.card F : ℤ) - t ^ 2).toNat := by
  rw [ellipticIsoClassCount_def]
  rw [ncard_congr_equiv (burnsideIsoClassEquiv F)
    {c : BurnsideMass.IsoClass F | c.frobeniusTrace = t}
    {c : EllipticIsoClass F | c.frobeniusTrace = t}
    (fun c ↦ by simp only [Set.mem_ofPred_eq, burnsideIsoClassEquiv_frobeniusTrace])]
  simpa only [kroneckerClassNumber_def] using SchoofCount.schoof_isoClassCount hp ht hcase

/-- **Schoof's full-`n`-torsion isomorphism-class counting theorem** (Schoof 1987, *J. Combin.
Theory Ser. A* 46, Theorem 4.9): for odd `n ≥ 1`, ordinary trace `t` with `t² ≤ 4 |F|`,
`n ∣ |F| - 1`, and `n² ∣ t - (|F| + 1)`, `ellipticTorsionIsoClassCount F n t` equals
`kroneckerClassNumber ((4 |F| - t²) / n²)`. -/
public theorem ellipticTorsionIsoClassCount_eq_kroneckerClassNumber.{u} {F : Type u} [Field F]
    [Fintype F] [DecidableEq F] (hp : (ringChar F).Prime) {n : ℕ} (hn1 : 1 ≤ n)
    (_hn_odd : Odd n) {t : ℤ} (ht_le : t ^ 2 ≤ 4 * (Fintype.card F : ℤ))
    (hord : ¬ (ringChar F : ℤ) ∣ t) (hnq : (n : ℤ) ∣ (Fintype.card F : ℤ) - 1)
    (hnt : (n : ℤ) ^ 2 ∣ t - ((Fintype.card F : ℤ) + 1)) :
    ellipticTorsionIsoClassCount F n t =
      kroneckerClassNumber ((4 * (Fintype.card F : ℤ) - t ^ 2) / (n : ℤ) ^ 2).toNat := by
  rw [ellipticTorsionIsoClassCount_def]
  rw [ncard_congr_equiv (burnsideIsoClassEquiv F)
    {c : BurnsideMass.IsoClass F | c.frobeniusTrace = t ∧ SchoofCount.hasFullNTorsion n c}
    {c : EllipticIsoClass F | c.frobeniusTrace = t ∧ c.HasFullNTorsion n}
    (fun c ↦ by
      simp only [Set.mem_ofPred_eq, burnsideIsoClassEquiv_frobeniusTrace,
        burnsideIsoClassEquiv_hasFullNTorsion])]
  simpa only [kroneckerClassNumber_def] using
    SchoofCount.schoof_torsionIsoClassCount hp hn1 ht_le hord hnq hnt

/-- Supersingular trace-`0` class count `K(4p)` over any finite field `F` of prime characteristic
`p` with non-square cardinality. -/
public theorem ellipticIsoClassCount_zero_eq_kroneckerClassNumber.{u} {F : Type u} [Field F]
    [Fintype F] (hp : (ringChar F).Prime) (hnsq : ¬ IsSquare (Fintype.card F)) :
    ellipticIsoClassCount F 0 = kroneckerClassNumber (4 * ringChar F) := by
  have hlt : (0 : ℤ) ^ 2 < 4 * (Fintype.card F : ℤ) := by
    have := Fintype.card_pos (α := F); omega
  have h := ellipticIsoClassCount_eq_kroneckerClassNumber hp hlt (Or.inr ⟨rfl, hnsq⟩)
  rwa [ite_eq_left rfl] at h

/-- Supersingular trace-`0` class count `K(4p)` over `ZMod p` for every prime `p`. -/
public theorem ellipticIsoClassCount_zmod_zero_eq_kroneckerClassNumber {p : ℕ} [Fact p.Prime] :
    ellipticIsoClassCount (ZMod p) 0 = kroneckerClassNumber (4 * p) := by
  have hp : p.Prime := Fact.out
  have hchar : (ringChar (ZMod p)).Prime := by rw [ZMod.ringChar_zmod_n]; exact hp
  have hnsq : ¬ IsSquare (Fintype.card (ZMod p)) := by rw [ZMod.card p]; exact hp.not_isSquare
  have h := ellipticIsoClassCount_zero_eq_kroneckerClassNumber hchar hnsq
  rwa [ZMod.ringChar_zmod_n] at h

/-- Supersingular trace-`0` class count `H(4p)` over `ZMod p` for every prime `p ≥ 5`. -/
public theorem ellipticIsoClassCount_zmod_zero_eq_hurwitzClassNumber {p : ℕ} [Fact p.Prime]
    (hp5 : 5 ≤ p) :
    (ellipticIsoClassCount (ZMod p) 0 : ℚ) = hurwitzClassNumber (4 * p) := by
  have hp : p.Prime := Fact.out
  rw [ellipticIsoClassCount_zmod_zero_eq_kroneckerClassNumber,
    hurwitzClassNumber_eq_kroneckerClassNumber]
  · omega
  · intro f _ heq
    have hdvd : p ∣ 3 * f ^ 2 := ⟨4, by linarith⟩
    rcases hp.dvd_mul.mp hdvd with hp3 | hpf2
    · have := Nat.le_of_dvd (by decide) hp3; omega
    · obtain ⟨k, rfl⟩ := hp.dvd_of_dvd_pow hpf2
      have hk0 : k = 0 := by nlinarith
      subst hk0
      rw [mul_zero, zero_pow two_ne_zero, mul_zero] at heq
      omega
  · intro f _ heq
    exact hp.not_isSquare ⟨f, by nlinarith⟩

end RademacherPeterssonSchoofTheorems

end PaperLib
