/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.ODE.Observability
public import Mathlib.Algebra.Algebra.Spectrum.Basic

import PaperLib.Analysis.ODE.HurwitzISS
import PaperLib.Analysis.ODE.QuarticRouthHurwitz
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Polynomial.Order
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Topology.Order.IntermediateValue

/-!
# Proper MIMO Rational Transfer Matrices, State-Space Bridge, and GMH Criterion

Finite-dimensional continuous-time multivariable integral-control theory: proper open-loop stable
rational MIMO transfer matrices, state-space realizations and asymptotic disturbance-rejection
tracking, the Grosdidier–Morari–Holt (GMH) eigenvalue criterion, Koppel's determinant corollary,
and imaginary-axis boundary sharpness.

## Main declarations

* `PaperLib.Dynamics.ProperRationalTransfer`, `IsProper`, `IsOpenLoopStable`, `eval`, `dcGain`,
  `closedLoopPoly`, `IsIntegralControllable`, `eval_zero`, `closedLoopPoly_monic`,
  `closedLoopPoly_natDegree`, `isUnit_det_dcGain_of_closedLoopPoly_stable`,
  `isIntegralControllable_iff_stable`.
* `PaperLib.Matrix.integralClosedLoopMatrix`, `ofStateSpace`, `isProper_ofStateSpace`,
  `isOpenLoopStable_ofStateSpace`, `eval_ofStateSpace`, `dcGain_ofStateSpace`,
  `denom_pow_mul_charpoly_integralClosedLoopMatrix`, `det_dcGain_ofStateSpace_ne_zero`,
  `PaperLib.Matrix.isHurwitzStable_integralClosedLoopMatrix_iff`,
  `exists_tracking_gain_ofStateSpace`,
  `PaperLib.Matrix.tendsto_trackingError_of_isHurwitzStable_integralClosedLoop`.
* `PaperLib.Matrix.isHurwitzStable_neg_iff_forall_charpoly_pos`,
  `PaperLib.Matrix.isHurwitzStable_neg_iff_forall_spectrum_pos`,
  `PaperLib.Matrix.pos_det_of_neg_isHurwitzStable`, `pos_det_dcGain_of_neg_isHurwitzStable`,
  `isIntegralControllable_of_neg_dcGain_isHurwitzStable`,
  `exists_pos_re_root_closedLoopPoly_of_neg_re_charpoly`,
  `not_isIntegralControllable_of_exists_neg_re_charpoly`,
  `exists_pos_re_root_closedLoopPoly_of_neg_re_spectrum`,
  `not_isIntegralControllable_of_exists_neg_re_spectrum`.
* `PaperLib.Dynamics.exists_isIntegralControllable_and_not_of_imagAxis_dcGain`.

## References

* R. A. Horn and C. R. Johnson, *Matrix Analysis*, Cambridge Univ. Press, 1985,
  `doi:10.1017/cbo9780511810817`.
* R. A. Horn and C. R. Johnson, *Topics in Matrix Analysis*, Cambridge Univ. Press, 1991,
  `doi:10.1017/cbo9780511840371`.
* C. R. Johnson and H. M. Shapiro, *Mathematical Aspects of the Relative Gain Array*, SIAM J.
  Algebraic Discrete Methods **7** (1986), 627–644, `doi:10.1137/0607069`.
* M. Marden, *Geometry of Polynomials*, Math. Surveys Monogr., AMS, 1949, `doi:10.1090/surv/003`.
* S. Boyd, L. El Ghaoui, E. Feron, and V. Balakrishnan, *Linear Matrix Inequalities in System and
  Control Theory*, SIAM, 1994, `doi:10.1137/1.9781611970777`.
* G.-R. Duan and H.-H. Yu, *LMIs in Control Systems*, CRC Press, 2013, `doi:10.1201/b15060`.
-/

public section

open Filter _root_.Matrix _root_.Polynomial Set Topology
open scoped _root_.Matrix Topology

/-! ### 1. Proper Open-Loop Stable Rational MIMO Transfer Matrices -/

namespace PaperLib.Dynamics

/-- A rational square MIMO transfer matrix `H(s) = denom(s)⁻¹ • numer(s)` represented by a common
scalar real denominator polynomial `denom : ℝ[X]` and an `n × n` real polynomial numerator matrix
`numer : Matrix n n ℝ[X]`. -/
@[ext] structure ProperRationalTransfer (n : Type*) where
  /-- Common scalar denominator polynomial `D(s) ∈ ℝ[X]`. -/
  denom : ℝ[X]
  /-- Matrix of numerator polynomials `N(s) ∈ M_{n × n}(ℝ[X])`. -/
  numer : Matrix n n ℝ[X]

namespace ProperRationalTransfer
section BasicDefs
variable {n : Type*}

private lemma aeval_ofReal (p : ℝ[X]) (x : ℝ) :
    Polynomial.aeval (x : ℂ) p = ((p.eval x : ℝ) : ℂ) := by
  simpa [Polynomial.aeval_def, Polynomial.eval₂_id] using
    (Polynomial.hom_eval₂ p (RingHom.id ℝ) (algebraMap ℝ ℂ) x).symm

private lemma aeval_charpoly_eq {m : Type*} [Fintype m] [DecidableEq m]
    (M : Matrix m m ℝ) (s : ℂ) :
    Polynomial.aeval s M.charpoly = (s • (1 : Matrix m m ℂ) - M.map Complex.ofRealHom).det := by
  have hsc : s • (1 : Matrix m m ℂ) = Matrix.scalar m s := by
    ext i j; by_cases hij : i = j <;> simp [hij, Matrix.scalar_apply]
  rw [show M.map Complex.ofRealHom = M.map (algebraMap ℝ ℂ) from rfl, hsc,
    ← Matrix.eval_charpoly, Matrix.charpoly_map, Polynomial.eval_map_algebraMap]

/-- A transfer matrix `H = (denom, numer)` is **proper** if every numerator entry has degree at
most `H.denom.natDegree`. -/
def IsProper (H : ProperRationalTransfer n) : Prop :=
  ∀ i j, (H.numer i j).natDegree ≤ H.denom.natDegree
/-- Characterization of `PaperLib.Dynamics.ProperRationalTransfer.IsProper`. -/
@[grind =] theorem isProper_iff {H : ProperRationalTransfer n} :
    H.IsProper ↔ ∀ i j, (H.numer i j).natDegree ≤ H.denom.natDegree := Iff.rfl
/-- A transfer matrix `H = (denom, numer)` is **open-loop stable** if `H.denom` is monic and
every complex root of `H.denom` has strictly negative real part. -/
def IsOpenLoopStable (H : ProperRationalTransfer n) : Prop :=
  H.denom.Monic ∧ ∀ s : ℂ, Polynomial.aeval s H.denom = 0 → s.re < 0
/-- Characterization of `PaperLib.Dynamics.ProperRationalTransfer.IsOpenLoopStable`. -/
@[grind =] theorem isOpenLoopStable_iff {H : ProperRationalTransfer n} :
    H.IsOpenLoopStable ↔ H.denom.Monic ∧ ∀ s : ℂ, Polynomial.aeval s H.denom = 0 → s.re < 0 :=
  Iff.rfl
/-- An open-loop stable transfer denominator does not vanish at any `s : ℂ` with `0 ≤ s.re`. -/
theorem IsOpenLoopStable.aeval_ne_zero_of_nonneg_re {H : ProperRationalTransfer n}
    (hstab : H.IsOpenLoopStable) {s : ℂ} (hs : 0 ≤ s.re) :
    Polynomial.aeval s H.denom ≠ 0 := fun h0 ↦ not_lt.mpr hs (hstab.2 s h0)
/-- The denominator of an open-loop stable transfer matrix is strictly positive at `0`. -/
theorem IsOpenLoopStable.eval_zero_pos {H : ProperRationalTransfer n}
    (hstab : H.IsOpenLoopStable) : 0 < H.denom.eval 0 :=
  Polynomial.zero_lt_eval_of_roots_lt_of_leadingCoeff_nonneg (fun y hy ↦ by
    have hC : Polynomial.aeval (y : ℂ) H.denom = 0 := by
      rw [aeval_ofReal, hy.eq_zero, Complex.ofReal_zero]
    simpa only [Complex.ofReal_re] using hstab.2 (y : ℂ) hC)
    (by rw [hstab.1.leadingCoeff]; exact zero_le_one)
/-- The denominator of an open-loop stable transfer matrix does not vanish at `0`. -/
theorem IsOpenLoopStable.eval_zero_ne_zero {H : ProperRationalTransfer n}
    (hstab : H.IsOpenLoopStable) : H.denom.eval 0 ≠ 0 := hstab.eval_zero_pos.ne'
/-- Complex transfer evaluation `H(s) = denom(s)⁻¹ • numer(s)` at `s : ℂ`. -/
noncomputable def eval (H : ProperRationalTransfer n) (s : ℂ) : Matrix n n ℂ :=
  (Polynomial.aeval s H.denom)⁻¹ • H.numer.map (Polynomial.aeval s)
/-- Entrywise formula for `PaperLib.Dynamics.ProperRationalTransfer.eval`. -/
@[simp, grind =] theorem eval_apply (H : ProperRationalTransfer n) (s : ℂ) (i j : n) :
    H.eval s i j = (Polynomial.aeval s H.denom)⁻¹ * Polynomial.aeval s (H.numer i j) := by rfl

/-- `H.eval` is continuous at every `s₀ : ℂ` where `Polynomial.aeval s₀ H.denom ≠ 0`. -/
theorem continuousAt_eval (H : ProperRationalTransfer n) {s₀ : ℂ}
    (hs₀ : Polynomial.aeval s₀ H.denom ≠ 0) : ContinuousAt H.eval s₀ := by
  change ContinuousAt (fun s i j ↦ H.eval s i j) s₀
  exact continuousAt_pi.2 fun i ↦ continuousAt_pi.2 fun j ↦
    ((Polynomial.continuous_aeval H.denom).continuousAt.inv₀ hs₀).mul
      (Polynomial.continuous_aeval (H.numer i j)).continuousAt

private lemma continuousAt_eval_apply (H : ProperRationalTransfer n) {s₀ : ℂ}
    (hs₀ : Polynomial.aeval s₀ H.denom ≠ 0) (i j : n) : ContinuousAt (fun s ↦ H.eval s i j) s₀ :=
  ((Polynomial.continuous_aeval H.denom).continuousAt.inv₀ hs₀).mul
    (Polynomial.continuous_aeval (H.numer i j)).continuousAt

/-- Real DC gain matrix `H(0) = denom(0)⁻¹ • numer(0)`. -/
noncomputable def dcGain (H : ProperRationalTransfer n) : Matrix n n ℝ :=
  (H.denom.eval 0)⁻¹ • H.numer.map (Polynomial.eval 0)
/-- Entrywise formula for `PaperLib.Dynamics.ProperRationalTransfer.dcGain`. -/
@[simp, grind =] theorem dcGain_apply (H : ProperRationalTransfer n) (i j : n) :
    H.dcGain i j = (H.denom.eval 0)⁻¹ * (H.numer i j).eval 0 := by rfl

/-- Complex evaluation at `s = 0` equals the complexified real DC gain matrix `H.dcGain`. -/
theorem eval_zero (H : ProperRationalTransfer n) :
    H.eval 0 = H.dcGain.map Complex.ofRealHom := by
  ext i j; change (Polynomial.aeval ((0 : ℝ) : ℂ) H.denom)⁻¹ *
      Polynomial.aeval ((0 : ℝ) : ℂ) (H.numer i j) =
    (((H.denom.eval 0)⁻¹ * (H.numer i j).eval 0 : ℝ) : ℂ)
  rw [aeval_ofReal, aeval_ofReal, Complex.ofReal_mul, Complex.ofReal_inv]

end BasicDefs
section ClosedLoopPoly
variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Characteristic polynomial `det (diag (X * denom) + k • numer)` of the unity negative-feedback
closed-loop system with scalar integral controller `(k / s) • I`. -/
noncomputable def closedLoopPoly (H : ProperRationalTransfer n) (k : ℝ) : ℝ[X] :=
  (Matrix.diagonal (fun _ : n ↦ Polynomial.X * H.denom) + Polynomial.C k • H.numer).det

/-- Complex evaluation of `H.closedLoopPoly k` at `s : ℂ`. -/
theorem aeval_closedLoopPoly (H : ProperRationalTransfer n) (k : ℝ) (s : ℂ) :
    Polynomial.aeval s (H.closedLoopPoly k) =
      (Matrix.diagonal (fun _ : n ↦ s * Polynomial.aeval s H.denom) +
        (k : ℂ) • H.numer.map (Polynomial.aeval s)).det := by
  let φ : ℝ[X] →+* ℂ := Polynomial.eval₂RingHom Complex.ofRealHom s
  have hφ : ∀ p : ℝ[X], φ p = Polynomial.aeval s p := fun _ ↦ rfl
  rw [closedLoopPoly, ← hφ, RingHom.map_det φ]
  congr 1; ext i j; by_cases hij : i = j <;> simp [hij, hφ]

/-- Evaluation of `H.closedLoopPoly k` at `s = 0` when `H.denom.eval 0 ≠ 0`. -/
theorem closedLoopPoly_eval_zero {H : ProperRationalTransfer n} (h0 : H.denom.eval 0 ≠ 0) (k : ℝ) :
    (H.closedLoopPoly k).eval 0 =
      k ^ Fintype.card n * H.denom.eval 0 ^ Fintype.card n * H.dcGain.det := by
  let φ : ℝ[X] →+* ℝ := Polynomial.evalRingHom 0
  have hφ : ∀ p : ℝ[X], φ p = p.eval 0 := fun _ ↦ rfl
  rw [closedLoopPoly, ← hφ, RingHom.map_det φ, show φ.mapMatrix (Matrix.diagonal (fun _ : n ↦
      Polynomial.X * H.denom) + Polynomial.C k • H.numer) = (k * H.denom.eval 0) • H.dcGain by
    ext i j; by_cases hij : i = j <;> · simp [hij, hφ]; field_simp [h0],
    Matrix.det_smul, mul_pow, mul_assoc]

/-- Factorization `aeval s (H.closedLoopPoly k) = (aeval s H.denom)^n * det (s I + k H(s))`
away from denominator zeros. -/
theorem aeval_closedLoopPoly_eq_mul_det {H : ProperRationalTransfer n} {s : ℂ}
    (hs : Polynomial.aeval s H.denom ≠ 0) (k : ℝ) : Polynomial.aeval s (H.closedLoopPoly k) =
      Polynomial.aeval s H.denom ^ Fintype.card n *
        (s • (1 : Matrix n n ℂ) + (k : ℂ) • H.eval s).det := by
  rw [aeval_closedLoopPoly, show Matrix.diagonal (fun _ : n ↦ s * Polynomial.aeval s H.denom) +
      (k : ℂ) • H.numer.map (Polynomial.aeval s) =
      Polynomial.aeval s H.denom • (s • (1 : Matrix n n ℂ) + (k : ℂ) • H.eval s) by
    ext i j; by_cases hij : i = j <;> · simp [hij]; field_simp [hs], Matrix.det_smul]

/-- Scaled factorization
`aeval s (H.closedLoopPoly k) = (k * aeval s H.denom)^n * det ((s / k) I + H(s))` when `k ≠ 0`
and `aeval s H.denom ≠ 0`. -/
theorem aeval_closedLoopPoly_eq_mul_det_div {H : ProperRationalTransfer n} {k : ℝ} (hk : k ≠ 0)
    {s : ℂ} (hs : Polynomial.aeval s H.denom ≠ 0) : Polynomial.aeval s (H.closedLoopPoly k) =
      ((k : ℂ) * Polynomial.aeval s H.denom) ^ Fintype.card n *
        ((s / (k : ℂ)) • (1 : Matrix n n ℂ) + H.eval s).det := by
  have hkC : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk
  rw [aeval_closedLoopPoly_eq_mul_det hs, mul_pow, show s • (1 : Matrix n n ℂ) + (k : ℂ) • H.eval s
      = (k : ℂ) • ((s / (k : ℂ)) • (1 : Matrix n n ℂ) + H.eval s) by
    ext i j; by_cases hij : i = j
    · simp [hij]; field_simp [hkC]
    · simp [hij], Matrix.det_smul]
  change Polynomial.aeval s H.denom ^ Fintype.card n *
      ((k : ℂ) ^ Fintype.card n * ((s / (k : ℂ)) • (1 : Matrix n n ℂ) + H.eval s).det) = _
  ring

private lemma degree_lt_of_natDegree_lt {R : Type*} [Semiring R] {p : R[X]} {d : ℕ}
    (hp : p.natDegree < d) : p.degree < (d : WithBot ℕ) := by
  by_cases h0 : p = 0; · subst h0; simp
  · rw [Polynomial.degree_eq_natDegree h0]; exact WithBot.coe_lt_coe.mpr hp

private lemma closedLoopPoly_monic_and_natDegree {H : ProperRationalTransfer n}
    (hprop : H.IsProper) (hmonic : H.denom.Monic) (k : ℝ) : (H.closedLoopPoly k).Monic ∧
      (H.closedLoopPoly k).natDegree = Fintype.card n * (H.denom.natDegree + 1) := by
  classical
  rcases isEmpty_or_nonempty n with _ | _
  · rw [closedLoopPoly, Matrix.det_isEmpty, Fintype.card_eq_zero, zero_mul]
    exact ⟨Polynomial.monic_one, Polynomial.natDegree_one⟩
  let m : ℕ := H.denom.natDegree
  let M : Matrix n n ℝ[X] :=
    Matrix.diagonal (fun _ : n ↦ Polynomial.X * H.denom) + Polynomial.C k • H.numer
  have hXD_monic : (Polynomial.X * H.denom).Monic := Polynomial.monic_X.mul hmonic
  have hXD_deg : (Polynomial.X * H.denom).natDegree = m + 1 := by
    rw [Polynomial.natDegree_mul Polynomial.X_ne_zero hmonic.ne_zero, Polynomial.natDegree_X]; omega
  have hdiag_lt (i : n) : (Polynomial.C k * H.numer i i).natDegree < m + 1 :=
    Nat.lt_succ_of_le ((Polynomial.natDegree_C_mul_le k (H.numer i i)).trans (hprop i i))
  have hdiag_monic (i : n) : (M i i).Monic := by
    rw [show M i i = Polynomial.X * H.denom + Polynomial.C k * H.numer i i by simp [M]]
    exact hXD_monic.add_of_left (by rw [Polynomial.degree_eq_natDegree hXD_monic.ne_zero, hXD_deg]
                                    exact degree_lt_of_natDegree_lt (hdiag_lt i))
  have hdiag_deg (i : n) : (M i i).natDegree = m + 1 := by
    rw [show M i i = Polynomial.X * H.denom + Polynomial.C k * H.numer i i by simp [M],
      Polynomial.natDegree_add_eq_left_of_natDegree_lt (by rw [hXD_deg]; exact hdiag_lt i), hXD_deg]
  have hprod_monic : (∏ i : n, M i i).Monic :=
    Polynomial.monic_prod_of_monic _ _ fun i _ ↦ hdiag_monic i
  have hprod_deg : (∏ i : n, M i i).natDegree = Fintype.card n * (m + 1) := by
    rw [Polynomial.natDegree_prod_of_monic _ _ fun i _ ↦ hdiag_monic i]; simp [hdiag_deg]
  have hoff_lt (σ : Equiv.Perm n) (hσ : σ ≠ 1) :
      ((Equiv.Perm.sign σ : ℤ) • ∏ i : n, M (σ i) i).degree <
        ((Fintype.card n * (m + 1) : ℕ) : WithBot ℕ) := by
    obtain ⟨i₀, hi₀⟩ : ∃ i₀ : n, σ i₀ ≠ i₀ :=
      by_contra fun h ↦ by push Not at h; exact hσ (Equiv.ext h)
    have hdeg_entry (i : n) : (M (σ i) i).natDegree ≤ m + 1 := by
      by_cases hsi : σ i = i
      · rw [hsi, hdiag_deg]
      · have hM : M (σ i) i = Polynomial.C k * H.numer (σ i) i := by simp [M, hsi]
        rw [hM]; exact (Polynomial.natDegree_C_mul_le k _).trans
          ((hprop (σ i) i).trans (Nat.le_succ m))
    have hdeg_i₀ : (M (σ i₀) i₀).natDegree < m + 1 := by
      have hM : M (σ i₀) i₀ = Polynomial.C k * H.numer (σ i₀) i₀ := by simp [M, hi₀]
      rw [hM]; exact Nat.lt_succ_of_le ((Polynomial.natDegree_C_mul_le k _).trans (hprop (σ i₀) i₀))
    have hsum : ∑ i : n, (M (σ i) i).natDegree < ∑ _i : n, (m + 1) :=
      Finset.sum_lt_sum (fun i _ ↦ hdeg_entry i) ⟨i₀, Finset.mem_univ i₀, hdeg_i₀⟩
    refine degree_lt_of_natDegree_lt ?_
    rw [zsmul_eq_mul]
    exact (Polynomial.natDegree_mul_le).trans_lt (by
      simpa [Polynomial.natDegree_intCast, zero_add, Finset.sum_const, smul_eq_mul] using
        (Polynomial.natDegree_prod_le (Finset.univ : Finset n) _).trans_lt hsum)
  have hdet : H.closedLoopPoly k = (∏ i : n, M i i) +
      ∑ σ ∈ Finset.univ.erase (1 : Equiv.Perm n),
        (Equiv.Perm.sign σ : ℤ) • ∏ i : n, M (σ i) i := by
    rw [closedLoopPoly]; change M.det = _
    rw [Matrix.det_apply', ← Finset.add_sum_erase _ _ (Finset.mem_univ (1 : Equiv.Perm n))]; simp
  have hsum_lt : (∑ σ ∈ Finset.univ.erase (1 : Equiv.Perm n),
        (Equiv.Perm.sign σ : ℤ) • ∏ i : n, M (σ i) i).degree < (∏ i : n, M i i).degree := by
    rw [Polynomial.degree_eq_natDegree hprod_monic.ne_zero, hprod_deg]
    exact (Polynomial.degree_sum_le _ _).trans_lt ((Finset.sup_lt_iff (WithBot.bot_lt_coe _)).mpr
      fun σ hσ ↦ hoff_lt σ (Finset.ne_of_mem_erase hσ))
  rw [hdet]; exact ⟨hprod_monic.add_of_left hsum_lt,
    by rw [Polynomial.natDegree_add_eq_left_of_degree_lt hsum_lt, hprod_deg]⟩

/-- When `H` is proper with monic denominator `denom`, `H.closedLoopPoly k` is monic for every
real gain `k`. -/
theorem closedLoopPoly_monic {H : ProperRationalTransfer n} (hprop : H.IsProper)
    (hmonic : H.denom.Monic) (k : ℝ) : (H.closedLoopPoly k).Monic :=
  (closedLoopPoly_monic_and_natDegree hprop hmonic k).1

/-- When `H` is proper with monic denominator `denom`, `H.closedLoopPoly k` has exact
`natDegree = Fintype.card n * (H.denom.natDegree + 1)` for every real gain `k`. -/
theorem closedLoopPoly_natDegree {H : ProperRationalTransfer n} (hprop : H.IsProper)
    (hmonic : H.denom.Monic) (k : ℝ) :
    (H.closedLoopPoly k).natDegree = Fintype.card n * (H.denom.natDegree + 1) :=
  (closedLoopPoly_monic_and_natDegree hprop hmonic k).2

/-- Closed-loop stability of `H.closedLoopPoly k` at any real gain `k` for an open-loop stable
transfer matrix `H` automatically forces `IsUnit H.dcGain.det`. -/
theorem isUnit_det_dcGain_of_closedLoopPoly_stable {H : ProperRationalTransfer n}
    (hstab : H.IsOpenLoopStable) (k : ℝ)
    (hcl : ∀ s : ℂ, Polynomial.aeval s (H.closedLoopPoly k) = 0 → s.re < 0) :
    IsUnit H.dcGain.det := by
  refine isUnit_iff_ne_zero.mpr fun hdet ↦ ?_
  have h0 : (H.closedLoopPoly k).eval 0 = 0 := by
    rw [closedLoopPoly_eval_zero hstab.eval_zero_ne_zero, hdet, mul_zero]
  have hre : (0 : ℂ).re < 0 := hcl 0 (by
    change Polynomial.aeval ((0 : ℝ) : ℂ) (H.closedLoopPoly k) = 0
    rw [aeval_ofReal, h0, Complex.ofReal_zero])
  simp at hre

/-- A rational transfer matrix `H` is **integral controllable** if it is proper, open-loop stable,
and admits a threshold `kStar > 0` such that for every gain `0 < k < kStar`, all closed-loop poles
of `H.closedLoopPoly k` lie in the open left half-plane and `IsUnit H.dcGain.det`. -/
def IsIntegralControllable (H : ProperRationalTransfer n) : Prop :=
  H.IsProper ∧ H.IsOpenLoopStable ∧
    ∃ kStar > 0, ∀ k, 0 < k → k < kStar →
      (∀ s : ℂ, Polynomial.aeval s (H.closedLoopPoly k) = 0 → s.re < 0) ∧ IsUnit H.dcGain.det
/-- Characterization of `PaperLib.Dynamics.ProperRationalTransfer.IsIntegralControllable`. -/
@[grind =] theorem isIntegralControllable_iff {H : ProperRationalTransfer n} :
    H.IsIntegralControllable ↔ H.IsProper ∧ H.IsOpenLoopStable ∧
      ∃ kStar > 0, ∀ k, 0 < k → k < kStar →
        (∀ s : ℂ, Polynomial.aeval s (H.closedLoopPoly k) = 0 → s.re < 0) ∧
          IsUnit H.dcGain.det := Iff.rfl

/-- Equivalent formulation of `PaperLib.Dynamics.ProperRationalTransfer.IsIntegralControllable`
omitting the redundant `IsUnit H.dcGain.det` clause (which follows automatically from closed-loop
stability). -/
theorem isIntegralControllable_iff_stable {H : ProperRationalTransfer n} :
    H.IsIntegralControllable ↔ H.IsProper ∧ H.IsOpenLoopStable ∧
        ∃ kStar > 0, ∀ k, 0 < k → k < kStar →
          ∀ s : ℂ, Polynomial.aeval s (H.closedLoopPoly k) = 0 → s.re < 0 :=
  ⟨fun ⟨hp, hs, kStar, hkS, h⟩ ↦ ⟨hp, hs, kStar, hkS, fun k hk0 hk1 ↦ (h k hk0 hk1).1⟩,
    fun ⟨hp, hs, kStar, hkS, h⟩ ↦ ⟨hp, hs, kStar, hkS, fun k hk0 hk1 ↦
      ⟨h k hk0 hk1, isUnit_det_dcGain_of_closedLoopPoly_stable hs k (h k hk0 hk1)⟩⟩⟩

end ClosedLoopPoly
end ProperRationalTransfer
end PaperLib.Dynamics

/-! ### 2. State-Space Realization and Asymptotic Disturbance Tracking -/

namespace PaperLib.Matrix
section IntegralClosedLoopDef

/-- The augmented `(m ⊕ n) × (m ⊕ n)` state matrix `[[A, B], [-k C, -k D]]` of the plant
`(A, B, C, D)` under scalar integral feedback. -/
def integralClosedLoopMatrix {m n : Type*} (A : Matrix m m ℝ) (B : Matrix m n ℝ)
    (C : Matrix n m ℝ) (D : Matrix n n ℝ) (k : ℝ) : Matrix (m ⊕ n) (m ⊕ n) ℝ :=
  Matrix.fromBlocks A B (-k • C) (-k • D)

/-- Upper-left block of `PaperLib.Matrix.integralClosedLoopMatrix`. -/
@[simp, grind =] theorem integralClosedLoopMatrix_toBlocks₁₁ {m n : Type*} (A : Matrix m m ℝ)
    (B : Matrix m n ℝ) (C : Matrix n m ℝ) (D : Matrix n n ℝ) (k : ℝ) :
    (integralClosedLoopMatrix A B C D k).toBlocks₁₁ = A := Matrix.toBlocks_fromBlocks₁₁ _ _ _ _
/-- Upper-right block of `PaperLib.Matrix.integralClosedLoopMatrix`. -/
@[simp, grind =] theorem integralClosedLoopMatrix_toBlocks₁₂ {m n : Type*} (A : Matrix m m ℝ)
    (B : Matrix m n ℝ) (C : Matrix n m ℝ) (D : Matrix n n ℝ) (k : ℝ) :
    (integralClosedLoopMatrix A B C D k).toBlocks₁₂ = B := Matrix.toBlocks_fromBlocks₁₂ _ _ _ _
/-- Lower-left block of `PaperLib.Matrix.integralClosedLoopMatrix`. -/
@[simp, grind =] theorem integralClosedLoopMatrix_toBlocks₂₁ {m n : Type*} (A : Matrix m m ℝ)
    (B : Matrix m n ℝ) (C : Matrix n m ℝ) (D : Matrix n n ℝ) (k : ℝ) :
    (integralClosedLoopMatrix A B C D k).toBlocks₂₁ = -k • C :=
  Matrix.toBlocks_fromBlocks₂₁ A B (-k • C) (-k • D)
/-- Lower-right block of `PaperLib.Matrix.integralClosedLoopMatrix`. -/
@[simp, grind =] theorem integralClosedLoopMatrix_toBlocks₂₂ {m n : Type*} (A : Matrix m m ℝ)
    (B : Matrix m n ℝ) (C : Matrix n m ℝ) (D : Matrix n n ℝ) (k : ℝ) :
    (integralClosedLoopMatrix A B C D k).toBlocks₂₂ = -k • D :=
  Matrix.toBlocks_fromBlocks₂₂ A B (-k • C) (-k • D)

end IntegralClosedLoopDef
end PaperLib.Matrix

namespace PaperLib.Dynamics.ProperRationalTransfer
section StateSpace
variable {m n : Type*} [Fintype m] [DecidableEq m]

/-- State-space realization of the rational transfer matrix
`H(s) = D + C (s I - A)⁻¹ B = A.charpoly(s)⁻¹ • (A.charpoly(s) D + C adj(s I - A) B)`. -/
noncomputable def ofStateSpace (A : Matrix m m ℝ) (B : Matrix m n ℝ)
    (C : Matrix n m ℝ) (D : Matrix n n ℝ) : ProperRationalTransfer n where
  denom := A.charpoly
  numer := A.charpoly • D.map Polynomial.C +
    C.map Polynomial.C * A.charmatrix.adjugate * B.map Polynomial.C

/-- Common denominator of `PaperLib.Dynamics.ProperRationalTransfer.ofStateSpace`. -/
@[simp, grind =] theorem denom_ofStateSpace (A : Matrix m m ℝ) (B : Matrix m n ℝ)
    (C : Matrix n m ℝ) (D : Matrix n n ℝ) : (ofStateSpace A B C D).denom = A.charpoly := by rfl
/-- Numerator matrix of `PaperLib.Dynamics.ProperRationalTransfer.ofStateSpace`. -/
@[simp, grind =] theorem numer_ofStateSpace (A : Matrix m m ℝ) (B : Matrix m n ℝ)
    (C : Matrix n m ℝ) (D : Matrix n n ℝ) : (ofStateSpace A B C D).numer =
      A.charpoly • D.map Polynomial.C +
        C.map Polynomial.C * A.charmatrix.adjugate * B.map Polynomial.C := by rfl

private lemma natDegree_charmatrix_adjugate_le (A : Matrix m m ℝ) (p q : m) :
    (A.charmatrix.adjugate p q).natDegree ≤ Fintype.card m - 1 := by
  classical
  let M : Matrix m m ℝ[X] := A.charmatrix.updateRow q (Pi.single p (1 : ℝ[X]))
  rw [Matrix.adjugate_apply A.charmatrix p q, Matrix.det_apply' M]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun σ _ ↦ ?_
  have hz : (((Equiv.Perm.sign σ : ℤ) : ℝ[X]) * ∏ r : m, M (σ r) r).natDegree ≤
      (∏ r : m, M (σ r) r).natDegree :=
    (Polynomial.natDegree_mul_le).trans (by simp [Polynomial.natDegree_intCast])
  refine hz.trans ((Polynomial.natDegree_prod_le _ _).trans ?_)
  have hrow (r : m) : (M (σ r) r).natDegree ≤ if σ r = q then 0 else 1 := by
    by_cases hr : σ r = q
    · rw [hr]; simp only [M, Matrix.updateRow_self, ↓reduceIte, Nat.le_zero]
      by_cases hσ : r = p <;> simp [hσ]
    · simp only [M, Matrix.updateRow_ne hr, hr, ↓reduceIte]; by_cases hσ : σ r = r
      · rw [hσ, Matrix.charmatrix_apply_eq]
        exact (Polynomial.natDegree_sub_le _ _).trans (max_le (by simp) (by simp))
      · rw [Matrix.charmatrix_apply_ne _ _ _ hσ]; simp
  calc ∑ r : m, (M (σ r) r).natDegree ≤ ∑ r : m, (if σ r = q then 0 else 1) :=
        Finset.sum_le_sum fun r _ ↦ hrow r
    _ = ∑ s : m, (if s = q then 0 else 1) := Fintype.sum_equiv σ _ _ fun _ ↦ rfl
    _ = Fintype.card m - 1 := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ q)]
        simp only [↓reduceIte, zero_add]
        have hsum : ∑ s ∈ Finset.univ.erase q, (if s = q then 0 else 1) =
            ∑ _ ∈ Finset.univ.erase q, 1 := Finset.sum_congr rfl fun s hs ↦ by
          simp [Finset.ne_of_mem_erase hs]
        rw [hsum]; simp [Finset.card_erase_of_mem (Finset.mem_univ q)]

/-- Every state-space realization `ofStateSpace A B C D` is a proper transfer matrix. -/
theorem isProper_ofStateSpace (A : Matrix m m ℝ) (B : Matrix m n ℝ)
    (C : Matrix n m ℝ) (D : Matrix n n ℝ) : (ofStateSpace A B C D).IsProper := by
  rw [isProper_iff]; intro i j
  rw [denom_ofStateSpace, numer_ofStateSpace, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.map_apply]
  refine (Polynomial.natDegree_add_le _ _).trans (max_le (Polynomial.natDegree_mul_C_le _ _) ?_)
  rw [A.charpoly_natDegree_eq_dim, Matrix.mul_apply]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun q _ ↦ ?_
  rw [Matrix.mul_apply, Finset.sum_mul]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun p _ ↦ ?_; simp only [Matrix.map_apply]
  exact ((Polynomial.natDegree_mul_C_le _ _).trans (Polynomial.natDegree_C_mul_le _ _)).trans
    ((natDegree_charmatrix_adjugate_le A p q).trans (Nat.sub_le _ _))

/-- If `A` is Hurwitz stable, its state-space transfer realization `ofStateSpace A B C D` is
open-loop stable. -/
theorem isOpenLoopStable_ofStateSpace {A : Matrix m m ℝ} (B : Matrix m n ℝ)
    (C : Matrix n m ℝ) (D : Matrix n n ℝ) (hA : A.IsHurwitzStable) :
    (ofStateSpace A B C D).IsOpenLoopStable :=
  ⟨A.charpoly_monic, fun z hz ↦ Matrix.isHurwitzStable_iff.mp hA z hz⟩

/-- Away from eigenvalues of `A`, `(ofStateSpace A B C D).eval s` equals
`D_ℂ + C_ℂ * (s • 1 - A_ℂ)⁻¹ * B_ℂ`. -/
theorem eval_ofStateSpace {A : Matrix m m ℝ} (B : Matrix m n ℝ) (C : Matrix n m ℝ)
    (D : Matrix n n ℝ) {s : ℂ} (hs : Polynomial.aeval s A.charpoly ≠ 0) :
    (ofStateSpace A B C D).eval s = D.map Complex.ofRealHom +
      C.map Complex.ofRealHom * (s • (1 : Matrix m m ℂ) - A.map Complex.ofRealHom)⁻¹ *
        B.map Complex.ofRealHom := by
  let φ : ℝ[X] →+* ℂ := Polynomial.eval₂RingHom Complex.ofRealHom s
  have hφ : ∀ p : ℝ[X], φ p = Polynomial.aeval s p := fun _ ↦ rfl
  let M : Matrix m m ℂ := s • (1 : Matrix m m ℂ) - A.map Complex.ofRealHom
  have hcm : φ.mapMatrix A.charmatrix = M := by
    ext i j; by_cases hij : i = j <;> simp [M, hij, hφ, Complex.ofRealHom_eq_coe]
  have hadj : φ.mapMatrix A.charmatrix.adjugate = M.adjugate := by rw [RingHom.map_adjugate, hcm]
  have hdet : M.det = Polynomial.aeval s A.charpoly := by
    rw [← hφ, Matrix.charpoly, RingHom.map_det φ, hcm]
  have hM_inv : (Polynomial.aeval s A.charpoly)⁻¹ • M.adjugate = M⁻¹ := by
    rw [← hdet, Matrix.inv_def, Ring.inverse_eq_inv']
  ext i j; simp only [eval_apply, denom_ofStateSpace, numer_ofStateSpace, Matrix.add_apply,
    Matrix.smul_apply, smul_eq_mul, Matrix.map_apply, map_add, map_mul, Polynomial.aeval_C,
    Complex.coe_algebraMap, Complex.ofRealHom_eq_coe]
  rw [mul_add, ← mul_assoc, inv_mul_cancel₀ hs, one_mul]; congr 1
  rw [Matrix.mul_apply, Matrix.mul_apply]; simp_rw [Matrix.mul_apply, Finset.sum_mul]
  rw [map_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [map_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ ↦ ?_
  have hadj_pq : Polynomial.aeval s (A.charmatrix.adjugate p q) = M.adjugate p q := by
    simpa [hφ] using congrFun (congrFun hadj p) q
  have hinv_pq : (Polynomial.aeval s A.charpoly)⁻¹ * M.adjugate p q = M⁻¹ p q :=
    congrFun (congrFun hM_inv p) q
  simp only [Matrix.map_apply, Complex.ofRealHom_eq_coe, map_mul, Polynomial.aeval_C,
    Complex.coe_algebraMap, hadj_pq]
  linear_combination ((C i p : ℂ) * (B q j : ℂ)) * hinv_pq

/-- For Hurwitz-stable `A`, the DC gain of `ofStateSpace A B C D` equals `D - C * A⁻¹ * B`. -/
theorem dcGain_ofStateSpace {A : Matrix m m ℝ} (B : Matrix m n ℝ) (C : Matrix n m ℝ)
    (D : Matrix n n ℝ) (hA : A.IsHurwitzStable) :
    (ofStateSpace A B C D).dcGain = D - C * A⁻¹ * B := by
  let φ : ℝ[X] →+* ℝ := Polynomial.evalRingHom 0
  have hφ : ∀ p : ℝ[X], φ p = p.eval 0 := fun _ ↦ rfl
  have hcm : φ.mapMatrix A.charmatrix = -A := by ext i j; by_cases hij : i = j <;> simp [hij, hφ]
  have hadj : φ.mapMatrix A.charmatrix.adjugate = (-A).adjugate := by rw [RingHom.map_adjugate, hcm]
  have hdet_eval : A.charpoly.eval 0 = (-A).det := by
    rw [← hφ, Matrix.charpoly, RingHom.map_det φ, hcm]
  have hdet_ne : (-A).det ≠ 0 := by
    rw [Matrix.det_neg]; exact mul_ne_zero (pow_ne_zero _ (by norm_num)) hA.det_ne_zero
  have hinv_neg : (-A)⁻¹ = -A⁻¹ := Matrix.inv_eq_right_inv
    (by rw [Matrix.neg_mul, Matrix.mul_neg, neg_neg]; exact Matrix.mul_nonsing_inv A hA.isUnit_det)
  have hinv_adj : (A.charpoly.eval 0)⁻¹ • (-A).adjugate = -A⁻¹ := by
    rw [hdet_eval, ← hinv_neg, Matrix.inv_def, Ring.inverse_eq_inv']
  have h0_ne : A.charpoly.eval 0 ≠ 0 := hdet_eval ▸ hdet_ne
  ext i j; simp only [dcGain_apply, denom_ofStateSpace, numer_ofStateSpace, Matrix.add_apply,
    Matrix.smul_apply, smul_eq_mul, Matrix.map_apply, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_C, Matrix.sub_apply]
  rw [mul_add, ← mul_assoc, inv_mul_cancel₀ h0_ne, one_mul, sub_eq_add_neg]; congr 1
  rw [Matrix.mul_apply, Matrix.mul_apply]; simp_rw [Matrix.mul_apply, Finset.sum_mul]
  change (A.charpoly.eval 0)⁻¹ * φ (∑ q : m, ∑ p : m,
      C.map Polynomial.C i p * A.charmatrix.adjugate p q * B.map Polynomial.C q j) = _
  rw [map_sum, Finset.mul_sum, ← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [map_sum, Finset.mul_sum, ← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun p _ ↦ ?_
  have hadj_pq : φ (A.charmatrix.adjugate p q) = (-A).adjugate p q := congrFun (congrFun hadj p) q
  have hinv_pq : (A.charpoly.eval 0)⁻¹ * (-A).adjugate p q = -A⁻¹ p q :=
    congrFun (congrFun hinv_adj p) q
  have hterm : φ (C.map Polynomial.C i p * A.charmatrix.adjugate p q * B.map Polynomial.C q j) =
      C i p * (-A).adjugate p q * B q j := by
    simp only [map_mul, Matrix.map_apply, hadj_pq]; simp [hφ]
  rw [hterm]; linear_combination C i p * B q j * hinv_pq

/-- For nonempty output dimension `n`, the state-space closed-loop characteristic polynomial
satisfies `A.charpoly ^ (Fintype.card n - 1) * (integralClosedLoopMatrix A B C D k).charpoly =
(ofStateSpace A B C D).closedLoopPoly k` in `ℝ[X]`. -/
theorem denom_pow_mul_charpoly_integralClosedLoopMatrix [Fintype n] [DecidableEq n] [Nonempty n]
    (A : Matrix m m ℝ) (B : Matrix m n ℝ) (C : Matrix n m ℝ) (D : Matrix n n ℝ) (k : ℝ) :
    A.charpoly ^ (Fintype.card n - 1) *
      (PaperLib.Matrix.integralClosedLoopMatrix A B C D k).charpoly =
        (ofStateSpace A B C D).closedLoopPoly k := by
  refine Polynomial.eq_of_infinite_eval_eq _ _
    ((A.charpoly.roots.toFinset.finite_toSet).infinite_compl.mono fun s hs ↦ ?_)
  have hs_den : A.charpoly.eval s ≠ 0 := fun h0 ↦ hs (by
    simpa [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots A.charpoly_monic.ne_zero]
      using h0)
  let φ : ℝ[X] →+* ℝ := Polynomial.evalRingHom s
  have hφ : ∀ p : ℝ[X], φ p = p.eval s := fun _ ↦ rfl
  let a : ℝ := A.charpoly.eval s
  let M₁₁ : Matrix m m ℝ := s • (1 : Matrix m m ℝ) - A
  have hcm : φ.mapMatrix A.charmatrix = M₁₁ := by
    ext i j; by_cases hij : i = j <;> simp [M₁₁, hij, hφ]
  have hadj : φ.mapMatrix A.charmatrix.adjugate = M₁₁.adjugate := by
    rw [RingHom.map_adjugate, hcm]
  have hM₁₁_det : M₁₁.det = a := by rw [← hcm, ← RingHom.map_det, ← Matrix.charpoly, hφ]
  obtain ⟨_⟩ := ((Matrix.isUnit_iff_isUnit_det M₁₁).mpr
    (isUnit_iff_ne_zero.mpr (by rwa [hM₁₁_det]))).nonempty_invertible
  have hM₁₁_inv : M₁₁⁻¹ = a⁻¹ • φ.mapMatrix A.charmatrix.adjugate := by
    rw [hadj, ← hM₁₁_det, Matrix.inv_def, Ring.inverse_eq_inv']
  let CL := PaperLib.Matrix.integralClosedLoopMatrix A B C D k
  have hCL_cm : φ.mapMatrix CL.charmatrix = Matrix.fromBlocks M₁₁ (-B) (k • C)
      (s • (1 : Matrix n n ℝ) + k • D) := by
    ext (i | i) (j | j)
    · by_cases hij : i = j <;> simp [CL, PaperLib.Matrix.integralClosedLoopMatrix, M₁₁, hij, hφ,
        Matrix.charmatrix_apply_eq, Matrix.charmatrix_apply_ne, sub_eq_add_neg]
    · simp [CL, PaperLib.Matrix.integralClosedLoopMatrix, Matrix.charmatrix_apply_ne, hφ]
    · simp [CL, PaperLib.Matrix.integralClosedLoopMatrix, Matrix.charmatrix_apply_ne, hφ]
    · by_cases hij : i = j <;> simp [CL, PaperLib.Matrix.integralClosedLoopMatrix, hij, hφ,
        Matrix.charmatrix_apply_eq, Matrix.charmatrix_apply_ne, sub_eq_add_neg]
  have hCL_char : CL.charpoly.eval s = (Matrix.fromBlocks M₁₁ (-B) (k • C)
      (s • (1 : Matrix n n ℝ) + k • D)).det := by
    rw [← hφ, Matrix.charpoly, RingHom.map_det φ, hCL_cm]
  let S : Matrix n n ℝ := s • (1 : Matrix n n ℝ) + k • D - (k • C) * M₁₁⁻¹ * (-B)
  have hCL_det : CL.charpoly.eval s = a * S.det := by
    rw [hCL_char, Matrix.det_fromBlocks₁₁, Matrix.invOf_eq_nonsing_inv, hM₁₁_det]
  have hnum : φ.mapMatrix (ofStateSpace A B C D).numer =
      a • D + C * φ.mapMatrix A.charmatrix.adjugate * B := by
    ext i j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, numer_ofStateSpace, Matrix.add_apply,
      Matrix.smul_apply, smul_eq_mul, map_add, map_mul, Matrix.mul_apply, map_sum, Finset.sum_mul]
    simp [hφ, a]
  have haS : φ.mapMatrix (Matrix.diagonal (fun _ : n ↦ Polynomial.X * A.charpoly) +
      Polynomial.C k • (ofStateSpace A B C D).numer) = a • S := by
    have hdiag_a : φ.mapMatrix (Matrix.diagonal (fun _ : n ↦ Polynomial.X * A.charpoly)) =
        a • (s • (1 : Matrix n n ℝ)) := by
      ext i j; by_cases hij : i = j <;> simp [hij, hφ, a, mul_comm]
    have hterm : a • k • (C * M₁₁⁻¹ * B) = k • (C * φ.mapMatrix A.charmatrix.adjugate * B) := by
      rw [hM₁₁_inv, Matrix.mul_smul, Matrix.smul_mul, smul_smul, smul_smul, mul_right_comm,
        mul_inv_cancel₀ hs_den, one_mul]
    have hS_eq : a • S = a • (s • (1 : Matrix n n ℝ)) +
        (a • (k • D) + k • (C * φ.mapMatrix A.charmatrix.adjugate * B)) := by
      simp only [S, Matrix.mul_neg, sub_neg_eq_add, smul_add, add_assoc]
      rw [Matrix.smul_mul, Matrix.smul_mul, hterm]
    rw [map_add, hS_eq, hdiag_a]; congr 1
    have hk_num : φ.mapMatrix (Polynomial.C k • (ofStateSpace A B C D).numer) =
        k • φ.mapMatrix (ofStateSpace A B C D).numer := by
      ext i j; change φ (Polynomial.C k * (ofStateSpace A B C D).numer i j) = _
      rw [map_mul, hφ, Polynomial.eval_C]; rfl
    rw [hk_num, hnum, smul_add, smul_comm k a D, smul_smul]
  change (A.charpoly ^ (Fintype.card n - 1) * CL.charpoly).eval s =
    φ ((ofStateSpace A B C D).closedLoopPoly k)
  rw [Polynomial.eval_mul, Polynomial.eval_pow, hCL_det, closedLoopPoly, denom_ofStateSpace,
    RingHom.map_det φ, haS, Matrix.det_smul, ← mul_assoc, ← pow_succ,
    Nat.sub_add_cancel Fintype.card_pos]

end StateSpace
end PaperLib.Dynamics.ProperRationalTransfer

namespace PaperLib.Matrix
section StateSpaceBridge
variable {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

/-- **State-space / transfer-matrix closed-loop stability equivalence**: when `A` is Hurwitz
stable, `PaperLib.Matrix.integralClosedLoopMatrix A B C D k` is Hurwitz stable if and only if
every complex root of
`(PaperLib.Dynamics.ProperRationalTransfer.ofStateSpace A B C D).closedLoopPoly k` has strictly
negative real part. -/
theorem isHurwitzStable_integralClosedLoopMatrix_iff {A : Matrix m m ℝ} (B : Matrix m n ℝ)
    (C : Matrix n m ℝ) (D : Matrix n n ℝ) (k : ℝ) (hA : A.IsHurwitzStable) :
    (integralClosedLoopMatrix A B C D k).IsHurwitzStable ↔
      ∀ s : ℂ, Polynomial.aeval s
          ((PaperLib.Dynamics.ProperRationalTransfer.ofStateSpace A B C D).closedLoopPoly k) = 0 →
          s.re < 0 := by
  let CL := integralClosedLoopMatrix A B C D k
  let H := PaperLib.Dynamics.ProperRationalTransfer.ofStateSpace A B C D
  have hstabH := PaperLib.Dynamics.ProperRationalTransfer.isOpenLoopStable_ofStateSpace B C D hA
  have hdet_eq (s : ℂ) (hs : 0 ≤ s.re) :
      Polynomial.aeval s CL.charpoly = 0 ↔ Polynomial.aeval s (H.closedLoopPoly k) = 0 := by
    have hs_den : Polynomial.aeval s A.charpoly ≠ 0 := by
      simpa [H] using hstabH.aeval_ne_zero_of_nonneg_re hs
    let Aℂ := A.map Complex.ofRealHom; let Bℂ := B.map Complex.ofRealHom
    let Cℂ := C.map Complex.ofRealHom; let Dℂ := D.map Complex.ofRealHom
    let M₁₁ : Matrix m m ℂ := s • (1 : Matrix m m ℂ) - Aℂ
    have hM₁₁_det : M₁₁.det = Polynomial.aeval s A.charpoly :=
      (PaperLib.Dynamics.ProperRationalTransfer.aeval_charpoly_eq A s).symm
    obtain ⟨_⟩ := ((Matrix.isUnit_iff_isUnit_det M₁₁).mpr
      (isUnit_iff_ne_zero.mpr (by rwa [hM₁₁_det]))).nonempty_invertible
    have hCL_char : Polynomial.aeval s CL.charpoly = (Matrix.fromBlocks M₁₁ (-Bℂ) ((k : ℂ) • Cℂ)
        (s • (1 : Matrix n n ℂ) + (k : ℂ) • Dℂ)).det := by
      rw [PaperLib.Dynamics.ProperRationalTransfer.aeval_charpoly_eq CL s]
      congr 1; ext (i | i) (j | j) <;> simp [CL, integralClosedLoopMatrix, M₁₁, Aℂ, Bℂ, Cℂ,
        Dℂ, Matrix.one_apply, Complex.ofRealHom_eq_coe, sub_eq_add_neg]
    have hschur : s • (1 : Matrix n n ℂ) + (k : ℂ) • Dℂ - ((k : ℂ) • Cℂ) * M₁₁⁻¹ * (-Bℂ) =
        s • (1 : Matrix n n ℂ) + (k : ℂ) • H.eval s := by
      rw [PaperLib.Dynamics.ProperRationalTransfer.eval_ofStateSpace B C D hs_den]
      simp only [Matrix.mul_neg, sub_neg_eq_add, Matrix.smul_mul, smul_add, add_assoc, Aℂ, Bℂ, Cℂ,
        Dℂ, M₁₁]
    rw [hCL_char, Matrix.det_fromBlocks₁₁, Matrix.invOf_eq_nonsing_inv, hM₁₁_det, hschur]
    have hfactor := PaperLib.Dynamics.ProperRationalTransfer.aeval_closedLoopPoly_eq_mul_det
      (H := H) (by simpa [H] using hs_den) k
    have hprod_ne : Polynomial.aeval s A.charpoly ^ Fintype.card n ≠ 0 := pow_ne_zero _ hs_den
    exact ⟨fun h0 ↦ (mul_eq_zero.mp h0).elim (fun hA0 ↦ absurd hA0 hs_den)
        (fun hS ↦ by rw [hfactor, hS, mul_zero]),
      fun h0 ↦ (mul_eq_zero.mp (hfactor ▸ h0)).elim (fun hpow0 ↦ absurd hpow0 hprod_ne)
        (fun hS ↦ by rw [hS, mul_zero])⟩
  rw [Matrix.isHurwitzStable_iff]
  exact ⟨fun hCL s hs0 ↦ by_contra fun hre ↦
      not_lt.mpr (not_lt.mp hre) (hCL s ((hdet_eq s (not_lt.mp hre)).mpr hs0)),
    fun hH s hs0 ↦ by_contra fun hre ↦
      not_lt.mpr (not_lt.mp hre) (hH s ((hdet_eq s (not_lt.mp hre)).mp hs0))⟩

/-- **Asymptotic reference tracking and constant-disturbance rejection**: if the integral
closed-loop matrix `PaperLib.Matrix.integralClosedLoopMatrix A B C D k` is Hurwitz stable with
`k ≠ 0`, `r, wy : ℝ → n → ℝ` and `wx : ℝ → m → ℝ` are continuous on `[0, ∞)` with limits
`r(t) → r_inf`, `wx(t) → wx_inf`, and `wy(t) → wy_inf` as `t → ∞`, then any trajectory `(x, z)`
on `[0, ∞)` satisfying `x'(t) = A x(t) + B z(t) + wx(t)` and
`z'(t) = k • (r(t) - (C x(t) + D z(t) + wy(t)))` satisfies
`r(t) - (C x(t) + D z(t) + wy(t)) → 0` as `t → ∞`. -/
theorem tendsto_trackingError_of_isHurwitzStable_integralClosedLoop
    {A : Matrix m m ℝ} {B : Matrix m n ℝ} {C : Matrix n m ℝ} {D : Matrix n n ℝ} {k : ℝ}
    (hCL : (integralClosedLoopMatrix A B C D k).IsHurwitzStable) (hk : k ≠ 0)
    {r wy : ℝ → n → ℝ} {wx : ℝ → m → ℝ} {r_inf wy_inf : n → ℝ} {wx_inf : m → ℝ}
    (hr_cont : ContinuousOn r (Ici 0)) (hwx_cont : ContinuousOn wx (Ici 0))
    (hwy_cont : ContinuousOn wy (Ici 0))
    (hr_lim : Tendsto r atTop (𝓝 r_inf)) (hwx_lim : Tendsto wx atTop (𝓝 wx_inf))
    (hwy_lim : Tendsto wy atTop (𝓝 wy_inf))
    {x : ℝ → m → ℝ} {z : ℝ → n → ℝ}
    (hx : ∀ t ≥ 0, HasDerivWithinAt x (A *ᵥ x t + B *ᵥ z t + wx t) (Ici 0) t)
    (hz : ∀ t ≥ 0, HasDerivWithinAt z (k • (r t - (C *ᵥ x t + D *ᵥ z t + wy t))) (Ici 0) t) :
    Tendsto (fun t ↦ r t - (C *ᵥ x t + D *ᵥ z t + wy t)) atTop (𝓝 0) := by
  let CL := integralClosedLoopMatrix A B C D k
  let rhs_inf : m ⊕ n → ℝ := -(Sum.elim wx_inf (k • (r_inf - wy_inf)))
  obtain ⟨w_inf, hw_inf⟩ := hCL.mulVec_bijective.surjective rhs_inf
  let x_inf : m → ℝ := fun i ↦ w_inf (Sum.inl i); let z_inf : n → ℝ := fun j ↦ w_inf (Sum.inr j)
  have hw_eq : w_inf = Sum.elim x_inf z_inf := funext fun u ↦ by cases u <;> rfl
  have hx_inf : A *ᵥ x_inf + B *ᵥ z_inf + wx_inf = 0 := by
    ext i; have hi := congrFun hw_inf (Sum.inl i)
    simp only [integralClosedLoopMatrix, hw_eq, rhs_inf, Matrix.mulVec, dotProduct,
      Fintype.sum_sum_type, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
      Pi.neg_apply, Sum.elim_inl, Sum.elim_inr] at hi
    simp only [Pi.add_apply, Matrix.mulVec, dotProduct, Pi.zero_apply]; linarith
  have hz_inf : (-k • C) *ᵥ x_inf + (-k • D) *ᵥ z_inf = -(k • (r_inf - wy_inf)) := by
    ext j; simpa [CL, integralClosedLoopMatrix, hw_eq, rhs_inf, Matrix.mulVec, dotProduct,
      Fintype.sum_sum_type] using congrFun hw_inf (Sum.inr j)
  have herr_inf0 : r_inf - (C *ᵥ x_inf + D *ᵥ z_inf + wy_inf) = 0 :=
    (smul_eq_zero.mp (show k • (r_inf - (C *ᵥ x_inf + D *ᵥ z_inf + wy_inf)) = 0 by
      ext j; have hj := congrFun hz_inf j; simp only [Matrix.smul_mulVec, Pi.add_apply,
        Pi.neg_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, neg_mul, Pi.zero_apply] at hj ⊢
      linarith)).resolve_left hk
  let E := EuclideanSpace ℝ (m ⊕ n)
  let eLp : E ≃L[ℝ] (m ⊕ n → ℝ) := PiLp.continuousLinearEquiv 2 ℝ (fun _ ↦ ℝ)
  let δw : ℝ → E := fun t ↦ eLp.symm (Sum.elim (x t) (z t) - w_inf)
  let g : ℝ → E := fun t ↦ eLp.symm
    (Sum.elim (wx t - wx_inf) (k • ((r t - r_inf) - (wy t - wy_inf))))
  let L : E →L[ℝ] E := toEuclideanCLM (𝕜 := ℝ) CL
  have hderiv_w (t : ℝ) (ht : 0 ≤ t) : HasDerivWithinAt δw (L (δw t) + g t) (Ici 0) t := by
    have hpi : HasDerivWithinAt (fun s ↦ Sum.elim (x s) (z s) - w_inf)
        (CL *ᵥ (Sum.elim (x t) (z t) - w_inf) +
          Sum.elim (wx t - wx_inf) (k • ((r t - r_inf) - (wy t - wy_inf)))) (Ici 0) t := by
      rw [hasDerivWithinAt_pi]; rintro (i | j)
      · refine ((hasDerivWithinAt_pi.mp (hx t ht) i).sub_const (x_inf i)).congr_deriv ?_
        rw [show A *ᵥ x t + B *ᵥ z t + wx t =
            A *ᵥ (x t - x_inf) + B *ᵥ (z t - z_inf) + (wx t - wx_inf) by
          simp_rw [Matrix.mulVec_sub]; ext p; have hp := congrFun hx_inf p
          simp only [Pi.add_apply, Pi.sub_apply, Pi.zero_apply] at hp ⊢; linarith]
        simp [CL, integralClosedLoopMatrix, hw_eq, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
      · refine ((hasDerivWithinAt_pi.mp (hz t ht) j).sub_const (z_inf j)).congr_deriv ?_
        rw [show k • (r t - (C *ᵥ x t + D *ᵥ z t + wy t)) = (-k • C) *ᵥ (x t - x_inf) +
            (-k • D) *ᵥ (z t - z_inf) + k • ((r t - r_inf) - (wy t - wy_inf)) by
          simp_rw [Matrix.mulVec_sub, Matrix.smul_mulVec]; ext p; have hp := congrFun herr_inf0 p
          simp only [Pi.smul_apply, Pi.sub_apply, Pi.add_apply, Pi.zero_apply,
            smul_eq_mul, neg_mul] at hp ⊢; linear_combination k * hp]
        simp [CL, integralClosedLoopMatrix, hw_eq, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
    refine ((eLp.symm.toContinuousLinearMap).hasFDerivAt.comp_hasDerivWithinAt t hpi).congr_deriv ?_
    simp only [ContinuousLinearEquiv.coe_coe, map_add, L, g, δw]; rfl
  have hδw_cont : ContinuousOn δw (Ici 0) := fun t ht ↦ (hderiv_w t ht).continuousWithinAt
  have hg_cont : ContinuousOn g (Ici 0) := eLp.symm.continuous.comp_continuousOn
    (continuousOn_pi.2 fun u ↦ by
      cases u with
      | inl i => exact ((continuous_apply i).comp_continuousOn hwx_cont).sub continuousOn_const
      | inr j => exact continuousOn_const.mul ((((continuous_apply j).comp_continuousOn
          hr_cont).sub continuousOn_const).sub (((continuous_apply j).comp_continuousOn
          hwy_cont).sub continuousOn_const)))
  have hsol : ODE.IsLinearCaratheodorySolFrom L g 0 δw :=
    ODE.isLinearCaratheodorySolFrom_iff.mpr ⟨hδw_cont, fun T hT ↦
      ⟨(hg_cont.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc hT.le, fun t ht ↦ by
        have hint : IntervalIntegrable (fun s ↦ L (δw s) + g s) MeasureTheory.volume 0 t :=
          ((L.continuous.comp_continuousOn
            (hδw_cont.mono Icc_subset_Ici_self)).intervalIntegrable_of_Icc ht.1).add
            ((hg_cont.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc ht.1)
        have hderiv : ∀ s ∈ Ioo 0 t, HasDerivAt δw (L (δw s) + g s) s := fun s hs ↦
          (hderiv_w s hs.1.le).hasDerivAt (Ici_mem_nhds hs.1)
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
          (hδw_cont.mono Icc_subset_Ici_self) hderiv hint, add_sub_cancel]⟩⟩
  have hg_lim : Tendsto g atTop (𝓝 0) := by
    have hpi_lim : Tendsto (fun t ↦ Sum.elim (wx t - wx_inf)
        (k • ((r t - r_inf) - (wy t - wy_inf)))) atTop (𝓝 0) := tendsto_pi_nhds.mpr fun u ↦ by
      rcases u with i | j
      · simpa using ((tendsto_pi_nhds.mp hwx_lim) i).sub_const (wx_inf i)
      · simpa using ((((tendsto_pi_nhds.mp hr_lim) j).sub_const (r_inf j)).sub
          (((tendsto_pi_nhds.mp hwy_lim) j).sub_const (wy_inf j))).const_mul k
    simpa only [Function.comp_def, map_zero] using (eLp.symm.continuous.tendsto 0).comp hpi_lim
  have hδw_lim : Tendsto δw atTop (𝓝 0) :=
    ODE.tendsto_zero_of_isLinearCaratheodorySolFrom_of_tendsto_zero
      ((Matrix.isHurwitzStable_toEuclideanCLM_iff CL).mpr hCL) hsol hg_lim
  have hw_lim : Tendsto (fun t ↦ Sum.elim (x t) (z t) - w_inf) atTop (𝓝 0) := by
    simpa only [Function.comp_def, δw, eLp.apply_symm_apply, map_zero] using
      (eLp.continuous.tendsto 0).comp hδw_lim
  have hx_lim : Tendsto x atTop (𝓝 x_inf) := tendsto_pi_nhds.mpr fun i ↦ by
    simpa [x_inf] using ((tendsto_pi_nhds.mp hw_lim) (Sum.inl i)).add_const (x_inf i)
  have hz_lim : Tendsto z atTop (𝓝 z_inf) := tendsto_pi_nhds.mpr fun j ↦ by
    simpa [z_inf] using ((tendsto_pi_nhds.mp hw_lim) (Sum.inr j)).add_const (z_inf j)
  have hCx_lim : Tendsto (fun t ↦ C *ᵥ x t) atTop (𝓝 (C *ᵥ x_inf)) :=
    ((LinearMap.toContinuousLinearMap C.mulVecLin).continuous.tendsto x_inf).comp hx_lim
  have hDz_lim : Tendsto (fun t ↦ D *ᵥ z t) atTop (𝓝 (D *ᵥ z_inf)) :=
    ((LinearMap.toContinuousLinearMap D.mulVecLin).continuous.tendsto z_inf).comp hz_lim
  simpa [herr_inf0] using hr_lim.sub ((hCx_lim.add hDz_lim).add hwy_lim)

end StateSpaceBridge
end PaperLib.Matrix

namespace PaperLib.Dynamics.ProperRationalTransfer

/-- If `A` is Hurwitz stable and `integralClosedLoopMatrix A B C D k` is Hurwitz stable, then
the DC gain matrix `(ofStateSpace A B C D).dcGain` is nonsingular (`det ≠ 0`). -/
theorem det_dcGain_ofStateSpace_ne_zero {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] {A : Matrix m m ℝ} (B : Matrix m n ℝ) (C : Matrix n m ℝ)
    (D : Matrix n n ℝ) {k : ℝ} (hA : A.IsHurwitzStable)
    (hCL : (PaperLib.Matrix.integralClosedLoopMatrix A B C D k).IsHurwitzStable) :
    (ofStateSpace A B C D).dcGain.det ≠ 0 :=
  (isUnit_det_dcGain_of_closedLoopPoly_stable (isOpenLoopStable_ofStateSpace B C D hA) k
    ((PaperLib.Matrix.isHurwitzStable_integralClosedLoopMatrix_iff B C D k hA).mp hCL)).ne_zero

/-- If a state-space realization `ofStateSpace A B C D` with Hurwitz-stable `A` is integral
controllable, then every sufficiently small `k > 0` stabilizes `integralClosedLoopMatrix A B C D k`,
forces both `integralClosedLoopMatrix A B C D k` and `(ofStateSpace A B C D).dcGain` to be
nonsingular, and achieves zero steady-state tracking error for asymptotically constant references
and state/output disturbances on `[0, ∞)`. -/
theorem exists_tracking_gain_ofStateSpace {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] {A : Matrix m m ℝ} {B : Matrix m n ℝ} {C : Matrix n m ℝ}
    {D : Matrix n n ℝ} (hA : A.IsHurwitzStable)
    (hic : (ofStateSpace A B C D).IsIntegralControllable) :
    ∃ kStar > 0, ∀ k, 0 < k → k < kStar →
      (PaperLib.Matrix.integralClosedLoopMatrix A B C D k).IsHurwitzStable ∧
        (PaperLib.Matrix.integralClosedLoopMatrix A B C D k).det ≠ 0 ∧
        (ofStateSpace A B C D).dcGain.det ≠ 0 ∧
        ∀ (r wy : ℝ → n → ℝ) (wx : ℝ → m → ℝ) (r_inf wy_inf : n → ℝ) (wx_inf : m → ℝ),
          ContinuousOn r (Ici 0) → ContinuousOn wx (Ici 0) → ContinuousOn wy (Ici 0) →
          Tendsto r atTop (𝓝 r_inf) → Tendsto wx atTop (𝓝 wx_inf) →
          Tendsto wy atTop (𝓝 wy_inf) →
          ∀ (x : ℝ → m → ℝ) (z : ℝ → n → ℝ),
            (∀ t ≥ 0, HasDerivWithinAt x (A *ᵥ x t + B *ᵥ z t + wx t) (Ici 0) t) →
            (∀ t ≥ 0, HasDerivWithinAt z (k • (r t - (C *ᵥ x t + D *ᵥ z t + wy t))) (Ici 0) t) →
            Tendsto (fun t ↦ r t - (C *ᵥ x t + D *ᵥ z t + wy t)) atTop (𝓝 0) := by
  obtain ⟨_, _, kStar, hkStar, hk_stab⟩ := isIntegralControllable_iff.mp hic
  refine ⟨kStar, hkStar, fun k hk0 hk1 ↦ ?_⟩
  have hCL : (PaperLib.Matrix.integralClosedLoopMatrix A B C D k).IsHurwitzStable :=
    (PaperLib.Matrix.isHurwitzStable_integralClosedLoopMatrix_iff B C D k hA).mpr
      (hk_stab k hk0 hk1).1
  exact ⟨hCL, hCL.det_ne_zero, det_dcGain_ofStateSpace_ne_zero B C D hA hCL,
    fun r wy wx r_inf wy_inf wx_inf hr hwx hwy hrl hwxl hwyl x z hx hz ↦
      PaperLib.Matrix.tendsto_trackingError_of_isHurwitzStable_integralClosedLoop hCL hk0.ne'
        hr hwx hwy hrl hwxl hwyl hx hz⟩

end PaperLib.Dynamics.ProperRationalTransfer

/-! ### 3. Grosdidier–Morari–Holt Criterion and Koppel's Determinant Corollary -/

namespace PaperLib.Matrix
section OpenRHPCriterion
variable {n : Type*} [Fintype n] [DecidableEq n]

private lemma aeval_charpoly_neg_eq (M : Matrix n n ℝ) (z : ℂ) :
    Polynomial.aeval z (-M).charpoly =
      (-1 : ℂ) ^ Fintype.card n * Polynomial.aeval (-z) M.charpoly := by
  rw [PaperLib.Dynamics.ProperRationalTransfer.aeval_charpoly_eq (-M) z,
    PaperLib.Dynamics.ProperRationalTransfer.aeval_charpoly_eq M (-z),
    show z • (1 : Matrix n n ℂ) - (-M).map Complex.ofRealHom =
        -((-z) • (1 : Matrix n n ℂ) - M.map Complex.ofRealHom) by
      ext i j; by_cases hij : i = j <;> simp [hij, Complex.ofRealHom_eq_coe, add_comm],
    Matrix.det_neg]

/-- `(-M).IsHurwitzStable` holds if and only if every complex root of `M.charpoly` lies in the
open right half-plane (`0 < z.re`). -/
theorem isHurwitzStable_neg_iff_forall_charpoly_pos (M : Matrix n n ℝ) :
    (-M).IsHurwitzStable ↔ ∀ z : ℂ, Polynomial.aeval z M.charpoly = 0 → 0 < z.re := by
  rw [Matrix.isHurwitzStable_iff]; refine ⟨fun h z hz ↦ ?_, fun h w hw ↦ ?_⟩
  · simpa using h (-z) (by rw [aeval_charpoly_neg_eq, neg_neg, hz, mul_zero])
  · rw [aeval_charpoly_neg_eq] at hw
    simpa using h (-w) ((mul_eq_zero.mp hw).resolve_left (pow_ne_zero _ (by norm_num)))

/-- `(-M).IsHurwitzStable` holds if and only if every complex eigenvalue `μ` in
`spectrum ℂ (M.map Complex.ofRealHom)` lies in the open right half-plane (`0 < μ.re`). -/
theorem isHurwitzStable_neg_iff_forall_spectrum_pos (M : Matrix n n ℝ) :
    (-M).IsHurwitzStable ↔ ∀ μ ∈ spectrum ℂ (M.map Complex.ofRealHom), 0 < μ.re := by
  rw [isHurwitzStable_neg_iff_forall_charpoly_pos]; refine forall_congr' fun μ ↦ imp_congr_left ?_
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Polynomial.IsRoot.def,
    show M.map Complex.ofRealHom = M.map (algebraMap ℝ ℂ) from rfl,
    Matrix.charpoly_map, Polynomial.eval_map_algebraMap]

/-- **Koppel's determinant corollary**: if `-M` is Hurwitz stable (all eigenvalues of `M` lie in the
open right half-plane), then `0 < M.det`. -/
theorem pos_det_of_neg_isHurwitzStable {M : Matrix n n ℝ} (hM : (-M).IsHurwitzStable) :
    0 < M.det := by
  have h := hM.neg_one_pow_mul_det_pos
  rw [Matrix.det_neg, ← mul_assoc, ← mul_pow] at h; simpa using h

end OpenRHPCriterion
end PaperLib.Matrix

namespace PaperLib.Dynamics
namespace ProperRationalTransfer
section GMHCriterion
variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **Koppel's determinant corollary for transfer matrices**: if `-H.dcGain` is Hurwitz stable,
then `0 < H.dcGain.det`. -/
theorem pos_det_dcGain_of_neg_isHurwitzStable {H : ProperRationalTransfer n}
    (hdc : (-H.dcGain).IsHurwitzStable) : 0 < H.dcGain.det :=
  PaperLib.Matrix.pos_det_of_neg_isHurwitzStable hdc

private lemma tendsto_det_of_entrywise {α : Type*} {F : Filter α}
    {M : α → Matrix n n ℂ} {L : Matrix n n ℂ}
    (hM : ∀ i j, Tendsto (fun a ↦ M a i j) F (𝓝 (L i j))) :
    Tendsto (fun a ↦ (M a).det) F (𝓝 L.det) := by
  simp_rw [Matrix.det_apply']
  exact tendsto_finsetSum _ fun σ _ ↦ Tendsto.const_mul _
    (tendsto_finsetProd _ fun i _ ↦ hM (σ i) i)

private lemma tendsto_det_smul_add_eval {H : ProperRationalTransfer n}
    (hden0 : Polynomial.aeval (0 : ℂ) H.denom ≠ 0) {u w : ℕ → ℂ} {wStar : ℂ}
    (hu : Tendsto u atTop (𝓝 0)) (hw : Tendsto w atTop (𝓝 wStar)) :
    Tendsto (fun l ↦ (w l • (1 : Matrix n n ℂ) + H.eval (u l)).det)
      atTop (𝓝 (wStar • (1 : Matrix n n ℂ) + H.dcGain.map Complex.ofRealHom).det) := by
  refine tendsto_det_of_entrywise fun i j ↦ ?_
  have hev_ij : Tendsto (fun l ↦ H.eval (u l) i j) atTop
      (𝓝 (H.dcGain.map Complex.ofRealHom i j)) := by
    have hev0 : H.eval 0 i j = H.dcGain.map Complex.ofRealHom i j :=
      congrFun (congrFun H.eval_zero i) j
    rw [← hev0]; exact (H.continuousAt_eval_apply hden0 i j).tendsto.comp hu
  by_cases hij : i = j
  · subst hij; simpa [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq] using hw.add hev_ij
  · simpa [hij, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_ne] using hev_ij

private lemma exists_det_ne_zero_near_one :
    ∃ η : ℝ, 0 < η ∧ ∀ A : Matrix n n ℂ,
      (∀ i j, ‖A i j - (1 : Matrix n n ℂ) i j‖ < η) → A.det ≠ 0 := by
  let f : (n × n → ℂ) → ℂ :=
    fun A ↦ ∑ σ : Equiv.Perm n, ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i : n, A (σ i, i)
  have hf : Continuous f := continuous_finsetSum _ fun σ _ ↦ continuous_const.mul
    (continuous_finsetProd _ fun i _ ↦ continuous_apply (σ i, i))
  let idVec : n × n → ℂ := fun p ↦ (1 : Matrix n n ℂ) p.1 p.2
  obtain ⟨η, hη_pos, hη⟩ := Metric.continuousAt_iff.mp (hf.continuousAt (x := idVec)) 1 zero_lt_one
  refine ⟨η, hη_pos, fun A hA hdet0 ↦ ?_⟩
  have hdist : dist (fun p : n × n ↦ A p.1 p.2) idVec < η := by
    rw [dist_pi_lt_iff hη_pos]; rintro ⟨i, j⟩; simpa [idVec, dist_eq_norm] using hA i j
  have hd1 := hη hdist
  rw [show f (fun p : n × n ↦ A p.1 p.2) = A.det from (Matrix.det_apply' A).symm,
    show f idVec = 1 from ((Matrix.det_apply' (1 : Matrix n n ℂ)).symm).trans Matrix.det_one,
    hdet0, dist_zero_left, norm_one] at hd1
  exact lt_irrefl 1 hd1

private lemma exists_vanishing_seq {P : ℝ → Prop}
    (hP : ∀ ε > 0, ∃ k : ℝ, 0 < k ∧ k < ε ∧ P k) :
    ∃ k_r : ℕ → ℝ, (∀ r, 0 < k_r r) ∧ (∀ r, k_r r ≤ 1) ∧ Tendsto k_r atTop (𝓝 0) ∧
      (∀ r, P (k_r r)) := by
  choose k_r hk_pos hk_lt hk_P using fun r : ℕ ↦ hP ((r : ℝ) + 1)⁻¹ (by positivity)
  exact ⟨k_r, hk_pos, fun r ↦ (hk_lt r).le.trans
      (inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) r])),
    squeeze_zero (fun r ↦ (hk_pos r).le) (fun r ↦ (hk_lt r).le)
      (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)),
    hk_P⟩

private lemma exists_radius_closedLoopPoly_ne_zero {H : ProperRationalTransfer n}
    (hprop : H.IsProper) (hmonic : H.denom.Monic) :
    ∃ R : ℝ, 0 < R ∧ ∀ k ∈ Set.Icc (0 : ℝ) 1, ∀ s : ℂ, R < ‖s‖ →
      Polynomial.aeval s (H.closedLoopPoly k) ≠ 0 := by
  rcases isEmpty_or_nonempty n with _ | _
  · exact ⟨1, one_pos, fun k _ s _ ↦ by
      rw [closedLoopPoly, Matrix.det_isEmpty, map_one]; exact one_ne_zero⟩
  obtain ⟨η, hη_pos, hη_det⟩ := exists_det_ne_zero_near_one (n := n)
  let m : ℕ := H.denom.natDegree; let C₁ : ℝ := ∑ t ∈ Finset.range m, |H.denom.coeff t|
  let C₂ : n → n → ℝ := fun i j ↦ ∑ t ∈ Finset.range (m + 1), |(H.numer i j).coeff t|
  let C : ℝ := C₁ + ∑ i : n, ∑ j : n, C₂ i j
  have hC₁_nn : 0 ≤ C₁ := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hC₂_nn (i j : n) : 0 ≤ C₂ i j := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  refine ⟨max 1 ((C + 1) / η), lt_of_lt_of_le one_pos (le_max_left _ _), fun k hk s hs ↦ ?_⟩
  have hs1 : 1 < ‖s‖ := lt_of_le_of_lt (le_max_left _ _) hs
  have hs_ne : s ≠ 0 := norm_pos_iff.mp (one_pos.trans hs1)
  have hC_lt : (C + 1) * ‖s‖⁻¹ < η := by
    rw [← div_eq_mul_inv, div_lt_iff₀ (one_pos.trans hs1)]
    linarith [(div_lt_iff₀ hη_pos).mp (lt_of_le_of_lt (le_max_right _ _) hs)]
  have hterm_le (a : ℝ) (d t : ℕ) (htd : t < d) : ‖(a : ℂ) * s ^ t / s ^ d‖ ≤ |a| * ‖s‖⁻¹ := by
    rw [mul_div_assoc, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    rw [norm_div, norm_pow, norm_pow,
      show ‖s‖ ^ d = ‖s‖ ^ t * ‖s‖ ^ (d - t) from by rw [← pow_add, Nat.add_sub_cancel' htd.le],
      div_mul_eq_div_div, div_self (pow_ne_zero _ (norm_pos_iff.mpr hs_ne).ne'), one_div]
    exact inv_anti₀ (one_pos.trans hs1)
      (by simpa using pow_le_pow_right₀ hs1.le (Nat.sub_pos_of_lt htd))
  have hsum_bound (d : ℕ) (c : ℕ → ℝ) : ‖Polynomial.aeval s (∑ t ∈ Finset.range d,
      Polynomial.C (c t) * Polynomial.X ^ t) / s ^ d‖ ≤ (∑ t ∈ Finset.range d, |c t|) * ‖s‖⁻¹ := by
    rw [map_sum, Finset.sum_div]; refine (norm_sum_le _ _).trans ?_; rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun t ht ↦ by
      simpa [Polynomial.aeval_C, Polynomial.aeval_X, Complex.coe_algebraMap] using
        hterm_le (c t) d t (Finset.mem_range.mp ht)
  have hden_bound : ‖Polynomial.aeval s H.denom / s ^ m - 1‖ ≤ C₁ * ‖s‖⁻¹ := by
    have haeval : Polynomial.aeval s H.denom = s ^ m + Polynomial.aeval s
        (∑ t ∈ Finset.range m, Polynomial.C (H.denom.coeff t) * Polynomial.X ^ t) := by
      dsimp only [m]; conv_lhs => rw [hmonic.as_sum]
      simp
    rw [haeval, add_div, div_self (pow_ne_zero _ hs_ne), add_sub_cancel_left]; exact hsum_bound m _
  let A : Matrix n n ℂ := (s ^ (m + 1))⁻¹ • (Matrix.diagonal (fun _ : n ↦
      s * Polynomial.aeval s H.denom) + (k : ℂ) • H.numer.map (Polynomial.aeval s))
  have hAdet : A.det ≠ 0 := hη_det A fun i j ↦ by
    have hk_abs : |k| ≤ 1 := abs_le.mpr ⟨by linarith [hk.1], hk.2⟩
    have hnum : ‖Polynomial.aeval s (H.numer i j) / s ^ (m + 1)‖ ≤ C₂ i j * ‖s‖⁻¹ := by
      conv_lhs => rw [(H.numer i j).as_sum_range_C_mul_X_pow' (Nat.lt_succ_of_le (hprop i j))]
      exact hsum_bound (m + 1) _
    have hC2_le : C₂ i j ≤ ∑ a : n, ∑ b : n, C₂ a b :=
      (Finset.single_le_sum (fun b _ ↦ hC₂_nn i b) (Finset.mem_univ j)).trans
        (Finset.single_le_sum (fun a _ ↦ Finset.sum_nonneg fun b _ ↦ hC₂_nn a b)
          (Finset.mem_univ i))
    have hbound : ‖A i j - (1 : Matrix n n ℂ) i j‖ ≤ (C₁ + C₂ i j) * ‖s‖⁻¹ := by
      by_cases hij : i = j
      · subst hij
        rw [show A i i - (1 : Matrix n n ℂ) i i = (Polynomial.aeval s H.denom / s ^ m - 1) +
            (k : ℂ) * (Polynomial.aeval s (H.numer i i) / s ^ (m + 1)) by
          simp only [A, Matrix.smul_apply, Matrix.add_apply, Matrix.diagonal_apply_eq,
            Matrix.map_apply, Matrix.one_apply_eq, smul_eq_mul]; field_simp [hs_ne]; ring]
        refine (norm_add_le _ _).trans ?_
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, add_mul]
        exact add_le_add hden_bound
          ((mul_le_mul hk_abs hnum (norm_nonneg _) zero_le_one).trans_eq (one_mul _))
      · rw [show A i j - (1 : Matrix n n ℂ) i j =
            (k : ℂ) * (Polynomial.aeval s (H.numer i j) / s ^ (m + 1)) by
          simp only [A, Matrix.smul_apply, Matrix.add_apply, Matrix.diagonal_apply_ne _ hij,
            Matrix.map_apply, Matrix.one_apply_ne hij, smul_eq_mul, zero_add, sub_zero]
          field_simp [hs_ne], norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact ((mul_le_mul hk_abs hnum (norm_nonneg _) zero_le_one).trans_eq (one_mul _)).trans
          (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hC₁_nn)
            (inv_nonneg.mpr (norm_nonneg _)))
    exact lt_of_le_of_lt (hbound.trans (mul_le_mul_of_nonneg_right (by linarith)
      (inv_nonneg.mpr (norm_nonneg _)))) hC_lt
  have hmat : Matrix.diagonal (fun _ : n ↦ s * Polynomial.aeval s H.denom) +
      (k : ℂ) • H.numer.map (Polynomial.aeval s) = (s ^ (m + 1)) • A := by
    simp only [A, smul_smul, mul_inv_cancel₀ (pow_ne_zero _ hs_ne), one_smul]
  rw [aeval_closedLoopPoly, hmat, Matrix.det_smul]
  exact mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ hs_ne)) hAdet

private lemma tendsto_closedLoopPoly_subseq_zero {H : ProperRationalTransfer n}
    (hstab : H.IsOpenLoopStable) {k_r : ℕ → ℝ} {s_r : ℕ → ℂ} {sStar : ℂ}
    (hk_lim : Tendsto k_r atTop (𝓝 0)) (hs_lim : Tendsto s_r atTop (𝓝 sStar))
    (hsStar_re : 0 ≤ sStar.re)
    (hs_root : ∀ l : ℕ, Polynomial.aeval (s_r l) (H.closedLoopPoly (k_r l)) = 0) : sStar = 0 := by
  have hdet_lim : Tendsto (fun l ↦ Polynomial.aeval (s_r l) (H.closedLoopPoly (k_r l)))
      atTop (𝓝 ((Matrix.diagonal (fun _ : n ↦ sStar * Polynomial.aeval sStar H.denom)).det)) := by
    refine (tendsto_det_of_entrywise fun i j ↦ ?_).congr fun l ↦ (aeval_closedLoopPoly H _ _).symm
    have hnum_l : Tendsto (fun l ↦ (k_r l : ℂ) * Polynomial.aeval (s_r l) (H.numer i j))
        atTop (𝓝 0) := by
      have hkC : Tendsto (fun l ↦ (k_r l : ℂ)) atTop (𝓝 0) := by
        simpa [Function.comp_def] using Complex.continuous_ofReal.continuousAt.tendsto.comp hk_lim
      simpa using hkC.mul ((Polynomial.continuous_aeval (H.numer i j)).continuousAt.tendsto.comp
        hs_lim)
    by_cases hij : i = j
    · subst hij; simpa [Matrix.add_apply, Matrix.diagonal_apply_eq, Matrix.smul_apply,
        Matrix.map_apply] using (hs_lim.mul
          ((Polynomial.continuous_aeval H.denom).continuousAt.tendsto.comp hs_lim)).add hnum_l
    · simpa [hij, Matrix.add_apply, Matrix.diagonal_apply_ne, Matrix.smul_apply,
        Matrix.map_apply] using hnum_l
  have h0 : Tendsto (fun l ↦ Polynomial.aeval (s_r l) (H.closedLoopPoly (k_r l))) atTop
      (𝓝 (0 : ℂ)) := tendsto_const_nhds.congr fun l ↦ (hs_root l).symm
  have hdet_zero := tendsto_nhds_unique h0 hdet_lim
  rw [Matrix.det_diagonal, Finset.prod_const, Finset.card_univ] at hdet_zero
  exact (mul_eq_zero.mp (eq_zero_of_pow_eq_zero hdet_zero.symm)).resolve_right
    (hstab.aeval_ne_zero_of_nonneg_re hsStar_re)

/-- **Grosdidier–Morari–Holt sufficiency theorem**: if `H` is proper and open-loop stable and all
eigenvalues of `H.dcGain` lie in the open right half-plane (`(-H.dcGain).IsHurwitzStable`), then
`H` is integral controllable. -/
theorem isIntegralControllable_of_neg_dcGain_isHurwitzStable {H : ProperRationalTransfer n}
    (hprop : H.IsProper) (hstab : H.IsOpenLoopStable) (hdc : (-H.dcGain).IsHurwitzStable) :
    H.IsIntegralControllable := by
  rw [isIntegralControllable_iff_stable]; refine ⟨hprop, hstab, ?_⟩
  rcases isEmpty_or_nonempty n with hempty | _
  · exact ⟨1, one_pos, fun k _ _ s hs ↦ by
      rw [closedLoopPoly, Matrix.det_isEmpty, map_one] at hs; exact absurd hs one_ne_zero⟩
  by_contra hnot; push Not at hnot
  obtain ⟨k_r, hk_pos, hk_le1, hk_lim, hk_P⟩ := exists_vanishing_seq hnot
  choose s_r hs_root hs_re using hk_P
  obtain ⟨R, _, hR_bound⟩ := exists_radius_closedLoopPoly_ne_zero hprop hstab.1
  have hs_bound (r : ℕ) : s_r r ∈ Metric.closedBall (0 : ℂ) R := by
    rw [Metric.mem_closedBall, dist_zero_right]; by_contra hgt
    exact hR_bound (k_r r) ⟨(hk_pos r).le, hk_le1 r⟩ (s_r r) (not_le.mp hgt) (hs_root r)
  obtain ⟨sStar, _, φ, hφ_mono, hs_lim⟩ := (isCompact_closedBall (0 : ℂ) R).tendsto_subseq hs_bound
  have hsStar0 : sStar = 0 := tendsto_closedLoopPoly_subseq_zero hstab
    (hk_lim.comp hφ_mono.tendsto_atTop) hs_lim (ge_of_tendsto (Complex.continuous_re.continuousAt
      |>.tendsto.comp hs_lim) (Eventually.of_forall fun l ↦ hs_re (φ l))) fun l ↦ hs_root (φ l)
  rw [hsStar0] at hs_lim
  have hden0 : Polynomial.aeval (0 : ℂ) H.denom ≠ 0 := hstab.aeval_ne_zero_of_nonneg_re le_rfl
  have hev_den : ∀ᶠ l in atTop, Polynomial.aeval (s_r (φ l)) H.denom ≠ 0 :=
    ((Polynomial.continuous_aeval H.denom).continuousAt.tendsto.comp hs_lim).eventually_ne hden0
  let w : ℕ → ℂ := fun l ↦ s_r (φ l) / (k_r (φ l) : ℂ)
  have hev_det : ∀ᶠ l in atTop, (w l • (1 : Matrix n n ℂ) + H.eval (s_r (φ l))).det = 0 := by
    filter_upwards [hev_den] with l hl
    have hfac := aeval_closedLoopPoly_eq_mul_det_div (H := H) (hk_pos (φ l)).ne' hl
    rw [hs_root (φ l)] at hfac
    exact (mul_eq_zero.mp hfac.symm).resolve_left
      (pow_ne_zero _ (mul_ne_zero (Complex.ofReal_ne_zero.mpr (hk_pos (φ l)).ne') hl))
  let M : ℝ := 1 + ∑ i : n, ∑ j : n, ‖H.dcGain.map Complex.ofRealHom i j‖
  have hM_pos : 0 < M := by positivity
  have heval_M : ∀ᶠ l in atTop, ∀ i j : n, ‖H.eval (s_r (φ l)) i j‖ ≤ M := by
    have hev_norm : ∀ᶠ l in atTop, ∀ i j : n,
        ‖H.eval (s_r (φ l)) i j‖ ≤ ‖H.dcGain.map Complex.ofRealHom i j‖ + 1 := by
      rw [eventually_all]; intro i; rw [eventually_all]; intro j
      have hev0 : H.eval 0 i j = H.dcGain.map Complex.ofRealHom i j :=
        congrFun (congrFun H.eval_zero i) j
      exact ((by rw [← hev0]; exact ((H.continuousAt_eval_apply hden0 i j).tendsto.comp
        hs_lim).norm : Tendsto (fun l ↦ ‖H.eval (s_r (φ l)) i j‖) atTop
          (𝓝 ‖H.dcGain.map Complex.ofRealHom i j‖))).eventually (Iic_mem_nhds (lt_add_one _))
    refine hev_norm.mono fun l hl i j ↦ (hl i j).trans ?_
    have hsingle := (Finset.single_le_sum (fun b _ ↦
        norm_nonneg (H.dcGain.map Complex.ofRealHom i b)) (Finset.mem_univ j)).trans
      (Finset.single_le_sum (fun a _ ↦ Finset.sum_nonneg fun b _ ↦ norm_nonneg _)
        (Finset.mem_univ i))
    linarith
  obtain ⟨ηw, hηw_pos, hηw_det⟩ := exists_det_ne_zero_near_one (n := n)
  have hw_bdd : ∀ᶠ l in atTop, ‖w l‖ ≤ M / ηw := by
    filter_upwards [hev_det, heval_M] with l hdet hM
    by_contra hgt; push Not at hgt
    have hw_ne : w l ≠ 0 := norm_pos_iff.mp (lt_of_le_of_lt (div_nonneg hM_pos.le hηw_pos.le) hgt)
    let B : Matrix n n ℂ := 1 + (w l)⁻¹ • H.eval (s_r (φ l))
    have hB_det_ne : B.det ≠ 0 := hηw_det B fun i j ↦ by
      rw [show B i j - (1 : Matrix n n ℂ) i j = (w l)⁻¹ * H.eval (s_r (φ l)) i j by simp [B],
        norm_mul, norm_inv]
      have hinv : ‖w l‖⁻¹ < ηw / M := by
        rw [inv_eq_one_div, div_lt_div_iff₀ (norm_pos_iff.mpr hw_ne) hM_pos, one_mul, mul_comm]
        exact (div_lt_iff₀ hηw_pos).mp hgt
      calc ‖w l‖⁻¹ * ‖H.eval (s_r (φ l)) i j‖ ≤ ‖w l‖⁻¹ * M :=
            mul_le_mul_of_nonneg_left (hM i j) (inv_nonneg.mpr (norm_nonneg _))
        _ < (ηw / M) * M := mul_lt_mul_of_pos_right hinv hM_pos
        _ = ηw := div_mul_cancel₀ ηw hM_pos.ne'
    have hfac : (w l • (1 : Matrix n n ℂ) + H.eval (s_r (φ l))).det =
        w l ^ Fintype.card n * B.det := by
      rw [show w l • (1 : Matrix n n ℂ) + H.eval (s_r (φ l)) = w l • B by
        simp only [B, smul_add, smul_smul, mul_inv_cancel₀ hw_ne, one_smul], Matrix.det_smul]
    rw [hdet] at hfac
    exact hB_det_ne ((mul_eq_zero.mp hfac.symm).resolve_left (pow_ne_zero _ hw_ne))
  obtain ⟨L₀, hL₀⟩ := eventually_atTop.mp (hw_bdd.and hev_det)
  let Rw : ℝ := max (M / ηw) (∑ j ∈ Finset.range L₀, ‖w j‖)
  have hw_all (l : ℕ) : w l ∈ Metric.closedBall (0 : ℂ) Rw := by
    rw [Metric.mem_closedBall, dist_zero_right]; by_cases hl : L₀ ≤ l
    · exact (hL₀ l hl).1.trans (le_max_left _ _)
    · exact (Finset.single_le_sum (fun j _ ↦ norm_nonneg (w j))
        (Finset.mem_range.mpr (lt_of_not_ge hl))).trans (le_max_right _ _)
  obtain ⟨wStar, _, ψ, hψ_mono, hw_lim⟩ := (isCompact_closedBall (0 : ℂ) Rw).tendsto_subseq hw_all
  have hwStar_re : 0 ≤ wStar.re := ge_of_tendsto (Complex.continuous_re.continuousAt.tendsto.comp
    hw_lim) (Eventually.of_forall fun m ↦ by
      change 0 ≤ (s_r (φ (ψ m)) / (k_r (φ (ψ m)) : ℂ)).re
      rw [div_eq_mul_inv, ← Complex.ofReal_inv, mul_comm, Complex.re_ofReal_mul]
      exact mul_nonneg (inv_nonneg.mpr (hk_pos (φ (ψ m))).le) (hs_re (φ (ψ m))))
  have hs_sub : Tendsto (fun m ↦ s_r (φ (ψ m))) atTop (𝓝 0) := hs_lim.comp hψ_mono.tendsto_atTop
  have hw_sub : Tendsto (fun m ↦ w (ψ m)) atTop (𝓝 wStar) := hw_lim
  have hdet_w_ev : Tendsto (fun m ↦ (w (ψ m) • (1 : Matrix n n ℂ) + H.eval (s_r (φ (ψ m)))).det)
      atTop (𝓝 (0 : ℂ)) := tendsto_const_nhds.congr' (by
    filter_upwards [eventually_ge_atTop L₀] with m hm
    exact ((hL₀ (ψ m) (hm.trans (hψ_mono.id_le m))).2).symm)
  have hdet_w0 : (wStar • (1 : Matrix n n ℂ) + H.dcGain.map Complex.ofRealHom).det = 0 :=
    tendsto_nhds_unique (tendsto_det_smul_add_eval hden0 hs_sub hw_sub) hdet_w_ev
  have hchar_dc : Polynomial.aeval wStar (-H.dcGain).charpoly = 0 := by
    rw [aeval_charpoly_eq (-H.dcGain) wStar, show wStar • (1 : Matrix n n ℂ) -
        (-H.dcGain).map Complex.ofRealHom = wStar • (1 : Matrix n n ℂ) +
          H.dcGain.map Complex.ofRealHom by
      ext i j; simp [Complex.ofRealHom_eq_coe, sub_eq_add_neg], hdet_w0]
  exact not_lt.mpr hwStar_re (Matrix.isHurwitzStable_iff.mp hdc wStar hchar_dc)

private lemma exists_roots_tuple_of_monic_complex {p : ℝ[X]} (hp : p.Monic) (N : ℕ)
    (hdeg : p.natDegree = N) : ∃ lam : Fin N → ℂ,
      (p.map Complex.ofRealHom = ∏ j : Fin N, (Polynomial.X - Polynomial.C (lam j))) ∧
        ∀ j : Fin N, Polynomial.aeval (lam j) p = 0 := by
  let pC : ℂ[X] := p.map Complex.ofRealHom; have hsplits : pC.Splits := IsAlgClosed.splits pC
  have hcard : pC.roots.card = N := by
    rw [← hdeg, ← hp.natDegree_map Complex.ofRealHom, hsplits.natDegree_eq_card_roots]
  have hlen : pC.roots.toList.length = N := by rw [Multiset.length_toList, hcard]
  let lam : Fin N → ℂ := fun j ↦ pC.roots.toList[j.1]'(j.2.trans_eq hlen.symm)
  have hlist : pC.roots.toList = List.ofFn lam :=
    List.ext_getElem (by simp [hlen]) fun i _ _ ↦ by simp [lam]
  have hprod : pC = ∏ j : Fin N, (Polynomial.X - Polynomial.C (lam j)) := by
    rw [hsplits.eq_prod_roots_of_monic (hp.map Complex.ofRealHom), ← Multiset.coe_toList pC.roots,
      hlist, Multiset.map_coe, Multiset.prod_coe, List.map_ofFn, List.prod_ofFn]; rfl
  refine ⟨lam, hprod, fun j ↦ ?_⟩
  have hmem : lam j ∈ pC.roots := by
    rw [← Multiset.mem_toList, hlist, List.mem_ofFn]; exact ⟨j, rfl⟩
  change Polynomial.aeval (lam j) p = 0; rw [← Polynomial.eval_map_algebraMap]
  exact (Polynomial.isRoot_of_mem_roots hmem).eq_zero

private lemma closedLoopPoly_limit_zero_card {H : ProperRationalTransfer n}
    (hstab : H.IsOpenLoopStable) {N : ℕ} {k_r : ℕ → ℝ} {lam : ℕ → Fin N → ℂ}
    {lamStar : Fin N → ℂ} (hk_lim : Tendsto k_r atTop (𝓝 0))
    (hlam_lim : Tendsto lam atTop (𝓝 lamStar))
    (hlam_prod : ∀ l : ℕ, (H.closedLoopPoly (k_r l)).map Complex.ofRealHom =
      ∏ j : Fin N, (Polynomial.X - Polynomial.C (lam l j))) :
    (Finset.univ.filter (fun j : Fin N ↦ lamStar j = 0)).card = Fintype.card n := by
  have hpoly_lim : ∏ j : Fin N, (Polynomial.X - Polynomial.C (lamStar j)) =
      (Polynomial.X * H.denom.map Complex.ofRealHom) ^ Fintype.card n := by
    refine Polynomial.eq_of_infinite_eval_eq _ _ (Set.infinite_univ.mono fun s _ ↦ ?_)
    have hlhs : Tendsto (fun l ↦ ((H.closedLoopPoly (k_r l)).map Complex.ofRealHom).eval s)
        atTop (𝓝 (∏ j : Fin N, (s - lamStar j))) := by
      have hprod_eval (l : ℕ) : ((H.closedLoopPoly (k_r l)).map Complex.ofRealHom).eval s =
          ∏ j : Fin N, (s - lam l j) := by
        rw [hlam_prod l, Polynomial.eval_prod]; simp [Polynomial.eval_sub]
      simp_rw [hprod_eval]; exact tendsto_finsetProd _ fun j _ ↦
        tendsto_const_nhds.sub ((continuous_apply j).continuousAt.tendsto.comp hlam_lim)
    have hrhs : Tendsto (fun l ↦ ((H.closedLoopPoly (k_r l)).map Complex.ofRealHom).eval s)
        atTop (𝓝 ((s * Polynomial.aeval s H.denom) ^ Fintype.card n)) := by
      have hmap_eval (l : ℕ) : ((H.closedLoopPoly (k_r l)).map Complex.ofRealHom).eval s =
          (Matrix.diagonal (fun _ : n ↦ s * Polynomial.aeval s H.denom) +
            (k_r l : ℂ) • H.numer.map (Polynomial.aeval s)).det := by
        change Polynomial.eval s ((H.closedLoopPoly (k_r l)).map (algebraMap ℝ ℂ)) = _
        rw [Polynomial.eval_map_algebraMap, aeval_closedLoopPoly]
      simp_rw [hmap_eval]
      have hdet : Tendsto (fun l ↦ (Matrix.diagonal (fun _ : n ↦ s * Polynomial.aeval s H.denom) +
            (k_r l : ℂ) • H.numer.map (Polynomial.aeval s)).det)
          atTop (𝓝 (Matrix.diagonal (fun _ : n ↦ s * Polynomial.aeval s H.denom)).det) := by
        refine tendsto_det_of_entrywise fun i j ↦ ?_
        have hkC : Tendsto (fun l ↦ (k_r l : ℂ) * Polynomial.aeval s (H.numer i j))
            atTop (𝓝 0) := by
          have hkC0 : Tendsto (fun l ↦ (k_r l : ℂ)) atTop (𝓝 0) := by
            simpa [Function.comp_def] using
              Complex.continuous_ofReal.continuousAt.tendsto.comp hk_lim
          simpa using hkC0.mul_const _
        by_cases hij : i = j
        · subst hij; simpa [Matrix.add_apply, Matrix.diagonal_apply_eq, Matrix.smul_apply,
            Matrix.map_apply] using
              (tendsto_const_nhds (x := s * Polynomial.aeval s H.denom)).add hkC
        · simpa [hij, Matrix.add_apply, Matrix.diagonal_apply_ne, Matrix.smul_apply,
            Matrix.map_apply] using hkC
      simpa [Matrix.det_diagonal, Finset.prod_const, Finset.card_univ] using hdet
    have heq := tendsto_nhds_unique hlhs hrhs
    rw [show Polynomial.aeval s H.denom = (H.denom.map Complex.ofRealHom).eval s by
      change Polynomial.aeval s H.denom = (H.denom.map (algebraMap ℝ ℂ)).eval s
      rw [Polynomial.eval_map_algebraMap]] at heq
    simpa [Polynomial.eval_prod, Polynomial.eval_pow, Polynomial.eval_mul, Polynomial.eval_X]
      using heq
  have hroots_eq := congrArg Polynomial.roots hpoly_lim
  have hlhs_roots : (∏ j : Fin N, (Polynomial.X - Polynomial.C (lamStar j))).roots =
      Finset.univ.val.map lamStar := by
    rw [Polynomial.roots_prod _ _ (Finset.prod_ne_zero_iff.mpr fun j _ ↦
      Polynomial.X_sub_C_ne_zero _)]; simp [Polynomial.roots_X_sub_C, Multiset.bind_singleton]
  have hD0 : (H.denom.map Complex.ofRealHom).eval 0 ≠ 0 := by
    change (H.denom.map (algebraMap ℝ ℂ)).eval 0 ≠ 0
    rw [Polynomial.eval_map_algebraMap]; exact hstab.aeval_ne_zero_of_nonneg_re le_rfl
  have h0_notMem : (0 : ℂ) ∉ (H.denom.map Complex.ofRealHom).roots :=
    fun hmem ↦ hD0 (Polynomial.isRoot_of_mem_roots hmem)
  have hrhs_roots : ((Polynomial.X * H.denom.map Complex.ofRealHom) ^ Fintype.card n).roots =
      Fintype.card n • ({0} + (H.denom.map Complex.ofRealHom).roots) := by
    rw [Polynomial.roots_pow, Polynomial.roots_mul (mul_ne_zero Polynomial.X_ne_zero
      (hstab.1.map Complex.ofRealHom).ne_zero), Polynomial.roots_X]
  rw [hlhs_roots, hrhs_roots] at hroots_eq
  have hcount := congrArg (Multiset.count (0 : ℂ)) hroots_eq
  have hcount_lhs : Multiset.count (0 : ℂ) (Finset.univ.val.map lamStar) =
      (Finset.univ.filter (fun j : Fin N ↦ lamStar j = 0)).card := by
    rw [Multiset.count_eq_card_filter_eq, show (Finset.univ.val.map lamStar).filter (fun z : ℂ ↦
        (0 : ℂ) = z) = ((Finset.univ.filter (fun j : Fin N ↦ lamStar j = 0)).val).map lamStar by
      rw [Finset.filter_val, Multiset.filter_map]; congr 1; ext j; simp [eq_comm],
      Multiset.card_map, Finset.card_val]
  have hcount_rhs : Multiset.count (0 : ℂ)
      (Fintype.card n • ({0} + (H.denom.map Complex.ofRealHom).roots)) = Fintype.card n := by
    simp [Multiset.count_nsmul, Multiset.count_eq_zero.mpr h0_notMem]
  rw [hcount_lhs, hcount_rhs] at hcount; exact hcount

/-- **Grosdidier–Morari–Holt open-LHP instability theorem (charpoly form)**: if `H` is proper and
open-loop stable and `H.dcGain` has at least one complex eigenvalue `μ` with `μ.re < 0`, then
there exists `k₁ > 0` such that for every `0 < k < k₁`, `H.closedLoopPoly k` has a complex root
with strictly positive real part. -/
theorem exists_pos_re_root_closedLoopPoly_of_neg_re_charpoly {H : ProperRationalTransfer n}
    (hprop : H.IsProper) (hstab : H.IsOpenLoopStable)
    (hneg : ∃ μ : ℂ, Polynomial.aeval μ H.dcGain.charpoly = 0 ∧ μ.re < 0) :
    ∃ k₁ > 0, ∀ k, 0 < k → k < k₁ →
      ∃ s : ℂ, Polynomial.aeval s (H.closedLoopPoly k) = 0 ∧ 0 < s.re := by
  obtain ⟨μ, hμ_root, hμ_re⟩ := hneg
  have hne : Nonempty n := by
    by_contra hempty; rw [not_nonempty_iff] at hempty
    rw [Matrix.charpoly_isEmpty, map_one] at hμ_root; exact one_ne_zero hμ_root
  let N : ℕ := Fintype.card n * (H.denom.natDegree + 1); let w₀ : ℂ := -μ
  have hw₀_re : 0 < w₀.re := by simpa [w₀] using hμ_re
  have hw₀_det : (w₀ • (1 : Matrix n n ℂ) + H.dcGain.map Complex.ofRealHom).det = 0 := by
    rw [aeval_charpoly_eq H.dcGain μ] at hμ_root
    rw [show w₀ • (1 : Matrix n n ℂ) + H.dcGain.map Complex.ofRealHom =
        -(μ • (1 : Matrix n n ℂ) - H.dcGain.map Complex.ofRealHom) by
      ext i j; by_cases hij : i = j <;>
        simp [w₀, hij, Complex.ofRealHom_eq_coe, sub_eq_add_neg]; ring,
      Matrix.det_neg, hμ_root, mul_zero]
  by_contra hnot; push Not at hnot
  obtain ⟨k_r, hk_pos, hk_le1, hk_lim, hk_roots⟩ := exists_vanishing_seq hnot
  obtain ⟨R, _, hR_bound⟩ := exists_radius_closedLoopPoly_ne_zero hprop hstab.1
  have htuple (r : ℕ) := exists_roots_tuple_of_monic_complex
    (closedLoopPoly_monic hprop hstab.1 (k_r r)) N (closedLoopPoly_natDegree hprop hstab.1 (k_r r))
  choose lam hlam_prod hlam_root using htuple
  have hlam_re (r : ℕ) (j : Fin N) : (lam r j).re ≤ 0 := hk_roots r (lam r j) (hlam_root r j)
  have hlam_bdd (r : ℕ) : lam r ∈ Set.univ.pi (fun _ : Fin N ↦ Metric.closedBall (0 : ℂ) R) := by
    intro j _; rw [Metric.mem_closedBall, dist_zero_right]; by_contra hgt
    exact hR_bound (k_r r) ⟨(hk_pos r).le, hk_le1 r⟩ (lam r j) (not_le.mp hgt) (hlam_root r j)
  obtain ⟨lamStar, _, φ, hφ_mono, hlam_lim⟩ :=
    (isCompact_univ_pi fun _ : Fin N ↦ isCompact_closedBall (0 : ℂ) R).tendsto_subseq hlam_bdd
  have hkφ_lim : Tendsto (k_r ∘ φ) atTop (𝓝 0) := hk_lim.comp hφ_mono.tendsto_atTop
  let S₀ : Finset (Fin N) := Finset.univ.filter (fun j ↦ lamStar j = 0)
  have hS₀_card : S₀.card = Fintype.card n :=
    closedLoopPoly_limit_zero_card hstab hkφ_lim hlam_lim (fun l ↦ hlam_prod (φ l))
  let S₁ : Finset (Fin N) := Finset.univ.filter (fun j ↦ lamStar j ≠ 0)
  have hS_disj : Disjoint S₀ S₁ := Finset.disjoint_filter.mpr fun j _ h0 h1 ↦ h1 h0
  have hS_union : S₀ ∪ S₁ = Finset.univ := by ext j; simp [S₀, S₁, em]
  let δ : ℝ := if hS₁ : S₁.Nonempty then (1 / 2 : ℝ) * S₁.inf' hS₁ (fun j ↦ ‖lamStar j‖) else 1
  have hδ_pos : 0 < δ := by
    by_cases hS₁ : S₁.Nonempty
    · simp only [δ, hS₁, ↓reduceDIte]; refine mul_pos (by norm_num) ?_
      rw [Finset.lt_inf'_iff]; exact fun j hj ↦ norm_pos_iff.mpr (Finset.mem_filter.mp hj).2
    · simp only [δ, hS₁, ↓reduceDIte]; exact one_pos
  have hδ_bound : ∀ j ∈ S₁, 2 * δ ≤ ‖lamStar j‖ := fun j hj ↦ by
    have hS₁ : S₁.Nonempty := ⟨j, hj⟩
    simp only [δ, hS₁, ↓reduceDIte]; linarith [Finset.inf'_le (fun i ↦ ‖lamStar i‖) hj]
  have hkw₀_lim : Tendsto (fun l ↦ (k_r (φ l) : ℂ) * w₀) atTop (𝓝 0) := by
    have hkC : Tendsto (fun l ↦ (k_r (φ l) : ℂ)) atTop (𝓝 0) := by
      simpa [Function.comp_def] using Complex.continuous_ofReal.continuousAt.tendsto.comp hkφ_lim
    simpa using hkC.mul_const w₀
  have hev_S₁ : ∀ᶠ l in atTop, ∀ j ∈ S₁, δ ≤ ‖(k_r (φ l) : ℂ) * w₀ - lam (φ l) j‖ := by
    rw [Finset.eventually_all]; intro j hj
    have hdiff : Tendsto (fun l ↦ ‖(k_r (φ l) : ℂ) * w₀ - lam (φ l) j‖) atTop (𝓝 ‖lamStar j‖) := by
      simpa [zero_sub, norm_neg] using
        (hkw₀_lim.sub ((continuous_apply j).continuousAt.tendsto.comp hlam_lim)).norm
    exact hdiff.eventually (Ici_mem_nhds (by linarith [hδ_bound j hj]))
  have hS₀_bound (l : ℕ) (j : Fin N) :
      k_r (φ l) * w₀.re ≤ ‖(k_r (φ l) : ℂ) * w₀ - lam (φ l) j‖ :=
    (by simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      sub_zero]; linarith [hlam_re (φ l) j] : k_r (φ l) * w₀.re ≤
      ((k_r (φ l) : ℂ) * w₀ - lam (φ l) j).re).trans (Complex.re_le_norm _)
  have hlower : ∀ᶠ l in atTop, w₀.re ^ Fintype.card n * δ ^ S₁.card ≤
      ‖Polynomial.aeval ((k_r (φ l) : ℂ) * w₀) (H.closedLoopPoly (k_r (φ l)))‖ /
        k_r (φ l) ^ Fintype.card n := by
    filter_upwards [hev_S₁] with l hl
    have heval_prod : Polynomial.aeval ((k_r (φ l) : ℂ) * w₀) (H.closedLoopPoly (k_r (φ l))) =
        ∏ j : Fin N, ((k_r (φ l) : ℂ) * w₀ - lam (φ l) j) := by
      rw [← Polynomial.eval_map_algebraMap, show (H.closedLoopPoly (k_r (φ l))).map (algebraMap ℝ ℂ)
          = (H.closedLoopPoly (k_r (φ l))).map Complex.ofRealHom from rfl,
        hlam_prod (φ l), Polynomial.eval_prod]; simp [Polynomial.eval_sub]
    rw [heval_prod, norm_prod, le_div_iff₀ (pow_pos (hk_pos _) _)]
    have hprod_S₀ : (k_r (φ l) * w₀.re) ^ Fintype.card n ≤
        ∏ j ∈ S₀, ‖(k_r (φ l) : ℂ) * w₀ - lam (φ l) j‖ := by
      rw [← hS₀_card, ← Finset.prod_const]
      exact Finset.prod_le_prod₀ (fun _ _ ↦ mul_nonneg (hk_pos _).le hw₀_re.le)
        fun j _ ↦ hS₀_bound l j
    have hprod_S₁ : δ ^ S₁.card ≤ ∏ j ∈ S₁, ‖(k_r (φ l) : ℂ) * w₀ - lam (φ l) j‖ := by
      rw [← Finset.prod_const]; exact Finset.prod_le_prod₀ (fun _ _ ↦ hδ_pos.le) fun j hj ↦ hl j hj
    have hmul := mul_le_mul hprod_S₀ hprod_S₁ (pow_nonneg hδ_pos.le _)
      (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)
    rw [mul_pow, ← Finset.prod_union hS_disj, hS_union] at hmul
    linarith [mul_comm (w₀.re ^ Fintype.card n * δ ^ S₁.card) (k_r (φ l) ^ Fintype.card n)]
  have hden0 : Polynomial.aeval (0 : ℂ) H.denom ≠ 0 := hstab.aeval_ne_zero_of_nonneg_re le_rfl
  have hev_den : ∀ᶠ l in atTop, Polynomial.aeval ((k_r (φ l) : ℂ) * w₀) H.denom ≠ 0 :=
    ((Polynomial.continuous_aeval H.denom).continuousAt.tendsto.comp hkw₀_lim).eventually_ne hden0
  have hupper_lim : Tendsto
      (fun l ↦ ‖Polynomial.aeval ((k_r (φ l) : ℂ) * w₀) (H.closedLoopPoly (k_r (φ l)))‖ /
        k_r (φ l) ^ Fintype.card n) atTop (𝓝 0) := by
    have h1 := ((Polynomial.continuous_aeval H.denom).continuousAt.tendsto.comp hkw₀_lim).pow
      (Fintype.card n)
    have h2 := tendsto_det_smul_add_eval hden0 hkw₀_lim (tendsto_const_nhds (x := w₀))
    have hratio : Tendsto (fun l ↦ (Polynomial.aeval ((k_r (φ l) : ℂ) * w₀) H.denom) ^
        Fintype.card n * (w₀ • (1 : Matrix n n ℂ) + H.eval ((k_r (φ l) : ℂ) * w₀)).det)
        atTop (𝓝 0) := by simpa [hw₀_det] using h1.mul h2
    have hnorm : Tendsto (fun l ↦ ‖(Polynomial.aeval ((k_r (φ l) : ℂ) * w₀) H.denom) ^
        Fintype.card n * (w₀ • (1 : Matrix n n ℂ) + H.eval ((k_r (φ l) : ℂ) * w₀)).det‖)
        atTop (𝓝 0) := by simpa using hratio.norm
    refine hnorm.congr' ?_; filter_upwards [hev_den] with l hl
    have hfac := aeval_closedLoopPoly_eq_mul_det_div (H := H) (hk_pos (φ l)).ne' hl
    rw [mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr (hk_pos (φ l)).ne')] at hfac
    rw [hfac, mul_pow, mul_assoc]
    simp only [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (hk_pos (φ l)).le]
    rw [mul_div_cancel_left₀ _ (pow_ne_zero _ (hk_pos (φ l)).ne')]
  exact not_lt.mpr (ge_of_tendsto hupper_lim hlower) (mul_pos (pow_pos hw₀_re _) (pow_pos hδ_pos _))

/-- **Grosdidier–Morari–Holt open-LHP necessity theorem (charpoly form)**: if `H` is proper and
open-loop stable and `H.dcGain` has at least one complex eigenvalue `μ` with `μ.re < 0`, then `H`
is not integral controllable. -/
theorem not_isIntegralControllable_of_exists_neg_re_charpoly {H : ProperRationalTransfer n}
    (hprop : H.IsProper) (hstab : H.IsOpenLoopStable)
    (hneg : ∃ μ : ℂ, Polynomial.aeval μ H.dcGain.charpoly = 0 ∧ μ.re < 0) :
    ¬ H.IsIntegralControllable := by
  rintro hic
  obtain ⟨_, _, kStar, hkStar, hk_stab⟩ := isIntegralControllable_iff.mp hic
  obtain ⟨k₁, hk₁, hk₁_root⟩ :=
    exists_pos_re_root_closedLoopPoly_of_neg_re_charpoly hprop hstab hneg
  obtain ⟨s, hs0, hs_pos⟩ := hk₁_root (min k₁ kStar / 2) (half_pos (lt_min hk₁ hkStar))
    ((half_lt_self (lt_min hk₁ hkStar)).trans_le (min_le_left k₁ kStar))
  exact absurd hs_pos (not_lt.mpr ((hk_stab (min k₁ kStar / 2) (half_pos (lt_min hk₁ hkStar))
    ((half_lt_self (lt_min hk₁ hkStar)).trans_le (min_le_right k₁ kStar))).1 s hs0).le)

private lemma exists_neg_re_charpoly_of_spectrum {M : Matrix n n ℝ}
    (hneg : ∃ μ ∈ spectrum ℂ (M.map Complex.ofRealHom), μ.re < 0) :
    ∃ μ : ℂ, Polynomial.aeval μ M.charpoly = 0 ∧ μ.re < 0 := by
  obtain ⟨μ, hμ, hre⟩ := hneg
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Polynomial.IsRoot.def] at hμ
  change (M.map (algebraMap ℝ ℂ)).charpoly.eval μ = 0 at hμ
  rw [Matrix.charpoly_map, Polynomial.eval_map_algebraMap] at hμ; exact ⟨μ, hμ, hre⟩

/-- **Grosdidier–Morari–Holt open-LHP instability theorem (spectrum form)**: if `H` is proper and
open-loop stable and `spectrum ℂ (H.dcGain.map Complex.ofRealHom)` contains an eigenvalue `μ` with
`μ.re < 0`, then for all sufficiently small `k > 0`, `H.closedLoopPoly k` has a root with
strictly positive real part. -/
theorem exists_pos_re_root_closedLoopPoly_of_neg_re_spectrum {H : ProperRationalTransfer n}
    (hprop : H.IsProper) (hstab : H.IsOpenLoopStable)
    (hneg : ∃ μ ∈ spectrum ℂ (H.dcGain.map Complex.ofRealHom), μ.re < 0) :
    ∃ k₁ > 0, ∀ k, 0 < k → k < k₁ →
      ∃ s : ℂ, Polynomial.aeval s (H.closedLoopPoly k) = 0 ∧ 0 < s.re :=
  exists_pos_re_root_closedLoopPoly_of_neg_re_charpoly hprop hstab
    (exists_neg_re_charpoly_of_spectrum hneg)

/-- **Grosdidier–Morari–Holt open-LHP necessity theorem (spectrum form)**: if `H` is proper and
open-loop stable and `spectrum ℂ (H.dcGain.map Complex.ofRealHom)` contains an eigenvalue `μ` with
`μ.re < 0`, then `H` is not integral controllable. -/
theorem not_isIntegralControllable_of_exists_neg_re_spectrum {H : ProperRationalTransfer n}
    (hprop : H.IsProper) (hstab : H.IsOpenLoopStable)
    (hneg : ∃ μ ∈ spectrum ℂ (H.dcGain.map Complex.ofRealHom), μ.re < 0) :
    ¬ H.IsIntegralControllable :=
  not_isIntegralControllable_of_exists_neg_re_charpoly hprop hstab
    (exists_neg_re_charpoly_of_spectrum hneg)

end GMHCriterion
end ProperRationalTransfer

/-! ### 4. Imaginary-Axis Boundary Sharpness -/

section ImaginaryAxisSharpness

private noncomputable def imagAxisSystem (c : ℝ) : ProperRationalTransfer (Fin 2) where
  denom := Polynomial.X + 1
  numer := Matrix.of fun i j : Fin 2 ↦ match i, j with
    | 0, 1 => 1 + Polynomial.C c * Polynomial.X
    | 1, 0 => -1
    | _, _ => 0

private lemma isProper_imagAxisSystem (c : ℝ) : (imagAxisSystem c).IsProper := by
  rw [ProperRationalTransfer.isProper_iff]; intro i j
  have hdeg_den : (Polynomial.X + (1 : ℝ[X])).natDegree = 1 := by compute_degree!
  have hdeg_lin : (1 + Polynomial.C c * Polynomial.X).natDegree ≤ 1 :=
    (Polynomial.natDegree_add_le _ _).trans
      (max_le (by simp) ((Polynomial.natDegree_C_mul_le _ _).trans (by simp)))
  dsimp [imagAxisSystem]; rw [hdeg_den]
  fin_cases i <;> fin_cases j <;> first | exact hdeg_lin | simp

private lemma isOpenLoopStable_imagAxisSystem (c : ℝ) : (imagAxisSystem c).IsOpenLoopStable := by
  rw [ProperRationalTransfer.isOpenLoopStable_iff]; dsimp [imagAxisSystem]
  refine ⟨Polynomial.monic_X_add_C 1, fun s hs ↦ ?_⟩
  rw [eq_neg_of_add_eq_zero_left (by simpa using hs : s + 1 = 0)]; simp

private lemma dcGain_imagAxisSystem (c : ℝ) :
    (imagAxisSystem c).dcGain = Matrix.of ![![(0 : ℝ), 1], ![-1, 0]] := by
  ext i j; have hden0 : (Polynomial.X + (1 : ℝ[X])).eval 0 = 1 := by simp
  dsimp [imagAxisSystem]; rw [ProperRationalTransfer.dcGain_apply]; dsimp
  rw [hden0, inv_one, one_mul]; fin_cases i <;> fin_cases j <;> simp

private lemma mem_spectrum_dcGain_imagAxisSystem_iff (c : ℝ) (μ : ℂ) :
    μ ∈ spectrum ℂ ((imagAxisSystem c).dcGain.map Complex.ofRealHom) ↔
      μ = Complex.I ∨ μ = -Complex.I := by
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Polynomial.IsRoot.def]
  change ((imagAxisSystem c).dcGain.map (algebraMap ℝ ℂ)).charpoly.eval μ = 0 ↔ _
  rw [Matrix.charpoly_map, Polynomial.eval_map_algebraMap,
    ProperRationalTransfer.aeval_charpoly_eq, dcGain_imagAxisSystem, Matrix.det_fin_two]
  have hfac : μ * μ + 1 = (μ - Complex.I) * (μ + Complex.I) := by
    calc μ * μ + 1 = μ ^ 2 - Complex.I ^ 2 := by rw [Complex.I_sq]; ring
      _ = (μ - Complex.I) * (μ + Complex.I) := by ring
  trans (μ - Complex.I) * (μ + Complex.I) = 0
  · refine iff_of_eq (congrArg (· = 0) ?_)
    simpa [Complex.ofRealHom_eq_coe, sub_neg_eq_add] using hfac
  · rw [mul_eq_zero, sub_eq_zero, add_eq_zero_iff_eq_neg]

private lemma aeval_closedLoopPoly_imagAxisSystem (c k : ℝ) (s : ℂ) :
    Polynomial.aeval s ((imagAxisSystem c).closedLoopPoly k) =
      (s * (s + 1)) ^ 2 + (k : ℂ) ^ 2 * (1 + (c : ℂ) * s) := by
  rw [ProperRationalTransfer.aeval_closedLoopPoly, Matrix.det_fin_two]
  simp [imagAxisSystem]; ring

private lemma isIntegralControllable_imagAxisSystem_three :
    (imagAxisSystem 3).IsIntegralControllable := by
  rw [ProperRationalTransfer.isIntegralControllable_iff_stable]
  refine ⟨isProper_imagAxisSystem 3, isOpenLoopStable_imagAxisSystem 3,
    Real.sqrt 2 / 3, by positivity, fun k hk0 hk1 s hs ↦ ?_⟩
  rw [aeval_closedLoopPoly_imagAxisSystem] at hs
  have hquartic : s ^ 4 + (2 : ℂ) * s ^ 3 + (1 : ℂ) * s ^ 2 +
      ((3 * k ^ 2 : ℝ) : ℂ) * s + ((k ^ 2 : ℝ) : ℂ) = 0 := by
    push_cast; norm_num at hs; linear_combination hs
  refine (Polynomial.forall_re_neg_of_quartic_iff_minimal 2 1 (3 * k ^ 2) (k ^ 2)).mpr
    ⟨by norm_num, by positivity, by positivity, ?_⟩ s hquartic
  have hsqrt2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hk3 : 3 * k < Real.sqrt 2 := by linarith
  have hk_sq : 9 * k ^ 2 < 2 := by nlinarith [Real.sqrt_nonneg 2, hk3]
  nlinarith [mul_neg_of_pos_of_neg (sq_pos_of_pos hk0) (sub_neg.mpr hk_sq)]

private lemma exists_pos_re_root_imagAxisSystem_zero {k : ℝ} (hk : 0 < k) :
    ∃ s : ℂ, Polynomial.aeval s ((imagAxisSystem 0).closedLoopPoly k) = 0 ∧ 0 < s.re := by
  let f : ℝ → ℝ := fun σ ↦ (2 * σ + 1) ^ 2 * (σ ^ 2 + σ)
  have hf_cont : Continuous f := ((continuous_const.mul continuous_id).add continuous_const).pow 2
    |>.mul ((continuous_id.pow 2).add continuous_id)
  obtain ⟨σ, hσ_mem, hσ_eq⟩ := intermediate_value_Ioo hk.le hf_cont.continuousOn
    (show k ^ 2 ∈ Ioo (f 0) (f k) from ⟨by simp only [f]; nlinarith, by simp only [f]; nlinarith⟩)
  have h2σ_pos : 0 < 2 * σ + 1 := by linarith [hσ_mem.1]
  let ω : ℝ := k / (2 * σ + 1); let s : ℂ := ⟨σ, ω⟩; refine ⟨s, ?_, hσ_mem.1⟩
  rw [aeval_closedLoopPoly_imagAxisSystem]; simp only [Complex.ofReal_zero, zero_mul, add_zero,
    mul_one]
  have hs_id : s * (s + 1) = Complex.I * (k : ℂ) := by
    have hω_mul : (2 * σ + 1) * ω = k := mul_div_cancel₀ k h2σ_pos.ne'
    apply Complex.ext
    · simp only [s, Complex.mul_re, Complex.add_re, Complex.one_re, Complex.add_im, Complex.one_im,
        Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
      have hsq : ω ^ 2 = σ ^ 2 + σ := by
        dsimp only [ω, f] at hσ_eq ⊢; field_simp [h2σ_pos.ne']; linarith
      linarith
    · simp only [s, Complex.mul_im, Complex.add_re, Complex.one_re, Complex.add_im, Complex.one_im,
        Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, add_zero,
        one_mul]; linear_combination hω_mul
  rw [hs_id, mul_pow, Complex.I_sq]; ring

private lemma not_isIntegralControllable_imagAxisSystem_zero :
    ¬ (imagAxisSystem 0).IsIntegralControllable := by
  intro hic; obtain ⟨_, _, kStar, hkStar, hk_stab⟩ :=
    ProperRationalTransfer.isIntegralControllable_iff.mp hic
  obtain ⟨s, hs0, hs_pos⟩ := exists_pos_re_root_imagAxisSystem_zero (half_pos hkStar)
  exact absurd hs_pos (not_lt.mpr ((hk_stab (kStar / 2) (half_pos hkStar) (half_lt_self hkStar)).1
    s hs0).le)

/-- **Imaginary-axis boundary sharpness theorem**: there exist proper, open-loop stable `2 × 2`
rational transfer matrices `H₁` and `H₂` sharing the DC gain matrix `[[0, 1], [-1, 0]]`, whose
complex spectrum `{i, -i}` lies on the imaginary axis, such that `H₁` is integral controllable
while for every `k > 0`, `H₂.closedLoopPoly k` admits a complex root with strictly positive real
part (and hence `H₂` is not integral controllable). -/
theorem exists_isIntegralControllable_and_not_of_imagAxis_dcGain :
    ∃ H₁ H₂ : ProperRationalTransfer (Fin 2),
      H₁.IsProper ∧ H₁.IsOpenLoopStable ∧ H₂.IsProper ∧ H₂.IsOpenLoopStable ∧
      H₁.dcGain = Matrix.of ![![(0 : ℝ), 1], ![-1, 0]] ∧
      H₂.dcGain = Matrix.of ![![(0 : ℝ), 1], ![-1, 0]] ∧
      (∀ μ ∈ spectrum ℂ (H₁.dcGain.map Complex.ofRealHom), μ = Complex.I ∨ μ = -Complex.I) ∧
      Complex.I ∈ spectrum ℂ (H₁.dcGain.map Complex.ofRealHom) ∧
      (-Complex.I) ∈ spectrum ℂ (H₁.dcGain.map Complex.ofRealHom) ∧
      H₁.IsIntegralControllable ∧
      (∀ k : ℝ, 0 < k → ∃ s : ℂ, Polynomial.aeval s (H₂.closedLoopPoly k) = 0 ∧ 0 < s.re) ∧
      ¬ H₂.IsIntegralControllable :=
  ⟨imagAxisSystem 3, imagAxisSystem 0, isProper_imagAxisSystem 3, isOpenLoopStable_imagAxisSystem 3,
    isProper_imagAxisSystem 0, isOpenLoopStable_imagAxisSystem 0,
    dcGain_imagAxisSystem 3, dcGain_imagAxisSystem 0,
    fun μ hμ ↦ (mem_spectrum_dcGain_imagAxisSystem_iff 3 μ).mp hμ,
    (mem_spectrum_dcGain_imagAxisSystem_iff 3 Complex.I).mpr (Or.inl rfl),
    (mem_spectrum_dcGain_imagAxisSystem_iff 3 (-Complex.I)).mpr (Or.inr rfl),
    isIntegralControllable_imagAxisSystem_three,
    fun _ hk ↦ exists_pos_re_root_imagAxisSystem_zero hk,
    not_isIntegralControllable_imagAxisSystem_zero⟩

end ImaginaryAxisSharpness
end PaperLib.Dynamics
end
