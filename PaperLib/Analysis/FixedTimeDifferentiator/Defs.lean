/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.ODE.FixedTimeLyapunov
public import PaperLib.Analysis.ODE.Observability
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.SpecificCodomains.Pi

/-!
# Observer Companion Matrices and Uniform Differentiator Inclusions

Foundational matrix-gain and set-valued differentiator definitions in `PaperLib.Matrix` and
`PaperLib.ODE`, proved under standard Lean axioms:

1. **Observer companion matrices and Hurwitz gains** (`PaperLib.Matrix.observerCompanion`,
   `PaperLib.Matrix.charpoly_observerCompanion`, `PaperLib.ODE.IsHurwitzObserverGains`,
   `PaperLib.ODE.IsHurwitzObserverGains.pos`, `PaperLib.ODE.binomialObserverGains`,
   `PaperLib.ODE.isHurwitzObserverGains_binomialObserverGains`):
   characteristic polynomial $\det(s I_m - A_k) = s^m + \sum_{j=1}^m k_j s^{m - j}$, positivity
   of Hurwitz observer gains, and binomial gains $(s + c)^m$ for $c > 0$.
2. **Angulo–Moreno–Fridman uniform differentiator inclusion and sliding-manifold invariance**
   (`PaperLib.ODE.differentiatorSwitch`, `PaperLib.ODE.uniformDifferentiatorField`,
   `PaperLib.ODE.IsUniformDifferentiatorSol`, `PaperLib.ODE.signalJet`,
   `PaperLib.ODE.lipschitzWith_iteratedDeriv_sub_one_of_contDiff`,
   `PaperLib.ODE.isNonautDiffInclusionSolFrom_signalJet_of_lipschitz`,
   `PaperLib.ODE.isNonautDiffInclusionSolFrom_signalJet_of_contDiff`,
   `PaperLib.ODE.not_isNonautDiffInclusionSolOn_signalJet_id`):
   switching schedule $\theta_{T_u}(t)$, non-autonomous Filippov inclusion with nonempty convex
   values, exact forward invariance of the true derivative jet on $[T_u, \infty)$ when
   $|y^{(m)}| \le L \le \kappa_m$, and pre-switching failure on $[0, T_u]$.

## Main declarations

- `PaperLib.Matrix.observerCompanion`, `PaperLib.Matrix.observerCompanion_apply`,
  `PaperLib.Matrix.observerCompanion_mulVec_apply`, `PaperLib.Matrix.charpoly_observerCompanion`.
- `PaperLib.ODE.IsHurwitzObserverGains`, `PaperLib.ODE.isHurwitzObserverGains_iff`,
  `PaperLib.ODE.isHurwitzObserverGains_iff_aeval`,
  `PaperLib.ODE.isHurwitzObserverGains_fin_one_iff`, `PaperLib.ODE.IsHurwitzObserverGains.pos`,
  `PaperLib.ODE.not_isHurwitzObserverGains_of_nonpos`, `PaperLib.ODE.binomialObserverGains`,
  `PaperLib.ODE.binomialObserverGains_apply`, `PaperLib.ODE.binomialObserverGains_poly_eq`,
  `PaperLib.ODE.isHurwitzObserverGains_binomialObserverGains`.
- `PaperLib.ODE.differentiatorSwitch`, `PaperLib.ODE.differentiatorSwitch_def`,
  `PaperLib.ODE.differentiatorSwitch_of_lt`, `PaperLib.ODE.differentiatorSwitch_self`,
  `PaperLib.ODE.differentiatorSwitch_of_gt`, `PaperLib.ODE.differentiatorSwitch_nonneg`,
  `PaperLib.ODE.differentiatorSwitch_le_one`, `PaperLib.ODE.measurable_differentiatorSwitch`.
- `PaperLib.ODE.uniformDifferentiatorField`, `PaperLib.ODE.mem_uniformDifferentiatorField_iff`,
  `PaperLib.ODE.uniformDifferentiatorField_nonempty`,
  `PaperLib.ODE.convex_uniformDifferentiatorField`, `PaperLib.ODE.IsUniformDifferentiatorSol`,
  `PaperLib.ODE.isUniformDifferentiatorSol_iff`,
  `PaperLib.ODE.IsUniformDifferentiatorSol.continuousOn`.
- `PaperLib.ODE.signalJet`, `PaperLib.ODE.signalJet_apply`, `PaperLib.ODE.continuous_signalJet`,
  `PaperLib.ODE.lipschitzWith_iteratedDeriv_sub_one_of_contDiff`,
  `PaperLib.ODE.isNonautDiffInclusionSolFrom_signalJet_of_lipschitz`,
  `PaperLib.ODE.isNonautDiffInclusionSolFrom_signalJet_of_contDiff`,
  `PaperLib.ODE.not_isNonautDiffInclusionSolOn_signalJet_id`,
  `PaperLib.ODE.not_isUniformDifferentiatorSol_signalJet_id`.

## References

- M. T. Angulo, J. A. Moreno, and L. Fridman, *Robust exact uniformly convergent arbitrary order
  differentiator*, Automatica J. IFAC 49 (2013), no. 8, 2489–2495.
- A. Levant, *Higher-order sliding modes, differentiation and output-feedback control*,
  Internat. J. Control 76 (2003), no. 9–10, 924–941.
- A. F. Filippov, *Differential Equations with Discontinuous Righthand Sides*, Mathematics and its
  Applications, vol. 18, Kluwer Academic Publishers (Springer), Dordrecht, 1988.
- W. Lu, X. Liu, and T. Chen, *A note on finite-time and fixed-time stability*, Neural Networks
  81 (2016), 11–15.
-/

public section

open Filter MeasureTheory Metric ODE Polynomial Set
open scoped Matrix NNReal Topology

/-! ## 1. Observer Companion Matrices and Hurwitz Observer Gains -/

namespace PaperLib.Matrix

section ObserverCompanion

/-- Observer companion matrix $A_k \in \mathbb{R}^{m \times m}$ with negated gains `-k i` in
column `0` and `1` on the first superdiagonal. -/
@[expose] def observerCompanion {m : ℕ} (k : Fin m → ℝ) : _root_.Matrix (Fin m) (Fin m) ℝ :=
  _root_.Matrix.of fun i j ↦
    (if j.val = 0 then -k i else 0) + (if i.val + 1 = j.val then 1 else 0)

@[simp, grind =] theorem observerCompanion_apply {m : ℕ} (k : Fin m → ℝ) (i j : Fin m) :
    observerCompanion k i j =
      (if j.val = 0 then -k i else 0) + (if i.val + 1 = j.val then 1 else 0) := rfl

/-- Coordinatewise action `(PaperLib.Matrix.observerCompanion k *ᵥ σ) i` of an observer companion
matrix. -/
theorem observerCompanion_mulVec_apply {m : ℕ} (k : Fin m → ℝ) (σ : Fin m → ℝ) (i : Fin m) :
    (observerCompanion k *ᵥ σ) i =
      if h : i.val + 1 < m then -k i * σ ⟨0, i.pos⟩ + σ ⟨i.val + 1, h⟩
      else -k i * σ ⟨0, i.pos⟩ := by
  rw [_root_.Matrix.mulVec, dotProduct]
  simp_rw [observerCompanion_apply, add_mul, Finset.sum_add_distrib]
  have hfirst : (∑ j : Fin m, (if j.val = 0 then -k i else 0) * σ j) = -k i * σ ⟨0, i.pos⟩ := by
    rw [Finset.sum_eq_single (⟨0, i.pos⟩ : Fin m)]
    · simp
    · intro j _ hj; simp [show j.val ≠ 0 from fun h0 ↦ hj (Fin.ext h0)]
    · intro hmem; exact absurd (Finset.mem_univ (⟨0, i.pos⟩ : Fin m)) hmem
  rw [hfirst]
  by_cases h : i.val + 1 < m
  · rw [dite_eq_left h, Finset.sum_eq_single (⟨i.val + 1, h⟩ : Fin m)]
    · simp
    · intro j _ hj; simp [show i.val + 1 ≠ j.val from fun hv ↦ hj (Fin.ext hv.symm)]
    · intro hmem; exact absurd (Finset.mem_univ (⟨i.val + 1, h⟩ : Fin m)) hmem
  · rw [dite_eq_right h, Finset.sum_eq_zero fun j _ ↦ by
        simp [show i.val + 1 ≠ j.val from fun hv ↦ h (hv ▸ j.isLt)], add_zero]

/-- Exact characteristic polynomial of the observer companion matrix:
`(observerCompanion k).charpoly = X ^ m + ∑ i : Fin m, C (k i) * X ^ (m - 1 - i.val)`. -/
theorem charpoly_observerCompanion {m : ℕ} (k : Fin m → ℝ) :
    (observerCompanion k).charpoly =
      Polynomial.X ^ m + ∑ i : Fin m, Polynomial.C (k i) * Polynomial.X ^ (m - 1 - i.val) := by
  cases m with
  | zero =>
    rw [_root_.Matrix.charpoly, _root_.Matrix.det_isEmpty, pow_zero, Finset.univ_eq_empty,
      Finset.sum_empty, add_zero]
  | succ n =>
    induction n with
    | zero =>
      rw [_root_.Matrix.charpoly, _root_.Matrix.det_fin_one, _root_.Matrix.charmatrix_apply_eq,
        observerCompanion_apply]
      simp [map_neg, sub_neg_eq_add]
    | succ p ih =>
      rw [_root_.Matrix.charpoly,
        _root_.Matrix.det_succ_row (observerCompanion k).charmatrix (Fin.last (p + 1)),
        Fin.sum_univ_castSucc, Fin.sum_univ_succ]
      have hmid : (∑ j : Fin p, (-1 : ℝ[X]) ^ ((Fin.last (p + 1) : ℕ) + (j.succ.castSucc : ℕ)) *
          (observerCompanion k).charmatrix (Fin.last (p + 1)) j.succ.castSucc *
          ((observerCompanion k).charmatrix.submatrix (Fin.last (p + 1)).succAbove
            j.succ.castSucc.succAbove).det) = 0 := Finset.sum_eq_zero fun j _ ↦ by
        have hne : Fin.last (p + 1) ≠ j.succ.castSucc :=
          Fin.ne_of_val_ne (by simp only [Fin.val_last, Fin.val_castSucc, Fin.val_succ]; omega)
        have hsup : (Fin.last (p + 1)).val + 1 ≠ j.succ.castSucc.val := by
          simp only [Fin.val_last, Fin.val_castSucc, Fin.val_succ]; omega
        rw [_root_.Matrix.charmatrix_apply_ne _ _ _ hne, observerCompanion_apply,
          ite_eq_right (by simp), ite_eq_right hsup, add_zero, map_zero, neg_zero, mul_zero,
          zero_mul]
      have hfirst : (-1 : ℝ[X]) ^ ((Fin.last (p + 1) : ℕ) + ((0 : Fin (p + 1)).castSucc : ℕ)) *
          (observerCompanion k).charmatrix (Fin.last (p + 1)) (0 : Fin (p + 1)).castSucc *
          ((observerCompanion k).charmatrix.submatrix (Fin.last (p + 1)).succAbove
            (0 : Fin (p + 1)).castSucc.succAbove).det = Polynomial.C (k (Fin.last (p + 1))) := by
        have hcent0 : (observerCompanion k).charmatrix (Fin.last (p + 1))
            (0 : Fin (p + 1)).castSucc = Polynomial.C (k (Fin.last (p + 1))) := by
          rw [_root_.Matrix.charmatrix_apply_ne _ _ _ (Fin.ne_of_val_ne (by simp)),
            observerCompanion_apply, ite_eq_left (by simp), ite_eq_right (by simp), add_zero,
            map_neg, neg_neg]
        have hsub0 : ((observerCompanion k).charmatrix.submatrix (Fin.last (p + 1)).succAbove
            (0 : Fin (p + 1)).castSucc.succAbove).det = (-1 : ℝ[X]) ^ (p + 1) := by
          have hz : (0 : Fin (p + 1)).castSucc = (0 : Fin (p + 2)) := rfl
          rw [Fin.succAbove_last, hz, Fin.succAbove_zero]
          let B := (observerCompanion k).charmatrix.submatrix Fin.castSucc Fin.succ
          have hB_low : B.IsLowerTriangular := fun a b hab ↦ by
            have hlt : a.val < b.val := OrderDual.toDual_lt_toDual.mp hab
            have hne : a.castSucc ≠ b.succ :=
              Fin.ne_of_val_ne (by simp only [Fin.val_castSucc, Fin.val_succ]; omega)
            have hsup : a.castSucc.val + 1 ≠ b.succ.val := by
              simp only [Fin.val_castSucc, Fin.val_succ]; omega
            dsimp only [B]
            rw [_root_.Matrix.submatrix_apply, _root_.Matrix.charmatrix_apply_ne _ _ _ hne,
              observerCompanion_apply, ite_eq_right (by simp), ite_eq_right hsup, add_zero,
              map_zero, neg_zero]
          rw [show (observerCompanion k).charmatrix.submatrix Fin.castSucc Fin.succ = B from rfl,
            _root_.Matrix.det_of_isLowerTriangular B hB_low]
          have hdiag : ∀ a : Fin (p + 1), B a a = (-1 : ℝ[X]) := fun a ↦ by
            have hne : a.castSucc ≠ a.succ :=
              Fin.ne_of_val_ne (by simp only [Fin.val_castSucc, Fin.val_succ]; omega)
            dsimp only [B]
            rw [_root_.Matrix.submatrix_apply, _root_.Matrix.charmatrix_apply_ne _ _ _ hne,
              observerCompanion_apply, ite_eq_right (by simp), ite_eq_left (by simp), zero_add,
              map_one]
          simp [hdiag]
        have hcast0 : ((0 : Fin (p + 1)).castSucc : ℕ) = 0 := rfl
        rw [hcent0, hsub0, Fin.val_last, hcast0, add_zero, mul_right_comm, ← mul_pow]; simp
      have hlast : (-1 : ℝ[X]) ^ ((Fin.last (p + 1) : ℕ) + (Fin.last (p + 1) : ℕ)) *
          (observerCompanion k).charmatrix (Fin.last (p + 1)) (Fin.last (p + 1)) *
          ((observerCompanion k).charmatrix.submatrix (Fin.last (p + 1)).succAbove
            (Fin.last (p + 1)).succAbove).det = Polynomial.X ^ (p + 1 + 1) +
            ∑ i : Fin (p + 1), Polynomial.C (k i.castSucc) * Polynomial.X ^ (p + 1 - i.val) := by
        have hsign : (-1 : ℝ[X]) ^ ((Fin.last (p + 1) : ℕ) + (Fin.last (p + 1) : ℕ)) = 1 := by
          rw [Fin.val_last, ← two_mul, pow_mul]; norm_num
        have hdiag_last : (observerCompanion k).charmatrix (Fin.last (p + 1))
            (Fin.last (p + 1)) = Polynomial.X := by
          rw [_root_.Matrix.charmatrix_apply_eq, observerCompanion_apply, ite_eq_right (by simp),
            ite_eq_right (by simp), add_zero, map_zero, sub_zero]
        let k' : Fin (p + 1) → ℝ := fun i ↦ k i.castSucc
        have hsub_last : (observerCompanion k).charmatrix.submatrix (Fin.last (p + 1)).succAbove
            (Fin.last (p + 1)).succAbove = (observerCompanion k').charmatrix := by
          rw [Fin.succAbove_last]; ext a b
          by_cases hab : a = b
          · subst hab; simp [_root_.Matrix.charmatrix_apply_eq, observerCompanion_apply, k']
          · simp [_root_.Matrix.charmatrix_apply_ne _ _ _ hab,
              _root_.Matrix.charmatrix_apply_ne _ _ _ (fun h ↦ hab (Fin.castSucc_injective _ h)),
              observerCompanion_apply, k']
        rw [hsign, one_mul, hdiag_last, hsub_last]
        have hih := ih k'; rw [_root_.Matrix.charpoly] at hih
        rw [hih, mul_add, ← pow_succ', Finset.mul_sum]; congr 1
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hpow : (Polynomial.X : ℝ[X]) * Polynomial.X ^ (p + 1 - 1 - i.val) =
            Polynomial.X ^ (p + 1 - i.val) := by
          have hi : i.val ≤ p := Nat.lt_succ_iff.mp i.isLt
          rw [← pow_succ']; congr 1; omega
        rw [mul_left_comm, hpow]
      rw [hmid, add_zero, hfirst, hlast]; conv_rhs => rw [Fin.sum_univ_castSucc]
      have htail : Polynomial.C (k (Fin.last (p + 1))) *
          Polynomial.X ^ (p + 1 + 1 - 1 - (Fin.last (p + 1)).val) =
          Polynomial.C (k (Fin.last (p + 1))) := by simp
      have hhead : (∑ i : Fin (p + 1), Polynomial.C (k i.castSucc) *
          Polynomial.X ^ (p + 1 + 1 - 1 - i.castSucc.val)) =
          ∑ i : Fin (p + 1), Polynomial.C (k i.castSucc) * Polynomial.X ^ (p + 1 - i.val) :=
        Finset.sum_congr rfl fun i _ ↦ by simp only [Fin.val_castSucc]; rfl
      rw [htail, hhead]; ring

end ObserverCompanion

end PaperLib.Matrix

namespace PaperLib.ODE

section HurwitzObserverGains

/-- A gain vector `k : Fin m → ℝ` satisfies the Hurwitz observer gain condition if its observer
companion matrix `PaperLib.Matrix.observerCompanion k` is Hurwitz stable. -/
@[expose] def IsHurwitzObserverGains {m : ℕ} (k : Fin m → ℝ) : Prop :=
  _root_.Matrix.IsHurwitzStable (Matrix.observerCompanion k)

@[simp, grind =] theorem isHurwitzObserverGains_iff {m : ℕ} {k : Fin m → ℝ} :
    IsHurwitzObserverGains k ↔ _root_.Matrix.IsHurwitzStable (Matrix.observerCompanion k) :=
  Iff.rfl

/-- Polynomial-root characterization of `PaperLib.ODE.IsHurwitzObserverGains`. -/
theorem isHurwitzObserverGains_iff_aeval {m : ℕ} (k : Fin m → ℝ) :
    IsHurwitzObserverGains k ↔ ∀ z : ℂ, Polynomial.aeval z (Polynomial.X ^ m +
      ∑ i : Fin m, Polynomial.C (k i) * Polynomial.X ^ (m - 1 - i.val)) = 0 → z.re < 0 := by
  rw [isHurwitzObserverGains_iff, _root_.Matrix.isHurwitzStable_iff,
    Matrix.charpoly_observerCompanion]

/-- First-order (`m = 1`) Hurwitz observer gain equivalence: `IsHurwitzObserverGains k ↔ 0 < k 0`.
-/
theorem isHurwitzObserverGains_fin_one_iff (k : Fin 1 → ℝ) :
    IsHurwitzObserverGains k ↔ 0 < k 0 := by
  rw [isHurwitzObserverGains_iff_aeval,
    show Polynomial.X ^ 1 + ∑ i : Fin 1, Polynomial.C (k i) * Polynomial.X ^ (1 - 1 - i.val) =
      Polynomial.X + Polynomial.C (k 0) by simp]
  refine ⟨fun h ↦ ?_, fun hk z hz ↦ ?_⟩
  · simpa only [Complex.neg_re, Complex.ofReal_re, neg_lt_zero] using h (-(k 0 : ℂ)) (by simp)
  · have hzeq : z = -(k 0 : ℂ) := eq_neg_of_add_eq_zero_left (by simpa using hz)
    simpa only [hzeq, Complex.neg_re, Complex.ofReal_re, neg_lt_zero] using hk

private lemma coeff_pos_mul {p q : ℝ[X]}
    (hp : ∀ j ≤ p.natDegree, 0 < p.coeff j) (hq : ∀ j ≤ q.natDegree, 0 < q.coeff j) :
    ∀ j ≤ (p * q).natDegree, 0 < (p * q).coeff j := by
  have hp0 : p ≠ 0 := fun h ↦ by have := hp 0 (Nat.zero_le _); simp [h] at this
  have hq0 : q ≠ 0 := fun h ↦ by have := hq 0 (Nat.zero_le _); simp [h] at this
  rw [Polynomial.natDegree_mul hp0 hq0]; intro j hj; rw [Polynomial.coeff_mul]
  have hp_nn : ∀ a, 0 ≤ p.coeff a := fun a ↦ (le_or_gt a p.natDegree).elim
    (fun ha ↦ (hp a ha).le) fun ha ↦ (Polynomial.coeff_eq_zero_of_natDegree_lt ha).ge
  have hq_nn : ∀ b, 0 ≤ q.coeff b := fun b ↦ (le_or_gt b q.natDegree).elim
    (fun hb ↦ (hq b hb).le) fun hb ↦ (Polynomial.coeff_eq_zero_of_natDegree_lt hb).ge
  let a₁ := min j p.natDegree
  exact Finset.sum_pos' (fun x _ ↦ mul_nonneg (hp_nn x.1) (hq_nn x.2))
    ⟨(a₁, j - a₁), Finset.mem_antidiagonal.mpr (by dsimp only [a₁]; omega),
      mul_pos (hp a₁ (min_le_right _ _)) (hq (j - a₁) (by dsimp only [a₁]; omega))⟩

private lemma aeval_conj_real_poly (p : ℝ[X]) (z : ℂ) :
    Polynomial.aeval (star z) p = star (Polynomial.aeval z p) := by
  rw [Polynomial.aeval_eq_sum_range, Polynomial.aeval_eq_sum_range, star_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by
    rw [star_smul, star_pow, star_trivial (p.coeff k), Complex.star_def]

private lemma quadratic_dvd_of_aeval_zero {p : ℝ[X]} {z : ℂ} (hz : Polynomial.aeval z p = 0)
    (hzim : z.im ≠ 0) :
    let q : ℝ[X] := Polynomial.X ^ 2 + Polynomial.C (-2 * z.re) * Polynomial.X +
      Polynomial.C (Complex.normSq z)
    q.Monic ∧ q.natDegree = 2 ∧ p = (p /ₘ q) * q := by
  intro q
  let t : ℝ[X] := Polynomial.C (-2 * z.re) * Polynomial.X + Polynomial.C (Complex.normSq z)
  have hlt_q : t.natDegree < (Polynomial.X ^ 2 : ℝ[X]).natDegree := by
    rw [Polynomial.natDegree_X_pow]; dsimp only [t]; compute_degree!
  have hlt_deg : t.degree < ((2 : ℕ) : WithBot ℕ) := Polynomial.degree_le_natDegree.trans_lt
    (WithBot.coe_lt_coe.mpr (hlt_q.trans_eq (Polynomial.natDegree_X_pow 2)))
  have hq_mon : q.Monic := by
    rw [show q = Polynomial.X ^ 2 + (Polynomial.C (-2 * z.re) * Polynomial.X +
      Polynomial.C (Complex.normSq z)) by dsimp only [q]; ring]
    exact Polynomial.monic_X_pow_add hlt_deg
  have hq_deg : q.natDegree = 2 := by
    rw [show q = Polynomial.X ^ 2 + (Polynomial.C (-2 * z.re) * Polynomial.X +
      Polynomial.C (Complex.normSq z)) by dsimp only [q]; ring,
      Polynomial.natDegree_add_eq_left_of_natDegree_lt hlt_q, Polynomial.natDegree_X_pow]
  have hq_ne1 : q ≠ 1 := fun h1 ↦ by
    have hd := congrArg Polynomial.natDegree h1; rw [hq_deg, Polynomial.natDegree_one] at hd; omega
  have hq_z : Polynomial.aeval z q = 0 := by
    simp only [q, map_add, map_mul, map_pow, Polynomial.aeval_X, Polynomial.aeval_C,
      Complex.coe_algebraMap]
    apply Complex.ext <;>
      [simp [sq, Complex.normSq_apply]; simp [sq, Complex.normSq_apply]] <;> ring
  let r := p %ₘ q
  have hr_deg : r.natDegree < 2 := hq_deg ▸ Polynomial.natDegree_modByMonic_lt p hq_mon hq_ne1
  have hrem_eq : ∀ w : ℂ, Polynomial.aeval w q = 0 → Polynomial.aeval w p = 0 →
      Polynomial.aeval w r = 0 := fun w hqw hpw ↦ by
    have hev := congrArg (Polynomial.aeval w) (Polynomial.modByMonic_add_div p q)
    rw [map_add, map_mul, hqw, zero_mul, add_zero] at hev; exact hev.trans hpw
  have hr_z := hrem_eq z hq_z hz
  have hr_c := hrem_eq (star z) (by rw [aeval_conj_real_poly, hq_z, star_zero])
    (by rw [aeval_conj_real_poly, hz, star_zero])
  have hr_form : r = Polynomial.C (r.coeff 0) + Polynomial.C (r.coeff 1) * Polynomial.X := by
    ext k; rcases Nat.lt_trichotomy k 1 with hk0 | rfl | hk1
    · obtain rfl : k = 0 := by omega
      simp
    · simp
    · simp only [Polynomial.coeff_add, Polynomial.coeff_C, ite_eq_right (by omega : k ≠ 0),
        Polynomial.coeff_C_mul_X, zero_add]; rw [ite_eq_right (by omega : k ≠ 1)]
      exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : r.natDegree < k)
  have hz_ne : z - star z ≠ 0 := fun h0 ↦ hzim (by
    have him := congrArg Complex.im h0
    rw [Complex.sub_im, Complex.star_def, Complex.conj_im, Complex.zero_im] at him; linarith)
  have hc1 : r.coeff 1 = 0 := by
    rw [hr_form] at hr_z hr_c
    simp only [map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_X,
      Complex.coe_algebraMap] at hr_z hr_c
    have hsub : (r.coeff 1 : ℂ) * (z - star z) = 0 := by linear_combination hr_z - hr_c
    exact (mul_eq_zero.mp hsub).elim (fun hc ↦ by exact_mod_cast hc) (fun hzc ↦ absurd hzc hz_ne)
  have hc0 : r.coeff 0 = 0 := by
    rw [hr_form] at hr_z
    simp only [map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_X,
      Complex.coe_algebraMap] at hr_z
    rw [hc1] at hr_z; exact_mod_cast (by simpa using hr_z : (r.coeff 0 : ℂ) = 0)
  have hr0 : r = 0 := by rw [hr_form, hc0, hc1]; simp
  refine ⟨hq_mon, hq_deg, ?_⟩
  have hdm := Polynomial.modByMonic_add_div p q; change r + q * (p /ₘ q) = p at hdm
  rw [hr0, zero_add, mul_comm] at hdm; exact hdm.symm

private lemma coeff_pos_of_monic_roots_re_neg :
    ∀ (n : ℕ) (p : ℝ[X]), p.natDegree = n → p.Monic →
      (∀ z : ℂ, Polynomial.aeval z p = 0 → z.re < 0) → ∀ j ≤ p.natDegree, 0 < p.coeff j := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro p hdeg hmon hroots j hj
    rcases eq_or_ne n 0 with rfl | hn0
    · obtain rfl : j = 0 := by omega
      simp [Polynomial.eq_one_of_monic_natDegree_zero hmon hdeg]
    · have hmap_mon : (p.map (algebraMap ℝ ℂ)).Monic := hmon.map (algebraMap ℝ ℂ)
      have hmap_deg : (p.map (algebraMap ℝ ℂ)).natDegree = n := by
        rwa [Polynomial.natDegree_map_eq_of_injective (algebraMap ℝ ℂ).injective]
      have hmap_deg0 : (p.map (algebraMap ℝ ℂ)).degree ≠ 0 := by
        rw [Polynomial.degree_eq_natDegree hmap_mon.ne_zero, hmap_deg]; exact_mod_cast hn0
      obtain ⟨z, hz⟩ := IsAlgClosed.exists_root (p.map (algebraMap ℝ ℂ)) hmap_deg0
      have haeval_z : Polynomial.aeval z p = 0 := by
        simpa [Polynomial.IsRoot, Polynomial.aeval_def, Polynomial.eval_map] using hz
      have hz_re : z.re < 0 := hroots z haeval_z
      by_cases hzim : z.im = 0
      · have hr_root : p.IsRoot z.re := by
          rw [show z = (z.re : ℂ) from Complex.ext rfl hzim] at haeval_z
          have hcast : Polynomial.aeval (algebraMap ℝ ℂ z.re) p =
              algebraMap ℝ ℂ (p.eval z.re) := by
            rw [Polynomial.aeval_algebraMap_apply, Polynomial.aeval_def,
              Algebra.algebraMap_self, Polynomial.eval₂_id]
          change Polynomial.aeval (algebraMap ℝ ℂ z.re) p = 0 at haeval_z
          rwa [hcast, map_eq_zero_iff _ (algebraMap ℝ ℂ).injective] at haeval_z
        let q := Polynomial.X - Polynomial.C z.re
        have hq_mon : q.Monic := Polynomial.monic_X_sub_C z.re
        have hq_deg : q.natDegree = 1 := Polynomial.natDegree_X_sub_C z.re
        have hdiv : p = (p /ₘ q) * q := by
          have hrem : p %ₘ q = 0 := (Polynomial.modByMonic_eq_zero_iff_dvd hq_mon).mpr
            (Polynomial.dvd_iff_isRoot.mpr hr_root)
          have hdm := Polynomial.modByMonic_add_div p q
          rw [hrem, zero_add, mul_comm] at hdm; exact hdm.symm
        have hdiv_mon : (p /ₘ q).Monic := hq_mon.of_mul_monic_right (hdiv ▸ hmon)
        have hdiv_deg : (p /ₘ q).natDegree = n - 1 := by
          have hm := congrArg Polynomial.natDegree hdiv
          rw [hdeg, Polynomial.natDegree_mul hdiv_mon.ne_zero hq_mon.ne_zero, hq_deg] at hm; omega
        have ih_q := ih (n - 1) (by omega) (p /ₘ q) hdiv_deg hdiv_mon
          fun w hw ↦ hroots w (by rw [hdiv, map_mul, hw, zero_mul])
        have hq_pos : ∀ i ≤ q.natDegree, 0 < q.coeff i := fun i hi ↦ by
          rw [hq_deg] at hi; rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
          · simp [q]; linarith
          · simp [q]
        rw [hdiv] at hj ⊢; exact coeff_pos_mul ih_q hq_pos j hj
      · obtain ⟨hq_mon, hq_deg, hdiv⟩ := quadratic_dvd_of_aeval_zero haeval_z hzim
        let q : ℝ[X] := Polynomial.X ^ 2 + Polynomial.C (-2 * z.re) * Polynomial.X +
          Polynomial.C (Complex.normSq z)
        change p = (p /ₘ q) * q at hdiv
        have hdiv_mon : (p /ₘ q).Monic := hq_mon.of_mul_monic_right (hdiv ▸ hmon)
        have hdiv_deg : (p /ₘ q).natDegree = n - 2 := by
          have hm := congrArg Polynomial.natDegree hdiv
          rw [hdeg, Polynomial.natDegree_mul hdiv_mon.ne_zero hq_mon.ne_zero, hq_deg] at hm; omega
        have ih_q := ih (n - 2) (by omega) (p /ₘ q) hdiv_deg hdiv_mon
          fun w hw ↦ hroots w (by rw [hdiv, map_mul, hw, zero_mul])
        have hq_pos : ∀ i ≤ q.natDegree, 0 < q.coeff i := fun i hi ↦ by
          rw [hq_deg] at hi
          rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;>
            simp only [q, Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_C_mul,
              Polynomial.coeff_X, Polynomial.coeff_C] <;> norm_num
          · exact fun h0 ↦ hzim ((congrArg Complex.im h0).trans Complex.zero_im)
          · linarith
        rw [hdiv] at hj ⊢; exact coeff_pos_mul ih_q hq_pos j hj

/-- Every Hurwitz observer gain vector `k : Fin m → ℝ` has strictly positive coordinates. -/
theorem IsHurwitzObserverGains.pos {m : ℕ} {k : Fin m → ℝ}
    (hk : IsHurwitzObserverGains k) (i : Fin m) : 0 < k i := by
  rw [isHurwitzObserverGains_iff_aeval] at hk
  let P : ℝ[X] := Polynomial.X ^ m +
    ∑ j : Fin m, Polynomial.C (k j) * Polynomial.X ^ (m - 1 - j.val)
  have hlt : (∑ j : Fin m, Polynomial.C (k j) * Polynomial.X ^ (m - 1 - j.val)).natDegree <
      (Polynomial.X ^ m : ℝ[X]).natDegree := by
    rw [Polynomial.natDegree_X_pow]
    refine (Polynomial.natDegree_sum_le _ _).trans_lt ((Finset.sup_lt_iff i.pos).mpr fun j _ ↦ ?_)
    calc (Polynomial.C (k j) * Polynomial.X ^ (m - 1 - j.val)).natDegree
        ≤ (Polynomial.C (k j)).natDegree + (Polynomial.X ^ (m - 1 - j.val)).natDegree :=
          Polynomial.natDegree_mul_le
      _ ≤ 0 + (m - 1 - j.val) := by rw [Polynomial.natDegree_C, Polynomial.natDegree_X_pow]
      _ < m := by omega
  have hdeg_lt : (∑ j : Fin m, Polynomial.C (k j) * Polynomial.X ^ (m - 1 - j.val)).degree <
      (m : WithBot ℕ) := Polynomial.degree_le_natDegree.trans_lt
    (WithBot.coe_lt_coe.mpr (hlt.trans_eq (Polynomial.natDegree_X_pow m)))
  have hmon : P.Monic := Polynomial.monic_X_pow_add hdeg_lt
  have hdeg : P.natDegree = m := by rw [show P = Polynomial.X ^ m + _ from rfl,
    Polynomial.natDegree_add_eq_left_of_natDegree_lt hlt, Polynomial.natDegree_X_pow]
  have hi_lt : i.val < m := i.isLt
  have hcoeff : P.coeff (m - 1 - i.val) = k i := by
    simp only [P, Polynomial.coeff_add, Polynomial.coeff_X_pow]
    rw [ite_eq_right (by omega : m - 1 - i.val ≠ m), zero_add, Polynomial.finsetSum_coeff,
      Finset.sum_eq_single i]
    · simp
    · intro j _ hj; have hj_lt := j.isLt
      rw [Polynomial.coeff_C_mul_X_pow, ite_eq_right (fun heq ↦ hj (Fin.ext (by omega)))]
    · intro hmem; exact absurd (Finset.mem_univ i) hmem
  rw [← hcoeff]
  exact coeff_pos_of_monic_roots_re_neg m P hdeg hmon hk (m - 1 - i.val) (by rw [hdeg]; omega)

/-- Any gain vector with a nonpositive entry fails `PaperLib.ODE.IsHurwitzObserverGains`. -/
theorem not_isHurwitzObserverGains_of_nonpos {m : ℕ} {k : Fin m → ℝ} {i : Fin m}
    (hi : k i ≤ 0) : ¬ IsHurwitzObserverGains k := fun h ↦ not_le_of_gt (h.pos i) hi

/-- Binomial Hurwitz observer gain family $k^{(m, c)}_i = \binom{m}{i+1} c^{i+1}$. -/
@[expose] def binomialObserverGains (m : ℕ) (c : ℝ) (i : Fin m) : ℝ :=
  (m.choose (i.val + 1) : ℝ) * c ^ (i.val + 1)

@[simp, grind =] theorem binomialObserverGains_apply (m : ℕ) (c : ℝ) (i : Fin m) :
    binomialObserverGains m c i = (m.choose (i.val + 1) : ℝ) * c ^ (i.val + 1) := rfl

/-- Binomial factorization identity for the observer companion characteristic polynomial of
`PaperLib.ODE.binomialObserverGains m c`. -/
theorem binomialObserverGains_poly_eq (m : ℕ) (c : ℝ) :
    Polynomial.X ^ m +
        ∑ i : Fin m, Polynomial.C (binomialObserverGains m c i) * Polynomial.X ^ (m - 1 - i.val) =
      (Polynomial.X + Polynomial.C c) ^ m := by
  rw [add_comm Polynomial.X (Polynomial.C c), add_pow, Finset.sum_range_succ']
  simp only [pow_zero, Nat.sub_zero, one_mul, Nat.choose_zero_right, Nat.cast_one, mul_one]
  rw [add_comm]; congr 1; simp_rw [binomialObserverGains_apply]
  rw [Fin.sum_univ_eq_sum_range (fun j ↦
    Polynomial.C ((m.choose (j + 1) : ℝ) * c ^ (j + 1)) * Polynomial.X ^ (m - 1 - j))]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_mul, map_pow, Nat.sub_sub, add_comm 1 j, map_natCast]; ring

/-- Every `c > 0` yields Hurwitz observer gains via `PaperLib.ODE.binomialObserverGains m c`. -/
theorem isHurwitzObserverGains_binomialObserverGains (m : ℕ) {c : ℝ} (hc : 0 < c) :
    IsHurwitzObserverGains (binomialObserverGains m c) := by
  rw [isHurwitzObserverGains_iff_aeval, binomialObserverGains_poly_eq]
  intro z hz
  have hpow : (z + (c : ℂ)) ^ m = 0 := by
    simpa only [map_pow, map_add, Polynomial.aeval_X, Polynomial.aeval_C,
      Complex.coe_algebraMap] using hz
  have hzeq : z = -(c : ℂ) := eq_neg_of_add_eq_zero_left (eq_zero_of_pow_eq_zero hpow)
  simpa only [hzeq, Complex.neg_re, Complex.ofReal_re, neg_lt_zero] using hc

/-- Non-vacuous instantiation of `PaperLib.ODE.IsHurwitzObserverGains` via
`PaperLib.ODE.binomialObserverGains 2 1`. -/
example : IsHurwitzObserverGains (binomialObserverGains 2 1) :=
  isHurwitzObserverGains_binomialObserverGains 2 zero_lt_one

end HurwitzObserverGains

/-! ## 2. Uniform Differentiator Inclusion and Sliding-Manifold Invariance -/

section UniformDifferentiator

/-- Switching schedule $\theta_{T_u}(t) = \frac{1}{2}(\mathrm{sgn}_0(t - T_u) + 1)$, equal to `0`
for `t < Tu`, `1/2` at `t = Tu`, and `1` for `t > Tu`. -/
@[expose] noncomputable def differentiatorSwitch (Tu t : ℝ) : ℝ :=
  (scalarSgn (t - Tu) + 1) / 2

theorem differentiatorSwitch_def (Tu t : ℝ) :
    differentiatorSwitch Tu t = (scalarSgn (t - Tu) + 1) / 2 := rfl

@[simp] theorem differentiatorSwitch_of_lt {Tu t : ℝ} (ht : t < Tu) :
    differentiatorSwitch Tu t = 0 := by
  rw [differentiatorSwitch_def, scalarSgn_of_neg (sub_neg.mpr ht)]; norm_num

@[simp] theorem differentiatorSwitch_self (Tu : ℝ) : differentiatorSwitch Tu Tu = 1 / 2 := by
  rw [differentiatorSwitch_def, sub_self, scalarSgn_zero, zero_add]

@[simp] theorem differentiatorSwitch_of_gt {Tu t : ℝ} (ht : Tu < t) :
    differentiatorSwitch Tu t = 1 := by
  rw [differentiatorSwitch_def, scalarSgn_of_pos (sub_pos.mpr ht)]; norm_num

/-- Nonnegativity of `PaperLib.ODE.differentiatorSwitch`. -/
theorem differentiatorSwitch_nonneg (Tu t : ℝ) : 0 ≤ differentiatorSwitch Tu t := by
  rcases lt_trichotomy t Tu with h | rfl | h
  · rw [differentiatorSwitch_of_lt h]
  · rw [differentiatorSwitch_self]; norm_num
  · rw [differentiatorSwitch_of_gt h]; norm_num

/-- Upper bound `PaperLib.ODE.differentiatorSwitch Tu t ≤ 1`. -/
theorem differentiatorSwitch_le_one (Tu t : ℝ) : differentiatorSwitch Tu t ≤ 1 := by
  rcases lt_trichotomy t Tu with h | rfl | h
  · rw [differentiatorSwitch_of_lt h]; norm_num
  · rw [differentiatorSwitch_self]; norm_num
  · rw [differentiatorSwitch_of_gt h]

/-- Measurability of `PaperLib.ODE.differentiatorSwitch Tu` for every switching time `Tu : ℝ`. -/
theorem measurable_differentiatorSwitch (Tu : ℝ) : Measurable (differentiatorSwitch Tu) := by
  have heq : differentiatorSwitch Tu =
      fun t : ℝ ↦ if Tu < t then (1 : ℝ) else if t < Tu then 0 else 1 / 2 := by
    ext t; rcases lt_trichotomy t Tu with h | rfl | h
    · rw [differentiatorSwitch_of_lt h, ite_eq_right (not_lt.mpr h.le), ite_eq_left h]
    · rw [differentiatorSwitch_self, ite_eq_right (lt_irrefl _), ite_eq_right (lt_irrefl _)]
    · rw [differentiatorSwitch_of_gt h, ite_eq_left h]
  rw [heq]; exact Measurable.ite measurableSet_Ioi measurable_const
    (Measurable.ite measurableSet_Iio measurable_const measurable_const)

/-- Set-valued right-hand side of the $m$-th order Angulo–Moreno–Fridman uniform differentiator
inclusion driven by the measured signal `yHat`. -/
@[expose] noncomputable def uniformDifferentiatorField (m : ℕ) (Tu α : ℝ) (κ k : Fin m → ℝ)
    (yHat : ℝ → ℝ) (t : ℝ) (z : Fin m → ℝ) : Set (Fin m → ℝ) :=
  {v : Fin m → ℝ | ∀ i : Fin m,
    let e₁ := z ⟨0, i.pos⟩ - yHat t
    let θ := differentiatorSwitch Tu t
    if h : i.val + 1 < m then
      v i = -κ i * θ * signedRpow (((m - (i.val + 1) : ℕ) : ℝ) / (m : ℝ)) e₁ -
          k i * (1 - θ) * signedRpow (((m : ℝ) + α * ((i.val + 1 : ℕ) : ℝ)) / (m : ℝ)) e₁ +
          z ⟨i.val + 1, h⟩
    else
      ∃ s ∈ setValuedSgn e₁, v i = -κ i * θ * s - k i * (1 - θ) * signedRpow (1 + α) e₁}

@[grind =] theorem mem_uniformDifferentiatorField_iff {m : ℕ} {Tu α : ℝ}
    {κ k : Fin m → ℝ} {yHat : ℝ → ℝ} {t : ℝ} {z v : Fin m → ℝ} :
    v ∈ uniformDifferentiatorField m Tu α κ k yHat t z ↔
      ∀ i : Fin m,
        let e₁ := z ⟨0, i.pos⟩ - yHat t
        let θ := differentiatorSwitch Tu t
        if h : i.val + 1 < m then
          v i = -κ i * θ * signedRpow (((m - (i.val + 1) : ℕ) : ℝ) / (m : ℝ)) e₁ -
              k i * (1 - θ) *
                signedRpow (((m : ℝ) + α * ((i.val + 1 : ℕ) : ℝ)) / (m : ℝ)) e₁ +
              z ⟨i.val + 1, h⟩
        else ∃ s ∈ setValuedSgn e₁,
          v i = -κ i * θ * s - k i * (1 - θ) * signedRpow (1 + α) e₁ := Iff.rfl

/-- Every value `PaperLib.ODE.uniformDifferentiatorField m Tu α κ k yHat t z` is nonempty. -/
theorem uniformDifferentiatorField_nonempty (m : ℕ) (Tu α : ℝ) (κ k : Fin m → ℝ)
    (yHat : ℝ → ℝ) (t : ℝ) (z : Fin m → ℝ) :
    (uniformDifferentiatorField m Tu α κ k yHat t z).Nonempty := by
  refine ⟨fun i ↦
    let e₁ := z ⟨0, i.pos⟩ - yHat t; let θ := differentiatorSwitch Tu t
    if h : i.val + 1 < m then
      -κ i * θ * signedRpow (((m - (i.val + 1) : ℕ) : ℝ) / (m : ℝ)) e₁ -
        k i * (1 - θ) * signedRpow (((m : ℝ) + α * ((i.val + 1 : ℕ) : ℝ)) / (m : ℝ)) e₁ +
        z ⟨i.val + 1, h⟩
    else -κ i * θ * scalarSgn e₁ - k i * (1 - θ) * signedRpow (1 + α) e₁, ?_⟩
  rw [mem_uniformDifferentiatorField_iff]; intro i
  by_cases h : i.val + 1 < m
  · simp [h]
  · simp only [dite_eq_right h]
    exact ⟨scalarSgn (z ⟨0, i.pos⟩ - yHat t), scalarSgn_mem_setValuedSgn _, rfl⟩

/-- Every value `PaperLib.ODE.uniformDifferentiatorField m Tu α κ k yHat t z` is convex. -/
theorem convex_uniformDifferentiatorField (m : ℕ) (Tu α : ℝ) (κ k : Fin m → ℝ)
    (yHat : ℝ → ℝ) (t : ℝ) (z : Fin m → ℝ) :
    Convex ℝ (uniformDifferentiatorField m Tu α κ k yHat t z) := by
  intro u hu w hw a b ha hb hab
  rw [mem_uniformDifferentiatorField_iff] at hu hw ⊢; intro i
  have hui := hu i; have hwi := hw i; dsimp only at hui hwi ⊢
  by_cases h : i.val + 1 < m
  · simp only [dite_eq_left h] at hui hwi ⊢
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hui, hwi]
    linear_combination
      (-κ i * differentiatorSwitch Tu t *
          signedRpow (((m - (i.val + 1) : ℕ) : ℝ) / (m : ℝ)) (z ⟨0, i.pos⟩ - yHat t) -
        k i * (1 - differentiatorSwitch Tu t) *
          signedRpow (((m : ℝ) + α * ((i.val + 1 : ℕ) : ℝ)) / (m : ℝ)) (z ⟨0, i.pos⟩ - yHat t) +
        z ⟨i.val + 1, h⟩) * hab
  · simp only [dite_eq_right h] at hui hwi ⊢
    obtain ⟨su, hsu_mem, hsu_eq⟩ := hui; obtain ⟨sw, hsw_mem, hsw_eq⟩ := hwi
    refine ⟨a * su + b * sw,
      convex_setValuedSgn (z ⟨0, i.pos⟩ - yHat t) hsu_mem hsw_mem ha hb hab, ?_⟩
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hsu_eq, hsw_eq]
    linear_combination
      -(k i * (1 - differentiatorSwitch Tu t) * signedRpow (1 + α) (z ⟨0, i.pos⟩ - yHat t)) * hab

/-- Global forward Filippov solution of the $m$-th order uniform differentiator inclusion from
`t₀ = 0`. -/
@[expose] def IsUniformDifferentiatorSol (m : ℕ) (Tu α : ℝ) (κ k : Fin m → ℝ)
    (yHat : ℝ → ℝ) (z : ℝ → Fin m → ℝ) : Prop :=
  IsNonautDiffInclusionSolFrom (uniformDifferentiatorField m Tu α κ k yHat) 0 z

@[simp, grind =] theorem isUniformDifferentiatorSol_iff {m : ℕ} {Tu α : ℝ} {κ k : Fin m → ℝ}
    {yHat : ℝ → ℝ} {z : ℝ → Fin m → ℝ} :
    IsUniformDifferentiatorSol m Tu α κ k yHat z ↔
      IsNonautDiffInclusionSolFrom (uniformDifferentiatorField m Tu α κ k yHat) 0 z := Iff.rfl

/-- Any global uniform differentiator solution is continuous on `[0, ∞)`. -/
theorem IsUniformDifferentiatorSol.continuousOn {m : ℕ} {Tu α : ℝ} {κ k : Fin m → ℝ}
    {yHat : ℝ → ℝ} {z : ℝ → Fin m → ℝ}
    (hz : IsUniformDifferentiatorSol m Tu α κ k yHat z) : ContinuousOn z (Set.Ici 0) := hz.1

/-- True $m$-th order derivative jet `(y(t), y'(t), ..., y^(m-1)(t))` of a scalar signal `y`. -/
@[expose] noncomputable def signalJet (m : ℕ) (y : ℝ → ℝ) (t : ℝ) (i : Fin m) : ℝ :=
  iteratedDeriv i.val y t

@[simp, grind =] theorem signalJet_apply (m : ℕ) (y : ℝ → ℝ) (t : ℝ) (i : Fin m) :
    signalJet m y t i = iteratedDeriv i.val y t := rfl

/-- Continuity of `PaperLib.ODE.signalJet m y` when `y` is `C^{m-1}` (`1 ≤ m`). -/
theorem continuous_signalJet {m : ℕ} (hm : 1 ≤ m) {y : ℝ → ℝ}
    (hy : ContDiff ℝ ((m - 1 : ℕ) : WithTop ℕ∞) y) : Continuous (signalJet m y) :=
  continuous_pi fun i ↦
    hy.continuous_iteratedDeriv i.val (by exact_mod_cast (by omega : i.val ≤ m - 1))

/-- Bridge lemma: if `1 ≤ m`, `y` is `C^m`, and `|y^(m)(t)| ≤ L` everywhere (`0 ≤ L`), then `y`
is `C^{m-1}` and `y^(m-1)` is globally `L`-Lipschitz. -/
theorem lipschitzWith_iteratedDeriv_sub_one_of_contDiff {m : ℕ} (hm : 1 ≤ m)
    {y : ℝ → ℝ} {L : ℝ} (hy : ContDiff ℝ (m : WithTop ℕ∞) y) (hL : 0 ≤ L)
    (hbdd : ∀ t, |iteratedDeriv m y t| ≤ L) :
    ContDiff ℝ ((m - 1 : ℕ) : WithTop ℕ∞) y ∧
      LipschitzWith L.toNNReal (iteratedDeriv (m - 1) y) := by
  refine ⟨hy.of_le (by exact_mod_cast Nat.sub_le m 1), lipschitzWith_of_nnNorm_deriv_le
    (hy.differentiable_iteratedDeriv (m - 1) (by exact_mod_cast Nat.sub_lt hm Nat.zero_lt_one))
    fun t ↦ ?_⟩
  rw [← iteratedDeriv_succ, Nat.sub_add_cancel hm]
  change ‖iteratedDeriv m y t‖ ≤ (L.toNNReal : ℝ)
  rw [Real.norm_eq_abs, Real.coe_toNNReal L hL]; exact hbdd t

private lemma abs_deriv_le_of_lipschitzWith {g : ℝ → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hg : LipschitzWith L.toNNReal g) (t : ℝ) : |deriv g t| ≤ L := by
  by_cases hd : DifferentiableAt ℝ g t
  · have hslope : Tendsto (fun h : ℝ ↦ h⁻¹ * (g (t + h) - g t)) (𝓝[≠] 0) (𝓝 (deriv g t)) := by
      have hlim0 : Tendsto (fun h : ℝ ↦ t + h) (𝓝[≠] 0) (𝓝 t) := by
        simpa only [add_zero, id_eq] using (tendsto_const_nhds (x := t)).add
          (tendsto_id.mono_left (nhdsWithin_le_nhds : 𝓝[≠] (0 : ℝ) ≤ 𝓝 0))
      have h0 : Tendsto (fun h : ℝ ↦ t + h) (𝓝[≠] 0) (𝓝[≠] t) := tendsto_nhdsWithin_iff.mpr
        ⟨hlim0, Filter.eventually_of_mem self_mem_nhdsWithin fun h hh ↦ by simpa using hh⟩
      exact ((hasDerivAt_iff_tendsto_slope.mp hd.hasDerivAt).comp h0).congr fun h ↦ by
        simp [slope, add_sub_cancel_left]
    refine le_of_tendsto hslope.abs ?_
    filter_upwards [self_mem_nhdsWithin] with h (hh : h ≠ 0)
    have hdist : |g (t + h) - g t| ≤ L * |h| := by
      have hl := hg.dist_le_mul (t + h) t
      rwa [Real.dist_eq, Real.dist_eq, add_sub_cancel_left, Real.coe_toNNReal L hL] at hl
    rw [abs_mul, abs_inv]
    calc |h|⁻¹ * |g (t + h) - g t| ≤ |h|⁻¹ * (L * |h|) :=
          mul_le_mul_of_nonneg_left hdist (inv_nonneg.mpr (abs_nonneg h))
      _ = L := by field_simp [abs_ne_zero.mpr hh]
  · rw [deriv_zero_of_not_differentiableAt hd, abs_zero]; exact hL

/-- Exact sliding-manifold invariance on `[Tu, ∞)` (Lipschitz top-derivative form): if `1 ≤ m`,
`0 ≤ L ≤ κ_{m-1}` with `0 < κ_{m-1}`, `y` is `C^{m-1}`, and `y^(m-1)` is globally `L`-Lipschitz,
then `PaperLib.ODE.signalJet m y` is a global forward Filippov solution from `Tu` of the
noiseless uniform differentiator inclusion. -/
theorem isNonautDiffInclusionSolFrom_signalJet_of_lipschitz {m : ℕ} (hm : 1 ≤ m)
    (Tu α : ℝ) {κ : Fin m → ℝ} (k : Fin m → ℝ) {y : ℝ → ℝ} {L : ℝ}
    (hL : 0 ≤ L) (hκ_pos : 0 < κ ⟨m - 1, Nat.sub_lt hm Nat.zero_lt_one⟩)
    (hLκ : L ≤ κ ⟨m - 1, Nat.sub_lt hm Nat.zero_lt_one⟩)
    (hy_cd : ContDiff ℝ ((m - 1 : ℕ) : WithTop ℕ∞) y)
    (hy_lip : LipschitzWith L.toNNReal (iteratedDeriv (m - 1) y)) :
    IsNonautDiffInclusionSolFrom (uniformDifferentiatorField m Tu α κ k y) Tu (signalJet m y) := by
  rw [isNonautDiffInclusionSolFrom_iff]
  refine ⟨(continuous_signalJet hm hy_cd).continuousOn, fun T hT ↦ ?_⟩
  let v : ℝ → Fin m → ℝ := fun s i ↦ if h : i.val + 1 < m then signalJet m y s ⟨i.val + 1, h⟩
    else deriv (iteratedDeriv (m - 1) y) s
  have hlast_ac : AbsolutelyContinuousOnInterval (iteratedDeriv (m - 1) y) Tu T :=
    (hy_lip.lipschitzOnWith (s := Set.uIcc Tu T)).absolutelyContinuousOnInterval
  have hv_coord : ∀ i : Fin m, IntervalIntegrable (fun s ↦ v s i) volume Tu T := fun i ↦ by
    by_cases h : i.val + 1 < m
    · simp only [v, dite_eq_left h]
      exact ((continuous_apply (⟨i.val + 1, h⟩ : Fin m)).comp
        (continuous_signalJet hm hy_cd)).intervalIntegrable Tu T
    · simp only [v, dite_eq_right h]; exact hlast_ac.intervalIntegrable_deriv
  have hv_int : IntervalIntegrable v volume Tu T :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le).mpr
      (integrable_pi_iff.mpr fun i ↦
        (intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le).mp (hv_coord i))
  have hrep : ∀ t ∈ Set.Icc Tu T, signalJet m y t = signalJet m y Tu + ∫ s in Tu..t, v s := by
    intro t ht; ext i
    have hv_sub : IntervalIntegrable v volume Tu t := hv_int.mono_set (by
      rw [uIcc_of_le ht.1, uIcc_of_le hT.le]; exact Set.Icc_subset_Icc_right ht.2)
    have hint_eval : (∫ s in Tu..t, v s) i = ∫ s in Tu..t, v s i :=
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) i).intervalIntegral_comp_comm
        hv_sub).symm
    rw [Pi.add_apply, hint_eval]
    change signalJet m y t i = signalJet m y Tu i + ∫ s in Tu..t, v s i
    by_cases h : i.val + 1 < m
    · simp only [v, dite_eq_left h, signalJet_apply]
      have hdiff : ∀ s ∈ Set.uIcc Tu t, HasDerivAt (iteratedDeriv i.val y)
          (iteratedDeriv (i.val + 1) y s) s := fun s _ ↦ by
        rw [iteratedDeriv_succ]
        exact ((hy_cd.differentiable_iteratedDeriv i.val
          (by exact_mod_cast (by omega : i.val < m - 1))) s).hasDerivAt
      have hcont_i := hy_cd.continuous_iteratedDeriv (i.val + 1)
        (by exact_mod_cast (by omega : i.val + 1 ≤ m - 1))
      linarith [intervalIntegral.integral_eq_sub_of_hasDerivAt hdiff
        (hcont_i.intervalIntegrable Tu t)]
    · simp only [v, dite_eq_right h, signalJet_apply]
      rw [show i.val = m - 1 by have hi_lt := i.isLt; omega]
      have hsub : Set.uIcc Tu t ⊆ Set.uIcc Tu T := by
        rw [uIcc_of_le ht.1, uIcc_of_le hT.le]; exact Set.Icc_subset_Icc_right ht.2
      linarith [(hlast_ac.mono hsub).integral_deriv_eq_sub]
  refine ⟨v, hv_int, hrep, ?_⟩
  have hae_gt : ∀ᵐ t ∂(volume.restrict (Set.Icc Tu T)), Tu < t := by
    rw [ae_restrict_iff' measurableSet_Icc]
    filter_upwards [show ∀ᵐ t : ℝ, t ≠ Tu by simp [ae_iff, measure_singleton]] with t hne htmem
    exact htmem.1.lt_of_ne' hne
  filter_upwards [hae_gt] with t ht
  rw [mem_uniformDifferentiatorField_iff]; intro i
  have he1 : signalJet m y t ⟨0, i.pos⟩ - y t = 0 := by simp [signalJet_apply, iteratedDeriv_zero]
  have hθ : differentiatorSwitch Tu t = 1 := differentiatorSwitch_of_gt ht
  dsimp only; rw [he1, hθ]
  by_cases h : i.val + 1 < m
  · simp only [dite_eq_left h, v, signedRpow_zero_right, mul_zero, sub_self, zero_add]
  · simp only [dite_eq_right h, v, signedRpow_zero_right, mul_zero, sub_zero, mul_one]
    rw [show i = ⟨m - 1, Nat.sub_lt hm Nat.zero_lt_one⟩ from
      Fin.ext (by dsimp only; have hi_lt := i.isLt; omega)]
    refine ⟨-(deriv (iteratedDeriv (m - 1) y) t) / κ ⟨m - 1, Nat.sub_lt hm Nat.zero_lt_one⟩, ?_, ?_⟩
    · rw [mem_setValuedSgn_iff, abs_zero, zero_mul, abs_div, abs_neg,
        abs_of_pos hκ_pos, div_le_one hκ_pos]
      exact ⟨(abs_deriv_le_of_lipschitzWith hL hy_lip t).trans hLκ, rfl⟩
    · field_simp [hκ_pos.ne']

/-- Exact sliding-manifold invariance on `[Tu, ∞)` (smooth `C^m` specialization): if `1 ≤ m`,
`0 ≤ L ≤ κ_{m-1}` with `0 < κ_{m-1}`, `y` is `C^m`, and `|y^(m)(t)| ≤ L` everywhere, then
`PaperLib.ODE.signalJet m y` is a global forward Filippov solution from `Tu` of the noiseless
uniform differentiator inclusion. -/
theorem isNonautDiffInclusionSolFrom_signalJet_of_contDiff {m : ℕ} (hm : 1 ≤ m)
    (Tu α : ℝ) {κ : Fin m → ℝ} (k : Fin m → ℝ) {y : ℝ → ℝ} {L : ℝ}
    (hL : 0 ≤ L) (hκ_pos : 0 < κ ⟨m - 1, Nat.sub_lt hm Nat.zero_lt_one⟩)
    (hLκ : L ≤ κ ⟨m - 1, Nat.sub_lt hm Nat.zero_lt_one⟩)
    (hy_cd : ContDiff ℝ (m : WithTop ℕ∞) y) (hbdd : ∀ t, |iteratedDeriv m y t| ≤ L) :
    IsNonautDiffInclusionSolFrom (uniformDifferentiatorField m Tu α κ k y) Tu (signalJet m y) :=
  let ⟨hsub, hlip⟩ := lipschitzWith_iteratedDeriv_sub_one_of_contDiff hm hy_cd hL hbdd
  isNonautDiffInclusionSolFrom_signalJet_of_lipschitz hm Tu α k hL hκ_pos hLκ hsub hlip

/-- Pre-switching counterexample: for `m = 1`, `Tu = 1`, and the linear ramp `y = id` (`y' = 1`),
`PaperLib.ODE.signalJet 1 id` fails to solve the uniform differentiator inclusion on `[0, 1]`,
because `t < 1` forces `differentiatorSwitch 1 t = 0` and `e₁ = 0`, hence `v 0 = 0 ≠ 1`. -/
theorem not_isNonautDiffInclusionSolOn_signalJet_id (α : ℝ) (κ k : Fin 1 → ℝ) :
    ¬ IsNonautDiffInclusionSolOn (uniformDifferentiatorField 1 1 α κ k id) 0 1
      (signalJet 1 id) := by
  intro hsol
  have hae := hsol.ae_hasDerivAt_mem zero_le_one
  have hae_ne : ∀ᵐ t ∂(volume.restrict (Set.Icc (0 : ℝ) 1)), t ≠ 1 := by
    rw [ae_restrict_iff' measurableSet_Icc]
    filter_upwards [show ∀ᵐ t : ℝ, t ≠ 1 by simp [ae_iff, measure_singleton]] with t hne _
    exact hne
  have : NeZero (volume.restrict (Set.Icc (0 : ℝ) 1)) := ⟨fun h0 ↦ by
    have h1 := congrArg (fun μ : Measure ℝ ↦ μ (Set.Icc 0 1)) h0; simp [Real.volume_Icc] at h1⟩
  obtain ⟨t, ⟨hdt, hmem⟩, ht_ne, ht_mem⟩ :=
    (hae.and (hae_ne.and (ae_restrict_mem measurableSet_Icc))).exists
  have hdt0 : HasDerivAt (fun s : ℝ ↦ signalJet 1 id s 0) (deriv (signalJet 1 id) t 0) t :=
    (hasDerivAt_pi.mp hdt) 0
  have hid : (fun s : ℝ ↦ signalJet 1 id s 0) = id := by
    ext s; simp [signalJet_apply, iteratedDeriv_zero]
  rw [hid] at hdt0
  have hval : deriv (signalJet 1 id) t 0 = 1 := (hasDerivAt_id t).unique hdt0 |>.symm
  rw [mem_uniformDifferentiatorField_iff] at hmem
  have hmem0 := hmem 0; dsimp only at hmem0
  simp only [Fin.val_zero, zero_add, lt_self_iff_false] at hmem0
  have he1 : signalJet 1 id t ⟨0, Nat.zero_lt_one⟩ - id t = 0 := by
    simp [signalJet_apply, iteratedDeriv_zero]
  rw [he1, differentiatorSwitch_of_lt (ht_mem.2.lt_of_ne ht_ne)] at hmem0
  simp only [mul_zero, zero_mul, sub_zero, signedRpow_zero_right] at hmem0
  obtain ⟨_, _, hv0⟩ := hmem0; rw [hval] at hv0; norm_num at hv0

/-- Global pre-switching counterexample from `t₀ = 0`: `PaperLib.ODE.signalJet 1 id` is not a
global `PaperLib.ODE.IsUniformDifferentiatorSol` at `Tu = 1`. -/
theorem not_isUniformDifferentiatorSol_signalJet_id (α : ℝ) (κ k : Fin 1 → ℝ) :
    ¬ IsUniformDifferentiatorSol 1 1 α κ k id (signalJet 1 id) :=
  fun h ↦ not_isNonautDiffInclusionSolOn_signalJet_id α κ k (h.2 1 zero_lt_one)

end UniformDifferentiator

end PaperLib.ODE
