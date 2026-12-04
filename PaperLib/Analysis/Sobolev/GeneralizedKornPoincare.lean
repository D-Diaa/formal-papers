/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.EllipticBoundarySystems.DomainRegularity
public import PaperLib.Analysis.EllipticBoundarySystems.VectorSobolev
public import PaperLib.Analysis.Sobolev.SubcriticalTrace.Euclidean
public import Mathlib.Analysis.Matrix.Normed

import PaperLib.Analysis.EllipticBoundarySystems.KornElasticity
import PaperLib.Analysis.Sobolev.LipschitzGaussGreen.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import TauCeti.Analysis.Distribution.TestFunction.LineDeriv
import TauCeti.Analysis.Normed.Operator.Compact.Estimate
import TauCeti.Analysis.Sobolev.Poincare.Wirtinger.Compactness
import TauCeti.Analysis.Sobolev.Poincare.Wirtinger.W1p
import TauCeti.Analysis.Sobolev.W1p.Basic
import TauCeti.Analysis.Sobolev.WeakDeriv.Basic

/-!
# Generalized Poincaré and Weighted Korn--Poincaré Inequalities on Bounded Lipschitz Domains

This module develops generalized $L^p$--$L^r$ Poincaré inequalities, the traceless symmetric
strain tensor carrier, and weighted $L^2$ full-strain Korn--Poincaré inequalities on connected
bounded Lipschitz domains $Q \subset \mathbb{R}^d$, proved under standard Lean axioms.
General $L^p$ ($1 < p < \infty$, $d > 2$) traceless-strain Korn--Poincaré inequalities lie
outside the scope of this leaf.

## Main declarations

* Vector Sobolev spaces and operators: `SobolevInequalities.W1pVec`,
  `SobolevInequalities.w1pVecValue`, `SobolevInequalities.w1pPartialDeriv`,
  `SobolevInequalities.tracelessSymmStrain`, `SobolevInequalities.trace_tracelessSymmStrain`,
  `SobolevInequalities.constW1pVec`, `SobolevInequalities.constW1pVec_ne_zero`.
* Generalized Poincaré inequality (under standard Lean axioms):
  `SobolevInequalities.generalized_poincare_ennreal`,
  `SobolevInequalities.generalized_poincare`.
* Weighted $L^2$ full-strain Korn--Poincaré inequality (under standard Lean axioms):
  `SobolevInequalities.korn_poincare_weighted_l2`,
  `SobolevInequalities.korn_poincare_weighted_l2_real`.
-/

public section

noncomputable section

open Bornology Filter MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal InnerProductSpace Matrix Matrix.Norms.Frobenius NNReal Topology

namespace SobolevInequalities

open TauCeti

/-! ### Section 1: Vector Sobolev Spaces, Partial Derivatives, and Traceless Symmetric Strain -/

section VectorSobolevOperators

/-- Vector-valued first-order Sobolev space $W^{1,p}(Q; \mathbb{R}^d)$ equipped with the
Euclidean $\ell^2$ product norm across components. Specializes definitionally to
`TauCeti.PDE.SobolevH1Vec Q` when $p = 2$. -/
abbrev W1pVec {d : ℕ} (Q : Opens (EuclideanSpace ℝ (Fin d))) (p : ℝ≥0∞) [Fact (1 ≤ p)] :=
  PiLp 2 (fun _ : Fin d ↦ W1p volume Q p)

variable {d : ℕ} {Q : Opens (EuclideanSpace ℝ (Fin d))} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- Pointwise Euclidean vector-valued representative $x \mapsto (v_1(x), \dots, v_d(x))$ of a
vector Sobolev field $v \in W^{1,p}(Q; \mathbb{R}^d)$. -/
def w1pVecValue (v : W1pVec Q p) (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun i ↦ W1p.value (v i) x

/-- Definitional unfolding of `w1pVecValue`. -/
theorem w1pVecValue_def (v : W1pVec Q p) :
    w1pVecValue v = fun x ↦ WithLp.toLp 2 fun i ↦ W1p.value (v i) x := by rfl

/-- Coordinate evaluation of `w1pVecValue`. -/
@[simp, grind =]
theorem w1pVecValue_apply (v : W1pVec Q p) (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    w1pVecValue v x i = W1p.value (v i) x := by rfl

/-- Expansion of `w1pVecValue` in the canonical Euclidean basis. -/
private theorem w1pVecValue_eq_sum (v : W1pVec Q p) (x : EuclideanSpace ℝ (Fin d)) :
    w1pVecValue v x = ∑ i : Fin d, W1p.value (v i) x • EuclideanSpace.single i (1 : ℝ) := by
  ext j
  simp [Finset.sum_apply, Pi.single_apply]

/-- The vector value representative `w1pVecValue v` is strongly measurable a.e. on $Q$. -/
theorem aestronglyMeasurable_w1pVecValue (v : W1pVec Q p) :
    AEStronglyMeasurable (w1pVecValue v)
      (volume.restrict (Q : Set (EuclideanSpace ℝ (Fin d)))) := by
  rw [show w1pVecValue v =
      fun x ↦ ∑ i : Fin d, W1p.value (v i) x • EuclideanSpace.single i (1 : ℝ) from
      funext (w1pVecValue_eq_sum v)]
  exact Finset.aestronglyMeasurable_fun_sum Finset.univ fun i _ ↦
    (Lp.aestronglyMeasurable (W1p.value (v i))).smul_const (EuclideanSpace.single i (1 : ℝ))

/-- Almost everywhere, `w1pVecValue (c • v)` agrees with `c • w1pVecValue v`. -/
theorem w1pVecValue_smul_ae (c : ℝ) (v : W1pVec Q p) :
    w1pVecValue (c • v) =ᵐ[volume.restrict (Q : Set (EuclideanSpace ℝ (Fin d)))]
      fun x ↦ c • w1pVecValue v x := by
  have hae : ∀ᵐ x ∂volume.restrict (Q : Set (EuclideanSpace ℝ (Fin d))),
      ∀ i : Fin d, W1p.value (c • v i) x = c * W1p.value (v i) x :=
    ae_all_iff.mpr fun i ↦ W1p.value_smul_ae c (v i)
  filter_upwards [hae] with x hx
  ext i
  exact hx i

/-- At $p = 2$, the $L^2$ integral of `‖w1pVecValue v x‖^2` equals `‖sobolevH1VecValueL v‖^2`. -/
theorem integral_norm_w1pVecValue_sq_eq (v : W1pVec Q 2) :
    ∫ x in (Q : Set (EuclideanSpace ℝ (Fin d))), ‖w1pVecValue v x‖ ^ 2 =
      ‖TauCeti.PDE.sobolevH1VecValueL v‖ ^ 2 := by
  have hcomp (i : Fin d) :
      ∫ x in (Q : Set (EuclideanSpace ℝ (Fin d))), (W1p.value (v i) x) ^ 2 =
        ‖W1p.value (v i)‖ ^ 2 := W1p.integral_value_sq_eq_norm_value_sq (v i)
  have hint (i : Fin d) :
      Integrable (fun x ↦ (W1p.value (v i) x) ^ 2)
        (volume.restrict (Q : Set (EuclideanSpace ℝ (Fin d)))) :=
    ((Lp.memLp (W1p.value (v i))).norm.integrable_sq).congr
      (Filter.Eventually.of_forall fun _ ↦ by simp [Real.norm_eq_abs, sq_abs])
  rw [TauCeti.PDE.norm_sobolevH1VecValueL_sq_eq]
  simp_rw [← hcomp]
  rw [← integral_finsetSum Finset.univ fun i _ ↦ hint i]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [w1pVecValue_apply, Real.norm_eq_abs, sq_abs]

/-- Weak $j$-th partial derivative $\partial_j u$ of a scalar Sobolev function
$u \in W^{1,p}(Q)$, represented pointwise by $\langle \nabla u(x), e_j \rangle$. -/
def w1pPartialDeriv (j : Fin d) (u : W1p volume Q p)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ⟪W1p.gradient u x, EuclideanSpace.single j (1 : ℝ)⟫_ℝ

/-- Definitional unfolding of `w1pPartialDeriv`. -/
theorem w1pPartialDeriv_def (j : Fin d) (u : W1p volume Q p) :
    w1pPartialDeriv j u = fun x ↦ ⟪W1p.gradient u x, EuclideanSpace.single j (1 : ℝ)⟫_ℝ := by rfl

/-- Pointwise evaluation of `w1pPartialDeriv`. -/
@[simp, grind =]
theorem w1pPartialDeriv_apply (j : Fin d) (u : W1p volume Q p)
    (x : EuclideanSpace ℝ (Fin d)) :
    w1pPartialDeriv j u x = ⟪W1p.gradient u x, EuclideanSpace.single j (1 : ℝ)⟫_ℝ := by rfl

/-- Pointwise coordinate form of `w1pPartialDeriv j u x`. -/
theorem w1pPartialDeriv_eq_coord (j : Fin d) (u : W1p volume Q p)
    (x : EuclideanSpace ℝ (Fin d)) :
    w1pPartialDeriv j u x = W1p.gradient u x j := by
  rw [w1pPartialDeriv_apply, EuclideanSpace.inner_single_right, one_mul, conj_trivial]

/-- The weak partial derivative `w1pPartialDeriv j u` is strongly measurable a.e. on $Q$. -/
theorem aestronglyMeasurable_w1pPartialDeriv (j : Fin d) (u : W1p volume Q p) :
    AEStronglyMeasurable (w1pPartialDeriv j u)
      (volume.restrict (Q : Set (EuclideanSpace ℝ (Fin d)))) := by
  have hcont : Continuous (fun g : EuclideanSpace ℝ (Fin d) ↦
      ⟪g, EuclideanSpace.single j (1 : ℝ)⟫_ℝ) :=
    continuous_id.inner continuous_const
  exact hcont.comp_aestronglyMeasurable (Lp.aestronglyMeasurable (W1p.gradient u))

/-- Pointwise bound on `w1pPartialDeriv j u x` by `‖W1p.gradient u x‖`. -/
theorem abs_w1pPartialDeriv_le (j : Fin d) (u : W1p volume Q p)
    (x : EuclideanSpace ℝ (Fin d)) :
    |w1pPartialDeriv j u x| ≤ ‖W1p.gradient u x‖ := by
  rw [w1pPartialDeriv_eq_coord, ← Real.norm_eq_abs]
  exact PiLp.norm_apply_le (W1p.gradient u x) j

/-- At $p = 2$, `w1pPartialDeriv j u` agrees a.e. on $Q$ with `TauCeti.PDE.w1pPartialDerivL j u`. -/
theorem w1pPartialDeriv_ae_eq_w1pPartialDerivL (j : Fin d) (u : W1p volume Q 2) :
    w1pPartialDeriv j u =ᵐ[volume.restrict (Q : Set (EuclideanSpace ℝ (Fin d)))]
      (TauCeti.PDE.w1pPartialDerivL j u : EuclideanSpace ℝ (Fin d) → ℝ) := by
  filter_upwards [TauCeti.PDE.w1pPartialDerivL_apply_ae j u] with x hx
  rw [w1pPartialDeriv_apply, hx]

/-- Traceless symmetric gradient tensor $D^D v = \nabla v + (\nabla v)^\top -
\frac{2}{d}(\mathrm{div}\, v) I_d$ for a vector Sobolev field $v \in W^{1,p}(Q; \mathbb{R}^d)$. -/
def tracelessSymmStrain (v : W1pVec Q p) (x : EuclideanSpace ℝ (Fin d)) :
    Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j ↦
    (w1pPartialDeriv j (v i) x + w1pPartialDeriv i (v j) x) -
      (2 / (d : ℝ)) * (∑ k : Fin d, w1pPartialDeriv k (v k) x) * (if i = j then 1 else 0)

/-- Definitional unfolding of `tracelessSymmStrain`. -/
theorem tracelessSymmStrain_def (v : W1pVec Q p) (x : EuclideanSpace ℝ (Fin d)) :
    tracelessSymmStrain v x =
      Matrix.of fun i j ↦
        (w1pPartialDeriv j (v i) x + w1pPartialDeriv i (v j) x) -
          (2 / (d : ℝ)) * (∑ k : Fin d, w1pPartialDeriv k (v k) x) *
            (if i = j then 1 else 0) := by rfl

/-- Entrywise evaluation of `tracelessSymmStrain`. -/
@[simp, grind =]
theorem tracelessSymmStrain_apply (v : W1pVec Q p) (x : EuclideanSpace ℝ (Fin d)) (i j : Fin d) :
    tracelessSymmStrain v x i j =
      (w1pPartialDeriv j (v i) x + w1pPartialDeriv i (v j) x) -
        (2 / (d : ℝ)) * (∑ k : Fin d, w1pPartialDeriv k (v k) x) *
          (if i = j then 1 else 0) := by rfl

/-- Symmetry of the traceless symmetric gradient tensor. -/
theorem tracelessSymmStrain_symm (v : W1pVec Q p) (x : EuclideanSpace ℝ (Fin d)) (i j : Fin d) :
    tracelessSymmStrain v x i j = tracelessSymmStrain v x j i := by
  simp only [tracelessSymmStrain_apply]
  by_cases hij : i = j
  · subst hij; ring
  · have hji : j ≠ i := Ne.symm hij
    simp only [hij, hji, ↓reduceIte, mul_zero, sub_zero]
    ring

/-- Matrix transpose symmetry of `tracelessSymmStrain`. -/
theorem tracelessSymmStrain_transpose (v : W1pVec Q p) (x : EuclideanSpace ℝ (Fin d)) :
    (tracelessSymmStrain v x)ᵀ = tracelessSymmStrain v x := by
  ext i j
  rw [Matrix.transpose_apply, tracelessSymmStrain_symm]

/-- For $d > 0$, the traceless symmetric gradient tensor has identically zero matrix trace. -/
theorem trace_tracelessSymmStrain (hd : 0 < d) (v : W1pVec Q p)
    (x : EuclideanSpace ℝ (Fin d)) :
    Matrix.trace (tracelessSymmStrain v x) = 0 := by
  rw [Matrix.trace]
  simp only [Matrix.diag_apply, tracelessSymmStrain_apply, ↓reduceIte, mul_one,
    Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  field_simp [hd_ne]
  ring

private theorem tracelessSymmStrain_eq_sum (v : W1pVec Q p) (x : EuclideanSpace ℝ (Fin d)) :
    tracelessSymmStrain v x =
      ∑ i : Fin d, ∑ j : Fin d, tracelessSymmStrain v x i j • Matrix.single i j (1 : ℝ) := by
  ext a b
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.single_apply]
  rw [Finset.sum_eq_single a
      (fun i _ hia ↦ Finset.sum_eq_zero fun j _ ↦ by simp [hia])
      (fun ha ↦ absurd (Finset.mem_univ a) ha),
    Finset.sum_eq_single b
      (fun j _ hjb ↦ by simp [hjb]) (fun hb ↦ absurd (Finset.mem_univ b) hb)]
  simp

/-- Strong a.e. measurability of `tracelessSymmStrain v` on $Q$ (under the Frobenius norm). -/
theorem aestronglyMeasurable_tracelessSymmStrain (v : W1pVec Q p) :
    AEStronglyMeasurable (tracelessSymmStrain v)
      (volume.restrict (Q : Set (EuclideanSpace ℝ (Fin d)))) := by
  have hm (i j : Fin d) : AEStronglyMeasurable (fun x ↦ tracelessSymmStrain v x i j)
      (volume.restrict (Q : Set (EuclideanSpace ℝ (Fin d)))) := by
    simp only [tracelessSymmStrain_apply]
    have hsum := Finset.aestronglyMeasurable_fun_sum Finset.univ
      fun k _ ↦ aestronglyMeasurable_w1pPartialDeriv k (v k)
    exact ((aestronglyMeasurable_w1pPartialDeriv j (v i)).add
      (aestronglyMeasurable_w1pPartialDeriv i (v j))).sub
      ((hsum.const_mul (2 / (d : ℝ))).mul_const _)
  rw [show tracelessSymmStrain v = fun x ↦
      ∑ i : Fin d, ∑ j : Fin d, tracelessSymmStrain v x i j • Matrix.single i j (1 : ℝ) from
      funext (tracelessSymmStrain_eq_sum v)]
  exact Finset.aestronglyMeasurable_fun_sum Finset.univ fun i _ ↦
    Finset.aestronglyMeasurable_fun_sum Finset.univ fun j _ ↦
      (hm i j).smul_const (Matrix.single i j (1 : ℝ))

/-- Pointwise Frobenius norm bound on `tracelessSymmStrain v x`, showing `MemLp`. -/
theorem memLp_tracelessSymmStrain (v : W1pVec Q p) :
    MemLp (tracelessSymmStrain v) p (volume.restrict (Q : Set (EuclideanSpace ℝ (Fin d)))) := by
  refine MemLp.mono' (memLp_finsetSum Finset.univ fun k _ ↦
      ((Lp.memLp (W1p.gradient (v k))).norm.const_mul ((d : ℝ) * (2 * (d : ℝ) + 2))))
      (aestronglyMeasurable_tracelessSymmStrain v) (Filter.Eventually.of_forall fun x ↦ ?_)
  have hentry (i j : Fin d) :
      |tracelessSymmStrain v x i j| ≤
        (2 + 2 / (d : ℝ)) * ∑ k : Fin d, ‖W1p.gradient (v k) x‖ := by
    have hle (a b : Fin d) :
        |w1pPartialDeriv b (v a) x| ≤ ∑ k : Fin d, ‖W1p.gradient (v k) x‖ :=
      (abs_w1pPartialDeriv_le b (v a) x).trans
        (Finset.single_le_sum (f := fun k : Fin d ↦ ‖W1p.gradient (v k) x‖)
          (fun k _ ↦ norm_nonneg _) (Finset.mem_univ a))
    have hsum :
        |∑ k : Fin d, w1pPartialDeriv k (v k) x| ≤ ∑ k : Fin d, ‖W1p.gradient (v k) x‖ :=
      (Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun k _ ↦ abs_w1pPartialDeriv_le k (v k) x)
    have h1 := (abs_add_le (w1pPartialDeriv j (v i) x) (w1pPartialDeriv i (v j) x)).trans
      (add_le_add (hle i j) (hle j i))
    have hind : |if i = j then (1 : ℝ) else 0| ≤ 1 := by split_ifs <;> norm_num
    have h2 : (2 / (d : ℝ)) * |∑ k : Fin d, w1pPartialDeriv k (v k) x| *
        |if i = j then (1 : ℝ) else 0| ≤ (2 / (d : ℝ)) * ∑ k : Fin d, ‖W1p.gradient (v k) x‖ := by
      have : (2 / (d : ℝ)) * |∑ k : Fin d, w1pPartialDeriv k (v k) x| *
          |if i = j then (1 : ℝ) else 0| ≤
          (2 / (d : ℝ)) * |∑ k : Fin d, w1pPartialDeriv k (v k) x| * 1 := by gcongr
      nlinarith [show (0 : ℝ) ≤ 2 / (d : ℝ) by positivity]
    rw [tracelessSymmStrain_apply]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 / (d : ℝ))]
    linarith
  have hnorm_sum : ‖tracelessSymmStrain v x‖ ≤
      ∑ i : Fin d, ∑ j : Fin d, |tracelessSymmStrain v x i j| := by
    rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow]
    refine (Real.sqrt_le_sqrt ?_).trans_eq
      (Real.sqrt_sq (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _))
    simp_rw [Real.rpow_two, Real.norm_eq_abs]
    exact (Finset.sum_le_sum fun i _ ↦
      Finset.sum_sq_le_sq_sum_of_nonneg fun j _ ↦ abs_nonneg _).trans
      (Finset.sum_sq_le_sq_sum_of_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ abs_nonneg _)
  refine hnorm_sum.trans
    ((Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hentry i j).trans_eq ?_)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
  by_cases hd0 : d = 0
  · subst hd0; simp
  · have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd0
    field_simp [hd_ne]

/-- At $p = 2$, vanishing of the full symmetric strain `sobolevSymmStrainL v = 0` implies
vanishing of `tracelessSymmStrain v` almost everywhere on $Q$. -/
theorem tracelessSymmStrain_ae_eq_zero_of_sobolevSymmStrainL_eq_zero {v : W1pVec Q 2}
    (hv : TauCeti.PDE.sobolevSymmStrainL v = 0) :
    tracelessSymmStrain v =ᵐ[volume.restrict (Q : Set (EuclideanSpace ℝ (Fin d)))] 0 := by
  have hsum : ∀ i j : Fin d,
      (fun x ↦ w1pPartialDeriv j (v i) x + w1pPartialDeriv i (v j) x) =ᵐ[
        volume.restrict (Q : Set (EuclideanSpace ℝ (Fin d)))] 0 := fun i j ↦ by
    have h0 : TauCeti.PDE.sobolevSymmStrainL v i j = 0 := by
      simpa only [PiLp.zero_apply] using congrArg (fun M ↦ M i j) hv
    rw [TauCeti.PDE.sobolevSymmStrainL_apply, smul_eq_zero] at h0
    have hadd0 : TauCeti.PDE.w1pPartialDerivL j (v i) +
        TauCeti.PDE.w1pPartialDerivL i (v j) = 0 := h0.resolve_left (by norm_num)
    have hcoe0 : ((TauCeti.PDE.w1pPartialDerivL j (v i) +
        TauCeti.PDE.w1pPartialDerivL i (v j) : Lp ℝ 2 _) : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[
        volume.restrict (Q : Set (EuclideanSpace ℝ (Fin d)))] 0 := by
      rw [hadd0]; exact Lp.coeFn_zero ℝ 2 _
    filter_upwards [w1pPartialDeriv_ae_eq_w1pPartialDerivL j (v i),
      w1pPartialDeriv_ae_eq_w1pPartialDerivL i (v j),
      Lp.coeFn_add (TauCeti.PDE.w1pPartialDerivL j (v i))
        (TauCeti.PDE.w1pPartialDerivL i (v j)), hcoe0] with x hx1 hx2 hxadd h0x
    dsimp only [Pi.zero_apply] at h0x ⊢
    rw [hx1, hx2, ← Pi.add_apply, ← hxadd, h0x]
  have hall : ∀ᵐ x ∂volume.restrict (Q : Set (EuclideanSpace ℝ (Fin d))),
      ∀ i j : Fin d, w1pPartialDeriv j (v i) x + w1pPartialDeriv i (v j) x = 0 :=
    ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun j ↦ hsum i j
  filter_upwards [hall] with x hx
  ext i j
  have hdiag (k : Fin d) : w1pPartialDeriv k (v k) x = 0 := by linarith [hx k k]
  simp only [Pi.zero_apply, Matrix.zero_apply, tracelessSymmStrain_apply, hx i j, hdiag,
    Finset.sum_const_zero, mul_zero, zero_mul, sub_zero]

/-- Constant vector field $c \in \mathbb{R}^d$ in $W^{1,p}(Q; \mathbb{R}^d)$ on a bounded open
set $Q$. -/
def constW1pVec (hb : IsBounded (Q : Set (EuclideanSpace ℝ (Fin d))))
    (c : EuclideanSpace ℝ (Fin d)) : W1pVec Q p :=
  WithLp.toLp 2 fun i ↦ TauCeti.PDE.constantW1p Q hb (c i)

/-- Definitional unfolding of `constW1pVec`. -/
theorem constW1pVec_def (hb : IsBounded (Q : Set (EuclideanSpace ℝ (Fin d))))
    (c : EuclideanSpace ℝ (Fin d)) :
    constW1pVec (p := p) hb c = WithLp.toLp 2 fun i ↦ TauCeti.PDE.constantW1p Q hb (c i) := by rfl

/-- Coordinate evaluation of `constW1pVec`. -/
@[simp, grind =]
theorem constW1pVec_apply (hb : IsBounded (Q : Set (EuclideanSpace ℝ (Fin d))))
    (c : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    constW1pVec (p := p) hb c i = TauCeti.PDE.constantW1p Q hb (c i) := by rfl

/-- Almost everywhere on $Q$, `w1pVecValue (constW1pVec hb c)` equals $c$. -/
theorem w1pVecValue_constW1pVec_ae (hb : IsBounded (Q : Set (EuclideanSpace ℝ (Fin d))))
    (c : EuclideanSpace ℝ (Fin d)) :
    w1pVecValue (constW1pVec (p := p) hb c) =ᵐ[volume.restrict (Q : Set (EuclideanSpace ℝ (Fin d)))]
      fun _ ↦ c := by
  have hae : ∀ᵐ x ∂volume.restrict (Q : Set (EuclideanSpace ℝ (Fin d))),
      ∀ i : Fin d, W1p.value (TauCeti.PDE.constantW1p (p := p) Q hb (c i)) x = c i :=
    ae_all_iff.mpr fun i ↦ TauCeti.PDE.value_constantW1p_ae Q hb (c i)
  filter_upwards [hae] with x hx
  ext i
  exact hx i

/-- The traceless symmetric gradient of a constant vector field vanishes a.e. on $Q$. -/
theorem tracelessSymmStrain_constW1pVec_ae (hb : IsBounded (Q : Set (EuclideanSpace ℝ (Fin d))))
    (c : EuclideanSpace ℝ (Fin d)) :
    tracelessSymmStrain (constW1pVec (p := p) hb c) =ᵐ[
      volume.restrict (Q : Set (EuclideanSpace ℝ (Fin d)))] 0 := by
  have hae : ∀ᵐ x ∂volume.restrict (Q : Set (EuclideanSpace ℝ (Fin d))),
      ∀ i : Fin d, W1p.gradient (TauCeti.PDE.constantW1p (p := p) Q hb (c i)) x = 0 :=
    ae_all_iff.mpr fun i ↦ by
      simp only [TauCeti.PDE.gradient_constantW1p]
      exact Lp.coeFn_zero _ p _
  filter_upwards [hae] with x hx
  ext i j
  simp only [Pi.zero_apply, Matrix.zero_apply, tracelessSymmStrain_apply, w1pPartialDeriv_eq_coord,
    constW1pVec_apply, hx, PiLp.zero_apply, add_zero, Finset.sum_const_zero, mul_zero, zero_mul,
    sub_zero]

/-- On a nonempty bounded open set $Q$, any nonzero constant vector $c \in \mathbb{R}^d$ defines
a nonzero element `constW1pVec hb c` in $W^{1,p}(Q; \mathbb{R}^d)$. -/
theorem constW1pVec_ne_zero (hb : IsBounded (Q : Set (EuclideanSpace ℝ (Fin d))))
    (hne : (Q : Set (EuclideanSpace ℝ (Fin d))).Nonempty)
    {c : EuclideanSpace ℝ (Fin d)} (hc : c ≠ 0) :
    constW1pVec (p := p) hb c ≠ 0 := by
  intro h0
  obtain ⟨i, hi⟩ : ∃ i : Fin d, c i ≠ 0 := by
    by_contra! hall
    exact hc (PiLp.ext hall)
  have hcomp : constW1pVec (p := p) hb c i = 0 := by
    simpa only [PiLp.zero_apply] using congrArg (fun v : W1pVec Q p ↦ v i) h0
  rw [constW1pVec_apply] at hcomp
  exact TauCeti.PDE.constantW1p_ne_zero (p := p) Q hb hne hi hcomp

end VectorSobolevOperators

/-! ### Section 2: Generalized $L^p$--$L^r$ Poincaré Inequality (Standard Lean Axioms) -/

section GeneralizedPoincare

private theorem poincare_mean_bound {d : ℕ} {Q : Opens (EuclideanSpace ℝ (Fin d))}
    {V : Set (EuclideanSpace ℝ (Fin d))} (hVQ : V ⊆ (Q : Set (EuclideanSpace ℝ (Fin d))))
    (hVm : MeasurableSet V) {r V₀ C₁ : ℝ} (hr : 0 < r) (hV₀ : 0 < V₀)
    (hV_vol : ENNReal.ofReal V₀ ≤ volume V) {u : EuclideanSpace ℝ (Fin d) → ℝ} (c : ℝ)
    (hu_meas : AEStronglyMeasurable u (volume.restrict (Q : Set (EuclideanSpace ℝ (Fin d)))))
    {G : ℝ≥0∞} (hG_top : G ≠ ⊤)
    (hw_l1 : ∫⁻ x in (Q : Set (EuclideanSpace ℝ (Fin d))), ‖u x - c‖ₑ ≤ ENNReal.ofReal C₁ * G) :
    ‖c‖ₑ ≤ ENNReal.ofReal (2 * V₀⁻¹ * C₁) * G +
      ENNReal.ofReal ((2 / V₀) ^ (1 / r)) * (∫⁻ x in V, ‖u x‖ₑ ^ r) ^ (1 / r) := by
  let μ := volume.restrict (Q : Set (EuclideanSpace ℝ (Fin d)))
  let w : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ u x - c
  have hw_meas : AEStronglyMeasurable w μ := hu_meas.sub aestronglyMeasurable_const
  let Λ : ℝ≥0∞ := ENNReal.ofReal (2 * V₀⁻¹ * C₁) * G
  have hΛ_eq : Λ = 2 * (ENNReal.ofReal V₀)⁻¹ * (ENNReal.ofReal C₁ * G) := by
    dsimp only [Λ]
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat,
      ENNReal.ofReal_inv_of_pos hV₀, mul_assoc]
  by_cases hG0 : ENNReal.ofReal C₁ * G = 0
  · have hw_int0 : ∫⁻ x, ‖w x‖ₑ ∂μ = 0 := le_antisymm (hw_l1.trans_eq hG0) zero_le
    have hw_ae0 : ∀ᵐ x ∂μ, w x = 0 := by
      filter_upwards [(lintegral_eq_zero_iff' hw_meas.eNorm).mp hw_int0] with x hx
      exact eNorm_eq_zero.mp hx
    have hcongr : (fun x ↦ ‖u x‖ₑ ^ r) =ᵐ[volume.restrict V] fun _ ↦ ‖c‖ₑ ^ r := by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset hVQ hw_ae0] with x hx
      rw [sub_eq_zero.mp hx]
    have hvol_le : ‖c‖ₑ ^ r * ENNReal.ofReal V₀ ≤ ∫⁻ x in V, ‖u x‖ₑ ^ r := by
      rw [lintegral_congr_ae hcongr, lintegral_const, Measure.restrict_apply_univ]
      gcongr
    have hle_pow : ‖c‖ₑ ^ r ≤ (ENNReal.ofReal V₀)⁻¹ * ∫⁻ x in V, ‖u x‖ₑ ^ r := by
      calc ‖c‖ₑ ^ r = (‖c‖ₑ ^ r * ENNReal.ofReal V₀) * (ENNReal.ofReal V₀)⁻¹ := by
            rw [mul_assoc, ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr hV₀).ne'
              ENNReal.ofReal_ne_top, mul_one]
        _ ≤ (∫⁻ x in V, ‖u x‖ₑ ^ r) * (ENNReal.ofReal V₀)⁻¹ := by gcongr
        _ = (ENNReal.ofReal V₀)⁻¹ * ∫⁻ x in V, ‖u x‖ₑ ^ r := mul_comm _ _
    have hrpow := ENNReal.rpow_le_rpow hle_pow (by positivity : 0 ≤ 1 / r)
    rw [← ENNReal.rpow_mul, mul_one_div_cancel hr.ne', ENNReal.rpow_one,
      ENNReal.mul_rpow_of_nonneg _ _ (by positivity)] at hrpow
    have hinv_le : (ENNReal.ofReal V₀)⁻¹ ^ (1 / r) ≤ ENNReal.ofReal ((2 / V₀) ^ (1 / r)) := by
      rw [← ENNReal.ofReal_inv_of_pos hV₀,
        ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity), inv_eq_one_div]
      exact ENNReal.ofReal_le_ofReal
        (Real.rpow_le_rpow (by positivity) (div_le_div_of_nonneg_right (by norm_num) hV₀.le)
          (by positivity))
    calc ‖c‖ₑ
        ≤ (ENNReal.ofReal V₀)⁻¹ ^ (1 / r) * (∫⁻ x in V, ‖u x‖ₑ ^ r) ^ (1 / r) := hrpow
      _ ≤ ENNReal.ofReal ((2 / V₀) ^ (1 / r)) * (∫⁻ x in V, ‖u x‖ₑ ^ r) ^ (1 / r) := by gcongr
      _ ≤ _ := le_add_self
  · have hG_pos : 0 < ENNReal.ofReal C₁ * G := pos_iff_ne_zero.mpr hG0
    have hG_top' : ENNReal.ofReal C₁ * G ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top hG_top
    have hV0_ne : ENNReal.ofReal V₀ ≠ 0 := (ENNReal.ofReal_pos.mpr hV₀).ne'
    have hΛ_pos : 0 < Λ := by
      rw [hΛ_eq]
      exact ENNReal.mul_pos (ENNReal.mul_pos two_ne_zero
        (ENNReal.inv_ne_zero.mpr ENNReal.ofReal_ne_top)).ne' hG_pos.ne'
    have hΛ_top : Λ ≠ ⊤ := by
      rw [hΛ_eq]
      exact ENNReal.mul_ne_top
        (ENNReal.mul_ne_top (by norm_num) (ENNReal.inv_ne_top.mpr hV0_ne)) hG_top'
    let w₀ := hw_meas.mk w
    have hw₀_ae : w =ᵐ[μ] w₀ := hw_meas.ae_eq_mk
    have hw₀_meas : Measurable w₀ := hw_meas.stronglyMeasurable_mk.measurable
    let B : Set (EuclideanSpace ℝ (Fin d)) := {x ∈ V | Λ ≤ ‖w₀ x‖ₑ}
    have hBm : MeasurableSet B := hVm.inter (measurableSet_le measurable_const hw₀_meas.eNorm)
    have hB_meas : Λ * volume B ≤ ENNReal.ofReal C₁ * G := by
      have hBV : volume B ≤ μ {x | Λ ≤ ‖w₀ x‖ₑ} := by
        have h1 : volume B ≤ volume ((Q : Set _) ∩ {x | Λ ≤ ‖w₀ x‖ₑ}) :=
          measure_mono fun x hx ↦ ⟨hVQ hx.1, hx.2⟩
        rwa [Measure.restrict_apply' Q.isOpen.measurableSet, inter_comm]
      have hmarkov : Λ * μ {x | Λ ≤ ‖w₀ x‖ₑ} ≤ ∫⁻ x, ‖w₀ x‖ₑ ∂μ :=
        mul_meas_ge_le_lintegral₀ hw₀_meas.eNorm.aemeasurable Λ
      have hcongr : (fun x ↦ ‖w₀ x‖ₑ) =ᵐ[μ] fun x ↦ ‖w x‖ₑ := by
        filter_upwards [hw₀_ae] with x hx; rw [hx]
      calc Λ * volume B ≤ Λ * μ {x | Λ ≤ ‖w₀ x‖ₑ} := by gcongr
        _ ≤ ∫⁻ x, ‖w₀ x‖ₑ ∂μ := hmarkov
        _ = ∫⁻ x, ‖w x‖ₑ ∂μ := lintegral_congr_ae hcongr
        _ ≤ ENNReal.ofReal C₁ * G := hw_l1
    have hG_eq : ENNReal.ofReal C₁ * G = Λ * (ENNReal.ofReal V₀ / 2) := by
      rw [hΛ_eq, div_eq_mul_inv]
      calc ENNReal.ofReal C₁ * G
          = ((2 * (ENNReal.ofReal V₀)⁻¹) * (ENNReal.ofReal V₀ * 2⁻¹)) *
              (ENNReal.ofReal C₁ * G) := by
            rw [show (2 * (ENNReal.ofReal V₀)⁻¹) * (ENNReal.ofReal V₀ * 2⁻¹) = (1 : ℝ≥0∞) by
              calc _ = ((ENNReal.ofReal V₀)⁻¹ * ENNReal.ofReal V₀) * (2 * 2⁻¹) := by ring
                _ = 1 * 1 := by
                    rw [ENNReal.inv_mul_cancel hV0_ne ENNReal.ofReal_ne_top,
                      ENNReal.mul_inv_cancel two_ne_zero (by norm_num)]
                _ = 1 := one_mul 1, one_mul]
        _ = (2 * (ENNReal.ofReal V₀)⁻¹ * (ENNReal.ofReal C₁ * G)) *
              (ENNReal.ofReal V₀ * 2⁻¹) := by ring
    have hB_le : volume B ≤ ENNReal.ofReal V₀ / 2 :=
      (ENNReal.mul_le_mul_iff_right hΛ_pos.ne' hΛ_top).mp (hB_meas.trans_eq hG_eq)
    have hVB_ge : ENNReal.ofReal V₀ / 2 ≤ volume (V \ B) := by
      have hle' : ENNReal.ofReal V₀ ≤ volume ((V \ B) ∪ B) :=
        hV_vol.trans (measure_mono (subset_sdiff_union V B))
      have hle'' : ENNReal.ofReal V₀ ≤ volume (V \ B) + ENNReal.ofReal V₀ / 2 :=
        hle'.trans ((measure_union_le _ _).trans (add_le_add le_rfl hB_le))
      have hsub := tsub_le_iff_right.mpr hle''
      have heq : ENNReal.ofReal V₀ - ENNReal.ofReal V₀ / 2 = ENNReal.ofReal V₀ / 2 := by
        rw [← ENNReal.ofReal_ofNat (2 : ℕ), ← ENNReal.ofReal_div_of_pos two_pos,
          ← ENNReal.ofReal_sub _ (half_pos hV₀).le]
        congr 1; ring
      rwa [heq] at hsub
    have hc_pt : ∀ᵐ x ∂volume.restrict (V \ B), (‖c‖ₑ - Λ) ^ r ≤ ‖u x‖ₑ ^ r := by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset (sdiff_subset.trans hVQ) hw₀_ae,
        ae_restrict_mem (hVm.diff hBm)] with x hwx hxVB
      have hw0_lt : ‖w₀ x‖ₑ < Λ := lt_of_not_ge fun hge ↦ hxVB.2 ⟨hxVB.1, hge⟩
      have htri : ‖c‖ₑ ≤ ‖u x‖ₑ + ‖w x‖ₑ := by
        rw [show c = u x - w x by dsimp [w]; ring]; exact eNorm_sub_le
      rw [hwx] at htri
      exact ENNReal.rpow_le_rpow (tsub_le_iff_right.mpr (htri.trans (add_le_add le_rfl hw0_lt.le)))
        hr.le
    have hint_VB : (‖c‖ₑ - Λ) ^ r * (ENNReal.ofReal V₀ / 2) ≤ ∫⁻ x in V, ‖u x‖ₑ ^ r := by
      calc (‖c‖ₑ - Λ) ^ r * (ENNReal.ofReal V₀ / 2)
          ≤ (‖c‖ₑ - Λ) ^ r * volume (V \ B) := by gcongr
        _ = ∫⁻ _ in V \ B, (‖c‖ₑ - Λ) ^ r := by rw [lintegral_const, Measure.restrict_apply_univ]
        _ ≤ ∫⁻ x in V \ B, ‖u x‖ₑ ^ r := lintegral_mono_ae hc_pt
        _ ≤ ∫⁻ x in V, ‖u x‖ₑ ^ r := lintegral_mono_set sdiff_subset
    have hhalf_pos : 0 < ENNReal.ofReal V₀ / 2 := ENNReal.div_pos hV0_ne (by norm_num)
    have hhalf_top : ENNReal.ofReal V₀ / 2 ≠ ⊤ :=
      ENNReal.div_ne_top ENNReal.ofReal_ne_top two_ne_zero
    have hle_pow : (‖c‖ₑ - Λ) ^ r ≤ (ENNReal.ofReal V₀ / 2)⁻¹ * ∫⁻ x in V, ‖u x‖ₑ ^ r := by
      calc (‖c‖ₑ - Λ) ^ r
          = ((‖c‖ₑ - Λ) ^ r * (ENNReal.ofReal V₀ / 2)) * (ENNReal.ofReal V₀ / 2)⁻¹ := by
            rw [mul_assoc, ENNReal.mul_inv_cancel hhalf_pos.ne' hhalf_top, mul_one]
        _ ≤ (∫⁻ x in V, ‖u x‖ₑ ^ r) * (ENNReal.ofReal V₀ / 2)⁻¹ := by gcongr
        _ = (ENNReal.ofReal V₀ / 2)⁻¹ * ∫⁻ x in V, ‖u x‖ₑ ^ r := mul_comm _ _
    have hrpow := ENNReal.rpow_le_rpow hle_pow (by positivity : 0 ≤ 1 / r)
    rw [← ENNReal.rpow_mul, mul_one_div_cancel hr.ne', ENNReal.rpow_one,
      ENNReal.mul_rpow_of_nonneg _ _ (by positivity)] at hrpow
    have hRcoeff : (ENNReal.ofReal V₀ / 2)⁻¹ ^ (1 / r) = ENNReal.ofReal ((2 / V₀) ^ (1 / r)) := by
      rw [← ENNReal.ofReal_ofNat (2 : ℕ), ← ENNReal.ofReal_div_of_pos two_pos,
        ← ENNReal.ofReal_inv_of_pos (half_pos hV₀),
        ENNReal.ofReal_rpow_of_nonneg (inv_nonneg.mpr (half_pos hV₀).le) (by positivity), inv_div]
    rw [hRcoeff] at hrpow
    exact le_add_tsub.trans (by gcongr)

/-- **Generalized $L^p$--$L^r$ Poincaré inequality (extended-real form)** on a connected bounded
Lipschitz domain $Q \subset \mathbb{R}^d$ ($1 \le p \le \infty$, $0 < r < \infty$): for any
$V_0 > 0$, there exists $C > 0$ depending only on $(Q, p, r, V_0)$ such that every
$u \in W^{1,p}(Q)$ and every measurable subset $V \subseteq Q$ with $|V| \ge V_0$ obey
`‖u‖_{W^{1,p}(Q)} ≤ C * (‖∇u‖_{L^p(Q)} + (∫_V |u|^r dx)^{1/r})`. -/
theorem generalized_poincare_ennreal {d : ℕ} {Q : Opens (EuclideanSpace ℝ (Fin d))}
    (hQ : IsBoundedLipschitzDomain (Q : Set (EuclideanSpace ℝ (Fin d))))
    (hconn : IsConnected (Q : Set (EuclideanSpace ℝ (Fin d))))
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {r V₀ : ℝ} (hr : 0 < r) (hV₀ : 0 < V₀) :
    ∃ C : ℝ, 0 < C ∧
      ∀ V : Set (EuclideanSpace ℝ (Fin d)),
        V ⊆ (Q : Set (EuclideanSpace ℝ (Fin d))) →
        MeasurableSet V →
        ENNReal.ofReal V₀ ≤ volume V →
        ∀ u : W1p volume Q p,
          ENNReal.ofReal ‖u‖ ≤
            ENNReal.ofReal C *
              (‖W1p.gradient u‖ₑ +
                (∫⁻ x in V, ‖W1p.value u x‖ₑ ^ r) ^ (1 / r)) := by
  let μ := volume.restrict (Q : Set (EuclideanSpace ℝ (Fin d)))
  have hbdd := (isBoundedLipschitzDomain_iff.mp hQ).1
  have hfin_top : volume (Q : Set (EuclideanSpace ℝ (Fin d))) < ⊤ := hbdd.measure_lt_top
  have hQ_ne : volume (Q : Set (EuclideanSpace ℝ (Fin d))) ≠ 0 :=
    Q.isOpen.measure_ne_zero volume hconn.nonempty
  have hμ_ne : μ ≠ 0 := mt Measure.restrict_eq_zero.1 hQ_ne
  have hμ_ne_top : μ univ ≠ ∞ := by rw [Measure.restrict_apply_univ]; exact hfin_top.ne
  have hp_ne_zero : p ≠ 0 := (zero_lt_one.trans_le Fact.out).ne'
  obtain ⟨C₀, hC₀_nn, hPW⟩ := W1p.exists_eLpNorm_value_sub_setAverage_le_of_isCompactOperator
    (TauCeti.PDE.isCompactOperator_valueL (p := p) hQ) hconn.isPreconnected hfin_top.ne
    subset_rfl hQ_ne
  let Mp : ℝ := ((μ univ) ^ (1 / p.toReal)).toReal
  have hMp0 : 0 ≤ Mp := ENNReal.toReal_nonneg
  have hMp_eq : (μ univ) ^ (1 / p.toReal) = ENNReal.ofReal Mp :=
    (ENNReal.ofReal_toReal (ENNReal.rpow_ne_top_of_nonneg (by positivity) hμ_ne_top)).symm
  let M1p : ℝ := ((μ univ) ^ (1 - 1 / p.toReal)).toReal
  have h1p_exp : 0 ≤ 1 - 1 / p.toReal := by
    rcases eq_or_ne p ∞ with rfl | hp_top
    · simp
    · exact sub_nonneg.mpr (div_le_one_of_le₀
        (by simpa using ENNReal.toReal_mono hp_top (Fact.out : 1 ≤ p)) (by positivity))
  have hM1p_eq : (μ univ) ^ (1 - 1 / p.toReal) = ENNReal.ofReal M1p :=
    (ENNReal.ofReal_toReal (ENNReal.rpow_ne_top_of_nonneg h1p_exp hμ_ne_top)).symm
  let C₁ : ℝ := C₀ * M1p
  let Λcoeff : ℝ := 2 * V₀⁻¹ * C₁
  let Rcoeff : ℝ := (2 / V₀) ^ (1 / r)
  let C : ℝ := C₀ + Mp * Λcoeff + 1 + Mp * Rcoeff
  have hC_pos : 0 < C := by
    have : 0 ≤ C₀ + Mp * Λcoeff := by positivity
    have : 0 ≤ Mp * Rcoeff := by positivity
    linarith
  refine ⟨C, hC_pos, fun V hVQ hVm hV_vol u ↦ ?_⟩
  let c : ℝ := ⨍ y in (Q : Set (EuclideanSpace ℝ (Fin d))), W1p.value u y
  let w : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ W1p.value u x - c
  have hw_meas : AEStronglyMeasurable w μ :=
    (Lp.aestronglyMeasurable (W1p.value u)).sub aestronglyMeasurable_const
  have hw_l1 : ∫⁻ x, ‖w x‖ₑ ∂μ ≤ ENNReal.ofReal C₁ * ‖W1p.gradient u‖ₑ := by
    calc ∫⁻ x, ‖w x‖ₑ ∂μ = eLpNorm w 1 μ := (eLpNorm_one_eq_lintegral_eNorm hw_meas).symm
      _ ≤ eLpNorm w p μ * (μ univ) ^ (1 / (1 : ℝ≥0∞).toReal - 1 / p.toReal) :=
          eLpNorm_le_eLpNorm_mul_rpow_measure_univ Fact.out hw_meas
      _ ≤ (ENNReal.ofReal C₀ * ‖W1p.gradient u‖ₑ) * ENNReal.ofReal M1p := by
          rw [ENNReal.toReal_one, div_one, hM1p_eq]; have := hPW u; gcongr
      _ = ENNReal.ofReal C₁ * ‖W1p.gradient u‖ₑ := by
          rw [mul_right_comm, ← ENNReal.ofReal_mul hC₀_nn]
  have hc_bound := poincare_mean_bound hVQ hVm hr hV₀
    hV_vol c (Lp.aestronglyMeasurable (W1p.value u)) eNorm_ne_top hw_l1
  have hval_lp : eLpNorm (W1p.value u : EuclideanSpace ℝ (Fin d) → ℝ) p μ ≤
      ENNReal.ofReal C₀ * ‖W1p.gradient u‖ₑ + ‖c‖ₑ * ENNReal.ofReal Mp := by
    rw [show (W1p.value u : EuclideanSpace ℝ (Fin d) → ℝ) = w + fun _ ↦ c by ext x; simp [w]]
    calc eLpNorm (w + fun _ ↦ c) p μ
        ≤ eLpNorm w p μ + eLpNorm (fun _ ↦ c) p μ := eLpNorm_add_le Fact.out
      _ ≤ ENNReal.ofReal C₀ * ‖W1p.gradient u‖ₑ + ‖c‖ₑ * ENNReal.ofReal Mp := by
          rw [eLpNorm_const c hp_ne_zero hμ_ne, hMp_eq]; have := hPW u; gcongr
  have hu_le : ENNReal.ofReal ‖u‖ ≤
      eLpNorm (W1p.value u : EuclideanSpace ℝ (Fin d) → ℝ) p μ + ‖W1p.gradient u‖ₑ := by
    refine (ENNReal.ofReal_le_ofReal (W1p.norm_le_norm_value_add_norm_gradient u)).trans_eq ?_
    rw [ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _), ofReal_norm, ofReal_norm, Lp.eNorm_def]
  have hC1 : ENNReal.ofReal (C₀ + Mp * Λcoeff + 1) ≤ ENNReal.ofReal C := by
    have hnn : 0 ≤ Mp * Rcoeff := by positivity
    exact ENNReal.ofReal_le_ofReal (by dsimp [C]; linarith)
  have hC2 : ENNReal.ofReal (Mp * Rcoeff) ≤ ENNReal.ofReal C := by
    have hnn : 0 ≤ C₀ + Mp * Λcoeff + 1 := by positivity
    exact ENNReal.ofReal_le_ofReal (by dsimp [C]; linarith)
  have hadd3 : ENNReal.ofReal (C₀ + Mp * Λcoeff + 1) =
      ENNReal.ofReal C₀ + ENNReal.ofReal (Mp * Λcoeff) + 1 := by
    rw [ENNReal.ofReal_add (by positivity) zero_le_one, ENNReal.ofReal_one,
      ENNReal.ofReal_add hC₀_nn (by positivity)]
  have hterm2 :
      (ENNReal.ofReal Λcoeff * ‖W1p.gradient u‖ₑ +
          ENNReal.ofReal Rcoeff * (∫⁻ x in V, ‖W1p.value u x‖ₑ ^ r) ^ (1 / r)) *
          ENNReal.ofReal Mp =
        ENNReal.ofReal (Mp * Λcoeff) * ‖W1p.gradient u‖ₑ +
          ENNReal.ofReal (Mp * Rcoeff) * (∫⁻ x in V, ‖W1p.value u x‖ₑ ^ r) ^ (1 / r) := by
    rw [add_mul]
    congr 1
    · rw [mul_comm _ (ENNReal.ofReal Mp), ← mul_assoc, ← ENNReal.ofReal_mul hMp0]
    · rw [mul_comm _ (ENNReal.ofReal Mp), ← mul_assoc, ← ENNReal.ofReal_mul hMp0]
  calc ENNReal.ofReal ‖u‖
      ≤ ENNReal.ofReal C₀ * ‖W1p.gradient u‖ₑ +
          (ENNReal.ofReal Λcoeff * ‖W1p.gradient u‖ₑ +
            ENNReal.ofReal Rcoeff * (∫⁻ x in V, ‖W1p.value u x‖ₑ ^ r) ^ (1 / r)) *
            ENNReal.ofReal Mp + ‖W1p.gradient u‖ₑ :=
        hu_le.trans (by
          have : eLpNorm (W1p.value u : EuclideanSpace ℝ (Fin d) → ℝ) p μ ≤
              ENNReal.ofReal C₀ * ‖W1p.gradient u‖ₑ +
                (ENNReal.ofReal Λcoeff * ‖W1p.gradient u‖ₑ +
                  ENNReal.ofReal Rcoeff * (∫⁻ x in V, ‖W1p.value u x‖ₑ ^ r) ^ (1 / r)) *
                  ENNReal.ofReal Mp := hval_lp.trans (by gcongr)
          gcongr)
    _ = ENNReal.ofReal (C₀ + Mp * Λcoeff + 1) * ‖W1p.gradient u‖ₑ +
          ENNReal.ofReal (Mp * Rcoeff) * (∫⁻ x in V, ‖W1p.value u x‖ₑ ^ r) ^ (1 / r) := by
        rw [hterm2, hadd3, add_mul, add_mul, one_mul]; ring
    _ ≤ ENNReal.ofReal C * (‖W1p.gradient u‖ₑ + (∫⁻ x in V, ‖W1p.value u x‖ₑ ^ r) ^ (1 / r)) := by
        rw [mul_add]; gcongr

/-- **Generalized $L^p$--$L^r$ Poincaré inequality (real-valued integrable form)** on a connected
bounded Lipschitz domain $Q \subset \mathbb{R}^d$ ($1 \le p \le \infty$, $0 < r < \infty$). -/
theorem generalized_poincare {d : ℕ} {Q : Opens (EuclideanSpace ℝ (Fin d))}
    (hQ : IsBoundedLipschitzDomain (Q : Set (EuclideanSpace ℝ (Fin d))))
    (hconn : IsConnected (Q : Set (EuclideanSpace ℝ (Fin d))))
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {r V₀ : ℝ} (hr : 0 < r) (hV₀ : 0 < V₀) :
    ∃ C : ℝ, 0 < C ∧
      ∀ V : Set (EuclideanSpace ℝ (Fin d)),
        V ⊆ (Q : Set (EuclideanSpace ℝ (Fin d))) →
        MeasurableSet V →
        ENNReal.ofReal V₀ ≤ volume V →
        ∀ u : W1p volume Q p,
          IntegrableOn (fun x ↦ |W1p.value u x| ^ r) V volume →
          ‖u‖ ≤ C * (‖W1p.gradient u‖ +
            (∫ x in V, |W1p.value u x| ^ r) ^ (1 / r)) := by
  obtain ⟨C, hC_pos, hgen⟩ := generalized_poincare_ennreal (p := p) hQ hconn hr hV₀
  refine ⟨C, hC_pos, fun V hVQ hVm hV_vol u hint ↦ ?_⟩
  have hle := hgen V hVQ hVm hV_vol u
  have hnonneg : 0 ≤ᵐ[volume.restrict V] fun x ↦ |W1p.value u x| ^ r :=
    Filter.Eventually.of_forall fun _ ↦ Real.rpow_nonneg (abs_nonneg _) r
  have hint_eq : ∫⁻ x in V, ‖W1p.value u x‖ₑ ^ r =
      ENNReal.ofReal (∫ x in V, |W1p.value u x| ^ r) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint hnonneg]
    refine lintegral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hr.le]
  have hrhs_eq : ENNReal.ofReal C *
      (‖W1p.gradient u‖ₑ + (∫⁻ x in V, ‖W1p.value u x‖ₑ ^ r) ^ (1 / r)) =
      ENNReal.ofReal (C * (‖W1p.gradient u‖ +
        (∫ x in V, |W1p.value u x| ^ r) ^ (1 / r))) := by
    have hint_nn : 0 ≤ ∫ x in V, |W1p.value u x| ^ r := integral_nonneg fun _ ↦
      Real.rpow_nonneg (abs_nonneg _) r
    rw [hint_eq, ENNReal.ofReal_rpow_of_nonneg hint_nn (by positivity),
      ← ofReal_norm, ← ENNReal.ofReal_add (norm_nonneg _) (by positivity),
      ← ENNReal.ofReal_mul hC_pos.le]
  rw [hrhs_eq] at hle
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hle

end GeneralizedPoincare

/-! ### Section 3: Weighted $L^2$ Full-Strain Korn--Poincaré Inequality (Standard Lean Axioms) -/

section WeightedL2KornPoincare

open LineDeriv
open scoped Distributions LineDeriv TestFunction

private theorem exists_rigidMotion_of_sobolevSymmStrainL_eq_zero {d : ℕ}
    {Q : Opens (EuclideanSpace ℝ (Fin d))}
    (hQ_bdd : IsBounded (Q : Set (EuclideanSpace ℝ (Fin d))))
    (hconn : IsConnected (Q : Set (EuclideanSpace ℝ (Fin d))))
    {u : W1pVec Q 2} (hu : TauCeti.PDE.sobolevSymmStrainL u = 0) :
    ∃ (a : EuclideanSpace ℝ (Fin d))
      (B : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)),
      (∀ x y : EuclideanSpace ℝ (Fin d), ⟪B x, y⟫_ℝ = -⟪x, B y⟫_ℝ) ∧
      w1pVecValue u =ᵐ[volume.restrict (Q : Set (EuclideanSpace ℝ (Fin d)))]
        fun x ↦ a + B x := by
  let μ : Measure (EuclideanSpace ℝ (Fin d)) :=
    volume.restrict (Q : Set (EuclideanSpace ℝ (Fin d)))
  let e : Fin d → EuclideanSpace ℝ (Fin d) := fun m ↦ EuclideanSpace.single m (1 : ℝ)
  have : IsFiniteMeasure μ := ⟨by rw [Measure.restrict_apply_univ]; exact hQ_bdd.measure_lt_top⟩
  have hskew_lp (i j : Fin d) :
      TauCeti.PDE.w1pPartialDerivL j (u i) = -TauCeti.PDE.w1pPartialDerivL i (u j) := by
    have h0 : TauCeti.PDE.sobolevSymmStrainL u i j = 0 := by
      simpa only [PiLp.zero_apply] using congrArg (fun M ↦ M i j) hu
    rw [TauCeti.PDE.sobolevSymmStrainL_apply, smul_eq_zero] at h0
    exact eq_neg_of_add_eq_zero_left (h0.resolve_left (by norm_num))
  have hwd (i j : Fin d) :
      HasWeakLineDerivOn volume Q (W1p.value (u i))
        (TauCeti.PDE.w1pPartialDerivL j (u i)) (e j) := by
    refine ((W1p.hasWeakFDerivOn (u i)).hasWeakLineDerivOn (e j)).congr_ae_deriv ?_
    filter_upwards [TauCeti.PDE.w1pPartialDerivL_apply_ae j (u i)] with x hx
    rw [innerSL_apply_apply, hx]
  have hsecond (φ : 𝓓(Q, ℝ)) (i j k : Fin d) :
      ∫ x, lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x (e k) •
        (TauCeti.PDE.w1pPartialDerivL j (u i) : EuclideanSpace ℝ (Fin d) → ℝ) x = 0 := by
    let I : Fin d → Fin d → Fin d → ℝ := fun a b c ↦
      ∫ x, lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x (e c) •
        (TauCeti.PDE.w1pPartialDerivL b (u a) : EuclideanSpace ℝ (Fin d) → ℝ) x
    have hanti (a b c : Fin d) : I a b c = -I b a c := by
      have hae : (TauCeti.PDE.w1pPartialDerivL b (u a) : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[μ]
          fun x ↦ -(TauCeti.PDE.w1pPartialDerivL a (u b) : EuclideanSpace ℝ (Fin d) → ℝ) x := by
        rw [hskew_lp a b]; exact Lp.coeFn_neg _
      dsimp only [I]
      rw [← setIntegral_lineDeriv_smul_eq_integral_lineDeriv_smul (μ := volume) φ (e c),
        ← setIntegral_lineDeriv_smul_eq_integral_lineDeriv_smul (μ := volume) φ (e c),
        ← integral_neg]
      refine integral_congr_ae ?_
      filter_upwards [hae] with x hx; rw [hx, smul_neg]
    have hsym (a b c : Fin d) : I a b c = I a c b := by
      have hrep (p q : Fin d) : I a p q =
          -∫ x, lineDeriv ℝ (∂_{e q} φ : 𝓓(Q, ℝ)) x (e p) • W1p.value (u a) x := by
        have h1 := (hwd a p).integral_lineDeriv_smul_eq_neg_integral_smul (∂_{e q} φ)
        have h2 : (∫ x, (∂_{e q} φ) x •
            (TauCeti.PDE.w1pPartialDerivL p (u a) : EuclideanSpace ℝ (Fin d) → ℝ) x) =
            I a p q := by
          dsimp only [I]
          refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
          dsimp only; rw [TestFunction.lineDerivOp_apply]
        linarith
      rw [hrep b c, hrep c b]
      congr 1
      refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
      dsimp only; rw [TestFunction.lineDeriv_lineDerivOp_comm φ (e c) (e b) x]
    have hbraid : I i j k = -I i j k := calc
      I i j k = -I j i k := hanti i j k
      _ = -I j k i := by rw [hsym j i k]
      _ = I k j i := by rw [hanti j k i, neg_neg]
      _ = I k i j := hsym k j i
      _ = -I i k j := hanti k i j
      _ = -I i j k := by rw [hsym i k j]
    change I i j k = 0; linarith
  have hconst_exists (i j : Fin d) :
      ∃ c : ℝ, (TauCeti.PDE.w1pPartialDerivL j (u i) :
        EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[μ] fun _ ↦ c := by
    have hloc : LocallyIntegrableOn
        (TauCeti.PDE.w1pPartialDerivL j (u i) : EuclideanSpace ℝ (Fin d) → ℝ)
        (Q : Set (EuclideanSpace ℝ (Fin d))) volume :=
      IntegrableOn.locallyIntegrableOn
        ((Lp.memLp (TauCeti.PDE.w1pPartialDerivL j (u i))).integrable one_le_two)
    have hline (k : Fin d) :
        HasWeakLineDerivOn volume Q (TauCeti.PDE.w1pPartialDerivL j (u i))
          (fun _ ↦ (0 : ℝ)) (e k) := by
      rw [hasWeakLineDerivOn_iff_testFunction]
      exact ⟨inferInstance, hloc, locallyIntegrableOn_zero,
        fun φ ↦ by simpa using hsecond φ i j k⟩
    have hwf0 : HasWeakFDerivOn volume Q (TauCeti.PDE.w1pPartialDerivL j (u i))
        (fun _ ↦ (0 : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)) := by
      refine (EuclideanSpace.basisFun (Fin d) ℝ).toBasis.hasWeakFDerivOn_of_forall hloc fun k ↦ ?_
      simpa only [OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply, zero_apply] using
        hline k
    have hwf : HasWeakFDerivOn volume Q (TauCeti.PDE.w1pPartialDerivL j (u i))
        (fun x ↦ innerSL ℝ ((0 : Lp (EuclideanSpace ℝ (Fin d)) 2 μ) x)) := by
      refine hwf0.congr_ae_deriv ?_
      filter_upwards [Lp.coeFn_zero (EuclideanSpace ℝ (Fin d)) 2 μ] with x hx
      rw [hx, Pi.zero_apply, map_zero]
    let w : W1p volume Q 2 := W1p.mk (TauCeti.PDE.w1pPartialDerivL j (u i)) 0 hwf
    obtain ⟨c, hc⟩ := W1p.exists_value_ae_eq_const_of_gradient_eq_zero hconn.isPreconnected
      (W1p.gradient_mk _ _ hwf)
    refine ⟨c, ?_⟩
    rwa [show W1p.value w = TauCeti.PDE.w1pPartialDerivL j (u i) from W1p.value_mk _ _ hwf] at hc
  choose b hb using hconst_exists
  have : (ae μ).NeBot := ae_neBot.mpr
    (mt Measure.restrict_eq_zero.1 (Q.isOpen.measure_ne_zero volume hconn.nonempty))
  have hb_skew (i j : Fin d) : b i j = -b j i := by
    have hae_neg : (TauCeti.PDE.w1pPartialDerivL j (u i) :
          EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[μ]
        fun x ↦ -(TauCeti.PDE.w1pPartialDerivL i (u j) :
          EuclideanSpace ℝ (Fin d) → ℝ) x := by
      rw [hskew_lp i j]; exact Lp.coeFn_neg _
    have hpt : ∀ᵐ x ∂μ, b i j = -b j i := by
      filter_upwards [hb i j, hb j i, hae_neg] with x h1 h2 h3; rw [← h1, h3, h2]
    exact hpt.exists.choose_spec
  let B : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun x ↦ WithLp.toLp 2 (fun i ↦ ∑ j : Fin d, b i j * x j)
        map_add' := fun x y ↦ PiLp.ext fun i ↦ by
          change ∑ j : Fin d, b i j * (x j + y j) =
            (∑ j : Fin d, b i j * x j) + ∑ j : Fin d, b i j * y j
          simp [mul_add, Finset.sum_add_distrib]
        map_smul' := fun c x ↦ PiLp.ext fun i ↦ by
          change ∑ j : Fin d, b i j * (c * x j) = c * ∑ j : Fin d, b i j * x j
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ ↦ by ring }
  have hB_apply (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) : B x i = ∑ j : Fin d, b i j * x j := rfl
  have hB_skew (x y : EuclideanSpace ℝ (Fin d)) : ⟪B x, y⟫_ℝ = -⟪x, B y⟫_ℝ := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, hB_apply, Finset.mul_sum,
      Finset.sum_mul, ← Finset.sum_neg_distrib]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hb_skew j i]; ring
  have hdiff_const (i : Fin d) :
      ∃ c : ℝ, W1p.value (u i) =ᵐ[μ] fun x ↦ c + B x i := by
    let g_i : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun j ↦ b i j)
    let ℓ_i : StrongDual ℝ (EuclideanSpace ℝ (Fin d)) := innerSL ℝ g_i
    have hℓ_eq (x : EuclideanSpace ℝ (Fin d)) : ℓ_i x = B x i := by
      change ⟪g_i, x⟫_ℝ = B x i
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, g_i, hB_apply]
      change ∑ j : Fin d, x j * b i j = ∑ j : Fin d, b i j * x j
      exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
    obtain ⟨v, hv_val, hv_grad⟩ :=
      W1p.exists_value_gradient_ae_eq_continuousLinearMap (mu := volume) (Omega := Q) (p := 2)
        hQ_bdd ℓ_i
    have hsymm : (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm ℓ_i = g_i := by
      refine (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).injective ?_
      ext y; simp [InnerProductSpace.toDual_apply_apply, ℓ_i]
    rw [hsymm] at hv_grad
    have hgrad_eq : W1p.gradient (u i - v) = 0 := by
      rw [W1p.gradient_sub, sub_eq_zero]
      refine Lp.ext ?_
      have hcoord : ∀ᵐ x ∂μ, ∀ j : Fin d, W1p.gradient (u i) x j = g_i j := by
        rw [ae_all_iff]; intro j
        filter_upwards [TauCeti.PDE.w1pPartialDerivL_apply_ae j (u i), hb i j] with x hx1 hx2
        change W1p.gradient (u i) x j = b i j
        rw [← hx2, hx1, EuclideanSpace.inner_single_right, one_mul, conj_trivial]
      filter_upwards [hcoord, hv_grad] with x hx1 hx2
      rw [hx2]; exact PiLp.ext fun j ↦ hx1 j
    obtain ⟨c, hc⟩ := W1p.exists_value_ae_eq_const_of_gradient_eq_zero hconn.isPreconnected hgrad_eq
    refine ⟨c, ?_⟩
    filter_upwards [hc, W1p.value_sub_ae (u i) v, hv_val] with x h1 h2 h3
    have h1' : W1p.value (u i - v) x = c := h1
    have h2' : W1p.value (u i - v) x = W1p.value (u i) x - W1p.value v x := h2
    have h3' : W1p.value v x = ℓ_i x := h3
    rw [← hℓ_eq x]; linarith
  choose a_coord ha_coord using hdiff_const
  refine ⟨WithLp.toLp 2 a_coord, B, hB_skew, ?_⟩
  have hae : ∀ᵐ x ∂μ, ∀ i : Fin d, W1p.value (u i) x = a_coord i + B x i :=
    ae_all_iff.mpr ha_coord
  filter_upwards [hae] with x hx
  ext i
  exact hx i

private theorem isCompactOperator_sobolevH1VecValueL {d : ℕ} (hd : 0 < d)
    {Q : Opens (EuclideanSpace ℝ (Fin d))}
    (hQ : IsBoundedLipschitzDomain (Q : Set (EuclideanSpace ℝ (Fin d)))) :
    IsCompactOperator (TauCeti.PDE.sobolevH1VecValueL (Ω := Q)) := by
  have heq : (TauCeti.PDE.sobolevH1VecValueL (Ω := Q) : TauCeti.PDE.SobolevH1Vec Q → _) =
      (TauCeti.PDE.sobolevHkVecCastLEL (Ω := Q) (Nat.zero_le 1) :
        TauCeti.PDE.SobolevHkVec Q 1 → TauCeti.PDE.SobolevHkVec Q 0) := by
    funext u
    refine PiLp.ext fun i ↦ ?_
    have h1 := TauCeti.PDE.sobolevHkVecCastLEL_apply (Ω := Q) (Nat.zero_le 1)
      (u : TauCeti.PDE.SobolevHkVec Q 1) i
    rw [TauCeti.PDE.wkpCastLEL_succ (le_refl 0), TauCeti.PDE.wkpCastLEL_refl,
      ContinuousLinearMap.id_comp, Wkp.lowerOrderL_apply, Wkp.lowerOrder_zero] at h1
    rw [TauCeti.PDE.sobolevH1VecValueL_apply]
    exact h1.symm
  rw [heq]
  exact TauCeti.PDE.isCompactOperator_sobolevHkVecCastLEL_of_isBoundedLipschitzDomain
    hd hQ zero_lt_one

private theorem korn2_norm_split {d : ℕ} {Q : Opens (EuclideanSpace ℝ (Fin d))}
    {C₂ : ℝ} (hC₂ : 0 < C₂)
    (hKorn₂ : ∀ u : TauCeti.PDE.SobolevH1Vec Q,
      C₂ * ‖u‖ ^ 2 ≤ ‖TauCeti.PDE.sobolevSymmStrainL u‖ ^ 2 +
        ‖TauCeti.PDE.sobolevH1VecValueL u‖ ^ 2)
    (u : TauCeti.PDE.SobolevH1Vec Q) :
    ‖u‖ ≤ Real.sqrt C₂⁻¹ * ‖TauCeti.PDE.sobolevSymmStrainL u‖ +
      ‖(Real.sqrt C₂⁻¹ • TauCeti.PDE.sobolevH1VecValueL (Ω := Q)) u‖ := by
  have h1 : ‖u‖ ^ 2 ≤ C₂⁻¹ *
      (‖TauCeti.PDE.sobolevSymmStrainL u‖ ^ 2 + ‖TauCeti.PDE.sobolevH1VecValueL u‖ ^ 2) :=
    (le_inv_mul_iff₀ hC₂).mpr (hKorn₂ u)
  have hsq_c : Real.sqrt C₂⁻¹ ^ 2 = C₂⁻¹ := Real.sq_sqrt (inv_nonneg.mpr hC₂.le)
  have h2 : C₂⁻¹ * (‖TauCeti.PDE.sobolevSymmStrainL u‖ ^ 2 +
        ‖TauCeti.PDE.sobolevH1VecValueL u‖ ^ 2) ≤
      (Real.sqrt C₂⁻¹ * ‖TauCeti.PDE.sobolevSymmStrainL u‖ +
        Real.sqrt C₂⁻¹ * ‖TauCeti.PDE.sobolevH1VecValueL u‖) ^ 2 := by
    rw [add_pow_two, mul_pow, mul_pow, hsq_c]
    have hcross : 0 ≤ 2 * (Real.sqrt C₂⁻¹ * ‖TauCeti.PDE.sobolevSymmStrainL u‖) *
        (Real.sqrt C₂⁻¹ * ‖TauCeti.PDE.sobolevH1VecValueL u‖) := by positivity
    linarith
  have hsq := Real.sqrt_le_sqrt (h1.trans h2)
  rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (by positivity)] at hsq
  simpa only [smul_apply, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _)] using hsq

private theorem exists_rigidMotion_sublevel_lt {d : ℕ} {Q : Opens (EuclideanSpace ℝ (Fin d))}
    (hQ_lt : volume (Q : Set (EuclideanSpace ℝ (Fin d))) < ⊤)
    (a : EuclideanSpace ℝ (Fin d))
    (B : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (hr_ne0 : ∃ x₀ : EuclideanSpace ℝ (Fin d), a + B x₀ ≠ 0)
    {eps : ℝ} (heps : 0 < eps) :
    ∃ k₀ : ℕ, volume ((Q : Set (EuclideanSpace ℝ (Fin d))) ∩
      {x : EuclideanSpace ℝ (Fin d) | ‖a + B x‖ ≤ ((k₀ : ℝ) + 1)⁻¹}) < ENNReal.ofReal eps := by
  let r : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun x ↦ a + B x
  have hr_cont : Continuous r := continuous_const.add B.continuous
  have hr_zero_null : volume {x | r x = 0} = 0 := by
    by_cases hne : ({x | r x = 0} : Set (EuclideanSpace ℝ (Fin d))).Nonempty
    · obtain ⟨x₁, hx₁⟩ := hne
      let s : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d)) :=
        AffineSubspace.mk' x₁ (LinearMap.ker B.toLinearMap)
      have hs_eq : (s : Set (EuclideanSpace ℝ (Fin d))) = {x | r x = 0} := by
        ext x
        simp only [s, SetLike.mem_coe, AffineSubspace.mem_mk', vsub_eq_sub, LinearMap.mem_ker,
          ContinuousLinearMap.coe_coe, map_sub, sub_eq_zero, mem_ofPred_eq, r]
        have hx₁' : a + B x₁ = 0 := hx₁
        exact ⟨fun h ↦ by rw [h]; exact hx₁',
          fun hx ↦ by rw [eq_neg_of_add_eq_zero_right hx, eq_neg_of_add_eq_zero_right hx₁']⟩
      have hs_ne_top : s ≠ ⊤ := by
        intro htop
        have hker : LinearMap.ker B.toLinearMap = ⊤ := by
          rw [← AffineSubspace.direction_mk' x₁ (LinearMap.ker B.toLinearMap)]
          change s.direction = ⊤
          rw [htop]; exact AffineSubspace.direction_top ℝ _ _
        obtain ⟨x₀, hx₀⟩ := hr_ne0
        have hBx0 : B (x₀ - x₁) = 0 := by
          change x₀ - x₁ ∈ LinearMap.ker B.toLinearMap; rw [hker]; trivial
        rw [map_sub, sub_eq_zero] at hBx0
        exact hx₀ (by rw [hBx0]; exact hx₁)
      rw [← hs_eq]
      exact Measure.addHaar_affineSubspace volume s hs_ne_top
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      rw [hne, measure_empty]
  let U : ℕ → Set (EuclideanSpace ℝ (Fin d)) := fun k ↦
    (Q : Set (EuclideanSpace ℝ (Fin d))) ∩ {x | ‖r x‖ ≤ ((k : ℝ) + 1)⁻¹}
  have hUm (k : ℕ) : MeasurableSet (U k) :=
    Q.isOpen.measurableSet.inter (isClosed_le hr_cont.norm continuous_const).measurableSet
  have hU_anti : Antitone U := fun m n hmn x ⟨hxQ, hxnorm⟩ ↦
    ⟨hxQ, hxnorm.trans ((inv_le_inv₀ (by positivity) (by positivity)).mpr
      (by gcongr : (m : ℝ) + 1 ≤ n + 1))⟩
  have hU_iInter : volume (⋂ k : ℕ, U k) = 0 := by
    refine measure_mono_null (fun x hx ↦ ?_) hr_zero_null
    rw [mem_iInter] at hx
    exact norm_eq_zero.mp (le_antisymm
      (ge_of_tendsto tendsto_one_div_add_atTop_nhds_zero_nat
        (Filter.Eventually.of_forall fun k ↦ (hx k).2.trans_eq (one_div ((k : ℝ) + 1)).symm))
      (norm_nonneg _))
  have hU_tend : Tendsto (fun k ↦ volume (U k)) atTop (𝓝 0) := by
    have ht := tendsto_measure_iInter_atTop (μ := volume) (fun k ↦ (hUm k).nullMeasurableSet)
      hU_anti ⟨0, ((measure_mono inter_subset_left).trans_lt hQ_lt).ne⟩
    rwa [hU_iInter] at ht
  exact ((tendsto_order.1 hU_tend).2 (ENNReal.ofReal eps) (ENNReal.ofReal_pos.mpr heps)).exists

private theorem lintegral_set_le_of_lalpha_bound {d : ℕ}
    {Q : Opens (EuclideanSpace ℝ (Fin d))} {E : Set (EuclideanSpace ℝ (Fin d))}
    (hEQ : E ⊆ (Q : Set (EuclideanSpace ℝ (Fin d))))
    {M₀ K α eps : ℝ} (hK : 0 < K) (hα : 1 < α) (heps : 0 ≤ eps)
    (heps_bound : K ^ (1 / α) * (2 * eps) ^ (1 - 1 / α) ≤ M₀ / 4)
    (hE_vol : volume E ≤ ENNReal.ofReal (2 * eps))
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_meas : AEStronglyMeasurable f (volume.restrict (Q : Set (EuclideanSpace ℝ (Fin d)))))
    (hf_nn : ∀ᵐ x ∂volume.restrict (Q : Set (EuclideanSpace ℝ (Fin d))), 0 ≤ f x)
    (hf_alpha_int : IntegrableOn (fun x ↦ f x ^ α)
      (Q : Set (EuclideanSpace ℝ (Fin d))) volume)
    (hf_alpha_le : ∫ x in (Q : Set (EuclideanSpace ℝ (Fin d))), f x ^ α ≤ K) :
    ∫⁻ x in E, ENNReal.ofReal (f x) ≤ ENNReal.ofReal (M₀ / 4) := by
  let μ : Measure (EuclideanSpace ℝ (Fin d)) :=
    volume.restrict (Q : Set (EuclideanSpace ℝ (Fin d)))
  let pα : ℝ≥0∞ := ENNReal.ofReal α
  have hpα_ge1 : (1 : ℝ≥0∞) ≤ pα := ENNReal.one_le_ofReal.mpr hα.le
  have hpα_ne0 : pα ≠ 0 := (ENNReal.ofReal_pos.mpr (zero_lt_one.trans hα)).ne'
  have hpα_ne_top : pα ≠ ∞ := ENNReal.ofReal_ne_top
  have hpα_real : pα.toReal = α := ENNReal.toReal_ofReal (zero_lt_one.trans hα).le
  have hfm_E : AEStronglyMeasurable f (volume.restrict E) :=
    hf_meas.mono_measure (Measure.restrict_mono hEQ le_rfl)
  have hnn_Q : (fun x ↦ ‖f x‖ₑ ^ α) =ᵐ[μ] fun x ↦ ENNReal.ofReal (f x ^ α) := by
    filter_upwards [hf_nn] with x hx
    rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg hx,
      ENNReal.ofReal_rpow_of_nonneg hx (by positivity)]
  have hnn_rpow : 0 ≤ᵐ[μ] fun x ↦ f x ^ α := by
    filter_upwards [hf_nn] with x hx; exact Real.rpow_nonneg hx α
  have hLpα_Q : eLpNorm f pα μ ≤ ENNReal.ofReal (K ^ (1 / α)) := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hpα_ne0 hpα_ne_top hf_meas, hpα_real,
      lintegral_congr_ae hnn_Q, ← ofReal_integral_eq_lintegral_ofReal hf_alpha_int hnn_rpow]
    calc (ENNReal.ofReal (∫ x in (Q : Set _), f x ^ α)) ^ (1 / α)
        ≤ (ENNReal.ofReal K) ^ (1 / α) :=
          ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hf_alpha_le) (by positivity)
      _ = ENNReal.ofReal (K ^ (1 / α)) := ENNReal.ofReal_rpow_of_nonneg hK.le (by positivity)
  have hLpα_E : eLpNorm f pα (volume.restrict E) ≤ ENNReal.ofReal (K ^ (1 / α)) :=
    (eLpNorm_mono_measure _ (Measure.restrict_mono hEQ le_rfl)).trans hLpα_Q
  have hvol_E : (volume.restrict E univ) ^ (1 / (1 : ℝ≥0∞).toReal - 1 / pα.toReal) ≤
      ENNReal.ofReal ((2 * eps) ^ (1 - 1 / α)) := by
    rw [Measure.restrict_apply_univ, ENNReal.toReal_one, div_one, hpα_real]
    have hexp : 0 ≤ 1 - 1 / α := sub_nonneg.mpr (div_le_one_of_le₀ hα.le (by positivity))
    calc (volume E) ^ (1 - 1 / α)
        ≤ (ENNReal.ofReal (2 * eps)) ^ (1 - 1 / α) := ENNReal.rpow_le_rpow hE_vol hexp
      _ = ENNReal.ofReal ((2 * eps) ^ (1 - 1 / α)) :=
          ENNReal.ofReal_rpow_of_nonneg (by positivity) hexp
  have hnn_E : (fun x ↦ ENNReal.ofReal (f x)) =ᵐ[volume.restrict E] fun x ↦ ‖f x‖ₑ := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hEQ hf_nn] with x hx
    rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg hx]
  calc ∫⁻ x in E, ENNReal.ofReal (f x)
      = eLpNorm f 1 (volume.restrict E) := by
          rw [lintegral_congr_ae hnn_E, eLpNorm_one_eq_lintegral_eNorm hfm_E]
    _ ≤ eLpNorm f pα (volume.restrict E) *
          (volume.restrict E univ) ^ (1 / (1 : ℝ≥0∞).toReal - 1 / pα.toReal) :=
        eLpNorm_le_eLpNorm_mul_rpow_measure_univ hpα_ge1 hfm_E
    _ ≤ ENNReal.ofReal (K ^ (1 / α)) * ENNReal.ofReal ((2 * eps) ^ (1 - 1 / α)) := by gcongr
    _ = ENNReal.ofReal (K ^ (1 / α) * (2 * eps) ^ (1 - 1 / α)) :=
        (ENNReal.ofReal_mul (by positivity)).symm
    _ ≤ ENNReal.ofReal (M₀ / 4) := ENNReal.ofReal_le_ofReal heps_bound

private theorem weighted_l2_normalize_step {d : ℕ} {Q : Opens (EuclideanSpace ℝ (Fin d))}
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (v : TauCeti.PDE.SobolevH1Vec Q) (n : ℕ)
    (hlt : ENNReal.ofReal ((n : ℝ) + 1) *
      (‖TauCeti.PDE.sobolevSymmStrainL v‖ₑ +
        ∫⁻ x in (Q : Set (EuclideanSpace ℝ (Fin d))),
          ENNReal.ofReal (f x) * ‖w1pVecValue v x‖ₑ) < ENNReal.ofReal ‖v‖) :
    let w : TauCeti.PDE.SobolevH1Vec Q := (‖v‖⁻¹ : ℝ) • v
    ‖w‖ = 1 ∧
      ‖TauCeti.PDE.sobolevSymmStrainL w‖ₑ +
        ∫⁻ x in (Q : Set (EuclideanSpace ℝ (Fin d))),
          ENNReal.ofReal (f x) * ‖w1pVecValue w x‖ₑ ≤ ENNReal.ofReal ((n : ℝ) + 1)⁻¹ := by
  intro w
  let μ := volume.restrict (Q : Set (EuclideanSpace ℝ (Fin d)))
  have hv_pos : 0 < ‖v‖ := by
    by_contra hle; push Not at hle
    rw [ENNReal.ofReal_eq_zero.mpr hle] at hlt
    exact not_lt_zero hlt
  have hw_norm : ‖w‖ = 1 := by
    dsimp only [w]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hv_pos.le), inv_mul_cancel₀ hv_pos.ne']
  refine ⟨hw_norm, ?_⟩
  have hstrain : ‖TauCeti.PDE.sobolevSymmStrainL w‖ₑ =
      ENNReal.ofReal ‖v‖⁻¹ * ‖TauCeti.PDE.sobolevSymmStrainL v‖ₑ := by
    dsimp only [w]
    rw [map_smul, eNorm_smul, Real.eNorm_eq_ofReal_abs, abs_of_pos (inv_pos.mpr hv_pos)]
  have hval : ∫⁻ x, ENNReal.ofReal (f x) * ‖w1pVecValue w x‖ₑ ∂μ =
      ENNReal.ofReal ‖v‖⁻¹ *
        ∫⁻ x, ENNReal.ofReal (f x) * ‖w1pVecValue v x‖ₑ ∂μ := by
    have hae : (fun x ↦ ENNReal.ofReal (f x) * ‖w1pVecValue w x‖ₑ) =ᵐ[μ]
        fun x ↦ ENNReal.ofReal ‖v‖⁻¹ *
          (ENNReal.ofReal (f x) * ‖w1pVecValue v x‖ₑ) := by
      filter_upwards [w1pVecValue_smul_ae (p := 2) (‖v‖⁻¹) v] with x hx
      change ENNReal.ofReal (f x) * ‖w1pVecValue ((‖v‖⁻¹ : ℝ) • v) x‖ₑ = _
      rw [hx, eNorm_smul, Real.eNorm_eq_ofReal_abs, abs_of_pos (inv_pos.mpr hv_pos),
        mul_left_comm]
    rw [lintegral_congr_ae hae, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have hscaled : ENNReal.ofReal ((n : ℝ) + 1) *
      (‖TauCeti.PDE.sobolevSymmStrainL w‖ₑ +
        ∫⁻ x, ENNReal.ofReal (f x) * ‖w1pVecValue w x‖ₑ ∂μ) ≤ 1 := by
    rw [hstrain, hval, ← mul_add, mul_left_comm]
    calc ENNReal.ofReal ‖v‖⁻¹ *
          (ENNReal.ofReal ((n : ℝ) + 1) *
            (‖TauCeti.PDE.sobolevSymmStrainL v‖ₑ +
              ∫⁻ x, ENNReal.ofReal (f x) * ‖w1pVecValue v x‖ₑ ∂μ))
        ≤ ENNReal.ofReal ‖v‖⁻¹ * ENNReal.ofReal ‖v‖ := by gcongr
      _ = 1 := by
          rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hv_pos.le),
            inv_mul_cancel₀ hv_pos.ne', ENNReal.ofReal_one]
  have hnp_pos : (0 : ℝ≥0∞) < ENNReal.ofReal ((n : ℝ) + 1) :=
    ENNReal.ofReal_pos.mpr (by positivity)
  rw [ENNReal.ofReal_inv_of_pos (by positivity)]
  refine (ENNReal.mul_le_mul_iff_left hnp_pos.ne' ENNReal.ofReal_ne_top).mp ?_
  rwa [mul_comm _ (ENNReal.ofReal ((n : ℝ) + 1)),
    ENNReal.inv_mul_cancel hnp_pos.ne' ENNReal.ofReal_ne_top]

private theorem weighted_l2_subseq_limit {d : ℕ} {Q : Opens (EuclideanSpace ℝ (Fin d))}
    (hQ : IsBoundedLipschitzDomain (Q : Set (EuclideanSpace ℝ (Fin d))))
    (hconn : IsConnected (Q : Set (EuclideanSpace ℝ (Fin d))))
    {C₂ : ℝ} (hC₂ : 0 < C₂)
    (hKorn₂ : ∀ u : TauCeti.PDE.SobolevH1Vec Q,
      C₂ * ‖u‖ ^ 2 ≤ ‖TauCeti.PDE.sobolevSymmStrainL u‖ ^ 2 +
        ‖TauCeti.PDE.sobolevH1VecValueL u‖ ^ 2)
    (f : ℕ → EuclideanSpace ℝ (Fin d) → ℝ) (v : ℕ → TauCeti.PDE.SobolevH1Vec Q)
    (hlt : ∀ n : ℕ, ENNReal.ofReal ((n : ℝ) + 1) *
      (‖TauCeti.PDE.sobolevSymmStrainL (v n)‖ₑ +
        ∫⁻ x in (Q : Set (EuclideanSpace ℝ (Fin d))),
          ENNReal.ofReal (f n x) * ‖w1pVecValue (v n) x‖ₑ) < ENNReal.ofReal ‖v n‖) :
    ∃ (w : ℕ → TauCeti.PDE.SobolevH1Vec Q) (w_lim : TauCeti.PDE.SobolevH1Vec Q) (ψ : ℕ → ℕ)
      (a : EuclideanSpace ℝ (Fin d))
      (B : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)),
      StrictMono ψ ∧
      (∀ n : ℕ, ‖TauCeti.PDE.sobolevSymmStrainL (w n)‖ₑ +
        ∫⁻ x in (Q : Set (EuclideanSpace ℝ (Fin d))),
          ENNReal.ofReal (f n x) * ‖w1pVecValue (w n) x‖ₑ ≤ ENNReal.ofReal ((n : ℝ) + 1)⁻¹) ∧
      Tendsto (fun n ↦ w (ψ n)) atTop (𝓝 w_lim) ∧
      w1pVecValue w_lim =ᵐ[volume.restrict (Q : Set (EuclideanSpace ℝ (Fin d)))]
        (fun x ↦ a + B x) ∧
      ∃ x₀ : EuclideanSpace ℝ (Fin d), a + B x₀ ≠ 0 := by
  let μ := volume.restrict (Q : Set (EuclideanSpace ℝ (Fin d)))
  have hd : 0 < d := hQ.dim_pos
  have hbdd := (isBoundedLipschitzDomain_iff.mp hQ).1
  let w : ℕ → TauCeti.PDE.SobolevH1Vec Q := fun n ↦ (‖v n‖⁻¹ : ℝ) • v n
  have hstep (n : ℕ) := weighted_l2_normalize_step (f n) (v n) n (hlt n)
  have hw_norm (n : ℕ) : ‖w n‖ = 1 := (hstep n).1
  have hw_rhs (n : ℕ) :
      ‖TauCeti.PDE.sobolevSymmStrainL (w n)‖ₑ +
        ∫⁻ x, ENNReal.ofReal (f n x) * ‖w1pVecValue (w n) x‖ₑ ∂μ ≤
          ENNReal.ofReal ((n : ℝ) + 1)⁻¹ := (hstep n).2
  have hstrain_le (n : ℕ) : ‖TauCeti.PDE.sobolevSymmStrainL (w n)‖ ≤ ((n : ℝ) + 1)⁻¹ := by
    have h : ‖TauCeti.PDE.sobolevSymmStrainL (w n)‖ₑ ≤ ENNReal.ofReal ((n : ℝ) + 1)⁻¹ :=
      le_self_add.trans (hw_rhs n)
    rw [← ofReal_norm] at h
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h
  have hT_tend : Tendsto (fun n ↦ TauCeti.PDE.sobolevSymmStrainL (w n)) atTop (𝓝 0) :=
    squeeze_zero_norm (fun n ↦ (hstrain_le n).trans_eq (one_div _).symm)
      tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨w_lim, ψ, hψ_mono, hw_tend, hw_strain⟩ :=
    ContinuousLinearMap.exists_subseq_tendsto_of_compact_estimate
      (TauCeti.PDE.sobolevSymmStrainL (Ω := Q))
      ((isCompactOperator_sobolevH1VecValueL hd hQ).smul (Real.sqrt C₂⁻¹))
      (korn2_norm_split hC₂ hKorn₂) (fun n ↦ (hw_norm n).le) hT_tend
  have hw_lim_norm : ‖w_lim‖ = 1 :=
    tendsto_nhds_unique hw_tend.norm (by simp only [hw_norm]; exact tendsto_const_nhds)
  obtain ⟨a, B, _, hw_rigid⟩ :=
    exists_rigidMotion_of_sobolevSymmStrainL_eq_zero (u := w_lim) hbdd hconn hw_strain
  refine ⟨w, w_lim, ψ, a, B, hψ_mono, hw_rhs, hw_tend, hw_rigid, ?_⟩
  by_contra! hr0
  have hval0 : TauCeti.PDE.sobolevH1VecValueL w_lim = 0 := by
    rw [← norm_eq_zero, ← sq_eq_zero_iff, ← integral_norm_w1pVecValue_sq_eq w_lim]
    have hae0 : (fun x ↦ ‖w1pVecValue w_lim x‖ ^ 2) =ᵐ[μ] fun _ ↦ (0 : ℝ) := by
      filter_upwards [hw_rigid] with x hx; rw [hx, hr0 x, norm_zero, zero_pow two_ne_zero]
    rw [integral_congr_ae hae0, integral_zero]
  have hle0 := hKorn₂ w_lim
  have hs0 : ‖TauCeti.PDE.sobolevSymmStrainL w_lim‖ = 0 := by rw [hw_strain, norm_zero]
  have hv0 : ‖TauCeti.PDE.sobolevH1VecValueL w_lim‖ = 0 := by rw [hval0, norm_zero]
  rw [hs0, hv0, hw_lim_norm] at hle0
  linarith

private theorem weighted_l2_sublevel_diff_vol {d : ℕ} {Q : Opens (EuclideanSpace ℝ (Fin d))}
    (u w_lim : TauCeti.PDE.SobolevH1Vec Q) (a : EuclideanSpace ℝ (Fin d))
    (B : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (hw_rigid : w1pVecValue w_lim =ᵐ[volume.restrict (Q : Set (EuclideanSpace ℝ (Fin d)))]
      fun x ↦ a + B x)
    {δ eps : ℝ} (hδ : 0 < δ)
    (hdiff : ‖TauCeti.PDE.sobolevH1VecValueL (u - w_lim)‖ ^ 2 < (δ / 2) ^ 2 * eps) :
    let u₀ := (aestronglyMeasurable_w1pVecValue u).mk _
    volume (((Q : Set (EuclideanSpace ℝ (Fin d))) ∩ {x | ‖u₀ x‖ ≤ δ / 2}) \
      ((Q : Set (EuclideanSpace ℝ (Fin d))) ∩ {x | ‖a + B x‖ ≤ δ})) ≤ ENNReal.ofReal eps := by
  intro u₀
  let μ := volume.restrict (Q : Set (EuclideanSpace ℝ (Fin d)))
  have hu_ae : w1pVecValue u =ᵐ[μ] u₀ := (aestronglyMeasurable_w1pVecValue u).ae_eq_mk
  have hu_meas : Measurable u₀ :=
    (aestronglyMeasurable_w1pVecValue u).stronglyMeasurable_mk.measurable
  let EN := (Q : Set (EuclideanSpace ℝ (Fin d))) ∩ {x | ‖u₀ x‖ ≤ δ / 2}
  let U0 := (Q : Set (EuclideanSpace ℝ (Fin d))) ∩ {x | ‖a + B x‖ ≤ δ}
  have hdiff_sub : EN \ U0 ⊆
      {x : EuclideanSpace ℝ (Fin d) | ENNReal.ofReal ((δ / 2) ^ 2) ≤ ‖u₀ x - (a + B x)‖ₑ ^ 2} := by
    intro x ⟨⟨hxQ, hxu⟩, hxU⟩
    have hxu' : ‖u₀ x‖ ≤ δ / 2 := hxu
    have hrx : δ < ‖a + B x‖ := lt_of_not_ge fun hle ↦ hxU ⟨hxQ, hle⟩
    have hsub : δ / 2 < ‖u₀ x - (a + B x)‖ := by
      have htri : ‖a + B x‖ ≤ ‖u₀ x‖ + ‖u₀ x - (a + B x)‖ := by
        simpa only [norm_sub_rev] using norm_le_norm_add_norm_sub' (a + B x) (u₀ x)
      linarith
    dsimp only [mem_ofPred_eq]
    rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _) 2]
    exact ENNReal.ofReal_le_ofReal (sq_le_sq' (by linarith) hsub.le)
  have hmarkov : ENNReal.ofReal ((δ / 2) ^ 2) * volume (EN \ U0) ≤
      ∫⁻ x, ‖u₀ x - (a + B x)‖ₑ ^ 2 ∂μ := by
    have hsub' : volume (EN \ U0) ≤
        μ {x | ENNReal.ofReal ((δ / 2) ^ 2) ≤ ‖u₀ x - (a + B x)‖ₑ ^ 2} := by
      rw [Measure.restrict_apply' Q.isOpen.measurableSet]
      exact measure_mono fun x hx ↦ ⟨hdiff_sub hx, hx.1.1⟩
    have hm : ENNReal.ofReal ((δ / 2) ^ 2) *
          μ {x | ENNReal.ofReal ((δ / 2) ^ 2) ≤ ‖u₀ x - (a + B x)‖ₑ ^ 2} ≤
        ∫⁻ x, ‖u₀ x - (a + B x)‖ₑ ^ 2 ∂μ :=
      mul_meas_ge_le_lintegral₀
        ((hu_meas.sub (measurable_const.add B.continuous.measurable)).eNorm.pow_const
          2).aemeasurable
        (ENNReal.ofReal ((δ / 2) ^ 2))
    calc ENNReal.ofReal ((δ / 2) ^ 2) * volume (EN \ U0)
        ≤ ENNReal.ofReal ((δ / 2) ^ 2) *
            μ {x | ENNReal.ofReal ((δ / 2) ^ 2) ≤ ‖u₀ x - (a + B x)‖ₑ ^ 2} := by gcongr
      _ ≤ ∫⁻ x, ‖u₀ x - (a + B x)‖ₑ ^ 2 ∂μ := hm
  have hw_diff_ae : w1pVecValue (u - w_lim) =ᵐ[μ] fun x ↦ u₀ x - (a + B x) := by
    have hcomp := ae_all_iff.mpr fun i ↦ W1p.value_sub_ae (u i) (w_lim i)
    filter_upwards [hcomp, hu_ae, hw_rigid] with x hx h1 h2
    ext i
    change W1p.value ((u - w_lim) i) x = u₀ x i - (a + B x) i
    have hxi : W1p.value (u i - w_lim i) x = W1p.value (u i) x - W1p.value (w_lim i) x := hx i
    change W1p.value (u i - w_lim i) x = _
    rw [hxi, ← w1pVecValue_apply, ← w1pVecValue_apply, h1, h2]
  have hint_able : Integrable (fun x ↦ ‖u₀ x - (a + B x)‖ ^ 2) μ := by
    have hcomp (i : Fin d) : Integrable (fun x ↦ (W1p.value ((u - w_lim) i) x) ^ 2) μ :=
      ((Lp.memLp (W1p.value ((u - w_lim) i))).norm.integrable_sq).congr
        (Filter.Eventually.of_forall fun _ ↦ by simp [Real.norm_eq_abs, sq_abs])
    refine (integrable_finsetSum Finset.univ fun i _ ↦ hcomp i).congr ?_
    filter_upwards [hw_diff_ae] with x hx
    rw [← hx, EuclideanSpace.norm_sq_eq]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [w1pVecValue_apply, Real.norm_eq_abs, sq_abs]
  have hint_diff : ∫⁻ x, ‖u₀ x - (a + B x)‖ₑ ^ 2 ∂μ =
      ENNReal.ofReal ‖TauCeti.PDE.sobolevH1VecValueL (u - w_lim)‖ ^ 2 := by
    have hcongr : (fun x ↦ ‖u₀ x - (a + B x)‖ₑ ^ 2) =ᵐ[μ]
        fun x ↦ ENNReal.ofReal (‖u₀ x - (a + B x)‖ ^ 2) :=
      Filter.Eventually.of_forall fun x ↦ by
        dsimp only
        rw [← ofReal_norm, ENNReal.ofReal_pow (norm_nonneg _) 2]
    have hint_eq : ∫ x in (Q : Set (EuclideanSpace ℝ (Fin d))), ‖u₀ x - (a + B x)‖ ^ 2 =
        ‖TauCeti.PDE.sobolevH1VecValueL (u - w_lim)‖ ^ 2 := by
      rw [← integral_norm_w1pVecValue_sq_eq (u - w_lim)]
      exact integral_congr_ae (by filter_upwards [hw_diff_ae] with x hx; rw [hx])
    rw [lintegral_congr_ae hcongr,
      ← ofReal_integral_eq_lintegral_ofReal hint_able
        (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _),
      hint_eq, ENNReal.ofReal_pow (norm_nonneg _) 2]
  have hc_pos : (0 : ℝ≥0∞) < ENNReal.ofReal ((δ / 2) ^ 2) :=
    ENNReal.ofReal_pos.mpr (by positivity)
  refine (ENNReal.mul_le_mul_iff_right hc_pos.ne' ENNReal.ofReal_ne_top).mp ?_
  calc ENNReal.ofReal ((δ / 2) ^ 2) * volume (EN \ U0)
      ≤ ENNReal.ofReal ‖TauCeti.PDE.sobolevH1VecValueL (u - w_lim)‖ ^ 2 := by
        rw [← hint_diff]; exact hmarkov
    _ ≤ ENNReal.ofReal ((δ / 2) ^ 2 * eps) := by
        rw [← ENNReal.ofReal_pow (norm_nonneg _) 2]; exact ENNReal.ofReal_le_ofReal hdiff.le
    _ = ENNReal.ofReal ((δ / 2) ^ 2) * ENNReal.ofReal eps := ENNReal.ofReal_mul (sq_nonneg _)

/-- **Weighted $L^2$ full-strain Korn--Poincaré inequality (extended-real form)** on a connected
bounded Lipschitz domain $Q \subset \mathbb{R}^d$ ($d > 0$): for any $M_0 > 0$, $K > 0$, and
$\alpha > 1$, there exists $C > 0$ depending only on $(Q, M_0, K, \alpha)$ such that every
nonnegative weight $f \in L^\alpha(Q)$ with $\int_Q f \ge M_0$ and $\int_Q f^\alpha \le K$ and
every vector Sobolev field $v \in W^{1,2}(Q; \mathbb{R}^d)$ obey
`‖v‖_{W^{1,2}(Q)} ≤ C * (‖ε(v)‖_{L^2(Q)} + ∫_Q f(x) |v(x)| dx)`. -/
theorem korn_poincare_weighted_l2 {d : ℕ} {Q : Opens (EuclideanSpace ℝ (Fin d))}
    (hQ : IsBoundedLipschitzDomain (Q : Set (EuclideanSpace ℝ (Fin d))))
    (hconn : IsConnected (Q : Set (EuclideanSpace ℝ (Fin d))))
    {M₀ K α : ℝ} (hM₀ : 0 < M₀) (hK : 0 < K) (hα : 1 < α) :
    ∃ C : ℝ, 0 < C ∧
      ∀ f : EuclideanSpace ℝ (Fin d) → ℝ,
        AEStronglyMeasurable f (volume.restrict (Q : Set (EuclideanSpace ℝ (Fin d)))) →
        (∀ᵐ x ∂volume.restrict (Q : Set (EuclideanSpace ℝ (Fin d))), 0 ≤ f x) →
        M₀ ≤ ∫ x in (Q : Set (EuclideanSpace ℝ (Fin d))), f x →
        IntegrableOn (fun x ↦ f x ^ α) (Q : Set (EuclideanSpace ℝ (Fin d))) volume →
        ∫ x in (Q : Set (EuclideanSpace ℝ (Fin d))), f x ^ α ≤ K →
        ∀ v : W1pVec Q 2,
          ENNReal.ofReal ‖v‖ ≤
            ENNReal.ofReal C *
              (‖TauCeti.PDE.sobolevSymmStrainL v‖ₑ +
                ∫⁻ x in (Q : Set (EuclideanSpace ℝ (Fin d))),
                  ENNReal.ofReal (f x) * ‖w1pVecValue v x‖ₑ) := by
  let μ := volume.restrict (Q : Set (EuclideanSpace ℝ (Fin d)))
  have hbdd := (isBoundedLipschitzDomain_iff.mp hQ).1
  obtain ⟨C₂, hC₂, hKorn₂⟩ := TauCeti.PDE.korn_second_inequality hQ.dim_pos hQ
  by_contra! hcon
  have hneg : ∀ n : ℕ, ∃ (f : EuclideanSpace ℝ (Fin d) → ℝ) (v : TauCeti.PDE.SobolevH1Vec Q),
      AEStronglyMeasurable f μ ∧ (∀ᵐ x ∂μ, 0 ≤ f x) ∧
      M₀ ≤ ∫ x in (Q : Set (EuclideanSpace ℝ (Fin d))), f x ∧
      IntegrableOn (fun x ↦ f x ^ α) (Q : Set (EuclideanSpace ℝ (Fin d))) volume ∧
      ∫ x in (Q : Set (EuclideanSpace ℝ (Fin d))), f x ^ α ≤ K ∧
      ENNReal.ofReal ((n : ℝ) + 1) *
        (‖TauCeti.PDE.sobolevSymmStrainL v‖ₑ +
          ∫⁻ x in (Q : Set (EuclideanSpace ℝ (Fin d))),
            ENNReal.ofReal (f x) * ‖w1pVecValue v x‖ₑ) < ENNReal.ofReal ‖v‖ := fun n ↦ by
    obtain ⟨f, hf1, hf2, hf3, hf4, hf5, v, hv⟩ := hcon ((n : ℝ) + 1) (by positivity)
    exact ⟨f, v, hf1, hf2, hf3, hf4, hf5, hv⟩
  choose f v hf_meas hf_nn hf_int_ge hf_alpha_int hf_alpha_le hlt using hneg
  obtain ⟨w, w_lim, ψ, a, B, hψ_mono, hw_rhs, hw_tend, hw_rigid, hr_ne0⟩ :=
    weighted_l2_subseq_limit hQ hconn hC₂ hKorn₂ f v hlt
  let eps : ℝ := (1 / 2) * ((M₀ / 4) / K ^ (1 / α)) ^ (α / (α - 1))
  have heps_pos : 0 < eps := by have h1 : 0 < α - 1 := sub_pos.mpr hα; positivity
  have heps_bound : K ^ (1 / α) * (2 * eps) ^ (1 - 1 / α) ≤ M₀ / 4 := by
    have h2eps : 2 * eps = ((M₀ / 4) / K ^ (1 / α)) ^ (α / (α - 1)) := by dsimp [eps]; ring
    have hexp : (α / (α - 1)) * (1 - 1 / α) = 1 := by
      have ha0 : α ≠ 0 := (zero_lt_one.trans hα).ne'
      have ha1 : α - 1 ≠ 0 := sub_ne_zero.mpr hα.ne'
      field_simp [ha0, ha1]
    rw [h2eps, ← Real.rpow_mul (by positivity), hexp, Real.rpow_one,
      mul_div_cancel₀ _ (Real.rpow_pos_of_pos hK _).ne']
  obtain ⟨k₀, hk₀⟩ := exists_rigidMotion_sublevel_lt hbdd.measure_lt_top a B hr_ne0 heps_pos
  let δ : ℝ := ((k₀ : ℝ) + 1)⁻¹
  have hδ_pos : 0 < δ := by positivity
  have hdiff_tend : Tendsto (fun n ↦ ‖TauCeti.PDE.sobolevH1VecValueL (w (ψ n) - w_lim)‖ ^ 2)
      atTop (𝓝 0) := by
    have h0 : Tendsto (fun n ↦ TauCeti.PDE.sobolevH1VecValueL (w (ψ n) - w_lim)) atTop (𝓝 0) := by
      have hcomp := (TauCeti.PDE.sobolevH1VecValueL (Ω := Q)).continuous.continuousAt.tendsto.comp
        (hw_tend.sub (tendsto_const_nhds (x := w_lim)))
      simpa only [Function.comp_def, sub_self, map_zero] using hcomp
    simpa only [norm_zero, zero_pow two_ne_zero] using h0.norm.pow 2
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.1 hdiff_tend ((δ / 2) ^ 2 * eps) (by positivity)
  have hpsi_tend : Tendsto (fun n ↦ ((ψ n : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
    have hcomp := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hψ_mono.tendsto_atTop
    simpa only [Function.comp_def, one_div] using hcomp
  obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.1 hpsi_tend ((δ / 2) * (3 * M₀ / 4)) (by positivity)
  let N : ℕ := max N₁ N₂
  have hN_diff : ‖TauCeti.PDE.sobolevH1VecValueL (w (ψ N) - w_lim)‖ ^ 2 < (δ / 2) ^ 2 * eps := by
    have h1 := hN₁ N (le_max_left N₁ N₂)
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg _)] at h1
  have hN_psi : ((ψ N : ℝ) + 1)⁻¹ < (δ / 2) * (3 * M₀ / 4) := by
    have h1 := hN₂ N (le_max_right N₁ N₂)
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h1
  let uN_meas := aestronglyMeasurable_w1pVecValue (w (ψ N))
  let uN := uN_meas.mk _
  let EN := (Q : Set (EuclideanSpace ℝ (Fin d))) ∩ {x | ‖uN x‖ ≤ δ / 2}
  let U0 := (Q : Set (EuclideanSpace ℝ (Fin d))) ∩ {x | ‖a + B x‖ ≤ δ}
  have hEN_meas : MeasurableSet EN :=
    Q.isOpen.measurableSet.inter
      (measurableSet_le uN_meas.stronglyMeasurable_mk.measurable.norm measurable_const)
  have hEN_diff_vol :=
    weighted_l2_sublevel_diff_vol (w (ψ N)) w_lim a B hw_rigid hδ_pos hN_diff
  have hEN_vol : volume EN ≤ ENNReal.ofReal (2 * eps) := by
    calc volume EN ≤ volume (U0 ∪ (EN \ U0)) := measure_mono fun x hx ↦
          (Classical.em (x ∈ U0)).imp_right fun hxU ↦ ⟨hx, hxU⟩
      _ ≤ volume U0 + volume (EN \ U0) := measure_union_le _ _
      _ ≤ ENNReal.ofReal eps + ENNReal.ofReal eps := add_le_add hk₀.le hEN_diff_vol
      _ = ENNReal.ofReal (2 * eps) := by
          rw [← ENNReal.ofReal_add heps_pos.le heps_pos.le]; ring_nf
  have hf_int : IntegrableOn (f (ψ N)) (Q : Set (EuclideanSpace ℝ (Fin d))) volume := by
    by_contra hnot; have h0 := integral_undef hnot; linarith [hf_int_ge (ψ N)]
  have hf_Q_ge : ENNReal.ofReal M₀ ≤ ∫⁻ x, ENNReal.ofReal (f (ψ N) x) ∂μ := by
    rw [← ofReal_integral_eq_lintegral_ofReal hf_int (hf_nn (ψ N))]
    exact ENNReal.ofReal_le_ofReal (hf_int_ge (ψ N))
  have hf_EN_le : ∫⁻ x in EN, ENNReal.ofReal (f (ψ N) x) ∂μ ≤ ENNReal.ofReal (M₀ / 4) := by
    rw [show μ.restrict EN = volume.restrict EN from by
      rw [Measure.restrict_restrict hEN_meas, inter_eq_self_of_subset_left inter_subset_left]]
    exact lintegral_set_le_of_lalpha_bound inter_subset_left hK hα heps_pos.le heps_bound hEN_vol
      (hf_meas (ψ N)) (hf_nn (ψ N)) (hf_alpha_int (ψ N)) (hf_alpha_le (ψ N))
  have hf_compl_ge :
      ENNReal.ofReal (3 * M₀ / 4) ≤ ∫⁻ x in ENᶜ, ENNReal.ofReal (f (ψ N) x) ∂μ := by
    have hle : ENNReal.ofReal M₀ ≤
        ∫⁻ x in EN, ENNReal.ofReal (f (ψ N) x) ∂μ +
          ∫⁻ x in ENᶜ, ENNReal.ofReal (f (ψ N) x) ∂μ :=
      hf_Q_ge.trans_eq (lintegral_add_compl _ hEN_meas).symm
    have hle' : ENNReal.ofReal M₀ ≤
        ENNReal.ofReal (M₀ / 4) + ∫⁻ x in ENᶜ, ENNReal.ofReal (f (ψ N) x) ∂μ :=
      hle.trans (by gcongr)
    have hsub : ENNReal.ofReal M₀ - ENNReal.ofReal (M₀ / 4) = ENNReal.ofReal (3 * M₀ / 4) := by
      rw [← ENNReal.ofReal_sub _ (by positivity)]; congr 1; ring
    rw [← hsub]; exact tsub_le_iff_left.mpr hle'
  have hlower : ENNReal.ofReal ((δ / 2) * (3 * M₀ / 4)) ≤
      ∫⁻ x, ENNReal.ofReal (f (ψ N) x) * ‖w1pVecValue (w (ψ N)) x‖ₑ ∂μ := by
    have hcompl_ae : ∀ᵐ x ∂μ.restrict ENᶜ,
        ENNReal.ofReal (δ / 2) * ENNReal.ofReal (f (ψ N) x) ≤
          ENNReal.ofReal (f (ψ N) x) * ‖w1pVecValue (w (ψ N)) x‖ₑ := by
      have haeQ : ∀ᵐ x ∂μ.restrict ENᶜ, x ∈ (Q : Set (EuclideanSpace ℝ (Fin d))) := by
        rw [Measure.restrict_restrict hEN_meas.compl]
        exact (ae_restrict_mem (hEN_meas.compl.inter Q.isOpen.measurableSet)).mono fun _ h ↦ h.2
      filter_upwards [haeQ, ae_restrict_mem hEN_meas.compl,
        ae_restrict_of_ae uN_meas.ae_eq_mk] with x hxQ hxC hxu
      have hgt : δ / 2 < ‖uN x‖ := lt_of_not_ge fun hle ↦ hxC ⟨hxQ, hle⟩
      have hnorm_ge : ENNReal.ofReal (δ / 2) ≤ ‖w1pVecValue (w (ψ N)) x‖ₑ := by
        rw [hxu, ← ofReal_norm]; exact ENNReal.ofReal_le_ofReal hgt.le
      rw [mul_comm (ENNReal.ofReal (δ / 2))]; gcongr
    calc ENNReal.ofReal ((δ / 2) * (3 * M₀ / 4))
        = ENNReal.ofReal (δ / 2) * ENNReal.ofReal (3 * M₀ / 4) := ENNReal.ofReal_mul (by positivity)
      _ ≤ ENNReal.ofReal (δ / 2) * ∫⁻ x in ENᶜ, ENNReal.ofReal (f (ψ N) x) ∂μ := by gcongr
      _ = ∫⁻ x in ENᶜ, ENNReal.ofReal (δ / 2) * ENNReal.ofReal (f (ψ N) x) ∂μ :=
          (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).symm
      _ ≤ ∫⁻ x in ENᶜ, ENNReal.ofReal (f (ψ N) x) * ‖w1pVecValue (w (ψ N)) x‖ₑ ∂μ :=
          lintegral_mono_ae hcompl_ae
      _ ≤ ∫⁻ x, ENNReal.ofReal (f (ψ N) x) * ‖w1pVecValue (w (ψ N)) x‖ₑ ∂μ :=
          setLIntegral_le_lintegral ENᶜ _
  have hcontr := (hlower.trans le_add_self).trans (hw_rhs (ψ N))
  rw [ENNReal.ofReal_le_ofReal_iff (by positivity)] at hcontr
  linarith

/-- **Weighted $L^2$ full-strain Korn--Poincaré inequality (real-valued integrable form)** on a
connected bounded Lipschitz domain $Q \subset \mathbb{R}^d$ ($d > 0$). -/
theorem korn_poincare_weighted_l2_real {d : ℕ} {Q : Opens (EuclideanSpace ℝ (Fin d))}
    (hQ : IsBoundedLipschitzDomain (Q : Set (EuclideanSpace ℝ (Fin d))))
    (hconn : IsConnected (Q : Set (EuclideanSpace ℝ (Fin d))))
    {M₀ K α : ℝ} (hM₀ : 0 < M₀) (hK : 0 < K) (hα : 1 < α) :
    ∃ C : ℝ, 0 < C ∧
      ∀ f : EuclideanSpace ℝ (Fin d) → ℝ,
        AEStronglyMeasurable f (volume.restrict (Q : Set (EuclideanSpace ℝ (Fin d)))) →
        (∀ᵐ x ∂volume.restrict (Q : Set (EuclideanSpace ℝ (Fin d))), 0 ≤ f x) →
        M₀ ≤ ∫ x in (Q : Set (EuclideanSpace ℝ (Fin d))), f x →
        IntegrableOn (fun x ↦ f x ^ α) (Q : Set (EuclideanSpace ℝ (Fin d))) volume →
        ∫ x in (Q : Set (EuclideanSpace ℝ (Fin d))), f x ^ α ≤ K →
        ∀ v : W1pVec Q 2,
          IntegrableOn (fun x ↦ f x * ‖w1pVecValue v x‖)
            (Q : Set (EuclideanSpace ℝ (Fin d))) volume →
          ‖v‖ ≤ C * (‖TauCeti.PDE.sobolevSymmStrainL v‖ +
            ∫ x in (Q : Set (EuclideanSpace ℝ (Fin d))), f x * ‖w1pVecValue v x‖) := by
  obtain ⟨C, hC_pos, hkp⟩ := korn_poincare_weighted_l2 hQ hconn hM₀ hK hα
  refine ⟨C, hC_pos, fun f hf_meas hf_nn hf_int_ge hf_alpha_int hf_alpha_le v hint ↦ ?_⟩
  have hle := hkp f hf_meas hf_nn hf_int_ge hf_alpha_int hf_alpha_le v
  have hnonneg : 0 ≤ᵐ[volume.restrict (Q : Set (EuclideanSpace ℝ (Fin d)))]
      fun x ↦ f x * ‖w1pVecValue v x‖ := by
    filter_upwards [hf_nn] with x hx; exact mul_nonneg hx (norm_nonneg _)
  have hint_eq : ∫⁻ x in (Q : Set (EuclideanSpace ℝ (Fin d))),
        ENNReal.ofReal (f x) * ‖w1pVecValue v x‖ₑ =
      ENNReal.ofReal (∫ x in (Q : Set (EuclideanSpace ℝ (Fin d))),
        f x * ‖w1pVecValue v x‖) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint hnonneg]
    refine lintegral_congr_ae ?_
    filter_upwards [hf_nn] with x hx
    rw [← ofReal_norm, ← ENNReal.ofReal_mul hx]
  have hint_nn : 0 ≤ ∫ x in (Q : Set (EuclideanSpace ℝ (Fin d))), f x * ‖w1pVecValue v x‖ :=
    integral_nonneg_of_ae hnonneg
  rw [hint_eq, ← ofReal_norm, ← ENNReal.ofReal_add (norm_nonneg _) hint_nn,
    ← ENNReal.ofReal_mul hC_pos.le] at hle
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hle

end WeightedL2KornPoincare

end SobolevInequalities

end
