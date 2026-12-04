/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.PDE.MongeAmpere.Sb.SchurAlgebra
public import PaperLib.Analysis.PDE.MongeAmpere.Sb.UniformEllipticW2p
public import TauCeti.Analysis.Sobolev.Wkp.Classical

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Normed.Lp.lpSpace

/-!
# Order-4 Derivative Symmetry and `Dir2Seq` Algebraic Closure

This module provides the Sobolev-sequence algebraic closure tools for recovering local `W^{4,s}`
bounds and Cauchy convergence along a sequence `(u_seq k)` via the Schur-complement identity:

1. **Basis norm bounds**: `norm_cmm2_le_sum_basis`, `norm_cmm4_le_sum_basis`.
2. **Order-4 Schwarz symmetry**: `iteratedFDeriv_four_eq_two_two`, adjacent transpositions
   (`swap01`, `swap12`, `swap23`), and `iteratedFDeriv_four_split_basis` reducing every 4th-order
   coordinate partial to either two final nonzero indices or at most one initial nonzero index.
3. **`Dir2Seq` algebraic closure**: uniform `C¹` + directional `W^{2,s}` bounds and Cauchy
   convergence along a subsequence `σ`, closed under `const`, `add`, `sub`, `neg`, `smul`, `sum`,
   `mul`, `finset_prod`, `matrixDet`, `matrixAdjugate`, `inv`, `div`, and `of_w2s_c1`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff ENNReal Matrix Topology

namespace TauCeti.PDE

/-- `p`-th standard Euclidean basis vector in `ℝ^{m+1}`. -/
abbrev eBasis (m : ℕ) (p : Fin (m + 1)) : EuclideanSpace ℝ (Fin (m + 1)) :=
  EuclideanSpace.single p (1 : ℝ)

/-- Definition lemma for `eBasis`. -/
theorem eBasis_def (m : ℕ) (p : Fin (m + 1)) :
    eBasis m p = EuclideanSpace.single p (1 : ℝ) := rfl

private lemma eBasis_norm {m : ℕ} (p : Fin (m + 1)) : ‖eBasis m p‖ = 1 := by
  simp [eBasis, PiLp.norm_single]

private lemma eq_sum_eBasis {m : ℕ} (v : EuclideanSpace ℝ (Fin (m + 1))) :
    v = ∑ p : Fin (m + 1), v p • eBasis m p := by
  ext i
  have hsum : (∑ p : Fin (m + 1), v p • eBasis m p) i =
      ∑ p : Fin (m + 1), v p * (if p = i then (1 : ℝ) else 0) := by
    simp only [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply,
      smul_eq_mul, eBasis, EuclideanSpace.single, PiLp.single_apply, eq_comm]
  rw [hsum, Finset.sum_eq_single i]
  · simp
  · intro b _ hb; simp [hb]
  · intro hi; exact absurd (Finset.mem_univ i) hi

private lemma abs_coord_le_norm {m : ℕ} (v : EuclideanSpace ℝ (Fin (m + 1))) (p : Fin (m + 1)) :
    |v p| ≤ ‖v‖ := by
  simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le v p

/-! ## Section 1: Multilinear Basis Norm Bounds -/

section BasisNorm

private lemma cmm_expand_coord {m k : ℕ}
    (A : ContinuousMultilinearMap ℝ (fun _ : Fin k ↦ EuclideanSpace ℝ (Fin (m + 1))) ℝ)
    (v : Fin k → EuclideanSpace ℝ (Fin (m + 1))) (idx : Fin k) :
    A v = ∑ p : Fin (m + 1),
      (v idx p) * A (Function.update v idx (eBasis m p)) := by
  let f : Fin (m + 1) → EuclideanSpace ℝ (Fin (m + 1)) := fun p ↦ (v idx p) • eBasis m p
  have hrep : v idx = ∑ p : Fin (m + 1), f p := eq_sum_eBasis (v idx)
  have hupd : A v = A.toMultilinearMap (Function.update v idx (∑ p : Fin (m + 1), f p)) := by
    change A v = A (Function.update v idx (∑ p : Fin (m + 1), f p))
    rw [← hrep, Function.update_eq_self]
  rw [hupd, A.toMultilinearMap.map_update_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  dsimp only [f]
  rw [A.toMultilinearMap.map_update_smul, smul_eq_mul]
  rfl

/-- Operator norm of a bilinear map on `ℝ^{m+1}` is bounded by the `ℓ¹` sum of basis entries. -/
theorem norm_cmm2_le_sum_basis {m : ℕ}
    (A : ContinuousMultilinearMap ℝ (fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin (m + 1))) ℝ) :
    ‖A‖ ≤ ∑ p : Fin (m + 1), ∑ q : Fin (m + 1), |A ![eBasis m p, eBasis m q]| := by
  refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun v ↦ ?_
  have hexp : A v = ∑ p : Fin (m + 1), ∑ q : Fin (m + 1),
      (v 0 p * v 1 q) * A ![eBasis m p, eBasis m q] := by
    rw [cmm_expand_coord A v 0]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [cmm_expand_coord A (Function.update v 0 (eBasis m p)) 1, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    have hv1 : Function.update v 0 (eBasis m p) 1 = v 1 := rfl
    have hvec : Function.update (Function.update v 0 (eBasis m p)) 1 (eBasis m q) =
        ![eBasis m p, eBasis m q] := by
      ext i; fin_cases i <;> rfl
    rw [hv1, hvec]; ring
  rw [hexp, Real.norm_eq_abs]
  calc |∑ p, ∑ q, v 0 p * v 1 q * A ![eBasis m p, eBasis m q]|
      ≤ ∑ p, |∑ q, v 0 p * v 1 q * A ![eBasis m p, eBasis m q]| :=
          Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ p, ∑ q, |v 0 p * v 1 q * A ![eBasis m p, eBasis m q]| :=
          Finset.sum_le_sum fun p _ ↦ Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ p, ∑ q, (‖v 0‖ * ‖v 1‖) * |A ![eBasis m p, eBasis m q]| := by
          refine Finset.sum_le_sum fun p _ ↦ Finset.sum_le_sum fun q _ ↦ ?_
          rw [abs_mul, abs_mul]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul (abs_coord_le_norm (v 0) p) (abs_coord_le_norm (v 1) q)
              (abs_nonneg _) (norm_nonneg _)) (abs_nonneg _)
    _ = (∑ p, ∑ q, |A ![eBasis m p, eBasis m q]|) * ∏ i : Fin 2, ‖v i‖ := by
          rw [Fin.prod_univ_two]
          simp only [← Finset.mul_sum]
          ring

/-- Operator norm of a 4-linear map on `ℝ^{m+1}` is bounded by the `ℓ¹` sum of basis entries. -/
theorem norm_cmm4_le_sum_basis {m : ℕ}
    (A : ContinuousMultilinearMap ℝ (fun _ : Fin 4 ↦ EuclideanSpace ℝ (Fin (m + 1))) ℝ) :
    ‖A‖ ≤ ∑ a : Fin (m + 1), ∑ b : Fin (m + 1), ∑ c : Fin (m + 1), ∑ d : Fin (m + 1),
      |A ![eBasis m a, eBasis m b, eBasis m c, eBasis m d]| := by
  refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun v ↦ ?_
  have hexp : A v = ∑ a, ∑ b, ∑ c, ∑ d,
      (v 0 a * v 1 b * v 2 c * v 3 d) *
        A ![eBasis m a, eBasis m b, eBasis m c, eBasis m d] := by
    rw [cmm_expand_coord A v 0]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [cmm_expand_coord A (Function.update v 0 (eBasis m a)) 1, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [cmm_expand_coord A (Function.update (Function.update v 0 (eBasis m a)) 1
      (eBasis m b)) 2, ← mul_assoc, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [cmm_expand_coord A (Function.update (Function.update (Function.update v 0 (eBasis m a)) 1
      (eBasis m b)) 2 (eBasis m c)) 3, ← mul_assoc, Finset.mul_sum]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    have hv1 : Function.update v 0 (eBasis m a) 1 = v 1 := rfl
    have hv2 : Function.update (Function.update v 0 (eBasis m a)) 1 (eBasis m b) 2 = v 2 := rfl
    have hv3 : Function.update (Function.update (Function.update v 0 (eBasis m a)) 1
        (eBasis m b)) 2 (eBasis m c) 3 = v 3 := rfl
    have hvec : Function.update (Function.update (Function.update
        (Function.update v 0 (eBasis m a)) 1 (eBasis m b)) 2 (eBasis m c)) 3 (eBasis m d) =
        ![eBasis m a, eBasis m b, eBasis m c, eBasis m d] := by
      ext i; fin_cases i <;> rfl
    rw [hv1, hv2, hv3, hvec]; ring
  rw [hexp, Real.norm_eq_abs]
  calc |∑ a, ∑ b, ∑ c, ∑ d, (v 0 a * v 1 b * v 2 c * v 3 d) *
          A ![eBasis m a, eBasis m b, eBasis m c, eBasis m d]|
      ≤ ∑ a, |∑ b, ∑ c, ∑ d, (v 0 a * v 1 b * v 2 c * v 3 d) *
          A ![eBasis m a, eBasis m b, eBasis m c, eBasis m d]| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ a, ∑ b, |∑ c, ∑ d, (v 0 a * v 1 b * v 2 c * v 3 d) *
          A ![eBasis m a, eBasis m b, eBasis m c, eBasis m d]| :=
          Finset.sum_le_sum fun a _ ↦ Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ a, ∑ b, ∑ c, |∑ d, (v 0 a * v 1 b * v 2 c * v 3 d) *
          A ![eBasis m a, eBasis m b, eBasis m c, eBasis m d]| :=
          Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun b _ ↦ Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ a, ∑ b, ∑ c, ∑ d, |(v 0 a * v 1 b * v 2 c * v 3 d) *
          A ![eBasis m a, eBasis m b, eBasis m c, eBasis m d]| :=
          Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun b _ ↦
            Finset.sum_le_sum fun c _ ↦ Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ a, ∑ b, ∑ c, ∑ d, (‖v 0‖ * ‖v 1‖ * ‖v 2‖ * ‖v 3‖) *
          |A ![eBasis m a, eBasis m b, eBasis m c, eBasis m d]| := by
          refine Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun b _ ↦
            Finset.sum_le_sum fun c _ ↦ Finset.sum_le_sum fun d _ ↦ ?_
          rw [abs_mul, abs_mul, abs_mul, abs_mul]
          refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
          exact mul_le_mul
            (mul_le_mul
              (mul_le_mul (abs_coord_le_norm (v 0) a) (abs_coord_le_norm (v 1) b)
                (abs_nonneg _) (norm_nonneg _))
              (abs_coord_le_norm (v 2) c) (abs_nonneg _) (by positivity))
            (abs_coord_le_norm (v 3) d) (abs_nonneg _) (by positivity)
    _ = (∑ a, ∑ b, ∑ c, ∑ d, |A ![eBasis m a, eBasis m b, eBasis m c, eBasis m d]|) *
          ∏ i : Fin 4, ‖v i‖ := by
          have hprod : ∏ i : Fin 4, ‖v i‖ = ‖v 0‖ * ‖v 1‖ * ‖v 2‖ * ‖v 3‖ := by
            simp [Fin.prod_univ_four, mul_assoc]
          rw [hprod]
          simp only [← Finset.mul_sum]
          ring

end BasisNorm

/-! ## Section 2: Order-4 Schwarz Symmetry and Index Splitting -/

section Order4Symmetry

/-- Order-4 iterated derivative decomposed as order-2 of a directional second derivative. -/
theorem iteratedFDeriv_four_eq_two_two {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {W : Set E} (hW : IsOpen W) {f : E → ℝ} (hf : ContDiffOn ℝ 4 f W) {z : E} (hz : z ∈ W)
    (u v w y : E) :
    iteratedFDeriv ℝ 4 f z ![u, v, w, y] =
      iteratedFDeriv ℝ 2 (fun x ↦ fderiv ℝ (fun t ↦ fderiv ℝ f t y) x w) z ![u, v] := by
  have h4 := iteratedFDeriv_succ_apply_right (𝕜 := ℝ) (n := 3) (f := f) (x := z)
    (m := ![u, v, w, y])
  have hinit4 : Fin.init ![u, v, w, y] = ![u, v, w] := by ext i; fin_cases i <;> rfl
  have hlast4 : ![u, v, w, y] (Fin.last 3) = y := rfl
  rw [hinit4, hlast4] at h4
  have hfd1 : ContDiffOn ℝ 3 (fderiv ℝ f) W := hf.fderiv_of_isOpen hW (m := 3) (by norm_num)
  let evy : (E →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ y
  have heq3 : iteratedFDeriv ℝ 3 (fun t ↦ fderiv ℝ f t y) z =
      evy.compContinuousMultilinearMap (iteratedFDeriv ℝ 3 (fderiv ℝ f) z) :=
    evy.iteratedFDeriv_comp_left (hfd1.contDiffAt (hW.mem_nhds hz)) (by norm_num)
  have h4' : iteratedFDeriv ℝ 4 f z ![u, v, w, y] =
      iteratedFDeriv ℝ 3 (fun t ↦ fderiv ℝ f t y) z ![u, v, w] := by
    rw [h4, heq3]; rfl
  have h3 := iteratedFDeriv_succ_apply_right (𝕜 := ℝ) (n := 2)
    (f := fun t ↦ fderiv ℝ f t y) (x := z) (m := ![u, v, w])
  have hinit3 : Fin.init ![u, v, w] = ![u, v] := by ext i; fin_cases i <;> rfl
  have hlast3 : ![u, v, w] (Fin.last 2) = w := rfl
  rw [hinit3, hlast3] at h3
  have hcd_y : ContDiffOn ℝ 3 (fun t ↦ fderiv ℝ f t y) W :=
    evy.contDiff.comp_contDiffOn hfd1
  have hfd2 : ContDiffOn ℝ 2 (fderiv ℝ (fun t ↦ fderiv ℝ f t y)) W :=
    hcd_y.fderiv_of_isOpen hW (m := 2) (by norm_num)
  let evw : (E →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ w
  have heq2 : iteratedFDeriv ℝ 2 (fun x ↦ fderiv ℝ (fun t ↦ fderiv ℝ f t y) x w) z =
      evw.compContinuousMultilinearMap
        (iteratedFDeriv ℝ 2 (fderiv ℝ (fun t ↦ fderiv ℝ f t y)) z) :=
    evw.iteratedFDeriv_comp_left (hfd2.contDiffAt (hW.mem_nhds hz)) (by norm_num)
  rw [h4', h3, heq2]
  rfl

/-- Order-4 iterated derivative decomposed as order-2 of `iteratedFDeriv ℝ 2 f · ![w, y]`. -/
theorem iteratedFDeriv_four_eq_two_iterated {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {W : Set E} (hW : IsOpen W) {f : E → ℝ} (hf : ContDiffOn ℝ 4 f W) {z : E} (hz : z ∈ W)
    (u v w y : E) :
    iteratedFDeriv ℝ 4 f z ![u, v, w, y] =
      iteratedFDeriv ℝ 2 (fun x ↦ iteratedFDeriv ℝ 2 f x ![w, y]) z ![u, v] := by
  rw [iteratedFDeriv_four_eq_two_two hW hf hz]
  have hfd1 : ContDiffOn ℝ 3 (fderiv ℝ f) W := hf.fderiv_of_isOpen hW (m := 3) (by norm_num)
  let evy : (E →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ y
  have heq : (fun x ↦ fderiv ℝ (fun t ↦ fderiv ℝ f t y) x w) =ᶠ[𝓝 z]
      (fun x ↦ iteratedFDeriv ℝ 2 f x ![w, y]) := by
    filter_upwards [hW.mem_nhds hz] with x hx
    have hd1x : DifferentiableAt ℝ (fderiv ℝ f) x :=
      ((hfd1.contDiffAt (hW.mem_nhds hx)).of_le
        (by norm_num : (1 : WithTop ℕ∞) ≤ 3)).differentiableAt one_ne_zero
    have hclm := (evy.hasFDerivAt.comp x hd1x.hasFDerivAt).fderiv
    exact (congrArg (fun L : E →L[ℝ] ℝ ↦ L w) hclm).trans
      (iteratedFDeriv_two_apply f x ![w, y]).symm
  exact congrArg (fun T ↦ T ![u, v]) ((Filter.EventuallyEq.iteratedFDeriv ℝ heq 2).eq_of_nhds)

private lemma iteratedFDeriv_four_swap01 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {W : Set E} (hW : IsOpen W) {f : E → ℝ} (hf : ContDiffOn ℝ 4 f W)
    {z : E} (hz : z ∈ W) (u v w y : E) :
    iteratedFDeriv ℝ 4 f z ![u, v, w, y] = iteratedFDeriv ℝ 4 f z ![v, u, w, y] := by
  rw [iteratedFDeriv_four_eq_two_iterated hW hf hz, iteratedFDeriv_four_eq_two_iterated hW hf hz]
  have hf2 : ContDiffAt ℝ 2 (iteratedFDeriv ℝ 2 f) z :=
    (hf.contDiffAt (hW.mem_nhds hz)).iteratedFDeriv_right (m := 2) (by norm_num)
  let hev : ContinuousMultilinearMap ℝ (fun _ : Fin 2 ↦ E) ℝ →L[ℝ] ℝ :=
    ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 ↦ E) ℝ ![w, y]
  have hcomp : ContDiffAt ℝ 2 (fun x ↦ iteratedFDeriv ℝ 2 f x ![w, y]) z :=
    hev.contDiff.contDiffAt.comp z hf2
  exact (hcomp.isSymmSndFDerivAt (by simp)).iteratedFDeriv_cons

private lemma iteratedFDeriv_four_swap23 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {W : Set E} (hW : IsOpen W) {f : E → ℝ} (hf : ContDiffOn ℝ 4 f W)
    {z : E} (hz : z ∈ W) (u v w y : E) :
    iteratedFDeriv ℝ 4 f z ![u, v, w, y] = iteratedFDeriv ℝ 4 f z ![u, v, y, w] := by
  rw [iteratedFDeriv_four_eq_two_iterated hW hf hz, iteratedFDeriv_four_eq_two_iterated hW hf hz]
  have heq : (fun x ↦ iteratedFDeriv ℝ 2 f x ![w, y]) =ᶠ[𝓝 z]
      (fun x ↦ iteratedFDeriv ℝ 2 f x ![y, w]) := by
    filter_upwards [hW.mem_nhds hz] with x hx
    have hsym := ((hf.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 4)).contDiffAt
      (hW.mem_nhds hx)).isSymmSndFDerivAt (by simp)
    exact hsym.iteratedFDeriv_cons
  exact congrArg (fun T ↦ T ![u, v]) ((Filter.EventuallyEq.iteratedFDeriv ℝ heq 2).eq_of_nhds)

private lemma iteratedFDeriv_four_swap12 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {W : Set E} (hW : IsOpen W) {f : E → ℝ} (hf : ContDiffOn ℝ 4 f W)
    {z : E} (hz : z ∈ W) (u v w y : E) :
    iteratedFDeriv ℝ 4 f z ![u, v, w, y] = iteratedFDeriv ℝ 4 f z ![u, w, v, y] := by
  have hfd1 : ContDiffOn ℝ 3 (fderiv ℝ f) W := hf.fderiv_of_isOpen hW (m := 3) (by norm_num)
  let evy : (E →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ y
  have hcd : ContDiffOn ℝ 3 (fun t ↦ fderiv ℝ f t y) W := evy.contDiff.comp_contDiffOn hfd1
  have heq : (fun x ↦ iteratedFDeriv ℝ 2 (fun t ↦ fderiv ℝ f t y) x ![v, w]) =ᶠ[𝓝 z]
      (fun x ↦ iteratedFDeriv ℝ 2 (fun t ↦ fderiv ℝ f t y) x ![w, v]) := by
    filter_upwards [hW.mem_nhds hz] with x hx
    have hsym := ((hcd.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 3)).contDiffAt
      (hW.mem_nhds hx)).isSymmSndFDerivAt (by simp)
    exact hsym.iteratedFDeriv_cons
  have hd2 : DifferentiableAt ℝ (iteratedFDeriv ℝ 2 (fun t ↦ fderiv ℝ f t y)) z :=
    ((hcd.contDiffAt (hW.mem_nhds hz)).iteratedFDeriv_right (m := 1)
      (by norm_num)).differentiableAt one_ne_zero
  have heq3 : iteratedFDeriv ℝ 3 (fun t ↦ fderiv ℝ f t y) z =
      evy.compContinuousMultilinearMap (iteratedFDeriv ℝ 3 (fderiv ℝ f) z) :=
    evy.iteratedFDeriv_comp_left (hfd1.contDiffAt (hW.mem_nhds hz)) (by norm_num)
  have h1 : iteratedFDeriv ℝ 4 f z ![u, v, w, y] =
      fderiv ℝ (fun x ↦ iteratedFDeriv ℝ 2 (fun t ↦ fderiv ℝ f t y) x ![v, w]) z u := by
    have h4 := iteratedFDeriv_succ_apply_right (𝕜 := ℝ) (n := 3) (f := f) (x := z)
      (m := ![u, v, w, y])
    have hinit4 : Fin.init ![u, v, w, y] = ![u, v, w] := by ext i; fin_cases i <;> rfl
    have hlast4 : ![u, v, w, y] (Fin.last 3) = y := rfl
    rw [hinit4, hlast4] at h4
    have h3 := iteratedFDeriv_succ_apply_left (𝕜 := ℝ) (n := 2)
      (f := fun t ↦ fderiv ℝ f t y) (x := z) (m := ![u, v, w])
    have htail3 : Fin.tail ![u, v, w] = ![v, w] := by ext i; fin_cases i <;> rfl
    rw [htail3] at h3
    let hev := ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 ↦ E) ℝ ![v, w]
    have h4' : iteratedFDeriv ℝ 4 f z ![u, v, w, y] =
        iteratedFDeriv ℝ 3 (fun t ↦ fderiv ℝ f t y) z ![u, v, w] := by
      rw [h4, heq3]; rfl
    have hclm := (hev.hasFDerivAt.comp z hd2.hasFDerivAt).fderiv
    rw [h4', h3]
    exact (congrArg (fun L : E →L[ℝ] ℝ ↦ L u) hclm).symm
  have h2 : iteratedFDeriv ℝ 4 f z ![u, w, v, y] =
      fderiv ℝ (fun x ↦ iteratedFDeriv ℝ 2 (fun t ↦ fderiv ℝ f t y) x ![w, v]) z u := by
    have h4 := iteratedFDeriv_succ_apply_right (𝕜 := ℝ) (n := 3) (f := f) (x := z)
      (m := ![u, w, v, y])
    have hinit4 : Fin.init ![u, w, v, y] = ![u, w, v] := by ext i; fin_cases i <;> rfl
    have hlast4 : ![u, w, v, y] (Fin.last 3) = y := rfl
    rw [hinit4, hlast4] at h4
    have h3 := iteratedFDeriv_succ_apply_left (𝕜 := ℝ) (n := 2)
      (f := fun t ↦ fderiv ℝ f t y) (x := z) (m := ![u, w, v])
    have htail3 : Fin.tail ![u, w, v] = ![w, v] := by ext i; fin_cases i <;> rfl
    rw [htail3] at h3
    let hev := ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 ↦ E) ℝ ![w, v]
    have h4' : iteratedFDeriv ℝ 4 f z ![u, w, v, y] =
        iteratedFDeriv ℝ 3 (fun t ↦ fderiv ℝ f t y) z ![u, w, v] := by
      rw [h4, heq3]; rfl
    have hclm := (hev.hasFDerivAt.comp z hd2.hasFDerivAt).fderiv
    rw [h4', h3]
    exact (congrArg (fun L : E →L[ℝ] ℝ ↦ L u) hclm).symm
  rw [h1, heq.fderiv_eq, h2]

/-- Every 4th-order coordinate partial derivative on an open `C⁴` set is equal to one whose last
two directions are both nonzero (`c' ≠ 0 ∧ d' ≠ 0`) or whose last three directions are `0`. -/
theorem iteratedFDeriv_four_split_basis {m : ℕ} {W : Set (EuclideanSpace ℝ (Fin (m + 1)))}
    (hW : IsOpen W) {f : EuclideanSpace ℝ (Fin (m + 1)) → ℝ} (hf : ContDiffOn ℝ 4 f W)
    {z : EuclideanSpace ℝ (Fin (m + 1))} (hz : z ∈ W) (a b c d : Fin (m + 1)) :
    ∃ a' b' c' d' : Fin (m + 1),
      ((c' ≠ 0 ∧ d' ≠ 0) ∨ (b' = 0 ∧ c' = 0 ∧ d' = 0)) ∧
      iteratedFDeriv ℝ 4 f z ![eBasis m a, eBasis m b, eBasis m c, eBasis m d] =
        iteratedFDeriv ℝ 4 f z ![eBasis m a', eBasis m b', eBasis m c', eBasis m d'] := by
  by_cases hc : c = 0 <;> by_cases hd : d = 0
  · subst hc; subst hd
    by_cases ha : a = 0 <;> by_cases hb : b = 0
    · exact ⟨a, 0, 0, 0, Or.inr ⟨rfl, rfl, rfl⟩, by rw [hb]⟩
    · exact ⟨b, 0, 0, 0, Or.inr ⟨rfl, rfl, rfl⟩,
        by rw [ha, iteratedFDeriv_four_swap01 hW hf hz]⟩
    · exact ⟨a, 0, 0, 0, Or.inr ⟨rfl, rfl, rfl⟩, by rw [hb]⟩
    · refine ⟨0, 0, a, b, Or.inl ⟨ha, hb⟩, ?_⟩
      rw [iteratedFDeriv_four_swap12 hW hf hz, iteratedFDeriv_four_swap23 hW hf hz,
        iteratedFDeriv_four_swap01 hW hf hz, iteratedFDeriv_four_swap12 hW hf hz]
  · subst hc
    by_cases hb : b = 0
    · subst hb
      by_cases ha : a = 0
      · subst ha
        refine ⟨d, 0, 0, 0, Or.inr ⟨rfl, rfl, rfl⟩, ?_⟩
        rw [iteratedFDeriv_four_swap23 hW hf hz, iteratedFDeriv_four_swap12 hW hf hz,
          iteratedFDeriv_four_swap01 hW hf hz]
      · refine ⟨0, 0, a, d, Or.inl ⟨ha, hd⟩, ?_⟩
        rw [iteratedFDeriv_four_swap01 hW hf hz, iteratedFDeriv_four_swap12 hW hf hz]
    · exact ⟨a, 0, b, d, Or.inl ⟨hb, hd⟩, iteratedFDeriv_four_swap12 hW hf hz _ _ _ _⟩
  · subst hd
    by_cases hb : b = 0
    · subst hb
      by_cases ha : a = 0
      · subst ha
        refine ⟨c, 0, 0, 0, Or.inr ⟨rfl, rfl, rfl⟩, ?_⟩
        rw [iteratedFDeriv_four_swap12 hW hf hz, iteratedFDeriv_four_swap01 hW hf hz]
      · refine ⟨0, 0, a, c, Or.inl ⟨ha, hc⟩, ?_⟩
        rw [iteratedFDeriv_four_swap01 hW hf hz, iteratedFDeriv_four_swap23 hW hf hz,
          iteratedFDeriv_four_swap12 hW hf hz]
    · refine ⟨a, 0, b, c, Or.inl ⟨hb, hc⟩, ?_⟩
      rw [iteratedFDeriv_four_swap23 hW hf hz, iteratedFDeriv_four_swap12 hW hf hz]
  · exact ⟨a, b, c, d, Or.inl ⟨hc, hd⟩, rfl⟩

end Order4Symmetry

end TauCeti.PDE

end
