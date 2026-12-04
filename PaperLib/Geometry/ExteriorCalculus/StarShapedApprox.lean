/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.ExteriorCalculus.StarShapedMorrey

import Mathlib.Analysis.Calculus.TaylorIntegral
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Analysis.Calculus.FDeriv.ContinuousLinearMap
import TauCeti.Analysis.Calculus.IteratedFDeriv.Basic
import TauCeti.Analysis.Calculus.IteratedFDeriv.FDerivApply
import TauCeti.Analysis.Calculus.IteratedFDeriv.Homogeneous
import TauCeti.Analysis.Calculus.ParametricIntegral.Basic
import TauCeti.Analysis.Sobolev.Poincare.Potential
import TauCeti.Analysis.Sobolev.Wkp.Classical
import TauCeti.Analysis.Sobolev.Wkp.MeyersSerrin
import TauCeti.MeasureTheory.Integral.RieszPotential
import TauCeti.MeasureTheory.Integral.SchurTest

/-!
# Dupont–Scott Polynomial Approximation on Chunky Star-Shaped Domains

Ball-averaged Taylor polynomial approximation (`exists_polyScalar_wkpSeminorm_sub_le`) in
`TauCeti.Wkp` for all $1 \le p \le \infty$ and $\dim V \ge 0$ (`C` depending only on `(θ, V, r)`).

## Main declarations

* `ExteriorCalculus.exists_polyScalar_wkpSeminorm_sub_le`: Dupont–Scott approximation on
  $\theta$-chunky star-shaped open domains in all Sobolev orders $0 \le m \le r + 1$.
-/

public section

noncomputable section

namespace ExteriorCalculus

open Filter MeasureTheory Metric Module Set TopologicalSpace TauCeti
open scoped ENNReal InnerProductSpace NNReal Topology

section DupontScott

variable {V : Type*} [MeasurableSpace V] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [BorelSpace V]

/-- Recursive first-two-slot symmetry of continuous multilinear maps. -/
private def SymmCurry : ∀ {j : ℕ}, (V [×j]→L[ℝ] ℝ) → Prop
  | 0, _ => True
  | 1, _ => True
  | _ + 2, M =>
      (∀ a b : V, (M.curryLeft a).curryLeft b = (M.curryLeft b).curryLeft a) ∧
      ∀ a : V, SymmCurry (M.curryLeft a)

omit [MeasurableSpace V] [FiniteDimensional ℝ V] [BorelSpace V] in
private theorem contDiffAt_iteratedFDeriv_fderiv_apply :
    ∀ (k : ℕ) {g : V → ℝ} {z : V}, ContDiffAt ℝ ((k + 1 : ℕ) : WithTop ℕ∞) g z → ∀ (a : V),
      iteratedFDeriv ℝ k (fun y ↦ fderiv ℝ g y a) z = fderiv ℝ (iteratedFDeriv ℝ k g) z a
  | 0, _, _, _, _ => by
    ext m
    simp [iteratedFDeriv_zero_eq_comp, LinearIsometryEquiv.comp_fderiv]
  | k + 1, g, z, hg, a => by
    have hev_cd : ∀ᶠ y in 𝓝 z, ContDiffAt ℝ ((k + 1 : ℕ) : WithTop ℕ∞) g y :=
      (hg.of_le (by exact_mod_cast Nat.le_succ (k + 1))).eventually (by simp)
    have hev_eq : iteratedFDeriv ℝ k (fun y ↦ fderiv ℝ g y a) =ᶠ[𝓝 z]
        fun y ↦ fderiv ℝ (iteratedFDeriv ℝ k g) y a :=
      hev_cd.mono fun y hy ↦ contDiffAt_iteratedFDeriv_fderiv_apply k hy a
    have hG : ContDiffAt ℝ ((2 : ℕ) : WithTop ℕ∞) (iteratedFDeriv ℝ k g) z := by
      refine hg.iteratedFDeriv_right (m := (2 : ℕ)) ?_
      exact_mod_cast (by omega : 2 + k ≤ k + 1 + 1)
    have hD : DifferentiableAt ℝ (fderiv ℝ (iteratedFDeriv ℝ k g)) z :=
      (hG.fderiv_right (m := (1 : ℕ)) (by norm_num)).differentiableAt one_ne_zero
    rw [iteratedFDeriv_succ_eq_comp_left, iteratedFDeriv_succ_eq_comp_left]
    dsimp only [Function.comp_apply]
    rw [hev_eq.fderiv_eq]
    have hcomp := LinearIsometryEquiv.comp_fderiv (𝕜 := ℝ)
      (iso := (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k + 1) ↦ V) ℝ).symm)
      (f := fderiv ℝ (iteratedFDeriv ℝ k g)) (x := z)
    rw [hcomp, ContinuousLinearMap.comp_apply]
    simp only [ContinuousLinearEquiv.coe_coe, LinearIsometryEquiv.coe_toContinuousLinearEquiv]
    congr 1
    ext w : 1
    rw [TauCeti.fderiv_clm_apply_const_apply hD]
    exact (hG.isSymmSndFDerivAt (by simp)) w a

omit [MeasurableSpace V] [FiniteDimensional ℝ V] [BorelSpace V] in
private theorem symmCurry_iteratedFDeriv :
    ∀ (j : ℕ) {f : V → ℝ} {z : V}, ContDiffAt ℝ ((j : ℕ) : WithTop ℕ∞) f z →
      SymmCurry (iteratedFDeriv ℝ j f z)
  | 0, _, _, _ => trivial
  | 1, _, _, _ => trivial
  | i + 2, f, z, hf => by
    have hG : ContDiffAt ℝ ((2 : ℕ) : WithTop ℕ∞) (iteratedFDeriv ℝ i f) z := by
      refine hf.iteratedFDeriv_right (m := (2 : ℕ)) ?_
      exact_mod_cast (by omega : 2 + i ≤ i + 2)
    have hsymm2 : IsSymmSndFDerivAt ℝ (iteratedFDeriv ℝ i f) z :=
      hG.isSymmSndFDerivAt (by simp)
    have hcurry1 : ∀ a : V,
        (iteratedFDeriv ℝ (i + 2) f z).curryLeft a =
          fderiv ℝ (iteratedFDeriv ℝ (i + 1) f) z a := by
      intro a; ext u; simp [iteratedFDeriv_succ_apply_left]
    have hcurry2 : ∀ a b : V,
        ((iteratedFDeriv ℝ (i + 2) f z).curryLeft a).curryLeft b =
          fderiv ℝ (fderiv ℝ (iteratedFDeriv ℝ i f)) z a b := by
      intro a b
      rw [hcurry1 a]
      let iso := (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (i + 1) ↦ V) ℝ).symm
      have heq_fn : iteratedFDeriv ℝ (i + 1) f = iso ∘ fderiv ℝ (iteratedFDeriv ℝ i f) :=
        iteratedFDeriv_succ_eq_comp_left
      have hcomp := LinearIsometryEquiv.comp_fderiv (𝕜 := ℝ) (iso := iso)
        (f := fderiv ℝ (iteratedFDeriv ℝ i f)) (x := z)
      rw [heq_fn, hcomp, ContinuousLinearMap.comp_apply]
      ext w
      simp [iso]
    refine ⟨fun a b ↦ by rw [hcurry2 a b, hcurry2 b a, hsymm2.eq a b], fun a ↦ ?_⟩
    rw [hcurry1 a, ← contDiffAt_iteratedFDeriv_fderiv_apply (i + 1) hf a]
    have hfa : ContDiffAt ℝ ((i + 1 : ℕ) : WithTop ℕ∞) (fun y ↦ fderiv ℝ f y a) z := by
      have hf1 : ContDiffAt ℝ ((i + 1 : ℕ) : WithTop ℕ∞) (fderiv ℝ f) z :=
        hf.fderiv_right (m := (i + 1 : ℕ)) le_rfl
      exact (ContinuousLinearMap.apply ℝ ℝ a).contDiff.contDiffAt.comp z hf1
    exact symmCurry_iteratedFDeriv (i + 1) hfa

omit [MeasurableSpace V] [BorelSpace V] in
private theorem diag_mem_homogPolyScalarAt :
    ∀ (j : ℕ) (M : V [×j]→L[ℝ] ℝ) (z : V),
      (fun x ↦ M (fun _ ↦ x - z)) ∈ homogPolyScalarAt V z j
  | 0, M, z => by
    have heq : (fun x : V ↦ M (fun _ ↦ x - z)) = fun _ ↦ M Fin.elim0 := by
      funext x; congr 1; funext i; exact Fin.elim0 i
    rw [heq]
    exact const_mem_homogPolyScalarAt_zero z (M Fin.elim0)
  | j + 1, M, z => by
    let b := stdOrthonormalBasis ℝ V
    have hexp : ∀ x : V, M (fun _ ↦ x - z) =
        ∑ i : Fin (finrank ℝ V),
          innerSL ℝ (b i) (x - z) * (M.curryLeft (b i)) (fun _ ↦ x - z) := by
      intro x
      have h1 : M (fun _ ↦ x - z) = (M.curryLeft (x - z)) (fun _ ↦ x - z) := by
        rw [ContinuousMultilinearMap.curryLeft_apply]
        congr 1; funext a; cases a using Fin.cases <;> rfl
      have h2 : M.curryLeft (x - z) =
          ∑ i : Fin (finrank ℝ V), innerSL ℝ (b i) (x - z) • M.curryLeft (b i) := by
        conv_lhs => rw [← b.sum_repr (x - z)]
        simp only [map_sum, map_smul, OrthonormalBasis.repr_apply_apply, innerSL_apply_apply]
      rw [h1, h2]
      simp only [sum_apply, smul_apply, smul_eq_mul]
    rw [funext hexp]
    have hsum_fn : (fun x : V ↦ ∑ i : Fin (finrank ℝ V),
        innerSL ℝ (b i) (x - z) * (M.curryLeft (b i)) (fun _ ↦ x - z)) =
        ∑ i : Fin (finrank ℝ V), fun x ↦
          innerSL ℝ (b i) (x - z) * (M.curryLeft (b i)) (fun _ ↦ x - z) := by
      funext x; simp
    rw [hsum_fn]
    refine sum_mem fun i _ ↦ ?_
    have hlin : (fun x : V ↦ innerSL ℝ (b i) (x - z)) ∈ homogPolyScalarAt V z 1 := by
      simpa using prod_mem_homogPolyScalarAt z (fun _ : Fin 1 ↦ innerSL ℝ (b i))
    have hih := diag_mem_homogPolyScalarAt j (M.curryLeft (b i)) z
    simpa only [Nat.add_comm 1 j] using mul_mem_homogPolyScalarAt hlin hih

omit [MeasurableSpace V] [BorelSpace V] in
private theorem fderiv_diag_of_symmCurry (z : V) :
    ∀ (j : ℕ) (M : V [×(j + 1)]→L[ℝ] ℝ), SymmCurry M → ∀ (x v : V),
      fderiv ℝ (fun y ↦ M (fun _ ↦ y - z)) x v =
        (j + 1 : ℝ) * (M.curryLeft v) (fun _ ↦ x - z)
  | 0, M, _, x, v => by
    have heq : (fun y : V ↦ M (fun _ ↦ y - z)) = fun y ↦ (M.curryLeft (y - z)) Fin.elim0 := by
      funext y; rw [ContinuousMultilinearMap.curryLeft_apply]
      congr 1; funext a; cases a using Fin.cases with
      | zero => rfl
      | succ i => exact Fin.elim0 i
    let L : V →L[ℝ] ℝ :=
      (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 0 ↦ V) ℝ Fin.elim0).comp
        (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin 1 ↦ V) ℝ M)
    have heq' : (fun y : V ↦ M (fun _ ↦ y - z)) = fun y ↦ L (y - z) := heq
    have hd : HasFDerivAt (fun y : V ↦ L (y - z)) L x :=
      L.hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const z)
    rw [heq', hd.fderiv]
    simp only [L, ContinuousLinearMap.comp_apply, ContinuousMultilinearMap.apply_apply,
      continuousMultilinearCurryLeftEquiv_apply, Nat.cast_zero, zero_add, one_mul]
    rw [ContinuousMultilinearMap.curryLeft_apply]
    congr 1; funext a; cases a using Fin.cases with
    | zero => rfl
    | succ i => exact Fin.elim0 i
  | k + 1, M, hM, x, v => by
    let b := stdOrthonormalBasis ℝ V
    have hexp : ∀ y : V, M (fun _ ↦ y - z) =
        ∑ i : Fin (finrank ℝ V),
          innerSL ℝ (b i) (y - z) * (M.curryLeft (b i)) (fun _ ↦ y - z) := by
      intro y
      have h1 : M (fun _ ↦ y - z) = (M.curryLeft (y - z)) (fun _ ↦ y - z) := by
        rw [ContinuousMultilinearMap.curryLeft_apply]
        congr 1; funext a; cases a using Fin.cases <;> rfl
      have h2 : M.curryLeft (y - z) =
          ∑ i : Fin (finrank ℝ V), innerSL ℝ (b i) (y - z) • M.curryLeft (b i) := by
        conv_lhs => rw [← b.sum_repr (y - z)]
        simp only [map_sum, map_smul, OrthonormalBasis.repr_apply_apply, innerSL_apply_apply]
      rw [h1, h2]
      simp only [sum_apply, smul_apply, smul_eq_mul]
    have hd_term : ∀ i : Fin (finrank ℝ V),
        HasFDerivAt (fun y ↦ innerSL ℝ (b i) (y - z) * (M.curryLeft (b i)) (fun _ ↦ y - z))
          (innerSL ℝ (b i) (x - z) •
              fderiv ℝ (fun y ↦ (M.curryLeft (b i)) (fun _ ↦ y - z)) x +
            ((M.curryLeft (b i)) (fun _ ↦ x - z)) • innerSL ℝ (b i)) x := by
      intro i
      have hd1 : HasFDerivAt (fun y ↦ innerSL ℝ (b i) (y - z)) (innerSL ℝ (b i)) x :=
        (innerSL ℝ (b i)).hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const z)
      have hmem := diag_mem_homogPolyScalarAt (k + 1) (M.curryLeft (b i)) z
      have hd2 : HasFDerivAt (fun y ↦ (M.curryLeft (b i)) (fun _ ↦ y - z))
          (fderiv ℝ (fun y ↦ (M.curryLeft (b i)) (fun _ ↦ y - z)) x) x :=
        (((contDiff_of_mem_homogPolyScalarAt hmem).of_le le_top).differentiable
          one_ne_zero x).hasFDerivAt
      exact hd1.mul hd2
    have hd_sum : HasFDerivAt (fun y ↦ M (fun _ ↦ y - z))
        (∑ i : Fin (finrank ℝ V),
          (innerSL ℝ (b i) (x - z) •
              fderiv ℝ (fun y ↦ (M.curryLeft (b i)) (fun _ ↦ y - z)) x +
            ((M.curryLeft (b i)) (fun _ ↦ x - z)) • innerSL ℝ (b i))) x := by
      have hfn : (fun y ↦ M (fun _ ↦ y - z)) =
          ∑ i ∈ Finset.univ, fun y ↦
            innerSL ℝ (b i) (y - z) * (M.curryLeft (b i)) (fun _ ↦ y - z) := by
        funext y; rw [hexp y]; simp
      rw [hfn]
      exact HasFDerivAt.sum fun i _ ↦ hd_term i
    rw [hd_sum.fderiv, sum_apply]
    have hsum1 : ∑ i : Fin (finrank ℝ V),
        innerSL ℝ (b i) v * (M.curryLeft (b i)) (fun _ ↦ x - z) =
        (M.curryLeft v) (fun _ ↦ x - z) := by
      have hv_eq : M.curryLeft v =
          ∑ i : Fin (finrank ℝ V), innerSL ℝ (b i) v • M.curryLeft (b i) := by
        conv_lhs => rw [← b.sum_repr v]
        simp only [map_sum, map_smul, OrthonormalBasis.repr_apply_apply, innerSL_apply_apply]
      rw [hv_eq]
      simp only [sum_apply, smul_apply, smul_eq_mul]
    have hsum2 : ∑ i : Fin (finrank ℝ V),
        innerSL ℝ (b i) (x - z) *
          fderiv ℝ (fun y ↦ (M.curryLeft (b i)) (fun _ ↦ y - z)) x v =
        (k + 1 : ℝ) * (M.curryLeft v) (fun _ ↦ x - z) := by
      have hcongr : ∀ i : Fin (finrank ℝ V),
          innerSL ℝ (b i) (x - z) *
            fderiv ℝ (fun y ↦ (M.curryLeft (b i)) (fun _ ↦ y - z)) x v =
          (k + 1 : ℝ) * (innerSL ℝ (b i) (x - z) *
            ((M.curryLeft v).curryLeft (b i)) (fun _ ↦ x - z)) := by
        intro i
        rw [fderiv_diag_of_symmCurry z k (M.curryLeft (b i)) (hM.2 (b i)) x v,
          hM.1 (b i) v]
        ring
      simp_rw [hcongr, ← Finset.mul_sum]
      congr 1
      let N : V [×(k + 1)]→L[ℝ] ℝ := M.curryLeft v
      have h1 : N (fun _ ↦ x - z) = (N.curryLeft (x - z)) (fun _ ↦ x - z) := by
        rw [ContinuousMultilinearMap.curryLeft_apply]
        exact congrArg N (funext fun a ↦ by cases a using Fin.cases <;> rfl)
      have h2 : N.curryLeft (x - z) =
          ∑ i : Fin (finrank ℝ V), innerSL ℝ (b i) (x - z) • N.curryLeft (b i) := by
        conv_lhs => rw [← b.sum_repr (x - z)]
        simp only [map_sum, map_smul, OrthonormalBasis.repr_apply_apply, innerSL_apply_apply]
      symm
      change N (fun _ ↦ x - z) = _
      rw [h1, h2]
      simp only [sum_apply, smul_apply, smul_eq_mul, N]
    have hsplit : ∑ i : Fin (finrank ℝ V),
        ((innerSL ℝ (b i) (x - z) •
            fderiv ℝ (fun y ↦ (M.curryLeft (b i)) (fun _ ↦ y - z)) x +
          ((M.curryLeft (b i)) (fun _ ↦ x - z)) • innerSL ℝ (b i)) v) =
        (∑ i : Fin (finrank ℝ V), innerSL ℝ (b i) (x - z) *
          fderiv ℝ (fun y ↦ (M.curryLeft (b i)) (fun _ ↦ y - z)) x v) +
        ∑ i : Fin (finrank ℝ V), innerSL ℝ (b i) v * (M.curryLeft (b i)) (fun _ ↦ x - z) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by simp [mul_comm]
    rw [hsplit, hsum2, hsum1]
    push_cast; ring

omit [MeasurableSpace V] [BorelSpace V] in
private theorem iteratedFDeriv_diag_at_center (z : V) :
    ∀ (j : ℕ) (M : V [×j]→L[ℝ] ℝ), SymmCurry M →
      iteratedFDeriv ℝ j (fun x ↦ M (fun _ ↦ x - z)) z = (j.factorial : ℝ) • M
  | 0, M, _ => by
    ext m
    simp only [iteratedFDeriv_zero_apply, Nat.factorial_zero, Nat.cast_one, one_smul]
    exact congrArg M (Subsingleton.elim _ _)
  | j + 1, M, hM => by
    let Q : V → ℝ := fun x ↦ M (fun _ ↦ x - z)
    have hQcd : ContDiff ℝ (⊤ : ℕ∞) Q :=
      (contDiff_of_mem_homogPolyScalarAt (diag_mem_homogPolyScalarAt (j + 1) M z)).of_le le_top
    ext m
    change iteratedFDeriv ℝ (j + 1) Q z m = _
    conv_lhs =>
      rw [← Fin.cons_self_tail m, iteratedFDeriv_succ_apply_left]
      simp only [Fin.cons_zero, Fin.tail_cons]
    rw [← hQcd.iteratedFDeriv_fderiv_apply (by simp) (m 0) z]
    have hfd : (fun y ↦ fderiv ℝ Q y (m 0)) =
        (j + 1 : ℝ) • fun y ↦ (M.curryLeft (m 0)) (fun _ ↦ y - z) := by
      funext y
      simpa only [Q, Pi.smul_apply, smul_eq_mul] using fderiv_diag_of_symmCurry z j M hM y (m 0)
    have hcd_sub : ContDiff ℝ (⊤ : ℕ∞) (fun y ↦ (M.curryLeft (m 0)) (fun _ ↦ y - z)) :=
      (contDiff_of_mem_homogPolyScalarAt
        (diag_mem_homogPolyScalarAt j (M.curryLeft (m 0)) z)).of_le le_top
    have hM' : SymmCurry (M.curryLeft (m 0)) := by
      cases j with
      | zero => trivial
      | succ i => exact hM.2 (m 0)
    rw [hfd, iteratedFDeriv_const_smul_apply (hcd_sub.contDiffAt.of_le (by exact_mod_cast le_top)),
      iteratedFDeriv_diag_at_center z j (M.curryLeft (m 0)) hM']
    simp only [smul_apply, ContinuousMultilinearMap.curryLeft_apply, Fin.cons_self_tail,
      Nat.factorial_succ, Nat.cast_mul, smul_eq_mul]
    push_cast; ring

omit [MeasurableSpace V] [FiniteDimensional ℝ V] [BorelSpace V] in
private theorem iteratedFDeriv_eq_zero_at_center_of_lt {z : V} {k j : ℕ} (hkj : k < j)
    {P : V → ℝ} (hP : P ∈ homogPolyScalarAt V z j) :
    iteratedFDeriv ℝ k P z = 0 := by
  let P₀ : V → ℝ := fun y ↦ P (z + y)
  have hhom : ∀ t : ℝ, 0 < t → ∀ y : V, P₀ (t • y) = t ^ (j : ℝ) • P₀ y := fun t _ y ↦ by
    simp only [P₀, eval_add_smul_of_mem_homogPolyScalarAt hP y t, Real.rpow_natCast, smul_eq_mul]
  have hscale := norm_iteratedFDeriv_smul_of_homogeneous (j := k) hhom two_pos (x := (0 : V))
  rw [smul_zero] at hscale
  have hpow_gt : (1 : ℝ) < (2 : ℝ) ^ ((j : ℝ) - (k : ℝ)) :=
    Real.one_lt_rpow (by norm_num) (sub_pos.mpr (Nat.cast_lt.mpr hkj))
  have hnorm0 : ‖iteratedFDeriv ℝ k P₀ 0‖ = 0 := by
    nlinarith [norm_nonneg (iteratedFDeriv ℝ k P₀ 0)]
  have htrans : iteratedFDeriv ℝ k P₀ 0 = iteratedFDeriv ℝ k P z := by
    change iteratedFDeriv ℝ k (fun y ↦ P (z + y)) 0 = _
    rw [iteratedFDeriv_comp_add_left, add_zero]
  exact htrans ▸ norm_eq_zero.mp hnorm0

omit [MeasurableSpace V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [BorelSpace V] in
private theorem iteratedFDeriv_finset_sum_smul [NormedSpace ℝ V] {ι : Type*} (s : Finset ι)
    (c : ι → ℝ) (g : ι → V → ℝ) (hg : ∀ i ∈ s, ContDiff ℝ (⊤ : ℕ∞) (g i)) (m : ℕ) (x : V) :
    iteratedFDeriv ℝ m (∑ i ∈ s, c i • g i) x =
      ∑ i ∈ s, c i • iteratedFDeriv ℝ m (g i) x := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s has ih =>
    have hga : ContDiff ℝ (⊤ : ℕ∞) (g a) := hg a (Finset.mem_cons_self a s)
    have hca : ContDiff ℝ (⊤ : ℕ∞) (c a • g a) := hga.const_smul (c a)
    have hgs : ∀ i ∈ s, ContDiff ℝ (⊤ : ℕ∞) (g i) :=
      fun i hi ↦ hg i (Finset.mem_cons_of_mem hi)
    have hsum_cd : ContDiff ℝ (⊤ : ℕ∞) (∑ i ∈ s, c i • g i) := by
      have hfn : (∑ i ∈ s, c i • g i) = fun y ↦ ∑ i ∈ s, (c i • g i) y := by funext y; simp
      rw [hfn]; exact ContDiff.sum fun i hi ↦ (hgs i hi).const_smul (c i)
    rw [Finset.sum_cons, Finset.sum_cons,
      iteratedFDeriv_add_apply (hca.contDiffAt.of_le (by exact_mod_cast le_top))
        (hsum_cd.contDiffAt.of_le (by exact_mod_cast le_top)),
      iteratedFDeriv_const_smul_apply (hga.contDiffAt.of_le (by exact_mod_cast le_top)),
      ih hgs]

/-- Degree-`r` Taylor polynomial of `f` centered at `z`. -/
private def taylorPolyAt (f : V → ℝ) (r : ℕ) (z x : V) : ℝ :=
  ∑ j ∈ Finset.range (r + 1), (j.factorial : ℝ)⁻¹ * iteratedFDeriv ℝ j f z (fun _ ↦ x - z)

omit [MeasurableSpace V] [BorelSpace V] in
private theorem taylorPolyAt_mem_polyScalar (f : V → ℝ) (r : ℕ) (z : V) :
    taylorPolyAt f r z ∈ polyScalar V r := by
  have hfn : taylorPolyAt f r z = ∑ j ∈ Finset.range (r + 1),
      (j.factorial : ℝ)⁻¹ • fun x ↦ iteratedFDeriv ℝ j f z (fun _ ↦ x - z) := by
    funext x; simp [taylorPolyAt]
  rw [hfn]
  exact sum_mem fun j hj ↦ Submodule.smul_mem _ _ <|
    homogPolyScalarAt_le_polyScalar z (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
      (diag_mem_homogPolyScalarAt j _ z)

omit [MeasurableSpace V] [BorelSpace V] in
private theorem iteratedFDeriv_sub_taylorPolyAt_self {f : V → ℝ} {r k : ℕ} {z : V}
    (hf : ContDiffAt ℝ ((r : ℕ) : WithTop ℕ∞) f z) (hkr : k ≤ r) :
    iteratedFDeriv ℝ k (f - taylorPolyAt f r z) z = 0 := by
  have hcd_T : ContDiff ℝ (⊤ : ℕ∞) (taylorPolyAt f r z) :=
    (contDiff_of_mem_polyScalar (taylorPolyAt_mem_polyScalar f r z)).of_le le_top
  rw [iteratedFDeriv_sub_apply (hf.of_le (by exact_mod_cast hkr))
    (hcd_T.contDiffAt.of_le (by exact_mod_cast le_top))]
  have hT_eq : iteratedFDeriv ℝ k (taylorPolyAt f r z) z = iteratedFDeriv ℝ k f z := by
    have hfn : taylorPolyAt f r z = ∑ j ∈ Finset.range (r + 1),
        (j.factorial : ℝ)⁻¹ • fun x ↦ iteratedFDeriv ℝ j f z (fun _ ↦ x - z) := by
      funext x; simp [taylorPolyAt]
    have hmem_cd : ∀ j ∈ Finset.range (r + 1),
        ContDiff ℝ (⊤ : ℕ∞) (fun x ↦ iteratedFDeriv ℝ j f z (fun _ ↦ x - z)) :=
      fun j _ ↦ (contDiff_of_mem_homogPolyScalarAt (diag_mem_homogPolyScalarAt j _ z)).of_le le_top
    rw [hfn, iteratedFDeriv_finset_sum_smul _ _ _ hmem_cd, Finset.sum_eq_single k]
    · rw [iteratedFDeriv_diag_at_center z k _
          (symmCurry_iteratedFDeriv k (hf.of_le (by exact_mod_cast hkr))),
        smul_smul, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)), one_smul]
    · intro j _ hjk
      have hmem := diag_mem_homogPolyScalarAt j (iteratedFDeriv ℝ j f z) z
      rcases lt_trichotomy j k with hlt | rfl | hgt
      · rw [congrFun (iteratedFDeriv_eq_zero_of_mem_homogPolyScalarAt hmem hlt) z,
          Pi.zero_apply, smul_zero]
      · exact absurd rfl hjk
      · rw [iteratedFDeriv_eq_zero_at_center_of_lt hgt hmem, smul_zero]
    · intro hk_not
      exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hkr)) hk_not
  rw [hT_eq, sub_self]

omit [MeasurableSpace V] [BorelSpace V] in
private theorem norm_iteratedFDeriv_sub_taylorPolyAt_le {U : Set V} (hUo : IsOpen U)
    {f : V → ℝ} (hf : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f U) {r m : ℕ} (hmr : m ≤ r)
    {z x : V} (hseg : segment ℝ z x ⊆ U) :
    ‖iteratedFDeriv ℝ m f x - iteratedFDeriv ℝ m (taylorPolyAt f r z) x‖ ≤
      ‖x - z‖ ^ (r + 1 - m) *
        ∫ s in Ioc (0 : ℝ) 1, ‖iteratedFDeriv ℝ (r + 1) f (x + s • (z - x))‖ := by
  let g : V → ℝ := f - taylorPolyAt f r z
  have hcd_T : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (taylorPolyAt f r z) :=
    (contDiff_of_mem_polyScalar (taylorPolyAt_mem_polyScalar f r z)).of_le le_top
  have hg_on : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g U := hf.sub hcd_T.contDiffOn
  have hzU : z ∈ U := hseg (left_mem_segment ℝ z x)
  have hxU : x ∈ U := hseg (right_mem_segment ℝ z x)
  have hseg_eq : (fun t : ℝ ↦ z + t • (x - z)) '' Icc (0 : ℝ) 1 ⊆ U := by
    rintro _ ⟨t, ⟨ht0, ht1⟩, rfl⟩
    apply hseg
    rw [segment_eq_image]
    exact ⟨t, ⟨ht0, ht1⟩, by module⟩
  have hFm_cd : ∀ t ∈ Icc (0 : ℝ) 1,
      ContDiffAt ℝ ((r - m : ℕ) + 1) (iteratedFDeriv ℝ m g) (z + t • (x - z)) := by
    intro t ht
    exact (hg_on.contDiffAt (hUo.mem_nhds (hseg_eq ⟨t, ht, rfl⟩))).iteratedFDeriv_right
      (m := ((r - m : ℕ) + 1 : WithTop ℕ∞)) (by simp)
  have htay := map_add_eq_sum_add_integral_iteratedFDeriv (x := z) (y := x - z) (n := r - m) hFm_cd
  rw [add_sub_cancel] at htay
  have hsum0 : (∑ i ∈ Finset.range (r - m + 1),
      (i.factorial : ℝ)⁻¹ • iteratedFDeriv ℝ i (iteratedFDeriv ℝ m g) z (fun _ ↦ x - z)) = 0 := by
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have him : i + m ≤ r := by
      have hi' := Finset.mem_range.mp hi
      omega
    have hnorm0 : ‖iteratedFDeriv ℝ i (iteratedFDeriv ℝ m g) z‖ = 0 := by
      rw [norm_iteratedFDeriv_iteratedFDeriv,
        iteratedFDeriv_sub_taylorPolyAt_self
          ((hf.contDiffAt (hUo.mem_nhds hzU)).of_le (by simp)) him,
        norm_zero]
    rw [norm_eq_zero.mp hnorm0, zero_apply, smul_zero]
  rw [hsum0, zero_add] at htay
  have hg_mx : iteratedFDeriv ℝ m g x =
      iteratedFDeriv ℝ m f x - iteratedFDeriv ℝ m (taylorPolyAt f r z) x :=
    iteratedFDeriv_sub_apply ((hf.contDiffAt (hUo.mem_nhds hxU)).of_le (by simp))
      (hcd_T.contDiffAt.of_le (by simp))
  rw [← hg_mx, htay, norm_smul, Real.norm_of_nonneg (by positivity)]
  have hfac_le : ((r - m).factorial : ℝ)⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (by exact_mod_cast Nat.factorial_pos (r - m))
  have hint_norm : ‖∫ t in (0 : ℝ)..1, (1 - t) ^ (r - m) •
        iteratedFDeriv ℝ (r - m + 1) (iteratedFDeriv ℝ m g) (z + t • (x - z))
          (fun _ ↦ x - z)‖ ≤
      ‖x - z‖ ^ (r + 1 - m) *
        ∫ s in Ioc (0 : ℝ) 1, ‖iteratedFDeriv ℝ (r + 1) f (x + s • (z - x))‖ := by
    rw [intervalIntegral.integral_of_le zero_le_one]
    have hcont_int : ContinuousOn (fun t : ℝ ↦
        ‖iteratedFDeriv ℝ (r + 1) f (z + t • (x - z))‖) (Icc 0 1) := by
      refine continuous_norm.comp_continuousOn ?_
      have hpath : ContinuousOn (fun t : ℝ ↦ z + t • (x - z)) (Icc 0 1) :=
        (continuous_const.add (continuous_id.smul continuous_const)).continuousOn
      have hdf : ContinuousOn (iteratedFDeriv ℝ (r + 1) f) U :=
        ContinuousOn.continuousOn_iteratedFDeriv hf hUo (by simp)
      exact hdf.comp hpath fun t ht ↦ hseg_eq ⟨t, ht, rfl⟩
    have hint_f : IntegrableOn (fun t : ℝ ↦
        ‖iteratedFDeriv ℝ (r + 1) f (z + t • (x - z))‖) (Ioc 0 1) volume :=
      hcont_int.integrableOn_Icc.mono_set Ioc_subset_Icc_self
    calc ‖∫ t in Ioc (0 : ℝ) 1, (1 - t) ^ (r - m) •
            iteratedFDeriv ℝ (r - m + 1) (iteratedFDeriv ℝ m g) (z + t • (x - z))
              (fun _ ↦ x - z)‖
        ≤ ∫ t in Ioc (0 : ℝ) 1, ‖(1 - t) ^ (r - m) •
            iteratedFDeriv ℝ (r - m + 1) (iteratedFDeriv ℝ m g) (z + t • (x - z))
              (fun _ ↦ x - z)‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ t in Ioc (0 : ℝ) 1,
            ‖iteratedFDeriv ℝ (r + 1) f (z + t • (x - z))‖ * ‖x - z‖ ^ (r + 1 - m) := by
          refine setIntegral_mono_on ?_ (hint_f.mul_const _) measurableSet_Ioc fun t ht ↦ ?_
          · have hc1 : ContinuousOn (fun t : ℝ ↦ (1 - t) ^ (r - m) •
                iteratedFDeriv ℝ (r - m + 1) (iteratedFDeriv ℝ m g) (z + t • (x - z))
                  (fun _ ↦ x - z)) (Icc 0 1) := by
              have hpath : ContinuousOn (fun t : ℝ ↦ z + t • (x - z)) (Icc 0 1) :=
                (continuous_const.add (continuous_id.smul continuous_const)).continuousOn
              have hdg : ContinuousOn
                  (iteratedFDeriv ℝ (r - m + 1) (iteratedFDeriv ℝ m g)) U := by
                intro w hw
                exact (((hg_on.contDiffAt (hUo.mem_nhds hw)).iteratedFDeriv_right
                  (m := ((⊤ : ℕ∞) : WithTop ℕ∞)) (by simp)).continuousAt_iteratedFDeriv
                  (by simp)).continuousWithinAt
              have hev_clm : Continuous fun M : V [×(r - m + 1)]→L[ℝ] (V [×m]→L[ℝ] ℝ) ↦
                  M (fun _ ↦ x - z) :=
                (ContinuousMultilinearMap.apply ℝ (fun _ : Fin (r - m + 1) ↦ V) _
                  (fun _ ↦ x - z)).continuous
              exact ((continuous_const.sub continuous_id).pow _).continuousOn.smul
                (hev_clm.comp_continuousOn (hdg.comp hpath fun s hs ↦ hseg_eq ⟨s, hs, rfl⟩))
            exact (continuous_norm.comp_continuousOn hc1).integrableOn_Icc.mono_set
              Ioc_subset_Icc_self
          · have ht0 : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
            have ht1 : 1 - t ≤ 1 := sub_le_self 1 ht.1.le
            have hpow1 : (1 - t) ^ (r - m) ≤ 1 := pow_le_one₀ ht0 ht1
            have hwU : z + t • (x - z) ∈ U := hseg_eq ⟨t, Ioc_subset_Icc_self ht, rfl⟩
            have hg_r1 : iteratedFDeriv ℝ (r + 1) g (z + t • (x - z)) =
                iteratedFDeriv ℝ (r + 1) f (z + t • (x - z)) := by
              change iteratedFDeriv ℝ (r + 1) (f - taylorPolyAt f r z) _ = _
              rw [iteratedFDeriv_sub_apply ((hf.contDiffAt (hUo.mem_nhds hwU)).of_le (by simp))
                (hcd_T.contDiffAt.of_le (by simp)),
                congrFun (iteratedFDeriv_eq_zero_of_mem_polyScalar
                  (taylorPolyAt_mem_polyScalar f r z) (Nat.lt_succ_self r)) _,
                Pi.zero_apply, sub_zero]
            rw [norm_smul, Real.norm_of_nonneg (pow_nonneg ht0 _)]
            have hop := (iteratedFDeriv ℝ (r - m + 1) (iteratedFDeriv ℝ m g)
              (z + t • (x - z))).le_opNorm (fun _ ↦ x - z)
            rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
              norm_iteratedFDeriv_iteratedFDeriv,
              show r - m + 1 + m = r + 1 by omega, hg_r1] at hop
            rw [show r + 1 - m = r - m + 1 by omega]
            calc (1 - t) ^ (r - m) *
                  ‖iteratedFDeriv ℝ (r - m + 1) (iteratedFDeriv ℝ m g)
                    (z + t • (x - z)) (fun _ ↦ x - z)‖
                ≤ 1 * (‖iteratedFDeriv ℝ (r + 1) f (z + t • (x - z))‖ *
                    ‖x - z‖ ^ (r - m + 1)) :=
                  mul_le_mul hpow1 hop (norm_nonneg _) zero_le_one
              _ = ‖iteratedFDeriv ℝ (r + 1) f (z + t • (x - z))‖ *
                    ‖x - z‖ ^ (r - m + 1) := one_mul _
      _ = ‖x - z‖ ^ (r + 1 - m) *
            ∫ t in Ioc (0 : ℝ) 1, ‖iteratedFDeriv ℝ (r + 1) f (z + t • (x - z))‖ := by
          rw [integral_mul_const, mul_comm]
      _ = ‖x - z‖ ^ (r + 1 - m) *
            ∫ s in Ioc (0 : ℝ) 1, ‖iteratedFDeriv ℝ (r + 1) f (x + s • (z - x))‖ := by
          congr 1
          rw [← intervalIntegral.integral_of_le zero_le_one,
            ← intervalIntegral.integral_of_le zero_le_one]
          have hsub := intervalIntegral.integral_comp_sub_left
            (fun s ↦ ‖iteratedFDeriv ℝ (r + 1) f (x + s • (z - x))‖) (1 : ℝ) (a := 0) (b := 1)
          rw [sub_self, sub_zero] at hsub
          rw [← hsub]
          refine intervalIntegral.integral_congr fun t _ ↦ ?_
          congr 2
          module
  calc ((r - m).factorial : ℝ)⁻¹ * ‖∫ t in (0 : ℝ)..1, (1 - t) ^ (r - m) •
          iteratedFDeriv ℝ (r - m + 1) (iteratedFDeriv ℝ m g) (z + t • (x - z))
            (fun _ ↦ x - z)‖
      ≤ 1 * (‖x - z‖ ^ (r + 1 - m) *
          ∫ s in Ioc (0 : ℝ) 1, ‖iteratedFDeriv ℝ (r + 1) f (x + s • (z - x))‖) :=
        mul_le_mul hfac_le hint_norm (norm_nonneg _) zero_le_one
    _ = _ := one_mul _

omit [MeasurableSpace V] [BorelSpace V] in
private theorem mem_polyScalar_of_iteratedFDeriv_eq_zero {r : ℕ} {q : V → ℝ}
    (hq : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) q)
    (h0 : ∀ x : V, iteratedFDeriv ℝ (r + 1) q x = 0) :
    q ∈ polyScalar V r := by
  have heq : q = taylorPolyAt q r 0 := by
    funext x
    have htay := map_add_eq_sum_add_integral_iteratedFDeriv (x := (0 : V)) (y := x) (n := r)
      fun t _ ↦ hq.contDiffAt.of_le (by simp)
    simp only [zero_add, h0, zero_apply, smul_zero,
      intervalIntegral.integral_zero, add_zero] at htay
    simpa [taylorPolyAt, smul_eq_mul] using htay
  rw [heq]
  exact taylorPolyAt_mem_polyScalar q r 0

private theorem continuous_sum_aux {X E ι : Type*} [TopologicalSpace X]
    [AddCommMonoid E] [TopologicalSpace E] [ContinuousAdd E]
    (s : Finset ι) {f : ι → X → E} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  induction s using Finset.cons_induction with
  | empty => simpa using continuous_const
  | cons a s has ih =>
    simp_rw [Finset.sum_cons]
    exact (hf a (Finset.mem_cons_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi))

private theorem exists_smooth_dupont_scott {θ : ℝ} (hθ : 0 < θ) (r : ℕ)
    (hd : 1 ≤ finrank ℝ V) :
    ∃ C : ℝ, 0 < C ∧ ∀ (p : ℝ≥0∞) [Fact (1 ≤ p)] (x₀ : V) {R h : ℝ},
      0 < h → θ * h ≤ 2 * R →
      ∀ {U : Set V}, IsOpen U → ball x₀ R ⊆ U → U ⊆ closedBall x₀ h →
      (∀ z ∈ ball x₀ R, StarConvex ℝ z U) →
      ∀ {f : V → ℝ}, ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f U →
        ∃ q ∈ polyScalar V r, ∀ m ≤ r + 1,
          eLpNorm (iteratedFDeriv ℝ m f - iteratedFDeriv ℝ m q) p (volume.restrict U) ≤
            ENNReal.ofReal (C * h ^ (r + 1 - m)) *
              eLpNorm (iteratedFDeriv ℝ (r + 1) f) p (volume.restrict U) := by
  let d : ℕ := finrank ℝ V
  have hd_pos : 0 < d := hd
  have hnt : Nontrivial V := Module.finrank_pos_iff.mp hd
  have hvol_unit_pos : 0 < volume.real (closedBall (0 : V) 1) :=
    ENNReal.toReal_pos
      ((measure_mono ball_subset_closedBall).trans_lt'
        (isOpen_ball.measure_pos volume ⟨0, mem_ball_self one_pos⟩)).ne'
      measure_closedBall_lt_top.ne
  let K_geom : ℝ :=
    (8 / θ) ^ d * (2 ^ r / ((d : ℝ) * volume.real (closedBall (0 : V) 1))) *
      ((d : ℝ) * volume.real (ball (0 : V) 1) ^ (1 - (d : ℝ)⁻¹) *
        volume.real (closedBall (0 : V) 1) ^ (d : ℝ)⁻¹) + 1
  have hK_pos : 0 < K_geom := by positivity
  refine ⟨K_geom, hK_pos, fun p _ x₀ {R h} hh hθh {U} hUo hBU hUh hstar {f} hf ↦ ?_⟩
  have hθh_pos : 0 < θ * h := mul_pos hθ hh
  let R₁ : ℝ := θ * h / 4
  have hR₁_pos : 0 < R₁ := by positivity
  have hR₁_lt_R : R₁ < R := by simp only [R₁]; linarith
  let B₁ : Set V := closedBall x₀ R₁
  have hB₁_sub_B : B₁ ⊆ ball x₀ R := closedBall_subset_ball hR₁_lt_R
  have hB₁_sub_U : B₁ ⊆ U := hB₁_sub_B.trans hBU
  let Y := ↥B₁
  have hY_cpt : CompactSpace Y := isCompact_iff_compactSpace.mp (isCompact_closedBall x₀ R₁)
  let ν₀ : Measure Y := Measure.comap Subtype.val volume
  have hB₁_meas : MeasurableSet B₁ := isClosed_closedBall.measurableSet
  have hν₀_univ : ν₀ univ = volume B₁ := by
    rw [MeasurableEmbedding.comap_apply (MeasurableEmbedding.subtype_coe hB₁_meas),
      Subtype.coe_image_univ]
  have hvolB₁_pos : 0 < volume B₁ :=
    (isOpen_ball.measure_pos volume ⟨x₀, mem_ball_self hR₁_pos⟩).trans_le
      (measure_mono ball_subset_closedBall)
  have hvolB₁_fin : volume B₁ ≠ ∞ := measure_closedBall_lt_top.ne
  let μY : Measure Y := (volume B₁)⁻¹ • ν₀
  have hμY_univ : μY univ = 1 := by
    simp only [μY, smul_apply, hν₀_univ, smul_eq_mul,
      ENNReal.inv_mul_cancel hvolB₁_pos.ne' hvolB₁_fin]
  have hμY_fin : IsFiniteMeasure μY := ⟨by rw [hμY_univ]; exact ENNReal.one_lt_top⟩
  let Φ : Y → V → ℝ := fun y x ↦ taylorPolyAt f r y.1 x
  have hΦ_jets : ∀ m : ℕ, Continuous (fun p : Y × V ↦ iteratedFDeriv ℝ m (Φ p.1) p.2) := by
    intro m
    let b := stdOrthonormalBasis ℝ V
    have heq_jet : ∀ p : Y × V,
        iteratedFDeriv ℝ m (Φ p.1) p.2 =
          ∑ j ∈ Finset.range (r + 1),
            (j.factorial : ℝ)⁻¹ • iteratedFDeriv ℝ m
              (fun w ↦ iteratedFDeriv ℝ j f p.1.1 (fun _ ↦ w)) (p.2 - p.1.1) := by
      intro p
      have hshift : Φ p.1 = fun x ↦
          (∑ j ∈ Finset.range (r + 1), (j.factorial : ℝ)⁻¹ •
            fun w : V ↦ iteratedFDeriv ℝ j f p.1.1 (fun _ ↦ w)) (x - p.1.1) := by
        funext x; simp [Φ, taylorPolyAt]
      rw [hshift, iteratedFDeriv_comp_sub]
      exact iteratedFDeriv_finset_sum_smul _ _ _
        (fun j _ ↦ by
          have hm0 := diag_mem_homogPolyScalarAt j (iteratedFDeriv ℝ j f p.1.1) 0
          simpa only [sub_zero] using (contDiff_of_mem_homogPolyScalarAt hm0).of_le le_top)
        m (p.2 - p.1.1)
    rw [funext heq_jet]
    refine continuous_sum_aux _ fun j _ ↦ ?_
    refine (continuous_const : Continuous fun _ : Y × V ↦ (j.factorial : ℝ)⁻¹).smul ?_
    have hexp_j : ∀ (M : V [×j]→L[ℝ] ℝ), (fun w : V ↦ M (fun _ ↦ w)) =
        ∑ α : Fin j → Fin d, M (b ∘ α) • fun w ↦ ∏ a : Fin j, innerSL ℝ (b (α a)) w := by
      intro M; funext w
      have hw : (fun _ : Fin j ↦ w) = fun a ↦ ∑ i : Fin d, innerSL ℝ (b i) w • b i := by
        funext a
        simpa only [OrthonormalBasis.repr_apply_apply, innerSL_apply_apply] using
          (b.sum_repr w).symm
      rw [hw, M.map_sum_finset]
      simp only [ContinuousMultilinearMap.map_smul_univ,
        Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm (M _)]
      rfl
    have hmon : ∀ β : Fin j → Fin d,
        ContDiff ℝ (⊤ : ℕ∞) (fun w ↦ ∏ a : Fin j, innerSL ℝ (b (β a)) w) := fun β ↦ by
      have hm0 := prod_mem_homogPolyScalarAt (0 : V) (fun a : Fin j ↦ innerSL ℝ (b (β a)))
      simpa only [sub_zero] using (contDiff_of_mem_homogPolyScalarAt hm0).of_le le_top
    have hlin_jet : ∀ p : Y × V,
        iteratedFDeriv ℝ m (fun w ↦ iteratedFDeriv ℝ j f p.1.1 (fun _ ↦ w)) (p.2 - p.1.1) =
        ∑ α : Fin j → Fin d, (iteratedFDeriv ℝ j f p.1.1 (b ∘ α)) •
          iteratedFDeriv ℝ m (fun w ↦ ∏ a : Fin j, innerSL ℝ (b (α a)) w) (p.2 - p.1.1) := by
      intro p
      rw [hexp_j (iteratedFDeriv ℝ j f p.1.1)]
      exact iteratedFDeriv_finset_sum_smul _ _ _ (fun α _ ↦ hmon α) m (p.2 - p.1.1)
    rw [funext hlin_jet]
    refine continuous_sum_aux _ fun α _ ↦ ?_
    have hdf : ContinuousOn (iteratedFDeriv ℝ j f) U :=
      ContinuousOn.continuousOn_iteratedFDeriv hf hUo (by simp)
    have hcY : Continuous (fun p : Y × V ↦ iteratedFDeriv ℝ j f p.1.1) :=
      (hdf.mono hB₁_sub_U).comp_continuous (continuous_subtype_val.comp continuous_fst)
        fun p ↦ p.1.2
    have hc1 : Continuous (fun p : Y × V ↦ iteratedFDeriv ℝ j f p.1.1 (b ∘ α)) :=
      (ContinuousMultilinearMap.apply ℝ (fun _ : Fin j ↦ V) ℝ (b ∘ α)).continuous.comp hcY
    have hc2 : Continuous (fun p : Y × V ↦
        iteratedFDeriv ℝ m (fun w ↦ ∏ a : Fin j, innerSL ℝ (b (α a)) w) (p.2 - p.1.1)) :=
      ((hmon α).continuous_iteratedFDeriv (by exact_mod_cast le_top)).comp
        (continuous_snd.sub (continuous_subtype_val.comp continuous_fst))
    exact hc1.smul hc2
  have hΦ_smooth : ∀ y : Y, ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (Φ y) univ := fun y ↦
    ((contDiff_of_mem_polyScalar (taylorPolyAt_mem_polyScalar f r y.1)).of_le le_top).contDiffOn
  let q : V → ℝ := fun x ↦ ∫ y : Y, Φ y x ∂μY
  have hq_smooth : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) q := by
    rw [← contDiffOn_univ]
    exact contDiffOn_integral_of_continuous_jets (μ := μY) isOpen_univ hΦ_smooth fun m ↦
      (hΦ_jets m).continuousOn
  have hq_deriv : ∀ (m : ℕ) (x : V),
      iteratedFDeriv ℝ m q x = ∫ y : Y, iteratedFDeriv ℝ m (Φ y) x ∂μY :=
    fun m x ↦ iteratedFDeriv_integral_of_continuous_jets (μ := μY) isOpen_univ hΦ_smooth
      (fun k ↦ (hΦ_jets k).continuousOn) m (mem_univ x)
  have hq_poly : q ∈ polyScalar V r := by
    refine mem_polyScalar_of_iteratedFDeriv_eq_zero hq_smooth fun x ↦ ?_
    rw [hq_deriv (r + 1) x]
    have hzero : ∀ y : Y, iteratedFDeriv ℝ (r + 1) (Φ y) x = 0 := fun y ↦
      (congrFun (iteratedFDeriv_eq_zero_of_mem_polyScalar
        (taylorPolyAt_mem_polyScalar f r y.1) (Nat.lt_succ_self r)) x).trans rfl
    simp [hzero]
  refine ⟨q, hq_poly, fun m hmr1 ↦ ?_⟩
  rcases eq_or_lt_of_le hmr1 with rfl | hmr_lt
  · have hq0 : iteratedFDeriv ℝ (r + 1) q = 0 :=
      iteratedFDeriv_eq_zero_of_mem_polyScalar hq_poly (Nat.lt_succ_self r)
    rw [hq0, sub_zero]
    have hge1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (K_geom * h ^ (r + 1 - (r + 1))) := by
      rw [Nat.sub_self, pow_zero, mul_one, ENNReal.one_le_ofReal]
      simp only [K_geom]
      linarith [show (0 : ℝ) ≤ (8 / θ) ^ d *
        (2 ^ r / ((d : ℝ) * volume.real (closedBall (0 : V) 1))) *
        ((d : ℝ) * volume.real (ball (0 : V) 1) ^ (1 - (d : ℝ)⁻¹) *
          volume.real (closedBall (0 : V) 1) ^ (d : ℝ)⁻¹) by positivity]
    calc eLpNorm (iteratedFDeriv ℝ (r + 1) f) p (volume.restrict U)
        = 1 * eLpNorm (iteratedFDeriv ℝ (r + 1) f) p (volume.restrict U) := (one_mul _).symm
      _ ≤ ENNReal.ofReal (K_geom * h ^ (r + 1 - (r + 1))) *
            eLpNorm (iteratedFDeriv ℝ (r + 1) f) p (volume.restrict U) := by gcongr
  · have hmr : m ≤ r := Nat.lt_succ_iff.mp hmr_lt
    classical
    set G : V → ℝ≥0∞ := U.indicator fun w ↦ ‖iteratedFDeriv ℝ (r + 1) f w‖ₑ with hG_def
    have hdf_cont : ContinuousOn (iteratedFDeriv ℝ (r + 1) f) U :=
      ContinuousOn.continuousOn_iteratedFDeriv hf hUo (by simp)
    have hG_meas : Measurable G := by
      rw [hG_def, ← piecewise_eq_indicator]
      exact hdf_cont.eNorm.measurable_piecewise continuousOn_const hUo.measurableSet
    let C_pt : ℝ := (8 / θ) ^ d * (2 ^ r / ((d : ℝ) * volume.real (closedBall (0 : V) 1))) *
      h ^ (r - m)
    have hC_pt_nn : 0 ≤ C_pt := by positivity
    have hpt_bound : ∀ x ∈ U,
        ‖iteratedFDeriv ℝ m f x - iteratedFDeriv ℝ m q x‖ₑ ≤
          ENNReal.ofReal C_pt *
            ∫⁻ w in U, ‖x - w‖ₑ ^ (1 - (d : ℝ)) * ‖iteratedFDeriv ℝ (r + 1) f w‖ₑ := by
      intro x hxU
      have hconst_int : iteratedFDeriv ℝ m f x - iteratedFDeriv ℝ m q x =
          ∫ y : Y, (iteratedFDeriv ℝ m f x - iteratedFDeriv ℝ m (Φ y) x) ∂μY := by
        rw [hq_deriv m x]
        have hint1 : Integrable (fun _ : Y ↦ iteratedFDeriv ℝ m f x) μY := integrable_const _
        have hint2 : Integrable (fun y : Y ↦ iteratedFDeriv ℝ m (Φ y) x) μY :=
          ((hΦ_jets m).comp (Continuous.prodMk_left x)).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)
        rw [integral_sub hint1 hint2, integral_const, measureReal_def, hμY_univ,
          ENNReal.toReal_one, one_smul]
      have hto_B₁ : ∫ y : Y, (iteratedFDeriv ℝ m f x - iteratedFDeriv ℝ m (Φ y) x) ∂μY =
          (volume.real B₁)⁻¹ •
            ∫ z in B₁, (iteratedFDeriv ℝ m f x - iteratedFDeriv ℝ m (taylorPolyAt f r z) x) := by
        simp only [μY, integral_smul_measure, ENNReal.toReal_inv, Measure.real]
        congr 1
        exact integral_subtype_comap hB₁_meas
          (fun z ↦ iteratedFDeriv ℝ m f x - iteratedFDeriv ℝ m (taylorPolyAt f r z) x)
      have hint_norm_le : ENNReal.ofReal
          ‖∫ z in B₁, (iteratedFDeriv ℝ m f x - iteratedFDeriv ℝ m (taylorPolyAt f r z) x)‖ ≤
          ∫⁻ z in B₁,
            ‖iteratedFDeriv ℝ m f x - iteratedFDeriv ℝ m (taylorPolyAt f r z) x‖ₑ := by
        rw [ofReal_norm]; exact eNorm_integral_le_lintegral_eNorm _
      have hz_le : ∀ z ∈ B₁,
          ‖iteratedFDeriv ℝ m f x - iteratedFDeriv ℝ m (taylorPolyAt f r z) x‖ₑ ≤
            ENNReal.ofReal ((2 * h) ^ (r - m)) *
              ((∫⁻ s in Ioc (0 : ℝ) 1, G (x + s • (z - x))) * ‖x - z‖ₑ) := by
        intro z hzB₁
        have hzB : z ∈ ball x₀ R := hB₁_sub_B hzB₁
        have hseg : segment ℝ z x ⊆ U := by
          rintro _ ⟨a, b, ha, hb, hab, rfl⟩; exact hstar z hzB hxU ha hb hab
        have hrem := norm_iteratedFDeriv_sub_taylorPolyAt_le hUo hf hmr hseg
        have hdist_le : ‖x - z‖ ≤ 2 * h := by
          calc ‖x - z‖ = dist x z := (dist_eq_norm x z).symm
            _ ≤ dist x x₀ + dist x₀ z := dist_triangle x x₀ z
            _ = dist x x₀ + dist z x₀ := by rw [dist_comm x₀ z]
            _ ≤ h + h := add_le_add (mem_closedBall.mp (hUh hxU))
                (mem_closedBall.mp (hUh (hB₁_sub_U hzB₁)))
            _ = 2 * h := by ring
        have hpow_split : ‖x - z‖ ^ (r + 1 - m) ≤ (2 * h) ^ (r - m) * ‖x - z‖ := by
          rw [show r + 1 - m = (r - m) + 1 by omega, pow_succ]
          exact mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ (norm_nonneg _) hdist_le _) (norm_nonneg _)
        have hint_nn : 0 ≤ ∫ s in Ioc (0 : ℝ) 1,
            ‖iteratedFDeriv ℝ (r + 1) f (x + s • (z - x))‖ :=
          integral_nonneg fun _ ↦ norm_nonneg _
        have hrem2 : ‖iteratedFDeriv ℝ m f x - iteratedFDeriv ℝ m (taylorPolyAt f r z) x‖ ≤
            (2 * h) ^ (r - m) *
              ((∫ s in Ioc (0 : ℝ) 1, ‖iteratedFDeriv ℝ (r + 1) f (x + s • (z - x))‖) *
                ‖x - z‖) :=
          (hrem.trans (mul_le_mul_of_nonneg_right hpow_split hint_nn)).trans_eq (by ring)
        rw [← ofReal_norm]
        refine (ENNReal.ofReal_le_ofReal hrem2).trans ?_
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul hint_nn, ofReal_norm]
        gcongr
        rw [← Real.norm_of_nonneg hint_nn, ofReal_norm]
        refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
        refine setLIntegral_mono' measurableSet_Ioc fun s hs ↦ ?_
        have hmem_seg : x + s • (z - x) ∈ U := by
          apply hseg; rw [segment_eq_image]
          exact ⟨1 - s, ⟨sub_nonneg.mpr hs.2, sub_le_self 1 hs.1.le⟩, by module⟩
        simp only [G, indicator_of_mem hmem_seg, eNorm_norm, le_rfl]
      have hlint_B₁ : ∫⁻ z in B₁,
            ‖iteratedFDeriv ℝ m f x - iteratedFDeriv ℝ m (taylorPolyAt f r z) x‖ₑ ≤
          ENNReal.ofReal ((2 * h) ^ (r - m)) *
            ∫⁻ z in B₁, (∫⁻ s in Ioc (0 : ℝ) 1, G (x + s • (z - x))) * ‖x - z‖ₑ := by
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        exact setLIntegral_mono' hB₁_meas hz_le
      have hB₁_sub_2h : B₁ ⊆ closedBall x (2 * h) := fun z hz ↦ by
        rw [mem_closedBall]
        calc dist z x ≤ dist z x₀ + dist x₀ x := dist_triangle z x₀ x
          _ = dist z x₀ + dist x x₀ := by rw [dist_comm x₀ x]
          _ ≤ h + h := add_le_add (mem_closedBall.mp (hUh (hB₁_sub_U hz)))
              (mem_closedBall.mp (hUh hxU))
          _ = 2 * h := by ring
      have hcone := setLIntegral_closedBall_lintegral_segment_le (μ := volume) hG_meas x (2 * h)
      have hcone_B₁ : ∫⁻ z in B₁, (∫⁻ s in Ioc (0 : ℝ) 1, G (x + s • (z - x))) * ‖x - z‖ₑ ≤
          ENNReal.ofReal ((2 * h) ^ d / (d : ℝ)) *
            ∫⁻ w in U, ‖x - w‖ₑ ^ (1 - (d : ℝ)) * ‖iteratedFDeriv ℝ (r + 1) f w‖ₑ := by
        refine (lintegral_mono_set hB₁_sub_2h).trans (hcone.trans ?_)
        dsimp only [d]; gcongr 1
        rw [← lintegral_indicator hUo.measurableSet]
        refine lintegral_mono fun w ↦ ?_
        by_cases hw : w ∈ U <;> simp [G, hw, mul_comm]
      have hvolB₁_eq : volume.real B₁ = R₁ ^ d * volume.real (closedBall (0 : V) 1) := by
        simp only [B₁, Measure.real, Measure.addHaar_closedBall' volume x₀ hR₁_pos.le,
          ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hR₁_pos.le _), d]
      have hconst_le :
          (volume.real B₁)⁻¹ * (2 * h) ^ (r - m) * ((2 * h) ^ d / (d : ℝ)) ≤ C_pt := by
        rw [hvolB₁_eq]; simp only [R₁, C_pt]
        have hrm : (2 * h) ^ (r - m) ≤ 2 ^ r * h ^ (r - m) := by
          rw [mul_pow]
          exact mul_le_mul_of_nonneg_right
            (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (Nat.sub_le r m))
            (pow_nonneg hh.le _)
        have hhd : (θ * h / 4) ^ d = (θ / 4) ^ d * h ^ d := by
          rw [show θ * h / 4 = (θ / 4) * h by ring, mul_pow]
        rw [hhd, mul_pow 2 h d]
        refine (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hrm (by positivity)) (by positivity)).trans_eq ?_
        have hhd_ne : h ^ d ≠ 0 := pow_ne_zero d hh.ne'
        have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
        have hθ_ne : θ ≠ 0 := hθ.ne'
        have hv_ne : volume.real (closedBall (0 : V) 1) ≠ 0 := hvol_unit_pos.ne'
        have h8 : (2 : ℝ) ^ d * ((θ / 4) ^ d)⁻¹ = (8 / θ) ^ d := by
          rw [← inv_pow, ← mul_pow]; congr 1; field_simp; ring
        calc ((θ / 4) ^ d * h ^ d * volume.real (closedBall (0 : V) 1))⁻¹ *
              (2 ^ r * h ^ (r - m)) * (2 ^ d * h ^ d / (d : ℝ))
            = (2 ^ d * ((θ / 4) ^ d)⁻¹) * (h ^ d * (h ^ d)⁻¹) *
                (2 ^ r / ((d : ℝ) * volume.real (closedBall (0 : V) 1))) * h ^ (r - m) := by
              field_simp
          _ = (8 / θ) ^ d * (2 ^ r / ((d : ℝ) * volume.real (closedBall (0 : V) 1))) *
                h ^ (r - m) := by rw [h8, mul_inv_cancel₀ hhd_ne, mul_one]
      have hstep0 : ‖iteratedFDeriv ℝ m f x - iteratedFDeriv ℝ m q x‖ₑ =
          ENNReal.ofReal (volume.real B₁)⁻¹ * ENNReal.ofReal
            ‖∫ z in B₁, (iteratedFDeriv ℝ m f x - iteratedFDeriv ℝ m (taylorPolyAt f r z) x)‖ := by
        rw [hconst_int, hto_B₁, ← ofReal_norm, norm_smul,
          Real.norm_of_nonneg (inv_nonneg.mpr measureReal_nonneg),
          ENNReal.ofReal_mul (inv_nonneg.mpr measureReal_nonneg)]
      calc ‖iteratedFDeriv ℝ m f x - iteratedFDeriv ℝ m q x‖ₑ
          ≤ ENNReal.ofReal (volume.real B₁)⁻¹ *
              ∫⁻ z in B₁,
                ‖iteratedFDeriv ℝ m f x - iteratedFDeriv ℝ m (taylorPolyAt f r z) x‖ₑ := by
            rw [hstep0]; exact mul_le_mul_right hint_norm_le _
        _ ≤ ENNReal.ofReal (volume.real B₁)⁻¹ *
              (ENNReal.ofReal ((2 * h) ^ (r - m)) *
                (ENNReal.ofReal ((2 * h) ^ d / (d : ℝ)) *
                  ∫⁻ w in U, ‖x - w‖ₑ ^ (1 - (d : ℝ)) *
                    ‖iteratedFDeriv ℝ (r + 1) f w‖ₑ)) :=
            mul_le_mul_right (hlint_B₁.trans (mul_le_mul_right hcone_B₁ _)) _
        _ = ENNReal.ofReal ((volume.real B₁)⁻¹ * (2 * h) ^ (r - m) * ((2 * h) ^ d / (d : ℝ))) *
              ∫⁻ w in U, ‖x - w‖ₑ ^ (1 - (d : ℝ)) *
                ‖iteratedFDeriv ℝ (r + 1) f w‖ₑ := by
            rw [← mul_assoc, ← mul_assoc,
              ← ENNReal.ofReal_mul (inv_nonneg.mpr measureReal_nonneg),
              ← ENNReal.ofReal_mul (by positivity)]
        _ ≤ ENNReal.ofReal C_pt *
              ∫⁻ w in U, ‖x - w‖ₑ ^ (1 - (d : ℝ)) *
                ‖iteratedFDeriv ℝ (r + 1) f w‖ₑ :=
            mul_le_mul_left (ENNReal.ofReal_le_ofReal hconst_le) _
    let ν : Measure V := volume.restrict U
    have hUfin : volume U ≠ ∞ := ((measure_mono hUh).trans_lt measure_closedBall_lt_top).ne
    have hν_fin : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr hUfin
    let M_riesz : ℝ := (d : ℝ) * volume.real (ball (0 : V) 1) ^ (1 - (d : ℝ)⁻¹) *
      volume.real (closedBall x₀ h) ^ (d : ℝ)⁻¹
    have hriesz : ∀ z : V, ∫⁻ w in U, ‖z - w‖ₑ ^ (1 - (d : ℝ)) ≤ ENNReal.ofReal M_riesz := by
      intro z
      refine (setLIntegral_enorm_sub_rpow_le_finrank (μ := volume) hUo.measurableSet z).trans ?_
      have hv_le : volume U ≤ volume (closedBall x₀ h) := measure_mono hUh
      have hd_inv_nn : (0 : ℝ) ≤ (d : ℝ)⁻¹ := by positivity
      have h1 : ENNReal.ofReal ((d : ℝ) * volume.real (ball (0 : V) 1) ^ (1 - (d : ℝ)⁻¹)) *
          volume U ^ (d : ℝ)⁻¹ ≤
          ENNReal.ofReal ((d : ℝ) * volume.real (ball (0 : V) 1) ^ (1 - (d : ℝ)⁻¹)) *
          volume (closedBall x₀ h) ^ (d : ℝ)⁻¹ := by gcongr
      refine h1.trans_eq ?_
      have hto_pow : volume (closedBall x₀ h) ^ (d : ℝ)⁻¹ =
          ENNReal.ofReal (volume.real (closedBall x₀ h) ^ (d : ℝ)⁻¹) := by
        rw [Measure.real, ← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hd_inv_nn,
          ENNReal.ofReal_toReal measure_closedBall_lt_top.ne]
      rw [hto_pow, ← ENNReal.ofReal_mul (by positivity)]
    let K_ker : V → V → ℝ≥0∞ := fun x w ↦ ENNReal.ofReal C_pt * ‖x - w‖ₑ ^ (1 - (d : ℝ))
    let A_ker : ℝ≥0∞ := ENNReal.ofReal (C_pt * M_riesz)
    have hK_meas : Measurable (Function.uncurry K_ker) :=
      measurable_const.mul
        (Measurable.pow_const ((continuous_fst.sub continuous_snd).eNorm.measurable) _)
    have hrow : ∀ᵐ x ∂ν, ∫⁻ w, K_ker x w ∂ν ≤ A_ker := ae_of_all _ fun x ↦ by
      simp only [K_ker, A_ker, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        ENNReal.ofReal_mul hC_pt_nn]
      exact mul_le_mul_right (hriesz x) _
    have hcol : ∀ᵐ w ∂ν, ∫⁻ x, K_ker x w ∂ν ≤ A_ker := ae_of_all _ fun w ↦ by
      simp only [K_ker, A_ker, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        ENNReal.ofReal_mul hC_pt_nn]
      have hsymm : (fun x : V ↦ ‖x - w‖ₑ ^ (1 - (d : ℝ))) =
          fun x ↦ ‖w - x‖ₑ ^ (1 - (d : ℝ)) := funext fun x ↦ by rw [eNorm_sub_rev]
      rw [hsymm]; exact mul_le_mul_right (hriesz w) _
    have hdf_r1_asm : AEStronglyMeasurable (iteratedFDeriv ℝ (r + 1) f) ν :=
      hdf_cont.aestronglyMeasurable hUo.measurableSet
    have hschur0 := eLpNorm_lintegral_mul_le (μ := ν) (ν := ν) hK_meas.aemeasurable
      hdf_r1_asm.eNorm (Fact.out : 1 ≤ p) hrow hcol
    have hp_sub_nn : 0 ≤ 1 - p.toReal⁻¹ := by
      rw [sub_nonneg, ← ENNReal.toReal_inv]
      simpa using ENNReal.toReal_mono ENNReal.one_ne_top
        (ENNReal.inv_le_one.mpr (Fact.out : (1 : ℝ≥0∞) ≤ p))
    have hA_pow : A_ker ^ (1 - p.toReal⁻¹) * A_ker ^ p.toReal⁻¹ = A_ker := by
      rw [← ENNReal.rpow_add_of_nonneg _ _ hp_sub_nn (inv_nonneg.mpr ENNReal.toReal_nonneg),
        sub_add_cancel, ENNReal.rpow_one]
    have hdiff_meas : AEStronglyMeasurable
        (iteratedFDeriv ℝ m f - iteratedFDeriv ℝ m q) ν := by
      have hm1 : AEStronglyMeasurable (iteratedFDeriv ℝ m f) ν :=
        (ContinuousOn.continuousOn_iteratedFDeriv hf hUo (by simp)).aestronglyMeasurable
          hUo.measurableSet
      have hm2 : AEStronglyMeasurable (iteratedFDeriv ℝ m q) ν :=
        (hq_smooth.continuous_iteratedFDeriv (by simp)).aestronglyMeasurable
      exact hm1.sub hm2
    have hdom : eLpNorm (iteratedFDeriv ℝ m f - iteratedFDeriv ℝ m q) p ν ≤
        eLpNorm (fun x ↦ ∫⁻ w, K_ker x w * ‖iteratedFDeriv ℝ (r + 1) f w‖ₑ ∂ν) p ν := by
      refine eLpNorm_mono_eNorm_ae hdiff_meas ?_
      filter_upwards [ae_restrict_mem hUo.measurableSet] with x hxU
      rw [eNorm_eq_self]
      have hl : ∫⁻ w, K_ker x w * ‖iteratedFDeriv ℝ (r + 1) f w‖ₑ ∂ν =
          ENNReal.ofReal C_pt *
            ∫⁻ w, ‖x - w‖ₑ ^ (1 - (d : ℝ)) * ‖iteratedFDeriv ℝ (r + 1) f w‖ₑ ∂ν := by
        simp_rw [K_ker, mul_assoc]
        exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      rw [hl]
      exact hpt_bound x hxU
    have hM_riesz_eq : M_riesz =
        ((d : ℝ) * volume.real (ball (0 : V) 1) ^ (1 - (d : ℝ)⁻¹) *
          volume.real (closedBall (0 : V) 1) ^ (d : ℝ)⁻¹) * h := by
      simp only [M_riesz]
      have hcb_r : volume.real (closedBall x₀ h) =
          h ^ d * volume.real (closedBall (0 : V) 1) := by
        simp only [Measure.real, Measure.addHaar_closedBall' volume x₀ hh.le,
          ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hh.le _), d]
      rw [hcb_r, Real.mul_rpow (pow_nonneg hh.le _) measureReal_nonneg,
        ← Real.rpow_natCast h, ← Real.rpow_mul hh.le,
        mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hd_pos.ne'), Real.rpow_one]
      ring
    have hC_prod : C_pt * M_riesz ≤ K_geom * h ^ (r + 1 - m) := by
      rw [hM_riesz_eq]; simp only [C_pt, K_geom]
      have hpow_eq : h ^ (r - m) * h = h ^ (r + 1 - m) := by
        rw [← pow_succ, show r - m + 1 = r + 1 - m by omega]
      calc (8 / θ) ^ d * (2 ^ r / ((d : ℝ) * volume.real (closedBall (0 : V) 1))) * h ^ (r - m) *
              (((d : ℝ) * volume.real (ball (0 : V) 1) ^ (1 - (d : ℝ)⁻¹) *
                volume.real (closedBall (0 : V) 1) ^ (d : ℝ)⁻¹) * h)
          = ((8 / θ) ^ d * (2 ^ r / ((d : ℝ) * volume.real (closedBall (0 : V) 1))) *
              ((d : ℝ) * volume.real (ball (0 : V) 1) ^ (1 - (d : ℝ)⁻¹) *
                volume.real (closedBall (0 : V) 1) ^ (d : ℝ)⁻¹)) * (h ^ (r - m) * h) := by ring
        _ = ((8 / θ) ^ d * (2 ^ r / ((d : ℝ) * volume.real (closedBall (0 : V) 1))) *
              ((d : ℝ) * volume.real (ball (0 : V) 1) ^ (1 - (d : ℝ)⁻¹) *
                volume.real (closedBall (0 : V) 1) ^ (d : ℝ)⁻¹)) * h ^ (r + 1 - m) := by
            rw [hpow_eq]
        _ ≤ K_geom * h ^ (r + 1 - m) :=
            mul_le_mul_of_nonneg_right (by simp only [K_geom]; linarith) (pow_nonneg hh.le _)
    calc eLpNorm (iteratedFDeriv ℝ m f - iteratedFDeriv ℝ m q) p ν
        ≤ A_ker ^ (1 - p.toReal⁻¹) * A_ker ^ p.toReal⁻¹ *
            eLpNorm (fun w ↦ ‖iteratedFDeriv ℝ (r + 1) f w‖ₑ) p ν := hdom.trans hschur0
      _ = A_ker * eLpNorm (iteratedFDeriv ℝ (r + 1) f) p ν := by
          rw [hA_pow, eLpNorm_eNorm _ hdf_r1_asm]
      _ ≤ ENNReal.ofReal (K_geom * h ^ (r + 1 - m)) *
            eLpNorm (iteratedFDeriv ℝ (r + 1) f) p ν :=
          mul_le_mul_left (ENNReal.ofReal_le_ofReal hC_prod) _

private theorem lpNorm_top_le_of_forall_nat {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] {ν : Measure α} [IsFiniteMeasure ν] {g : α → E}
    (hmem : ∀ n : ℕ, MemLp g (n + 1 : ℝ≥0∞) ν) {B : ℝ} (hB : 0 ≤ B)
    (hbound : ∀ n : ℕ,
      lpNorm g (n + 1 : ℝ≥0∞) ν ≤ (ν.real univ) ^ (((n + 1 : ℝ≥0∞)⁻¹).toReal) * B) :
    lpNorm g ∞ ν ≤ B := by
  have hg : AEStronglyMeasurable g ν := (hmem 0).aestronglyMeasurable
  have hae_eps : ∀ ε : ℝ, 0 < ε → ∀ᵐ x ∂ν, ‖g x‖ < B + ε := by
    intro ε hε
    rw [eventually_iff, ← compl_compl {x | ‖g x‖ < B + ε}, mem_ae_iff, compl_compl]
    set A : Set α := {x | ‖g x‖ < B + ε}ᶜ
    have hA_sub : ∀ x ∈ A, B + ε ≤ ‖g x‖ := fun x hx ↦ le_of_not_gt hx
    by_contra hνA_ne
    have hνA_pos : 0 < ν.real A :=
      ENNReal.toReal_pos hνA_ne (measure_lt_top ν A).ne
    have hνU_pos : 0 < ν.real univ :=
      lt_of_lt_of_le hνA_pos
        (ENNReal.toReal_mono (measure_lt_top ν univ).ne (measure_mono (subset_univ A)))
    obtain ⟨g', hg'_sm, hgg'⟩ := hg
    let A' : Set α := {x | B + ε ≤ ‖g' x‖}
    have hA'_meas : MeasurableSet A' := hg'_sm.norm.measurable measurableSet_Ici
    have hνA'_pos : 0 < ν.real A' := by
      have hae_sub : A ≤ᵐ[ν] A' := by
        filter_upwards [hgg'] with x hx hxA
        exact (hA_sub x hxA).trans_eq (congrArg norm hx)
      exact lt_of_lt_of_le hνA_pos
        (ENNReal.toReal_mono (measure_lt_top ν A').ne (measure_mono_ae hae_sub))
    have hineq : ∀ n : ℕ,
        (B + ε) * (ν.real A') ^ (1 / (n + 1 : ℝ)) ≤
          (ν.real univ) ^ (1 / (n + 1 : ℝ)) * B := by
      intro n
      let q_r : ℝ := (n + 1 : ℝ)
      have hq_pos : 0 < q_r := by positivity
      have hp_ne0 : ((n : ℝ≥0∞) + 1) ≠ 0 := by positivity
      have hp_netop : ((n : ℝ≥0∞) + 1) ≠ ∞ :=
        ENNReal.add_ne_top.mpr ⟨ENNReal.natCast_ne_top n, ENNReal.one_ne_top⟩
      have hto_q : ((n : ℝ≥0∞) + 1).toReal = q_r := by
        rw [ENNReal.toReal_add (ENNReal.natCast_ne_top n) ENNReal.one_ne_top,
          ENNReal.toReal_natCast, ENNReal.toReal_one]
      have hcheb_e : ENNReal.ofReal (B + ε) * ν A' ^ (1 / q_r) ≤
          eLpNorm g (n + 1 : ℝ≥0∞) ν := by
        rw [← eLpNorm_congr_ae hgg'.symm,
          eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_ne0 hp_netop hg'_sm.aestronglyMeasurable,
          hto_q]
        have h1 : (ENNReal.ofReal (B + ε) ^ q_r * ν A') ^ (1 / q_r) ≤
            (∫⁻ x, ‖g' x‖ₑ ^ q_r ∂ν) ^ (1 / q_r) := by
          refine ENNReal.rpow_le_rpow ?_ (by positivity)
          calc ENNReal.ofReal (B + ε) ^ q_r * ν A'
              = ∫⁻ _ in A', ENNReal.ofReal (B + ε) ^ q_r ∂ν := (setLIntegral_const _ _).symm
            _ ≤ ∫⁻ x in A', ‖g' x‖ₑ ^ q_r ∂ν := by
                refine setLIntegral_mono' hA'_meas fun x hx ↦ ?_
                refine ENNReal.rpow_le_rpow ?_ hq_pos.le
                rw [← ofReal_norm]
                exact ENNReal.ofReal_le_ofReal hx
            _ ≤ ∫⁻ x, ‖g' x‖ₑ ^ q_r ∂ν := setLIntegral_le_lintegral _ _
        rwa [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
          ← ENNReal.rpow_mul, mul_one_div_cancel hq_pos.ne', ENNReal.rpow_one] at h1
      have hto := ENNReal.toReal_mono (hmem n).eLpNorm_lt_top.ne hcheb_e
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
        ← ENNReal.toReal_rpow, ← Measure.real, ← lpNorm] at hto
      have hexp_n : (((n + 1 : ℝ≥0∞)⁻¹).toReal) = 1 / q_r := by
        rw [ENNReal.toReal_inv, hto_q, one_div]
      exact hto.trans (by simpa only [hexp_n] using hbound n)
    have htend_exp : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have htend_lhs : Tendsto
        (fun n : ℕ ↦ (B + ε) * (ν.real A') ^ (1 / ((n : ℝ) + 1))) atTop (𝓝 (B + ε)) := by
      have h1 : Tendsto (fun n : ℕ ↦ (ν.real A') ^ (1 / ((n : ℝ) + 1))) atTop (𝓝 1) := by
        simpa only [Function.comp_def, Real.rpow_zero] using
          (Real.continuousAt_const_rpow hνA'_pos.ne').tendsto.comp htend_exp
      simpa only [mul_one] using tendsto_const_nhds.mul h1
    have htend_rhs : Tendsto
        (fun n : ℕ ↦ (ν.real univ) ^ (1 / ((n : ℝ) + 1)) * B) atTop (𝓝 B) := by
      have h1 : Tendsto (fun n : ℕ ↦ (ν.real univ) ^ (1 / ((n : ℝ) + 1))) atTop (𝓝 1) := by
        simpa only [Function.comp_def, Real.rpow_zero] using
          (Real.continuousAt_const_rpow hνU_pos.ne').tendsto.comp htend_exp
      simpa only [one_mul] using h1.mul tendsto_const_nhds
    have hlim : B + ε ≤ B :=
      le_of_tendsto_of_tendsto htend_lhs htend_rhs (Eventually.of_forall hineq)
    linarith
  have hae_B : ∀ᵐ x ∂ν, ‖g x‖ ≤ B := by
    have hall : ∀ᵐ x ∂ν, ∀ k : ℕ, ‖g x‖ < B + 1 / ((k : ℝ) + 1) :=
      ae_all_iff.mpr fun k ↦ hae_eps _ (by positivity)
    filter_upwards [hall] with x hx
    have ht : Tendsto (fun k : ℕ ↦ B + 1 / ((k : ℝ) + 1)) atTop (𝓝 B) := by
      simpa only [add_zero] using
        (tendsto_const_nhds (x := B)).add tendsto_one_div_add_atTop_nhds_zero_nat
    exact ge_of_tendsto ht (Eventually.of_forall fun k ↦ (hx k).le)
  have he := eLpNorm_le_of_ae_bound (p := ∞) hg hae_B
  simp only [ENNReal.toReal_top, inv_zero, ENNReal.rpow_zero, one_mul] at he
  rw [lpNorm]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top he).trans_eq (ENNReal.toReal_ofReal hB)

private theorem exists_polyScalar_subseq_of_l1_bounded {U : Opens V}
    (hne : (U : Set V).Nonempty) (hb : Bornology.IsBounded (U : Set V)) {r : ℕ}
    (q_seq : ℕ → polyScalar V r) {M : ℝ}
    (hM : ∀ n : ℕ, wkpSeminorm 0 (ofPolyScalar hb 1 0 (q_seq n)) ≤ M) :
    ∃ (q_lim : polyScalar V r) (subseq : ℕ → ℕ), StrictMono subseq ∧
      ∀ (p : ℝ≥0∞) [Fact (1 ≤ p)] (s : ℕ),
        Tendsto (fun k ↦ ofPolyScalar hb p s (q_seq (subseq k))) atTop
          (𝓝 (ofPolyScalar hb p s q_lim)) := by
  let m := finrank ℝ (polyScalar V r)
  let B := Module.finBasis ℝ (polyScalar V r)
  rcases Nat.eq_zero_or_pos m with hm0 | hm_pos
  · have hsub : Subsingleton (polyScalar V r) := Module.finrank_zero_iff.mp hm0
    refine ⟨0, id, strictMono_id, fun p _ s ↦ ?_⟩
    have hconst : (fun k ↦ ofPolyScalar hb p s (q_seq (id k))) =
        fun _ ↦ ofPolyScalar hb p s 0 :=
      funext fun k ↦ congrArg (ofPolyScalar hb p s) (Subsingleton.elim _ _)
    rw [hconst]
    exact tendsto_const_nhds
  · let E_m := Fin m → ℝ
    have hne_m : Nonempty (Fin m) := ⟨⟨0, hm_pos⟩⟩
    have hnt : Nontrivial E_m := Function.nontrivial
    let Ψ : E_m →ₗ[ℝ] Wkp volume U 1 0 :=
      (ofPolyScalar hb 1 0).comp B.equivFun.symm.toLinearMap
    have hΨ_cont : Continuous Ψ := Ψ.continuous_of_finiteDimensional
    have hnorm_cont : Continuous (fun c : E_m ↦ ‖Ψ c‖) := continuous_norm.comp hΨ_cont
    have hsph_ne : (sphere (0 : E_m) 1).Nonempty := NormedSpace.sphere_nonempty.mpr zero_le_one
    obtain ⟨c₀, hc₀_mem, hc₀_min⟩ :=
      (isCompact_sphere (0 : E_m) 1).exists_isMinOn hsph_ne hnorm_cont.continuousOn
    have hc₀_pos : 0 < ‖Ψ c₀‖ := by
      have hc₀_norm : ‖c₀‖ = 1 := by simpa using hc₀_mem
      have hc₀_ne : c₀ ≠ 0 := fun h ↦ by simp [h] at hc₀_norm
      refine norm_pos_iff.mpr fun h0 ↦ hc₀_ne ?_
      have hae0 : (B.equivFun.symm c₀).1 =ᵐ[volume.restrict (U : Set V)] 0 := by
        have hv := value_ofPolyScalar_ae hb 1 0 (B.equivFun.symm c₀)
        have hval0 : Wkp.value 0 (ofPolyScalar hb 1 0 (B.equivFun.symm c₀)) = 0 := by
          change Wkp.value 0 (Ψ c₀) = 0
          rw [h0, Wkp.value_zero]
        exact hv.symm.trans (by rw [hval0]; exact Lp.coeFn_zero _ _ _)
      have hpoly0 : (B.equivFun.symm c₀).1 = 0 :=
        eq_zero_of_ae_eq_zero_of_mem_polyScalar (B.equivFun.symm c₀).2 U.isOpen hne hae0
      have hsub0 : B.equivFun.symm c₀ = 0 := Subtype.ext hpoly0
      exact B.equivFun.symm.injective (hsub0.trans B.equivFun.symm.map_zero.symm)
    let c_seq : ℕ → E_m := fun n ↦ B.equivFun (q_seq n)
    let R_b : ℝ := max M 0 / ‖Ψ c₀‖
    have hc_in_ball : ∀ n : ℕ, c_seq n ∈ closedBall (0 : E_m) R_b := by
      intro n
      rw [mem_closedBall_zero_iff]
      rcases eq_or_ne (c_seq n) 0 with h0 | hne0
      · rw [h0, norm_zero]; positivity
      · have hpos : 0 < ‖c_seq n‖ := norm_pos_iff.mpr hne0
        have hu_sph : (‖c_seq n‖⁻¹ • c_seq n) ∈ sphere (0 : E_m) 1 := by
          simp [norm_smul, inv_mul_cancel₀ hpos.ne']
        have hmin : ‖Ψ c₀‖ ≤ ‖Ψ (‖c_seq n‖⁻¹ • c_seq n)‖ := hc₀_min hu_sph
        have hsm : ‖Ψ (‖c_seq n‖⁻¹ • c_seq n)‖ = ‖c_seq n‖⁻¹ * ‖Ψ (c_seq n)‖ := by
          rw [map_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le)]
        have hΨ_eq : Ψ (c_seq n) = ofPolyScalar hb 1 0 (q_seq n) := by
          change ofPolyScalar hb 1 0 (B.equivFun.symm (B.equivFun (q_seq n))) = _
          rw [LinearEquiv.symm_apply_apply]
        have hΨ_le : ‖Ψ (c_seq n)‖ ≤ max M 0 := by
          rw [hΨ_eq, ← Wkp.value_zero (ofPolyScalar hb 1 0 (q_seq n)), ← wkpSeminorm_zero_order]
          exact (hM n).trans (le_max_left M 0)
        rw [le_div_iff₀ hc₀_pos]
        have h1 : ‖c_seq n‖ * ‖Ψ c₀‖ ≤ ‖Ψ (c_seq n)‖ := by
          have h2 := mul_le_mul_of_nonneg_left hmin hpos.le
          rwa [hsm, ← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul] at h2
        exact h1.trans hΨ_le
    obtain ⟨c_lim, -, subseq, hφ_mono, hφ_tend⟩ :=
      (isCompact_closedBall (0 : E_m) R_b).tendsto_subseq hc_in_ball
    refine ⟨B.equivFun.symm c_lim, subseq, hφ_mono, fun p _ s ↦ ?_⟩
    let L_ps : E_m →ₗ[ℝ] Wkp volume U p s :=
      (ofPolyScalar hb p s).comp B.equivFun.symm.toLinearMap
    have hL_cont : Continuous L_ps := L_ps.continuous_of_finiteDimensional
    have heq_seq :
        (fun k ↦ ofPolyScalar hb p s (q_seq (subseq k))) = fun k ↦ L_ps (c_seq (subseq k)) := by
      funext k
      change _ = ofPolyScalar hb p s (B.equivFun.symm (B.equivFun (q_seq (subseq k))))
      rw [LinearEquiv.symm_apply_apply]
    rw [heq_seq]
    exact (hL_cont.tendsto c_lim).comp hφ_tend

/-- **Dupont--Scott polynomial approximation in `TauCeti.Wkp`** for ALL `1 ≤ p ≤ ∞` and ALL
dimensions `d = finrank ℝ V ≥ 0`, on any chunky star-shaped open set `U`, with constant depending
ONLY on `(θ, V, r)`. -/
theorem exists_polyScalar_wkpSeminorm_sub_le {θ : ℝ} (hθ : 0 < θ) (r : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (p : ℝ≥0∞) [Fact (1 ≤ p)] (U : Opens V),
      ∀ hU : IsChunkyStarShaped θ U, ∀ u : Wkp volume U p (r + 1),
        ∃ q : polyScalar V r, ∀ m ≤ r + 1,
          wkpSeminorm m (u - ofPolyScalar hU.isBounded p (r + 1) q) ≤
            C * (diam (U : Set V)) ^ (r + 1 - m) * wkpSeminorm (r + 1) u := by
  rcases Nat.eq_zero_or_pos (finrank ℝ V) with hd0 | hd_pos
  · refine ⟨1, one_pos, fun p _ U hU u ↦ ?_⟩
    have hsub : Subsingleton V := Module.finrank_zero_iff.mp hd0
    let c : ℝ := (Wkp.value (r + 1) u : V → ℝ) 0
    let q : polyScalar V r := ⟨fun _ ↦ c, const_mem_polyScalar r c⟩
    have hae_eq : (Wkp.value (r + 1) u : V → ℝ) =ᵐ[volume.restrict (U : Set V)] q.1 :=
      ae_of_all _ fun x ↦ by simp [q, c, Subsingleton.elim x 0]
    have hu_eq_q : u = ofPolyScalar hU.isBounded p (r + 1) q := by
      apply Wkp.ext (r + 1)
      apply Lp.ext_iff.mpr
      exact hae_eq.trans (value_ofPolyScalar_ae hU.isBounded p (r + 1) q).symm
    refine ⟨q, fun m _ ↦ ?_⟩
    rw [hu_eq_q, sub_self, wkpSeminorm_zero]
    exact mul_nonneg (mul_nonneg zero_le_one (pow_nonneg diam_nonneg _)) (wkpSeminorm_nonneg _ _)
  · obtain ⟨C_DS, hC_DS, hsmooth⟩ := exists_smooth_dupont_scott (V := V) hθ r hd_pos
    have hfinite_p : ∀ (p : ℝ≥0∞) [Fact (1 ≤ p)], p ≠ ∞ →
        ∀ (U : Opens V) (hU : IsChunkyStarShaped θ U) (u : Wkp volume U p (r + 1)),
          ∃ q : polyScalar V r, ∀ m ≤ r + 1,
            wkpSeminorm m (u - ofPolyScalar hU.isBounded p (r + 1) q) ≤
              C_DS * (diam (U : Set V)) ^ (r + 1 - m) * wkpSeminorm (r + 1) u := by
      intro p _ hp_fin U hU u
      let h : ℝ := diam (U : Set V)
      have hh : 0 < h := hU.diam_pos hd_pos
      obtain ⟨x₀, hBU, hstar⟩ := hU.exists_ball_starConvex hd_pos
      have hx₀U : x₀ ∈ (U : Set V) := hBU (mem_ball_self (by positivity))
      have hUh : (U : Set V) ⊆ closedBall x₀ h := fun x hx ↦
        mem_closedBall.mpr (dist_le_diam_of_mem hU.isBounded hx hx₀U)
      obtain ⟨u_seq, f_seq, hf_cd, hfu_ae, hu_tend⟩ :=
        Wkp.exists_contDiffOn_approximation hp_fin (r + 1) u
      have hstep : ∀ n : ℕ, ∃ q : polyScalar V r, ∀ m ≤ r + 1,
          wkpSeminorm m (u_seq n - ofPolyScalar hU.isBounded p (r + 1) q) ≤
            C_DS * h ^ (r + 1 - m) * wkpSeminorm (r + 1) (u_seq n) := by
        intro n
        obtain ⟨q_fn, hq_mem, hq_est⟩ :=
          hsmooth p x₀ hh (by linarith) U.isOpen hBU hUh hstar (hf_cd n)
        let q : polyScalar V r := ⟨q_fn, hq_mem⟩
        refine ⟨q, fun m hm ↦ ?_⟩
        have hq_cd : ContDiff ℝ (⊤ : ℕ∞) q.1 := (contDiff_of_mem_polyScalar q.2).of_le le_top
        have hdiff_cd : ContDiffOn ℝ ((r + 1 : ℕ) : WithTop ℕ∞) (f_seq n - q.1) (U : Set V) :=
          ((hf_cd n).of_le (by simp)).sub (hq_cd.contDiffOn.of_le (by simp))
        have hdiff_ae : (Wkp.value (r + 1)
            (u_seq n - ofPolyScalar hU.isBounded p (r + 1) q) : V → ℝ) =ᵐ[
              volume.restrict (U : Set V)] (f_seq n - q.1) := by
          have hv : Wkp.value (r + 1) (u_seq n - ofPolyScalar hU.isBounded p (r + 1) q) =
              Wkp.value (r + 1) (u_seq n) -
                Wkp.value (r + 1) (ofPolyScalar hU.isBounded p (r + 1) q) := by
            rw [← Wkp.valueL_apply, map_sub, Wkp.valueL_apply, Wkp.valueL_apply]
          rw [hv]
          exact (Lp.coeFn_sub _ _).trans
            ((hfu_ae n).sub (value_ofPolyScalar_ae hU.isBounded p (r + 1) q))
        rw [wkpSeminorm_eq_lpNorm_of_contDiffOn hm hdiff_cd hdiff_ae,
          wkpSeminorm_eq_lpNorm_of_contDiffOn le_rfl ((hf_cd n).of_le (by simp)) (hfu_ae n)]
        have hsub_deriv : ∀ᵐ x ∂volume.restrict (U : Set V),
            iteratedFDeriv ℝ m (f_seq n - q.1) x =
              (iteratedFDeriv ℝ m (f_seq n) - iteratedFDeriv ℝ m q.1) x := by
          filter_upwards [ae_restrict_mem U.isOpen.measurableSet] with x hx
          exact iteratedFDeriv_sub_apply
            (((hf_cd n).contDiffAt (U.isOpen.mem_nhds hx)).of_le (by simp))
            (hq_cd.contDiffAt.of_le (by exact_mod_cast le_top))
        have he_eq : eLpNorm (iteratedFDeriv ℝ m (f_seq n - q.1)) p (volume.restrict (U : Set V)) =
            eLpNorm (iteratedFDeriv ℝ m (f_seq n) - iteratedFDeriv ℝ m q.1) p
              (volume.restrict (U : Set V)) := eLpNorm_congr_ae hsub_deriv
        have hr1_fin : eLpNorm (iteratedFDeriv ℝ (r + 1) (f_seq n)) p
            (volume.restrict (U : Set V)) ≠ ∞ :=
          (Wkp.memLp_iteratedFDeriv_of_contDiffOn (r + 1) (u_seq n)
            ((hf_cd n).of_le (by simp)) (hfu_ae n) (r + 1) le_rfl).eLpNorm_lt_top.ne
        have hfin_rhs : ENNReal.ofReal (C_DS * h ^ (r + 1 - m)) *
            eLpNorm (iteratedFDeriv ℝ (r + 1) (f_seq n)) p
              (volume.restrict (U : Set V)) ≠ ∞ :=
          ENNReal.mul_ne_top ENNReal.ofReal_ne_top hr1_fin
        have hto := ENNReal.toReal_mono hfin_rhs (he_eq.trans_le (hq_est m hm))
        rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), ← lpNorm, ← lpNorm] at hto
        exact hto
      choose q_seq hq_seq using hstep
      obtain ⟨M_u, hMu⟩ :=
        (isBounded_range_of_tendsto (u := fun n ↦ ‖u_seq n‖)
          ((continuous_norm.tendsto u).comp hu_tend)).subset_closedBall 0
      have hMu_le : ∀ n : ℕ, ‖u_seq n‖ ≤ max M_u 0 := fun n ↦ by
        have h1 := mem_closedBall_zero_iff.mp (hMu (mem_range_self n))
        exact (le_abs_self _).trans
          ((Real.norm_eq_abs _).symm.trans_le (h1.trans (le_max_left _ _)))
      have hq_lp_le : ∀ n : ℕ,
          wkpSeminorm 0 (ofPolyScalar hU.isBounded p (r + 1) (q_seq n)) ≤
            (1 + C_DS * h ^ (r + 1)) * max M_u 0 := by
        intro n
        have htri : wkpSeminorm 0 (ofPolyScalar hU.isBounded p (r + 1) (q_seq n)) ≤
            wkpSeminorm 0 (u_seq n) +
              wkpSeminorm 0 (u_seq n - ofPolyScalar hU.isBounded p (r + 1) (q_seq n)) := by
          have heq_q : ofPolyScalar hU.isBounded p (r + 1) (q_seq n) =
              u_seq n + -(u_seq n - ofPolyScalar hU.isBounded p (r + 1) (q_seq n)) := by abel
          calc wkpSeminorm 0 (ofPolyScalar hU.isBounded p (r + 1) (q_seq n))
              = wkpSeminorm 0 (u_seq n +
                  -(u_seq n - ofPolyScalar hU.isBounded p (r + 1) (q_seq n))) := by rw [← heq_q]
            _ ≤ wkpSeminorm 0 (u_seq n) +
                  wkpSeminorm 0 (-(u_seq n - ofPolyScalar hU.isBounded p (r + 1) (q_seq n))) :=
                wkpSeminorm_add_le 0 _ _
            _ = _ := by rw [wkpSeminorm_neg]
        have h0_le : wkpSeminorm 0 (u_seq n) ≤ max M_u 0 :=
          (wkpSeminorm_le_norm 0 (u_seq n)).trans (hMu_le n)
        have hr1_le : wkpSeminorm (r + 1) (u_seq n) ≤ max M_u 0 :=
          (wkpSeminorm_le_norm (r + 1) (u_seq n)).trans (hMu_le n)
        have herr := hq_seq n 0 (Nat.zero_le _)
        rw [Nat.sub_zero] at herr
        calc wkpSeminorm 0 (ofPolyScalar hU.isBounded p (r + 1) (q_seq n))
            ≤ max M_u 0 + C_DS * h ^ (r + 1) * max M_u 0 :=
              htri.trans (add_le_add h0_le
                (herr.trans (mul_le_mul_of_nonneg_left hr1_le (by positivity))))
          _ = (1 + C_DS * h ^ (r + 1)) * max M_u 0 := by ring
      have hq_l1_le : ∀ n : ℕ,
          wkpSeminorm 0 (ofPolyScalar hU.isBounded 1 0 (q_seq n)) ≤
            (volume.real (U : Set V)) ^ ((1 : ℝ) - (p⁻¹).toReal) *
              ((1 + C_DS * h ^ (r + 1)) * max M_u 0) := by
        intro n
        obtain ⟨w1, hw1_ae, hw1_sem⟩ :=
          exists_wkp_of_exponent_le hU.isBounded (Fact.out : (1 : ℝ≥0∞) ≤ p) (r + 1)
            (ofPolyScalar hU.isBounded p (r + 1) (q_seq n))
        have h0_eq : wkpSeminorm 0 (ofPolyScalar hU.isBounded 1 0 (q_seq n)) =
            wkpSeminorm 0 w1 := by
          rw [wkpSeminorm_zero_order, wkpSeminorm_zero_order, Lp.norm_def, Lp.norm_def]
          congr 1
          exact eLpNorm_congr_ae ((value_ofPolyScalar_ae hU.isBounded 1 0 (q_seq n)).trans
            (value_ofPolyScalar_ae hU.isBounded p (r + 1) (q_seq n)).symm |>.trans hw1_ae.symm)
        rw [h0_eq]
        have hsem0 := hw1_sem 0 (Nat.zero_le _)
        simp only [inv_one, ENNReal.toReal_one] at hsem0
        exact hsem0.trans (mul_le_mul_of_nonneg_left (hq_lp_le n)
          (Real.rpow_nonneg measureReal_nonneg _))
      obtain ⟨q_lim, subseq, hφ_mono, hφ_tend⟩ :=
        exists_polyScalar_subseq_of_l1_bounded hU.nonempty hU.isBounded q_seq hq_l1_le
      refine ⟨q_lim, fun m hm ↦ ?_⟩
      have htend_lhs : Tendsto
          (fun k ↦ wkpSeminorm m
            (u_seq (subseq k) - ofPolyScalar hU.isBounded p (r + 1) (q_seq (subseq k))))
          atTop (𝓝 (wkpSeminorm m (u - ofPolyScalar hU.isBounded p (r + 1) q_lim))) :=
        ((continuous_wkpSeminorm m (r + 1)).tendsto _).comp
          ((hu_tend.comp hφ_mono.tendsto_atTop).sub (hφ_tend p (r + 1)))
      have htend_rhs : Tendsto
          (fun k ↦ C_DS * h ^ (r + 1 - m) * wkpSeminorm (r + 1) (u_seq (subseq k)))
          atTop (𝓝 (C_DS * h ^ (r + 1 - m) * wkpSeminorm (r + 1) u)) :=
        tendsto_const_nhds.mul
          (((continuous_wkpSeminorm (r + 1) (r + 1)).tendsto u).comp
            (hu_tend.comp hφ_mono.tendsto_atTop))
      exact le_of_tendsto_of_tendsto htend_lhs htend_rhs
        (Eventually.of_forall fun k ↦ hq_seq (subseq k) m hm)
    refine ⟨C_DS, hC_DS, fun p _ U hU u ↦ ?_⟩
    by_cases hp_fin : p ≠ ∞
    · exact hfinite_p p hp_fin U hU u
    · rw [not_ne_iff] at hp_fin; subst hp_fin
      let h : ℝ := diam (U : Set V)
      have hh : 0 < h := hU.diam_pos hd_pos
      let ν : Measure V := volume.restrict (U : Set V)
      have hUfin : volume (U : Set V) ≠ ∞ := hU.isBounded.measure_lt_top.ne
      have hfin_inst : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr hUfin
      have hvol_pos : 0 < ν.real univ := by
        rw [Measure.real, Measure.restrict_apply_univ]
        exact ENNReal.toReal_pos (U.isOpen.measure_pos volume hU.nonempty).ne' hUfin
      have hv_sub : ∀ {q_e : ℝ≥0∞} [Fact (1 ≤ q_e)] (a b : Wkp volume U q_e (r + 1)),
          Wkp.value (r + 1) (a - b) = Wkp.value (r + 1) a - Wkp.value (r + 1) b := fun a b ↦ by
        rw [← Wkp.valueL_apply, map_sub, Wkp.valueL_apply, Wkp.valueL_apply]
      let p_seq : ℕ → ℝ≥0∞ := fun n ↦ (n : ℝ≥0∞) + 1
      have hp_one : ∀ n : ℕ, Fact (1 ≤ p_seq n) := fun n ↦ ⟨by simp [p_seq]⟩
      have hp_ne_top : ∀ n : ℕ, p_seq n ≠ ∞ := fun n ↦
        ENNReal.add_ne_top.mpr ⟨ENNReal.natCast_ne_top n, ENNReal.one_ne_top⟩
      have hex_un : ∀ n : ℕ, ∃ u_n : Wkp volume U (p_seq n) (r + 1),
          (Wkp.value (r + 1) u_n : V → ℝ) =ᵐ[ν] (Wkp.value (r + 1) u : V → ℝ) ∧
          ∀ j ≤ r + 1,
            @wkpSeminorm V _ _ _ _ _ U (p_seq n) (hp_one n) j (r + 1) u_n ≤
              (ν.real univ) ^ (((p_seq n)⁻¹).toReal) * wkpSeminorm j u := by
        intro n; have := hp_one n
        obtain ⟨u_n, hu_n_ae, hu_n_sem⟩ :=
          exists_wkp_of_exponent_le hU.isBounded (le_top : p_seq n ≤ ∞) (r + 1) u
        refine ⟨u_n, hu_n_ae, fun j hj ↦ ?_⟩
        simpa only [ENNReal.inv_top, ENNReal.toReal_zero, sub_zero, Measure.real,
          Measure.restrict_apply_univ, ν] using hu_n_sem j hj
      choose u_seq hu_ae hu_sem using hex_un
      have hex_qn : ∀ n : ℕ, ∃ q : polyScalar V r, ∀ m ≤ r + 1,
          @wkpSeminorm V _ _ _ _ _ U (p_seq n) (hp_one n) m (r + 1)
            (u_seq n - @ofPolyScalar V _ _ _ _ _ U hU.isBounded (p_seq n) (hp_one n) (r + 1) r q) ≤
            (ν.real univ) ^ (((p_seq n)⁻¹).toReal) *
              (C_DS * h ^ (r + 1 - m) * wkpSeminorm (r + 1) u) := by
        intro n; have := hp_one n
        obtain ⟨q, hq⟩ := hfinite_p (p_seq n) (hp_ne_top n) U hU (u_seq n)
        refine ⟨q, fun m hm ↦ ?_⟩
        calc wkpSeminorm m (u_seq n - ofPolyScalar hU.isBounded (p_seq n) (r + 1) q)
            ≤ C_DS * h ^ (r + 1 - m) * wkpSeminorm (r + 1) (u_seq n) := hq m hm
          _ ≤ C_DS * h ^ (r + 1 - m) *
                ((ν.real univ) ^ (((p_seq n)⁻¹).toReal) * wkpSeminorm (r + 1) u) :=
              mul_le_mul_of_nonneg_left (hu_sem n (r + 1) le_rfl) (by positivity)
          _ = _ := by ring
      choose q_seq hq_seq using hex_qn
      have hq_l1_le : ∀ n : ℕ,
          wkpSeminorm 0 (ofPolyScalar hU.isBounded 1 0 (q_seq n)) ≤
            ν.real univ * (wkpSeminorm 0 u + C_DS * h ^ (r + 1) * wkpSeminorm (r + 1) u) := by
        intro n; have := hp_one n
        obtain ⟨w1, hw1_ae, hw1_sem⟩ :=
          exists_wkp_of_exponent_le hU.isBounded (hp_one n).out (r + 1)
            (ofPolyScalar hU.isBounded (p_seq n) (r + 1) (q_seq n))
        have h0_eq : wkpSeminorm 0 (ofPolyScalar hU.isBounded 1 0 (q_seq n)) =
            wkpSeminorm 0 w1 := by
          rw [wkpSeminorm_zero_order, wkpSeminorm_zero_order, Lp.norm_def, Lp.norm_def]
          congr 1
          exact eLpNorm_congr_ae ((value_ofPolyScalar_ae hU.isBounded 1 0 (q_seq n)).trans
            (value_ofPolyScalar_ae hU.isBounded (p_seq n) (r + 1) (q_seq n)).symm |>.trans
              hw1_ae.symm)
        have htri : wkpSeminorm 0 (ofPolyScalar hU.isBounded (p_seq n) (r + 1) (q_seq n)) ≤
            (ν.real univ) ^ (((p_seq n)⁻¹).toReal) *
              (wkpSeminorm 0 u + C_DS * h ^ (r + 1) * wkpSeminorm (r + 1) u) := by
          have heq_q : ofPolyScalar hU.isBounded (p_seq n) (r + 1) (q_seq n) =
              u_seq n + -(u_seq n - ofPolyScalar hU.isBounded (p_seq n) (r + 1) (q_seq n)) := by
            abel
          have h1 : wkpSeminorm 0 (ofPolyScalar hU.isBounded (p_seq n) (r + 1) (q_seq n)) ≤
              wkpSeminorm 0 (u_seq n) +
                wkpSeminorm 0
                  (u_seq n - ofPolyScalar hU.isBounded (p_seq n) (r + 1) (q_seq n)) := by
            conv_lhs => rw [heq_q]
            exact (wkpSeminorm_add_le 0 _ _).trans_eq (by rw [wkpSeminorm_neg])
          have herr := hq_seq n 0 (Nat.zero_le _); rw [Nat.sub_zero] at herr
          exact (h1.trans (add_le_add (hu_sem n 0 (Nat.zero_le _)) herr)).trans_eq (by ring)
        have hsem0 := hw1_sem 0 (Nat.zero_le _)
        simp only [inv_one, ENNReal.toReal_one, Measure.real,
          Measure.restrict_apply_univ, ν] at hsem0 htri ⊢
        rw [h0_eq]
        calc wkpSeminorm 0 w1
            ≤ (volume (U : Set V)).toReal ^ (1 - ((p_seq n)⁻¹).toReal) *
                ((volume (U : Set V)).toReal ^ (((p_seq n)⁻¹).toReal) *
                  (wkpSeminorm 0 u + C_DS * h ^ (r + 1) * wkpSeminorm (r + 1) u)) :=
              hsem0.trans
                (mul_le_mul_of_nonneg_left htri (Real.rpow_nonneg ENNReal.toReal_nonneg _))
          _ = ((volume (U : Set V)).toReal ^ (1 - ((p_seq n)⁻¹).toReal) *
                (volume (U : Set V)).toReal ^ (((p_seq n)⁻¹).toReal)) *
                (wkpSeminorm 0 u + C_DS * h ^ (r + 1) * wkpSeminorm (r + 1) u) := by ring
          _ = (volume (U : Set V)).toReal *
                (wkpSeminorm 0 u + C_DS * h ^ (r + 1) * wkpSeminorm (r + 1) u) := by
              have hpos_v : 0 < (volume (U : Set V)).toReal := by
                simpa only [Measure.real, Measure.restrict_apply_univ, ν] using hvol_pos
              rw [← Real.rpow_add hpos_v, sub_add_cancel, Real.rpow_one]
      obtain ⟨q_lim, subseq, hφ_mono, hφ_tend⟩ :=
        exists_polyScalar_subseq_of_l1_bounded hU.nonempty hU.isBounded q_seq hq_l1_le
      refine ⟨q_lim, fun m hm ↦ ?_⟩
      let B_m : ℝ := C_DS * h ^ (r + 1 - m) * wkpSeminorm (r + 1) u
      have hB_m_nn : 0 ≤ B_m :=
        mul_nonneg (mul_nonneg hC_DS.le (pow_nonneg hh.le _)) (wkpSeminorm_nonneg _ _)
      have hn₀_bound : ∀ n₀ : ℕ,
          @wkpSeminorm V _ _ _ _ _ U (p_seq n₀) (hp_one n₀) m (r + 1)
            (u_seq n₀ -
              @ofPolyScalar V _ _ _ _ _ U hU.isBounded (p_seq n₀) (hp_one n₀) (r + 1) r q_lim) ≤
            (ν.real univ) ^ (((p_seq n₀)⁻¹).toReal) * B_m := by
        intro n₀; have := hp_one n₀
        have hev_k : ∀ᶠ k : ℕ in atTop,
            wkpSeminorm m
              (u_seq n₀ - ofPolyScalar hU.isBounded (p_seq n₀) (r + 1) (q_seq (subseq k))) ≤
              (ν.real univ) ^ (((p_seq n₀)⁻¹).toReal) * B_m := by
          filter_upwards [Filter.tendsto_atTop.mp hφ_mono.tendsto_atTop n₀] with k hk
          have := hp_one (subseq k)
          have hle_p : p_seq n₀ ≤ p_seq (subseq k) := by simp only [p_seq]; gcongr
          obtain ⟨d_low, hd_ae, hd_sem⟩ :=
            exists_wkp_of_exponent_le hU.isBounded hle_p (r + 1)
              (u_seq (subseq k) -
                ofPolyScalar hU.isBounded (p_seq (subseq k)) (r + 1) (q_seq (subseq k)))
          have hd_eq : d_low =
              u_seq n₀ - ofPolyScalar hU.isBounded (p_seq n₀) (r + 1) (q_seq (subseq k)) := by
            apply Wkp.ext (r + 1); apply Lp.ext_iff.mpr
            let qk := q_seq (subseq k)
            have h1 : (Wkp.value (r + 1)
                (u_seq (subseq k) -
                  ofPolyScalar hU.isBounded (p_seq (subseq k)) (r + 1) qk) : V → ℝ) =ᵐ[ν]
                (Wkp.value (r + 1)
                  (u_seq n₀ - ofPolyScalar hU.isBounded (p_seq n₀) (r + 1) qk) : V → ℝ) := by
              rw [hv_sub, hv_sub]
              exact (Lp.coeFn_sub _ _).trans (((hu_ae (subseq k)).trans (hu_ae n₀).symm).sub
                ((value_ofPolyScalar_ae hU.isBounded (p_seq (subseq k)) (r + 1) qk).trans
                  (value_ofPolyScalar_ae hU.isBounded (p_seq n₀) (r + 1) qk).symm))
                |>.trans (Lp.coeFn_sub _ _).symm
            exact hd_ae.trans h1
          rw [← hd_eq]
          have hvol_eq : volume.real (U : Set V) = ν.real univ := by simp [ν, Measure.real]
          calc wkpSeminorm m d_low
              ≤ (ν.real univ) ^ (((p_seq n₀)⁻¹).toReal - ((p_seq (subseq k))⁻¹).toReal) *
                  wkpSeminorm m
                    (u_seq (subseq k) -
                      ofPolyScalar hU.isBounded (p_seq (subseq k)) (r + 1) (q_seq (subseq k))) := by
                simpa only [hvol_eq] using hd_sem m hm
            _ ≤ (ν.real univ) ^ (((p_seq n₀)⁻¹).toReal - ((p_seq (subseq k))⁻¹).toReal) *
                  ((ν.real univ) ^ (((p_seq (subseq k))⁻¹).toReal) * B_m) :=
                mul_le_mul_of_nonneg_left (hq_seq (subseq k) m hm)
                  (Real.rpow_nonneg measureReal_nonneg _)
            _ = ((ν.real univ) ^ (((p_seq n₀)⁻¹).toReal - ((p_seq (subseq k))⁻¹).toReal) *
                  (ν.real univ) ^ (((p_seq (subseq k))⁻¹).toReal)) * B_m := by ring
            _ = (ν.real univ) ^ (((p_seq n₀)⁻¹).toReal) * B_m := by
                rw [← Real.rpow_add hvol_pos, sub_add_cancel]
        have htend_m : Tendsto
            (fun k ↦ wkpSeminorm m
              (u_seq n₀ - ofPolyScalar hU.isBounded (p_seq n₀) (r + 1) (q_seq (subseq k))))
            atTop
            (𝓝 (wkpSeminorm m
              (u_seq n₀ - ofPolyScalar hU.isBounded (p_seq n₀) (r + 1) q_lim))) :=
          ((continuous_wkpSeminorm m (r + 1)).tendsto _).comp
            (tendsto_const_nhds.sub (hφ_tend (p_seq n₀) (r + 1)))
        exact le_of_tendsto htend_m hev_k
      let v_top : Wkp volume U ∞ (r + 1) := u - ofPolyScalar hU.isBounded ∞ (r + 1) q_lim
      have hv_ae : ∀ n₀ : ℕ,
          (Wkp.value (r + 1)
            (u_seq n₀ -
              @ofPolyScalar V _ _ _ _ _ U hU.isBounded (p_seq n₀) (hp_one n₀) (r + 1) r q_lim) :
            V → ℝ) =ᵐ[ν]
          (Wkp.value (r + 1) v_top : V → ℝ) := fun n₀ ↦ by
        have := hp_one n₀
        dsimp only [v_top]; rw [hv_sub, hv_sub]
        exact (Lp.coeFn_sub _ _).trans ((hu_ae n₀).sub
          ((value_ofPolyScalar_ae hU.isBounded (p_seq n₀) (r + 1) q_lim).trans
            (value_ofPolyScalar_ae hU.isBounded ∞ (r + 1) q_lim).symm))
          |>.trans (Lp.coeFn_sub _ _).symm
      cases m with
      | zero =>
        rw [wkpSeminorm_zero_order, Lp.norm_def, ← lpNorm]
        refine lpNorm_top_le_of_forall_nat
          (fun n₀ ↦ (Lp.memLp (Wkp.value (r + 1) v_top)).mono_exponent le_top)
          hB_m_nn fun n₀ ↦ ?_
        have := hp_one n₀
        have heq_lp : lpNorm (Wkp.value (r + 1) v_top : V → ℝ) (p_seq n₀) ν =
            wkpSeminorm 0
              (u_seq n₀ - ofPolyScalar hU.isBounded (p_seq n₀) (r + 1) q_lim) := by
          rw [wkpSeminorm_zero_order, Lp.norm_def, lpNorm, eLpNorm_congr_ae (hv_ae n₀)]
        exact heq_lp.trans_le (hn₀_bound n₀)
      | succ i =>
        rw [wkpSeminorm_succ, Lp.norm_def, ← lpNorm]
        refine lpNorm_top_le_of_forall_nat
          (fun n₀ ↦ (Lp.memLp (wkpDerivL U ∞ i (r + 1) v_top)).mono_exponent le_top)
          hB_m_nn fun n₀ ↦ ?_
        have := hp_one n₀
        have hd_ae := wkpDerivL_ae_eq_of_value_ae_eq i (r + 1) (hv_ae n₀)
        have heq_lp : lpNorm (wkpDerivL U ∞ i (r + 1) v_top : V → IteratedGradient V i)
            (p_seq n₀) ν =
            wkpSeminorm (i + 1)
              (u_seq n₀ - ofPolyScalar hU.isBounded (p_seq n₀) (r + 1) q_lim) := by
          rw [wkpSeminorm_succ, Lp.norm_def, lpNorm, eLpNorm_congr_ae hd_ae]
        exact heq_lp.trans_le (hn₀_bound n₀)

end DupontScott

end ExteriorCalculus
