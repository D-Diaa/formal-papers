/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import PaperLib.Analysis.PorousMedium.GrowingWeak
public import PaperLib.Analysis.PDE.PorousMedium.ParabolicInterpolation
public import TauCeti.Analysis.PDE.Parabolic.Holder.Two

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.TangentCone.Prod
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Sqrt
import PaperLib.Analysis.PDE.PorousMedium.ParabolicCutoff
import PaperLib.Analysis.PDE.PorousMedium.SpatialC2Limits
import TauCeti.Analysis.Calculus.IteratedFDeriv.Basic
import TauCeti.Analysis.Holder.Bilinear
import TauCeti.Analysis.Holder.Iterated
import TauCeti.Analysis.Holder.Normed
import TauCeti.Analysis.PDE.Parabolic.Holder.Bilinear
import TauCeti.Analysis.PDE.Parabolic.Holder.Operator
import TauCeti.Analysis.PDE.Parabolic.Holder.Schauder
import TauCeti.Analysis.PDE.Parabolic.Holder.Trace

/-!
# Uniform Local Parabolic Schauder Bounds for Classical PME Pressure Solutions

Proves under standard Lean axioms (`{propext, Classical.choice, Quot.sound}`):
1. `PaperLib.PorousMedium.classicalPressure_gronwall_bounds`: pointwise 1D Gronwall,
   time-derivative, and time-Lipschitz bounds on `[0, η]` for any classical PME pressure
   solution `w` obeying `|∇ w(x, t)|² ≤ A w(x, t)` and `|D² w(x, t)|_F² ≤ B` on `[0, η]`.
2. `PaperLib.PorousMedium.exists_uniform_cutoff_parabolicC2Holder_bound`: uniform local
   `ParabolicC2HolderSpace halfNN` bounds on `closedBall x₀ r × [0, η]` (`0 < r < R`) for any
   family of classical PME pressure solutions `w` with uniform initial positivity/upper/`C^{2+1/2}`
   bounds on `closedBall x₀ R` and uniform gradient/Hessian bounds `(A, B)` on
   `closedBall x₀ R × [0, η]`, via variable-coefficient parabolic Schauder estimates
   (`TauCeti.ParabolicC2HolderSpace.exists_norm_le_euclideanParabolicOperatorL`).

## References

- O. A. Ladyženskaja, V. A. Solonnikov, and N. N. Ural'ceva, *Linear and Quasi-linear Equations
  of Parabolic Type*, Translations of Mathematical Monographs 23, AMS, 1968, Chapters IV–V.
- N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Hölder Spaces*, Graduate Studies
  in Mathematics 12, AMS, 1996, Chapter 8.
- J. L. Vázquez, *The Porous Medium Equation: Mathematical Theory*, Oxford Mathematical
  Monographs, Oxford University Press, 2007, Chapters 9 and 12.
-/

public section
noncomputable section

namespace PaperLib.PorousMedium

open Metric Set Filter Topology TauCeti
open TauCeti.ParabolicC2HolderSpace TauCeti.ParabolicSpaceTime
open scoped NNReal ContDiff BoundedContinuousFunction Laplacian

/-! ### 1. Pointwise Gradient, Hessian, Time-Derivative, and Gronwall Bounds -/

private lemma abs_laplacian_le_sqrt_mul_hess {d : ℕ} {B : ℝ} (_hB : 0 ≤ B)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hhess : _root_.PorousMedium.hessFrobSq f x ≤ B) :
    |Δ f x| ≤ Real.sqrt ((d : ℝ) * B) := by
  have hcs : (Δ f x) ^ 2 ≤ (d : ℝ) * B := by
    rw [(TauCeti.PDE.sum_diag_hessianMatrix_eq_laplacian f x).symm]
    have h1 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin d))
      (fun _ ↦ (1 : ℝ)) (fun i ↦ TauCeti.PDE.hessianMatrix f x i i)
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one] at h1
    calc (∑ i : Fin d, TauCeti.PDE.hessianMatrix f x i i) ^ 2
        ≤ (d : ℝ) * ∑ i : Fin d, (TauCeti.PDE.hessianMatrix f x i i) ^ 2 := h1
      _ ≤ (d : ℝ) * ∑ i : Fin d, ∑ j : Fin d, (TauCeti.PDE.hessianMatrix f x i j) ^ 2 := by
          gcongr with i _; exact Finset.single_le_sum (fun j _ ↦ sq_nonneg _) (Finset.mem_univ i)
      _ = (d : ℝ) * _root_.PorousMedium.hessFrobSq f x := rfl
      _ ≤ (d : ℝ) * B := by gcongr
  rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hcs

private lemma pme_pde_hasDerivWithinAt_Icc {d : ℕ} {m η T : ℝ} (hη0 : 0 < η) (hηT : η < T)
    {v : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    (hv_sol : _root_.PorousMedium.IsClassicalPressureSolOn d m T v)
    (x : EuclideanSpace ℝ (Fin d)) (t : Set.Icc (0 : ℝ) η) :
    HasDerivWithinAt (fun s ↦ v x s)
      (v x t * Δ (fun y ↦ v y t) x +
        (m - 1)⁻¹ * _root_.PorousMedium.gradNormSq (fun y ↦ v y t) x)
      (Set.Icc 0 η) t := by
  set S : Set (EuclideanSpace ℝ (Fin d) × ℝ) := Set.univ ×ˢ Set.Ico 0 T
  have hS_ud : UniqueDiffOn ℝ S := uniqueDiffOn_univ.prod (uniqueDiffOn_Ico (0 : ℝ) T)
  have hcd3 : ContDiffOn ℝ 3 (Function.uncurry v) S := hv_sol.1.of_le (by decide)
  have hdf := hcd3.fderivWithin hS_ud (by decide : (2 : WithTop ℕ∞) + 1 ≤ 3)
  let inlL := ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin d)) ℝ
  let Vx := fun p ↦ (fderivWithin ℝ (Function.uncurry v) S p).comp inlL
  let Vxx := fun p ↦ (fderivWithin ℝ Vx S p).comp inlL
  let Vt := fun p ↦ fderivWithin ℝ (Function.uncurry v) S p (0, 1)
  have hVx_cd2 : ContDiffOn ℝ 2 Vx S :=
    ((ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin d))
      (EuclideanSpace ℝ (Fin d) × ℝ) ℝ).flip inlL).contDiff.comp_contDiffOn hdf
  have hVxx_cd1 : ContDiffOn ℝ 1 Vxx S :=
    ((ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d) × ℝ)
      (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)).flip inlL).contDiff.comp_contDiffOn
      (hVx_cd2.fderivWithin hS_ud (by decide))
  have hVt_cont : ContinuousOn Vt S :=
    ((hdf.of_le (by decide : (1 : WithTop ℕ∞) ≤ 2)).clm_apply contDiffOn_const).continuousOn
  have hslice_maps : ∀ s ∈ Set.Icc (0 : ℝ) η,
      Set.MapsTo (fun z : EuclideanSpace ℝ (Fin d) ↦ (z, s)) Set.univ S :=
    fun s hs z _ ↦ ⟨Set.mem_univ z, hs.1, hs.2.trans_lt hηT⟩
  have hVx_eq : ∀ s ∈ Set.Icc (0 : ℝ) η, ∀ y, fderiv ℝ (fun z ↦ v z s) y = Vx (y, s) :=
    fun s hs y ↦
      (((hcd3.differentiableOn (by decide) (y, s)
        (hslice_maps s hs trivial)).hasFDerivWithinAt.comp y
        ((hasFDerivAt_id y).prodMk (hasFDerivAt_const s y)).hasFDerivWithinAt
        (hslice_maps s hs)).hasFDerivAt Filter.univ_mem).fderiv
  have hVxx_eq : ∀ s ∈ Set.Icc (0 : ℝ) η, ∀ y,
      fderiv ℝ (fderiv ℝ (fun z ↦ v z s)) y = Vxx (y, s) := fun s hs y ↦ by
    have hcomp :=
      (((hVx_cd2.differentiableOn (by decide) (y, s)
        (hslice_maps s hs trivial)).hasFDerivWithinAt.comp y
        ((hasFDerivAt_id y).prodMk (hasFDerivAt_const s y)).hasFDerivWithinAt
        (hslice_maps s hs)).hasFDerivAt Filter.univ_mem).fderiv
    rw [show fderiv ℝ (fun z ↦ v z s) = fun z ↦ Vx (z, s) from funext (hVx_eq s hs)]; exact hcomp
  have hline_maps : Set.MapsTo (fun r : ℝ ↦ (x, r)) (Set.Icc 0 η) S :=
    fun r hr ↦ ⟨Set.mem_univ x, hr.1, hr.2.trans_lt hηT⟩
  have hVt_deriv : ∀ s ∈ Set.Icc (0 : ℝ) η,
      HasDerivWithinAt (fun r ↦ v x r) (Vt (x, s)) (Set.Icc 0 η) s := fun s hs ↦
    (hcd3.differentiableOn (by decide) (x, s)
      (hline_maps hs)).hasFDerivWithinAt.comp_hasDerivWithinAt s
      ((hasDerivWithinAt_const s (Set.Icc 0 η) x).prodMk (hasDerivWithinAt_id s (Set.Icc 0 η)))
      hline_maps
  have hrhs_eq : ∀ s ∈ Set.Icc (0 : ℝ) η,
      v x s * Δ (fun y ↦ v y s) x +
        (m - 1)⁻¹ * _root_.PorousMedium.gradNormSq (fun y ↦ v y s) x =
      v x s * (∑ i : Fin d, Vxx (x, s) (EuclideanSpace.single i 1) (EuclideanSpace.single i 1)) +
        (m - 1)⁻¹ * (∑ i : Fin d, (Vx (x, s) (EuclideanSpace.single i 1)) ^ 2) := fun s hs ↦ by
    congr 1
    · congr 1; rw [← TauCeti.PDE.sum_diag_hessianMatrix_eq_laplacian]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [TauCeti.PDE.hessianMatrix_apply, hVxx_eq s hs x]
    · congr 1; rw [_root_.PorousMedium.gradNormSq_def]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [_root_.PorousMedium.pDeriv_def, hVx_eq s hs x]
  have hVt_eq_rhs : Vt (x, (t : ℝ)) =
      v x t * Δ (fun y ↦ v y t) x +
        (m - 1)⁻¹ * _root_.PorousMedium.gradNormSq (fun y ↦ v y t) x := by
    let lhs : ℝ → ℝ := fun s ↦ Vt (x, s)
    let rhs : ℝ → ℝ := fun s ↦
      v x s * (∑ i : Fin d, Vxx (x, s) (EuclideanSpace.single i 1) (EuclideanSpace.single i 1)) +
        (m - 1)⁻¹ * (∑ i : Fin d, (Vx (x, s) (EuclideanSpace.single i 1)) ^ 2)
    have hline_cont : Continuous (fun s : ℝ ↦ (x, s)) := continuous_const.prodMk continuous_id
    have hlhs_cont : ContinuousOn lhs (Set.Icc 0 η) :=
      hVt_cont.comp hline_cont.continuousOn hline_maps
    have hrhs_cont : ContinuousOn rhs (Set.Icc 0 η) := by
      have hv_c := hv_sol.1.continuousOn.comp hline_cont.continuousOn hline_maps
      have hVx_c := hVx_cd2.continuousOn.comp hline_cont.continuousOn hline_maps
      have hVxx_c := hVxx_cd1.continuousOn.comp hline_cont.continuousOn hline_maps
      have hsum (f : Fin d → ℝ → ℝ) (hf : ∀ i, ContinuousOn (f i) (Set.Icc 0 η)) :
          ContinuousOn (fun s ↦ ∑ i : Fin d, f i s) (Set.Icc 0 η) :=
        Finset.univ.induction_on (by simpa using continuousOn_const) fun a s ha ih ↦ by
          simp_rw [Finset.sum_insert ha]; exact (hf a).add ih
      exact (hv_c.mul (hsum _ fun i ↦ (hVxx_c.clm_apply continuousOn_const).clm_apply
        continuousOn_const)).add (continuousOn_const.mul
        (hsum _ fun i ↦ (hVx_c.clm_apply continuousOn_const).pow 2))
    have heq_Ioc : ∀ s ∈ Set.Ioc (0 : ℝ) η, lhs s = rhs s := fun s hs ↦ by
      have hs_Icc : s ∈ Set.Icc (0 : ℝ) η := ⟨hs.1.le, hs.2⟩
      have hs_Ioo : s ∈ Set.Ioo (0 : ℝ) T := ⟨hs.1, hs.2.trans_lt hηT⟩
      have hnhds : S ∈ 𝓝 (x, s) := by
        rw [nhds_prod_eq]; exact Filter.mem_of_superset
          (Filter.prod_mem_prod Filter.univ_mem (Ioo_mem_nhds hs_Ioo.1 hs_Ioo.2))
          (Set.prod_mono Subset.rfl fun r hr ↦ ⟨hr.1.le, hr.2⟩)
      have hd_at : HasDerivAt (fun r ↦ v x r) (Vt (x, s)) s :=
        ((hcd3.differentiableOn (by decide) (x, s)
          (hline_maps hs_Icc)).hasFDerivWithinAt.hasFDerivAt hnhds).comp_hasDerivAt s
          ((hasDerivAt_const s x).prodMk (hasDerivAt_id s))
      rw [show lhs s = Vt (x, s) from rfl, hd_at.deriv.symm, hv_sol.2.2 x s hs_Ioo, one_div,
        hrhs_eq s hs_Icc]
    rw [hrhs_eq t t.2]
    by_cases ht0 : (t : ℝ) = 0
    · let seq : ℕ → ℝ := fun n ↦ η / ((n : ℝ) + 1)
      have hseq_mem (n : ℕ) : seq n ∈ Set.Ioc (0 : ℝ) η :=
        ⟨div_pos hη0 (by positivity), div_le_self hη0.le (by linarith [Nat.cast_nonneg (α := ℝ) n])⟩
      have hseq_nhds : Tendsto seq atTop (𝓝[Set.Icc 0 η] 0) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          (tendsto_const_nhds.div_atTop
            (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
          (Eventually.of_forall fun n ↦ ⟨(hseq_mem n).1.le, (hseq_mem n).2⟩)
      have heq_seq : (lhs ∘ seq) = (rhs ∘ seq) := funext fun n ↦ heq_Ioc (seq n) (hseq_mem n)
      rw [ht0]
      exact tendsto_nhds_unique ((hlhs_cont 0 ⟨le_rfl, hη0.le⟩).tendsto.comp hseq_nhds)
        (heq_seq ▸ ((hrhs_cont 0 ⟨le_rfl, hη0.le⟩).tendsto.comp hseq_nhds))
    · exact heq_Ioc t ⟨lt_of_le_of_ne t.2.1 (Ne.symm ht0), t.2.2⟩
  rw [← hVt_eq_rhs]; exact hVt_deriv t t.2

/-- **1D Gronwall, time-derivative, and time-Lipschitz bounds for classical PME pressure solutions**
at a fixed point `x ∈ ℝ^d` under `|∇ w(x, t)|² ≤ A w(x, t)` and `|D² w(x, t)|_F² ≤ B` on
`t ∈ [0, η]`. -/
theorem classicalPressure_gronwall_bounds {d : ℕ} {m η T A B : ℝ}
    (hm : 1 < m) (hη0 : 0 < η) (hηT : η < T) (hA : 0 ≤ A) (hB : 0 ≤ B)
    {w : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    (hw : _root_.PorousMedium.IsClassicalPressureSolOn d m T w)
    (x : EuclideanSpace ℝ (Fin d))
    (hunif : ∀ t ∈ Set.Icc 0 η,
      _root_.PorousMedium.gradNormSq (fun y ↦ w y t) x ≤ A * w x t ∧
      _root_.PorousMedium.hessFrobSq (fun y ↦ w y t) x ≤ B) :
    let L₀ : ℝ := Real.sqrt ((d : ℝ) * B)
    let L₁ : ℝ := L₀ + (m - 1)⁻¹ * A
    (∀ t ∈ Set.Icc 0 η,
      Real.exp (-L₀ * t) * w x 0 ≤ w x t ∧ w x t ≤ Real.exp (L₁ * t) * w x 0) ∧
    (∀ t ∈ Set.Icc 0 η,
      HasDerivWithinAt (fun s ↦ w x s)
        (derivWithin (fun s ↦ w x s) (Set.Icc 0 η) t) (Set.Icc 0 η) t ∧
      |derivWithin (fun s ↦ w x s) (Set.Icc 0 η) t| ≤ L₁ * w x t) ∧
    (∀ s ∈ Set.Icc 0 η, ∀ t ∈ Set.Icc 0 η,
      |w x t - w x s| ≤ L₁ * (Real.exp (L₁ * η) * w x 0) * |t - s|) := by
  intro L₀ L₁
  have hL₀_nn : 0 ≤ L₀ := Real.sqrt_nonneg _
  have hm1_pos : 0 < m - 1 := sub_pos.mpr hm
  have hL₁_ge : L₀ ≤ L₁ := le_add_of_nonneg_right (by positivity)
  have hL₁_nn : 0 ≤ L₁ := hL₀_nn.trans hL₁_ge
  have hcont_t : ContinuousOn (fun s ↦ w x s) (Set.Icc 0 η) :=
    hw.1.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
      fun s hs ↦ ⟨trivial, hs.1, hs.2.trans_lt hηT⟩
  have hd_within : ∀ t ∈ Set.Icc 0 η,
      HasDerivWithinAt (fun s ↦ w x s)
        (derivWithin (fun s ↦ w x s) (Set.Icc 0 η) t) (Set.Icc 0 η) t ∧
      derivWithin (fun s ↦ w x s) (Set.Icc 0 η) t =
        w x t * Δ (fun y ↦ w y t) x +
          (m - 1)⁻¹ * _root_.PorousMedium.gradNormSq (fun y ↦ w y t) x := fun t ht ↦ by
    have h1 := pme_pde_hasDerivWithinAt_Icc hη0 hηT hw x ⟨t, ht⟩
    have heq := h1.derivWithin (uniqueDiffOn_Icc hη0 t ht)
    exact ⟨heq.symm ▸ h1, heq⟩
  have hdiff_t : ∀ t ∈ Set.Ioo 0 η,
      HasDerivAt (fun s ↦ w x s) (derivWithin (fun s ↦ w x s) (Set.Icc 0 η) t) t := fun t ht ↦
    (hd_within t ⟨ht.1.le, ht.2.le⟩).1.hasDerivAt (Icc_mem_nhds ht.1 ht.2)
  have hderiv_bounds : ∀ t ∈ Set.Icc 0 η,
      -L₀ * w x t ≤ derivWithin (fun s ↦ w x s) (Set.Icc 0 η) t ∧
      derivWithin (fun s ↦ w x s) (Set.Icc 0 η) t ≤ L₁ * w x t := fun t ht ↦ by
    have hw_pos : 0 < w x t := hw.2.1 x t ⟨ht.1, ht.2.trans_lt hηT⟩
    have hlap := abs_le.mp (abs_laplacian_le_sqrt_mul_hess hB (hunif t ht).2)
    have hgrad_nn : 0 ≤ _root_.PorousMedium.gradNormSq (fun y ↦ w y t) x :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    rw [(hd_within t ht).2]
    exact ⟨by nlinarith [mul_nonneg (inv_nonneg.mpr hm1_pos.le) hgrad_nn],
      by dsimp only [L₁]
         nlinarith [mul_le_mul_of_nonneg_left (hunif t ht).1 (inv_nonneg.mpr hm1_pos.le)]⟩
  have hgron : ∀ t ∈ Set.Icc 0 η,
      Real.exp (-L₀ * t) * w x 0 ≤ w x t ∧ w x t ≤ Real.exp (L₁ * t) * w x 0 := fun t ht ↦ by
    have hmul (c s : ℝ) (hs : s ∈ Set.Ioo 0 η) :
        HasDerivAt (fun r ↦ Real.exp (c * r) * w x r) (Real.exp (c * s) * c * w x s +
          Real.exp (c * s) * derivWithin (fun r ↦ w x r) (Set.Icc 0 η) s) s :=
      (((hasDerivAt_id s).const_mul c).exp.mul (hdiff_t s hs)).congr_deriv (by simp only [id]; ring)
    have hd (c : ℝ) : DifferentiableOn ℝ (fun r ↦ Real.exp (c * r) * w x r)
        (interior (Set.Icc 0 η)) := fun s hs ↦
      (hmul c s (by simpa [interior_Icc] using hs)).differentiableAt.differentiableWithinAt
    constructor
    · have h0le := monotoneOn_of_deriv_nonneg (f := fun r ↦ Real.exp (L₀ * r) * w x r)
        (convex_Icc 0 η)
        ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul hcont_t)
        (hd L₀) (fun s hs ↦ by
          have hs' : s ∈ Set.Ioo 0 η := by simpa [interior_Icc] using hs
          rw [(hmul L₀ s hs').deriv]
          nlinarith [(hderiv_bounds s ⟨hs'.1.le, hs'.2.le⟩).1, Real.exp_pos (L₀ * s)])
        ⟨le_rfl, hη0.le⟩ ht ht.1
      simp only [mul_zero, Real.exp_zero, one_mul] at h0le
      exact (mul_le_mul_of_nonneg_left h0le (Real.exp_pos _).le).trans_eq
        (by rw [← mul_assoc, ← Real.exp_add]; simp)
    · have htle := antitoneOn_of_deriv_nonpos (f := fun r ↦ Real.exp (-L₁ * r) * w x r)
        (convex_Icc 0 η)
        ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul hcont_t)
        (hd (-L₁)) (fun s hs ↦ by
          have hs' : s ∈ Set.Ioo 0 η := by simpa [interior_Icc] using hs
          rw [(hmul (-L₁) s hs').deriv]
          nlinarith [(hderiv_bounds s ⟨hs'.1.le, hs'.2.le⟩).2, Real.exp_pos (-L₁ * s)])
        ⟨le_rfl, hη0.le⟩ ht ht.1
      simp only [mul_zero, Real.exp_zero, one_mul] at htle
      exact (show w x t = Real.exp (L₁ * t) * (Real.exp (-L₁ * t) * w x t) by
        rw [← mul_assoc, ← Real.exp_add]; simp).le.trans
        (mul_le_mul_of_nonneg_left htle (Real.exp_pos _).le)
  have habs_dt : ∀ t ∈ Set.Icc 0 η,
      |derivWithin (fun s ↦ w x s) (Set.Icc 0 η) t| ≤ L₁ * w x t := fun t ht ↦
    abs_le.mpr ⟨by nlinarith [(hderiv_bounds t ht).1, (hw.2.1 x t ⟨ht.1, ht.2.trans_lt hηT⟩).le],
      (hderiv_bounds t ht).2⟩
  refine ⟨hgron, fun t ht ↦ ⟨(hd_within t ht).1, habs_dt t ht⟩, fun s hs t ht ↦ ?_⟩
  have hw0_nn : 0 ≤ w x 0 := (hw.2.1 x 0 ⟨le_rfl, hη0.trans hηT⟩).le
  have hlip : ∀ a ∈ Set.Icc 0 η, ∀ b ∈ Set.Icc 0 η, a < b →
      |w x b - w x a| ≤ L₁ * (Real.exp (L₁ * η) * w x 0) * (b - a) := fun a ha b hb hab ↦ by
    have hsub : Set.Icc a b ⊆ Set.Icc 0 η := fun r hr ↦ ⟨ha.1.trans hr.1, hr.2.trans hb.2⟩
    have hsub_oo : Set.Ioo a b ⊆ Set.Ioo 0 η := fun r hr ↦ ⟨ha.1.trans_lt hr.1, hr.2.trans_le hb.2⟩
    obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope (fun r ↦ w x r) hab (hcont_t.mono hsub)
      (fun r hr ↦ (hdiff_t r (hsub_oo hr)).differentiableAt.differentiableWithinAt)
    have hba_pos : 0 < b - a := sub_pos.mpr hab
    rw [show w x b - w x a = deriv (fun r ↦ w x r) c * (b - a) by
        field_simp [hba_pos.ne'] at hslope; linarith, abs_mul, abs_of_pos hba_pos]
    have hc_oo := hsub_oo hc; have hc_cc : c ∈ Set.Icc 0 η := ⟨hc_oo.1.le, hc_oo.2.le⟩
    have hwc : w x c ≤ Real.exp (L₁ * η) * w x 0 :=
      (hgron c hc_cc).2.trans (mul_le_mul_of_nonneg_right
        (Real.exp_le_exp.mpr (by nlinarith [hc_oo.2])) hw0_nn)
    exact mul_le_mul_of_nonneg_right
      (((hdiff_t c hc_oo).deriv ▸ habs_dt c hc_cc).trans (mul_le_mul_of_nonneg_left hwc hL₁_nn))
      hba_pos.le
  rcases lt_trichotomy s t with hst | rfl | hts
  · rw [abs_of_pos (sub_pos.mpr hst)]; exact hlip s hs t ht hst
  · simp
  · rw [abs_sub_comm, abs_sub_comm t s, abs_of_pos (sub_pos.mpr hts)]; exact hlip t ht s hs hts

/-! ### 2. Smooth Time-Extension Adapter and Local Parabolic Hölder Bounds -/

private lemma exists_parabolic_cutoff_on_Ico {d : ℕ} {η T : ℝ} (hη0 : 0 < η) (hηT : η < T)
    {w : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    (hcd : ContDiffOn ℝ ∞ (Function.uncurry w) (Set.univ ×ˢ Set.Ico 0 T))
    (x₀ : EuclideanSpace ℝ (Fin d)) {r ρ : ℝ} (hr : 0 ≤ r) (hρ : 0 < ρ) :
    ∃ g : ParabolicC2HolderSpace halfNN (EuclideanSpace ℝ (Fin d)) ℝ hη0,
      ∀ p : slab (E := EuclideanSpace ℝ (Fin d)) 0 η,
        dist (p : ParabolicSpaceTime (EuclideanSpace ℝ (Fin d))).space x₀ ≤ r →
          g p = w (p : ParabolicSpaceTime (EuclideanSpace ℝ (Fin d))).space
            (p : ParabolicSpaceTime (EuclideanSpace ℝ (Fin d))).time := by
  set δ : ℝ := (T - η) / 2; have hδ_pos : 0 < δ := by dsimp [δ]; linarith
  let ψ : ℝ → ℝ := fun t ↦ Real.smoothTransition ((η + δ - t) / δ)
  let φ : ℝ → ℝ := fun t ↦ ψ t * t + (1 - ψ t) * η
  have hψ_cd : ContDiff ℝ ∞ ψ :=
    Real.smoothTransition.contDiff.comp (((contDiff_const.sub contDiff_id).div_const δ))
  have hφ_cd : ContDiff ℝ ∞ φ :=
    (hψ_cd.mul contDiff_id).add ((contDiff_const.sub hψ_cd).mul contDiff_const)
  have hφ_eq (t : ℝ) (ht : t ≤ η) : φ t = t := by
    have h1 : 1 ≤ (η + δ - t) / δ := by rw [le_div_iff₀ hδ_pos]; linarith
    simp [φ, ψ, Real.smoothTransition.one_of_one_le h1]
  have hφ_mem (t : ℝ) (ht : t ≥ 0) : φ t ∈ Set.Ico 0 T := by
    have hψ_nn := Real.smoothTransition.nonneg ((η + δ - t) / δ)
    have hψ_le := Real.smoothTransition.le_one ((η + δ - t) / δ)
    refine ⟨by dsimp [φ, ψ]; nlinarith, ?_⟩
    by_cases ht' : t ≤ η + δ
    · have : φ t ≤ η + δ := by dsimp [φ, ψ]; nlinarith
      dsimp [δ] at this ⊢; linarith
    · have h0 : (η + δ - t) / δ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hδ_pos.le
      simp [φ, ψ, Real.smoothTransition.zero_of_nonpos h0, hηT]
  let wExt : EuclideanSpace ℝ (Fin d) → ℝ → ℝ := fun x t ↦ w x (φ t)
  have hwExt_cd : ContDiffOn ℝ ∞ (Function.uncurry wExt) (Set.univ ×ˢ Set.Ico 0 (η + 1)) :=
    hcd.comp (contDiff_fst.prodMk (hφ_cd.comp contDiff_snd)).contDiffOn
      fun p hp ↦ ⟨trivial, hφ_mem p.2 hp.2.1⟩
  obtain ⟨g, hg_agree, _, _⟩ := exists_parabolic_cutoff_of_classical hη0 hwExt_cd 0 x₀ hr hρ
  exact ⟨g, fun p hp ↦ by simpa [wExt, hφ_eq _ (mem_slab.mp p.2).2] using hg_agree p hp⟩

private lemma abs_pDeriv_time_sub_le {d : ℕ} {η r₃ R M₂ M_t : ℝ}
    (hr₃R : r₃ < R) (hM₂ : 0 ≤ M₂) (_hMt : 0 ≤ M_t)
    {w : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    (hw_cd : ∀ t ∈ Set.Icc 0 η, ContDiff ℝ 2 (fun y ↦ w y t))
    (x₀ : EuclideanSpace ℝ (Fin d))
    (hD2 : ∀ t ∈ Set.Icc 0 η, ∀ y ∈ Metric.closedBall x₀ R,
      ‖fderiv ℝ (fderiv ℝ (fun z ↦ w z t)) y‖ ≤ M₂)
    (htlip : ∀ y ∈ Metric.closedBall x₀ R, ∀ s ∈ Set.Icc 0 η, ∀ t ∈ Set.Icc 0 η,
      |w y t - w y s| ≤ M_t * |t - s|)
    (i : Fin d) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ Metric.closedBall x₀ r₃)
    {s t : ℝ} (hs : s ∈ Set.Icc 0 η) (ht : t ∈ Set.Icc 0 η)
    (hts : Real.sqrt |t - s| ≤ R - r₃) :
    |fderiv ℝ (fun y ↦ w y t) x (EuclideanSpace.single i 1) -
      fderiv ℝ (fun y ↦ w y s) x (EuclideanSpace.single i 1)| ≤
      2 * (M_t + M₂) * Real.sqrt |t - s| := by
  by_cases heq : t = s
  · subst heq; simp
  set h : ℝ := Real.sqrt |t - s|
  have hh_pos : 0 < h := Real.sqrt_pos.mpr (abs_pos.mpr (sub_ne_zero.mpr heq))
  let e : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single i 1
  have he_norm : ‖e‖ = 1 := by simp [e, PiLp.norm_single]
  let g : ℝ → ℝ := fun r ↦ w (x + r • e) t - w (x + r • e) s
  have hmem_seg (r : ℝ) (hr : r ∈ Set.Icc 0 h) : x + r • e ∈ Metric.closedBall x₀ R := by
    rw [Metric.mem_closedBall] at hx ⊢
    have := dist_triangle (x + r • e) x x₀
    simp only [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, he_norm, mul_one,
      abs_of_nonneg hr.1] at this hx ⊢
    linarith [hr.2, hts, hx]
  have hg_deriv (r : ℝ) : HasDerivAt g
      (fderiv ℝ (fun y ↦ w y t) (x + r • e) e - fderiv ℝ (fun y ↦ w y s) (x + r • e) e) r := by
    have hlin : HasDerivAt (fun u : ℝ ↦ x + u • e) e r := by
      simpa using ((hasDerivAt_id r).smul_const e).const_add x
    exact (((hw_cd t ht).differentiable (by norm_num) (x + r • e)).hasFDerivAt.comp_hasDerivAt r
      hlin).sub
      (((hw_cd s hs).differentiable (by norm_num) (x + r • e)).hasFDerivAt.comp_hasDerivAt r hlin)
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope g _ hh_pos
    (fun r _ ↦ (hg_deriv r).continuousAt.continuousWithinAt) (fun r _ ↦ hg_deriv r)
  have hxR : x ∈ Metric.closedBall x₀ R := by rw [Metric.mem_closedBall] at hx ⊢; linarith
  have hgx : |g 0| ≤ M_t * h ^ 2 := by
    simpa [g, h, Real.sq_sqrt (abs_nonneg (t - s))] using htlip x hxR s hs t ht
  have hgxh : |g h| ≤ M_t * h ^ 2 := by
    simpa [g, h, Real.sq_sqrt (abs_nonneg (t - s))] using
      htlip (x + h • e) (hmem_seg h ⟨hh_pos.le, le_rfl⟩) s hs t ht
  have hslope_bound : |fderiv ℝ (fun y ↦ w y t) (x + c • e) e -
      fderiv ℝ (fun y ↦ w y s) (x + c • e) e| ≤ 2 * M_t * h := by
    rw [hslope, sub_zero, abs_div, abs_of_pos hh_pos, div_le_iff₀ hh_pos]
    nlinarith only [abs_sub (g h) (g 0), hgxh, hgx]
  have htri (τ : ℝ) (hτ : τ ∈ Set.Icc 0 η) :
      |fderiv ℝ (fun y ↦ w y τ) (x + c • e) e - fderiv ℝ (fun y ↦ w y τ) x e| ≤ M₂ * h := by
    have hseg := Convex.norm_image_sub_le_of_norm_fderiv_le
      (f := fderiv ℝ (fun y ↦ w y τ)) (s := Metric.closedBall x₀ R) (C := M₂)
      (fun y _ ↦ ((hw_cd τ hτ).fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num) y)
      (fun y hy ↦ hD2 τ hτ y hy) (convex_closedBall x₀ R) hxR (hmem_seg c ⟨hc.1.le, hc.2.le⟩)
    have hdist : ‖(x + c • e) - x‖ ≤ h := by
      rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, he_norm, mul_one,
        abs_of_nonneg hc.1.le]; exact hc.2.le
    refine le_trans ?_ (hseg.trans (mul_le_mul_of_nonneg_left hdist hM₂))
    simpa [_root_.sub_apply, Real.norm_eq_abs, he_norm] using ContinuousLinearMap.le_opNorm
      (fderiv ℝ (fun y ↦ w y τ) (x + c • e) - fderiv ℝ (fun y ↦ w y τ) x) e
  let A := fderiv ℝ (fun y ↦ w y t) (x + c • e) e - fderiv ℝ (fun y ↦ w y s) (x + c • e) e
  let B₁ := fderiv ℝ (fun y ↦ w y t) (x + c • e) e - fderiv ℝ (fun y ↦ w y t) x e
  let B₂ := fderiv ℝ (fun y ↦ w y s) (x + c • e) e - fderiv ℝ (fun y ↦ w y s) x e
  rw [show fderiv ℝ (fun y ↦ w y t) x e - fderiv ℝ (fun y ↦ w y s) x e = (A - B₁) + B₂ by
    dsimp [A, B₁, B₂]; ring]
  linarith [abs_add_le (A - B₁) B₂, abs_sub A B₁, htri t ht, htri s hs]

private lemma holderSpace_norm_le_of_local_bound {d : ℕ} {η r₃ R δ₀ M L : ℝ}
    (hδ₀ : 0 < δ₀) (hr₃δ : r₃ + δ₀ ≤ R) (hM : 0 ≤ M) (hL : 0 ≤ L)
    (f : HolderSpace halfNN (slab (E := EuclideanSpace ℝ (Fin d)) 0 η) ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d))
    (hsupp : ∀ p : slab (E := EuclideanSpace ℝ (Fin d)) 0 η,
      r₃ ≤ dist (p : ParabolicSpaceTime (EuclideanSpace ℝ (Fin d))).space x₀ → f p = 0)
    (hbound : ∀ p : slab (E := EuclideanSpace ℝ (Fin d)) 0 η, |f p| ≤ M)
    (hloc : ∀ p q : slab (E := EuclideanSpace ℝ (Fin d)) 0 η,
      dist (p : ParabolicSpaceTime (EuclideanSpace ℝ (Fin d))).space x₀ ≤ R →
      dist (q : ParabolicSpaceTime (EuclideanSpace ℝ (Fin d))).space x₀ ≤ R →
      dist p q ≤ δ₀ → |f p - f q| ≤ L * (dist p q) ^ (halfNN : ℝ)) :
    ‖f‖ ≤ M + max (2 * M / Real.sqrt δ₀) L := by
  have hsup : ‖f.toBoundedContinuousFunction‖ ≤ M :=
    (BoundedContinuousFunction.norm_le hM).2 fun p ↦ by
      simpa [HolderSpace.toBoundedContinuousFunction_apply, Real.norm_eq_abs] using hbound p
  let C_nn : ℝ≥0 := ⟨max (2 * M / Real.sqrt δ₀) L, le_trans hL (le_max_right _ _)⟩
  have hhold : HolderWith C_nn halfNN (f.toBoundedContinuousFunction : _ → ℝ) := by
    intro p q
    have hpow := ENNReal.ofReal_rpow_of_nonneg (dist_nonneg (x := p) (y := q)) halfNN.coe_nonneg
    rw [edist_dist, edist_dist, hpow, ← ENNReal.ofReal_coe_nnreal,
      ← ENNReal.ofReal_mul C_nn.coe_nonneg]
    apply ENNReal.ofReal_le_ofReal
    rw [HolderSpace.toBoundedContinuousFunction_apply,
      HolderSpace.toBoundedContinuousFunction_apply, Real.dist_eq]
    dsimp only [C_nn]
    by_cases hpq : dist p q ≤ δ₀
    · have hsp : dist (p : ParabolicSpaceTime (EuclideanSpace ℝ (Fin d))).space
          (q : ParabolicSpaceTime (EuclideanSpace ℝ (Fin d))).space ≤ δ₀ :=
        (dist_space_le _ _).trans hpq
      by_cases hp : dist (p : ParabolicSpaceTime (EuclideanSpace ℝ (Fin d))).space x₀ ≤ r₃
      · have hqR : dist (q : ParabolicSpaceTime (EuclideanSpace ℝ (Fin d))).space x₀ ≤ R := by
          have := dist_triangle (q : ParabolicSpaceTime (EuclideanSpace ℝ (Fin d))).space
            (p : ParabolicSpaceTime (EuclideanSpace ℝ (Fin d))).space x₀
          rw [dist_comm _ (p : ParabolicSpaceTime (EuclideanSpace ℝ (Fin d))).space] at this
          linarith
        exact (hloc p q (by linarith) hqR hpq).trans
          (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg dist_nonneg _))
      · by_cases hq : dist (q : ParabolicSpaceTime (EuclideanSpace ℝ (Fin d))).space x₀ ≤ r₃
        · have hpR : dist (p : ParabolicSpaceTime (EuclideanSpace ℝ (Fin d))).space x₀ ≤ R :=
            (dist_triangle _ (q : ParabolicSpaceTime (EuclideanSpace ℝ (Fin d))).space x₀).trans
              (by linarith)
          exact (hloc p q hpR (by linarith) hpq).trans
            (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg dist_nonneg _))
        · rw [hsupp p (le_of_not_ge hp), hsupp q (le_of_not_ge hq), sub_self, abs_zero]
          exact mul_nonneg (le_trans hL (le_max_right _ _)) (Real.rpow_nonneg dist_nonneg _)
    · push Not at hpq
      have hsq_pos : 0 < Real.sqrt δ₀ := Real.sqrt_pos.mpr hδ₀
      have hsq_le : Real.sqrt δ₀ ≤ (dist p q) ^ (halfNN : ℝ) := by
        rw [halfNN_coe, ← Real.sqrt_eq_rpow]; exact Real.sqrt_le_sqrt hpq.le
      calc |f p - f q| ≤ |f p| + |f q| := abs_sub _ _
        _ ≤ M + M := add_le_add (hbound p) (hbound q)
        _ = (2 * M / Real.sqrt δ₀) * Real.sqrt δ₀ := by field_simp [hsq_pos.ne']; ring
        _ ≤ max (2 * M / Real.sqrt δ₀) L * (dist p q) ^ (halfNN : ℝ) :=
          mul_le_mul (le_max_left _ _) hsq_le hsq_pos.le (le_trans hL (le_max_right _ _))
  rw [HolderSpace.norm_def]
  have hnn : (nnHolderNorm halfNN (f.toBoundedContinuousFunction : _ → ℝ) : ℝ) ≤
      max (2 * M / Real.sqrt δ₀) L := by exact_mod_cast hhold.nnholderNorm_le
  linarith

/-! ### 3. Parabolic Operator Identity, Initial Trace Bound, and Local Schauder Step -/

private def evalCoordL {d : ℕ} (i : Fin d) : (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) →L[ℝ] ℝ :=
  ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i (1 : ℝ))

private def lapOpL (d : ℕ) :
    (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) →L[ℝ] ℝ :=
  ∑ i : Fin d, (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i (1 : ℝ))).comp
    (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)
      (EuclideanSpace.single i (1 : ℝ)))

private lemma variable_parabolic_operator_diag_apply {d : ℕ} {η : ℝ} (hη0 : 0 < η)
    (a₀ : HolderSpace halfNN (slab (E := EuclideanSpace ℝ (Fin d)) 0 η) ℝ)
    (u : ParabolicC2HolderSpace halfNN (EuclideanSpace ℝ (Fin d)) ℝ hη0)
    (p : slab (E := EuclideanSpace ℝ (Fin d)) 0 η) :
    euclideanParabolicOperatorL halfNN_le_one (fun i j ↦ if i = j then a₀ else 0) 0 0 u p =
    timeDerivL u p - a₀ p * ∑ i : Fin d,
      spatialSecondFDerivL u p (EuclideanSpace.single i 1) (EuclideanSpace.single i 1) := by
  rw [euclideanParabolicOperatorL_apply]
  have h1 (i : Fin d) :
      (∑ j : Fin d, (if i = j then a₀ else 0) p *
        spatialSecondFDerivL u p (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) =
      a₀ p * spatialSecondFDerivL u p
        (EuclideanSpace.single i 1) (EuclideanSpace.single i 1) := by
    rw [Finset.sum_eq_single i (fun j _ hji ↦ by simp [hji.symm]) (by simp)]; simp
  simp [h1, ← Finset.mul_sum]

private lemma variable_cutoff_pointwise_derivs {d : ℕ} {m η T r₂ r₃ : ℝ}
    (hη0 : 0 < η) (hηT : η < T) (hr₂₃ : r₂ < r₃)
    {w : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    (hw : _root_.PorousMedium.IsClassicalPressureSolOn d m T w)
    (x₀ : EuclideanSpace ℝ (Fin d))
    (g : ParabolicC2HolderSpace halfNN (EuclideanSpace ℝ (Fin d)) ℝ hη0)
    (hg_agree : ∀ p : slab (E := EuclideanSpace ℝ (Fin d)) 0 η,
      dist (p : ParabolicSpaceTime (EuclideanSpace ℝ (Fin d))).space x₀ ≤ r₃ →
        g p = w (p : ParabolicSpaceTime (EuclideanSpace ℝ (Fin d))).space
          (p : ParabolicSpaceTime (EuclideanSpace ℝ (Fin d))).time)
    (p : slab (E := EuclideanSpace ℝ (Fin d)) 0 η)
    (hp : dist (p : ParabolicSpaceTime (EuclideanSpace ℝ (Fin d))).space x₀ < r₂) :
    let x := (p : ParabolicSpaceTime (EuclideanSpace ℝ (Fin d))).space
    let t := (p : ParabolicSpaceTime (EuclideanSpace ℝ (Fin d))).time
    g p = w x t ∧
    timeDerivL g p = w x t * Δ (fun y ↦ w y t) x +
      (m - 1)⁻¹ * _root_.PorousMedium.gradNormSq (fun y ↦ w y t) x ∧
    (∑ i : Fin d,
      spatialSecondFDerivL g p (EuclideanSpace.single i 1) (EuclideanSpace.single i 1)) =
      Δ (fun y ↦ w y t) x ∧
    (∑ i : Fin d, (spatialFDerivL g p (EuclideanSpace.single i 1)) ^ 2) =
      _root_.PorousMedium.gradNormSq (fun y ↦ w y t) x := by
  dsimp only
  let x := (p : ParabolicSpaceTime (EuclideanSpace ℝ (Fin d))).space
  let t := slabTime p
  have hp_eq : slabMk x t = p := slabMk_space_slabTime p
  have ht_coe : (t : ℝ) = (p : ParabolicSpaceTime (EuclideanSpace ℝ (Fin d))).time := by
    rw [← hp_eq, time_slabMk]
  have hp3 : dist x x₀ < r₃ := hp.trans hr₂₃
  have hg_p : g p = w x t := by
    rw [← hp_eq]
    simpa [space_slabMk, time_slabMk] using hg_agree (slabMk x t) (by rw [space_slabMk]; linarith)
  have hDu_ev : (fun y : EuclideanSpace ℝ (Fin d) ↦ spatialFDerivL g (slabMk y t)) =ᶠ[𝓝 x]
      fderiv ℝ (fun y : EuclideanSpace ℝ (Fin d) ↦ w y t) := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hp3] with y hy
    have hev_y : (fun z : EuclideanSpace ℝ (Fin d) ↦ g (slabMk z t)) =ᶠ[𝓝 y]
        (fun z : EuclideanSpace ℝ (Fin d) ↦ w z t) := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hy] with z hz
      simpa [space_slabMk, time_slabMk] using
        hg_agree (slabMk z t) (by rw [space_slabMk]; exact hz.le)
    rw [← (g.hasSpatialFDerivAt t y).fderiv, hev_y.fderiv_eq]
  have hDu_p : spatialFDerivL g p = fderiv ℝ (fun y ↦ w y t) x := by
    rw [← hp_eq]; exact hDu_ev.eq_of_nhds
  have hD2u_p : spatialSecondFDerivL g p = fderiv ℝ (fderiv ℝ (fun y ↦ w y t)) x := by
    rw [← hp_eq, ← (g.hasSpatialSecondFDerivAt t x).fderiv]; exact hDu_ev.fderiv_eq
  have hdt_p : timeDerivL g p =
      w x t * Δ (fun y ↦ w y t) x +
        (m - 1)⁻¹ * _root_.PorousMedium.gradNormSq (fun y ↦ w y t) x := by
    have h1 : HasDerivWithinAt (fun s ↦ w x s) (timeDerivL g (slabMk x t)) (Set.Icc 0 η) t :=
      (g.hasTimeDerivWithinAt x t).congr_of_mem (fun s hs ↦ by
        simp only [timeExtension_def, projIcc_of_mem hη0.le hs]; symm
        simpa [space_slabMk, time_slabMk] using
          hg_agree (slabMk x ⟨s, hs⟩) (by rw [space_slabMk]; linarith)) t.2
    have h2 := pme_pde_hasDerivWithinAt_Icc hη0 hηT hw x t
    rw [← hp_eq, ← h1.derivWithin (uniqueDiffOn_Icc hη0 t t.2),
      h2.derivWithin (uniqueDiffOn_Icc hη0 t t.2)]
  rw [← ht_coe]
  refine ⟨hg_p, hdt_p, ?_, ?_⟩
  · rw [← TauCeti.PDE.sum_diag_hessianMatrix_eq_laplacian]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [TauCeti.PDE.hessianMatrix_apply, hD2u_p]
  · rw [_root_.PorousMedium.gradNormSq_def]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [_root_.PorousMedium.pDeriv_def, hDu_p]

private lemma chi_derivs_zero_of_ge {d : ℕ} {η r₂ : ℝ} (hη0 : 0 < η) (hr₂ : 0 < r₂)
    (x₀ : EuclideanSpace ℝ (Fin d))
    (χ : ParabolicC2HolderSpace halfNN (EuclideanSpace ℝ (Fin d)) ℝ hη0)
    (hχ_zero : ∀ p : slab (E := EuclideanSpace ℝ (Fin d)) 0 η,
      r₂ ≤ dist (p : ParabolicSpaceTime (EuclideanSpace ℝ (Fin d))).space x₀ → χ p = 0)
    (p : slab (E := EuclideanSpace ℝ (Fin d)) 0 η)
    (hp : r₂ ≤ dist (p : ParabolicSpaceTime (EuclideanSpace ℝ (Fin d))).space x₀) :
    spatialFDerivL χ p = 0 ∧ spatialSecondFDerivL χ p = 0 := by
  have hgrad_zero (q : slab (E := EuclideanSpace ℝ (Fin d)) 0 η)
      (hq : r₂ < dist (q : ParabolicSpaceTime (EuclideanSpace ℝ (Fin d))).space x₀) :
      spatialFDerivL χ q = 0 ∧ spatialSecondFDerivL χ q = 0 := by
    let y := (q : ParabolicSpaceTime (EuclideanSpace ℝ (Fin d))).space; let s := slabTime q
    have hq_eq : slabMk y s = q := slabMk_space_slabTime q
    have hopen : IsOpen {z : EuclideanSpace ℝ (Fin d) | r₂ < dist z x₀} :=
      isOpen_lt continuous_const (continuous_id.dist continuous_const)
    have hD1_ev : (fun z : EuclideanSpace ℝ (Fin d) ↦ spatialFDerivL χ (slabMk z s)) =ᶠ[𝓝 y]
        fun _ ↦ 0 := by
      filter_upwards [hopen.mem_nhds hq] with z hz
      have h0_ev : (fun z' ↦ χ (slabMk z' s)) =ᶠ[𝓝 z] fun _ ↦ (0 : ℝ) := by
        filter_upwards [hopen.mem_nhds hz] with z' hz'
        exact hχ_zero (slabMk z' s) (by rw [space_slabMk]; exact hz'.le)
      rw [← (χ.hasSpatialFDerivAt s z).fderiv, h0_ev.fderiv_eq, fderiv_const_apply]
    exact ⟨by rw [← hq_eq]; exact hD1_ev.eq_of_nhds, by
      rw [← hq_eq, ← (χ.hasSpatialSecondFDerivAt s y).fderiv, hD1_ev.fderiv_eq, fderiv_const_apply]⟩
  rcases lt_or_eq_of_le hp with hlt | heq
  · exact hgrad_zero p hlt
  · let x := (p : ParabolicSpaceTime (EuclideanSpace ℝ (Fin d))).space; let t := slabTime p
    have hp_eq : slabMk x t = p := slabMk_space_slabTime p
    let seq : ℕ → slab (E := EuclideanSpace ℝ (Fin d)) 0 η := fun k ↦
      slabMk (x₀ + (1 + ((k : ℝ) + 1)⁻¹) • (x - x₀)) t
    have hseq_gt (k : ℕ) :
        r₂ < dist (seq k : ParabolicSpaceTime (EuclideanSpace ℝ (Fin d))).space x₀ := by
      rw [space_slabMk, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_pos (by positivity : (0 : ℝ) < 1 + ((k : ℝ) + 1)⁻¹), ← dist_eq_norm, ← heq]
      nlinarith [show (0 : ℝ) < ((k : ℝ) + 1)⁻¹ by positivity]
    have hseq_tend : Tendsto seq atTop (𝓝 p) := by
      rw [← hp_eq, Metric.tendsto_atTop]
      have h1 : Tendsto (fun k : ℕ ↦ x₀ + (1 + ((k : ℝ) + 1)⁻¹) • (x - x₀)) atTop (𝓝 x) := by
        have hinv : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹) atTop (𝓝 (0 : ℝ)) :=
          tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        simpa using (tendsto_const_nhds (x := x₀)).add
          (((tendsto_const_nhds (x := (1 : ℝ))).add hinv).smul_const (x - x₀))
      intro ε hε; obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp h1 ε hε
      exact ⟨N, fun k hk ↦ by
        simpa only [seq, Subtype.dist_eq, ParabolicSpaceTime.dist_eq, space_slabMk, time_slabMk,
          sub_self, abs_zero, Real.sqrt_zero, add_zero] using hN k hk⟩
    have h1 : Tendsto (fun k ↦ spatialFDerivL χ (seq k)) atTop (𝓝 (spatialFDerivL χ p)) :=
      (spatialFDerivL χ).continuous.continuousAt.tendsto.comp hseq_tend
    have h2 : Tendsto (fun k ↦ spatialSecondFDerivL χ (seq k)) atTop
        (𝓝 (spatialSecondFDerivL χ p)) := by
      simpa only [Function.comp_def, HolderSpace.toBoundedContinuousFunction_apply] using
        (spatialSecondFDerivL χ).toBoundedContinuousFunction.continuous.continuousAt.tendsto.comp
          hseq_tend
    exact ⟨tendsto_nhds_unique h1
        ((funext fun k ↦ (hgrad_zero (seq k) (hseq_gt k)).1) ▸ tendsto_const_nhds),
      tendsto_nhds_unique h2
        ((funext fun k ↦ (hgrad_zero (seq k) (hseq_gt k)).2) ▸ tendsto_const_nhds)⟩

private lemma variable_parabolic_operator_prod_apply {d : ℕ} {η : ℝ} (hη0 : 0 < η)
    (a₀ : HolderSpace halfNN (slab (E := EuclideanSpace ℝ (Fin d)) 0 η) ℝ)
    (χ g : ParabolicC2HolderSpace halfNN (EuclideanSpace ℝ (Fin d)) ℝ hη0)
    (hχ_t : timeDerivL χ = 0) (p : slab (E := EuclideanSpace ℝ (Fin d)) 0 η) :
    euclideanParabolicOperatorL halfNN_le_one (fun i j ↦ if i = j then a₀ else 0) 0 0
      ((ContinuousLinearMap.mul ℝ ℝ).compParabolicC2Holder₂ halfNN_le_one χ g) p =
    χ p * (timeDerivL g p - a₀ p * ∑ i : Fin d,
      spatialSecondFDerivL g p (EuclideanSpace.single i 1) (EuclideanSpace.single i 1)) -
    a₀ p * (∑ i : Fin d,
      spatialSecondFDerivL χ p (EuclideanSpace.single i 1) (EuclideanSpace.single i 1)) * g p -
    2 * a₀ p * ∑ i : Fin d,
      spatialFDerivL χ p (EuclideanSpace.single i 1) *
        spatialFDerivL g p (EuclideanSpace.single i 1) := by
  have hχt_p : timeDerivL χ p = 0 := by rw [hχ_t]; rfl
  have hdt : timeDerivL ((ContinuousLinearMap.mul ℝ ℝ).compParabolicC2Holder₂
      halfNN_le_one χ g) p = χ p * timeDerivL g p := by
    have h := (ContinuousLinearMap.mul ℝ ℝ).timeDerivL_compParabolicC2Holder₂
      (hα := halfNN_le_one) χ g p
    simp only [ContinuousLinearMap.mul_apply', hχt_p, zero_mul, add_zero] at h; exact h
  have hd2 (i : Fin d) :
      spatialSecondFDerivL ((ContinuousLinearMap.mul ℝ ℝ).compParabolicC2Holder₂
        halfNN_le_one χ g) p (EuclideanSpace.single i 1) (EuclideanSpace.single i 1) =
      χ p * spatialSecondFDerivL g p (EuclideanSpace.single i 1) (EuclideanSpace.single i 1) +
      2 * (spatialFDerivL χ p (EuclideanSpace.single i 1) *
        spatialFDerivL g p (EuclideanSpace.single i 1)) +
      spatialSecondFDerivL χ p (EuclideanSpace.single i 1) (EuclideanSpace.single i 1) * g p := by
    have h := (ContinuousLinearMap.mul ℝ ℝ).spatialSecondFDerivL_compParabolicC2Holder₂
      (hα := halfNN_le_one) χ g p (EuclideanSpace.single i 1) (EuclideanSpace.single i 1)
    simp only [ContinuousLinearMap.mul_apply'] at h; linarith only [h]
  rw [variable_parabolic_operator_diag_apply, hdt]; simp_rw [hd2]
  simp only [mul_add, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]; ring

private lemma variable_parabolic_operator_cutoff_identity {d : ℕ} {m η T r₂ r₃ lam₀ : ℝ}
    (hη0 : 0 < η) (hηT : η < T) (hr₂ : 0 < r₂) (hr₂₃ : r₂ < r₃)
    {w : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    (hw : _root_.PorousMedium.IsClassicalPressureSolOn d m T w)
    (x₀ : EuclideanSpace ℝ (Fin d))
    (χ_ext χ g : ParabolicC2HolderSpace halfNN (EuclideanSpace ℝ (Fin d)) ℝ hη0)
    (hg_agree : ∀ p : slab (E := EuclideanSpace ℝ (Fin d)) 0 η,
      dist (p : ParabolicSpaceTime (EuclideanSpace ℝ (Fin d))).space x₀ ≤ r₃ →
        g p = w (p : ParabolicSpaceTime (EuclideanSpace ℝ (Fin d))).space
          (p : ParabolicSpaceTime (EuclideanSpace ℝ (Fin d))).time)
    (hχ_ext_one : ∀ p : slab (E := EuclideanSpace ℝ (Fin d)) 0 η,
      dist (p : ParabolicSpaceTime (EuclideanSpace ℝ (Fin d))).space x₀ ≤ r₂ → χ_ext p = 1)
    (hχ_zero : ∀ p : slab (E := EuclideanSpace ℝ (Fin d)) 0 η,
      r₂ ≤ dist (p : ParabolicSpaceTime (EuclideanSpace ℝ (Fin d))).space x₀ → χ p = 0)
    (hχ_t : timeDerivL χ = 0) :
    let mul := ContinuousLinearMap.mul ℝ ℝ
    let wLoc := mul.compHolder₂ (valueHolderL halfNN_le_one χ_ext) (valueHolderL halfNN_le_one g)
    let a₀ := wLoc + lam₀ • (HolderSpace.const 1 - valueHolderL halfNN_le_one χ_ext)
    let dwLoc := fun i : Fin d ↦
      mul.compHolder₂ (valueHolderL halfNN_le_one χ_ext)
        (HolderSpace.compLeftL (evalCoordL i) (spatialFDerivHolderL halfNN_le_one g))
    let lapχ := HolderSpace.compLeftL (lapOpL d) (spatialSecondFDerivL χ)
    let χi := fun i : Fin d ↦
      HolderSpace.compLeftL (evalCoordL i) (spatialFDerivHolderL halfNN_le_one χ)
    euclideanParabolicOperatorL halfNN_le_one
      (fun i j ↦ if i = j then a₀ else 0) 0 0
      (mul.compParabolicC2Holder₂ halfNN_le_one χ g) =
    (m - 1)⁻¹ • ∑ i : Fin d, mul.compHolder₂ (valueHolderL halfNN_le_one χ)
      (mul.compHolder₂ (dwLoc i) (dwLoc i)) -
    (2 : ℝ) • ∑ i : Fin d, mul.compHolder₂ a₀ (mul.compHolder₂ (χi i) (dwLoc i)) -
    mul.compHolder₂ a₀ (mul.compHolder₂ lapχ wLoc) := by
  intro mul wLoc a₀ dwLoc lapχ χi; ext p
  have hlhs := variable_parabolic_operator_prod_apply hη0 a₀ χ g hχ_t p
  have hr1 : ((m - 1)⁻¹ • ∑ i : Fin d, mul.compHolder₂ (valueHolderL halfNN_le_one χ)
      (mul.compHolder₂ (dwLoc i) (dwLoc i))) p =
      (m - 1)⁻¹ * χ p * (χ_ext p) ^ 2 *
        ∑ i : Fin d, (spatialFDerivL g p (EuclideanSpace.single i 1)) ^ 2 := by
    simp only [HolderSpace.smul_apply, HolderSpace.sum_apply, ContinuousLinearMap.compHolder₂_apply,
      valueHolderL_apply, ContinuousLinearMap.mul_apply', smul_eq_mul, mul, dwLoc,
      HolderSpace.compLeftL_apply, spatialFDerivHolderL_apply, evalCoordL,
      ContinuousLinearMap.apply_apply]
    simp_rw [show ∀ i : Fin d, χ p * (χ_ext p * spatialFDerivL g p (EuclideanSpace.single i 1) *
        (χ_ext p * spatialFDerivL g p (EuclideanSpace.single i 1))) =
        (χ p * (χ_ext p) ^ 2) * (spatialFDerivL g p (EuclideanSpace.single i 1)) ^ 2 from
      fun _ ↦ by ring, ← Finset.mul_sum]; ring
  have hr2 : ((2 : ℝ) • ∑ i : Fin d, mul.compHolder₂ a₀ (mul.compHolder₂ (χi i) (dwLoc i))) p =
      2 * a₀ p * χ_ext p * ∑ i : Fin d,
        spatialFDerivL χ p (EuclideanSpace.single i 1) *
          spatialFDerivL g p (EuclideanSpace.single i 1) := by
    simp only [HolderSpace.smul_apply, HolderSpace.sum_apply, ContinuousLinearMap.compHolder₂_apply,
      valueHolderL_apply, ContinuousLinearMap.mul_apply', smul_eq_mul, mul, χi, dwLoc,
      HolderSpace.compLeftL_apply, spatialFDerivHolderL_apply, evalCoordL,
      ContinuousLinearMap.apply_apply]
    simp_rw [show ∀ i : Fin d, a₀ p * (spatialFDerivL χ p (EuclideanSpace.single i 1) *
        (χ_ext p * spatialFDerivL g p (EuclideanSpace.single i 1))) =
        (a₀ p * χ_ext p) * (spatialFDerivL χ p (EuclideanSpace.single i 1) *
          spatialFDerivL g p (EuclideanSpace.single i 1)) from fun _ ↦ by ring,
      ← Finset.mul_sum]; ring
  have hr3 : (mul.compHolder₂ a₀ (mul.compHolder₂ lapχ wLoc)) p =
      a₀ p * (∑ i : Fin d,
        spatialSecondFDerivL χ p (EuclideanSpace.single i 1) (EuclideanSpace.single i 1)) *
        (χ_ext p * g p) := by
    simp only [ContinuousLinearMap.compHolder₂_apply, valueHolderL_apply,
      ContinuousLinearMap.mul_apply', mul, lapχ, wLoc, HolderSpace.compLeftL_apply, lapOpL,
      FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.apply_apply]; ring
  rw [hlhs, HolderSpace.sub_apply, HolderSpace.sub_apply, hr1, hr2, hr3]
  by_cases hp : dist (p : ParabolicSpaceTime (EuclideanSpace ℝ (Fin d))).space x₀ < r₂
  · have hχ_ext1 : χ_ext p = 1 := hχ_ext_one p hp.le
    obtain ⟨hg_p, hdt_p, hlap_g, hgrad_g⟩ :=
      variable_cutoff_pointwise_derivs hη0 hηT hr₂₃ hw x₀ g hg_agree p hp
    have ha₀_p : a₀ p = w (p : ParabolicSpaceTime (EuclideanSpace ℝ (Fin d))).space
        (p : ParabolicSpaceTime (EuclideanSpace ℝ (Fin d))).time := by
      simp [a₀, wLoc, mul, hχ_ext1, hg_p]
    have hgoal (c wv lv gv s1 s2 gp : ℝ) :
        c * (wv * lv + (m - 1)⁻¹ * gv - wv * lv) - wv * s2 * gp - 2 * wv * s1 =
        (m - 1)⁻¹ * c * 1 ^ 2 * gv - 2 * wv * 1 * s1 - wv * s2 * (1 * gp) := by ring
    rw [hχ_ext1, ha₀_p, hdt_p, hlap_g, hgrad_g]; exact hgoal _ _ _ _ _ _ _
  · push Not at hp
    have hD_p := chi_derivs_zero_of_ge hη0 hr₂ x₀ χ hχ_zero p hp
    have hs1 : ∑ i : Fin d, spatialFDerivL χ p (EuclideanSpace.single i 1) *
        spatialFDerivL g p (EuclideanSpace.single i 1) = 0 := by
      rw [hD_p.1]; simp only [_root_.zero_apply, zero_mul, Finset.sum_const_zero]
    have hs2 : ∑ i : Fin d, spatialSecondFDerivL χ p (EuclideanSpace.single i 1)
        (EuclideanSpace.single i 1) = 0 := by
      rw [hD_p.2]; simp only [_root_.zero_apply, Finset.sum_const_zero]
    rw [hχ_zero p hp, hs1, hs2]; simp only [zero_mul, mul_zero, sub_self]

private lemma abs_mul_sub_mul_le {a₁ a₂ b₁ b₂ A₁ Ad B₂ Bd : ℝ} (ha1 : |a₁| ≤ A₁)
    (had : |a₁ - a₂| ≤ Ad) (hb2 : |b₂| ≤ B₂) (hbd : |b₁ - b₂| ≤ Bd) (hA1 : 0 ≤ A₁) (hAd : 0 ≤ Ad) :
    |a₁ * b₁ - a₂ * b₂| ≤ Ad * B₂ + A₁ * Bd := by
  rw [show a₁ * b₁ - a₂ * b₂ = (a₁ - a₂) * b₂ + a₁ * (b₁ - b₂) by ring]
  refine (abs_add_le _ _).trans ?_; rw [abs_mul, abs_mul]
  exact add_le_add (mul_le_mul had hb2 (abs_nonneg _) hAd) (mul_le_mul ha1 hbd (abs_nonneg _) hA1)

private lemma wLoc_holder_norm_le {d : ℕ} {η r₃ R δ₀ lam₀ M₀ M₁ M_t : ℝ}
    (hδ₀ : 0 < δ₀) (hδ₀1 : δ₀ ≤ 1) (hr₃δ : r₃ + δ₀ ≤ R)
    (hlam₀_pos : 0 < lam₀) (hM₀_nn : 0 ≤ M₀) (hM₁_nn : 0 ≤ M₁) (hMt_nn : 0 ≤ M_t)
    (hη0 : 0 < η) (x₀ : EuclideanSpace ℝ (Fin d))
    (χ_ext : ParabolicC2HolderSpace halfNN (EuclideanSpace ℝ (Fin d)) ℝ hη0)
    (hχ_ext_01 : ∀ p : slab (E := EuclideanSpace ℝ (Fin d)) 0 η, 0 ≤ χ_ext p ∧ χ_ext p ≤ 1)
    (hχ_ext_zero : ∀ p : slab (E := EuclideanSpace ℝ (Fin d)) 0 η,
      r₃ ≤ dist (p : ParabolicSpaceTime (EuclideanSpace ℝ (Fin d))).space x₀ → χ_ext p = 0)
    (w : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (hw_bnd : ∀ x ∈ Metric.closedBall x₀ R, ∀ t ∈ Set.Icc 0 η, lam₀ ≤ w x t ∧ w x t ≤ M₀)
    (hw_cd : ∀ t ∈ Set.Icc 0 η, ContDiff ℝ 2 (fun y ↦ w y t))
    (hw_D1 : ∀ t ∈ Set.Icc 0 η, ∀ y ∈ Metric.closedBall x₀ R, ‖fderiv ℝ (fun z ↦ w z t) y‖ ≤ M₁)
    (hw_tlip : ∀ y ∈ Metric.closedBall x₀ R, ∀ s ∈ Set.Icc 0 η, ∀ t ∈ Set.Icc 0 η,
      |w y t - w y s| ≤ M_t * |t - s|)
    (wLoc : HolderSpace halfNN (slab (E := EuclideanSpace ℝ (Fin d)) 0 η) ℝ)
    (hwLoc_eq : ∀ p : slab (E := EuclideanSpace ℝ (Fin d)) 0 η,
      wLoc p = χ_ext p * w (p : ParabolicSpaceTime (EuclideanSpace ℝ (Fin d))).space
        (p : ParabolicSpaceTime (EuclideanSpace ℝ (Fin d))).time) :
    let Hχ_ext : ℝ := ‖valueHolderL halfNN_le_one χ_ext‖
    ‖wLoc‖ ≤ M₀ + max (2 * M₀ / Real.sqrt δ₀) (Hχ_ext * M₀ + M₁ + M_t) := by
  intro Hχ_ext; have hHχ_ext_nn : 0 ≤ Hχ_ext := norm_nonneg _
  have hχ_ext_diff (p q) : |χ_ext p - χ_ext q| ≤ Hχ_ext * (dist p q) ^ (halfNN : ℝ) := by
    simpa [Real.dist_eq, Hχ_ext] using
      ((valueHolderL halfNN_le_one χ_ext).holderWith_nnnorm).dist_le p q
  refine holderSpace_norm_le_of_local_bound hδ₀ hr₃δ hM₀_nn (by positivity) wLoc x₀
    (fun p hp ↦ by rw [hwLoc_eq, hχ_ext_zero p hp, zero_mul]) (fun p ↦ ?_) (fun p q hp hq hpq ↦ ?_)
  · rw [hwLoc_eq]
    by_cases h2 : dist (p : ParabolicSpaceTime (EuclideanSpace ℝ (Fin d))).space x₀ ≤ r₃
    · have hwb := hw_bnd _ (by rw [Metric.mem_closedBall]; linarith) _ (mem_slab.mp p.2)
      rw [abs_mul, abs_of_nonneg (hχ_ext_01 p).1, abs_of_nonneg (hlam₀_pos.le.trans hwb.1)]
      nlinarith only [hwb.1, hwb.2, hlam₀_pos, (hχ_ext_01 p).1, (hχ_ext_01 p).2]
    · rw [hχ_ext_zero p (by linarith), zero_mul, abs_zero]; exact hM₀_nn
  · rw [hwLoc_eq, hwLoc_eq]
    let xp := (p : ParabolicSpaceTime (EuclideanSpace ℝ (Fin d))).space
    let xq := (q : ParabolicSpaceTime (EuclideanSpace ℝ (Fin d))).space
    let tp := (p : ParabolicSpaceTime (EuclideanSpace ℝ (Fin d))).time
    let tq := (q : ParabolicSpaceTime (EuclideanSpace ℝ (Fin d))).time
    have htp : tp ∈ Set.Icc 0 η := mem_slab.mp p.2; have htq : tq ∈ Set.Icc 0 η := mem_slab.mp q.2
    have hwb_q := hw_bnd xq (Metric.mem_closedBall.mpr hq) tq htq
    have hpq1 : dist p q ≤ 1 := hpq.trans hδ₀1
    have hd_le_rpow : dist p q ≤ (dist p q) ^ (halfNN : ℝ) := by
      simpa using Real.rpow_le_rpow_of_exponent_ge' dist_nonneg hpq1 halfNN_pos.le halfNN_le_one
    have hwx_diff : |w xp tp - w xq tp| ≤ M₁ * dist xp xq := by
      simpa [Real.norm_eq_abs, dist_eq_norm] using Convex.norm_image_sub_le_of_norm_fderiv_le
        (f := fun y ↦ w y tp) (s := Metric.closedBall x₀ R) (C := M₁)
        (fun y _ ↦ (hw_cd tp htp).differentiable (by norm_num) y) (fun y hy ↦ hw_D1 tp htp y hy)
        (convex_closedBall x₀ R) (Metric.mem_closedBall.mpr hq) (Metric.mem_closedBall.mpr hp)
    have hw_diff : |w xp tp - w xq tq| ≤ (M₁ + M_t) * (dist p q) ^ (halfNN : ℝ) := by
      have h1 := abs_sub_le (w xp tp) (w xq tp) (w xq tq)
      have h2 := hw_tlip xq (Metric.mem_closedBall.mpr hq) tq htq tp htp
      have hsp : dist xp xq ≤ dist p q := dist_space_le _ _
      have hdt : |tp - tq| ≤ dist p q := abs_time_sub_le_dist_of_dist_le_one _ _ hpq1
      nlinarith only [h1, hwx_diff, h2, hsp, hdt, hM₁_nn, hMt_nn, hd_le_rpow]
    have hχp : |χ_ext p| ≤ 1 := by rw [abs_of_nonneg (hχ_ext_01 p).1]; exact (hχ_ext_01 p).2
    have hwq : |w xq tq| ≤ M₀ := by rw [abs_of_nonneg (hlam₀_pos.le.trans hwb_q.1)]; exact hwb_q.2
    exact (abs_mul_sub_mul_le hχp (hχ_ext_diff p q) hwq hw_diff zero_le_one
      (by positivity)).trans_eq (by ring)

private lemma dwLoc_holder_norm_le {d : ℕ} {η r₃ R δ₀ M₁ M₂ M_t : ℝ}
    (hδ₀ : 0 < δ₀) (hδ₀1 : δ₀ ≤ 1) (hr₃δ : r₃ + δ₀ ≤ R)
    (hM₁_nn : 0 ≤ M₁) (hM₂_nn : 0 ≤ M₂) (hMt_nn : 0 ≤ M_t)
    (hη0 : 0 < η) (x₀ : EuclideanSpace ℝ (Fin d))
    (χ_ext : ParabolicC2HolderSpace halfNN (EuclideanSpace ℝ (Fin d)) ℝ hη0)
    (hχ_ext_01 : ∀ p : slab (E := EuclideanSpace ℝ (Fin d)) 0 η, 0 ≤ χ_ext p ∧ χ_ext p ≤ 1)
    (hχ_ext_zero : ∀ p : slab (E := EuclideanSpace ℝ (Fin d)) 0 η,
      r₃ ≤ dist (p : ParabolicSpaceTime (EuclideanSpace ℝ (Fin d))).space x₀ → χ_ext p = 0)
    (w : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (hw_cd : ∀ t ∈ Set.Icc 0 η, ContDiff ℝ 2 (fun y ↦ w y t))
    (hw_D1 : ∀ t ∈ Set.Icc 0 η, ∀ y ∈ Metric.closedBall x₀ R, ‖fderiv ℝ (fun z ↦ w z t) y‖ ≤ M₁)
    (hw_D2 : ∀ t ∈ Set.Icc 0 η, ∀ y ∈ Metric.closedBall x₀ R,
      ‖fderiv ℝ (fderiv ℝ (fun z ↦ w z t)) y‖ ≤ M₂)
    (hw_tlip : ∀ y ∈ Metric.closedBall x₀ R, ∀ s ∈ Set.Icc 0 η, ∀ t ∈ Set.Icc 0 η,
      |w y t - w y s| ≤ M_t * |t - s|)
    (i : Fin d) (dwLoc_i : HolderSpace halfNN (slab (E := EuclideanSpace ℝ (Fin d)) 0 η) ℝ)
    (hdwLoc_eq : ∀ p : slab (E := EuclideanSpace ℝ (Fin d)) 0 η,
      dwLoc_i p = χ_ext p *
        fderiv ℝ (fun y ↦ w y (p : ParabolicSpaceTime (EuclideanSpace ℝ (Fin d))).time)
          (p : ParabolicSpaceTime (EuclideanSpace ℝ (Fin d))).space
          (EuclideanSpace.single i 1)) :
    let Hχ_ext : ℝ := ‖valueHolderL halfNN_le_one χ_ext‖
    ‖dwLoc_i‖ ≤ M₁ + max (2 * M₁ / Real.sqrt δ₀) (Hχ_ext * M₁ + M₂ + 2 * (M_t + M₂)) := by
  let Hχ_ext : ℝ := ‖valueHolderL halfNN_le_one χ_ext‖
  have hHχ_ext_nn : 0 ≤ Hχ_ext := norm_nonneg _
  have hχ_ext_diff : ∀ p q : slab (E := EuclideanSpace ℝ (Fin d)) 0 η,
      |χ_ext p - χ_ext q| ≤ Hχ_ext * (dist p q) ^ (halfNN : ℝ) := fun p q ↦ by
    simpa [Real.dist_eq, Hχ_ext] using
      ((valueHolderL halfNN_le_one χ_ext).holderWith_nnnorm).dist_le p q
  let e : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single i 1
  have he_norm : ‖e‖ = 1 := by simp [e, PiLp.norm_single]
  refine holderSpace_norm_le_of_local_bound hδ₀ hr₃δ hM₁_nn (by positivity) dwLoc_i x₀
    (fun p hp ↦ by rw [hdwLoc_eq, hχ_ext_zero p hp, zero_mul]) (fun p ↦ ?_) (fun p q hp hq hpq ↦ ?_)
  · rw [hdwLoc_eq]
    by_cases h2 : dist (p : ParabolicSpaceTime (EuclideanSpace ℝ (Fin d))).space x₀ ≤ r₃
    · have hcb : (p : ParabolicSpaceTime (EuclideanSpace ℝ (Fin d))).space ∈
          Metric.closedBall x₀ R := by rw [Metric.mem_closedBall]; linarith
      have h1 : |fderiv ℝ (fun y ↦ w y (p : ParabolicSpaceTime (EuclideanSpace ℝ (Fin d))).time)
          (p : ParabolicSpaceTime (EuclideanSpace ℝ (Fin d))).space e| ≤ M₁ := by
        refine le_trans ?_ (hw_D1 _ (mem_slab.mp p.2) _ hcb)
        simpa [Real.norm_eq_abs, he_norm] using ContinuousLinearMap.le_opNorm
          (fderiv ℝ (fun y ↦ w y (p : ParabolicSpaceTime (EuclideanSpace ℝ (Fin d))).time)
            (p : ParabolicSpaceTime (EuclideanSpace ℝ (Fin d))).space) e
      rw [abs_mul, abs_of_nonneg (hχ_ext_01 p).1]
      exact (mul_le_mul_of_nonneg_right (hχ_ext_01 p).2 (abs_nonneg _)).trans (by linarith)
    · rw [hχ_ext_zero p (by linarith), zero_mul, abs_zero]; exact hM₁_nn
  · rw [hdwLoc_eq, hdwLoc_eq]
    let xp := (p : ParabolicSpaceTime (EuclideanSpace ℝ (Fin d))).space
    let xq := (q : ParabolicSpaceTime (EuclideanSpace ℝ (Fin d))).space
    let tp := (p : ParabolicSpaceTime (EuclideanSpace ℝ (Fin d))).time
    let tq := (q : ParabolicSpaceTime (EuclideanSpace ℝ (Fin d))).time
    have htp : tp ∈ Set.Icc 0 η := mem_slab.mp p.2; have htq : tq ∈ Set.Icc 0 η := mem_slab.mp q.2
    have hpq1 : dist p q ≤ 1 := hpq.trans hδ₀1
    have hd_le_rpow : dist p q ≤ (dist p q) ^ (halfNN : ℝ) := by
      simpa using Real.rpow_le_rpow_of_exponent_ge' dist_nonneg hpq1 halfNN_pos.le halfNN_le_one
    have hD_q_le : |fderiv ℝ (fun y ↦ w y tq) xq e| ≤ M₁ :=
      le_trans (by simpa [Real.norm_eq_abs, he_norm] using
        ContinuousLinearMap.le_opNorm (fderiv ℝ (fun y ↦ w y tq) xq) e)
        (hw_D1 tq htq xq (Metric.mem_closedBall.mpr hq))
    by_cases hp2 : dist xp x₀ ≤ r₃
    · have hdx : |fderiv ℝ (fun y ↦ w y tq) xp e - fderiv ℝ (fun y ↦ w y tq) xq e| ≤
          M₂ * dist xp xq := by
        have hseg := Convex.norm_image_sub_le_of_norm_fderiv_le
          (f := fderiv ℝ (fun y ↦ w y tq)) (s := Metric.closedBall x₀ R) (C := M₂)
          (fun y _ ↦ ((hw_cd tq htq).fderiv_right (m := 1) (by norm_num)).differentiable
            (by norm_num) y) (fun y hy ↦ hw_D2 tq htq y hy) (convex_closedBall x₀ R)
          (Metric.mem_closedBall.mpr hq) (Metric.mem_closedBall.mpr hp)
        exact le_trans (by simpa [_root_.sub_apply, Real.norm_eq_abs, he_norm] using
          ContinuousLinearMap.le_opNorm (fderiv ℝ (fun y ↦ w y tq) xp -
            fderiv ℝ (fun y ↦ w y tq) xq) e) (by simpa only [dist_eq_norm] using hseg)
      have hdt := abs_pDeriv_time_sub_le (by linarith : r₃ < R) hM₂_nn hMt_nn hw_cd x₀ hw_D2
        hw_tlip i (Metric.mem_closedBall.mpr hp2) htq htp
        ((sqrt_abs_time_sub_le_dist _ _).trans (by rw [← Subtype.dist_eq]; linarith))
      have hD_diff : |fderiv ℝ (fun y ↦ w y tp) xp e - fderiv ℝ (fun y ↦ w y tq) xq e| ≤
          (M₂ + 2 * (M_t + M₂)) * (dist p q) ^ (halfNN : ℝ) := by
        have h1 := abs_sub_le (fderiv ℝ (fun y ↦ w y tp) xp e)
          (fderiv ℝ (fun y ↦ w y tq) xp e) (fderiv ℝ (fun y ↦ w y tq) xq e)
        have hsp : dist xp xq ≤ dist p q := dist_space_le _ _
        have hsq : Real.sqrt |tp - tq| ≤ dist p q := sqrt_abs_time_sub_le_dist _ _
        nlinarith only [h1, hdt, hdx, hsp, hsq, hM₂_nn, hMt_nn, hd_le_rpow]
      have hχp : |χ_ext p| ≤ 1 := by rw [abs_of_nonneg (hχ_ext_01 p).1]; exact (hχ_ext_01 p).2
      exact (abs_mul_sub_mul_le hχp (hχ_ext_diff p q) hD_q_le hD_diff zero_le_one
        (by positivity)).trans_eq (by ring)
    · have hχ_extp0 : χ_ext p = 0 := hχ_ext_zero p (by linarith)
      rw [hχ_extp0, zero_mul, zero_sub, abs_neg, abs_mul]
      have hχ_extq_le : |χ_ext q| ≤ Hχ_ext * (dist p q) ^ (halfNN : ℝ) := by
        have := hχ_ext_diff p q; rw [hχ_extp0, zero_sub, abs_neg] at this; exact this
      exact (mul_le_mul hχ_extq_le hD_q_le (abs_nonneg _) (by positivity)).trans (by
        nlinarith [Real.rpow_nonneg (dist_nonneg (x := p) (y := q)) (halfNN : ℝ)])

private lemma cutoff_rhs_holder_norm_le {d : ℕ} {m η K_a₀ K_wLoc K_dwLoc : ℝ}
    (hm : 1 < m) (hK_a₀ : 0 ≤ K_a₀) (_hK_wLoc : 0 ≤ K_wLoc) (hK_dwLoc : 0 ≤ K_dwLoc)
    (χv a₀ lapχ wLoc : HolderSpace halfNN (slab (E := EuclideanSpace ℝ (Fin d)) 0 η) ℝ)
    (χi dwLoc : Fin d → HolderSpace halfNN (slab (E := EuclideanSpace ℝ (Fin d)) 0 η) ℝ)
    (ha₀ : ‖a₀‖ ≤ K_a₀) (hwLoc : ‖wLoc‖ ≤ K_wLoc) (hdwLoc : ∀ i, ‖dwLoc i‖ ≤ K_dwLoc) :
    let mul := ContinuousLinearMap.mul ℝ ℝ
    ‖(m - 1)⁻¹ • ∑ i : Fin d, mul.compHolder₂ χv (mul.compHolder₂ (dwLoc i) (dwLoc i)) -
      (2 : ℝ) • ∑ i : Fin d, mul.compHolder₂ a₀ (mul.compHolder₂ (χi i) (dwLoc i)) -
      mul.compHolder₂ a₀ (mul.compHolder₂ lapχ wLoc)‖ ≤
    (m - 1)⁻¹ * (d : ℝ) * (2 * ‖χv‖ * (2 * K_dwLoc * K_dwLoc)) +
      2 * ∑ i : Fin d, (2 * K_a₀ * (2 * ‖χi i‖ * K_dwLoc)) +
      2 * K_a₀ * (2 * ‖lapχ‖ * K_wLoc) := by
  intro mul; have hm1_pos : 0 < m - 1 := by linarith
  have hmul_norm : ‖mul‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦
    ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun y ↦ by simp [mul]
  have hmul_le (f g : HolderSpace halfNN (slab (E := EuclideanSpace ℝ (Fin d)) 0 η) ℝ) :
      ‖mul.compHolder₂ f g‖ ≤ 2 * ‖f‖ * ‖g‖ :=
    (ContinuousLinearMap.le_opNorm₂ _ f g).trans <|
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul.norm_compHolder₂_le.trans hmul_norm) (norm_nonneg f)) (norm_nonneg g)).trans
      (by nlinarith [norm_nonneg f, norm_nonneg g])
  have ht1 : ‖(m - 1)⁻¹ • ∑ i : Fin d, mul.compHolder₂ χv (mul.compHolder₂ (dwLoc i) (dwLoc i))‖ ≤
      (m - 1)⁻¹ * (d : ℝ) * (2 * ‖χv‖ * (2 * K_dwLoc * K_dwLoc)) := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hm1_pos)]
    exact (mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦
      show ‖mul.compHolder₂ χv (mul.compHolder₂ (dwLoc i) (dwLoc i))‖ ≤
          2 * ‖χv‖ * (2 * K_dwLoc * K_dwLoc) from
        (hmul_le _ _).trans ((mul_le_mul_of_nonneg_left (hmul_le _ _) (by positivity)).trans
          (by gcongr <;> exact hdwLoc i)))) (by positivity)).trans_eq
      (by simp [Finset.sum_const, nsmul_eq_mul, mul_assoc])
  have ht2 : ‖(2 : ℝ) • ∑ i : Fin d, mul.compHolder₂ a₀ (mul.compHolder₂ (χi i) (dwLoc i))‖ ≤
      2 * ∑ i : Fin d, (2 * K_a₀ * (2 * ‖χi i‖ * K_dwLoc)) := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦
      (hmul_le _ _).trans ((mul_le_mul_of_nonneg_left (hmul_le _ _) (by positivity)).trans
        (by gcongr; exact hdwLoc i)))) (by norm_num)
  have ht3 : ‖mul.compHolder₂ a₀ (mul.compHolder₂ lapχ wLoc)‖ ≤
      2 * K_a₀ * (2 * ‖lapχ‖ * K_wLoc) :=
    (hmul_le _ _).trans <|
      (mul_le_mul_of_nonneg_left (hmul_le _ _) (by positivity)).trans (by gcongr)
  exact (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add ht1 ht2)) ht3)

private lemma clm_abs_apply_le {d : ℕ} (L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)
    (v : EuclideanSpace ℝ (Fin d)) {C : ℝ} (hC : ‖L‖ ≤ C) : |L v| ≤ C * ‖v‖ :=
  le_trans (by simpa [Real.norm_eq_abs] using L.le_opNorm v)
    (mul_le_mul_of_nonneg_right hC (norm_nonneg v))

private lemma clm2_abs_apply_le {d : ℕ}
    (B : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)
    (u v : EuclideanSpace ℝ (Fin d)) {C : ℝ} (hC : ‖B‖ ≤ C) : |B u v| ≤ C * ‖u‖ * ‖v‖ :=
  le_trans (by simpa [Real.norm_eq_abs] using B.le_opNorm₂ u v)
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC (norm_nonneg u)) (norm_nonneg v))

private lemma holderSpace_norm_apply_le {d : ℕ} {η : ℝ} {Y : Type} [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] (H : HolderSpace halfNN (slab (E := EuclideanSpace ℝ (Fin d)) 0 η) Y)
    (p : slab (E := EuclideanSpace ℝ (Fin d)) 0 η) : ‖H p‖ ≤ ‖H‖ := by
  simpa [HolderSpace.toBoundedContinuousFunction_apply] using
    (H.toBoundedContinuousFunction.norm_coe_le_norm p).trans
      (HolderSpace.norm_toBoundedContinuousFunction_le H)

private lemma mul_spatialSecondFDerivL_apply {d : ℕ} {η : ℝ} (hη0 : 0 < η)
    (χ g : ParabolicC2HolderSpace halfNN (EuclideanSpace ℝ (Fin d)) ℝ hη0)
    (p : slab (E := EuclideanSpace ℝ (Fin d)) 0 η) (h k : EuclideanSpace ℝ (Fin d)) :
    spatialSecondFDerivL ((ContinuousLinearMap.mul ℝ ℝ).compParabolicC2Holder₂
      halfNN_le_one χ g) p h k =
    (χ p * spatialSecondFDerivL g p h k + spatialFDerivL χ p h * spatialFDerivL g p k) +
    (spatialFDerivL χ p k * spatialFDerivL g p h + spatialSecondFDerivL χ p h k * g p) := by
  simpa only [ContinuousLinearMap.mul_apply'] using
    (ContinuousLinearMap.mul ℝ ℝ).spatialSecondFDerivL_compParabolicC2Holder₂
      (hα := halfNN_le_one) χ g p h k

private lemma product_second_fderiv_diff_le {d : ℕ}
    {a₀ a₁ b₀ b₁ C₀ C₁ C₂ M₀ M₁ M₂ D₀ D₁ D₂ dH : ℝ}
    {da₀ da₁ db₀ db₁ : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ}
    {d2a₀ d2a₁ d2b₀ d2b₁ : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ}
    (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hdH : 0 ≤ dH)
    (ha0 : |a₀| ≤ C₀) (had : |a₀ - a₁| ≤ C₀ * dH) (hda0 : ‖da₀‖ ≤ C₁) (hdad : ‖da₀ - da₁‖ ≤ C₁ * dH)
    (hd2a0 : ‖d2a₀‖ ≤ C₂) (hd2ad : ‖d2a₀ - d2a₁‖ ≤ C₂ * dH) (hb1 : |b₁| ≤ M₀)
    (hbd : |b₀ - b₁| ≤ D₀ * dH) (hdb1 : ‖db₁‖ ≤ M₁) (hdbd : ‖db₀ - db₁‖ ≤ D₁ * dH)
    (hd2b1 : ‖d2b₁‖ ≤ M₂) (hd2bd : ‖d2b₀ - d2b₁‖ ≤ D₂ * dH) (h k : EuclideanSpace ℝ (Fin d)) :
    |((a₀ * d2b₀ h k + da₀ h * db₀ k) + (da₀ k * db₀ h + d2a₀ h k * b₀)) -
     ((a₁ * d2b₁ h k + da₁ h * db₁ k) + (da₁ k * db₁ h + d2a₁ h k * b₁))| ≤
    (C₀ * (M₂ + D₂) + 2 * C₁ * (M₁ + D₁) + C₂ * (M₀ + D₀)) * dH * ‖h‖ * ‖k‖ := by
  have ht1 := abs_mul_sub_mul_le ha0 had (clm2_abs_apply_le _ h k hd2b1)
    (by simpa [_root_.sub_apply] using clm2_abs_apply_le (d2b₀ - d2b₁) h k hd2bd)
    hC₀ (by positivity)
  have ht2 (u v : EuclideanSpace ℝ (Fin d)) :
      |da₀ u * db₀ v - da₁ u * db₁ v| ≤
      C₁ * dH * ‖u‖ * (M₁ * ‖v‖) + C₁ * ‖u‖ * (D₁ * dH * ‖v‖) :=
    abs_mul_sub_mul_le (clm_abs_apply_le _ u hda0)
      (by simpa [_root_.sub_apply] using clm_abs_apply_le (da₀ - da₁) u hdad)
      (clm_abs_apply_le _ v hdb1)
      (by simpa [_root_.sub_apply] using clm_abs_apply_le (db₀ - db₁) v hdbd)
      (by positivity) (by positivity)
  have ht4 := abs_mul_sub_mul_le (clm2_abs_apply_le _ h k hd2a0)
    (by simpa [_root_.sub_apply] using clm2_abs_apply_le (d2a₀ - d2a₁) h k hd2ad) hb1 hbd
    (by positivity) (by positivity)
  rw [show ((a₀ * d2b₀ h k + da₀ h * db₀ k) + (da₀ k * db₀ h + d2a₀ h k * b₀)) -
      ((a₁ * d2b₁ h k + da₁ h * db₁ k) + (da₁ k * db₁ h + d2a₁ h k * b₁)) =
      ((a₀ * d2b₀ h k - a₁ * d2b₁ h k) + (da₀ h * db₀ k - da₁ h * db₁ k)) +
      ((da₀ k * db₀ h - da₁ k * db₁ h) + (d2a₀ h k * b₀ - d2a₁ h k * b₁)) by ring]
  refine ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) (abs_add_le _ _))).trans ?_
  have h2a := ht2 h k; have h2b := ht2 k h
  have hsum : C₀ * dH * (M₂ * ‖h‖ * ‖k‖) + C₀ * (D₂ * dH * ‖h‖ * ‖k‖) +
      (C₁ * dH * ‖h‖ * (M₁ * ‖k‖) + C₁ * ‖h‖ * (D₁ * dH * ‖k‖)) +
      (C₁ * dH * ‖k‖ * (M₁ * ‖h‖) + C₁ * ‖k‖ * (D₁ * dH * ‖h‖)) +
      (C₂ * dH * ‖h‖ * ‖k‖ * M₀ + C₂ * ‖h‖ * ‖k‖ * (D₀ * dH)) =
      (C₀ * (M₂ + D₂) + 2 * C₁ * (M₁ + D₁) + C₂ * (M₀ + D₀)) * dH * ‖h‖ * ‖k‖ := by ring
  linarith only [ht1, h2a, h2b, ht4, hsum]

private lemma spatialTrace_cutoff_deriv_le {d : ℕ} {η r₂ r₃ R C₀χ C₁χ C₂χ M_init M₁ M₂ : ℝ}
    (hη0 : 0 < η) (hr₂₃ : r₂ ≤ r₃) (hr₃R : r₃ < R)
    (hC₀ : 0 ≤ C₀χ) (hC₁ : 0 ≤ C₁χ) (hC₂ : 0 ≤ C₂χ) (hMi : 0 ≤ M_init) (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂)
    (x₀ : EuclideanSpace ℝ (Fin d))
    (χ g_w : ParabolicC2HolderSpace halfNN (EuclideanSpace ℝ (Fin d)) ℝ hη0)
    (hχ0_le : ∀ p, |χ p| ≤ C₀χ) (hχ1_le : ∀ p, ‖spatialFDerivL χ p‖ ≤ C₁χ)
    (hχ2_le : ∀ p, ‖spatialSecondFDerivL χ p‖ ≤ C₂χ)
    {w : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    (hg_loc : ∀ x, dist x x₀ < r₃ → g_w (slabMk x ⟨0, left_mem_Icc.2 hη0.le⟩) = w x 0 ∧
      spatialFDerivL g_w (slabMk x ⟨0, left_mem_Icc.2 hη0.le⟩) = fderiv ℝ (fun y ↦ w y 0) x ∧
      spatialSecondFDerivL g_w (slabMk x ⟨0, left_mem_Icc.2 hη0.le⟩) =
        fderiv ℝ (fderiv ℝ (fun y ↦ w y 0)) x)
    (hu_zero : ∀ x, r₂ ≤ dist x x₀ →
      ((ContinuousLinearMap.mul ℝ ℝ).compParabolicC2Holder₂ halfNN_le_one χ g_w)
        (slabMk x ⟨0, left_mem_Icc.2 hη0.le⟩) = 0 ∧
      spatialFDerivL ((ContinuousLinearMap.mul ℝ ℝ).compParabolicC2Holder₂ halfNN_le_one χ g_w)
        (slabMk x ⟨0, left_mem_Icc.2 hη0.le⟩) = 0 ∧
      spatialSecondFDerivL ((ContinuousLinearMap.mul ℝ ℝ).compParabolicC2Holder₂
        halfNN_le_one χ g_w) (slabMk x ⟨0, left_mem_Icc.2 hη0.le⟩) = 0)
    (h2_eq : ∀ x, continuousMultilinearCurryFin2 ℝ (EuclideanSpace ℝ (Fin d)) ℝ
      (iteratedFDeriv ℝ 2 (⇑(((ContinuousLinearMap.mul ℝ ℝ).compParabolicC2Holder₂
        halfNN_le_one χ g_w).spatialTrace ⟨0, left_mem_Icc.2 hη0.le⟩)) x) =
      spatialSecondFDerivL ((ContinuousLinearMap.mul ℝ ℝ).compParabolicC2Holder₂
        halfNN_le_one χ g_w) (slabMk x ⟨0, left_mem_Icc.2 hη0.le⟩))
    (hw0_val : ∀ x ∈ Metric.closedBall x₀ R, |w x 0| ≤ M_init)
    (hw0_D1 : ∀ x ∈ Metric.closedBall x₀ R, ‖fderiv ℝ (fun y ↦ w y 0) x‖ ≤ M₁)
    (hw0_D2 : ∀ x ∈ Metric.closedBall x₀ R, ‖fderiv ℝ (fderiv ℝ (fun y ↦ w y 0)) x‖ ≤ M₂)
    (i : ℕ) (hi : i ≤ 2) (x : EuclideanSpace ℝ (Fin d)) :
    ‖iteratedFDeriv ℝ i (⇑(((ContinuousLinearMap.mul ℝ ℝ).compParabolicC2Holder₂
      halfNN_le_one χ g_w).spatialTrace ⟨0, left_mem_Icc.2 hη0.le⟩)) x‖ ≤
    C₀χ * (M_init + M₁ + M₂) + C₁χ * (M_init + 2 * M₁) + C₂χ * M_init := by
  let u := (ContinuousLinearMap.mul ℝ ℝ).compParabolicC2Holder₂ halfNN_le_one χ g_w
  let t₀ : Set.Icc (0 : ℝ) η := ⟨0, left_mem_Icc.2 hη0.le⟩
  let M_tr := C₀χ * (M_init + M₁ + M₂) + C₁χ * (M_init + 2 * M₁) + C₂χ * M_init
  have hMtr : 0 ≤ M_tr := by dsimp [M_tr]; positivity
  by_cases hx : dist x x₀ < r₂
  · have hxR : x ∈ Metric.closedBall x₀ R := by rw [Metric.mem_closedBall]; linarith
    obtain ⟨hg0, hg1, hg2⟩ := hg_loc x (by linarith); let p := slabMk x t₀
    interval_cases i
    · rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs, spatialTrace_apply]
      simp only [ContinuousLinearMap.compParabolicC2Holder₂_apply, ContinuousLinearMap.mul_apply']
      rw [hg0, abs_mul]
      exact (mul_le_mul (hχ0_le p) (hw0_val x hxR) (abs_nonneg _) hC₀).trans
        (by nlinarith only [hC₀, hC₁, hC₂, hMi, hM₁, hM₂])
    · rw [norm_iteratedFDeriv_one, fderiv_spatialTrace]
      refine ContinuousLinearMap.opNorm_le_bound _ hMtr fun h ↦ ?_
      have h1 := (ContinuousLinearMap.mul ℝ ℝ).spatialFDerivL_compParabolicC2Holder₂
        (hα := halfNN_le_one) χ g_w p h
      simp only [ContinuousLinearMap.mul_apply'] at h1
      rw [h1, Real.norm_eq_abs]; dsimp only [p]; rw [hg0, hg1]
      refine (abs_add_le _ _).trans ?_; rw [abs_mul, abs_mul]
      have ha := mul_le_mul (hχ0_le p) (clm_abs_apply_le _ h (hw0_D1 x hxR)) (abs_nonneg _) hC₀
      have hb := mul_le_mul (clm_abs_apply_le _ h (hχ1_le p)) (hw0_val x hxR) (abs_nonneg _)
        (by positivity)
      have hle : C₀χ * M₁ + C₁χ * M_init ≤ M_tr := by
        dsimp [M_tr]; nlinarith only [hC₀, hC₁, hC₂, hMi, hM₁, hM₂]
      nlinarith only [ha, hb, hle, norm_nonneg h]
    · rw [← (continuousMultilinearCurryFin2 ℝ (EuclideanSpace ℝ (Fin d)) ℝ).norm_map, h2_eq x]
      refine ContinuousLinearMap.opNorm_le_bound _ hMtr fun h ↦
        ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun k ↦ ?_
      rw [Real.norm_eq_abs, mul_spatialSecondFDerivL_apply, hg0, hg1, hg2]
      have ht1 := mul_le_mul (hχ0_le p) (clm2_abs_apply_le _ h k (hw0_D2 x hxR)) (abs_nonneg _) hC₀
      have ht2 := mul_le_mul (clm_abs_apply_le _ h (hχ1_le p))
        (clm_abs_apply_le _ k (hw0_D1 x hxR)) (abs_nonneg _) (by positivity)
      have ht3 := mul_le_mul (clm_abs_apply_le _ k (hχ1_le p))
        (clm_abs_apply_le _ h (hw0_D1 x hxR)) (abs_nonneg _) (by positivity)
      have ht4 := mul_le_mul (clm2_abs_apply_le _ h k (hχ2_le p)) (hw0_val x hxR)
        (abs_nonneg _) (by positivity)
      have hsum_le : C₀χ * M₂ + 2 * C₁χ * M₁ + C₂χ * M_init ≤ M_tr := by
        dsimp [M_tr]; nlinarith only [hC₀, hC₁, hC₂, hMi, hM₁, hM₂]
      refine ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) (abs_add_le _ _))).trans ?_
      rw [abs_mul, abs_mul, abs_mul, abs_mul]
      nlinarith only [ht1, ht2, ht3, ht4, hsum_le, mul_nonneg (norm_nonneg h) (norm_nonneg k)]
  · obtain ⟨hu0, hu1, hu2⟩ := hu_zero x (not_lt.mp hx)
    interval_cases i
    · rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs, spatialTrace_apply]
      rw [show valueL u (slabMk x t₀) = 0 from hu0, abs_zero]; exact hMtr
    · rw [norm_iteratedFDeriv_one, fderiv_spatialTrace, hu1, norm_zero]; exact hMtr
    · rw [← (continuousMultilinearCurryFin2 ℝ (EuclideanSpace ℝ (Fin d)) ℝ).norm_map,
        h2_eq x, hu2, norm_zero]; exact hMtr

private lemma spatialTrace_cutoff_norm_le {d : ℕ} {η r₂ r₃ R δ₀ M_init M₁ M₂ K_init : ℝ}
    (hη0 : 0 < η) (hr₂ : 0 < r₂) (hδ₀ : 0 < δ₀) (hr₂δ : r₂ + δ₀ ≤ r₃) (hr₃R : r₃ < R)
    (hMi : 0 ≤ M_init) (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂) (hKi : 0 ≤ K_init)
    (x₀ : EuclideanSpace ℝ (Fin d))
    (χ g_w : ParabolicC2HolderSpace halfNN (EuclideanSpace ℝ (Fin d)) ℝ hη0)
    (hχ_zero : ∀ p : slab (E := EuclideanSpace ℝ (Fin d)) 0 η,
      r₂ ≤ dist (p : ParabolicSpaceTime (EuclideanSpace ℝ (Fin d))).space x₀ → χ p = 0)
    {w : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    (hgw_agree : ∀ p : slab (E := EuclideanSpace ℝ (Fin d)) 0 η,
      dist (p : ParabolicSpaceTime (EuclideanSpace ℝ (Fin d))).space x₀ ≤ r₃ →
        g_w p = w (p : ParabolicSpaceTime (EuclideanSpace ℝ (Fin d))).space
          (p : ParabolicSpaceTime (EuclideanSpace ℝ (Fin d))).time)
    (hw0_cd : ContDiff ℝ 2 (fun y ↦ w y 0))
    (hw0_val : ∀ x ∈ Metric.closedBall x₀ R, |w x 0| ≤ M_init)
    (hw0_D1 : ∀ x ∈ Metric.closedBall x₀ R, ‖fderiv ℝ (fun y ↦ w y 0) x‖ ≤ M₁)
    (hw0_D2 : ∀ x ∈ Metric.closedBall x₀ R, ‖fderiv ℝ (fderiv ℝ (fun y ↦ w y 0)) x‖ ≤ M₂)
    (hw0_H2 : ∀ x ∈ Metric.closedBall x₀ R, ∀ y ∈ Metric.closedBall x₀ R,
      ‖fderiv ℝ (fderiv ℝ (fun z ↦ w z 0)) x - fderiv ℝ (fderiv ℝ (fun z ↦ w z 0)) y‖ ≤
        K_init * (dist x y) ^ (1 / 2 : ℝ)) :
    let C₀χ : ℝ := ‖valueHolderL halfNN_le_one χ‖
    let C₁χ : ℝ := ‖spatialFDerivHolderL halfNN_le_one χ‖
    let C₂χ : ℝ := ‖spatialSecondFDerivL χ‖
    let M_tr : ℝ := C₀χ * (M_init + M₁ + M₂) + C₁χ * (M_init + 2 * M₁) + C₂χ * M_init
    let L_tr : ℝ := C₀χ * (M₂ + K_init) + 2 * C₁χ * (M₁ + M₂ * Real.sqrt δ₀) +
      C₂χ * (M_init + M₁ * Real.sqrt δ₀)
    ‖((ContinuousLinearMap.mul ℝ ℝ).compParabolicC2Holder₂ halfNN_le_one χ g_w).spatialTrace
      ⟨0, left_mem_Icc.2 hη0.le⟩‖ ≤ 3 * M_tr + max (2 * M_tr / Real.sqrt δ₀) L_tr := by
  intro C₀χ C₁χ C₂χ M_tr L_tr
  let u := (ContinuousLinearMap.mul ℝ ℝ).compParabolicC2Holder₂ halfNN_le_one χ g_w
  let t₀ : Set.Icc (0 : ℝ) η := ⟨0, left_mem_Icc.2 hη0.le⟩; let f := u.spatialTrace t₀
  have hC₀ : 0 ≤ C₀χ := norm_nonneg _; have hC₁ : 0 ≤ C₁χ := norm_nonneg _
  have hC₂ : 0 ≤ C₂χ := norm_nonneg _; have hLtr : 0 ≤ L_tr := by dsimp [L_tr]; positivity
  have hH_h : ∀ {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
      (H : HolderSpace halfNN (slab (E := EuclideanSpace ℝ (Fin d)) 0 η) Y) (p q),
      ‖H p - H q‖ ≤ ‖H‖ * (dist p q) ^ (halfNN : ℝ) := fun H p q ↦ by
    simpa [dist_eq_norm] using H.holderWith_nnnorm.dist_le p q
  have hχ0_le (p) : |χ p| ≤ C₀χ := by
    simpa [Real.norm_eq_abs, C₀χ, valueHolderL_apply] using
      holderSpace_norm_apply_le (valueHolderL halfNN_le_one χ) p
  have hχ0_h (p q) : |χ p - χ q| ≤ C₀χ * (dist p q) ^ (halfNN : ℝ) := by
    simpa [Real.norm_eq_abs, C₀χ, valueHolderL_apply] using hH_h (valueHolderL halfNN_le_one χ) p q
  have hχ1_le (p) : ‖spatialFDerivL χ p‖ ≤ C₁χ := by
    simpa [C₁χ, spatialFDerivHolderL_apply] using
      holderSpace_norm_apply_le (spatialFDerivHolderL halfNN_le_one χ) p
  have hχ1_h (p q) : ‖spatialFDerivL χ p - spatialFDerivL χ q‖ ≤
      C₁χ * (dist p q) ^ (halfNN : ℝ) := by
    simpa [C₁χ, spatialFDerivHolderL_apply] using hH_h (spatialFDerivHolderL halfNN_le_one χ) p q
  have hg_loc : ∀ x : EuclideanSpace ℝ (Fin d), dist x x₀ < r₃ →
      g_w (slabMk x t₀) = w x 0 ∧
      spatialFDerivL g_w (slabMk x t₀) = fderiv ℝ (fun y ↦ w y 0) x ∧
      spatialSecondFDerivL g_w (slabMk x t₀) = fderiv ℝ (fderiv ℝ (fun y ↦ w y 0)) x := by
    intro x hx
    have hDu_ev : (fun y : EuclideanSpace ℝ (Fin d) ↦ spatialFDerivL g_w (slabMk y t₀)) =ᶠ[𝓝 x]
        fderiv ℝ (fun y ↦ w y 0) := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hx] with y hy
      have hev_y : (fun z : EuclideanSpace ℝ (Fin d) ↦ g_w (slabMk z t₀)) =ᶠ[𝓝 y]
          (fun z ↦ w z 0) := by
        filter_upwards [Metric.isOpen_ball.mem_nhds hy] with z hz
        simpa [space_slabMk, time_slabMk, t₀] using
          hgw_agree (slabMk z t₀) (by rw [space_slabMk]; exact hz.le)
      rw [← (g_w.hasSpatialFDerivAt t₀ y).fderiv, hev_y.fderiv_eq]
    exact ⟨by simpa [space_slabMk, time_slabMk, t₀] using
        hgw_agree (slabMk x t₀) (by rw [space_slabMk]; exact hx.le),
      hDu_ev.eq_of_nhds, by rw [← (g_w.hasSpatialSecondFDerivAt t₀ x).fderiv, hDu_ev.fderiv_eq]⟩
  have hu_zero : ∀ x : EuclideanSpace ℝ (Fin d), r₂ ≤ dist x x₀ →
      u (slabMk x t₀) = 0 ∧ spatialFDerivL u (slabMk x t₀) = 0 ∧
      spatialSecondFDerivL u (slabMk x t₀) = 0 := fun x hx ↦ by
    have hp : r₂ ≤ dist (slabMk x t₀ : ParabolicSpaceTime (EuclideanSpace ℝ (Fin d))).space x₀ := by
      rwa [space_slabMk]
    have hχ0 := hχ_zero (slabMk x t₀) hp
    have hDχ := chi_derivs_zero_of_ge hη0 hr₂ x₀ χ hχ_zero (slabMk x t₀) hp
    refine ⟨by simp [u, hχ0], ?_, ?_⟩
    · ext h
      have := (ContinuousLinearMap.mul ℝ ℝ).spatialFDerivL_compParabolicC2Holder₂
        (hα := halfNN_le_one) χ g_w (slabMk x t₀) h
      simp [u, hχ0, hDχ.1, this]
    · ext h k; rw [mul_spatialSecondFDerivL_apply]; simp [hχ0, hDχ.1, hDχ.2]
  have h2_eq (x : EuclideanSpace ℝ (Fin d)) :
      continuousMultilinearCurryFin2 ℝ (EuclideanSpace ℝ (Fin d)) ℝ (iteratedFDeriv ℝ 2 (⇑f) x) =
        spatialSecondFDerivL u (slabMk x t₀) := by
    rw [continuousMultilinearCurryFin2_iteratedFDeriv_two,
      show fderiv ℝ (⇑f) = fun y ↦ spatialFDerivL u (slabMk y t₀) from
        funext (fderiv_spatialTrace u t₀)]
    exact (u.hasSpatialSecondFDerivAt t₀ x).fderiv
  have hnorm_le : ∀ i ≤ 2, ∀ x : EuclideanSpace ℝ (Fin d), ‖iteratedFDeriv ℝ i (⇑f) x‖ ≤ M_tr :=
    fun i hi x ↦ spatialTrace_cutoff_deriv_le hη0 (by linarith) hr₃R hC₀ hC₁ hC₂ hMi hM₁ hM₂ x₀
      χ g_w hχ0_le hχ1_le (holderSpace_norm_apply_le (spatialSecondFDerivL χ)) hg_loc hu_zero
      h2_eq hw0_val hw0_D1 hw0_D2 i hi x
  have hop_sub (L₁ L₂ : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)
      {C : ℝ} (hC : 0 ≤ C) (hB : ∀ h k, |L₁ h k - L₂ h k| ≤ C * ‖h‖ * ‖k‖) : ‖L₁ - L₂‖ ≤ C :=
    ContinuousLinearMap.opNorm_le_bound _ hC fun h ↦
      ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun k ↦ by
        simpa [Real.norm_eq_abs, _root_.sub_apply] using hB h k
  let K_nn : ℝ≥0 := ⟨max (2 * M_tr / Real.sqrt δ₀) L_tr, le_trans hLtr (le_max_right _ _)⟩
  have hhold : HolderWith K_nn halfNN (iteratedFDeriv ℝ 2 (⇑f)) := by
    intro x y
    have hpow := ENNReal.ofReal_rpow_of_nonneg (dist_nonneg (x := x) (y := y)) halfNN.coe_nonneg
    rw [edist_dist, edist_dist, hpow, ← ENNReal.ofReal_coe_nnreal,
      ← ENNReal.ofReal_mul K_nn.coe_nonneg]
    apply ENNReal.ofReal_le_ofReal
    rw [← (continuousMultilinearCurryFin2 ℝ (EuclideanSpace ℝ (Fin d)) ℝ).dist_map,
      h2_eq, h2_eq, dist_eq_norm]
    dsimp only [K_nn]
    by_cases hxy : dist x y ≤ δ₀
    · by_cases hboth : r₂ ≤ dist x x₀ ∧ r₂ ≤ dist y x₀
      · rw [(hu_zero x hboth.1).2.2, (hu_zero y hboth.2).2.2, sub_self, norm_zero]
        exact mul_nonneg (le_trans hLtr (le_max_right _ _)) (Real.rpow_nonneg dist_nonneg _)
      · have hx3 : dist x x₀ < r₃ := (not_and_or.mp hboth).elim (fun h ↦ by linarith [not_le.mp h])
          (fun h ↦ by linarith [dist_triangle x y x₀, not_le.mp h])
        have hy3 : dist y x₀ < r₃ := (not_and_or.mp hboth).elim (fun hx ↦ by
            have := dist_triangle y x x₀; rw [dist_comm y x] at this; linarith [not_le.mp hx])
          (fun hy ↦ by linarith [not_le.mp hy])
        have hxR : x ∈ Metric.closedBall x₀ R := by rw [Metric.mem_closedBall]; linarith
        have hyR : y ∈ Metric.closedBall x₀ R := by rw [Metric.mem_closedBall]; linarith
        obtain ⟨hg0x, hg1x, hg2x⟩ := hg_loc x hx3; obtain ⟨hg0y, hg1y, hg2y⟩ := hg_loc y hy3
        let p := slabMk x t₀; let q := slabMk y t₀
        have hdpq : dist p q = dist x y := by
          simp only [p, q, Subtype.dist_eq, ParabolicSpaceTime.dist_eq, space_slabMk, time_slabMk,
            sub_self, abs_zero, Real.sqrt_zero, add_zero]
        have hdist_rpow : dist x y ≤ Real.sqrt δ₀ * (dist x y) ^ (halfNN : ℝ) := by
          rw [halfNN_coe, ← Real.sqrt_eq_rpow]
          exact (Real.mul_self_sqrt dist_nonneg).symm.le.trans
            (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hxy) (Real.sqrt_nonneg _))
        have hw0_lip : |w x 0 - w y 0| ≤ M₁ * Real.sqrt δ₀ * (dist x y) ^ (halfNN : ℝ) :=
          (show |w x 0 - w y 0| ≤ M₁ * dist x y by
            simpa [Real.norm_eq_abs, dist_eq_norm] using Convex.norm_image_sub_le_of_norm_fderiv_le
              (f := fun z ↦ w z 0) (s := Metric.closedBall x₀ R) (C := M₁)
              (fun z _ ↦ hw0_cd.differentiable (by norm_num) z) hw0_D1
              (convex_closedBall x₀ R) hyR hxR).trans
            ((mul_le_mul_of_nonneg_left hdist_rpow hM₁).trans_eq (by ring))
        have hw1_lip : ‖fderiv ℝ (fun z ↦ w z 0) x - fderiv ℝ (fun z ↦ w z 0) y‖ ≤
            M₂ * Real.sqrt δ₀ * (dist x y) ^ (halfNN : ℝ) :=
          (show ‖fderiv ℝ (fun z ↦ w z 0) x - fderiv ℝ (fun z ↦ w z 0) y‖ ≤ M₂ * dist x y by
            simpa only [dist_eq_norm] using Convex.norm_image_sub_le_of_norm_fderiv_le
              (f := fderiv ℝ (fun z ↦ w z 0)) (s := Metric.closedBall x₀ R) (C := M₂)
              (fun z _ ↦ (hw0_cd.fderiv_right (m := 1) (by norm_num)).differentiable
                (by norm_num) z) hw0_D2 (convex_closedBall x₀ R) hyR hxR).trans
            ((mul_le_mul_of_nonneg_left hdist_rpow hM₂).trans_eq (by ring))
        exact (hop_sub (spatialSecondFDerivL u p) (spatialSecondFDerivL u q) (by positivity)
          fun h k ↦ by
            rw [mul_spatialSecondFDerivL_apply, mul_spatialSecondFDerivL_apply]
            dsimp only [p, q]; rw [hg0x, hg0y, hg1x, hg1y, hg2x, hg2y]
            exact product_second_fderiv_diff_le hC₀ hC₁ hC₂ (Real.rpow_nonneg dist_nonneg _)
              (hχ0_le p) (by simpa [hdpq] using hχ0_h p q) (hχ1_le p)
              (by simpa [hdpq] using hχ1_h p q) (holderSpace_norm_apply_le _ p)
              (by simpa [hdpq, C₂χ] using hH_h (spatialSecondFDerivL χ) p q)
              (hw0_val y hyR) hw0_lip (hw0_D1 y hyR) hw1_lip (hw0_D2 y hyR)
              (by simpa [halfNN_coe] using hw0_H2 x hxR y hyR) h k).trans
          (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg dist_nonneg _))
    · push Not at hxy
      have hsq_pos : 0 < Real.sqrt δ₀ := Real.sqrt_pos.mpr hδ₀
      have hsq_le : Real.sqrt δ₀ ≤ (dist x y) ^ (halfNN : ℝ) := by
        rw [halfNN_coe, ← Real.sqrt_eq_rpow]; exact Real.sqrt_le_sqrt hxy.le
      have hnu (z) : ‖spatialSecondFDerivL u (slabMk z t₀)‖ ≤ M_tr := by
        rw [← h2_eq, (continuousMultilinearCurryFin2 ℝ (EuclideanSpace ℝ (Fin d)) ℝ).norm_map]
        exact hnorm_le 2 le_rfl z
      exact (norm_sub_le _ _).trans <| (add_le_add (hnu x) (hnu y)).trans <|
        (show M_tr + M_tr = (2 * M_tr / Real.sqrt δ₀) * Real.sqrt δ₀ by
          field_simp [hsq_pos.ne']; ring).le.trans
        (mul_le_mul (le_max_left _ _) hsq_le hsq_pos.le (le_trans hLtr (le_max_right _ _)))
  have hres := CkHolderSpace.norm_le_of_norm_iteratedFDeriv_le_of_holderWith hnorm_le hhold
  dsimp only [K_nn, f, u, t₀] at hres; norm_num at hres; exact hres

private lemma cutoff_schauder_step
    {d : ℕ} {m η T r r₂ r₃ R δ₀ lam₀ M₀ M_init M₁ M₂ M_t K_init : ℝ}
    (hm : 1 < m) (hη0 : 0 < η) (hηT : η < T) (hr : 0 < r) (hr₂ : r < r₂)
    (hδ₀ : 0 < δ₀) (hδ₀1 : δ₀ ≤ 1) (hr₂δ : r₂ + δ₀ ≤ r₃) (hr₃δ : r₃ + δ₀ ≤ R)
    (hlam₀_pos : 0 < lam₀) (hlam₀_le_M₀ : lam₀ ≤ M₀) (hMi_nn : 0 ≤ M_init)
    (hM₁_nn : 0 ≤ M₁) (hM₂_nn : 0 ≤ M₂) (hMt_nn : 0 ≤ M_t) (hKi_nn : 0 ≤ K_init)
    (x₀ : EuclideanSpace ℝ (Fin d))
    (χ_ext χ : ParabolicC2HolderSpace halfNN (EuclideanSpace ℝ (Fin d)) ℝ hη0)
    (hχ_ext_01 : ∀ p : slab (E := EuclideanSpace ℝ (Fin d)) 0 η, 0 ≤ χ_ext p ∧ χ_ext p ≤ 1)
    (hχ_ext_one : ∀ p : slab (E := EuclideanSpace ℝ (Fin d)) 0 η,
      dist (p : ParabolicSpaceTime (EuclideanSpace ℝ (Fin d))).space x₀ ≤ r₂ → χ_ext p = 1)
    (hχ_ext_zero : ∀ p : slab (E := EuclideanSpace ℝ (Fin d)) 0 η,
      r₃ ≤ dist (p : ParabolicSpaceTime (EuclideanSpace ℝ (Fin d))).space x₀ → χ_ext p = 0)
    (hχ_one : ∀ p : slab (E := EuclideanSpace ℝ (Fin d)) 0 η,
      dist (p : ParabolicSpaceTime (EuclideanSpace ℝ (Fin d))).space x₀ ≤ r → χ p = 1)
    (hχ_zero : ∀ p : slab (E := EuclideanSpace ℝ (Fin d)) 0 η,
      r₂ ≤ dist (p : ParabolicSpaceTime (EuclideanSpace ℝ (Fin d))).space x₀ → χ p = 0)
    (hχ_t : timeDerivL χ = 0) :
    ∃ C_unif : ℝ, 0 ≤ C_unif ∧
      ∀ {w : EuclideanSpace ℝ (Fin d) → ℝ → ℝ},
        _root_.PorousMedium.IsClassicalPressureSolOn d m T w →
        (∀ x ∈ Metric.closedBall x₀ R, |w x 0| ≤ M_init) →
        (∀ x ∈ Metric.closedBall x₀ R, ∀ y ∈ Metric.closedBall x₀ R,
          ‖fderiv ℝ (fderiv ℝ (fun z ↦ w z 0)) x - fderiv ℝ (fderiv ℝ (fun z ↦ w z 0)) y‖ ≤
            K_init * (dist x y) ^ (1 / 2 : ℝ)) →
        (∀ x ∈ Metric.closedBall x₀ R, ∀ t ∈ Set.Icc 0 η, lam₀ ≤ w x t ∧ w x t ≤ M₀) →
        (∀ t ∈ Set.Icc 0 η, ContDiff ℝ 2 (fun y ↦ w y t)) →
        (∀ t ∈ Set.Icc 0 η, ∀ y ∈ Metric.closedBall x₀ R, ‖fderiv ℝ (fun z ↦ w z t) y‖ ≤ M₁) →
        (∀ t ∈ Set.Icc 0 η, ∀ y ∈ Metric.closedBall x₀ R,
          ‖fderiv ℝ (fderiv ℝ (fun z ↦ w z t)) y‖ ≤ M₂) →
        (∀ y ∈ Metric.closedBall x₀ R, ∀ s ∈ Set.Icc 0 η, ∀ t ∈ Set.Icc 0 η,
          |w y t - w y s| ≤ M_t * |t - s|) →
        ∃ u : ParabolicC2HolderSpace halfNN (EuclideanSpace ℝ (Fin d)) ℝ hη0,
          ‖u‖ ≤ C_unif ∧
          ∀ p : slab (E := EuclideanSpace ℝ (Fin d)) 0 η,
            dist (p : ParabolicSpaceTime (EuclideanSpace ℝ (Fin d))).space x₀ ≤ r →
              u p = w (p : ParabolicSpaceTime (EuclideanSpace ℝ (Fin d))).space
                (p : ParabolicSpaceTime (EuclideanSpace ℝ (Fin d))).time := by
  have hr₂_pos : 0 < r₂ := hr.trans hr₂
  have hm1_pos : 0 < m - 1 := sub_pos.mpr hm
  have hM₀_nn : 0 ≤ M₀ := hlam₀_pos.le.trans hlam₀_le_M₀
  let K_wLoc := M₀ + max (2 * M₀ / Real.sqrt δ₀)
    (‖valueHolderL halfNN_le_one χ_ext‖ * M₀ + M₁ + M_t)
  let K_dwLoc := M₁ + max (2 * M₁ / Real.sqrt δ₀)
    (‖valueHolderL halfNN_le_one χ_ext‖ * M₁ + M₂ + 2 * (M_t + M₂))
  let K_a₀ := K_wLoc + lam₀ * ‖HolderSpace.const (α := halfNN)
    (X := slab (E := EuclideanSpace ℝ (Fin d)) 0 η) (1 : ℝ) - valueHolderL halfNN_le_one χ_ext‖
  have hK_wLoc_nn : 0 ≤ K_wLoc := by dsimp [K_wLoc]; positivity
  have hK_dwLoc_nn : 0 ≤ K_dwLoc := by dsimp [K_dwLoc]; positivity
  have hK_a₀_nn : 0 ≤ K_a₀ := by dsimp [K_a₀]; positivity
  let K_nn : ℝ≥0 := ⟨K_a₀, hK_a₀_nn⟩; let η_nn : ℝ≥0 := ⟨η, hη0.le⟩
  obtain ⟨C_sch, hC_sch_nn, hsch⟩ :=
    exists_norm_le_euclideanParabolicOperatorL (ι := Fin d) (α := halfNN)
      (lam := lam₀) (Lam := M₀) halfNN_pos halfNN_lt_one hlam₀_pos K_nn η_nn
  let R_rhs :=
    (m - 1)⁻¹ * (d : ℝ) * (2 * ‖valueHolderL halfNN_le_one χ‖ * (2 * K_dwLoc * K_dwLoc)) +
    2 * ∑ i : Fin d, (2 * K_a₀ * (2 * ‖HolderSpace.compLeftL (evalCoordL i)
      (spatialFDerivHolderL halfNN_le_one χ)‖ * K_dwLoc)) +
    2 * K_a₀ * (2 * ‖HolderSpace.compLeftL (lapOpL d) (spatialSecondFDerivL χ)‖ * K_wLoc)
  let M_tr := ‖valueHolderL halfNN_le_one χ‖ * (M_init + M₁ + M₂) +
    ‖spatialFDerivHolderL halfNN_le_one χ‖ * (M_init + 2 * M₁) +
    ‖spatialSecondFDerivL χ‖ * M_init
  let L_tr := ‖valueHolderL halfNN_le_one χ‖ * (M₂ + K_init) +
    2 * ‖spatialFDerivHolderL halfNN_le_one χ‖ * (M₁ + M₂ * Real.sqrt δ₀) +
    ‖spatialSecondFDerivL χ‖ * (M_init + M₁ * Real.sqrt δ₀)
  have hR_rhs_nn : 0 ≤ R_rhs := by
    have : 0 ≤ ∑ i : Fin d, (2 * K_a₀ * (2 * ‖HolderSpace.compLeftL (evalCoordL i)
        (spatialFDerivHolderL halfNN_le_one χ)‖ * K_dwLoc)) :=
      Finset.sum_nonneg fun _ _ ↦ by positivity
    dsimp [R_rhs]; positivity
  have hG_tr_nn : 0 ≤ 3 * M_tr + max (2 * M_tr / Real.sqrt δ₀) L_tr := by
    have : 0 ≤ M_tr := by dsimp [M_tr]; positivity
    have : 0 ≤ L_tr := by dsimp [L_tr]; positivity
    positivity
  refine ⟨C_sch * (R_rhs + (3 * M_tr + max (2 * M_tr / Real.sqrt δ₀) L_tr)), by positivity,
    fun {w} hw hw0_val hw0_H2 hw_bnd hw_cd hw_D1 hw_D2 hw_tlip ↦ ?_⟩
  let mul := ContinuousLinearMap.mul ℝ ℝ
  obtain ⟨g_w, hgw_agree⟩ :=
    exists_parabolic_cutoff_on_Ico hη0 hηT hw.1 x₀ (r := r₃) (ρ := δ₀) (by linarith) hδ₀
  let u := mul.compParabolicC2Holder₂ halfNN_le_one χ g_w
  let wLoc := mul.compHolder₂ (valueHolderL halfNN_le_one χ_ext) (valueHolderL halfNN_le_one g_w)
  let a₀ := wLoc + lam₀ • (HolderSpace.const 1 - valueHolderL halfNN_le_one χ_ext)
  let dwLoc := fun i : Fin d ↦ mul.compHolder₂ (valueHolderL halfNN_le_one χ_ext)
    (HolderSpace.compLeftL (evalCoordL i) (spatialFDerivHolderL halfNN_le_one g_w))
  have hwLoc_eq : ∀ p : slab (E := EuclideanSpace ℝ (Fin d)) 0 η,
      wLoc p = χ_ext p * w (p : ParabolicSpaceTime (EuclideanSpace ℝ (Fin d))).space
        (p : ParabolicSpaceTime (EuclideanSpace ℝ (Fin d))).time := fun p ↦ by
    simp only [wLoc, ContinuousLinearMap.compHolder₂_apply, valueHolderL_apply,
      ContinuousLinearMap.mul_apply', mul]
    by_cases hp : dist (p : ParabolicSpaceTime (EuclideanSpace ℝ (Fin d))).space x₀ ≤ r₃
    · rw [hgw_agree p hp]
    · simp [hχ_ext_zero p (by linarith)]
  have hdwLoc_eq : ∀ (i : Fin d) (p : slab (E := EuclideanSpace ℝ (Fin d)) 0 η),
      dwLoc i p = χ_ext p *
        fderiv ℝ (fun y ↦ w y (p : ParabolicSpaceTime (EuclideanSpace ℝ (Fin d))).time)
          (p : ParabolicSpaceTime (EuclideanSpace ℝ (Fin d))).space
          (EuclideanSpace.single i 1) := fun i p ↦ by
    simp only [dwLoc, ContinuousLinearMap.compHolder₂_apply, valueHolderL_apply,
      ContinuousLinearMap.mul_apply', mul, HolderSpace.compLeftL_apply, spatialFDerivHolderL_apply,
      evalCoordL, ContinuousLinearMap.apply_apply]
    by_cases hp : dist (p : ParabolicSpaceTime (EuclideanSpace ℝ (Fin d))).space x₀ < r₃
    · let x := (p : ParabolicSpaceTime (EuclideanSpace ℝ (Fin d))).space
      let t := slabTime p; have hp_eq : slabMk x t = p := slabMk_space_slabTime p
      have hev : (fun y : EuclideanSpace ℝ (Fin d) ↦ g_w (slabMk y t)) =ᶠ[𝓝 x] fun y ↦ w y t := by
        filter_upwards [Metric.isOpen_ball.mem_nhds hp] with y hy
        simpa [space_slabMk, time_slabMk] using
          hgw_agree (slabMk y t) (by rw [space_slabMk]; exact hy.le)
      rw [show spatialFDerivL g_w p = fderiv ℝ (fun y ↦ w y t) x by
        rw [← hp_eq, ← (g_w.hasSpatialFDerivAt t x).fderiv, hev.fderiv_eq],
        show (p : ParabolicSpaceTime (EuclideanSpace ℝ (Fin d))).time = (t : ℝ) by
          rw [← hp_eq, time_slabMk]]
    · simp [hχ_ext_zero p (by linarith)]
  have hwLoc_norm : ‖wLoc‖ ≤ K_wLoc :=
    wLoc_holder_norm_le hδ₀ hδ₀1 hr₃δ hlam₀_pos hM₀_nn hM₁_nn hMt_nn hη0 x₀ χ_ext
      hχ_ext_01 hχ_ext_zero w hw_bnd hw_cd hw_D1 hw_tlip wLoc hwLoc_eq
  have hdwLoc_norm : ∀ i : Fin d, ‖dwLoc i‖ ≤ K_dwLoc := fun i ↦
    dwLoc_holder_norm_le hδ₀ hδ₀1 hr₃δ hM₁_nn hM₂_nn hMt_nn hη0 x₀ χ_ext
      hχ_ext_01 hχ_ext_zero w hw_cd hw_D1 hw_D2 hw_tlip i (dwLoc i) (hdwLoc_eq i)
  have ha₀_norm : ‖a₀‖ ≤ K_a₀ := by
    have h1 := norm_add_le wLoc (lam₀ • (HolderSpace.const 1 - valueHolderL halfNN_le_one χ_ext))
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hlam₀_pos] at h1
    dsimp [K_a₀]; linarith only [h1, hwLoc_norm]
  have ha₀_range : ∀ p : slab (E := EuclideanSpace ℝ (Fin d)) 0 η, lam₀ ≤ a₀ p ∧ a₀ p ≤ M₀ := by
    intro p
    rw [show a₀ p = χ_ext p * w (p : ParabolicSpaceTime (EuclideanSpace ℝ (Fin d))).space
        (p : ParabolicSpaceTime (EuclideanSpace ℝ (Fin d))).time + lam₀ * (1 - χ_ext p) by
      simp only [a₀, HolderSpace.add_apply, HolderSpace.smul_apply, HolderSpace.sub_apply,
        HolderSpace.const_apply, valueHolderL_apply, smul_eq_mul, hwLoc_eq]]
    by_cases hp2 : dist (p : ParabolicSpaceTime (EuclideanSpace ℝ (Fin d))).space x₀ ≤ r₃
    · have hwb := hw_bnd _ (by rw [Metric.mem_closedBall]; linarith) _ (mem_slab.mp p.2)
      have h01 := hχ_ext_01 p
      exact ⟨by nlinarith only [hwb.1, h01.1, h01.2],
        by nlinarith only [hwb.2, h01.1, h01.2, hlam₀_le_M₀]⟩
    · rw [hχ_ext_zero p (by linarith)]; simp [hlam₀_le_M₀]
  let a : Fin d → Fin d → HolderSpace halfNN (slab (E := EuclideanSpace ℝ (Fin d)) 0 η) ℝ :=
    fun i j ↦ if i = j then a₀ else 0
  have ha_quad : ∀ p (ξ : EuclideanSpace ℝ (Fin d)),
      (Matrix.of fun i j ↦ a i j p).toQuadraticForm' ξ = a₀ p * ‖ξ‖ ^ 2 := fun p ξ ↦ by
    have hmat : (Matrix.of fun i j ↦ a i j p) = a₀ p • (1 : Matrix (Fin d) (Fin d) ℝ) := by
      ext i j; simp only [a, Matrix.of_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
      split_ifs <;> simp
    rw [hmat, Matrix.toQuadraticForm'_smul, _root_.smul_apply, PDE.toQuadraticForm'_one,
      smul_eq_mul]
  have hop_norm : ‖euclideanParabolicOperatorL halfNN_le_one a 0 0 u‖ ≤ R_rhs := by
    rw [show euclideanParabolicOperatorL halfNN_le_one a 0 0 u = _ from
      variable_parabolic_operator_cutoff_identity (lam₀ := lam₀) hη0 hηT hr₂_pos
        (by linarith) hw x₀ χ_ext χ g_w hgw_agree hχ_ext_one hχ_zero hχ_t]
    exact cutoff_rhs_holder_norm_le hm hK_a₀_nn hK_wLoc_nn hK_dwLoc_nn
      (valueHolderL halfNN_le_one χ) a₀ _ wLoc _ dwLoc ha₀_norm hwLoc_norm hdwLoc_norm
  have htr_norm := spatialTrace_cutoff_norm_le hη0 hr₂_pos hδ₀ hr₂δ (by linarith) hMi_nn hM₁_nn
    hM₂_nn hKi_nn x₀ χ g_w hχ_zero hgw_agree (hw_cd 0 ⟨le_rfl, hη0.le⟩) hw0_val
    (hw_D1 0 ⟨le_rfl, hη0.le⟩) (hw_D2 0 ⟨le_rfl, hη0.le⟩) hw0_H2
  have hsch' :
      ∀ a : Fin d → Fin d → HolderSpace halfNN (slab (E := EuclideanSpace ℝ (Fin d)) 0 η) ℝ,
        (∀ p (ξ : EuclideanSpace ℝ (Fin d)),
          lam₀ * ‖ξ‖ ^ 2 ≤ (Matrix.of fun i j ↦ a i j p).toQuadraticForm' ξ) →
        (∀ p (ξ : EuclideanSpace ℝ (Fin d)),
          (Matrix.of fun i j ↦ a i j p).toQuadraticForm' ξ ≤ M₀ * ‖ξ‖ ^ 2) →
        (∀ i j, ‖a i j‖ ≤ K_a₀) →
        ∀ u : ParabolicC2HolderSpace halfNN (EuclideanSpace ℝ (Fin d)) ℝ hη0,
          ‖u‖ ≤ C_sch * (‖euclideanParabolicOperatorL halfNN_le_one a 0 0 u‖ +
            ‖u.spatialTrace ⟨0, left_mem_Icc.2 hη0.le⟩‖) :=
    fun a ha_lo ha_hi ha_K u ↦ hsch η_nn hη0 le_rfl a 0 0 ha_lo ha_hi ha_K
      (fun _ ↦ by rw [Pi.zero_apply, norm_zero]; exact K_nn.coe_nonneg)
      (by rw [norm_zero]; exact K_nn.coe_nonneg) u
  have hu_sch := hsch' a
    (fun p ξ ↦ by rw [ha_quad]; exact mul_le_mul_of_nonneg_right (ha₀_range p).1 (sq_nonneg _))
    (fun p ξ ↦ by rw [ha_quad]; exact mul_le_mul_of_nonneg_right (ha₀_range p).2 (sq_nonneg _))
    (fun i j ↦ by
      dsimp [a]; split_ifs <;> first | exact ha₀_norm | (rw [norm_zero]; exact hK_a₀_nn)) u
  exact ⟨u, hu_sch.trans (mul_le_mul_of_nonneg_left (add_le_add hop_norm htr_norm) hC_sch_nn),
    fun p hp ↦ by
      simp only [u, ContinuousLinearMap.compParabolicC2Holder₂_apply,
        ContinuousLinearMap.mul_apply', mul]
      rw [hχ_one p hp, one_mul, hgw_agree p (by linarith)]⟩

/-- **Uniform local `ParabolicC2HolderSpace halfNN` bound** on `closedBall x₀ r × [0, η]` for any
nested radii `0 < r < R` and any family of classical PME pressure solutions `w` with uniform
initial positivity/upper/`C^{2+1/2}` bounds on `closedBall x₀ R` and uniform gradient/Hessian
bounds `(A, B)` on `closedBall x₀ R × [0, η]`. -/
theorem exists_uniform_cutoff_parabolicC2Holder_bound
    {d : ℕ} {m η T r R A B lam_init M_init K_init : ℝ}
    (hm : 1 < m) (hη0 : 0 < η) (hηT : η < T)
    (hr : 0 < r) (hrR : r < R) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hlam_init : 0 < lam_init) (hM_init : lam_init ≤ M_init) (hK_init : 0 ≤ K_init)
    (x₀ : EuclideanSpace ℝ (Fin d)) :
    ∃ C_unif : ℝ, 0 ≤ C_unif ∧
      ∀ {w : EuclideanSpace ℝ (Fin d) → ℝ → ℝ},
        _root_.PorousMedium.IsClassicalPressureSolOn d m T w →
        (∀ x ∈ Metric.closedBall x₀ R, lam_init ≤ w x 0 ∧ w x 0 ≤ M_init) →
        (∀ x ∈ Metric.closedBall x₀ R, ∀ y ∈ Metric.closedBall x₀ R,
          ‖fderiv ℝ (fderiv ℝ (fun z ↦ w z 0)) x -
            fderiv ℝ (fderiv ℝ (fun z ↦ w z 0)) y‖ ≤ K_init * (dist x y) ^ (1 / 2 : ℝ)) →
        (∀ t ∈ Set.Icc 0 η, ∀ x ∈ Metric.closedBall x₀ R,
          _root_.PorousMedium.gradNormSq (fun y ↦ w y t) x ≤ A * w x t ∧
          _root_.PorousMedium.hessFrobSq (fun y ↦ w y t) x ≤ B) →
        ∃ u : ParabolicC2HolderSpace halfNN (EuclideanSpace ℝ (Fin d)) ℝ hη0,
          ‖u‖ ≤ C_unif ∧
          ∀ p : slab (E := EuclideanSpace ℝ (Fin d)) 0 η,
            dist (p : ParabolicSpaceTime (EuclideanSpace ℝ (Fin d))).space x₀ ≤ r →
              u p = w (p : ParabolicSpaceTime (EuclideanSpace ℝ (Fin d))).space
                (p : ParabolicSpaceTime (EuclideanSpace ℝ (Fin d))).time := by
  let δ : ℝ := (R - r) / 3; have hδ : 0 < δ := by dsimp [δ]; linarith
  let r₂ : ℝ := r + δ; let r₃ : ℝ := r + 2 * δ; let δ₀ : ℝ := min 1 δ
  have hδ₀ : 0 < δ₀ := lt_min one_pos hδ
  have hδ₀1 : δ₀ ≤ 1 := min_le_left _ _; have hδ₀δ : δ₀ ≤ δ := min_le_right _ _
  have hr₂ : r < r₂ := by dsimp [r₂]; linarith
  have hr₂δ : r₂ + δ₀ ≤ r₃ := by dsimp [r₂, r₃]; linarith
  have hr₃δ : r₃ + δ₀ ≤ R := by dsimp [r₃, δ] at hδ₀δ ⊢; linarith
  let L₀ : ℝ := Real.sqrt ((d : ℝ) * B); let L₁ : ℝ := L₀ + (m - 1)⁻¹ * A
  have hm1_pos : 0 < m - 1 := sub_pos.mpr hm
  have hL₀_nn : 0 ≤ L₀ := Real.sqrt_nonneg _; have hL₁_nn : 0 ≤ L₁ := by dsimp [L₁, L₀]; positivity
  let lam₀ : ℝ := Real.exp (-L₀ * η) * lam_init; let M₀ : ℝ := Real.exp (L₁ * η) * M_init
  have hlam₀_pos : 0 < lam₀ := mul_pos (Real.exp_pos _) hlam_init
  have hlam₀_le_M₀ : lam₀ ≤ M₀ := mul_le_mul
    (Real.exp_le_exp.mpr (by nlinarith)) hM_init hlam_init.le (Real.exp_pos _).le
  have hM₀_nn : 0 ≤ M₀ := hlam₀_pos.le.trans hlam₀_le_M₀
  have hMi_nn : 0 ≤ M_init := hlam_init.le.trans hM_init
  obtain ⟨_, _, hcut⟩ := exists_radialSpatialCutoff
  obtain ⟨χ_ext, hχ_ext_01, hχ_ext_one, hχ_ext_zero, _, _, _, _, _, _, _⟩ :=
    hcut d hη0 x₀ (r := r₂) (ρ := δ) (by linarith) hδ
  obtain ⟨χ, _, hχ_one, hχ_zero, hχ_t, _, _, _, _, _, _⟩ :=
    hcut d hη0 x₀ (r := r) (ρ := δ) hr.le hδ
  obtain ⟨C_unif, hC_unif_nn, hstep⟩ := cutoff_schauder_step hm hη0 hηT hr hr₂ hδ₀ hδ₀1 hr₂δ hr₃δ
    hlam₀_pos hlam₀_le_M₀ hMi_nn (Real.sqrt_nonneg (A * M₀)) (Real.sqrt_nonneg B)
    (mul_nonneg hL₁_nn hM₀_nn) hK_init x₀ χ_ext χ hχ_ext_01 hχ_ext_one
    (fun p hp ↦ hχ_ext_zero p (by dsimp [r₂, r₃] at hp ⊢; linarith)) hχ_one
    (fun p hp ↦ hχ_zero p (by dsimp [r₂] at hp ⊢; linarith)) hχ_t
  refine ⟨C_unif, hC_unif_nn, fun {w} hw hinit hH2 hunif ↦ ?_⟩
  have hw_bnd : ∀ x ∈ Metric.closedBall x₀ R, ∀ t ∈ Set.Icc 0 η, lam₀ ≤ w x t ∧ w x t ≤ M₀ :=
    fun x hx t ht ↦ by
      obtain ⟨hgron, _, _⟩ :=
        classicalPressure_gronwall_bounds hm hη0 hηT hA hB hw x (fun s hs ↦ hunif s hs x hx)
      obtain ⟨hlo, hhi⟩ := hgron t ht
      exact ⟨(mul_le_mul (Real.exp_le_exp.mpr (by nlinarith only [hL₀_nn, ht.2])) (hinit x hx).1
          hlam_init.le (Real.exp_pos _).le).trans hlo,
        hhi.trans (mul_le_mul (Real.exp_le_exp.mpr (by nlinarith only [hL₁_nn, ht.2]))
          (hinit x hx).2 (hlam_init.le.trans (hinit x hx).1) (Real.exp_pos _).le)⟩
  exact hstep hw
    (fun x hx ↦ by rw [abs_of_nonneg (hlam_init.le.trans (hinit x hx).1)]; exact (hinit x hx).2)
    hH2 hw_bnd
    (fun t ht ↦ contDiffOn_univ.mp ((hw.1.of_le (by decide)).comp
      (contDiff_id.prodMk contDiff_const).contDiffOn fun _ _ ↦ ⟨trivial, ht.1, ht.2.trans_lt hηT⟩))
    (fun t ht y hy ↦ norm_fderiv_le_sqrt_gradNormSq.trans
      ((Real.sqrt_le_sqrt (hunif t ht y hy).1).trans
        (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (hw_bnd y hy t ht).2 hA))))
    (fun t ht y hy ↦ norm_second_fderiv_le_sqrt_hessFrobSq.trans
      (Real.sqrt_le_sqrt (hunif t ht y hy).2))
    (fun y hy s hs t ht ↦ by
      obtain ⟨_, _, htlip_y⟩ :=
        classicalPressure_gronwall_bounds hm hη0 hηT hA hB hw y (fun τ hτ ↦ hunif τ hτ y hy)
      exact (htlip_y s hs t ht).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (hinit y hy).2 (Real.exp_pos _).le) hL₁_nn) (abs_nonneg _)))

end PaperLib.PorousMedium
