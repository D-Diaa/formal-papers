/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import PaperLib.Analysis.PorousMedium.GrowingCauchy
public import PaperLib.Analysis.PorousMedium.GrowingWeak

import Mathlib.Analysis.Calculus.TangentCone.Prod
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import PaperLib.Analysis.PDE.PorousMedium.FarFieldBarrier
import PaperLib.Analysis.PDE.PorousMedium.ParabolicCutoff
import PaperLib.Analysis.PDE.PorousMedium.ParabolicInterpolation
import TauCeti.Analysis.Holder.Bilinear
import TauCeti.Analysis.Holder.Normed
import TauCeti.Analysis.PDE.Parabolic.Holder.Bilinear
import TauCeti.Analysis.PDE.Parabolic.Holder.ConstantCoefficient.CauchyProblem
import TauCeti.Analysis.PDE.Parabolic.Holder.Operator
import TauCeti.Analysis.PDE.Parabolic.Holder.Two

/-!
# Far-Field Derivative Decay for Bounded Classical Pressure Solutions of the PME

Proves under standard Lean axioms (`{propext, Classical.choice, Quot.sound}`) uniform far-field
decay of `|∇ v|² / v` and `|D² v|_F²` on every compact slab `[0, τ]` for any globally bounded
classical PME pressure solution `v` (`m > 1`, `d ≥ 1`) with `ε ≤ v ≤ M` (`ε > 0`) and `v(·, 0) = ε`
outside `B_{R₀}(0)`, via `FarFieldBarrier`, concentric-ball parabolic Schauder absorption,
`ParabolicInterpolation`, and `ParabolicCutoff`.

## References

- O. A. Ladyženskaja, V. A. Solonnikov, N. N. Ural'ceva, *Linear and Quasi-linear Equations
  of Parabolic Type*, Transl. Math. Monogr. 23, AMS, 1968, Ch. IV–VI.
- N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Hölder Spaces*, GSM 12, AMS, 1996.
- J. L. Vázquez, *The Porous Medium Equation*, Oxford Math. Monogr., Oxford Univ. Press, 2007.
-/

public section
noncomputable section

namespace PaperLib.PorousMedium

open Metric Set Filter Topology TauCeti
open TauCeti.ParabolicC2HolderSpace TauCeti.ParabolicSpaceTime
open scoped NNReal ContDiff BoundedContinuousFunction Laplacian

private abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-! ### 1. PDE Extension to Closed Slabs and Localized Heat-Equation Identity -/
private lemma pme_pde_hasDerivWithinAt_Icc {d : ℕ} {m τ : ℝ} (hτ : 0 < τ)
    {v : E d → ℝ → ℝ} (hv_sol : _root_.PorousMedium.IsClassicalPressureSolOn d m (τ + 1) v)
    (x : E d) (t : Set.Icc (0 : ℝ) τ) :
    HasDerivWithinAt (fun s ↦ v x s)
      (v x t * Δ (fun y ↦ v y t) x +
        (m - 1)⁻¹ * _root_.PorousMedium.gradNormSq (fun y ↦ v y t) x)
      (Set.Icc 0 τ) t := by
  set S : Set (E d × ℝ) := Set.univ ×ˢ Set.Ico 0 (τ + 1)
  have hS_ud : UniqueDiffOn ℝ S := uniqueDiffOn_univ.prod (uniqueDiffOn_Ico (0 : ℝ) (τ + 1))
  have hcd3 : ContDiffOn ℝ 3 (Function.uncurry v) S := hv_sol.1.of_le (by decide)
  have hdf : ContDiffOn ℝ 2 (fderivWithin ℝ (Function.uncurry v) S) S :=
    hcd3.fderivWithin hS_ud (by decide)
  let inlL : E d →L[ℝ] E d × ℝ := ContinuousLinearMap.inl ℝ (E d) ℝ
  let Vx : E d × ℝ → E d →L[ℝ] ℝ := fun p ↦ (fderivWithin ℝ (Function.uncurry v) S p).comp inlL
  let Vxx : E d × ℝ → E d →L[ℝ] E d →L[ℝ] ℝ := fun p ↦ (fderivWithin ℝ Vx S p).comp inlL
  let Vt : E d × ℝ → ℝ := fun p ↦ fderivWithin ℝ (Function.uncurry v) S p (0, 1)
  have hVx_cd2 : ContDiffOn ℝ 2 Vx S :=
    ((ContinuousLinearMap.compL ℝ (E d) (E d × ℝ) ℝ).flip inlL).contDiff.comp_contDiffOn hdf
  have hVxx_cd1 : ContDiffOn ℝ 1 Vxx S :=
    ((ContinuousLinearMap.compL ℝ (E d) (E d × ℝ) (E d →L[ℝ] ℝ)).flip inlL).contDiff.comp_contDiffOn
      (hVx_cd2.fderivWithin hS_ud (by decide))
  have hVt_cont : ContinuousOn Vt S :=
    ((hdf.of_le (by decide : (1 : WithTop ℕ∞) ≤ 2)).clm_apply contDiffOn_const).continuousOn
  have hVx_eq : ∀ s ∈ Set.Icc (0 : ℝ) τ, ∀ y : E d,
      fderiv ℝ (fun z ↦ v z s) y = Vx (y, s) := fun s hs y ↦ by
    have hmem : (y, s) ∈ S := ⟨Set.mem_univ _, hs.1, by linarith [hs.2]⟩
    have hfd : HasFDerivWithinAt (Function.uncurry v)
        (fderivWithin ℝ (Function.uncurry v) S (y, s)) S (y, s) :=
      (hcd3.differentiableOn (by decide) (y, s) hmem).hasFDerivWithinAt
    have hslice : HasFDerivWithinAt (fun z : E d ↦ (z, s)) inlL Set.univ y :=
      ((hasFDerivAt_id y).prodMk (hasFDerivAt_const s y)).hasFDerivWithinAt
    have hmaps : Set.MapsTo (fun z : E d ↦ (z, s)) Set.univ S := fun z _ ↦
      ⟨Set.mem_univ z, hs.1, by linarith [hs.2]⟩
    exact ((hfd.comp y hslice hmaps).hasFDerivAt Filter.univ_mem).fderiv
  have hVxx_eq : ∀ s ∈ Set.Icc (0 : ℝ) τ, ∀ y : E d,
      fderiv ℝ (fderiv ℝ (fun z ↦ v z s)) y = Vxx (y, s) := fun s hs y ↦ by
    have hmem : (y, s) ∈ S := ⟨Set.mem_univ _, hs.1, by linarith [hs.2]⟩
    have hfd : HasFDerivWithinAt Vx (fderivWithin ℝ Vx S (y, s)) S (y, s) :=
      (hVx_cd2.differentiableOn (by decide) (y, s) hmem).hasFDerivWithinAt
    have hslice : HasFDerivWithinAt (fun z : E d ↦ (z, s)) inlL Set.univ y :=
      ((hasFDerivAt_id y).prodMk (hasFDerivAt_const s y)).hasFDerivWithinAt
    have hmaps : Set.MapsTo (fun z : E d ↦ (z, s)) Set.univ S := fun z _ ↦
      ⟨Set.mem_univ z, hs.1, by linarith [hs.2]⟩
    have hcomp := (hfd.comp y hslice hmaps).hasFDerivAt Filter.univ_mem
    have hfun : fderiv ℝ (fun z ↦ v z s) = fun z ↦ Vx (z, s) := funext (hVx_eq s hs)
    rw [hfun]
    exact hcomp.fderiv
  have hVt_deriv : ∀ s ∈ Set.Icc (0 : ℝ) τ,
      HasDerivWithinAt (fun r ↦ v x r) (Vt (x, s)) (Set.Icc 0 τ) s := fun s hs ↦ by
    have hmem : (x, s) ∈ S := ⟨Set.mem_univ _, hs.1, by linarith [hs.2]⟩
    have hfd : HasFDerivWithinAt (Function.uncurry v)
        (fderivWithin ℝ (Function.uncurry v) S (x, s)) S (x, s) :=
      (hcd3.differentiableOn (by decide) (x, s) hmem).hasFDerivWithinAt
    have hline : HasDerivWithinAt (fun r : ℝ ↦ (x, r)) ((0 : E d), (1 : ℝ)) (Set.Icc 0 τ) s :=
      (hasDerivWithinAt_const s (Set.Icc 0 τ) x).prodMk (hasDerivWithinAt_id s (Set.Icc 0 τ))
    have hmaps : Set.MapsTo (fun r : ℝ ↦ (x, r)) (Set.Icc 0 τ) S := fun r hr ↦
      ⟨Set.mem_univ x, hr.1, by linarith [hr.2]⟩
    exact hfd.comp_hasDerivWithinAt s hline hmaps
  have hrhs_eq : ∀ s ∈ Set.Icc (0 : ℝ) τ,
      v x s * Δ (fun y ↦ v y s) x +
        (m - 1)⁻¹ * _root_.PorousMedium.gradNormSq (fun y ↦ v y s) x =
      v x s * (∑ i : Fin d, Vxx (x, s) (EuclideanSpace.single i 1) (EuclideanSpace.single i 1)) +
        (m - 1)⁻¹ * (∑ i : Fin d, (Vx (x, s) (EuclideanSpace.single i 1)) ^ 2) := fun s hs ↦ by
    congr 1
    · congr 1
      rw [← TauCeti.PDE.sum_diag_hessianMatrix_eq_laplacian]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [TauCeti.PDE.hessianMatrix_apply, hVxx_eq s hs x]
    · congr 1
      rw [_root_.PorousMedium.gradNormSq_def]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [_root_.PorousMedium.pDeriv_def, hVx_eq s hs x]
  have hVt_eq_rhs : Vt (x, (t : ℝ)) =
      v x t * Δ (fun y ↦ v y t) x +
        (m - 1)⁻¹ * _root_.PorousMedium.gradNormSq (fun y ↦ v y t) x := by
    let lhs : ℝ → ℝ := fun s ↦ Vt (x, s)
    let rhs : ℝ → ℝ := fun s ↦
      v x s * (∑ i : Fin d, Vxx (x, s) (EuclideanSpace.single i 1) (EuclideanSpace.single i 1)) +
        (m - 1)⁻¹ * (∑ i : Fin d, (Vx (x, s) (EuclideanSpace.single i 1)) ^ 2)
    have hmaps : Set.MapsTo (fun s : ℝ ↦ (x, s)) (Set.Icc 0 τ) S := fun s hs ↦
      ⟨Set.mem_univ x, hs.1, by linarith [hs.2]⟩
    have hline_cont : Continuous (fun s : ℝ ↦ (x, s)) := continuous_const.prodMk continuous_id
    have hlhs_cont : ContinuousOn lhs (Set.Icc 0 τ) :=
      hVt_cont.comp hline_cont.continuousOn hmaps
    have hrhs_cont : ContinuousOn rhs (Set.Icc 0 τ) := by
      have hv_c : ContinuousOn (fun s ↦ v x s) (Set.Icc 0 τ) :=
        hv_sol.1.continuousOn.comp hline_cont.continuousOn hmaps
      have hVx_c : ContinuousOn (fun s ↦ Vx (x, s)) (Set.Icc 0 τ) :=
        hVx_cd2.continuousOn.comp hline_cont.continuousOn hmaps
      have hVxx_c : ContinuousOn (fun s ↦ Vxx (x, s)) (Set.Icc 0 τ) :=
        hVxx_cd1.continuousOn.comp hline_cont.continuousOn hmaps
      have hsum : ∀ (f : Fin d → ℝ → ℝ), (∀ i, ContinuousOn (f i) (Set.Icc 0 τ)) →
          ContinuousOn (fun s ↦ ∑ i : Fin d, f i s) (Set.Icc 0 τ) := fun f hf ↦
        Finset.induction_on (Finset.univ : Finset (Fin d)) (by simpa using continuousOn_const)
          (fun a s ha ih ↦ by simp_rw [Finset.sum_insert ha]; exact (hf a).add ih)
      refine (hv_c.mul (hsum _ fun i ↦ ?_)).add (continuousOn_const.mul (hsum _ fun i ↦ ?_))
      · exact (hVxx_c.clm_apply continuousOn_const).clm_apply continuousOn_const
      · exact (hVx_c.clm_apply continuousOn_const).pow 2
    have heq_Ioc : ∀ s ∈ Set.Ioc (0 : ℝ) τ, lhs s = rhs s := fun s hs ↦ by
      have hs_Icc : s ∈ Set.Icc (0 : ℝ) τ := ⟨hs.1.le, hs.2⟩
      have hs_Ioo : s ∈ Set.Ioo (0 : ℝ) (τ + 1) := ⟨hs.1, by linarith [hs.2]⟩
      have hopen : Set.Ioo (0 : ℝ) (τ + 1) ∈ 𝓝 s := Ioo_mem_nhds hs_Ioo.1 hs_Ioo.2
      have hfd_at : HasFDerivAt (Function.uncurry v)
          (fderivWithin ℝ (Function.uncurry v) S (x, s)) (x, s) := by
        have hnhds : S ∈ 𝓝 (x, s) := by
          rw [nhds_prod_eq]
          exact Filter.mem_of_superset (Filter.prod_mem_prod Filter.univ_mem hopen)
            (Set.prod_mono Subset.rfl fun r hr ↦ ⟨hr.1.le, hr.2⟩)
        exact (hcd3.differentiableOn (by decide) (x, s)
          ⟨Set.mem_univ _, hs.1.le, by linarith [hs.2]⟩).hasFDerivWithinAt.hasFDerivAt hnhds
      have hd_at : HasDerivAt (fun r ↦ v x r) (Vt (x, s)) s :=
        hfd_at.comp_hasDerivAt s ((hasDerivAt_const s x).prodMk (hasDerivAt_id s))
      have hderiv_eq : Vt (x, s) = deriv (fun r ↦ v x r) s := hd_at.deriv.symm
      rw [show lhs s = Vt (x, s) from rfl, hderiv_eq, hv_sol.2.2 x s hs_Ioo, one_div,
        hrhs_eq s hs_Icc]
    rw [hrhs_eq t t.2]
    by_cases ht0 : (t : ℝ) = 0
    · let seq : ℕ → ℝ := fun n ↦ τ / ((n : ℝ) + 1)
      have hseq_tend : Tendsto seq atTop (𝓝 (0 : ℝ)) :=
        tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      have hseq_mem : ∀ n : ℕ, seq n ∈ Set.Ioc (0 : ℝ) τ := fun n ↦ by
        have h1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
        exact ⟨div_pos hτ (by positivity), div_le_self hτ.le h1⟩
      have hseq_Icc : ∀ n : ℕ, seq n ∈ Set.Icc (0 : ℝ) τ := fun n ↦
        ⟨(hseq_mem n).1.le, (hseq_mem n).2⟩
      have hseq_nhds : Tendsto seq atTop (𝓝[Set.Icc 0 τ] 0) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hseq_tend
          (Eventually.of_forall hseq_Icc)
      have hl := (hlhs_cont 0 ⟨le_rfl, hτ.le⟩).tendsto.comp hseq_nhds
      have hr := (hrhs_cont 0 ⟨le_rfl, hτ.le⟩).tendsto.comp hseq_nhds
      have heq_seq : (lhs ∘ seq) = (rhs ∘ seq) := funext fun n ↦ heq_Ioc (seq n) (hseq_mem n)
      rw [ht0]
      exact tendsto_nhds_unique hl (heq_seq ▸ hr)
    · exact heq_Ioc t ⟨lt_of_le_of_ne t.2.1 (Ne.symm ht0), t.2.2⟩
  rw [← hVt_eq_rhs]
  exact hVt_deriv t t.2

/-- Coordinate partial-derivative map `(EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) →L[ℝ] ℝ`. -/
private def evalCoordL {d : ℕ} (i : Fin d) :
    (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) →L[ℝ] ℝ :=
  ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i (1 : ℝ))

/-- Spatial Laplacian linear map. -/
private def lapOpL (d : ℕ) :
    (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) →L[ℝ] ℝ :=
  ∑ i : Fin d,
    (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i (1 : ℝ))).comp
      (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)
        (EuclideanSpace.single i (1 : ℝ)))
private lemma norm_evalCoordL_le {d : ℕ} (i : Fin d) : ‖evalCoordL i‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun L ↦ ?_
  calc ‖evalCoordL i L‖ = ‖L (EuclideanSpace.single i 1)‖ := rfl
    _ ≤ ‖L‖ * ‖(EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin d))‖ := L.le_opNorm _
    _ = 1 * ‖L‖ := by simp [PiLp.norm_single]
private lemma norm_lapOpL_le (d : ℕ) : ‖lapOpL d‖ ≤ (d : ℝ) := by
  refine ContinuousLinearMap.opNorm_le_bound _ (Nat.cast_nonneg d) fun B ↦ ?_
  calc ‖lapOpL d B‖
      = ‖∑ i : Fin d, B (EuclideanSpace.single i 1) (EuclideanSpace.single i 1)‖ := by
        simp [lapOpL]
    _ ≤ ∑ i : Fin d, ‖B (EuclideanSpace.single i 1) (EuclideanSpace.single i 1)‖ :=
        norm_sum_le _ _
    _ ≤ ∑ _i : Fin d, ‖B‖ := Finset.sum_le_sum fun i _ ↦ by
        calc ‖B (EuclideanSpace.single i 1) (EuclideanSpace.single i 1)‖
            ≤ ‖B (EuclideanSpace.single i 1)‖ *
                ‖(EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin d))‖ :=
              (B _).le_opNorm _
          _ ≤ (‖B‖ * ‖(EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin d))‖) *
                ‖(EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin d))‖ := by
              gcongr; exact B.le_opNorm _
          _ = ‖B‖ := by simp [PiLp.norm_single]
    _ = (d : ℝ) * ‖B‖ := by simp
private lemma parabolic_operator_const_diag_apply {d : ℕ} {ε τ : ℝ} (hτ : 0 < τ)
    (w : ParabolicC2HolderSpace halfNN (EuclideanSpace ℝ (Fin d)) ℝ hτ)
    (p : slab (E := EuclideanSpace ℝ (Fin d)) 0 τ) :
    euclideanParabolicOperatorL halfNN_le_one
      (fun i j ↦ HolderSpace.const ((ε • (1 : Matrix (Fin d) (Fin d) ℝ)) i j)) 0 0 w p =
    timeDerivL w p - ε * ∑ i : Fin d,
      spatialSecondFDerivL w p (EuclideanSpace.single i 1) (EuclideanSpace.single i 1) := by
  rw [euclideanParabolicOperatorL_apply]
  have h1 : ∀ i : Fin d,
      (∑ j : Fin d, (HolderSpace.const ((ε • (1 : Matrix (Fin d) (Fin d) ℝ)) i j) :
        HolderSpace halfNN (slab (E := EuclideanSpace ℝ (Fin d)) 0 τ) ℝ) p *
        spatialSecondFDerivL w p (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) =
      ε * spatialSecondFDerivL w p
        (EuclideanSpace.single i 1) (EuclideanSpace.single i 1) := fun i ↦ by
    simp [Matrix.one_apply]
  have h2 : (∑ i : Fin d, ((0 : Fin d → HolderSpace halfNN
      (slab (E := EuclideanSpace ℝ (Fin d)) 0 τ) ℝ) i) p *
      spatialFDerivL w p (EuclideanSpace.single i 1)) = 0 := by simp
  have h3 : ((0 : HolderSpace halfNN
      (slab (E := EuclideanSpace ℝ (Fin d)) 0 τ) ℝ) p) * w p = 0 := by simp
  simp only [h1, ← Finset.mul_sum]
  rw [h2, h3, add_zero, add_zero]
private lemma parabolic_cutoff_pointwise_derivs {d : ℕ} {m ε τ : ℝ} (hτ : 0 < τ)
    {v : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    (hv_sol : _root_.PorousMedium.IsClassicalPressureSolOn d m (τ + 1) v)
    (x₀ : EuclideanSpace ℝ (Fin d)) {r' : ℝ}
    (u : ParabolicC2HolderSpace halfNN (EuclideanSpace ℝ (Fin d)) ℝ hτ)
    (h_agree : ∀ p : slab (E := EuclideanSpace ℝ (Fin d)) 0 τ,
      dist (p : ParabolicSpaceTime (EuclideanSpace ℝ (Fin d))).space x₀ ≤ r' →
        u p = v (p : ParabolicSpaceTime (EuclideanSpace ℝ (Fin d))).space
          (p : ParabolicSpaceTime (EuclideanSpace ℝ (Fin d))).time - ε)
    (p : slab (E := EuclideanSpace ℝ (Fin d)) 0 τ)
    (hp : dist (p : ParabolicSpaceTime (EuclideanSpace ℝ (Fin d))).space x₀ < r') :
    let x := (p : ParabolicSpaceTime (EuclideanSpace ℝ (Fin d))).space
    let t := (p : ParabolicSpaceTime (EuclideanSpace ℝ (Fin d))).time
    u p = v x t - ε ∧
    timeDerivL u p = v x t * Δ (fun y ↦ v y t) x +
      (m - 1)⁻¹ * _root_.PorousMedium.gradNormSq (fun y ↦ v y t) x ∧
    (∑ i : Fin d,
      spatialSecondFDerivL u p (EuclideanSpace.single i 1) (EuclideanSpace.single i 1)) =
      Δ (fun y ↦ v y t) x ∧
    (∑ i : Fin d, (spatialFDerivL u p (EuclideanSpace.single i 1)) ^ 2) =
      _root_.PorousMedium.gradNormSq (fun y ↦ v y t) x := by
  dsimp only
  let x := (p : ParabolicSpaceTime (EuclideanSpace ℝ (Fin d))).space
  let t := slabTime p
  have hp_eq : slabMk x t = p := slabMk_space_slabTime p
  have ht_coe : (t : ℝ) = (p : ParabolicSpaceTime (EuclideanSpace ℝ (Fin d))).time := by
    rw [← hp_eq, time_slabMk]
  have hu_p : u p = v x t - ε := by
    rw [← hp_eq]
    simpa [space_slabMk, time_slabMk] using
      h_agree (slabMk x t) (by rw [space_slabMk]; exact hp.le)
  have hDu_ev : (fun y : EuclideanSpace ℝ (Fin d) ↦ spatialFDerivL u (slabMk y t)) =ᶠ[𝓝 x]
      fderiv ℝ (fun y : EuclideanSpace ℝ (Fin d) ↦ v y t) := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hp] with y hy
    have hev_y : (fun z : EuclideanSpace ℝ (Fin d) ↦ u (slabMk z t)) =ᶠ[𝓝 y]
        (fun z : EuclideanSpace ℝ (Fin d) ↦ v z t - ε) := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hy] with z hz
      simpa [space_slabMk, time_slabMk] using
        h_agree (slabMk z t) (by rw [space_slabMk]; exact hz.le)
    have hfd1 : fderiv ℝ (fun z : EuclideanSpace ℝ (Fin d) ↦ u (slabMk z t)) y =
        spatialFDerivL u (slabMk y t) := (u.hasSpatialFDerivAt t y).fderiv
    have hfd2 : fderiv ℝ (fun z ↦ v z t - ε) y = fderiv ℝ (fun z ↦ v z t) y := by
      have hcd_on : ContDiffOn ℝ ∞ (fun z : EuclideanSpace ℝ (Fin d) ↦ v z t) Set.univ :=
        hv_sol.1.comp (contDiffOn_id.prodMk contDiffOn_const)
          (fun z _ ↦ ⟨Set.mem_univ z, t.2.1, by linarith [t.2.2]⟩)
      exact (((contDiffOn_univ.mp hcd_on).differentiable (by simp) y).hasFDerivAt.sub_const
        ε).fderiv
    rw [← hfd1, hev_y.fderiv_eq, hfd2]
  have hDu_p : spatialFDerivL u p = fderiv ℝ (fun y ↦ v y t) x := by
    rw [← hp_eq]; exact hDu_ev.eq_of_nhds
  have hD2u_p : spatialSecondFDerivL u p = fderiv ℝ (fderiv ℝ (fun y ↦ v y t)) x := by
    rw [← hp_eq, ← (u.hasSpatialSecondFDerivAt t x).fderiv]; exact hDu_ev.fderiv_eq
  have hdt_p : timeDerivL u p =
      v x t * Δ (fun y ↦ v y t) x +
        (m - 1)⁻¹ * _root_.PorousMedium.gradNormSq (fun y ↦ v y t) x := by
    have h1 : HasDerivWithinAt (fun s ↦ v x s - ε) (timeDerivL u (slabMk x t)) (Set.Icc 0 τ) t :=
      (u.hasTimeDerivWithinAt x t).congr_of_mem (fun s hs ↦ by
        simp only [timeExtension_def, projIcc_of_mem hτ.le hs]; symm
        simpa [space_slabMk, time_slabMk] using
          h_agree (slabMk x ⟨s, hs⟩) (by rw [space_slabMk]; exact hp.le)) t.2
    have h2 : HasDerivWithinAt (fun s ↦ v x s - ε)
        (v x t * Δ (fun y ↦ v y t) x +
          (m - 1)⁻¹ * _root_.PorousMedium.gradNormSq (fun y ↦ v y t) x) (Set.Icc 0 τ) t :=
      (pme_pde_hasDerivWithinAt_Icc hτ hv_sol x t).sub_const ε
    rw [← hp_eq, ← h1.derivWithin (uniqueDiffOn_Icc hτ t t.2),
      h2.derivWithin (uniqueDiffOn_Icc hτ t t.2)]
  have hlap_u : ∑ i : Fin d,
      spatialSecondFDerivL u p (EuclideanSpace.single i 1) (EuclideanSpace.single i 1) =
      Δ (fun y ↦ v y t) x := by
    rw [← TauCeti.PDE.sum_diag_hessianMatrix_eq_laplacian]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [TauCeti.PDE.hessianMatrix_apply, hD2u_p]
  have hgrad_u : ∑ i : Fin d, (spatialFDerivL u p (EuclideanSpace.single i 1)) ^ 2 =
      _root_.PorousMedium.gradNormSq (fun y ↦ v y t) x := by
    rw [_root_.PorousMedium.gradNormSq_def]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [_root_.PorousMedium.pDeriv_def, hDu_p]
  rw [← ht_coe]
  exact ⟨hu_p, hdt_p, hlap_u, hgrad_u⟩
private lemma parabolic_operator_cutoff_identity {d : ℕ} {m ε τ : ℝ} (hτ : 0 < τ)
    {v : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    (hv_sol : _root_.PorousMedium.IsClassicalPressureSolOn d m (τ + 1) v)
    (x₀ : EuclideanSpace ℝ (Fin d)) {r' : ℝ}
    (χ u : ParabolicC2HolderSpace halfNN (EuclideanSpace ℝ (Fin d)) ℝ hτ)
    (h_agree : ∀ p : slab (E := EuclideanSpace ℝ (Fin d)) 0 τ,
      dist (p : ParabolicSpaceTime (EuclideanSpace ℝ (Fin d))).space x₀ ≤ r' →
        u p = v (p : ParabolicSpaceTime (EuclideanSpace ℝ (Fin d))).space
          (p : ParabolicSpaceTime (EuclideanSpace ℝ (Fin d))).time - ε)
    (hχ_zero : ∀ p : slab (E := EuclideanSpace ℝ (Fin d)) 0 τ,
      r' ≤ dist (p : ParabolicSpaceTime (EuclideanSpace ℝ (Fin d))).space x₀ → χ p = 0)
    (hχ_t : timeDerivL χ = 0) :
    let mul := ContinuousLinearMap.mul ℝ ℝ
    let lapU := HolderSpace.compLeftL (lapOpL d) (spatialSecondFDerivL u)
    let lapχ := HolderSpace.compLeftL (lapOpL d) (spatialSecondFDerivL χ)
    let ui := fun i : Fin d ↦
      HolderSpace.compLeftL (evalCoordL i) (spatialFDerivHolderL halfNN_le_one u)
    let χi := fun i : Fin d ↦
      HolderSpace.compLeftL (evalCoordL i) (spatialFDerivHolderL halfNN_le_one χ)
    euclideanParabolicOperatorL halfNN_le_one
      (fun i j ↦ HolderSpace.const ((ε • (1 : Matrix (Fin d) (Fin d) ℝ)) i j)) 0 0
      (mul.compParabolicC2Holder₂ halfNN_le_one χ u) =
    mul.compHolder₂ (valueHolderL halfNN_le_one χ)
      (mul.compHolder₂ (valueHolderL halfNN_le_one u) lapU) +
    (m - 1)⁻¹ • ∑ i : Fin d, mul.compHolder₂ (valueHolderL halfNN_le_one χ)
      (mul.compHolder₂ (ui i) (ui i)) -
    ε • mul.compHolder₂ lapχ (valueHolderL halfNN_le_one u) -
    (2 * ε) • ∑ i : Fin d, mul.compHolder₂ (χi i) (ui i) := by
  intro mul lapU lapχ ui χi
  ext p
  have hχt_p : timeDerivL χ p = 0 := by rw [hχ_t]; rfl
  have hlhs : euclideanParabolicOperatorL halfNN_le_one
      (fun i j ↦ HolderSpace.const ((ε • (1 : Matrix (Fin d) (Fin d) ℝ)) i j)) 0 0
      (mul.compParabolicC2Holder₂ halfNN_le_one χ u) p =
      χ p * (timeDerivL u p - ε * ∑ i : Fin d,
        spatialSecondFDerivL u p (EuclideanSpace.single i 1) (EuclideanSpace.single i 1)) -
      ε * (∑ i : Fin d,
        spatialSecondFDerivL χ p (EuclideanSpace.single i 1) (EuclideanSpace.single i 1)) * u p -
      (2 * ε) * ∑ i : Fin d,
        spatialFDerivL χ p (EuclideanSpace.single i 1) *
          spatialFDerivL u p (EuclideanSpace.single i 1) := by
    rw [parabolic_operator_const_diag_apply]
    have hdt : timeDerivL (mul.compParabolicC2Holder₂ halfNN_le_one χ u) p =
        χ p * timeDerivL u p := by
      have h := mul.timeDerivL_compParabolicC2Holder₂ (hα := halfNN_le_one) χ u p
      simp only [mul, ContinuousLinearMap.mul_apply', hχt_p, zero_mul, add_zero] at h; exact h
    have hd2 : ∀ i : Fin d,
        spatialSecondFDerivL (mul.compParabolicC2Holder₂ halfNN_le_one χ u) p
          (EuclideanSpace.single i 1) (EuclideanSpace.single i 1) =
        χ p * spatialSecondFDerivL u p (EuclideanSpace.single i 1) (EuclideanSpace.single i 1) +
        2 * (spatialFDerivL χ p (EuclideanSpace.single i 1) *
          spatialFDerivL u p (EuclideanSpace.single i 1)) +
        spatialSecondFDerivL χ p (EuclideanSpace.single i 1) (EuclideanSpace.single i 1) * u p :=
      fun i ↦ by
        have h := mul.spatialSecondFDerivL_compParabolicC2Holder₂
          (hα := halfNN_le_one) χ u p (EuclideanSpace.single i 1) (EuclideanSpace.single i 1)
        simp only [mul, ContinuousLinearMap.mul_apply'] at h; linarith only [h]
    rw [hdt]; simp_rw [hd2]
    simp only [mul_add, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]; ring
  have h1 : (mul.compHolder₂ (valueHolderL halfNN_le_one χ)
      (mul.compHolder₂ (valueHolderL halfNN_le_one u) lapU)) p =
      χ p * (u p * ∑ i : Fin d,
        spatialSecondFDerivL u p (EuclideanSpace.single i 1) (EuclideanSpace.single i 1)) := by
    simp [mul, lapU, lapOpL, ← Finset.mul_sum]
  have h2 : ((m - 1)⁻¹ • ∑ i : Fin d, mul.compHolder₂ (valueHolderL halfNN_le_one χ)
      (mul.compHolder₂ (ui i) (ui i))) p =
      χ p * ((m - 1)⁻¹ * ∑ i : Fin d, (spatialFDerivL u p (EuclideanSpace.single i 1)) ^ 2) := by
    simp only [HolderSpace.smul_apply, HolderSpace.sum_apply, ContinuousLinearMap.compHolder₂_apply,
      valueHolderL_apply, ContinuousLinearMap.mul_apply', smul_eq_mul, mul, ui,
      HolderSpace.compLeftL_apply, spatialFDerivHolderL_apply, evalCoordL,
      ContinuousLinearMap.apply_apply, ← sq, ← Finset.mul_sum]; ring
  have h3 : (ε • mul.compHolder₂ lapχ (valueHolderL halfNN_le_one u)) p =
      ε * (∑ i : Fin d, spatialSecondFDerivL χ p (EuclideanSpace.single i 1)
        (EuclideanSpace.single i 1)) * u p := by
    simp only [HolderSpace.smul_apply, ContinuousLinearMap.compHolder₂_apply, valueHolderL_apply,
      ContinuousLinearMap.mul_apply', smul_eq_mul, mul, lapχ, HolderSpace.compLeftL_apply, lapOpL,
      FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.apply_apply]; ring
  have h4 : ((2 * ε) • ∑ i : Fin d, mul.compHolder₂ (χi i) (ui i)) p =
      (2 * ε) * ∑ i : Fin d, spatialFDerivL χ p (EuclideanSpace.single i 1) *
        spatialFDerivL u p (EuclideanSpace.single i 1) := by simp [mul, χi, ui, evalCoordL]
  rw [hlhs, HolderSpace.sub_apply, HolderSpace.sub_apply, HolderSpace.add_apply, h1, h2, h3, h4]
  congr 1; congr 1
  by_cases hp : dist (p : ParabolicSpaceTime (EuclideanSpace ℝ (Fin d))).space x₀ < r'
  · obtain ⟨hu_p, hdt_p, hlap_u, hgrad_u⟩ :=
      parabolic_cutoff_pointwise_derivs hτ hv_sol x₀ u h_agree p hp
    rw [hu_p, hdt_p, hlap_u, hgrad_u]
    generalize χ p = a
    generalize v (p : ParabolicSpaceTime (EuclideanSpace ℝ (Fin d))).space
      (p : ParabolicSpaceTime (EuclideanSpace ℝ (Fin d))).time = b
    generalize Δ (fun y ↦ v y (p : ParabolicSpaceTime (EuclideanSpace ℝ (Fin d))).time)
      (p : ParabolicSpaceTime (EuclideanSpace ℝ (Fin d))).space = l
    generalize _root_.PorousMedium.gradNormSq
      (fun y ↦ v y (p : ParabolicSpaceTime (EuclideanSpace ℝ (Fin d))).time)
      (p : ParabolicSpaceTime (EuclideanSpace ℝ (Fin d))).space = g
    ring
  · rw [hχ_zero p (not_lt.mp hp)]; simp only [zero_mul, add_zero]

/-! ### 2. Scale-Invariant Norm Bounds on the Four Localized RHS Terms -/

private lemma holderSpace_norm_compLeftL_le {X Y Y' : Type*} [MetricSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Y'] [NormedSpace ℝ Y']
    {α : ℝ≥0} (L : Y →L[ℝ] Y') (f : HolderSpace α X Y) :
    ‖(HolderSpace.compLeftL L f).toBoundedContinuousFunction‖ ≤
        ‖L‖ * ‖f.toBoundedContinuousFunction‖ ∧
      (nnHolderNorm α (HolderSpace.compLeftL L f : X → Y') : ℝ) ≤
        ‖L‖ * (nnHolderNorm α (f : X → Y) : ℝ) := by
  constructor
  · refine (BoundedContinuousFunction.norm_le (by positivity)).2 fun p ↦ ?_
    rw [HolderSpace.toBoundedContinuousFunction_apply, HolderSpace.compLeftL_apply]
    have hfp : ‖f p‖ ≤ ‖f.toBoundedContinuousFunction‖ := by
      simpa [HolderSpace.toBoundedContinuousFunction_apply] using
        f.toBoundedContinuousFunction.norm_coe_le_norm p
    exact (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left hfp (norm_nonneg L))
  · have hH : HolderWith (‖L‖₊ * nnHolderNorm α (f : X → Y))
        α (HolderSpace.compLeftL L f : X → Y') := fun p q ↦ by
      rw [HolderSpace.compLeftL_apply, HolderSpace.compLeftL_apply, ENNReal.coe_mul, mul_assoc]
      exact (L.lipschitzWith.edist_le_mul (f p) (f q)).trans (by gcongr; exact f.holderWith p q)
    exact_mod_cast hH.nnholderNorm_le

private lemma spatialFDeriv_sq_mul_rho_inv_half_le {d : ℕ} {τ : ℝ} {hτ : 0 < τ}
    (u : ParabolicC2HolderSpace halfNN (E d) ℝ hτ)
    {η ρ : ℝ} (hη : 0 < η) (hρ : 0 < ρ) (hu_val : ‖valueL u‖ ≤ η) :
    ρ ^ (-(1 / 2 : ℝ)) * ‖spatialFDerivL u‖ ^ 2 ≤
      1296 * (η ^ 2 * ρ ^ (-(5 / 2 : ℝ)) + η * ‖u‖) := by
  by_cases hN0 : ‖u‖ = 0
  · have hu0 : u = 0 := norm_eq_zero.mp hN0
    rw [hu0, map_zero, norm_zero, sq, mul_zero, mul_zero]
    positivity
  · have hN : 0 < ‖u‖ := lt_of_le_of_ne (norm_nonneg u) (Ne.symm hN0)
    set t : ℝ := (η / ‖u‖) ^ (2 / 5 : ℝ)
    have ht_pos : 0 < t := Real.rpow_pos_of_pos (div_pos hη hN) _
    have hM1 := norm_spatialFDeriv_scale_le u ht_pos
    have ht1 : η / t = η ^ (3 / 5 : ℝ) * ‖u‖ ^ (2 / 5 : ℝ) := by
      have hη_pow : (0 : ℝ) < η ^ (2 / 5 : ℝ) := Real.rpow_pos_of_pos hη _
      have hN_pow : (0 : ℝ) < ‖u‖ ^ (2 / 5 : ℝ) := Real.rpow_pos_of_pos hN _
      rw [show t = η ^ (2 / 5 : ℝ) / ‖u‖ ^ (2 / 5 : ℝ) from Real.div_rpow hη.le hN.le _]
      field_simp [hη_pow.ne', hN_pow.ne']
      rw [← Real.rpow_add hη]; norm_num
    have ht2 : t ^ (3 / 2 : ℝ) * ‖u‖ = η ^ (3 / 5 : ℝ) * ‖u‖ ^ (2 / 5 : ℝ) := by
      have h3 : (2 / 5 : ℝ) * (3 / 2 : ℝ) = 3 / 5 := by norm_num
      have hN_pow : (0 : ℝ) < ‖u‖ ^ (3 / 5 : ℝ) := Real.rpow_pos_of_pos hN _
      rw [← Real.rpow_mul (div_nonneg hη.le hN.le), h3, Real.div_rpow hη.le hN.le _]
      field_simp [hN_pow.ne']
      rw [← Real.rpow_add hN]; norm_num
    have hDu_le : ‖spatialFDerivL u‖ ≤ 36 * (η ^ (3 / 5 : ℝ) * ‖u‖ ^ (2 / 5 : ℝ)) := by
      calc ‖spatialFDerivL u‖
          ≤ 34 * ‖valueL u‖ / t + 2 * t ^ (3 / 2 : ℝ) * ‖u‖ := hM1
        _ ≤ 34 * η / t + 2 * t ^ (3 / 2 : ℝ) * ‖u‖ := by gcongr
        _ = 34 * (η / t) + 2 * (t ^ (3 / 2 : ℝ) * ‖u‖) := by ring
        _ = 36 * (η ^ (3 / 5 : ℝ) * ‖u‖ ^ (2 / 5 : ℝ)) := by rw [ht1, ht2]; ring
    have hDu_sq : ‖spatialFDerivL u‖ ^ 2 ≤ 1296 * (η ^ (6 / 5 : ℝ) * ‖u‖ ^ (4 / 5 : ℝ)) := by
      have hsq := pow_le_pow_left₀ (norm_nonneg _) hDu_le 2
      have h1 : (η ^ (3 / 5 : ℝ) * ‖u‖ ^ (2 / 5 : ℝ)) ^ 2 =
          η ^ (6 / 5 : ℝ) * ‖u‖ ^ (4 / 5 : ℝ) := by
        rw [mul_pow, ← Real.rpow_natCast (η ^ _), ← Real.rpow_mul hη.le,
          ← Real.rpow_natCast (‖u‖ ^ _), ← Real.rpow_mul hN.le]
        norm_num
      calc ‖spatialFDerivL u‖ ^ 2
          ≤ (36 * (η ^ (3 / 5 : ℝ) * ‖u‖ ^ (2 / 5 : ℝ))) ^ 2 := hsq
        _ = 1296 * (η ^ (3 / 5 : ℝ) * ‖u‖ ^ (2 / 5 : ℝ)) ^ 2 := by ring
        _ = 1296 * (η ^ (6 / 5 : ℝ) * ‖u‖ ^ (4 / 5 : ℝ)) := by rw [h1]
    have hAM : ρ ^ (-(1 / 2 : ℝ)) * (η ^ (6 / 5 : ℝ) * ‖u‖ ^ (4 / 5 : ℝ)) ≤
        η ^ 2 * ρ ^ (-(5 / 2 : ℝ)) + η * ‖u‖ := by
      have hy := Real.geom_mean_le_arith_mean2_weighted (by norm_num : (0 : ℝ) ≤ 1 / 5)
        (by norm_num : (0 : ℝ) ≤ 4 / 5) (show 0 ≤ η ^ 2 * ρ ^ (-(5 / 2 : ℝ)) by positivity)
        (show 0 ≤ η * ‖u‖ by positivity) (by norm_num)
      have hl : (η ^ 2 * ρ ^ (-(5 / 2 : ℝ))) ^ (1 / 5 : ℝ) * (η * ‖u‖) ^ (4 / 5 : ℝ) =
          ρ ^ (-(1 / 2 : ℝ)) * (η ^ (6 / 5 : ℝ) * ‖u‖ ^ (4 / 5 : ℝ)) := by
        rw [Real.mul_rpow (sq_nonneg η) (Real.rpow_nonneg hρ.le _),
          Real.mul_rpow hη.le hN.le, ← Real.rpow_natCast η 2,
          ← Real.rpow_mul hη.le, ← Real.rpow_mul hρ.le]
        have hsum : η ^ ((2 : ℝ) * (1 / 5 : ℝ)) * η ^ (4 / 5 : ℝ) = η ^ (6 / 5 : ℝ) := by
          rw [← Real.rpow_add hη]; norm_num
        have hrho : ρ ^ (-(5 / 2 : ℝ) * (1 / 5 : ℝ)) = ρ ^ (-(1 / 2 : ℝ)) := by norm_num
        rw [hrho]
        calc η ^ ((2 : ℝ) * (1 / 5 : ℝ)) * ρ ^ (-(1 / 2 : ℝ)) *
              (η ^ (4 / 5 : ℝ) * ‖u‖ ^ (4 / 5 : ℝ))
            = ρ ^ (-(1 / 2 : ℝ)) * ((η ^ ((2 : ℝ) * (1 / 5 : ℝ)) * η ^ (4 / 5 : ℝ)) *
                ‖u‖ ^ (4 / 5 : ℝ)) := by ring
          _ = ρ ^ (-(1 / 2 : ℝ)) * (η ^ (6 / 5 : ℝ) * ‖u‖ ^ (4 / 5 : ℝ)) := by rw [hsum]
      rw [hl] at hy
      have h1 : 0 ≤ η ^ 2 * ρ ^ (-(5 / 2 : ℝ)) := by positivity
      have h2 : 0 ≤ η * ‖u‖ := by positivity
      linarith only [hy, h1, h2]
    calc ρ ^ (-(1 / 2 : ℝ)) * ‖spatialFDerivL u‖ ^ 2
        ≤ ρ ^ (-(1 / 2 : ℝ)) * (1296 * (η ^ (6 / 5 : ℝ) * ‖u‖ ^ (4 / 5 : ℝ))) := by gcongr
      _ = 1296 * (ρ ^ (-(1 / 2 : ℝ)) * (η ^ (6 / 5 : ℝ) * ‖u‖ ^ (4 / 5 : ℝ))) := by ring
      _ ≤ 1296 * (η ^ 2 * ρ ^ (-(5 / 2 : ℝ)) + η * ‖u‖) := by gcongr

private lemma norm_rhs_term1_le {d : ℕ} {τ : ℝ} {hτ : 0 < τ}
    {C_χ η ρ : ℝ} (hC_χ : 1 ≤ C_χ) (hη : 0 < η) (hη1 : η ≤ 1) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1)
    (χ u : ParabolicC2HolderSpace halfNN (E d) ℝ hτ)
    (hu_val : ‖valueL u‖ ≤ η) (hχ_v : ‖valueL χ‖ ≤ 1)
    (hχ_vh : (nnHolderNorm halfNN (valueL χ : slab (E := E d) 0 τ → ℝ) : ℝ) ≤
      C_χ * ρ ^ (-(1 / 2 : ℝ))) :
    let mul := ContinuousLinearMap.mul ℝ ℝ
    let lapU := HolderSpace.compLeftL (lapOpL d) (spatialSecondFDerivL u)
    ‖mul.compHolder₂ (valueHolderL halfNN_le_one χ)
        (mul.compHolder₂ (valueHolderL halfNN_le_one u) lapU)‖ ≤
      (d : ℝ) * C_χ * (1502 + 48 * (2 / τ) ^ (5 / 4 : ℝ)) * η * ‖u‖ +
      (d : ℝ) * C_χ * (1532 + 48 * (2 / τ) ^ (5 / 4 : ℝ)) * η * ρ ^ (-(5 / 2 : ℝ)) := by
  intro mul lapU
  have hrho_m52 : 1 ≤ ρ ^ (-(5 / 2 : ℝ)) := by
    rw [← Real.one_rpow (-(5 / 2 : ℝ))]
    exact Real.rpow_le_rpow_of_nonpos hρ0 hρ1 (by norm_num)
  have hχv_sup : ‖(valueHolderL halfNN_le_one χ).toBoundedContinuousFunction‖ ≤ 1 := by
    rwa [toBoundedContinuousFunction_valueHolderL]
  have hχv_semi : (nnHolderNorm halfNN
      (valueHolderL halfNN_le_one χ : slab (E := E d) 0 τ → ℝ) : ℝ) ≤
      C_χ * ρ ^ (-(1 / 2 : ℝ)) := by
    rwa [← HolderSpace.coe_toBoundedContinuousFunction, toBoundedContinuousFunction_valueHolderL]
  have hlapU_b := holderSpace_norm_compLeftL_le (lapOpL d) (spatialSecondFDerivL u)
  have hlapU_sup : ‖lapU.toBoundedContinuousFunction‖ ≤
      (d : ℝ) * ‖(spatialSecondFDerivL u).toBoundedContinuousFunction‖ :=
    hlapU_b.1.trans (mul_le_mul_of_nonneg_right (norm_lapOpL_le d) (norm_nonneg _))
  have hlapU_semi : (nnHolderNorm halfNN (lapU : slab (E := E d) 0 τ → ℝ) : ℝ) ≤
      (d : ℝ) * (nnHolderNorm halfNN (spatialSecondFDerivL u : _ → _) : ℝ) :=
    hlapU_b.2.trans (mul_le_mul_of_nonneg_right (norm_lapOpL_le d) (NNReal.coe_nonneg _))
  have hlapU_norm : ‖lapU‖ ≤ (d : ℝ) * ‖u‖ := by
    have hD2_le : ‖spatialSecondFDerivL u‖ ≤ ‖u‖ := by
      rw [ParabolicC2HolderSpace.norm_def, HolderSpace.norm_def]
      linarith only [norm_nonneg (valueL u), norm_nonneg (spatialFDerivL u),
        norm_nonneg (timeDerivL u).toBoundedContinuousFunction,
        NNReal.coe_nonneg (nnHolderNorm halfNN
          ((timeDerivL u).toBoundedContinuousFunction : _ → _))]
    rw [HolderSpace.norm_def, HolderSpace.coe_toBoundedContinuousFunction]
    have hD2_norm : ‖spatialSecondFDerivL u‖ =
        ‖(spatialSecondFDerivL u).toBoundedContinuousFunction‖ +
          (nnHolderNorm halfNN (spatialSecondFDerivL u : _ → _) : ℝ) := by
      rw [HolderSpace.norm_def, HolderSpace.coe_toBoundedContinuousFunction]
    calc ‖lapU.toBoundedContinuousFunction‖ +
            (nnHolderNorm halfNN (lapU : slab (E := E d) 0 τ → ℝ) : ℝ)
        ≤ (d : ℝ) * ‖(spatialSecondFDerivL u).toBoundedContinuousFunction‖ +
            (d : ℝ) * (nnHolderNorm halfNN (spatialSecondFDerivL u : _ → _) : ℝ) :=
          add_le_add hlapU_sup hlapU_semi
      _ = (d : ℝ) * ‖spatialSecondFDerivL u‖ := by rw [hD2_norm]; ring
      _ ≤ (d : ℝ) * ‖u‖ := mul_le_mul_of_nonneg_left hD2_le (Nat.cast_nonneg d)
  have ht1_uLap : ‖mul.compHolder₂ (valueHolderL halfNN_le_one u) lapU‖ ≤
      (d : ℝ) * (1500 + 48 * (2 / τ) ^ (5 / 4 : ℝ)) * η * (‖u‖ + η) :=
    norm_value_mul_laplacian_le u hη.le hu_val lapU hlapU_sup hlapU_norm
  have ht1_uLap_sup :
      ‖(mul.compHolder₂ (valueHolderL halfNN_le_one u) lapU).toBoundedContinuousFunction‖ ≤
      (d : ℝ) * η * (32 * η / ρ ^ 2 + 2 * ρ ^ (1 / 2 : ℝ) * ‖u‖) := by
    refine (BoundedContinuousFunction.norm_le (by positivity)).2 fun p ↦ ?_
    rw [HolderSpace.toBoundedContinuousFunction_apply, ContinuousLinearMap.compHolder₂_apply,
      valueHolderL_apply, ContinuousLinearMap.mul_apply', norm_mul]
    have hup : ‖u p‖ ≤ η := (valueL u).norm_coe_le_norm p |>.trans hu_val
    have hlp : ‖lapU p‖ ≤ (d : ℝ) * (32 * η / ρ ^ 2 + 2 * ρ ^ (1 / 2 : ℝ) * ‖u‖) := by
      calc ‖lapU p‖ ≤ ‖lapU.toBoundedContinuousFunction‖ := by
            simpa [HolderSpace.toBoundedContinuousFunction_apply] using
              lapU.toBoundedContinuousFunction.norm_coe_le_norm p
        _ ≤ (d : ℝ) * ‖(spatialSecondFDerivL u).toBoundedContinuousFunction‖ := hlapU_sup
        _ ≤ (d : ℝ) * (32 * ‖valueL u‖ / ρ ^ 2 + 2 * ρ ^ (1 / 2 : ℝ) * ‖u‖) :=
            mul_le_mul_of_nonneg_left (norm_spatialSecondFDeriv_scale_le u hρ0) (Nat.cast_nonneg d)
        _ ≤ (d : ℝ) * (32 * η / ρ ^ 2 + 2 * ρ ^ (1 / 2 : ℝ) * ‖u‖) := by gcongr
    calc ‖u p‖ * ‖lapU p‖
        ≤ η * ((d : ℝ) * (32 * η / ρ ^ 2 + 2 * ρ ^ (1 / 2 : ℝ) * ‖u‖)) :=
          mul_le_mul hup hlp (norm_nonneg _) hη.le
      _ = (d : ℝ) * η * (32 * η / ρ ^ 2 + 2 * ρ ^ (1 / 2 : ℝ) * ‖u‖) := by ring
  have hsplit := norm_holder_mul_le_split (valueHolderL halfNN_le_one χ)
    (mul.compHolder₂ (valueHolderL halfNN_le_one u) lapU)
  have hpowA : ρ ^ (-(1 / 2 : ℝ)) / ρ ^ 2 = ρ ^ (-(5 / 2 : ℝ)) := by
    rw [← Real.rpow_natCast ρ 2, ← Real.rpow_sub hρ0]; norm_num
  have hpowB : ρ ^ (-(1 / 2 : ℝ)) * ρ ^ (1 / 2 : ℝ) = 1 := by
    rw [← Real.rpow_add hρ0]; norm_num
  have h1 : ‖(valueHolderL halfNN_le_one χ).toBoundedContinuousFunction‖ *
      ‖mul.compHolder₂ (valueHolderL halfNN_le_one u) lapU‖ ≤
      (d : ℝ) * C_χ * (1500 + 48 * (2 / τ) ^ (5 / 4 : ℝ)) * η * ‖u‖ +
      (d : ℝ) * C_χ * (1500 + 48 * (2 / τ) ^ (5 / 4 : ℝ)) * η * ρ ^ (-(5 / 2 : ℝ)) := by
    have hηsq : η * η ≤ η * ρ ^ (-(5 / 2 : ℝ)) := by
      calc η * η ≤ η * 1 := mul_le_mul_of_nonneg_left hη1 hη.le
        _ ≤ η * ρ ^ (-(5 / 2 : ℝ)) := mul_le_mul_of_nonneg_left hrho_m52 hη.le
    calc ‖(valueHolderL halfNN_le_one χ).toBoundedContinuousFunction‖ *
            ‖mul.compHolder₂ (valueHolderL halfNN_le_one u) lapU‖
        ≤ 1 * ((d : ℝ) * (1500 + 48 * (2 / τ) ^ (5 / 4 : ℝ)) * η * (‖u‖ + η)) :=
          mul_le_mul hχv_sup ht1_uLap (norm_nonneg _) zero_le_one
      _ ≤ C_χ * ((d : ℝ) * (1500 + 48 * (2 / τ) ^ (5 / 4 : ℝ)) * η * (‖u‖ + η)) :=
          mul_le_mul_of_nonneg_right hC_χ (by positivity)
      _ = (d : ℝ) * C_χ * (1500 + 48 * (2 / τ) ^ (5 / 4 : ℝ)) * η * ‖u‖ +
            (d : ℝ) * C_χ * (1500 + 48 * (2 / τ) ^ (5 / 4 : ℝ)) * (η * η) := by ring
      _ ≤ (d : ℝ) * C_χ * (1500 + 48 * (2 / τ) ^ (5 / 4 : ℝ)) * η * ‖u‖ +
            (d : ℝ) * C_χ * (1500 + 48 * (2 / τ) ^ (5 / 4 : ℝ)) * (η * ρ ^ (-(5 / 2 : ℝ))) := by
          gcongr
      _ = _ := by ring
  have h2 : (nnHolderNorm halfNN
        (valueHolderL halfNN_le_one χ : slab (E := E d) 0 τ → ℝ) : ℝ) *
      ‖(mul.compHolder₂ (valueHolderL halfNN_le_one u) lapU).toBoundedContinuousFunction‖ ≤
      (d : ℝ) * C_χ * 2 * η * ‖u‖ + (d : ℝ) * C_χ * 32 * η * ρ ^ (-(5 / 2 : ℝ)) := by
    have hηsq : η ^ 2 ≤ η := by nlinarith only [hη, hη1]
    calc (nnHolderNorm halfNN
            (valueHolderL halfNN_le_one χ : slab (E := E d) 0 τ → ℝ) : ℝ) *
          ‖(mul.compHolder₂ (valueHolderL halfNN_le_one u) lapU).toBoundedContinuousFunction‖
        ≤ (C_χ * ρ ^ (-(1 / 2 : ℝ))) *
            ((d : ℝ) * η * (32 * η / ρ ^ 2 + 2 * ρ ^ (1 / 2 : ℝ) * ‖u‖)) :=
          mul_le_mul hχv_semi ht1_uLap_sup (norm_nonneg _) (by positivity)
      _ = (d : ℝ) * C_χ * 2 * (ρ ^ (-(1 / 2 : ℝ)) * ρ ^ (1 / 2 : ℝ)) * η * ‖u‖ +
            (d : ℝ) * C_χ * 32 * η ^ 2 * (ρ ^ (-(1 / 2 : ℝ)) / ρ ^ 2) := by ring
      _ = (d : ℝ) * C_χ * 2 * η * ‖u‖ +
            (d : ℝ) * C_χ * 32 * η ^ 2 * ρ ^ (-(5 / 2 : ℝ)) := by rw [hpowA, hpowB]; ring
      _ ≤ (d : ℝ) * C_χ * 2 * η * ‖u‖ +
            (d : ℝ) * C_χ * 32 * η * ρ ^ (-(5 / 2 : ℝ)) := by gcongr
  linarith only [hsplit, h1, h2]

private lemma norm_rhs_term2_le {d : ℕ} {m τ : ℝ} (hm : 1 < m) {hτ : 0 < τ}
    {C_χ η ρ : ℝ} (hC_χ : 1 ≤ C_χ) (hη : 0 < η) (hη1 : η ≤ 1) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1)
    (χ u : ParabolicC2HolderSpace halfNN (E d) ℝ hτ)
    (hu_val : ‖valueL u‖ ≤ η) (hχ_v : ‖valueL χ‖ ≤ 1)
    (hχ_vh : (nnHolderNorm halfNN (valueL χ : slab (E := E d) 0 τ → ℝ) : ℝ) ≤
      C_χ * ρ ^ (-(1 / 2 : ℝ))) :
    let mul := ContinuousLinearMap.mul ℝ ℝ
    let ui := fun i : Fin d ↦
      HolderSpace.compLeftL (evalCoordL i) (spatialFDerivHolderL halfNN_le_one u)
    ‖(m - 1)⁻¹ • ∑ i : Fin d, mul.compHolder₂ (valueHolderL halfNN_le_one χ)
        (mul.compHolder₂ (ui i) (ui i))‖ ≤
      (d : ℝ) * C_χ * (m - 1)⁻¹ * (15696 + 365 * (2 / τ) ^ (5 / 4 : ℝ)) * η * ‖u‖ +
      (d : ℝ) * C_χ * (m - 1)⁻¹ * (15696 + 365 * (2 / τ) ^ (5 / 4 : ℝ)) *
        η * ρ ^ (-(5 / 2 : ℝ)) := by
  intro mul ui
  have hm1 : 0 < m - 1 := sub_pos.mpr hm
  have hC_χ0 : 0 ≤ C_χ := by linarith only [hC_χ]
  have hrho_m52 : 1 ≤ ρ ^ (-(5 / 2 : ℝ)) := by
    rw [← Real.one_rpow (-(5 / 2 : ℝ))]
    exact Real.rpow_le_rpow_of_nonpos hρ0 hρ1 (by norm_num)
  have hχv_sup : ‖(valueHolderL halfNN_le_one χ).toBoundedContinuousFunction‖ ≤ 1 := by
    rwa [toBoundedContinuousFunction_valueHolderL]
  have hχv_semi : (nnHolderNorm halfNN
      (valueHolderL halfNN_le_one χ : slab (E := E d) 0 τ → ℝ) : ℝ) ≤
      C_χ * ρ ^ (-(1 / 2 : ℝ)) := by
    rwa [← HolderSpace.coe_toBoundedContinuousFunction, toBoundedContinuousFunction_valueHolderL]
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hm1.le)]
  have hsum : ‖∑ i : Fin d, mul.compHolder₂ (valueHolderL halfNN_le_one χ)
      (mul.compHolder₂ (ui i) (ui i))‖ ≤
      ∑ _i : Fin d, (C_χ * (15696 + 365 * (2 / τ) ^ (5 / 4 : ℝ)) * η * ‖u‖ +
        C_χ * (15696 + 365 * (2 / τ) ^ (5 / 4 : ℝ)) * η * ρ ^ (-(5 / 2 : ℝ))) := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    have hui_b :=
      holderSpace_norm_compLeftL_le (evalCoordL i) (spatialFDerivHolderL halfNN_le_one u)
    rw [toBoundedContinuousFunction_spatialFDerivHolderL] at hui_b
    have hui_sup : ‖(ui i).toBoundedContinuousFunction‖ ≤ ‖spatialFDerivL u‖ := by
      calc ‖(ui i).toBoundedContinuousFunction‖
          ≤ ‖evalCoordL i‖ * ‖spatialFDerivL u‖ := hui_b.1
        _ ≤ 1 * ‖spatialFDerivL u‖ :=
            mul_le_mul_of_nonneg_right (norm_evalCoordL_le i) (norm_nonneg _)
        _ = ‖spatialFDerivL u‖ := one_mul _
    have hui_semi : (nnHolderNorm halfNN (ui i : slab (E := E d) 0 τ → ℝ) : ℝ) ≤
        (nnHolderNorm halfNN (spatialFDerivL u : _ → _) : ℝ) := by
      have hDu_semi : (nnHolderNorm halfNN
          (spatialFDerivHolderL halfNN_le_one u : _ → _) : ℝ) =
          (nnHolderNorm halfNN (spatialFDerivL u : _ → _) : ℝ) := by
        rw [← HolderSpace.coe_toBoundedContinuousFunction,
          toBoundedContinuousFunction_spatialFDerivHolderL]
      calc (nnHolderNorm halfNN (ui i : slab (E := E d) 0 τ → ℝ) : ℝ)
          ≤ ‖evalCoordL i‖ * (nnHolderNorm halfNN (spatialFDerivL u : _ → _) : ℝ) := by
            simpa [hDu_semi] using hui_b.2
        _ ≤ 1 * (nnHolderNorm halfNN (spatialFDerivL u : _ → _) : ℝ) :=
            mul_le_mul_of_nonneg_right (norm_evalCoordL_le i) (NNReal.coe_nonneg _)
        _ = (nnHolderNorm halfNN (spatialFDerivL u : _ → _) : ℝ) := one_mul _
    have hsq_h : ‖mul.compHolder₂ (ui i) (ui i)‖ ≤
        (14400 + 365 * (2 / τ) ^ (5 / 4 : ℝ)) * η * (‖u‖ + η) :=
      norm_gradSq_le u hη.le hu_val (ui i) hui_sup hui_semi
    have hsq_sup : ‖(mul.compHolder₂ (ui i) (ui i)).toBoundedContinuousFunction‖ ≤
        ‖spatialFDerivL u‖ ^ 2 := by
      refine (BoundedContinuousFunction.norm_le (sq_nonneg _)).2 fun p ↦ ?_
      rw [HolderSpace.toBoundedContinuousFunction_apply, ContinuousLinearMap.compHolder₂_apply,
        ContinuousLinearMap.mul_apply', norm_mul, sq]
      have hp : ‖ui i p‖ ≤ ‖spatialFDerivL u‖ := by
        have h := (ui i).toBoundedContinuousFunction.norm_coe_le_norm p
        rw [HolderSpace.toBoundedContinuousFunction_apply] at h
        exact h.trans hui_sup
      exact mul_le_mul hp hp (norm_nonneg _) (norm_nonneg _)
    have hsplit := norm_holder_mul_le_split (valueHolderL halfNN_le_one χ)
      (mul.compHolder₂ (ui i) (ui i))
    have hηsq : η * η ≤ η * ρ ^ (-(5 / 2 : ℝ)) := by
      calc η * η ≤ η * 1 := mul_le_mul_of_nonneg_left hη1 hη.le
        _ ≤ η * ρ ^ (-(5 / 2 : ℝ)) := mul_le_mul_of_nonneg_left hrho_m52 hη.le
    have h1 : ‖(valueHolderL halfNN_le_one χ).toBoundedContinuousFunction‖ *
        ‖mul.compHolder₂ (ui i) (ui i)‖ ≤
        C_χ * (14400 + 365 * (2 / τ) ^ (5 / 4 : ℝ)) * η * ‖u‖ +
        C_χ * (14400 + 365 * (2 / τ) ^ (5 / 4 : ℝ)) * η * ρ ^ (-(5 / 2 : ℝ)) := by
      calc ‖(valueHolderL halfNN_le_one χ).toBoundedContinuousFunction‖ *
              ‖mul.compHolder₂ (ui i) (ui i)‖
          ≤ 1 * ((14400 + 365 * (2 / τ) ^ (5 / 4 : ℝ)) * η * (‖u‖ + η)) :=
            mul_le_mul hχv_sup hsq_h (norm_nonneg _) zero_le_one
        _ ≤ C_χ * ((14400 + 365 * (2 / τ) ^ (5 / 4 : ℝ)) * η * (‖u‖ + η)) :=
            mul_le_mul_of_nonneg_right hC_χ (by positivity)
        _ = C_χ * (14400 + 365 * (2 / τ) ^ (5 / 4 : ℝ)) * η * ‖u‖ +
              C_χ * (14400 + 365 * (2 / τ) ^ (5 / 4 : ℝ)) * (η * η) := by ring
        _ ≤ C_χ * (14400 + 365 * (2 / τ) ^ (5 / 4 : ℝ)) * η * ‖u‖ +
              C_χ * (14400 + 365 * (2 / τ) ^ (5 / 4 : ℝ)) * (η * ρ ^ (-(5 / 2 : ℝ))) := by
            gcongr
        _ = _ := by ring
    have h2 : (nnHolderNorm halfNN
          (valueHolderL halfNN_le_one χ : slab (E := E d) 0 τ → ℝ) : ℝ) *
        ‖(mul.compHolder₂ (ui i) (ui i)).toBoundedContinuousFunction‖ ≤
        C_χ * 1296 * η * ‖u‖ + C_χ * 1296 * η * ρ ^ (-(5 / 2 : ℝ)) := by
      have hηsq' : η ^ 2 ≤ η := by nlinarith only [hη, hη1]
      calc (nnHolderNorm halfNN
              (valueHolderL halfNN_le_one χ : slab (E := E d) 0 τ → ℝ) : ℝ) *
            ‖(mul.compHolder₂ (ui i) (ui i)).toBoundedContinuousFunction‖
          ≤ (C_χ * ρ ^ (-(1 / 2 : ℝ))) * ‖spatialFDerivL u‖ ^ 2 :=
            mul_le_mul hχv_semi hsq_sup (norm_nonneg _) (by positivity)
        _ = C_χ * (ρ ^ (-(1 / 2 : ℝ)) * ‖spatialFDerivL u‖ ^ 2) := by ring
        _ ≤ C_χ * (1296 * (η ^ 2 * ρ ^ (-(5 / 2 : ℝ)) + η * ‖u‖)) :=
            mul_le_mul_of_nonneg_left (spatialFDeriv_sq_mul_rho_inv_half_le u hη hρ0 hu_val) hC_χ0
        _ = C_χ * 1296 * η * ‖u‖ + C_χ * 1296 * η ^ 2 * ρ ^ (-(5 / 2 : ℝ)) := by ring
        _ ≤ C_χ * 1296 * η * ‖u‖ + C_χ * 1296 * η * ρ ^ (-(5 / 2 : ℝ)) := by gcongr
    linarith only [hsplit, h1, h2]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  calc (m - 1)⁻¹ * ‖∑ i : Fin d, mul.compHolder₂ (valueHolderL halfNN_le_one χ)
          (mul.compHolder₂ (ui i) (ui i))‖
      ≤ (m - 1)⁻¹ * ((d : ℝ) * (C_χ * (15696 + 365 * (2 / τ) ^ (5 / 4 : ℝ)) * η * ‖u‖ +
          C_χ * (15696 + 365 * (2 / τ) ^ (5 / 4 : ℝ)) * η * ρ ^ (-(5 / 2 : ℝ)))) :=
        mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hm1.le)
    _ = _ := by ring

private lemma norm_rhs_term3_le {d : ℕ} {ε τ : ℝ} (hε : 0 < ε) {hτ : 0 < τ}
    {C_χ η ρ θ : ℝ} (hC_χ : 1 ≤ C_χ) (hη : 0 < η) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1)
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hθτ : 2 * (θ * ρ) ^ 2 ≤ τ)
    (χ u : ParabolicC2HolderSpace halfNN (E d) ℝ hτ)
    (hu_val : ‖valueL u‖ ≤ η)
    (hχ_d2 : ‖(spatialSecondFDerivL χ).toBoundedContinuousFunction‖ ≤ C_χ * ρ ^ (-2 : ℤ))
    (hχ_d2h : (nnHolderNorm halfNN
      ((spatialSecondFDerivL χ).toBoundedContinuousFunction :
        slab (E := E d) 0 τ → E d →L[ℝ] E d →L[ℝ] ℝ) : ℝ) ≤ C_χ * ρ ^ (-(5 / 2 : ℝ))) :
    let mul := ContinuousLinearMap.mul ℝ ℝ
    let lapχ := HolderSpace.compLeftL (lapOpL d) (spatialSecondFDerivL χ)
    ‖ε • mul.compHolder₂ lapχ (valueHolderL halfNN_le_one u)‖ ≤
      3 * ε * (d : ℝ) * C_χ * θ * ‖u‖ +
      ε * (d : ℝ) * C_χ * (2 + 38 * θ ^ (-(1 / 2 : ℝ))) * η * ρ ^ (-(5 / 2 : ℝ)) := by
  intro mul lapχ
  have hC_χ0 : 0 ≤ C_χ := by linarith only [hC_χ]
  have hδ0 : 0 < θ * ρ := mul_pos hθ0 hρ0
  have hrho_m2_le : ρ ^ (-2 : ℤ) ≤ ρ ^ (-(5 / 2 : ℝ)) := by
    rw [← Real.rpow_intCast ρ (-2)]
    exact Real.rpow_le_rpow_of_exponent_ge hρ0 hρ1 (by norm_num)
  rw [norm_smul, Real.norm_of_nonneg hε.le]
  have hlapχ_b := holderSpace_norm_compLeftL_le (lapOpL d) (spatialSecondFDerivL χ)
  have hlapχ_sup : ‖lapχ.toBoundedContinuousFunction‖ ≤ (d : ℝ) * C_χ * ρ ^ (-2 : ℤ) := by
    calc ‖lapχ.toBoundedContinuousFunction‖
        ≤ ‖lapOpL d‖ * ‖(spatialSecondFDerivL χ).toBoundedContinuousFunction‖ := hlapχ_b.1
      _ ≤ (d : ℝ) * (C_χ * ρ ^ (-2 : ℤ)) :=
          mul_le_mul (norm_lapOpL_le d) hχ_d2 (norm_nonneg _) (Nat.cast_nonneg d)
      _ = (d : ℝ) * C_χ * ρ ^ (-2 : ℤ) := by ring
  have hlapχ_semi : (nnHolderNorm halfNN (lapχ : slab (E := E d) 0 τ → ℝ) : ℝ) ≤
      (d : ℝ) * C_χ * ρ ^ (-(5 / 2 : ℝ)) := by
    have hχ_d2h' : (nnHolderNorm halfNN (spatialSecondFDerivL χ : _ → _) : ℝ) ≤
        C_χ * ρ ^ (-(5 / 2 : ℝ)) := by
      rwa [← HolderSpace.coe_toBoundedContinuousFunction]
    calc (nnHolderNorm halfNN (lapχ : slab (E := E d) 0 τ → ℝ) : ℝ)
        ≤ ‖lapOpL d‖ * (nnHolderNorm halfNN (spatialSecondFDerivL χ : _ → _) : ℝ) := hlapχ_b.2
      _ ≤ (d : ℝ) * (C_χ * ρ ^ (-(5 / 2 : ℝ))) :=
          mul_le_mul (norm_lapOpL_le d) hχ_d2h' (NNReal.coe_nonneg _) (Nat.cast_nonneg d)
      _ = (d : ℝ) * C_χ * ρ ^ (-(5 / 2 : ℝ)) := by ring
  have hlapχ_norm : ‖lapχ‖ ≤ 2 * (d : ℝ) * C_χ * ρ ^ (-(5 / 2 : ℝ)) := by
    rw [HolderSpace.norm_def, HolderSpace.coe_toBoundedContinuousFunction]
    have h1 : (d : ℝ) * C_χ * ρ ^ (-2 : ℤ) ≤ (d : ℝ) * C_χ * ρ ^ (-(5 / 2 : ℝ)) := by gcongr
    linarith only [hlapχ_sup, hlapχ_semi, h1]
  have hu_sup : ‖(valueHolderL halfNN_le_one u).toBoundedContinuousFunction‖ ≤ η := by
    rwa [toBoundedContinuousFunction_valueHolderL]
  have hu_semi : (nnHolderNorm halfNN
      (valueHolderL halfNN_le_one u : slab (E := E d) 0 τ → ℝ) : ℝ) ≤
      38 * η * (θ * ρ) ^ (-(1 / 2 : ℝ)) + 3 * (θ * ρ) ^ 2 * ‖u‖ :=
    (nnHolderNorm_value_scale_le u hδ0 hθτ).trans (by gcongr)
  have hsplit := norm_holder_mul_le_split (valueHolderL halfNN_le_one u) lapχ
  have hcomm : mul.compHolder₂ lapχ (valueHolderL halfNN_le_one u) =
      mul.compHolder₂ (valueHolderL halfNN_le_one u) lapχ := by
    ext p
    simp only [ContinuousLinearMap.compHolder₂_apply, mul, ContinuousLinearMap.mul_apply']
    exact mul_comm _ _
  rw [hcomm]
  have hpow1 : ρ ^ (-2 : ℤ) * (θ * ρ) ^ (-(1 / 2 : ℝ)) =
      θ ^ (-(1 / 2 : ℝ)) * ρ ^ (-(5 / 2 : ℝ)) := by
    rw [Real.mul_rpow hθ0.le hρ0.le, ← Real.rpow_intCast ρ (-2)]
    calc ρ ^ ((-2 : ℤ) : ℝ) * (θ ^ (-(1 / 2 : ℝ)) * ρ ^ (-(1 / 2 : ℝ)))
        = θ ^ (-(1 / 2 : ℝ)) * (ρ ^ ((-2 : ℤ) : ℝ) * ρ ^ (-(1 / 2 : ℝ))) := by ring
      _ = θ ^ (-(1 / 2 : ℝ)) * ρ ^ (-(5 / 2 : ℝ)) := by
          rw [← Real.rpow_add hρ0]; norm_num
  have hpow2 : ρ ^ (-2 : ℤ) * (θ * ρ) ^ 2 = θ ^ 2 := by
    rw [zpow_neg, show (2 : ℤ) = (2 : ℕ) from rfl, zpow_natCast, mul_pow]
    field_simp [hρ0.ne']
  have hθsq : θ ^ 2 ≤ θ := by nlinarith only [hθ0, hθ1]
  have h1 : ‖(valueHolderL halfNN_le_one u).toBoundedContinuousFunction‖ * ‖lapχ‖ ≤
      2 * (d : ℝ) * C_χ * η * ρ ^ (-(5 / 2 : ℝ)) := by
    calc ‖(valueHolderL halfNN_le_one u).toBoundedContinuousFunction‖ * ‖lapχ‖
        ≤ η * (2 * (d : ℝ) * C_χ * ρ ^ (-(5 / 2 : ℝ))) :=
          mul_le_mul hu_sup hlapχ_norm (norm_nonneg _) hη.le
      _ = 2 * (d : ℝ) * C_χ * η * ρ ^ (-(5 / 2 : ℝ)) := by ring
  have h2 : (nnHolderNorm halfNN
        (valueHolderL halfNN_le_one u : slab (E := E d) 0 τ → ℝ) : ℝ) *
      ‖lapχ.toBoundedContinuousFunction‖ ≤
      3 * (d : ℝ) * C_χ * θ * ‖u‖ +
      38 * (d : ℝ) * C_χ * θ ^ (-(1 / 2 : ℝ)) * η * ρ ^ (-(5 / 2 : ℝ)) := by
    calc (nnHolderNorm halfNN
            (valueHolderL halfNN_le_one u : slab (E := E d) 0 τ → ℝ) : ℝ) *
          ‖lapχ.toBoundedContinuousFunction‖
        ≤ (38 * η * (θ * ρ) ^ (-(1 / 2 : ℝ)) + 3 * (θ * ρ) ^ 2 * ‖u‖) *
            ((d : ℝ) * C_χ * ρ ^ (-2 : ℤ)) :=
          mul_le_mul hu_semi hlapχ_sup (norm_nonneg _) (by positivity)
      _ = 3 * (d : ℝ) * C_χ * (ρ ^ (-2 : ℤ) * (θ * ρ) ^ 2) * ‖u‖ +
            38 * (d : ℝ) * C_χ * η * (ρ ^ (-2 : ℤ) * (θ * ρ) ^ (-(1 / 2 : ℝ))) := by ring
      _ = 3 * (d : ℝ) * C_χ * θ ^ 2 * ‖u‖ +
            38 * (d : ℝ) * C_χ * θ ^ (-(1 / 2 : ℝ)) * η * ρ ^ (-(5 / 2 : ℝ)) := by
          rw [hpow1, hpow2]; ring
      _ ≤ 3 * (d : ℝ) * C_χ * θ * ‖u‖ +
            38 * (d : ℝ) * C_χ * θ ^ (-(1 / 2 : ℝ)) * η * ρ ^ (-(5 / 2 : ℝ)) := by gcongr
  calc ε * ‖mul.compHolder₂ (valueHolderL halfNN_le_one u) lapχ‖
      ≤ ε * (3 * (d : ℝ) * C_χ * θ * ‖u‖ +
          (d : ℝ) * C_χ * (2 + 38 * θ ^ (-(1 / 2 : ℝ))) * η * ρ ^ (-(5 / 2 : ℝ))) := by
        refine mul_le_mul_of_nonneg_left ?_ hε.le
        linarith only [hsplit, h1, h2]
    _ = _ := by ring

private lemma norm_rhs_term4_le {d : ℕ} {ε τ : ℝ} (hε : 0 < ε) {hτ : 0 < τ}
    {C_χ η ρ θ : ℝ} (hC_χ : 1 ≤ C_χ) (hη : 0 < η) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1)
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hθτ : 2 * (θ * ρ) ^ 2 ≤ τ)
    (χ u : ParabolicC2HolderSpace halfNN (E d) ℝ hτ)
    (hu_val : ‖valueL u‖ ≤ η)
    (hχ_d : ‖spatialFDerivL χ‖ ≤ C_χ * ρ⁻¹)
    (hχ_dh : (nnHolderNorm halfNN (spatialFDerivL χ : slab (E := E d) 0 τ → E d →L[ℝ] ℝ) : ℝ) ≤
      C_χ * ρ ^ (-(3 / 2 : ℝ))) :
    let mul := ContinuousLinearMap.mul ℝ ℝ
    let ui := fun i : Fin d ↦
      HolderSpace.compLeftL (evalCoordL i) (spatialFDerivHolderL halfNN_le_one u)
    let χi := fun i : Fin d ↦
      HolderSpace.compLeftL (evalCoordL i) (spatialFDerivHolderL halfNN_le_one χ)
    ‖(2 * ε) • ∑ i : Fin d, mul.compHolder₂ (χi i) (ui i)‖ ≤
      28 * ε * (d : ℝ) * C_χ * θ * ‖u‖ +
      ε * (d : ℝ) * C_χ * (136 * θ⁻¹ + 344 * θ ^ (-(3 / 2 : ℝ))) * η * ρ ^ (-(5 / 2 : ℝ)) := by
  intro mul ui χi
  have hC_χ0 : 0 ≤ C_χ := by linarith only [hC_χ]
  have hδ0 : 0 < θ * ρ := mul_pos hθ0 hρ0
  have hrho_m1_le : ρ⁻¹ ≤ ρ ^ (-(3 / 2 : ℝ)) := by
    rw [← Real.rpow_neg_one ρ]
    exact Real.rpow_le_rpow_of_exponent_ge hρ0 hρ1 (by norm_num)
  rw [norm_smul, Real.norm_of_nonneg (by positivity)]
  have hsum : ‖∑ i : Fin d, mul.compHolder₂ (χi i) (ui i)‖ ≤
      ∑ _i : Fin d, (14 * C_χ * θ * ‖u‖ +
        C_χ * (68 * θ⁻¹ + 172 * θ ^ (-(3 / 2 : ℝ))) * η * ρ ^ (-(5 / 2 : ℝ))) := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    have hχi_b :=
      holderSpace_norm_compLeftL_le (evalCoordL i) (spatialFDerivHolderL halfNN_le_one χ)
    rw [toBoundedContinuousFunction_spatialFDerivHolderL] at hχi_b
    have hχi_sup : ‖(χi i).toBoundedContinuousFunction‖ ≤ C_χ * ρ⁻¹ :=
      hχi_b.1.trans ((mul_le_mul (norm_evalCoordL_le i) hχ_d (norm_nonneg _) zero_le_one).trans
        (by rw [one_mul]))
    have hχi_semi : (nnHolderNorm halfNN (χi i : slab (E := E d) 0 τ → ℝ) : ℝ) ≤
        C_χ * ρ ^ (-(3 / 2 : ℝ)) := by
      have hDχ_semi : (nnHolderNorm halfNN
          (spatialFDerivHolderL halfNN_le_one χ : _ → _) : ℝ) =
          (nnHolderNorm halfNN (spatialFDerivL χ : _ → _) : ℝ) := by
        rw [← HolderSpace.coe_toBoundedContinuousFunction,
          toBoundedContinuousFunction_spatialFDerivHolderL]
      rw [hDχ_semi] at hχi_b
      exact hχi_b.2.trans ((mul_le_mul (norm_evalCoordL_le i) hχ_dh (NNReal.coe_nonneg _)
        zero_le_one).trans (by rw [one_mul]))
    have hχi_norm : ‖χi i‖ ≤ 2 * C_χ * ρ ^ (-(3 / 2 : ℝ)) := by
      rw [HolderSpace.norm_def, HolderSpace.coe_toBoundedContinuousFunction]
      have hle : C_χ * ρ⁻¹ ≤ C_χ * ρ ^ (-(3 / 2 : ℝ)) := by gcongr
      linarith only [hχi_sup, hχi_semi, hle]
    have hui_b :=
      holderSpace_norm_compLeftL_le (evalCoordL i) (spatialFDerivHolderL halfNN_le_one u)
    rw [toBoundedContinuousFunction_spatialFDerivHolderL] at hui_b
    have hui_sup : ‖(ui i).toBoundedContinuousFunction‖ ≤
        34 * η / (θ * ρ) + 2 * (θ * ρ) ^ (3 / 2 : ℝ) * ‖u‖ := by
      calc ‖(ui i).toBoundedContinuousFunction‖
          ≤ ‖evalCoordL i‖ * ‖spatialFDerivL u‖ := hui_b.1
        _ ≤ 1 * ‖spatialFDerivL u‖ :=
            mul_le_mul_of_nonneg_right (norm_evalCoordL_le i) (norm_nonneg _)
        _ = ‖spatialFDerivL u‖ := one_mul _
        _ ≤ 34 * ‖valueL u‖ / (θ * ρ) + 2 * (θ * ρ) ^ (3 / 2 : ℝ) * ‖u‖ :=
            norm_spatialFDeriv_scale_le u hδ0
        _ ≤ 34 * η / (θ * ρ) + 2 * (θ * ρ) ^ (3 / 2 : ℝ) * ‖u‖ := by gcongr
    have hui_semi : (nnHolderNorm halfNN (ui i : slab (E := E d) 0 τ → ℝ) : ℝ) ≤
        172 * η * (θ * ρ) ^ (-(3 / 2 : ℝ)) + 10 * (θ * ρ) * ‖u‖ := by
      have hDu_semi : (nnHolderNorm halfNN
          (spatialFDerivHolderL halfNN_le_one u : _ → _) : ℝ) =
          (nnHolderNorm halfNN (spatialFDerivL u : _ → _) : ℝ) := by
        rw [← HolderSpace.coe_toBoundedContinuousFunction,
          toBoundedContinuousFunction_spatialFDerivHolderL]
      rw [hDu_semi] at hui_b
      calc (nnHolderNorm halfNN (ui i : slab (E := E d) 0 τ → ℝ) : ℝ)
          ≤ ‖evalCoordL i‖ * (nnHolderNorm halfNN (spatialFDerivL u : _ → _) : ℝ) := hui_b.2
        _ ≤ 1 * (nnHolderNorm halfNN (spatialFDerivL u : _ → _) : ℝ) :=
            mul_le_mul_of_nonneg_right (norm_evalCoordL_le i) (NNReal.coe_nonneg _)
        _ = (nnHolderNorm halfNN (spatialFDerivL u : _ → _) : ℝ) := one_mul _
        _ ≤ 172 * ‖valueL u‖ * (θ * ρ) ^ (-(3 / 2 : ℝ)) + 10 * (θ * ρ) * ‖u‖ :=
            nnHolderNorm_spatialFDeriv_scale_le u hδ0 hθτ
        _ ≤ 172 * η * (θ * ρ) ^ (-(3 / 2 : ℝ)) + 10 * (θ * ρ) * ‖u‖ := by gcongr
    have hsplit := norm_holder_mul_le_split (ui i) (χi i)
    have hcomm : mul.compHolder₂ (χi i) (ui i) = mul.compHolder₂ (ui i) (χi i) := by
      ext p
      simp only [ContinuousLinearMap.compHolder₂_apply, mul, ContinuousLinearMap.mul_apply']
      exact mul_comm _ _
    rw [hcomm]
    have hpowA : ρ ^ (-(3 / 2 : ℝ)) / (θ * ρ) = θ⁻¹ * ρ ^ (-(5 / 2 : ℝ)) := by
      rw [div_mul_eq_div_div, div_eq_mul_inv (ρ ^ (-(3 / 2 : ℝ)) / θ) ρ,
        div_eq_mul_inv (ρ ^ (-(3 / 2 : ℝ))) θ, ← Real.rpow_neg_one ρ]
      calc ρ ^ (-(3 / 2 : ℝ)) * θ⁻¹ * ρ ^ (-1 : ℝ)
          = θ⁻¹ * (ρ ^ (-(3 / 2 : ℝ)) * ρ ^ (-1 : ℝ)) := by ring
        _ = θ⁻¹ * ρ ^ (-(5 / 2 : ℝ)) := by rw [← Real.rpow_add hρ0]; norm_num
    have hpowB : ρ ^ (-(3 / 2 : ℝ)) * (θ * ρ) ^ (3 / 2 : ℝ) = θ ^ (3 / 2 : ℝ) := by
      rw [Real.mul_rpow hθ0.le hρ0.le]
      calc ρ ^ (-(3 / 2 : ℝ)) * (θ ^ (3 / 2 : ℝ) * ρ ^ (3 / 2 : ℝ))
          = θ ^ (3 / 2 : ℝ) * (ρ ^ (-(3 / 2 : ℝ)) * ρ ^ (3 / 2 : ℝ)) := by ring
        _ = θ ^ (3 / 2 : ℝ) := by rw [← Real.rpow_add hρ0]; norm_num
    have hpowC : ρ⁻¹ * (θ * ρ) ^ (-(3 / 2 : ℝ)) =
        θ ^ (-(3 / 2 : ℝ)) * ρ ^ (-(5 / 2 : ℝ)) := by
      rw [Real.mul_rpow hθ0.le hρ0.le, ← Real.rpow_neg_one ρ]
      calc ρ ^ (-1 : ℝ) * (θ ^ (-(3 / 2 : ℝ)) * ρ ^ (-(3 / 2 : ℝ)))
          = θ ^ (-(3 / 2 : ℝ)) * (ρ ^ (-1 : ℝ) * ρ ^ (-(3 / 2 : ℝ))) := by ring
        _ = θ ^ (-(3 / 2 : ℝ)) * ρ ^ (-(5 / 2 : ℝ)) := by rw [← Real.rpow_add hρ0]; norm_num
    have hθ32 : θ ^ (3 / 2 : ℝ) ≤ θ := by
      simpa [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_ge hθ0 hθ1 (by norm_num : (1 : ℝ) ≤ 3 / 2)
    have h1 : ‖(ui i).toBoundedContinuousFunction‖ * ‖χi i‖ ≤
        4 * C_χ * θ * ‖u‖ + 68 * C_χ * θ⁻¹ * η * ρ ^ (-(5 / 2 : ℝ)) := by
      calc ‖(ui i).toBoundedContinuousFunction‖ * ‖χi i‖
          ≤ (34 * η / (θ * ρ) + 2 * (θ * ρ) ^ (3 / 2 : ℝ) * ‖u‖) *
              (2 * C_χ * ρ ^ (-(3 / 2 : ℝ))) :=
            mul_le_mul hui_sup hχi_norm (norm_nonneg _) (by positivity)
        _ = 4 * C_χ * (ρ ^ (-(3 / 2 : ℝ)) * (θ * ρ) ^ (3 / 2 : ℝ)) * ‖u‖ +
              68 * C_χ * η * (ρ ^ (-(3 / 2 : ℝ)) / (θ * ρ)) := by ring
        _ = 4 * C_χ * θ ^ (3 / 2 : ℝ) * ‖u‖ +
              68 * C_χ * θ⁻¹ * η * ρ ^ (-(5 / 2 : ℝ)) := by rw [hpowA, hpowB]; ring
        _ ≤ 4 * C_χ * θ * ‖u‖ + 68 * C_χ * θ⁻¹ * η * ρ ^ (-(5 / 2 : ℝ)) := by gcongr
    have h2 : (nnHolderNorm halfNN (ui i : slab (E := E d) 0 τ → ℝ) : ℝ) *
        ‖(χi i).toBoundedContinuousFunction‖ ≤
        10 * C_χ * θ * ‖u‖ + 172 * C_χ * θ ^ (-(3 / 2 : ℝ)) * η * ρ ^ (-(5 / 2 : ℝ)) := by
      calc (nnHolderNorm halfNN (ui i : slab (E := E d) 0 τ → ℝ) : ℝ) *
            ‖(χi i).toBoundedContinuousFunction‖
          ≤ (172 * η * (θ * ρ) ^ (-(3 / 2 : ℝ)) + 10 * (θ * ρ) * ‖u‖) * (C_χ * ρ⁻¹) :=
            mul_le_mul hui_semi hχi_sup (norm_nonneg _) (by positivity)
        _ = 10 * C_χ * θ * (ρ * ρ⁻¹) * ‖u‖ +
              172 * C_χ * η * (ρ⁻¹ * (θ * ρ) ^ (-(3 / 2 : ℝ))) := by ring
        _ = 10 * C_χ * θ * ‖u‖ +
              172 * C_χ * θ ^ (-(3 / 2 : ℝ)) * η * ρ ^ (-(5 / 2 : ℝ)) := by
            rw [mul_inv_cancel₀ hρ0.ne', mul_one, hpowC]; ring
    linarith only [hsplit, h1, h2]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  calc (2 * ε) * ‖∑ i : Fin d, mul.compHolder₂ (χi i) (ui i)‖
      ≤ (2 * ε) * ((d : ℝ) * (14 * C_χ * θ * ‖u‖ +
          C_χ * (68 * θ⁻¹ + 172 * θ ^ (-(3 / 2 : ℝ))) * η * ρ ^ (-(5 / 2 : ℝ)))) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = _ := by ring

/-- Combined norm estimate on the 4 localized RHS terms of the cutoff heat equation. -/
private lemma norm_rhs_cutoff_le {d : ℕ} {m ε τ : ℝ} (hm : 1 < m) (hε : 0 < ε) (hτ : 0 < τ)
    {C_χ η ρ θ : ℝ} (hC_χ : 1 ≤ C_χ) (hη : 0 < η) (hη1 : η ≤ 1)
    (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hθτ : 2 * (θ * ρ) ^ 2 ≤ τ)
    (χ u : ParabolicC2HolderSpace halfNN (E d) ℝ hτ)
    (hu_val : ‖valueL u‖ ≤ η)
    (hχ_v : ‖valueL χ‖ ≤ 1)
    (hχ_vh : (nnHolderNorm halfNN (valueL χ : slab (E := E d) 0 τ → ℝ) : ℝ) ≤
      C_χ * ρ ^ (-(1 / 2 : ℝ)))
    (hχ_d : ‖spatialFDerivL χ‖ ≤ C_χ * ρ⁻¹)
    (hχ_dh : (nnHolderNorm halfNN (spatialFDerivL χ : slab (E := E d) 0 τ → E d →L[ℝ] ℝ) : ℝ) ≤
      C_χ * ρ ^ (-(3 / 2 : ℝ)))
    (hχ_d2 : ‖(spatialSecondFDerivL χ).toBoundedContinuousFunction‖ ≤ C_χ * ρ ^ (-2 : ℤ))
    (hχ_d2h : (nnHolderNorm halfNN
      ((spatialSecondFDerivL χ).toBoundedContinuousFunction :
        slab (E := E d) 0 τ → E d →L[ℝ] E d →L[ℝ] ℝ) : ℝ) ≤ C_χ * ρ ^ (-(5 / 2 : ℝ))) :
    let mul := ContinuousLinearMap.mul ℝ ℝ
    let lapU := HolderSpace.compLeftL (lapOpL d) (spatialSecondFDerivL u)
    let lapχ := HolderSpace.compLeftL (lapOpL d) (spatialSecondFDerivL χ)
    let ui := fun i : Fin d ↦
      HolderSpace.compLeftL (evalCoordL i) (spatialFDerivHolderL halfNN_le_one u)
    let χi := fun i : Fin d ↦
      HolderSpace.compLeftL (evalCoordL i) (spatialFDerivHolderL halfNN_le_one χ)
    ‖mul.compHolder₂ (valueHolderL halfNN_le_one χ)
        (mul.compHolder₂ (valueHolderL halfNN_le_one u) lapU) +
      (m - 1)⁻¹ • ∑ i : Fin d, mul.compHolder₂ (valueHolderL halfNN_le_one χ)
        (mul.compHolder₂ (ui i) (ui i)) -
      ε • mul.compHolder₂ lapχ (valueHolderL halfNN_le_one u) -
      (2 * ε) • ∑ i : Fin d, mul.compHolder₂ (χi i) (ui i)‖ ≤
    (31 * ε * (d : ℝ) * C_χ * θ +
      (d : ℝ) * C_χ * (1502 + 48 * (2 / τ) ^ (5 / 4 : ℝ) +
        (m - 1)⁻¹ * (15696 + 365 * (2 / τ) ^ (5 / 4 : ℝ))) * η) * ‖u‖ +
    ((d : ℝ) * C_χ * (1532 + 48 * (2 / τ) ^ (5 / 4 : ℝ) +
        (m - 1)⁻¹ * (15696 + 365 * (2 / τ) ^ (5 / 4 : ℝ)) +
        ε * (2 + 38 * θ ^ (-(1 / 2 : ℝ)) + 136 * θ⁻¹ + 344 * θ ^ (-(3 / 2 : ℝ))))) *
      η * ρ ^ (-(5 / 2 : ℝ)) := by
  intro mul lapU lapχ ui χi
  have hT1 := norm_rhs_term1_le hC_χ hη hη1 hρ0 hρ1 χ u hu_val hχ_v hχ_vh
  have hT2 := norm_rhs_term2_le hm hC_χ hη hη1 hρ0 hρ1 χ u hu_val hχ_v hχ_vh
  have hT3 := norm_rhs_term3_le hε hC_χ hη hρ0 hρ1 hθ0 hθ1 hθτ χ u hu_val hχ_d2 hχ_d2h
  have hT4 := norm_rhs_term4_le hε hC_χ hη hρ0 hρ1 hθ0 hθ1 hθτ χ u hu_val hχ_d hχ_dh
  have htri : ‖mul.compHolder₂ (valueHolderL halfNN_le_one χ)
        (mul.compHolder₂ (valueHolderL halfNN_le_one u) lapU) +
      (m - 1)⁻¹ • ∑ i : Fin d, mul.compHolder₂ (valueHolderL halfNN_le_one χ)
        (mul.compHolder₂ (ui i) (ui i)) -
      ε • mul.compHolder₂ lapχ (valueHolderL halfNN_le_one u) -
      (2 * ε) • ∑ i : Fin d, mul.compHolder₂ (χi i) (ui i)‖ ≤
      ‖mul.compHolder₂ (valueHolderL halfNN_le_one χ)
        (mul.compHolder₂ (valueHolderL halfNN_le_one u) lapU)‖ +
      ‖(m - 1)⁻¹ • ∑ i : Fin d, mul.compHolder₂ (valueHolderL halfNN_le_one χ)
        (mul.compHolder₂ (ui i) (ui i))‖ +
      ‖ε • mul.compHolder₂ lapχ (valueHolderL halfNN_le_one u)‖ +
      ‖(2 * ε) • ∑ i : Fin d, mul.compHolder₂ (χi i) (ui i)‖ := by
    calc _ ≤ ‖mul.compHolder₂ (valueHolderL halfNN_le_one χ)
            (mul.compHolder₂ (valueHolderL halfNN_le_one u) lapU) +
          (m - 1)⁻¹ • ∑ i : Fin d, mul.compHolder₂ (valueHolderL halfNN_le_one χ)
            (mul.compHolder₂ (ui i) (ui i)) -
          ε • mul.compHolder₂ lapχ (valueHolderL halfNN_le_one u)‖ +
          ‖(2 * ε) • ∑ i : Fin d, mul.compHolder₂ (χi i) (ui i)‖ := norm_sub_le _ _
      _ ≤ (‖mul.compHolder₂ (valueHolderL halfNN_le_one χ)
            (mul.compHolder₂ (valueHolderL halfNN_le_one u) lapU) +
          (m - 1)⁻¹ • ∑ i : Fin d, mul.compHolder₂ (valueHolderL halfNN_le_one χ)
            (mul.compHolder₂ (ui i) (ui i))‖ +
          ‖ε • mul.compHolder₂ lapχ (valueHolderL halfNN_le_one u)‖) +
          ‖(2 * ε) • ∑ i : Fin d, mul.compHolder₂ (χi i) (ui i)‖ :=
            add_le_add (norm_sub_le _ _) le_rfl
      _ ≤ _ := add_le_add (add_le_add (norm_add_le _ _) le_rfl) le_rfl
  linarith only [htri, hT1, hT2, hT3, hT4]

/-! ### 3. Concentric-Ball Schauder Absorption and Main Far-Field Decay Theorem -/

private lemma schauder_cutoff_step {d : ℕ} {m ε τ C_S C_χ η r ρ θ : ℝ}
    {v : E d → ℝ → ℝ} (hm : 1 < m) (hε : 0 < ε) (hτ : 0 < τ) (hC_S0 : 0 ≤ C_S)
    (hC_χ : 1 ≤ C_χ) (hη : 0 < η) (hη1 : η ≤ 1) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1)
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hθτ : 2 * (θ * ρ) ^ 2 ≤ τ)
    (hC_S : ∀ A : Matrix (Fin d) (Fin d) ℝ,
      (∀ ξ : E d, ε * ‖ξ‖ ^ 2 ≤ A.toQuadraticForm' ξ) →
      (∀ ξ : E d, A.toQuadraticForm' ξ ≤ ε * ‖ξ‖ ^ 2) →
      ∀ (T : ℝ≥0) (hT : (0 : ℝ) < T) (u : ParabolicC2HolderSpace halfNN (E d) ℝ hT),
        ‖u‖ ≤ C_S * (1 + T) *
          (‖euclideanParabolicOperatorL halfNN_le_one (fun i j ↦ HolderSpace.const (A i j)) 0 0 u‖ +
            ‖u.spatialTrace ⟨0, left_mem_Icc.2 hT.le⟩‖))
    (hv_sol : _root_.PorousMedium.IsClassicalPressureSolOn d m (τ + 1) v) (x₀ : E d)
    (χ u : ParabolicC2HolderSpace halfNN (E d) ℝ hτ)
    (hχ_Icc : ∀ p, χ p ∈ Set.Icc (0 : ℝ) 1)
    (hχ_one : ∀ p : slab (E := E d) 0 τ,
      dist (p : ParabolicSpaceTime (E d)).space x₀ ≤ r → χ p = 1)
    (hχ_zero : ∀ p : slab (E := E d) 0 τ,
      r + ρ ≤ dist (p : ParabolicSpaceTime (E d)).space x₀ → χ p = 0)
    (hχ_t : timeDerivL χ = 0)
    (hχ_v : ‖valueL χ‖ ≤ 1)
    (hχ_vh : (nnHolderNorm halfNN (valueL χ : slab (E := E d) 0 τ → ℝ) : ℝ) ≤
      C_χ * ρ ^ (-(1 / 2 : ℝ)))
    (hχ_d : ‖spatialFDerivL χ‖ ≤ C_χ * ρ⁻¹)
    (hχ_dh : (nnHolderNorm halfNN (spatialFDerivL χ : slab (E := E d) 0 τ → E d →L[ℝ] ℝ) : ℝ) ≤
      C_χ * ρ ^ (-(3 / 2 : ℝ)))
    (hχ_d2 : ‖(spatialSecondFDerivL χ).toBoundedContinuousFunction‖ ≤ C_χ * ρ ^ (-2 : ℤ))
    (hχ_d2h : (nnHolderNorm halfNN
      ((spatialSecondFDerivL χ).toBoundedContinuousFunction :
        slab (E := E d) 0 τ → E d →L[ℝ] E d →L[ℝ] ℝ) : ℝ) ≤ C_χ * ρ ^ (-(5 / 2 : ℝ)))
    (hu_eq : ∀ p : slab (E := E d) 0 τ,
      dist (p : ParabolicSpaceTime (E d)).space x₀ ≤ r + ρ →
        u p = v (p : ParabolicSpaceTime (E d)).space (p : ParabolicSpaceTime (E d)).time - ε)
    (hu_val : ‖valueL u‖ ≤ η) (hu_tr : u.spatialTrace ⟨0, left_mem_Icc.2 hτ.le⟩ = 0) :
    ∃ w : ParabolicC2HolderSpace halfNN (E d) ℝ hτ,
      (∀ p : slab (E := E d) 0 τ, dist (p : ParabolicSpaceTime (E d)).space x₀ ≤ r →
        w p = v (p : ParabolicSpaceTime (E d)).space (p : ParabolicSpaceTime (E d)).time - ε) ∧
      ‖valueL w‖ ≤ η ∧
      w.spatialTrace ⟨0, left_mem_Icc.2 hτ.le⟩ = 0 ∧
      ‖w‖ ≤ (C_S * (1 + τ)) *
        ((31 * ε * (d : ℝ) * C_χ * θ +
          (d : ℝ) * C_χ * (1502 + 48 * (2 / τ) ^ (5 / 4 : ℝ) +
            (m - 1)⁻¹ * (15696 + 365 * (2 / τ) ^ (5 / 4 : ℝ))) * η) * ‖u‖ +
         (d : ℝ) * C_χ * (1532 + 48 * (2 / τ) ^ (5 / 4 : ℝ) +
           (m - 1)⁻¹ * (15696 + 365 * (2 / τ) ^ (5 / 4 : ℝ)) +
           ε * (2 + 38 * θ ^ (-(1 / 2 : ℝ)) + 136 * θ⁻¹ + 344 * θ ^ (-(3 / 2 : ℝ)))) *
           η * ρ ^ (-(5 / 2 : ℝ))) := by
  let w : ParabolicC2HolderSpace halfNN (E d) ℝ hτ :=
    (ContinuousLinearMap.mul ℝ ℝ).compParabolicC2Holder₂ halfNN_le_one χ u
  have hw_tr : w.spatialTrace ⟨0, left_mem_Icc.2 hτ.le⟩ = 0 :=
    (ContinuousLinearMap.mul ℝ ℝ).spatialTrace_compParabolicC2Holder₂_eq_zero halfNN_le_one χ hu_tr
  refine ⟨w, fun p hp ↦ ?_, ?_, hw_tr, ?_⟩
  · rw [ContinuousLinearMap.compParabolicC2Holder₂_apply, ContinuousLinearMap.mul_apply',
      hχ_one p hp, one_mul]
    exact hu_eq p (hp.trans (by linarith only [hρ0]))
  · refine (BoundedContinuousFunction.norm_le hη.le).2 fun p ↦ ?_
    rw [valueL_apply, ContinuousLinearMap.compParabolicC2Holder₂_apply,
      ContinuousLinearMap.mul_apply', norm_mul]
    have h1 : ‖χ p‖ ≤ 1 := by
      rw [Real.norm_eq_abs, abs_of_nonneg (hχ_Icc p).1]; exact (hχ_Icc p).2
    have h2 : ‖u p‖ ≤ η := (valueL u).norm_coe_le_norm p |>.trans hu_val
    exact (mul_le_mul h1 h2 (norm_nonneg _) zero_le_one).trans (by rw [one_mul])
  · have hA_quad : ∀ ξ : E d,
        (ε • (1 : Matrix (Fin d) (Fin d) ℝ)).toQuadraticForm' ξ = ε * ‖ξ‖ ^ 2 := fun ξ ↦ by
      rw [Matrix.toQuadraticForm'_apply]
      simp only [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct, Pi.smul_apply, smul_eq_mul,
        EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    have hsch := hC_S (ε • 1) (fun ξ ↦ (hA_quad ξ).ge) (fun ξ ↦ (hA_quad ξ).le) ⟨τ, hτ.le⟩ hτ w
    have htr' : w.spatialTrace ⟨0, left_mem_Icc.2 hτ.le⟩ = 0 := hw_tr
    change ‖w‖ ≤ C_S * (1 + τ) *
      (‖euclideanParabolicOperatorL halfNN_le_one
        (fun i j ↦ HolderSpace.const ((ε • (1 : Matrix (Fin d) (Fin d) ℝ)) i j)) 0 0 w‖ +
        ‖w.spatialTrace ⟨0, left_mem_Icc.2 hτ.le⟩‖) at hsch
    rw [htr', norm_zero, add_zero] at hsch
    have hid' : euclideanParabolicOperatorL halfNN_le_one
        (fun i j ↦ HolderSpace.const ((ε • (1 : Matrix (Fin d) (Fin d) ℝ)) i j)) 0 0 w = _ :=
      parabolic_operator_cutoff_identity hτ hv_sol x₀ χ u hu_eq hχ_zero hχ_t
    have hrhs := norm_rhs_cutoff_le hm hε hτ hC_χ hη hη1 hρ0 hρ1 hθ0 hθ1 hθτ
      χ u hu_val hχ_v hχ_vh hχ_d hχ_dh hχ_d2 hχ_d2h
    rw [hid'] at hsch
    exact hsch.trans (mul_le_mul_of_nonneg_left hrhs (mul_nonneg hC_S0 (by linarith)))

private lemma grad_hess_le_of_agree_on_ball {d : ℕ} {m ε τ : ℝ} (hτ : 0 < τ)
    {v : E d → ℝ → ℝ} (hv_sol : _root_.PorousMedium.IsClassicalPressureSolOn d m (τ + 1) v)
    (x₀ : E d) (u : ParabolicC2HolderSpace halfNN (E d) ℝ hτ)
    (hu_eq : ∀ p : slab (E := E d) 0 τ,
      dist (p : ParabolicSpaceTime (E d)).space x₀ ≤ 1 →
        u p = v (p : ParabolicSpaceTime (E d)).space (p : ParabolicSpaceTime (E d)).time - ε)
    {t : ℝ} (ht : t ∈ Set.Icc 0 τ) :
    _root_.PorousMedium.gradNormSq (fun y ↦ v y t) x₀ ≤ (d : ℝ) * ‖u‖ ^ 2 ∧
    _root_.PorousMedium.hessFrobSq (fun y ↦ v y t) x₀ ≤ (d : ℝ) ^ 2 * ‖u‖ ^ 2 := by
  set t' : Set.Icc (0 : ℝ) τ := ⟨t, ht⟩
  have hDu_ev : (fun y : E d ↦ spatialFDerivL u (slabMk y t')) =ᶠ[𝓝 x₀]
      fderiv ℝ (fun y : E d ↦ v y t) := by
    filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self zero_lt_one)] with y hy
    have hev_y : (fun z : E d ↦ u (slabMk z t')) =ᶠ[𝓝 y] (fun z : E d ↦ v z t - ε) := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hy] with z hz
      simpa [space_slabMk, time_slabMk] using hu_eq (slabMk z t') (by
        rw [space_slabMk]; exact le_of_lt hz)
    have hfd1 : fderiv ℝ (fun z : E d ↦ u (slabMk z t')) y = spatialFDerivL u (slabMk y t') :=
      (u.hasSpatialFDerivAt t' y).fderiv
    have hfd2 : fderiv ℝ (fun z : E d ↦ v z t - ε) y = fderiv ℝ (fun z : E d ↦ v z t) y := by
      have hv_d : DifferentiableAt ℝ (fun z ↦ v z t) y := by
        have hslice : ContDiff ℝ 2 (fun z ↦ v z t) :=
          (contDiffOn_univ.mp (hv_sol.1.comp (contDiffOn_id.prodMk contDiffOn_const)
            (fun z _ ↦ ⟨Set.mem_univ z, ht.1, by linarith [ht.2]⟩))).of_le (by decide)
        exact hslice.differentiable (by decide) y
      exact (hv_d.hasFDerivAt.sub_const ε).fderiv
    rw [← hfd1, hev_y.fderiv_eq, hfd2]
  have hDu_eq : spatialFDerivL u (slabMk x₀ t') = fderiv ℝ (fun y : E d ↦ v y t) x₀ :=
    hDu_ev.eq_of_nhds
  have hD2u_eq : spatialSecondFDerivL u (slabMk x₀ t') =
      fderiv ℝ (fderiv ℝ (fun y : E d ↦ v y t)) x₀ := by
    rw [← (u.hasSpatialSecondFDerivAt t' x₀).fderiv]
    exact hDu_ev.fderiv_eq
  have hDu_bd : ‖spatialFDerivL u (slabMk x₀ t')‖ ≤ ‖u‖ := by
    have h1 := (spatialFDerivL u).norm_coe_le_norm (slabMk x₀ t')
    have h2 : ‖spatialFDerivL u‖ ≤ ‖u‖ := by
      rw [ParabolicC2HolderSpace.norm_def]
      linarith only [norm_nonneg (valueL u),
        norm_nonneg (spatialSecondFDerivL u).toBoundedContinuousFunction,
        NNReal.coe_nonneg (nnHolderNorm halfNN
          ((spatialSecondFDerivL u).toBoundedContinuousFunction : _ → _)),
        norm_nonneg (timeDerivL u).toBoundedContinuousFunction,
        NNReal.coe_nonneg (nnHolderNorm halfNN
          ((timeDerivL u).toBoundedContinuousFunction : _ → _))]
    exact h1.trans h2
  have hD2u_bd : ‖spatialSecondFDerivL u (slabMk x₀ t')‖ ≤ ‖u‖ := by
    have h1 : ‖spatialSecondFDerivL u (slabMk x₀ t')‖ ≤ ‖spatialSecondFDerivL u‖ :=
      HolderSpace.norm_apply_le (spatialSecondFDerivL u) (slabMk x₀ t')
    have h2 : ‖spatialSecondFDerivL u‖ ≤ ‖u‖ := by
      rw [ParabolicC2HolderSpace.norm_def, HolderSpace.norm_def]
      linarith only [norm_nonneg (valueL u), norm_nonneg (spatialFDerivL u),
        norm_nonneg (timeDerivL u).toBoundedContinuousFunction,
        NNReal.coe_nonneg (nnHolderNorm halfNN
          ((timeDerivL u).toBoundedContinuousFunction : _ → _))]
    exact h1.trans h2
  constructor
  · rw [_root_.PorousMedium.gradNormSq_def]
    calc ∑ i : Fin d, _root_.PorousMedium.pDeriv i (fun y ↦ v y t) x₀ ^ 2
        ≤ ∑ _i : Fin d, ‖u‖ ^ 2 := Finset.sum_le_sum fun i _ ↦ by
          rw [_root_.PorousMedium.pDeriv_def, ← hDu_eq]
          have h1 : |spatialFDerivL u (slabMk x₀ t') (EuclideanSpace.single i 1)| ≤ ‖u‖ := by
            calc |spatialFDerivL u (slabMk x₀ t') (EuclideanSpace.single i 1)|
                = ‖spatialFDerivL u (slabMk x₀ t') (EuclideanSpace.single i 1)‖ :=
                  (Real.norm_eq_abs _).symm
              _ ≤ ‖spatialFDerivL u (slabMk x₀ t')‖ *
                    ‖(EuclideanSpace.single i (1 : ℝ) : E d)‖ := (spatialFDerivL u _).le_opNorm _
              _ = ‖spatialFDerivL u (slabMk x₀ t')‖ := by simp [PiLp.norm_single]
              _ ≤ ‖u‖ := hDu_bd
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) h1 2
      _ = (d : ℝ) * ‖u‖ ^ 2 := by simp
  · rw [_root_.PorousMedium.hessFrobSq_def]
    calc ∑ i : Fin d, ∑ j : Fin d,
          (TauCeti.PDE.hessianMatrix (fun y ↦ v y t) x₀ i j) ^ 2
        ≤ ∑ _i : Fin d, ∑ _j : Fin d, ‖u‖ ^ 2 :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ by
            rw [TauCeti.PDE.hessianMatrix_apply, ← hD2u_eq]
            have h1 : |spatialSecondFDerivL u (slabMk x₀ t')
                (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)| ≤ ‖u‖ := by
              calc |spatialSecondFDerivL u (slabMk x₀ t')
                      (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)|
                  = ‖spatialSecondFDerivL u (slabMk x₀ t')
                      (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)‖ :=
                    (Real.norm_eq_abs _).symm
                _ ≤ ‖spatialSecondFDerivL u (slabMk x₀ t') (EuclideanSpace.single i 1)‖ *
                      ‖(EuclideanSpace.single j (1 : ℝ) : E d)‖ :=
                    (spatialSecondFDerivL u _ _).le_opNorm _
                _ ≤ (‖spatialSecondFDerivL u (slabMk x₀ t')‖ *
                      ‖(EuclideanSpace.single i (1 : ℝ) : E d)‖) *
                      ‖(EuclideanSpace.single j (1 : ℝ) : E d)‖ := by
                    gcongr; exact (spatialSecondFDerivL u _).le_opNorm _
                _ = ‖spatialSecondFDerivL u (slabMk x₀ t')‖ := by simp [PiLp.norm_single]
                _ ≤ ‖u‖ := hD2u_bd
            rw [← sq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) h1 2
      _ = (d : ℝ) ^ 2 * ‖u‖ ^ 2 := by simp; ring

private lemma local_c2_bound_of_small_oscillation {d : ℕ} {m ε τ : ℝ}
    (hm : 1 < m) (hε : 0 < ε) (hτ : 0 < τ) :
    ∃ η₀ > 0, ∃ C_loc ≥ 0, ∀ {v : E d → ℝ → ℝ},
      _root_.PorousMedium.IsClassicalPressureSolOn d m (τ + 1) v →
      ∀ (x₀ : E d) {η : ℝ}, 0 < η → η ≤ η₀ →
        (∀ y : E d, dist y x₀ < 3 → v y 0 = ε) →
        (∀ y : E d, dist y x₀ < 3 → ∀ t ∈ Set.Icc 0 τ, |v y t - ε| ≤ η) →
        ∀ t ∈ Set.Icc 0 τ,
          _root_.PorousMedium.gradNormSq (fun y ↦ v y t) x₀ ≤ C_loc * η ^ 2 ∧
          _root_.PorousMedium.hessFrobSq (fun y ↦ v y t) x₀ ≤ C_loc * η ^ 2 := by
  have hm1 : 0 < m - 1 := sub_pos.mpr hm
  obtain ⟨C_S, hC_S0, hC_S⟩ :=
    exists_norm_le_euclideanParabolicOperatorL_const (ι := Fin d) halfNN_pos halfNN_lt_one
      (Lam := ε) hε
  obtain ⟨C_χ, hC_χ1, hC_χ⟩ := exists_radialSpatialCutoff
  let K₀ : ℝ := C_S * (1 + τ)
  have hK₀0 : 0 ≤ K₀ := mul_nonneg hC_S0 (by linarith)
  let c25 : ℝ := (2 : ℝ) ^ (5 / 2 : ℝ)
  have hc25 : 0 < c25 := Real.rpow_pos_of_pos two_pos _
  let A_lin : ℝ := K₀ * (31 * ε * (d : ℝ) * C_χ) + 1
  let A_nl : ℝ := K₀ * ((d : ℝ) * C_χ * (1502 + 48 * (2 / τ) ^ (5 / 4 : ℝ) +
    (m - 1)⁻¹ * (15696 + 365 * (2 / τ) ^ (5 / 4 : ℝ)))) + 1
  have hAlin_pos : 0 < A_lin := by
    have : 0 ≤ K₀ * (31 * ε * (d : ℝ) * C_χ) := by positivity
    linarith only [this]
  have hAnl_pos : 0 < A_nl := by
    have : 0 ≤ K₀ * ((d : ℝ) * C_χ * (1502 + 48 * (2 / τ) ^ (5 / 4 : ℝ) +
      (m - 1)⁻¹ * (15696 + 365 * (2 / τ) ^ (5 / 4 : ℝ)))) := by positivity
    linarith only [this]
  let θ : ℝ := min (min (1 / 2) (Real.sqrt (τ / 2))) (1 / (4 * c25 * A_lin))
  have hθ_pos : 0 < θ := lt_min (lt_min (by norm_num) (Real.sqrt_pos.mpr (by positivity)))
    (by positivity)
  have hθ_le_half : θ ≤ 1 / 2 := (min_le_left _ _).trans (min_le_left _ _)
  have hθ_le_one : θ ≤ 1 := hθ_le_half.trans (by norm_num)
  have hθ_le_sqrt : θ ≤ Real.sqrt (τ / 2) := (min_le_left _ _).trans (min_le_right _ _)
  have hθ_absorb : c25 * (K₀ * (31 * ε * (d : ℝ) * C_χ)) * θ ≤ 1 / 4 := by
    have hθ_le : θ ≤ 1 / (4 * c25 * A_lin) := min_le_right _ _
    have hle1 : K₀ * (31 * ε * (d : ℝ) * C_χ) ≤ A_lin := by dsimp [A_lin]; linarith
    calc c25 * (K₀ * (31 * ε * (d : ℝ) * C_χ)) * θ
        ≤ c25 * A_lin * (1 / (4 * c25 * A_lin)) := by gcongr
      _ = 1 / 4 := by field_simp [hc25.ne', hAlin_pos.ne']
  let η₀ : ℝ := min 1 (1 / (4 * c25 * A_nl))
  have hη₀_pos : 0 < η₀ := lt_min one_pos (by positivity)
  let B_θ : ℝ := K₀ * ((d : ℝ) * C_χ * (1532 + 48 * (2 / τ) ^ (5 / 4 : ℝ) +
    (m - 1)⁻¹ * (15696 + 365 * (2 / τ) ^ (5 / 4 : ℝ)) +
    ε * (2 + 38 * θ ^ (-(1 / 2 : ℝ)) + 136 * θ⁻¹ + 344 * θ ^ (-(3 / 2 : ℝ)))))
  have hBθ_nonneg : 0 ≤ B_θ := by positivity
  let C_norm : ℝ := 2 * c25 * B_θ + 1
  have hCnorm_nonneg : 0 ≤ C_norm := by positivity
  let C_loc : ℝ := max (d : ℝ) ((d : ℝ) ^ 2) * C_norm ^ 2
  refine ⟨η₀, hη₀_pos, C_loc, by positivity, fun {v} hv_sol x₀ {η} hη hη_le hinit hval ↦ ?_⟩
  have hη1 : η ≤ 1 := hη_le.trans (min_le_left _ _)
  have hη_absorb : c25 * (K₀ * ((d : ℝ) * C_χ * (1502 + 48 * (2 / τ) ^ (5 / 4 : ℝ) +
      (m - 1)⁻¹ * (15696 + 365 * (2 / τ) ^ (5 / 4 : ℝ))))) * η ≤ 1 / 4 := by
    have hη_le' : η ≤ 1 / (4 * c25 * A_nl) := hη_le.trans (min_le_right _ _)
    have hle1 : K₀ * ((d : ℝ) * C_χ * (1502 + 48 * (2 / τ) ^ (5 / 4 : ℝ) +
        (m - 1)⁻¹ * (15696 + 365 * (2 / τ) ^ (5 / 4 : ℝ)))) ≤ A_nl := by
      dsimp [A_nl]; linarith
    calc _ ≤ c25 * A_nl * (1 / (4 * c25 * A_nl)) := by gcongr
      _ = 1 / 4 := by field_simp [hc25.ne', hAnl_pos.ne']
  obtain ⟨g₀, hg₀_in, hg₀_out, hg₀_prod⟩ :=
    exists_parabolic_cutoff_of_classical hτ hv_sol.1 ε x₀ (by norm_num : (0 : ℝ) ≤ 2)
      (by norm_num : (0 : ℝ) < 1 / 2)
  have hg₀_val : ‖valueL g₀‖ ≤ η := by
    refine (BoundedContinuousFunction.norm_le hη.le).2 fun p ↦ ?_
    rw [valueL_apply, Real.norm_eq_abs]
    by_cases hp : dist (p : ParabolicSpaceTime (E d)).space x₀ < 2 + 1 / 2
    · obtain ⟨c, hc, hgp⟩ := hg₀_prod p
      rw [hgp, abs_mul, abs_of_nonneg hc.1]
      have hv_bd := hval _ (by linarith only [hp]) _ (mem_slab.mp p.2)
      calc c * |v (p : ParabolicSpaceTime (E d)).space
              (p : ParabolicSpaceTime (E d)).time - ε|
          ≤ 1 * η := mul_le_mul hc.2 hv_bd (abs_nonneg _) zero_le_one
        _ = η := one_mul η
    · rw [hg₀_out p (not_lt.mp hp), abs_zero]; exact hη.le
  have hg₀_tr : g₀.spatialTrace ⟨0, left_mem_Icc.2 hτ.le⟩ = 0 := by
    ext y
    simp only [spatialTrace_apply, CkHolderSpace.coe_zero, Pi.zero_apply]
    by_cases hy : dist y x₀ < 2 + 1 / 2
    · obtain ⟨c, _, hgp⟩ := hg₀_prod (slabMk y ⟨0, left_mem_Icc.2 hτ.le⟩)
      rw [hgp]
      simp [hinit y (by linarith only [hy])]
    · exact hg₀_out (slabMk y ⟨0, left_mem_Icc.2 hτ.le⟩) (by rw [space_slabMk]; exact not_lt.mp hy)
  let Adm (r : ℝ) : Set (ParabolicC2HolderSpace halfNN (E d) ℝ hτ) :=
    {u | (∀ p : slab (E := E d) 0 τ,
            dist (p : ParabolicSpaceTime (E d)).space x₀ ≤ r →
              u p = v (p : ParabolicSpaceTime (E d)).space
                (p : ParabolicSpaceTime (E d)).time - ε) ∧
          ‖valueL u‖ ≤ η ∧
          u.spatialTrace ⟨0, left_mem_Icc.2 hτ.le⟩ = 0}
  have hg₀_adm : ∀ r ∈ Set.Ico (1 : ℝ) 2, g₀ ∈ Adm r := fun r hr ↦
    ⟨fun p hp ↦ hg₀_in p (hp.trans hr.2.le), hg₀_val, hg₀_tr⟩
  let M (r : ℝ) : ℝ := sInf ((fun u ↦ ‖u‖) '' Adm r)
  have hM_nonneg : ∀ r ∈ Set.Ico (1 : ℝ) 2, 0 ≤ M r := fun r _ ↦
    Real.sInf_nonneg fun _ ⟨_, _, h⟩ ↦ h ▸ norm_nonneg _
  have hM_le_g₀ : ∀ r ∈ Set.Ico (1 : ℝ) 2, M r ≤ ‖g₀‖ := fun r hr ↦
    csInf_le ⟨0, fun _ ⟨_, _, h⟩ ↦ h ▸ norm_nonneg _⟩ ⟨g₀, hg₀_adm r hr, rfl⟩
  let S : ℝ := sSup ((fun r ↦ (2 - r) ^ (5 / 2 : ℝ) * M r) '' Set.Ico (1 : ℝ) 2)
  have hS_bdd : BddAbove ((fun r ↦ (2 - r) ^ (5 / 2 : ℝ) * M r) '' Set.Ico (1 : ℝ) 2) := by
    refine ⟨‖g₀‖, fun y ⟨r, hr, hy⟩ ↦ ?_⟩
    rw [← hy]
    have h2r_le : (2 - r) ^ (5 / 2 : ℝ) ≤ 1 :=
      Real.rpow_le_one (by linarith [hr.2]) (by linarith [hr.1]) (by norm_num)
    calc (2 - r) ^ (5 / 2 : ℝ) * M r ≤ 1 * ‖g₀‖ :=
          mul_le_mul h2r_le (hM_le_g₀ r hr) (hM_nonneg r hr) zero_le_one
      _ = ‖g₀‖ := one_mul _
  have hS_nonneg : 0 ≤ S := by
    have h1 : (2 - (1 : ℝ)) ^ (5 / 2 : ℝ) * M 1 ≤ S :=
      le_csSup hS_bdd ⟨1, ⟨le_rfl, by norm_num⟩, rfl⟩
    have hM1 := hM_nonneg 1 ⟨le_rfl, by norm_num⟩
    have hp : (2 - (1 : ℝ)) ^ (5 / 2 : ℝ) = 1 := by norm_num
    rw [hp, one_mul] at h1
    exact hM1.trans h1
  have hstep : ∀ r ∈ Set.Ico (1 : ℝ) 2,
      (2 - r) ^ (5 / 2 : ℝ) * M r ≤ (1 / 2) * S + c25 * B_θ * η := by
    intro r hr
    set ρ : ℝ := (2 - r) / 2
    set r' : ℝ := r + ρ
    have hρ0 : 0 < ρ := by dsimp [ρ]; linarith [hr.2]
    have hρ_half : ρ ≤ 1 / 2 := by dsimp [ρ]; linarith [hr.1]
    have hρ1 : ρ ≤ 1 := hρ_half.trans (by norm_num)
    have hr'_mem : r' ∈ Set.Ico (1 : ℝ) 2 := ⟨by dsimp [r']; linarith [hr.1],
      by dsimp [r', ρ]; linarith [hr.2]⟩
    have hθτ : 2 * (θ * ρ) ^ 2 ≤ τ := by
      have hsq : θ ^ 2 ≤ τ / 2 := by
        have h := mul_self_le_mul_self hθ_pos.le hθ_le_sqrt
        rwa [Real.mul_self_sqrt (by positivity), ← sq] at h
      have hρsq : ρ ^ 2 ≤ 1 := by nlinarith only [hρ0, hρ1]
      rw [mul_pow]
      nlinarith only [hsq, hρsq, sq_nonneg θ]
    obtain ⟨χ, hχ_Icc, hχ_one, hχ_zero, hχ_t, hχ_v, hχ_vh, hχ_d, hχ_dh, hχ_d2, hχ_d2h⟩ :=
      hC_χ d hτ x₀ (by linarith [hr.1] : 0 ≤ r) hρ0
    have hM_le_u : ∀ u ∈ Adm r',
        M r ≤ K₀ * ((31 * ε * (d : ℝ) * C_χ * θ +
          (d : ℝ) * C_χ * (1502 + 48 * (2 / τ) ^ (5 / 4 : ℝ) +
            (m - 1)⁻¹ * (15696 + 365 * (2 / τ) ^ (5 / 4 : ℝ))) * η) * ‖u‖) +
          B_θ * η * ρ ^ (-(5 / 2 : ℝ)) := by
      intro u hu
      obtain ⟨w, hw_eq, hw_val, hw_tr, hw_norm⟩ :=
        schauder_cutoff_step hm hε hτ hC_S0 hC_χ1 hη hη1 hρ0 hρ1 hθ_pos hθ_le_one hθτ
          hC_S hv_sol x₀ χ u hχ_Icc hχ_one hχ_zero hχ_t hχ_v hχ_vh hχ_d hχ_dh hχ_d2 hχ_d2h
          hu.1 hu.2.1 hu.2.2
      have hMr_le_w : M r ≤ ‖w‖ :=
        csInf_le ⟨0, fun _ ⟨_, _, h⟩ ↦ h ▸ norm_nonneg _⟩ ⟨w, ⟨hw_eq, hw_val, hw_tr⟩, rfl⟩
      exact (hMr_le_w.trans hw_norm).trans_eq (by dsimp [K₀, B_θ]; ring)
    set c := K₀ * (31 * ε * (d : ℝ) * C_χ * θ +
      (d : ℝ) * C_χ * (1502 + 48 * (2 / τ) ^ (5 / 4 : ℝ) +
        (m - 1)⁻¹ * (15696 + 365 * (2 / τ) ^ (5 / 4 : ℝ))) * η)
    have hcoeff_nn : 0 ≤ c := by dsimp [c]; positivity
    have hM_rec : M r ≤ c * M r' + B_θ * η * ρ ^ (-(5 / 2 : ℝ)) := by
      by_contra hlt
      push Not at hlt
      by_cases hc0 : c = 0
      · have hu := hM_le_u g₀ (hg₀_adm r' hr'_mem)
        have hcz : c * ‖g₀‖ = 0 := by rw [hc0, zero_mul]
        rw [hc0, zero_mul, zero_add] at hlt
        linarith only [hu, hcz, hlt]
      · have hc_pos : 0 < c := lt_of_le_of_ne hcoeff_nn (Ne.symm hc0)
        set δ' : ℝ := (M r - (c * M r' + B_θ * η * ρ ^ (-(5 / 2 : ℝ)))) / (2 * c)
        have hδ'_pos : 0 < δ' := div_pos (sub_pos.mpr hlt) (by positivity)
        have hne : ((fun u ↦ ‖u‖) '' Adm r').Nonempty := ⟨‖g₀‖, g₀, hg₀_adm r' hr'_mem, rfl⟩
        obtain ⟨_, ⟨u, hu, rfl⟩, hu_lt⟩ := Real.lt_sInf_add_pos hne hδ'_pos
        have h1 := hM_le_u u hu
        have h2 : c * ‖u‖ < c * (M r' + δ') := mul_lt_mul_of_pos_left hu_lt hc_pos
        have h3 : c * δ' = (M r - (c * M r' + B_θ * η * ρ ^ (-(5 / 2 : ℝ)))) / 2 := by
          dsimp [δ']; field_simp [hc_pos.ne']
        linarith only [h1, h2, h3, hlt]
    have h2r_eq : 2 - r = 2 * ρ := by dsimp [ρ]; ring
    have h2r'_eq : 2 - r' = ρ := by dsimp [r', ρ]; ring
    have hpow_split : (2 - r) ^ (5 / 2 : ℝ) = c25 * (2 - r') ^ (5 / 2 : ℝ) := by
      rw [h2r_eq, h2r'_eq, Real.mul_rpow two_pos.le hρ0.le]
    have hpow_cancel : (2 - r) ^ (5 / 2 : ℝ) * ρ ^ (-(5 / 2 : ℝ)) = c25 := by
      rw [h2r_eq, Real.mul_rpow two_pos.le hρ0.le, mul_assoc, ← Real.rpow_add hρ0]; norm_num; rfl
    have hMr'_le_S : (2 - r') ^ (5 / 2 : ℝ) * M r' ≤ S := le_csSup hS_bdd ⟨r', hr'_mem, rfl⟩
    have hcoeff_half : c25 * c ≤ 1 / 2 := by dsimp [c]; linarith only [hθ_absorb, hη_absorb]
    calc (2 - r) ^ (5 / 2 : ℝ) * M r
        ≤ (2 - r) ^ (5 / 2 : ℝ) * (c * M r' + B_θ * η * ρ ^ (-(5 / 2 : ℝ))) :=
          mul_le_mul_of_nonneg_left hM_rec (Real.rpow_nonneg (by linarith [hr.2]) _)
      _ = (c25 * c) * ((2 - r') ^ (5 / 2 : ℝ) * M r') +
            B_θ * η * ((2 - r) ^ (5 / 2 : ℝ) * ρ ^ (-(5 / 2 : ℝ))) := by rw [hpow_split]; ring
      _ ≤ (1 / 2) * S + B_θ * η * c25 := by
          rw [hpow_cancel]
          exact add_le_add (mul_le_mul hcoeff_half hMr'_le_S
            (mul_nonneg (Real.rpow_nonneg (by linarith [hr'_mem.2]) _) (hM_nonneg r' hr'_mem))
            (by norm_num)) le_rfl
      _ = (1 / 2) * S + c25 * B_θ * η := by ring
  have hS_le : S ≤ (1 / 2) * S + c25 * B_θ * η :=
    csSup_le ⟨(2 - (1 : ℝ)) ^ (5 / 2 : ℝ) * M 1, 1, ⟨le_rfl, by norm_num⟩, rfl⟩ fun _ ⟨r, hr, h⟩ ↦
      h ▸ hstep r hr
  have hM1_le : M 1 ≤ 2 * c25 * B_θ * η := by
    have h1 : (2 - (1 : ℝ)) ^ (5 / 2 : ℝ) * M 1 ≤ S :=
      le_csSup hS_bdd ⟨1, ⟨le_rfl, by norm_num⟩, rfl⟩
    rw [show (2 - (1 : ℝ)) ^ (5 / 2 : ℝ) = 1 by norm_num, one_mul] at h1; linarith only [h1, hS_le]
  have hne1 : ((fun u ↦ ‖u‖) '' Adm 1).Nonempty := ⟨‖g₀‖, g₀, hg₀_adm 1 ⟨le_rfl, by norm_num⟩, rfl⟩
  obtain ⟨_, ⟨u, hu, rfl⟩, hu_norm_lt⟩ := Real.lt_sInf_add_pos hne1 hη
  have hu_norm : ‖u‖ ≤ C_norm * η := by dsimp [C_norm]; linarith only [hu_norm_lt, hM1_le]
  have hu_sq : ‖u‖ ^ 2 ≤ C_norm ^ 2 * η ^ 2 := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) hu_norm 2
  intro t ht
  obtain ⟨hg, hh⟩ := grad_hess_le_of_agree_on_ball hτ hv_sol x₀ u hu.1 ht
  exact ⟨hg.trans ((mul_le_mul_of_nonneg_left hu_sq (Nat.cast_nonneg d)).trans (by
      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg C_norm)) (sq_nonneg η))),
    hh.trans ((mul_le_mul_of_nonneg_left hu_sq (sq_nonneg _)).trans (by
      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg C_norm)) (sq_nonneg η)))⟩

/-- **Uniform Far-Field Derivative Decay for Bounded Classical Pressure Solutions of the PME**
(under standard Lean axioms): if `v` is a global classical pressure solution of the porous medium
equation (`m > 1`, `d ≥ 1`) with `ε ≤ v ≤ M` (`ε > 0`) on `ℝ^d × [0, ∞)` and `v(x, 0) = ε` for
`‖x‖ > R₀`, then on every compact time slab `[0, τ]`, both `|∇ v(x, t)|² / v(x, t)` and
`|D² v(x, t)|_F²` vanish uniformly as `‖x‖ → ∞`. -/
theorem far_field_pressure_decay_of_classical_bounded
    {d : ℕ} {m ε M R₀ : ℝ}
    {v : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    (hm : 1 < m) (hε : 0 < ε) (hR₀ : 0 ≤ R₀)
    (hv_sol : ∀ T > 0, _root_.PorousMedium.IsClassicalPressureSolOn d m T v)
    (hinit : ∀ x : EuclideanSpace ℝ (Fin d), R₀ < ‖x‖ → v x 0 = ε)
    (hbdd : ∀ x : EuclideanSpace ℝ (Fin d), ∀ t ≥ 0, ε ≤ v x t ∧ v x t ≤ M) :
    ∀ τ > 0, ∀ δ > 0, ∃ R ≥ 0,
      ∀ t ∈ Set.Icc 0 τ, ∀ x : EuclideanSpace ℝ (Fin d), R < ‖x‖ →
        _root_.PorousMedium.gradNormSq (fun y ↦ v y t) x < δ * v x t ∧
        _root_.PorousMedium.hessFrobSq (fun y ↦ v y t) x < δ := by
  intro τ hτ δ hδ
  have hv_τ1 := hv_sol (τ + 1) (by linarith)
  obtain ⟨A, hA_pos, C₀, hC₀_pos, hval_decay⟩ :=
    far_field_value_bound hm hε hR₀ hτ hv_τ1 hinit (fun x t ht ↦ hbdd x t ht.1)
  obtain ⟨η₀, hη₀_pos, C_loc, hCloc_nonneg, hloc⟩ :=
    local_c2_bound_of_small_oscillation (d := d) hm hε hτ
  let target : ℝ := min (δ * ε) δ
  have htarget_pos : 0 < target := lt_min (mul_pos hδ hε) hδ
  let η : ℝ := min η₀ (Real.sqrt (target / (2 * (C_loc + 1))))
  have hη_pos : 0 < η := lt_min hη₀_pos (Real.sqrt_pos.mpr (by positivity))
  have hCη_lt : C_loc * η ^ 2 < target := by
    have hη_sq : η ^ 2 ≤ target / (2 * (C_loc + 1)) := by
      have h2 := mul_self_le_mul_self hη_pos.le (min_le_right η₀ _)
      rwa [Real.mul_self_sqrt (by positivity), ← sq] at h2
    have hpos : 0 < C_loc + 1 := by linarith only [hCloc_nonneg]
    calc C_loc * η ^ 2 ≤ C_loc * (target / (2 * (C_loc + 1))) :=
            mul_le_mul_of_nonneg_left hη_sq hCloc_nonneg
      _ < (C_loc + 1) * (target / (2 * (C_loc + 1))) :=
            mul_lt_mul_of_pos_right (lt_add_one C_loc) (by positivity)
      _ = target / 2 := by field_simp [hpos.ne']
      _ < target := half_lt_self htarget_pos
  let R : ℝ := max (R₀ + 3) (C₀ * τ + max 0 (Real.log (A / η)) + 4)
  refine ⟨R, (show 0 ≤ R₀ + 3 by linarith only [hR₀]).trans (le_max_left _ _), fun t ht x hx ↦ ?_⟩
  have hdist_sub : ∀ y : E d, ‖x‖ - ‖y‖ ≤ dist y x := fun y ↦ by
    rw [dist_comm, dist_eq_norm]; exact norm_sub_norm_le x y
  have hball_init : ∀ y : E d, dist y x < 3 → v y 0 = ε := fun y hy ↦
    hinit y (by
      linarith only [hdist_sub y, hy,
        le_max_left (R₀ + 3) (C₀ * τ + max 0 (Real.log (A / η)) + 4), hx])
  have hball_val : ∀ y : E d, dist y x < 3 → ∀ s ∈ Set.Icc 0 τ, |v y s - ε| ≤ η :=
    fun y hy s hs ↦ by
    rw [abs_of_nonneg (sub_nonneg.mpr (hbdd y s hs.1).1)]
    have hy_gt : C₀ * τ + Real.log (A / η) < ‖y‖ := by
      linarith only [hdist_sub y, hy,
        le_max_right (R₀ + 3) (C₀ * τ + max 0 (Real.log (A / η)) + 4),
        le_max_right (0 : ℝ) (Real.log (A / η)), hx]
    have hy_le_sqrt : ‖y‖ ≤ Real.sqrt (1 + ‖y‖ ^ 2) := by
      simpa [Real.sqrt_sq (norm_nonneg y)] using
        Real.sqrt_le_sqrt (show ‖y‖ ^ 2 ≤ 1 + ‖y‖ ^ 2 by linarith)
    have hexp_le : C₀ * s - Real.sqrt (1 + ‖y‖ ^ 2) ≤ -Real.log (A / η) := by
      linarith only [mul_le_mul_of_nonneg_left hs.2 hC₀_pos.le, hy_gt, hy_le_sqrt]
    calc v y s - ε ≤ A * Real.exp (C₀ * s - Real.sqrt (1 + ‖y‖ ^ 2)) := hval_decay s hs y
      _ ≤ A * Real.exp (-Real.log (A / η)) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_le) hA_pos.le
      _ = A * (A / η)⁻¹ := by rw [Real.exp_neg, Real.exp_log (div_pos hA_pos hη_pos)]
      _ = η := by field_simp [hA_pos.ne', hη_pos.ne']
  obtain ⟨hg, hh⟩ := hloc hv_τ1 x hη_pos (min_le_left _ _) hball_init hball_val t ht
  exact ⟨hg.trans_lt (hCη_lt.trans_le ((min_le_left _ _).trans
      (mul_le_mul_of_nonneg_left (hbdd x t ht.1).1 hδ.le))),
    hh.trans_lt (hCη_lt.trans_le (min_le_right _ _))⟩

end PaperLib.PorousMedium
