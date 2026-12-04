/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.LocallyConvex.PeriodicSchauder.TorusFourierInversion

import Mathlib.Analysis.LocallyConvex.WithSeminorms

/-!
# Exponential-Schwartz Projective Tensor Isomorphisms on Tori and the Circle Product

This module establishes the completed projective tensor product isomorphism
$$
  \mathcal{S}_E(\mathbb{R}) \widehat{\otimes}_\pi C^\infty(\mathbb{T}^d \times Q, \mathbb{C})
  \;\simeq_L\;
  \mathcal{S}_E((\mathbb{T}^d \times Q) \times \mathbb{R})
$$
for arbitrary torus dimension `d : ℕ` and finite discrete factor `Q`, derives the 1D specialization
for $\mathbb{T}^1 \times \mathbb{R}$, and deduces the topological linear isomorphism
$$
  \mathcal{S}_E(\mathbb{S}^1 \times \mathbb{R}_{>0})
  \;\simeq_L\;
  \mathcal{S}_E(\mathbb{R}_{>0}) \widehat{\otimes}_\pi \mathcal{S}(\mathbb{S}^1)
$$
together with Fréchet and bornological space properties on the compact abelian Lie modulated group
$\mathbb{S}^1 \times \mathbb{R}_{>0}$.

## Main definitions

- `PaperLib.PeriodicSchauder.mulTensorBilinear`,
  `PaperLib.PeriodicSchauder.mulTensorProjCLM`,
  `PaperLib.PeriodicSchauder.mulTensorToTorusRealCLM`: multiplication operator
  $\mathcal{S}_E(\mathbb{R}) \widehat{\otimes}_\pi C^\infty(\mathbb{T}^d \times Q, \mathbb{C})
  \to_L \mathcal{S}_E((\mathbb{T}^d \times Q) \times \mathbb{R})$.
- `PaperLib.PeriodicSchauder.torusRealToTensorCLM`: inverse continuous linear Fourier expansion
  operator.
- `PaperLib.PeriodicSchauder.completedProjectiveTensorEquivExpSchwartzTorus`,
  `PaperLib.PeriodicSchauder.completedProjectiveTensorEquivExpSchwartzTorus1D`: general and 1D
  torus completed projective tensor equivalences.
- `PaperLib.PeriodicSchauder.expSchwartzCircleProdEquivTorus1D`,
  `PaperLib.PeriodicSchauder.expSchwartzCircleProdEquivCompletedProjectiveTensor`: canonical
  isomorphisms on $\mathbb{S}^1 \times \mathbb{R}_{>0}$.

## Main results

- `PaperLib.PeriodicSchauder.torusRealToTensorCLM_comp_mulTensorToTorusRealCLM`,
  `PaperLib.PeriodicSchauder.mulTensorToTorusRealCLM_comp_torusRealToTensorCLM_apply`: mutual
  inverse identities.
- `PaperLib.PeriodicSchauder.bornologicalSpace_completedProjectiveTensor_expSchwartzPos_circle`:
  $\mathcal{S}_E(\mathbb{R}_{>0}) \widehat{\otimes}_\pi \mathcal{S}(\mathbb{S}^1)$ is a Fréchet
  space, hence bornological.
-/

public section

noncomputable section

open Bornology Filter Function LocallyConvex MeasureTheory Set Topology
open scoped BigOperators ComplexOrder ContDiff NNReal Uniformity

namespace PaperLib.PeriodicSchauder

open _root_.PeriodicSchauder
open ModulatedBruhat

section TorusTensorIso

/-- Uniform Leibniz bound for `g(z, q) * f(u)` on `(Fin d → ℝ) × ℝ`. -/
private theorem prod_pointwise_bound {d : ℕ} {Q : Type*} [Fintype Q]
    (f : ExpSchwartzReal) (g : SmoothTorusFin d Q) (α m : ℕ) {Mf Mg : ℝ} (hMg0 : 0 ≤ Mg)
    (hMf : ∀ j ≤ m, ExpSchwartzTorusReal.seminorm ℂ 0 PUnit α j f ≤ Mf)
    (hMg : ∀ j ≤ m, SmoothTorusFin.seminorm ℂ d Q j g ≤ Mg)
    (q : Q) (p : (Fin d → ℝ) × ℝ) :
    Real.exp ((α : ℝ) * |p.2|) *
        ‖iteratedFDeriv ℝ m (fun x : (Fin d → ℝ) × ℝ ↦ g.toFun x.1 q * f.eval x.2) p‖ ≤
      (∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ)) * Mg * Mf := by
  let fstCLM : ((Fin d → ℝ) × ℝ) →L[ℝ] (Fin d → ℝ) := ContinuousLinearMap.fst ℝ (Fin d → ℝ) ℝ
  let sndCLM : ((Fin d → ℝ) × ℝ) →L[ℝ] ℝ := ContinuousLinearMap.snd ℝ (Fin d → ℝ) ℝ
  have hfst_le : ‖fstCLM‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by
    simpa [fstCLM] using norm_fst_le x
  have hsnd_le : ‖sndCLM‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by
    simpa [sndCLM] using norm_snd_le x
  have hmul := norm_iteratedFDeriv_mul_le (𝕜 := ℝ) (n := m)
    ((g.smooth' q).comp fstCLM.contDiff) (f.contDiff_eval.comp sndCLM.contDiff) p
    (WithTop.coe_le_coe.2 le_top)
  calc Real.exp ((α : ℝ) * |p.2|) *
        ‖iteratedFDeriv ℝ m (fun x : (Fin d → ℝ) × ℝ ↦ g.slice q (fstCLM x) * f.eval (sndCLM x))
          p‖
      ≤ Real.exp ((α : ℝ) * |p.2|) * ∑ i ∈ Finset.range (m + 1),
          (m.choose i : ℝ) * ‖iteratedFDeriv ℝ i (g.slice q ∘ fstCLM) p‖ *
            ‖iteratedFDeriv ℝ (m - i) (f.eval ∘ sndCLM) p‖ :=
        mul_le_mul_of_nonneg_left hmul (Real.exp_pos _).le
    _ = ∑ i ∈ Finset.range (m + 1),
          (m.choose i : ℝ) * ‖iteratedFDeriv ℝ i (g.slice q ∘ fstCLM) p‖ *
            (Real.exp ((α : ℝ) * |p.2|) * ‖iteratedFDeriv ℝ (m - i) (f.eval ∘ sndCLM) p‖) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
    _ ≤ ∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) * Mg * Mf := by
        refine Finset.sum_le_sum fun i hi ↦ ?_
        have hi_le : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        have h1 := fstCLM.norm_iteratedFDeriv_comp_right_le (g.smooth' q) p (i := i)
          (WithTop.coe_le_coe.2 le_top)
        have hg_bd : ‖iteratedFDeriv ℝ i (g.slice q ∘ fstCLM) p‖ ≤ Mg :=
          (h1.trans ((mul_le_mul_of_nonneg_left (pow_le_one₀ (norm_nonneg _) hfst_le)
            (norm_nonneg _)).trans_eq (mul_one _))).trans
            ((SmoothTorusFin.le_seminorm ℂ i g q p.1).trans (hMg i hi_le))
        have h2 := sndCLM.norm_iteratedFDeriv_comp_right_le f.contDiff_eval p (i := m - i)
          (WithTop.coe_le_coe.2 le_top)
        have hf_bd : Real.exp ((α : ℝ) * |p.2|) *
            ‖iteratedFDeriv ℝ (m - i) (f.eval ∘ sndCLM) p‖ ≤ Mf := by
          have h2' : ‖iteratedFDeriv ℝ (m - i) (f.eval ∘ sndCLM) p‖ ≤
              ‖iteratedDeriv (m - i) f.eval p.2‖ := by
            rw [← norm_iteratedFDeriv_eq_norm_iteratedDeriv]
            exact h2.trans ((mul_le_mul_of_nonneg_left (pow_le_one₀ (norm_nonneg _) hsnd_le)
              (norm_nonneg _)).trans_eq (mul_one _))
          exact (mul_le_mul_of_nonneg_left h2' (Real.exp_pos _).le).trans
            ((norm_iteratedDeriv_slice_le f α (m - i) Fin.elim0 p.2).trans
              (hMf (m - i) (Nat.sub_le m i)))
        exact mul_le_mul (mul_le_mul_of_nonneg_left hg_bd (Nat.cast_nonneg _)) hf_bd
          (by positivity) (mul_nonneg (Nat.cast_nonneg _) hMg0)
    _ = (∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ)) * Mg * Mf := by
        rw [Finset.sum_mul, Finset.sum_mul]

/-- Bilinear product `(f, g) ↦ ((z, q, u) ↦ g(z, q) * f(u))` into
`ExpSchwartzTorusReal d Q`. -/
def mulTensorBilinear (d : ℕ) (Q : Type*) [Fintype Q] :
    ExpSchwartzReal →ₗ[ℂ] SmoothTorusFin d Q →ₗ[ℂ] ExpSchwartzTorusReal d Q where
  toFun f :=
    { toFun := fun g ↦
        { toFun := fun z q u ↦ g.toFun z q * f.eval u
          periodic' := fun z k q u ↦ by rw [g.periodic' z k q]
          smooth' := fun q ↦
            ((g.smooth' q).comp contDiff_fst).mul (f.contDiff_eval.comp contDiff_snd)
          decay' := fun α m ↦ by
            let Mf : ℝ := ∑ j ∈ Finset.range (m + 1),
              ExpSchwartzTorusReal.seminorm ℂ 0 PUnit α j f
            let Mg : ℝ := ∑ j ∈ Finset.range (m + 1), SmoothTorusFin.seminorm ℂ d Q j g
            refine ⟨(∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ)) * Mg * Mf, fun q p ↦
              prod_pointwise_bound f g α m
                (Finset.sum_nonneg fun _ _ ↦ apply_nonneg _ _)
                (fun j hj ↦ Finset.single_le_sum (fun _ _ ↦ apply_nonneg _ _)
                  (Finset.mem_range.mpr (Nat.lt_succ_of_le hj)))
                (fun j hj ↦ Finset.single_le_sum (fun _ _ ↦ apply_nonneg _ _)
                  (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))) q p⟩ }
      map_add' := fun _ _ ↦ ExpSchwartzTorusReal.ext fun _ _ _ ↦ add_mul _ _ _
      map_smul' := fun c g ↦ ExpSchwartzTorusReal.ext fun z q u ↦ by
        change (c * g.toFun z q) * f.eval u = c * (g.toFun z q * f.eval u); ring }
  map_add' _ _ := LinearMap.ext fun _ ↦ ExpSchwartzTorusReal.ext fun _ _ _ ↦ mul_add _ _ _
  map_smul' c f := LinearMap.ext fun g ↦ ExpSchwartzTorusReal.ext fun z q u ↦ by
    change g.toFun z q * (c * f.eval u) = c * (g.toFun z q * f.eval u); ring

private instance uniformContinuousConstSMul_expSchwartzTorusReal (d : ℕ) (Q : Type*) [Fintype Q] :
    UniformContinuousConstSMul ℂ (ExpSchwartzTorusReal d Q) := by
  refine ⟨fun c ↦ ?_⟩
  let f : ExpSchwartzTorusReal d Q →ₗ[ℂ] ExpSchwartzTorusReal d Q := c • LinearMap.id
  have hf_cont : Continuous f := continuous_const_smul c
  exact uniformContinuous_of_continuousAt_zero f.toAddMonoidHom hf_cont.continuousAt

/-- Continuous linear map on the uncompleted projective tensor product
`ProjectiveTensor ℂ ExpSchwartzReal (SmoothTorusFin d Q) →L[ℂ] ExpSchwartzTorusReal d Q`. -/
def mulTensorProjCLM (d : ℕ) (Q : Type*) [Fintype Q] :
    ProjectiveTensor ℂ ExpSchwartzReal (SmoothTorusFin d Q) →L[ℂ]
      ExpSchwartzTorusReal d Q where
  toLinearMap := (TensorProduct.lift (mulTensorBilinear d Q)).comp
    (ProjectiveTensor.equiv ℂ ExpSchwartzReal (SmoothTorusFin d Q)).toLinearMap
  cont := WithSeminorms.continuous_of_isBounded
    (ProjectiveTensor.withSeminorms (𝕜 := ℂ) (E := ExpSchwartzReal) (F := SmoothTorusFin d Q))
    (ExpSchwartzTorusReal.withSeminorms ℂ) _ fun ⟨α, m⟩ ↦ by
    let pE : Seminorm ℂ ExpSchwartzReal :=
      ∑ j ∈ Finset.range (m + 1), ExpSchwartzTorusReal.seminorm ℂ 0 PUnit α j
    let qF : Seminorm ℂ (SmoothTorusFin d Q) :=
      ∑ j ∈ Finset.range (m + 1), SmoothTorusFin.seminorm ℂ d Q j
    have hpE : Continuous pE :=
      Seminorm.continuous_finsetSum fun j _ ↦
        (ExpSchwartzTorusReal.withSeminorms ℂ).continuous_seminorm (α, j)
    have hqF : Continuous qF :=
      Seminorm.continuous_finsetSum fun j _ ↦
        (SmoothTorusFin.withSeminorms ℂ).continuous_seminorm j
    let C : ℝ≥0 := ⟨∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ),
      Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _⟩
    refine ⟨{(⟨pE, hpE⟩, ⟨qF, hqF⟩)}, C, ?_⟩
    rw [Finset.sup_singleton]
    refine Seminorm.le_def.2 fun u ↦ ?_
    change ExpSchwartzTorusReal.seminorm ℂ d Q α m
        (TensorProduct.lift (mulTensorBilinear d Q) u.toTensorProduct) ≤
      (C : ℝ) * (pE.projectiveTensor qF) u.toTensorProduct
    refine Seminorm.apply_lift_le_mul_projectiveTensor pE qF
      (ExpSchwartzTorusReal.seminorm ℂ d Q α m) (mulTensorBilinear d Q) (fun f g ↦ ?_)
      u.toTensorProduct
    refine ExpSchwartzTorusReal.seminorm_le_bound ℂ α m (mulTensorBilinear d Q f g)
      (mul_nonneg (mul_nonneg C.2 (apply_nonneg _ _)) (apply_nonneg _ _)) fun q p ↦ ?_
    have hbd := prod_pointwise_bound f g α m (Mf := pE f) (Mg := qF g) (apply_nonneg _ _)
      (fun j hj ↦ by
        have h1 : pE f = ∑ r ∈ Finset.range (m + 1),
            ExpSchwartzTorusReal.seminorm ℂ 0 PUnit α r f := by simp [pE]
        rw [h1]
        exact Finset.single_le_sum (fun _ _ ↦ apply_nonneg _ _)
          (Finset.mem_range.mpr (Nat.lt_succ_of_le hj)))
      (fun j hj ↦ by
        have h1 : qF g = ∑ r ∈ Finset.range (m + 1), SmoothTorusFin.seminorm ℂ d Q r g := by
          simp [qF]
        rw [h1]
        exact Finset.single_le_sum (fun _ _ ↦ apply_nonneg _ _)
          (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))) q p
    refine hbd.trans_eq ?_
    change (∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ)) * qF g * pE f =
      (∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ)) * pE f * qF g
    ring

/-- Continuous linear map
`CompletedProjectiveTensor ℂ ExpSchwartzReal (SmoothTorusFin d Q) →L[ℂ]
ExpSchwartzTorusReal d Q` induced by `mulTensorBilinear d Q`. -/
def mulTensorToTorusRealCLM (d : ℕ) (Q : Type*) [Fintype Q] :
    CompletedProjectiveTensor ℂ ExpSchwartzReal (SmoothTorusFin d Q) →L[ℂ]
      ExpSchwartzTorusReal d Q :=
  (mulTensorProjCLM d Q).fromCompletion

/-- Pointwise action of `mulTensorToTorusRealCLM d Q` on pure tensors. -/
theorem mulTensorToTorusRealCLM_tmul (d : ℕ) (Q : Type*) [Fintype Q]
    (f : ExpSchwartzReal) (g : SmoothTorusFin d Q) (z : Fin d → ℝ) (q : Q) (u : ℝ) :
    (mulTensorToTorusRealCLM d Q (CompletedProjectiveTensor.tmul ℂ ExpSchwartzReal
        (SmoothTorusFin d Q) f g)).toFun z q u =
      g.toFun z q * f.eval u := by
  change ((mulTensorProjCLM d Q).fromCompletion
    ((ProjectiveTensor.tmul ℂ ExpSchwartzReal (SmoothTorusFin d Q) f g :
      ProjectiveTensor ℂ ExpSchwartzReal (SmoothTorusFin d Q)) :
      CompletedProjectiveTensor ℂ ExpSchwartzReal (SmoothTorusFin d Q))).toFun z q u = _
  rw [ContinuousLinearMap.fromCompletion_apply_coe]
  rfl

private theorem fourierSeries_tensor_seminorm_bound {d : ℕ} {Q : Type*} [Fintype Q]
    [DecidableEq Q] (p : Seminorm ℂ ExpSchwartzReal) (hp : Continuous p)
    (q : Seminorm ℂ (SmoothTorusFin d Q)) (hq : Continuous q) :
    ∃ (s : Finset (ℕ × ℕ)) (C : ℝ≥0), ∀ F : ExpSchwartzTorusReal d Q,
      Summable (fun nq : (Fin d → ℤ) × Q ↦ CompletedProjectiveTensor.seminorm hp hq
        (CompletedProjectiveTensor.tmul ℂ ExpSchwartzReal (SmoothTorusFin d Q)
          (fourierCoeffRealCLM d Q nq.1 nq.2 F) (fourierModeSmoothAt nq.1 nq.2))) ∧
      (∑' nq : (Fin d → ℤ) × Q, CompletedProjectiveTensor.seminorm hp hq
        (CompletedProjectiveTensor.tmul ℂ ExpSchwartzReal (SmoothTorusFin d Q)
          (fourierCoeffRealCLM d Q nq.1 nq.2 F) (fourierModeSmoothAt nq.1 nq.2))) ≤
        (C : ℝ) * (s.sup (ExpSchwartzTorusReal.seminormFamily ℂ d Q)) F := by
  obtain ⟨sE, CE, _, hCE⟩ := Seminorm.bound_of_continuous
    (ExpSchwartzTorusReal.withSeminorms ℂ) p hp
  obtain ⟨sF, CF, _, hCF⟩ := Seminorm.bound_of_continuous
    (SmoothTorusFin.withSeminorms ℂ) q hq
  let M : ℕ := sF.sup id
  let Rmax : ℕ := 2 * d + M
  let s1 : Finset (ℕ × ℕ) :=
    sE.biUnion fun am ↦ (Finset.range (Rmax + 1)).image fun k ↦ (am.1, am.2 + k)
  let s : Finset (ℕ × ℕ) := sE ∪ s1
  let w : (Fin d → ℤ) → ℝ := fun n ↦
    ∏ i : Fin d, if n i = 0 then (1 : ℝ) else ((2 * Real.pi * |(n i : ℝ)|)⁻¹) ^ 2
  let Wsum : ℝ := ∑' n : Fin d → ℤ, w n
  have hWsum0 : 0 ≤ Wsum := tsum_nonneg fun n ↦ Finset.prod_nonneg fun i _ ↦ by
    by_cases hi : n i = 0 <;> simp only [hi, ↓reduceIte] <;> positivity
  let dScale : ℝ := (d : ℝ) ^ M
  let C : ℝ≥0 := ⟨(Fintype.card Q : ℝ) * (CE : ℝ) * (CF : ℝ) * max 1 dScale * Wsum,
    by positivity⟩
  refine ⟨s, C, fun F ↦ ?_⟩
  let SF : ℝ := (s.sup (ExpSchwartzTorusReal.seminormFamily ℂ d Q)) F
  have hSF0 : 0 ≤ SF := apply_nonneg _ F
  have hterm : ∀ nq : (Fin d → ℤ) × Q,
      CompletedProjectiveTensor.seminorm hp hq
        (CompletedProjectiveTensor.tmul ℂ ExpSchwartzReal (SmoothTorusFin d Q)
          (fourierCoeffRealCLM d Q nq.1 nq.2 F) (fourierModeSmoothAt nq.1 nq.2)) ≤
        ((CE : ℝ) * (CF : ℝ) * max 1 dScale * SF) * w nq.1 := fun ⟨n, q₀⟩ ↦ by
    refine (CompletedProjectiveTensor.seminorm_tmul_le hp hq _ _).trans ?_
    by_cases hn0 : n = 0
    · subst hn0
      have hp0 : p (fourierCoeffRealCLM d Q 0 q₀ F) ≤ (CE : ℝ) * SF := by
        refine (hCE _).trans (mul_le_mul_of_nonneg_left ?_ CE.2)
        refine Seminorm.finset_sup_apply_le hSF0 fun am ham ↦ ?_
        exact (seminorm_fourierCoeffRealCLM_le_seminorm d Q 0 q₀ am.1 am.2 F).trans
          ((Finset.le_sup (f := ExpSchwartzTorusReal.seminormFamily ℂ d Q)
            (Finset.mem_union_left s1 ham)) F)
      have hq0 : q (fourierModeSmoothAt (0 : Fin d → ℤ) q₀) ≤ (CF : ℝ) := by
        refine (hCF _).trans ?_
        have hsup : (sF.sup (SmoothTorusFin.seminormFamily ℂ d Q))
            (fourierModeSmoothAt (0 : Fin d → ℤ) q₀) ≤ 1 :=
          Seminorm.finset_sup_apply_le zero_le_one fun k _ ↦
            (seminorm_fourierModeSmoothAt_le (0 : Fin d → ℤ) q₀ k).trans (by
              simp only [Pi.zero_apply, Int.cast_zero, abs_zero, mul_zero,
                Finset.sum_const_zero]
              cases k <;> norm_num)
        exact (mul_le_mul_of_nonneg_left hsup CF.2).trans_eq (mul_one _)
      have hw0 : w (0 : Fin d → ℤ) = 1 := by simp [w]
      rw [hw0, mul_one]
      calc p (fourierCoeffRealCLM d Q 0 q₀ F) * q (fourierModeSmoothAt (0 : Fin d → ℤ) q₀)
          ≤ ((CE : ℝ) * SF) * (CF : ℝ) :=
            mul_le_mul hp0 hq0 (apply_nonneg _ _) (by positivity)
        _ = (CE : ℝ) * (CF : ℝ) * 1 * SF := by ring
        _ ≤ (CE : ℝ) * (CF : ℝ) * max 1 dScale * SF := by
            gcongr; exact le_max_left 1 dScale
    · have hne_ex : ∃ i : Fin d, n i ≠ 0 := by
        by_contra! hall; exact hn0 (funext hall)
      have hne_univ : (Finset.univ : Finset (Fin d)).Nonempty :=
        let ⟨i, _⟩ := hne_ex; ⟨i, Finset.mem_univ i⟩
      obtain ⟨j₀, _, hj₀⟩ := Finset.exists_max_image Finset.univ (fun i ↦ |(n i : ℝ)|) hne_univ
      have hnj₀ : n j₀ ≠ 0 := by
        obtain ⟨i₀, hi₀⟩ := hne_ex
        have hpos : (0 : ℝ) < |(n i₀ : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hi₀)
        exact Int.cast_ne_zero.mp (abs_pos.mp (hpos.trans_le (hj₀ i₀ (Finset.mem_univ i₀))))
      have h2π_j₀ : 1 ≤ 2 * Real.pi * |(n j₀ : ℝ)| := by
        have h1 : (1 : ℝ) ≤ |(n j₀ : ℝ)| := by exact_mod_cast Int.one_le_abs hnj₀
        have hpi : (1 : ℝ) ≤ 2 * Real.pi := by linarith [Real.two_le_pi]
        nlinarith
      have hsum_le : ∑ i : Fin d, |(n i : ℝ)| ≤ (d : ℝ) * |(n j₀ : ℝ)| := by
        calc ∑ i : Fin d, |(n i : ℝ)| ≤ ∑ _i : Fin d, |(n j₀ : ℝ)| :=
              Finset.sum_le_sum fun i hi ↦ hj₀ i hi
          _ = (d : ℝ) * |(n j₀ : ℝ)| := by simp
      let r : Fin d → ℕ := fun i ↦ (if n i = 0 then 0 else 2) + (if i = j₀ then M else 0)
      have hr_hn : ∀ i, r i ≠ 0 → n i ≠ 0 := fun i hri hni ↦ by
        by_cases hij : i = j₀
        · subst hij; exact hnj₀ hni
        · simp [r, hni, hij] at hri
      have hr_sum_le : ∑ i : Fin d, r i ≤ Rmax := by
        calc ∑ i : Fin d, r i
            = ∑ i : Fin d, (if n i = 0 then 0 else 2) + ∑ i : Fin d, (if i = j₀ then M else 0) :=
              Finset.sum_add_distrib
          _ ≤ ∑ _i : Fin d, 2 + M := by
              gcongr
              · split_ifs <;> omega
              · simp
          _ = 2 * d + M := by simp [mul_comm]
      have hprod_eq : (∏ i : Fin d, (2 * Real.pi * |(n i : ℝ)|)⁻¹ ^ r i) =
          w n * ((2 * Real.pi * |(n j₀ : ℝ)|)⁻¹) ^ M := by
        have h1 : (∏ i : Fin d, (2 * Real.pi * |(n i : ℝ)|)⁻¹ ^ r i) =
            (∏ i : Fin d, (2 * Real.pi * |(n i : ℝ)|)⁻¹ ^ (if n i = 0 then 0 else 2)) *
              (∏ i : Fin d, (2 * Real.pi * |(n i : ℝ)|)⁻¹ ^ (if i = j₀ then M else 0)) := by
          simp_rw [r, pow_add, Finset.prod_mul_distrib]
        rw [h1]
        congr 1
        · refine Finset.prod_congr rfl fun i _ ↦ ?_
          by_cases hi : n i = 0 <;> simp only [hi, ↓reduceIte, pow_zero]
        · rw [Finset.prod_eq_single j₀]
          · simp
          · intro i _ hij; simp [hij]
          · intro hm; exact absurd (Finset.mem_univ j₀) hm
      have hp_n : p (fourierCoeffRealCLM d Q n q₀ F) ≤
          (CE : ℝ) * (w n * ((2 * Real.pi * |(n j₀ : ℝ)|)⁻¹) ^ M) * SF := by
        refine (hCE _).trans ?_
        rw [mul_assoc]; refine mul_le_mul_of_nonneg_left ?_ CE.2
        refine Seminorm.finset_sup_apply_le (by positivity) fun am ham ↦ ?_
        have hbd := seminorm_fourierCoeffRealCLM_multi_le n q₀ r hr_hn am.1 am.2 F
        rw [hprod_eq] at hbd
        refine hbd.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
        have hmem : (am.1, am.2 + ∑ i : Fin d, r i) ∈ s := by
          refine Finset.mem_union_right sE (Finset.mem_biUnion.mpr ⟨am, ham, ?_⟩)
          exact Finset.mem_image.mpr
            ⟨∑ i : Fin d, r i, Finset.mem_range.mpr (Nat.lt_succ_of_le hr_sum_le), rfl⟩
        exact (Finset.le_sup (f := ExpSchwartzTorusReal.seminormFamily ℂ d Q) hmem) F
      have hq_n : q (fourierModeSmoothAt n q₀) ≤
          (CF : ℝ) * dScale * (2 * Real.pi * |(n j₀ : ℝ)|) ^ M := by
        refine (hCF _).trans ?_
        have hsup : (sF.sup (SmoothTorusFin.seminormFamily ℂ d Q)) (fourierModeSmoothAt n q₀) ≤
            dScale * (2 * Real.pi * |(n j₀ : ℝ)|) ^ M := by
          refine Seminorm.finset_sup_apply_le (by positivity) fun k hk ↦ ?_
          have h1 := seminorm_fourierModeSmoothAt_le n q₀ k
          have h2 : 2 * Real.pi * ∑ i : Fin d, |(n i : ℝ)| ≤
              (d : ℝ) * (2 * Real.pi * |(n j₀ : ℝ)|) := by
            calc 2 * Real.pi * ∑ i : Fin d, |(n i : ℝ)|
                ≤ 2 * Real.pi * ((d : ℝ) * |(n j₀ : ℝ)|) :=
                  mul_le_mul_of_nonneg_left hsum_le (by positivity)
              _ = (d : ℝ) * (2 * Real.pi * |(n j₀ : ℝ)|) := by ring
          have hkM : k ≤ M := Finset.le_sup (f := id) hk
          have h3 : (2 * Real.pi * ∑ i : Fin d, |(n i : ℝ)|) ^ k ≤
              ((d : ℝ) * (2 * Real.pi * |(n j₀ : ℝ)|)) ^ k :=
            pow_le_pow_left₀ (by positivity) h2 k
          have hd_ge : 1 ≤ (d : ℝ) * (2 * Real.pi * |(n j₀ : ℝ)|) := by
            have hdpos : (1 : ℝ) ≤ (d : ℝ) := by
              obtain ⟨i₀, _⟩ := hne_ex
              exact_mod_cast Nat.succ_le_of_lt (Fin.pos i₀)
            nlinarith
          have h4 : ((d : ℝ) * (2 * Real.pi * |(n j₀ : ℝ)|)) ^ k ≤
              ((d : ℝ) * (2 * Real.pi * |(n j₀ : ℝ)|)) ^ M :=
            pow_le_pow_right₀ hd_ge hkM
          exact (h1.trans (h3.trans h4)).trans_eq (mul_pow (d : ℝ) _ M)
        calc (CF : ℝ) * (sF.sup (SmoothTorusFin.seminormFamily ℂ d Q)) (fourierModeSmoothAt n q₀)
            ≤ (CF : ℝ) * (dScale * (2 * Real.pi * |(n j₀ : ℝ)|) ^ M) :=
              mul_le_mul_of_nonneg_left hsup CF.2
          _ = (CF : ℝ) * dScale * (2 * Real.pi * |(n j₀ : ℝ)|) ^ M := by ring
      have hcancel : ((2 * Real.pi * |(n j₀ : ℝ)|)⁻¹) ^ M *
            (2 * Real.pi * |(n j₀ : ℝ)|) ^ M = 1 := by
        rw [← mul_pow, inv_mul_cancel₀ (by linarith), one_pow]
      calc p (fourierCoeffRealCLM d Q n q₀ F) * q (fourierModeSmoothAt n q₀)
          ≤ ((CE : ℝ) * (w n * ((2 * Real.pi * |(n j₀ : ℝ)|)⁻¹) ^ M) * SF) *
              ((CF : ℝ) * dScale * (2 * Real.pi * |(n j₀ : ℝ)|) ^ M) :=
            mul_le_mul hp_n hq_n (apply_nonneg _ _) (by positivity)
        _ = ((CE : ℝ) * (CF : ℝ) * dScale * SF) * w n *
              (((2 * Real.pi * |(n j₀ : ℝ)|)⁻¹) ^ M * (2 * Real.pi * |(n j₀ : ℝ)|) ^ M) := by
            ring
        _ = ((CE : ℝ) * (CF : ℝ) * dScale * SF) * w n := by rw [hcancel, mul_one]
        _ ≤ ((CE : ℝ) * (CF : ℝ) * max 1 dScale * SF) * w n := by
            gcongr
            exact le_max_right 1 dScale
  have hw_pair : Summable fun nq : (Fin d → ℤ) × Q ↦ w nq.1 := by
    have hq (q₀ : Q) : Summable fun nq : (Fin d → ℤ) × Q ↦ if nq.2 = q₀ then w nq.1 else 0 :=
      (Function.Injective.summable_iff (f := fun nq : (Fin d → ℤ) × Q ↦
          if nq.2 = q₀ then w nq.1 else 0)
        (g := fun n : Fin d → ℤ ↦ (n, q₀))
        (fun a b h ↦ by simpa using h)
        (fun x hx ↦ ite_eq_right_iff.mpr fun hq ↦ absurd ⟨x.1, Prod.ext rfl hq.symm⟩ hx)).mp
        (by simpa [Function.comp_def, w] using summable_prod_inv_two_pi_abs_sq d)
    have hsum := summable_sum (s := (Finset.univ : Finset Q))
      (f := fun (q₀ : Q) (nq : (Fin d → ℤ) × Q) ↦ if nq.2 = q₀ then w nq.1 else 0)
      fun q₀ _ ↦ hq q₀
    refine hsum.congr fun nq ↦ ?_
    simp
  have hw_prod : Summable (fun nq : (Fin d → ℤ) × Q ↦
      ((CE : ℝ) * (CF : ℝ) * max 1 dScale * SF) * w nq.1) :=
    hw_pair.mul_left _
  have hsum_term : Summable fun nq : (Fin d → ℤ) × Q ↦
      CompletedProjectiveTensor.seminorm hp hq
        (CompletedProjectiveTensor.tmul ℂ ExpSchwartzReal (SmoothTorusFin d Q)
          (fourierCoeffRealCLM d Q nq.1 nq.2 F) (fourierModeSmoothAt nq.1 nq.2)) :=
    Summable.of_nonneg_of_le (fun _ ↦ apply_nonneg _ _) hterm hw_prod
  refine ⟨hsum_term, (hsum_term.tsum_le_tsum hterm hw_prod).trans_eq ?_⟩
  have hsplit : (∑' nq : (Fin d → ℤ) × Q,
        ((CE : ℝ) * (CF : ℝ) * max 1 dScale * SF) * w nq.1) =
      ∑ q₀ : Q, ∑' n : Fin d → ℤ,
        ((CE : ℝ) * (CF : ℝ) * max 1 dScale * SF) * w n := by
    let e : Q × (Fin d → ℤ) ≃ (Fin d → ℤ) × Q := Equiv.prodComm Q (Fin d → ℤ)
    rw [← e.tsum_eq]
    have hw_swap : Summable fun p : Q × (Fin d → ℤ) ↦
        ((CE : ℝ) * (CF : ℝ) * max 1 dScale * SF) * w p.2 :=
      e.summable_iff.mpr hw_prod
    have hfib : ∀ q₀ : Q, Summable fun n : Fin d → ℤ ↦
        ((CE : ℝ) * (CF : ℝ) * max 1 dScale * SF) * w n := fun _ ↦
      (summable_prod_inv_two_pi_abs_sq d).mul_left _
    exact (hw_swap.tsum_prod' hfib).trans (tsum_fintype _)
  rw [hsplit]
  simp_rw [tsum_mul_left, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  change (Fintype.card Q : ℝ) * ((CE : ℝ) * (CF : ℝ) * max 1 dScale * SF * Wsum) =
    ((Fintype.card Q : ℝ) * (CE : ℝ) * (CF : ℝ) * max 1 dScale * Wsum) * SF
  ring

private theorem summable_fourierSeries_tensor {d : ℕ} {Q : Type*} [Fintype Q] [DecidableEq Q]
    (F : ExpSchwartzTorusReal d Q) :
    Summable fun nq : (Fin d → ℤ) × Q ↦
      CompletedProjectiveTensor.tmul ℂ ExpSchwartzReal (SmoothTorusFin d Q)
        (fourierCoeffRealCLM d Q nq.1 nq.2 F) (fourierModeSmoothAt nq.1 nq.2) :=
  summable_of_summable_seminorm
    (ProjectiveTensor.withSeminorms (𝕜 := ℂ) (E := ExpSchwartzReal)
      (F := SmoothTorusFin d Q)).completion fun ⟨⟨p, hp⟩, ⟨q, hq⟩⟩ ↦
    ((fourierSeries_tensor_seminorm_bound p hp q hq).choose_spec.choose_spec F).1

/-- Inverse continuous linear Fourier expansion
`ExpSchwartzTorusReal d Q →L[ℂ]
CompletedProjectiveTensor ℂ ExpSchwartzReal (SmoothTorusFin d Q)`. -/
def torusRealToTensorCLM (d : ℕ) (Q : Type*) [Fintype Q] [DecidableEq Q] :
    ExpSchwartzTorusReal d Q →L[ℂ]
      CompletedProjectiveTensor ℂ ExpSchwartzReal (SmoothTorusFin d Q) :=
  let lm : ExpSchwartzTorusReal d Q →ₗ[ℂ]
      CompletedProjectiveTensor ℂ ExpSchwartzReal (SmoothTorusFin d Q) :=
    { toFun := fun F ↦ ∑' nq : (Fin d → ℤ) × Q,
        CompletedProjectiveTensor.tmul ℂ ExpSchwartzReal (SmoothTorusFin d Q)
          (fourierCoeffRealCLM d Q nq.1 nq.2 F) (fourierModeSmoothAt nq.1 nq.2)
      map_add' := fun F₁ F₂ ↦ by
        simp_rw [map_add, LinearMap.add_apply]
        exact (summable_fourierSeries_tensor F₁).tsum_add (summable_fourierSeries_tensor F₂)
      map_smul' := fun c F ↦ by
        simp_rw [map_smul, LinearMap.smul_apply]
        exact (summable_fourierSeries_tensor F).tsum_const_smul c }
  { toLinearMap := lm
    cont := WithSeminorms.continuous_of_isBounded (ExpSchwartzTorusReal.withSeminorms ℂ)
      (ProjectiveTensor.withSeminorms (𝕜 := ℂ) (E := ExpSchwartzReal)
        (F := SmoothTorusFin d Q)).completion lm fun ⟨⟨p, hp⟩, ⟨q, hq⟩⟩ ↦ by
      obtain ⟨s, C, hC⟩ := fourierSeries_tensor_seminorm_bound p hp q hq
      refine ⟨s, C, Seminorm.le_def.2 fun F ↦ ?_⟩
      change CompletedProjectiveTensor.seminorm hp hq (lm F) ≤
        (C : ℝ) * (s.sup (ExpSchwartzTorusReal.seminormFamily ℂ d Q)) F
      have hsem_le : CompletedProjectiveTensor.seminorm hp hq (lm F) ≤
          ∑' nq : (Fin d → ℤ) × Q, CompletedProjectiveTensor.seminorm hp hq
            (CompletedProjectiveTensor.tmul ℂ ExpSchwartzReal (SmoothTorusFin d Q)
              (fourierCoeffRealCLM d Q nq.1 nq.2 F) (fourierModeSmoothAt nq.1 nq.2)) := by
        have htend : Tendsto
            (fun t : Finset ((Fin d → ℤ) × Q) ↦ CompletedProjectiveTensor.seminorm hp hq
              (∑ nq ∈ t, CompletedProjectiveTensor.tmul ℂ ExpSchwartzReal (SmoothTorusFin d Q)
                (fourierCoeffRealCLM d Q nq.1 nq.2 F) (fourierModeSmoothAt nq.1 nq.2)))
            atTop (𝓝 (CompletedProjectiveTensor.seminorm hp hq (lm F))) :=
          (CompletedProjectiveTensor.continuous_seminorm hp hq).continuousAt.tendsto.comp
            (summable_fourierSeries_tensor F).hasSum
        refine le_of_tendsto_of_tendsto htend (hC F).1.hasSum (Eventually.of_forall fun t ↦ ?_)
        exact Finset.le_sum_of_subadditive (CompletedProjectiveTensor.seminorm hp hq)
          (map_zero _).le (map_add_le_add _) t _
      exact hsem_le.trans (hC F).2 }

private theorem fourierCoeff_mulTensor {d : ℕ} {Q : Type*} [Fintype Q]
    (f : ExpSchwartzReal) (g : SmoothTorusFin d Q) (n : Fin d → ℤ) (q₀ : Q) :
    fourierCoeffRealCLM d Q n q₀ (mulTensorToTorusRealCLM d Q
      (CompletedProjectiveTensor.tmul ℂ ExpSchwartzReal (SmoothTorusFin d Q) f g)) =
      smoothTorusFourierCoeff n q₀ g • f := by
  apply ExpSchwartzReal.ext; intro u
  rw [fourierCoeffRealCLM_eval, ExpSchwartzReal.eval_smul]
  have hmul_val : ∀ t : Fin d → ℝ, (mulTensorToTorusRealCLM d Q (CompletedProjectiveTensor.tmul ℂ
      ExpSchwartzReal (SmoothTorusFin d Q) f g)).toFun t q₀ u =
      g.toFun t q₀ * f.eval u := fun t ↦ mulTensorToTorusRealCLM_tmul d Q f g t q₀ u
  simp_rw [hmul_val]
  rw [smoothTorusFourierCoeff_eq]
  have heq : (fun t : Fin d → ℝ ↦
      Complex.exp (-(2 * Real.pi * ∑ i : Fin d, (n i : ℝ) * t i : ℝ) * Complex.I) *
        (g.toFun t q₀ * f.eval u)) =
      fun t ↦ f.eval u * (Complex.exp (-(2 * Real.pi * ∑ i : Fin d, (n i : ℝ) * t i : ℝ) *
        Complex.I) * g.toFun t q₀) := funext fun t ↦ by ring
  rw [heq, torusIntegral_const_mul, mul_comm]

private theorem torusRealToTensorCLM_apply {d : ℕ} {Q : Type*} [Fintype Q] [DecidableEq Q]
    (F : ExpSchwartzTorusReal d Q) :
    torusRealToTensorCLM d Q F = ∑' nq : (Fin d → ℤ) × Q,
      CompletedProjectiveTensor.tmul ℂ ExpSchwartzReal (SmoothTorusFin d Q)
        (fourierCoeffRealCLM d Q nq.1 nq.2 F) (fourierModeSmoothAt nq.1 nq.2) := rfl

private theorem fourierCoeff_mulTensor_tmul_eq {d : ℕ} {Q : Type*} [Fintype Q] [DecidableEq Q]
    (f : ExpSchwartzReal) (g : SmoothTorusFin d Q) (nq : (Fin d → ℤ) × Q) :
    CompletedProjectiveTensor.tmul ℂ ExpSchwartzReal (SmoothTorusFin d Q)
        (fourierCoeffRealCLM d Q nq.1 nq.2 (mulTensorToTorusRealCLM d Q
          (CompletedProjectiveTensor.tmul ℂ ExpSchwartzReal (SmoothTorusFin d Q) f g)))
        (fourierModeSmoothAt nq.1 nq.2) =
      CompletedProjectiveTensor.tmul ℂ ExpSchwartzReal (SmoothTorusFin d Q) f
        (smoothTorusFourierCoeff nq.1 nq.2 g • fourierModeSmoothAt nq.1 nq.2) := by
  rw [fourierCoeff_mulTensor f g nq.1 nq.2]
  rw [map_smul, LinearMap.smul_apply]
  exact ((CompletedProjectiveTensor.tmul ℂ ExpSchwartzReal (SmoothTorusFin d Q) f).map_smul
    (smoothTorusFourierCoeff nq.1 nq.2 g) (fourierModeSmoothAt nq.1 nq.2)).symm

private def tmulRightTorusCLM {d : ℕ} {Q : Type*} [Fintype Q] (f : ExpSchwartzReal) :
    SmoothTorusFin d Q →L[ℂ]
      CompletedProjectiveTensor ℂ ExpSchwartzReal (SmoothTorusFin d Q) where
  toLinearMap := CompletedProjectiveTensor.tmul ℂ ExpSchwartzReal (SmoothTorusFin d Q) f
  cont := (UniformSpace.Completion.continuous_coe _).comp
    (ProjectiveTensor.continuous_tmul_right f)

private theorem torusRealToTensorCLM_hasSum {d : ℕ} {Q : Type*} [Fintype Q] [DecidableEq Q]
    (F : ExpSchwartzTorusReal d Q) :
    HasSum (fun nq : (Fin d → ℤ) × Q ↦ CompletedProjectiveTensor.tmul ℂ ExpSchwartzReal
      (SmoothTorusFin d Q) (fourierCoeffRealCLM d Q nq.1 nq.2 F)
      (fourierModeSmoothAt nq.1 nq.2)) (torusRealToTensorCLM d Q F) := by
  rw [torusRealToTensorCLM_apply F]
  exact (summable_fourierSeries_tensor F).hasSum

/-- Left inverse identity
`torusRealToTensorCLM d Q ∘ mulTensorToTorusRealCLM d Q = id`. -/
theorem torusRealToTensorCLM_comp_mulTensorToTorusRealCLM
    (d : ℕ) (Q : Type*) [Fintype Q] [DecidableEq Q] :
    (torusRealToTensorCLM d Q).comp (mulTensorToTorusRealCLM d Q) =
      ContinuousLinearMap.id ℂ _ := by
  apply CompletedProjectiveTensor.continuousLinearMap_ext
  intro f g
  have h1 := torusRealToTensorCLM_hasSum (mulTensorToTorusRealCLM d Q
    (CompletedProjectiveTensor.tmul ℂ ExpSchwartzReal (SmoothTorusFin d Q) f g))
  have hraw := (tmulRightTorusCLM f).hasSum (hasSum_fourierSeries_smoothTorus g)
  have h2 : HasSum (fun nq : (Fin d → ℤ) × Q ↦ CompletedProjectiveTensor.tmul ℂ ExpSchwartzReal
      (SmoothTorusFin d Q) (fourierCoeffRealCLM d Q nq.1 nq.2 (mulTensorToTorusRealCLM d Q
        (CompletedProjectiveTensor.tmul ℂ ExpSchwartzReal (SmoothTorusFin d Q) f g)))
        (fourierModeSmoothAt nq.1 nq.2))
      (CompletedProjectiveTensor.tmul ℂ ExpSchwartzReal (SmoothTorusFin d Q) f g) :=
    hraw.congr_fun fun nq ↦ fourierCoeff_mulTensor_tmul_eq f g nq
  exact h1.unique h2

/-- Right inverse identity
`mulTensorToTorusRealCLM d Q (torusRealToTensorCLM d Q F) = F`. -/
theorem mulTensorToTorusRealCLM_comp_torusRealToTensorCLM_apply
    {d : ℕ} {Q : Type*} [Fintype Q] [DecidableEq Q] (F : ExpSchwartzTorusReal d Q) :
    mulTensorToTorusRealCLM d Q (torusRealToTensorCLM d Q F) = F := by
  apply ExpSchwartzTorusReal.ext; intro z q u
  let evCLM : ExpSchwartzTorusReal d Q →L[ℂ] ℂ :=
    ⟨{ toFun := fun H ↦ H.toFun z q u, map_add' := fun _ _ ↦ rfl,
       map_smul' := fun _ _ ↦ rfl }, ExpSchwartzTorusReal.continuous_eval z q u⟩
  have hhasSum := (evCLM.comp (mulTensorToTorusRealCLM d Q)).hasSum
    (summable_fourierSeries_tensor F).hasSum
  let w : (Fin d → ℤ) → ℝ := fun n ↦
    ∏ i : Fin d, if n i = 0 then (1 : ℝ) else ((2 * Real.pi * |(n i : ℝ)|)⁻¹) ^ 2
  have hfc_sum : Summable fun n : Fin d → ℤ ↦ torusIntegral fun t ↦
      Complex.exp (-(2 * Real.pi * ∑ i : Fin d, (n i : ℝ) * t i : ℝ) * Complex.I) *
        F.toFun t q u := by
    have hne : (Finset.range (2 * d + 1)).Nonempty :=
      ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ _)⟩
    let S2 : ℝ := (Finset.range (2 * d + 1)).sup' hne fun k ↦
      ExpSchwartzTorusReal.seminorm ℂ d Q 0 k F
    have hmaj : ∀ n : Fin d → ℤ,
        ‖torusIntegral fun t ↦
            Complex.exp (-(2 * Real.pi * ∑ i : Fin d, (n i : ℝ) * t i : ℝ) * Complex.I) *
              F.toFun t q u‖ ≤ S2 * w n := fun n ↦ by
      rw [← fourierCoeffRealCLM_eval d Q n q F u]
      have h1 : ‖(fourierCoeffRealCLM d Q n q F).eval u‖ ≤
          ExpSchwartzTorusReal.seminorm ℂ 0 PUnit 0 0 (fourierCoeffRealCLM d Q n q F) := by
        simpa [ExpSchwartzReal.eval] using
          ExpSchwartzTorusReal.norm_toFun_le_seminorm (fourierCoeffRealCLM d Q n q F) 0
            Fin.elim0 PUnit.unit u
      let r : Fin d → ℕ := fun i ↦ if n i = 0 then 0 else 2
      have hr_hn : ∀ i, r i ≠ 0 → n i ≠ 0 := fun i hri hni ↦ by simp [r, hni] at hri
      have hr_sum_le : ∑ i : Fin d, r i ≤ 2 * d := by
        calc ∑ i : Fin d, r i ≤ ∑ _i : Fin d, 2 :=
              Finset.sum_le_sum fun i _ ↦ by dsimp [r]; split_ifs <;> omega
          _ = 2 * d := by simp [mul_comm]
      have h2 := seminorm_fourierCoeffRealCLM_multi_le n q r hr_hn 0 0 F
      have hprod_eq : (∏ i : Fin d, (2 * Real.pi * |(n i : ℝ)|)⁻¹ ^ r i) = w n := by
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        by_cases hi : n i = 0 <;> simp [r, hi]
      rw [hprod_eq, zero_add] at h2
      have hsem_mono : ExpSchwartzTorusReal.seminorm ℂ d Q 0 (∑ i : Fin d, r i) F ≤ S2 :=
        Finset.le_sup' (fun k ↦ ExpSchwartzTorusReal.seminorm ℂ d Q 0 k F)
          (Finset.mem_range.mpr (Nat.lt_succ_of_le hr_sum_le))
      have hw_nn : 0 ≤ w n := Finset.prod_nonneg fun i _ ↦
        by by_cases hi : n i = 0 <;> simp only [hi, ↓reduceIte] <;> positivity
      exact h1.trans (h2.trans
        ((mul_le_mul_of_nonneg_left hsem_mono hw_nn).trans_eq (mul_comm _ _)))
    exact Summable.of_norm_bounded ((summable_prod_inv_two_pi_abs_sq d).mul_left S2) hmaj
  have hpt_F := hasPointwiseSum_torusIntegral_of_summable
    ((F.smooth' q).comp (contDiff_id.prodMk contDiff_const))
    (fun z' k' ↦ F.periodic' z' k' q u) hfc_sum z
  let e : ((Fin d → ℤ) × Q) ≃ Q × (Fin d → ℤ) := Equiv.prodComm _ _
  have hpt_prod : HasSum (fun nq : (Fin d → ℤ) × Q ↦
      (evCLM.comp (mulTensorToTorusRealCLM d Q))
        (CompletedProjectiveTensor.tmul ℂ ExpSchwartzReal (SmoothTorusFin d Q)
          (fourierCoeffRealCLM d Q nq.1 nq.2 F) (fourierModeSmoothAt nq.1 nq.2)))
      (F.toFun z q u) := by
    refine e.symm.hasSum_iff.mp ?_
    have hsub : ∀ q' : Q, HasSum (fun n : Fin d → ℤ ↦
        (evCLM.comp (mulTensorToTorusRealCLM d Q))
          (CompletedProjectiveTensor.tmul ℂ ExpSchwartzReal (SmoothTorusFin d Q)
            (fourierCoeffRealCLM d Q n q' F) (fourierModeSmoothAt n q')))
        (if q' = q then F.toFun z q u else 0) := fun q' ↦ by
      by_cases hqq : q' = q
      · subst hqq
        rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
        refine hpt_F.congr_fun fun n ↦ ?_
        change (mulTensorToTorusRealCLM d Q (CompletedProjectiveTensor.tmul ℂ ExpSchwartzReal
            (SmoothTorusFin d Q) (fourierCoeffRealCLM d Q n q' F)
            (fourierModeSmoothAt n q'))).toFun z q' u = _
        rw [mulTensorToTorusRealCLM_tmul, fourierCoeffRealCLM_eval]
        simp [fourierModeSmoothAt_toFun, mul_comm]
      · have heq : (fun n : Fin d → ℤ ↦
            (evCLM.comp (mulTensorToTorusRealCLM d Q))
              (CompletedProjectiveTensor.tmul ℂ ExpSchwartzReal (SmoothTorusFin d Q)
                (fourierCoeffRealCLM d Q n q' F) (fourierModeSmoothAt n q'))) =
            fun _ ↦ (0 : ℂ) := funext fun n ↦ by
          change (mulTensorToTorusRealCLM d Q _).toFun z q u = 0
          rw [mulTensorToTorusRealCLM_tmul]
          simp [fourierModeSmoothAt_toFun, Ne.symm hqq]
        rw [heq, ite_eq_right_iff.mpr fun h ↦ absurd h hqq]
        exact hasSum_zero
    have hsum_q : HasSum (fun q' : Q ↦ ∑' n : Fin d → ℤ,
        (evCLM.comp (mulTensorToTorusRealCLM d Q))
          (CompletedProjectiveTensor.tmul ℂ ExpSchwartzReal (SmoothTorusFin d Q)
            (fourierCoeffRealCLM d Q n q' F) (fourierModeSmoothAt n q')))
        (F.toFun z q u) := by
      have hts : (fun q' : Q ↦ ∑' n : Fin d → ℤ,
          (evCLM.comp (mulTensorToTorusRealCLM d Q))
            (CompletedProjectiveTensor.tmul ℂ ExpSchwartzReal (SmoothTorusFin d Q)
              (fourierCoeffRealCLM d Q n q' F) (fourierModeSmoothAt n q'))) =
          fun q' ↦ if q' = q then F.toFun z q u else 0 :=
        funext fun q' ↦ (hsub q').tsum_eq
      rw [hts]
      simpa using (hasSum_fintype fun q' : Q ↦ if q' = q then F.toFun z q u else 0)
    have hsumm_pair : Summable fun p : Q × (Fin d → ℤ) ↦
        (evCLM.comp (mulTensorToTorusRealCLM d Q))
          (CompletedProjectiveTensor.tmul ℂ ExpSchwartzReal (SmoothTorusFin d Q)
            (fourierCoeffRealCLM d Q p.2 p.1 F) (fourierModeSmoothAt p.2 p.1)) :=
      (e.symm.summable_iff (f := fun nq : (Fin d → ℤ) × Q ↦
        (evCLM.comp (mulTensorToTorusRealCLM d Q))
          (CompletedProjectiveTensor.tmul ℂ ExpSchwartzReal (SmoothTorusFin d Q)
            (fourierCoeffRealCLM d Q nq.1 nq.2 F) (fourierModeSmoothAt nq.1 nq.2)))).mpr
        ((evCLM.comp (mulTensorToTorusRealCLM d Q)).summable (summable_fourierSeries_tensor F))
    change HasSum (fun p : Q × (Fin d → ℤ) ↦
        (evCLM.comp (mulTensorToTorusRealCLM d Q))
          (CompletedProjectiveTensor.tmul ℂ ExpSchwartzReal (SmoothTorusFin d Q)
            (fourierCoeffRealCLM d Q p.2 p.1 F) (fourierModeSmoothAt p.2 p.1)))
        (F.toFun z q u)
    rw [hsumm_pair.hasSum_iff, hsumm_pair.tsum_prod' (fun q' ↦ (hsub q').summable)]
    exact hsum_q.tsum_eq
  exact hhasSum.unique hpt_prod

/-- Linear topological equivalence
$\mathcal{S}_E(\mathbb{R}) \widehat{\otimes}_\pi C^\infty(\mathbb{T}^d \times Q, \mathbb{C})
\simeq_L \mathcal{S}_E((\mathbb{T}^d \times Q) \times \mathbb{R})$
for arbitrary torus dimension `d : ℕ` and finite discrete factor `Q`. -/
def completedProjectiveTensorEquivExpSchwartzTorus
    (d : ℕ) (Q : Type*) [Fintype Q] [DecidableEq Q] :
    CompletedProjectiveTensor ℂ ExpSchwartzReal (SmoothTorusFin d Q) ≃L[ℂ]
      ExpSchwartzTorusReal d Q :=
  ContinuousLinearEquiv.equivOfInverse
    (mulTensorToTorusRealCLM d Q) (torusRealToTensorCLM d Q)
    (fun u ↦ DFunLike.congr_fun (torusRealToTensorCLM_comp_mulTensorToTorusRealCLM d Q) u)
    mulTensorToTorusRealCLM_comp_torusRealToTensorCLM_apply

@[simp] theorem completedProjectiveTensorEquivExpSchwartzTorus_apply
    (d : ℕ) (Q : Type*) [Fintype Q] [DecidableEq Q]
    (u : CompletedProjectiveTensor ℂ ExpSchwartzReal (SmoothTorusFin d Q)) :
    completedProjectiveTensorEquivExpSchwartzTorus d Q u =
      mulTensorToTorusRealCLM d Q u := by
  unfold completedProjectiveTensorEquivExpSchwartzTorus
  rfl

@[simp] theorem completedProjectiveTensorEquivExpSchwartzTorus_symm_apply
    (d : ℕ) (Q : Type*) [Fintype Q] [DecidableEq Q]
    (F : ExpSchwartzTorusReal d Q) :
    (completedProjectiveTensorEquivExpSchwartzTorus d Q).symm F =
      torusRealToTensorCLM d Q F := by
  unfold completedProjectiveTensorEquivExpSchwartzTorus
  rfl

/-- 1D specialization of `completedProjectiveTensorEquivExpSchwartzTorus`:
$\mathcal{S}_E(\mathbb{R}) \widehat{\otimes}_\pi C^\infty(\mathbb{T}^1, \mathbb{C}) \simeq_L
\mathcal{S}_E(\mathbb{T}^1 \times \mathbb{R})$. -/
def completedProjectiveTensorEquivExpSchwartzTorus1D :
    CompletedProjectiveTensor ℂ ExpSchwartzReal (SmoothTorusFin 1 Unit) ≃L[ℂ]
      ExpSchwartzTorusReal 1 Unit :=
  completedProjectiveTensorEquivExpSchwartzTorus 1 Unit

end TorusTensorIso

section CircleProdIso

/-- Canonical isomorphism
$\mathcal{S}_E(\mathbb{S}^1 \times \mathbb{R}_{>0}) \simeq_L \mathcal{S}_E(\mathbb{T}^1 \times
\mathbb{R})$. -/
def expSchwartzCircleProdEquivTorus1D :
    ExpSchwartzModulated modulatedGroupCircleProd ≃L[ℂ] ExpSchwartzTorusReal 1 Unit := by
  let M := modulatedGroupCircleProd
  let kerToCircle : M.kerMod →ₜ* Circle :=
    { toFun := fun g ↦ g.1.1
      map_one' := rfl
      map_mul' := fun _ _ ↦ rfl
      continuous_toFun := continuous_fst.comp continuous_subtype_val }
  let circleToKer : Circle →ₜ* M.kerMod :=
    { toFun := fun z ↦ ⟨(z, 1), M.mem_kerMod_iff.mpr (modulus_compactProd (z, (1 : ℝ≥0ˣ)))⟩
      map_one' := rfl
      map_mul' := fun _ _ ↦ Subtype.ext (Prod.ext rfl (mul_one 1).symm)
      continuous_toFun := (continuous_id.prodMk continuous_const).subtype_mk _ }
  let L₁ : TorusHom M.kerMod := (TorusHom.ofChar (ContinuousMonoidHom.id Circle)).comp kerToCircle
  have hfactor : ∀ L : TorusHom M.kerMod, ∃ A : (Fin 1 → ℝ) →L[ℝ] (Fin L.dim → ℝ),
      (∀ k : Fin 1 → ℤ, ∃ k' : Fin L.dim → ℤ, A (fun i ↦ (k i : ℝ)) = fun j ↦ (k' j : ℝ)) ∧
      ∀ (F : ExpSchwartzTorusReal L.dim Unit) (t : Fin 1 → ℝ) (u : ℝ),
        evalTorusReal F (L.proj (circleToKer (AddCircle.toCircle (t 0 : UnitAddCircle)))) u =
          F.toFun (A t) () u := fun L ↦ by
    let Lc : TorusHom Circle := L.comp circleToKer
    choose m hm using fun j : Fin L.dim ↦ (Lc.coordChar j).existsUnique_circle_eq_zpow.exists
    let A : (Fin 1 → ℝ) →L[ℝ] (Fin L.dim → ℝ) :=
      { toFun := fun t j ↦ (m j : ℝ) * t 0
        map_add' := fun _ _ ↦ funext fun j ↦ by simp [mul_add]
        map_smul' := fun c t ↦ funext fun j ↦ by simp [smul_eq_mul]; ring
        cont := continuous_pi fun j ↦ continuous_const.mul (continuous_apply 0) }
    refine ⟨A, fun k ↦ ⟨fun j ↦ m j * k 0, funext fun j ↦ by simp [A]⟩, fun F t u ↦ ?_⟩
    have hproj : L.proj (circleToKer (AddCircle.toCircle (t 0 : UnitAddCircle))) =
        Multiplicative.ofAdd (fun j ↦ (A t j : UnitAddCircle)) := by
      apply Multiplicative.toAdd.injective
      ext j
      have h1 := hm j (AddCircle.toCircle (t 0 : UnitAddCircle))
      have h2 : AddCircle.toCircle ((Multiplicative.toAdd
          (L.proj (circleToKer (AddCircle.toCircle (t 0 : UnitAddCircle))))) j) =
          AddCircle.toCircle (A t j : UnitAddCircle) := by
        have hlc : Lc.coordChar j (AddCircle.toCircle (t 0 : UnitAddCircle)) =
            AddCircle.toCircle ((Multiplicative.toAdd
              (L.proj (circleToKer (AddCircle.toCircle (t 0 : UnitAddCircle))))) j) := rfl
        rw [← hlc, h1, ← AddCircle.toCircle_zsmul, ← QuotientAddGroup.mk_zsmul, zsmul_eq_mul]
        rfl
      have h3 := (AddCircle.homeomorphCircle one_ne_zero).injective (by
        simpa only [AddCircle.homeomorphCircle_apply] using h2)
      simpa only [toAdd_ofAdd] using h3
    rw [hproj, evalTorusReal_mk]
  have hfst_circle : ∀ (z : Circle) (s : ℝ≥0ˣ),
      (M.logSplitEquiv (z, s)).1 = circleToKer z := fun z s ↦ by
    apply Subtype.ext
    rw [M.logSplitEquiv_fst, M.coe_splitEquiv_fst]
    change (z, s) * (ModulatedGroup.sectionHom (G := Circle × ℝ≥0ˣ)
      (ModulatedGroup.modulus (G := Circle × ℝ≥0ˣ) (z, s)))⁻¹ = (z, 1)
    rw [modulus_compactProd, sectionHom_compactProd]
    apply Prod.ext
    · change z * (1 : Circle)⁻¹ = z; simp
    · change s * s⁻¹ = 1; simp
  have hlog_pair : ∀ (z : Circle) (u : ℝ), M.logMod (z, expNNRealUnits u) = u := fun z u ↦ by
    change ModulatedGroup.logMod modulatedGroupCircleProd (z, expNNRealUnits u) = u
    rw [ModulatedGroup.logMod_def, modulus_compactProd, logNNRealUnitsHomeomorph_apply]
    exact log_nnrealUnitsToReal_exp u
  let toTorusLM : ExpSchwartzModulated M →ₗ[ℂ] ExpSchwartzTorusReal 1 Unit :=
    { toFun := fun f ↦
        { toFun := fun t _ u ↦ f.toFun (AddCircle.toCircle (t 0 : UnitAddCircle), expNNRealUnits u)
          periodic' := fun t k _ u ↦ by
            have hmk : ((t 0 + (k 0 : ℝ) : ℝ) : UnitAddCircle) = (t 0 : UnitAddCircle) :=
              QuotientAddGroup.eq.mpr ⟨-k 0, by simp⟩
            exact congrArg (fun x ↦ f.toFun (AddCircle.toCircle x, expNNRealUnits u)) hmk
          smooth' := fun _ ↦ by
            obtain ⟨L, F, hF⟩ := f.exists_factor'
            obtain ⟨A, hA_int, hA⟩ := hfactor L
            have heq : (fun p : (Fin 1 → ℝ) × ℝ ↦
                f.toFun (AddCircle.toCircle (p.1 0 : UnitAddCircle), expNNRealUnits p.2)) =
                (ExpSchwartzTorusReal.pullbackShearCLM A hA_int 0 0 id 0 F).slice () :=
              funext fun p ↦ by
                rw [hF, hfst_circle, hlog_pair, hA F p.1 p.2]
                simp
            rw [heq]
            exact (ExpSchwartzTorusReal.pullbackShearCLM A hA_int 0 0 id 0 F).smooth' ()
          decay' := fun α m ↦ by
            obtain ⟨L, F, hF⟩ := f.exists_factor'
            obtain ⟨A, hA_int, hA⟩ := hfactor L
            have heq : (fun p : (Fin 1 → ℝ) × ℝ ↦
                f.toFun (AddCircle.toCircle (p.1 0 : UnitAddCircle), expNNRealUnits p.2)) =
                (ExpSchwartzTorusReal.pullbackShearCLM A hA_int 0 0 id 0 F).slice () :=
              funext fun p ↦ by
                rw [hF, hfst_circle, hlog_pair, hA F p.1 p.2]
                simp
            refine ⟨ExpSchwartzTorusReal.seminorm ℂ 1 Unit α m
              (ExpSchwartzTorusReal.pullbackShearCLM A hA_int 0 0 id 0 F), fun _ p ↦ ?_⟩
            rw [heq]
            exact ExpSchwartzTorusReal.le_seminorm ℂ α m _ () p }
      map_add' := fun _ _ ↦ ExpSchwartzTorusReal.ext fun _ _ _ ↦ rfl
      map_smul' := fun _ _ ↦ ExpSchwartzTorusReal.ext fun _ _ _ ↦ rfl }
  have hcont : Continuous toTorusLM :=
    (TauCeti.FinalLocallyConvexTopology.continuous_iff_continuous_comp
      (fun L : TorusHom M.kerMod ↦ (ExpSchwartzModulated.stepMap M L).restrictScalars ℝ)
      toTorusLM).mpr fun L ↦ by
      obtain ⟨A, hA_int, hA⟩ := hfactor L
      have hEq : (toTorusLM ∘ fun F : ExpSchwartzTorusReal L.dim Unit ↦
          ExpSchwartzModulated.stepMap M L F) =
          ExpSchwartzTorusReal.pullbackShearCLM A hA_int 0 0 id 0 := funext fun F ↦
        ExpSchwartzTorusReal.ext fun t u_unit u ↦ by
          cases u_unit
          change evalTorusReal F (L.proj (M.logSplitEquiv
              (AddCircle.toCircle (t 0 : UnitAddCircle), expNNRealUnits u)).1)
              (M.logMod (AddCircle.toCircle (t 0 : UnitAddCircle), expNNRealUnits u)) = _
          rw [hfst_circle, hlog_pair, hA F t u]
          simp
      change Continuous (toTorusLM ∘ fun F : ExpSchwartzTorusReal L.dim Unit ↦
        ExpSchwartzModulated.stepMap M L F)
      rw [hEq]
      exact (ExpSchwartzTorusReal.pullbackShearCLM A hA_int 0 0 id 0).continuous
  let toTorusCLM : ExpSchwartzModulated M →L[ℂ] ExpSchwartzTorusReal 1 Unit := ⟨toTorusLM, hcont⟩
  refine ContinuousLinearEquiv.equivOfInverse toTorusCLM (ExpSchwartzModulated.stepCLM M L₁)
    (fun f ↦ ExpSchwartzModulated.ext fun ⟨z, s⟩ ↦ ?_)
    (fun F ↦ ExpSchwartzTorusReal.ext fun t u_unit u ↦ ?_)
  · change evalTorusReal (d := 1) (toTorusCLM f) (L₁.proj (M.logSplitEquiv (z, s)).1)
      (M.logMod (z, s)) = f.toFun (z, s)
    let r : ℝ := ((AddCircle.homeomorphCircle one_ne_zero).symm z).out
    have hzr : AddCircle.toCircle (r : UnitAddCircle) = z := by
      have hr : (r : UnitAddCircle) = (AddCircle.homeomorphCircle one_ne_zero).symm z :=
        QuotientAddGroup.out_eq' _
      rw [hr, ← AddCircle.homeomorphCircle_apply one_ne_zero]
      exact (AddCircle.homeomorphCircle one_ne_zero).apply_symm_apply z
    have hL1 : L₁.proj (M.logSplitEquiv (z, s)).1 =
        Multiplicative.ofAdd (fun _ : Fin 1 ↦ (r : UnitAddCircle)) := by
      rw [hfst_circle]
      apply Multiplicative.toAdd.injective
      ext _
      change Multiplicative.toAdd (circleMulEquivUnitAddCircle z) = (r : UnitAddCircle)
      rw [← hzr, circleMulEquivUnitAddCircle_toCircle, toAdd_ofAdd]
    rw [hL1, evalTorusReal_mk]
    change f.toFun (AddCircle.toCircle (r : UnitAddCircle), expNNRealUnits (M.logMod (z, s))) = _
    have hexp : expNNRealUnits (M.logMod (z, s)) = s := by
      rw [M.logMod_def, modulus_compactProd, logNNRealUnitsHomeomorph_apply, expNNRealUnits_log]
    rw [hzr, hexp]
  · cases u_unit
    change evalTorusReal (d := 1) F (L₁.proj (M.logSplitEquiv
        (AddCircle.toCircle (t 0 : UnitAddCircle), expNNRealUnits u)).1)
        (M.logMod (AddCircle.toCircle (t 0 : UnitAddCircle), expNNRealUnits u)) = F.toFun t () u
    have hL1 : L₁.proj (M.logSplitEquiv
        (AddCircle.toCircle (t 0 : UnitAddCircle), expNNRealUnits u)).1 =
        Multiplicative.ofAdd (fun i : Fin 1 ↦ (t i : UnitAddCircle)) := by
      rw [hfst_circle]
      apply Multiplicative.toAdd.injective
      change (fun i : Fin 1 ↦ Multiplicative.toAdd
          (L₁.proj (circleToKer (AddCircle.toCircle (t 0 : UnitAddCircle)))) i) =
        (fun i : Fin 1 ↦ (t i : UnitAddCircle))
      funext i
      have hi : i = 0 := Subsingleton.elim _ _; subst hi
      change Multiplicative.toAdd (circleMulEquivUnitAddCircle
        (AddCircle.toCircle (t 0 : UnitAddCircle))) = _
      rw [circleMulEquivUnitAddCircle_toCircle, toAdd_ofAdd]
    have hlog : M.logMod (AddCircle.toCircle (t 0 : UnitAddCircle), expNNRealUnits u) = u :=
      hlog_pair (AddCircle.toCircle (t 0 : UnitAddCircle)) u
    rw [hL1, hlog, evalTorusReal_mk]

/-- Linear topological isomorphism for the abelian Lie modulated group
$G = \mathbb{S}^1 \times \mathbb{R}_{>0}$:
$\mathcal{S}_E(\mathbb{S}^1 \times \mathbb{R}_{>0}) \simeq_L
\mathcal{S}_E(\mathbb{R}_{>0}) \widehat{\otimes}_\pi \mathcal{S}(\mathbb{S}^1)$. -/
def expSchwartzCircleProdEquivCompletedProjectiveTensor :
    ExpSchwartzModulated modulatedGroupCircleProd ≃L[ℂ]
      CompletedProjectiveTensor ℂ ExpSchwartzPos (SchwartzBruhatCompact Circle) :=
  let eFactors : CompletedProjectiveTensor ℂ ExpSchwartzReal (SmoothTorusFin 1 Unit) ≃L[ℂ]
      CompletedProjectiveTensor ℂ ExpSchwartzPos (SchwartzBruhatCompact Circle) :=
    ContinuousLinearEquiv.equivOfInverse
      (CompletedProjectiveTensor.map expSchwartzPosEquivReal.symm.toContinuousLinearMap
        SchwartzBruhatCompact.schwartzBruhatCircleEquiv.symm.toContinuousLinearMap)
      (CompletedProjectiveTensor.map expSchwartzPosEquivReal.toContinuousLinearMap
        SchwartzBruhatCompact.schwartzBruhatCircleEquiv.toContinuousLinearMap)
      (fun u ↦ by
        have h : (CompletedProjectiveTensor.map expSchwartzPosEquivReal.toContinuousLinearMap
            SchwartzBruhatCompact.schwartzBruhatCircleEquiv.toContinuousLinearMap).comp
          (CompletedProjectiveTensor.map expSchwartzPosEquivReal.symm.toContinuousLinearMap
            SchwartzBruhatCompact.schwartzBruhatCircleEquiv.symm.toContinuousLinearMap) =
          ContinuousLinearMap.id ℂ _ := by
          rw [← CompletedProjectiveTensor.map_comp]
          have h1 : expSchwartzPosEquivReal.toContinuousLinearMap.comp
              expSchwartzPosEquivReal.symm.toContinuousLinearMap = ContinuousLinearMap.id ℂ _ :=
            ContinuousLinearMap.ext fun x ↦ expSchwartzPosEquivReal.apply_symm_apply x
          have h2 : SchwartzBruhatCompact.schwartzBruhatCircleEquiv.toContinuousLinearMap.comp
              SchwartzBruhatCompact.schwartzBruhatCircleEquiv.symm.toContinuousLinearMap =
              ContinuousLinearMap.id ℂ _ :=
            ContinuousLinearMap.ext fun x ↦
              SchwartzBruhatCompact.schwartzBruhatCircleEquiv.apply_symm_apply x
          rw [h1, h2, CompletedProjectiveTensor.map_id]
        exact DFunLike.congr_fun h u)
      (fun u ↦ by
        have h : (CompletedProjectiveTensor.map expSchwartzPosEquivReal.symm.toContinuousLinearMap
            SchwartzBruhatCompact.schwartzBruhatCircleEquiv.symm.toContinuousLinearMap).comp
          (CompletedProjectiveTensor.map expSchwartzPosEquivReal.toContinuousLinearMap
            SchwartzBruhatCompact.schwartzBruhatCircleEquiv.toContinuousLinearMap) =
          ContinuousLinearMap.id ℂ _ := by
          rw [← CompletedProjectiveTensor.map_comp]
          have h1 : expSchwartzPosEquivReal.symm.toContinuousLinearMap.comp
              expSchwartzPosEquivReal.toContinuousLinearMap = ContinuousLinearMap.id ℂ _ :=
            ContinuousLinearMap.ext fun x ↦ expSchwartzPosEquivReal.symm_apply_apply x
          have h2 : SchwartzBruhatCompact.schwartzBruhatCircleEquiv.symm.toContinuousLinearMap.comp
              SchwartzBruhatCompact.schwartzBruhatCircleEquiv.toContinuousLinearMap =
              ContinuousLinearMap.id ℂ _ :=
            ContinuousLinearMap.ext fun x ↦
              SchwartzBruhatCompact.schwartzBruhatCircleEquiv.symm_apply_apply x
          rw [h1, h2, CompletedProjectiveTensor.map_id]
        exact DFunLike.congr_fun h u)
  expSchwartzCircleProdEquivTorus1D.trans
    (completedProjectiveTensorEquivExpSchwartzTorus1D.symm.trans eFactors)

/-- $\mathcal{S}_E(\mathbb{R}_{>0}) \widehat{\otimes}_\pi \mathcal{S}(\mathbb{S}^1)$ is a Fréchet
space, hence bornological. -/
theorem bornologicalSpace_completedProjectiveTensor_expSchwartzPos_circle :
    BornologicalSpace ℂ
      (CompletedProjectiveTensor ℂ ExpSchwartzPos (SchwartzBruhatCompact Circle)) := by
  have _ : IsFrechetSpace ℂ (ExpSchwartzTorusReal 1 Unit) :=
    ExpSchwartzTorusReal.isFrechetSpace
  let e : CompletedProjectiveTensor ℂ ExpSchwartzPos (SchwartzBruhatCompact Circle) ≃L[ℂ]
      ExpSchwartzTorusReal 1 Unit :=
    expSchwartzCircleProdEquivCompletedProjectiveTensor.symm.trans
      expSchwartzCircleProdEquivTorus1D
  have _ : FirstCountableTopology
      (CompletedProjectiveTensor ℂ ExpSchwartzPos (SchwartzBruhatCompact Circle)) :=
    e.toHomeomorph.isInducing.firstCountableTopology
  exact FirstCountableTopology.instBornologicalSpace

end CircleProdIso

end PaperLib.PeriodicSchauder
