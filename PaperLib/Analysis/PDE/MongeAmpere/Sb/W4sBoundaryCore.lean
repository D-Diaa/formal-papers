/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.PDE.MongeAmpere.Sb.W4sTangential
import TauCeti.Analysis.Calculus.CoordinateDeriv

/-!
# Boundary-Chart Fourth-Derivative Symmetry and Normal Recovery

Provides fourth-derivative coordinate symmetry identities, normal-derivative `L^s` recovery
from the twice-differentiated flat-chart Monge–Ampère PDE, and flat-chart `W^{4,s}` assembly
utilities used by `W4sBoundary`.
-/

open PaperLib.PDE (mongeAmpereHessian)
open PaperLib.Analysis.PDE.MongeAmpere.Sb (zpq_contDiffOn_and_bound)
@[expose] public section

noncomputable section

open Filter InnerProductSpace Matrix MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff ENNReal Gradient InnerProductSpace NNReal Topology

namespace TauCeti.PDE

open PaperLib.Analysis.PDE.MongeAmpere

section FourthDerivSymmetry

theorem sndFDeriv_snd_partial_swap01 {m : ℕ}
    {W : Set (EuclideanSpace ℝ (Fin (m + 1)))} (hW : IsOpen W)
    {f : EuclideanSpace ℝ (Fin (m + 1)) → ℝ} (hf : ContDiffOn ℝ 4 f W)
    {x : EuclideanSpace ℝ (Fin (m + 1))} (hx : x ∈ W) (p q i j : Fin (m + 1)) :
    fderiv ℝ (fderiv ℝ (fun z ↦ fderiv ℝ (fun w ↦ fderiv ℝ f w
        (EuclideanSpace.single p 1)) z (EuclideanSpace.single q 1))) x
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) =
      fderiv ℝ (fderiv ℝ (fun z ↦ fderiv ℝ (fun w ↦ fderiv ℝ f w
          (EuclideanSpace.single p 1)) z (EuclideanSpace.single q 1))) x
        (EuclideanSpace.single j 1) (EuclideanSpace.single i 1) := by
  let ep : EuclideanSpace ℝ (Fin (m + 1)) := EuclideanSpace.single p 1
  let eq_ : EuclideanSpace ℝ (Fin (m + 1)) := EuclideanSpace.single q 1
  have hf3 : ContDiffOn ℝ 3 (fderiv ℝ f) W := hf.fderiv_of_isOpen (m := 3) hW (by norm_num)
  have hp_cd : ContDiffOn ℝ 3 (fun w ↦ fderiv ℝ f w ep) W :=
    (ContinuousLinearMap.apply ℝ ℝ ep).contDiff.comp_contDiffOn hf3
  have hz_cd : ContDiffOn ℝ 2 (fun z ↦ fderiv ℝ (fun w ↦ fderiv ℝ f w ep) z eq_) W :=
    (ContinuousLinearMap.apply ℝ ℝ eq_).contDiff.comp_contDiffOn
      (hp_cd.fderiv_of_isOpen (m := 2) hW (by norm_num))
  exact (ContDiffAt.isSymmSndFDerivAt (hz_cd.contDiffAt (hW.mem_nhds hx)) (by norm_num)).eq
    (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)

theorem sndFDeriv_snd_partial_swap23 {m : ℕ}
    {W : Set (EuclideanSpace ℝ (Fin (m + 1)))} (hW : IsOpen W)
    {f : EuclideanSpace ℝ (Fin (m + 1)) → ℝ} (hf : ContDiffOn ℝ 4 f W)
    {x : EuclideanSpace ℝ (Fin (m + 1))} (hx : x ∈ W) (p q i j : Fin (m + 1)) :
    fderiv ℝ (fderiv ℝ (fun z ↦ fderiv ℝ (fun w ↦ fderiv ℝ f w
        (EuclideanSpace.single p 1)) z (EuclideanSpace.single q 1))) x
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) =
      fderiv ℝ (fderiv ℝ (fun z ↦ fderiv ℝ (fun w ↦ fderiv ℝ f w
          (EuclideanSpace.single q 1)) z (EuclideanSpace.single p 1))) x
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
  have hev1 : (fun z ↦ fderiv ℝ (fun w ↦ fderiv ℝ f w (EuclideanSpace.single p 1)) z
        (EuclideanSpace.single q 1)) =ᶠ[𝓝 x]
      (fun z ↦ fderiv ℝ (fun w ↦ fderiv ℝ f w (EuclideanSpace.single q 1)) z
        (EuclideanSpace.single p 1)) := by
    filter_upwards [hW.mem_nhds hx] with z hz
    exact Sb.fderiv_partial_comm hW (hf.of_le (by norm_num)) hz p q
  have hev2 : fderiv ℝ (fun z ↦
        fderiv ℝ (fun w ↦ fderiv ℝ f w (EuclideanSpace.single p 1)) z
          (EuclideanSpace.single q 1)) =ᶠ[𝓝 x]
      fderiv ℝ (fun z ↦
        fderiv ℝ (fun w ↦ fderiv ℝ f w (EuclideanSpace.single q 1)) z
          (EuclideanSpace.single p 1)) := hev1.fderiv
  rw [hev2.fderiv_eq]

theorem sndPartial_contDiffOn {m : ℕ}
    {W : Set (EuclideanSpace ℝ (Fin (m + 1)))} (hW : IsOpen W)
    {f : EuclideanSpace ℝ (Fin (m + 1)) → ℝ} (hf : ContDiffOn ℝ 4 f W)
    (p q : Fin (m + 1)) :
    ContDiffOn ℝ 2 (fun z ↦ fderiv ℝ (fun w ↦ fderiv ℝ f w
      (EuclideanSpace.single p 1)) z (EuclideanSpace.single q 1)) W := by
  let ep : EuclideanSpace ℝ (Fin (m + 1)) := EuclideanSpace.single p 1
  let eq_ : EuclideanSpace ℝ (Fin (m + 1)) := EuclideanSpace.single q 1
  exact (ContinuousLinearMap.apply ℝ ℝ eq_).contDiff.comp_contDiffOn
    (((ContinuousLinearMap.apply ℝ ℝ ep).contDiff.comp_contDiffOn
      (hf.fderiv_of_isOpen (m := 3) hW (by norm_num))).fderiv_of_isOpen (m := 2) hW (by norm_num))

private lemma sndFDeriv_apply_eq_fderiv_apply {m : ℕ}
    {W : Set (EuclideanSpace ℝ (Fin (m + 1)))} (hW : IsOpen W)
    {g : EuclideanSpace ℝ (Fin (m + 1)) → ℝ} (hg : ContDiffOn ℝ 2 g W)
    {x : EuclideanSpace ℝ (Fin (m + 1))} (hx : x ∈ W) (i j : Fin (m + 1)) :
    fderiv ℝ (fderiv ℝ g) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) =
      fderiv ℝ (fun z ↦ fderiv ℝ g z (EuclideanSpace.single j 1)) x
        (EuclideanSpace.single i 1) := by
  let ej : EuclideanSpace ℝ (Fin (m + 1)) := EuclideanSpace.single j 1
  have hg1 : ContDiffOn ℝ 1 (fderiv ℝ g) W := hg.fderiv_of_isOpen (m := 1) hW (by norm_num)
  have hd : HasFDerivAt (fderiv ℝ g) (fderiv ℝ (fderiv ℝ g) x) x :=
    ((hg1.contDiffAt (hW.mem_nhds hx)).differentiableAt one_ne_zero).hasFDerivAt
  have hcomp : HasFDerivAt (fun z ↦ fderiv ℝ g z ej)
      ((ContinuousLinearMap.apply ℝ ℝ ej).comp (fderiv ℝ (fderiv ℝ g) x)) x :=
    (ContinuousLinearMap.apply ℝ ℝ ej).hasFDerivAt.comp x hd
  rw [hcomp.fderiv]
  rfl

theorem sndFDeriv_snd_partial_swap12 {m : ℕ}
    {W : Set (EuclideanSpace ℝ (Fin (m + 1)))} (hW : IsOpen W)
    {f : EuclideanSpace ℝ (Fin (m + 1)) → ℝ} (hf : ContDiffOn ℝ 4 f W)
    {x : EuclideanSpace ℝ (Fin (m + 1))} (hx : x ∈ W) (p q i j : Fin (m + 1)) :
    fderiv ℝ (fderiv ℝ (fun z ↦ fderiv ℝ (fun w ↦ fderiv ℝ f w
        (EuclideanSpace.single p 1)) z (EuclideanSpace.single q 1))) x
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) =
      fderiv ℝ (fderiv ℝ (fun z ↦ fderiv ℝ (fun w ↦ fderiv ℝ f w
          (EuclideanSpace.single p 1)) z (EuclideanSpace.single j 1))) x
        (EuclideanSpace.single i 1) (EuclideanSpace.single q 1) := by
  let ep : EuclideanSpace ℝ (Fin (m + 1)) := EuclideanSpace.single p 1
  let vp : EuclideanSpace ℝ (Fin (m + 1)) → ℝ := fun w ↦ fderiv ℝ f w ep
  have hf3 : ContDiffOn ℝ 3 (fderiv ℝ f) W := hf.fderiv_of_isOpen (m := 3) hW (by norm_num)
  have hvp : ContDiffOn ℝ 3 vp W :=
    (ContinuousLinearMap.apply ℝ ℝ ep).contDiff.comp_contDiffOn hf3
  have hvq : ContDiffOn ℝ 2 (fun z ↦ fderiv ℝ vp z (EuclideanSpace.single q 1)) W :=
    sndPartial_contDiffOn hW hf p q
  have hvj : ContDiffOn ℝ 2 (fun z ↦ fderiv ℝ vp z (EuclideanSpace.single j 1)) W :=
    sndPartial_contDiffOn hW hf p j
  rw [sndFDeriv_apply_eq_fderiv_apply hW hvq hx i j,
    sndFDeriv_apply_eq_fderiv_apply hW hvj hx i q]
  have hev : (fun z ↦ fderiv ℝ (fun w ↦ fderiv ℝ vp w (EuclideanSpace.single q 1)) z
        (EuclideanSpace.single j 1)) =ᶠ[𝓝 x]
      (fun z ↦ fderiv ℝ (fun w ↦ fderiv ℝ vp w (EuclideanSpace.single j 1)) z
        (EuclideanSpace.single q 1)) := by
    filter_upwards [hW.mem_nhds hx] with z hz
    exact Sb.fderiv_partial_comm hW (hvp.of_le (by norm_num)) hz q j
  rw [hev.fderiv_eq]

private lemma norm_iteratedFDeriv_four_eval_le_decomp {m : ℕ}
    {W : Set (EuclideanSpace ℝ (Fin (m + 1)))} (hW : IsOpen W)
    {f : EuclideanSpace ℝ (Fin (m + 1)) → ℝ} (hf : ContDiffOn ℝ 4 f W)
    {x : EuclideanSpace ℝ (Fin (m + 1))} (hx : x ∈ W)
    (r : Fin 4 → Fin (m + 1)) :
    ‖iteratedFDeriv ℝ 4 f x (fun i ↦ EuclideanSpace.single (r i) 1)‖ ≤
      (∑ p : Fin (m + 1), ∑ q : Fin (m + 1),
        if p ≠ 0 ∧ q ≠ 0 then
          ‖iteratedFDeriv ℝ 2 (fun z ↦ fderiv ℝ (fun w ↦ fderiv ℝ f w
            (EuclideanSpace.single p 1)) z (EuclideanSpace.single q 1)) x‖
        else 0) +
      (∑ p : Fin (m + 1), if p ≠ 0 then
        |fderiv ℝ (fderiv ℝ (fun z ↦ fderiv ℝ (fun w ↦ fderiv ℝ f w
          (EuclideanSpace.single p 1)) z (EuclideanSpace.single 0 1))) x
          (EuclideanSpace.single 0 1) (EuclideanSpace.single 0 1)| else 0) +
      |fderiv ℝ (fderiv ℝ (fun z ↦ fderiv ℝ (fun w ↦ fderiv ℝ f w
        (EuclideanSpace.single 0 1)) z (EuclideanSpace.single 0 1))) x
        (EuclideanSpace.single 0 1) (EuclideanSpace.single 0 1)| := by
  let T1 : ℝ := ∑ p : Fin (m + 1), ∑ q : Fin (m + 1),
    if p ≠ 0 ∧ q ≠ 0 then
      ‖iteratedFDeriv ℝ 2 (fun z ↦ fderiv ℝ (fun w ↦ fderiv ℝ f w
        (EuclideanSpace.single p 1)) z (EuclideanSpace.single q 1)) x‖
    else 0
  let T2 : ℝ := ∑ p : Fin (m + 1), if p ≠ 0 then
    |fderiv ℝ (fderiv ℝ (fun z ↦ fderiv ℝ (fun w ↦ fderiv ℝ f w
      (EuclideanSpace.single p 1)) z (EuclideanSpace.single 0 1))) x
      (EuclideanSpace.single 0 1) (EuclideanSpace.single 0 1)| else 0
  let T3 : ℝ := |fderiv ℝ (fderiv ℝ (fun z ↦ fderiv ℝ (fun w ↦ fderiv ℝ f w
    (EuclideanSpace.single 0 1)) z (EuclideanSpace.single 0 1))) x
    (EuclideanSpace.single 0 1) (EuclideanSpace.single 0 1)|
  have hT1_nn : 0 ≤ T1 := Finset.sum_nonneg fun p _ ↦ Finset.sum_nonneg fun q _ ↦ by
    split_ifs <;> positivity
  have hT2_nn : 0 ≤ T2 := Finset.sum_nonneg fun p _ ↦ by split_ifs <;> positivity
  have hT3_nn : 0 ≤ T3 := abs_nonneg _
  have htan : ∀ {p q i j : Fin (m + 1)}, p ≠ 0 → q ≠ 0 →
      |fderiv ℝ (fderiv ℝ (fun z ↦ fderiv ℝ (fun w ↦ fderiv ℝ f w
        (EuclideanSpace.single p 1)) z (EuclideanSpace.single q 1))) x
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)| ≤ T1 + T2 + T3 := by
    intro p q i j hp hq
    let vpq : EuclideanSpace ℝ (Fin (m + 1)) → ℝ := fun z ↦
      fderiv ℝ (fun w ↦ fderiv ℝ f w (EuclideanSpace.single p 1)) z
        (EuclideanSpace.single q 1)
    have hle_op : |fderiv ℝ (fderiv ℝ vpq) x (EuclideanSpace.single i 1)
        (EuclideanSpace.single j 1)| ≤ ‖iteratedFDeriv ℝ 2 vpq x‖ := by
      have h2 : fderiv ℝ (fderiv ℝ vpq) x (EuclideanSpace.single i 1)
          (EuclideanSpace.single j 1) =
          iteratedFDeriv ℝ 2 vpq x ![EuclideanSpace.single i 1, EuclideanSpace.single j 1] := by
        simp [iteratedFDeriv_two_apply]
      change |fderiv ℝ (fderiv ℝ vpq) x (EuclideanSpace.single i 1)
        (EuclideanSpace.single j 1)| ≤ ‖iteratedFDeriv ℝ 2 vpq x‖
      rw [h2]
      refine ((iteratedFDeriv ℝ 2 vpq x).le_opNorm _).trans_eq ?_
      simp [Fin.prod_univ_two, PiLp.norm_single]
    have hterm : ‖iteratedFDeriv ℝ 2 vpq x‖ ≤ T1 := by
      have hinner : ‖iteratedFDeriv ℝ 2 vpq x‖ ≤ ∑ q' : Fin (m + 1),
          if p ≠ 0 ∧ q' ≠ 0 then ‖iteratedFDeriv ℝ 2 (fun z ↦
            fderiv ℝ (fun w ↦ fderiv ℝ f w (EuclideanSpace.single p 1)) z
              (EuclideanSpace.single q' 1)) x‖ else 0 := by
        refine (Finset.single_le_sum (f := fun q' ↦ if p ≠ 0 ∧ q' ≠ 0 then
            ‖iteratedFDeriv ℝ 2 (fun z ↦ fderiv ℝ (fun w ↦ fderiv ℝ f w
              (EuclideanSpace.single p 1)) z (EuclideanSpace.single q' 1)) x‖ else 0)
            (fun q' _ ↦ by split_ifs <;> positivity) (Finset.mem_univ q)).trans_eq' ?_
        simp [hp, hq, vpq]
      have hsum_nn : ∀ p' : Fin (m + 1), 0 ≤ ∑ q' : Fin (m + 1),
          if p' ≠ 0 ∧ q' ≠ 0 then ‖iteratedFDeriv ℝ 2 (fun z ↦
            fderiv ℝ (fun w ↦ fderiv ℝ f w (EuclideanSpace.single p' 1)) z
              (EuclideanSpace.single q' 1)) x‖ else 0 := fun p' ↦
        Finset.sum_nonneg fun q' _ ↦ by split_ifs <;> positivity
      exact hinner.trans (Finset.single_le_sum (fun p' _ ↦ hsum_nn p') (Finset.mem_univ p))
    linarith [hle_op, hterm]
  have hmix : ∀ {p : Fin (m + 1)}, p ≠ 0 →
      |fderiv ℝ (fderiv ℝ (fun z ↦ fderiv ℝ (fun w ↦ fderiv ℝ f w
        (EuclideanSpace.single p 1)) z (EuclideanSpace.single 0 1))) x
        (EuclideanSpace.single 0 1) (EuclideanSpace.single 0 1)| ≤ T1 + T2 + T3 := by
    intro p hp
    have hterm : |fderiv ℝ (fderiv ℝ (fun z ↦ fderiv ℝ (fun w ↦ fderiv ℝ f w
          (EuclideanSpace.single p 1)) z (EuclideanSpace.single 0 1))) x
          (EuclideanSpace.single 0 1) (EuclideanSpace.single 0 1)| ≤ T2 := by
      refine (Finset.single_le_sum (f := fun p' ↦ if p' ≠ 0 then
          |fderiv ℝ (fderiv ℝ (fun z ↦ fderiv ℝ (fun w ↦ fderiv ℝ f w
            (EuclideanSpace.single p' 1)) z (EuclideanSpace.single 0 1))) x
            (EuclideanSpace.single 0 1) (EuclideanSpace.single 0 1)| else 0)
          (fun p' _ ↦ by split_ifs <;> positivity) (Finset.mem_univ p)).trans_eq' ?_
      simp [hp]
    linarith
  have heq_vec : (fun i : Fin 4 ↦ EuclideanSpace.single (r i) (1 : ℝ)) =
      ![EuclideanSpace.single (r 0) 1, EuclideanSpace.single (r 1) 1,
        EuclideanSpace.single (r 2) 1, EuclideanSpace.single (r 3) 1] := by
    ext i; fin_cases i <;> rfl
  rw [heq_vec, Real.norm_eq_abs, iteratedFDeriv_four_eval_eq_snd_partial hW hf hx (r 3) (r 2) (r 1)
    (r 0)]
  by_cases hr3 : r 3 = 0 <;> by_cases hr2 : r 2 = 0 <;> by_cases hr1 : r 1 = 0 <;>
    by_cases hr0 : r 0 = 0
  · rw [hr3, hr2, hr1, hr0]
    linarith [le_rfl (a := T3)]
  · rw [hr3, hr2, hr1, sndFDeriv_snd_partial_swap01 hW hf hx 0 0 (r 0) 0,
      sndFDeriv_snd_partial_swap12 hW hf hx 0 0 0 (r 0),
      sndFDeriv_snd_partial_swap23 hW hf hx 0 (r 0) 0 0]
    exact hmix hr0
  · rw [hr3, hr2, hr0, sndFDeriv_snd_partial_swap12 hW hf hx 0 0 0 (r 1),
      sndFDeriv_snd_partial_swap23 hW hf hx 0 (r 1) 0 0]
    exact hmix hr1
  · rw [hr3, hr2, sndFDeriv_snd_partial_swap12 hW hf hx 0 0 (r 0) (r 1),
      sndFDeriv_snd_partial_swap23 hW hf hx 0 (r 1) (r 0) 0,
      sndFDeriv_snd_partial_swap01 hW hf hx (r 1) 0 (r 0) 0,
      sndFDeriv_snd_partial_swap12 hW hf hx (r 1) 0 0 (r 0)]
    exact htan hr1 hr0
  · rw [hr3, hr1, hr0, sndFDeriv_snd_partial_swap23 hW hf hx 0 (r 2) 0 0]
    exact hmix hr2
  · rw [hr3, hr1, sndFDeriv_snd_partial_swap23 hW hf hx 0 (r 2) (r 0) 0,
      sndFDeriv_snd_partial_swap01 hW hf hx (r 2) 0 (r 0) 0,
      sndFDeriv_snd_partial_swap12 hW hf hx (r 2) 0 0 (r 0)]
    exact htan hr2 hr0
  · rw [hr3, hr0, sndFDeriv_snd_partial_swap23 hW hf hx 0 (r 2) 0 (r 1),
      sndFDeriv_snd_partial_swap12 hW hf hx (r 2) 0 0 (r 1)]
    exact htan hr2 hr1
  · rw [hr3, sndFDeriv_snd_partial_swap23 hW hf hx 0 (r 2) (r 0) (r 1),
      sndFDeriv_snd_partial_swap12 hW hf hx (r 2) 0 (r 0) (r 1)]
    exact htan hr2 hr1
  · rw [hr2, hr1, hr0]
    exact hmix hr3
  · rw [hr2, hr1, sndFDeriv_snd_partial_swap01 hW hf hx (r 3) 0 (r 0) 0,
      sndFDeriv_snd_partial_swap12 hW hf hx (r 3) 0 0 (r 0)]
    exact htan hr3 hr0
  · rw [hr2, hr0, sndFDeriv_snd_partial_swap12 hW hf hx (r 3) 0 0 (r 1)]
    exact htan hr3 hr1
  · rw [hr2, sndFDeriv_snd_partial_swap12 hW hf hx (r 3) 0 (r 0) (r 1)]
    exact htan hr3 hr1
  · exact htan hr3 hr2
  · exact htan hr3 hr2
  · exact htan hr3 hr2
  · exact htan hr3 hr2

theorem norm_iteratedFDeriv_four_le_decomp {m : ℕ}
    {W : Set (EuclideanSpace ℝ (Fin (m + 1)))} (hW : IsOpen W)
    {f : EuclideanSpace ℝ (Fin (m + 1)) → ℝ} (hf : ContDiffOn ℝ 4 f W)
    {x : EuclideanSpace ℝ (Fin (m + 1))} (hx : x ∈ W) :
    ‖iteratedFDeriv ℝ 4 f x‖ ≤ ((m + 1 : ℕ) : ℝ) ^ 4 *
      ((∑ p : Fin (m + 1), ∑ q : Fin (m + 1),
        if p ≠ 0 ∧ q ≠ 0 then
          ‖iteratedFDeriv ℝ 2 (fun z ↦ fderiv ℝ (fun w ↦ fderiv ℝ f w
            (EuclideanSpace.single p 1)) z (EuclideanSpace.single q 1)) x‖
        else 0) +
      (∑ p : Fin (m + 1), if p ≠ 0 then
        |fderiv ℝ (fderiv ℝ (fun z ↦ fderiv ℝ (fun w ↦ fderiv ℝ f w
          (EuclideanSpace.single p 1)) z (EuclideanSpace.single 0 1))) x
          (EuclideanSpace.single 0 1) (EuclideanSpace.single 0 1)| else 0) +
      |fderiv ℝ (fderiv ℝ (fun z ↦ fderiv ℝ (fun w ↦ fderiv ℝ f w
        (EuclideanSpace.single 0 1)) z (EuclideanSpace.single 0 1))) x
        (EuclideanSpace.single 0 1) (EuclideanSpace.single 0 1)|) := by
  refine ((iteratedFDeriv ℝ 4 f x).norm_le_sum_single).trans ?_
  calc ∑ r : Fin 4 → Fin (m + 1),
          ‖iteratedFDeriv ℝ 4 f x (fun i ↦ EuclideanSpace.single (r i) 1)‖
      ≤ ∑ _r : Fin 4 → Fin (m + 1),
          ((∑ p : Fin (m + 1), ∑ q : Fin (m + 1),
            if p ≠ 0 ∧ q ≠ 0 then
              ‖iteratedFDeriv ℝ 2 (fun z ↦ fderiv ℝ (fun w ↦ fderiv ℝ f w
                (EuclideanSpace.single p 1)) z (EuclideanSpace.single q 1)) x‖
            else 0) +
          (∑ p : Fin (m + 1), if p ≠ 0 then
            |fderiv ℝ (fderiv ℝ (fun z ↦ fderiv ℝ (fun w ↦ fderiv ℝ f w
              (EuclideanSpace.single p 1)) z (EuclideanSpace.single 0 1))) x
              (EuclideanSpace.single 0 1) (EuclideanSpace.single 0 1)| else 0) +
          |fderiv ℝ (fderiv ℝ (fun z ↦ fderiv ℝ (fun w ↦ fderiv ℝ f w
            (EuclideanSpace.single 0 1)) z (EuclideanSpace.single 0 1))) x
            (EuclideanSpace.single 0 1) (EuclideanSpace.single 0 1)|) :=
        Finset.sum_le_sum fun r _ ↦ norm_iteratedFDeriv_four_eval_le_decomp hW hf hx r
    _ = ((m + 1 : ℕ) : ℝ) ^ 4 * _ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
          Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow]

end FourthDerivSymmetry

section NormalRecovery

private lemma sum_fin_split_zero {m : ℕ} (F : Fin (m + 1) → Fin (m + 1) → ℝ) :
    ∑ i : Fin (m + 1), ∑ j : Fin (m + 1), F i j =
      F 0 0 + ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
        (if i = 0 ∧ j = 0 then 0 else F i j) := by
  have h1 : ∀ i : Fin (m + 1),
      (∑ j : Fin (m + 1), (if i = 0 ∧ j = 0 then 0 else F i j)) +
        (if i = 0 then F 0 0 else 0) =
      ∑ j : Fin (m + 1), F i j := fun i ↦ by
    by_cases hi : i = 0
    · subst hi
      rw [← Finset.add_sum_erase Finset.univ (fun j ↦ F 0 j) (Finset.mem_univ 0),
        ← Finset.add_sum_erase Finset.univ (fun j ↦ if (0 : Fin (m + 1)) = 0 ∧ j = 0 then 0
          else F 0 j) (Finset.mem_univ 0)]
      simp only [true_and, ↓reduceIte, zero_add]
      have hcongr : ∑ j ∈ Finset.univ.erase (0 : Fin (m + 1)),
            (if j = 0 then 0 else F 0 j) =
          ∑ j ∈ Finset.univ.erase (0 : Fin (m + 1)), F 0 j :=
        Finset.sum_congr rfl fun j hj ↦ by simp only [Finset.ne_of_mem_erase hj, ↓reduceIte]
      rw [hcongr, add_comm]
    · simp [hi]
  have h2 : (∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
        (if i = 0 ∧ j = 0 then 0 else F i j)) + F 0 0 =
      ∑ i : Fin (m + 1), ∑ j : Fin (m + 1), F i j := by
    calc (∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
            (if i = 0 ∧ j = 0 then 0 else F i j)) + F 0 0
        = (∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
            (if i = 0 ∧ j = 0 then 0 else F i j)) +
            ∑ i : Fin (m + 1), (if i = 0 then F 0 0 else 0) := by simp
      _ = ∑ i : Fin (m + 1), ((∑ j : Fin (m + 1),
            (if i = 0 ∧ j = 0 then 0 else F i j)) +
            (if i = 0 then F 0 0 else 0)) := (Finset.sum_add_distrib).symm
      _ = ∑ i : Fin (m + 1), ∑ j : Fin (m + 1), F i j :=
          Finset.sum_congr rfl fun i _ ↦ h1 i
  linarith

theorem continuousOn_tangentialTwiceFullRhs {m : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))} (hΩ_open : IsOpen Ω)
    {x₀ : EuclideanSpace ℝ (Fin (m + 1))} (c : GraphBoundaryChart m 5 Ω x₀)
    {S : Set (EuclideanSpace ℝ (Fin (m + 1)))} (hS : S ⊆ halfBall 0 0 c.R)
    (hPhi_c : ContinuousOn c.Φ S) (hDPhi_c : ContinuousOn (fderiv ℝ c.Φ) S)
    {u φ g : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    (hu : ContDiffOn ℝ 4 u Ω) (hφ : ContDiffOn ℝ 4 φ Ω) (hg : ContDiffOn ℝ 2 g Ω)
    (hg_pos : ∀ x ∈ Ω, 0 < g x)
    {lam_H Lam_H : ℝ} (hlam : 0 < lam_H) (hLam : lam_H ≤ Lam_H)
    (hH_ell : UniformlyEllipticOn Ω (mongeAmpereHessian u) lam_H Lam_H)
    (p q : Fin (m + 1)) :
    ContinuousOn (fun y ↦ tangentialTwiceFullRhs c.Φ u φ g y p q) S := by
  have hS_maps : MapsTo c.Φ S Ω := fun y hy ↦
    (c.mem_Ω_iff y (hS hy).1).2 (hS hy).2
  have hlow := (continuousOn_tangentialTwiceRhsLow hΩ_open c hu hφ hg hg_pos hlam hLam hH_ell
    p q).mono hS
  have hginv : ContinuousOn (fun y ↦ (g (c.Φ y))⁻¹) S :=
    (hg.continuousOn.comp hPhi_c hS_maps).inv₀ fun y hy ↦ (hg_pos _ (hS_maps hy)).ne'
  have hD2g : ContinuousOn (fun y ↦ fderiv ℝ (fderiv ℝ g) (c.Φ y)) S :=
    ((hg.fderiv_of_isOpen (m := 1) hΩ_open (by norm_num)).continuousOn_fderiv_of_isOpen
      hΩ_open le_rfl).comp hPhi_c hS_maps
  exact (hginv.mul ((hD2g.clm_apply (hDPhi_c.clm_apply continuousOn_const)).clm_apply
    (hDPhi_c.clm_apply continuousOn_const))).add hlow

theorem eLpNorm_normal_diag_le_of_pde_eq {m : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))} (hΩ_open : IsOpen Ω)
    {x₀ : EuclideanSpace ℝ (Fin (m + 1))} (c : GraphBoundaryChart m 5 Ω x₀)
    {s : ℝ≥0∞} [Fact (1 ≤ s)] {ρ : ℝ} (hρ_pos : 0 < ρ) (hρ_lt : ρ < c.R)
    {u : EuclideanSpace ℝ (Fin (m + 1)) → ℝ} (hu : ContDiffOn ℝ 2 u Ω)
    {lam_H Lam_H : ℝ} (hlam : 0 < lam_H) (hLam : lam_H ≤ Lam_H)
    (hH_ell : UniformlyEllipticOn Ω (mongeAmpereHessian u) lam_H Lam_H)
    {f rhs : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    (hf : ContDiffOn ℝ 4 f (halfBallOpen m ρ : Set (EuclideanSpace ℝ (Fin (m + 1)))))
    {C_rhs C_off : ℝ} (hCrhs : 0 ≤ C_rhs) (hCoff : 0 ≤ C_off)
    (hrhs_meas : AEStronglyMeasurable rhs
      (volume.restrict (halfBallOpen m ρ : Set (EuclideanSpace ℝ (Fin (m + 1))))))
    (hrhs_le : eLpNorm rhs s
      (volume.restrict (halfBallOpen m ρ : Set (EuclideanSpace ℝ (Fin (m + 1))))) ≤
      ENNReal.ofReal C_rhs)
    (p q : Fin (m + 1))
    (hpde : ∀ y ∈ (halfBallOpen m ρ : Set (EuclideanSpace ℝ (Fin (m + 1)))),
      ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
        (chartHessian (mongeAmpereHessian u) c.Φ y)⁻¹ i j *
          fderiv ℝ (fderiv ℝ (fun z ↦ fderiv ℝ (fun w ↦ fderiv ℝ f w
            (EuclideanSpace.single p 1)) z (EuclideanSpace.single q 1))) y
            (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) = rhs y)
    (h_off : ∀ i j : Fin (m + 1), ¬(i = 0 ∧ j = 0) →
      eLpNorm (fun y ↦ fderiv ℝ (fderiv ℝ (fun z ↦ fderiv ℝ (fun w ↦ fderiv ℝ f w
        (EuclideanSpace.single p 1)) z (EuclideanSpace.single q 1))) y
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) s
        (volume.restrict (halfBallOpen m ρ : Set (EuclideanSpace ℝ (Fin (m + 1))))) ≤
        ENNReal.ofReal C_off) :
    eLpNorm (fun y ↦ fderiv ℝ (fderiv ℝ (fun z ↦ fderiv ℝ (fun w ↦ fderiv ℝ f w
      (EuclideanSpace.single p 1)) z (EuclideanSpace.single q 1))) y
      (EuclideanSpace.single 0 1) (EuclideanSpace.single 0 1)) s
      (volume.restrict (halfBallOpen m ρ : Set (EuclideanSpace ℝ (Fin (m + 1))))) ≤
      ENNReal.ofReal ((Lam_H * c.L ^ 2) *
        (C_rhs + ((m + 1 : ℕ) : ℝ) ^ 2 * (c.L' ^ 2 / lam_H) * C_off)) := by
  have _ := hρ_pos
  let H : Set (EuclideanSpace ℝ (Fin (m + 1))) :=
    (halfBallOpen m ρ : Set (EuclideanSpace ℝ (Fin (m + 1))))
  have hH_open : IsOpen H := (halfBallOpen m ρ).isOpen
  have hH_meas : MeasurableSet H := hH_open.measurableSet
  let zpq : EuclideanSpace ℝ (Fin (m + 1)) → ℝ := fun z ↦
    fderiv ℝ (fun w ↦ fderiv ℝ f w (EuclideanSpace.single p 1)) z (EuclideanSpace.single q 1)
  have hzpq_cd : ContDiffOn ℝ 2 zpq H := sndPartial_contDiffOn hH_open hf p q
  have hD2_cont : ContinuousOn (fderiv ℝ (fderiv ℝ zpq)) H :=
    (hzpq_cd.fderiv_of_isOpen (m := 1) hH_open (by norm_num)).continuousOn_fderiv_of_isOpen
      hH_open le_rfl
  have hcomp_cont : ∀ i j : Fin (m + 1), ContinuousOn
      (fun y ↦ fderiv ℝ (fderiv ℝ zpq) y (EuclideanSpace.single i 1)
        (EuclideanSpace.single j 1)) H := fun i j ↦
    ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j (1 : ℝ))).comp
      (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] ℝ)
        (EuclideanSpace.single i (1 : ℝ)))).continuous.comp_continuousOn hD2_cont
  have hdiag_meas : AEStronglyMeasurable
      (fun y ↦ fderiv ℝ (fderiv ℝ zpq) y
        (EuclideanSpace.single 0 1) (EuclideanSpace.single 0 1))
      (volume.restrict H) := (hcomp_cont 0 0).aestronglyMeasurable hH_meas
  let K0 : ℝ := Lam_H * c.L ^ 2
  let Λ0 : ℝ := c.L' ^ 2 / lam_H
  have hL_pos : 0 < c.L := lt_of_lt_of_le zero_lt_one c.one_le_L_and_L'.1
  have hLam_pos : 0 < Lam_H := lt_of_lt_of_le hlam hLam
  have hK0_pos : 0 < K0 := mul_pos hLam_pos (sq_pos_of_pos hL_pos)
  have hΛ0_nn : 0 ≤ Λ0 := div_nonneg (sq_nonneg _) hlam.le
  let G : Fin (m + 1) → Fin (m + 1) → EuclideanSpace ℝ (Fin (m + 1)) → ℝ := fun i j y ↦
    if i = 0 ∧ j = 0 then 0
    else Λ0 * |fderiv ℝ (fderiv ℝ zpq) y
      (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)|
  let B : EuclideanSpace ℝ (Fin (m + 1)) → ℝ := fun y ↦
    K0 * (|rhs y| + ∑ i : Fin (m + 1), ∑ j : Fin (m + 1), G i j y)
  have hpt : ∀ᵐ y ∂volume.restrict H,
      ‖fderiv ℝ (fderiv ℝ zpq) y
        (EuclideanSpace.single 0 1) (EuclideanSpace.single 0 1)‖ ≤
        ‖B y‖ := by
    refine (ae_restrict_mem hH_meas).mono fun y hy ↦ ?_
    have hy_R : y ∈ halfBall (0 : EuclideanSpace ℝ (Fin (m + 1))) 0 c.R :=
      mem_halfBall.2 ⟨ball_subset_ball hρ_lt.le (mem_halfBallOpen.1 hy).1,
        (mem_halfBallOpen.1 hy).2⟩
    obtain ⟨hinv_ub, hinv_00, -⟩ := chartHessian_inv_bounds hΩ_open c hu hlam hLam hH_ell hy_R
    have h00_pos : 0 < (chartHessian (mongeAmpereHessian u) c.Φ y)⁻¹ 0 0 :=
      lt_of_lt_of_le (inv_pos.2 hK0_pos) hinv_00
    have hsum_eq := sum_fin_split_zero fun i j ↦
      (chartHessian (mongeAmpereHessian u) c.Φ y)⁻¹ i j *
        fderiv ℝ (fderiv ℝ zpq) y (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)
    have h_iso : (chartHessian (mongeAmpereHessian u) c.Φ y)⁻¹ 0 0 *
        fderiv ℝ (fderiv ℝ zpq) y (EuclideanSpace.single 0 1) (EuclideanSpace.single 0 1) =
        rhs y - ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
          (if i = 0 ∧ j = 0 then 0 else
            (chartHessian (mongeAmpereHessian u) c.Φ y)⁻¹ i j *
              fderiv ℝ (fderiv ℝ zpq) y (EuclideanSpace.single i 1)
                (EuclideanSpace.single j 1)) := by
      have hp := hpde y hy
      dsimp only [zpq] at hsum_eq ⊢
      linarith
    have habs_lhs : (chartHessian (mongeAmpereHessian u) c.Φ y)⁻¹ 0 0 *
        |fderiv ℝ (fderiv ℝ zpq) y (EuclideanSpace.single 0 1) (EuclideanSpace.single 0 1)| ≤
        |rhs y| + ∑ i : Fin (m + 1), ∑ j : Fin (m + 1), G i j y := by
      rw [← abs_of_pos h00_pos, ← abs_mul, h_iso]
      refine (abs_sub _ _).trans (add_le_add le_rfl ?_)
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_))
      dsimp only [G]
      split_ifs with hij
      · simp
      · rw [abs_mul]
        exact mul_le_mul (hinv_ub i j) le_rfl (abs_nonneg _) hΛ0_nn
    have hdiv_le : |fderiv ℝ (fderiv ℝ zpq) y (EuclideanSpace.single 0 1)
          (EuclideanSpace.single 0 1)| ≤
        K0 * (|rhs y| + ∑ i : Fin (m + 1), ∑ j : Fin (m + 1), G i j y) := by
      have hmul := mul_le_mul_of_nonneg_left habs_lhs hK0_pos.le
      have h1 : 1 * |fderiv ℝ (fderiv ℝ zpq) y (EuclideanSpace.single 0 1)
            (EuclideanSpace.single 0 1)| ≤
          K0 * ((chartHessian (mongeAmpereHessian u) c.Φ y)⁻¹ 0 0 *
            |fderiv ℝ (fderiv ℝ zpq) y (EuclideanSpace.single 0 1)
              (EuclideanSpace.single 0 1)|) := by
        rw [← mul_assoc]
        refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
        calc (1 : ℝ) = K0 * K0⁻¹ := (mul_inv_cancel₀ hK0_pos.ne').symm
          _ ≤ K0 * (chartHessian (mongeAmpereHessian u) c.Φ y)⁻¹ 0 0 :=
              mul_le_mul_of_nonneg_left hinv_00 hK0_pos.le
      linarith
    have hB_nn : 0 ≤ B y := by
      refine mul_nonneg hK0_pos.le (add_nonneg (abs_nonneg _)
        (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ ?_))
      dsimp only [G]; split_ifs <;> positivity
    rw [Real.norm_eq_abs, Real.norm_of_nonneg hB_nn]
    exact hdiv_le
  have hG_le : ∀ i j : Fin (m + 1),
      eLpNorm (G i j) s (volume.restrict H) ≤ ENNReal.ofReal (Λ0 * C_off) := by
    intro i j
    by_cases hij : i = 0 ∧ j = 0
    · have h0 : G i j = 0 := by ext y; simp [G, hij]
      rw [h0, eLpNorm_zero]
      exact zero_le
    · have hsm : G i j = Λ0 • fun y ↦ |fderiv ℝ (fderiv ℝ zpq) y
          (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)| := by
        ext y; simp [G, hij, smul_eq_mul]
      rw [hsm, eLpNorm_const_smul, Real.eNorm_of_nonneg hΛ0_nn]
      have habs_eq : eLpNorm (fun y ↦ |fderiv ℝ (fderiv ℝ zpq) y
            (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)|) s (volume.restrict H) =
          eLpNorm (fun y ↦ fderiv ℝ (fderiv ℝ zpq) y
            (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) s (volume.restrict H) := by
        simpa only [Real.norm_eq_abs] using eLpNorm_norm
          (fun y ↦ fderiv ℝ (fderiv ℝ zpq) y (EuclideanSpace.single i 1)
            (EuclideanSpace.single j 1))
          ((hcomp_cont i j).aestronglyMeasurable hH_meas)
      rw [habs_eq, ENNReal.ofReal_mul hΛ0_nn]
      exact mul_le_mul_of_nonneg_left (h_off i j hij) zero_le
  have hsum_le :
      eLpNorm (fun y ↦ ∑ i : Fin (m + 1), ∑ j : Fin (m + 1), G i j y)
        s (volume.restrict H) ≤
        ENNReal.ofReal (((m + 1 : ℕ) : ℝ) ^ 2 * Λ0 * C_off) := by
    have hfun1 : (fun y ↦ ∑ i : Fin (m + 1), ∑ j : Fin (m + 1), G i j y) =
        ∑ i : Fin (m + 1), fun y ↦ ∑ j : Fin (m + 1), G i j y := by ext y; simp
    rw [hfun1]
    refine (eLpNorm_sum_le Fact.out).trans ?_
    calc ∑ i : Fin (m + 1), eLpNorm (fun y ↦ ∑ j : Fin (m + 1), G i j y) s (volume.restrict H)
        ≤ ∑ i : Fin (m + 1), ∑ j : Fin (m + 1), eLpNorm (G i j) s (volume.restrict H) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          have hfun2 : (fun y ↦ ∑ j : Fin (m + 1), G i j y) = ∑ j : Fin (m + 1), G i j := by
            ext y; simp
          rw [hfun2]
          exact eLpNorm_sum_le Fact.out
      _ ≤ ∑ _i : Fin (m + 1), ∑ _j : Fin (m + 1), ENNReal.ofReal (Λ0 * C_off) :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hG_le i j
      _ = ENNReal.ofReal (((m + 1 : ℕ) : ℝ) ^ 2 * Λ0 * C_off) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          rw [← ENNReal.ofReal_natCast,
            ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
            ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
          congr 1; ring
  have hB_sm :
      B = K0 • fun y ↦ |rhs y| + ∑ i : Fin (m + 1), ∑ j : Fin (m + 1), G i j y := by
    ext y; simp [B, smul_eq_mul]
  have hrhs_abs : eLpNorm (fun y ↦ |rhs y|) s (volume.restrict H) ≤ ENNReal.ofReal C_rhs := by
    have hnorm_eq : eLpNorm (fun y ↦ |rhs y|) s (volume.restrict H) =
        eLpNorm rhs s (volume.restrict H) := by
      simpa only [Real.norm_eq_abs] using eLpNorm_norm rhs hrhs_meas
    exact hnorm_eq.trans_le hrhs_le
  calc eLpNorm (fun y ↦ fderiv ℝ (fderiv ℝ zpq) y (EuclideanSpace.single 0 1)
          (EuclideanSpace.single 0 1)) s (volume.restrict H)
      ≤ eLpNorm B s (volume.restrict H) := eLpNorm_mono_ae hdiag_meas hpt
    _ = ENNReal.ofReal K0 *
          eLpNorm (fun y ↦ |rhs y| + ∑ i : Fin (m + 1), ∑ j : Fin (m + 1), G i j y) s
            (volume.restrict H) := by
        rw [hB_sm, eLpNorm_const_smul, Real.eNorm_of_nonneg hK0_pos.le]
    _ ≤ ENNReal.ofReal K0 * (eLpNorm (fun y ↦ |rhs y|) s (volume.restrict H) +
          eLpNorm (fun y ↦ ∑ i : Fin (m + 1), ∑ j : Fin (m + 1), G i j y) s
            (volume.restrict H)) :=
        mul_le_mul_of_nonneg_left (eLpNorm_add_le Fact.out) zero_le
    _ ≤ ENNReal.ofReal K0 *
          (ENNReal.ofReal C_rhs + ENNReal.ofReal (((m + 1 : ℕ) : ℝ) ^ 2 * Λ0 * C_off)) :=
        mul_le_mul_of_nonneg_left (add_le_add hrhs_abs hsum_le) zero_le
    _ = ENNReal.ofReal (K0 * (C_rhs + ((m + 1 : ℕ) : ℝ) ^ 2 * Λ0 * C_off)) := by
        rw [← ENNReal.ofReal_add hCrhs (by positivity), ← ENNReal.ofReal_mul hK0_pos.le]

end NormalRecovery

section FlatChartUtils

theorem eLpNorm_full_flat_le_of_parts {m : ℕ}
    {s : ℝ≥0∞} [Fact (1 ≤ s)] {ρ : ℝ} (hρ_pos : 0 < ρ)
    {f : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    (hf : ContDiffOn ℝ 4 f (halfBallOpen m ρ : Set (EuclideanSpace ℝ (Fin (m + 1)))))
    {C_tan C_mix C_norm : ℝ} (hCtan : 0 ≤ C_tan) (hCmix : 0 ≤ C_mix) (hCnorm : 0 ≤ C_norm)
    (htan : ∀ p q : Fin (m + 1), p ≠ 0 → q ≠ 0 →
      eLpNorm (iteratedFDeriv ℝ 2 (fun z ↦ fderiv ℝ (fun w ↦ fderiv ℝ f w
        (EuclideanSpace.single p 1)) z (EuclideanSpace.single q 1))) s
        (volume.restrict (halfBallOpen m ρ : Set (EuclideanSpace ℝ (Fin (m + 1))))) ≤
        ENNReal.ofReal C_tan)
    (hmix : ∀ p : Fin (m + 1), p ≠ 0 →
      eLpNorm (fun y ↦ fderiv ℝ (fderiv ℝ (fun z ↦ fderiv ℝ (fun w ↦ fderiv ℝ f w
        (EuclideanSpace.single p 1)) z (EuclideanSpace.single 0 1))) y
        (EuclideanSpace.single 0 1) (EuclideanSpace.single 0 1)) s
        (volume.restrict (halfBallOpen m ρ : Set (EuclideanSpace ℝ (Fin (m + 1))))) ≤
        ENNReal.ofReal C_mix)
    (hnorm :
      eLpNorm (fun y ↦ fderiv ℝ (fderiv ℝ (fun z ↦ fderiv ℝ (fun w ↦ fderiv ℝ f w
        (EuclideanSpace.single 0 1)) z (EuclideanSpace.single 0 1))) y
        (EuclideanSpace.single 0 1) (EuclideanSpace.single 0 1)) s
        (volume.restrict (halfBallOpen m ρ : Set (EuclideanSpace ℝ (Fin (m + 1))))) ≤
        ENNReal.ofReal C_norm) :
    eLpNorm (iteratedFDeriv ℝ 4 f) s
      (volume.restrict (halfBallOpen m ρ : Set (EuclideanSpace ℝ (Fin (m + 1))))) ≤
      ENNReal.ofReal (((m + 1 : ℕ) : ℝ) ^ 4 *
        (((m + 1 : ℕ) : ℝ) ^ 2 * C_tan + ((m + 1 : ℕ) : ℝ) * C_mix + C_norm)) := by
  have _ := hρ_pos
  let H : Set (EuclideanSpace ℝ (Fin (m + 1))) :=
    (halfBallOpen m ρ : Set (EuclideanSpace ℝ (Fin (m + 1))))
  have hH_open : IsOpen H := (halfBallOpen m ρ).isOpen
  have hH_meas : MeasurableSet H := hH_open.measurableSet
  have hf_meas : AEStronglyMeasurable (iteratedFDeriv ℝ 4 f) (volume.restrict H) :=
    (ContinuousOn.continuousOn_iteratedFDeriv hf hH_open (by simp)).aestronglyMeasurable hH_meas
  let G1 : Fin (m + 1) → Fin (m + 1) → EuclideanSpace ℝ (Fin (m + 1)) → ℝ := fun p q x ↦
    if p ≠ 0 ∧ q ≠ 0 then
      ‖iteratedFDeriv ℝ 2 (fun z ↦ fderiv ℝ (fun w ↦ fderiv ℝ f w
        (EuclideanSpace.single p 1)) z (EuclideanSpace.single q 1)) x‖
    else 0
  let G2 : Fin (m + 1) → EuclideanSpace ℝ (Fin (m + 1)) → ℝ := fun p x ↦
    if p ≠ 0 then
      |fderiv ℝ (fderiv ℝ (fun z ↦ fderiv ℝ (fun w ↦ fderiv ℝ f w
        (EuclideanSpace.single p 1)) z (EuclideanSpace.single 0 1))) x
        (EuclideanSpace.single 0 1) (EuclideanSpace.single 0 1)|
    else 0
  let G3 : EuclideanSpace ℝ (Fin (m + 1)) → ℝ := fun x ↦
    |fderiv ℝ (fderiv ℝ (fun z ↦ fderiv ℝ (fun w ↦ fderiv ℝ f w
      (EuclideanSpace.single 0 1)) z (EuclideanSpace.single 0 1))) x
      (EuclideanSpace.single 0 1) (EuclideanSpace.single 0 1)|
  let B : EuclideanSpace ℝ (Fin (m + 1)) → ℝ := fun x ↦
    ((m + 1 : ℕ) : ℝ) ^ 4 *
      ((∑ p : Fin (m + 1), ∑ q : Fin (m + 1), G1 p q x) +
        (∑ p : Fin (m + 1), G2 p x) + G3 x)
  have hpt : ∀ᵐ x ∂volume.restrict H, ‖iteratedFDeriv ℝ 4 f x‖ ≤ ‖B x‖ := by
    refine (ae_restrict_mem hH_meas).mono fun x hx ↦ ?_
    have hB_nn : 0 ≤ B x := by
      refine mul_nonneg (by positivity) (add_nonneg (add_nonneg
        (Finset.sum_nonneg fun p _ ↦ Finset.sum_nonneg fun q _ ↦ ?_)
        (Finset.sum_nonneg fun p _ ↦ ?_)) (abs_nonneg _))
      · dsimp only [G1]; split_ifs <;> positivity
      · dsimp only [G2]; split_ifs <;> positivity
    rw [Real.norm_of_nonneg hB_nn]
    exact norm_iteratedFDeriv_four_le_decomp hH_open hf hx
  have hG1_le : ∀ p q : Fin (m + 1),
      eLpNorm (G1 p q) s (volume.restrict H) ≤ ENNReal.ofReal C_tan := fun p q ↦ by
    by_cases hpq : p ≠ 0 ∧ q ≠ 0
    · have hcont : ContinuousOn (iteratedFDeriv ℝ 2 (fun z ↦
          fderiv ℝ (fun w ↦ fderiv ℝ f w (EuclideanSpace.single p 1)) z
            (EuclideanSpace.single q 1))) H :=
        ContinuousOn.continuousOn_iteratedFDeriv (sndPartial_contDiffOn hH_open hf p q)
          hH_open (by simp)
      have heq : G1 p q = fun x ↦ ‖iteratedFDeriv ℝ 2 (fun z ↦
          fderiv ℝ (fun w ↦ fderiv ℝ f w (EuclideanSpace.single p 1)) z
            (EuclideanSpace.single q 1)) x‖ := by
        ext x; simp [G1, hpq]
      rw [heq, eLpNorm_norm _ (hcont.aestronglyMeasurable hH_meas)]
      exact htan p q hpq.1 hpq.2
    · have h0 : G1 p q = 0 := by ext x; simp [G1, hpq]
      rw [h0, eLpNorm_zero]; exact zero_le
  have hG2_le : ∀ p : Fin (m + 1),
      eLpNorm (G2 p) s (volume.restrict H) ≤ ENNReal.ofReal C_mix := fun p ↦ by
    by_cases hp : p ≠ 0
    · have hcont : ContinuousOn (fun x ↦ fderiv ℝ (fderiv ℝ (fun z ↦
          fderiv ℝ (fun w ↦ fderiv ℝ f w (EuclideanSpace.single p 1)) z
            (EuclideanSpace.single 0 1))) x
          (EuclideanSpace.single 0 1) (EuclideanSpace.single 0 1)) H :=
        ((ContinuousLinearMap.apply ℝ ℝ
            (EuclideanSpace.single (0 : Fin (m + 1)) (1 : ℝ))).comp
          (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] ℝ)
            (EuclideanSpace.single (0 : Fin (m + 1)) (1 : ℝ)))).continuous.comp_continuousOn
          (((sndPartial_contDiffOn hH_open hf p 0).fderiv_of_isOpen (m := 1) hH_open
            (by norm_num)).continuousOn_fderiv_of_isOpen hH_open le_rfl)
      have heq : G2 p = fun x ↦ ‖fderiv ℝ (fderiv ℝ (fun z ↦
          fderiv ℝ (fun w ↦ fderiv ℝ f w (EuclideanSpace.single p 1)) z
            (EuclideanSpace.single 0 1))) x
          (EuclideanSpace.single 0 1) (EuclideanSpace.single 0 1)‖ := by
        ext x; simp [G2, hp, Real.norm_eq_abs]
      rw [heq, eLpNorm_norm _ (hcont.aestronglyMeasurable hH_meas)]
      exact hmix p hp
    · have h0 : G2 p = 0 := by ext x; simp [G2, hp]
      rw [h0, eLpNorm_zero]; exact zero_le
  have hG3_le : eLpNorm G3 s (volume.restrict H) ≤ ENNReal.ofReal C_norm := by
    have hcont : ContinuousOn (fun x ↦ fderiv ℝ (fderiv ℝ (fun z ↦
        fderiv ℝ (fun w ↦ fderiv ℝ f w (EuclideanSpace.single 0 1)) z
          (EuclideanSpace.single 0 1))) x
        (EuclideanSpace.single 0 1) (EuclideanSpace.single 0 1)) H :=
      ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single (0 : Fin (m + 1)) (1 : ℝ))).comp
        (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] ℝ)
          (EuclideanSpace.single (0 : Fin (m + 1)) (1 : ℝ)))).continuous.comp_continuousOn
        (((sndPartial_contDiffOn hH_open hf 0 0).fderiv_of_isOpen (m := 1) hH_open
          (by norm_num)).continuousOn_fderiv_of_isOpen hH_open le_rfl)
    have heq : G3 = fun x ↦ ‖fderiv ℝ (fderiv ℝ (fun z ↦
        fderiv ℝ (fun w ↦ fderiv ℝ f w (EuclideanSpace.single 0 1)) z
          (EuclideanSpace.single 0 1))) x
        (EuclideanSpace.single 0 1) (EuclideanSpace.single 0 1)‖ := by
      ext x; simp [G3, Real.norm_eq_abs]
    rw [heq, eLpNorm_norm _ (hcont.aestronglyMeasurable hH_meas)]
    exact hnorm
  have hsum1 : eLpNorm (fun x ↦ ∑ p : Fin (m + 1), ∑ q : Fin (m + 1), G1 p q x) s
      (volume.restrict H) ≤ ENNReal.ofReal (((m + 1 : ℕ) : ℝ) ^ 2 * C_tan) := by
    have hf1 : (fun x ↦ ∑ p : Fin (m + 1), ∑ q : Fin (m + 1), G1 p q x) =
        ∑ p : Fin (m + 1), fun x ↦ ∑ q : Fin (m + 1), G1 p q x := by ext x; simp
    rw [hf1]
    refine (eLpNorm_sum_le Fact.out).trans ?_
    calc ∑ p : Fin (m + 1),
            eLpNorm (fun x ↦ ∑ q : Fin (m + 1), G1 p q x) s (volume.restrict H)
        ≤ ∑ p : Fin (m + 1), ∑ q : Fin (m + 1), eLpNorm (G1 p q) s (volume.restrict H) := by
          refine Finset.sum_le_sum fun p _ ↦ ?_
          have hf2 : (fun x ↦ ∑ q : Fin (m + 1), G1 p q x) = ∑ q : Fin (m + 1), G1 p q := by
            ext x; simp
          rw [hf2]; exact eLpNorm_sum_le Fact.out
      _ ≤ ∑ _p : Fin (m + 1), ∑ _q : Fin (m + 1), ENNReal.ofReal C_tan :=
          Finset.sum_le_sum fun p _ ↦ Finset.sum_le_sum fun q _ ↦ hG1_le p q
      _ = ENNReal.ofReal (((m + 1 : ℕ) : ℝ) ^ 2 * C_tan) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          rw [← ENNReal.ofReal_natCast,
            ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
            ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
          congr 1; ring
  have hsum2 : eLpNorm (fun x ↦ ∑ p : Fin (m + 1), G2 p x) s (volume.restrict H) ≤
      ENNReal.ofReal (((m + 1 : ℕ) : ℝ) * C_mix) := by
    have hf2 : (fun x ↦ ∑ p : Fin (m + 1), G2 p x) = ∑ p : Fin (m + 1), G2 p := by ext x; simp
    rw [hf2]
    refine (eLpNorm_sum_le Fact.out).trans ?_
    calc ∑ p : Fin (m + 1), eLpNorm (G2 p) s (volume.restrict H)
        ≤ ∑ _p : Fin (m + 1), ENNReal.ofReal C_mix :=
          Finset.sum_le_sum fun p _ ↦ hG2_le p
      _ = ENNReal.ofReal (((m + 1 : ℕ) : ℝ) * C_mix) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  have hB_sm : B = (((m + 1 : ℕ) : ℝ) ^ 4) • fun x ↦
      (∑ p : Fin (m + 1), ∑ q : Fin (m + 1), G1 p q x) +
        (∑ p : Fin (m + 1), G2 p x) + G3 x := by
    ext x; simp [B, smul_eq_mul]
  calc eLpNorm (iteratedFDeriv ℝ 4 f) s (volume.restrict H)
      ≤ eLpNorm B s (volume.restrict H) := eLpNorm_mono_ae hf_meas hpt
    _ = ENNReal.ofReal (((m + 1 : ℕ) : ℝ) ^ 4) *
          eLpNorm (fun x ↦ (∑ p : Fin (m + 1), ∑ q : Fin (m + 1), G1 p q x) +
            (∑ p : Fin (m + 1), G2 p x) + G3 x) s (volume.restrict H) := by
        rw [hB_sm, eLpNorm_const_smul, Real.eNorm_of_nonneg (by positivity)]
    _ ≤ ENNReal.ofReal (((m + 1 : ℕ) : ℝ) ^ 4) *
          ((eLpNorm (fun x ↦ ∑ p : Fin (m + 1), ∑ q : Fin (m + 1), G1 p q x) s
              (volume.restrict H) +
            eLpNorm (fun x ↦ ∑ p : Fin (m + 1), G2 p x) s (volume.restrict H)) +
            eLpNorm G3 s (volume.restrict H)) :=
        mul_le_mul_of_nonneg_left
          ((eLpNorm_add_le Fact.out).trans (add_le_add (eLpNorm_add_le Fact.out) le_rfl)) zero_le
    _ ≤ ENNReal.ofReal (((m + 1 : ℕ) : ℝ) ^ 4) *
          ((ENNReal.ofReal (((m + 1 : ℕ) : ℝ) ^ 2 * C_tan) +
            ENNReal.ofReal (((m + 1 : ℕ) : ℝ) * C_mix)) + ENNReal.ofReal C_norm) :=
        mul_le_mul_of_nonneg_left (add_le_add (add_le_add hsum1 hsum2) hG3_le) zero_le
    _ = ENNReal.ofReal (((m + 1 : ℕ) : ℝ) ^ 4 *
          (((m + 1 : ℕ) : ℝ) ^ 2 * C_tan + ((m + 1 : ℕ) : ℝ) * C_mix + C_norm)) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) hCnorm,
          ← ENNReal.ofReal_mul (by positivity)]

private lemma iteratedFDeriv_chart_le_max {m : ℕ} {N : WithTop ℕ∞}
    {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))} {x₀ : EuclideanSpace ℝ (Fin (m + 1))}
    (c : GraphBoundaryChart m N Ω x₀) {ρ C2Φ C3Φ C4Φ : ℝ}
    (hΦ2 : ∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) ρ,
      ‖fderiv ℝ (fderiv ℝ c.Φ) y‖ ≤ C2Φ)
    (hΦ3 : ∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) ρ,
      ‖fderiv ℝ (fderiv ℝ (fderiv ℝ c.Φ)) y‖ ≤ C3Φ)
    (hΦ4 : ∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) ρ,
      ‖fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ c.Φ))) y‖ ≤ C4Φ) :
    ∀ j, 2 ≤ j → j ≤ 4 →
      ∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) ρ,
        ‖iteratedFDeriv ℝ j c.Φ y‖ ≤ max C2Φ (max C3Φ C4Φ) := by
  intro j hj2 hj4 y hy
  interval_cases j
  · rw [← norm_iteratedFDeriv_fderiv (𝕜 := ℝ) (n := 1) (f := c.Φ),
      ← norm_iteratedFDeriv_fderiv (𝕜 := ℝ) (n := 0), norm_iteratedFDeriv_zero]
    exact (hΦ2 y hy).trans (le_max_left _ _)
  · rw [← norm_iteratedFDeriv_fderiv (𝕜 := ℝ) (n := 2) (f := c.Φ),
      ← norm_iteratedFDeriv_fderiv (𝕜 := ℝ) (n := 1),
      ← norm_iteratedFDeriv_fderiv (𝕜 := ℝ) (n := 0), norm_iteratedFDeriv_zero]
    exact (hΦ3 y hy).trans ((le_max_left _ _).trans (le_max_right _ _))
  · rw [← norm_iteratedFDeriv_fderiv (𝕜 := ℝ) (n := 3) (f := c.Φ),
      ← norm_iteratedFDeriv_fderiv (𝕜 := ℝ) (n := 2),
      ← norm_iteratedFDeriv_fderiv (𝕜 := ℝ) (n := 1),
      ← norm_iteratedFDeriv_fderiv (𝕜 := ℝ) (n := 0), norm_iteratedFDeriv_zero]
    exact (hΦ4 y hy).trans ((le_max_right _ _).trans (le_max_right _ _))

theorem eLpNorm_comp_two_le_of_lpNorm {m : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))} (hΩ_open : IsOpen Ω)
    {x₀ : EuclideanSpace ℝ (Fin (m + 1))} (c : GraphBoundaryChart m 5 Ω x₀)
    {s : ℝ≥0∞} {ρ C2Φ C3Φ C4Φ Mh4 C : ℝ}
    (hρ_pos : 0 < ρ) (hρ_lt : ρ < c.R) (hMh4 : 0 ≤ Mh4) (_hC : 0 ≤ C)
    (hΦ2 : ∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) ρ,
      ‖fderiv ℝ (fderiv ℝ c.Φ) y‖ ≤ C2Φ)
    (hΦ3 : ∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) ρ,
      ‖fderiv ℝ (fderiv ℝ (fderiv ℝ c.Φ)) y‖ ≤ C3Φ)
    (hΦ4 : ∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) ρ,
      ‖fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ c.Φ))) y‖ ≤ C4Φ)
    {h : EuclideanSpace ℝ (Fin (m + 1)) → ℝ} (hh : ContDiffOn ℝ 4 h Ω)
    (hh4_bnd : ∀ k ≤ 4, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ k h x‖ ≤ Mh4)
    (p q : Fin (m + 1))
    (hlp : lpNorm (iteratedFDeriv ℝ 2 (fun z ↦ fderiv ℝ (fun w ↦
      fderiv ℝ (h ∘ c.Φ) w (EuclideanSpace.single p 1)) z (EuclideanSpace.single q 1))) s
      (volume.restrict (halfBallOpen m ρ : Set (EuclideanSpace ℝ (Fin (m + 1))))) ≤ C) :
    eLpNorm (iteratedFDeriv ℝ 2 (fun z ↦ fderiv ℝ (fun w ↦
      fderiv ℝ (h ∘ c.Φ) w (EuclideanSpace.single p 1)) z (EuclideanSpace.single q 1))) s
      (volume.restrict (halfBallOpen m ρ : Set (EuclideanSpace ℝ (Fin (m + 1))))) ≤
      ENNReal.ofReal C := by
  let H : Set (EuclideanSpace ℝ (Fin (m + 1))) :=
    (halfBallOpen m ρ : Set (EuclideanSpace ℝ (Fin (m + 1))))
  let BΦ : ℝ := max c.L (max C2Φ (max C3Φ C4Φ))
  have _ := hρ_pos
  have _ := hMh4
  obtain ⟨hz_cd, hz_b⟩ := zpq_contDiffOn_and_bound hΩ_open c Mh4 (m₀ := 2) (n := 2) le_rfl
    (by norm_num) hρ_lt le_rfl hρ_lt (iteratedFDeriv_chart_le_max c hΦ2 hΦ3 hΦ4) hh hh4_bnd p q
  have hmeas : AEStronglyMeasurable (iteratedFDeriv ℝ 2 (fun z ↦ fderiv ℝ (fun w ↦
      fderiv ℝ (h ∘ c.Φ) w (EuclideanSpace.single p 1)) z (EuclideanSpace.single q 1)))
      (volume.restrict H) :=
    (ContinuousOn.continuousOn_iteratedFDeriv hz_cd (halfBallOpen m ρ).isOpen
      (by simp)).aestronglyMeasurable (halfBallOpen m ρ).isOpen.measurableSet
  have hae : ∀ᵐ y ∂volume.restrict H,
      ‖iteratedFDeriv ℝ 2 (fun z ↦ fderiv ℝ (fun w ↦ fderiv ℝ (h ∘ c.Φ) w
        (EuclideanSpace.single p 1)) z (EuclideanSpace.single q 1)) y‖ ≤
        BΦ ^ 4 * (Fintype.card (OrderedFinpartition 4) : ℝ) * Mh4 :=
    (ae_restrict_mem (halfBallOpen m ρ).isOpen.measurableSet).mono fun y hy ↦
      hz_b 2 (by norm_num) y hy
  have he_le := eLpNorm_le_of_ae_bound (p := s) hmeas hae
  have hvol_top : volume H ≠ ⊤ :=
    (isBounded_ball.subset fun y hy ↦ (mem_halfBallOpen.1 hy).1).measure_lt_top.ne
  have h1_top : (volume.restrict H) univ ^ s.toReal⁻¹ ≠ ⊤ := by
    rw [Measure.restrict_apply_univ]
    exact ENNReal.rpow_ne_top_of_nonneg (by positivity) hvol_top
  have hne_top : eLpNorm (iteratedFDeriv ℝ 2 (fun z ↦ fderiv ℝ (fun w ↦
      fderiv ℝ (h ∘ c.Φ) w (EuclideanSpace.single p 1)) z (EuclideanSpace.single q 1))) s
      (volume.restrict H) ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.mul_ne_top h1_top ENNReal.ofReal_ne_top) he_le
  rw [← ENNReal.ofReal_toReal hne_top]
  exact ENNReal.ofReal_le_ofReal hlp

private lemma eval_sndPartial_abs_le_norm {m : ℕ}
    {f : EuclideanSpace ℝ (Fin (m + 1)) → ℝ} (p q i j : Fin (m + 1))
    (x : EuclideanSpace ℝ (Fin (m + 1))) :
    |fderiv ℝ (fderiv ℝ (fun z ↦ fderiv ℝ (fun w ↦ fderiv ℝ f w
      (EuclideanSpace.single p 1)) z (EuclideanSpace.single q 1))) x
      (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)| ≤
      ‖iteratedFDeriv ℝ 2 (fun z ↦ fderiv ℝ (fun w ↦ fderiv ℝ f w
        (EuclideanSpace.single p 1)) z (EuclideanSpace.single q 1)) x‖ := by
  let zpq : EuclideanSpace ℝ (Fin (m + 1)) → ℝ := fun z ↦
    fderiv ℝ (fun w ↦ fderiv ℝ f w (EuclideanSpace.single p 1)) z (EuclideanSpace.single q 1)
  have h2 : fderiv ℝ (fderiv ℝ zpq) x (EuclideanSpace.single i 1)
      (EuclideanSpace.single j 1) =
      iteratedFDeriv ℝ 2 zpq x ![EuclideanSpace.single i 1, EuclideanSpace.single j 1] := by
    simp [iteratedFDeriv_two_apply]
  change |fderiv ℝ (fderiv ℝ zpq) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)| ≤
    ‖iteratedFDeriv ℝ 2 zpq x‖
  rw [h2]
  refine ((iteratedFDeriv ℝ 2 zpq x).le_opNorm _).trans_eq ?_
  simp [Fin.prod_univ_two, PiLp.norm_single]

theorem eLpNorm_eval_sndPartial_le_of_norm {m : ℕ}
    {W : Set (EuclideanSpace ℝ (Fin (m + 1)))} (hW : IsOpen W)
    {s : ℝ≥0∞} {f : EuclideanSpace ℝ (Fin (m + 1)) → ℝ} (hf : ContDiffOn ℝ 4 f W)
    {C : ℝ} (p q i j : Fin (m + 1))
    (hle : eLpNorm (iteratedFDeriv ℝ 2 (fun z ↦ fderiv ℝ (fun w ↦ fderiv ℝ f w
      (EuclideanSpace.single p 1)) z (EuclideanSpace.single q 1))) s (volume.restrict W) ≤
      ENNReal.ofReal C) :
    eLpNorm (fun x ↦ fderiv ℝ (fderiv ℝ (fun z ↦ fderiv ℝ (fun w ↦ fderiv ℝ f w
      (EuclideanSpace.single p 1)) z (EuclideanSpace.single q 1))) x
      (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) s (volume.restrict W) ≤
      ENNReal.ofReal C := by
  let zpq : EuclideanSpace ℝ (Fin (m + 1)) → ℝ := fun z ↦
    fderiv ℝ (fun w ↦ fderiv ℝ f w (EuclideanSpace.single p 1)) z (EuclideanSpace.single q 1)
  have hz_cd : ContDiffOn ℝ 2 zpq W := sndPartial_contDiffOn hW hf p q
  have hcont : ContinuousOn (fun x ↦ fderiv ℝ (fderiv ℝ zpq) x
      (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) W :=
    ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j (1 : ℝ))).comp
      (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] ℝ)
        (EuclideanSpace.single i (1 : ℝ)))).continuous.comp_continuousOn
      ((hz_cd.fderiv_of_isOpen (m := 1) hW (by norm_num)).continuousOn_fderiv_of_isOpen
        hW le_rfl)
  have hmeas : AEStronglyMeasurable (fun x ↦ fderiv ℝ (fderiv ℝ zpq) x
      (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) (volume.restrict W) :=
    hcont.aestronglyMeasurable hW.measurableSet
  have hae : ∀ᵐ x ∂volume.restrict W,
      ‖fderiv ℝ (fderiv ℝ zpq) x
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)‖ ≤
        ‖iteratedFDeriv ℝ 2 zpq x‖ :=
    (ae_restrict_mem hW.measurableSet).mono fun x _ ↦ by
      rw [Real.norm_eq_abs]; exact eval_sndPartial_abs_le_norm p q i j x
  exact (eLpNorm_mono_ae hmeas hae).trans hle

end FlatChartUtils

end TauCeti.PDE
