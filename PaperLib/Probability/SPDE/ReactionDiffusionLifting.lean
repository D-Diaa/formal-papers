/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.SPDE.ReactionDiffusionNemytskii

import PaperLib.Probability.MarkovProcess.DirichletSPDEFoundation.DirichletDuhamelFubini
import PaperLib.Probability.MarkovProcess.DirichletSPDEFoundation.DirichletHeatSemigroup
import PaperLib.Probability.VariationalSPDE.CylindricalGrid
import PaperLib.Probability.VariationalSPDE.CylindricalWiener
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Spectral $L^2$ Lifting of Reaction–Diffusion Mild Solutions

Lifts 1D $r$-component Dirichlet reaction–diffusion mild stochastic convolutions, feedback mild
solutions, and unperturbed mild solutions from `RDStateSpace r` ($C([0, 1]; \mathbb{R}^r)$) into
spectral mild SPDE solutions on `RDL2Space r` ($L^2([0, 1]; \mathbb{R}^r)$) via `rdEmbedL2 r`.

## Main declarations

- `PaperLib.ProbabilityTheory.rdBrownianNat`
- `PaperLib.ProbabilityTheory.isNormalCylindricalBrownian_rdBrownianNat`
- `PaperLib.ProbabilityTheory.isMildStochasticConv_rdEmbedL2`
- `PaperLib.ProbabilityTheory.isMildStochasticConv_rdEmbedL2_of_rdMildConv`
- `PaperLib.ProbabilityTheory.isFeedbackBurgersMildSolution_rdEmbedL2`
- `PaperLib.ProbabilityTheory.isBurgersWeakMildSolution_rdEmbedL2`

## References

- S. Cerrai, "Stochastic reaction-diffusion systems with multiplicative noise and non-Lipschitz
  reaction term", *Probability Theory and Related Fields* 125(2), 271–304 (2003),
  DOI `10.1007/s00440-002-0230-6`.
- G. Da Prato and J. Zabczyk, *Stochastic Equations in Infinite Dimensions*, 2nd ed., Cambridge
  University Press, 2014, DOI `10.1017/CBO9781107295513`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped BigOperators ENNReal InnerProductSpace NNReal Topology unitInterval

namespace PaperLib.ProbabilityTheory

private noncomputable def proj01 (ξ : ℝ) : unitInterval :=
  Set.projIcc (0 : ℝ) 1 zero_le_one ξ

private lemma continuous_proj01 : Continuous proj01 :=
  continuous_projIcc (h := zero_le_one)

private lemma aestronglyMeasurable_toLp_of_coord {r : ℕ} {μ : Measure ℝ}
    {f : ℝ → Fin r → ℝ} (hf : ∀ i : Fin r, AEStronglyMeasurable (fun ξ ↦ f ξ i) μ) :
    AEStronglyMeasurable (fun ξ ↦ WithLp.toLp 2 (f ξ)) μ :=
  (PiLp.continuous_toLp 2 _).comp_aestronglyMeasurable
    (aestronglyMeasurable_iff_aemeasurable.mpr
      (aemeasurable_pi_iff.mpr fun i ↦ (hf i).aemeasurable))

private lemma measurable_fn_of_dissipative {r : ℕ}
    {fn gn hn : Fin r → ℝ → unitInterval → EuclideanSpace ℝ (Fin r) → ℝ}
    {kn : Fin r → ℝ → unitInterval → ℝ → ℝ} {C₂ C₃ C₄ : ℝ} {m : ℕ} {C₅ : ℝ}
    (hdiss : IsDissipativePolyRDCoeffs fn gn hn kn C₂ C₃ C₄ m C₅) (i : Fin r) :
    Measurable (fun p : ℝ × unitInterval × EuclideanSpace ℝ (Fin r) ↦
      fn i p.1 p.2.1 p.2.2) := by
  obtain ⟨_, _, _, _, _, _, hhn_m, hkn_m, _, _, _, _, _, hdecomp, _⟩ :=
    isDissipativePolyRDCoeffs_iff.mp hdiss
  have hfeq : (fun p : ℝ × unitInterval × EuclideanSpace ℝ (Fin r) ↦ fn i p.1 p.2.1 p.2.2) =
      fun p ↦ hn i p.1 p.2.1 p.2.2 + kn i p.1 p.2.1 (p.2.2.ofLp i) := by
    ext p; exact hdecomp i p.1 p.2.1 p.2.2
  rw [hfeq]
  have hof : Measurable (fun v : EuclideanSpace ℝ (Fin r) ↦ v.ofLp i) :=
    (PiLp.continuous_apply 2 (fun _ : Fin r ↦ ℝ) i).measurable
  exact (hhn_m i).add ((hkn_m i).comp
    (measurable_fst.prodMk (measurable_snd.fst.prodMk (hof.comp measurable_snd.snd))))

private lemma abs_fn_le_linear_of_dissipative_lip {r : ℕ}
    {fn gn hn : Fin r → ℝ → unitInterval → EuclideanSpace ℝ (Fin r) → ℝ}
    {kn : Fin r → ℝ → unitInterval → ℝ → ℝ} {C₂ C₃ C₄ : ℝ} {m : ℕ} {C₅ L : ℝ}
    (hdiss : IsDissipativePolyRDCoeffs fn gn hn kn C₂ C₃ C₄ m C₅)
    (hlip : IsGloballyLipschitzRDCoeffs fn gn L)
    {t : ℝ} (ht : 0 < t) (i : Fin r) (ξ : unitInterval) (v : EuclideanSpace ℝ (Fin r)) :
    |fn i t ξ v| ≤ (C₃ + C₄) + L * ‖v‖ := by
  obtain ⟨_, _, _, _, hm, _, _, _, _, _, _, _, _, hdecomp, hhn_bd, hkn_bd, _⟩ :=
    isDissipativePolyRDCoeffs_iff.mp hdiss
  obtain ⟨_, hlip_bd⟩ := isGloballyLipschitzRDCoeffs_iff.mp hlip
  have hm1 : m ≠ 0 := by omega
  have h0_fn : |fn i t ξ 0| ≤ C₃ + C₄ := by
    rw [hdecomp i t ξ 0]
    have hh0 := hhn_bd i t ξ 0 ht
    have hk0 := hkn_bd i t ξ 0 ht
    simp only [norm_zero, add_zero, mul_one, zero_pow hm1, WithLp.ofLp_zero, Pi.zero_apply]
      at hh0 hk0
    exact (abs_add_le _ _).trans (add_le_add hh0 hk0)
  have hdiff : |fn i t ξ v - fn i t ξ 0| ≤ L * ‖v‖ := by
    simpa only [sub_zero] using (hlip_bd i t ξ v 0 ht).1
  calc |fn i t ξ v| = |(fn i t ξ v - fn i t ξ 0) + fn i t ξ 0| := by ring_nf
    _ ≤ |fn i t ξ v - fn i t ξ 0| + |fn i t ξ 0| := abs_add_le _ _
    _ ≤ L * ‖v‖ + (C₃ + C₄) := add_le_add hdiff h0_fn
    _ = (C₃ + C₄) + L * ‖v‖ := add_comm _ _

/-! ### Cylindrical Brownian Flattening and Mild-Solution Embedding -/

section BrownianAndMildBridge

/-- Flattened `ℕ`-indexed cylindrical Brownian motion induced from `Fin r × ℕ` via
`rdIndexEquiv r hr`. -/
noncomputable def rdBrownianNat {Ω : Type*} {r : ℕ} (hr : 0 < r)
    (W : Fin r → ℕ → ℝ≥0 → Ω → ℝ) : ℕ → ℝ≥0 → Ω → ℝ :=
  fun n ↦ let p := (rdIndexEquiv r hr).symm n; W p.1 p.2

/-- Flattening a normal cylindrical Brownian motion indexed by `Fin r × ℕ` along `rdIndexEquiv`
preserves `IsNormalCylindricalBrownian`. -/
theorem isNormalCylindricalBrownian_rdBrownianNat {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {r : ℕ} (hr : 0 < r)
    {W : Fin r → ℕ → ℝ≥0 → Ω → ℝ}
    (hW : IsNormalCylindricalBrownian ℱ (fun p : Fin r × ℕ ↦ W p.1 p.2) P) :
    IsNormalCylindricalBrownian ℱ (rdBrownianNat hr W) P :=
  ⟨hW.isProbabilityMeasure,
    hW.isCylindricalPreBrownian.comp_equiv (rdIndexEquiv r hr).symm,
    fun n ω ↦ hW.continuous_path ((rdIndexEquiv r hr).symm n) ω,
    hW.iIndepFun.precomp (rdIndexEquiv r hr).symm.injective,
    fun _ h1 h2 ↦ hW.measurableSet_zero_of_null h1 h2, hW.isRightContinuous⟩

private noncomputable def eℓ2 : HilbertBasis ℕ ℝ (lp (fun _ : ℕ ↦ ℝ) 2) :=
  HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℝ (lp (fun _ : ℕ ↦ ℝ) 2))

private lemma eℓ2_apply (k : ℕ) : eℓ2 k = lp.single 2 k 1 := eℓ2.repr_self k

private lemma inner_eℓ2 (y : lp (fun _ : ℕ ↦ ℝ) 2) (k : ℕ) :
    ⟪y, eℓ2 k⟫_ℝ = (y : ℕ → ℝ) k := by
  rw [real_inner_comm, ← eℓ2.repr_apply_apply]; rfl

private lemma lp_norm_sq_eq_tsum (y : lp (fun _ : ℕ ↦ ℝ) 2) :
    ‖y‖ ^ 2 = ∑' k : ℕ, ‖(y : ℕ → ℝ) k‖ ^ 2 := by
  have h := lp.norm_rpow_eq_tsum (f := y) (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
  simpa [ENNReal.toReal_ofNat] using h

private lemma memℓp_rdCoordProj {r : ℕ} (hr : 0 < r) (i : Fin r) (x : RDL2Space r) :
    Memℓp (fun k : ℕ ↦ (rdSineBasis r hr).repr x (rdIndexEquiv r hr (i, k))) 2 := by
  have hx : Memℓp (fun n : ℕ ↦ ((rdSineBasis r hr).repr x : ℕ → ℝ) n) 2 :=
    ((rdSineBasis r hr).repr x).2
  rw [memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)] at hx ⊢
  exact hx.comp_injective fun a b hab ↦ (Prod.mk.inj ((rdIndexEquiv r hr).injective hab)).2

private noncomputable def rdCoordProj (r : ℕ) (hr : 0 < r) (i : Fin r) :
    RDL2Space r →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2 :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ ⟨fun k ↦ (rdSineBasis r hr).repr x (rdIndexEquiv r hr (i, k)),
        memℓp_rdCoordProj hr i x⟩
      map_add' := fun x y ↦ Subtype.ext (funext fun k ↦ by
        dsimp; rw [map_add, lp.coeFn_add, Pi.add_apply]; rfl)
      map_smul' := fun c x ↦ Subtype.ext (funext fun k ↦ by
        dsimp; rw [map_smul, lp.coeFn_smul, Pi.smul_apply]; rfl) }
    1 (fun x ↦ by
      rw [one_mul]
      refine le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg x) ?_
      have hx2 : ‖x‖ ^ 2 = ∑' n : ℕ, ‖((rdSineBasis r hr).repr x : ℕ → ℝ) n‖ ^ 2 := by
        rw [← (rdSineBasis r hr).repr.norm_map x]; exact lp_norm_sq_eq_tsum _
      have hp2 : ‖(⟨fun k ↦ (rdSineBasis r hr).repr x (rdIndexEquiv r hr (i, k)),
          memℓp_rdCoordProj hr i x⟩ : lp (fun _ : ℕ ↦ ℝ) 2)‖ ^ 2 =
          ∑' k : ℕ, ‖(rdSineBasis r hr).repr x (rdIndexEquiv r hr (i, k))‖ ^ 2 :=
        lp_norm_sq_eq_tsum _
      change ‖(⟨fun k ↦ (rdSineBasis r hr).repr x (rdIndexEquiv r hr (i, k)),
          memℓp_rdCoordProj hr i x⟩ : lp (fun _ : ℕ ↦ ℝ) 2)‖ ^ 2 ≤ ‖x‖ ^ 2
      rw [hx2, hp2]
      have hsum : Summable fun n : ℕ ↦ ‖((rdSineBasis r hr).repr x : ℕ → ℝ) n‖ ^ 2 := by
        have hx : Memℓp (fun n : ℕ ↦ ((rdSineBasis r hr).repr x : ℕ → ℝ) n) 2 :=
          ((rdSineBasis r hr).repr x).2
        rw [memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)] at hx
        simpa [ENNReal.toReal_ofNat] using hx
      have hsum_p : Summable fun p : Fin r × ℕ ↦
          ‖((rdSineBasis r hr).repr x : ℕ → ℝ) (rdIndexEquiv r hr p)‖ ^ 2 :=
        ((rdIndexEquiv r hr).summable_iff).mpr hsum
      calc ∑' k : ℕ, ‖((rdSineBasis r hr).repr x : ℕ → ℝ) (rdIndexEquiv r hr (i, k))‖ ^ 2
          ≤ ∑ j : Fin r, ∑' k : ℕ,
              ‖((rdSineBasis r hr).repr x : ℕ → ℝ) (rdIndexEquiv r hr (j, k))‖ ^ 2 :=
            Finset.single_le_sum
              (f := fun j : Fin r ↦
                ∑' k : ℕ, ‖((rdSineBasis r hr).repr x : ℕ → ℝ) (rdIndexEquiv r hr (j, k))‖ ^ 2)
              (fun j _ ↦ tsum_nonneg fun _ ↦ sq_nonneg _) (Finset.mem_univ i)
        _ = ∑' j : Fin r, ∑' k : ℕ,
              ‖((rdSineBasis r hr).repr x : ℕ → ℝ) (rdIndexEquiv r hr (j, k))‖ ^ 2 :=
            (tsum_fintype _).symm
        _ = ∑' p : Fin r × ℕ,
              ‖((rdSineBasis r hr).repr x : ℕ → ℝ) (rdIndexEquiv r hr p)‖ ^ 2 :=
            (hsum_p.tsum_prod).symm
        _ = ∑' n : ℕ, ‖((rdSineBasis r hr).repr x : ℕ → ℝ) n‖ ^ 2 :=
            (rdIndexEquiv r hr).tsum_eq (fun n : ℕ ↦ ‖((rdSineBasis r hr).repr x : ℕ → ℝ) n‖ ^ 2))

private lemma rdCoordProj_rdSineBasis {r : ℕ} (hr : 0 < r) (i : Fin r) (n : ℕ) :
    rdCoordProj r hr i (rdSineBasis r hr n) =
      if ((rdIndexEquiv r hr).symm n).1 = i then eℓ2 ((rdIndexEquiv r hr).symm n).2 else 0 := by
  ext k
  change (rdSineBasis r hr).repr (rdSineBasis r hr n) (rdIndexEquiv r hr (i, k)) = _
  rw [(rdSineBasis r hr).repr_self]
  by_cases h1 : ((rdIndexEquiv r hr).symm n).1 = i
  · simp only [h1, ↓reduceIte, eℓ2_apply]
    by_cases h2 : ((rdIndexEquiv r hr).symm n).2 = k
    · have hnk : rdIndexEquiv r hr (i, k) = n := by
        rw [← h1, ← h2, Prod.eta, (rdIndexEquiv r hr).apply_symm_apply]
      subst hnk; simp [(rdIndexEquiv r hr).symm_apply_apply]
    · have hne : rdIndexEquiv r hr (i, k) ≠ n := fun heq ↦ by
        have := congrArg (rdIndexEquiv r hr).symm heq
        rw [(rdIndexEquiv r hr).symm_apply_apply] at this
        exact h2 (congrArg Prod.snd this).symm
      simp [hne, lp.single_apply, Ne.symm h2]
  · simp only [h1, ↓reduceIte, lp.coeFn_zero, Pi.zero_apply]
    have hne : rdIndexEquiv r hr (i, k) ≠ n := fun heq ↦ by
      have := congrArg (rdIndexEquiv r hr).symm heq
      rw [(rdIndexEquiv r hr).symm_apply_apply] at this
      exact h1 (congrArg Prod.fst this).symm
    simp [hne]

private lemma memℓp_rdCoordEmbed {r : ℕ} (hr : 0 < r) (i : Fin r)
    (y : lp (fun _ : ℕ ↦ ℝ) 2) :
    Memℓp (fun n : ℕ ↦ if ((rdIndexEquiv r hr).symm n).1 = i then
      (y : ℕ → ℝ) ((rdIndexEquiv r hr).symm n).2 else 0) 2 := by
  have hy : Memℓp (fun k : ℕ ↦ (y : ℕ → ℝ) k) 2 := y.2
  rw [memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)] at hy ⊢
  have hy' : Summable fun k : ℕ ↦ (y : ℕ → ℝ) k ^ 2 := by
    simpa [ENNReal.toReal_ofNat] using hy
  have hprod : Summable (fun p : Fin r × ℕ ↦
      if p.1 = i then ‖(y : ℕ → ℝ) p.2‖ ^ (2 : ℝ) else 0) := by
    rw [summable_prod_of_nonneg (fun p ↦ by split_ifs <;> positivity)]
    refine ⟨fun i' ↦ by by_cases hi' : i' = i <;> simp [hi', hy', summable_zero], ?_⟩
    exact (hasSum_fintype _).summable
  have hprod' : Summable (fun p : Fin r × ℕ ↦
      ‖if p.1 = i then (y : ℕ → ℝ) p.2 else 0‖ ^ (2 : ℝ)) :=
    hprod.congr fun p ↦ by split_ifs <;> simp
  exact ((rdIndexEquiv r hr).symm.summable_iff (f := fun p : Fin r × ℕ ↦
    ‖if p.1 = i then (y : ℕ → ℝ) p.2 else 0‖ ^ (2 : ℝ))).mpr hprod'

private noncomputable def rdCoordEmbed (r : ℕ) (hr : 0 < r) (i : Fin r) :
    lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] RDL2Space r :=
  LinearMap.mkContinuous
    { toFun := fun y ↦ (rdSineBasis r hr).repr.symm
        ⟨fun n ↦ if ((rdIndexEquiv r hr).symm n).1 = i then
          (y : ℕ → ℝ) ((rdIndexEquiv r hr).symm n).2 else 0,
         memℓp_rdCoordEmbed hr i y⟩
      map_add' := fun y₁ y₂ ↦ by
        rw [← map_add]; congr 1
        ext n
        change (if ((rdIndexEquiv r hr).symm n).1 = i then
            (y₁ + y₂ : ℕ → ℝ) ((rdIndexEquiv r hr).symm n).2 else 0) =
          (if ((rdIndexEquiv r hr).symm n).1 = i then
            (y₁ : ℕ → ℝ) ((rdIndexEquiv r hr).symm n).2 else 0) +
          (if ((rdIndexEquiv r hr).symm n).1 = i then
            (y₂ : ℕ → ℝ) ((rdIndexEquiv r hr).symm n).2 else 0)
        by_cases h : ((rdIndexEquiv r hr).symm n).1 = i <;> simp [h]
      map_smul' := fun c y ↦ by
        rw [← map_smul]; congr 1
        refine Subtype.ext (funext fun n ↦ ?_)
        by_cases h : ((rdIndexEquiv r hr).symm n).1 = i <;> simp [h] }
    1 (fun y ↦ by
      rw [one_mul]
      change ‖(rdSineBasis r hr).repr.symm ⟨_, memℓp_rdCoordEmbed hr i y⟩‖ ≤ ‖y‖
      rw [LinearIsometryEquiv.norm_map]
      refine le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg y) ?_
      rw [lp_norm_sq_eq_tsum y, lp_norm_sq_eq_tsum]
      have hsum : Summable fun p : Fin r × ℕ ↦
          ‖if p.1 = i then (y : ℕ → ℝ) p.2 else 0‖ ^ 2 := by
        rw [summable_prod_of_nonneg (fun _ ↦ sq_nonneg _)]
        refine ⟨fun i' ↦ ?_, (hasSum_fintype _).summable⟩
        by_cases hi' : i' = i
        · simp only [hi', ↓reduceIte]
          have hy2 : Memℓp (fun k : ℕ ↦ (y : ℕ → ℝ) k) 2 := y.2
          rw [memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)] at hy2
          simpa [ENNReal.toReal_ofNat] using hy2
        · simp [hi', summable_zero]
      change ∑' n : ℕ, ‖if ((rdIndexEquiv r hr).symm n).1 = i then
          (y : ℕ → ℝ) ((rdIndexEquiv r hr).symm n).2 else 0‖ ^ 2 ≤ _
      have heq_p : ∑' n : ℕ, ‖if ((rdIndexEquiv r hr).symm n).1 = i then
          (y : ℕ → ℝ) ((rdIndexEquiv r hr).symm n).2 else 0‖ ^ 2 =
          ∑' p : Fin r × ℕ, ‖if p.1 = i then (y : ℕ → ℝ) p.2 else 0‖ ^ 2 :=
        (rdIndexEquiv r hr).symm.tsum_eq (fun p : Fin r × ℕ ↦
          ‖if p.1 = i then (y : ℕ → ℝ) p.2 else 0‖ ^ 2)
      rw [heq_p, hsum.tsum_prod, tsum_fintype,
        Finset.sum_eq_single i (fun i' _ hi' ↦ by simp [hi'])
          (fun h ↦ absurd (Finset.mem_univ i) h)]
      simp)

private lemma rdCoordEmbed_eℓ2 {r : ℕ} (hr : 0 < r) (i : Fin r) (k : ℕ) :
    rdCoordEmbed r hr i (eℓ2 k) = rdSineBasis r hr (rdIndexEquiv r hr (i, k)) := by
  apply (rdSineBasis r hr).repr.injective
  ext n
  dsimp only [rdCoordEmbed, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk]
  rw [(rdSineBasis r hr).repr.apply_symm_apply, (rdSineBasis r hr).repr_self, eℓ2_apply]
  change (if ((rdIndexEquiv r hr).symm n).1 = i then
    (lp.single 2 k (1 : ℝ) : ℕ → ℝ) ((rdIndexEquiv r hr).symm n).2 else 0) = _
  by_cases h1 : ((rdIndexEquiv r hr).symm n).1 = i
  · simp only [h1, ↓reduceIte]
    by_cases h2 : ((rdIndexEquiv r hr).symm n).2 = k
    · have hn : n = rdIndexEquiv r hr (i, k) := by
        rw [← h1, ← h2, Prod.eta, (rdIndexEquiv r hr).apply_symm_apply]
      subst hn; simp [(rdIndexEquiv r hr).symm_apply_apply]
    · have hn : n ≠ rdIndexEquiv r hr (i, k) := fun heq ↦ by
        subst heq; rw [(rdIndexEquiv r hr).symm_apply_apply] at h2; exact h2 rfl
      simp [hn, lp.single_apply, Ne.symm h2]
  · simp only [h1, ↓reduceIte]
    have hn : n ≠ rdIndexEquiv r hr (i, k) := fun heq ↦ by
      subst heq; rw [(rdIndexEquiv r hr).symm_apply_apply] at h1; exact h1 rfl
    simp [hn]

private lemma rdSineEigenvalue_rdIndexEquiv {r : ℕ} (hr : 0 < r) (i : Fin r) (k : ℕ) :
    rdSineEigenvalue r hr (rdIndexEquiv r hr (i, k)) = dirichletEigenvalue k := by
  let x₀ : RDStateSpace r := WithLp.toLp 2 fun j : Fin r ↦
    if j = i then ⟨dirichletSineMode k, continuous_dirichletSineMode k⟩ else 0
  have hx₀ : rdEmbedL2 r x₀ = rdSineBasis r hr (rdIndexEquiv r hr (i, k)) := by
    apply Lp.ext
    filter_upwards [rdEmbedL2_ae_eq r x₀, rdSineBasis_ae_eq hr i k] with ξ h1 h2
    rw [h1, h2]; ext j; dsimp only [x₀]
    by_cases hj : j = i <;> simp [hj]
  have h1 : ⟪rdEmbedL2 r (rdHeatSemigroupMap r 1 x₀),
      rdSineBasis r hr (rdIndexEquiv r hr (i, k))⟫_ℝ =
      Real.exp (-rdSineEigenvalue r hr (rdIndexEquiv r hr (i, k))) := by
    rw [rdEmbedL2_rdHeatSemigroupMap_eq hr zero_le_one x₀]
    conv_lhs => rw [real_inner_comm]
    rw [← (rdSineBasis r hr).repr_apply_apply,
      (rdSineBasis r hr).repr_spectralSemigroupOp,
      hx₀, (rdSineBasis r hr).repr_self, lp.single_apply_self]
    simp
  have h2 : ⟪rdEmbedL2 r (rdHeatSemigroupMap r 1 x₀),
      rdSineBasis r hr (rdIndexEquiv r hr (i, k))⟫_ℝ = Real.exp (-dirichletEigenvalue k) := by
    rw [inner_rdEmbedL2_rdSineBasis hr]
    have hpt : (fun ξ : ℝ ↦ (rdHeatSemigroupMap r 1 x₀).ofLp i (proj01 ξ) *
        dirichletSineMode k (proj01 ξ)) =
        fun ξ : ℝ ↦ (∫ η in Ioo (0 : ℝ) 1,
          dirichletHeatKernel 1 (proj01 ξ) (proj01 η) * dirichletSineMode k (proj01 η)) *
          dirichletSineMode k (proj01 ξ) := by
      ext ξ
      rw [rdHeatSemigroupMap_apply, rdHeatSemigroup_def,
        ite_eq_left_iff.mpr (fun h ↦ absurd zero_lt_one h)]
      dsimp only [x₀]; simp [proj01]
    have hker : ∀ ξ : ℝ, (∫ η in Ioo (0 : ℝ) 1,
        dirichletHeatKernel 1 (proj01 ξ) (proj01 η) * dirichletSineMode k (proj01 η)) =
        Real.exp (-dirichletEigenvalue k) * dirichletSineMode k (proj01 ξ) := fun ξ ↦ by
      have hsym : (fun η : ℝ ↦ dirichletHeatKernel 1 (proj01 ξ) (proj01 η) *
          dirichletSineMode k (proj01 η)) =
          fun η : ℝ ↦ dirichletSineMode k (Set.projIcc 0 1 zero_le_one η) *
            dirichletHeatKernel 1 (Set.projIcc 0 1 zero_le_one η) (proj01 ξ) := by
        ext η; rw [mul_comm, dirichletHeatKernel_symm]; rfl
      rw [hsym]
      simpa [mul_one] using integral_dirichletSineMode_mul_heatKernel k zero_lt_one (proj01 ξ)
    change ∫ ξ in Ioo (0 : ℝ) 1, (rdHeatSemigroupMap r 1 x₀).ofLp i (proj01 ξ) *
        dirichletSineMode k (proj01 ξ) = _
    rw [hpt]; simp_rw [hker]
    have hnorm : ∫ ξ in Ioo (0 : ℝ) 1,
        dirichletSineMode k (proj01 ξ) * dirichletSineMode k (proj01 ξ) = 1 := by
      simpa [proj01] using integral_dirichletSineMode_mul k k
    calc ∫ ξ in Ioo (0 : ℝ) 1,
          Real.exp (-dirichletEigenvalue k) * dirichletSineMode k (proj01 ξ) *
            dirichletSineMode k (proj01 ξ)
        = Real.exp (-dirichletEigenvalue k) * ∫ ξ in Ioo (0 : ℝ) 1,
            dirichletSineMode k (proj01 ξ) * dirichletSineMode k (proj01 ξ) := by
          simp_rw [mul_assoc]; exact integral_const_mul _ _
      _ = Real.exp (-dirichletEigenvalue k) := by rw [hnorm, mul_one]
  exact neg_inj.mp (Real.exp_injective (h1.symm.trans h2))

private lemma isCylindricalHSWienerIntegral_comp_coord {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {r : ℕ} (hr : 0 < r)
    {W : Fin r → ℕ → ℝ≥0 → Ω → ℝ}
    (hW : IsNormalCylindricalBrownian ℱ (fun p : Fin r × ℕ ↦ W p.1 p.2) P)
    (i : Fin r) (t : ℝ≥0)
    {Φ₁ : ℝ≥0 → Ω → (lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] ℝ)}
    {Φ₂ : ℝ≥0 → Ω → (RDL2Space r →L[ℝ] ℝ)} {J : ℝ≥0 → Ω → ℝ}
    (hΦ₂_zero : ∀ ω, Φ₂ 0 ω = 0)
    (hΦ₂_pos : ∀ (s : ℝ≥0) ω, 0 < (s : ℝ) → Φ₂ s ω = (Φ₁ s ω).comp (rdCoordProj r hr i))
    (hJ : IsCylindricalHSWienerIntegral ℱ P (W i) eℓ2 t Φ₁ J) :
    IsCylindricalHSWienerIntegral ℱ P (rdBrownianNat hr W) (rdSineBasis r hr) t Φ₂ J := by
  have hW_nat := isNormalCylindricalBrownian_rdBrownianNat hr hW
  have : SecondCountableTopology (lp (fun _ : ℕ ↦ ℝ) 2) :=
    secondCountableTopology_of_hilbertBasis eℓ2
  have : TopologicalSpace.SeparableSpace (lp (fun _ : ℕ ↦ ℝ) 2) := inferInstance
  have hhs_eq : ∀ (s : ℝ≥0) ω, 0 < (s : ℝ) → s ≤ t →
      (Φ₂ s ω).IsHilbertSchmidt ∧
      (Φ₂ s ω).hilbertSchmidtNorm ^ 2 = (Φ₁ s ω).hilbertSchmidtNorm ^ 2 := by
    intro s ω hs0 hst
    have h1 := hJ.isHilbertSchmidt hst ω
    have h2 : (Φ₂ s ω).IsHilbertSchmidt := by
      rw [hΦ₂_pos s ω hs0]; exact h1.comp_right (rdCoordProj r hr i)
    refine ⟨h2, ?_⟩
    rw [← h2.tsum_norm_sq_apply (rdSineBasis r hr), ← h1.tsum_norm_sq_apply eℓ2,
      ← (rdIndexEquiv r hr).tsum_eq]
    have hsum : Summable fun p : Fin r × ℕ ↦
        ‖Φ₂ s ω (rdSineBasis r hr (rdIndexEquiv r hr p))‖ ^ 2 :=
      ((rdIndexEquiv r hr).summable_iff).mpr (h2.summable_norm_sq_apply (rdSineBasis r hr))
    rw [hsum.tsum_prod]
    have hterm : ∀ i' : Fin r,
        (∑' k : ℕ, ‖Φ₂ s ω (rdSineBasis r hr (rdIndexEquiv r hr (i', k)))‖ ^ 2) =
        if i' = i then ∑' k : ℕ, ‖Φ₁ s ω (eℓ2 k)‖ ^ 2 else 0 := fun i' ↦ by
      have heq : (fun k : ℕ ↦ ‖Φ₂ s ω (rdSineBasis r hr (rdIndexEquiv r hr (i', k)))‖ ^ 2) =
          fun k : ℕ ↦ if i' = i then ‖Φ₁ s ω (eℓ2 k)‖ ^ 2 else 0 := by
        ext k; rw [hΦ₂_pos s ω hs0, ContinuousLinearMap.comp_apply, rdCoordProj_rdSineBasis,
          (rdIndexEquiv r hr).symm_apply_apply]
        split_ifs <;> simp
      rw [heq]; split_ifs <;> simp
    simp_rw [hterm]
    rw [tsum_eq_single i (fun i' hi' ↦ by simp [hi']), ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
  have hhs_ae_le : ∀ {u : ℝ≥0} (_ : u ≤ t) (ω : Ω),
      (fun s : ℝ ↦ (Φ₂ s.toNNReal ω).hilbertSchmidtNorm ^ 2) =ᵐ[
          volume.restrict (Icc (0 : ℝ) u)]
        fun s : ℝ ↦ (Φ₁ s.toNNReal ω).hilbertSchmidtNorm ^ 2 := by
    intro u hu ω
    have hle : ∀ᵐ s ∂(volume.restrict (Icc (0 : ℝ) u)), s ∈ Ioc (0 : ℝ) u := by
      rw [ae_restrict_iff' measurableSet_Icc]
      filter_upwards [(ae_iff (p := fun s : ℝ ↦ s ≠ 0)).mpr (by simp)] with s hs0 hIcc
      exact ⟨lt_of_le_of_ne hIcc.1 (Ne.symm (by simpa using hs0)), hIcc.2⟩
    filter_upwards [hle] with s ⟨hs0, hsu⟩
    have hs_pos : 0 < (s.toNNReal : ℝ) := by rw [Real.coe_toNNReal s hs0.le]; exact hs0
    have hs_le : s.toNNReal ≤ t := (Real.toNNReal_le_iff_le_coe.mpr hsu).trans hu
    exact (hhs_eq s.toNNReal ω hs_pos hs_le).2
  have hprog : IsStronglyProgressiveOn ℱ t Φ₂ := by
    intro u hu
    let compProj : (lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] ℝ) →L[ℝ] (RDL2Space r →L[ℝ] ℝ) :=
      (ContinuousLinearMap.compL ℝ (RDL2Space r) (lp (fun _ : ℕ ↦ ℝ) 2) ℝ).flip (rdCoordProj r hr i)
    have hsm1 : StronglyMeasurable[Subtype.instMeasurableSpace.prod (ℱ u)]
        (fun p : Iic u × Ω ↦ compProj (Φ₁ p.1 p.2)) :=
      compProj.continuous.comp_stronglyMeasurable (hJ.isStronglyProgressiveOn u hu)
    have hset : MeasurableSet[Subtype.instMeasurableSpace.prod (ℱ u)]
        {p : Iic u × Ω | p.1.val = 0} :=
      (measurableSet_singleton (0 : ℝ≥0)).preimage (measurable_subtype_coe.comp measurable_fst)
    have heq : (fun p : Iic u × Ω ↦ Φ₂ p.1 p.2) =
        fun p : Iic u × Ω ↦ if p.1.val = 0 then 0 else compProj (Φ₁ p.1 p.2) := by
      ext1 p
      by_cases hp : p.1.val = 0
      · simp only [hp, ↓reduceIte]; exact hΦ₂_zero p.2
      · have hp_pos : 0 < (p.1.val : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hp)
        simp only [hp, ↓reduceIte, compProj, ContinuousLinearMap.flip_apply,
          ContinuousLinearMap.compL_apply]
        exact hΦ₂_pos p.1.val p.2 hp_pos
    rw [heq]
    exact StronglyMeasurable.ite hset stronglyMeasurable_const hsm1
  refine ⟨hprog, fun s hs ω ↦ ?_, ?_, ?_, hJ.hasContinuousSupMoment, hJ.eval_zero,
    fun u hu ↦ hJ.integral_eq_zero hu, fun u hu ↦ ?_, fun u hu n F τ Ψ hτ hΨm hΨ₂ hlim ↦ ?_⟩
  · by_cases hs0 : s = 0
    · subst hs0; simp [hΦ₂_zero ω]
    · exact (hhs_eq s ω (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hs0)) hs).1
  · filter_upwards [hJ.ae_integrableOn_hilbertSchmidtNorm_sq] with ω hω
    exact hω.congr (hhs_ae_le le_rfl ω).symm
  · refine hJ.integrable_integral_hilbertSchmidtNorm_sq.congr (Eventually.of_forall fun ω ↦ ?_)
    exact integral_congr_ae (hhs_ae_le le_rfl ω).symm
  · rw [hJ.integral_norm_sq_eq hu]
    refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
    exact integral_congr_ae (hhs_ae_le hu ω).symm
  · let F_i : ℕ → Finset ℕ := fun m ↦
      ((F m).filter fun n' ↦ ((rdIndexEquiv r hr).symm n').1 = i).image
        fun n' ↦ ((rdIndexEquiv r hr).symm n').2
    let F_off : ℕ → Finset ℕ := fun m ↦
      (F m).filter fun n' ↦ ((rdIndexEquiv r hr).symm n').1 ≠ i
    let Ψ_i : ℕ → ℕ → Ω → (lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] ℝ) := fun m l ω ↦
      (Ψ m l ω).comp (rdCoordEmbed r hr i)
    let Ψ' : ℕ → ℕ → Ω → (RDL2Space r →L[ℝ] ℝ) := fun m l ω ↦
      if τ m l ≤ u then Ψ m l ω else 0
    let Ψ'_i : ℕ → ℕ → Ω → (lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] ℝ) := fun m l ω ↦
      (Ψ' m l ω).comp (rdCoordEmbed r hr i)
    have hmem_Fi : ∀ m k, k ∈ F_i m ↔ rdIndexEquiv r hr (i, k) ∈ F m := fun m k ↦ by
      simp only [F_i, Finset.mem_image, Finset.mem_filter]
      constructor
      · rintro ⟨n', ⟨hn'F, hn'1⟩, hn'2⟩
        have hnk : n' = rdIndexEquiv r hr (i, k) := by
          rw [← hn'1, ← hn'2, Prod.eta, (rdIndexEquiv r hr).apply_symm_apply]
        rwa [← hnk]
      · intro hmem
        exact ⟨rdIndexEquiv r hr (i, k), ⟨hmem, by simp⟩, by simp⟩
    have hΨ_im : ∀ m, ∀ l < n m, ∀ k ∈ F_i m,
        StronglyMeasurable[ℱ (τ m l)] (fun ω ↦ Ψ_i m l ω (eℓ2 k)) := fun m l hl k hk ↦ by
      simp only [Ψ_i, ContinuousLinearMap.comp_apply, rdCoordEmbed_eℓ2]
      exact hΨm m l hl _ ((hmem_Fi m k).mp hk)
    have hΨ_i2 : ∀ m, ∀ l < n m, ∀ k ∈ F_i m,
        MemLp (fun ω ↦ Ψ_i m l ω (eℓ2 k)) 2 P := fun m l hl k hk ↦ by
      simp only [Ψ_i, ContinuousLinearMap.comp_apply, rdCoordEmbed_eℓ2]
      exact hΨ₂ m l hl _ ((hmem_Fi m k).mp hk)
    have hΨ'm : ∀ m, ∀ l < n m, ∀ n' ∈ F m,
        StronglyMeasurable[ℱ (min (τ m l) u)] (fun ω ↦ Ψ' m l ω (rdSineBasis r hr n')) :=
      fun m l hl n' hn' ↦ by
      by_cases hle : τ m l ≤ u
      · rw [min_eq_left hle]
        simpa only [Ψ', hle, ↓reduceIte] using hΨm m l hl n' hn'
      · simp only [Ψ', hle, ↓reduceIte, zero_apply]; exact stronglyMeasurable_const
    have hΨ'2 : ∀ m, ∀ l < n m, ∀ n' ∈ F m,
        MemLp (fun ω ↦ Ψ' m l ω (rdSineBasis r hr n')) 2 P := fun m l hl n' hn' ↦ by
      by_cases hle : τ m l ≤ u
      · simp only [Ψ', hle, ↓reduceIte]; exact hΨ₂ m l hl n' hn'
      · simp only [Ψ', hle, ↓reduceIte, zero_apply]; exact MemLp.zero
    have hΨ'_im : ∀ m, ∀ l < n m, ∀ k ∈ F_i m,
        StronglyMeasurable[ℱ (min (τ m l) u)] (fun ω ↦ Ψ'_i m l ω (eℓ2 k)) :=
      fun m l hl k hk ↦ by
      simp only [Ψ'_i, ContinuousLinearMap.comp_apply, rdCoordEmbed_eℓ2]
      exact hΨ'm m l hl _ ((hmem_Fi m k).mp hk)
    have hΨ'_i2 : ∀ m, ∀ l < n m, ∀ k ∈ F_i m,
        MemLp (fun ω ↦ Ψ'_i m l ω (eℓ2 k)) 2 P := fun m l hl k hk ↦ by
      simp only [Ψ'_i, ContinuousLinearMap.comp_apply, rdCoordEmbed_eℓ2]
      exact hΨ'2 m l hl _ ((hmem_Fi m k).mp hk)
    have hstep_split : ∀ (m : ℕ) (s : ℝ) (ω : Ω), 0 < s → s ≤ u →
        (Φ₂ s.toNNReal ω - hsStepApprox (rdSineBasis r hr) (F m) (τ m) (Ψ m) (n m) s ω
          ).hilbertSchmidtNorm ^ 2 =
          (Φ₁ s.toNNReal ω - hsStepApprox eℓ2 (F_i m) (τ m) (Ψ_i m) (n m) s ω
            ).hilbertSchmidtNorm ^ 2 +
          (hsStepApprox (rdSineBasis r hr) (F_off m) (τ m) (Ψ m) (n m) s ω
            ).hilbertSchmidtNorm ^ 2 := by
      intro m s ω hs0 hsu
      have hs_pos : 0 < (s.toNNReal : ℝ) := by rw [Real.coe_toNNReal s hs0.le]; exact hs0
      have hs_le : s.toNNReal ≤ t := (Real.toNNReal_le_iff_le_coe.mpr hsu).trans hu
      have hhs₂ := (hhs_eq s.toNNReal ω hs_pos hs_le).1.sub
        (isHilbertSchmidt_hsStepApprox (rdSineBasis r hr) (F m) (τ m) (Ψ m) (n m) s ω)
      have hhs₁ := (hJ.isHilbertSchmidt hs_le ω).sub
        (isHilbertSchmidt_hsStepApprox eℓ2 (F_i m) (τ m) (Ψ_i m) (n m) s ω)
      have hhs_off := isHilbertSchmidt_hsStepApprox
        (rdSineBasis r hr) (F_off m) (τ m) (Ψ m) (n m) s ω
      have hsumL : Summable fun p : Fin r × ℕ ↦
          ‖(Φ₂ s.toNNReal ω - hsStepApprox (rdSineBasis r hr) (F m) (τ m) (Ψ m) (n m) s ω)
            (rdSineBasis r hr (rdIndexEquiv r hr p))‖ ^ 2 :=
        ((rdIndexEquiv r hr).summable_iff).mpr (hhs₂.summable_norm_sq_apply (rdSineBasis r hr))
      have hsumR : Summable fun p : Fin r × ℕ ↦
          ‖hsStepApprox (rdSineBasis r hr) (F_off m) (τ m) (Ψ m) (n m) s ω
            (rdSineBasis r hr (rdIndexEquiv r hr p))‖ ^ 2 :=
        ((rdIndexEquiv r hr).summable_iff).mpr (hhs_off.summable_norm_sq_apply (rdSineBasis r hr))
      rw [← hhs₂.tsum_norm_sq_apply (rdSineBasis r hr), ← hhs₁.tsum_norm_sq_apply eℓ2,
        ← hhs_off.tsum_norm_sq_apply (rdSineBasis r hr)]
      conv_lhs => rw [← (rdIndexEquiv r hr).tsum_eq, hsumL.tsum_prod]
      conv_rhs => arg 2; rw [← (rdIndexEquiv r hr).tsum_eq, hsumR.tsum_prod]
      have hstep_eval : ∀ (G : Finset ℕ) (n' : ℕ),
          hsStepApprox (rdSineBasis r hr) G (τ m) (Ψ m) (n m) s ω (rdSineBasis r hr n') =
            if n' ∈ G then ∑ l ∈ Finset.range (n m),
              (Ioc (τ m l : ℝ) (τ m (l + 1) : ℝ)).indicator
                (fun _ ↦ Ψ m l ω (rdSineBasis r hr n')) s else 0 := fun G n' ↦ by
        simp only [hsStepApprox_def, FunLike.coe_sum, Finset.sum_apply]
        by_cases hn' : n' ∈ G
        · simp only [hn', ↓reduceIte]
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          by_cases hs_in : s ∈ Ioc (τ m l : ℝ) (τ m (l + 1) : ℝ)
          · simp only [Set.indicator_of_mem hs_in, FunLike.coe_sum, Finset.sum_apply,
              ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
              orthonormal_iff_ite.mp (rdSineBasis r hr).orthonormal, smul_eq_mul,
              ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', hn', ↓reduceIte]
          · simp [Set.indicator_of_notMem hs_in]
        · simp only [hn', ↓reduceIte]
          refine Finset.sum_eq_zero fun l _ ↦ ?_
          by_cases hs_in : s ∈ Ioc (τ m l : ℝ) (τ m (l + 1) : ℝ)
          · simp only [Set.indicator_of_mem hs_in, FunLike.coe_sum, Finset.sum_apply,
              ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
              orthonormal_iff_ite.mp (rdSineBasis r hr).orthonormal, smul_eq_mul,
              ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', hn', ↓reduceIte]
          · simp [Set.indicator_of_notMem hs_in]
      have hstep_i_eval : ∀ k : ℕ,
          hsStepApprox eℓ2 (F_i m) (τ m) (Ψ_i m) (n m) s ω (eℓ2 k) =
            if k ∈ F_i m then ∑ l ∈ Finset.range (n m),
              (Ioc (τ m l : ℝ) (τ m (l + 1) : ℝ)).indicator
                (fun _ ↦ Ψ m l ω (rdSineBasis r hr (rdIndexEquiv r hr (i, k)))) s else 0 :=
        fun k ↦ by
        simp only [hsStepApprox_def, FunLike.coe_sum, Finset.sum_apply]
        by_cases hk : k ∈ F_i m
        · simp only [hk, ↓reduceIte]
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          by_cases hs_in : s ∈ Ioc (τ m l : ℝ) (τ m (l + 1) : ℝ)
          · simp only [Set.indicator_of_mem hs_in, FunLike.coe_sum, Finset.sum_apply,
              ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
              orthonormal_iff_ite.mp eℓ2.orthonormal, smul_eq_mul,
              ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', hk, ↓reduceIte,
              Ψ_i, ContinuousLinearMap.comp_apply, rdCoordEmbed_eℓ2]
          · simp [Set.indicator_of_notMem hs_in]
        · simp only [hk, ↓reduceIte]
          refine Finset.sum_eq_zero fun l _ ↦ ?_
          by_cases hs_in : s ∈ Ioc (τ m l : ℝ) (τ m (l + 1) : ℝ)
          · simp only [Set.indicator_of_mem hs_in, FunLike.coe_sum, Finset.sum_apply,
              ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
              orthonormal_iff_ite.mp eℓ2.orthonormal, smul_eq_mul,
              ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', hk, ↓reduceIte]
          · simp [Set.indicator_of_notMem hs_in]
      have hL_eq : ∀ i' : Fin r,
          (∑' k : ℕ, ‖(Φ₂ s.toNNReal ω -
              hsStepApprox (rdSineBasis r hr) (F m) (τ m) (Ψ m) (n m) s ω)
            (rdSineBasis r hr (rdIndexEquiv r hr (i', k)))‖ ^ 2) =
          if i' = i then
            ∑' k : ℕ, ‖(Φ₁ s.toNNReal ω - hsStepApprox eℓ2 (F_i m) (τ m) (Ψ_i m) (n m) s ω)
              (eℓ2 k)‖ ^ 2
          else
            ∑' k : ℕ, ‖hsStepApprox (rdSineBasis r hr) (F_off m) (τ m) (Ψ m) (n m) s ω
              (rdSineBasis r hr (rdIndexEquiv r hr (i', k)))‖ ^ 2 := fun i' ↦ by
        by_cases hi' : i' = i
        · subst hi'; simp only [↓reduceIte]
          congr 1; ext k
          simp only [sub_apply, hΦ₂_pos s.toNNReal ω hs_pos,
            ContinuousLinearMap.comp_apply, rdCoordProj_rdSineBasis,
            (rdIndexEquiv r hr).symm_apply_apply, ↓reduceIte,
            hstep_eval (F m), hstep_i_eval k, hmem_Fi m k]
        · simp only [hi', ↓reduceIte]
          congr 1; ext k
          simp only [sub_apply, hΦ₂_pos s.toNNReal ω hs_pos,
            ContinuousLinearMap.comp_apply, rdCoordProj_rdSineBasis,
            (rdIndexEquiv r hr).symm_apply_apply, hi', ↓reduceIte, map_zero, zero_sub, norm_neg,
            hstep_eval (F m), hstep_eval (F_off m)]
          have hmem_off :
              rdIndexEquiv r hr (i', k) ∈ F_off m ↔ rdIndexEquiv r hr (i', k) ∈ F m := by
            simp [F_off, Finset.mem_filter, hi']
          simp [hmem_off]
      have hR_i : (∑' k : ℕ, ‖hsStepApprox (rdSineBasis r hr) (F_off m) (τ m) (Ψ m) (n m) s ω
          (rdSineBasis r hr (rdIndexEquiv r hr (i, k)))‖ ^ 2) = 0 := by
        have hz : ∀ k : ℕ, hsStepApprox (rdSineBasis r hr) (F_off m) (τ m) (Ψ m) (n m) s ω
            (rdSineBasis r hr (rdIndexEquiv r hr (i, k))) = 0 := fun k ↦ by
          rw [hstep_eval (F_off m)]
          have hnot : rdIndexEquiv r hr (i, k) ∉ F_off m := by simp [F_off, Finset.mem_filter]
          simp [hnot]
        simp_rw [hz]; simp
      simp_rw [hL_eq, tsum_fintype]
      have hsumR_fin : (∑ x : Fin r, ∑' k : ℕ,
          ‖hsStepApprox (rdSineBasis r hr) (F_off m) (τ m) (Ψ m) (n m) s ω
            (rdSineBasis r hr (rdIndexEquiv r hr (x, k)))‖ ^ 2) =
          ∑ x ∈ Finset.univ.erase i, ∑' k : ℕ,
            ‖hsStepApprox (rdSineBasis r hr) (F_off m) (τ m) (Ψ m) (n m) s ω
              (rdSineBasis r hr (rdIndexEquiv r hr (x, k)))‖ ^ 2 := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i), hR_i, zero_add]
      rw [hsumR_fin, ← Finset.add_sum_erase Finset.univ
        (fun x : Fin r ↦ if x = i then _ else _) (Finset.mem_univ i)]
      simp only [↓reduceIte]
      congr 1
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      simp [Finset.ne_of_mem_erase hx]
    have helem_congr : ∀ (m : ℕ) (ω : Ω),
        cylindricalElemIntegral (rdSineBasis r hr) (rdBrownianNat hr W)
            (fun l ↦ min (τ m l) u) (Ψ m) (F m) (n m) ω =
          cylindricalElemIntegral (rdSineBasis r hr) (rdBrownianNat hr W)
            (fun l ↦ min (τ m l) u) (Ψ' m) (F m) (n m) ω := fun m ω ↦ by
      simp only [cylindricalElemIntegral_apply]
      refine Finset.sum_congr rfl fun l hl ↦ ?_
      by_cases hle : τ m l ≤ u
      · refine Finset.sum_congr rfl fun n' _ ↦ ?_; simp [Ψ', hle]
      · have hgt : u < τ m l := lt_of_not_ge hle
        have hl1 : l + 1 ≤ n m := Finset.mem_range.mp hl
        have hl_mem : l ∈ Iic (n m) := (Finset.mem_range.mp hl).le
        have hgt1 : u ≤ τ m (l + 1) := hgt.le.trans (hτ m hl_mem hl1 (Nat.le_succ l))
        simp [min_eq_right hgt.le, min_eq_right hgt1]
    have helem_congr_i : ∀ (m : ℕ) (ω : Ω),
        cylindricalElemIntegral eℓ2 (W i) (fun l ↦ min (τ m l) u) (Ψ_i m) (F_i m) (n m) ω =
          cylindricalElemIntegral eℓ2 (W i) (fun l ↦ min (τ m l) u) (Ψ'_i m) (F_i m) (n m) ω :=
      fun m ω ↦ by
      simp only [cylindricalElemIntegral_apply]
      refine Finset.sum_congr rfl fun l hl ↦ ?_
      by_cases hle : τ m l ≤ u
      · refine Finset.sum_congr rfl fun k _ ↦ ?_; simp [Ψ_i, Ψ'_i, Ψ', hle]
      · have hgt : u < τ m l := lt_of_not_ge hle
        have hl1 : l + 1 ≤ n m := Finset.mem_range.mp hl
        have hl_mem : l ∈ Iic (n m) := (Finset.mem_range.mp hl).le
        have hgt1 : u ≤ τ m (l + 1) := hgt.le.trans (hτ m hl_mem hl1 (Nat.le_succ l))
        simp [min_eq_right hgt.le, min_eq_right hgt1]
    have helem_congr_off : ∀ (m : ℕ) (ω : Ω),
        cylindricalElemIntegral (rdSineBasis r hr) (rdBrownianNat hr W)
            (fun l ↦ min (τ m l) u) (Ψ m) (F_off m) (n m) ω =
          cylindricalElemIntegral (rdSineBasis r hr) (rdBrownianNat hr W)
            (fun l ↦ min (τ m l) u) (Ψ' m) (F_off m) (n m) ω := fun m ω ↦ by
      simp only [cylindricalElemIntegral_apply]
      refine Finset.sum_congr rfl fun l hl ↦ ?_
      by_cases hle : τ m l ≤ u
      · refine Finset.sum_congr rfl fun n' _ ↦ ?_; simp [Ψ', hle]
      · have hgt : u < τ m l := lt_of_not_ge hle
        have hl1 : l + 1 ≤ n m := Finset.mem_range.mp hl
        have hl_mem : l ∈ Iic (n m) := (Finset.mem_range.mp hl).le
        have hgt1 : u ≤ τ m (l + 1) := hgt.le.trans (hτ m hl_mem hl1 (Nat.le_succ l))
        simp [min_eq_right hgt.le, min_eq_right hgt1]
    have helem_split : ∀ m ω,
        cylindricalElemIntegral (rdSineBasis r hr) (rdBrownianNat hr W)
            (fun l ↦ min (τ m l) u) (Ψ m) (F m) (n m) ω =
          cylindricalElemIntegral eℓ2 (W i) (fun l ↦ min (τ m l) u) (Ψ_i m) (F_i m) (n m) ω +
          cylindricalElemIntegral (rdSineBasis r hr) (rdBrownianNat hr W)
            (fun l ↦ min (τ m l) u) (Ψ m) (F_off m) (n m) ω := fun m ω ↦ by
      simp only [cylindricalElemIntegral_apply, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [← Finset.sum_filter_add_sum_filter_not (F m)
        (fun n' ↦ ((rdIndexEquiv r hr).symm n').1 = i)]
      congr 1
      · simp only [F_i]
        rw [Finset.sum_image]
        · refine Finset.sum_congr rfl fun n' hn' ↦ ?_
          rw [Finset.mem_filter] at hn'
          have hpair : rdIndexEquiv r hr (i, ((rdIndexEquiv r hr).symm n').2) = n' := by
            rw [← hn'.2, Prod.eta, (rdIndexEquiv r hr).apply_symm_apply]
          simp only [rdBrownianNat, hn'.2, Ψ_i, ContinuousLinearMap.comp_apply, rdCoordEmbed_eℓ2,
            hpair]
        · intro a ha b hb hab
          rw [Finset.coe_filter] at ha hb
          exact (rdIndexEquiv r hr).symm.injective (Prod.ext (ha.2.trans hb.2.symm) hab)
    have hsplit_int : ∀ m,
        (∫ ω, (∫ s in Icc (0 : ℝ) u,
            (Φ₂ s.toNNReal ω - hsStepApprox (rdSineBasis r hr) (F m) (τ m) (Ψ m) (n m) s ω
              ).hilbertSchmidtNorm ^ 2) ∂P) =
          (∫ ω, (∫ s in Icc (0 : ℝ) u,
            (Φ₁ s.toNNReal ω - hsStepApprox eℓ2 (F_i m) (τ m) (Ψ_i m) (n m) s ω
              ).hilbertSchmidtNorm ^ 2) ∂P) +
          (∫ ω, (∫ s in Icc (0 : ℝ) u,
            (hsStepApprox (rdSineBasis r hr) (F_off m) (τ m) (Ψ m) (n m) s ω
              ).hilbertSchmidtNorm ^ 2) ∂P) := fun m ↦ by
      have hi1 := integrable_hs_sub_stepApprox eℓ2 hu hJ.isStronglyProgressiveOn
        (fun s hs ω ↦ hJ.isHilbertSchmidt hs ω) hJ.ae_integrableOn_hilbertSchmidtNorm_sq
        hJ.integrable_integral_hilbertSchmidtNorm_sq (hτ m) (hΨ_im m) (hΨ_i2 m)
      have hi2 : Integrable (fun ω ↦ ∫ s in Icc (0 : ℝ) u,
          (hsStepApprox (rdSineBasis r hr) (F_off m) (τ m) (Ψ m) (n m) s ω
            ).hilbertSchmidtNorm ^ 2) P := by
        simpa using integrable_hsStepApprox_sub_sq (ℱ := ℱ) (P := P) (rdSineBasis r hr) u
          (n₂ := 0) (τ₂ := fun _ ↦ 0) (hτ m) monotoneOn_const
          (Ψ₁ := Ψ m) (Ψ₂ := 0) (F₁ := F_off m) (F₂ := ∅)
          (fun l hl n' hn' ↦ hΨm m l hl n' (Finset.filter_subset _ _ hn'))
          (fun l hl n' hn' ↦ hΨ₂ m l hl n' (Finset.filter_subset _ _ hn'))
          (fun _ _ _ h ↦ absurd h (Finset.notMem_empty _))
          (fun _ _ _ h ↦ absurd h (Finset.notMem_empty _))
      rw [← integral_add hi1.2 hi2]
      refine integral_congr_ae ?_
      filter_upwards [hi1.1] with ω hω₁
      have hω₂ : IntegrableOn (fun s : ℝ ↦
          (hsStepApprox (rdSineBasis r hr) (F_off m) (τ m) (Ψ m) (n m) s ω
            ).hilbertSchmidtNorm ^ 2) (Icc (0 : ℝ) u) :=
        integrableOn_hilbertSchmidtNorm_sq_hsStepApprox (rdSineBasis r hr) (F_off m) (τ m) (Ψ m)
          (n m) u ω
      rw [← integral_add hω₁ hω₂]
      refine setIntegral_congr_ae measurableSet_Icc ?_
      filter_upwards [(ae_iff (p := fun s : ℝ ↦ s ≠ 0)).mpr (by simp)] with s hs0 hsIcc
      exact hstep_split m s ω (lt_of_le_of_ne hsIcc.1 (Ne.symm (by simpa using hs0))) hsIcc.2
    have hlim_i : Tendsto (fun m ↦ ∫ ω, (∫ s in Icc (0 : ℝ) u,
        (Φ₁ s.toNNReal ω - hsStepApprox eℓ2 (F_i m) (τ m) (Ψ_i m) (n m) s ω
          ).hilbertSchmidtNorm ^ 2) ∂P) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
        (fun m ↦ integral_nonneg fun ω ↦ setIntegral_nonneg measurableSet_Icc fun _ _ ↦ sq_nonneg _)
        (fun m ↦ by
          rw [hsplit_int m]
          exact le_add_of_nonneg_right (integral_nonneg fun ω ↦
            setIntegral_nonneg measurableSet_Icc fun _ _ ↦ sq_nonneg _))
    have hlim_off : Tendsto (fun m ↦ ∫ ω, (∫ s in Icc (0 : ℝ) u,
        (hsStepApprox (rdSineBasis r hr) (F_off m) (τ m) (Ψ m) (n m) s ω
          ).hilbertSchmidtNorm ^ 2) ∂P) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
        (fun m ↦ integral_nonneg fun ω ↦ setIntegral_nonneg measurableSet_Icc fun _ _ ↦ sq_nonneg _)
        (fun m ↦ by
          rw [hsplit_int m]
          exact le_add_of_nonneg_left (integral_nonneg fun ω ↦
            setIntegral_nonneg measurableSet_Icc fun _ _ ↦ sq_nonneg _))
    have helem_i_lim := hJ.tendsto_elemIntegral hu hτ hΨ_im hΨ_i2 hlim_i
    have helem_off_eq : ∀ m, (∫ ω, ‖cylindricalElemIntegral (rdSineBasis r hr) (rdBrownianNat hr W)
          (fun l ↦ min (τ m l) u) (Ψ m) (F_off m) (n m) ω‖ ^ 2 ∂P) =
        ∫ ω, (∫ s in Icc (0 : ℝ) u,
          (hsStepApprox (rdSineBasis r hr) (F_off m) (τ m) (Ψ m) (n m) s ω
            ).hilbertSchmidtNorm ^ 2) ∂P := fun m ↦ by
      have hzero := hW_nat.isCylindricalPreBrownian.integral_norm_sub_sq_cylindricalElemIntegral
        (rdSineBasis r hr) u (n₂ := 0) (τ₂ := fun _ ↦ 0) (hτ m) monotoneOn_const
        (Ψ₁ := Ψ m) (Ψ₂ := 0) (F₁ := F_off m) (F₂ := ∅)
        (fun l hl n' hn' ↦ hΨm m l hl n' (Finset.filter_subset _ _ hn'))
        (fun l hl n' hn' ↦ hΨ₂ m l hl n' (Finset.filter_subset _ _ hn'))
        (fun _ _ _ h ↦ absurd h (Finset.notMem_empty _))
        (fun _ _ _ h ↦ absurd h (Finset.notMem_empty _))
      simpa only [cylindricalElemIntegral_empty, Pi.zero_apply, sub_zero,
        hsStepApprox_zero_integrand] using hzero
    simp_rw [← helem_off_eq] at hlim_off
    have htri : ∀ m ω,
        ‖cylindricalElemIntegral (rdSineBasis r hr) (rdBrownianNat hr W)
            (fun l ↦ min (τ m l) u) (Ψ m) (F m) (n m) ω - J u ω‖ ^ 2 ≤
          2 * ‖cylindricalElemIntegral eℓ2 (W i) (fun l ↦ min (τ m l) u) (Ψ_i m) (F_i m) (n m) ω -
            J u ω‖ ^ 2 +
          2 * ‖cylindricalElemIntegral (rdSineBasis r hr) (rdBrownianNat hr W)
            (fun l ↦ min (τ m l) u) (Ψ m) (F_off m) (n m) ω‖ ^ 2 := fun m ω ↦ by
      rw [helem_split m ω, show (cylindricalElemIntegral eℓ2 (W i) (fun l ↦ min (τ m l) u)
          (Ψ_i m) (F_i m) (n m) ω + cylindricalElemIntegral (rdSineBasis r hr) (rdBrownianNat hr W)
          (fun l ↦ min (τ m l) u) (Ψ m) (F_off m) (n m) ω) - J u ω =
          (cylindricalElemIntegral eℓ2 (W i) (fun l ↦ min (τ m l) u) (Ψ_i m) (F_i m) (n m) ω -
            J u ω) +
          cylindricalElemIntegral (rdSineBasis r hr) (rdBrownianNat hr W)
            (fun l ↦ min (τ m l) u) (Ψ m) (F_off m) (n m) ω by abel]
      have h1 := norm_add_le
        (cylindricalElemIntegral eℓ2 (W i) (fun l ↦ min (τ m l) u) (Ψ_i m) (F_i m) (n m) ω -
          J u ω)
        (cylindricalElemIntegral (rdSineBasis r hr) (rdBrownianNat hr W)
          (fun l ↦ min (τ m l) u) (Ψ m) (F_off m) (n m) ω)
      have hn1 : 0 ≤ ‖cylindricalElemIntegral eℓ2 (W i) (fun l ↦ min (τ m l) u) (Ψ_i m) (F_i m)
          (n m) ω - J u ω‖ := norm_nonneg _
      have hn2 : 0 ≤ ‖cylindricalElemIntegral (rdSineBasis r hr) (rdBrownianNat hr W)
          (fun l ↦ min (τ m l) u) (Ψ m) (F_off m) (n m) ω‖ := norm_nonneg _
      nlinarith [norm_nonneg (cylindricalElemIntegral eℓ2 (W i) (fun l ↦ min (τ m l) u)
          (Ψ_i m) (F_i m) (n m) ω - J u ω +
          cylindricalElemIntegral (rdSineBasis r hr) (rdBrownianNat hr W)
            (fun l ↦ min (τ m l) u) (Ψ m) (F_off m) (n m) ω),
        sq_nonneg (‖cylindricalElemIntegral eℓ2 (W i) (fun l ↦ min (τ m l) u)
          (Ψ_i m) (F_i m) (n m) ω - J u ω‖ -
        ‖cylindricalElemIntegral (rdSineBasis r hr) (rdBrownianNat hr W)
          (fun l ↦ min (τ m l) u) (Ψ m) (F_off m) (n m) ω‖)]
    have hsum_lim : Tendsto (fun m ↦ 2 * (∫ ω, ‖cylindricalElemIntegral eℓ2 (W i)
          (fun l ↦ min (τ m l) u) (Ψ_i m) (F_i m) (n m) ω - J u ω‖ ^ 2 ∂P) +
        2 * (∫ ω, ‖cylindricalElemIntegral (rdSineBasis r hr) (rdBrownianNat hr W)
          (fun l ↦ min (τ m l) u) (Ψ m) (F_off m) (n m) ω‖ ^ 2 ∂P)) atTop (𝓝 0) := by
      simpa using (helem_i_lim.const_mul 2).add (hlim_off.const_mul 2)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum_lim
      (fun m ↦ integral_nonneg fun ω ↦ sq_nonneg _) (fun m ↦ ?_)
    have hτ_min : MonotoneOn (fun l ↦ min (τ m l) u) (Iic (n m)) :=
      fun a ha b hb hab ↦ min_le_min_right u (hτ m ha hb hab)
    have hmem_i : MemLp (fun ω ↦ cylindricalElemIntegral eℓ2 (W i) (fun l ↦ min (τ m l) u)
        (Ψ_i m) (F_i m) (n m) ω - J u ω) 2 P := by
      simp_rw [helem_congr_i m]
      exact ((hW.isCylindricalPreBrownian.comp_injective
        (fun _ _ h ↦ (Prod.mk.inj h).2)).memLp_cylindricalElemIntegral eℓ2 hτ_min
        (hΨ'_im m) (hΨ'_i2 m)).sub (hJ.hasContinuousSupMoment.memLp_eval hu)
    have hmem_off : MemLp (cylindricalElemIntegral (rdSineBasis r hr) (rdBrownianNat hr W)
        (fun l ↦ min (τ m l) u) (Ψ m) (F_off m) (n m)) 2 P := by
      have hceq : cylindricalElemIntegral (rdSineBasis r hr) (rdBrownianNat hr W)
          (fun l ↦ min (τ m l) u) (Ψ m) (F_off m) (n m) =
          cylindricalElemIntegral (rdSineBasis r hr) (rdBrownianNat hr W)
            (fun l ↦ min (τ m l) u) (Ψ' m) (F_off m) (n m) := funext (helem_congr_off m)
      rw [hceq]
      exact hW_nat.isCylindricalPreBrownian.memLp_cylindricalElemIntegral (rdSineBasis r hr) hτ_min
        (fun l hl n' hn' ↦ hΨ'm m l hl n' (Finset.filter_subset _ _ hn'))
        (fun l hl n' hn' ↦ hΨ'2 m l hl n' (Finset.filter_subset _ _ hn'))
    have hint_i : Integrable (fun ω ↦ 2 * ‖cylindricalElemIntegral eℓ2 (W i)
          (fun l ↦ min (τ m l) u) (Ψ_i m) (F_i m) (n m) ω - J u ω‖ ^ 2) P := by
      simpa only [Real.norm_eq_abs, sq_abs] using hmem_i.integrable_sq.const_mul 2
    have hint_off : Integrable (fun ω ↦ 2 * ‖cylindricalElemIntegral (rdSineBasis r hr)
          (rdBrownianNat hr W) (fun l ↦ min (τ m l) u) (Ψ m) (F_off m) (n m) ω‖ ^ 2) P := by
      simpa only [Real.norm_eq_abs, sq_abs] using hmem_off.integrable_sq.const_mul 2
    have hint_rhs : Integrable (fun ω ↦ 2 * ‖cylindricalElemIntegral eℓ2 (W i)
          (fun l ↦ min (τ m l) u) (Ψ_i m) (F_i m) (n m) ω - J u ω‖ ^ 2 +
        2 * ‖cylindricalElemIntegral (rdSineBasis r hr) (rdBrownianNat hr W)
          (fun l ↦ min (τ m l) u) (Ψ m) (F_off m) (n m) ω‖ ^ 2) P :=
      hint_i.add hint_off
    have hint_lhs : Integrable (fun ω ↦ ‖cylindricalElemIntegral (rdSineBasis r hr)
        (rdBrownianNat hr W) (fun l ↦ min (τ m l) u) (Ψ m) (F m) (n m) ω - J u ω‖ ^ 2) P := by
      have hceq : cylindricalElemIntegral (rdSineBasis r hr) (rdBrownianNat hr W)
          (fun l ↦ min (τ m l) u) (Ψ m) (F m) (n m) =
          cylindricalElemIntegral (rdSineBasis r hr) (rdBrownianNat hr W)
            (fun l ↦ min (τ m l) u) (Ψ' m) (F m) (n m) := funext (helem_congr m)
      rw [hceq]
      simpa only [Pi.sub_apply, Real.norm_eq_abs, sq_abs] using
        ((hW_nat.isCylindricalPreBrownian.memLp_cylindricalElemIntegral (rdSineBasis r hr)
          hτ_min (hΨ'm m) (hΨ'2 m)).sub (hJ.hasContinuousSupMoment.memLp_eval hu)).integrable_sq
    refine (integral_mono hint_lhs hint_rhs (htri m)).trans_eq ?_
    rw [integral_add hint_i hint_off, integral_const_mul, integral_const_mul]

/-- Lifting a reaction–diffusion mild stochastic convolution in `RDStateSpace r` along
`rdEmbedL2 r` produces a spectral `IsMildStochasticConv` in `RDL2Space r` driven by
`rdL2Diffusion gn` and `rdBrownianNat hr W`, requiring only `0 < r` and the almost-everywhere
multiplication representation of `rdL2Diffusion gn` on the lifted Dirichlet sine basis. -/
private theorem isMildStochasticConv_rdEmbedL2 {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {r : ℕ} (hr : 0 < r)
    {W : Fin r → ℕ → ℝ≥0 → Ω → ℝ}
    {gn : Fin r → ℝ → unitInterval → EuclideanSpace ℝ (Fin r) → ℝ}
    (hW : IsNormalCylindricalBrownian ℱ (fun p : Fin r × ℕ ↦ W p.1 p.2) P)
    {X G_proc Γ : ℝ≥0 → Ω → RDStateSpace r}
    (hD : ∀ (s : ℝ≥0) ω n, 0 < (s : ℝ) →
      (fun ξ : ℝ ↦ (rdL2Diffusion gn (s : ℝ) (rdEmbedL2 r (X s ω))
        (rdSineLiftedBasis r hr n) : ℝ → EuclideanSpace ℝ (Fin r)) ξ) =ᵐ[
          volume.restrict (Ioo (0 : ℝ) 1)]
        fun ξ : ℝ ↦ WithLp.toLp 2 fun j : Fin r ↦
          (G_proc s ω).ofLp j (Set.projIcc (0 : ℝ) 1 zero_le_one ξ) *
            (rdSineLiftedBasis r hr n).ofLp j (Set.projIcc (0 : ℝ) 1 zero_le_one ξ))
    (hΓ : IsReactionDiffusionMildConv ℱ P W 0 G_proc Γ) :
    IsMildStochasticConv ℱ P (rdBrownianNat hr W) (rdSineBasis r hr)
      (rdSineEigenvalue r hr) (rdSineLiftedBasis r hr) 0
      (fun s ω ↦ rdL2Diffusion gn (s : ℝ) (rdEmbedL2 r (X s ω)))
      (fun t ω ↦ rdEmbedL2 r (Γ t ω)) := by
  have hΓ' := isReactionDiffusionMildConv_iff.mp hΓ
  refine isMildStochasticConv_iff.mpr ⟨fun t ↦ (rdEmbedL2 r).continuous.comp_stronglyMeasurable
      (hΓ'.1 t), fun ω ↦ (rdEmbedL2 r).continuous.comp (hΓ'.2.1 ω),
    fun ω ↦ by simp [hΓ'.2.2.1 ω], fun t n ↦ ?_⟩
  obtain ⟨⟨i, k⟩, rfl⟩ := (rdIndexEquiv r hr).surjective n
  obtain ⟨J, hJ_ae, hJ_int⟩ := hΓ'.2.2.2 i t k
  refine ⟨J, ?_, ?_⟩
  · refine isCylindricalHSWienerIntegral_comp_coord hr hW i t (fun ω ↦ ?_) (fun s ω hs0 ↦ ?_)
      hJ_int
    · ext u
      simp [rdL2Diffusion_of_nonpos gn (by norm_num : ¬ (0 : ℝ) < (0 : ℝ))]
    · refine clm_eq_of_hilbertBasis (rdSineBasis r hr) fun m' ↦ ?_
      obtain ⟨⟨i', j⟩, rfl⟩ := (rdIndexEquiv r hr).surjective m'
      simp only [ContinuousLinearMap.comp_apply, rdCoordProj_rdSineBasis,
        (rdIndexEquiv r hr).symm_apply_apply, add_zero, rdSineEigenvalue_rdIndexEquiv hr i k]
      change (Real.exp (-dirichletEigenvalue k * ((t : ℝ) - (s : ℝ))) •
          innerSL ℝ (rdL2Diffusion gn (s : ℝ) (rdEmbedL2 r (X s ω))
            (rdSineLiftedBasis r hr (rdIndexEquiv r hr (i, k)))))
          (rdSineBasis r hr (rdIndexEquiv r hr (i', j))) =
        (Real.exp (-dirichletEigenvalue k * ((t : ℝ) - (s : ℝ))) •
          innerSL ℝ (rdSineCouplingVec (G_proc s ω) i k)) (if i' = i then eℓ2 j else 0)
      by_cases hi' : i' = i
      · rw [hi']; simp only [↓reduceIte, smul_apply, innerSL_apply_apply, smul_eq_mul]
        congr 1
        rw [inner_rdL2Space_rdSineBasis hr]
        have h_ae : (fun ξ : ℝ ↦
            ((rdL2Diffusion gn (s : ℝ) (rdEmbedL2 r (X s ω))
                (rdSineLiftedBasis r hr (rdIndexEquiv r hr (i, k))) :
              ℝ → EuclideanSpace ℝ (Fin r)) ξ).ofLp i * dirichletSineMode j (proj01 ξ)) =ᶠ[
              ae (volume.restrict (Ioo (0 : ℝ) 1))]
            fun ξ : ℝ ↦ (G_proc s ω).ofLp i (proj01 ξ) * dirichletSineMode k (proj01 ξ) *
              dirichletSineMode j (proj01 ξ) := by
          filter_upwards [hD s ω (rdIndexEquiv r hr (i, k)) hs0,
            ae_restrict_of_ae_restrict_of_subset Ioo_subset_Icc_self
              (rdEmbedL2_ae_eq r (rdSineLiftedBasis r hr (rdIndexEquiv r hr (i, k)))),
            ae_restrict_of_ae_restrict_of_subset Ioo_subset_Icc_self
              (rdSineBasis_ae_eq hr i k)] with ξ hDξ hL hB
          rw [← rdSineBasis_apply r hr] at hL
          have hL_pt := congrArg (fun v : EuclideanSpace ℝ (Fin r) ↦ v.ofLp i) (hL.symm.trans hB)
          rw [WithLp.ofLp_toLp, WithLp.ofLp_toLp] at hL_pt
          rw [hDξ, WithLp.ofLp_toLp]
          dsimp only [proj01]
          rw [hL_pt]
          simp
        change (∫ ξ in Ioo (0 : ℝ) 1,
          ((rdL2Diffusion gn (s : ℝ) (rdEmbedL2 r (X s ω))
              (rdSineLiftedBasis r hr (rdIndexEquiv r hr (i, k))) :
            ℝ → EuclideanSpace ℝ (Fin r)) ξ).ofLp i * dirichletSineMode j (proj01 ξ)) = _
        rw [integral_congr_ae h_ae]
        simp [inner_eℓ2, rdSineCouplingVec_apply, proj01]
      · simp only [hi', ↓reduceIte, smul_apply, innerSL_apply_apply, map_zero, smul_eq_mul]
        rw [inner_rdL2Space_rdSineBasis hr]
        have h_ae : (fun ξ : ℝ ↦
            ((rdL2Diffusion gn (s : ℝ) (rdEmbedL2 r (X s ω))
                (rdSineLiftedBasis r hr (rdIndexEquiv r hr (i, k))) :
              ℝ → EuclideanSpace ℝ (Fin r)) ξ).ofLp i' * dirichletSineMode j (proj01 ξ)) =ᶠ[
              ae (volume.restrict (Ioo (0 : ℝ) 1))] 0 := by
          filter_upwards [hD s ω (rdIndexEquiv r hr (i, k)) hs0,
            ae_restrict_of_ae_restrict_of_subset Ioo_subset_Icc_self
              (rdEmbedL2_ae_eq r (rdSineLiftedBasis r hr (rdIndexEquiv r hr (i, k)))),
            ae_restrict_of_ae_restrict_of_subset Ioo_subset_Icc_self
              (rdSineBasis_ae_eq hr i k)] with ξ hDξ hL hB
          rw [← rdSineBasis_apply r hr] at hL
          have hL_pt := congrArg (fun v : EuclideanSpace ℝ (Fin r) ↦ v.ofLp i') (hL.symm.trans hB)
          rw [WithLp.ofLp_toLp, WithLp.ofLp_toLp] at hL_pt
          rw [hDξ, WithLp.ofLp_toLp]
          change _ = 0
          dsimp only [proj01]
          simp [hL_pt, hi']
        change Real.exp _ * (∫ ξ in Ioo (0 : ℝ) 1,
          ((rdL2Diffusion gn (s : ℝ) (rdEmbedL2 r (X s ω))
              (rdSineLiftedBasis r hr (rdIndexEquiv r hr (i, k))) :
            ℝ → EuclideanSpace ℝ (Fin r)) ξ).ofLp i' * dirichletSineMode j (proj01 ξ)) = 0
        rw [integral_congr_ae h_ae]; simp
  · filter_upwards [hJ_ae] with ω hω
    rwa [inner_rdEmbedL2_rdSineBasis hr]

/-- Specialization of `isMildStochasticConv_rdEmbedL2` to reaction–diffusion coefficients
satisfying `IsDissipativePolyRDCoeffs`. -/
theorem isMildStochasticConv_rdEmbedL2_of_rdMildConv {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {r : ℕ}
    {W : Fin r → ℕ → ℝ≥0 → Ω → ℝ}
    {fn gn hn : Fin r → ℝ → unitInterval → EuclideanSpace ℝ (Fin r) → ℝ}
    {kn : Fin r → ℝ → unitInterval → ℝ → ℝ} {C₂ C₃ C₄ : ℝ} {m : ℕ} {C₅ : ℝ}
    (hdiss : IsDissipativePolyRDCoeffs fn gn hn kn C₂ C₃ C₄ m C₅)
    (hW : IsNormalCylindricalBrownian ℱ (fun p : Fin r × ℕ ↦ W p.1 p.2) P)
    {X G_proc Γ : ℝ≥0 → Ω → RDStateSpace r}
    (hG : ∀ (s : ℝ≥0) ω i ξ, 0 < (s : ℝ) →
      (G_proc s ω).ofLp i ξ = rdNemytskiiEval gn (s : ℝ) (X s ω) i ξ)
    (hΓ : IsReactionDiffusionMildConv ℱ P W 0 G_proc Γ) :
    IsMildStochasticConv ℱ P (rdBrownianNat (isDissipativePolyRDCoeffs_iff.mp hdiss).1 W)
      (rdSineBasis r (isDissipativePolyRDCoeffs_iff.mp hdiss).1)
      (rdSineEigenvalue r (isDissipativePolyRDCoeffs_iff.mp hdiss).1)
      (rdSineLiftedBasis r (isDissipativePolyRDCoeffs_iff.mp hdiss).1) 0
      (fun s ω ↦ rdL2Diffusion gn (s : ℝ) (rdEmbedL2 r (X s ω)))
      (fun t ω ↦ rdEmbedL2 r (Γ t ω)) := by
  have hr : 0 < r := (isDissipativePolyRDCoeffs_iff.mp hdiss).1
  refine isMildStochasticConv_rdEmbedL2 hr hW (fun s ω n hs0 ↦ ?_) hΓ
  filter_upwards [ae_restrict_of_ae_restrict_of_subset Ioo_subset_Icc_self
      (rdL2Diffusion_ae_eq hdiss hs0 (rdEmbedL2 r (X s ω)) (rdSineLiftedBasis r hr n)),
    ae_restrict_of_ae_restrict_of_subset Ioo_subset_Icc_self
      (rdEmbedL2_ae_eq r (X s ω))] with ξ hD hX
  rw [hD]
  refine congrArg (WithLp.toLp 2) (funext fun j ↦ ?_)
  rw [hX, ← rdNemytskiiEval_apply gn (s : ℝ) (X s ω) j,
    hG s ω j (Set.projIcc (0 : ℝ) 1 zero_le_one ξ) hs0]

private lemma integral_duhamel_dirichletSineMode {t : ℝ} (_ : 0 ≤ t) (k : ℕ)
    {G : ℝ → ℝ → ℝ}
    (hG_m : AEStronglyMeasurable (Function.uncurry G)
      ((volume.restrict (Ioo 0 t)).prod (volume.restrict (Ioo 0 1))))
    {g : ℝ → ℝ} (hg_int : IntegrableOn g (Ioo 0 t) volume)
    (hg_bd : ∀ᵐ s ∂(volume.restrict (Ioo 0 t)), ∀ η ∈ Ioo (0 : ℝ) 1, |G s η| ≤ g s) :
    IntegrableOn (fun ξ : ℝ ↦
        (∫ s in Ioo 0 t, ∫ η in Ioo (0 : ℝ) 1,
          dirichletHeatKernel (t - s) (proj01 ξ) (proj01 η) * G s η) *
        dirichletSineMode k (proj01 ξ)) (Ioo (0 : ℝ) 1) volume ∧
    (∫ ξ in Ioo (0 : ℝ) 1,
        (∫ s in Ioo 0 t, ∫ η in Ioo (0 : ℝ) 1,
          dirichletHeatKernel (t - s) (proj01 ξ) (proj01 η) * G s η) *
        dirichletSineMode k (proj01 ξ)) =
      ∫ s in Ioo 0 t, Real.exp (-dirichletEigenvalue k * (t - s)) *
        (∫ η in Ioo (0 : ℝ) 1, G s η * dirichletSineMode k (proj01 η)) := by
  let μξ : Measure ℝ := volume.restrict (Ioo (0 : ℝ) 1)
  let μs : Measure ℝ := volume.restrict (Ioo 0 t)
  let μη : Measure ℝ := volume.restrict (Ioo (0 : ℝ) 1)
  have : SFinite μξ := inferInstance
  have : SFinite μs := inferInstance
  have : SFinite μη := inferInstance
  let K : ℝ × (ℝ × ℝ) → ℝ := fun q ↦
    (if 0 < t - q.2.1 then dirichletHeatKernel (t - q.2.1) (proj01 q.1) (proj01 q.2.2) else 0) *
      G q.2.1 q.2.2 * dirichletSineMode k (proj01 q.1)
  have hK_meas : AEStronglyMeasurable K (μξ.prod (μs.prod μη)) := by
    have hk_m : Measurable (fun q : ℝ × (ℝ × ℝ) ↦
        if 0 < t - q.2.1 then dirichletHeatKernel (t - q.2.1) (proj01 q.1) (proj01 q.2.2) else 0) :=
      measurable_dirichletHeatKernel_pos.comp
        ((measurable_const.sub measurable_snd.fst).prodMk
          ((continuous_proj01.measurable.comp measurable_fst).prodMk
            (continuous_proj01.measurable.comp measurable_snd.snd)))
    have hg_m : AEStronglyMeasurable (fun q : ℝ × (ℝ × ℝ) ↦ G q.2.1 q.2.2)
        (μξ.prod (μs.prod μη)) := hG_m.comp_snd
    have hs_m : Measurable (fun q : ℝ × (ℝ × ℝ) ↦ dirichletSineMode k (proj01 q.1)) :=
      ((continuous_dirichletSineMode k).comp continuous_proj01).measurable.comp measurable_fst
    exact (hk_m.aestronglyMeasurable.mul hg_m).mul hs_m.aestronglyMeasurable
  have hμ_mem : ∀ᵐ p ∂(μs.prod μη), p.1 ∈ Ioo 0 t ∧ p.2 ∈ Ioo (0 : ℝ) 1 := by
    dsimp only [μs, μη]
    rw [Measure.prod_restrict]
    exact ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)
  have hg_prod_bd : ∀ᵐ p ∂(μs.prod μη),
      p.1 ∈ Ioo 0 t ∧ p.2 ∈ Ioo (0 : ℝ) 1 ∧ |G p.1 p.2| ≤ g p.1 := by
    have h1 : ∀ᵐ p ∂(μs.prod μη), ∀ η ∈ Ioo (0 : ℝ) 1, |G p.1 η| ≤ g p.1 :=
      Measure.quasiMeasurePreserving_fst.ae hg_bd
    filter_upwards [hμ_mem, h1] with p ⟨hs, hη⟩ hp
    exact ⟨hs, hη, hp p.2 hη⟩
  have hK_int : Integrable K (μξ.prod (μs.prod μη)) := by
    refine ⟨hK_meas, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm, lintegral_prod_symm _ hK_meas.aemeasurable.eNorm]
    have h_inner : ∀ᵐ p ∂(μs.prod μη),
        (∫⁻ ξ, ‖K (ξ, p)‖ₑ ∂μξ) ≤ ENNReal.ofReal (Real.sqrt 2 * g p.1) := by
      filter_upwards [hg_prod_bd] with p ⟨hs, _, hGp⟩
      have hts : 0 < t - p.1 := sub_pos.mpr hs.2
      have hnn_g : 0 ≤ Real.sqrt 2 * g p.1 :=
        mul_nonneg (Real.sqrt_nonneg 2) ((abs_nonneg _).trans hGp)
      have hker_int : ∫ ξ in Ioo (0 : ℝ) 1,
          dirichletHeatKernel (t - p.1) (proj01 ξ) (proj01 p.2) ≤ 1 := by
        have hsym : (fun ξ ↦ dirichletHeatKernel (t - p.1) (proj01 ξ) (proj01 p.2)) =
            fun ξ ↦ dirichletHeatKernel (t - p.1) (proj01 p.2) (proj01 ξ) := by
          ext ξ; exact dirichletHeatKernel_symm _ _ _
        rw [hsym]; exact integral_dirichletHeatKernel_le_one hts (proj01 p.2)
      have hk_cont : Continuous (fun ξ ↦
          dirichletHeatKernel (t - p.1) (proj01 ξ) (proj01 p.2) * (Real.sqrt 2 * g p.1)) :=
        (continuousOn_dirichletHeatKernel_Ioi.comp_continuous
          (continuous_const.prodMk (continuous_proj01.prodMk continuous_const))
          fun _ ↦ ⟨hts, mem_univ _⟩).mul continuous_const
      have hk_int : Integrable (fun ξ ↦
          dirichletHeatKernel (t - p.1) (proj01 ξ) (proj01 p.2) * (Real.sqrt 2 * g p.1)) μξ :=
        hk_cont.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
      have hle_pt : ∀ ξ, ‖K (ξ, p)‖ₑ ≤
          ENNReal.ofReal (dirichletHeatKernel (t - p.1) (proj01 ξ) (proj01 p.2) *
            (Real.sqrt 2 * g p.1)) := fun ξ ↦ by
        dsimp only [K]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hts h]
        rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_le_ofReal_iff
          (mul_nonneg (dirichletHeatKernel_nonneg hts _ _) hnn_g)]
        rw [abs_mul, abs_mul, abs_of_nonneg (dirichletHeatKernel_nonneg hts _ _)]
        have h1 := mul_le_mul hGp (abs_dirichletSineMode_le k (proj01 ξ)) (abs_nonneg _)
          ((abs_nonneg _).trans hGp)
        nlinarith [dirichletHeatKernel_nonneg hts (proj01 ξ) (proj01 p.2)]
      refine (lintegral_mono hle_pt).trans ?_
      rw [← ofReal_integral_eq_lintegral_ofReal hk_int (Eventually.of_forall fun ξ ↦
        mul_nonneg (dirichletHeatKernel_nonneg hts _ _) hnn_g)]
      refine ENNReal.ofReal_le_ofReal ?_
      change (∫ ξ in Ioo (0 : ℝ) 1,
        dirichletHeatKernel (t - p.1) (proj01 ξ) (proj01 p.2) * (Real.sqrt 2 * g p.1)) ≤ _
      rw [integral_mul_const]
      exact mul_le_of_le_one_left hnn_g hker_int
    have hg_prod : Integrable (fun p : ℝ × ℝ ↦ Real.sqrt 2 * g p.1) (μs.prod μη) := by
      simpa only [mul_one] using
        (hg_int.const_mul (Real.sqrt 2)).mul_prod
          (integrableOn_const (hs := by simp) (C := (1 : ℝ)))
    refine (lintegral_mono_ae h_inner).trans_lt ?_
    refine (lintegral_mono fun p ↦ ?_).trans_lt hg_prod.hasFiniteIntegral
    rw [Real.eNorm_eq_ofReal_abs]
    exact ENNReal.ofReal_le_ofReal (le_abs_self _)
  have hK_swap : Integrable (fun q : (ℝ × ℝ) × ℝ ↦ K (q.2, q.1)) ((μs.prod μη).prod μξ) :=
    hK_int.swap
  have hlhs_ae : (fun ξ : ℝ ↦ ∫ p, K (ξ, p) ∂(μs.prod μη)) =ᵐ[μξ] fun ξ ↦
      (∫ s in Ioo 0 t, ∫ η in Ioo (0 : ℝ) 1,
        dirichletHeatKernel (t - s) (proj01 ξ) (proj01 η) * G s η) *
        dirichletSineMode k (proj01 ξ) := by
    filter_upwards [hK_int.prod_right_ae] with ξ hξ
    calc ∫ p, K (ξ, p) ∂(μs.prod μη)
        = ∫ s, (∫ η, K (ξ, s, η) ∂μη) ∂μs := integral_prod _ hξ
      _ = ∫ s in Ioo 0 t, (∫ η in Ioo (0 : ℝ) 1,
            dirichletHeatKernel (t - s) (proj01 ξ) (proj01 η) * G s η) *
            dirichletSineMode k (proj01 ξ) := by
          refine setIntegral_congr_ae measurableSet_Ioo (Eventually.of_forall fun s hs ↦ ?_)
          have hts : 0 < t - s := sub_pos.mpr hs.2
          rw [← integral_mul_const]
          refine setIntegral_congr_ae measurableSet_Ioo (Eventually.of_forall fun η _ ↦ ?_)
          dsimp only [K]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hts h]
      _ = (∫ s in Ioo 0 t, ∫ η in Ioo (0 : ℝ) 1,
            dirichletHeatKernel (t - s) (proj01 ξ) (proj01 η) * G s η) *
            dirichletSineMode k (proj01 ξ) := integral_mul_const _ _
  have hint_du : IntegrableOn (fun ξ : ℝ ↦
      (∫ s in Ioo 0 t, ∫ η in Ioo (0 : ℝ) 1,
        dirichletHeatKernel (t - s) (proj01 ξ) (proj01 η) * G s η) *
        dirichletSineMode k (proj01 ξ)) (Ioo (0 : ℝ) 1) volume :=
    hK_int.integral_prod_left.congr hlhs_ae
  refine ⟨hint_du, ?_⟩
  rw [← integral_congr_ae hlhs_ae, integral_integral_swap hK_int]
  have hrhs_ae : (fun p : ℝ × ℝ ↦ ∫ ξ, K (ξ, p) ∂μξ) =ᵐ[μs.prod μη] fun p : ℝ × ℝ ↦
      Real.exp (-dirichletEigenvalue k * (t - p.1)) *
        (G p.1 p.2 * dirichletSineMode k (proj01 p.2)) := by
    filter_upwards [hμ_mem] with p ⟨hs, _⟩
    have hts : 0 < t - p.1 := sub_pos.mpr hs.2
    have hpt : (fun ξ ↦ K (ξ, p)) = fun ξ ↦
        G p.1 p.2 * (dirichletSineMode k (proj01 ξ) *
          dirichletHeatKernel (t - p.1) (proj01 ξ) (proj01 p.2)) := by
      ext ξ; dsimp only [K]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hts h]; ring
    rw [hpt, integral_const_mul]
    dsimp only [μξ]
    rw [show (fun ξ : ℝ ↦ dirichletSineMode k (proj01 ξ) *
        dirichletHeatKernel (t - p.1) (proj01 ξ) (proj01 p.2)) =
        fun ξ : ℝ ↦ dirichletSineMode k (Set.projIcc 0 1 zero_le_one ξ) *
          dirichletHeatKernel (t - p.1) (Set.projIcc 0 1 zero_le_one ξ) (proj01 p.2) from rfl]
    rw [integral_dirichletSineMode_mul_heatKernel k hts (proj01 p.2)]
    ring
  rw [integral_congr_ae hrhs_ae]
  have hrhs_int : Integrable (fun p : ℝ × ℝ ↦
      Real.exp (-dirichletEigenvalue k * (t - p.1)) *
        (G p.1 p.2 * dirichletSineMode k (proj01 p.2))) (μs.prod μη) :=
    hK_swap.integral_prod_left.congr hrhs_ae
  rw [integral_prod _ hrhs_int]
  refine integral_congr_ae (Eventually.of_forall fun s ↦ ?_)
  dsimp only [μη]
  exact integral_const_mul _ _

/-- Lifting a reaction–diffusion feedback mild solution `(X, fb)` along `rdEmbedL2 r` yields
a spectral `IsFeedbackBurgersMildSolution` on `RDL2Space r`. -/
theorem isFeedbackBurgersMildSolution_rdEmbedL2 {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {r : ℕ}
    {W : Fin r → ℕ → ℝ≥0 → Ω → ℝ}
    {fn gn hn : Fin r → ℝ → unitInterval → EuclideanSpace ℝ (Fin r) → ℝ}
    {kn : Fin r → ℝ → unitInterval → ℝ → ℝ} {C₂ C₃ C₄ : ℝ} {m : ℕ} {C₅ L : ℝ}
    (hdiss : IsDissipativePolyRDCoeffs fn gn hn kn C₂ C₃ C₄ m C₅)
    (hlip : IsGloballyLipschitzRDCoeffs fn gn L)
    {fb : ℝ≥0 → Ω → RDStateSpace r}
    (hfb_meas : ∀ (t : ℝ≥0) ω, AEStronglyMeasurable (fun s : ℝ ↦ fb s.toNNReal ω)
      (volume.restrict (Ioo 0 (t : ℝ))))
    (hfb_int : ∀ (t : ℝ≥0) ω, IntegrableOn (fun s : ℝ ↦ ‖fb s.toNNReal ω‖)
      (Ioo 0 (t : ℝ)) volume)
    {x₀ : RDStateSpace r} {X : ℝ≥0 → Ω → RDStateSpace r}
    (hX : IsReactionDiffusionFeedbackSolution ℱ P W fn gn fb x₀ X) :
    let hr := (isDissipativePolyRDCoeffs_iff.mp hdiss).1
    IsFeedbackBurgersMildSolution ℱ P (rdBrownianNat hr W) (rdSineBasis r hr)
      (rdSineEigenvalue r hr) (hasSpectralSummabilityGap_rdSineEigenvalue r hr).nonneg_at
      (rdSineLiftedBasis r hr) (1 / 2) (rdL2Drift fn) 0 (rdL2Diffusion gn)
      (fun s ω ↦ rdEmbedL2 r (fb s ω)) (rdEmbedL2 r x₀) (fun t ω ↦ rdEmbedL2 r (X t ω)) := by
  have hd := isDissipativePolyRDCoeffs_iff.mp hdiss
  have hl := isGloballyLipschitzRDCoeffs_iff.mp hlip
  have hr : 0 < r := hd.1
  have hev := (hasSpectralSummabilityGap_rdSineEigenvalue r hr).nonneg_at
  have hX' := isReactionDiffusionFeedbackSolution_iff.mp hX
  obtain ⟨G_proc, Γ, hG, hΓ, hmild⟩ := hX'.2.2.2.2.2.2
  have hconv := isMildStochasticConv_rdEmbedL2_of_rdMildConv hdiss hX'.1 hG hΓ
  refine isFeedbackBurgersMildSolution_iff.mpr
    ⟨isNormalCylindricalBrownian_rdBrownianNat hr hX'.1,
      fun t ↦ (rdEmbedL2 r).continuous.comp_stronglyMeasurable (hX'.2.1 t),
      hX'.2.2.1, fun t ω ↦ rdEmbedL2 r (Γ t ω), hconv, fun t ↦ ?_⟩
  filter_upwards [hmild t] with ω hω
  have hburg : burgersConvOp (rdSineBasis r hr) (rdSineEigenvalue r hr) hev (1 / 2) 0
      (fun s ↦ (0 : ℝ → RDL2Space r → RDL2Space r) s (rdEmbedL2 r (X s.toNNReal ω))) (t : ℝ) =
      0 := by
    convert burgersConvOp_zero_fun (rdSineBasis r hr) (rdSineEigenvalue r hr) hev (1 / 2) 0 (t : ℝ)
  rw [hburg, add_zero]
  obtain ⟨B, hB⟩ := hX'.2.2.2.2.2.1 ω t
  have hB0 : 0 ≤ B := (norm_nonneg (X 0 ω)).trans (hB 0 bot_le)
  have hX_meas : AEStronglyMeasurable (fun s : ℝ ↦ X s.toNNReal ω)
      (volume.restrict (Ioo 0 (t : ℝ))) := by
    have hcont : ContinuousOn (fun s : ℝ ↦ X s.toNNReal ω) (Ioo 0 (t : ℝ)) :=
      (hX'.2.2.2.1 ω).comp continuous_real_toNNReal.continuousOn
        fun s hs ↦ by simpa [Real.coe_toNNReal s hs.1.le] using hs.1
    exact hcont.aestronglyMeasurable measurableSet_Ioo
  have : SecondCountableTopology (RDL2Space r) :=
    secondCountableTopology_of_hilbertBasis (rdSineBasis r hr)
  let _ : MeasurableSpace (RDL2Space r) := borel (RDL2Space r)
  have _ : BorelSpace (RDL2Space r) := ⟨rfl⟩
  have hS_meas : AEStronglyMeasurable (fun s : ℝ ↦
      (rdSineBasis r hr).spectralSemigroupOp (rdSineEigenvalue r hr) hev ((t : ℝ) - s)
        (rdL2Drift fn s (rdEmbedL2 r (X s.toNNReal ω)) + rdEmbedL2 r (fb s.toNNReal ω)))
      (volume.restrict (Ioo 0 (t : ℝ))) := by
    have hdrift_m : AEStronglyMeasurable
        (fun s : ℝ ↦ rdL2Drift fn s (rdEmbedL2 r (X s.toNNReal ω)))
        (volume.restrict (Ioo 0 (t : ℝ))) :=
      (measurable_uncurry_rdL2Drift hdiss hlip).comp_aemeasurable
        (aemeasurable_id.prodMk ((rdEmbedL2 r).continuous.measurable.comp_aemeasurable
          hX_meas.aemeasurable)) |>.aestronglyMeasurable
    have hfb_m := (rdEmbedL2 r).continuous.comp_aestronglyMeasurable (hfb_meas t ω)
    have hsum_m := hdrift_m.add hfb_m
    refine (aestronglyMeasurable_iff_aemeasurable.mpr ?_)
    have hmeas_b : ∀ n : ℕ, AEMeasurable (fun s : ℝ ↦
        ⟪(rdSineBasis r hr).spectralSemigroupOp (rdSineEigenvalue r hr) hev ((t : ℝ) - s)
          (rdL2Drift fn s (rdEmbedL2 r (X s.toNNReal ω)) + rdEmbedL2 r (fb s.toNNReal ω)),
          rdSineBasis r hr n⟫_ℝ) (volume.restrict (Ioo 0 (t : ℝ))) := fun n ↦ by
      have heq : (fun s : ℝ ↦ ⟪(rdSineBasis r hr).spectralSemigroupOp (rdSineEigenvalue r hr) hev
            ((t : ℝ) - s) (rdL2Drift fn s (rdEmbedL2 r (X s.toNNReal ω)) +
              rdEmbedL2 r (fb s.toNNReal ω)), rdSineBasis r hr n⟫_ℝ) =
          fun s : ℝ ↦ Real.exp (-rdSineEigenvalue r hr n * max ((t : ℝ) - s) 0) *
            ⟪rdSineBasis r hr n, rdL2Drift fn s (rdEmbedL2 r (X s.toNNReal ω)) +
              rdEmbedL2 r (fb s.toNNReal ω)⟫_ℝ := by
        ext s
        conv_lhs => rw [real_inner_comm]
        rw [← (rdSineBasis r hr).repr_apply_apply,
          (rdSineBasis r hr).repr_spectralSemigroupOp, (rdSineBasis r hr).repr_apply_apply]
      rw [heq]
      refine ((measurable_const.mul ((measurable_const.sub measurable_id).max measurable_const)).exp
        ).aemeasurable.mul ?_
      simpa only [innerSL_apply_apply, Pi.add_apply] using
        ((innerSL ℝ (rdSineBasis r hr n)).continuous.comp_aestronglyMeasurable hsum_m).aemeasurable
    let S : ℕ → ℝ → RDL2Space r := fun N s ↦
      ∑ n ∈ Finset.range N,
        ⟪(rdSineBasis r hr).spectralSemigroupOp (rdSineEigenvalue r hr) hev ((t : ℝ) - s)
          (rdL2Drift fn s (rdEmbedL2 r (X s.toNNReal ω)) + rdEmbedL2 r (fb s.toNNReal ω)),
          rdSineBasis r hr n⟫_ℝ • rdSineBasis r hr n
    have hS_am : ∀ N, AEMeasurable (S N) (volume.restrict (Ioo 0 (t : ℝ))) := fun N ↦
      Finset.aemeasurable_fun_sum (Finset.range N) fun n _ ↦
        (hmeas_b n).smul aemeasurable_const
    refine aemeasurable_of_tendsto_metrizable_ae atTop hS_am (Eventually.of_forall fun s ↦ ?_)
    refine ((rdSineBasis r hr).hasSum_repr _).tendsto_sum_nat.congr fun N ↦
      Finset.sum_congr rfl fun n _ ↦ ?_
    rw [(rdSineBasis r hr).repr_apply_apply, real_inner_comm]
  have ⟨M_b, hMb_pos, hMb⟩ := hasLinearGrowth_rdL2Drift hdiss hlip
  have hS_int : IntegrableOn (fun s : ℝ ↦
      (rdSineBasis r hr).spectralSemigroupOp (rdSineEigenvalue r hr) hev ((t : ℝ) - s)
        (rdL2Drift fn s (rdEmbedL2 r (X s.toNNReal ω)) + rdEmbedL2 r (fb s.toNNReal ω)))
      (Ioo 0 (t : ℝ)) volume := by
    have hdom : IntegrableOn (fun s : ℝ ↦ M_b * (1 + B) + ‖fb s.toNNReal ω‖)
        (Ioo 0 (t : ℝ)) volume :=
      (integrableOn_const (hs := by simp)).add (hfb_int t ω)
    refine hdom.mono' hS_meas ?_
    rw [ae_restrict_iff' measurableSet_Ioo]
    refine Eventually.of_forall fun s hs ↦ ?_
    have h1 := ((rdSineBasis r hr).spectralSemigroupOp (rdSineEigenvalue r hr) hev
      ((t : ℝ) - s)).le_opNorm
      (rdL2Drift fn s (rdEmbedL2 r (X s.toNNReal ω)) + rdEmbedL2 r (fb s.toNNReal ω))
    have h2 := ((rdSineBasis r hr).norm_spectralSemigroupOp_le_one (rdSineEigenvalue r hr) hev
      ((t : ℝ) - s))
    have h3 : ‖rdL2Drift fn s (rdEmbedL2 r (X s.toNNReal ω))‖ ≤ M_b * (1 + B) := by
      have hlg := (hasLinearGrowth_iff.mp hMb).2 s hs.1 (rdEmbedL2 r (X s.toNNReal ω))
      have hX_bd : ‖rdEmbedL2 r (X s.toNNReal ω)‖ ≤ B :=
        (norm_rdEmbedL2_apply_le (X s.toNNReal ω)).trans
          (hB s.toNNReal (Real.toNNReal_le_iff_le_coe.mpr hs.2.le))
      exact hlg.trans (mul_le_mul_of_nonneg_left (by linarith) hMb_pos.le)
    have h4 : ‖rdEmbedL2 r (fb s.toNNReal ω)‖ ≤ ‖fb s.toNNReal ω‖ :=
      norm_rdEmbedL2_apply_le (fb s.toNNReal ω)
    have h12 := h1.trans (mul_le_mul_of_nonneg_right h2 (norm_nonneg _))
    rw [one_mul] at h12
    exact h12.trans ((norm_add_le _ _).trans (add_le_add h3 h4))
  apply (rdSineBasis r hr).repr.injective; ext n
  obtain ⟨⟨i, k⟩, rfl⟩ := (rdIndexEquiv r hr).surjective n
  simp only [(rdSineBasis r hr).repr_apply_apply]
  conv_lhs => rw [real_inner_comm]
  conv_rhs => rw [real_inner_comm, inner_add_left, inner_add_left]
  rw [inner_rdEmbedL2_rdSineBasis hr, ← rdEmbedL2_rdHeatSemigroupMap_eq hr (NNReal.coe_nonneg t) x₀,
    inner_rdEmbedL2_rdSineBasis hr, inner_rdEmbedL2_rdSineBasis hr]
  have hcomm := (innerSL ℝ (rdSineBasis r hr (rdIndexEquiv r hr (i, k)))).integral_comp_comm hS_int
  simp only [innerSL_apply_apply] at hcomm
  have hcomm' : (∫ s in Ioo (0 : ℝ) (t : ℝ),
      ⟪((rdSineBasis r hr).spectralSemigroupOp (rdSineEigenvalue r hr) hev ((t : ℝ) - s))
          (rdL2Drift fn s (rdEmbedL2 r (X s.toNNReal ω)) + rdEmbedL2 r (fb s.toNNReal ω)),
        rdSineBasis r hr (rdIndexEquiv r hr (i, k))⟫_ℝ) =
      ⟪∫ s in Ioo (0 : ℝ) (t : ℝ),
          ((rdSineBasis r hr).spectralSemigroupOp (rdSineEigenvalue r hr) hev ((t : ℝ) - s))
            (rdL2Drift fn s (rdEmbedL2 r (X s.toNNReal ω)) + rdEmbedL2 r (fb s.toNNReal ω)),
        rdSineBasis r hr (rdIndexEquiv r hr (i, k))⟫_ℝ := by
    have hswap : ∀ s : ℝ,
        ⟪rdSineBasis r hr (rdIndexEquiv r hr (i, k)),
          ((rdSineBasis r hr).spectralSemigroupOp (rdSineEigenvalue r hr) hev ((t : ℝ) - s))
            (rdL2Drift fn s (rdEmbedL2 r (X s.toNNReal ω)) + rdEmbedL2 r (fb s.toNNReal ω))⟫_ℝ =
        ⟪((rdSineBasis r hr).spectralSemigroupOp (rdSineEigenvalue r hr) hev ((t : ℝ) - s))
            (rdL2Drift fn s (rdEmbedL2 r (X s.toNNReal ω)) + rdEmbedL2 r (fb s.toNNReal ω)),
          rdSineBasis r hr (rdIndexEquiv r hr (i, k))⟫_ℝ := fun _ ↦ real_inner_comm _ _
    simp_rw [hswap] at hcomm
    exact hcomm.trans (real_inner_comm _ _)
  rw [← hcomm']
  have hlin : (fun ξ : ℝ ↦ (X t ω).ofLp i (proj01 ξ) * dirichletSineMode k (proj01 ξ)) =
      fun ξ : ℝ ↦ rdHeatSemigroup r (t : ℝ) x₀ i (proj01 ξ) * dirichletSineMode k (proj01 ξ) +
        (∫ s in Ioo (0 : ℝ) (t : ℝ), ∫ η in Ioo (0 : ℝ) 1,
          dirichletHeatKernel ((t : ℝ) - s) (proj01 ξ) (proj01 η) *
            (rdNemytskiiEval fn s (X s.toNNReal ω) i (proj01 η) +
              (fb s.toNNReal ω).ofLp i (proj01 η))) * dirichletSineMode k (proj01 ξ) +
        (Γ t ω).ofLp i (proj01 ξ) * dirichletSineMode k (proj01 ξ) := by
    ext ξ; rw [hω i (proj01 ξ)]; dsimp only [proj01]; ring
  change (∫ ξ in Ioo (0 : ℝ) 1, (X t ω).ofLp i (proj01 ξ) * dirichletSineMode k (proj01 ξ)) =
    (∫ ξ in Ioo (0 : ℝ) 1,
      (rdHeatSemigroupMap r (t : ℝ) x₀).ofLp i (proj01 ξ) * dirichletSineMode k (proj01 ξ)) + _ +
    (∫ ξ in Ioo (0 : ℝ) 1, (Γ t ω).ofLp i (proj01 ξ) * dirichletSineMode k (proj01 ξ))
  rw [hlin]
  have hint_heat : IntegrableOn (fun ξ : ℝ ↦ rdHeatSemigroup r (t : ℝ) x₀ i (proj01 ξ) *
      dirichletSineMode k (proj01 ξ)) (Ioo (0 : ℝ) 1) volume := by
    have hcont : Continuous (fun ξ : unitInterval ↦
        rdHeatSemigroup r (t : ℝ) x₀ i ξ * dirichletSineMode k ξ) :=
      (continuous_rdHeatSemigroup r (t : ℝ) x₀ i).mul (continuous_dirichletSineMode k)
    exact (hcont.comp continuous_proj01).continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hint_Γ : IntegrableOn (fun ξ : ℝ ↦ (Γ t ω).ofLp i (proj01 ξ) *
      dirichletSineMode k (proj01 ξ)) (Ioo (0 : ℝ) 1) volume := by
    have hcont : Continuous (fun ξ : unitInterval ↦
        (Γ t ω).ofLp i ξ * dirichletSineMode k ξ) :=
      ((Γ t ω).ofLp i).continuous.mul (continuous_dirichletSineMode k)
    exact (hcont.comp continuous_proj01).continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  let G_du : ℝ → ℝ → ℝ := fun s η ↦
    rdNemytskiiEval fn s (X s.toNNReal ω) i (proj01 η) + (fb s.toNNReal ω).ofLp i (proj01 η)
  have hG_m : AEStronglyMeasurable (Function.uncurry G_du)
      ((volume.restrict (Ioo 0 (t : ℝ))).prod (volume.restrict (Ioo 0 1))) := by
    have hev_m : AEStronglyMeasurable (fun q : ℝ × ℝ ↦
        WithLp.toLp 2 fun j : Fin r ↦ (X q.1.toNNReal ω).ofLp j (proj01 q.2))
        ((volume.restrict (Ioo 0 (t : ℝ))).prod (volume.restrict (Ioo 0 1))) := by
      refine (PiLp.continuous_toLp 2 (fun _ : Fin r ↦ ℝ)).comp_aestronglyMeasurable
        ((aemeasurable_pi_iff.mpr fun j ↦ ?_).aestronglyMeasurable)
      have h1 : AEStronglyMeasurable (fun q : ℝ × ℝ ↦ X q.1.toNNReal ω)
          ((volume.restrict (Ioo 0 (t : ℝ))).prod (volume.restrict (Ioo 0 1))) :=
        hX_meas.comp_fst
      have hcont_ev : Continuous (fun p : RDStateSpace r × unitInterval ↦ p.1.ofLp j p.2) :=
        continuous_eval.comp ((PiLp.continuous_apply 2 _ j).prodMap continuous_id)
      exact (hcont_ev.comp_aestronglyMeasurable (h1.prodMk
        (continuous_proj01.measurable.comp measurable_snd).aestronglyMeasurable)).aemeasurable
    have hf_m : AEStronglyMeasurable (fun q : ℝ × ℝ ↦
        rdNemytskiiEval fn q.1 (X q.1.toNNReal ω) i (proj01 q.2))
        ((volume.restrict (Ioo 0 (t : ℝ))).prod (volume.restrict (Ioo 0 1))) := by
      have heq : (fun q : ℝ × ℝ ↦ rdNemytskiiEval fn q.1 (X q.1.toNNReal ω) i (proj01 q.2)) =
          fun q ↦ fn i q.1 (proj01 q.2) (WithLp.toLp 2 fun j : Fin r ↦
            (X q.1.toNNReal ω).ofLp j (proj01 q.2)) := by
        ext q; rw [rdNemytskiiEval_apply]
      rw [heq]
      exact (measurable_fn_of_dissipative hdiss i).comp_aemeasurable
        (measurable_fst.aemeasurable.prodMk
          ((continuous_proj01.measurable.comp measurable_snd).aemeasurable.prodMk
            hev_m.aemeasurable)) |>.aestronglyMeasurable
    have hfb_m' : AEStronglyMeasurable (fun q : ℝ × ℝ ↦ (fb q.1.toNNReal ω).ofLp i (proj01 q.2))
        ((volume.restrict (Ioo 0 (t : ℝ))).prod (volume.restrict (Ioo 0 1))) := by
      have hcont_ev : Continuous (fun p : RDStateSpace r × unitInterval ↦ p.1.ofLp i p.2) :=
        continuous_eval.comp ((PiLp.continuous_apply 2 _ i).prodMap continuous_id)
      exact hcont_ev.comp_aestronglyMeasurable
        ((hfb_meas t ω).comp_fst.prodMk
          (continuous_proj01.measurable.comp measurable_snd).aestronglyMeasurable)
    exact hf_m.add hfb_m'
  have hg_int : IntegrableOn (fun s : ℝ ↦ ((C₃ + C₄) + L * B) + ‖fb s.toNNReal ω‖)
      (Ioo 0 (t : ℝ)) volume :=
    (integrableOn_const (hs := by simp)).add (hfb_int t ω)
  have hg_bd : ∀ᵐ s ∂(volume.restrict (Ioo 0 (t : ℝ))), ∀ η ∈ Ioo (0 : ℝ) 1,
      |G_du s η| ≤ ((C₃ + C₄) + L * B) + ‖fb s.toNNReal ω‖ := by
    rw [ae_restrict_iff' measurableSet_Ioo]
    refine Eventually.of_forall fun s hs η _ ↦ ?_
    have hf_le : |rdNemytskiiEval fn s (X s.toNNReal ω) i (proj01 η)| ≤ (C₃ + C₄) + L * B := by
      rw [rdNemytskiiEval_apply]
      have h1 := abs_fn_le_linear_of_dissipative_lip hdiss hlip hs.1 i (proj01 η)
        (WithLp.toLp 2 fun j : Fin r ↦ (X s.toNNReal ω).ofLp j (proj01 η))
      have h2 : ‖WithLp.toLp 2 fun j : Fin r ↦ (X s.toNNReal ω).ofLp j (proj01 η)‖ ≤ B :=
        (norm_rdEvalVec_le (X s.toNNReal ω) (proj01 η)).trans
          (hB s.toNNReal (Real.toNNReal_le_iff_le_coe.mpr hs.2.le))
      linarith [mul_le_mul_of_nonneg_left h2 hl.1]
    have hfb_le : |(fb s.toNNReal ω).ofLp i (proj01 η)| ≤ ‖fb s.toNNReal ω‖ := by
      have h1 := ((fb s.toNNReal ω).ofLp i).norm_coe_le_norm (proj01 η)
      have h2 : ‖(fb s.toNNReal ω).ofLp i‖ ≤ ‖fb s.toNNReal ω‖ :=
        PiLp.norm_apply_le (fb s.toNNReal ω) i
      exact h1.trans h2
    exact (abs_add_le _ _).trans (add_le_add hf_le hfb_le)
  have ⟨hint_du, hdu_eq⟩ := integral_duhamel_dirichletSineMode (NNReal.coe_nonneg t) k hG_m hg_int
    hg_bd
  dsimp only [G_du] at hint_du hdu_eq
  have hint_hd : IntegrableOn (fun ξ : ℝ ↦
      rdHeatSemigroup r (t : ℝ) x₀ i (proj01 ξ) * dirichletSineMode k (proj01 ξ) +
        (∫ s in Ioo (0 : ℝ) (t : ℝ), ∫ η in Ioo (0 : ℝ) 1,
          dirichletHeatKernel ((t : ℝ) - s) (proj01 ξ) (proj01 η) *
            (rdNemytskiiEval fn s (X s.toNNReal ω) i (proj01 η) +
              (fb s.toNNReal ω).ofLp i (proj01 η))) * dirichletSineMode k (proj01 ξ))
      (Ioo (0 : ℝ) 1) volume := hint_heat.add hint_du
  rw [integral_add hint_hd hint_Γ, integral_add hint_heat hint_du, hdu_eq]
  simp_rw [rdHeatSemigroupMap_apply]
  congr 1; congr 1
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
  have hts : 0 < (t : ℝ) - s := sub_pos.mpr hs.2
  rw [real_inner_comm (rdSineBasis r hr (rdIndexEquiv r hr (i, k))),
    ← (rdSineBasis r hr).repr_apply_apply, (rdSineBasis r hr).repr_spectralSemigroupOp,
    (rdSineBasis r hr).repr_apply_apply, real_inner_comm, max_eq_left hts.le,
    rdSineEigenvalue_rdIndexEquiv hr i k]
  congr 1
  rw [inner_add_left, inner_rdL2Space_rdSineBasis hr, inner_rdEmbedL2_rdSineBasis hr]
  have h_ae : (fun η : ℝ ↦
      ((rdL2Drift fn s (rdEmbedL2 r (X s.toNNReal ω)) : ℝ → EuclideanSpace ℝ (Fin r)) η).ofLp i *
        dirichletSineMode k (proj01 η)) =ᶠ[ae (volume.restrict (Ioo (0 : ℝ) 1))]
      fun η : ℝ ↦ rdNemytskiiEval fn s (X s.toNNReal ω) i (proj01 η) *
        dirichletSineMode k (proj01 η) := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset Ioo_subset_Icc_self
      (rdL2Drift_rdEmbedL2_ae_eq hdiss hlip hs.1 (X s.toNNReal ω))] with η hη
    rw [hη, WithLp.ofLp_toLp]; rfl
  change _ = (∫ η in Ioo (0 : ℝ) 1,
    ((rdL2Drift fn s (rdEmbedL2 r (X s.toNNReal ω)) : ℝ → EuclideanSpace ℝ (Fin r)) η).ofLp i *
      dirichletSineMode k (proj01 η)) +
    ∫ η in Ioo (0 : ℝ) 1, (fb s.toNNReal ω).ofLp i (proj01 η) * dirichletSineMode k (proj01 η)
  rw [integral_congr_ae h_ae]
  have hfn_cont : Continuous fun p : unitInterval × EuclideanSpace ℝ (Fin r) ↦ fn i s p.1 p.2 := by
    have heq : (fun p : unitInterval × EuclideanSpace ℝ (Fin r) ↦ fn i s p.1 p.2) =
        fun p ↦ hn i s p.1 p.2 + kn i s p.1 (p.2.ofLp i) := by
      ext p; exact hd.2.2.2.2.2.2.2.2.2.2.2.2.2.1 i s p.1 p.2
    rw [heq]
    exact (hd.2.2.2.2.2.2.2.2.2.1 i s hs.1).add
      ((hd.2.2.2.2.2.2.2.2.2.2.1 i s hs.1).comp
        (continuous_fst.prodMk ((PiLp.continuous_apply 2 (fun _ : Fin r ↦ ℝ) i).comp
          continuous_snd)))
  have hi1 : IntegrableOn (fun η : ℝ ↦ rdNemytskiiEval fn s (X s.toNNReal ω) i (proj01 η) *
      dirichletSineMode k (proj01 η)) (Ioo (0 : ℝ) 1) volume :=
    ((((continuous_rdNemytskiiEval hfn_cont (X s.toNNReal ω)).mul
      (continuous_dirichletSineMode k)).comp
        continuous_proj01).continuousOn.integrableOn_Icc.mono_set
      Ioo_subset_Icc_self)
  have hi2 : IntegrableOn (fun η : ℝ ↦ (fb s.toNNReal ω).ofLp i (proj01 η) *
      dirichletSineMode k (proj01 η)) (Ioo (0 : ℝ) 1) volume :=
    (((((fb s.toNNReal ω).ofLp i).continuous.mul (continuous_dirichletSineMode k)).comp
      continuous_proj01).continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
  rw [← integral_add hi1 hi2]
  refine integral_congr_ae (Eventually.of_forall fun η ↦ ?_)
  ring

/-- Unperturbed weak mild solution lifting: if `X` is a reaction–diffusion feedback solution
with `fb = 0`, then `rdEmbedL2 r (X · ·)` solves `IsBurgersWeakMildSolution` on `RDL2Space r`. -/
theorem isBurgersWeakMildSolution_rdEmbedL2 {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {r : ℕ}
    {W : Fin r → ℕ → ℝ≥0 → Ω → ℝ}
    {fn gn hn : Fin r → ℝ → unitInterval → EuclideanSpace ℝ (Fin r) → ℝ}
    {kn : Fin r → ℝ → unitInterval → ℝ → ℝ} {C₂ C₃ C₄ : ℝ} {m : ℕ} {C₅ L : ℝ}
    (hdiss : IsDissipativePolyRDCoeffs fn gn hn kn C₂ C₃ C₄ m C₅)
    (hlip : IsGloballyLipschitzRDCoeffs fn gn L)
    {x₀ : RDStateSpace r} {X : ℝ≥0 → Ω → RDStateSpace r}
    (hX : IsReactionDiffusionFeedbackSolution ℱ P W fn gn 0 x₀ X) :
    let hr := (isDissipativePolyRDCoeffs_iff.mp hdiss).1
    IsBurgersWeakMildSolution ℱ P (rdBrownianNat hr W) (rdSineBasis r hr)
      (rdSineEigenvalue r hr) (hasSpectralSummabilityGap_rdSineEigenvalue r hr).nonneg_at
      (rdSineLiftedBasis r hr) (1 / 2) (rdL2Drift fn) 0 (rdL2Diffusion gn)
      (rdEmbedL2 r x₀) (fun t ω ↦ rdEmbedL2 r (X t ω)) := by
  have h := isFeedbackBurgersMildSolution_rdEmbedL2 hdiss hlip
    (fun _ _ ↦ aestronglyMeasurable_const) (fun _ _ ↦ by simp) hX
  have h' := isFeedbackBurgersMildSolution_iff.mp h
  obtain ⟨I_proc, hI_conv, hI_eq⟩ := h'.2.2.2
  refine isBurgersWeakMildSolution_iff.mpr ⟨h'.1, h'.2.1, h'.2.2.1, I_proc, hI_conv, fun t ↦ ?_⟩
  filter_upwards [hI_eq t] with ω hω
  simpa using hω

end BrownianAndMildBridge

end PaperLib.ProbabilityTheory

end
