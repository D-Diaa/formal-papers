/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Optimization.Control.DiskControlFlow

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.ODE.LocalFlow

/-!
# Off-Singular Continuation, Uniform Limits, and Joint Smoothness for Disk-Control Flows

Auxiliary ODE infrastructure supporting the unified continuous extremal flow near hyperbolic
singular points (`PaperLib.Optimization.Control.DiskUnifiedFlow`).

## Main declarations

- `Dynamics.dist_le_mul_of_hasDerivAt_compl_singleton`: mean-value Lipschitz bound on `[a, b]`
  for a continuous curve with derivative bounded by `M` on `(a, b) \ {tStar}`.
- `Dynamics.contDiffAt_linearField_disk`: `ContDiffAt ℝ 1` regularity of `X_{H_F}` for `C^2` `F`.
- `Dynamics.contDiffAt_diskMaxField`: `ContDiffAt ℝ 1` regularity of `X_{H^{max}}` away from `Σ`.
- `Dynamics.exists_offSingular_solution_on_Icc`: maximal smooth continuation on `[0, T₀]` for an
  initial point `z₀ ∉ Σ` whose trajectories do not hit `Σ` in `(0, T₀]`.
- `Dynamics.hasDerivAt_of_tendstoUniformly_diskMaxHamiltonian`: uniform limits of off-singular
  solutions of `γ' = X_{H^{max}}(γ)` solve the same ODE wherever the limit avoids `Σ`.
- `Dynamics.contDiffOn_offSingular_flow`, `Dynamics.contDiffAt_offSingular_flow`: joint
  `C^(n+1)` regularity on `[0, T₀] × S_0` and `(0, T₀) × S_0` for any off-singular solution family.
-/

@[expose] public section

open Filter MeasureTheory Metric Set TauCeti
open scoped ContDiff NNReal Topology

noncomputable section

namespace Dynamics

section OffSingularFlow

private abbrev E4 := EuclideanSpace ℝ (Fin 4)

private abbrev Z4 := E4 × StrongDual ℝ E4

/-- Mean-value Lipschitz bound on `[a, b]` for a continuous curve with derivative bounded by `M`
on `(a, b) \ {tStar}`. -/
lemma dist_le_mul_of_hasDerivAt_compl_singleton
    {γ : ℝ → EuclideanSpace ℝ (Fin 4) × StrongDual ℝ (EuclideanSpace ℝ (Fin 4))} {a b M : ℝ}
    (hcont : ContinuousOn γ (Icc a b)) {tStar : ℝ}
    (hderiv : ∀ t ∈ Ioo a b, t ≠ tStar → ∃ v, HasDerivAt γ v t ∧ ‖v‖ ≤ M) :
    ∀ t₁ ∈ Icc a b, ∀ t₂ ∈ Icc a b, dist (γ t₁) (γ t₂) ≤ M * |t₁ - t₂| := by
  have hseg : ∀ c d, a ≤ c → c ≤ d → d ≤ b → tStar ∉ Ioo c d →
      dist (γ d) (γ c) ≤ M * (d - c) := by
    intro c d hac hcd hdb hnot
    rcases eq_or_lt_of_le hcd with rfl | hlt
    · simp
    have hsub : Icc c d ⊆ Icc a b := Icc_subset_Icc hac hdb
    -- Apply MVT on `[c', d'] ⊆ (c, d)` and let `c' ↘ c`, `d' ↗ d` via continuity on `[c, d]`.
    have hinner : ∀ c' d', c < c' → c' ≤ d' → d' < d → dist (γ d') (γ c') ≤ M * (d' - c') := by
      intro c' d' hcc' hc'd' hd'd
      have hcd_sub : Icc c' d' ⊆ Ioo c d := fun t ht ↦ ⟨hcc'.trans_le ht.1, ht.2.trans_lt hd'd⟩
      have hdiff : ∀ t ∈ Icc c' d', ∃ v, HasDerivAt γ v t ∧ ‖v‖ ≤ M := fun t ht ↦
        hderiv t ⟨hac.trans_lt (hcd_sub ht).1, (hcd_sub ht).2.trans_le hdb⟩
          (fun heq ↦ hnot (heq ▸ hcd_sub ht))
      have hle := (convex_Icc c' d').norm_image_sub_le_of_norm_hasDerivWithin_le
        (f' := fun t ↦ deriv γ t)
        (fun t ht ↦ by
          obtain ⟨v, hv, _⟩ := hdiff t ht
          simpa [hv.deriv] using hv.hasDerivWithinAt)
        (fun t ht ↦ by
          obtain ⟨v, hv, hvn⟩ := hdiff t ht
          rwa [hv.deriv])
        (left_mem_Icc.mpr hc'd') (right_mem_Icc.mpr hc'd')
      simpa [dist_eq_norm, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hc'd')] using hle
    have hmid : (c + d) / 2 ∈ Ioo c d := ⟨by linarith, by linarith⟩
    have hlim_d : ∀ c' ∈ Ioo c d, dist (γ d) (γ c') ≤ M * (d - c') := fun c' hc' ↦ by
      have hcont_c : ContinuousWithinAt (fun x ↦ dist (γ x) (γ c')) (Icc c d) d :=
        (continuous_id.dist continuous_const).continuousAt.comp_continuousWithinAt
          ((hcont.mono hsub).continuousWithinAt (right_mem_Icc.mpr hlt.le))
      have hle_filt : 𝓝[<] d ≤ 𝓝[Icc c d] d := nhdsWithin_le_iff.mpr
        (Filter.mem_of_superset (Ioo_mem_nhdsLT hlt) fun _ hx ↦ ⟨hx.1.le, hx.2.le⟩)
      have hlimL : Tendsto (fun x ↦ dist (γ x) (γ c')) (𝓝[<] d) (𝓝 (dist (γ d) (γ c'))) :=
        hcont_c.tendsto.mono_left hle_filt
      have hlimR : Tendsto (fun x ↦ M * (x - c')) (𝓝[<] d) (𝓝 (M * (d - c'))) :=
        ((continuous_const.mul (continuous_id.sub continuous_const)).continuousAt.tendsto).mono_left
          nhdsWithin_le_nhds
      exact le_of_tendsto_of_tendsto hlimL hlimR
        (Filter.eventually_of_mem (Ioo_mem_nhdsLT hc'.2) fun x hx ↦ hinner c' x hc'.1 hx.1.le hx.2)
    have hcont_c0 : ContinuousWithinAt (fun x ↦ dist (γ d) (γ x)) (Icc c d) c :=
      (continuous_const.dist continuous_id).continuousAt.comp_continuousWithinAt
        ((hcont.mono hsub).continuousWithinAt (left_mem_Icc.mpr hlt.le))
    have hle_filt : 𝓝[>] c ≤ 𝓝[Icc c d] c := nhdsWithin_le_iff.mpr
      (Filter.mem_of_superset (Ioo_mem_nhdsGT hlt) fun _ hx ↦ ⟨hx.1.le, hx.2.le⟩)
    have hlimL : Tendsto (fun x ↦ dist (γ d) (γ x)) (𝓝[>] c) (𝓝 (dist (γ d) (γ c))) :=
      hcont_c0.tendsto.mono_left hle_filt
    have hlimR : Tendsto (fun x ↦ M * (d - x)) (𝓝[>] c) (𝓝 (M * (d - c))) :=
      ((continuous_const.mul (continuous_const.sub continuous_id)).continuousAt.tendsto).mono_left
        nhdsWithin_le_nhds
    exact le_of_tendsto_of_tendsto hlimL hlimR
      (Filter.eventually_of_mem (Ioo_mem_nhdsGT hlt) fun x hx ↦ hlim_d x hx)
  have hle_ord : ∀ c d, a ≤ c → c ≤ d → d ≤ b → dist (γ d) (γ c) ≤ M * (d - c) := by
    intro c d hac hcd hdb
    by_cases hmem : tStar ∈ Ioo c d
    · have h1 := hseg c tStar hac hmem.1.le (hmem.2.le.trans hdb) (fun h ↦ lt_irrefl _ h.2)
      have h2 := hseg tStar d (hac.trans hmem.1.le) hmem.2.le hdb (fun h ↦ lt_irrefl _ h.1)
      calc dist (γ d) (γ c) ≤ dist (γ d) (γ tStar) + dist (γ tStar) (γ c) := dist_triangle _ _ _
        _ ≤ M * (d - tStar) + M * (tStar - c) := add_le_add h2 h1
        _ = M * (d - c) := by ring
    · exact hseg c d hac hcd hdb hmem
  intro t₁ ht₁ t₂ ht₂
  rcases le_total t₁ t₂ with hle | hle
  · rw [dist_comm, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)]
    exact hle_ord t₁ t₂ ht₁.1 hle ht₂.2
  · rw [abs_of_nonneg (sub_nonneg.mpr hle)]
    exact hle_ord t₂ t₁ ht₂.1 hle ht₁.2

/-- Combine left and right derivatives into a two-sided `HasDerivAt`. -/
private lemma hasDerivAt_of_left_right {f : ℝ → Z4} {v : Z4} {t : ℝ}
    (hL : HasDerivWithinAt f v (Iic t) t) (hR : HasDerivWithinAt f v (Ici t) t) :
    HasDerivAt f v t := by
  rw [hasDerivAt_iff_tendsto_slope_left_right]
  have h1 : Iio t \ {t} = Iio t := Set.sdiff_singleton_eq_self (lt_irrefl t)
  have h2 : Ioi t \ {t} = Ioi t := Set.sdiff_singleton_eq_self (lt_irrefl t)
  have hL' := hasDerivWithinAt_iff_tendsto_slope.mp (hL.mono Iio_subset_Iic_self)
  have hR' := hasDerivWithinAt_iff_tendsto_slope.mp (hR.mono Ioi_subset_Ici_self)
  rw [h1] at hL'; rw [h2] at hR'
  exact ⟨hL', hR'⟩

/-- Regularity `ContDiffAt ℝ 1` of `X_{linearHamiltonian F}` when `F` is `C^2`. -/
lemma contDiffAt_linearField_disk
    {F : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4)}
    {z : EuclideanSpace ℝ (Fin 4) × StrongDual ℝ (EuclideanSpace ℝ (Fin 4))}
    (hF : ContDiffAt ℝ 2 F z.1) :
    ContDiffAt ℝ 1 (fun w : EuclideanSpace ℝ (Fin 4) × StrongDual ℝ (EuclideanSpace ℝ (Fin 4)) ↦
      strongDualCotangentSymplecticForm.hamiltonianVectorField (linearHamiltonian F) w) z := by
  have hev : (fun w : Z4 ↦
        strongDualCotangentSymplecticForm.hamiltonianVectorField (linearHamiltonian F) w) =ᶠ[𝓝 z]
      fun w ↦ (F w.1, -(w.2.comp (fderiv ℝ F w.1))) := by
    have hd : ∀ᶠ x in 𝓝 z.1, DifferentiableAt ℝ F x :=
      ((hF.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).eventually (by simp)).mono
        fun _ hx ↦ hx.differentiableAt one_ne_zero
    filter_upwards [continuousAt_fst.eventually hd] with w hw
    exact hamiltonianVectorField_linearHamiltonian hw
  have hcomp : ContDiffAt ℝ 1 (fun w : Z4 ↦ -(w.2.comp (fderiv ℝ F w.1))) z := by
    have hbil : ContDiff ℝ 1 (fun p : StrongDual ℝ E4 × (E4 →L[ℝ] E4) ↦ p.1.comp p.2) :=
      (ContinuousLinearMap.compL ℝ E4 E4 ℝ).isBoundedBilinearMap.contDiff
    exact (hbil.contDiffAt.comp z
      (contDiffAt_snd.prodMk ((hF.fderiv_right (by norm_num)).comp z contDiffAt_fst))).neg
  exact (((hF.of_le (by norm_num)).comp z contDiffAt_fst).prodMk hcomp).congr_of_eventuallyEq hev

/-- Regularity `ContDiffAt ℝ 1` of `X_{H^{max}}` away from `Σ` when `F₀, F₁, F₂` are `C^2`. -/
lemma contDiffAt_diskMaxField
    {F₀ F₁ F₂ : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4)} {p0 : ℝ}
    {U_E : Set (EuclideanSpace ℝ (Fin 4))}
    (hU_E : IsOpen U_E) (hF₀ : ContDiffOn ℝ 2 F₀ U_E) (hF₁ : ContDiffOn ℝ 2 F₁ U_E)
    (hF₂ : ContDiffOn ℝ 2 F₂ U_E)
    {z : EuclideanSpace ℝ (Fin 4) × StrongDual ℝ (EuclideanSpace ℝ (Fin 4))} (hzU : z.1 ∈ U_E)
    (hzOff : z ∉ diskSingularLocus F₁ F₂) :
    ContDiffAt ℝ 1 (strongDualCotangentSymplecticForm.hamiltonianVectorField
      (diskMaxHamiltonian F₀ F₁ F₂ p0)) z := by
  have hnotSig_open : IsOpen ((Prod.fst ⁻¹' U_E : Set Z4) ∩ (diskSingularLocus F₁ F₂)ᶜ) := by
    have hHc (F : E4 → E4) (hF : ContDiffOn ℝ 2 F U_E) :
        ContinuousOn (linearHamiltonian F) (Prod.fst ⁻¹' U_E) := fun w hw ↦
      (differentiableAt_linearHamiltonian
        (((hF.contDiffAt (hU_E.mem_nhds hw)).of_le (by norm_num)).differentiableAt
          one_ne_zero)).continuousAt.continuousWithinAt
    have hEq : (Prod.fst ⁻¹' U_E : Set Z4) ∩ (diskSingularLocus F₁ F₂)ᶜ =
        (Prod.fst ⁻¹' U_E) ∩ (fun w : Z4 ↦ (linearHamiltonian F₁ w, linearHamiltonian F₂ w)) ⁻¹'
          ({(0 : ℝ × ℝ)}ᶜ) := by
      ext w
      simp only [mem_inter_iff, mem_compl_iff, mem_preimage, mem_singleton_iff, Prod.ext_iff,
        Prod.fst_zero, Prod.snd_zero]
      rw [mem_diskSingularLocus_iff]
    rw [hEq]
    exact ((hHc F₁ hF₁).prodMk (hHc F₂ hF₂)).isOpen_inter_preimage
      (hU_E.preimage continuous_fst) isClosed_singleton.isOpen_compl
  have hev : strongDualCotangentSymplecticForm.hamiltonianVectorField
        (diskMaxHamiltonian F₀ F₁ F₂ p0) =ᶠ[𝓝 z] fun w ↦ diskExtremalField F₀ F₁ F₂ w
      (diskMaximizer (linearHamiltonian F₁ w) (linearHamiltonian F₂ w)) := by
    filter_upwards [hnotSig_open.mem_nhds ⟨hzU, hzOff⟩] with w hw
    exact hamiltonianVectorField_diskMaxHamiltonian_of_notMem hw.2
      (((hF₀.contDiffAt (hU_E.mem_nhds hw.1)).of_le (by norm_num)).differentiableAt one_ne_zero)
      (((hF₁.contDiffAt (hU_E.mem_nhds hw.1)).of_le (by norm_num)).differentiableAt one_ne_zero)
      (((hF₂.contDiffAt (hU_E.mem_nhds hw.1)).of_le (by norm_num)).differentiableAt one_ne_zero)
  have hH1 : ContDiffAt ℝ 1 (linearHamiltonian F₁) z :=
    contDiffAt_linearHamiltonian ((hF₁.contDiffAt (hU_E.mem_nhds hzU)).of_le (by norm_num))
  have hH2 : ContDiffAt ℝ 1 (linearHamiltonian F₂) z :=
    contDiffAt_linearHamiltonian ((hF₂.contDiffAt (hU_E.mem_nhds hzU)).of_le (by norm_num))
  have hr2 : (linearHamiltonian F₁ z) ^ 2 + (linearHamiltonian F₂ z) ^ 2 ≠ 0 := fun h0 ↦
    hzOff ⟨by nlinarith [sq_nonneg (linearHamiltonian F₁ z), sq_nonneg (linearHamiltonian F₂ z)],
      by nlinarith [sq_nonneg (linearHamiltonian F₁ z), sq_nonneg (linearHamiltonian F₂ z)]⟩
  have hr : ContDiffAt ℝ 1
      (fun w ↦ Real.sqrt ((linearHamiltonian F₁ w) ^ 2 + (linearHamiltonian F₂ w) ^ 2)) z :=
    (ContDiffAt.sqrt ((hH1.pow 2).add (hH2.pow 2)) hr2)
  have hr0 : Real.sqrt ((linearHamiltonian F₁ z) ^ 2 + (linearHamiltonian F₂ z) ^ 2) ≠ 0 :=
    (Real.sqrt_pos.mpr (lt_of_le_of_ne (by positivity) hr2.symm)).ne'
  have hu : ContDiffAt ℝ 1
      (fun w ↦ diskMaximizer (linearHamiltonian F₁ w) (linearHamiltonian F₂ w)) z :=
    (hH1.div hr hr0).prodMk (hH2.div hr hr0)
  have hF0z := hF₀.contDiffAt (hU_E.mem_nhds hzU)
  have hF1z := hF₁.contDiffAt (hU_E.mem_nhds hzU)
  have hF2z := hF₂.contDiffAt (hU_E.mem_nhds hzU)
  have h11 : ((1 : ℕ∞) : ℕ∞ω) + 1 = (2 : ℕ∞ω) := by norm_num
  have hcd0 := (contDiffAt_diskExtremalField (n := 1) (h11.symm ▸ hF0z) (h11.symm ▸ hF1z)
    (h11.symm ▸ hF2z)).comp z (contDiffAt_id.prodMk hu)
  exact hcd0.congr_of_eventuallyEq hev

/-- Local-to-global smooth continuation off `Σ` on `[0, T₀]`. -/
lemma exists_offSingular_solution_on_Icc {n : ℕ∞}
    {F₀ F₁ F₂ : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4)} {p0 : ℝ}
    {zBar : EuclideanSpace ℝ (Fin 4) × StrongDual ℝ (EuclideanSpace ℝ (Fin 4))}
    {U_E : Set (EuclideanSpace ℝ (Fin 4))} (hU_E : IsOpen U_E)
    (hF₀ : ContDiffOn ℝ (n + 2) F₀ U_E) (hF₁ : ContDiffOn ℝ (n + 2) F₁ U_E)
    (hF₂ : ContDiffOn ℝ (n + 2) F₂ U_E)
    {R M_X T₀ : ℝ} (hMX : 0 < M_X) (hT₀ : 0 < T₀)
    (hB_U : ∀ z ∈ closedBall zBar R, z.1 ∈ U_E)
    (hB_bd : ∀ z ∈ closedBall zBar R, ∀ u ∈ unitDisk2D, ‖diskExtremalField F₀ F₁ F₂ z u‖ ≤ M_X)
    {z₀ : EuclideanSpace ℝ (Fin 4) × StrongDual ℝ (EuclideanSpace ℝ (Fin 4))}
    (hz₀_dist : dist z₀ zBar + M_X * T₀ < R)
    (hz₀_off : z₀ ∉ diskSingularLocus F₁ F₂)
    (hno_hit : ∀ {tStar : ℝ}
      {γ : ℝ → EuclideanSpace ℝ (Fin 4) × StrongDual ℝ (EuclideanSpace ℝ (Fin 4))},
      tStar ∈ Ioc 0 T₀ → ContinuousOn γ (Icc 0 tStar) → γ 0 = z₀ →
      (∀ t ∈ Icc 0 tStar, γ t ∈ closedBall zBar R) →
      (∀ t ∈ Ico 0 tStar, γ t ∉ diskSingularLocus F₁ F₂) →
      (∀ t ∈ Ioo 0 tStar, HasDerivAt γ
        (strongDualCotangentSymplecticForm.hamiltonianVectorField
          (diskMaxHamiltonian F₀ F₁ F₂ p0) (γ t)) t) →
      γ tStar ∉ diskSingularLocus F₁ F₂) :
    ∃ γ : ℝ → EuclideanSpace ℝ (Fin 4) × StrongDual ℝ (EuclideanSpace ℝ (Fin 4)),
      ContinuousOn γ (Icc 0 T₀) ∧ γ 0 = z₀ ∧
      (∀ t ∈ Icc 0 T₀, γ t ∈ ball zBar R ∧ γ t ∉ diskSingularLocus F₁ F₂ ∧
        HasDerivAt γ (strongDualCotangentSymplecticForm.hamiltonianVectorField
          (diskMaxHamiltonian F₀ F₁ F₂ p0) (γ t)) t) := by
  have h2_le : (2 : WithTop ℕ∞) ≤ (n : WithTop ℕ∞) + 2 := by simp
  have hF₀_2 : ContDiffOn ℝ 2 F₀ U_E := hF₀.of_le h2_le
  have hF₁_2 : ContDiffOn ℝ 2 F₁ U_E := hF₁.of_le h2_le
  have hF₂_2 : ContDiffOn ℝ 2 F₂ U_E := hF₂.of_le h2_le
  let X : Z4 → Z4 := fun z ↦
    strongDualCotangentSymplecticForm.hamiltonianVectorField
      (diskMaxHamiltonian F₀ F₁ F₂ p0) z
  have hX_bd : ∀ z ∈ closedBall zBar R, z ∉ diskSingularLocus F₁ F₂ → ‖X z‖ ≤ M_X := by
    intro z hz hnot
    have hzU := hB_U z hz
    rw [show X z = diskExtremalField F₀ F₁ F₂ z
        (diskMaximizer (linearHamiltonian F₁ z) (linearHamiltonian F₂ z)) from
      hamiltonianVectorField_diskMaxHamiltonian_of_notMem hnot
        ((hF₀_2.contDiffAt (hU_E.mem_nhds hzU)).differentiableAt (by norm_num))
        ((hF₁_2.contDiffAt (hU_E.mem_nhds hzU)).differentiableAt (by norm_num))
        ((hF₂_2.contDiffAt (hU_E.mem_nhds hzU)).differentiableAt (by norm_num))]
    exact hB_bd z hz _ (diskMaximizer_mem_unitDisk2D _ _)
  let Good : ℝ → Prop := fun b ↦ b ∈ Icc 0 T₀ ∧
    ∃ γ : ℝ → Z4, ContinuousOn γ (Icc 0 b) ∧ γ 0 = z₀ ∧
      (∀ t ∈ Icc 0 b, γ t ∈ ball zBar R ∧ γ t ∉ diskSingularLocus F₁ F₂ ∧
        HasDerivAt γ (X (γ t)) t)
  have hloc (w : Z4) (hwB : w ∈ ball zBar R) (hwOff : w ∉ diskSingularLocus F₁ F₂) :
      ∃ δ > 0, ∃ φ : ℝ → Z4, φ 0 = w ∧
        ∀ t ∈ Ioo (-δ) δ, φ t ∈ ball zBar R ∧ φ t ∉ diskSingularLocus F₁ F₂ ∧
          HasDerivAt φ (X (φ t)) t := by
    obtain ⟨Φ, hΦcd, hΦ0, _, hΦev⟩ :=
      PaperLib.Optimization.Control.exists_contDiffAt_diskSmoothExtremalFlow_of_notMem
        (n := n) (p0 := p0) hwOff hU_E (hB_U w (ball_subset_closedBall hwB)) hF₀ hF₁ hF₂
    have hΦ_cont : ContinuousAt (fun t ↦ Φ w t) 0 :=
      hΦcd.continuousAt.comp (continuousAt_const.prodMk continuousAt_id)
    have hΦ_ball : ∀ᶠ t : ℝ in 𝓝 0, Φ w t ∈ ball zBar R :=
      hΦ_cont.eventually (by
        change ball zBar R ∈ 𝓝 (Φ w 0); rw [hΦ0]; exact isOpen_ball.mem_nhds hwB)
    have hΦ_ode : ∀ᶠ t : ℝ in 𝓝 0,
        Φ w t ∉ diskSingularLocus F₁ F₂ ∧ HasDerivAt (Φ w) (X (Φ w t)) t :=
      (continuousAt_const.prodMk continuousAt_id).eventually hΦev
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp (hΦ_ball.and hΦ_ode)
    refine ⟨δ, hδ_pos, Φ w, hΦ0 w, fun t ht ↦ ?_⟩
    have h := hδ (by rw [Real.dist_eq, sub_zero, abs_lt]; exact ht)
    exact ⟨h.1, h.2.1, h.2.2⟩
  have huniq {b₁ b₂ : ℝ} {γ₁ γ₂ : ℝ → Z4} (hb₁ : 0 ≤ b₁) (hb₂ : 0 ≤ b₂)
      (hc₁ : ContinuousOn γ₁ (Icc 0 b₁)) (hc₂ : ContinuousOn γ₂ (Icc 0 b₂))
      (h0₁ : γ₁ 0 = z₀) (h0₂ : γ₂ 0 = z₀)
      (hB₁ : ∀ t ∈ Icc 0 b₁, γ₁ t ∈ ball zBar R ∧ γ₁ t ∉ diskSingularLocus F₁ F₂ ∧
        HasDerivAt γ₁ (X (γ₁ t)) t)
      (hB₂ : ∀ t ∈ Icc 0 b₂, γ₂ t ∈ ball zBar R ∧ γ₂ t ∉ diskSingularLocus F₁ F₂ ∧
        HasDerivAt γ₂ (X (γ₂ t)) t) :
      ∀ t ∈ Icc 0 (min b₁ b₂), γ₁ t = γ₂ t := fun t ht ↦
    eqOn_diskMaxHamiltonian_of_notMem_Icc hU_E hF₀_2 hF₁_2 hF₂_2
      (left_mem_Icc.mpr (le_min hb₁ hb₂)) (h0₁.trans h0₂.symm)
      (hc₁.mono (Icc_subset_Icc_right (min_le_left _ _)))
      (hc₂.mono (Icc_subset_Icc_right (min_le_right _ _)))
      (fun r hr ↦ hB_U _ (ball_subset_closedBall (hB₁ r ⟨hr.1, hr.2.trans (min_le_left _ _)⟩).1))
      (fun r hr ↦ (hB₁ r ⟨hr.1, hr.2.trans (min_le_left _ _)⟩).2.1)
      (fun r hr ↦ (hB₁ r ⟨hr.1, hr.2.trans (min_le_left _ _)⟩).2.2)
      (fun r hr ↦ (hB₂ r ⟨hr.1, hr.2.trans (min_le_right _ _)⟩).2.2) ht
  have hz₀_ball : z₀ ∈ ball zBar R := by
    rw [Metric.mem_ball]; linarith [mul_pos hMX hT₀]
  have h0_good : Good 0 := by
    obtain ⟨δ, hδ_pos, φ, hφ0, hφ⟩ := hloc z₀ hz₀_ball hz₀_off
    refine ⟨left_mem_Icc.mpr hT₀.le, φ, fun t ht ↦ ?_, hφ0, fun t ht ↦ ?_⟩
    · have ht0 : t = 0 := le_antisymm ht.2 ht.1
      subst ht0; exact (hφ 0 ⟨neg_lt_zero.mpr hδ_pos, hδ_pos⟩).2.2.continuousAt.continuousWithinAt
    · have ht0 : t = 0 := le_antisymm ht.2 ht.1
      subst ht0; exact hφ 0 ⟨neg_lt_zero.mpr hδ_pos, hδ_pos⟩
  have hbdd : BddAbove {b : ℝ | Good b} := ⟨T₀, fun _ hb ↦ hb.1.2⟩
  set tStar := sSup {b : ℝ | Good b}
  have htStar_mem : tStar ∈ Icc 0 T₀ :=
    ⟨le_csSup hbdd h0_good, csSup_le ⟨0, h0_good⟩ fun _ hb ↦ hb.1.2⟩
  have hsplice {b b' δ : ℝ} (hbI : b ∈ Icc 0 T₀) (hb'T : b' ≤ T₀) (hbb' : b < b')
      (hδb' : b' - b < δ) (hδ_pos : 0 < δ) {γ φ : ℝ → Z4} (hγ0 : γ 0 = z₀) (hφ0 : φ 0 = γ b)
      (hγp : ∀ t ∈ Icc 0 b, γ t ∈ ball zBar R ∧ γ t ∉ diskSingularLocus F₁ F₂ ∧
        HasDerivAt γ (X (γ t)) t)
      (hφp : ∀ r ∈ Ioo (-δ) δ, φ r ∈ ball zBar R ∧ φ r ∉ diskSingularLocus F₁ F₂ ∧
        HasDerivAt φ (X (φ r)) r) : Good b' := by
    let ψ : ℝ → Z4 := fun t ↦ if t ≤ b then γ t else φ (t - b)
    have hψ_prop : ∀ t ∈ Icc 0 b', ψ t ∈ ball zBar R ∧ ψ t ∉ diskSingularLocus F₁ F₂ ∧
        HasDerivAt ψ (X (ψ t)) t := by
      intro t ht
      rcases lt_trichotomy t b with hlt | rfl | hgt
      · have hev : ψ =ᶠ[𝓝 t] γ :=
          Filter.eventuallyEq_of_mem (Iio_mem_nhds hlt) fun r hr ↦ ite_eq_left hr.le
        have hval : ψ t = γ t := ite_eq_left hlt.le
        have hp := hγp t ⟨ht.1, hlt.le⟩
        exact ⟨hval.symm ▸ hp.1, hval.symm ▸ hp.2.1, hval ▸ hp.2.2.congr_of_eventuallyEq hev⟩
      · have hval : ψ t = γ t := ite_eq_left le_rfl
        have hp := hγp t (right_mem_Icc.mpr hbI.1)
        refine ⟨hval.symm ▸ hp.1, hval.symm ▸ hp.2.1, ?_⟩
        rw [hval]
        have hdL : HasDerivWithinAt ψ (X (γ t)) (Iic t) t :=
          hp.2.2.hasDerivWithinAt.congr (fun r hr ↦ ite_eq_left hr) hval
        have hdR : HasDerivWithinAt ψ (X (γ t)) (Ici t) t := by
          have h0d : HasDerivAt φ (X (γ t)) (t - t) := by
            rw [sub_self, ← hφ0]; exact (hφp 0 ⟨neg_lt_zero.mpr hδ_pos, hδ_pos⟩).2.2
          have hφ0_d : HasDerivAt (fun r ↦ φ (r - t)) (X (γ t)) t := h0d.comp_sub_const t t
          refine hφ0_d.hasDerivWithinAt.congr (fun r hr ↦ ?_) (by simp [ψ, hφ0])
          rcases eq_or_lt_of_le hr with rfl | hlt'
          · simp [ψ, hφ0]
          · exact ite_eq_right (not_le.mpr hlt')
        exact hasDerivAt_of_left_right hdL hdR
      · have htb : t - b ∈ Ioo (-δ) δ := ⟨by linarith, by linarith [ht.2]⟩
        have hev : ψ =ᶠ[𝓝 t] fun r ↦ φ (r - b) :=
          Filter.eventuallyEq_of_mem (Ioi_mem_nhds hgt) fun r hr ↦ ite_eq_right (not_le.mpr hr)
        have hval : ψ t = φ (t - b) := ite_eq_right (not_le.mpr hgt)
        have hp := hφp (t - b) htb
        exact ⟨hval.symm ▸ hp.1, hval.symm ▸ hp.2.1,
          hval ▸ (hp.2.2.comp_sub_const t b).congr_of_eventuallyEq hev⟩
    exact ⟨⟨hbI.1.trans hbb'.le, hb'T⟩, ψ,
      fun t ht ↦ (hψ_prop t ht).2.2.continuousAt.continuousWithinAt,
      by simp [ψ, ite_eq_left hbI.1, hγ0], hψ_prop⟩
  have hextend (b : ℝ) (hb : Good b) (hblt : b < T₀) : ∃ b' > b, Good b' := by
    obtain ⟨hbI, γ, _, hγ0, hγp⟩ := hb
    obtain ⟨δ, hδ_pos, φ, hφ0, hφ⟩ := hloc (γ b) (hγp b (right_mem_Icc.mpr hbI.1)).1
      (hγp b (right_mem_Icc.mpr hbI.1)).2.1
    set b' := min T₀ (b + δ / 2)
    have hbb' : b < b' := lt_min hblt (by linarith)
    exact ⟨b', hbb', hsplice hbI (min_le_left _ _) hbb'
      (by have : b' ≤ b + δ / 2 := min_le_right _ _; linarith) hδ_pos hγ0 hφ0 hγp hφ⟩
  have htStar_pos : 0 < tStar := by
    obtain ⟨b', hb'pos, hb'g⟩ := hextend 0 h0_good hT₀
    exact hb'pos.trans_le (le_csSup hbdd hb'g)
  have hex_good (t : ℝ) (ht : t ∈ Ico 0 tStar) : ∃ b, t ≤ b ∧ Good b := by
    obtain ⟨b, hb_good, htb⟩ := exists_lt_of_lt_csSup ⟨0, h0_good⟩ ht.2
    exact ⟨b, htb.le, hb_good⟩
  let γMax : ℝ → Z4 := fun t ↦
    if h : t ∈ Ico 0 tStar then (hex_good t h).choose_spec.2.2.choose t else z₀
  have hγMax_eq {b : ℝ} (hb : Good b) {γ : ℝ → Z4} (hγc : ContinuousOn γ (Icc 0 b))
      (hγ0 : γ 0 = z₀) (hγp : ∀ t ∈ Icc 0 b, γ t ∈ ball zBar R ∧
        γ t ∉ diskSingularLocus F₁ F₂ ∧ HasDerivAt γ (X (γ t)) t) :
      ∀ t ∈ Icc 0 b, t < tStar → γMax t = γ t := by
    intro t ht hlt
    have hmem : t ∈ Ico 0 tStar := ⟨ht.1, hlt⟩
    dsimp only [γMax]; rw [dite_eq_left hmem]
    set b' := (hex_good t hmem).choose
    have hb'_spec := (hex_good t hmem).choose_spec
    set γ' := hb'_spec.2.2.choose
    have hγ'_spec := hb'_spec.2.2.choose_spec
    exact huniq hb'_spec.2.1.1 hb.1.1 hγ'_spec.1 hγc hγ'_spec.2.1 hγ0 hγ'_spec.2.2 hγp
      t ⟨ht.1, le_min hb'_spec.1 ht.2⟩
  have hγMax_0 : γMax 0 = z₀ := by
    obtain ⟨b', hb'pos, hb'g⟩ := hextend 0 h0_good hT₀
    obtain ⟨hb'I, γ, hγc, hγ0, hγp⟩ := hb'g
    exact (hγMax_eq ⟨hb'I, γ, hγc, hγ0, hγp⟩ hγc hγ0 hγp 0
      (left_mem_Icc.mpr hb'pos.le) htStar_pos).trans hγ0
  have hγMax_Ico : ∀ t ∈ Ico 0 tStar,
      γMax t ∈ ball zBar R ∧ γMax t ∉ diskSingularLocus F₁ F₂ := by
    intro t ht
    obtain ⟨b, ⟨hbI, γ, hγc, hγ0, hγp⟩, htb⟩ := exists_lt_of_lt_csSup ⟨0, h0_good⟩ ht.2
    have heq := hγMax_eq ⟨hbI, γ, hγc, hγ0, hγp⟩ hγc hγ0 hγp t ⟨ht.1, htb.le⟩ ht.2
    have hp := hγp t ⟨ht.1, htb.le⟩
    exact ⟨heq.symm ▸ hp.1, heq.symm ▸ hp.2.1⟩
  have hγMax_ode : ∀ t ∈ Ioo 0 tStar, HasDerivAt γMax (X (γMax t)) t := by
    intro t ht
    obtain ⟨b, ⟨hbI, γ, hγc, hγ0, hγp⟩, htb⟩ := exists_lt_of_lt_csSup ⟨0, h0_good⟩ ht.2
    have hblt : b ≤ tStar := le_csSup hbdd ⟨hbI, γ, hγc, hγ0, hγp⟩
    have heq := hγMax_eq ⟨hbI, γ, hγc, hγ0, hγp⟩ hγc hγ0 hγp t ⟨ht.1.le, htb.le⟩ ht.2
    have hev : γMax =ᶠ[𝓝 t] γ := Filter.eventuallyEq_of_mem (Ioo_mem_nhds ht.1 htb) fun r hr ↦
      hγMax_eq ⟨hbI, γ, hγc, hγ0, hγp⟩ hγc hγ0 hγp r ⟨hr.1.le, hr.2.le⟩ (hr.2.trans_le hblt)
    exact heq ▸ (hγp t ⟨ht.1.le, htb.le⟩).2.2.congr_of_eventuallyEq hev
  have hγMax_lip : ∀ t₁ ∈ Ico 0 tStar, ∀ t₂ ∈ Ico 0 tStar,
      dist (γMax t₁) (γMax t₂) ≤ M_X * |t₁ - t₂| := by
    intro t₁ ht₁ t₂ ht₂
    obtain ⟨b, ⟨hbI, γ, hγc, hγ0, hγp⟩, htb⟩ :=
      exists_lt_of_lt_csSup ⟨0, h0_good⟩ (max_lt ht₁.2 ht₂.2)
    have ht1b : t₁ ≤ b := (le_max_left _ _).trans htb.le
    have ht2b : t₂ ≤ b := (le_max_right _ _).trans htb.le
    rw [hγMax_eq ⟨hbI, γ, hγc, hγ0, hγp⟩ hγc hγ0 hγp t₁ ⟨ht₁.1, ht1b⟩ ht₁.2,
      hγMax_eq ⟨hbI, γ, hγc, hγ0, hγp⟩ hγc hγ0 hγp t₂ ⟨ht₂.1, ht2b⟩ ht₂.2]
    exact dist_le_mul_of_hasDerivAt_compl_singleton (tStar := -1) hγc
      (fun r hr _ ↦ ⟨X (γ r), (hγp r ⟨hr.1.le, hr.2.le⟩).2.2,
        hX_bd (γ r) (ball_subset_closedBall (hγp r ⟨hr.1.le, hr.2.le⟩).1)
          (hγp r ⟨hr.1.le, hr.2.le⟩).2.1⟩)
      t₁ ⟨ht₁.1, ht1b⟩ t₂ ⟨ht₂.1, ht2b⟩
  -- Cauchy property of `map γMax (𝓝[<] tStar)` directly from `M_X`-Lipschitzness.
  have hcauchy_lt : Cauchy (map γMax (𝓝[<] tStar)) := by
    rw [Metric.cauchy_iff]
    refine ⟨Filter.NeBot.map (nhdsLT_neBot tStar) γMax, fun ε hε ↦ ?_⟩
    set δ := min tStar (ε / (2 * M_X))
    have hδ_pos : 0 < δ := lt_min htStar_pos (by positivity)
    refine ⟨γMax '' Ioo (tStar - δ) tStar,
      Filter.mem_map.mpr (Filter.mem_of_superset (Ioo_mem_nhdsLT (by linarith : tStar - δ < tStar))
        (fun x hx ↦ mem_image_of_mem γMax hx)), ?_⟩
    rintro _ ⟨t₁, ht₁, rfl⟩ _ ⟨t₂, ht₂, rfl⟩
    have h1 : t₁ ∈ Ico 0 tStar := ⟨by linarith [min_le_left tStar (ε / (2 * M_X)), ht₁.1], ht₁.2⟩
    have h2 : t₂ ∈ Ico 0 tStar := ⟨by linarith [min_le_left tStar (ε / (2 * M_X)), ht₂.1], ht₂.2⟩
    have hdt : |t₁ - t₂| < ε / (2 * M_X) := by
      rw [abs_lt]; constructor <;>
        linarith [ht₁.1, ht₁.2, ht₂.1, ht₂.2, min_le_right tStar (ε / (2 * M_X))]
    calc dist (γMax t₁) (γMax t₂) ≤ M_X * |t₁ - t₂| := hγMax_lip t₁ h1 t₂ h2
      _ < M_X * (ε / (2 * M_X)) := mul_lt_mul_of_pos_left hdt hMX
      _ = ε / 2 := by field_simp [hMX.ne']
      _ < ε := half_lt_self hε
  obtain ⟨zEnd, hzEnd_lim⟩ := CompleteSpace.complete hcauchy_lt
  have hzEnd_t : Tendsto γMax (𝓝[<] tStar) (𝓝 zEnd) := hzEnd_lim
  let γFull : ℝ → Z4 := fun t ↦ if t < tStar then γMax t else zEnd
  have hγFull_cont : ContinuousOn γFull (Icc 0 tStar) := by
    intro t ht
    rcases lt_or_eq_of_le ht.2 with hlt | rfl
    · obtain ⟨b, ⟨hbI, γ, hγc, hγ0, hγp⟩, htb⟩ := exists_lt_of_lt_csSup ⟨0, h0_good⟩ hlt
      have heq_t : γFull t = γ t := by
        rw [show γFull t = γMax t from ite_eq_left hlt]
        exact hγMax_eq ⟨hbI, γ, hγc, hγ0, hγp⟩ hγc hγ0 hγp t ⟨ht.1, htb.le⟩ hlt
      refine (hγp t ⟨ht.1, htb.le⟩).2.2.continuousAt.continuousWithinAt.congr_of_eventuallyEq ?_
        heq_t
      have hsub : ∀ᶠ r in 𝓝[Icc 0 tStar] t, r ∈ Icc 0 tStar ∧ r < min b tStar :=
        (show ∀ᶠ r in 𝓝[Icc 0 tStar] t, r ∈ Icc 0 tStar from self_mem_nhdsWithin).and
          (nhdsWithin_le_nhds (Iio_mem_nhds (lt_min htb hlt)))
      filter_upwards [hsub] with r hr
      rw [show γFull r = γMax r from ite_eq_left (lt_of_lt_of_le hr.2 (min_le_right _ _))]
      exact hγMax_eq ⟨hbI, γ, hγc, hγ0, hγp⟩ hγc hγ0 hγp r
        ⟨hr.1.1, (lt_of_lt_of_le hr.2 (min_le_left _ _)).le⟩
        (lt_of_lt_of_le hr.2 (min_le_right _ _))
    · rw [ContinuousWithinAt, show γFull tStar = zEnd from ite_eq_right (lt_irrefl _)]
      rw [Metric.tendsto_nhdsWithin_nhds]
      intro ε hε
      obtain ⟨δ, hδ_pos, hδ⟩ := Metric.tendsto_nhdsWithin_nhds.mp hzEnd_t ε hε
      refine ⟨δ, hδ_pos, fun r hr hdist ↦ ?_⟩
      rcases lt_or_eq_of_le hr.2 with hlt | rfl
      · rw [show γFull r = γMax r from ite_eq_left hlt]; exact hδ hlt hdist
      · rw [show γFull tStar = zEnd from ite_eq_right (lt_irrefl _), dist_self]; exact hε
  have hγFull_0 : γFull 0 = z₀ := by rw [show γFull 0 = γMax 0 from ite_eq_left htStar_pos, hγMax_0]
  have hγFull_dist : dist zEnd zBar < R := by
    have hle : dist zEnd z₀ ≤ M_X * tStar := by
      have hlim : Tendsto (fun t ↦ dist (γMax t) z₀) (𝓝[<] tStar) (𝓝 (dist zEnd z₀)) :=
        (continuous_id.dist continuous_const).continuousAt.tendsto.comp hzEnd_t
      have hev : ∀ᶠ t in 𝓝[<] tStar, dist (γMax t) z₀ ≤ M_X * tStar := by
        filter_upwards [Ioo_mem_nhdsLT htStar_pos] with t ht
        have h := hγMax_lip t ⟨ht.1.le, ht.2⟩ 0 ⟨le_rfl, htStar_pos⟩
        rw [hγMax_0, sub_zero, abs_of_pos ht.1] at h
        exact h.trans (mul_le_mul_of_nonneg_left ht.2.le hMX.le)
      exact le_of_tendsto hlim hev
    calc dist zEnd zBar ≤ dist zEnd z₀ + dist z₀ zBar := dist_triangle _ _ _
      _ ≤ M_X * tStar + dist z₀ zBar := by linarith
      _ ≤ M_X * T₀ + dist z₀ zBar := by
          linarith [mul_le_mul_of_nonneg_left htStar_mem.2 hMX.le]
      _ < R := by linarith
  have hγFull_ball : ∀ t ∈ Icc 0 tStar, γFull t ∈ closedBall zBar R := fun t ht ↦ by
    rcases lt_or_eq_of_le ht.2 with hlt | rfl
    · rw [show γFull t = γMax t from ite_eq_left hlt]
      exact ball_subset_closedBall (hγMax_Ico t ⟨ht.1, hlt⟩).1
    · rw [show γFull tStar = zEnd from ite_eq_right (lt_irrefl _)]
      exact hγFull_dist.le
  have hγFull_off_Ico : ∀ t ∈ Ico 0 tStar, γFull t ∉ diskSingularLocus F₁ F₂ := fun t ht ↦ by
    rw [show γFull t = γMax t from ite_eq_left ht.2]; exact (hγMax_Ico t ht).2
  have hγFull_ode_Ioo : ∀ t ∈ Ioo 0 tStar, HasDerivAt γFull (X (γFull t)) t := fun t ht ↦ by
    have hev : γFull =ᶠ[𝓝 t] γMax :=
      Filter.eventuallyEq_of_mem (Iio_mem_nhds ht.2) fun r hr ↦ ite_eq_left hr
    rw [show γFull t = γMax t from ite_eq_left ht.2]
    exact (hγMax_ode t ht).congr_of_eventuallyEq hev
  have hzEnd_off : zEnd ∉ diskSingularLocus F₁ F₂ := by
    have := hno_hit ⟨htStar_pos, htStar_mem.2⟩ hγFull_cont hγFull_0 hγFull_ball
      hγFull_off_Ico hγFull_ode_Ioo
    rwa [show γFull tStar = zEnd from ite_eq_right (lt_irrefl _)] at this
  have htStar_good : Good tStar := by
    obtain ⟨Φ, hΦcd, hΦ0, _, hΦev⟩ :=
      PaperLib.Optimization.Control.exists_contDiffAt_diskSmoothExtremalFlow_of_notMem
        (n := n) (p0 := p0) hzEnd_off hU_E (hB_U zEnd hγFull_dist.le) hF₀ hF₁ hF₂
    have hΦ_ball : ∀ᶠ p : Z4 × ℝ in 𝓝 (zEnd, (0 : ℝ)), Φ p.1 p.2 ∈ ball zBar R :=
      hΦcd.continuousAt.eventually
        (by change ball zBar R ∈ 𝓝 (Φ zEnd 0); rw [hΦ0]; exact isOpen_ball.mem_nhds hγFull_dist)
    have hprod := hΦ_ball.and hΦev
    rw [nhds_prod_eq, Filter.eventually_prod_iff] at hprod
    obtain ⟨pW, hpW, pI, hpI, hWI⟩ := hprod
    obtain ⟨rW, hrW_pos, hrW⟩ := Metric.mem_nhds_iff.mp hpW
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.mem_nhds_iff.mp hpI
    obtain ⟨ε₁, hε₁_pos, hε₁⟩ := Metric.tendsto_nhdsWithin_nhds.mp hzEnd_t rW hrW_pos
    set a := max 0 (tStar - min (δ / 2) ε₁)
    have ha_lt : a < tStar := max_lt htStar_pos (by linarith [lt_min (half_pos hδ_pos) hε₁_pos])
    obtain ⟨b, ⟨hbI, γ, hγc, hγ0, hγp⟩, hba⟩ := exists_lt_of_lt_csSup ⟨0, h0_good⟩ ha_lt
    have hb_le : b ≤ tStar := le_csSup hbdd ⟨hbI, γ, hγc, hγ0, hγp⟩
    rcases eq_or_lt_of_le hb_le with rfl | hblt
    · exact ⟨hbI, γ, hγc, hγ0, hγp⟩
    · have hgb : γMax b = γ b := hγMax_eq ⟨hbI, γ, hγc, hγ0, hγp⟩ hγc hγ0 hγp b
        (right_mem_Icc.mpr hbI.1) hblt
      have hγb_in : γ b ∈ ball zEnd rW := by
        rw [← hgb]
        exact hε₁ hblt (by
          rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hblt)]
          have : tStar - min (δ / 2) ε₁ < b := lt_of_le_of_lt (le_max_right _ _) hba
          linarith [min_le_right (δ / 2) ε₁])
      have hdt_lt : tStar - b < δ := by
        have : tStar - min (δ / 2) ε₁ < b := lt_of_le_of_lt (le_max_right _ _) hba
        linarith [min_le_left (δ / 2) ε₁, hδ_pos]
      exact hsplice hbI htStar_mem.2 hblt hdt_lt hδ_pos hγ0 (hΦ0 (γ b)) hγp
        (fun r hr ↦ by
          have h := hWI (hrW hγb_in)
            (hδ (by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]; exact hr))
          exact ⟨h.1, h.2.1, h.2.2⟩)
  have htStar_eq : tStar = T₀ := by
    by_contra hne
    have hlt : tStar < T₀ := lt_of_le_of_ne htStar_mem.2 hne
    obtain ⟨b', hb'gt, hb'g⟩ := hextend tStar htStar_good hlt
    exact not_lt_of_ge (le_csSup hbdd hb'g) hb'gt
  exact htStar_eq ▸ htStar_good.2

/-- Uniformly convergent limits of off-singular ODE solutions solve `γ' = X_{H^{max}}(γ)` on
every open interval where the limit avoids `Σ`. -/
lemma hasDerivAt_of_tendstoUniformly_diskMaxHamiltonian
    {F₀ F₁ F₂ : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4)} {p0 : ℝ}
    {U_E : Set (EuclideanSpace ℝ (Fin 4))} (hU_E : IsOpen U_E)
    (hF₀ : ContDiffOn ℝ 2 F₀ U_E) (hF₁ : ContDiffOn ℝ 2 F₁ U_E) (hF₂ : ContDiffOn ℝ 2 F₂ U_E)
    {T₀ : ℝ}
    {γn : ℕ → ℝ → EuclideanSpace ℝ (Fin 4) × StrongDual ℝ (EuclideanSpace ℝ (Fin 4))}
    {γ : ℝ → EuclideanSpace ℝ (Fin 4) × StrongDual ℝ (EuclideanSpace ℝ (Fin 4))}
    (hunif : TendstoUniformlyOn γn γ atTop (Icc 0 T₀))
    (hcont_n : ∀ k, ContinuousOn (γn k) (Icc 0 T₀))
    (hode_n : ∀ k, ∀ t ∈ Ioo 0 T₀, γn k t ∉ diskSingularLocus F₁ F₂ →
      HasDerivAt (γn k) (strongDualCotangentSymplecticForm.hamiltonianVectorField
        (diskMaxHamiltonian F₀ F₁ F₂ p0) (γn k t)) t)
    {t : ℝ} (ht : t ∈ Ioo 0 T₀) (hγU : (γ t).1 ∈ U_E)
    (hγOff : γ t ∉ diskSingularLocus F₁ F₂) :
    HasDerivAt γ (strongDualCotangentSymplecticForm.hamiltonianVectorField
      (diskMaxHamiltonian F₀ F₁ F₂ p0) (γ t)) t := by
  let X : Z4 → Z4 := fun z ↦
    strongDualCotangentSymplecticForm.hamiltonianVectorField
      (diskMaxHamiltonian F₀ F₁ F₂ p0) z
  have hX_contAt : ∀ w : Z4, w.1 ∈ U_E → w ∉ diskSingularLocus F₁ F₂ → ContinuousAt X w := by
    intro w hwU hwOff
    have hH : ContDiffAt ℝ 2 (diskMaxHamiltonian F₀ F₁ F₂ p0) w :=
      contDiffAt_diskMaxHamiltonian_of_notMem (n := 2) (p0 := p0) hwOff
        (hF₀.contDiffAt (hU_E.mem_nhds hwU)) (hF₁.contDiffAt (hU_E.mem_nhds hwU))
        (hF₂.contDiffAt (hU_E.mem_nhds hwU))
    have hcd : ContDiffAt ℝ 1 X w := contDiffAt_diskMaxField hU_E hF₀ hF₁ hF₂ hwU hwOff
    exact hcd.continuousAt
  have hOpen_off : IsOpen {z : Z4 | z.1 ∈ U_E ∧ z ∉ diskSingularLocus F₁ F₂} := by
    have hcont12 : ContinuousOn (fun z : Z4 ↦ (linearHamiltonian F₁ z, linearHamiltonian F₂ z))
        (Prod.fst ⁻¹' U_E) := fun z hz ↦
      ((contDiffAt_linearHamiltonian (hF₁.contDiffAt (hU_E.mem_nhds hz))).continuousAt.prodMk
        (contDiffAt_linearHamiltonian
          (hF₂.contDiffAt (hU_E.mem_nhds hz))).continuousAt).continuousWithinAt
    have hUopen : IsOpen (Prod.fst ⁻¹' U_E : Set Z4) := hU_E.preimage continuous_fst
    have hne : IsOpen ({p : ℝ × ℝ | p ≠ (0, 0)}) := isClosed_singleton.isOpen_compl
    have heq : {z : Z4 | z.1 ∈ U_E ∧ z ∉ diskSingularLocus F₁ F₂} =
        (Prod.fst ⁻¹' U_E) ∩ (fun z : Z4 ↦ (linearHamiltonian F₁ z, linearHamiltonian F₂ z)) ⁻¹'
          {p : ℝ × ℝ | p ≠ (0, 0)} := by
      ext z; simp [mem_diskSingularLocus_iff, Prod.ext_iff]
    rw [heq]; exact hcont12.isOpen_inter_preimage hUopen hne
  obtain ⟨r0, hr0_pos, hr0_sub⟩ := Metric.isOpen_iff.mp hOpen_off (γ t) ⟨hγU, hγOff⟩
  have hX_contBall : ContinuousOn X (closedBall (γ t) (r0 / 2)) := fun w hw ↦
    have hw_in := hr0_sub (lt_of_le_of_lt hw (half_lt_self hr0_pos))
    (hX_contAt w hw_in.1 hw_in.2).continuousWithinAt
  have hγ_cont : ContinuousOn γ (Icc 0 T₀) :=
    hunif.continuousOn (Frequently.of_forall hcont_n)
  have hγ_near : ∀ᶠ s in 𝓝 t, s ∈ Ioo 0 T₀ ∧ γ s ∈ ball (γ t) (r0 / 4) :=
    (show ∀ᶠ s in 𝓝 t, s ∈ Ioo 0 T₀ from isOpen_Ioo.mem_nhds ht).and
      ((hγ_cont.continuousAt (Icc_mem_nhds ht.1 ht.2)).eventually
        (ball_mem_nhds (γ t) (by positivity : 0 < r0 / 4)))
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp hγ_near
  set a := t - δ / 2
  set b := t + δ / 2
  have ha_lt_t : a < t := by dsimp only [a]; linarith
  have ht_lt_b : t < b := by dsimp only [b]; linarith
  have hab_sub : Icc a b ⊆ Ioo 0 T₀ := fun s hs ↦
    (hδ (by
      rw [Real.dist_eq, abs_lt]
      have ha_eq : a = t - δ / 2 := rfl
      have hb_eq : b = t + δ / 2 := rfl
      constructor <;> linarith [hs.1, hs.2])).1
  have hab_Icc : Icc a b ⊆ Icc 0 T₀ := hab_sub.trans Ioo_subset_Icc_self
  have hγ_ab : ∀ s ∈ Icc a b, γ s ∈ ball (γ t) (r0 / 4) := fun s hs ↦
    (hδ (by
      rw [Real.dist_eq, abs_lt]
      have ha_eq : a = t - δ / 2 := rfl
      have hb_eq : b = t + δ / 2 := rfl
      constructor <;> linarith [hs.1, hs.2])).2
  have hev_ball : ∀ᶠ k in atTop, ∀ s ∈ Icc a b, γn k s ∈ closedBall (γ t) (r0 / 2) := by
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp hunif (r0 / 4) (by positivity)] with k hk s hs
    have h1 := hk s (hab_Icc hs)
    have h2 := hγ_ab s hs
    rw [Metric.mem_closedBall]; rw [Metric.mem_ball] at h2
    calc dist (γn k s) (γ t) ≤ dist (γn k s) (γ s) + dist (γ s) (γ t) := dist_triangle _ _ _
      _ ≤ r0 / 4 + r0 / 4 := by rw [dist_comm (γn k s) (γ s)]; linarith
      _ = r0 / 2 := by ring
  have hX_uc : UniformContinuousOn X (closedBall (γ t) (r0 / 2)) :=
    (isCompact_closedBall (γ t) (r0 / 2)).uniformContinuousOn_of_continuous hX_contBall
  have hX_unif : TendstoUniformlyOn (fun k s ↦ X (γn k s)) (fun s ↦ X (γ s)) atTop (Icc a b) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    obtain ⟨η, hη_pos, hη⟩ := Metric.uniformContinuousOn_iff.mp hX_uc ε hε
    filter_upwards [hev_ball, Metric.tendstoUniformlyOn_iff.mp hunif η hη_pos] with k hkB hkη s hs
    have hγs_cb : γ s ∈ closedBall (γ t) (r0 / 2) := by
      have := hγ_ab s hs; rw [Metric.mem_ball] at this; rw [Metric.mem_closedBall]; linarith
    exact hη (γ s) hγs_cb (γn k s) (hkB s hs) (hkη s (hab_Icc hs))
  have hint_eq : ∀ s ∈ Icc a b, γ s - γ t = ∫ r in t..s, X (γ r) := by
    intro s hs
    have hlim_lhs : Tendsto (fun k ↦ γn k s - γn k t) atTop (𝓝 (γ s - γ t)) :=
      (hunif.tendsto_at (hab_Icc hs)).sub (hunif.tendsto_at (hab_Icc ⟨ha_lt_t.le, ht_lt_b.le⟩))
    have hsub_uIcc : uIcc t s ⊆ Icc a b := uIcc_subset_Icc ⟨ha_lt_t.le, ht_lt_b.le⟩ hs
    have hlim_rhs : Tendsto (fun k ↦ ∫ r in t..s, X (γn k r)) atTop (𝓝 (∫ r in t..s, X (γ r))) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      have hlen_pos : 0 < |s - t| + 1 := by positivity
      have hXγ_int : IntervalIntegrable (fun r ↦ X (γ r)) volume t s :=
        (hX_contBall.comp (hγ_cont.mono (hsub_uIcc.trans hab_Icc)) fun r hr ↦ by
          have := hγ_ab r (hsub_uIcc hr)
          rw [Metric.mem_ball] at this; rw [Metric.mem_closedBall]; linarith).intervalIntegrable
      have hev := hev_ball.and
        (Metric.tendstoUniformlyOn_iff.mp hX_unif (ε / (|s - t| + 1)) (div_pos hε hlen_pos))
      obtain ⟨N, hN⟩ := eventually_atTop.mp hev
      refine ⟨N, fun k hk ↦ ?_⟩
      obtain ⟨hkB, hkε⟩ := hN k hk
      have hXkn_int : IntervalIntegrable (fun r ↦ X (γn k r)) volume t s :=
        (hX_contBall.comp ((hcont_n k).mono (hsub_uIcc.trans hab_Icc))
          (fun r hr ↦ hkB r (hsub_uIcc hr))).intervalIntegrable
      rw [dist_eq_norm, ← intervalIntegral.integral_sub hXkn_int hXγ_int]
      have hbd : ∀ r ∈ uIoc t s, ‖X (γn k r) - X (γ r)‖ ≤ ε / (|s - t| + 1) := fun r hr ↦ by
        rw [← dist_eq_norm, dist_comm]
        exact (hkε r (hsub_uIcc (uIoc_subset_uIcc hr))).le
      have hle := intervalIntegral.norm_integral_le_of_norm_le_const hbd
      calc ‖∫ r in t..s, (X (γn k r) - X (γ r))‖
          ≤ ε / (|s - t| + 1) * |s - t| := hle
        _ < ε / (|s - t| + 1) * (|s - t| + 1) :=
            mul_lt_mul_of_pos_left (by linarith) (div_pos hε hlen_pos)
        _ = ε := div_mul_cancel₀ ε hlen_pos.ne'
    have heq_ev : ∀ᶠ k in atTop, γn k s - γn k t = ∫ r in t..s, X (γn k r) := by
      filter_upwards [hev_ball] with k hkB
      have hderiv : ∀ r ∈ uIcc t s, HasDerivAt (γn k) (X (γn k r)) r := fun r hr ↦
        hode_n k r (hab_sub (hsub_uIcc hr))
          (hr0_sub (lt_of_le_of_lt (hkB r (hsub_uIcc hr)) (half_lt_self hr0_pos))).2
      have hcont_X : ContinuousOn (fun r ↦ X (γn k r)) (uIcc t s) :=
        hX_contBall.comp ((hcont_n k).mono (hsub_uIcc.trans hab_Icc))
          (fun r hr ↦ hkB r (hsub_uIcc hr))
      exact (intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        hcont_X.intervalIntegrable).symm
    exact tendsto_nhds_unique hlim_lhs (hlim_rhs.congr' (heq_ev.mono fun _ h ↦ h.symm))
  have hXγ_cont : ContinuousOn (fun r ↦ X (γ r)) (Icc a b) :=
    hX_contBall.comp (hγ_cont.mono hab_Icc) fun r hr ↦ by
      have := hγ_ab r hr; rw [Metric.mem_ball] at this; rw [Metric.mem_closedBall]; linarith
  have hftc : HasDerivAt (fun s ↦ ∫ r in t..s, X (γ r)) (X (γ t)) t :=
    intervalIntegral.integral_hasDerivAt_right
      (hXγ_cont.mono (by simp [ha_lt_t.le, ht_lt_b.le])).intervalIntegrable
      ((hXγ_cont.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo t
        ⟨ha_lt_t, ht_lt_b⟩)
      (hXγ_cont.continuousAt (Icc_mem_nhds ha_lt_t ht_lt_b))
  have hev_γ : γ =ᶠ[𝓝 t] fun s ↦ γ t + ∫ r in t..s, X (γ r) :=
    Filter.eventuallyEq_of_mem (Icc_mem_nhds ha_lt_t ht_lt_b) fun s hs ↦ by
      rw [← hint_eq s hs, add_sub_cancel]
  exact ((hasDerivAt_const t (γ t)).add hftc).congr_of_eventuallyEq hev_γ |>.congr_deriv
    (by rw [zero_add])

/-- Local `C^(n+1)` flow on a neighborhood of `(z₀, 0)` where `ContDiffAt ℝ (n + 1)` holds on an
open neighborhood (including for `n = ⊤`), obtained by applying `ODE.contDiffAt_globalSolution`
to the radial retraction of `X_{H^{max}}` around `z₀ ∉ Σ`. -/
private lemma exists_open_contDiffAt_diskSmoothFlow {n : ℕ∞}
    {F₀ F₁ F₂ : E4 → E4} {p0 : ℝ} {U_E : Set E4} (hU_E : IsOpen U_E)
    (hF₀ : ContDiffOn ℝ (n + 2) F₀ U_E) (hF₁ : ContDiffOn ℝ (n + 2) F₁ U_E)
    (hF₂ : ContDiffOn ℝ (n + 2) F₂ U_E)
    {z₀ : Z4} (hz₀U : z₀.1 ∈ U_E) (hz₀Off : z₀ ∉ diskSingularLocus F₁ F₂) :
    ∃ (Φ : Z4 → ℝ → Z4) (rW δ : ℝ), 0 < rW ∧ 0 < δ ∧
      (∀ z, Φ z 0 = z) ∧
      (∀ z ∈ ball z₀ rW, ∀ t ∈ ball (0 : ℝ) δ,
        (Φ z t).1 ∈ U_E ∧ Φ z t ∉ diskSingularLocus F₁ F₂ ∧
        HasDerivAt (Φ z) (strongDualCotangentSymplecticForm.hamiltonianVectorField
          (diskMaxHamiltonian F₀ F₁ F₂ p0) (Φ z t)) t ∧
        ContDiffAt ℝ (n + 1 : ℕ∞ω) (fun q : Z4 × ℝ ↦ Φ q.1 q.2) (z, t)) := by
  let X : Z4 → Z4 := fun z ↦
    strongDualCotangentSymplecticForm.hamiltonianVectorField
      (diskMaxHamiltonian F₀ F₁ F₂ p0) z
  have h2_le : (2 : WithTop ℕ∞) ≤ (n : WithTop ℕ∞) + 2 := by simp
  have hOpen_off : IsOpen ((Prod.fst ⁻¹' U_E : Set Z4) ∩ (diskSingularLocus F₁ F₂)ᶜ) := by
    have hHc (F : E4 → E4) (hF : ContDiffOn ℝ (n + 2) F U_E) :
        ContinuousOn (linearHamiltonian F) (Prod.fst ⁻¹' U_E) := fun w hw ↦
      (differentiableAt_linearHamiltonian
        (((hF.of_le h2_le).contDiffAt (hU_E.mem_nhds hw)).differentiableAt
          (by norm_num))).continuousAt.continuousWithinAt
    have hEq : (Prod.fst ⁻¹' U_E : Set Z4) ∩ (diskSingularLocus F₁ F₂)ᶜ =
        (Prod.fst ⁻¹' U_E) ∩ (fun w : Z4 ↦ (linearHamiltonian F₁ w, linearHamiltonian F₂ w)) ⁻¹'
          ({(0 : ℝ × ℝ)}ᶜ) := by
      ext w
      simp only [mem_inter_iff, mem_compl_iff, mem_preimage, mem_singleton_iff, Prod.ext_iff,
        Prod.fst_zero, Prod.snd_zero]
      rw [mem_diskSingularLocus_iff]
    rw [hEq]
    exact ((hHc F₁ hF₁).prodMk (hHc F₂ hF₂)).isOpen_inter_preimage
      (hU_E.preimage continuous_fst) isClosed_singleton.isOpen_compl
  have hX_cdOn : ContDiffOn ℝ (n + 1 : ℕ∞ω) X
      ((Prod.fst ⁻¹' U_E) ∩ (diskSingularLocus F₁ F₂)ᶜ) := by
    intro w hw
    have hev : X =ᶠ[𝓝 w] fun y ↦ diskExtremalField F₀ F₁ F₂ y
        (diskMaximizer (linearHamiltonian F₁ y) (linearHamiltonian F₂ y)) := by
      filter_upwards [hOpen_off.mem_nhds hw] with y hy
      exact hamiltonianVectorField_diskMaxHamiltonian_of_notMem hy.2
        (((hF₀.of_le h2_le).contDiffAt (hU_E.mem_nhds hy.1)).differentiableAt (by norm_num))
        (((hF₁.of_le h2_le).contDiffAt (hU_E.mem_nhds hy.1)).differentiableAt (by norm_num))
        (((hF₂.of_le h2_le).contDiffAt (hU_E.mem_nhds hy.1)).differentiableAt (by norm_num))
    have h1_le : (n : WithTop ℕ∞) + 1 ≤ (n : WithTop ℕ∞) + 2 :=
      add_le_add_right (by norm_num) (n : WithTop ℕ∞)
    have hH1 : ContDiffAt ℝ (n + 1 : ℕ∞ω) (linearHamiltonian F₁) w :=
      contDiffAt_linearHamiltonian ((hF₁.contDiffAt (hU_E.mem_nhds hw.1)).of_le h1_le)
    have hH2 : ContDiffAt ℝ (n + 1 : ℕ∞ω) (linearHamiltonian F₂) w :=
      contDiffAt_linearHamiltonian ((hF₂.contDiffAt (hU_E.mem_nhds hw.1)).of_le h1_le)
    have hr2 : (linearHamiltonian F₁ w) ^ 2 + (linearHamiltonian F₂ w) ^ 2 ≠ 0 := fun h0 ↦
      hw.2 ⟨by nlinarith [sq_nonneg (linearHamiltonian F₁ w), sq_nonneg (linearHamiltonian F₂ w)],
        by nlinarith [sq_nonneg (linearHamiltonian F₁ w), sq_nonneg (linearHamiltonian F₂ w)]⟩
    have hr : ContDiffAt ℝ (n + 1 : ℕ∞ω)
        (fun y ↦ Real.sqrt ((linearHamiltonian F₁ y) ^ 2 + (linearHamiltonian F₂ y) ^ 2)) w :=
      ContDiffAt.sqrt ((hH1.pow 2).add (hH2.pow 2)) hr2
    have hr0 : Real.sqrt ((linearHamiltonian F₁ w) ^ 2 + (linearHamiltonian F₂ w) ^ 2) ≠ 0 :=
      (Real.sqrt_pos.mpr (lt_of_le_of_ne (by positivity) hr2.symm)).ne'
    have hu : ContDiffAt ℝ (n + 1 : ℕ∞ω)
        (fun y ↦ diskMaximizer (linearHamiltonian F₁ y) (linearHamiltonian F₂ y)) w :=
      (hH1.div hr hr0).prodMk (hH2.div hr hr0)
    have hcd0 : ContDiffAt ℝ (n + 1 : ℕ∞ω) (fun y ↦ diskExtremalField F₀ F₁ F₂ y
        (diskMaximizer (linearHamiltonian F₁ y) (linearHamiltonian F₂ y))) w := by
      have hn12 : (((n + 1 : ℕ∞) : WithTop ℕ∞) + 1) = (n : WithTop ℕ∞) + 2 := by
        cases n with
        | top => rfl
        | coe k => push_cast; ring
      have hcd1 : ContDiffAt ℝ (n + 1 : ℕ∞ω)
          (fun p : Z4 × (ℝ × ℝ) ↦ diskExtremalField F₀ F₁ F₂ p.1 p.2)
          (w, diskMaximizer (linearHamiltonian F₁ w) (linearHamiltonian F₂ w)) := by
        have hcast : (((n + 1 : ℕ∞) : WithTop ℕ∞)) = (n : WithTop ℕ∞) + 1 := by
          cases n with
          | top => rfl
          | coe k => push_cast; rfl
        exact hcast ▸ contDiffAt_diskExtremalField (n := n + 1)
          (u := diskMaximizer (linearHamiltonian F₁ w) (linearHamiltonian F₂ w))
          (hn12.symm ▸ hF₀.contDiffAt (hU_E.mem_nhds hw.1))
          (hn12.symm ▸ hF₁.contDiffAt (hU_E.mem_nhds hw.1))
          (hn12.symm ▸ hF₂.contDiffAt (hU_E.mem_nhds hw.1))
      simpa [Function.comp_def] using hcd1.comp w (contDiffAt_id.prodMk hu)
    exact (hcd0.congr_of_eventuallyEq hev).contDiffWithinAt
  obtain ⟨K, tL, htL, hXtL⟩ := ((hX_cdOn.contDiffAt
    (hOpen_off.mem_nhds ⟨hz₀U, hz₀Off⟩)).of_le (by simp)).exists_lipschitzOnWith
  obtain ⟨r, hr_pos, hrt⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (inter_mem htL (hOpen_off.mem_nhds ⟨hz₀U, hz₀Off⟩))
  let g : Z4 → Z4 := X ∘ TauCeti.centeredRadialRetraction z₀ r
  have hgK : LipschitzWith (K * 2) g :=
    (hXtL.mono fun x hx ↦ (hrt hx).1).comp_centeredRadialRetraction hr_pos.le
  have hgv : EqOn g X (ball z₀ r) := fun x hx ↦ by
    simp only [g, Function.comp_apply,
      TauCeti.centeredRadialRetraction_of_mem_closedBall (ball_subset_closedBall hx)]
  have hgs : ContDiffOn ℝ (n + 1 : ℕ∞ω) g (ball z₀ r) :=
    (hX_cdOn.mono fun x hx ↦ (hrt (ball_subset_closedBall hx)).2).congr hgv
  let Φ : Z4 → ℝ → Z4 := ODE.globalSolution g hgK
  have hΦ_cont : Continuous (fun p : Z4 × ℝ ↦ Φ p.1 p.2) :=
    (ODE.continuous_globalSolution g hgK).comp continuous_swap
  have hΦ_ball : ∀ᶠ p : Z4 × ℝ in 𝓝 (z₀, (0 : ℝ)), Φ p.1 p.2 ∈ ball z₀ r :=
    hΦ_cont.continuousAt.eventually (by
      change ball z₀ r ∈ 𝓝 (ODE.globalSolution g hgK z₀ 0)
      rw [ODE.globalSolution_zero]; exact isOpen_ball.mem_nhds (Metric.mem_ball_self hr_pos))
  -- Build an open neighborhood `U_p ∋ (z₀, 0)` where `Φ` is `C^(n+1)` (all `n : ℕ∞`, incl. `⊤`).
  let S_p : Set ((Z4 × ℝ) × Z4) := (fun q ↦ q.1.1 + q.2) ⁻¹' ball z₀ r
  have hSp_open : IsOpen S_p := isOpen_ball.preimage (by fun_prop)
  have hbase_p : ((z₀, (0 : ℝ)), (0 : Z4)) ∈ S_p := by
    simp [S_p, Metric.mem_ball_self hr_pos]
  have hf_p : ContDiffOn ℝ (n + 1 : ℕ∞ω)
      (fun q : (Z4 × ℝ) × Z4 ↦ q.1.2 • g (q.1.1 + q.2)) S_p :=
    contDiff_fst.snd.contDiffOn.smul
      (hgs.comp (contDiff_fst.fst.add contDiff_snd).contDiffOn fun _ hq ↦ hq)
  have hzero_p : ∀ᶠ y in 𝓝 (0 : Z4),
      (fun q : (Z4 × ℝ) × Z4 ↦ q.1.2 • g (q.1.1 + q.2)) ((z₀, (0 : ℝ)), y) = 0 :=
    .of_forall fun y ↦ zero_smul ℝ _
  obtain ⟨γ_p, U_p, hUp_open, hp₀Up, hγUp, -, hprop_p⟩ :=
    ODE.exists_contDiffOn_picard_solution
      (fun q : (Z4 × ℝ) × Z4 ↦ q.1.2 • g (q.1.1 + q.2)) (z₀, (0 : ℝ)) (0 : Z4)
      hSp_open hbase_p hf_p hzero_p
  have hΦ_eq_γ : ∀ p ∈ U_p, Φ p.1 p.2 = p.1 + γ_p p ⟨1, by norm_num⟩ := fun p hp ↦ by
    obtain ⟨hpicard, -, hright⟩ := (hprop_p p hp).2
    have h0 : γ_p p ⟨0, by norm_num⟩ = 0 := by simpa using hpicard ⟨0, by norm_num⟩
    have hcont : ContinuousOn (fun s : ℝ ↦ p.1 + γ_p p (projIcc 0 1 zero_le_one s)) (Icc 0 1) :=
      Continuous.continuousOn (by fun_prop)
    have hderiv : ∀ s ∈ Ico (0 : ℝ) 1,
        HasDerivWithinAt (fun r : ℝ ↦ p.1 + γ_p p (projIcc 0 1 zero_le_one r))
          (p.2 • g (p.1 + γ_p p (projIcc 0 1 zero_le_one s))) (Ici s) s :=
      fun s hs ↦ (hright s hs).const_add p.1
    have hflow : ∀ s : ℝ, HasDerivAt (fun r : ℝ ↦ Φ p.1 (p.2 * r))
        (p.2 • g (Φ p.1 (p.2 * s))) s := fun s ↦ by
      simpa [Function.comp_def, mul_comm] using
        (ODE.hasDerivAt_globalSolution g hgK p.1 (p.2 * s)).scomp s
          ((hasDerivAt_id s).const_mul p.2)
    have hinit : p.1 + γ_p p (projIcc 0 1 zero_le_one 0) = Φ p.1 (p.2 * 0) := by
      simp only [projIcc_left, mul_zero, Φ, ODE.globalSolution_zero, add_eq_left]
      exact h0
    have heq := ODE_solution_unique (v := fun _ z ↦ p.2 • g z) (K := ‖p.2‖₊ * (K * 2))
      (a := 0) (b := 1) (f := fun s : ℝ ↦ p.1 + γ_p p (projIcc 0 1 zero_le_one s))
      (g := fun r : ℝ ↦ Φ p.1 (p.2 * r))
      (fun _ ↦ (lipschitzWith_smul p.2).comp hgK) hcont hderiv
      (((ODE.continuous_globalSolution_apply g hgK p.1).comp
        (continuous_const.mul continuous_id)).continuousOn)
      (fun s _ ↦ (hflow s).hasDerivWithinAt) hinit
    simpa [projIcc_right] using (heq (right_mem_Icc.mpr zero_le_one)).symm
  have hΦ_cdOn : ContDiffOn ℝ (n + 1 : ℕ∞ω) (fun p : Z4 × ℝ ↦ Φ p.1 p.2) U_p := by
    have hcd_rhs : ContDiffOn ℝ (n + 1 : ℕ∞ω)
        (fun p : Z4 × ℝ ↦ p.1 + γ_p p ⟨1, by norm_num⟩) U_p := by
      have heval := ((ContinuousMap.evalCLM (R := ℝ)
        (⟨1, by norm_num⟩ : Icc (0 : ℝ) 1)).contDiff (n := (n + 1 : ℕ∞ω))).comp_contDiffOn hγUp
      exact contDiff_fst.contDiffOn.add (by simpa [Function.comp_def] using heval)
    exact hcd_rhs.congr hΦ_eq_γ
  have hΦ_both : ∀ᶠ p : Z4 × ℝ in 𝓝 (z₀, (0 : ℝ)), Φ p.1 p.2 ∈ ball z₀ r ∧ p ∈ U_p :=
    hΦ_ball.and (hUp_open.mem_nhds hp₀Up)
  rw [nhds_prod_eq, Filter.eventually_prod_iff] at hΦ_both
  obtain ⟨pW, hpW, pI, hpI, hWI⟩ := hΦ_both
  obtain ⟨rW, hrW_pos, hrW⟩ := Metric.mem_nhds_iff.mp hpW
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.mem_nhds_iff.mp hpI
  refine ⟨Φ, min rW r, δ, lt_min hrW_pos hr_pos, hδ_pos,
    fun z ↦ ODE.globalSolution_zero g hgK z, fun z hz t ht ↦ ?_⟩
  have hboth := hWI (hrW (Metric.mem_ball.mpr (lt_of_lt_of_le (Metric.mem_ball.mp hz)
    (min_le_left _ _)))) (hδ ht)
  have hΦzt_off := (hrt (ball_subset_closedBall hboth.1)).2
  refine ⟨hΦzt_off.1, hΦzt_off.2, ?_, hΦ_cdOn.contDiffAt (hUp_open.mem_nhds hboth.2)⟩
  change HasDerivAt (Φ z) (X (Φ z t)) t
  rw [← hgv hboth.1]; exact ODE.hasDerivAt_globalSolution g hgK z t

/-- **Joint `C^(n+1)` regularity on `[0, T₀] × S_0` for an off-singular solution family.**
If `flow : ℝ → Z4 → Z4` agrees with the unique `X_{H^{max}}` solution on `[0, T₀]` for all
`z₀ ∈ S_0` (open) and stays in `Prod.fst ⁻¹' U_E \ Σ`, then `(t, z₀) ↦ flow t z₀` is
`ContDiffOn ℝ (n + 1)` on `[0, T₀] × S_0` (including the endpoints `t = 0` and `t = T₀`). -/
lemma contDiffOn_offSingular_flow {n : ℕ∞}
    {F₀ F₁ F₂ : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4)} {p0 : ℝ}
    {U_E : Set (EuclideanSpace ℝ (Fin 4))} (hU_E : IsOpen U_E)
    (hF₀ : ContDiffOn ℝ (n + 2) F₀ U_E) (hF₁ : ContDiffOn ℝ (n + 2) F₁ U_E)
    (hF₂ : ContDiffOn ℝ (n + 2) F₂ U_E)
    {T₀ : ℝ}
    {S_0 : Set (EuclideanSpace ℝ (Fin 4) × StrongDual ℝ (EuclideanSpace ℝ (Fin 4)))}
    {flow : ℝ → (EuclideanSpace ℝ (Fin 4) × StrongDual ℝ (EuclideanSpace ℝ (Fin 4))) →
      EuclideanSpace ℝ (Fin 4) × StrongDual ℝ (EuclideanSpace ℝ (Fin 4))}
    (hT₀ : 0 < T₀) (hS0_open : IsOpen S_0)
    (hflow_0 : ∀ z₀ ∈ S_0, flow 0 z₀ = z₀)
    (hflow_ode : ∀ z₀ ∈ S_0, ∀ t ∈ Icc 0 T₀,
      (flow t z₀).1 ∈ U_E ∧ flow t z₀ ∉ diskSingularLocus F₁ F₂ ∧
      HasDerivAt (fun r ↦ flow r z₀)
        (strongDualCotangentSymplecticForm.hamiltonianVectorField
          (diskMaxHamiltonian F₀ F₁ F₂ p0) (flow t z₀)) t) :
    ContDiffOn ℝ (n + 1 : ℕ∞ω)
      (fun p : ℝ × (EuclideanSpace ℝ (Fin 4) × StrongDual ℝ (EuclideanSpace ℝ (Fin 4))) ↦
        flow p.1 p.2) (Icc 0 T₀ ×ˢ S_0) := by
  have h2_le : (2 : WithTop ℕ∞) ≤ (n : WithTop ℕ∞) + 2 := by simp
  have hF₀_2 : ContDiffOn ℝ 2 F₀ U_E := hF₀.of_le h2_le
  have hF₁_2 : ContDiffOn ℝ 2 F₁ U_E := hF₁.of_le h2_le
  have hF₂_2 : ContDiffOn ℝ 2 F₂ U_E := hF₂.of_le h2_le
  let X : Z4 → Z4 := fun z ↦
    strongDualCotangentSymplecticForm.hamiltonianVectorField
      (diskMaxHamiltonian F₀ F₁ F₂ p0) z
  rintro ⟨tStar, z₀⟩ ⟨htStar, hz₀⟩
  let P : ℝ → Prop := fun s ↦ ContDiffAt ℝ (n + 1 : ℕ∞ω) (fun z ↦ flow s z) z₀
  have hstep : ∀ s ∈ Icc 0 T₀, P s →
      ∃ δ > 0, ∀ t ∈ Icc 0 T₀, |t - s| < δ →
        P t ∧ ContDiffWithinAt ℝ (n + 1 : ℕ∞ω)
          (fun p : ℝ × Z4 ↦ flow p.1 p.2) (Icc 0 T₀ ×ˢ S_0) (t, z₀) := by
    intro s hs hPs
    have hws := hflow_ode z₀ hz₀ s hs
    obtain ⟨Φ, rW, δ, hrW_pos, hδ_pos, hΦ0, hΦp⟩ :=
      exists_open_contDiffAt_diskSmoothFlow (n := n) (p0 := p0) hU_E hF₀ hF₁ hF₂ hws.1 hws.2.1
    have hfs_cont : ContinuousAt (fun z ↦ flow s z) z₀ := hPs.continuousAt
    have hV_ev : ∀ᶠ z in 𝓝 z₀, z ∈ S_0 ∧ flow s z ∈ ball (flow s z₀) rW :=
      (show ∀ᶠ z in 𝓝 z₀, z ∈ S_0 from hS0_open.mem_nhds hz₀).and
        (hfs_cont.eventually (ball_mem_nhds (flow s z₀) hrW_pos))
    have hmatch : ∀ z, z ∈ S_0 → flow s z ∈ ball (flow s z₀) rW →
        ∀ r ∈ Icc 0 T₀, |r - s| < δ → flow r z = Φ (flow s z) (r - s) := by
      intro z hzS hzW r hr hlt
      have hsub_uIcc : uIcc s r ⊆ Icc 0 T₀ := uIcc_subset_Icc hs hr
      have hΦ_d : ∀ u ∈ uIcc s r, HasDerivAt (fun x ↦ Φ (flow s z) (x - s))
          (X (Φ (flow s z) (u - s))) u := fun u hu ↦ by
        have hus : u - s ∈ ball (0 : ℝ) δ := by
          rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
          rcases le_total s r with hsr | hrs
          · rw [uIcc_of_le hsr] at hu; rw [abs_lt] at hlt; constructor <;> linarith [hu.1, hu.2]
          · rw [uIcc_of_ge hrs] at hu; rw [abs_lt] at hlt; constructor <;> linarith [hu.1, hu.2]
        exact (hΦp (flow s z) hzW (u - s) hus).2.2.1.comp_sub_const u s
      exact eqOn_diskMaxHamiltonian_of_notMem_Icc hU_E hF₀_2 hF₁_2 hF₂_2
        left_mem_uIcc (by rw [sub_self, hΦ0])
        (fun u hu ↦ (hflow_ode z hzS u (hsub_uIcc hu)).2.2.continuousAt.continuousWithinAt)
        (fun u hu ↦ (hΦ_d u hu).continuousAt.continuousWithinAt)
        (fun u hu ↦ (hflow_ode z hzS u (hsub_uIcc hu)).1)
        (fun u hu ↦ (hflow_ode z hzS u (hsub_uIcc hu)).2.1)
        (fun u hu ↦ (hflow_ode z hzS u (hsub_uIcc hu)).2.2)
        hΦ_d right_mem_uIcc
    refine ⟨δ, hδ_pos, fun t ht htd ↦ ?_⟩
    have hΦ_at : ContDiffAt ℝ (n + 1 : ℕ∞ω) (fun q : Z4 × ℝ ↦ Φ q.1 q.2) (flow s z₀, t - s) :=
      (hΦp (flow s z₀) (Metric.mem_ball_self hrW_pos) (t - s)
        (by rw [Metric.mem_ball, Real.dist_eq, sub_zero]; exact htd)).2.2.2
    constructor
    · have hcomp : ContDiffAt ℝ (n + 1 : ℕ∞ω) (fun z ↦ Φ (flow s z) (t - s)) z₀ := by
        simpa [Function.comp_def] using hΦ_at.comp z₀ (hPs.prodMk contDiffAt_const)
      refine hcomp.congr_of_eventuallyEq ?_
      filter_upwards [hV_ev] with z hz
      exact hmatch z hz.1 hz.2 t ht htd
    · have hcomp : ContDiffAt ℝ (n + 1 : ℕ∞ω)
          (fun p : ℝ × Z4 ↦ Φ (flow s p.2) (p.1 - s)) (t, z₀) := by
        simpa [Function.comp_def] using hΦ_at.comp (t, z₀)
          ((hPs.comp (t, z₀) contDiffAt_snd).prodMk (contDiffAt_fst.sub contDiffAt_const))
      refine hcomp.contDiffWithinAt.congr_of_eventuallyEq ?_
        (hmatch z₀ hz₀ (Metric.mem_ball_self hrW_pos) t ht htd)
      have hT_ev : ∀ᶠ r in 𝓝 t, |r - s| < δ :=
        (continuous_id.sub continuous_const).abs.continuousAt.eventually (Iio_mem_nhds htd)
      have hprod_ev : ∀ᶠ p : ℝ × Z4 in 𝓝 (t, z₀),
          |p.1 - s| < δ ∧ p.2 ∈ S_0 ∧ flow s p.2 ∈ ball (flow s z₀) rW := by
        rw [nhds_prod_eq]; exact hT_ev.prod_mk hV_ev
      filter_upwards [nhdsWithin_le_nhds hprod_ev, self_mem_nhdsWithin] with p hp hpM
      exact hmatch p.2 hp.2.1 hp.2.2 p.1 hpM.1 hp.1
  have hP0 : P 0 := by
    refine contDiffAt_id.congr_of_eventuallyEq ?_
    filter_upwards [hS0_open.mem_nhds hz₀] with z hz
    exact hflow_0 z hz
  have hclopen : IsClopen {s : Icc 0 T₀ | P s} := by
    constructor
    · rw [← isOpen_compl_iff, Metric.isOpen_iff]
      rintro ⟨s, hs⟩ hnotP
      have hws := hflow_ode z₀ hz₀ s hs
      obtain ⟨Φ, rW, δ, hrW_pos, hδ_pos, hΦ0, hΦp⟩ :=
        exists_open_contDiffAt_diskSmoothFlow (n := n) (p0 := p0) hU_E hF₀ hF₁ hF₂ hws.1 hws.2.1
      have hfs_t : ContinuousWithinAt (fun r ↦ flow r z₀) (Icc 0 T₀) s :=
        (hflow_ode z₀ hz₀ s hs).2.2.continuousAt.continuousWithinAt
      obtain ⟨η, hη_pos, hη⟩ := Metric.tendsto_nhdsWithin_nhds.mp hfs_t rW hrW_pos
      refine ⟨min η δ, lt_min hη_pos hδ_pos, ?_⟩
      rintro ⟨s', hs'⟩ hdist hPs'
      have hPs'_at : P s' := hPs'
      apply hnotP
      have hs'_dist : dist s' s < η := lt_of_lt_of_le hdist (min_le_left _ _)
      have hs'_δ : |s - s'| < δ := by
        rw [abs_sub_comm, ← Real.dist_eq]; exact lt_of_lt_of_le hdist (min_le_right _ _)
      have hfs'_ball : flow s' z₀ ∈ ball (flow s z₀) rW := hη hs' hs'_dist
      have hV_ev : ∀ᶠ z in 𝓝 z₀, z ∈ S_0 ∧ flow s' z ∈ ball (flow s z₀) rW :=
        (show ∀ᶠ z in 𝓝 z₀, z ∈ S_0 from hS0_open.mem_nhds hz₀).and
          (hPs'_at.continuousAt.eventually (isOpen_ball.mem_nhds hfs'_ball))
      have hΦ_at : ContDiffAt ℝ (n + 1 : ℕ∞ω) (fun q : Z4 × ℝ ↦ Φ q.1 q.2) (flow s' z₀, s - s') :=
        (hΦp (flow s' z₀) hfs'_ball (s - s')
          (by rw [Metric.mem_ball, Real.dist_eq, sub_zero]; exact hs'_δ)).2.2.2
      have hcomp : ContDiffAt ℝ (n + 1 : ℕ∞ω) (fun z ↦ Φ (flow s' z) (s - s')) z₀ := by
        simpa [Function.comp_def] using hΦ_at.comp z₀ (hPs'_at.prodMk contDiffAt_const)
      refine hcomp.congr_of_eventuallyEq ?_
      filter_upwards [hV_ev] with z hz
      have hsub_uIcc : uIcc s' s ⊆ Icc 0 T₀ := uIcc_subset_Icc hs' hs
      have hΦ_d : ∀ u ∈ uIcc s' s, HasDerivAt (fun x ↦ Φ (flow s' z) (x - s'))
          (X (Φ (flow s' z) (u - s'))) u := fun u hu ↦ by
        have hus : u - s' ∈ ball (0 : ℝ) δ := by
          rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
          rcases le_total s' s with h1 | h1
          · rw [uIcc_of_le h1] at hu; rw [abs_lt] at hs'_δ; constructor <;> linarith [hu.1, hu.2]
          · rw [uIcc_of_ge h1] at hu; rw [abs_lt] at hs'_δ; constructor <;> linarith [hu.1, hu.2]
        exact (hΦp (flow s' z) hz.2 (u - s') hus).2.2.1.comp_sub_const u s'
      exact eqOn_diskMaxHamiltonian_of_notMem_Icc hU_E hF₀_2 hF₁_2 hF₂_2
        left_mem_uIcc (by rw [sub_self, hΦ0])
        (fun u hu ↦ (hflow_ode z hz.1 u (hsub_uIcc hu)).2.2.continuousAt.continuousWithinAt)
        (fun u hu ↦ (hΦ_d u hu).continuousAt.continuousWithinAt)
        (fun u hu ↦ (hflow_ode z hz.1 u (hsub_uIcc hu)).1)
        (fun u hu ↦ (hflow_ode z hz.1 u (hsub_uIcc hu)).2.1)
        (fun u hu ↦ (hflow_ode z hz.1 u (hsub_uIcc hu)).2.2)
        hΦ_d right_mem_uIcc
    · rw [Metric.isOpen_iff]
      rintro ⟨s, hs⟩ hPs
      obtain ⟨δ, hδ_pos, hδ⟩ := hstep s hs hPs
      refine ⟨δ, hδ_pos, ?_⟩
      rintro ⟨t, ht⟩ hdist
      exact (hδ t ht (by rwa [← Real.dist_eq])).1
  have : PreconnectedSpace (Icc 0 T₀) := Subtype.preconnectedSpace isPreconnected_Icc
  have hP_univ : {s : Icc 0 T₀ | P s} = univ :=
    hclopen.eq_univ ⟨⟨0, left_mem_Icc.mpr hT₀.le⟩, hP0⟩
  have hPtStar : P tStar := by
    have : (⟨tStar, htStar⟩ : Icc 0 T₀) ∈ {s : Icc 0 T₀ | P s} := by rw [hP_univ]; trivial
    exact this
  obtain ⟨δ, hδ_pos, hδ⟩ := hstep tStar htStar hPtStar
  exact (hδ tStar htStar (by simp [hδ_pos])).2

/-- **Joint `C^(n+1)` regularity of an off-singular solution family at interior times
`(0, T₀)`.** -/
lemma contDiffAt_offSingular_flow {n : ℕ∞}
    {F₀ F₁ F₂ : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4)} {p0 : ℝ}
    {U_E : Set (EuclideanSpace ℝ (Fin 4))} (hU_E : IsOpen U_E)
    (hF₀ : ContDiffOn ℝ (n + 2) F₀ U_E) (hF₁ : ContDiffOn ℝ (n + 2) F₁ U_E)
    (hF₂ : ContDiffOn ℝ (n + 2) F₂ U_E)
    {T₀ : ℝ}
    {S_0 : Set (EuclideanSpace ℝ (Fin 4) × StrongDual ℝ (EuclideanSpace ℝ (Fin 4)))}
    {flow : ℝ → (EuclideanSpace ℝ (Fin 4) × StrongDual ℝ (EuclideanSpace ℝ (Fin 4))) →
      EuclideanSpace ℝ (Fin 4) × StrongDual ℝ (EuclideanSpace ℝ (Fin 4))}
    (hT₀ : 0 < T₀) (hS0_open : IsOpen S_0)
    (hflow_0 : ∀ z₀ ∈ S_0, flow 0 z₀ = z₀)
    (hflow_ode : ∀ z₀ ∈ S_0, ∀ t ∈ Icc 0 T₀,
      (flow t z₀).1 ∈ U_E ∧ flow t z₀ ∉ diskSingularLocus F₁ F₂ ∧
      HasDerivAt (fun r ↦ flow r z₀)
        (strongDualCotangentSymplecticForm.hamiltonianVectorField
          (diskMaxHamiltonian F₀ F₁ F₂ p0) (flow t z₀)) t) :
    ∀ t ∈ Ioo 0 T₀, ∀ z₀ ∈ S_0,
      ContDiffAt ℝ (n + 1 : ℕ∞ω)
        (fun p : ℝ × (EuclideanSpace ℝ (Fin 4) × StrongDual ℝ (EuclideanSpace ℝ (Fin 4))) ↦
          flow p.1 p.2) (t, z₀) :=
  fun _ ht _ hz₀ ↦
    (contDiffOn_offSingular_flow hU_E hF₀ hF₁ hF₂ hT₀ hS0_open hflow_0 hflow_ode).contDiffAt
      (Filter.mem_of_superset ((isOpen_Ioo.prod hS0_open).mem_nhds ⟨ht, hz₀⟩)
        (Set.prod_mono Ioo_subset_Icc_self Subset.rfl))

end OffSingularFlow

end Dynamics

end
