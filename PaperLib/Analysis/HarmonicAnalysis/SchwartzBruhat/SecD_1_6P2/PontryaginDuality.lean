/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.HarmonicAnalysis.SchwartzBruhat.SecD_1_6P2.OneParamDiff

import PaperLib.Analysis.HarmonicAnalysis.SchwartzBruhat.SecD_1_6P2.PlancherelLCA
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Function.AEEqOfIntegralContinuous
import TauCeti.MeasureTheory.Function.Lp.LocallyCompact

/-!
# Pontryagin Duality Theorem for Locally Compact Abelian Groups

For every Hausdorff locally compact abelian group $G$ (with no second-countability, metrizability,
or measurability assumptions in the signatures), this module proves the **Pontryagin Duality
Theorem**: the canonical bidual evaluation homomorphism
`PontryaginDual.bidualHom G : G →ₜ* PontryaginDual (PontryaginDual G)` is surjective, hence a
topological group isomorphism
`PontryaginDual.pontryaginDualityEquiv G : G ≃ₜ* PontryaginDual (PontryaginDual G)`.

The proof of surjectivity combines the closed-embedding theorem from `CharacterSeparation` with
the Plancherel unitary equivalence and Stone–Weierstrass Fourier density from `PlancherelLCA`:

1. Assuming $\alpha \notin \mathrm{range}(\mathrm{bidualHom}\; G)$, build a compactly supported bump
   $u \in C_c(\widehat{\widehat{G}}, \mathbb{C})$ and its translate $v(\xi) = u(\alpha^{-1}\xi)$
   such that every translate of $u$ by an element of $\mathrm{range}(\mathrm{bidualHom}\; G)$ is
   disjoint from $v$.
2. Show that `plancherelEquiv` intertwines character multiplication on $L^2(\widehat{G}, \hat{\mu})$
   with left translation on $L^2(\widehat{\widehat{G}}, \hat{\hat{\mu}})$.
3. Pull back $u, v$ via `(plancherelEquiv μ̂).symm` to obtain $w \in L^1(\widehat{G}, \hat{\mu})$
   whose dual Fourier transform vanishes on $\mathrm{range}(\mathrm{bidualHom}\; G)$ while taking
   the nonzero value $\|v\|_2^2$ at $\alpha$.
4. Approximate $w$ in $L^1(\widehat{G}, \hat{\mu})$ by compactly supported continuous functions and
   apply `integral_integral_swap_of_hasCompactSupport` (requiring neither $\sigma$-finiteness nor
   product Borel measurability) to deduce $\int_{\widehat{G}} w\,\hat{f}\,\mathrm{d}\hat{\mu} = 0$
   for all $f \in C_c(G, \mathbb{C})$.
5. Use uniform density of $\{\hat{f} : f \in C_c(G, \mathbb{C})\}$ in $C_0(\widehat{G}, \mathbb{C})$
   and `Integrable.ae_eq_zero_of_forall_integral_hasCompactSupport_smul_eq_zero` to conclude
   $w = 0$ almost everywhere, contradicting the nonzero value at $\alpha$.

As an immediate consequence, the conditional one-parameter subgroup and first-order invariant
differential operator equivalences from `OneParamDiff` become unconditional for every Hausdorff
locally compact abelian group.

## Main declarations

* `PontryaginDual.bidualHom_surjective`, `PontryaginDual.bidualHom_bijective`: surjectivity and
  bijectivity of the canonical bidual evaluation map on any Hausdorff locally compact abelian group.
* `PontryaginDual.pontryaginDualityEquiv`, `PontryaginDual.pontryaginDualityEquiv_def`,
  `PontryaginDual.pontryaginDualityEquiv_apply`,
  `PontryaginDual.pontryaginDualityEquiv_symm_apply_bidualHom`,
  `PontryaginDual.bidualHom_pontryaginDualityEquiv_symm`: the canonical topological group
  isomorphism $G \simeqₜ^* \widehat{\widehat{G}}$.
* `PontryaginDual.dualCompositionCLE`, `PontryaginDual.toRealHomCLE`,
  `PontryaginDual.dualComposition_bijective`, `PontryaginDual.toRealHom_bijective`,
  `PontryaginDual.sigmaLinearEquiv`, `PontryaginDual.sigmaMap_bijective`,
  `PontryaginDual.sigmaLinearEquiv_diagram_comm`: unconditional isomorphisms relating
  `OneParamSubgroup G`, `DiffOp1 G`,
  `Additive (PontryaginDual G →ₜ* Multiplicative ℝ)`, and
  `Additive (PontryaginDual G →ₜ* PontryaginDual (Multiplicative ℝ))`.
* `PontryaginDual.pontryaginDualityEquiv_circle_neg_one_ne_one`,
  `PontryaginDual.sigmaLinearEquiv_multiplicativeReal_realIdOneParam`: concrete nontriviality
  witnesses on `Circle` and `Multiplicative ℝ`.

## Source correspondence

* Folland, *A Course in Abstract Harmonic Analysis*, 2nd ed., §4.3 (Theorem 4.32);
  Rudin, *Fourier Analysis on Groups*, §1.7 (Theorem 1.7.2).
* Unconditional completion of the canonical commuting square and `sigmaMap` bijectivity from
  `OneParamDiff`.
-/

public section
noncomputable section

open CompactlySupportedContinuousMap Filter MeasureTheory Set Topology
open scoped CompactlySupported ENNReal InnerProductSpace Pointwise PontryaginDual ZeroAtInfty

namespace PontryaginDual

/-! ### Section 1: Plancherel Intertwining of Character Multiplication and Translation -/

section PlancherelIntertwining

private def leftTranslateLp {H : Type*} [CommGroup H] [TopologicalSpace H] [IsTopologicalGroup H]
    [MeasurableSpace H] [BorelSpace H] (ν : Measure H) [ν.IsMulLeftInvariant] (β : H) :
    Lp ℂ 2 ν →ₗᵢ[ℂ] Lp ℂ 2 ν :=
  Lp.compMeasurePreservingₗᵢ ℂ (β⁻¹ * ·) (measurePreserving_mul_left ν β⁻¹)

private theorem coeFn_leftTranslateLp {H : Type*} [CommGroup H] [TopologicalSpace H]
    [IsTopologicalGroup H] [MeasurableSpace H] [BorelSpace H] (ν : Measure H)
    [ν.IsMulLeftInvariant] (β : H) (f : Lp ℂ 2 ν) :
    (leftTranslateLp ν β f : H → ℂ) =ᵐ[ν] fun x ↦ f (β⁻¹ * x) :=
  Lp.coeFn_compMeasurePreserving f (measurePreserving_mul_left ν β⁻¹)

private theorem memLp_mulChar {H : Type*} [CommGroup H] [TopologicalSpace H] [MeasurableSpace H]
    [BorelSpace H] (ν : Measure H) (β : PontryaginDual H) (g : Lp ℂ 2 ν) :
    MemLp (fun x ↦ (β x : ℂ) * g x) 2 ν := by
  have hmeas : AEStronglyMeasurable (fun x ↦ (β x : ℂ) * g x) ν :=
    (continuous_subtype_val.comp (map_continuous β)).aestronglyMeasurable.mul
      (Lp.aestronglyMeasurable g)
  refine (Lp.memLp g).mono hmeas (.of_forall fun x ↦ ?_)
  rw [norm_mul, Circle.norm_coe, one_mul]

private def mulCharLp {H : Type*} [CommGroup H] [TopologicalSpace H] [MeasurableSpace H]
    [BorelSpace H] (ν : Measure H) (β : PontryaginDual H) :
    Lp ℂ 2 ν →ₗᵢ[ℂ] Lp ℂ 2 ν where
  toFun g := (memLp_mulChar ν β g).toLp (fun x ↦ (β x : ℂ) * g x)
  map_add' g₁ g₂ := Lp.ext <| by
    filter_upwards [(memLp_mulChar ν β (g₁ + g₂)).coeFn_toLp,
      Lp.coeFn_add ((memLp_mulChar ν β g₁).toLp _) ((memLp_mulChar ν β g₂).toLp _),
      (memLp_mulChar ν β g₁).coeFn_toLp, (memLp_mulChar ν β g₂).coeFn_toLp,
      Lp.coeFn_add g₁ g₂] with x h12 hadd h1 h2 hg
    rw [h12, hadd, Pi.add_apply, h1, h2, hg, Pi.add_apply, mul_add]
  map_smul' c g := Lp.ext <| by
    filter_upwards [(memLp_mulChar ν β (c • g)).coeFn_toLp,
      Lp.coeFn_smul c ((memLp_mulChar ν β g).toLp _), (memLp_mulChar ν β g).coeFn_toLp,
      Lp.coeFn_smul c g] with x hcg hsm hg hsg
    rw [hcg, RingHom.id_apply, hsm, Pi.smul_apply, hg, hsg, Pi.smul_apply, smul_eq_mul,
      smul_eq_mul, mul_left_comm]
  norm_map' g := by
    change ‖(memLp_mulChar ν β g).toLp (fun x ↦ (β x : ℂ) * g x)‖ = ‖g‖
    rw [Lp.norm_def, Lp.norm_def]
    congr 1
    rw [eLpNorm_congr_ae (memLp_mulChar ν β g).coeFn_toLp]
    exact eLpNorm_congr_norm_ae (memLp_mulChar ν β g).aestronglyMeasurable
      (Lp.aestronglyMeasurable g)
      (.of_forall fun x ↦ by rw [norm_mul, Circle.norm_coe, one_mul])

private theorem coeFn_mulCharLp {H : Type*} [CommGroup H] [TopologicalSpace H] [MeasurableSpace H]
    [BorelSpace H] (ν : Measure H) (β : PontryaginDual H) (g : Lp ℂ 2 ν) :
    (mulCharLp ν β g : H → ℂ) =ᵐ[ν] fun x ↦ (β x : ℂ) * g x :=
  (memLp_mulChar ν β g).coeFn_toLp

private theorem plancherelEquiv_mulCharLp {H : Type*} [CommGroup H] [TopologicalSpace H]
    [IsTopologicalGroup H] [LocallyCompactSpace H] [T2Space H] [MeasurableSpace H] [BorelSpace H]
    [MeasurableSpace (PontryaginDual H)] [BorelSpace (PontryaginDual H)]
    (ν : Measure H) [ν.IsHaarMeasure] [ν.Regular] (β : PontryaginDual H) (g : Lp ℂ 2 ν) :
    plancherelEquiv ν (mulCharLp ν β g) =
      leftTranslateLp (dualMeasure ν) β (plancherelEquiv ν g) := by
  let lhs : Lp ℂ 2 ν → Lp ℂ 2 (dualMeasure ν) := fun u ↦ plancherelEquiv ν (mulCharLp ν β u)
  let rhs : Lp ℂ 2 ν → Lp ℂ 2 (dualMeasure ν) :=
    fun u ↦ leftTranslateLp (dualMeasure ν) β (plancherelEquiv ν u)
  have hlhs_cont : Continuous lhs :=
    (plancherelEquiv ν).continuous.comp (mulCharLp ν β).continuous
  have hrhs_cont : Continuous rhs :=
    (leftTranslateLp (dualMeasure ν) β).continuous.comp (plancherelEquiv ν).continuous
  have hdense :
      Dense {u : Lp ℂ 2 ν | ∃ f : H → ℂ, Continuous f ∧ HasCompactSupport f ∧ u =ᵐ[ν] f} :=
    Lp.dense_setOf_continuous_hasCompactSupport (E := ℂ) (μ := ν) (p := 2) ENNReal.ofNat_ne_top
  have heq : lhs = rhs := by
    refine Continuous.ext_on hdense hlhs_cont hrhs_cont ?_
    rintro u ⟨f, hfc, hfs, huf⟩
    let h : C_c(H, ℂ) := ⟨⟨f, hfc⟩, hfs⟩
    have hh_mem : MemLp (h : H → ℂ) 2 ν :=
      h.continuous.memLp_of_hasCompactSupport h.hasCompactSupport
    have hmh_mem : MemLp (mulCharCc β h : H → ℂ) 2 ν :=
      (mulCharCc β h).continuous.memLp_of_hasCompactSupport (mulCharCc β h).hasCompactSupport
    have hu_eq : u = hh_mem.toLp h :=
      Lp.ext (huf.trans hh_mem.coeFn_toLp.symm)
    have hmul_eq : mulCharLp ν β u = hmh_mem.toLp (mulCharCc β h) := by
      refine Lp.ext ?_
      filter_upwards [coeFn_mulCharLp ν β u, huf, hmh_mem.coeFn_toLp] with x hx1 hx2 hx3
      rw [hx1, hx2, hx3, mulCharCc_apply]
      rfl
    dsimp only [lhs, rhs]
    rw [hmul_eq, plancherelEquiv_coe_cc, hu_eq, plancherelEquiv_coe_cc]
    refine Lp.ext ?_
    filter_upwards [(memLp_l1FourierTransform ν (mulCharCc β h)).coeFn_toLp,
      coeFn_leftTranslateLp (dualMeasure ν) β
        ((memLp_l1FourierTransform ν h).toLp (l1FourierTransform ν h)),
      (measurePreserving_mul_left (dualMeasure ν) β⁻¹).quasiMeasurePreserving.ae_eq_comp
        (memLp_l1FourierTransform ν h).coeFn_toLp] with ξ h1 h2 h3
    rw [h1, h2, l1FourierTransform_mulCharCc]
    exact h3.symm
  exact congrFun heq g

end PlancherelIntertwining

/-! ### Section 2: Safe Fubini Approximation and Vanishing in `L¹` -/

section SafeFubini

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  [MeasurableSpace (PontryaginDual G)] [BorelSpace (PontryaginDual G)]

private theorem integral_mul_l1FourierTransform_eq_zero (μ : Measure G) [μ.IsHaarMeasure]
    [μ.Regular] {w : PontryaginDual G → ℂ} (hw_int : Integrable w (dualMeasure μ))
    (hw_vanish : ∀ x : G, ∫ γ, w γ * star (γ x : ℂ) ∂(dualMeasure μ) = 0) (f : C_c(G, ℂ)) :
    ∫ γ, w γ * l1FourierTransform μ f γ ∂(dualMeasure μ) = 0 := by
  refine norm_le_zero_iff.mp (le_of_forall_pos_le_add fun ε hε ↦ ?_)
  rw [zero_add]
  let μDual : Measure (PontryaginDual G) := dualMeasure μ
  let M : ℝ := (∫ x, ‖f x‖ ∂μ) + 1
  have hM_pos : 0 < M := add_pos_of_nonneg_of_pos (integral_nonneg fun _ ↦ norm_nonneg _) one_pos
  have hf_norm_le : ∫ x, ‖f x‖ ∂μ ≤ M := le_of_lt (lt_add_one _)
  let δ : ℝ := ε / (2 * M)
  have hδ_pos : 0 < δ := by positivity
  obtain ⟨w₀, hw₀_supp, hw₀_err, hw₀_cont, hw₀_memLp⟩ :=
    MemLp.exists_hasCompactSupport_eLpNorm_sub_le_of_locallyCompactSpace ENNReal.one_ne_top
      (memLp_one_iff_integrable.mpr hw_int) (ENNReal.ofReal_pos.mpr hδ_pos).ne'
  have hw₀_int : Integrable w₀ μDual := memLp_one_iff_integrable.mp hw₀_memLp
  have hsub_int : Integrable (fun γ ↦ w γ - w₀ γ) μDual := hw_int.sub hw₀_int
  have hL1_err : ∫ γ, ‖w γ - w₀ γ‖ ∂μDual ≤ δ := by
    have hnorm_eq : ∫ γ, ‖w γ - w₀ γ‖ ∂μDual = (∫⁻ γ, ‖w γ - w₀ γ‖ₑ ∂μDual).toReal :=
      integral_norm_eq_lintegral_eNorm hsub_int.aestronglyMeasurable
    rw [hnorm_eq]
    refine ENNReal.toReal_le_of_le_ofReal hδ_pos.le ?_
    have herr : eLpNorm (fun γ ↦ w γ - w₀ γ) 1 μDual ≤ ENNReal.ofReal δ := hw₀_err
    rw [eLpNorm_one_eq_lintegral_eNorm hsub_int.aestronglyMeasurable] at herr
    exact herr
  have hf_ft_cont : Continuous (l1FourierTransform μ f) :=
    continuous_l1FourierTransform (f.integrable (μ := μ))
  have hint_w_ft : Integrable (fun γ ↦ w γ * l1FourierTransform μ f γ) μDual := by
    have h := hw_int.bdd_mul hf_ft_cont.aestronglyMeasurable
      (.of_forall fun γ ↦ norm_l1FourierTransform_le μ f γ)
    exact h.congr (.of_forall fun γ ↦ mul_comm _ _)
  have hint_w₀_ft : Integrable (fun γ ↦ w₀ γ * l1FourierTransform μ f γ) μDual := by
    have h := hw₀_int.bdd_mul hf_ft_cont.aestronglyMeasurable
      (.of_forall fun γ ↦ norm_l1FourierTransform_le μ f γ)
    exact h.congr (.of_forall fun γ ↦ mul_comm _ _)
  have hint_sub_ft : Integrable (fun γ ↦ (w γ - w₀ γ) * l1FourierTransform μ f γ) μDual := by
    have h := hsub_int.bdd_mul hf_ft_cont.aestronglyMeasurable
      (.of_forall fun γ ↦ norm_l1FourierTransform_le μ f γ)
    exact h.congr (.of_forall fun γ ↦ mul_comm _ _)
  have hsplit : (∫ γ, w γ * l1FourierTransform μ f γ ∂μDual) =
      (∫ γ, (w γ - w₀ γ) * l1FourierTransform μ f γ ∂μDual) +
        (∫ γ, w₀ γ * l1FourierTransform μ f γ ∂μDual) := by
    rw [← integral_add hint_sub_ft hint_w₀_ft]
    exact integral_congr_ae (.of_forall fun γ ↦ by dsimp only; ring)
  have hterm1 : ‖∫ γ, (w γ - w₀ γ) * l1FourierTransform μ f γ ∂μDual‖ ≤ ε / 2 := by
    calc ‖∫ γ, (w γ - w₀ γ) * l1FourierTransform μ f γ ∂μDual‖
        ≤ ∫ γ, ‖(w γ - w₀ γ) * l1FourierTransform μ f γ‖ ∂μDual := norm_integral_le_integral_norm _
      _ ≤ ∫ γ, ‖w γ - w₀ γ‖ * (∫ x, ‖f x‖ ∂μ) ∂μDual := by
          refine integral_mono hint_sub_ft.norm (hsub_int.norm.mul_const _) fun γ ↦ ?_
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_left (norm_l1FourierTransform_le μ f γ) (norm_nonneg _)
      _ = (∫ γ, ‖w γ - w₀ γ‖ ∂μDual) * (∫ x, ‖f x‖ ∂μ) := integral_mul_const _ _
      _ ≤ δ * M := mul_le_mul hL1_err hf_norm_le (integral_nonneg fun _ ↦ norm_nonneg _) hδ_pos.le
      _ = ε / 2 := by dsimp [δ]; field_simp [hM_pos.ne']
  have hswap : (∫ γ, w₀ γ * l1FourierTransform μ f γ ∂μDual) =
      ∫ x, f x * l1FourierTransform μDual w₀ (bidualHom G x) ∂μ := by
    have h1 : (∫ γ, w₀ γ * l1FourierTransform μ f γ ∂μDual) =
        ∫ γ, (∫ x, w₀ γ * (f x * star (γ x : ℂ)) ∂μ) ∂μDual :=
      integral_congr_ae (.of_forall fun γ ↦ by
        dsimp only; rw [l1FourierTransform_def, ← integral_const_mul])
    have hcont : Continuous (Function.uncurry fun (γ : PontryaginDual G) (x : G) ↦
        w₀ γ * (f x * star (γ x : ℂ))) :=
      (hw₀_cont.comp continuous_fst).mul
        ((f.continuous.comp continuous_snd).mul
          (continuous_star.comp
            (continuous_subtype_val.comp (continuous_eval (F := G →ₜ* Circle)))))
    have hsupp : HasCompactSupport (Function.uncurry fun (γ : PontryaginDual G) (x : G) ↦
        w₀ γ * (f x * star (γ x : ℂ))) := by
      refine HasCompactSupport.of_support_subset_isCompact (hw₀_supp.prod f.hasCompactSupport) ?_
      rintro ⟨γ, x⟩ hγx
      simp only [Function.mem_support, Function.uncurry_apply_pair, ne_eq] at hγx
      exact ⟨subset_tsupport w₀ fun h0 ↦ hγx (by simp [h0]),
        subset_tsupport f fun h0 ↦ hγx (by simp [h0])⟩
    rw [h1, integral_integral_swap_of_hasCompactSupport hcont hsupp]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    dsimp only
    rw [l1FourierTransform_def, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun γ ↦ ?_)
    dsimp only
    rw [bidualHom_apply]
    ring
  have hpt_w₀ : ∀ x : G, ‖l1FourierTransform μDual w₀ (bidualHom G x)‖ ≤ δ := fun x ↦ by
    have h0 : l1FourierTransform μDual w (bidualHom G x) = 0 := hw_vanish x
    have hle := norm_l1FourierTransform_sub_le hw₀_int hw_int (bidualHom G x)
    rw [h0, sub_zero] at hle
    refine hle.trans ?_
    have hrev : (∫ γ, ‖w₀ γ - w γ‖ ∂μDual) = ∫ γ, ‖w γ - w₀ γ‖ ∂μDual :=
      integral_congr_ae (.of_forall fun γ ↦ norm_sub_rev (w₀ γ) (w γ))
    rwa [hrev]
  have hint_rhs : Integrable (fun x : G ↦ f x * l1FourierTransform μDual w₀ (bidualHom G x)) μ :=
    (f.continuous.mul ((continuous_l1FourierTransform hw₀_int).comp
      (map_continuous (bidualHom G)))).integrable_of_hasCompactSupport
      (HasCompactSupport.mul_right f.hasCompactSupport)
  have hterm2 : ‖∫ γ, w₀ γ * l1FourierTransform μ f γ ∂μDual‖ ≤ ε / 2 := by
    rw [hswap]
    calc ‖∫ x, f x * l1FourierTransform μDual w₀ (bidualHom G x) ∂μ‖
        ≤ ∫ x, ‖f x * l1FourierTransform μDual w₀ (bidualHom G x)‖ ∂μ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ x, ‖f x‖ * δ ∂μ := by
          refine integral_mono hint_rhs.norm ((f.integrable (μ := μ)).norm.mul_const δ) fun x ↦ ?_
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_left (hpt_w₀ x) (norm_nonneg _)
      _ = (∫ x, ‖f x‖ ∂μ) * δ := integral_mul_const _ _
      _ ≤ M * δ := mul_le_mul_of_nonneg_right hf_norm_le hδ_pos.le
      _ = ε / 2 := by dsimp [δ]; field_simp [hM_pos.ne']
  rw [hsplit]
  exact (norm_add_le _ _).trans (by linarith)

private theorem ae_eq_zero_of_forall_integral_mul_l1FourierTransform_eq_zero (μ : Measure G)
    [μ.IsHaarMeasure] [μ.Regular] {w : PontryaginDual G → ℂ}
    (hw_int : Integrable w (dualMeasure μ))
    (hw_orth : ∀ f : C_c(G, ℂ), ∫ γ, w γ * l1FourierTransform μ f γ ∂(dualMeasure μ) = 0) :
    w =ᵐ[dualMeasure μ] 0 := by
  let μDual : Measure (PontryaginDual G) := dualMeasure μ
  refine hw_int.ae_eq_zero_of_forall_integral_hasCompactSupport_smul_eq_zero
    fun ψ hψ_cont hψ_supp ↦ norm_le_zero_iff.mp (le_of_forall_pos_le_add fun ε hε ↦ ?_)
  rw [zero_add]
  let ψC : C₀(PontryaginDual G, ℂ) :=
    ⟨⟨fun γ ↦ (ψ γ : ℂ), Complex.continuous_ofReal.comp hψ_cont⟩,
      (Complex.continuous_ofReal.tendsto 0).comp
        (by simpa using HasCompactSupport.is_zero_at_infty hψ_supp)⟩
  let M : ℝ := (∫ γ, ‖w γ‖ ∂μDual) + 1
  have hM : 0 < M := add_pos_of_nonneg_of_pos (integral_nonneg fun _ ↦ norm_nonneg _) one_pos
  obtain ⟨f, hf⟩ := dense_fourierTransformC₀ μ ψC (ε := ε / M) (div_pos hε hM)
  obtain ⟨B, hB⟩ := hψ_cont.bounded_above_of_compact_support hψ_supp
  have hint_ψ : Integrable (fun γ ↦ (ψ γ : ℂ) * w γ) μDual :=
    hw_int.bdd_mul (Complex.continuous_ofReal.comp hψ_cont).aestronglyMeasurable
      (.of_forall fun γ ↦ by simpa using hB γ)
  have hint_ft : Integrable (fun γ ↦ l1FourierTransform μ f γ * w γ) μDual :=
    hw_int.bdd_mul (continuous_l1FourierTransform (f.integrable (μ := μ))).aestronglyMeasurable
      (.of_forall fun γ ↦ norm_l1FourierTransform_le μ f γ)
  have hft0 : ∫ γ, l1FourierTransform μ f γ * w γ ∂μDual = 0 := by
    rw [show (fun γ ↦ l1FourierTransform μ f γ * w γ) =
        fun γ ↦ w γ * l1FourierTransform μ f γ from funext fun γ ↦ mul_comm _ _]
    exact hw_orth f
  have hdiff : (∫ γ, ψ γ • w γ ∂μDual) =
      ∫ γ, ((ψ γ : ℂ) - l1FourierTransform μ f γ) * w γ ∂μDual := by
    have hsub := integral_sub hint_ψ hint_ft
    rw [hft0, sub_zero] at hsub
    rw [integral_congr_ae (.of_forall fun _ ↦ Complex.real_smul), ← hsub]
    exact integral_congr_ae (.of_forall fun _ ↦ by dsimp only; ring)
  have hbd : ∀ γ, ‖(ψ γ : ℂ) - l1FourierTransform μ f γ‖ ≤ ε / M := fun γ ↦ by
    rw [norm_sub_rev]; exact (hf γ).le
  have hint_diff : Integrable (fun γ ↦ ((ψ γ : ℂ) - l1FourierTransform μ f γ) * w γ) μDual :=
    (hint_ψ.sub hint_ft).congr (.of_forall fun γ ↦ by
      simp only [Pi.sub_apply]
      ring)
  rw [hdiff]
  calc ‖∫ γ, ((ψ γ : ℂ) - l1FourierTransform μ f γ) * w γ ∂μDual‖
      ≤ ∫ γ, ‖((ψ γ : ℂ) - l1FourierTransform μ f γ) * w γ‖ ∂μDual :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ γ, (ε / M) * ‖w γ‖ ∂μDual :=
        integral_mono hint_diff.norm (hw_int.norm.const_mul _) fun γ ↦ by
          rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hbd γ) (norm_nonneg _)
    _ = (ε / M) * ∫ γ, ‖w γ‖ ∂μDual := integral_const_mul _ _
    _ ≤ (ε / M) * M := mul_le_mul_of_nonneg_left (le_of_lt (lt_add_one _)) (div_nonneg hε.le hM.le)
    _ = ε := div_mul_cancel₀ ε hM.ne'

end SafeFubini

/-! ### Section 3: Pontryagin Duality Theorem -/

section PontryaginDuality

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G]

/-- **Pontryagin Duality (Surjectivity)**: for every Hausdorff locally compact abelian group `G`,
the canonical bidual evaluation homomorphism `bidualHom G : G →ₜ* PontryaginDual (PontryaginDual G)`
is surjective. -/
theorem bidualHom_surjective : Function.Surjective (bidualHom G) := by
  by_contra hnot
  have hex : ∃ α : PontryaginDual (PontryaginDual G), α ∉ Set.range (bidualHom G) := by
    by_contra hall
    push Not at hall
    exact hnot hall
  obtain ⟨α, hα⟩ := hex
  let H : Set (PontryaginDual (PontryaginDual G)) := Set.range (bidualHom G)
  have hH_closed : IsClosed H := isClosed_range_bidualHom
  have hU_open : IsOpen (((fun β : PontryaginDual (PontryaginDual G) ↦ α * β) ⁻¹' H)ᶜ) :=
    (hH_closed.preimage (continuous_const_mul α)).isOpen_compl
  have h1U : (1 : PontryaginDual (PontryaginDual G)) ∈
      ((fun β : PontryaginDual (PontryaginDual G) ↦ α * β) ⁻¹' H)ᶜ := by
    simpa [H] using hα
  obtain ⟨V₀, hV₀_nhds, hV₀_div⟩ := exists_nhds_split_inv (hU_open.mem_nhds h1U)
  obtain ⟨V, hV_sub, hV_open, h1V⟩ := mem_nhds_iff.mp hV₀_nhds
  have hdisj : ∀ β ∈ H, ∀ ξ : PontryaginDual (PontryaginDual G),
      β⁻¹ * ξ ∈ V → α⁻¹ * ξ ∈ V → False := by
    intro β hβ ξ hβξ hαξ
    have hdiv := hV₀_div (α⁻¹ * ξ) (hV_sub hαξ) (β⁻¹ * ξ) (hV_sub hβξ)
    have hmul : α * ((α⁻¹ * ξ) / (β⁻¹ * ξ)) = β := by
      rw [div_eq_mul_inv, mul_inv_rev, inv_inv]
      simp only [mul_assoc, mul_inv_cancel_left]
    exact hdiv (by simpa [hmul] using hβ)
  obtain ⟨φ, hφ_one, hφ_zero, hφ_supp, _⟩ :=
    exists_continuous_one_zero_of_isCompact
      (isCompact_singleton (x := (1 : PontryaginDual (PontryaginDual G))))
      hV_open.isClosed_compl (disjoint_compl_right_iff_subset.mpr (singleton_subset_iff.mpr h1V))
  let u : C_c(PontryaginDual (PontryaginDual G), ℂ) :=
    ⟨⟨fun ξ ↦ (φ ξ : ℂ), Complex.continuous_ofReal.comp φ.continuous⟩,
      HasCompactSupport.of_support_subset_isCompact hφ_supp fun ξ hξ ↦
        subset_tsupport φ (by simpa using hξ)⟩
  let v : C_c(PontryaginDual (PontryaginDual G), ℂ) :=
    ⟨⟨fun ξ ↦ u (α⁻¹ * ξ), u.continuous.comp (continuous_const_mul α⁻¹)⟩,
      u.hasCompactSupport.comp_homeomorph (Homeomorph.mulLeft α⁻¹)⟩
  let _ : MeasurableSpace G := borel G
  have _ : BorelSpace G := ⟨rfl⟩
  let _ : MeasurableSpace (PontryaginDual G) := borel (PontryaginDual G)
  have _ : BorelSpace (PontryaginDual G) := ⟨rfl⟩
  let _ : MeasurableSpace (PontryaginDual (PontryaginDual G)) :=
    borel (PontryaginDual (PontryaginDual G))
  have _ : BorelSpace (PontryaginDual (PontryaginDual G)) := ⟨rfl⟩
  let μ : Measure G := Measure.haar
  let μDual : Measure (PontryaginDual G) := dualMeasure μ
  let μBidual : Measure (PontryaginDual (PontryaginDual G)) := dualMeasure μDual
  have hu_mem : MemLp (u : PontryaginDual (PontryaginDual G) → ℂ) 2 μBidual :=
    u.continuous.memLp_of_hasCompactSupport u.hasCompactSupport
  have hv_mem : MemLp (v : PontryaginDual (PontryaginDual G) → ℂ) 2 μBidual :=
    v.continuous.memLp_of_hasCompactSupport v.hasCompactSupport
  let uL2 : Lp ℂ 2 μBidual := hu_mem.toLp u
  let vL2 : Lp ℂ 2 μBidual := hv_mem.toLp v
  have hshift_α : leftTranslateLp μBidual α uL2 = vL2 := by
    refine Lp.ext ?_
    filter_upwards [coeFn_leftTranslateLp μBidual α uL2,
      (measurePreserving_mul_left μBidual α⁻¹).quasiMeasurePreserving.ae_eq_comp hu_mem.coeFn_toLp,
      hv_mem.coeFn_toLp] with ξ h1 h2 h3
    exact h1.trans (h2.trans h3.symm)
  let g₁ : Lp ℂ 2 μDual := (plancherelEquiv μDual).symm uL2
  let g₂ : Lp ℂ 2 μDual := (plancherelEquiv μDual).symm vL2
  let w : PontryaginDual G → ℂ := fun γ ↦ g₂ γ * star (g₁ γ)
  have hg₁_star : MemLp (fun γ ↦ star (g₁ γ)) 2 μDual :=
    (Lp.memLp g₁).mono (continuous_star.comp_aestronglyMeasurable (Lp.aestronglyMeasurable g₁))
      (.of_forall fun γ ↦ by rw [norm_star])
  have hw_int : Integrable w μDual := (Lp.memLp g₂).integrable_mul hg₁_star
  have hinner_eq : ∀ β : PontryaginDual (PontryaginDual G),
      ⟪leftTranslateLp μBidual β uL2, vL2⟫_ℂ = ∫ γ, w γ * star (β γ : ℂ) ∂μDual := fun β ↦ by
    have h1 : ⟪leftTranslateLp μBidual β uL2, vL2⟫_ℂ =
        ⟪leftTranslateLp μBidual β (plancherelEquiv μDual g₁), plancherelEquiv μDual g₂⟫_ℂ := by
      simp only [g₁, g₂, LinearIsometryEquiv.apply_symm_apply]
    rw [h1, ← plancherelEquiv_mulCharLp μDual β g₁, (plancherelEquiv μDual).inner_map_map,
      L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_mulCharLp μDual β g₁] with γ hγ
    rw [hγ, RCLike.inner_apply, _root_.map_mul (starRingEnd ℂ), RCLike.star_def]
    dsimp only [w]
    rw [RCLike.star_def]
    ring
  have hw_vanish : ∀ x : G, ∫ γ, w γ * star (γ x : ℂ) ∂μDual = 0 := fun x ↦ by
    have hx := hinner_eq (bidualHom G x)
    simp only [bidualHom_apply] at hx
    rw [← hx, L2.inner_def]
    have hzero_ae :
        (fun ξ ↦ ⟪(leftTranslateLp μBidual (bidualHom G x) uL2 :
            PontryaginDual (PontryaginDual G) → ℂ) ξ, (vL2 : _ → ℂ) ξ⟫_ℂ) =ᵐ[μBidual]
          fun _ ↦ 0 := by
      filter_upwards [coeFn_leftTranslateLp μBidual (bidualHom G x) uL2,
        (measurePreserving_mul_left μBidual (bidualHom G x)⁻¹).quasiMeasurePreserving.ae_eq_comp
          hu_mem.coeFn_toLp,
        hv_mem.coeFn_toLp] with ξ h1 h2 h3
      rw [h1.trans h2, h3]
      change ⟪(φ ((bidualHom G x)⁻¹ * ξ) : ℂ), (φ (α⁻¹ * ξ) : ℂ)⟫_ℂ = 0
      by_cases hxV : (bidualHom G x)⁻¹ * ξ ∈ V
      · have hαV : α⁻¹ * ξ ∉ V := fun hαV ↦ hdisj (bidualHom G x) ⟨x, rfl⟩ ξ hxV hαV
        simp [hφ_zero hαV]
      · simp [hφ_zero hxV]
    rw [integral_congr_ae hzero_ae, integral_zero]
  have hw_orth : ∀ f : C_c(G, ℂ), ∫ γ, w γ * l1FourierTransform μ f γ ∂μDual = 0 :=
    integral_mul_l1FourierTransform_eq_zero μ hw_int hw_vanish
  have hw_ae : w =ᵐ[μDual] 0 :=
    ae_eq_zero_of_forall_integral_mul_l1FourierTransform_eq_zero μ hw_int hw_orth
  have hα_zero : ∫ γ, w γ * star (α γ : ℂ) ∂μDual = 0 := by
    have hzero : (fun γ ↦ w γ * star (α γ : ℂ)) =ᵐ[μDual] fun _ ↦ 0 :=
      hw_ae.mono fun γ hγ ↦ by simp [hγ]
    rw [integral_congr_ae hzero, integral_zero]
  have hv_sq_cont : Continuous (fun ξ ↦ ‖v ξ‖ ^ 2) := v.continuous.norm.pow 2
  have hv_sq_supp : HasCompactSupport (fun ξ ↦ ‖v ξ‖ ^ 2) :=
    HasCompactSupport.of_support_subset_isCompact v.hasCompactSupport fun ξ hξ ↦
      subset_tsupport v (by simpa [sq_eq_zero_iff] using hξ)
  have hα_val : (∫ γ, w γ * star (α γ : ℂ) ∂μDual) = ((∫ ξ, ‖v ξ‖ ^ 2 ∂μBidual : ℝ) : ℂ) := by
    rw [← hinner_eq α, hshift_α, L2.inner_def]
    have hcongr : (∫ ξ, ⟪(vL2 : _ → ℂ) ξ, (vL2 : _ → ℂ) ξ⟫_ℂ ∂μBidual) =
        ∫ ξ, Complex.ofRealCLM (‖v ξ‖ ^ 2) ∂μBidual := by
      refine integral_congr_ae ?_
      filter_upwards [hv_mem.coeFn_toLp] with ξ hξ
      rw [hξ, inner_self_eq_norm_sq_to_K, Complex.ofRealCLM_apply]
      norm_cast
    rw [hcongr, Complex.ofRealCLM.integral_comp_comm
      (hv_sq_cont.integrable_of_hasCompactSupport hv_sq_supp), Complex.ofRealCLM_apply]
  have hv_pos : 0 < ∫ ξ, ‖v ξ‖ ^ 2 ∂μBidual :=
    hv_sq_cont.integral_pos_of_hasCompactSupport_nonneg_ne_zero hv_sq_supp
      (fun _ ↦ sq_nonneg _) (x := α) (by
        have hvα : v α = 1 := by
          change (φ (α⁻¹ * α) : ℂ) = 1
          have hφ1 : φ 1 = 1 := hφ_one (Set.mem_singleton 1)
          rw [inv_mul_cancel, hφ1, Complex.ofReal_one]
        simp [hvα])
  rw [hα_val] at hα_zero
  exact hv_pos.ne' (Complex.ofReal_eq_zero.mp hα_zero)

/-- **Pontryagin Duality (Bijectivity)**: for every Hausdorff locally compact abelian group `G`,
the canonical bidual evaluation homomorphism `bidualHom G` is bijective. -/
theorem bidualHom_bijective : Function.Bijective (bidualHom G) :=
  ⟨bidualHom_injective, bidualHom_surjective⟩

variable (G) in
/-- **Pontryagin Duality Isomorphism**: the canonical topological group isomorphism
`G ≃ₜ* PontryaginDual (PontryaginDual G)` for any Hausdorff locally compact abelian group `G`. -/
def pontryaginDualityEquiv : G ≃ₜ* PontryaginDual (PontryaginDual G) :=
  evalMulEquivOfSurjective (G := G) bidualHom_surjective

/-- Definitional characterization of `pontryaginDualityEquiv`. -/
theorem pontryaginDualityEquiv_def :
    pontryaginDualityEquiv G = evalMulEquivOfSurjective (G := G) bidualHom_surjective := by
  rfl

/-- Evaluation formula for `pontryaginDualityEquiv`. -/
@[simp, grind =]
theorem pontryaginDualityEquiv_apply (g : G) :
    pontryaginDualityEquiv G g = bidualHom G g := by
  rfl

/-- Applying `(pontryaginDualityEquiv G).symm` to `bidualHom G g` recovers `g`. -/
@[simp]
theorem pontryaginDualityEquiv_symm_apply_bidualHom (g : G) :
    (pontryaginDualityEquiv G).symm (bidualHom G g) = g :=
  (pontryaginDualityEquiv G).symm_apply_apply g

/-- Applying `bidualHom G` to `(pontryaginDualityEquiv G).symm α` recovers `α`. -/
@[simp]
theorem bidualHom_pontryaginDualityEquiv_symm (α : PontryaginDual (PontryaginDual G)) :
    bidualHom G ((pontryaginDualityEquiv G).symm α) = α :=
  (pontryaginDualityEquiv G).apply_symm_apply α

end PontryaginDuality

/-! ### Section 4: Unconditional One-Parameter Subgroup and Differential Operator Isomorphisms -/

section UnconditionalOneParamDiff

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G]

variable (G) in
/-- The unconditional continuous `ℝ`-linear equivalence
`OneParamSubgroup G ≃L[ℝ] Additive (PontryaginDual G →ₜ* PontryaginDual (Multiplicative ℝ))`
induced by `dualComposition` on any Hausdorff locally compact abelian group `G`. -/
def dualCompositionCLE :
    OneParamSubgroup G ≃L[ℝ]
      Additive (PontryaginDual G →ₜ* PontryaginDual (Multiplicative ℝ)) :=
  dualCompositionCLEOfSurjectiveBidualHom (G := G) bidualHom_surjective

/-- Definitional characterization of `dualCompositionCLE`. -/
theorem dualCompositionCLE_def :
    dualCompositionCLE G =
      dualCompositionCLEOfSurjectiveBidualHom (G := G) bidualHom_surjective := by
  rfl

/-- Evaluation formula for `dualCompositionCLE`. -/
@[simp, grind =]
theorem dualCompositionCLE_apply (a : OneParamSubgroup G) :
    dualCompositionCLE G a = Additive.ofMul (dualComposition a) := by
  rfl

variable (G) in
/-- The unconditional continuous `ℝ`-linear equivalence
`OneParamSubgroup G ≃L[ℝ] Additive (PontryaginDual G →ₜ* Multiplicative ℝ)`
induced by `toRealHom` on any Hausdorff locally compact abelian group `G`. -/
def toRealHomCLE :
    OneParamSubgroup G ≃L[ℝ] Additive (PontryaginDual G →ₜ* Multiplicative ℝ) :=
  toRealHomCLEOfSurjectiveBidualHom (G := G) bidualHom_surjective

/-- Definitional characterization of `toRealHomCLE`. -/
theorem toRealHomCLE_def :
    toRealHomCLE G = toRealHomCLEOfSurjectiveBidualHom (G := G) bidualHom_surjective := by
  rfl

/-- Evaluation formula for `toRealHomCLE`. -/
@[simp, grind =]
theorem toRealHomCLE_apply (a : OneParamSubgroup G) :
    toRealHomCLE G a = Additive.ofMul (toRealHom a) := by
  rfl

/-- Unconditional bijectivity of `dualComposition` on any Hausdorff locally compact abelian
group. -/
theorem dualComposition_bijective : Function.Bijective (dualComposition (G := G)) :=
  dualComposition_bijective_of_surjective_bidualHom bidualHom_surjective

/-- Unconditional bijectivity of `toRealHom` on any Hausdorff locally compact abelian group. -/
theorem toRealHom_bijective : Function.Bijective (toRealHom (G := G)) :=
  toRealHom_bijective_of_surjective_bidualHom bidualHom_surjective

variable (G) in
/-- The unconditional `ℝ`-linear equivalence
`DiffOp1 G ≃ₗ[ℝ] Additive (PontryaginDual G →ₜ* Multiplicative ℝ)`
induced by `sigmaMap` on any Hausdorff locally compact abelian group `G`. -/
def sigmaLinearEquiv :
    DiffOp1 G ≃ₗ[ℝ] Additive (PontryaginDual G →ₜ* Multiplicative ℝ) :=
  sigmaLinearEquivOfSurjectiveBidualHom (G := G) bidualHom_surjective

/-- Definitional characterization of `sigmaLinearEquiv`. -/
theorem sigmaLinearEquiv_def :
    sigmaLinearEquiv G = sigmaLinearEquivOfSurjectiveBidualHom (G := G) bidualHom_surjective := by
  rfl

/-- Evaluation formula for `sigmaLinearEquiv`. -/
@[simp, grind =]
theorem sigmaLinearEquiv_apply (D : DiffOp1 G) :
    sigmaLinearEquiv G D = Additive.ofMul (sigmaMap D) := by
  rfl

/-- Unconditional bijectivity of `sigmaMap` on any Hausdorff locally compact abelian group. -/
theorem sigmaMap_bijective : Function.Bijective (sigmaMap (G := G)) :=
  sigmaMap_bijective_of_surjective_bidualHom bidualHom_surjective

/-- Commutativity of the canonical square of `ℝ`-linear equivalences relating
`OneParamSubgroup G`, `DiffOp1 G`, `Additive (PontryaginDual G →ₜ* Multiplicative ℝ)`, and
`Additive (PontryaginDual G →ₜ* PontryaginDual (Multiplicative ℝ))`. -/
theorem sigmaLinearEquiv_diagram_comm :
    (partialDerivEquiv G).trans
        ((sigmaLinearEquiv G).trans (homRealCLE (PontryaginDual G)).toLinearEquiv) =
      (dualCompositionCLE G).toLinearEquiv := by
  apply LinearEquiv.ext
  intro a
  change homRealCLE (PontryaginDual G) (sigmaLinearEquiv G (partialDerivEquiv G a)) =
    dualCompositionCLE G a
  rw [sigmaLinearEquiv_apply, homRealCLE_apply, toMul_ofMul,
    homRealEquiv_sigmaMap_partialDerivEquiv, dualCompositionCLE_apply]

end UnconditionalOneParamDiff

/-! ### Section 5: Concrete Nontriviality Witnesses -/

section Witnesses

/-- Concrete nontriviality witness for `pontryaginDualityEquiv` on `Circle`: the bidual image of
`-1 : Circle` is nontrivial. -/
theorem pontryaginDualityEquiv_circle_neg_one_ne_one :
    pontryaginDualityEquiv Circle (-1 : Circle) ≠ 1 := by
  intro h
  have h1 : (-1 : Circle) = 1 :=
    (pontryaginDualityEquiv Circle).injective (h.trans (_root_.map_one _).symm)
  have hcoe : ((-1 : Circle) : ℂ) = ((1 : Circle) : ℂ) := congrArg Subtype.val h1
  norm_num at hcoe

/-- Concrete evaluation witness for `sigmaLinearEquiv` on `Multiplicative ℝ`: the canonical
differential operator `partialDerivEquiv (Multiplicative ℝ) realIdOneParam` maps under
`sigmaLinearEquiv` to `realFourierMulEquiv.symm`. -/
theorem sigmaLinearEquiv_multiplicativeReal_realIdOneParam :
    sigmaLinearEquiv (Multiplicative ℝ) (partialDerivEquiv (Multiplicative ℝ) realIdOneParam) =
      Additive.ofMul (ContinuousMonoidHom.toContinuousMonoidHom realFourierMulEquiv.symm) := by
  apply Additive.toMul.injective
  refine ContinuousMonoidHom.ext fun χ ↦ ?_
  rw [sigmaLinearEquiv_apply, toMul_ofMul, toMul_ofMul]
  have hχ : realFourierChar (Multiplicative.toAdd (realFourierMulEquiv.symm χ)) = χ :=
    realFourierChar_realFourierMulEquiv_symm χ
  conv_lhs => rw [← hχ]
  rw [sigmaMap_realIdOneParam_realFourierChar, ofAdd_toAdd]
  rfl

end Witnesses

end PontryaginDual
