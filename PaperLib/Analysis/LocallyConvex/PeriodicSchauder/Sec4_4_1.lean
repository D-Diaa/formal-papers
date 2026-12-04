/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.LocallyConvex.PeriodicSchauder.Sec4_4_1.ExpSchwartz
public import PaperLib.Analysis.LocallyConvex.PeriodicSchauder.Sec4_4_1.MellinPosReal
public import PaperLib.Analysis.LocallyConvex.PeriodicSchauder.Sec4_4_1.ModulatedGroup
public import PaperLib.Analysis.LocallyConvex.PeriodicSchauder.Sec4_4_1.ModulatedSchwartz
public import Mathlib.MeasureTheory.Group.Circle

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Complements on the Mellin Transform on $\mathcal{S}_I(G)$

This module reconciles the Mellin transform across changes of variables and linear topological
isomorphisms on the space $\mathcal{S}_I(G)$ of $I$-exponentially decaying Schwartz–Bruhat
functions on an $\mathbb{R}_{>0}$-modulated locally compact Hausdorff second-countable abelian
group `M : ModulatedGroup G`.

## Main declarations

* `MeasureTheory.ModulatedGroup.modulatedMellin`: the global Mellin transform
  $$\mathcal{M}(\phi)(c) := \int_G \phi(g)\, c(g)\, \mathrm{d}\mu(g)$$
  for a pushforward product Haar measure $\mu = (\Phi_\tau)_*(\frac{\mathrm{d}t}{t} \otimes \mu_1)$
  allowing arbitrary positive volume $\mu_1(G_1) > 0$ (not necessarily $1$).
* `MeasureTheory.ModulatedGroup.integrable_modulatedMellin_integrand`: absolute integrability of
  `g ↦ ϕ(g) * c(g)` for every `ϕ : ModulatedSchwartz M I` and `c = χ · |·|_G^s` with `s.re ∈ I`.
* `MeasureTheory.ModulatedGroup.modulatedMellin_translate`,
  `MeasureTheory.ModulatedGroup.modulatedMellin_translate_unitary`: left translation by `γ ∈ G`
  multiplies the Mellin transform by `c(γ)`; for `π` with `|π|_G = q⁻¹`, it multiplies by
  `χ(π) q^{-s}`.
* `MeasureTheory.ModulatedGroup.modulatedMellin_eq_isotypicProj`,
  `MeasureTheory.ModulatedGroup.modulatedMellin_isotypic_eq_zero_of_ne`: reduction of
  $\mathcal{M}(\phi)(\chi |\cdot|_G^s)$ to the $\omega$-isotypic projection $P_\omega \phi$
  ($\omega = \chi|_{G_1}$) and orthogonality vanishing on $\mathcal{S}_I(G)(\omega')$ for
  $\omega' \neq \omega$.
* `MeasureTheory.ModulatedGroup.isotypicMellinCLE`: the linear topological isomorphism
  $$\mathcal{M}_\chi : \mathcal{S}_I(G)(\omega) \xrightarrow{\;\sim\;} \mathcal{AS}(C_I)$$
  matching the global Mellin integral on `C_I`.
* `MeasureTheory.ModulatedGroup.rightVerticalCLE`: the linear topological automorphism
  $V_{\mu_1, \chi} : \mathcal{AS}(C_I) \xrightarrow{\sim} \mathcal{AS}(C_I)$ sending
  $F \mapsto (s \mapsto \mu_1(G_1)^{-1} F(s - i x_0))$.
* `MeasureTheory.ModulatedGroup.diagram_4_4_1_3_comm`: exact commutativity of the Mellin
  change-of-variables diagram,
  $$V_{\mu_1, \chi} \circ \mathcal{M}_\chi = \mathcal{M}_{\mathbb{R}_{>0}} \circ \tau^*.$$
* `MeasureTheory.ModulatedGroup.mellinPosReal_comp_isotypicPullbackCLE_translate`,
  `MeasureTheory.ModulatedGroup.rightVerticalCLE_mulCpow_compat`,
  `MeasureTheory.ModulatedGroup.isotypicMellinCLE_translate` (translation equivariance), and
  `MeasureTheory.ModulatedGroup.isotypicMellinCLE_translate_normOne` ($G_1$-equivariance with
  respect to the 1-dimensional representation $\mathbb{C}(\omega)$).
* `MeasureTheory.ModulatedGroup.integrable_sq_mul_hardySobolevWeight`: weighted $L^2$ inclusion
  of $\mathcal{S}_I(G)$ into the Hardy–Sobolev space $W_{[-\alpha, \alpha]}^{s, 2}(G)$.
* Concrete examples on `ℝ≥0ˣ × Circle` (with non-unit volume $\mu_1(G_1) = 2 \neq 1$, $x_0 = 1$,
  $\omega \neq 1$, $q = 2$, and strictly nonzero Mellin transform) and on the idele class group
  `IdeleClassGroup (𝓞 K) K` of any number field `K`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped BigOperators ENNReal NNReal SchwartzMap

namespace MeasureTheory

namespace ModulatedGroup

section GlobalMellin

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- Global Mellin transform on an $\mathbb{R}_{>0}$-modulated group `G`:
`M.modulatedMellin μ₁ ϕ c = ∫ g, ϕ g * c.eval g ∂(M.productHaar μ₁)`
for a finite nonzero Haar measure `μ₁` on `G₁` (allowing `μ₁(G₁) ≠ 1`). -/
def modulatedMellin (M : ModulatedGroup G) (μ₁ : Measure M.normOne)
    (ϕ : G → ℂ) (c : QuasiCharacter G) : ℂ :=
  ∫ g, ϕ g * c.eval g ∂(M.productHaar μ₁)

omit [BorelSpace G] in
theorem modulatedMellin_def (M : ModulatedGroup G) (μ₁ : Measure M.normOne)
    (ϕ : G → ℂ) (c : QuasiCharacter G) :
    M.modulatedMellin μ₁ ϕ c = ∫ g, ϕ g * c.eval g ∂(M.productHaar μ₁) := rfl

/-- Elementary quadratic decay bound for any 1D Schwartz function:
`(1 + u²) * ‖ψ u‖ ≤ seminorm 0 0 ψ + seminorm 2 0 ψ`. -/
private theorem one_add_sq_mul_norm_le_schwartz (ψ : 𝓢(ℝ, ℂ)) (u : ℝ) :
    (1 + u ^ 2) * ‖(ψ : ℝ → ℂ) u‖ ≤
      SchwartzMap.seminorm ℂ 0 0 ψ + SchwartzMap.seminorm ℂ 2 0 ψ := by
  have h0 : ‖(ψ : ℝ → ℂ) u‖ ≤ SchwartzMap.seminorm ℂ 0 0 ψ :=
    SchwartzMap.norm_le_seminorm ℂ ψ u
  have h2 : u ^ 2 * ‖(ψ : ℝ → ℂ) u‖ ≤ SchwartzMap.seminorm ℂ 2 0 ψ := by
    have := SchwartzMap.le_seminorm ℂ 2 0 ψ u
    simpa [Real.norm_eq_abs, sq_abs] using this
  linarith

/-- Pointwise domination of `|exp(a u) * ϕ(τ(exp u) v)|` by the summed Schwartz seminorms of `ϕ`:
`‖(exp(a u) : ℂ) * ϕ(τ(exp u) v)‖ ≤ (P_{a, 0, 0}(ϕ) + P_{a, 2, 0}(ϕ)) / (1 + u²)`. -/
theorem norm_exp_mul_modulatedSchwartz_le {I : Set ℝ} (M : ModulatedGroup G)
    (ϕ : ModulatedSchwartz M I) {a : ℝ} (ha : a ∈ I) (u : ℝ) (v : M.normOne) :
    ‖(Real.exp (a * u) : ℂ) * ϕ (M.sectionHom (posRealExp u) * (v : G))‖ ≤
      (ModulatedSchwartz.seminormFamily M I (⟨a, ha⟩, 0, 0) ϕ +
        ModulatedSchwartz.seminormFamily M I (⟨a, ha⟩, 2, 0) ϕ) / (1 + u ^ 2) := by
  have hden : 0 < 1 + u ^ 2 := by positivity
  rw [le_div_iff₀ hden, mul_comm]
  have hrec := (ϕ.hasSum_fourier (M.sectionHom (posRealExp u) * (v : G))).mul_left
    ((Real.exp (a * u) : ℝ) : ℂ)
  have hsum_norm : Summable fun ω : PontryaginDual M.normOne ↦
      ‖(Real.exp (a * u) : ℂ) *
        M.liftIsotypic ω (ϕ.slice ω) (M.sectionHom (posRealExp u) * (v : G))‖ := by
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun ω ↦ ?_)
      (((ϕ.summable_slice_seminorm ⟨a, ha⟩ 0 0).add
        (ϕ.summable_slice_seminorm ⟨a, ha⟩ 2 0)).div_const (1 + u ^ 2))
    rw [M.liftIsotypic_sectionHom_mul, norm_mul, norm_mul, Circle.norm_coe, one_mul,
      ← norm_mul, ← ExpSchwartzPosReal.twistSchwartz_apply (ϕ.slice ω) ha u, le_div_iff₀ hden,
      mul_comm]
    exact one_add_sq_mul_norm_le_schwartz ((ϕ.slice ω).twistSchwartz ha) u
  have hnorm_le : ‖(Real.exp (a * u) : ℂ) * ϕ (M.sectionHom (posRealExp u) * (v : G))‖ ≤
      ∑' ω : PontryaginDual M.normOne,
        ‖(Real.exp (a * u) : ℂ) *
          M.liftIsotypic ω (ϕ.slice ω) (M.sectionHom (posRealExp u) * (v : G))‖ := by
    rw [← hrec.tsum_eq]
    exact norm_tsum_le_tsum_norm hsum_norm
  calc (1 + u ^ 2) * ‖(Real.exp (a * u) : ℂ) * ϕ (M.sectionHom (posRealExp u) * (v : G))‖
      ≤ (1 + u ^ 2) * ∑' ω : PontryaginDual M.normOne,
          ‖(Real.exp (a * u) : ℂ) *
            M.liftIsotypic ω (ϕ.slice ω) (M.sectionHom (posRealExp u) * (v : G))‖ :=
        mul_le_mul_of_nonneg_left hnorm_le hden.le
    _ = ∑' ω : PontryaginDual M.normOne,
          (1 + u ^ 2) * ‖(Real.exp (a * u) : ℂ) *
            M.liftIsotypic ω (ϕ.slice ω) (M.sectionHom (posRealExp u) * (v : G))‖ :=
        tsum_mul_left.symm
    _ ≤ ∑' ω : PontryaginDual M.normOne,
          (ExpSchwartzPosReal.seminormFamily I (⟨a, ha⟩, 0, 0) (ϕ.slice ω) +
            ExpSchwartzPosReal.seminormFamily I (⟨a, ha⟩, 2, 0) (ϕ.slice ω)) := by
        refine (hsum_norm.mul_left (1 + u ^ 2)).tsum_le_tsum (fun ω ↦ ?_)
          ((ϕ.summable_slice_seminorm ⟨a, ha⟩ 0 0).add (ϕ.summable_slice_seminorm ⟨a, ha⟩ 2 0))
        rw [M.liftIsotypic_sectionHom_mul, norm_mul, norm_mul, Circle.norm_coe, one_mul,
          ← norm_mul, ← ExpSchwartzPosReal.twistSchwartz_apply (ϕ.slice ω) ha u]
        exact one_add_sq_mul_norm_le_schwartz ((ϕ.slice ω).twistSchwartz ha) u
    _ = ModulatedSchwartz.seminormFamily M I (⟨a, ha⟩, 0, 0) ϕ +
          ModulatedSchwartz.seminormFamily M I (⟨a, ha⟩, 2, 0) ϕ :=
        (ϕ.summable_slice_seminorm ⟨a, ha⟩ 0 0).tsum_add (ϕ.summable_slice_seminorm ⟨a, ha⟩ 2 0)

/-- **Absolute integrability of the global Mellin integrand on `G`**: for every
`ϕ : ModulatedSchwartz M I`, finite measure `μ₁` on `G₁`, unitary character `χ : PontryaginDual G`,
and `s : ℂ` with `s.re ∈ I`, the function `g ↦ ϕ(g) * (χ(g) * |g|_G^s)` is integrable against
`M.productHaar μ₁`. -/
theorem integrable_modulatedMellin_integrand {I : Set ℝ} (M : ModulatedGroup G)
    (μ₁ : Measure M.normOne) [IsFiniteMeasure μ₁]
    (ϕ : ModulatedSchwartz M I) (χ : PontryaginDual G) {s : ℂ} (hs : s.re ∈ I) :
    Integrable (fun g : G ↦ ϕ g * (M.shiftQuasiChar s (QuasiCharacter.ofPontryagin χ)).eval g)
      (M.productHaar μ₁) := by
  rw [productHaar_def, M.measurableEmbedding_splitEquiv_symm.integrable_map_iff]
  -- Transport `posRealHaar.prod μ₁` back to `volume.prod μ₁` along `posRealExp × id`.
  let emb : ℝ × M.normOne → ℝ≥0ˣ × M.normOne := Prod.map posRealExp id
  have hemb : MeasurableEmbedding emb :=
    measurableEmbedding_posRealExp.prodMap MeasurableEmbedding.id
  have hprod_eq : posRealHaar.prod μ₁ = (volume.prod μ₁).map emb := by
    rw [posRealHaar_def, ← Measure.map_id (μ := μ₁), Measure.map_prod_map _ _
      measurable_posRealExp measurable_id]
    simp [emb]
  rw [hprod_eq, hemb.integrable_map_iff]
  let C : ℝ := ModulatedSchwartz.seminormFamily M I (⟨s.re, hs⟩, 0, 0) ϕ +
    ModulatedSchwartz.seminormFamily M I (⟨s.re, hs⟩, 2, 0) ϕ
  have hdom : Integrable (fun p : ℝ × M.normOne ↦ C / (1 + p.1 ^ 2)) (volume.prod μ₁) := by
    have h1 : Integrable (fun u : ℝ ↦ C / (1 + u ^ 2)) volume := by
      simpa [div_eq_mul_inv] using integrable_inv_one_add_sq.const_mul C
    have h2 : Integrable (fun _ : M.normOne ↦ (1 : ℝ)) μ₁ := integrable_const 1
    simpa [mul_one] using h1.mul_prod h2
  have hcont : Continuous (fun p : ℝ × M.normOne ↦
      ϕ (M.sectionHom (posRealExp p.1) * (p.2 : G)) *
        (M.shiftQuasiChar s (QuasiCharacter.ofPontryagin χ)).eval
          (M.sectionHom (posRealExp p.1) * (p.2 : G))) := by
    have harg : Continuous (fun p : ℝ × M.normOne ↦ M.sectionHom (posRealExp p.1) * (p.2 : G)) :=
      (M.sectionHom.continuous.comp (continuous_posRealExp.comp continuous_fst)).mul
        (continuous_subtype_val.comp continuous_snd)
    exact (ϕ.continuous.comp harg).mul
      ((M.shiftQuasiChar s (QuasiCharacter.ofPontryagin χ)).continuous_eval.comp harg)
  refine hdom.mono' hcont.aestronglyMeasurable (.of_forall fun ⟨u, v⟩ ↦ ?_)
  change ‖ϕ (M.sectionHom (posRealExp u) * (v : G)) *
      (M.shiftQuasiChar s (QuasiCharacter.ofPontryagin χ)).eval
        (M.sectionHom (posRealExp u) * (v : G))‖ ≤ C / (1 + u ^ 2)
  have hv_norm : M.norm (v : G) = 1 := M.mem_normOne_iff.mp v.2
  have hnv : M.normVal (M.sectionHom (posRealExp u) * (v : G)) = Real.exp u := by
    simp [normVal_def, M.norm_sectionHom, hv_norm]
  have hnorm_eq :
      ‖ϕ (M.sectionHom (posRealExp u) * (v : G)) *
        (M.shiftQuasiChar s (QuasiCharacter.ofPontryagin χ)).eval
          (M.sectionHom (posRealExp u) * (v : G))‖ =
        ‖(Real.exp (s.re * u) : ℂ) * ϕ (M.sectionHom (posRealExp u) * (v : G))‖ := by
    rw [eval_shiftQuasiChar, QuasiCharacter.eval_ofPontryagin, hnv, norm_mul, norm_mul,
      Circle.norm_coe, mul_one, Complex.norm_cpow_eq_rpow_re_of_pos (Real.exp_pos u),
      ← Real.exp_mul, mul_comm u s.re, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _), mul_comm]
  rw [hnorm_eq]
  exact M.norm_exp_mul_modulatedSchwartz_le ϕ hs u v

/-! ### Translation equivariance and isotypic reduction -/

/-- Left translation by any `γ ∈ G` multiplies the global Mellin transform at a continuous
quasi-character `c` by `c(γ)`. -/
theorem modulatedMellin_translate (M : ModulatedGroup G)
    (μ₁ : Measure M.normOne) [SFinite μ₁] [μ₁.IsMulLeftInvariant]
    (γ : G) (ϕ : G → ℂ) (c : QuasiCharacter G) :
    M.modulatedMellin μ₁ (fun g ↦ ϕ (γ⁻¹ * g)) c = c.eval γ * M.modulatedMellin μ₁ ϕ c := by
  let _ : (M.productHaar μ₁).IsMulLeftInvariant := M.isMulLeftInvariant_productHaar μ₁
  rw [modulatedMellin_def, modulatedMellin_def]
  have hshift := (MeasureTheory.integral_mul_left_eq_self (μ := M.productHaar μ₁)
    (fun g ↦ ϕ (γ⁻¹ * g) * c.eval g) γ).symm
  rw [hshift]
  have hfun : (fun g : G ↦ ϕ (γ⁻¹ * (γ * g)) * c.eval (γ * g)) =
      fun g ↦ c.eval γ * (ϕ g * c.eval g) := by
    ext g
    rw [inv_mul_cancel_left, c.eval_mul]
    ring
  rw [hfun, integral_const_mul]

/-- Translation equivariance on $\mathcal{S}_I(G)$: for `π ∈ G` with `|π|_G = q⁻¹`, left
translation by `π` multiplies `M.modulatedMellin μ₁ ϕ (χ · |·|_G^s)` by `χ(π) * q^{-s}`. -/
theorem modulatedMellin_translate_unitary {I : Set ℝ} (M : ModulatedGroup G)
    (μ₁ : Measure M.normOne) [SFinite μ₁] [μ₁.IsMulLeftInvariant]
    (ϕ : ModulatedSchwartz M I) (χ : PontryaginDual G) {π : G} {q : ℝ≥0ˣ} (hπ : M.norm π = q⁻¹)
    (s : ℂ) :
    M.modulatedMellin μ₁ (ModulatedSchwartz.translateCLE M I π ϕ)
        (M.shiftQuasiChar s (QuasiCharacter.ofPontryagin χ)) =
      (χ π : ℂ) * (posRealVal q : ℂ) ^ (-s) *
        M.modulatedMellin μ₁ ϕ (M.shiftQuasiChar s (QuasiCharacter.ofPontryagin χ)) := by
  have h := M.modulatedMellin_translate μ₁ π ϕ
    (M.shiftQuasiChar s (QuasiCharacter.ofPontryagin χ))
  change M.modulatedMellin μ₁ (fun g ↦ ϕ (π⁻¹ * g))
      (M.shiftQuasiChar s (QuasiCharacter.ofPontryagin χ)) = _
  rw [h, eval_shiftQuasiChar, QuasiCharacter.eval_ofPontryagin, normVal_def, hπ, posRealVal_inv,
    Complex.ofReal_inv, Complex.inv_cpow_eq_ite, ite_eq_right (by
      rw [Complex.arg_ofReal_of_nonneg (posRealVal_pos q).le]
      exact Real.pi_ne_zero.symm), ← Complex.cpow_neg]
  ring

/-- **Reduction of the global Mellin integral on $\mathcal{S}_I(G)$ to the $\omega$-Fourier slice**:
for every `ϕ : ModulatedSchwartz M I`, finite left-invariant measure `μ₁` on `G₁`, unitary
character `χ : PontryaginDual G` with `ω = χ|_{G₁}` and section frequency `x₀`, and `s.re ∈ I`:
`M.modulatedMellin μ₁ ϕ (χ · |·|_G^s) = μ₁(G₁) * ∫ t, (ϕ.slice ω t) * t^{s + i x₀} dt/t`. -/
theorem modulatedMellin_eq_normOneVolume_mul_mellinPosReal {I : Set ℝ} (M : ModulatedGroup G)
    (μ₁ : Measure M.normOne) [IsFiniteMeasure μ₁] [μ₁.IsMulLeftInvariant]
    (ϕ : ModulatedSchwartz M I) (χ : PontryaginDual G) {s : ℂ} (hs : s.re ∈ I) :
    M.modulatedMellin μ₁ ϕ (M.shiftQuasiChar s (QuasiCharacter.ofPontryagin χ)) =
      (M.normOneVolume μ₁ : ℂ) *
        ∫ t, ϕ.slice (M.restrictNormOne (QuasiCharacter.ofPontryagin χ)) t *
          (posRealVal t : ℂ) ^ (s + (M.unitarySectionFreq χ : ℂ) * Complex.I) ∂posRealHaar := by
  let ω : PontryaginDual M.normOne := M.restrictNormOne (QuasiCharacter.ofPontryagin χ)
  let x₀ : ℝ := M.unitarySectionFreq χ
  have hc_eq : M.shiftQuasiChar s (QuasiCharacter.ofPontryagin χ) =
      M.mkQuasiChar (s + (x₀ : ℂ) * Complex.I) ω := by
    rw [M.ofPontryagin_eq_mkQuasiChar χ, M.shiftQuasiChar_mkQuasiChar]
  have hint := M.integrable_modulatedMellin_integrand μ₁ ϕ χ hs
  rw [modulatedMellin_def, M.integral_productHaar μ₁ hint]
  -- Evaluate the inner `G₁` integral at each `t : ℝ≥0ˣ` using Fourier expansion + `integral_tsum`.
  have hinner : ∀ t : ℝ≥0ˣ,
      (∫ u : M.normOne, ϕ (M.sectionHom t * (u : G)) *
          (M.shiftQuasiChar s (QuasiCharacter.ofPontryagin χ)).eval
            (M.sectionHom t * (u : G)) ∂μ₁) =
        (M.normOneVolume μ₁ : ℂ) *
          (ϕ.slice ω t * (posRealVal t : ℂ) ^ (s + (x₀ : ℂ) * Complex.I)) := by
    intro t
    let fω : PontryaginDual M.normOne → M.normOne → ℂ := fun ω' u ↦
      M.liftIsotypic ω' (ϕ.slice ω') (M.sectionHom t * (u : G)) *
        (M.mkQuasiChar (s + (x₀ : ℂ) * Complex.I) ω).eval (M.sectionHom t * (u : G))
    have hfun_eq : (fun u : M.normOne ↦ ϕ (M.sectionHom t * (u : G)) *
        (M.shiftQuasiChar s (QuasiCharacter.ofPontryagin χ)).eval
          (M.sectionHom t * (u : G))) = fun u ↦ ∑' ω' : PontryaginDual M.normOne, fω ω' u := by
      ext u
      rw [hc_eq, ← ϕ.tsum_fourier_eq (M.sectionHom t * (u : G)), tsum_mul_right]
    rw [hfun_eq]
    have hslice_le : ∀ ω' : PontryaginDual M.normOne,
        ‖ϕ.slice ω' t‖ ≤ Real.exp (-s.re * posRealLog t) *
          ExpSchwartzPosReal.seminormFamily I (⟨s.re, hs⟩, 0, 0) (ϕ.slice ω') := fun ω' ↦ by
      have hle0 := SchwartzMap.norm_le_seminorm ℂ ((ϕ.slice ω').twistSchwartz hs) (posRealLog t)
      rw [ExpSchwartzPosReal.twistSchwartz_apply, posRealExp_posRealLog, norm_mul,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] at hle0
      calc ‖ϕ.slice ω' t‖
          = Real.exp (-s.re * posRealLog t) *
              (Real.exp (s.re * posRealLog t) * ‖ϕ.slice ω' t‖) := by
            rw [← mul_assoc, ← Real.exp_add]
            have h0 : -s.re * posRealLog t + s.re * posRealLog t = 0 := by ring
            rw [h0, Real.exp_zero, one_mul]
        _ ≤ Real.exp (-s.re * posRealLog t) *
              ExpSchwartzPosReal.seminormFamily I (⟨s.re, hs⟩, 0, 0) (ϕ.slice ω') :=
            mul_le_mul_of_nonneg_left hle0 (Real.exp_pos _).le
    have hfω_int : ∀ ω' : PontryaginDual M.normOne, AEStronglyMeasurable (fω ω') μ₁ := fun ω' ↦ by
      have hcont : Continuous (fω ω') := by
        have h1 : Continuous (fun u : M.normOne ↦ (ω' u⁻¹ : ℂ) * ϕ.slice ω' t) :=
          (continuous_subtype_val.comp (ω'.continuous.comp continuous_inv)).mul continuous_const
        have h2 : Continuous (fun u : M.normOne ↦
            (posRealVal t : ℂ) ^ (s + (x₀ : ℂ) * Complex.I) * (ω u : ℂ)) :=
          continuous_const.mul (continuous_subtype_val.comp ω.continuous)
        have hsimp : fω ω' = fun u ↦
            ((ω' u⁻¹ : ℂ) * ϕ.slice ω' t) *
              ((posRealVal t : ℂ) ^ (s + (x₀ : ℂ) * Complex.I) * (ω u : ℂ)) := by
          ext u
          simp only [fω, M.liftIsotypic_sectionHom_mul, QuasiCharacter.eval_mul,
            M.eval_mkQuasiChar_sectionHom, M.eval_mkQuasiChar_normOne]
        rw [hsimp]
        exact h1.mul h2
      exact hcont.aestronglyMeasurable
    have hsum_lint : (∑' ω' : PontryaginDual M.normOne, ∫⁻ u : M.normOne, ‖fω ω' u‖ₑ ∂μ₁) ≠ ∞ := by
      have hterm : ∀ ω' : PontryaginDual M.normOne,
          (∫⁻ u : M.normOne, ‖fω ω' u‖ₑ ∂μ₁) =
            μ₁ Set.univ * ENNReal.ofReal
              (‖ϕ.slice ω' t‖ * ‖(posRealVal t : ℂ) ^ (s + (x₀ : ℂ) * Complex.I)‖) := fun ω' ↦ by
        have hpt : ∀ u : M.normOne, ‖fω ω' u‖ₑ = ENNReal.ofReal
            (‖ϕ.slice ω' t‖ * ‖(posRealVal t : ℂ) ^ (s + (x₀ : ℂ) * Complex.I)‖) := fun u ↦ by
          rw [← ofReal_norm]
          congr 1
          simp only [fω, M.liftIsotypic_sectionHom_mul, QuasiCharacter.eval_mul,
            M.eval_mkQuasiChar_sectionHom, M.eval_mkQuasiChar_normOne, norm_mul, Circle.norm_coe,
            one_mul, mul_one]
        simp_rw [hpt, lintegral_const, mul_comm]
      simp_rw [hterm, ENNReal.tsum_mul_left]
      have hsummable_real : Summable fun ω' : PontryaginDual M.normOne ↦
          ‖ϕ.slice ω' t‖ * ‖(posRealVal t : ℂ) ^ (s + (x₀ : ℂ) * Complex.I)‖ := by
        let c_t : ℝ := Real.exp (-s.re * posRealLog t) *
          ‖(posRealVal t : ℂ) ^ (s + (x₀ : ℂ) * Complex.I)‖
        refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun ω' ↦ ?_)
          ((ϕ.summable_slice_seminorm ⟨s.re, hs⟩ 0 0).mul_left c_t)
        calc ‖ϕ.slice ω' t‖ * ‖(posRealVal t : ℂ) ^ (s + (x₀ : ℂ) * Complex.I)‖
            ≤ (Real.exp (-s.re * posRealLog t) *
                ExpSchwartzPosReal.seminormFamily I (⟨s.re, hs⟩, 0, 0) (ϕ.slice ω')) *
                ‖(posRealVal t : ℂ) ^ (s + (x₀ : ℂ) * Complex.I)‖ :=
              mul_le_mul_of_nonneg_right (hslice_le ω') (norm_nonneg _)
          _ = c_t * ExpSchwartzPosReal.seminormFamily I (⟨s.re, hs⟩, 0, 0) (ϕ.slice ω') := by
              dsimp [c_t]; ring
      have htsum_ne : (∑' ω' : PontryaginDual M.normOne,
          ENNReal.ofReal
            (‖ϕ.slice ω' t‖ * ‖(posRealVal t : ℂ) ^ (s + (x₀ : ℂ) * Complex.I)‖)) ≠ ∞ := by
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hsummable_real]
        exact ENNReal.ofReal_ne_top
      exact ENNReal.mul_ne_top (measure_ne_top μ₁ Set.univ) htsum_ne
    -- Restrict the `tsum` to the countable support of the summable `(s.re, 0, 0)` slice seminorms.
    let S : Set (PontryaginDual M.normOne) :=
      Function.support fun ω' ↦ ExpSchwartzPosReal.seminormFamily I (⟨s.re, hs⟩, 0, 0) (ϕ.slice ω')
    have : Countable S := (ϕ.summable_slice_seminorm ⟨s.re, hs⟩ 0 0).countable_support.to_subtype
    have hzero_off : ∀ ω' ∉ S, ∀ u : M.normOne, fω ω' u = 0 := by
      intro ω' hω' u
      have hsem0 : ExpSchwartzPosReal.seminormFamily I (⟨s.re, hs⟩, 0, 0) (ϕ.slice ω') = 0 :=
        Function.notMem_support.mp hω'
      have hnorm0 : ‖ϕ.slice ω' t‖ = 0 :=
        le_antisymm (by simpa [hsem0] using hslice_le ω') (norm_nonneg _)
      have hval0 : ϕ.slice ω' t = 0 := norm_eq_zero.mp hnorm0
      simp only [fω, M.liftIsotypic_sectionHom_mul, hval0, mul_zero, zero_mul]
    have htsum_sub : ∀ u : M.normOne,
        (∑' ω' : PontryaginDual M.normOne, fω ω' u) = ∑' ω' : S, fω ω'.1 u := fun u ↦
      (tsum_subtype_eq_of_support_subset fun ω' hne ↦ by
        by_contra hnot; exact hne (hzero_off ω' hnot u)).symm
    have hsum_lint_S : (∑' ω' : S, ∫⁻ u : M.normOne, ‖fω ω'.1 u‖ₑ ∂μ₁) ≠ ∞ :=
      ne_top_of_le_ne_top hsum_lint
        (tsum_comp_le_tsum_of_injective Subtype.val_injective
          (fun ω' : PontryaginDual M.normOne ↦ ∫⁻ u : M.normOne, ‖fω ω' u‖ₑ ∂μ₁))
    have hint_tsum_eq :
        (∫ u : M.normOne, ∑' ω' : PontryaginDual M.normOne, fω ω' u ∂μ₁) =
          ∑' ω' : PontryaginDual M.normOne, ∫ u : M.normOne, fω ω' u ∂μ₁ := by
      simp_rw [htsum_sub]
      rw [integral_tsum (fun ω' : S ↦ hfω_int ω'.1) hsum_lint_S]
      refine tsum_subtype_eq_of_support_subset (f := fun ω' ↦ ∫ u : M.normOne, fω ω' u ∂μ₁)
        fun ω' hne ↦ by
          by_contra hnot
          apply hne
          change (∫ u : M.normOne, fω ω' u ∂μ₁) = 0
          have hz : (fun u : M.normOne ↦ fω ω' u) = fun _ ↦ (0 : ℂ) := funext (hzero_off ω' hnot)
          rw [hz, integral_zero]
    rw [hint_tsum_eq, tsum_eq_single ω]
    · have hself : fω ω = fun _ ↦
          ϕ.slice ω t * (posRealVal t : ℂ) ^ (s + (x₀ : ℂ) * Complex.I) := by
        ext u
        simp only [fω, M.liftIsotypic_sectionHom_mul, QuasiCharacter.eval_mul,
          M.eval_mkQuasiChar_sectionHom, M.eval_mkQuasiChar_normOne]
        have hcancel : (ω u⁻¹ : ℂ) * (ω u : ℂ) = 1 := by
          rw [← Circle.coe_mul, ← map_mul, inv_mul_cancel, map_one, Circle.coe_one]
        calc (ω u⁻¹ : ℂ) * ϕ.slice ω t *
              ((posRealVal t : ℂ) ^ (s + (x₀ : ℂ) * Complex.I) * (ω u : ℂ))
            = ((ω u⁻¹ : ℂ) * (ω u : ℂ)) *
                (ϕ.slice ω t * (posRealVal t : ℂ) ^ (s + (x₀ : ℂ) * Complex.I)) := by ring
          _ = ϕ.slice ω t * (posRealVal t : ℂ) ^ (s + (x₀ : ℂ) * Complex.I) := by
              rw [hcancel, one_mul]
      rw [hself, integral_const, normOneVolume_def, Complex.real_smul]
    · intro ω' hne
      have hne_fun : fω ω' = fun u ↦
          (ϕ.slice ω' t * (posRealVal t : ℂ) ^ (s + (x₀ : ℂ) * Complex.I)) *
            ((ω' u⁻¹ : ℂ) * (ω u : ℂ)) := by
        ext u
        simp only [fω, M.liftIsotypic_sectionHom_mul, QuasiCharacter.eval_mul,
          M.eval_mkQuasiChar_sectionHom, M.eval_mkQuasiChar_normOne]
        ring
      rw [hne_fun, integral_const_mul,
        M.integral_pontryagin_inv_mul_eq_zero_of_ne μ₁ hne, mul_zero]
  simp_rw [hinner, integral_const_mul]
  rfl

/-- The global Mellin transform at `χ · |·|_G^s` depends only on the `ω`-isotypic projection
`P_ω ϕ` (where `ω = χ|_{G₁}`). -/
theorem modulatedMellin_eq_isotypicProj {I : Set ℝ} (M : ModulatedGroup G)
    (μ₁ : Measure M.normOne) [IsFiniteMeasure μ₁] [μ₁.IsMulLeftInvariant]
    (hI : I.Nonempty) (ϕ : ModulatedSchwartz M I) (χ : PontryaginDual G) {s : ℂ} (hs : s.re ∈ I) :
    M.modulatedMellin μ₁ ϕ (M.shiftQuasiChar s (QuasiCharacter.ofPontryagin χ)) =
      M.modulatedMellin μ₁
        (ModulatedSchwartz.isotypicProjCLM M hI
          (M.restrictNormOne (QuasiCharacter.ofPontryagin χ)) ϕ)
        (M.shiftQuasiChar s (QuasiCharacter.ofPontryagin χ)) := by
  rw [M.modulatedMellin_eq_normOneVolume_mul_mellinPosReal μ₁ ϕ χ hs,
    M.modulatedMellin_eq_normOneVolume_mul_mellinPosReal μ₁ _ χ hs]
  congr 2
  ext t
  congr 1
  change ϕ.slice (M.restrictNormOne (QuasiCharacter.ofPontryagin χ)) t =
    (ModulatedSchwartz.ofIsotypic M hI (M.restrictNormOne (QuasiCharacter.ofPontryagin χ))
      (ϕ.slice (M.restrictNormOne (QuasiCharacter.ofPontryagin χ)))).slice
        (M.restrictNormOne (QuasiCharacter.ofPontryagin χ)) t
  rw [ModulatedSchwartz.slice_ofIsotypic_self]

/-- **Orthogonality vanishing on distinct isotypic components**: if `ϕ ∈ S_I(G)(ω')` with
`ω' ≠ χ|_{G₁}`, then `M.modulatedMellin μ₁ ϕ (χ · |·|_G^s) = 0`. -/
theorem modulatedMellin_isotypic_eq_zero_of_ne {I : Set ℝ} (M : ModulatedGroup G)
    (μ₁ : Measure M.normOne) [IsFiniteMeasure μ₁] [μ₁.IsMulLeftInvariant]
    {ω' : PontryaginDual M.normOne} {ϕ : ModulatedSchwartz M I}
    (hϕ : ϕ ∈ ModulatedSchwartz.isotypicSubmodule M I ω')
    (χ : PontryaginDual G) (hne : ω' ≠ M.restrictNormOne (QuasiCharacter.ofPontryagin χ))
    {s : ℂ} (hs : s.re ∈ I) :
    M.modulatedMellin μ₁ ϕ (M.shiftQuasiChar s (QuasiCharacter.ofPontryagin χ)) = 0 := by
  rw [M.modulatedMellin_eq_normOneVolume_mul_mellinPosReal μ₁ ϕ χ hs,
    ModulatedSchwartz.slice_eq_zero_of_mem_of_ne hne.symm hϕ]
  simp

/-! ### Isotypic Mellin isomorphism and change-of-variables diagram -/

/-- Scalar multiplication by a nonzero complex number `c ≠ 0` as a continuous linear automorphism
of `AnalyticSchwartzStrip I`. -/
def analyticStripScaleCLE (I : Set ℝ) {c : ℂ} (hc : c ≠ 0) :
    AnalyticSchwartzStrip I ≃L[ℂ] AnalyticSchwartzStrip I where
  toFun F := c • F
  map_add' F₁ F₂ := smul_add c F₁ F₂
  map_smul' a F := by
    change c • (a • F) = a • (c • F)
    rw [smul_comm]
  invFun F := c⁻¹ • F
  left_inv F := by
    change c⁻¹ • (c • F) = F
    rw [smul_smul, inv_mul_cancel₀ hc, one_smul]
  right_inv F := by
    change c • (c⁻¹ • F) = F
    rw [smul_smul, mul_inv_cancel₀ hc, one_smul]
  continuous_toFun := continuous_const_smul c
  continuous_invFun := continuous_const_smul c⁻¹

@[simp, grind =]
theorem analyticStripScaleCLE_apply (I : Set ℝ) {c : ℂ} (hc : c ≠ 0)
    (F : AnalyticSchwartzStrip I) (s : ℂ) :
    analyticStripScaleCLE I hc F s = c * F s :=
  AnalyticSchwartzStrip.smul_apply c F s

@[simp, grind =]
theorem analyticStripScaleCLE_symm_apply (I : Set ℝ) {c : ℂ} (hc : c ≠ 0)
    (F : AnalyticSchwartzStrip I) (s : ℂ) :
    (analyticStripScaleCLE I hc).symm F s = c⁻¹ * F s :=
  AnalyticSchwartzStrip.smul_apply c⁻¹ F s

/-- Linear topological isomorphism
$\mathcal{M}_\chi : \mathcal{S}_I(G)(\omega) \xrightarrow{\sim} \mathcal{AS}(C_I)$ sending
`ϕ ∈ S_I(G)(χ|_{G₁})` to the strip-analytic function
`s ↦ M.modulatedMellin μ₁ ϕ (χ · |·|_G^s)`, allowing arbitrary positive volume `μ₁(G₁) > 0`. -/
def isotypicMellinCLE {I : Set ℝ} (M : ModulatedGroup G)
    (μ₁ : Measure M.normOne) (hμ₁_pos : 0 < M.normOneVolume μ₁)
    (hI_open : IsOpen I) (hI_nonempty : I.Nonempty) (hI_conv : Convex ℝ I)
    (χ : PontryaginDual G) :
    ModulatedSchwartz.isotypicSubmodule M I (M.restrictNormOne (QuasiCharacter.ofPontryagin χ))
      ≃L[ℂ] AnalyticSchwartzStrip I :=
  ((ModulatedSchwartz.isotypicPullbackCLE M hI_nonempty
      (M.restrictNormOne (QuasiCharacter.ofPontryagin χ))).trans
    (mellinPosRealCLE hI_open hI_nonempty hI_conv)).trans
    ((AnalyticSchwartzStrip.shiftImCLE I (M.unitarySectionFreq χ)).trans
      (analyticStripScaleCLE I (Complex.ofReal_ne_zero.mpr hμ₁_pos.ne')))

/-- Pointwise evaluation of `isotypicMellinCLE`: on `s ∈ C_I`, it coincides identically with the
global Mellin integral `M.modulatedMellin μ₁ ϕ (χ · |·|_G^s)`. -/
theorem isotypicMellinCLE_apply_of_mem {I : Set ℝ} (M : ModulatedGroup G)
    (μ₁ : Measure M.normOne) [IsFiniteMeasure μ₁] [μ₁.IsMulLeftInvariant]
    (hμ₁_pos : 0 < M.normOneVolume μ₁)
    (hI_open : IsOpen I) (hI_nonempty : I.Nonempty) (hI_conv : Convex ℝ I)
    (χ : PontryaginDual G)
    (ϕ : ModulatedSchwartz.isotypicSubmodule M I
      (M.restrictNormOne (QuasiCharacter.ofPontryagin χ)))
    {s : ℂ} (hs : s.re ∈ I) :
    M.isotypicMellinCLE μ₁ hμ₁_pos hI_open hI_nonempty hI_conv χ ϕ s =
      M.modulatedMellin μ₁ ϕ.1 (M.shiftQuasiChar s (QuasiCharacter.ofPontryagin χ)) := by
  have hs' : (s + (M.unitarySectionFreq χ : ℂ) * Complex.I).re ∈ I := by simpa using hs
  rw [M.modulatedMellin_eq_normOneVolume_mul_mellinPosReal μ₁ ϕ.1 χ hs]
  simp only [isotypicMellinCLE, ContinuousLinearEquiv.trans_apply, analyticStripScaleCLE_apply,
    AnalyticSchwartzStrip.shiftImCLE_apply,
    mellinPosRealCLE_apply_of_mem hI_open hI_nonempty hI_conv _ hs']
  congr 1

/-- Linear topological automorphism
$V_{\mu_1, \chi} : \mathcal{AS}(C_I) \xrightarrow{\sim} \mathcal{AS}(C_I)$ sending
`F ↦ (s ↦ μ₁(G₁)⁻¹ * F (s - i x₀))`, where `x₀ = M.unitarySectionFreq χ`. -/
def rightVerticalCLE (M : ModulatedGroup G)
    (μ₁ : Measure M.normOne) (hμ₁_pos : 0 < M.normOneVolume μ₁) (I : Set ℝ)
    (χ : PontryaginDual G) :
    AnalyticSchwartzStrip I ≃L[ℂ] AnalyticSchwartzStrip I :=
  (analyticStripScaleCLE I (Complex.ofReal_ne_zero.mpr hμ₁_pos.ne')).symm.trans
    (AnalyticSchwartzStrip.shiftImCLE I (-(M.unitarySectionFreq χ)))

omit [BorelSpace G] in
@[simp, grind =]
theorem rightVerticalCLE_apply (M : ModulatedGroup G)
    (μ₁ : Measure M.normOne) (hμ₁_pos : 0 < M.normOneVolume μ₁) (I : Set ℝ)
    (χ : PontryaginDual G) (F : AnalyticSchwartzStrip I) (s : ℂ) :
    M.rightVerticalCLE μ₁ hμ₁_pos I χ F s =
      ((M.normOneVolume μ₁ : ℂ))⁻¹ * F (s - (M.unitarySectionFreq χ : ℂ) * Complex.I) := by
  simp only [rightVerticalCLE, ContinuousLinearEquiv.trans_apply,
    AnalyticSchwartzStrip.shiftImCLE_apply, analyticStripScaleCLE_symm_apply]
  congr 2
  push_cast
  ring

/-- Commutativity of the Mellin change-of-variables diagram as linear topological isomorphisms:
$$V_{\mu_1, \chi} \circ \mathcal{M}_\chi = \mathcal{M}_{\mathbb{R}_{>0}} \circ \tau^*.$$ -/
theorem diagram_4_4_1_3_comm {I : Set ℝ} (M : ModulatedGroup G)
    (μ₁ : Measure M.normOne) (hμ₁_pos : 0 < M.normOneVolume μ₁)
    (hI_open : IsOpen I) (hI_nonempty : I.Nonempty) (hI_conv : Convex ℝ I)
    (χ : PontryaginDual G) :
    (M.isotypicMellinCLE μ₁ hμ₁_pos hI_open hI_nonempty hI_conv χ).trans
      (M.rightVerticalCLE μ₁ hμ₁_pos I χ) =
    (ModulatedSchwartz.isotypicPullbackCLE M hI_nonempty
      (M.restrictNormOne (QuasiCharacter.ofPontryagin χ))).trans
      (mellinPosRealCLE hI_open hI_nonempty hI_conv) := by
  ext ϕ s
  change ((M.isotypicMellinCLE μ₁ hμ₁_pos hI_open hI_nonempty hI_conv χ).trans
      (M.rightVerticalCLE μ₁ hμ₁_pos I χ) ϕ) s =
    ((ModulatedSchwartz.isotypicPullbackCLE M hI_nonempty
        (M.restrictNormOne (QuasiCharacter.ofPontryagin χ))).trans
      (mellinPosRealCLE hI_open hI_nonempty hI_conv) ϕ) s
  simp only [ContinuousLinearEquiv.trans_apply, isotypicMellinCLE, rightVerticalCLE_apply,
    analyticStripScaleCLE_apply, AnalyticSchwartzStrip.shiftImCLE_apply]
  have hne : (M.normOneVolume μ₁ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hμ₁_pos.ne'
  rw [← mul_assoc, inv_mul_cancel₀ hne, one_mul]
  congr 1
  ring

/-- Pointwise form of the Mellin change-of-variables identity for every `ϕ ∈ S_I(G)(χ|_{G₁})`
and `s ∈ C_I`. -/
theorem diagram_4_4_1_3_comm_apply {I : Set ℝ} (M : ModulatedGroup G)
    (μ₁ : Measure M.normOne) (hμ₁_pos : 0 < M.normOneVolume μ₁)
    (hI_open : IsOpen I) (hI_nonempty : I.Nonempty) (hI_conv : Convex ℝ I)
    (χ : PontryaginDual G)
    (ϕ : ModulatedSchwartz.isotypicSubmodule M I
      (M.restrictNormOne (QuasiCharacter.ofPontryagin χ))) (s : ℂ) :
    M.rightVerticalCLE μ₁ hμ₁_pos I χ
      (M.isotypicMellinCLE μ₁ hμ₁_pos hI_open hI_nonempty hI_conv χ ϕ) s =
    mellinPosRealCLE hI_open hI_nonempty hI_conv
      (ModulatedSchwartz.isotypicPullbackCLE M hI_nonempty
        (M.restrictNormOne (QuasiCharacter.ofPontryagin χ)) ϕ) s := by
  have h := congrArg (fun e ↦ e ϕ s)
    (M.diagram_4_4_1_3_comm μ₁ hμ₁_pos hI_open hI_nonempty hI_conv χ)
  simpa only [ContinuousLinearEquiv.trans_apply] using h

/-- The composite `M_{ℝ_{>0}} ∘ τ*` intertwines left translation by `π ∈ G` (corresponding under
`τ` to `(q⁻¹, u) ∈ ℝ_{>0} × G₁` with `|π|_G = q⁻¹`, `u = τ(q) π`) with multiplication by
`ω(u) * q^{-s}` on `AS(C_I)`. -/
theorem mellinPosReal_comp_isotypicPullbackCLE_translate {I : Set ℝ} (M : ModulatedGroup G)
    (hI_open : IsOpen I) (hI_nonempty : I.Nonempty) (hI_conv : Convex ℝ I)
    (ω : PontryaginDual M.normOne) {π : G} {q : ℝ≥0ˣ} (hπ : M.norm π = q⁻¹)
    (ϕ : ModulatedSchwartz.isotypicSubmodule M I ω) (s : ℂ) :
    mellinPosRealCLE hI_open hI_nonempty hI_conv
      (ModulatedSchwartz.isotypicPullbackCLE M hI_nonempty ω
        (ModulatedSchwartz.isotypicTranslateCLE M I ω π ϕ)) s =
    (ω (M.normOnePart π) : ℂ) * (posRealVal q : ℂ) ^ (-s) *
      mellinPosRealCLE hI_open hI_nonempty hI_conv
        (ModulatedSchwartz.isotypicPullbackCLE M hI_nonempty ω ϕ) s := by
  rw [ModulatedSchwartz.isotypicPullbackCLE_translate M hI_nonempty ω hπ ϕ, map_smul,
    AnalyticSchwartzStrip.smul_apply, mellinPosRealCLE_translate_inv hI_open hI_nonempty hI_conv q,
    mul_assoc]

omit [BorelSpace G] in
/-- The vertical automorphism `V_{μ₁, χ}` intertwines multiplication by `χ(π) * q^{-s}` with
multiplication by `ω(u) * q^{-s}` on `AS(C_I)`, using
`χ(π) q^{-s + i x₀} = χ(τ(q) π) χ(τ(q)⁻¹) q^{-s + i x₀} = ω(u) q^{-s}`. -/
theorem rightVerticalCLE_mulCpow_compat {I : Set ℝ} (M : ModulatedGroup G)
    (μ₁ : Measure M.normOne) (hμ₁_pos : 0 < M.normOneVolume μ₁)
    (χ : PontryaginDual G) {π : G} {q : ℝ≥0ˣ} (hπ : M.norm π = q⁻¹)
    (F : AnalyticSchwartzStrip I) :
    M.rightVerticalCLE μ₁ hμ₁_pos I χ
        ((χ π : ℂ) • AnalyticSchwartzStrip.mulCpowCLE I q⁻¹ F) =
      (M.restrictNormOne (QuasiCharacter.ofPontryagin χ) (M.normOnePart π) : ℂ) •
        AnalyticSchwartzStrip.mulCpowCLE I q⁻¹ (M.rightVerticalCLE μ₁ hμ₁_pos I χ F) := by
  ext s
  change M.rightVerticalCLE μ₁ hμ₁_pos I χ
      ((χ π : ℂ) • AnalyticSchwartzStrip.mulCpowCLE I q⁻¹ F) s =
    ((M.restrictNormOne (QuasiCharacter.ofPontryagin χ) (M.normOnePart π) : ℂ) •
      AnalyticSchwartzStrip.mulCpowCLE I q⁻¹ (M.rightVerticalCLE μ₁ hμ₁_pos I χ F)) s
  rw [rightVerticalCLE_apply, AnalyticSchwartzStrip.smul_apply,
    AnalyticSchwartzStrip.mulCpowCLE_inv_apply, AnalyticSchwartzStrip.smul_apply,
    AnalyticSchwartzStrip.mulCpowCLE_inv_apply, rightVerticalCLE_apply]
  have hexp : -(s - (M.unitarySectionFreq χ : ℂ) * Complex.I) =
      -s + (M.unitarySectionFreq χ : ℂ) * Complex.I := by ring
  rw [hexp]
  have hkey := M.unitary_mul_cpow_shift_eq χ hπ s
  change _ = (χ (M.normOnePart π : G) : ℂ) * ((posRealVal q : ℂ) ^ (-s) *
    ((M.normOneVolume μ₁ : ℂ)⁻¹ * F (s - (M.unitarySectionFreq χ : ℂ) * Complex.I)))
  calc (M.normOneVolume μ₁ : ℂ)⁻¹ *
        ((χ π : ℂ) * ((posRealVal q : ℂ) ^ (-s + (M.unitarySectionFreq χ : ℂ) * Complex.I) *
          F (s - (M.unitarySectionFreq χ : ℂ) * Complex.I)))
      = ((χ π : ℂ) * (posRealVal q : ℂ) ^ (-s + (M.unitarySectionFreq χ : ℂ) * Complex.I)) *
          ((M.normOneVolume μ₁ : ℂ)⁻¹ * F (s - (M.unitarySectionFreq χ : ℂ) * Complex.I)) := by
        ring
    _ = ((χ (M.normOnePart π : G) : ℂ) * (posRealVal q : ℂ) ^ (-s)) *
          ((M.normOneVolume μ₁ : ℂ)⁻¹ * F (s - (M.unitarySectionFreq χ : ℂ) * Complex.I)) := by
        rw [hkey]
    _ = (χ (M.normOnePart π : G) : ℂ) * ((posRealVal q : ℂ) ^ (-s) *
          ((M.normOneVolume μ₁ : ℂ)⁻¹ * F (s - (M.unitarySectionFreq χ : ℂ) * Complex.I))) := by
        ring

/-- Translation equivariance of `isotypicMellinCLE`: it intertwines left translation by
`π ∈ G` (`|π|_G = q⁻¹`) on `S_I(G)(χ|_{G₁})` with multiplication by `χ(π) * q^{-s}` on
`AS(C_I)`. -/
theorem isotypicMellinCLE_translate {I : Set ℝ} (M : ModulatedGroup G)
    (μ₁ : Measure M.normOne) (hμ₁_pos : 0 < M.normOneVolume μ₁)
    (hI_open : IsOpen I) (hI_nonempty : I.Nonempty) (hI_conv : Convex ℝ I)
    (χ : PontryaginDual G) {π : G} {q : ℝ≥0ˣ} (hπ : M.norm π = q⁻¹)
    (ϕ : ModulatedSchwartz.isotypicSubmodule M I
      (M.restrictNormOne (QuasiCharacter.ofPontryagin χ))) :
    M.isotypicMellinCLE μ₁ hμ₁_pos hI_open hI_nonempty hI_conv χ
        (ModulatedSchwartz.isotypicTranslateCLE M I
          (M.restrictNormOne (QuasiCharacter.ofPontryagin χ)) π ϕ) =
      (χ π : ℂ) • AnalyticSchwartzStrip.mulCpowCLE I q⁻¹
        (M.isotypicMellinCLE μ₁ hμ₁_pos hI_open hI_nonempty hI_conv χ ϕ) := by
  apply (M.rightVerticalCLE μ₁ hμ₁_pos I χ).injective
  rw [M.rightVerticalCLE_mulCpow_compat μ₁ hμ₁_pos χ hπ]
  ext s
  change M.rightVerticalCLE μ₁ hμ₁_pos I χ
      (M.isotypicMellinCLE μ₁ hμ₁_pos hI_open hI_nonempty hI_conv χ
        (ModulatedSchwartz.isotypicTranslateCLE M I
          (M.restrictNormOne (QuasiCharacter.ofPontryagin χ)) π ϕ)) s =
    ((M.restrictNormOne (QuasiCharacter.ofPontryagin χ) (M.normOnePart π) : ℂ) •
      AnalyticSchwartzStrip.mulCpowCLE I q⁻¹
        (M.rightVerticalCLE μ₁ hμ₁_pos I χ
          (M.isotypicMellinCLE μ₁ hμ₁_pos hI_open hI_nonempty hI_conv χ ϕ))) s
  rw [M.diagram_4_4_1_3_comm_apply μ₁ hμ₁_pos hI_open hI_nonempty hI_conv χ,
    M.mellinPosReal_comp_isotypicPullbackCLE_translate hI_open hI_nonempty hI_conv _ hπ ϕ s,
    AnalyticSchwartzStrip.smul_apply, AnalyticSchwartzStrip.mulCpowCLE_inv_apply,
    M.diagram_4_4_1_3_comm_apply μ₁ hμ₁_pos hI_open hI_nonempty hI_conv χ ϕ s, mul_assoc]

/-- $G_1$-equivariance of `isotypicMellinCLE` with respect to $\mathbb{C}(\omega)$: for every
`u ∈ G₁`, left translation by `u` on `S_I(G)(ω)` corresponds under `isotypicMellinCLE` to scalar
multiplication by `ω(u)` on `AS(C_I)`. -/
theorem isotypicMellinCLE_translate_normOne {I : Set ℝ} (M : ModulatedGroup G)
    (μ₁ : Measure M.normOne) (hμ₁_pos : 0 < M.normOneVolume μ₁)
    (hI_open : IsOpen I) (hI_nonempty : I.Nonempty) (hI_conv : Convex ℝ I)
    (χ : PontryaginDual G) (u : M.normOne)
    (ϕ : ModulatedSchwartz.isotypicSubmodule M I
      (M.restrictNormOne (QuasiCharacter.ofPontryagin χ))) :
    M.isotypicMellinCLE μ₁ hμ₁_pos hI_open hI_nonempty hI_conv χ
        (ModulatedSchwartz.isotypicTranslateCLE M I
          (M.restrictNormOne (QuasiCharacter.ofPontryagin χ)) (u : G) ϕ) =
      (M.restrictNormOne (QuasiCharacter.ofPontryagin χ) u : ℂ) •
        M.isotypicMellinCLE μ₁ hμ₁_pos hI_open hI_nonempty hI_conv χ ϕ := by
  have hu_norm : M.norm (u : G) = (1 : ℝ≥0ˣ)⁻¹ := by
    rw [inv_one]; exact M.mem_normOne_iff.mp u.2
  rw [M.isotypicMellinCLE_translate μ₁ hμ₁_pos hI_open hI_nonempty hI_conv χ hu_norm ϕ]
  ext s
  change ((χ (u : G) : ℂ) • AnalyticSchwartzStrip.mulCpowCLE I (1 : ℝ≥0ˣ)⁻¹
      (M.isotypicMellinCLE μ₁ hμ₁_pos hI_open hI_nonempty hI_conv χ ϕ)) s =
    ((M.restrictNormOne (QuasiCharacter.ofPontryagin χ) u : ℂ) •
      M.isotypicMellinCLE μ₁ hμ₁_pos hI_open hI_nonempty hI_conv χ ϕ) s
  rw [AnalyticSchwartzStrip.smul_apply, AnalyticSchwartzStrip.mulCpowCLE_inv_apply,
    AnalyticSchwartzStrip.smul_apply, posRealVal_one, Complex.ofReal_one, Complex.one_cpow,
    one_mul]
  rfl

/-! ### Weighted $L^2$ Hardy–Sobolev inclusion into $W_{[-\alpha, \alpha]}^{s, 2}(G)$ -/

/-- Every `ϕ : ModulatedSchwartz M I` with `[-α, α] ⊆ I` (`α ≥ 0`) has finite weighted $L^2$
Hardy–Sobolev norm against `M.hardySobolevWeight α s` for every `s : ℝ` (connecting
`ModulatedSchwartz M I` directly to the Hardy–Sobolev space $W_{[-\alpha, \alpha]}^{s, 2}(G)$). -/
theorem integrable_sq_mul_hardySobolevWeight {I : Set ℝ} (M : ModulatedGroup G)
    (μ₁ : Measure M.normOne) [IsFiniteMeasure μ₁]
    (ϕ : ModulatedSchwartz M I) {α : ℝ} (hneg : -α ∈ I) (hpos : α ∈ I) (s : ℝ) :
    Integrable (fun g : G ↦ ‖ϕ g‖ ^ 2 * M.hardySobolevWeight α s g) (M.productHaar μ₁) := by
  rw [productHaar_def, M.measurableEmbedding_splitEquiv_symm.integrable_map_iff]
  let emb : ℝ × M.normOne → ℝ≥0ˣ × M.normOne := Prod.map posRealExp id
  have hemb : MeasurableEmbedding emb :=
    measurableEmbedding_posRealExp.prodMap MeasurableEmbedding.id
  have hprod_eq : posRealHaar.prod μ₁ = (volume.prod μ₁).map emb := by
    rw [posRealHaar_def, ← Measure.map_id (μ := μ₁), Measure.map_prod_map _ _
      measurable_posRealExp measurable_id]
    simp [emb]
  rw [hprod_eq, hemb.integrable_map_iff]
  -- Pick integer `m : ℕ` with `m ≥ s / 2 + 1` so `(1 + u²)^{s/2} ≤ (1 + u²)^m / (1 + u²)`.
  obtain ⟨m, hm⟩ := exists_nat_ge (max (s / 2 + 1) 1)
  have hpow_le : ∀ u : ℝ, (1 + u ^ 2) ^ (s / 2) ≤ (1 + u ^ 2) ^ m / (1 + u ^ 2) := fun u ↦ by
    have h1 : (1 : ℝ) ≤ 1 + u ^ 2 := by nlinarith [sq_nonneg u]
    have hpos1 : 0 < 1 + u ^ 2 := by positivity
    rw [le_div_iff₀ hpos1, ← Real.rpow_add_one hpos1.ne', ← Real.rpow_natCast (1 + u ^ 2) m]
    exact Real.rpow_le_rpow_of_exponent_le h1 (le_trans (le_max_left _ _) hm)
  -- Bound `‖exp(a u) * ϕ(τ(exp u) v)‖ * (1 + u²)^m` via `seminorm 0 0` and `seminorm (2*m) 0`.
  have hpoly_bound : ∀ {a : ℝ} (ha : a ∈ I), ∃ C : ℝ, 0 ≤ C ∧
      ∀ (u : ℝ) (v : M.normOne),
        (1 + u ^ 2) ^ m *
          ‖(Real.exp (a * u) : ℂ) * ϕ (M.sectionHom (posRealExp u) * (v : G))‖ ≤ C := by
    intro a ha
    let C : ℝ := 2 ^ m * (ModulatedSchwartz.seminormFamily M I (⟨a, ha⟩, 0, 0) ϕ +
      ModulatedSchwartz.seminormFamily M I (⟨a, ha⟩, 2 * m, 0) ϕ)
    have hC0 : 0 ≤ C := by
      refine mul_nonneg (by positivity) (add_nonneg ?_ ?_)
      · exact apply_nonneg (ModulatedSchwartz.seminormFamily M I (⟨a, ha⟩, 0, 0)) ϕ
      · exact apply_nonneg (ModulatedSchwartz.seminormFamily M I (⟨a, ha⟩, 2 * m, 0)) ϕ
    refine ⟨C, hC0, fun u v ↦ ?_⟩
    have h1u : (1 + u ^ 2) ^ m ≤ 2 ^ m * (1 + u ^ (2 * m)) := by
      have hmax : 1 + u ^ 2 ≤ 2 * max 1 (u ^ 2) := by
        linarith [le_max_left (1 : ℝ) (u ^ 2), le_max_right (1 : ℝ) (u ^ 2)]
      calc (1 + u ^ 2) ^ m ≤ (2 * max 1 (u ^ 2)) ^ m := pow_le_pow_left₀ (by positivity) hmax m
        _ = 2 ^ m * (max 1 (u ^ 2)) ^ m := mul_pow _ _ _
        _ ≤ 2 ^ m * (1 + u ^ (2 * m)) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            rcases le_total (1 : ℝ) (u ^ 2) with hle | hle
            · rw [max_eq_right hle, ← pow_mul]; linarith
            · rw [max_eq_left hle, one_pow]
              have : 0 ≤ u ^ (2 * m) := by rw [pow_mul]; positivity
              linarith
    have hrec := (ϕ.hasSum_fourier (M.sectionHom (posRealExp u) * (v : G))).mul_left
      ((Real.exp (a * u) : ℝ) : ℂ)
    have hterm_le : ∀ ω : PontryaginDual M.normOne,
        (1 + u ^ (2 * m)) *
          ‖(Real.exp (a * u) : ℂ) *
            M.liftIsotypic ω (ϕ.slice ω) (M.sectionHom (posRealExp u) * (v : G))‖ ≤
        ExpSchwartzPosReal.seminormFamily I (⟨a, ha⟩, 0, 0) (ϕ.slice ω) +
          ExpSchwartzPosReal.seminormFamily I (⟨a, ha⟩, 2 * m, 0) (ϕ.slice ω) := fun ω ↦ by
      rw [M.liftIsotypic_sectionHom_mul, norm_mul, norm_mul, Circle.norm_coe, one_mul,
        ← norm_mul, ← ExpSchwartzPosReal.twistSchwartz_apply (ϕ.slice ω) ha u]
      have h0 := SchwartzMap.norm_le_seminorm ℂ ((ϕ.slice ω).twistSchwartz ha) u
      have h2m := SchwartzMap.le_seminorm ℂ (2 * m) 0 ((ϕ.slice ω).twistSchwartz ha) u
      rw [norm_iteratedFDeriv_zero] at h2m
      have hu2m : ‖u‖ ^ (2 * m) = u ^ (2 * m) := by
        rw [Real.norm_eq_abs, pow_mul, pow_mul, sq_abs]
      rw [hu2m] at h2m
      simp only [ExpSchwartzPosReal.seminormFamily_apply]
      linarith
    have hsum_norm : Summable fun ω : PontryaginDual M.normOne ↦
        ‖(Real.exp (a * u) : ℂ) *
          M.liftIsotypic ω (ϕ.slice ω) (M.sectionHom (posRealExp u) * (v : G))‖ := by
      have hpos_den : 0 < 1 + u ^ (2 * m) := by
        have : 0 ≤ u ^ (2 * m) := by rw [pow_mul]; positivity
        linarith
      refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun ω ↦ ?_)
        (((ϕ.summable_slice_seminorm ⟨a, ha⟩ 0 0).add
          (ϕ.summable_slice_seminorm ⟨a, ha⟩ (2 * m) 0)).div_const (1 + u ^ (2 * m)))
      rw [le_div_iff₀ hpos_den, mul_comm]
      exact hterm_le ω
    have hsum_le : (1 + u ^ (2 * m)) *
        ‖(Real.exp (a * u) : ℂ) * ϕ (M.sectionHom (posRealExp u) * (v : G))‖ ≤
        ModulatedSchwartz.seminormFamily M I (⟨a, ha⟩, 0, 0) ϕ +
          ModulatedSchwartz.seminormFamily M I (⟨a, ha⟩, 2 * m, 0) ϕ := by
      have hpos_f : 0 ≤ 1 + u ^ (2 * m) := by
        have : 0 ≤ u ^ (2 * m) := by rw [pow_mul]; positivity
        linarith
      calc (1 + u ^ (2 * m)) *
            ‖(Real.exp (a * u) : ℂ) * ϕ (M.sectionHom (posRealExp u) * (v : G))‖
          ≤ (1 + u ^ (2 * m)) * ∑' ω,
              ‖(Real.exp (a * u) : ℂ) *
                M.liftIsotypic ω (ϕ.slice ω) (M.sectionHom (posRealExp u) * (v : G))‖ := by
            refine mul_le_mul_of_nonneg_left ?_ hpos_f
            rw [← hrec.tsum_eq]
            exact norm_tsum_le_tsum_norm hsum_norm
        _ = ∑' ω, (1 + u ^ (2 * m)) *
              ‖(Real.exp (a * u) : ℂ) *
                M.liftIsotypic ω (ϕ.slice ω) (M.sectionHom (posRealExp u) * (v : G))‖ :=
            tsum_mul_left.symm
        _ ≤ ∑' ω, (ExpSchwartzPosReal.seminormFamily I (⟨a, ha⟩, 0, 0) (ϕ.slice ω) +
              ExpSchwartzPosReal.seminormFamily I (⟨a, ha⟩, 2 * m, 0) (ϕ.slice ω)) :=
            (hsum_norm.mul_left _).tsum_le_tsum hterm_le
              ((ϕ.summable_slice_seminorm ⟨a, ha⟩ 0 0).add
                (ϕ.summable_slice_seminorm ⟨a, ha⟩ (2 * m) 0))
        _ = _ :=
            (ϕ.summable_slice_seminorm ⟨a, ha⟩ 0 0).tsum_add
              (ϕ.summable_slice_seminorm ⟨a, ha⟩ (2 * m) 0)
    calc (1 + u ^ 2) ^ m * ‖(Real.exp (a * u) : ℂ) * ϕ (M.sectionHom (posRealExp u) * (v : G))‖
        ≤ (2 ^ m * (1 + u ^ (2 * m))) *
            ‖(Real.exp (a * u) : ℂ) * ϕ (M.sectionHom (posRealExp u) * (v : G))‖ :=
          mul_le_mul_of_nonneg_right h1u (norm_nonneg _)
      _ = 2 ^ m * ((1 + u ^ (2 * m)) *
            ‖(Real.exp (a * u) : ℂ) * ϕ (M.sectionHom (posRealExp u) * (v : G))‖) := by ring
      _ ≤ C := mul_le_mul_of_nonneg_left hsum_le (by positivity)
  obtain ⟨Cneg, hCneg0, hCneg⟩ := hpoly_bound hneg
  obtain ⟨Cpos, hCpos0, hCpos⟩ := hpoly_bound hpos
  let B : ℝ := max (Cneg ^ 2) (Cpos ^ 2)
  have hdom : Integrable (fun p : ℝ × M.normOne ↦ B / (1 + p.1 ^ 2)) (volume.prod μ₁) := by
    have h1 : Integrable (fun u : ℝ ↦ B / (1 + u ^ 2)) volume := by
      simpa [div_eq_mul_inv] using integrable_inv_one_add_sq.const_mul B
    simpa [mul_one] using h1.mul_prod (integrable_const (1 : ℝ) (μ := μ₁))
  have hcont : Continuous (fun p : ℝ × M.normOne ↦
      ‖ϕ (M.sectionHom (posRealExp p.1) * (p.2 : G))‖ ^ 2 *
        M.hardySobolevWeight α s (M.sectionHom (posRealExp p.1) * (p.2 : G))) := by
    have harg : Continuous (fun p : ℝ × M.normOne ↦ M.sectionHom (posRealExp p.1) * (p.2 : G)) :=
      (M.sectionHom.continuous.comp (continuous_posRealExp.comp continuous_fst)).mul
        (continuous_subtype_val.comp continuous_snd)
    exact ((continuous_norm.comp (ϕ.continuous.comp harg)).pow 2).mul
      ((M.continuous_hardySobolevWeight α s).comp harg)
  refine hdom.mono' hcont.aestronglyMeasurable (.of_forall fun ⟨u, v⟩ ↦ ?_)
  change ‖‖ϕ (M.sectionHom (posRealExp u) * (v : G))‖ ^ 2 *
      M.hardySobolevWeight α s (M.sectionHom (posRealExp u) * (v : G))‖ ≤ B / (1 + u ^ 2)
  have hpos_val : 0 ≤ ‖ϕ (M.sectionHom (posRealExp u) * (v : G))‖ ^ 2 *
      M.hardySobolevWeight α s (M.sectionHom (posRealExp u) * (v : G)) :=
    mul_nonneg (sq_nonneg _) (M.hardySobolevWeight_pos α s _).le
  rw [Real.norm_eq_abs, abs_of_nonneg hpos_val]
  have hv_norm : M.norm (v : G) = 1 := M.mem_normOne_iff.mp v.2
  have hnv : M.normVal (M.sectionHom (posRealExp u) * (v : G)) = Real.exp u := by
    simp [normVal_def, M.norm_sectionHom, hv_norm]
  have hwt_eq : M.hardySobolevWeight α s (M.sectionHom (posRealExp u) * (v : G)) =
      max (Real.exp (-2 * α * u)) (Real.exp (2 * α * u)) * (1 + u ^ 2) ^ (s / 2) := by
    rw [M.hardySobolevWeight_def, hnv, Real.log_exp, ← Real.exp_mul, ← Real.exp_mul]
    ring_nf
  rw [hwt_eq]
  have hmax_case :
      ‖ϕ (M.sectionHom (posRealExp u) * (v : G))‖ ^ 2 *
        max (Real.exp (-2 * α * u)) (Real.exp (2 * α * u)) * (1 + u ^ 2) ^ m ≤ B := by
    have hpow_ge : (1 : ℝ) ≤ (1 + u ^ 2) ^ m := one_le_pow₀ (by nlinarith [sq_nonneg u])
    have hsq_bound : ∀ {a C_a : ℝ}, 0 ≤ C_a →
        (1 + u ^ 2) ^ m *
          ‖(Real.exp (a * u) : ℂ) * ϕ (M.sectionHom (posRealExp u) * (v : G))‖ ≤ C_a →
        ‖ϕ (M.sectionHom (posRealExp u) * (v : G))‖ ^ 2 * Real.exp (2 * a * u) * (1 + u ^ 2) ^ m ≤
          C_a ^ 2 := fun {a C_a} _ hle ↦ by
      have hsq := pow_le_pow_left₀ (by positivity) hle 2
      rw [mul_pow, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (Real.exp_pos _), ← Real.exp_nat_mul] at hsq
      have h2au : (2 : ℕ) * (a * u) = 2 * a * u := by push_cast; ring
      rw [h2au] at hsq
      have h1le : (1 + u ^ 2) ^ m ≤ ((1 + u ^ 2) ^ m) ^ 2 := by
        rw [sq ((1 + u ^ 2) ^ m)]
        exact le_mul_of_one_le_right (zero_le_one.trans hpow_ge) hpow_ge
      calc ‖ϕ (M.sectionHom (posRealExp u) * (v : G))‖ ^ 2 * Real.exp (2 * a * u) *
            (1 + u ^ 2) ^ m
          ≤ ‖ϕ (M.sectionHom (posRealExp u) * (v : G))‖ ^ 2 * Real.exp (2 * a * u) *
              ((1 + u ^ 2) ^ m) ^ 2 :=
            mul_le_mul_of_nonneg_left h1le (by positivity)
        _ = ((1 + u ^ 2) ^ m) ^ 2 *
              (Real.exp (2 * a * u) * ‖ϕ (M.sectionHom (posRealExp u) * (v : G))‖ ^ 2) := by ring
        _ ≤ C_a ^ 2 := hsq
    rcases le_total (Real.exp (-2 * α * u)) (Real.exp (2 * α * u)) with hle | hle
    · rw [max_eq_right hle]
      exact (hsq_bound hCpos0 (hCpos u v)).trans (le_max_right _ _)
    · rw [max_eq_left hle]
      have hneg_arg : 2 * (-α) * u = -2 * α * u := by ring
      rw [← hneg_arg]
      exact (hsq_bound hCneg0 (hCneg u v)).trans (le_max_left _ _)
  calc ‖ϕ (M.sectionHom (posRealExp u) * (v : G))‖ ^ 2 *
        (max (Real.exp (-2 * α * u)) (Real.exp (2 * α * u)) * (1 + u ^ 2) ^ (s / 2))
      ≤ ‖ϕ (M.sectionHom (posRealExp u) * (v : G))‖ ^ 2 *
          (max (Real.exp (-2 * α * u)) (Real.exp (2 * α * u)) *
            ((1 + u ^ 2) ^ m / (1 + u ^ 2))) := by
        refine mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (hpow_le u)
            (le_trans (Real.exp_pos _).le (le_max_left _ _)))
          (sq_nonneg _)
    _ = (‖ϕ (M.sectionHom (posRealExp u) * (v : G))‖ ^ 2 *
          max (Real.exp (-2 * α * u)) (Real.exp (2 * α * u)) * (1 + u ^ 2) ^ m) /
          (1 + u ^ 2) := by ring
    _ ≤ B / (1 + u ^ 2) := div_le_div_of_nonneg_right hmax_case (by positivity)

end GlobalMellin

/-! ### Concrete examples -/

section Witnesses

/-- Non-unit-volume Haar measure `μ₁ = 2 • haarProb G₁` on the compact kernel `G₁` of
`posRealProdCircle = ℝ≥0ˣ × Circle` (illustrating the general case `μ₁(G₁) ≠ 1`). -/
def circleDoubleHaar : Measure posRealProdCircle.normOne :=
  (2 : ℝ≥0∞) • TauCeti.haarProb posRealProdCircle.normOne

instance isFiniteMeasure_circleDoubleHaar : IsFiniteMeasure circleDoubleHaar :=
  ⟨by simp [circleDoubleHaar]⟩

instance isMulLeftInvariant_circleDoubleHaar : circleDoubleHaar.IsMulLeftInvariant := by
  unfold circleDoubleHaar
  infer_instance

/-- The volume of `posRealProdCircle.normOne` under `circleDoubleHaar` is `2 ≠ 1`. -/
theorem normOneVolume_circleDoubleHaar :
    posRealProdCircle.normOneVolume circleDoubleHaar = 2 := by
  simp [normOneVolume_def, circleDoubleHaar, Measure.real]

/-- Nontrivial unitary character `χ(t, z) = exp(i log t) * z` on `ℝ≥0ˣ × Circle` with section
frequency `x₀ = 1 ≠ 0` and nontrivial `G₁`-restriction `ω ≠ 1`. -/
def witnessUnitaryChar : PontryaginDual (ℝ≥0ˣ × Circle) where
  toFun p := posRealUnitaryChar 1 p.1 * p.2
  map_one' := by simp
  map_mul' p₁ p₂ := by
    simp only [Prod.fst_mul, Prod.snd_mul, map_mul]
    ac_rfl
  continuous_toFun := ((posRealUnitaryChar 1).continuous.comp continuous_fst).mul continuous_snd

@[simp, grind =]
theorem witnessUnitaryChar_apply (p : ℝ≥0ˣ × Circle) :
    witnessUnitaryChar p = posRealUnitaryChar 1 p.1 * p.2 := rfl

theorem unitarySectionFreq_witnessUnitaryChar :
    posRealProdCircle.unitarySectionFreq witnessUnitaryChar = 1 :=
  (posRealProdCircle.exists_real_unitary_section_exponent witnessUnitaryChar).unique
    (posRealProdCircle.coe_unitary_sectionHom_eq_cpow witnessUnitaryChar) fun t ↦ by
      simp [witnessUnitaryChar_apply]

/-- On `G = ℝ≥0ˣ × Circle` with non-unit volume `μ₁(G₁) = 2`, frequency `x₀ = 1`, nontrivial
compact character `ω ≠ 1`, and the log-Gaussian `ω`-isotypic function
`ϕ(t, z) = z⁻¹ * exp(-(log t)²)`, the Mellin transform under `isotypicMellinCLE` is nonzero. -/
theorem witness_posRealProdCircle_mellin_ne_zero :
    let ω := posRealProdCircle.restrictNormOne (QuasiCharacter.ofPontryagin witnessUnitaryChar)
    let ϕ : ModulatedSchwartz.isotypicSubmodule posRealProdCircle Set.univ ω :=
      (ModulatedSchwartz.isotypicPullbackCLE posRealProdCircle Set.univ_nonempty ω).symm
        (ExpSchwartzPosReal.logGaussian Set.univ)
    posRealProdCircle.isotypicMellinCLE circleDoubleHaar
      (by rw [normOneVolume_circleDoubleHaar]; norm_num)
      isOpen_univ Set.univ_nonempty convex_univ witnessUnitaryChar ϕ ≠ 0 := by
  intro ω ϕ hzero
  have hcomm := posRealProdCircle.diagram_4_4_1_3_comm_apply circleDoubleHaar
    (by rw [normOneVolume_circleDoubleHaar]; norm_num)
    isOpen_univ Set.univ_nonempty convex_univ witnessUnitaryChar ϕ 0
  rw [hzero, rightVerticalCLE_apply, AnalyticSchwartzStrip.zero_apply, mul_zero] at hcomm
  have hpull : ModulatedSchwartz.isotypicPullbackCLE posRealProdCircle Set.univ_nonempty ω ϕ =
      ExpSchwartzPosReal.logGaussian Set.univ :=
    ContinuousLinearEquiv.apply_symm_apply _ _
  rw [hpull, mellinPosRealCLE_logGaussian_zero] at hcomm
  have hpos : (0 : ℝ) < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  exact hpos.ne' (Complex.ofReal_eq_zero.mp hcomm.symm)

/-- **Global number field instantiation** (Section 4.4.1, final paragraph): Diagram (4.4.1.3) and
all its compatibility properties instantiate directly on the idele class group
`C_K = IdeleClassGroup (𝓞 K) K` with the idelic norm `ideleClassNorm` and section
`ideleClassNormSection K w` at any infinite place `w` of `K`. -/
theorem ideleClassGroup_diagram_4_4_1_3 (K : Type*) [Field K] [NumberField K]
    [SecondCountableTopology (NumberField.IdeleClassGroup (NumberField.RingOfIntegers K) K)]
    [MeasurableSpace (NumberField.IdeleClassGroup (NumberField.RingOfIntegers K) K)]
    [BorelSpace (NumberField.IdeleClassGroup (NumberField.RingOfIntegers K) K)]
    (w : NumberField.InfinitePlace K) {I : Set ℝ}
    (hI_open : IsOpen I) (hI_nonempty : I.Nonempty) (hI_conv : Convex ℝ I)
    (μ₁ : Measure (ofIdeleClassGroup K w).normOne)
    (hμ₁_pos : 0 < (ofIdeleClassGroup K w).normOneVolume μ₁)
    (χ : PontryaginDual (NumberField.IdeleClassGroup (NumberField.RingOfIntegers K) K)) :
    ((ofIdeleClassGroup K w).isotypicMellinCLE μ₁ hμ₁_pos hI_open hI_nonempty hI_conv χ).trans
      ((ofIdeleClassGroup K w).rightVerticalCLE μ₁ hμ₁_pos I χ) =
    (ModulatedSchwartz.isotypicPullbackCLE (ofIdeleClassGroup K w) hI_nonempty
      ((ofIdeleClassGroup K w).restrictNormOne (QuasiCharacter.ofPontryagin χ))).trans
      (mellinPosRealCLE hI_open hI_nonempty hI_conv) :=
  (ofIdeleClassGroup K w).diagram_4_4_1_3_comm μ₁ hμ₁_pos hI_open hI_nonempty hI_conv χ

end Witnesses

end ModulatedGroup

end MeasureTheory
