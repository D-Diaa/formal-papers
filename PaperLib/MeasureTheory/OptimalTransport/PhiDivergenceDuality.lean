/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Convex.ScalarLegendre
public import PaperLib.InformationTheory.KullbackLeibler.PhiDivergence
public import TauCeti.MeasureTheory.OptimalTransport.Coupling
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym

/-!
# Primal–Dual Formulation and Weak Duality for $\phi$-Divergence Regularized OT

This module defines the primal and dual objective functionals for $\phi$-divergence regularized
optimal transport on measurable spaces, proves translation invariance of the dual objective under
constant potential shifts, establishes unconditional weak duality from the Fenchel–Young
inequality for Legendre-type divergence generators, and records exact evaluations and strong
duality at zero cost. All results are proved unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `PaperLib.MeasureTheory.OptimalTransport.phiDivergenceDualObj`: extended-real dual objective for
  $\phi$-divergence regularized optimal transport over bounded measurable potentials, guarded to
  `⊥` unless `0 < lam` and $\phi^*((f + g - \mathsf{c})/\lambda)$ is finite almost everywhere
  and integrable against $P_X \otimes P_Y$.
* `PaperLib.MeasureTheory.OptimalTransport.phiDivergencePrimalObj`: extended-real primal objective
  $\int \mathsf{c}\,\mathrm{d}\pi + \lambda D_\phi(\pi \,\|\, P_X \otimes P_Y)$ over couplings
  $\pi$ of $P_X$ and $P_Y$, guarded to `⊤` unless `0 < lam`, `TauCeti.IsCoupling π P_X P_Y`,
  `Integrable c π`, and `InformationTheory.phiDiv φ π (P_X.prod P_Y) ≠ ⊤`.

## Main results

* `PaperLib.MeasureTheory.OptimalTransport.phiDivergenceDualObj_def`,
  `PaperLib.MeasureTheory.OptimalTransport.phiDivergencePrimalObj_def`: definitional unfoldings.
* `PaperLib.MeasureTheory.OptimalTransport.phiDivergenceDualObj_eq_bot_of_nonpos`,
  `PaperLib.MeasureTheory.OptimalTransport.phiDivergencePrimalObj_eq_top_of_nonpos`: boundary
  vanishing to `⊥` / `⊤` when `lam ≤ 0`.
* `PaperLib.MeasureTheory.OptimalTransport.phiDivergenceDualObj_shift`: translation invariance of
  `phiDivergenceDualObj` under opposite constant shifts $(f + a, g - a)$ for probability
  marginals.
* `PaperLib.MeasureTheory.OptimalTransport.phiDivergenceDualObj_le_phiDivergencePrimalObj`,
  `PaperLib.MeasureTheory.OptimalTransport.iSup_phiDivergenceDualObj_le_iInf_phiDivergencePrimalObj`
  : weak duality for any Legendre-type divergence generator $\phi$.
* `PaperLib.MeasureTheory.OptimalTransport.scalarFenchelConjugate_zero_of_isLegendreGenerator`,
  `PaperLib.MeasureTheory.OptimalTransport.phiDivergenceDualObj_zero_potentials`,
  `PaperLib.MeasureTheory.OptimalTransport.phiDivergencePrimalObj_prod_zero`, and
  `PaperLib.MeasureTheory.OptimalTransport.phiDivergence_strongDuality_zero_cost`:
  closed-form zero-cost evaluations and strong duality for any Legendre-type generator $\phi$.

## References

* M. Liero, A. Mielke, and G. Savaré, *Optimal Entropy-Transport problems and a new
  Hellinger-Kantorovich distance between positive measures*, Invent. Math. **211** (2018),
  969–1117, `doi:10.1007/s00222-017-0759-8`.
* L. Chizat, G. Peyré, B. Schmitzer, and F.-X. Vialard, *Unbalanced optimal transport: Dynamic
  and Kantorovich formulations*, J. Funct. Anal. **274** (2018), 3090–3123,
  `doi:10.1016/j.jfa.2018.03.008`.
* R. T. Rockafellar, *Convex Analysis*, Princeton University Press, Princeton, NJ, 1970,
  `doi:10.1515/9781400873173`.
* C. Villani, *Optimal Transport: Old and New*, Grundlehren der mathematischen Wissenschaften
  **338**, Springer-Verlag, Berlin, 2009, `doi:10.1007/978-3-540-71050-9`.

## Tags

optimal transport, phi-divergence, Fenchel-Legendre duality, weak duality
-/

public section

open MeasureTheory
open scoped ENNReal

namespace PaperLib.MeasureTheory.OptimalTransport

section DualAndPrimal

universe u v

/-- Extended-real dual objective for $\phi$-divergence regularized optimal transport with cost
$\mathsf{c} \colon \mathcal{X} \times \mathcal{Y} \to \mathbb{R}$, regularization parameter
$\lambda \in \mathbb{R}$, and marginals $P_X, P_Y$, evaluated on potentials
$(f, g) \in (\mathcal{X} \to \mathbb{R}) \times (\mathcal{Y} \to \mathbb{R})$ and set to
$-\infty$ (`⊥`) unless $0 < \lambda$, $f$ and $g$ are bounded measurable, and
$\phi^*((f(x)+g(y)-\mathsf{c}(x,y))/\lambda)$ is finite $P_X \otimes P_Y$-almost everywhere
(neither `⊥` nor `⊤`) and $P_X \otimes P_Y$-integrable. -/
@[expose] noncomputable def phiDivergenceDualObj {X : Type u} {Y : Type v}
    [MeasurableSpace X] [MeasurableSpace Y]
    (φ : ℝ → EReal) (c : X × Y → ℝ) (lam : ℝ)
    (P_X : Measure X) (P_Y : Measure Y) (f : X → ℝ) (g : Y → ℝ) : EReal :=
  let q : X × Y → ℝ := fun z ↦ (f z.1 + g z.2 - c z) / lam
  @ite EReal
    (0 < lam ∧
      (Measurable f ∧ ∃ Mf : ℝ, ∀ x : X, |f x| ≤ Mf) ∧
      (Measurable g ∧ ∃ Mg : ℝ, ∀ y : Y, |g y| ≤ Mg) ∧
      (∀ᵐ z ∂(P_X.prod P_Y),
        Convex.scalarFenchelConjugate φ (q z) ≠ ⊥ ∧
        Convex.scalarFenchelConjugate φ (q z) ≠ ⊤) ∧
      Integrable (fun z ↦ (Convex.scalarFenchelConjugate φ (q z)).toReal) (P_X.prod P_Y))
    (Classical.propDecidable _)
    ((∫ x, f x ∂P_X + ∫ y, g y ∂P_Y -
        lam * ∫ z, (Convex.scalarFenchelConjugate φ (q z)).toReal ∂(P_X.prod P_Y) : ℝ) : EReal)
    ⊥

/-- Definitional unfolding of `phiDivergenceDualObj`. -/
lemma phiDivergenceDualObj_def {X : Type u} {Y : Type v}
    [MeasurableSpace X] [MeasurableSpace Y]
    (φ : ℝ → EReal) (c : X × Y → ℝ) (lam : ℝ)
    (P_X : Measure X) (P_Y : Measure Y) (f : X → ℝ) (g : Y → ℝ) :
    phiDivergenceDualObj φ c lam P_X P_Y f g =
      let q : X × Y → ℝ := fun z ↦ (f z.1 + g z.2 - c z) / lam
      @ite EReal
        (0 < lam ∧
          (Measurable f ∧ ∃ Mf : ℝ, ∀ x : X, |f x| ≤ Mf) ∧
          (Measurable g ∧ ∃ Mg : ℝ, ∀ y : Y, |g y| ≤ Mg) ∧
          (∀ᵐ z ∂(P_X.prod P_Y),
            Convex.scalarFenchelConjugate φ (q z) ≠ ⊥ ∧
            Convex.scalarFenchelConjugate φ (q z) ≠ ⊤) ∧
          Integrable (fun z ↦ (Convex.scalarFenchelConjugate φ (q z)).toReal) (P_X.prod P_Y))
        (Classical.propDecidable _)
        ((∫ x, f x ∂P_X + ∫ y, g y ∂P_Y -
            lam * ∫ z, (Convex.scalarFenchelConjugate φ (q z)).toReal
              ∂(P_X.prod P_Y) : ℝ) : EReal)
        ⊥ := by
  unfold phiDivergenceDualObj; rfl

/-- When `lam ≤ 0`, `phiDivergenceDualObj` evaluates to `⊥`. -/
theorem phiDivergenceDualObj_eq_bot_of_nonpos {X : Type u} {Y : Type v}
    [MeasurableSpace X] [MeasurableSpace Y]
    (φ : ℝ → EReal) (c : X × Y → ℝ) {lam : ℝ} (hlam : lam ≤ 0)
    (P_X : Measure X) (P_Y : Measure Y) (f : X → ℝ) (g : Y → ℝ) :
    phiDivergenceDualObj φ c lam P_X P_Y f g = ⊥ := by
  rw [phiDivergenceDualObj_def]
  exact ite_eq_right fun h ↦ hlam.not_gt h.1

private lemma measurable_bounded_add_const_iff {α : Type*} [MeasurableSpace α]
    (h : α → ℝ) (c : ℝ) :
    (Measurable (fun x ↦ h x + c) ∧ ∃ M : ℝ, ∀ x : α, |h x + c| ≤ M) ↔
      (Measurable h ∧ ∃ M : ℝ, ∀ x : α, |h x| ≤ M) := by
  refine ⟨fun ⟨hm, M, hM⟩ ↦ ⟨?_, M + |c|, fun x ↦ ?_⟩,
    fun ⟨hm, M, hM⟩ ↦ ⟨hm.add measurable_const, M + |c|, fun x ↦ ?_⟩⟩
  · have hfun : h = fun x ↦ (h x + c) - c := funext fun x ↦ (add_sub_cancel_right (h x) c).symm
    exact hfun ▸ hm.sub measurable_const
  · have h1 : h x = (h x + c) - c := (add_sub_cancel_right (h x) c).symm
    rw [h1]
    exact (abs_sub _ _).trans (add_le_add_left (hM x) _)
  · exact (abs_add_le _ _).trans (add_le_add_left (hM x) _)

/-- Translation invariance of `phiDivergenceDualObj` under constant potential shifts
$(f, g) \mapsto (f + a, g - a)$ when $P_X$ and $P_Y$ are probability measures. -/
theorem phiDivergenceDualObj_shift {X : Type u} {Y : Type v}
    [MeasurableSpace X] [MeasurableSpace Y]
    (φ : ℝ → EReal) (c : X × Y → ℝ) (lam : ℝ)
    (P_X : Measure X) (P_Y : Measure Y)
    [IsProbabilityMeasure P_X] [IsProbabilityMeasure P_Y]
    (f : X → ℝ) (g : Y → ℝ) (a : ℝ) :
    phiDivergenceDualObj φ c lam P_X P_Y (fun x ↦ f x + a) (fun y ↦ g y - a) =
      phiDivergenceDualObj φ c lam P_X P_Y f g := by
  have hq : ∀ z : X × Y,
      ((f z.1 + a) + (g z.2 - a) - c z) / lam = (f z.1 + g z.2 - c z) / lam :=
    fun z ↦ by ring
  have hfb := measurable_bounded_add_const_iff f a
  have hgb : (Measurable (fun y ↦ g y - a) ∧ ∃ Mg : ℝ, ∀ y : Y, |g y - a| ≤ Mg) ↔
      (Measurable g ∧ ∃ Mg : ℝ, ∀ y : Y, |g y| ≤ Mg) := by
    simpa [sub_eq_add_neg] using measurable_bounded_add_const_iff g (-a)
  rw [phiDivergenceDualObj_def, phiDivergenceDualObj_def]
  dsimp only
  have hiff :
      (0 < lam ∧
        (Measurable (fun x ↦ f x + a) ∧ ∃ Mf : ℝ, ∀ x : X, |f x + a| ≤ Mf) ∧
        (Measurable (fun y ↦ g y - a) ∧ ∃ Mg : ℝ, ∀ y : Y, |g y - a| ≤ Mg) ∧
        (∀ᵐ z ∂(P_X.prod P_Y),
          Convex.scalarFenchelConjugate φ (((f z.1 + a) + (g z.2 - a) - c z) / lam) ≠ ⊥ ∧
          Convex.scalarFenchelConjugate φ (((f z.1 + a) + (g z.2 - a) - c z) / lam) ≠ ⊤) ∧
        Integrable (fun z ↦ (Convex.scalarFenchelConjugate φ
          (((f z.1 + a) + (g z.2 - a) - c z) / lam)).toReal) (P_X.prod P_Y)) ↔
      (0 < lam ∧
        (Measurable f ∧ ∃ Mf : ℝ, ∀ x : X, |f x| ≤ Mf) ∧
        (Measurable g ∧ ∃ Mg : ℝ, ∀ y : Y, |g y| ≤ Mg) ∧
        (∀ᵐ z ∂(P_X.prod P_Y),
          Convex.scalarFenchelConjugate φ ((f z.1 + g z.2 - c z) / lam) ≠ ⊥ ∧
          Convex.scalarFenchelConjugate φ ((f z.1 + g z.2 - c z) / lam) ≠ ⊤) ∧
        Integrable (fun z ↦ (Convex.scalarFenchelConjugate φ
          ((f z.1 + g z.2 - c z) / lam)).toReal) (P_X.prod P_Y)) := by
    simp only [hq, hfb, hgb]
  by_cases hcond :
      0 < lam ∧
        (Measurable f ∧ ∃ Mf : ℝ, ∀ x : X, |f x| ≤ Mf) ∧
        (Measurable g ∧ ∃ Mg : ℝ, ∀ y : Y, |g y| ≤ Mg) ∧
        (∀ᵐ z ∂(P_X.prod P_Y),
          Convex.scalarFenchelConjugate φ ((f z.1 + g z.2 - c z) / lam) ≠ ⊥ ∧
          Convex.scalarFenchelConjugate φ ((f z.1 + g z.2 - c z) / lam) ≠ ⊤) ∧
        Integrable (fun z ↦ (Convex.scalarFenchelConjugate φ
          ((f z.1 + g z.2 - c z) / lam)).toReal) (P_X.prod P_Y)
  · rw [ite_eq_left (hiff.mpr hcond), ite_eq_left hcond]
    obtain ⟨_, ⟨hmf, Mf, hMf⟩, ⟨hmg, Mg, hMg⟩, _, _⟩ := hcond
    have hint_f : Integrable f P_X :=
      Integrable.of_bound hmf.aestronglyMeasurable Mf (ae_of_all _ hMf)
    have hint_g : Integrable g P_Y :=
      Integrable.of_bound hmg.aestronglyMeasurable Mg (ae_of_all _ hMg)
    congr 1
    rw [integral_add hint_f (integrable_const a),
      integral_sub hint_g (integrable_const a),
      integral_const, integral_const, measureReal_def, measureReal_def,
      measure_univ, measure_univ]
    simp only [ENNReal.toReal_one, one_smul, hq]
    ring
  · rw [ite_eq_right (fun h ↦ hcond (hiff.mp h)), ite_eq_right hcond]

/-- Extended-real primal objective for $\phi$-divergence regularized optimal transport with cost
$\mathsf{c} \colon \mathcal{X} \times \mathcal{Y} \to \mathbb{R}$, regularization parameter
$\lambda \in \mathbb{R}$, and marginals $P_X, P_Y$, evaluated on a measure $\pi$ on
$\mathcal{X} \times \mathcal{Y}$ and set to $+\infty$ (`⊤`) unless $0 < \lambda$, $\pi$ is a
coupling of $P_X$ and $P_Y$, $\mathsf{c}$ is $\pi$-integrable, and
$D_\phi(\pi \,\|\, P_X \otimes P_Y) < \infty$. -/
@[expose] noncomputable def phiDivergencePrimalObj {X : Type u} {Y : Type v}
    [MeasurableSpace X] [MeasurableSpace Y]
    (φ : ℝ → EReal) (c : X × Y → ℝ) (lam : ℝ)
    (P_X : Measure X) (P_Y : Measure Y) (π : Measure (X × Y)) : EReal :=
  @ite EReal
    (0 < lam ∧ TauCeti.IsCoupling π P_X P_Y ∧ Integrable c π ∧
      InformationTheory.phiDiv φ π (P_X.prod P_Y) ≠ ⊤)
    (Classical.propDecidable _)
    ((∫ z, c z ∂π + lam * (InformationTheory.phiDiv φ π (P_X.prod P_Y)).toReal : ℝ) : EReal)
    ⊤

/-- Definitional unfolding of `phiDivergencePrimalObj`. -/
lemma phiDivergencePrimalObj_def {X : Type u} {Y : Type v}
    [MeasurableSpace X] [MeasurableSpace Y]
    (φ : ℝ → EReal) (c : X × Y → ℝ) (lam : ℝ)
    (P_X : Measure X) (P_Y : Measure Y) (π : Measure (X × Y)) :
    phiDivergencePrimalObj φ c lam P_X P_Y π =
      @ite EReal
        (0 < lam ∧ TauCeti.IsCoupling π P_X P_Y ∧ Integrable c π ∧
          InformationTheory.phiDiv φ π (P_X.prod P_Y) ≠ ⊤)
        (Classical.propDecidable _)
        ((∫ z, c z ∂π + lam * (InformationTheory.phiDiv φ π (P_X.prod P_Y)).toReal : ℝ) : EReal)
        ⊤ := by
  unfold phiDivergencePrimalObj; rfl

/-- When `lam ≤ 0`, `phiDivergencePrimalObj` evaluates to `⊤`. -/
theorem phiDivergencePrimalObj_eq_top_of_nonpos {X : Type u} {Y : Type v}
    [MeasurableSpace X] [MeasurableSpace Y]
    (φ : ℝ → EReal) (c : X × Y → ℝ) {lam : ℝ} (hlam : lam ≤ 0)
    (P_X : Measure X) (P_Y : Measure Y) (π : Measure (X × Y)) :
    phiDivergencePrimalObj φ c lam P_X P_Y π = ⊤ := by
  rw [phiDivergencePrimalObj_def]
  exact ite_eq_right fun h ↦ hlam.not_gt h.1

private lemma integral_rnDeriv_mul_eq_of_ac {α : Type*} [MeasurableSpace α]
    {π R : Measure α} [IsFiniteMeasure π] [SigmaFinite R] (h_ac : π ≪ R)
    {h : α → ℝ} (hh : Integrable h π) :
    Integrable (fun z ↦ (π.rnDeriv R z).toReal * h z) R ∧
      ∫ z, (π.rnDeriv R z).toReal * h z ∂R = ∫ z, h z ∂π := by
  have hwd : R.withDensity (π.rnDeriv R) = π := Measure.withDensity_rnDeriv_eq π R h_ac
  have hh_wd : Integrable h (R.withDensity (π.rnDeriv R)) := hwd.symm ▸ hh
  have h_ae : ∀ᵐ z ∂R, π.rnDeriv R z < ∞ := Measure.rnDeriv_lt_top π R
  have hint := (integrable_withDensity_iff_integrable_smul₀'
    (Measure.measurable_rnDeriv π R).aemeasurable h_ae).mp hh_wd
  refine ⟨by simpa [smul_eq_mul] using hint, ?_⟩
  conv_rhs => rw [← hwd]
  simpa [smul_eq_mul] using
    (integral_withDensity_eq_integral_toReal_smul₀
      (Measure.measurable_rnDeriv π R).aemeasurable h_ae h).symm

/-- **Weak duality for $\phi$-divergence regularized optimal transport.** For any Legendre-type
divergence generator $\phi$, probability marginals $P_X, P_Y$, potentials $f, g$, and measure
$\pi$ on $\mathcal{X} \times \mathcal{Y}$, the dual objective is bounded above by the primal
objective. -/
theorem phiDivergenceDualObj_le_phiDivergencePrimalObj {X : Type u} {Y : Type v}
    [MeasurableSpace X] [MeasurableSpace Y]
    {φ : ℝ → EReal} (hφ : Convex.IsLegendreGenerator φ)
    (c : X × Y → ℝ) (lam : ℝ)
    (P_X : Measure X) (P_Y : Measure Y)
    [IsProbabilityMeasure P_X] [IsProbabilityMeasure P_Y]
    (f : X → ℝ) (g : Y → ℝ) (π : Measure (X × Y)) :
    phiDivergenceDualObj φ c lam P_X P_Y f g ≤
      phiDivergencePrimalObj φ c lam P_X P_Y π := by
  classical
  rw [phiDivergenceDualObj_def, phiDivergencePrimalObj_def]
  dsimp only
  split_ifs with hdual hprim
  · obtain ⟨hlam, ⟨hmf, Mf, hMf⟩, ⟨hmg, Mg, hMg⟩, hq_fin, hq_int⟩ := hdual
    obtain ⟨_, hπ, hc_int, hdiv_top⟩ := hprim
    have hpi_prob : IsProbabilityMeasure π := hπ.isProbabilityMeasure
    obtain ⟨h_ac, hφ_ne_top, hφ_int⟩ := (InformationTheory.phiDiv_ne_top_iff hφ).mp hdiv_top
    rw [InformationTheory.toReal_phiDiv_of_ne_top hφ hdiv_top]
    set R : Measure (X × Y) := P_X.prod P_Y
    set r : X × Y → ℝ := fun z ↦ (π.rnDeriv R z).toReal
    set q : X × Y → ℝ := fun z ↦ (f z.1 + g z.2 - c z) / lam
    have hf_π : Integrable (fun z : X × Y ↦ f z.1) π :=
      Integrable.of_bound (hmf.comp measurable_fst).aestronglyMeasurable Mf
        (ae_of_all _ fun z ↦ hMf z.1)
    have hg_π : Integrable (fun z : X × Y ↦ g z.2) π :=
      Integrable.of_bound (hmg.comp measurable_snd).aestronglyMeasurable Mg
        (ae_of_all _ fun z ↦ hMg z.2)
    have hr_f := integral_rnDeriv_mul_eq_of_ac h_ac hf_π
    have hr_g := integral_rnDeriv_mul_eq_of_ac h_ac hg_π
    have hr_c := integral_rnDeriv_mul_eq_of_ac h_ac hc_int
    have hf_eq : ∫ z : X × Y, f z.1 ∂π = ∫ x, f x ∂P_X := by
      calc
        ∫ z : X × Y, f z.1 ∂π = ∫ x, f x ∂π.fst :=
          (integral_map measurable_fst.aemeasurable hmf.aestronglyMeasurable).symm
        _ = ∫ x, f x ∂P_X := by rw [hπ.fst_eq]
    have hg_eq : ∫ z : X × Y, g z.2 ∂π = ∫ y, g y ∂P_Y := by
      calc
        ∫ z : X × Y, g z.2 ∂π = ∫ y, g y ∂π.snd :=
          (integral_map measurable_snd.aemeasurable hmg.aestronglyMeasurable).symm
        _ = ∫ y, g y ∂P_Y := by rw [hπ.snd_eq]
    have h_ae_ineq : ∀ᵐ z ∂R,
        r z * f z.1 + r z * g z.2 - lam * (Convex.scalarFenchelConjugate φ (q z)).toReal ≤
          r z * c z + lam * (φ (r z)).toReal := by
      filter_upwards [hq_fin, hφ_ne_top] with z hqz hφz
      have hfy := hφ.toIsScalarLegendreType.fenchelYoung_le (r z) (q z)
      have hφ_bot : φ (r z) ≠ ⊥ := hφ.ne_bot (r z)
      have hfy_real : r z * q z ≤
          (φ (r z)).toReal + (Convex.scalarFenchelConjugate φ (q z)).toReal := by
        have hsum :
            ((φ (r z)).toReal + (Convex.scalarFenchelConjugate φ (q z)).toReal : ℝ) =
              ((φ (r z) + Convex.scalarFenchelConjugate φ (q z)).toReal) :=
          (EReal.toReal_add hφz hφ_bot hqz.2 hqz.1).symm
        rw [hsum]
        have hle := EReal.toReal_le_toReal hfy (EReal.coe_ne_bot _)
          (EReal.add_ne_top hφz hqz.2)
        rw [EReal.toReal_coe] at hle
        exact hle
      have hmul : lam * (r z * q z) ≤
          lam * ((φ (r z)).toReal + (Convex.scalarFenchelConjugate φ (q z)).toReal) :=
        mul_le_mul_of_nonneg_left hfy_real hlam.le
      have hq_id : lam * (r z * q z) = r z * f z.1 + r z * g z.2 - r z * c z := by
        simp only [q]
        field_simp [hlam.ne']
      linarith
    have h_lhs_int : Integrable (fun z ↦
        r z * f z.1 + r z * g z.2 - lam * (Convex.scalarFenchelConjugate φ (q z)).toReal) R :=
      (hr_f.1.add hr_g.1).sub (hq_int.const_mul lam)
    have h_rhs_int : Integrable (fun z ↦ r z * c z + lam * (φ (r z)).toReal) R :=
      hr_c.1.add (hφ_int.const_mul lam)
    have h_int_le := integral_mono_ae h_lhs_int h_rhs_int h_ae_ineq
    have h_lhs_eval :
        (∫ z, r z * f z.1 + r z * g z.2 -
            lam * (Convex.scalarFenchelConjugate φ (q z)).toReal ∂R) =
          ∫ x, f x ∂P_X + ∫ y, g y ∂P_Y -
            lam * ∫ z, (Convex.scalarFenchelConjugate φ (q z)).toReal ∂R := by
      have h_sub := integral_sub (hr_f.1.add hr_g.1) (hq_int.const_mul lam)
      have h_add := integral_add hr_f.1 hr_g.1
      have h_cmul : ∫ z, lam * (Convex.scalarFenchelConjugate φ (q z)).toReal ∂R =
          lam * ∫ z, (Convex.scalarFenchelConjugate φ (q z)).toReal ∂R :=
        integral_const_mul lam _
      have hfx : ∫ z, r z * f z.1 ∂R = ∫ x, f x ∂P_X := hr_f.2.trans hf_eq
      have hgy : ∫ z, r z * g z.2 ∂R = ∫ y, g y ∂P_Y := hr_g.2.trans hg_eq
      change (∫ z, ((fun w ↦ r w * f w.1) + (fun w ↦ r w * g w.2)) z -
          (fun w ↦ lam * (Convex.scalarFenchelConjugate φ (q w)).toReal) z ∂R) = _
      rw [h_sub]
      change (∫ z, (fun w ↦ r w * f w.1) z + (fun w ↦ r w * g w.2) z ∂R) -
          (∫ z, lam * (Convex.scalarFenchelConjugate φ (q z)).toReal ∂R) = _
      rw [h_add, h_cmul]
      change (∫ z, r z * f z.1 ∂R) + (∫ z, r z * g z.2 ∂R) -
          lam * ∫ z, (Convex.scalarFenchelConjugate φ (q z)).toReal ∂R = _
      rw [hfx, hgy]
    have h_rhs_eval :
        (∫ z, r z * c z + lam * (φ (r z)).toReal ∂R) =
          ∫ z, c z ∂π + lam * ∫ z, (φ (r z)).toReal ∂R := by
      have h_add := integral_add hr_c.1 (hφ_int.const_mul lam)
      have h_cmul : ∫ z, lam * (φ (r z)).toReal ∂R = lam * ∫ z, (φ (r z)).toReal ∂R :=
        integral_const_mul lam _
      rw [h_add, h_cmul, hr_c.2]
    rw [h_lhs_eval, h_rhs_eval] at h_int_le
    exact EReal.coe_le_coe_iff.mpr h_int_le
  · exact le_top
  · exact bot_le
  · exact bot_le

/-- Weak duality in supremum–infimum form:
$\sup_{f, g} \mathscr{J}_{\phi,\mathsf{c},\lambda}(f, g) \le
\inf_\pi \mathscr{I}_{\phi,\mathsf{c},\lambda}(\pi)$. -/
theorem iSup_phiDivergenceDualObj_le_iInf_phiDivergencePrimalObj {X : Type u} {Y : Type v}
    [MeasurableSpace X] [MeasurableSpace Y]
    {φ : ℝ → EReal} (hφ : Convex.IsLegendreGenerator φ)
    (c : X × Y → ℝ) (lam : ℝ)
    (P_X : Measure X) (P_Y : Measure Y)
    [IsProbabilityMeasure P_X] [IsProbabilityMeasure P_Y] :
    (⨆ (f : X → ℝ) (g : Y → ℝ), phiDivergenceDualObj φ c lam P_X P_Y f g) ≤
      ⨅ (π : Measure (X × Y)), phiDivergencePrimalObj φ c lam P_X P_Y π :=
  iSup₂_le fun f g ↦ le_iInf fun π ↦
    phiDivergenceDualObj_le_phiDivergencePrimalObj hφ c lam P_X P_Y f g π

/-- For any Legendre-type divergence generator $\phi$, its Fenchel conjugate vanishes at $0$:
$\phi^*(0) = 0$. -/
theorem scalarFenchelConjugate_zero_of_isLegendreGenerator
    {φ : ℝ → EReal} (hφ : Convex.IsLegendreGenerator φ) :
    Convex.scalarFenchelConjugate φ 0 = 0 := by
  have h1 : (1 : ℝ) ∈ interior (Convex.scalarEffectiveDomain φ) := by
    rw [hφ.interior_effectiveDomain_eq_Ioi]
    norm_num
  have h := hφ.toIsScalarLegendreType.scalarFenchelConjugate_deriv_eq h1
  simpa [hφ.deriv_one, hφ.phi_one] using h

/-- For any Legendre-type generator $\phi$, zero cost, and positive regularization $\lambda > 0$,
evaluating `phiDivergenceDualObj` at zero potentials $(0, 0)$ yields $0$. -/
theorem phiDivergenceDualObj_zero_potentials {X : Type u} {Y : Type v}
    [MeasurableSpace X] [MeasurableSpace Y]
    {φ : ℝ → EReal} (hφ : Convex.IsLegendreGenerator φ)
    {lam : ℝ} (hlam : 0 < lam)
    (P_X : Measure X) (P_Y : Measure Y) :
    phiDivergenceDualObj φ (fun _ : X × Y ↦ 0) lam P_X P_Y
      (fun _ ↦ 0) (fun _ ↦ 0) = 0 := by
  classical
  have hconj : Convex.scalarFenchelConjugate φ 0 = 0 :=
    scalarFenchelConjugate_zero_of_isLegendreGenerator hφ
  rw [phiDivergenceDualObj_def]
  dsimp only
  have hcond : 0 < lam ∧
      (Measurable (fun _ : X ↦ (0 : ℝ)) ∧ ∃ Mf : ℝ, ∀ x : X, |(0 : ℝ)| ≤ Mf) ∧
      (Measurable (fun _ : Y ↦ (0 : ℝ)) ∧ ∃ Mg : ℝ, ∀ y : Y, |(0 : ℝ)| ≤ Mg) ∧
      (∀ᵐ z ∂(P_X.prod P_Y),
        Convex.scalarFenchelConjugate φ (((0 : ℝ) + 0 - 0) / lam) ≠ ⊥ ∧
        Convex.scalarFenchelConjugate φ (((0 : ℝ) + 0 - 0) / lam) ≠ ⊤) ∧
      Integrable (fun z : X × Y ↦
        (Convex.scalarFenchelConjugate φ (((0 : ℝ) + 0 - 0) / lam)).toReal) (P_X.prod P_Y) :=
    ⟨hlam, ⟨measurable_const, 0, fun _ ↦ by norm_num⟩,
      ⟨measurable_const, 0, fun _ ↦ by norm_num⟩,
      ae_of_all _ fun _ ↦ by simp [hconj],
      by simp [hconj]⟩
  rw [ite_eq_left hcond]
  simp [hconj]

/-- For any Legendre-type generator $\phi$, zero cost, and positive regularization $\lambda > 0$,
evaluating `phiDivergencePrimalObj` at the product coupling $P_X \otimes P_Y$ yields $0$. -/
theorem phiDivergencePrimalObj_prod_zero {X : Type u} {Y : Type v}
    [MeasurableSpace X] [MeasurableSpace Y]
    {φ : ℝ → EReal} (hφ : Convex.IsLegendreGenerator φ)
    {lam : ℝ} (hlam : 0 < lam)
    (P_X : Measure X) (P_Y : Measure Y)
    [IsProbabilityMeasure P_X] [IsProbabilityMeasure P_Y] :
    phiDivergencePrimalObj φ (fun _ : X × Y ↦ 0) lam P_X P_Y (P_X.prod P_Y) = 0 := by
  classical
  have hcoup : TauCeti.IsCoupling (P_X.prod P_Y) P_X P_Y := TauCeti.isCoupling_prod P_X P_Y
  have hdiv : InformationTheory.phiDiv φ (P_X.prod P_Y) (P_X.prod P_Y) = 0 :=
    InformationTheory.phiDiv_self hφ _
  rw [phiDivergencePrimalObj_def]
  rw [ite_eq_left ⟨hlam, hcoup, integrable_zero _ _ _, by simp [hdiv]⟩]
  simp [hdiv]

/-- At zero cost and positive regularization $\lambda > 0$, strong duality holds for every
Legendre-type divergence generator $\phi$: both the dual supremum and primal infimum equal $0$. -/
theorem phiDivergence_strongDuality_zero_cost {X : Type u} {Y : Type v}
    [MeasurableSpace X] [MeasurableSpace Y]
    {φ : ℝ → EReal} (hφ : Convex.IsLegendreGenerator φ)
    {lam : ℝ} (hlam : 0 < lam)
    (P_X : Measure X) (P_Y : Measure Y)
    [IsProbabilityMeasure P_X] [IsProbabilityMeasure P_Y] :
    (⨆ (f : X → ℝ) (g : Y → ℝ),
        phiDivergenceDualObj φ (fun _ : X × Y ↦ 0) lam P_X P_Y f g) = 0 ∧
      (⨅ (π : Measure (X × Y)),
        phiDivergencePrimalObj φ (fun _ : X × Y ↦ 0) lam P_X P_Y π) = 0 := by
  have h_weak := iSup_phiDivergenceDualObj_le_iInf_phiDivergencePrimalObj hφ
    (fun _ : X × Y ↦ 0) lam P_X P_Y
  have h_zero_le_sup : (0 : EReal) ≤
      ⨆ (f : X → ℝ) (g : Y → ℝ), phiDivergenceDualObj φ (fun _ : X × Y ↦ 0) lam P_X P_Y f g :=
    (phiDivergenceDualObj_zero_potentials hφ hlam P_X P_Y).symm.trans_le
      (le_iSup₂ (f := fun (f : X → ℝ) (g : Y → ℝ) ↦
        phiDivergenceDualObj φ (fun _ : X × Y ↦ 0) lam P_X P_Y f g)
        (fun _ : X ↦ (0 : ℝ)) (fun _ : Y ↦ (0 : ℝ)))
  have h_inf_le_zero : (⨅ (π : Measure (X × Y)),
      phiDivergencePrimalObj φ (fun _ : X × Y ↦ 0) lam P_X P_Y π) ≤ 0 :=
    (iInf_le _ (P_X.prod P_Y)).trans_eq (phiDivergencePrimalObj_prod_zero hφ hlam P_X P_Y)
  exact ⟨le_antisymm (h_weak.trans h_inf_le_zero) h_zero_le_sup,
    le_antisymm h_inf_le_zero (h_zero_le_sup.trans h_weak)⟩

end DualAndPrimal

end PaperLib.MeasureTheory.OptimalTransport
