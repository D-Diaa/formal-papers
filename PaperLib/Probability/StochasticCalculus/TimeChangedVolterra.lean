/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.StochasticCalculus.TimeChangedIto
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.Adjoint

import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Stochastic Calculus for Time-Changed Lévy Volterra Processes and Envelope Supergradients

Volterra-to-Itô reductions, adjoint pairing identities, and concave envelope supergradients on
`[0, T]` for forward and backward stochastic Volterra integral equations driven by time-changed
Lévy martingale random measures. All results are proved unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

1. **Forward and backward Volterra-to-Itô reductions and adjoint pairing identities**:
   every forward or backward time-changed Lévy Volterra process admits an equivalent time-changed
   Lévy Itô semimartingale representation and satisfies an adjoint pairing identity against any
   time-changed Lévy Itô process via the Hilbert-space adjoint
   `I_μ.toContinuousLinearMap.adjoint`.
2. **Concave envelope supergradient inequality**:
   if the upper envelope `w ↦ sSup (Set.range (f w))` of a real-valued family on a real normed
   space is concave and attains its supremum at `(wHat, vHat)` where `w ↦ f w vHat` has Fréchet
   derivative `L`, then `L` is a global supergradient of the envelope.

## Main definitions

* `ProbabilityTheory.fwdVolterraDrift`, `ProbabilityTheory.bwdVolterraDrift`:
  induced Itô drift rates of forward and backward time-changed Lévy Volterra processes.
* `ProbabilityTheory.IsForwardVolterraProcess`, `ProbabilityTheory.IsBackwardVolterraProcess`:
  predicates characterizing forward and backward time-changed Lévy Volterra processes on `[0, T]`.

## Main results

* `ProbabilityTheory.isForwardVolterraProcess_iff`,
  `ProbabilityTheory.isBackwardVolterraProcess_iff`: unfolding characterizations.
* `ProbabilityTheory.forward_volterra_ito_decomp`,
  `ProbabilityTheory.backward_volterra_ito_decomp`:
  Volterra-to-Itô semimartingale reductions.
* `ProbabilityTheory.forward_volterra_adjoint_pairing`,
  `ProbabilityTheory.backward_volterra_adjoint_pairing`:
  adjoint pairing identities against time-changed Lévy Itô processes.
* `ProbabilityTheory.concave_envelope_sub_le_fderiv`:
  concave envelope supergradient inequality via geometric Hahn–Banach separation.

## References

* G. Di Nunno, B. Øksendal, and F. Proske, *Malliavin Calculus for Lévy Processes with
  Applications to Finance*, Universitext, Springer, Berlin, 2008
  (`doi:10.1007/978-3-540-78572-9`).
* J. Ma and J. Yong, *Forward-Backward Stochastic Differential Equations and Their Applications*,
  Lecture Notes in Mathematics 1702, Springer, Berlin, 2007 (`doi:10.1007/978-3-540-48831-6`).
* J. Yong, *Backward stochastic Volterra integral equations and some related problems*,
  Stochastic Processes and their Applications 116 (2006), 779–795
  (`doi:10.1016/j.spa.2006.01.005`).
* K. Aase, B. Øksendal, N. Privault, and J. Ubøe, *White noise generalizations of the
  Clark–Haussmann–Ocone theorem with application to mathematical finance*, Finance and Stochastics
  4 (2000), 465–496 (`doi:10.1007/pl00013528`).
* J.-M. Bismut, *Linear Quadratic Optimal Stochastic Control with Random Coefficients*,
  SIAM J. Control Optim. 14 (1976), 419–444 (`doi:10.1137/0314028`).
-/

public section

noncomputable section

open Filter Function MeasurableSpace MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal InnerProductSpace NNReal ProbabilityTheory Topology

namespace ProbabilityTheory

/-! ### Forward and backward Volterra-to-Itô reductions and adjoint pairing identities -/

section VolterraCalculus

private lemma toLp_add_congr {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {f g h : Ω → ℝ} (hf : MemLp f 2 P) (hg : MemLp g 2 P) (hh : MemLp h 2 P)
    (hae : h =ᵐ[P] fun ω ↦ f ω + g ω) : hh.toLp h = hf.toLp f + hg.toLp g := by
  ext1
  filter_upwards [hh.coeFn_toLp, Lp.coeFn_add (hf.toLp f) (hg.toLp g),
    hf.coeFn_toLp, hg.coeFn_toLp, hae] with ω h1 h2 h3 h4 h5
  rw [h1, h2]; dsimp only [Pi.add_apply]; rw [h3, h4, h5]

private lemma toLp_sub_congr {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {f g h : Ω → ℝ} (hf : MemLp f 2 P) (hg : MemLp g 2 P) (hh : MemLp h 2 P)
    (hae : h =ᵐ[P] fun ω ↦ f ω - g ω) : hh.toLp h = hf.toLp f - hg.toLp g := by
  ext1
  filter_upwards [hh.coeFn_toLp, Lp.coeFn_sub (hf.toLp f) (hg.toLp g),
    hf.coeFn_toLp, hg.coeFn_toLp, hae] with ω h1 h2 h3 h4 h5
  rw [h1, h2]; dsimp only [Pi.sub_apply]; rw [h3, h4, h5]

private lemma toLp_neg_add_congr {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {f g h : Ω → ℝ} (hf : MemLp f 2 P) (hg : MemLp g 2 P) (hh : MemLp h 2 P)
    (hae : h =ᵐ[P] fun ω ↦ -f ω + g ω) : hh.toLp h = -hf.toLp f + hg.toLp g := by
  ext1
  filter_upwards [hh.coeFn_toLp, Lp.coeFn_add (-hf.toLp f) (hg.toLp g),
    Lp.coeFn_neg (hf.toLp f), hf.coeFn_toLp, hg.coeFn_toLp, hae] with ω h1 h2 h3 h4 h5 h6
  rw [h1, h2]; dsimp only [Pi.add_apply]; rw [h3]; dsimp only [Pi.neg_apply]; rw [h4, h5, h6]

private lemma lp_two_inner_eq' {α : Type*} {mα : MeasurableSpace α} (μ : Measure α)
    (f g : Lp ℝ 2 μ) : ⟪f, g⟫_ℝ = ∫ x, f x * g x ∂μ := by
  rw [L2.inner_def]; simp [mul_comm]

private lemma lp_setIntegral_eq_toLp {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {T : ℝ} {S : Set ℝ}
    (hST : S ⊆ Ioc 0 T) {F : ℝ → Lp ℝ 2 P}
    (hF_mem : MemLp (fun p : ℝ × Ω ↦ (F p.1 : Ω → ℝ) p.2) 2 ((volume.restrict S).prod P))
    (hF_int : IntegrableOn F S volume)
    (hF_slice : MemLp (fun ω ↦ ∫ r in S, (F r : Ω → ℝ) ω) 2 P) :
    ∫ r in S, F r = hF_slice.toLp (fun ω ↦ ∫ r in S, (F r : Ω → ℝ) ω) := by
  let μS : Measure ℝ := volume.restrict S
  have : IsFiniteMeasure μS := ⟨by
    rw [Measure.restrict_apply_univ]
    exact lt_of_le_of_lt (measure_mono hST) measure_Ioc_lt_top⟩
  refine ext_inner_left ℝ fun g ↦ ?_
  change (innerSL ℝ g) (∫ r in S, F r) =
    ⟪g, hF_slice.toLp (fun ω ↦ ∫ r in S, (F r : Ω → ℝ) ω)⟫_ℝ
  rw [((innerSL ℝ g).integral_comp_comm hF_int).symm, lp_two_inner_eq' P]
  have hcongr1 : (fun r ↦ ⟪g, F r⟫_ℝ) = fun r ↦ ∫ ω, (g : Ω → ℝ) ω * (F r : Ω → ℝ) ω ∂P := by
    ext r; exact lp_two_inner_eq' P g (F r)
  have hcongr2 : (fun ω ↦ (g : Ω → ℝ) ω *
      (hF_slice.toLp (fun ω' ↦ ∫ r in S, (F r : Ω → ℝ) ω') : Ω → ℝ) ω) =ᵐ[P]
      fun ω ↦ ∫ r in S, (g : Ω → ℝ) ω * (F r : Ω → ℝ) ω := by
    filter_upwards [hF_slice.coeFn_toLp] with ω hω; rw [hω, ← integral_const_mul]
  change (∫ r in S, ⟪g, F r⟫_ℝ) = _
  rw [hcongr1, integral_congr_ae hcongr2]
  exact integral_integral_swap (((Lp.memLp g).comp_snd μS).integrable_mul hF_mem)

private lemma forward_volterra_drift_fubini {Ω : Type*} {T t : ℝ} (htT : t ≤ T)
    {b db : ℝ → ℝ → Ω → ℝ} {ω : Ω}
    (hb_decomp : ∀ {s r : ℝ}, 0 ≤ s → s ≤ r → r ≤ T →
      b r s ω = b s s ω + ∫ u in Ioc s r, db u s ω)
    (hb_diag_int : IntegrableOn (fun s ↦ b s s ω) (Ioc 0 t) volume)
    (hdb_int : IntegrableOn (fun p : ℝ × ℝ ↦ db p.1 p.2 ω) ((Ioc 0 t) ×ˢ (Ioc 0 t)) volume) :
    ∫ s in Ioc 0 t, b t s ω = ∫ r in Ioc 0 t, (b r r ω + ∫ s in Ioc 0 r, db r s ω) := by
  let μt : Measure ℝ := volume.restrict (Ioc 0 t)
  have : IsFiniteMeasure μt := ⟨by simp [μt]⟩
  have hdb_prod : Integrable (fun p : ℝ × ℝ ↦ db p.1 p.2 ω) (μt.prod μt) := by
    rw [Measure.prod_restrict]; exact hdb_int
  let U : Set (ℝ × ℝ) := {p : ℝ × ℝ | 0 < p.2 ∧ p.2 < p.1 ∧ p.1 ≤ t}
  have hU : MeasurableSet U := (measurableSet_Ioi.preimage measurable_snd).inter
    ((measurableSet_lt measurable_snd measurable_fst).inter
      (measurableSet_Iic.preimage measurable_fst))
  have hright_eq : ∀ s ∈ Ioc 0 t,
      (∫ r in Ioc s t, db r s ω) = ∫ r, U.indicator (fun p : ℝ × ℝ ↦ db p.1 p.2 ω) (r, s) ∂μt := by
    intro s hs
    have hind : (fun r ↦ U.indicator (fun p : ℝ × ℝ ↦ db p.1 p.2 ω) (r, s)) =
        (Ioc s t).indicator (fun r ↦ db r s ω) := by
      ext r
      by_cases hr : s < r
      · by_cases hrt : r ≤ t
        · simp [U, hs.1, hr, hrt]
        · have : r ∉ Ioc s t := fun h ↦ hrt h.2; simp [U, hs.1, hr, hrt, this]
      · have : r ∉ Ioc s t := fun h ↦ hr h.1; simp [U, hr, this]
    rw [hind, integral_indicator measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc,
      inter_eq_left.mpr (Ioc_subset_Ioc_left hs.1.le)]
  have hleft_eq : ∀ r ∈ Ioc 0 t,
      (∫ s in Ioc 0 r, db r s ω) = ∫ s, U.indicator (fun p : ℝ × ℝ ↦ db p.1 p.2 ω) (r, s) ∂μt := by
    intro r hr
    rw [integral_Ioc_eq_integral_Ioo]
    have hind : (fun s ↦ U.indicator (fun p : ℝ × ℝ ↦ db p.1 p.2 ω) (r, s)) =
        (Ioo 0 r).indicator (fun s ↦ db r s ω) := by
      ext s; by_cases hs : 0 < s ∧ s < r <;> simp [U, hs, hr.2]
    rw [hind, integral_indicator measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo,
      inter_eq_left.mpr (Ioo_subset_Ioc_self.trans (Ioc_subset_Ioc_right hr.2))]
  have hinner_s_int : IntegrableOn (fun s ↦ ∫ r in Ioc s t, db r s ω) (Ioc 0 t) volume :=
    (show IntegrableOn _ (Ioc 0 t) volume from
      (hdb_prod.indicator hU).integral_prod_right).congr_fun
      (fun s hs ↦ (hright_eq s hs).symm) measurableSet_Ioc
  have hinner_r_int : IntegrableOn (fun r ↦ ∫ s in Ioc 0 r, db r s ω) (Ioc 0 t) volume :=
    (show IntegrableOn _ (Ioc 0 t) volume from (hdb_prod.indicator hU).integral_prod_left).congr_fun
      (fun r hr ↦ (hleft_eq r hr).symm) measurableSet_Ioc
  have hfub : ∫ s in Ioc 0 t, ∫ r in Ioc s t, db r s ω =
      ∫ r in Ioc 0 t, ∫ s in Ioc 0 r, db r s ω := by
    rw [setIntegral_congr_fun measurableSet_Ioc hright_eq,
      setIntegral_congr_fun measurableSet_Ioc hleft_eq]
    exact (integral_integral_swap (f := fun r s ↦
      U.indicator (fun p : ℝ × ℝ ↦ db p.1 p.2 ω) (r, s)) (hdb_prod.indicator hU)).symm
  rw [setIntegral_congr_fun measurableSet_Ioc (fun s hs ↦ hb_decomp hs.1.le hs.2 htT),
    integral_add hb_diag_int hinner_s_int, hfub, ← integral_add hb_diag_int hinner_r_int]

private lemma backward_volterra_drift_fubini {Ω : Type*} {T t : ℝ} (ht0 : 0 ≤ t)
    {g dg : ℝ → ℝ → Ω → ℝ} {ω : Ω}
    (hg_decomp : ∀ {r s : ℝ}, 0 ≤ r → r ≤ s → s ≤ T →
      g r s ω = g s s ω + ∫ u in Ioc r s, dg u s ω)
    (hg_diag_int : IntegrableOn (fun s ↦ g s s ω) (Ioc t T) volume)
    (hdg_int : IntegrableOn (fun p : ℝ × ℝ ↦ dg p.1 p.2 ω) ((Ioc t T) ×ˢ (Ioc t T)) volume) :
    ∫ s in Ioc t T, g t s ω = ∫ r in Ioc t T, (g r r ω + ∫ s in Ioc r T, dg r s ω) := by
  let μt : Measure ℝ := volume.restrict (Ioc t T)
  have : IsFiniteMeasure μt := ⟨by simp [μt]⟩
  have hdg_prod : Integrable (fun p : ℝ × ℝ ↦ dg p.1 p.2 ω) (μt.prod μt) := by
    rw [Measure.prod_restrict]; exact hdg_int
  let U : Set (ℝ × ℝ) := {p : ℝ × ℝ | t < p.1 ∧ p.1 < p.2 ∧ p.2 ≤ T}
  have hU : MeasurableSet U := (measurableSet_Ioi.preimage measurable_fst).inter
    ((measurableSet_lt measurable_fst measurable_snd).inter
      (measurableSet_Iic.preimage measurable_snd))
  have hright_eq : ∀ s ∈ Ioc t T,
      (∫ r in Ioc t s, dg r s ω) = ∫ r, U.indicator (fun p : ℝ × ℝ ↦ dg p.1 p.2 ω) (r, s) ∂μt := by
    intro s hs
    rw [integral_Ioc_eq_integral_Ioo]
    have hind : (fun r ↦ U.indicator (fun p : ℝ × ℝ ↦ dg p.1 p.2 ω) (r, s)) =
        (Ioo t s).indicator (fun r ↦ dg r s ω) := by
      ext r
      by_cases hr : r < s
      · by_cases hrt : t < r
        · simp [U, hr, hrt, hs.2]
        · have : r ∉ Ioo t s := fun h ↦ hrt h.1; simp [U, hr, hrt, hs.2, this]
      · have : r ∉ Ioo t s := fun h ↦ hr h.2; simp [U, hr, this]
    rw [hind, integral_indicator measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo,
      inter_eq_left.mpr (Ioo_subset_Ioc_self.trans (Ioc_subset_Ioc_right hs.2))]
  have hleft_eq : ∀ r ∈ Ioc t T,
      (∫ s in Ioc r T, dg r s ω) = ∫ s, U.indicator (fun p : ℝ × ℝ ↦ dg p.1 p.2 ω) (r, s) ∂μt := by
    intro r hr
    have hind : (fun s ↦ U.indicator (fun p : ℝ × ℝ ↦ dg p.1 p.2 ω) (r, s)) =
        (Ioc r T).indicator (fun s ↦ dg r s ω) := by
      ext s; by_cases hs : r < s ∧ s ≤ T <;> simp [U, hr.1, hs]
    rw [hind, integral_indicator measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc,
      inter_eq_left.mpr (Ioc_subset_Ioc_left hr.1.le)]
  have hinner_s_int : IntegrableOn (fun s ↦ ∫ r in Ioc t s, dg r s ω) (Ioc t T) volume :=
    (show IntegrableOn _ (Ioc t T) volume from
      (hdg_prod.indicator hU).integral_prod_right).congr_fun
      (fun s hs ↦ (hright_eq s hs).symm) measurableSet_Ioc
  have hinner_r_int : IntegrableOn (fun r ↦ ∫ s in Ioc r T, dg r s ω) (Ioc t T) volume :=
    (show IntegrableOn _ (Ioc t T) volume from (hdg_prod.indicator hU).integral_prod_left).congr_fun
      (fun r hr ↦ (hleft_eq r hr).symm) measurableSet_Ioc
  have hfub : ∫ s in Ioc t T, ∫ r in Ioc t s, dg r s ω =
      ∫ r in Ioc t T, ∫ s in Ioc r T, dg r s ω := by
    rw [setIntegral_congr_fun measurableSet_Ioc hright_eq,
      setIntegral_congr_fun measurableSet_Ioc hleft_eq]
    exact (integral_integral_swap (f := fun r s ↦
      U.indicator (fun p : ℝ × ℝ ↦ dg p.1 p.2 ω) (r, s)) (hdg_prod.indicator hU)).symm
  rw [setIntegral_congr_fun measurableSet_Ioc (fun s hs ↦ hg_decomp ht0 hs.1.le hs.2),
    integral_add hg_diag_int hinner_s_int, hfub, ← integral_add hg_diag_int hinner_r_int]

/-- Induced Itô drift rate `b(t, t) + ∫₀ᵗ ∂₁b(t, s) ds + I_μ(∂₁κ(t)|_{[0, t]})` of a forward
time-changed Lévy Volterra process. -/
abbrev fwdVolterraDrift {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω)
    (𝒢 : Filtration ℝ mΩ) (T : ℝ) (lamB lamH : ℝ → Ω → ℝ) (ν : Measure ℝ)
    (I_μ : predictableL2Submodule P 𝒢 T lamB lamH ν →ₗᵢ[ℝ] Lp ℝ 2 P)
    (b db : ℝ → ℝ → Ω → ℝ) (dκ : ℝ → predictableL2Submodule P 𝒢 T lamB lamH ν) :
    ℝ → Ω → ℝ :=
  fun t ω ↦ b t t ω + (∫ s in Ioc 0 t, db t s ω) +
    (I_μ (timeRestrictPredictable P 𝒢 T lamB lamH ν t (dκ t)) : Lp ℝ 2 P) ω

/-- Pointwise evaluation of `fwdVolterraDrift`. -/
@[simp]
theorem fwdVolterraDrift_apply {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω)
    (𝒢 : Filtration ℝ mΩ) (T : ℝ) (lamB lamH : ℝ → Ω → ℝ) (ν : Measure ℝ)
    (I_μ : predictableL2Submodule P 𝒢 T lamB lamH ν →ₗᵢ[ℝ] Lp ℝ 2 P)
    (b db : ℝ → ℝ → Ω → ℝ) (dκ : ℝ → predictableL2Submodule P 𝒢 T lamB lamH ν)
    (t : ℝ) (ω : Ω) :
    fwdVolterraDrift P 𝒢 T lamB lamH ν I_μ b db dκ t ω =
      b t t ω + (∫ s in Ioc 0 t, db t s ω) +
        (I_μ (timeRestrictPredictable P 𝒢 T lamB lamH ν t (dκ t)) : Lp ℝ 2 P) ω := rfl

/-- Induced Itô drift rate `-(g(t, t) + ∫_t^T ∂₁g(t, s) ds) + I_μ(∂₁ψ(t)|_{(t, T]})` of a backward
time-changed Lévy Volterra process. -/
abbrev bwdVolterraDrift {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω)
    (𝒢 : Filtration ℝ mΩ) (T : ℝ) (lamB lamH : ℝ → Ω → ℝ) (ν : Measure ℝ)
    (I_μ : predictableL2Submodule P 𝒢 T lamB lamH ν →ₗᵢ[ℝ] Lp ℝ 2 P)
    (g dg : ℝ → ℝ → Ω → ℝ) (dψ : ℝ → predictableL2Submodule P 𝒢 T lamB lamH ν) :
    ℝ → Ω → ℝ :=
  fun t ω ↦ -(g t t ω + ∫ s in Ioc t T, dg t s ω) +
    (I_μ (dψ t - timeRestrictPredictable P 𝒢 T lamB lamH ν t (dψ t)) : Lp ℝ 2 P) ω

/-- Pointwise evaluation of `bwdVolterraDrift`. -/
@[simp]
theorem bwdVolterraDrift_apply {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω)
    (𝒢 : Filtration ℝ mΩ) (T : ℝ) (lamB lamH : ℝ → Ω → ℝ) (ν : Measure ℝ)
    (I_μ : predictableL2Submodule P 𝒢 T lamB lamH ν →ₗᵢ[ℝ] Lp ℝ 2 P)
    (g dg : ℝ → ℝ → Ω → ℝ) (dψ : ℝ → predictableL2Submodule P 𝒢 T lamB lamH ν)
    (t : ℝ) (ω : Ω) :
    bwdVolterraDrift P 𝒢 T lamB lamH ν I_μ g dg dψ t ω =
      -(g t t ω + ∫ s in Ioc t T, dg t s ω) +
        (I_μ (dψ t - timeRestrictPredictable P 𝒢 T lamB lamH ν t (dψ t)) : Lp ℝ 2 P) ω := rfl

/-- A process `X : ℝ → Lp ℝ 2 P` is a *forward time-changed Lévy Volterra process* on `[0, T]`
with initial value `X₀`, Volterra drift kernel `(b, db)`, and Volterra predictable kernel
`(κ, κ_diag, dκ)` if `X t = X₀ + ∫₀ᵗ b(t, s) ds + I_μ(κ_t)` with
`b(t, s) = b(s, s) + ∫_s^t db(r, s) dr` and `κ_t = κ_diag|_{[0, t]} + ∫₀ᵗ dκ(r)|_{[0, r]} dr`, and
the induced Itô drift rate `α_X(t) = b(t, t) + ∫₀ᵗ db(t, s) ds + I_μ(dκ(t)|_{[0, t]})` is adapted
and `L²`-integrable. -/
@[expose]
def IsForwardVolterraProcess {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω)
    (𝒢 : Filtration ℝ mΩ) (T : ℝ) (lamB lamH : ℝ → Ω → ℝ) (ν : Measure ℝ)
    (I_μ : predictableL2Submodule P 𝒢 T lamB lamH ν →ₗᵢ[ℝ] Lp ℝ 2 P)
    (X : ℝ → Lp ℝ 2 P) (X₀ : Lp ℝ 2 P) (b db : ℝ → ℝ → Ω → ℝ)
    (κ_diag : predictableL2Submodule P 𝒢 T lamB lamH ν)
    (dκ κ : ℝ → predictableL2Submodule P 𝒢 T lamB lamH ν) : Prop :=
  (∃ x₀ : Ω → ℝ, Measurable[𝒢 0] x₀ ∧ (X₀ : Ω → ℝ) =ᵐ[P] x₀) ∧
    (∀ {s t : ℝ}, 0 ≤ s → s ≤ t → t ≤ T → ∀ ω, b t s ω = b s s ω + ∫ r in Ioc s t, db r s ω) ∧
    (∀ t ∈ Icc 0 T, ∀ᵐ ω ∂P, IntegrableOn (fun s ↦ b s s ω) (Ioc 0 t) volume) ∧
    (∀ t ∈ Icc 0 T, ∀ᵐ ω ∂P,
      IntegrableOn (fun p : ℝ × ℝ ↦ db p.1 p.2 ω) ((Ioc 0 t) ×ˢ (Ioc 0 t)) volume) ∧
    (∀ t ∈ Icc 0 T, κ t = timeRestrictPredictable P 𝒢 T lamB lamH ν t κ_diag +
      ∫ r in Ioc 0 t, timeRestrictPredictable P 𝒢 T lamB lamH ν r (dκ r)) ∧
    (∀ t ∈ Icc 0 T, IntegrableOn
      (fun r ↦ I_μ (timeRestrictPredictable P 𝒢 T lamB lamH ν r (dκ r))) (Ioc 0 t) volume) ∧
    MemLp (fun p : ℝ × Ω ↦
      (I_μ (timeRestrictPredictable P 𝒢 T lamB lamH ν p.1 (dκ p.1)) : Lp ℝ 2 P) p.2) 2
      ((volume.restrict (Ioc 0 T)).prod P) ∧
    (∀ t ∈ Icc 0 T, MemLp (fun ω ↦ ∫ r in Ioc 0 t,
      (I_μ (timeRestrictPredictable P 𝒢 T lamB lamH ν r (dκ r)) : Lp ℝ 2 P) ω) 2 P) ∧
    (∀ t ∈ Icc 0 T, ∃ hb : MemLp (fun ω ↦ ∫ s in Ioc 0 t, b t s ω) 2 P,
      X t = X₀ + hb.toLp (fun ω ↦ ∫ s in Ioc 0 t, b t s ω) + I_μ (κ t)) ∧
    Measurable (Function.uncurry (fwdVolterraDrift P 𝒢 T lamB lamH ν I_μ b db dκ)) ∧
    (∀ t ∈ Icc 0 T, Measurable[𝒢 t] (fwdVolterraDrift P 𝒢 T lamB lamH ν I_μ b db dκ t)) ∧
    MemLp (Function.uncurry (fwdVolterraDrift P 𝒢 T lamB lamH ν I_μ b db dκ)) 2
      ((volume.restrict (Ioc 0 T)).prod P) ∧
    ∀ t ∈ Icc 0 T, MemLp (fwdVolterraDrift P 𝒢 T lamB lamH ν I_μ b db dκ t) 2 P

/-- Unfolding characterization of `IsForwardVolterraProcess`. -/
theorem isForwardVolterraProcess_iff {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω)
    (𝒢 : Filtration ℝ mΩ) (T : ℝ) (lamB lamH : ℝ → Ω → ℝ) (ν : Measure ℝ)
    (I_μ : predictableL2Submodule P 𝒢 T lamB lamH ν →ₗᵢ[ℝ] Lp ℝ 2 P)
    (X : ℝ → Lp ℝ 2 P) (X₀ : Lp ℝ 2 P) (b db : ℝ → ℝ → Ω → ℝ)
    (κ_diag : predictableL2Submodule P 𝒢 T lamB lamH ν)
    (dκ κ : ℝ → predictableL2Submodule P 𝒢 T lamB lamH ν) :
    IsForwardVolterraProcess P 𝒢 T lamB lamH ν I_μ X X₀ b db κ_diag dκ κ ↔
      (∃ x₀ : Ω → ℝ, Measurable[𝒢 0] x₀ ∧ (X₀ : Ω → ℝ) =ᵐ[P] x₀) ∧
        (∀ {s t : ℝ}, 0 ≤ s → s ≤ t → t ≤ T → ∀ ω, b t s ω = b s s ω + ∫ r in Ioc s t, db r s ω) ∧
        (∀ t ∈ Icc 0 T, ∀ᵐ ω ∂P, IntegrableOn (fun s ↦ b s s ω) (Ioc 0 t) volume) ∧
        (∀ t ∈ Icc 0 T, ∀ᵐ ω ∂P,
          IntegrableOn (fun p : ℝ × ℝ ↦ db p.1 p.2 ω) ((Ioc 0 t) ×ˢ (Ioc 0 t)) volume) ∧
        (∀ t ∈ Icc 0 T, κ t = timeRestrictPredictable P 𝒢 T lamB lamH ν t κ_diag +
          ∫ r in Ioc 0 t, timeRestrictPredictable P 𝒢 T lamB lamH ν r (dκ r)) ∧
        (∀ t ∈ Icc 0 T, IntegrableOn
          (fun r ↦ I_μ (timeRestrictPredictable P 𝒢 T lamB lamH ν r (dκ r))) (Ioc 0 t) volume) ∧
        MemLp (fun p : ℝ × Ω ↦
          (I_μ (timeRestrictPredictable P 𝒢 T lamB lamH ν p.1 (dκ p.1)) : Lp ℝ 2 P) p.2) 2
          ((volume.restrict (Ioc 0 T)).prod P) ∧
        (∀ t ∈ Icc 0 T, MemLp (fun ω ↦ ∫ r in Ioc 0 t,
          (I_μ (timeRestrictPredictable P 𝒢 T lamB lamH ν r (dκ r)) : Lp ℝ 2 P) ω) 2 P) ∧
        (∀ t ∈ Icc 0 T, ∃ hb : MemLp (fun ω ↦ ∫ s in Ioc 0 t, b t s ω) 2 P,
          X t = X₀ + hb.toLp (fun ω ↦ ∫ s in Ioc 0 t, b t s ω) + I_μ (κ t)) ∧
        Measurable (Function.uncurry (fwdVolterraDrift P 𝒢 T lamB lamH ν I_μ b db dκ)) ∧
        (∀ t ∈ Icc 0 T, Measurable[𝒢 t] (fwdVolterraDrift P 𝒢 T lamB lamH ν I_μ b db dκ t)) ∧
        MemLp (Function.uncurry (fwdVolterraDrift P 𝒢 T lamB lamH ν I_μ b db dκ)) 2
          ((volume.restrict (Ioc 0 T)).prod P) ∧
        ∀ t ∈ Icc 0 T, MemLp (fwdVolterraDrift P 𝒢 T lamB lamH ν I_μ b db dκ t) 2 P :=
  Iff.rfl

/-- A process `Y : ℝ → Lp ℝ 2 P` is a *backward time-changed Lévy Volterra process* on `[0, T]`
with terminal value `Y_T`, backward Volterra drift kernel `(g, dg)`, and backward predictable
kernel `(ψ, ψ_diag, dψ)` if `Y t = Y_T + ∫_t^T g(t, s) ds - (I_μ(ψ_t) - I_μ(ψ_t|_{[0, t]}))` with
`g(t, s) = g(s, s) + ∫_t^s dg(r, s) dr` and
`ψ_t - ψ_t|_{[0, t]} = (ψ_diag - ψ_diag|_{[0, t]}) + ∫_t^T (dψ(r) - dψ(r)|_{[0, r]}) dr`, and the
induced forward Itô drift rate
`α_Y(t) = -(g(t, t) + ∫_t^T dg(t, s) ds) + I_μ(dψ(t) - dψ(t)|_{[0, t]})` is adapted and
`L²`-integrable. -/
@[expose]
def IsBackwardVolterraProcess {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω)
    (𝒢 : Filtration ℝ mΩ) (T : ℝ) (lamB lamH : ℝ → Ω → ℝ) (ν : Measure ℝ)
    (I_μ : predictableL2Submodule P 𝒢 T lamB lamH ν →ₗᵢ[ℝ] Lp ℝ 2 P)
    (Y : ℝ → Lp ℝ 2 P) (Y_T : Lp ℝ 2 P) (g dg : ℝ → ℝ → Ω → ℝ)
    (ψ_diag : predictableL2Submodule P 𝒢 T lamB lamH ν)
    (dψ ψ : ℝ → predictableL2Submodule P 𝒢 T lamB lamH ν) : Prop :=
  (∃ y₀ : Ω → ℝ, Measurable[𝒢 0] y₀ ∧ (Y 0 : Ω → ℝ) =ᵐ[P] y₀) ∧
    (∀ {r s : ℝ}, 0 ≤ r → r ≤ s → s ≤ T → ∀ ω, g r s ω = g s s ω + ∫ u in Ioc r s, dg u s ω) ∧
    (∀ t ∈ Icc 0 T, ∀ᵐ ω ∂P, IntegrableOn (fun s ↦ g s s ω) (Ioc t T) volume) ∧
    (∀ t ∈ Icc 0 T, ∀ᵐ ω ∂P,
      IntegrableOn (fun p : ℝ × ℝ ↦ dg p.1 p.2 ω) ((Ioc t T) ×ˢ (Ioc t T)) volume) ∧
    (∀ t ∈ Icc 0 T, ψ t - timeRestrictPredictable P 𝒢 T lamB lamH ν t (ψ t) =
      (ψ_diag - timeRestrictPredictable P 𝒢 T lamB lamH ν t ψ_diag) +
        ∫ r in Ioc t T, (dψ r - timeRestrictPredictable P 𝒢 T lamB lamH ν r (dψ r))) ∧
    (∀ t ∈ Icc 0 T, IntegrableOn
      (fun r ↦ I_μ (dψ r - timeRestrictPredictable P 𝒢 T lamB lamH ν r (dψ r)))
      (Ioc t T) volume) ∧
    MemLp (fun p : ℝ × Ω ↦
      (I_μ (dψ p.1 - timeRestrictPredictable P 𝒢 T lamB lamH ν p.1 (dψ p.1)) : Lp ℝ 2 P) p.2) 2
      ((volume.restrict (Ioc 0 T)).prod P) ∧
    (∀ t ∈ Icc 0 T, MemLp (fun ω ↦ ∫ r in Ioc t T,
      (I_μ (dψ r - timeRestrictPredictable P 𝒢 T lamB lamH ν r (dψ r)) : Lp ℝ 2 P) ω) 2 P) ∧
    (∀ t ∈ Icc 0 T, ∃ hg : MemLp (fun ω ↦ ∫ s in Ioc t T, g t s ω) 2 P,
      Y t = Y_T + hg.toLp (fun ω ↦ ∫ s in Ioc t T, g t s ω) -
        (I_μ (ψ t) - I_μ (timeRestrictPredictable P 𝒢 T lamB lamH ν t (ψ t)))) ∧
    Measurable (Function.uncurry (bwdVolterraDrift P 𝒢 T lamB lamH ν I_μ g dg dψ)) ∧
    (∀ t ∈ Icc 0 T, Measurable[𝒢 t] (bwdVolterraDrift P 𝒢 T lamB lamH ν I_μ g dg dψ t)) ∧
    MemLp (Function.uncurry (bwdVolterraDrift P 𝒢 T lamB lamH ν I_μ g dg dψ)) 2
      ((volume.restrict (Ioc 0 T)).prod P) ∧
    ∀ t ∈ Icc 0 T, MemLp (bwdVolterraDrift P 𝒢 T lamB lamH ν I_μ g dg dψ t) 2 P

/-- Unfolding characterization of `IsBackwardVolterraProcess`. -/
theorem isBackwardVolterraProcess_iff {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω)
    (𝒢 : Filtration ℝ mΩ) (T : ℝ) (lamB lamH : ℝ → Ω → ℝ) (ν : Measure ℝ)
    (I_μ : predictableL2Submodule P 𝒢 T lamB lamH ν →ₗᵢ[ℝ] Lp ℝ 2 P)
    (Y : ℝ → Lp ℝ 2 P) (Y_T : Lp ℝ 2 P) (g dg : ℝ → ℝ → Ω → ℝ)
    (ψ_diag : predictableL2Submodule P 𝒢 T lamB lamH ν)
    (dψ ψ : ℝ → predictableL2Submodule P 𝒢 T lamB lamH ν) :
    IsBackwardVolterraProcess P 𝒢 T lamB lamH ν I_μ Y Y_T g dg ψ_diag dψ ψ ↔
      (∃ y₀ : Ω → ℝ, Measurable[𝒢 0] y₀ ∧ (Y 0 : Ω → ℝ) =ᵐ[P] y₀) ∧
        (∀ {r s : ℝ}, 0 ≤ r → r ≤ s → s ≤ T → ∀ ω, g r s ω = g s s ω + ∫ u in Ioc r s, dg u s ω) ∧
        (∀ t ∈ Icc 0 T, ∀ᵐ ω ∂P, IntegrableOn (fun s ↦ g s s ω) (Ioc t T) volume) ∧
        (∀ t ∈ Icc 0 T, ∀ᵐ ω ∂P,
          IntegrableOn (fun p : ℝ × ℝ ↦ dg p.1 p.2 ω) ((Ioc t T) ×ˢ (Ioc t T)) volume) ∧
        (∀ t ∈ Icc 0 T, ψ t - timeRestrictPredictable P 𝒢 T lamB lamH ν t (ψ t) =
          (ψ_diag - timeRestrictPredictable P 𝒢 T lamB lamH ν t ψ_diag) +
            ∫ r in Ioc t T, (dψ r - timeRestrictPredictable P 𝒢 T lamB lamH ν r (dψ r))) ∧
        (∀ t ∈ Icc 0 T, IntegrableOn
          (fun r ↦ I_μ (dψ r - timeRestrictPredictable P 𝒢 T lamB lamH ν r (dψ r)))
          (Ioc t T) volume) ∧
        MemLp (fun p : ℝ × Ω ↦
          (I_μ (dψ p.1 - timeRestrictPredictable P 𝒢 T lamB lamH ν p.1 (dψ p.1)) : Lp ℝ 2 P) p.2) 2
          ((volume.restrict (Ioc 0 T)).prod P) ∧
        (∀ t ∈ Icc 0 T, MemLp (fun ω ↦ ∫ r in Ioc t T,
          (I_μ (dψ r - timeRestrictPredictable P 𝒢 T lamB lamH ν r (dψ r)) : Lp ℝ 2 P) ω) 2 P) ∧
        (∀ t ∈ Icc 0 T, ∃ hg : MemLp (fun ω ↦ ∫ s in Ioc t T, g t s ω) 2 P,
          Y t = Y_T + hg.toLp (fun ω ↦ ∫ s in Ioc t T, g t s ω) -
            (I_μ (ψ t) - I_μ (timeRestrictPredictable P 𝒢 T lamB lamH ν t (ψ t)))) ∧
        Measurable (Function.uncurry (bwdVolterraDrift P 𝒢 T lamB lamH ν I_μ g dg dψ)) ∧
        (∀ t ∈ Icc 0 T, Measurable[𝒢 t] (bwdVolterraDrift P 𝒢 T lamB lamH ν I_μ g dg dψ t)) ∧
        MemLp (Function.uncurry (bwdVolterraDrift P 𝒢 T lamB lamH ν I_μ g dg dψ)) 2
          ((volume.restrict (Ioc 0 T)).prod P) ∧
        ∀ t ∈ Icc 0 T, MemLp (bwdVolterraDrift P 𝒢 T lamB lamH ν I_μ g dg dψ t) 2 P :=
  Iff.rfl

section VolterraTheorems

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {𝒢 : Filtration ℝ mΩ} {T : ℝ} {lamB lamH : ℝ → Ω → ℝ} {ν : Measure ℝ}
  {I_μ : predictableL2Submodule P 𝒢 T lamB lamH ν →ₗᵢ[ℝ] Lp ℝ 2 P}

/-- **Forward Volterra-to-Itô semimartingale reduction**: every forward Volterra process `X` is
a time-changed Lévy Itô process with drift rate
`α_X(t) = b(t, t) + ∫₀ᵗ db(t, s) ds + I_μ(dκ(t)|_{[0, t]})` and martingale integrand
`κ_diag`. -/
theorem forward_volterra_ito_decomp
    {X : ℝ → Lp ℝ 2 P} {X₀ : Lp ℝ 2 P} {b db : ℝ → ℝ → Ω → ℝ}
    {κ_diag : predictableL2Submodule P 𝒢 T lamB lamH ν}
    {dκ κ : ℝ → predictableL2Submodule P 𝒢 T lamB lamH ν}
    (hX : IsForwardVolterraProcess P 𝒢 T lamB lamH ν I_μ X X₀ b db κ_diag dκ κ) :
    IsTimeChangedItoProcess P 𝒢 T lamB lamH ν I_μ X X₀
      (fun t ω ↦ b t t ω + (∫ s in Ioc 0 t, db t s ω) +
        (I_μ (timeRestrictPredictable P 𝒢 T lamB lamH ν t (dκ t)) : Lp ℝ 2 P) ω)
      κ_diag := by
  rcases hX with ⟨hX₀, hb_decomp, hb_diag_int, hdb_int, hκ_decomp, hMdκ_int, hMdκ_mem,
    hMdκ_slice, hX_volterra, hαX_meas, hαX_adapt, hαX_memLp, hαX_slice⟩
  let M_dκ : ℝ → Lp ℝ 2 P := fun r ↦ I_μ (timeRestrictPredictable P 𝒢 T lamB lamH ν r (dκ r))
  let α_X : ℝ → Ω → ℝ := fun t ω ↦ b t t ω + (∫ s in Ioc 0 t, db t s ω) + (M_dκ t : Ω → ℝ) ω
  refine ⟨hX₀, hαX_meas, hαX_adapt, hαX_memLp, hαX_slice, fun t ht ↦ ?_⟩
  rcases hX_volterra t ht with ⟨hb_mem, hXt⟩
  have hα_ae_int : ∀ᵐ ω ∂P, IntegrableOn (fun r ↦ α_X r ω) (Ioc 0 t) volume :=
    ((hαX_memLp.integrable one_le_two).prod_left_ae).mono fun _ hω ↦
      (show IntegrableOn _ (Ioc 0 T) volume from hω).mono_set (Ioc_subset_Ioc_right ht.2)
  have hMdκ_ae_int : ∀ᵐ ω ∂P, IntegrableOn (fun r ↦ (M_dκ r : Ω → ℝ) ω) (Ioc 0 t) volume :=
    ((hMdκ_mem.integrable one_le_two).prod_left_ae).mono fun _ hω ↦
      (show IntegrableOn _ (Ioc 0 T) volume from hω).mono_set (Ioc_subset_Ioc_right ht.2)
  have hae_eq : (fun ω ↦ ∫ s in Ioc 0 t, α_X s ω) =ᵐ[P]
      fun ω ↦ (∫ s in Ioc 0 t, b t s ω) + ∫ r in Ioc 0 t, (M_dκ r : Ω → ℝ) ω := by
    filter_upwards [hb_diag_int t ht, hdb_int t ht, hα_ae_int, hMdκ_ae_int] with ω hbd hdb hαi hMi
    have hsub_int : IntegrableOn (fun r ↦ b r r ω + ∫ s in Ioc 0 r, db r s ω) (Ioc 0 t) volume :=
      (hαi.sub hMi).congr_fun (fun r _ ↦ by simp [α_X]) measurableSet_Ioc
    rw [show (fun r ↦ α_X r ω) = fun r ↦ (b r r ω + ∫ s in Ioc 0 r, db r s ω) + (M_dκ r : Ω → ℝ) ω
        by ext r; simp [α_X],
      integral_add hsub_int hMi,
      forward_volterra_drift_fubini ht.2 (fun hs hsr hr ↦ hb_decomp hs hsr hr ω) hbd hdb]
  have hα_mem : MemLp (fun ω ↦ ∫ s in Ioc 0 t, α_X s ω) 2 P :=
    (hb_mem.add (hMdκ_slice t ht)).ae_eq hae_eq.symm
  have hMdκ_mem_sub : MemLp (fun p : ℝ × Ω ↦ (M_dκ p.1 : Ω → ℝ) p.2) 2
      ((volume.restrict (Ioc 0 t)).prod P) :=
    hMdκ_mem.mono_measure (Measure.prod_mono
      (Measure.restrict_mono (Ioc_subset_Ioc_right ht.2) le_rfl) le_rfl)
  refine ⟨hα_mem, ?_⟩
  rw [hXt, hκ_decomp t ht, map_add, ← I_μ.integral_comp_comm,
    lp_setIntegral_eq_toLp (Ioc_subset_Ioc_right ht.2) hMdκ_mem_sub (hMdκ_int t ht)
      (hMdκ_slice t ht),
    toLp_add_congr hb_mem (hMdκ_slice t ht) hα_mem hae_eq]; abel

/-- **Forward Volterra adjoint pairing identity**: pairs a forward Volterra process `X` against an
adjoint time-changed Lévy Itô process `p` via the Hilbert-space adjoint
`I_μ.toContinuousLinearMap.adjoint`. -/
theorem forward_volterra_adjoint_pairing (hT : 0 ≤ T) [SigmaFinite ν]
    (hI : IsMartingaleIntegralOn P 𝒢 T lamB lamH ν I_μ)
    {X : ℝ → Lp ℝ 2 P} {X₀ : Lp ℝ 2 P} {b db : ℝ → ℝ → Ω → ℝ}
    {κ_diag : predictableL2Submodule P 𝒢 T lamB lamH ν}
    {dκ κ : ℝ → predictableL2Submodule P 𝒢 T lamB lamH ν}
    (hX : IsForwardVolterraProcess P 𝒢 T lamB lamH ν I_μ X X₀ b db κ_diag dκ κ)
    {p : ℝ → Lp ℝ 2 P} {p₀ : Lp ℝ 2 P} {α_p : ℝ → Ω → ℝ}
    {β_p : predictableL2Submodule P 𝒢 T lamB lamH ν}
    (hp : IsTimeChangedItoProcess P 𝒢 T lamB lamH ν I_μ p p₀ α_p β_p) :
    ∫ ω, (p T : Ω → ℝ) ω * (X T : Ω → ℝ) ω ∂P -
      ∫ ω, (p 0 : Ω → ℝ) ω * (X 0 : Ω → ℝ) ω ∂P =
      (∫ t in Ioc 0 T,
        ((∫ ω, ((p t : Ω → ℝ) ω * (b t t ω + ∫ s in Ioc 0 t, db t s ω) +
            (X t : Ω → ℝ) ω * α_p t ω) ∂P) +
          ⟪I_μ.toContinuousLinearMap.adjoint (p t),
            timeRestrictPredictable P 𝒢 T lamB lamH ν t (dκ t)⟫_ℝ)) +
        ⟪β_p, κ_diag⟫_ℝ := by
  have hX_ito := forward_volterra_ito_decomp hX
  rw [hp.integral_mul_sub_eq hT hI hX_ito]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
  have ht_cc := Ioc_subset_Icc_self ht
  let M_t : Lp ℝ 2 P := I_μ (timeRestrictPredictable P 𝒢 T lamB lamH ν t (dκ t))
  have hdrift_mem : MemLp (fun ω ↦ b t t ω + ∫ s in Ioc 0 t, db t s ω) 2 P :=
    ((hX_ito.2.2.2.2.1 t ht_cc).sub (Lp.memLp M_t)).ae_eq (ae_of_all _ fun ω ↦ by simp [M_t])
  have hi1 : Integrable (fun ω ↦ (p t : Ω → ℝ) ω * (b t t ω + ∫ s in Ioc 0 t, db t s ω) +
      (X t : Ω → ℝ) ω * α_p t ω) P :=
    ((Lp.memLp (p t)).integrable_mul hdrift_mem).add
      ((Lp.memLp (X t)).integrable_mul (hp.2.2.2.2.1 t ht_cc))
  have hi2 : Integrable (fun ω ↦ (p t : Ω → ℝ) ω * (M_t : Ω → ℝ) ω) P :=
    (Lp.memLp (p t)).integrable_mul (Lp.memLp M_t)
  rw [show (fun ω ↦ (p t : Ω → ℝ) ω * (b t t ω + (∫ s in Ioc 0 t, db t s ω) + (M_t : Ω → ℝ) ω) +
        (X t : Ω → ℝ) ω * α_p t ω) = fun ω ↦ ((p t : Ω → ℝ) ω *
        (b t t ω + ∫ s in Ioc 0 t, db t s ω) + (X t : Ω → ℝ) ω * α_p t ω) +
        (p t : Ω → ℝ) ω * (M_t : Ω → ℝ) ω by ext ω; ring,
    integral_add (f := fun ω ↦ (p t : Ω → ℝ) ω * (b t t ω + ∫ s in Ioc 0 t, db t s ω) +
      (X t : Ω → ℝ) ω * α_p t ω) (g := fun ω ↦ (p t : Ω → ℝ) ω * (M_t : Ω → ℝ) ω) hi1 hi2,
    ← lp_two_inner_eq' P (p t) M_t]
  change _ + ⟪p t, I_μ.toContinuousLinearMap
    (timeRestrictPredictable P 𝒢 T lamB lamH ν t (dκ t))⟫_ℝ = _
  rw [(ContinuousLinearMap.adjoint_inner_left I_μ.toContinuousLinearMap
    (timeRestrictPredictable P 𝒢 T lamB lamH ν t (dκ t)) (p t)).symm]

/-- **Backward Volterra-to-Itô semimartingale reduction**: every backward Volterra process `Y`
is a forward time-changed Lévy Itô process with initial value `Y 0`, drift rate
`α_Y(t) = -(g(t, t) + ∫_t^T dg(t, s) ds) + I_μ(dψ(t) - dψ(t)|_{[0, t]})`, and martingale
integrand `ψ_diag`. -/
theorem backward_volterra_ito_decomp (hT : 0 ≤ T)
    {Y : ℝ → Lp ℝ 2 P} {Y_T : Lp ℝ 2 P} {g dg : ℝ → ℝ → Ω → ℝ}
    {ψ_diag : predictableL2Submodule P 𝒢 T lamB lamH ν}
    {dψ ψ : ℝ → predictableL2Submodule P 𝒢 T lamB lamH ν}
    (hY : IsBackwardVolterraProcess P 𝒢 T lamB lamH ν I_μ Y Y_T g dg ψ_diag dψ ψ) :
    IsTimeChangedItoProcess P 𝒢 T lamB lamH ν I_μ Y (Y 0)
      (fun t ω ↦ -(g t t ω + ∫ s in Ioc t T, dg t s ω) +
        (I_μ (dψ t - timeRestrictPredictable P 𝒢 T lamB lamH ν t (dψ t)) : Lp ℝ 2 P) ω)
      ψ_diag := by
  rcases hY with ⟨hY₀, hg_decomp, hg_diag_int, hdg_int, hψ_decomp, hMdψ_int, hMdψ_mem,
    hMdψ_slice, hY_volterra, hαY_meas, hαY_adapt, hαY_memLp, hαY_slice⟩
  let M_dψ : ℝ → Lp ℝ 2 P :=
    fun r ↦ I_μ (dψ r - timeRestrictPredictable P 𝒢 T lamB lamH ν r (dψ r))
  let α_Y : ℝ → Ω → ℝ := fun t ω ↦ -(g t t ω + ∫ s in Ioc t T, dg t s ω) + (M_dψ t : Ω → ℝ) ω
  -- Step 1: establish the tail representation on `(t, T]` for every `t ∈ [0, T]`.
  have htail_rep : ∀ t ∈ Icc 0 T,
      ∃ htail : MemLp (fun ω ↦ ∫ r in Ioc t T, α_Y r ω) 2 P,
        Y t = Y_T - htail.toLp (fun ω ↦ ∫ r in Ioc t T, α_Y r ω) -
          (I_μ ψ_diag - I_μ (timeRestrictPredictable P 𝒢 T lamB lamH ν t ψ_diag)) := by
    intro t ht
    rcases hY_volterra t ht with ⟨hg_mem, hYt⟩
    have hα_ae_int : ∀ᵐ ω ∂P, IntegrableOn (fun r ↦ α_Y r ω) (Ioc t T) volume :=
      ((hαY_memLp.integrable one_le_two).prod_left_ae).mono fun _ hω ↦
        (show IntegrableOn _ (Ioc 0 T) volume from hω).mono_set (Ioc_subset_Ioc_left ht.1)
    have hMdψ_ae_int : ∀ᵐ ω ∂P, IntegrableOn (fun r ↦ (M_dψ r : Ω → ℝ) ω) (Ioc t T) volume :=
      ((hMdψ_mem.integrable one_le_two).prod_left_ae).mono fun _ hω ↦
        (show IntegrableOn _ (Ioc 0 T) volume from hω).mono_set (Ioc_subset_Ioc_left ht.1)
    have hae_eq : (fun ω ↦ ∫ r in Ioc t T, α_Y r ω) =ᵐ[P]
        fun ω ↦ -(∫ s in Ioc t T, g t s ω) + ∫ r in Ioc t T, (M_dψ r : Ω → ℝ) ω := by
      filter_upwards [hg_diag_int t ht, hdg_int t ht, hα_ae_int, hMdψ_ae_int] with ω hgd hdg hαi hMi
      have hsub_int : IntegrableOn (fun r ↦ -(g r r ω + ∫ s in Ioc r T, dg r s ω))
          (Ioc t T) volume :=
        (hαi.sub hMi).congr_fun (fun r _ ↦ by simp [α_Y]) measurableSet_Ioc
      rw [show (fun r ↦ α_Y r ω) = fun r ↦
            -(g r r ω + ∫ s in Ioc r T, dg r s ω) + (M_dψ r : Ω → ℝ) ω by ext r; simp [α_Y],
        integral_add hsub_int hMi, integral_neg,
        backward_volterra_drift_fubini ht.1 (fun hr hrs hs ↦ hg_decomp hr hrs hs ω) hgd hdg]
    have htail_mem : MemLp (fun ω ↦ ∫ r in Ioc t T, α_Y r ω) 2 P :=
      (hg_mem.neg.add (hMdψ_slice t ht)).ae_eq hae_eq.symm
    have hMdψ_mem_sub : MemLp (fun p : ℝ × Ω ↦ (M_dψ p.1 : Ω → ℝ) p.2) 2
        ((volume.restrict (Ioc t T)).prod P) :=
      hMdψ_mem.mono_measure (Measure.prod_mono
        (Measure.restrict_mono (Ioc_subset_Ioc_left ht.1) le_rfl) le_rfl)
    refine ⟨htail_mem, ?_⟩
    rw [hYt, ← map_sub, hψ_decomp t ht, map_add, map_sub, ← I_μ.integral_comp_comm,
      lp_setIntegral_eq_toLp (Ioc_subset_Ioc_left ht.1) hMdψ_mem_sub (hMdψ_int t ht)
        (hMdψ_slice t ht),
      toLp_neg_add_congr hg_mem (hMdψ_slice t ht) htail_mem hae_eq]
    abel
  -- Step 2: subtract the `t = 0` tail representation to obtain the forward Itô form on `(0, t]`.
  rcases htail_rep 0 ⟨le_rfl, hT⟩ with ⟨hfull_mem, hY0_eq⟩
  rw [timeRestrictPredictable_zero, map_zero, sub_zero] at hY0_eq
  refine ⟨hY₀, hαY_meas, hαY_adapt, hαY_memLp, hαY_slice, fun t ht ↦ ?_⟩
  rcases htail_rep t ht with ⟨htail_mem, hYt_eq⟩
  have hae_diff : (fun ω ↦ ∫ r in Ioc 0 t, α_Y r ω) =ᵐ[P]
      fun ω ↦ (∫ r in Ioc 0 T, α_Y r ω) - ∫ r in Ioc t T, α_Y r ω := by
    filter_upwards [(hαY_memLp.integrable one_le_two).prod_left_ae] with ω hω
    have hω' : IntegrableOn (fun r ↦ α_Y r ω) (Ioc 0 T) volume := hω
    have hdisj : Disjoint (Ioc 0 t) (Ioc t T) :=
      Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt_of_ge h1.2 h2.1
    rw [← Ioc_union_Ioc_eq_Ioc ht.1 ht.2, setIntegral_union hdisj measurableSet_Ioc
      (hω'.mono_set (Ioc_subset_Ioc_right ht.2)) (hω'.mono_set (Ioc_subset_Ioc_left ht.1))]
    ring
  have hinit_mem : MemLp (fun ω ↦ ∫ r in Ioc 0 t, α_Y r ω) 2 P :=
    (hfull_mem.sub htail_mem).ae_eq hae_diff.symm
  exact ⟨hinit_mem, by
    rw [hYt_eq, hY0_eq, toLp_sub_congr hfull_mem htail_mem hinit_mem hae_diff]; abel⟩

/-- **Backward Volterra adjoint pairing identity**: pairs a forward Itô process `Z` against a
backward Volterra process `Y` via the Hilbert-space adjoint `I_μ.toContinuousLinearMap.adjoint`. -/
theorem backward_volterra_adjoint_pairing (hT : 0 ≤ T) [SigmaFinite ν]
    (hI : IsMartingaleIntegralOn P 𝒢 T lamB lamH ν I_μ)
    {Y : ℝ → Lp ℝ 2 P} {Y_T : Lp ℝ 2 P} {g dg : ℝ → ℝ → Ω → ℝ}
    {ψ_diag : predictableL2Submodule P 𝒢 T lamB lamH ν}
    {dψ ψ : ℝ → predictableL2Submodule P 𝒢 T lamB lamH ν}
    (hY : IsBackwardVolterraProcess P 𝒢 T lamB lamH ν I_μ Y Y_T g dg ψ_diag dψ ψ)
    {Z : ℝ → Lp ℝ 2 P} {Z₀ : Lp ℝ 2 P} {α_Z : ℝ → Ω → ℝ}
    {β_Z : predictableL2Submodule P 𝒢 T lamB lamH ν}
    (hZ : IsTimeChangedItoProcess P 𝒢 T lamB lamH ν I_μ Z Z₀ α_Z β_Z) :
    ∫ ω, (Z T : Ω → ℝ) ω * (Y T : Ω → ℝ) ω ∂P -
      ∫ ω, (Z 0 : Ω → ℝ) ω * (Y 0 : Ω → ℝ) ω ∂P =
      (∫ t in Ioc 0 T,
        ((∫ ω, ((Y t : Ω → ℝ) ω * α_Z t ω -
            (Z t : Ω → ℝ) ω * (g t t ω + ∫ s in Ioc t T, dg t s ω)) ∂P) +
          ⟪I_μ.toContinuousLinearMap.adjoint (Z t),
            dψ t - timeRestrictPredictable P 𝒢 T lamB lamH ν t (dψ t)⟫_ℝ)) +
        ⟪β_Z, ψ_diag⟫_ℝ := by
  have hY_ito := backward_volterra_ito_decomp hT hY
  rw [hZ.integral_mul_sub_eq hT hI hY_ito]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
  have ht_cc := Ioc_subset_Icc_self ht
  let M_t : Lp ℝ 2 P := I_μ (dψ t - timeRestrictPredictable P 𝒢 T lamB lamH ν t (dψ t))
  have hdrift_mem : MemLp (fun ω ↦ g t t ω + ∫ s in Ioc t T, dg t s ω) 2 P :=
    ((Lp.memLp M_t).sub (hY_ito.2.2.2.2.1 t ht_cc)).ae_eq (ae_of_all _ fun ω ↦ by simp [M_t])
  have hi1 : Integrable (fun ω ↦ (Y t : Ω → ℝ) ω * α_Z t ω -
      (Z t : Ω → ℝ) ω * (g t t ω + ∫ s in Ioc t T, dg t s ω)) P :=
    ((Lp.memLp (Y t)).integrable_mul (hZ.2.2.2.2.1 t ht_cc)).sub
      ((Lp.memLp (Z t)).integrable_mul hdrift_mem)
  have hi2 : Integrable (fun ω ↦ (Z t : Ω → ℝ) ω * (M_t : Ω → ℝ) ω) P :=
    (Lp.memLp (Z t)).integrable_mul (Lp.memLp M_t)
  rw [show (fun ω ↦ (Z t : Ω → ℝ) ω * (-(g t t ω + ∫ s in Ioc t T, dg t s ω) + (M_t : Ω → ℝ) ω) +
        (Y t : Ω → ℝ) ω * α_Z t ω) = fun ω ↦ ((Y t : Ω → ℝ) ω * α_Z t ω -
        (Z t : Ω → ℝ) ω * (g t t ω + ∫ s in Ioc t T, dg t s ω)) +
        (Z t : Ω → ℝ) ω * (M_t : Ω → ℝ) ω by ext ω; ring,
    integral_add (f := fun ω ↦ (Y t : Ω → ℝ) ω * α_Z t ω -
      (Z t : Ω → ℝ) ω * (g t t ω + ∫ s in Ioc t T, dg t s ω))
      (g := fun ω ↦ (Z t : Ω → ℝ) ω * (M_t : Ω → ℝ) ω) hi1 hi2,
    ← lp_two_inner_eq' P (Z t) M_t]
  change _ + ⟪Z t, I_μ.toContinuousLinearMap
    (dψ t - timeRestrictPredictable P 𝒢 T lamB lamH ν t (dψ t))⟫_ℝ = _
  rw [(ContinuousLinearMap.adjoint_inner_left I_μ.toContinuousLinearMap
    (dψ t - timeRestrictPredictable P 𝒢 T lamB lamH ν t (dψ t)) (Z t)).symm]

end VolterraTheorems

end VolterraCalculus

/-! ### Concave envelope supergradient inequality via Hahn–Banach separation -/

section EnvelopeSupergradient

private lemma convex_strictHypograph {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {h : E → ℝ} (hh : ConcaveOn ℝ Set.univ h) :
    Convex ℝ {p : E × ℝ | p.2 < h p.1} := by
  intro p₁ hp₁ p₂ hp₂ a b ha hb hab
  change p₁.2 < h p₁.1 at hp₁
  change p₂.2 < h p₂.1 at hp₂
  change a * p₁.2 + b * p₂.2 < h (a • p₁ + b • p₂).1
  have hstrict : a * p₁.2 + b * p₂.2 < a * h p₁.1 + b * h p₂.1 := by
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · have hb1 : b = 1 := by linarith
      subst hb1
      simpa using hp₂
    · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hp₁ ha_pos)
        (mul_le_mul_of_nonneg_left hp₂.le hb)
  exact lt_of_lt_of_le hstrict (hh.2 (Set.mem_univ p₁.1) (Set.mem_univ p₂.1) ha hb hab)

private lemma isOpen_strictHypograph_of_concaveOn
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {h : E → ℝ} (hh : ConcaveOn ℝ Set.univ h)
    {wHat : E} {M δ : ℝ} (hδ_pos : 0 < δ)
    (h_lower : ∀ x : E, dist x wHat < δ → M ≤ h x) :
    IsOpen {p : E × ℝ | p.2 < h p.1} := by
  rw [Metric.isOpen_iff]
  rintro ⟨w₀, r₀⟩ hr₀
  change r₀ < h w₀ at hr₀
  let w₁ : E := (2 : ℝ) • w₀ - wHat
  let B : ℝ := (M + h w₁) / 2
  have h_ball_B : ∀ z : E, dist z w₀ < δ / 2 → B ≤ h z := fun z hz ↦ by
    let x : E := wHat + (2 : ℝ) • (z - w₀)
    have hx_ball : dist x wHat < δ := by
      rw [dist_eq_norm, show x - wHat = (2 : ℝ) • (z - w₀) by simp [x], norm_smul,
        Real.norm_of_nonneg (by norm_num)]
      rw [dist_eq_norm] at hz
      linarith
    have hz_mid : (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • w₁ = z := by
      simp only [x, w₁, smul_add, smul_sub, smul_smul]
      norm_num
      module
    have hhz := hh.2 (Set.mem_univ x) (Set.mem_univ w₁)
      (by norm_num) (by norm_num) (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
    rw [hz_mid] at hhz
    simp only [smul_eq_mul] at hhz
    change (1 / 2 : ℝ) * h x + (1 / 2 : ℝ) * h w₁ ≤ h z at hhz
    have hMx : M ≤ h x := h_lower x hx_ball
    dsimp only [B]
    linarith
  let gap : ℝ := h w₀ - r₀
  have hgap_pos : 0 < gap := sub_pos.mpr hr₀
  let denom : ℝ := |h w₀ - B| + 1
  have hdenom_pos : 0 < denom := by positivity
  let t : ℝ := min (1 / 2) (gap / (4 * denom))
  have ht_pos : 0 < t := lt_min (by norm_num) (div_pos hgap_pos (by positivity))
  have h1mt_pos : 0 < 1 - t := sub_pos.mpr (lt_of_le_of_lt (min_le_left _ _) (by norm_num))
  refine ⟨min (t * (δ / 2)) (gap / 2),
    lt_min (mul_pos ht_pos (half_pos hδ_pos)) (half_pos hgap_pos), ?_⟩
  rintro ⟨u, r⟩ hur
  rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff] at hur
  have hu_dist : dist u w₀ < t * (δ / 2) := lt_of_lt_of_le hur.1 (min_le_left _ _)
  have hr_dist : dist r r₀ < gap / 2 := lt_of_lt_of_le hur.2 (min_le_right _ _)
  let z : E := w₀ + t⁻¹ • (u - w₀)
  have hz_ball : dist z w₀ < δ / 2 := by
    rw [dist_eq_norm, show z - w₀ = t⁻¹ • (u - w₀) by simp [z], norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr ht_pos.le)]
    rw [dist_eq_norm] at hu_dist
    calc t⁻¹ * ‖u - w₀‖ < t⁻¹ * (t * (δ / 2)) :=
          mul_lt_mul_of_pos_left hu_dist (inv_pos.mpr ht_pos)
      _ = δ / 2 := by field_simp [ht_pos.ne']
  have hu_comb : (1 - t) • w₀ + t • z = u := by
    have hmul : t • (t⁻¹ • (u - w₀)) = u - w₀ := by
      rw [smul_smul, mul_inv_cancel₀ ht_pos.ne', one_smul]
    simp only [z, sub_smul, one_smul, smul_add, hmul]
    module
  have hhu : (1 - t) * h w₀ + t * h z ≤ h u := by
    simpa [hu_comb] using hh.2 (Set.mem_univ w₀) (Set.mem_univ z)
      h1mt_pos.le ht_pos.le (sub_add_cancel 1 t)
  have ht_bound : t * |h w₀ - B| ≤ gap / 4 := by
    calc t * |h w₀ - B| ≤ (gap / (4 * denom)) * denom :=
          mul_le_mul (min_le_right _ _) (by simp [denom]) (abs_nonneg _) (by positivity)
      _ = gap / 4 := by field_simp [hdenom_pos.ne']
  have hr_lt : r < r₀ + gap / 2 := by
    rw [Real.dist_eq, abs_lt] at hr_dist
    linarith
  have h_abs : -(t * |h w₀ - B|) ≤ t * (B - h w₀) := by
    have h2 := neg_abs_le (B - h w₀)
    rw [abs_sub_comm B (h w₀)] at h2
    nlinarith
  have htBz : t * B ≤ t * h z := mul_le_mul_of_nonneg_left (h_ball_B z hz_ball) ht_pos.le
  dsimp only [gap] at hr_lt ht_bound
  change r < h u
  linarith

/-- **Concave envelope supergradient inequality**: if `h w := sSup (Set.range (f w))` is
pointwise bounded above and concave on a real normed space `E`, attains its supremum at
`(wHat, vHat)` (`h wHat = f wHat vHat`), and `w ↦ f w vHat` is Fréchet-differentiable at `wHat`
with derivative `L`, then `L` is a global supergradient of the envelope:
`f w v - f wHat vHat ≤ L (w - wHat)` for all `w : E` and `v : A`. -/
theorem concave_envelope_sub_le_fderiv
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A : Type*}
    (f : E → A → ℝ) (wHat : E) (vHat : A) (L : E →L[ℝ] ℝ)
    (h_bdd : ∀ w : E, BddAbove (Set.range (f w)))
    (h_concave : ConcaveOn ℝ Set.univ (fun w ↦ sSup (Set.range (f w))))
    (h_att : sSup (Set.range (f wHat)) = f wHat vHat)
    (h_fderiv : HasFDerivAt (fun w ↦ f w vHat) L wHat)
    (w : E) (v : A) :
    f w v - f wHat vHat ≤ L (w - wHat) := by
  let h : E → ℝ := fun u ↦ sSup (Set.range (f u))
  let S : Set (E × ℝ) := {p : E × ℝ | p.2 < h p.1}
  have hf_le_h : ∀ (u : E) (a : A), f u a ≤ h u :=
    fun u a ↦ le_csSup (h_bdd u) (Set.mem_range_self a)
  -- Step 1: separate the open convex strict hypograph `S` from `(wHat, h wHat)`.
  have hS_conv : Convex ℝ S := convex_strictHypograph h_concave
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp h_fderiv.continuousAt 1 zero_lt_one
  have hS_open : IsOpen S :=
    isOpen_strictHypograph_of_concaveOn (M := f wHat vHat - 1) h_concave hδ_pos fun x hx ↦ by
      have hx_f := hδ hx
      rw [Real.dist_eq, abs_lt] at hx_f
      linarith [hf_le_h x vHat]
  obtain ⟨φ, hφ⟩ := geometric_hahn_banach_open_point hS_conv hS_open
    (show (wHat, h wHat) ∉ S from lt_irrefl (h wHat))
  -- Step 2: extract a continuous supergradient `M : E →L[ℝ] ℝ` from the separating functional `φ`.
  let φ₁ : E →L[ℝ] ℝ := φ.comp (ContinuousLinearMap.inl ℝ E ℝ)
  let c : ℝ := φ (0, 1)
  have hφ_decomp : ∀ (u : E) (r : ℝ), φ (u, r) = φ₁ u + c * r := fun u r ↦ by
    have hp : (u, r) = (u, 0) + r • ((0 : E), (1 : ℝ)) := by ext <;> simp
    rw [hp, map_add, map_smul, smul_eq_mul, mul_comm]
    rfl
  have hc_pos : 0 < c := by
    have hlt := hφ (wHat, h wHat - 1) (show h wHat - 1 < h wHat by linarith)
    rw [hφ_decomp, hφ_decomp] at hlt
    linarith
  let M : E →L[ℝ] ℝ := -(c⁻¹) • φ₁
  have h_env_bound : ∀ u : E, h u - h wHat ≤ M (u - wHat) := fun u ↦ by
    have hle : φ₁ u + c * h u ≤ φ₁ wHat + c * h wHat :=
      le_of_forall_pos_le_add fun ε hε ↦ by
        have hlt := hφ (u, h u - ε / c)
          (show h u - ε / c < h u by have : 0 < ε / c := div_pos hε hc_pos; linarith)
        rw [hφ_decomp, hφ_decomp] at hlt
        have hmul : c * (h u - ε / c) = c * h u - ε := by field_simp [hc_pos.ne']
        linarith
    have h1 : c * (h u - h wHat) ≤ -φ₁ (u - wHat) := by rw [map_sub]; linarith
    have h2 : h u - h wHat ≤ -(c⁻¹ * φ₁ (u - wHat)) := by
      calc h u - h wHat = c⁻¹ * (c * (h u - h wHat)) := by field_simp [hc_pos.ne']
        _ ≤ c⁻¹ * (-φ₁ (u - wHat)) := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hc_pos.le)
        _ = -(c⁻¹ * φ₁ (u - wHat)) := by ring
    simpa [M, smul_eq_mul] using h2
  -- Step 3: directional differentiation of `f (·, vHat)` at `wHat` forces `M = L`.
  have hM_ge_L : ∀ d : E, L d ≤ M d := fun d ↦ by
    have hline : HasDerivAt (fun t : ℝ ↦ wHat + t • d) d 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const d).const_add wHat
    have hf0 : HasFDerivAt (fun u ↦ f u vHat) L (wHat + (0 : ℝ) • d) := by simpa using h_fderiv
    have hcomp : HasDerivAt (fun t : ℝ ↦ f (wHat + t • d) vHat) (L d) 0 := by
      exact HasFDerivAt.comp_hasDerivAt 0 hf0 hline
    refine le_of_tendsto hcomp.tendsto_slope_zero_right
      (eventually_nhdsWithin_of_forall fun t (ht : t ∈ Ioi (0 : ℝ)) ↦ ?_)
    have ht_pos : 0 < t := ht
    have hbound := h_env_bound (wHat + t • d)
    rw [add_sub_cancel_left, map_smul, smul_eq_mul] at hbound
    have hstep : f (wHat + t • d) vHat - f wHat vHat ≤ t * M d := by
      linarith [hf_le_h (wHat + t • d) vHat, h_att]
    simp only [zero_add, zero_smul, add_zero, smul_eq_mul]
    calc t⁻¹ * (f (wHat + t • d) vHat - f wHat vHat)
        ≤ t⁻¹ * (t * M d) := mul_le_mul_of_nonneg_left hstep (inv_nonneg.mpr ht_pos.le)
      _ = M d := by field_simp [ht_pos.ne']
  have hM_eq_L : M = L := by
    ext d
    have h1 := hM_ge_L d
    have h2 := hM_ge_L (-d)
    rw [map_neg, map_neg] at h2
    linarith
  calc f w v - f wHat vHat ≤ h w - h wHat := by linarith [hf_le_h w v, h_att]
    _ ≤ M (w - wHat) := h_env_bound w
    _ = L (w - wHat) := by rw [hM_eq_L]

end EnvelopeSupergradient

end ProbabilityTheory
