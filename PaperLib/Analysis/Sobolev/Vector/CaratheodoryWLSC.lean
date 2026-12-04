/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.LocallyConvex.WeakSpace
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import PaperLib.Analysis.DoublePhase.MusielakSobolev
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.Analysis.LocallyConvex.Mazur
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Weak Sequential Lower Semicontinuity and Strict Convexity for Carathéodory Functionals

This module develops superposition measurability, finite Jensen convexity, the Tonelli--Mazur
strong and weak sequential lower semicontinuity theorems in $L^p(\mu; F)$ ($1 \le p \le \infty$),
and strict convexity uniqueness of minimizers for convex Carathéodory integral functionals
valued in a finite-dimensional real normed space $F$, all proved under standard Lean axioms.

## Main definitions

* `PaperLib.caratheodoryLIntegral`: extended-nonnegative-real Carathéodory integral functional
  $I_f(\mu; g) = \int_X (f(x, g(x)))_+\,d\mu(x)$ in `ℝ≥0∞`, together with its definitional
  expansion (`PaperLib.caratheodoryLIntegral_def`) and zero/a.e.-congruence identities.

## Main results

* `PaperLib.aestronglyMeasurable_caratheodory_convex`: superposition measurability for convex
  Carathéodory integrands via interior continuity in finite dimensions.
* `PaperLib.caratheodoryLIntegral_sum_smul_le`: finite Jensen convexity inequality for
  `PaperLib.caratheodoryLIntegral`.
* `PaperLib.caratheodoryLIntegral_le_liminf_of_tendsto_Lp`: strong $L^p$ lower semicontinuity.
* `PaperLib.caratheodoryLIntegral_le_liminf_of_tendsto_toWeakSpace`: weak sequential lower
  semicontinuity on $L^p(\mu; F)$.
* `PaperLib.integral_caratheodory_le_liminf_of_tendsto_toWeakSpace`,
  `PaperLib.integral_caratheodory_le_of_tendsto_toWeakSpace`: real-valued Bochner WLSC corollaries
  for nonnegative integrands.
* `PaperLib.caratheodoryLIntegral_midpoint_lt_of_strictConvexOn`,
  `PaperLib.integral_caratheodory_midpoint_lt_of_strictConvexOn`,
  `PaperLib.eq_of_isMinOn_integral_caratheodory_of_strictConvexOn`: strict midpoint convexity and
  uniqueness of minimizers in $L^p(\mu; F)$.

## References

* L. Tonelli, *Fondamenti di Calcolo delle Variazioni*, Zanichelli, 1921.
* C. B. Morrey, *Multiple Integrals in the Calculus of Variations*, Springer, 1966, Ch. 1 and 4
  (DOI: `10.1007/978-3-540-69952-1`).
* B. Dacorogna, *Weak Continuity and Weak Lower Semicontinuity of Non-Linear Functionals*,
  Lecture Notes in Math., Vol. 922, Springer, 1982 (DOI: `10.1007/bfb0096144`).
* B. Dacorogna, *Direct Methods in the Calculus of Variations*, 2nd ed., Springer, 2008, Ch. 3
  (DOI: `10.1007/978-0-387-55249-1`).
* H. Brezis, *Functional Analysis, Sobolev Spaces and Partial Differential Equations*, Springer,
  2010, Ch. 3 (DOI: `10.1007/978-0-387-70914-7`).
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal InnerProductSpace

namespace PaperLib

open TauCeti

/-! ### Carathéodory measurability and extended-real integral functional -/

section Basic

private lemma ae_continuous_of_convexOn_univ
    {X F : Type*} [MeasurableSpace X] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] {μ : Measure X} {f : X → F → ℝ}
    (hf_conv : ∀ᵐ x ∂μ, ConvexOn ℝ univ (f x)) :
    ∀ᵐ x ∂μ, Continuous (f x) :=
  hf_conv.mono fun _ hx ↦
    continuousOn_univ.mp (by simpa only [interior_univ] using hx.continuousOn_interior)

/-- **Carathéodory measurability for convex integrands**: if $x \mapsto f(x, z)$ is a.e. strongly
measurable for every $z \in F$ and $z \mapsto f(x, z)$ is convex on $F$ for $\mu$-a.e. $x$ (with
$F$ finite-dimensional), then $x \mapsto f(x, g(x))$ is a.e. strongly measurable whenever $g$ is. -/
theorem aestronglyMeasurable_caratheodory_convex
    {X F : Type*} [MeasurableSpace X] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] {μ : Measure X} {f : X → F → ℝ}
    (hf_meas : ∀ z, AEStronglyMeasurable (fun x ↦ f x z) μ)
    (hf_conv : ∀ᵐ x ∂μ, ConvexOn ℝ univ (f x))
    {g : X → F} (hg : AEStronglyMeasurable g μ) :
    AEStronglyMeasurable (fun x ↦ f x (g x)) μ :=
  DoublePhase.aestronglyMeasurable_caratheodory (Y := Unit) (Z := F) (E := ℝ)
    (G := fun x _ z ↦ f x z) (u := fun _ ↦ ()) (fun _ z ↦ hf_meas z)
    ((ae_continuous_of_convexOn_univ hf_conv).mono fun _ hcont ↦ hcont.comp continuous_snd)
    (aestronglyMeasurable_const : AEStronglyMeasurable (fun _ : X ↦ ()) μ) hg

/-- The extended-real Carathéodory integral functional
$I_f(g) = \int_X \mathrm{ofReal}(f(x, g(x)))\,d\mu$. -/
def caratheodoryLIntegral {X F : Type*} [MeasurableSpace X]
    (f : X → F → ℝ) (μ : Measure X) (g : X → F) : ℝ≥0∞ :=
  ∫⁻ x, ENNReal.ofReal (f x (g x)) ∂μ

/-- Definitional expansion of `caratheodoryLIntegral`. -/
theorem caratheodoryLIntegral_def {X F : Type*} [MeasurableSpace X]
    (f : X → F → ℝ) (μ : Measure X) (g : X → F) :
    caratheodoryLIntegral f μ g = ∫⁻ x, ENNReal.ofReal (f x (g x)) ∂μ := by rfl

@[simp, grind =]
theorem caratheodoryLIntegral_zero_measure {X F : Type*} [MeasurableSpace X]
    (f : X → F → ℝ) (g : X → F) :
    caratheodoryLIntegral f (0 : Measure X) g = 0 := by
  simp [caratheodoryLIntegral_def]

@[simp, grind =]
theorem caratheodoryLIntegral_const_zero {X F : Type*} [MeasurableSpace X]
    (μ : Measure X) (g : X → F) :
    caratheodoryLIntegral (fun _ _ ↦ (0 : ℝ)) μ g = 0 := by
  simp [caratheodoryLIntegral_def]

/-- Congruence of `caratheodoryLIntegral` under $\mu$-a.e. equality of the vector fields. -/
theorem caratheodoryLIntegral_congr_ae {X F : Type*} [MeasurableSpace X]
    {f : X → F → ℝ} {μ : Measure X} {g₁ g₂ : X → F} (h : g₁ =ᵐ[μ] g₂) :
    caratheodoryLIntegral f μ g₁ = caratheodoryLIntegral f μ g₂ :=
  lintegral_congr_ae (h.mono fun _ hx ↦ by dsimp only; rw [hx])

private lemma ofReal_max_zero (r : ℝ) : ENNReal.ofReal (max r 0) = ENNReal.ofReal r := by
  rcases le_total r 0 with hr | hr <;> simp [hr]

/-- **Convexity of `caratheodoryLIntegral`**: for any finite convex combination of a.e. strongly
measurable maps, the extended-real Carathéodory integral obeys Jensen's finite sum bound. -/
theorem caratheodoryLIntegral_sum_smul_le
    {X F ι : Type*} [MeasurableSpace X] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] {μ : Measure X} {f : X → F → ℝ}
    (hf_meas : ∀ z, AEStronglyMeasurable (fun x ↦ f x z) μ)
    (hf_conv : ∀ᵐ x ∂μ, ConvexOn ℝ univ (f x))
    {s : Finset ι} {w : ι → ℝ} (hw : ∀ i ∈ s, 0 ≤ w i) (hw_sum : ∑ i ∈ s, w i = 1)
    {g : ι → X → F} (hg : ∀ i ∈ s, AEStronglyMeasurable (g i) μ) :
    caratheodoryLIntegral f μ (fun x ↦ ∑ i ∈ s, w i • g i x) ≤
      ∑ i ∈ s, ENNReal.ofReal (w i) * caratheodoryLIntegral f μ (g i) := by
  have hpt : (fun x ↦ ENNReal.ofReal (f x (∑ i ∈ s, w i • g i x))) ≤ᵐ[μ]
      fun x ↦ ∑ i ∈ s, ENNReal.ofReal (w i) * ENNReal.ofReal (f x (g i x)) := by
    filter_upwards [hf_conv] with x hconv
    have h1 : f x (∑ i ∈ s, w i • g i x) ≤ ∑ i ∈ s, w i * max (f x (g i x)) 0 :=
      (hconv.map_sum_le hw hw_sum fun _ _ ↦ mem_univ _).trans
        (Finset.sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_left (le_max_left _ _) (hw i hi))
    refine (ENNReal.ofReal_le_ofReal h1).trans_eq ?_
    rw [ENNReal.ofReal_sum_of_nonneg fun i hi ↦ mul_nonneg (hw i hi) (le_max_right _ _)]
    exact Finset.sum_congr rfl fun i hi ↦ by rw [ENNReal.ofReal_mul (hw i hi), ofReal_max_zero]
  calc
    caratheodoryLIntegral f μ (fun x ↦ ∑ i ∈ s, w i • g i x)
        ≤ ∫⁻ x, ∑ i ∈ s, ENNReal.ofReal (w i) * ENNReal.ofReal (f x (g i x)) ∂μ :=
      lintegral_mono_ae hpt
    _ = ∑ i ∈ s, ∫⁻ x, ENNReal.ofReal (w i) * ENNReal.ofReal (f x (g i x)) ∂μ :=
      lintegral_finsetSum' s fun i hi ↦ (ENNReal.measurable_ofReal.comp_aemeasurable
        (aestronglyMeasurable_caratheodory_convex hf_meas hf_conv
          (hg i hi)).aemeasurable).const_mul _
    _ = ∑ i ∈ s, ENNReal.ofReal (w i) * caratheodoryLIntegral f μ (g i) :=
      Finset.sum_congr rfl fun i _ ↦ by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, caratheodoryLIntegral_def]

end Basic

/-! ### Strong and weak sequential lower semicontinuity in `Lᵖ(μ; F)` -/

section WLSC

/-- **Strong $L^p$ lower semicontinuity**: if $g_k \to g$ strongly in $L^p(\mu; F)$
($1 \le p \le \infty$) and $f(x, \cdot)$ is convex for $\mu$-a.e. $x$ with $f(\cdot, z)$ a.e.
strongly measurable, then $I_f(g) \le \liminf_{k \to \infty} I_f(g_k)$. -/
theorem caratheodoryLIntegral_le_liminf_of_tendsto_Lp
    {X F : Type*} [MeasurableSpace X] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] {μ : Measure X} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {f : X → F → ℝ}
    (hf_meas : ∀ z, AEStronglyMeasurable (fun x ↦ f x z) μ)
    (hf_conv : ∀ᵐ x ∂μ, ConvexOn ℝ univ (f x))
    {gSeq : ℕ → Lp F p μ} {g : Lp F p μ}
    (hg : Tendsto gSeq atTop (𝓝 g)) :
    caratheodoryLIntegral f μ g ≤
      liminf (fun k ↦ caratheodoryLIntegral f μ (gSeq k)) atTop := by
  obtain ⟨φ, hφ_lim, hφ_top⟩ := exists_seq_tendsto_liminf
    (u := fun k ↦ caratheodoryLIntegral f μ (gSeq k)) (f := atTop)
  obtain ⟨ψ, hψ_mono, hψ_ae⟩ :=
    (tendstoInMeasure_of_tendsto_Lp (hg.comp hφ_top)).exists_seq_tendsto_ae
  have hlim_ae : ∀ᵐ x ∂μ, ENNReal.ofReal (f x (g x)) =
      liminf (fun j ↦ ENNReal.ofReal (f x (gSeq (φ (ψ j)) x))) atTop := by
    filter_upwards [ae_continuous_of_convexOn_univ hf_conv, hψ_ae] with x hcont hxg
    exact ((ENNReal.continuous_ofReal.continuousAt.comp hcont.continuousAt).tendsto.comp
      hxg).liminf_eq.symm
  calc
    caratheodoryLIntegral f μ g
        = ∫⁻ x, liminf (fun j ↦ ENNReal.ofReal (f x (gSeq (φ (ψ j)) x))) atTop ∂μ :=
      lintegral_congr_ae hlim_ae
    _ ≤ liminf (fun j ↦ caratheodoryLIntegral f μ (gSeq (φ (ψ j)))) atTop :=
      lintegral_liminf_le' fun j ↦ ENNReal.measurable_ofReal.comp_aemeasurable
        (aestronglyMeasurable_caratheodory_convex hf_meas hf_conv
          (Lp.aestronglyMeasurable _)).aemeasurable
    _ = liminf (fun k ↦ caratheodoryLIntegral f μ (gSeq k)) atTop :=
      (hφ_lim.comp hψ_mono.tendsto_atTop).liminf_eq

/-- **Weak sequential lower semicontinuity on $L^p(\mu; F)$**: if $g_k \rightharpoonup g$ weakly
in $L^p(\mu; F)$ ($1 \le p \le \infty$) and $f(x, \cdot)$ is convex for $\mu$-a.e. $x$ with
$f(\cdot, z)$ a.e. strongly measurable, then $I_f(g) \le \liminf_{k \to \infty} I_f(g_k)$. -/
theorem caratheodoryLIntegral_le_liminf_of_tendsto_toWeakSpace
    {X F : Type*} [MeasurableSpace X] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] {μ : Measure X} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {f : X → F → ℝ}
    (hf_meas : ∀ z, AEStronglyMeasurable (fun x ↦ f x z) μ)
    (hf_conv : ∀ᵐ x ∂μ, ConvexOn ℝ univ (f x))
    {gSeq : ℕ → Lp F p μ} {g : Lp F p μ}
    (hg : Tendsto (fun k ↦ toWeakSpace ℝ (Lp F p μ) (gSeq k)) atTop
      (𝓝 (toWeakSpace ℝ (Lp F p μ) g))) :
    caratheodoryLIntegral f μ g ≤
      liminf (fun k ↦ caratheodoryLIntegral f μ (gSeq k)) atTop := by
  let I : Lp F p μ → ℝ≥0∞ := fun u ↦ caratheodoryLIntegral f μ u
  obtain ⟨φ, hφ_lim, hφ_top⟩ := exists_seq_tendsto_liminf (u := fun k ↦ I (gSeq k)) (f := atTop)
  have hgφ : Tendsto (fun m ↦ toWeakSpace ℝ (Lp F p μ) (gSeq (φ m))) atTop
      (𝓝 (toWeakSpace ℝ (Lp F p μ) g)) := hg.comp hφ_top
  obtain ⟨s, w, hw_nn, hw_sum, hh_tend⟩ := exists_tendsto_sum_smul_of_tendsto_weak hgφ
  let h : ℕ → Lp F p μ := fun m ↦ ∑ i ∈ s m, w m i • gSeq (φ (m + i))
  have hstrong : I g ≤ liminf (fun m ↦ I (h m)) atTop :=
    caratheodoryLIntegral_le_liminf_of_tendsto_Lp hf_meas hf_conv hh_tend
  have hbound (m : ℕ) : I (h m) ≤ ⨆ j ≥ m, I (gSeq (φ j)) := by
    have hae : (h m : X → F) =ᵐ[μ] fun x ↦ ∑ i ∈ s m, w m i • gSeq (φ (m + i)) x := by
      refine (Lp.coeFn_fun_finsetSum (s m) _).trans ?_
      filter_upwards [(ae_ball_iff (s m).countable_toSet).mpr
        fun i _ ↦ Lp.coeFn_smul (w m i) (gSeq (φ (m + i)))] with x hx
      exact Finset.sum_congr rfl fun i hi ↦ hx i hi
    calc
      I (h m) = caratheodoryLIntegral f μ (fun x ↦ ∑ i ∈ s m, w m i • gSeq (φ (m + i)) x) :=
        caratheodoryLIntegral_congr_ae hae
      _ ≤ ∑ i ∈ s m, ENNReal.ofReal (w m i) * I (gSeq (φ (m + i))) :=
        caratheodoryLIntegral_sum_smul_le hf_meas hf_conv (hw_nn m) (hw_sum m)
          (fun i _ ↦ Lp.aestronglyMeasurable (gSeq (φ (m + i))))
      _ ≤ ∑ i ∈ s m, ENNReal.ofReal (w m i) * ⨆ j ≥ m, I (gSeq (φ j)) :=
        Finset.sum_le_sum fun i _ ↦ by
          gcongr; exact le_iSup₂ (f := fun j _ ↦ I (gSeq (φ j))) (m + i) (Nat.le_add_right m i)
      _ = (∑ i ∈ s m, ENNReal.ofReal (w m i)) * ⨆ j ≥ m, I (gSeq (φ j)) :=
        (Finset.sum_mul _ _ _).symm
      _ = ⨆ j ≥ m, I (gSeq (φ j)) := by
        rw [← ENNReal.ofReal_sum_of_nonneg (hw_nn m), hw_sum m, ENNReal.ofReal_one, one_mul]
  refine le_of_forall_gt_imp_ge_of_dense fun b hb ↦ ?_
  obtain ⟨M, hM⟩ := eventually_atTop.mp (hφ_lim (Iio_mem_nhds hb))
  have hev : ∀ᶠ m in atTop, I (h m) ≤ b :=
    eventually_atTop.mpr ⟨M, fun m hm ↦
      (hbound m).trans (iSup₂_le fun j hj ↦ (hM j (hm.trans hj)).le)⟩
  exact hstrong.trans (liminf_le_of_frequently_le hev.frequently)

/-- **Real-valued weak sequential lower semicontinuity (`liminf` form)**: if $g_k \rightharpoonup g$
weakly in $L^p(\mu; F)$, each $f(\cdot, g_k)$ is integrable, and $\int f(x, g_k)\,d\mu$ is
cobounded below (frequently bounded above), then $f(\cdot, g)$ is integrable and
$\int f(x, g)\,d\mu \le \liminf_{k \to \infty} \int f(x, g_k)\,d\mu$. -/
theorem integral_caratheodory_le_liminf_of_tendsto_toWeakSpace
    {X F : Type*} [MeasurableSpace X] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] {μ : Measure X} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {f : X → F → ℝ}
    (hf_meas : ∀ z, AEStronglyMeasurable (fun x ↦ f x z) μ)
    (hf_conv : ∀ᵐ x ∂μ, ConvexOn ℝ univ (f x))
    (hf_nonneg : ∀ᵐ x ∂μ, ∀ z, 0 ≤ f x z)
    {gSeq : ℕ → Lp F p μ} {g : Lp F p μ}
    (hg : Tendsto (fun k ↦ toWeakSpace ℝ (Lp F p μ) (gSeq k)) atTop
      (𝓝 (toWeakSpace ℝ (Lp F p μ) g)))
    (hgSeq_int : ∀ k, Integrable (fun x ↦ f x (gSeq k x)) μ)
    (hcobdd : IsCoboundedUnder (· ≥ ·) atTop (fun k ↦ ∫ x, f x (gSeq k x) ∂μ)) :
    Integrable (fun x ↦ f x (g x)) μ ∧
      ∫ x, f x (g x) ∂μ ≤ liminf (fun k ↦ ∫ x, f x (gSeq k x) ∂μ) atTop := by
  let u : ℕ → ℝ := fun k ↦ ∫ x, f x (gSeq k x) ∂μ
  have hu_nn (k : ℕ) : 0 ≤ u k := integral_nonneg_of_ae (hf_nonneg.mono fun _ hx ↦ hx _)
  have hL_nn : 0 ≤ liminf u atTop := le_liminf_of_le hcobdd (Eventually.of_forall hu_nn)
  obtain ⟨φ, hφ_lim, hφ_top⟩ :=
    exists_seq_tendsto_liminf (u := u) (f := atTop) hcobdd (isBoundedUnder_of ⟨0, hu_nn⟩)
  have hwlsc := caratheodoryLIntegral_le_liminf_of_tendsto_toWeakSpace hf_meas hf_conv
    (hg.comp hφ_top)
  have hlim_ofReal : Tendsto (fun m ↦ caratheodoryLIntegral f μ (gSeq (φ m))) atTop
      (𝓝 (ENNReal.ofReal (liminf u atTop))) :=
    (ENNReal.continuous_ofReal.continuousAt.tendsto.comp hφ_lim).congr fun m ↦
      ofReal_integral_eq_lintegral_ofReal (hgSeq_int (φ m)) (hf_nonneg.mono fun _ hx ↦ hx _)
  have hg_nn : 0 ≤ᵐ[μ] fun x ↦ f x (g x) := hf_nonneg.mono fun _ hx ↦ hx _
  have hg_int : Integrable (fun x ↦ f x (g x)) μ :=
    ⟨aestronglyMeasurable_caratheodory_convex hf_meas hf_conv (Lp.aestronglyMeasurable g),
      (hasFiniteIntegral_iff_ofReal hg_nn).mpr
        ((hwlsc.trans_eq hlim_ofReal.liminf_eq).trans_lt ENNReal.ofReal_lt_top)⟩
  refine ⟨hg_int, (ENNReal.ofReal_le_ofReal_iff hL_nn).mp ?_⟩
  exact (ofReal_integral_eq_lintegral_ofReal hg_int hg_nn).symm ▸
    (hwlsc.trans_eq hlim_ofReal.liminf_eq)

/-- **Real-valued weak sequential lower semicontinuity (convergent integral form)**: if
$g_k \rightharpoonup g$ weakly in $L^p(\mu; F)$, each $f(\cdot, g_k)$ is integrable, and
$\int f(x, g_k)\,d\mu \to L$, then $f(\cdot, g)$ is integrable and $\int f(x, g)\,d\mu \le L$. -/
theorem integral_caratheodory_le_of_tendsto_toWeakSpace
    {X F : Type*} [MeasurableSpace X] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] {μ : Measure X} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {f : X → F → ℝ}
    (hf_meas : ∀ z, AEStronglyMeasurable (fun x ↦ f x z) μ)
    (hf_conv : ∀ᵐ x ∂μ, ConvexOn ℝ univ (f x))
    (hf_nonneg : ∀ᵐ x ∂μ, ∀ z, 0 ≤ f x z)
    {gSeq : ℕ → Lp F p μ} {g : Lp F p μ}
    (hg : Tendsto (fun k ↦ toWeakSpace ℝ (Lp F p μ) (gSeq k)) atTop
      (𝓝 (toWeakSpace ℝ (Lp F p μ) g)))
    (hgSeq_int : ∀ k, Integrable (fun x ↦ f x (gSeq k x)) μ)
    {L : ℝ} (hL : Tendsto (fun k ↦ ∫ x, f x (gSeq k x) ∂μ) atTop (𝓝 L)) :
    Integrable (fun x ↦ f x (g x)) μ ∧ ∫ x, f x (g x) ∂μ ≤ L :=
  have res := integral_caratheodory_le_liminf_of_tendsto_toWeakSpace hf_meas hf_conv hf_nonneg hg
    hgSeq_int hL.isBoundedUnder_le.isCoboundedUnder_ge
  ⟨res.1, res.2.trans_eq hL.liminf_eq⟩

end WLSC

/-! ### Strict convexity and uniqueness of minimizers -/

section StrictConvexity

/-- **Strict convexity of the extended-real Carathéodory integral functional**: if $f(x, \cdot)$
is nonnegative and strictly convex on $F$ for $\mu$-a.e. $x$, and $g_1, g_2 : X \to F$ are a.e.
strongly measurable with finite integral and $\neg(g_1 =_\mu g_2)$, then the midpoint integral is
strictly below the average. -/
theorem caratheodoryLIntegral_midpoint_lt_of_strictConvexOn
    {X F : Type*} [MeasurableSpace X] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] {μ : Measure X} {f : X → F → ℝ}
    (hf_meas : ∀ z, AEStronglyMeasurable (fun x ↦ f x z) μ)
    (hf_strict : ∀ᵐ x ∂μ, StrictConvexOn ℝ univ (f x))
    (hf_nonneg : ∀ᵐ x ∂μ, ∀ z, 0 ≤ f x z)
    {g₁ g₂ : X → F} (hg₁ : AEStronglyMeasurable g₁ μ) (hg₂ : AEStronglyMeasurable g₂ μ)
    (hne : ¬ (g₁ =ᵐ[μ] g₂))
    (hfin₁ : caratheodoryLIntegral f μ g₁ < ⊤)
    (hfin₂ : caratheodoryLIntegral f μ g₂ < ⊤) :
    caratheodoryLIntegral f μ (fun x ↦ (1 / 2 : ℝ) • (g₁ x + g₂ x)) <
      (1 / 2 : ℝ≥0∞) * caratheodoryLIntegral f μ g₁ +
        (1 / 2 : ℝ≥0∞) * caratheodoryLIntegral f μ g₂ := by
  have hf_conv : ∀ᵐ x ∂μ, ConvexOn ℝ univ (f x) := hf_strict.mono fun _ hx ↦ hx.convexOn
  let mid : X → F := fun x ↦ (1 / 2 : ℝ) • (g₁ x + g₂ x)
  let Φ₁ : X → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (f x (g₁ x))
  let Φ₂ : X → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (f x (g₂ x))
  let Φm : X → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (f x (mid x))
  let Ψ : X → ℝ≥0∞ := fun x ↦ (1 / 2 : ℝ≥0∞) * Φ₁ x + (1 / 2 : ℝ≥0∞) * Φ₂ x
  have hae_m : ∀ {h : X → F}, AEStronglyMeasurable h μ →
      AEMeasurable (fun x ↦ ENNReal.ofReal (f x (h x))) μ := fun hg ↦
    ENNReal.measurable_ofReal.comp_aemeasurable
      (aestronglyMeasurable_caratheodory_convex hf_meas hf_conv hg).aemeasurable
  have hm₁ : AEMeasurable Φ₁ μ := hae_m hg₁
  have hm₂ : AEMeasurable Φ₂ μ := hae_m hg₂
  have hmm : AEMeasurable Φm μ := hae_m ((hg₁.add hg₂).const_smul (1 / 2 : ℝ))
  have hhalf : ENNReal.ofReal (1 / 2 : ℝ) = (1 / 2 : ℝ≥0∞) := by simp [one_div]
  have hΨ_eq : ∫⁻ x, Ψ x ∂μ = (1 / 2 : ℝ≥0∞) * caratheodoryLIntegral f μ g₁ +
      (1 / 2 : ℝ≥0∞) * caratheodoryLIntegral f μ g₂ := by
    simp only [Ψ, caratheodoryLIntegral_def]
    rw [lintegral_add_left' (hm₁.const_mul _), lintegral_const_mul' _ _ (by norm_num),
      lintegral_const_mul' _ _ (by norm_num)]
  have hΨ_lt_top : ∫⁻ x, Ψ x ∂μ < ⊤ := hΨ_eq ▸ ENNReal.add_lt_top.mpr
    ⟨ENNReal.mul_lt_top (by norm_num) hfin₁, ENNReal.mul_lt_top (by norm_num) hfin₂⟩
  have hPsi_ofReal (x : X) (hnn : ∀ z, 0 ≤ f x z) :
      ENNReal.ofReal ((1 / 2 : ℝ) * f x (g₁ x) + (1 / 2 : ℝ) * f x (g₂ x)) = Ψ x := by
    rw [ENNReal.ofReal_add (mul_nonneg (by norm_num) (hnn _)) (mul_nonneg (by norm_num) (hnn _)),
      ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_mul (by norm_num), hhalf]
  have hle_ae : Φm ≤ᵐ[μ] Ψ := by
    filter_upwards [hf_conv, hf_nonneg] with x hconv hnn
    have hpt : f x (mid x) ≤ (1 / 2 : ℝ) * f x (g₁ x) + (1 / 2 : ℝ) * f x (g₂ x) := by
      simpa only [mid, smul_add, smul_eq_mul] using
        hconv.2 (mem_univ (g₁ x)) (mem_univ (g₂ x)) (by norm_num) (by norm_num) (by norm_num)
    exact (ENNReal.ofReal_le_ofReal hpt).trans_eq (hPsi_ofReal x hnn)
  have hlt_ae : ∀ᵐ x ∂μ, g₁ x ≠ g₂ x → Φm x < Ψ x := by
    filter_upwards [hf_strict, hf_nonneg] with x hstrict hnn hne_x
    have hpt : f x (mid x) < (1 / 2 : ℝ) * f x (g₁ x) + (1 / 2 : ℝ) * f x (g₂ x) := by
      simpa only [mid, smul_add, smul_eq_mul] using
        hstrict.2 (mem_univ (g₁ x)) (mem_univ (g₂ x)) hne_x
          (by norm_num) (by norm_num) (by norm_num)
    exact ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg (hnn _)).mpr hpt).trans_eq (hPsi_ofReal x hnn)
  have hle_int : ∫⁻ x, Φm x ∂μ ≤ ∫⁻ x, Ψ x ∂μ := lintegral_mono_ae hle_ae
  refine lt_of_le_of_ne (hle_int.trans_eq hΨ_eq) fun heq ↦ hne ?_
  have hsub_zero : ∫⁻ x, (Ψ x - Φm x) ∂μ = 0 := by
    rw [lintegral_sub' hmm (ne_top_of_le_ne_top hΨ_lt_top.ne hle_int) hle_ae,
      hΨ_eq, ← heq, caratheodoryLIntegral_def, tsub_self]
  have hdiff_ae : (fun x ↦ Ψ x - Φm x) =ᵐ[μ] 0 :=
    (lintegral_eq_zero_iff' ((hm₁.const_mul _ |>.add (hm₂.const_mul _)).sub hmm)).mp hsub_zero
  filter_upwards [hdiff_ae, hlt_ae] with x hx_zero hx_lt
  exact not_not.mp fun hne_x ↦ (hx_lt hne_x).not_ge (tsub_eq_zero_iff_le.mp hx_zero)

/-- **Strict convexity of the Bochner Carathéodory integral functional**: if $f(x, \cdot)$ is
nonnegative and strictly convex on $F$ for $\mu$-a.e. $x$, $g_1, g_2 : X \to F$ are a.e. strongly
measurable with $\neg(g_1 =_\mu g_2)$, and $f(\cdot, g_1), f(\cdot, g_2)$ are integrable, then
$f(\cdot, \tfrac{1}{2}(g_1 + g_2))$ is integrable and satisfies the strict midpoint inequality. -/
theorem integral_caratheodory_midpoint_lt_of_strictConvexOn
    {X F : Type*} [MeasurableSpace X] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] {μ : Measure X} {f : X → F → ℝ}
    (hf_meas : ∀ z, AEStronglyMeasurable (fun x ↦ f x z) μ)
    (hf_strict : ∀ᵐ x ∂μ, StrictConvexOn ℝ univ (f x))
    (hf_nonneg : ∀ᵐ x ∂μ, ∀ z, 0 ≤ f x z)
    {g₁ g₂ : X → F} (hg₁ : AEStronglyMeasurable g₁ μ) (hg₂ : AEStronglyMeasurable g₂ μ)
    (hne : ¬ (g₁ =ᵐ[μ] g₂))
    (hint₁ : Integrable (fun x ↦ f x (g₁ x)) μ)
    (hint₂ : Integrable (fun x ↦ f x (g₂ x)) μ) :
    Integrable (fun x ↦ f x ((1 / 2 : ℝ) • (g₁ x + g₂ x))) μ ∧
      ∫ x, f x ((1 / 2 : ℝ) • (g₁ x + g₂ x)) ∂μ <
        (1 / 2 : ℝ) * (∫ x, f x (g₁ x) ∂μ) + (1 / 2 : ℝ) * (∫ x, f x (g₂ x) ∂μ) := by
  have hf_conv : ∀ᵐ x ∂μ, ConvexOn ℝ univ (f x) := hf_strict.mono fun _ hx ↦ hx.convexOn
  let mid : X → F := fun x ↦ (1 / 2 : ℝ) • (g₁ x + g₂ x)
  have hmid_meas : AEStronglyMeasurable (fun x ↦ f x (mid x)) μ :=
    aestronglyMeasurable_caratheodory_convex hf_meas hf_conv ((hg₁.add hg₂).const_smul (1 / 2 : ℝ))
  let rhs : X → ℝ := fun x ↦ (1 / 2 : ℝ) * f x (g₁ x) + (1 / 2 : ℝ) * f x (g₂ x)
  have hrhs_int : Integrable rhs μ :=
    (hint₁.const_mul (1 / 2 : ℝ)).add (hint₂.const_mul (1 / 2 : ℝ))
  have hle_ae : (fun x ↦ f x (mid x)) ≤ᵐ[μ] rhs := by
    filter_upwards [hf_conv] with x hconv
    simpa only [mid, rhs, smul_add, smul_eq_mul] using
      hconv.2 (mem_univ (g₁ x)) (mem_univ (g₂ x)) (by norm_num) (by norm_num) (by norm_num)
  have hmid_int : Integrable (fun x ↦ f x (mid x)) μ :=
    hrhs_int.mono' hmid_meas (by
      filter_upwards [hf_nonneg, hle_ae] with x hnn hle
      rwa [Real.norm_of_nonneg (hnn _)])
  have hrhs_eq : ∫ x, rhs x ∂μ =
      (1 / 2 : ℝ) * (∫ x, f x (g₁ x) ∂μ) + (1 / 2 : ℝ) * (∫ x, f x (g₂ x) ∂μ) := by
    simp only [rhs]
    rw [integral_add (hint₁.const_mul (1 / 2 : ℝ)) (hint₂.const_mul (1 / 2 : ℝ)),
      integral_const_mul, integral_const_mul]
  have hle_int : ∫ x, f x (mid x) ∂μ ≤ ∫ x, rhs x ∂μ := integral_mono_ae hmid_int hrhs_int hle_ae
  refine ⟨hmid_int, ?_⟩
  rw [← hrhs_eq]
  refine lt_of_le_of_ne hle_int fun heq ↦ hne ?_
  have heq_ae : (fun x ↦ f x (mid x)) =ᵐ[μ] rhs :=
    (integral_eq_iff_of_ae_le hmid_int hrhs_int hle_ae).mp heq
  filter_upwards [heq_ae, hf_strict] with x hx_eq hstrict
  by_contra hne_x
  have hlt : f x (mid x) < rhs x := by
    simpa only [mid, rhs, smul_add, smul_eq_mul] using
      hstrict.2 (mem_univ (g₁ x)) (mem_univ (g₂ x)) hne_x (by norm_num) (by norm_num) (by norm_num)
  exact hlt.ne hx_eq

/-- **Strict convexity uniqueness of minimizers in $L^p(\mu; F)$**: on any convex subset
$S \subseteq L^p(\mu; F)$, a strictly convex nonnegative Carathéodory integral functional admits at
most one minimizer among elements with integrable integrand. -/
theorem eq_of_isMinOn_integral_caratheodory_of_strictConvexOn
    {X F : Type*} [MeasurableSpace X] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] {μ : Measure X} {p : ℝ≥0∞}
    {f : X → F → ℝ}
    (hf_meas : ∀ z, AEStronglyMeasurable (fun x ↦ f x z) μ)
    (hf_strict : ∀ᵐ x ∂μ, StrictConvexOn ℝ univ (f x))
    (hf_nonneg : ∀ᵐ x ∂μ, ∀ z, 0 ≤ f x z)
    {S : Set (Lp F p μ)} (hS : Convex ℝ S)
    {g₁ g₂ : Lp F p μ} (hg₁S : g₁ ∈ S) (hg₂S : g₂ ∈ S)
    (hint₁ : Integrable (fun x ↦ f x (g₁ x)) μ)
    (hint₂ : Integrable (fun x ↦ f x (g₂ x)) μ)
    (hmin₁ : ∀ h ∈ S, Integrable (fun x ↦ f x (h x)) μ →
      ∫ x, f x (g₁ x) ∂μ ≤ ∫ x, f x (h x) ∂μ)
    (hmin₂ : ∀ h ∈ S, Integrable (fun x ↦ f x (h x)) μ →
      ∫ x, f x (g₂ x) ∂μ ≤ ∫ x, f x (h x) ∂μ) :
    g₁ = g₂ := by
  by_contra hne
  have hne_ae : ¬ ((g₁ : X → F) =ᵐ[μ] (g₂ : X → F)) := fun h ↦ hne (Lp.ext h)
  obtain ⟨hmid_int, hlt⟩ := integral_caratheodory_midpoint_lt_of_strictConvexOn hf_meas hf_strict
    hf_nonneg (Lp.aestronglyMeasurable g₁) (Lp.aestronglyMeasurable g₂) hne_ae hint₁ hint₂
  let midLp : Lp F p μ := (1 / 2 : ℝ) • (g₁ + g₂)
  have hmid_mem : midLp ∈ S := by
    change (1 / 2 : ℝ) • (g₁ + g₂) ∈ S
    rw [smul_add]; exact hS hg₁S hg₂S (by norm_num) (by norm_num) (by norm_num)
  have hmid_ae : (midLp : X → F) =ᵐ[μ] fun x ↦ (1 / 2 : ℝ) • (g₁ x + g₂ x) := by
    filter_upwards [Lp.coeFn_smul (1 / 2 : ℝ) (g₁ + g₂), Lp.coeFn_add g₁ g₂] with x hs ha
    dsimp only [midLp]; rw [hs, Pi.smul_apply, ha, Pi.add_apply]
  have hmidLp_int : Integrable (fun x ↦ f x (midLp x)) μ :=
    hmid_int.congr (hmid_ae.symm.mono fun _ hx ↦ by dsimp only at hx ⊢; rw [hx])
  have hmid_eq : ∫ x, f x (midLp x) ∂μ = ∫ x, f x ((1 / 2 : ℝ) • (g₁ x + g₂ x)) ∂μ :=
    integral_congr_ae (hmid_ae.mono fun _ hx ↦ by dsimp only at hx ⊢; rw [hx])
  linarith [hmin₁ midLp hmid_mem hmidLp_int, hmin₂ midLp hmid_mem hmidLp_int]

end StrictConvexity

/-! ### Non-vacuity witness -/

section Witness

private lemma strictConvexOn_norm_sq :
    StrictConvexOn ℝ univ (fun z : ℝ ↦ ‖z‖ ^ (2 : ℝ)) := by
  refine ⟨convex_univ, fun x _ y _ hxy a b ha hb hab ↦ ?_⟩
  have hsq (t : ℝ) : ‖t‖ ^ (2 : ℝ) = t ^ 2 := by rw [Real.rpow_two, Real.norm_eq_abs, sq_abs]
  simp only [hsq, smul_eq_mul]
  have hdiff : 0 < a * b * (x - y) ^ 2 :=
    mul_pos (mul_pos ha hb) (sq_pos_of_ne_zero (sub_ne_zero.mpr hxy))
  have hlin : (a * x + b * y) ^ 2 + a * b * (x - y) ^ 2 =
      (a + b) * (a * x ^ 2 + b * y ^ 2) := by ring
  rw [hab, one_mul] at hlin
  linarith

private lemma intervalIntegral_cos_two_pi_mul_int (m : ℤ) (hm : m ≠ 0) :
    ∫ x in (0 : ℝ)..1, Real.cos (2 * Real.pi * (m : ℝ) * x) = 0 := by
  have h := intervalIntegral.integral_comp_mul_left (fun t ↦ Real.cos t)
    (mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) (Int.cast_ne_zero.mpr hm))
    (a := 0) (b := 1)
  have hsin : Real.sin (2 * (Real.pi * (m : ℝ))) = 0 := by
    rw [show 2 * (Real.pi * (m : ℝ)) = ((2 * m : ℤ) : ℝ) * Real.pi by push_cast; ring,
      Real.sin_int_mul_pi]
  simpa [mul_assoc, _root_.integral_cos, Real.sin_zero, hsin] using h

private lemma integral_cos_prod_eq (m n : ℕ) :
    ∫ x in Ioo (0 : ℝ) 1,
      (Real.sqrt 2 * Real.cos (2 * Real.pi * ((m + 1 : ℕ) : ℝ) * x)) *
      (Real.sqrt 2 * Real.cos (2 * Real.pi * ((n + 1 : ℕ) : ℝ) * x)) =
      if m = n then 1 else 0 := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
  have hpt (x : ℝ) :
      (Real.sqrt 2 * Real.cos (2 * Real.pi * ((m + 1 : ℕ) : ℝ) * x)) *
      (Real.sqrt 2 * Real.cos (2 * Real.pi * ((n + 1 : ℕ) : ℝ) * x)) =
      Real.cos (2 * Real.pi * (((m : ℤ) - n : ℤ) : ℝ) * x) +
        Real.cos (2 * Real.pi * ((m + n + 2 : ℤ) : ℝ) * x) := by
    have ha : 2 * Real.pi * (((m : ℤ) - n : ℤ) : ℝ) * x = 2 * Real.pi * ((m + 1 : ℕ) : ℝ) * x -
        2 * Real.pi * ((n + 1 : ℕ) : ℝ) * x := by push_cast; ring
    have hb : 2 * Real.pi * ((m + n + 2 : ℤ) : ℝ) * x = 2 * Real.pi * ((m + 1 : ℕ) : ℝ) * x +
        2 * Real.pi * ((n + 1 : ℕ) : ℝ) * x := by push_cast; ring
    rw [ha, hb, Real.cos_sub, Real.cos_add]
    linear_combination
      (Real.cos (2 * Real.pi * ((m + 1 : ℕ) : ℝ) * x) *
        Real.cos (2 * Real.pi * ((n + 1 : ℕ) : ℝ) * x)) * (Real.sq_sqrt zero_le_two)
  simp_rw [hpt]
  rw [intervalIntegral.integral_add ((by fun_prop : Continuous _).intervalIntegrable 0 1)
      ((by fun_prop : Continuous _).intervalIntegrable 0 1),
    intervalIntegral_cos_two_pi_mul_int (m + n + 2 : ℤ) (by omega), add_zero]
  by_cases hmn : m = n
  · subst hmn; simp [sub_self]
  · simp only [hmn, ↓reduceIte]
    exact intervalIntegral_cos_two_pi_mul_int ((m : ℤ) - n) (by omega)

/-- Concrete positive witness on $(0, 1) \subset \mathbb{R}$ with $f(x, z) = \|z\|^2$:
the quadratic integrand satisfies the Carathéodory strict convexity hypotheses, strictly satisfies
Jensen's midpoint inequality for $g_1 = 0$ and $g_2 = 1$, and admits an oscillatory sequence
$e_k(x) = \sqrt{2} \cos(2\pi(k+1)x)$ in $L^2((0, 1))$ converging weakly to $0$ with strict
inequality $0 = I_f(0) < 1 = \liminf_{k \to \infty} I_f(e_k)$. -/
private theorem exists_caratheodory_strictConvex_and_weakSeqLSC_witness :
    let μ : Measure ℝ := volume.restrict (Ioo (0 : ℝ) 1)
    let f : ℝ → ℝ → ℝ := fun _ z ↦ ‖z‖ ^ (2 : ℝ)
    (∀ z, AEStronglyMeasurable (fun x ↦ f x z) μ) ∧
      (∀ᵐ x ∂μ, StrictConvexOn ℝ univ (f x)) ∧
      (∀ᵐ x ∂μ, ∀ z, 0 ≤ f x z) ∧
      (∫ x, f x ((1 / 2 : ℝ) • ((0 : ℝ → ℝ) x + (1 : ℝ → ℝ) x)) ∂μ <
        (1 / 2 : ℝ) * (∫ x, f x ((0 : ℝ → ℝ) x) ∂μ) +
          (1 / 2 : ℝ) * (∫ x, f x ((1 : ℝ → ℝ) x) ∂μ)) ∧
      ∃ (e : ℕ → Lp ℝ 2 μ),
        Tendsto (fun k ↦ toWeakSpace ℝ (Lp ℝ 2 μ) (e k)) atTop
          (𝓝 (toWeakSpace ℝ (Lp ℝ 2 μ) 0)) ∧
        (∀ k, Integrable (fun x ↦ f x (e k x)) μ) ∧
        Tendsto (fun k ↦ ∫ x, f x (e k x) ∂μ) atTop (𝓝 1) ∧
        caratheodoryLIntegral f μ (0 : Lp ℝ 2 μ) <
          liminf (fun k ↦ caratheodoryLIntegral f μ (e k)) atTop ∧
        ∫ x, f x ((0 : Lp ℝ 2 μ) x) ∂μ ≤ 1 := by
  let μ : Measure ℝ := volume.restrict (Ioo (0 : ℝ) 1)
  let f : ℝ → ℝ → ℝ := fun _ z ↦ ‖z‖ ^ (2 : ℝ)
  have hμ_fin : IsFiniteMeasure μ := ⟨by simp [μ, Real.volume_Ioo]⟩
  have hf_meas : ∀ z, AEStronglyMeasurable (fun x ↦ f x z) μ := fun _ ↦ aestronglyMeasurable_const
  have hf_strict : ∀ᵐ x ∂μ, StrictConvexOn ℝ univ (f x) :=
    Eventually.of_forall fun _ ↦ strictConvexOn_norm_sq
  have hf_conv : ∀ᵐ x ∂μ, ConvexOn ℝ univ (f x) := hf_strict.mono fun _ hx ↦ hx.convexOn
  have hf_nonneg : ∀ᵐ x ∂μ, ∀ z, 0 ≤ f x z :=
    Eventually.of_forall fun _ z ↦ Real.rpow_nonneg (norm_nonneg z) 2
  have hne01 : ¬ ((0 : ℝ → ℝ) =ᵐ[μ] (1 : ℝ → ℝ)) := fun heq ↦ by
    have hvol : μ univ = 0 := measure_mono_null (fun x _ ↦ by simp) heq
    simp [μ, Real.volume_Ioo] at hvol
  have hint0 : Integrable (fun x ↦ f x ((0 : ℝ → ℝ) x)) μ :=
    (integrable_const (0 : ℝ)).congr (Eventually.of_forall fun x ↦ by simp [f])
  have hint1 : Integrable (fun x ↦ f x ((1 : ℝ → ℝ) x)) μ :=
    (integrable_const (1 : ℝ)).congr (Eventually.of_forall fun x ↦ by simp [f])
  let φ : ℕ → ℝ → ℝ := fun k x ↦ Real.sqrt 2 * Real.cos (2 * Real.pi * ((k + 1 : ℕ) : ℝ) * x)
  have hφ_memLp (k : ℕ) : MemLp (φ k) 2 μ :=
    MemLp.of_bound (by fun_prop : Continuous (φ k)).aestronglyMeasurable (Real.sqrt 2)
      (Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.sqrt_nonneg 2)]
        exact mul_le_of_le_one_right (Real.sqrt_nonneg 2) (Real.abs_cos_le_one _))
  let e : ℕ → Lp ℝ 2 μ := fun k ↦ (hφ_memLp k).toLp (φ k)
  have he_inner (m n : ℕ) : ⟪e m, e n⟫_ℝ = if m = n then 1 else 0 := by
    rw [MeasureTheory.L2.inner_def]
    have hae : (fun x ↦ ⟪(e m : ℝ → ℝ) x, (e n : ℝ → ℝ) x⟫_ℝ) =ᵐ[μ] fun x ↦ φ m x * φ n x := by
      filter_upwards [(hφ_memLp m).coeFn_toLp, (hφ_memLp n).coeFn_toLp] with x hm hn
      simp only [RCLike.inner_apply, conj_trivial]; dsimp only [e] at hm hn ⊢; rw [hm, hn, mul_comm]
    exact (integral_congr_ae hae).trans (integral_cos_prod_eq m n)
  have he_weak : Tendsto (fun k ↦ toWeakSpace ℝ (Lp ℝ 2 μ) (e k)) atTop
      (𝓝 (toWeakSpace ℝ (Lp ℝ 2 μ) 0)) := by
    rw [TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto]
    intro ℓ
    let y : Lp ℝ 2 μ := (InnerProductSpace.toDual ℝ (Lp ℝ 2 μ)).symm ℓ
    have heq (k : ℕ) : ‖⟪e k, y⟫_ℝ‖ ^ 2 = (ℓ (e k)) ^ 2 := by
      rw [real_inner_comm, InnerProductSpace.toDual_symm_apply, Real.norm_eq_abs, sq_abs]
    have hsq0 : Tendsto (fun k ↦ (ℓ (e k)) ^ 2) atTop (𝓝 0) := by
      simpa only [heq] using
        ((orthonormal_iff_ite.mpr he_inner).inner_products_summable y).tendsto_atTop_zero
    rw [map_zero, tendsto_zero_iff_norm_tendsto_zero]
    simpa only [Function.comp_def, Real.norm_eq_abs, Real.sqrt_sq_eq_abs, Real.sqrt_zero] using
      (Real.continuous_sqrt.tendsto 0).comp hsq0
  have he_int (k : ℕ) : Integrable (fun x ↦ f x (e k x)) μ :=
    (Lp.memLp (e k)).integrable_sq.congr (Eventually.of_forall fun x ↦ by simp [f])
  have he_val (k : ℕ) : ∫ x, f x (e k x) ∂μ = 1 := by
    have h1 : (fun x ↦ f x (e k x)) =ᵐ[μ] fun x ↦ ⟪(e k : ℝ → ℝ) x, (e k : ℝ → ℝ) x⟫_ℝ :=
      Eventually.of_forall fun x ↦ by simp [f, Real.norm_eq_abs, sq]
    rw [integral_congr_ae h1, ← MeasureTheory.L2.inner_def, he_inner k k]; simp
  have he_lim : Tendsto (fun k ↦ ∫ x, f x (e k x) ∂μ) atTop (𝓝 1) := by
    simp only [he_val, tendsto_const_nhds]
  have he_lint (k : ℕ) : caratheodoryLIntegral f μ (e k) = 1 := by
    rw [caratheodoryLIntegral_def,
      ← ofReal_integral_eq_lintegral_ofReal (he_int k) (hf_nonneg.mono fun _ hx ↦ hx _),
      he_val k, ENNReal.ofReal_one]
  have hzero_lint : caratheodoryLIntegral f μ (0 : Lp ℝ 2 μ) = 0 := by
    have hz : ((0 : Lp ℝ 2 μ) : ℝ → ℝ) =ᵐ[μ] (0 : ℝ → ℝ) := Lp.coeFn_zero ℝ 2 μ
    rw [caratheodoryLIntegral_congr_ae hz, caratheodoryLIntegral_def]
    simp [f]
  have hlt_lint : caratheodoryLIntegral f μ (0 : Lp ℝ 2 μ) <
      liminf (fun k ↦ caratheodoryLIntegral f μ (e k)) atTop := by
    simp only [hzero_lint, he_lint, liminf_const]; exact zero_lt_one
  exact ⟨hf_meas, hf_strict, hf_nonneg,
    (integral_caratheodory_midpoint_lt_of_strictConvexOn hf_meas hf_strict hf_nonneg
      aestronglyMeasurable_const aestronglyMeasurable_const hne01 hint0 hint1).2,
    ⟨e, he_weak, he_int, he_lim, hlt_lint,
      (integral_caratheodory_le_of_tendsto_toWeakSpace hf_meas hf_conv hf_nonneg
        he_weak he_int he_lim).2⟩⟩

end Witness

end PaperLib
