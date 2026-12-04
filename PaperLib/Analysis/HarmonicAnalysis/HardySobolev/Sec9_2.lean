/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.HarmonicAnalysis.HardySobolev.Sec9_2.Duality
public import PaperLib.Analysis.HarmonicAnalysis.HardySobolev.Sec9_2.Modulated
public import PaperLib.Analysis.HarmonicAnalysis.HardySobolev.Sec9_2.SpectralDecomposition
public import PaperLib.Analysis.HarmonicAnalysis.HardySobolev.Sec9_2.StripHardySobolev
public import Mathlib.Analysis.Complex.Circle
public import Mathlib.MeasureTheory.Group.Circle

import PaperLib.Analysis.HarmonicAnalysis.HardySobolev.Sec9_2.PaleyWienerDiagram
import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic

/-!
# Hardy–Sobolev Spaces $W_I^s(G)$ and Paley–Wiener Witnesses on Modulated LCA Groups

This module assembles the non-vacuity and sharpness witnesses for weighted Hardy–Sobolev spaces
$W_{[a,b]}^s(G)$ on $\mathbb{R}_{>0}$-modulated second-countable locally compact abelian groups
$(G, |\cdot|_G, \tau)$, together with concrete modulated-group instantiations on $\mathbb{R}_{>0}$,
$\mathbb{T} \times \mathbb{R}_{>0}$, and the rational idele class group $C_{\mathbb{Q}}$. All
results are proved unconditionally under standard Lean axioms.

## Main definitions

* `PaperLib.HarmonicAnalysis.unitShellNNReal`: the compact radial shell
  $S_0 = \{t \in \mathbb{R}_{>0} \mid 1 \le t \le e\}$ in `ℝ≥0ˣ`.
* `PaperLib.HarmonicAnalysis.unitShellHardySobolev`: nonzero $L^2$ shell witness
  $\phi_0 = \mathbf{1}_{S_0} \in W_{[a,b]}^s(\mathbb{R}_{>0})$.
* `PaperLib.HarmonicAnalysis.circleProdModulated`: canonical $\mathbb{R}_{>0}$-modulated structure
  on $\mathbb{T} \times \mathbb{R}_{>0}$ (`Circle × ℝ≥0ˣ`).
* `PaperLib.HarmonicAnalysis.circleProdSpectralEquiv`: spectral Hilbert-tensor equivalence
  $W_{[a,b]}^s(\mathbb{T} \times \mathbb{R}_{>0}) \simeq
  \ell^2(\widehat{G_1}, \mathrm{StripL2}(a, b, s))$ as a $\mathbb{C}$-linear isometry.
* `PaperLib.HarmonicAnalysis.ratIdeleClassModulated`: canonical $\mathbb{R}_{>0}$-modulated
  structure on the rational idele class group `IdeleClassGroup (𝓞 ℚ) ℚ`.

## Main results

* `PaperLib.HarmonicAnalysis.measurableSet_unitShellNNReal`: Borel measurability of
  `unitShellNNReal`.
* `PaperLib.HarmonicAnalysis.indicator_unitShell_memLp`,
  `PaperLib.HarmonicAnalysis.coeFn_unitShellHardySobolev`,
  `PaperLib.HarmonicAnalysis.indicator_unitShell_dualMemLp`: primal and dual weighted-$L^2$
  membership and almost-everywhere representative of $\mathbf{1}_{S_0}$.
* `PaperLib.HarmonicAnalysis.hardySobolevPairing_unitShell_eq_one`,
  `PaperLib.HarmonicAnalysis.unitShellHardySobolev_ne_zero`,
  `PaperLib.HarmonicAnalysis.modulatedMellin_unitShell_at_zero`: non-vacuity of the Hardy–Sobolev
  duality pairing and of interior Mellin point-evaluation at $z = 0$.
* `PaperLib.HarmonicAnalysis.not_memLp_const_one_hardySobolev`: sharpness counterexample showing
  that the constant function $1$ lies outside $W_{[a,b]}^s(\mathbb{R}_{>0})$ for all $s \ge 0$.

## References

* [W. Rudin, *Real and Complex Analysis*][rudin1987] (1987), McGraw-Hill Book Company, Chapters 1,
  3, and 8, ISBN 0-07-100276-6.
* [W. Rudin, *Functional Analysis*][rudin1991] (1991), McGraw-Hill, New York, Chapters 4 and 7,
  ISBN 0-07-054236-8, Zbl 0867.46001.
* [V. I. Bogachev, *Measure Theory, Vol. I*][bogachev2007] (2007), Springer-Verlag, Berlin, Chapter
  3, doi:10.1007/978-3-540-34514-5, ISBN 978-3-540-34513-8.
* [J. Neukirch, *Algebraic Number Theory*][Neukirch1992] (1999), Springer-Verlag, Berlin,
  Chapters VI–VII, doi:10.1007/978-3-662-03983-0, ISBN 3-540-65399-6.

## Tags

hardy-sobolev space, modulated LCA group, paley-wiener, mellin transform, idele class group
-/

public section

noncomputable section

open Complex Filter MeasureTheory Set Topology
open _root_.HarmonicAnalysis
open scoped ENNReal InnerProductSpace NNReal lp

namespace PaperLib.HarmonicAnalysis

/-! ### Non-vacuity and sharpness witnesses on concrete modulated groups -/

section NonVacuityAndSharpness

/-- The compact radial shell $S_0 = \{t \in \mathbb{R}_{>0} \mid 1 \le t \le e\}$ in `ℝ≥0ˣ`. -/
@[expose]
def unitShellNNReal : Set ℝ≥0ˣ :=
  ModulatedGroup.nnrealUnits.absVal ⁻¹' Set.Icc (1 : ℝ) (Real.exp 1)

/-- Borel measurability of the radial shell
$S_0 = \{t \in \mathbb{R}_{>0} \mid 1 \le t \le e\}$ in `ℝ≥0ˣ`. -/
@[measurability]
theorem measurableSet_unitShellNNReal : MeasurableSet unitShellNNReal :=
  ModulatedGroup.nnrealUnits.measurable_absVal measurableSet_Icc

private lemma prodRealHomeomorph_symm_preimage_unitShellNNReal :
    ModulatedGroup.nnrealUnits.prodRealHomeomorph.symm ⁻¹' unitShellNNReal =
      Set.univ ×ˢ Set.Icc (0 : ℝ) 1 := by
  let M := ModulatedGroup.nnrealUnits
  ext ⟨k, u⟩
  simp only [unitShellNNReal, Set.mem_preimage, Set.mem_Icc, Set.mem_prod, Set.mem_univ, true_and]
  rw [M.absVal_prodRealHomeomorph_symm]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨Real.exp_le_exp.mp (by simpa using h1), Real.exp_le_exp.mp h2⟩,
    fun ⟨h1, h2⟩ ↦ ⟨by simpa using Real.exp_le_exp.mpr h1, Real.exp_le_exp.mpr h2⟩⟩

private lemma memLp_indicator_unitShell_withDensity {w : ℝ≥0ˣ → ℝ} {wR : ℝ → ℝ}
    (hw_cont : Continuous wR) (hw_nonneg : ∀ u : ℝ, 0 ≤ wR u)
    (hw_pullback : ∀ p : ModulatedGroup.nnrealUnits.kernel × ℝ,
      w (ModulatedGroup.nnrealUnits.prodRealHomeomorph.symm p) = wR p.2) :
    MemLp (unitShellNNReal.indicator fun _ : ℝ≥0ˣ ↦ (1 : ℂ)) 2
      (ModulatedGroup.nnrealUnits.haarProductMeasure.withDensity
        fun g ↦ ENNReal.ofReal (w g)) := by
  let M := ModulatedGroup.nnrealUnits
  refine memLp_indicator_const 2 measurableSet_unitShellNNReal.nullMeasurableSet (1 : ℂ) (Or.inr ?_)
  have hfin : (M.haarProductMeasure.withDensity fun g ↦ ENNReal.ofReal (w g))
      unitShellNNReal < ⊤ := by
    -- Step 1: pull back the weighted measure of the shell along `M.prodRealHomeomorph.symm`.
    rw [withDensity_apply _ measurableSet_unitShellNNReal,
      ← M.measurePreserving_prodRealHomeomorph_symm.setLIntegral_comp_preimage_emb
        M.prodRealHomeomorph.symm.measurableEmbedding (fun g : ℝ≥0ˣ ↦ ENNReal.ofReal (w g))
        unitShellNNReal,
      prodRealHomeomorph_symm_preimage_unitShellNNReal]
    have hmeas : Measurable (fun p : M.kernel × ℝ ↦ ENNReal.ofReal (wR p.2)) :=
      (hw_cont.measurable.comp measurable_snd).ennreal_ofReal
    have hcongr : (∫⁻ p in Set.univ ×ˢ Set.Icc (0 : ℝ) 1,
        ENNReal.ofReal (w (M.prodRealHomeomorph.symm p))
        ∂((TauCeti.haarProb M.kernel).prod (volume : Measure ℝ))) =
        ∫⁻ p in Set.univ ×ˢ Set.Icc (0 : ℝ) 1, ENNReal.ofReal (wR p.2)
          ∂((TauCeti.haarProb M.kernel).prod (volume : Measure ℝ)) := by
      refine setLIntegral_congr_fun (MeasurableSet.univ.prod measurableSet_Icc) fun p _ ↦ ?_
      rw [hw_pullback p]
    -- Step 2: disintegrate via Fubini over the probability kernel and the compact `[0, 1]` fiber.
    rw [hcongr, ← lintegral_indicator (MeasurableSet.univ.prod measurableSet_Icc),
      lintegral_prod _ (hmeas.indicator (MeasurableSet.univ.prod measurableSet_Icc)).aemeasurable]
    have hinner : ∀ k : M.kernel,
        (∫⁻ u : ℝ, (Set.univ ×ˢ Set.Icc (0 : ℝ) 1).indicator
          (fun p : M.kernel × ℝ ↦ ENNReal.ofReal (wR p.2)) (k, u)) =
        ∫⁻ u in Set.Icc (0 : ℝ) 1, ENNReal.ofReal (wR u) := by
      intro k
      rw [← lintegral_indicator measurableSet_Icc]
      refine lintegral_congr fun u ↦ ?_
      by_cases hu : u ∈ Set.Icc (0 : ℝ) 1
      · have hmem : (k, u) ∈ Set.univ ×ˢ Set.Icc (0 : ℝ) 1 := ⟨Set.mem_univ _, hu⟩
        simp [Set.indicator_of_mem hu, Set.indicator_of_mem hmem]
      · have hmem : (k, u) ∉ Set.univ ×ˢ Set.Icc (0 : ℝ) 1 := fun h ↦ hu h.2
        simp [Set.indicator_of_notMem hu, Set.indicator_of_notMem hmem]
    simp_rw [hinner, lintegral_const, measure_univ, mul_one]
    have hint : IntegrableOn wR (Set.Icc (0 : ℝ) 1) volume := hw_cont.integrableOn_Icc
    refine lt_of_le_of_lt
      (setLIntegral_mono' measurableSet_Icc fun u _ ↦ ?_) hint.hasFiniteIntegral
    rw [Real.eNorm_eq_ofReal (hw_nonneg u)]
  exact hfin.ne

/-- The indicator function $\mathbf{1}_{[1, e]}$ belongs to $W_{[a,b]}^s(\mathbb{R}_{>0})$ for
every $a, b, s \in \mathbb{R}$, with strictly positive $W_{[a,b]}^s$-norm. -/
theorem indicator_unitShell_memLp (a b s : ℝ) :
    MemLp (unitShellNNReal.indicator fun _ : ℝ≥0ˣ ↦ (1 : ℂ)) 2
      (hardySobolevMeasure ModulatedGroup.nnrealUnits
        ModulatedGroup.nnrealUnits.haarProductMeasure a b s) := by
  rw [hardySobolevMeasure_def]
  exact memLp_indicator_unitShell_withDensity (continuous_stripWeight a b s)
    (stripWeight_nonneg a b s)
    (hardySobolevWeight_prodRealHomeomorph_symm ModulatedGroup.nnrealUnits a b s)

/-- Nonzero Hardy–Sobolev witness `φ₀ = 1_{[1, e]} ∈ W_{[a,b]}^s(ℝ≥0ˣ)`. -/
def unitShellHardySobolev (a b s : ℝ) :
    HardySobolevSpace ModulatedGroup.nnrealUnits
      ModulatedGroup.nnrealUnits.haarProductMeasure a b s :=
  (indicator_unitShell_memLp a b s).toLp _

/-- Almost-everywhere representative of the Hardy–Sobolev witness `unitShellHardySobolev a b s`
with respect to the weighted measure $\mu_{[a,b],s}$ on $\mathbb{R}_{>0}$. -/
theorem coeFn_unitShellHardySobolev (a b s : ℝ) :
    (unitShellHardySobolev a b s : ℝ≥0ˣ → ℂ) =ᵐ[hardySobolevMeasure ModulatedGroup.nnrealUnits
        ModulatedGroup.nnrealUnits.haarProductMeasure a b s]
      unitShellNNReal.indicator (fun _ : ℝ≥0ˣ ↦ (1 : ℂ)) :=
  (indicator_unitShell_memLp a b s).coeFn_toLp

/-- Nonzero dual Hardy–Sobolev witness `ψ₀ = 1_{[1, e]} ∈ W_{[a,b]}^{-s}(ℝ≥0ˣ)`. -/
theorem indicator_unitShell_dualMemLp (a b s : ℝ) :
    MemLp (unitShellNNReal.indicator fun _ : ℝ≥0ˣ ↦ (1 : ℂ)) 2
      (hardySobolevDualMeasure ModulatedGroup.nnrealUnits
        ModulatedGroup.nnrealUnits.haarProductMeasure a b s) := by
  rw [hardySobolevDualMeasure_def]
  refine memLp_indicator_unitShell_withDensity
    (wR := fun u : ℝ ↦ (stripWeight a b s u)⁻¹)
    ((continuous_stripWeight a b s).inv₀ fun u ↦ (stripWeight_pos a b s u).ne')
    (fun u ↦ inv_nonneg.mpr (stripWeight_nonneg a b s u)) fun p ↦ ?_
  rw [hardySobolevInvWeight_def, hardySobolevWeight_prodRealHomeomorph_symm]

private lemma integral_indicator_unitShellNNReal :
    ∫ g : ℝ≥0ˣ, unitShellNNReal.indicator (fun _ : ℝ≥0ˣ ↦ (1 : ℂ)) g
      ∂ModulatedGroup.nnrealUnits.haarProductMeasure = 1 := by
  let M := ModulatedGroup.nnrealUnits
  rw [M.integral_haarProductMeasure_eq_integral_prod]
  have hfn : (fun p : M.kernel × ℝ ↦
      unitShellNNReal.indicator (fun _ : ℝ≥0ˣ ↦ (1 : ℂ)) (M.prodRealHomeomorph.symm p)) =
      fun p ↦ (1 : ℂ) * (Set.Icc (0 : ℝ) 1).indicator (fun _ : ℝ ↦ (1 : ℂ)) p.2 := by
    ext ⟨k, u⟩
    have hmem_iff : M.prodRealHomeomorph.symm (k, u) ∈ unitShellNNReal ↔ u ∈ Set.Icc (0 : ℝ) 1 := by
      rw [← Set.mem_preimage, prodRealHomeomorph_symm_preimage_unitShellNNReal]
      simp
    by_cases hu : u ∈ Set.Icc (0 : ℝ) 1
    · rw [Set.indicator_of_mem (hmem_iff.mpr hu), Set.indicator_of_mem hu, one_mul]
    · rw [Set.indicator_of_notMem (mt hmem_iff.mp hu), Set.indicator_of_notMem hu, mul_zero]
  rw [hfn, integral_prod_mul (f := fun _ : M.kernel ↦ (1 : ℂ))
    (g := (Set.Icc (0 : ℝ) 1).indicator (fun _ : ℝ ↦ (1 : ℂ)))]
  rw [integral_const, measureReal_def, measure_univ, ENNReal.toReal_one, one_smul, one_mul,
    integral_indicator measurableSet_Icc, setIntegral_const, measureReal_def, Real.volume_Icc,
    sub_zero, ENNReal.ofReal_one, ENNReal.toReal_one, one_smul]

/-- **Non-vacuity of the Hardy–Sobolev duality pairing**:
on $\mathbb{R}_{>0}$ with $\phi_0 = \mathbf{1}_{[1, e]} \in W_{[a,b]}^s(\mathbb{R}_{>0})$ and
$\psi_0 = \mathbf{1}_{[1, e]} \in W_{[a,b]}^{-s}(\mathbb{R}_{>0})$,
$$\langle \phi_0, \psi_0 \rangle_{[a,b],s} = 1 \neq 0.$$
In particular both $W_{[a,b]}^s(\mathbb{R}_{>0})$ and its strong dual are nontrivial for every
$a, b, s \in \mathbb{R}$. -/
theorem hardySobolevPairing_unitShell_eq_one (a b s : ℝ) :
    hardySobolevPairing ModulatedGroup.nnrealUnits
      ModulatedGroup.nnrealUnits.haarProductMeasure a b s
      (unitShellHardySobolev a b s)
      ((indicator_unitShell_dualMemLp a b s).toLp _) = 1 := by
  let M := ModulatedGroup.nnrealUnits
  rw [hardySobolevPairing_apply]
  have hae : (fun g : ℝ≥0ˣ ↦ (unitShellHardySobolev a b s : ℝ≥0ˣ → ℂ) g *
      (((indicator_unitShell_dualMemLp a b s).toLp _ : ℝ≥0ˣ → ℂ) g))
      =ᵐ[M.haarProductMeasure]
      unitShellNNReal.indicator (fun _ : ℝ≥0ˣ ↦ (1 : ℂ)) := by
    filter_upwards [(ae_hardySobolevMeasure_iff M M.haarProductMeasure).mp
        (coeFn_unitShellHardySobolev a b s),
      (ae_hardySobolevDualMeasure_iff M M.haarProductMeasure).mp
        (indicator_unitShell_dualMemLp a b s).coeFn_toLp] with g h1 h2
    rw [h1, h2]
    by_cases hg : g ∈ unitShellNNReal
    · simp [Set.indicator_of_mem hg]
    · simp [Set.indicator_of_notMem hg]
  rw [integral_congr_ae hae]
  exact integral_indicator_unitShellNNReal

/-- `unitShellHardySobolev a b s` is nonzero in $W_{[a,b]}^s(\mathbb{R}_{>0})$. -/
theorem unitShellHardySobolev_ne_zero (a b s : ℝ) :
    unitShellHardySobolev a b s ≠ 0 := by
  intro h0
  have h1 := hardySobolevPairing_unitShell_eq_one a b s
  rw [h0, map_zero] at h1
  exact zero_ne_one h1

/-- **Non-vacuity of the Mellin evaluation functional**:
at $z = 0$ on an open strip $a < 0 < b$ with $s \ge 0$, the trivial-character Mellin transform of
$\phi_0 = \mathbf{1}_{[1, e]}$ evaluates to $1 \neq 0$. -/
theorem modulatedMellin_unitShell_at_zero {a b s : ℝ} (hs : 0 ≤ s) (ha : a < 0) (hb : 0 < b) :
    modulatedMellin ModulatedGroup.nnrealUnits (unitShellHardySobolev a b s) 1 0 = 1 := by
  let M := ModulatedGroup.nnrealUnits
  change modulatedMellinDeriv M 0 (unitShellHardySobolev a b s) 1 0 = 1
  rw [modulatedMellinDeriv_eq_integral_interior M hs
    (z := 0) (by simpa) (by simpa) 1 0 (unitShellHardySobolev a b s)]
  have hae : (fun g : ℝ≥0ˣ ↦ (unitShellHardySobolev a b s : ℝ≥0ˣ → ℂ) g *
      star (((1 : PontryaginDual M.kernel) (M.prodEquiv g).1 : ℂ)) *
      ((Real.log (M.absVal g) : ℝ) : ℂ) ^ 0 *
      ((M.absVal g : ℂ) ^ (0 : ℂ)))
      =ᵐ[M.haarProductMeasure]
      unitShellNNReal.indicator (fun _ : ℝ≥0ˣ ↦ (1 : ℂ)) := by
    filter_upwards [(ae_hardySobolevMeasure_iff M M.haarProductMeasure).mp
        (coeFn_unitShellHardySobolev a b s)] with g hg
    rw [hg]
    simp [Complex.cpow_zero]
  rw [integral_congr_ae hae]
  exact integral_indicator_unitShellNNReal

/-- **Sharpness witness**: for every $a, b \in \mathbb{R}$ and $s \ge 0$, the constant function
$1$ does NOT belong to $W_{[a,b]}^s(\mathbb{R}_{>0})$ (its weighted $L^2$-norm is infinite). -/
theorem not_memLp_const_one_hardySobolev {a b s : ℝ} (hs : 0 ≤ s) :
    ¬ MemLp (fun _ : ℝ≥0ˣ ↦ (1 : ℂ)) 2
      (hardySobolevMeasure ModulatedGroup.nnrealUnits
        ModulatedGroup.nnrealUnits.haarProductMeasure a b s) := by
  let M := ModulatedGroup.nnrealUnits
  let μ := hardySobolevMeasure M M.haarProductMeasure a b s
  intro hmem
  -- Step 1: disintegrate the total weighted mass `μ Set.univ` over `M.kernel × ℝ`.
  have hge_top : μ Set.univ = ⊤ := by
    rw [show μ = hardySobolevMeasure M M.haarProductMeasure a b s from rfl,
      hardySobolevMeasure_def, withDensity_apply _ MeasurableSet.univ,
      ← M.measurePreserving_prodRealHomeomorph_symm.setLIntegral_comp_preimage_emb
        M.prodRealHomeomorph.symm.measurableEmbedding
        (fun g : ℝ≥0ˣ ↦ ENNReal.ofReal (hardySobolevWeight M a b s g))
        Set.univ, Set.preimage_univ]
    have hmeas : Measurable (fun p : M.kernel × ℝ ↦ ENNReal.ofReal (stripWeight a b s p.2)) :=
      ((measurable_stripWeight a b s).comp measurable_snd).ennreal_ofReal
    have hcongr : (∫⁻ p in Set.univ,
        ENNReal.ofReal (hardySobolevWeight M a b s (M.prodRealHomeomorph.symm p))
        ∂((TauCeti.haarProb M.kernel).prod (volume : Measure ℝ))) =
        ∫⁻ p : M.kernel × ℝ, ENNReal.ofReal (stripWeight a b s p.2)
          ∂((TauCeti.haarProb M.kernel).prod (volume : Measure ℝ)) := by
      rw [Measure.restrict_univ]
      refine lintegral_congr fun p ↦ ?_
      rw [hardySobolevWeight_prodRealHomeomorph_symm]
    rw [hcongr, lintegral_prod _ hmeas.aemeasurable]
    change (∫⁻ _ : M.kernel, (∫⁻ y : ℝ, ENNReal.ofReal (stripWeight a b s y))
      ∂(TauCeti.haarProb M.kernel)) = ⊤
    rw [lintegral_const, measure_univ, mul_one]
    -- Step 2: bound below by `1` on the infinite-measure half-line where `2 * b * u ≥ 0`.
    refine eq_top_iff.mpr ?_
    have hhalf : ∀ S : Set ℝ, MeasurableSet S → volume S = ⊤ →
        (∀ u ∈ S, 0 ≤ 2 * b * u) → ⊤ ≤ ∫⁻ u : ℝ, ENNReal.ofReal (stripWeight a b s u) := by
      intro S hS hS_top hbu
      have hle : ∫⁻ _ in S, (1 : ℝ≥0∞) ≤ ∫⁻ u : ℝ, ENNReal.ofReal (stripWeight a b s u) := by
        refine (setLIntegral_mono' hS fun u hu ↦ ?_).trans (setLIntegral_le_lintegral _ _)
        rw [← ENNReal.ofReal_one]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [stripWeight_def]
        have h1 : 1 ≤ (1 + u ^ 2) ^ (s / 2) :=
          Real.one_le_rpow (by linarith [sq_nonneg u]) (by linarith)
        have h2 : 1 ≤ max (Real.exp (2 * a * u)) (Real.exp (2 * b * u)) :=
          (Real.one_le_exp (hbu u hu)).trans (le_max_right _ _)
        exact one_le_mul_of_one_le_of_one_le h2 h1
      simpa [hS_top] using hle
    rcases le_or_gt 0 b with hb | hb
    · exact hhalf (Set.Ici 0) measurableSet_Ici (by simp) fun u hu ↦
        by nlinarith [Set.mem_Ici.mp hu]
    · exact hhalf (Set.Iic 0) measurableSet_Iic (by simp) fun u hu ↦
        by nlinarith [Set.mem_Iic.mp hu]
  -- Step 3: a nonzero constant cannot have finite `L²(μ)` norm when `μ Set.univ = ⊤`.
  have hμ_ne : μ ≠ 0 := by
    intro h0
    have : μ Set.univ = 0 := by simp [h0]
    rw [hge_top] at this
    exact ENNReal.top_ne_zero this
  have hlt : eLpNorm (fun _ : ℝ≥0ˣ ↦ (1 : ℂ)) 2 μ < ⊤ := hmem.eLpNorm_lt_top
  rw [eLpNorm_const (1 : ℂ) (by norm_num) hμ_ne, hge_top] at hlt
  have hnorm1 : ‖(1 : ℂ)‖ₑ = 1 := by simp
  rw [hnorm1, one_mul, show (1 / (2 : ℝ≥0∞).toReal) = (1 / 2 : ℝ) by norm_num,
    ENNReal.top_rpow_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at hlt
  exact lt_irrefl ⊤ hlt

/-- Concrete modulated-group instance on $\mathbb{T} \times \mathbb{R}_{>0}$ (`Circle × ℝ≥0ˣ`),
illustrating a nontrivial compact kernel $G_1 \simeq \mathbb{T}$ with countably infinite
Pontryagin dual $\widehat{G_1} \simeq \mathbb{Z}$. -/
@[expose]
def circleProdModulated : ModulatedGroup (Circle × ℝ≥0ˣ) :=
  ModulatedGroup.prodCompact Circle

/-- Concrete spectral equivalence instantiation on $\mathbb{T} \times \mathbb{R}_{>0}$. -/
def circleProdSpectralEquiv (a b s : ℝ) :
    HardySobolevSpace circleProdModulated circleProdModulated.haarProductMeasure a b s ≃ₗᵢ[ℂ]
      lp (fun _ : PontryaginDual circleProdModulated.kernel ↦ StripL2 a b s) 2 :=
  hardySobolevSpectralEquiv circleProdModulated a b s

/-- Concrete modulated-group instance on the rational idele class group
`IdeleClassGroup (𝓞 ℚ) ℚ` via the unique archimedean place of `ℚ`. -/
def ratIdeleClassModulated :
    ModulatedGroup (NumberField.IdeleClassGroup (NumberField.RingOfIntegers ℚ) ℚ) :=
  ModulatedGroup.ideleClassGroup ℚ Rat.infinitePlace

end NonVacuityAndSharpness

end PaperLib.HarmonicAnalysis
