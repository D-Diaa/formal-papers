/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.BanachLattice.Complex.Basic
public import PaperLib.Analysis.Normed.BanachLattice.LpOrder
public import TauCeti.MeasureTheory.Function.Lp.Order

/-!
# Complex Banach Lattice Structure on `Lᵖ(μ; ℂ)` and `ℓᵖ(ι; ℂ)`

This module constructs canonical `OrderedComplexBanachLattice` instances on Mathlib's Lebesgue
spaces `MeasureTheory.Lp ℂ p μ` (`[Fact (1 ≤ p)]`, under `ComplexOrder`) and sequence spaces
`lp (fun _ : ι ↦ ℂ) p` (`[Fact (1 ≤ p)]`, under `ComplexOrder`), building on the coordinatewise
ordered structure on `lp E p` from `PaperLib.Analysis.Normed.BanachLattice.LpOrder`. All results
are proved unconditionally under standard Lean axioms.

## Main definitions

* `PaperLib.MeasureTheory.Lp.lpRePartCLM`, `PaperLib.MeasureTheory.Lp.lpImPartCLM`,
  `PaperLib.MeasureTheory.Lp.lpModulus`: pointwise real-part, imaginary-part, and lattice-modulus
  operators on `MeasureTheory.Lp ℂ p μ`.
* `PaperLib.MeasureTheory.Lp.instPosSMulMonoRealComplex`,
  `PaperLib.MeasureTheory.Lp.instOrderedComplexBanachLattice`: nonnegative real scalar monotonicity
  and canonical `OrderedComplexBanachLattice` structure on `MeasureTheory.Lp ℂ p μ` (`1 ≤ p`).
* `PaperLib.OrderedComplexBanachLattice.lpRealPartLinearIsometryEquiv`: canonical isometric
  `ℝ`-linear equivalence `MeasureTheory.Lp ℝ p μ ≃ₗᵢ[ℝ] realPart (MeasureTheory.Lp ℂ p μ)`.
* `PaperLib.lp.instOrderClosedTopology`, `PaperLib.lp.instPosSMulMonoRealComplexSeq`,
  `PaperLib.lp.instOrderedComplexBanachLattice`: coordinatewise `OrderClosedTopology` on `lp E p`
  and canonical `OrderedComplexBanachLattice` structure on `lp (fun _ : ι ↦ ℂ) p` (`1 ≤ p`),
  together with `PaperLib.lp.lpSeqRePartCLM`, `PaperLib.lp.lpSeqImPartCLM`, and
  `PaperLib.lp.lpSeqModulus`.

## Main results

* `PaperLib.MeasureTheory.Lp.lipschitzWith_complexNormOfReal`: `1`-Lipschitz continuity of
  `z ↦ (‖z‖ : ℂ)`.
* `PaperLib.MeasureTheory.Lp.coeFn_latticeModulus`, `PaperLib.MeasureTheory.Lp.coeFn_rePart`,
  `PaperLib.MeasureTheory.Lp.coeFn_imPart`: `@[simp]` almost-everywhere characterizations on
  `MeasureTheory.Lp ℂ p μ`, together with `PaperLib.MeasureTheory.Lp.nonneg_iff_ae`.
* `PaperLib.OrderedComplexBanachLattice.lpRealPartLinearIsometryEquiv_apply`,
  `PaperLib.OrderedComplexBanachLattice.lpRealPartLinearIsometryEquiv_symm_apply`: forward and
  inverse evaluation formulas for the real-part isometry.
* `PaperLib.lp.memℓp_rePart`, `PaperLib.lp.memℓp_imPart`, `PaperLib.lp.latticeModulus_apply`,
  `PaperLib.lp.rePart_apply`, `PaperLib.lp.imPart_apply`: `Memℓp` closure and `@[simp]`
  coordinatewise evaluation formulas on `lp (fun _ : ι ↦ ℂ) p`.

## References

* P. Meyer-Nieberg, *Banach Lattices*, Springer, 1991, `doi:10.1007/978-3-642-76724-1`.
* J. Lindenstrauss and L. Tzafriri, *Classical Banach Spaces II*, Springer, 1979,
  `doi:10.1007/978-3-662-35347-9`.
* V. I. Bogachev, *Measure Theory*, Springer, 2007, `doi:10.1007/978-3-540-34514-5`.
* T. Hytönen, J. van Neerven, M. Veraar, and L. Weis, *Analysis in Banach Spaces*, Vol. I,
  Springer, 2016, `doi:10.1007/978-3-319-48520-1`.
-/

public section

open Filter MeasureTheory PaperLib Set Topology
open scoped ComplexOrder ENNReal

/-! ### `MeasureTheory.Lp ℂ p μ` as a Complex Banach Lattice -/

namespace PaperLib.MeasureTheory.Lp

section ComplexLp

/-- The complex-valued norm map `z ↦ (‖z‖ : ℂ)` is `1`-Lipschitz. -/
lemma lipschitzWith_complexNormOfReal :
    LipschitzWith 1 (fun z : ℂ ↦ (‖z‖ : ℂ)) := by
  refine LipschitzWith.of_dist_le_mul fun z w ↦ ?_
  rw [NNReal.coe_one, one_mul, Complex.dist_eq, Complex.dist_eq, ← Complex.ofReal_sub,
    Complex.norm_real, Real.norm_eq_abs]
  exact abs_norm_sub_norm_le z w

private lemma lipschitzWith_re : LipschitzWith 1 Complex.re := by
  refine LipschitzWith.of_dist_le_mul fun z w ↦ ?_
  rw [NNReal.coe_one, one_mul, Real.dist_eq, Complex.dist_eq, ← Complex.sub_re]
  exact Complex.abs_re_le_norm (z - w)

private lemma lipschitzWith_im : LipschitzWith 1 Complex.im := by
  refine LipschitzWith.of_dist_le_mul fun z w ↦ ?_
  rw [NNReal.coe_one, one_mul, Real.dist_eq, Complex.dist_eq, ← Complex.sub_im]
  exact Complex.abs_im_le_norm (z - w)

private lemma lipschitzWith_ofReal_max_zero {φ : ℂ → ℝ} (hφ : LipschitzWith 1 φ) :
    LipschitzWith 1 (fun z : ℂ ↦ ((max (φ z) 0 : ℝ) : ℂ)) := by
  simpa [Function.comp_def] using
    Complex.isometry_ofReal.lipschitzWith.comp ((LipschitzWith.id.max_const (0 : ℝ)).comp hφ)

private lemma compLp_smul_real {α : Type*} [MeasurableSpace α] {μ : Measure α} {p : ℝ≥0∞}
    (T : ℂ →L[ℝ] ℂ) (r : ℝ) (f : Lp ℂ p μ) :
    T.compLp ((r : ℂ) • f) = (r : ℂ) • T.compLp f := by
  ext1
  filter_upwards [T.coeFn_compLp ((r : ℂ) • f), Lp.coeFn_smul (r : ℂ) f,
    Lp.coeFn_smul (r : ℂ) (T.compLp f), T.coeFn_compLp f] with t h1 h2 h3 h4
  change (T.compLp ((r : ℂ) • f) : α → ℂ) t = (((r : ℂ) • T.compLp f : Lp ℂ p μ) : α → ℂ) t
  rw [h1, h2, h3, Pi.smul_apply, Pi.smul_apply, h4, Complex.coe_smul, Complex.coe_smul, map_smul]

/-- Real-part continuous `ℝ`-linear operator on `MeasureTheory.Lp ℂ p μ`. -/
@[expose] noncomputable def lpRePartCLM (α : Type*) [MeasurableSpace α] (μ : Measure α)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    @ContinuousLinearMap ℝ ℝ _ _ (RingHom.id ℝ) (Lp ℂ p μ) _ _ (Lp ℂ p μ) _ _
      NormedSpace.complexToReal.toModule NormedSpace.complexToReal.toModule :=
  LinearMap.mkContinuous
    ({ toFun := fun f ↦ (Complex.ofRealCLM.comp Complex.reCLM).compLp f
       map_add' := fun f g ↦ ((Complex.ofRealCLM.comp Complex.reCLM).compLpₗ p μ).map_add f g
       map_smul' := fun r f ↦ by
         exact compLp_smul_real (Complex.ofRealCLM.comp Complex.reCLM) r f } :
      @LinearMap ℝ ℝ _ _ (RingHom.id ℝ) (Lp ℂ p μ) (Lp ℂ p μ) _ _
        NormedSpace.complexToReal.toModule NormedSpace.complexToReal.toModule)
    ‖Complex.ofRealCLM.comp Complex.reCLM‖
    ((Complex.ofRealCLM.comp Complex.reCLM).norm_compLp_le)

private lemma coeFn_lpRePartCLM {α : Type*} [MeasurableSpace α] {μ : Measure α} {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (f : Lp ℂ p μ) :
    (lpRePartCLM α μ p f : α → ℂ) =ᵐ[μ] fun x ↦ ((f x).re : ℂ) :=
  (Complex.ofRealCLM.comp Complex.reCLM).coeFn_compLp f

/-- Imaginary-part continuous `ℝ`-linear operator on `MeasureTheory.Lp ℂ p μ`. -/
@[expose] noncomputable def lpImPartCLM (α : Type*) [MeasurableSpace α] (μ : Measure α)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    @ContinuousLinearMap ℝ ℝ _ _ (RingHom.id ℝ) (Lp ℂ p μ) _ _ (Lp ℂ p μ) _ _
      NormedSpace.complexToReal.toModule NormedSpace.complexToReal.toModule :=
  LinearMap.mkContinuous
    ({ toFun := fun f ↦ (Complex.ofRealCLM.comp Complex.imCLM).compLp f
       map_add' := fun f g ↦ ((Complex.ofRealCLM.comp Complex.imCLM).compLpₗ p μ).map_add f g
       map_smul' := fun r f ↦ by
         exact compLp_smul_real (Complex.ofRealCLM.comp Complex.imCLM) r f } :
      @LinearMap ℝ ℝ _ _ (RingHom.id ℝ) (Lp ℂ p μ) (Lp ℂ p μ) _ _
        NormedSpace.complexToReal.toModule NormedSpace.complexToReal.toModule)
    ‖Complex.ofRealCLM.comp Complex.imCLM‖
    ((Complex.ofRealCLM.comp Complex.imCLM).norm_compLp_le)

private lemma coeFn_lpImPartCLM {α : Type*} [MeasurableSpace α] {μ : Measure α} {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (f : Lp ℂ p μ) :
    (lpImPartCLM α μ p f : α → ℂ) =ᵐ[μ] fun x ↦ ((f x).im : ℂ) :=
  (Complex.ofRealCLM.comp Complex.imCLM).coeFn_compLp f

/-- Pointwise lattice modulus on `MeasureTheory.Lp ℂ p μ`. -/
@[expose] noncomputable def lpModulus {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {p : ℝ≥0∞} (f : Lp ℂ p μ) : Lp ℂ p μ :=
  lipschitzWith_complexNormOfReal.compLp (by simp) f

private lemma coeFn_lpModulus {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {p : ℝ≥0∞} (f : Lp ℂ p μ) :
    (lpModulus f : α → ℂ) =ᵐ[μ] fun x ↦ (‖f x‖ : ℂ) :=
  lipschitzWith_complexNormOfReal.coeFn_compLp (by simp) f

private lemma ae_imPart_eq_zero {α : Type*} [MeasurableSpace α] {μ : Measure α} {p : ℝ≥0∞}
    [Fact (1 ≤ p)] {x : Lp ℂ p μ} (hx : lpImPartCLM α μ p x = 0) :
    ∀ᵐ t ∂μ, (x t).im = 0 := by
  have hae0 : ((lpImPartCLM α μ p x : Lp ℂ p μ) : α → ℂ) =ᵐ[μ] 0 := by
    rw [hx]
    exact Lp.coeFn_zero ℂ p μ
  filter_upwards [coeFn_lpImPartCLM x, hae0] with t ht ht0
  rw [Pi.zero_apply] at ht0
  exact Complex.ofReal_eq_zero.mp (ht.symm.trans ht0)

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {p : ℝ≥0∞}

/-- Almost-everywhere characterization of nonnegativity on `MeasureTheory.Lp ℂ p μ`. -/
theorem nonneg_iff_ae (f : Lp ℂ p μ) : 0 ≤ f ↔ ∀ᵐ x ∂μ, 0 ≤ f x :=
  (Lp.coeFn_nonneg f).symm

private lemma mem_coneSpan_of_ae_ofReal {f g : Lp ℂ p μ} {φ : ℂ → ℝ}
    (hφ : LipschitzWith 1 φ) (hφ0 : φ 0 = 0)
    (hg : (g : α → ℂ) =ᵐ[μ] fun x ↦ (φ (f x) : ℂ)) :
    g ∈ coneSpanSubmodule (Lp ℂ p μ) := by
  rw [mem_coneSpanSubmodule_iff]
  have hpos : LipschitzWith 1 (fun z : ℂ ↦ ((max (φ z) 0 : ℝ) : ℂ)) :=
    lipschitzWith_ofReal_max_zero hφ
  have hneg : LipschitzWith 1 (fun z : ℂ ↦ ((max (-φ z) 0 : ℝ) : ℂ)) :=
    lipschitzWith_ofReal_max_zero
      (by simpa [Function.comp_def] using isometry_neg.lipschitzWith.comp hφ)
  have hpos0 : ((max (φ 0) 0 : ℝ) : ℂ) = 0 := by simp [hφ0]
  have hneg0 : ((max (-φ 0) 0 : ℝ) : ℂ) = 0 := by simp [hφ0]
  let u : Lp ℂ p μ := hpos.compLp hpos0 f
  let v : Lp ℂ p μ := hneg.compLp hneg0 f
  refine ⟨u, v, ?_, ?_, ?_⟩
  · rw [← Lp.coeFn_nonneg]
    filter_upwards [hpos.coeFn_compLp hpos0 f] with t ht
    rw [Pi.zero_apply, ht]
    exact Complex.zero_le_real.mpr (le_max_right _ _)
  · rw [← Lp.coeFn_nonneg]
    filter_upwards [hneg.coeFn_compLp hneg0 f] with t ht
    rw [Pi.zero_apply, ht]
    exact Complex.zero_le_real.mpr (le_max_right _ _)
  · ext1
    filter_upwards [hg, Lp.coeFn_sub u v, hpos.coeFn_compLp hpos0 f,
      hneg.coeFn_compLp hneg0 f] with t hgt hsub hu hv
    rw [hgt, hsub, Pi.sub_apply, hu, hv, Function.comp_apply, Function.comp_apply]
    norm_cast
    cases le_total (φ (f t)) 0 <;> simp [*]

variable [Fact (1 ≤ p)]

/-- Nonnegative real scalar multiplication (via `NormedSpace.complexToReal` or `Lp.instModule`,
which agree almost everywhere) is monotone on `MeasureTheory.Lp ℂ p μ` under `ComplexOrder`. -/
noncomputable instance instPosSMulMonoRealComplex :
    @PosSMulMono ℝ (Lp ℂ p μ) NormedSpace.complexToReal.toSMul _ _ _ :=
  @PosSMulMono.mk ℝ (Lp ℂ p μ) NormedSpace.complexToReal.toSMul _ _ _ fun r hr f g hfg ↦ by
    change (r : ℂ) • f ≤ (r : ℂ) • g
    rw [← Lp.coeFn_le] at hfg ⊢
    filter_upwards [Lp.coeFn_smul (r : ℂ) f, Lp.coeFn_smul (r : ℂ) g, hfg] with t hrf hrg ht
    rw [hrf, hrg, Pi.smul_apply, Pi.smul_apply, Complex.coe_smul, Complex.coe_smul]
    exact smul_le_smul_of_nonneg_left ht hr

/-- Canonical `OrderedComplexBanachLattice` instance on `MeasureTheory.Lp ℂ p μ` (`1 ≤ p`), under
`ComplexOrder`. -/
noncomputable instance instOrderedComplexBanachLattice :
    OrderedComplexBanachLattice (Lp ℂ p μ) where
  latticeModulus := lpModulus
  rePart := lpRePartCLM α μ p
  imPart := lpImPartCLM α μ p
  latticeModulus_nonneg f := by
    rw [← Lp.coeFn_nonneg]
    filter_upwards [coeFn_lpModulus f] with t ht
    rw [Pi.zero_apply, ht]
    exact Complex.zero_le_real.mpr (norm_nonneg _)
  latticeModulus_smul c f := by
    ext1
    filter_upwards [coeFn_lpModulus (c • f), Lp.coeFn_smul c f,
      Lp.coeFn_smul (‖c‖ : ℂ) (lpModulus f), coeFn_lpModulus f] with t h1 h2 h3 h4
    change (lpModulus (c • f) : α → ℂ) t = (((‖c‖ : ℂ) • lpModulus f : Lp ℂ p μ) : α → ℂ) t
    rw [h1, h2, h3, Pi.smul_apply, Pi.smul_apply, h4]
    simp [smul_eq_mul]
  latticeModulus_add_le f g := by
    rw [← Lp.coeFn_le]
    filter_upwards [coeFn_lpModulus (f + g), Lp.coeFn_add f g,
      Lp.coeFn_add (lpModulus f) (lpModulus g), coeFn_lpModulus f,
      coeFn_lpModulus g] with t h1 h2 h3 h4 h5
    rw [h1, h2, h3, Pi.add_apply, Pi.add_apply, h4, h5, ← Complex.ofReal_add,
      Complex.real_le_real]
    exact norm_add_le (f t) (g t)
  rePart_add_I_smul_imPart f := by
    ext1
    filter_upwards [Lp.coeFn_add (lpRePartCLM α μ p f) (Complex.I • lpImPartCLM α μ p f),
      coeFn_lpRePartCLM f, Lp.coeFn_smul Complex.I (lpImPartCLM α μ p f),
      coeFn_lpImPartCLM f] with t h1 h2 h3 h4
    rw [h1, Pi.add_apply, h2, h3, Pi.smul_apply, h4]
    simp [smul_eq_mul, mul_comm Complex.I]
  rePart_of_nonneg f hf := by
    ext1
    rw [← Lp.coeFn_nonneg] at hf
    filter_upwards [coeFn_lpRePartCLM f, hf] with t ht hft
    rw [ht]
    exact OrderedComplexBanachLattice.rePart_of_nonneg hft
  imPart_of_nonneg f hf := by
    ext1
    rw [← Lp.coeFn_nonneg] at hf
    filter_upwards [coeFn_lpImPartCLM f, hf, Lp.coeFn_zero ℂ p μ] with t ht hft h0
    rw [ht, h0]
    exact OrderedComplexBanachLattice.imPart_of_nonneg hft
  rePart_I_smul_of_nonneg f hf := by
    ext1
    rw [← Lp.coeFn_nonneg] at hf
    filter_upwards [coeFn_lpRePartCLM (Complex.I • f), Lp.coeFn_smul Complex.I f, hf,
      Lp.coeFn_zero ℂ p μ] with t ht hs hft h0
    rw [ht, hs, Pi.smul_apply, h0]
    exact OrderedComplexBanachLattice.rePart_I_smul_of_nonneg hft
  rePart_mem_coneSpan f := by
    exact mem_coneSpan_of_ae_ofReal lipschitzWith_re Complex.zero_re (coeFn_lpRePartCLM f)
  imPart_mem_coneSpan f := by
    exact mem_coneSpan_of_ae_ofReal lipschitzWith_im Complex.zero_im (coeFn_lpImPartCLM f)
  le_latticeModulus_of_imPart_eq_zero x hx := by
    rw [← Lp.coeFn_le]
    filter_upwards [ae_imPart_eq_zero hx, coeFn_lpModulus x] with t hxim hmod
    rw [hmod]
    exact OrderedComplexBanachLattice.le_latticeModulus_of_imPart_eq_zero (by simp [hxim])
  latticeModulus_le_of_imPart_eq_zero x u hx hu hxu hnxu := by
    rw [← Lp.coeFn_le]
    rw [← Lp.coeFn_nonneg] at hu
    rw [← Lp.coeFn_le] at hxu hnxu
    filter_upwards [ae_imPart_eq_zero hx, hu, hxu, hnxu, Lp.coeFn_neg x,
      coeFn_lpModulus x] with t hxim hut hxt hnxt hneg hmod
    rw [hmod]
    rw [Pi.neg_apply] at hneg
    rw [Pi.zero_apply] at hut
    exact OrderedComplexBanachLattice.latticeModulus_le_of_imPart_eq_zero (by simp [hxim]) hut hxt
      (hneg ▸ hnxt)
  rePart_le_latticeModulus f := by
    rw [← Lp.coeFn_le]
    filter_upwards [coeFn_lpRePartCLM f, coeFn_lpModulus f] with t hre hmod
    rw [hre, hmod]
    exact OrderedComplexBanachLattice.rePart_le_latticeModulus (f t)
  norm_latticeModulus f := by
    refine le_antisymm (Lp.norm_le_norm_of_ae_le ?_) (Lp.norm_le_norm_of_ae_le ?_)
    · filter_upwards [coeFn_lpModulus f] with t ht
      rw [ht, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)]
    · filter_upwards [coeFn_lpModulus f] with t ht
      rw [ht, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)]
  norm_mono_of_nonneg u v hu huv := by
    refine Lp.norm_le_norm_of_ae_le ?_
    rw [← Lp.coeFn_nonneg] at hu
    rw [← Lp.coeFn_le] at huv
    filter_upwards [hu, huv] with t hut huvt
    exact OrderedComplexBanachLattice.norm_mono_of_nonneg hut huvt

/-- Almost-everywhere characterization of `latticeModulus` on `MeasureTheory.Lp ℂ p μ`. -/
@[simp]
theorem coeFn_latticeModulus (f : Lp ℂ p μ) :
    ⇑(OrderedComplexBanachLattice.latticeModulus f) =ᵐ[μ] fun x ↦ (‖f x‖ : ℂ) :=
  coeFn_lpModulus f

/-- Almost-everywhere characterization of `rePart` on `MeasureTheory.Lp ℂ p μ`. -/
@[simp]
theorem coeFn_rePart (f : Lp ℂ p μ) :
    ⇑(OrderedComplexBanachLattice.rePart f) =ᵐ[μ] fun x ↦ ((f x).re : ℂ) :=
  coeFn_lpRePartCLM f

/-- Almost-everywhere characterization of `imPart` on `MeasureTheory.Lp ℂ p μ`. -/
@[simp]
theorem coeFn_imPart (f : Lp ℂ p μ) :
    ⇑(OrderedComplexBanachLattice.imPart f) =ᵐ[μ] fun x ↦ ((f x).im : ℂ) :=
  coeFn_lpImPartCLM f

end ComplexLp

end PaperLib.MeasureTheory.Lp

namespace PaperLib.OrderedComplexBanachLattice

section LpEquiv

/-- Canonical isometric `ℝ`-linear equivalence between `MeasureTheory.Lp ℝ p μ` and
`realPart (MeasureTheory.Lp ℂ p μ)`. -/
@[expose] noncomputable def lpRealPartLinearIsometryEquiv {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    MeasureTheory.Lp ℝ p μ ≃ₗᵢ[ℝ] realPart (MeasureTheory.Lp ℂ p μ) where
  toFun f := ⟨Complex.ofRealCLM.compLp f, by
    rw [mem_realPart_iff]
    ext1
    filter_upwards [PaperLib.MeasureTheory.Lp.coeFn_imPart (Complex.ofRealCLM.compLp f),
      Complex.ofRealCLM.coeFn_compLp f, MeasureTheory.Lp.coeFn_zero ℂ p μ] with x h1 h2 h3
    rw [h1, h2, h3]
    simp⟩
  invFun g := Complex.reCLM.compLp g.1
  map_add' f₁ f₂ := Subtype.ext ((Complex.ofRealCLM.compLpₗ p μ).map_add f₁ f₂)
  map_smul' c f := Subtype.ext <| by
    ext1
    filter_upwards [Complex.ofRealCLM.coeFn_compLp (c • f),
      MeasureTheory.Lp.coeFn_smul c f,
      MeasureTheory.Lp.coeFn_smul (c : ℂ) (Complex.ofRealCLM.compLp f),
      Complex.ofRealCLM.coeFn_compLp f] with x h1 h2 h3 h4
    change (Complex.ofRealCLM.compLp (c • f) : α → ℂ) x =
      (((c : ℂ) • Complex.ofRealCLM.compLp f : MeasureTheory.Lp ℂ p μ) : α → ℂ) x
    rw [h1, h2, h3, Pi.smul_apply, Pi.smul_apply, h4]
    simp [smul_eq_mul]
  left_inv f := by
    ext1
    filter_upwards [Complex.reCLM.coeFn_compLp (Complex.ofRealCLM.compLp f),
      Complex.ofRealCLM.coeFn_compLp f] with x h1 h2
    rw [h1, h2]
    simp
  right_inv g := by
    apply Subtype.ext
    ext1
    have him : imPart g.1 = 0 := mem_realPart_iff.mp g.2
    have hae0 : ((imPart g.1 : MeasureTheory.Lp ℂ p μ) : α → ℂ) =ᵐ[μ] 0 := by
      rw [him]
      exact MeasureTheory.Lp.coeFn_zero ℂ p μ
    filter_upwards [Complex.ofRealCLM.coeFn_compLp (Complex.reCLM.compLp g.1),
      Complex.reCLM.coeFn_compLp g.1,
      PaperLib.MeasureTheory.Lp.coeFn_imPart g.1, hae0] with x h1 h2 h3 h4
    rw [h1, h2]
    rw [Pi.zero_apply] at h4
    have himx : (g.1 x).im = 0 := Complex.ofReal_eq_zero.mp (h3.symm.trans h4)
    simp [Complex.ext_iff, himx]
  norm_map' f := by
    change ‖Complex.ofRealCLM.compLp f‖ = ‖f‖
    refine le_antisymm
      (MeasureTheory.Lp.norm_le_norm_of_ae_le ?_)
      (MeasureTheory.Lp.norm_le_norm_of_ae_le ?_)
    · filter_upwards [Complex.ofRealCLM.coeFn_compLp f] with x hx
      rw [hx]
      simp
    · filter_upwards [Complex.ofRealCLM.coeFn_compLp f] with x hx
      rw [hx]
      simp

/-- Forward evaluation formula for `lpRealPartLinearIsometryEquiv`. -/
@[simp]
theorem lpRealPartLinearIsometryEquiv_apply {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (p : ℝ≥0∞) [Fact (1 ≤ p)] (f : MeasureTheory.Lp ℝ p μ) :
    (lpRealPartLinearIsometryEquiv μ p f : MeasureTheory.Lp ℂ p μ) =
      Complex.ofRealCLM.compLp f := rfl

/-- Inverse evaluation formula for `lpRealPartLinearIsometryEquiv`. -/
@[simp]
theorem lpRealPartLinearIsometryEquiv_symm_apply {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (p : ℝ≥0∞) [Fact (1 ≤ p)] (g : realPart (MeasureTheory.Lp ℂ p μ)) :
    (lpRealPartLinearIsometryEquiv μ p).symm g = Complex.reCLM.compLp g.1 := rfl

end LpEquiv

end PaperLib.OrderedComplexBanachLattice

/-! ### Coordinatewise Order and `OrderedComplexBanachLattice` on `lp (fun _ : ι ↦ ℂ) p` -/

namespace PaperLib.lp

section Order

variable {ι : Type*} {E : ι → Type*} {p : ℝ≥0∞} [∀ i, NormedAddCommGroup (E i)]

/-- Coordinatewise `OrderClosedTopology` on `lp E p` (`1 ≤ p`), deduced from continuity of each
coordinate evaluation. -/
instance instOrderClosedTopology [Fact (1 ≤ p)] [∀ i, PartialOrder (E i)]
    [∀ i, OrderClosedTopology (E i)] : OrderClosedTopology (lp E p) where
  isClosed_le' := by
    have heq : {q : lp E p × lp E p | q.1 ≤ q.2} =
        ⋂ i : ι, (fun q : lp E p × lp E p ↦ (q.1 i, q.2 i)) ⁻¹'
          {r : E i × E i | r.1 ≤ r.2} := by
      ext ⟨f, g⟩
      simp [lp.le_def]
    rw [heq]
    refine isClosed_iInter fun i ↦ isClosed_le_prod.preimage ?_
    exact ((lp.lipschitzWith_one_eval p i).continuous.comp continuous_fst).prodMk
      ((lp.lipschitzWith_one_eval p i).continuous.comp continuous_snd)

end Order

section ComplexSequence

variable {ι : Type*} {p : ℝ≥0∞}

/-- Coordinatewise real parts preserve `Memℓp`. -/
lemma memℓp_rePart (f : lp (fun _ : ι ↦ ℂ) p) :
    Memℓp (fun i ↦ ((f i).re : ℂ)) p :=
  (lp.memℓp f).mono' fun i ↦ by
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact Complex.abs_re_le_norm (f i)

/-- Coordinatewise imaginary parts preserve `Memℓp`. -/
lemma memℓp_imPart (f : lp (fun _ : ι ↦ ℂ) p) :
    Memℓp (fun i ↦ ((f i).im : ℂ)) p :=
  (lp.memℓp f).mono' fun i ↦ by
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact Complex.abs_im_le_norm (f i)

/-- Coordinatewise lattice modulus on `lp (fun _ : ι ↦ ℂ) p`. -/
@[expose] noncomputable def lpSeqModulus (f : lp (fun _ : ι ↦ ℂ) p) :
    lp (fun _ : ι ↦ ℂ) p :=
  ⟨fun i ↦ (‖f i‖ : ℂ), (lp.memℓp f).mono' fun i ↦ by
    rw [Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)]⟩

private lemma lpSeq_mem_coneSpan_of_coord {f g : lp (fun _ : ι ↦ ℂ) p} {φ : ℂ → ℝ}
    (hφ : ∀ z, |φ z| ≤ ‖z‖) (hg : ∀ i, g i = (φ (f i) : ℂ)) :
    g ∈ coneSpanSubmodule (lp (fun _ : ι ↦ ℂ) p) := by
  rw [mem_coneSpanSubmodule_iff]
  let u : lp (fun _ : ι ↦ ℂ) p :=
    ⟨fun i ↦ ((max (φ (f i)) 0 : ℝ) : ℂ), (lp.memℓp f).mono' fun i ↦ by
      rw [Complex.norm_real, Real.norm_eq_abs]
      have h1 : |max (φ (f i)) 0| ≤ |φ (f i)| := by
        cases le_total (φ (f i)) 0 <;> simp [*]
      exact h1.trans (hφ (f i))⟩
  let v : lp (fun _ : ι ↦ ℂ) p :=
    ⟨fun i ↦ ((max (-φ (f i)) 0 : ℝ) : ℂ), (lp.memℓp f).mono' fun i ↦ by
      rw [Complex.norm_real, Real.norm_eq_abs]
      have h1 : |max (-φ (f i)) 0| ≤ |φ (f i)| := by
        cases le_total (φ (f i)) 0 <;> simp [*]
      exact h1.trans (hφ (f i))⟩
  refine ⟨u, v, fun i ↦ Complex.zero_le_real.mpr (le_max_right _ _),
    fun i ↦ Complex.zero_le_real.mpr (le_max_right _ _), lp.ext <| funext fun i ↦ ?_⟩
  change g i = ((max (φ (f i)) 0 : ℝ) : ℂ) - ((max (-φ (f i)) 0 : ℝ) : ℂ)
  rw [hg i]
  norm_cast
  cases le_total (φ (f i)) 0 <;> simp [*]

variable [Fact (1 ≤ p)]

variable (ι p) in
/-- Coordinatewise real-part continuous `ℝ`-linear operator on `lp (fun _ : ι ↦ ℂ) p`. -/
@[expose] noncomputable def lpSeqRePartCLM :
    @ContinuousLinearMap ℝ ℝ _ _ (RingHom.id ℝ) (lp (fun _ : ι ↦ ℂ) p) _ _
      (lp (fun _ : ι ↦ ℂ) p) _ _ NormedSpace.complexToReal.toModule
      NormedSpace.complexToReal.toModule :=
  LinearMap.mkContinuous
    ({ toFun := fun f ↦ ⟨fun i ↦ ((f i).re : ℂ), memℓp_rePart f⟩
       map_add' := fun f g ↦ lp.ext <| funext fun i ↦ by
         change (((f + g) i).re : ℂ) = ((f i).re : ℂ) + ((g i).re : ℂ)
         simp
       map_smul' := fun r f ↦ lp.ext <| funext fun i ↦ by
         change (((r : ℂ) * f i).re : ℂ) = (r : ℂ) * ((f i).re : ℂ)
         simp } :
      @LinearMap ℝ ℝ _ _ (RingHom.id ℝ) (lp (fun _ : ι ↦ ℂ) p) (lp (fun _ : ι ↦ ℂ) p) _ _
        NormedSpace.complexToReal.toModule NormedSpace.complexToReal.toModule)
    1 fun f ↦ by
      rw [one_mul]
      refine lp.norm_mono (zero_lt_one.trans_le Fact.out).ne' fun i ↦ ?_
      change ‖((f i).re : ℂ)‖ ≤ ‖f i‖
      rw [Complex.norm_real, Real.norm_eq_abs]
      exact Complex.abs_re_le_norm (f i)

variable (ι p) in
/-- Coordinatewise imaginary-part continuous `ℝ`-linear operator on `lp (fun _ : ι ↦ ℂ) p`. -/
@[expose] noncomputable def lpSeqImPartCLM :
    @ContinuousLinearMap ℝ ℝ _ _ (RingHom.id ℝ) (lp (fun _ : ι ↦ ℂ) p) _ _
      (lp (fun _ : ι ↦ ℂ) p) _ _ NormedSpace.complexToReal.toModule
      NormedSpace.complexToReal.toModule :=
  LinearMap.mkContinuous
    ({ toFun := fun f ↦ ⟨fun i ↦ ((f i).im : ℂ), memℓp_imPart f⟩
       map_add' := fun f g ↦ lp.ext <| funext fun i ↦ by
         change (((f + g) i).im : ℂ) = ((f i).im : ℂ) + ((g i).im : ℂ)
         simp
       map_smul' := fun r f ↦ lp.ext <| funext fun i ↦ by
         change (((r : ℂ) * f i).im : ℂ) = (r : ℂ) * ((f i).im : ℂ)
         simp } :
      @LinearMap ℝ ℝ _ _ (RingHom.id ℝ) (lp (fun _ : ι ↦ ℂ) p) (lp (fun _ : ι ↦ ℂ) p) _ _
        NormedSpace.complexToReal.toModule NormedSpace.complexToReal.toModule)
    1 fun f ↦ by
      rw [one_mul]
      refine lp.norm_mono (zero_lt_one.trans_le Fact.out).ne' fun i ↦ ?_
      change ‖((f i).im : ℂ)‖ ≤ ‖f i‖
      rw [Complex.norm_real, Real.norm_eq_abs]
      exact Complex.abs_im_le_norm (f i)

/-- Nonnegative real scalar multiplication (via `NormedSpace.complexToReal`) is monotone on
`lp (fun _ : ι ↦ ℂ) p` under `ComplexOrder`. -/
noncomputable instance instPosSMulMonoRealComplexSeq :
    @PosSMulMono ℝ (lp (fun _ : ι ↦ ℂ) p) NormedSpace.complexToReal.toSMul _ _ _ :=
  @PosSMulMono.mk ℝ (lp (fun _ : ι ↦ ℂ) p) NormedSpace.complexToReal.toSMul _ _ _
    fun r hr f g hfg i ↦ by
      change (r : ℂ) * f i ≤ (r : ℂ) * g i
      rw [← Complex.real_smul, ← Complex.real_smul]
      exact smul_le_smul_of_nonneg_left (hfg i) hr

/-- Canonical `OrderedComplexBanachLattice` instance on the complex sequence space
`lp (fun _ : ι ↦ ℂ) p` (`1 ≤ p`) under `ComplexOrder`. -/
noncomputable instance instOrderedComplexBanachLattice :
    OrderedComplexBanachLattice (lp (fun _ : ι ↦ ℂ) p) where
  latticeModulus := lpSeqModulus
  rePart := lpSeqRePartCLM ι p
  imPart := lpSeqImPartCLM ι p
  latticeModulus_nonneg f i := Complex.zero_le_real.mpr (norm_nonneg (f i))
  latticeModulus_smul c f := lp.ext <| funext fun i ↦ by
    change (‖c • f i‖ : ℂ) = (‖c‖ : ℂ) * (‖f i‖ : ℂ)
    simp [smul_eq_mul]
  latticeModulus_add_le f g i := by
    change (‖f i + g i‖ : ℂ) ≤ (‖f i‖ : ℂ) + (‖g i‖ : ℂ)
    simpa only [← Complex.ofReal_add, Complex.real_le_real] using norm_add_le (f i) (g i)
  rePart_add_I_smul_imPart f := lp.ext <| funext fun i ↦ by
    change ((f i).re : ℂ) + Complex.I • ((f i).im : ℂ) = f i
    simp [smul_eq_mul, mul_comm Complex.I]
  rePart_of_nonneg f hf := lp.ext <| funext fun i ↦
    OrderedComplexBanachLattice.rePart_of_nonneg (hf i)
  imPart_of_nonneg f hf := lp.ext <| funext fun i ↦
    OrderedComplexBanachLattice.imPart_of_nonneg (hf i)
  rePart_I_smul_of_nonneg f hf := lp.ext <| funext fun i ↦
    OrderedComplexBanachLattice.rePart_I_smul_of_nonneg (hf i)
  rePart_mem_coneSpan f := by
    exact lpSeq_mem_coneSpan_of_coord Complex.abs_re_le_norm fun _ ↦ rfl
  imPart_mem_coneSpan f := by
    exact lpSeq_mem_coneSpan_of_coord Complex.abs_im_le_norm fun _ ↦ rfl
  le_latticeModulus_of_imPart_eq_zero x hx i := by
    have hxi : OrderedComplexBanachLattice.imPart (x i) = 0 := congrArg (fun g ↦ g i) hx
    exact OrderedComplexBanachLattice.le_latticeModulus_of_imPart_eq_zero hxi
  latticeModulus_le_of_imPart_eq_zero x u hx hu hxu hnxu i := by
    have hxi : OrderedComplexBanachLattice.imPart (x i) = 0 := congrArg (fun g ↦ g i) hx
    exact OrderedComplexBanachLattice.latticeModulus_le_of_imPart_eq_zero hxi (hu i) (hxu i)
      (hnxu i)
  rePart_le_latticeModulus h i := OrderedComplexBanachLattice.rePart_le_latticeModulus (h i)
  norm_latticeModulus h := by
    have hp0 : p ≠ 0 := (zero_lt_one.trans_le Fact.out).ne'
    refine le_antisymm (lp.norm_mono hp0 fun i ↦ ?_) (lp.norm_mono hp0 fun i ↦ ?_)
    · change ‖(‖h i‖ : ℂ)‖ ≤ ‖h i‖
      rw [Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)]
    · change ‖h i‖ ≤ ‖(‖h i‖ : ℂ)‖
      rw [Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)]
  norm_mono_of_nonneg u v hu huv := by
    have hp0 : p ≠ 0 := (zero_lt_one.trans_le Fact.out).ne'
    exact lp.norm_mono hp0 fun i ↦ OrderedComplexBanachLattice.norm_mono_of_nonneg (hu i) (huv i)

/-- Coordinatewise formula for `latticeModulus` on `lp (fun _ : ι ↦ ℂ) p`. -/
@[simp]
theorem latticeModulus_apply (f : lp (fun _ : ι ↦ ℂ) p) (i : ι) :
    OrderedComplexBanachLattice.latticeModulus f i = (‖f i‖ : ℂ) := rfl

/-- Coordinatewise formula for `rePart` on `lp (fun _ : ι ↦ ℂ) p`. -/
@[simp]
theorem rePart_apply (f : lp (fun _ : ι ↦ ℂ) p) (i : ι) :
    OrderedComplexBanachLattice.rePart f i = ((f i).re : ℂ) := rfl

/-- Coordinatewise formula for `imPart` on `lp (fun _ : ι ↦ ℂ) p`. -/
@[simp]
theorem imPart_apply (f : lp (fun _ : ι ↦ ℂ) p) (i : ι) :
    OrderedComplexBanachLattice.imPart f i = ((f i).im : ℂ) := rfl

end ComplexSequence

end PaperLib.lp

end
