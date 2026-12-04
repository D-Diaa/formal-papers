module

public import Mathlib.MeasureTheory.Measure.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import TauCeti.Analysis.Sobolev.Wkp.Restriction
public import TauCeti.Analysis.Sobolev.Wkp.SmoothMultiplication
public import TauCeti.Analysis.Sobolev.Wkp.Zero
import Mathlib.Analysis.Normed.Lp.SmoothApprox
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Sobolev.W1p.Interval.Density
import TauCeti.Analysis.Sobolev.W1p.VanishingBoundary
import TauCeti.Analysis.Sobolev.WeakDeriv.Interval
import TauCeti.Analysis.Sobolev.Wkp.Classical
import TauCeti.Analysis.Sobolev.Wkp.Density
import TauCeti.Analysis.Sobolev.Wkp.LineDeriv
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Primitive

/-!
# Smooth boundary-vanishing multipliers in `W^{k,p}_0(Ω)`

This module establishes division and density properties for smooth multipliers `w` belonging to
the zero-boundary Sobolev space `W^{k,p}_0(Ω)` and strictly positive on an open domain `Ω`.

1. **Compactly supported division
   (`TauCeti.Wkp.exists_contDiff_hasCompactSupport_mul_eq_testFunction`)**:
   If `w` is smooth on an open set `U` containing `Ω` and strictly positive on `Ω`, then every
   test function `φ ∈ C_c^∞(Ω)` factors as `φ = w ψ` for some test function `ψ ∈ C_c^∞(Ω)`.
2. **Invariance of `W^{k,p}_0(Ω)`
   (`TauCeti.Wkp.contDiffOnSMulL_mem_wkp0Submodule_of_mem_closure_contDiffOn`)**:
   If `Ω` has compact closure contained in `U`, `w` is smooth on `U`, and `w` represents an
   element of `W^{k,p}_0(Ω)`, then smooth multiplication `u ↦ w u` maps the `W^{k,p}(Ω)`-closure
   of elements with smooth representatives on `U` into `W^{k,p}_0(Ω)`. In particular, this holds
   for all restrictions of whole-space Sobolev functions
   (`TauCeti.Wkp.contDiffOnSMulL_mem_wkp0Submodule_of_restrictL`) and for all elements of
   `W^{k,p}(a, b)` when `1 ≤ p < ∞` (`TauCeti.Wkp.contDiffOnSMulL_mem_wkp0Submodule_Ioo`).
3. **Dense range after multiplication
   (`TauCeti.Wkp.denseRange_contDiffOnSMulL_of_mem_wkp0Submodule`,
   `TauCeti.Wkp.denseRange_contDiffOnSMulL_Ioo`)**:
   If `N : Θ → W^{k,p}(Ω)` has dense range and `w > 0` on `Ω` with
   `w ∈ C^∞(U) ∩ W^{k,p}_0(Ω)`, then `{w N(θ) : θ ∈ Θ}` is contained in `W^{k,p}_0(Ω)` and is
   dense in `W^{k,p}_0(Ω)`.
4. **Non-vacuity and sharpness on `(0, 1)`**:
   On `Ω = (0, 1) ⊆ ℝ` (`k = 1`, `p = 2`), `w(x) = x(1 - x)` satisfies all hypotheses
   (`TauCeti.Wkp.exists_mem_wkp0Submodule_mul_one_sub_Ioo`), whereas for `w = 0` the image of
   multiplication is `{0}` and fails to be dense in `W^{1,2}_0(0, 1)`
   (`TauCeti.Wkp.not_wkp0Submodule_subset_closure_range_contDiffOnSMulL_zero_Ioo`).

All theorems are proved under standard Lean axioms.

## Main declarations

* `TauCeti.Wkp.exists_contDiff_hasCompactSupport_mul_eq_testFunction`
* `TauCeti.Wkp.contDiffOnSMulL_mem_wkp0Submodule_of_mem_closure_contDiffOn`
* `TauCeti.Wkp.contDiffOnSMulL_mem_wkp0Submodule_of_restrictL`
* `TauCeti.Wkp.dense_contDiff_representatives_Ioo`
* `TauCeti.Wkp.contDiffOnSMulL_mem_wkp0Submodule_Ioo`
* `TauCeti.Wkp.denseRange_contDiffOnSMulL_of_mem_wkp0Submodule`
* `TauCeti.Wkp.denseRange_contDiffOnSMulL_Ioo`
* `TauCeti.Wkp.exists_mem_wkp0Submodule_mul_one_sub_Ioo`
* `TauCeti.Wkp.not_wkp0Submodule_subset_closure_range_contDiffOnSMulL_zero_Ioo`

## Source correspondence

* `lem:smooth-boundary-multiplier-division`:
  `TauCeti.Wkp.exists_contDiff_hasCompactSupport_mul_eq_testFunction`
* `thm:smooth-boundary-multiplier-invariance`:
  `TauCeti.Wkp.contDiffOnSMulL_mem_wkp0Submodule_of_mem_closure_contDiffOn`
* `cor:smooth-boundary-multiplier-restrict`:
  `TauCeti.Wkp.contDiffOnSMulL_mem_wkp0Submodule_of_restrictL`
* `lem:wkp-interval-smooth-density`:
  `TauCeti.Wkp.dense_contDiff_representatives_Ioo`
* `cor:smooth-boundary-multiplier-interval`:
  `TauCeti.Wkp.contDiffOnSMulL_mem_wkp0Submodule_Ioo`
* `thm:smooth-boundary-multiplier-dense-range`:
  `TauCeti.Wkp.denseRange_contDiffOnSMulL_of_mem_wkp0Submodule`
* `cor:smooth-boundary-multiplier-dense-range-interval`:
  `TauCeti.Wkp.denseRange_contDiffOnSMulL_Ioo`
* `prop:smooth-boundary-multiplier-nonvacuity`:
  `TauCeti.Wkp.exists_mem_wkp0Submodule_mul_one_sub_Ioo`
* `prop:smooth-boundary-multiplier-sharpness`:
  `TauCeti.Wkp.not_wkp0Submodule_subset_closure_range_contDiffOnSMulL_zero_Ioo`
-/

public section

noncomputable section

open Filter MeasureTheory Set TopologicalSpace
open scoped ContDiff Distributions ENNReal InnerProductSpace Topology

namespace TauCeti.Wkp

section Division

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Division of test functions by a smooth positive multiplier.** If `w` is smooth on an open
set `U` containing `Ω` and strictly positive on `Ω`, then every test function `φ ∈ C_c^∞(Ω)` can
be written as `φ = w ψ` for a test function `ψ ∈ C_c^∞(Ω)`. -/
theorem exists_contDiff_hasCompactSupport_mul_eq_testFunction
    {Omega : Opens E} {U : Set E} (hU : IsOpen U) (hΩU : (Omega : Set E) ⊆ U)
    {w : E → ℝ} (hw : ContDiffOn ℝ ∞ w U) (hw_pos : ∀ x ∈ (Omega : Set E), 0 < w x)
    (φ : 𝓓(Omega, ℝ)) :
    ∃ ψ : 𝓓(Omega, ℝ), ∀ x : E, w x * (ψ : E → ℝ) x = (φ : E → ℝ) x := by
  obtain ⟨χ, hχ, -, hχ_one, hχ_cpt, hχ_ts⟩ :=
    φ.hasCompactSupport.exists_contDiff_cutoff Omega.isOpen φ.tsupport_subset
  let V : Set E := U ∩ w ⁻¹' {y : ℝ | y ≠ 0}
  have hV : IsOpen V := hw.continuousOn.isOpen_inter_preimage hU isOpen_ne
  have hχV : tsupport χ ⊆ V := fun x hx ↦
    ⟨hΩU (hχ_ts hx), (hw_pos x (hχ_ts hx)).ne'⟩
  have hinv : ContDiffOn ℝ ∞ (fun x ↦ (φ : E → ℝ) x / w x) V := by
    simp_rw [div_eq_mul_inv]
    exact φ.contDiff.contDiffOn.mul ((hw.mono inter_subset_left).inv fun _ hx ↦ hx.2)
  have hψ_smooth : ContDiff ℝ ∞ (fun x ↦ χ x * ((φ : E → ℝ) x / w x)) := by
    simpa only [smul_eq_mul] using
      hinv.contDiff_smul_of_tsupport_subset hV hχ.contDiffOn hχV
  have hψ_cpt : HasCompactSupport (fun x ↦ χ x * ((φ : E → ℝ) x / w x)) :=
    hχ_cpt.mul_right
  have hψ_ts : tsupport (fun x ↦ χ x * ((φ : E → ℝ) x / w x)) ⊆ Omega :=
    tsupport_mul_subset_left.trans hχ_ts
  refine ⟨⟨fun x ↦ χ x * ((φ : E → ℝ) x / w x), hψ_smooth, hψ_cpt, hψ_ts⟩, fun x ↦ ?_⟩
  change w x * (χ x * ((φ : E → ℝ) x / w x)) = (φ : E → ℝ) x
  by_cases hx : x ∈ tsupport (φ : E → ℝ)
  · have hχx : χ x = 1 := interior_subset (hχ_one hx)
    have hwx : w x ≠ 0 := (hw_pos x (φ.tsupport_subset hx)).ne'
    rw [hχx, one_mul]
    exact mul_div_cancel₀ _ hwx
  · have hφx : (φ : E → ℝ) x = 0 := image_eq_zero_of_notMem_tsupport hx
    rw [hφx, zero_div, mul_zero, mul_zero]

end Division

section Invariance

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E] {mu : Measure E} [mu.IsAddHaarMeasure]
  {Omega : Opens E} {p : ENNReal} [Fact (1 ≤ p)]

/-- Multiplying a test function `φ ∈ C_c^∞(Ω)` by a function `f` smooth on an open set `U`
containing `closure Ω` yields a test function in `C_c^∞(Ω)` whose `W^{k,p}` image agrees with
`contDiffOnSMulL`. -/
private theorem contDiffOnSMulL_ofTestFunctionₗ_mem_wkp0Submodule
    {U : Set E} (hU : IsOpen U) (hΩ : IsCompact (closure (Omega : Set E)))
    (hΩU : closure (Omega : Set E) ⊆ U) (k : ℕ) {f : E → ℝ} (hf : ContDiffOn ℝ ∞ f U)
    (φ : 𝓓(Omega, ℝ)) :
    contDiffOnSMulL hU.uniqueDiffOn hΩ hΩU k hf (ofTestFunctionₗ (mu := mu) (p := p) k φ) ∈
      wkp0Submodule mu Omega p k := by
  have hφU : tsupport (φ : E → ℝ) ⊆ U := φ.tsupport_subset.trans (subset_closure.trans hΩU)
  have hψ_smooth : ContDiff ℝ ∞ (fun x ↦ (φ : E → ℝ) x * f x) := by
    simpa only [smul_eq_mul] using
      hf.contDiff_smul_of_tsupport_subset hU φ.contDiff.contDiffOn hφU
  let ψ : 𝓓(Omega, ℝ) :=
    ⟨fun x ↦ (φ : E → ℝ) x * f x, hψ_smooth, φ.hasCompactSupport.mul_right,
      tsupport_mul_subset_left.trans φ.tsupport_subset⟩
  have heq :
      contDiffOnSMulL hU.uniqueDiffOn hΩ hΩU k hf (ofTestFunctionₗ (mu := mu) (p := p) k φ) =
        ofTestFunctionₗ (mu := mu) (p := p) k ψ := by
    symm
    rw [eq_contDiffOnSMulL_iff, value_ofTestFunctionₗ, value_ofTestFunctionₗ]
    filter_upwards [testFunctionLp_apply_ae (mu := mu) p ψ,
      testFunctionLp_apply_ae (mu := mu) p φ] with x hψx hφx
    rw [hψx, hφx]
    simp [ψ, mul_comm]
  rw [heq]
  exact ofTestFunctionₗ_mem_wkp0Submodule k ψ

/-- **Invariance of `W^{k,p}_0(Ω)` under smooth zero-boundary multipliers.** Let `Ω` have compact
closure contained in an open set `U`, and let `w` be smooth on `U` and represent an element of
`W^{k,p}_0(Ω)`. Then `contDiffOnSMulL` maps every element in the `W^{k,p}(Ω)`-closure of
smooth-on-`U` representatives into `W^{k,p}_0(Ω)`. -/
theorem contDiffOnSMulL_mem_wkp0Submodule_of_mem_closure_contDiffOn
    {U : Set E} (hU : IsOpen U) (hΩ : IsCompact (closure (Omega : Set E)))
    (hΩU : closure (Omega : Set E) ⊆ U) (k : ℕ) {w : E → ℝ} (hw : ContDiffOn ℝ ∞ w U)
    {wΩ : Wkp mu Omega p k} (hwΩ_mem : wΩ ∈ wkp0Submodule mu Omega p k)
    (hwΩ_ae : (value k wΩ : E → ℝ) =ᵐ[mu.restrict Omega] w)
    {u : Wkp mu Omega p k}
    (hu : u ∈ closure {v : Wkp mu Omega p k |
      ∃ f : E → ℝ, ContDiffOn ℝ ∞ f U ∧ (value k v : E → ℝ) =ᵐ[mu.restrict Omega] f}) :
    contDiffOnSMulL hU.uniqueDiffOn hΩ hΩU k hw u ∈ wkp0Submodule mu Omega p k := by
  let L := contDiffOnSMulL (mu := mu) (p := p) hU.uniqueDiffOn hΩ hΩU k hw
  have hS : {v : Wkp mu Omega p k |
      ∃ f : E → ℝ, ContDiffOn ℝ ∞ f U ∧ (value k v : E → ℝ) =ᵐ[mu.restrict Omega] f} ⊆
      L ⁻¹' (wkp0Submodule mu Omega p k : Set (Wkp mu Omega p k)) := by
    rintro v ⟨f, hf, hvf⟩
    change contDiffOnSMulL hU.uniqueDiffOn hΩ hΩU k hw v ∈ wkp0Submodule mu Omega p k
    have hcomm :
        contDiffOnSMulL hU.uniqueDiffOn hΩ hΩU k hw v =
          contDiffOnSMulL hU.uniqueDiffOn hΩ hΩU k hf wΩ := by
      rw [eq_contDiffOnSMulL_iff hU.uniqueDiffOn hΩ hΩU k hf]
      filter_upwards [value_contDiffOnSMulL_ae hU.uniqueDiffOn hΩ hΩU k hw v, hwΩ_ae, hvf]
        with x hx hwx hvx
      exact hx.trans (by rw [hwx, hvx, mul_comm])
    rw [hcomm]
    have hwΩ_cl : wΩ ∈ closure (Set.range (ofTestFunctionₗ (mu := mu) (p := p) k)) := by
      rwa [← coe_wkp0Submodule k]
    let Lf := contDiffOnSMulL (mu := mu) (p := p) hU.uniqueDiffOn hΩ hΩU k hf
    have hsub_f : Set.range (ofTestFunctionₗ (mu := mu) (p := p) k) ⊆
        Lf ⁻¹' (wkp0Submodule mu Omega p k : Set (Wkp mu Omega p k)) := by
      rintro _ ⟨φ, rfl⟩
      exact contDiffOnSMulL_ofTestFunctionₗ_mem_wkp0Submodule hU hΩ hΩU k hf φ
    have hcl_f := closure_minimal hsub_f
      ((wkp0Submodule mu Omega p k).isClosed.preimage Lf.continuous)
    exact hcl_f hwΩ_cl
  exact closure_minimal hS ((wkp0Submodule mu Omega p k).isClosed.preimage L.continuous) hu

/-- **Restrictions of whole-space Sobolev functions.** For `1 ≤ p < ∞`, multiplying any restriction
`restrictL le_top k ũ` (`ũ ∈ W^{k,p}(E)`) by a smooth zero-boundary multiplier `w` yields an
element of `W^{k,p}_0(Ω)`. -/
theorem contDiffOnSMulL_mem_wkp0Submodule_of_restrictL (hp : p ≠ ⊤)
    {U : Set E} (hU : IsOpen U) (hΩ : IsCompact (closure (Omega : Set E)))
    (hΩU : closure (Omega : Set E) ⊆ U) (k : ℕ) {w : E → ℝ} (hw : ContDiffOn ℝ ∞ w U)
    {wΩ : Wkp mu Omega p k} (hwΩ_mem : wΩ ∈ wkp0Submodule mu Omega p k)
    (hwΩ_ae : (value k wΩ : E → ℝ) =ᵐ[mu.restrict Omega] w)
    (u : Wkp mu ⊤ p k) :
    contDiffOnSMulL hU.uniqueDiffOn hΩ hΩU k hw (restrictL le_top k u) ∈
      wkp0Submodule mu Omega p k := by
  refine contDiffOnSMulL_mem_wkp0Submodule_of_mem_closure_contDiffOn hU hΩ hΩU k hw hwΩ_mem
    hwΩ_ae ?_
  have h_top : u ∈ closure (Set.range (ofTestFunctionₗ (mu := mu) (Omega := ⊤) (p := p) k)) :=
    (denseRange_ofTestFunctionₗ_top (mu := mu) (p := p) hp k) u
  have h_sub : Set.range (ofTestFunctionₗ (mu := mu) (Omega := ⊤) (p := p) k) ⊆
      (restrictL (mu := mu) (p := p) (le_top : Omega ≤ ⊤) k) ⁻¹'
        {v : Wkp mu Omega p k |
          ∃ f : E → ℝ, ContDiffOn ℝ ∞ f U ∧ (value k v : E → ℝ) =ᵐ[mu.restrict Omega] f} := by
    rintro _ ⟨Φ, rfl⟩
    refine ⟨(Φ : E → ℝ), Φ.contDiff.contDiffOn, ?_⟩
    filter_upwards [value_restrictL_ofTestFunctionₗ_ae (mu := mu) (p := p)
      (le_top : Omega ≤ ⊤) k Φ] with x hx
    exact hx
  exact closure_mono (Set.image_subset_iff.2 h_sub) ((image_closure_subset_closure_image
    (restrictL (mu := mu) (p := p) (le_top : Omega ≤ ⊤) k).continuous)
    ⟨u, h_top, rfl⟩)

end Invariance

section IntervalDensity

/-- On `ℝ`, contracting the innermost slot of an iterated gradient against `1 : ℝ` preserves the
operator norm. -/
private def contractOne : (j : ℕ) → IteratedGradient ℝ (j + 1) →L[ℝ] IteratedGradient ℝ j
  | 0 => LinearMap.toContinuousLinearMap
      { toFun := fun A : ℝ →L[ℝ] ℝ ↦ A 1
        map_add' := fun A B ↦ by simp
        map_smul' := fun c A ↦ by simp }
  | j + 1 => ContinuousLinearMap.compL ℝ ℝ _ _ (contractOne j)

private theorem norm_contractOne (j : ℕ) (A : IteratedGradient ℝ (j + 1)) :
    ‖contractOne j A‖ = ‖A‖ := by
  induction j with
  | zero =>
      have h : contractOne 0 A = A 1 := rfl
      rw [h]
      apply le_antisymm
      · have hle := A.le_opNorm (1 : ℝ)
        rw [norm_one, mul_one] at hle
        exact hle
      · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x ↦ ?_
        have hx : A x = x • A 1 := by
          simpa [smul_eq_mul, mul_comm] using A.map_smul x (1 : ℝ)
        rw [hx, norm_smul, Real.norm_eq_abs, mul_comm]
  | succ j ih =>
      have h : contractOne (j + 1) A = (contractOne j).comp A := rfl
      rw [h]
      apply le_antisymm
      · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x ↦ ?_
        simp only [ContinuousLinearMap.comp_apply, ih]
        exact A.le_opNorm x
      · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x ↦ ?_
        have hx : ((contractOne j).comp A) x = contractOne j (A x) := rfl
        have h1 := ((contractOne j).comp A).le_opNorm x
        rw [hx, ih] at h1
        exact h1

/-- If `δ ∈ W^{k+1,p}(a, b)` is the weak derivative of `z ∈ W^{k+2,p}(a, b)` in direction `1`,
then contracting the innermost slot of `iteratedGradient (k + 1) z` against `1` agrees almost
everywhere with `iteratedGradient k δ`. -/
private theorem contractOne_iteratedGradient_ae_eq
    {a b : ℝ} {p : ENNReal} [Fact (1 ≤ p)] :
    ∀ (k : ℕ) (z : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p (k + 2))
      (δ : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p (k + 1)),
      HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩ (value (k + 2) z) (value (k + 1) δ) 1 →
      (fun x ↦ contractOne k (iteratedGradient (k + 1) z x)) =ᵐ[volume.restrict (Ioo a b)]
        iteratedGradient k δ
  | 0, z, δ, hz_weak => by
      have h_low_val : (iteratedGradient 0 (lowerOrder 1 z) : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)]
          value 1 δ := by
        have h1 := (hasWeakFDerivOn_value (lowerOrder 1 z)).hasWeakLineDerivOn (1 : ℝ)
        rw [← value_succ 1 z] at h1
        filter_upwards [h1.ae_eq hz_weak] with x hx
        simpa [innerSL_apply_apply] using hx
      have h_z_line : HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩
          (value 1 δ) (fun x ↦ iteratedGradient 1 z x (1 : ℝ)) 1 :=
        ((hasWeakFDerivOn_iteratedGradient 0 z).hasWeakLineDerivOn (1 : ℝ)).congr_ae h_low_val
      have h_d_line := (hasWeakFDerivOn_value δ).hasWeakLineDerivOn (1 : ℝ)
      filter_upwards [h_z_line.ae_eq h_d_line] with x hx
      have h0 : contractOne 0 (iteratedGradient 1 z x) = iteratedGradient 1 z x (1 : ℝ) := rfl
      rw [h0, hx]
      simp [innerSL_apply_apply]
  | k + 1, z, δ, hz_weak => by
      have ih := contractOne_iteratedGradient_ae_eq k (lowerOrder (k + 2) z)
        (lowerOrder (k + 1) δ) (by simpa only [value_succ] using hz_weak)
      have h_step : HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩
          (fun x ↦ contractOne k (iteratedGradient (k + 1) (lowerOrder (k + 2) z) x))
          (fun x ↦ contractOne (k + 1) (iteratedGradient (k + 2) z x) (1 : ℝ)) 1 := by
        have h_clm := ((hasWeakFDerivOn_iteratedGradient (k + 1) z).clm_comp
          (contractOne k)).hasWeakLineDerivOn (1 : ℝ)
        refine (h_clm.congr_ae (Eventually.of_forall fun x ↦ ?_)).congr_ae_deriv
          (Eventually.of_forall fun x ↦ ?_)
        · rfl
        · rfl
      have h_z_line : HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩
          (iteratedGradient k (lowerOrder (k + 1) δ))
          (fun x ↦ contractOne (k + 1) (iteratedGradient (k + 2) z x) (1 : ℝ)) 1 :=
        h_step.congr_ae ih
      have h_d_line := (hasWeakFDerivOn_iteratedGradient k δ).hasWeakLineDerivOn (1 : ℝ)
      filter_upwards [h_z_line.ae_eq h_d_line] with x hx
      refine ContinuousLinearMap.ext fun r ↦ ?_
      have h_lin : ∀ (B : ℝ →L[ℝ] IteratedGradient ℝ k), B r = r • B 1 := fun B ↦ by
        simpa [smul_eq_mul, mul_comm] using B.map_smul r (1 : ℝ)
      rw [h_lin (contractOne (k + 1) (iteratedGradient (k + 2) z x)),
        h_lin (iteratedGradient (k + 1) δ x), hx]

/-- If `z ∈ W^{k+1,p}(a, b)` is the primitive from `t₀ ∈ (a, b)` of `δ ∈ W^{k,p}(a, b)` in the
weak sense, then `‖z‖_{W^{k+1,p}} ≤ C ‖δ‖_{W^{k,p}}`. -/
private theorem exists_norm_le_of_value_ae_eq_intervalIntegral
    {a b t₀ : ℝ} (hab : a < b) (ht₀ : t₀ ∈ Ioo a b) {p : ENNReal} [Fact (1 ≤ p)] :
    ∀ k : ℕ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ (z : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p (k + 1))
        (δ : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p k),
        ((value (k + 1) z : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)]
          fun t ↦ ∫ s in t₀..t, value k δ s) →
        HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩ (value (k + 1) z) (value k δ) 1 →
        ‖z‖ ≤ C * ‖δ‖
  | 0 => by
      have : IsFiniteMeasure (volume.restrict (Ioo a b)) := Real.isFiniteMeasure_restrict_Ioo a b
      refine ⟨(b - a) + 1, by linarith, fun z δ hz_int hz_weak ↦ ?_⟩
      have h_val : ‖value 1 z‖ ≤ (b - a) * ‖δ‖ := by
        have h_int : IntegrableOn (value 0 δ) (Ioo a b) := (Lp.memLp _).integrable Fact.out
        have h_est := TauCeti.intervalIntegral.eLpNorm_primitive_le_mul_eLpNorm (p := p)
          Fact.out h_int (Ioo_subset_Icc_self ht₀)
        have h_congr : eLpNorm (value 1 z) p (volume.restrict (Ioo a b)) =
            eLpNorm (fun t ↦ ∫ s in t₀..t, value 0 δ s) p (volume.restrict (Ioo a b)) :=
          eLpNorm_congr_ae hz_int
        change (eLpNorm (value 1 z) p (volume.restrict (Ioo a b))).toReal ≤ (b - a) * ‖δ‖
        rw [h_congr]
        have h_rhs : ENNReal.toReal (ENNReal.ofReal (b - a) *
            eLpNorm (value 0 δ) p (volume.restrict (Ioo a b))) = (b - a) * ‖δ‖ := by
          rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (sub_nonneg.2 hab.le), value_zero]
          rfl
        exact (ENNReal.toReal_mono
          (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.eLpNorm_ne_top (value 0 δ)))
          h_est).trans_eq h_rhs
      have h_grad : ‖iteratedGradient 0 z‖ ≤ ‖δ‖ := by
        have h_line := (hasWeakFDerivOn_value z).hasWeakLineDerivOn (1 : ℝ)
        have h_ae :
            (fun x ↦ innerSL ℝ (iteratedGradient 0 z x) (1 : ℝ)) =ᵐ[volume.restrict (Ioo a b)]
              value 0 δ :=
          h_line.ae_eq hz_weak
        have h_norm_ae : (fun x ↦ ‖iteratedGradient 0 z x‖) =ᵐ[volume.restrict (Ioo a b)]
            fun x ↦ ‖value 0 δ x‖ := by
          filter_upwards [h_ae] with x hx
          simp only [innerSL_apply_apply, RCLike.inner_apply, conj_trivial] at hx
          rw [one_mul] at hx
          rw [hx]
        rw [Lp.norm_def, eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable _)
          (Lp.aestronglyMeasurable _) h_norm_ae, ← Lp.norm_def, value_zero]
      calc ‖z‖ ≤ ‖lowerOrder 0 z‖ + ‖iteratedGradient 0 z‖ :=
            norm_le_norm_lowerOrder_add_norm_iteratedGradient 0 z
        _ = ‖value 1 z‖ + ‖iteratedGradient 0 z‖ := by rw [lowerOrder_zero, value_one]
        _ ≤ (b - a) * ‖δ‖ + ‖δ‖ := add_le_add h_val h_grad
        _ = ((b - a) + 1) * ‖δ‖ := by ring
  | k + 1 => by
      obtain ⟨Ck, hCk0, hCk⟩ := exists_norm_le_of_value_ae_eq_intervalIntegral hab ht₀ (p := p) k
      refine ⟨Ck + 1, by linarith, fun z δ hz_int hz_weak ↦ ?_⟩
      have h_low : ‖lowerOrder (k + 1) z‖ ≤ Ck * ‖δ‖ := by
        have h1 : (value (k + 1) (lowerOrder (k + 1) z) : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)]
            fun t ↦ ∫ s in t₀..t, value k (lowerOrder k δ) s := by
          simpa only [value_succ] using hz_int
        have h2 : HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩
            (value (k + 1) (lowerOrder (k + 1) z)) (value k (lowerOrder k δ)) 1 := by
          simpa only [value_succ] using hz_weak
        exact (hCk (lowerOrder (k + 1) z) (lowerOrder k δ) h1 h2).trans
          (mul_le_mul_of_nonneg_left (norm_lowerOrder_le k δ) hCk0)
      have h_high : ‖iteratedGradient (k + 1) z‖ ≤ ‖δ‖ := by
        have h_ae := contractOne_iteratedGradient_ae_eq k z δ hz_weak
        have h_norm_ae : (fun x ↦ ‖iteratedGradient (k + 1) z x‖) =ᵐ[volume.restrict (Ioo a b)]
            fun x ↦ ‖iteratedGradient k δ x‖ := by
          filter_upwards [h_ae] with x hx
          rw [← norm_contractOne k, hx]
        have h_eq : ‖iteratedGradient (k + 1) z‖ = ‖iteratedGradient k δ‖ := by
          rw [Lp.norm_def, Lp.norm_def]
          congr 1
          exact eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable _)
            (Lp.aestronglyMeasurable _) h_norm_ae
        rw [h_eq]
        exact norm_iteratedGradient_le k δ
      calc ‖z‖ ≤ ‖lowerOrder (k + 1) z‖ + ‖iteratedGradient (k + 1) z‖ :=
            norm_le_norm_lowerOrder_add_norm_iteratedGradient (k + 1) z
        _ ≤ Ck * ‖δ‖ + ‖δ‖ := add_le_add h_low h_high
        _ = (Ck + 1) * ‖δ‖ := by ring

/-- **Smooth functions on `ℝ` are dense in `W^{k,p}(a, b)` for `1 ≤ p < ∞`.** Every element of
`W^{k,p}(a, b)` is a Sobolev-norm limit of elements represented on `(a, b)` by functions smooth
on all of `ℝ`. -/
theorem dense_contDiff_representatives_Ioo {a b : ℝ} {p : ENNReal} [Fact (1 ≤ p)]
    (hp : p ≠ ⊤) :
    ∀ k : ℕ, Dense {u : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p k |
      ∃ f : ℝ → ℝ, ContDiff ℝ ∞ f ∧
        (value k u : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)] f}
  | 0 => by
      intro u
      have hu_mem : MemLp (u : ℝ → ℝ) p (volume.restrict (Ioo a b)) := Lp.memLp u
      choose f _ hfs hfg using fun n : ℕ ↦
        hu_mem.exist_eLpNorm_sub_le hp Fact.out (Nat.one_div_pos_of_nat (n := n))
      choose w hw_ae using fun n : ℕ ↦
        exists_value_ae_eq_of_contDiffOn_of_isCompact (mu := volume)
          (Omega := ⟨Ioo a b, isOpen_Ioo⟩) (p := p) 0 isOpen_univ
          ((hfs n).of_le zero_le).contDiffOn isCompact_Icc Ioo_subset_Icc_self (subset_univ _)
      have hw_rep : ∀ n, w n ∈ {v : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p 0 |
          ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧
            (value 0 v : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)] g} := fun n ↦
        ⟨f n, hfs n, hw_ae n⟩
      refine mem_closure_of_tendsto (b := atTop) ?_ (Eventually.of_forall hw_rep)
      rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm']
      have hδ : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (1 / (n + 1))) atTop (𝓝 0) := by
        simpa using ENNReal.tendsto_ofReal tendsto_one_div_add_atTop_nhds_zero_nat
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hδ
        (fun _ ↦ zero_le) fun n ↦ ?_
      change eLpNorm (⇑(w n) - ⇑u) p (volume.restrict (Ioo a b)) ≤ ENNReal.ofReal (1 / (n + 1))
      have h_congr : eLpNorm (⇑(w n) - ⇑u) p (volume.restrict (Ioo a b)) =
          eLpNorm (⇑u - f n) p (volume.restrict (Ioo a b)) := by
        rw [eLpNorm_sub_comm]
        refine eLpNorm_congr_ae ?_
        filter_upwards [hw_ae n] with x hx
        rw [value_zero] at hx
        simp [hx]
      rw [h_congr]
      exact hfg n
  | k + 1 => by
      rcases le_or_gt b a with hba | hab
      · have h0 : volume.restrict (Ioo a b) = 0 := by simp [Ioo_eq_empty_of_le hba]
        exact dense_univ.mono fun u _ ↦ ⟨0, contDiff_const, by simp [h0, EventuallyEq]⟩
      intro u
      have ht₀ : (a + b) / 2 ∈ Ioo a b := ⟨by linarith, by linarith⟩
      obtain ⟨d, hd_weak⟩ := exists_hasWeakLineDerivOn_value k u (1 : ℝ)
      obtain ⟨c, hc⟩ := hd_weak.exists_ae_eq_add_intervalIntegral ht₀
      obtain ⟨d_seq, hd_mem, hd_lim⟩ := mem_closure_iff_seq_limit.1
        (dense_contDiff_representatives_Ioo hp k d)
      have hd_mem' : ∀ n, ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧
          (value k (d_seq n) : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)] g := hd_mem
      choose g_seq hg_smooth hg_ae using hd_mem'
      let f_seq : ℕ → ℝ → ℝ := fun n t ↦ c + ∫ s in (a + b) / 2..t, g_seq n s
      have hf_smooth : ∀ n, ContDiff ℝ ∞ (f_seq n) := fun n ↦ by
        have hfd : ∀ t : ℝ, HasDerivAt (f_seq n) (g_seq n t) t := fun t ↦
          ((hg_smooth n).continuous.integral_hasStrictDerivAt
            ((a + b) / 2) t).hasDerivAt.const_add c
        have hderiv : deriv (f_seq n) = g_seq n := funext fun t ↦ (hfd t).deriv
        exact contDiff_infty_iff_deriv.2 ⟨fun t ↦ (hfd t).differentiableAt, hderiv ▸ hg_smooth n⟩
      choose w_seq hw_ae using fun n ↦
        exists_value_ae_eq_of_contDiffOn_of_isCompact (mu := volume)
          (Omega := ⟨Ioo a b, isOpen_Ioo⟩) (p := p) (k + 1) isOpen_univ
          ((hf_smooth n).of_le (by exact_mod_cast le_top)).contDiffOn isCompact_Icc
          Ioo_subset_Icc_self (subset_univ _)
      obtain ⟨C, hC0, hC⟩ := exists_norm_le_of_value_ae_eq_intervalIntegral hab ht₀ (p := p) k
      have hw_lim : Tendsto w_seq atTop (𝓝 u) := by
        rw [tendsto_iff_norm_sub_tendsto_zero]
        have h_rhs : Tendsto (fun n ↦ C * ‖d_seq n - d‖) atTop (𝓝 (C * 0)) :=
          (tendsto_iff_norm_sub_tendsto_zero.1 hd_lim).const_mul C
        rw [mul_zero] at h_rhs
        refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) h_rhs
        have hz_int : (value (k + 1) (w_seq n - u) : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)]
            fun t ↦ ∫ s in (a + b) / 2..t, value k (d_seq n - d) s := by
          have : IsFiniteMeasure (volume.restrict (Ioo a b)) :=
            Real.isFiniteMeasure_restrict_Ioo a b
          have h_int_d : IntegrableOn (value k d) (Ioo a b) := (Lp.memLp _).integrable Fact.out
          filter_upwards [Lp.coeFn_sub (value (k + 1) (w_seq n)) (value (k + 1) u),
            Lp.coeFn_sub (value k (d_seq n)) (value k d), hw_ae n, hc, hg_ae n,
            ae_restrict_mem measurableSet_Ioo] with t hsub_z hsub_d hwt hct hgt ht
          have hsub : uIcc ((a + b) / 2) t ⊆ Ioo a b := ordConnected_Ioo.uIcc_subset ht₀ ht
          have h_diff : ∫ s in (a + b) / 2..t, (g_seq n s - value k d s) =
              (∫ s in (a + b) / 2..t, g_seq n s) - ∫ s in (a + b) / 2..t, value k d s :=
            intervalIntegral.integral_sub ((hg_smooth n).continuous.intervalIntegrable _ _)
              (h_int_d.mono_set hsub).intervalIntegrable
          rw [← valueL_apply, map_sub, valueL_apply, valueL_apply, hsub_z, Pi.sub_apply, hwt, hct]
          simp only [f_seq]
          have h_congr : ∫ s in (a + b) / 2..t, value k (d_seq n - d) s =
              ∫ s in (a + b) / 2..t, (g_seq n s - value k d s) := by
            refine intervalIntegral.integral_congr_ae ?_
            have h_sub_ae : (value k (d_seq n - d) : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)]
                fun s ↦ g_seq n s - value k d s := by
              filter_upwards [Lp.coeFn_sub (value k (d_seq n)) (value k d), hg_ae n] with s hs hgs
              rw [← valueL_apply, map_sub, valueL_apply, valueL_apply, hs, Pi.sub_apply, hgs]
            exact (ae_restrict_iff' measurableSet_Ioo).1 h_sub_ae |>.mono fun s hs hsu ↦
              hs (hsub (uIoc_subset_uIcc hsu))
          rw [h_congr, h_diff]
          ring
        have hz_weak : HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩
            (value (k + 1) (w_seq n - u)) (value k (d_seq n - d)) 1 := by
          have hw_line : HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩
              (value (k + 1) (w_seq n)) (value k (d_seq n)) 1 := by
            have h_prim := hasWeakLineDerivOn_intervalIntegral
              ((hg_smooth n).continuous.locallyIntegrable.locallyIntegrableOn _) ht₀
            have h_c := (hasWeakLineDerivOn_const c).add h_prim
            have h_0g : ((fun _ : ℝ ↦ (0 : ℝ)) + g_seq n) = g_seq n :=
              funext fun x ↦ zero_add (g_seq n x)
            rw [h_0g] at h_c
            exact (h_c.congr_ae (hw_ae n).symm).congr_ae_deriv (hg_ae n).symm
          have h_sub_val : (value (k + 1) (w_seq n - u) : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)]
              value (k + 1) (w_seq n) - value (k + 1) u := by
            rw [← valueL_apply, map_sub, valueL_apply, valueL_apply]
            exact Lp.coeFn_sub _ _
          have h_sub_der : (value k (d_seq n - d) : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)]
              value k (d_seq n) - value k d := by
            rw [← valueL_apply, map_sub, valueL_apply, valueL_apply]
            exact Lp.coeFn_sub _ _
          exact ((hw_line.sub hd_weak).congr_ae h_sub_val.symm).congr_ae_deriv h_sub_der.symm
        exact hC (w_seq n - u) (d_seq n - d) hz_int hz_weak
      exact mem_closure_of_tendsto hw_lim
        (Eventually.of_forall fun n ↦ ⟨f_seq n, hf_smooth n, hw_ae n⟩)

/-- **Invariance of `W^{k,p}_0(a, b)` under smooth zero-boundary multipliers.** On a bounded open
interval `(a, b) ⊆ ℝ` with `1 ≤ p < ∞`, multiplying any `u ∈ W^{k,p}(a, b)` by a smooth
multiplier `w` belonging to `W^{k,p}_0(a, b)` produces an element of `W^{k,p}_0(a, b)`. -/
theorem contDiffOnSMulL_mem_wkp0Submodule_Ioo {a b : ℝ} {p : ENNReal} [Fact (1 ≤ p)]
    (hp : p ≠ ⊤) {U : Set ℝ} (hU : IsOpen U) (hΩU : closure (Ioo a b) ⊆ U)
    (k : ℕ) {w : ℝ → ℝ} (hw : ContDiffOn ℝ ∞ w U)
    {wΩ : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p k}
    (hwΩ_mem : wΩ ∈ wkp0Submodule volume ⟨Ioo a b, isOpen_Ioo⟩ p k)
    (hwΩ_ae : (value k wΩ : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)] w)
    (u : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p k) :
    contDiffOnSMulL hU.uniqueDiffOn (Metric.isBounded_Ioo a b).isCompact_closure hΩU k hw u ∈
      wkp0Submodule volume ⟨Ioo a b, isOpen_Ioo⟩ p k := by
  refine contDiffOnSMulL_mem_wkp0Submodule_of_mem_closure_contDiffOn hU
    (Metric.isBounded_Ioo a b).isCompact_closure hΩU k hw hwΩ_mem hwΩ_ae ?_
  have h_sub : {v : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p k |
      ∃ f : ℝ → ℝ, ContDiff ℝ ∞ f ∧ (value k v : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)] f} ⊆
      {v : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p k |
        ∃ f : ℝ → ℝ, ContDiffOn ℝ ∞ f U ∧ (value k v : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)] f} := by
    rintro v ⟨f, hf, hvf⟩
    exact ⟨f, hf.contDiffOn, hvf⟩
  exact closure_mono h_sub (dense_contDiff_representatives_Ioo hp k u)

end IntervalDensity

section DenseRange

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E] {mu : Measure E} [mu.IsAddHaarMeasure]
  {Omega : Opens E} {p : ENNReal} [Fact (1 ≤ p)]

/-- **Dense range after smooth positive zero-boundary multiplication.** Let `Ω` have compact
closure in an open set `U`, and let `w` be smooth on `U`, strictly positive on `Ω`, and represent
an element of `W^{k,p}_0(Ω)`. If smooth-on-`U` representatives are dense in `W^{k,p}(Ω)` and
`N : Θ → W^{k,p}(Ω)` has dense range, then `{w N(θ) : θ ∈ Θ}` lies inside `W^{k,p}_0(Ω)` and
is dense in `W^{k,p}_0(Ω)`. -/
theorem denseRange_contDiffOnSMulL_of_mem_wkp0Submodule
    {U : Set E} (hU : IsOpen U) (hΩ : IsCompact (closure (Omega : Set E)))
    (hΩU : closure (Omega : Set E) ⊆ U) (k : ℕ) {w : E → ℝ} (hw : ContDiffOn ℝ ∞ w U)
    (hw_pos : ∀ x ∈ (Omega : Set E), 0 < w x)
    {wΩ : Wkp mu Omega p k} (hwΩ_mem : wΩ ∈ wkp0Submodule mu Omega p k)
    (hwΩ_ae : (value k wΩ : E → ℝ) =ᵐ[mu.restrict Omega] w)
    (h_dense : Dense {v : Wkp mu Omega p k |
      ∃ f : E → ℝ, ContDiffOn ℝ ∞ f U ∧ (value k v : E → ℝ) =ᵐ[mu.restrict Omega] f})
    {Θ : Type*} {N : Θ → Wkp mu Omega p k} (hN : DenseRange N) :
    (∀ θ : Θ,
        contDiffOnSMulL hU.uniqueDiffOn hΩ hΩU k hw (N θ) ∈ wkp0Submodule mu Omega p k) ∧
      (wkp0Submodule mu Omega p k : Set (Wkp mu Omega p k)) ⊆
        closure (Set.range (fun θ ↦ contDiffOnSMulL hU.uniqueDiffOn hΩ hΩU k hw (N θ))) := by
  refine ⟨fun θ ↦ contDiffOnSMulL_mem_wkp0Submodule_of_mem_closure_contDiffOn hU hΩ hΩU k hw
    hwΩ_mem hwΩ_ae (h_dense (N θ)), ?_⟩
  let L := contDiffOnSMulL (mu := mu) (p := p) hU.uniqueDiffOn hΩ hΩU k hw
  refine wkp0Submodule_subset_of_isClosed k isClosed_closure fun φ ↦ ?_
  obtain ⟨ψ, hψ⟩ := exists_contDiff_hasCompactSupport_mul_eq_testFunction hU
    (subset_closure.trans hΩU) hw hw_pos φ
  have hLψ : L (ofTestFunctionₗ (mu := mu) (p := p) k ψ) =
      ofTestFunctionₗ (mu := mu) (p := p) k φ := by
    symm
    rw [eq_contDiffOnSMulL_iff, value_ofTestFunctionₗ, value_ofTestFunctionₗ]
    filter_upwards [testFunctionLp_apply_ae (mu := mu) p φ,
      testFunctionLp_apply_ae (mu := mu) p ψ] with x hφx hψx
    rw [hφx, hψx, hψ x]
  rw [← hLψ]
  have h_img : L '' closure (Set.range N) ⊆ closure (L '' Set.range N) :=
    image_closure_subset_closure_image L.continuous
  rw [← Set.range_comp] at h_img
  exact h_img ⟨ofTestFunctionₗ (mu := mu) (p := p) k ψ, hN _, rfl⟩

end DenseRange

/-- **Dense range on a bounded interval `(a, b)`.** For `1 ≤ p < ∞`, if `w` is smooth on an open
set `U ⊇ [a, b]`, strictly positive on `(a, b)`, and represents an element of `W^{k,p}_0(a, b)`,
and `N : Θ → W^{k,p}(a, b)` has dense range, then `{w N(θ) : θ ∈ Θ}` lies inside `W^{k,p}_0(a, b)`
and is dense in `W^{k,p}_0(a, b)`. -/
theorem denseRange_contDiffOnSMulL_Ioo {a b : ℝ} {p : ENNReal} [Fact (1 ≤ p)]
    (hp : p ≠ ⊤) {U : Set ℝ} (hU : IsOpen U) (hΩU : closure (Ioo a b) ⊆ U)
    (k : ℕ) {w : ℝ → ℝ} (hw : ContDiffOn ℝ ∞ w U)
    (hw_pos : ∀ x ∈ Ioo a b, 0 < w x)
    {wΩ : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p k}
    (hwΩ_mem : wΩ ∈ wkp0Submodule volume ⟨Ioo a b, isOpen_Ioo⟩ p k)
    (hwΩ_ae : (value k wΩ : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)] w)
    {Θ : Type*} {N : Θ → Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p k} (hN : DenseRange N) :
    (∀ θ : Θ,
        contDiffOnSMulL hU.uniqueDiffOn (Metric.isBounded_Ioo a b).isCompact_closure hΩU k hw
          (N θ) ∈ wkp0Submodule volume ⟨Ioo a b, isOpen_Ioo⟩ p k) ∧
      (wkp0Submodule volume ⟨Ioo a b, isOpen_Ioo⟩ p k :
          Set (Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p k)) ⊆
        closure (Set.range (fun θ ↦
          contDiffOnSMulL hU.uniqueDiffOn (Metric.isBounded_Ioo a b).isCompact_closure hΩU k hw
            (N θ))) := by
  refine denseRange_contDiffOnSMulL_of_mem_wkp0Submodule hU
    (Metric.isBounded_Ioo a b).isCompact_closure hΩU k hw hw_pos hwΩ_mem hwΩ_ae ?_ hN
  have h_sub : {v : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p k |
      ∃ f : ℝ → ℝ, ContDiff ℝ ∞ f ∧ (value k v : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)] f} ⊆
      {v : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p k |
        ∃ f : ℝ → ℝ, ContDiffOn ℝ ∞ f U ∧ (value k v : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)] f} := by
    rintro v ⟨f, hf, hvf⟩
    exact ⟨f, hf.contDiffOn, hvf⟩
  exact dense_contDiff_representatives_Ioo hp k |>.mono h_sub

section Witnesses

/-- **Non-vacuity witness on `(0, 1)`.** The polynomial boundary-vanishing multiplier
`w(x) = x(1 - x)` is smooth on `ℝ`, strictly positive on `(0, 1)`, and defines an element of
`W^{1,2}_0(0, 1)`. -/
theorem exists_mem_wkp0Submodule_mul_one_sub_Ioo :
    ∃ wΩ ∈ wkp0Submodule volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2 1,
      (value 1 wΩ : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] (fun x ↦ x * (1 - x)) ∧
      ∀ x ∈ Ioo (0 : ℝ) 1, 0 < x * (1 - x) := by
  have hw_smooth : ContDiff ℝ ∞ (fun x : ℝ ↦ x * (1 - x)) :=
    contDiff_id.mul (contDiff_const.sub contDiff_id)
  obtain ⟨wΩ, hwΩ_ae⟩ := exists_value_ae_eq_of_contDiffOn_of_isCompact (mu := volume)
    (Omega := ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩) (p := 2) 1 isOpen_univ
    (hw_smooth.of_le (by exact_mod_cast le_top)).contDiffOn isCompact_Icc Ioo_subset_Icc_self
    (subset_univ _)
  have hwΩ_mem : wΩ ∈ wkp0Submodule volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2 1 := by
    rw [wkp0Submodule_one]
    refine W1p.mem_w1p0Submodule_of_continuousOn_closure (by norm_num)
      (Metric.isBounded_Ioo 0 1) hw_smooth.continuous.continuousOn (fun x hx ↦ ?_) ?_
    · have h_fr : x ∈ frontier (Ioo (0 : ℝ) 1) := hx
      rw [frontier_Ioo zero_lt_one] at h_fr
      rcases h_fr with rfl | rfl <;> norm_num
    · simpa only [value_one] using hwΩ_ae
  exact ⟨wΩ, hwΩ_mem, hwΩ_ae, fun x hx ↦ mul_pos hx.1 (sub_pos.2 hx.2)⟩

/-- **Sharpness witness on `(0, 1)` when strict positivity fails.** If `w = 0`, smooth
multiplication collapses all of `W^{1,2}(0, 1)` to `{0}`, whose closure does not contain
`W^{1,2}_0(0, 1)`. -/
theorem not_wkp0Submodule_subset_closure_range_contDiffOnSMulL_zero_Ioo :
    ¬ ((wkp0Submodule volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2 1 :
          Set (Wkp volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2 1)) ⊆
        closure (Set.range (contDiffOnSMulL (mu := volume)
          (Omega := ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩) (p := 2)
          uniqueDiffOn_univ (Metric.isBounded_Ioo 0 1).isCompact_closure (subset_univ _) 1
          (psi := fun _ : ℝ ↦ (0 : ℝ)) contDiffOn_const))) := by
  intro hsub
  obtain ⟨χ, hχ, -, hχ_one, hχ_cpt, hχ_ts⟩ :=
    (isCompact_singleton (x := (1 / 2 : ℝ))).exists_contDiff_cutoff
      (isOpen_Ioo (a := (0 : ℝ)) (b := 1)) (by simp; norm_num)
  let φ : 𝓓(⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩, ℝ) := ⟨χ, hχ, hχ_cpt, hχ_ts⟩
  have h_mem := hsub (ofTestFunctionₗ_mem_wkp0Submodule (mu := volume) (p := 2) 1 φ)
  have h_range : Set.range (contDiffOnSMulL (mu := volume)
      (Omega := ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩) (p := 2)
      uniqueDiffOn_univ (Metric.isBounded_Ioo 0 1).isCompact_closure (subset_univ _) 1
      (psi := fun _ : ℝ ↦ (0 : ℝ)) contDiffOn_const) ⊆ ({0} : Set _) := by
    rintro _ ⟨u, rfl⟩
    have hu0 : contDiffOnSMulL (mu := volume) (Omega := ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩) (p := 2)
        uniqueDiffOn_univ (Metric.isBounded_Ioo 0 1).isCompact_closure (subset_univ _) 1
        (psi := fun _ : ℝ ↦ (0 : ℝ)) contDiffOn_const u = 0 := by
      rw [contDiffOnSMulL_const, zero_smul]
    exact mem_singleton_iff.2 hu0
  have h_zero : ofTestFunctionₗ (mu := volume) (Omega := ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩)
      (p := 2) 1 φ = 0 := by
    have h_cl := closure_mono h_range h_mem
    rwa [isClosed_singleton.closure_eq, mem_singleton_iff] at h_cl
  have hφ_zero : φ = 0 :=
    ofTestFunctionₗ_injective (mu := volume) (Omega := ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩) (p := 2) 1
      (h_zero.trans (map_zero _).symm)
  have h1 : (φ : ℝ → ℝ) (1 / 2) = 1 :=
    interior_subset (hχ_one (mem_singleton _))
  rw [hφ_zero] at h1
  simp at h1

end Witnesses

end TauCeti.Wkp
