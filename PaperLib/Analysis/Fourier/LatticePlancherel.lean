/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.MaximalDuality.ConvolutionLCA
public import TauCeti.MeasureTheory.Function.Lp.CastMeasure
public import TauCeti.MeasureTheory.Function.Lp.Multiplication
public import TauCeti.MeasureTheory.Function.LpSeminorm.Count
public import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus

import TauCeti.MeasureTheory.Function.Lp.Indicator

/-!
# Lattice Fourier Transform, Pontryagin Duality, and Convolution Multipliers on `ℤ^ι`

This module bridges harmonic analysis on discrete lattices `ι → ℤ` (for finite index types `ι`)
with Fourier analysis on the unit torus `UnitAddTorus ι = ι → UnitAddCircle` and the LCA
measure-convolution theory of `ConvolutionLCA`.

First, `MeasureTheory.lpCountEquivLp` identifies `lp (fun _ : α ↦ E) p` isometrically with
`Lp E p (Measure.count : Measure α)` for countable `α` and `1 ≤ p ≤ ∞`. Second,
`MeasureTheory.latticeDualEquivTorus` (and `MeasureTheory.latticeDualMulEquivTorus`) identifies
`PontryaginDual (Multiplicative (ι → ℤ))` topologically and algebraically with `UnitAddTorus ι`,
matching character evaluation at `n : ι → ℤ` with `UnitAddTorus.mFourier n`.

Composing `MeasureTheory.lpCountEquivLp`, index reflection, and `UnitAddTorus.mFourierBasis` yields
the unitary lattice Plancherel isomorphism `MeasureTheory.latticeFourierEquiv` from
`Lp ℂ 2 Measure.count` onto `Lp ℂ 2 volume` on `UnitAddTorus ι`. Under `latticeFourierEquiv`,
lattice translation `Measure.count.translateLp 2 h` becomes `L²` multiplication by
`UnitAddTorus.mFourier h`, and convolution `MeasureTheory.measureConvLp` with a finite Borel
measure `ν` on `ι → ℤ` becomes `L²` multiplication by `MeasureTheory.measureFourierTorus ν`,
whose value at `x` is `MeasureTheory.measureFourier ν (latticeDualEquivTorus.symm x)`.

## Main declarations

* `MeasureTheory.lpCountEquivLp`, `_def`, `_apply`, `_symm_apply`, `_single`,
  `_symm_indicatorConstLp_singleton`, `MeasureTheory.inner_lpCountEquivLp`,
  `MeasureTheory.inner_count_eq_tsum`, `MeasureTheory.hasSum_indicatorConstLp_singleton`.
* `MeasureTheory.latticeDualEquivTorus`, `MeasureTheory.latticeDualMulEquivTorus`,
  `MeasureTheory.latticeDualEquivTorus_symm_apply`, `coe_latticeDualEquivTorus_symm_apply`,
  `coe_eval_eq_mFourier_latticeDualEquivTorus`, `toCircle_latticeDualEquivTorus_apply`,
  `latticeDualEquivTorus_apply`, `_one`, `_mul`, `_inv`, `_symm_zero`, `_symm_add`, `_symm_neg`.
* `MeasureTheory.latticeFourierEquiv`, `_symm_apply`, `_symm_apply_eq_mFourierCoeff`, `_single`,
  `MeasureTheory.inner_latticeFourierEquiv`, `MeasureTheory.norm_latticeFourierEquiv`,
  `MeasureTheory.hasSum_latticeFourierEquiv`, `MeasureTheory.latticeFourierEquiv_translateLp`,
  `MeasureTheory.latticeFourierEquiv_translateLp_ae`.
* `MeasureTheory.measureFourierTorus`, `_apply`, `_map_neg`, `_dirac`,
  `MeasureTheory.continuous_measureFourier_latticeDualEquivTorus`,
  `MeasureTheory.latticeFourierEquiv_measureConvLp`, `_ae`.
* `MeasureTheory.inner_measureConvLp_lattice_eq`, `_left_eq`,
  `MeasureTheory.norm_measureConvLp_lattice_apply_sq`,
  `MeasureTheory.isSelfAdjoint_measureConvLp_lattice_iff`,
  `MeasureTheory.measureConvLp_lattice_nonneg_iff`, `_le_iff_torus`, `_le_iff`, `_le_one_iff`,
  `MeasureTheory.norm_measureConvLp_lattice_eq`, `norm_sub_measureConvLp_lattice_eq`,
  `norm_one_sub_measureConvLp_lattice_eq`, `norm_measureConvLp_lattice_pow_eq`.
* `MeasureTheory.exists_measureConvLp_lattice_pos_witness`,
  `MeasureTheory.exists_measureConvLp_lattice_sharpness_witness`.
-/

open Filter Set Topology ComplexConjugate
open scoped ENNReal ComplexOrder InnerProductSpace

namespace MeasureTheory

@[expose] public section

noncomputable section

/-! ### 1. Sequence Spaces `lp` and Counting-Measure `Lp` -/

section SequenceLpBridge

section GeneralLp

variable {α : Type*} (𝕜 : Type*) {E : Type*} (p : ℝ≥0∞)
  [MeasurableSpace α] [MeasurableSingletonClass α] [Countable α]
  [NormedRing 𝕜] [NormedAddCommGroup E] [Module 𝕜 E] [IsBoundedSMul 𝕜 E] [Fact (1 ≤ p)]

/-- Isometric `𝕜`-linear isomorphism identifying the sequence space `lp (fun _ : α ↦ E) p` with
the counting-measure space `Lp E p (Measure.count : Measure α)` for `1 ≤ p ≤ ∞`. -/
def lpCountEquivLp :
    lp (fun _ : α ↦ E) p ≃ₗᵢ[𝕜] Lp E p (Measure.count : Measure α) where
  toFun f := (by rw [MemLp, lp.eLpNorm_count]; exact eNorm_lt_top :
    MemLp (⇑f) p (Measure.count : Measure α)).toLp (⇑f)
  invFun g := ⟨⇑g, (memℓp_iff_eLpNorm_count_lt_top (zero_lt_one.trans_le Fact.out).ne').2
    (Lp.eLpNorm_lt_top g)⟩
  map_add' f g := by
    apply Lp.ext
    have hmem (u : lp (fun _ : α ↦ E) p) : MemLp (⇑u) p (Measure.count : Measure α) := by
      rw [MemLp, lp.eLpNorm_count]; exact eNorm_lt_top
    filter_upwards [(hmem (f + g)).coeFn_toLp,
      Lp.coeFn_add ((hmem f).toLp (⇑f)) ((hmem g).toLp (⇑g)),
      (hmem f).coeFn_toLp, (hmem g).coeFn_toLp] with x h1 h2 h3 h4
    rw [h1, h2, Pi.add_apply, h3, h4, lp.coeFn_add, Pi.add_apply]
  map_smul' c f := by
    apply Lp.ext
    have hmem (u : lp (fun _ : α ↦ E) p) : MemLp (⇑u) p (Measure.count : Measure α) := by
      rw [MemLp, lp.eLpNorm_count]; exact eNorm_lt_top
    filter_upwards [(hmem (c • f)).coeFn_toLp,
      Lp.coeFn_smul c ((hmem f).toLp (⇑f)), (hmem f).coeFn_toLp] with x h1 h2 h3
    rw [h1, RingHom.id_apply, h2, Pi.smul_apply, h3, lp.coeFn_smul, Pi.smul_apply]
  left_inv f := lp.ext (funext fun x ↦ Measure.ae_count_iff.mp
    (by rw [MemLp, lp.eLpNorm_count]; exact eNorm_lt_top :
      MemLp (⇑f) p (Measure.count : Measure α)).coeFn_toLp x)
  right_inv g := Lp.ext (by rw [MemLp, lp.eLpNorm_count]; exact eNorm_lt_top :
    MemLp (⇑(⟨⇑g, (memℓp_iff_eLpNorm_count_lt_top (zero_lt_one.trans_le Fact.out).ne').2
      (Lp.eLpNorm_lt_top g)⟩ : lp (fun _ : α ↦ E) p)) p (Measure.count : Measure α)).coeFn_toLp
  norm_map' f := by
    change ‖(by rw [MemLp, lp.eLpNorm_count]; exact eNorm_lt_top :
      MemLp (⇑f) p (Measure.count : Measure α)).toLp (⇑f)‖ = ‖f‖
    rw [Lp.norm_toLp, lp.eLpNorm_count, toReal_eNorm]

/-- Definitional formula for `lpCountEquivLp` in terms of `MemLp.toLp`. -/
theorem lpCountEquivLp_def (f : lp (fun _ : α ↦ E) p)
    (hf : MemLp (⇑f) p (Measure.count : Measure α)) :
    lpCountEquivLp 𝕜 p f = hf.toLp (⇑f) :=
  rfl

/-- `lpCountEquivLp` preserves pointwise evaluation everywhere on `α`. -/
@[simp, grind =]
theorem lpCountEquivLp_apply (f : lp (fun _ : α ↦ E) p) (x : α) :
    (lpCountEquivLp 𝕜 p f : α → E) x = f x :=
  Measure.ae_count_iff.mp (by rw [MemLp, lp.eLpNorm_count]; exact eNorm_lt_top :
    MemLp (⇑f) p (Measure.count : Measure α)).coeFn_toLp x

/-- The inverse of `lpCountEquivLp` preserves pointwise evaluation everywhere on `α`. -/
@[grind =]
theorem lpCountEquivLp_symm_apply (g : Lp E p (Measure.count : Measure α)) (x : α) :
    ((lpCountEquivLp 𝕜 p).symm g : α → E) x = g x :=
  rfl

/-- `lpCountEquivLp` sends `lp.single p i c` to the singleton indicator `indicatorConstLp`. -/
@[simp]
theorem lpCountEquivLp_single [DecidableEq α] (i : α) (c : E) :
    lpCountEquivLp 𝕜 p (lp.single p i c) =
      indicatorConstLp p (measurableSet_singleton i) (by simp) c := by
  apply Lp.ext
  filter_upwards [indicatorConstLp_coeFn (p := p) (μ := (Measure.count : Measure α))
    (hs := measurableSet_singleton i) (hμs := by simp) (c := c)] with x hx
  rw [lpCountEquivLp_apply, lp.single_apply, hx]
  by_cases hxi : x = i
  · subst hxi; simp
  · simp [Pi.single_eq_of_ne hxi, Set.indicator_of_notMem (Set.mem_singleton_iff.not.mpr hxi)]

/-- The inverse of `lpCountEquivLp` sends a singleton `indicatorConstLp` to `lp.single`. -/
@[simp]
theorem lpCountEquivLp_symm_indicatorConstLp_singleton [DecidableEq α] (i : α) (c : E) :
    (lpCountEquivLp 𝕜 p).symm (indicatorConstLp p (measurableSet_singleton i) (by simp) c) =
      lp.single p i c :=
  (lpCountEquivLp 𝕜 p).symm_apply_eq.mpr (lpCountEquivLp_single 𝕜 p i c).symm

end GeneralLp

section HasSumBridge

variable {α E : Type*} [MeasurableSpace α] [MeasurableSingletonClass α] [Countable α]
  [NormedAddCommGroup E] {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- For `1 ≤ p < ∞`, every counting-measure `Lp` function is the unconditionally convergent sum
of its singleton indicator classes. -/
theorem hasSum_indicatorConstLp_singleton (hp : p ≠ ∞)
    (g : Lp E p (Measure.count : Measure α)) :
    HasSum (fun i : α ↦ indicatorConstLp p (measurableSet_singleton i) (by simp) (g i)) g := by
  classical
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le Fact.out).ne'
  let g' : lp (fun _ : α ↦ E) p :=
    ⟨⇑g, (memℓp_iff_eLpNorm_count_lt_top hp0).2 (Lp.eLpNorm_lt_top g)⟩
  have hlp := tendsto_iff_norm_sub_tendsto_zero.mp (lp.hasSum_single (p := p) hp g')
  rw [HasSum, tendsto_iff_norm_sub_tendsto_zero]
  refine hlp.congr fun s ↦ ?_
  let f₀ : α → Lp E p (Measure.count : Measure α) :=
    fun i ↦ indicatorConstLp p (measurableSet_singleton i) (by simp) (g i)
  let S : Lp E p (Measure.count : Measure α) := ∑ i ∈ s, f₀ i
  have hae : (⇑(S - g) : α → E) =ᵐ[Measure.count] ⇑((∑ i ∈ s, lp.single p i (g' i)) - g') := by
    filter_upwards [Lp.coeFn_sub S g, Lp.coeFn_fun_finsetSum s f₀] with x hx1 hx2
    have hsum_coe : ∀ t : Finset α, (⇑(∑ i ∈ t, lp.single p i (g' i)) : α → E) x =
        ∑ i ∈ t, (lp.single p i (g' i)) x := by
      intro t; induction t using Finset.cons_induction with
      | empty => simp
      | cons _ _ _ ih => simp only [Finset.sum_cons, lp.coeFn_add, Pi.add_apply, ih]
    rw [hx1, Pi.sub_apply, hx2, lp.coeFn_sub, Pi.sub_apply, hsum_coe s]
    congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hi := Measure.ae_count_iff.mp (indicatorConstLp_coeFn (p := p)
      (μ := (Measure.count : Measure α)) (hs := measurableSet_singleton i)
      (hμs := by simp) (c := g i)) x
    rw [hi, lp.single_apply]
    by_cases hxi : x = i
    · subst hxi; simp [g']
    · simp [Pi.single_eq_of_ne hxi, Set.indicator_of_notMem (Set.mem_singleton_iff.not.mpr hxi)]
  rw [eq_comm, Lp.norm_def, eLpNorm_congr_ae hae, lp.eLpNorm_count, toReal_eNorm]

end HasSumBridge

section InnerLp

variable {α : Type*} (𝕜 : Type*) {E : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
  [Countable α] [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

/-- `lpCountEquivLp` at `p = 2` preserves the Hilbert-space inner product. -/
theorem inner_lpCountEquivLp (f g : lp (fun _ : α ↦ E) 2) :
    ⟪lpCountEquivLp 𝕜 2 f, lpCountEquivLp 𝕜 2 g⟫_𝕜 = ⟪f, g⟫_𝕜 :=
  (lpCountEquivLp 𝕜 2).inner_map_map f g

/-- The inner product on `Lp E 2 (Measure.count : Measure α)` equals the unconditionally
convergent sum `∑' x : α, ⟪f x, g x⟫_𝕜`. -/
theorem inner_count_eq_tsum (f g : Lp E 2 (Measure.count : Measure α)) :
    ⟪f, g⟫_𝕜 = ∑' x : α, ⟪f x, g x⟫_𝕜 := by
  rw [← (lpCountEquivLp 𝕜 2).symm.inner_map_map f g, lp.inner_eq_tsum]
  simp_rw [lpCountEquivLp_symm_apply]

end InnerLp

end SequenceLpBridge

/-! ### 2. Pontryagin Dual of `ℤ^ι` and `UnitAddTorus ι` -/

section PontryaginTorusBridge

private lemma circle_coe_finset_prod {ι : Type*} (s : Finset ι) (f : ι → Circle) :
    ((∏ i ∈ s, f i : Circle) : ℂ) = ∏ i ∈ s, (f i : ℂ) := by
  let φ : Circle →* ℂ := { toFun := fun z ↦ (z : ℂ), map_one' := rfl, map_mul' := fun _ _ ↦ rfl }
  exact map_prod φ f s

variable {ι : Type*} [Fintype ι]

private lemma bijective_torusToDual :
    Function.Bijective (fun x : UnitAddTorus ι ↦
      ({ toFun := fun n : Multiplicative (ι → ℤ) ↦ ∏ i : ι, AddCircle.toCircle (n.toAdd i • x i)
         map_one' := by simp
         map_mul' := fun m n ↦ by
           simp only [toAdd_mul, Pi.add_apply, add_zsmul, AddCircle.toCircle_add,
             Finset.prod_mul_distrib]
         continuous_toFun := continuous_of_discreteTopology } :
        PontryaginDual (Multiplicative (ι → ℤ)))) := by
  classical
  refine ⟨fun x y hxy ↦ ?_, fun χ ↦ ?_⟩
  · ext i
    have hi := congrArg (fun φ : PontryaginDual (Multiplicative (ι → ℤ)) ↦
      φ (Multiplicative.ofAdd (Pi.single i (1 : ℤ) : ι → ℤ))) hxy
    have hprod (z : UnitAddTorus ι) :
        (∏ j : ι, AddCircle.toCircle ((Pi.single i (1 : ℤ) : ι → ℤ) j • z j)) =
          AddCircle.toCircle (z i) := by
      refine (Finset.prod_eq_single i (fun j _ hj ↦ ?_) (by simp)).trans (by simp)
      simp [Pi.single_eq_of_ne hj]
    change (∏ j : ι, AddCircle.toCircle ((Multiplicative.ofAdd
        (Pi.single i (1 : ℤ) : ι → ℤ)).toAdd j • x j)) =
      (∏ j : ι, AddCircle.toCircle ((Multiplicative.ofAdd
        (Pi.single i (1 : ℤ) : ι → ℤ)).toAdd j • y j)) at hi
    rw [toAdd_ofAdd, hprod x, hprod y] at hi; exact AddCircle.injective_toCircle one_ne_zero hi
  · let e := AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero
    let x : UnitAddTorus ι := fun i ↦
      e.symm (χ (Multiplicative.ofAdd (Pi.single i (1 : ℤ) : ι → ℤ)))
    refine ⟨x, PontryaginDual.ext fun n ↦ ?_⟩
    have hn : n = ∏ i ∈ Finset.univ, Multiplicative.ofAdd (Pi.single i (n.toAdd i) : ι → ℤ) := by
      rw [← ofAdd_sum, Finset.univ_sum_single, ofAdd_toAdd]
    conv_rhs => rw [hn]
    change (∏ i : ι, AddCircle.toCircle (n.toAdd i • x i)) =
      χ.toMonoidHom (∏ i ∈ Finset.univ, Multiplicative.ofAdd (Pi.single i (n.toAdd i) : ι → ℤ))
    rw [map_prod]; refine Finset.prod_congr rfl fun i _ ↦ ?_
    have hi : Multiplicative.ofAdd (Pi.single i (n.toAdd i) : ι → ℤ) =
        (Multiplicative.ofAdd (Pi.single i (1 : ℤ) : ι → ℤ)) ^ n.toAdd i := by
      rw [← ofAdd_zsmul]; congr 1; ext j
      by_cases hji : j = i
      · subst hji; simp
      · simp [Pi.single_eq_of_ne hji]
    change AddCircle.toCircle (n.toAdd i • x i) =
      χ.toMonoidHom (Multiplicative.ofAdd (Pi.single i (n.toAdd i) : ι → ℤ))
    rw [hi, map_zpow, AddCircle.toCircle_zsmul]; congr 1
    exact (AddCircle.homeomorphCircle_apply one_ne_zero (x i)).symm.trans
      (e.apply_symm_apply (χ (Multiplicative.ofAdd (Pi.single i (1 : ℤ) : ι → ℤ))))

private lemma continuous_torusToDual :
    Continuous (fun x : UnitAddTorus ι ↦
      ({ toFun := fun n : Multiplicative (ι → ℤ) ↦ ∏ i : ι, AddCircle.toCircle (n.toAdd i • x i)
         map_one' := by simp
         map_mul' := fun m n ↦ by
           simp only [toAdd_mul, Pi.add_apply, add_zsmul, AddCircle.toCircle_add,
             Finset.prod_mul_distrib]
         continuous_toFun := continuous_of_discreteTopology } :
        PontryaginDual (Multiplicative (ι → ℤ)))) := by
  refine ContinuousMonoidHom.continuous_of_continuous_uncurry _ ?_
  refine continuous_prod_of_discrete_right.mpr fun n ↦ ?_
  refine continuous_finsetProd Finset.univ fun i _ ↦ ?_
  exact AddCircle.continuous_toCircle.comp
    ((continuous_zsmul (n.toAdd i)).comp (continuous_apply i))

/-- Canonical homeomorphism identifying the Pontryagin dual
`PontryaginDual (Multiplicative (ι → ℤ))` with `UnitAddTorus ι`, matching character multiplication
with addition on `UnitAddTorus ι`. -/
def latticeDualEquivTorus :
    PontryaginDual (Multiplicative (ι → ℤ)) ≃ₜ UnitAddTorus ι :=
  (Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective
      (fun x : UnitAddTorus ι ↦
        ({ toFun := fun n : Multiplicative (ι → ℤ) ↦ ∏ i : ι, AddCircle.toCircle (n.toAdd i • x i)
           map_one' := by simp
           map_mul' := fun m n ↦ by
             simp only [toAdd_mul, Pi.add_apply, add_zsmul, AddCircle.toCircle_add,
               Finset.prod_mul_distrib]
           continuous_toFun := continuous_of_discreteTopology } :
          PontryaginDual (Multiplicative (ι → ℤ))))
      (by exact bijective_torusToDual (ι := ι)))
    (by exact continuous_torusToDual (ι := ι))).symm

/-- Explicit formula for `latticeDualEquivTorus.symm` on an element `x : UnitAddTorus ι`. -/
theorem latticeDualEquivTorus_symm_apply (x : UnitAddTorus ι) (n : Multiplicative (ι → ℤ)) :
    latticeDualEquivTorus.symm x n = ∏ i : ι, AddCircle.toCircle (n.toAdd i • x i) := rfl

/-- Character evaluation of `latticeDualEquivTorus.symm x` at `n : ι → ℤ` in `ℂ` is the
multivariate Fourier monomial `UnitAddTorus.mFourier n x`. -/
@[simp, grind =]
theorem coe_latticeDualEquivTorus_symm_apply (x : UnitAddTorus ι) (n : ι → ℤ) :
    (latticeDualEquivTorus.symm x (Multiplicative.ofAdd n) : ℂ) = UnitAddTorus.mFourier n x := by
  rw [latticeDualEquivTorus_symm_apply, toAdd_ofAdd]
  change (↑(∏ i : ι, AddCircle.toCircle (n i • x i)) : ℂ) = ∏ i : ι, _root_.fourier (n i) (x i)
  rw [circle_coe_finset_prod]; simp [_root_.fourier_apply]

/-- Complex-valued evaluation of any character `χ : PontryaginDual (Multiplicative (ι → ℤ))` at
`n` equals `UnitAddTorus.mFourier n (latticeDualEquivTorus χ)`. -/
theorem coe_eval_eq_mFourier_latticeDualEquivTorus
    (χ : PontryaginDual (Multiplicative (ι → ℤ))) (n : ι → ℤ) :
    (χ (Multiplicative.ofAdd n) : ℂ) = UnitAddTorus.mFourier n (latticeDualEquivTorus χ) := by
  conv_lhs => rw [← latticeDualEquivTorus.symm_apply_apply χ]
  exact coe_latticeDualEquivTorus_symm_apply (latticeDualEquivTorus χ) n

/-- Recovering `AddCircle.toCircle` of the `i`-th coordinate of `latticeDualEquivTorus χ`. -/
theorem toCircle_latticeDualEquivTorus_apply [DecidableEq ι]
    (χ : PontryaginDual (Multiplicative (ι → ℤ))) (i : ι) :
    AddCircle.toCircle (latticeDualEquivTorus χ i) =
      χ (Multiplicative.ofAdd (Pi.single i (1 : ℤ) : ι → ℤ)) := by
  have h := congrArg (fun φ : PontryaginDual (Multiplicative (ι → ℤ)) ↦
    φ (Multiplicative.ofAdd (Pi.single i (1 : ℤ) : ι → ℤ)))
    (latticeDualEquivTorus.symm_apply_apply χ)
  rw [latticeDualEquivTorus_symm_apply, toAdd_ofAdd] at h
  have hprod : (∏ j : ι, AddCircle.toCircle ((Pi.single i (1 : ℤ) : ι → ℤ) j •
      latticeDualEquivTorus χ j)) = AddCircle.toCircle (latticeDualEquivTorus χ i) := by
    refine (Finset.prod_eq_single i (fun j _ hj ↦ ?_) (by simp)).trans (by simp)
    simp [Pi.single_eq_of_ne hj]
  exact hprod.symm.trans h

/-- Explicit coordinate formula for `latticeDualEquivTorus χ i`. -/
theorem latticeDualEquivTorus_apply [DecidableEq ι]
    (χ : PontryaginDual (Multiplicative (ι → ℤ))) (i : ι) :
    latticeDualEquivTorus χ i =
      (AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero).symm
        (χ (Multiplicative.ofAdd (Pi.single i (1 : ℤ) : ι → ℤ))) := by
  apply AddCircle.injective_toCircle one_ne_zero; rw [toCircle_latticeDualEquivTorus_apply]
  have ha := AddCircle.homeomorphCircle_apply one_ne_zero
    ((AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero).symm
      (χ (Multiplicative.ofAdd (Pi.single i (1 : ℤ) : ι → ℤ))))
  rw [Homeomorph.apply_symm_apply] at ha; exact ha

/-- `latticeDualEquivTorus.symm` sends `0 : UnitAddTorus ι` to the trivial character `1`. -/
@[simp, grind =]
theorem latticeDualEquivTorus_symm_zero :
    latticeDualEquivTorus.symm (0 : UnitAddTorus ι) = 1 := by
  ext n
  change (latticeDualEquivTorus.symm 0 n : ℂ) = (1 : ℂ)
  rw [latticeDualEquivTorus_symm_apply, circle_coe_finset_prod]
  simp

/-- `latticeDualEquivTorus.symm` turns torus addition into character multiplication. -/
@[simp, grind =]
theorem latticeDualEquivTorus_symm_add (x y : UnitAddTorus ι) :
    latticeDualEquivTorus.symm (x + y) =
      latticeDualEquivTorus.symm x * latticeDualEquivTorus.symm y := by
  ext n
  change (latticeDualEquivTorus.symm (x + y) n : ℂ) =
    ((latticeDualEquivTorus.symm x) n : ℂ) * ((latticeDualEquivTorus.symm y) n : ℂ)
  simp only [latticeDualEquivTorus_symm_apply, Pi.add_apply, smul_add, AddCircle.toCircle_add,
    Finset.prod_mul_distrib, Circle.coe_mul]

/-- `latticeDualEquivTorus.symm` turns torus negation into character inversion. -/
@[simp, grind =]
theorem latticeDualEquivTorus_symm_neg (x : UnitAddTorus ι) :
    latticeDualEquivTorus.symm (-x) = (latticeDualEquivTorus.symm x)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← latticeDualEquivTorus_symm_add, neg_add_cancel,
    latticeDualEquivTorus_symm_zero])

/-- Topological group isomorphism identifying `PontryaginDual (Multiplicative (ι → ℤ))` with
`Multiplicative (UnitAddTorus ι)`. -/
def latticeDualMulEquivTorus :
    PontryaginDual (Multiplicative (ι → ℤ)) ≃ₜ* Multiplicative (UnitAddTorus ι) where
  toFun χ := Multiplicative.ofAdd (latticeDualEquivTorus χ)
  invFun x := latticeDualEquivTorus.symm (Multiplicative.toAdd x)
  left_inv χ := latticeDualEquivTorus.left_inv χ
  right_inv x := latticeDualEquivTorus.right_inv (Multiplicative.toAdd x)
  map_mul' χ ψ := by
    have h := congrArg latticeDualEquivTorus
      (latticeDualEquivTorus_symm_add (latticeDualEquivTorus χ) (latticeDualEquivTorus ψ))
    rw [latticeDualEquivTorus.symm_apply_apply, latticeDualEquivTorus.symm_apply_apply,
      latticeDualEquivTorus.apply_symm_apply] at h
    exact congrArg Multiplicative.ofAdd h.symm
  continuous_toFun := continuous_ofAdd.comp latticeDualEquivTorus.continuous
  continuous_invFun := latticeDualEquivTorus.symm.continuous.comp continuous_toAdd

/-- `latticeDualEquivTorus` sends the trivial character `1` to `0`. -/
@[simp, grind =]
theorem latticeDualEquivTorus_one :
    latticeDualEquivTorus (1 : PontryaginDual (Multiplicative (ι → ℤ))) = 0 :=
  congrArg Multiplicative.toAdd (map_one (latticeDualMulEquivTorus (ι := ι)))

/-- `latticeDualEquivTorus` turns character multiplication into torus addition. -/
@[simp, grind =]
theorem latticeDualEquivTorus_mul (χ ψ : PontryaginDual (Multiplicative (ι → ℤ))) :
    latticeDualEquivTorus (χ * ψ) = latticeDualEquivTorus χ + latticeDualEquivTorus ψ :=
  congrArg Multiplicative.toAdd (map_mul (latticeDualMulEquivTorus (ι := ι)) χ ψ)

/-- `latticeDualEquivTorus` turns character inversion into torus negation. -/
@[simp, grind =]
theorem latticeDualEquivTorus_inv (χ : PontryaginDual (Multiplicative (ι → ℤ))) :
    latticeDualEquivTorus χ⁻¹ = -latticeDualEquivTorus χ :=
  congrArg Multiplicative.toAdd (map_inv (latticeDualMulEquivTorus (ι := ι)) χ)

end PontryaginTorusBridge

/-! ### 3. Unitary Lattice Plancherel Isomorphism `latticeFourierEquiv` -/

section LatticePlancherelIso

variable {ι : Type*} [Fintype ι]

/-- Unitary lattice Plancherel isomorphism from `L²(ι → ℤ, Measure.count)` onto
`L²(UnitAddTorus ι, volume)`, sending the singleton indicator `1_{n}` to `x ↦ mFourier (-n) x`
so that convolution operators become multiplication by `measureFourier ν ∘ dual`. -/
def latticeFourierEquiv :
    Lp ℂ 2 (Measure.count : Measure (ι → ℤ)) ≃ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure (UnitAddTorus ι)) :=
  (lpCountEquivLp ℂ 2).symm.trans
    (({ toFun := fun f ↦ ⟨fun n ↦ f (-n),
          ((Equiv.summable_iff (Equiv.neg (ι → ℤ))).2 ((memℓp_gen_iff (by norm_num)).1 f.2)) |>
            (memℓp_gen_iff (by norm_num)).2⟩
        invFun := fun f ↦ ⟨fun n ↦ f (-n),
          ((Equiv.summable_iff (Equiv.neg (ι → ℤ))).2 ((memℓp_gen_iff (by norm_num)).1 f.2)) |>
            (memℓp_gen_iff (by norm_num)).2⟩
        map_add' := fun _ _ ↦ lp.ext rfl
        map_smul' := fun _ _ ↦ lp.ext rfl
        left_inv := fun f ↦ lp.ext (funext fun n ↦ by simp)
        right_inv := fun f ↦ lp.ext (funext fun n ↦ by simp)
        norm_map' := fun f ↦ by
          have hr : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
          rw [← Real.rpow_left_inj (norm_nonneg _) (norm_nonneg _) hr.ne',
            lp.norm_rpow_eq_tsum hr, lp.norm_rpow_eq_tsum hr]
          exact (Equiv.neg (ι → ℤ)).tsum_eq
            (fun n : ι → ℤ ↦ ‖f n‖ ^ (2 : ℝ≥0∞).toReal) } :
        lp (fun _ : ι → ℤ ↦ ℂ) 2 ≃ₗᵢ[ℂ] lp (fun _ : ι → ℤ ↦ ℂ) 2).trans
      ((TauCeti.castLpₗᵢ (𝕜 := ℂ)
        (TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle (d := ι))).trans
        (UnitAddTorus.mFourierBasis (d := ι)).repr).symm)

private lemma coeFn_castLp_volume (F : Lp ℂ 2 (volume : Measure (UnitAddTorus ι)))
    (x : UnitAddTorus ι) :
    (TauCeti.castLpₗᵢ (𝕜 := ℂ)
      (TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle (d := ι)) F) x = F x :=
  TauCeti.coeFn_castLpₗᵢ _ F x

/-- Inverse of `latticeFourierEquiv` recovers the `n`-th lattice value as the integral
`∫ x, UnitAddTorus.mFourier n x * F x`. -/
@[simp, grind =]
theorem latticeFourierEquiv_symm_apply
    (F : Lp ℂ 2 (volume : Measure (UnitAddTorus ι))) (n : ι → ℤ) :
    (latticeFourierEquiv.symm F) n = ∫ x : UnitAddTorus ι, UnitAddTorus.mFourier n x * F x := by
  have hcast := coeFn_castLp_volume F
  rw [latticeFourierEquiv, LinearIsometryEquiv.symm_trans, LinearIsometryEquiv.symm_trans,
    LinearIsometryEquiv.symm_symm, LinearIsometryEquiv.symm_symm,
    LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.trans_apply, lpCountEquivLp_apply]
  change (UnitAddTorus.mFourierBasis (d := ι)).repr
    (TauCeti.castLpₗᵢ (𝕜 := ℂ)
      (TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle (d := ι)) F) (-n) = _
  rw [UnitAddTorus.mFourierBasis_repr, TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only; rw [neg_neg, smul_eq_mul, hcast x]

/-- Inverse of `latticeFourierEquiv` at `n` equals `UnitAddTorus.mFourierCoeff F (-n)`. -/
theorem latticeFourierEquiv_symm_apply_eq_mFourierCoeff
    (F : Lp ℂ 2 (volume : Measure (UnitAddTorus ι))) (n : ι → ℤ) :
    (latticeFourierEquiv.symm F) n = UnitAddTorus.mFourierCoeff (⇑F) (-n) := by
  rw [latticeFourierEquiv_symm_apply, TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume]
  simp [neg_neg, smul_eq_mul]

/-- `latticeFourierEquiv` maps the singleton indicator `1_{n}` of mass `c` to
`c • mFourierLp 2 (-n)`. -/
@[simp, grind =]
theorem latticeFourierEquiv_single (n : ι → ℤ) (c : ℂ) :
    latticeFourierEquiv (indicatorConstLp 2 (measurableSet_singleton n) (by simp) c) =
      c • ContinuousMap.toLp 2 (volume : Measure (UnitAddTorus ι)) ℂ
        (UnitAddTorus.mFourier (-n)) := by
  rw [← latticeFourierEquiv.eq_symm_apply]; apply Lp.ext
  filter_upwards [indicatorConstLp_coeFn (p := 2) (μ := (Measure.count : Measure (ι → ℤ)))
    (hs := measurableSet_singleton n) (hμs := by simp) (c := c)] with m hm
  rw [hm, latticeFourierEquiv_symm_apply]
  have hint_eq : (∫ x : UnitAddTorus ι, UnitAddTorus.mFourier m x *
      (c • ContinuousMap.toLp 2 (volume : Measure (UnitAddTorus ι)) ℂ
        (UnitAddTorus.mFourier (-n))) x) =
      c * ∫ x : UnitAddTorus ι,
        conj (UnitAddTorus.mFourier (-m) x) * UnitAddTorus.mFourier (-n) x := by
    rw [← integral_const_mul]; refine integral_congr_ae ?_
    let fn := ContinuousMap.toLp 2 (volume : Measure (UnitAddTorus ι)) ℂ
      (UnitAddTorus.mFourier (-n))
    filter_upwards [Lp.coeFn_smul c fn, ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ)
      (volume : Measure (UnitAddTorus ι)) (UnitAddTorus.mFourier (-n))] with x h1 h2
    rw [h1, Pi.smul_apply, h2, smul_eq_mul, ← UnitAddTorus.mFourier_neg, neg_neg]; ring
  rw [hint_eq, TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle]
  have hortho := (orthonormal_iff_ite.mp (UnitAddTorus.orthonormal_mFourier (d := ι))) (-m) (-n)
  rw [ContinuousMap.inner_toLp] at hortho
  have hinner : ∫ x : UnitAddTorus ι,
      conj (UnitAddTorus.mFourier (-m) x) * UnitAddTorus.mFourier (-n) x
      ∂(Measure.pi fun _ : ι ↦ AddCircle.haarAddCircle) = if m = n then 1 else 0 := by
    convert hortho using 1
    · exact integral_congr_ae (ae_of_all _ fun x ↦ by simp [mul_comm])
    · simp [neg_inj]
  rw [hinner]
  by_cases hmn : m = n
  · subst hmn; simp
  · simp [hmn]

/-- `latticeFourierEquiv` preserves the complex `L²` inner product (Plancherel/Parseval). -/
@[grind =]
theorem inner_latticeFourierEquiv (f g : Lp ℂ 2 (Measure.count : Measure (ι → ℤ))) :
    ⟪latticeFourierEquiv f, latticeFourierEquiv g⟫_ℂ = ⟪f, g⟫_ℂ :=
  latticeFourierEquiv.inner_map_map f g

/-- `latticeFourierEquiv` preserves the `L²` norm. -/
theorem norm_latticeFourierEquiv (f : Lp ℂ 2 (Measure.count : Measure (ι → ℤ))) :
    ‖latticeFourierEquiv f‖ = ‖f‖ := latticeFourierEquiv.norm_map f

/-- Any `f : Lp ℂ 2 (Measure.count : Measure (ι → ℤ))` has unconditional Fourier expansion
`∑' n, f n • mFourierLp 2 (-n)` in `L²(UnitAddTorus ι)`. -/
theorem hasSum_latticeFourierEquiv (f : Lp ℂ 2 (Measure.count : Measure (ι → ℤ))) :
    HasSum (fun n : ι → ℤ ↦
      f n • ContinuousMap.toLp 2 (volume : Measure (UnitAddTorus ι)) ℂ
        (UnitAddTorus.mFourier (-n))) (latticeFourierEquiv f) := by
  have hsum := hasSum_indicatorConstLp_singleton (p := 2) ENNReal.ofNat_ne_top f
  have hmap := (latticeFourierEquiv.continuous.tendsto _).comp hsum
  simpa only [HasSum, Function.comp_def, map_sum, latticeFourierEquiv_single] using hmap

end LatticePlancherelIso

section

variable {ι : Type*} [Finite ι]

private def translateLpCLM (h : ι → ℤ) :
    Lp ℂ 2 (Measure.count : Measure (ι → ℤ)) →L[ℂ] Lp ℂ 2 (Measure.count : Measure (ι → ℤ)) :=
  { toFun := (Measure.count : Measure (ι → ℤ)).translateLp 2 h
    map_add' := fun f g ↦ ((Measure.count : Measure (ι → ℤ)).translateLp 2 h).map_add f g
    map_smul' := fun c f ↦ by
      have hmp := measurePreserving_add_right (Measure.count : Measure (ι → ℤ)) h
      apply Lp.ext
      filter_upwards [(Measure.count : Measure (ι → ℤ)).coeFn_translateLp h (c • f),
        Lp.coeFn_smul c ((Measure.count : Measure (ι → ℤ)).translateLp 2 h f),
        hmp.quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_smul c f),
        (Measure.count : Measure (ι → ℤ)).coeFn_translateLp h f] with x h1 h2 h3 h4
      simp only [Function.comp_apply, Pi.smul_apply, smul_eq_mul, RingHom.id_apply] at h1 h2 h3 h4 ⊢
      rw [h1, h3, h2, h4]
    cont := ((Measure.count : Measure (ι → ℤ)).translateLp 2 h).continuous }

private lemma translateLp_indicatorConstLp_singleton (h n : ι → ℤ) (c : ℂ) :
    (Measure.count : Measure (ι → ℤ)).translateLp 2 h
      (indicatorConstLp 2 (measurableSet_singleton n) (by simp) c) =
      indicatorConstLp 2 (measurableSet_singleton (n - h)) (by simp) c := by
  have hmp := measurePreserving_add_right (Measure.count : Measure (ι → ℤ)) h; apply Lp.ext
  filter_upwards [(Measure.count : Measure (ι → ℤ)).coeFn_translateLp h
      (indicatorConstLp 2 (measurableSet_singleton n) (by simp) c),
    hmp.quasiMeasurePreserving.ae_eq_comp
      (indicatorConstLp_coeFn (p := 2) (μ := (Measure.count : Measure (ι → ℤ)))
        (hs := measurableSet_singleton n) (hμs := by simp) (c := c)),
    indicatorConstLp_coeFn (p := 2) (μ := (Measure.count : Measure (ι → ℤ)))
      (hs := measurableSet_singleton (n - h)) (hμs := by simp) (c := c)] with x h1 h2 h3
  rw [h1, h2, h3]; simp only [Function.comp_apply]
  by_cases hx : x = n - h
  · simp [hx]
  · have hxh : x + h ≠ n := fun hEq ↦ hx (eq_sub_of_add_eq hEq)
    simp [Set.indicator_of_notMem (Set.mem_singleton_iff.not.mpr hx),
      Set.indicator_of_notMem (Set.mem_singleton_iff.not.mpr hxh)]

end

section LatticeTranslateFourier

variable {ι : Type*} [Fintype ι]

/-- Under `latticeFourierEquiv`, lattice translation `(Measure.count).translateLp 2 h` becomes
`L²` multiplication by `UnitAddTorus.mFourier h`. -/
theorem latticeFourierEquiv_translateLp (h : ι → ℤ)
    (f : Lp ℂ 2 (Measure.count : Measure (ι → ℤ))) :
    latticeFourierEquiv ((Measure.count : Measure (ι → ℤ)).translateLp 2 h f) =
      Lp.multiplicationOperator
        (ContinuousMap.toLp ∞ (volume : Measure (UnitAddTorus ι)) ℂ (UnitAddTorus.mFourier h))
        (latticeFourierEquiv f) := by
  let T₁ : Lp ℂ 2 (Measure.count : Measure (ι → ℤ)) →L[ℂ]
      Lp ℂ 2 (volume : Measure (UnitAddTorus ι)) :=
    latticeFourierEquiv.toLinearIsometry.toContinuousLinearMap ∘L translateLpCLM h
  let T₂ : Lp ℂ 2 (Measure.count : Measure (ι → ℤ)) →L[ℂ]
      Lp ℂ 2 (volume : Measure (UnitAddTorus ι)) :=
    Lp.multiplicationOperator
      (ContinuousMap.toLp ∞ (volume : Measure (UnitAddTorus ι)) ℂ (UnitAddTorus.mFourier h)) ∘L
      latticeFourierEquiv.toLinearIsometry.toContinuousLinearMap
  have hzero : T₁ - T₂ = 0 := by
    refine ContinuousLinearMap.eq_zero_of_apply_indicatorConstLp_singleton
      ENNReal.ofNat_ne_top (T₁ - T₂) fun n c ↦ ?_
    rw [sub_apply, sub_eq_zero]
    change latticeFourierEquiv ((Measure.count : Measure (ι → ℤ)).translateLp 2 h
        (indicatorConstLp 2 (measurableSet_singleton n) (by simp) c)) =
      Lp.multiplicationOperator
        (ContinuousMap.toLp ∞ (volume : Measure (UnitAddTorus ι)) ℂ (UnitAddTorus.mFourier h))
        (latticeFourierEquiv (indicatorConstLp 2 (measurableSet_singleton n) (by simp) c))
    rw [translateLp_indicatorConstLp_singleton, latticeFourierEquiv_single,
      latticeFourierEquiv_single]
    apply Lp.ext
    let mh := ContinuousMap.toLp ∞ (volume : Measure (UnitAddTorus ι)) ℂ (UnitAddTorus.mFourier h)
    let mn := ContinuousMap.toLp 2 (volume : Measure (UnitAddTorus ι)) ℂ
      (UnitAddTorus.mFourier (-n))
    let mnh := ContinuousMap.toLp 2 (volume : Measure (UnitAddTorus ι)) ℂ
      (UnitAddTorus.mFourier (-(n - h)))
    filter_upwards [Lp.multiplicationOperator_ae mh (c • mn),
      ContinuousMap.coeFn_toLp (p := ∞) (𝕜 := ℂ) (volume : Measure (UnitAddTorus ι))
        (UnitAddTorus.mFourier h),
      Lp.coeFn_smul c mn, ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ)
        (volume : Measure (UnitAddTorus ι)) (UnitAddTorus.mFourier (-n)),
      Lp.coeFn_smul c mnh, ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ)
        (volume : Measure (UnitAddTorus ι)) (UnitAddTorus.mFourier (-(n - h)))]
      with x hmul hmh hs1 hmn hs2 hnh
    rw [hs2, Pi.smul_apply, hnh, hmul, smul_eq_mul, hmh, hs1, Pi.smul_apply, hmn, smul_eq_mul,
      smul_eq_mul, show -(n - h) = h + (-n) from by abel, UnitAddTorus.mFourier_add]
    ring
  exact congrArg (fun L ↦ L f) (sub_eq_zero.mp hzero)

/-- Almost-everywhere pointwise version of `latticeFourierEquiv_translateLp`. -/
theorem latticeFourierEquiv_translateLp_ae (h : ι → ℤ)
    (f : Lp ℂ 2 (Measure.count : Measure (ι → ℤ))) :
    ⇑(latticeFourierEquiv ((Measure.count : Measure (ι → ℤ)).translateLp 2 h f)) =ᵐ[volume]
      fun x : UnitAddTorus ι ↦ UnitAddTorus.mFourier h x * latticeFourierEquiv f x := by
  rw [latticeFourierEquiv_translateLp]
  filter_upwards [Lp.multiplicationOperator_ae
      (ContinuousMap.toLp ∞ (volume : Measure (UnitAddTorus ι)) ℂ (UnitAddTorus.mFourier h))
      (latticeFourierEquiv f),
    ContinuousMap.coeFn_toLp (p := ∞) (𝕜 := ℂ) (volume : Measure (UnitAddTorus ι))
      (UnitAddTorus.mFourier h)] with x hmul hmh
  rw [hmul, smul_eq_mul, hmh]

end LatticeTranslateFourier

/-! ### 4. Fourier Multiplier Representation of `measureConvLp` on `ℤ^ι` -/

section LatticeConvolutionMultiplier

section
variable {ι : Type*} [Finite ι]

private lemma integrable_translateLp_count_neg (ν : Measure (ι → ℤ)) [IsFiniteMeasure ν]
    (g : Lp ℂ 2 (Measure.count : Measure (ι → ℤ))) :
    Integrable (fun y : ι → ℤ ↦ (Measure.count : Measure (ι → ℤ)).translateLp 2 (-y) g) ν :=
  Integrable.of_bound AEStronglyMeasurable.of_discrete ‖g‖
    (ae_of_all _ fun y ↦ by rw [((Measure.count : Measure (ι → ℤ)).translateLp 2 (-y)).norm_map])

end

variable {ι : Type*} [Fintype ι]

/-- Continuity of the Fourier–Stieltjes transform
`x ↦ measureFourier ν (latticeDualEquivTorus.symm x)` on `UnitAddTorus ι`. -/
theorem continuous_measureFourier_latticeDualEquivTorus
    (ν : Measure (ι → ℤ)) [IsFiniteMeasure ν] :
    Continuous fun x : UnitAddTorus ι ↦ measureFourier ν (latticeDualEquivTorus.symm x) := by
  have heq : (fun x : UnitAddTorus ι ↦ measureFourier ν (latticeDualEquivTorus.symm x)) =
      fun x : UnitAddTorus ι ↦ ∫ y : ι → ℤ, star (UnitAddTorus.mFourier y x) ∂ν := by
    funext x
    rw [measureFourier_apply]
    exact integral_congr_ae (ae_of_all _ fun y ↦ by
      simp only [coe_latticeDualEquivTorus_symm_apply])
  rw [heq]
  refine continuous_of_dominated (bound := fun _ : ι → ℤ ↦ (1 : ℝ))
    (fun _ ↦ AEStronglyMeasurable.of_discrete) (fun x ↦ ae_of_all _ fun y ↦ ?_)
    (integrable_const (1 : ℝ))
    (ae_of_all _ fun y ↦ continuous_star.comp (UnitAddTorus.mFourier y).continuous)
  rw [norm_star]
  exact ((UnitAddTorus.mFourier y).norm_coe_le_norm x).trans (by rw [UnitAddTorus.mFourier_norm])

/-- Fourier–Stieltjes multiplier of a finite measure `ν` on `ι → ℤ`, packaged as a continuous
function on `UnitAddTorus ι`. -/
def measureFourierTorus (ν : Measure (ι → ℤ)) [IsFiniteMeasure ν] : C(UnitAddTorus ι, ℂ) where
  toFun x := measureFourier ν (latticeDualEquivTorus.symm x)
  continuous_toFun := continuous_measureFourier_latticeDualEquivTorus ν

/-- Pointwise evaluation of `measureFourierTorus ν`. -/
@[simp, grind =]
theorem measureFourierTorus_apply (ν : Measure (ι → ℤ)) [IsFiniteMeasure ν]
    (x : UnitAddTorus ι) :
    measureFourierTorus ν x = measureFourier ν (latticeDualEquivTorus.symm x) :=
  rfl

/-- `measureFourierTorus` sends the reflected measure `ν.map Neg.neg` to the pointwise conjugate. -/
@[grind =]
theorem measureFourierTorus_map_neg (ν : Measure (ι → ℤ)) [IsFiniteMeasure ν]
    (x : UnitAddTorus ι) :
    measureFourierTorus (ν.map Neg.neg) x = star (measureFourierTorus ν x) := by
  rw [measureFourierTorus_apply, measureFourier_map_neg, measureFourierTorus_apply]

/-- `measureFourierTorus` of a Dirac mass at `y : ι → ℤ` is `star (mFourier y x)`. -/
@[grind =]
theorem measureFourierTorus_dirac (y : ι → ℤ) (x : UnitAddTorus ι) :
    measureFourierTorus (Measure.dirac y) x = star (UnitAddTorus.mFourier y x) := by
  rw [measureFourierTorus_apply, measureFourier_dirac, coe_latticeDualEquivTorus_symm_apply]

private lemma integrable_mFourier_neg (ν : Measure (ι → ℤ)) [IsFiniteMeasure ν] :
    Integrable (fun y : ι → ℤ ↦ UnitAddTorus.mFourier (-y)) ν :=
  Integrable.of_bound AEStronglyMeasurable.of_discrete (1 : ℝ)
    (ae_of_all _ fun y ↦ (UnitAddTorus.mFourier_norm (n := -y)).le)

private lemma integral_mFourier_neg_eq_measureFourierTorus
    (ν : Measure (ι → ℤ)) [IsFiniteMeasure ν] :
    ∫ y : ι → ℤ, UnitAddTorus.mFourier (-y) ∂ν = measureFourierTorus ν := by
  ext x
  have heval := (ContinuousMap.evalCLM ℂ x).integral_comp_comm (integrable_mFourier_neg ν)
  change (ContinuousMap.evalCLM ℂ x) (∫ y : ι → ℤ, UnitAddTorus.mFourier (-y) ∂ν) = _
  rw [← heval]
  simp only [ContinuousMap.evalCLM_apply, measureFourierTorus_apply, measureFourier_apply]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  simp only [coe_latticeDualEquivTorus_symm_apply, UnitAddTorus.mFourier_neg, RCLike.star_def]

/-- **Lattice Fourier convolution-multiplier theorem**: under `latticeFourierEquiv`, convolution
with a finite measure `ν` on `ι → ℤ` becomes `L²` multiplication by `measureFourierTorus ν`. -/
theorem latticeFourierEquiv_measureConvLp
    (ν : Measure (ι → ℤ)) [IsFiniteMeasure ν]
    (g : Lp ℂ 2 (Measure.count : Measure (ι → ℤ))) :
    latticeFourierEquiv (measureConvLp (p := 2) ENNReal.ofNat_ne_top ν Measure.count g) =
      Lp.multiplicationOperator
        (ContinuousMap.toLp ∞ (volume : Measure (UnitAddTorus ι)) ℂ (measureFourierTorus ν))
        (latticeFourierEquiv g) := by
  rw [measureConvLp_apply]
  have hcomm :=
    latticeFourierEquiv.toLinearIsometry.toContinuousLinearMap.integral_comp_comm
      (integrable_translateLp_count_neg ν g)
  simp only [LinearIsometry.coe_toContinuousLinearMap,
    LinearIsometryEquiv.coe_toLinearIsometry] at hcomm
  rw [← hcomm]
  have htr : (fun y : ι → ℤ ↦
      latticeFourierEquiv ((Measure.count : Measure (ι → ℤ)).translateLp 2 (-y) g)) =
      fun y : ι → ℤ ↦ Lp.multiplicationOperator (ContinuousMap.toLp ∞
        (volume : Measure (UnitAddTorus ι)) ℂ (UnitAddTorus.mFourier (-y)))
        (latticeFourierEquiv g) :=
    funext fun y ↦ latticeFourierEquiv_translateLp (-y) g
  rw [htr]
  let h := latticeFourierEquiv g
  let Φ : Lp ℂ ∞ (volume : Measure (UnitAddTorus ι)) →L[ℂ]
      Lp ℂ 2 (volume : Measure (UnitAddTorus ι)) :=
    LinearMap.mkContinuous
      { toFun := fun a ↦ Lp.multiplicationOperator a h
        map_add' := fun a b ↦ by simp
        map_smul' := fun c a ↦ by simp }
      ‖h‖ (fun a ↦ (Lp.norm_multiplicationOperator_apply_le a h).trans_eq (mul_comm _ _))
  let Ψ : C(UnitAddTorus ι, ℂ) →L[ℂ] Lp ℂ 2 (volume : Measure (UnitAddTorus ι)) :=
    Φ.comp (ContinuousMap.toLp ∞ (volume : Measure (UnitAddTorus ι)) ℂ)
  have hPsi := Ψ.integral_comp_comm (integrable_mFourier_neg ν)
  rwa [integral_mFourier_neg_eq_measureFourierTorus] at hPsi

/-- Almost-everywhere pointwise version of `latticeFourierEquiv_measureConvLp`. -/
theorem latticeFourierEquiv_measureConvLp_ae (ν : Measure (ι → ℤ)) [IsFiniteMeasure ν]
    (g : Lp ℂ 2 (Measure.count : Measure (ι → ℤ))) :
    ⇑(latticeFourierEquiv (measureConvLp (p := 2) ENNReal.ofNat_ne_top ν Measure.count g)) =ᵐ[
        volume] fun x : UnitAddTorus ι ↦
        measureFourier ν (latticeDualEquivTorus.symm x) * latticeFourierEquiv g x := by
  rw [latticeFourierEquiv_measureConvLp]
  filter_upwards [Lp.multiplicationOperator_ae (ContinuousMap.toLp ∞
      (volume : Measure (UnitAddTorus ι)) ℂ (measureFourierTorus ν)) (latticeFourierEquiv g),
    ContinuousMap.coeFn_toLp (p := ∞) (𝕜 := ℂ) (volume : Measure (UnitAddTorus ι))
      (measureFourierTorus ν)] with x hmul hmf
  rw [hmul, smul_eq_mul, hmf, measureFourierTorus_apply]

end LatticeConvolutionMultiplier

/-! ### 5. Plancherel Inner-Product, Loewner Order, and Exact Operator Norm on `ℤ^ι` -/

section PlancherelSpectralResults

section

variable {ι : Type*} [Finite ι]

private lemma one_eq_measureConvLp_dirac_zero :
    (1 : Lp ℂ 2 (Measure.count : Measure (ι → ℤ)) →L[ℂ]
      Lp ℂ 2 (Measure.count : Measure (ι → ℤ))) =
      measureConvLp (p := 2) ENNReal.ofNat_ne_top (Measure.dirac (0 : ι → ℤ))
        (Measure.count : Measure (ι → ℤ)) := by
  ext g
  rw [one_apply_eq_self, measureConvLp_apply, integral_dirac, neg_zero, Measure.translateLp_zero]

end

variable {ι : Type*} [Fintype ι]

private lemma norm_continuousMap_toLp_top (a : C(UnitAddTorus ι, ℂ)) :
    ‖ContinuousMap.toLp ∞ (volume : Measure (UnitAddTorus ι)) ℂ a‖ = ‖a‖ := by
  apply le_antisymm
  · have hle := (ContinuousMap.toLp (E := ℂ) ∞ (volume : Measure (UnitAddTorus ι)) ℂ).le_opNorm a
    have hnorm := ContinuousMap.toLp_norm_le (E := ℂ) (p := ∞)
      (volume : Measure (UnitAddTorus ι)) (𝕜 := ℂ)
    simp only [ENNReal.toReal_top, inv_zero, Real.rpow_zero] at hnorm
    exact hle.trans (mul_le_of_le_one_left (norm_nonneg a) hnorm)
  · refine (ContinuousMap.norm_le a (norm_nonneg _)).2 fun x₀ ↦ ?_
    by_contra! hlt
    let U : Set (UnitAddTorus ι) :=
      {x : UnitAddTorus ι |
        ‖ContinuousMap.toLp ∞ (volume : Measure (UnitAddTorus ι)) ℂ a‖ < ‖a x‖}
    have hUpos : 0 < (volume : Measure (UnitAddTorus ι)) U :=
      (isOpen_lt continuous_const a.continuous.norm).measure_pos volume ⟨x₀, hlt⟩
    have hae : ∀ᵐ x ∂(volume : Measure (UnitAddTorus ι)),
        ‖a x‖ ≤ ‖ContinuousMap.toLp ∞ (volume : Measure (UnitAddTorus ι)) ℂ a‖ := by
      let al := ContinuousMap.toLp ∞ (volume : Measure (UnitAddTorus ι)) ℂ a
      filter_upwards [ContinuousMap.coeFn_toLp (p := ∞) (𝕜 := ℂ)
          (volume : Measure (UnitAddTorus ι)) a,
        ae_le_eLpNormEssSup (f := ⇑al) (μ := (volume : Measure (UnitAddTorus ι)))] with x hcoe hb
      rw [← hcoe]; refine eNorm_le_iff_norm_le.mp ?_
      rw [Lp.eNorm_def, eLpNorm_exponent_top (Lp.aestronglyMeasurable _)]; exact hb
    have hzero : (volume : Measure (UnitAddTorus ι)) U = 0 := by
      rw [ae_iff] at hae; simpa [U, not_le] using hae
    exact hUpos.ne' hzero

private lemma continuousMap_toLp_top_one :
    ContinuousMap.toLp ∞ (volume : Measure (UnitAddTorus ι)) ℂ (1 : C(UnitAddTorus ι, ℂ)) =
      (1 : Lp ℂ ∞ (volume : Measure (UnitAddTorus ι))) := by
  apply Lp.ext
  filter_upwards [ContinuousMap.coeFn_toLp (p := ∞) (𝕜 := ℂ) (volume : Measure (UnitAddTorus ι))
      (1 : C(UnitAddTorus ι, ℂ)),
    Lp.coeFn_one (E := ℂ) (μ := (volume : Measure (UnitAddTorus ι)))] with x h1 h2
  rw [h1, h2, ContinuousMap.one_apply, Pi.one_apply]

private lemma continuousMap_toLp_top_pow (a : C(UnitAddTorus ι, ℂ)) (k : ℕ) :
    ContinuousMap.toLp ∞ (volume : Measure (UnitAddTorus ι)) ℂ (a ^ k) =
      (ContinuousMap.toLp ∞ (volume : Measure (UnitAddTorus ι)) ℂ a) ^ k := by
  induction k with
  | zero => simp [continuousMap_toLp_top_one]
  | succ k _ =>
    apply Lp.ext
    filter_upwards [ContinuousMap.coeFn_toLp (p := ∞) (𝕜 := ℂ) (volume : Measure (UnitAddTorus ι))
        (a ^ (k + 1)),
      Lp.coeFn_pow (ContinuousMap.toLp ∞ (volume : Measure (UnitAddTorus ι)) ℂ a) (k + 1),
      ContinuousMap.coeFn_toLp (p := ∞) (𝕜 := ℂ) (volume : Measure (UnitAddTorus ι)) a]
      with x h1 h2 h3
    rw [h1, h2, ContinuousMap.coe_pow, Pi.pow_apply, Pi.pow_apply, h3]

private lemma norm_eq_iSup_of_intertwine
    (T : Lp ℂ 2 (Measure.count : Measure (ι → ℤ)) →L[ℂ]
      Lp ℂ 2 (Measure.count : Measure (ι → ℤ)))
    (a : C(UnitAddTorus ι, ℂ))
    (hT : ∀ g, latticeFourierEquiv (T g) =
      Lp.multiplicationOperator
        (ContinuousMap.toLp ∞ (volume : Measure (UnitAddTorus ι)) ℂ a)
        (latticeFourierEquiv g)) :
    ‖T‖ = ⨆ x : UnitAddTorus ι, ‖a x‖ := by
  let M := Lp.multiplicationOperator (E := ℂ)
    (ContinuousMap.toLp ∞ (volume : Measure (UnitAddTorus ι)) ℂ a)
  have hTM : ‖T‖ = ‖M‖ := by
    apply le_antisymm
    · refine ContinuousLinearMap.opNorm_le_bound T (norm_nonneg M) fun g ↦ ?_
      calc ‖T g‖ = ‖latticeFourierEquiv (T g)‖ := (norm_latticeFourierEquiv (T g)).symm
        _ = ‖M (latticeFourierEquiv g)‖ := by rw [hT g]
        _ ≤ ‖M‖ * ‖latticeFourierEquiv g‖ := M.le_opNorm _
        _ = ‖M‖ * ‖g‖ := by rw [norm_latticeFourierEquiv]
    · refine ContinuousLinearMap.opNorm_le_bound M (norm_nonneg T) fun F ↦ ?_
      have hF := hT (latticeFourierEquiv.symm F)
      rw [latticeFourierEquiv.apply_symm_apply] at hF
      calc ‖M F‖ = ‖latticeFourierEquiv (T (latticeFourierEquiv.symm F))‖ := by rw [← hF]
        _ = ‖T (latticeFourierEquiv.symm F)‖ := norm_latticeFourierEquiv _
        _ ≤ ‖T‖ * ‖latticeFourierEquiv.symm F‖ := T.le_opNorm _
        _ = ‖T‖ * ‖F‖ := by rw [latticeFourierEquiv.symm.norm_map]
  rw [hTM, Lp.norm_multiplicationOperator, norm_continuousMap_toLp_top,
    ContinuousMap.norm_eq_iSup_norm]

private lemma inner_multiplicationOperator_eq_integral
    (a : C(UnitAddTorus ι, ℂ)) (u v : Lp ℂ 2 (volume : Measure (UnitAddTorus ι))) :
    ⟪u, Lp.multiplicationOperator
        (ContinuousMap.toLp ∞ (volume : Measure (UnitAddTorus ι)) ℂ a) v⟫_ℂ =
      ∫ x : UnitAddTorus ι, a x * (conj (u x) * v x) := by
  rw [L2.inner_def]; refine integral_congr_ae ?_
  filter_upwards [Lp.multiplicationOperator_ae
      (ContinuousMap.toLp ∞ (volume : Measure (UnitAddTorus ι)) ℂ a) v,
    ContinuousMap.coeFn_toLp (p := ∞) (𝕜 := ℂ) (volume : Measure (UnitAddTorus ι)) a]
    with x hmul ha
  rw [RCLike.inner_apply', hmul, smul_eq_mul, ha]; ring

private lemma exists_setIntegral_lt_zero_of_continuous {g : UnitAddTorus ι → ℝ} (hg : Continuous g)
    {x₀ : UnitAddTorus ι} (hx₀ : g x₀ < 0) :
    ∃ U : Set (UnitAddTorus ι), MeasurableSet U ∧ (volume : Measure (UnitAddTorus ι)) U ≠ ∞ ∧
      ∫ x in U, g x < 0 := by
  let U : Set (UnitAddTorus ι) := {x : UnitAddTorus ι | g x < 0}
  have hUopen : IsOpen U := isOpen_lt hg continuous_const
  have hUmeas : MeasurableSet U := hUopen.measurableSet
  have hint : IntegrableOn (fun x ↦ -g x) U volume :=
    (hg.neg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).integrableOn
  have hnn : 0 ≤ᵐ[volume.restrict U] (fun x ↦ -g x) :=
    (ae_restrict_mem hUmeas).mono fun _ hx ↦ neg_nonneg.mpr (le_of_lt hx)
  have hpos : 0 < ∫ x in U, -g x := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae hnn hint]
    exact (hUopen.measure_pos volume ⟨x₀, hx₀⟩).trans_le
      (measure_mono fun _ hx ↦ ⟨neg_ne_zero.mpr (ne_of_lt hx), hx⟩)
  refine ⟨U, hUmeas, measure_ne_top volume U, ?_⟩
  rw [integral_neg] at hpos; linarith

private lemma inner_multiplicationOperator_indicatorConstLp (a : C(UnitAddTorus ι, ℂ))
    {U : Set (UnitAddTorus ι)} (hU : MeasurableSet U)
    (hUfin : (volume : Measure (UnitAddTorus ι)) U ≠ ∞) :
    ⟪indicatorConstLp 2 hU hUfin (1 : ℂ),
        Lp.multiplicationOperator
          (ContinuousMap.toLp ∞ (volume : Measure (UnitAddTorus ι)) ℂ a)
          (indicatorConstLp 2 hU hUfin (1 : ℂ))⟫_ℂ =
      ∫ x in U, a x := by
  rw [inner_multiplicationOperator_eq_integral, ← integral_indicator hU]
  refine integral_congr_ae ?_
  filter_upwards [indicatorConstLp_coeFn (p := 2) (μ := (volume : Measure (UnitAddTorus ι)))
      (hs := hU) (hμs := hUfin) (c := (1 : ℂ))] with x hx
  rw [hx]; by_cases hxU : x ∈ U <;> simp [hxU, Set.indicator_of_notMem]

private lemma isSelfAdjoint_multiplicationOperator_iff
    (a : C(UnitAddTorus ι, ℂ)) :
    IsSelfAdjoint (Lp.multiplicationOperator (E := ℂ)
      (ContinuousMap.toLp ∞ (volume : Measure (UnitAddTorus ι)) ℂ a)) ↔
      ∀ x : UnitAddTorus ι, (a x).im = 0 := by
  let M := Lp.multiplicationOperator (E := ℂ)
    (ContinuousMap.toLp ∞ (volume : Measure (UnitAddTorus ι)) ℂ a)
  constructor
  · intro hsa x₀
    have hsym := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hsa
    have him0 (U : Set (UnitAddTorus ι)) (hU : MeasurableSet U)
        (hUfin : (volume : Measure (UnitAddTorus ι)) U ≠ ∞) :
        ∫ x in U, (a x).im = 0 := by
      let f := indicatorConstLp 2 hU hUfin (1 : ℂ)
      have hinner : conj ⟪f, M f⟫_ℂ = ⟪f, M f⟫_ℂ := by rw [inner_conj_symm]; exact hsym f f
      have him_c : (⟪f, M f⟫_ℂ).im = 0 := Complex.conj_eq_iff_im.mp hinner
      rw [inner_multiplicationOperator_indicatorConstLp a hU hUfin] at him_c
      have hint_a : IntegrableOn a U volume :=
        (a.continuous.integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)).integrableOn
      have hcomm := Complex.imCLM.integral_comp_comm hint_a
      change Complex.imCLM (∫ x in U, a x) = 0 at him_c
      rwa [← hcomm] at him_c
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · obtain ⟨U, hU, hUfin, hneg⟩ :=
        exists_setIntegral_lt_zero_of_continuous (Complex.continuous_im.comp a.continuous) hlt
      exact hneg.ne (him0 U hU hUfin)
    · obtain ⟨U, hU, hUfin, hneg⟩ := exists_setIntegral_lt_zero_of_continuous
        (Complex.continuous_im.comp a.continuous).neg (neg_lt_zero.mpr hgt)
      rw [show (fun x ↦ (-Complex.im ∘ ⇑a) x) = fun x ↦ -(a x).im from rfl, integral_neg,
        him0 U hU hUfin, neg_zero] at hneg
      exact lt_irrefl (0 : ℝ) hneg
  · intro him
    rw [IsSelfAdjoint, ContinuousLinearMap.star_eq_adjoint, Lp.adjoint_multiplicationOperator]
    congr 1; apply Lp.ext
    filter_upwards [Lp.coeFn_star
        (ContinuousMap.toLp ∞ (volume : Measure (UnitAddTorus ι)) ℂ a),
      ContinuousMap.coeFn_toLp (p := ∞) (𝕜 := ℂ) (volume : Measure (UnitAddTorus ι)) a]
      with x hst ha
    rw [hst, Pi.star_apply, ha, RCLike.star_def, Complex.conj_eq_iff_im.mpr (him x)]

private lemma nonneg_multiplicationOperator_iff
    (a : C(UnitAddTorus ι, ℂ)) :
    (0 : Lp ℂ 2 (volume : Measure (UnitAddTorus ι)) →L[ℂ]
      Lp ℂ 2 (volume : Measure (UnitAddTorus ι))) ≤
      Lp.multiplicationOperator
        (ContinuousMap.toLp ∞ (volume : Measure (UnitAddTorus ι)) ℂ a) ↔
      ∀ x : UnitAddTorus ι, 0 ≤ a x := by
  let M := Lp.multiplicationOperator (E := ℂ)
    (ContinuousMap.toLp ∞ (volume : Measure (UnitAddTorus ι)) ℂ a)
  constructor
  · intro hle x₀
    have hpos : M.IsPositive := ContinuousLinearMap.nonneg_iff_isPositive.mp hle
    have him : ∀ x : UnitAddTorus ι, (a x).im = 0 :=
      (isSelfAdjoint_multiplicationOperator_iff a).mp hpos.isSelfAdjoint
    have hre0 (U : Set (UnitAddTorus ι)) (hU : MeasurableSet U)
        (hUfin : (volume : Measure (UnitAddTorus ι)) U ≠ ∞) :
        0 ≤ ∫ x in U, (a x).re := by
      have hinner' : 0 ≤ ⟪indicatorConstLp 2 hU hUfin (1 : ℂ),
          M (indicatorConstLp 2 hU hUfin (1 : ℂ))⟫_ℂ := by
        rw [← inner_conj_symm]; exact star_nonneg_iff.mpr (hpos.inner_nonneg_left _)
      rw [inner_multiplicationOperator_indicatorConstLp a hU hUfin] at hinner'
      have hint_a : IntegrableOn a U volume :=
        (a.continuous.integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)).integrableOn
      have hre_ge := (Complex.nonneg_iff.mp hinner').1
      change 0 ≤ Complex.reCLM (∫ x in U, a x) at hre_ge
      rwa [← Complex.reCLM.integral_comp_comm hint_a] at hre_ge
    refine Complex.nonneg_iff.mpr ⟨?_, (him x₀).symm⟩
    by_contra! hlt
    obtain ⟨U, hU, hUfin, hneg⟩ :=
      exists_setIntegral_lt_zero_of_continuous (Complex.continuous_re.comp a.continuous) hlt
    exact (not_le_of_gt hneg) (hre0 U hU hUfin)
  · intro ha
    rw [ContinuousLinearMap.nonneg_iff_isPositive, ContinuousLinearMap.isPositive_iff_complex]
    intro f
    have hinner : ⟪M f, f⟫_ℂ = ∫ x : UnitAddTorus ι, (((a x).re * ‖f x‖ ^ 2 : ℝ) : ℂ) := by
      rw [← inner_conj_symm (M f) f, inner_multiplicationOperator_eq_integral]
      change (starRingEnd ℂ) (∫ x, a x * (conj (f x) * f x)) = _
      rw [← integral_conj]
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      dsimp only
      have hax : a x = ((a x).re : ℂ) :=
        Complex.ext rfl (by simp [(Complex.nonneg_iff.mp (ha x)).2])
      conv_lhs => rw [map_mul, hax, Complex.conj_ofReal, ← Complex.normSq_eq_conj_mul_self,
        Complex.normSq_eq_norm_sq, Complex.conj_ofReal]
      rw [← Complex.ofReal_mul]
    rw [hinner]
    have hint_re : Integrable (fun x : UnitAddTorus ι ↦ (a x).re * ‖f x‖ ^ 2) volume := by
      have hint2 : Integrable (fun x : UnitAddTorus ι ↦ ‖f x‖ ^ 2) volume := by
        simpa [← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self] using
          (L2.integrable_inner (𝕜 := ℂ) f f).norm
      refine Integrable.mono' (hint2.const_mul ‖a‖) ?_ (ae_of_all _ fun x ↦ ?_)
      · exact ((Complex.continuous_re.comp a.continuous).aestronglyMeasurable.mul
          ((Lp.aestronglyMeasurable f).norm.aemeasurable.pow_const 2).aestronglyMeasurable)
      · rw [Real.norm_of_nonneg (mul_nonneg (Complex.nonneg_iff.mp (ha x)).1 (sq_nonneg _))]
        exact mul_le_mul_of_nonneg_right
          ((Complex.re_le_norm (a x)).trans (a.norm_coe_le_norm x)) (sq_nonneg _)
    have hreal : (∫ x : UnitAddTorus ι, (((a x).re * ‖f x‖ ^ 2 : ℝ) : ℂ)) =
        ((∫ x : UnitAddTorus ι, (a x).re * ‖f x‖ ^ 2 : ℝ) : ℂ) :=
      Complex.ofRealCLM.integral_comp_comm hint_re
    rw [hreal]
    exact ⟨by simp,
      integral_nonneg fun x ↦ mul_nonneg (Complex.nonneg_iff.mp (ha x)).1 (sq_nonneg _)⟩

private lemma isSelfAdjoint_iff_im_eq_zero_of_intertwine
    (T : Lp ℂ 2 (Measure.count : Measure (ι → ℤ)) →L[ℂ]
      Lp ℂ 2 (Measure.count : Measure (ι → ℤ)))
    (a : C(UnitAddTorus ι, ℂ))
    (hT : ∀ g, latticeFourierEquiv (T g) = Lp.multiplicationOperator
      (ContinuousMap.toLp ∞ (volume : Measure (UnitAddTorus ι)) ℂ a) (latticeFourierEquiv g)) :
    IsSelfAdjoint T ↔ ∀ x : UnitAddTorus ι, (a x).im = 0 := by
  set M := Lp.multiplicationOperator (E := ℂ)
    (ContinuousMap.toLp ∞ (volume : Measure (UnitAddTorus ι)) ℂ a)
  have hsym : (T : Lp ℂ 2 (Measure.count : Measure (ι → ℤ)) →ₗ[ℂ] _).IsSymmetric ↔
      (M : Lp ℂ 2 (volume : Measure (UnitAddTorus ι)) →ₗ[ℂ] _).IsSymmetric := by
    have heq (u v) :
        ⟪M u, v⟫_ℂ = ⟪T (latticeFourierEquiv.symm u), latticeFourierEquiv.symm v⟫_ℂ := by
      have hu := hT (latticeFourierEquiv.symm u); rw [latticeFourierEquiv.apply_symm_apply] at hu
      rw [← hu, ← latticeFourierEquiv.apply_symm_apply v, inner_latticeFourierEquiv,
        latticeFourierEquiv.apply_symm_apply]
    constructor
    · intro h u v; change ⟪M u, v⟫_ℂ = ⟪u, M v⟫_ℂ
      calc ⟪M u, v⟫_ℂ
          = ⟪T (latticeFourierEquiv.symm u), latticeFourierEquiv.symm v⟫_ℂ := heq u v
        _ = ⟪latticeFourierEquiv.symm u, T (latticeFourierEquiv.symm v)⟫_ℂ := h _ _
        _ = starRingEnd ℂ ⟪T (latticeFourierEquiv.symm v), latticeFourierEquiv.symm u⟫_ℂ :=
            (inner_conj_symm _ _).symm
        _ = starRingEnd ℂ ⟪M v, u⟫_ℂ := by rw [heq v u]
        _ = ⟪u, M v⟫_ℂ := inner_conj_symm _ _
    · intro h f g; change ⟪T f, g⟫_ℂ = ⟪f, T g⟫_ℂ
      have hfg : ⟪M (latticeFourierEquiv f), latticeFourierEquiv g⟫_ℂ =
          ⟪latticeFourierEquiv f, M (latticeFourierEquiv g)⟫_ℂ := h _ _
      simpa only [← hT, inner_latticeFourierEquiv] using hfg
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric, hsym,
    ← ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  exact isSelfAdjoint_multiplicationOperator_iff a

private lemma nonneg_iff_nonneg_of_intertwine
    (T : Lp ℂ 2 (Measure.count : Measure (ι → ℤ)) →L[ℂ]
      Lp ℂ 2 (Measure.count : Measure (ι → ℤ)))
    (a : C(UnitAddTorus ι, ℂ))
    (hT : ∀ g, latticeFourierEquiv (T g) = Lp.multiplicationOperator
      (ContinuousMap.toLp ∞ (volume : Measure (UnitAddTorus ι)) ℂ a) (latticeFourierEquiv g)) :
    (0 : Lp ℂ 2 (Measure.count : Measure (ι → ℤ)) →L[ℂ]
      Lp ℂ 2 (Measure.count : Measure (ι → ℤ))) ≤ T ↔ ∀ x : UnitAddTorus ι, 0 ≤ a x := by
  set M := Lp.multiplicationOperator (E := ℂ)
    (ContinuousMap.toLp ∞ (volume : Measure (UnitAddTorus ι)) ℂ a)
  have hpos : T.IsPositive ↔ M.IsPositive := by
    rw [ContinuousLinearMap.isPositive_iff_complex, ContinuousLinearMap.isPositive_iff_complex]
    refine ⟨fun h F ↦ ?_, fun h g ↦ ?_⟩
    · have hF : latticeFourierEquiv (T (latticeFourierEquiv.symm F)) = M F := by
        simpa [latticeFourierEquiv.apply_symm_apply] using hT (latticeFourierEquiv.symm F)
      simpa only [← hF, ← inner_latticeFourierEquiv, latticeFourierEquiv.apply_symm_apply] using
        h (latticeFourierEquiv.symm F)
    · simpa only [← hT g, inner_latticeFourierEquiv] using h (latticeFourierEquiv g)
  rw [ContinuousLinearMap.nonneg_iff_isPositive, hpos, ← ContinuousLinearMap.nonneg_iff_isPositive]
  exact nonneg_multiplicationOperator_iff a

private lemma latticeFourierEquiv_sub_measureConvLp
    (ν₁ ν₂ : Measure (ι → ℤ)) [IsFiniteMeasure ν₁] [IsFiniteMeasure ν₂]
    (g : Lp ℂ 2 (Measure.count : Measure (ι → ℤ))) :
    latticeFourierEquiv
      ((measureConvLp (p := 2) ENNReal.ofNat_ne_top ν₁ (Measure.count : Measure (ι → ℤ)) -
        measureConvLp (p := 2) ENNReal.ofNat_ne_top ν₂ (Measure.count : Measure (ι → ℤ))) g) =
      Lp.multiplicationOperator
        (ContinuousMap.toLp ∞ (volume : Measure (UnitAddTorus ι)) ℂ
          (measureFourierTorus ν₁ - measureFourierTorus ν₂))
        (latticeFourierEquiv g) := by
  have hsub : ContinuousMap.toLp ∞ (volume : Measure (UnitAddTorus ι)) ℂ
      (measureFourierTorus ν₁ - measureFourierTorus ν₂) =
      ContinuousMap.toLp ∞ (volume : Measure (UnitAddTorus ι)) ℂ (measureFourierTorus ν₁) +
        (-1 : ℂ) • ContinuousMap.toLp ∞ (volume : Measure (UnitAddTorus ι)) ℂ
          (measureFourierTorus ν₂) := by
    rw [map_sub, sub_eq_add_neg, neg_one_smul]
  rw [sub_apply, map_sub, latticeFourierEquiv_measureConvLp, latticeFourierEquiv_measureConvLp,
    hsub, Lp.multiplicationOperator_add, Lp.multiplicationOperator_smul, add_apply, smul_apply,
    neg_one_smul, ← sub_eq_add_neg]

/-- **Plancherel inner-product formula (right slot)** for `measureConvLp` on `ι → ℤ`. -/
theorem inner_measureConvLp_lattice_eq
    (ν : Measure (ι → ℤ)) [IsFiniteMeasure ν]
    (f g : Lp ℂ 2 (Measure.count : Measure (ι → ℤ))) :
    ⟪f, measureConvLp (p := 2) ENNReal.ofNat_ne_top ν Measure.count g⟫_ℂ =
      ∫ x : UnitAddTorus ι,
        measureFourier ν (latticeDualEquivTorus.symm x) *
          (conj (latticeFourierEquiv f x) * latticeFourierEquiv g x) := by
  rw [← inner_latticeFourierEquiv f, latticeFourierEquiv_measureConvLp,
    inner_multiplicationOperator_eq_integral]
  simp only [measureFourierTorus_apply]

/-- **Plancherel inner-product formula (left slot)** for `measureConvLp` on `ι → ℤ`. -/
theorem inner_measureConvLp_lattice_left_eq
    (ν : Measure (ι → ℤ)) [IsFiniteMeasure ν]
    (f g : Lp ℂ 2 (Measure.count : Measure (ι → ℤ))) :
    ⟪measureConvLp (p := 2) ENNReal.ofNat_ne_top ν Measure.count f, g⟫_ℂ =
      ∫ x : UnitAddTorus ι,
        star (measureFourier ν (latticeDualEquivTorus.symm x)) *
          (conj (latticeFourierEquiv f x) * latticeFourierEquiv g x) := by
  rw [← inner_conj_symm, inner_measureConvLp_lattice_eq]
  change (starRingEnd ℂ) (∫ x : UnitAddTorus ι,
      measureFourier ν (latticeDualEquivTorus.symm x) *
        (conj (latticeFourierEquiv g x) * latticeFourierEquiv f x)) = _
  rw [← integral_conj]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only; simp only [map_mul, Complex.conj_conj, RCLike.star_def]; ring

/-- **Plancherel `L²` norm identity** for `measureConvLp` on `ι → ℤ`. -/
theorem norm_measureConvLp_lattice_apply_sq
    (ν : Measure (ι → ℤ)) [IsFiniteMeasure ν]
    (g : Lp ℂ 2 (Measure.count : Measure (ι → ℤ))) :
    ‖measureConvLp (p := 2) ENNReal.ofNat_ne_top ν Measure.count g‖ ^ 2 =
      ∫ x : UnitAddTorus ι,
        ‖measureFourier ν (latticeDualEquivTorus.symm x)‖ ^ 2 * ‖latticeFourierEquiv g x‖ ^ 2 := by
  rw [← norm_latticeFourierEquiv, latticeFourierEquiv_measureConvLp,
    norm_sq_eq_re_inner (𝕜 := ℂ), L2.inner_def]
  let mf := Lp.multiplicationOperator
    (ContinuousMap.toLp ∞ (volume : Measure (UnitAddTorus ι)) ℂ (measureFourierTorus ν))
    (latticeFourierEquiv g)
  have hre := Complex.reCLM.integral_comp_comm (L2.integrable_inner (𝕜 := ℂ) mf mf)
  change Complex.reCLM (∫ x : UnitAddTorus ι, _) = _; rw [← hre]
  refine integral_congr_ae ?_
  filter_upwards [Lp.multiplicationOperator_ae
      (ContinuousMap.toLp ∞ (volume : Measure (UnitAddTorus ι)) ℂ (measureFourierTorus ν))
      (latticeFourierEquiv g),
    ContinuousMap.coeFn_toLp (p := ∞) (𝕜 := ℂ) (volume : Measure (UnitAddTorus ι))
      (measureFourierTorus ν)] with x hmul hmf
  rw [Complex.reCLM_apply, RCLike.inner_apply', hmul, smul_eq_mul, hmf, measureFourierTorus_apply,
    ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re, Complex.normSq_eq_norm_sq, norm_mul,
    mul_pow]

/-- Exact characterization of self-adjointness of `measureConvLp` on `ι → ℤ` in terms of
real-valuedness of `measureFourier ν`. -/
theorem isSelfAdjoint_measureConvLp_lattice_iff (ν : Measure (ι → ℤ)) [IsFiniteMeasure ν] :
    IsSelfAdjoint
        (measureConvLp (p := 2) ENNReal.ofNat_ne_top ν (Measure.count : Measure (ι → ℤ))) ↔
      ∀ x : UnitAddTorus ι, (measureFourier ν (latticeDualEquivTorus.symm x)).im = 0 :=
  isSelfAdjoint_iff_im_eq_zero_of_intertwine _ (measureFourierTorus ν)
    (latticeFourierEquiv_measureConvLp ν)

/-- Exact characterization of Loewner positivity (`0 ≤ T_ν`) of `measureConvLp` on `ι → ℤ`
in terms of pointwise complex-order nonnegativity of `measureFourier ν`. -/
theorem measureConvLp_lattice_nonneg_iff (ν : Measure (ι → ℤ)) [IsFiniteMeasure ν] :
    (0 : Lp ℂ 2 (Measure.count : Measure (ι → ℤ)) →L[ℂ]
      Lp ℂ 2 (Measure.count : Measure (ι → ℤ))) ≤
      measureConvLp (p := 2) ENNReal.ofNat_ne_top ν (Measure.count : Measure (ι → ℤ)) ↔
      ∀ x : UnitAddTorus ι, 0 ≤ measureFourier ν (latticeDualEquivTorus.symm x) :=
  nonneg_iff_nonneg_of_intertwine _ (measureFourierTorus ν)
    (latticeFourierEquiv_measureConvLp ν)

/-- **Loewner order equivalence on `UnitAddTorus ι`**: `T_{ν₁} ≤ T_{ν₂}` on `L²(ι → ℤ)` if and
only if `measureFourier ν₁ (dual x) ≤ measureFourier ν₂ (dual x)` for every `x : UnitAddTorus ι`. -/
theorem measureConvLp_lattice_le_iff_torus
    (ν₁ ν₂ : Measure (ι → ℤ)) [IsFiniteMeasure ν₁] [IsFiniteMeasure ν₂] :
    measureConvLp (p := 2) ENNReal.ofNat_ne_top ν₁ (Measure.count : Measure (ι → ℤ)) ≤
      measureConvLp (p := 2) ENNReal.ofNat_ne_top ν₂ (Measure.count : Measure (ι → ℤ)) ↔
      ∀ x : UnitAddTorus ι,
        measureFourier ν₁ (latticeDualEquivTorus.symm x) ≤
          measureFourier ν₂ (latticeDualEquivTorus.symm x) := by
  rw [ContinuousLinearMap.le_def, ← ContinuousLinearMap.nonneg_iff_isPositive,
    nonneg_iff_nonneg_of_intertwine _ (measureFourierTorus ν₂ - measureFourierTorus ν₁)
      (latticeFourierEquiv_sub_measureConvLp ν₂ ν₁)]
  exact ⟨fun h x ↦ sub_nonneg.mp (h x), fun h x ↦ sub_nonneg.mpr (h x)⟩

/-- Exact characterization of the upper Loewner bound `T_ν ≤ 1` on `L²(ι → ℤ)`. -/
theorem measureConvLp_lattice_le_one_iff (ν : Measure (ι → ℤ)) [IsFiniteMeasure ν] :
    measureConvLp (p := 2) ENNReal.ofNat_ne_top ν (Measure.count : Measure (ι → ℤ)) ≤ 1 ↔
      ∀ x : UnitAddTorus ι, measureFourier ν (latticeDualEquivTorus.symm x) ≤ 1 := by
  rw [one_eq_measureConvLp_dirac_zero, measureConvLp_lattice_le_iff_torus]
  refine forall_congr' fun x ↦ ?_
  rw [measureFourier_dirac, ofAdd_zero, map_one, Circle.coe_one, star_one]

/-- **Exact operator norm** of convolution with a finite measure `ν` on `L²(ι → ℤ)`. -/
theorem norm_measureConvLp_lattice_eq (ν : Measure (ι → ℤ)) [IsFiniteMeasure ν] :
    ‖measureConvLp (p := 2) ENNReal.ofNat_ne_top ν (Measure.count : Measure (ι → ℤ))‖ =
      ⨆ x : UnitAddTorus ι, ‖measureFourier ν (latticeDualEquivTorus.symm x)‖ :=
  norm_eq_iSup_of_intertwine _ (measureFourierTorus ν) (latticeFourierEquiv_measureConvLp ν)

/-- **Exact operator norm of a difference** of two convolution operators on `L²(ι → ℤ)`. -/
theorem norm_sub_measureConvLp_lattice_eq
    (ν₁ ν₂ : Measure (ι → ℤ)) [IsFiniteMeasure ν₁] [IsFiniteMeasure ν₂] :
    ‖measureConvLp (p := 2) ENNReal.ofNat_ne_top ν₁ (Measure.count : Measure (ι → ℤ)) -
        measureConvLp (p := 2) ENNReal.ofNat_ne_top ν₂ (Measure.count : Measure (ι → ℤ))‖ =
      ⨆ x : UnitAddTorus ι, ‖measureFourier ν₁ (latticeDualEquivTorus.symm x) -
          measureFourier ν₂ (latticeDualEquivTorus.symm x)‖ :=
  norm_eq_iSup_of_intertwine _ (measureFourierTorus ν₁ - measureFourierTorus ν₂)
    (latticeFourierEquiv_sub_measureConvLp ν₁ ν₂)

/-- **Spectral gap / Dirichlet discrepancy operator norm** `‖1 - T_ν‖` on `L²(ι → ℤ)`. -/
theorem norm_one_sub_measureConvLp_lattice_eq (ν : Measure (ι → ℤ)) [IsFiniteMeasure ν] :
    ‖(1 : Lp ℂ 2 (Measure.count : Measure (ι → ℤ)) →L[ℂ]
          Lp ℂ 2 (Measure.count : Measure (ι → ℤ))) -
        measureConvLp (p := 2) ENNReal.ofNat_ne_top ν (Measure.count : Measure (ι → ℤ))‖ =
      ⨆ x : UnitAddTorus ι, ‖1 - measureFourier ν (latticeDualEquivTorus.symm x)‖ := by
  rw [one_eq_measureConvLp_dirac_zero, norm_sub_measureConvLp_lattice_eq]
  refine iSup_congr fun x ↦ ?_
  rw [measureFourier_dirac, ofAdd_zero, map_one, Circle.coe_one, star_one]

/-- **Exact operator norm of powers** `(measureConvLp ... ν Measure.count) ^ k` on `L²(ι → ℤ)`. -/
theorem norm_measureConvLp_lattice_pow_eq (ν : Measure (ι → ℤ)) [IsFiniteMeasure ν] (k : ℕ) :
    ‖(measureConvLp (p := 2) ENNReal.ofNat_ne_top ν (Measure.count : Measure (ι → ℤ))) ^ k‖ =
      ⨆ x : UnitAddTorus ι, ‖measureFourier ν (latticeDualEquivTorus.symm x)‖ ^ k := by
  have hinter : ∀ g, latticeFourierEquiv
        (((measureConvLp (p := 2) ENNReal.ofNat_ne_top ν
          (Measure.count : Measure (ι → ℤ))) ^ k) g) =
        Lp.multiplicationOperator
          (ContinuousMap.toLp ∞ (volume : Measure (UnitAddTorus ι)) ℂ
            (measureFourierTorus ν ^ k)) (latticeFourierEquiv g) := by
    induction k with
    | zero =>
      intro g
      rw [pow_zero, one_apply_eq_self, pow_zero, continuousMap_toLp_top_one,
        ← map_one (algebraMap ℂ (Lp ℂ ∞ (volume : Measure (UnitAddTorus ι)))),
        Lp.multiplicationOperator_algebraMap, one_smul]; rfl
    | succ k ih =>
      intro g; rw [pow_succ]
      change latticeFourierEquiv
        ((measureConvLp (p := 2) ENNReal.ofNat_ne_top ν (Measure.count : Measure (ι → ℤ)) ^ k)
          (measureConvLp (p := 2) ENNReal.ofNat_ne_top ν (Measure.count : Measure (ι → ℤ)) g)) = _
      rw [ih, latticeFourierEquiv_measureConvLp]
      change (Lp.multiplicationOperator (E := ℂ)
          (ContinuousMap.toLp ∞ (volume : Measure (UnitAddTorus ι)) ℂ
            (measureFourierTorus ν ^ k)) ∘L
          Lp.multiplicationOperator (E := ℂ)
            (ContinuousMap.toLp ∞ (volume : Measure (UnitAddTorus ι)) ℂ
              (measureFourierTorus ν))) (latticeFourierEquiv g) = _
      rw [Lp.multiplicationOperator_comp_multiplicationOperator, continuousMap_toLp_top_pow,
        ← pow_succ, ← continuousMap_toLp_top_pow]
  have hnorm := norm_eq_iSup_of_intertwine _ (measureFourierTorus ν ^ k) hinter
  simpa only [ContinuousMap.coe_pow, Pi.pow_apply, norm_pow, measureFourierTorus_apply] using hnorm

end PlancherelSpectralResults

section

variable {ι : Type*} [Finite ι]

/-- **Loewner order equivalence on `PontryaginDual`**: `T_{ν₁} ≤ T_{ν₂}` on `L²(ι → ℤ)` if and
only if `measureFourier ν₁ χ ≤ measureFourier ν₂ χ` for every character `χ`. -/
theorem measureConvLp_lattice_le_iff
    (ν₁ ν₂ : Measure (ι → ℤ)) [IsFiniteMeasure ν₁] [IsFiniteMeasure ν₂] :
    measureConvLp (p := 2) ENNReal.ofNat_ne_top ν₁ (Measure.count : Measure (ι → ℤ)) ≤
      measureConvLp (p := 2) ENNReal.ofNat_ne_top ν₂ (Measure.count : Measure (ι → ℤ)) ↔
      ∀ χ : PontryaginDual (Multiplicative (ι → ℤ)), measureFourier ν₁ χ ≤ measureFourier ν₂ χ := by
  let _ : Fintype ι := Fintype.ofFinite ι
  rw [measureConvLp_lattice_le_iff_torus]
  refine ⟨fun h χ ↦ ?_, fun h x ↦ h _⟩
  simpa only [latticeDualEquivTorus.symm_apply_apply] using h (latticeDualEquivTorus χ)

end

/-! ### 6. Positive and Hypothesis-Sharpness Witnesses on `Fin 1 → ℤ` -/

section LatticeWitnesses

private def lazyWalkMeasure : Measure (Fin 1 → ℤ) :=
  (2⁻¹ : ℝ≥0∞) • Measure.dirac 0 +
    ((4⁻¹ : ℝ≥0∞) • Measure.dirac (fun _ ↦ 1) + (4⁻¹ : ℝ≥0∞) • Measure.dirac (fun _ ↦ -1))

private def simpleWalkMeasure : Measure (Fin 1 → ℤ) :=
  (2⁻¹ : ℝ≥0∞) • Measure.dirac (fun _ ↦ 1) + (2⁻¹ : ℝ≥0∞) • Measure.dirac (fun _ ↦ -1)

private lemma isProbabilityMeasure_lazyWalkMeasure : IsProbabilityMeasure lazyWalkMeasure := by
  refine ⟨?_⟩
  simp only [lazyWalkMeasure, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, Measure.dirac_apply_of_mem (Set.mem_univ _), mul_one]
  have h4 : (4⁻¹ : ℝ≥0∞) + 4⁻¹ = 2⁻¹ := by
    rw [← two_mul, show (4 : ℝ≥0∞) = 2 * 2 by norm_num, ENNReal.mul_inv (Or.inl (by norm_num))
      (Or.inl (by norm_num)), ← mul_assoc, ENNReal.mul_inv_cancel (by norm_num) (by norm_num),
      one_mul]
  rw [h4, ENNReal.inv_two_add_inv_two]

private lemma isProbabilityMeasure_simpleWalkMeasure : IsProbabilityMeasure simpleWalkMeasure :=
  ⟨by simp [simpleWalkMeasure, ENNReal.inv_two_add_inv_two]⟩

private lemma integrable_star_char_finOne (x : UnitAddTorus (Fin 1)) (μ : Measure (Fin 1 → ℤ))
    (hμ : μ Set.univ < ∞) :
    Integrable (fun y : Fin 1 → ℤ ↦ star (latticeDualEquivTorus.symm x (.ofAdd y) : ℂ)) μ := by
  have : IsFiniteMeasure μ := ⟨hμ⟩
  exact Integrable.of_bound AEStronglyMeasurable.of_discrete 1 (ae_of_all _ fun y ↦ by
    rw [norm_star, coe_latticeDualEquivTorus_symm_apply]
    exact ((UnitAddTorus.mFourier y).norm_coe_le_norm x).trans (UnitAddTorus.mFourier_norm).le)

private lemma fourier_one_half :
    _root_.fourier (1 : ℤ) ((1 / 2 : ℝ) : UnitAddCircle) = (-1 : ℂ) := by
  rw [_root_.fourier_coe_apply, show 2 * (Real.pi : ℂ) * Complex.I * ((1 : ℤ) : ℂ) *
    ((1 / 2 : ℝ) : ℂ) / ((1 : ℝ) : ℂ) = (Real.pi : ℂ) * Complex.I by push_cast; ring,
    Complex.exp_pi_mul_I]

private lemma fourier_one_quarter :
    _root_.fourier (1 : ℤ) ((1 / 4 : ℝ) : UnitAddCircle) = Complex.I := by
  rw [_root_.fourier_coe_apply, show 2 * (Real.pi : ℂ) * Complex.I * ((1 : ℤ) : ℂ) *
    ((1 / 4 : ℝ) : ℂ) / ((1 : ℝ) : ℂ) = ((Real.pi / 2 : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.exp_mul_I]; simp

private lemma re_fourier_one_bound (t : UnitAddCircle) :
    -1 ≤ (_root_.fourier (1 : ℤ) t).re ∧ (_root_.fourier (1 : ℤ) t).re ≤ 1 := by
  have h1 : ‖_root_.fourier (1 : ℤ) t‖ = 1 := by rw [_root_.fourier_apply, Circle.norm_coe]
  exact ⟨neg_le_of_abs_le ((Complex.abs_re_le_norm _).trans h1.le),
    (Complex.re_le_norm _).trans h1.le⟩

private def xHalf : UnitAddTorus (Fin 1) := fun _ ↦ ((1 / 2 : ℝ) : UnitAddCircle)

private def xQuarter : UnitAddTorus (Fin 1) := fun _ ↦ ((1 / 4 : ℝ) : UnitAddCircle)

private lemma bddAbove_range_norm_measureFourier (ν : Measure (Fin 1 → ℤ)) [IsFiniteMeasure ν] :
    BddAbove (Set.range fun x : UnitAddTorus (Fin 1) ↦
      ‖measureFourier ν (latticeDualEquivTorus.symm x)‖) :=
  (isCompact_range (continuous_measureFourier_latticeDualEquivTorus ν).norm).bddAbove

private lemma bddAbove_range_norm_one_sub_measureFourier
    (ν : Measure (Fin 1 → ℤ)) [IsFiniteMeasure ν] :
    BddAbove (Set.range fun x : UnitAddTorus (Fin 1) ↦
      ‖1 - measureFourier ν (latticeDualEquivTorus.symm x)‖) :=
  (isCompact_range
    (continuous_const.sub (continuous_measureFourier_latticeDualEquivTorus ν)).norm).bddAbove

private lemma measureFourier_finOne_simplify {x : UnitAddTorus (Fin 1)} {y : Fin 1 → ℤ} :
    star (latticeDualEquivTorus.symm x (.ofAdd y) : ℂ) =
      star (_root_.fourier (y 0) (x 0) : ℂ) := by
  simp only [coe_latticeDualEquivTorus_symm_apply, UnitAddTorus.mFourier, ContinuousMap.coe_mk,
    Finset.univ_unique, Fin.default_eq_zero, Finset.prod_singleton]

private lemma measureFourier_lazyWalk (x : UnitAddTorus (Fin 1)) :
    measureFourier lazyWalkMeasure (latticeDualEquivTorus.symm x) =
      ((1 / 2 + (_root_.fourier (1 : ℤ) (x 0)).re / 2 : ℝ) : ℂ) := by
  have hi (μ : Measure (Fin 1 → ℤ)) (h : μ Set.univ < ∞) := integrable_star_char_finOne x μ h
  have hinv {a : ℝ≥0∞} (ha : a ≠ 0) : a⁻¹ < ∞ := ENNReal.inv_lt_top.mpr (pos_iff_ne_zero.mpr ha)
  rw [measureFourier_apply, lazyWalkMeasure,
    integral_add_measure (hi _ (by simp [hinv])) (hi _ (by simp [hinv])),
    integral_add_measure (hi _ (by simp [hinv])) (hi _ (by simp [hinv])),
    integral_smul_measure, integral_smul_measure, integral_smul_measure,
    integral_dirac, integral_dirac, integral_dirac]
  simp only [measureFourier_finOne_simplify, ENNReal.toReal_inv, ENNReal.toReal_ofNat,
    Complex.real_smul, Pi.zero_apply, _root_.fourier_zero, _root_.fourier_neg, RCLike.star_def,
    Complex.conj_conj, star_one]
  exact Complex.ext (by simp; ring) (by simp)

private lemma measureFourier_simpleWalk (x : UnitAddTorus (Fin 1)) :
    measureFourier simpleWalkMeasure (latticeDualEquivTorus.symm x) =
      ((_root_.fourier (1 : ℤ) (x 0)).re : ℂ) := by
  have hi (μ : Measure (Fin 1 → ℤ)) (h : μ Set.univ < ∞) := integrable_star_char_finOne x μ h
  have hinv {a : ℝ≥0∞} (ha : a ≠ 0) : a⁻¹ < ∞ := ENNReal.inv_lt_top.mpr (pos_iff_ne_zero.mpr ha)
  rw [measureFourier_apply, simpleWalkMeasure,
    integral_add_measure (hi _ (by simp [hinv])) (hi _ (by simp [hinv])),
    integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]
  simp only [measureFourier_finOne_simplify, ENNReal.toReal_inv, ENNReal.toReal_ofNat,
    Complex.real_smul, _root_.fourier_neg, RCLike.star_def, Complex.conj_conj]
  exact Complex.ext (by simp; ring) (by simp)

/-- **Positive witness on `Fin 1 → ℤ`**: the symmetric lazy random walk measure satisfies
`0 ≤ T_ν ≤ 1`, `‖T_ν‖ = 1`, and `‖1 - T_ν‖ = 1` on `L²(Fin 1 → ℤ, Measure.count)`. -/
theorem exists_measureConvLp_lattice_pos_witness :
    ∃ (ν : Measure (Fin 1 → ℤ)) (_ : IsFiniteMeasure ν), IsProbabilityMeasure ν ∧
      (0 : Lp ℂ 2 (Measure.count : Measure (Fin 1 → ℤ)) →L[ℂ]
        Lp ℂ 2 (Measure.count : Measure (Fin 1 → ℤ))) ≤
        measureConvLp (p := 2) ENNReal.ofNat_ne_top ν (Measure.count : Measure (Fin 1 → ℤ)) ∧
      measureConvLp (p := 2) ENNReal.ofNat_ne_top ν (Measure.count : Measure (Fin 1 → ℤ)) ≤ 1 ∧
      ‖measureConvLp (p := 2) ENNReal.ofNat_ne_top ν (Measure.count : Measure (Fin 1 → ℤ))‖ = 1 ∧
      ‖(1 : Lp ℂ 2 (Measure.count : Measure (Fin 1 → ℤ)) →L[ℂ]
          Lp ℂ 2 (Measure.count : Measure (Fin 1 → ℤ))) -
        measureConvLp (p := 2) ENNReal.ofNat_ne_top ν
          (Measure.count : Measure (Fin 1 → ℤ))‖ = 1 := by
  have hprob := isProbabilityMeasure_lazyWalkMeasure
  have hfin : IsFiniteMeasure lazyWalkMeasure := ⟨by simp [hprob.measure_univ]⟩
  refine ⟨lazyWalkMeasure, hfin, hprob, ?_, ?_, ?_, ?_⟩
  · rw [@measureConvLp_lattice_nonneg_iff (Fin 1) _ lazyWalkMeasure hfin]
    intro x; rw [measureFourier_lazyWalk, Complex.nonneg_iff]
    exact ⟨by simp only [Complex.ofReal_re]; linarith [(re_fourier_one_bound (x 0)).1], rfl⟩
  · rw [@measureConvLp_lattice_le_one_iff (Fin 1) _ lazyWalkMeasure hfin]
    intro x; rw [measureFourier_lazyWalk, Complex.le_def]
    refine ⟨?_, by simp⟩
    simp only [Complex.ofReal_re, Complex.one_re]; linarith [(re_fourier_one_bound (x 0)).2]
  · rw [@norm_measureConvLp_lattice_eq (Fin 1) _ lazyWalkMeasure hfin]
    refine le_antisymm (ciSup_le fun x ↦ (norm_measureFourier_le lazyWalkMeasure _).trans_eq
      (by rw [measureReal_def, hprob.measure_univ, ENNReal.toReal_one])) ?_
    have h0 : ‖measureFourier lazyWalkMeasure (latticeDualEquivTorus.symm 0)‖ = 1 := by
      rw [measureFourier_lazyWalk]; simp; norm_num
    exact h0.ge.trans (le_ciSup (@bddAbove_range_norm_measureFourier lazyWalkMeasure hfin) 0)
  · rw [@norm_one_sub_measureConvLp_lattice_eq (Fin 1) _ lazyWalkMeasure hfin]
    apply le_antisymm
    · refine ciSup_le fun x ↦ ?_; rw [measureFourier_lazyWalk]
      have hsub : (1 : ℂ) - ((1 / 2 + (_root_.fourier (1 : ℤ) (x 0)).re / 2 : ℝ) : ℂ) =
          ((1 / 2 - (_root_.fourier (1 : ℤ) (x 0)).re / 2 : ℝ) : ℂ) := by push_cast; ring
      have hnn : 0 ≤ 1 / 2 - (_root_.fourier (1 : ℤ) (x 0)).re / 2 := by
        linarith [(re_fourier_one_bound (x 0)).2]
      rw [hsub, Complex.norm_real, Real.norm_of_nonneg hnn]
      linarith [(re_fourier_one_bound (x 0)).1]
    · have hval : ‖1 - measureFourier lazyWalkMeasure (latticeDualEquivTorus.symm xHalf)‖ = 1 := by
        rw [measureFourier_lazyWalk]
        change ‖1 - ((1 / 2 + (_root_.fourier 1 ((1 / 2 : ℝ) : UnitAddCircle)).re / 2 : ℝ) : ℂ)‖ = 1
        rw [fourier_one_half]; norm_num
      exact hval.ge.trans
        (le_ciSup (@bddAbove_range_norm_one_sub_measureFourier lazyWalkMeasure hfin) xHalf)

/-- **Hypothesis-sharpness witness on `Fin 1 → ℤ`**:
1. For the unit shift `Measure.dirac (fun _ ↦ 1)`, `measureFourier` fails to be real-valued, and
   `measureConvLp` fails to be self-adjoint.
2. For the symmetric simple random walk `((1/2) dirac 1 + (1/2) dirac (-1))`, `measureConvLp` is
   self-adjoint and `≤ 1`, yet `0 ≤ T` fails and `‖1 - T‖ = 2` because `measureFourier` attains `-1`
   at frequency `1/2`. -/
theorem exists_measureConvLp_lattice_sharpness_witness :
    (∃ (ν₁ : Measure (Fin 1 → ℤ)) (_ : IsFiniteMeasure ν₁), IsProbabilityMeasure ν₁ ∧
      ¬ IsSelfAdjoint (measureConvLp (p := 2) ENNReal.ofNat_ne_top ν₁
          (Measure.count : Measure (Fin 1 → ℤ)))) ∧
    (∃ (ν₂ : Measure (Fin 1 → ℤ)) (_ : IsFiniteMeasure ν₂), IsProbabilityMeasure ν₂ ∧
      IsSelfAdjoint (measureConvLp (p := 2) ENNReal.ofNat_ne_top ν₂
        (Measure.count : Measure (Fin 1 → ℤ))) ∧
      measureConvLp (p := 2) ENNReal.ofNat_ne_top ν₂ (Measure.count : Measure (Fin 1 → ℤ)) ≤ 1 ∧
      ¬ ((0 : Lp ℂ 2 (Measure.count : Measure (Fin 1 → ℤ)) →L[ℂ]
            Lp ℂ 2 (Measure.count : Measure (Fin 1 → ℤ))) ≤
          measureConvLp (p := 2) ENNReal.ofNat_ne_top ν₂ (Measure.count : Measure (Fin 1 → ℤ))) ∧
      ‖(1 : Lp ℂ 2 (Measure.count : Measure (Fin 1 → ℤ)) →L[ℂ]
          Lp ℂ 2 (Measure.count : Measure (Fin 1 → ℤ))) -
        measureConvLp (p := 2) ENNReal.ofNat_ne_top ν₂
          (Measure.count : Measure (Fin 1 → ℤ))‖ = 2) := by
  have hprob := isProbabilityMeasure_simpleWalkMeasure
  have hfin : IsFiniteMeasure simpleWalkMeasure := ⟨by simp [hprob.measure_univ]⟩
  refine ⟨⟨Measure.dirac (fun _ : Fin 1 ↦ (1 : ℤ)), inferInstance, inferInstance, ?_⟩,
      ⟨simpleWalkMeasure, hfin, hprob, ?_, ?_, ?_, ?_⟩⟩
  · rw [isSelfAdjoint_measureConvLp_lattice_iff]; push Not
    refine ⟨xQuarter, ?_⟩
    rw [measureFourier_dirac, coe_latticeDualEquivTorus_symm_apply]
    have hfq : UnitAddTorus.mFourier (fun _ : Fin 1 ↦ (1 : ℤ)) xQuarter = Complex.I := by
      simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk, Finset.univ_unique,
        Fin.default_eq_zero, Finset.prod_singleton, xQuarter]
      exact fourier_one_quarter
    rw [hfq]; norm_num
  · rw [@isSelfAdjoint_measureConvLp_lattice_iff (Fin 1) _ simpleWalkMeasure hfin]
    intro x; rw [measureFourier_simpleWalk]; simp
  · rw [@measureConvLp_lattice_le_one_iff (Fin 1) _ simpleWalkMeasure hfin]
    intro x; rw [measureFourier_simpleWalk, Complex.le_def]
    exact ⟨by simp only [Complex.ofReal_re, Complex.one_re]; exact (re_fourier_one_bound (x 0)).2,
      by simp⟩
  · rw [@measureConvLp_lattice_nonneg_iff (Fin 1) _ simpleWalkMeasure hfin]; push Not
    refine ⟨xHalf, ?_⟩
    rw [measureFourier_simpleWalk]
    change ¬ (0 ≤ ((_root_.fourier 1 ((1 / 2 : ℝ) : UnitAddCircle)).re : ℂ))
    rw [fourier_one_half, Complex.nonneg_iff]; norm_num
  · rw [@norm_one_sub_measureConvLp_lattice_eq (Fin 1) _ simpleWalkMeasure hfin]
    apply le_antisymm
    · refine ciSup_le fun x ↦ ?_
      have h1 := (norm_measureFourier_le simpleWalkMeasure (latticeDualEquivTorus.symm x)).trans_eq
        (by rw [measureReal_def, hprob.measure_univ, ENNReal.toReal_one])
      have h2 :=
        norm_sub_le (1 : ℂ) (measureFourier simpleWalkMeasure (latticeDualEquivTorus.symm x))
      rw [norm_one] at h2; linarith
    · have hval :
          ‖1 - measureFourier simpleWalkMeasure (latticeDualEquivTorus.symm xHalf)‖ = 2 := by
        rw [measureFourier_simpleWalk]
        change ‖1 - ((_root_.fourier 1 ((1 / 2 : ℝ) : UnitAddCircle)).re : ℂ)‖ = 2
        rw [fourier_one_half]; norm_num
      exact hval.ge.trans
        (le_ciSup (@bddAbove_range_norm_one_sub_measureFourier simpleWalkMeasure hfin) xHalf)

end LatticeWitnesses

end

end

end MeasureTheory
