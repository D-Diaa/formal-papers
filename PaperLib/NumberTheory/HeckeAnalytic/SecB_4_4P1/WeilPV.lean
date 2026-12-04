module

public import PaperLib.NumberTheory.HeckeAnalytic.SecB_4_4P1.ConnesPV

import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Topology.Algebra.IsOpenUnits
import Mathlib.Topology.Algebra.Support

/-!
# Non-Archimedean Connes--Weil Principal Value on Units and Distributional Uniqueness

This module constructs the Connes--Weil principal value on $C_c^\infty(K^\times)$ via the shifted
weight map $f \mapsto (x \mapsto f(1 + x)\lvert 1 + x \rvert_K^{-1/2})$, proves its agreement with
the convergent integral on $\ker(\delta_1)$, proves the additive-character change formula and
unit-dilation invariance, and establishes the distributional uniqueness characterization of the
shifted Weil distribution $T_\alpha$.

## Main declarations

* `HeckeAnalytic.nonarchShiftWeight`, `HeckeAnalytic.nonarchUnitsWeightExt`,
  `HeckeAnalytic.nonarchShiftWeight_mem_localSchwartz`: shifted weight map
  $C_c^\infty(K^\times) \to C_c^\infty(K)$.
* `HeckeAnalytic.nonarchConnesWeilPV`, `HeckeAnalytic.nonarchConnesWeilPVLinearMap`:
  the Connes--Weil principal value functional on $C_c^\infty(K^\times)$.
* `HeckeAnalytic.nonarchConnesWeilPV_addCharMul`,
  `HeckeAnalytic.nonarchConnesWeilPV_addCharMul_unit`: character change and unit invariance.
* `HeckeAnalytic.nonarchConnesWeilPV_eq_integral_of_apply_one`:
  agreement on $\ker(\delta_1) \subset C_c^\infty(K^\times)$.
* `HeckeAnalytic.nonarchWeilDistribution`,
  `HeckeAnalytic.nonarchWeilDistribution_eq_of_apply_one`,
  `HeckeAnalytic.nonarchWeilDistribution_fourierInv_unitIndicator`,
  `HeckeAnalytic.nonarchWeilDistribution_unique`,
  `HeckeAnalytic.nonarchWeilDistribution_unique_of_conductor_le_zero`:
  characterization and uniqueness of the shifted Weil distribution $T_\alpha$.
-/

@[expose] public section

open Filter MeasureTheory Measure Set Topology ValuativeRel
open scoped ENNReal NNReal Pointwise Real

namespace HeckeAnalytic

section ConnesWeilUnits

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [MeasurableSpace K] [BorelSpace K] [MeasurableSpace Kˣ]

/-! ### Connes--Weil Principal Value on $C_c^\infty(K^\times)$ -/

omit [MeasurableSpace K] [BorelSpace K] [MeasurableSpace Kˣ] in
/-- The shifted Schwartz--Bruhat function $\tilde f(x) = f(1 + x)\,\lvert 1 + x \rvert_K^{-1/2}$
on $K$ associated to $f : K^\times \to \mathbb{C}$ (extended by $0$ at $x = -1$). -/
noncomputable def nonarchShiftWeight (f : Kˣ → ℂ) (x : K) : ℂ :=
  @dite _ (1 + x = 0) (Classical.propDecidable _) (fun _ ↦ (0 : ℂ))
    (fun hx ↦ f (Units.mk0 (1 + x) hx) *
      (((Real.sqrt (TauCeti.normalizedAbsoluteValue K (1 + x) : ℝ))⁻¹ : ℝ) : ℂ))

omit [MeasurableSpace K] [BorelSpace K] [MeasurableSpace Kˣ] in
/-- Value of `nonarchShiftWeight f` at $x = 0$ is $f(1)$. -/
@[simp]
theorem nonarchShiftWeight_zero (f : Kˣ → ℂ) : nonarchShiftWeight f 0 = f 1 := by
  have h1 : (1 : K) + 0 ≠ 0 := by simp
  rw [nonarchShiftWeight, dite_eq_right h1]
  have hu : Units.mk0 ((1 : K) + 0) h1 = 1 := by ext; simp
  rw [hu, add_zero, map_one]
  simp

omit [MeasurableSpace K] [BorelSpace K] [MeasurableSpace Kˣ] in
/-- Extension by zero of $u \mapsto f(u)\,\lvert u \rvert_K^{-1/2}$ from $K^\times$ to $K$. -/
noncomputable def nonarchUnitsWeightExt (f : Kˣ → ℂ) (x : K) : ℂ :=
  @dite _ (x = 0) (Classical.propDecidable _) (fun _ ↦ (0 : ℂ))
    (fun hx ↦ f (Units.mk0 x hx) *
      (((Real.sqrt (TauCeti.normalizedAbsoluteValue K x : ℝ))⁻¹ : ℝ) : ℂ))

omit [MeasurableSpace K] [BorelSpace K] [MeasurableSpace Kˣ] in
/-- Relation between `nonarchShiftWeight` and `nonarchUnitsWeightExt`:
$\tilde f(x) = (\mathrm{nonarchUnitsWeightExt}\ f)(1 + x)$. -/
theorem nonarchShiftWeight_eq_translate (f : Kˣ → ℂ) (x : K) :
    nonarchShiftWeight f x = nonarchUnitsWeightExt f (1 + x) := rfl

omit [MeasurableSpace K] [BorelSpace K] [MeasurableSpace Kˣ] in
/-- If $f \in C_c^\infty(K^\times)$, then `nonarchUnitsWeightExt f` lies in $C_c^\infty(K)$. -/
theorem nonarchUnitsWeightExt_mem_localSchwartz {f : Kˣ → ℂ}
    (hf : f ∈ TauCeti.localSchwartz Kˣ) :
    nonarchUnitsWeightExt f ∈ TauCeti.localSchwartz K := by
  classical
  have hemb := IsOpenUnits.isOpenEmbedding_unitsVal (M := K)
  have hlc : IsLocallyConstant (nonarchUnitsWeightExt f) := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro x
    rcases eq_or_ne x 0 with rfl | hx0
    · -- `0` is outside the compact set `Units.val '' tsupport f`.
      have hcomp_img : IsCompact (Units.val '' tsupport f) :=
        hf.2.isCompact.image Units.continuous_val
      have h0_not : (0 : K) ∉ Units.val '' tsupport f := by
        rintro ⟨u, -, hu0⟩; exact u.ne_zero hu0
      filter_upwards [hcomp_img.isClosed.isOpen_compl.mem_nhds h0_not] with y hy
      rw [nonarchUnitsWeightExt]
      split_ifs with hy0
      · rw [nonarchUnitsWeightExt, dite_eq_left rfl]
      · have hnot : Units.mk0 y hy0 ∉ tsupport f := by
          intro hmem; exact hy ⟨Units.mk0 y hy0, hmem, Units.val_mk0 hy0⟩
        rw [image_eq_zero_of_notMem_tsupport hnot, zero_mul, nonarchUnitsWeightExt,
          dite_eq_left rfl]
    · set ux : Kˣ := Units.mk0 x hx0
      have hlc_u : IsLocallyConstant (fun u : Kˣ ↦
          f u * (((Real.sqrt (TauCeti.normalizedAbsoluteValue K (u : K) : ℝ))⁻¹ : ℝ) : ℂ)) := by
        refine hf.1.mul ?_
        have hlc_val : IsLocallyConstant (TauCeti.normalizedValuation K) :=
          (IsLocallyConstant.iff_continuous _).mpr (TauCeti.continuous_normalizedValuation K)
        have hfn : (fun u : Kˣ ↦
            (((Real.sqrt (TauCeti.normalizedAbsoluteValue K (u : K) : ℝ))⁻¹ : ℝ) : ℂ)) =
            (fun m : Multiplicative ℤ ↦
              (((Real.sqrt (((Nat.card 𝓀[K] : ℚ≥0) ^ (-m.toAdd) : ℚ≥0) : ℝ))⁻¹ : ℝ) : ℂ)) ∘
              TauCeti.normalizedValuation K := by
          ext u; simp [TauCeti.normalizedAbsoluteValue_coe]
        exact hfn ▸ hlc_val.comp _
      have hev_u : {u : Kˣ |
          f u * (((Real.sqrt (TauCeti.normalizedAbsoluteValue K (u : K) : ℝ))⁻¹ : ℝ) : ℂ) =
          f ux * (((Real.sqrt (TauCeti.normalizedAbsoluteValue K (ux : K) : ℝ))⁻¹ : ℝ) : ℂ)} ∈
          𝓝 ux :=
        hlc_u.eventually_eq ux
      have hnhds : Units.val '' {u : Kˣ |
          f u * (((Real.sqrt (TauCeti.normalizedAbsoluteValue K (u : K) : ℝ))⁻¹ : ℝ) : ℂ) =
          f ux * (((Real.sqrt (TauCeti.normalizedAbsoluteValue K (ux : K) : ℝ))⁻¹ : ℝ) : ℂ)} ∈
          𝓝 x := by
        rw [show x = (ux : K) from (Units.val_mk0 hx0).symm]
        exact hemb.isOpenMap.image_mem_nhds hev_u
      filter_upwards [hnhds] with y hy
      rcases hy with ⟨u, hu, rfl⟩
      rw [nonarchUnitsWeightExt, dite_eq_right u.ne_zero, nonarchUnitsWeightExt, dite_eq_right hx0]
      have hmk : Units.mk0 (u : K) u.ne_zero = u := by ext; simp
      rw [hmk]
      exact hu
  have hsupp : HasCompactSupport (nonarchUnitsWeightExt f) := by
    refine HasCompactSupport.of_support_subset_isCompact
      (hf.2.isCompact.image Units.continuous_val) ?_
    intro x hx
    simp only [Function.mem_support, nonarchUnitsWeightExt] at hx
    split_ifs at hx with hx0
    · exact (hx rfl).elim
    · refine ⟨Units.mk0 x hx0, subset_tsupport f fun hf0 ↦ hx (by rw [hf0, zero_mul]),
        Units.val_mk0 hx0⟩
  exact TauCeti.mem_localSchwartz_iff.mpr ⟨hlc, hsupp⟩

omit [MeasurableSpace K] [BorelSpace K] [MeasurableSpace Kˣ] in
/-- If $f \in C_c^\infty(K^\times)$, then $\tilde f = \mathrm{nonarchShiftWeight}\ f$ lies in
$C_c^\infty(K)$. -/
theorem nonarchShiftWeight_mem_localSchwartz {f : Kˣ → ℂ} (hf : f ∈ TauCeti.localSchwartz Kˣ) :
    nonarchShiftWeight f ∈ TauCeti.localSchwartz K :=
  TauCeti.localSchwartz_comp_homeomorph (nonarchUnitsWeightExt_mem_localSchwartz hf)
    (Homeomorph.addLeft (1 : K))

/-- Non-Archimedean Connes--Weil principal value on $C_c^\infty(K^\times)$: for any smooth
nontrivial unitary additive character $\alpha$ on $K$, multiplicative Haar measure $\mu$ on
$K^\times$, and $f \in C_c^\infty(K^\times)$,
$$\int'_{K^\times, \alpha} \frac{f(u)\,\lvert u \rvert_K^{1/2}}{\lvert 1 - u \rvert_K}\,d\mu(u)
  := C_\alpha(\tilde f; \mu).$$ -/
noncomputable def nonarchConnesWeilPV {α : AddChar K ℂ} (hα : TauCeti.IsSmoothUnitaryAddChar α)
    (μ : Measure Kˣ) (f : Kˣ → ℂ) : ℂ :=
  nonarchConnesPV hα μ (nonarchShiftWeight f)

/-- Definitional formula for `nonarchConnesWeilPV`. -/
theorem nonarchConnesWeilPV_def {α : AddChar K ℂ} (hα : TauCeti.IsSmoothUnitaryAddChar α)
    (μ : Measure Kˣ) (f : Kˣ → ℂ) :
    nonarchConnesWeilPV hα μ f = nonarchConnesPV hα μ (nonarchShiftWeight f) := rfl

/-- Linearity of `nonarchConnesWeilPV` on `TauCeti.localSchwartz Kˣ`. -/
theorem nonarchConnesWeilPV_add {α : AddChar K ℂ} (hα : TauCeti.IsSmoothUnitaryAddChar α)
    (μ : Measure Kˣ) {f g : Kˣ → ℂ} (hf : f ∈ TauCeti.localSchwartz Kˣ)
    (hg : g ∈ TauCeti.localSchwartz Kˣ) :
    nonarchConnesWeilPV hα μ (f + g) =
      nonarchConnesWeilPV hα μ f + nonarchConnesWeilPV hα μ g := by
  have hshift : nonarchShiftWeight (f + g) = nonarchShiftWeight f + nonarchShiftWeight g := by
    ext x; simp only [nonarchShiftWeight, Pi.add_apply]; split_ifs <;> ring
  rw [nonarchConnesWeilPV_def, nonarchConnesWeilPV_def, nonarchConnesWeilPV_def, hshift]
  exact nonarchConnesPV_add hα μ (nonarchShiftWeight_mem_localSchwartz hf)
    (nonarchShiftWeight_mem_localSchwartz hg)

/-- Scalar homogeneity of `nonarchConnesWeilPV`. -/
theorem nonarchConnesWeilPV_smul {α : AddChar K ℂ} (hα : TauCeti.IsSmoothUnitaryAddChar α)
    (μ : Measure Kˣ) (c : ℂ) (f : Kˣ → ℂ) :
    nonarchConnesWeilPV hα μ (c • f) = c * nonarchConnesWeilPV hα μ f := by
  have hshift : nonarchShiftWeight (c • f) = c • nonarchShiftWeight f := by
    ext x; simp only [nonarchShiftWeight, Pi.smul_apply, smul_eq_mul]; split_ifs <;> ring
  rw [nonarchConnesWeilPV_def, nonarchConnesWeilPV_def, hshift]
  exact nonarchConnesPV_smul hα μ c _

/-- `nonarchConnesWeilPV` packaged as a $\mathbb{C}$-linear functional on
`TauCeti.localSchwartz Kˣ`. -/
noncomputable def nonarchConnesWeilPVLinearMap {α : AddChar K ℂ}
    (hα : TauCeti.IsSmoothUnitaryAddChar α) (μ : Measure Kˣ) :
    TauCeti.localSchwartz Kˣ →ₗ[ℂ] ℂ where
  toFun f := nonarchConnesWeilPV hα μ f.1
  map_add' f g := nonarchConnesWeilPV_add hα μ f.2 g.2
  map_smul' c f := nonarchConnesWeilPV_smul hα μ c f.1

@[simp]
theorem nonarchConnesWeilPVLinearMap_apply {α : AddChar K ℂ}
    (hα : TauCeti.IsSmoothUnitaryAddChar α) (μ : Measure Kˣ) (f : TauCeti.localSchwartz Kˣ) :
    nonarchConnesWeilPVLinearMap hα μ f = nonarchConnesWeilPV hα μ f.1 :=
  rfl

/-- Change of additive character for the Connes--Weil principal value: for
$\alpha'(x) = \alpha(a x)$ with $a \in K^\times$ and any $f \in C_c^\infty(K^\times)$,
$$\int'_{K^\times, \alpha'} \frac{f(u)\,\lvert u \rvert_K^{1/2}}{\lvert 1 - u \rvert_K}\,d\mu(u) =
  f(1)\,\mu^{\mathrm{real}}(\mathcal{O}_K^\times)\,\frac{\log \lvert a \rvert_K}{\log q_K} +
  \int'_{K^\times, \alpha} \frac{f(u)\,\lvert u \rvert_K^{1/2}}{\lvert 1 - u \rvert_K}\,
    d\mu(u).$$ -/
theorem nonarchConnesWeilPV_addCharMul {α : AddChar K ℂ} (hα : TauCeti.IsSmoothUnitaryAddChar α)
    (μ : Measure Kˣ) (a : Kˣ) {f : Kˣ → ℂ} (hf : f ∈ TauCeti.localSchwartz Kˣ) :
    nonarchConnesWeilPV (isSmoothUnitaryAddChar_addCharMul hα a) μ f =
      f 1 * (μ.real (TauCeti.unitFiltration K 0 : Set Kˣ) : ℂ) *
        ((Real.log (TauCeti.normalizedAbsoluteValue K (a : K) : ℝ) /
          Real.log (Nat.card 𝓀[K] : ℝ) : ℝ) : ℂ) +
      nonarchConnesWeilPV hα μ f := by
  rw [nonarchConnesWeilPV_def, nonarchConnesWeilPV_def,
    nonarchConnesPV_addCharMul hα μ a (nonarchShiftWeight_mem_localSchwartz hf),
    nonarchShiftWeight_zero]

/-- Unit-dilation invariance for `nonarchConnesWeilPV`: pre-composing $\alpha$ with multiplication
by $u \in \mathcal{O}_K^\times$ leaves `nonarchConnesWeilPV` unchanged. -/
theorem nonarchConnesWeilPV_addCharMul_unit {α : AddChar K ℂ}
    (hα : TauCeti.IsSmoothUnitaryAddChar α) (μ : Measure Kˣ) {u : Kˣ}
    (hu : (TauCeti.normalizedAbsoluteValue K (u : K) : ℝ) = 1)
    {f : Kˣ → ℂ} (hf : f ∈ TauCeti.localSchwartz Kˣ) :
    nonarchConnesWeilPV (isSmoothUnitaryAddChar_addCharMul hα u) μ f =
      nonarchConnesWeilPV hα μ f := by
  rw [nonarchConnesWeilPV_addCharMul hα μ u hf, hu, Real.log_one, zero_div]
  simp

/-- Agreement on $\ker(\delta_1) \subset C_c^\infty(K^\times)$: for every
$f \in C_c^\infty(K^\times)$ with $f(1) = 0$ and every multiplicative Haar measure $\mu$ on
$K^\times$,
$$\int'_{K^\times, \alpha} \frac{f(u)\,\lvert u \rvert_K^{1/2}}{\lvert 1 - u \rvert_K}\,d\mu(u) =
  \int_{K^\times} \frac{f(u)\,\lvert u \rvert_K^{1/2}}{\lvert 1 - u \rvert_K}\,d\mu(u).$$ -/
theorem nonarchConnesWeilPV_eq_integral_of_apply_one [BorelSpace Kˣ] {α : AddChar K ℂ}
    (hα : TauCeti.IsSmoothUnitaryAddChar α) (μ : Measure Kˣ) [μ.IsHaarMeasure]
    {f : Kˣ → ℂ} (hf : f ∈ TauCeti.localSchwartz Kˣ) (hf1 : f 1 = 0) :
    nonarchConnesWeilPV hα μ f =
      ∫ u : Kˣ,
        f u * ((Real.sqrt (TauCeti.normalizedAbsoluteValue K (u : K) : ℝ) : ℝ) : ℂ) /
          ((TauCeti.normalizedAbsoluteValue K (1 - (u : K)) : ℝ) : ℂ) ∂μ := by
  classical
  have hshift_s := nonarchShiftWeight_mem_localSchwartz hf
  have hshift0 : nonarchShiftWeight f 0 = 0 := by rw [nonarchShiftWeight_zero, hf1]
  rw [nonarchConnesWeilPV_def,
    nonarchConnesPV_eq_integral_units_of_apply_zero hα μ hshift_s hshift0,
    integral_units_eq_addHaar_div_abs μ hshift_s hshift0]
  -- Change variables `y = 1 + x` on `∫_K nonarchShiftWeight f x / |x|_K dμ_K(x)`:
  have htrans :
      ∫ x : K, nonarchShiftWeight f x / ((TauCeti.normalizedAbsoluteValue K x : ℝ) : ℂ)
          ∂(TauCeti.localAddHaar K) =
        ∫ y : K, nonarchUnitsWeightExt f y / ((TauCeti.normalizedAbsoluteValue K (1 - y) : ℝ) : ℂ)
          ∂(TauCeti.localAddHaar K) := by
    have h1 := integral_add_right_eq_self (μ := TauCeti.localAddHaar K)
      (fun y : K ↦ nonarchUnitsWeightExt f y /
        ((TauCeti.normalizedAbsoluteValue K (y - 1) : ℝ) : ℂ)) (1 : K)
    have hcongr_l :
        (fun x : K ↦ nonarchShiftWeight f x / ((TauCeti.normalizedAbsoluteValue K x : ℝ) : ℂ)) =
        (fun x : K ↦ nonarchUnitsWeightExt f (x + 1) /
          ((TauCeti.normalizedAbsoluteValue K (x + 1 - 1) : ℝ) : ℂ)) := by
      ext x; rw [add_sub_cancel_right, add_comm x 1, nonarchShiftWeight_eq_translate]
    have hcongr_r :
        (fun y : K ↦ nonarchUnitsWeightExt f y /
          ((TauCeti.normalizedAbsoluteValue K (y - 1) : ℝ) : ℂ)) =
        (fun y : K ↦ nonarchUnitsWeightExt f y /
          ((TauCeti.normalizedAbsoluteValue K (1 - y) : ℝ) : ℂ)) := by
      ext y
      have hneg : TauCeti.normalizedAbsoluteValue K (y - 1) =
          TauCeti.normalizedAbsoluteValue K (1 - y) := by
        rw [show y - 1 = (-1 : K) * (1 - y) by ring, map_mul]
        have hneg1 : TauCeti.normalizedAbsoluteValue K (-1 : K) = 1 := by
          have hsq : ((TauCeti.normalizedAbsoluteValue K (-1 : K) : ℚ≥0) : ℚ) *
              ((TauCeti.normalizedAbsoluteValue K (-1 : K) : ℚ≥0) : ℚ) = 1 := by
            exact_mod_cast (by
              simpa [neg_mul_neg] using
                (map_mul (TauCeti.normalizedAbsoluteValue K) (-1 : K) (-1 : K)).symm)
          have hnn : (0 : ℚ) ≤ (TauCeti.normalizedAbsoluteValue K (-1 : K) : ℚ≥0) :=
            NNRat.cast_nonneg _
          exact_mod_cast (show ((TauCeti.normalizedAbsoluteValue K (-1 : K) : ℚ≥0) : ℚ) = 1 by
            nlinarith)
        rw [hneg1, one_mul]
      rw [hneg]
    rw [hcongr_l, h1, hcongr_r]
  rw [htrans]
  -- Define `h ∈ C_c^\infty(K)` with `h 0 = 0` representing the integrand `f(u) |u|^{1/2} / |1-u|`.
  let h : K → ℂ := fun y ↦
    if hy : y = 0 then 0
    else f (Units.mk0 y hy) *
      ((Real.sqrt (TauCeti.normalizedAbsoluteValue K y : ℝ) : ℝ) : ℂ) /
      ((TauCeti.normalizedAbsoluteValue K (1 - y) : ℝ) : ℂ)
  have hh0 : h 0 = 0 := dite_eq_left rfl
  have hh_mem : h ∈ TauCeti.localSchwartz K := by
    -- `h y = (nonarchUnitsWeightExt f y) * |y|_K / |1 - y|_K` and `nonarchUnitsWeightExt f`
    -- vanishes near `0` and near `1` (since `f 1 = 0` and `f` is locally constant).
    have hemb := IsOpenUnits.isOpenEmbedding_unitsVal (M := K)
    have hlc : IsLocallyConstant h := by
      rw [IsLocallyConstant.iff_eventually_eq]
      intro y
      rcases eq_or_ne y 0 with rfl | hy0
      · have hcomp_img : IsCompact (Units.val '' tsupport f) :=
          hf.2.isCompact.image Units.continuous_val
        have h0_not : (0 : K) ∉ Units.val '' tsupport f := by
          rintro ⟨u, -, hu0⟩; exact u.ne_zero hu0
        filter_upwards [hcomp_img.isClosed.isOpen_compl.mem_nhds h0_not] with z hz
        rw [hh0]
        dsimp only [h]
        by_cases hz0 : z = 0
        · rw [dite_eq_left hz0]
        · rw [dite_eq_right hz0]
          have hnot : Units.mk0 z hz0 ∉ tsupport f := by
            intro hmem; exact hz ⟨Units.mk0 z hz0, hmem, Units.val_mk0 hz0⟩
          rw [image_eq_zero_of_notMem_tsupport hnot, zero_mul, zero_div]
      · rcases eq_or_ne y 1 with rfl | hy1
        · have hev1 : {u : Kˣ | f u = 0} ∈ 𝓝 (1 : Kˣ) := by
            have h1 := hf.1.eventually_eq (1 : Kˣ)
            rw [hf1] at h1
            exact h1
          have hnhds1 : Units.val '' {u : Kˣ | f u = 0} ∈ 𝓝 (1 : K) := by
            simpa using hemb.isOpenMap.image_mem_nhds hev1
          filter_upwards [hnhds1] with z hz
          rcases hz with ⟨u, hu, rfl⟩
          dsimp only [h]
          rw [dite_eq_right u.ne_zero, dite_eq_right one_ne_zero]
          have hmk : Units.mk0 (u : K) u.ne_zero = u := by ext; simp
          have hmk1 : Units.mk0 (1 : K) one_ne_zero = 1 := by ext; simp
          rw [hmk, hmk1, hu, hf1, zero_mul, zero_div, zero_mul, zero_div]
        · set uy : Kˣ := Units.mk0 y hy0
          set u1y : Kˣ := Units.mk0 (1 - y) (sub_ne_zero.mpr (Ne.symm hy1))
          have hopen_u : IsOpen (Units.val '' {u : Kˣ | f u = f uy ∧
              TauCeti.normalizedValuation K u = TauCeti.normalizedValuation K uy}) := by
            have hset_eq : {u : Kˣ | f u = f uy ∧
                TauCeti.normalizedValuation K u = TauCeti.normalizedValuation K uy} =
              (f ⁻¹' {f uy}) ∩
                (TauCeti.normalizedValuation K ⁻¹' {TauCeti.normalizedValuation K uy}) := rfl
            rw [hset_eq]
            refine hemb.isOpenMap _ ((hf.1.isOpen_fiber (f uy)).inter ?_)
            exact (isOpen_discrete _).preimage (TauCeti.continuous_normalizedValuation K)
          have hopen_1y : IsOpen ((fun z : K ↦ 1 - z) ⁻¹'
              TauCeti.valuationSphere K (TauCeti.normalizedValuation K u1y).toAdd) :=
            (isOpen_valuationSphere_aux _).preimage (continuous_const.sub continuous_id)
          have hy_u : y ∈ Units.val '' {u : Kˣ | f u = f uy ∧
              TauCeti.normalizedValuation K u = TauCeti.normalizedValuation K uy} :=
            ⟨uy, ⟨rfl, rfl⟩, Units.val_mk0 hy0⟩
          have hy_1y : 1 - y ∈
              TauCeti.valuationSphere K (TauCeti.normalizedValuation K u1y).toAdd := by
            rw [TauCeti.mem_valuationSphere_iff]
            have h2 := TauCeti.normalizedValuationWithZero_coe u1y
            rw [Units.val_mk0] at h2
            rw [h2, ← ofAdd_toAdd (TauCeti.normalizedValuation K u1y),
              ← WithZero.exp_eq_coe_ofAdd]
            simp
          filter_upwards [(hopen_u.inter hopen_1y).mem_nhds ⟨hy_u, hy_1y⟩] with z hz
          rcases hz with ⟨⟨u, ⟨hfu, hvu⟩, rfl⟩, hz1y⟩
          dsimp only [h]
          rw [dite_eq_right u.ne_zero, dite_eq_right hy0]
          have hmk : Units.mk0 (u : K) u.ne_zero = u := by ext; simp
          have hu_abs : TauCeti.normalizedAbsoluteValue K (u : K) =
              TauCeti.normalizedAbsoluteValue K y := by
            rw [TauCeti.normalizedAbsoluteValue_coe u, hvu,
              ← TauCeti.normalizedAbsoluteValue_coe uy, Units.val_mk0]
          have h1u_abs : TauCeti.normalizedAbsoluteValue K (1 - (u : K)) =
              TauCeti.normalizedAbsoluteValue K (1 - y) := by
            rw [TauCeti.mem_valuationSphere_iff_normalizedAbsoluteValue_eq.mp hz1y,
              TauCeti.mem_valuationSphere_iff_normalizedAbsoluteValue_eq.mp hy_1y]
          rw [hmk, hfu, hu_abs, h1u_abs]
    have hsupp : HasCompactSupport h := by
      refine HasCompactSupport.of_support_subset_isCompact
        (hf.2.isCompact.image Units.continuous_val) ?_
      intro y hy
      simp only [Function.mem_support, h] at hy
      split_ifs at hy with hy0
      · exact (hy rfl).elim
      · refine ⟨Units.mk0 y hy0, subset_tsupport f fun hf0 ↦ hy (by rw [hf0, zero_mul, zero_div]),
          Units.val_mk0 hy0⟩
    exact TauCeti.mem_localSchwartz_iff.mpr ⟨hlc, hsupp⟩
  have hRHS_eq := integral_units_eq_addHaar_div_abs μ hh_mem hh0
  have hintegrand_u : (fun u : Kˣ ↦ h (u : K)) =
      fun u : Kˣ ↦ f u * ((Real.sqrt (TauCeti.normalizedAbsoluteValue K (u : K) : ℝ) : ℝ) : ℂ) /
        ((TauCeti.normalizedAbsoluteValue K (1 - (u : K)) : ℝ) : ℂ) := by
    ext u; dsimp only [h]; rw [dite_eq_right u.ne_zero]
    congr 3; ext; simp
  rw [hintegrand_u] at hRHS_eq
  rw [hRHS_eq]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  dsimp only [h, nonarchUnitsWeightExt]
  split_ifs with hy0
  · simp
  · have hy_pos : 0 < (TauCeti.normalizedAbsoluteValue K y : ℝ) := by
      set uy := Units.mk0 y hy0
      have h := TauCeti.normalizedAbsoluteValue_coe uy
      rw [Units.val_mk0] at h
      rw [h, NNRat.cast_zpow, NNRat.cast_natCast]
      exact zpow_pos (Nat.cast_pos.mpr Nat.card_pos) _
    have hsqrt_ne : ((Real.sqrt (TauCeti.normalizedAbsoluteValue K y : ℝ) : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (Real.sqrt_pos.mpr hy_pos).ne'
    have hsq : ((Real.sqrt (TauCeti.normalizedAbsoluteValue K y : ℝ) : ℝ) : ℂ) *
        ((Real.sqrt (TauCeti.normalizedAbsoluteValue K y : ℝ) : ℝ) : ℂ) =
        ((TauCeti.normalizedAbsoluteValue K y : ℝ) : ℂ) := by
      exact_mod_cast Real.mul_self_sqrt hy_pos.le
    rw [div_div, mul_comm ((TauCeti.normalizedAbsoluteValue K (1 - y) : ℝ) : ℂ), ← div_div]
    congr 1
    rw [← hsq, Complex.ofReal_inv]
    field_simp [hsqrt_ne]

/-- Translation identity for the Connes--Weil principal value: for every
$f \in C_c^\infty(K^\times)$,
$$\int_K J_K(x)\,(\mathcal{F}_\alpha \tilde f)(x)\,d\nu_\alpha(x) =
  \int_K \alpha(-x)\,J_K(x)\,(\mathcal{F}_\alpha(f(\cdot)\lvert \cdot \rvert_K^{-1/2}))(x)\,
  d\nu_\alpha(x).$$ -/
theorem nonarchConnesWeilPV_eq_char_twist {α : AddChar K ℂ}
    (hα : TauCeti.IsSmoothUnitaryAddChar α) (μ : Measure Kˣ) (f : Kˣ → ℂ) :
    nonarchConnesWeilPV hα μ f =
      -(μ.real (TauCeti.unitFiltration K 0 : Set Kˣ) : ℂ) *
        ∫ x, α (-x) * (nonarchJ K x : ℂ) *
          localFourier1D α (selfDualAddHaar hα) (nonarchUnitsWeightExt f) x
          ∂(selfDualAddHaar hα) := by
  rw [nonarchConnesWeilPV_def, nonarchConnesPV_def]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only
  have htr : localFourier1D α (selfDualAddHaar hα) (nonarchShiftWeight f) x =
      α (-x) * localFourier1D α (selfDualAddHaar hα) (nonarchUnitsWeightExt f) x := by
    have h := localFourier1D_translate hα (selfDualAddHaar hα) (nonarchUnitsWeightExt f) 1 x
    rw [one_mul] at h
    exact h
  rw [htr]; ring

/-- The twisted non-Archimedean Weil distribution $T_\alpha : C_c^\infty(K) \to \mathbb{C}$:
$$T_\alpha(h; \mu) := -\mu^{\mathrm{real}}(\mathcal{O}_K^\times)
  \int_K \alpha(-x)\,J_K(x)\,(\mathcal{F}_\alpha h)(x)\,d\nu_\alpha(x).$$ -/
noncomputable def nonarchWeilDistribution {α : AddChar K ℂ}
    (hα : TauCeti.IsSmoothUnitaryAddChar α) (μ : Measure Kˣ) (h : K → ℂ) : ℂ :=
  -(μ.real (TauCeti.unitFiltration K 0 : Set Kˣ) : ℂ) *
    ∫ x, α (-x) * (nonarchJ K x : ℂ) * localFourier1D α (selfDualAddHaar hα) h x
      ∂(selfDualAddHaar hα)

/-- `nonarchWeilDistribution` equals `nonarchConnesPV` applied to the $1$-translate
$x \mapsto h(1 + x)$. -/
theorem nonarchWeilDistribution_eq_connesPV_translate {α : AddChar K ℂ}
    (hα : TauCeti.IsSmoothUnitaryAddChar α) (μ : Measure Kˣ) (h : K → ℂ) :
    nonarchWeilDistribution hα μ h = nonarchConnesPV hα μ (fun x ↦ h (1 + x)) := by
  rw [nonarchWeilDistribution, nonarchConnesPV_def]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only
  have htr := localFourier1D_translate hα (selfDualAddHaar hα) h 1 x
  rw [htr, one_mul]; ring

/-- On $\ker(\delta_1) \subset C_c^\infty(K)$, the twisted Weil distribution agrees with the
singular integral:
$$T_\alpha(h; \mu) = \mu^{\mathrm{real}}(\mathcal{O}_K^\times)\,\frac{q_K}{q_K - 1}
  \int_K \frac{h(x)}{\lvert 1 - x \rvert_K}\,d\mu_K(x).$$ -/
theorem nonarchWeilDistribution_eq_of_apply_one [BorelSpace Kˣ] {α : AddChar K ℂ}
    (hα : TauCeti.IsSmoothUnitaryAddChar α) (μ : Measure Kˣ) [μ.IsHaarMeasure]
    {h : K → ℂ} (hh : h ∈ TauCeti.localSchwartz K) (hh1 : h 1 = 0) :
    nonarchWeilDistribution hα μ h =
      (μ.real (TauCeti.unitFiltration K 0 : Set Kˣ) : ℂ) *
        (((Nat.card 𝓀[K] : ℝ) / ((Nat.card 𝓀[K] : ℝ) - 1) : ℝ) : ℂ) *
        ∫ x : K, h x / ((TauCeti.normalizedAbsoluteValue K (1 - x) : ℝ) : ℂ)
          ∂(TauCeti.localAddHaar K) := by
  have htr_s : (fun x : K ↦ h (1 + x)) ∈ TauCeti.localSchwartz K :=
    TauCeti.localSchwartz_comp_homeomorph hh (Homeomorph.addLeft (1 : K))
  have htr0 : (fun x : K ↦ h (1 + x)) 0 = 0 := by simpa using hh1
  rw [nonarchWeilDistribution_eq_connesPV_translate,
    nonarchConnesPV_eq_integral_units_of_apply_zero hα μ htr_s htr0,
    integral_units_eq_addHaar_div_abs μ htr_s htr0]
  congr 1
  have h1 := integral_add_right_eq_self (μ := TauCeti.localAddHaar K)
    (fun y : K ↦ h y / ((TauCeti.normalizedAbsoluteValue K (y - 1) : ℝ) : ℂ)) (1 : K)
  have hcongr_l :
      (fun x : K ↦ h (1 + x) / ((TauCeti.normalizedAbsoluteValue K x : ℝ) : ℂ)) =
      (fun x : K ↦ h (x + 1) / ((TauCeti.normalizedAbsoluteValue K (x + 1 - 1) : ℝ) : ℂ)) := by
    ext x; rw [add_sub_cancel_right, add_comm]
  have hcongr_r :
      (fun y : K ↦ h y / ((TauCeti.normalizedAbsoluteValue K (y - 1) : ℝ) : ℂ)) =
      (fun y : K ↦ h y / ((TauCeti.normalizedAbsoluteValue K (1 - y) : ℝ) : ℂ)) := by
    ext y
    have hneg : TauCeti.normalizedAbsoluteValue K (y - 1) =
        TauCeti.normalizedAbsoluteValue K (1 - y) := by
      rw [show y - 1 = (-1 : K) * (1 - y) by ring, map_mul]
      have hneg1 : TauCeti.normalizedAbsoluteValue K (-1 : K) = 1 := by
        have hsq : ((TauCeti.normalizedAbsoluteValue K (-1 : K) : ℚ≥0) : ℚ) *
            ((TauCeti.normalizedAbsoluteValue K (-1 : K) : ℚ≥0) : ℚ) = 1 := by
          exact_mod_cast (by
            simpa [neg_mul_neg] using
              (map_mul (TauCeti.normalizedAbsoluteValue K) (-1 : K) (-1 : K)).symm)
        have hnn : (0 : ℚ) ≤ (TauCeti.normalizedAbsoluteValue K (-1 : K) : ℚ≥0) :=
          NNRat.cast_nonneg _
        exact_mod_cast (show ((TauCeti.normalizedAbsoluteValue K (-1 : K) : ℚ≥0) : ℚ) = 1 by
          nlinarith)
      rw [hneg1, one_mul]
    rw [hneg]
  rw [hcongr_l, h1, hcongr_r]

/-- Fourier normalization $\langle \widehat{T_\alpha}, \mathbf{1}_{\mathcal{O}_K^\times}\rangle
= 0$: evaluating $T_\alpha$ on the inverse Fourier transform of $\mathbf{1}_{\mathcal{O}_K^\times}$
gives $0$, because $J_K$ vanishes identically on $\mathcal{O}_K^\times = S_K(0)$. -/
theorem nonarchWeilDistribution_fourierInv_unitIndicator {α : AddChar K ℂ}
    (hα : TauCeti.IsSmoothUnitaryAddChar α) (μ : Measure Kˣ) :
    nonarchWeilDistribution hα μ
      (fun y ↦ ∫ x, (TauCeti.valuationSphere K 0).indicator (fun _ ↦ (1 : ℂ)) x *
        α (-(y * x)) ∂(selfDualAddHaar hα)) = 0 := by
  set ν := selfDualAddHaar hα
  set χ : K → ℂ := (TauCeti.valuationSphere K 0).indicator (fun _ ↦ (1 : ℂ))
  have hχ_s : χ ∈ TauCeti.localSchwartz K := by
    have hcomp : IsCompact (TauCeti.valuationSphere K 0) := by
      rw [← TauCeti.image_unitFiltration_zero_eq_valuationSphere_zero]
      exact (TauCeti.isCompact_unitFiltration 0).image Units.continuous_val
    exact TauCeti.localSchwartz_indicator_isCompact_isOpen hcomp (isOpen_valuationSphere_aux 0) 1
  -- Show `localFourier1D α ν (F_α⁻¹ χ) = χ`.
  have hinv_back (x : K) :
      localFourier1D α ν (fun y ↦ ∫ z, χ z * α (-(y * z)) ∂ν) x = χ x := by
    -- Rewrite `∫ z, χ z * α(-(y * z)) ∂ν` as `localFourier1D α ν (fun z ↦ χ (-z)) y`:
    have hneg_ft (y : K) :
        (∫ z, χ z * α (-(y * z)) ∂ν) = localFourier1D α ν (fun z ↦ χ (-z)) y := by
      rw [localFourier1D_def]
      have h := integral_neg_eq_self (fun z ↦ χ z * α (-(y * z))) ν
      rw [← h]
      refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
      dsimp only
      congr 2; ring
    simp_rw [hneg_ft]
    have hχneg_s : (fun z ↦ χ (-z)) ∈ TauCeti.localSchwartz K :=
      TauCeti.localSchwartz_comp_homeomorph hχ_s (Homeomorph.neg K)
    rw [localFourier1D_def]
    have hinv_eq := localFourier1D_inversion hα hχneg_s (-x)
    have hcongr :
        (∫ y, localFourier1D α ν (fun z ↦ χ (-z)) y * α (y * x) ∂ν) =
        (∫ y, localFourier1D α ν (fun z ↦ χ (-z)) y * α (-(-x * y)) ∂ν) := by
      refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
      dsimp only
      congr 2; ring
    rw [hcongr, hinv_eq, neg_neg]
  rw [nonarchWeilDistribution]
  have hzero_int :
      ∫ x, α (-x) * (nonarchJ K x : ℂ) *
          localFourier1D α ν (fun y ↦ ∫ z, χ z * α (-(y * z)) ∂ν) x ∂ν = 0 := by
    have h0 (x : K) :
        α (-x) * (nonarchJ K x : ℂ) *
          localFourier1D α ν (fun y ↦ ∫ z, χ z * α (-(y * z)) ∂ν) x = 0 := by
      rw [hinv_back x]
      by_cases hx : x ∈ TauCeti.valuationSphere K 0
      · have hJ0 : nonarchJ K x = 0 := by
          simpa using nonarchJ_eq_of_mem_valuationSphere hx
        rw [hJ0]; simp
      · dsimp only [χ]
        rw [Set.indicator_of_notMem hx, mul_zero]
    simp_rw [h0]
    exact integral_zero K ℂ
  rw [hzero_int, mul_zero]

/-- Uniqueness of the non-Archimedean Weil distribution $T_\alpha$: if a $\mathbb{C}$-linear
functional $L : C_c^\infty(K) \to \mathbb{C}$ agrees with $T_\alpha$ on
$\ker(\delta_1) = \{h \in C_c^\infty(K) : h(1) = 0\}$ and agrees with $T_\alpha$ on any
$h_0 \in C_c^\infty(K)$ with $h_0(1) \ne 0$, then $L = T_\alpha$ on all of $C_c^\infty(K)$. -/
theorem nonarchWeilDistribution_unique {α : AddChar K ℂ}
    (hα : TauCeti.IsSmoothUnitaryAddChar α) (μ : Measure Kˣ)
    (L : TauCeti.localSchwartz K →ₗ[ℂ] ℂ)
    (hker : ∀ h : TauCeti.localSchwartz K, h.1 1 = 0 →
      L h = nonarchWeilDistribution hα μ h.1)
    {h₀ : TauCeti.localSchwartz K} (hh₀_ne : h₀.1 1 ≠ 0)
    (hh₀_eq : L h₀ = nonarchWeilDistribution hα μ h₀.1)
    (h : TauCeti.localSchwartz K) :
    L h = nonarchWeilDistribution hα μ h.1 := by
  let c : ℂ := h.1 1 / h₀.1 1
  let h_ker : TauCeti.localSchwartz K := h - c • h₀
  have h_ker1 : h_ker.1 1 = 0 := by
    change h.1 1 - c * h₀.1 1 = 0
    dsimp only [c]
    rw [div_mul_cancel₀ _ hh₀_ne, sub_self]
  have hL_split : L h = L h_ker + c * L h₀ := by
    have : h = h_ker + c • h₀ := by simp [h_ker]
    conv_lhs => rw [this]
    rw [map_add, map_smul, smul_eq_mul]
  have hT_add (f g : TauCeti.localSchwartz K) :
      nonarchWeilDistribution hα μ (f.1 + g.1) =
        nonarchWeilDistribution hα μ f.1 + nonarchWeilDistribution hα μ g.1 := by
    rw [nonarchWeilDistribution_eq_connesPV_translate,
      nonarchWeilDistribution_eq_connesPV_translate,
      nonarchWeilDistribution_eq_connesPV_translate]
    exact nonarchConnesPV_add hα μ
      (TauCeti.localSchwartz_comp_homeomorph f.2 (Homeomorph.addLeft 1))
      (TauCeti.localSchwartz_comp_homeomorph g.2 (Homeomorph.addLeft 1))
  have hT_smul (a : ℂ) (f : TauCeti.localSchwartz K) :
      nonarchWeilDistribution hα μ (a • f.1) = a * nonarchWeilDistribution hα μ f.1 := by
    rw [nonarchWeilDistribution_eq_connesPV_translate,
      nonarchWeilDistribution_eq_connesPV_translate]
    exact nonarchConnesPV_smul hα μ a (fun x ↦ f.1 (1 + x))
  have hT_split : nonarchWeilDistribution hα μ h.1 =
      nonarchWeilDistribution hα μ h_ker.1 + c * nonarchWeilDistribution hα μ h₀.1 := by
    have : h = h_ker + c • h₀ := by simp [h_ker]
    conv_lhs => rw [this]
    change nonarchWeilDistribution hα μ (h_ker.1 + (c • h₀).1) = _
    rw [hT_add h_ker (c • h₀), show (c • h₀).1 = c • h₀.1 from rfl, hT_smul]
  rw [hL_split, hT_split, hker h_ker h_ker1, hh₀_eq]

omit [MeasurableSpace Kˣ] in
/-- When $\alpha$ is trivial on $\mathcal{O}_K$ ($c(\alpha) \le 0$, which includes the standard
local additive character at every finite place of a number field), the inverse Fourier transform
$h_0 = \mathcal{F}_\alpha^{-1}(\mathbf{1}_{\mathcal{O}_K^\times})$ satisfies
$$h_0(1) = \sqrt{q_K^{c(\alpha)}}\,(1 - q_K^{-1}) \ne 0.$$ -/
theorem fourierInv_unitIndicator_apply_one_of_conductor_le_zero {α : AddChar K ℂ}
    (hα : TauCeti.IsSmoothUnitaryAddChar α) (hc : addCharConductor hα ≤ 0) :
    (∫ x, (TauCeti.valuationSphere K 0).indicator (fun _ ↦ (1 : ℂ)) x *
        α (-(1 * x)) ∂(selfDualAddHaar hα)) =
      ((Real.sqrt ((Nat.card 𝓀[K] : ℝ) ^ (addCharConductor hα)) *
        (1 - (Nat.card 𝓀[K] : ℝ)⁻¹) : ℝ) : ℂ) := by
  set ν := selfDualAddHaar hα
  have hcongr :
      (fun x : K ↦ (TauCeti.valuationSphere K 0).indicator (fun _ ↦ (1 : ℂ)) x * α (-(1 * x))) =
      (TauCeti.valuationSphere K 0).indicator (fun _ ↦ (1 : ℂ)) := by
    ext x
    by_cases hx : x ∈ TauCeti.valuationSphere K 0
    · rw [Set.indicator_of_mem hx, one_mul, one_mul]
      have hx0 : -x ∈ TauCeti.valuationBall K (addCharConductor hα) := by
        have hxB0 : -x ∈ TauCeti.valuationBall K 0 := by
          refine (TauCeti.valuationBallAddSubgroup K 0).neg_mem ?_
          rw [TauCeti.valuationSphere_eq_sdiff] at hx
          exact hx.1
        rcases hxB0 with h0 | hle
        · exact h0 ▸ TauCeti.zero_mem_valuationBall _
        · exact Or.inr ((WithZero.exp_le_exp.mpr hc).trans hle)
      exact apply_eq_one_of_mem_valuationBall_conductor hα hx0
    · rw [Set.indicator_of_notMem hx, zero_mul]
  rw [hcongr, integral_indicator (isOpen_valuationSphere_aux 0).measurableSet,
    setIntegral_const, Complex.real_smul, mul_one]
  congr 1
  rw [show ν = ENNReal.ofReal (Real.sqrt ((Nat.card 𝓀[K] : ℝ) ^ (addCharConductor hα))) •
      TauCeti.localAddHaar K from selfDualAddHaar_def hα,
    Measure.real, smul_apply, smul_eq_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (Real.sqrt_nonneg _), TauCeti.localAddHaar_valuationSphere,
    neg_zero, zpow_zero, mul_one,
    ENNReal.toReal_sub_of_le
      (ENNReal.inv_le_one.mpr (by exact_mod_cast (Finite.one_lt_card : 1 < Nat.card 𝓀[K]).le))
      ENNReal.one_ne_top,
    ENNReal.toReal_one, ENNReal.toReal_inv, ENNReal.toReal_natCast]

/-- Uniqueness from $\langle \widehat{T}, \mathbf{1}_{\mathcal{O}_K^\times}\rangle = 0$ when
$c(\alpha) \le 0$: $T_\alpha$ is the unique $\mathbb{C}$-linear functional on $C_c^\infty(K)$
restricting on $\ker(\delta_1)$ to the singular integral
$\mu(\mathcal{O}_K^\times)\frac{q_K}{q_K-1}\int_K \frac{h(x)}{\lvert 1 - x \rvert_K}\,d\mu_K(x)$
and vanishing on $\mathcal{F}_\alpha^{-1}(\mathbf{1}_{\mathcal{O}_K^\times})$. -/
theorem nonarchWeilDistribution_unique_of_conductor_le_zero [BorelSpace Kˣ] {α : AddChar K ℂ}
    (hα : TauCeti.IsSmoothUnitaryAddChar α) (hc : addCharConductor hα ≤ 0)
    (μ : Measure Kˣ) [μ.IsHaarMeasure]
    (L : TauCeti.localSchwartz K →ₗ[ℂ] ℂ)
    (hker : ∀ h : TauCeti.localSchwartz K, h.1 1 = 0 →
      L h = (μ.real (TauCeti.unitFiltration K 0 : Set Kˣ) : ℂ) *
        (((Nat.card 𝓀[K] : ℝ) / ((Nat.card 𝓀[K] : ℝ) - 1) : ℝ) : ℂ) *
        ∫ x : K, h.1 x / ((TauCeti.normalizedAbsoluteValue K (1 - x) : ℝ) : ℂ)
          ∂(TauCeti.localAddHaar K))
    (hnorm : ∀ h₀ : TauCeti.localSchwartz K,
      (∀ y, h₀.1 y = ∫ x, (TauCeti.valuationSphere K 0).indicator (fun _ ↦ (1 : ℂ)) x *
        α (-(y * x)) ∂(selfDualAddHaar hα)) → L h₀ = 0)
    (h : TauCeti.localSchwartz K) :
    L h = nonarchWeilDistribution hα μ h.1 := by
  set ν := selfDualAddHaar hα
  set χ : K → ℂ := (TauCeti.valuationSphere K 0).indicator (fun _ ↦ (1 : ℂ))
  have hχ_s : χ ∈ TauCeti.localSchwartz K := by
    have hcomp : IsCompact (TauCeti.valuationSphere K 0) := by
      rw [← TauCeti.image_unitFiltration_zero_eq_valuationSphere_zero]
      exact (TauCeti.isCompact_unitFiltration 0).image Units.continuous_val
    exact TauCeti.localSchwartz_indicator_isCompact_isOpen hcomp (isOpen_valuationSphere_aux 0) 1
  let h₀_fun : K → ℂ := fun y ↦ ∫ x, χ x * α (-(y * x)) ∂ν
  have hh₀_eq_ft : h₀_fun = localFourier1D α ν (fun z ↦ χ (-z)) := by
    ext y
    dsimp only [h₀_fun]
    rw [localFourier1D_def]
    have hneg := integral_neg_eq_self (fun z ↦ χ z * α (-(y * z))) ν
    rw [← hneg]
    refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
    dsimp only
    congr 2; ring
  have hh₀_s : h₀_fun ∈ TauCeti.localSchwartz K := by
    rw [hh₀_eq_ft]
    exact localFourier1D_mem_localSchwartz hα
      (TauCeti.localSchwartz_comp_homeomorph hχ_s (Homeomorph.neg K))
  let h₀ : TauCeti.localSchwartz K := ⟨h₀_fun, hh₀_s⟩
  have hh₀_ne : h₀.1 1 ≠ 0 := by
    change h₀_fun 1 ≠ 0
    dsimp only [h₀_fun, χ]
    rw [fourierInv_unitIndicator_apply_one_of_conductor_le_zero hα hc]
    have hq : (1 : ℝ) < (Nat.card 𝓀[K] : ℝ) := by
      exact_mod_cast (Finite.one_lt_card : 1 < Nat.card 𝓀[K])
    have hpos1 : 0 < Real.sqrt ((Nat.card 𝓀[K] : ℝ) ^ (addCharConductor hα)) :=
      Real.sqrt_pos.mpr (zpow_pos (zero_lt_one.trans hq) _)
    have hpos2 : 0 < 1 - (Nat.card 𝓀[K] : ℝ)⁻¹ :=
      sub_pos.mpr (inv_lt_one_of_one_lt₀ hq)
    exact Complex.ofReal_ne_zero.mpr (mul_pos hpos1 hpos2).ne'
  refine nonarchWeilDistribution_unique hα μ L
    (fun f hf1 ↦ by
      rw [hker f hf1, nonarchWeilDistribution_eq_of_apply_one hα μ f.2 hf1])
    hh₀_ne ?_ h
  rw [hnorm h₀ (fun _ ↦ rfl)]
  exact (nonarchWeilDistribution_fourierInv_unitIndicator hα μ).symm


end ConnesWeilUnits

end HeckeAnalytic
