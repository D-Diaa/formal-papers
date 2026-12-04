module

public import PaperLib.Analysis.Normed.BaseNormSpace.Basic
public import TauCeti.MeasureTheory.Function.Lp.Order

/-!
# Strong Abstract State Space Instances on `ℝ`, `ℓ¹`, and `L¹(μ)`

This module constructs the canonical `IsStrongAbstractStateSpace` instances on the real line `ℝ`,
nonempty finite `ℓ¹` spaces `PiLp 1`, and Lebesgue `L¹(μ)` spaces possessing a measurable set of
finite positive measure, together with the Euclidean `ℓ²_2` non-abstract-state-space theorem.

## Main definitions

- `PaperLib.BaseNormSpace.piLpBaseFunctional`: coordinate-sum base functional on
  `PiLp 1 (fun _ : ι ↦ ℝ)` for `[Fintype ι]`.
- `PaperLib.BaseNormSpace.lpBaseFunctional`: Lebesgue integral base functional on
  `MeasureTheory.Lp ℝ 1 μ`.

## Main results

- `PaperLib.BaseNormSpace.instIsStrongAbstractStateSpaceReal`: strong abstract state space instance
  on `ℝ` with `ContinuousLinearMap.id ℝ ℝ`.
- `PaperLib.BaseNormSpace.instIsStrongAbstractStateSpacePiLp`: strong abstract state space instance
  on `PiLp 1 (fun _ : ι ↦ ℝ)` for `[Fintype ι] [Nonempty ι]`.
- `PaperLib.BaseNormSpace.lp_isStrongAbstractStateSpace`,
  `PaperLib.BaseNormSpace.instIsStrongAbstractStateSpaceLpCount`: strong abstract state space
  instances on `MeasureTheory.Lp ℝ 1 μ` and counting-measure `ℓ¹(α)`.
- `PaperLib.BaseNormSpace.not_isAbstractStateSpace_piLp_two`: negative separation theorem showing
  `PiLp 2 (Fin 2)` with coordinate sum is not an abstract state space.

## References

- E. M. Alfsen, *Compact Convex Sets and Boundary Integrals*, Springer, 1971,
  DOI `10.1007/978-3-642-65009-3`.
- A. J. Ellis, *The Duality of Partially Ordered Normed Linear Spaces*, J. London Math. Soc.
  s1-39 (1964), 730–744, DOI `10.1112/jlms/s1-39.1.730`.
- D. L. Cohn, *Measure Theory*, 2nd ed., Springer, 2013, DOI `10.1007/978-1-4614-6956-8`.
- V. I. Bogachev, *Measure Theory*, Vol. I, Springer, 2007, DOI `10.1007/978-3-540-34514-5`.
-/

public section

noncomputable section

open MeasureTheory Metric Set
open scoped ENNReal Pointwise

namespace PaperLib.BaseNormSpace

section ConcreteInstances

private lemma mem_baseUnitBall_of_pos_neg_norm {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [PartialOrder X] [IsOrderedAddMonoid X] [PosSMulMono ℝ X]
    {f : X →L[ℝ] ℝ} (hf_eq : ∀ ⦃w : X⦄, 0 ≤ w → f w = ‖w‖)
    {u x y₀ z₀ : X} (hu : u ∈ baseStateSet f) (hy₀ : 0 ≤ y₀) (hz₀ : 0 ≤ z₀)
    (hx_eq : y₀ - z₀ = x) (hf_norm : f y₀ + f z₀ = ‖x‖) (hx1 : ‖x‖ ≤ 1) :
    x ∈ baseUnitBall f := by
  let t : ℝ := (1 - ‖x‖) / 2
  have ht : 0 ≤ t := by dsimp [t]; linarith
  let y : X := y₀ + t • u
  let z : X := z₀ + t • u
  have hy : 0 ≤ y := add_nonneg hy₀ (smul_nonneg ht hu.1)
  have hz : 0 ≤ z := add_nonneg hz₀ (smul_nonneg ht hu.1)
  have hyz_sub : y - z = x := by dsimp [y, z]; rw [add_sub_add_right_eq_sub, hx_eq]
  have hsum : f y + f z = 1 := by
    dsimp [y, z, t]
    simp only [map_add, map_smul, smul_eq_mul, hu.2, mul_one]
    linarith [hf_norm]
  rw [← hyz_sub, baseUnitBall_def]
  have hfy : 0 ≤ f y := hf_eq hy ▸ norm_nonneg y
  have hfz : 0 ≤ f z := hf_eq hz ▸ norm_nonneg z
  rcases hfy.eq_or_lt with hfy0 | hfypos
  · have hy0 : y = 0 := by rw [← norm_eq_zero, ← hf_eq hy, ← hfy0]
    rw [hy0, zero_sub]
    exact subset_convexHull ℝ _ (Or.inr (Set.neg_mem_neg.mpr ⟨hz, by linarith⟩))
  · rcases hfz.eq_or_lt with hfz0 | hfzpos
    · have hz0 : z = 0 := by rw [← norm_eq_zero, ← hf_eq hz, ← hfz0]
      rw [hz0, sub_zero]
      exact subset_convexHull ℝ _ (Or.inl ⟨hy, by linarith⟩)
    · have huK : (f y)⁻¹ • y ∈ baseStateSet f :=
        ⟨smul_nonneg (inv_nonneg.mpr hfy) hy, by simp [inv_mul_cancel₀ hfypos.ne']⟩
      have hvK : -((f z)⁻¹ • z) ∈ -baseStateSet f := Set.neg_mem_neg.mpr
        ⟨smul_nonneg (inv_nonneg.mpr hfz) hz, by simp [inv_mul_cancel₀ hfzpos.ne']⟩
      have heq : f y • ((f y)⁻¹ • y) + f z • (-((f z)⁻¹ • z)) = y - z := by
        rw [smul_neg, smul_smul, mul_inv_cancel₀ hfypos.ne', one_smul,
          smul_smul, mul_inv_cancel₀ hfzpos.ne', one_smul, sub_eq_add_neg]
      rw [← heq]
      exact convex_baseUnitBall f (subset_convexHull ℝ _ (Or.inl huK))
        (subset_convexHull ℝ _ (Or.inr hvK)) hfy hfz hsum

private lemma real_closedBall_subset_baseUnitBall :
    closedBall (0 : ℝ) 1 ⊆ baseUnitBall (ContinuousLinearMap.id ℝ ℝ) := by
  intro x hx
  rw [mem_closedBall_zero_iff, Real.norm_eq_abs] at hx
  rw [baseUnitBall_def]
  have h1 : (1 : ℝ) ∈ baseStateSet (ContinuousLinearMap.id ℝ ℝ) := ⟨zero_le_one, rfl⟩
  have hm1 : (-1 : ℝ) ∈ -baseStateSet (ContinuousLinearMap.id ℝ ℝ) := by simp
  have hconv : Convex ℝ (baseUnitBall (ContinuousLinearMap.id ℝ ℝ)) := convex_convexHull ℝ _
  let a : ℝ := (1 + x) / 2
  let b : ℝ := (1 - x) / 2
  have ha : 0 ≤ a := by dsimp only [a]; linarith [(abs_le.mp hx).1]
  have hb : 0 ≤ b := by dsimp only [b]; linarith [(abs_le.mp hx).2]
  have hab : a + b = 1 := by dsimp [a, b]; ring
  have hx_eq : a • (1 : ℝ) + b • (-1 : ℝ) = x := by
    change a * (1 : ℝ) + b * (-1 : ℝ) = x
    dsimp only [a, b]
    ring
  rw [← hx_eq]
  exact hconv (subset_convexHull ℝ _ (Or.inl h1)) (subset_convexHull ℝ _ (Or.inr hm1)) ha hb hab

/-- The real line `ℝ` with identity base functional `ContinuousLinearMap.id ℝ ℝ` is a strong
abstract state space. -/
instance instIsStrongAbstractStateSpaceReal :
    IsStrongAbstractStateSpace (ContinuousLinearMap.id ℝ ℝ) where
  isClosed_nonneg := isClosed_Ici
  apply_eq_norm_of_nonneg _ hx := (abs_of_nonneg hx).symm
  ball_subset_baseUnitBall := ball_subset_closedBall.trans real_closedBall_subset_baseUnitBall
  baseUnitBall_subset_closedBall := convexHull_min
    (by
      rintro x (hx | hx)
      · rw [mem_closedBall_zero_iff, Real.norm_eq_abs, abs_of_nonneg hx.1]; exact hx.2.le
      · rw [Set.mem_neg] at hx
        rw [mem_closedBall_zero_iff, ← norm_neg, Real.norm_eq_abs, abs_of_nonneg hx.1]
        exact hx.2.le)
    (convex_closedBall 0 1)
  closedBall_subset_baseUnitBall := real_closedBall_subset_baseUnitBall

/-- The canonical `ℓ¹`-sum base functional `x ↦ ∑ i, x i` on `PiLp 1 (fun _ : ι ↦ ℝ)`. -/
def piLpBaseFunctional (ι : Type*) [Fintype ι] : PiLp 1 (fun _ : ι ↦ ℝ) →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ ∑ i : ι, x i
      map_add' := fun x y ↦ by simp [PiLp.add_apply, Finset.sum_add_distrib]
      map_smul' := fun c x ↦ by simp [PiLp.smul_apply, Finset.mul_sum] }
    1
    (fun x ↦ by
      change ‖∑ i : ι, x i‖ ≤ 1 * ‖x‖
      rw [one_mul, Real.norm_eq_abs, PiLp.norm_eq_of_L1]
      exact (Finset.abs_sum_le_sum_abs _ _).trans_eq
        (Finset.sum_congr rfl fun i _ ↦ (Real.norm_eq_abs _).symm))

/-- Pointwise evaluation of `piLpBaseFunctional`. -/
@[simp, grind =]
theorem piLpBaseFunctional_apply {ι : Type*} [Fintype ι] (x : PiLp 1 (fun _ : ι ↦ ℝ)) :
    piLpBaseFunctional ι x = ∑ i : ι, x i := by rfl

private lemma piLp_closedBall_subset_baseUnitBall {ι : Type*} [Fintype ι] [Nonempty ι] :
    closedBall (0 : PiLp 1 (fun _ : ι ↦ ℝ)) 1 ⊆ baseUnitBall (piLpBaseFunctional ι) := by
  let u : PiLp 1 (fun _ : ι ↦ ℝ) := WithLp.toLp 1 (fun _ ↦ ((Fintype.card ι : ℝ)⁻¹))
  have hcard : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  have huK : u ∈ baseStateSet (piLpBaseFunctional ι) :=
    ⟨fun _ ↦ inv_nonneg.mpr hcard.le, by simp [u, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]⟩
  have hf_eq : ∀ ⦃w : PiLp 1 (fun _ : ι ↦ ℝ)⦄, 0 ≤ w → piLpBaseFunctional ι w = ‖w‖ := by
    intro w hw
    rw [piLpBaseFunctional_apply, PiLp.norm_eq_of_L1]
    exact Finset.sum_congr rfl fun i _ ↦ (Real.norm_of_nonneg (hw i)).symm
  intro x hx
  rw [mem_closedBall_zero_iff] at hx
  have hsum_abs : piLpBaseFunctional ι x⁺ + piLpBaseFunctional ι x⁻ = ‖x‖ := by
    rw [piLpBaseFunctional_apply, piLpBaseFunctional_apply, ← Finset.sum_add_distrib,
      PiLp.norm_eq_of_L1]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change max (x i) 0 + max (-x i) 0 = ‖x i‖
    rw [Real.norm_eq_abs]
    rcases le_total 0 (x i) with hxi | hxi
    · rw [max_eq_left hxi, max_eq_right (neg_nonpos.mpr hxi), add_zero, abs_of_nonneg hxi]
    · rw [max_eq_right hxi, max_eq_left (neg_nonneg.mpr hxi), zero_add, abs_of_nonpos hxi]
  exact mem_baseUnitBall_of_pos_neg_norm hf_eq huK (posPart_nonneg x) (negPart_nonneg x)
    (posPart_sub_negPart x) hsum_abs hx

/-- Every nonempty finite `ℓ¹` space `PiLp 1 (fun _ : ι ↦ ℝ)` with sum functional
`piLpBaseFunctional ι` is a strong abstract state space. -/
instance instIsStrongAbstractStateSpacePiLp {ι : Type*} [Fintype ι] [Nonempty ι] :
    IsStrongAbstractStateSpace (piLpBaseFunctional ι) where
  isClosed_nonneg := by
    have heq : {x : PiLp 1 (fun _ : ι ↦ ℝ) | 0 ≤ x} =
        ⋂ i : ι, (fun x : PiLp 1 (fun _ : ι ↦ ℝ) ↦ x i) ⁻¹' Set.Ici 0 := by
      ext x; simp [← WithLp.ofLp_le_ofLp, Pi.le_def]
    rw [heq]
    exact isClosed_iInter fun i ↦ isClosed_Ici.preimage (PiLp.continuous_apply 1 (fun _ : ι ↦ ℝ) i)
  apply_eq_norm_of_nonneg x hx := by
    rw [piLpBaseFunctional_apply, PiLp.norm_eq_of_L1]
    exact Finset.sum_congr rfl fun i _ ↦ (Real.norm_of_nonneg (hx i)).symm
  ball_subset_baseUnitBall := ball_subset_closedBall.trans piLp_closedBall_subset_baseUnitBall
  baseUnitBall_subset_closedBall := convexHull_min
    (by
      rintro x (hx | hx)
      · rw [mem_closedBall_zero_iff, PiLp.norm_eq_of_L1]
        have hsum : ∑ i : ι, ‖x i‖ = piLpBaseFunctional ι x :=
          Finset.sum_congr rfl fun i _ ↦ Real.norm_of_nonneg (hx.1 i)
        rw [hsum, hx.2]
      · rw [Set.mem_neg] at hx
        rw [mem_closedBall_zero_iff, ← norm_neg, PiLp.norm_eq_of_L1]
        have hsum : ∑ i : ι, ‖(-x) i‖ = piLpBaseFunctional ι (-x) :=
          Finset.sum_congr rfl fun i _ ↦ Real.norm_of_nonneg (hx.1 i)
        rw [hsum, hx.2])
    (convex_closedBall 0 1)
  closedBall_subset_baseUnitBall := piLp_closedBall_subset_baseUnitBall

/-- The Lebesgue integral base functional `g ↦ ∫ a, g a ∂μ` on `MeasureTheory.Lp ℝ 1 μ`. -/
noncomputable def lpBaseFunctional {α : Type*} [MeasurableSpace α] (μ : Measure α) :
    MeasureTheory.Lp ℝ 1 μ →L[ℝ] ℝ :=
  MeasureTheory.L1.integralCLM (α := α) (E := ℝ) (μ := μ)

/-- Pointwise evaluation of `lpBaseFunctional`. -/
@[simp, grind =]
theorem lpBaseFunctional_apply {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (g : MeasureTheory.Lp ℝ 1 μ) :
    lpBaseFunctional μ g = ∫ a, g a ∂μ :=
  (MeasureTheory.L1.integral_eq g).symm.trans (MeasureTheory.L1.integral_eq_integral g)

private lemma lp_closedBall_subset_baseUnitBall {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (hs : ∃ s : Set α, MeasurableSet s ∧ 0 < μ s ∧ μ s < ⊤) :
    closedBall (0 : MeasureTheory.Lp ℝ 1 μ) 1 ⊆ baseUnitBall (lpBaseFunctional μ) := by
  obtain ⟨s, hs_meas, hs_pos, hs_lt⟩ := hs
  have hμ_pos : 0 < (μ s).toReal := ENNReal.toReal_pos hs_pos.ne' hs_lt.ne
  let c : ℝ := (μ s).toReal⁻¹
  have hc_nonneg : 0 ≤ c := inv_nonneg.mpr hμ_pos.le
  let ind : α → ℝ := s.indicator (fun _ ↦ c)
  have hind_int : Integrable ind μ := ((integrableOn_const hs_lt.ne).integrable_indicator hs_meas)
  let u : MeasureTheory.Lp ℝ 1 μ := hind_int.toL1 ind
  have hu_ae : u =ᵐ[μ] ind := MeasureTheory.Integrable.coeFn_toL1 hind_int
  have hu_pos : 0 ≤ u := (MeasureTheory.Lp.coeFn_nonneg u).mp <| by
    filter_upwards [hu_ae] with a ha
    rw [ha]
    exact Set.indicator_nonneg (fun _ _ ↦ hc_nonneg) a
  have hu_int : lpBaseFunctional μ u = 1 := by
    rw [lpBaseFunctional_apply, integral_congr_ae hu_ae, integral_indicator hs_meas,
      setIntegral_const, smul_eq_mul, measureReal_def]
    exact mul_inv_cancel₀ hμ_pos.ne'
  have huK : u ∈ baseStateSet (lpBaseFunctional μ) := ⟨hu_pos, hu_int⟩
  have hf_eq : ∀ ⦃w : MeasureTheory.Lp ℝ 1 μ⦄, 0 ≤ w → lpBaseFunctional μ w = ‖w‖ := by
    intro w hw
    rw [lpBaseFunctional_apply, MeasureTheory.L1.norm_eq_integral_norm w]
    exact integral_congr_ae (((MeasureTheory.Lp.coeFn_nonneg w).mpr hw).mono fun _ ha ↦
      (Real.norm_of_nonneg ha).symm)
  intro x hx
  rw [mem_closedBall_zero_iff] at hx
  have hx_norm_eq : lpBaseFunctional μ x⁺ + lpBaseFunctional μ x⁻ = ‖x‖ := by
    rw [lpBaseFunctional_apply, lpBaseFunctional_apply,
      ← integral_add (MeasureTheory.L1.integrable_coeFn x⁺) (MeasureTheory.L1.integrable_coeFn x⁻),
      MeasureTheory.L1.norm_eq_integral_norm x]
    refine integral_congr_ae ?_
    filter_upwards [MeasureTheory.Lp.coeFn_sup x 0, MeasureTheory.Lp.coeFn_sup (-x) 0,
      MeasureTheory.Lp.coeFn_zero ℝ 1 μ, MeasureTheory.Lp.coeFn_neg x] with a hpos hneg hz hn
    change (x ⊔ 0) a + ((-x) ⊔ 0) a = ‖x a‖
    rw [hpos, hneg, Pi.sup_apply, Pi.sup_apply, hz, hn, Pi.zero_apply, Pi.neg_apply,
      Real.norm_eq_abs]
    rcases le_total 0 (x a) with hxa | hxa
    · rw [sup_eq_left.mpr hxa, sup_eq_right.mpr (neg_nonpos.mpr hxa), add_zero, abs_of_nonneg hxa]
    · rw [sup_eq_right.mpr hxa, sup_eq_left.mpr (neg_nonneg.mpr hxa), zero_add, abs_of_nonpos hxa]
  exact mem_baseUnitBall_of_pos_neg_norm hf_eq huK (posPart_nonneg x) (negPart_nonneg x)
    (posPart_sub_negPart x) hx_norm_eq hx

/-- Every real `L¹(μ)` space possessing a measurable set of finite positive measure is a strong
abstract state space with respect to `lpBaseFunctional μ`. -/
theorem lp_isStrongAbstractStateSpace {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (hs : ∃ s : Set α, MeasurableSet s ∧ 0 < μ s ∧ μ s < ⊤) :
    IsStrongAbstractStateSpace (lpBaseFunctional μ) where
  isClosed_nonneg := isClosed_Ici
  apply_eq_norm_of_nonneg g hg := by
    rw [lpBaseFunctional_apply, MeasureTheory.L1.norm_eq_integral_norm g]
    refine integral_congr_ae ?_
    filter_upwards [(MeasureTheory.Lp.coeFn_nonneg g).mpr hg] with a ha
    exact (Real.norm_of_nonneg ha).symm
  ball_subset_baseUnitBall := ball_subset_closedBall.trans (lp_closedBall_subset_baseUnitBall hs)
  baseUnitBall_subset_closedBall := convexHull_min
    (by
      rintro g (hg | hg)
      · rw [mem_closedBall_zero_iff, MeasureTheory.L1.norm_eq_integral_norm g]
        have hpos := (MeasureTheory.Lp.coeFn_nonneg g).mpr hg.1
        rw [integral_congr_ae (hpos.mono fun a ha ↦ Real.norm_of_nonneg ha)]
        exact (lpBaseFunctional_apply μ g ▸ hg.2).le
      · rw [Set.mem_neg] at hg
        rw [mem_closedBall_zero_iff, ← norm_neg, MeasureTheory.L1.norm_eq_integral_norm (-g)]
        have hpos := (MeasureTheory.Lp.coeFn_nonneg (-g)).mpr hg.1
        rw [integral_congr_ae (hpos.mono fun a ha ↦ Real.norm_of_nonneg ha)]
        exact (lpBaseFunctional_apply μ (-g) ▸ hg.2).le)
    (convex_closedBall 0 1)
  closedBall_subset_baseUnitBall := lp_closedBall_subset_baseUnitBall hs

/-- Specialization of `lp_isStrongAbstractStateSpace` to counting measure on any nonempty type. -/
instance instIsStrongAbstractStateSpaceLpCount {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] [Nonempty α] :
    IsStrongAbstractStateSpace (lpBaseFunctional (Measure.count : Measure α)) :=
  lp_isStrongAbstractStateSpace Measure.count
    ⟨{Classical.arbitrary α}, measurableSet_singleton _, by simp, by simp⟩

/-- Negative separation witness: `PiLp 2 (fun _ : Fin 2 ↦ ℝ)` (Euclidean `ℝ²`) with the coordinate
sum functional is not an abstract state space (the norm fails additivity on positive vectors). -/
theorem not_isAbstractStateSpace_piLp_two :
    ¬ IsAbstractStateSpace
      (LinearMap.mkContinuous
        { toFun := fun x : PiLp 2 (fun _ : Fin 2 ↦ ℝ) ↦ x 0 + x 1
          map_add' := fun x y ↦ by simp; ring
          map_smul' := fun c x ↦ by simp; ring }
        2
        (fun x ↦ by
          rw [LinearMap.coe_mk, AddHom.coe_mk, Real.norm_eq_abs]
          have h0 : |x 0| ≤ ‖x‖ := by
            simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x 0
          have h1 : |x 1| ≤ ‖x‖ := by
            simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x 1
          exact (abs_add_le _ _).trans (by linarith))) := by
  intro hass
  let f₂ : PiLp 2 (fun _ : Fin 2 ↦ ℝ) →L[ℝ] ℝ :=
    LinearMap.mkContinuous
      { toFun := fun x ↦ x 0 + x 1
        map_add' := fun x y ↦ by simp; ring
        map_smul' := fun c x ↦ by simp; ring }
      2
      (fun x ↦ by
        rw [LinearMap.coe_mk, AddHom.coe_mk, Real.norm_eq_abs]
        have h0 : |x 0| ≤ ‖x‖ := by
          simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x 0
        have h1 : |x 1| ≤ ‖x‖ := by
          simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x 1
        exact (abs_add_le _ _).trans (by linarith))
  have hal : HasALNorm (PiLp 2 (fun _ : Fin 2 ↦ ℝ)) := hasALNorm f₂
  let e0 : PiLp 2 (fun _ : Fin 2 ↦ ℝ) := WithLp.toLp 2 ![1, 0]
  let e1 : PiLp 2 (fun _ : Fin 2 ↦ ℝ) := WithLp.toLp 2 ![0, 1]
  have he0 : 0 ≤ e0 := fun i ↦ by fin_cases i <;> norm_num [e0]
  have he1 : 0 ≤ e1 := fun i ↦ by fin_cases i <;> norm_num [e1]
  have hadd := hal.norm_add_eq_add he0 he1
  have hn0 : ‖e0‖ = 1 := by simp [e0, PiLp.norm_eq_of_L2, Fin.sum_univ_two]
  have hn1 : ‖e1‖ = 1 := by simp [e1, PiLp.norm_eq_of_L2, Fin.sum_univ_two]
  have hnsum : ‖e0 + e1‖ = Real.sqrt 2 := by
    simp [e0, e1, PiLp.norm_eq_of_L2, Fin.sum_univ_two]
    norm_num
  rw [hn0, hn1, hnsum] at hadd
  nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

end ConcreteInstances

end PaperLib.BaseNormSpace
