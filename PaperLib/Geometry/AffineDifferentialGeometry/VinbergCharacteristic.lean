module

public import PaperLib.Geometry.AffineDifferentialGeometry.HyperbolicSphere.DivisibleCone

import PaperLib.Geometry.AffineDifferentialGeometry.HyperbolicSphere.Asymptotics
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.OpenPos

/-!
# Vinberg–Koszul Characteristic Function and Dual Cocompactness

Construction (under standard Lean axioms) of the Vinberg–Koszul characteristic function
`φ_C(v) = ∫_{ξ ∈ C*} exp (-⟪ξ, v⟫) dξ` and its negative log-gradient (duality map)
`F_C(v) = (φ_C v)⁻¹ • ∫_{ξ ∈ C*} exp (-⟪ξ, v⟫) • ξ dξ` for a sharp open convex cone `C` in a
finite-dimensional real normed space, proving surjectivity, continuity, `GL`-equivariance, and
consequently cocompactness of the contragredient action on `projectivizeCone (openDualCone C)`.

## Main declarations

- `TauCeti.exists_compact_fundamentalSet_openDualCone`: if `Γ ≤ GL(ℝ, V)` preserves a sharp open
  convex cone `C` and acts cocompactly on `projectivizeCone C`, then
  `Γ.map (contragredientGLHom V)` acts cocompactly on `projectivizeCone (openDualCone C)`.

## Source correspondence

- Vinberg (1963), Koszul (1961), Vey (1970), Benoist (2004): proved under standard Lean axioms,
  dual cocompactness used in
  `TauCeti.benoist_loftin_divisible_strict_convexity_iff`.
-/

@[expose] public section

open Bornology Filter Function MeasureTheory Metric Module Set Topology
open scoped LinearAlgebra.Projectivization Pointwise

namespace TauCeti

section FinVinberg

private abbrev FinVec (m : ℕ) := Fin m → ℝ

private noncomputable def dotLinearMap (m : ℕ) (ξ : FinVec m) : FinVec m →ₗ[ℝ] ℝ where
  toFun v := ∑ i : Fin m, ξ i * v i
  map_add' v w := by simp [mul_add, Finset.sum_add_distrib]
  map_smul' c v := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by ring

private noncomputable def dotCLE (m : ℕ) : FinVec m ≃L[ℝ] StrongDual ℝ (FinVec m) :=
  ({ toFun := fun ξ ↦ (dotLinearMap m ξ).toContinuousLinearMap
     invFun := fun φ i ↦ φ (Pi.single i 1)
     map_add' := fun ξ₁ ξ₂ ↦ by
       ext v; simp [dotLinearMap, add_mul, Finset.sum_add_distrib]
     map_smul' := fun c ξ ↦ by
       ext v
       simp only [dotLinearMap, RingHom.id_apply, smul_apply, Pi.smul_apply,
         LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk, smul_eq_mul,
         Finset.mul_sum]
       exact Finset.sum_congr rfl fun i _ ↦ by ring
     left_inv := fun ξ ↦ by
       ext i
       simp only [dotLinearMap, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
         AddHom.coe_mk]
       rw [Finset.sum_eq_single i]
       · simp
       · intro j _ hji; simp [Pi.single_eq_of_ne hji]
       · intro hi; exact absurd (Finset.mem_univ i) hi
     right_inv := fun φ ↦ by
       ext v
       simp only [dotLinearMap, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
         AddHom.coe_mk]
       conv_rhs => rw [pi_eq_sum_univ v]
       simp only [map_sum, map_smul, smul_eq_mul, mul_comm]
       refine Finset.sum_congr rfl fun i _ ↦ ?_
       congr 2; ext j; simp [Pi.single_apply, eq_comm] } :
    FinVec m ≃ₗ[ℝ] StrongDual ℝ (FinVec m)).toContinuousLinearEquiv

private lemma dotCLE_apply {m : ℕ} (ξ v : FinVec m) :
    dotCLE m ξ v = ∑ i : Fin m, ξ i * v i := rfl

private lemma abs_dotCLE_le {m : ℕ} (ξ v : FinVec m) :
    |dotCLE m ξ v| ≤ (m : ℝ) * ‖ξ‖ * ‖v‖ := by
  rw [dotCLE_apply]
  calc |∑ i : Fin m, ξ i * v i|
      ≤ ∑ i : Fin m, |ξ i * v i| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i : Fin m, |ξ i| * |v i| := by simp [abs_mul]
    _ ≤ ∑ _i : Fin m, ‖ξ‖ * ‖v‖ := by
        refine Finset.sum_le_sum fun i _ ↦ mul_le_mul ?_ ?_ (abs_nonneg _) (norm_nonneg _)
        · simpa [Real.norm_eq_abs] using norm_le_pi_norm ξ i
        · simpa [Real.norm_eq_abs] using norm_le_pi_norm v i
    _ = (m : ℝ) * ‖ξ‖ * ‖v‖ := by simp [mul_assoc]

private lemma integrable_exp_neg_mul_abs {a : ℝ} (ha : 0 < a) :
    Integrable (fun t : ℝ ↦ Real.exp (-a * |t|)) volume := by
  have hpos : IntegrableOn (fun t : ℝ ↦ Real.exp (-a * |t|)) (Ioi 0) volume :=
    (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr ha) 0).congr_fun
      (fun t ht ↦ by rw [abs_of_pos ht]) measurableSet_Ioi
  have hneg : IntegrableOn (fun t : ℝ ↦ Real.exp (-a * |t|)) (Iic 0) volume :=
    (integrableOn_exp_mul_Iic ha 0).congr_fun
      (fun t ht ↦ by rw [abs_of_nonpos ht]; ring_nf) measurableSet_Iic
  rw [← integrableOn_univ, show (univ : Set ℝ) = Iic 0 ∪ Ioi 0 from Iic_union_Ioi.symm]
  exact hneg.union hpos

private lemma integrable_exp_neg_mul_norm {m : ℕ} (hm : 0 < m) {c : ℝ} (hc : 0 < c) :
    Integrable (fun ξ : FinVec m ↦ Real.exp (-c * ‖ξ‖)) volume := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have ha : 0 < c / m := div_pos hc hm_pos
  have hprod : Integrable (fun ξ : FinVec m ↦ ∏ i : Fin m, Real.exp (-(c / m) * |ξ i|)) volume :=
    Integrable.fintype_prod (μ := fun _ : Fin m ↦ (volume : Measure ℝ))
      (fun _ ↦ integrable_exp_neg_mul_abs ha)
  refine hprod.mono' (by fun_prop) (Eventually.of_forall fun ξ ↦ ?_)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_sum]
  refine Real.exp_le_exp.mpr ?_
  have hsum : ∑ i : Fin m, |ξ i| ≤ (m : ℝ) * ‖ξ‖ := by
    calc ∑ i : Fin m, |ξ i|
        ≤ ∑ _i : Fin m, ‖ξ‖ := Finset.sum_le_sum fun i _ ↦ by
          simpa [Real.norm_eq_abs] using norm_le_pi_norm ξ i
      _ = (m : ℝ) * ‖ξ‖ := by simp
  have hmul : ∑ i : Fin m, -(c / m) * |ξ i| = -(c / m) * ∑ i : Fin m, |ξ i| := by
    rw [Finset.mul_sum]
  rw [hmul]
  have hle : (c / m) * ∑ i : Fin m, |ξ i| ≤ c * ‖ξ‖ := by
    calc (c / m) * ∑ i : Fin m, |ξ i|
        ≤ (c / m) * ((m : ℝ) * ‖ξ‖) := mul_le_mul_of_nonneg_left hsum ha.le
      _ = c * ‖ξ‖ := by field_simp [hm_pos.ne']
  linarith

private lemma integrable_norm_mul_exp_neg_mul_norm {m : ℕ} (hm : 0 < m) {c : ℝ} (hc : 0 < c) :
    Integrable (fun ξ : FinVec m ↦ ‖ξ‖ * Real.exp (-c * ‖ξ‖)) volume := by
  refine ((integrable_exp_neg_mul_norm hm (half_pos hc)).const_mul (2 / c)).mono'
    (by fun_prop) (Eventually.of_forall fun ξ ↦ ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (Real.exp_pos _).le)]
  have hlin : c / 2 * ‖ξ‖ ≤ Real.exp (c / 2 * ‖ξ‖) := by
    linarith [Real.add_one_le_exp (c / 2 * ‖ξ‖)]
  have hmul := mul_le_mul_of_nonneg_right hlin (Real.exp_pos (-c * ‖ξ‖)).le
  have hexp : Real.exp (c / 2 * ‖ξ‖) * Real.exp (-c * ‖ξ‖) = Real.exp (-(c / 2) * ‖ξ‖) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [hexp] at hmul
  have := mul_le_mul_of_nonneg_left hmul (div_pos zero_lt_two hc).le
  have hsimp : (2 / c) * (c / 2 * ‖ξ‖ * Real.exp (-c * ‖ξ‖)) = ‖ξ‖ * Real.exp (-c * ‖ξ‖) := by
    field_simp [hc.ne']
  linarith

private noncomputable def dualConeFin {m : ℕ} (C : Set (FinVec m)) : Set (FinVec m) :=
  (dotCLE m) ⁻¹' openDualCone C

private lemma dualConeFin_eq_image {m : ℕ} (C : Set (FinVec m)) :
    dualConeFin C = (dotCLE m).symm '' openDualCone C := by
  ext ξ
  simp only [dualConeFin, mem_preimage, mem_image]
  exact ⟨fun h ↦ ⟨dotCLE m ξ, h, (dotCLE m).symm_apply_apply ξ⟩,
    fun ⟨φ, hφ, h⟩ ↦ h ▸ by simpa using hφ⟩

private lemma isSharpConvexCone_dualConeFin {m : ℕ} {C : Set (FinVec m)}
    (hC : IsSharpConvexCone C) : IsSharpConvexCone (dualConeFin C) := by
  rw [dualConeFin_eq_image]
  exact hC.isSharpConvexCone_openDualCone.image_cle (dotCLE m).symm

private lemma exists_pos_lower_bound_dualConeFin {m : ℕ} {C : Set (FinVec m)}
    (hC : IsSharpConvexCone C) {v : FinVec m} (hv : v ∈ C) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ξ ∈ dualConeFin C, δ * ‖ξ‖ ≤ dotCLE m ξ v := by
  have hD := isSharpConvexCone_dualConeFin hC
  obtain ⟨ξ₀, hξ₀⟩ := hD.nonempty
  have hS_comp : IsCompact (closure (dualConeFin C) ∩ sphere (0 : FinVec m) 1) :=
    (isCompact_sphere (0 : FinVec m) 1).inter_left isClosed_closure
  have hξ₀_ne : ξ₀ ≠ 0 := hD.ne_zero hξ₀
  have hξ₀_unit : ‖ξ₀‖⁻¹ • ξ₀ ∈ closure (dualConeFin C) ∩ sphere (0 : FinVec m) 1 := by
    have hn : 0 < ‖ξ₀‖ := norm_pos_iff.mpr hξ₀_ne
    exact ⟨hD.closure_smul_mem (subset_closure hξ₀) (inv_nonneg.mpr hn.le),
      by simp [norm_smul, inv_mul_cancel₀ hn.ne']⟩
  have hcont : Continuous (fun ξ : FinVec m ↦ dotCLE m ξ v) :=
    (ContinuousLinearMap.apply ℝ ℝ v).continuous.comp (dotCLE m).continuous
  obtain ⟨u₀, hu₀_mem, hu₀_min⟩ := hS_comp.exists_isMinOn ⟨_, hξ₀_unit⟩ hcont.continuousOn
  have hu₀_ne : u₀ ≠ 0 := ne_zero_of_mem_sphere one_ne_zero ⟨u₀, hu₀_mem.2⟩
  have hu₀_cl : dotCLE m u₀ ∈ closure (openDualCone C) := by
    have himg : (dotCLE m).toHomeomorph '' closure (dualConeFin C) = closure (openDualCone C) := by
      rw [(dotCLE m).toHomeomorph.image_closure]
      congr 1
      ext φ
      simp only [ContinuousLinearEquiv.coe_toHomeomorph, mem_image,
        dualConeFin, mem_preimage]
      exact ⟨fun ⟨ξ, hξ, h⟩ ↦ h ▸ hξ, fun hφ ↦ ⟨(dotCLE m).symm φ, by simpa using hφ, by simp⟩⟩
    exact himg ▸ ⟨u₀, hu₀_mem.1, rfl⟩
  have hδ_pos : 0 < dotCLE m u₀ v :=
    hC.mem_iff_forall_closure_openDualCone.mp hv (dotCLE m u₀) hu₀_cl
      ((map_ne_zero_iff (dotCLE m) (dotCLE m).injective).mpr hu₀_ne)
  refine ⟨dotCLE m u₀ v, hδ_pos, fun ξ hξ ↦ ?_⟩
  have hξ_ne : ξ ≠ 0 := hD.ne_zero hξ
  have hn : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ_ne
  have hunit : ‖ξ‖⁻¹ • ξ ∈ closure (dualConeFin C) ∩ sphere (0 : FinVec m) 1 :=
    ⟨hD.closure_smul_mem (subset_closure hξ) (inv_nonneg.mpr hn.le),
      by simp [norm_smul, inv_mul_cancel₀ hn.ne']⟩
  have hle : dotCLE m u₀ v ≤ dotCLE m (‖ξ‖⁻¹ • ξ) v := hu₀_min hunit
  have hsmul : dotCLE m (‖ξ‖⁻¹ • ξ) v = ‖ξ‖⁻¹ * dotCLE m ξ v := by
    simp [map_smul, smul_eq_mul]
  rw [hsmul] at hle
  calc dotCLE m u₀ v * ‖ξ‖ ≤ (‖ξ‖⁻¹ * dotCLE m ξ v) * ‖ξ‖ :=
        mul_le_mul_of_nonneg_right hle hn.le
    _ = dotCLE m ξ v := by field_simp [hn.ne']

private noncomputable def vinbergPhi {m : ℕ} (C : Set (FinVec m)) (v : FinVec m) : ℝ :=
  ∫ ξ in dualConeFin C, Real.exp (-dotCLE m ξ v)

private noncomputable def vinbergGradInt {m : ℕ} (C : Set (FinVec m)) (v : FinVec m) : FinVec m :=
  ∫ ξ in dualConeFin C, Real.exp (-dotCLE m ξ v) • ξ

private noncomputable def vinbergDualMap {m : ℕ} (C : Set (FinVec m)) (v : FinVec m) : FinVec m :=
  (vinbergPhi C v)⁻¹ • vinbergGradInt C v

private lemma integrableOn_exp_dualConeFin {m : ℕ} (hm : 0 < m) {C : Set (FinVec m)}
    (hC : IsSharpConvexCone C) {v : FinVec m} (hv : v ∈ C) :
    IntegrableOn (fun ξ : FinVec m ↦ Real.exp (-dotCLE m ξ v)) (dualConeFin C) volume := by
  obtain ⟨δ, hδ_pos, hδ⟩ := exists_pos_lower_bound_dualConeFin hC hv
  have hcont : Continuous (fun ξ : FinVec m ↦ Real.exp (-dotCLE m ξ v)) :=
    Real.continuous_exp.comp
      (continuous_neg.comp
        ((ContinuousLinearMap.apply ℝ ℝ v).continuous.comp (dotCLE m).continuous))
  refine (integrable_exp_neg_mul_norm hm hδ_pos).integrableOn.mono' hcont.aestronglyMeasurable
    ((ae_restrict_iff' (isSharpConvexCone_dualConeFin hC).isOpen.measurableSet).mpr
      (Eventually.of_forall fun ξ hξ ↦ by
        rw [Real.norm_of_nonneg (Real.exp_pos _).le]
        exact Real.exp_le_exp.mpr (by linarith [hδ ξ hξ])))

private lemma integrableOn_smul_exp_dualConeFin {m : ℕ} (hm : 0 < m) {C : Set (FinVec m)}
    (hC : IsSharpConvexCone C) {v : FinVec m} (hv : v ∈ C) :
    IntegrableOn (fun ξ : FinVec m ↦ Real.exp (-dotCLE m ξ v) • ξ) (dualConeFin C) volume := by
  obtain ⟨δ, hδ_pos, hδ⟩ := exists_pos_lower_bound_dualConeFin hC hv
  have hcont : Continuous (fun ξ : FinVec m ↦ Real.exp (-dotCLE m ξ v) • ξ) :=
    (Real.continuous_exp.comp
      (continuous_neg.comp
        ((ContinuousLinearMap.apply ℝ ℝ v).continuous.comp (dotCLE m).continuous))).smul
      continuous_id
  refine (integrable_norm_mul_exp_neg_mul_norm hm hδ_pos).integrableOn.mono'
    hcont.aestronglyMeasurable
    ((ae_restrict_iff' (isSharpConvexCone_dualConeFin hC).isOpen.measurableSet).mpr
      (Eventually.of_forall fun ξ hξ ↦ by
        rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, mul_comm]
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith [hδ ξ hξ]))
          (norm_nonneg _)))

private lemma vinbergPhi_pos {m : ℕ} (hm : 0 < m) {C : Set (FinVec m)}
    (hC : IsSharpConvexCone C) {v : FinVec m} (hv : v ∈ C) :
    0 < vinbergPhi C v := by
  have hD := isSharpConvexCone_dualConeFin hC
  rw [vinbergPhi, setIntegral_pos_iff_support_of_nonneg_ae
    (Eventually.of_forall fun ξ ↦ (Real.exp_pos _).le)
    (integrableOn_exp_dualConeFin hm hC hv)]
  have hsupp : Function.support (fun ξ : FinVec m ↦ Real.exp (-dotCLE m ξ v)) ∩ dualConeFin C =
      dualConeFin C :=
    inter_eq_right.mpr fun ξ _ ↦ (Real.exp_pos _).ne'
  rw [hsupp]
  exact hD.isOpen.measure_pos volume hD.nonempty

private lemma vinbergDualMap_mem_dualConeFin {m : ℕ} (hm : 0 < m) {C : Set (FinVec m)}
    (hC : IsSharpConvexCone C) {v : FinVec m} (hv : v ∈ C) :
    vinbergDualMap C v ∈ dualConeFin C := by
  have hD := isSharpConvexCone_dualConeFin hC
  have hphi_pos : 0 < vinbergPhi C v := vinbergPhi_pos hm hC hv
  rw [dualConeFin, mem_preimage, mem_openDualCone_iff]
  intro w hw0 hw_cl
  rw [vinbergDualMap, map_smul, smul_apply, smul_eq_mul]
  refine mul_pos (inv_pos.mpr hphi_pos) ?_
  let L : FinVec m →L[ℝ] ℝ :=
    (ContinuousLinearMap.apply ℝ ℝ w).comp (dotCLE m).toContinuousLinearMap
  change 0 < L (vinbergGradInt C v)
  rw [vinbergGradInt, ← L.integral_comp_comm (integrableOn_smul_exp_dualConeFin hm hC hv)]
  have hfun : ∀ ξ, L (Real.exp (-dotCLE m ξ v) • ξ) = Real.exp (-dotCLE m ξ v) * dotCLE m ξ w :=
    fun ξ ↦ by simp [L, map_smul, smul_eq_mul]
  simp_rw [hfun]
  have hint : IntegrableOn (fun ξ : FinVec m ↦ Real.exp (-dotCLE m ξ v) * dotCLE m ξ w)
      (dualConeFin C) volume := by
    change Integrable _ (volume.restrict (dualConeFin C))
    simpa [hfun] using L.integrable_comp (integrableOn_smul_exp_dualConeFin hm hC hv)
  have hnonneg : 0 ≤ᵐ[volume.restrict (dualConeFin C)]
      fun ξ : FinVec m ↦ Real.exp (-dotCLE m ξ v) * dotCLE m ξ w :=
    (ae_restrict_iff' hD.isOpen.measurableSet).mpr (Eventually.of_forall fun ξ hξ ↦
      mul_nonneg (Real.exp_pos _).le (hξ hw0 hw_cl).le)
  rw [setIntegral_pos_iff_support_of_nonneg_ae hnonneg hint]
  have hsupp : Function.support (fun ξ : FinVec m ↦ Real.exp (-dotCLE m ξ v) * dotCLE m ξ w) ∩
      dualConeFin C = dualConeFin C :=
    inter_eq_right.mpr fun ξ hξ ↦ (mul_pos (Real.exp_pos _) (hξ hw0 hw_cl)).ne'
  rw [hsupp]
  exact hD.isOpen.measure_pos volume hD.nonempty

private lemma continuousOn_vinbergPhi_and_grad {m : ℕ} (hm : 0 < m) {C : Set (FinVec m)}
    (hC : IsSharpConvexCone C) :
    ContinuousOn (vinbergPhi C) C ∧ ContinuousOn (vinbergGradInt C) C := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hD := isSharpConvexCone_dualConeFin hC
  suffices ∀ v₀ ∈ C, ContinuousAt (vinbergPhi C) v₀ ∧ ContinuousAt (vinbergGradInt C) v₀ by
    exact ⟨fun v hv ↦ (this v hv).1.continuousWithinAt,
      fun v hv ↦ (this v hv).2.continuousWithinAt⟩
  intro v₀ hv₀
  obtain ⟨δ, hδ_pos, hδ⟩ := exists_pos_lower_bound_dualConeFin hC hv₀
  let r : ℝ := δ / (2 * m)
  have hr_pos : 0 < r := div_pos hδ_pos (by positivity)
  have hlower : ∀ v ∈ ball v₀ r, ∀ ξ ∈ dualConeFin C, (δ / 2) * ‖ξ‖ ≤ dotCLE m ξ v := by
    intro v hv ξ hξ
    have hdiff : |dotCLE m ξ (v - v₀)| ≤ (δ / 2) * ‖ξ‖ := by
      calc |dotCLE m ξ (v - v₀)|
          ≤ (m : ℝ) * ‖ξ‖ * ‖v - v₀‖ := abs_dotCLE_le ξ (v - v₀)
        _ ≤ (m : ℝ) * ‖ξ‖ * r := mul_le_mul_of_nonneg_left (by
            simpa [mem_ball, dist_eq_norm] using hv.le) (by positivity)
        _ = (δ / 2) * ‖ξ‖ := by dsimp only [r]; field_simp [hm_pos.ne']
    have hsub : dotCLE m ξ v = dotCLE m ξ v₀ + dotCLE m ξ (v - v₀) := by
      rw [map_sub]; ring
    linarith [hδ ξ hξ, neg_abs_le (dotCLE m ξ (v - v₀))]
  constructor
  · refine continuousAt_of_dominated (bound := fun ξ : FinVec m ↦ Real.exp (-(δ / 2) * ‖ξ‖))
      (Eventually.of_forall fun v ↦
        (Real.continuous_exp.comp (continuous_neg.comp
          ((ContinuousLinearMap.apply ℝ ℝ v).continuous.comp
            (dotCLE m).continuous))).aestronglyMeasurable)
      ?_ (integrable_exp_neg_mul_norm hm (half_pos hδ_pos)).integrableOn
      (Eventually.of_forall fun ξ ↦
        (Real.continuous_exp.comp (continuous_neg.comp (dotCLE m ξ).continuous)).continuousAt)
    filter_upwards [ball_mem_nhds v₀ hr_pos] with v hv
    refine (ae_restrict_iff' hD.isOpen.measurableSet).mpr (Eventually.of_forall fun ξ hξ ↦ ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_exp.mpr (by linarith [hlower v hv ξ hξ])
  · refine continuousAt_of_dominated (bound := fun ξ : FinVec m ↦ ‖ξ‖ * Real.exp (-(δ / 2) * ‖ξ‖))
      (Eventually.of_forall fun v ↦
        ((Real.continuous_exp.comp (continuous_neg.comp
          ((ContinuousLinearMap.apply ℝ ℝ v).continuous.comp (dotCLE m).continuous))).smul
          continuous_id).aestronglyMeasurable)
      ?_ (integrable_norm_mul_exp_neg_mul_norm hm (half_pos hδ_pos)).integrableOn
      (Eventually.of_forall fun ξ ↦
        ((Real.continuous_exp.comp (continuous_neg.comp (dotCLE m ξ).continuous)).smul
          continuous_const).continuousAt)
    filter_upwards [ball_mem_nhds v₀ hr_pos] with v hv
    refine (ae_restrict_iff' hD.isOpen.measurableSet).mpr (Eventually.of_forall fun ξ hξ ↦ ?_)
    rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, mul_comm]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith [hlower v hv ξ hξ]))
      (norm_nonneg _)

private lemma continuousOn_vinbergDualMap {m : ℕ} (hm : 0 < m) {C : Set (FinVec m)}
    (hC : IsSharpConvexCone C) :
    ContinuousOn (vinbergDualMap C) C := by
  have ⟨h1, h2⟩ := continuousOn_vinbergPhi_and_grad hm hC
  exact (h1.inv₀ fun v hv ↦ (vinbergPhi_pos hm hC hv).ne').smul h2

private lemma hasDerivAt_vinbergPhi_dir {m : ℕ} (hm : 0 < m) {C : Set (FinVec m)}
    (hC : IsSharpConvexCone C) {v : FinVec m} (hv : v ∈ C) (h : FinVec m) :
    HasDerivAt (fun t : ℝ ↦ vinbergPhi C (v + t • h))
      (-vinbergPhi C v * dotCLE m (vinbergDualMap C v) h) 0 := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hD := isSharpConvexCone_dualConeFin hC
  obtain ⟨δ, hδ_pos, hδ⟩ := exists_pos_lower_bound_dualConeFin hC hv
  let ε : ℝ := δ / (2 * m * (‖h‖ + 1))
  have hε_pos : 0 < ε := div_pos hδ_pos (by positivity)
  have hbound_int : IntegrableOn (fun ξ : FinVec m ↦
      ((m : ℝ) * ‖h‖) * (‖ξ‖ * Real.exp (-(δ / 2) * ‖ξ‖))) (dualConeFin C) volume :=
    ((integrable_norm_mul_exp_neg_mul_norm hm (half_pos hδ_pos)).const_mul
      ((m : ℝ) * ‖h‖)).integrableOn
  have hF0_int : Integrable (fun ξ : FinVec m ↦ Real.exp (-dotCLE m ξ (v + (0 : ℝ) • h)))
      (volume.restrict (dualConeFin C)) := by
    have h1 : Integrable (fun ξ : FinVec m ↦ Real.exp (-dotCLE m ξ v))
        (volume.restrict (dualConeFin C)) := integrableOn_exp_dualConeFin hm hC hv
    simpa [zero_smul, add_zero] using h1
  have hres := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (dualConeFin C))
    (F := fun (t : ℝ) (ξ : FinVec m) ↦ Real.exp (-dotCLE m ξ (v + t • h)))
    (F' := fun (t : ℝ) (ξ : FinVec m) ↦ -(dotCLE m ξ h) * Real.exp (-dotCLE m ξ (v + t • h)))
    (bound := fun ξ : FinVec m ↦ ((m : ℝ) * ‖h‖) * (‖ξ‖ * Real.exp (-(δ / 2) * ‖ξ‖)))
    (s := ball (0 : ℝ) ε) (ball_mem_nhds 0 hε_pos)
    (Eventually.of_forall fun t ↦
      (Real.continuous_exp.comp (continuous_neg.comp
        ((ContinuousLinearMap.apply ℝ ℝ (v + t • h)).continuous.comp
          (dotCLE m).continuous))).aestronglyMeasurable)
    hF0_int
    (((continuous_neg.comp ((ContinuousLinearMap.apply ℝ ℝ h).continuous.comp
        (dotCLE m).continuous)).mul
      (Real.continuous_exp.comp (continuous_neg.comp
        ((ContinuousLinearMap.apply ℝ ℝ (v + (0 : ℝ) • h)).continuous.comp
          (dotCLE m).continuous)))).aestronglyMeasurable)
    ((ae_restrict_iff' hD.isOpen.measurableSet).mpr (Eventually.of_forall fun ξ hξ t ht ↦ by
      have ht_abs : |t| < ε := by simpa [mem_ball, dist_eq_norm, Real.norm_eq_abs] using ht
      have hsub : |t * dotCLE m ξ h| ≤ (δ / 2) * ‖ξ‖ := by
        rw [abs_mul]
        calc |t| * |dotCLE m ξ h|
            ≤ ε * ((m : ℝ) * ‖ξ‖ * ‖h‖) :=
              mul_le_mul ht_abs.le (abs_dotCLE_le ξ h) (abs_nonneg _) hε_pos.le
          _ ≤ ε * ((m : ℝ) * ‖ξ‖ * (‖h‖ + 1)) := by
              refine mul_le_mul_of_nonneg_left ?_ hε_pos.le
              have : 0 ≤ (m : ℝ) * ‖ξ‖ := by positivity
              nlinarith
          _ = (δ / 2) * ‖ξ‖ := by
              dsimp only [ε]
              have hne : (‖h‖ + 1 : ℝ) ≠ 0 := by positivity
              field_simp [hm_pos.ne', hne]
      have hdot : (δ / 2) * ‖ξ‖ ≤ dotCLE m ξ (v + t • h) := by
        rw [map_add, map_smul, smul_eq_mul]
        linarith [hδ ξ hξ, neg_abs_le (t * dotCLE m ξ h)]
      rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos (Real.exp_pos _)]
      calc |dotCLE m ξ h| * Real.exp (-dotCLE m ξ (v + t • h))
          ≤ ((m : ℝ) * ‖ξ‖ * ‖h‖) * Real.exp (-(δ / 2) * ‖ξ‖) :=
            mul_le_mul (abs_dotCLE_le ξ h) (Real.exp_le_exp.mpr (by linarith))
              (Real.exp_pos _).le (by positivity)
        _ = ((m : ℝ) * ‖h‖) * (‖ξ‖ * Real.exp (-(δ / 2) * ‖ξ‖)) := by ring))
    hbound_int
    (Eventually.of_forall fun ξ t _ ↦ by
      have hlin : HasDerivAt (fun s : ℝ ↦ -dotCLE m ξ (v + s • h)) (-dotCLE m ξ h) t := by
        have h1 : (fun s : ℝ ↦ -dotCLE m ξ (v + s • h)) =
            fun s ↦ -dotCLE m ξ v + (-dotCLE m ξ h) * s := by
          ext s; rw [map_add, map_smul, smul_eq_mul]; ring
        rw [h1]
        have hd : HasDerivAt (fun s : ℝ ↦ (-dotCLE m ξ h) * s) (-dotCLE m ξ h) t := by
          simpa using (hasDerivAt_id t).const_mul (-dotCLE m ξ h)
        exact hd.const_add (-dotCLE m ξ v)
      simpa [mul_comm] using hlin.exp)
  have hval : ∫ ξ in dualConeFin C, -(dotCLE m ξ h) * Real.exp (-dotCLE m ξ (v + (0 : ℝ) • h)) =
      -vinbergPhi C v * dotCLE m (vinbergDualMap C v) h := by
    have hphi_ne : vinbergPhi C v ≠ 0 := (vinbergPhi_pos hm hC hv).ne'
    let L : FinVec m →L[ℝ] ℝ :=
      (ContinuousLinearMap.apply ℝ ℝ h).comp (dotCLE m).toContinuousLinearMap
    have hcomm := L.integral_comp_comm (integrableOn_smul_exp_dualConeFin hm hC hv)
    have hsimp : ∫ ξ in dualConeFin C, L (Real.exp (-dotCLE m ξ v) • ξ) =
        ∫ ξ in dualConeFin C, Real.exp (-dotCLE m ξ v) * dotCLE m ξ h := by
      refine setIntegral_congr_fun hD.isOpen.measurableSet fun ξ _ ↦ ?_
      simp [L, map_smul, smul_eq_mul]
    rw [hsimp] at hcomm
    calc ∫ ξ in dualConeFin C, -(dotCLE m ξ h) * Real.exp (-dotCLE m ξ (v + (0 : ℝ) • h))
        = ∫ ξ in dualConeFin C, -(Real.exp (-dotCLE m ξ v) * dotCLE m ξ h) := by
          refine setIntegral_congr_fun hD.isOpen.measurableSet fun ξ _ ↦ by simp [mul_comm]
      _ = -(∫ ξ in dualConeFin C, Real.exp (-dotCLE m ξ v) * dotCLE m ξ h) := integral_neg _
      _ = -L (vinbergGradInt C v) := by rw [hcomm]; rfl
      _ = -vinbergPhi C v * dotCLE m (vinbergDualMap C v) h := by
          simp only [L, vinbergDualMap, ContinuousLinearMap.comp_apply,
            ContinuousLinearEquiv.coe_coe, ContinuousLinearMap.apply_apply, map_smul,
            smul_apply, smul_eq_mul]
          field_simp [hphi_ne]
  exact hval ▸ hres.2

private lemma vinbergPhi_smul {m : ℕ} {C : Set (FinVec m)} (hC : IsSharpConvexCone C)
    {t : ℝ} (ht : 0 < t) (v : FinVec m) :
    vinbergPhi C (t • v) = ((t ^ m)⁻¹) * vinbergPhi C v := by
  have hD := isSharpConvexCone_dualConeFin hC
  let e : FinVec m ≃L[ℝ] FinVec m := ContinuousLinearEquiv.smulLeft (Units.mk0 t ht.ne')
  have himg : (e : FinVec m →L[ℝ] FinVec m) '' dualConeFin C = dualConeFin C := by
    ext ξ
    refine ⟨fun ⟨η, hη, h⟩ ↦ h ▸ hD.smul_mem hη ht, fun hξ ↦
      ⟨t⁻¹ • ξ, hD.smul_mem hξ (inv_pos.mpr ht), ?_⟩⟩
    change t • (t⁻¹ • ξ) = ξ
    rw [smul_smul, mul_inv_cancel₀ ht.ne', one_smul]
  have hdet : |(e : FinVec m →L[ℝ] FinVec m).det| = t ^ m := by
    change |LinearMap.det (t • LinearMap.id : FinVec m →ₗ[ℝ] FinVec m)| = t ^ m
    rw [LinearMap.det_smul, LinearMap.det_id, Module.finrank_fin_fun, mul_one,
      abs_of_pos (pow_pos ht m)]
  have hchg := integral_image_eq_integral_abs_det_fderiv_smul volume hD.isOpen.measurableSet
    (fun ξ _ ↦ (e : FinVec m →L[ℝ] FinVec m).hasFDerivAt.hasFDerivWithinAt) e.injective.injOn
    (fun ξ : FinVec m ↦ Real.exp (-dotCLE m ξ v))
  rw [himg] at hchg
  have heq : vinbergPhi C v = t ^ m * vinbergPhi C (t • v) := by
    calc vinbergPhi C v
        = ∫ ξ in dualConeFin C, |(e : FinVec m →L[ℝ] FinVec m).det| •
            Real.exp (-dotCLE m (e ξ) v) := hchg
      _ = ∫ ξ in dualConeFin C, t ^ m * Real.exp (-dotCLE m ξ (t • v)) := by
          refine setIntegral_congr_fun hD.isOpen.measurableSet fun ξ _ ↦ ?_
          rw [hdet, smul_eq_mul]
          congr 2
          change -dotCLE m (t • ξ) v = -dotCLE m ξ (t • v)
          simp [map_smul, smul_eq_mul]
      _ = t ^ m * vinbergPhi C (t • v) := integral_const_mul _ _
  have hpow : t ^ m ≠ 0 := (pow_pos ht m).ne'
  field_simp [hpow] at heq ⊢
  linarith

private lemma vinbergDualMap_equivariant {m : ℕ} {C : Set (FinVec m)} (hC : IsSharpConvexCone C)
    (g : LinearMap.GeneralLinearGroup ℝ (FinVec m))
    (hg : ∀ v ∈ C, g • v ∈ C) (hg_inv : ∀ v ∈ C, g⁻¹ • v ∈ C) (v : FinVec m) :
    dotCLE m (vinbergDualMap C (g • v)) =
      contragredientGLHom (FinVec m) g • dotCLE m (vinbergDualMap C v) := by
  have hD := isSharpConvexCone_dualConeFin hC
  let gd : FinVec m ≃L[ℝ] FinVec m :=
    (dotCLE m).trans
      ((contragredientLinearEquiv (FinVec m) g).toContinuousLinearEquiv.trans (dotCLE m).symm)
  have hgd_symm_dot : ∀ ξ w : FinVec m, dotCLE m (gd.symm ξ) w = dotCLE m ξ (g • w) := by
    intro ξ w
    change (dotCLE m ((dotCLE m).symm
      ((contragredientLinearEquiv (FinVec m) g).symm (dotCLE m ξ)))) w = _
    rw [(dotCLE m).apply_symm_apply]
    rfl
  have hgd_dot : ∀ ξ w : FinVec m,
      dotCLE m (gd ξ) w = (contragredientGLHom (FinVec m) g • dotCLE m ξ) w := by
    intro ξ w
    change (dotCLE m ((dotCLE m).symm
      (contragredientLinearEquiv (FinVec m) g (dotCLE m ξ)))) w = _
    rw [(dotCLE m).apply_symm_apply]
    rfl
  have himg : (gd.symm : FinVec m →L[ℝ] FinVec m) '' dualConeFin C = dualConeFin C := by
    ext ξ
    simp only [mem_image, dualConeFin, mem_preimage]
    constructor
    · rintro ⟨η, hη, rfl⟩
      have hmem : contragredientGLHom (FinVec m) g⁻¹ • dotCLE m η ∈ openDualCone C :=
        contragredientGLHom_mem_openDualCone (by simpa using hg) hη
      convert hmem using 1
      ext w; exact hgd_symm_dot η w
    · intro hξ
      refine ⟨gd ξ, ?_, gd.symm_apply_apply ξ⟩
      have hmem : contragredientGLHom (FinVec m) g • dotCLE m ξ ∈ openDualCone C :=
        contragredientGLHom_mem_openDualCone hg_inv hξ
      convert hmem using 1
      ext w; exact hgd_dot ξ w
  set c : ℝ := |(gd.symm : FinVec m →L[ℝ] FinVec m).det|
  have hc_pos : 0 < c := abs_pos.mpr gd.symm.toLinearEquiv.isUnit_det'.ne_zero
  have hphi_eq : vinbergPhi C v = c * vinbergPhi C (g • v) := by
    have hchg := integral_image_eq_integral_abs_det_fderiv_smul volume hD.isOpen.measurableSet
      (fun ξ _ ↦ (gd.symm : FinVec m →L[ℝ] FinVec m).hasFDerivAt.hasFDerivWithinAt)
      gd.symm.injective.injOn (fun ξ : FinVec m ↦ Real.exp (-dotCLE m ξ v))
    rw [himg] at hchg
    calc vinbergPhi C v
        = ∫ ξ in dualConeFin C, c • Real.exp (-dotCLE m (gd.symm ξ) v) := hchg
      _ = ∫ ξ in dualConeFin C, c * Real.exp (-dotCLE m ξ (g • v)) := by
          refine setIntegral_congr_fun hD.isOpen.measurableSet fun ξ _ ↦ by
            rw [smul_eq_mul, hgd_symm_dot]
      _ = c * vinbergPhi C (g • v) := integral_const_mul _ _
  have hgrad_eq : vinbergGradInt C v = c • gd.symm (vinbergGradInt C (g • v)) := by
    have hchg := integral_image_eq_integral_abs_det_fderiv_smul volume hD.isOpen.measurableSet
      (fun ξ _ ↦ (gd.symm : FinVec m →L[ℝ] FinVec m).hasFDerivAt.hasFDerivWithinAt)
      gd.symm.injective.injOn (fun ξ : FinVec m ↦ Real.exp (-dotCLE m ξ v) • ξ)
    rw [himg] at hchg
    by_cases hv_int : IntegrableOn (fun ξ : FinVec m ↦ Real.exp (-dotCLE m ξ (g • v)) • ξ)
        (dualConeFin C) volume
    · calc vinbergGradInt C v
          = ∫ ξ in dualConeFin C, c • (Real.exp (-dotCLE m (gd.symm ξ) v) • gd.symm ξ) := hchg
        _ = ∫ ξ in dualConeFin C, c • (gd.symm (Real.exp (-dotCLE m ξ (g • v)) • ξ)) := by
            refine setIntegral_congr_fun hD.isOpen.measurableSet fun ξ _ ↦ by
              rw [hgd_symm_dot, ← gd.symm.map_smul]
        _ = c • ∫ ξ in dualConeFin C, gd.symm (Real.exp (-dotCLE m ξ (g • v)) • ξ) :=
            integral_smul _ _
        _ = c • gd.symm (vinbergGradInt C (g • v)) := by
            change c • ∫ ξ in dualConeFin C,
              (gd.symm : FinVec m →L[ℝ] FinVec m) (Real.exp (-dotCLE m ξ (g • v)) • ξ) = _
            rw [(gd.symm : FinVec m →L[ℝ] FinVec m).integral_comp_comm hv_int]; rfl
    · have hv_int' : ¬ IntegrableOn (fun ξ : FinVec m ↦ Real.exp (-dotCLE m ξ v) • ξ)
          (dualConeFin C) volume := by
        intro hint
        have hcomp : IntegrableOn (fun ξ : FinVec m ↦
            c • (Real.exp (-dotCLE m (gd.symm ξ) v) • gd.symm ξ)) (dualConeFin C) volume := by
          exact (integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume
            hD.isOpen.measurableSet
            (fun ξ _ ↦ (gd.symm : FinVec m →L[ℝ] FinVec m).hasFDerivAt.hasFDerivWithinAt)
            gd.symm.injective.injOn
            (g := fun ξ : FinVec m ↦ Real.exp (-dotCLE m ξ v) • ξ)).mp (by rwa [himg])
        have h1 : IntegrableOn (fun ξ : FinVec m ↦
            gd.symm (Real.exp (-dotCLE m ξ (g • v)) • ξ)) (dualConeFin C) volume :=
          IntegrableOn.congr_fun (hcomp.smul c⁻¹) (fun ξ _ ↦ by
            simp only [Pi.smul_apply, hgd_symm_dot, smul_smul, inv_mul_cancel_left₀ hc_pos.ne',
              gd.symm.map_smul])
            hD.isOpen.measurableSet
        have h2 : IntegrableOn (fun ξ : FinVec m ↦
            (gd : FinVec m →L[ℝ] FinVec m) (gd.symm (Real.exp (-dotCLE m ξ (g • v)) • ξ)))
            (dualConeFin C) volume :=
          (gd : FinVec m →L[ℝ] FinVec m).integrable_comp h1
        exact hv_int (IntegrableOn.congr_fun h2 (fun ξ _ ↦ by simp) hD.isOpen.measurableSet)
      rw [vinbergGradInt, integral_undef hv_int', vinbergGradInt, integral_undef hv_int,
        map_zero, smul_zero]
  have hvec : vinbergDualMap C (g • v) = gd (vinbergDualMap C v) := by
    rw [vinbergDualMap, vinbergDualMap, hphi_eq, hgrad_eq, map_smul, map_smul,
      gd.apply_symm_apply, smul_smul, mul_inv]
    congr 1
    field_simp [hc_pos.ne']
  ext w
  rw [hvec, hgd_dot]

private lemma tendsto_vinbergPhi_frontier {m : ℕ} (hm : 0 < m) {C : Set (FinVec m)}
    (hC : IsSharpConvexCone C) {v₀ : FinVec m} (hv₀_ne : v₀ ≠ 0) (hv₀_fr : v₀ ∈ frontier C) :
    Tendsto (vinbergPhi C) (𝓝[C] v₀) atTop := by
  have hD := isSharpConvexCone_dualConeFin hC
  obtain ⟨φ, hφ_supp⟩ := exists_posSupportingFunctionalAt hC hv₀_ne hv₀_fr
  let ξ₀ : FinVec m := (dotCLE m).symm φ
  have hξ₀_ne : ξ₀ ≠ 0 := by
    intro h0; apply hφ_supp.2.1
    simpa [ξ₀, h0] using ((dotCLE m).apply_symm_apply φ).symm
  have hξ₀_cl : ξ₀ ∈ closure (dualConeFin C) := by
    have himg : (dotCLE m).symm.toHomeomorph '' closure (openDualCone C) =
        closure (dualConeFin C) := by
      rw [(dotCLE m).symm.toHomeomorph.image_closure, dualConeFin_eq_image]
      rfl
    exact himg ▸ ⟨φ, hφ_supp.mem_closure_openDualCone hC, rfl⟩
  have hξ₀_zero : dotCLE m ξ₀ v₀ = 0 := by
    simpa [ξ₀] using hφ_supp.2.2.2.1
  obtain ⟨u, hu⟩ := hD.nonempty
  obtain ⟨r₀, hr₀_pos, hr₀_ball⟩ := Metric.isOpen_iff.mp hD.isOpen u hu
  let r : ℝ := min r₀ (‖ξ₀‖ / 3)
  have hr_pos : 0 < r := lt_min hr₀_pos (div_pos (norm_pos_iff.mpr hξ₀_ne) (by norm_num))
  have hr_ball : ball u r ⊆ dualConeFin C := (ball_subset_ball (min_le_left _ _)).trans hr₀_ball
  have hvol_lt_top : volume (ball (0 : FinVec m) r) < ⊤ :=
    (measure_mono ball_subset_closedBall).trans_lt
      (isCompact_closedBall (0 : FinVec m) r).measure_lt_top
  have hvol_pos : 0 < (volume (ball (0 : FinVec m) r)).toReal :=
    ENNReal.toReal_pos (measure_ball_pos volume 0 hr_pos).ne' hvol_lt_top.ne
  let M : ℝ := ‖v₀‖ + 1
  let c₀ : ℝ := Real.exp (-1 - (m : ℝ) * (‖u‖ + r) * M)
  have hc₀_pos : 0 < c₀ := Real.exp_pos _
  rw [Filter.tendsto_atTop]
  intro B
  obtain ⟨N, hN⟩ := exists_nat_gt (max B 0 / ((volume (ball (0 : FinVec m) r)).toReal * c₀))
  have hN_pos : 0 < N := by
    by_contra h0
    have hN0 : N = 0 := Nat.eq_zero_of_not_pos h0
    rw [hN0, Nat.cast_zero] at hN
    have hnn : 0 ≤ max B 0 / ((volume (ball (0 : FinVec m) r)).toReal * c₀) := by positivity
    linarith
  have hN_real_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN_pos
  refine mem_nhdsWithin.mpr ⟨{v : FinVec m | dotCLE m ξ₀ v < (N : ℝ)⁻¹} ∩ ball v₀ 1,
    (isOpen_lt (dotCLE m ξ₀).continuous continuous_const).inter isOpen_ball,
    ⟨by simpa [hξ₀_zero] using inv_pos.mpr hN_real_pos, mem_ball_self zero_lt_one⟩, ?_⟩
  rintro v ⟨⟨hv_dot, hv_ball⟩, hvC⟩
  change B ≤ vinbergPhi C v
  have hv_dot' : dotCLE m ξ₀ v < (N : ℝ)⁻¹ := hv_dot
  have hv_norm : ‖v‖ ≤ M := by
    have h1 := norm_le_insert' v v₀
    have h2 : dist v v₀ < 1 := mem_ball.mp hv_ball
    rw [dist_eq_norm] at h2
    linarith
  let balls : ℕ → Set (FinVec m) := fun k ↦ ball (u + (k : ℝ) • ξ₀) r
  have hballs_sub : ∀ k ∈ Finset.range N, balls k ⊆ dualConeFin C := by
    intro k _ ξ hξ
    have hshift : ξ - (k : ℝ) • ξ₀ ∈ ball u r := by
      rw [mem_ball, dist_eq_norm] at hξ ⊢
      simpa [sub_sub, add_comm, add_left_comm, sub_eq_add_neg] using hξ
    have hEq : ξ = (ξ - (k : ℝ) • ξ₀) + (k : ℝ) • ξ₀ := by abel
    rw [hEq]
    exact hD.add_closure_mem (hr_ball hshift) (hD.closure_smul_mem hξ₀_cl (Nat.cast_nonneg k))
  have hballs_disj : Set.PairwiseDisjoint (↑(Finset.range N) : Set ℕ) balls := by
    intro k _ l _ hkl
    rw [Function.onFun, Set.disjoint_left]
    intro ξ hξk hξl
    have hd : dist (u + (k : ℝ) • ξ₀) (u + (l : ℝ) • ξ₀) < r + r :=
      (dist_triangle_left _ _ ξ).trans_lt (add_lt_add (mem_ball.mp hξk) (mem_ball.mp hξl))
    have hdist_eq : dist (u + (k : ℝ) • ξ₀) (u + (l : ℝ) • ξ₀) = |(k : ℝ) - l| * ‖ξ₀‖ := by
      rw [dist_eq_norm, add_sub_add_left_eq_sub, ← sub_smul, norm_smul, Real.norm_eq_abs]
    have hkl_ge : (1 : ℝ) ≤ |(k : ℝ) - l| := by
      have hne : (k : ℤ) - (l : ℤ) ≠ 0 := by omega
      have : (1 : ℤ) ≤ |(k : ℤ) - (l : ℤ)| := Int.one_le_abs hne
      exact_mod_cast this
    have hr_le : r ≤ ‖ξ₀‖ / 3 := min_le_right _ _
    have h1 : ‖ξ₀‖ ≤ |(k : ℝ) - l| * ‖ξ₀‖ := by nlinarith [norm_nonneg ξ₀]
    linarith [norm_pos_iff.mpr hξ₀_ne]
  have hint_v := integrableOn_exp_dualConeFin hm hC hvC
  have hU_sub : (⋃ k ∈ Finset.range N, balls k) ⊆ dualConeFin C := iUnion₂_subset hballs_sub
  have hle₁ : ∫ ξ in ⋃ k ∈ Finset.range N, balls k, Real.exp (-dotCLE m ξ v) ≤ vinbergPhi C v :=
    setIntegral_mono_set hint_v (Eventually.of_forall fun ξ ↦ (Real.exp_pos _).le)
      (Eventually.of_forall fun ξ hξ ↦ hU_sub hξ)
  have hsum_eq : ∫ ξ in ⋃ k ∈ Finset.range N, balls k, Real.exp (-dotCLE m ξ v) =
      ∑ k ∈ Finset.range N, ∫ ξ in balls k, Real.exp (-dotCLE m ξ v) :=
    integral_biUnion_finset (Finset.range N) (fun _ _ ↦ isOpen_ball.measurableSet) hballs_disj
      (fun k hk ↦ hint_v.mono_set (hballs_sub k hk))
  have hball_ge : ∀ k ∈ Finset.range N,
      (volume (ball (0 : FinVec m) r)).toReal * c₀ ≤ ∫ ξ in balls k, Real.exp (-dotCLE m ξ v) := by
    intro k hk
    have hk_lt : (k : ℝ) < N := Nat.cast_lt.mpr (Finset.mem_range.mp hk)
    have hvol_eq : volume (balls k) = volume (ball (0 : FinVec m) r) := by
      have _ : Nontrivial (FinVec m) := hC.nontrivial
      rw [Measure.addHaar_ball volume (u + (k : ℝ) • ξ₀) hr_pos.le,
        Measure.addHaar_ball volume (0 : FinVec m) hr_pos.le]
    have hconst : (volume (ball (0 : FinVec m) r)).toReal * c₀ = ∫ _ξ in balls k, c₀ := by
      rw [setIntegral_const, smul_eq_mul, Measure.real, hvol_eq]
    rw [hconst]
    refine setIntegral_mono_on
      (integrableOn_const (hs := by rw [hvol_eq]; exact hvol_lt_top.ne))
      (hint_v.mono_set (hballs_sub k hk)) isOpen_ball.measurableSet fun ξ hξ ↦ ?_
    refine Real.exp_le_exp.mpr ?_
    have hw_ball : ξ - (k : ℝ) • ξ₀ ∈ ball u r := by
      rw [mem_ball, dist_eq_norm] at hξ ⊢
      simpa [sub_sub, add_comm, add_left_comm, sub_eq_add_neg] using hξ
    have hw_norm : ‖ξ - (k : ℝ) • ξ₀‖ ≤ ‖u‖ + r := by
      have h1 := norm_le_insert' (ξ - (k : ℝ) • ξ₀) u
      have h2 : dist (ξ - (k : ℝ) • ξ₀) u < r := mem_ball.mp hw_ball
      rw [dist_eq_norm] at h2; linarith
    have hξ_eq : ξ = (ξ - (k : ℝ) • ξ₀) + (k : ℝ) • ξ₀ := by abel
    have hdot_split : dotCLE m ξ v =
        dotCLE m (ξ - (k : ℝ) • ξ₀) v + (k : ℝ) * dotCLE m ξ₀ v := by
      conv_lhs => rw [hξ_eq]
      simp [map_smul, smul_eq_mul]
    have h1 : dotCLE m (ξ - (k : ℝ) • ξ₀) v ≤ (m : ℝ) * (‖u‖ + r) * M := by
      calc dotCLE m (ξ - (k : ℝ) • ξ₀) v
          ≤ |dotCLE m (ξ - (k : ℝ) • ξ₀) v| := le_abs_self _
        _ ≤ (m : ℝ) * ‖ξ - (k : ℝ) • ξ₀‖ * ‖v‖ := abs_dotCLE_le _ _
        _ ≤ (m : ℝ) * (‖u‖ + r) * M := by
            have : (m : ℝ) * ‖ξ - (k : ℝ) • ξ₀‖ ≤ (m : ℝ) * (‖u‖ + r) :=
              mul_le_mul_of_nonneg_left hw_norm (Nat.cast_nonneg m)
            exact mul_le_mul this hv_norm (norm_nonneg _) (by positivity)
    have hξ₀_v_nn : 0 ≤ dotCLE m ξ₀ v := by
      simpa [ξ₀] using hφ_supp.2.2.2.2 (subset_closure hvC)
    have h2 : (k : ℝ) * dotCLE m ξ₀ v ≤ 1 := by
      calc (k : ℝ) * dotCLE m ξ₀ v
          ≤ (N : ℝ) * (N : ℝ)⁻¹ := mul_le_mul hk_lt.le hv_dot'.le hξ₀_v_nn (Nat.cast_nonneg N)
        _ = 1 := mul_inv_cancel₀ hN_real_pos.ne'
    linarith
  have hsum_ge : (N : ℝ) * ((volume (ball (0 : FinVec m) r)).toReal * c₀) ≤
      ∑ k ∈ Finset.range N, ∫ ξ in balls k, Real.exp (-dotCLE m ξ v) := by
    calc (N : ℝ) * ((volume (ball (0 : FinVec m) r)).toReal * c₀)
        = ∑ _k ∈ Finset.range N, (volume (ball (0 : FinVec m) r)).toReal * c₀ := by simp
      _ ≤ ∑ k ∈ Finset.range N, ∫ ξ in balls k, Real.exp (-dotCLE m ξ v) :=
          Finset.sum_le_sum hball_ge
  have hBN : B ≤ (N : ℝ) * ((volume (ball (0 : FinVec m) r)).toReal * c₀) := by
    have hdenom : 0 < (volume (ball (0 : FinVec m) r)).toReal * c₀ := mul_pos hvol_pos hc₀_pos
    have hgt := (div_lt_iff₀ hdenom).mp hN
    linarith [le_max_left B 0]
  linarith

private lemma vinbergDualMap_surjective {m : ℕ} (hm : 0 < m) {C : Set (FinVec m)}
    (hC : IsSharpConvexCone C) {η : FinVec m} (hη : η ∈ dualConeFin C) :
    ∃ v ∈ C, vinbergDualMap C v = η := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  let Sη : Set (FinVec m) := {v : FinVec m | v ∈ C ∧ dotCLE m η v = (m : ℝ)}
  obtain ⟨v', hv'C, hv'1⟩ := hC.nonempty_coneCrossSection hη
  have hv'1' : dotCLE m η v' = 1 := hv'1
  have hv₁_mem : (m : ℝ) • v' ∈ Sη :=
    ⟨hC.smul_mem hv'C hm_pos, by simp [map_smul, smul_eq_mul, hv'1']⟩
  let L : ℝ := vinbergPhi C ((m : ℝ) • v')
  let KL : Set (FinVec m) := {v : FinVec m | v ∈ Sη ∧ vinbergPhi C v ≤ L}
  have hKL_closed : IsClosed KL := by
    refine IsSeqClosed.isClosed fun u v₀ hu_mem hu_tend ↦ ?_
    have hv₀_cl : v₀ ∈ closure C :=
      mem_closure_of_tendsto hu_tend (Eventually.of_forall fun k ↦ (hu_mem k).1.1)
    have hv₀_dot : dotCLE m η v₀ = (m : ℝ) :=
      tendsto_nhds_unique ((dotCLE m η).continuous.continuousAt.tendsto.comp hu_tend)
        (tendsto_const_nhds.congr fun k ↦ ((hu_mem k).1.2).symm)
    have hv₀_ne : v₀ ≠ 0 := fun h0 ↦ by simp [h0] at hv₀_dot; linarith
    have hv₀_C : v₀ ∈ C := by
      by_contra hv₀_notC
      have hv₀_fr : v₀ ∈ frontier C := hC.frontier_eq.symm ▸ ⟨hv₀_cl, hv₀_notC⟩
      have htend_top : Tendsto (fun k ↦ vinbergPhi C (u k)) atTop atTop :=
        (tendsto_vinbergPhi_frontier hm hC hv₀_ne hv₀_fr).comp
          (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hu_tend
            (Eventually.of_forall fun k ↦ (hu_mem k).1.1))
      obtain ⟨k, hk⟩ := (htend_top.eventually (eventually_gt_atTop L)).exists
      linarith [(hu_mem k).2]
    have hcont : ContinuousAt (vinbergPhi C) v₀ :=
      (continuousOn_vinbergPhi_and_grad hm hC).1.continuousAt (hC.isOpen.mem_nhds hv₀_C)
    exact ⟨⟨hv₀_C, hv₀_dot⟩,
      le_of_tendsto (hcont.tendsto.comp hu_tend) (Eventually.of_forall fun k ↦ (hu_mem k).2)⟩
  have hKL_bdd : IsBounded KL := by
    obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp (hC.isBounded_coneCrossSection hη)
    refine isBounded_iff_forall_norm_le.mpr ⟨(m : ℝ) * R, fun v hv ↦ ?_⟩
    have hv_sec : (m : ℝ)⁻¹ • v ∈ coneCrossSection C (dotCLE m η) :=
      ⟨hC.smul_mem hv.1.1 (inv_pos.mpr hm_pos),
        by simp [map_smul, smul_eq_mul, hv.1.2, inv_mul_cancel₀ hm_pos.ne']⟩
    have hle := hR _ hv_sec
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hm_pos.le)] at hle
    calc ‖v‖ = (m : ℝ) * ((m : ℝ)⁻¹ * ‖v‖) := by field_simp [hm_pos.ne']
      _ ≤ (m : ℝ) * R := mul_le_mul_of_nonneg_left hle hm_pos.le
  have hKL_comp : IsCompact KL := Metric.isCompact_of_isClosed_isBounded hKL_closed hKL_bdd
  obtain ⟨v_star, hv_star_KL, hv_star_min⟩ :=
    hKL_comp.exists_isMinOn ⟨(m : ℝ) • v', hv₁_mem, le_rfl⟩
      ((continuousOn_vinbergPhi_and_grad hm hC).1.mono fun v hv ↦ hv.1.1)
  have hv_star_global : ∀ v ∈ Sη, vinbergPhi C v_star ≤ vinbergPhi C v := fun v hv ↦ by
    by_cases hle : vinbergPhi C v ≤ L
    · exact hv_star_min ⟨hv, hle⟩
    · linarith [hv_star_KL.2]
  have hphi_pos : 0 < vinbergPhi C v_star := vinbergPhi_pos hm hC hv_star_KL.1.1
  have hker : ∀ h : FinVec m, dotCLE m η h = 0 → dotCLE m (vinbergDualMap C v_star) h = 0 := by
    intro h hh
    have hloc : IsLocalMin (fun t : ℝ ↦ vinbergPhi C (v_star + t • h)) 0 := by
      have hopen : IsOpen {t : ℝ | v_star + t • h ∈ C} :=
        hC.isOpen.preimage (continuous_const.add (continuous_id.smul continuous_const))
      filter_upwards [hopen.mem_nhds (by simpa using hv_star_KL.1.1)] with t ht
      simpa using hv_star_global (v_star + t • h)
        ⟨ht, by simp [map_add, map_smul, smul_eq_mul, hv_star_KL.1.2, hh]⟩
    have hderiv0 := hloc.hasDerivAt_eq_zero (hasDerivAt_vinbergPhi_dir hm hC hv_star_KL.1.1 h)
    have hneg_ne : -vinbergPhi C v_star ≠ 0 := neg_ne_zero.mpr hphi_pos.ne'
    exact (mul_eq_zero.mp hderiv0).resolve_left hneg_ne
  have hradial : dotCLE m (vinbergDualMap C v_star) v_star = (m : ℝ) := by
    have hd1 := hasDerivAt_vinbergPhi_dir hm hC hv_star_KL.1.1 v_star
    have hev : (fun t : ℝ ↦ vinbergPhi C (v_star + t • v_star)) =ᶠ[𝓝 0]
        fun t : ℝ ↦ (((1 + t) ^ m)⁻¹) * vinbergPhi C v_star := by
      filter_upwards [Ioi_mem_nhds (by norm_num : (-1 : ℝ) < 0)] with t ht
      rw [show v_star + t • v_star = (1 + t) • v_star by rw [add_smul, one_smul]]
      exact vinbergPhi_smul hC (by rw [mem_Ioi] at ht; linarith) v_star
    have hd_pow : HasDerivAt (fun t : ℝ ↦ (1 + t) ^ m) (m : ℝ) 0 := by
      have h1 : HasDerivAt (fun t : ℝ ↦ 1 + t) 1 0 := (hasDerivAt_id (0 : ℝ)).const_add 1
      have h2 := (hasDerivAt_pow m (1 + 0 : ℝ)).comp (0 : ℝ) h1
      simpa [Function.comp_def] using h2
    have hd_inv : HasDerivAt (fun t : ℝ ↦ ((1 + t) ^ m)⁻¹ * vinbergPhi C v_star)
        (-(m : ℝ) * vinbergPhi C v_star) 0 := by
      have h2 := (hd_pow.inv (by norm_num)).mul_const (vinbergPhi C v_star)
      simpa [neg_mul] using h2
    have heq := hd1.unique (hd_inv.congr_of_eventuallyEq hev)
    nlinarith
  refine ⟨v_star, hv_star_KL.1.1, (dotCLE m).injective ?_⟩
  ext w
  let a : ℝ := dotCLE m η w / m
  let h : FinVec m := w - a • v_star
  have hh : dotCLE m η h = 0 := by
    simp only [h, a, map_sub, map_smul, smul_eq_mul, hv_star_KL.1.2]
    field_simp [hm_pos.ne']
    ring
  have hw_eq : w = a • v_star + h := by simp [h]
  conv_lhs => rw [hw_eq]
  rw [map_add, map_smul, smul_eq_mul, hradial, hker h hh, add_zero]
  dsimp only [a]
  field_simp [hm_pos.ne']

private theorem exists_compact_fundamentalSet_openDualCone_fin {m : ℕ} (hm : 0 < m)
    {C : Set (FinVec m)} (hC : IsSharpConvexCone C)
    {Γ : Subgroup (LinearMap.GeneralLinearGroup ℝ (FinVec m))}
    (hΓ_pres : ∀ γ ∈ Γ, ∀ v ∈ C, γ • v ∈ C)
    (hΓ_coc : ∃ K : Set (ℙ ℝ (FinVec m)), K ⊆ projectivizeCone C ∧ IsCompact K ∧
      ∀ p ∈ projectivizeCone C, ∃ γ : Γ, p ∈ γ.1 • K) :
    ∃ K' : Set (ℙ ℝ (StrongDual ℝ (FinVec m))), K' ⊆ projectivizeCone (openDualCone C) ∧
      IsCompact K' ∧ ∀ p ∈ projectivizeCone (openDualCone C),
        ∃ γ : Γ.map (contragredientGLHom (FinVec m)), p ∈ γ.1 • K' := by
  obtain ⟨K, hK_sub, hK_comp, hK_cov⟩ := hΓ_coc
  obtain ⟨φ₀, hφ₀⟩ := nonempty_openDualCone hC
  let Ksec : Set (FinVec m) :=
    {v : FinVec m | v ∈ closure (coneCrossSection C φ₀) ∧
      ∃ hv : v ≠ 0, Projectivization.mk ℝ v hv ∈ K}
  have hKsec_sub : Ksec ⊆ C := by
    rintro v ⟨hv_cl, hv0, hvK⟩
    rw [hC.closure_coneCrossSection hφ₀] at hv_cl
    have hv_full : v ∈ fullCone C := hC.fullRadialLift_projectivizeCone ▸ ⟨hv0, hK_sub hvK⟩
    exact hv_full.elim id fun hnv ↦
      False.elim (hC.closure_lineFree hv0 hv_cl.1 (subset_closure hnv))
  have hKsec_comp : IsCompact Ksec := by
    refine (hC.isCompact_closure_coneCrossSection hφ₀).of_isClosed_subset ?_ (fun _ h ↦ h.1)
    refine IsSeqClosed.isClosed fun u v₀ hu_mem hu_tend ↦ ?_
    have hv₀_cl : v₀ ∈ closure (coneCrossSection C φ₀) :=
      isClosed_closure.mem_of_tendsto hu_tend (Eventually.of_forall fun k ↦ (hu_mem k).1)
    have hv₀_1 : φ₀ v₀ = 1 := (hC.closure_coneCrossSection hφ₀ ▸ hv₀_cl).2
    have hv₀_ne : v₀ ≠ 0 := fun h0 ↦ by simp [h0] at hv₀_1
    refine ⟨hv₀_cl, hv₀_ne, ?_⟩
    have htendP : Tendsto (fun k ↦ Projectivization.mk ℝ (u k) (hu_mem k).2.1) atTop
        (𝓝 (Projectivization.mk ℝ v₀ hv₀_ne)) := by
      have := (Projectivization.continuous_mk' (K := ℝ)).continuousAt.tendsto.comp
        (tendsto_subtype_rng.mpr hu_tend :
          Tendsto (fun k ↦ (⟨u k, (hu_mem k).2.1⟩ : {w : FinVec m // w ≠ 0}))
            atTop (𝓝 ⟨v₀, hv₀_ne⟩))
      simpa [Function.comp_def, Projectivization.mk'_eq_mk] using this
    exact hK_comp.isClosed.mem_of_tendsto htendP (Eventually.of_forall fun k ↦ (hu_mem k).2.2)
  let G : FinVec m → StrongDual ℝ (FinVec m) := fun v ↦ dotCLE m (vinbergDualMap C v)
  have hG_mem : ∀ v ∈ C, G v ∈ openDualCone C := fun v hv ↦ vinbergDualMap_mem_dualConeFin hm hC hv
  have hG_ne : ∀ v ∈ C, G v ≠ 0 := fun v hv ↦
    hC.isSharpConvexCone_openDualCone.ne_zero (hG_mem v hv)
  have hG_cont : ContinuousOn G C :=
    (dotCLE m).continuous.comp_continuousOn (continuousOn_vinbergDualMap hm hC)
  let K' : Set (ℙ ℝ (StrongDual ℝ (FinVec m))) := projectivizeCone (G '' Ksec)
  have hK'_sub : K' ⊆ projectivizeCone (openDualCone C) :=
    projectivizeCone_mono fun _ ⟨v, hv, h⟩ ↦ h ▸ hG_mem v (hKsec_sub hv)
  have hK'_comp : IsCompact K' := by
    have hGK_comp : IsCompact (G '' Ksec) :=
      hKsec_comp.image_of_continuousOn (hG_cont.mono hKsec_sub)
    let S : Set {φ : StrongDual ℝ (FinVec m) // φ ≠ 0} := Subtype.val ⁻¹' (G '' Ksec)
    have hS_img : Subtype.val '' S = G '' Ksec :=
      Set.image_preimage_eq_of_subset fun _ ⟨v, hv, h⟩ ↦
        ⟨⟨G v, hG_ne v (hKsec_sub hv)⟩, h⟩
    have hS_comp : IsCompact S :=
      Topology.IsEmbedding.subtypeVal.isCompact_iff.mpr (hS_img.symm ▸ hGK_comp)
    have himg : Projectivization.mk' ℝ '' S = K' := by
      ext p
      refine ⟨fun ⟨⟨φ, hφ0⟩, hφS, hp⟩ ↦
          ⟨φ, hφ0, hφS, (Projectivization.mk'_eq_mk ℝ _).symm.trans hp⟩,
        fun ⟨φ, hφ0, hφS, hp⟩ ↦ ⟨⟨φ, hφ0⟩, hφS, (Projectivization.mk'_eq_mk ℝ _).trans hp⟩⟩
    exact himg ▸ hS_comp.image (Projectivization.continuous_mk' (K := ℝ))
  refine ⟨K', hK'_sub, hK'_comp, fun p hp ↦ ?_⟩
  obtain ⟨φ, hφ0, hφ_open, rfl⟩ := mem_projectivizeCone_iff.mp hp
  have hη_mem : (dotCLE m).symm φ ∈ dualConeFin C := by
    rw [dualConeFin, mem_preimage, (dotCLE m).apply_symm_apply]
    exact hφ_open
  obtain ⟨v, hvC, hv_eq⟩ := vinbergDualMap_surjective hm hC hη_mem
  have hGv : G v = φ := by
    simp only [G, hv_eq, (dotCLE m).apply_symm_apply]
  obtain ⟨γ, z, hzK, hcov⟩ := hK_cov (Projectivization.mk ℝ v (hC.ne_zero hvC))
    (mk_mem_projectivizeCone_of_mem (hC.ne_zero hvC) hvC)
  obtain ⟨w, hw0, hwC, rfl⟩ := mem_projectivizeCone_iff.mp (hK_sub hzK)
  have hw_pos : 0 < φ₀ w := pos_of_mem_openDualCone hC hφ₀ hwC
  let w₁ : FinVec m := (φ₀ w)⁻¹ • w
  have hw₁_C : w₁ ∈ C := hC.smul_mem hwC (inv_pos.mpr hw_pos)
  have hw₁_1 : φ₀ w₁ = 1 := by simp [w₁, map_smul, smul_eq_mul, inv_mul_cancel₀ hw_pos.ne']
  have hw₁_mk : Projectivization.mk ℝ w₁ (hC.ne_zero hw₁_C) = Projectivization.mk ℝ w hw0 :=
    (Projectivization.mk_eq_mk_iff' ℝ w₁ w (hC.ne_zero hw₁_C) hw0).mpr ⟨(φ₀ w)⁻¹, rfl⟩
  have hw₁_Ksec : w₁ ∈ Ksec :=
    ⟨subset_closure ⟨hw₁_C, hw₁_1⟩, hC.ne_zero hw₁_C, hw₁_mk.symm ▸ hzK⟩
  have hmk_eq : Projectivization.mk ℝ v (hC.ne_zero hvC) =
      Projectivization.mk ℝ (γ.1 • w₁) (hC.ne_zero (hΓ_pres γ.1 γ.2 w₁ hw₁_C)) := by
    change Projectivization.mk ℝ v (hC.ne_zero hvC) =
      γ.1 • Projectivization.mk ℝ w₁ (hC.ne_zero hw₁_C)
    rw [hw₁_mk]
    exact hcov.symm
  obtain ⟨t, ht_pos, hvt⟩ := exists_pos_smul_of_mk_eq_mk hC hvC
    (subset_closure (hΓ_pres γ.1 γ.2 w₁ hw₁_C)) hmk_eq
  have hG_smul : ∀ (a : ℝ) (ha : 0 < a) (u : FinVec m), u ∈ C → G (a • u) = a⁻¹ • G u := by
    intro a ha u _
    let g_a : LinearMap.GeneralLinearGroup ℝ (FinVec m) :=
      (LinearMap.GeneralLinearGroup.generalLinearEquiv ℝ (FinVec m)).symm
        (LinearEquiv.smulOfNeZero ℝ (FinVec m) a ha.ne')
    have hga_smul : ∀ x : FinVec m, g_a • x = a • x := fun x ↦ by
      change (LinearMap.GeneralLinearGroup.generalLinearEquiv ℝ (FinVec m) g_a) x = a • x
      rw [MulEquiv.apply_symm_apply]; rfl
    have hga_inv_smul : ∀ x : FinVec m, g_a⁻¹ • x = a⁻¹ • x := fun x ↦ by
      have h1 : g_a • (g_a⁻¹ • x) = x := smul_inv_smul g_a x
      rw [hga_smul] at h1
      simpa [smul_smul, inv_mul_cancel₀ ha.ne'] using congrArg (a⁻¹ • ·) h1
    have heq := vinbergDualMap_equivariant hC g_a
      (fun x hx ↦ by rw [hga_smul]; exact hC.smul_mem hx ha)
      (fun x hx ↦ by rw [hga_inv_smul]; exact hC.smul_mem hx (inv_pos.mpr ha)) u
    rw [hga_smul] at heq
    ext x
    change dotCLE m (vinbergDualMap C (a • u)) x = a⁻¹ * dotCLE m (vinbergDualMap C u) x
    rw [heq, contragredientGLHom_smul_apply, hga_inv_smul, map_smul, smul_eq_mul]
  have hφ_eq : φ = t⁻¹ • (contragredientGLHom (FinVec m) γ.1 • G w₁) := by
    rw [← hGv, hvt, hG_smul t ht_pos (γ.1 • w₁) (hΓ_pres γ.1 γ.2 w₁ hw₁_C)]
    congr 1
    exact vinbergDualMap_equivariant hC γ.1 (hΓ_pres γ.1 γ.2)
      (hΓ_pres γ.1⁻¹ (Subgroup.inv_mem Γ γ.2)) w₁
  refine ⟨⟨contragredientGLHom (FinVec m) γ.1, γ.1, γ.2, rfl⟩,
    Projectivization.mk ℝ (G w₁) (hG_ne w₁ hw₁_C),
    ⟨G w₁, hG_ne w₁ hw₁_C, ⟨w₁, hw₁_Ksec, rfl⟩, rfl⟩, ?_⟩
  change contragredientGLHom (FinVec m) γ.1 • Projectivization.mk ℝ (G w₁) (hG_ne w₁ hw₁_C) =
    Projectivization.mk ℝ φ hφ0
  rw [Projectivization.smul_mk, Projectivization.mk_eq_mk_iff']
  exact ⟨t, by rw [hφ_eq, smul_smul, mul_inv_cancel₀ ht_pos.ne', one_smul]⟩

end FinVinberg

section GeneralDualCocompactness

private lemma continuous_projectivizationMap_cle {W₁ W₂ : Type*}
    [NormedAddCommGroup W₁] [NormedSpace ℝ W₁] [NormedAddCommGroup W₂] [NormedSpace ℝ W₂]
    (L : W₁ ≃L[ℝ] W₂) :
    Continuous (Projectivization.map L.toLinearEquiv.toLinearMap L.injective) :=
  Projectivization.isQuotientMap_mk'.continuous_iff.mpr <|
    (show Projectivization.map L.toLinearEquiv.toLinearMap L.injective ∘ Projectivization.mk' ℝ =
        Projectivization.mk' ℝ ∘
          fun v : {v : W₁ // v ≠ 0} ↦ ⟨L v.1, (map_ne_zero_iff L L.injective).mpr v.2⟩ from
      funext fun _ ↦ by simp [Projectivization.mk'_eq_mk, Projectivization.map_mk]) ▸
    (Projectivization.continuous_mk' (K := ℝ)).comp
      ((L.continuous.comp continuous_subtype_val).subtype_mk _)

/-- **standard Lean axioms Dual Cocompactness (Vinberg–Koszul)**:
If a subgroup `Γ ≤ GL(ℝ, V)` preserves a sharp open convex cone `C ⊆ V` in a finite-dimensional
real normed space `V` and acts cocompactly on `projectivizeCone C`, then the contragredient
subgroup `Γ.map (contragredientGLHom V)` acts cocompactly on `projectivizeCone (openDualCone C)`. -/
theorem exists_compact_fundamentalSet_openDualCone
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {C : Set V} (hC : IsSharpConvexCone C)
    {Γ : Subgroup (LinearMap.GeneralLinearGroup ℝ V)}
    (hΓ_pres : ∀ γ ∈ Γ, ∀ v ∈ C, γ • v ∈ C)
    (hΓ_coc : ∃ K : Set (ℙ ℝ V), K ⊆ projectivizeCone C ∧ IsCompact K ∧
      ∀ p ∈ projectivizeCone C, ∃ γ : Γ, p ∈ γ.1 • K) :
    ∃ K' : Set (ℙ ℝ (StrongDual ℝ V)), K' ⊆ projectivizeCone (openDualCone C) ∧
      IsCompact K' ∧ ∀ p ∈ projectivizeCone (openDualCone C),
        ∃ γ : Γ.map (contragredientGLHom V), p ∈ γ.1 • K' := by
  let m : ℕ := Module.finrank ℝ V
  have _ : Nontrivial V := hC.nontrivial
  have hm : 0 < m := Module.finrank_pos
  let e : V ≃L[ℝ] FinVec m :=
    (Module.finBasis ℝ V).equivFun.toContinuousLinearEquiv
  let cGL := LinearMap.GeneralLinearGroup.congrLinearEquiv e.toLinearEquiv
  let C' : Set (FinVec m) := e '' C
  let Γ' : Subgroup (LinearMap.GeneralLinearGroup ℝ (FinVec m)) := Γ.map cGL.toMonoidHom
  have hC' : IsSharpConvexCone C' := hC.image_cle e
  have hΓ'_pres : ∀ γ' ∈ Γ', ∀ v ∈ C', γ' • v ∈ C' := by
    rintro _ ⟨γ, hγ, rfl⟩ _ ⟨v, hv, rfl⟩
    exact ⟨γ • v, hΓ_pres γ hγ v hv, by simp [cGL, Units.smul_def]⟩
  let eP : ℙ ℝ V ≃ₜ ℙ ℝ (FinVec m) :=
    { toFun := Projectivization.map e.toLinearEquiv.toLinearMap e.injective
      invFun := Projectivization.map e.symm.toLinearEquiv.toLinearMap e.symm.injective
      left_inv := fun p ↦ by
        rw [← Projectivization.mk_rep p, Projectivization.map_mk, Projectivization.map_mk]
        congr 1; exact e.symm_apply_apply _
      right_inv := fun q ↦ by
        rw [← Projectivization.mk_rep q, Projectivization.map_mk, Projectivization.map_mk]
        congr 1; exact e.apply_symm_apply _
      continuous_toFun := continuous_projectivizationMap_cle e
      continuous_invFun := continuous_projectivizationMap_cle e.symm }
  have heP : ∀ (g : LinearMap.GeneralLinearGroup ℝ V) (p : ℙ ℝ V), cGL g • eP p = eP (g • p) :=
    fun g p ↦ by
      rw [← Projectivization.mk_rep p]
      change cGL g • Projectivization.mk ℝ (e p.rep) _ =
        Projectivization.map e.toLinearEquiv.toLinearMap e.injective
          (g • Projectivization.mk ℝ _ _)
      rw [Projectivization.smul_mk, Projectivization.smul_mk, Projectivization.map_mk]
      congr 1; simp [cGL, Units.smul_def]
  have himgP := projectivizeCone_image_cle e C
  obtain ⟨K, hK_sub, hK_comp, hK_cov⟩ := hΓ_coc
  have hΓ'_coc : ∃ K₁ : Set (ℙ ℝ (FinVec m)), K₁ ⊆ projectivizeCone C' ∧ IsCompact K₁ ∧
      ∀ p ∈ projectivizeCone C', ∃ γ : Γ', p ∈ γ.1 • K₁ := by
    refine ⟨eP '' K, himgP ▸ image_mono hK_sub, hK_comp.image eP.continuous, fun q hq ↦ ?_⟩
    rcases himgP ▸ hq with ⟨p, hp, rfl⟩
    obtain ⟨γ, x, hxK, hcov⟩ := hK_cov p hp
    exact ⟨⟨cGL γ.1, γ.1, γ.2, rfl⟩, eP x, ⟨x, hxK, rfl⟩,
      (heP γ.1 x).trans (congrArg eP hcov)⟩
  obtain ⟨K₁', hK₁'_sub, hK₁'_comp, hK₁'_cov⟩ :=
    exists_compact_fundamentalSet_openDualCone_fin hm hC' hΓ'_pres hΓ'_coc
  let ed : StrongDual ℝ V ≃L[ℝ] StrongDual ℝ (FinVec m) :=
    e.arrowCongrSL (ContinuousLinearEquiv.refl ℝ ℝ)
  let edP : ℙ ℝ (StrongDual ℝ V) ≃ₜ ℙ ℝ (StrongDual ℝ (FinVec m)) :=
    { toFun := Projectivization.map ed.toLinearEquiv.toLinearMap ed.injective
      invFun := Projectivization.map ed.symm.toLinearEquiv.toLinearMap ed.symm.injective
      left_inv := fun p ↦ by
        rw [← Projectivization.mk_rep p, Projectivization.map_mk, Projectivization.map_mk]
        congr 1; exact ed.symm_apply_apply _
      right_inv := fun q ↦ by
        rw [← Projectivization.mk_rep q, Projectivization.map_mk, Projectivization.map_mk]
        congr 1; exact ed.apply_symm_apply _
      continuous_toFun := continuous_projectivizationMap_cle ed
      continuous_invFun := continuous_projectivizationMap_cle ed.symm }
  have hed_smul : ∀ (g : LinearMap.GeneralLinearGroup ℝ V) (φ : StrongDual ℝ V),
      contragredientGLHom (FinVec m) (cGL g) • ed φ = ed (contragredientGLHom V g • φ) := by
    intro g φ; ext w
    change φ (e.symm ((cGL g)⁻¹ • w)) = φ (g⁻¹ • e.symm w)
    congr 1
    change e.symm (e (g⁻¹ • e.symm w)) = g⁻¹ • e.symm w
    exact e.symm_apply_apply _
  have hedP : ∀ (g : LinearMap.GeneralLinearGroup ℝ V) (p : ℙ ℝ (StrongDual ℝ V)),
      contragredientGLHom (FinVec m) (cGL g) • edP p = edP (contragredientGLHom V g • p) := by
    intro g p
    rw [← Projectivization.mk_rep p]
    change contragredientGLHom (FinVec m) (cGL g) • Projectivization.mk ℝ (ed p.rep) _ =
      Projectivization.map ed.toLinearEquiv.toLinearMap ed.injective
        (contragredientGLHom V g • Projectivization.mk ℝ _ _)
    rw [Projectivization.smul_mk, Projectivization.smul_mk, Projectivization.map_mk]
    congr 1; exact hed_smul g p.rep
  have himg_dual : openDualCone C' = ed '' openDualCone C := openDualCone_image_cle e C
  have himgP_dual :
      projectivizeCone (openDualCone C') = edP '' projectivizeCone (openDualCone C) := by
    rw [himg_dual]; exact projectivizeCone_image_cle ed (openDualCone C)
  refine ⟨edP.symm '' K₁', ?_, hK₁'_comp.image edP.symm.continuous, fun p hp ↦ ?_⟩
  · rintro _ ⟨q, hq, rfl⟩
    obtain ⟨p, hp, rfl⟩ := himgP_dual ▸ hK₁'_sub hq
    simpa using hp
  · obtain ⟨⟨_, _, ⟨γ, hγ, rfl⟩, rfl⟩, y, hyK₁', hcov⟩ :=
      hK₁'_cov (edP p) (himgP_dual ▸ ⟨p, hp, rfl⟩)
    refine ⟨⟨contragredientGLHom V γ, γ, hγ, rfl⟩, edP.symm y, ⟨y, hyK₁', rfl⟩, ?_⟩
    apply edP.injective
    rw [← hedP γ (edP.symm y), edP.apply_symm_apply]
    exact hcov

end GeneralDualCocompactness

end TauCeti
