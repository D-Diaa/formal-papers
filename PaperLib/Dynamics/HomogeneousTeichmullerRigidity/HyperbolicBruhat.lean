module

public import PaperLib.Dynamics.HomogeneousTeichmullerRigidity.HyperbolicSphereMeasure

import Mathlib.MeasureTheory.Function.Jacobian

/-!
# Lower Parabolic `P⁻`, Bruhat Open Cell, and Product Null-Set Equivalence

Building on `HyperbolicSphereMeasure.lean`, this module develops the Bruhat decomposition for
`G = SO⁺(WithLp 2 (E × ℝ))` (with `1 ≤ Module.finrank ℝ E`):

1. **Lower parabolic `P⁻` and compact centralizer `M = K ∩ P⁻`**:
   - `lowerParabolicSubgroup`, `boostCentralizerK`, `stereoInv`, `continuous_stereoToSphere`
   - `lowerParabolicHomeomorph : E × ℝ × M ≃ₜ P⁻`
   - `lowerParabolicRightHaar`, `isMulRightInvariant_lowerParabolicRightHaar`,
     `lowerParabolicRightHaar_preimage_mul_left_eq_zero_iff`
2. **Bruhat open cell `E × P⁻ ≃ₜ U` and Haar factorization**:
   - `bruhatOpenSet`, `bruhatHomeomorph`, `map_bruhatHomeomorph_symm_haar`
3. **Stereographic and product null-set equivalences**:
   - `sphereMeasure_eq_zero_iff_volume_preimage_stereoToSphere`
   - `sphereMeasure_prod_eq_zero_iff_haar_preimage_pair`
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal Pointwise Topology RealInnerProductSpace
open Filter Function MeasureTheory Set TopologicalSpace

namespace TauCeti

section Bruhat

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

local notation "V" => WithLp 2 (E × ℝ)
local notation "G" => SpecialOrthochronousLorentz (WithLp 2 (E × ℝ))
local notation "K" => specialLorentzBaseStabilizer (WithLp 2 (E × ℝ))
local notation "S" => Metric.sphere (0 : WithLp 2 (E × ℝ)) 1

variable (E) in
/-- The **lower parabolic subgroup** `P⁻ = {g ∈ SO⁺(V) | g • sphereZero = sphereZero}`. -/
def lowerParabolicSubgroup : Subgroup G where
  carrier := {g : G | g.1 • (sphereZero (E := E)) = sphereZero}
  mul_mem' := by
    intro a b ha hb
    change (a.1 * b.1) • (sphereZero (E := E)) = sphereZero
    rw [mul_smul, hb, ha]
  one_mem' := one_smul _ (sphereZero (E := E))
  inv_mem' := by
    intro a ha
    change a.1⁻¹ • (sphereZero (E := E)) = sphereZero
    conv_lhs => rw [← ha]
    rw [inv_smul_smul]

variable (E) in
/-- The **compact centralizer `M = K ∩ P⁻`** fixing `(1, 0)`, `sphereZero`, and `sphereInfinity`. -/
def boostCentralizerK : Subgroup G where
  carrier := {g : G | g.1 ∈ lorentzBaseStabilizer V ∧ g.1 • (sphereZero (E := E)) = sphereZero}
  mul_mem' := by
    rintro a b ⟨haK, ha0⟩ ⟨hbK, hb0⟩
    refine ⟨(lorentzBaseStabilizer V).mul_mem haK hbK, ?_⟩
    change (a.1 * b.1) • (sphereZero (E := E)) = sphereZero
    rw [mul_smul, hb0, ha0]
  one_mem' := ⟨(lorentzBaseStabilizer V).one_mem, one_smul _ (sphereZero (E := E))⟩
  inv_mem' := by
    rintro a ⟨haK, ha0⟩
    refine ⟨(lorentzBaseStabilizer V).inv_mem haK, ?_⟩
    change a.1⁻¹ • (sphereZero (E := E)) = sphereZero
    conv_lhs => rw [← ha0]
    rw [inv_smul_smul]

local notation "Pminus" => lowerParabolicSubgroup E
local notation "Mgrp" => boostCentralizerK E

instance instClosedLowerParabolicSubgroup : IsClosed (Pminus : Set G) :=
  isClosed_eq
    (continuous_smul.comp (continuous_subtype_val.prodMk continuous_const) : Continuous fun g : G ↦
      g.1 • (sphereZero (E := E)))
    continuous_const

instance instLocallyCompactSpaceLowerParabolic : LocallyCompactSpace Pminus :=
  (instClosedLowerParabolicSubgroup (E := E)).isClosedEmbedding_subtypeVal.locallyCompactSpace

instance instSecondCountableLowerParabolic : SecondCountableTopology Pminus :=
  Topology.IsInducing.subtypeVal.secondCountableTopology

instance instCompactSpaceBoostCentralizerK : CompactSpace Mgrp := by
  have hKcomp : IsCompact (K : Set G) := isCompact_specialLorentzBaseStabilizer
  have hclosed : IsClosed (Mgrp : Set G) :=
    hKcomp.isClosed.inter (instClosedLowerParabolicSubgroup (E := E))
  have hsub : (Mgrp : Set G) ⊆ (K : Set G) := fun _ hg ↦ hg.1
  exact isCompact_iff_compactSpace.mp (hKcomp.of_isClosed_subset hclosed hsub)

instance instSecondCountableBoostCentralizerK : SecondCountableTopology Mgrp :=
  Topology.IsInducing.subtypeVal.secondCountableTopology

omit [FiniteDimensional ℝ E] in
theorem continuous_stereoToSphere : Continuous (stereoToSphere (E := E)) := by
  refine Continuous.subtype_mk ?_ _
  have hden : Continuous (fun z : E ↦ 1 + ‖z‖ ^ 2) := continuous_const.add (continuous_norm.pow 2)
  have hden_ne : ∀ z : E, 1 + ‖z‖ ^ 2 ≠ 0 := fun z ↦ by positivity
  exact (WithLp.homeomorphProd 2 E ℝ).symm.continuous.comp
    (((continuous_const.div hden hden_ne).smul continuous_id).prodMk
      (((continuous_norm.pow 2).sub continuous_const).div hden hden_ne))

/-- Explicit stereographic inverse `stereoInv θ = (1 - θ.snd)⁻¹ • θ.fst` (valid on `S \ {∞}`). -/
def stereoInv (θ : S) : E :=
  (1 - (θ : V).snd)⁻¹ • (θ : V).fst

omit [FiniteDimensional ℝ E] in
theorem stereoToSphere_stereoInv {θ : S} (hθ : θ ≠ sphereInfinity) :
    stereoToSphere (stereoInv θ) = θ := by
  have hsq : ‖(θ : V).fst‖ ^ 2 + (θ : V).snd ^ 2 = 1 := by
    have h1 : ‖(θ : V)‖ ^ 2 = 1 := by rw [mem_sphere_zero_iff_norm.mp θ.2, one_pow]
    rw [← real_inner_self_eq_norm_sq, WithLp.prod_inner_apply] at h1
    simpa [real_inner_self_eq_norm_sq] using h1
  have hsnd_lt : (θ : V).snd < 1 := by
    have hle : (θ : V).snd ≤ 1 := by nlinarith [sq_nonneg ‖(θ : V).fst‖]
    refine lt_of_le_of_ne hle fun h1 ↦ hθ ?_
    have hfst0 : (θ : V).fst = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp (by nlinarith))
    exact Subtype.ext ((WithLp.ext_iff 2).mpr (Prod.ext hfst0 h1))
  have hsub_pos : 0 < 1 - (θ : V).snd := sub_pos.mpr hsnd_lt
  have hz_sq : 1 + ‖stereoInv θ‖ ^ 2 = 2 / (1 - (θ : V).snd) := by
    have hnz : ‖stereoInv θ‖ ^ 2 = ‖(θ : V).fst‖ ^ 2 / (1 - (θ : V).snd) ^ 2 := by
      simp only [stereoInv, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hsub_pos]
      rw [mul_pow, inv_pow, div_eq_inv_mul]
    rw [hnz, show ‖(θ : V).fst‖ ^ 2 = (1 - (θ : V).snd) * (1 + (θ : V).snd) by nlinarith]
    field_simp [hsub_pos.ne']; ring
  apply Subtype.ext
  rw [coe_stereoToSphere]
  apply (WithLp.ext_iff 2).mpr
  refine Prod.ext ?_ ?_
  · change (2 / (1 + ‖stereoInv θ‖ ^ 2)) • stereoInv θ = (θ : V).fst
    rw [hz_sq, stereoInv, smul_smul]
    have h1 : 2 / (2 / (1 - (θ : V).snd)) * (1 - (θ : V).snd)⁻¹ = 1 := by
      field_simp [hsub_pos.ne']
    rw [h1, one_smul]
  · change (‖stereoInv θ‖ ^ 2 - 1) / (1 + ‖stereoInv θ‖ ^ 2) = (θ : V).snd
    rw [show ‖stereoInv θ‖ ^ 2 - 1 = 2 / (1 - (θ : V).snd) - 2 by linarith, hz_sq]
    field_simp [hsub_pos.ne']; ring

omit [FiniteDimensional ℝ E] in
@[simp] theorem stereoInv_stereoToSphere (z : E) : stereoInv (stereoToSphere z) = z :=
  stereoToSphere_injective (stereoToSphere_stereoInv (stereoToSphere_ne_sphereInfinity z))

omit [FiniteDimensional ℝ E] in
theorem continuousOn_stereoInv :
    ContinuousOn (stereoInv (E := E)) {θ : S | θ ≠ sphereInfinity} := by
  refine ContinuousOn.smul ?_
    ((WithLp.fstL 2 ℝ E ℝ).continuous.comp continuous_subtype_val).continuousOn
  refine ContinuousOn.inv₀
    ((continuous_const.sub ((WithLp.sndL 2 ℝ E ℝ).continuous.comp
      continuous_subtype_val)).continuousOn) fun θ hθ ↦ ?_
  intro h0
  have hsnd1 : (θ : V).snd = 1 := by linarith
  have hsq : ‖(θ : V).fst‖ ^ 2 + (θ : V).snd ^ 2 = 1 := by
    have h1 : ‖(θ : V)‖ ^ 2 = 1 := by rw [mem_sphere_zero_iff_norm.mp θ.2, one_pow]
    rw [← real_inner_self_eq_norm_sq, WithLp.prod_inner_apply] at h1
    simpa [real_inner_self_eq_norm_sq] using h1
  have hfst0 : (θ : V).fst = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp (by nlinarith))
  exact hθ (Subtype.ext ((WithLp.ext_iff 2).mpr (Prod.ext hfst0 hsnd1)))

omit [FiniteDimensional ℝ E] in
theorem lorentzUnitInversion_smul_stereoToSphere {y : E} (hy : y ≠ 0) :
    lorentzUnitInversion (E := E) • stereoToSphere y = stereoToSphere ((‖y‖ ^ 2)⁻¹ • y) := by
  have hny : ‖y‖ ≠ 0 := norm_ne_zero_iff.mpr hy
  have hny2 : ‖y‖ ^ 2 ≠ 0 := pow_ne_zero 2 hny
  have hden : 1 + ‖y‖ ^ 2 ≠ 0 := by positivity
  have hnz : ‖(‖y‖ ^ 2)⁻¹ • y‖ ^ 2 = (‖y‖ ^ 2)⁻¹ := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_nonneg (sq_nonneg ‖y‖), mul_pow, inv_pow]
    field_simp [hny]
  have hden' : 1 + (‖y‖ ^ 2)⁻¹ ≠ 0 := by positivity
  apply Subtype.ext
  rw [OrthochronousLorentz.coe_smul_sphere, coe_stereoToSphere, coe_stereoToSphere]
  simp only [lorentzUnitInversion_apply, WithLp.toLp_fst, WithLp.toLp_snd, inv_one, one_smul]
  apply (WithLp.ext_iff 2).mpr
  refine Prod.ext ?_ ?_
  · change (2 / (1 + ‖y‖ ^ 2)) • y = (2 / (1 + ‖(‖y‖ ^ 2)⁻¹ • y‖ ^ 2)) • ((‖y‖ ^ 2)⁻¹ • y)
    rw [smul_smul, hnz]
    congr 1; field_simp [hny2, hden, hden']; ring
  · change -((‖y‖ ^ 2 - 1) / (1 + ‖y‖ ^ 2)) =
        (‖(‖y‖ ^ 2)⁻¹ • y‖ ^ 2 - 1) / (1 + ‖(‖y‖ ^ 2)⁻¹ • y‖ ^ 2)
    rw [hnz]; field_simp [hny2, hden, hden']; ring

theorem lorentzLowerHorocycleSO_mem_lowerParabolic (y : E) :
    lorentzLowerHorocycleSO y ∈ Pminus := by
  change (lorentzUnitInversion * lorentzUpperHorocycle y * lorentzUnitInversion) •
      (sphereZero (E := E)) = sphereZero
  rw [mul_smul, mul_smul, lorentzUnitInversion_smul_sphereZero,
    lorentzUpperHorocycle_eq_similarity, lorentzSimilarity_smul_sphereInfinity,
    lorentzUnitInversion_smul_sphereInfinity]

theorem lorentzBoostSO_mem_lowerParabolic (t : ℝ) : lorentzBoostSO (E := E) t ∈ Pminus := by
  change lorentzBoost t • (sphereZero (E := E)) = sphereZero
  rw [lorentzBoost_eq_similarity, ← stereoToSphere_zero, lorentzSimilarity_smul_stereoToSphere]
  simp

omit [FiniteDimensional ℝ E] in
private theorem lorentzSimilarity_eq_of_eq {c₁ c₂ : ℝ} {hc₁ : 0 < c₁} {hc₂ : 0 < c₂}
    {A₁ A₂ : E ≃ₗᵢ[ℝ] E} {b₁ b₂ : E} (hc : c₁ = c₂) (hA : A₁ = A₂) (hb : b₁ = b₂) :
    lorentzSimilarity c₁ hc₁ A₁ b₁ = lorentzSimilarity c₂ hc₂ A₂ b₂ := by
  subst hc hA hb; rfl

theorem lorentzBoostSO_smul_sphereInfinity (t : ℝ) :
    (lorentzBoostSO (E := E) t).1 • (sphereInfinity (E := E)) = sphereInfinity :=
  lorentzSimilarity_smul_sphereInfinity (Real.exp t) (Real.exp_pos t) _ _

theorem exists_linearIsometryEquiv_of_mem_boostCentralizerK (m : Mgrp) :
    ∃ A : E ≃ₗᵢ[ℝ] E, m.1.1 = lorentzSimilarity 1 one_pos A 0 := by
  have hm_inf : m.1.1 • (sphereInfinity (E := E)) = sphereInfinity := by
    let R := lorentzBaseStabilizerToLinearIsometryEquiv ⟨m.1.1, m.2.1⟩
    have hR := lorentzOfLinearIsometryEquiv_lorentzBaseStabilizerToLinearIsometryEquiv
      ⟨m.1.1, m.2.1⟩
    have h0 : R (sphereZero (E := E) : V) = (sphereZero (E := E) : V) := by
      have := congrArg Subtype.val m.2.2
      rw [← hR, OrthochronousLorentz.coe_smul_sphere] at this
      simpa using this
    have hinf_eq : (sphereInfinity (E := E) : V) = -(sphereZero (E := E) : V) :=
      (WithLp.ext_iff 2).mpr (Prod.ext (by simp) (by simp))
    apply Subtype.ext
    rw [← hR, OrthochronousLorentz.coe_smul_sphere]
    simp only [lorentzOfLinearIsometryEquiv_apply, inv_one, one_smul, hinf_eq, map_neg]
    exact congrArg Neg.neg h0
  obtain ⟨c, hc, A, b, heq⟩ := exists_lorentzSimilarity_of_smul_sphereInfinity hm_inf
  have hb : b = 0 := by
    have h0 : m.1.1 • (sphereZero (E := E)) = sphereZero := m.2.2
    rw [heq, ← stereoToSphere_zero, lorentzSimilarity_smul_stereoToSphere] at h0
    simpa using stereoToSphere_injective h0
  have hc1 : c = 1 := by
    have hbase : m.1.1 (1, 0) = (1, 0) := mem_lorentzBaseStabilizer_iff.mp m.2.1
    rw [heq, hb] at hbase
    have h1 := congrArg Prod.fst hbase
    have h2 := congrArg (fun v : ℝ × V ↦ v.2.snd) hbase
    rw [lorentzSimilarity_apply_eq] at h1 h2
    simp only [WithLp.zero_fst, WithLp.zero_snd, sub_zero, add_zero, mul_one, map_zero,
      inner_zero_left, norm_zero, zero_pow two_ne_zero, smul_zero, WithLp.toLp_snd] at h1 h2
    linarith
  exact ⟨A, heq.trans (lorentzSimilarity_eq_of_eq hc1 rfl hb)⟩

theorem boostCentralizerK_comm_boost (m : Mgrp) (t : ℝ) :
    m.1 * lorentzBoostSO (E := E) t = lorentzBoostSO (E := E) t * m.1 := by
  obtain ⟨A, hA⟩ := exists_linearIsometryEquiv_of_mem_boostCentralizerK m
  apply Subtype.ext
  change m.1.1 * lorentzBoost t = lorentzBoost t * m.1.1
  rw [hA, lorentzBoost_eq_similarity, lorentzSimilarity_mul, lorentzSimilarity_mul]
  simp [mul_comm]

theorem boostCentralizerK_conj_lowerHorocycleSO (m : Mgrp) :
    ∃ A : E ≃ₗᵢ[ℝ] E,
      (∀ z : E, m.1 * lorentzLowerHorocycleSO z * m.1⁻¹ = lorentzLowerHorocycleSO (A z)) ∧
      m.1.1 = lorentzSimilarity 1 one_pos A 0 := by
  obtain ⟨A, hA⟩ := exists_linearIsometryEquiv_of_mem_boostCentralizerK m
  refine ⟨A, fun z ↦ ?_, hA⟩
  apply Subtype.ext
  change m.1.1 * (lorentzUnitInversion * lorentzUpperHorocycle z * lorentzUnitInversion) *
      m.1.1⁻¹ = lorentzUnitInversion * lorentzUpperHorocycle (A z) * lorentzUnitInversion
  have hJmJ : lorentzUnitInversion * m.1.1 * lorentzUnitInversion = m.1.1 := by
    rw [hA, lorentzUnitInversion_conj_similarity_zero]; simp
  have hJ : (lorentzUnitInversion (E := E)) * lorentzUnitInversion = 1 :=
    lorentzUnitInversion_mul_self
  have hconj_up : m.1.1 * lorentzUpperHorocycle z * m.1.1⁻¹ = lorentzUpperHorocycle (A z) := by
    rw [hA, lorentzUpperHorocycle_eq_similarity, lorentzSimilarity_inv, lorentzSimilarity_mul,
      lorentzSimilarity_mul]
    simp [lorentzUpperHorocycle_eq_similarity]
  calc m.1.1 * (lorentzUnitInversion * lorentzUpperHorocycle z * lorentzUnitInversion) * m.1.1⁻¹
      = (lorentzUnitInversion * lorentzUnitInversion) * m.1.1 * lorentzUnitInversion *
          lorentzUpperHorocycle z * lorentzUnitInversion * m.1.1⁻¹ *
          (lorentzUnitInversion * lorentzUnitInversion) := by rw [hJ]; group
    _ = lorentzUnitInversion * ((lorentzUnitInversion * m.1.1 * lorentzUnitInversion) *
          lorentzUpperHorocycle z *
          (lorentzUnitInversion * m.1.1 * lorentzUnitInversion)⁻¹) * lorentzUnitInversion := by
        simp only [mul_inv_rev, lorentzUnitInversion_inv]; group
    _ = lorentzUnitInversion * (m.1.1 * lorentzUpperHorocycle z * m.1.1⁻¹) *
          lorentzUnitInversion := by rw [hJmJ]
    _ = lorentzUnitInversion * lorentzUpperHorocycle (A z) * lorentzUnitInversion := by
        rw [hconj_up]

/-- Helper: horocyclic `E`-coordinate of `p ∈ P⁻`. -/
def lowerParabolicY (p : Pminus) : E :=
  stereoInv ((lorentzUnitInversion * p.1.1 * lorentzUnitInversion) • sphereZero)

/-- Helper: boost `ℝ`-coordinate of `p ∈ P⁻`. -/
def lowerParabolicT (p : Pminus) : ℝ :=
  -Real.log ((((lorentzUpperHorocycle (lowerParabolicY p))⁻¹ *
    (lorentzUnitInversion * p.1.1 * lorentzUnitInversion) : OrthochronousLorentz V))
    (1, (sphereInfinity (E := E) : V))).1

theorem lowerParabolicM_mem (p : Pminus) :
    (lorentzLowerHorocycleSO (lowerParabolicY p) * lorentzBoostSO (lowerParabolicT p))⁻¹ * p.1 ∈
      Mgrp := by
  let g : OrthochronousLorentz V := lorentzUnitInversion * p.1.1 * lorentzUnitInversion
  have hg_inf : g • (sphereInfinity (E := E)) = sphereInfinity := by
    change (lorentzUnitInversion * p.1.1 * lorentzUnitInversion) • (sphereInfinity (E := E)) =
      sphereInfinity
    rw [mul_smul, mul_smul, lorentzUnitInversion_smul_sphereInfinity, p.2,
      lorentzUnitInversion_smul_sphereZero]
  obtain ⟨c₀, hc₀, A₀, b₀, hg_eq⟩ := exists_lorentzSimilarity_of_smul_sphereInfinity hg_inf
  have hy_eq : lowerParabolicY p = b₀ := by
    change stereoInv (g • sphereZero) = b₀
    rw [hg_eq, ← stereoToSphere_zero, lorentzSimilarity_smul_stereoToSphere]; simp
  have hg'_eq : (lorentzUpperHorocycle (lowerParabolicY p))⁻¹ * g =
      lorentzSimilarity c₀ hc₀ A₀ 0 := by
    rw [hy_eq, hg_eq, lorentzUpperHorocycle_inv, lorentzUpperHorocycle_eq_similarity,
      lorentzSimilarity_mul]; simp
  have ht_eq : lowerParabolicT p = -Real.log c₀ := by
    change -Real.log (((lorentzUpperHorocycle (lowerParabolicY p))⁻¹ * g)
      (1, (sphereInfinity (E := E) : V))).1 = -Real.log c₀
    rw [hg'_eq, lorentzSimilarity_apply_sphereInfinity]; simp
  have hJ : (lorentzUnitInversion (E := E)) * lorentzUnitInversion = 1 :=
    lorentzUnitInversion_mul_self
  have hp_eq : p.1.1 = lorentzUnitInversion * g * lorentzUnitInversion := by
    simp only [g]
    calc p.1.1 = (lorentzUnitInversion * lorentzUnitInversion) * p.1.1 *
          (lorentzUnitInversion * lorentzUnitInversion) := by rw [hJ]; group
      _ = _ := by group
  have hg_fac : g = lorentzUpperHorocycle b₀ * lorentzBoost (Real.log c₀) *
      lorentzSimilarity 1 one_pos A₀ 0 := by
    rw [hg_eq, lorentzUpperHorocycle_eq_similarity, lorentzBoost_eq_similarity,
      lorentzSimilarity_mul, lorentzSimilarity_mul]
    exact lorentzSimilarity_eq_of_eq (by simp [Real.exp_log hc₀]) (by ext; simp) (by simp)
  have hJb : lorentzUnitInversion * lorentzBoost (E := E) (Real.log c₀) *
      lorentzUnitInversion = lorentzBoost (-Real.log c₀) := by
    rw [lorentzBoost_eq_similarity, lorentzBoost_eq_similarity,
      lorentzUnitInversion_conj_similarity_zero]
    exact lorentzSimilarity_eq_of_eq (by simp [Real.exp_neg]) rfl rfl
  have hJA : lorentzUnitInversion * lorentzSimilarity 1 one_pos A₀ 0 *
      lorentzUnitInversion = lorentzSimilarity 1 one_pos A₀ 0 := by
    rw [lorentzUnitInversion_conj_similarity_zero]
    exact lorentzSimilarity_eq_of_eq (by simp) rfl rfl
  have hp_fac : p.1.1 = lorentzLowerHorocycle b₀ * lorentzBoost (-Real.log c₀) *
      lorentzSimilarity 1 one_pos A₀ 0 := by
    rw [hp_eq, hg_fac]
    calc lorentzUnitInversion *
          (lorentzUpperHorocycle b₀ * lorentzBoost (Real.log c₀) *
            lorentzSimilarity 1 one_pos A₀ 0) * lorentzUnitInversion
        = lorentzUnitInversion * lorentzUpperHorocycle b₀ *
          (lorentzUnitInversion * lorentzUnitInversion) * lorentzBoost (Real.log c₀) *
          (lorentzUnitInversion * lorentzUnitInversion) * lorentzSimilarity 1 one_pos A₀ 0 *
          lorentzUnitInversion := by rw [hJ]; group
      _ = (lorentzUnitInversion * lorentzUpperHorocycle b₀ * lorentzUnitInversion) *
          (lorentzUnitInversion * lorentzBoost (Real.log c₀) * lorentzUnitInversion) *
          (lorentzUnitInversion * lorentzSimilarity 1 one_pos A₀ 0 *
            lorentzUnitInversion) := by group
      _ = lorentzLowerHorocycle b₀ * lorentzBoost (-Real.log c₀) *
          lorentzSimilarity 1 one_pos A₀ 0 := by rw [hJb, hJA]; rfl
  have hm_val : ((lorentzLowerHorocycleSO (lowerParabolicY p) *
      lorentzBoostSO (lowerParabolicT p))⁻¹ * p.1).1 = lorentzSimilarity 1 one_pos A₀ 0 := by
    change (lorentzLowerHorocycle (lowerParabolicY p) *
      lorentzBoost (lowerParabolicT p))⁻¹ * p.1.1 = _
    rw [hy_eq, ht_eq, hp_fac]; group
  exact ⟨by rw [hm_val, lorentzSimilarity_one_zero]; exact
      lorentzOfLinearIsometryEquiv_mem_baseStabilizer _,
    by rw [hm_val, ← stereoToSphere_zero, lorentzSimilarity_smul_stereoToSphere]; simp⟩

theorem continuous_lowerParabolicY : Continuous (lowerParabolicY (E := E)) := by
  let g_fun : Pminus → OrthochronousLorentz V :=
    fun p ↦ lorentzUnitInversion * p.1.1 * lorentzUnitInversion
  have hg_cont : Continuous g_fun :=
    (continuous_const.mul (continuous_subtype_val.comp continuous_subtype_val)).mul continuous_const
  have hg0_ne : ∀ p : Pminus, g_fun p • (sphereZero (E := E)) ≠ sphereInfinity := fun p h ↦ by
    have hinf : g_fun p • (sphereInfinity (E := E)) = sphereInfinity := by
      change (lorentzUnitInversion * p.1.1 * lorentzUnitInversion) • (sphereInfinity (E := E)) =
        sphereInfinity
      rw [mul_smul, mul_smul, lorentzUnitInversion_smul_sphereInfinity, p.2,
        lorentzUnitInversion_smul_sphereZero]
    exact sphereZero_ne_sphereInfinity ((MulAction.injective (g_fun p)) (h.trans hinf.symm))
  exact continuousOn_stereoInv.comp_continuous
    (continuous_smul.comp (hg_cont.prodMk continuous_const)) hg0_ne

theorem continuous_lowerParabolicT : Continuous (lowerParabolicT (E := E)) := by
  let g_fun : Pminus → OrthochronousLorentz V :=
    fun p ↦ lorentzUnitInversion * p.1.1 * lorentzUnitInversion
  have hg_cont : Continuous g_fun :=
    (continuous_const.mul (continuous_subtype_val.comp continuous_subtype_val)).mul continuous_const
  let g'_fun : Pminus → OrthochronousLorentz V :=
    fun p ↦ (lorentzUpperHorocycle (lowerParabolicY p))⁻¹ * g_fun p
  have hg'_cont : Continuous g'_fun :=
    ((continuous_lorentzUpperHorocycle.comp continuous_lowerParabolicY).inv).mul hg_cont
  have hclm : Continuous (fun g : OrthochronousLorentz V ↦ g.toCLM) :=
    OrthochronousLorentz.continuous_toCLM
  have hc_cont : Continuous (fun p : Pminus ↦ (g'_fun p (1, (sphereInfinity (E := E) : V))).1) :=
    continuous_fst.comp ((hclm.comp hg'_cont).clm_apply continuous_const)
  exact (hc_cont.log fun p ↦ ((g'_fun p).lightlike_time_pos sphereInfinity).ne').neg

/-- Explicit homeomorphism `E × ℝ × M ≃ₜ P⁻`, `(y, t, m) ↦ v(y) * a(t) * m`. -/
def lowerParabolicHomeomorph : (E × ℝ × Mgrp) ≃ₜ Pminus where
  toFun := fun ⟨y, t, m⟩ ↦
    ⟨lorentzLowerHorocycleSO y * lorentzBoostSO t * m.1,
      Subgroup.mul_mem _ (Subgroup.mul_mem _ (lorentzLowerHorocycleSO_mem_lowerParabolic y)
        (lorentzBoostSO_mem_lowerParabolic t)) m.2.2⟩
  invFun := fun p ↦
    (lowerParabolicY p, lowerParabolicT p,
      ⟨(lorentzLowerHorocycleSO (lowerParabolicY p) * lorentzBoostSO (lowerParabolicT p))⁻¹ * p.1,
        lowerParabolicM_mem p⟩)
  left_inv := by
    rintro ⟨y, t, m⟩
    obtain ⟨A, hA⟩ := exists_linearIsometryEquiv_of_mem_boostCentralizerK m
    have hJ : (lorentzUnitInversion (E := E)) * lorentzUnitInversion = 1 :=
      lorentzUnitInversion_mul_self
    have hg_eq : lorentzUnitInversion * (lorentzLowerHorocycle y * lorentzBoost t * m.1.1) *
        lorentzUnitInversion = lorentzSimilarity (Real.exp (-t)) (Real.exp_pos _) A y := by
      have hJb : lorentzUnitInversion * lorentzBoost (E := E) t * lorentzUnitInversion =
          lorentzBoost (-t) := by
        rw [lorentzBoost_eq_similarity, lorentzBoost_eq_similarity,
          lorentzUnitInversion_conj_similarity_zero]
        exact lorentzSimilarity_eq_of_eq (by simp [Real.exp_neg]) rfl rfl
      have hJA : lorentzUnitInversion * m.1.1 * lorentzUnitInversion =
          lorentzSimilarity 1 one_pos A 0 := by
        rw [hA, lorentzUnitInversion_conj_similarity_zero]
        exact lorentzSimilarity_eq_of_eq (by simp) rfl rfl
      have hJl : lorentzUnitInversion * lorentzLowerHorocycle y * lorentzUnitInversion =
          lorentzUpperHorocycle y := by
        calc lorentzUnitInversion * lorentzLowerHorocycle y * lorentzUnitInversion
            = lorentzUnitInversion * (lorentzUnitInversion * lorentzUpperHorocycle y *
                lorentzUnitInversion) * lorentzUnitInversion := rfl
          _ = (lorentzUnitInversion * lorentzUnitInversion) * lorentzUpperHorocycle y *
                (lorentzUnitInversion * lorentzUnitInversion) := by group
          _ = lorentzUpperHorocycle y := by rw [hJ, one_mul, mul_one]
      calc lorentzUnitInversion * (lorentzLowerHorocycle y * lorentzBoost t * m.1.1) *
            lorentzUnitInversion
          = lorentzUnitInversion * lorentzLowerHorocycle y *
            (lorentzUnitInversion * lorentzUnitInversion) * lorentzBoost t *
            (lorentzUnitInversion * lorentzUnitInversion) * m.1.1 *
            lorentzUnitInversion := by rw [hJ]; group
        _ = (lorentzUnitInversion * lorentzLowerHorocycle y * lorentzUnitInversion) *
            (lorentzUnitInversion * lorentzBoost t * lorentzUnitInversion) *
            (lorentzUnitInversion * m.1.1 * lorentzUnitInversion) := by group
        _ = lorentzSimilarity (Real.exp (-t)) (Real.exp_pos _) A y := by
            rw [hJl, hJb, hJA, lorentzUpperHorocycle_eq_similarity, lorentzBoost_eq_similarity,
              lorentzSimilarity_mul, lorentzSimilarity_mul]
            exact lorentzSimilarity_eq_of_eq (by simp) (by ext; simp) (by simp)
    let p : Pminus :=
      ⟨lorentzLowerHorocycleSO y * lorentzBoostSO t * m.1,
        Subgroup.mul_mem _ (Subgroup.mul_mem _ (lorentzLowerHorocycleSO_mem_lowerParabolic y)
          (lorentzBoostSO_mem_lowerParabolic t)) m.2.2⟩
    have hy : lowerParabolicY p = y := by
      change stereoInv ((lorentzUnitInversion * (lorentzLowerHorocycle y * lorentzBoost t * m.1.1) *
        lorentzUnitInversion) • sphereZero) = y
      rw [hg_eq, ← stereoToSphere_zero, lorentzSimilarity_smul_stereoToSphere]; simp
    have ht : lowerParabolicT p = t := by
      change -Real.log ((((lorentzUpperHorocycle (lowerParabolicY p))⁻¹ *
        (lorentzUnitInversion * (lorentzLowerHorocycle y * lorentzBoost t * m.1.1) *
          lorentzUnitInversion) : OrthochronousLorentz V))
        (1, (sphereInfinity (E := E) : V))).1 = t
      rw [hy, hg_eq, lorentzUpperHorocycle_inv, lorentzUpperHorocycle_eq_similarity,
        lorentzSimilarity_mul]
      simp only [one_mul, LinearIsometryEquiv.trans_refl, LinearIsometryEquiv.coe_refl, id_eq,
        one_smul, add_neg_cancel, lorentzSimilarity_apply_sphereInfinity, Prod.smul_mk,
        smul_eq_mul, mul_one, Real.log_exp, neg_neg]
    refine Prod.ext hy (Prod.ext ht (Subtype.ext ?_))
    change (lorentzLowerHorocycleSO (lowerParabolicY p) *
        lorentzBoostSO (lowerParabolicT p))⁻¹ * p.1 = m.1
    rw [hy, ht]
    change (lorentzLowerHorocycleSO y * lorentzBoostSO t)⁻¹ *
      (lorentzLowerHorocycleSO y * lorentzBoostSO t * m.1) = m.1
    group
  right_inv := fun p ↦ Subtype.ext <| by
    change lorentzLowerHorocycleSO (lowerParabolicY p) * lorentzBoostSO (lowerParabolicT p) *
      ((lorentzLowerHorocycleSO (lowerParabolicY p) * lorentzBoostSO (lowerParabolicT p))⁻¹ *
        p.1) = p.1
    group
  continuous_toFun :=
    (((continuous_lorentzLowerHorocycleSO.comp continuous_fst).mul
      (continuous_lorentzBoostSO.comp (continuous_fst.comp continuous_snd))).mul
      (continuous_subtype_val.comp (continuous_snd.comp continuous_snd))).subtype_mk _
  continuous_invFun :=
    continuous_lowerParabolicY.prodMk
      (continuous_lowerParabolicT.prodMk
        (((((continuous_lorentzLowerHorocycleSO.comp continuous_lowerParabolicY).mul
          (continuous_lorentzBoostSO.comp continuous_lowerParabolicT)).inv).mul
            continuous_subtype_val).subtype_mk _))

/-- Positive compact set `univ` in the compact group `Mgrp`. -/
def boostCentralizerKPositiveCompacts : PositiveCompacts Mgrp :=
  ⟨⟨Set.univ, isCompact_univ⟩, by simp⟩

variable (E) in
/-- **Explicit right-`P⁻`-invariant Haar measure on `P⁻`** induced by
`volume_E × volume_ℝ × haarProb M` under `lowerParabolicHomeomorph`. -/
def lowerParabolicRightHaar [MeasurableSpace E] [BorelSpace E]
    [MeasurableSpace G] [BorelSpace G] : Measure Pminus :=
  let μM : Measure Mgrp := Measure.haarMeasure (boostCentralizerKPositiveCompacts (E := E))
  Measure.map lowerParabolicHomeomorph (volume.prod (volume.prod μM))

instance instSigmaFiniteLowerParabolicRightHaar [MeasurableSpace E] [BorelSpace E]
    [MeasurableSpace G] [BorelSpace G] : SigmaFinite (lowerParabolicRightHaar E) := by
  let μM : Measure Mgrp := Measure.haarMeasure (boostCentralizerKPositiveCompacts (E := E))
  have _ : IsProbabilityMeasure μM := ⟨Measure.haarMeasure_self⟩
  exact lowerParabolicHomeomorph.toMeasurableEquiv.sigmaFinite_map

private theorem lowerParabolicHomeomorph_mul (y₁ : E) (t₁ : ℝ) (m₁ : Mgrp)
    (y₂ : E) (t₂ : ℝ) (m₂ : Mgrp) (A₁ : E ≃ₗᵢ[ℝ] E)
    (hA₁ : ∀ z, m₁.1 * lorentzLowerHorocycleSO z * m₁.1⁻¹ = lorentzLowerHorocycleSO (A₁ z)) :
    lowerParabolicHomeomorph (y₁, t₁, m₁) * lowerParabolicHomeomorph (y₂, t₂, m₂) =
      lowerParabolicHomeomorph (y₁ + Real.exp (-t₁) • A₁ y₂, t₁ + t₂, m₁ * m₂) := by
  apply Subtype.ext
  change lorentzLowerHorocycleSO y₁ * lorentzBoostSO t₁ * m₁.1 *
      (lorentzLowerHorocycleSO y₂ * lorentzBoostSO t₂ * m₂.1) =
    lorentzLowerHorocycleSO (y₁ + Real.exp (-t₁) • A₁ y₂) * lorentzBoostSO (t₁ + t₂) *
      (m₁.1 * m₂.1)
  have hm_y : m₁.1 * lorentzLowerHorocycleSO y₂ = lorentzLowerHorocycleSO (A₁ y₂) * m₁.1 := by
    calc m₁.1 * lorentzLowerHorocycleSO y₂
        = (m₁.1 * lorentzLowerHorocycleSO y₂ * m₁.1⁻¹) * m₁.1 := by group
      _ = lorentzLowerHorocycleSO (A₁ y₂) * m₁.1 := by rw [hA₁ y₂]
  have ha_y : lorentzBoostSO t₁ * lorentzLowerHorocycleSO (A₁ y₂) =
      lorentzLowerHorocycleSO (Real.exp (-t₁) • A₁ y₂) * lorentzBoostSO t₁ := by
    have := lorentzBoostSO_conj_lowerHorocycleSO t₁ (A₁ y₂)
    calc lorentzBoostSO t₁ * lorentzLowerHorocycleSO (A₁ y₂)
        = (lorentzBoostSO t₁ * lorentzLowerHorocycleSO (A₁ y₂) * (lorentzBoostSO t₁)⁻¹) *
          lorentzBoostSO t₁ := by group
      _ = lorentzLowerHorocycleSO (Real.exp (-t₁) • A₁ y₂) * lorentzBoostSO t₁ := by rw [this]
  rw [lorentzLowerHorocycleSO_add, lorentzBoostSO_add]
  calc lorentzLowerHorocycleSO y₁ * lorentzBoostSO t₁ * m₁.1 *
        (lorentzLowerHorocycleSO y₂ * lorentzBoostSO t₂ * m₂.1)
      = lorentzLowerHorocycleSO y₁ * lorentzBoostSO t₁ * (m₁.1 * lorentzLowerHorocycleSO y₂) *
        lorentzBoostSO t₂ * m₂.1 := by group
    _ = lorentzLowerHorocycleSO y₁ * (lorentzBoostSO t₁ * lorentzLowerHorocycleSO (A₁ y₂)) *
        (m₁.1 * lorentzBoostSO t₂) * m₂.1 := by rw [hm_y]; group
    _ = lorentzLowerHorocycleSO y₁ * lorentzLowerHorocycleSO (Real.exp (-t₁) • A₁ y₂) *
        (lorentzBoostSO t₁ * lorentzBoostSO t₂) * (m₁.1 * m₂.1) := by
        rw [ha_y, boostCentralizerK_comm_boost m₁ t₂]; group

/-- `lowerParabolicRightHaar E` is right-invariant on `P⁻`. -/
theorem isMulRightInvariant_lowerParabolicRightHaar [MeasurableSpace E] [BorelSpace E]
    [MeasurableSpace G] [BorelSpace G] :
    (lowerParabolicRightHaar E).IsMulRightInvariant := by
  let μM : Measure Mgrp := Measure.haarMeasure (boostCentralizerKPositiveCompacts (E := E))
  have _ : IsProbabilityMeasure μM := ⟨Measure.haarMeasure_self⟩
  have _ : μM.IsMulRightInvariant := ⟨fun g ↦ by
    have hmap := Measure.map_right_mul_eq_modularCharacterFun_smul μM g
    have h1 := congrArg (fun m : Measure Mgrp ↦ m Set.univ) hmap
    rw [Measure.map_apply (measurable_mul_const g) MeasurableSet.univ, preimage_univ,
      smul_apply, measure_univ, ENNReal.smul_def, smul_eq_mul, mul_one] at h1
    have hg1 : Measure.modularCharacterFun g = 1 := ENNReal.coe_eq_one.mp h1.symm
    rw [hmap, hg1, one_smul]⟩
  let μ0 : Measure (E × ℝ × Mgrp) := volume.prod (volume.prod μM)
  refine ⟨fun p₀ ↦ ?_⟩
  obtain ⟨⟨y₀, t₀, m₀⟩, rfl⟩ := lowerParabolicHomeomorph.surjective p₀
  let R : E × ℝ × Mgrp → E × ℝ × Mgrp := fun q ↦
    lowerParabolicHomeomorph.symm (lowerParabolicHomeomorph q *
      lowerParabolicHomeomorph (y₀, t₀, m₀))
  have hR_cont : Continuous R :=
    lowerParabolicHomeomorph.symm.continuous.comp
      ((lowerParabolicHomeomorph.continuous).mul continuous_const)
  have hR_mp : Measure.map R μ0 = μ0 := by
    ext B hB
    rw [Measure.map_apply hR_cont.measurable hB,
      Measure.prod_apply_symm (hB.preimage hR_cont.measurable), Measure.prod_apply_symm hB]
    have hshift : ∀ tm : ℝ × Mgrp,
        volume ((fun y : E ↦ (y, tm)) ⁻¹' (R ⁻¹' B)) =
          volume ((fun y : E ↦ (y, (tm.1 + t₀, tm.2 * m₀))) ⁻¹' B) := by
      rintro ⟨t, m⟩
      obtain ⟨A, hA_conj, -⟩ := boostCentralizerK_conj_lowerHorocycleSO m
      have hpre : (fun y : E ↦ (y, (t, m))) ⁻¹' (R ⁻¹' B) =
          (· + Real.exp (-t) • A y₀) ⁻¹' ((fun y : E ↦ (y, (t + t₀, m * m₀))) ⁻¹' B) := by
        ext y
        have hRy : R (y, t, m) = (y + Real.exp (-t) • A y₀, t + t₀, m * m₀) := by
          dsimp only [R]
          rw [lowerParabolicHomeomorph_mul y t m y₀ t₀ m₀ A hA_conj, Homeomorph.symm_apply_apply]
        simp only [mem_preimage, hRy]
      rw [hpre, measure_preimage_add_right]
    simp_rw [hshift]
    have hmp_tm : MeasurePreserving (fun tm : ℝ × Mgrp ↦ (tm.1 + t₀, tm.2 * m₀))
        (volume.prod μM) (volume.prod μM) :=
      (measurePreserving_add_right volume t₀).prod (measurePreserving_mul_right μM m₀)
    have hmeas_fn : Measurable (fun tm : ℝ × Mgrp ↦ volume ((fun y : E ↦ (y, tm)) ⁻¹' B)) :=
      measurable_measure_prodMk_right hB
    exact hmp_tm.lintegral_comp hmeas_fn
  change Measure.map (· * lowerParabolicHomeomorph (y₀, t₀, m₀))
      (Measure.map lowerParabolicHomeomorph μ0) = Measure.map lowerParabolicHomeomorph μ0
  rw [Measure.map_map (measurable_mul_const _) lowerParabolicHomeomorph.continuous.measurable]
  have hcomp : (· * lowerParabolicHomeomorph (y₀, t₀, m₀)) ∘ lowerParabolicHomeomorph =
      lowerParabolicHomeomorph ∘ R := funext fun q ↦ by simp [R]
  rw [hcomp, ← Measure.map_map lowerParabolicHomeomorph.continuous.measurable hR_cont.measurable,
    hR_mp]

/-- `lowerParabolicRightHaar E` is left-quasi-invariant on `P⁻`. -/
theorem lowerParabolicRightHaar_preimage_mul_left_eq_zero_iff
    [MeasurableSpace E] [BorelSpace E] [MeasurableSpace G] [BorelSpace G]
    (p₀ : Pminus) {A : Set Pminus} (hA : MeasurableSet A) :
    lowerParabolicRightHaar E ((p₀ * ·) ⁻¹' A) = 0 ↔ lowerParabolicRightHaar E A = 0 := by
  let μM : Measure Mgrp := Measure.haarMeasure (boostCentralizerKPositiveCompacts (E := E))
  have _ : IsProbabilityMeasure μM := ⟨Measure.haarMeasure_self⟩
  have _ : μM.IsMulLeftInvariant := inferInstance
  let μ0 : Measure (E × ℝ × Mgrp) := volume.prod (volume.prod μM)
  obtain ⟨⟨y₀, t₀, m₀⟩, rfl⟩ := lowerParabolicHomeomorph.surjective p₀
  obtain ⟨A₀, hA₀_conj, -⟩ := boostCentralizerK_conj_lowerHorocycleSO m₀
  let L : E × ℝ × Mgrp → E × ℝ × Mgrp := fun q ↦
    (y₀ + Real.exp (-t₀) • A₀ q.1, t₀ + q.2.1, m₀ * q.2.2)
  have hL_eq : ∀ q : E × ℝ × Mgrp,
      lowerParabolicHomeomorph (y₀, t₀, m₀) * lowerParabolicHomeomorph q =
        lowerParabolicHomeomorph (L q) := fun ⟨y, t, m⟩ ↦
    lowerParabolicHomeomorph_mul y₀ t₀ m₀ y t m A₀ hA₀_conj
  let T : E →ₗ[ℝ] E := Real.exp (-t₀) • A₀.toLinearMap
  have hT_det_ne : LinearMap.det T ≠ 0 := by
    have hA_det_ne : LinearMap.det A₀.toLinearMap ≠ 0 := by
      intro h0
      have h1 : LinearMap.det (A₀.toLinearMap.comp A₀.symm.toLinearMap) = 1 := by
        have hcomp : A₀.toLinearMap.comp A₀.symm.toLinearMap = LinearMap.id := by
          ext x; simp
        rw [hcomp, LinearMap.det_id]
      rw [LinearMap.det_comp, h0, zero_mul] at h1
      exact zero_ne_one h1
    rw [LinearMap.det_smul]
    exact mul_ne_zero (pow_ne_zero _ (Real.exp_pos _).ne') hA_det_ne
  let c : ℝ≥0∞ := ENNReal.ofReal |(LinearMap.det T)⁻¹|
  have hc_pos : c ≠ 0 := (ENNReal.ofReal_pos.mpr (abs_pos.mpr (inv_ne_zero hT_det_ne))).ne'
  have hmap_E : Measure.map (fun y : E ↦ y₀ + Real.exp (-t₀) • A₀ y) (volume : Measure E) =
      c • (volume : Measure E) := by
    have hT_cont : Continuous (fun y : E ↦ T y) := continuous_const.smul A₀.continuous
    have h1 : Measure.map (fun y : E ↦ y₀ + T y) (volume : Measure E) =
        Measure.map (y₀ + ·) (Measure.map T (volume : Measure E)) :=
      (Measure.map_map (measurable_const_add y₀) hT_cont.measurable).symm
    have hT_map : Measure.map T (volume : Measure E) = c • (volume : Measure E) :=
      Measure.map_linearMap_addHaar_eq_smul_addHaar (volume : Measure E) hT_det_ne
    rw [show (fun y : E ↦ y₀ + Real.exp (-t₀) • A₀ y) = fun y : E ↦ y₀ + T y from rfl,
      h1, hT_map, Measure.map_smul _ (measurable_const_add y₀).aemeasurable, map_add_left_eq_self]
  have hmap_L : Measure.map L μ0 = c • μ0 := by
    have hmp2 : Measure.map (fun tm : ℝ × Mgrp ↦ (t₀ + tm.1, m₀ * tm.2)) (volume.prod μM) =
        volume.prod μM :=
      ((measurePreserving_add_left volume t₀).prod (measurePreserving_mul_left μM m₀)).map_eq
    have hprod : Measure.map L μ0 =
        (Measure.map (fun y : E ↦ y₀ + Real.exp (-t₀) • A₀ y) volume).prod
          (Measure.map (fun tm : ℝ × Mgrp ↦ (t₀ + tm.1, m₀ * tm.2)) (volume.prod μM)) :=
      (Measure.map_prod_map volume (volume.prod μM)
        (continuous_const.add (continuous_const.smul A₀.continuous)).measurable
        ((continuous_const.add continuous_fst).prodMk
          (continuous_const.mul continuous_snd)).measurable).symm
    rw [hprod, hmap_E, hmp2, Measure.prod_smul_left]
  change Measure.map lowerParabolicHomeomorph μ0
      ((lowerParabolicHomeomorph (y₀, t₀, m₀) * ·) ⁻¹' A) = 0 ↔
    Measure.map lowerParabolicHomeomorph μ0 A = 0
  rw [Measure.map_apply lowerParabolicHomeomorph.continuous.measurable
      (hA.preimage (measurable_const_mul _)),
    Measure.map_apply lowerParabolicHomeomorph.continuous.measurable hA]
  have hpre : lowerParabolicHomeomorph ⁻¹'
      ((lowerParabolicHomeomorph (y₀, t₀, m₀) * ·) ⁻¹' A) =
      L ⁻¹' (lowerParabolicHomeomorph ⁻¹' A) := by
    ext q; simp only [mem_preimage, hL_eq]
  have hL_meas : Measurable L :=
    ((continuous_const.add (continuous_const.smul A₀.continuous)).comp continuous_fst |>.prodMk
      ((continuous_const.add (continuous_fst.comp continuous_snd)).prodMk
        (continuous_const.mul (continuous_snd.comp continuous_snd)))).measurable
  have hA_pre := hA.preimage lowerParabolicHomeomorph.continuous.measurable
  rw [hpre, ← Measure.map_apply hL_meas hA_pre, hmap_L, smul_apply, smul_eq_mul, mul_eq_zero]
  exact ⟨fun h ↦ h.resolve_left hc_pos, Or.inr⟩

variable (E) in
/-- The **Bruhat open cell** `U = {g ∈ SO⁺(V) | g • sphereZero ≠ sphereInfinity}`. -/
def bruhatOpenSet : Set G :=
  {g : G | g.1 • (sphereZero (E := E)) ≠ sphereInfinity}

omit [FiniteDimensional ℝ E] in
theorem isOpen_bruhatOpenSet : IsOpen (bruhatOpenSet E) :=
  isOpen_ne.preimage
    (continuous_smul.comp (continuous_subtype_val.prodMk continuous_const) : Continuous fun g : G ↦
      g.1 • (sphereZero (E := E)))

/-- The **Bruhat open cell homeomorphism** `E × P⁻ ≃ₜ {g ∈ SO⁺(V) | g • 0 ≠ ∞}`,
`(x, p) ↦ u(x) * p`. -/
def bruhatHomeomorph : (E × Pminus) ≃ₜ bruhatOpenSet E where
  toFun := fun ⟨x, p⟩ ↦
    ⟨lorentzUpperHorocycleSO x * p.1, by
      change (lorentzUpperHorocycle x * p.1.1) • (sphereZero (E := E)) ≠ sphereInfinity
      rw [mul_smul, p.2, lorentzUpperHorocycle_eq_similarity, ← stereoToSphere_zero,
        lorentzSimilarity_smul_stereoToSphere]
      simpa using stereoToSphere_ne_sphereInfinity x⟩
  invFun := fun g ↦
    let x : E := stereoInv (g.1.1 • sphereZero)
    ⟨x, ⟨(lorentzUpperHorocycleSO x)⁻¹ * g.1, by
      change ((lorentzUpperHorocycle x)⁻¹ * g.1.1) • (sphereZero (E := E)) = sphereZero
      rw [mul_smul, ← stereoToSphere_stereoInv g.2, lorentzUpperHorocycle_inv,
        lorentzUpperHorocycle_eq_similarity, lorentzSimilarity_smul_stereoToSphere]
      simp [x]⟩⟩
  left_inv := fun ⟨x, p⟩ ↦ by
    have hx : stereoInv ((lorentzUpperHorocycleSO x * p.1).1 • sphereZero) = x := by
      change stereoInv ((lorentzUpperHorocycle x * p.1.1) • sphereZero) = x
      rw [mul_smul, p.2, lorentzUpperHorocycle_eq_similarity, ← stereoToSphere_zero,
        lorentzSimilarity_smul_stereoToSphere]; simp
    refine Prod.ext hx (Subtype.ext ?_)
    dsimp only; rw [hx]; group
  right_inv := fun g ↦ Subtype.ext (by dsimp only; group)
  continuous_toFun :=
    ((continuous_lorentzUpperHorocycleSO.comp continuous_fst).mul
      (continuous_subtype_val.comp continuous_snd)).subtype_mk _
  continuous_invFun := by
    have hx_cont : Continuous (fun g : bruhatOpenSet E ↦ stereoInv (g.1.1 • sphereZero)) :=
      continuousOn_stereoInv.comp_continuous
        (continuous_smul.comp
          ((continuous_subtype_val.comp continuous_subtype_val).prodMk continuous_const))
        (fun g ↦ g.2)
    have hp_cont : Continuous (fun g : bruhatOpenSet E ↦
        (lorentzUpperHorocycleSO (stereoInv (g.1.1 • sphereZero)))⁻¹ * g.1) :=
      ((continuous_lorentzUpperHorocycleSO.comp hx_cont).inv).mul continuous_subtype_val
    exact hx_cont.prodMk (hp_cont.subtype_mk _)

/-- **Bruhat Haar factorization**: pulling back `specialLorentzHaarMeasure` restricted to the Bruhat
open cell `U` along `bruhatHomeomorph : E × P⁻ ≃ₜ U` gives a positive constant multiple of
`volume.prod (lowerParabolicRightHaar E)`. -/
theorem map_bruhatHomeomorph_symm_haar
    [MeasurableSpace (UpperHalfSpace E)] [BorelSpace (UpperHalfSpace E)]
    [MeasurableSpace E] [BorelSpace E] [MeasurableSpace G] [BorelSpace G]
    (hdim : 1 ≤ Module.finrank ℝ E) :
    ∃ c : ℝ≥0∞, c ≠ 0 ∧ c ≠ ⊤ ∧
      Measure.map (bruhatHomeomorph (E := E)).symm
        (Measure.comap (Subtype.val : bruhatOpenSet E → G)
          (specialLorentzHaarMeasure (E' := E))) =
        c • (volume.prod (lowerParabolicRightHaar E)) := by
  let μG := specialLorentzHaarMeasure (E' := E)
  have _ : μG.IsMulRightInvariant := isMulRightInvariant_specialLorentzHaarMeasure (E := E) hdim
  let μP := lowerParabolicRightHaar E
  have _ : μP.IsMulRightInvariant := isMulRightInvariant_lowerParabolicRightHaar (E := E)
  let H := Multiplicative E × Pminusᵐᵒᵖ
  let _ : MeasurableSpace H := borel H
  have _ : BorelSpace H := ⟨rfl⟩
  let eH : (E × Pminus) ≃ₜ H :=
    { toFun := fun p ↦ (Multiplicative.ofAdd p.1, MulOpposite.op p.2)
      invFun := fun h ↦ (Multiplicative.toAdd h.1, MulOpposite.unop h.2)
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      continuous_toFun := continuous_fst.prodMk (MulOpposite.continuous_op.comp continuous_snd)
      continuous_invFun := continuous_fst.prodMk (MulOpposite.continuous_unop.comp continuous_snd) }
  let μU : Measure (bruhatOpenSet E) := Measure.comap Subtype.val μG
  let ν₁ : Measure H := Measure.map (eH ∘ (bruhatHomeomorph (E := E)).symm) μU
  let ν₂ : Measure H := Measure.map eH (volume.prod μP)
  have hν₁_left : ν₁.IsMulLeftInvariant := by
    refine ⟨fun h₀ ↦ ?_⟩
    obtain ⟨⟨x₀, p₀⟩, rfl⟩ := eH.surjective h₀
    let T : bruhatOpenSet E → bruhatOpenSet E := fun u ↦
      ⟨lorentzUpperHorocycleSO x₀ * u.1 * p₀.1, by
        change ((lorentzUpperHorocycle x₀ * u.1.1) * p₀.1.1) • (sphereZero (E := E)) ≠
          sphereInfinity
        rw [mul_smul, p₀.2, mul_smul]
        intro hinf
        have hinf' : lorentzUpperHorocycle x₀ • (sphereInfinity (E := E)) = sphereInfinity :=
          lorentzSimilarity_smul_sphereInfinity _ _ _ _
        exact u.2 ((MulAction.injective (lorentzUpperHorocycle x₀)) (hinf.trans hinf'.symm))⟩
    have hT_cont : Continuous T :=
      (((continuous_const.mul continuous_subtype_val).mul continuous_const)).subtype_mk _
    have hact_eq : ∀ u : bruhatOpenSet E,
        eH (x₀, p₀) * eH ((bruhatHomeomorph (E := E)).symm u) =
          eH ((bruhatHomeomorph (E := E)).symm (T u)) := fun u ↦ by
      obtain ⟨⟨x, p⟩, rfl⟩ := (bruhatHomeomorph (E := E)).surjective u
      rw [Homeomorph.symm_apply_apply]
      have harg : T (bruhatHomeomorph (x, p)) = bruhatHomeomorph (x₀ + x, p * p₀) := by
        apply Subtype.ext
        change lorentzUpperHorocycleSO x₀ * (lorentzUpperHorocycleSO x * p.1) * p₀.1 =
          lorentzUpperHorocycleSO (x₀ + x) * (p.1 * p₀.1)
        rw [lorentzUpperHorocycleSO_add]; group
      rw [harg, Homeomorph.symm_apply_apply]
      exact Prod.ext rfl rfl
    have hT_mp : Measure.map T μU = μU := by
      have hEmb : MeasurableEmbedding (Subtype.val : bruhatOpenSet E → G) :=
        (isOpen_bruhatOpenSet (E := E)).isOpenEmbedding_subtypeVal.measurableEmbedding
      ext B hB
      rw [Measure.map_apply hT_cont.measurable hB, Measure.comap_apply _ Subtype.val_injective
          (fun _ hs ↦ hEmb.measurableSet_image.mpr hs) μG (hB.preimage hT_cont.measurable),
        Measure.comap_apply _ Subtype.val_injective (fun _ hs ↦ hEmb.measurableSet_image.mpr hs)
          μG hB]
      have himg : Subtype.val '' (T ⁻¹' B) =
          (fun g : G ↦ lorentzUpperHorocycleSO x₀ * g * p₀.1) ⁻¹' (Subtype.val '' B) := by
        ext g
        constructor
        · rintro ⟨u, hu, rfl⟩; exact ⟨T u, hu, rfl⟩
        · rintro ⟨v, hv, hgv⟩
          have hgU : g ∈ bruhatOpenSet E := by
            intro hinf
            have : v.1.1 • (sphereZero (E := E)) = sphereInfinity := by
              rw [hgv]
              change ((lorentzUpperHorocycle x₀ * g.1) * p₀.1.1) • (sphereZero (E := E)) =
                sphereInfinity
              rw [mul_smul, p₀.2, mul_smul, hinf, lorentzUpperHorocycle_eq_similarity,
                lorentzSimilarity_smul_sphereInfinity]
            exact v.2 this
          refine ⟨⟨g, hgU⟩, ?_, rfl⟩
          have hTeq : T ⟨g, hgU⟩ = v := Subtype.ext hgv.symm
          simpa [hTeq] using hv
      rw [himg]
      have hmpG : MeasurePreserving (fun g : G ↦ lorentzUpperHorocycleSO x₀ * g * p₀.1) μG μG :=
        (measurePreserving_mul_right μG p₀.1).comp
          (measurePreserving_mul_left μG (lorentzUpperHorocycleSO x₀))
      exact hmpG.measure_preimage (hEmb.measurableSet_image.mpr hB).nullMeasurableSet
    rw [Measure.map_map (measurable_const_mul _)
      (eH.continuous.comp bruhatHomeomorph.symm.continuous).measurable]
    have hcomp : (eH (x₀, p₀) * ·) ∘ (eH ∘ (bruhatHomeomorph (E := E)).symm) =
        (eH ∘ (bruhatHomeomorph (E := E)).symm) ∘ T := funext hact_eq
    rw [hcomp, ← Measure.map_map (eH.continuous.comp bruhatHomeomorph.symm.continuous).measurable
      hT_cont.measurable, hT_mp]
  have hν₂_left : ν₂.IsMulLeftInvariant := by
    refine ⟨fun h₀ ↦ ?_⟩
    obtain ⟨⟨x₀, p₀⟩, rfl⟩ := eH.surjective h₀
    rw [Measure.map_map (measurable_const_mul _) eH.continuous.measurable]
    have hcomp : (eH (x₀, p₀) * ·) ∘ eH = eH ∘ Prod.map (x₀ + ·) (· * p₀) := by
      ext ⟨x, p⟩
      · rfl
      · exact (MulOpposite.op_mul p p₀).symm
    rw [hcomp, ← Measure.map_map eH.continuous.measurable
      ((measurable_const_add x₀).prodMap (measurable_mul_const p₀)),
      ((measurePreserving_add_left volume x₀).prod
        (measurePreserving_mul_right μP p₀)).map_eq]
  have _ : ν₁.IsHaarMeasure := by
    have hEmb : Topology.IsOpenEmbedding (Subtype.val : bruhatOpenSet E → G) :=
      (isOpen_bruhatOpenSet (E := E)).isOpenEmbedding_subtypeVal
    have hμU_fin : ∀ C : Set (bruhatOpenSet E), IsCompact C → μU C < ⊤ := fun C hC ↦ by
      rw [Measure.comap_apply _ Subtype.val_injective
        (fun _ hs ↦ hEmb.measurableEmbedding.measurableSet_image.mpr hs) μG
        hC.isClosed.measurableSet]
      exact (hC.image continuous_subtype_val).measure_lt_top
    have _ : μU.IsOpenPosMeasure := ⟨fun O hO hne ↦ by
      rw [Measure.comap_apply _ Subtype.val_injective
        (fun _ hs ↦ hEmb.measurableEmbedding.measurableSet_image.mpr hs) μG hO.measurableSet]
      exact ((hEmb.isOpenMap O hO).measure_pos μG (hne.image _)).ne'⟩
    refine
      { lt_top_of_isCompact := fun C hC ↦ by
          rw [Measure.map_apply (eH.continuous.comp bruhatHomeomorph.symm.continuous).measurable
            hC.isClosed.measurableSet]
          exact hμU_fin _ ((bruhatHomeomorph.symm.trans eH).isCompact_preimage.mpr hC)
        open_pos := fun O hO hne ↦ by
          rw [Measure.map_apply (eH.continuous.comp bruhatHomeomorph.symm.continuous).measurable
            hO.measurableSet]
          exact ((hO.preimage (eH.continuous.comp bruhatHomeomorph.symm.continuous)).measure_pos μU
            (by obtain ⟨y, hy⟩ := hne
                exact ⟨(bruhatHomeomorph.symm.trans eH).symm y, by simpa using hy⟩)).ne' }
  have _ : ν₂.IsHaarMeasure := by
    let μM : Measure Mgrp := Measure.haarMeasure (boostCentralizerKPositiveCompacts (E := E))
    have _ : IsProbabilityMeasure μM := ⟨Measure.haarMeasure_self⟩
    have hμP_fin : ∀ C : Set Pminus, IsCompact C → μP C < ⊤ := fun C hC ↦ by
      change Measure.map lowerParabolicHomeomorph (volume.prod (volume.prod μM)) C < ⊤
      rw [Measure.map_apply lowerParabolicHomeomorph.continuous.measurable
        hC.isClosed.measurableSet]
      exact (lowerParabolicHomeomorph.isCompact_preimage.mpr hC).measure_lt_top
    have _ : μP.IsOpenPosMeasure := ⟨fun O hO hne ↦ by
      change Measure.map lowerParabolicHomeomorph (volume.prod (volume.prod μM)) O ≠ 0
      rw [Measure.map_apply lowerParabolicHomeomorph.continuous.measurable hO.measurableSet]
      exact ((hO.preimage lowerParabolicHomeomorph.continuous).measure_pos _
        (by obtain ⟨y, hy⟩ := hne; exact ⟨lowerParabolicHomeomorph.symm y, by simpa using hy⟩)).ne'⟩
    have _ : IsLocallyFiniteMeasure μP := ⟨fun p ↦ by
      obtain ⟨C, hC_comp, hC_nhds⟩ := exists_compact_mem_nhds p
      exact ⟨C, hC_nhds, hμP_fin C hC_comp⟩⟩
    refine
      { lt_top_of_isCompact := fun C hC ↦ by
          rw [Measure.map_apply eH.continuous.measurable hC.isClosed.measurableSet]
          exact (eH.isCompact_preimage.mpr hC).measure_lt_top
        open_pos := fun O hO hne ↦ by
          rw [Measure.map_apply eH.continuous.measurable hO.measurableSet]
          exact ((hO.preimage eH.continuous).measure_pos _
            (by obtain ⟨y, hy⟩ := hne; exact ⟨eH.symm y, by simpa using hy⟩)).ne' }
  have _ : SecondCountableTopology H := eH.symm.isInducing.secondCountableTopology
  obtain ⟨C, hC_comp, hC_nhds⟩ := exists_compact_mem_nhds (1 : H)
  have _ : ν₁.Regular := Measure.regular_of_isMulLeftInvariant hC_comp
    ⟨1, mem_interior_iff_mem_nhds.mpr hC_nhds⟩ hC_comp.measure_lt_top.ne
  have _ : ν₂.Regular := Measure.regular_of_isMulLeftInvariant hC_comp
    ⟨1, mem_interior_iff_mem_nhds.mpr hC_nhds⟩ hC_comp.measure_lt_top.ne
  let c : ℝ≥0 := Measure.haarScalarFactor ν₁ ν₂
  have hc_pos : 0 < c := Measure.haarScalarFactor_pos_of_isHaarMeasure ν₁ ν₂
  have hν_eq : ν₁ = (c : ℝ≥0∞) • ν₂ := Measure.isMulLeftInvariant_eq_smul_of_regular ν₁ ν₂
  refine ⟨(c : ℝ≥0∞), ENNReal.coe_ne_zero.mpr hc_pos.ne', ENNReal.coe_ne_top, ?_⟩
  have hback : Measure.map eH.symm ν₁ = Measure.map eH.symm ((c : ℝ≥0∞) • ν₂) :=
    congrArg (Measure.map eH.symm) hν_eq
  rw [Measure.map_smul _ eH.symm.continuous.measurable.aemeasurable] at hback
  have hl : Measure.map eH.symm ν₁ = Measure.map (bruhatHomeomorph (E := E)).symm μU := by
    rw [Measure.map_map eH.symm.continuous.measurable
      (eH.continuous.comp bruhatHomeomorph.symm.continuous).measurable]
    have : eH.symm ∘ (eH ∘ (bruhatHomeomorph (E := E)).symm) = bruhatHomeomorph.symm :=
      funext fun _ ↦ rfl
    rw [this]
  have hr : Measure.map eH.symm ν₂ = volume.prod μP := by
    rw [Measure.map_map eH.symm.continuous.measurable eH.continuous.measurable]
    have : eH.symm ∘ eH = id := funext fun _ ↦ rfl
    rw [this, Measure.map_id]
  rwa [hl, hr] at hback

/-- **Stereographic null-set equivalence**:
`sphereMeasure E B = 0 ↔ volume (stereoToSphere ⁻¹' B) = 0`. -/
theorem sphereMeasure_eq_zero_iff_volume_preimage_stereoToSphere
    [MeasurableSpace (UpperHalfSpace E)] [BorelSpace (UpperHalfSpace E)]
    [MeasurableSpace E] [BorelSpace E] [MeasurableSpace G] [BorelSpace G]
    [MeasurableSpace S] [BorelSpace S]
    (hdim : 1 ≤ Module.finrank ℝ E) {B : Set S} (hB : MeasurableSet B) :
    sphereMeasure E B = 0 ↔ volume (stereoToSphere (E := E) ⁻¹' B) = 0 := by
  let μG := specialLorentzHaarMeasure (E' := E)
  let μP := lowerParabolicRightHaar E
  rw [sphereMeasure_eq_zero_iff_haar_preimage_sphereZero hdim hB]
  have hcompl0 : μG (bruhatOpenSet E)ᶜ = 0 := by
    have heq : (bruhatOpenSet E)ᶜ = {g : G | g.1 • sphereZero ∈ ({sphereInfinity} : Set S)} := by
      ext g; simp [bruhatOpenSet]
    rw [heq, ← sphereMeasure_eq_zero_iff_haar_preimage_sphereZero hdim (measurableSet_singleton _)]
    exact sphereMeasure_singleton hdim sphereInfinity
  obtain ⟨c, hc0, _, hbruhat⟩ := map_bruhatHomeomorph_symm_haar (E := E) hdim
  have hU_eq : μG {g : G | g.1 • sphereZero ∈ B} =
      (Measure.comap (Subtype.val : bruhatOpenSet E → G) μG)
        {g : bruhatOpenSet E | g.1.1 • sphereZero ∈ B} := by
    have hEmb := (isOpen_bruhatOpenSet (E := E)).isOpenEmbedding_subtypeVal.measurableEmbedding
    have hmeas_sub : MeasurableSet {g : bruhatOpenSet E | g.1.1 • sphereZero ∈ B} :=
      hB.preimage (continuous_smul.comp
        ((continuous_subtype_val.comp continuous_subtype_val).prodMk continuous_const)).measurable
    rw [Measure.comap_apply _ Subtype.val_injective (fun _ hs ↦ hEmb.measurableSet_image.mpr hs)
      μG hmeas_sub]
    have himg : Subtype.val '' {g : bruhatOpenSet E | g.1.1 • sphereZero ∈ B} =
        {g : G | g.1 • sphereZero ∈ B} ∩ bruhatOpenSet E := by
      ext g
      exact ⟨fun ⟨⟨_, hg⟩, hmem, heq⟩ ↦ heq ▸ ⟨hmem, hg⟩, fun ⟨hmem, hg⟩ ↦ ⟨⟨g, hg⟩, hmem, rfl⟩⟩
    rw [himg]
    have hdiff : μG ({g : G | g.1 • sphereZero ∈ B} \ bruhatOpenSet E) = 0 :=
      measure_mono_null (fun _ hg ↦ hg.2) hcompl0
    have hsplit := measure_inter_add_sdiff {g : G | g.1 • sphereZero ∈ B}
      (isOpen_bruhatOpenSet (E := E)).measurableSet (μ := μG)
    rw [hdiff, add_zero] at hsplit
    exact hsplit.symm
  rw [hU_eq]
  have hpre_prod : bruhatHomeomorph (E := E) ⁻¹' {g : bruhatOpenSet E | g.1.1 • sphereZero ∈ B} =
      (stereoToSphere (E := E) ⁻¹' B) ×ˢ Set.univ := by
    ext ⟨x, p⟩
    simp only [mem_preimage, mem_ofPred_eq, mem_prod, mem_univ, and_true]
    change (lorentzUpperHorocycle x * p.1.1) • (sphereZero (E := E)) ∈ B ↔ stereoToSphere x ∈ B
    rw [mul_smul, p.2, lorentzUpperHorocycle_eq_similarity, ← stereoToSphere_zero,
      lorentzSimilarity_smul_stereoToSphere]; simp
  have hprod_meas : MeasurableSet ((stereoToSphere (E := E) ⁻¹' B) ×ˢ (Set.univ : Set Pminus)) :=
    (hB.preimage (continuous_stereoToSphere (E := E)).measurable).prod MeasurableSet.univ
  have hval := congrArg (fun m : Measure (E × Pminus) ↦
    m ((stereoToSphere (E := E) ⁻¹' B) ×ˢ Set.univ)) hbruhat
  rw [Measure.map_apply bruhatHomeomorph.symm.continuous.measurable hprod_meas,
    smul_apply, smul_eq_mul, Measure.prod_prod] at hval
  have hpre_symm : bruhatHomeomorph.symm ⁻¹' ((stereoToSphere (E := E) ⁻¹' B) ×ˢ Set.univ) =
      {g : bruhatOpenSet E | g.1.1 • sphereZero ∈ B} := by
    ext g; rw [mem_preimage, ← hpre_prod, mem_preimage, Homeomorph.apply_symm_apply]
  rw [hpre_symm] at hval
  have hμP_ne : μP Set.univ ≠ 0 := by
    let μM : Measure Mgrp := Measure.haarMeasure (boostCentralizerKPositiveCompacts (E := E))
    have _ : IsProbabilityMeasure μM := ⟨Measure.haarMeasure_self⟩
    change Measure.map lowerParabolicHomeomorph (volume.prod (volume.prod μM)) Set.univ ≠ 0
    rw [Measure.map_apply lowerParabolicHomeomorph.continuous.measurable MeasurableSet.univ,
      preimage_univ, ← Set.univ_prod_univ, Measure.prod_prod, ← Set.univ_prod_univ,
      Measure.prod_prod, measure_univ (μ := μM), mul_one]
    exact mul_ne_zero (isOpen_univ.measure_pos volume ⟨0, trivial⟩).ne'
      (isOpen_univ.measure_pos volume ⟨0, trivial⟩).ne'
  rw [hval]
  exact ⟨fun h ↦ ((mul_eq_zero.mp h).resolve_left hc0 |> mul_eq_zero.mp).resolve_right hμP_ne,
    fun h ↦ by rw [h, zero_mul, mul_zero]⟩

/-- Smooth inversion `y ↦ (‖y‖ ^ 2)⁻¹ • y` preserves Lebesgue null sets on `E \ {0}`. -/
private theorem volume_preimage_sphereInv_eq_zero_iff
    [MeasurableSpace E] [BorelSpace E] (hdim : 1 ≤ Module.finrank ℝ E)
    {A : Set E} (hA : MeasurableSet A) :
    volume {y : E | y ≠ 0 ∧ (‖y‖ ^ 2)⁻¹ • y ∈ A} = 0 ↔ volume A = 0 := by
  let invE : E → E := fun y ↦ (‖y‖ ^ 2)⁻¹ • y
  have hinv_invol : ∀ {y : E}, y ≠ 0 → invE (invE y) = y := fun {y} hy ↦ by
    have hny : ‖y‖ ≠ 0 := norm_ne_zero_iff.mpr hy
    have hny2 : ‖y‖ ^ 2 ≠ 0 := pow_ne_zero 2 hny
    have hnorm : ‖invE y‖ ^ 2 = (‖y‖ ^ 2)⁻¹ := by
      simp only [invE, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_nonneg (sq_nonneg ‖y‖),
        mul_pow, inv_pow]; field_simp [hny]
    simp only [invE, hnorm, inv_inv, smul_smul]
    rw [mul_inv_cancel₀ hny2, one_smul]
  have hinv_ne : ∀ {y : E}, y ≠ 0 → invE y ≠ 0 := fun {y} hy h0 ↦ by
    have := hinv_invol hy; rw [h0] at this; simp [invE] at this; exact hy this.symm
  have hinv_diff : ∀ y : E, y ≠ 0 → DifferentiableAt ℝ invE y := fun y hy ↦ by
    have hny2 : ‖y‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hy)
    have hnorm_sq : DifferentiableAt ℝ (fun z : E ↦ ‖z‖ ^ 2) y := by
      have hfn : (fun z : E ↦ ‖z‖ ^ 2) = fun z : E ↦ ⟪z, z⟫ :=
        funext fun z ↦ (real_inner_self_eq_norm_sq z).symm
      rw [hfn]
      exact DifferentiableAt.inner ℝ differentiableAt_id differentiableAt_id
    exact (hnorm_sq.inv hny2).smul differentiableAt_id
  have hvol0 : volume ({0} : Set E) = 0 := by
    have _ : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
    exact measure_singleton 0
  have hinv_meas : Measurable invE := ((continuous_norm.pow 2).measurable.inv).smul measurable_id
  have hdir : ∀ {T : Set E}, MeasurableSet T → T ⊆ ({0} : Set E)ᶜ → volume T = 0 →
      volume (invE '' T) = 0 := fun {T} hT hT0 hT_vol ↦ by
    have hinj : InjOn invE T := fun x hx y hy hxy ↦ by
      rw [← hinv_invol (hT0 hx), ← hinv_invol (hT0 hy), hxy]
    have hderiv : ∀ x ∈ T, HasFDerivWithinAt invE (fderiv ℝ invE x) T x := fun x hx ↦
      (hinv_diff x (hT0 hx)).hasFDerivAt.hasFDerivWithinAt
    have hvol_img : volume (invE '' T) =
        ∫⁻ x in T, ENNReal.ofReal |(fderiv ℝ invE x).det| ∂volume := by
      have h1 := lintegral_image_eq_lintegral_abs_det_fderiv_mul (volume : Measure E) hT hderiv hinj
        (fun _ ↦ (1 : ℝ≥0∞))
      simpa using h1
    rw [hvol_img, Measure.restrict_eq_zero.mpr hT_vol, lintegral_zero_measure]
  have hS_eq : {y : E | y ≠ 0 ∧ invE y ∈ A} = invE '' (A \ {0}) := by
    ext y
    exact ⟨fun ⟨hy0, hyA⟩ ↦ ⟨invE y, ⟨hyA, hinv_ne hy0⟩, hinv_invol hy0⟩,
      fun ⟨x, ⟨hxA, hx0⟩, hxy⟩ ↦ hxy ▸ ⟨hinv_ne hx0, by simpa [hinv_invol hx0] using hxA⟩⟩
  have hA_eq : A \ {0} = invE '' {y : E | y ≠ 0 ∧ invE y ∈ A} := by
    ext x
    exact ⟨fun ⟨hxA, hx0⟩ ↦ ⟨invE x, ⟨hinv_ne hx0, by simpa [hinv_invol hx0] using hxA⟩,
        hinv_invol hx0⟩,
      fun ⟨y, ⟨hy0, hyA⟩, hyx⟩ ↦ hyx ▸ ⟨hyA, hinv_ne hy0⟩⟩
  have hpre_meas : MeasurableSet {y : E | y ≠ 0 ∧ invE y ∈ A} :=
    (measurableSet_singleton 0).compl.inter (hA.preimage hinv_meas)
  constructor
  · intro h0
    have hdiff0 : volume (A \ {0}) = 0 := by
      rw [hA_eq]; exact hdir hpre_meas (fun _ hy ↦ hy.1) h0
    have hsub : A ⊆ (A \ {0}) ∪ {0} := fun x hx ↦ by
      by_cases hx0 : x = 0
      · exact Or.inr hx0
      · exact Or.inl ⟨hx, hx0⟩
    exact measure_mono_null hsub (measure_union_null hdiff0 hvol0)
  · intro h0
    rw [hS_eq]
    exact hdir (hA.diff (measurableSet_singleton 0)) (fun _ hx ↦ hx.2)
      (measure_mono_null sdiff_subset h0)

/-- **Product null-set equivalence**: `(sphereMeasure × sphereMeasure) B = 0 ↔
specialLorentzHaarMeasure {g | (g • sphereInfinity, g • sphereZero) ∈ B} = 0`. -/
theorem sphereMeasure_prod_eq_zero_iff_haar_preimage_pair
    [MeasurableSpace (UpperHalfSpace E)] [BorelSpace (UpperHalfSpace E)]
    [MeasurableSpace E] [BorelSpace E] [MeasurableSpace G] [BorelSpace G]
    [MeasurableSpace S] [BorelSpace S]
    (hdim : 1 ≤ Module.finrank ℝ E) {B : Set (S × S)} (hB : MeasurableSet B) :
    (sphereMeasure E).prod (sphereMeasure E) B = 0 ↔
      specialLorentzHaarMeasure (E' := E)
        {g : G | (g.1 • sphereInfinity, g.1 • sphereZero) ∈ B} = 0 := by
  let μG := specialLorentzHaarMeasure (E' := E)
  let μP := lowerParabolicRightHaar E
  let μM : Measure Mgrp := Measure.haarMeasure (boostCentralizerKPositiveCompacts (E := E))
  have _ : IsProbabilityMeasure μM := ⟨Measure.haarMeasure_self⟩
  let st : E × E → S × S := Prod.map stereoToSphere stereoToSphere
  have hst_cont : Continuous st :=
    (continuous_stereoToSphere (E := E)).prodMap (continuous_stereoToSphere (E := E))
  have hstep1 : (sphereMeasure E).prod (sphereMeasure E) B = 0 ↔
      (volume.prod volume) (st ⁻¹' B) = 0 := by
    rw [Measure.prod_apply hB, Measure.prod_apply (hB.preimage hst_cont.measurable),
      lintegral_eq_zero_iff (measurable_measure_prodMk_left hB),
      lintegral_eq_zero_iff (measurable_measure_prodMk_left (hB.preimage hst_cont.measurable))]
    have hslice : ∀ θ : S, sphereMeasure E (Prod.mk θ ⁻¹' B) = 0 ↔
        volume (stereoToSphere (E := E) ⁻¹' (Prod.mk θ ⁻¹' B)) = 0 := fun θ ↦
      sphereMeasure_eq_zero_iff_volume_preimage_stereoToSphere hdim
        (hB.preimage measurable_prodMk_left)
    have hset_meas : MeasurableSet {θ : S | sphereMeasure E (Prod.mk θ ⁻¹' B) ≠ 0} :=
      (measurableSet_singleton 0).compl.preimage (measurable_measure_prodMk_left hB)
    have hpre_eq : stereoToSphere (E := E) ⁻¹' {θ : S | sphereMeasure E (Prod.mk θ ⁻¹' B) ≠ 0} =
        {x : E | volume (Prod.mk x ⁻¹' (st ⁻¹' B)) ≠ 0} := by
      ext x; simp only [mem_preimage, mem_ofPred_eq, ne_eq, hslice (stereoToSphere x)]; rfl
    change (∀ᵐ θ ∂sphereMeasure E, sphereMeasure E (Prod.mk θ ⁻¹' B) = 0) ↔
      ∀ᵐ x ∂(volume : Measure E), volume (Prod.mk x ⁻¹' (st ⁻¹' B)) = 0
    rw [ae_iff, ae_iff, ← hpre_eq]
    exact sphereMeasure_eq_zero_iff_volume_preimage_stereoToSphere hdim hset_meas
  have hcompl0 : μG (bruhatOpenSet E)ᶜ = 0 := by
    have heq : (bruhatOpenSet E)ᶜ = {g : G | g.1 • sphereZero ∈ ({sphereInfinity} : Set S)} := by
      ext g; simp [bruhatOpenSet]
    rw [heq, ← sphereMeasure_eq_zero_iff_haar_preimage_sphereZero hdim (measurableSet_singleton _)]
    exact sphereMeasure_singleton hdim sphereInfinity
  obtain ⟨c, hc0, _, hbruhat⟩ := map_bruhatHomeomorph_symm_haar (E := E) hdim
  let π₂ : G → S × S := fun g ↦ (g.1 • sphereInfinity, g.1 • sphereZero)
  have hπ₂_cont : Continuous π₂ :=
    (continuous_smul.comp (continuous_subtype_val.prodMk continuous_const)).prodMk
      (continuous_smul.comp (continuous_subtype_val.prodMk continuous_const))
  have hU_eq : μG (π₂ ⁻¹' B) =
      (Measure.comap (Subtype.val : bruhatOpenSet E → G) μG) (Subtype.val ⁻¹' (π₂ ⁻¹' B)) := by
    have hEmb := (isOpen_bruhatOpenSet (E := E)).isOpenEmbedding_subtypeVal.measurableEmbedding
    have hmeas_sub : MeasurableSet
        ((Subtype.val : bruhatOpenSet E → G) ⁻¹' (π₂ ⁻¹' B)) :=
      (hB.preimage hπ₂_cont.measurable).preimage
        (continuous_subtype_val : Continuous (Subtype.val : bruhatOpenSet E → G)).measurable
    rw [Measure.comap_apply _ Subtype.val_injective (fun _ hs ↦ hEmb.measurableSet_image.mpr hs)
      μG hmeas_sub]
    have himg : Subtype.val '' ((Subtype.val : bruhatOpenSet E → G) ⁻¹' (π₂ ⁻¹' B)) =
        π₂ ⁻¹' B ∩ bruhatOpenSet E := by
      ext g
      exact ⟨fun ⟨⟨_, hg⟩, hmem, heq⟩ ↦ heq ▸ ⟨hmem, hg⟩, fun ⟨hmem, hg⟩ ↦ ⟨⟨g, hg⟩, hmem, rfl⟩⟩
    rw [himg]
    have hdiff : μG (π₂ ⁻¹' B \ bruhatOpenSet E) = 0 := measure_mono_null (fun _ hg ↦ hg.2) hcompl0
    have hsplit := measure_inter_add_sdiff (π₂ ⁻¹' B) (isOpen_bruhatOpenSet (E := E)).measurableSet
      (μ := μG)
    rw [hdiff, add_zero] at hsplit
    exact hsplit.symm
  let φ : E × (E × ℝ × Mgrp) → bruhatOpenSet E :=
    fun q ↦ bruhatHomeomorph (q.1, lowerParabolicHomeomorph q.2)
  let μ4 : Measure (E × (E × ℝ × Mgrp)) := volume.prod (volume.prod (volume.prod μM))
  have hφ_meas_eq : Measure.comap (Subtype.val : bruhatOpenSet E → G) μG
        (Subtype.val ⁻¹' (π₂ ⁻¹' B)) =
      c * μ4 (φ ⁻¹' (Subtype.val ⁻¹' (π₂ ⁻¹' B))) := by
    have hpre_meas : MeasurableSet (bruhatHomeomorph (E := E) ⁻¹' (Subtype.val ⁻¹' (π₂ ⁻¹' B))) :=
      (hB.preimage hπ₂_cont.measurable).preimage
        (continuous_subtype_val.comp bruhatHomeomorph.continuous).measurable
    have hval := congrArg (fun m : Measure (E × Pminus) ↦
      m (bruhatHomeomorph (E := E) ⁻¹' (Subtype.val ⁻¹' (π₂ ⁻¹' B)))) hbruhat
    rw [Measure.map_apply bruhatHomeomorph.symm.continuous.measurable hpre_meas,
      smul_apply, smul_eq_mul] at hval
    have hpre_symm : bruhatHomeomorph.symm ⁻¹' (bruhatHomeomorph (E := E) ⁻¹'
        (Subtype.val ⁻¹' (π₂ ⁻¹' B))) = Subtype.val ⁻¹' (π₂ ⁻¹' B) := by ext g; simp
    rw [hpre_symm] at hval
    rw [hval]
    congr 1
    have hmap_prod : (volume : Measure E).prod μP =
        Measure.map (Prod.map id lowerParabolicHomeomorph) μ4 := by
      dsimp only [μP, lowerParabolicRightHaar, μ4]
      have h1 := Measure.map_prod_map (volume : Measure E)
        (volume.prod (volume.prod μM)) measurable_id
        lowerParabolicHomeomorph.continuous.measurable
      rw [Measure.map_id] at h1
      exact h1
    rw [hmap_prod, Measure.map_apply
      (measurable_id.prodMap lowerParabolicHomeomorph.continuous.measurable) hpre_meas]
    rfl
  have hφ_eval : ∀ (x y : E) (t : ℝ) (m : Mgrp), y ≠ 0 →
      π₂ (φ (x, y, t, m)).1 =
        (stereoToSphere (x + (‖y‖ ^ 2)⁻¹ • y), stereoToSphere x) := fun x y t m hy ↦ by
    obtain ⟨A, hA⟩ := exists_linearIsometryEquiv_of_mem_boostCentralizerK m
    have hm_inf : m.1.1 • (sphereInfinity (E := E)) = sphereInfinity := by
      rw [hA]; exact lorentzSimilarity_smul_sphereInfinity _ _ _ _
    have hp_inf : (lowerParabolicHomeomorph (y, t, m)).1.1 • (sphereInfinity (E := E)) =
        stereoToSphere ((‖y‖ ^ 2)⁻¹ • y) := by
      change (lorentzLowerHorocycle y * lorentzBoost t * m.1.1) • (sphereInfinity (E := E)) = _
      rw [mul_smul, mul_smul, hm_inf, lorentzBoost_eq_similarity,
        lorentzSimilarity_smul_sphereInfinity]
      change (lorentzUnitInversion * lorentzUpperHorocycle y * lorentzUnitInversion) •
        (sphereInfinity (E := E)) = _
      rw [mul_smul, mul_smul, lorentzUnitInversion_smul_sphereInfinity,
        lorentzUpperHorocycle_eq_similarity, ← stereoToSphere_zero,
        lorentzSimilarity_smul_stereoToSphere]
      simp [lorentzUnitInversion_smul_stereoToSphere hy]
    refine Prod.ext ?_ ?_
    · change (lorentzUpperHorocycle x * (lowerParabolicHomeomorph (y, t, m)).1.1) •
        (sphereInfinity (E := E)) = stereoToSphere (x + (‖y‖ ^ 2)⁻¹ • y)
      rw [mul_smul, hp_inf, lorentzUpperHorocycle_eq_similarity,
        lorentzSimilarity_smul_stereoToSphere]
      simp [add_comm]
    · change (lorentzUpperHorocycle x * (lowerParabolicHomeomorph (y, t, m)).1.1) •
        (sphereZero (E := E)) = stereoToSphere x
      rw [mul_smul, (lowerParabolicHomeomorph (y, t, m)).2, lorentzUpperHorocycle_eq_similarity,
        ← stereoToSphere_zero, lorentzSimilarity_smul_stereoToSphere]; simp
  let A_E : Set (E × E) := {p : E × E | p.2 ≠ 0 ∧ (p.1 + (‖p.2‖ ^ 2)⁻¹ • p.2, p.1) ∈ st ⁻¹' B}
  have hA_E_meas : MeasurableSet A_E := by
    have hinv_meas : Measurable (fun y : E ↦ (‖y‖ ^ 2)⁻¹ • y) :=
      ((continuous_norm.pow 2).measurable.inv).smul measurable_id
    exact ((measurableSet_singleton 0).compl.preimage measurable_snd).inter
      ((hB.preimage hst_cont.measurable).preimage
        ((measurable_fst.add (hinv_meas.comp measurable_snd)).prodMk measurable_fst))
  have hvol0 : (volume : Measure E) {0} = 0 := by
    have _ : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
    exact measure_singleton 0
  have hstep2 : μ4 (φ ⁻¹' (Subtype.val ⁻¹' (π₂ ⁻¹' B))) = 0 ↔ (volume.prod volume) A_E = 0 := by
    let Z : Set (E × (E × ℝ × Mgrp)) := {q | q.2.1 = 0}
    have hZ0 : μ4 Z = 0 := by
      have hZ_eq : Z = Set.univ ×ˢ (({0} : Set E) ×ˢ (Set.univ : Set (ℝ × Mgrp))) := by
        ext ⟨x, y, t, m⟩; simp [Z]
      rw [hZ_eq, Measure.prod_prod, Measure.prod_prod, hvol0, zero_mul, mul_zero]
    let A_full : Set (E × (E × ℝ × Mgrp)) := {q | (q.1, q.2.1) ∈ A_E}
    have hsymm_sub : symmDiff (φ ⁻¹' (Subtype.val ⁻¹' (π₂ ⁻¹' B))) A_full ⊆ Z := by
      rintro ⟨x, y, t, m⟩ hq
      by_contra hy0
      have hy : y ≠ 0 := hy0
      have hmem : (x, y, t, m) ∈ φ ⁻¹' (Subtype.val ⁻¹' (π₂ ⁻¹' B)) ↔ (x, y, t, m) ∈ A_full := by
        simp only [mem_preimage, A_full, mem_ofPred_eq, A_E, st, Prod.map_apply]
        rw [hφ_eval x y t m hy]
        exact ⟨fun h ↦ ⟨hy, h⟩, fun h ↦ h.2⟩
      rcases hq with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact h2 (hmem.mp h1)
      · exact h2 (hmem.mpr h1)
    have hae_eq : (φ ⁻¹' (Subtype.val ⁻¹' (π₂ ⁻¹' B))) =ᵐ[μ4] A_full :=
      MeasureTheory.ae_eq_set.mpr
        ⟨measure_mono_null (Set.subset_union_left.trans hsymm_sub) hZ0,
          measure_mono_null (Set.subset_union_right.trans hsymm_sub) hZ0⟩
    rw [measure_congr hae_eq]
    have hA_full_meas : MeasurableSet A_full :=
      hA_E_meas.preimage (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
    let assoc : (E × E) × (ℝ × Mgrp) ≃ᵐ E × (E × ℝ × Mgrp) := MeasurableEquiv.prodAssoc
    have hmp_assoc : MeasurePreserving assoc ((volume.prod volume).prod (volume.prod μM)) μ4 :=
      MeasureTheory.measurePreserving_prodAssoc volume volume (volume.prod μM)
    rw [← hmp_assoc.measure_preimage hA_full_meas.nullMeasurableSet]
    have hpre_assoc : assoc ⁻¹' A_full = A_E ×ˢ Set.univ := by
      ext ⟨⟨x, y⟩, ⟨t, m⟩⟩
      simp [assoc, A_full, MeasurableEquiv.prodAssoc]
    rw [hpre_assoc, Measure.prod_prod, ← Set.univ_prod_univ,
      Measure.prod_prod, measure_univ (μ := μM), mul_one, mul_eq_zero]
    simp
  have hstep3 : (volume.prod volume) A_E = 0 ↔ (volume.prod volume) (st ⁻¹' B) = 0 := by
    rw [Measure.prod_apply hA_E_meas,
      lintegral_eq_zero_iff (measurable_measure_prodMk_left hA_E_meas)]
    have hslice : ∀ x : E, volume (Prod.mk x ⁻¹' A_E) = 0 ↔
        volume (Prod.mk x ⁻¹' (Prod.swap ⁻¹' (st ⁻¹' B))) = 0 := fun x ↦ by
      have hpre1 : Prod.mk x ⁻¹' A_E =
          {y : E | y ≠ 0 ∧ (‖y‖ ^ 2)⁻¹ • y ∈
            (x + ·) ⁻¹' (Prod.mk x ⁻¹' (Prod.swap ⁻¹' (st ⁻¹' B)))} := by
        ext y; simp [A_E]
      rw [hpre1, volume_preimage_sphereInv_eq_zero_iff hdim
        ((((hB.preimage hst_cont.measurable).preimage measurable_swap).preimage
          measurable_prodMk_left).preimage (measurable_const_add x)),
        measure_preimage_add]
    have hae_iff : (∀ᵐ x ∂(volume : Measure E), volume (Prod.mk x ⁻¹' A_E) = 0) ↔
        ∀ᵐ x ∂(volume : Measure E), volume (Prod.mk x ⁻¹' (Prod.swap ⁻¹' (st ⁻¹' B))) = 0 :=
      Filter.eventually_congr (Filter.Eventually.of_forall hslice)
    change (∀ᵐ x ∂(volume : Measure E), volume (Prod.mk x ⁻¹' A_E) = 0) ↔ _
    rw [hae_iff]
    change ((fun x ↦ volume (Prod.mk x ⁻¹' (Prod.swap ⁻¹' (st ⁻¹' B)))) =ᵐ[volume] 0) ↔ _
    rw [← lintegral_eq_zero_iff (measurable_measure_prodMk_left
        ((hB.preimage hst_cont.measurable).preimage measurable_swap)),
      ← Measure.prod_apply ((hB.preimage hst_cont.measurable).preimage measurable_swap),
      (Measure.measurePreserving_swap (μ := (volume : Measure E))
        (ν := (volume : Measure E))).measure_preimage
        (hB.preimage hst_cont.measurable).nullMeasurableSet]
  rw [hstep1, ← hstep3, ← hstep2]
  change μ4 (φ ⁻¹' (Subtype.val ⁻¹' (π₂ ⁻¹' B))) = 0 ↔ μG (π₂ ⁻¹' B) = 0
  rw [hU_eq, hφ_meas_eq, mul_eq_zero]
  simp [hc0]

end Bruhat

end TauCeti
