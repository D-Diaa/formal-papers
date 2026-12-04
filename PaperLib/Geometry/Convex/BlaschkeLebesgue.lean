module

public import PaperLib.Geometry.Convex.MixedVolume.Properties
public import PaperLib.Geometry.Convex.PlanarSupport
public import PaperLib.Geometry.Convex.PolarSection
public import PaperLib.Geometry.Convex.SupportFunction
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

import PaperLib.Geometry.Convex.MixedVolume.AleksandrovFenchelBase
import PaperLib.Geometry.Euclidean.SquareDiskArea.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Order.IntermediateValue

/-!
# The Blaschke–Lebesgue Theorem and the Reuleaux Triangle

This module proves the planar **Blaschke–Lebesgue Theorem**, the sharp constant-width area upper
bound $(\pi / 4) w^2$, and constructs the **Reuleaux triangle** attaining $\frac{\pi - \sqrt{3}}{2}
w^2$, under standard Lean axioms via Chakerian's mixed-volume proof (1966).

## Main declarations

- `ConvexBody.add_neg_eq_closedBall_of_hasConstantWidth`, `ConvexBody.volumeReal_add_fin_two`,
  `ConvexBody.chakerian_area_identity`,
  `ConvexBody.volumeReal_le_pi_div_four_mul_sq_of_hasConstantWidth`: difference body, Chakerian's
  identity, and the upper bound $(\pi / 4) w^2$.
- `ConvexBody.regularHexagon`, `ConvexBody.neg_regularHexagon`,
  `ConvexBody.volumeReal_regularHexagon`,
  `ConvexBody.exists_vadd_le_regularHexagon_of_hasConstantWidth`,
  `ConvexBody.blaschke_lebesgue_area`, `ConvexBody.volumeReal_mem_Icc_of_hasConstantWidth`:
  regular hexagon circumscription and the Blaschke–Lebesgue lower bound.
- `ConvexBody.reuleauxVertex`, `ConvexBody.reuleauxTriangle`,
  `ConvexBody.hasConstantWidth_reuleauxTriangle`, `ConvexBody.volumeReal_reuleauxTriangle`,
  `ConvexBody.volumeReal_closedBall_half_eq_pi_div_four_mul_sq`,
  `ConvexBody.exists_hasConstantWidth_volumeReal_eq_blaschke_lebesgue`,
  `ConvexBody.exists_hasConstantWidth_volumeReal_eq_pi_div_four`: Reuleaux triangle and sharpness.
-/

public section
noncomputable section

open MeasureTheory Metric Real Set EuclideanGeometry intervalIntegral
open scoped Pointwise RealInnerProductSpace

namespace ConvexBody

local notation "E2" => EuclideanSpace ℝ (Fin 2)

/-! ### Private planar geometry and Fubini helpers -/

private lemma inner_fin_two (x y : E2) : ⟪x, y⟫ = x 0 * y 0 + x 1 * y 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]; simp only [RCLike.inner_apply, conj_trivial]; ring

private lemma norm_sq_fin_two (x : E2) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_fin_two]; ring

private lemma hasConstantWidth_nonneg_fin_two {K : ConvexBody E2} {w : ℝ}
    (hK : K.HasConstantWidth w) : 0 ≤ w := by
  rw [← (hasConstantWidth_iff.mp hK) (InnerProductSpace.toDual ℝ E2 (planarUnitVec 0))
    (by rw [LinearIsometryEquiv.norm_map, norm_planarUnitVec])]
  exact K.width_nonneg _

private lemma volumeReal_neg_body (K : ConvexBody E2) :
    volume.real ((-K : ConvexBody E2) : Set E2) = volume.real (K : Set E2) := by
  rw [coe_neg, Measure.real, Measure.real, Measure.measure_neg]

private lemma planarUnitVec_add_pi (α : ℝ) : planarUnitVec (α + π) = -planarUnitVec α := by
  ext i; fin_cases i <;> simp [cos_add_pi, sin_add_pi]

private def planarRot (θ : ℝ) : E2 ≃ₗᵢ[ℝ] E2 where
  toFun x := planarPoint (x 0 * cos θ - x 1 * sin θ) (x 0 * sin θ + x 1 * cos θ)
  invFun x := planarPoint (x 0 * cos θ + x 1 * sin θ) (-(x 0 * sin θ) + x 1 * cos θ)
  map_add' _ _ := by ext i; fin_cases i <;> simp <;> ring
  map_smul' _ _ := by ext i; fin_cases i <;> simp <;> ring
  left_inv x := by
    ext i; fin_cases i <;> simp
    · linear_combination x 0 * cos_sq_add_sin_sq θ
    · linear_combination x 1 * cos_sq_add_sin_sq θ
  right_inv x := by
    ext i; fin_cases i <;> simp
    · linear_combination x 0 * cos_sq_add_sin_sq θ
    · linear_combination x 1 * cos_sq_add_sin_sq θ
  norm_map' x := by
    let y := planarPoint (x 0 * cos θ - x 1 * sin θ) (x 0 * sin θ + x 1 * cos θ)
    change ‖y‖ = ‖x‖
    have hsq : ‖y‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [norm_sq_fin_two, norm_sq_fin_two]; simp only [y, planarPoint_apply_zero,
        planarPoint_apply_one]
      linear_combination (x 0 ^ 2 + x 1 ^ 2) * cos_sq_add_sin_sq θ
    nlinarith [norm_nonneg x, norm_nonneg y]

private lemma planarRot_planarUnitVec (θ α : ℝ) :
    planarRot θ (planarUnitVec α) = planarUnitVec (θ + α) := by
  ext i; fin_cases i <;> simp [planarRot, cos_add, sin_add] <;> ring

private lemma integral_even_neg_self {φ : ℝ → ℝ} (hφ : Continuous φ) (he : ∀ x, φ (-x) = φ x)
    (c : ℝ) : ∫ x in (-c)..c, φ x = 2 * ∫ x in (0 : ℝ)..c, φ x := by
  rw [← integral_add_adjacent_intervals (b := 0)
    (hφ.intervalIntegrable (μ := volume) _ _) (hφ.intervalIntegrable (μ := volume) _ _)]
  have h := integral_comp_neg (a := (0 : ℝ)) (b := c) φ
  simp only [neg_zero, he] at h; linarith

private lemma volume_real_region_between {a b : ℝ} (hab : a ≤ b) {f g : ℝ → ℝ} (hf : Continuous f)
    (hg : Continuous g) (hfg : ∀ x ∈ Icc a b, f x ≤ g x) :
    volume.real {p : E2 | p 0 ∈ Icc a b ∧ p 1 ∈ Icc (f (p 0)) (g (p 0))} =
      ∫ x in a..b, (g x - f x) := by
  let T : Set (ℝ × ℝ) := {q | q.1 ∈ Icc a b ∧ q.2 ∈ Icc (f q.1) (g q.1)}
  have hmeas : MeasurableSet T := by
    rw [show T = {q : ℝ × ℝ | q.1 ∈ Icc a b} ∩
        ({q : ℝ × ℝ | f q.1 ≤ q.2} ∩ {q : ℝ × ℝ | q.2 ≤ g q.1}) by ext q; simp [T, and_assoc]]
    exact ((isClosed_Icc.preimage continuous_fst).inter
      ((isClosed_le (hf.comp continuous_fst) continuous_snd).inter
        (isClosed_le continuous_snd (hg.comp continuous_fst)))).measurableSet
  have hvol : volume {p : E2 | p 0 ∈ Icc a b ∧ p 1 ∈ Icc (f (p 0)) (g (p 0))} =
      ∫⁻ x in Icc a b, ENNReal.ofReal (g x - f x) := by
    rw [show {p : E2 | p 0 ∈ Icc a b ∧ p 1 ∈ Icc (f (p 0)) (g (p 0))} = planarMeasurableEquiv ⁻¹' T
          by ext p; simp [T, planarMeasurableEquiv_apply],
      volume_preserving_planarMeasurableEquiv.measure_preimage hmeas.nullMeasurableSet,
      Measure.prod_apply hmeas, ← lintegral_indicator measurableSet_Icc]
    refine lintegral_congr fun x ↦ ?_
    by_cases hx : x ∈ Icc a b
    · rw [show Prod.mk x ⁻¹' T = Icc (f x) (g x) by
        ext y; simp only [mem_preimage, mem_ofPred_eq, T, hx, true_and],
        Real.volume_Icc, indicator_of_mem hx]
    · rw [show Prod.mk x ⁻¹' T = ∅ by
        ext y; simp only [mem_preimage, mem_ofPred_eq, T, hx, false_and, mem_empty_iff_false],
        measure_empty, indicator_of_notMem hx]
  have hint : IntegrableOn (fun x ↦ g x - f x) (Icc a b) volume :=
    (hg.sub hf).continuousOn.integrableOn_compact isCompact_Icc
  have hnn : 0 ≤ᵐ[volume.restrict (Icc a b)] fun x ↦ g x - f x := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx; exact sub_nonneg.mpr (hfg x hx)
  rw [Measure.real, hvol, ← ofReal_integral_eq_lintegral_ofReal hint hnn,
    ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Icc fun x hx ↦
      sub_nonneg.mpr (hfg x hx)),
    MeasureTheory.integral_Icc_eq_integral_Ioc, ← integral_of_le hab]

/-! ### Minkowski difference identity and planar area upper bound -/

/-- In any finite-dimensional real normed space, a convex body $K$ of constant width $w \ge 0$
satisfies the Minkowski difference identity $K + (-K) = \overline{B}(0, w)$. -/
theorem add_neg_eq_closedBall_of_hasConstantWidth {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [FiniteDimensional ℝ V] {K : ConvexBody V} {w : ℝ}
    (hK : K.HasConstantWidth w) (hw : 0 ≤ w) : K + (-K) = closedBall (0 : V) _ hw := by
  refine eq_iff_supportFun_eq.mpr (funext fun f ↦ ?_)
  rw [supportFun_add, neg_eq_neg_one_smul, supportFun_smul, neg_one_smul, ← width_def,
    supportFun_closedBall, map_zero, zero_add]
  by_cases hf : f = 0
  · subst hf; simp
  have hpos : 0 < ‖f‖ := norm_pos_iff.mpr hf
  set g : StrongDual ℝ V := ‖f‖⁻¹ • f
  have hg : ‖g‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ hpos.ne']
  rw [show K.width f = ‖f‖ * K.width g by
      conv_lhs => rw [show f = ‖f‖ • g by simp [g, smul_smul, mul_inv_cancel₀ hpos.ne'],
        width_def, ← smul_neg]
      rw [K.supportFun_smul_of_nonneg g hpos.le, K.supportFun_smul_of_nonneg (-g) hpos.le,
        ← mul_add, ← width_def],
    (hasConstantWidth_iff.mp hK) g hg, mul_comm]

private lemma innerSupportFun_add_neg_of_hasConstantWidth {K : ConvexBody E2} {w : ℝ}
    (hK : K.HasConstantWidth w) (u : E2) :
    K.innerSupportFun u + K.innerSupportFun (-u) = w * ‖u‖ := by
  have h := congrArg (fun B : ConvexBody E2 ↦ B.supportFun (InnerProductSpace.toDual ℝ E2 u))
    (add_neg_eq_closedBall_of_hasConstantWidth hK (hasConstantWidth_nonneg_fin_two hK))
  rwa [supportFun_add, neg_eq_neg_one_smul, supportFun_smul, neg_one_smul, supportFun_closedBall,
    map_zero, zero_add, LinearIsometryEquiv.norm_map, ← map_neg,
    ← innerSupportFun_eq_supportFun_toDual, ← innerSupportFun_eq_supportFun_toDual] at h

/-- Planar Minkowski sum area expansion:
$\mathrm{Area}(K + L) = \mathrm{Area}(K) + 2\,W_0(K, L) + \mathrm{Area}(L)$. -/
theorem volumeReal_add_fin_two (K L : ConvexBody E2) :
    volume.real ((K + L : ConvexBody E2) : Set E2) =
      volume.real (K : Set E2) + 2 * mixedQuermassintegral 0 K L + volume.real (L : Set E2) := by
  have hcomm (A B : ConvexBody E2) : mixedQuermassintegral 0 A B = mixedQuermassintegral 0 B A := by
    rw [mixedQuermassintegral_def, mixedQuermassintegral_def,
      ← mixedVolume_comp_perm _ (Equiv.swap (0 : Fin 2) 1)]
    congr 1; funext r; fin_cases r <;> rfl
  have hdiag (A : ConvexBody E2) : mixedQuermassintegral 0 A A = volume.real (A : Set E2) := by
    rw [mixedQuermassintegral_self, quermassintegralMixed_zero (by omega)]
  rw [← hdiag (K + L), mixedQuermassintegral_add_right (by omega), hcomm (K + L) K,
    hcomm (K + L) L, mixedQuermassintegral_add_right (by omega),
    mixedQuermassintegral_add_right (by omega), hdiag, hdiag, hcomm L K]; ring

/-- **Chakerian's planar constant-width area identity**: if $K \subset \mathbb{R}^2$ has constant
width $w$, then $2\,\mathrm{Area}(K) + 2\,W_0(K, -K) = \pi w^2$. -/
theorem chakerian_area_identity {K : ConvexBody E2} {w : ℝ} (hK : K.HasConstantWidth w) :
    2 * volume.real (K : Set E2) + 2 * mixedQuermassintegral 0 K (-K) = π * w ^ 2 := by
  have hw := hasConstantWidth_nonneg_fin_two hK
  have hvol := volumeReal_add_fin_two K (-K)
  rw [add_neg_eq_closedBall_of_hasConstantWidth hK hw, coe_closedBall,
    volume_real_closedBall_fin_two 0 hw, volumeReal_neg_body] at hvol; linarith

/-- **Planar constant-width area upper bound**: every convex body $K \subset \mathbb{R}^2$ of
constant width $w$ satisfies $\mathrm{Area}(K) \le (\pi / 4) w^2$. -/
theorem volumeReal_le_pi_div_four_mul_sq_of_hasConstantWidth {K : ConvexBody E2} {w : ℝ}
    (hK : K.HasConstantWidth w) : volume.real (K : Set E2) ≤ (π / 4) * w ^ 2 := by
  have hmink := mixedVolume_cons_sq_ge_mul (m := 0) K (-K) Fin.elim0
  have hcons (A B : ConvexBody E2) :
      mixedVolume (Fin.cons A (Fin.cons B (Fin.elim0 : Fin 0 → ConvexBody E2))) =
        mixedQuermassintegral 0 A B := by
    rw [mixedQuermassintegral_def]; congr 1; funext r; fin_cases r <;> rfl
  rw [hcons, hcons, hcons, mixedQuermassintegral_self, mixedQuermassintegral_self,
    quermassintegralMixed_zero (by omega), quermassintegralMixed_zero (by omega),
    volumeReal_neg_body, ← sq] at hmink
  have hle : volume.real (K : Set E2) ≤ mixedQuermassintegral 0 K (-K) := by
    nlinarith [MeasureTheory.measureReal_nonneg (μ := (volume : Measure E2)) (s := (K : Set E2)),
      mixedQuermassintegral_nonneg 0 K (-K)]
  linarith [chakerian_area_identity hK]

/-! ### Regular hexagon circumscription and the Blaschke–Lebesgue Theorem -/

private lemma planarUnitVec_fin_six_zero (x : E2) (r : ℝ) :
    (∀ k : Fin 6, ⟪x, planarUnitVec ((k : ℝ) * π / 3)⟫ ≤ r) ↔
      x 0 ∈ Icc (-r) r ∧ x 1 ∈ Icc (-(2 * r - |x 0|) / √3) ((2 * r - |x 0|) / √3) := by
  have hsq3 : 0 < √3 := Real.sqrt_pos.mpr (by norm_num)
  have hv (k : Fin 6) : ⟪x, planarUnitVec ((k : ℝ) * π / 3)⟫ = match k with
      | ⟨0, _⟩ => x 0 | ⟨1, _⟩ => x 0 / 2 + √3 / 2 * x 1
      | ⟨2, _⟩ => -(x 0 / 2) + √3 / 2 * x 1 | ⟨3, _⟩ => -x 0
      | ⟨4, _⟩ => -(x 0 / 2) - √3 / 2 * x 1 | ⟨5, _⟩ => x 0 / 2 - √3 / 2 * x 1 := by
    fin_cases k <;> rw [inner_fin_two, planarUnitVec_zero_coord, planarUnitVec_one_coord] <;>
      dsimp only [Fin.val_mk]
    · simp
    · simp [cos_pi_div_three, sin_pi_div_three]; ring
    · rw [show ((2 : ℕ) : ℝ) * π / 3 = π - π / 3 by push_cast; ring, cos_pi_sub, sin_pi_sub,
        cos_pi_div_three, sin_pi_div_three]; ring
    · rw [show ((3 : ℕ) : ℝ) * π / 3 = π by push_cast; ring, cos_pi, sin_pi]; ring
    · rw [show ((4 : ℕ) : ℝ) * π / 3 = π / 3 + π by push_cast; ring, cos_add_pi, sin_add_pi,
        cos_pi_div_three, sin_pi_div_three]; ring
    · rw [show ((5 : ℕ) : ℝ) * π / 3 = 2 * π - π / 3 by push_cast; ring, cos_two_pi_sub,
        sin_two_pi_sub, cos_pi_div_three, sin_pi_div_three]; ring
  constructor
  · intro hall
    have c (k : Fin 6) := hv k ▸ hall k
    refine ⟨⟨by linarith [c 3], c 0⟩, (div_le_iff₀ hsq3).mpr ?_, (le_div_iff₀ hsq3).mpr ?_⟩ <;>
      (rcases le_total 0 (x 0) with hx | hx <;>
        [rw [abs_of_nonneg hx]; rw [abs_of_nonpos hx]] <;> linarith [c 1, c 2, c 4, c 5])
  · rintro ⟨⟨hx0_lo, hx0_hi⟩, hx1_lo, hx1_hi⟩ k
    rw [div_le_iff₀ hsq3] at hx1_lo; rw [le_div_iff₀ hsq3] at hx1_hi
    rw [hv k]; fin_cases k <;> dsimp only <;> linarith [le_abs_self (x 0), neg_le_abs (x 0)]

private lemma regularHexagon_carrier_eq_image (θ r : ℝ) :
    {x : E2 | ∀ k : Fin 6, ⟪x, planarUnitVec (θ + (k : ℝ) * π / 3)⟫ ≤ r} =
      planarRot θ '' {x : E2 | ∀ k : Fin 6, ⟪x, planarUnitVec ((k : ℝ) * π / 3)⟫ ≤ r} := by
  ext y; simp only [mem_ofPred_eq, mem_image]
  refine ⟨fun hy ↦ ⟨(planarRot θ).symm y, fun k ↦ ?_, (planarRot θ).apply_symm_apply y⟩,
    fun ⟨x, hx, hxy⟩ k ↦ ?_⟩
  · have h := (planarRot θ).inner_map_map ((planarRot θ).symm y) (planarUnitVec ((k : ℝ) * π / 3))
    rw [(planarRot θ).apply_symm_apply, planarRot_planarUnitVec] at h; exact h ▸ hy k
  · rw [← hxy, ← planarRot_planarUnitVec, (planarRot θ).inner_map_map]; exact hx k

private lemma isCompact_regularHexagon_carrier (θ r : ℝ) :
    IsCompact {x : E2 | ∀ k : Fin 6, ⟪x, planarUnitVec (θ + (k : ℝ) * π / 3)⟫ ≤ r} := by
  rw [regularHexagon_carrier_eq_image]
  refine IsCompact.image (Metric.isCompact_of_isClosed_isBounded ?_
    ((isBounded_closedBall (x := (0 : E2)) (r := 3 * max r 0)).subset fun x hx ↦ ?_))
    (planarRot θ).continuous
  · rw [show {x : E2 | ∀ k : Fin 6, ⟪x, planarUnitVec ((k : ℝ) * π / 3)⟫ ≤ r} =
        ⋂ k : Fin 6, {x : E2 | ⟪x, planarUnitVec ((k : ℝ) * π / 3)⟫ ≤ r} by ext x; simp]
    exact isClosed_iInter fun _ ↦
      isClosed_le (continuous_id.inner continuous_const) continuous_const
  · dsimp only [mem_ofPred_eq] at hx; rw [planarUnitVec_fin_six_zero] at hx
    have hr : 0 ≤ r := by linarith [hx.1.1, hx.1.2]
    have h1 : |x 1| ≤ 2 * r := (abs_le.mpr ⟨by rw [← neg_div]; exact hx.2.1, hx.2.2⟩).trans
      ((div_le_iff₀ (by positivity : 0 < √3)).mpr
        (by nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), Real.sqrt_nonneg 3,
          abs_nonneg (x 0)]))
    rw [mem_closedBall_zero_iff, max_eq_left hr]
    nlinarith [norm_sq_fin_two x, norm_nonneg x, hx.1.1, hx.1.2, (abs_le.mp h1).1, (abs_le.mp h1).2]

/-- The origin-symmetric regular hexagon in $\mathbb{R}^2$ of inradius $r \ge 0$, rotated by angle
$\theta$, defined by the six half-planes $\langle x, e(\theta + k \pi / 3) \rangle \le r$. -/
def regularHexagon (θ r : ℝ) (hr : 0 ≤ r) : ConvexBody E2 where
  carrier := {x : E2 | ∀ k : Fin 6, ⟪x, planarUnitVec (θ + (k : ℝ) * π / 3)⟫ ≤ r}
  convex' := fun x hx y hy a b ha hb hab k ↦ by
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]; nlinarith [hx k, hy k]
  isCompact' := isCompact_regularHexagon_carrier θ r
  nonempty' := ⟨0, fun _ ↦ by simp [hr]⟩

@[simp, grind =] theorem coe_regularHexagon (θ r : ℝ) (hr : 0 ≤ r) :
    (regularHexagon θ r hr : Set E2) =
      {x : E2 | ∀ k : Fin 6, ⟪x, planarUnitVec (θ + (k : ℝ) * π / 3)⟫ ≤ r} := by rfl

@[simp, grind =] theorem mem_regularHexagon {θ r : ℝ} {hr : 0 ≤ r} {x : E2} :
    x ∈ regularHexagon θ r hr ↔
      ∀ k : Fin 6, ⟪x, planarUnitVec (θ + (k : ℝ) * π / 3)⟫ ≤ r := by rfl

/-- The regular hexagon `ConvexBody.regularHexagon θ r hr` is origin-symmetric. -/
@[simp, grind =] theorem neg_regularHexagon (θ r : ℝ) (hr : 0 ≤ r) :
    -regularHexagon θ r hr = regularHexagon θ r hr := by
  have hpair (k : Fin 6) : ∃ j : Fin 6,
      planarUnitVec (θ + (j : ℝ) * π / 3) = -planarUnitVec (θ + (k : ℝ) * π / 3) := by
    by_cases hk : k.1 < 3
    · refine ⟨⟨k.1 + 3, by omega⟩, ?_⟩; dsimp only [Fin.val_mk]
      rw [show θ + (↑(k.1 + 3) : ℝ) * π / 3 = (θ + (k : ℝ) * π / 3) + π by push_cast; ring,
        planarUnitVec_add_pi]
    · refine ⟨⟨k.1 - 3, by omega⟩, ?_⟩; dsimp only [Fin.val_mk]
      have hsub : (k : ℝ) = (↑(k.1 - 3) : ℝ) + 3 := by
        exact_mod_cast (show k.1 = k.1 - 3 + 3 by omega)
      rw [hsub, show θ + ((↑(k.1 - 3) : ℝ) + 3) * π / 3 =
        (θ + (↑(k.1 - 3) : ℝ) * π / 3) + π by ring, planarUnitVec_add_pi, neg_neg]
  ext x; simp only [SetLike.mem_coe, mem_neg, mem_regularHexagon, inner_neg_left]
  refine ⟨fun hx k ↦ ?_, fun hx k ↦ ?_⟩
  · obtain ⟨j, hj⟩ := hpair k; have h := hx j; rwa [hj, inner_neg_right, neg_neg] at h
  · obtain ⟨j, hj⟩ := hpair k; have h := hx j; rwa [hj, inner_neg_right] at h

/-- Exact area of the regular hexagon of inradius $r \ge 0$:
$\mathrm{Area}(\mathrm{regularHexagon}(\theta, r)) = 2\sqrt{3}\, r^2$. -/
theorem volumeReal_regularHexagon (θ r : ℝ) (hr : 0 ≤ r) :
    volume.real (regularHexagon θ r hr : Set E2) = 2 * √3 * r ^ 2 := by
  let S0 : Set E2 := {x | ∀ k : Fin 6, ⟪x, planarUnitVec ((k : ℝ) * π / 3)⟫ ≤ r}
  have hrot : volume.real (regularHexagon θ r hr : Set E2) = volume.real S0 := by
    rw [coe_regularHexagon, regularHexagon_carrier_eq_image,
      show planarRot θ '' S0 = (planarRot θ).symm.toMeasurableEquiv ⁻¹' S0 from
        (planarRot θ).toEquiv.image_eq_preimage_symm S0,
      Measure.real, Measure.real, (planarRot θ).symm.measurePreserving.measure_preimage_equiv
        (f := (planarRot θ).symm.toMeasurableEquiv)]
  have hint_x : IntervalIntegrable (fun x : ℝ ↦ x) volume 0 r :=
    continuous_id.intervalIntegrable 0 r
  rw [hrot, show S0 = {x : E2 | x 0 ∈ Icc (-r) r ∧
      x 1 ∈ Icc (-(2 * r - |x 0|) / √3) ((2 * r - |x 0|) / √3)} by
      ext x; exact planarUnitVec_fin_six_zero x r,
    volume_real_region_between (f := fun x ↦ -(2 * r - |x|) / √3) (g := fun x ↦ (2 * r - |x|) / √3)
      (by linarith) (by fun_prop) (by fun_prop) (fun x hx ↦ by
        have := abs_le.mpr hx; rw [div_le_div_iff_of_pos_right (by positivity)]; linarith),
    show (fun x : ℝ ↦ (2 * r - |x|) / √3 - -(2 * r - |x|) / √3) =
      fun x : ℝ ↦ (2 / √3) * (2 * r - |x|) by funext x; ring,
    intervalIntegral.integral_const_mul,
    integral_even_neg_self (by fun_prop) (fun x ↦ by simp [abs_neg]) r,
    integral_congr (g := fun x ↦ 2 * r - x) fun x hx ↦ by
      rw [uIcc_of_le hr] at hx; rw [abs_of_nonneg hx.1],
    integral_sub intervalIntegrable_const hint_x, intervalIntegral.integral_const, integral_id]
  have hsq3_ne : √3 ≠ 0 := by positivity
  simp only [smul_eq_mul]; field_simp [hsq3_ne]
  nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]

/-- **Regular hexagon circumscription lemma** (Chakerian 1966): every planar convex body $K$ of
constant width $w \ge 0$ admits $\theta, v$ with
$v + K \le \mathrm{regularHexagon}(\theta, w/2)$. -/
theorem exists_vadd_le_regularHexagon_of_hasConstantWidth {K : ConvexBody E2} {w : ℝ}
    (hK : K.HasConstantWidth w) (hw : 0 ≤ w) :
    ∃ (θ : ℝ) (v : E2), v +ᵥ K ≤ regularHexagon θ (w / 2) (div_nonneg hw zero_le_two) := by
  let S : ℝ → ℝ := fun θ ↦ K.innerSupportFun (planarUnitVec θ) +
    K.innerSupportFun (planarUnitVec (θ + 2 * π / 3)) +
    K.innerSupportFun (planarUnitVec (θ + 4 * π / 3))
  have hh : Continuous K.innerSupportFun := by
    rw [funext K.innerSupportFun_eq_supportFun_toDual]
    exact (LipschitzWith.of_dist_le_mul (K := ⟨_, K.sSup_norm_image_nonneg⟩) fun f g ↦ by
      rw [Real.dist_eq, dist_eq_norm]; exact K.abs_supportFun_sub_le f g).continuous.comp
        (InnerProductSpace.toDual ℝ E2).continuous
  have he : Continuous planarUnitVec :=
    continuous_iff_continuousAt.mpr fun α ↦ (hasDerivAt_planarUnitVec α).continuousAt
  have hcont_S : Continuous S := ((hh.comp he).add (hh.comp (he.comp (continuous_id.add
    continuous_const)))).add (hh.comp (he.comp (continuous_id.add continuous_const)))
  have hS_sum : S 0 + S (π / 3) = 3 * w := by
    have hdir (α : ℝ) : K.innerSupportFun (planarUnitVec α) +
        K.innerSupportFun (-planarUnitVec α) = w := by
      simpa [norm_planarUnitVec] using
        innerSupportFun_add_neg_of_hasConstantWidth hK (planarUnitVec α)
    dsimp only [S]
    rw [show π / 3 + 2 * π / 3 = 0 + π by ring, show π / 3 + 4 * π / 3 = 2 * π / 3 + π by ring,
      show 0 + 4 * π / 3 = π / 3 + π by ring, zero_add,
      planarUnitVec_add_pi, planarUnitVec_add_pi, planarUnitVec_add_pi]
    linarith [hdir 0, hdir (2 * π / 3), hdir (π / 3)]
  obtain ⟨θ, _, hSθ⟩ : ∃ θ ∈ Icc (0 : ℝ) (π / 3), S θ = 3 / 2 * w := by
    rcases le_total (S 0) (S (π / 3)) with hle | hle
    · exact intermediate_value_Icc (by positivity) hcont_S.continuousOn ⟨by linarith, by linarith⟩
    · exact intermediate_value_Icc' (by positivity) hcont_S.continuousOn ⟨by linarith, by linarith⟩
  set u0 := planarUnitVec θ; set u2 := planarUnitVec (θ + 2 * π / 3)
  set u4 := planarUnitVec (θ + 4 * π / 3); set t0 := planarTangentVec θ
  set a := w / 2 - K.innerSupportFun u0; set b := w / 2 - K.innerSupportFun u2
  set v : E2 := a • u0 + ((2 * b + a) / √3) • t0
  have hv0 : ⟪v, u0⟫ = a := by
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
      norm_planarUnitVec, one_pow, mul_one, real_inner_comm, inner_planarUnitVec_planarTangentVec,
      mul_zero, add_zero]
  have hv2 : ⟪v, u2⟫ = b := by
    have hsq3 : √3 ≠ 0 := by positivity
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left,
      inner_planarUnitVec_planarUnitVec, inner_planarTangentVec_planarUnitVec,
      show θ - (θ + 2 * π / 3) = -(2 * π / 3) by ring, cos_neg,
      show (θ + 2 * π / 3) - θ = π - π / 3 by ring, show 2 * π / 3 = π - π / 3 by ring,
      cos_pi_sub, sin_pi_sub, cos_pi_div_three, sin_pi_div_three]; field_simp [hsq3]; ring
  have hsum_u : u0 + u2 + u4 = 0 := by
    have h0 : planarUnitVec 0 + planarUnitVec (2 * π / 3) + planarUnitVec (4 * π / 3) = 0 := by
      rw [show 2 * π / 3 = π - π / 3 by ring, show 4 * π / 3 = π / 3 + π by ring]
      ext i; fin_cases i <;> simp [cos_pi_sub, cos_add_pi, sin_pi_sub, sin_add_pi,
        cos_pi_div_three, sin_pi_div_three]; ring
    simpa [u0, u2, u4, planarRot_planarUnitVec] using congrArg (planarRot θ) h0
  have hv4 : ⟪v, u4⟫ = w / 2 - K.innerSupportFun u4 := by
    have h0 : ⟪v, u0 + u2 + u4⟫ = 0 := by rw [hsum_u, inner_zero_right]
    rw [inner_add_right, inner_add_right, hv0, hv2] at h0; dsimp only [S, a, b] at hSθ h0; linarith
  have hH (u : E2) (hu : ‖u‖ = 1) (h : ⟪v, u⟫ = w / 2 - K.innerSupportFun u) :
      (v +ᵥ K).innerSupportFun u = w / 2 ∧ (v +ᵥ K).innerSupportFun (-u) = w / 2 := by
    have hwu := innerSupportFun_add_neg_of_hasConstantWidth hK u
    rw [hu, mul_one] at hwu; rw [innerSupportFun_vadd, innerSupportFun_vadd, inner_neg_right]
    exact ⟨by linarith, by linarith⟩
  refine ⟨θ, v, fun x hx ↦ mem_regularHexagon.mpr fun k ↦
    (inner_le_innerSupportFun _ hx).trans_eq ?_⟩
  fin_cases k <;> dsimp only [Fin.val_mk]
  · simpa [u0] using (hH u0 (norm_planarUnitVec _) hv0).1
  · rw [show planarUnitVec (θ + ((1 : ℕ) : ℝ) * π / 3) = -u4 by
      rw [show u4 = planarUnitVec ((θ + ((1 : ℕ) : ℝ) * π / 3) + π) by
        dsimp only [u4]; congr 1; push_cast; ring, planarUnitVec_add_pi, neg_neg]]
    exact (hH u4 (norm_planarUnitVec _) hv4).2
  · simpa [u2] using (hH u2 (norm_planarUnitVec _) hv2).1
  · rw [show θ + ((3 : ℕ) : ℝ) * π / 3 = θ + π by push_cast; ring, planarUnitVec_add_pi]
    exact (hH u0 (norm_planarUnitVec _) hv0).2
  · simpa [u4] using (hH u4 (norm_planarUnitVec _) hv4).1
  · rw [show θ + ((5 : ℕ) : ℝ) * π / 3 = (θ + 2 * π / 3) + π by push_cast; ring,
      planarUnitVec_add_pi]
    exact (hH u2 (norm_planarUnitVec _) hv2).2

/-- **Blaschke–Lebesgue Theorem**: every planar convex body $K \subset \mathbb{R}^2$ of constant
width $w$ satisfies $\frac{\pi - \sqrt{3}}{2}\, w^2 \le \mathrm{Area}(K)$. -/
theorem blaschke_lebesgue_area {K : ConvexBody E2} {w : ℝ} (hK : K.HasConstantWidth w) :
    ((π - √3) / 2) * w ^ 2 ≤ volume.real (K : Set E2) := by
  have hw := hasConstantWidth_nonneg_fin_two hK
  obtain ⟨θ, v, hsub⟩ := exists_vadd_le_regularHexagon_of_hasConstantWidth hK hw
  set H : ConvexBody E2 := regularHexagon θ (w / 2) (div_nonneg hw zero_le_two)
  have hneg_sub : (-v) +ᵥ (-K) ≤ H := by
    rw [show (-v) +ᵥ (-K) = -(v +ᵥ K) by
        ext x; simp only [SetLike.mem_coe, mem_vadd, mem_neg, neg_neg]
        exact iff_of_eq (congrArg (· ∈ K) (by abel)),
      show H = -H from (neg_regularHexagon θ (w / 2) (div_nonneg hw zero_le_two)).symm]
    exact fun x hx ↦ hsub hx
  have hmix : mixedQuermassintegral 0 K (-K) ≤ (√3 / 2) * w ^ 2 := by
    have h1 := (mixedQuermassintegral_vadd 0 v (-v) K (-K)).symm.trans_le
      (mixedQuermassintegral_mono 0 hsub hneg_sub)
    rw [mixedQuermassintegral_self, quermassintegralMixed_zero (by omega),
      volumeReal_regularHexagon θ (w / 2)] at h1; linarith
  linarith [chakerian_area_identity hK]

/-- Two-sided sharp area enclosure for planar bodies of constant width $w$:
$\mathrm{Area}(K) \in \bigl[\frac{\pi - \sqrt{3}}{2}\, w^2,\; \frac{\pi}{4}\, w^2\bigr]$. -/
theorem volumeReal_mem_Icc_of_hasConstantWidth {K : ConvexBody E2} {w : ℝ}
    (hK : K.HasConstantWidth w) :
    volume.real (K : Set E2) ∈ Icc (((π - √3) / 2) * w ^ 2) ((π / 4) * w ^ 2) :=
  ⟨blaschke_lebesgue_area hK, volumeReal_le_pi_div_four_mul_sq_of_hasConstantWidth hK⟩

/-! ### The Reuleaux triangle and sharpness witnesses -/

/-- The three vertices of an equilateral triangle of side length $w$ in $\mathbb{R}^2$:
$p_0 = (0, 0)$, $p_1 = (-w / 2, w \sqrt{3} / 2)$, and $p_2 = (w / 2, w \sqrt{3} / 2)$. -/
def reuleauxVertex (w : ℝ) : Fin 3 → E2
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => WithLp.toLp 2 ![-(w / 2), w * √3 / 2]
  | ⟨2, _⟩ => WithLp.toLp 2 ![w / 2, w * √3 / 2]

@[simp, grind =] theorem reuleauxVertex_zero (w : ℝ) : reuleauxVertex w 0 = 0 := by rfl

@[simp, grind =] theorem reuleauxVertex_one (w : ℝ) :
    reuleauxVertex w 1 = WithLp.toLp 2 ![-(w / 2), w * √3 / 2] := by rfl

@[simp, grind =] theorem reuleauxVertex_two (w : ℝ) :
    reuleauxVertex w 2 = WithLp.toLp 2 ![w / 2, w * √3 / 2] := by rfl

/-- Scaling law for the Reuleaux vertices: `reuleauxVertex w i = w • reuleauxVertex 1 i`. -/
theorem reuleauxVertex_eq_smul (w : ℝ) (i : Fin 3) :
    reuleauxVertex w i = w • reuleauxVertex 1 i := by
  fin_cases i <;> [simp; (ext k; fin_cases k <;> simp <;> ring);
    (ext k; fin_cases k <;> simp <;> ring)]

private lemma dist_reuleauxVertex_eq (w : ℝ) (hw : 0 ≤ w) (i j : Fin 3) (hij : i ≠ j) :
    dist (reuleauxVertex w i) (reuleauxVertex w j) = w := by
  have hsq : dist (reuleauxVertex w i) (reuleauxVertex w j) ^ 2 = w ^ 2 := by
    have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    fin_cases i <;> fin_cases j <;>
      first | exact (hij rfl).elim | (rw [dist_sq_eq]; simp; done) |
        (rw [dist_sq_eq]; simp; nlinarith [h3])
  nlinarith [dist_nonneg (x := reuleauxVertex w i) (y := reuleauxVertex w j)]

private lemma dist_reuleauxVertex_le (w : ℝ) (hw : 0 ≤ w) (i j : Fin 3) :
    dist (reuleauxVertex w i) (reuleauxVertex w j) ≤ w := by
  by_cases h : i = j
  · subst h; simp [hw]
  · exact (dist_reuleauxVertex_eq w hw i j h).le

/-- The **Reuleaux triangle** of width $w \ge 0$ in $\mathbb{R}^2$, defined as the intersection of
the three closed disks of radius $w$ centered at `ConvexBody.reuleauxVertex w i`. -/
def reuleauxTriangle (w : ℝ) (hw : 0 ≤ w) : ConvexBody E2 where
  carrier := ⋂ i : Fin 3, Metric.closedBall (reuleauxVertex w i) w
  convex' := convex_iInter fun _ ↦ convex_closedBall _ _
  isCompact' := (isCompact_closedBall (reuleauxVertex w 0) w).of_isClosed_subset
    (isClosed_iInter fun _ ↦ isClosed_closedBall) (iInter_subset _ 0)
  nonempty' := ⟨reuleauxVertex w 0, mem_iInter.mpr fun j ↦
    Metric.mem_closedBall.mpr (dist_reuleauxVertex_le w hw 0 j)⟩

@[simp, grind =] theorem coe_reuleauxTriangle (w : ℝ) (hw : 0 ≤ w) :
    (reuleauxTriangle w hw : Set E2) =
      ⋂ i : Fin 3, Metric.closedBall (reuleauxVertex w i) w := by rfl

@[simp, grind =] theorem mem_reuleauxTriangle {w : ℝ} {hw : 0 ≤ w} {x : E2} :
    x ∈ reuleauxTriangle w hw ↔ ∀ i : Fin 3, dist x (reuleauxVertex w i) ≤ w := by
  simp [← SetLike.mem_coe, coe_reuleauxTriangle, mem_iInter]

/-- Homothety scaling of the Reuleaux triangle: `reuleauxTriangle w hw = w • reuleauxTriangle 1`. -/
theorem reuleauxTriangle_eq_smul (w : ℝ) (hw : 0 ≤ w) :
    reuleauxTriangle w hw = w • reuleauxTriangle 1 zero_le_one := by
  ext x; simp only [SetLike.mem_coe, mem_reuleauxTriangle, coe_smul, mem_smul_set]
  rcases hw.eq_or_lt with rfl | hw_pos
  · refine ⟨fun hx ↦ ⟨0, fun j ↦ dist_reuleauxVertex_le 1 zero_le_one 0 j, by
      have h0 := hx 0; rw [reuleauxVertex_zero, dist_zero_right] at h0
      simp [norm_le_zero_iff.mp h0]⟩,
      fun ⟨_, _, h⟩ i ↦ by rw [← h, zero_smul, reuleauxVertex_eq_smul 0 i, zero_smul, dist_self]⟩
  · refine ⟨fun hx ↦ ⟨w⁻¹ • x, fun i ↦ ?_, smul_inv_smul₀ hw_pos.ne' x⟩, fun ⟨y, hy, h⟩ i ↦ ?_⟩
    · have hi := hx i
      rw [reuleauxVertex_eq_smul w i, dist_eq_norm,
        show x - w • reuleauxVertex 1 i = w • (w⁻¹ • x - reuleauxVertex 1 i) by
          rw [smul_sub, smul_inv_smul₀ hw_pos.ne'],
        norm_smul, Real.norm_of_nonneg hw_pos.le, ← dist_eq_norm] at hi
      exact (mul_le_iff_le_one_right hw_pos).mp hi
    · rw [← h, reuleauxVertex_eq_smul w i, dist_eq_norm, ← smul_sub, norm_smul,
        Real.norm_of_nonneg hw_pos.le, ← dist_eq_norm]; nlinarith [hy i]

private lemma reuleaux_width_of_cone {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    {v : E2} (hv : ‖v‖ = 1) {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hv_eq : v = α • (reuleauxVertex 1 j - reuleauxVertex 1 i) +
      β • (reuleauxVertex 1 k - reuleauxVertex 1 i)) :
    (reuleauxTriangle 1 zero_le_one).innerSupportFun v +
      (reuleauxTriangle 1 zero_le_one).innerSupportFun (-v) = 1 := by
  set R := reuleauxTriangle 1 zero_le_one; set pi := reuleauxVertex 1 i
  set e1 := reuleauxVertex 1 j - pi; set e2 := reuleauxVertex 1 k - pi
  have hed (m : Fin 3) (hm : i ≠ m) : ‖reuleauxVertex 1 m - pi‖ = 1 := by
    rw [← dist_eq_norm, dist_comm]; exact dist_reuleauxVertex_eq 1 zero_le_one i m hm
  have he1 : ‖e1‖ = 1 := hed j hij
  have he2 : ‖e2‖ = 1 := hed k hik
  have he12 : ⟪e1, e2⟫ = 1 / 2 := by
    have hdiff : ‖e1 - e2‖ ^ 2 = 1 := by
      rw [show e1 - e2 = reuleauxVertex 1 j - reuleauxVertex 1 k by dsimp [e1, e2]; abel,
        ← dist_eq_norm, dist_reuleauxVertex_eq 1 zero_le_one j k hjk, one_pow]
    rw [norm_sub_sq_real, he1, he2] at hdiff; linarith
  have hnorm_v : α ^ 2 + α * β + β ^ 2 = 1 := by
    have h1 : ‖v‖ ^ 2 = 1 := by rw [hv, one_pow]
    rw [hv_eq, norm_add_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg hα,
      Real.norm_of_nonneg hβ, he1, he2, mul_one, mul_one, real_inner_smul_left,
      real_inner_smul_right, he12] at h1; linarith
  have hve1 : 1 / 2 ≤ ⟪v, e1⟫ := by
    rw [hv_eq, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq, he1, one_pow, mul_one, real_inner_comm, he12]; nlinarith
  have hve2 : 1 / 2 ≤ ⟪v, e2⟫ := by
    rw [hv_eq, inner_add_left, real_inner_smul_left, real_inner_smul_left, he12,
      real_inner_self_eq_norm_sq, he2, one_pow, mul_one]; nlinarith
  have hdist (m : Fin 3) (hm : ‖reuleauxVertex 1 m - pi‖ = 1)
      (hvm : 1 / 2 ≤ ⟪v, reuleauxVertex 1 m - pi⟫) : dist (pi + v) (reuleauxVertex 1 m) ≤ 1 := by
    have : dist (pi + v) (reuleauxVertex 1 m) ^ 2 ≤ 1 := by
      rw [dist_eq_norm, show pi + v - reuleauxVertex 1 m = v - (reuleauxVertex 1 m - pi) by abel,
        norm_sub_sq_real, hv, hm]; linarith
    nlinarith [dist_nonneg (x := pi + v) (y := reuleauxVertex 1 m)]
  have hpv_mem : pi + v ∈ R := mem_reuleauxTriangle.mpr fun m ↦ by
    rcases (show m = i ∨ m = j ∨ m = k by omega) with rfl | rfl | rfl
    exacts [by rw [dist_eq_norm, add_sub_cancel_left, hv], hdist m he1 hve1, hdist m he2 hve2]
  have hHv : R.innerSupportFun v = ⟪pi, v⟫ + 1 := by
    refine le_antisymm (R.innerSupportFun_le_iff.mpr fun x hx ↦ ?_)
      (by have := R.inner_le_innerSupportFun v hpv_mem
          rwa [inner_add_left, real_inner_self_eq_norm_sq, hv, one_pow] at this)
    have hcs : ⟪x - pi, v⟫ ≤ 1 := (real_inner_le_norm (x - pi) v).trans
      (by rw [hv, mul_one, ← dist_eq_norm]; exact (mem_reuleauxTriangle.mp hx) i)
    rw [inner_sub_left] at hcs; linarith
  have hHneg : R.innerSupportFun (-v) = -⟪pi, v⟫ := by
    refine le_antisymm (R.innerSupportFun_le_iff.mpr fun x hx ↦ ?_) (by
      simpa [inner_neg_right] using R.inner_le_innerSupportFun (-v)
        (mem_reuleauxTriangle.mpr fun m ↦ dist_reuleauxVertex_le 1 zero_le_one i m))
    have hxe (m : Fin 3) (hm : ‖reuleauxVertex 1 m - pi‖ = 1) :
        0 ≤ ⟪x - pi, reuleauxVertex 1 m - pi⟫ := by
      have hxm : ‖x - reuleauxVertex 1 m‖ ^ 2 ≤ 1 := by
        have := (mem_reuleauxTriangle.mp hx) m
        rw [dist_eq_norm] at this; nlinarith [norm_nonneg (x - reuleauxVertex 1 m)]
      rw [show x - reuleauxVertex 1 m = (x - pi) - (reuleauxVertex 1 m - pi) by abel,
        norm_sub_sq_real, hm] at hxm; nlinarith [sq_nonneg ‖x - pi‖]
    have hxv : 0 ≤ ⟪x - pi, v⟫ := by
      rw [hv_eq, inner_add_right, real_inner_smul_right, real_inner_smul_right]
      exact add_nonneg (mul_nonneg hα (hxe j he1)) (mul_nonneg hβ (hxe k he2))
    rw [inner_sub_left] at hxv; rw [inner_neg_right]; linarith
  linarith

private lemma hasConstantWidth_reuleauxTriangle_one :
    (reuleauxTriangle 1 zero_le_one).HasConstantWidth 1 := by
  set R := reuleauxTriangle 1 zero_le_one
  rw [hasConstantWidth_iff]; intro f hf
  set u : E2 := (InnerProductSpace.toDual ℝ E2).symm f
  have hu : ‖u‖ = 1 := by rw [LinearIsometryEquiv.norm_map, hf]
  rw [width_def, ← LinearIsometryEquiv.apply_symm_apply (InnerProductSpace.toDual ℝ E2) f,
    ← map_neg, ← innerSupportFun_eq_supportFun_toDual, ← innerSupportFun_eq_supportFun_toDual]
  change R.innerSupportFun u + R.innerSupportFun (-u) = 1
  have hsq3 : 0 < √3 := by positivity
  have hsq3_ne : √3 ≠ 0 := hsq3.ne'
  have hneg_symm (v : E2) : R.innerSupportFun (-v) + R.innerSupportFun (- -v) =
      R.innerSupportFun v + R.innerSupportFun (-v) := by rw [neg_neg, add_comm]
  have hupper (v : E2) (hv : ‖v‖ = 1) (hv1 : 0 ≤ v 1) :
      R.innerSupportFun v + R.innerSupportFun (-v) = 1 := by
    by_cases hmid : √3 * |v 0| ≤ v 1
    · refine reuleaux_width_of_cone (i := 0) (j := 1) (k := 2) (by decide) (by decide) (by decide)
        hv (α := v 1 / √3 - v 0) (β := v 1 / √3 + v 0)
        (sub_nonneg.mpr ((le_div_iff₀ hsq3).mpr (by nlinarith [le_abs_self (v 0)])))
        (by have := (le_div_iff₀ hsq3).mpr (show (-v 0) * √3 ≤ v 1 by nlinarith [neg_le_abs (v 0)])
            linarith)
        (by ext idx; fin_cases idx <;> simp <;> field_simp [hsq3_ne] <;> ring)
    · push Not at hmid; rw [← hneg_symm v]
      rcases le_total 0 (v 0) with hv0 | hv0
      · rw [abs_of_nonneg hv0] at hmid
        refine reuleaux_width_of_cone (i := 2) (j := 0) (k := 1) (by decide) (by decide) (by decide)
          (by rw [norm_neg, hv]) (α := 2 * v 1 / √3) (β := v 0 - v 1 / √3) (by positivity)
          (sub_nonneg.mpr ((div_le_iff₀ hsq3).mpr (by linarith)))
          (by ext idx; fin_cases idx <;> simp <;> field_simp [hsq3_ne]; ring)
      · rw [abs_of_nonpos hv0] at hmid
        refine reuleaux_width_of_cone (i := 1) (j := 2) (k := 0) (by decide) (by decide) (by decide)
          (by rw [norm_neg, hv]) (α := -v 0 - v 1 / √3) (β := 2 * v 1 / √3)
          (sub_nonneg.mpr ((div_le_iff₀ hsq3).mpr (by linarith))) (by positivity)
          (by ext idx; fin_cases idx <;> simp <;> field_simp [hsq3_ne]; ring)
  rcases le_total 0 (u 1) with hu1 | hu1
  · exact hupper u hu hu1
  · rw [← hneg_symm u]; exact hupper (-u) (by rw [norm_neg, hu]) (by simpa using hu1)

/-- The Reuleaux triangle `ConvexBody.reuleauxTriangle w hw` has constant width $w$. -/
theorem hasConstantWidth_reuleauxTriangle (w : ℝ) (hw : 0 ≤ w) :
    (reuleauxTriangle w hw).HasConstantWidth w := by
  rw [hasConstantWidth_iff]; intro f hf
  rw [reuleauxTriangle_eq_smul w hw, width_smul_of_nonneg hw,
    (hasConstantWidth_iff.mp hasConstantWidth_reuleauxTriangle_one) f hf, mul_one]

private lemma mem_reuleauxTriangle_one_iff_slice (p : E2) :
    p ∈ reuleauxTriangle 1 zero_le_one ↔
      p 0 ∈ Icc (-(1 / 2 : ℝ)) (1 / 2) ∧
        p 1 ∈ Icc (√3 / 2 - √(1 - (|p 0| + 1 / 2) ^ 2)) (√(1 - p 0 ^ 2)) := by
  rw [mem_reuleauxTriangle]
  have hsq3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hball (i : Fin 3) : dist p (reuleauxVertex 1 i) ≤ 1 ↔
      (p 0 - reuleauxVertex 1 i 0) ^ 2 + (p 1 - reuleauxVertex 1 i 1) ^ 2 ≤ 1 := by
    rw [← dist_sq_eq]
    constructor <;> intro h <;> nlinarith [dist_nonneg (x := p) (y := reuleauxVertex 1 i)]
  have hmax_sq : max ((p 0 + 1 / 2) ^ 2) ((p 0 - 1 / 2) ^ 2) = (|p 0| + 1 / 2) ^ 2 := by
    rcases le_total 0 (p 0) with hx | hx
    · rw [abs_of_nonneg hx, max_eq_left (by nlinarith)]
    · rw [abs_of_nonpos hx, max_eq_right (by nlinarith)]; ring
  constructor
  · intro hall
    have c0 : p 0 ^ 2 + p 1 ^ 2 ≤ 1 := by simpa using (hball 0).mp (hall 0)
    have c1 : (p 0 + 1 / 2) ^ 2 + (p 1 - √3 / 2) ^ 2 ≤ 1 := by
      simpa [sub_neg_eq_add] using (hball 1).mp (hall 1)
    have c2 : (p 0 - 1 / 2) ^ 2 + (p 1 - √3 / 2) ^ 2 ≤ 1 := by simpa using (hball 2).mp (hall 2)
    have hrad : (√3 / 2 - p 1) ^ 2 ≤ 1 - (|p 0| + 1 / 2) ^ 2 := by
      rw [← hmax_sq]; linarith [max_le (show (p 0 + 1 / 2) ^ 2 ≤ 1 - (p 1 - √3 / 2) ^ 2 by linarith)
        (show (p 0 - 1 / 2) ^ 2 ≤ 1 - (p 1 - √3 / 2) ^ 2 by linarith)]
    exact ⟨⟨by nlinarith [sq_nonneg (p 1 - √3 / 2)], by nlinarith [sq_nonneg (p 1 - √3 / 2)]⟩,
      by linarith [Real.le_sqrt_of_sq_le hrad], Real.le_sqrt_of_sq_le (by linarith)⟩
  · rintro ⟨⟨hx_lo, hx_hi⟩, hy_lo, hy_hi⟩
    have habs : |p 0| ≤ 1 / 2 := abs_le.mpr ⟨hx_lo, hx_hi⟩
    have hnn1 : 0 ≤ 1 - p 0 ^ 2 := by nlinarith
    have hnn2 : 0 ≤ 1 - (|p 0| + 1 / 2) ^ 2 := by nlinarith [abs_nonneg (p 0)]
    have hy_nn : 0 ≤ p 1 := by
      nlinarith [hsq3, Real.sq_sqrt hnn2, Real.sqrt_nonneg 3,
        Real.sqrt_nonneg (1 - (|p 0| + 1 / 2) ^ 2), abs_nonneg (p 0)]
    have htop_le : p 1 - √3 / 2 ≤ √(1 - (|p 0| + 1 / 2) ^ 2) := by
      nlinarith [hsq3, Real.sq_sqrt hnn1, Real.sq_sqrt hnn2, sq_abs (p 0), Real.sqrt_nonneg 3,
        Real.sqrt_nonneg (1 - p 0 ^ 2), Real.sqrt_nonneg (1 - (|p 0| + 1 / 2) ^ 2)]
    have hrad : (p 1 - √3 / 2) ^ 2 ≤ 1 - (|p 0| + 1 / 2) ^ 2 := by nlinarith [Real.sq_sqrt hnn2]
    intro i; rw [hball]; fin_cases i <;> simp [sub_neg_eq_add]
    · nlinarith [Real.sq_sqrt hnn1, Real.sqrt_nonneg (1 - p 0 ^ 2)]
    · rw [← hmax_sq] at hrad; linarith [le_max_left ((p 0 + 1 / 2) ^ 2) ((p 0 - 1 / 2) ^ 2)]
    · rw [← hmax_sq] at hrad; linarith [le_max_right ((p 0 + 1 / 2) ^ 2) ((p 0 - 1 / 2) ^ 2)]

private lemma volumeReal_reuleauxTriangle_one :
    volume.real (reuleauxTriangle 1 zero_le_one : Set E2) = (π - √3) / 2 := by
  let f : ℝ → ℝ := fun x ↦ √(1 - x ^ 2)
  let g : ℝ → ℝ := fun x ↦ √(1 - (|x| + 1 / 2) ^ 2)
  have hf : Continuous f := by fun_prop
  have hg : Continuous g := by fun_prop
  have hsq3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  rw [show (reuleauxTriangle 1 zero_le_one : Set E2) =
      {p : E2 | p 0 ∈ Icc (-(1 / 2 : ℝ)) (1 / 2) ∧ p 1 ∈ Icc (√3 / 2 - g (p 0)) (f (p 0))} by
      ext p; exact mem_reuleauxTriangle_one_iff_slice p,
    volume_real_region_between (f := fun x ↦ √3 / 2 - g x) (g := f) (by norm_num) (by fun_prop) hf
      (fun x hx ↦ by
        nlinarith [hsq3, Real.sq_sqrt (show 0 ≤ 1 - x ^ 2 by nlinarith [hx.1, hx.2]),
          Real.sqrt_nonneg (1 - x ^ 2), Real.sqrt_nonneg (1 - (|x| + 1 / 2) ^ 2),
          Real.sqrt_nonneg 3, hx.1, hx.2])]
  have hR : ∫ x in (0 : ℝ)..(1 / 2 : ℝ), g x = ∫ x in (1 / 2 : ℝ)..(1 : ℝ), f x := by
    rw [integral_congr (g := fun x ↦ f (x + 1 / 2)) fun x hx ↦ by
      rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)] at hx; simp [f, g, abs_of_nonneg hx.1]]
    simpa only [zero_add, add_halves] using
      integral_comp_add_right f (1 / 2) (a := (0 : ℝ)) (b := 1 / 2)
  have hcomb := integral_add_adjacent_intervals (a := (0 : ℝ)) (b := 1 / 2) (c := 1)
    (hf.intervalIntegrable (μ := volume) _ _) (hf.intervalIntegrable (μ := volume) _ _)
  rw [show (fun x : ℝ ↦ f x - (√3 / 2 - g x)) = fun x : ℝ ↦ (f x + g x) - √3 / 2 by
      funext x; ring,
    integral_sub ((hf.intervalIntegrable _ _).add (hg.intervalIntegrable _ _))
      intervalIntegrable_const,
    integral_add (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _),
    intervalIntegral.integral_const,
    integral_even_neg_self hf (fun x ↦ by simp [f]) (1 / 2),
    integral_even_neg_self hg (fun x ↦ by simp [g, abs_neg]) (1 / 2), hR]
  simp only [smul_eq_mul]
  linarith [integral_even_neg_self hf (fun x ↦ by simp [f]) 1, integral_sqrt_one_sub_sq]

/-- Exact area of the Reuleaux triangle of width $w \ge 0$:
$\mathrm{Area}(\mathrm{reuleauxTriangle}(w)) = \frac{\pi - \sqrt{3}}{2}\, w^2$. -/
theorem volumeReal_reuleauxTriangle (w : ℝ) (hw : 0 ≤ w) :
    volume.real (reuleauxTriangle w hw : Set E2) = ((π - √3) / 2) * w ^ 2 := by
  rw [reuleauxTriangle_eq_smul w hw, ← quermassintegralMixed_zero (by omega),
    quermassintegralMixed_smul (n := 2) (k := 0) (by omega) hw, Nat.sub_zero,
    quermassintegralMixed_zero (by omega), volumeReal_reuleauxTriangle_one]; ring

/-- The closed disk of radius $w / 2$ in $\mathbb{R}^2$ has area $(\pi / 4) w^2$. -/
theorem volumeReal_closedBall_half_eq_pi_div_four_mul_sq (x₀ : E2) {w : ℝ} (hw : 0 ≤ w) :
    volume.real (closedBall x₀ _ (div_nonneg hw zero_le_two) : Set E2) = (π / 4) * w ^ 2 := by
  rw [coe_closedBall, volume_real_closedBall_fin_two x₀ (div_nonneg hw zero_le_two)]; ring

/-- Sharpness witness: the Blaschke–Lebesgue lower bound is attained for every $w \ge 0$. -/
theorem exists_hasConstantWidth_volumeReal_eq_blaschke_lebesgue {w : ℝ} (hw : 0 ≤ w) :
    ∃ K : ConvexBody E2, K.HasConstantWidth w ∧
      volume.real (K : Set E2) = ((π - √3) / 2) * w ^ 2 :=
  ⟨reuleauxTriangle w hw, hasConstantWidth_reuleauxTriangle w hw, volumeReal_reuleauxTriangle w hw⟩

/-- Sharpness witness: the constant-width upper bound $(\pi / 4) w^2$ is attained for $w \ge 0$. -/
theorem exists_hasConstantWidth_volumeReal_eq_pi_div_four {w : ℝ} (hw : 0 ≤ w) :
    ∃ K : ConvexBody E2, K.HasConstantWidth w ∧
      volume.real (K : Set E2) = (π / 4) * w ^ 2 :=
  ⟨closedBall (0 : E2) _ (div_nonneg hw zero_le_two), by
    simpa [mul_div_cancel₀ _ (two_ne_zero (α := ℝ))] using
      hasConstantWidth_closedBall (0 : E2) (div_nonneg hw zero_le_two),
    volumeReal_closedBall_half_eq_pi_div_four_mul_sq 0 hw⟩

end ConvexBody
