module

public import PaperLib.Dynamics.Circle.CircleLift
public import Mathlib.Topology.MetricSpace.Holder

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# $C^{1+\theta}$ Orientation-Preserving Circle Diffeomorphisms

Canonical predicate `Dynamics.IsC1HolderCircleDiffeo` for orientation-preserving $C^{1+\theta}$
diffeomorphisms of `UnitAddCircle` ($\mathbb{S} = \mathbb{R}/\mathbb{Z}$), along with its
equivalence characterization, bridges to `Dynamics.IsCircleC1Endo` and
`Dynamics.IsCircleHolder1Alpha` (both forward and local-to-global converse), monotonicity in the
Hölder exponent, closure under inversion, and positive/negative benchmark witnesses.

## Main declarations

- `Dynamics.IsC1HolderCircleDiffeo`, `Dynamics.isC1HolderCircleDiffeo_def`,
  `Dynamics.isC1HolderCircleDiffeo_iff`: predicate for orientation-preserving $C^1$ circle
  homeomorphisms admitting a degree-$1$ lift with strictly positive $\theta$-Hölder derivative.
- `Dynamics.IsC1HolderCircleDiffeo.pos`, `Dynamics.IsC1HolderCircleDiffeo.le_one`,
  `Dynamics.IsC1HolderCircleDiffeo.isOrientationPreservingCircleHomeo`,
  `Dynamics.IsC1HolderCircleDiffeo.isCircleC1Endo`,
  `Dynamics.IsC1HolderCircleDiffeo.isCircleHolder1Alpha`: basic projections and bridges.
- `Dynamics.isC1HolderCircleDiffeo_of_isCircleHolder1Alpha`,
  `Dynamics.IsC1HolderCircleDiffeo.of_le`, `Dynamics.IsC1HolderCircleDiffeo.symm`:
  local-to-global Hölder upgrade, exponent lowering ($0 < \theta' \le \theta$), and closure under
  homeomorphism inversion.
- `Dynamics.isC1HolderCircleDiffeo_circleRotation`,
  `Dynamics.not_isC1HolderCircleDiffeo_circleMulMap_two`,
  `Dynamics.not_isC1HolderCircleDiffeo_nonpos`: rigid-rotation positive witness and negative
  domain/injectivity witnesses.
-/

public section

namespace Dynamics

open Filter Function MeasureTheory Set
open scoped ContDiff ENNReal NNReal Topology

private lemma periodic_continuous_abs_le {g : ℝ → ℝ} (hper : Periodic g 1)
    (hcont : Continuous g) : ∃ M : ℝ, 0 ≤ M ∧ ∀ x : ℝ, |g x| ≤ M := by
  obtain ⟨x₀, -, hx₀⟩ := isCompact_Icc.exists_isMaxOn
    (⟨0, left_mem_Icc.mpr zero_le_one⟩ : (Icc (0 : ℝ) 1).Nonempty) hcont.abs.continuousOn
  refine ⟨|g x₀|, abs_nonneg _, fun x ↦ ?_⟩
  have hfr : Int.fract x ∈ Icc (0 : ℝ) 1 := ⟨Int.fract_nonneg x, (Int.fract_lt_one x).le⟩
  have hper_x : g x = g (Int.fract x) := by
    have hsplit : x = Int.fract x + ⌊x⌋ • (1 : ℝ) := by rw [Int.fract, zsmul_one]; ring
    conv_lhs => rw [hsplit]
    exact hper.zsmul ⌊x⌋ (Int.fract x)
  rw [hper_x]
  exact hx₀ hfr

private lemma periodic_continuous_pos_min {g : ℝ → ℝ} (hper : Periodic g 1)
    (hcont : Continuous g) (hpos : ∀ x : ℝ, 0 < g x) :
    ∃ m : ℝ, 0 < m ∧ ∀ x : ℝ, m ≤ g x := by
  obtain ⟨x₀, -, hx₀⟩ := isCompact_Icc.exists_isMinOn
    (⟨0, left_mem_Icc.mpr zero_le_one⟩ : (Icc (0 : ℝ) 1).Nonempty) hcont.continuousOn
  refine ⟨g x₀, hpos x₀, fun x ↦ ?_⟩
  have hfr : Int.fract x ∈ Icc (0 : ℝ) 1 := ⟨Int.fract_nonneg x, (Int.fract_lt_one x).le⟩
  have hper_x : g x = g (Int.fract x) := by
    have hsplit : x = Int.fract x + ⌊x⌋ • (1 : ℝ) := by rw [Int.fract, zsmul_one]; ring
    conv_lhs => rw [hsplit]
    exact hper.zsmul ⌊x⌋ (Int.fract x)
  rw [hper_x]
  exact hx₀ hfr

private lemma holderWith_real_of_le {C θ : ℝ} (hC : 0 ≤ C) (hθ : 0 ≤ θ) {g : ℝ → ℝ}
    (hg : ∀ x y : ℝ, |g x - g y| ≤ C * |x - y| ^ θ) :
    HolderWith C.toNNReal θ.toNNReal g := by
  intro x y
  rw [edist_dist, edist_dist, Real.dist_eq, Real.dist_eq, Real.coe_toNNReal θ hθ,
    ← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal C hC,
    ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hθ, ← ENNReal.ofReal_mul hC]
  exact ENNReal.ofReal_le_ofReal (hg x y)

/-- Orientation-preserving $C^{1+\theta}$ diffeomorphism of `UnitAddCircle` ($0 < \theta \le 1$):
$f$ is an orientation-preserving circle homeomorphism admitting a $C^1$ lift $F : \mathbb{R} \to
\mathbb{R}$ of degree $1$ with strictly positive $\theta$-Hölder derivative $F'$. -/
def IsC1HolderCircleDiffeo (θ : ℝ) (f : UnitAddCircle → UnitAddCircle) : Prop :=
  0 < θ ∧ θ ≤ 1 ∧ IsOrientationPreservingCircleHomeo f ∧
    ∃ F : ℝ → ℝ, IsCircleC1Lift 1 F f ∧ (∀ x : ℝ, 0 < deriv F x) ∧
      ∃ C : ℝ≥0, HolderWith C θ.toNNReal (deriv F)

/-- Definitional unfolding of `Dynamics.IsC1HolderCircleDiffeo`. -/
theorem isC1HolderCircleDiffeo_def (θ : ℝ) (f : UnitAddCircle → UnitAddCircle) :
    IsC1HolderCircleDiffeo θ f =
      (0 < θ ∧ θ ≤ 1 ∧ IsOrientationPreservingCircleHomeo f ∧
        ∃ F : ℝ → ℝ, IsCircleC1Lift 1 F f ∧ (∀ x : ℝ, 0 < deriv F x) ∧
          ∃ C : ℝ≥0, HolderWith C θ.toNNReal (deriv F)) := by rfl

/-- Equivalence characterization of `Dynamics.IsC1HolderCircleDiffeo`. -/
@[simp, grind =]
theorem isC1HolderCircleDiffeo_iff (θ : ℝ) (f : UnitAddCircle → UnitAddCircle) :
    IsC1HolderCircleDiffeo θ f ↔
      0 < θ ∧ θ ≤ 1 ∧ IsOrientationPreservingCircleHomeo f ∧
        ∃ F : ℝ → ℝ, IsCircleC1Lift 1 F f ∧ (∀ x : ℝ, 0 < deriv F x) ∧
          ∃ C : ℝ≥0, HolderWith C θ.toNNReal (deriv F) := by rfl

/-- Positivity of the Hölder exponent `θ` in `IsC1HolderCircleDiffeo θ f`. -/
theorem IsC1HolderCircleDiffeo.pos {θ : ℝ} {f : UnitAddCircle → UnitAddCircle}
    (hf : IsC1HolderCircleDiffeo θ f) : 0 < θ := hf.1

/-- Upper bound `θ ≤ 1` on the Hölder exponent in `IsC1HolderCircleDiffeo θ f`. -/
theorem IsC1HolderCircleDiffeo.le_one {θ : ℝ} {f : UnitAddCircle → UnitAddCircle}
    (hf : IsC1HolderCircleDiffeo θ f) : θ ≤ 1 := hf.2.1

/-- Underlying orientation-preserving circle homeomorphism property of `IsC1HolderCircleDiffeo`. -/
theorem IsC1HolderCircleDiffeo.isOrientationPreservingCircleHomeo {θ : ℝ}
    {f : UnitAddCircle → UnitAddCircle} (hf : IsC1HolderCircleDiffeo θ f) :
    IsOrientationPreservingCircleHomeo f := hf.2.2.1

/-- Every `IsC1HolderCircleDiffeo θ f` is a degree-$1$ $C^1$ circle endomorphism. -/
theorem IsC1HolderCircleDiffeo.isCircleC1Endo {θ : ℝ} {f : UnitAddCircle → UnitAddCircle}
    (hf : IsC1HolderCircleDiffeo θ f) : IsCircleC1Endo 1 f :=
  let ⟨F, hF, _⟩ := hf.2.2.2
  ⟨F, hF⟩

/-- Every `IsC1HolderCircleDiffeo θ f` satisfies `IsCircleHolder1Alpha 1 θ f`. -/
theorem IsC1HolderCircleDiffeo.isCircleHolder1Alpha {θ : ℝ} {f : UnitAddCircle → UnitAddCircle}
    (hf : IsC1HolderCircleDiffeo θ f) : IsCircleHolder1Alpha 1 θ f := by
  obtain ⟨hθ₀, hθ₁, _, F, hF, _, C, hC⟩ := hf
  refine ⟨hθ₀, hθ₁, F, hF, 1 / 2, max (C : ℝ) 1, by norm_num, by norm_num,
    by positivity, fun x y _ ↦ ?_⟩
  have hd := hC.dist_le x y
  rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal θ hθ₀.le] at hd
  exact hd.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (abs_nonneg _) _))

/-- Upgrade a degree-$1$ `IsCircleHolder1Alpha 1 θ f` map with strictly positive lift derivative
everywhere to `IsC1HolderCircleDiffeo θ f`. -/
theorem isC1HolderCircleDiffeo_of_isCircleHolder1Alpha {θ : ℝ} {f : UnitAddCircle → UnitAddCircle}
    (hf : IsCircleHolder1Alpha 1 θ f)
    (hpos : ∀ F : ℝ → ℝ, IsCircleC1Lift 1 F f → ∀ x : ℝ, 0 < deriv F x) :
    IsC1HolderCircleDiffeo θ f := by
  obtain ⟨hθ₀, hθ₁, F, hF, d, D, hd₀, _, hD₀, hloc⟩ := hf
  have hF_pos := hpos F hF
  have hF_mono := hF.strictMono hF_pos
  have hF_surj := hF.surjective hF_pos
  let L : CircleDeg1Lift :=
    { toFun := F
      monotone' := hF_mono.monotone
      map_add_one' := fun x ↦ by simpa using hF.map_add_one x }
  have hL_bij : Bijective L := ⟨hF_mono.injective, hF_surj⟩
  have hL_circle : L.toCircle = f := by
    ext z
    induction z using QuotientAddGroup.induction_on with | H x =>
    rw [CircleDeg1Lift.toCircle_coe]
    change (F x : UnitAddCircle) = f ↑x
    exact hF.toIsCircleMapLift.semiconj x
  have horient : IsOrientationPreservingCircleHomeo f :=
    (isOrientationPreservingCircleHomeo_iff_exists_bijective f).mpr ⟨L, hL_bij, hL_circle⟩
  obtain ⟨M, hM₀, hM⟩ := periodic_continuous_abs_le hF.periodic_deriv hF.continuous_deriv
  let K : ℝ := max D (2 * M / d ^ θ)
  have hK₀ : 0 ≤ K := le_max_of_le_left hD₀.le
  refine ⟨hθ₀, hθ₁, horient, F, hF, hF_pos, K.toNNReal,
    holderWith_real_of_le hK₀ hθ₀.le fun x y ↦ ?_⟩
  rcases lt_or_ge |x - y| d with hlt | hge
  · exact (hloc x y hlt).trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (Real.rpow_nonneg (abs_nonneg _) _))
  · have hpow : d ^ θ ≤ |x - y| ^ θ := Real.rpow_le_rpow hd₀.le hge hθ₀.le
    have hd_pow : 0 < d ^ θ := Real.rpow_pos_of_pos hd₀ θ
    calc |deriv F x - deriv F y|
        ≤ |deriv F x| + |deriv F y| := abs_sub _ _
      _ ≤ M + M := add_le_add (hM x) (hM y)
      _ = (2 * M / d ^ θ) * d ^ θ := by
          rw [← two_mul]
          exact (div_mul_cancel₀ _ hd_pow.ne').symm
      _ ≤ K * |x - y| ^ θ :=
          mul_le_mul (le_max_right _ _) hpow (Real.rpow_nonneg hd₀.le _) hK₀

/-- Lowering the Hölder exponent: `IsC1HolderCircleDiffeo θ f` implies `IsC1HolderCircleDiffeo θ' f`
for every `0 < θ' ≤ θ`. -/
theorem IsC1HolderCircleDiffeo.of_le {θ θ' : ℝ} {f : UnitAddCircle → UnitAddCircle}
    (hf : IsC1HolderCircleDiffeo θ f) (hθ'₀ : 0 < θ') (hθ'θ : θ' ≤ θ) :
    IsC1HolderCircleDiffeo θ' f := by
  obtain ⟨hθ₀, hθ₁, horient, F, hF, hF_pos, C, hC⟩ := hf
  obtain ⟨M, hM₀, hM⟩ := periodic_continuous_abs_le hF.periodic_deriv hF.continuous_deriv
  let K : ℝ := max (C : ℝ) (2 * M)
  have hK₀ : 0 ≤ K := le_max_of_le_left C.coe_nonneg
  refine ⟨hθ'₀, hθ'θ.trans hθ₁, horient, F, hF, hF_pos, K.toNNReal,
    holderWith_real_of_le hK₀ hθ'₀.le fun x y ↦ ?_⟩
  rcases le_or_gt |x - y| 1 with hle | hgt
  · have hd := hC.dist_le x y
    rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal θ hθ₀.le] at hd
    have hpow : |x - y| ^ θ ≤ |x - y| ^ θ' := by
      rcases eq_or_lt_of_le (abs_nonneg (x - y)) with ha0 | ha_pos
      · rw [← ha0, Real.zero_rpow hθ₀.ne', Real.zero_rpow hθ'₀.ne']
      · exact Real.rpow_le_rpow_of_exponent_ge ha_pos hle hθ'θ
    calc |deriv F x - deriv F y|
        ≤ (C : ℝ) * |x - y| ^ θ := hd
      _ ≤ K * |x - y| ^ θ' := mul_le_mul (le_max_left _ _) hpow
          (Real.rpow_nonneg (abs_nonneg _) _) hK₀
  · have h1 : 1 ≤ |x - y| ^ θ' := Real.one_le_rpow hgt.le hθ'₀.le
    calc |deriv F x - deriv F y|
        ≤ |deriv F x| + |deriv F y| := abs_sub _ _
      _ ≤ M + M := add_le_add (hM x) (hM y)
      _ = (2 * M) * 1 := by ring
      _ ≤ K * |x - y| ^ θ' := mul_le_mul (le_max_right _ _) h1 zero_le_one hK₀

/-- The inverse homeomorphism of a $C^{1+\theta}$ circle diffeomorphism is again a $C^{1+\theta}$
circle diffeomorphism. -/
theorem IsC1HolderCircleDiffeo.symm {θ : ℝ} {f : UnitAddCircle → UnitAddCircle}
    (hf : IsC1HolderCircleDiffeo θ f) :
    IsC1HolderCircleDiffeo θ (hf.isOrientationPreservingCircleHomeo.toHomeomorph.symm) := by
  obtain ⟨hθ₀, hθ₁, horient, F, hF, hF_pos, C, hC⟩ := hf
  let G : ℝ → ℝ := liftSymm F
  let finv : UnitAddCircle → UnitAddCircle := horient.toHomeomorph.symm
  have hmono := hF.strictMono hF_pos
  have hsurj := hF.surjective hF_pos
  have hG_mono := strictMono_liftSymm hmono hsurj
  have hG_cont := continuous_liftSymm hmono hsurj
  have hG_add_one : ∀ y : ℝ, G (y + 1) = G y + 1 := fun y ↦ by
    simpa only [Nat.cast_one] using liftSymm_add_nat (p := 1) hmono hsurj hF.map_add_one y
  have hG_surj : Surjective G := fun x ↦ ⟨F x, liftSymm_apply_self hmono x⟩
  have hG_semiconj : Semiconj ((↑) : ℝ → UnitAddCircle) G finv := fun y ↦ by
    have hfG : f ((G y : ℝ) : UnitAddCircle) = (y : UnitAddCircle) := by
      rw [← hF.toIsCircleMapLift.semiconj (G y), apply_liftSymm hsurj y]
    have hcoe : ⇑horient.toHomeomorph = f := horient.coe_toHomeomorph
    calc ((G y : ℝ) : UnitAddCircle)
        = finv (horient.toHomeomorph ((G y : ℝ) : UnitAddCircle)) :=
          (horient.toHomeomorph.symm_apply_apply _).symm
      _ = finv (f ((G y : ℝ) : UnitAddCircle)) := by rw [hcoe]
      _ = finv (y : UnitAddCircle) := by rw [hfG]
  have hG_c1 : IsCircleC1Lift 1 G finv := by
    refine ⟨⟨hG_cont, hG_semiconj⟩, ?_, contDiff_liftSymm hF hF_pos⟩
    have hdeg := eq_circleLiftDegree_of_map_add_one (d := 1) fun y ↦ by
      simpa only [Int.cast_one] using hG_add_one y
    exact hdeg.symm
  let LG : CircleDeg1Lift :=
    { toFun := G
      monotone' := hG_mono.monotone
      map_add_one' := hG_add_one }
  have hLG_circle : LG.toCircle = finv := by
    ext z
    induction z using QuotientAddGroup.induction_on with | H y =>
    rw [CircleDeg1Lift.toCircle_coe]
    change (G y : UnitAddCircle) = finv ↑y
    exact hG_semiconj y
  have hG_orient : IsOrientationPreservingCircleHomeo finv :=
    (isOrientationPreservingCircleHomeo_iff_exists_bijective finv).mpr
      ⟨LG, ⟨hG_mono.injective, hG_surj⟩, hLG_circle⟩
  have hderiv_G : ∀ y : ℝ, deriv G y = (deriv F (G y))⁻¹ := fun y ↦
    (hasDerivAt_liftSymm hF hF_pos y).deriv
  have hG_pos : ∀ y : ℝ, 0 < deriv G y := fun y ↦ by
    rw [hderiv_G y]
    exact inv_pos.mpr (hF_pos (G y))
  obtain ⟨m, hm₀, hm⟩ := periodic_continuous_pos_min hF.periodic_deriv hF.continuous_deriv hF_pos
  have hG_lip : ∀ y₁ y₂ : ℝ, |G y₁ - G y₂| ≤ m⁻¹ * |y₁ - y₂| := fun y₁ y₂ ↦ by
    rcases lt_trichotomy y₁ y₂ with hlt | rfl | hgt
    · obtain ⟨η, -, hslope⟩ := exists_hasDerivAt_eq_slope G (fun y ↦ (deriv F (G y))⁻¹) hlt
        hG_cont.continuousOn fun y _ ↦ hasDerivAt_liftSymm hF hF_pos y
      have hderiv_le : (deriv F (G η))⁻¹ ≤ m⁻¹ := inv_anti₀ hm₀ (hm (G η))
      have hdiff_pos : 0 < y₂ - y₁ := sub_pos.mpr hlt
      have hG_diff : G y₂ - G y₁ = (deriv F (G η))⁻¹ * (y₂ - y₁) :=
        ((eq_div_iff hdiff_pos.ne').mp hslope).symm
      rw [abs_sub_comm y₁ y₂, abs_sub_comm (G y₁) (G y₂), abs_of_pos hdiff_pos,
        abs_of_pos (sub_pos.mpr (hG_mono hlt)), hG_diff]
      exact mul_le_mul_of_nonneg_right hderiv_le hdiff_pos.le
    · simp
    · obtain ⟨η, -, hslope⟩ := exists_hasDerivAt_eq_slope G (fun y ↦ (deriv F (G y))⁻¹) hgt
        hG_cont.continuousOn fun y _ ↦ hasDerivAt_liftSymm hF hF_pos y
      have hderiv_le : (deriv F (G η))⁻¹ ≤ m⁻¹ := inv_anti₀ hm₀ (hm (G η))
      have hdiff_pos : 0 < y₁ - y₂ := sub_pos.mpr hgt
      have hG_diff : G y₁ - G y₂ = (deriv F (G η))⁻¹ * (y₁ - y₂) :=
        ((eq_div_iff hdiff_pos.ne').mp hslope).symm
      rw [abs_of_pos hdiff_pos, abs_of_pos (sub_pos.mpr (hG_mono hgt)), hG_diff]
      exact mul_le_mul_of_nonneg_right hderiv_le hdiff_pos.le
  let K : ℝ := (C : ℝ) * (m⁻¹) ^ (θ + 2)
  have hK₀ : 0 ≤ K := by positivity
  refine ⟨hθ₀, hθ₁, hG_orient, G, hG_c1, hG_pos, K.toNNReal,
    holderWith_real_of_le hK₀ hθ₀.le fun y₁ y₂ ↦ ?_⟩
  have h1 := hF_pos (G y₁)
  have h2 := hF_pos (G y₂)
  have hinv_diff : |(deriv F (G y₁))⁻¹ - (deriv F (G y₂))⁻¹| =
      |deriv F (G y₁) - deriv F (G y₂)| / (deriv F (G y₁) * deriv F (G y₂)) := by
    rw [inv_sub_inv h1.ne' h2.ne', abs_div, abs_sub_comm, abs_of_pos (mul_pos h1 h2)]
  have hhold_F := hC.dist_le (G y₁) (G y₂)
  rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal θ hθ₀.le] at hhold_F
  have hG_pow : |G y₁ - G y₂| ^ θ ≤ (m⁻¹ * |y₁ - y₂|) ^ θ :=
    Real.rpow_le_rpow (abs_nonneg _) (hG_lip y₁ y₂) hθ₀.le
  have hm_sq : m * m ≤ deriv F (G y₁) * deriv F (G y₂) :=
    mul_le_mul (hm _) (hm _) hm₀.le h1.le
  have hm_pow : (m⁻¹) ^ θ / (m * m) = (m⁻¹) ^ (θ + 2) := by
    rw [Real.rpow_add (inv_pos.mpr hm₀), Real.rpow_two, inv_pow, sq, div_eq_mul_inv]
  rw [hderiv_G y₁, hderiv_G y₂, hinv_diff]
  calc |deriv F (G y₁) - deriv F (G y₂)| / (deriv F (G y₁) * deriv F (G y₂))
      ≤ ((C : ℝ) * (m⁻¹ * |y₁ - y₂|) ^ θ) / (m * m) :=
        div_le_div₀ (by positivity)
          (hhold_F.trans (mul_le_mul_of_nonneg_left hG_pow C.coe_nonneg))
          (mul_pos hm₀ hm₀) hm_sq
    _ = ((C : ℝ) * ((m⁻¹) ^ θ / (m * m))) * |y₁ - y₂| ^ θ := by
        rw [Real.mul_rpow (inv_pos.mpr hm₀).le (abs_nonneg _)]; ring
    _ = K * |y₁ - y₂| ^ θ := by rw [hm_pow]

/-- Every rigid rotation `circleRotation α` is an orientation-preserving $C^{1+\theta}$ circle
diffeomorphism for all `0 < θ ≤ 1`. -/
theorem isC1HolderCircleDiffeo_circleRotation {θ : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ ≤ 1) (α : ℝ) :
    IsC1HolderCircleDiffeo θ (circleRotation α) := by
  have hderiv : deriv (fun x : ℝ ↦ α + x) = fun _ ↦ 1 := funext fun x ↦ by
    have hd : HasDerivAt (fun t : ℝ ↦ α + t) 1 x := by
      simpa using (hasDerivAt_id x).const_add α
    exact hd.deriv
  refine ⟨hθ₀, hθ₁, isOrientationPreservingCircleHomeo_circleRotation α,
    fun x : ℝ ↦ α + x, ?_, fun x ↦ by rw [hderiv]; exact zero_lt_one, 0, ?_⟩
  · have hdeg := isCircleDeg1MapLift_circleRotation α
    refine ⟨hdeg.toIsCircleMapLift, hdeg.circleLiftDegree_eq_one,
      contDiff_const.add contDiff_id⟩
  · rw [hderiv]
    exact HolderWith.const

/-- Negative witness: `circleMulMap 2` is not a $C^{1+\theta}$ circle diffeomorphism (it fails
injectivity on `UnitAddCircle`). -/
theorem not_isC1HolderCircleDiffeo_circleMulMap_two (θ : ℝ) :
    ¬ IsC1HolderCircleDiffeo θ (circleMulMap 2) := by
  intro hf
  have hinj := hf.isOrientationPreservingCircleHomeo.2.1.1
  have h12 : ((1 / 2 : ℝ) : UnitAddCircle) ≠ (0 : UnitAddCircle) := by
    intro h0
    obtain ⟨k, hk⟩ := (UnitAddCircle.coe_eq_coe_iff_exists_int_sub (1 / 2) 0).mp
      (by simpa using h0)
    have h1 : (0 : ℤ) < k := by exact_mod_cast (by linarith [hk] : (0 : ℝ) < (k : ℝ))
    have h2 : k < (1 : ℤ) := by exact_mod_cast (by linarith [hk] : (k : ℝ) < 1)
    omega
  apply h12
  apply hinj
  rw [circleMulMap_coe, circleMulMap_zero]
  norm_num

/-- Negative witness: no circle map satisfies `IsC1HolderCircleDiffeo θ f` for `θ ≤ 0`. -/
theorem not_isC1HolderCircleDiffeo_nonpos {θ : ℝ} (hθ : θ ≤ 0)
    (f : UnitAddCircle → UnitAddCircle) : ¬ IsC1HolderCircleDiffeo θ f :=
  fun hf ↦ hθ.not_gt hf.pos

end Dynamics
