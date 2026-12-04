module

public import PaperLib.Topology.SurfaceMappingClass.CurveSystem.BicollarIntersection

import Mathlib.Topology.Homotopy.Lifting

/-!
# Genus-2 Double Punctured Torus and Essentiality of the Separating Neck Curve

Explicit compact orientable genus-`2` surface `TopologicalSpace.DoublePuncturedTorus`, obtained by
attaching two copies of the punctured torus `TopologicalSpace.puncturedTorusSet` along their
boundary circles to the two ends of the neck cylinder `Circle × I`, together with the separating
neck midline `TopologicalSpace.doublePuncturedTorusSeam`, its canonical transverse bicollar
`TopologicalSpace.doublePuncturedTorusSeamBicollar`, retraction to the figure-eight wedge
`TopologicalSpace.figureEightSpace`, and a proof under standard Lean axioms of
`TopologicalSpace.isEssentialSimpleClosedCurve_doublePuncturedTorusSeam` via a 3-sheeted
covering space of `S¹ ∨ S¹` detecting `[a, b] ≠ 1`.

## Main declarations

- `TopologicalSpace.circleRadial`, `TopologicalSpace.continuous_circleRadial`,
  `TopologicalSpace.circleRadial_range`, `TopologicalSpace.circleRadial_lt_one_iff`
- `TopologicalSpace.puncturedTorusSet`, `TopologicalSpace.mem_puncturedTorusSet_iff`,
  `TopologicalSpace.puncturedTorusBoundary`, `TopologicalSpace.mem_puncturedTorusBoundary_iff`,
  `TopologicalSpace.isClosed_puncturedTorusSet`
- `TopologicalSpace.circleHalf`, `TopologicalSpace.seamParamMap`,
  `TopologicalSpace.seamParamMap_apply`, `TopologicalSpace.circleHalf_re_pos`,
  `TopologicalSpace.circleHalf_im_of_abs_le_one`, `TopologicalSpace.seamParamMap_mem_boundary`,
  `TopologicalSpace.seamParamMap_injective`
- `TopologicalSpace.doublePuncturedTorusCoord`, `TopologicalSpace.DoublePuncturedTorus`,
  `TopologicalSpace.doublePuncturedTorusMk`, `TopologicalSpace.doublePuncturedTorusCoordMap`,
  `TopologicalSpace.doublePuncturedTorusCoordMap_mk_inr`,
  `TopologicalSpace.doublePuncturedTorusCoordMap_mk_inl`,
  `TopologicalSpace.doublePuncturedTorusCoordMap_injective`,
  `TopologicalSpace.doublePuncturedTorusCoordMap_fst_mem`
- `TopologicalSpace.doublePuncturedTorusSeam`, `TopologicalSpace.mem_doublePuncturedTorusSeam_iff`,
  `TopologicalSpace.doublePuncturedTorusSeamEquiv`,
  `TopologicalSpace.doublePuncturedTorusSeamEquiv_apply`,
  `TopologicalSpace.doublePuncturedTorusSeamBicollar`,
  `TopologicalSpace.doublePuncturedTorusSeamBicollar_apply`,
  `TopologicalSpace.mem_doublePuncturedTorusSeamBicollar_interior_iff`
- `TopologicalSpace.figureEightSpace`, `TopologicalSpace.mem_figureEightSpace_iff`,
  `TopologicalSpace.isEssentialSimpleClosedCurve_doublePuncturedTorusSeam`
-/

public section

noncomputable section

open Real Set Topology
open scoped unitInterval

namespace TopologicalSpace

/-! ### 1. Radial Coordinate and Punctured Torus Pieces -/

private lemma continuous_circleExp : Continuous Circle.exp := by fun_prop

private lemma circle_exp_pi : Circle.exp π = (-1 : Circle) :=
  Circle.coe_injective Complex.exp_pi_mul_I

/-- Continuous radial distance function on `Circle` rising from `0` at `1` to `2` at `-1`. -/
@[expose] def circleRadial (a : Circle) : ℝ :=
  if 0 ≤ (a : ℂ).re then |(a : ℂ).im| else 2 - |(a : ℂ).im|

/-- Definitional unfolding of `circleRadial`. -/
theorem circleRadial_def (a : Circle) :
    circleRadial a = if 0 ≤ (a : ℂ).re then |(a : ℂ).im| else 2 - |(a : ℂ).im| := rfl

/-- Simplification of `circleRadial` on the closed right half-circle `0 ≤ (a : ℂ).re`. -/
@[simp]
theorem circleRadial_of_re_nonneg {a : Circle} (ha : 0 ≤ (a : ℂ).re) :
    circleRadial a = |(a : ℂ).im| := by
  simp only [circleRadial, ite_eq_left_iff]; exact fun h ↦ absurd ha h

/-- Simplification of `circleRadial` on the open left half-circle `(a : ℂ).re < 0`. -/
@[simp]
theorem circleRadial_of_re_neg {a : Circle} (ha : (a : ℂ).re < 0) :
    circleRadial a = 2 - |(a : ℂ).im| := by
  simp only [circleRadial, ite_eq_right_iff]; exact fun h ↦ absurd ha (not_lt.mpr h)

/-- Continuity of `circleRadial`. -/
theorem continuous_circleRadial : Continuous circleRadial := by
  let S₁ : Set Circle := {a | 0 ≤ (a : ℂ).re}
  let S₂ : Set Circle := {a | (a : ℂ).re ≤ 0}
  have hS₁ : IsClosed S₁ :=
    isClosed_le continuous_const (Complex.continuous_re.comp continuous_subtype_val)
  have hS₂ : IsClosed S₂ :=
    isClosed_le (Complex.continuous_re.comp continuous_subtype_val) continuous_const
  have hcov : S₁ ∪ S₂ = Set.univ := by
    ext a; simp only [S₁, S₂, Set.mem_union, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    exact le_total 0 (a : ℂ).re
  have h1 : ContinuousOn circleRadial S₁ :=
    ((Complex.continuous_im.comp continuous_subtype_val).abs).continuousOn.congr fun a ha ↦
      circleRadial_of_re_nonneg ha
  have h2 : ContinuousOn circleRadial S₂ :=
    (continuous_const.sub
      ((Complex.continuous_im.comp continuous_subtype_val).abs)).continuousOn.congr
      fun a ha ↦ by
        have ha' : (a : ℂ).re ≤ 0 := ha; change circleRadial a = 2 - |(a : ℂ).im|
        rcases eq_or_lt_of_le ha' with h0 | h0
        · have ha_norm : ‖(a : ℂ)‖ = 1 := Circle.norm_coe a
          have hsq : (a : ℂ).re ^ 2 + (a : ℂ).im ^ 2 = 1 := by
            have := Complex.sq_norm (a : ℂ); rw [ha_norm, one_pow, Complex.normSq_apply] at this
            nlinarith [sq (a : ℂ).re, sq (a : ℂ).im]
          have him : |(a : ℂ).im| = 1 := by
            rw [h0, zero_pow two_ne_zero, zero_add] at hsq
            rcases sq_eq_one_iff.mp hsq with h | h <;> simp [h]
          rw [circleRadial_of_re_nonneg h0.ge, him]; norm_num
        · exact circleRadial_of_re_neg h0
  exact continuousOn_univ.mp (hcov ▸ h1.union_of_isClosed h2 hS₁ hS₂)

/-- Bounds `0 ≤ circleRadial a ≤ 2`. -/
theorem circleRadial_range (a : Circle) : 0 ≤ circleRadial a ∧ circleRadial a ≤ 2 := by
  have him : |(a : ℂ).im| ≤ 1 := (Complex.abs_im_le_norm _).trans_eq (Circle.norm_coe a)
  dsimp only [circleRadial]; split_ifs <;> constructor <;> linarith [abs_nonneg (a : ℂ).im]

/-- Characterization `circleRadial a < 1 ↔ 0 < (a : ℂ).re`. -/
theorem circleRadial_lt_one_iff {a : Circle} : circleRadial a < 1 ↔ 0 < (a : ℂ).re := by
  have hsq : (a : ℂ).re ^ 2 + (a : ℂ).im ^ 2 = 1 := by
    have := Complex.sq_norm (a : ℂ); rw [Circle.norm_coe, one_pow, Complex.normSq_apply] at this
    nlinarith [sq (a : ℂ).re, sq (a : ℂ).im]
  dsimp only [circleRadial]; split_ifs with hre
  · refine ⟨fun him ↦ ?_, fun h0 ↦ ?_⟩
    · have hre_sq : 0 < (a : ℂ).re ^ 2 := by nlinarith [sq_abs (a : ℂ).im, abs_nonneg (a : ℂ).im]
      rcases eq_or_lt_of_le hre with h0 | h0
      · rw [← h0] at hre_sq; norm_num at hre_sq
      · exact h0
    · have him_sq : (a : ℂ).im ^ 2 < 1 := by nlinarith [sq_pos_iff.mpr h0.ne']
      exact abs_lt.mpr ⟨by nlinarith, by nlinarith⟩
  · have him : |(a : ℂ).im| ≤ 1 := (Complex.abs_im_le_norm _).trans_eq (Circle.norm_coe a)
    exact ⟨fun h ↦ by linarith, fun h ↦ absurd h.le hre⟩

/-- The punctured torus `Circle × Circle` minus the open `circleRadial`-ball of radius `1 / 2`
around `(1, 1)`. -/
@[expose] def puncturedTorusSet : Set (Circle × Circle) :=
  {p | 1 / 4 ≤ circleRadial p.1 ^ 2 + circleRadial p.2 ^ 2}

/-- Membership characterization for `puncturedTorusSet`. -/
@[simp, grind =]
theorem mem_puncturedTorusSet_iff {p : Circle × Circle} :
    p ∈ puncturedTorusSet ↔ 1 / 4 ≤ circleRadial p.1 ^ 2 + circleRadial p.2 ^ 2 := Iff.rfl

/-- The boundary circle `∂P` of `puncturedTorusSet`. -/
@[expose] def puncturedTorusBoundary : Set (Circle × Circle) :=
  {p | circleRadial p.1 ^ 2 + circleRadial p.2 ^ 2 = 1 / 4}

/-- Membership characterization for `puncturedTorusBoundary`. -/
@[simp, grind =]
theorem mem_puncturedTorusBoundary_iff {p : Circle × Circle} :
    p ∈ puncturedTorusBoundary ↔ circleRadial p.1 ^ 2 + circleRadial p.2 ^ 2 = 1 / 4 := Iff.rfl

/-- `puncturedTorusSet` is closed (and hence compact) in `Circle × Circle`. -/
theorem isClosed_puncturedTorusSet : IsClosed puncturedTorusSet :=
  isClosed_le continuous_const
    (((continuous_circleRadial.comp continuous_fst).pow 2).add
      ((continuous_circleRadial.comp continuous_snd).pow 2))

private lemma re_pos_of_mem_boundary {p : Circle × Circle} (hp : p ∈ puncturedTorusBoundary) :
    0 < (p.1 : ℂ).re ∧ 0 < (p.2 : ℂ).re := by
  rw [mem_puncturedTorusBoundary_iff] at hp
  exact ⟨circleRadial_lt_one_iff.mp (by
      nlinarith [(circleRadial_range p.1).1, sq_nonneg (circleRadial p.2)]),
    circleRadial_lt_one_iff.mp (by
      nlinarith [(circleRadial_range p.2).1, sq_nonneg (circleRadial p.1)])⟩

/-- Clamped half-coordinate circle lift `ℝ → Circle` parameterizing `puncturedTorusBoundary`. -/
@[expose] noncomputable def circleHalf (t : ℝ) : Circle :=
  let y := max (-1 / 2) (min (1 / 2) (t / 2))
  ⟨(Real.sqrt (1 - y ^ 2) : ℂ) + Complex.I * (y : ℂ), by
    have hy1 : -1 / 2 ≤ y := le_max_left _ _
    have hy2 : y ≤ 1 / 2 := max_le (by norm_num) (min_le_left _ _)
    have hy : y ^ 2 ≤ 1 / 4 := by nlinarith
    change (Real.sqrt (1 - y ^ 2) : ℂ) + Complex.I * (y : ℂ) ∈ Metric.sphere (0 : ℂ) 1
    have hre :
        ((Real.sqrt (1 - y ^ 2) : ℂ) + Complex.I * (y : ℂ)).re = Real.sqrt (1 - y ^ 2) := by
      simp
    have him : ((Real.sqrt (1 - y ^ 2) : ℂ) + Complex.I * (y : ℂ)).im = y := by simp
    rw [mem_sphere_zero_iff_norm, Complex.norm_def, Real.sqrt_eq_one, Complex.normSq_apply,
      hre, him, ← sq, ← sq, Real.sq_sqrt (by linarith : 0 ≤ 1 - y ^ 2)]; ring⟩

/-- Real part of `circleHalf t`. -/
@[simp]
theorem circleHalf_re (t : ℝ) :
    (circleHalf t : ℂ).re = Real.sqrt (1 - (max (-1 / 2) (min (1 / 2) (t / 2))) ^ 2) := by
  dsimp only [circleHalf]; simp

/-- Imaginary part of `circleHalf t`. -/
@[simp]
theorem circleHalf_im (t : ℝ) :
    (circleHalf t : ℂ).im = max (-1 / 2) (min (1 / 2) (t / 2)) := by
  dsimp only [circleHalf]; simp

/-- Boundary parametrization of `puncturedTorusBoundary`. -/
@[expose] def seamParamMap (z : Circle) : Circle × Circle :=
  (circleHalf (z : ℂ).re, circleHalf (z : ℂ).im)

/-- Definitional evaluation of `seamParamMap`. -/
@[simp, grind =]
theorem seamParamMap_apply (z : Circle) :
    seamParamMap z = (circleHalf (z : ℂ).re, circleHalf (z : ℂ).im) := rfl

private lemma continuous_seamParamMap : Continuous seamParamMap := by
  let y : ℝ → ℝ := fun t ↦ max (-1 / 2) (min (1 / 2) (t / 2))
  let f : ℝ → ℂ := fun t ↦
    (Real.sqrt (1 - y t ^ 2) : ℂ) + Complex.I * (y t : ℂ)
  have hf : Continuous f := by fun_prop
  have hch : Continuous circleHalf := by
    change Continuous fun t ↦ (⟨f t, (circleHalf t).2⟩ : Circle)
    exact hf.subtype_mk (fun t ↦ (circleHalf t).2)
  exact (hch.comp (Complex.continuous_re.comp continuous_subtype_val)).prodMk
    (hch.comp (Complex.continuous_im.comp continuous_subtype_val))

/-- Every image point `circleHalf t` lies strictly in the right half-circle. -/
theorem circleHalf_re_pos (t : ℝ) : 0 < (circleHalf t : ℂ).re := by
  let y := max (-1 / 2) (min (1 / 2) (t / 2))
  have hre : (circleHalf t : ℂ).re = Real.sqrt (1 - y ^ 2) := by dsimp only [circleHalf, y]; simp
  have hy1 : -1 / 2 ≤ y := le_max_left _ _
  have hy2 : y ≤ 1 / 2 := max_le (by norm_num) (min_le_left _ _)
  have hsq : y ^ 2 ≤ 1 / 4 := by nlinarith
  rw [hre]; exact Real.sqrt_pos.mpr (by linarith)

/-- When `|t| ≤ 1`, `(circleHalf t : ℂ).im = t / 2`. -/
theorem circleHalf_im_of_abs_le_one {t : ℝ} (ht : |t| ≤ 1) :
    (circleHalf t : ℂ).im = t / 2 := by
  have h1 : -1 / 2 ≤ t / 2 := by linarith [(abs_le.mp ht).1]
  have h2 : t / 2 ≤ 1 / 2 := by linarith [(abs_le.mp ht).2]
  dsimp only [circleHalf]; rw [min_eq_right h2, max_eq_right h1]; simp

/-- `seamParamMap` takes values in `puncturedTorusBoundary`. -/
theorem seamParamMap_mem_boundary (z : Circle) : seamParamMap z ∈ puncturedTorusBoundary := by
  have hr := (Complex.abs_re_le_norm (z : ℂ)).trans_eq (Circle.norm_coe z)
  have hi := (Complex.abs_im_le_norm (z : ℂ)).trans_eq (Circle.norm_coe z)
  have hnorm : (z : ℂ).re ^ 2 + (z : ℂ).im ^ 2 = 1 := by
    have := Complex.sq_norm (z : ℂ); rw [Circle.norm_coe, one_pow, Complex.normSq_apply] at this
    nlinarith [sq (z : ℂ).re, sq (z : ℂ).im]
  rw [mem_puncturedTorusBoundary_iff, seamParamMap_apply,
    circleRadial_of_re_nonneg (circleHalf_re_pos _).le,
    circleRadial_of_re_nonneg (circleHalf_re_pos _).le,
    sq_abs, sq_abs, circleHalf_im_of_abs_le_one hr, circleHalf_im_of_abs_le_one hi]; nlinarith

/-- Injectivity of `seamParamMap`. -/
theorem seamParamMap_injective : Function.Injective seamParamMap := fun z₁ z₂ heq ↦ by
  have h1 := congrArg (fun p : Circle × Circle ↦ (p.1 : ℂ).im) heq
  have h2 := congrArg (fun p : Circle × Circle ↦ (p.2 : ℂ).im) heq
  rw [seamParamMap_apply, seamParamMap_apply,
    circleHalf_im_of_abs_le_one ((Complex.abs_re_le_norm _).trans_eq (Circle.norm_coe z₁)),
    circleHalf_im_of_abs_le_one ((Complex.abs_re_le_norm _).trans_eq (Circle.norm_coe z₂))] at h1
  rw [seamParamMap_apply, seamParamMap_apply,
    circleHalf_im_of_abs_le_one ((Complex.abs_im_le_norm _).trans_eq (Circle.norm_coe z₁)),
    circleHalf_im_of_abs_le_one ((Complex.abs_im_le_norm _).trans_eq (Circle.norm_coe z₂))] at h2
  exact Subtype.ext (Complex.ext (by linarith) (by linarith))

/-! ### 2. Glued Genus-2 Surface `DoublePuncturedTorus` and Neck Bicollar -/

/-- Ambient coordinate map gluing two punctured tori to the ends of `Circle × I`. -/
@[expose] def doublePuncturedTorusCoord :
    (Bool × puncturedTorusSet) ⊕ (Circle × I) → (Circle × Circle) × ℝ
  | Sum.inl (false, p) => (p.1, -1 - (circleRadial p.1.1 ^ 2 + circleRadial p.1.2 ^ 2 - 1 / 4))
  | Sum.inl (true, p) => (p.1, 1 + (circleRadial p.1.1 ^ 2 + circleRadial p.1.2 ^ 2 - 1 / 4))
  | Sum.inr (z, s) => (seamParamMap z, 2 * (s : ℝ) - 1)

private lemma continuous_doublePuncturedTorusCoord : Continuous doublePuncturedTorusCoord := by
  let δ : Circle × Circle → ℝ := fun p ↦ circleRadial p.1 ^ 2 + circleRadial p.2 ^ 2 - 1 / 4
  have hδ : Continuous δ := ((continuous_circleRadial.comp continuous_fst).pow 2).add
    ((continuous_circleRadial.comp continuous_snd).pow 2) |>.sub continuous_const
  refine continuous_sum_dom.mpr ⟨?_, (continuous_seamParamMap.comp continuous_fst).prodMk
    ((continuous_const.mul (continuous_subtype_val.comp continuous_snd)).sub continuous_const)⟩
  have hinl : doublePuncturedTorusCoord ∘ Sum.inl = fun x : Bool × puncturedTorusSet ↦
      (x.2.1, (if x.1 then (1 : ℝ) else -1) + (if x.1 then (1 : ℝ) else -1) * δ x.2.1) := by
    ext ⟨b, p⟩ <;> cases b <;> simp [doublePuncturedTorusCoord, δ, sub_eq_add_neg]
  change Continuous (doublePuncturedTorusCoord ∘ Sum.inl); rw [hinl]
  have hbool : Continuous (fun x : Bool × puncturedTorusSet ↦ if x.1 then (1 : ℝ) else -1) :=
    (continuous_of_discreteTopology (f := fun b : Bool ↦ if b then (1 : ℝ) else -1)).comp
      continuous_fst
  exact (continuous_subtype_val.comp continuous_snd).prodMk
    (hbool.add (hbool.mul (hδ.comp (continuous_subtype_val.comp continuous_snd))))

/-- Closed connected orientable surface of genus `2`, constructed by attaching two copies of
`puncturedTorusSet` to the ends `0` and `1` of the neck cylinder `Circle × I`. -/
@[ext]
structure DoublePuncturedTorus where
  /-- Underlying quotient class modulo `Setoid.ker doublePuncturedTorusCoord`. -/
  toQuot : Quotient (Setoid.ker doublePuncturedTorusCoord)

instance : TopologicalSpace DoublePuncturedTorus :=
  TopologicalSpace.induced DoublePuncturedTorus.toQuot inferInstance

/-- Canonical quotient constructor
`(Bool × puncturedTorusSet) ⊕ (Circle × I) → DoublePuncturedTorus`. -/
@[expose] def doublePuncturedTorusMk :
    (Bool × puncturedTorusSet) ⊕ (Circle × I) → DoublePuncturedTorus :=
  fun u ↦ ⟨Quotient.mk (Setoid.ker doublePuncturedTorusCoord) u⟩

/-- Continuity of `doublePuncturedTorusMk`. -/
theorem continuous_doublePuncturedTorusMk : Continuous doublePuncturedTorusMk :=
  continuous_induced_rng.mpr (continuous_quotient_mk' (s := Setoid.ker doublePuncturedTorusCoord))

/-- Surjectivity of `doublePuncturedTorusMk`. -/
theorem doublePuncturedTorusMk_surjective : Function.Surjective doublePuncturedTorusMk := fun x ↦ by
  obtain ⟨u, hu⟩ := Quotient.exists_rep x.toQuot
  exact ⟨u, DoublePuncturedTorus.ext hu⟩

private def doublePuncturedTorusEquivQuot :
    DoublePuncturedTorus ≃ₜ Quotient (Setoid.ker doublePuncturedTorusCoord) where
  toFun := DoublePuncturedTorus.toQuot; invFun := DoublePuncturedTorus.mk
  left_inv _ := rfl; right_inv _ := rfl
  continuous_toFun := continuous_induced_dom
  continuous_invFun := continuous_induced_rng.mpr continuous_id

instance : CompactSpace DoublePuncturedTorus :=
  have _ : CompactSpace puncturedTorusSet :=
    isCompact_iff_compactSpace.mp isClosed_puncturedTorusSet.isCompact
  doublePuncturedTorusEquivQuot.symm.compactSpace

/-- Continuous embedding `DoublePuncturedTorus → (Circle × Circle) × ℝ` descending from
`doublePuncturedTorusCoord`. -/
def doublePuncturedTorusCoordMap : C(DoublePuncturedTorus, (Circle × Circle) × ℝ) where
  toFun x := Quotient.lift doublePuncturedTorusCoord (fun _ _ h ↦ h) x.toQuot
  continuous_toFun :=
    (continuous_quot_lift _ continuous_doublePuncturedTorusCoord).comp continuous_induced_dom

/-- Evaluation of `doublePuncturedTorusCoordMap` on the neck cylinder `Sum.inr (z, s)`. -/
@[simp]
theorem doublePuncturedTorusCoordMap_mk_inr (z : Circle) (s : I) :
    doublePuncturedTorusCoordMap (doublePuncturedTorusMk (Sum.inr (z, s))) =
      (seamParamMap z, 2 * (s : ℝ) - 1) := by
  change doublePuncturedTorusCoord (Sum.inr (z, s)) = _; rfl

/-- Evaluation of `doublePuncturedTorusCoordMap` on a punctured torus piece `Sum.inl (b, p)`. -/
@[simp]
theorem doublePuncturedTorusCoordMap_mk_inl (b : Bool) (p : puncturedTorusSet) :
    doublePuncturedTorusCoordMap (doublePuncturedTorusMk (Sum.inl (b, p))) =
      doublePuncturedTorusCoord (Sum.inl (b, p)) := by
  change doublePuncturedTorusCoord (Sum.inl (b, p)) = _; rfl

/-- Evaluation of `doublePuncturedTorusCoordMap` on the `false` punctured torus piece. -/
@[grind =]
theorem doublePuncturedTorusCoordMap_mk_inl_false (p : puncturedTorusSet) :
    doublePuncturedTorusCoordMap (doublePuncturedTorusMk (Sum.inl (false, p))) =
      (p.1, -1 - (circleRadial p.1.1 ^ 2 + circleRadial p.1.2 ^ 2 - 1 / 4)) := by
  rw [doublePuncturedTorusCoordMap_mk_inl]; rfl

/-- Evaluation of `doublePuncturedTorusCoordMap` on the `true` punctured torus piece. -/
@[grind =]
theorem doublePuncturedTorusCoordMap_mk_inl_true (p : puncturedTorusSet) :
    doublePuncturedTorusCoordMap (doublePuncturedTorusMk (Sum.inl (true, p))) =
      (p.1, 1 + (circleRadial p.1.1 ^ 2 + circleRadial p.1.2 ^ 2 - 1 / 4)) := by
  rw [doublePuncturedTorusCoordMap_mk_inl]; rfl

/-- Injectivity of `doublePuncturedTorusCoordMap`. -/
theorem doublePuncturedTorusCoordMap_injective :
    Function.Injective doublePuncturedTorusCoordMap := fun x y h ↦ by
  obtain ⟨u, rfl⟩ := doublePuncturedTorusMk_surjective x
  obtain ⟨v, rfl⟩ := doublePuncturedTorusMk_surjective y
  exact DoublePuncturedTorus.ext (Quotient.sound h)

/-- Point identification in `DoublePuncturedTorus` via `doublePuncturedTorusCoordMap`. -/
@[simp]
theorem doublePuncturedTorusMk_eq_iff {u v : (Bool × puncturedTorusSet) ⊕ (Circle × I)} :
    doublePuncturedTorusMk u = doublePuncturedTorusMk v ↔
      doublePuncturedTorusCoord u = doublePuncturedTorusCoord v :=
  ⟨congrArg doublePuncturedTorusCoordMap, fun h ↦ DoublePuncturedTorus.ext (Quotient.sound h)⟩

instance : T2Space DoublePuncturedTorus :=
  T2Space.of_injective_continuous doublePuncturedTorusCoordMap_injective
    doublePuncturedTorusCoordMap.continuous

/-- The separating neck-midline curve `Circle × {1 / 2}` in `DoublePuncturedTorus`. -/
@[expose] def doublePuncturedTorusSeam : Set DoublePuncturedTorus :=
  {x | (doublePuncturedTorusCoordMap x).2 = 0}

/-- Membership characterization for `doublePuncturedTorusSeam`. -/
@[simp, grind =]
theorem mem_doublePuncturedTorusSeam_iff {x : DoublePuncturedTorus} :
    x ∈ doublePuncturedTorusSeam ↔ (doublePuncturedTorusCoordMap x).2 = 0 := Iff.rfl

private lemma seam_exists_param (c : doublePuncturedTorusSeam) :
    ∃ z : Circle,
      c.1 = doublePuncturedTorusMk (Sum.inr (z, ⟨1 / 2, by norm_num, by norm_num⟩)) := by
  obtain ⟨u, hu⟩ := doublePuncturedTorusMk_surjective c.1
  have h0 : (doublePuncturedTorusCoordMap (doublePuncturedTorusMk u)).2 = 0 := by rw [hu]; exact c.2
  rcases u with ⟨b, p⟩ | ⟨z, s⟩
  · have hp : 1 / 4 ≤ circleRadial p.1.1 ^ 2 + circleRadial p.1.2 ^ 2 := p.2
    rw [doublePuncturedTorusCoordMap_mk_inl] at h0
    cases b <;> dsimp only [doublePuncturedTorusCoord] at h0 <;> linarith
  · have hs : s = ⟨1 / 2, by norm_num, by norm_num⟩ := Subtype.ext (by
      rw [doublePuncturedTorusCoordMap_mk_inr] at h0; linarith)
    exact ⟨z, by rw [← hu, hs]⟩

private def seamToFun (z : Circle) : doublePuncturedTorusSeam :=
  ⟨doublePuncturedTorusMk (Sum.inr (z, ⟨1 / 2, by norm_num, by norm_num⟩)), by
    rw [mem_doublePuncturedTorusSeam_iff, doublePuncturedTorusCoordMap_mk_inr]; norm_num⟩

private def seamInvFun (c : doublePuncturedTorusSeam) : Circle :=
  let x1 : ℝ := 2 * ((doublePuncturedTorusCoordMap c.1).1.1 : ℂ).im
  let x2 : ℝ := 2 * ((doublePuncturedTorusCoordMap c.1).1.2 : ℂ).im
  ⟨(x1 : ℂ) + Complex.I * (x2 : ℂ), by
    obtain ⟨z, hz⟩ := seam_exists_param c; have hbd := seamParamMap_mem_boundary z
    have hp1 : (doublePuncturedTorusCoordMap c.1).1 = seamParamMap z := by
      rw [hz, doublePuncturedTorusCoordMap_mk_inr]
    rw [← hp1] at hbd; have hre := re_pos_of_mem_boundary hbd
    rw [mem_puncturedTorusBoundary_iff,
      circleRadial_of_re_nonneg hre.1.le,
      circleRadial_of_re_nonneg hre.2.le, sq_abs, sq_abs] at hbd
    have hxre : ((x1 : ℂ) + Complex.I * (x2 : ℂ)).re = x1 := by simp
    have hxim : ((x1 : ℂ) + Complex.I * (x2 : ℂ)).im = x2 := by simp
    change (x1 : ℂ) + Complex.I * (x2 : ℂ) ∈ Metric.sphere (0 : ℂ) 1
    have hx2 : x1 ^ 2 + x2 ^ 2 = 4 * (((doublePuncturedTorusCoordMap c.1).1.1 : ℂ).im ^ 2 +
        ((doublePuncturedTorusCoordMap c.1).1.2 : ℂ).im ^ 2) := by dsimp only [x1, x2]; ring
    rw [mem_sphere_zero_iff_norm, Complex.norm_def, Real.sqrt_eq_one, Complex.normSq_apply,
      hxre, hxim, ← sq, ← sq, hx2, hbd]; norm_num⟩

private lemma seamInvFun_seamToFun (z : Circle) : seamInvFun (seamToFun z) = z := by
  have hr := (Complex.abs_re_le_norm (z : ℂ)).trans_eq (Circle.norm_coe z)
  have hi := (Complex.abs_im_le_norm (z : ℂ)).trans_eq (Circle.norm_coe z)
  apply Circle.coe_injective; apply Complex.ext
  · simp only [seamToFun, seamInvFun, doublePuncturedTorusCoordMap_mk_inr, seamParamMap_apply,
      Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_im, zero_mul, circleHalf_im_of_abs_le_one hr]; ring
  · simp only [seamToFun, seamInvFun, doublePuncturedTorusCoordMap_mk_inr, seamParamMap_apply,
      Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, zero_mul, one_mul, zero_add, circleHalf_im_of_abs_le_one hi]; ring

/-- Canonical parametrization `Circle ≃ₜ doublePuncturedTorusSeam`. -/
def doublePuncturedTorusSeamEquiv : Circle ≃ₜ doublePuncturedTorusSeam where
  toFun := seamToFun
  invFun := seamInvFun
  left_inv := seamInvFun_seamToFun
  right_inv c := by
    obtain ⟨z, hz⟩ := seam_exists_param c; have hc : c = seamToFun z := Subtype.ext hz
    rw [hc, seamInvFun_seamToFun]
  continuous_toFun :=
    (continuous_doublePuncturedTorusMk.comp (continuous_inr.comp
      (continuous_id.prodMk continuous_const))).subtype_mk _
  continuous_invFun := by
    have h : Continuous fun c : doublePuncturedTorusSeam ↦ (seamInvFun c : ℂ) := by
      dsimp only [seamInvFun]; fun_prop
    exact h.subtype_mk (fun c ↦ (seamInvFun c).2)

/-- Evaluation of `doublePuncturedTorusSeamEquiv`. -/
@[simp]
theorem doublePuncturedTorusSeamEquiv_apply (z : Circle) :
    (doublePuncturedTorusSeamEquiv z : DoublePuncturedTorus) =
      doublePuncturedTorusMk (Sum.inr (z, ⟨1 / 2, by norm_num, by norm_num⟩)) := by
  rfl

private def seamBicollarFun : C(doublePuncturedTorusSeam × I, DoublePuncturedTorus) :=
  ⟨fun cs ↦ doublePuncturedTorusMk (Sum.inr (doublePuncturedTorusSeamEquiv.symm cs.1, cs.2)),
    continuous_doublePuncturedTorusMk.comp (continuous_inr.comp
      ((doublePuncturedTorusSeamEquiv.symm.continuous.comp continuous_fst).prodMk
        continuous_snd))⟩

private lemma seamBicollarFun_injective : Function.Injective seamBicollarFun :=
  fun ⟨c₁, s₁⟩ ⟨c₂, s₂⟩ heq ↦ by
    have hcoord := congrArg doublePuncturedTorusCoordMap heq
    dsimp only [seamBicollarFun, ContinuousMap.coe_mk] at hcoord
    rw [doublePuncturedTorusCoordMap_mk_inr, doublePuncturedTorusCoordMap_mk_inr] at hcoord
    exact Prod.ext
      (doublePuncturedTorusSeamEquiv.symm.injective
        (seamParamMap_injective (congrArg Prod.fst hcoord)))
      (Subtype.ext (by have := congrArg Prod.snd hcoord; linarith))

private lemma seamBicollarFun_isOpen :
    IsOpen (seamBicollarFun '' (Set.univ ×ˢ {s : I | 0 < (s : ℝ) ∧ (s : ℝ) < 1})) := by
  have himg : seamBicollarFun '' (Set.univ ×ˢ {s : I | 0 < (s : ℝ) ∧ (s : ℝ) < 1}) =
      {x : DoublePuncturedTorus | |(doublePuncturedTorusCoordMap x).2| < 1} := by
    ext x; constructor
    · rintro ⟨⟨c, s⟩, ⟨_, hs0, hs1⟩, rfl⟩; rw [Set.mem_ofPred_eq]
      dsimp only [seamBicollarFun, ContinuousMap.coe_mk]
      rw [doublePuncturedTorusCoordMap_mk_inr]; exact abs_lt.mpr ⟨by linarith, by linarith⟩
    · intro hx; obtain ⟨u, rfl⟩ := doublePuncturedTorusMk_surjective x
      rcases u with ⟨b, p⟩ | ⟨z, s⟩
      · have hp : 1 / 4 ≤ circleRadial p.1.1 ^ 2 + circleRadial p.1.2 ^ 2 := p.2
        rw [Set.mem_ofPred_eq, doublePuncturedTorusCoordMap_mk_inl] at hx
        cases b <;> dsimp only [doublePuncturedTorusCoord] at hx
        · exact absurd (abs_lt.mp hx).1 (by linarith)
        · exact absurd (abs_lt.mp hx).2 (by linarith)
      · rw [Set.mem_ofPred_eq, doublePuncturedTorusCoordMap_mk_inr] at hx
        refine ⟨(doublePuncturedTorusSeamEquiv z, s),
          ⟨mem_univ _, by linarith [(abs_lt.mp hx).1], by linarith [(abs_lt.mp hx).2]⟩, ?_⟩
        change doublePuncturedTorusMk
          (Sum.inr (doublePuncturedTorusSeamEquiv.symm (doublePuncturedTorusSeamEquiv z), s)) = _
        rw [doublePuncturedTorusSeamEquiv.symm_apply_apply]
  rw [himg]; exact isOpen_lt
    (continuous_abs.comp (continuous_snd.comp doublePuncturedTorusCoordMap.continuous))
    continuous_const

/-- Canonical transverse bicollar around `doublePuncturedTorusSeam` along the neck cylinder. -/
def doublePuncturedTorusSeamBicollar : TransverseBicollar doublePuncturedTorusSeam where
  toContinuousMap := seamBicollarFun
  isClosedEmbedding :=
    have _ : CompactSpace doublePuncturedTorusSeam :=
      doublePuncturedTorusSeamEquiv.compactSpace
    seamBicollarFun.continuous.isClosedEmbedding seamBicollarFun_injective
  isOpen_interior := seamBicollarFun_isOpen
  map_midline c := by
    change (doublePuncturedTorusSeamEquiv (doublePuncturedTorusSeamEquiv.symm c) :
      DoublePuncturedTorus) = c.1
    rw [doublePuncturedTorusSeamEquiv.apply_symm_apply]

/-- Evaluation of `doublePuncturedTorusSeamBicollar` on a pair `(c, s)`. -/
@[simp, grind =]
theorem doublePuncturedTorusSeamBicollar_apply (c : doublePuncturedTorusSeam) (s : I) :
    doublePuncturedTorusSeamBicollar (c, s) =
      doublePuncturedTorusMk (Sum.inr (doublePuncturedTorusSeamEquiv.symm c, s)) := by
  change doublePuncturedTorusMk (Sum.inr (doublePuncturedTorusSeamEquiv.symm c, s)) = _
  rfl

/-- Characterization of the open interior band of `doublePuncturedTorusSeamBicollar`. -/
@[grind =]
theorem mem_doublePuncturedTorusSeamBicollar_interior_iff {x : DoublePuncturedTorus} :
    x ∈ doublePuncturedTorusSeamBicollar.interior ↔
      |(doublePuncturedTorusCoordMap x).2| < 1 := by
  constructor
  · intro hx; obtain ⟨c, s, ⟨hs0, hs1⟩, rfl⟩ :=
      doublePuncturedTorusSeamBicollar.mem_interior_iff.mp hx
    rw [doublePuncturedTorusSeamBicollar_apply, doublePuncturedTorusCoordMap_mk_inr]
    exact abs_lt.mpr ⟨by linarith, by linarith⟩
  · intro hx; obtain ⟨u, rfl⟩ := doublePuncturedTorusMk_surjective x
    rcases u with ⟨b, p⟩ | ⟨z, s⟩
    · have hp : 1 / 4 ≤ circleRadial p.1.1 ^ 2 + circleRadial p.1.2 ^ 2 := p.2
      rw [doublePuncturedTorusCoordMap_mk_inl] at hx
      cases b <;> dsimp only [doublePuncturedTorusCoord] at hx
      · exact absurd (abs_lt.mp hx).1 (by linarith)
      · exact absurd (abs_lt.mp hx).2 (by linarith)
    · rw [doublePuncturedTorusCoordMap_mk_inr] at hx
      refine doublePuncturedTorusSeamBicollar.mem_interior_iff.mpr
        ⟨doublePuncturedTorusSeamEquiv z, s,
          ⟨by linarith [(abs_lt.mp hx).1], by linarith [(abs_lt.mp hx).2]⟩, ?_⟩
      rw [doublePuncturedTorusSeamBicollar_apply, doublePuncturedTorusSeamEquiv.symm_apply_apply]

/-! ### 3. Retraction to the Figure-Eight and 3-Sheeted Covering Obstruction -/

/-- The figure-eight wedge `{(a, b) : Circle × Circle | a = -1 ∨ b = -1}` inside the torus. -/
@[expose] def figureEightSpace : Set (Circle × Circle) := {p | p.1 = -1 ∨ p.2 = -1}

/-- Membership characterization for `figureEightSpace`. -/
@[simp, grind =]
theorem mem_figureEightSpace_iff {p : Circle × Circle} :
    p ∈ figureEightSpace ↔ p.1 = -1 ∨ p.2 = -1 := Iff.rfl

private def retractHalf (p : Circle × Circle) : Circle × Circle :=
  (-1, Circle.exp ((if 0 ≤ (p.2 : ℂ).im then (1 : ℝ) else -1) * π *
    circleRadial p.2 / circleRadial p.1))

private lemma continuousOn_retractHalf :
    ContinuousOn (fun p : puncturedTorusSet ↦ retractHalf p.1)
      {p : puncturedTorusSet | circleRadial p.1.2 ≤ circleRadial p.1.1} := by
  let S : Set puncturedTorusSet := {p | circleRadial p.1.2 ≤ circleRadial p.1.1}
  let S₁ : Set puncturedTorusSet := {p | 0 ≤ (p.1.2 : ℂ).im}
  let S₂ : Set puncturedTorusSet := {p | (p.1.2 : ℂ).im ≤ 0}
  have hS : IsClosed S := isClosed_le
    (continuous_circleRadial.comp (continuous_snd.comp continuous_subtype_val))
    (continuous_circleRadial.comp (continuous_fst.comp continuous_subtype_val))
  have hS₁ : IsClosed S₁ := isClosed_le continuous_const
    (Complex.continuous_im.comp (continuous_subtype_val.comp
      (continuous_snd.comp continuous_subtype_val)))
  have hS₂ : IsClosed S₂ := isClosed_le
    (Complex.continuous_im.comp (continuous_subtype_val.comp
      (continuous_snd.comp continuous_subtype_val))) continuous_const
  have hpos : ∀ p ∈ S, circleRadial p.1.1 ≠ 0 := fun p hp ↦ by
    have hp2 : 1 / 4 ≤ circleRadial p.1.1 ^ 2 + circleRadial p.1.2 ^ 2 := p.2
    have hle : circleRadial p.1.2 ≤ circleRadial p.1.1 := hp
    have hr1 := (circleRadial_range p.1.1).1
    have hr2 := (circleRadial_range p.1.2).1
    nlinarith [sq_nonneg (circleRadial p.1.1), sq_nonneg (circleRadial p.1.2)]
  have hcongr : ∀ sign : ℝ, ContinuousOn (fun p : puncturedTorusSet ↦
      ((-1 : Circle), Circle.exp (sign * π * circleRadial p.1.2 / circleRadial p.1.1))) S :=
    fun sign ↦ ContinuousOn.prodMk continuousOn_const
      (continuous_circleExp.comp_continuousOn ((ContinuousOn.div
        (continuousOn_const.mul (continuous_circleRadial.comp_continuousOn
          (continuous_snd.comp continuous_subtype_val).continuousOn))
        (continuous_circleRadial.comp_continuousOn
          (continuous_fst.comp continuous_subtype_val).continuousOn) hpos)))
  have h1 : ContinuousOn (fun p : puncturedTorusSet ↦ retractHalf p.1) (S ∩ S₁) :=
    ((hcongr 1).mono Set.inter_subset_left).congr fun p hp ↦ by
      simp only [retractHalf]
      split_ifs with h_im
      · rfl
      · exact absurd (show 0 ≤ (p.1.2 : ℂ).im from hp.2) h_im
  have h2 : ContinuousOn (fun p : puncturedTorusSet ↦ retractHalf p.1) (S ∩ S₂) :=
    ((hcongr (-1)).mono Set.inter_subset_left).congr fun p hp ↦ by
      rcases eq_or_lt_of_le (show (p.1.2 : ℂ).im ≤ 0 from hp.2) with him0 | him_neg
      · have hsq : (p.1.2 : ℂ).re ^ 2 = 1 := by
          have := Complex.sq_norm (p.1.2 : ℂ)
          rw [Circle.norm_coe, one_pow, Complex.normSq_apply] at this
          nlinarith [sq (p.1.2 : ℂ).re, him0]
        rcases sq_eq_one_iff.mp hsq with hre1 | hre1
        · have hb1 : p.1.2 = 1 := Subtype.ext (Complex.ext hre1 him0)
          have hu2 : circleRadial p.1.2 = 0 := by
            rw [hb1, circleRadial_of_re_nonneg (by simp)]; simp
          simp only [retractHalf, hu2]; split_ifs <;> simp
        · have hb1 : p.1.2 = -1 := Subtype.ext (Complex.ext hre1 (him0.trans (by simp)))
          have hu2 : circleRadial p.1.2 = 2 := by
            rw [hb1, circleRadial_of_re_neg (by simp)]; simp
          have hu1 : circleRadial p.1.1 = 2 :=
            le_antisymm (circleRadial_range _).2 (hu2 ▸ hp.1)
          simp only [retractHalf]; split_ifs with h_im
          · rw [hu1, hu2]
            congr 1; rw [show (1 : ℝ) * π * 2 / 2 = π by ring,
              show (-1 : ℝ) * π * 2 / 2 = -π by ring, Circle.exp_neg, circle_exp_pi, inv_neg,
              inv_one]
          · exact absurd him0.ge h_im
      · simp only [retractHalf]; split_ifs with h_im
        · exact absurd h_im (not_le.mpr him_neg)
        · rfl
  have hcov : S = (S ∩ S₁) ∪ (S ∩ S₂) := by
    ext p; exact ⟨fun hp ↦ (le_total 0 (p.1.2 : ℂ).im).elim
      (fun h ↦ Or.inl ⟨hp, h⟩) (fun h ↦ Or.inr ⟨hp, h⟩), fun h ↦ h.elim And.left And.left⟩
  change ContinuousOn (fun p : puncturedTorusSet ↦ retractHalf p.1) S
  rw [hcov]; exact h1.union_of_isClosed h2 (hS.inter hS₁) (hS.inter hS₂)

private def puncturedTorusRetract : C(puncturedTorusSet, figureEightSpace) :=
  let S₁ : Set puncturedTorusSet := {p | circleRadial p.1.2 ≤ circleRadial p.1.1}
  let S₂ : Set puncturedTorusSet := {p | circleRadial p.1.1 ≤ circleRadial p.1.2}
  let hswap_mem : ∀ p : puncturedTorusSet, Prod.swap p.1 ∈ puncturedTorusSet := fun p ↦ by
    rw [mem_puncturedTorusSet_iff, Prod.fst_swap, Prod.snd_swap, add_comm]; exact p.2
  let swapP : C(puncturedTorusSet, puncturedTorusSet) :=
    ⟨fun p ↦ ⟨Prod.swap p.1, hswap_mem p⟩,
      (continuous_swap.comp continuous_subtype_val).subtype_mk hswap_mem⟩
  let f : puncturedTorusSet → Circle × Circle := fun p ↦
    if circleRadial p.1.2 ≤ circleRadial p.1.1 then retractHalf p.1
    else Prod.swap (retractHalf (swapP p).1)
  have hf_mem : ∀ p : puncturedTorusSet, f p ∈ figureEightSpace := fun p ↦ by
    dsimp only [f]; split_ifs
    · exact Or.inl rfl
    · exact Or.inr rfl
  have hf_cont : Continuous f := by
    have hS₁ : IsClosed S₁ := isClosed_le
      (continuous_circleRadial.comp (continuous_snd.comp continuous_subtype_val))
      (continuous_circleRadial.comp (continuous_fst.comp continuous_subtype_val))
    have hS₂ : IsClosed S₂ := isClosed_le
      (continuous_circleRadial.comp (continuous_fst.comp continuous_subtype_val))
      (continuous_circleRadial.comp (continuous_snd.comp continuous_subtype_val))
    have hdiag : ∀ p : puncturedTorusSet,
        circleRadial p.1.1 = circleRadial p.1.2 → retractHalf p.1 = (-1, -1) := fun p heq ↦ by
      have hp2 : 1 / 4 ≤ circleRadial p.1.1 ^ 2 + circleRadial p.1.2 ^ 2 := p.2
      have hne : circleRadial p.1.1 ≠ 0 := by nlinarith [sq_nonneg (circleRadial p.1.1)]
      dsimp only [retractHalf]
      rw [← heq, mul_div_cancel_right₀ _ hne]
      congr 1; split_ifs
      · rw [one_mul, circle_exp_pi]
      · rw [neg_one_mul, Circle.exp_neg, circle_exp_pi, inv_neg, inv_one]
    have hf1 : ContinuousOn f S₁ := continuousOn_retractHalf.congr fun p hp ↦ by
      dsimp only [f]; split_ifs with h
      · rfl
      · exact absurd hp h
    have hf2 : ContinuousOn f S₂ :=
      (continuous_swap.comp_continuousOn
        (continuousOn_retractHalf.comp swapP.continuous.continuousOn
          (fun p hp ↦ hp))).congr fun p hp ↦ by
        change f p = Prod.swap (retractHalf (swapP p).1)
        dsimp only [f]; split_ifs with hle
        · have heq : circleRadial p.1.1 = circleRadial p.1.2 := le_antisymm hp hle
          rw [hdiag p heq, hdiag (swapP p) heq.symm]; rfl
        · rfl
    have hcov : S₁ ∪ S₂ = Set.univ := by
      ext p; exact iff_of_true (le_total (circleRadial p.1.2) (circleRadial p.1.1)) trivial
    exact continuousOn_univ.mp (hcov ▸ hf1.union_of_isClosed hf2 hS₁ hS₂)
  ⟨fun p ↦ ⟨f p, hf_mem p⟩, hf_cont.subtype_mk hf_mem⟩

/-- Continuous projection `(DoublePuncturedTorus) → puncturedTorusSet` forgetting sheet label. -/
theorem doublePuncturedTorusCoordMap_fst_mem (x : DoublePuncturedTorus) :
    (doublePuncturedTorusCoordMap x).1 ∈ puncturedTorusSet := by
  obtain ⟨u, rfl⟩ := doublePuncturedTorusMk_surjective x
  rcases u with ⟨b, p⟩ | ⟨z, s⟩
  · cases b <;> rw [doublePuncturedTorusCoordMap_mk_inl] <;> exact p.2
  · rw [doublePuncturedTorusCoordMap_mk_inr]
    exact (seamParamMap_mem_boundary z).ge

private def doublePuncturedTorusRetract : C(DoublePuncturedTorus, figureEightSpace) :=
  puncturedTorusRetract.comp
    ⟨fun x ↦ ⟨(doublePuncturedTorusCoordMap x).1, doublePuncturedTorusCoordMap_fst_mem x⟩,
      (continuous_fst.comp doublePuncturedTorusCoordMap.continuous).subtype_mk
        doublePuncturedTorusCoordMap_fst_mem⟩

private def unitSqrt (u : ℂ) : ℂ := (u + 1) / (‖u + 1‖ : ℂ)

private lemma unitSqrt_sq {u : ℂ} (hnorm : ‖u‖ = 1) (hne : u ≠ -1) :
    (unitSqrt u) ^ 2 = u := by
  have hnz : u + 1 ≠ 0 := fun h ↦ hne (eq_neg_of_add_eq_zero_left h)
  have hnr : (‖u + 1‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hnz)
  have hconj : starRingEnd ℂ u * u = 1 := by
    rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, hnorm]; norm_num
  have hns : (‖u + 1‖ : ℂ) ^ 2 = (u + 1) * (starRingEnd ℂ u + 1) := by
    rw [← Complex.ofReal_pow, ← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self,
      map_add, map_one]; ring
  dsimp only [unitSqrt]
  rw [div_pow, div_eq_iff (pow_ne_zero 2 hnr), hns]
  linear_combination -(u + 1) * hconj

private lemma unitSqrt_norm {u : ℂ} (hne : u ≠ -1) : ‖unitSqrt u‖ = 1 := by
  have hnz : u + 1 ≠ 0 := fun h ↦ hne (eq_neg_of_add_eq_zero_left h)
  dsimp only [unitSqrt]
  rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
    div_self (norm_ne_zero_iff.mpr hnz)]

private lemma continuousOn_unitSqrt : ContinuousOn unitSqrt {u : ℂ | u ≠ -1} :=
  (continuous_id.add continuous_const).continuousOn.div
    (Complex.continuous_ofReal.comp (continuous_id.add continuous_const).norm).continuousOn
    fun _ hu hnorm ↦ hu (eq_neg_of_add_eq_zero_left (norm_eq_zero.mp
      (Complex.ofReal_eq_zero.mp hnorm)))

private def FigureEightCover : Set (figureEightSpace × ℂ) :=
  {q | (q.1.1.2 = -1 → q.2 = 0 ∨ q.2 ^ 2 = -(q.1.1.1 : ℂ)) ∧
       (q.1.1.1 = -1 → q.2 = -1 ∨ (2 * q.2 - 1) ^ 2 = -(q.1.1.2 : ℂ))}

private def coverProj : C(FigureEightCover, figureEightSpace) :=
  ⟨fun q ↦ q.1.1, continuous_fst.comp continuous_subtype_val⟩

private noncomputable def threeSheetTrivialization (V : Set figureEightSpace) (hV : IsOpen V)
    (s : Fin 3 → C(V, ℂ))
    (hmem : ∀ (p : V) (i : Fin 3), (p.1, s i p) ∈ FigureEightCover)
    (hcov : ∀ (p : V) (w : ℂ), (p.1, w) ∈ FigureEightCover → ∃ i : Fin 3, w = s i p)
    (hinj : ∀ (p : V) {i j : Fin 3}, s i p = s j p → i = j) :
    Bundle.Trivialization (Fin 3) coverProj := by
  let base : FigureEightCover := ⟨(⟨(-1, -1), Or.inl rfl⟩, 0),
    ⟨fun _ ↦ Or.inl rfl, fun _ ↦ Or.inr (by norm_num)⟩⟩
  have : Nonempty (figureEightSpace → FigureEightCover) := ⟨fun _ ↦ base⟩
  let U : Fin 3 → Set FigureEightCover := fun i ↦
    {q | ∃ h : coverProj q ∈ V, q.1.2 = s i ⟨coverProj q, h⟩}
  let sec (i : Fin 3) : C(V, FigureEightCover) :=
    ⟨fun p ↦ ⟨(p.1, s i p), hmem p i⟩,
      (continuous_subtype_val.prodMk (s i).continuous).subtype_mk (fun p ↦ hmem p i)⟩
  have hU_open : ∀ i, IsOpen (U i) := fun i ↦ by
    have hpre_open : IsOpen (coverProj ⁻¹' V) := coverProj.continuous.isOpen_preimage V hV
    let πV : C(↥(coverProj ⁻¹' V), V) :=
      ⟨fun q ↦ ⟨coverProj q.1, q.2⟩,
        (coverProj.continuous.comp continuous_subtype_val).subtype_mk (fun q ↦ q.2)⟩
    let G (j : Fin 3) : Set ↥(coverProj ⁻¹' V) := {q | q.1.1.2 = s j (πV q)}
    have hG_closed : ∀ j, IsClosed (G j) := fun j ↦
      isClosed_eq (continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val))
        ((s j).continuous.comp πV.continuous)
    have hpre_eq : (Subtype.val : ↥(coverProj ⁻¹' V) → FigureEightCover) ⁻¹' (U i) =
        (⋃ (j : Fin 3) (_ : j ≠ i), G j)ᶜ := by
      ext q; constructor
      · rintro ⟨_, hqi⟩; simp only [Set.mem_compl_iff, Set.mem_iUnion, not_exists]
        intro j hji hqj; exact hji (hinj (πV q) (hqj.symm.trans hqi))
      · intro hq; simp only [Set.mem_compl_iff, Set.mem_iUnion, not_exists] at hq
        obtain ⟨j, hj⟩ := hcov (πV q) q.1.1.2 q.1.2
        have hji : j = i := by_contra fun hne ↦ hq j hne hj
        exact ⟨q.2, hji ▸ hj⟩
    have hsub_open : IsOpen ((Subtype.val : ↥(coverProj ⁻¹' V) → FigureEightCover) ⁻¹' (U i)) := by
      rw [hpre_eq, isOpen_compl_iff]
      exact isClosed_iUnion_of_finite fun j ↦ isClosed_iUnion_of_finite fun _ ↦ hG_closed j
    have himg : Subtype.val '' ((Subtype.val : ↥(coverProj ⁻¹' V) → FigureEightCover) ⁻¹' (U i)) =
        U i := by
      ext q; refine ⟨fun ⟨q', h, hq'⟩ ↦ hq' ▸ h, fun h ↦ ⟨⟨q, h.1⟩, ?_, rfl⟩⟩; exact h
    rw [← himg]; exact hpre_open.isOpenMap_subtype_val _ hsub_open
  refine IsOpen.trivializationDiscrete U V hV ?_ ?_ ?_ ?_ ?_
  · intro i W hWV; refine ⟨fun hW ↦ (coverProj.continuous.isOpen_preimage W hW).inter (hU_open i),
      fun hW ↦ ?_⟩
    have hpre : (Subtype.val : V → figureEightSpace) ⁻¹' W =
        sec i ⁻¹' (coverProj ⁻¹' W ∩ U i) := by
      ext p; constructor
      · intro hp; exact ⟨hp, ⟨p.2, rfl⟩⟩
      · rintro ⟨hp, _⟩; exact hp
    have himg : (Subtype.val : V → figureEightSpace) ''
        ((Subtype.val : V → figureEightSpace) ⁻¹' W) = W := by
      ext p; refine ⟨fun ⟨p', h, hp'⟩ ↦ hp' ▸ h, fun h ↦ ⟨⟨p, hWV h⟩, h, rfl⟩⟩
    rw [← himg]; refine hV.isOpenMap_subtype_val _ ?_
    rw [hpre]; exact hW.preimage (sec i).continuous
  · rintro i q₁ ⟨h₁, hq₁⟩ q₂ ⟨h₂, hq₂⟩ hp
    exact Subtype.ext (Prod.ext hp (by rw [hq₁, hq₂]; congr 1; exact Subtype.ext hp))
  · intro i p hp; exact ⟨sec i ⟨p, hp⟩, ⟨hp, rfl⟩, rfl⟩
  · intro i j hij; rw [Function.onFun, Set.disjoint_left]
    rintro q ⟨h₁, hq₁⟩ ⟨_, hq₂⟩; exact hij (hinj ⟨coverProj q, h₁⟩ (hq₁.symm.trans hq₂))
  · intro q hq; obtain ⟨i, hi⟩ := hcov ⟨coverProj q, hq⟩ q.1.2 q.2
    exact Set.mem_iUnion.mpr ⟨i, ⟨hq, hi⟩⟩

private lemma isCoveringMap_coverProj : IsCoveringMap coverProj := by
  refine IsFiberBundle.isCoveringMap (F := Fin 3) fun p ↦ by
    classical
    have hc_one : (-1 : Circle) ≠ 1 := Circle.neg_ne_self 1
    have hnorm_ne : ∀ {w : ℂ}, ‖w‖ = 1 → w ≠ 0 ∧ w ≠ 3 ∧ w ≠ -3 := fun hw ↦
      ⟨fun h ↦ by simp [h] at hw, fun h ↦ by norm_num [h] at hw, fun h ↦ by norm_num [h] at hw⟩
    by_cases hp1 : p.1.1 = -1
    · by_cases hp2 : p.1.2 = -1
      · let V₀ : Set figureEightSpace := {q | q.1.1 ≠ 1 ∧ q.1.2 ≠ 1}
        have hV₀ : IsOpen V₀ :=
          (isOpen_ne.preimage (continuous_fst.comp continuous_subtype_val)).inter
            (isOpen_ne.preimage (continuous_snd.comp continuous_subtype_val))
        let sr (u : Circle) : ℂ := unitSqrt (-(u : ℂ))
        have hsr_c1 : Continuous (fun q : V₀ ↦ sr q.1.1.1) :=
          continuousOn_unitSqrt.comp_continuous (by fun_prop) fun q h ↦ q.2.1 <| Subtype.ext
            (show (q.1.1.1 : ℂ) = 1 by linear_combination -h)
        have hsr_c2 : Continuous (fun q : V₀ ↦ sr q.1.1.2) :=
          continuousOn_unitSqrt.comp_continuous (by fun_prop) fun q h ↦ q.2.2 <| Subtype.ext
            (show (q.1.1.2 : ℂ) = 1 by linear_combination -h)
        have hsr_sq1 : ∀ q : V₀, (sr q.1.1.1) ^ 2 = -(q.1.1.1 : ℂ) := fun q ↦
          unitSqrt_sq (by simp [Circle.norm_coe]) fun h ↦
            q.2.1 (Subtype.ext (show (q.1.1.1 : ℂ) = 1 by linear_combination -h))
        have hsr_sq2 : ∀ q : V₀, (sr q.1.1.2) ^ 2 = -(q.1.1.2 : ℂ) := fun q ↦
          unitSqrt_sq (by simp [Circle.norm_coe]) fun h ↦
            q.2.2 (Subtype.ext (show (q.1.1.2 : ℂ) = 1 by linear_combination -h))
        have hsr_n1 : ∀ q : V₀, ‖sr q.1.1.1‖ = 1 := fun q ↦
          unitSqrt_norm fun h ↦
            q.2.1 (Subtype.ext (show (q.1.1.1 : ℂ) = 1 by linear_combination -h))
        have hsr_n2 : ∀ q : V₀, ‖sr q.1.1.2‖ = 1 := fun q ↦
          unitSqrt_norm fun h ↦
            q.2.2 (Subtype.ext (show (q.1.1.2 : ℂ) = 1 by linear_combination -h))
        have hsr_at_neg1 : sr (-1 : Circle) = 1 := by
          dsimp only [sr, unitSqrt]
          rw [show (-((-1 : Circle) : ℂ) + 1 : ℂ) = 2 by push_cast; ring]; norm_num
        let A : Set V₀ := {q | q.1.1.2 = -1}
        let B : Set V₀ := {q | q.1.1.1 = -1}
        have hA : IsClosed A := isClosed_eq (by fun_prop) continuous_const
        have hB : IsClosed B := isClosed_eq (by fun_prop) continuous_const
        have hAB : A ∪ B = Set.univ := by
          ext q; exact iff_of_true (q.1.2.elim (fun h ↦ Or.inr h) (fun h ↦ Or.inl h)) trivial
        let mkSec (fA fB : V₀ → ℂ) (hfA : Continuous fA) (hfB : Continuous fB)
            (heq : ∀ q : V₀, q.1.1.1 = -1 → q.1.1.2 = -1 → fA q = fB q) : C(V₀, ℂ) :=
          ⟨fun q ↦ if q.1.1.2 = -1 then fA q else fB q, continuousOn_univ.mp <| by
            rw [← hAB]
            exact (hfA.continuousOn.congr fun q hq ↦ by
                split_ifs with h
                · rfl
                · exact absurd (show q.1.1.2 = -1 from hq) h).union_of_isClosed
              (hfB.continuousOn.congr fun q hq ↦ by
                split_ifs with h
                · exact heq q (show q.1.1.1 = -1 from hq) h
                · rfl) hA hB⟩
        let s₀ := mkSec (fun _ ↦ 0) (fun q ↦ (1 - sr q.1.1.2) / 2) continuous_const
          ((continuous_const.sub hsr_c2).div_const 2) fun q _ h2 ↦ by rw [h2, hsr_at_neg1]; ring
        let s₁ := mkSec (fun q ↦ sr q.1.1.1) (fun q ↦ (1 + sr q.1.1.2) / 2) hsr_c1
          ((continuous_const.add hsr_c2).div_const 2) fun q h1 h2 ↦ by
            rw [h1, h2, hsr_at_neg1]; ring
        let s₂ := mkSec (fun q ↦ -sr q.1.1.1) (fun _ ↦ -1) hsr_c1.neg continuous_const
          fun q h1 _ ↦ by rw [h1, hsr_at_neg1]
        let s : Fin 3 → C(V₀, ℂ)
          | 0 => s₀
          | 1 => s₁
          | 2 => s₂
        have hs0 : ∀ q : V₀, s 0 q = if q.1.1.2 = -1 then 0 else (1 - sr q.1.1.2) / 2 :=
          fun _ ↦ rfl
        have hs1 : ∀ q : V₀,
            s 1 q = if q.1.1.2 = -1 then sr q.1.1.1 else (1 + sr q.1.1.2) / 2 := fun _ ↦ rfl
        have hs2 : ∀ q : V₀, s 2 q = if q.1.1.2 = -1 then -sr q.1.1.1 else -1 := fun _ ↦ rfl
        refine ⟨threeSheetTrivialization V₀ hV₀ s ?_ ?_ ?_,
          ⟨by simp [hp1, hc_one], by simp [hp2, hc_one]⟩⟩
        · intro q i; fin_cases i
          · change (↑q, s 0 q) ∈ FigureEightCover
            rw [hs0]; refine ⟨fun h2 ↦ Or.inl ?_, fun _ ↦ ?_⟩
            · rw [ite_eq_left_iff.mpr fun h ↦ absurd h2 h]
            · split_ifs with h2
              · rw [h2]; exact Or.inr (by norm_num)
              · exact Or.inr (by rw [show 2 * ((1 - sr q.1.1.2) / 2) - 1 = -sr q.1.1.2 by ring,
                  neg_sq, hsr_sq2])
          · change (↑q, s 1 q) ∈ FigureEightCover
            rw [hs1]; refine ⟨fun h2 ↦ Or.inr (by
              rw [ite_eq_left_iff.mpr fun h ↦ absurd h2 h]; exact hsr_sq1 q), fun h1 ↦ ?_⟩
            split_ifs with h2
            · rw [h1, h2, hsr_at_neg1]; exact Or.inr (by norm_num)
            · exact Or.inr (by rw [show 2 * ((1 + sr q.1.1.2) / 2) - 1 = sr q.1.1.2 by ring,
                hsr_sq2])
          · change (↑q, s 2 q) ∈ FigureEightCover
            rw [hs2]; refine ⟨fun h2 ↦ Or.inr (by
              rw [ite_eq_left_iff.mpr fun h ↦ absurd h2 h, neg_sq]; exact hsr_sq1 q),
              fun h1 ↦ ?_⟩
            split_ifs with h2
            · rw [h1, hsr_at_neg1]; exact Or.inl rfl
            · exact Or.inl rfl
        · intro q w ⟨hw1, hw2⟩
          by_cases h2 : q.1.1.2 = -1
          · rcases hw1 h2 with rfl | hwsq
            · exact ⟨0, by rw [hs0, ite_eq_left_iff.mpr fun h ↦ absurd h2 h]⟩
            · have hfac : (w - sr q.1.1.1) * (w + sr q.1.1.1) = 0 := by
                linear_combination hwsq - hsr_sq1 q
              rcases mul_eq_zero.mp hfac with h | h
              · exact ⟨1, by
                  rw [hs1, ite_eq_left_iff.mpr fun h ↦ absurd h2 h]; linear_combination h⟩
              · exact ⟨2, by
                  rw [hs2, ite_eq_left_iff.mpr fun h ↦ absurd h2 h]; linear_combination h⟩
          · rcases hw2 (q.1.2.resolve_right h2) with rfl | hwsq
            · exact ⟨2, by rw [hs2, ite_eq_right_iff.mpr fun h ↦ absurd h h2]⟩
            · have hfac : (2 * w - 1 - sr q.1.1.2) * (2 * w - 1 + sr q.1.1.2) = 0 := by
                linear_combination hwsq - hsr_sq2 q
              rcases mul_eq_zero.mp hfac with h | h
              · exact ⟨1, by
                  rw [hs1, ite_eq_right_iff.mpr fun h ↦ absurd h h2]; linear_combination h / 2⟩
              · exact ⟨0, by
                  rw [hs0, ite_eq_right_iff.mpr fun h ↦ absurd h h2]; linear_combination h / 2⟩
        · intro q i j hij
          by_cases hij_eq : i = j
          · exact hij_eq
          have hs0' : ∀ (h : 0 < 3) (q : V₀),
              s ⟨0, h⟩ q = if q.1.1.2 = -1 then 0 else (1 - sr q.1.1.2) / 2 := fun _ _ ↦ rfl
          have hs1' : ∀ (h : 1 < 3) (q : V₀),
              s ⟨1, h⟩ q = if q.1.1.2 = -1 then sr q.1.1.1 else (1 + sr q.1.1.2) / 2 :=
            fun _ _ ↦ rfl
          have hs2' : ∀ (h : 2 < 3) (q : V₀),
              s ⟨2, h⟩ q = if q.1.1.2 = -1 then -sr q.1.1.1 else -1 := fun _ _ ↦ rfl
          by_cases h2 : q.1.1.2 = -1
          · obtain ⟨hn0, _, _⟩ := hnorm_ne (hsr_n1 q)
            fin_cases i <;> fin_cases j
            all_goals first | exact absurd rfl hij_eq |
              (simp only [hs0', hs1', hs2',
                  ite_eq_left_iff.mpr fun h ↦ absurd h2 h] at hij;
                first | exact absurd (by linear_combination hij : sr q.1.1.1 = 0) hn0 |
                  exact absurd (by linear_combination -hij : sr q.1.1.1 = 0) hn0 |
                  exact absurd (by linear_combination hij / 2 : sr q.1.1.1 = 0) hn0 |
                  exact absurd (by linear_combination -hij / 2 : sr q.1.1.1 = 0) hn0)
          · obtain ⟨hn0, hn3, hnm3⟩ := hnorm_ne (hsr_n2 q)
            fin_cases i <;> fin_cases j
            all_goals first | exact absurd rfl hij_eq |
              (simp only [hs0', hs1', hs2',
                  ite_eq_right_iff.mpr fun h ↦ absurd h h2] at hij;
                first | exact absurd (by linear_combination -hij : sr q.1.1.2 = 0) hn0 |
                  exact absurd (by linear_combination hij : sr q.1.1.2 = 0) hn0 |
                  exact absurd (by linear_combination -2 * hij : sr q.1.1.2 = 3) hn3 |
                  exact absurd (by linear_combination 2 * hij : sr q.1.1.2 = 3) hn3 |
                  exact absurd (by linear_combination 2 * hij : sr q.1.1.2 = -3) hnm3 |
                  exact absurd (by linear_combination -2 * hij : sr q.1.1.2 = -3) hnm3)
      · let Vb : Set figureEightSpace := {q | q.1.2 ≠ -1}
        have hVb : IsOpen Vb := isOpen_ne.preimage (continuous_snd.comp continuous_subtype_val)
        let r2 : Vb → ℂ := fun q ↦ Complex.I * unitSqrt (q.1.1.2 : ℂ)
        have hr2_cont : Continuous r2 := continuous_const.mul
          (continuousOn_unitSqrt.comp_continuous (by fun_prop) fun q h ↦ q.2 (Subtype.ext h))
        have hr2_sq : ∀ q : Vb, (r2 q) ^ 2 = -(q.1.1.2 : ℂ) := fun q ↦ by
          dsimp only [r2]; rw [mul_pow, Complex.I_sq, unitSqrt_sq (by simp [Circle.norm_coe])
            (fun h ↦ q.2 (Subtype.ext h))]; ring
        have hr2_n1 : ∀ q : Vb, ‖r2 q‖ = 1 := fun q ↦ by
          dsimp only [r2]; rw [norm_mul, Complex.norm_I, one_mul]
          exact unitSqrt_norm (fun h ↦ q.2 (Subtype.ext h))
        let sb : Fin 3 → C(Vb, ℂ)
          | 0 => ⟨fun _ ↦ -1, continuous_const⟩
          | 1 => ⟨fun q ↦ (1 + r2 q) / 2, (continuous_const.add hr2_cont).div_const 2⟩
          | 2 => ⟨fun q ↦ (1 - r2 q) / 2, (continuous_const.sub hr2_cont).div_const 2⟩
        refine ⟨threeSheetTrivialization Vb hVb sb ?_ ?_ ?_, hp2⟩
        · intro q i; fin_cases i
          · exact ⟨fun h ↦ absurd h q.2, fun _ ↦ Or.inl rfl⟩
          · exact ⟨fun h ↦ absurd h q.2, fun _ ↦ Or.inr (by
              change (2 * ((1 + r2 q) / 2) - 1) ^ 2 = -(q.1.1.2 : ℂ)
              rw [show 2 * ((1 + r2 q) / 2) - 1 = r2 q by ring, hr2_sq])⟩
          · exact ⟨fun h ↦ absurd h q.2, fun _ ↦ Or.inr (by
              change (2 * ((1 - r2 q) / 2) - 1) ^ 2 = -(q.1.1.2 : ℂ)
              rw [show 2 * ((1 - r2 q) / 2) - 1 = -r2 q by ring, neg_sq, hr2_sq])⟩
        · intro q w ⟨_, hw2⟩
          rcases hw2 (q.1.2.resolve_right q.2) with rfl | hwsq
          · exact ⟨0, rfl⟩
          · have hfac : (2 * w - 1 - r2 q) * (2 * w - 1 + r2 q) = 0 := by
              linear_combination hwsq - hr2_sq q
            rcases mul_eq_zero.mp hfac with h | h
            · exact ⟨1, by dsimp only [sb, ContinuousMap.coe_mk]; linear_combination h / 2⟩
            · exact ⟨2, by dsimp only [sb, ContinuousMap.coe_mk]; linear_combination h / 2⟩
        · intro q i j hij
          by_cases hij_eq : i = j
          · exact hij_eq
          obtain ⟨hn0, hn3, hnm3⟩ := hnorm_ne (hr2_n1 q)
          fin_cases i <;> fin_cases j <;> simp only [sb, ContinuousMap.coe_mk] at hij ⊢
          all_goals first |
            exact absurd (by linear_combination 2 * hij : r2 q = -3) hnm3 |
            exact absurd (by linear_combination -2 * hij : r2 q = -3) hnm3 |
            exact absurd (by linear_combination -2 * hij : r2 q = 3) hn3 |
            exact absurd (by linear_combination 2 * hij : r2 q = 3) hn3 |
            exact absurd (by linear_combination hij : r2 q = 0) hn0 |
            exact absurd (by linear_combination -hij : r2 q = 0) hn0
    · let Va : Set figureEightSpace := {q | q.1.1 ≠ -1}
      have hVa : IsOpen Va := isOpen_ne.preimage (continuous_fst.comp continuous_subtype_val)
      let r1 : Va → ℂ := fun q ↦ Complex.I * unitSqrt (q.1.1.1 : ℂ)
      have hr1_cont : Continuous r1 := continuous_const.mul
        (continuousOn_unitSqrt.comp_continuous (by fun_prop) fun q h ↦ q.2 (Subtype.ext h))
      have hr1_sq : ∀ q : Va, (r1 q) ^ 2 = -(q.1.1.1 : ℂ) := fun q ↦ by
        dsimp only [r1]; rw [mul_pow, Complex.I_sq, unitSqrt_sq (by simp [Circle.norm_coe])
          (fun h ↦ q.2 (Subtype.ext h))]; ring
      have hr1_n1 : ∀ q : Va, ‖r1 q‖ = 1 := fun q ↦ by
        dsimp only [r1]; rw [norm_mul, Complex.norm_I, one_mul]
        exact unitSqrt_norm (fun h ↦ q.2 (Subtype.ext h))
      let sa : Fin 3 → C(Va, ℂ)
        | 0 => ⟨fun _ ↦ 0, continuous_const⟩
        | 1 => ⟨r1, hr1_cont⟩
        | 2 => ⟨fun q ↦ -r1 q, hr1_cont.neg⟩
      refine ⟨threeSheetTrivialization Va hVa sa ?_ ?_ ?_, hp1⟩
      · intro q i; fin_cases i
        · exact ⟨fun _ ↦ Or.inl rfl, fun h ↦ absurd h q.2⟩
        · exact ⟨fun _ ↦ Or.inr (hr1_sq q), fun h ↦ absurd h q.2⟩
        · exact ⟨fun _ ↦ Or.inr (by
            change (-r1 q) ^ 2 = -(q.1.1.1 : ℂ); rw [neg_sq]; exact hr1_sq q),
            fun h ↦ absurd h q.2⟩
      · intro q w ⟨hw1, _⟩
        rcases hw1 (q.1.2.resolve_left q.2) with rfl | hwsq
        · exact ⟨0, rfl⟩
        · have hfac : (w - r1 q) * (w + r1 q) = 0 := by linear_combination hwsq - hr1_sq q
          rcases mul_eq_zero.mp hfac with h | h
          · exact ⟨1, by dsimp only [sa, ContinuousMap.coe_mk]; linear_combination h⟩
          · exact ⟨2, by dsimp only [sa, ContinuousMap.coe_mk]; linear_combination h⟩
      · intro q i j hij
        by_cases hij_eq : i = j
        · exact hij_eq
        obtain ⟨hn0, _, _⟩ := hnorm_ne (hr1_n1 q)
        fin_cases i <;> fin_cases j <;> simp only [sa, ContinuousMap.coe_mk] at hij ⊢
        all_goals first |
          exact absurd (by linear_combination -hij : r1 q = 0) hn0 |
          exact absurd (by linear_combination hij : r1 q = 0) hn0 |
          exact absurd (by linear_combination hij / 2 : r1 q = 0) hn0 |
          exact absurd (by linear_combination -hij / 2 : r1 q = 0) hn0

/-- **Essentiality of the separating neck curve**: `doublePuncturedTorusSeam` is not
nullhomotopic in `DoublePuncturedTorus`, proven via the retraction `doublePuncturedTorusRetract`
onto `figureEightSpace` and the 3-sheeted covering `coverProj` (`[a, b] ≠ 1` in `π₁(S¹ ∨ S¹)`). -/
theorem isEssentialSimpleClosedCurve_doublePuncturedTorusSeam :
    IsEssentialSimpleClosedCurve doublePuncturedTorusSeam := by
  refine ⟨⟨doublePuncturedTorusSeamEquiv⟩, fun ⟨x₀, ⟨H⟩⟩ ↦ ?_⟩
  let θ (t : I) : ℝ := π / 4 + 2 * π * (t : ℝ)
  let α : C(I, Circle) := ⟨fun t ↦ Circle.exp (θ t), by fun_prop⟩
  let γ : C(I, figureEightSpace) :=
    ⟨fun t ↦ doublePuncturedTorusRetract (doublePuncturedTorusSeamEquiv (α t)), by fun_prop⟩
  have hcos_pos_of_mem : ∀ x : ℝ, x ∈ Icc (-π / 4) (π / 4) → 0 < Real.cos x := fun x hx ↦
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hx.1, Real.pi_pos], by linarith [hx.2, Real.pi_pos]⟩
  have hsin_pos_of_mem : ∀ x : ℝ, x ∈ Icc (π / 4) (3 * π / 4) → 0 < Real.sin x := fun x hx ↦
    Real.sin_pos_of_mem_Ioo ⟨by linarith [hx.1, Real.pi_pos], by linarith [hx.2, Real.pi_pos]⟩
  have hcos_le_sin : ∀ x : ℝ, x ∈ Icc (π / 4) (3 * π / 4) →
      |Real.cos x| ≤ |Real.sin x| := fun x hx ↦ by
    have h2 : Real.cos (2 * x) ≤ 0 :=
      Real.cos_nonpos_of_pi_div_two_le_of_le (by linarith [hx.1]) (by linarith [hx.2])
    rw [Real.cos_two_mul] at h2
    have hsq : Real.cos x ^ 2 ≤ Real.sin x ^ 2 := by nlinarith [Real.sin_sq_add_cos_sq x]
    rw [← sq_abs (Real.cos x), ← sq_abs (Real.sin x)] at hsq
    nlinarith [abs_nonneg (Real.cos x), abs_nonneg (Real.sin x)]
  have hsin_le_cos : ∀ x : ℝ, x ∈ Icc (-π / 4) (π / 4) →
      |Real.sin x| ≤ |Real.cos x| := fun x hx ↦ by
    have h2 : 0 ≤ Real.cos (2 * x) :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith [hx.1], by linarith [hx.2]⟩
    rw [Real.cos_two_mul] at h2
    have hsq : Real.sin x ^ 2 ≤ Real.cos x ^ 2 := by nlinarith [Real.sin_sq_add_cos_sq x]
    rw [← sq_abs (Real.cos x), ← sq_abs (Real.sin x)] at hsq
    nlinarith [abs_nonneg (Real.cos x), abs_nonneg (Real.sin x)]
  have hrad_seam : ∀ z : Circle,
      circleRadial (seamParamMap z).1 = |(z : ℂ).re| / 2 ∧
      circleRadial (seamParamMap z).2 = |(z : ℂ).im| / 2 := fun z ↦ by
    have h1 := (Complex.abs_re_le_norm (z : ℂ)).trans_eq (Circle.norm_coe z)
    have h2 := (Complex.abs_im_le_norm (z : ℂ)).trans_eq (Circle.norm_coe z)
    have hpos1 := circleHalf_re_pos (z : ℂ).re
    have hpos2 := circleHalf_re_pos (z : ℂ).im
    rw [seamParamMap_apply, circleRadial_of_re_nonneg hpos1.le,
      circleRadial_of_re_nonneg hpos2.le, circleHalf_im_of_abs_le_one h1,
      circleHalf_im_of_abs_le_one h2, abs_div, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact ⟨rfl, rfl⟩
  have hsign : ∀ a b : ℝ, 0 < b →
      (if 0 ≤ a / 2 then (1 : ℝ) else -1) * π * (|a| / 2) / (b / 2) = π * a / b := fun a b hb ↦ by
    have hb2 : b ≠ 0 := hb.ne'
    split_ifs with ha
    · rw [abs_of_nonneg (by linarith : 0 ≤ a)]; field_simp [hb2]
    · rw [abs_of_neg (by linarith [not_le.mp ha] : a < 0)]; field_simp [hb2]
  have hre_im : ∀ t : I, (α t : ℂ).re = Real.cos (θ t) ∧ (α t : ℂ).im = Real.sin (θ t) :=
    fun t ↦ ⟨by simp [α, Circle.coe_exp, Complex.exp_ofReal_mul_I_re],
      by simp [α, Circle.coe_exp, Complex.exp_ofReal_mul_I_im]⟩
  have hret_eval : ∀ z : Circle,
      (doublePuncturedTorusRetract (doublePuncturedTorusSeamEquiv z)).1 =
        if circleRadial (seamParamMap z).2 ≤ circleRadial (seamParamMap z).1 then
          retractHalf (seamParamMap z)
        else Prod.swap (retractHalf (Prod.swap (seamParamMap z))) := fun z ↦ by
    dsimp [doublePuncturedTorusRetract, puncturedTorusRetract, doublePuncturedTorusSeamEquiv_apply,
      doublePuncturedTorusCoordMap_mk_inr]; rfl
  have hretract_sin : ∀ t : I, Real.sin (θ t) ≠ 0 →
      |Real.cos (θ t)| ≤ |Real.sin (θ t)| →
      (γ t).1 = (Circle.exp (π * Real.cos (θ t) / |Real.sin (θ t)|), -1) := fun t hnz hle ↦ by
    obtain ⟨hre, him⟩ := hre_im t; obtain ⟨hr1, hr2⟩ := hrad_seam (α t)
    rw [hre] at hr1; rw [him] at hr2
    have hsn : 0 < |Real.sin (θ t)| := abs_pos.mpr hnz
    have him1 : (circleHalf (α t : ℂ).re : ℂ).im = Real.cos (θ t) / 2 := by
      rw [hre]; exact circleHalf_im_of_abs_le_one (Real.abs_cos_le_one (θ t))
    by_cases heq : |Real.cos (θ t)| = |Real.sin (θ t)|
    · have h1 : (γ t).1 = (-1, -1) := by
        change (doublePuncturedTorusRetract (doublePuncturedTorusSeamEquiv (α t))).1 = (-1, -1)
        rw [hret_eval (α t)]
        split_ifs with h
        · dsimp only [retractHalf]
          rw [hr1, hr2, heq, mul_div_cancel_right₀ _ (by positivity)]
          congr 1; split_ifs
          · rw [one_mul, circle_exp_pi]
          · rw [neg_one_mul, Circle.exp_neg, circle_exp_pi, inv_neg, inv_one]
        · exact absurd (by rw [hr1, hr2, heq]) h
      rw [h1]; ext1
      · rcases abs_eq (abs_nonneg (Real.sin (θ t))) |>.mp heq with hc | hc
        · rw [hc, mul_div_cancel_right₀ _ hsn.ne', circle_exp_pi]
        · rw [hc, show π * -|Real.sin (θ t)| / |Real.sin (θ t)| = -π by field_simp [hsn.ne'],
            Circle.exp_neg, circle_exp_pi, inv_neg, inv_one]
      · rfl
    · have hnot : ¬ circleRadial (seamParamMap (α t)).2 ≤ circleRadial (seamParamMap (α t)).1 := by
        rw [hr1, hr2]; intro h; exact heq (le_antisymm hle (by linarith))
      change (doublePuncturedTorusRetract (doublePuncturedTorusSeamEquiv (α t))).1 = _
      rw [hret_eval (α t), ite_eq_right_iff.mpr fun h ↦ absurd h hnot]
      dsimp only [retractHalf, Prod.swap]
      rw [hr1, hr2]; simp only [seamParamMap_apply, him1]; rw [hsign _ _ hsn]
  have hretract_cos : ∀ t : I, Real.cos (θ t) ≠ 0 →
      |Real.sin (θ t)| ≤ |Real.cos (θ t)| →
      (γ t).1 = (-1, Circle.exp (π * Real.sin (θ t) / |Real.cos (θ t)|)) := fun t hnz hle ↦ by
    obtain ⟨hre, him⟩ := hre_im t; obtain ⟨hr1, hr2⟩ := hrad_seam (α t)
    rw [hre] at hr1; rw [him] at hr2
    have hcs : 0 < |Real.cos (θ t)| := abs_pos.mpr hnz
    have him2 : (circleHalf (α t : ℂ).im : ℂ).im = Real.sin (θ t) / 2 := by
      rw [him]; exact circleHalf_im_of_abs_le_one (Real.abs_sin_le_one (θ t))
    change (doublePuncturedTorusRetract (doublePuncturedTorusSeamEquiv (α t))).1 = _
    rw [hret_eval (α t), ite_eq_left_iff.mpr fun h ↦ absurd (by rw [hr1, hr2]; linarith) h]
    dsimp only [retractHalf]
    rw [hr1, hr2]; simp only [seamParamMap_apply, him2]; rw [hsign _ _ hcs]
  have hret1 : ∀ t : I, (t : ℝ) ≤ 1 / 4 →
      (γ t).1 = (Circle.exp (π * Real.cos (θ t) / Real.sin (θ t)), -1) := fun t ht ↦ by
    have hθ : θ t ∈ Icc (π / 4) (3 * π / 4) :=
      ⟨by dsimp [θ]; nlinarith [t.2.1, Real.pi_pos], by dsimp [θ]; nlinarith [Real.pi_pos]⟩
    have hsin := hsin_pos_of_mem _ hθ
    rw [← abs_of_pos hsin]; exact hretract_sin t hsin.ne' (hcos_le_sin _ hθ)
  have hret2 : ∀ t : I, 1 / 4 ≤ (t : ℝ) → (t : ℝ) ≤ 1 / 2 →
      (γ t).1 = (-1, Circle.exp (-π * Real.sin (θ t) / Real.cos (θ t))) := fun t ht1 ht2 ↦ by
    have hθ_sub : θ t - π ∈ Icc (-π / 4) (π / 4) :=
      ⟨by dsimp [θ]; nlinarith [Real.pi_pos], by dsimp [θ]; nlinarith [Real.pi_pos]⟩
    have hcos_neg : Real.cos (θ t) < 0 := by
      have h := hcos_pos_of_mem _ hθ_sub
      rw [show θ t - π = -(π - θ t) by ring, Real.cos_neg, Real.cos_pi_sub] at h; linarith
    have hle : |Real.sin (θ t)| ≤ |Real.cos (θ t)| := by
      have h := hsin_le_cos _ hθ_sub
      rw [show θ t - π = -(π - θ t) by ring, Real.sin_neg, abs_neg, Real.sin_pi_sub,
        Real.cos_neg, Real.cos_pi_sub, abs_neg] at h; exact h
    rw [hretract_cos t hcos_neg.ne hle, abs_of_neg hcos_neg]
    congr 2; ring
  have hret3 : ∀ t : I, 1 / 2 ≤ (t : ℝ) → (t : ℝ) ≤ 3 / 4 →
      (γ t).1 = (Circle.exp (-π * Real.cos (θ t) / Real.sin (θ t)), -1) := fun t ht1 ht2 ↦ by
    have hθ_sub : θ t - π ∈ Icc (π / 4) (3 * π / 4) :=
      ⟨by dsimp [θ]; nlinarith [Real.pi_pos], by dsimp [θ]; nlinarith [Real.pi_pos]⟩
    have hsin_neg : Real.sin (θ t) < 0 := by
      have h := hsin_pos_of_mem _ hθ_sub
      rw [show θ t - π = -(π - θ t) by ring, Real.sin_neg, Real.sin_pi_sub] at h; linarith
    have hle : |Real.cos (θ t)| ≤ |Real.sin (θ t)| := by
      have h := hcos_le_sin _ hθ_sub
      rw [show θ t - π = -(π - θ t) by ring, Real.cos_neg, Real.cos_pi_sub, abs_neg,
        Real.sin_neg, abs_neg, Real.sin_pi_sub] at h; exact h
    rw [hretract_sin t hsin_neg.ne hle, abs_of_neg hsin_neg]
    congr 2; ring
  have hret4 : ∀ t : I, 3 / 4 ≤ (t : ℝ) →
      (γ t).1 = (-1, Circle.exp (π * Real.sin (θ t) / Real.cos (θ t))) := fun t ht1 ↦ by
    have hθ_sub : θ t - 2 * π ∈ Icc (-π / 4) (π / 4) :=
      ⟨by dsimp [θ]; nlinarith [Real.pi_pos], by dsimp [θ]; nlinarith [t.2.2, Real.pi_pos]⟩
    have hcos_pos : 0 < Real.cos (θ t) := by
      simpa [Real.cos_sub_two_pi] using hcos_pos_of_mem _ hθ_sub
    have hle : |Real.sin (θ t)| ≤ |Real.cos (θ t)| := by
      simpa [Real.sin_sub_two_pi, Real.cos_sub_two_pi] using hsin_le_cos _ hθ_sub
    rw [hretract_cos t hcos_pos.ne' hle, abs_of_pos hcos_pos]
  let g₂ : I → ℂ := fun t ↦
    (1 - (Circle.exp ((-π * Real.sin (θ t) / Real.cos (θ t) - π) / 2) : ℂ)) / 2
  let g₃ : I → ℂ := fun t ↦ -(Circle.exp ((-π * Real.cos (θ t) / Real.sin (θ t) - π) / 2) : ℂ)
  let w : I → ℂ := fun t ↦
    if (t : ℝ) ≤ 1 / 4 then 0 else if (t : ℝ) ≤ 1 / 2 then g₂ t
    else if (t : ℝ) ≤ 3 / 4 then g₃ t else -1
  have hw_cont : Continuous w := by
    let Q₁ : Set I := {t | (t : ℝ) ≤ 1 / 4}
    let Q₂ : Set I := {t | 1 / 4 ≤ (t : ℝ) ∧ (t : ℝ) ≤ 1 / 2}
    let Q₃ : Set I := {t | 1 / 2 ≤ (t : ℝ) ∧ (t : ℝ) ≤ 3 / 4}
    let Q₄ : Set I := {t | 3 / 4 ≤ (t : ℝ)}
    have hQ₁ : IsClosed Q₁ := isClosed_le continuous_subtype_val continuous_const
    have hQ₂ : IsClosed Q₂ := (isClosed_le continuous_const continuous_subtype_val).inter
      (isClosed_le continuous_subtype_val continuous_const)
    have hQ₃ : IsClosed Q₃ := (isClosed_le continuous_const continuous_subtype_val).inter
      (isClosed_le continuous_subtype_val continuous_const)
    have hQ₄ : IsClosed Q₄ := isClosed_le continuous_const continuous_subtype_val
    have hcos_nz : ∀ t ∈ Q₂, Real.cos (θ t) ≠ 0 := fun t ht ↦ by
      have h := hcos_pos_of_mem (θ t - π) ⟨by dsimp [θ]; nlinarith [ht.1, Real.pi_pos],
        by dsimp [θ]; nlinarith [ht.2, Real.pi_pos]⟩
      rw [show θ t - π = -(π - θ t) by ring, Real.cos_neg, Real.cos_pi_sub] at h; linarith
    have hsin_nz : ∀ t ∈ Q₃, Real.sin (θ t) ≠ 0 := fun t ht ↦ by
      have h := hsin_pos_of_mem (θ t - π) ⟨by dsimp [θ]; nlinarith [ht.1, Real.pi_pos],
        by dsimp [θ]; nlinarith [ht.2, Real.pi_pos]⟩
      rw [show θ t - π = -(π - θ t) by ring, Real.sin_neg, Real.sin_pi_sub] at h; linarith
    have hθ_cont : Continuous θ := by dsimp [θ]; fun_prop
    have hθ14 : ∀ t : I, (t : ℝ) = 1 / 4 →
        (-π * Real.sin (θ t) / Real.cos (θ t) - π) / 2 = 0 := fun t ht ↦ by
      have h : θ t = π - π / 4 := by dsimp [θ]; rw [ht]; ring
      rw [h, Real.sin_pi_sub, Real.cos_pi_sub, Real.sin_pi_div_four, Real.cos_pi_div_four]
      have hs0 : Real.sqrt 2 / 2 ≠ 0 := by positivity
      field_simp [hs0]; ring
    have hθ12 : ∀ t : I, (t : ℝ) = 1 / 2 →
        (-π * Real.sin (θ t) / Real.cos (θ t) - π) / 2 = -π ∧
        (-π * Real.cos (θ t) / Real.sin (θ t) - π) / 2 = -π := fun t ht ↦ by
      have h : θ t = π + π / 4 := by dsimp [θ]; rw [ht]; ring
      have hsc : Real.sin (θ t) = -Real.sin (π / 4) ∧ Real.cos (θ t) = -Real.cos (π / 4) := by
        rw [h, Real.sin_add, Real.cos_add, Real.sin_pi, Real.cos_pi]; constructor <;> ring
      rw [hsc.1, hsc.2, Real.sin_pi_div_four, Real.cos_pi_div_four]
      have hs0 : Real.sqrt 2 / 2 ≠ 0 := by positivity
      constructor <;> [ (field_simp [hs0]; ring); (field_simp [hs0]; ring) ]
    have hθ34 : ∀ t : I, (t : ℝ) = 3 / 4 →
        (-π * Real.cos (θ t) / Real.sin (θ t) - π) / 2 = 0 := fun t ht ↦ by
      have h : θ t = 2 * π - π / 4 := by dsimp [θ]; rw [ht]; ring
      rw [h, Real.cos_two_pi_sub, Real.sin_two_pi_sub, Real.cos_pi_div_four, Real.sin_pi_div_four]
      have hs0 : Real.sqrt 2 / 2 ≠ 0 := by positivity
      field_simp [hs0]; ring
    have hg₂ : ContinuousOn g₂ Q₂ :=
      (continuousOn_const.sub (continuous_subtype_val.comp_continuousOn <|
        continuous_circleExp.comp_continuousOn <| (ContinuousOn.div
          (continuousOn_const.mul (Real.continuous_sin.comp hθ_cont).continuousOn)
          (Real.continuous_cos.comp hθ_cont).continuousOn hcos_nz |>.sub
            continuousOn_const).div_const 2)).div_const 2
    have hg₃ : ContinuousOn g₃ Q₃ :=
      (continuous_subtype_val.comp_continuousOn <|
        continuous_circleExp.comp_continuousOn <| (ContinuousOn.div
          (continuousOn_const.mul (Real.continuous_cos.comp hθ_cont).continuousOn)
          (Real.continuous_sin.comp hθ_cont).continuousOn hsin_nz |>.sub
            continuousOn_const).div_const 2).neg
    have h1 : ContinuousOn w Q₁ :=
        (continuousOn_const : ContinuousOn (fun _ : I ↦ (0 : ℂ)) Q₁).congr fun t ht ↦ by
      dsimp only [w]; rw [ite_eq_left_iff.mpr fun h ↦ absurd (show (t : ℝ) ≤ 1 / 4 from ht) h]
    have h2 : ContinuousOn w Q₂ := hg₂.congr fun t ht ↦ by
      have ht1 : 1 / 4 ≤ (t : ℝ) := ht.1
      have ht2 : (t : ℝ) ≤ 1 / 2 := ht.2
      dsimp only [w]
      split_ifs with h14
      · dsimp only [g₂]; rw [hθ14 t (le_antisymm h14 ht1), Circle.exp_zero]; norm_num
      · rfl
    have h3 : ContinuousOn w Q₃ := hg₃.congr fun t ht ↦ by
      have ht1 : 1 / 2 ≤ (t : ℝ) := ht.1
      have ht2 : (t : ℝ) ≤ 3 / 4 := ht.2
      dsimp only [w]
      rw [ite_eq_right_iff.mpr fun h ↦ absurd (show (t : ℝ) ≤ 1 / 4 from h) (by linarith)]
      by_cases h12 : (t : ℝ) ≤ 1 / 2
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd h12 h]
        have hpi : (Circle.exp (-π) : ℂ) = -1 := by
          rw [Circle.exp_neg, circle_exp_pi]; norm_num
        obtain ⟨ha, hb⟩ := hθ12 t (le_antisymm h12 ht1)
        dsimp only [g₂, g₃]; rw [ha, hb, hpi]; norm_num
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h h12,
          ite_eq_left_iff.mpr fun h ↦ absurd ht2 h]
    have h4 : ContinuousOn w Q₄ :=
        (continuousOn_const : ContinuousOn (fun _ : I ↦ (-1 : ℂ)) Q₄).congr fun t ht ↦ by
      have ht' : 3 / 4 ≤ (t : ℝ) := ht
      dsimp only [w]
      rw [ite_eq_right_iff.mpr fun h ↦ absurd (show (t : ℝ) ≤ 1 / 4 from h) (by linarith),
        ite_eq_right_iff.mpr fun h ↦ absurd (show (t : ℝ) ≤ 1 / 2 from h) (by linarith)]
      by_cases h34 : (t : ℝ) ≤ 3 / 4
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd h34 h]; dsimp only [g₃]
        rw [hθ34 t (le_antisymm h34 ht'), Circle.exp_zero]; norm_num
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h h34]
    have h12 : ContinuousOn w {t | (t : ℝ) ≤ 1 / 2} :=
      (show {t : I | (t : ℝ) ≤ 1 / 2} = Q₁ ∪ Q₂ from by
        ext t; refine ⟨fun h ↦ (le_total (t : ℝ) (1 / 4)).elim Or.inl (fun h' ↦ Or.inr ⟨h', h⟩),
          fun h ↦ h.elim (fun h' ↦ ?_) (fun h' ↦ h'.2)⟩
        change (t : ℝ) ≤ 1 / 2; have ht14 : (t : ℝ) ≤ 1 / 4 := h'; linarith) ▸
        h1.union_of_isClosed h2 hQ₁ hQ₂
    have h34 : ContinuousOn w {t | 1 / 2 ≤ (t : ℝ)} :=
      (show {t : I | 1 / 2 ≤ (t : ℝ)} = Q₃ ∪ Q₄ from by
        ext t; refine ⟨fun h ↦ (le_total (t : ℝ) (3 / 4)).elim (fun h' ↦ Or.inl ⟨h, h'⟩) Or.inr,
          fun h ↦ h.elim (fun h' ↦ h'.1) (fun h' ↦ ?_)⟩
        change 1 / 2 ≤ (t : ℝ); have ht34 : 3 / 4 ≤ (t : ℝ) := h'; linarith) ▸
        h3.union_of_isClosed h4 hQ₃ hQ₄
    have h1234 : {t : I | (t : ℝ) ≤ 1 / 2} ∪ {t | 1 / 2 ≤ (t : ℝ)} = Set.univ := by
      ext t; exact iff_of_true (le_total (t : ℝ) (1 / 2)) trivial
    exact continuousOn_univ.mp <| h1234 ▸ h12.union_of_isClosed h34
      (isClosed_le continuous_subtype_val continuous_const)
      (isClosed_le continuous_const continuous_subtype_val)
  have hw_mem : ∀ t : I, (γ t, w t) ∈ FigureEightCover := fun t ↦ by
    have hsq_exp : ∀ x : ℝ, (Circle.exp ((x - π) / 2) : ℂ) ^ 2 = -(Circle.exp x : ℂ) := fun x ↦ by
      rw [Circle.coe_exp, Circle.coe_exp, ← Complex.exp_nat_mul]
      push_cast
      rw [show (2 : ℂ) * (((x : ℂ) - π) / 2 * Complex.I) =
          (x : ℂ) * Complex.I + (-(π * Complex.I)) by ring,
        Complex.exp_add, Complex.exp_neg, Complex.exp_pi_mul_I]
      ring
    dsimp only [FigureEightCover]; rw [Set.mem_ofPred_eq]; dsimp only [w]
    split_ifs with h14 h12 h34
    · rw [hret1 t h14]; exact ⟨fun _ ↦ Or.inl rfl, fun _ ↦ Or.inr (by norm_num)⟩
    · have ht1 : 1 / 4 ≤ (t : ℝ) := le_of_not_ge h14
      rw [hret2 t ht1 h12]; refine ⟨fun h2 ↦ ?_, fun _ ↦ Or.inr ?_⟩
      · have hs : (Circle.exp ((-π * Real.sin (θ t) / Real.cos (θ t) - π) / 2) : ℂ) ^ 2 = 1 := by
          rw [hsq_exp, congrArg ((↑) : Circle → ℂ) h2]; simp
        dsimp only [g₂]
        rcases sq_eq_one_iff.mp hs with h | h
        · left; rw [h]; norm_num
        · right; rw [h]; norm_num
      · dsimp only [g₂]
        have hlin : 2 * ((1 - (Circle.exp ((-π * Real.sin (θ t) /
            Real.cos (θ t) - π) / 2) : ℂ)) / 2) - 1 =
            -(Circle.exp ((-π * Real.sin (θ t) / Real.cos (θ t) - π) / 2) : ℂ) := by ring
        rw [hlin, neg_sq]; exact hsq_exp _
    · have ht2 : 1 / 2 ≤ (t : ℝ) := le_of_not_ge h12
      rw [hret3 t ht2 h34]; refine ⟨fun _ ↦ Or.inr ?_, fun h1 ↦ ?_⟩
      · dsimp only [g₃]; rw [neg_sq]; exact hsq_exp _
      · have hs : (Circle.exp ((-π * Real.cos (θ t) / Real.sin (θ t) - π) / 2) : ℂ) ^ 2 = 1 := by
          rw [hsq_exp, congrArg ((↑) : Circle → ℂ) h1]; simp
        dsimp only [g₃]
        rcases sq_eq_one_iff.mp hs with h | h
        · left; rw [h]
        · right; rw [h]; norm_num
    · rw [hret4 t (le_of_not_ge h34)]
      exact ⟨fun h2 ↦ Or.inr (by dsimp only at h2; rw [h2]; norm_num), fun _ ↦ Or.inl rfl⟩
  let Γ : C(I, FigureEightCover) := ⟨fun t ↦ ⟨(γ t, w t), hw_mem t⟩,
    (γ.continuous.prodMk hw_cont).subtype_mk hw_mem⟩
  let R : C(I × I, figureEightSpace) :=
    ⟨fun st ↦ doublePuncturedTorusRetract (H (st.1, doublePuncturedTorusSeamEquiv (α st.2))),
      by fun_prop⟩
  have hcov := isCoveringMap_coverProj
  have hH0 : ∀ t : I, R (0, t) = coverProj (Γ t) := fun t ↦ by
    change doublePuncturedTorusRetract (H (0, doublePuncturedTorusSeamEquiv (α t))) = γ t
    rw [H.apply_zero]; rfl
  let Htilde : C(I × I, FigureEightCover) := hcov.liftHomotopy R Γ hH0
  have hR_const : ∀ t : I, R (1, t) = doublePuncturedTorusRetract x₀ := fun t ↦ by
    change doublePuncturedTorusRetract (H (1, doublePuncturedTorusSeamEquiv (α t))) = _
    rw [H.apply_one]; rfl
  have htop_const : ∀ t : I, Htilde (1, t) = Htilde (1, 0) := fun t ↦ by
    let pTop : C(I, FigureEightCover) := ⟨fun u ↦ Htilde (1, u), by fun_prop⟩
    have heq := hcov.eq_of_comp_eq pTop.continuous continuous_const
      (funext fun u ↦ by
        change coverProj (pTop u) = coverProj (pTop 0)
        have h1 := congrFun (hcov.liftHomotopy_lifts R Γ hH0) (1, u)
        have h0 := congrFun (hcov.liftHomotopy_lifts R Γ hH0) (1, 0)
        change coverProj (pTop u) = R (1, u) at h1
        change coverProj (pTop 0) = R (1, 0) at h0
        rw [h1, h0, hR_const u, hR_const 0])
      0 rfl
    exact congr_fun heq t
  have hα01 : α 0 = α 1 := by
    change Circle.exp (π / 4 + 2 * π * (0 : ℝ)) = Circle.exp (π / 4 + 2 * π * (1 : ℝ))
    rw [mul_zero, add_zero, mul_one, Circle.exp_add, Circle.exp_two_pi, mul_one]
  have hbot : Htilde (0, 0) = Htilde (0, 1) := by
    let rev : C(I, I) :=
      ⟨fun s ↦ ⟨1 - (s : ℝ), by linarith [s.2.1, s.2.2], by linarith [s.2.1, s.2.2]⟩,
        Continuous.subtype_mk (continuous_const.sub continuous_subtype_val) _⟩
    let p₀ : C(I, FigureEightCover) := ⟨fun s ↦ Htilde (rev s, 0), by fun_prop⟩
    let p₁ : C(I, FigureEightCover) := ⟨fun s ↦ Htilde (rev s, 1), by fun_prop⟩
    have heq := hcov.eq_of_comp_eq p₀.continuous p₁.continuous
      (funext fun s ↦ by
        change coverProj (p₀ s) = coverProj (p₁ s)
        have h0 := congrFun (hcov.liftHomotopy_lifts R Γ hH0) (rev s, 0)
        have h1 := congrFun (hcov.liftHomotopy_lifts R Γ hH0) (rev s, 1)
        change coverProj (p₀ s) = R (rev s, 0) at h0
        change coverProj (p₁ s) = R (rev s, 1) at h1
        rw [h0, h1]
        change doublePuncturedTorusRetract (H (rev s, doublePuncturedTorusSeamEquiv (α 0))) =
          doublePuncturedTorusRetract (H (rev s, doublePuncturedTorusSeamEquiv (α 1)))
        rw [hα01])
      0 (by
        have h10 : rev 0 = 1 := Subtype.ext (by dsimp [rev]; norm_num)
        change Htilde (rev 0, 0) = Htilde (rev 0, 1)
        rw [h10, htop_const 1])
    have h01 : rev 1 = 0 := Subtype.ext (by dsimp [rev]; norm_num)
    have hs := congr_fun heq 1
    change Htilde (rev 1, 0) = Htilde (rev 1, 1) at hs
    rwa [h01] at hs
  rw [hcov.liftHomotopy_zero, hcov.liftHomotopy_zero] at hbot
  have hw01 := congrArg (fun q : FigureEightCover ↦ q.1.2) hbot
  dsimp only [Γ, w] at hw01
  norm_num at hw01

end TopologicalSpace

end
