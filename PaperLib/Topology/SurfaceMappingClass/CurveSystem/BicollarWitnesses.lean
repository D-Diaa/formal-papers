module

public import PaperLib.Topology.SurfaceMappingClass.CurveSystem.DoublePuncturedTorus
public import PaperLib.Topology.SurfaceMappingClass.CurveSystem.Examples

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Topology.Homotopy.AmbientIsotopyConj

/-!
# Positive and Cancellation-Sharpness Witnesses for `TransverseBicollar`

Witnesses under standard Lean axioms demonstrating both tightness and sharpness of the bicollar
circle-projection lower bound `TransverseBicollar.circleDegree_natAbs_le_geomIntersectionNum`:

1. **Positive witness on `Circle × Circle`**: `torusMeridianBicollar` equips `torusMeridianCurve`
   with an explicit bicollar, giving `geomIntersectionNum_torusMeridian_torusLongitude_of_bicollar`
   directly from `TransverseBicollar.geomIntersectionNum_eq_of_encard_le`.
2. **Non-minimal cancellation witness on `Circle × Circle`**: `torusWavyMeridianCurve` meets
   `torusMeridianCurve` in `2` canceling points (`degree = 0 < 2`, `geomIntersectionNum = 0`),
   proved in `torusWavyMeridian_cancellation_witness`.
3. **Minimal-position cancellation witness on `DoublePuncturedTorus`**:
   `doublePuncturedTorusCrossCurve` meets `doublePuncturedTorusSeam` in `2` irreducible essential
   intersection points (`degree = 0 < 2`, `geomIntersectionNum = 2`), proved in
   `doublePuncturedTorus_minimal_cancellation_witness` by splitting `Circle \ {z₀}` via the
   Intermediate Value Theorem and detecting the nonvanishing degrees `±1` of two complementary
   circle projections `crossCircleProj false` and `crossCircleProj true`.

## Main declarations

- `TopologicalSpace.torusMeridianBicollar`,
  `TopologicalSpace.torusMeridianBicollar_apply`,
  `TopologicalSpace.geomIntersectionNum_torusMeridian_torusLongitude_of_bicollar`,
  `TopologicalSpace.torusWavyMeridianCurve`,
  `TopologicalSpace.mem_torusWavyMeridianCurve_iff`,
  `TopologicalSpace.torusWavyMeridian_cancellation_witness`
- `TopologicalSpace.crossArc`, `TopologicalSpace.crossArc_mem_puncturedTorusSet`,
  `TopologicalSpace.crossPathFun`, `TopologicalSpace.continuous_crossPathFun`,
  `TopologicalSpace.doublePuncturedTorusCrossPath`,
  `TopologicalSpace.doublePuncturedTorusCrossCurve`,
  `TopologicalSpace.doublePuncturedTorusCrossCurve_def`,
  `TopologicalSpace.doublePuncturedTorus_minimal_cancellation_witness`
-/

public section

noncomputable section

open Real Set Topology
open scoped unitInterval

namespace TopologicalSpace

/-! ### 1. Positive Witness and Cancellation Sharpness on `Circle × Circle` -/

private lemma arcsin_half_eq : Real.arcsin (1 / 2) = π / 6 := by
  rw [← Real.sin_pi_div_six, Real.arcsin_sin (by linarith [Real.pi_pos])
    (by linarith [Real.pi_pos])]

private lemma circle_exp_eq_of_re_pos {b : Circle} (hb : 0 < (b : ℂ).re) :
    ∃ s : I, 0 < (s : ℝ) ∧ (s : ℝ) < 1 ∧ Circle.exp (π * ((s : ℝ) - 1 / 2)) = b := by
  have hsq : (b : ℂ).re ^ 2 + (b : ℂ).im ^ 2 = 1 := by
    have := Complex.sq_norm (b : ℂ); rw [Circle.norm_coe, one_pow, Complex.normSq_apply] at this
    nlinarith [sq (b : ℂ).re, sq (b : ℂ).im]
  have him_sq : (b : ℂ).im ^ 2 < 1 := by nlinarith [sq_pos_iff.mpr hb.ne']
  have him_lt1 : (b : ℂ).im < 1 := by nlinarith
  have him_gt1 : -1 < (b : ℂ).im := by nlinarith
  let θ : ℝ := Real.arcsin (b : ℂ).im
  have hθ_lo : -(π / 2) < θ := by
    rw [← Real.arcsin_neg_one]
    exact Real.strictMonoOn_arcsin (by simp) ⟨him_gt1.le, him_lt1.le⟩ him_gt1
  have hθ_hi : θ < π / 2 := by
    rw [← Real.arcsin_one]
    exact Real.strictMonoOn_arcsin ⟨him_gt1.le, him_lt1.le⟩ (by simp) him_lt1
  let s_val : ℝ := θ / π + 1 / 2
  have hs0 : 0 < s_val := by
    dsimp only [s_val]
    rw [show θ / π + 1 / 2 = (2 * θ + π) / (2 * π) by field_simp [Real.pi_ne_zero]]
    exact div_pos (by linarith) (by positivity)
  have hs1 : s_val < 1 := by
    dsimp only [s_val]
    rw [← sub_pos, show 1 - (θ / π + 1 / 2) = (π - 2 * θ) / (2 * π) by
      field_simp [Real.pi_ne_zero]; ring]
    exact div_pos (by linarith) (by positivity)
  refine ⟨⟨s_val, hs0.le, hs1.le⟩, hs0, hs1, ?_⟩
  have hmul : π * (s_val - 1 / 2) = θ := by
    dsimp only [s_val]; field_simp [Real.pi_ne_zero]; ring
  rw [hmul]
  apply Circle.coe_injective; apply Complex.ext
  · rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Real.cos_arcsin,
      show 1 - (b : ℂ).im ^ 2 = (b : ℂ).re ^ 2 by linarith, Real.sqrt_sq hb.le]
  · rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_im, Real.sin_arcsin him_gt1.le him_lt1.le]

/-- Canonical transverse bicollar around the meridian `torusMeridianCurve` on `Circle × Circle`. -/
@[expose] def torusMeridianBicollar : TransverseBicollar torusMeridianCurve :=
  let bFun : C(torusMeridianCurve × I, Circle × Circle) :=
    ⟨fun cs ↦ (cs.1.1.1, Circle.exp (π * ((cs.2 : ℝ) - 1 / 2))),
      (continuous_fst.comp (continuous_subtype_val.comp continuous_fst)).prodMk
        (Circle.exp.continuous.comp
          (continuous_const.mul
            ((continuous_subtype_val.comp continuous_snd).sub continuous_const)))⟩
  let hg_inj : Function.Injective bFun := fun ⟨c₁, s₁⟩ ⟨c₂, s₂⟩ heq ↦ by
    have hfst : c₁.1.1 = c₂.1.1 := by simpa [bFun] using congrArg Prod.fst heq
    have hc : c₁ = c₂ := Subtype.ext (Prod.ext hfst
      ((mem_torusMeridianCurve_iff.mp c₁.2).trans (mem_torusMeridianCurve_iff.mp c₂.2).symm))
    have hsnd := congrArg (fun p : Circle × Circle ↦ p.2) heq
    dsimp only [bFun, ContinuousMap.coe_mk] at hsnd
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.mp hsnd
    have hpi : 0 < π := Real.pi_pos
    have hm0 : m = 0 := by
      have h1 : (-1 : ℤ) < m := by
        exact_mod_cast (by nlinarith [s₁.2.1, s₁.2.2, s₂.2.1, s₂.2.2] : (-1 : ℝ) < m)
      have h2 : m < (1 : ℤ) := by
        exact_mod_cast (by nlinarith [s₁.2.1, s₁.2.2, s₂.2.1, s₂.2.2] : (m : ℝ) < 1)
      omega
    rw [hm0, Int.cast_zero, zero_mul, add_zero] at hm
    have hs : s₁ = s₂ := Subtype.ext (by
      linarith [(mul_eq_zero.mp (by linarith : π * ((s₁ : ℝ) - (s₂ : ℝ)) = 0)).resolve_left
        hpi.ne'])
    exact Prod.ext hc hs
  let hg_open : IsOpen (bFun ''
      (Set.univ ×ˢ {s : I | 0 < (s : ℝ) ∧ (s : ℝ) < 1})) := by
    have himg : bFun ''
        (Set.univ ×ˢ {s : I | 0 < (s : ℝ) ∧ (s : ℝ) < 1}) =
        {p : Circle × Circle | 0 < (p.2 : ℂ).re} := by
      ext ⟨a, b⟩; constructor
      · rintro ⟨⟨c, s⟩, ⟨_, hs0, hs1⟩, heq⟩
        have hb := congrArg (fun p : Circle × Circle ↦ p.2) heq
        dsimp only [bFun, ContinuousMap.coe_mk] at hb
        rw [Set.mem_ofPred_eq, ← hb, Circle.coe_exp, Complex.exp_ofReal_mul_I_re]
        exact Real.cos_pos_of_mem_Ioo
          ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
      · intro hb
        rw [Set.mem_ofPred_eq] at hb
        obtain ⟨s, hs0, hs1, hsb⟩ := circle_exp_eq_of_re_pos hb
        refine ⟨(⟨(a, 1), mem_torusMeridianCurve_iff.mpr rfl⟩, s), ⟨mem_univ _, hs0, hs1⟩, ?_⟩
        exact Prod.ext rfl hsb
    rw [himg]; exact isOpen_lt continuous_const
      (Complex.continuous_re.comp (continuous_subtype_val.comp continuous_snd))
  have hc_compact : IsCompact torusMeridianCurve := by
    have hrange : torusMeridianCurve = Set.range (fun z : Circle ↦ (z, (1 : Circle))) := by
      ext ⟨a, b⟩; simp [eq_comm]
    rw [hrange]; exact isCompact_range (continuous_id.prodMk continuous_const)
  { toContinuousMap := bFun
    isClosedEmbedding :=
      have _ : CompactSpace torusMeridianCurve := isCompact_iff_compactSpace.mp hc_compact
      bFun.continuous.isClosedEmbedding hg_inj
    isOpen_interior := hg_open
    map_midline := fun c ↦ by
      dsimp only [bFun, ContinuousMap.coe_mk]
      ext <;> [rfl; (simp [(mem_torusMeridianCurve_iff.mp c.2)])] }

/-- Evaluation of `torusMeridianBicollar`. -/
@[simp, grind =]
theorem torusMeridianBicollar_apply (c : torusMeridianCurve) (s : I) :
    torusMeridianBicollar (c, s) = (c.1.1, Circle.exp (π * ((s : ℝ) - 1 / 2))) := rfl

/-- Positive witness: `geomIntersectionNum torusMeridianClass torusLongitudeClass = 1` via
`torusMeridianBicollar.geomIntersectionNum_eq_of_encard_le` and a unit-degree longitude lift. -/
theorem geomIntersectionNum_torusMeridian_torusLongitude_of_bicollar :
    geomIntersectionNum torusMeridianClass torusLongitudeClass = 1 := by
  let φ₂ : Circle ≃ₜ torusLongitudeCurve :=
    { toFun := fun b ↦ ⟨(1, b), mem_torusLongitudeCurve_iff.mpr rfl⟩
      invFun := fun p ↦ p.1.2
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨⟨_, _⟩, hp⟩ ↦ Subtype.ext (Prod.ext (mem_torusLongitudeCurve_iff.mp hp).symm
        rfl)
      continuous_toFun := Continuous.subtype_mk (continuous_const.prodMk continuous_id) _
      continuous_invFun := continuous_snd.comp continuous_subtype_val }
  have hdeg : (circleRestrict torusMeridianBicollar.circleProj φ₂).circleDegree = 1 := by
    rw [ContinuousMap.circleDegree_def]
    let g₁ (t : I) : ℝ := 2 * π * (2 * (t : ℝ) + 1 / 2)
    let g₂ (t : I) : ℝ := 2 * π
    let g₃ (t : I) : ℝ := 2 * π * (2 * (t : ℝ) - 1 / 2)
    let θ (t : I) : ℝ := if (t : ℝ) ≤ 1 / 4 then g₁ t else if (t : ℝ) ≤ 3 / 4 then g₂ t else g₃ t
    refine Circle.degree_eq_of_sub_eq _ (θ := θ) ?_ ?_ (by
      dsimp only [θ, g₁, g₃]; simp only [Set.Icc.coe_zero, Set.Icc.coe_one]
      rw [ite_eq_right_iff.mpr (by norm_num), ite_eq_right_iff.mpr (by norm_num),
        ite_eq_left_iff.mpr (by norm_num)]; ring)
    · let Q₁ : Set I := {t | (t : ℝ) ≤ 1 / 4}
      let Q₂ : Set I := {t | 1 / 4 ≤ (t : ℝ) ∧ (t : ℝ) ≤ 3 / 4}
      let Q₃ : Set I := {t | 3 / 4 ≤ (t : ℝ)}
      have hQ₁ : IsClosed Q₁ := isClosed_le continuous_subtype_val continuous_const
      have hQ₂ : IsClosed Q₂ := (isClosed_le continuous_const continuous_subtype_val).inter
        (isClosed_le continuous_subtype_val continuous_const)
      have hQ₃ : IsClosed Q₃ := isClosed_le continuous_const continuous_subtype_val
      have h1 : ContinuousOn θ Q₁ :=
        (by dsimp [g₁]; fun_prop : Continuous g₁).continuousOn.congr fun t ht ↦ by
          dsimp only [θ]; rw [ite_eq_left_iff.mpr fun h ↦ absurd (show (t : ℝ) ≤ 1 / 4 from ht) h]
      have h2 : ContinuousOn θ Q₂ :=
        (by dsimp [g₂]; fun_prop : Continuous g₂).continuousOn.congr fun t ht ↦ by
          dsimp only [θ]
          by_cases h14 : (t : ℝ) ≤ 1 / 4
          · rw [ite_eq_left_iff.mpr fun h ↦ absurd h14 h]
            dsimp only [g₁, g₂]; rw [show (t : ℝ) = 1 / 4 from le_antisymm h14 ht.1]; ring
          · rw [ite_eq_right_iff.mpr fun h ↦ absurd h h14,
              ite_eq_left_iff.mpr fun h ↦ absurd (show (t : ℝ) ≤ 3 / 4 from ht.2) h]
      have h3 : ContinuousOn θ Q₃ :=
        (by dsimp [g₃]; fun_prop : Continuous g₃).continuousOn.congr fun t ht ↦ by
          dsimp only [θ]
          rw [ite_eq_right_iff.mpr fun h ↦ absurd (show (t : ℝ) ≤ 1 / 4 from h)
            (by linarith [show 3 / 4 ≤ (t : ℝ) from ht])]
          by_cases h34 : (t : ℝ) ≤ 3 / 4
          · rw [ite_eq_left_iff.mpr fun h ↦ absurd h34 h]
            dsimp only [g₂, g₃]; rw [show (t : ℝ) = 3 / 4 from le_antisymm h34 ht]; ring
          · rw [ite_eq_right_iff.mpr fun h ↦ absurd h h34]
      have h12 : ContinuousOn θ {t : I | (t : ℝ) ≤ 3 / 4} :=
        (show {t : I | (t : ℝ) ≤ 3 / 4} = Q₁ ∪ Q₂ from by
          ext t; exact ⟨fun h ↦ (le_total (t : ℝ) (1 / 4)).elim Or.inl (fun h' ↦ Or.inr ⟨h', h⟩),
            fun h ↦ h.elim
              (fun h' ↦ by change (t : ℝ) ≤ 3 / 4; linarith [show (t : ℝ) ≤ 1 / 4 from h'])
              And.right⟩) ▸ h1.union_of_isClosed h2 hQ₁ hQ₂
      have h123 : {t : I | (t : ℝ) ≤ 3 / 4} ∪ Q₃ = Set.univ := by
        ext t; exact iff_of_true (le_total (t : ℝ) (3 / 4)) trivial
      exact continuousOn_univ.mp <| h123 ▸ h12.union_of_isClosed h3
        (isClosed_le continuous_subtype_val continuous_const) hQ₃
    · intro t
      change Circle.exp (θ t) = torusMeridianBicollar.circleProj ((1 : Circle), Circle.expLoop t)
      have hb_eq : Circle.expLoop t = Circle.exp (2 * π * (t : ℝ)) := Circle.expLoop_apply t
      dsimp only [θ]; split_ifs with h14 h34
      · have hs : (2 * (t : ℝ) + 1 / 2) ∈ I := ⟨by linarith [t.2.1], by linarith⟩
        have hpt : ((1 : Circle), Circle.expLoop t) =
            torusMeridianBicollar (⟨((1 : Circle), (1 : Circle)),
              mem_torusMeridianCurve_iff.mpr rfl⟩, ⟨2 * (t : ℝ) + 1 / 2, hs⟩) := by
          rw [torusMeridianBicollar_apply]
          exact Prod.ext rfl (by rw [hb_eq]; apply congrArg Circle.exp; ring)
        rw [hpt, torusMeridianBicollar.circleProj_apply_collar, TauCeti.unitToCircle_apply]
      · have hnot : ((1 : Circle), Circle.expLoop t) ∉ torusMeridianBicollar.interior := by
          intro hx; obtain ⟨c, s, ⟨hs0, hs1⟩, heq⟩ := torusMeridianBicollar.mem_interior_iff.mp hx
          have hcos : 0 < (Circle.expLoop t : ℂ).re := by
            have heq2 := congrArg (fun p : Circle × Circle ↦ (p.2 : ℂ).re) heq
            dsimp only at heq2; rw [torusMeridianBicollar_apply] at heq2
            rw [← heq2, Circle.coe_exp, Complex.exp_ofReal_mul_I_re]
            exact Real.cos_pos_of_mem_Ioo ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
          rw [hb_eq, Circle.coe_exp, Complex.exp_ofReal_mul_I_re] at hcos
          have hle : Real.cos (2 * π * (t : ℝ)) ≤ 0 := Real.cos_nonpos_of_pi_div_two_le_of_le
            (by nlinarith [not_le.mp h14, Real.pi_pos]) (by nlinarith [Real.pi_pos])
          linarith
        rw [torusMeridianBicollar.circleProj_apply_of_notMem_interior hnot]
        dsimp only [g₂]; exact Circle.exp_two_pi
      · have hs : (2 * (t : ℝ) - 3 / 2) ∈ I := ⟨by linarith [not_le.mp h34], by linarith [t.2.2]⟩
        have hpt : ((1 : Circle), Circle.expLoop t) =
            torusMeridianBicollar (⟨((1 : Circle), (1 : Circle)),
              mem_torusMeridianCurve_iff.mpr rfl⟩, ⟨2 * (t : ℝ) - 3 / 2, hs⟩) := by
          rw [torusMeridianBicollar_apply]
          exact Prod.ext rfl (by
            rw [hb_eq, show (2 * π * (t : ℝ)) = π * ((2 * (t : ℝ) - 3 / 2) - 1 / 2) + 2 * π by
              ring, Circle.exp_add, Circle.exp_two_pi, mul_one])
        rw [hpt, torusMeridianBicollar.circleProj_apply_collar, TauCeti.unitToCircle_apply]
        dsimp only [g₃]; rw [show 2 * π * (2 * (t : ℝ) - 1 / 2) =
          2 * π * (2 * (t : ℝ) - 3 / 2) + 2 * π by ring, Circle.exp_add, Circle.exp_two_pi,
          mul_one]
  have hinter : torusMeridianCurve ∩ torusLongitudeCurve =
      {((1 : Circle), (1 : Circle))} := by ext ⟨a, b⟩; simp [and_comm]
  have hle : (torusMeridianCurve ∩ torusLongitudeCurve).encard ≤
      ((circleRestrict torusMeridianBicollar.circleProj φ₂).circleDegree.natAbs : ℕ∞) := by
    rw [hinter, Set.encard_singleton, hdeg]; norm_num
  rw [torusMeridianClass_def, torusLongitudeClass_def]
  simpa [hdeg] using
    torusMeridianBicollar.geomIntersectionNum_eq_of_encard_le
      isEssentialSimpleClosedCurve_torusMeridianCurve
      isEssentialSimpleClosedCurve_torusLongitudeCurve φ₂ hle

/-- Wavy meridian curve `{(z, exp ((1 / 2) * Im z))}` on `Circle × Circle` meeting
`torusMeridianCurve` in `2` canceling points (`(1, 1)` and `(-1, 1)`). -/
@[expose] def torusWavyMeridianCurve : Set (Circle × Circle) :=
  {p | p.2 = Circle.exp ((1 / 2 : ℝ) * (p.1 : ℂ).im)}

/-- Membership characterization for `torusWavyMeridianCurve`. -/
@[simp, grind =]
theorem mem_torusWavyMeridianCurve_iff {p : Circle × Circle} :
    p ∈ torusWavyMeridianCurve ↔ p.2 = Circle.exp ((1 / 2 : ℝ) * (p.1 : ℂ).im) := Iff.rfl

/-- **Cancellation sharpness counterexample #1 (non-minimal cancellation on `Circle × Circle`)**:
`torusWavyMeridianCurve` is essential (`[torusWavyMeridianCurve] = [torusMeridianCurve]`) and meets
`torusMeridianCurve` in `2` canceling points, while `(circleRestrict
torusMeridianBicollar.circleProj φ₂).circleDegree = 0 < 2` and `geomIntersectionNum = 0 < 2`. -/
theorem torusWavyMeridian_cancellation_witness :
    ∃ (h₂ : IsEssentialSimpleClosedCurve torusWavyMeridianCurve)
      (φ₂ : Circle ≃ₜ torusWavyMeridianCurve),
      (circleRestrict torusMeridianBicollar.circleProj φ₂).circleDegree = 0 ∧
      (torusMeridianCurve ∩ torusWavyMeridianCurve).encard = 2 ∧
      geomIntersectionNum torusMeridianClass
        (EssentialCurveClass.mk torusWavyMeridianCurve h₂) = 0 := by
  let e : (I × (Circle × Circle)) ≃ₜ (I × (Circle × Circle)) :=
    ⟨⟨fun q ↦ (q.1, (q.2.1, Circle.exp ((q.1 : ℝ) * (1 / 2 * (q.2.1 : ℂ).im)) * q.2.2)),
      fun q ↦ (q.1, (q.2.1, (Circle.exp ((q.1 : ℝ) * (1 / 2 * (q.2.1 : ℂ).im)))⁻¹ * q.2.2)),
      fun ⟨_, _, _⟩ ↦ by simp, fun ⟨_, _, _⟩ ↦ by simp⟩, by fun_prop, by fun_prop⟩
  let Φ : TauCeti.AmbientIsotopy (Circle × Circle) :=
    ⟨⟨fun q ↦ (q.2.1, Circle.exp ((q.1 : ℝ) * (1 / 2 * (q.2.1 : ℂ).im)) * q.2.2), by fun_prop⟩,
      e.isHomeomorph, fun ⟨_, _⟩ ↦ by simp⟩
  have himg : Φ.finalHomeomorph '' torusMeridianCurve = torusWavyMeridianCurve := by
    ext ⟨a, b⟩; constructor
    · rintro ⟨⟨a', b'⟩, hb', heq⟩
      rw [mem_torusMeridianCurve_iff] at hb'
      have h1 : a' = a := by
        simpa [Φ, TauCeti.AmbientIsotopy.finalHomeomorph_apply,
          TauCeti.AmbientIsotopy.final_apply] using congrArg Prod.fst heq
      have h2 : Circle.exp (1 / 2 * (a' : ℂ).im) * b' = b := by
        simpa [Φ, TauCeti.AmbientIsotopy.finalHomeomorph_apply,
          TauCeti.AmbientIsotopy.final_apply] using congrArg Prod.snd heq
      rw [mem_torusWavyMeridianCurve_iff]; dsimp only
      rw [← h2, h1, show b' = 1 from hb', mul_one]
    · intro hab
      rw [mem_torusWavyMeridianCurve_iff] at hab
      refine ⟨(a, 1), mem_torusMeridianCurve_iff.mpr rfl, ?_⟩
      apply Prod.ext
      · simp [Φ, TauCeti.AmbientIsotopy.finalHomeomorph_apply,
          TauCeti.AmbientIsotopy.final_apply]
      · simp only [Φ, TauCeti.AmbientIsotopy.finalHomeomorph_apply,
          TauCeti.AmbientIsotopy.final_apply]
        change Circle.exp (((1 : I) : ℝ) * (1 / 2 * (a : ℂ).im)) * (1 : Circle) = b
        rw [Set.Icc.coe_one, one_mul, mul_one]; exact hab.symm
  have h₂ : IsEssentialSimpleClosedCurve torusWavyMeridianCurve :=
    himg ▸ isEssentialSimpleClosedCurve_torusMeridianCurve.image Φ.finalHomeomorph
  have hiso : EssentialCurveClass.mk torusWavyMeridianCurve h₂ = torusMeridianClass :=
    EssentialCurveClass.mk_eq_mk_iff.mpr (IsAmbientlyIsotopicSet.symm ⟨Φ, himg⟩)
  have hgeom : geomIntersectionNum torusMeridianClass
      (EssentialCurveClass.mk torusWavyMeridianCurve h₂) = 0 := by
    rw [hiso]; exact geomIntersectionNum_torusMeridian_self
  have hinter : torusMeridianCurve ∩ torusWavyMeridianCurve =
      {((1 : Circle), (1 : Circle)), ((-1 : Circle), (1 : Circle))} := by
    ext ⟨a, b⟩; constructor
    · rintro ⟨h1, h2⟩
      rw [mem_torusMeridianCurve_iff] at h1; rw [mem_torusWavyMeridianCurve_iff, h1] at h2
      obtain ⟨m, hm⟩ := Circle.exp_eq_exp.mp (h2.symm.trans Circle.exp_zero.symm)
      have him_bd := abs_le.mp ((Complex.abs_im_le_norm (a : ℂ)).trans_eq (Circle.norm_coe a))
      have hm0 : m = 0 := by
        have h1' : (-1 : ℤ) < m := by
          exact_mod_cast (by nlinarith [him_bd.1, Real.two_le_pi] : (-1 : ℝ) < m)
        have h2' : m < (1 : ℤ) := by
          exact_mod_cast (by nlinarith [him_bd.2, Real.two_le_pi] : (m : ℝ) < 1)
        omega
      rw [hm0, Int.cast_zero, zero_mul, add_zero] at hm
      have him0 : (a : ℂ).im = 0 := by linarith
      have hre_sq : (a : ℂ).re ^ 2 = 1 := by
        have := Complex.sq_norm (a : ℂ)
        rw [Circle.norm_coe, one_pow, Complex.normSq_apply] at this
        nlinarith [sq (a : ℂ).re, him0]
      rcases sq_eq_one_iff.mp hre_sq with hre1 | hre1
      · left; exact Prod.ext (Subtype.ext (Complex.ext hre1 him0)) h1
      · right; exact Prod.ext (Subtype.ext (Complex.ext hre1 (him0.trans (by simp)))) h1
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp
  have hencard : (torusMeridianCurve ∩ torusWavyMeridianCurve).encard = 2 := by
    rw [hinter, Set.encard_pair]
    exact fun h ↦ Circle.neg_ne_self (1 : Circle) (congrArg Prod.fst h).symm
  let φ : Circle ≃ₜ torusWavyMeridianCurve :=
    { toFun := fun z ↦ ⟨(z, Circle.exp ((1 / 2 : ℝ) * (z : ℂ).im)),
        mem_torusWavyMeridianCurve_iff.mpr rfl⟩
      invFun := fun p ↦ p.1.1, left_inv := fun _ ↦ rfl
      right_inv := fun ⟨⟨_, _⟩, hz⟩ ↦
        Subtype.ext (Prod.ext rfl (mem_torusWavyMeridianCurve_iff.mp hz).symm)
      continuous_toFun := Continuous.subtype_mk (continuous_id.prodMk (by fun_prop)) _
      continuous_invFun := continuous_fst.comp continuous_subtype_val }
  have hdeg : (circleRestrict torusMeridianBicollar.circleProj φ).circleDegree = 0 := by
    have hne_one : ∀ z : Circle,
        circleRestrict torusMeridianBicollar.circleProj φ z ≠ 1 := fun z ↦ by
      change torusMeridianBicollar.circleProj (z, Circle.exp ((1 / 2 : ℝ) * (z : ℂ).im)) ≠ 1
      have him_bd := abs_le.mp ((Complex.abs_im_le_norm (z : ℂ)).trans_eq (Circle.norm_coe z))
      have hlo : 0 < (z : ℂ).im / (2 * π) + 1 / 2 := by
        rw [show (z : ℂ).im / (2 * π) + 1 / 2 = (2 * π + 2 * (z : ℂ).im) / (4 * π) by
          field_simp [Real.pi_ne_zero]; ring]
        exact div_pos (by nlinarith [Real.two_le_pi]) (by positivity)
      have hhi : (z : ℂ).im / (2 * π) + 1 / 2 < 1 := by
        rw [← sub_pos, show 1 - ((z : ℂ).im / (2 * π) + 1 / 2) =
            (2 * π - 2 * (z : ℂ).im) / (4 * π) by field_simp [Real.pi_ne_zero]; ring]
        exact div_pos (by nlinarith [Real.two_le_pi]) (by positivity)
      let s : I := ⟨(z : ℂ).im / (2 * π) + 1 / 2, hlo.le, hhi.le⟩
      have hpt : (z, Circle.exp ((1 / 2 : ℝ) * (z : ℂ).im)) =
          torusMeridianBicollar (⟨(z, 1), mem_torusMeridianCurve_iff.mpr rfl⟩, s) := by
        rw [torusMeridianBicollar_apply]
        exact Prod.ext rfl (congrArg Circle.exp (by
          dsimp only [s]; field_simp [Real.pi_ne_zero]; ring))
      rw [hpt, torusMeridianBicollar.circleProj_apply_collar]
      intro h_one; rw [TauCeti.unitToCircle_eq_one_iff] at h_one
      rcases h_one with hs0 | hs1
      · exact hlo.ne' (congrArg Subtype.val hs0)
      · exact hhi.ne (congrArg Subtype.val hs1)
    rw [ContinuousMap.circleDegree_def]
    exact Circle.degree_eq_zero_of_forall_ne _ fun t ↦ hne_one (Circle.expLoop t)
  exact ⟨h₂, φ, hdeg, hencard, hgeom⟩

/-! ### 2. Minimal-Position Cancellation Sharpness on `DoublePuncturedTorus` -/

/-- Arc on the first torus factor running from `seamParamMap 1` to `seamParamMap (-1)`. -/
@[expose] def crossArc (t : ℝ) : Circle × Circle :=
  (Circle.exp (π / 6 + (5 * π / 3) * t), 1)

private lemma crossArc_zero : crossArc 0 = seamParamMap 1 := by
  dsimp only [crossArc]; rw [mul_zero, add_zero, seamParamMap_apply]
  apply Prod.ext <;> apply Circle.coe_injective <;> apply Complex.ext
  · rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Real.cos_pi_div_six, circleHalf_re,
      Circle.coe_one, Complex.one_re]
    norm_num
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  · rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_im, Real.sin_pi_div_six, circleHalf_im,
      Circle.coe_one, Complex.one_re]; norm_num
  · rw [circleHalf_re, Circle.coe_one, Complex.one_re, Complex.one_im]; norm_num
  · rw [circleHalf_im, Circle.coe_one, Complex.one_im]; norm_num

private lemma crossArc_one : crossArc 1 = seamParamMap (-1) := by
  dsimp only [crossArc]
  rw [mul_one, show π / 6 + 5 * π / 3 = 2 * π - π / 6 by ring, seamParamMap_apply]
  apply Prod.ext <;> apply Circle.coe_injective <;> apply Complex.ext
  · rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Real.cos_two_pi_sub, Real.cos_pi_div_six,
      circleHalf_re, Circle.coe_neg, Circle.coe_one, Complex.neg_re, Complex.one_re]
    norm_num
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  · rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_im, Real.sin_two_pi_sub, Real.sin_pi_div_six,
      circleHalf_im, Circle.coe_neg, Circle.coe_one, Complex.neg_re, Complex.one_re]; norm_num
  · rw [Circle.coe_one, Complex.one_re, circleHalf_re, Circle.coe_neg, Circle.coe_one,
      Complex.neg_im, Complex.one_im]; norm_num
  · rw [Circle.coe_one, Complex.one_im, circleHalf_im, Circle.coe_neg, Circle.coe_one,
      Complex.neg_im, Complex.one_im]; norm_num

private lemma crossArc_radial_ge {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    1 / 2 ≤ circleRadial (crossArc t).1 := by
  let φ := π / 6 + (5 * π / 3) * t
  have hφ0 : π / 6 ≤ φ := by dsimp [φ]; nlinarith [Real.pi_pos]
  have hφ1 : φ ≤ 11 * π / 6 := by dsimp [φ]; nlinarith [Real.pi_pos]
  change 1 / 2 ≤ circleRadial (Circle.exp φ)
  rw [circleRadial_def]
  simp only [Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  split_ifs with hcos
  · rcases le_or_gt φ (π / 2) with h | h
    · have hsin := Real.strictMonoOn_sin.monotoneOn
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
        ⟨by linarith [Real.pi_pos], h⟩ hφ0
      rw [Real.sin_pi_div_six] at hsin; exact hsin.trans (le_abs_self _)
    · have hge : 3 * π / 2 ≤ φ := by
        by_contra hlt; push Not at hlt
        have := Real.cos_neg_of_pi_div_two_lt_of_lt h (by linarith : φ < π + π / 2); linarith
      have hsub := Real.strictMonoOn_sin.monotoneOn
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
        ⟨by linarith [Real.pi_pos], by linarith⟩ (by linarith : π / 6 ≤ 2 * π - φ)
      rw [Real.sin_two_pi_sub, Real.sin_pi_div_six] at hsub
      exact hsub.trans (neg_le_abs _)
  · have := (Complex.abs_im_le_norm (Circle.exp φ : ℂ)).trans_eq (Circle.norm_coe _)
    simp only [Circle.coe_exp, Complex.exp_ofReal_mul_I_im] at this; linarith

private lemma crossArc_radial_gt {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    1 / 2 < circleRadial (crossArc t).1 := by
  let φ := π / 6 + (5 * π / 3) * t
  have hφ0 : π / 6 < φ := by dsimp [φ]; nlinarith [Real.pi_pos]
  have hφ1 : φ < 11 * π / 6 := by dsimp [φ]; nlinarith [Real.pi_pos]
  change 1 / 2 < circleRadial (Circle.exp φ)
  rw [circleRadial_def]
  simp only [Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  split_ifs with hcos
  · rcases le_or_gt φ (π / 2) with h | h
    · have := Real.strictMonoOn_sin ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
        ⟨by linarith [Real.pi_pos], h⟩ hφ0
      rw [Real.sin_pi_div_six] at this; exact this.trans_le (le_abs_self _)
    · have hge : 3 * π / 2 ≤ φ := by
        by_contra hlt; push Not at hlt
        have := Real.cos_neg_of_pi_div_two_lt_of_lt h (by linarith : φ < π + π / 2); linarith
      have := Real.strictMonoOn_sin ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
        ⟨by linarith [Real.pi_pos], by linarith⟩ (by linarith : π / 6 < 2 * π - φ)
      rw [Real.sin_two_pi_sub, Real.sin_pi_div_six] at this
      exact this.trans_le (neg_le_abs _)
  · have := (Complex.abs_im_le_norm (Circle.exp φ : ℂ)).trans_eq (Circle.norm_coe _)
    simp only [Circle.coe_exp, Complex.exp_ofReal_mul_I_im] at this; linarith

/-- Every point along `crossArc t` (`t ∈ [0, 1]`) lies inside `puncturedTorusSet`. -/
theorem crossArc_mem_puncturedTorusSet {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    crossArc t ∈ puncturedTorusSet := by
  change 1 / 4 ≤ circleRadial (crossArc t).1 ^ 2 + circleRadial (crossArc t).2 ^ 2
  nlinarith [crossArc_radial_ge ht0 ht1, sq_nonneg (circleRadial (crossArc t).2)]

/-- Piecewise parametrization of the closed crossing loop in `DoublePuncturedTorus`. -/
@[expose] def crossPathFun (u : I) : DoublePuncturedTorus :=
  if hu1 : (u : ℝ) ≤ 1 / 2 then
    doublePuncturedTorusMk
      (Sum.inl (false, ⟨crossArc (2 * (u : ℝ)),
        crossArc_mem_puncturedTorusSet (by linarith [u.2.1]) (by linarith)⟩))
  else if hu2 : (u : ℝ) ≤ 5 / 8 then
    doublePuncturedTorusMk
      (Sum.inr ((-1 : Circle), ⟨8 * (u : ℝ) - 4, by linarith, by linarith⟩))
  else if hu3 : (u : ℝ) ≤ 7 / 8 then
    doublePuncturedTorusMk
      (Sum.inl (true, ⟨crossArc (7 / 2 - 4 * (u : ℝ)),
        crossArc_mem_puncturedTorusSet (by linarith) (by linarith)⟩))
  else
    doublePuncturedTorusMk
      (Sum.inr ((1 : Circle), ⟨8 - 8 * (u : ℝ), by linarith [u.2.2], by linarith⟩))

private lemma crossPathFun_sec1 {u : I} (hu : (u : ℝ) ≤ 1 / 2) :
    crossPathFun u = doublePuncturedTorusMk (Sum.inl (false, ⟨crossArc (2 * (u : ℝ)),
      crossArc_mem_puncturedTorusSet (by linarith [u.2.1]) (by linarith)⟩)) :=
  dite_eq_left hu

private lemma crossPathFun_sec2 {u : I} (hu1 : 1 / 2 < (u : ℝ)) (hu2 : (u : ℝ) ≤ 5 / 8) :
    crossPathFun u = doublePuncturedTorusMk
      (Sum.inr ((-1 : Circle), ⟨8 * (u : ℝ) - 4, by linarith, by linarith⟩)) := by
  dsimp only [crossPathFun]
  rw [dite_eq_right (not_le.mpr hu1), dite_eq_left hu2]

private lemma crossPathFun_sec3 {u : I} (hu1 : 5 / 8 < (u : ℝ)) (hu2 : (u : ℝ) ≤ 7 / 8) :
    crossPathFun u = doublePuncturedTorusMk (Sum.inl (true, ⟨crossArc (7 / 2 - 4 * (u : ℝ)),
      crossArc_mem_puncturedTorusSet (by linarith) (by linarith)⟩)) := by
  dsimp only [crossPathFun]
  rw [dite_eq_right (by linarith), dite_eq_right (not_le.mpr hu1), dite_eq_left hu2]

private lemma crossPathFun_sec4 {u : I} (hu : 7 / 8 < (u : ℝ)) :
    crossPathFun u = doublePuncturedTorusMk
      (Sum.inr ((1 : Circle), ⟨8 - 8 * (u : ℝ), by linarith [u.2.2], by linarith⟩)) := by
  dsimp only [crossPathFun]
  rw [dite_eq_right (by linarith), dite_eq_right (by linarith), dite_eq_right (not_le.mpr hu)]

private lemma continuous_of_piecewise4 {X : Type*} [TopologicalSpace X] {f : I → X}
    (h1 : ContinuousOn f {u | (u : ℝ) ≤ 1 / 2})
    (h2 : ContinuousOn f {u | 1 / 2 ≤ (u : ℝ) ∧ (u : ℝ) ≤ 5 / 8})
    (h3 : ContinuousOn f {u | 5 / 8 ≤ (u : ℝ) ∧ (u : ℝ) ≤ 7 / 8})
    (h4 : ContinuousOn f {u | 7 / 8 ≤ (u : ℝ)}) : Continuous f := by
  have hQ₁ : IsClosed {u : I | (u : ℝ) ≤ 1 / 2} :=
    isClosed_le continuous_subtype_val continuous_const
  have hQ₂ : IsClosed {u : I | 1 / 2 ≤ (u : ℝ) ∧ (u : ℝ) ≤ 5 / 8} :=
    (isClosed_le continuous_const continuous_subtype_val).inter
      (isClosed_le continuous_subtype_val continuous_const)
  have hQ₃ : IsClosed {u : I | 5 / 8 ≤ (u : ℝ) ∧ (u : ℝ) ≤ 7 / 8} :=
    (isClosed_le continuous_const continuous_subtype_val).inter
      (isClosed_le continuous_subtype_val continuous_const)
  have hQ₄ : IsClosed {u : I | 7 / 8 ≤ (u : ℝ)} :=
    isClosed_le continuous_const continuous_subtype_val
  have h12 : ContinuousOn f {u | (u : ℝ) ≤ 5 / 8} :=
    (show ({u : I | (u : ℝ) ≤ 5 / 8} : Set I) = ({u : I | (u : ℝ) ≤ 1 / 2} : Set I) ∪
        ({u : I | 1 / 2 ≤ (u : ℝ) ∧ (u : ℝ) ≤ 5 / 8} : Set I) from by
      ext u; exact ⟨fun h ↦ (le_total (u : ℝ) (1 / 2)).elim Or.inl (fun h' ↦ Or.inr ⟨h', h⟩),
        fun h ↦ h.elim
          (fun h' ↦ by change (u : ℝ) ≤ 5 / 8; linarith [show (u : ℝ) ≤ 1 / 2 from h'])
          And.right⟩) ▸ h1.union_of_isClosed h2 hQ₁ hQ₂
  have h34 : ContinuousOn f {u | 5 / 8 ≤ (u : ℝ)} :=
    (show ({u : I | 5 / 8 ≤ (u : ℝ)} : Set I) =
        ({u : I | 5 / 8 ≤ (u : ℝ) ∧ (u : ℝ) ≤ 7 / 8} : Set I) ∪
          ({u : I | 7 / 8 ≤ (u : ℝ)} : Set I) from by
      ext u; exact ⟨fun h ↦ (le_total (u : ℝ) (7 / 8)).elim (fun h' ↦ Or.inl ⟨h, h'⟩) Or.inr,
        fun h ↦ h.elim And.left
          (fun h' ↦ by change 5 / 8 ≤ (u : ℝ); linarith [show 7 / 8 ≤ (u : ℝ) from h'])⟩) ▸
      h3.union_of_isClosed h4 hQ₃ hQ₄
  have h1234 : ({u : I | (u : ℝ) ≤ 5 / 8} : Set I) ∪ ({u : I | 5 / 8 ≤ (u : ℝ)} : Set I) =
      Set.univ := by
    ext u; exact iff_of_true (le_total (u : ℝ) (5 / 8)) trivial
  exact continuousOn_univ.mp <| h1234 ▸ h12.union_of_isClosed h34
    (isClosed_le continuous_subtype_val continuous_const)
    (isClosed_le continuous_const continuous_subtype_val)

/-- Continuity of `crossPathFun`. -/
theorem continuous_crossPathFun : Continuous crossPathFun := by
  have hmk_inl : ∀ b : Bool, ∀ a c : ℝ, Continuous (fun u : I ↦
      doublePuncturedTorusMk (Sum.inl (b, ⟨crossArc (max 0 (min 1 (a + c * (u : ℝ)))),
        crossArc_mem_puncturedTorusSet (le_max_left _ _)
          (max_le zero_le_one (min_le_left _ _))⟩))) :=
    fun b a c ↦ continuous_doublePuncturedTorusMk.comp <|
      continuous_inl.comp <| continuous_const.prodMk <| Continuous.subtype_mk
        ((Circle.exp.continuous.comp (continuous_const.add (continuous_const.mul
          (continuous_const.max (continuous_const.min
            (continuous_const.add (continuous_const.mul continuous_subtype_val))))))).prodMk
          continuous_const) _
  have hmk_inr : ∀ z : Circle, ∀ a c : ℝ, Continuous (fun u : I ↦ doublePuncturedTorusMk
      (Sum.inr (z, ⟨min 1 (max 0 (a + c * (u : ℝ))),
        ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩⟩))) :=
    fun z a c ↦ continuous_doublePuncturedTorusMk.comp <| continuous_inr.comp <|
      continuous_const.prodMk <| Continuous.subtype_mk
        (continuous_const.min (continuous_const.max
          (continuous_const.add (continuous_const.mul continuous_subtype_val)))) _
  refine continuous_of_piecewise4 ?_ ?_ ?_ ?_
  · exact (hmk_inl false 0 2).continuousOn.congr fun u hu ↦ by
      rw [crossPathFun_sec1 hu]
      have harg : (⟨2 * (u : ℝ), by linarith [u.2.1],
          by linarith [show (u : ℝ) ≤ 1 / 2 from hu]⟩ : I) =
          ⟨max 0 (min 1 (0 + 2 * (u : ℝ))), le_max_left _ _,
            max_le zero_le_one (min_le_left _ _)⟩ := Subtype.ext (by
        dsimp only
        rw [zero_add, min_eq_right (by linarith [show (u : ℝ) ≤ 1 / 2 from hu]),
          max_eq_right (by linarith [u.2.1])])
      exact congrArg (fun t : I ↦ doublePuncturedTorusMk (Sum.inl (false,
        ⟨crossArc (t : ℝ), crossArc_mem_puncturedTorusSet t.2.1 t.2.2⟩))) harg
  · exact (hmk_inr (-1) (-4) 8).continuousOn.congr fun u hu ↦ by
      have hu1 : 1 / 2 ≤ (u : ℝ) := hu.1; have hu2 : (u : ℝ) ≤ 5 / 8 := hu.2
      by_cases h12 : (u : ℝ) ≤ 1 / 2
      · have heq : (u : ℝ) = 1 / 2 := le_antisymm h12 hu1
        rw [crossPathFun_sec1 h12]; apply doublePuncturedTorusCoordMap_injective
        rw [doublePuncturedTorusCoordMap_mk_inl_false, doublePuncturedTorusCoordMap_mk_inr]
        have hbd := mem_puncturedTorusBoundary_iff.mp (seamParamMap_mem_boundary (-1))
        simp only [heq, mul_one_div, div_self (by norm_num : (2 : ℝ) ≠ 0), crossArc_one, hbd,
          sub_self, sub_zero]
        exact Prod.ext rfl (by norm_num [min_eq_right, max_eq_right])
      · rw [crossPathFun_sec2 (not_le.mp h12) hu2]
        exact congrArg (fun s : I ↦ doublePuncturedTorusMk (Sum.inr ((-1 : Circle), s)))
          (Subtype.ext (by
            dsimp only
            rw [show (-4 : ℝ) + 8 * (u : ℝ) = 8 * (u : ℝ) - 4 by ring,
              max_eq_right (by linarith), min_eq_right (by linarith)]))
  · exact (hmk_inl true (7 / 2) (-4)).continuousOn.congr fun u hu ↦ by
      have hu1 : 5 / 8 ≤ (u : ℝ) := hu.1; have hu2 : (u : ℝ) ≤ 7 / 8 := hu.2
      by_cases h58 : (u : ℝ) ≤ 5 / 8
      · have heq : (u : ℝ) = 5 / 8 := le_antisymm h58 hu1
        rw [crossPathFun_sec2 (by linarith) h58]; apply doublePuncturedTorusCoordMap_injective
        rw [doublePuncturedTorusCoordMap_mk_inr, doublePuncturedTorusCoordMap_mk_inl_true]
        have hbd := mem_puncturedTorusBoundary_iff.mp (seamParamMap_mem_boundary (-1))
        simp only [heq, show 8 * (5 / 8 : ℝ) - 4 = 1 by norm_num,
          show (7 / 2 + (-4) * (5 / 8) : ℝ) = 1 by norm_num, min_self, max_eq_right zero_le_one,
          crossArc_one, hbd, sub_self, add_zero]; norm_num
      · rw [crossPathFun_sec3 (not_le.mp h58) hu2]
        have harg : (⟨7 / 2 - 4 * (u : ℝ), by linarith, by linarith⟩ : I) =
            ⟨max 0 (min 1 (7 / 2 + (-4) * (u : ℝ))), le_max_left _ _,
              max_le zero_le_one (min_le_left _ _)⟩ := Subtype.ext (by
          dsimp only
          rw [show 7 / 2 + (-4) * (u : ℝ) = 7 / 2 - 4 * (u : ℝ) by ring,
            min_eq_right (by linarith), max_eq_right (by linarith)])
        exact congrArg (fun t : I ↦ doublePuncturedTorusMk (Sum.inl (true,
          ⟨crossArc (t : ℝ), crossArc_mem_puncturedTorusSet t.2.1 t.2.2⟩))) harg
  · exact (hmk_inr 1 8 (-8)).continuousOn.congr fun u hu ↦ by
      have hu1 : 7 / 8 ≤ (u : ℝ) := hu
      by_cases h78 : (u : ℝ) ≤ 7 / 8
      · have heq : (u : ℝ) = 7 / 8 := le_antisymm h78 hu1
        rw [crossPathFun_sec3 (by linarith) h78]; apply doublePuncturedTorusCoordMap_injective
        rw [doublePuncturedTorusCoordMap_mk_inl_true, doublePuncturedTorusCoordMap_mk_inr]
        have hbd := mem_puncturedTorusBoundary_iff.mp (seamParamMap_mem_boundary 1)
        simp only [heq, show (7 / 2 - 4 * (7 / 8) : ℝ) = 0 by norm_num, crossArc_zero,
          hbd, sub_self, add_zero, show (8 + (-8) * (7 / 8) : ℝ) = 1 by norm_num,
          min_eq_right le_rfl, max_eq_right zero_le_one]; norm_num
      · rw [crossPathFun_sec4 (not_le.mp h78)]
        exact congrArg (fun s : I ↦ doublePuncturedTorusMk (Sum.inr ((1 : Circle), s)))
          (Subtype.ext (by
            dsimp only
            rw [show (8 : ℝ) + (-8) * (u : ℝ) = 8 - 8 * (u : ℝ) by ring,
              max_eq_right (by linarith [u.2.2]), min_eq_right (by linarith)]))

/-- Explicit closed loop in `DoublePuncturedTorus` crossing `doublePuncturedTorusSeam` in `2`
minimal-position points while sweeping circle-projection degree `0`. -/
@[expose] def doublePuncturedTorusCrossPath :
    Path (doublePuncturedTorusMk (Sum.inr ((1 : Circle), (0 : I))))
      (doublePuncturedTorusMk (Sum.inr ((1 : Circle), (0 : I)))) where
  toFun := crossPathFun
  continuous_toFun := continuous_crossPathFun
  source' := by
    apply doublePuncturedTorusCoordMap_injective
    rw [crossPathFun_sec1 (by norm_num : ((0 : I) : ℝ) ≤ 1 / 2)]
    rw [doublePuncturedTorusCoordMap_mk_inl_false, doublePuncturedTorusCoordMap_mk_inr]
    have hbd := mem_puncturedTorusBoundary_iff.mp (seamParamMap_mem_boundary 1)
    apply Prod.ext
    · simp only [Set.Icc.coe_zero, mul_zero, crossArc_zero]
    · simp only [Set.Icc.coe_zero, mul_zero, crossArc_zero, hbd]; norm_num
  target' := by
    apply doublePuncturedTorusCoordMap_injective
    rw [crossPathFun_sec4 (by norm_num : (7 / 8 : ℝ) < ((1 : I) : ℝ))]
    simp

/-- Explicit minimal-position crossing curve on `DoublePuncturedTorus` meeting
`doublePuncturedTorusSeam` in `2` irreducible essential intersection points. -/
@[expose] def doublePuncturedTorusCrossCurve : Set DoublePuncturedTorus :=
  Set.range doublePuncturedTorusCrossPath.toCircle

/-- Definitional unfolding of `doublePuncturedTorusCrossCurve`. -/
theorem doublePuncturedTorusCrossCurve_def :
    doublePuncturedTorusCrossCurve = Set.range doublePuncturedTorusCrossPath.toCircle := rfl

private def crossCircleProj (flip : Bool) (x : DoublePuncturedTorus) : Circle :=
  let p := doublePuncturedTorusCoordMap x
  if (if flip then -p.2 else p.2) ≤ 0 then p.1.1 else circleHalf (2 * (p.1.1 : ℂ).im)

private lemma crossCircleProj_mk_inr (flip : Bool) (z : Circle) (s : I) :
    crossCircleProj flip (doublePuncturedTorusMk (Sum.inr (z, s))) = circleHalf (z : ℂ).re := by
  have hz : |(z : ℂ).re| ≤ 1 := (Complex.abs_re_le_norm (z : ℂ)).trans_eq (Circle.norm_coe z)
  dsimp only [crossCircleProj]; rw [doublePuncturedTorusCoordMap_mk_inr, seamParamMap_apply]
  dsimp only
  by_cases hcond : (if flip then -(2 * (s : ℝ) - 1) else 2 * (s : ℝ) - 1) ≤ 0
  · rw [ite_eq_left hcond]
  · rw [ite_eq_right hcond, circleHalf_im_of_abs_le_one hz, mul_div_cancel₀ _ two_ne_zero]

private lemma eq_seam_of_coord_snd_eq_zero {x : DoublePuncturedTorus}
    (hz : (doublePuncturedTorusCoordMap x).2 = 0) :
    ∃ z : Circle, x = doublePuncturedTorusMk (Sum.inr (z, ⟨1 / 2, by norm_num, by norm_num⟩)) := by
  obtain ⟨u, hu⟩ := doublePuncturedTorusMk_surjective x
  have h0 : (doublePuncturedTorusCoordMap (doublePuncturedTorusMk u)).2 = 0 := hu ▸ hz
  rcases u with ⟨b, p⟩ | ⟨z, s⟩
  · have hp := p.2; rw [mem_puncturedTorusSet_iff] at hp
    cases b
    · rw [doublePuncturedTorusCoordMap_mk_inl_false] at h0; dsimp only at h0; linarith
    · rw [doublePuncturedTorusCoordMap_mk_inl_true] at h0; dsimp only at h0; linarith
  · have hs : s = ⟨1 / 2, by norm_num, by norm_num⟩ := Subtype.ext (by
      rw [doublePuncturedTorusCoordMap_mk_inr] at h0; dsimp only at h0; linarith)
    exact ⟨z, by rw [← hu, hs]⟩

private lemma continuous_crossCircleProj (flip : Bool) : Continuous (crossCircleProj flip) := by
  let S₁ : Set DoublePuncturedTorus := {x | (if flip then -(doublePuncturedTorusCoordMap x).2
    else (doublePuncturedTorusCoordMap x).2) ≤ 0}
  let S₂ : Set DoublePuncturedTorus := {x | 0 ≤ (if flip then -(doublePuncturedTorusCoordMap x).2
    else (doublePuncturedTorusCoordMap x).2)}
  have hS₁ : IsClosed S₁ := isClosed_le
    (by cases flip <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> fun_prop) continuous_const
  have hS₂ : IsClosed S₂ := isClosed_le continuous_const
    (by cases flip <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> fun_prop)
  let chFun : ℝ → ℂ := fun t ↦
    (Real.sqrt (1 - (max (-1 / 2) (min (1 / 2) (t / 2))) ^ 2) : ℂ) +
      Complex.I * ((max (-1 / 2) (min (1 / 2) (t / 2)) : ℝ) : ℂ)
  have hchFun : Continuous chFun := by fun_prop
  have hch : Continuous circleHalf := by
    change Continuous fun t ↦ (⟨chFun t, (circleHalf t).2⟩ : Circle)
    exact hchFun.subtype_mk (fun t ↦ (circleHalf t).2)
  have h1 : ContinuousOn (crossCircleProj flip) S₁ :=
    (continuous_fst.comp (continuous_fst.comp
      doublePuncturedTorusCoordMap.continuous)).continuousOn.congr fun x hx ↦ by
        dsimp only [crossCircleProj]
        exact ite_eq_left_iff.mpr fun h ↦ absurd (show x ∈ S₁ from hx) h
  have h2 : ContinuousOn (crossCircleProj flip) S₂ :=
    ((hch.comp (continuous_const.mul (Complex.continuous_im.comp (continuous_subtype_val.comp
      (continuous_fst.comp (continuous_fst.comp
        doublePuncturedTorusCoordMap.continuous)))))) : Continuous fun x ↦
      circleHalf (2 * ((doublePuncturedTorusCoordMap x).1.1 : ℂ).im)).continuousOn.congr
      fun x hx ↦ by
        dsimp only [crossCircleProj]
        by_cases hcond_le : (if flip then -(doublePuncturedTorusCoordMap x).2
          else (doublePuncturedTorusCoordMap x).2) ≤ 0
        · rw [ite_eq_left_iff.mpr fun h ↦ absurd hcond_le h]
          have hcond : (if flip then -(doublePuncturedTorusCoordMap x).2
              else (doublePuncturedTorusCoordMap x).2) = 0 :=
            le_antisymm hcond_le (show x ∈ S₂ from hx)
          have hz : (doublePuncturedTorusCoordMap x).2 = 0 := by
            cases flip <;> simp only [Bool.false_eq_true, ↓reduceIte] at hcond <;> linarith
          obtain ⟨z, hz_eq⟩ := eq_seam_of_coord_snd_eq_zero hz
          have hp11 : (doublePuncturedTorusCoordMap x).1.1 = circleHalf (z : ℂ).re := by
            rw [hz_eq, doublePuncturedTorusCoordMap_mk_inr, seamParamMap_apply]
          have hr := (Complex.abs_re_le_norm (z : ℂ)).trans_eq (Circle.norm_coe z)
          change (doublePuncturedTorusCoordMap x).1.1 =
            circleHalf (2 * ((doublePuncturedTorusCoordMap x).1.1 : ℂ).im)
          rw [hp11, circleHalf_im_of_abs_le_one hr, mul_div_cancel₀ _ two_ne_zero]
        · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hcond_le]; rfl
  have hcov : S₁ ∪ S₂ = Set.univ := by
    ext x; simp only [S₁, S₂, Set.mem_union, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    exact le_total _ 0
  exact continuousOn_univ.mp (hcov ▸ h1.union_of_isClosed h2 hS₁ hS₂)

private lemma circleHalf_two_mul_sin (φ : ℝ) :
    circleHalf (2 * (Circle.exp φ : ℂ).im) =
      Circle.exp (Real.arcsin (max (-1 / 2) (min (1 / 2) (Real.sin φ)))) := by
  let y : ℝ := max (-1 / 2) (min (1 / 2) (Real.sin φ))
  have hy1 : -1 / 2 ≤ y := le_max_left _ _
  have hy2 : y ≤ 1 / 2 := max_le (by norm_num) (min_le_left _ _)
  have him : (Circle.exp φ : ℂ).im = Real.sin φ := by
    rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_im]
  apply Circle.coe_injective; apply Complex.ext
  · rw [him, Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Real.cos_arcsin, circleHalf_re]
    rw [show (2 * Real.sin φ) / 2 = Real.sin φ by ring]
  · rw [him, Circle.coe_exp, Complex.exp_ofReal_mul_I_im,
      Real.sin_arcsin (le_trans (by norm_num) hy1) (hy2.trans (by norm_num)), circleHalf_im]
    rw [show (2 * Real.sin φ) / 2 = Real.sin φ by ring]

private lemma crossPath_inj_rel : ∀ s t : I,
    doublePuncturedTorusCrossPath s = doublePuncturedTorusCrossPath t →
    s = t ∨ (s = 0 ∧ t = 1) ∨ (s = 1 ∧ t = 0) := by
  intro s t hst
  have hcoord := congrArg doublePuncturedTorusCoordMap hst
  have hlt_neg1 : ∀ u : I, 0 < (u : ℝ) → (u : ℝ) < 1 / 2 →
      (doublePuncturedTorusCoordMap (doublePuncturedTorusCrossPath u)).2 < -1 := fun u hu0 hu1 ↦ by
    change (doublePuncturedTorusCoordMap (crossPathFun u)).2 < -1
    rw [crossPathFun_sec1 hu1.le, doublePuncturedTorusCoordMap_mk_inl_false]
    have := crossArc_radial_gt (by linarith : 0 < 2 * (u : ℝ)) (by linarith : 2 * (u : ℝ) < 1)
    nlinarith [sq_nonneg (circleRadial (crossArc (2 * (u : ℝ))).2)]
  have hgt_one : ∀ u : I, 5 / 8 < (u : ℝ) → (u : ℝ) < 7 / 8 →
      1 < (doublePuncturedTorusCoordMap (doublePuncturedTorusCrossPath u)).2 := fun u hu0 hu1 ↦ by
    change 1 < (doublePuncturedTorusCoordMap (crossPathFun u)).2
    rw [crossPathFun_sec3 hu0 hu1.le, doublePuncturedTorusCoordMap_mk_inl_true]
    have := crossArc_radial_gt (by linarith : 0 < 7 / 2 - 4 * (u : ℝ))
      (by linarith : 7 / 2 - 4 * (u : ℝ) < 1)
    nlinarith [sq_nonneg (circleRadial (crossArc (7 / 2 - 4 * (u : ℝ))).2)]
  have hexp_arc_inj : ∀ a b : ℝ, 0 ≤ a → a ≤ 1 → 0 ≤ b → b ≤ 1 →
      Circle.exp (π / 6 + (5 * π / 3) * a) = Circle.exp (π / 6 + (5 * π / 3) * b) → a = b :=
    fun a b ha0 ha1 hb0 hb1 heq ↦ by
      obtain ⟨m, hm⟩ := Circle.exp_eq_exp.mp heq; have hpi : 0 < π := Real.pi_pos
      have hm0 : m = 0 := by
        have h1 : (-1 : ℤ) < m := by exact_mod_cast (by nlinarith : (-1 : ℝ) < m)
        have h2 : m < (1 : ℤ) := by exact_mod_cast (by nlinarith : (m : ℝ) < 1)
        omega
      rw [hm0, Int.cast_zero, zero_mul, add_zero] at hm
      linarith [(mul_eq_zero.mp (by linarith : (5 * π / 3) * (a - b) = 0)).resolve_left
        (by positivity)]
  have heval_2 : ∀ u : I, 1 / 2 < (u : ℝ) → (u : ℝ) ≤ 5 / 8 →
      doublePuncturedTorusCoordMap (doublePuncturedTorusCrossPath u) =
        (seamParamMap (-1), 2 * (8 * (u : ℝ) - 4) - 1) := fun u hu1 hu2 ↦ by
    change doublePuncturedTorusCoordMap (crossPathFun u) = _
    rw [crossPathFun_sec2 hu1 hu2, doublePuncturedTorusCoordMap_mk_inr]
  have heval_4 : ∀ u : I, 7 / 8 < (u : ℝ) →
      doublePuncturedTorusCoordMap (doublePuncturedTorusCrossPath u) =
        (seamParamMap 1, 2 * (8 - 8 * (u : ℝ)) - 1) := fun u hu1 ↦ by
    change doublePuncturedTorusCoordMap (crossPathFun u) = _
    rw [crossPathFun_sec4 hu1, doublePuncturedTorusCoordMap_mk_inr]
  have heval_bnd : ∀ u : I, (u : ℝ) = 0 ∨ (u : ℝ) = 1 / 2 ∨ (u : ℝ) = 5 / 8 ∨
      (u : ℝ) = 7 / 8 ∨ (u : ℝ) = 1 →
      (doublePuncturedTorusCoordMap (doublePuncturedTorusCrossPath u) = (seamParamMap 1, -1) ∧
        ((u : ℝ) = 0 ∨ (u : ℝ) = 1)) ∨
      (doublePuncturedTorusCoordMap (doublePuncturedTorusCrossPath u) = (seamParamMap (-1), -1) ∧
        (u : ℝ) = 1 / 2) ∨
      (doublePuncturedTorusCoordMap (doublePuncturedTorusCrossPath u) = (seamParamMap (-1), 1) ∧
        (u : ℝ) = 5 / 8) ∨
      (doublePuncturedTorusCoordMap (doublePuncturedTorusCrossPath u) = (seamParamMap 1, 1) ∧
        (u : ℝ) = 7 / 8) := fun u hu ↦ by
    rcases hu with h0 | h12 | h58 | h78 | h1
    · left; refine ⟨?_, Or.inl h0⟩
      change doublePuncturedTorusCoordMap (crossPathFun u) = _
      rw [crossPathFun_sec1 (by linarith), doublePuncturedTorusCoordMap_mk_inl_false]
      have hbd := (mem_puncturedTorusBoundary_iff).mp (seamParamMap_mem_boundary 1)
      simp only [h0, mul_zero, crossArc_zero, hbd, sub_self, sub_zero]
    · right; left; refine ⟨?_, h12⟩
      change doublePuncturedTorusCoordMap (crossPathFun u) = _
      rw [crossPathFun_sec1 h12.le, doublePuncturedTorusCoordMap_mk_inl_false]
      have hbd := (mem_puncturedTorusBoundary_iff).mp (seamParamMap_mem_boundary (-1))
      simp only [h12, mul_one_div, div_self (by norm_num : (2 : ℝ) ≠ 0), crossArc_one, hbd,
        sub_self, sub_zero]
    · right; right; left; refine ⟨?_, h58⟩
      rw [heval_2 u (by linarith) h58.le]; norm_num [h58]
    · right; right; right; refine ⟨?_, h78⟩
      change doublePuncturedTorusCoordMap (crossPathFun u) = _
      rw [crossPathFun_sec3 (by linarith) h78.le, doublePuncturedTorusCoordMap_mk_inl_true]
      have hbd := (mem_puncturedTorusBoundary_iff).mp (seamParamMap_mem_boundary 1)
      simp only [h78, show (7 / 2 - 4 * (7 / 8) : ℝ) = 0 by norm_num, crossArc_zero, hbd,
        sub_self, add_zero]
    · left; refine ⟨?_, Or.inr h1⟩
      rw [heval_4 u (by linarith)]; norm_num [h1]
  have hdisj_seam : seamParamMap 1 ≠ seamParamMap (-1) := fun h ↦
    Circle.neg_ne_self (1 : Circle) (seamParamMap_injective h).symm
  have hmid2_range : ∀ u : I, 1 / 2 < (u : ℝ) → (u : ℝ) < 5 / 8 →
      -1 < (doublePuncturedTorusCoordMap (doublePuncturedTorusCrossPath u)).2 ∧
        (doublePuncturedTorusCoordMap (doublePuncturedTorusCrossPath u)).2 < 1 :=
    fun u hu1 hu2 ↦ by rw [heval_2 u hu1 hu2.le]; constructor <;> linarith
  have hmid4_range : ∀ u : I, 7 / 8 < (u : ℝ) → (u : ℝ) < 1 →
      -1 < (doublePuncturedTorusCoordMap (doublePuncturedTorusCrossPath u)).2 ∧
        (doublePuncturedTorusCoordMap (doublePuncturedTorusCrossPath u)).2 < 1 :=
    fun u hu1 hu2 ↦ by rw [heval_4 u hu1]; constructor <;> linarith
  have hpart : ∀ u : I, (0 < (u : ℝ) ∧ (u : ℝ) < 1 / 2) ∨
      (1 / 2 < (u : ℝ) ∧ (u : ℝ) < 5 / 8) ∨ (5 / 8 < (u : ℝ) ∧ (u : ℝ) < 7 / 8) ∨
      (7 / 8 < (u : ℝ) ∧ (u : ℝ) < 1) ∨
      ((u : ℝ) = 0 ∨ (u : ℝ) = 1 / 2 ∨ (u : ℝ) = 5 / 8 ∨ (u : ℝ) = 7 / 8 ∨ (u : ℝ) = 1) := by
    intro u
    rcases lt_trichotomy (u : ℝ) 0 with h | h | h
    · exfalso; linarith [u.2.1]
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
    · rcases lt_trichotomy (u : ℝ) (1 / 2) with h1 | h1 | h1
      · exact Or.inl ⟨h, h1⟩
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h1)))))
      · rcases lt_trichotomy (u : ℝ) (5 / 8) with h2 | h2 | h2
        · exact Or.inr (Or.inl ⟨h1, h2⟩)
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h2))))))
        · rcases lt_trichotomy (u : ℝ) (7 / 8) with h3 | h3 | h3
          · exact Or.inr (Or.inr (Or.inl ⟨h2, h3⟩))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h3)))))))
          · rcases lt_trichotomy (u : ℝ) 1 with h4 | h4 | h4
            · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h3, h4⟩)))
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h4)))))))
            · exfalso; linarith [u.2.2]
  have hbnd_snd : ∀ u : I, ((u : ℝ) = 0 ∨ (u : ℝ) = 1 / 2 ∨ (u : ℝ) = 5 / 8 ∨
      (u : ℝ) = 7 / 8 ∨ (u : ℝ) = 1) →
      (doublePuncturedTorusCoordMap (doublePuncturedTorusCrossPath u)).2 = -1 ∨
        (doublePuncturedTorusCoordMap (doublePuncturedTorusCrossPath u)).2 = 1 := fun u hu ↦ by
    rcases heval_bnd u hu with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> simp [h]
  rcases hpart s with ⟨hs0, hs1⟩ | ⟨hs0, hs1⟩ | ⟨hs0, hs1⟩ | ⟨hs0, hs1⟩ | hsb <;>
    rcases hpart t with ⟨ht0, ht1⟩ | ⟨ht0, ht1⟩ | ⟨ht0, ht1⟩ | ⟨ht0, ht1⟩ | htb
  · left; apply Subtype.ext
    have hs_eval : (doublePuncturedTorusCoordMap (doublePuncturedTorusCrossPath s)).1.1 =
        Circle.exp (π / 6 + (5 * π / 3) * (2 * (s : ℝ))) := by
      change (doublePuncturedTorusCoordMap (crossPathFun s)).1.1 = _
      rw [crossPathFun_sec1 hs1.le, doublePuncturedTorusCoordMap_mk_inl_false]; rfl
    have ht_eval : (doublePuncturedTorusCoordMap (doublePuncturedTorusCrossPath t)).1.1 =
        Circle.exp (π / 6 + (5 * π / 3) * (2 * (t : ℝ))) := by
      change (doublePuncturedTorusCoordMap (crossPathFun t)).1.1 = _
      rw [crossPathFun_sec1 ht1.le, doublePuncturedTorusCoordMap_mk_inl_false]; rfl
    have heq := congrArg (fun p ↦ p.1.1) hcoord
    rw [hs_eval, ht_eval] at heq
    linarith [hexp_arc_inj (2 * (s : ℝ)) (2 * (t : ℝ)) (by linarith) (by linarith)
      (by linarith) (by linarith) heq]
  · exfalso; linarith [hlt_neg1 s hs0 hs1, (hmid2_range t ht0 ht1).1, congrArg Prod.snd hcoord]
  · exfalso; linarith [hlt_neg1 s hs0 hs1, hgt_one t ht0 ht1, congrArg Prod.snd hcoord]
  · exfalso; linarith [hlt_neg1 s hs0 hs1, (hmid4_range t ht0 ht1).1, congrArg Prod.snd hcoord]
  · exfalso; rcases hbnd_snd t htb with h | h <;>
      linarith [hlt_neg1 s hs0 hs1, congrArg Prod.snd hcoord]
  · exfalso; linarith [hlt_neg1 t ht0 ht1, (hmid2_range s hs0 hs1).1, congrArg Prod.snd hcoord]
  · left; apply Subtype.ext
    have h2 := congrArg Prod.snd hcoord
    rw [heval_2 s hs0 hs1.le, heval_2 t ht0 ht1.le] at h2; linarith
  · exfalso; linarith [(hmid2_range s hs0 hs1).2, hgt_one t ht0 ht1, congrArg Prod.snd hcoord]
  · exfalso
    have h1 := congrArg Prod.fst hcoord
    rw [heval_2 s hs0 hs1.le, heval_4 t ht0] at h1; exact hdisj_seam h1.symm
  · exfalso; rcases hbnd_snd t htb with h | h <;>
      linarith [(hmid2_range s hs0 hs1).1, (hmid2_range s hs0 hs1).2, congrArg Prod.snd hcoord]
  · exfalso; linarith [hlt_neg1 t ht0 ht1, hgt_one s hs0 hs1, congrArg Prod.snd hcoord]
  · exfalso; linarith [(hmid2_range t ht0 ht1).2, hgt_one s hs0 hs1, congrArg Prod.snd hcoord]
  · left; apply Subtype.ext
    have hs_eval : (doublePuncturedTorusCoordMap (doublePuncturedTorusCrossPath s)).1.1 =
        Circle.exp (π / 6 + (5 * π / 3) * (7 / 2 - 4 * (s : ℝ))) := by
      change (doublePuncturedTorusCoordMap (crossPathFun s)).1.1 = _
      rw [crossPathFun_sec3 hs0 hs1.le, doublePuncturedTorusCoordMap_mk_inl_true]; rfl
    have ht_eval : (doublePuncturedTorusCoordMap (doublePuncturedTorusCrossPath t)).1.1 =
        Circle.exp (π / 6 + (5 * π / 3) * (7 / 2 - 4 * (t : ℝ))) := by
      change (doublePuncturedTorusCoordMap (crossPathFun t)).1.1 = _
      rw [crossPathFun_sec3 ht0 ht1.le, doublePuncturedTorusCoordMap_mk_inl_true]; rfl
    have heq := congrArg (fun p ↦ p.1.1) hcoord
    rw [hs_eval, ht_eval] at heq
    linarith [hexp_arc_inj (7 / 2 - 4 * (s : ℝ)) (7 / 2 - 4 * (t : ℝ)) (by linarith) (by linarith)
      (by linarith) (by linarith) heq]
  · exfalso; linarith [hgt_one s hs0 hs1, (hmid4_range t ht0 ht1).2, congrArg Prod.snd hcoord]
  · exfalso; rcases hbnd_snd t htb with h | h <;>
      linarith [hgt_one s hs0 hs1, congrArg Prod.snd hcoord]
  · exfalso; linarith [hlt_neg1 t ht0 ht1, (hmid4_range s hs0 hs1).1, congrArg Prod.snd hcoord]
  · exfalso
    have h1 := congrArg Prod.fst hcoord
    rw [heval_4 s hs0, heval_2 t ht0 ht1.le] at h1; exact hdisj_seam h1
  · exfalso; linarith [(hmid4_range s hs0 hs1).2, hgt_one t ht0 ht1, congrArg Prod.snd hcoord]
  · left; apply Subtype.ext
    have h2 := congrArg Prod.snd hcoord
    rw [heval_4 s hs0, heval_4 t ht0] at h2; linarith
  · exfalso; rcases hbnd_snd t htb with h | h <;>
      linarith [(hmid4_range s hs0 hs1).1, (hmid4_range s hs0 hs1).2, congrArg Prod.snd hcoord]
  · exfalso; rcases hbnd_snd s hsb with h | h <;>
      linarith [hlt_neg1 t ht0 ht1, congrArg Prod.snd hcoord]
  · exfalso; rcases hbnd_snd s hsb with h | h <;>
      linarith [(hmid2_range t ht0 ht1).1, (hmid2_range t ht0 ht1).2, congrArg Prod.snd hcoord]
  · exfalso; rcases hbnd_snd s hsb with h | h <;>
      linarith [hgt_one t ht0 ht1, congrArg Prod.snd hcoord]
  · exfalso; rcases hbnd_snd s hsb with h | h <;>
      linarith [(hmid4_range t ht0 ht1).1, (hmid4_range t ht0 ht1).2, congrArg Prod.snd hcoord]
  · rcases heval_bnd s hsb with ⟨hsa, hs01⟩ | ⟨hsa, hs12⟩ | ⟨hsa, hs58⟩ | ⟨hsa, hs78⟩ <;>
      rcases heval_bnd t htb with ⟨hta, ht01⟩ | ⟨hta, ht12⟩ | ⟨hta, ht58⟩ | ⟨hta, ht78⟩ <;>
      (try (exfalso; rw [hsa, hta] at hcoord; first
        | exact hdisj_seam (congrArg Prod.fst hcoord)
        | exact hdisj_seam (congrArg Prod.fst hcoord).symm
        | linarith [congrArg Prod.snd hcoord]))
    · rcases hs01 with hs0 | hs1 <;> rcases ht01 with ht0 | ht1
      · left; exact Subtype.ext (hs0.trans ht0.symm)
      · right; left; exact ⟨Subtype.ext hs0, Subtype.ext ht1⟩
      · right; right; exact ⟨Subtype.ext hs1, Subtype.ext ht0⟩
      · left; exact Subtype.ext (hs1.trans ht1.symm)
    · left; exact Subtype.ext (hs12.trans ht12.symm)
    · left; exact Subtype.ext (hs58.trans ht58.symm)
    · left; exact Subtype.ext (hs78.trans ht78.symm)

private lemma continuous_piecewise4 {f : I → ℝ} {g₁ g₂ g₃ g₄ : I → ℝ}
    (hg₁ : ContinuousOn g₁ {u | (u : ℝ) ≤ 1 / 2})
    (hg₂ : ContinuousOn g₂ {u | 1 / 2 ≤ (u : ℝ) ∧ (u : ℝ) ≤ 5 / 8})
    (hg₃ : ContinuousOn g₃ {u | 5 / 8 ≤ (u : ℝ) ∧ (u : ℝ) ≤ 7 / 8})
    (hg₄ : ContinuousOn g₄ {u | 7 / 8 ≤ (u : ℝ)})
    (hf : ∀ u : I, f u = if (u : ℝ) ≤ 1 / 2 then g₁ u else if (u : ℝ) ≤ 5 / 8 then g₂ u
      else if (u : ℝ) ≤ 7 / 8 then g₃ u else g₄ u)
    (heq12 : ∀ u : I, (u : ℝ) = 1 / 2 → g₁ u = g₂ u)
    (heq23 : ∀ u : I, (u : ℝ) = 5 / 8 → g₂ u = g₃ u)
    (heq34 : ∀ u : I, (u : ℝ) = 7 / 8 → g₃ u = g₄ u) : Continuous f := by
  refine continuous_of_piecewise4 ?_ ?_ ?_ ?_
  · exact hg₁.congr fun u hu ↦ by
      rw [hf u, ite_eq_left_iff.mpr fun h ↦ absurd (show (u : ℝ) ≤ 1 / 2 from hu) h]
  · exact hg₂.congr fun u hu ↦ by
      rw [hf u]
      by_cases h12 : (u : ℝ) ≤ 1 / 2
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd h12 h]
        exact heq12 u (le_antisymm h12 hu.1)
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h h12,
          ite_eq_left_iff.mpr fun h ↦ absurd (show (u : ℝ) ≤ 5 / 8 from hu.2) h]
  · exact hg₃.congr fun u hu ↦ by
      rw [hf u]
      rw [ite_eq_right_iff.mpr fun h ↦ absurd (show (u : ℝ) ≤ 1 / 2 from h) (by linarith [hu.1])]
      by_cases h58 : (u : ℝ) ≤ 5 / 8
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd h58 h]
        exact heq23 u (le_antisymm h58 hu.1)
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h h58,
          ite_eq_left_iff.mpr fun h ↦ absurd (show (u : ℝ) ≤ 7 / 8 from hu.2) h]
  · exact hg₄.congr fun u hu ↦ by
      rw [hf u]
      rw [ite_eq_right_iff.mpr fun h ↦ absurd (show (u : ℝ) ≤ 1 / 2 from h)
          (by linarith [show 7 / 8 ≤ (u : ℝ) from hu]),
        ite_eq_right_iff.mpr fun h ↦ absurd (show (u : ℝ) ≤ 5 / 8 from h)
          (by linarith [show 7 / 8 ≤ (u : ℝ) from hu])]
      by_cases h78 : (u : ℝ) ≤ 7 / 8
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd h78 h]
        exact heq34 u (le_antisymm h78 hu)
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h h78]

private lemma circleHalf_one : circleHalf ((1 : Circle) : ℂ).re = Circle.exp (π / 6) := by
  have hfst := (congrArg Prod.fst crossArc_zero).symm
  rwa [seamParamMap_apply, crossArc, mul_zero, add_zero] at hfst

private lemma circleHalf_neg_one :
    circleHalf ((-1 : Circle) : ℂ).re = Circle.exp (11 * π / 6) := by
  have hfst := (congrArg Prod.fst crossArc_one).symm
  rw [seamParamMap_apply, crossArc, mul_one] at hfst
  exact hfst.trans (congrArg Circle.exp (by ring))

/-- **Cancellation sharpness counterexample #2 (minimal-position cancellation on
`DoublePuncturedTorus`)**: `doublePuncturedTorusSeam` is essential with bicollar
`doublePuncturedTorusSeamBicollar`, `doublePuncturedTorusCrossCurve` is essential and meets
`doublePuncturedTorusSeam` in `2` irreducible points (`geomIntersectionNum = 2`), while
`doublePuncturedTorusSeamBicollar.circleProj` has degree `0 < 2` along
`doublePuncturedTorusCrossCurve`. -/
theorem doublePuncturedTorus_minimal_cancellation_witness :
    ∃ (h₁ : IsEssentialSimpleClosedCurve doublePuncturedTorusSeam)
      (h₂ : IsEssentialSimpleClosedCurve doublePuncturedTorusCrossCurve)
      (φ₂ : Circle ≃ₜ doublePuncturedTorusCrossCurve),
      (circleRestrict doublePuncturedTorusSeamBicollar.circleProj φ₂).circleDegree = 0 ∧
      (doublePuncturedTorusSeam ∩ doublePuncturedTorusCrossCurve).encard = 2 ∧
      geomIntersectionNum
        (EssentialCurveClass.mk doublePuncturedTorusSeam h₁)
        (EssentialCurveClass.mk doublePuncturedTorusCrossCurve h₂) = 2 := by
  have h₁ := isEssentialSimpleClosedCurve_doublePuncturedTorusSeam
  have hinj : Function.Injective doublePuncturedTorusCrossPath.toCircle := fun z₁ z₂ heq ↦ by
    obtain ⟨s, rfl⟩ := TauCeti.unitToCircle_surjective z₁
    obtain ⟨t, rfl⟩ := TauCeti.unitToCircle_surjective z₂
    rw [Path.toCircle_unitToCircle, Path.toCircle_unitToCircle] at heq
    rcases crossPath_inj_rel s t heq with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · simp
    · simp
  let emb : IsEmbedding doublePuncturedTorusCrossPath.toCircle :=
    (doublePuncturedTorusCrossPath.toCircle.continuous.isClosedEmbedding hinj).isEmbedding
  let φ₂ : Circle ≃ₜ doublePuncturedTorusCrossCurve :=
    show Circle ≃ₜ Set.range doublePuncturedTorusCrossPath.toCircle from emb.toHomeomorph
  have hφ₂_unit : ∀ u : I,
      (φ₂ (TauCeti.unitToCircle u) : DoublePuncturedTorus) = doublePuncturedTorusCrossPath u :=
    fun u ↦ by
      change doublePuncturedTorusCrossPath.toCircle (TauCeti.unitToCircle u) =
        doublePuncturedTorusCrossPath u
      exact Path.toCircle_unitToCircle _ u
  have hdeg_cross : ∀ flip : Bool,
      (circleRestrict ⟨crossCircleProj flip, continuous_crossCircleProj flip⟩ φ₂).circleDegree =
        if flip then -1 else 1 := fun flip ↦ by
    cases flip
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h Bool.false_ne_true, ContinuousMap.circleDegree_def]
      let g₁ (u : I) : ℝ := π / 6 + (10 * π / 3) * (u : ℝ)
      let g₂ (u : I) : ℝ := 11 * π / 6
      let g₃ (u : I) : ℝ :=
        2 * π + Real.arcsin (max (-1 / 2) (min (1 / 2)
          (Real.sin (π / 6 + (5 * π / 3) * (7 / 2 - 4 * (u : ℝ))))))
      let g₄ (u : I) : ℝ := 13 * π / 6
      let θ (u : I) : ℝ := if (u : ℝ) ≤ 1 / 2 then g₁ u else if (u : ℝ) ≤ 5 / 8 then g₂ u
        else if (u : ℝ) ≤ 7 / 8 then g₃ u else g₄ u
      have hcont : Continuous θ := by
        refine continuous_piecewise4 (by dsimp [g₁]; fun_prop) (by dsimp [g₂]; fun_prop)
          (by dsimp [g₃]; fun_prop) (by dsimp [g₄]; fun_prop) (fun _ ↦ rfl)
          (fun u hu ↦ by dsimp [g₁, g₂]; rw [hu]; ring)
          (fun u hu ↦ by
            dsimp [g₂, g₃]; rw [hu, show π / 6 + (5 * π / 3) * (7 / 2 - 4 * (5 / 8 : ℝ)) =
              2 * π - π / 6 by ring, Real.sin_two_pi_sub, Real.sin_pi_div_six,
              min_eq_right (by norm_num : -(1 / 2 : ℝ) ≤ 1 / 2),
              max_eq_right (by norm_num : (-1 / 2 : ℝ) ≤ -(1 / 2)),
              Real.arcsin_neg, arcsin_half_eq]; ring)
          (fun u hu ↦ by
            dsimp [g₃, g₄]; rw [hu, show π / 6 + (5 * π / 3) * (7 / 2 - 4 * (7 / 8 : ℝ)) =
              π / 6 by ring, Real.sin_pi_div_six,
              min_eq_right (le_refl (1 / 2 : ℝ)), max_eq_right (by norm_num : (-1 / 2 : ℝ) ≤ 1 / 2),
              arcsin_half_eq]; ring)
      refine Circle.degree_eq_of_sub_eq _ hcont (fun u ↦ ?_)
        (by dsimp only [θ, g₁, g₄]; norm_num; ring)
      change Circle.exp (θ u) = crossCircleProj false (φ₂ (Circle.expLoop u))
      have hexp_u : Circle.expLoop u = TauCeti.unitToCircle u := by
        rw [Circle.expLoop_apply, TauCeti.unitToCircle_apply]
      rw [hexp_u, hφ₂_unit u]
      change Circle.exp (θ u) = crossCircleProj false (crossPathFun u)
      dsimp only [θ]
      by_cases h12 : (u : ℝ) ≤ 1 / 2
      · rw [ite_eq_left h12, crossPathFun_sec1 h12]
        dsimp only [crossCircleProj]
        have hp2 : (doublePuncturedTorusCoordMap (doublePuncturedTorusMk (Sum.inl (false,
            ⟨crossArc (2 * (u : ℝ)), crossArc_mem_puncturedTorusSet (by linarith [u.2.1])
              (by linarith)⟩)))).2 ≤ 0 := by
          rw [doublePuncturedTorusCoordMap_mk_inl_false]; dsimp only
          linarith [sq_nonneg (circleRadial (crossArc (2 * (u : ℝ))).1),
            sq_nonneg (circleRadial (crossArc (2 * (u : ℝ))).2)]
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [ite_eq_left hp2, doublePuncturedTorusCoordMap_mk_inl_false]
        dsimp only [g₁, crossArc]; congr 1; ring
      · by_cases h58 : (u : ℝ) ≤ 5 / 8
        · rw [ite_eq_right h12, ite_eq_left h58, crossPathFun_sec2 (not_le.mp h12) h58,
            crossCircleProj_mk_inr, circleHalf_neg_one]
        · by_cases h78 : (u : ℝ) ≤ 7 / 8
          · rw [ite_eq_right h12, ite_eq_right h58, ite_eq_left h78,
              crossPathFun_sec3 (not_le.mp h58) h78]
            dsimp only [crossCircleProj]
            have hp2 : 0 < (doublePuncturedTorusCoordMap (doublePuncturedTorusMk (Sum.inl (true,
                ⟨crossArc (7 / 2 - 4 * (u : ℝ)), crossArc_mem_puncturedTorusSet (by linarith)
                  (by linarith)⟩)))).2 := by
              rw [doublePuncturedTorusCoordMap_mk_inl_true]; dsimp only
              nlinarith [crossArc_radial_ge (by linarith : 0 ≤ 7 / 2 - 4 * (u : ℝ))
                (by linarith : 7 / 2 - 4 * (u : ℝ) ≤ 1),
                sq_nonneg (circleRadial (crossArc (7 / 2 - 4 * (u : ℝ))).2)]
            simp only [Bool.false_eq_true, ↓reduceIte]
            rw [ite_eq_right (not_le.mpr hp2), doublePuncturedTorusCoordMap_mk_inl_true]
            dsimp only [g₃, crossArc]
            rw [add_comm (2 * π), Circle.exp_add, Circle.exp_two_pi, mul_one,
              ← circleHalf_two_mul_sin]
          · rw [ite_eq_right h12, ite_eq_right h58, ite_eq_right h78,
              crossPathFun_sec4 (not_le.mp h78), crossCircleProj_mk_inr, circleHalf_one]
            dsimp only [g₄]; exact Circle.exp_eq_exp.mpr ⟨1, by ring⟩
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h, ContinuousMap.circleDegree_def]
      let g₁ (u : I) : ℝ :=
        Real.arcsin (max (-1 / 2) (min (1 / 2) (Real.sin (π / 6 + (10 * π / 3) * (u : ℝ)))))
      let g₂ (u : I) : ℝ := -π / 6
      let g₃ (u : I) : ℝ := π / 6 + (5 * π / 3) * (7 / 2 - 4 * (u : ℝ)) - 2 * π
      let g₄ (u : I) : ℝ := -11 * π / 6
      let θ (u : I) : ℝ := if (u : ℝ) ≤ 1 / 2 then g₁ u else if (u : ℝ) ≤ 5 / 8 then g₂ u
        else if (u : ℝ) ≤ 7 / 8 then g₃ u else g₄ u
      have hcont : Continuous θ := by
        refine continuous_piecewise4 (by dsimp [g₁]; fun_prop) (by dsimp [g₂]; fun_prop)
          (by dsimp [g₃]; fun_prop) (by dsimp [g₄]; fun_prop) (fun _ ↦ rfl)
          (fun u hu ↦ by
            dsimp [g₁, g₂]; rw [hu, show π / 6 + (10 * π / 3) * (1 / 2 : ℝ) = 2 * π - π / 6 by
              ring, Real.sin_two_pi_sub, Real.sin_pi_div_six,
              min_eq_right (by norm_num : -(1 / 2 : ℝ) ≤ 1 / 2),
              max_eq_right (by norm_num : (-1 / 2 : ℝ) ≤ -(1 / 2)),
              Real.arcsin_neg, arcsin_half_eq]; ring)
          (fun u hu ↦ by dsimp [g₂, g₃]; rw [hu]; ring)
          (fun u hu ↦ by dsimp [g₃, g₄]; rw [hu]; ring)
      refine Circle.degree_eq_of_sub_eq _ hcont (fun u ↦ ?_)
        (by
          dsimp only [θ, g₁, g₄]; norm_num [Real.sin_pi_div_six,
            min_eq_right (le_refl (1 / 2 : ℝ)),
            max_eq_right (by norm_num : (-1 / 2 : ℝ) ≤ 1 / 2), arcsin_half_eq]; ring)
      change Circle.exp (θ u) = crossCircleProj true (φ₂ (Circle.expLoop u))
      have hexp_u : Circle.expLoop u = TauCeti.unitToCircle u := by
        rw [Circle.expLoop_apply, TauCeti.unitToCircle_apply]
      rw [hexp_u, hφ₂_unit u]
      change Circle.exp (θ u) = crossCircleProj true (crossPathFun u)
      dsimp only [θ]
      by_cases h12 : (u : ℝ) ≤ 1 / 2
      · rw [ite_eq_left h12, crossPathFun_sec1 h12]
        dsimp only [crossCircleProj]
        have hp2 : 0 < -(doublePuncturedTorusCoordMap (doublePuncturedTorusMk (Sum.inl (false,
            ⟨crossArc (2 * (u : ℝ)), crossArc_mem_puncturedTorusSet (by linarith [u.2.1])
              (by linarith)⟩)))).2 := by
          rw [doublePuncturedTorusCoordMap_mk_inl_false]; dsimp only
          nlinarith [crossArc_radial_ge (by linarith [u.2.1] : 0 ≤ 2 * (u : ℝ))
            (by linarith : 2 * (u : ℝ) ≤ 1),
            sq_nonneg (circleRadial (crossArc (2 * (u : ℝ))).2)]
        simp only [↓reduceIte]
        rw [ite_eq_right (not_le.mpr hp2), doublePuncturedTorusCoordMap_mk_inl_false]
        dsimp only [g₁, crossArc]
        rw [show π / 6 + (10 * π / 3) * (u : ℝ) = π / 6 + (5 * π / 3) * (2 * (u : ℝ)) by ring]
        exact (circleHalf_two_mul_sin _).symm
      · by_cases h58 : (u : ℝ) ≤ 5 / 8
        · rw [ite_eq_right h12, ite_eq_left h58, crossPathFun_sec2 (not_le.mp h12) h58,
            crossCircleProj_mk_inr, circleHalf_neg_one]
          dsimp only [g₂]; exact Circle.exp_eq_exp.mpr ⟨-1, by ring⟩
        · by_cases h78 : (u : ℝ) ≤ 7 / 8
          · rw [ite_eq_right h12, ite_eq_right h58, ite_eq_left h78,
              crossPathFun_sec3 (not_le.mp h58) h78]
            dsimp only [crossCircleProj]
            have hp2 : -(doublePuncturedTorusCoordMap (doublePuncturedTorusMk (Sum.inl (true,
                ⟨crossArc (7 / 2 - 4 * (u : ℝ)), crossArc_mem_puncturedTorusSet (by linarith)
                  (by linarith)⟩)))).2 ≤ 0 := by
              rw [doublePuncturedTorusCoordMap_mk_inl_true]; dsimp only
              linarith [sq_nonneg (circleRadial (crossArc (7 / 2 - 4 * (u : ℝ))).1),
                sq_nonneg (circleRadial (crossArc (7 / 2 - 4 * (u : ℝ))).2)]
            simp only [↓reduceIte]
            rw [ite_eq_left hp2, doublePuncturedTorusCoordMap_mk_inl_true]
            dsimp only [g₃, crossArc]; exact Circle.exp_eq_exp.mpr ⟨-1, by ring⟩
          · rw [ite_eq_right h12, ite_eq_right h58, ite_eq_right h78,
              crossPathFun_sec4 (not_le.mp h78), crossCircleProj_mk_inr, circleHalf_one]
            dsimp only [g₄]; exact Circle.exp_eq_exp.mpr ⟨-1, by ring⟩
  have h₂ : IsEssentialSimpleClosedCurve doublePuncturedTorusCrossCurve :=
    isEssentialSimpleClosedCurve_of_circleDegree_ne_zero φ₂
      (by rw [hdeg_cross false]; simp)
  have hdeg0 :
      (circleRestrict doublePuncturedTorusSeamBicollar.circleProj φ₂).circleDegree = 0 := by
    rw [ContinuousMap.circleDegree_def]
    let g₁ (u : I) : ℝ := 0
    let g₂ (u : I) : ℝ := 2 * π * (8 * (u : ℝ) - 4)
    let g₃ (u : I) : ℝ := 2 * π
    let g₄ (u : I) : ℝ := 2 * π * (8 - 8 * (u : ℝ))
    let θ (u : I) : ℝ := if (u : ℝ) ≤ 1 / 2 then g₁ u else if (u : ℝ) ≤ 5 / 8 then g₂ u
      else if (u : ℝ) ≤ 7 / 8 then g₃ u else g₄ u
    have hcont : Continuous θ := continuous_piecewise4 (by dsimp [g₁]; fun_prop)
      (by dsimp [g₂]; fun_prop) (by dsimp [g₃]; fun_prop) (by dsimp [g₄]; fun_prop)
      (fun _ ↦ rfl) (fun u hu ↦ by dsimp [g₁, g₂]; rw [hu]; ring)
      (fun u hu ↦ by dsimp [g₂, g₃]; rw [hu]; ring) (fun u hu ↦ by dsimp [g₃, g₄]; rw [hu]; ring)
    refine Circle.degree_eq_of_sub_eq _ hcont (fun u ↦ ?_) (by dsimp only [θ, g₁, g₄]; norm_num)
    change Circle.exp (θ u) =
      doublePuncturedTorusSeamBicollar.circleProj (φ₂ (Circle.expLoop u))
    have hexp_u : Circle.expLoop u = TauCeti.unitToCircle u := by
      rw [Circle.expLoop_apply, TauCeti.unitToCircle_apply]
    rw [hexp_u, hφ₂_unit u]
    change Circle.exp (θ u) = doublePuncturedTorusSeamBicollar.circleProj (crossPathFun u)
    dsimp only [θ]; split_ifs with h12 h58 h78
    · rw [crossPathFun_sec1 h12]
      have hnot : doublePuncturedTorusMk (Sum.inl (false, ⟨crossArc (2 * (u : ℝ)),
          crossArc_mem_puncturedTorusSet (by linarith [u.2.1]) (by linarith)⟩)) ∉
          doublePuncturedTorusSeamBicollar.interior := by
        rw [mem_doublePuncturedTorusSeamBicollar_interior_iff,
          doublePuncturedTorusCoordMap_mk_inl_false]
        have hsq := crossArc_mem_puncturedTorusSet (by linarith [u.2.1] : 0 ≤ 2 * (u : ℝ))
          (by linarith)
        rw [mem_puncturedTorusSet_iff] at hsq; dsimp only
        exact not_lt.mpr (le_trans (by linarith) (neg_le_abs _))
      rw [doublePuncturedTorusSeamBicollar.circleProj_apply_of_notMem_interior hnot]; simp [g₁]
    · rw [crossPathFun_sec2 (not_le.mp h12) h58]
      let s : I := ⟨8 * (u : ℝ) - 4, by linarith, by linarith⟩
      have hpt : doublePuncturedTorusMk (Sum.inr ((-1 : Circle), s)) =
          doublePuncturedTorusSeamBicollar (doublePuncturedTorusSeamEquiv (-1), s) := by
        rw [doublePuncturedTorusSeamBicollar_apply, doublePuncturedTorusSeamEquiv.symm_apply_apply]
      rw [hpt, doublePuncturedTorusSeamBicollar.circleProj_apply_collar,
        TauCeti.unitToCircle_apply]
    · rw [crossPathFun_sec3 (not_le.mp h58) h78]
      have hnot : doublePuncturedTorusMk (Sum.inl (true, ⟨crossArc (7 / 2 - 4 * (u : ℝ)),
          crossArc_mem_puncturedTorusSet (by linarith) (by linarith)⟩)) ∉
          doublePuncturedTorusSeamBicollar.interior := by
        rw [mem_doublePuncturedTorusSeamBicollar_interior_iff,
          doublePuncturedTorusCoordMap_mk_inl_true]
        have hsq := crossArc_mem_puncturedTorusSet (by linarith : 0 ≤ 7 / 2 - 4 * (u : ℝ))
          (by linarith)
        rw [mem_puncturedTorusSet_iff] at hsq; dsimp only
        exact not_lt.mpr (le_trans (by linarith) (le_abs_self _))
      rw [doublePuncturedTorusSeamBicollar.circleProj_apply_of_notMem_interior hnot]
      dsimp only [g₃]; exact Circle.exp_two_pi
    · rw [crossPathFun_sec4 (not_le.mp h78)]
      let s : I := ⟨8 - 8 * (u : ℝ), by linarith [u.2.2], by linarith⟩
      have hpt : doublePuncturedTorusMk (Sum.inr ((1 : Circle), s)) =
          doublePuncturedTorusSeamBicollar (doublePuncturedTorusSeamEquiv 1, s) := by
        rw [doublePuncturedTorusSeamBicollar_apply, doublePuncturedTorusSeamEquiv.symm_apply_apply]
      rw [hpt, doublePuncturedTorusSeamBicollar.circleProj_apply_collar,
        TauCeti.unitToCircle_apply]
  let p₁ := doublePuncturedTorusMk (Sum.inr ((-1 : Circle), ⟨1 / 2, by norm_num, by norm_num⟩))
  let p₂ := doublePuncturedTorusMk (Sum.inr ((1 : Circle), ⟨1 / 2, by norm_num, by norm_num⟩))
  have hinter : doublePuncturedTorusSeam ∩ doublePuncturedTorusCrossCurve = {p₁, p₂} := by
    rw [doublePuncturedTorusCrossCurve_def]
    ext x; constructor
    · rintro ⟨hx_s, z, rfl⟩
      obtain ⟨u, rfl⟩ := TauCeti.unitToCircle_surjective z
      rw [Path.toCircle_unitToCircle] at hx_s ⊢
      rw [mem_doublePuncturedTorusSeam_iff] at hx_s
      change (doublePuncturedTorusCoordMap (crossPathFun u)).2 = 0 at hx_s
      change crossPathFun u = p₁ ∨ crossPathFun u = p₂
      by_cases h12 : (u : ℝ) ≤ 1 / 2
      · rw [crossPathFun_sec1 h12, doublePuncturedTorusCoordMap_mk_inl_false] at hx_s
        have hmem := crossArc_mem_puncturedTorusSet (by linarith [u.2.1] : 0 ≤ 2 * (u : ℝ))
          (by linarith)
        rw [mem_puncturedTorusSet_iff] at hmem; dsimp only at hx_s; exfalso; linarith
      · by_cases h58 : (u : ℝ) ≤ 5 / 8
        · rw [crossPathFun_sec2 (not_le.mp h12) h58] at hx_s ⊢
          rw [doublePuncturedTorusCoordMap_mk_inr] at hx_s
          have hu : (u : ℝ) = 9 / 16 := by linarith
          left; exact congrArg (fun s : I ↦ doublePuncturedTorusMk (Sum.inr ((-1 : Circle), s)))
            (Subtype.ext (by norm_num [hu]))
        · by_cases h78 : (u : ℝ) ≤ 7 / 8
          · rw [crossPathFun_sec3 (not_le.mp h58) h78,
              doublePuncturedTorusCoordMap_mk_inl_true] at hx_s
            have hmem := crossArc_mem_puncturedTorusSet (by linarith : 0 ≤ 7 / 2 - 4 * (u : ℝ))
              (by linarith)
            rw [mem_puncturedTorusSet_iff] at hmem; dsimp only at hx_s; exfalso; linarith
          · rw [crossPathFun_sec4 (not_le.mp h78)] at hx_s ⊢
            rw [doublePuncturedTorusCoordMap_mk_inr] at hx_s
            have hu : (u : ℝ) = 15 / 16 := by linarith
            right; exact congrArg (fun s : I ↦ doublePuncturedTorusMk (Sum.inr ((1 : Circle), s)))
              (Subtype.ext (by norm_num [hu]))
    · rintro (rfl | rfl)
      · refine ⟨?_, ⟨TauCeti.unitToCircle ⟨9 / 16, by norm_num, by norm_num⟩, ?_⟩⟩
        · rw [mem_doublePuncturedTorusSeam_iff, doublePuncturedTorusCoordMap_mk_inr]; norm_num
        · rw [Path.toCircle_unitToCircle]
          change crossPathFun ⟨9 / 16, by norm_num, by norm_num⟩ = _
          rw [crossPathFun_sec2 (by norm_num) (by norm_num)]
          exact congrArg (fun s : I ↦ doublePuncturedTorusMk (Sum.inr ((-1 : Circle), s)))
            (Subtype.ext (by norm_num))
      · refine ⟨?_, ⟨TauCeti.unitToCircle ⟨15 / 16, by norm_num, by norm_num⟩, ?_⟩⟩
        · rw [mem_doublePuncturedTorusSeam_iff, doublePuncturedTorusCoordMap_mk_inr]; norm_num
        · rw [Path.toCircle_unitToCircle]
          change crossPathFun ⟨15 / 16, by norm_num, by norm_num⟩ = _
          rw [crossPathFun_sec4 (by norm_num)]
          exact congrArg (fun s : I ↦ doublePuncturedTorusMk (Sum.inr ((1 : Circle), s)))
            (Subtype.ext (by norm_num))
  have hencard : (doublePuncturedTorusSeam ∩ doublePuncturedTorusCrossCurve).encard = 2 := by
    rw [hinter, Set.encard_pair]
    intro h
    have hf := congrArg (fun x ↦ (doublePuncturedTorusCoordMap x).1) h
    rw [doublePuncturedTorusCoordMap_mk_inr, doublePuncturedTorusCoordMap_mk_inr] at hf
    exact Circle.neg_ne_self (1 : Circle) (seamParamMap_injective hf)
  have hgeom : geomIntersectionNum
      (EssentialCurveClass.mk doublePuncturedTorusSeam h₁)
      (EssentialCurveClass.mk doublePuncturedTorusCrossCurve h₂) = 2 := by
    refine le_antisymm ?_ ?_
    · calc geomIntersectionNum _ _
          ≤ (doublePuncturedTorusSeam ∩ doublePuncturedTorusCrossCurve).encard :=
            geomIntersectionNum_le_encard rfl rfl
        _ = 2 := hencard
    · refine le_iInf fun C₁ ↦ le_iInf fun ⟨hC₁, hα⟩ ↦ le_iInf fun C₂ ↦ le_iInf fun ⟨hC₂, hβ⟩ ↦ ?_
      rw [EssentialCurveClass.mk_eq_mk_iff] at hα hβ
      obtain ⟨Φ₁, hΦ₁⟩ := hα.symm; obtain ⟨Φ₂, hΦ₂⟩ := hβ.symm
      let Ψ : TauCeti.AmbientIsotopy DoublePuncturedTorus := Φ₂.trans Φ₁.symm
      have hΨ : ∀ w, Φ₁.finalHomeomorph (Ψ.finalHomeomorph w) = Φ₂.finalHomeomorph w :=
        fun w ↦ by
          dsimp only [Ψ]; rw [TauCeti.AmbientIsotopy.finalHomeomorph_trans,
            Homeomorph.trans_apply, TauCeti.AmbientIsotopy.finalHomeomorph_symm,
            Homeomorph.apply_symm_apply]
      by_contra hlt
      have hcard_lt : (C₁ ∩ C₂).encard < 2 := lt_of_not_ge hlt
      have himg_eq : Φ₁.finalHomeomorph '' (doublePuncturedTorusSeam ∩
          (Ψ.finalHomeomorph '' doublePuncturedTorusCrossCurve)) = C₁ ∩ C₂ := by
        ext x; constructor
        · rintro ⟨y, ⟨hy1, z, hz, rfl⟩, rfl⟩
          exact ⟨hΦ₁ ▸ ⟨_, hy1, rfl⟩, hΦ₂ ▸ ⟨z, hz, (hΨ z).symm⟩⟩
        · rintro ⟨hx1, hx2⟩
          rw [← hΦ₁] at hx1; rw [← hΦ₂] at hx2
          obtain ⟨y, hy1, hy_eq⟩ := hx1; obtain ⟨z, hz, hz_eq⟩ := hx2
          refine ⟨y, ⟨hy1, z, hz, Φ₁.finalHomeomorph.injective ?_⟩, hy_eq⟩
          rw [hΨ z, hz_eq, hy_eq]
      have hlt2 : (doublePuncturedTorusSeam ∩
          (Ψ.finalHomeomorph '' doublePuncturedTorusCrossCurve)).encard < 2 := by
        rw [← himg_eq, Φ₁.finalHomeomorph.injective.encard_image] at hcard_lt; exact hcard_lt
      have hsub_single : ∃ x₀ : DoublePuncturedTorus,
          doublePuncturedTorusSeam ∩ (Ψ.finalHomeomorph '' doublePuncturedTorusCrossCurve) ⊆
            {x₀} := by
        have hlt_enat : ((doublePuncturedTorusSeam ∩
            (Ψ.finalHomeomorph '' doublePuncturedTorusCrossCurve)).encard : ℕ∞) < 2 := hlt2
        rcases eq_or_ne (doublePuncturedTorusSeam ∩
            (Ψ.finalHomeomorph '' doublePuncturedTorusCrossCurve)) ∅ with hempty | hne
        · exact ⟨doublePuncturedTorusMk (Sum.inr (1, 0)), by rw [hempty]; exact Set.empty_subset _⟩
        · obtain ⟨x₀, hx₀⟩ := Set.nonempty_iff_ne_empty.mpr hne
          refine ⟨x₀, fun x hx ↦ Set.mem_singleton_iff.mpr ?_⟩
          by_contra hne_x
          have h2 : (2 : ℕ∞) ≤ (doublePuncturedTorusSeam ∩
              (Ψ.finalHomeomorph '' doublePuncturedTorusCrossCurve)).encard := by
            rw [← Set.encard_pair hne_x]
            exact Set.encard_le_encard (Set.pair_subset hx hx₀)
          exact absurd hlt_enat (not_lt.mpr h2)
      obtain ⟨x₀, hx₀⟩ := hsub_single
      let f : C(Circle, DoublePuncturedTorus) :=
        ⟨fun z ↦ Ψ.finalHomeomorph (φ₂ z), by fun_prop⟩
      have hf_inj : Function.Injective f :=
        Ψ.finalHomeomorph.injective.comp (Subtype.val_injective.comp φ₂.injective)
      have hex_z₀ : ∃ z₀ : Circle, ∀ z : Circle, z ≠ z₀ →
          f z ∉ doublePuncturedTorusSeam := by
        by_cases hex : ∃ z₀ : Circle, f z₀ ∈ doublePuncturedTorusSeam
        · obtain ⟨z₀, hz₀⟩ := hex
          refine ⟨z₀, fun z hzne hz_s ↦ hzne (hf_inj ?_)⟩
          have hz_in : f z ∈ doublePuncturedTorusSeam ∩
              (Ψ.finalHomeomorph '' doublePuncturedTorusCrossCurve) :=
            ⟨hz_s, (φ₂ z).1, (φ₂ z).2, rfl⟩
          have hz₀_in : f z₀ ∈ doublePuncturedTorusSeam ∩
              (Ψ.finalHomeomorph '' doublePuncturedTorusCrossCurve) :=
            ⟨hz₀, (φ₂ z₀).1, (φ₂ z₀).2, rfl⟩
          exact (hx₀ hz_in).trans (hx₀ hz₀_in).symm
        · push Not at hex
          exact ⟨1, fun z _ ↦ hex z⟩
      obtain ⟨z₀, hz₀⟩ := hex_z₀
      let g : ℝ → ℝ := fun t ↦
        (doublePuncturedTorusCoordMap (f (z₀ * Circle.exp (2 * π * t)))).2
      have hg_cont : Continuous g :=
        continuous_snd.comp (doublePuncturedTorusCoordMap.continuous.comp
          (f.continuous.comp (continuous_const.mul (Circle.exp.continuous.comp
            (continuous_const.mul continuous_id)))))
      have hg_ne : ∀ t ∈ Ioo (0 : ℝ) 1, g t ≠ 0 := fun t ht ↦ by
        have hne_z₀ : z₀ * Circle.exp (2 * π * t) ≠ z₀ := by
          intro h
          have h1 : Circle.exp (2 * π * t) = 1 := by
            have := congrArg (z₀⁻¹ * ·) h; simpa using this
          obtain ⟨m, hm⟩ := Circle.exp_eq_one.mp h1
          have hpi : 2 * π ≠ 0 := by positivity
          have htm : t = m := mul_left_cancel₀ hpi (by linarith)
          have hm0 : (0 : ℤ) < m := by exact_mod_cast (htm ▸ ht.1 : (0 : ℝ) < m)
          have hm1 : m < (1 : ℤ) := by exact_mod_cast (htm ▸ ht.2 : (m : ℝ) < 1)
          omega
        exact hz₀ _ hne_z₀
      have hsign_alt : (∀ t ∈ Ioo (0 : ℝ) 1, g t < 0) ∨ (∀ t ∈ Ioo (0 : ℝ) 1, 0 < g t) := by
        by_contra hneither; push Not at hneither
        obtain ⟨⟨t₁, ht₁, hge⟩, ⟨t₂, ht₂, hle⟩⟩ := hneither
        have hgt : 0 < g t₁ := lt_of_le_of_ne hge (hg_ne t₁ ht₁).symm
        have hlt_g : g t₂ < 0 := lt_of_le_of_ne hle (hg_ne t₂ ht₂)
        rcases le_total t₁ t₂ with h12 | h21
        · obtain ⟨t₀, ht₀, h0⟩ := intermediate_value_Icc' h12 hg_cont.continuousOn
            ⟨hlt_g.le, hgt.le⟩
          exact hg_ne t₀ ⟨lt_of_lt_of_le ht₁.1 ht₀.1, lt_of_le_of_lt ht₀.2 ht₂.2⟩ h0
        · obtain ⟨t₀, ht₀, h0⟩ := intermediate_value_Icc h21 hg_cont.continuousOn
            ⟨hlt_g.le, hgt.le⟩
          exact hg_ne t₀ ⟨lt_of_lt_of_le ht₂.1 ht₀.1, lt_of_le_of_lt ht₀.2 ht₁.2⟩ h0
      have hnonpos_of_lt : ∀ (φ : Circle → ℝ), Continuous φ →
          (∀ t ∈ Ioo (0 : ℝ) 1, φ (z₀ * Circle.exp (2 * π * t)) < 0) →
          ∀ z : Circle, φ z ≤ 0 := fun φ hφ hall z ↦ by
        by_cases hz : z = z₀
        · have hg_cont : Continuous (fun t : ℝ ↦ φ (z₀ * Circle.exp (2 * π * t))) :=
            hφ.comp (continuous_const.mul (Circle.exp.continuous.comp
              (continuous_const.mul continuous_id)))
          have hev : ∀ᶠ t in nhdsWithin (0 : ℝ) (Ioi 0),
              φ (z₀ * Circle.exp (2 * π * t)) ≤ 0 :=
            Filter.eventually_of_mem (Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1))
              fun t ht ↦ (hall t ht).le
          have hg0 := le_of_tendsto (hg_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) hev
          rw [hz]; simpa using hg0
        · obtain ⟨t, ht⟩ := TauCeti.unitToCircle_surjective (z₀⁻¹ * z)
          have ht0 : t ≠ 0 := fun h ↦ hz (by
            have := congrArg (z₀ * ·) ht; rw [h, TauCeti.unitToCircle_zero] at this
            simpa using this.symm)
          have ht1 : t ≠ 1 := fun h ↦ hz (by
            have := congrArg (z₀ * ·) ht; rw [h, TauCeti.unitToCircle_one] at this
            simpa using this.symm)
          have hmem : (t : ℝ) ∈ Ioo (0 : ℝ) 1 :=
            ⟨lt_of_le_of_ne t.2.1 (fun h ↦ ht0 (Subtype.ext h.symm)),
              lt_of_le_of_ne t.2.2 (fun h ↦ ht1 (Subtype.ext h))⟩
          have hz_eq : z = z₀ * Circle.exp (2 * π * (t : ℝ)) := by
            rw [← TauCeti.unitToCircle_apply, ht]; simp
          rw [hz_eq]; exact (hall (t : ℝ) hmem).le
      have hproj_ne_neg1 : ∀ (flip : Bool) (x : DoublePuncturedTorus),
          0 ≤ (if flip then -(doublePuncturedTorusCoordMap x).2
            else (doublePuncturedTorusCoordMap x).2) →
          crossCircleProj flip x ≠ -1 := fun flip x hx hneg ↦ by
        have hre_pos : 0 < (crossCircleProj flip x : ℂ).re := by
          dsimp only [crossCircleProj]
          by_cases hcond_le : (if flip then -(doublePuncturedTorusCoordMap x).2
            else (doublePuncturedTorusCoordMap x).2) ≤ 0
          · rw [ite_eq_left_iff.mpr fun h ↦ absurd hcond_le h]
            have hcond : (if flip then -(doublePuncturedTorusCoordMap x).2
                else (doublePuncturedTorusCoordMap x).2) = 0 := le_antisymm hcond_le hx
            have hz : (doublePuncturedTorusCoordMap x).2 = 0 := by
              cases flip <;> simp only [Bool.false_eq_true, ↓reduceIte] at hcond <;> linarith
            obtain ⟨z, hz_eq⟩ := eq_seam_of_coord_snd_eq_zero hz
            rw [hz_eq, doublePuncturedTorusCoordMap_mk_inr, seamParamMap_apply]
            exact circleHalf_re_pos _
          · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hcond_le]
            exact circleHalf_re_pos _
        rw [hneg] at hre_pos; norm_num at hre_pos
      have hhom_deg : ∀ flip : Bool,
          (⟨fun z ↦ crossCircleProj flip (f z),
            (continuous_crossCircleProj flip).comp f.continuous⟩ : C(Circle, Circle)).circleDegree =
            (circleRestrict ⟨crossCircleProj flip, continuous_crossCircleProj flip⟩
              φ₂).circleDegree := fun flip ↦ by
        let H : C(I × Circle, Circle) :=
          ⟨fun sz ↦ crossCircleProj flip
              (Ψ.toContinuousMap (sz.1, (φ₂ sz.2 : DoublePuncturedTorus))),
            (continuous_crossCircleProj flip).comp (Ψ.continuous.comp
              (continuous_fst.prodMk (continuous_subtype_val.comp (φ₂.continuous.comp
                continuous_snd))))⟩
        exact (ContinuousMap.circleDegree_eq_of_homotopic
          ⟨{ toContinuousMap := H
             map_zero_left := fun z ↦ by
               change crossCircleProj flip (Ψ.toContinuousMap (0, (φ₂ z).1)) = _
               rw [Ψ.map_zero_left]; rfl
             map_one_left := fun z ↦ by
               change crossCircleProj flip (Ψ.toContinuousMap (1, (φ₂ z).1)) =
                 crossCircleProj flip (Ψ.finalHomeomorph (φ₂ z).1)
               rw [Ψ.finalHomeomorph_apply, Ψ.final_apply] }⟩).symm
      rcases hsign_alt with hall_lt | hall_gt
      · have hle := hnonpos_of_lt (fun z ↦ (doublePuncturedTorusCoordMap (f z)).2)
          (continuous_snd.comp (doublePuncturedTorusCoordMap.continuous.comp f.continuous))
          hall_lt
        have hzero : (⟨fun z ↦ crossCircleProj true (f z),
            (continuous_crossCircleProj true).comp f.continuous⟩ :
            C(Circle, Circle)).circleDegree = 0 := by
          rw [ContinuousMap.circleDegree_def]
          exact Circle.degree_eq_zero_of_forall_ne _ fun t ↦
            hproj_ne_neg1 true (f (Circle.expLoop t)) (by simpa using hle (Circle.expLoop t))
        have heq := hhom_deg true
        rw [hzero, hdeg_cross true] at heq; norm_num at heq
      · have hge := hnonpos_of_lt (fun z ↦ -(doublePuncturedTorusCoordMap (f z)).2)
          ((continuous_snd.comp (doublePuncturedTorusCoordMap.continuous.comp f.continuous)).neg)
          (fun t ht ↦ neg_lt_zero.mpr (hall_gt t ht))
        have hzero : (⟨fun z ↦ crossCircleProj false (f z),
            (continuous_crossCircleProj false).comp f.continuous⟩ :
            C(Circle, Circle)).circleDegree = 0 := by
          rw [ContinuousMap.circleDegree_def]
          exact Circle.degree_eq_zero_of_forall_ne _ fun t ↦
            hproj_ne_neg1 false (f (Circle.expLoop t))
              (by simpa [neg_nonpos] using hge (Circle.expLoop t))
        have heq := hhom_deg false
        rw [hzero, hdeg_cross false] at heq; norm_num at heq
  exact ⟨h₁, h₂, φ₂, hdeg0, hencard, hgeom⟩

end TopologicalSpace

end
