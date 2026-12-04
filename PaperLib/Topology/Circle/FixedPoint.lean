module

public import PaperLib.Topology.Circle.Bruschlinsky
public import PaperLib.Topology.Circle.MapDegree

import TauCeti.Analysis.Complex.Circle
import TauCeti.Topology.Homotopy.Extension.Ball

/-!
# Disc Extension, Coincidence and Fixed-Point Theorems, and Equivariant Parity on the Circle

Combining Eilenberg's global phase-lifting criterion (`PaperLib.Topology.Circle.Bruschlinsky`)
with the Hopf–Brouwer degree classification (`PaperLib.Topology.Circle.MapDegree`) identifies
the Bruschlinsky cohomotopy group `[Circle, Circle]` canonically with `Multiplicative ℤ` and yields
classical extension, zero-finding, coincidence, fixed-point, equivariant congruence, and antipodal
covering theorems on the complex unit circle `Circle`:

1. **Bruschlinsky isomorphism, closed-disc extension, and Poincaré–Bohl interior zeros**:
   `Circle.bruschlinskyMulEquivInt` identifies `ContinuousMap.Homotopic.Quotient Circle Circle`
   with `Multiplicative ℤ` (`[f] ↦ f.circleDegree`, `n ↦ [z ↦ z ^ n]`). The five-way equivalence
   `ContinuousMap.circleDegree_eq_zero_tfae` equates `f.circleDegree = 0`, nullhomotopy, continuous
   real phase lift, global continuous complex logarithm, and continuous extension across
   `Metric.closedBall (0 : ℂ) 1`, ruling out disc retractions
   (`Circle.not_exists_retraction_closedBall`) and yielding the topological Poincaré–Bohl
   interior-zero theorem
   (`Circle.exists_mem_ball_eq_zero_of_boundaryDirection_circleDegree_ne_zero`).
2. **Surjectivity, Lefschetz coincidence/fixed-point theorems, and orientation reversal**:
   nonzero degree forces surjectivity (`ContinuousMap.surjective_of_circleDegree_ne_zero`), while
   `Circle.oscillatingZeroDegMap` (`z ↦ exp (i π Im z)`) is a nullhomotopic degree-zero surjection.
   Distinct degrees force coincidences and antipodal coincidences
   (`ContinuousMap.exists_eq_of_circleDegree_ne`, `ContinuousMap.exists_eq_neg_of_circleDegree_ne`),
   `f.circleDegree ≠ 1` forces fixed and antipodal points
   (`ContinuousMap.exists_fixedPt_of_circleDegree_ne_one`), and every orientation-reversing
   self-homeomorphism (`Homeomorph.circleOrientationHom h = -1`) fixes **exactly two** distinct
   points (`Homeomorph.exists_ne_setOf_eq_pair_of_circleOrientationHom_eq_neg_one`,
   `Homeomorph.ncard_fixedPoints_of_circleOrientationHom_eq_neg_one`).
3. **Cyclic equivariance congruence, antipodal parity, and Lusternik–Schnirelmann coverings**:
   if `f (ζ_k * z) = ζ_k ^ m * f z` for `ζ_k = Circle.exp (2 * π / k)` (`1 ≤ k`), then
   `f.circleDegree ≡ m [ZMOD k]` (`ContinuousMap.circleDegree_modEq_of_mul_exp_eq`), and
   `ζ_k`-invariant
   maps factor uniquely through `Circle.zpowContinuousMap k`. Odd maps have odd nonzero degree, are
   surjective, and are not nullhomotopic; even maps have even degree and factor uniquely through
   `z ↦ z ^ 2`. Finally, we establish the one-dimensional Borsuk–Ulam theorem
   (`Circle.exists_apply_neg_eq`, `Circle.exists_eq_zero_of_odd`), the two-set closed
   Lusternik–Schnirelmann theorem (`Circle.exists_antipodal_mem_of_closed_cover`), and sharpness at
   three closed sets via `Circle.threeArcCover`.

## Main declarations

* `Circle.bruschlinskyMulEquivInt`, `ContinuousMap.circleDegree_eq_zero_tfae`,
  `Circle.not_exists_retraction_closedBall`, `Circle.boundaryDirection`,
  `Circle.exists_mem_ball_eq_zero_of_boundaryDirection_circleDegree_ne_zero`.
* `ContinuousMap.surjective_of_circleDegree_ne_zero`, `Circle.oscillatingZeroDegMap`,
  `ContinuousMap.exists_eq_of_circleDegree_ne`, `ContinuousMap.exists_eq_neg_of_circleDegree_ne`,
  `ContinuousMap.exists_fixedPt_of_circleDegree_ne_one`,
  `Homeomorph.exists_ne_setOf_eq_pair_of_circleOrientationHom_eq_neg_one`,
  `Homeomorph.ncard_fixedPoints_of_circleOrientationHom_eq_neg_one`.
* `ContinuousMap.circleDegree_modEq_of_mul_exp_eq`,
  `ContinuousMap.existsUnique_comp_zpowContinuousMap_of_mul_exp_eq`,
  `ContinuousMap.odd_circleDegree_of_map_neg`, `ContinuousMap.even_circleDegree_of_map_neg_eq`,
  `Circle.exists_apply_neg_eq`, `Circle.exists_eq_zero_of_odd`,
  `Circle.exists_antipodal_mem_of_closed_cover`, `Circle.threeArcCover`.
-/

public section

noncomputable section

open Real Function Set Metric

/-! ### Bruschlinsky isomorphism, closed-disc extension, and Poincaré–Bohl interior zeros -/

namespace Circle

/-- **Bruschlinsky Group Isomorphism (`[S¹, S¹] ≃* Multiplicative ℤ`)**: mapping degree descends
from `C(Circle, Circle)` to a canonical group isomorphism between the free homotopy cohomotopy
group `ContinuousMap.Homotopic.Quotient Circle Circle` and `Multiplicative ℤ`, with explicit
inverse sending `n` to the class of `Circle.zpowContinuousMap n.toAdd`. -/
def bruschlinskyMulEquivInt :
    ContinuousMap.Homotopic.Quotient Circle Circle ≃* Multiplicative ℤ where
  toFun := Quotient.lift (s := ContinuousMap.Homotopic.setoid Circle Circle)
    (fun f ↦ Multiplicative.ofAdd f.circleDegree) fun _ _ h ↦
      congrArg Multiplicative.ofAdd
        (ContinuousMap.circleDegree_eq_of_homotopic (ContinuousMap.Homotopic.setoid_r_iff.mp h))
  invFun n := ContinuousMap.Homotopic.Quotient.mk (zpowContinuousMap n.toAdd)
  left_inv q := by
    induction q with | h f =>
    change ContinuousMap.Homotopic.Quotient.mk (zpowContinuousMap f.circleDegree) =
      ContinuousMap.Homotopic.Quotient.mk f
    exact (ContinuousMap.Homotopic.Quotient.sound f.homotopic_zpowContinuousMap_circleDegree).symm
  right_inv n := by
    change Multiplicative.ofAdd (zpowContinuousMap n.toAdd).circleDegree = n
    rw [ContinuousMap.circleDegree_zpowContinuousMap, ofAdd_toAdd]
  map_mul' q₁ q₂ := by
    induction q₁, q₂ using ContinuousMap.Homotopic.Quotient.ind₂ with | h f g =>
    rw [← ContinuousMap.Homotopic.Quotient.mk_mul]
    change Multiplicative.ofAdd (f * g).circleDegree =
      Multiplicative.ofAdd f.circleDegree * Multiplicative.ofAdd g.circleDegree
    rw [ContinuousMap.circleDegree_mul, ofAdd_add]

theorem bruschlinskyMulEquivInt_def :
    ⇑bruschlinskyMulEquivInt =
      Quotient.lift (s := ContinuousMap.Homotopic.setoid Circle Circle)
        (fun f ↦ Multiplicative.ofAdd f.circleDegree) fun _ _ h ↦
          congrArg Multiplicative.ofAdd
            (ContinuousMap.circleDegree_eq_of_homotopic
              (ContinuousMap.Homotopic.setoid_r_iff.mp h)) := (rfl)

@[simp, grind =] theorem bruschlinskyMulEquivInt_mk (f : C(Circle, Circle)) :
    bruschlinskyMulEquivInt (ContinuousMap.Homotopic.Quotient.mk f) =
      Multiplicative.ofAdd f.circleDegree := (rfl)

@[simp, grind =] theorem bruschlinskyMulEquivInt_symm_apply (n : Multiplicative ℤ) :
    bruschlinskyMulEquivInt.symm n =
      ContinuousMap.Homotopic.Quotient.mk (zpowContinuousMap n.toAdd) := (rfl)

/-- Under `Circle.bruschlinskyMulEquivInt`, the homotopy class of `Circle.zpowContinuousMap n`
corresponds to `Multiplicative.ofAdd n`. -/
theorem bruschlinskyMulEquivInt_mk_zpowContinuousMap (n : ℤ) :
    bruschlinskyMulEquivInt (ContinuousMap.Homotopic.Quotient.mk (zpowContinuousMap n)) =
      Multiplicative.ofAdd n := by
  rw [bruschlinskyMulEquivInt_mk, ContinuousMap.circleDegree_zpowContinuousMap]

end Circle

namespace ContinuousMap

/-- A continuous map `f : C(Circle, Y)` out of `Circle` into any topological space `Y` is
nullhomotopic if and only if it extends continuously across `Metric.closedBall (0 : ℂ) 1`. -/
theorem nullhomotopic_circle_iff_exists_extension_closedBall {Y : Type*} [TopologicalSpace Y]
    (f : C(Circle, Y)) :
    f.Nullhomotopic ↔ ∃ F : C(closedBall (0 : ℂ) 1, Y),
      ∀ z : Circle,
        F ⟨(z : ℂ), mem_closedBall_zero_iff.mpr (le_of_eq (Circle.norm_coe z))⟩ = f z := by
  let g : C(sphere (0 : ℂ) 1, Y) :=
    f.comp (Circle.homeomorphSphere.symm : C(sphere (0 : ℂ) 1, Circle))
  have hfg : f.Nullhomotopic ↔ g.Nullhomotopic := by
    refine ⟨fun hf ↦ hf.comp_left _, fun hg ↦ ?_⟩
    have hgf : f = g.comp (Circle.homeomorphSphere : C(Circle, sphere (0 : ℂ) 1)) := by
      ext z; simp [g]
    exact hgf ▸ hg.comp_left _
  rw [hfg, ContinuousMap.nullhomotopic_iff_exists_extension_closedBall]
  refine ⟨fun ⟨G, hG⟩ ↦ ⟨G, fun z ↦ ?_⟩, fun ⟨F, hF⟩ ↦ ⟨F, fun y ↦ ?_⟩⟩
  · have hz : (⟨(z : ℂ), mem_closedBall_zero_iff.mpr (le_of_eq (Circle.norm_coe z))⟩ :
        closedBall (0 : ℂ) 1) =
        ⟨Circle.homeomorphSphere z, sphere_subset_closedBall (Circle.homeomorphSphere z).2⟩ :=
      Subtype.ext (Circle.coe_homeomorphSphere_apply z).symm
    rw [hz, hG (Circle.homeomorphSphere z)]
    simp [g]
  · have hy : (⟨(y : ℂ), sphere_subset_closedBall y.2⟩ : closedBall (0 : ℂ) 1) =
        ⟨(Circle.homeomorphSphere.symm y : ℂ),
          mem_closedBall_zero_iff.mpr
            (le_of_eq (Circle.norm_coe (Circle.homeomorphSphere.symm y)))⟩ :=
      Subtype.ext (Circle.coe_homeomorphSphere_symm_apply y).symm
    rw [hy, hF (Circle.homeomorphSphere.symm y)]
    simp [g]

/-- A continuous self-map `f : C(Circle, Circle)` is freely homotopic to `1` if and only if its
mapping degree vanishes. -/
theorem homotopic_one_iff_circleDegree_eq_zero {f : C(Circle, Circle)} :
    f.Homotopic 1 ↔ f.circleDegree = 0 := by
  rw [homotopic_iff_circleDegree_eq, circleDegree_one]

/-- A continuous self-map `f : C(Circle, Circle)` has mapping degree `0` if and only if it admits
a continuous real phase lift along `Circle.exp`. -/
theorem circleDegree_eq_zero_iff_hasPhaseLift {f : C(Circle, Circle)} :
    f.circleDegree = 0 ↔ f.HasPhaseLift :=
  homotopic_one_iff_circleDegree_eq_zero.symm.trans hasPhaseLift_iff_homotopic_one.symm

/-- A continuous self-map `f : C(Circle, Circle)` has mapping degree `0` if and only if it is
nullhomotopic. -/
theorem circleDegree_eq_zero_iff_nullhomotopic {f : C(Circle, Circle)} :
    f.circleDegree = 0 ↔ f.Nullhomotopic :=
  circleDegree_eq_zero_iff_hasPhaseLift.trans hasPhaseLift_iff_nullhomotopic

/-- A continuous self-map `f : C(Circle, Circle)` has mapping degree `0` if and only if
`z ↦ (f z : ℂ)` admits a global continuous complex logarithm on `Circle`. -/
theorem circleDegree_eq_zero_iff_hasContinuousLogOn {f : C(Circle, Circle)} :
    f.circleDegree = 0 ↔ TauCeti.HasContinuousLogOn (fun z : Circle ↦ (f z : ℂ)) Set.univ :=
  circleDegree_eq_zero_iff_hasPhaseLift.trans hasPhaseLift_iff_hasContinuousLogOn

/-- A continuous self-map `f : C(Circle, Circle)` has mapping degree `0` if and only if it extends
continuously across `Metric.closedBall (0 : ℂ) 1`. -/
theorem circleDegree_eq_zero_iff_exists_extension_closedBall {f : C(Circle, Circle)} :
    f.circleDegree = 0 ↔ ∃ F : C(closedBall (0 : ℂ) 1, Circle),
      ∀ z : Circle,
        F ⟨(z : ℂ), mem_closedBall_zero_iff.mpr (le_of_eq (Circle.norm_coe z))⟩ = f z :=
  circleDegree_eq_zero_iff_nullhomotopic.trans
    (nullhomotopic_circle_iff_exists_extension_closedBall f)

/-- **Five-Way Characterization of Degree Zero (`List.TFAE`)**: for `f : C(Circle, Circle)`,
vanishing mapping degree, nullhomotopy, existence of a continuous real phase lift, existence of a
global continuous complex logarithm, and continuous extension across `Metric.closedBall (0 : ℂ) 1`
are all equivalent. -/
theorem circleDegree_eq_zero_tfae (f : C(Circle, Circle)) :
    List.TFAE
      [f.circleDegree = 0,
       f.Nullhomotopic,
       f.HasPhaseLift,
       TauCeti.HasContinuousLogOn (fun z : Circle ↦ (f z : ℂ)) Set.univ,
       ∃ F : C(closedBall (0 : ℂ) 1, Circle),
         ∀ z : Circle,
           F ⟨(z : ℂ), mem_closedBall_zero_iff.mpr (le_of_eq (Circle.norm_coe z))⟩ = f z] := by
  tfae_have 1 ↔ 2 := circleDegree_eq_zero_iff_nullhomotopic
  tfae_have 1 ↔ 3 := circleDegree_eq_zero_iff_hasPhaseLift
  tfae_have 1 ↔ 4 := circleDegree_eq_zero_iff_hasContinuousLogOn
  tfae_have 1 ↔ 5 := circleDegree_eq_zero_iff_exists_extension_closedBall
  tfae_finish

end ContinuousMap

namespace Circle

/-- For every nonzero integer `n ≠ 0`, the `n`-th power map `Circle.zpowContinuousMap n` admits no
continuous extension across `Metric.closedBall (0 : ℂ) 1`. -/
theorem not_exists_extension_closedBall_zpowContinuousMap {n : ℤ} (hn : n ≠ 0) :
    ¬ ∃ F : C(closedBall (0 : ℂ) 1, Circle),
      ∀ z : Circle,
        F ⟨(z : ℂ), mem_closedBall_zero_iff.mpr (le_of_eq (Circle.norm_coe z))⟩ =
          zpowContinuousMap n z := by
  intro h
  have hdeg := ContinuousMap.circleDegree_eq_zero_iff_exists_extension_closedBall.mpr h
  rw [ContinuousMap.circleDegree_zpowContinuousMap] at hdeg
  exact hn hdeg

/-- **No-Retraction of the Closed Unit Disc onto `Circle`**: there exists no continuous map
`r : C(Metric.closedBall (0 : ℂ) 1, Circle)` fixing every boundary point `z : Circle`. -/
theorem not_exists_retraction_closedBall :
    ¬ ∃ r : C(closedBall (0 : ℂ) 1, Circle),
      ∀ z : Circle,
        r ⟨(z : ℂ), mem_closedBall_zero_iff.mpr (le_of_eq (Circle.norm_coe z))⟩ = z := by
  simpa only [zpowContinuousMap_apply, zpow_one] using
    not_exists_extension_closedBall_zpowContinuousMap one_ne_zero

/-- Positive non-vacuity witness for closed-disc extension: every constant map on `Circle` extends
continuously to a constant map on `Metric.closedBall (0 : ℂ) 1`. -/
theorem exists_extension_closedBall_const (c : Circle) :
    ∃ F : C(closedBall (0 : ℂ) 1, Circle),
      ∀ z : Circle,
        F ⟨(z : ℂ), mem_closedBall_zero_iff.mpr (le_of_eq (Circle.norm_coe z))⟩ = c :=
  ⟨ContinuousMap.const _ c, fun _ ↦ rfl⟩

/-- Given `G : C(Metric.closedBall (0 : ℂ) 1, ℂ)` with no zeros on `Circle`,
`Circle.boundaryDirection G hG : C(Circle, Circle)` is the normalized boundary direction
`z ↦ G z / ‖G z‖`. -/
def boundaryDirection (G : C(closedBall (0 : ℂ) 1, ℂ))
    (hG : ∀ z : Circle,
      G ⟨(z : ℂ), mem_closedBall_zero_iff.mpr (le_of_eq (Circle.norm_coe z))⟩ ≠ 0) :
    C(Circle, Circle) where
  toFun z :=
    let w := G ⟨(z : ℂ), mem_closedBall_zero_iff.mpr (le_of_eq (Circle.norm_coe z))⟩
    ⟨w / ‖w‖, mem_sphere_zero_iff_norm.mpr <| by
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg w),
        div_self (norm_ne_zero_iff.mpr (hG z))]⟩
  continuous_toFun := by
    have hcont : Continuous (fun z : Circle ↦
        G ⟨(z : ℂ), mem_closedBall_zero_iff.mpr (le_of_eq (Circle.norm_coe z))⟩) :=
      G.continuous.comp (continuous_subtype_val.subtype_mk _)
    exact Continuous.subtype_mk
      (hcont.div (Complex.continuous_ofReal.comp hcont.norm) fun z ↦
        Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (hG z))) _

theorem boundaryDirection_def (G : C(closedBall (0 : ℂ) 1, ℂ))
    (hG : ∀ z : Circle,
      G ⟨(z : ℂ), mem_closedBall_zero_iff.mpr (le_of_eq (Circle.norm_coe z))⟩ ≠ 0)
    (z : Circle) :
    boundaryDirection G hG z =
      ⟨G ⟨(z : ℂ), mem_closedBall_zero_iff.mpr (le_of_eq (Circle.norm_coe z))⟩ /
        ‖G ⟨(z : ℂ), mem_closedBall_zero_iff.mpr (le_of_eq (Circle.norm_coe z))⟩‖,
        mem_sphere_zero_iff_norm.mpr <| by
          rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
            div_self (norm_ne_zero_iff.mpr (hG z))]⟩ := (rfl)

@[simp, grind =] theorem coe_boundaryDirection_apply (G : C(closedBall (0 : ℂ) 1, ℂ))
    (hG : ∀ z : Circle,
      G ⟨(z : ℂ), mem_closedBall_zero_iff.mpr (le_of_eq (Circle.norm_coe z))⟩ ≠ 0)
    (z : Circle) :
    (boundaryDirection G hG z : ℂ) =
      G ⟨(z : ℂ), mem_closedBall_zero_iff.mpr (le_of_eq (Circle.norm_coe z))⟩ /
        ‖G ⟨(z : ℂ), mem_closedBall_zero_iff.mpr (le_of_eq (Circle.norm_coe z))⟩‖ := (rfl)

/-- **Topological Poincaré–Bohl Interior-Zero Theorem**: if `G : C(Metric.closedBall (0 : ℂ) 1, ℂ)`
is nonvanishing on `Circle` and its normalized boundary direction `Circle.boundaryDirection G hG`
has nonzero mapping degree, then `G` vanishes at some interior point `w ∈ Metric.ball (0 : ℂ) 1`. -/
theorem exists_mem_ball_eq_zero_of_boundaryDirection_circleDegree_ne_zero
    (G : C(closedBall (0 : ℂ) 1, ℂ))
    (hG : ∀ z : Circle,
      G ⟨(z : ℂ), mem_closedBall_zero_iff.mpr (le_of_eq (Circle.norm_coe z))⟩ ≠ 0)
    (hdeg : (boundaryDirection G hG).circleDegree ≠ 0) :
    ∃ w : ℂ, ∃ hw : w ∈ ball (0 : ℂ) 1, G ⟨w, ball_subset_closedBall hw⟩ = 0 := by
  by_contra! hno
  have hG_all (x : closedBall (0 : ℂ) 1) : G x ≠ 0 := by
    rcases lt_or_eq_of_le (mem_closedBall_zero_iff.mp x.2) with hlt | heq
    · exact hno x.1 (mem_ball_zero_iff.mpr hlt)
    · exact hG ⟨x.1, mem_sphere_zero_iff_norm.mpr heq⟩
  let F : C(closedBall (0 : ℂ) 1, Circle) :=
    { toFun := fun x ↦ ⟨G x / ‖G x‖, mem_sphere_zero_iff_norm.mpr <| by
        rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg (G x)),
          div_self (norm_ne_zero_iff.mpr (hG_all x))]⟩
      continuous_toFun := Continuous.subtype_mk
        (G.continuous.div (Complex.continuous_ofReal.comp G.continuous.norm) fun x ↦
          Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (hG_all x))) _ }
  have hF (z : Circle) :
      F ⟨(z : ℂ), mem_closedBall_zero_iff.mpr (le_of_eq (Circle.norm_coe z))⟩ =
        boundaryDirection G hG z := by
    apply Circle.ext
    rw [coe_boundaryDirection_apply]
    rfl
  exact hdeg (ContinuousMap.circleDegree_eq_zero_iff_exists_extension_closedBall.mpr ⟨F, hF⟩)

/-- Active non-vacuity witness for `Circle.boundaryDirection`: for the ambient inclusion
`w ↦ w` of `Metric.closedBall (0 : ℂ) 1` into `ℂ`, the normalized boundary direction equals
`ContinuousMap.id Circle` (of degree `1 ≠ 0`). -/
theorem boundaryDirection_inclusion_eq_id :
    boundaryDirection ⟨Subtype.val, continuous_subtype_val⟩
      (fun z ↦ Circle.coe_ne_zero z) = ContinuousMap.id Circle := by
  refine ContinuousMap.ext fun z ↦ Circle.ext ?_
  simp [coe_boundaryDirection_apply]

end Circle

/-! ### Surjectivity, Lefschetz coincidence/fixed-point theorems, and orientation reversal -/

namespace ContinuousMap

/-- Any non-surjective continuous circle-valued map `f : C(X, Circle)` is nullhomotopic. -/
theorem nullhomotopic_of_not_surjective {X : Type*} [TopologicalSpace X] {f : C(X, Circle)}
    (hf : ¬ Function.Surjective f) : f.Nullhomotopic := by
  have ⟨c, hc⟩ : ∃ c : Circle, ∀ x : X, f x ≠ c := by
    contrapose! hf
    exact hf
  exact hasPhaseLift_iff_nullhomotopic.mp (hasPhaseLift_of_forall_ne hc)

/-- Any non-surjective continuous self-map `f : C(Circle, Circle)` has mapping degree `0`. -/
theorem circleDegree_eq_zero_of_not_surjective {f : C(Circle, Circle)}
    (hf : ¬ Function.Surjective f) : f.circleDegree = 0 :=
  circleDegree_eq_zero_iff_nullhomotopic.mpr (nullhomotopic_of_not_surjective hf)

/-- Every continuous self-map `f : C(Circle, Circle)` of nonzero mapping degree is surjective. -/
theorem surjective_of_circleDegree_ne_zero {f : C(Circle, Circle)}
    (hf : f.circleDegree ≠ 0) : Function.Surjective f := by
  by_contra hnot
  exact hf (circleDegree_eq_zero_of_not_surjective hnot)

end ContinuousMap

namespace Circle

/-- Smooth oscillating self-map `z ↦ Circle.exp (π * Im z)` of `Circle`, which admits a global
phase lift (hence has mapping degree `0` and is nullhomotopic) yet is surjective onto `Circle`. -/
def oscillatingZeroDegMap : C(Circle, Circle) :=
  ⟨fun z ↦ Circle.exp (π * (z : ℂ).im),
    Circle.exp.continuous.comp (continuous_const.mul (Complex.continuous_im.comp
      continuous_subtype_val))⟩

theorem oscillatingZeroDegMap_def :
    oscillatingZeroDegMap =
      ⟨fun z ↦ Circle.exp (π * (z : ℂ).im),
        Circle.exp.continuous.comp (continuous_const.mul (Complex.continuous_im.comp
          continuous_subtype_val))⟩ := (rfl)

@[simp, grind =] theorem oscillatingZeroDegMap_apply (z : Circle) :
    oscillatingZeroDegMap z = Circle.exp (π * (z : ℂ).im) := (rfl)

/-- `Circle.oscillatingZeroDegMap` admits the global real phase lift `z ↦ π * (z : ℂ).im`. -/
theorem oscillatingZeroDegMap_hasPhaseLift : oscillatingZeroDegMap.HasPhaseLift :=
  ContinuousMap.hasPhaseLift_iff.mpr
    ⟨⟨fun z ↦ π * (z : ℂ).im,
      continuous_const.mul (Complex.continuous_im.comp continuous_subtype_val)⟩, fun _ ↦ rfl⟩

/-- `Circle.oscillatingZeroDegMap` has mapping degree `0`. -/
@[simp] theorem circleDegree_oscillatingZeroDegMap : oscillatingZeroDegMap.circleDegree = 0 :=
  ContinuousMap.circleDegree_eq_zero_iff_hasPhaseLift.mpr oscillatingZeroDegMap_hasPhaseLift

/-- `Circle.oscillatingZeroDegMap` is nullhomotopic. -/
theorem oscillatingZeroDegMap_nullhomotopic : oscillatingZeroDegMap.Nullhomotopic :=
  ContinuousMap.hasPhaseLift_iff_nullhomotopic.mp oscillatingZeroDegMap_hasPhaseLift

/-- Despite having mapping degree `0`, `Circle.oscillatingZeroDegMap` is surjective onto
`Circle`. -/
theorem oscillatingZeroDegMap_surjective : Function.Surjective oscillatingZeroDegMap := by
  intro u
  let α : ℝ := Complex.arg (u : ℂ)
  have hα₁ : -1 ≤ α / π := by
    rw [le_div_iff₀ pi_pos]
    linarith [Complex.neg_pi_lt_arg (u : ℂ)]
  have hα₂ : α / π ≤ 1 := (div_le_one pi_pos).mpr (Complex.arg_le_pi (u : ℂ))
  refine ⟨Circle.exp (Real.arcsin (α / π)), ?_⟩
  have him : (Circle.exp (Real.arcsin (α / π)) : ℂ).im = α / π := by
    rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_im, Real.sin_arcsin hα₁ hα₂]
  rw [oscillatingZeroDegMap_apply, him, mul_div_cancel₀ α pi_ne_zero, Circle.exp_arg]

/-- Converse-failure witness: there exists a continuous surjective self-map of `Circle` whose
mapping degree is `0`. -/
theorem exists_circleDegree_eq_zero_and_surjective :
    ∃ f : C(Circle, Circle), f.circleDegree = 0 ∧ Function.Surjective f :=
  ⟨oscillatingZeroDegMap, circleDegree_oscillatingZeroDegMap, oscillatingZeroDegMap_surjective⟩

end Circle

namespace ContinuousMap

/-- **Lefschetz Coincidence Theorem on `Circle`**: any two continuous self-maps
`f, g : C(Circle, Circle)` with distinct mapping degrees agree at some point `z : Circle`. -/
theorem exists_eq_of_circleDegree_ne {f g : C(Circle, Circle)}
    (h : f.circleDegree ≠ g.circleDegree) : ∃ z : Circle, f z = g z := by
  have hdiv : (f / g).circleDegree ≠ 0 := by rw [circleDegree_div]; exact sub_ne_zero.mpr h
  obtain ⟨z, hz⟩ := surjective_of_circleDegree_ne_zero hdiv 1
  exact ⟨z, div_eq_one.mp hz⟩

/-- Any two continuous self-maps `f, g : C(Circle, Circle)` with distinct mapping degrees take
antipodal values `f w = -g w` at some point `w : Circle`. -/
theorem exists_eq_neg_of_circleDegree_ne {f g : C(Circle, Circle)}
    (h : f.circleDegree ≠ g.circleDegree) : ∃ w : Circle, f w = -g w :=
  exists_eq_of_circleDegree_ne (g := -g) (by rwa [circleDegree_neg])

/-- Contrapositive coincidence criterion: two nowhere-coincident continuous self-maps of `Circle`
have the same mapping degree. -/
theorem circleDegree_eq_of_forall_ne {f g : C(Circle, Circle)}
    (h : ∀ z : Circle, f z ≠ g z) : f.circleDegree = g.circleDegree := by
  by_contra hne
  obtain ⟨z, hz⟩ := exists_eq_of_circleDegree_ne hne
  exact h z hz

/-- Contrapositive antipodal-free degree equality: two nowhere-antipodal continuous self-maps of
`Circle` have the same mapping degree. -/
theorem circleDegree_eq_of_forall_ne_neg {f g : C(Circle, Circle)}
    (h : ∀ z : Circle, f z ≠ -g z) : f.circleDegree = g.circleDegree := by
  by_contra hne
  obtain ⟨w, hw⟩ := exists_eq_neg_of_circleDegree_ne hne
  exact h w hw

/-- **Circle Fixed-Point Theorem**: every continuous self-map `f : C(Circle, Circle)` with
`f.circleDegree ≠ 1` has at least one fixed point `f z = z`. -/
theorem exists_fixedPt_of_circleDegree_ne_one {f : C(Circle, Circle)}
    (hf : f.circleDegree ≠ 1) : ∃ z : Circle, f z = z :=
  exists_eq_of_circleDegree_ne (g := ContinuousMap.id Circle) (by rwa [circleDegree_id])

/-- Every continuous self-map `f : C(Circle, Circle)` with `f.circleDegree ≠ 1` sends at least one
point `w : Circle` to its antipode `-w`. -/
theorem exists_eq_neg_self_of_circleDegree_ne_one {f : C(Circle, Circle)}
    (hf : f.circleDegree ≠ 1) : ∃ w : Circle, f w = -w :=
  exists_eq_neg_of_circleDegree_ne (g := ContinuousMap.id Circle) (by rwa [circleDegree_id])

/-- Any fixed-point-free continuous self-map `f : C(Circle, Circle)` has mapping degree `1`. -/
theorem circleDegree_eq_one_of_forall_ne_self {f : C(Circle, Circle)}
    (hf : ∀ z : Circle, f z ≠ z) : f.circleDegree = 1 := by
  by_contra hne
  obtain ⟨z, hz⟩ := exists_fixedPt_of_circleDegree_ne_one hne
  exact hf z hz

/-- Any continuous self-map `f : C(Circle, Circle)` satisfying `∀ z, f z ≠ -z` has mapping
degree `1`. -/
theorem circleDegree_eq_one_of_forall_ne_neg_self {f : C(Circle, Circle)}
    (hf : ∀ z : Circle, f z ≠ -z) : f.circleDegree = 1 := by
  by_contra hne
  obtain ⟨w, hw⟩ := exists_eq_neg_self_of_circleDegree_ne_one hne
  exact hf w hw

/-- Sharpness of `f.circleDegree ≠ 1` in `ContinuousMap.exists_fixedPt_of_circleDegree_ne_one`:
the antipodal map `-ContinuousMap.id Circle` has mapping degree `1` and no fixed points. -/
theorem exists_circleDegree_eq_one_and_forall_ne_self :
    ∃ f : C(Circle, Circle), f.circleDegree = 1 ∧ ∀ z : Circle, f z ≠ z :=
  ⟨-ContinuousMap.id Circle, by rw [circleDegree_neg, circleDegree_id],
    fun z ↦ Circle.neg_ne_self z⟩

end ContinuousMap

private lemma exists_mem_Ico_two_pi_exp_eq (z : Circle) :
    ∃ t ∈ Ico (0 : ℝ) (2 * π), Circle.exp t = z := by
  obtain ⟨x, rfl⟩ := Circle.exp_surjective z
  have hp : (0 : ℝ) < 2 * π := two_pi_pos
  let k : ℤ := ⌊x / (2 * π)⌋
  refine ⟨x - k * (2 * π), ⟨?_, ?_⟩, ?_⟩
  · linarith [(le_div_iff₀ hp).mp (Int.floor_le (x / (2 * π)))]
  · linarith [(div_lt_iff₀ hp).mp (Int.lt_floor_add_one (x / (2 * π)))]
  · have hsub : x - k * (2 * π) = x + (-k : ℤ) * (2 * π) := by push_cast; ring
    rw [hsub, Circle.exp_add, Circle.exp_int_mul_two_pi, mul_one]

namespace Homeomorph

/-- **Exact Two-Fixed-Point Theorem for Orientation-Reversing Circle Homeomorphisms**: every
self-homeomorphism `h : Circle ≃ₜ Circle` with `Homeomorph.circleOrientationHom h = -1` has a
fixed-point set `{z : Circle | h z = z}` consisting of **exactly two** distinct points. -/
theorem exists_ne_setOf_eq_pair_of_circleOrientationHom_eq_neg_one (h : Circle ≃ₜ Circle)
    (hh : circleOrientationHom h = -1) :
    ∃ z₁ z₂ : Circle, z₁ ≠ z₂ ∧ {z : Circle | h z = z} = {z₁, z₂} := by
  have hp : (0 : ℝ) < 2 * π := two_pi_pos
  obtain ⟨F, hF⟩ := (h : C(Circle, Circle)).exists_isCircleLift
  have ha : StrictAnti F := (h.circleOrientationHom_eq_neg_one_iff_strictAnti hF).mp hh
  have hdeg : (h : C(Circle, Circle)).circleDegree = -1 := by
    rw [← val_circleOrientationHom, hh, Units.val_neg, Units.val_one]
  let G : ℝ → ℝ := fun t ↦ F t - t
  have hGcont : Continuous G := hF.continuous.sub continuous_id
  have hGanti : StrictAnti G := fun a b hab ↦ sub_lt_sub (ha hab) hab
  have hG2pi : G (2 * π) = G 0 - 4 * π := by
    have h0 := hF.add_two_pi 0
    rw [zero_add, hdeg, Int.cast_neg, Int.cast_one] at h0
    dsimp only [G]; linarith
  have hGmaps : MapsTo G (Ico 0 (2 * π)) (Ioc (G 0 - 4 * π) (G 0)) :=
    fun t ⟨ht0, ht2⟩ ↦ ⟨hG2pi ▸ hGanti ht2, hGanti.antitone ht0⟩
  have hGsurj : SurjOn G (Ico 0 (2 * π)) (Ioc (G 0 - 4 * π) (G 0)) :=
    hG2pi ▸ intermediate_value_Ico' hp.le hGcont.continuousOn
  let r : ℝ := G 0 / (2 * π)
  have hrG0 : G 0 = r * (2 * π) := (div_mul_cancel₀ (G 0) hp.ne').symm
  let m₁ : ℤ := ⌊r⌋
  let m₂ : ℤ := ⌊r⌋ - 1
  have hm_mem_iff (m : ℤ) :
      (m : ℝ) * (2 * π) ∈ Ioc (G 0 - 4 * π) (G 0) ↔ m = m₁ ∨ m = m₂ := by
    have hleft : G 0 - 4 * π = (r - 2) * (2 * π) := by rw [hrG0]; ring
    rw [mem_Ioc, hleft, hrG0]
    have hfl_le : (⌊r⌋ : ℝ) ≤ r := Int.floor_le r
    have hlt_fl : r < (⌊r⌋ : ℝ) + 1 := Int.lt_floor_add_one r
    constructor
    · rintro ⟨hgt, hle⟩
      have hm_le : (m : ℝ) ≤ r := by nlinarith
      have hr_lt : r - 2 < (m : ℝ) := by nlinarith
      have hub : m < ⌊r⌋ + 1 := by
        have h1 : (m : ℝ) < ((⌊r⌋ + 1 : ℤ) : ℝ) := by push_cast; linarith
        exact_mod_cast h1
      have hlb : ⌊r⌋ - 2 < m := by
        have h1 : ((⌊r⌋ - 2 : ℤ) : ℝ) < m := by push_cast; linarith
        exact_mod_cast h1
      dsimp only [m₁, m₂]; omega
    · rintro (rfl | rfl)
      · dsimp only [m₁]; exact ⟨by nlinarith, by nlinarith⟩
      · dsimp only [m₂]; push_cast; exact ⟨by nlinarith, by nlinarith⟩
  obtain ⟨t₁, ht₁, hGt₁⟩ := hGsurj ((hm_mem_iff m₁).mpr (Or.inl rfl))
  obtain ⟨t₂, ht₂, hGt₂⟩ := hGsurj ((hm_mem_iff m₂).mpr (Or.inr rfl))
  have ht₁₂ : t₁ ≠ t₂ := by
    intro heq
    have hm12 : (m₁ : ℝ) * (2 * π) = (m₂ : ℝ) * (2 * π) := by rw [← hGt₁, ← hGt₂, heq]
    have hm_eq : m₁ = m₂ := by exact_mod_cast mul_right_cancel₀ hp.ne' hm12
    dsimp only [m₁, m₂] at hm_eq; omega
  have hexp_inj : InjOn Circle.exp (Ico 0 (2 * π)) := Circle.exp_injOn_Ico (by linarith)
  refine ⟨Circle.exp t₁, Circle.exp t₂, hexp_inj.ne ht₁ ht₂ ht₁₂, ?_⟩
  have hfix_iff (t : ℝ) : h (Circle.exp t) = Circle.exp t ↔ ∃ m : ℤ, G t = m * (2 * π) := by
    have hcoe : h (Circle.exp t) = (h : C(Circle, Circle)) (Circle.exp t) := (rfl)
    rw [hcoe, ← hF.exp_eq t, Circle.exp_eq_exp]
    exact ⟨fun ⟨m, hm⟩ ↦ ⟨m, by dsimp only [G]; linarith⟩,
      fun ⟨m, hm⟩ ↦ ⟨m, by dsimp only [G] at hm; linarith⟩⟩
  ext z
  simp only [mem_ofPred_eq, mem_insert_iff, mem_singleton_iff]
  constructor
  · intro hz
    obtain ⟨t, ht, rfl⟩ := exists_mem_Ico_two_pi_exp_eq z
    obtain ⟨m, hm⟩ := (hfix_iff t).mp hz
    rcases (hm_mem_iff m).mp (hm ▸ hGmaps ht) with rfl | rfl
    · exact Or.inl (congrArg Circle.exp (hGanti.injective (hm.trans hGt₁.symm)))
    · exact Or.inr (congrArg Circle.exp (hGanti.injective (hm.trans hGt₂.symm)))
  · rintro (rfl | rfl)
    · exact (hfix_iff t₁).mpr ⟨m₁, hGt₁⟩
    · exact (hfix_iff t₂).mpr ⟨m₂, hGt₂⟩

/-- Every orientation-reversing self-homeomorphism `h : Circle ≃ₜ Circle`
(`circleOrientationHom h = -1`) has `Set.ncard {z : Circle | h z = z} = 2`. -/
theorem ncard_fixedPoints_of_circleOrientationHom_eq_neg_one (h : Circle ≃ₜ Circle)
    (hh : circleOrientationHom h = -1) :
    ({z : Circle | h z = z}).ncard = 2 := by
  obtain ⟨z₁, z₂, hz₁₂, hset⟩ :=
    h.exists_ne_setOf_eq_pair_of_circleOrientationHom_eq_neg_one hh
  rw [hset, Set.ncard_pair hz₁₂]

/-- Every orientation-reversing self-homeomorphism `h : Circle ≃ₜ Circle`
(`circleOrientationHom h = -1`) has `Nat.card {z : Circle | h z = z} = 2`. -/
theorem card_fixedPoints_of_circleOrientationHom_eq_neg_one (h : Circle ≃ₜ Circle)
    (hh : circleOrientationHom h = -1) :
    Nat.card {z : Circle | h z = z} = 2 := by
  rw [Nat.card_coe_set_eq, h.ncard_fixedPoints_of_circleOrientationHom_eq_neg_one hh]

end Homeomorph

namespace Circle

/-- Explicit witness for orientation-reversing fixed points: complex conjugation
`Circle.conjHomeomorph` on `Circle` fixes precisely `{1, -1}`. -/
theorem setOf_conjHomeomorph_eq_self :
    {z : Circle | conjHomeomorph z = z} = {1, -1} := by
  ext z
  simp only [mem_ofPred_eq, conjHomeomorph_apply, inv_eq_self_iff, mem_insert_iff,
    mem_singleton_iff]

/-- The fixed-point set of `Circle.conjHomeomorph` has cardinality `2`. -/
theorem ncard_fixedPoints_conjHomeomorph :
    ({z : Circle | conjHomeomorph z = z}).ncard = 2 := by
  rw [setOf_conjHomeomorph_eq_self, Set.ncard_pair (Circle.neg_ne_self 1).symm]

end Circle

/-! ### Cyclic equivariance congruence, antipodal parity, and Lusternik–Schnirelmann coverings -/

private lemma exp_pi_eq_neg_one : Circle.exp π = -1 :=
  Circle.ext (by simp [Circle.coe_exp, Complex.exp_pi_mul_I])

namespace ContinuousMap

/-- **Cyclic `ℤ/kℤ`-Equivariance Divisibility Law**: for `1 ≤ k` and `m : ℤ`, if
`f : C(Circle, Circle)` satisfies `f (ζ_k * z) = ζ_k ^ m * f z` for all `z : Circle` where
`ζ_k = Circle.exp (2 * π / k)`, then `(k : ℤ) ∣ f.circleDegree - m`. -/
theorem dvd_circleDegree_sub_of_mul_exp_eq {k : ℕ} (hk : 1 ≤ k) {m : ℤ} {f : C(Circle, Circle)}
    (hf : ∀ z : Circle, f (Circle.exp (2 * π / k) * z) = Circle.exp (2 * π / k) ^ m * f z) :
    (k : ℤ) ∣ f.circleDegree - m := by
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast Nat.pos_of_ne_zero (by omega)
  obtain ⟨F, hF⟩ := f.exists_isCircleLift
  have hexp_step (t : ℝ) :
      Circle.exp (F (t + 2 * π / k)) = Circle.exp (F t + m * (2 * π / k)) := by
    rw [hF.exp_eq, add_comm t, Circle.exp_add, hf, ← Circle.exp_intCast_mul, ← hF.exp_eq,
      ← Circle.exp_add, add_comm]
  obtain ⟨q, hq⟩ := Circle.exists_int_forall_eq_add_of_exp_eq
    (G := fun t ↦ F (t + 2 * π / k)) (G' := fun t ↦ F t + m * (2 * π / k))
    (hF.continuous.comp (continuous_id.add continuous_const))
    (hF.continuous.add continuous_const) hexp_step
  have hiter (n : ℕ) : F (n * (2 * π / k)) = F 0 + n * (m * (2 * π / k) + q * (2 * π)) := by
    induction n with
    | zero => simp
    | succ n ih =>
      have hsucc : ((n + 1 : ℕ) : ℝ) * (2 * π / k) = n * (2 * π / k) + 2 * π / k := by
        push_cast; ring
      rw [hsucc, hq (n * (2 * π / k)), ih]
      push_cast; ring
  have hk_step := hiter k
  have hk_lhs : (k : ℝ) * (2 * π / k) = 2 * π := mul_div_cancel₀ (2 * π) hk_pos.ne'
  have hk_rhs : (k : ℝ) * (m * (2 * π / k) + q * (2 * π)) = (m + k * q : ℤ) * (2 * π) := by
    have hmk : (k : ℝ) * (m * (2 * π / k)) = m * (2 * π) := by
      calc (k : ℝ) * (m * (2 * π / k)) = m * ((k : ℝ) * (2 * π / k)) := by ring
        _ = m * (2 * π) := by rw [hk_lhs]
    calc (k : ℝ) * (m * (2 * π / k) + q * (2 * π))
        = (k : ℝ) * (m * (2 * π / k)) + k * (q * (2 * π)) := by ring
      _ = m * (2 * π) + k * (q * (2 * π)) := by rw [hmk]
      _ = (m + k * q : ℤ) * (2 * π) := by push_cast; ring
  rw [hk_lhs, hk_rhs] at hk_step
  have hdeg : f.circleDegree = m + k * q :=
    circleDegree_eq_of_isCircleLift hF (by linarith)
  exact ⟨q, by omega⟩

/-- **Cyclic `ℤ/kℤ`-Equivariance Degree Congruence**: for `1 ≤ k` and `m : ℤ`, if
`f : C(Circle, Circle)` satisfies `f (ζ_k * z) = ζ_k ^ m * f z` for all `z : Circle` where
`ζ_k = Circle.exp (2 * π / k)`, then `f.circleDegree ≡ m [ZMOD k]`. -/
theorem circleDegree_modEq_of_mul_exp_eq {k : ℕ} (hk : 1 ≤ k) {m : ℤ} {f : C(Circle, Circle)}
    (hf : ∀ z : Circle, f (Circle.exp (2 * π / k) * z) = Circle.exp (2 * π / k) ^ m * f z) :
    f.circleDegree ≡ m [ZMOD (k : ℤ)] :=
  (Int.modEq_iff_dvd.mpr (dvd_circleDegree_sub_of_mul_exp_eq hk hf)).symm

/-- **Unique Quotient Descent Along `z ↦ z ^ k`**: for `1 ≤ k`, every continuous self-map
`f : C(Circle, Circle)` invariant under rotation by `ζ_k = Circle.exp (2 * π / k)` factors
uniquely as `f = g.comp (Circle.zpowContinuousMap k)` for `g : C(Circle, Circle)`. -/
theorem existsUnique_comp_zpowContinuousMap_of_mul_exp_eq {k : ℕ} (hk : 1 ≤ k)
    {f : C(Circle, Circle)}
    (hf : ∀ z : Circle, f (Circle.exp (2 * π / k) * z) = f z) :
    ∃! g : C(Circle, Circle), f = g.comp (Circle.zpowContinuousMap k) := by
  have hkne : NeZero k := ⟨by omega⟩
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast Nat.pos_of_ne_zero (by omega)
  let ζ : Circle := Circle.exp (2 * π / k)
  have hpow_inv (n : ℕ) (z : Circle) : f (ζ ^ n * z) = f z := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ', mul_assoc, hf, ih]
  have hzpow_inv (r : ℤ) (z : Circle) : f (ζ ^ r * z) = f z := by
    cases r with
    | ofNat n => simpa using hpow_inv n z
    | negSucc n =>
      have hpos := hpow_inv (n + 1) (ζ ^ Int.negSucc n * z)
      have hcancel : ζ ^ (n + 1) * (ζ ^ Int.negSucc n * z) = z := by
        rw [← mul_assoc, ← zpow_natCast, ← zpow_add,
          show ((n + 1 : ℕ) : ℤ) + Int.negSucc n = 0 by omega, zpow_zero, one_mul]
      exact (hcancel ▸ hpos).symm
  have hcoe_eq : (⇑(Circle.zpowContinuousMap (k : ℤ)) : Circle → Circle) = (· ^ k) := by
    funext z; rw [Circle.zpowContinuousMap_apply, zpow_natCast]
  have hq : Topology.IsQuotientMap (Circle.zpowContinuousMap (k : ℤ)) := by
    rw [hcoe_eq]
    exact (Circle.isQuotientCoveringMap_npow k).toIsQuotientMap
  have hfac : Function.FactorsThrough f (Circle.zpowContinuousMap (k : ℤ)) := by
    intro z₁ z₂ hz
    obtain ⟨a, rfl⟩ := Circle.exp_surjective z₁
    obtain ⟨b, rfl⟩ := Circle.exp_surjective z₂
    rw [Circle.zpowContinuousMap_exp, Circle.zpowContinuousMap_exp, Circle.exp_eq_exp] at hz
    obtain ⟨r, hr⟩ := hz
    have hab : a = r * (2 * π / k) + b := by
      have hk_ne : (k : ℝ) ≠ 0 := hk_pos.ne'
      apply mul_left_cancel₀ hk_ne
      calc (k : ℝ) * a = k * b + r * (2 * π) := hr
        _ = k * b + r * ((k : ℝ) * (2 * π / k)) := by rw [mul_div_cancel₀ (2 * π) hk_ne]
        _ = (k : ℝ) * (r * (2 * π / k) + b) := by ring
    rw [hab, Circle.exp_add, Circle.exp_intCast_mul, hzpow_inv]
  let g : C(Circle, Circle) := hq.lift f hfac
  have hg : f = g.comp (Circle.zpowContinuousMap (k : ℤ)) := (hq.lift_comp f hfac).symm
  have hsurj : Function.Surjective (Circle.zpowContinuousMap (k : ℤ)) := by
    apply surjective_of_circleDegree_ne_zero
    rw [circleDegree_zpowContinuousMap]; omega
  refine ⟨g, hg, fun g' hg' ↦ ContinuousMap.ext fun w ↦ ?_⟩
  obtain ⟨z, rfl⟩ := hsurj w
  exact (DFunLike.congr_fun hg' z).symm.trans (DFunLike.congr_fun hg z)

/-- For `1 ≤ k`, `f : C(Circle, Circle)` is invariant under rotation by `Circle.exp (2 * π / k)`
if and only if `f` factors through `Circle.zpowContinuousMap k`. -/
theorem forall_mul_exp_eq_iff_exists_comp_zpowContinuousMap {k : ℕ} (hk : 1 ≤ k)
    {f : C(Circle, Circle)} :
    (∀ z : Circle, f (Circle.exp (2 * π / k) * z) = f z) ↔
      ∃ g : C(Circle, Circle), f = g.comp (Circle.zpowContinuousMap k) := by
  refine ⟨fun hf ↦ (existsUnique_comp_zpowContinuousMap_of_mul_exp_eq hk hf).exists, ?_⟩
  rintro ⟨g, rfl⟩ z
  have hk_ne : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
  have hpow : (Circle.exp (2 * π / k) * z) ^ (k : ℤ) = z ^ (k : ℤ) := by
    rw [mul_zpow, ← Circle.exp_intCast_mul, Int.cast_natCast, mul_div_cancel₀ (2 * π) hk_ne,
      Circle.exp_two_pi, one_mul]
  simp only [comp_apply, Circle.zpowContinuousMap_apply, hpow]

/-- For `1 ≤ k`, `f : C(Circle, Circle)` is invariant under rotation by `Circle.exp (2 * π / k)`
if and only if there exists a **unique** `g : C(Circle, Circle)` such that
`f = g.comp (Circle.zpowContinuousMap k)`. -/
theorem forall_mul_exp_eq_iff_existsUnique_comp_zpowContinuousMap {k : ℕ} (hk : 1 ≤ k)
    {f : C(Circle, Circle)} :
    (∀ z : Circle, f (Circle.exp (2 * π / k) * z) = f z) ↔
      ∃! g : C(Circle, Circle), f = g.comp (Circle.zpowContinuousMap k) :=
  ⟨existsUnique_comp_zpowContinuousMap_of_mul_exp_eq hk,
    fun h ↦ (forall_mul_exp_eq_iff_exists_comp_zpowContinuousMap hk).mpr h.exists⟩

/-! ### Odd and even circle self-maps -/

/-- **Antipodal Odd-Degree Theorem**: every odd continuous self-map `f : C(Circle, Circle)`
(`∀ z, f (-z) = -f z`) has odd mapping degree. -/
theorem odd_circleDegree_of_map_neg {f : C(Circle, Circle)}
    (hodd : ∀ z : Circle, f (-z) = -f z) : Odd f.circleDegree := by
  have h2 : ∀ z : Circle,
      f (Circle.exp (2 * π / (2 : ℕ)) * z) = Circle.exp (2 * π / (2 : ℕ)) ^ (1 : ℤ) * f z := by
    intro z
    have hpi : (2 : ℝ) * π / ((2 : ℕ) : ℝ) = π := by norm_num
    rw [hpi, exp_pi_eq_neg_one, zpow_one, neg_one_mul, neg_one_mul, hodd]
  obtain ⟨q, hq⟩ := dvd_circleDegree_sub_of_mul_exp_eq (by omega : 1 ≤ 2) h2
  exact ⟨q, by omega⟩

/-- Every odd continuous self-map `f : C(Circle, Circle)` has nonzero mapping degree. -/
theorem circleDegree_ne_zero_of_map_neg {f : C(Circle, Circle)}
    (hodd : ∀ z : Circle, f (-z) = -f z) : f.circleDegree ≠ 0 := by
  obtain ⟨q, hq⟩ := odd_circleDegree_of_map_neg hodd
  omega

/-- Every odd continuous self-map `f : C(Circle, Circle)` is surjective onto `Circle`. -/
theorem surjective_of_map_neg {f : C(Circle, Circle)}
    (hodd : ∀ z : Circle, f (-z) = -f z) : Function.Surjective f :=
  surjective_of_circleDegree_ne_zero (circleDegree_ne_zero_of_map_neg hodd)

/-- No odd continuous self-map `f : C(Circle, Circle)` is nullhomotopic. -/
theorem not_nullhomotopic_of_map_neg {f : C(Circle, Circle)}
    (hodd : ∀ z : Circle, f (-z) = -f z) : ¬ f.Nullhomotopic :=
  circleDegree_eq_zero_iff_nullhomotopic.not.mp (circleDegree_ne_zero_of_map_neg hodd)

/-- **Even-Map Parity Theorem**: every even continuous self-map `f : C(Circle, Circle)`
(`∀ z, f (-z) = f z`) has even mapping degree. -/
theorem even_circleDegree_of_map_neg_eq {f : C(Circle, Circle)}
    (heven : ∀ z : Circle, f (-z) = f z) : Even f.circleDegree := by
  have h2 : ∀ z : Circle,
      f (Circle.exp (2 * π / (2 : ℕ)) * z) = Circle.exp (2 * π / (2 : ℕ)) ^ (0 : ℤ) * f z := by
    intro z
    have hpi : (2 : ℝ) * π / ((2 : ℕ) : ℝ) = π := by norm_num
    rw [hpi, exp_pi_eq_neg_one, zpow_zero, one_mul, neg_one_mul, heven]
  obtain ⟨q, hq⟩ := dvd_circleDegree_sub_of_mul_exp_eq (by omega : 1 ≤ 2) h2
  exact ⟨q, by omega⟩

/-- Every even continuous self-map `f : C(Circle, Circle)` (`∀ z, f (-z) = f z`) factors uniquely
through the squaring map `Circle.zpowContinuousMap 2`. -/
theorem existsUnique_comp_zpowContinuousMap_two_of_map_neg_eq {f : C(Circle, Circle)}
    (heven : ∀ z : Circle, f (-z) = f z) :
    ∃! g : C(Circle, Circle), f = g.comp (Circle.zpowContinuousMap 2) := by
  have h2 : ∀ z : Circle, f (Circle.exp (2 * π / (2 : ℕ)) * z) = f z := by
    intro z
    have hpi : (2 : ℝ) * π / ((2 : ℕ) : ℝ) = π := by norm_num
    rw [hpi, exp_pi_eq_neg_one, neg_one_mul, heven]
  simpa using existsUnique_comp_zpowContinuousMap_of_mul_exp_eq (by omega : 1 ≤ 2) h2

/-- A continuous self-map `f : C(Circle, Circle)` is even (`∀ z, f (-z) = f z`) if and only if it
factors through `Circle.zpowContinuousMap 2`. -/
theorem forall_map_neg_eq_iff_exists_comp_zpowContinuousMap_two {f : C(Circle, Circle)} :
    (∀ z : Circle, f (-z) = f z) ↔
      ∃ g : C(Circle, Circle), f = g.comp (Circle.zpowContinuousMap 2) := by
  have h2 : (∀ z : Circle, f (Circle.exp (2 * π / (2 : ℕ)) * z) = f z) ↔
      ∀ z : Circle, f (-z) = f z := by
    have hpi : (2 : ℝ) * π / ((2 : ℕ) : ℝ) = π := by norm_num
    simp only [hpi, exp_pi_eq_neg_one, neg_one_mul]
  rw [← h2]
  simpa using forall_mul_exp_eq_iff_exists_comp_zpowContinuousMap (k := 2) (by omega) (f := f)

end ContinuousMap

/-! ### One-dimensional Borsuk–Ulam and Lusternik–Schnirelmann covering theorems -/

namespace Circle

/-- Every continuous odd real-valued function `v : Circle → ℝ` (`∀ z, v (-z) = -v z`) vanishes at
at least one point of `Circle`. -/
theorem exists_eq_zero_of_odd {v : Circle → ℝ} (hv : Continuous v)
    (hodd : ∀ z : Circle, v (-z) = -v z) : ∃ z : Circle, v z = 0 := by
  let g : ℝ → ℝ := fun t ↦ v (Circle.exp t)
  have hg : Continuous g := hv.comp Circle.exp.continuous
  have hg_pi : g π = -g 0 := by
    dsimp only [g]
    rw [exp_pi_eq_neg_one, Circle.exp_zero, hodd 1]
  rcases le_total (g 0) 0 with hle | hge
  · obtain ⟨t, -, ht⟩ :=
      intermediate_value_Icc pi_pos.le hg.continuousOn ⟨hle, by linarith⟩
    exact ⟨Circle.exp t, ht⟩
  · obtain ⟨t, -, ht⟩ :=
      intermediate_value_Icc' pi_pos.le hg.continuousOn ⟨by linarith, hge⟩
    exact ⟨Circle.exp t, ht⟩

/-- **One-Dimensional Borsuk–Ulam Theorem**: every continuous real-valued function `u : Circle → ℝ`
takes equal values at some pair of antipodal points (`u (-z) = u z`). -/
theorem exists_apply_neg_eq {u : Circle → ℝ} (hu : Continuous u) :
    ∃ z : Circle, u (-z) = u z := by
  obtain ⟨z, hz⟩ := exists_eq_zero_of_odd (v := fun z ↦ u (-z) - u z)
    ((hu.comp continuous_neg).sub hu) fun z ↦ by rw [neg_neg]; ring
  exact ⟨z, sub_eq_zero.mp hz⟩

/-- Asymmetric one-dimensional Lusternik–Schnirelmann covering theorem: if `A₁, A₂ ⊆ Circle`
cover `Circle` and `A₁` is closed, then `A₁` or `A₂` contains an antipodal pair `{z, -z}`. -/
theorem exists_antipodal_mem_of_isClosed_left {A₁ A₂ : Set Circle}
    (h₁ : IsClosed A₁) (hcov : A₁ ∪ A₂ = Set.univ) :
    (∃ z ∈ A₁, -z ∈ A₁) ∨ (∃ z ∈ A₂, -z ∈ A₂) := by
  rcases A₁.eq_empty_or_nonempty with rfl | hne₁
  · rw [empty_union] at hcov
    exact Or.inr ⟨1, hcov.symm ▸ mem_univ 1, hcov.symm ▸ mem_univ (-1)⟩
  obtain ⟨z, hz_eq⟩ := exists_apply_neg_eq (u := fun z ↦ infDist z A₁ - infDist z A₂)
    ((continuous_infDist_pt A₁).sub (continuous_infDist_pt A₂))
  have hz_mem : z ∈ A₁ ∪ A₂ := hcov.symm ▸ mem_univ z
  have hnz_mem : -z ∈ A₁ ∪ A₂ := hcov.symm ▸ mem_univ (-z)
  rcases hz_mem with hz₁ | hz₂ <;> rcases hnz_mem with hnz₁ | hnz₂
  · exact Or.inl ⟨z, hz₁, hnz₁⟩
  · have hdnz : infDist (-z) A₁ = 0 := by
      linarith [infDist_zero_of_mem hz₁, infDist_zero_of_mem hnz₂,
        infDist_nonneg (x := -z) (s := A₁), infDist_nonneg (x := z) (s := A₂)]
    exact Or.inl ⟨z, hz₁, (h₁.mem_iff_infDist_zero hne₁).mpr hdnz⟩
  · have hdz : infDist z A₁ = 0 := by
      linarith [infDist_zero_of_mem hz₂, infDist_zero_of_mem hnz₁,
        infDist_nonneg (x := z) (s := A₁), infDist_nonneg (x := -z) (s := A₂)]
    exact Or.inl ⟨z, (h₁.mem_iff_infDist_zero hne₁).mpr hdz, hnz₁⟩
  · exact Or.inr ⟨z, hz₂, hnz₂⟩

/-- **One-Dimensional Lusternik–Schnirelmann Covering Theorem**: if `A₁, A₂ ⊆ Circle` cover
`Circle` and at least one of `A₁` or `A₂` is closed, then `A₁` or `A₂` contains an antipodal pair
`{z, -z}`. -/
theorem exists_antipodal_mem_of_closed_cover {A₁ A₂ : Set Circle}
    (h : IsClosed A₁ ∨ IsClosed A₂) (hcov : A₁ ∪ A₂ = Set.univ) :
    (∃ z ∈ A₁, -z ∈ A₁) ∨ (∃ z ∈ A₂, -z ∈ A₂) := by
  rcases h with h₁ | h₂
  · exact exists_antipodal_mem_of_isClosed_left h₁ hcov
  · exact (exists_antipodal_mem_of_isClosed_left h₂ (union_comm A₁ A₂ ▸ hcov)).symm

/-- The three equal closed arcs `exp(i [2π j / 3, 2π (j + 1) / 3])` (`j : Fin 3`) covering
`Circle` without containing any antipodal pair, witnessing sharpness of two closed sets in
`Circle.exists_antipodal_mem_of_closed_cover`. -/
def threeArcCover (j : Fin 3) : Set Circle :=
  Circle.exp '' Icc (2 * π * (j : ℝ) / 3) (2 * π * ((j : ℝ) + 1) / 3)

theorem threeArcCover_def (j : Fin 3) :
    threeArcCover j = Circle.exp '' Icc (2 * π * (j : ℝ) / 3) (2 * π * ((j : ℝ) + 1) / 3) := (rfl)

@[simp, grind =] theorem mem_threeArcCover_iff {j : Fin 3} {z : Circle} :
    z ∈ threeArcCover j ↔
      ∃ t ∈ Icc (2 * π * (j : ℝ) / 3) (2 * π * ((j : ℝ) + 1) / 3), Circle.exp t = z := (Iff.rfl)

/-- Each of the three arcs `Circle.threeArcCover j` is closed in `Circle`. -/
theorem isClosed_threeArcCover (j : Fin 3) : IsClosed (threeArcCover j) :=
  (isCompact_Icc.image Circle.exp.continuous).isClosed

/-- The three closed arcs `Circle.threeArcCover j` (`j : Fin 3`) cover `Circle`. -/
theorem iUnion_threeArcCover : (⋃ j, threeArcCover j) = Set.univ := by
  refine eq_univ_iff_forall.mpr fun z ↦ mem_iUnion.mpr ?_
  obtain ⟨t, ⟨ht₀, ht₂⟩, rfl⟩ := exists_mem_Ico_two_pi_exp_eq z
  rcases le_total t (2 * π / 3) with h₁ | h₁
  · refine ⟨0, mem_threeArcCover_iff.mpr ⟨t, ?_, rfl⟩⟩
    simp only [Fin.val_zero, CharP.cast_eq_zero, mul_zero, zero_div, zero_add, mul_one]
    exact ⟨ht₀, h₁⟩
  · rcases le_total t (2 * π * 2 / 3) with h₂ | h₂
    · refine ⟨1, mem_threeArcCover_iff.mpr ⟨t, ?_, rfl⟩⟩
      norm_num
      exact ⟨by linarith, h₂⟩
    · refine ⟨2, mem_threeArcCover_iff.mpr ⟨t, ?_, rfl⟩⟩
      norm_num
      exact ⟨h₂, by linarith⟩

/-- None of the three closed arcs `Circle.threeArcCover j` (`j : Fin 3`) contains an antipodal
pair `{z, -z}`. -/
theorem neg_notMem_threeArcCover {j : Fin 3} {z : Circle} (hz : z ∈ threeArcCover j) :
    -z ∉ threeArcCover j := by
  rcases mem_threeArcCover_iff.mp hz with ⟨a, ⟨ha₁, ha₂⟩, rfl⟩
  rintro ⟨b, ⟨hb₁, hb₂⟩, hb⟩
  have hneg : -Circle.exp a = Circle.exp (a + π) := by
    rw [Circle.exp_add, exp_pi_eq_neg_one, mul_neg_one]
  rw [hneg, Circle.exp_eq_exp] at hb
  obtain ⟨m, hm⟩ := hb
  have hdiff_lt : ((2 * m + 1 : ℤ) : ℝ) * π < π := by
    calc ((2 * m + 1 : ℤ) : ℝ) * π = b - a := by push_cast; linarith
      _ ≤ 2 * π * ((j : ℝ) + 1) / 3 - 2 * π * (j : ℝ) / 3 := by linarith
      _ = 2 * π / 3 := by ring
      _ < π := by linarith [pi_pos]
  have hdiff_gt : -π < ((2 * m + 1 : ℤ) : ℝ) * π := by
    calc -π < -(2 * π / 3) := by linarith [pi_pos]
      _ = 2 * π * (j : ℝ) / 3 - 2 * π * ((j : ℝ) + 1) / 3 := by ring
      _ ≤ b - a := by linarith
      _ = ((2 * m + 1 : ℤ) : ℝ) * π := by push_cast; linarith
  have hm_ub_real : ((2 * m + 1 : ℤ) : ℝ) < ((1 : ℤ) : ℝ) := by
    push_cast at hdiff_lt ⊢
    nlinarith [pi_pos]
  have hm_lb_real : ((-1 : ℤ) : ℝ) < ((2 * m + 1 : ℤ) : ℝ) := by
    push_cast at hdiff_gt ⊢
    nlinarith [pi_pos]
  have hm_ub : 2 * m + 1 < 1 := Int.cast_lt.mp hm_ub_real
  have hm_lb : -1 < 2 * m + 1 := Int.cast_lt.mp hm_lb_real
  omega

end Circle

end
