module

public import PaperLib.Topology.Homeomorph.Homogeneous
public import Mathlib.Topology.Compactification.OnePoint.Basic
public import TauCeti.AlgebraicTopology.ThricePuncturedSphere.Basic
public import TauCeti.Topology.Homotopy.Isotopy.Basic

import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Maps.Proper.CompactlyGenerated

/-!
# Parameterized Ball Pushes and Binary-Subdivision Lifting

This helper module supplies the geometric isotopy lifting machinery used to establish the Birman
point-pushing isomorphism for the four-punctured sphere:

1. **Time concatenation** (`LowComplexityPointPush.concatAmbientIsotopy`): smooth clamped
   concatenation of two ambient isotopies.
2. **Parameterized radial ball pushes** (`LowComplexityPointPush.paramBallPushComplex`,
   `LowComplexityPointPush.paramBallPushY`): level-preserving homeomorphisms of `I × ℂ` and
   `I × ThricePuncturedSphere` sweeping a continuous family of ball pushes.
3. **Binary-subdivision lifting** (`LowComplexityPointPush.binarySubdivisionLift`): simultaneously
   lifts a homotopy `α : I × I → ℂ \ {0, 1}` to a compactly supported ambient isotopy of `ℂ` fixing
   `{0, 1}`, a piecewise-linear approximation `γPL`, and a level-preserving 1-parameter family of
   homeomorphisms of `ℂ \ {0, 1}`.
4. **One-point extension** (`LowComplexityPointPush.extendBoundedIsotopy`): extends any ambient
   isotopy of `ℂ` that is the identity outside a bounded ball to an ambient isotopy of `OnePoint ℂ`
   fixing `∞`.

## Main declarations

- `LowComplexityPointPush.concatAmbientIsotopy`
- `LowComplexityPointPush.paramBallPushComplex`
- `LowComplexityPointPush.paramBallPushY`
- `LowComplexityPointPush.binarySubdivisionLift`
- `LowComplexityPointPush.exists_radius_and_depth`
- `LowComplexityPointPush.extendBoundedIsotopy`
-/

public section

noncomputable section

open Set Topology Metric Filter
open scoped unitInterval

namespace LowComplexityPointPush

private abbrev Y : Type := TauCeti.ThricePuncturedSphere

/-! ### 1. Clamped Time Concatenation of Ambient Isotopies -/

private def clampLeft (t : I) : I :=
  Set.projIcc (0 : ℝ) 1 zero_le_one (2 * (t : ℝ))

private def clampRight (t : I) : I :=
  Set.projIcc (0 : ℝ) 1 zero_le_one (2 * (t : ℝ) - 1)

private lemma continuous_clampLeft : Continuous clampLeft :=
  continuous_projIcc.comp (continuous_const.mul continuous_subtype_val)

private lemma continuous_clampRight : Continuous clampRight :=
  continuous_projIcc.comp ((continuous_const.mul continuous_subtype_val).sub continuous_const)

private lemma clampLeft_zero : clampLeft 0 = 0 := by
  apply Subtype.ext
  simp [clampLeft]

private lemma clampRight_zero : clampRight 0 = 0 := by
  apply Subtype.ext
  change (Set.projIcc (0 : ℝ) 1 zero_le_one (2 * (0 : ℝ) - 1) : ℝ) = 0
  rw [Set.projIcc_of_le_left zero_le_one (by norm_num)]

private lemma clampLeft_one : clampLeft 1 = 1 := by
  apply Subtype.ext
  change (Set.projIcc (0 : ℝ) 1 zero_le_one (2 * (1 : ℝ)) : ℝ) = 1
  rw [Set.projIcc_of_right_le zero_le_one (by norm_num)]

private lemma clampRight_one : clampRight 1 = 1 := by
  apply Subtype.ext
  change (Set.projIcc (0 : ℝ) 1 zero_le_one (2 * (1 : ℝ) - 1) : ℝ) = 1
  rw [Set.projIcc_of_right_le zero_le_one (by norm_num)]

private lemma clampLeft_of_le_half {t : I} (ht : (t : ℝ) ≤ 1 / 2) :
    (clampLeft t : ℝ) = 2 * (t : ℝ) := by
  change (Set.projIcc (0 : ℝ) 1 zero_le_one (2 * (t : ℝ)) : ℝ) = 2 * (t : ℝ)
  exact congrArg Subtype.val
    (Set.projIcc_of_mem zero_le_one ⟨by linarith [t.2.1], by linarith⟩)

private lemma clampRight_of_le_half {t : I} (ht : (t : ℝ) ≤ 1 / 2) :
    clampRight t = 0 := by
  apply Subtype.ext
  change (Set.projIcc (0 : ℝ) 1 zero_le_one (2 * (t : ℝ) - 1) : ℝ) = 0
  rw [Set.projIcc_of_le_left zero_le_one (by linarith)]

private lemma clampLeft_of_half_le {t : I} (ht : 1 / 2 ≤ (t : ℝ)) :
    clampLeft t = 1 := by
  apply Subtype.ext
  change (Set.projIcc (0 : ℝ) 1 zero_le_one (2 * (t : ℝ)) : ℝ) = 1
  rw [Set.projIcc_of_right_le zero_le_one (by linarith)]

private lemma clampRight_of_half_le {t : I} (ht : 1 / 2 ≤ (t : ℝ)) :
    (clampRight t : ℝ) = 2 * (t : ℝ) - 1 := by
  change (Set.projIcc (0 : ℝ) 1 zero_le_one (2 * (t : ℝ) - 1) : ℝ) = 2 * (t : ℝ) - 1
  exact congrArg Subtype.val
    (Set.projIcc_of_mem zero_le_one ⟨by linarith, by linarith [t.2.2]⟩)

/-- Time-concatenation of two ambient isotopies: runs `A₁` on `[0, 1/2]` and then `A₂` after
`A₁.finalHomeomorph` on `[1/2, 1]`. -/
def concatAmbientIsotopy {Z : Type*} [TopologicalSpace Z]
    (A₁ A₂ : TauCeti.AmbientIsotopy Z) : TauCeti.AmbientIsotopy Z where
  toFun p := A₂.toContinuousMap (clampRight p.1, A₁.toContinuousMap (clampLeft p.1, p.2))
  continuous_toFun :=
    A₂.continuous.comp ((continuous_clampRight.comp continuous_fst).prodMk
      (A₁.continuous.comp ((continuous_clampLeft.comp continuous_fst).prodMk continuous_snd)))
  map_zero_left' z := by
    simp [clampLeft_zero, clampRight_zero]
  isHomeomorph_total' := by
    let H : I × Z ≃ₜ I × Z :=
      { toFun := fun p =>
          (p.1, A₂.toContinuousMap (clampRight p.1, A₁.toContinuousMap (clampLeft p.1, p.2)))
        invFun := fun p =>
          (p.1, A₁.symm.toContinuousMap
            (clampLeft p.1, A₂.symm.toContinuousMap (clampRight p.1, p.2)))
        left_inv := fun p => Prod.ext rfl (by
          simp only [TauCeti.AmbientIsotopy.symm_apply_apply_slice])
        right_inv := fun p => Prod.ext rfl (by
          simp only [TauCeti.AmbientIsotopy.apply_symm_apply_slice])
        continuous_toFun := continuous_fst.prodMk
          (A₂.continuous.comp ((continuous_clampRight.comp continuous_fst).prodMk
            (A₁.continuous.comp
              ((continuous_clampLeft.comp continuous_fst).prodMk continuous_snd))))
        continuous_invFun := continuous_fst.prodMk
          (A₁.symm.continuous.comp ((continuous_clampLeft.comp continuous_fst).prodMk
            (A₂.symm.continuous.comp
              ((continuous_clampRight.comp continuous_fst).prodMk continuous_snd)))) }
    exact H.isHomeomorph

private lemma concatAmbientIsotopy_apply_eq {Z : Type*} [TopologicalSpace Z]
    (A₁ A₂ : TauCeti.AmbientIsotopy Z) (t : I) (z : Z) :
    (concatAmbientIsotopy A₁ A₂).toContinuousMap (t, z) =
      A₂.toContinuousMap (clampRight t, A₁.toContinuousMap (clampLeft t, z)) := rfl

/-- The final homeomorphism of `concatAmbientIsotopy A₁ A₂` is `A₂.final ∘ A₁.final`. -/
theorem concatAmbientIsotopy_finalHomeomorph {Z : Type*} [TopologicalSpace Z]
    (A₁ A₂ : TauCeti.AmbientIsotopy Z) (z : Z) :
    (concatAmbientIsotopy A₁ A₂).finalHomeomorph z = A₂.finalHomeomorph (A₁.finalHomeomorph z) := by
  rw [TauCeti.AmbientIsotopy.finalHomeomorph_apply, TauCeti.AmbientIsotopy.final_apply,
    concatAmbientIsotopy_apply_eq, clampLeft_one, clampRight_one,
    TauCeti.AmbientIsotopy.finalHomeomorph_apply, TauCeti.AmbientIsotopy.final_apply,
    TauCeti.AmbientIsotopy.finalHomeomorph_apply, TauCeti.AmbientIsotopy.final_apply]

/-! ### 2. Parameterized Radial Ball Pushes -/

private def paramBallPushFun (R : ℝ) (c v : C(I, ℂ)) (q : I × ℂ) : I × ℂ :=
  (q.1, q.2 + max (1 - ‖q.2 - c q.1‖ / R) 0 • v q.1)

private lemma isHomeomorph_paramBallPushFun {R : ℝ} (hR : 0 < R) (c v : C(I, ℂ))
    (hv : ∀ s : I, ‖v s‖ < R) : IsHomeomorph (paramBallPushFun R c v) := by
  have hF_slice : ∀ s z,
      (paramBallPushFun R c v (s, z)).2 = Homeomorph.normedBallPush (c s) hR (hv s) z :=
    fun s z => (Homeomorph.normedBallPush_apply (c s) hR (hv s) z).symm
  have hF_cont : Continuous (paramBallPushFun R c v) := by
    refine continuous_fst.prodMk ?_
    have hc : Continuous (fun q : I × ℂ => c q.1) := c.continuous.comp continuous_fst
    have hv_cont : Continuous (fun q : I × ℂ => v q.1) := v.continuous.comp continuous_fst
    fun_prop
  have hF_bij : Function.Bijective (paramBallPushFun R c v) := by
    constructor
    · rintro ⟨s₁, z₁⟩ ⟨s₂, z₂⟩ hEq
      have hs : s₁ = s₂ := congrArg Prod.fst hEq
      subst hs
      have hz : (paramBallPushFun R c v (s₁, z₁)).2 = (paramBallPushFun R c v (s₁, z₂)).2 :=
        congrArg Prod.snd hEq
      rw [hF_slice, hF_slice] at hz
      exact Prod.ext rfl ((Homeomorph.normedBallPush (c s₁) hR (hv s₁)).injective hz)
    · rintro ⟨s, w⟩
      obtain ⟨z, hz⟩ := (Homeomorph.normedBallPush (c s) hR (hv s)).surjective w
      refine ⟨(s, z), Prod.ext rfl ?_⟩
      rw [hF_slice, hz]
  have hF_proper : IsProperMap (paramBallPushFun R c v) := by
    rw [isProperMap_iff_isCompact_preimage]
    refine ⟨hF_cont, fun K hK => ?_⟩
    let G : (I × ℂ) × ℝ → I × ℂ := fun q => (q.1.1, q.1.2 - q.2 • v q.1.1)
    have hG_cont : Continuous G := by
      have hv_cont : Continuous (fun q : (I × ℂ) × ℝ => v q.1.1) :=
        v.continuous.comp (continuous_fst.comp continuous_fst)
      fun_prop
    refine ((hK.prod (isCompact_Icc (a := (0 : ℝ)) (b := 1))).image hG_cont).of_isClosed_subset
      (hK.isClosed.preimage hF_cont) ?_
    intro q hq
    let r : ℝ := max (1 - ‖q.2 - c q.1‖ / R) 0
    have hr0 : 0 ≤ r := le_max_right _ _
    have hr1 : r ≤ 1 := max_le (by linarith [div_nonneg (norm_nonneg (q.2 - c q.1)) hR.le])
      zero_le_one
    refine ⟨(paramBallPushFun R c v q, r), ⟨hq, hr0, hr1⟩, ?_⟩
    apply Prod.ext
    · rfl
    · change q.2 + r • v q.1 - r • v q.1 = q.2
      exact add_sub_cancel_right _ _
  exact isHomeomorph_iff_continuous_isClosedMap_bijective.2 ⟨hF_cont, hF_proper.isClosedMap, hF_bij⟩

/-- Parameterized radial ball push as a level-preserving homeomorphism of `I × ℂ`. -/
def paramBallPushComplex {R : ℝ} (hR : 0 < R) (c v : C(I, ℂ))
    (hv : ∀ s : I, ‖v s‖ < R) : (I × ℂ) ≃ₜ (I × ℂ) :=
  (isHomeomorph_paramBallPushFun hR c v hv).homeomorph

private lemma paramBallPushComplex_fst_aux {R : ℝ} (hR : 0 < R) (c v : C(I, ℂ))
    (hv : ∀ s : I, ‖v s‖ < R) (q : I × ℂ) :
    (paramBallPushComplex hR c v hv q).1 = q.1 := rfl

/-- `paramBallPushComplex` preserves the first coordinate `s : I`. -/
@[simp]
theorem paramBallPushComplex_fst {R : ℝ} (hR : 0 < R) (c v : C(I, ℂ))
    (hv : ∀ s : I, ‖v s‖ < R) (q : I × ℂ) :
    (paramBallPushComplex hR c v hv q).1 = q.1 :=
  paramBallPushComplex_fst_aux hR c v hv q

private lemma paramBallPushComplex_snd_aux {R : ℝ} (hR : 0 < R) (c v : C(I, ℂ))
    (hv : ∀ s : I, ‖v s‖ < R) (s : I) (z : ℂ) :
    (paramBallPushComplex hR c v hv (s, z)).2 = Homeomorph.normedBallPush (c s) hR (hv s) z :=
  (Homeomorph.normedBallPush_apply (c s) hR (hv s) z).symm

/-- On each time slice `s`, `paramBallPushComplex` acts as `Homeomorph.normedBallPush`. -/
@[simp]
theorem paramBallPushComplex_snd {R : ℝ} (hR : 0 < R) (c v : C(I, ℂ))
    (hv : ∀ s : I, ‖v s‖ < R) (s : I) (z : ℂ) :
    (paramBallPushComplex hR c v hv (s, z)).2 = Homeomorph.normedBallPush (c s) hR (hv s) z :=
  paramBallPushComplex_snd_aux hR c v hv s z

private lemma paramBallPushComplex_symm_fst {R : ℝ} (hR : 0 < R) (c v : C(I, ℂ))
    (hv : ∀ s : I, ‖v s‖ < R) (q : I × ℂ) :
    ((paramBallPushComplex hR c v hv).symm q).1 = q.1 := by
  have h := congrArg Prod.fst ((paramBallPushComplex hR c v hv).apply_symm_apply q)
  exact (paramBallPushComplex_fst hR c v hv _).symm.trans h

private lemma paramBallPushComplex_fix_zero_one {R : ℝ} (hR : 0 < R) (c v : C(I, ℂ))
    (hball : ∀ s : I, closedBall (c s) R ⊆ ({(0 : ℂ), 1}ᶜ : Set ℂ))
    (hv : ∀ s : I, ‖v s‖ < R) (s : I) :
    Homeomorph.normedBallPush (c s) hR (hv s) 0 = 0 ∧
      Homeomorph.normedBallPush (c s) hR (hv s) 1 = 1 := by
  have h0 : (0 : ℂ) ∉ closedBall (c s) R := fun h => hball s h (Or.inl rfl)
  have h1 : (1 : ℂ) ∉ closedBall (c s) R := fun h => hball s h (Or.inr rfl)
  rw [mem_closedBall, not_le] at h0 h1
  exact ⟨Homeomorph.normedBallPush_of_le_dist hR (hv s) h0.le,
    Homeomorph.normedBallPush_of_le_dist hR (hv s) h1.le⟩

private lemma paramBallPushComplex_fwd_mem {R : ℝ} (hR : 0 < R) (c v : C(I, ℂ))
    (hball : ∀ s : I, closedBall (c s) R ⊆ ({(0 : ℂ), 1}ᶜ : Set ℂ))
    (hv : ∀ s : I, ‖v s‖ < R) (q : I × Y) :
    (paramBallPushComplex hR c v hv (q.1, (q.2 : ℂ))).2 ≠ 0 ∧
      (paramBallPushComplex hR c v hv (q.1, (q.2 : ℂ))).2 ≠ 1 := by
  rw [paramBallPushComplex_snd]
  have hfix := paramBallPushComplex_fix_zero_one hR c v hball hv q.1
  have hinj := (Homeomorph.normedBallPush (c q.1) hR (hv q.1)).injective
  exact ⟨fun h => q.2.2.1 (hinj (h.trans hfix.1.symm)),
    fun h => q.2.2.2 (hinj (h.trans hfix.2.symm))⟩

private lemma paramBallPushComplex_bwd_mem {R : ℝ} (hR : 0 < R) (c v : C(I, ℂ))
    (hball : ∀ s : I, closedBall (c s) R ⊆ ({(0 : ℂ), 1}ᶜ : Set ℂ))
    (hv : ∀ s : I, ‖v s‖ < R) (q : I × Y) :
    ((paramBallPushComplex hR c v hv).symm (q.1, (q.2 : ℂ))).2 ≠ 0 ∧
      ((paramBallPushComplex hR c v hv).symm (q.1, (q.2 : ℂ))).2 ≠ 1 := by
  let Q := paramBallPushComplex hR c v hv
  have hQ : Q (q.1, (Q.symm (q.1, (q.2 : ℂ))).2) = (q.1, (q.2 : ℂ)) := by
    have h1 : (q.1, (Q.symm (q.1, (q.2 : ℂ))).2) = Q.symm (q.1, (q.2 : ℂ)) :=
      Prod.ext (paramBallPushComplex_symm_fst hR c v hv (q.1, (q.2 : ℂ))).symm rfl
    rw [h1, Q.apply_symm_apply]
  have h2 : Homeomorph.normedBallPush (c q.1) hR (hv q.1) (Q.symm (q.1, (q.2 : ℂ))).2 =
      (q.2 : ℂ) := by
    have hsnd := congrArg Prod.snd hQ
    exact (paramBallPushComplex_snd hR c v hv q.1 _).symm.trans hsnd
  have hfix := paramBallPushComplex_fix_zero_one hR c v hball hv q.1
  exact ⟨fun h0 => q.2.2.1 (by rw [← h2, h0, hfix.1]),
    fun h1 => q.2.2.2 (by rw [← h2, h1, hfix.2])⟩

/-- Parameterized radial ball push restricted to `I × TauCeti.ThricePuncturedSphere`. -/
def paramBallPushY {R : ℝ} (hR : 0 < R) (c v : C(I, ℂ))
    (hball : ∀ s : I, closedBall (c s) R ⊆ ({(0 : ℂ), 1}ᶜ : Set ℂ))
    (hv : ∀ s : I, ‖v s‖ < R) :
    (I × TauCeti.ThricePuncturedSphere) ≃ₜ (I × TauCeti.ThricePuncturedSphere) where
  toFun q := (q.1, ⟨(paramBallPushComplex hR c v hv (q.1, (q.2 : ℂ))).2,
    paramBallPushComplex_fwd_mem hR c v hball hv q⟩)
  invFun q := (q.1, ⟨((paramBallPushComplex hR c v hv).symm (q.1, (q.2 : ℂ))).2,
    paramBallPushComplex_bwd_mem hR c v hball hv q⟩)
  left_inv q := by
    refine Prod.ext rfl (Subtype.ext ?_)
    let Q := paramBallPushComplex hR c v hv
    change (Q.symm (q.1, (Q (q.1, (q.2 : ℂ))).2)).2 = (q.2 : ℂ)
    have h1 : (q.1, (Q (q.1, (q.2 : ℂ))).2) = Q (q.1, (q.2 : ℂ)) :=
      Prod.ext (paramBallPushComplex_fst hR c v hv (q.1, (q.2 : ℂ))).symm rfl
    rw [h1, Q.symm_apply_apply]
  right_inv q := by
    refine Prod.ext rfl (Subtype.ext ?_)
    let Q := paramBallPushComplex hR c v hv
    change (Q (q.1, (Q.symm (q.1, (q.2 : ℂ))).2)).2 = (q.2 : ℂ)
    have h1 : (q.1, (Q.symm (q.1, (q.2 : ℂ))).2) = Q.symm (q.1, (q.2 : ℂ)) :=
      Prod.ext (paramBallPushComplex_symm_fst hR c v hv (q.1, (q.2 : ℂ))).symm rfl
    rw [h1, Q.apply_symm_apply]
  continuous_toFun := continuous_fst.prodMk (continuous_induced_rng.mpr
    (continuous_snd.comp ((paramBallPushComplex hR c v hv).continuous.comp
      (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)))))
  continuous_invFun := continuous_fst.prodMk (continuous_induced_rng.mpr
    (continuous_snd.comp ((paramBallPushComplex hR c v hv).symm.continuous.comp
      (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)))))

private lemma paramBallPushY_fst_aux {R : ℝ} (hR : 0 < R) (c v : C(I, ℂ))
    (hball : ∀ s : I, closedBall (c s) R ⊆ ({(0 : ℂ), 1}ᶜ : Set ℂ))
    (hv : ∀ s : I, ‖v s‖ < R) (q : I × TauCeti.ThricePuncturedSphere) :
    (paramBallPushY hR c v hball hv q).1 = q.1 := rfl

/-- `paramBallPushY` preserves the first coordinate `s : I`. -/
@[simp]
theorem paramBallPushY_fst {R : ℝ} (hR : 0 < R) (c v : C(I, ℂ))
    (hball : ∀ s : I, closedBall (c s) R ⊆ ({(0 : ℂ), 1}ᶜ : Set ℂ))
    (hv : ∀ s : I, ‖v s‖ < R) (q : I × TauCeti.ThricePuncturedSphere) :
    (paramBallPushY hR c v hball hv q).1 = q.1 :=
  paramBallPushY_fst_aux hR c v hball hv q

/-- On each time slice `s`, `paramBallPushY` acts in `ℂ` as `Homeomorph.normedBallPush`. -/
@[simp]
theorem paramBallPushY_snd_coe {R : ℝ} (hR : 0 < R) (c v : C(I, ℂ))
    (hball : ∀ s : I, closedBall (c s) R ⊆ ({(0 : ℂ), 1}ᶜ : Set ℂ))
    (hv : ∀ s : I, ‖v s‖ < R) (s : I) (y : TauCeti.ThricePuncturedSphere) :
    ((paramBallPushY hR c v hball hv (s, y)).2 : ℂ) =
      Homeomorph.normedBallPush (c s) hR (hv s) (y : ℂ) :=
  paramBallPushComplex_snd hR c v hv s (y : ℂ)

/-! ### 3. Binary-Subdivision Lifting Lemma -/

/-- Binary-subdivision lifting lemma simultaneously producing a compactly supported ambient isotopy
of `ℂ` fixing `{0, 1}`, a piecewise-linear path `γPL` within `R / 2` of `α (0, ·)`, and a
1-parameter level-preserving homeomorphism `Q : I × Y ≃ₜ I × Y` interpolating from `A.final` to
`id` when `α (1, ·)` is constant. -/
theorem binarySubdivisionLift (m : ℕ) {R : ℝ} (hR : 0 < R)
    (α : C(I × I, TauCeti.ThricePuncturedSphere))
    (hball : ∀ s t : I, closedBall (α (s, t) : ℂ) R ⊆ ({(0 : ℂ), 1}ᶜ : Set ℂ))
    (hstep : ∀ s t₁ t₂ : I, |(t₁ : ℝ) - (t₂ : ℝ)| ≤ (1 : ℝ) / (2 : ℝ) ^ m →
      ‖(α (s, t₁) : ℂ) - (α (s, t₂) : ℂ)‖ < R / 4) :
    ∃ (A : TauCeti.AmbientIsotopy ℂ)
      (Q : (I × TauCeti.ThricePuncturedSphere) ≃ₜ (I × TauCeti.ThricePuncturedSphere))
      (γPL : Path (α (0, 0)) (α (0, 1))),
      (∀ t : I, A.toContinuousMap (t, 0) = 0 ∧ A.toContinuousMap (t, 1) = 1) ∧
      (∃ M : ℝ, ∀ t : I, ∀ z : ℂ, M ≤ ‖z‖ → A.toContinuousMap (t, z) = z) ∧
      (∀ t : I, A.toContinuousMap (t, (α (0, 0) : ℂ)) = (γPL t : ℂ)) ∧
      (∀ t : I, ‖(α (0, t) : ℂ) - (γPL t : ℂ)‖ < R / 2) ∧
      (∀ s : I, ∀ y : TauCeti.ThricePuncturedSphere, (Q (s, y)).1 = s) ∧
      (∀ s : I, (Q (s, α (s, 0))).2 = α (s, 1)) ∧
      (∀ y : TauCeti.ThricePuncturedSphere, ((Q (0, y)).2 : ℂ) = A.finalHomeomorph (y : ℂ)) ∧
      ((∀ t : I, α (1, t) = α (1, 0)) →
        ∀ y : TauCeti.ThricePuncturedSphere, (Q (1, y)).2 = y) := by
  induction m generalizing α with
  | zero =>
    let c : C(I, ℂ) :=
      ⟨fun s => (α (s, 0) : ℂ),
        continuous_subtype_val.comp (α.continuous.comp (continuous_id.prodMk continuous_const))⟩
    let v : C(I, ℂ) :=
      ⟨fun s => (α (s, 1) : ℂ) - (α (s, 0) : ℂ),
        (continuous_subtype_val.comp
          (α.continuous.comp (continuous_id.prodMk continuous_const))).sub c.continuous⟩
    have hv_quarter : ∀ s : I, ‖v s‖ < R / 4 := fun s => by
      have h10 : |((1 : I) : ℝ) - ((0 : I) : ℝ)| ≤ (1 : ℝ) / (2 : ℝ) ^ (0 : ℕ) := by norm_num
      exact hstep s 1 0 h10
    have hv : ∀ s : I, ‖v s‖ < R := fun s => lt_trans (hv_quarter s) (by linarith)
    let A : TauCeti.AmbientIsotopy ℂ := Homeomorph.normedBallPushIsotopy (c 0) hR (hv 0)
    let Q : (I × Y) ≃ₜ (I × Y) := paramBallPushY hR c v (fun s => hball s 0) hv
    have hseg_mem : ∀ t : I, (c 0 + (t : ℝ) • v 0) ∈ ({(0 : ℂ), 1}ᶜ : Set ℂ) := by
      intro t
      apply hball 0 0
      rw [mem_closedBall, dist_eq_norm]
      change ‖c 0 + (t : ℝ) • v 0 - c 0‖ ≤ R
      rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg t.2.1]
      have h1 : (t : ℝ) * ‖v 0‖ ≤ 1 * ‖v 0‖ :=
        mul_le_mul_of_nonneg_right t.2.2 (norm_nonneg _)
      linarith [hv 0]
    let γPL : Path (α (0, 0)) (α (0, 1)) :=
      { toFun := fun t => ⟨c 0 + (t : ℝ) • v 0,
          ⟨fun h0 => hseg_mem t (Or.inl h0), fun h1 => hseg_mem t (Or.inr h1)⟩⟩
        continuous_toFun := continuous_induced_rng.mpr
          (continuous_const.add (continuous_subtype_val.smul continuous_const))
        source' := Subtype.ext (by simp [c])
        target' := Subtype.ext (by simp [c, v]) }
    refine ⟨A, Q, γPL, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro t
      have h0 : (0 : ℂ) ∉ closedBall (c 0) R := fun h => hball 0 0 h (Or.inl rfl)
      have h1 : (1 : ℂ) ∉ closedBall (c 0) R := fun h => hball 0 0 h (Or.inr rfl)
      rw [mem_closedBall, dist_eq_norm, not_le] at h0 h1
      constructor
      · simp only [A, Homeomorph.normedBallPushIsotopy_apply]
        have hle : 1 - ‖(0 : ℂ) - c 0‖ / R ≤ 0 := sub_nonpos.mpr ((one_le_div hR).mpr h0.le)
        rw [max_eq_right hle, mul_zero, zero_smul, add_zero]
      · simp only [A, Homeomorph.normedBallPushIsotopy_apply]
        have hle : 1 - ‖(1 : ℂ) - c 0‖ / R ≤ 0 := sub_nonpos.mpr ((one_le_div hR).mpr h1.le)
        rw [max_eq_right hle, mul_zero, zero_smul, add_zero]
    · refine ⟨‖c 0‖ + R, fun t z hz => ?_⟩
      simp only [A, Homeomorph.normedBallPushIsotopy_apply]
      have hdist : R ≤ ‖z - c 0‖ := by
        have htri := norm_sub_norm_le z (c 0)
        linarith
      have hle : 1 - ‖z - c 0‖ / R ≤ 0 := sub_nonpos.mpr ((one_le_div hR).mpr hdist)
      rw [max_eq_right hle, mul_zero, zero_smul, add_zero]
    · intro t
      simp only [A, Homeomorph.normedBallPushIsotopy_apply, c]
      simp [γPL, c]
    · intro t
      have ht0 : |(t : ℝ) - ((0 : I) : ℝ)| ≤ (1 : ℝ) / (2 : ℝ) ^ (0 : ℕ) := by
        simpa [abs_of_nonneg t.2.1] using t.2.2
      have hαt : ‖(α (0, t) : ℂ) - (α (0, 0) : ℂ)‖ < R / 4 := hstep 0 t 0 ht0
      have hγt : ‖(γPL t : ℂ) - (α (0, 0) : ℂ)‖ < R / 4 := by
        change ‖c 0 + (t : ℝ) • v 0 - c 0‖ < R / 4
        rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg t.2.1]
        have h1 : (t : ℝ) * ‖v 0‖ ≤ 1 * ‖v 0‖ :=
          mul_le_mul_of_nonneg_right t.2.2 (norm_nonneg _)
        linarith [hv_quarter 0]
      calc ‖(α (0, t) : ℂ) - (γPL t : ℂ)‖
          = ‖((α (0, t) : ℂ) - (α (0, 0) : ℂ)) - ((γPL t : ℂ) - (α (0, 0) : ℂ))‖ := by
            congr 1; abel
        _ ≤ ‖(α (0, t) : ℂ) - (α (0, 0) : ℂ)‖ + ‖(γPL t : ℂ) - (α (0, 0) : ℂ)‖ :=
            norm_sub_le _ _
        _ < R / 4 + R / 4 := add_lt_add hαt hγt
        _ = R / 2 := by ring
    · intro s y
      exact paramBallPushY_fst hR c v (fun s => hball s 0) hv (s, y)
    · intro s
      apply Subtype.ext
      rw [paramBallPushY_snd_coe]
      change Homeomorph.normedBallPush (c s) hR (hv s) (c s) = (α (s, 1) : ℂ)
      rw [Homeomorph.normedBallPush_center]
      simp [c, v]
    · intro y
      rw [paramBallPushY_snd_coe]
      rfl
    · intro hconst y
      apply Subtype.ext
      rw [paramBallPushY_snd_coe, Homeomorph.normedBallPush_apply]
      have hv1 : v 1 = 0 := by
        change (α (1, 1) : ℂ) - (α (1, 0) : ℂ) = 0
        rw [hconst 1, sub_self]
      rw [hv1, smul_zero, add_zero]
  | succ m ih =>
    let halfL : I → I := fun t => ⟨(t : ℝ) / 2, by constructor <;> linarith [t.2.1, t.2.2]⟩
    let halfR : I → I := fun t => ⟨((t : ℝ) + 1) / 2, by constructor <;> linarith [t.2.1, t.2.2]⟩
    have hL_cont : Continuous halfL :=
      continuous_induced_rng.mpr (continuous_subtype_val.div_const 2)
    have hR_cont : Continuous halfR :=
      continuous_induced_rng.mpr ((continuous_subtype_val.add continuous_const).div_const 2)
    let αL : C(I × I, Y) :=
      ⟨fun q => α (q.1, halfL q.2),
        α.continuous.comp (continuous_fst.prodMk (hL_cont.comp continuous_snd))⟩
    let αR : C(I × I, Y) :=
      ⟨fun q => α (q.1, halfR q.2),
        α.continuous.comp (continuous_fst.prodMk (hR_cont.comp continuous_snd))⟩
    have hstepL : ∀ s t₁ t₂ : I, |(t₁ : ℝ) - (t₂ : ℝ)| ≤ (1 : ℝ) / (2 : ℝ) ^ m →
        ‖(αL (s, t₁) : ℂ) - (αL (s, t₂) : ℂ)‖ < R / 4 := by
      intro s t₁ t₂ ht
      apply hstep s (halfL t₁) (halfL t₂)
      have heq : ((halfL t₁ : I) : ℝ) - ((halfL t₂ : I) : ℝ) = ((t₁ : ℝ) - (t₂ : ℝ)) / 2 := by
        change (t₁ : ℝ) / 2 - (t₂ : ℝ) / 2 = _
        ring
      rw [heq, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      calc |(t₁ : ℝ) - (t₂ : ℝ)| / 2 ≤ ((1 : ℝ) / (2 : ℝ) ^ m) / 2 := by linarith
        _ = (1 : ℝ) / (2 : ℝ) ^ (m + 1) := by rw [pow_succ]; ring
    have hstepR : ∀ s t₁ t₂ : I, |(t₁ : ℝ) - (t₂ : ℝ)| ≤ (1 : ℝ) / (2 : ℝ) ^ m →
        ‖(αR (s, t₁) : ℂ) - (αR (s, t₂) : ℂ)‖ < R / 4 := by
      intro s t₁ t₂ ht
      apply hstep s (halfR t₁) (halfR t₂)
      have heq : ((halfR t₁ : I) : ℝ) - ((halfR t₂ : I) : ℝ) = ((t₁ : ℝ) - (t₂ : ℝ)) / 2 := by
        change ((t₁ : ℝ) + 1) / 2 - ((t₂ : ℝ) + 1) / 2 = _
        ring
      rw [heq, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      calc |(t₁ : ℝ) - (t₂ : ℝ)| / 2 ≤ ((1 : ℝ) / (2 : ℝ) ^ m) / 2 := by linarith
        _ = (1 : ℝ) / (2 : ℝ) ^ (m + 1) := by rw [pow_succ]; ring
    obtain ⟨AL, QL, γL, hAL_fix, ⟨ML, hML⟩, hAL_tr, hγL_dist, hQL_fst, hQL_end, hQL_0, hQL_1⟩ :=
      ih αL (fun s t => hball s (halfL t)) hstepL
    obtain ⟨AR, QR, γR, hAR_fix, ⟨MR, hMR⟩, hAR_tr, hγR_dist, hQR_fst, hQR_end, hQR_0, hQR_1⟩ :=
      ih αR (fun s t => hball s (halfR t)) hstepR
    have hhalf_eq : halfL 1 = halfR 0 := by
      apply Subtype.ext
      norm_num [halfL, halfR]
    have hmid : ∀ s : I, αL (s, 1) = αR (s, 0) := fun s => by
      change α (s, halfL 1) = α (s, halfR 0)
      rw [hhalf_eq]
    have h00 : αL (0, 0) = α (0, 0) := by
      change α (0, halfL 0) = α (0, 0)
      congr 2
      apply Subtype.ext
      norm_num [halfL]
    have h01 : αR (0, 1) = α (0, 1) := by
      change α (0, halfR 1) = α (0, 1)
      congr 2
      apply Subtype.ext
      norm_num [halfR]
    let γL' : Path (α (0, 0)) (αR (0, 0)) := γL.cast h00.symm (hmid 0).symm
    let γR' : Path (αR (0, 0)) (α (0, 1)) := γR.cast rfl h01.symm
    let γPL : Path (α (0, 0)) (α (0, 1)) := γL'.trans γR'
    refine ⟨concatAmbientIsotopy AL AR, QL.trans QR, γPL, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro t
      rw [concatAmbientIsotopy_apply_eq, concatAmbientIsotopy_apply_eq,
        (hAL_fix (clampLeft t)).1, (hAR_fix (clampRight t)).1,
        (hAL_fix (clampLeft t)).2, (hAR_fix (clampRight t)).2]
      exact ⟨rfl, rfl⟩
    · refine ⟨max ML MR, fun t z hz => ?_⟩
      rw [concatAmbientIsotopy_apply_eq, hML _ _ ((le_max_left _ _).trans hz),
        hMR _ _ ((le_max_right _ _).trans hz)]
    · intro t
      rw [concatAmbientIsotopy_apply_eq]
      change _ = ((γL'.trans γR') t : ℂ)
      rw [Path.trans_apply]
      split_ifs with ht
      · rw [clampRight_of_le_half ht, AR.map_zero_left]
        let u : I := ⟨2 * (t : ℝ), (unitInterval.mul_pos_mem_iff zero_lt_two).2 ⟨t.2.1, ht⟩⟩
        have hcl : clampLeft t = u := Subtype.ext (clampLeft_of_le_half ht)
        have h00c : (α (0, 0) : ℂ) = (αL (0, 0) : ℂ) := congrArg Subtype.val h00.symm
        rw [hcl, h00c, hAL_tr u]
        rfl
      · have ht' : 1 / 2 ≤ (t : ℝ) := le_of_not_ge ht
        rw [clampLeft_of_half_le ht']
        have h00c : (α (0, 0) : ℂ) = (αL (0, 0) : ℂ) := congrArg Subtype.val h00.symm
        have hAL1 : AL.toContinuousMap (1, (α (0, 0) : ℂ)) = (αR (0, 0) : ℂ) := by
          rw [h00c, hAL_tr 1, γL.target, hmid 0]
        rw [hAL1]
        let u : I := ⟨2 * (t : ℝ) - 1,
          unitInterval.two_mul_sub_one_mem_iff.2 ⟨ht', t.2.2⟩⟩
        have hcr : clampRight t = u := Subtype.ext (clampRight_of_half_le ht')
        rw [hcr, hAR_tr u]
        rfl
    · intro t
      change ‖(α (0, t) : ℂ) - ((γL'.trans γR') t : ℂ)‖ < R / 2
      rw [Path.trans_apply]
      split_ifs with ht
      · let u : I := ⟨2 * (t : ℝ), (unitInterval.mul_pos_mem_iff zero_lt_two).2 ⟨t.2.1, ht⟩⟩
        have htu : halfL u = t := by
          apply Subtype.ext
          change (2 * (t : ℝ)) / 2 = (t : ℝ)
          ring
        have hαeq : α (0, t) = αL (0, u) := by
          change α (0, t) = α (0, halfL u)
          rw [htu]
        rw [hαeq]
        exact hγL_dist u
      · have ht' : 1 / 2 ≤ (t : ℝ) := le_of_not_ge ht
        let u : I := ⟨2 * (t : ℝ) - 1,
          unitInterval.two_mul_sub_one_mem_iff.2 ⟨ht', t.2.2⟩⟩
        have htu : halfR u = t := by
          apply Subtype.ext
          change (2 * (t : ℝ) - 1 + 1) / 2 = (t : ℝ)
          ring
        have hαeq : α (0, t) = αR (0, u) := by
          change α (0, t) = α (0, halfR u)
          rw [htu]
        rw [hαeq]
        exact hγR_dist u
    · intro s y
      change (QR (QL (s, y))).1 = s
      have h1 : QL (s, y) = (s, (QL (s, y)).2) := Prod.ext (hQL_fst s y) rfl
      rw [h1, hQR_fst]
    · intro s
      change (QR (QL (s, α (s, 0)))).2 = α (s, 1)
      have hs0 : α (s, 0) = αL (s, 0) := by
        change α (s, 0) = α (s, halfL 0)
        congr 2; apply Subtype.ext; norm_num [halfL]
      have hs1 : αR (s, 1) = α (s, 1) := by
        change α (s, halfR 1) = α (s, 1)
        congr 2; apply Subtype.ext; norm_num [halfR]
      rw [hs0]
      have h1 : QL (s, αL (s, 0)) = (s, αR (s, 0)) := by
        refine Prod.ext (hQL_fst _ _) ?_
        rw [hQL_end, hmid]
      rw [h1, hQR_end, hs1]
    · intro y
      change ((QR (QL (0, y))).2 : ℂ) = (concatAmbientIsotopy AL AR).finalHomeomorph (y : ℂ)
      have h1 : QL (0, y) = (0, (QL (0, y)).2) := Prod.ext (hQL_fst 0 y) rfl
      rw [h1, hQR_0, hQL_0, concatAmbientIsotopy_finalHomeomorph]
    · intro hconst y
      change (QR (QL (1, y))).2 = y
      have hcL : ∀ t : I, αL (1, t) = αL (1, 0) := fun t => by
        change α (1, halfL t) = α (1, halfL 0)
        rw [hconst (halfL t), hconst (halfL 0)]
      have hcR : ∀ t : I, αR (1, t) = αR (1, 0) := fun t => by
        change α (1, halfR t) = α (1, halfR 0)
        rw [hconst (halfR t), hconst (halfR 0)]
      have h1 : QL (1, y) = (1, y) := Prod.ext (hQL_fst 1 y) (hQL_1 hcL y)
      rw [h1, hQR_1 hcR y]

/-- Extract a uniform safe ball radius and binary subdivision depth for a continuous map
`α : C(I × I, TauCeti.ThricePuncturedSphere)`. -/
theorem exists_radius_and_depth (α : C(I × I, TauCeti.ThricePuncturedSphere)) :
    ∃ (R : ℝ) (m : ℕ), 0 < R ∧
      (∀ s t : I, closedBall (α (s, t) : ℂ) R ⊆ ({(0 : ℂ), 1}ᶜ : Set ℂ)) ∧
      (∀ s t₁ t₂ : I, |(t₁ : ℝ) - (t₂ : ℝ)| ≤ (1 : ℝ) / (2 : ℝ) ^ m →
        ‖(α (s, t₁) : ℂ) - (α (s, t₂) : ℂ)‖ < R / 4) := by
  let g : I × I → ℝ := fun q => min ‖(α q : ℂ)‖ ‖(α q : ℂ) - 1‖
  have hg_cont : Continuous g :=
    (continuous_norm.comp (continuous_subtype_val.comp α.continuous)).min
      (continuous_norm.comp ((continuous_subtype_val.comp α.continuous).sub continuous_const))
  have hne : (univ : Set (I × I)).Nonempty := ⟨(0, 0), mem_univ _⟩
  obtain ⟨q₀, -, hmin⟩ := isCompact_univ.exists_isMinOn hne hg_cont.continuousOn
  have hg_pos : 0 < g q₀ := by
    refine lt_min ?_ ?_
    · exact norm_pos_iff.mpr (α q₀).2.1
    · exact norm_pos_iff.mpr (sub_ne_zero.mpr (α q₀).2.2)
  set R : ℝ := g q₀ / 2 with hR_def
  have hR : 0 < R := half_pos hg_pos
  have hball : ∀ s t : I, closedBall (α (s, t) : ℂ) R ⊆ ({(0 : ℂ), 1}ᶜ : Set ℂ) := by
    intro s t z hz h01
    have hle : g q₀ ≤ g (s, t) := hmin (mem_univ (s, t))
    rw [mem_closedBall, dist_eq_norm] at hz
    rcases h01 with rfl | rfl
    · have h0 : g q₀ ≤ ‖(α (s, t) : ℂ)‖ := hle.trans (min_le_left _ _)
      have hnorm : ‖(0 : ℂ) - (α (s, t) : ℂ)‖ = ‖(α (s, t) : ℂ)‖ := by simp
      linarith [hR_def]
    · have h1 : g q₀ ≤ ‖(α (s, t) : ℂ) - 1‖ := hle.trans (min_le_right _ _)
      have hnorm : ‖(1 : ℂ) - (α (s, t) : ℂ)‖ = ‖(α (s, t) : ℂ) - 1‖ := norm_sub_rev _ _
      linarith [hR_def]
  have huc : UniformContinuous (fun q : I × I => (α q : ℂ)) :=
    CompactSpace.uniformContinuous_of_continuous (continuous_subtype_val.comp α.continuous)
  rw [Metric.uniformContinuous_iff] at huc
  obtain ⟨δ, hδ, hδ_bound⟩ := huc (R / 4) (by linarith)
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one hδ (by norm_num : (1 / 2 : ℝ) < 1)
  refine ⟨R, m, hR, hball, fun s t₁ t₂ ht => ?_⟩
  have hpow : (1 : ℝ) / (2 : ℝ) ^ m = (1 / 2 : ℝ) ^ m := by
    rw [one_div_pow]
  have hdist : dist (s, t₁) (s, t₂) < δ := by
    rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, Subtype.dist_eq, Real.dist_eq]
    linarith
  simpa only [dist_eq_norm] using hδ_bound hdist

/-! ### 4. Extension of Bounded-Support Isotopies to `OnePoint ℂ` -/

private def extendBoundedFun (A : TauCeti.AmbientIsotopy ℂ) (p : I × OnePoint ℂ) : OnePoint ℂ :=
  OnePoint.rec OnePoint.infty (fun z : ℂ => (A.toContinuousMap (p.1, z) : OnePoint ℂ)) p.2

private lemma continuous_extendBoundedFun (A : TauCeti.AmbientIsotopy ℂ)
    {M : ℝ} (hM : ∀ t : I, ∀ z : ℂ, M ≤ ‖z‖ → A.toContinuousMap (t, z) = z) :
    Continuous (extendBoundedFun A) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨t₀, w₀⟩
  induction w₀ using OnePoint.rec with
  | coe z₀ =>
    have hopen : IsOpen (univ ×ˢ (range ((↑) : ℂ → OnePoint ℂ)) : Set (I × OnePoint ℂ)) :=
      isOpen_univ.prod OnePoint.isOpen_range_coe
    have hmem : (t₀, (z₀ : OnePoint ℂ)) ∈
        (univ ×ˢ (range ((↑) : ℂ → OnePoint ℂ)) : Set (I × OnePoint ℂ)) :=
      ⟨mem_univ _, ⟨z₀, rfl⟩⟩
    have hpair_oe : IsOpenEmbedding (fun p : I × ℂ => (p.1, (p.2 : OnePoint ℂ))) :=
      IsOpenEmbedding.id.prodMap OnePoint.isOpenEmbedding_coe
    let e := hpair_oe.homeomorphImage univ
    have himg : (fun p : I × ℂ => (p.1, (p.2 : OnePoint ℂ))) '' univ =
        (univ ×ˢ (range ((↑) : ℂ → OnePoint ℂ)) : Set (I × OnePoint ℂ)) := by
      ext ⟨t, w⟩
      simp
    let eU : I × ℂ ≃ₜ ↥(univ ×ˢ (range ((↑) : ℂ → OnePoint ℂ)) : Set (I × OnePoint ℂ)) :=
      (Homeomorph.Set.univ _).symm.trans (e.trans (Homeomorph.setCongr himg))
    have hF_on : ContinuousOn (extendBoundedFun A)
        (univ ×ˢ (range ((↑) : ℂ → OnePoint ℂ))) := by
      rw [continuousOn_iff_continuous_domRestrict]
      have hcomp : ((univ ×ˢ (range ((↑) : ℂ → OnePoint ℂ))).domRestrict (extendBoundedFun A)) =
          (fun p : I × ℂ => (A.toContinuousMap p : OnePoint ℂ)) ∘ eU.symm := by
        funext ⟨⟨t, w⟩, htw⟩
        rcases htw.2 with ⟨z, rfl⟩
        have heq : eU (t, z) = ⟨(t, (z : OnePoint ℂ)), mem_univ _, ⟨z, rfl⟩⟩ := rfl
        have hsym : eU.symm ⟨(t, (z : OnePoint ℂ)), mem_univ _, ⟨z, rfl⟩⟩ = (t, z) :=
          eU.symm_apply_eq.mpr heq.symm
        change extendBoundedFun A (t, (z : OnePoint ℂ)) =
          (A.toContinuousMap (eU.symm ⟨(t, (z : OnePoint ℂ)), mem_univ _, ⟨z, rfl⟩⟩) : OnePoint ℂ)
        rw [hsym]
        rfl
      rw [hcomp]
      exact (OnePoint.continuous_coe.comp A.continuous).comp eU.symm.continuous
    exact hF_on.continuousAt (hopen.mem_nhds hmem)
  | infty =>
    rw [ContinuousAt, show extendBoundedFun A (t₀, OnePoint.infty) = OnePoint.infty from rfl,
      _root_.tendsto_nhds]
    intro U hUo hinfU
    have hK_comp : IsCompact (((↑) : ℂ → OnePoint ℂ) ⁻¹' Uᶜ) :=
      ((OnePoint.isOpen_iff_of_mem hinfU).mp hUo).2
    obtain ⟨R₁, hR₁⟩ := hK_comp.isBounded.subset_closedBall (0 : ℂ)
    let R₂ : ℝ := max M R₁
    let W : Set (OnePoint ℂ) := (((↑) : ℂ → OnePoint ℂ) '' closedBall (0 : ℂ) R₂)ᶜ
    have hWo : IsOpen W :=
      OnePoint.isOpen_compl_image_coe.mpr ⟨isClosed_closedBall, isCompact_closedBall _ _⟩
    have hinfW : (OnePoint.infty : OnePoint ℂ) ∈ W := OnePoint.infty_notMem_image_coe
    filter_upwards [(isOpen_univ.prod hWo).mem_nhds ⟨mem_univ t₀, hinfW⟩] with p hp
    rcases p with ⟨t, w⟩
    induction w using OnePoint.rec with
    | infty => exact hinfU
    | coe z =>
      have hz_not : z ∉ closedBall (0 : ℂ) R₂ := fun hz => hp.2 ⟨z, hz, rfl⟩
      rw [mem_closedBall, dist_zero_right, not_le] at hz_not
      have hMz : M ≤ ‖z‖ := (le_max_left M R₁).trans hz_not.le
      change (A.toContinuousMap (t, z) : OnePoint ℂ) ∈ U
      rw [hM t z hMz]
      by_contra hzU
      have hzR₁ : z ∈ closedBall (0 : ℂ) R₁ := hR₁ hzU
      rw [mem_closedBall, dist_zero_right] at hzR₁
      linarith [le_max_right M R₁]

private lemma bijective_extendBoundedFun_total (A : TauCeti.AmbientIsotopy ℂ) :
    Function.Bijective (fun p : I × OnePoint ℂ => (p.1, extendBoundedFun A p)) := by
  constructor
  · rintro ⟨t₁, w₁⟩ ⟨t₂, w₂⟩ hEq
    rcases Prod.mk.inj hEq with ⟨rfl, hF⟩
    induction w₁ using OnePoint.rec with
    | infty =>
      induction w₂ using OnePoint.rec with
      | infty => rfl
      | coe z₂ => exact absurd hF (OnePoint.coe_ne_infty _).symm
    | coe z₁ =>
      induction w₂ using OnePoint.rec with
      | infty => exact absurd hF (OnePoint.coe_ne_infty _)
      | coe z₂ =>
        have hz : A.toContinuousMap (t₁, z₁) = A.toContinuousMap (t₁, z₂) :=
          OnePoint.coe_eq_coe.mp hF
        have hslice : A.homeomorph t₁ z₁ = A.homeomorph t₁ z₂ := by
          simpa [TauCeti.AmbientIsotopy.homeomorph_apply] using hz
        exact Prod.ext rfl (congrArg ((↑) : ℂ → OnePoint ℂ) ((A.homeomorph t₁).injective hslice))
  · rintro ⟨t, w⟩
    induction w using OnePoint.rec with
    | infty => exact ⟨(t, OnePoint.infty), rfl⟩
    | coe z =>
      obtain ⟨z₀, hz₀⟩ := (A.homeomorph t).surjective z
      refine ⟨(t, (z₀ : OnePoint ℂ)), Prod.ext rfl ?_⟩
      change (A.toContinuousMap (t, z₀) : OnePoint ℂ) = (z : OnePoint ℂ)
      simpa [TauCeti.AmbientIsotopy.homeomorph_apply] using
        congrArg ((↑) : ℂ → OnePoint ℂ) hz₀

/-- Extend an ambient isotopy of `ℂ` that fixes `{z | M ≤ ‖z‖}` to an ambient isotopy of
`OnePoint ℂ` fixing `∞`. -/
def extendBoundedIsotopy (A : TauCeti.AmbientIsotopy ℂ)
    {M : ℝ} (hM : ∀ t : I, ∀ z : ℂ, M ≤ ‖z‖ → A.toContinuousMap (t, z) = z) :
    TauCeti.AmbientIsotopy (OnePoint ℂ) where
  toFun := extendBoundedFun A
  continuous_toFun := continuous_extendBoundedFun A hM
  map_zero_left' w := by
    induction w using OnePoint.rec with
    | infty => rfl
    | coe z => exact congrArg ((↑) : ℂ → OnePoint ℂ) (A.map_zero_left z)
  isHomeomorph_total' := by
    let H : (I × OnePoint ℂ) ≃ₜ (I × OnePoint ℂ) :=
      (continuous_fst.prodMk (continuous_extendBoundedFun A hM)).homeoOfEquivCompactToT2
        (f := Equiv.ofBijective _ (bijective_extendBoundedFun_total A))
    exact H.isHomeomorph

private lemma extendBoundedIsotopy_coe_aux (A : TauCeti.AmbientIsotopy ℂ)
    {M : ℝ} (hM : ∀ t : I, ∀ z : ℂ, M ≤ ‖z‖ → A.toContinuousMap (t, z) = z)
    (t : I) (z : ℂ) :
    (extendBoundedIsotopy A hM).toContinuousMap (t, (z : OnePoint ℂ)) =
      (A.toContinuousMap (t, z) : OnePoint ℂ) := rfl

/-- On finite points `z : ℂ`, `extendBoundedIsotopy` agrees with `A`. -/
@[simp]
theorem extendBoundedIsotopy_coe (A : TauCeti.AmbientIsotopy ℂ)
    {M : ℝ} (hM : ∀ t : I, ∀ z : ℂ, M ≤ ‖z‖ → A.toContinuousMap (t, z) = z)
    (t : I) (z : ℂ) :
    (extendBoundedIsotopy A hM).toContinuousMap (t, (z : OnePoint ℂ)) =
      (A.toContinuousMap (t, z) : OnePoint ℂ) :=
  extendBoundedIsotopy_coe_aux A hM t z

private lemma extendBoundedIsotopy_infty_aux (A : TauCeti.AmbientIsotopy ℂ)
    {M : ℝ} (hM : ∀ t : I, ∀ z : ℂ, M ≤ ‖z‖ → A.toContinuousMap (t, z) = z)
    (t : I) :
    (extendBoundedIsotopy A hM).toContinuousMap (t, OnePoint.infty) = OnePoint.infty := rfl

/-- `extendBoundedIsotopy` fixes `OnePoint.infty` at all times. -/
@[simp]
theorem extendBoundedIsotopy_infty (A : TauCeti.AmbientIsotopy ℂ)
    {M : ℝ} (hM : ∀ t : I, ∀ z : ℂ, M ≤ ‖z‖ → A.toContinuousMap (t, z) = z)
    (t : I) :
    (extendBoundedIsotopy A hM).toContinuousMap (t, OnePoint.infty) = OnePoint.infty :=
  extendBoundedIsotopy_infty_aux A hM t

end LowComplexityPointPush

end
