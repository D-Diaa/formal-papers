module

public import PaperLib.Topology.Circle.MapDegree
public import PaperLib.Topology.SurfaceMappingClass.CurveSystem.Basic
public import PaperLib.Topology.SurfaceMappingClass.DehnTwist

import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Topology.Homotopy.AmbientIsotopyConj

/-!
# Circle Projections, Transverse Bicollars, and Geometric Intersection Lower Bounds

Domain-agnostic circle-projection lower bounds on geometric intersection numbers, exact equality
criteria, essentiality of curves with nonzero projected circle degree, and the `TransverseBicollar`
bundle with its Pontryagin--Thom collapse map `circleProj` and bridges to `IsAnnularCollar`.

## Main declarations

- `ContinuousMap.natAbs_circleDegree_le_encard_preimage`,
  `ContinuousMap.natAbs_circleDegree_le_ncard_preimage`
- `TopologicalSpace.circleRestrict`, `TopologicalSpace.circleProjDegreeAbs`,
  `TopologicalSpace.isEssentialSimpleClosedCurve_of_circleDegree_ne_zero`,
  `TopologicalSpace.natAbs_circleDegree_le_encard_inter`,
  `TopologicalSpace.circleDegree_natAbs_le_geomIntersectionNum`,
  `TopologicalSpace.geomIntersectionNum_eq_natAbs_circleDegree_of_encard_le`,
  `TopologicalSpace.geomIntersectionNum_eq_encard_of_encard_le_circleDegree`
- `TopologicalSpace.TransverseBicollar`, `TopologicalSpace.TransverseBicollar.circleProj`,
  `TopologicalSpace.TransverseBicollar.circleProj_preimage_neg_one`,
  `TopologicalSpace.TransverseBicollar.circleDegree_natAbs_le_geomIntersectionNum`,
  `TopologicalSpace.TransverseBicollar.geomIntersectionNum_eq_of_encard_le`,
  `TopologicalSpace.TransverseBicollar.ofAnnularCollar`,
  `TopologicalSpace.TransverseBicollar.toAnnularCollar`
-/

public section

noncomputable section

open Real Set Topology
open scoped unitInterval

/-! ### 1. Pure Circle Fiber Cardinality Lower Bound -/

namespace ContinuousMap

private lemma exists_apply_ne_of_circleDegree_ne_zero {f : C(Circle, Circle)}
    (hd : f.circleDegree ≠ 0) (w₀ : Circle) : ∃ z₀ : Circle, f z₀ ≠ w₀ := by
  by_contra h; push Not at h
  have hconst : f = ContinuousMap.const Circle w₀ := ContinuousMap.ext h
  rw [hconst, circleDegree_const] at hd; exact hd rfl

private lemma circle_exp_injective_on_Ioo {t₀ x y : ℝ}
    (hx : x ∈ Ioo t₀ (t₀ + 2 * π)) (hy : y ∈ Ioo t₀ (t₀ + 2 * π))
    (hxy : Circle.exp x = Circle.exp y) : x = y := by
  obtain ⟨k, hk⟩ := Circle.exp_eq_exp.mp hxy; have hpi : 0 < 2 * π := by positivity
  have hk0 : k = 0 := by
    have h1 : (-1 : ℤ) < k := by
      exact_mod_cast (by nlinarith [hx.1, hx.2, hy.1, hy.2] : (-1 : ℝ) < k)
    have h2 : k < (1 : ℤ) := by
      exact_mod_cast (by nlinarith [hx.1, hx.2, hy.1, hy.2] : (k : ℝ) < 1)
    omega
  rw [hk0, Int.cast_zero, zero_mul, add_zero] at hk; exact hk

/-- **Circle fiber lower bound**: every continuous self-map `f : C(Circle, Circle)` attains every
point `w₀ : Circle` at least `f.circleDegree.natAbs` times. -/
theorem natAbs_circleDegree_le_encard_preimage (f : C(Circle, Circle)) (w₀ : Circle) :
    (f.circleDegree.natAbs : ℕ∞) ≤ (f ⁻¹' {w₀}).encard := by
  by_cases hd0 : f.circleDegree = 0; · simp [hd0]
  obtain ⟨z₀, hz₀⟩ := exists_apply_ne_of_circleDegree_ne_zero hd0 w₀
  obtain ⟨t₀, ht₀⟩ := Circle.exp_surjective z₀; obtain ⟨α₀, hα₀⟩ := Circle.exp_surjective w₀
  obtain ⟨F, hF⟩ := f.exists_isCircleLift; have hpi : 0 < 2 * π := by positivity
  have hnot_int : ∀ m : ℤ, F t₀ - α₀ ≠ m * (2 * π) := fun m hm ↦ hz₀ <| by
    rw [← ht₀, ← hF.exp_eq t₀, show F t₀ = α₀ + m * (2 * π) by linarith,
      Circle.exp_eq_exp.mpr ⟨m, rfl⟩, hα₀]
  set m : ℤ := Int.floor ((F t₀ - α₀) / (2 * π))
  have hm_lt : (m : ℝ) * (2 * π) < F t₀ - α₀ :=
    lt_of_le_of_ne ((le_div_iff₀ hpi).mp (Int.floor_le _)) (Ne.symm (hnot_int m))
  have hm_add_gt : F t₀ - α₀ < ((m : ℝ) + 1) * (2 * π) :=
    (div_lt_iff₀ hpi).mp (Int.lt_floor_add_one _)
  have hper : F (t₀ + 2 * π) = F t₀ + f.circleDegree * (2 * π) := hF.add_two_pi t₀
  let y : Fin f.circleDegree.natAbs → ℝ := fun j ↦
    if 0 < f.circleDegree then α₀ + ((m : ℝ) + (j.1 : ℝ) + 1) * (2 * π)
    else α₀ + ((m : ℝ) - (j.1 : ℝ)) * (2 * π)
  have hy_ivt : ∀ j : Fin f.circleDegree.natAbs,
      ∃ t ∈ Ioo t₀ (t₀ + 2 * π), F t = y j := fun j ↦ by
    have hj1 : (j.1 : ℝ) + 1 ≤ (f.circleDegree.natAbs : ℝ) := by exact_mod_cast j.2
    have hj0 : (0 : ℝ) ≤ (j.1 : ℝ) := Nat.cast_nonneg _
    rcases lt_trichotomy f.circleDegree 0 with hneg | hzero | hpos
    · have hnat : (f.circleDegree : ℝ) = -(f.circleDegree.natAbs : ℝ) := by
        exact_mod_cast (show f.circleDegree = -(f.circleDegree.natAbs : ℤ) by omega)
      have hy_val : y j = α₀ + ((m : ℝ) - (j.1 : ℝ)) * (2 * π) := by simp [y, not_lt.mpr hneg.le]
      have hlo : F (t₀ + 2 * π) < y j := by rw [hper, hnat, hy_val]; nlinarith
      have hhi : y j < F t₀ := by rw [hy_val]; nlinarith
      obtain ⟨t, ht_icc, hft⟩ := intermediate_value_Icc' (show t₀ ≤ t₀ + 2 * π by linarith)
        hF.continuous.continuousOn ⟨hlo.le, hhi.le⟩
      exact ⟨t, ⟨lt_of_le_of_ne ht_icc.1 (fun h ↦ by rw [← h] at hft; linarith),
        lt_of_le_of_ne ht_icc.2 (fun h ↦ by rw [h] at hft; linarith)⟩, hft⟩
    · exact absurd hzero hd0
    · have hnat' : (f.circleDegree.natAbs : ℤ) = f.circleDegree := Int.natAbs_of_nonneg hpos.le
      have hnat : (f.circleDegree : ℝ) = (f.circleDegree.natAbs : ℝ) := by
        conv_lhs => rw [← hnat']
        rw [Int.cast_natCast]
      have hy_val : y j = α₀ + ((m : ℝ) + (j.1 : ℝ) + 1) * (2 * π) := by simp [y, hpos]
      have hlo : F t₀ < y j := by rw [hy_val]; nlinarith
      have hhi : y j < F (t₀ + 2 * π) := by rw [hper, hnat, hy_val]; nlinarith
      obtain ⟨t, ht_icc, hft⟩ := intermediate_value_Icc (show t₀ ≤ t₀ + 2 * π by linarith)
        hF.continuous.continuousOn ⟨hlo.le, hhi.le⟩
      exact ⟨t, ⟨lt_of_le_of_ne ht_icc.1 (fun h ↦ by rw [← h] at hft; linarith),
        lt_of_le_of_ne ht_icc.2 (fun h ↦ by rw [h] at hft; linarith)⟩, hft⟩
  choose t ht_mem ht_eq using hy_ivt
  let emb : Fin f.circleDegree.natAbs → Circle := fun j ↦ Circle.exp (t j)
  have hemb_mem : ∀ j, emb j ∈ f ⁻¹' {w₀} := fun j ↦ by
    change f (Circle.exp (t j)) = w₀
    rw [← hF.exp_eq (t j), ht_eq j]; dsimp only [y]; split_ifs
    · rw [show α₀ + ((m : ℝ) + (j.1 : ℝ) + 1) * (2 * π) =
          α₀ + ((m + (j.1 : ℤ) + 1 : ℤ) : ℝ) * (2 * π) by push_cast; ring,
        Circle.exp_eq_exp.mpr ⟨m + (j.1 : ℤ) + 1, rfl⟩, hα₀]
    · rw [show α₀ + ((m : ℝ) - (j.1 : ℝ)) * (2 * π) =
          α₀ + ((m - (j.1 : ℤ) : ℤ) : ℝ) * (2 * π) by push_cast; ring,
        Circle.exp_eq_exp.mpr ⟨m - (j.1 : ℤ), rfl⟩, hα₀]
  have hemb_inj : Function.Injective emb := fun i j hij ↦ by
    have hyij : y i = y j := (ht_eq i).symm.trans
      (congrArg F (circle_exp_injective_on_Ioo (ht_mem i) (ht_mem j) hij) |>.trans (ht_eq j))
    dsimp only [y] at hyij
    have hreal : (i.1 : ℝ) = (j.1 : ℝ) := by
      split_ifs at hyij with hpos
      · linarith [(mul_eq_zero.mp (by linarith :
          ((i.1 : ℝ) - (j.1 : ℝ)) * (2 * π) = 0)).resolve_right hpi.ne']
      · linarith [(mul_eq_zero.mp (by linarith :
          ((i.1 : ℝ) - (j.1 : ℝ)) * (2 * π) = 0)).resolve_right hpi.ne']
    exact Fin.ext (by exact_mod_cast hreal)
  calc (f.circleDegree.natAbs : ℕ∞)
      = (Set.univ : Set (Fin f.circleDegree.natAbs)).encard := by simp
    _ = (Set.range emb).encard := (hemb_inj.encard_image Set.univ).symm.trans (by simp)
    _ ≤ (f ⁻¹' {w₀}).encard := Set.encard_le_encard (by rintro _ ⟨j, rfl⟩; exact hemb_mem j)

/-- Finite-fiber natural-number version of `natAbs_circleDegree_le_encard_preimage`. -/
theorem natAbs_circleDegree_le_ncard_preimage (f : C(Circle, Circle)) (w₀ : Circle)
    (hfin : (f ⁻¹' {w₀}).Finite) : f.circleDegree.natAbs ≤ (f ⁻¹' {w₀}).ncard := by
  have hle := natAbs_circleDegree_le_encard_preimage f w₀
  rw [← hfin.cast_ncard_eq] at hle; exact Nat.cast_le.mp hle

end ContinuousMap

/-! ### 2. Domain-Agnostic Circle-Projection Essentiality and Intersection Lower Bounds -/

namespace TopologicalSpace

section CircleProjectionBounds
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- Restriction of a circle-valued map `p : C(X, Circle)` along a parametrized simple closed
curve `φ : Circle ≃ₜ C`. -/
@[expose] def circleRestrict (p : C(X, Circle)) {C : Set X} (φ : Circle ≃ₜ C) :
    C(Circle, Circle) :=
  p.comp ((⟨Subtype.val, continuous_subtype_val⟩ : C(C, X)).comp (φ : C(Circle, C)))

/-- Definitional unfolding of `circleRestrict`. -/
theorem circleRestrict_def (p : C(X, Circle)) {C : Set X} (φ : Circle ≃ₜ C) :
    circleRestrict p φ =
      p.comp ((⟨Subtype.val, continuous_subtype_val⟩ : C(C, X)).comp (φ : C(Circle, C))) := rfl

/-- Pointwise evaluation of `circleRestrict`. -/
@[simp, grind =]
theorem circleRestrict_apply (p : C(X, Circle)) {C : Set X} (φ : Circle ≃ₜ C) (z : Circle) :
    circleRestrict p φ z = p (φ z) := rfl

/-- The absolute mapping degree `(circleRestrict p φ).circleDegree.natAbs` is independent of the
choice of curve parametrization `φ : Circle ≃ₜ C`. -/
theorem natAbs_circleDegree_circleRestrict_eq (p : C(X, Circle)) {C : Set X}
    (φ₁ φ₂ : Circle ≃ₜ C) :
    (circleRestrict p φ₁).circleDegree.natAbs = (circleRestrict p φ₂).circleDegree.natAbs := by
  have hcomp : circleRestrict p φ₂ =
      (circleRestrict p φ₁).comp ((φ₂.trans φ₁.symm : Circle ≃ₜ Circle) : C(Circle, Circle)) := by
    ext z; simp [circleRestrict_apply]
  rw [hcomp, ContinuousMap.circleDegree_comp, Int.natAbs_mul]
  rcases (φ₂.trans φ₁.symm).circleDegree_eq_one_or_neg_one with h | h <;> rw [h] <;> simp

/-- Along an ambient isotopy `Φ`, `circleRestrict p φ` is homotopic to its transported map
`z ↦ p (Φ.finalHomeomorph (φ z))`. -/
theorem circleRestrict_homotopic_ambientIsotopy (p : C(X, Circle)) {C : Set X}
    (φ : Circle ≃ₜ C) (Φ : TauCeti.AmbientIsotopy X) :
    (circleRestrict p φ).Homotopic
      (p.comp ((Φ.finalHomeomorph : C(X, X)).comp
        ((⟨Subtype.val, continuous_subtype_val⟩ : C(C, X)).comp (φ : C(Circle, C))))) := by
  refine ⟨⟨⟨fun q ↦ p (Φ.toContinuousMap (q.1, (φ q.2).1)), by fun_prop⟩,
    fun z ↦ congrArg p (Φ.map_zero_left _), fun z ↦ ?_⟩⟩
  change p (Φ.toContinuousMap (1, (φ z).1)) = p (Φ.finalHomeomorph (φ z).1)
  rw [Φ.finalHomeomorph_apply, Φ.final_apply]

/-- Ambiently isotopic simple closed curves have the same absolute projected circle degree under any
continuous circle projection `p : C(X, Circle)`. -/
theorem natAbs_circleDegree_circleRestrict_eq_of_isAmbientlyIsotopicSet (p : C(X, Circle))
    {C₁ C₂ : Set X} (hiso : IsAmbientlyIsotopicSet C₁ C₂)
    (φ₁ : Circle ≃ₜ C₁) (φ₂ : Circle ≃ₜ C₂) :
    (circleRestrict p φ₁).circleDegree.natAbs = (circleRestrict p φ₂).circleDegree.natAbs := by
  obtain ⟨Φ, rfl⟩ := hiso
  let φ' : Circle ≃ₜ (Φ.finalHomeomorph '' C₁ : Set X) := φ₁.trans (Φ.finalHomeomorph.image C₁)
  have hdeg := ContinuousMap.circleDegree_eq_of_homotopic
    (circleRestrict_homotopic_ambientIsotopy p φ₁ Φ)
  have heq : circleRestrict p φ' = p.comp ((Φ.finalHomeomorph : C(X, X)).comp
      ((⟨Subtype.val, continuous_subtype_val⟩ : C(C₁, X)).comp (φ₁ : C(Circle, C₁)))) := rfl
  rw [← heq] at hdeg; rw [← natAbs_circleDegree_circleRestrict_eq p φ' φ₂, hdeg]

/-- Well-defined absolute circle-projection degree `ℕ` on `EssentialCurveClass X` induced by
`p : C(X, Circle)`. -/
@[expose] def circleProjDegreeAbs (p : C(X, Circle)) (β : EssentialCurveClass X) : ℕ :=
  Quotient.liftOn β (fun C ↦ (circleRestrict p C.2.1.some).circleDegree.natAbs)
    fun _ _ h ↦ natAbs_circleDegree_circleRestrict_eq_of_isAmbientlyIsotopicSet p h _ _

/-- Evaluation of `circleProjDegreeAbs` on a curve class `EssentialCurveClass.mk C hC`. -/
theorem circleProjDegreeAbs_mk (p : C(X, Circle)) {C : Set X}
    (hC : IsEssentialSimpleClosedCurve C) (φ : Circle ≃ₜ C) :
    circleProjDegreeAbs p (EssentialCurveClass.mk C hC) =
      (circleRestrict p φ).circleDegree.natAbs :=
  natAbs_circleDegree_circleRestrict_eq p hC.1.some φ

/-- **Circle-projection essentiality criterion**: if some continuous circle map `p : C(X, Circle)`
restricts along `φ : Circle ≃ₜ C` to a map of nonzero degree, then `C` is an essential simple closed
curve in `X`. -/
theorem isEssentialSimpleClosedCurve_of_circleDegree_ne_zero {p : C(X, Circle)} {C : Set X}
    (φ : Circle ≃ₜ C) (hdeg : (circleRestrict p φ).circleDegree ≠ 0) :
    IsEssentialSimpleClosedCurve C := by
  refine ⟨⟨φ⟩, fun ⟨x, ⟨H⟩⟩ ↦ hdeg ?_⟩
  have hhom : (circleRestrict p φ).Homotopic (ContinuousMap.const Circle (p x)) := by
    refine ⟨⟨⟨fun q ↦ p (H (q.1, φ q.2)), by fun_prop⟩, fun z ↦ ?_, fun z ↦ ?_⟩⟩
    · change p (H (0, φ z)) = p (φ z).1; rw [H.apply_zero]; rfl
    · change p (H (1, φ z)) = p x; rw [H.apply_one]; rfl
  simpa [ContinuousMap.circleDegree_const] using ContinuousMap.circleDegree_eq_of_homotopic hhom

/-- **Representative intersection lower bound**: if `p ⁻¹' {w₀} ⊆ C₁`, then for every curve
`C₂` parametrized by `φ₂ : Circle ≃ₜ C₂`,
`|(circleRestrict p φ₂).circleDegree| ≤ (C₁ ∩ C₂).encard`. -/
theorem natAbs_circleDegree_le_encard_inter (p : C(X, Circle)) (w₀ : Circle)
    {C₁ C₂ : Set X} (hpre : p ⁻¹' {w₀} ⊆ C₁) (φ₂ : Circle ≃ₜ C₂) :
    ((circleRestrict p φ₂).circleDegree.natAbs : ℕ∞) ≤ (C₁ ∩ C₂).encard := by
  let ι : Circle → X := fun z ↦ (φ₂ z).1
  have hinj : Function.Injective ι := Subtype.val_injective.comp φ₂.injective
  calc ((circleRestrict p φ₂).circleDegree.natAbs : ℕ∞)
      ≤ (circleRestrict p φ₂ ⁻¹' {w₀}).encard :=
        ContinuousMap.natAbs_circleDegree_le_encard_preimage _ w₀
    _ = (ι '' (circleRestrict p φ₂ ⁻¹' {w₀})).encard := (hinj.encard_image _).symm
    _ ≤ (C₁ ∩ C₂).encard := Set.encard_le_encard (by
        rintro _ ⟨z, hz, rfl⟩; exact ⟨hpre (by simpa [circleRestrict_apply] using hz), (φ₂ z).2⟩)

/-- **Domain-agnostic circle-projection lower bound on geometric intersection number**: if
`p : C(X, Circle)` and `w₀ : Circle` satisfy `p ⁻¹' {w₀} ⊆ C₁`, then for every essential curve
`C₂` parametrized by `φ₂ : Circle ≃ₜ C₂`,
`|(circleRestrict p φ₂).circleDegree| ≤ geomIntersectionNum [C₁] [C₂]`. -/
theorem circleDegree_natAbs_le_geomIntersectionNum (p : C(X, Circle)) (w₀ : Circle)
    {C₁ C₂ : Set X} (h₁ : IsEssentialSimpleClosedCurve C₁) (h₂ : IsEssentialSimpleClosedCurve C₂)
    (hpre : p ⁻¹' {w₀} ⊆ C₁) (φ₂ : Circle ≃ₜ C₂) :
    ((circleRestrict p φ₂).circleDegree.natAbs : ℕ∞) ≤
      geomIntersectionNum (EssentialCurveClass.mk C₁ h₁) (EssentialCurveClass.mk C₂ h₂) := by
  refine le_iInf fun C₁' ↦ le_iInf fun ⟨h₁', hα⟩ ↦ le_iInf fun C₂' ↦ le_iInf fun ⟨h₂', hβ⟩ ↦ ?_
  rw [EssentialCurveClass.mk_eq_mk_iff] at hα hβ
  obtain ⟨Φ₁, hΦ₁⟩ := hα.symm; obtain ⟨Φ₂, hΦ₂⟩ := hβ.symm
  let Ψ : TauCeti.AmbientIsotopy X := Φ₂.trans Φ₁.symm
  let g : C(Circle, Circle) := p.comp ((Ψ.finalHomeomorph : C(X, X)).comp
    ((⟨Subtype.val, continuous_subtype_val⟩ : C(C₂, X)).comp (φ₂ : C(Circle, C₂))))
  have hdeg : g.circleDegree = (circleRestrict p φ₂).circleDegree :=
    (ContinuousMap.circleDegree_eq_of_homotopic
      (circleRestrict_homotopic_ambientIsotopy p φ₂ Ψ)).symm
  let ι : Circle → X := fun z ↦ Φ₁.finalHomeomorph (Ψ.finalHomeomorph (φ₂ z).1)
  have hinj : Function.Injective ι := Φ₁.finalHomeomorph.injective.comp
    (Ψ.finalHomeomorph.injective.comp (Subtype.val_injective.comp φ₂.injective))
  have himg : ι '' (g ⁻¹' {w₀}) ⊆ C₁' ∩ C₂' := by
    rintro _ ⟨z, hz, rfl⟩
    refine ⟨hΦ₁ ▸ ⟨Ψ.finalHomeomorph (φ₂ z).1, hpre (by simpa [g] using hz), rfl⟩,
      hΦ₂ ▸ ⟨(φ₂ z).1, (φ₂ z).2, ?_⟩⟩
    dsimp only [ι, Ψ]; rw [TauCeti.AmbientIsotopy.finalHomeomorph_trans, Homeomorph.trans_apply,
      TauCeti.AmbientIsotopy.finalHomeomorph_symm, Homeomorph.apply_symm_apply]
  calc ((circleRestrict p φ₂).circleDegree.natAbs : ℕ∞)
      = (g.circleDegree.natAbs : ℕ∞) := by rw [hdeg]
    _ ≤ (g ⁻¹' {w₀}).encard := ContinuousMap.natAbs_circleDegree_le_encard_preimage g w₀
    _ = (ι '' (g ⁻¹' {w₀})).encard := (hinj.encard_image _).symm
    _ ≤ (C₁' ∩ C₂').encard := Set.encard_le_encard himg

/-- Curve-class form of `circleDegree_natAbs_le_geomIntersectionNum`. -/
theorem circleProjDegreeAbs_le_geomIntersectionNum (p : C(X, Circle)) (w₀ : Circle)
    {C₁ : Set X} (h₁ : IsEssentialSimpleClosedCurve C₁) (hpre : p ⁻¹' {w₀} ⊆ C₁)
    (β : EssentialCurveClass X) :
    (circleProjDegreeAbs p β : ℕ∞) ≤
      geomIntersectionNum (EssentialCurveClass.mk C₁ h₁) β := by
  obtain ⟨C₂, h₂, rfl⟩ := EssentialCurveClass.mk_surjective β; obtain ⟨φ₂⟩ := h₂.1
  rw [circleProjDegreeAbs_mk p h₂ φ₂]
  exact circleDegree_natAbs_le_geomIntersectionNum p w₀ h₁ h₂ hpre φ₂

/-- **Exact geometric intersection equality when tight**. -/
theorem geomIntersectionNum_eq_natAbs_circleDegree_of_encard_le (p : C(X, Circle)) (w₀ : Circle)
    {C₁ C₂ : Set X} (h₁ : IsEssentialSimpleClosedCurve C₁) (h₂ : IsEssentialSimpleClosedCurve C₂)
    (hpre : p ⁻¹' {w₀} ⊆ C₁) (φ₂ : Circle ≃ₜ C₂)
    (hle : (C₁ ∩ C₂).encard ≤ ((circleRestrict p φ₂).circleDegree.natAbs : ℕ∞)) :
    geomIntersectionNum (EssentialCurveClass.mk C₁ h₁) (EssentialCurveClass.mk C₂ h₂) =
      ((circleRestrict p φ₂).circleDegree.natAbs : ℕ∞) :=
  le_antisymm ((geomIntersectionNum_le_encard rfl rfl).trans hle)
    (circleDegree_natAbs_le_geomIntersectionNum p w₀ h₁ h₂ hpre φ₂)

/-- Exact equality `geomIntersectionNum [C₁] [C₂] = (C₁ ∩ C₂).encard` when tight. -/
theorem geomIntersectionNum_eq_encard_of_encard_le_circleDegree (p : C(X, Circle)) (w₀ : Circle)
    {C₁ C₂ : Set X} (h₁ : IsEssentialSimpleClosedCurve C₁) (h₂ : IsEssentialSimpleClosedCurve C₂)
    (hpre : p ⁻¹' {w₀} ⊆ C₁) (φ₂ : Circle ≃ₜ C₂)
    (hle : (C₁ ∩ C₂).encard ≤ ((circleRestrict p φ₂).circleDegree.natAbs : ℕ∞)) :
    geomIntersectionNum (EssentialCurveClass.mk C₁ h₁) (EssentialCurveClass.mk C₂ h₂) =
      (C₁ ∩ C₂).encard :=
  le_antisymm (geomIntersectionNum_le_encard rfl rfl)
    ((circleDegree_natAbs_le_geomIntersectionNum p w₀ h₁ h₂ hpre φ₂).trans' hle)

end CircleProjectionBounds

/-! ### 3. `TransverseBicollar` Bundle and Pontryagin--Thom `circleProj` -/

/-- A *transverse bicollar* around a subset `C ⊆ X` is a closed embedding `C × I → X` whose open
`(0, 1)`-band is open in `X` and whose `1 / 2` midline equals the inclusion of `C`. -/
@[ext]
structure TransverseBicollar {X : Type*} [TopologicalSpace X] (C : Set X) where
  /-- The bicollar embedding `C × I → X`. -/
  toContinuousMap : C(C × I, X)
  /-- The bicollar map is a closed topological embedding. -/
  isClosedEmbedding : Topology.IsClosedEmbedding toContinuousMap
  /-- The open band `C × (0, 1)` has open image in `X`. -/
  isOpen_interior :
    IsOpen (toContinuousMap '' (Set.univ ×ˢ {s : I | 0 < (s : ℝ) ∧ (s : ℝ) < 1}))
  /-- The midline `s = 1 / 2` evaluates to the inclusion `C ↪ X`. -/
  map_midline : ∀ c : C, toContinuousMap (c, ⟨1 / 2, by norm_num, by norm_num⟩) = c.1

namespace TransverseBicollar

section API
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {C : Set X}

instance : CoeFun (TransverseBicollar C) (fun _ ↦ C × I → X) where coe b := b.toContinuousMap

/-- The open `(0, 1)`-interior band of a transverse bicollar `b`. -/
@[expose] def interior (b : TransverseBicollar C) : Set X :=
  b.toContinuousMap '' (Set.univ ×ˢ {s : I | 0 < (s : ℝ) ∧ (s : ℝ) < 1})

/-- Definitional unfolding of `TransverseBicollar.interior`. -/
theorem interior_def (b : TransverseBicollar C) :
    b.interior = b.toContinuousMap '' (Set.univ ×ˢ {s : I | 0 < (s : ℝ) ∧ (s : ℝ) < 1}) := rfl

/-- The interior band `b.interior` is open in `X`. -/
theorem isOpen_interior' (b : TransverseBicollar C) : IsOpen b.interior := b.isOpen_interior

/-- Membership criterion for `b.interior`. -/
@[simp, grind =]
theorem mem_interior_iff (b : TransverseBicollar C) {x : X} :
    x ∈ b.interior ↔ ∃ (c : C) (s : I), (0 < (s : ℝ) ∧ (s : ℝ) < 1) ∧ b (c, s) = x := by
  simp only [interior_def, mem_image, mem_prod, mem_univ, true_and, Set.mem_ofPred_eq,
    Prod.exists]

/-- Every point of `C` lies in `b.interior`. -/
theorem subset_interior (b : TransverseBicollar C) : C ⊆ b.interior := fun x hx ↦
  (b.mem_interior_iff).mpr ⟨⟨x, hx⟩, ⟨1 / 2, by norm_num, by norm_num⟩,
    ⟨by norm_num, by norm_num⟩, b.map_midline ⟨x, hx⟩⟩

/-- Injective characterization of `b` on `C × I`. -/
theorem injective (b : TransverseBicollar C) : Function.Injective b :=
  b.isClosedEmbedding.injective

/-- The core subset `C` of a transverse bicollar is closed in `X`. -/
theorem isClosed (b : TransverseBicollar C) : IsClosed C := by
  let mid : Set (C × I) := Set.univ ×ˢ {⟨1 / 2, by norm_num, by norm_num⟩}
  have himg : b.toContinuousMap '' mid = C := by
    ext x; refine ⟨?_, fun hx ↦ ⟨(⟨x, hx⟩, ⟨1 / 2, by norm_num, by norm_num⟩), ⟨mem_univ _, rfl⟩,
      b.map_midline ⟨x, hx⟩⟩⟩
    rintro ⟨⟨c, s⟩, ⟨_, hs⟩, rfl⟩
    have hs' : s = ⟨1 / 2, by norm_num, by norm_num⟩ := Set.mem_singleton_iff.mp hs
    subst hs'; rw [b.map_midline c]; exact c.2
  rw [← himg]; exact b.isClosedEmbedding.isClosedMap mid (isClosed_univ.prod isClosed_singleton)

/-- Hausdorff compact constructor for `TransverseBicollar`. -/
@[expose] def ofInjective [T2Space X] (hC : IsCompact C) (f : C(C × I, X))
    (hinj : Function.Injective f)
    (hopen : IsOpen (f '' (Set.univ ×ˢ {s : I | 0 < (s : ℝ) ∧ (s : ℝ) < 1})))
    (hmid : ∀ c : C, f (c, ⟨1 / 2, by norm_num, by norm_num⟩) = c.1) :
    TransverseBicollar C where
  toContinuousMap := f
  isClosedEmbedding := have : CompactSpace C := isCompact_iff_compactSpace.mp hC
    f.continuous.isClosedEmbedding hinj
  isOpen_interior := hopen; map_midline := hmid

/-- Evaluation of `TransverseBicollar.ofInjective`. -/
@[simp, grind =]
theorem ofInjective_apply [T2Space X] (hC : IsCompact C) (f : C(C × I, X))
    (hinj : Function.Injective f)
    (hopen : IsOpen (f '' (Set.univ ×ˢ {s : I | 0 < (s : ℝ) ∧ (s : ℝ) < 1})))
    (hmid : ∀ c : C, f (c, ⟨1 / 2, by norm_num, by norm_num⟩) = c.1) (p : C × I) :
    TransverseBicollar.ofInjective hC f hinj hopen hmid p = f p := rfl

/-- Transport of a `TransverseBicollar` along a homeomorphism `e : X ≃ₜ Y`. -/
def image (b : TransverseBicollar C) (e : X ≃ₜ Y) : TransverseBicollar (e '' C) where
  toContinuousMap := (e : C(X, Y)).comp (b.toContinuousMap.comp
    (ContinuousMap.prodMap ((e.image C).symm : C(e '' C, C)) (ContinuousMap.id I)))
  isClosedEmbedding := e.isClosedEmbedding.comp (b.isClosedEmbedding.comp
    (((e.image C).symm.prodCongr (Homeomorph.refl I)).isClosedEmbedding))
  isOpen_interior := by
    have himg : ((e : C(X, Y)).comp (b.toContinuousMap.comp
        (ContinuousMap.prodMap ((e.image C).symm : C(e '' C, C)) (ContinuousMap.id I)))) ''
          (Set.univ ×ˢ {s : I | 0 < (s : ℝ) ∧ (s : ℝ) < 1}) = e '' b.interior := by
      ext y; constructor
      · rintro ⟨⟨⟨y', hy'⟩, s⟩, ⟨_, hs⟩, rfl⟩
        exact ⟨b ((e.image C).symm ⟨y', hy'⟩, s), (b.mem_interior_iff).mpr ⟨_, s, hs, rfl⟩, rfl⟩
      · rintro ⟨x, hx, rfl⟩; obtain ⟨c, s, hs, rfl⟩ := (b.mem_interior_iff).mp hx
        refine ⟨((e.image C) c, s), ⟨mem_univ _, hs⟩, ?_⟩; simp
    rw [himg]; exact e.isOpenMap _ b.isOpen_interior
  map_midline := fun ⟨y, x, hx, hy⟩ ↦ by
    have hinv : (e.image C).symm ⟨y, x, hx, hy⟩ = ⟨x, hx⟩ :=
      (e.image C).injective (by ext; simp [hy])
    change e (b.toContinuousMap ((e.image C).symm ⟨y, x, hx, hy⟩,
      ⟨1 / 2, by norm_num, by norm_num⟩)) = y
    rw [hinv, b.map_midline ⟨x, hx⟩, hy]

/-- Every admissible annular collar `ι : C(CompactAnnulus, X)` in `(X, ∅)` induces a
`TransverseBicollar` around its midline circle `ι '' (Set.univ ×ˢ {1 / 2})`. -/
def ofAnnularCollar {ι : C(CompactAnnulus, X)} (hι : IsAnnularCollar ∅ ι) :
    TransverseBicollar (ι '' (Set.univ ×ˢ {⟨1 / 2, by norm_num, by norm_num⟩})) := by
  let C : Set X := ι '' (Set.univ ×ˢ {⟨1 / 2, by norm_num, by norm_num⟩})
  let half : I := ⟨1 / 2, by norm_num, by norm_num⟩
  let e_mid : AddCircle (1 : ℝ) ≃ₜ C :=
    { toFun := fun θ ↦ ⟨ι (θ, half), ⟨(θ, half), ⟨mem_univ _, rfl⟩, rfl⟩⟩
      invFun := fun c ↦ ((hι.isEmbedding.toHomeomorph).symm
        ⟨c.1, by rcases c.2 with ⟨p, _, hp⟩; exact ⟨p, hp⟩⟩).1
      left_inv := fun θ ↦ by simp [IsEmbedding.toHomeomorph_symm_apply]
      right_inv := fun c ↦ by
        obtain ⟨x, ⟨θ, s⟩, ⟨_, hp⟩, hx⟩ := c
        have hs : s = half := Set.mem_singleton_iff.mp hp
        subst hs
        have heq : (hι.isEmbedding.toHomeomorph).symm ⟨x, ⟨(θ, half), hx⟩⟩ = (θ, half) :=
          (hι.isEmbedding.toHomeomorph).injective (by ext; simp [hx])
        ext; change ι (((hι.isEmbedding.toHomeomorph).symm ⟨x, ⟨(θ, half), hx⟩⟩).1, half) = x
        rw [heq]; exact hx
      continuous_toFun := Continuous.subtype_mk
        (ι.continuous.comp (continuous_id.prodMk continuous_const)) _
      continuous_invFun := continuous_fst.comp ((hι.isEmbedding.toHomeomorph).symm.continuous.comp
        (Continuous.subtype_mk continuous_subtype_val
          (fun x ↦ by rcases x.2 with ⟨p, _, hp⟩; exact ⟨p, hp⟩))) }
  let g : C(C × I, X) :=
    ι.comp (ContinuousMap.prodMap (e_mid.symm : C(C, AddCircle (1 : ℝ))) (ContinuousMap.id I))
  have hg_open : IsOpen (g '' (Set.univ ×ˢ {s : I | 0 < (s : ℝ) ∧ (s : ℝ) < 1})) := by
    have himg : g '' (Set.univ ×ˢ {s : I | 0 < (s : ℝ) ∧ (s : ℝ) < 1}) = ι '' annulusInterior := by
      ext x; constructor
      · rintro ⟨⟨c, s⟩, ⟨_, hs⟩, rfl⟩
        exact ⟨(e_mid.symm c, s), (mem_annulusInterior_iff _).mpr hs, rfl⟩
      · rintro ⟨⟨θ, s⟩, hp, rfl⟩
        refine ⟨(e_mid θ, s), ⟨mem_univ _, (mem_annulusInterior_iff _).mp hp⟩, ?_⟩; simp [g]
    rw [himg]; exact hι.isOpen_image_annulusInterior
  exact
    { toContinuousMap := g
      isClosedEmbedding := hι.isClosedEmbedding.comp
        ((e_mid.symm.prodCongr (Homeomorph.refl I)).isClosedEmbedding)
      isOpen_interior := hg_open
      map_midline := fun c ↦
        congrArg Subtype.val ((e_mid.apply_symm_apply c) : e_mid (e_mid.symm c) = c) }

/-- Converting a `TransverseBicollar C` equipped with a circle parametrization
`φ : AddCircle (1 : ℝ) ≃ₜ C` into an admissible annular collar `IsAnnularCollar ∅`. -/
theorem toAnnularCollar (b : TransverseBicollar C) (φ : AddCircle (1 : ℝ) ≃ₜ C) :
    IsAnnularCollar (∅ : Set X) (b.toContinuousMap.comp
      (ContinuousMap.prodMap (φ : C(AddCircle (1 : ℝ), C)) (ContinuousMap.id I))) := by
  let ι : C(CompactAnnulus, X) := b.toContinuousMap.comp
    (ContinuousMap.prodMap (φ : C(AddCircle (1 : ℝ), C)) (ContinuousMap.id I))
  have himg : ι '' annulusInterior = b.interior := by
    ext x; constructor
    · rintro ⟨⟨θ, s⟩, hp, rfl⟩
      exact (b.mem_interior_iff).mpr ⟨φ θ, s, (mem_annulusInterior_iff _).mp hp, rfl⟩
    · rintro hx; obtain ⟨c, s, hs, rfl⟩ := (b.mem_interior_iff).mp hx
      refine ⟨(φ.symm c, s), (mem_annulusInterior_iff _).mpr hs, ?_⟩; simp [ι]
  rw [isAnnularCollar_iff]
  refine ⟨b.isClosedEmbedding.comp ((φ.prodCongr (Homeomorph.refl I)).isClosedEmbedding), ?_,
    disjoint_empty _⟩
  rw [himg]; exact b.isOpen_interior

private lemma bicollar_param_eq_zero_or_one (b : TransverseBicollar C) {c : C} {s : I}
    (hx : b (c, s) ∉ b.interior) : s = 0 ∨ s = 1 := by
  rcases eq_or_lt_of_le s.2.1 with h0 | h0
  · exact Or.inl (Subtype.ext h0.symm)
  · rcases eq_or_lt_of_le s.2.2 with h1 | h1
    · exact Or.inr (Subtype.ext h1)
    · exact absurd ((b.mem_interior_iff).mpr ⟨c, s, ⟨h0, h1⟩, rfl⟩) hx

private lemma continuous_circleProj_aux (b : TransverseBicollar C) :
    Continuous fun x : X ↦ by
      classical
      exact if hx : x ∈ Set.range b.toContinuousMap then
        TauCeti.unitToCircle
          ((b.isClosedEmbedding.toIsEmbedding.toHomeomorph.symm ⟨x, hx⟩).2)
      else 1 := by
  classical
  let e := b.isClosedEmbedding.toIsEmbedding.toHomeomorph
  let f : X → Circle := fun x ↦
    if hx : x ∈ Set.range b.toContinuousMap then TauCeti.unitToCircle ((e.symm ⟨x, hx⟩).2) else 1
  have hcover : Set.range b.toContinuousMap ∪ b.interiorᶜ = Set.univ := by
    ext x; simp only [mem_union, mem_range, mem_compl_iff, mem_univ, iff_true]
    by_cases hx : x ∈ b.interior
    · obtain ⟨c, s, _, rfl⟩ := (b.mem_interior_iff).mp hx; exact Or.inl ⟨(c, s), rfl⟩
    · exact Or.inr hx
  have hf_range : ContinuousOn f (Set.range b.toContinuousMap) := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hcomp : (Set.range b.toContinuousMap).domRestrict f =
        fun y : Set.range b.toContinuousMap ↦ TauCeti.unitToCircle ((e.symm y).2) := by
      ext ⟨x, hx⟩; simp only [Set.domRestrict_apply, f, hx, ↓reduceDIte]
    rw [hcomp]; exact TauCeti.unitToCircle.continuous.comp (continuous_snd.comp e.symm.continuous)
  have hf_compl : ContinuousOn f b.interiorᶜ := by
    refine (continuousOn_const (c := (1 : Circle))).congr fun x hx ↦ ?_
    dsimp only [f]; split_ifs with hxr
    · obtain ⟨⟨c, s⟩, rfl⟩ := hxr
      have he_eq : e.symm ⟨b.toContinuousMap (c, s), ⟨(c, s), rfl⟩⟩ = (c, s) :=
        e.symm_apply_apply (c, s)
      rw [he_eq]; rcases bicollar_param_eq_zero_or_one b hx with rfl | rfl <;> simp
    · rfl
  exact continuousOn_univ.mp (hcover ▸ hf_range.union_of_isClosed hf_compl
    b.isClosedEmbedding.isClosed_range b.isOpen_interior.isClosed_compl)

/-- **Pontryagin--Thom circle collapse map** of a transverse bicollar `b`: sends `b (c, s)` to
`TauCeti.unitToCircle s = Circle.exp (2 * π * s)` and collapses `X \ b.interior` to `1`. -/
def circleProj (b : TransverseBicollar C) : C(X, Circle) where
  toFun x := by
    classical
    exact if hx : x ∈ Set.range b.toContinuousMap then
      TauCeti.unitToCircle ((b.isClosedEmbedding.toIsEmbedding.toHomeomorph.symm ⟨x, hx⟩).2)
    else 1
  continuous_toFun := continuous_circleProj_aux b

/-- Evaluation of `b.circleProj` on a bicollar point `b (c, s)`. -/
@[simp, grind =]
theorem circleProj_apply_collar (b : TransverseBicollar C) (c : C) (s : I) :
    b.circleProj (b (c, s)) = TauCeti.unitToCircle s := by
  classical
  have hmem : b (c, s) ∈ Set.range b.toContinuousMap := ⟨(c, s), rfl⟩
  change (if hx : b (c, s) ∈ Set.range b.toContinuousMap then
      TauCeti.unitToCircle ((b.isClosedEmbedding.toIsEmbedding.toHomeomorph.symm ⟨b (c, s), hx⟩).2)
    else 1) = TauCeti.unitToCircle s
  rw [dite_eq_left_of_eq_true (eq_true hmem)]
  exact congrArg (fun p : C × I ↦ TauCeti.unitToCircle p.2)
    (b.isClosedEmbedding.toIsEmbedding.toHomeomorph.symm_apply_apply (c, s))

/-- Outside the open interior band `b.interior`, `b.circleProj` takes the basepoint value `1`. -/
theorem circleProj_apply_of_notMem_interior (b : TransverseBicollar C) {x : X}
    (hx : x ∉ b.interior) : b.circleProj x = 1 := by
  classical
  change (if hxr : x ∈ Set.range b.toContinuousMap then
      TauCeti.unitToCircle ((b.isClosedEmbedding.toIsEmbedding.toHomeomorph.symm ⟨x, hxr⟩).2)
    else 1) = 1
  by_cases hxr : x ∈ Set.range b.toContinuousMap
  · rw [dite_eq_left_of_eq_true (eq_true hxr)]
    obtain ⟨⟨c, s⟩, rfl⟩ := hxr
    have hs2 : (b.isClosedEmbedding.toIsEmbedding.toHomeomorph.symm
        ⟨b.toContinuousMap (c, s), ⟨(c, s), rfl⟩⟩).2 = s :=
      congrArg Prod.snd (b.isClosedEmbedding.toIsEmbedding.toHomeomorph.symm_apply_apply (c, s))
    rw [hs2]; rcases bicollar_param_eq_zero_or_one b hx with rfl | rfl <;> simp
  · rw [dite_eq_right_of_eq_false (eq_false hxr)]

/-- On `C`, `b.circleProj` evaluates constantly to `-1`. -/
@[simp, grind =]
theorem circleProj_apply_of_mem (b : TransverseBicollar C) {x : X} (hx : x ∈ C) :
    b.circleProj x = -1 := by
  have hmid : b (⟨x, hx⟩, ⟨1 / 2, by norm_num, by norm_num⟩) = x := b.map_midline ⟨x, hx⟩
  rw [← hmid, circleProj_apply_collar, TauCeti.unitToCircle_apply]
  simp only [mul_one_div, show 2 * π / 2 = π by ring]
  exact Subtype.ext Complex.exp_pi_mul_I

private lemma unitToCircle_eq_neg_one_iff (s : I) :
    TauCeti.unitToCircle s = -1 ↔ (s : ℝ) = 1 / 2 := by
  have hexp_pi : Circle.exp π = -1 := Subtype.ext Complex.exp_pi_mul_I
  rw [TauCeti.unitToCircle_apply, ← hexp_pi]
  refine ⟨fun h ↦ ?_, fun hs ↦ by rw [hs]; congr 1; ring⟩
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.mp h; have hpi : 0 < π := Real.pi_pos
  have hm0 : m = 0 := by
    have h1 : (-1 : ℤ) < m := by exact_mod_cast (by nlinarith [s.2.1, s.2.2] : (-1 : ℝ) < m)
    have h2 : m < (1 : ℤ) := by exact_mod_cast (by nlinarith [s.2.1, s.2.2] : (m : ℝ) < 1)
    omega
  rw [hm0, Int.cast_zero, zero_mul, add_zero] at hm
  linarith [(mul_eq_zero.mp (by linarith : (2 * (s : ℝ) - 1) * π = 0)).resolve_right hpi.ne']

/-- The preimage of `-1` under `b.circleProj` is **precisely** `C`. -/
@[simp, grind =]
theorem circleProj_preimage_neg_one (b : TransverseBicollar C) :
    b.circleProj ⁻¹' {(-1 : Circle)} = C := by
  ext x; constructor
  · intro hx; rw [mem_preimage, mem_singleton_iff] at hx
    have hx_int : x ∈ b.interior := by
      by_contra hnot; rw [b.circleProj_apply_of_notMem_interior hnot] at hx
      exact Circle.neg_ne_self 1 hx.symm
    obtain ⟨c, s, _, rfl⟩ := (b.mem_interior_iff).mp hx_int
    rw [circleProj_apply_collar, unitToCircle_eq_neg_one_iff] at hx
    have hs : s = ⟨1 / 2, by norm_num, by norm_num⟩ := Subtype.ext hx
    subst hs; change b.toContinuousMap (c, ⟨1 / 2, by norm_num, by norm_num⟩) ∈ C
    rw [b.map_midline c]; exact c.2
  · intro hx; rw [mem_preimage, mem_singleton_iff]; exact b.circleProj_apply_of_mem hx

/-- Essentiality criterion via `TransverseBicollar.circleProj`. -/
theorem isEssentialSimpleClosedCurve_of_circleDegree_ne_zero (b : TransverseBicollar C)
    {C' : Set X} (φ : Circle ≃ₜ C') (hdeg : (circleRestrict b.circleProj φ).circleDegree ≠ 0) :
    IsEssentialSimpleClosedCurve C' :=
  TopologicalSpace.isEssentialSimpleClosedCurve_of_circleDegree_ne_zero φ hdeg

/-- **Bicollar intersection lower bound**: `|(circleRestrict b.circleProj φ₂).circleDegree| ≤
geomIntersectionNum [C] [C₂]`. -/
theorem circleDegree_natAbs_le_geomIntersectionNum (b : TransverseBicollar C)
    (h₁ : IsEssentialSimpleClosedCurve C) {C₂ : Set X} (h₂ : IsEssentialSimpleClosedCurve C₂)
    (φ₂ : Circle ≃ₜ C₂) :
    ((circleRestrict b.circleProj φ₂).circleDegree.natAbs : ℕ∞) ≤
      geomIntersectionNum (EssentialCurveClass.mk C h₁) (EssentialCurveClass.mk C₂ h₂) :=
  TopologicalSpace.circleDegree_natAbs_le_geomIntersectionNum b.circleProj (-1) h₁ h₂
    b.circleProj_preimage_neg_one.subset φ₂

/-- **Exact bicollar geometric intersection equality when tight**. -/
theorem geomIntersectionNum_eq_of_encard_le (b : TransverseBicollar C)
    (h₁ : IsEssentialSimpleClosedCurve C) {C₂ : Set X} (h₂ : IsEssentialSimpleClosedCurve C₂)
    (φ₂ : Circle ≃ₜ C₂)
    (hle : (C ∩ C₂).encard ≤ ((circleRestrict b.circleProj φ₂).circleDegree.natAbs : ℕ∞)) :
    geomIntersectionNum (EssentialCurveClass.mk C h₁) (EssentialCurveClass.mk C₂ h₂) =
      ((circleRestrict b.circleProj φ₂).circleDegree.natAbs : ℕ∞) :=
  TopologicalSpace.geomIntersectionNum_eq_natAbs_circleDegree_of_encard_le b.circleProj (-1)
    h₁ h₂ b.circleProj_preimage_neg_one.subset φ₂ hle

end API
end TransverseBicollar

end TopologicalSpace

end
