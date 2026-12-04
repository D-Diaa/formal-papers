module

public import PaperLib.GroupTheory.HyperbolicProjectionHierarchy.LowComplexity.ModularFree
public import PaperLib.GroupTheory.HyperbolicProjectionHierarchy.LowComplexity.PunctureExtend
public import PaperLib.GroupTheory.HyperbolicProjectionHierarchy.LowComplexity.SphereIsotopy

import PaperLib.GroupTheory.HyperbolicProjectionHierarchy.LowComplexity.PointPushLift
import PaperLib.Topology.Homeomorph.Homogeneous
import Mathlib.GroupTheory.FreeGroup.Reduce
import TauCeti.AlgebraicTopology.ThricePuncturedSphere.FundamentalGroup
import TauCeti.Topology.Homotopy.AmbientIsotopyConj
import TauCeti.Topology.Homotopy.Isotopy.Restrict

/-!
# Four-Punctured Sphere Mapping Class Group Virtual Freeness

This module proves that the mapping class group of the four-punctured sphere `ℂ \ {0, 1, 2}`
(type `(0, 0, 4)`) is finitely generated and virtually free under standard Lean axioms, via the
Birman
point-pushing exact sequence at the basepoint `1/2 ∈ ℂ \ {0, 1}`:

1. **Trivial center**: `FreeGroup (Fin 2)` has trivial center, hence so does
   `π₁(ThricePuncturedSphere, 1/2)`.
2. **Track-loop homomorphism**: for any ambient isotopy `Φ` of `Y = ℂ \ {0, 1}` whose final
   homeomorphism fixes `p₀ = 1/2`, the track `t ↦ Φ(t, p₀)` defines a class in `π₁(Y, p₀)`.
   Triviality of the center forces loops of isotopies ending at `id_Y` to be nullhomotopic, giving
   a well-defined homomorphism `pointPushHom : pureOrientedSubgroup →* π₁(Y, p₀)` on a
   finite-index subgroup of `MappingClassGroup (OnePoint ℂ \ {0, 1, ∞, 1/2})`.
3. **Bijectivity via `PointPushLift`**: the binary-subdivision lifting lemma from
   `LowComplexity.PointPushLift` yields both surjectivity and injectivity of `pointPushHom`,
   establishing `pureOrientedSubgroup ≃* FreeGroup (Fin 2)`.
4. **Conclusion**: `MappingClassGroup (ℂ \ {0, 1, 2})` is finitely generated and virtually free.

## Main declarations

- `Group.fg_and_isVirtuallyFree_mappingClassGroup_complex_compl_three`
-/

public section

noncomputable section

open Set Topology Metric Filter LowComplexityPointPush
open scoped unitInterval

namespace LowComplexityFourPuncturedSphere

private abbrev Y : Type := TauCeti.ThricePuncturedSphere

private abbrev p0 : Y := TauCeti.ThricePuncturedSphere.basePt

private def marked3 : Set (OnePoint ℂ) :=
  {((0 : ℂ) : OnePoint ℂ), ((1 : ℂ) : OnePoint ℂ), OnePoint.infty}

private def marked4 : Set (OnePoint ℂ) :=
  {((0 : ℂ) : OnePoint ℂ), ((1 : ℂ) : OnePoint ℂ), OnePoint.infty,
    ((1 / 2 : ℂ) : OnePoint ℂ)}

private abbrev X4 : Type := ↥(marked4ᶜ : Set (OnePoint ℂ))

private lemma finite_marked4 : marked4.Finite := by
  simp [marked4]

private lemma marked3_eq_marked : marked3 = TauCeti.ThricePuncturedSphere.marked := by
  ext w
  simp [marked3]

/-! ### 1. Trivial Center of `FreeGroup (Fin 2)` and `π₁(Y, p0)` -/

private lemma center_freeGroup_fin_two_eq_bot :
    Subgroup.center (FreeGroup (Fin 2)) = ⊥ := by
  ext w
  simp only [Subgroup.mem_bot]
  constructor
  · intro hw
    rw [← FreeGroup.toWord_eq_nil_iff]
    cases h : w.toWord with
    | nil => rfl
    | cons ab t =>
      rcases ab with ⟨a, b⟩
      let c : Fin 2 := if a = 0 then 1 else 0
      have hca : c ≠ a := by
        fin_cases a <;> decide
      have hcomm : FreeGroup.mk [(c, true)] * w = w * FreeGroup.mk [(c, true)] :=
        Subgroup.mem_center_iff.mp hw (FreeGroup.mk [(c, true)])
      have hword := congrArg FreeGroup.toWord hcomm
      rw [FreeGroup.toWord_mk_mul_eq, FreeGroup.toWord_mul_mk_eq, h] at hword
      have hhead : ((a, b) :: t).head? ≠ some (c, !true) := by
        simp only [List.head?_cons, ne_eq, Option.some.injEq, Prod.mk.injEq, not_and]
        intro ha
        exact absurd ha.symm hca
      simp only [hhead, ↓reduceIte] at hword
      split_ifs at hword with hlast
      · cases t with
        | nil =>
          simp only [List.getLast?_singleton, Option.some.injEq, Prod.mk.injEq] at hlast
          exact absurd hlast.1.symm hca
        | cons p t' =>
          have hcons : ((a, b) :: p :: t').dropLast = (a, b) :: (p :: t').dropLast := rfl
          rw [hcons] at hword
          have h1 := congrArg List.head? hword
          simp only [List.head?_cons, Option.some.injEq, Prod.mk.injEq] at h1
          exact absurd h1.1 hca
      · have h1 := congrArg List.head? hword
        simp only [List.concat_cons, List.head?_cons, Option.some.injEq, Prod.mk.injEq] at h1
        exact absurd h1.1 hca
  · rintro rfl
    exact Subgroup.one_mem _

private lemma center_fundamentalGroup_Y_eq_bot :
    Subgroup.center (FundamentalGroup Y p0) = ⊥ := by
  let e := TauCeti.ThricePuncturedSphere.fundamentalGroupMulEquivFreeGroup
  ext g
  simp only [Subgroup.mem_bot]
  constructor
  · intro hg
    have heg : e g ∈ Subgroup.center (FreeGroup (Fin 2)) := by
      rw [Subgroup.mem_center_iff]
      intro x
      have hx := Subgroup.mem_center_iff.mp hg (e.symm x)
      have := congrArg e hx
      simpa using this
    rw [center_freeGroup_fin_two_eq_bot, Subgroup.mem_bot] at heg
    exact e.injective (by simpa using heg)
  · rintro rfl
    exact Subgroup.one_mem _

/-! ### 2. Convex Square Path Homotopies and Track Loops -/

private lemma squarePathHomotopic {a b : I × I} (γ₁ γ₂ : Path a b) : γ₁.Homotopic γ₂ := by
  refine ⟨{
    toFun := fun q =>
      (⟨(1 - (q.1 : ℝ)) * (γ₁ q.2).1 + (q.1 : ℝ) * (γ₂ q.2).1, by
          constructor <;> nlinarith [q.1.2.1, q.1.2.2, (γ₁ q.2).1.2.1, (γ₁ q.2).1.2.2,
            (γ₂ q.2).1.2.1, (γ₂ q.2).1.2.2]⟩,
       ⟨(1 - (q.1 : ℝ)) * (γ₁ q.2).2 + (q.1 : ℝ) * (γ₂ q.2).2, by
          constructor <;> nlinarith [q.1.2.1, q.1.2.2, (γ₁ q.2).2.2.1, (γ₁ q.2).2.2.2,
            (γ₂ q.2).2.2.1, (γ₂ q.2).2.2.2]⟩)
    continuous_toFun := by
      refine Continuous.prodMk ?_ ?_
      · refine continuous_induced_rng.mpr ?_
        have h1 : Continuous (fun q : I × I => ((γ₁ q.2).1 : ℝ)) :=
          continuous_subtype_val.comp (continuous_fst.comp (γ₁.continuous.comp continuous_snd))
        have h2 : Continuous (fun q : I × I => ((γ₂ q.2).1 : ℝ)) :=
          continuous_subtype_val.comp (continuous_fst.comp (γ₂.continuous.comp continuous_snd))
        have hs : Continuous (fun q : I × I => (q.1 : ℝ)) :=
          continuous_subtype_val.comp continuous_fst
        fun_prop
      · refine continuous_induced_rng.mpr ?_
        have h1 : Continuous (fun q : I × I => ((γ₁ q.2).2 : ℝ)) :=
          continuous_subtype_val.comp (continuous_snd.comp (γ₁.continuous.comp continuous_snd))
        have h2 : Continuous (fun q : I × I => ((γ₂ q.2).2 : ℝ)) :=
          continuous_subtype_val.comp (continuous_snd.comp (γ₂.continuous.comp continuous_snd))
        have hs : Continuous (fun q : I × I => (q.1 : ℝ)) :=
          continuous_subtype_val.comp continuous_fst
        fun_prop
    map_zero_left := fun t => by
      apply Prod.ext <;> apply Subtype.ext <;> simp
    map_one_left := fun t => by
      apply Prod.ext <;> apply Subtype.ext <;> simp
    prop' := fun s t ht => by
      rcases ht with rfl | rfl
      · apply Prod.ext <;> apply Subtype.ext <;>
          simp [γ₁.source, γ₂.source] <;> ring
      · apply Prod.ext <;> apply Subtype.ext <;>
          simp [γ₁.target, γ₂.target] <;> ring }⟩

private def leftEdge : Path ((0 : I), (0 : I)) ((0 : I), (1 : I)) where
  toFun t := (0, t)
  continuous_toFun := continuous_const.prodMk continuous_id
  source' := rfl
  target' := rfl

private def topEdge : Path ((0 : I), (1 : I)) ((1 : I), (1 : I)) where
  toFun t := (t, 1)
  continuous_toFun := continuous_id.prodMk continuous_const
  source' := rfl
  target' := rfl

private def bottomEdge : Path ((0 : I), (0 : I)) ((1 : I), (0 : I)) where
  toFun t := (t, 0)
  continuous_toFun := continuous_id.prodMk continuous_const
  source' := rfl
  target' := rfl

private def rightEdge : Path ((1 : I), (0 : I)) ((1 : I), (1 : I)) where
  toFun t := (1, t)
  continuous_toFun := continuous_const.prodMk continuous_id
  source' := rfl
  target' := rfl

private def diagEdge : Path ((0 : I), (0 : I)) ((1 : I), (1 : I)) where
  toFun t := (t, t)
  continuous_toFun := continuous_id.prodMk continuous_id
  source' := rfl
  target' := rfl

private def trackLoop (Φ : TauCeti.AmbientIsotopy Y) (hfix : Φ.finalHomeomorph p0 = p0) :
    Path p0 p0 where
  toFun t := Φ.toContinuousMap (t, p0)
  continuous_toFun := Φ.continuous.comp (continuous_id.prodMk continuous_const)
  source' := Φ.map_zero_left p0
  target' := by
    simpa [TauCeti.AmbientIsotopy.finalHomeomorph_apply, TauCeti.AmbientIsotopy.final_apply]
      using hfix

private def trackClass (Φ : TauCeti.AmbientIsotopy Y) (hfix : Φ.finalHomeomorph p0 = p0) :
    FundamentalGroup Y p0 :=
  FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (trackLoop Φ hfix))

private lemma trackClass_congr {Φ₁ Φ₂ : TauCeti.AmbientIsotopy Y}
    (h1 : Φ₁.finalHomeomorph p0 = p0) (h2 : Φ₂.finalHomeomorph p0 = p0)
    (heq : ∀ t : I, Φ₁.toContinuousMap (t, p0) = Φ₂.toContinuousMap (t, p0)) :
    trackClass Φ₁ h1 = trackClass Φ₂ h2 := by
  have hpath : trackLoop Φ₁ h1 = trackLoop Φ₂ h2 := Path.ext (funext heq)
  simp [trackClass, hpath]

private lemma trackClass_refl :
    trackClass (TauCeti.AmbientIsotopy.refl Y) (by simp) = 1 := by
  have hpath : trackLoop (TauCeti.AmbientIsotopy.refl Y) (by simp) = Path.refl p0 := by
    apply Path.ext
    funext t
    exact TauCeti.AmbientIsotopy.refl_apply (t, p0)
  rw [trackClass, hpath]
  rfl

private lemma path_homotopic_of_square_eq (H : C(I × I, Y))
    {γ₁ γ₂ : Path ((0 : I), (0 : I)) ((1 : I), (1 : I))}
    {δ₁ δ₂ : Path p0 p0}
    (h1 : ∀ t : I, H (γ₁ t) = δ₁ t) (h2 : ∀ t : I, H (γ₂ t) = δ₂ t) :
    δ₁.Homotopic δ₂ := by
  have h00 : p0 = H (0, 0) := by
    have := h1 0
    rw [γ₁.source, δ₁.source] at this
    exact this.symm
  have h11 : p0 = H (1, 1) := by
    have := h1 1
    rw [γ₁.target, δ₁.target] at this
    exact this.symm
  obtain ⟨F⟩ := squarePathHomotopic γ₁ γ₂
  have hmap := F.map H
  have heq1 : (γ₁.map H.continuous).cast h00 h11 = δ₁ := Path.ext (funext h1)
  have heq2 : (γ₂.map H.continuous).cast h00 h11 = δ₂ := Path.ext (funext h2)
  rw [← heq1, ← heq2]
  exact ⟨{
    toFun := fun q => hmap q
    continuous_toFun := hmap.continuous
    map_zero_left := fun t => hmap.map_zero_left t
    map_one_left := fun t => hmap.map_one_left t
    prop' := fun s t ht => by
      rcases ht with rfl | rfl
      · exact hmap.prop' s 0 (Or.inl rfl)
      · exact hmap.prop' s 1 (Or.inr rfl) }⟩

private lemma trackClass_trans (Φ₁ Φ₂ : TauCeti.AmbientIsotopy Y)
    (h1 : Φ₁.finalHomeomorph p0 = p0) (h2 : Φ₂.finalHomeomorph p0 = p0)
    (h12 : (Φ₂.trans Φ₁).finalHomeomorph p0 = p0) :
    trackClass (Φ₂.trans Φ₁) h12 = trackClass Φ₁ h1 * trackClass Φ₂ h2 := by
  let H : C(I × I, Y) :=
    ⟨fun q => Φ₁.toContinuousMap (q.1, Φ₂.toContinuousMap (q.2, p0)),
      Φ₁.continuous.comp (continuous_fst.prodMk
        (Φ₂.continuous.comp (continuous_snd.prodMk continuous_const)))⟩
  have h2' : Φ₂.toContinuousMap (1, p0) = p0 := by
    simpa [TauCeti.AmbientIsotopy.finalHomeomorph_apply, TauCeti.AmbientIsotopy.final_apply]
      using h2
  have hhom : (trackLoop (Φ₂.trans Φ₁) h12).Homotopic
      ((trackLoop Φ₂ h2).trans (trackLoop Φ₁ h1)) := by
    apply path_homotopic_of_square_eq H (γ₁ := diagEdge) (γ₂ := leftEdge.trans topEdge)
    · intro t
      exact (TauCeti.AmbientIsotopy.trans_apply Φ₂ Φ₁ (t, p0)).symm
    · intro t
      rw [Path.trans_apply, Path.trans_apply]
      split_ifs with ht
      · exact Φ₁.map_zero_left _
      · change Φ₁.toContinuousMap (_, Φ₂.toContinuousMap (1, p0)) = _
        rw [h2']
        rfl
  have hq : Path.Homotopic.Quotient.mk (trackLoop (Φ₂.trans Φ₁) h12) =
      (Path.Homotopic.Quotient.mk (trackLoop Φ₂ h2)).trans
        (Path.Homotopic.Quotient.mk (trackLoop Φ₁ h1)) :=
    Quotient.sound hhom
  rw [trackClass, hq]
  rfl

private lemma finalHomeomorph_symm_fix {Φ : TauCeti.AmbientIsotopy Y}
    (hfix : Φ.finalHomeomorph p0 = p0) : Φ.symm.finalHomeomorph p0 = p0 := by
  rw [TauCeti.AmbientIsotopy.finalHomeomorph_symm]
  exact Φ.finalHomeomorph.symm_apply_eq.mpr hfix.symm

private lemma trackClass_symm (Φ : TauCeti.AmbientIsotopy Y) (hfix : Φ.finalHomeomorph p0 = p0) :
    trackClass Φ.symm (finalHomeomorph_symm_fix hfix) = (trackClass Φ hfix)⁻¹ := by
  have hsymm := finalHomeomorph_symm_fix hfix
  have h12 : (Φ.trans Φ.symm).finalHomeomorph p0 = p0 := by
    rw [TauCeti.AmbientIsotopy.finalHomeomorph_trans]
    change Φ.symm.finalHomeomorph (Φ.finalHomeomorph p0) = p0
    rw [hfix, hsymm]
  have htr := trackClass_trans Φ.symm Φ hsymm hfix h12
  have hrefl : trackClass (Φ.trans Φ.symm) h12 = 1 := by
    rw [← trackClass_refl]
    apply trackClass_congr
    intro t
    rw [TauCeti.AmbientIsotopy.trans_apply, TauCeti.AmbientIsotopy.symm_apply_apply_slice,
      TauCeti.AmbientIsotopy.refl_apply]
  rw [hrefl] at htr
  exact eq_inv_of_mul_eq_one_left htr.symm

private lemma trackClass_eq_one_of_finalHomeomorph_refl (Ψ : TauCeti.AmbientIsotopy Y)
    (hΨ : Ψ.finalHomeomorph = Homeomorph.refl Y) :
    trackClass Ψ (by simp [hΨ]) = 1 := by
  have hcent : trackClass Ψ (by simp [hΨ]) ∈ Subgroup.center (FundamentalGroup Y p0) := by
    rw [Subgroup.mem_center_iff]
    intro g
    obtain ⟨q, rfl⟩ : ∃ q : Path.Homotopic.Quotient p0 p0, g = FundamentalGroup.fromPath q :=
      ⟨g.asHom, rfl⟩
    induction q using Path.Homotopic.Quotient.ind with
    | _ β =>
      let K : C(I × I, Y) :=
        ⟨fun q => Ψ.toContinuousMap (q.1, β q.2),
          Ψ.continuous.comp (continuous_fst.prodMk (β.continuous.comp continuous_snd))⟩
      have hΨ1 : ∀ y : Y, Ψ.toContinuousMap (1, y) = y := fun y => by
        have := congrArg (fun e : Y ≃ₜ Y => e y) hΨ
        simpa [TauCeti.AmbientIsotopy.finalHomeomorph_apply, TauCeti.AmbientIsotopy.final_apply]
          using this
      have hhom : (β.trans (trackLoop Ψ (by simp [hΨ]))).Homotopic
          ((trackLoop Ψ (by simp [hΨ])).trans β) := by
        apply path_homotopic_of_square_eq K (γ₁ := leftEdge.trans topEdge)
          (γ₂ := bottomEdge.trans rightEdge)
        · intro t
          rw [Path.trans_apply, Path.trans_apply]
          split_ifs with ht
          · exact Ψ.map_zero_left _
          · change Ψ.toContinuousMap (_, β 1) = _
            rw [β.target]
            rfl
        · intro t
          rw [Path.trans_apply, Path.trans_apply]
          split_ifs with ht
          · change Ψ.toContinuousMap (_, β 0) = _
            rw [β.source]
            rfl
          · exact hΨ1 _
      have hq : (Path.Homotopic.Quotient.mk β).trans
          (Path.Homotopic.Quotient.mk (trackLoop Ψ (by simp [hΨ]))) =
        (Path.Homotopic.Quotient.mk (trackLoop Ψ (by simp [hΨ]))).trans
          (Path.Homotopic.Quotient.mk β) := Quotient.sound hhom
      exact congrArg FundamentalGroup.fromPath hq.symm
  rwa [center_fundamentalGroup_Y_eq_bot, Subgroup.mem_bot] at hcent

/-! ### 3. Bridging `Y`, `X4`, and `OnePoint ℂ` -/

private def homeoYToCompl3 : Y ≃ₜ ↥(marked3ᶜ : Set (OnePoint ℂ)) :=
  let eImg := TauCeti.ThricePuncturedSphere.isOpenEmbedding_toOnePoint.homeomorphImage univ
  let hset : TauCeti.ThricePuncturedSphere.toOnePoint '' univ = marked3ᶜ := by
    rw [image_univ, TauCeti.ThricePuncturedSphere.range_toOnePoint, marked3_eq_marked]
  (Homeomorph.Set.univ Y).symm.trans (eImg.trans (Homeomorph.setCongr hset))

private lemma homeoYToCompl3_apply_val (y : Y) :
    ((homeoYToCompl3 y : ↥(marked3ᶜ : Set (OnePoint ℂ))) : OnePoint ℂ) = (y : ℂ) := by
  change TauCeti.ThricePuncturedSphere.toOnePoint y = (y : ℂ)
  exact TauCeti.ThricePuncturedSphere.toOnePoint_apply y

private def homeoX4ToComplP0 : X4 ≃ₜ ↥(({p0}ᶜ : Set Y)) :=
  let e3 : ↥(marked3ᶜ : Set (OnePoint ℂ)) ≃ₜ Y := homeoYToCompl3.symm
  { toFun := fun x =>
      let x3 : ↥(marked3ᶜ : Set (OnePoint ℂ)) :=
        ⟨x.1, fun h3 => x.2 (by
          rcases h3 with h0 | h1 | hinf
          · exact Or.inl h0
          · exact Or.inr (Or.inl h1)
          · exact Or.inr (Or.inr (Or.inl hinf)))⟩
      ⟨e3 x3, fun hp => by
        have hval := congrArg (fun y : Y => ((homeoYToCompl3 y : ↥(marked3ᶜ)) : OnePoint ℂ)) hp
        have hleft : ((homeoYToCompl3 (e3 x3) : ↥(marked3ᶜ)) : OnePoint ℂ) = x.1 := by
          change ((homeoYToCompl3 (homeoYToCompl3.symm x3) : ↥(marked3ᶜ)) : OnePoint ℂ) = x.1
          rw [homeoYToCompl3.apply_symm_apply]
        rw [hleft, homeoYToCompl3_apply_val, TauCeti.ThricePuncturedSphere.coe_basePt] at hval
        exact x.2 (Or.inr (Or.inr (Or.inr hval)))⟩
    invFun := fun y =>
      ⟨(y.1 : ℂ), fun h4 => by
        rcases h4 with h0 | h1 | hinf | hhalf
        · exact y.1.2.1 (OnePoint.coe_eq_coe.mp h0)
        · exact y.1.2.2 (OnePoint.coe_eq_coe.mp h1)
        · exact OnePoint.coe_ne_infty _ hinf
        · have hhalf' : (y.1 : ℂ) = (1 / 2 : ℂ) := OnePoint.coe_eq_coe.mp hhalf
          exact y.2 (Subtype.ext (hhalf'.trans TauCeti.ThricePuncturedSphere.coe_basePt.symm))⟩
    left_inv := fun x => by
      apply Subtype.ext
      change ((e3 ⟨x.1, _⟩ : Y) : OnePoint ℂ) = x.1
      rw [← homeoYToCompl3_apply_val (e3 ⟨x.1, _⟩)]
      exact congrArg Subtype.val (homeoYToCompl3.apply_symm_apply ⟨x.1, _⟩)
    right_inv := fun y => by
      apply Subtype.ext
      have hy3 : ((y.1 : ℂ) : OnePoint ℂ) ∈ marked3ᶜ :=
        (homeoYToCompl3_apply_val y.1) ▸ (homeoYToCompl3 y.1).2
      have h1 : (⟨((y.1 : ℂ) : OnePoint ℂ), hy3⟩ : ↥(marked3ᶜ : Set (OnePoint ℂ))) =
          homeoYToCompl3 y.1 := Subtype.ext (homeoYToCompl3_apply_val y.1).symm
      change homeoYToCompl3.symm ⟨((y.1 : ℂ) : OnePoint ℂ), hy3⟩ = y.1
      rw [h1, homeoYToCompl3.symm_apply_apply]
    continuous_toFun := continuous_induced_rng.mpr
      (e3.continuous.comp (continuous_induced_rng.mpr continuous_subtype_val))
    continuous_invFun := continuous_induced_rng.mpr
      (OnePoint.continuous_coe.comp (continuous_subtype_val.comp continuous_subtype_val)) }

private lemma homeoX4ToComplP0_coe (x : X4) :
    (((homeoX4ToComplP0 x).1 : Y) : OnePoint ℂ) = x.1 := by
  change ((homeoYToCompl3.symm ⟨x.1, _⟩ : Y) : OnePoint ℂ) = x.1
  rw [← homeoYToCompl3_apply_val]
  exact congrArg Subtype.val (homeoYToCompl3.apply_symm_apply ⟨x.1, _⟩)

private def restrictIsotopyToY (Φ : TauCeti.AmbientIsotopy (OnePoint ℂ))
    (h0 : ∀ t : I, Φ.toContinuousMap (t, ((0 : ℂ) : OnePoint ℂ)) = ((0 : ℂ) : OnePoint ℂ))
    (h1 : ∀ t : I, Φ.toContinuousMap (t, ((1 : ℂ) : OnePoint ℂ)) = ((1 : ℂ) : OnePoint ℂ))
    (hinf : ∀ t : I, Φ.toContinuousMap (t, OnePoint.infty) = OnePoint.infty) :
    TauCeti.AmbientIsotopy Y := by
  have hmem : ∀ t : I, ∀ x : OnePoint ℂ,
      Φ.toContinuousMap (t, x) ∈ marked3ᶜ ↔ x ∈ marked3ᶜ := by
    intro t x
    constructor
    · intro hFx hx
      rcases hx with rfl | rfl | rfl
      · exact hFx (Or.inl (h0 t))
      · exact hFx (Or.inr (Or.inl (h1 t)))
      · exact hFx (Or.inr (Or.inr (hinf t)))
    · intro hx hFx
      have hinj := (Φ.homeomorph t).injective
      rcases hFx with h | h | h
      · exact hx (Or.inl (hinj (by
          rw [TauCeti.AmbientIsotopy.homeomorph_apply, TauCeti.AmbientIsotopy.homeomorph_apply]
          exact h.trans (h0 t).symm)))
      · exact hx (Or.inr (Or.inl (hinj (by
          rw [TauCeti.AmbientIsotopy.homeomorph_apply, TauCeti.AmbientIsotopy.homeomorph_apply]
          exact h.trans (h1 t).symm))))
      · exact hx (Or.inr (Or.inr (hinj (by
          rw [TauCeti.AmbientIsotopy.homeomorph_apply, TauCeti.AmbientIsotopy.homeomorph_apply]
          exact h.trans (hinf t).symm))))
  exact (Φ.restrict marked3ᶜ hmem).transport homeoYToCompl3.symm

private lemma restrictIsotopyToY_coe (Φ : TauCeti.AmbientIsotopy (OnePoint ℂ))
    (h0 : ∀ t : I, Φ.toContinuousMap (t, ((0 : ℂ) : OnePoint ℂ)) = ((0 : ℂ) : OnePoint ℂ))
    (h1 : ∀ t : I, Φ.toContinuousMap (t, ((1 : ℂ) : OnePoint ℂ)) = ((1 : ℂ) : OnePoint ℂ))
    (hinf : ∀ t : I, Φ.toContinuousMap (t, OnePoint.infty) = OnePoint.infty) (t : I) (y : Y) :
    (((restrictIsotopyToY Φ h0 h1 hinf).toContinuousMap (t, y) : ℂ) : OnePoint ℂ) =
      Φ.toContinuousMap (t, (y : ℂ)) := by
  dsimp only [restrictIsotopyToY]
  rw [TauCeti.AmbientIsotopy.transport_apply, Homeomorph.symm_symm,
    ← homeoYToCompl3_apply_val, homeoYToCompl3.apply_symm_apply,
    TauCeti.AmbientIsotopy.coe_restrict_apply, homeoYToCompl3_apply_val]

/-! ### 4. The Finite-Index Subgroup `H` and Point-Pushing Isomorphism `H ≃* π₁(Y, p0)` -/

private def pureOrientedSubgroup : Subgroup (Homeomorph.MappingClassGroup X4) :=
  ((Homeomorph.MappingClassGroup.puncturePermHom
      TopologicalSpace.hasPuncturedConnectedBasis_onePointComplex finite_marked4).prod
    (Homeomorph.MappingClassGroup.punctureExtendHom
      TopologicalSpace.hasPuncturedConnectedBasis_onePointComplex finite_marked4)).ker

private lemma finiteIndex_pureOrientedSubgroup : pureOrientedSubgroup.FiniteIndex := by
  have _ : Finite marked4 := finite_marked4.to_subtype
  have _ : Finite (Equiv.Perm marked4) := inferInstance
  have _ : Finite (Homeomorph.MappingClassGroup (OnePoint ℂ)) :=
    Group.finite_mappingClassGroup_onePointComplex
  exact Subgroup.finiteIndex_ker _

private lemma mem_pureOrientedSubgroup_mk {f : X4 ≃ₜ X4} :
    Homeomorph.MappingClassGroup.mk f ∈ pureOrientedSubgroup ↔
      (∀ s ∈ marked4,
        Homeomorph.punctureExtend TopologicalSpace.hasPuncturedConnectedBasis_onePointComplex
          finite_marked4 f s = s) ∧
      Homeomorph.punctureExtend TopologicalSpace.hasPuncturedConnectedBasis_onePointComplex
        finite_marked4 f ∈ Homeomorph.isotopyIdentitySubgroup (OnePoint ℂ) := by
  simp only [pureOrientedSubgroup, MonoidHom.mem_ker, MonoidHom.prod_apply, Prod.mk_eq_one,
    Homeomorph.MappingClassGroup.puncturePermHom_mk,
    Homeomorph.MappingClassGroup.punctureExtendHom_mk,
    Homeomorph.MappingClassGroup.mk_eq_one_iff,
    ← Homeomorph.mem_isotopyIdentitySubgroup_iff]
  constructor
  · rintro ⟨hperm, hext⟩
    refine ⟨fun s hs => ?_, hext⟩
    have hEq := congrArg Subtype.val (Equiv.congr_fun hperm ⟨s, hs⟩)
    rw [Homeomorph.coe_puncturePermHom_apply] at hEq
    exact hEq
  · rintro ⟨hfix, hext⟩
    refine ⟨?_, hext⟩
    ext s
    rw [Homeomorph.coe_puncturePermHom_apply]
    exact hfix s.1 s.2

private lemma exists_lift_of_mem_pureOrientedSubgroup {f : X4 ≃ₜ X4}
    (hf : Homeomorph.MappingClassGroup.mk f ∈ pureOrientedSubgroup) :
    ∃ (Φ : TauCeti.AmbientIsotopy Y),
      Φ.finalHomeomorph p0 = p0 ∧
      ∀ x : X4, (((Φ.finalHomeomorph (homeoX4ToComplP0 x).1 : Y) : ℂ) : OnePoint ℂ) =
        (f x).1 := by
  obtain ⟨hfix, hext⟩ := mem_pureOrientedSubgroup_mk.mp hf
  obtain ⟨Φ0, hΦ0⟩ := Homeomorph.mem_isotopyIdentitySubgroup_iff.mp hext
  have h0 : Φ0.finalHomeomorph ((0 : ℂ) : OnePoint ℂ) = ((0 : ℂ) : OnePoint ℂ) := by
    rw [hΦ0]; exact hfix _ (Or.inl rfl)
  have h1 : Φ0.finalHomeomorph ((1 : ℂ) : OnePoint ℂ) = ((1 : ℂ) : OnePoint ℂ) := by
    rw [hΦ0]; exact hfix _ (Or.inr (Or.inl rfl))
  have hinf : Φ0.finalHomeomorph OnePoint.infty = OnePoint.infty := by
    rw [hΦ0]; exact hfix _ (Or.inr (Or.inr (Or.inl rfl)))
  have hhalf : Φ0.finalHomeomorph (((1 / 2 : ℂ) : OnePoint ℂ)) = (((1 / 2 : ℂ) : OnePoint ℂ)) := by
    rw [hΦ0]; exact hfix _ (Or.inr (Or.inr (Or.inr rfl)))
  obtain ⟨ΦS, hΦS_fin, hΦS_0, hΦS_1, hΦS_inf⟩ :=
    Homeomorph.exists_ambientIsotopy_onePoint_fixing_zero_one_infty Φ0 h0 h1 hinf
  let Φ := restrictIsotopyToY ΦS hΦS_0 hΦS_1 hΦS_inf
  refine ⟨Φ, ?_, ?_⟩
  · apply Subtype.ext
    apply OnePoint.coe_injective
    rw [TauCeti.AmbientIsotopy.finalHomeomorph_apply, TauCeti.AmbientIsotopy.final_apply,
      restrictIsotopyToY_coe, TauCeti.ThricePuncturedSphere.coe_basePt]
    have h1' : ΦS.toContinuousMap (1, ((1 / 2 : ℂ) : OnePoint ℂ)) =
        ΦS.finalHomeomorph ((1 / 2 : ℂ) : OnePoint ℂ) := by
      rw [TauCeti.AmbientIsotopy.finalHomeomorph_apply, TauCeti.AmbientIsotopy.final_apply]
    rw [h1', hΦS_fin]
    exact hhalf
  · intro x
    rw [TauCeti.AmbientIsotopy.finalHomeomorph_apply, TauCeti.AmbientIsotopy.final_apply,
      restrictIsotopyToY_coe, homeoX4ToComplP0_coe]
    have h1' : ΦS.toContinuousMap (1, x.1) = ΦS.finalHomeomorph x.1 := by
      rw [TauCeti.AmbientIsotopy.finalHomeomorph_apply, TauCeti.AmbientIsotopy.final_apply]
    rw [h1', hΦS_fin, hΦ0, Homeomorph.punctureExtend_coe]

private lemma trackClass_eq_of_mk_eq {f₁ f₂ : X4 ≃ₜ X4}
    (hmk : Homeomorph.MappingClassGroup.mk f₁ = Homeomorph.MappingClassGroup.mk f₂)
    {Φ₁ Φ₂ : TauCeti.AmbientIsotopy Y}
    (hfix1 : Φ₁.finalHomeomorph p0 = p0) (hfix2 : Φ₂.finalHomeomorph p0 = p0)
    (heq1 : ∀ x : X4, (((Φ₁.finalHomeomorph (homeoX4ToComplP0 x).1 : Y) : ℂ) : OnePoint ℂ) =
      (f₁ x).1)
    (heq2 : ∀ x : X4, (((Φ₂.finalHomeomorph (homeoX4ToComplP0 x).1 : Y) : ℂ) : OnePoint ℂ) =
      (f₂ x).1) :
    trackClass Φ₁ hfix1 = trackClass Φ₂ hfix2 := by
  have hmem : f₁ * f₂⁻¹ ∈ Homeomorph.isotopyIdentitySubgroup X4 := by
    rw [Homeomorph.mem_isotopyIdentitySubgroup_iff, ← Homeomorph.MappingClassGroup.mk_eq_one_iff,
      map_mul, map_inv, hmk, mul_inv_cancel]
  rw [Homeomorph.mem_isotopyIdentitySubgroup_iff] at hmem
  obtain ⟨ΘX, hΘX⟩ := hmem
  let ΘS := Homeomorph.punctureExtendIsotopy
    TopologicalSpace.hasPuncturedConnectedBasis_onePointComplex finite_marked4 ΘX
  have hΘS0 : ∀ t, ΘS.toContinuousMap (t, ((0 : ℂ) : OnePoint ℂ)) = ((0 : ℂ) : OnePoint ℂ) :=
    fun t => Homeomorph.punctureExtendIsotopy_fixes _ _ ΘX t (Or.inl rfl)
  have hΘS1 : ∀ t, ΘS.toContinuousMap (t, ((1 : ℂ) : OnePoint ℂ)) = ((1 : ℂ) : OnePoint ℂ) :=
    fun t => Homeomorph.punctureExtendIsotopy_fixes _ _ ΘX t (Or.inr (Or.inl rfl))
  have hΘSinf : ∀ t, ΘS.toContinuousMap (t, OnePoint.infty) = OnePoint.infty :=
    fun t => Homeomorph.punctureExtendIsotopy_fixes _ _ ΘX t (Or.inr (Or.inr (Or.inl rfl)))
  have hΘSp0 : ∀ t, ΘS.toContinuousMap (t, ((p0 : ℂ) : OnePoint ℂ)) = ((p0 : ℂ) : OnePoint ℂ) :=
    fun t => by
      rw [TauCeti.ThricePuncturedSphere.coe_basePt]
      exact Homeomorph.punctureExtendIsotopy_fixes _ _ ΘX t (Or.inr (Or.inr (Or.inr rfl)))
  let Θ := restrictIsotopyToY ΘS hΘS0 hΘS1 hΘSinf
  have hΘ_p0 : ∀ t : I, Θ.toContinuousMap (t, p0) = p0 := fun t => by
    apply Subtype.ext
    apply OnePoint.coe_injective
    rw [restrictIsotopyToY_coe]
    exact hΘSp0 t
  have hΘ_fix : Θ.finalHomeomorph p0 = p0 := by
    rw [TauCeti.AmbientIsotopy.finalHomeomorph_apply, TauCeti.AmbientIsotopy.final_apply]
    exact hΘ_p0 1
  have hΘ_class : trackClass Θ hΘ_fix = 1 := by
    rw [← trackClass_refl]
    exact trackClass_congr _ _ (fun t =>
      (hΘ_p0 t).trans (TauCeti.AmbientIsotopy.refl_apply (t, p0)).symm)
  have hΘ_fin_eq : (Φ₂.trans Θ).finalHomeomorph = Φ₁.finalHomeomorph := by
    ext y
    by_cases hyp : y = p0
    · subst hyp
      rw [TauCeti.AmbientIsotopy.finalHomeomorph_trans]
      change (Θ.finalHomeomorph (Φ₂.finalHomeomorph p0) : ℂ) = (Φ₁.finalHomeomorph p0 : ℂ)
      rw [hfix2, hΘ_fix, hfix1]
    · let x : X4 := homeoX4ToComplP0.symm ⟨y, hyp⟩
      have hyx : (homeoX4ToComplP0 x).1 = y :=
        congrArg Subtype.val (homeoX4ToComplP0.apply_symm_apply ⟨y, hyp⟩)
      have h2x : Φ₂.finalHomeomorph y = (homeoX4ToComplP0 (f₂ x)).1 := by
        apply Subtype.ext
        apply OnePoint.coe_injective
        rw [← hyx, heq2 x, homeoX4ToComplP0_coe]
      apply OnePoint.coe_injective
      rw [TauCeti.AmbientIsotopy.finalHomeomorph_trans]
      change (((Θ.finalHomeomorph (Φ₂.finalHomeomorph y) : Y) : ℂ) : OnePoint ℂ) =
        ((Φ₁.finalHomeomorph y : ℂ) : OnePoint ℂ)
      rw [h2x, TauCeti.AmbientIsotopy.finalHomeomorph_apply, TauCeti.AmbientIsotopy.final_apply,
        restrictIsotopyToY_coe, homeoX4ToComplP0_coe]
      have h1' : ΘS.toContinuousMap (1, (f₂ x).1) = ΘS.finalHomeomorph (f₂ x).1 := by
        rw [TauCeti.AmbientIsotopy.finalHomeomorph_apply, TauCeti.AmbientIsotopy.final_apply]
      rw [h1', Homeomorph.punctureExtendIsotopy_finalHomeomorph, hΘX,
        Homeomorph.punctureExtend_coe, ← hyx, heq1 x]
      change ((f₁ * f₂⁻¹) (f₂ x)).1 = (f₁ x).1
      change (f₁ (f₂.symm (f₂ x))).1 = (f₁ x).1
      rw [f₂.symm_apply_apply]
  let Ψ := (Φ₂.trans Θ).trans Φ₁.symm
  have hΨ_refl : Ψ.finalHomeomorph = Homeomorph.refl Y := by
    rw [TauCeti.AmbientIsotopy.finalHomeomorph_trans, hΘ_fin_eq,
      TauCeti.AmbientIsotopy.finalHomeomorph_symm]
    ext y
    change (Φ₁.finalHomeomorph.symm (Φ₁.finalHomeomorph y) : ℂ) = (y : ℂ)
    rw [Φ₁.finalHomeomorph.symm_apply_apply]
  have hΨ_one : trackClass Ψ (by simp [hΨ_refl]) = 1 :=
    trackClass_eq_one_of_finalHomeomorph_refl Ψ hΨ_refl
  have h2Θ_fix : (Φ₂.trans Θ).finalHomeomorph p0 = p0 := by
    rw [hΘ_fin_eq]
    exact hfix1
  have hsymm1 := finalHomeomorph_symm_fix hfix1
  have hΨ_fix : Ψ.finalHomeomorph p0 = p0 := by simp [hΨ_refl]
  rw [trackClass_trans Φ₁.symm (Φ₂.trans Θ) hsymm1 h2Θ_fix hΨ_fix,
    trackClass_symm Φ₁ hfix1,
    trackClass_trans Θ Φ₂ hΘ_fix hfix2 h2Θ_fix, hΘ_class, one_mul] at hΨ_one
  exact inv_mul_eq_one.mp hΨ_one

/-- The point-pushing evaluation map `pureOrientedSubgroup → FundamentalGroup Y p0`. -/
private def pointPushFun (g : pureOrientedSubgroup) : FundamentalGroup Y p0 :=
  let hrep := Homeomorph.MappingClassGroup.mk_surjective X4 g.1
  let h := exists_lift_of_mem_pureOrientedSubgroup (hrep.choose_spec.symm ▸ g.2)
  trackClass h.choose h.choose_spec.1

private lemma pointPushFun_mk {f : X4 ≃ₜ X4}
    (hf : Homeomorph.MappingClassGroup.mk f ∈ pureOrientedSubgroup)
    (Φ : TauCeti.AmbientIsotopy Y) (hfix : Φ.finalHomeomorph p0 = p0)
    (heq : ∀ x : X4, (((Φ.finalHomeomorph (homeoX4ToComplP0 x).1 : Y) : ℂ) : OnePoint ℂ) =
      (f x).1) :
    pointPushFun ⟨Homeomorph.MappingClassGroup.mk f, hf⟩ = trackClass Φ hfix := by
  dsimp only [pointPushFun]
  set hrep := Homeomorph.MappingClassGroup.mk_surjective X4 (Homeomorph.MappingClassGroup.mk f)
  exact trackClass_eq_of_mk_eq hrep.choose_spec _ hfix
    (exists_lift_of_mem_pureOrientedSubgroup (hrep.choose_spec.symm ▸ hf)).choose_spec.2 heq

/-- The point-pushing homomorphism `pureOrientedSubgroup →* FundamentalGroup Y p0`. -/
private def pointPushHom : pureOrientedSubgroup →* FundamentalGroup Y p0 where
  toFun := pointPushFun
  map_one' := by
    have hmk1 : Homeomorph.MappingClassGroup.mk (Homeomorph.refl X4) = 1 := by
      rw [← Homeomorph.one_def, map_one]
    have hmem1 : Homeomorph.MappingClassGroup.mk (Homeomorph.refl X4) ∈ pureOrientedSubgroup :=
      hmk1.symm ▸ one_mem _
    have h1 : (1 : pureOrientedSubgroup) =
        ⟨Homeomorph.MappingClassGroup.mk (Homeomorph.refl X4), hmem1⟩ :=
      Subtype.ext hmk1.symm
    rw [h1, pointPushFun_mk hmem1 (TauCeti.AmbientIsotopy.refl Y) (by simp) (fun x => by
      simp [homeoX4ToComplP0_coe])]
    exact trackClass_refl
  map_mul' g₁ g₂ := by
    rcases g₁ with ⟨m₁, hm₁⟩
    rcases g₂ with ⟨m₂, hm₂⟩
    obtain ⟨f₁, rfl⟩ := Homeomorph.MappingClassGroup.mk_surjective X4 m₁
    obtain ⟨f₂, rfl⟩ := Homeomorph.MappingClassGroup.mk_surjective X4 m₂
    obtain ⟨Φ₁, hfix₁, heq₁⟩ := exists_lift_of_mem_pureOrientedSubgroup hm₁
    obtain ⟨Φ₂, hfix₂, heq₂⟩ := exists_lift_of_mem_pureOrientedSubgroup hm₂
    have hprod : (⟨Homeomorph.MappingClassGroup.mk f₁, hm₁⟩ : pureOrientedSubgroup) *
        ⟨Homeomorph.MappingClassGroup.mk f₂, hm₂⟩ =
        ⟨Homeomorph.MappingClassGroup.mk (f₁ * f₂), by
          rw [map_mul]
          exact mul_mem hm₁ hm₂⟩ := by
      apply Subtype.ext
      exact (map_mul Homeomorph.MappingClassGroup.mk f₁ f₂).symm
    rw [hprod]
    have h12_fix : (Φ₂.trans Φ₁).finalHomeomorph p0 = p0 := by
      rw [TauCeti.AmbientIsotopy.finalHomeomorph_trans]
      change Φ₁.finalHomeomorph (Φ₂.finalHomeomorph p0) = p0
      rw [hfix₂, hfix₁]
    have h12_eq : ∀ x : X4,
        ((((Φ₂.trans Φ₁).finalHomeomorph (homeoX4ToComplP0 x).1 : Y) : ℂ) : OnePoint ℂ) =
          ((f₁ * f₂) x).1 := by
      intro x
      have h2x : Φ₂.finalHomeomorph (homeoX4ToComplP0 x).1 = (homeoX4ToComplP0 (f₂ x)).1 := by
        apply Subtype.ext
        apply OnePoint.coe_injective
        rw [heq₂ x, homeoX4ToComplP0_coe]
      rw [TauCeti.AmbientIsotopy.finalHomeomorph_trans]
      change (((Φ₁.finalHomeomorph (Φ₂.finalHomeomorph (homeoX4ToComplP0 x).1) : Y) : ℂ) :
        OnePoint ℂ) = (f₁ (f₂ x)).1
      rw [h2x, heq₁ (f₂ x)]
    rw [pointPushFun_mk _ (Φ₂.trans Φ₁) h12_fix h12_eq,
      pointPushFun_mk hm₁ Φ₁ hfix₁ heq₁,
      pointPushFun_mk hm₂ Φ₂ hfix₂ heq₂]
    exact trackClass_trans Φ₁ Φ₂ hfix₁ hfix₂ h12_fix

private lemma pointPushHom_surjective : Function.Surjective pointPushHom := by
  intro g
  obtain ⟨q, rfl⟩ : ∃ q : Path.Homotopic.Quotient p0 p0, g = FundamentalGroup.fromPath q :=
    ⟨g.asHom, rfl⟩
  revert q
  refine Path.Homotopic.Quotient.ind (fun γ => ?_)
  let α : C(I × I, Y) := ⟨fun q => γ q.2, γ.continuous.comp continuous_snd⟩
  obtain ⟨R, m, hR, hball, hstep⟩ := exists_radius_and_depth α
  obtain ⟨A, -, γPL, hA_fix, ⟨M, hM⟩, hA_tr, hγ_dist, -, -, -, -⟩ :=
    binarySubdivisionLift m hR α hball hstep
  have hγPL_hom : (γPL.cast (by change p0 = α (0, 0); exact γ.source.symm)
      (by change p0 = α (0, 1); exact γ.target.symm)).Homotopic γ := by
    have hlin_mem : ∀ q : I × I,
        ((1 - (q.1 : ℝ)) • (γPL q.2 : ℂ) + (q.1 : ℝ) • (γ q.2 : ℂ)) ∈
          ({(0 : ℂ), 1}ᶜ : Set ℂ) := by
      intro q
      apply hball 0 q.2
      rw [mem_closedBall, dist_eq_norm]
      have hsub : (1 - (q.1 : ℝ)) • (γPL q.2 : ℂ) + (q.1 : ℝ) • (γ q.2 : ℂ) - (γ q.2 : ℂ) =
          (1 - (q.1 : ℝ)) • ((γPL q.2 : ℂ) - (γ q.2 : ℂ)) := by
        simp [sub_smul, smul_sub]
        abel
      change ‖(1 - (q.1 : ℝ)) • (γPL q.2 : ℂ) + (q.1 : ℝ) • (γ q.2 : ℂ) - (γ q.2 : ℂ)‖ ≤ R
      rw [hsub, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr q.1.2.2), norm_sub_rev]
      have h1 : (1 - (q.1 : ℝ)) * ‖(γ q.2 : ℂ) - (γPL q.2 : ℂ)‖ ≤
          1 * ‖(γ q.2 : ℂ) - (γPL q.2 : ℂ)‖ :=
        mul_le_mul_of_nonneg_right (by linarith [q.1.2.1]) (norm_nonneg _)
      have hd : ‖(γ q.2 : ℂ) - (γPL q.2 : ℂ)‖ < R / 2 := hγ_dist q.2
      linarith
    refine ⟨{
      toFun := fun q =>
        ⟨(1 - (q.1 : ℝ)) • (γPL q.2 : ℂ) + (q.1 : ℝ) • (γ q.2 : ℂ),
          ⟨fun h0 => hlin_mem q (Or.inl h0), fun h1 => hlin_mem q (Or.inr h1)⟩⟩
      continuous_toFun := continuous_induced_rng.mpr (by
        have h1 : Continuous (fun q : I × I => (γPL q.2 : ℂ)) :=
          continuous_subtype_val.comp (γPL.continuous.comp continuous_snd)
        have h2 : Continuous (fun q : I × I => (γ q.2 : ℂ)) :=
          continuous_subtype_val.comp (γ.continuous.comp continuous_snd)
        have hs : Continuous (fun q : I × I => (q.1 : ℝ)) :=
          continuous_subtype_val.comp continuous_fst
        fun_prop)
      map_zero_left := fun t => Subtype.ext (by simp)
      map_one_left := fun t => Subtype.ext (by simp)
      prop' := fun s t ht => by
        rcases ht with rfl | rfl
        · apply Subtype.ext
          change (1 - (s : ℝ)) • (γPL 0 : ℂ) + (s : ℝ) • (γ 0 : ℂ) = (γPL 0 : ℂ)
          rw [γPL.source]
          change (1 - (s : ℝ)) • (γ 0 : ℂ) + (s : ℝ) • (γ 0 : ℂ) = (γ 0 : ℂ)
          rw [sub_smul, one_smul]
          abel
        · apply Subtype.ext
          change (1 - (s : ℝ)) • (γPL 1 : ℂ) + (s : ℝ) • (γ 1 : ℂ) = (γPL 1 : ℂ)
          rw [γPL.target]
          change (1 - (s : ℝ)) • (γ 1 : ℂ) + (s : ℝ) • (γ 1 : ℂ) = (γ 1 : ℂ)
          rw [sub_smul, one_smul]
          abel }⟩
  let AS := extendBoundedIsotopy A hM
  have hAS0 : ∀ t, AS.toContinuousMap (t, ((0 : ℂ) : OnePoint ℂ)) = ((0 : ℂ) : OnePoint ℂ) :=
    fun t => by rw [extendBoundedIsotopy_coe, (hA_fix t).1]
  have hAS1 : ∀ t, AS.toContinuousMap (t, ((1 : ℂ) : OnePoint ℂ)) = ((1 : ℂ) : OnePoint ℂ) :=
    fun t => by rw [extendBoundedIsotopy_coe, (hA_fix t).2]
  have hASinf : ∀ t, AS.toContinuousMap (t, OnePoint.infty) = OnePoint.infty :=
    fun t => extendBoundedIsotopy_infty A hM t
  have hAS_p0 : AS.finalHomeomorph (((1 / 2 : ℂ) : OnePoint ℂ)) =
      (((1 / 2 : ℂ) : OnePoint ℂ)) := by
    rw [TauCeti.AmbientIsotopy.finalHomeomorph_apply, TauCeti.AmbientIsotopy.final_apply,
      extendBoundedIsotopy_coe]
    have h0 : (α (0, 0) : ℂ) = (1 / 2 : ℂ) := by
      change (γ 0 : ℂ) = 1 / 2
      rw [γ.source, TauCeti.ThricePuncturedSphere.coe_basePt]
    have h1 : (γPL 1 : ℂ) = (1 / 2 : ℂ) := by
      rw [γPL.target]
      change (γ 1 : ℂ) = 1 / 2
      rw [γ.target, TauCeti.ThricePuncturedSphere.coe_basePt]
    apply congrArg ((↑) : ℂ → OnePoint ℂ)
    calc
      A.toContinuousMap (1, 1 / 2) = A.toContinuousMap (1, (α (0, 0) : ℂ)) := by rw [h0]
      _ = (γPL 1 : ℂ) := hA_tr 1
      _ = 1 / 2 := h1
  have hAS_fix4 : ∀ s ∈ marked4, AS.finalHomeomorph s = s := by
    intro s hs
    rcases hs with rfl | rfl | rfl | rfl
    · simpa [TauCeti.AmbientIsotopy.finalHomeomorph_apply, TauCeti.AmbientIsotopy.final_apply]
        using hAS0 1
    · simpa [TauCeti.AmbientIsotopy.finalHomeomorph_apply, TauCeti.AmbientIsotopy.final_apply]
        using hAS1 1
    · simpa [TauCeti.AmbientIsotopy.finalHomeomorph_apply, TauCeti.AmbientIsotopy.final_apply]
        using hASinf 1
    · exact hAS_p0
  have hmem4 : ∀ x : OnePoint ℂ, AS.finalHomeomorph x ∈ marked4ᶜ ↔ x ∈ marked4ᶜ := by
    intro x
    constructor
    · intro hFx hx
      exact hFx ((hAS_fix4 x hx).symm ▸ hx)
    · intro hx hFx
      exact hx ((AS.finalHomeomorph.injective (hAS_fix4 _ hFx)) ▸ hFx)
  let f : X4 ≃ₜ X4 :=
    { toFun := fun x => ⟨AS.finalHomeomorph x.1, (hmem4 x.1).mpr x.2⟩
      invFun := fun x => ⟨AS.finalHomeomorph.symm x.1,
        (hmem4 _).mp (by simp [x.2])⟩
      left_inv := fun x => Subtype.ext (AS.finalHomeomorph.symm_apply_apply x.1)
      right_inv := fun x => Subtype.ext (AS.finalHomeomorph.apply_symm_apply x.1)
      continuous_toFun :=
        (AS.finalHomeomorph.continuous.comp continuous_subtype_val).subtype_mk _
      continuous_invFun :=
        (AS.finalHomeomorph.symm.continuous.comp continuous_subtype_val).subtype_mk _ }
  have hext_eq :
      Homeomorph.punctureExtend TopologicalSpace.hasPuncturedConnectedBasis_onePointComplex
        finite_marked4 f = AS.finalHomeomorph := by
    apply Homeomorph.ext
    intro x
    exact (congrFun (Homeomorph.punctureExtend_eq_of_continuous
      TopologicalSpace.hasPuncturedConnectedBasis_onePointComplex finite_marked4 f
      AS.finalHomeomorph.continuous (fun z => rfl)) x).symm
  have hf_mem : Homeomorph.MappingClassGroup.mk f ∈ pureOrientedSubgroup := by
    rw [mem_pureOrientedSubgroup_mk, hext_eq]
    exact ⟨hAS_fix4, Homeomorph.mem_isotopyIdentitySubgroup_iff.mpr ⟨AS, rfl⟩⟩
  refine ⟨⟨Homeomorph.MappingClassGroup.mk f, hf_mem⟩, ?_⟩
  let AY := restrictIsotopyToY AS hAS0 hAS1 hASinf
  have hAY_fix : AY.finalHomeomorph p0 = p0 := by
    apply Subtype.ext
    apply OnePoint.coe_injective
    rw [TauCeti.AmbientIsotopy.finalHomeomorph_apply, TauCeti.AmbientIsotopy.final_apply,
      restrictIsotopyToY_coe, TauCeti.ThricePuncturedSphere.coe_basePt,
      ← TauCeti.AmbientIsotopy.final_apply, ← TauCeti.AmbientIsotopy.finalHomeomorph_apply]
    exact hAS_p0
  have hAY_eq : ∀ x : X4,
      (((AY.finalHomeomorph (homeoX4ToComplP0 x).1 : Y) : ℂ) : OnePoint ℂ) = (f x).1 := by
    intro x
    rw [TauCeti.AmbientIsotopy.finalHomeomorph_apply, TauCeti.AmbientIsotopy.final_apply,
      restrictIsotopyToY_coe, homeoX4ToComplP0_coe,
      ← TauCeti.AmbientIsotopy.final_apply, ← TauCeti.AmbientIsotopy.finalHomeomorph_apply]
    rfl
  change pointPushFun ⟨Homeomorph.MappingClassGroup.mk f, hf_mem⟩ =
    FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)
  rw [pointPushFun_mk hf_mem AY hAY_fix hAY_eq]
  have htrack_eq : trackLoop AY hAY_fix =
      γPL.cast (by change p0 = α (0, 0); exact γ.source.symm)
        (by change p0 = α (0, 1); exact γ.target.symm) := by
    apply Path.ext
    funext t
    apply Subtype.ext
    apply OnePoint.coe_injective
    change (((AY.toContinuousMap (t, p0) : Y) : ℂ) : OnePoint ℂ) = ((γPL t : ℂ) : OnePoint ℂ)
    rw [restrictIsotopyToY_coe, extendBoundedIsotopy_coe]
    have h0 : (α (0, 0) : ℂ) = (p0 : ℂ) := congrArg Subtype.val γ.source
    rw [← h0, hA_tr t]
  rw [trackClass, htrack_eq]
  exact congrArg FundamentalGroup.fromPath (Quotient.sound hγPL_hom)

private lemma pointPushHom_injective : Function.Injective pointPushHom := by
  rw [injective_iff_map_eq_one]
  rintro ⟨m, hm⟩ hval
  obtain ⟨f, rfl⟩ := Homeomorph.MappingClassGroup.mk_surjective X4 m
  apply Subtype.ext
  change Homeomorph.MappingClassGroup.mk f = 1
  obtain ⟨Φ, hfix, heq⟩ := exists_lift_of_mem_pureOrientedSubgroup hm
  change pointPushFun ⟨Homeomorph.MappingClassGroup.mk f, hm⟩ = 1 at hval
  rw [pointPushFun_mk hm Φ hfix heq] at hval
  have hhom : (trackLoop Φ hfix).Homotopic (Path.refl p0) :=
    Path.Homotopic.Quotient.exact (congrArg FundamentalGroup.toPath hval)
  obtain ⟨α⟩ := hhom
  let αC : C(I × I, Y) := α.toContinuousMap
  have hα0 : ∀ t : I, αC (0, t) = Φ.toContinuousMap (t, p0) := fun t => α.map_zero_left t
  have hα1 : ∀ t : I, αC (1, t) = p0 := fun t => α.map_one_left t
  have hαs0 : ∀ s : I, αC (s, 0) = p0 := fun s =>
    (α.prop' s 0 (Or.inl rfl)).trans (trackLoop Φ hfix).source
  have hαs1 : ∀ s : I, αC (s, 1) = p0 := fun s =>
    (α.prop' s 1 (Or.inr rfl)).trans (trackLoop Φ hfix).target
  obtain ⟨R, n, hR, hball, hstep⟩ := exists_radius_and_depth αC
  obtain ⟨A, Q, γPL, hA_fix, -, hA_tr, hγ_dist, hQ_fst, hQ_end, hQ_0, hQ_1⟩ :=
    binarySubdivisionLift n hR αC hball hstep
  have hA_mem : ∀ t : I, ∀ z : ℂ, A.toContinuousMap (t, z) ∈ ({(0 : ℂ), 1}ᶜ : Set ℂ) ↔
      z ∈ ({(0 : ℂ), 1}ᶜ : Set ℂ) := by
    intro t z
    constructor
    · intro hAz hz
      rcases hz with rfl | rfl
      · exact hAz (Or.inl (hA_fix t).1)
      · exact hAz (Or.inr (hA_fix t).2)
    · intro hz hAz
      have hinj := (A.homeomorph t).injective
      rcases hAz with h | h
      · exact hz (Or.inl (hinj (by
          rw [TauCeti.AmbientIsotopy.homeomorph_apply, TauCeti.AmbientIsotopy.homeomorph_apply]
          exact h.trans (hA_fix t).1.symm)))
      · exact hz (Or.inr (hinj (by
          rw [TauCeti.AmbientIsotopy.homeomorph_apply, TauCeti.AmbientIsotopy.homeomorph_apply]
          exact h.trans (hA_fix t).2.symm)))
  let eYC : Y ≃ₜ ↥(({(0 : ℂ), 1}ᶜ : Set ℂ)) :=
    { toFun := fun y => ⟨(y : ℂ), by simp [y.2.1, y.2.2]⟩
      invFun := fun z => ⟨z.1, ⟨fun h0 => z.2 (Or.inl h0), fun h1 => z.2 (Or.inr h1)⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := continuous_induced_rng.mpr continuous_subtype_val
      continuous_invFun := continuous_induced_rng.mpr continuous_subtype_val }
  let AY : TauCeti.AmbientIsotopy Y :=
    (A.restrict ({(0 : ℂ), 1}ᶜ : Set ℂ) hA_mem).transport eYC.symm
  have hAY_coe : ∀ t y, (AY.toContinuousMap (t, y) : ℂ) = A.toContinuousMap (t, (y : ℂ)) :=
    fun t y => by
      dsimp only [AY]
      rw [TauCeti.AmbientIsotopy.transport_apply]
      change ((A.restrict ({(0 : ℂ), 1}ᶜ : Set ℂ) hA_mem).toContinuousMap (t, eYC y) : ℂ) =
        A.toContinuousMap (t, (y : ℂ))
      rw [TauCeti.AmbientIsotopy.coe_restrict_apply]
      rfl
  have hAY_p0 : ∀ t, AY.toContinuousMap (t, p0) = γPL t := fun t => by
    apply Subtype.ext
    rw [hAY_coe, ← hαs0 0, hA_tr t]
  have hAY_fin : ∀ y : Y, AY.finalHomeomorph y = (Q (0, y)).2 := fun y => by
    apply Subtype.ext
    rw [hQ_0 y, TauCeti.AmbientIsotopy.finalHomeomorph_apply, TauCeti.AmbientIsotopy.final_apply,
      hAY_coe, TauCeti.AmbientIsotopy.finalHomeomorph_apply, TauCeti.AmbientIsotopy.final_apply]
  let c' : C(I, ℂ) := ⟨fun t => (γPL t : ℂ), continuous_subtype_val.comp γPL.continuous⟩
  let v' : C(I, ℂ) := ⟨fun t => (αC (0, t) : ℂ) - (γPL t : ℂ),
    (continuous_subtype_val.comp (αC.continuous.comp (continuous_const.prodMk continuous_id))).sub
      c'.continuous⟩
  have hR2 : 0 < R / 2 := half_pos hR
  have hball' : ∀ t : I, closedBall (c' t) (R / 2) ⊆ ({(0 : ℂ), 1}ᶜ : Set ℂ) := by
    intro t z hz
    apply hball 0 t
    rw [mem_closedBall, dist_eq_norm] at hz ⊢
    change ‖z - (γPL t : ℂ)‖ ≤ R / 2 at hz
    have htri : ‖z - (αC (0, t) : ℂ)‖ ≤
        ‖z - (γPL t : ℂ)‖ + ‖(γPL t : ℂ) - (αC (0, t) : ℂ)‖ :=
      norm_sub_le_norm_sub_add_norm_sub _ _ _
    rw [norm_sub_rev (γPL t : ℂ)] at htri
    linarith [hγ_dist t]
  have hv' : ∀ t : I, ‖v' t‖ < R / 2 := fun t => hγ_dist t
  let QC : (I × Y) ≃ₜ (I × Y) := paramBallPushY hR2 c' v' hball' hv'
  have hv'0 : v' 0 = 0 := by
    change (αC (0, 0) : ℂ) - (γPL 0 : ℂ) = 0
    rw [γPL.source, sub_self]
  have hv'1 : v' 1 = 0 := by
    change (αC (0, 1) : ℂ) - (γPL 1 : ℂ) = 0
    rw [γPL.target, sub_self]
  let C : TauCeti.AmbientIsotopy Y :=
    { toFun := fun q => (QC q).2
      continuous_toFun := continuous_snd.comp QC.continuous
      map_zero_left' := fun y => by
        apply Subtype.ext
        rw [paramBallPushY_snd_coe, Homeomorph.normedBallPush_apply, hv'0, smul_zero, add_zero]
      isHomeomorph_total' := by
        have htot : (fun p : I × Y => (p.1, (QC p).2)) = QC := by
          funext p
          exact Prod.ext (paramBallPushY_fst hR2 c' v' hball' hv' p).symm rfl
        rw [htot]
        exact QC.isHomeomorph }
  have hC_fin : C.finalHomeomorph = Homeomorph.refl Y := by
    ext y
    rw [TauCeti.AmbientIsotopy.finalHomeomorph_apply, TauCeti.AmbientIsotopy.final_apply]
    change ((QC (1, y)).2 : ℂ) = (y : ℂ)
    rw [paramBallPushY_snd_coe, Homeomorph.normedBallPush_apply, hv'1, smul_zero, add_zero]
  let B : TauCeti.AmbientIsotopy Y := AY.trans C
  have hB_p0 : ∀ t : I, B.toContinuousMap (t, p0) = Φ.toContinuousMap (t, p0) := by
    intro t
    apply Subtype.ext
    rw [TauCeti.AmbientIsotopy.trans_apply]
    change ((QC (t, AY.toContinuousMap (t, p0))).2 : ℂ) = (Φ.toContinuousMap (t, p0) : ℂ)
    rw [hAY_p0 t, paramBallPushY_snd_coe]
    change Homeomorph.normedBallPush (c' t) hR2 (hv' t) (c' t) = (Φ.toContinuousMap (t, p0) : ℂ)
    rw [Homeomorph.normedBallPush_center]
    change (γPL t : ℂ) + ((αC (0, t) : ℂ) - (γPL t : ℂ)) = (Φ.toContinuousMap (t, p0) : ℂ)
    rw [add_sub_cancel, hα0 t]
  have hB_fin : B.finalHomeomorph = AY.finalHomeomorph := by
    rw [TauCeti.AmbientIsotopy.finalHomeomorph_trans, hC_fin]
    exact Homeomorph.ext (fun _ => rfl)
  let symmI : I ≃ₜ I :=
    { toFun := unitInterval.symm
      invFun := unitInterval.symm
      left_inv := unitInterval.symm_symm
      right_inv := unitInterval.symm_symm
      continuous_toFun := continuous_induced_rng.mpr (continuous_const.sub continuous_subtype_val)
      continuous_invFun :=
        continuous_induced_rng.mpr (continuous_const.sub continuous_subtype_val) }
  let revQ : (I × Y) ≃ₜ (I × Y) :=
    ((symmI.prodCongr (Homeomorph.refl Y)).trans Q).trans (symmI.prodCongr (Homeomorph.refl Y))
  have hrevQ_fst : ∀ p : I × Y, (revQ p).1 = p.1 := fun p => by
    change unitInterval.symm (Q (unitInterval.symm p.1, p.2)).1 = p.1
    rw [hQ_fst, unitInterval.symm_symm]
  have hrevQ_snd : ∀ p : I × Y, (revQ p).2 = (Q (unitInterval.symm p.1, p.2)).2 := fun _ => rfl
  let Qiso : TauCeti.AmbientIsotopy Y :=
    { toFun := fun p => (Q (unitInterval.symm p.1, p.2)).2
      continuous_toFun := continuous_snd.comp (Q.continuous.comp
        ((symmI.continuous.comp continuous_fst).prodMk continuous_snd))
      map_zero_left' := fun y => by
        rw [unitInterval.symm_zero]
        exact hQ_1 (fun t => by rw [hα1 t, hα1 0]) y
      isHomeomorph_total' := by
        have htot : (fun p : I × Y => (p.1, (Q (unitInterval.symm p.1, p.2)).2)) = revQ := by
          funext p
          exact Prod.ext (hrevQ_fst p).symm (hrevQ_snd p).symm
        rw [htot]
        exact revQ.isHomeomorph }
  have hQiso_p0 : ∀ t : I, Qiso.toContinuousMap (t, p0) = p0 := by
    intro t
    change (Q (unitInterval.symm t, p0)).2 = p0
    have h1 := hQ_end (unitInterval.symm t)
    rw [hαs0, hαs1] at h1
    exact h1
  have hQiso_fin : Qiso.finalHomeomorph = B.finalHomeomorph := by
    ext y
    rw [hB_fin, hAY_fin y, TauCeti.AmbientIsotopy.finalHomeomorph_apply,
      TauCeti.AmbientIsotopy.final_apply]
    change ((Q (unitInterval.symm 1, y)).2 : ℂ) = ((Q (0, y)).2 : ℂ)
    rw [unitInterval.symm_one]
  let Ψ : TauCeti.AmbientIsotopy Y := (Φ.trans B.symm).trans Qiso
  have hΨ_p0 : ∀ t : I, Ψ.toContinuousMap (t, p0) = p0 := by
    intro t
    rw [TauCeti.AmbientIsotopy.trans_apply, TauCeti.AmbientIsotopy.trans_apply,
      ← hB_p0 t, B.symm_apply_apply_slice t p0, hQiso_p0 t]
  have hΨ_fin : Ψ.finalHomeomorph = Φ.finalHomeomorph := by
    ext y
    rw [TauCeti.AmbientIsotopy.finalHomeomorph_trans,
      TauCeti.AmbientIsotopy.finalHomeomorph_trans,
      TauCeti.AmbientIsotopy.finalHomeomorph_symm, hQiso_fin]
    change (B.finalHomeomorph (B.finalHomeomorph.symm (Φ.finalHomeomorph y)) : ℂ) =
      (Φ.finalHomeomorph y : ℂ)
    rw [B.finalHomeomorph.apply_symm_apply]
  have hΨ_mem : ∀ t : I, ∀ y : Y, Ψ.toContinuousMap (t, y) ∈ ({p0}ᶜ : Set Y) ↔
      y ∈ ({p0}ᶜ : Set Y) := by
    intro t y
    constructor
    · intro hΨy hy
      rw [mem_singleton_iff.mp hy] at hΨy
      exact hΨy (hΨ_p0 t)
    · intro hy hΨy
      have hinj := (Ψ.homeomorph t).injective
      have hEq : Ψ.homeomorph t y = Ψ.homeomorph t p0 := by
        rw [TauCeti.AmbientIsotopy.homeomorph_apply, TauCeti.AmbientIsotopy.homeomorph_apply,
          mem_singleton_iff.mp hΨy, hΨ_p0 t]
      exact hy (hinj hEq)
  let ΨX : TauCeti.AmbientIsotopy X4 :=
    (Ψ.restrict ({p0}ᶜ : Set Y) hΨ_mem).transport homeoX4ToComplP0.symm
  rw [Homeomorph.MappingClassGroup.mk_eq_one_iff]
  refine ⟨ΨX, ?_⟩
  ext x
  have h1 : ΨX.finalHomeomorph x =
      homeoX4ToComplP0.symm ⟨Ψ.toContinuousMap (1, (homeoX4ToComplP0 x).1),
        (hΨ_mem 1 _).mpr (homeoX4ToComplP0 x).2⟩ := by
    dsimp only [ΨX]
    rw [TauCeti.AmbientIsotopy.finalHomeomorph_apply, TauCeti.AmbientIsotopy.final_apply,
      TauCeti.AmbientIsotopy.transport_apply, Homeomorph.symm_symm]
    congr 1
    apply Subtype.ext
    exact TauCeti.AmbientIsotopy.coe_restrict_apply _ _ _ _
  rw [h1]
  have h2 : (⟨Ψ.toContinuousMap (1, (homeoX4ToComplP0 x).1),
      (hΨ_mem 1 _).mpr (homeoX4ToComplP0 x).2⟩ : ↥({p0}ᶜ : Set Y)) = homeoX4ToComplP0 (f x) := by
    apply Subtype.ext
    apply Subtype.ext
    apply OnePoint.coe_injective
    have hfin1 : Ψ.toContinuousMap (1, (homeoX4ToComplP0 x).1) =
        Ψ.finalHomeomorph (homeoX4ToComplP0 x).1 := by
      rw [TauCeti.AmbientIsotopy.finalHomeomorph_apply, TauCeti.AmbientIsotopy.final_apply]
    change ((Ψ.toContinuousMap (1, (homeoX4ToComplP0 x).1) : ℂ) : OnePoint ℂ) =
      (((homeoX4ToComplP0 (f x)).1 : ℂ) : OnePoint ℂ)
    rw [hfin1, hΨ_fin, heq x, homeoX4ToComplP0_coe]
  rw [h2, homeoX4ToComplP0.symm_apply_apply]

private def pureOrientedMulEquivFreeGroup : pureOrientedSubgroup ≃* FreeGroup (Fin 2) :=
  (MulEquiv.ofBijective pointPushHom ⟨pointPushHom_injective, pointPushHom_surjective⟩).trans
    TauCeti.ThricePuncturedSphere.fundamentalGroupMulEquivFreeGroup

private lemma fg_and_isVirtuallyFree_X4 :
    Group.FG (Homeomorph.MappingClassGroup X4) ∧
      Group.IsVirtuallyFree (Homeomorph.MappingClassGroup X4) :=
  (Group.fg_and_isVirtuallyFree_iff_exists_mulEquiv_freeGroupFin
    (Homeomorph.MappingClassGroup X4)).mpr
    ⟨pureOrientedSubgroup, 2, finiteIndex_pureOrientedSubgroup,
      ⟨pureOrientedMulEquivFreeGroup.symm⟩⟩

private lemma linearIndependent_complex_one_I :
    ∃ e₁ e₂ : ℂ, LinearIndependent ℝ ![e₁, e₂] := by
  refine ⟨1, Complex.I, ?_⟩
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Complex.real_smul, mul_one] at hc
  have hre := congrArg Complex.re hc
  have him := congrArg Complex.im hc
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
    Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero, Complex.zero_re,
    Complex.add_im, Complex.mul_im, zero_add, Complex.zero_im] at hre him
  fin_cases i
  · exact hre
  · exact him

private lemma nonempty_homeo_X4_complex_compl_three :
    Nonempty (X4 ≃ₜ ↥(({(0 : ℂ), 1, 2}ᶜ : Set ℂ))) := by
  let S_half : Set ℂ := {(0 : ℂ), 1, 1 / 2}
  have himg : ((↑) : ℂ → OnePoint ℂ) '' S_halfᶜ = marked4ᶜ := by
    ext w
    induction w using OnePoint.rec with
    | infty =>
      simp [marked4]
    | coe z =>
      simp only [mem_image, mem_compl_iff, OnePoint.coe_eq_coe, exists_eq_right, S_half, marked4,
        mem_insert_iff, mem_singleton_iff, OnePoint.coe_ne_infty, false_or]
  let e1 : ↥(S_halfᶜ : Set ℂ) ≃ₜ X4 :=
    (OnePoint.isOpenEmbedding_coe.homeomorphImage S_halfᶜ).trans (Homeomorph.setCongr himg)
  let U : Set ℂ := ({(0 : ℂ), 1}ᶜ : Set ℂ)
  have hU : IsOpen U ∧ IsConnected U := by
    have hfin : ({(0 : ℂ), 1} : Set ℂ).Finite := by simp
    simpa [U, Set.compl_eq_univ_sdiff] using
      isOpen_univ.isConnected_sdiff_of_finite isConnected_univ linearIndependent_complex_one_I hfin
  obtain ⟨k, hk_mem, hkhalf⟩ := Homeomorph.exists_mem_normedBallPushSubgroup_apply_eq
    hU.1 hU.2 (by norm_num [U] : (1 / 2 : ℂ) ∈ U) (by norm_num [U] : (2 : ℂ) ∈ U)
  have hk0 : k 0 = 0 := Homeomorph.apply_eq_self_of_mem_normedBallPushSubgroup hk_mem (by simp [U])
  have hk1 : k 1 = 1 := Homeomorph.apply_eq_self_of_mem_normedBallPushSubgroup hk_mem (by simp [U])
  have hk_mem_iff : ∀ z : ℂ, k z ∈ ({(0 : ℂ), 1, 2}ᶜ : Set ℂ) ↔ z ∈ S_halfᶜ := by
    intro z
    constructor
    · intro hkz hz
      rcases hz with rfl | rfl | rfl
      · exact hkz (Or.inl hk0)
      · exact hkz (Or.inr (Or.inl hk1))
      · exact hkz (Or.inr (Or.inr hkhalf))
    · intro hz hkz
      rcases hkz with h | h | h
      · exact hz (Or.inl (k.injective (h.trans hk0.symm)))
      · exact hz (Or.inr (Or.inl (k.injective (h.trans hk1.symm))))
      · exact hz (Or.inr (Or.inr (k.injective (h.trans hkhalf.symm))))
  let e2 : ↥(S_halfᶜ : Set ℂ) ≃ₜ ↥(({(0 : ℂ), 1, 2}ᶜ : Set ℂ)) :=
    { toFun := fun z => ⟨k z.1, (hk_mem_iff z.1).mpr z.2⟩
      invFun := fun z => ⟨k.symm z.1, (hk_mem_iff _).mp (by simp [z.2])⟩
      left_inv := fun z => Subtype.ext (k.symm_apply_apply z.1)
      right_inv := fun z => Subtype.ext (k.apply_symm_apply z.1)
      continuous_toFun := (k.continuous.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (k.symm.continuous.comp continuous_subtype_val).subtype_mk _ }
  exact ⟨e1.symm.trans e2⟩

end LowComplexityFourPuncturedSphere

namespace Group

/-- The mapping class group of the four-punctured sphere `ℂ \ {0, 1, 2}` (type `(0, 0, 4)`) is
finitely generated and virtually free. -/
theorem fg_and_isVirtuallyFree_mappingClassGroup_complex_compl_three :
    Group.FG (Homeomorph.MappingClassGroup ↥(({(0 : ℂ), 1, 2}ᶜ : Set ℂ))) ∧
      Group.IsVirtuallyFree (Homeomorph.MappingClassGroup ↥(({(0 : ℂ), 1, 2}ᶜ : Set ℂ))) := by
  obtain ⟨e⟩ := LowComplexityFourPuncturedSphere.nonempty_homeo_X4_complex_compl_three
  exact Group.fg_and_isVirtuallyFree_of_mulEquiv (Homeomorph.MappingClassGroup.congr e)
    LowComplexityFourPuncturedSphere.fg_and_isVirtuallyFree_X4

end Group

end
