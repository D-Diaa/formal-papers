/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Topology.Homotopy.PathTrack
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.CategoryTheory.Bicategory.Adjunction.Basic
public import Mathlib.CategoryTheory.Bicategory.LocallyGroupoid
public import Mathlib.Topology.Homotopy.HomotopyGroup

import TauCeti.AlgebraicTopology.Sphere.HomotopyGroup

/-!
# The Fundamental 2-Groupoid Bicategory and Track-Discrete Spaces

Building on `PaperLib.Topology.Homotopy.PathTrack`, this module equips any topological space `X`
with its *fundamental `2`-groupoid* `PaperLib.FundamentalTwoGroupoid X` (`Π₂(X)`), a locally
groupoidal bicategory with `0`-cells `X`, `1`-morphisms `Path a.as b.as`, and `2`-morphisms
`Path.Track p q`. Every path `p : a ⟶ b` promotes to an internal adjoint equivalence
(`PaperLib.FundamentalTwoGroupoid.equivalenceOfPath p`), continuous maps `φ : C(X, Y)` induce
strict pseudofunctors `Π₂(X) ⥤ᵖ Π₂(Y)` (`PaperLib.FundamentalTwoGroupoid.strictMap φ`,
`PaperLib.FundamentalTwoGroupoid.map φ`), `2`-isomorphism classes recover `FundamentalGroupoid X`,
and `Aut (𝟙 (mk x))` is abelian and isomorphic to `π₂(X, x)`
(`PaperLib.FundamentalTwoGroupoid.autIdMulEquivPiTwo x`). We also characterize *track-discrete*
(`1`-truncated) spaces (`PaperLib.IsTrackDiscreteSpace X`) via `∀ x, Subsingleton (π₂(X, x))` and
separate `ℝ` from `S² ⊆ ℝ³`.

All results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main definitions

* `PaperLib.FundamentalTwoGroupoid`: the locally groupoidal bicategory `Π₂(X)`
  (`instCategoryStruct`, `instHomGroupoid`, `instBicategory`, `instIsLocallyGroupoid`).
* `PaperLib.FundamentalTwoGroupoid.reflTransSymmIso`,
  `PaperLib.FundamentalTwoGroupoid.symmTransReflIso`,
  `PaperLib.FundamentalTwoGroupoid.equivalenceOfPath`: `2`-isomorphism quasi-inverses and internal
  adjoint equivalences for paths in `Π₂(X)`.
* `PaperLib.FundamentalTwoGroupoid.strictMap`, `PaperLib.FundamentalTwoGroupoid.map`: strict
  pseudofunctorial pushforward `Π₂(X) ⥤ᵖ Π₂(Y)` along `φ : C(X, Y)`.
* `PaperLib.FundamentalTwoGroupoid.homotopyReflEquivGenLoopTwo`,
  `PaperLib.FundamentalTwoGroupoid.trackReflEquivPiTwo`,
  `PaperLib.FundamentalTwoGroupoid.autIdMulEquivPiTwo`: identification of endomorphisms of
  `𝟙 (mk x)` with `π₂(X, x)`.
* `PaperLib.IsTrackDiscreteSpace`: typeclass of track-discrete (`1`-truncated) topological spaces.

## Main results

* `PaperLib.Path.Track.hcomp_assoc`, `PaperLib.Path.Track.whiskerRight_refl_vcomp_transRefl`,
  `PaperLib.Path.Track.whiskerLeft_refl_vcomp_reflTrans`,
  `PaperLib.Path.Track.transAssoc_refl_vcomp_whiskerLeft_reflTrans`,
  `PaperLib.Path.Track.pentagon_tracks`: associator, unitor, triangle, and Mac Lane pentagon
  coherences on tracks.
* `PaperLib.FundamentalTwoGroupoid.nonempty_iso_iff_homotopic`,
  `PaperLib.FundamentalTwoGroupoid.nonempty_iso_iff_fundamentalGroupoid_eq`: `Π₁(X)` truncation
  equivalences.
* `PaperLib.FundamentalTwoGroupoid.comp_comm_of_id`,
  `PaperLib.FundamentalTwoGroupoid.instCommGroupAutId`: Eckmann–Hilton commutativity on
  endomorphisms of identity `1`-morphisms.
* `PaperLib.isTrackDiscreteSpace_iff_forall_subsingleton_pi_two`,
  `PaperLib.Homeomorph.isTrackDiscreteSpace_iff`, `PaperLib.Convex.isTrackDiscreteSpace`,
  `PaperLib.IsTrackDiscreteSpace.instOfTopologicalVectorSpace`,
  `PaperLib.isTrackDiscreteSpace_real`, `PaperLib.not_isTrackDiscreteSpace_sphere_fin_three`,
  `PaperLib.exists_not_twoHomotopic_sphere_fin_three`,
  `PaperLib.exists_nontrivial_isTrackDiscreteSpace`,
  `PaperLib.exists_nontrivial_not_isTrackDiscreteSpace`: `π₂` characterization of track-discrete
  spaces, convex/`ℝ` positive witnesses, and `S² ⊆ ℝ³` negative witnesses.

## References

* K. A. Hardie, K. H. Kamps, and R. W. Kieboom, *A Homotopy 2-Groupoid of a Hausdorff Space*,
  Applied Categorical Structures (2000), doi:10.1007/978-94-017-2529-3_11.
* G. W. Whitehead, *Elements of Homotopy Theory*, Springer-Verlag, New York (1978),
  doi:10.1007/978-1-4612-6318-0.
* T. tom Dieck, *Algebraic Topology*, European Mathematical Society, Zürich (2008),
  doi:10.4171/048.

## Tags

fundamental 2-groupoid, bicategory, homotopy, tracks, Eckmann-Hilton, track-discrete
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.Bicategory Set
open scoped unitInterval Topology Topology.Homotopy

universe u v w

namespace PaperLib

/-! ### Track Reparametrization Coherence for Bicategory Axioms -/

namespace Path.Track

section Coherence

open _root_.Path
open _root_.Path.Track

variable {X : Type u} [TopologicalSpace X] {x y z d' : X}

private lemma transAssoc_apply_eq_affineInterp {w' : X} (p : Path x y) (q : Path y z)
    (r : Path z w') (s t : I) :
    Homotopy.transAssoc p q r (s, t) =
      (p.trans (q.trans r)) (Homotopy.affineInterp Homotopy.assocParam (s, t)) :=
  congrArg (p.trans (q.trans r)) <| Subtype.ext <| by
    change (σ (σ s) : ℝ) * (t : ℝ) + (σ s : ℝ) * Homotopy.transAssocReparamAux t = _
    rw [Homotopy.coe_affineInterp, Homotopy.coe_assocParam]
    simp only [unitInterval.coe_symm_eq]; ring

private lemma transRefl_apply_eq_affineInterp (p : Path x y) (s t : I) :
    Homotopy.transRefl p (s, t) = p (Homotopy.affineInterp Homotopy.transReflParam (s, t)) :=
  congrArg p <| Subtype.ext <| by
    change (σ (σ s) : ℝ) * (t : ℝ) + (σ s : ℝ) * Homotopy.transReflReparamAux t = _
    rw [Homotopy.coe_affineInterp, Homotopy.coe_transReflParam]
    simp only [unitInterval.coe_symm_eq]; ring

private lemma reflTrans_apply_eq_affineInterp (p : Path x y) (s t : I) :
    Homotopy.reflTrans p (s, t) = p (Homotopy.affineInterp Homotopy.reflTransParam (s, t)) :=
  congrArg p <| Subtype.ext <| by
    change 1 - ((σ (σ s) : ℝ) * (σ t : ℝ) + (σ s : ℝ) * Homotopy.transReflReparamAux (σ t)) = _
    rw [Homotopy.coe_affineInterp, Homotopy.coe_reflTransParam]
    simp only [unitInterval.coe_symm_eq]; ring

/-- Associativity naturality of horizontal track composition with respect to `transAssoc`. -/
theorem hcomp_assoc {f f' : Path x y} {g g' : Path y z} {h h' : Path z d'}
    (η₁ : Track f f') (η₂ : Track g g') (η₃ : Track h h') :
    ((η₁.hcomp η₂).hcomp η₃).vcomp (Track.mk (Homotopy.transAssoc f' g' h')) =
      (Track.mk (Homotopy.transAssoc f g h)).vcomp (η₁.hcomp (η₂.hcomp η₃)) := by
  induction η₁ with | mk A => induction η₂ with | mk B => induction η₃ with | mk C =>
  refine mk_eq_mk_iff.mpr <| Homotopy.twoHomotopic_reparam_naturality
    (A.hcomp (B.hcomp C)) ((A.hcomp B).hcomp C)
    (Homotopy.transAssoc f g h) (Homotopy.transAssoc f' g' h') Homotopy.assocParam
    Homotopy.assocParam_zero Homotopy.assocParam_one (fun s t ↦ ?_)
    (transAssoc_apply_eq_affineInterp f g h)
    (transAssoc_apply_eq_affineInterp f' g' h')
  simp only [Homotopy.hcomp_apply, Homotopy.eval_apply, ContinuousMap.Homotopy.curry_apply,
    ContinuousMap.HomotopyWith.coe_toHomotopy, Homotopy.coe_assocParam,
    Homotopy.transAssocReparamAux]
  split_ifs with h₁ h₂ h₃ h₄ h₅ <;>
    first
    | (exfalso; linarith [t.2.1, t.2.2])
    | rfl
    | exact congrArg _ (Prod.ext rfl (Subtype.ext (by dsimp; ring)))

/-- Naturality of the right unitor track `transRefl` with respect to right whiskering by `refl`. -/
theorem whiskerRight_refl_vcomp_transRefl {f g : Path x y} (η : Track f g) :
    (Track.whiskerRight η (Path.refl y)).vcomp (Track.mk (Homotopy.transRefl g)) =
      (Track.mk (Homotopy.transRefl f)).vcomp η := by
  induction η with | mk F =>
  refine mk_eq_mk_iff.mpr <| Homotopy.twoHomotopic_reparam_naturality
    F (F.hcomp (Path.Homotopy.refl (Path.refl y))) (Homotopy.transRefl f) (Homotopy.transRefl g)
    Homotopy.transReflParam Homotopy.transReflParam_zero Homotopy.transReflParam_one
    (fun s t ↦ ?_) (transRefl_apply_eq_affineInterp f) (transRefl_apply_eq_affineInterp g)
  rw [Homotopy.hcomp_apply]; split_ifs with ht
  · rw [Homotopy.transReflParam_of_le ht]; rfl
  · rw [Homotopy.transReflParam_of_gt ht]; exact (F.target s).symm

/-- Naturality of the left unitor track `reflTrans` with respect to left whiskering by `refl`. -/
theorem whiskerLeft_refl_vcomp_reflTrans {f g : Path x y} (η : Track f g) :
    (Track.whiskerLeft (Path.refl x) η).vcomp (Track.mk (Homotopy.reflTrans g)) =
      (Track.mk (Homotopy.reflTrans f)).vcomp η := by
  induction η with | mk F =>
  refine mk_eq_mk_iff.mpr <| Homotopy.twoHomotopic_reparam_naturality
    F ((Path.Homotopy.refl (Path.refl x)).hcomp F) (Homotopy.reflTrans f) (Homotopy.reflTrans g)
    Homotopy.reflTransParam Homotopy.reflTransParam_zero Homotopy.reflTransParam_one
    (fun s t ↦ ?_) (reflTrans_apply_eq_affineInterp f) (reflTrans_apply_eq_affineInterp g)
  rw [Homotopy.hcomp_apply]; split_ifs with ht
  · rw [Homotopy.reflTransParam_of_le ht]; exact (F.source s).symm
  · rw [Homotopy.reflTransParam_of_gt ht]; rfl

private def halfLeft : C(I, I) :=
  ⟨fun u ↦ ⟨(u : ℝ) / 2, ⟨by linarith [u.2.1], by linarith [u.2.2]⟩⟩,
    Continuous.subtype_mk (by fun_prop) _⟩

private lemma coe_halfLeft (u : I) : (halfLeft u : ℝ) = (u : ℝ) / 2 := rfl

private def halfRight : C(I, I) :=
  ⟨fun u ↦ ⟨((u : ℝ) + 1) / 2, ⟨by linarith [u.2.1], by linarith [u.2.2]⟩⟩,
    Continuous.subtype_mk (by fun_prop) _⟩

private lemma coe_halfRight (u : I) : (halfRight u : ℝ) = ((u : ℝ) + 1) / 2 := rfl

private def concatParam (a b : C(I, I)) (ha : a 1 = 1) (hb : b 0 = 0) : C(I, I) where
  toFun t := if (t : ℝ) ≤ 1 / 2 then halfLeft (a (unitIntervalDoubleLeft t))
    else halfRight (b (unitIntervalDoubleRight t))
  continuous_toFun :=
    continuous_if_le continuous_subtype_val continuous_const (by fun_prop) (by fun_prop)
      fun t ht ↦ by
        rw [unitIntervalDoubleLeft_of_eq_half ht, unitIntervalDoubleRight_of_eq_half ht, ha, hb]
        exact Subtype.ext (by norm_num [halfLeft, halfRight])

private lemma coe_concatParam_of_le {a b : C(I, I)} {ha : a 1 = 1} {hb : b 0 = 0} {t : I}
    (ht : (t : ℝ) ≤ 1 / 2) :
    (concatParam a b ha hb t : ℝ) = (a (unitIntervalDoubleLeft t) : ℝ) / 2 := by
  dsimp [concatParam]; rw [ite_eq_left ht]; rfl

private lemma coe_concatParam_of_gt {a b : C(I, I)} {ha : a 1 = 1} {hb : b 0 = 0} {t : I}
    (ht : ¬ (t : ℝ) ≤ 1 / 2) :
    (concatParam a b ha hb t : ℝ) = ((b (unitIntervalDoubleRight t) : ℝ) + 1) / 2 := by
  dsimp [concatParam]; rw [ite_eq_right ht]; rfl

private lemma coe_unitIntervalDoubleLeft_of_le {t : I} (ht : (t : ℝ) ≤ 1 / 2) :
    (unitIntervalDoubleLeft t : ℝ) = 2 * t := congrArg Subtype.val (unitIntervalDoubleLeft_of_le ht)

private lemma coe_unitIntervalDoubleRight_of_gt {t : I} (ht : ¬ (t : ℝ) ≤ 1 / 2) :
    (unitIntervalDoubleRight t : ℝ) = 2 * t - 1 :=
  congrArg Subtype.val (unitIntervalDoubleRight_of_gt ht)

private lemma concatParam_zero {a b : C(I, I)} {ha : a 1 = 1} {hb : b 0 = 0} (ha0 : a 0 = 0) :
    concatParam a b ha hb 0 = 0 := Subtype.ext <| by
  rw [coe_concatParam_of_le (t := 0) (by norm_num), unitIntervalDoubleLeft_zero, ha0]; norm_num

private lemma concatParam_one {a b : C(I, I)} {ha : a 1 = 1} {hb : b 0 = 0} (hb1 : b 1 = 1) :
    concatParam a b ha hb 1 = 1 := Subtype.ext <| by
  rw [coe_concatParam_of_gt (t := 1) (by norm_num), unitIntervalDoubleRight_one, hb1]; norm_num

private lemma coe_concatParam_id_id {ha : (ContinuousMap.id I) 1 = 1}
    {hb : (ContinuousMap.id I) 0 = 0} (t : I) : (concatParam (.id I) (.id I) ha hb t : ℝ) = t := by
  by_cases ht : (t : ℝ) ≤ 1 / 2
  · rw [coe_concatParam_of_le ht, ContinuousMap.id_apply, coe_unitIntervalDoubleLeft_of_le ht]; ring
  · rw [coe_concatParam_of_gt ht, ContinuousMap.id_apply, coe_unitIntervalDoubleRight_of_gt ht]
    ring

private def IsReparamHomotopy (γ : Path x y) (r₀ r₁ : C(I, I)) {p q : Path x y}
    (F : Path.Homotopy p q) : Prop :=
  ∃ α : C(I × I, I), (∀ t, α (0, t) = r₀ t) ∧ (∀ t, α (1, t) = r₁ t) ∧
    (∀ s, α (s, 0) = 0) ∧ (∀ s, α (s, 1) = 1) ∧ ∀ s t, F (s, t) = γ (α (s, t))

private lemma IsReparamHomotopy.track_eq {γ : Path x y} {r₀ r₁ r₀' r₁' : C(I, I)}
    {p q : Path x y} {F G : Path.Homotopy p q}
    (hF : IsReparamHomotopy γ r₀ r₁ F) (hG : IsReparamHomotopy γ r₀' r₁' G)
    (h₀ : ∀ t, (r₀ t : ℝ) = r₀' t) (h₁ : ∀ t, (r₁ t : ℝ) = r₁' t) : Track.mk F = Track.mk G := by
  obtain ⟨α, hα₀, hα₁, hαl, hαr, hFα⟩ := hF
  obtain ⟨β, hβ₀, hβ₁, hβl, hβr, hGβ⟩ := hG
  exact mk_eq_mk_iff.mpr <| Homotopy.twoHomotopic_of_factor_path γ α β
    (fun ⟨s, t⟩ ↦ hFα s t) (fun ⟨s, t⟩ ↦ hGβ s t)
    (fun t ↦ (hα₀ t).trans ((Subtype.ext (h₀ t)).trans (hβ₀ t).symm))
    (fun t ↦ (hα₁ t).trans ((Subtype.ext (h₁ t)).trans (hβ₁ t).symm)) hαl hβl hαr hβr

private lemma IsReparamHomotopy.push {δ γ : Path x y} {r₀ r₁ : C(I, I)} {p q : Path x y}
    {F : Path.Homotopy p q} (hF : IsReparamHomotopy δ r₀ r₁ F) (ρ : C(I, I))
    (hρ₀ : ρ 0 = 0) (hρ₁ : ρ 1 = 1) (hδ : ∀ u, δ u = γ (ρ u)) :
    IsReparamHomotopy γ (ρ.comp r₀) (ρ.comp r₁) F := by
  obtain ⟨α, hα₀, hα₁, hαl, hαr, hFα⟩ := hF
  exact ⟨ρ.comp α, fun t ↦ congrArg ρ (hα₀ t), fun t ↦ congrArg ρ (hα₁ t),
    fun s ↦ (congrArg ρ (hαl s)).trans hρ₀, fun s ↦ (congrArg ρ (hαr s)).trans hρ₁,
    fun s t ↦ (hFα s t).trans (hδ (α (s, t)))⟩

private lemma IsReparamHomotopy.vcomp {γ : Path x y} {r₀ r₁ r₁' r₂ : C(I, I)}
    {p q w : Path x y} {F : Path.Homotopy p q} {G : Path.Homotopy q w}
    (hF : IsReparamHomotopy γ r₀ r₁ F) (hG : IsReparamHomotopy γ r₁' r₂ G)
    (hmid : ∀ t, (r₁ t : ℝ) = r₁' t) : IsReparamHomotopy γ r₀ r₂ (F.trans G) := by
  obtain ⟨α, hα₀, hα₁, hαl, hαr, hFα⟩ := hF
  obtain ⟨β, hβ₀, hβ₁, hβl, hβr, hGβ⟩ := hG
  refine ⟨⟨fun st ↦ if (st.1 : ℝ) ≤ 1 / 2 then α (unitIntervalDoubleLeft st.1, st.2)
    else β (unitIntervalDoubleRight st.1, st.2),
    continuous_if_le (continuous_subtype_val.comp continuous_fst) continuous_const
      (by fun_prop) (by fun_prop) fun st hst ↦ by
        rw [unitIntervalDoubleLeft_of_eq_half hst, unitIntervalDoubleRight_of_eq_half hst,
          hα₁, hβ₀]
        exact Subtype.ext (hmid st.2)⟩, ?_, ?_, ?_, ?_, ?_⟩
  · intro t; change (if ((0 : I) : ℝ) ≤ 1 / 2 then _ else _) = _
    rw [ite_eq_left (by norm_num)]; simp [hα₀]
  · intro t; change (if ((1 : I) : ℝ) ≤ 1 / 2 then _ else _) = _
    rw [ite_eq_right (by norm_num)]; simp [hβ₁]
  · intro s; dsimp; split_ifs <;> simp [hαl, hβl]
  · intro s; dsimp; split_ifs <;> simp [hαr, hβr]
  · intro s t; rw [Homotopy.trans_apply]; dsimp; split_ifs with hs
    · rw [unitIntervalDoubleLeft_of_le hs, hFα]
    · rw [unitIntervalDoubleRight_of_gt hs, hGβ]

private lemma IsReparamHomotopy.hcomp {γ₁ : Path x y} {γ₂ : Path y z}
    {a₀ a₁ b₀ b₁ : C(I, I)} {f f' : Path x y} {g g' : Path y z}
    {F : Path.Homotopy f f'} {G : Path.Homotopy g g'}
    (hF : IsReparamHomotopy γ₁ a₀ a₁ F) (hG : IsReparamHomotopy γ₂ b₀ b₁ G) :
    ∃ (ha₀ : a₀ 1 = 1) (ha₁ : a₁ 1 = 1) (hb₀ : b₀ 0 = 0) (hb₁ : b₁ 0 = 0),
      IsReparamHomotopy (γ₁.trans γ₂) (concatParam a₀ b₀ ha₀ hb₀)
        (concatParam a₁ b₁ ha₁ hb₁) (F.hcomp G) := by
  obtain ⟨α, hα₀, hα₁, hαl, hαr, hFα⟩ := hF
  obtain ⟨β, hβ₀, hβ₁, hβl, hβr, hGβ⟩ := hG
  refine ⟨(hα₀ 1).symm.trans (hαr 0), (hα₁ 1).symm.trans (hαr 1),
    (hβ₀ 0).symm.trans (hβl 0), (hβ₁ 0).symm.trans (hβl 1),
    ⟨fun st ↦ if (st.2 : ℝ) ≤ 1 / 2 then halfLeft (α (st.1, unitIntervalDoubleLeft st.2))
      else halfRight (β (st.1, unitIntervalDoubleRight st.2)),
      continuous_if_le (continuous_subtype_val.comp continuous_snd) continuous_const
        (by fun_prop) (by fun_prop) fun st hst ↦ by
          rw [unitIntervalDoubleLeft_of_eq_half hst, unitIntervalDoubleRight_of_eq_half hst,
            hαr, hβl]
          exact Subtype.ext (by norm_num [halfLeft, halfRight])⟩, ?_, ?_, ?_, ?_, ?_⟩
  · intro t; dsimp [concatParam]; split_ifs <;> simp [hα₀, hβ₀]
  · intro t; dsimp [concatParam]; split_ifs <;> simp [hα₁, hβ₁]
  · intro s; change (if ((0 : I) : ℝ) ≤ 1 / 2 then _ else _) = _
    rw [ite_eq_left (by norm_num), unitIntervalDoubleLeft_zero, hαl]
    exact Subtype.ext (by simp [halfLeft])
  · intro s; change (if ((1 : I) : ℝ) ≤ 1 / 2 then _ else _) = _
    rw [ite_eq_right (by norm_num), unitIntervalDoubleRight_one, hβr]
    exact Subtype.ext (by norm_num [halfRight])
  · intro s t; rw [Homotopy.hcomp_apply]; dsimp; split_ifs with ht
    · rw [Path.trans_apply_of_eq_two_mul γ₁ γ₂ (α (s, unitIntervalDoubleLeft t))
          (by rw [coe_halfLeft]; ring),
        unitIntervalDoubleLeft_of_le ht, ← hFα]; rfl
    · rw [Path.trans_apply_of_eq_two_mul_sub_one γ₁ γ₂ (β (s, unitIntervalDoubleRight t))
          (by rw [coe_halfRight]; ring),
        unitIntervalDoubleRight_of_gt ht, ← hGβ]; rfl

private lemma isReparamHomotopy_refl (p : Path x y) :
    IsReparamHomotopy p (.id I) (.id I) (Path.Homotopy.refl p) :=
  ⟨ContinuousMap.snd, fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl, fun _ _ ↦ rfl⟩

private lemma isReparamHomotopy_transAssoc {w' : X} (p : Path x y) (q : Path y z) (r : Path z w') :
    IsReparamHomotopy (p.trans (q.trans r)) Homotopy.assocParam (.id I)
      (Homotopy.transAssoc p q r) :=
  ⟨Homotopy.affineInterp Homotopy.assocParam,
    fun _ ↦ Subtype.ext (by simp), fun _ ↦ Subtype.ext (by simp),
    fun _ ↦ Subtype.ext (by simp), fun _ ↦ Subtype.ext (by simp),
    transAssoc_apply_eq_affineInterp p q r⟩

private lemma isReparamHomotopy_transRefl (p : Path x y) :
    IsReparamHomotopy p Homotopy.transReflParam (.id I) (Homotopy.transRefl p) :=
  ⟨Homotopy.affineInterp Homotopy.transReflParam,
    fun _ ↦ Subtype.ext (by simp), fun _ ↦ Subtype.ext (by simp),
    fun _ ↦ Subtype.ext (by simp), fun _ ↦ Subtype.ext (by simp),
    transRefl_apply_eq_affineInterp p⟩

private lemma isReparamHomotopy_reflTrans (p : Path x y) :
    IsReparamHomotopy p Homotopy.reflTransParam (.id I) (Homotopy.reflTrans p) :=
  ⟨Homotopy.affineInterp Homotopy.reflTransParam,
    fun _ ↦ Subtype.ext (by simp), fun _ ↦ Subtype.ext (by simp),
    fun _ ↦ Subtype.ext (by simp), fun _ ↦ Subtype.ext (by simp),
    reflTrans_apply_eq_affineInterp p⟩

/-- Track-level triangle coherence: `(α_{f, 1, g}) ≫ (f ◁ λ_g) = ρ_f ▷ g`. -/
theorem transAssoc_refl_vcomp_whiskerLeft_reflTrans (f : Path x y) (g : Path y z) :
    (Track.mk (Homotopy.transAssoc f (Path.refl y) g)).vcomp
        (Track.whiskerLeft f (Track.mk (Homotopy.reflTrans g))) =
      Track.whiskerRight (Track.mk (Homotopy.transRefl f)) g := by
  obtain ⟨ha₀, _, hb₀, _, hWL⟩ := (isReparamHomotopy_refl f).hcomp (isReparamHomotopy_reflTrans g)
  obtain ⟨_, _, _, _, hWR⟩ := (isReparamHomotopy_transRefl f).hcomp (isReparamHomotopy_refl g)
  let M := concatParam (.id I) Homotopy.reflTransParam ha₀ hb₀
  have hM0 : M 0 = 0 := concatParam_zero rfl
  have hM1 : M 1 = 1 := concatParam_one Homotopy.reflTransParam_one
  have hfg : ∀ u, (f.trans ((Path.refl y).trans g)) u = (f.trans g) (M u) := by
    intro u; simp only [M, concatParam, ContinuousMap.coe_mk, ContinuousMap.id_apply]
    rw [Path.trans_apply]; split_ifs with hu
    · rw [Path.trans_apply_of_eq_two_mul f g (unitIntervalDoubleLeft u)
          (by rw [coe_halfLeft]; ring),
        unitIntervalDoubleLeft_of_le hu]
    · rw [Path.trans_apply_of_eq_two_mul_sub_one f g
          (Homotopy.reflTransParam (unitIntervalDoubleRight u)) (by rw [coe_halfRight]; ring),
        unitIntervalDoubleRight_of_gt hu, Path.trans_apply]
      split_ifs with h₂
      · rw [Homotopy.reflTransParam_of_le h₂]; exact g.source.symm
      · rw [Homotopy.reflTransParam_of_gt h₂]
  have hAssoc := IsReparamHomotopy.push (isReparamHomotopy_transAssoc f (Path.refl y) g)
    M hM0 hM1 hfg
  refine (hAssoc.vcomp hWL fun _ ↦ rfl).track_eq hWR (fun t ↦ ?_)
    (fun t ↦ (coe_concatParam_id_id t).trans (coe_concatParam_id_id t).symm)
  change (M (Homotopy.assocParam t) : ℝ) = _
  dsimp only [M]
  by_cases ht1 : (t : ℝ) ≤ 1 / 4
  · have ht2 : (t : ℝ) ≤ 1 / 2 := by linarith
    have ha := Homotopy.coe_assocParam_of_le_quarter ht1
    have ha2 : (Homotopy.assocParam t : ℝ) ≤ 1 / 2 := by linarith
    have hdl : (unitIntervalDoubleLeft t : ℝ) = 2 * t := coe_unitIntervalDoubleLeft_of_le ht2
    rw [coe_concatParam_of_le ha2, ContinuousMap.id_apply, coe_unitIntervalDoubleLeft_of_le ha2,
      coe_concatParam_of_le ht2, Homotopy.transReflParam_of_le (by linarith)]
    dsimp only; rw [ha, hdl]
  · by_cases ht2 : (t : ℝ) ≤ 1 / 2
    · have ha := Homotopy.coe_assocParam_of_quarter_half ht1 ht2
      have ha2 : ¬ (Homotopy.assocParam t : ℝ) ≤ 1 / 2 := by linarith
      have hdl : (unitIntervalDoubleLeft t : ℝ) = 2 * t := coe_unitIntervalDoubleLeft_of_le ht2
      have hdr : (unitIntervalDoubleRight (Homotopy.assocParam t) : ℝ) =
          2 * Homotopy.assocParam t - 1 := coe_unitIntervalDoubleRight_of_gt ha2
      rw [coe_concatParam_of_gt ha2, Homotopy.reflTransParam_of_le (by linarith),
        coe_concatParam_of_le ht2, Homotopy.transReflParam_of_gt (by linarith)]
      norm_num
    · have ha := Homotopy.coe_assocParam_of_gt_half ht2
      have ha2 : ¬ (Homotopy.assocParam t : ℝ) ≤ 1 / 2 := by linarith
      have hdr_t : (unitIntervalDoubleRight t : ℝ) = 2 * t - 1 :=
        coe_unitIntervalDoubleRight_of_gt ht2
      have hdr_a : (unitIntervalDoubleRight (Homotopy.assocParam t) : ℝ) =
          2 * Homotopy.assocParam t - 1 := coe_unitIntervalDoubleRight_of_gt ha2
      rw [coe_concatParam_of_gt ha2, Homotopy.reflTransParam_of_gt (by linarith),
        coe_concatParam_of_gt ht2, ContinuousMap.id_apply]
      dsimp only; rw [hdr_a, hdr_t, ha]; ring

/-- Track-level Mac Lane pentagon coherence for four composable paths. -/
theorem pentagon_tracks {e' : X} (f : Path x y) (g : Path y z) (h : Path z d') (i : Path d' e') :
    (((Track.whiskerRight (Track.mk (Homotopy.transAssoc f g h)) i).vcomp
        (Track.mk (Homotopy.transAssoc f (g.trans h) i))).vcomp
        (Track.whiskerLeft f (Track.mk (Homotopy.transAssoc g h i)))) =
      (Track.mk (Homotopy.transAssoc (f.trans g) h i)).vcomp
        (Track.mk (Homotopy.transAssoc f g (h.trans i))) := by
  let γ := f.trans (g.trans (h.trans i))
  obtain ⟨ha₀, _, hb₀, _, hF₃⟩ :=
    (isReparamHomotopy_refl f).hcomp (isReparamHomotopy_transAssoc g h i)
  let ρ₃ := concatParam (.id I) Homotopy.assocParam ha₀ hb₀
  have hρ₃₀ : ρ₃ 0 = 0 := concatParam_zero rfl
  have hρ₃₁ : ρ₃ 1 = 1 := concatParam_one Homotopy.assocParam_one
  have hγ₃ : ∀ u, (f.trans ((g.trans h).trans i)) u = γ (ρ₃ u) := by
    intro u; simp only [ρ₃, concatParam, ContinuousMap.coe_mk, ContinuousMap.id_apply]
    rw [Path.trans_apply]; split_ifs with hu
    · rw [Path.trans_apply_of_eq_two_mul f _ (unitIntervalDoubleLeft u)
          (by rw [coe_halfLeft]; ring),
        unitIntervalDoubleLeft_of_le hu]
    · rw [Path.trans_apply_of_eq_two_mul_sub_one f _
          (Homotopy.assocParam (unitIntervalDoubleRight u)) (by rw [coe_halfRight]; ring),
        unitIntervalDoubleRight_of_gt hu]
      exact congrFun (congrArg DFunLike.coe (Homotopy.trans_assoc_reparam g h i)) _
  have hF₂ := IsReparamHomotopy.push (isReparamHomotopy_transAssoc f (g.trans h) i)
    ρ₃ hρ₃₀ hρ₃₁ hγ₃
  let ρ₂ := ρ₃.comp Homotopy.assocParam
  have hρ₂₀ : ρ₂ 0 = 0 := (congrArg ρ₃ Homotopy.assocParam_zero).trans hρ₃₀
  have hρ₂₁ : ρ₂ 1 = 1 := (congrArg ρ₃ Homotopy.assocParam_one).trans hρ₃₁
  have hγ₂ : ∀ u, ((f.trans (g.trans h)).trans i) u = γ (ρ₂ u) := fun u ↦
    (congrFun (congrArg DFunLike.coe (Homotopy.trans_assoc_reparam f (g.trans h) i)) u).trans
      (hγ₃ (Homotopy.assocParam u))
  obtain ⟨ha₁, _, hb₁, _, hF₁_raw⟩ :=
    (isReparamHomotopy_transAssoc f g h).hcomp (isReparamHomotopy_refl i)
  let c := concatParam Homotopy.assocParam (.id I) ha₁ hb₁
  have hF₁ := IsReparamHomotopy.push hF₁_raw ρ₂ hρ₂₀ hρ₂₁ hγ₂
  have hLHS := (hF₁.vcomp hF₂ fun u ↦ by
    change (ρ₂ (concatParam (.id I) (.id I) _ _ u) : ℝ) = (ρ₂ u : ℝ)
    exact congrArg (fun z : I ↦ (ρ₂ z : ℝ)) (Subtype.ext (coe_concatParam_id_id u))).vcomp hF₃
    fun _ ↦ rfl
  have hR₁ := IsReparamHomotopy.push (γ := γ)
    (isReparamHomotopy_transAssoc (f.trans g) h i) Homotopy.assocParam
    Homotopy.assocParam_zero Homotopy.assocParam_one
    (fun u ↦ congrFun (congrArg DFunLike.coe (Homotopy.trans_assoc_reparam f g (h.trans i))) u)
  refine hLHS.track_eq (hR₁.vcomp (isReparamHomotopy_transAssoc f g (h.trans i)) fun _ ↦ rfl)
    (fun t ↦ ?_) (fun t ↦ coe_concatParam_id_id t)
  change (ρ₃ (Homotopy.assocParam (c t)) : ℝ) =
    (Homotopy.assocParam (Homotopy.assocParam t) : ℝ)
  dsimp only [ρ₃]
  by_cases ht1 : (t : ℝ) ≤ 1 / 8
  · have hdl := coe_unitIntervalDoubleLeft_of_le (show (t : ℝ) ≤ 1 / 2 by linarith)
    have hc : (c t : ℝ) = 2 * t := by
      dsimp only [c]; rw [coe_concatParam_of_le (by linarith),
        Homotopy.coe_assocParam_of_le_quarter (by linarith), hdl]; ring
    have ha1 : (Homotopy.assocParam (c t) : ℝ) = 4 * t := by
      rw [Homotopy.coe_assocParam_of_le_quarter (by linarith), hc]; ring
    have hr1 := Homotopy.coe_assocParam_of_le_quarter (show (t : ℝ) ≤ 1 / 4 by linarith)
    rw [coe_concatParam_of_le (by linarith), ContinuousMap.id_apply,
      coe_unitIntervalDoubleLeft_of_le (by linarith), ha1,
      Homotopy.coe_assocParam_of_le_quarter (by linarith), hr1]; ring
  · by_cases ht2 : (t : ℝ) ≤ 1 / 4
    · have hdl := coe_unitIntervalDoubleLeft_of_le (show (t : ℝ) ≤ 1 / 2 by linarith)
      have hc : (c t : ℝ) = t + 1 / 8 := by
        dsimp only [c]; rw [coe_concatParam_of_le (by linarith),
          Homotopy.coe_assocParam_of_quarter_half (by linarith) (by linarith), hdl]; ring
      have ha1 : (Homotopy.assocParam (c t) : ℝ) = t + 3 / 8 := by
        rw [Homotopy.coe_assocParam_of_quarter_half (by linarith) (by linarith), hc]; ring
      have hdr : (unitIntervalDoubleRight (Homotopy.assocParam (c t)) : ℝ) = 2 * t - 1 / 4 := by
        rw [coe_unitIntervalDoubleRight_of_gt (by linarith), ha1]; ring
      have hr1 := Homotopy.coe_assocParam_of_le_quarter ht2
      rw [coe_concatParam_of_gt (by linarith), Homotopy.coe_assocParam_of_le_quarter (by linarith),
        hdr, Homotopy.coe_assocParam_of_quarter_half (by linarith) (by linarith), hr1]; ring
    · by_cases ht3 : (t : ℝ) ≤ 1 / 2
      · have hdl := coe_unitIntervalDoubleLeft_of_le ht3
        have hc : (c t : ℝ) = (2 * t + 1) / 4 := by
          dsimp only [c]; rw [coe_concatParam_of_le ht3,
            Homotopy.coe_assocParam_of_gt_half (by linarith), hdl]; ring
        have ha1 : (Homotopy.assocParam (c t) : ℝ) = (2 * t + 2) / 4 := by
          rw [Homotopy.coe_assocParam_of_quarter_half (by linarith) (by linarith), hc]; ring
        have hdr : (unitIntervalDoubleRight (Homotopy.assocParam (c t)) : ℝ) = t := by
          rw [coe_unitIntervalDoubleRight_of_gt (by linarith), ha1]; ring
        have hr1 := Homotopy.coe_assocParam_of_quarter_half ht2 ht3
        rw [coe_concatParam_of_gt (by linarith),
          Homotopy.coe_assocParam_of_quarter_half (by linarith) (by linarith), hdr,
          Homotopy.coe_assocParam_of_gt_half (by linarith), hr1]; ring
      · have hdr_t := coe_unitIntervalDoubleRight_of_gt ht3
        have hc : (c t : ℝ) = t := by
          dsimp only [c]; rw [coe_concatParam_of_gt ht3, ContinuousMap.id_apply, hdr_t]; ring
        have ha1 : (Homotopy.assocParam (c t) : ℝ) = 1 / 2 * (t + 1) := by
          rw [Homotopy.coe_assocParam_of_gt_half (by linarith), hc]
        have hdr : (unitIntervalDoubleRight (Homotopy.assocParam (c t)) : ℝ) = t := by
          rw [coe_unitIntervalDoubleRight_of_gt (by linarith), ha1]; ring
        have hr1 := Homotopy.coe_assocParam_of_gt_half ht3
        rw [coe_concatParam_of_gt (by linarith),
          Homotopy.coe_assocParam_of_gt_half (by linarith), hdr,
          Homotopy.coe_assocParam_of_gt_half (by linarith), hr1]; ring

end Coherence

end Path.Track

/-! ### The Fundamental 2-Groupoid Bicategory `Π₂(X)` -/

/-- The fundamental `2`-groupoid `Π₂(X)` of a topological space `X`: objects (`0`-cells) are points
of `X`, `1`-morphisms are continuous paths, and `2`-morphisms are tracks `Path.Track p q`. -/
@[ext]
structure FundamentalTwoGroupoid (X : Type u) where
  /-- View a point of `FundamentalTwoGroupoid X` in the underlying space `X`. -/
  as : X

namespace FundamentalTwoGroupoid

/-- Canonical bijection between `FundamentalTwoGroupoid X` and `X`. -/
@[expose, simps]
def equiv (X : Type u) : FundamentalTwoGroupoid X ≃ X :=
  ⟨fun x ↦ x.as, fun x ↦ ⟨x⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- `FundamentalTwoGroupoid X` is empty iff `X` is empty. -/
theorem isEmpty_iff (X : Type u) : IsEmpty (FundamentalTwoGroupoid X) ↔ IsEmpty X :=
  (equiv X).isEmpty_congr

/-- Transfer `IsEmpty` from `X` to `FundamentalTwoGroupoid X`. -/
instance instIsEmpty {X : Type u} [IsEmpty X] : IsEmpty (FundamentalTwoGroupoid X) :=
  (equiv X).isEmpty

/-- `FundamentalTwoGroupoid X` is nonempty iff `X` is nonempty. -/
theorem nonempty_iff (X : Type u) : Nonempty (FundamentalTwoGroupoid X) ↔ Nonempty X :=
  (equiv X).nonempty_congr

/-- Transfer `Nonempty` from `X` to `FundamentalTwoGroupoid X`. -/
instance instNonempty {X : Type u} [Nonempty X] : Nonempty (FundamentalTwoGroupoid X) :=
  (equiv X).nonempty

/-- `FundamentalTwoGroupoid X` is a subsingleton iff `X` is a subsingleton. -/
theorem subsingleton_iff (X : Type u) :
    Subsingleton (FundamentalTwoGroupoid X) ↔ Subsingleton X := (equiv X).subsingleton_congr

/-- Transfer `Subsingleton` from `X` to `FundamentalTwoGroupoid X`. -/
instance instSubsingleton {X : Type u} [Subsingleton X] :
    Subsingleton (FundamentalTwoGroupoid X) :=
  (equiv X).subsingleton

/-- Transfer `Nontrivial` from `X` to `FundamentalTwoGroupoid X`. -/
instance instNontrivial {X : Type u} [Nontrivial X] : Nontrivial (FundamentalTwoGroupoid X) :=
  (equiv X).nontrivial

/-- Transfer `Inhabited` from `X` to `FundamentalTwoGroupoid X`. -/
instance instInhabited {X : Type u} [Inhabited X] : Inhabited (FundamentalTwoGroupoid X) :=
  ⟨⟨default⟩⟩

section Space

variable {X : Type u} {Y : Type v} {Z : Type w}
  [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

/-- `CategoryStruct` on `FundamentalTwoGroupoid X` with `1`-morphisms `Path a.as b.as`. -/
instance instCategoryStruct : CategoryStruct (FundamentalTwoGroupoid X) where
  Hom a b := Path a.as b.as
  id a := Path.refl a.as
  comp f g := f.trans g

/-- Identity `1`-morphism in `FundamentalTwoGroupoid X` is `Path.refl`. -/
theorem id_eq_path_refl (a : FundamentalTwoGroupoid X) : 𝟙 a = Path.refl a.as := rfl

/-- Composition of `1`-morphisms in `FundamentalTwoGroupoid X` is `Path.trans`. -/
theorem comp_eq_trans {a b c : FundamentalTwoGroupoid X} (f : a ⟶ b) (g : b ⟶ c) :
    f ≫ g = f.trans g := rfl

/-- Hom-groupoid structure on `a ⟶ b` in `FundamentalTwoGroupoid X` via `Path.Track`. -/
instance instHomGroupoid (a b : FundamentalTwoGroupoid X) : Groupoid.{u} (a ⟶ b) where
  Hom p q := Path.Track p q
  id p := Path.Track.id p
  comp η θ := η.vcomp θ
  inv η := η.symm
  id_comp := Path.Track.id_vcomp
  comp_id := Path.Track.vcomp_id
  assoc := Path.Track.vcomp_assoc
  inv_comp := Path.Track.symm_vcomp
  comp_inv := Path.Track.vcomp_symm

/-- Identity `2`-morphism in `FundamentalTwoGroupoid X` is `Path.Track.id`. -/
theorem id₂_eq_track_id {a b : FundamentalTwoGroupoid X} (p : a ⟶ b) : 𝟙 p = Path.Track.id p := rfl

/-- Vertical composition of `2`-morphisms in `FundamentalTwoGroupoid X` is `Path.Track.vcomp`. -/
theorem comp₂_eq_vcomp {a b : FundamentalTwoGroupoid X} {p q r : a ⟶ b} (η : p ⟶ q) (θ : q ⟶ r) :
    η ≫ θ = η.vcomp θ := rfl

/-- Inverse `2`-morphism in `FundamentalTwoGroupoid X` is `Path.Track.symm`. -/
theorem inv₂_eq_symm {a b : FundamentalTwoGroupoid X} {p q : a ⟶ b} (η : p ⟶ q) :
    Groupoid.inv η = η.symm := rfl

private lemma vcomp_eq_vcomp_symm_of_eq_vcomp {a b : FundamentalTwoGroupoid X} {p q r : a ⟶ b}
    {η : p ⟶ q} {θ : q ⟶ r} {ψ : p ⟶ r} (h : ψ = η.vcomp θ) :
    η = ψ.vcomp θ.symm := by
  rw [h, Path.Track.vcomp_assoc, Path.Track.vcomp_symm, Path.Track.vcomp_id]

/-- Locally groupoidal bicategory structure on `FundamentalTwoGroupoid X`. -/
instance instBicategory : Bicategory.{u, u} (FundamentalTwoGroupoid X) where
  whiskerLeft f _ _ η := Path.Track.whiskerLeft f η
  whiskerRight η g := Path.Track.whiskerRight η g
  associator f g h :=
    (Groupoid.isoEquivHom _ _).symm (Path.Track.mk (Path.Homotopy.transAssoc f g h))
  leftUnitor f := (Groupoid.isoEquivHom _ _).symm (Path.Track.mk (Path.Homotopy.reflTrans f))
  rightUnitor f := (Groupoid.isoEquivHom _ _).symm (Path.Track.mk (Path.Homotopy.transRefl f))
  whiskerLeft_id f g := Path.Track.whiskerLeft_id_track f g
  whiskerLeft_comp f _ _ _ η θ := Path.Track.whiskerLeft_vcomp f η θ
  id_whiskerLeft {a b f g} η := by
    change Path.Track.whiskerLeft (Path.refl a.as) η =
      (Path.Track.mk (Path.Homotopy.reflTrans f)).vcomp
        (η.vcomp (Path.Track.mk (Path.Homotopy.reflTrans g)).symm)
    rw [← Path.Track.vcomp_assoc]
    exact vcomp_eq_vcomp_symm_of_eq_vcomp
      (PaperLib.Path.Track.whiskerLeft_refl_vcomp_reflTrans η).symm
  comp_whiskerLeft {a b c d} f g {h h'} η := by
    change Path.Track.whiskerLeft (f.trans g) η =
      (Path.Track.mk (Path.Homotopy.transAssoc f g h)).vcomp
        ((Path.Track.whiskerLeft f (Path.Track.whiskerLeft g η)).vcomp
          (Path.Track.mk (Path.Homotopy.transAssoc f g h')).symm)
    have h₁ := PaperLib.Path.Track.hcomp_assoc (Path.Track.id f) (Path.Track.id g) η
    rw [Path.Track.hcomp_id] at h₁
    change (Path.Track.whiskerLeft (f.trans g) η).vcomp
        (Path.Track.mk (Path.Homotopy.transAssoc f g h')) =
      (Path.Track.mk (Path.Homotopy.transAssoc f g h)).vcomp
        (Path.Track.whiskerLeft f (Path.Track.whiskerLeft g η)) at h₁
    rw [← Path.Track.vcomp_assoc]
    exact vcomp_eq_vcomp_symm_of_eq_vcomp h₁.symm
  id_whiskerRight f g := Path.Track.whiskerRight_id_track f g
  comp_whiskerRight η θ i := Path.Track.vcomp_whiskerRight η θ i
  whiskerRight_id {a b f g} η := by
    change Path.Track.whiskerRight η (Path.refl b.as) =
      (Path.Track.mk (Path.Homotopy.transRefl f)).vcomp
        (η.vcomp (Path.Track.mk (Path.Homotopy.transRefl g)).symm)
    rw [← Path.Track.vcomp_assoc]
    exact vcomp_eq_vcomp_symm_of_eq_vcomp
      (PaperLib.Path.Track.whiskerRight_refl_vcomp_transRefl η).symm
  whiskerRight_comp {a b c d f f'} η g h := by
    change Path.Track.whiskerRight η (g.trans h) =
      (Path.Track.mk (Path.Homotopy.transAssoc f g h)).symm.vcomp
        ((Path.Track.whiskerRight (Path.Track.whiskerRight η g) h).vcomp
          (Path.Track.mk (Path.Homotopy.transAssoc f' g h)))
    have h₁ := PaperLib.Path.Track.hcomp_assoc η (Path.Track.id g) (Path.Track.id h)
    rw [Path.Track.hcomp_id] at h₁
    change (Path.Track.whiskerRight (Path.Track.whiskerRight η g) h).vcomp
        (Path.Track.mk (Path.Homotopy.transAssoc f' g h)) =
      (Path.Track.mk (Path.Homotopy.transAssoc f g h)).vcomp
        (Path.Track.whiskerRight η (g.trans h)) at h₁
    rw [h₁, ← Path.Track.vcomp_assoc, Path.Track.symm_vcomp, Path.Track.id_vcomp]
  whisker_assoc {a b c d} f {g g'} η h := by
    change Path.Track.whiskerRight (Path.Track.whiskerLeft f η) h =
      (Path.Track.mk (Path.Homotopy.transAssoc f g h)).vcomp
        ((Path.Track.whiskerLeft f (Path.Track.whiskerRight η h)).vcomp
          (Path.Track.mk (Path.Homotopy.transAssoc f g' h)).symm)
    have h₁ := PaperLib.Path.Track.hcomp_assoc (Path.Track.id f) η (Path.Track.id h)
    change (Path.Track.whiskerRight (Path.Track.whiskerLeft f η) h).vcomp
        (Path.Track.mk (Path.Homotopy.transAssoc f g' h)) =
      (Path.Track.mk (Path.Homotopy.transAssoc f g h)).vcomp
        (Path.Track.whiskerLeft f (Path.Track.whiskerRight η h)) at h₁
    rw [← Path.Track.vcomp_assoc]
    exact vcomp_eq_vcomp_symm_of_eq_vcomp h₁.symm
  whisker_exchange η θ :=
    (Path.Track.whiskerLeft_vcomp_whiskerRight η θ).trans
      (Path.Track.whiskerRight_vcomp_whiskerLeft η θ).symm
  pentagon f g h i :=
    (Path.Track.vcomp_assoc _ _ _).symm.trans (PaperLib.Path.Track.pentagon_tracks f g h i)
  triangle f g := PaperLib.Path.Track.transAssoc_refl_vcomp_whiskerLeft_reflTrans f g

/-- `FundamentalTwoGroupoid X` is a locally groupoidal bicategory (`(2, 1)`-category). -/
instance instIsLocallyGroupoid : IsLocallyGroupoid (FundamentalTwoGroupoid X) := inferInstance

/-- The unit `2`-isomorphism `𝟙 a ≅ p ≫ p.symm` of `p : a ⟶ b` in `Π₂(X)`. -/
@[expose, simps!]
def reflTransSymmIso {a b : FundamentalTwoGroupoid X} (p : a ⟶ b) : 𝟙 a ≅ p ≫ p.symm :=
  (Groupoid.isoEquivHom _ _).symm (Path.Track.reflTransSymm p)

/-- The counit `2`-isomorphism `p.symm ≫ p ≅ 𝟙 b` of `p : a ⟶ b` in `Π₂(X)`. -/
@[expose, simps!]
def symmTransReflIso {a b : FundamentalTwoGroupoid X} (p : a ⟶ b) : p.symm ≫ p ≅ 𝟙 b :=
  (Groupoid.isoEquivHom _ _).symm (Path.Track.reflSymmTrans p).symm

/-- Every `1`-morphism `p : a ⟶ b` in `FundamentalTwoGroupoid X` promotes to an internal adjoint
equivalence `a ≌ b` with quasi-inverse `p.symm`. -/
@[expose] def equivalenceOfPath {a b : FundamentalTwoGroupoid X} (p : a ⟶ b) : a ≌ b :=
  Bicategory.Equivalence.mkOfAdjointifyCounit (reflTransSymmIso p) (symmTransReflIso p)

/-- The forward `1`-morphism of `equivalenceOfPath p` is `p`. -/
@[simp] theorem equivalenceOfPath_hom {a b : FundamentalTwoGroupoid X} (p : a ⟶ b) :
    (equivalenceOfPath p).hom = p := rfl

/-- The quasi-inverse `1`-morphism of `equivalenceOfPath p` is `p.symm`. -/
@[simp] theorem equivalenceOfPath_inv {a b : FundamentalTwoGroupoid X} (p : a ⟶ b) :
    (equivalenceOfPath p).inv = p.symm := rfl

private lemma track_mk_eq_eqToHom_comp_mk_comp_eqToHom {W : Type*} [TopologicalSpace W]
    {a b : FundamentalTwoGroupoid W} {p q p' q' : a ⟶ b}
    (F : Path.Homotopy p q) (F' : Path.Homotopy p' q')
    (hp : p = p') (hq : q = q') (h : ∀ w, F w = F' w) :
    (Path.Track.mk F : p ⟶ q) = eqToHom hp ≫ Path.Track.mk F' ≫ eqToHom hq.symm := by
  subst hp hq; simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  exact congrArg Path.Track.mk (DFunLike.ext F F' h)

/-- Core data for the strict pseudofunctor `Π₂(φ)` induced by `φ : C(X, Y)`. -/
@[expose] def strictMapCore (φ : C(X, Y)) :
    StrictPseudofunctorCore (FundamentalTwoGroupoid X) (FundamentalTwoGroupoid Y) where
  obj a := ⟨φ a.as⟩
  map p := p.map φ.continuous
  map₂ η := Path.Track.map η φ
  map₂_id p := Path.Track.map_id_track p φ
  map₂_comp η θ := Path.Track.map_vcomp η θ φ
  map_id _ := rfl
  map_comp f g := f.map_trans g φ.continuous
  map₂_whisker_left {a b c} f {g g'} η := by
    obtain ⟨G, rfl⟩ := Path.Track.mk_surjective η
    refine track_mk_eq_eqToHom_comp_mk_comp_eqToHom (a := ⟨φ a.as⟩) (b := ⟨φ c.as⟩)
      (((Path.Homotopy.refl f).hcomp G).map φ)
      ((Path.Homotopy.refl (f.map φ.continuous)).hcomp (G.map φ))
      (f.map_trans g φ.continuous) (f.map_trans g' φ.continuous) fun ⟨s, t⟩ ↦ ?_
    simp only [Path.Homotopy.map_apply, Function.comp_apply, Path.Homotopy.hcomp_apply]
    split_ifs <;> rfl
  map₂_whisker_right {a b c} {f f'} η g := by
    obtain ⟨F, rfl⟩ := Path.Track.mk_surjective η
    refine track_mk_eq_eqToHom_comp_mk_comp_eqToHom (a := ⟨φ a.as⟩) (b := ⟨φ c.as⟩)
      ((F.hcomp (Path.Homotopy.refl g)).map φ)
      ((F.map φ).hcomp (Path.Homotopy.refl (g.map φ.continuous)))
      (f.map_trans g φ.continuous) (f'.map_trans g φ.continuous) fun ⟨s, t⟩ ↦ ?_
    simp only [Path.Homotopy.map_apply, Function.comp_apply, Path.Homotopy.hcomp_apply]
    split_ifs <;> rfl
  map₂_left_unitor {a b} f := by
    refine (track_mk_eq_eqToHom_comp_mk_comp_eqToHom (a := ⟨φ a.as⟩) (b := ⟨φ b.as⟩)
      ((Path.Homotopy.reflTrans f).map φ) (Path.Homotopy.reflTrans (f.map φ.continuous))
      (by rw [(Path.refl a.as).map_trans f φ.continuous]; rfl) rfl (fun _ ↦ rfl)).trans ?_
    simp only [eqToHom_refl, Category.comp_id]; rfl
  map₂_right_unitor {a b} f := by
    refine (track_mk_eq_eqToHom_comp_mk_comp_eqToHom (a := ⟨φ a.as⟩) (b := ⟨φ b.as⟩)
      ((Path.Homotopy.transRefl f).map φ) (Path.Homotopy.transRefl (f.map φ.continuous))
      (by rw [f.map_trans (Path.refl b.as) φ.continuous]; rfl) rfl (fun _ ↦ rfl)).trans ?_
    simp only [eqToHom_refl, Category.comp_id]; rfl
  map₂_associator {a b c d} f g h := by
    refine track_mk_eq_eqToHom_comp_mk_comp_eqToHom (a := ⟨φ a.as⟩) (b := ⟨φ d.as⟩)
      ((Path.Homotopy.transAssoc f g h).map φ)
      (Path.Homotopy.transAssoc (f.map φ.continuous) (g.map φ.continuous) (h.map φ.continuous))
      (by simp only [Path.map_trans])
      (by simp only [Path.map_trans]) fun ⟨s, t⟩ ↦ ?_
    change φ ((f.trans (g.trans h)) _) =
      ((f.map φ.continuous).trans ((g.map φ.continuous).trans (h.map φ.continuous))) _
    simp only [← Path.map_trans]; rfl

/-- Strict pseudofunctor `Π₂(X) → Π₂(Y)` induced by `φ : C(X, Y)`. -/
@[expose, simps!]
def strictMap (φ : C(X, Y)) :
    StrictPseudofunctor (FundamentalTwoGroupoid X) (FundamentalTwoGroupoid Y) :=
  StrictPseudofunctor.mk' (strictMapCore φ)

/-- Pseudofunctor `Π₂(φ) : Π₂(X) ⥤ᵖ Π₂(Y)` induced by `φ : C(X, Y)`. -/
@[expose, simps!]
def map (φ : C(X, Y)) : FundamentalTwoGroupoid X ⥤ᵖ FundamentalTwoGroupoid Y :=
  (strictMap φ).toPseudofunctor

/-- Two `1`-morphisms `p, q : a ⟶ b` in `Π₂(X)` are `2`-isomorphic iff `Path.Homotopic p q`. -/
@[grind =]
theorem nonempty_iso_iff_homotopic {a b : FundamentalTwoGroupoid X} {p q : a ⟶ b} :
    Nonempty (p ≅ q) ↔ Path.Homotopic p q :=
  ⟨fun ⟨e⟩ ↦ Path.Track.nonempty_iff_homotopic.mp ⟨e.hom⟩,
    fun ⟨F⟩ ↦ ⟨(Groupoid.isoEquivHom p q).symm (Path.Track.mk F)⟩⟩

/-- Two paths `p, q : Path x y` are `2`-isomorphic in `Π₂(X)` iff they define equal morphisms in
`FundamentalGroupoid X`. -/
theorem nonempty_iso_iff_fundamentalGroupoid_eq {x y : X} {p q : Path x y} :
    Nonempty (@Iso (mk x ⟶ mk y) _ p q) ↔
      FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk p) =
        FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk q) := by
  rw [nonempty_iso_iff_homotopic (a := mk x) (b := mk y),
    FundamentalGroupoid.fromPath_eq_iff_homotopic]

/-- Eckmann–Hilton commutativity on endomorphisms of `𝟙 a` in any bicategory `B`. -/
theorem comp_comm_of_id {B : Type*} [Bicategory B] {a : B} (α β : 𝟙 a ⟶ 𝟙 a) :
    α ≫ β = β ≫ α := by
  have hex := Bicategory.whisker_exchange β α
  rw [Bicategory.id_whiskerLeft, Bicategory.whiskerRight_id, Bicategory.unitors_equal,
    Bicategory.unitors_inv_equal] at hex
  simp only [Category.assoc, Iso.inv_hom_id_assoc] at hex
  rw [cancel_epi (ρ_ (𝟙 a)).hom, ← Category.assoc, ← Category.assoc,
    cancel_mono (ρ_ (𝟙 a)).inv] at hex
  exact hex

/-- The vertical automorphism group `Aut (𝟙 a)` at any `0`-cell `a : FundamentalTwoGroupoid X` is
abelian (Eckmann–Hilton). -/
instance instCommGroupAutId (a : FundamentalTwoGroupoid X) : CommGroup (Aut (𝟙 a)) where
  mul_comm x y := by ext; exact comp_comm_of_id y.asIso.hom x.asIso.hom

/-- `Homeomorph.finTwoArrow` identifies `Cube.boundary (Fin 2)` with
`unitInterval.squareBoundary`. -/
theorem finTwoArrow_mem_squareBoundary_iff {y : Fin 2 → I} :
    Homeomorph.finTwoArrow y ∈ unitInterval.squareBoundary ↔ y ∈ Cube.boundary (Fin 2) := by
  simp only [Homeomorph.finTwoArrow_apply, unitInterval.mem_squareBoundary_iff, Cube.boundary,
    Set.mem_ofPred_eq, Fin.exists_fin_two, or_assoc]

/-- Canonical bijection between relative self-homotopies of `Path.refl x` and `Ω^ (Fin 2) X x`. -/
@[expose]
def homotopyReflEquivGenLoopTwo (x : X) :
    Path.Homotopy (Path.refl x) (Path.refl x) ≃ Ω^ (Fin 2) X x where
  toFun F :=
    ⟨F.toContinuousMap.comp (Homeomorph.finTwoArrow (X := I) : C(Fin 2 → I, I × I)), fun y hy ↦
      F.apply_eq_of_mem_squareBoundary (Path.Homotopy.refl (Path.refl x))
        (finTwoArrow_mem_squareBoundary_iff.mpr hy)⟩
  invFun g :=
    { toContinuousMap :=
        g.1.comp ((Homeomorph.finTwoArrow (X := I)).symm : C(I × I, Fin 2 → I))
      map_zero_left := fun t ↦ GenLoop.boundary g _
        (finTwoArrow_mem_squareBoundary_iff.mp (by simp))
      map_one_left := fun t ↦ GenLoop.boundary g _
        (finTwoArrow_mem_squareBoundary_iff.mp (by simp))
      prop' := fun s t ht ↦ by
        rcases ht with rfl | ht
        · exact GenLoop.boundary g _ (finTwoArrow_mem_squareBoundary_iff.mp (by simp))
        · rw [Set.mem_singleton_iff] at ht; subst ht
          exact GenLoop.boundary g _ (finTwoArrow_mem_squareBoundary_iff.mp (by simp)) }
  left_inv F := DFunLike.ext _ _ fun st ↦ by
    change F (Homeomorph.finTwoArrow (Homeomorph.finTwoArrow.symm st)) = F st
    rw [Homeomorph.apply_symm_apply]
  right_inv g := GenLoop.ext _ _ fun y ↦ by
    change g (Homeomorph.finTwoArrow.symm (Homeomorph.finTwoArrow y)) = g y
    rw [Homeomorph.symm_apply_apply]

/-- Two relative self-homotopies of `Path.refl x` are `2`-homotopic iff their corresponding
`2`-dimensional generalized loops in `Ω^ (Fin 2) X x` are boundary-homotopic. -/
theorem twoHomotopic_iff_genLoop_homotopic {x : X}
    (F G : Path.Homotopy (Path.refl x) (Path.refl x)) :
    F.TwoHomotopic G ↔
      GenLoop.Homotopic (homotopyReflEquivGenLoopTwo x F) (homotopyReflEquivGenLoopTwo x G) := by
  constructor
  · rintro ⟨W⟩; exact ⟨{
      toContinuousMap := W.toContinuousMap.comp
        ((ContinuousMap.id I).prodMap (Homeomorph.finTwoArrow (X := I) : C(Fin 2 → I, I × I)))
      map_zero_left := fun y ↦ W.apply_zero (Homeomorph.finTwoArrow y)
      map_one_left := fun y ↦ W.apply_one (Homeomorph.finTwoArrow y)
      prop' := fun u y hy ↦ W.eq_fst u (finTwoArrow_mem_squareBoundary_iff.mpr hy) }⟩
  · rintro ⟨H⟩; exact ⟨{
      toContinuousMap := H.toContinuousMap.comp <| (ContinuousMap.id I).prodMap
        ((Homeomorph.finTwoArrow (X := I)).symm : C(I × I, Fin 2 → I))
      map_zero_left := fun st ↦ (H.apply_zero (Homeomorph.finTwoArrow.symm st)).trans
        (congrArg F (Homeomorph.apply_symm_apply _ st))
      map_one_left := fun st ↦ (H.apply_one (Homeomorph.finTwoArrow.symm st)).trans
        (congrArg G (Homeomorph.apply_symm_apply _ st))
      prop' := fun u st hst ↦ (H.eq_fst u (finTwoArrow_mem_squareBoundary_iff.mp
        ((Homeomorph.apply_symm_apply (Homeomorph.finTwoArrow (X := I)) st).symm ▸ hst))).trans
        (congrArg F (Homeomorph.apply_symm_apply _ st)) }⟩

/-- Canonical bijection between `Path.Track (Path.refl x) (Path.refl x)` and `π₂(X, x)`. -/
@[expose] def trackReflEquivPiTwo (x : X) :
    Path.Track (Path.refl x) (Path.refl x) ≃ HomotopyGroup.Pi 2 X x :=
  @Quotient.congr _ _ (Path.Homotopy.twoHomotopicSetoid _ _) (GenLoop.Homotopic.setoid _ _)
    (homotopyReflEquivGenLoopTwo x) (fun F G ↦ twoHomotopic_iff_genLoop_homotopic F G)

/-- Value of `trackReflEquivPiTwo x` on a track representative `F`. -/
@[simp] theorem trackReflEquivPiTwo_mk {x : X} (F : Path.Homotopy (Path.refl x) (Path.refl x)) :
    trackReflEquivPiTwo x (Path.Track.mk F) =
      (Quotient.mk (GenLoop.Homotopic.setoid (Fin 2) x)
        (homotopyReflEquivGenLoopTwo x F) : HomotopyGroup.Pi 2 X x) := rfl

/-- Evaluation of `homotopyReflEquivGenLoopTwo x F` at `y : Fin 2 → I`. -/
@[simp] theorem homotopyReflEquivGenLoopTwo_apply {x : X}
    (F : Path.Homotopy (Path.refl x) (Path.refl x)) (y : Fin 2 → I) :
    homotopyReflEquivGenLoopTwo x F y = F (y 0, y 1) := rfl

/-- Canonical group isomorphism `Aut (𝟙 (FundamentalTwoGroupoid.mk x)) ≃* π₂(X, x)`. -/
@[expose] def autIdMulEquivPiTwo (x : X) :
    Aut (𝟙 (FundamentalTwoGroupoid.mk x)) ≃* HomotopyGroup.Pi 2 X x where
  toEquiv := Aut.isoEquiv.trans <| (Groupoid.isoEquivHom _ _).trans (trackReflEquivPiTwo x)
  map_mul' e₁ e₂ := by
    obtain ⟨F, hF⟩ := Path.Track.mk_surjective e₁.asIso.hom
    obtain ⟨G, hG⟩ := Path.Track.mk_surjective e₂.asIso.hom
    change trackReflEquivPiTwo x (e₂.asIso.hom ≫ e₁.asIso.hom) =
      trackReflEquivPiTwo x e₁.asIso.hom * trackReflEquivPiTwo x e₂.asIso.hom
    rw [← hF, ← hG, comp₂_eq_vcomp, Path.Track.mk_vcomp, trackReflEquivPiTwo_mk,
      trackReflEquivPiTwo_mk, trackReflEquivPiTwo_mk]
    refine Eq.trans ?_ (HomotopyGroup.mul_spec (i := (0 : Fin 2))).symm
    refine congrArg (Quotient.mk (GenLoop.Homotopic.setoid (Fin 2) x)) (GenLoop.ext _ _ fun y ↦ ?_)
    rw [homotopyReflEquivGenLoopTwo_apply, Path.Homotopy.trans_apply]
    dsimp only
    split_ifs with hy
    · rw [GenLoop.transAt_apply_of_le (0 : Fin 2) _ _ hy
        (congrArg Subtype.val (unitIntervalDoubleLeft_of_le hy))]
      simp only [homotopyReflEquivGenLoopTwo_apply, Function.update_self,
        Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0), unitIntervalDoubleLeft_of_le hy]
    · rw [GenLoop.transAt_apply_of_lt (0 : Fin 2) _ _ (not_le.mp hy)
        (congrArg Subtype.val (unitIntervalDoubleRight_of_gt hy))]
      simp only [homotopyReflEquivGenLoopTwo_apply, Function.update_self,
        Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0), unitIntervalDoubleRight_of_gt hy]

end Space

end FundamentalTwoGroupoid

/-! ### Track-Discrete (1-Truncated) Spaces -/

/-- A topological space `X` is *track-discrete* (or *`1`-truncated*) if between any two continuous
paths `p, q : Path x y` with common endpoints there is at most one track. -/
class IsTrackDiscreteSpace (X : Type*) [TopologicalSpace X] : Prop where
  /-- Every track space `Path.Track p q` is a subsingleton. -/
  subsingleton_track : ∀ (x y : X) (p q : Path x y), Subsingleton (Path.Track p q)

attribute [instance] IsTrackDiscreteSpace.subsingleton_track

/-- Definitional characterization of `IsTrackDiscreteSpace X`. -/
@[grind =]
theorem isTrackDiscreteSpace_iff {X : Type*} [TopologicalSpace X] :
    IsTrackDiscreteSpace X ↔ ∀ (x y : X) (p q : Path x y), Subsingleton (Path.Track p q) :=
  ⟨fun h ↦ h.subsingleton_track, fun h ↦ ⟨h⟩⟩

/-- **Characterization of Track-Discrete Spaces**: `X` is track-discrete iff `π₂(X, x)` is trivial
at every basepoint `x : X`. -/
theorem isTrackDiscreteSpace_iff_forall_subsingleton_pi_two {X : Type*} [TopologicalSpace X] :
    IsTrackDiscreteSpace X ↔ ∀ x : X, Subsingleton (HomotopyGroup.Pi 2 X x) := by
  refine ⟨fun h x ↦
    (FundamentalTwoGroupoid.trackReflEquivPiTwo x).subsingleton_congr.mp
      (h.subsingleton_track x x (Path.refl x) (Path.refl x)),
    fun h ↦ ⟨fun x y p q ↦ ⟨fun η₁ η₂ ↦ ?_⟩⟩⟩
  let a : FundamentalTwoGroupoid X := ⟨x⟩; let b : FundamentalTwoGroupoid X := ⟨y⟩
  let p' : a ⟶ b := p; let q' : a ⟶ b := q; let α₁ : p' ⟶ q' := η₁; let α₂ : p' ⟶ q' := η₂
  change α₁ = α₂
  have hAut : Subsingleton (Aut (𝟙 a)) :=
    (FundamentalTwoGroupoid.autIdMulEquivPiTwo x).subsingleton_congr.mpr (h x)
  have hEnd : Subsingleton (𝟙 a ⟶ 𝟙 a) :=
    (Aut.isoEquiv.trans (Groupoid.isoEquivHom (𝟙 a) (𝟙 a))).subsingleton_congr.mp hAut
  let ω : p' ⟶ p' := α₁ ≫ inv α₂
  let u := FundamentalTwoGroupoid.reflTransSymmIso (a := a) (b := b) p'
  let v := FundamentalTwoGroupoid.symmTransReflIso (a := a) (b := b) p'
  have hω_symm : ω ▷ p.symm = 𝟙 p' ▷ p.symm := by
    rw [Bicategory.id_whiskerRight]
    have h₁ : u.hom ≫ (ω ▷ p.symm) ≫ u.inv = u.hom ≫ 𝟙 (p' ≫ p.symm) ≫ u.inv := by
      rw [hEnd.elim (u.hom ≫ (ω ▷ p.symm) ≫ u.inv) (𝟙 (𝟙 a)), Category.id_comp, Iso.hom_inv_id]
    rw [cancel_epi u.hom, cancel_mono u.inv] at h₁
    exact h₁
  have hω_comp : ω ▷ ((p.symm : b ⟶ a) ≫ p') = 𝟙 p' ▷ ((p.symm : b ⟶ a) ≫ p') := by
    rw [Bicategory.whiskerRight_comp, hω_symm, ← Bicategory.whiskerRight_comp]
  have hω_ex : (p' ◁ v.hom) ≫ (ω ▷ 𝟙 b) = (p' ◁ v.hom) ≫ (𝟙 p' ▷ 𝟙 b) := by
    rw [Bicategory.whisker_exchange, hω_comp, ← Bicategory.whisker_exchange]
  have hω_id : ω = 𝟙 p' :=
    (Bicategory.whiskerRight_iff ω (𝟙 p')).mp ((cancel_epi (p' ◁ v.hom)).mp hω_ex)
  calc α₁ = (α₁ ≫ inv α₂) ≫ α₂ := by simp
    _ = 𝟙 p' ≫ α₂ := congrArg (· ≫ α₂) hω_id
    _ = α₂ := Category.id_comp α₂

/-- Track-discreteness is invariant under homeomorphisms. -/
theorem Homeomorph.isTrackDiscreteSpace_iff {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] (e : X ≃ₜ Y) : IsTrackDiscreteSpace X ↔ IsTrackDiscreteSpace Y := by
  simp only [isTrackDiscreteSpace_iff_forall_subsingleton_pi_two]
  exact ⟨fun h y ↦
      (HomotopyGroup.homeomorphEquivOfEq (N := Fin 2) e
        (e.apply_symm_apply y)).subsingleton_congr.mp
        (h (e.symm y)),
    fun h x ↦ (HomotopyGroup.homeomorphEquiv (N := Fin 2) e x).subsingleton_congr.mpr (h (e x))⟩

/-- Every convex subset of a real topological vector space is track-discrete. -/
theorem Convex.isTrackDiscreteSpace {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [ContinuousAdd E] [ContinuousSMul ℝ E] {C : Set E} (hC : Convex ℝ C) :
    IsTrackDiscreteSpace C := by
  refine ⟨fun x y p q ↦ ⟨Path.Track.ind₂ (fun F G ↦ Path.Track.mk_eq_mk_iff.mpr ⟨?_⟩)⟩⟩
  exact
    { toFun := fun ust ↦ ⟨(1 - (ust.1 : ℝ)) • (F ust.2 : E) + (ust.1 : ℝ) • (G ust.2 : E),
        hC (F ust.2).2 (G ust.2).2 (unitInterval.one_sub_nonneg ust.1)
          (unitInterval.nonneg ust.1) (sub_add_cancel 1 (ust.1 : ℝ))⟩
      continuous_toFun := Continuous.subtype_mk (by fun_prop) _
      map_zero_left := fun _ ↦ Subtype.ext (by simp)
      map_one_left := fun _ ↦ Subtype.ext (by simp)
      prop' := fun u st hst ↦ Subtype.ext <| by
        change (1 - (u : ℝ)) • (F st : E) + (u : ℝ) • (G st : E) = (F st : E)
        rw [← F.apply_eq_of_mem_squareBoundary G hst, ← add_smul, sub_add_cancel, one_smul] }

namespace IsTrackDiscreteSpace

/-- Every real topological vector space is track-discrete. -/
instance instOfTopologicalVectorSpace {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [ContinuousAdd E] [ContinuousSMul ℝ E] :
    IsTrackDiscreteSpace E :=
  (Homeomorph.isTrackDiscreteSpace_iff (Homeomorph.Set.univ E)).mp
    (Convex.isTrackDiscreteSpace convex_univ)

end IsTrackDiscreteSpace

/-- The Euclidean line `ℝ` is track-discrete. -/
theorem isTrackDiscreteSpace_real : IsTrackDiscreteSpace ℝ := inferInstance

/-- The Euclidean `2`-sphere `S² ⊆ ℝ³` is not track-discrete (`π₂(S²) ≅ ℤ` is nontrivial). -/
theorem not_isTrackDiscreteSpace_sphere_fin_three :
    ¬ IsTrackDiscreteSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
  let x₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
    ⟨EuclideanSpace.single 0 1, by simp⟩
  have hnt : Nontrivial (π_ 2 (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) x₀) :=
    TauCeti.nontrivial_homotopyGroup_sphere (n := 0) (by simp) x₀
  exact fun h ↦ not_subsingleton_iff_nontrivial.mpr hnt
    (isTrackDiscreteSpace_iff_forall_subsingleton_pi_two.mp h x₀)

/-- Direct negative `[Nontrivial]` witness for `Path.Homotopy.TwoHomotopic`: on the Euclidean
`2`-sphere `S² ⊆ ℝ³`, there exist a basepoint `x₀` and two relative self-homotopies of
`Path.refl x₀` that are not `2`-homotopic. -/
theorem exists_not_twoHomotopic_sphere_fin_three :
    ∃ (x₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
      (F G : Path.Homotopy (Path.refl x₀) (Path.refl x₀)), ¬ F.TwoHomotopic G := by
  have hnot : ¬ ∀ x₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      Subsingleton (HomotopyGroup.Pi 2 (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) x₀) :=
    fun h ↦ not_isTrackDiscreteSpace_sphere_fin_three
      (isTrackDiscreteSpace_iff_forall_subsingleton_pi_two.mpr h)
  obtain ⟨x₀, hns⟩ := Classical.not_forall.mp hnot
  have hnt : Nontrivial (Path.Track (Path.refl x₀) (Path.refl x₀)) :=
    (FundamentalTwoGroupoid.trackReflEquivPiTwo x₀).nontrivial_congr.mpr
      (not_subsingleton_iff_nontrivial.mp hns)
  obtain ⟨η₁, η₂, hne⟩ := exists_pair_ne (Path.Track (Path.refl x₀) (Path.refl x₀))
  obtain ⟨F, rfl⟩ := Path.Track.mk_surjective η₁
  obtain ⟨G, rfl⟩ := Path.Track.mk_surjective η₂
  exact ⟨x₀, F, G, fun h ↦ hne (Path.Track.mk_eq_mk_iff.mpr h)⟩

/-- Domain-authentic `[Nontrivial]` positive witness for `IsTrackDiscreteSpace` (`ℝ`). -/
theorem exists_nontrivial_isTrackDiscreteSpace :
    ∃ (X : Type) (_ : TopologicalSpace X), Nontrivial X ∧ IsTrackDiscreteSpace X :=
  ⟨ℝ, inferInstance, inferInstance, isTrackDiscreteSpace_real⟩

/-- Domain-authentic `[Nontrivial]` negative witness refuting `IsTrackDiscreteSpace` (`S² ⊆ ℝ³`). -/
theorem exists_nontrivial_not_isTrackDiscreteSpace :
    ∃ (X : Type) (_ : TopologicalSpace X), Nontrivial X ∧ ¬ IsTrackDiscreteSpace X := by
  refine ⟨Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, inferInstance, ?_,
    not_isTrackDiscreteSpace_sphere_fin_three⟩
  refine ⟨⟨EuclideanSpace.single 0 1, by simp⟩,
    ⟨-EuclideanSpace.single 0 1, by simp⟩, fun h ↦ ?_⟩
  have h0 := congrFun (congrArg (fun p ↦ (p.1 : Fin 3 → ℝ)) h) 0
  simp only [PiLp.neg_apply, PiLp.single_apply, ↓reduceIte] at h0
  linarith

end PaperLib

end
