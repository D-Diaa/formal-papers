/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.AlgebraicGeometry.AlgClosed.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.AlgebraicGeometry.Pullbacks
public import TauCeti.AlgebraicGeometry.Curves.AffineCover
public import TauCeti.AlgebraicGeometry.Curves.Category
public import TauCeti.AlgebraicGeometry.Curves.Degree.Basic
public import TauCeti.AlgebraicGeometry.Curves.HighDegree
public import TauCeti.AlgebraicGeometry.Curves.Smooth
public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Graph
public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Pullback
public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Relative
public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Section
public import TauCeti.AlgebraicGeometry.Geometrically.Irreducible
public import TauCeti.AlgebraicGeometry.IdealSheaf.TensorSequence
public import TauCeti.AlgebraicGeometry.LineBundle.LocalBasis
public import TauCeti.AlgebraicGeometry.Modules.Differentials.Canonical
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
public import TauCeti.AlgebraicGeometry.RationalPoint.IdealSheaf
public import PaperLib.AlgebraicGeometry.BrillNoetherModuli.DiagonalRestriction

/-!
# Cartesian Powers of a Smooth Proper Curve, Point Slices, and Diagonals

For a smooth proper geometrically connected curve `C` over a field `k` (in particular, any
`RegularProperCurveCat k` over an algebraically closed field `k`), this module develops the
scheme-theoretic geometry of the Cartesian powers `C^n`:

1. **Geometric irreducibility and rational points**: over an algebraically closed field `k`, every
   `RegularProperCurveCat k` is smooth of relative dimension `1`, geometrically irreducible,
   geometrically connected, and admits arbitrarily many distinct `k`-rational points.
2. **Cartesian powers `curvePower k C n`**: inductive fiber products over `Spec k`, with
   projections `curvePowerProj i : C^n ⟶ C`, universal property `curvePowerLift` /
   `curvePower_hom_ext`, pair projections `curvePowerPair i j : C^n ⟶ C ×_k C`, and coordinate
   forgetful maps `forgetCoord i : C^{n+1} ⟶ C^n` (smooth of relative dimension `1`).
3. **Point slices and diagonals**: `insertPoint i P : C^n ⟶ C^{n+1}` and
   `diagEmbed hij : C^n ⟶ C^{n+1}` (for `i < j`) are sections of `forgetCoord`, hence closed
   immersions cutting out relative effective Cartier divisors whose ideal sheaves pull back from
   `P.ker` on `C` and `Δ_C.ker` on `C ×_k C`, with exact restriction formulas matching `resPoint`
   and `resDiag` from `DiagonalRestriction`.
4. **Conormal isomorphism**: the canonical conormal isomorphism `Ω_{C/k} ≅ Δ_C^* I_{Δ_C}` and the
   resulting diagonal self-intersection formula `deg_k(Δ_C^* 𝒪(Δ_C)) = 2 - 2g` are constructed on
   top of this infrastructure in `CurveConormal`.

## Main declarations

- `geometricallyIrreducible_of_isSepClosed`, `smoothOfRelativeDimension_regularProperCurve`,
  `geometricallyIrreducible_regularProperCurve`, `geometricallyConnected_regularProperCurve`:
  smoothness and geometric irreducibility/connectedness of regular proper curves.
- `infinite_closedPoints_curve`, `exists_injective_kPoints`, `exists_kPoint`: infinitude of closed
  points and existence of arbitrarily many distinct `k`-rational points on smooth connected curves.
- `curvePower`, `curvePowerProj`, `curvePowerLift`, `curvePower_hom_ext`, `curvePowerPair`,
  `forgetCoord`, `isPullback_curvePowerProj_forgetCoord`: inductive Cartesian powers `C^n` over
  `Spec k`, their universal property, and fiber-product structure of `forgetCoord`.
- `diagC`, `isRelativeEffectiveCartier_ker_diagC`, `diagCLineBundleClass`, `pointLineBundleClass`:
  the diagonal `Δ_C : C ⟶ C ×_k C` as a relative effective Cartier divisor and the line-bundle
  classes `𝒪_{C ×_k C}(Δ_C)` and `𝒪_C(P)`.
- `insertPoint`, `isPullback_insertPoint`, `class_ker_insertPoint`, `diagEmbed`,
  `isPullback_diagEmbed`, `class_ker_diagEmbed`, `pullback_pair_swap_diagCLineBundleClass`:
  point-slice and diagonal embeddings, their base-change squares, ideal-sheaf classes, and factor
  swap symmetry.
-/

@[expose] public section

open CategoryTheory Limits MonoidalCategory TopologicalSpace Opposite
open _root_.AlgebraicGeometry
open TauCeti.AlgebraicGeometry
open AlgebraicGeometry.BrillNoetherModuli.CurvePowerCohom

universe u

namespace AlgebraicGeometry.BrillNoetherModuli

noncomputable section

section CurvePoints

variable {k : Type u} [Field k]

/-- An irreducible scheme over a separably closed field is geometrically irreducible. -/
theorem geometricallyIrreducible_of_isSepClosed [IsSepClosed k]
    (X : Scheme.{u}) [X.Over (Spec (.of k))] [IrreducibleSpace X] :
    GeometricallyIrreducible (X ↘ Spec (.of k)) := by
  refine ⟨fun K _ s Y f g hsq ↦ ?_⟩
  let φ : CommRingCat.of k ⟶ CommRingCat.of K := Spec.preimage s
  let _ : Algebra k K := φ.hom.toAlgebra
  have hs : Spec.map (CommRingCat.ofHom (algebraMap k K)) = s := by
    have hφ : CommRingCat.ofHom (algebraMap k K) = φ := rfl
    rw [hφ]
    exact Spec.map_preimage s
  have hsq' : IsPullback f g (X ↘ Spec (.of k))
      (Spec.map (CommRingCat.ofHom (algebraMap k K))) := hs.symm ▸ hsq
  have hbij := bijOn_preimage_irreducibleComponents_of_isSepClosed hsq'
  have hunivX : (Set.univ : Set X) ∈ irreducibleComponents X := by
    rw [irreducibleComponents_eq_singleton]
    exact Set.mem_singleton _
  have hunivY : (Set.univ : Set Y) ∈ irreducibleComponents Y := by
    simpa only [Set.preimage_univ] using hbij.mapsTo hunivX
  exact { isPreirreducible_univ := hunivY.1.2, toNonempty := ⟨hunivY.1.1.some⟩ }

/-- Every regular proper curve over an algebraically closed field is smooth of relative
dimension `1`. -/
theorem smoothOfRelativeDimension_regularProperCurve [IsAlgClosed k]
    (C : RegularProperCurveCat k) :
    SmoothOfRelativeDimension 1 (C.toScheme ↘ Spec (.of k)) :=
  Scheme.IsCurveOver.smoothOfRelativeDimension_one_of_perfectField k C.toScheme

/-- Every regular proper curve over an algebraically closed field is geometrically irreducible. -/
theorem geometricallyIrreducible_regularProperCurve [IsAlgClosed k]
    (C : RegularProperCurveCat k) :
    GeometricallyIrreducible (C.toScheme ↘ Spec (.of k)) :=
  geometricallyIrreducible_of_isSepClosed C.toScheme

/-- Every regular proper curve over an algebraically closed field is geometrically connected. -/
theorem geometricallyConnected_regularProperCurve [IsAlgClosed k]
    (C : RegularProperCurveCat k) :
    GeometricallyConnected (C.toScheme ↘ Spec (.of k)) := by
  have := geometricallyIrreducible_regularProperCurve C
  infer_instance

/-- The closed points of a smooth connected curve over a field form an infinite set. -/
theorem infinite_closedPoints_curve (C : Scheme.{u}) [C.Over (Spec (.of k))]
    [SmoothOfRelativeDimension 1 (C ↘ Spec (.of k))]
    [ConnectedSpace C] :
    {x : C | IsClosed ({x} : Set C)}.Infinite := by
  have := SmoothOfRelativeDimension.smooth 1 (C ↘ Spec (.of k))
  have hdim : topologicalKrullDim C = 1 :=
    topologicalKrullDim_eq_of_smoothOfRelativeDimension (C ↘ Spec (.of k))
  have : JacobsonSpace C := LocallyOfFiniteType.jacobsonSpace (C ↘ Spec (.of k))
  intro hfin
  have hfin' : (closedPoints C).Finite := hfin
  have : DiscreteTopology C := JacobsonSpace.discreteTopology hfin'
  have h0 : topologicalKrullDim C ≤ 0 := topologicalKrullDim_zero_of_discreteTopology C
  rw [hdim] at h0
  exact not_le_of_gt (by simp : (0 : WithBot ℕ∞) < 1) h0

/-- Over an algebraically closed field, a smooth connected curve admits arbitrarily many
distinct `k`-rational points. -/
theorem exists_injective_kPoints [IsAlgClosed k] (C : Scheme.{u}) [C.Over (Spec (.of k))]
    [SmoothOfRelativeDimension 1 (C ↘ Spec (.of k))]
    [ConnectedSpace C] (f : ℕ) :
    ∃ P : Fin f → (Spec (.of k) ⟶ C),
      (∀ r, P r ≫ (C ↘ Spec (.of k)) = 𝟙 (Spec (.of k))) ∧
      Function.Injective (fun r ↦ P r (IsLocalRing.closedPoint k)) := by
  have := SmoothOfRelativeDimension.smooth 1 (C ↘ Spec (.of k))
  have hinf := infinite_closedPoints_curve (k := k) C
  obtain ⟨S, hSsub, hScard⟩ := hinf.exists_subset_card_eq f
  let e : Fin f ≃ S := (Fintype.equivFinOfCardEq (by simpa using hScard)).symm
  refine ⟨fun r ↦ pointOfClosedPoint (C ↘ Spec (.of k)) (e r).1 (hSsub (e r).2),
    fun r ↦ pointOfClosedPoint_comp (C ↘ Spec (.of k)) (e r).1 (hSsub (e r).2),
    fun r₁ r₂ h ↦ ?_⟩
  dsimp only at h
  have h1 := pointOfClosedPoint_apply (C ↘ Spec (.of k)) (e r₁).1 (hSsub (e r₁).2)
    (IsLocalRing.closedPoint k)
  have h2 := pointOfClosedPoint_apply (C ↘ Spec (.of k)) (e r₂).1 (hSsub (e r₂).2)
    (IsLocalRing.closedPoint k)
  rw [h1, h2] at h
  exact e.injective (Subtype.ext h)

/-- Over an algebraically closed field, a smooth connected curve has a `k`-rational point. -/
theorem exists_kPoint [IsAlgClosed k] (C : Scheme.{u}) [C.Over (Spec (.of k))]
    [SmoothOfRelativeDimension 1 (C ↘ Spec (.of k))]
    [ConnectedSpace C] :
    ∃ P : Spec (.of k) ⟶ C, P ≫ (C ↘ Spec (.of k)) = 𝟙 (Spec (.of k)) := by
  obtain ⟨P, hP, -⟩ := exists_injective_kPoints (k := k) C 1
  exact ⟨P 0, hP 0⟩

end CurvePoints

section CurvePowerDef

variable (k : Type u) [Field k] (C : Scheme.{u}) [C.Over (Spec (.of k))]

/-- The `n`-th Cartesian power `C^n` over `Spec k`, defined inductively as
`C^0 = Spec k` and `C^{n+1} = C^n ×_k C`, together with its structure morphism to `Spec k`. -/
def curvePowerWithOver : ℕ → Σ X : Scheme.{u}, X.Over (Spec (.of k))
  | 0 => ⟨Spec (.of k), ⟨𝟙 _⟩⟩
  | n + 1 =>
    let f := (curvePowerWithOver n).2.hom
    ⟨pullback f (C ↘ Spec (.of k)),
      ⟨pullback.fst f (C ↘ Spec (.of k)) ≫ f⟩⟩

/-- The `n`-th Cartesian power `C^n` of a `k`-scheme `C`. -/
abbrev curvePower (n : ℕ) : Scheme.{u} :=
  (curvePowerWithOver k C n).1

/-- The canonical `Spec k`-scheme structure on the `n`-th Cartesian power `C^n`. -/
instance curvePowerOver (n : ℕ) : (curvePower k C n).Over (Spec (.of k)) :=
  (curvePowerWithOver k C n).2

/-- The `0`-th Cartesian power of `C` over `Spec k` is definitionally `Spec k`. -/
lemma curvePower_zero : curvePower k C 0 = Spec (.of k) := rfl

/-- The structure morphism `C^0 ⟶ Spec k` is the identity on `Spec k`. -/
lemma curvePower_zero_hom : (curvePower k C 0 ↘ Spec (.of k)) = 𝟙 (Spec (.of k)) := rfl

/-- The `(n + 1)`-th Cartesian power of `C` is the fiber product `C^n ×_k C`. -/
lemma curvePower_succ (n : ℕ) :
    curvePower k C (n + 1) =
      pullback (curvePower k C n ↘ Spec (.of k)) (C ↘ Spec (.of k)) := rfl

/-- The structure morphism `C^{n+1} ⟶ Spec k` factors through the first projection
`C^{n+1} ⟶ C^n`. -/
lemma curvePower_succ_hom (n : ℕ) :
    (curvePower k C (n + 1) ↘ Spec (.of k)) =
      pullback.fst (curvePower k C n ↘ Spec (.of k)) (C ↘ Spec (.of k)) ≫
        (curvePower k C n ↘ Spec (.of k)) := rfl

/-- The projection `C^{n+1} ⟶ C^n` forgetting the last coordinate. -/
def curvePowerFst (n : ℕ) : curvePower k C (n + 1) ⟶ curvePower k C n :=
  pullback.fst (curvePower k C n ↘ Spec (.of k)) (C ↘ Spec (.of k))

/-- The projection `C^{n+1} ⟶ C` onto the last coordinate. -/
def curvePowerSnd (n : ℕ) : curvePower k C (n + 1) ⟶ C :=
  pullback.snd (curvePower k C n ↘ Spec (.of k)) (C ↘ Spec (.of k))

/-- The first projection `curvePowerFst k C n : C^{n+1} ⟶ C^n` commutes with the structure
morphisms to `Spec k`. -/
lemma curvePowerFst_over (n : ℕ) :
    curvePowerFst k C n ≫ (curvePower k C n ↘ Spec (.of k)) =
      (curvePower k C (n + 1) ↘ Spec (.of k)) := rfl

/-- The last-coordinate projection `curvePowerSnd k C n : C^{n+1} ⟶ C` commutes with the
structure morphisms to `Spec k`. -/
lemma curvePowerSnd_over (n : ℕ) :
    curvePowerSnd k C n ≫ (C ↘ Spec (.of k)) =
      (curvePower k C (n + 1) ↘ Spec (.of k)) :=
  (pullback.condition (f := curvePower k C n ↘ Spec (.of k)) (g := C ↘ Spec (.of k))).symm

/-- The projection `curvePowerFst k C n : C^{n+1} ⟶ C^n` is a morphism over `Spec k`. -/
instance curvePowerFst_isOver (n : ℕ) : (curvePowerFst k C n).IsOver (Spec (.of k)) :=
  ⟨curvePowerFst_over k C n⟩

/-- The projection `curvePowerSnd k C n : C^{n+1} ⟶ C` is a morphism over `Spec k`. -/
instance curvePowerSnd_isOver (n : ℕ) : (curvePowerSnd k C n).IsOver (Spec (.of k)) :=
  ⟨curvePowerSnd_over k C n⟩

/-- The `i`-th projection `C^n ⟶ C` for `i : Fin n`. -/
def curvePowerProj : {n : ℕ} → Fin n → (curvePower k C n ⟶ C)
  | 0, i => Fin.elim0 i
  | n + 1, i =>
    Fin.lastCases (curvePowerSnd k C n) (fun j ↦ curvePowerFst k C n ≫ curvePowerProj j) i

/-- The last projection on `C^{n+1}` equals `curvePowerSnd k C n`. -/
@[simp]
lemma curvePowerProj_last (n : ℕ) :
    curvePowerProj k C (Fin.last n) = curvePowerSnd k C n := by
  simp [curvePowerProj]

/-- For `j : Fin n`, the `j.castSucc`-th projection on `C^{n+1}` factors through
`curvePowerFst k C n`. -/
@[simp]
lemma curvePowerProj_castSucc {n : ℕ} (j : Fin n) :
    curvePowerProj k C j.castSucc = curvePowerFst k C n ≫ curvePowerProj k C j := by
  simp [curvePowerProj]

/-- Each coordinate projection `curvePowerProj k C i : C^n ⟶ C` commutes with the structure
morphisms to `Spec k`. -/
lemma curvePowerProj_over : {n : ℕ} → (i : Fin n) →
    curvePowerProj k C i ≫ (C ↘ Spec (.of k)) = (curvePower k C n ↘ Spec (.of k))
  | 0, i => Fin.elim0 i
  | n + 1, i => by
    refine Fin.lastCases ?_ ?_ i
    · rw [curvePowerProj_last, curvePowerSnd_over]
    · intro j
      rw [curvePowerProj_castSucc, Category.assoc, curvePowerProj_over j, curvePowerFst_over]

/-- Each coordinate projection `curvePowerProj k C i : C^n ⟶ C` is a morphism over `Spec k`. -/
instance curvePowerProj_isOver {n : ℕ} (i : Fin n) :
    (curvePowerProj k C i).IsOver (Spec (.of k)) :=
  ⟨curvePowerProj_over k C i⟩

/-- Auxiliary subtype-valued recursion for `curvePowerLift`. -/
def curvePowerLiftWithOver {T : Scheme.{u}} [Scheme.Over T (Spec (.of k))] :
    {n : ℕ} → (f : Fin n → (T ⟶ C)) →
      (∀ i, f i ≫ (C ↘ Spec (.of k)) = T ↘ Spec (.of k)) →
      { g : T ⟶ curvePower k C n // g ≫ (curvePower k C n ↘ Spec (.of k)) = T ↘ Spec (.of k) }
  | 0, _, _ => ⟨T ↘ Spec (.of k), Category.comp_id _⟩
  | n + 1, f, hf =>
    let prev := curvePowerLiftWithOver (fun j ↦ f j.castSucc) (fun j ↦ hf j.castSucc)
    ⟨pullback.lift prev.1 (f (Fin.last n)) (prev.2.trans (hf (Fin.last n)).symm), by
      change pullback.lift prev.1 (f (Fin.last n)) _ ≫
        pullback.fst (curvePower k C n ↘ Spec (.of k)) (C ↘ Spec (.of k)) ≫
        (curvePower k C n ↘ Spec (.of k)) = T ↘ Spec (.of k)
      rw [pullback.lift_fst_assoc, prev.2]⟩

/-- Universal property of `curvePower k C n`: an `n`-tuple of `k`-morphisms `T ⟶ C` induces a
`k`-morphism `T ⟶ C^n`. -/
def curvePowerLift {T : Scheme.{u}} [Scheme.Over T (Spec (.of k))] {n : ℕ}
    (f : Fin n → (T ⟶ C)) (hf : ∀ i, f i ≫ (C ↘ Spec (.of k)) = T ↘ Spec (.of k)) :
    T ⟶ curvePower k C n :=
  (curvePowerLiftWithOver k C f hf).1

/-- The morphism `curvePowerLift k C f hf : T ⟶ C^n` commutes with the structure morphisms to
`Spec k`. -/
lemma curvePowerLift_comp_over {T : Scheme.{u}} [Scheme.Over T (Spec (.of k))] {n : ℕ}
    (f : Fin n → (T ⟶ C)) (hf : ∀ i, f i ≫ (C ↘ Spec (.of k)) = T ↘ Spec (.of k)) :
    curvePowerLift k C f hf ≫ (curvePower k C n ↘ Spec (.of k)) = T ↘ Spec (.of k) :=
  (curvePowerLiftWithOver k C f hf).2

/-- Composing `curvePowerLift k C f hf` with the `i`-th projection recovers `f i`. -/
@[simp]
lemma curvePowerLift_proj {T : Scheme.{u}} [Scheme.Over T (Spec (.of k))] :
    {n : ℕ} → (f : Fin n → (T ⟶ C)) →
      (hf : ∀ i, f i ≫ (C ↘ Spec (.of k)) = T ↘ Spec (.of k)) →
      (i : Fin n) → curvePowerLift k C f hf ≫ curvePowerProj k C i = f i
  | 0, _, _, i => Fin.elim0 i
  | n + 1, f, hf, i => by
    refine Fin.lastCases ?_ ?_ i
    · rw [curvePowerProj_last]
      exact pullback.lift_snd _ _ _
    · intro j
      rw [curvePowerProj_castSucc]
      let prev := curvePowerLiftWithOver k C (fun a ↦ f a.castSucc) (fun a ↦ hf a.castSucc)
      change pullback.lift prev.1 (f (Fin.last n)) (prev.2.trans (hf (Fin.last n)).symm) ≫
        pullback.fst (curvePower k C n ↘ Spec (.of k)) (C ↘ Spec (.of k)) ≫
        curvePowerProj k C j = f j.castSucc
      rw [pullback.lift_fst_assoc]
      exact curvePowerLift_proj (fun a ↦ f a.castSucc) (fun a ↦ hf a.castSucc) j

/-- Extensionality for `k`-morphisms into `C^n`: two morphisms agreeing on the structure map to
`Spec k` and on all `n` projections are equal. -/
theorem curvePower_hom_ext {T : Scheme.{u}} : {n : ℕ} →
    {g₁ g₂ : T ⟶ curvePower k C n} →
    (g₁ ≫ (curvePower k C n ↘ Spec (.of k)) = g₂ ≫ (curvePower k C n ↘ Spec (.of k))) →
    (∀ i : Fin n, g₁ ≫ curvePowerProj k C i = g₂ ≫ curvePowerProj k C i) →
    g₁ = g₂
  | 0, g₁, g₂, hover, _ => by
    change g₁ ≫ 𝟙 (curvePower k C 0) = g₂ ≫ 𝟙 (curvePower k C 0) at hover
    rw [Category.comp_id, Category.comp_id] at hover
    exact hover
  | n + 1, g₁, g₂, hover, hproj => by
    apply pullback.hom_ext
    · apply curvePower_hom_ext (n := n)
      · exact hover
      · intro j
        have hj := hproj j.castSucc
        rw [curvePowerProj_castSucc] at hj
        exact hj
    · have hlast := hproj (Fin.last n)
      rw [curvePowerProj_last] at hlast
      exact hlast

/-- Properness of `C^n ⟶ Spec k` when `C` is proper over `k`. -/
instance curvePower_isProper [IsProper (C ↘ Spec (.of k))] :
    ∀ n : ℕ, IsProper (curvePower k C n ↘ Spec (.of k))
  | 0 => by
    change IsProper (𝟙 (Spec (.of k)))
    infer_instance
  | n + 1 => by
    have := curvePower_isProper n
    rw [curvePower_succ_hom]
    have hfst : IsProper (pullback.fst (curvePower k C n ↘ Spec (.of k)) (C ↘ Spec (.of k))) :=
      MorphismProperty.of_isPullback (IsPullback.of_hasPullback _ _).flip inferInstance
    exact MorphismProperty.comp_mem (@IsProper) _ _ hfst inferInstance

/-- The Cartesian power `C^n` is quasi-compact whenever `C` is proper over `Spec k`. -/
instance curvePower_compactSpace [IsProper (C ↘ Spec (.of k))] (n : ℕ) :
    CompactSpace (curvePower k C n) :=
  compactSpace_of_universallyClosed (curvePower k C n ↘ Spec (.of k))

/-- The Cartesian power `C^n` is separated whenever `C` is proper over `Spec k`. -/
instance curvePower_isSeparated [IsProper (C ↘ Spec (.of k))] (n : ℕ) :
    (curvePower k C n).IsSeparated := by
  rw [Scheme.isSeparated_iff, ← terminal.comp_from (curvePower k C n ↘ Spec (.of k)),
    IsSeparated.comp_iff]
  infer_instance

/-- Smoothness of `C^n ⟶ Spec k` when `C` is smooth over `k`. -/
instance curvePower_smooth [Smooth (C ↘ Spec (.of k))] :
    ∀ n : ℕ, Smooth (curvePower k C n ↘ Spec (.of k))
  | 0 => by
    change Smooth (𝟙 (Spec (.of k)))
    infer_instance
  | n + 1 => by
    have := curvePower_smooth n
    rw [curvePower_succ_hom]
    have hfst : Smooth (pullback.fst (curvePower k C n ↘ Spec (.of k)) (C ↘ Spec (.of k))) :=
      MorphismProperty.of_isPullback (IsPullback.of_hasPullback _ _).flip inferInstance
    exact MorphismProperty.comp_mem (@Smooth) _ _ hfst inferInstance

/-- Flatness of `C^n ⟶ Spec k` over the field `k`. -/
instance curvePower_flat (n : ℕ) : Flat (curvePower k C n ↘ Spec (.of k)) :=
  inferInstance

/-- The pair projection `(p_i, p_j) : C^n ⟶ C ×_k C`. -/
def curvePowerPair {n : ℕ} (i j : Fin n) :
    curvePower k C n ⟶ pullback (C ↘ Spec (.of k)) (C ↘ Spec (.of k)) :=
  pullback.lift (curvePowerProj k C i) (curvePowerProj k C j)
    (by rw [curvePowerProj_over, curvePowerProj_over])

/-- Composing the pair projection `curvePowerPair k C i j` with `pullback.fst` gives
`curvePowerProj k C i`. -/
@[simp]
lemma curvePowerPair_fst {n : ℕ} (i j : Fin n) :
    curvePowerPair k C i j ≫ pullback.fst (C ↘ Spec (.of k)) (C ↘ Spec (.of k)) =
      curvePowerProj k C i :=
  pullback.lift_fst _ _ _

/-- Composing the pair projection `curvePowerPair k C i j` with `pullback.snd` gives
`curvePowerProj k C j`. -/
@[simp]
lemma curvePowerPair_snd {n : ℕ} (i j : Fin n) :
    curvePowerPair k C i j ≫ pullback.snd (C ↘ Spec (.of k)) (C ↘ Spec (.of k)) =
      curvePowerProj k C j :=
  pullback.lift_snd _ _ _

/-- The projection `C^{n+1} ⟶ C^n` forgetting coordinate `i`. -/
def forgetCoord {n : ℕ} (i : Fin (n + 1)) :
    curvePower k C (n + 1) ⟶ curvePower k C n :=
  curvePowerLift k C (fun a ↦ curvePowerProj k C (i.succAbove a))
    (fun a ↦ curvePowerProj_over k C (i.succAbove a))

/-- The forgetful projection `forgetCoord k C i : C^{n+1} ⟶ C^n` commutes with the structure
morphisms to `Spec k`. -/
lemma forgetCoord_over {n : ℕ} (i : Fin (n + 1)) :
    forgetCoord k C i ≫ (curvePower k C n ↘ Spec (.of k)) =
      (curvePower k C (n + 1) ↘ Spec (.of k)) :=
  curvePowerLift_comp_over k C _ _

/-- Composing `forgetCoord k C i` with the `a`-th projection gives the `i.succAbove a`-th
projection. -/
@[simp]
lemma forgetCoord_proj {n : ℕ} (i : Fin (n + 1)) (a : Fin n) :
    forgetCoord k C i ≫ curvePowerProj k C a = curvePowerProj k C (i.succAbove a) :=
  curvePowerLift_proj k C _ _ a

/-- `C^{n+1}` is the fiber product of `C` and `C^n` over `Spec k` via
`(curvePowerProj i, forgetCoord i)`. -/
theorem isPullback_curvePowerProj_forgetCoord {n : ℕ} (i : Fin (n + 1)) :
    IsPullback (curvePowerProj k C i) (forgetCoord k C i)
      (C ↘ Spec (.of k)) (curvePower k C n ↘ Spec (.of k)) := by
  have hcomm : curvePowerProj k C i ≫ (C ↘ Spec (.of k)) =
      forgetCoord k C i ≫ (curvePower k C n ↘ Spec (.of k)) := by
    rw [curvePowerProj_over, forgetCoord_over]
  refine ⟨⟨hcomm⟩, ⟨PullbackCone.IsLimit.mk hcomm
    (fun s ↦ by
      let _ : s.pt.Over (Spec (.of k)) := ⟨s.fst ≫ (C ↘ Spec (.of k))⟩
      exact curvePowerLift k C
        (Fin.insertNth i s.fst (fun a ↦ s.snd ≫ curvePowerProj k C a))
        (fun r ↦ Fin.succAboveCases i
          (by rw [Fin.insertNth_apply_same]; rfl)
          (fun a ↦ by
            rw [Fin.insertNth_apply_succAbove, Category.assoc, curvePowerProj_over, ← s.condition]
            rfl)
          r))
    (fun s ↦ by
      let _ : s.pt.Over (Spec (.of k)) := ⟨s.fst ≫ (C ↘ Spec (.of k))⟩
      rw [curvePowerLift_proj, Fin.insertNth_apply_same])
    (fun s ↦ by
      let _ : s.pt.Over (Spec (.of k)) := ⟨s.fst ≫ (C ↘ Spec (.of k))⟩
      apply curvePower_hom_ext k C
      · rw [Category.assoc, forgetCoord_over, curvePowerLift_comp_over, ← s.condition]
        rfl
      · intro a
        rw [Category.assoc, forgetCoord_proj, curvePowerLift_proj, Fin.insertNth_apply_succAbove])
    (fun s m hfst hsnd ↦ by
      let _ : s.pt.Over (Spec (.of k)) := ⟨s.fst ≫ (C ↘ Spec (.of k))⟩
      apply curvePower_hom_ext k C
      · rw [curvePowerLift_comp_over, ← curvePowerProj_over k C i, ← Category.assoc, hfst]
        rfl
      · intro r
        rw [curvePowerLift_proj]
        refine Fin.succAboveCases i ?_ ?_ r
        · simpa only [Fin.insertNth_apply_same] using hfst
        · intro a
          simp only [Fin.insertNth_apply_succAbove]
          rw [← hsnd, Category.assoc, forgetCoord_proj])⟩⟩

/-- `forgetCoord k C i` is smooth of relative dimension `1` when `C` is smooth of relative
dimension `1` over `Spec k`. -/
instance forgetCoord_smoothOfRelativeDimension [SmoothOfRelativeDimension 1 (C ↘ Spec (.of k))]
    {n : ℕ} (i : Fin (n + 1)) :
    SmoothOfRelativeDimension 1 (forgetCoord k C i) :=
  MorphismProperty.of_isPullback (isPullback_curvePowerProj_forgetCoord k C i) inferInstance

/-- `forgetCoord k C i` is separated when `C` is separated over `Spec k`. -/
instance forgetCoord_isSeparated [IsSeparated (C ↘ Spec (.of k))] {n : ℕ} (i : Fin (n + 1)) :
    IsSeparated (forgetCoord k C i) :=
  MorphismProperty.of_isPullback (isPullback_curvePowerProj_forgetCoord k C i) inferInstance

/-- `forgetCoord k C i` is proper when `C` is proper over `Spec k`. -/
instance forgetCoord_isProper [IsProper (C ↘ Spec (.of k))] {n : ℕ} (i : Fin (n + 1)) :
    IsProper (forgetCoord k C i) :=
  MorphismProperty.of_isPullback (isPullback_curvePowerProj_forgetCoord k C i) inferInstance

/-- Each coordinate projection `curvePowerProj k C i : C^{n+1} ⟶ C` is flat. -/
instance curvePowerProj_flat {n : ℕ} (i : Fin (n + 1)) :
    Flat (curvePowerProj k C i) :=
  MorphismProperty.of_isPullback (isPullback_curvePowerProj_forgetCoord k C i).flip inferInstance

end CurvePowerDef

section PointAndDiagonalEmbeddings

variable (k : Type u) [Field k] (C : Scheme.{u}) [C.Over (Spec (.of k))]

/-- The diagonal morphism `Δ_C : C ⟶ C ×_k C`. -/
def diagC : C ⟶ pullback (C ↘ Spec (.of k)) (C ↘ Spec (.of k)) :=
  pullback.lift (𝟙 C) (𝟙 C) rfl

/-- Composing the diagonal `diagC k C : C ⟶ C ×_k C` with the first projection is the identity. -/
@[simp]
lemma diagC_fst :
    diagC k C ≫ pullback.fst (C ↘ Spec (.of k)) (C ↘ Spec (.of k)) = 𝟙 C :=
  pullback.lift_fst _ _ _

/-- Composing the diagonal `diagC k C : C ⟶ C ×_k C` with the second projection is the
identity. -/
@[simp]
lemma diagC_snd :
    diagC k C ≫ pullback.snd (C ↘ Spec (.of k)) (C ↘ Spec (.of k)) = 𝟙 C :=
  pullback.lift_snd _ _ _

/-- The diagonal `diagC k C : C ⟶ C ×_k C` is a closed immersion when `C` is separated over
`Spec k`. -/
instance isClosedImmersion_diagC [IsSeparated (C ↘ Spec (.of k))] :
    IsClosedImmersion (diagC k C) :=
  (diagC k C).isClosedImmersion_of_comp_eq_id (diagC_fst k C)

/-- `Δ_C` is a relative effective Cartier divisor on `C ×_k C` over `C` (via `fst`). -/
theorem isRelativeEffectiveCartier_ker_diagC
    [IsSeparated (C ↘ Spec (.of k))] [SmoothOfRelativeDimension 1 (C ↘ Spec (.of k))] :
    (diagC k C).ker.IsRelativeEffectiveCartier
      (pullback.fst (C ↘ Spec (.of k)) (C ↘ Spec (.of k))) := by
  have : IsSeparated (pullback.fst (C ↘ Spec (.of k)) (C ↘ Spec (.of k))) :=
    MorphismProperty.of_isPullback (IsPullback.of_hasPullback _ _).flip inferInstance
  have : SmoothOfRelativeDimension 1 (pullback.fst (C ↘ Spec (.of k)) (C ↘ Spec (.of k))) :=
    MorphismProperty.of_isPullback (IsPullback.of_hasPullback _ _).flip inferInstance
  exact Scheme.Hom.isRelativeEffectiveCartier_ker_of_smoothOfRelativeDimension
    (diagC k C) (diagC_fst k C)

/-- `Δ_C` is an effective Cartier divisor on `C ×_k C`. -/
theorem isEffectiveCartier_ker_diagC
    [IsSeparated (C ↘ Spec (.of k))] [SmoothOfRelativeDimension 1 (C ↘ Spec (.of k))] :
    (diagC k C).ker.IsEffectiveCartier :=
  (isRelativeEffectiveCartier_ker_diagC k C).isEffectiveCartier

/-- The line-bundle class of `𝒪_{C ×_k C}(Δ_C)` (the inverse of the ideal sheaf `I_{Δ_C}`). -/
def diagCLineBundleClass
    [IsSeparated (C ↘ Spec (.of k))] [SmoothOfRelativeDimension 1 (C ↘ Spec (.of k))] :
    LineBundleClass (pullback (C ↘ Spec (.of k)) (C ↘ Spec (.of k))) :=
  (LineBundleClass.mk (isEffectiveCartier_ker_diagC k C).toInvertibleSheaf)⁻¹

/-- Definitional unfolding of `diagCLineBundleClass k C` as the inverse of the class of
`I_{Δ_C}`. -/
lemma diagCLineBundleClass_def
    [IsSeparated (C ↘ Spec (.of k))] [SmoothOfRelativeDimension 1 (C ↘ Spec (.of k))] :
    diagCLineBundleClass k C =
      (LineBundleClass.mk (isEffectiveCartier_ker_diagC k C).toInvertibleSheaf)⁻¹ := rfl

/-- The line-bundle class of `𝒪_C(P)` for a `k`-point `P : Spec k ⟶ C`. -/
def pointLineBundleClass
    [IsSeparated (C ↘ Spec (.of k))] [SmoothOfRelativeDimension 1 (C ↘ Spec (.of k))]
    (P : Spec (.of k) ⟶ C) (hP : P ≫ (C ↘ Spec (.of k)) = 𝟙 (Spec (.of k))) :
    LineBundleClass C :=
  let hPcart :=
    (Scheme.Hom.isRelativeEffectiveCartier_ker_of_smoothOfRelativeDimension P hP).isEffectiveCartier
  (LineBundleClass.mk hPcart.toInvertibleSheaf)⁻¹

/-- Definitional unfolding of `pointLineBundleClass k C P hP` as the inverse of the class of
`P.ker`. -/
lemma pointLineBundleClass_def
    [IsSeparated (C ↘ Spec (.of k))] [SmoothOfRelativeDimension 1 (C ↘ Spec (.of k))]
    (P : Spec (.of k) ⟶ C) (hP : P ≫ (C ↘ Spec (.of k)) = 𝟙 (Spec (.of k))) :
    pointLineBundleClass k C P hP =
      (LineBundleClass.mk (Scheme.Hom.isRelativeEffectiveCartier_ker_of_smoothOfRelativeDimension
        P hP).isEffectiveCartier.toInvertibleSheaf)⁻¹ := rfl

/-- The constant-left embedding `x ↦ (P, x) : C ⟶ C ×_k C`. -/
def constLeftSection (P : Spec (.of k) ⟶ C)
    (hP : P ≫ (C ↘ Spec (.of k)) = 𝟙 (Spec (.of k))) :
    C ⟶ pullback (C ↘ Spec (.of k)) (C ↘ Spec (.of k)) :=
  pullback.lift ((C ↘ Spec (.of k)) ≫ P) (𝟙 C)
    (by rw [Category.assoc, hP, Category.comp_id, Category.id_comp])

/-- The constant-right embedding `x ↦ (x, P) : C ⟶ C ×_k C`. -/
def constRightSection (P : Spec (.of k) ⟶ C)
    (hP : P ≫ (C ↘ Spec (.of k)) = 𝟙 (Spec (.of k))) :
    C ⟶ pullback (C ↘ Spec (.of k)) (C ↘ Spec (.of k)) :=
  pullback.lift (𝟙 C) ((C ↘ Spec (.of k)) ≫ P)
    (by rw [Category.assoc, hP, Category.comp_id, Category.id_comp])

/-- The pullback of the diagonal `diagC k C` along `constLeftSection k C P hP` is `P`. -/
lemma isPullback_constLeftSection_diagC (P : Spec (.of k) ⟶ C)
    (hP : P ≫ (C ↘ Spec (.of k)) = 𝟙 (Spec (.of k))) :
    IsPullback P P (constLeftSection k C P hP) (diagC k C) := by
  refine IsPullback.of_isLimit (PullbackCone.IsLimit.mk
    (by
      apply pullback.hom_ext
      · simp only [Category.assoc, constLeftSection, diagC, pullback.lift_fst, Category.comp_id]
        rw [← Category.assoc, hP, Category.id_comp]
      · simp only [Category.assoc, constLeftSection, diagC, pullback.lift_snd, Category.comp_id])
    (fun s ↦ s.fst ≫ (C ↘ Spec (.of k)))
    (fun s ↦ by
      have h1 := congrArg (· ≫ pullback.fst (C ↘ Spec (.of k)) (C ↘ Spec (.of k))) s.condition
      have h2 := congrArg (· ≫ pullback.snd (C ↘ Spec (.of k)) (C ↘ Spec (.of k))) s.condition
      simp only [Category.assoc, constLeftSection, diagC, pullback.lift_fst, pullback.lift_snd,
        Category.comp_id] at h1 h2
      rw [Category.assoc, h1, ← h2])
    (fun s ↦ by
      have h1 := congrArg (· ≫ pullback.fst (C ↘ Spec (.of k)) (C ↘ Spec (.of k))) s.condition
      simp only [Category.assoc, constLeftSection, diagC, pullback.lift_fst,
        Category.comp_id] at h1
      rw [Category.assoc, h1])
    (fun s m hfst _ ↦ by
      rw [← hfst, Category.assoc, hP, Category.comp_id]))

/-- The pullback of the diagonal `diagC k C` along `constRightSection k C P hP` is `P`. -/
lemma isPullback_constRightSection_diagC (P : Spec (.of k) ⟶ C)
    (hP : P ≫ (C ↘ Spec (.of k)) = 𝟙 (Spec (.of k))) :
    IsPullback P P (constRightSection k C P hP) (diagC k C) := by
  refine IsPullback.of_isLimit (PullbackCone.IsLimit.mk
    (by
      apply pullback.hom_ext
      · simp only [Category.assoc, constRightSection, diagC, pullback.lift_fst, Category.comp_id]
      · simp only [Category.assoc, constRightSection, diagC, pullback.lift_snd, Category.comp_id]
        rw [← Category.assoc, hP, Category.id_comp])
    (fun s ↦ s.fst ≫ (C ↘ Spec (.of k)))
    (fun s ↦ by
      have h1 := congrArg (· ≫ pullback.fst (C ↘ Spec (.of k)) (C ↘ Spec (.of k))) s.condition
      have h2 := congrArg (· ≫ pullback.snd (C ↘ Spec (.of k)) (C ↘ Spec (.of k))) s.condition
      simp only [Category.assoc, constRightSection, diagC, pullback.lift_fst, pullback.lift_snd,
        Category.comp_id] at h1 h2
      rw [Category.assoc, h2, ← h1])
    (fun s ↦ by
      have h2 := congrArg (· ≫ pullback.snd (C ↘ Spec (.of k)) (C ↘ Spec (.of k))) s.condition
      simp only [Category.assoc, constRightSection, diagC, pullback.lift_snd,
        Category.comp_id] at h2
      rw [Category.assoc, h2])
    (fun s m hfst _ ↦ by
      rw [← hfst, Category.assoc, hP, Category.comp_id]))

/-- Pulling back `𝒪_{C ×_k C}(Δ_C)` along `constLeftSection k C P hP` gives `𝒪_C(P)`. -/
lemma pullback_constLeftSection_diagCLineBundleClass
    [IsSeparated (C ↘ Spec (.of k))] [SmoothOfRelativeDimension 1 (C ↘ Spec (.of k))]
    (P : Spec (.of k) ⟶ C) (hP : P ≫ (C ↘ Spec (.of k)) = 𝟙 (Spec (.of k))) :
    LineBundleClass.pullback (constLeftSection k C P hP) (diagCLineBundleClass k C) =
      pointLineBundleClass k C P hP := by
  have hker : P.ker = (diagC k C).ker.comap (constLeftSection k C P hP) :=
    Scheme.IdealSheafData.ker_eq_comap_of_isPullback (diagC k C)
      (isPullback_constLeftSection_diagC k C P hP)
  have hPcart : P.ker.IsEffectiveCartier :=
    (Scheme.Hom.isRelativeEffectiveCartier_ker_of_smoothOfRelativeDimension P hP).isEffectiveCartier
  have hDcart := isEffectiveCartier_ker_diagC k C
  have hcomapCart : ((diagC k C).ker.comap (constLeftSection k C P hP)).IsEffectiveCartier :=
    hker ▸ hPcart
  rw [diagCLineBundleClass_def, pointLineBundleClass_def, LineBundleClass.pullback_inv,
    hDcart.pullback_mk_toInvertibleSheaf hcomapCart]
  congr 1
  rw [LineBundleClass.mk_eq_mk_iff]
  refine ⟨eqToIso ?_⟩
  rw [Scheme.IdealSheafData.IsEffectiveCartier.toInvertibleSheaf_obj,
    Scheme.IdealSheafData.IsEffectiveCartier.toInvertibleSheaf_obj, hker]

/-- Pulling back `𝒪_{C ×_k C}(Δ_C)` along `constRightSection k C P hP` gives `𝒪_C(P)`. -/
lemma pullback_constRightSection_diagCLineBundleClass
    [IsSeparated (C ↘ Spec (.of k))] [SmoothOfRelativeDimension 1 (C ↘ Spec (.of k))]
    (P : Spec (.of k) ⟶ C) (hP : P ≫ (C ↘ Spec (.of k)) = 𝟙 (Spec (.of k))) :
    LineBundleClass.pullback (constRightSection k C P hP) (diagCLineBundleClass k C) =
      pointLineBundleClass k C P hP := by
  have hker : P.ker = (diagC k C).ker.comap (constRightSection k C P hP) :=
    Scheme.IdealSheafData.ker_eq_comap_of_isPullback (diagC k C)
      (isPullback_constRightSection_diagC k C P hP)
  have hPcart : P.ker.IsEffectiveCartier :=
    (Scheme.Hom.isRelativeEffectiveCartier_ker_of_smoothOfRelativeDimension P hP).isEffectiveCartier
  have hDcart := isEffectiveCartier_ker_diagC k C
  have hcomapCart : ((diagC k C).ker.comap (constRightSection k C P hP)).IsEffectiveCartier :=
    hker ▸ hPcart
  rw [diagCLineBundleClass_def, pointLineBundleClass_def, LineBundleClass.pullback_inv,
    hDcart.pullback_mk_toInvertibleSheaf hcomapCart]
  congr 1
  rw [LineBundleClass.mk_eq_mk_iff]
  refine ⟨eqToIso ?_⟩
  rw [Scheme.IdealSheafData.IsEffectiveCartier.toInvertibleSheaf_obj,
    Scheme.IdealSheafData.IsEffectiveCartier.toInvertibleSheaf_obj, hker]

/-- The point-slice embedding `C^n ⟶ C^{n+1}` inserting `P` at coordinate `i`. -/
def insertPoint {n : ℕ} (i : Fin (n + 1)) (P : Spec (.of k) ⟶ C)
    (hP : P ≫ (C ↘ Spec (.of k)) = 𝟙 (Spec (.of k))) :
    curvePower k C n ⟶ curvePower k C (n + 1) :=
  curvePowerLift k C
    (Fin.insertNth i ((curvePower k C n ↘ Spec (.of k)) ≫ P) (fun a ↦ curvePowerProj k C a))
    (fun r ↦ Fin.succAboveCases i
      (by rw [Fin.insertNth_apply_same, Category.assoc, hP, Category.comp_id])
      (fun a ↦ by rw [Fin.insertNth_apply_succAbove]; exact curvePowerProj_over k C a) r)

/-- The point-slice embedding `insertPoint k C i P hP` commutes with the structure morphisms to
`Spec k`. -/
lemma insertPoint_over {n : ℕ} (i : Fin (n + 1)) (P : Spec (.of k) ⟶ C)
    (hP : P ≫ (C ↘ Spec (.of k)) = 𝟙 (Spec (.of k))) :
    insertPoint k C i P hP ≫ (curvePower k C (n + 1) ↘ Spec (.of k)) =
      (curvePower k C n ↘ Spec (.of k)) :=
  curvePowerLift_comp_over k C _ _

/-- The point-slice embedding `insertPoint k C i P hP` is a morphism over `Spec k`. -/
instance insertPoint_isOver {n : ℕ} (i : Fin (n + 1)) (P : Spec (.of k) ⟶ C)
    (hP : P ≫ (C ↘ Spec (.of k)) = 𝟙 (Spec (.of k))) :
    (insertPoint k C i P hP).IsOver (Spec (.of k)) :=
  ⟨insertPoint_over k C i P hP⟩

/-- Composing `insertPoint k C i P hP` with the `i`-th projection gives the constant map
to `P`. -/
@[simp]
lemma insertPoint_proj_self {n : ℕ} (i : Fin (n + 1)) (P : Spec (.of k) ⟶ C)
    (hP : P ≫ (C ↘ Spec (.of k)) = 𝟙 (Spec (.of k))) :
    insertPoint k C i P hP ≫ curvePowerProj k C i = (curvePower k C n ↘ Spec (.of k)) ≫ P := by
  rw [insertPoint, curvePowerLift_proj, Fin.insertNth_apply_same]

/-- Composing `insertPoint k C i P hP` with the `i.succAbove a`-th projection gives
`curvePowerProj k C a`. -/
@[simp]
lemma insertPoint_proj_succAbove {n : ℕ} (i : Fin (n + 1)) (P : Spec (.of k) ⟶ C)
    (hP : P ≫ (C ↘ Spec (.of k)) = 𝟙 (Spec (.of k))) (a : Fin n) :
    insertPoint k C i P hP ≫ curvePowerProj k C (i.succAbove a) = curvePowerProj k C a := by
  rw [insertPoint, curvePowerLift_proj, Fin.insertNth_apply_succAbove]

/-- `insertPoint k C i P hP` is a section of `forgetCoord k C i`. -/
@[simp]
lemma insertPoint_comp_forgetCoord {n : ℕ} (i : Fin (n + 1)) (P : Spec (.of k) ⟶ C)
    (hP : P ≫ (C ↘ Spec (.of k)) = 𝟙 (Spec (.of k))) :
    insertPoint k C i P hP ≫ forgetCoord k C i = 𝟙 (curvePower k C n) := by
  apply curvePower_hom_ext k C
  · rw [Category.assoc, forgetCoord_over, insertPoint_over, Category.id_comp]
  · intro a
    rw [Category.assoc, forgetCoord_proj, insertPoint_proj_succAbove, Category.id_comp]

/-- `insertPoint k C i P hP` is a closed immersion when `C` is separated over `Spec k`. -/
instance isClosedImmersion_insertPoint [IsSeparated (C ↘ Spec (.of k))] {n : ℕ}
    (i : Fin (n + 1)) (P : Spec (.of k) ⟶ C)
    (hP : P ≫ (C ↘ Spec (.of k)) = 𝟙 (Spec (.of k))) :
    IsClosedImmersion (insertPoint k C i P hP) :=
  (insertPoint k C i P hP).isClosedImmersion_of_comp_eq_id (insertPoint_comp_forgetCoord k C i P hP)

/-- `insertPoint i P` is the base change of `P : Spec k ⟶ C` along `curvePowerProj i`. -/
theorem isPullback_insertPoint {n : ℕ} (i : Fin (n + 1)) (P : Spec (.of k) ⟶ C)
    (hP : P ≫ (C ↘ Spec (.of k)) = 𝟙 (Spec (.of k))) :
    IsPullback (insertPoint k C i P hP) (curvePower k C n ↘ Spec (.of k))
      (curvePowerProj k C i) P := by
  have hcomm := insertPoint_proj_self k C i P hP
  refine ⟨⟨hcomm⟩, ⟨PullbackCone.IsLimit.mk hcomm
    (fun s ↦ s.fst ≫ forgetCoord k C i)
    (fun s ↦ by
      apply curvePower_hom_ext k C
      · rw [Category.assoc, insertPoint_over, Category.assoc, forgetCoord_over]
      · intro r
        refine Fin.succAboveCases i ?_ ?_ r
        · rw [Category.assoc, insertPoint_proj_self, ← Category.assoc, Category.assoc s.fst,
            forgetCoord_over]
          have hst : s.fst ≫ (curvePower k C (n + 1) ↘ Spec (.of k)) = s.snd := by
            rw [← curvePowerProj_over k C i, ← Category.assoc, s.condition, Category.assoc, hP,
              Category.comp_id]
          rw [hst, ← s.condition]
        · intro a
          rw [Category.assoc, insertPoint_proj_succAbove, Category.assoc, forgetCoord_proj])
    (fun s ↦ by
      rw [Category.assoc, forgetCoord_over, ← curvePowerProj_over k C i, ← Category.assoc,
        s.condition, Category.assoc, hP, Category.comp_id])
    (fun s m hfst _ ↦ by
      rw [← hfst, Category.assoc, insertPoint_comp_forgetCoord, Category.comp_id])⟩⟩

/-- The kernel ideal sheaf of `insertPoint k C i P hP` is a relative effective Cartier divisor on
`C^{n+1}` over `C^n` via `forgetCoord k C i`. -/
theorem isRelativeEffectiveCartier_ker_insertPoint
    [IsSeparated (C ↘ Spec (.of k))] [SmoothOfRelativeDimension 1 (C ↘ Spec (.of k))]
    {n : ℕ} (i : Fin (n + 1)) (P : Spec (.of k) ⟶ C)
    (hP : P ≫ (C ↘ Spec (.of k)) = 𝟙 (Spec (.of k))) :
    (insertPoint k C i P hP).ker.IsRelativeEffectiveCartier (forgetCoord k C i) :=
  Scheme.Hom.isRelativeEffectiveCartier_ker_of_smoothOfRelativeDimension
    (insertPoint k C i P hP) (insertPoint_comp_forgetCoord k C i P hP)

/-- The ideal sheaf of `insertPoint k C i P hP` is the pullback of `P.ker` along
`curvePowerProj k C i`. -/
theorem ker_insertPoint [IsSeparated (C ↘ Spec (.of k))] {n : ℕ}
    (i : Fin (n + 1)) (P : Spec (.of k) ⟶ C)
    (hP : P ≫ (C ↘ Spec (.of k)) = 𝟙 (Spec (.of k))) :
    (insertPoint k C i P hP).ker = P.ker.comap (curvePowerProj k C i) := by
  have : IsClosedImmersion P := P.isClosedImmersion_of_comp_eq_id hP
  exact Scheme.IdealSheafData.ker_eq_comap_of_isPullback P (isPullback_insertPoint k C i P hP)

/-- The ideal sheaf of `insertPoint i P` has line-bundle class `p_i^* 𝒪_C(-P)`. -/
theorem class_ker_insertPoint
    [IsSeparated (C ↘ Spec (.of k))] [SmoothOfRelativeDimension 1 (C ↘ Spec (.of k))]
    {n : ℕ} (i : Fin (n + 1)) (P : Spec (.of k) ⟶ C)
    (hP : P ≫ (C ↘ Spec (.of k)) = 𝟙 (Spec (.of k))) :
    LineBundleClass.mk
        (isRelativeEffectiveCartier_ker_insertPoint
          k C i P hP).isEffectiveCartier.toInvertibleSheaf =
      (LineBundleClass.pullback (curvePowerProj k C i) (pointLineBundleClass k C P hP))⁻¹ := by
  have hPcart : P.ker.IsEffectiveCartier :=
    (Scheme.Hom.isRelativeEffectiveCartier_ker_of_smoothOfRelativeDimension P hP).isEffectiveCartier
  have hIcart := (isRelativeEffectiveCartier_ker_insertPoint k C i P hP).isEffectiveCartier
  have hker := ker_insertPoint k C i P hP
  have hcomap : (P.ker.comap (curvePowerProj k C i)).IsEffectiveCartier := hker ▸ hIcart
  rw [pointLineBundleClass_def, LineBundleClass.pullback_inv, inv_inv,
    hPcart.pullback_mk_toInvertibleSheaf hcomap, LineBundleClass.mk_eq_mk_iff]
  refine ⟨eqToIso ?_⟩
  rw [Scheme.IdealSheafData.IsEffectiveCartier.toInvertibleSheaf_obj,
    Scheme.IdealSheafData.IsEffectiveCartier.toInvertibleSheaf_obj, hker]

/-- The diagonal embedding `C^n ⟶ C^{n+1}` equating coordinates `i < j` via `contractIdx hij`. -/
def diagEmbed {n : ℕ} {i j : Fin (n + 1)} (hij : i < j) :
    curvePower k C n ⟶ curvePower k C (n + 1) :=
  curvePowerLift k C (fun r ↦ curvePowerProj k C (contractIdx hij r))
    (fun r ↦ curvePowerProj_over k C (contractIdx hij r))

/-- The diagonal embedding `diagEmbed k C hij` commutes with the structure morphisms to
`Spec k`. -/
lemma diagEmbed_over {n : ℕ} {i j : Fin (n + 1)} (hij : i < j) :
    diagEmbed k C hij ≫ (curvePower k C (n + 1) ↘ Spec (.of k)) =
      (curvePower k C n ↘ Spec (.of k)) :=
  curvePowerLift_comp_over k C _ _

/-- The diagonal embedding `diagEmbed k C hij` is a morphism over `Spec k`. -/
instance diagEmbed_isOver {n : ℕ} {i j : Fin (n + 1)} (hij : i < j) :
    (diagEmbed k C hij).IsOver (Spec (.of k)) :=
  ⟨diagEmbed_over k C hij⟩

/-- Composing `diagEmbed k C hij` with the `r`-th projection gives the `contractIdx hij r`-th
projection. -/
@[simp]
lemma diagEmbed_proj {n : ℕ} {i j : Fin (n + 1)} (hij : i < j) (r : Fin (n + 1)) :
    diagEmbed k C hij ≫ curvePowerProj k C r = curvePowerProj k C (contractIdx hij r) :=
  curvePowerLift_proj k C _ _ r

/-- `diagEmbed k C hij` is a section of `forgetCoord k C j`. -/
@[simp]
lemma diagEmbed_comp_forgetCoord {n : ℕ} {i j : Fin (n + 1)} (hij : i < j) :
    diagEmbed k C hij ≫ forgetCoord k C j = 𝟙 (curvePower k C n) := by
  apply curvePower_hom_ext k C
  · rw [Category.assoc, forgetCoord_over, diagEmbed_over, Category.id_comp]
  · intro a
    rw [Category.assoc, forgetCoord_proj, diagEmbed_proj, contractIdx_succAbove, Category.id_comp]

/-- `diagEmbed k C hij` is a closed immersion when `C` is separated over `Spec k`. -/
instance isClosedImmersion_diagEmbed [IsSeparated (C ↘ Spec (.of k))] {n : ℕ}
    {i j : Fin (n + 1)} (hij : i < j) :
    IsClosedImmersion (diagEmbed k C hij) :=
  (diagEmbed k C hij).isClosedImmersion_of_comp_eq_id (diagEmbed_comp_forgetCoord k C hij)

/-- `diagEmbed hij` is the base change of `Δ_C : C ⟶ C ×_k C` along `curvePowerPair i j`. -/
theorem isPullback_diagEmbed {n : ℕ} {i j : Fin (n + 1)} (hij : i < j) :
    IsPullback (diagEmbed k C hij) (curvePowerProj k C (leftIdx hij))
      (curvePowerPair k C i j) (diagC k C) := by
  have hcomm : diagEmbed k C hij ≫ curvePowerPair k C i j =
      curvePowerProj k C (leftIdx hij) ≫ diagC k C := by
    apply pullback.hom_ext
    · simp only [Category.assoc, curvePowerPair_fst, diagEmbed_proj, contractIdx_i, diagC_fst,
        Category.comp_id]
    · simp only [Category.assoc, curvePowerPair_snd, diagEmbed_proj, contractIdx_j, diagC_snd,
        Category.comp_id]
  refine ⟨⟨hcomm⟩, ⟨PullbackCone.IsLimit.mk hcomm
    (fun s ↦ s.fst ≫ forgetCoord k C j)
    (fun s ↦ by
      have h1 := congrArg (· ≫ pullback.fst (C ↘ Spec (.of k)) (C ↘ Spec (.of k))) s.condition
      have h2 := congrArg (· ≫ pullback.snd (C ↘ Spec (.of k)) (C ↘ Spec (.of k))) s.condition
      simp only [Category.assoc, curvePowerPair_fst, curvePowerPair_snd, diagC_fst, diagC_snd,
        Category.comp_id] at h1 h2
      apply curvePower_hom_ext k C
      · rw [Category.assoc, diagEmbed_over, Category.assoc, forgetCoord_over]
      · intro r
        rw [Category.assoc, diagEmbed_proj]
        refine Fin.succAboveCases j ?_ ?_ r
        · rw [contractIdx_j, Category.assoc, forgetCoord_proj, succAbove_leftIdx, h1, h2]
        · intro a
          rw [contractIdx_succAbove, Category.assoc, forgetCoord_proj])
    (fun s ↦ by
      have h1 := congrArg (· ≫ pullback.fst (C ↘ Spec (.of k)) (C ↘ Spec (.of k))) s.condition
      simp only [Category.assoc, curvePowerPair_fst, diagC_fst, Category.comp_id] at h1
      rw [Category.assoc, forgetCoord_proj, succAbove_leftIdx, h1])
    (fun s m hfst _ ↦ by
      rw [← hfst, Category.assoc, diagEmbed_comp_forgetCoord, Category.comp_id])⟩⟩

/-- The kernel ideal sheaf of `diagEmbed k C hij` is a relative effective Cartier divisor on
`C^{n+1}` over `C^n` via `forgetCoord k C j`. -/
theorem isRelativeEffectiveCartier_ker_diagEmbed
    [IsSeparated (C ↘ Spec (.of k))] [SmoothOfRelativeDimension 1 (C ↘ Spec (.of k))]
    {n : ℕ} {i j : Fin (n + 1)} (hij : i < j) :
    (diagEmbed k C hij).ker.IsRelativeEffectiveCartier (forgetCoord k C j) :=
  Scheme.Hom.isRelativeEffectiveCartier_ker_of_smoothOfRelativeDimension
    (diagEmbed k C hij) (diagEmbed_comp_forgetCoord k C hij)

/-- The ideal sheaf of `diagEmbed k C hij` is the pullback of `(diagC k C).ker` along
`curvePowerPair k C i j`. -/
theorem ker_diagEmbed [IsSeparated (C ↘ Spec (.of k))] {n : ℕ}
    {i j : Fin (n + 1)} (hij : i < j) :
    (diagEmbed k C hij).ker = (diagC k C).ker.comap (curvePowerPair k C i j) :=
  Scheme.IdealSheafData.ker_eq_comap_of_isPullback (diagC k C) (isPullback_diagEmbed k C hij)

/-- The ideal sheaf of `diagEmbed hij` has line-bundle class `(p_i, p_j)^* 𝒪_{C ×_k C}(-Δ_C)`. -/
theorem class_ker_diagEmbed
    [IsSeparated (C ↘ Spec (.of k))] [SmoothOfRelativeDimension 1 (C ↘ Spec (.of k))]
    {n : ℕ} {i j : Fin (n + 1)} (hij : i < j) :
    LineBundleClass.mk
        (isRelativeEffectiveCartier_ker_diagEmbed k C hij).isEffectiveCartier.toInvertibleSheaf =
      (LineBundleClass.pullback (curvePowerPair k C i j) (diagCLineBundleClass k C))⁻¹ := by
  have hDcart := isEffectiveCartier_ker_diagC k C
  have hIcart := (isRelativeEffectiveCartier_ker_diagEmbed k C hij).isEffectiveCartier
  have hker := ker_diagEmbed k C hij
  have hcomap : ((diagC k C).ker.comap (curvePowerPair k C i j)).IsEffectiveCartier := hker ▸ hIcart
  rw [diagCLineBundleClass_def, LineBundleClass.pullback_inv, inv_inv,
    hDcart.pullback_mk_toInvertibleSheaf hcomap, LineBundleClass.mk_eq_mk_iff]
  refine ⟨eqToIso ?_⟩
  rw [Scheme.IdealSheafData.IsEffectiveCartier.toInvertibleSheaf_obj,
    Scheme.IdealSheafData.IsEffectiveCartier.toInvertibleSheaf_obj, hker]

/-- Restricting the pair projection `(p_i, p_{i.succAbove a})` along `insertPoint k C i P hP`
factors through `constLeftSection k C P hP`. -/
lemma insertPoint_comp_pair_self_left {n : ℕ} (i : Fin (n + 1)) (a : Fin n)
    (P : Spec (.of k) ⟶ C) (hP : P ≫ (C ↘ Spec (.of k)) = 𝟙 (Spec (.of k))) :
    insertPoint k C i P hP ≫ curvePowerPair k C i (i.succAbove a) =
      curvePowerProj k C a ≫ constLeftSection k C P hP := by
  apply pullback.hom_ext
  · simp [Category.assoc, constLeftSection]
  · simp [Category.assoc, constLeftSection]

/-- Restricting the pair projection `(p_{i.succAbove a}, p_i)` along `insertPoint k C i P hP`
factors through `constRightSection k C P hP`. -/
lemma insertPoint_comp_pair_self_right {n : ℕ} (i : Fin (n + 1)) (a : Fin n)
    (P : Spec (.of k) ⟶ C) (hP : P ≫ (C ↘ Spec (.of k)) = 𝟙 (Spec (.of k))) :
    insertPoint k C i P hP ≫ curvePowerPair k C (i.succAbove a) i =
      curvePowerProj k C a ≫ constRightSection k C P hP := by
  apply pullback.hom_ext
  · simp [Category.assoc, constRightSection]
  · simp [Category.assoc, constRightSection]

/-- Restricting the pair projection `(p_{i.succAbove a}, p_{i.succAbove b})` along
`insertPoint k C i P hP` yields `curvePowerPair k C a b`. -/
lemma insertPoint_comp_pair_succAbove {n : ℕ} (i : Fin (n + 1)) (a b : Fin n)
    (P : Spec (.of k) ⟶ C) (hP : P ≫ (C ↘ Spec (.of k)) = 𝟙 (Spec (.of k))) :
    insertPoint k C i P hP ≫ curvePowerPair k C (i.succAbove a) (i.succAbove b) =
      curvePowerPair k C a b := by
  apply pullback.hom_ext
  · simp [Category.assoc]
  · simp [Category.assoc]

/-- Restricting the pair projection `(p_r, p_s)` along `diagEmbed k C hij` yields
`curvePowerPair k C (contractIdx hij r) (contractIdx hij s)`. -/
lemma diagEmbed_comp_pair {n : ℕ} {i j : Fin (n + 1)} (hij : i < j) (r s : Fin (n + 1)) :
    diagEmbed k C hij ≫ curvePowerPair k C r s =
      curvePowerPair k C (contractIdx hij r) (contractIdx hij s) := by
  apply pullback.hom_ext
  · simp [Category.assoc]
  · simp [Category.assoc]

/-- Restricting the pair projection `(p_i, p_j)` along `diagEmbed k C hij` factors through
`diagC k C` via `curvePowerProj k C (leftIdx hij)`. -/
lemma diagEmbed_comp_pair_self {n : ℕ} {i j : Fin (n + 1)} (hij : i < j) :
    diagEmbed k C hij ≫ curvePowerPair k C i j =
      curvePowerProj k C (leftIdx hij) ≫ diagC k C := by
  apply pullback.hom_ext
  · simp [Category.assoc]
  · simp [Category.assoc]

/-- Swap symmetry of `𝒪_{C ×_k C}(Δ_C)` under switching the two factors of `C ×_k C`. -/
lemma pullback_pair_swap_diagCLineBundleClass
    [IsSeparated (C ↘ Spec (.of k))] [SmoothOfRelativeDimension 1 (C ↘ Spec (.of k))]
    {n : ℕ} (r s : Fin n) :
    LineBundleClass.pullback (curvePowerPair k C s r) (diagCLineBundleClass k C) =
      LineBundleClass.pullback (curvePowerPair k C r s) (diagCLineBundleClass k C) := by
  let sw : pullback (C ↘ Spec (.of k)) (C ↘ Spec (.of k)) ⟶
      pullback (C ↘ Spec (.of k)) (C ↘ Spec (.of k)) :=
    pullback.lift (pullback.snd _ _) (pullback.fst _ _) pullback.condition.symm
  have hsw2 : sw ≫ sw = 𝟙 _ := by
    apply pullback.hom_ext <;> simp [sw]
  have hswIso : IsIso sw := ⟨sw, hsw2, hsw2⟩
  have hdiag : diagC k C ≫ sw = diagC k C := by
    apply pullback.hom_ext <;> simp [sw, diagC]
  have hsq : IsPullback (diagC k C) (𝟙 C) sw (diagC k C) := by
    have hcomm : diagC k C ≫ sw = 𝟙 C ≫ diagC k C := hdiag.trans (Category.id_comp _).symm
    refine ⟨⟨hcomm⟩, ⟨PullbackCone.IsLimit.mk hcomm
      (fun t ↦ t.snd)
      (fun t ↦ by
        have h := congrArg (· ≫ sw) t.condition
        simpa only [Category.assoc, hsw2, Category.comp_id, hdiag] using h.symm)
      (fun _ ↦ Category.comp_id _)
      (fun _ _ _ hsnd ↦ by simpa only [Category.comp_id] using hsnd)⟩⟩
  have hker : (diagC k C).ker = (diagC k C).ker.comap sw :=
    Scheme.IdealSheafData.ker_eq_comap_of_isPullback (diagC k C) hsq
  have hDcart := isEffectiveCartier_ker_diagC k C
  have hcomap : ((diagC k C).ker.comap sw).IsEffectiveCartier := hker ▸ hDcart
  have hswClass : LineBundleClass.pullback sw (diagCLineBundleClass k C) =
      diagCLineBundleClass k C := by
    rw [diagCLineBundleClass_def, LineBundleClass.pullback_inv,
      hDcart.pullback_mk_toInvertibleSheaf hcomap]
    congr 1
    rw [LineBundleClass.mk_eq_mk_iff]
    refine ⟨eqToIso ?_⟩
    rw [Scheme.IdealSheafData.IsEffectiveCartier.toInvertibleSheaf_obj,
      Scheme.IdealSheafData.IsEffectiveCartier.toInvertibleSheaf_obj]
    exact congrArg Scheme.IdealSheafData.sheaf hker.symm
  have hpair : curvePowerPair k C r s ≫ sw = curvePowerPair k C s r := by
    apply pullback.hom_ext <;> simp [sw, Category.assoc]
  rw [← hpair, ← LineBundleClass.pullback_comp, hswClass]

end PointAndDiagonalEmbeddings

end

end AlgebraicGeometry.BrillNoetherModuli
