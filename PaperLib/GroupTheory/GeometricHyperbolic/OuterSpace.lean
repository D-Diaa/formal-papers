module

public import PaperLib.GroupTheory.Automorphism.Outer
public import PaperLib.GroupTheory.KazhdanConstant.CayleyGap
public import Mathlib.GroupTheory.GroupAction.ConjAct
public import TauCeti.Combinatorics.Graph.Serre.Path.Group
public import TauCeti.GroupTheory.GraphOfGroups.PathGroup

import PaperLib.GroupTheory.BassSerre.EulerCharacteristic
import PaperLib.GroupTheory.GraphOfGroups.Morphism
import Mathlib.GroupTheory.FreeGroup.CyclicallyReduced
import TauCeti.GroupTheory.GraphOfGroups.Rank

/-!
# Culler–Vogtmann Outer Space $\mathcal{CV}_n$ and the $(3n - 4)$ Dimension Bound

This module formalizes Culler–Vogtmann Outer space $\mathcal{CV}_n$ for $\mathrm{Out}(F_n)$
together with hyperbolic translation lengths and the sharp $(3n - 4)$ cell-dimension bound under
standard Lean axioms:

1. **Metric Serre Graphs and Basepoint-Independent Free Loop Translation Length**:
   `FreeGroup.SerreMetricStructure`, `FreeGroup.SerreGraphIso`, `FreeGroup.serreConjPathEquiv`, and
   `FreeGroup.SerreMetricStructure.loopTranslationLength` (positive on nontrivial loops, zero on
   `1`, invariant under inversion, conjugacy, and metric graph isomorphisms).
2. **Culler–Vogtmann Outer Space $\mathcal{CV}_n$**:
   unit-volume marked metric graphs `FreeGroup.MarkedMetricGraph n` of valence $\ge 3$, quotient
   space `FreeGroup.OuterSpace n`, canonical right `Out(F_n)` action
   `FreeGroup.OuterSpace.instMulActionMulOppositeOutAut`, $n$-petal rose simplex
   (`Nonempty (FreeGroup.OuterSpace n)` for $n \ge 2$), and `Out(F_n)`-equivariant hyperbolic
   translation length `FreeGroup.OuterSpace.translationLength`.
3. **Sharp $(3n - 4)$ Cell Bound**:
   `FreeGroup.card_le_of_eulerRank_of_three_le_outDegree`,
   `FreeGroup.MarkedMetricGraph.card_bounds`, and explicit connected $3$-regular rank-$n$
   witnesses `FreeGroup.trivalentRankGraph` attaining `2 * n - 2` vertices and `3 * n - 3`
   geometric edges.

## Main declarations

- `MulAut.OutAut.instMulActionConjClasses`, `FreeGroup.serrePath_ext_darts`,
  `FreeGroup.SerreMetricStructure`, `FreeGroup.serreHomMapPathGroup`,
  `FreeGroup.SerreGraphIso`, `FreeGroup.serreConjPathEquiv`,
  `FreeGroup.SerreMetricStructure.loopTranslationLength`.
- `FreeGroup.MarkedMetricGraph`, `FreeGroup.OuterSpace`,
  `FreeGroup.OuterSpace.instMulActionMulOppositeOutAut`, `FreeGroup.OuterSpace.translationLength`,
  `FreeGroup.OuterSpace.translationLength_smul`, `FreeGroup.MarkedMetricGraph.rose`,
  `FreeGroup.OuterSpace.nonempty`.
- `FreeGroup.card_le_of_eulerRank_of_three_le_outDegree`,
  `FreeGroup.trivalentRankGraph`, `FreeGroup.connected_trivalentRankGraph`,
  `FreeGroup.isRegularOfDegree_trivalentRankGraph`,
  `FreeGroup.card_trivalentRankGraph`, `FreeGroup.MarkedMetricGraph.card_bounds`.
-/

@[expose] public section

open Function Set
open scoped Pointwise

universe u v u' v' w x

namespace MulAut.OutAut

/-- Canonical action of `MulAut.OutAut G` on conjugacy classes `ConjClasses G`. -/
instance instMulActionConjClasses {G : Type*} [Group G] :
    MulAction (MulAut.OutAut G) (ConjClasses G) where
  smul φ c := Quotient.liftOn₂ φ c (fun ψ x ↦ ConjClasses.mk (ψ x)) fun ψ₁ x₁ ψ₂ x₂ hψ hx ↦ by
    obtain ⟨g, hg⟩ := MulAut.outAutMk_eq_iff.mp (Quotient.sound hψ)
    obtain ⟨u, hu⟩ : IsConj x₁ x₂ := ConjClasses.mk_eq_mk_iff_isConj.mp (Quotient.sound hx)
    have hx₂ : x₂ = (u : G) * x₁ * (u : G)⁻¹ := eq_mul_inv_of_mul_eq hu.eq.symm
    let c₀ : G := ψ₂ (u : G) * g
    refine ConjClasses.mk_eq_mk_iff_isConj.mpr
      ⟨⟨c₀, c₀⁻¹, mul_inv_cancel c₀, inv_mul_cancel c₀⟩, ?_⟩
    change c₀ * ψ₁ x₁ = ψ₂ x₂ * c₀
    rw [hx₂, map_mul, map_mul, map_inv, hg x₁]; dsimp only [c₀]; group
  one_smul c := Quotient.inductionOn c fun _ ↦ rfl
  mul_smul φ₁ φ₂ c := by
    rcases QuotientGroup.mk_surjective φ₁ with ⟨_, rfl⟩
    rcases QuotientGroup.mk_surjective φ₂ with ⟨_, rfl⟩
    exact Quotient.inductionOn c fun _ ↦ rfl

@[simp, grind =]
theorem mk_smul_conjClasses_mk {G : Type*} [Group G] (ψ : MulAut G) (x : G) :
    (QuotientGroup.mk ψ : MulAut.OutAut G) • ConjClasses.mk x = ConjClasses.mk (ψ x) := rfl

end MulAut.OutAut

namespace FreeGroup
open TauCeti

section MetricIsoAndPathGroup

/-- Two Serre paths with identical endpoints and dart lists are equal. -/
theorem serrePath_ext_darts {Γ : SerreGraph.{u, v}} {a b : Γ.V} {p₁ p₂ : Γ.Path a b}
    (h : SerreGraph.Path.darts Γ p₁ = SerreGraph.Path.darts Γ p₂) : p₁ = p₂ := by
  induction p₁ with
  | nil => cases p₂ with | nil => rfl | cons _ _ => simp at h
  | cons q₁ f₁ ih =>
    cases p₂ with
    | nil => simp at h
    | cons q₂ f₂ =>
      simp only [SerreGraph.Path.darts_cons] at h
      obtain ⟨hq, hf⟩ := List.append_inj' h (rfl : ([f₁.1] : List Γ.E).length = [f₂.1].length)
      have hf1 : f₁.1 = f₂.1 := List.singleton_injective hf
      have hc := f₁.2.1.symm.trans ((congrArg Γ.src hf1).trans f₂.2.1); subst hc
      obtain rfl : f₁ = f₂ := Subtype.ext hf1
      exact congrArg (·.cons f₁) (ih hq)

/-- A metric structure on a Serre graph `Γ` assigns a positive reversal-invariant length to each
dart. -/
@[ext]
structure SerreMetricStructure (Γ : SerreGraph.{u, v}) where
  /-- Positive real length of each dart. -/
  length : Γ.E → ℝ
  /-- Strict positivity of dart lengths. -/
  length_pos : ∀ e : Γ.E, 0 < length e
  /-- Reversal invariance of dart lengths. -/
  length_rev : ∀ e : Γ.E, length (Γ.rev e) = length e

namespace SerreMetricStructure
variable {Γ : SerreGraph.{u, v}} (ℓ : SerreMetricStructure Γ)

/-- Volume `(∑ e : Γ.E, ℓ.length e) / 2` of a finite metric Serre graph. -/
noncomputable def volume [Fintype Γ.E] : ℝ := (∑ e : Γ.E, ℓ.length e) / 2

/-- Definitional equality for `SerreMetricStructure.volume`. -/
theorem volume_def [Fintype Γ.E] : ℓ.volume = (∑ e : Γ.E, ℓ.length e) / 2 := rfl

/-- Total metric length of a Serre path `p`. -/
def pathLength {a b : Γ.V} (p : Γ.Path a b) : ℝ := ((SerreGraph.Path.darts Γ p).map ℓ.length).sum

@[simp, grind =]
theorem pathLength_nil (a : Γ.V) : ℓ.pathLength (Quiver.Path.nil : Γ.Path a a) = 0 := by
  simp [pathLength]

@[simp, grind =]
theorem pathLength_cons {a b c : Γ.V} (p : Γ.Path a b) (e : b ⟶ c) :
    ℓ.pathLength (p.cons e) = ℓ.pathLength p + ℓ.length e.1 := by simp [pathLength]

@[simp, grind =]
theorem pathLength_comp {a b c : Γ.V} (p : Γ.Path a b) (q : Γ.Path b c) :
    ℓ.pathLength (p.comp q) = ℓ.pathLength p + ℓ.pathLength q := by simp [pathLength]

@[simp, grind =]
theorem pathLength_reverse {a b : Γ.V} (p : Γ.Path a b) :
    ℓ.pathLength p.reverse = ℓ.pathLength p := by
  induction p with
  | nil => simp
  | cons q e ih =>
    rw [Quiver.Path.reverse, pathLength_comp, ih, pathLength_cons, Quiver.Hom.toPath]
    simp [Γ.reverse_val, ℓ.length_rev, add_comm]

theorem pathLength_nonneg {a b : Γ.V} (p : Γ.Path a b) : 0 ≤ ℓ.pathLength p :=
  List.sum_nonneg <| by
    intro r hr; rcases List.mem_map.mp hr with ⟨e, -, rfl⟩; exact (ℓ.length_pos e).le

end SerreMetricStructure

/-- Pushforward of a Serre path along `f : Γ.Hom Δ`, typed directly on `f.mapV`. -/
def serreHomMapPath {Γ : SerreGraph.{u, v}} {Δ : SerreGraph.{u', v'}} (f : Γ.Hom Δ)
    {a b : Γ.V} (p : Γ.Path a b) : Δ.Path (f.mapV a) (f.mapV b) :=
  f.toPrefunctor.mapPath p

@[simp]
theorem serreHomMapPath_nil {Γ : SerreGraph.{u, v}} {Δ : SerreGraph.{u', v'}} (f : Γ.Hom Δ)
    (a : Γ.V) : serreHomMapPath f (Quiver.Path.nil : Γ.Path a a) = Quiver.Path.nil := rfl

@[simp]
theorem serreHomMapPath_comp {Γ : SerreGraph.{u, v}} {Δ : SerreGraph.{u', v'}} (f : Γ.Hom Δ)
    {a b c : Γ.V} (p : Γ.Path a b) (q : Γ.Path b c) :
    serreHomMapPath f (p.comp q) = (serreHomMapPath f p).comp (serreHomMapPath f q) :=
  Prefunctor.mapPath_comp f.toPrefunctor p q

/-- Morphisms of Serre graphs preserve path backtrack homotopy. -/
theorem homotopic_serreHomMapPath {Γ : SerreGraph.{u, v}} {Δ : SerreGraph.{u', v'}} (f : Γ.Hom Δ)
    {a b : Γ.V} {p q : Γ.Path a b} (h : SerreGraph.Path.Homotopic Γ p q) :
    SerreGraph.Path.Homotopic Δ (serreHomMapPath f p) (serreHomMapPath f q) := by
  induction h with
  | refl => exact .refl _
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | cons _ e ih => exact ih.cons (f.toPrefunctor.map e)
  | backtrack p e =>
    change SerreGraph.Path.Homotopic Δ
      (((f.toPrefunctor.mapPath p).cons (f.toPrefunctor.map e)).cons
        (f.toPrefunctor.map (Quiver.reverse e))) (f.toPrefunctor.mapPath p)
    rw [Prefunctor.map_reverse]
    exact .backtrack (f.toPrefunctor.mapPath p) (f.toPrefunctor.map e)

/-- Functorial homomorphism `PathGroup Γ v →* PathGroup Δ (f.mapV v)` induced by `f : Γ.Hom Δ`. -/
noncomputable def serreHomMapPathGroup {Γ : SerreGraph.{u, v}} {Δ : SerreGraph.{u', v'}}
    (f : Γ.Hom Δ) (v : Γ.V) :
    SerreGraph.PathGroup Γ v →* SerreGraph.PathGroup Δ (f.mapV v) where
  toFun γ := SerreGraph.PathGroup.ofPath (serreHomMapPath f γ.toPath)
  map_one' := by simp
  map_mul' γ₁ γ₂ := by
    rw [SerreGraph.PathGroup.toPath_mul]
    have hhom :=
      (homotopic_serreHomMapPath f
        (SerreGraph.Path.homotopic_reduce Γ (γ₁.toPath.comp γ₂.toPath))).symm
    rw [(SerreGraph.PathGroup.ofPath_eq_iff_homotopic _ _).mpr hhom, serreHomMapPath_comp,
      SerreGraph.PathGroup.ofPath_comp]

@[simp, grind =]
theorem serreHomMapPathGroup_ofPath {Γ : SerreGraph.{u, v}} {Δ : SerreGraph.{u', v'}}
    (f : Γ.Hom Δ) {v : Γ.V} (p : Γ.Path v v) :
    serreHomMapPathGroup f v (SerreGraph.PathGroup.ofPath p) =
      SerreGraph.PathGroup.ofPath (serreHomMapPath f p) := by
  change SerreGraph.PathGroup.ofPath (serreHomMapPath f (SerreGraph.PathGroup.ofPath p).toPath) = _
  rw [SerreGraph.PathGroup.toPath_ofPath]
  exact ((SerreGraph.PathGroup.ofPath_eq_iff_homotopic _ _).mpr
    (homotopic_serreHomMapPath f (SerreGraph.Path.homotopic_reduce Γ p))).symm

/-- An isomorphism between Serre graphs `Γ` and `Δ`. -/
@[ext]
structure SerreGraphIso (Γ : SerreGraph.{u, v}) (Δ : SerreGraph.{u', v'}) where
  /-- Bijection on vertices. -/
  equivV : Γ.V ≃ Δ.V
  /-- Bijection on darts. -/
  equivE : Γ.E ≃ Δ.E
  /-- Compatibility with dart sources. -/
  map_src : ∀ e : Γ.E, Δ.src (equivE e) = equivV (Γ.src e)
  /-- Compatibility with dart reversal. -/
  map_rev : ∀ e : Γ.E, equivE (Γ.rev e) = Δ.rev (equivE e)

namespace SerreGraphIso

/-- Identity isomorphism of a Serre graph. -/
def refl (Γ : SerreGraph.{u, v}) : SerreGraphIso Γ Γ :=
  ⟨Equiv.refl _, Equiv.refl _, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Inverse of a Serre graph isomorphism. -/
def symm {Γ : SerreGraph.{u, v}} {Δ : SerreGraph.{u', v'}} (Φ : SerreGraphIso Γ Δ) :
    SerreGraphIso Δ Γ where
  equivV := Φ.equivV.symm
  equivE := Φ.equivE.symm
  map_src e := Φ.equivV.eq_symm_apply.mpr ((Φ.map_src (Φ.equivE.symm e)).symm.trans
    (congrArg Δ.src (Φ.equivE.apply_symm_apply e)))
  map_rev e := Φ.equivE.symm_apply_eq.mpr ((Φ.map_rev (Φ.equivE.symm e)).trans
    (congrArg Δ.rev (Φ.equivE.apply_symm_apply e))).symm

/-- Composition of Serre graph isomorphisms. -/
def trans {Γ : SerreGraph.{u, v}} {Δ : SerreGraph.{u', v'}} {Θ : SerreGraph.{w, x}}
    (Φ : SerreGraphIso Γ Δ) (Ψ : SerreGraphIso Δ Θ) : SerreGraphIso Γ Θ where
  equivV := Φ.equivV.trans Ψ.equivV
  equivE := Φ.equivE.trans Ψ.equivE
  map_src e := (Ψ.map_src (Φ.equivE e)).trans (congrArg Ψ.equivV (Φ.map_src e))
  map_rev e := (congrArg Ψ.equivE (Φ.map_rev e)).trans (Ψ.map_rev (Φ.equivE e))

@[simp]
theorem symm_equivE {Γ : SerreGraph.{u, v}} {Δ : SerreGraph.{u', v'}} (Φ : SerreGraphIso Γ Δ) :
    Φ.symm.equivE = Φ.equivE.symm := rfl

@[simp]
theorem trans_equivE {Γ : SerreGraph.{u, v}} {Δ : SerreGraph.{u', v'}} {Θ : SerreGraph.{w, x}}
    (Φ : SerreGraphIso Γ Δ) (Ψ : SerreGraphIso Δ Θ) :
    (Φ.trans Ψ).equivE = Φ.equivE.trans Ψ.equivE := rfl

/-- Underlying Serre graph morphism of `Φ : SerreGraphIso Γ Δ`. -/
def toHom {Γ : SerreGraph.{u, v}} {Δ : SerreGraph.{u', v'}} (Φ : SerreGraphIso Γ Δ) : Γ.Hom Δ :=
  ⟨Φ.equivV, Φ.equivE, Φ.map_src, Φ.map_rev⟩

/-- Pushforward of a Serre path along `Φ : SerreGraphIso Γ Δ`, typed directly on `Φ.equivV`. -/
def mapPath {Γ : SerreGraph.{u, v}} {Δ : SerreGraph.{u', v'}} (Φ : SerreGraphIso Γ Δ)
    {a b : Γ.V} (p : Γ.Path a b) : Δ.Path (Φ.equivV a) (Φ.equivV b) :=
  serreHomMapPath Φ.toHom p

@[simp]
theorem mapPath_nil {Γ : SerreGraph.{u, v}} {Δ : SerreGraph.{u', v'}} (Φ : SerreGraphIso Γ Δ)
    (a : Γ.V) : Φ.mapPath (Quiver.Path.nil : Γ.Path a a) = Quiver.Path.nil := rfl

@[simp]
theorem darts_mapPath {Γ : SerreGraph.{u, v}} {Δ : SerreGraph.{u', v'}} (Φ : SerreGraphIso Γ Δ)
    {a b : Γ.V} (p : Γ.Path a b) :
    SerreGraph.Path.darts Δ (Φ.mapPath p) = (SerreGraph.Path.darts Γ p).map Φ.equivE := by
  induction p with
  | nil => simp
  | cons q e ih =>
    change SerreGraph.Path.darts Δ ((Φ.mapPath q).cons (Φ.toHom.toPrefunctor.map e)) = _
    simp [ih, SerreGraphIso.toHom, SerreGraph.Hom.toPrefunctor]

@[simp]
theorem mapPath_comp {Γ : SerreGraph.{u, v}} {Δ : SerreGraph.{u', v'}} (Φ : SerreGraphIso Γ Δ)
    {a b c : Γ.V} (p : Γ.Path a b) (q : Γ.Path b c) :
    Φ.mapPath (p.comp q) = (Φ.mapPath p).comp (Φ.mapPath q) :=
  Prefunctor.mapPath_comp Φ.toHom.toPrefunctor p q

private theorem list_map_reverse {α β : Type*} (f : α → β) :
    ∀ l : List α, l.reverse.map f = (l.map f).reverse
  | [] => rfl
  | x :: xs => by simp [list_map_reverse f xs]

@[simp]
theorem mapPath_reverse {Γ : SerreGraph.{u, v}} {Δ : SerreGraph.{u', v'}} (Φ : SerreGraphIso Γ Δ)
    {a b : Γ.V} (p : Γ.Path a b) :
    Φ.mapPath p.reverse = (Φ.mapPath p).reverse :=
  serrePath_ext_darts <| by
    have hfn : Φ.equivE ∘ Γ.rev = Δ.rev ∘ Φ.equivE := funext Φ.map_rev
    have hm1 : (SerreGraph.Path.darts Γ p.reverse).map Φ.equivE =
        ((SerreGraph.Path.darts Γ p).reverse.map (Φ.equivE ∘ Γ.rev)) := by
      rw [SerreGraph.Path.darts_reverse, List.map_map]
    have hm2 : (SerreGraph.Path.darts Δ (Φ.mapPath p).reverse) =
        ((SerreGraph.Path.darts Γ p).reverse.map (Δ.rev ∘ Φ.equivE)) := by
      rw [SerreGraph.Path.darts_reverse, darts_mapPath, ← list_map_reverse, List.map_map]
    rw [darts_mapPath, hm1, hm2, hfn]

private theorem cast_homotopic {Γ : SerreGraph.{u, v}} {u' v' : Γ.V} (hu : u' = v')
    {q₁ q₂ : Γ.Path u' u'} (h : SerreGraph.Path.Homotopic Γ q₁ q₂) :
    SerreGraph.Path.Homotopic Γ (q₁.cast hu hu) (q₂.cast hu hu) := by subst hu; exact h

/-- Induced isomorphism `PathGroup Γ v ≃* PathGroup Δ (Φ.equivV v)`. -/
noncomputable def mapPathGroup {Γ : SerreGraph.{u, v}} {Δ : SerreGraph.{u', v'}}
    (Φ : SerreGraphIso Γ Δ) (v : Γ.V) :
    SerreGraph.PathGroup Γ v ≃* SerreGraph.PathGroup Δ (Φ.equivV v) where
  toFun := serreHomMapPathGroup Φ.toHom v
  invFun δ :=
    have hv : Φ.symm.equivV (Φ.equivV v) = v := Φ.equivV.symm_apply_apply v
    SerreGraph.PathGroup.ofPath <| (Φ.symm.mapPath δ.toPath).cast hv hv
  left_inv γ := by
    have hv : Φ.symm.equivV (Φ.equivV v) = v := Φ.equivV.symm_apply_apply v
    induction γ using SerreGraph.PathGroup.induction_on with | h p =>
    dsimp only; rw [serreHomMapPathGroup_ofPath, SerreGraph.PathGroup.toPath_ofPath]
    have hred := homotopic_serreHomMapPath Φ.symm.toHom
      (SerreGraph.Path.homotopic_reduce Δ (Φ.mapPath p))
    have heq : (Φ.symm.mapPath (Φ.mapPath p)).cast hv hv = p := serrePath_ext_darts (by simp)
    exact ((SerreGraph.PathGroup.ofPath_eq_iff_homotopic _ _).mpr
      (cast_homotopic hv hred.symm)).trans (congrArg SerreGraph.PathGroup.ofPath heq)
  right_inv δ := by
    have hv : Φ.symm.equivV (Φ.equivV v) = v := Φ.equivV.symm_apply_apply v
    induction δ using SerreGraph.PathGroup.induction_on with | h q =>
    dsimp only; rw [SerreGraph.PathGroup.toPath_ofPath]
    have hq_red :
        SerreGraph.PathGroup.ofPath ((Φ.symm.mapPath (SerreGraph.Path.reduce Δ q)).cast hv hv) =
          SerreGraph.PathGroup.ofPath ((Φ.symm.mapPath q).cast hv hv) :=
      (SerreGraph.PathGroup.ofPath_eq_iff_homotopic _ _).mpr <| cast_homotopic hv <|
        (homotopic_serreHomMapPath Φ.symm.toHom (SerreGraph.Path.homotopic_reduce Δ q)).symm
    rw [hq_red, serreHomMapPathGroup_ofPath]
    change SerreGraph.PathGroup.ofPath (Φ.mapPath ((Φ.symm.mapPath q).cast hv hv)) =
      SerreGraph.PathGroup.ofPath q
    exact congrArg SerreGraph.PathGroup.ofPath (serrePath_ext_darts (by simp))
  map_mul' := (serreHomMapPathGroup Φ.toHom v).map_mul

@[simp, grind =]
theorem mapPathGroup_ofPath {Γ : SerreGraph.{u, v}} {Δ : SerreGraph.{u', v'}}
    (Φ : SerreGraphIso Γ Δ) {v : Γ.V} (p : Γ.Path v v) :
    Φ.mapPathGroup v (SerreGraph.PathGroup.ofPath p) =
      SerreGraph.PathGroup.ofPath (Φ.mapPath p) :=
  serreHomMapPathGroup_ofPath Φ.toHom p

theorem trans_mapPathGroup {Γ : SerreGraph.{u, v}} {Δ : SerreGraph.{u', v'}}
    {Θ : SerreGraph.{w, x}} (Φ : SerreGraphIso Γ Δ) (Ψ : SerreGraphIso Δ Θ) (v : Γ.V)
    (γ : SerreGraph.PathGroup Γ v) :
    (Φ.trans Ψ).mapPathGroup v γ =
      (Ψ.mapPathGroup (Φ.equivV v) (Φ.mapPathGroup v γ) :
        SerreGraph.PathGroup Θ ((Φ.trans Ψ).equivV v)) := by
  induction γ using SerreGraph.PathGroup.induction_on with | h c =>
  simp only [mapPathGroup_ofPath]
  refine congrArg SerreGraph.PathGroup.ofPath (serrePath_ext_darts ?_)
  rw [darts_mapPath]
  change (SerreGraph.Path.darts Γ c).map (Ψ.equivE ∘ Φ.equivE) =
    SerreGraph.Path.darts Θ (Ψ.mapPath (Φ.mapPath c))
  rw [darts_mapPath, darts_mapPath, List.map_map]

end SerreGraphIso

/-- Change-of-basepoint isomorphism `PathGroup Γ u₀ ≃* PathGroup Γ v₀` (`γ ↦ [p⁻¹ · γ · p]`). -/
noncomputable def serreConjPathEquiv {Γ : SerreGraph.{u, v}} {u₀ v₀ : Γ.V} (p : Γ.Path u₀ v₀) :
    SerreGraph.PathGroup Γ u₀ ≃* SerreGraph.PathGroup Γ v₀ where
  toFun γ := SerreGraph.PathGroup.ofPath ((p.reverse.comp γ.toPath).comp p)
  invFun δ := SerreGraph.PathGroup.ofPath ((p.comp δ.toPath).comp p.reverse)
  left_inv γ := by
    dsimp only; rw [SerreGraph.PathGroup.toPath_ofPath]
    have h₁ := ((SerreGraph.Path.homotopic_reduce Γ ((p.reverse.comp γ.toPath).comp p)).comp_left
      Γ p |>.comp_right Γ p.reverse).symm
    have ha : ((p.comp ((p.reverse.comp γ.toPath).comp p)).comp p.reverse) =
        (((p.comp p.reverse).comp γ.toPath).comp (p.comp p.reverse)) := by
      simp [Quiver.Path.comp_assoc]
    have h₂ : SerreGraph.Path.Homotopic Γ
        ((p.comp ((p.reverse.comp γ.toPath).comp p)).comp p.reverse) γ.toPath := by
      rw [ha]
      exact (((SerreGraph.Path.Homotopic.comp_reverse Γ p).comp_right Γ γ.toPath).comp Γ
        (SerreGraph.Path.Homotopic.comp_reverse Γ p)).trans
        (by rw [Quiver.Path.nil_comp, Quiver.Path.comp_nil]; exact .refl _)
    exact ((SerreGraph.PathGroup.ofPath_eq_iff_homotopic _ _).mpr (h₁.trans h₂)).trans
      (SerreGraph.PathGroup.ofPath_toPath γ)
  right_inv δ := by
    dsimp only; rw [SerreGraph.PathGroup.toPath_ofPath]
    have h₁ := ((SerreGraph.Path.homotopic_reduce Γ ((p.comp δ.toPath).comp p.reverse)).comp_left
      Γ p.reverse |>.comp_right Γ p).symm
    have ha : ((p.reverse.comp ((p.comp δ.toPath).comp p.reverse)).comp p) =
        (((p.reverse.comp p).comp δ.toPath).comp (p.reverse.comp p)) := by
      simp [Quiver.Path.comp_assoc]
    have h₂ : SerreGraph.Path.Homotopic Γ
        ((p.reverse.comp ((p.comp δ.toPath).comp p.reverse)).comp p) δ.toPath := by
      rw [ha]
      exact (((SerreGraph.Path.Homotopic.reverse_comp Γ p).comp_right Γ δ.toPath).comp Γ
        (SerreGraph.Path.Homotopic.reverse_comp Γ p)).trans
        (by rw [Quiver.Path.nil_comp, Quiver.Path.comp_nil]; exact .refl _)
    exact ((SerreGraph.PathGroup.ofPath_eq_iff_homotopic _ _).mpr (h₁.trans h₂)).trans
      (SerreGraph.PathGroup.ofPath_toPath δ)
  map_mul' γ₁ γ₂ := by
    rw [SerreGraph.PathGroup.toPath_mul, ← SerreGraph.PathGroup.ofPath_comp,
      SerreGraph.PathGroup.ofPath_eq_iff_homotopic]
    refine ((SerreGraph.Path.homotopic_reduce Γ (γ₁.toPath.comp γ₂.toPath)).comp_left Γ p.reverse
      |>.comp_right Γ p).symm.trans ?_
    have ha : (((p.reverse.comp γ₁.toPath).comp p).comp ((p.reverse.comp γ₂.toPath).comp p)) =
        (((p.reverse.comp γ₁.toPath).comp (p.comp p.reverse)).comp (γ₂.toPath.comp p)) := by
      simp [Quiver.Path.comp_assoc]
    rw [ha]
    exact ((((SerreGraph.Path.Homotopic.comp_reverse Γ p).comp_left Γ
      (p.reverse.comp γ₁.toPath)).comp_right Γ (γ₂.toPath.comp p)).trans
      (by simp only [Quiver.Path.comp_nil, Quiver.Path.comp_assoc]; exact .refl _)).symm

@[simp, grind =]
theorem serreConjPathEquiv_ofPath {Γ : SerreGraph.{u, v}} {u₀ v₀ : Γ.V} (p : Γ.Path u₀ v₀)
    (c : Γ.Path u₀ u₀) :
    serreConjPathEquiv p (SerreGraph.PathGroup.ofPath c) =
      SerreGraph.PathGroup.ofPath ((p.reverse.comp c).comp p) := by
  change SerreGraph.PathGroup.ofPath ((p.reverse.comp (SerreGraph.PathGroup.ofPath c).toPath).comp
    p) = _
  rw [SerreGraph.PathGroup.toPath_ofPath]
  exact (SerreGraph.PathGroup.ofPath_eq_iff_homotopic _ _).mpr
    ((SerreGraph.Path.homotopic_reduce Γ c).comp_left Γ p.reverse |>.comp_right Γ p).symm

@[simp]
theorem serreConjPathEquiv_nil {Γ : SerreGraph.{u, v}} (u₀ : Γ.V)
    (γ : SerreGraph.PathGroup Γ u₀) :
    serreConjPathEquiv (Quiver.Path.nil : Γ.Path u₀ u₀) γ = γ := by
  induction γ using SerreGraph.PathGroup.induction_on with | h c => simp [Quiver.Path.nil_comp]

theorem serreConjPathEquiv_comp {Γ : SerreGraph.{u, v}} {a b c : Γ.V} (p : Γ.Path a b)
    (q : Γ.Path b c) (γ : SerreGraph.PathGroup Γ a) :
    serreConjPathEquiv (p.comp q) γ = serreConjPathEquiv q (serreConjPathEquiv p γ) := by
  induction γ using SerreGraph.PathGroup.induction_on with | h r =>
  simp [Quiver.Path.reverse_comp, Quiver.Path.comp_assoc]

@[simp]
theorem serreConjPathEquiv_reverse_apply {Γ : SerreGraph.{u, v}} {a b : Γ.V} (p : Γ.Path a b)
    (γ : SerreGraph.PathGroup Γ a) :
    serreConjPathEquiv p.reverse (serreConjPathEquiv p γ) = γ := by
  induction γ using SerreGraph.PathGroup.induction_on with | h r =>
  rw [serreConjPathEquiv_ofPath, serreConjPathEquiv_ofPath, Quiver.Path.reverse_reverse,
    SerreGraph.PathGroup.ofPath_eq_iff_homotopic]
  have ha : ((p.comp ((p.reverse.comp r).comp p)).comp p.reverse) =
      (((p.comp p.reverse).comp r).comp (p.comp p.reverse)) := by simp [Quiver.Path.comp_assoc]
  rw [ha]
  exact (((SerreGraph.Path.Homotopic.comp_reverse Γ p).comp_right Γ r).comp Γ
    (SerreGraph.Path.Homotopic.comp_reverse Γ p)).trans
    (by rw [Quiver.Path.nil_comp, Quiver.Path.comp_nil]; exact .refl _)

theorem mapPathGroup_serreConjPathEquiv {Γ : SerreGraph.{u, v}} {Δ : SerreGraph.{u', v'}}
    (Φ : SerreGraphIso Γ Δ) {a b : Γ.V} (p : Γ.Path a b) (γ : SerreGraph.PathGroup Γ a) :
    Φ.mapPathGroup b (serreConjPathEquiv p γ) =
      serreConjPathEquiv (Φ.mapPath p) (Φ.mapPathGroup a γ) := by
  induction γ using SerreGraph.PathGroup.induction_on with | h r => simp

private theorem serreConjPathEquiv_cast_iff {Γ : SerreGraph.{u, v}} {a b b' : Γ.V} (hb : b = b')
    (p : Γ.Path a b) (c : Γ.Path b b) (γ : SerreGraph.PathGroup Γ a) :
    (serreConjPathEquiv p γ = SerreGraph.PathGroup.ofPath c) ↔
      (serreConjPathEquiv (p.cast rfl hb) γ = SerreGraph.PathGroup.ofPath (c.cast hb hb)) := by
  subst hb; rfl

namespace SerreMetricStructure

/-- Metric lengths of all closed Serre paths freely homotopic to `γ : PathGroup Γ v₀`. -/
def freeLoopLengths {Γ : SerreGraph.{u, v}} (ℓ : SerreMetricStructure Γ) {v₀ : Γ.V}
    (γ : SerreGraph.PathGroup Γ v₀) : Set ℝ :=
  {L : ℝ | ∃ (u : Γ.V) (c : Γ.Path u u) (p : Γ.Path v₀ u),
    serreConjPathEquiv p γ = SerreGraph.PathGroup.ofPath c ∧ ℓ.pathLength c = L}

/-- Hyperbolic translation length of `γ : PathGroup Γ v₀` in `(Γ, ℓ)`. -/
noncomputable def loopTranslationLength {Γ : SerreGraph.{u, v}} (ℓ : SerreMetricStructure Γ)
    {v₀ : Γ.V} (γ : SerreGraph.PathGroup Γ v₀) : ℝ := sInf (ℓ.freeLoopLengths γ)

theorem freeLoopLengths_nonempty {Γ : SerreGraph.{u, v}} (ℓ : SerreMetricStructure Γ) {v₀ : Γ.V}
    (γ : SerreGraph.PathGroup Γ v₀) : (ℓ.freeLoopLengths γ).Nonempty :=
  ⟨ℓ.pathLength γ.toPath, ⟨v₀, γ.toPath, .nil, by simp, rfl⟩⟩

theorem bddBelow_freeLoopLengths {Γ : SerreGraph.{u, v}} (ℓ : SerreMetricStructure Γ) {v₀ : Γ.V}
    (γ : SerreGraph.PathGroup Γ v₀) : BddBelow (ℓ.freeLoopLengths γ) :=
  ⟨0, fun _ ⟨_, c, _, _, hL⟩ ↦ hL ▸ ℓ.pathLength_nonneg c⟩

theorem freeLoopLengths_serreConjPathEquiv {Γ : SerreGraph.{u, v}} (ℓ : SerreMetricStructure Γ)
    {u₀ v₀ : Γ.V} (q : Γ.Path u₀ v₀) (γ : SerreGraph.PathGroup Γ u₀) :
    ℓ.freeLoopLengths (serreConjPathEquiv q γ) = ℓ.freeLoopLengths γ := by
  ext L; refine ⟨fun ⟨w, c, p, hcp, hL⟩ ↦ ⟨w, c, q.comp p, by rwa [serreConjPathEquiv_comp],
    hL⟩, fun ⟨w, c, p, hcp, hL⟩ ↦ ⟨w, c, q.reverse.comp p, ?_, hL⟩⟩
  rw [serreConjPathEquiv_comp, ← hcp, serreConjPathEquiv_reverse_apply]

theorem freeLoopLengths_conj {Γ : SerreGraph.{u, v}} (ℓ : SerreMetricStructure Γ) {v₀ : Γ.V}
    (α γ : SerreGraph.PathGroup Γ v₀) :
    ℓ.freeLoopLengths (α * γ * α⁻¹) = ℓ.freeLoopLengths γ := by
  have hconj : α * γ * α⁻¹ = serreConjPathEquiv α.toPath.reverse γ := by
    conv_lhs => rw [← SerreGraph.PathGroup.ofPath_toPath α, ← SerreGraph.PathGroup.ofPath_toPath γ]
    conv_rhs => rw [← SerreGraph.PathGroup.ofPath_toPath γ]
    rw [← SerreGraph.PathGroup.ofPath_reverse, ← SerreGraph.PathGroup.ofPath_comp,
      ← SerreGraph.PathGroup.ofPath_comp, serreConjPathEquiv_ofPath, Quiver.Path.reverse_reverse]
  rw [hconj, ℓ.freeLoopLengths_serreConjPathEquiv]

theorem freeLoopLengths_iso {Γ₁ : SerreGraph.{u, v}} {Γ₂ : SerreGraph.{u', v'}}
    (ℓ₁ : SerreMetricStructure Γ₁) (ℓ₂ : SerreMetricStructure Γ₂) (Φ : SerreGraphIso Γ₁ Γ₂)
    (hlen : ∀ e : Γ₁.E, ℓ₂.length (Φ.equivE e) = ℓ₁.length e) {v₀ : Γ₁.V}
    (γ : SerreGraph.PathGroup Γ₁ v₀) :
    ℓ₂.freeLoopLengths (Φ.mapPathGroup v₀ γ) = ℓ₁.freeLoopLengths γ := by
  have hpathLen : ∀ {a b : Γ₁.V} (r : Γ₁.Path a b),
      ℓ₂.pathLength (Φ.mapPath r) = ℓ₁.pathLength r := fun r ↦ by
    have hfn : ℓ₂.length ∘ Φ.equivE = ℓ₁.length := funext hlen
    rw [pathLength, pathLength, SerreGraphIso.darts_mapPath, List.map_map, hfn]
  have hpathLenSymm : ∀ {a b : Γ₂.V} (r : Γ₂.Path a b),
      ℓ₁.pathLength (Φ.symm.mapPath r) = ℓ₂.pathLength r := fun r ↦ by
    have hfn : ℓ₁.length ∘ Φ.symm.equivE = ℓ₂.length := funext fun d ↦ by
      dsimp only [Function.comp_apply, SerreGraphIso.symm]
      rw [← hlen (Φ.equivE.symm d), Φ.equivE.apply_symm_apply]
    rw [pathLength, pathLength, SerreGraphIso.darts_mapPath, List.map_map, hfn]
  ext L; refine ⟨?_, fun ⟨u, c, p, hcp, hL⟩ ↦ ⟨Φ.equivV u, Φ.mapPath c, Φ.mapPath p, ?_,
    (hpathLen c).trans hL⟩⟩
  · rintro ⟨u₂, c₂, p₂, hcp, rfl⟩
    have hv₀ : Φ.symm.equivV (Φ.equivV v₀) = v₀ := Φ.equivV.symm_apply_apply v₀
    have hu₂ : Φ.equivV (Φ.symm.equivV u₂) = u₂ := Φ.equivV.apply_symm_apply u₂
    let p₁ : Γ₁.Path v₀ (Φ.symm.equivV u₂) := (Φ.symm.mapPath p₂).cast hv₀ rfl
    let c₁ : Γ₁.Path (Φ.symm.equivV u₂) (Φ.symm.equivV u₂) := Φ.symm.mapPath c₂
    refine ⟨Φ.symm.equivV u₂, c₁, p₁, (Φ.mapPathGroup _).injective ?_, hpathLenSymm c₂⟩
    rw [mapPathGroup_serreConjPathEquiv, SerreGraphIso.mapPathGroup_ofPath]
    refine (serreConjPathEquiv_cast_iff hu₂ (Φ.mapPath p₁) (Φ.mapPath c₁) _).mpr ?_
    have hp : (Φ.mapPath p₁).cast rfl hu₂ = p₂ := serrePath_ext_darts (by simp [p₁])
    have hc : (Φ.mapPath c₁).cast hu₂ hu₂ = c₂ := serrePath_ext_darts (by simp [c₁])
    rwa [hp, hc]
  · rw [← mapPathGroup_serreConjPathEquiv, hcp, SerreGraphIso.mapPathGroup_ofPath]

@[simp]
theorem loopTranslationLength_one {Γ : SerreGraph.{u, v}} (ℓ : SerreMetricStructure Γ) (v₀ : Γ.V) :
    ℓ.loopTranslationLength (1 : SerreGraph.PathGroup Γ v₀) = 0 :=
  le_antisymm (csInf_le (ℓ.bddBelow_freeLoopLengths 1) ⟨v₀, .nil, .nil, by simp, by simp⟩)
    (le_csInf (ℓ.freeLoopLengths_nonempty 1) fun _ ⟨_, c, _, _, hL⟩ ↦ hL ▸ ℓ.pathLength_nonneg c)

theorem loopTranslationLength_nonneg {Γ : SerreGraph.{u, v}} (ℓ : SerreMetricStructure Γ)
    {v₀ : Γ.V} (γ : SerreGraph.PathGroup Γ v₀) : 0 ≤ ℓ.loopTranslationLength γ :=
  le_csInf (ℓ.freeLoopLengths_nonempty γ) fun _ ⟨_, c, _, _, hL⟩ ↦ hL ▸ ℓ.pathLength_nonneg c

theorem loopTranslationLength_pos {Γ : SerreGraph.{u, v}} [Finite Γ.E] (ℓ : SerreMetricStructure Γ)
    {v₀ : Γ.V} {γ : SerreGraph.PathGroup Γ v₀} (hγ : γ ≠ 1) : 0 < ℓ.loopTranslationLength γ := by
  let _ : Fintype Γ.E := Fintype.ofFinite Γ.E
  have : Nonempty Γ.E := by
    by_contra hemp; rw [not_nonempty_iff] at hemp; refine hγ (SerreGraph.PathGroup.ext ?_)
    cases htp : γ.toPath with
    | nil => exact SerreGraph.PathGroup.toPath_one.symm
    | cons _ e => exact isEmptyElim e.1
  let hne : (Finset.univ : Finset Γ.E).Nonempty := Finset.univ_nonempty
  have hδ : 0 < Finset.univ.inf' hne ℓ.length :=
    (Finset.lt_inf'_iff hne).mpr fun e _ ↦ ℓ.length_pos e
  refine lt_of_lt_of_le hδ (le_csInf (ℓ.freeLoopLengths_nonempty γ) ?_)
  rintro _ ⟨u, c, p, hcp, rfl⟩
  cases c with
  | nil =>
    rw [SerreGraph.PathGroup.ofPath_nil] at hcp
    exact False.elim (hγ ((serreConjPathEquiv p).map_eq_one_iff.mp hcp))
  | cons c' e =>
    have hle := Finset.inf'_le ℓ.length (Finset.mem_univ e.1)
    have hnn := ℓ.pathLength_nonneg c'; rw [pathLength_cons]; linarith

@[simp]
theorem loopTranslationLength_inv {Γ : SerreGraph.{u, v}} (ℓ : SerreMetricStructure Γ) {v₀ : Γ.V}
    (γ : SerreGraph.PathGroup Γ v₀) :
    ℓ.loopTranslationLength γ⁻¹ = ℓ.loopTranslationLength γ := by
  suffices h : ℓ.freeLoopLengths γ⁻¹ = ℓ.freeLoopLengths γ by simp only [loopTranslationLength, h]
  have half : ∀ β : SerreGraph.PathGroup Γ v₀, ℓ.freeLoopLengths β ⊆ ℓ.freeLoopLengths β⁻¹ := by
    rintro β _ ⟨u, c, p, hcp, rfl⟩
    exact ⟨u, c.reverse, p, by rw [MulEquiv.map_inv, hcp, SerreGraph.PathGroup.ofPath_reverse],
      ℓ.pathLength_reverse c⟩
  exact Set.Subset.antisymm (by simpa using half γ⁻¹) (half γ)

end SerreMetricStructure
end MetricIsoAndPathGroup

section OuterSpaceTheory

/-- A unit-volume marked metric graph of rank `n`. -/
structure MarkedMetricGraph (n : ℕ) where
  /-- Underlying Serre multigraph. -/
  graph : SerreGraph.{0, 0}
  /-- Finite vertex type. -/
  fintypeV : Fintype graph.V
  /-- Finite dart type. -/
  fintypeE : Fintype graph.E
  /-- Connectedness of `graph`. -/
  connected : graph.Connected
  /-- Every vertex has valence (out-degree) at least `3`. -/
  three_le_outDegree : ∀ v : graph.V, 3 ≤ graph.outDegree v
  /-- Metric edge-length structure on `graph`. -/
  metric : SerreMetricStructure graph
  /-- Unit-volume normalization `(∑ e, metric.length e) / 2 = 1`. -/
  volume_eq_one : @SerreMetricStructure.volume graph metric fintypeE = 1
  /-- Base vertex for the fundamental group marking. -/
  basepoint : graph.V
  /-- Fundamental group marking isomorphism. -/
  marking : FreeGroup (Fin n) ≃* SerreGraph.PathGroup graph basepoint

attribute [instance] MarkedMetricGraph.fintypeV MarkedMetricGraph.fintypeE

namespace MarkedMetricGraph

/-- Marked isometry equivalence between unit-volume marked metric graphs. -/
def IsomRel {n : ℕ} (G₁ G₂ : MarkedMetricGraph n) : Prop :=
  ∃ (Φ : SerreGraphIso G₁.graph G₂.graph) (p : G₂.graph.Path (Φ.equivV G₁.basepoint) G₂.basepoint),
    (∀ e : G₁.graph.E, G₂.metric.length (Φ.equivE e) = G₁.metric.length e) ∧
    ∀ w : FreeGroup (Fin n),
      serreConjPathEquiv p (Φ.mapPathGroup G₁.basepoint (G₁.marking w)) = G₂.marking w

/-- `MarkedMetricGraph.IsomRel` is an equivalence relation. -/
theorem equivalence_isomRel (n : ℕ) : Equivalence (@IsomRel n) where
  refl G := ⟨.refl G.graph, .nil, fun _ ↦ rfl, fun w ↦ by
    change serreConjPathEquiv (Quiver.Path.nil : G.graph.Path _ _) _ = _
    rw [serreConjPathEquiv_nil]
    induction G.marking w using SerreGraph.PathGroup.induction_on with | h c =>
    rw [SerreGraphIso.mapPathGroup_ofPath]
    refine congrArg SerreGraph.PathGroup.ofPath (serrePath_ext_darts ?_)
    rw [SerreGraphIso.darts_mapPath]; exact List.map_id _⟩
  symm := by
    rintro G₁ G₂ ⟨Φ, p, hlen, hmark⟩
    let heqV : Φ.symm.equivV (Φ.equivV G₁.basepoint) = G₁.basepoint :=
      Φ.equivV.symm_apply_apply G₁.basepoint
    let q : G₁.graph.Path (Φ.symm.equivV G₂.basepoint) G₁.basepoint :=
      (Φ.symm.mapPath p.reverse).cast rfl heqV
    refine ⟨Φ.symm, q, fun d ↦ ?_, fun w ↦ ?_⟩
    · simpa only [SerreGraphIso.symm, Φ.equivE.apply_symm_apply] using
        (hlen (Φ.equivE.symm d)).symm
    · rw [← hmark w]
      induction G₁.marking w using SerreGraph.PathGroup.induction_on with | h c =>
      rw [SerreGraphIso.mapPathGroup_ofPath, serreConjPathEquiv_ofPath,
        SerreGraphIso.mapPathGroup_ofPath, serreConjPathEquiv_ofPath,
        SerreGraph.PathGroup.ofPath_eq_iff_homotopic]
      let r := Φ.symm.mapPath ((p.reverse.comp (Φ.mapPath c)).comp p)
      have heq : ((q.reverse.comp r).comp q) =
          (((q.reverse.comp q).comp c).comp (q.reverse.comp q)) :=
        serrePath_ext_darts (by simp [q, r])
      change SerreGraph.Path.Homotopic G₁.graph ((q.reverse.comp r).comp q) c
      rw [heq]
      exact (((SerreGraph.Path.Homotopic.reverse_comp G₁.graph q).comp_right G₁.graph c
        |>.comp G₁.graph (SerreGraph.Path.Homotopic.reverse_comp G₁.graph q)).trans
        (by rw [Quiver.Path.nil_comp, Quiver.Path.comp_nil]; exact .refl _))
  trans := by
    rintro G₁ G₂ G₃ ⟨Φ₁₂, p₁₂, hl₁₂, hm₁₂⟩ ⟨Φ₂₃, p₂₃, hl₂₃, hm₂₃⟩
    let p₁₂' : G₃.graph.Path ((Φ₁₂.trans Φ₂₃).equivV G₁.basepoint) (Φ₂₃.equivV G₂.basepoint) :=
      Φ₂₃.mapPath p₁₂
    refine ⟨Φ₁₂.trans Φ₂₃, p₁₂'.comp p₂₃,
      fun e ↦ (hl₂₃ (Φ₁₂.equivE e)).trans (hl₁₂ e), fun w ↦ ?_⟩
    rw [serreConjPathEquiv_comp, ← hm₂₃ w, ← hm₁₂ w, mapPathGroup_serreConjPathEquiv]
    exact congrArg (serreConjPathEquiv p₂₃ ∘ serreConjPathEquiv p₁₂')
      (Φ₁₂.trans_mapPathGroup Φ₂₃ G₁.basepoint (G₁.marking w))

/-- Setoid of marked isometries on `MarkedMetricGraph n`. -/
def isomSetoid (n : ℕ) : Setoid (MarkedMetricGraph n) := ⟨IsomRel, equivalence_isomRel n⟩

/-- Precompose the marking of `G` with `ψ : MulAut (FreeGroup (Fin n))`. -/
noncomputable def precomposeAut {n : ℕ} (G : MarkedMetricGraph n)
    (ψ : MulAut (FreeGroup (Fin n))) : MarkedMetricGraph n :=
  { G with marking := ψ.trans G.marking }

end MarkedMetricGraph

/-- **Culler–Vogtmann Outer Space $\mathcal{CV}_n$**. -/
abbrev OuterSpace (n : ℕ) : Type 1 := Quotient (MarkedMetricGraph.isomSetoid n)

namespace OuterSpace

/-- Quotient projection onto `FreeGroup.OuterSpace n`. -/
abbrev mk {n : ℕ} (G : MarkedMetricGraph n) : OuterSpace n :=
  Quotient.mk (MarkedMetricGraph.isomSetoid n) G

/-- Canonical right action of `MulAut.OutAut (FreeGroup (Fin n))` on `FreeGroup.OuterSpace n`. -/
noncomputable instance instMulActionMulOppositeOutAut (n : ℕ) :
    MulAction (MulAut.OutAut (FreeGroup (Fin n)))ᵐᵒᵖ (OuterSpace n) where
  smul φ X := Quotient.liftOn₂ X φ.unop
    (fun (G : MarkedMetricGraph n) (ψ : MulAut (FreeGroup (Fin n))) ↦ mk (G.precomposeAut ψ))
    fun G₁ ψ₁ G₂ ψ₂ hG hψ ↦ Quotient.sound <| by
      obtain ⟨Φ, p, hlen, hmark⟩ := hG
      obtain ⟨u, hu⟩ := MulAut.outAutMk_eq_iff.mp (Quotient.sound hψ)
      let α := G₂.marking u
      refine ⟨Φ, p.comp α.toPath.reverse, hlen, fun w ↦ ?_⟩
      change serreConjPathEquiv (p.comp α.toPath.reverse)
        (Φ.mapPathGroup G₁.basepoint (G₁.marking (ψ₁ w))) = G₂.marking (ψ₂ w)
      rw [serreConjPathEquiv_comp, hmark (ψ₁ w), hu w,
        MulEquiv.map_mul, MulEquiv.map_mul, MulEquiv.map_inv]
      set β := G₂.marking (ψ₁ w)
      change serreConjPathEquiv α.toPath.reverse β = α * β * α⁻¹
      conv_lhs => rw [← SerreGraph.PathGroup.ofPath_toPath β]
      conv_rhs => rw [← SerreGraph.PathGroup.ofPath_toPath α,
        ← SerreGraph.PathGroup.ofPath_toPath β]
      rw [← SerreGraph.PathGroup.ofPath_reverse,
        ← SerreGraph.PathGroup.ofPath_comp,
        ← SerreGraph.PathGroup.ofPath_comp,
        serreConjPathEquiv_ofPath, Quiver.Path.reverse_reverse]
  one_smul X := Quotient.inductionOn X fun G ↦ congrArg mk (by cases G; rfl)
  mul_smul φ₁ φ₂ X := by
    induction X using Quotient.inductionOn with | h G =>
    rcases φ₁ with ⟨φ₁⟩; rcases φ₂ with ⟨φ₂⟩
    rcases QuotientGroup.mk_surjective φ₁ with ⟨ψ₁, rfl⟩
    rcases QuotientGroup.mk_surjective φ₂ with ⟨ψ₂, rfl⟩
    exact congrArg mk (by cases G; rfl)

@[simp, grind =]
theorem op_mk_smul_mk {n : ℕ} (ψ : MulAut (FreeGroup (Fin n))) (G : MarkedMetricGraph n) :
    MulOpposite.op (QuotientGroup.mk ψ : MulAut.OutAut (FreeGroup (Fin n))) • mk G =
      mk (G.precomposeAut ψ) := rfl

/-- **Hyperbolic Translation Length $\ell_X([w])$ on Outer Space**. -/
noncomputable def translationLength {n : ℕ} (X : OuterSpace n)
    (c : ConjClasses (FreeGroup (Fin n))) : ℝ :=
  Quotient.liftOn₂ X c
    (fun (G : MarkedMetricGraph n) (w : FreeGroup (Fin n)) ↦
      G.metric.loopTranslationLength (G.marking w))
    fun G₁ w₁ G₂ w₂ hG hw ↦ by
      obtain ⟨Φ, p, hlen, hmark⟩ := hG
      obtain ⟨g, hg⟩ : IsConj w₁ w₂ := ConjClasses.mk_eq_mk_iff_isConj.mp (Quotient.sound hw)
      have hw₂ : w₂ = (g : FreeGroup (Fin n)) * w₁ * (g : FreeGroup (Fin n))⁻¹ :=
        eq_mul_inv_of_mul_eq hg.eq.symm
      subst hw₂
      simp only [SerreMetricStructure.loopTranslationLength]
      rw [MulEquiv.map_mul, MulEquiv.map_mul, MulEquiv.map_inv,
        G₂.metric.freeLoopLengths_conj (G₂.marking (g : FreeGroup (Fin n))),
        ← hmark w₁, G₂.metric.freeLoopLengths_serreConjPathEquiv,
        G₁.metric.freeLoopLengths_iso G₂.metric Φ hlen]

@[simp, grind =]
theorem translationLength_mk {n : ℕ} (G : MarkedMetricGraph n) (w : FreeGroup (Fin n)) :
    translationLength (mk G) (ConjClasses.mk w) = G.metric.loopTranslationLength (G.marking w) :=
  rfl

/-- Hyperbolic translation length is nonnegative. -/
theorem translationLength_nonneg {n : ℕ} (X : OuterSpace n)
    (c : ConjClasses (FreeGroup (Fin n))) : 0 ≤ translationLength X c := by
  induction X using Quotient.inductionOn with | h G =>
  obtain ⟨w, rfl⟩ := ConjClasses.mk_surjective c
  exact G.metric.loopTranslationLength_nonneg (G.marking w)

/-- The trivial conjugacy class `1` has translation length `0`. -/
@[simp]
theorem translationLength_one {n : ℕ} (X : OuterSpace n) : translationLength X 1 = 0 := by
  induction X using Quotient.inductionOn with | h G =>
  change G.metric.loopTranslationLength (G.marking 1) = 0
  rw [MulEquiv.map_one, G.metric.loopTranslationLength_one]

/-- Every nontrivial conjugacy class `c ≠ 1` has strictly positive translation length. -/
theorem translationLength_pos {n : ℕ} (X : OuterSpace n)
    {c : ConjClasses (FreeGroup (Fin n))} (hc : c ≠ 1) : 0 < translationLength X c := by
  induction X using Quotient.inductionOn with | h G =>
  obtain ⟨w, rfl⟩ := ConjClasses.mk_surjective c
  exact G.metric.loopTranslationLength_pos (G.marking.map_eq_one_iff.not.mpr fun h ↦ hc (h ▸ rfl))

/-- Inversion symmetry: `translationLength X [w⁻¹] = translationLength X [w]`. -/
@[simp]
theorem translationLength_mk_inv {n : ℕ} (X : OuterSpace n) (w : FreeGroup (Fin n)) :
    translationLength X (ConjClasses.mk w⁻¹) = translationLength X (ConjClasses.mk w) := by
  induction X using Quotient.inductionOn with | h G =>
  rw [translationLength_mk, MulEquiv.map_inv, G.metric.loopTranslationLength_inv,
    translationLength_mk]

/-- **`Out(F_n)`-Equivariance of Hyperbolic Translation Length**. -/
@[simp]
theorem translationLength_smul {n : ℕ} (φ : MulAut.OutAut (FreeGroup (Fin n)))
    (X : OuterSpace n) (c : ConjClasses (FreeGroup (Fin n))) :
    translationLength (MulOpposite.op φ • X) c = translationLength X (φ • c) := by
  induction X using Quotient.inductionOn with | h G =>
  rcases QuotientGroup.mk_surjective φ with ⟨ψ, rfl⟩
  obtain ⟨w, rfl⟩ := ConjClasses.mk_surjective c
  rfl

end OuterSpace

namespace MarkedMetricGraph

/-- Canonical marking `FreeGroup (Fin n) ≃* PathGroup (rose (Fin n)) u₀`. -/
noncomputable def roseMarkingEquiv (n : ℕ) (u₀ : (SerreGraph.rose (Fin n)).V) :
    FreeGroup (Fin n) ≃* SerreGraph.PathGroup (SerreGraph.rose (Fin n)) u₀ :=
  let eqIdx : Fin n ≃ ↥({e : (SerreGraph.rose (Fin n)).E | e.2 = true} \
      (SerreGraph.roseTree (Fin n)).darts) :=
    { toFun := fun i ↦ ⟨(i, true), rfl, by
        rw [SerreGraph.roseTree_darts]; exact Set.notMem_empty _⟩
      invFun := fun e ↦ e.1.1
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨⟨_, _⟩, hb, _⟩ ↦ Subtype.ext (Prod.ext rfl hb.symm) }
  (FreeGroup.freeGroupCongr eqIdx).trans
    ((SerreGraph.roseTree (Fin n)).pathGroupEquivFreeGroup u₀
      (SerreGraph.rose_isOrientation (Fin n))).symm

/-- Open $(n - 1)$-simplex family of unit-volume marked metric structures on the $n$-petal rose. -/
noncomputable def rose {n : ℕ} (hn : 2 ≤ n) (w : Fin n → ℝ) (hpos : ∀ i, 0 < w i)
    (hsum : ∑ i : Fin n, w i = 1) : MarkedMetricGraph n :=
  let u₀ : (SerreGraph.rose (Fin n)).V := PUnit.unit
  { graph := SerreGraph.rose (Fin n)
    fintypeV := inferInstanceAs (Fintype PUnit)
    fintypeE := inferInstanceAs (Fintype (Fin n × Bool))
    connected := SerreGraph.rose_connected (Fin n)
    three_le_outDegree := fun u ↦ by
      have hcard : (SerreGraph.rose (Fin n)).outDegree u = 2 * n := by
        rw [SerreGraph.outDegree_def]
        have huniv : {e : (SerreGraph.rose (Fin n)).E |
            (SerreGraph.rose (Fin n)).src e = u} = Set.univ :=
          Set.eq_univ_of_forall fun _ ↦ Subsingleton.elim _ _
        rw [huniv, Set.ncard_univ]
        change Nat.card (Fin n × Bool) = 2 * n
        rw [Nat.card_prod, Nat.card_eq_fintype_card, Fintype.card_fin, Nat.card_eq_fintype_card,
          Fintype.card_bool, mul_comm]
      omega
    metric := ⟨fun e ↦ w e.1, fun e ↦ hpos e.1, fun _ ↦ rfl⟩
    volume_eq_one := by
      change (∑ e : Fin n × Bool, w e.1) / 2 = 1; rw [Fintype.sum_prod_type]
      have hb : ∀ i : Fin n, ∑ _ : Bool, w i = 2 * w i := fun i ↦ by rw [Fintype.sum_bool]; ring
      simp_rw [hb, ← Finset.mul_sum, hsum]; norm_num
    basepoint := u₀
    marking := roseMarkingEquiv n u₀ }

/-- Uniform-edge-length $n$-petal rose (`w i = (n : ℝ)⁻¹`) for `2 ≤ n`. -/
noncomputable def roseUniform {n : ℕ} (hn : 2 ≤ n) : MarkedMetricGraph n :=
  rose hn (fun _ ↦ (n : ℝ)⁻¹) (fun _ ↦ inv_pos.mpr (by exact_mod_cast (by omega : 0 < n)))
    (by simp [show (n : ℝ) ≠ 0 by exact_mod_cast (by omega : n ≠ 0)])

end MarkedMetricGraph

/-- Culler–Vogtmann Outer space `FreeGroup.OuterSpace n` is nonempty for every `2 ≤ n`. -/
theorem OuterSpace.nonempty {n : ℕ} (hn : 2 ≤ n) : Nonempty (OuterSpace n) :=
  ⟨OuterSpace.mk (MarkedMetricGraph.roseUniform hn)⟩

end OuterSpaceTheory

/-! ### 3. The $(3n - 4)$ Cell Dimension Bound and Explicit Connected $3$-Regular Witnesses -/

section DimensionBoundAndTrivalent

/-- Handshaking sum of out-degrees equals the number of oriented darts. -/
theorem sum_outDegree_eq_card_E (Γ : SerreGraph.{u, v}) [Fintype Γ.V] [Fintype Γ.E] :
    ∑ v : Γ.V, Γ.outDegree v = Fintype.card Γ.E := by
  classical
  simp_rw [Γ.outDegree_eq_card_filter]
  exact (Finset.card_eq_sum_card_fiberwise (f := Γ.src) (s := Finset.univ)
    (t := Finset.univ) fun _ _ ↦ Finset.mem_univ _).symm

/-- Every finite-dart Serre graph satisfies `Nat.card Γ.E = 2 * Nat.card Γ.GeomEdge`. -/
theorem natCard_E_eq_two_mul_natCard_geomEdge (Γ : SerreGraph.{u, v}) [Finite Γ.E] :
    Nat.card Γ.E = 2 * Nat.card Γ.GeomEdge := by
  classical
  have : Finite Γ.GeomEdge := Finite.of_surjective _ Γ.toGeomEdge_surjective
  obtain ⟨O, hO⟩ := Γ.exists_isOrientation
  have eqv : Γ.E ≃ Γ.GeomEdge ⊕ Γ.GeomEdge :=
    (Equiv.Set.sumCompl O).symm.trans (Equiv.sumCongr hO.geomEdgeEquiv
      (hO.revEquivCompl.symm.trans hO.geomEdgeEquiv))
  rw [Nat.card_congr eqv, Nat.card_sum, two_mul]

/-- **Culler–Vogtmann $(3n - 4)$ Cell Dimension Bound**. -/
theorem card_le_of_eulerRank_of_three_le_outDegree (Γ : SerreGraph.{u, v}) [Finite Γ.V]
    [Finite Γ.E] {n : ℕ} (hn : 2 ≤ n) (hrank : Nat.card Γ.GeomEdge + 1 = Nat.card Γ.V + n)
    (hdeg : ∀ v : Γ.V, 3 ≤ Γ.outDegree v) :
    Nat.card Γ.V ≤ 2 * n - 2 ∧ Nat.card Γ.GeomEdge ≤ 3 * n - 3 ∧
      Nat.card Γ.GeomEdge - 1 ≤ 3 * n - 4 := by
  let _ : Fintype Γ.V := Fintype.ofFinite Γ.V
  let _ : Fintype Γ.E := Fintype.ofFinite Γ.E
  have hsum : 3 * Nat.card Γ.V ≤ Nat.card Γ.E := by
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    calc 3 * Fintype.card Γ.V = ∑ _ : Γ.V, 3 := by simp [mul_comm]
      _ ≤ ∑ v : Γ.V, Γ.outDegree v := Finset.sum_le_sum fun v _ ↦ hdeg v
      _ = Fintype.card Γ.E := sum_outDegree_eq_card_E Γ
  have hE := natCard_E_eq_two_mul_natCard_geomEdge Γ
  omega

/-- Explicit connected $3$-regular Serre graph of Euler rank `n ≥ 2` on `2 * n - 2` vertices
(`Fin (n - 1) × Bool`) and `3 * n - 3` geometric edges. -/
def trivalentRankGraph (n : ℕ) (hn : 2 ≤ n) : SerreGraph.{0, 0} where
  V := Fin (n - 1) × Bool
  E := (Fin (n - 1) × Bool) × Fin 3
  src := Prod.fst
  rev := fun ⟨⟨k, b⟩, j⟩ ↦
    if j = 0 then ((k, !b), 0)
    else if j = 1 then
      if b then ((⟨(k.1 + 1) % (n - 1), Nat.mod_lt _ (by omega)⟩, false), 2) else ((k, true), 2)
    else
      if b then ((k, false), 1)
      else ((⟨(k.1 + (n - 2)) % (n - 1), Nat.mod_lt _ (by omega)⟩, true), 1)
  rev_rev := by
    rintro ⟨⟨⟨m, hm⟩, (_ | _)⟩, ⟨j, hj⟩⟩ <;> interval_cases j
    · simp
    · simp
    · suffices (m + (n - 2) + 1) % (n - 1) = m by simpa
      have hsub : m + (n - 2) + 1 = m + (n - 1) := by omega
      rw [hsub, Nat.add_mod_right, Nat.mod_eq_of_lt hm]
    · simp
    · suffices (m + 1 + (n - 2)) % (n - 1) = m by simpa
      have hsub : m + 1 + (n - 2) = m + (n - 1) := by omega
      rw [hsub, Nat.add_mod_right, Nat.mod_eq_of_lt hm]
    · simp
  rev_ne := by rintro ⟨⟨k, (_ | _)⟩, ⟨j, hj⟩⟩ h <;> interval_cases j <;> simp at h

/-- `trivalentRankGraph n hn` is `3`-regular (`IsRegularOfDegree 3`). -/
theorem isRegularOfDegree_trivalentRankGraph {n : ℕ} (hn : 2 ≤ n) :
    (trivalentRankGraph n hn).IsRegularOfDegree 3 := by
  let Γ := trivalentRankGraph n hn
  rw [Γ.isRegularOfDegree_iff]
  refine ⟨inferInstanceAs (Finite ((Fin (n - 1) × Bool) × Fin 3)), fun u ↦ ?_⟩
  rw [SerreGraph.outDegree_def]
  let f : Fin 3 → Γ.E := fun j ↦ (u, j)
  have hf : Function.Injective f := fun _ _ h ↦ (Prod.mk.inj h).2
  have heq : {e : Γ.E | Γ.src e = u} = f '' Set.univ := by
    ext ⟨v, j⟩
    exact ⟨fun hv ↦ ⟨j, Set.mem_univ _, Prod.ext (hv : v = u).symm rfl⟩,
      fun ⟨_, _, hj⟩ ↦ by cases hj; rfl⟩
  rw [heq, Set.ncard_image_of_injective _ hf, Set.ncard_univ, Nat.card_eq_fintype_card,
    Fintype.card_fin]

/-- `trivalentRankGraph n hn` is connected. -/
theorem connected_trivalentRankGraph {n : ℕ} (hn : 2 ≤ n) :
    (trivalentRankGraph n hn).Connected := by
  let Γ := trivalentRankGraph n hn
  let v₀ : Γ.V := (⟨0, by omega⟩, false)
  refine (Γ.connected_iff).mpr ⟨⟨v₀⟩, Γ.preconnected_of_forall_nonempty_path v₀ ?_⟩
  have hfalse : ∀ (m : ℕ) (hm : m < n - 1), Nonempty (Γ.Path v₀ (⟨m, hm⟩, false)) := by
    intro m; induction m with
    | zero => intro hm; exact ⟨.nil⟩
    | succ m ih =>
      intro hm
      obtain ⟨p⟩ := ih (Nat.lt_of_succ_lt hm)
      let km : Fin (n - 1) := ⟨m, Nat.lt_of_succ_lt hm⟩
      let e₁ : @Quiver.Hom Γ.V Γ.toQuiver (km, false) (km, true) := ⟨((km, false), 0), rfl, rfl⟩
      let e₂ : @Quiver.Hom Γ.V Γ.toQuiver (km, true) (⟨m + 1, hm⟩, false) :=
        ⟨((km, true), 1), rfl, Prod.ext (Fin.ext (Nat.mod_eq_of_lt hm)) rfl⟩
      exact ⟨(p.cons e₁).cons e₂⟩
  rintro ⟨⟨m, hm⟩, (_ | _)⟩
  · exact hfalse m hm
  · obtain ⟨q⟩ := hfalse m hm
    exact ⟨q.cons ⟨(((⟨m, hm⟩ : Fin (n - 1)), false), 0), rfl, rfl⟩⟩

/-- Exact vertex, geometric-edge, Euler-rank, and $(3n - 4)$ simplex-dimension counts on
`trivalentRankGraph n hn`. -/
theorem card_trivalentRankGraph {n : ℕ} (hn : 2 ≤ n) :
    Nat.card (trivalentRankGraph n hn).V = 2 * n - 2 ∧
      Nat.card (trivalentRankGraph n hn).GeomEdge = 3 * n - 3 ∧
      Nat.card (trivalentRankGraph n hn).GeomEdge + 1 =
        Nat.card (trivalentRankGraph n hn).V + n ∧
      Nat.card (trivalentRankGraph n hn).GeomEdge - 1 = 3 * n - 4 := by
  have : Finite (trivalentRankGraph n hn).E :=
    inferInstanceAs (Finite ((Fin (n - 1) × Bool) × Fin 3))
  have hV : Nat.card (trivalentRankGraph n hn).V = 2 * (n - 1) := by
    change Nat.card (Fin (n - 1) × Bool) = 2 * (n - 1)
    rw [Nat.card_prod, Nat.card_eq_fintype_card, Fintype.card_fin, Nat.card_eq_fintype_card,
      Fintype.card_bool, mul_comm]
  have hE : Nat.card (trivalentRankGraph n hn).E = 6 * (n - 1) := by
    change Nat.card ((Fin (n - 1) × Bool) × Fin 3) = 6 * (n - 1)
    rw [Nat.card_prod, Nat.card_prod, Nat.card_eq_fintype_card, Fintype.card_fin,
      Nat.card_eq_fintype_card, Fintype.card_bool, Nat.card_eq_fintype_card, Fintype.card_fin]
    omega
  have hGE := natCard_E_eq_two_mul_natCard_geomEdge (trivalentRankGraph n hn)
  omega

/-- Every unit-volume marked metric graph `G : FreeGroup.MarkedMetricGraph n` (`2 ≤ n`) satisfies
`Nat.card G.graph.V ≤ 2 * n - 2`, `Nat.card G.graph.GeomEdge ≤ 3 * n - 3`, and
`Nat.card G.graph.GeomEdge - 1 ≤ 3 * n - 4`. -/
theorem MarkedMetricGraph.card_bounds {n : ℕ} (hn : 2 ≤ n) (G : MarkedMetricGraph n) :
    Nat.card G.graph.V ≤ 2 * n - 2 ∧ Nat.card G.graph.GeomEdge ≤ 3 * n - 3 ∧
      Nat.card G.graph.GeomEdge - 1 ≤ 3 * n - 4 := by
  refine card_le_of_eulerRank_of_three_le_outDegree G.graph hn ?_ G.three_le_outDegree
  obtain ⟨T⟩ := G.graph.exists_spanningTree G.connected
  let 𝔸 := GraphOfGroups.trivial G.graph
  let e := G.marking.trans (T.pathGroupEquivTreePresentation G.basepoint 𝔸)
  have : IsMulTorsionFree (⊤ : Subgroup (GraphOfGroups.π₁Tree 𝔸 T.darts)) := by
    let eqTop := Subgroup.topEquiv.trans e.symm
    exact IsMulTorsionFree.of_not_isOfFinOrder fun x hx hfin ↦
      hx (eqTop.injective ((eqTop.toMonoidHom.isOfFinOrder hfin).eq_one'.trans
        (MulEquiv.map_one eqTop).symm))
  obtain ⟨-, -, hχ⟩ := GraphOfGroups.π₁Tree.one_sub_rank_eq_index_mul_eulerChar T 𝔸 ⊤
  have : Group.FG (FreeGroup (Fin n)) :=
    (FreeGroupBasis.ofFreeGroup (Fin n)).fg_iff_finite.mpr inferInstance
  have hrk : Group.rank (⊤ : Subgroup (GraphOfGroups.π₁Tree 𝔸 T.darts)) = n := by
    rw [Group.rank_congr (Subgroup.topEquiv.trans e.symm),
      (FreeGroupBasis.ofFreeGroup (Fin n)).rank_eq_nat_card, Nat.card_eq_fintype_card,
      Fintype.card_fin]
  have hχ_eval : 𝔸.eulerChar = (Nat.card G.graph.V : ℚ) - (Nat.card G.graph.GeomEdge : ℚ) := by
    have : Finite G.graph.GeomEdge := Finite.of_surjective _ G.graph.toGeomEdge_surjective
    let _ : Fintype G.graph.GeomEdge := Fintype.ofFinite _
    rw [GraphOfGroups.eulerChar_def, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype]
    simp [𝔸, Nat.card_eq_fintype_card]
  rw [hrk, Subgroup.index_top, Nat.cast_one, one_mul, hχ_eval] at hχ
  have hlin : (Nat.card G.graph.GeomEdge : ℚ) + 1 = (Nat.card G.graph.V : ℚ) + (n : ℚ) := by
    linarith
  exact_mod_cast hlin

end DimensionBoundAndTrivalent
end FreeGroup

end
