module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Combinatorics.Quiver.Covering
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.Multiset.Bind
public import Mathlib.Order.Setoid.Basic

import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Module.Defs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.Quiver.Cast
import Mathlib.Data.Finset.BooleanAlgebra
import Mathlib.Data.Multiset.Replicate
import Mathlib.Tactic.FinCases

/-!
# Discrete Quiver Fibrations, Incoming Path Trees, Quotient Quivers, and Color Refinement

This module develops discrete in-fibrations (`Prefunctor.IsInFibration`), incoming path trees
(`Quiver.PathCostar`), balanced colorings (`Quiver.IsBalancedColoring`), representative-normalized
quotient quivers (`Quiver.BalancedQuotient`), colored quiver fibrations
(`Prefunctor.IsColoredInFibration`), and finite color refinement (`Quiver.colorRefine`) on
arbitrary and finite quivers.

## Main declarations

* `Prefunctor.IsInFibration`, `Prefunctor.IsOutFibration`, `Prefunctor.IsFibrationSymmetry`:
  discrete in-fibrations (`costar` bijectivity), out-fibrations (`star` bijectivity), and
  surjective minimal discrete in-fibrations.
* `Prefunctor.IsInFibration.costarEquiv`, `Prefunctor.IsInFibration.existsUnique_lift`,
  `Prefunctor.IsInFibration.map_injective`: local incoming-star equivalence, unique incoming arrow
  lifting, and hom-set faithfulness.
* `Quiver.PathCostar`, `Prefunctor.pathCostar`, `Prefunctor.pathCostar_injective`,
  `Prefunctor.pathCostar_surjective`, `Prefunctor.IsInFibration.pathCostarEquiv`,
  `Prefunctor.IsInFibration.pathCostarEquivOfObjEq`: universal incoming path trees and unique
  incoming path lifting along fibres.
* `Quiver.inColorCount`, `Quiver.inColorMultiset`, `Quiver.IsBalancedColoring`,
  `Prefunctor.IsInFibration.isBalancedColoring`: incoming color multiplicities and the balanced
  (in-equitable) partition property of discrete in-fibrations.
* `Quiver.BalancedQuotient`, `Quiver.BalancedQuotient.proj`,
  `Quiver.BalancedQuotient.proj_surjective`, `Quiver.BalancedQuotient.proj_isInFibration`,
  `Quiver.BalancedQuotient.card_hom_proj`, `Quiver.BalancedQuotient.card_end_proj`:
  representative-normalized quotient quivers, their canonical discrete in-fibration projections,
  and arrow/self-loop multiplicities.
* `Prefunctor.IsColoredInFibration`, `Quiver.canonicalCode`, `Quiver.refinePartitionStep`,
  `Quiver.colorRefine`, `Quiver.isBalancedColoring_colorRefine`,
  `Quiver.colorRefine_eq_iff_exists_isColoredInFibration`,
  `Prefunctor.IsColoredInFibration.colorRefine_obj_eq_self`, `Quiver.fibrationColor`,
  `Prefunctor.IsInFibration.fibrationColor_obj_eq_self`, `Quiver.fibrationQuotient`,
  `Quiver.fibrationQuotientProj`, `Quiver.fibrationQuotientProj_isFibrationSymmetry`: finite color
  refinement, termination in at most `|U|^2` steps, and coarsest-balanced universality.
-/

@[expose] public section

open Function Quiver
open scoped Finset

/-! ### 1. Discrete In-Fibrations and Out-Fibrations -/

section DiscreteFibrations

universe u₁ v₁ u₂ v₂ u₃ v₃

variable {U : Type u₁} [Quiver.{v₁} U] {V : Type u₂} [Quiver.{v₂} V]
  {W : Type u₃} [Quiver.{v₃} W]

/-- A prefunctor `φ : U ⥤q V` is a **discrete in-fibration** if for every vertex `v : U`,
the induced map `φ.costar v : Quiver.Costar v → Quiver.Costar (φ.obj v)` on incoming arrows
is bijective (every arrow into `φ.obj v` lifts uniquely to an arrow into `v`). -/
def Prefunctor.IsInFibration (φ : U ⥤q V) : Prop :=
  ∀ v : U, Bijective (φ.costar v)

/-- Definitional unfolding of `Prefunctor.IsInFibration`. -/
lemma Prefunctor.isInFibration_def (φ : U ⥤q V) :
    φ.IsInFibration ↔ ∀ v : U, Bijective (φ.costar v) := Iff.rfl

/-- Characterization of `Prefunctor.IsInFibration`. -/
theorem Prefunctor.isInFibration_iff (φ : U ⥤q V) :
    φ.IsInFibration ↔ ∀ v : U, Bijective (φ.costar v) := Iff.rfl

/-- A prefunctor `φ : U ⥤q V` is a **discrete out-fibration** (opfibration) if for every vertex
`u : U`, the induced map `φ.star u : Quiver.Star u → Quiver.Star (φ.obj u)` on outgoing arrows
is bijective. -/
def Prefunctor.IsOutFibration (φ : U ⥤q V) : Prop :=
  ∀ u : U, Bijective (φ.star u)

/-- Definitional unfolding of `Prefunctor.IsOutFibration`. -/
lemma Prefunctor.isOutFibration_def (φ : U ⥤q V) :
    φ.IsOutFibration ↔ ∀ u : U, Bijective (φ.star u) := Iff.rfl

/-- Characterization of `Prefunctor.IsOutFibration`. -/
theorem Prefunctor.isOutFibration_iff (φ : U ⥤q V) :
    φ.IsOutFibration ↔ ∀ u : U, Bijective (φ.star u) := Iff.rfl

/-- Every covering of quivers is a discrete in-fibration. -/
theorem Prefunctor.IsCovering.isInFibration {φ : U ⥤q V} (hφ : φ.IsCovering) :
    φ.IsInFibration :=
  hφ.costar_bijective

/-- Every covering of quivers is a discrete out-fibration. -/
theorem Prefunctor.IsCovering.isOutFibration {φ : U ⥤q V} (hφ : φ.IsCovering) :
    φ.IsOutFibration :=
  hφ.star_bijective

/-- A prefunctor is a covering of quivers if and only if it is both a discrete out-fibration
and a discrete in-fibration. -/
theorem Prefunctor.isCovering_iff_isOutFibration_and_isInFibration (φ : U ⥤q V) :
    φ.IsCovering ↔ φ.IsOutFibration ∧ φ.IsInFibration :=
  ⟨fun h ↦ ⟨h.star_bijective, h.costar_bijective⟩, fun ⟨h₁, h₂⟩ ↦ ⟨h₁, h₂⟩⟩

/-- The identity prefunctor is a discrete in-fibration. -/
@[simp]
theorem Prefunctor.IsInFibration.id (U : Type u₁) [Quiver.{v₁} U] :
    (Prefunctor.id U).IsInFibration :=
  fun _ ↦ bijective_id

/-- The composition of two discrete in-fibrations is a discrete in-fibration. -/
theorem Prefunctor.IsInFibration.comp {φ : U ⥤q V} {ψ : V ⥤q W}
    (hφ : φ.IsInFibration) (hψ : ψ.IsInFibration) : (φ ⋙q ψ).IsInFibration :=
  fun v ↦ (hψ (φ.obj v)).comp (hφ v)

/-- If `φ ⋙q ψ` and `ψ` are discrete in-fibrations, then so is `φ`. -/
theorem Prefunctor.IsInFibration.of_comp_right {φ : U ⥤q V} {ψ : V ⥤q W}
    (hψ : ψ.IsInFibration) (hφψ : (φ ⋙q ψ).IsInFibration) : φ.IsInFibration :=
  fun v ↦ (Bijective.of_comp_iff' (hψ (φ.obj v)) _).mp (hφψ v)

/-- If `φ ⋙q ψ` and `φ` are discrete in-fibrations and `φ.obj` is surjective, then `ψ` is a
discrete in-fibration. -/
theorem Prefunctor.IsInFibration.of_comp_left {φ : U ⥤q V} {ψ : V ⥤q W}
    (hφ : φ.IsInFibration) (hφψ : (φ ⋙q ψ).IsInFibration) (hsur : Surjective φ.obj) :
    ψ.IsInFibration := by
  intro b
  obtain ⟨v, rfl⟩ := hsur b
  exact (Bijective.of_comp_iff _ (hφ v)).mp (hφψ v)

/-- The identity prefunctor is a discrete out-fibration. -/
@[simp]
theorem Prefunctor.IsOutFibration.id (U : Type u₁) [Quiver.{v₁} U] :
    (Prefunctor.id U).IsOutFibration :=
  fun _ ↦ bijective_id

/-- The composition of two discrete out-fibrations is a discrete out-fibration. -/
theorem Prefunctor.IsOutFibration.comp {φ : U ⥤q V} {ψ : V ⥤q W}
    (hφ : φ.IsOutFibration) (hψ : ψ.IsOutFibration) : (φ ⋙q ψ).IsOutFibration :=
  fun u ↦ (hψ (φ.obj u)).comp (hφ u)

/-- A discrete in-fibration `φ` is injective on every hom-set `u ⟶ v`. -/
theorem Prefunctor.IsInFibration.map_injective {φ : U ⥤q V} (hφ : φ.IsInFibration)
    {u v : U} : Injective (fun e : u ⟶ v ↦ φ.map e) := by
  intro e₁ e₂ he
  have hcostar : φ.costar v (Quiver.Costar.mk e₁) = φ.costar v (Quiver.Costar.mk e₂) := by
    simp [he]
  simpa using (hφ v).1 hcostar

/-- Bundled equivalence `Quiver.Costar v ≃ Quiver.Costar (φ.obj v)` induced by a discrete
in-fibration `φ` at vertex `v`. -/
noncomputable def Prefunctor.IsInFibration.costarEquiv {φ : U ⥤q V} (hφ : φ.IsInFibration)
    (v : U) : Quiver.Costar v ≃ Quiver.Costar (φ.obj v) :=
  Equiv.ofBijective (φ.costar v) (hφ v)

@[simp]
theorem Prefunctor.IsInFibration.costarEquiv_apply {φ : U ⥤q V} (hφ : φ.IsInFibration)
    (v : U) (p : Quiver.Costar v) : hφ.costarEquiv v p = φ.costar v p :=
  rfl

@[simp]
theorem Prefunctor.IsInFibration.costarEquiv_symm_apply {φ : U ⥤q V} (hφ : φ.IsInFibration)
    (v : U) (q : Quiver.Costar (φ.obj v)) :
    φ.costar v ((hφ.costarEquiv v).symm q) = q :=
  (hφ.costarEquiv v).apply_symm_apply q

/-- **Unique incoming arrow lifting**: for any discrete in-fibration `φ : U ⥤q V`, vertex `v : U`,
and arrow `a : b ⟶ φ.obj v` in `V`, there exists a unique incoming arrow `p : Quiver.Costar v`
such that `φ.costar v p = Quiver.Costar.mk a`. -/
theorem Prefunctor.IsInFibration.existsUnique_lift {φ : U ⥤q V} (hφ : φ.IsInFibration)
    (v : U) {b : V} (a : b ⟶ φ.obj v) :
    ∃! p : Quiver.Costar v, φ.costar v p = Quiver.Costar.mk a :=
  (hφ v).existsUnique (Quiver.Costar.mk a)

private theorem costar_cast_fst {V : Type u₂} [Quiver.{v₂} V] {b₁ b₂ : V}
    (hb : b₁ = b₂) (q : Quiver.Costar b₁) :
    (Equiv.cast (congrArg Quiver.Costar hb) q).1 = q.1 := by
  subst hb
  rfl

/-- When two vertices `u, v : U` lie in the same fibre (`φ.obj u = φ.obj v`) of a discrete
in-fibration `φ`, their incoming arrow stars `Quiver.Costar u` and `Quiver.Costar v` are
canonically equivalent over `V`. -/
noncomputable def Prefunctor.IsInFibration.costarEquivOfObjEq {φ : U ⥤q V} (hφ : φ.IsInFibration)
    {u v : U} (huv : φ.obj u = φ.obj v) : Quiver.Costar u ≃ Quiver.Costar v :=
  (hφ.costarEquiv u).trans ((Equiv.cast (congrArg Quiver.Costar huv)).trans (hφ.costarEquiv v).symm)

@[simp]
theorem Prefunctor.IsInFibration.obj_fst_costarEquivOfObjEq {φ : U ⥤q V}
    (hφ : φ.IsInFibration) {u v : U} (huv : φ.obj u = φ.obj v) (p : Quiver.Costar u) :
    φ.obj (hφ.costarEquivOfObjEq huv p).1 = φ.obj p.1 := by
  have h1 : φ.costar v (hφ.costarEquivOfObjEq huv p) =
      Equiv.cast (congrArg Quiver.Costar huv) (φ.costar u p) := by
    simp [costarEquivOfObjEq]
  have hfst : (φ.costar v (hφ.costarEquivOfObjEq huv p)).1 =
      (Equiv.cast (congrArg Quiver.Costar huv) (φ.costar u p)).1 :=
    congrArg Sigma.fst h1
  change (φ.costar v (hφ.costarEquivOfObjEq huv p)).1 = (φ.costar u p).1
  rw [hfst, costar_cast_fst huv]

/-- A prefunctor `φ : U ⥤q V` is a **fibration symmetry** if it is a surjective discrete
in-fibration that is minimal, in the sense that every discrete in-fibration out of `V` is
injective on vertices. -/
def Prefunctor.IsFibrationSymmetry (φ : U ⥤q V) : Prop :=
  φ.IsInFibration ∧ Surjective φ.obj ∧
    ∀ (W : Type (max u₁ u₂)) [Quiver.{max u₁ u₂ v₁ v₂} W] (ψ : V ⥤q W),
      ψ.IsInFibration → Injective ψ.obj

/-- Definitional unfolding of `Prefunctor.IsFibrationSymmetry`. -/
lemma Prefunctor.isFibrationSymmetry_def (φ : U ⥤q V) :
    φ.IsFibrationSymmetry ↔ φ.IsInFibration ∧ Surjective φ.obj ∧
      ∀ (W : Type (max u₁ u₂)) [Quiver.{max u₁ u₂ v₁ v₂} W] (ψ : V ⥤q W),
        ψ.IsInFibration → Injective ψ.obj :=
  Iff.rfl

end DiscreteFibrations

/-! ### 2. Incoming Path Trees and Unique Path Lifting -/

section PathCostar

universe u₁ v₁ u₂ v₂

variable {U : Type u₁} [Quiver.{v₁} U] {V : Type u₂} [Quiver.{v₂} V]

/-- The **incoming path tree** (path costar) rooted at a vertex `v : U`: the type
`Σ u : U, Path u v` of all directed paths in `U` ending at `v`. -/
abbrev Quiver.PathCostar (v : U) :=
  Σ u : U, Quiver.Path u v

/-- Constructor for `Quiver.PathCostar`. -/
protected abbrev Quiver.PathCostar.mk {u v : U} (p : Quiver.Path u v) : Quiver.PathCostar v :=
  ⟨u, p⟩

/-- The length of an incoming path in `Quiver.PathCostar v`. -/
def Quiver.PathCostar.length {v : U} (p : Quiver.PathCostar v) : ℕ :=
  p.2.length

@[simp]
theorem Quiver.PathCostar.length_mk {u v : U} (p : Quiver.Path u v) :
    (Quiver.PathCostar.mk p).length = p.length :=
  rfl

/-- A prefunctor `φ : U ⥤q V` induces a map on incoming path trees
`Quiver.PathCostar v → Quiver.PathCostar (φ.obj v)`. -/
def Prefunctor.pathCostar (φ : U ⥤q V) (v : U) :
    Quiver.PathCostar v → Quiver.PathCostar (φ.obj v) :=
  fun p ↦ Quiver.PathCostar.mk (φ.mapPath p.2)

@[simp]
theorem Prefunctor.pathCostar_apply (φ : U ⥤q V) {u v : U} (p : Quiver.Path u v) :
    φ.pathCostar v (Quiver.PathCostar.mk p) = Quiver.PathCostar.mk (φ.mapPath p) :=
  rfl

@[simp]
theorem Prefunctor.length_pathCostar (φ : U ⥤q V) (v : U) (p : Quiver.PathCostar v) :
    (φ.pathCostar v p).length = p.length := by
  rcases p with ⟨u, p⟩
  induction p with
  | nil => rfl
  | cons p e ih => simpa [Quiver.PathCostar.length, Prefunctor.pathCostar] using ih

/-- If `φ.costar v` is injective at every vertex `v`, then `φ.pathCostar v` is injective at
every vertex `v`. -/
theorem Prefunctor.pathCostar_injective (φ : U ⥤q V)
    (hφ : ∀ v : U, Injective (φ.costar v)) (v : U) :
    Injective (φ.pathCostar v) := by
  suffices h : ∀ {u₁ v : U} (p₁ : Quiver.Path u₁ v) {u₂ : U} (p₂ : Quiver.Path u₂ v),
      φ.pathCostar v (Quiver.PathCostar.mk p₁) = φ.pathCostar v (Quiver.PathCostar.mk p₂) →
      (⟨u₁, p₁⟩ : Quiver.PathCostar v) = ⟨u₂, p₂⟩ from
    fun ⟨u₁, p₁⟩ ⟨u₂, p₂⟩ hp ↦ h p₁ p₂ hp
  intro u₁ v p₁
  induction p₁ with
  | nil =>
    intro u₂ p₂ h
    cases p₂ with
    | nil => rfl
    | cons p₂ e₂ =>
      exfalso
      simp only [Prefunctor.pathCostar_apply, Quiver.PathCostar.mk, Prefunctor.mapPath_nil,
        Prefunctor.mapPath_cons, Sigma.mk.inj_iff] at h
      obtain ⟨hu, hpath⟩ := h
      have hcast : ((φ.mapPath p₂).cons (φ.map e₂)).cast hu.symm rfl = Path.nil :=
        (Path.cast_eq_iff_heq hu.symm rfl _ _).mpr hpath.symm
      rw [Path.cast_cons] at hcast
      exact Path.cons_ne_nil _ _ hcast
  | @cons x₁ v p₁ e₁ ih =>
    intro u₂ p₂ h
    cases p₂ with
    | nil =>
      exfalso
      simp only [Prefunctor.pathCostar_apply, Quiver.PathCostar.mk, Prefunctor.mapPath_cons,
        Prefunctor.mapPath_nil, Sigma.mk.inj_iff] at h
      obtain ⟨hu, hpath⟩ := h
      have hcast : ((φ.mapPath p₁).cons (φ.map e₁)).cast hu rfl = Path.nil :=
        (Path.cast_eq_iff_heq hu rfl _ _).mpr hpath
      rw [Path.cast_cons] at hcast
      exact Path.cons_ne_nil _ _ hcast
    | @cons x₂ _ p₂ e₂ =>
      simp only [Prefunctor.pathCostar_apply, Quiver.PathCostar.mk, Prefunctor.mapPath_cons,
        Sigma.mk.inj_iff] at h
      obtain ⟨hu, hpath⟩ := h
      have hcast : ((φ.mapPath p₁).cons (φ.map e₁)).cast hu rfl =
          (φ.mapPath p₂).cons (φ.map e₂) :=
        (Path.cast_eq_iff_heq hu rfl _ _).mpr hpath
      rw [Path.cast_cons (φ.mapPath p₁) (φ.map e₁) hu rfl, Hom.cast_rfl_rfl] at hcast
      have hφx : φ.obj x₁ = φ.obj x₂ := Path.obj_eq_of_cons_eq_cons hcast
      have hφp : HEq (φ.mapPath p₁) (φ.mapPath p₂) :=
        (Path.cast_heq hu rfl (φ.mapPath p₁)).symm.trans (Path.heq_of_cons_eq_cons hcast)
      have hφe : HEq (φ.map e₁) (φ.map e₂) := Path.hom_heq_of_cons_eq_cons hcast
      have hcostar : φ.costar v (Quiver.Costar.mk e₁) = φ.costar v (Quiver.Costar.mk e₂) := by
        simp only [Prefunctor.costar_apply, Sigma.mk.inj_iff]
        exact ⟨hφx, hφe⟩
      obtain ⟨rfl, rfl⟩ := hφ v hcostar
      have hih : (⟨u₁, p₁⟩ : Quiver.PathCostar x₁) = ⟨u₂, p₂⟩ := by
        apply ih p₂
        simp only [Prefunctor.pathCostar_apply, Quiver.PathCostar.mk, Sigma.mk.inj_iff]
        exact ⟨hu, hφp⟩
      obtain ⟨rfl, rfl⟩ := hih
      rfl

/-- If `φ.costar v` is surjective at every vertex `v`, then `φ.pathCostar v` is surjective at
every vertex `v`. -/
theorem Prefunctor.pathCostar_surjective (φ : U ⥤q V)
    (hφ : ∀ v : U, Surjective (φ.costar v)) (v : U) :
    Surjective (φ.pathCostar v) := by
  rintro ⟨b, q⟩
  suffices h : ∀ {b y : V} (q : Quiver.Path b y) (v : U), φ.obj v = y →
      ∃ (u : U) (p : Quiver.Path u v), φ.obj u = b ∧ HEq (φ.mapPath p) q by
    obtain ⟨u, p, hub, hp⟩ := h q v rfl
    refine ⟨Quiver.PathCostar.mk p, ?_⟩
    simp only [Prefunctor.pathCostar_apply, Quiver.PathCostar.mk, Sigma.mk.inj_iff]
    exact ⟨hub, hp⟩
  intro b y q
  induction q with
  | nil =>
    rintro v rfl
    exact ⟨v, Path.nil, rfl, HEq.rfl⟩
  | @cons y z q' ez ih =>
    rintro v rfl
    obtain ⟨⟨x, ex⟩, hlift⟩ := hφ v (Quiver.Costar.mk ez)
    simp only [Prefunctor.costar_apply, Sigma.mk.inj_iff] at hlift
    obtain ⟨rfl, hex⟩ := hlift
    obtain ⟨u, p', rfl, hp'⟩ := ih x rfl
    refine ⟨u, p'.cons ex, rfl, ?_⟩
    simp only [Prefunctor.mapPath_cons]
    rw [eq_of_heq hp', eq_of_heq hex]

/-- For any discrete in-fibration `φ : U ⥤q V`, `φ.pathCostar v` is bijective at every vertex `v`
(every directed path in `V` ending at `φ.obj v` lifts uniquely to a directed path in `U` ending
at `v`). -/
theorem Prefunctor.IsInFibration.pathCostar_bijective {φ : U ⥤q V} (hφ : φ.IsInFibration)
    (v : U) : Bijective (φ.pathCostar v) :=
  ⟨φ.pathCostar_injective (fun x ↦ (hφ x).1) v,
   φ.pathCostar_surjective (fun x ↦ (hφ x).2) v⟩

/-- Bundled equivalence `Quiver.PathCostar v ≃ Quiver.PathCostar (φ.obj v)` induced by a discrete
in-fibration `φ`. -/
noncomputable def Prefunctor.IsInFibration.pathCostarEquiv {φ : U ⥤q V} (hφ : φ.IsInFibration)
    (v : U) : Quiver.PathCostar v ≃ Quiver.PathCostar (φ.obj v) :=
  Equiv.ofBijective (φ.pathCostar v) (hφ.pathCostar_bijective v)

private theorem pathCostar_cast_length {V : Type u₂} [Quiver.{v₂} V] {b₁ b₂ : V}
    (hb : b₁ = b₂) (q : Quiver.PathCostar b₁) :
    (Equiv.cast (congrArg Quiver.PathCostar hb) q).length = q.length := by
  subst hb
  rfl

/-- Two vertices `u, v : U` in the same fibre (`φ.obj u = φ.obj v`) of a discrete in-fibration `φ`
have canonically equivalent incoming path trees `Quiver.PathCostar u ≃ Quiver.PathCostar v`. -/
noncomputable def Prefunctor.IsInFibration.pathCostarEquivOfObjEq {φ : U ⥤q V}
    (hφ : φ.IsInFibration) {u v : U} (huv : φ.obj u = φ.obj v) :
    Quiver.PathCostar u ≃ Quiver.PathCostar v :=
  (hφ.pathCostarEquiv u).trans
    ((Equiv.cast (congrArg Quiver.PathCostar huv)).trans (hφ.pathCostarEquiv v).symm)

@[simp]
theorem Prefunctor.IsInFibration.length_pathCostarEquivOfObjEq {φ : U ⥤q V}
    (hφ : φ.IsInFibration) {u v : U} (huv : φ.obj u = φ.obj v) (p : Quiver.PathCostar u) :
    (hφ.pathCostarEquivOfObjEq huv p).length = p.length := by
  have h1 : φ.pathCostar v (hφ.pathCostarEquivOfObjEq huv p) =
      Equiv.cast (congrArg Quiver.PathCostar huv) (φ.pathCostar u p) := by
    dsimp [pathCostarEquivOfObjEq, pathCostarEquiv]
    exact (Equiv.ofBijective (φ.pathCostar v) (hφ.pathCostar_bijective v)).apply_symm_apply _
  have hlen := congrArg Quiver.PathCostar.length h1
  rw [Prefunctor.length_pathCostar, pathCostar_cast_length huv,
    Prefunctor.length_pathCostar] at hlen
  exact hlen

end PathCostar

/-! ### 3. Balanced Colorings, Representative-Normalized Quotients, and Color Refinement -/

section BalancedAndQuotient

universe u₁ v₁ u₂ v₂

variable {U : Type u₁} [Quiver.{v₁} U] {V : Type u₂} [Quiver.{v₂} V]

/-- Number of incoming arrows to `u : U` whose source vertex has color `a` under `c : U → α`. -/
def Quiver.inColorCount {U α : Type*} [Quiver U] [Fintype U]
    [∀ x y : U, Fintype (x ⟶ y)] [DecidableEq α] (c : U → α) (u : U) (a : α) : ℕ :=
  ∑ x ∈ Finset.univ.filter (fun x ↦ c x = a), Fintype.card (x ⟶ u)

/-- Definitional unfolding of `Quiver.inColorCount`. -/
lemma Quiver.inColorCount_def {U α : Type*} [Quiver U] [Fintype U]
    [∀ x y : U, Fintype (x ⟶ y)] [DecidableEq α] (c : U → α) (u : U) (a : α) :
    Quiver.inColorCount c u a =
      ∑ x ∈ Finset.univ.filter (fun x ↦ c x = a), Fintype.card (x ⟶ u) :=
  rfl

/-- Cardinality characterization of `Quiver.inColorCount` via `Quiver.Costar u`. -/
theorem Quiver.inColorCount_eq_card_costar {U α : Type*} [Quiver U] [Fintype U]
    [∀ x y : U, Fintype (x ⟶ y)] [DecidableEq α] (c : U → α) (u : U) (a : α) :
    Quiver.inColorCount c u a =
      #(Finset.univ.filter fun p : Quiver.Costar u ↦ c p.1 = a) := by
  rw [Quiver.inColorCount_def, Finset.card_eq_sum_ones]
  conv_rhs =>
    rw [Finset.sum_filter, ← Finset.univ_sigma_univ, Finset.sum_sigma]
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  by_cases hx : c x = a <;> simp [hx]

/-- Multiset of source colors of all incoming arrows to `u : U` under `c : U → α`. -/
def Quiver.inColorMultiset {U α : Type*} [Quiver U] [Fintype U]
    [∀ x y : U, Fintype (x ⟶ y)] (c : U → α) (u : U) : Multiset α :=
  Finset.univ.val.bind fun x ↦ Multiset.replicate (Fintype.card (x ⟶ u)) (c x)

/-- Definitional unfolding of `Quiver.inColorMultiset`. -/
lemma Quiver.inColorMultiset_def {U α : Type*} [Quiver U] [Fintype U]
    [∀ x y : U, Fintype (x ⟶ y)] (c : U → α) (u : U) :
    Quiver.inColorMultiset c u =
      Finset.univ.val.bind fun x ↦ Multiset.replicate (Fintype.card (x ⟶ u)) (c x) :=
  rfl

@[simp, grind =]
theorem Quiver.count_inColorMultiset {U α : Type*} [Quiver U] [Fintype U]
    [∀ x y : U, Fintype (x ⟶ y)] [DecidableEq α] (c : U → α) (u : U) (a : α) :
    (Quiver.inColorMultiset c u).count a = Quiver.inColorCount c u a := by
  rw [Quiver.inColorMultiset_def, Quiver.inColorCount_def, Multiset.count_bind]
  rw [← Finset.sum_eq_multiset_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Multiset.count_replicate]

/-- Two vertices `u, v : U` have identical incoming color multisets if and only if they have the
same incoming arrow count from every color class. -/
theorem Quiver.inColorMultiset_eq_iff {U α : Type*} [Quiver U] [Fintype U]
    [∀ x y : U, Fintype (x ⟶ y)] [DecidableEq α] (c : U → α) (u v : U) :
    Quiver.inColorMultiset c u = Quiver.inColorMultiset c v ↔
      ∀ a : α, Quiver.inColorCount c u a = Quiver.inColorCount c v a := by
  rw [Multiset.ext]
  simp_rw [Quiver.count_inColorMultiset]

/-- A coloring `c : U → α` of the vertices of a finite quiver `U` is **balanced** (in-equitable)
if any two vertices `u, v` of the same color receive the same number of incoming arrows from every
color class `a : α`. -/
def Quiver.IsBalancedColoring {U α : Type*} [Quiver U] [Fintype U]
    [∀ x y : U, Fintype (x ⟶ y)] [DecidableEq α] (c : U → α) : Prop :=
  ∀ u v : U, c u = c v → ∀ a : α, Quiver.inColorCount c u a = Quiver.inColorCount c v a

/-- Definitional unfolding of `Quiver.IsBalancedColoring`. -/
lemma Quiver.isBalancedColoring_def {U α : Type*} [Quiver U] [Fintype U]
    [∀ x y : U, Fintype (x ⟶ y)] [DecidableEq α] (c : U → α) :
    Quiver.IsBalancedColoring c ↔
      ∀ u v : U, c u = c v → ∀ a : α, Quiver.inColorCount c u a = Quiver.inColorCount c v a :=
  Iff.rfl

/-- Characterization of `Quiver.IsBalancedColoring` via incoming color multisets. -/
theorem Quiver.isBalancedColoring_iff_inColorMultiset {U α : Type*} [Quiver U] [Fintype U]
    [∀ x y : U, Fintype (x ⟶ y)] [DecidableEq α] (c : U → α) :
    Quiver.IsBalancedColoring c ↔
      ∀ u v : U, c u = c v → Quiver.inColorMultiset c u = Quiver.inColorMultiset c v := by
  simp_rw [Quiver.isBalancedColoring_def, Quiver.inColorMultiset_eq_iff]

/-- If `φ : U ⥤q V` is a discrete in-fibration and `c : U → α` is constant on the vertex fibres
of `φ`, then any two vertices in the same fibre of `φ` have identical incoming color counts under
`c`. -/
theorem Prefunctor.IsInFibration.inColorCount_eq_of_obj_eq [Fintype U]
    [∀ x y : U, Fintype (x ⟶ y)] {φ : U ⥤q V} (hφ : φ.IsInFibration) {α : Type*}
    [DecidableEq α] (c : U → α) (hc : ∀ x y : U, φ.obj x = φ.obj y → c x = c y)
    {u v : U} (huv : φ.obj u = φ.obj v) (a : α) :
    Quiver.inColorCount c u a = Quiver.inColorCount c v a := by
  rw [Quiver.inColorCount_eq_card_costar, Quiver.inColorCount_eq_card_costar]
  let e := hφ.costarEquivOfObjEq huv
  refine Finset.card_equiv e fun p ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  have hobj := hφ.obj_fst_costarEquivOfObjEq huv p
  rw [hc _ _ hobj]

/-- The vertex map `φ.obj : U → V` of any discrete in-fibration `φ : U ⥤q V` from a finite quiver
is a balanced coloring of `U`. -/
theorem Prefunctor.IsInFibration.isBalancedColoring [Fintype U]
    [∀ x y : U, Fintype (x ⟶ y)] [DecidableEq V] {φ : U ⥤q V} (hφ : φ.IsInFibration) :
    Quiver.IsBalancedColoring φ.obj :=
  fun _ _ huv a ↦ hφ.inColorCount_eq_of_obj_eq φ.obj (fun _ _ h ↦ h) huv a

/-- The vertex type of the **representative-normalized quotient quiver** of a quiver `U` modulo a
coloring `c : U → α`, wrapping `Quotient (Setoid.ker c)`. -/
@[ext]
structure Quiver.BalancedQuotient {U : Type u₁} {α : Type*} (c : U → α) where
  /-- The underlying equivalence class in `Quotient (Setoid.ker c)`. -/
  toQuotient : Quotient (Setoid.ker c)

/-- Decidable equality on `Quiver.BalancedQuotient c` lifted from `Quotient (Setoid.ker c)`. -/
instance Quiver.BalancedQuotient.instDecidableEq {U : Type u₁} {α : Type*} (c : U → α)
    [DecidableEq (Quotient (Setoid.ker c))] :
    DecidableEq (Quiver.BalancedQuotient c) :=
  fun x y ↦ decidable_of_iff (x.toQuotient = y.toQuotient)
    ⟨fun h ↦ Quiver.BalancedQuotient.ext h, fun h ↦ congrArg Quiver.BalancedQuotient.toQuotient h⟩

/-- Equivalence between `Quiver.BalancedQuotient c` and `Quotient (Setoid.ker c)`. -/
def Quiver.BalancedQuotient.equivQuotient {U : Type u₁} {α : Type*} (c : U → α) :
    Quiver.BalancedQuotient c ≃ Quotient (Setoid.ker c) where
  toFun := Quiver.BalancedQuotient.toQuotient
  invFun := Quiver.BalancedQuotient.mk
  left_inv := fun ⟨_⟩ ↦ rfl
  right_inv := fun _ ↦ rfl

/-- Finite vertex instance on `Quiver.BalancedQuotient c` when `U` is finite. -/
noncomputable instance Quiver.BalancedQuotient.instFintype {U : Type u₁} {α : Type*}
    [Fintype U] [DecidableEq α] (c : U → α) : Fintype (Quiver.BalancedQuotient c) :=
  Fintype.ofEquiv (Quotient (Setoid.ker c)) (Quiver.BalancedQuotient.equivQuotient c).symm

/-- Arrow type from `X` to `Y` in `Quiver.BalancedQuotient c`: the incoming arrows to the
canonical representative `Quotient.out Y.toQuotient` whose source lies in `X`. -/
def Quiver.BalancedQuotientHom {U : Type u₁} [Quiver.{v₁} U] {α : Type*} (c : U → α)
    (X Y : Quiver.BalancedQuotient c) : Type (max u₁ v₁) :=
  { p : Quiver.Costar (Quotient.out Y.toQuotient) //
      Quotient.mk (Setoid.ker c) p.1 = X.toQuotient }

/-- Quiver structure on `Quiver.BalancedQuotient c`. -/
noncomputable instance Quiver.BalancedQuotient.instQuiver {U : Type u₁} [Quiver.{v₁} U]
    {α : Type*} (c : U → α) :
    Quiver (Quiver.BalancedQuotient c) where
  Hom X Y := Quiver.BalancedQuotientHom c X Y

/-- Finite hom-set instance on `Quiver.BalancedQuotient c` when `U` has finite hom-sets. -/
noncomputable instance Quiver.BalancedQuotient.instFintypeHom {U : Type u₁} [Quiver.{v₁} U]
    [Fintype U] [∀ x y : U, Fintype (x ⟶ y)] {α : Type*} [DecidableEq α] (c : U → α)
    (X Y : Quiver.BalancedQuotient c) :
    Fintype (X ⟶ Y) :=
  Subtype.fintype _

/-- For a balanced coloring `c : U → α`, vertices of the same color have the same number of
incoming arrows from any fibre `X` in `Quiver.BalancedQuotient c`. -/
theorem Quiver.BalancedQuotient.card_costar_fibre_eq {U α : Type*} [Quiver U] [Fintype U]
    [∀ x y : U, Fintype (x ⟶ y)] [DecidableEq α] (c : U → α)
    (hc : Quiver.IsBalancedColoring c) (X : Quiver.BalancedQuotient c) (v w : U)
    (hvw : c v = c w) :
    Fintype.card { p : Quiver.Costar v // Quotient.mk (Setoid.ker c) p.1 = X.toQuotient } =
    Fintype.card { q : Quiver.Costar w // Quotient.mk (Setoid.ker c) q.1 = X.toQuotient } := by
  obtain ⟨u, hu⟩ := Quotient.exists_rep X.toQuotient
  have h1 : Fintype.card { p : Quiver.Costar v // Quotient.mk (Setoid.ker c) p.1 = X.toQuotient } =
      Quiver.inColorCount c v (c u) := by
    rw [Quiver.inColorCount_eq_card_costar, Fintype.card_subtype]
    congr 1
    ext p
    rw [← hu]
    simp [Quotient.eq, Setoid.ker]
  have h2 : Fintype.card { q : Quiver.Costar w // Quotient.mk (Setoid.ker c) q.1 = X.toQuotient } =
      Quiver.inColorCount c w (c u) := by
    rw [Quiver.inColorCount_eq_card_costar, Fintype.card_subtype]
    congr 1
    ext q
    rw [← hu]
    simp [Quotient.eq, Setoid.ker]
  rw [h1, h2, hc v w hvw (c u)]

/-- Local equivalence identifying incoming arrows at `v` from fibre `X` with quotient arrows
from `X` to `[v]` in `Quiver.BalancedQuotient c`. -/
noncomputable def Quiver.BalancedQuotient.costarFibreEquiv {U α : Type*} [Quiver U] [Fintype U]
    [∀ x y : U, Fintype (x ⟶ y)] [DecidableEq α] (c : U → α)
    (hc : Quiver.IsBalancedColoring c) (X : Quiver.BalancedQuotient c) (v : U) :
    { p : Quiver.Costar v // Quotient.mk (Setoid.ker c) p.1 = X.toQuotient } ≃
      (X ⟶ (⟨Quotient.mk (Setoid.ker c) v⟩ : Quiver.BalancedQuotient c)) := by
  refine Fintype.equivOfCardEq ?_
  have hmk : Quotient.mk (Setoid.ker c) (Quotient.out (Quotient.mk (Setoid.ker c) v)) =
      Quotient.mk (Setoid.ker c) v := Quotient.out_eq _
  have hcv : c v = c (Quotient.out (Quotient.mk (Setoid.ker c) v)) :=
    (Quotient.eq (r := Setoid.ker c)).mp hmk.symm
  exact Quiver.BalancedQuotient.card_costar_fibre_eq c hc X v _ hcv

/-- The canonical projection prefunctor `U ⥤q Quiver.BalancedQuotient c` from a quiver `U` onto
its representative-normalized quotient quiver for a balanced coloring `c : U → α`. -/
noncomputable def Quiver.BalancedQuotient.proj {U α : Type*} [Quiver U] [Fintype U]
    [∀ x y : U, Fintype (x ⟶ y)] [DecidableEq α] (c : U → α)
    (hc : Quiver.IsBalancedColoring c) :
    U ⥤q Quiver.BalancedQuotient c where
  obj u := ⟨Quotient.mk (Setoid.ker c) u⟩
  map {u v} e :=
    Quiver.BalancedQuotient.costarFibreEquiv c hc ⟨Quotient.mk (Setoid.ker c) u⟩ v ⟨⟨u, e⟩, rfl⟩

@[simp]
theorem Quiver.BalancedQuotient.proj_obj {U α : Type*} [Quiver U] [Fintype U]
    [∀ x y : U, Fintype (x ⟶ y)] [DecidableEq α] (c : U → α)
    (hc : Quiver.IsBalancedColoring c) (u : U) :
    (Quiver.BalancedQuotient.proj c hc).obj u = ⟨Quotient.mk (Setoid.ker c) u⟩ :=
  rfl

/-- Two vertices have identical images under `Quiver.BalancedQuotient.proj c hc` if and only if
they have the same color under `c`. -/
theorem Quiver.BalancedQuotient.proj_obj_eq_iff {U α : Type*} [Quiver U] [Fintype U]
    [∀ x y : U, Fintype (x ⟶ y)] [DecidableEq α] (c : U → α)
    (hc : Quiver.IsBalancedColoring c) (u v : U) :
    (Quiver.BalancedQuotient.proj c hc).obj u = (Quiver.BalancedQuotient.proj c hc).obj v ↔
      c u = c v := by
  simp [Quiver.BalancedQuotient.ext_iff, Quotient.eq, Setoid.ker]

/-- The quotient projection `Quiver.BalancedQuotient.proj c hc` is surjective on vertices. -/
theorem Quiver.BalancedQuotient.proj_surjective {U α : Type*} [Quiver U] [Fintype U]
    [∀ x y : U, Fintype (x ⟶ y)] [DecidableEq α] (c : U → α)
    (hc : Quiver.IsBalancedColoring c) :
    Surjective (Quiver.BalancedQuotient.proj c hc).obj := by
  rintro ⟨q⟩
  obtain ⟨u, rfl⟩ := Quotient.exists_rep q
  exact ⟨u, rfl⟩

private theorem costarFibreEquiv_heq {U α : Type*} [Quiver U] [Fintype U]
    [∀ x y : U, Fintype (x ⟶ y)] [DecidableEq α] (c : U → α)
    (hc : Quiver.IsBalancedColoring c) {X₁ X₂ : Quiver.BalancedQuotient c}
    (hX : X₁ = X₂) (v : U)
    (a₁ : { p : Quiver.Costar v // Quotient.mk (Setoid.ker c) p.1 = X₁.toQuotient })
    (a₂ : { p : Quiver.Costar v // Quotient.mk (Setoid.ker c) p.1 = X₂.toQuotient })
    (ha : a₁.1 = a₂.1) :
    HEq (Quiver.BalancedQuotient.costarFibreEquiv c hc X₁ v a₁)
      (Quiver.BalancedQuotient.costarFibreEquiv c hc X₂ v a₂) := by
  subst hX
  have : a₁ = a₂ := Subtype.ext ha
  rw [this]

private theorem costarFibreEquiv_eq_of_heq {U α : Type*} [Quiver U] [Fintype U]
    [∀ x y : U, Fintype (x ⟶ y)] [DecidableEq α] (c : U → α)
    (hc : Quiver.IsBalancedColoring c) {X₁ X₂ : Quiver.BalancedQuotient c}
    (hX : X₁ = X₂) (v : U)
    (a₁ : { p : Quiver.Costar v // Quotient.mk (Setoid.ker c) p.1 = X₁.toQuotient })
    (a₂ : { p : Quiver.Costar v // Quotient.mk (Setoid.ker c) p.1 = X₂.toQuotient })
    (h : HEq (Quiver.BalancedQuotient.costarFibreEquiv c hc X₁ v a₁)
      (Quiver.BalancedQuotient.costarFibreEquiv c hc X₂ v a₂)) :
    a₁.1 = a₂.1 := by
  subst hX
  rw [heq_eq_eq] at h
  exact congrArg Subtype.val ((Quiver.BalancedQuotient.costarFibreEquiv c hc X₁ v).injective h)

/-- The quotient projection `Quiver.BalancedQuotient.proj c hc` is a discrete in-fibration. -/
theorem Quiver.BalancedQuotient.proj_isInFibration {U α : Type*} [Quiver U] [Fintype U]
    [∀ x y : U, Fintype (x ⟶ y)] [DecidableEq α] (c : U → α)
    (hc : Quiver.IsBalancedColoring c) :
    (Quiver.BalancedQuotient.proj c hc).IsInFibration := by
  intro v
  constructor
  · rintro ⟨u₁, e₁⟩ ⟨u₂, e₂⟩ h
    simp only [Prefunctor.costar_apply, BalancedQuotient.proj_obj] at h
    obtain ⟨hX, hmap⟩ := Sigma.mk.inj_iff.mp h
    have hmap' : HEq (Quiver.BalancedQuotient.costarFibreEquiv c hc
        ⟨Quotient.mk (Setoid.ker c) u₁⟩ v ⟨⟨u₁, e₁⟩, rfl⟩)
        (Quiver.BalancedQuotient.costarFibreEquiv c hc
          ⟨Quotient.mk (Setoid.ker c) u₂⟩ v ⟨⟨u₂, e₂⟩, rfl⟩) := hmap
    exact costarFibreEquiv_eq_of_heq c hc hX v ⟨⟨u₁, e₁⟩, rfl⟩ ⟨⟨u₂, e₂⟩, rfl⟩ hmap'
  · rintro ⟨X, f⟩
    obtain ⟨⟨⟨u, e⟩, hu⟩, hf⟩ := (Quiver.BalancedQuotient.costarFibreEquiv c hc X v).surjective f
    refine ⟨⟨u, e⟩, ?_⟩
    simp only [Prefunctor.costar_apply, BalancedQuotient.proj_obj]
    have hX : (⟨Quotient.mk (Setoid.ker c) u⟩ : Quiver.BalancedQuotient c) = X :=
      Quiver.BalancedQuotient.ext hu
    refine Sigma.ext hX ?_
    rw [← hf]
    exact costarFibreEquiv_heq c hc hX v ⟨⟨u, e⟩, rfl⟩ ⟨⟨u, e⟩, hu⟩ rfl

/-- In `Quiver.BalancedQuotient c` for a balanced coloring `c`, the number of directed arrows from
`[u]` to `[v]` equals `Quiver.inColorCount c v (c u)`. -/
theorem Quiver.BalancedQuotient.card_hom_proj {U α : Type*} [Quiver U] [Fintype U]
    [∀ x y : U, Fintype (x ⟶ y)] [DecidableEq α] (c : U → α)
    (hc : Quiver.IsBalancedColoring c) (u v : U) :
    Fintype.card ((Quiver.BalancedQuotient.proj c hc).obj u ⟶
      (Quiver.BalancedQuotient.proj c hc).obj v) = Quiver.inColorCount c v (c u) := by
  rw [Quiver.BalancedQuotient.proj_obj, Quiver.BalancedQuotient.proj_obj,
    ← Fintype.card_congr
      (Quiver.BalancedQuotient.costarFibreEquiv c hc ⟨Quotient.mk (Setoid.ker c) u⟩ v),
    Quiver.inColorCount_eq_card_costar, Fintype.card_subtype]
  congr 1

/-- Self-loop multiplicity at `[v]` in `Quiver.BalancedQuotient c` equals
`Quiver.inColorCount c v (c v)`. -/
theorem Quiver.BalancedQuotient.card_end_proj {U α : Type*} [Quiver U] [Fintype U]
    [∀ x y : U, Fintype (x ⟶ y)] [DecidableEq α] (c : U → α)
    (hc : Quiver.IsBalancedColoring c) (v : U) :
    Fintype.card ((Quiver.BalancedQuotient.proj c hc).obj v ⟶
      (Quiver.BalancedQuotient.proj c hc).obj v) = Quiver.inColorCount c v (c v) :=
  Quiver.BalancedQuotient.card_hom_proj c hc v v

end BalancedAndQuotient

/-! ### 4. Colored In-Fibrations and Finite Color Refinement -/

section ColorRefinement

/-- A prefunctor `φ : U ⥤q V` is a **colored discrete in-fibration** with respect to vertex
colorings `cU : U → α` and `cV : V → α` if `φ` is a discrete in-fibration and `cV ∘ φ.obj = cU`. -/
def Prefunctor.IsColoredInFibration {U V α : Type*} [Quiver U] [Quiver V]
    (cU : U → α) (cV : V → α) (φ : U ⥤q V) : Prop :=
  φ.IsInFibration ∧ ∀ u : U, cV (φ.obj u) = cU u

/-- Definitional unfolding of `Prefunctor.IsColoredInFibration`. -/
lemma Prefunctor.isColoredInFibration_def {U V α : Type*} [Quiver U] [Quiver V]
    (cU : U → α) (cV : V → α) (φ : U ⥤q V) :
    φ.IsColoredInFibration cU cV ↔ φ.IsInFibration ∧ ∀ u : U, cV (φ.obj u) = cU u :=
  Iff.rfl

/-- Canonical equivalence-class representation of a function `f : U → β` on a finite domain `U`,
mapping each `u : U` to the finset `{v : U | f v = f u}`. -/
def Quiver.canonicalCode {U β : Type*} [Fintype U] [DecidableEq β] (f : U → β) (u : U) :
    Finset U :=
  Finset.univ.filter fun v ↦ f v = f u

@[simp, grind =]
theorem Quiver.mem_canonicalCode {U β : Type*} [Fintype U] [DecidableEq β] (f : U → β)
    (u v : U) : v ∈ Quiver.canonicalCode f u ↔ f v = f u := by
  simp [Quiver.canonicalCode]

theorem Quiver.mem_canonicalCode_self {U β : Type*} [Fintype U] [DecidableEq β]
    (f : U → β) (u : U) : u ∈ Quiver.canonicalCode f u := by
  simp

theorem Quiver.canonicalCode_eq_iff {U β : Type*} [Fintype U] [DecidableEq β]
    (f : U → β) (u v : U) :
    Quiver.canonicalCode f u = Quiver.canonicalCode f v ↔ f u = f v := by
  constructor
  · intro h
    have hu : u ∈ Quiver.canonicalCode f v := h ▸ Quiver.mem_canonicalCode_self f u
    exact (Quiver.mem_canonicalCode f v u).mp hu
  · intro h
    ext x
    simp [h]

/-- Predicate asserting that `P : U → Finset U` is a reflexive partition-code (`u ∈ P u` and
`u ∈ P v → P u = P v`). -/
def Quiver.IsPartitionCode {U : Type*} (P : U → Finset U) : Prop :=
  (∀ u : U, u ∈ P u) ∧ (∀ u v : U, u ∈ P v → P u = P v)

/-- `Quiver.canonicalCode f` is always a partition-code. -/
theorem Quiver.isPartitionCode_canonicalCode {U β : Type*} [Fintype U] [DecidableEq β]
    (f : U → β) : Quiver.IsPartitionCode (Quiver.canonicalCode f) := by
  refine ⟨fun u ↦ Quiver.mem_canonicalCode_self f u, fun u v huv ↦ ?_⟩
  rw [Quiver.canonicalCode_eq_iff]
  exact (Quiver.mem_canonicalCode f v u).mp huv

/-- One step of color refinement on partition-codes `P : U → Finset U` of a finite quiver `U`,
splitting each class according to the pair `(P u, Quiver.inColorMultiset P u)`. -/
def Quiver.refinePartitionStep {U : Type*} [Quiver U] [Fintype U] [DecidableEq U]
    [∀ x y : U, Fintype (x ⟶ y)] (P : U → Finset U) (u : U) : Finset U :=
  Quiver.canonicalCode (fun x ↦ (P x, Quiver.inColorMultiset P x)) u

theorem Quiver.isPartitionCode_refinePartitionStep {U : Type*} [Quiver U] [Fintype U]
    [DecidableEq U] [∀ x y : U, Fintype (x ⟶ y)] (P : U → Finset U) :
    Quiver.IsPartitionCode (Quiver.refinePartitionStep P) :=
  Quiver.isPartitionCode_canonicalCode _

theorem Quiver.refinePartitionStep_eq_iff {U : Type*} [Quiver U] [Fintype U] [DecidableEq U]
    [∀ x y : U, Fintype (x ⟶ y)] (P : U → Finset U) (u v : U) :
    Quiver.refinePartitionStep P u = Quiver.refinePartitionStep P v ↔
      P u = P v ∧ Quiver.inColorMultiset P u = Quiver.inColorMultiset P v := by
  rw [Quiver.refinePartitionStep, Quiver.refinePartitionStep, Quiver.canonicalCode_eq_iff,
    Prod.mk.injEq]

theorem Quiver.refinePartitionStep_subset {U : Type*} [Quiver U] [Fintype U] [DecidableEq U]
    [∀ x y : U, Fintype (x ⟶ y)] (P : U → Finset U) (hP : Quiver.IsPartitionCode P) (u : U) :
    Quiver.refinePartitionStep P u ⊆ P u := by
  intro x hx
  have hmem := (Quiver.mem_canonicalCode (fun y ↦ (P y, Quiver.inColorMultiset P y)) u x).mp hx
  have h1 : P x = P u := (Prod.mk.injEq _ _ _ _).mp hmem |>.1
  rw [← h1]
  exact hP.1 x

private theorem isPartitionCode_iterate_refinePartitionStep {U : Type*} [Quiver U] [Fintype U]
    [DecidableEq U] [∀ x y : U, Fintype (x ⟶ y)] (P : U → Finset U)
    (hP : Quiver.IsPartitionCode P) (k : ℕ) :
    Quiver.IsPartitionCode (Quiver.refinePartitionStep^[k] P) := by
  induction k with
  | zero => exact hP
  | succ k _ =>
    rw [Function.iterate_succ']
    exact Quiver.isPartitionCode_refinePartitionStep _

private theorem iterate_refinePartitionStep_subset {U : Type*} [Quiver U] [Fintype U]
    [DecidableEq U] [∀ x y : U, Fintype (x ⟶ y)] (P : U → Finset U)
    (hP : Quiver.IsPartitionCode P) (k : ℕ) (u : U) :
    Quiver.refinePartitionStep^[k] P u ⊆ P u := by
  induction k with
  | zero => exact Finset.Subset.refl _
  | succ k ih =>
    rw [Function.iterate_succ', Function.comp_apply]
    exact (Quiver.refinePartitionStep_subset _
      (isPartitionCode_iterate_refinePartitionStep P hP k) u).trans ih

private def partitionCardSum {U : Type*} [Fintype U] (P : U → Finset U) : ℕ :=
  ∑ u : U, #(P u)

private theorem partitionCardSum_le {U : Type*} [Fintype U] (P : U → Finset U) :
    partitionCardSum P ≤ Fintype.card U * Fintype.card U := by
  calc
    ∑ u : U, #(P u) ≤ ∑ _u : U, Fintype.card U :=
      Finset.sum_le_sum fun u _ ↦ Finset.card_le_univ (P u)
    _ = Fintype.card U * Fintype.card U := by
      rw [Finset.sum_const, Finset.card_univ, Nat.nsmul_eq_mul]

private theorem partitionCardSum_lt_of_ne {U : Type*} [Quiver U] [Fintype U] [DecidableEq U]
    [∀ x y : U, Fintype (x ⟶ y)] (P : U → Finset U) (hP : Quiver.IsPartitionCode P)
    (hne : Quiver.refinePartitionStep P ≠ P) :
    partitionCardSum (Quiver.refinePartitionStep P) < partitionCardSum P := by
  have hle : ∀ u ∈ (Finset.univ : Finset U), #(Quiver.refinePartitionStep P u) ≤ #(P u) :=
    fun u _ ↦ Finset.card_le_card (Quiver.refinePartitionStep_subset P hP u)
  have hex : ∃ u₀ ∈ (Finset.univ : Finset U), #(Quiver.refinePartitionStep P u₀) < #(P u₀) := by
    by_contra h
    push Not at h
    apply hne
    ext u x
    have hsub := Quiver.refinePartitionStep_subset P hP u
    have hcard : #(Quiver.refinePartitionStep P u) = #(P u) :=
      Nat.le_antisymm (Finset.card_le_card hsub) (h u (Finset.mem_univ u))
    rw [Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard.symm)]
  exact Finset.sum_lt_sum hle hex

private theorem iterate_refinePartitionStep_fixed {U : Type*} [Quiver U] [Fintype U]
    [DecidableEq U] [∀ x y : U, Fintype (x ⟶ y)] (P : U → Finset U)
    (hP : Quiver.IsPartitionCode P) :
    Quiver.refinePartitionStep^[Fintype.card U * Fintype.card U + 1] P =
      Quiver.refinePartitionStep^[Fintype.card U * Fintype.card U] P := by
  set N := Fintype.card U * Fintype.card U
  by_contra hne
  have hstep : ∀ k ≤ N + 1,
      partitionCardSum (Quiver.refinePartitionStep^[k] P) + k ≤ partitionCardSum P := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      have hk' : k ≤ N := Nat.le_of_succ_le_succ hk
      have hnotfixed : Quiver.refinePartitionStep (Quiver.refinePartitionStep^[k] P) ≠
          Quiver.refinePartitionStep^[k] P := by
        intro hfix
        apply hne
        have hadd : N + 1 = (N + 1 - k) + k := by omega
        have hadd' : N = (N - k) + k := by omega
        rw [hadd, Function.iterate_add_apply, Function.iterate_fixed hfix]
        rw [hadd', Function.iterate_add_apply, Function.iterate_fixed hfix]
      have hlt := partitionCardSum_lt_of_ne _
        (isPartitionCode_iterate_refinePartitionStep P hP k) hnotfixed
      have ihk := ih (Nat.le_trans hk' (Nat.le_succ N))
      rw [Function.iterate_succ']
      change partitionCardSum (Quiver.refinePartitionStep (Quiver.refinePartitionStep^[k] P)) +
        (k + 1) ≤ partitionCardSum P
      omega
  have hN := hstep (N + 1) le_rfl
  have hle := partitionCardSum_le P
  omega

/-- Finite color refinement on a finite quiver `U` initialized with vertex coloring `c₀ : U → α`.
Iterating `Quiver.refinePartitionStep` for `|U|^2` steps reaches the coarsest balanced
partition refining `c₀`. -/
def Quiver.colorRefine {U α : Type*} [Quiver U] [Fintype U] [DecidableEq U]
    [∀ x y : U, Fintype (x ⟶ y)] [DecidableEq α] (c₀ : U → α) : U → Finset U :=
  Quiver.refinePartitionStep^[Fintype.card U * Fintype.card U] (Quiver.canonicalCode c₀)

/-- `Quiver.colorRefine c₀` is a partition-code. -/
theorem Quiver.isPartitionCode_colorRefine {U α : Type*} [Quiver U] [Fintype U] [DecidableEq U]
    [∀ x y : U, Fintype (x ⟶ y)] [DecidableEq α] (c₀ : U → α) :
    Quiver.IsPartitionCode (Quiver.colorRefine c₀) :=
  isPartitionCode_iterate_refinePartitionStep _ (Quiver.isPartitionCode_canonicalCode c₀) _

/-- `Quiver.colorRefine c₀` is a fixed point of `Quiver.refinePartitionStep`. -/
theorem Quiver.refinePartitionStep_colorRefine {U α : Type*} [Quiver U] [Fintype U]
    [DecidableEq U] [∀ x y : U, Fintype (x ⟶ y)] [DecidableEq α] (c₀ : U → α) :
    Quiver.refinePartitionStep (Quiver.colorRefine c₀) = Quiver.colorRefine c₀ := by
  rw [Quiver.colorRefine]
  rw [← Function.iterate_succ_apply' Quiver.refinePartitionStep]
  exact iterate_refinePartitionStep_fixed _ (Quiver.isPartitionCode_canonicalCode c₀)

/-- `Quiver.colorRefine c₀` refines the initial vertex coloring `c₀`. -/
theorem Quiver.eq_of_colorRefine_eq {U α : Type*} [Quiver U] [Fintype U] [DecidableEq U]
    [∀ x y : U, Fintype (x ⟶ y)] [DecidableEq α] (c₀ : U → α) {u v : U}
    (h : Quiver.colorRefine c₀ u = Quiver.colorRefine c₀ v) : c₀ u = c₀ v := by
  have hu : u ∈ Quiver.colorRefine c₀ v := h ▸ (Quiver.isPartitionCode_colorRefine c₀).1 u
  have hsub := iterate_refinePartitionStep_subset (Quiver.canonicalCode c₀)
    (Quiver.isPartitionCode_canonicalCode c₀) (Fintype.card U * Fintype.card U) v
  exact (Quiver.mem_canonicalCode c₀ v u).mp (hsub hu)

/-- The coloring produced by `Quiver.colorRefine c₀` is always balanced (in-equitable). -/
theorem Quiver.isBalancedColoring_colorRefine {U α : Type*} [Quiver U] [Fintype U]
    [DecidableEq U] [∀ x y : U, Fintype (x ⟶ y)] [DecidableEq α] (c₀ : U → α) :
    Quiver.IsBalancedColoring (Quiver.colorRefine c₀) := by
  rw [Quiver.isBalancedColoring_iff_inColorMultiset]
  intro u v huv
  have hstep : Quiver.refinePartitionStep (Quiver.colorRefine c₀) u =
      Quiver.refinePartitionStep (Quiver.colorRefine c₀) v := by
    rw [Quiver.refinePartitionStep_colorRefine c₀, huv]
  exact ((Quiver.refinePartitionStep_eq_iff (Quiver.colorRefine c₀) u v).mp hstep).2

/-- Any discrete in-fibration `φ : U ⥤q V` whose fibres refine `c₀` also refines
`Quiver.colorRefine c₀`. -/
theorem Prefunctor.IsInFibration.colorRefine_eq_of_obj_eq {U V α : Type*} [Quiver U] [Quiver V]
    [Fintype U] [DecidableEq U] [∀ x y : U, Fintype (x ⟶ y)] [DecidableEq α]
    {φ : U ⥤q V} (hφ : φ.IsInFibration) (c₀ : U → α)
    (hc : ∀ x y : U, φ.obj x = φ.obj y → c₀ x = c₀ y) {u v : U} (huv : φ.obj u = φ.obj v) :
    Quiver.colorRefine c₀ u = Quiver.colorRefine c₀ v := by
  have hiter : ∀ k u v, φ.obj u = φ.obj v →
      Quiver.refinePartitionStep^[k] (Quiver.canonicalCode c₀) u =
      Quiver.refinePartitionStep^[k] (Quiver.canonicalCode c₀) v := by
    intro k
    induction k with
    | zero =>
      intro u v huv
      simp only [Function.iterate_zero_apply, Quiver.canonicalCode_eq_iff]
      exact hc u v huv
    | succ k ih =>
      intro u v huv
      simp only [Function.iterate_succ_apply', Quiver.refinePartitionStep_eq_iff]
      refine ⟨ih u v huv, ?_⟩
      rw [Quiver.inColorMultiset_eq_iff]
      exact hφ.inColorCount_eq_of_obj_eq _ ih huv
  exact hiter _ u v huv

/-- Every colored discrete in-fibration `φ : U ⥤q V` collapses pairs of vertices that share the
same color under `Quiver.colorRefine c₀`. -/
theorem Prefunctor.IsColoredInFibration.colorRefine_eq {U V α : Type*} [Quiver U] [Quiver V]
    [Fintype U] [DecidableEq U] [∀ x y : U, Fintype (x ⟶ y)] [DecidableEq α]
    {cU : U → α} {cV : V → α} {φ : U ⥤q V} (hφ : φ.IsColoredInFibration cU cV)
    {u v : U} (huv : φ.obj u = φ.obj v) :
    Quiver.colorRefine cU u = Quiver.colorRefine cU v :=
  hφ.1.colorRefine_eq_of_obj_eq cU (fun x y hxy ↦ by rw [← hφ.2 x, ← hφ.2 y, hxy]) huv

/-- Induced vertex coloring on `Quiver.BalancedQuotient (Quiver.colorRefine c₀)` descending
from `c₀`. -/
noncomputable def Quiver.colorRefineQuotientColor {U α : Type*} [Quiver U]
    [Fintype U] [DecidableEq U] [∀ x y : U, Fintype (x ⟶ y)] [DecidableEq α] (c₀ : U → α) :
    Quiver.BalancedQuotient (Quiver.colorRefine c₀) → α :=
  fun X ↦ Quotient.lift c₀ (fun _ _ h ↦ Quiver.eq_of_colorRefine_eq c₀ h) X.toQuotient

/-- The quotient projection onto `Quiver.BalancedQuotient (Quiver.colorRefine c₀)` is a
colored discrete in-fibration. -/
theorem Quiver.BalancedQuotient.proj_colorRefine_isColoredInFibration {U α : Type*} [Quiver U]
    [Fintype U] [DecidableEq U] [∀ x y : U, Fintype (x ⟶ y)] [DecidableEq α] (c₀ : U → α) :
    (Quiver.BalancedQuotient.proj (Quiver.colorRefine c₀)
      (Quiver.isBalancedColoring_colorRefine c₀)).IsColoredInFibration
      c₀ (Quiver.colorRefineQuotientColor c₀) := by
  refine ⟨Quiver.BalancedQuotient.proj_isInFibration _ _, fun u ↦ ?_⟩
  simp [Quiver.colorRefineQuotientColor]

/-- **Coarsest balanced coloring property**: if `c : U → β` is any balanced coloring of `U`
that refines `c₀` (`∀ x y, c x = c y → c₀ x = c₀ y`), then `c u = c v` implies
`Quiver.colorRefine c₀ u = Quiver.colorRefine c₀ v`. -/
theorem Quiver.IsBalancedColoring.colorRefine_eq {U α β : Type*} [Quiver U] [Fintype U]
    [DecidableEq U] [∀ x y : U, Fintype (x ⟶ y)] [DecidableEq α] [DecidableEq β]
    {c₀ : U → α} {c : U → β} (hc : Quiver.IsBalancedColoring c)
    (href : ∀ x y : U, c x = c y → c₀ x = c₀ y) {u v : U} (huv : c u = c v) :
    Quiver.colorRefine c₀ u = Quiver.colorRefine c₀ v := by
  have hproj := Quiver.BalancedQuotient.proj_isInFibration c hc
  refine hproj.colorRefine_eq_of_obj_eq c₀ (fun x y hxy ↦ ?_) ?_
  · exact href x y ((Quiver.BalancedQuotient.proj_obj_eq_iff c hc x y).mp hxy)
  · exact (Quiver.BalancedQuotient.proj_obj_eq_iff c hc u v).mpr huv

/-- **Existential fibration characterization of color refinement**: two vertices of a finite
quiver `U` receive the same refined color under `Quiver.colorRefine c₀` if and only if there
exists a colored discrete in-fibration out of `(U, c₀)` mapping them to the same vertex. -/
theorem Quiver.colorRefine_eq_iff_exists_isColoredInFibration.{u, v₁} {U : Type u} {α : Type*}
    [Quiver.{v₁} U] [Fintype U] [DecidableEq U] [∀ x y : U, Fintype (x ⟶ y)] [DecidableEq α]
    (c₀ : U → α) (u v : U) :
    Quiver.colorRefine c₀ u = Quiver.colorRefine c₀ v ↔
      ∃ (V : Type u) (_ : Quiver.{max u v₁, u} V) (_ : Fintype V)
        (_ : ∀ x y : V, Fintype (x ⟶ y))
        (cV : V → α) (φ : U ⥤q V), φ.IsColoredInFibration c₀ cV ∧ φ.obj u = φ.obj v := by
  constructor
  · intro huv
    refine ⟨Quiver.BalancedQuotient (Quiver.colorRefine c₀),
      Quiver.BalancedQuotient.instQuiver (Quiver.colorRefine c₀), inferInstance,
      fun X Y ↦ Quiver.BalancedQuotient.instFintypeHom (Quiver.colorRefine c₀) X Y,
      Quiver.colorRefineQuotientColor c₀,
      Quiver.BalancedQuotient.proj (Quiver.colorRefine c₀)
        (Quiver.isBalancedColoring_colorRefine c₀),
      Quiver.BalancedQuotient.proj_colorRefine_isColoredInFibration c₀, ?_⟩
    exact (Quiver.BalancedQuotient.proj_obj_eq_iff _ _ u v).mpr huv
  · rintro ⟨V, _, _, _, cV, φ, hφ, huv⟩
    exact hφ.colorRefine_eq huv

/-- The uncolored **fibration coloring** of a finite quiver `U`, assigning each vertex `u : U`
its canonical fibre `Finset U` via color refinement from the constant coloring. -/
def Quiver.fibrationColor (U : Type*) [Quiver U] [Fintype U] [DecidableEq U]
    [∀ x y : U, Fintype (x ⟶ y)] : U → Finset U :=
  Quiver.colorRefine (fun _ : U ↦ ())

/-- The **fibration quotient** of a finite quiver `U`, collapsing each fibre of `U` to a single
vertex while preserving incoming arrow multiplicities. -/
abbrev Quiver.fibrationQuotient (U : Type*) [Quiver U] [Fintype U] [DecidableEq U]
    [∀ x y : U, Fintype (x ⟶ y)] :=
  Quiver.BalancedQuotient (Quiver.fibrationColor U)

/-- The canonical projection prefunctor `U ⥤q Quiver.fibrationQuotient U`. -/
noncomputable def Quiver.fibrationQuotientProj (U : Type*) [Quiver U] [Fintype U]
    [DecidableEq U] [∀ x y : U, Fintype (x ⟶ y)] :
    U ⥤q Quiver.fibrationQuotient U :=
  Quiver.BalancedQuotient.proj (Quiver.fibrationColor U)
    (Quiver.isBalancedColoring_colorRefine (fun _ : U ↦ ()))

/-- `Quiver.fibrationQuotientProj U` is a discrete in-fibration. -/
theorem Quiver.fibrationQuotientProj_isInFibration (U : Type*) [Quiver U] [Fintype U]
    [DecidableEq U] [∀ x y : U, Fintype (x ⟶ y)] :
    (Quiver.fibrationQuotientProj U).IsInFibration :=
  Quiver.BalancedQuotient.proj_isInFibration _ _

/-- `Quiver.fibrationQuotientProj U` is surjective on vertices. -/
theorem Quiver.fibrationQuotientProj_surjective (U : Type*) [Quiver U] [Fintype U]
    [DecidableEq U] [∀ x y : U, Fintype (x ⟶ y)] :
    Surjective (Quiver.fibrationQuotientProj U).obj :=
  Quiver.BalancedQuotient.proj_surjective _ _

/-- `Quiver.fibrationQuotientProj U` is a **fibration symmetry** (surjective minimal discrete
in-fibration): every discrete in-fibration out of `Quiver.fibrationQuotient U` is injective on
vertices. -/
theorem Quiver.fibrationQuotientProj_isFibrationSymmetry.{u, v} (U : Type u) [Quiver.{v} U]
    [Fintype U] [DecidableEq U] [∀ x y : U, Fintype (x ⟶ y)] :
    (Quiver.fibrationQuotientProj U).IsFibrationSymmetry := by
  refine ⟨Quiver.fibrationQuotientProj_isInFibration U,
    Quiver.fibrationQuotientProj_surjective U, fun W _ ψ hψ X Y hXY ↦ ?_⟩
  obtain ⟨u, rfl⟩ := Quiver.fibrationQuotientProj_surjective U X
  obtain ⟨v, rfl⟩ := Quiver.fibrationQuotientProj_surjective U Y
  have hcomp : ((Quiver.fibrationQuotientProj U) ⋙q ψ).IsInFibration :=
    (Quiver.fibrationQuotientProj_isInFibration U).comp hψ
  have huv : ((Quiver.fibrationQuotientProj U) ⋙q ψ).obj u =
      ((Quiver.fibrationQuotientProj U) ⋙q ψ).obj v := hXY
  have hfib : Quiver.fibrationColor U u = Quiver.fibrationColor U v :=
    hcomp.colorRefine_eq_of_obj_eq (fun _ : U ↦ ()) (fun _ _ _ ↦ rfl) huv
  exact (Quiver.BalancedQuotient.proj_obj_eq_iff _ _ u v).mpr hfib

/-- Any colored discrete in-fibration from a finite quiver to itself preserves `Quiver.colorRefine`
on every vertex. -/
theorem Prefunctor.IsColoredInFibration.colorRefine_obj_eq_self {U α : Type*} [Quiver U]
    [Fintype U] [DecidableEq U] [∀ x y : U, Fintype (x ⟶ y)] [DecidableEq α] {c₀ : U → α}
    {φ : U ⥤q U} (hφ : φ.IsColoredInFibration c₀ c₀) (u : U) :
    Quiver.colorRefine c₀ (φ.obj u) = Quiver.colorRefine c₀ u := by
  have hiter : ∀ k : ℕ, ∀ x : U,
      Quiver.refinePartitionStep^[k] (Quiver.canonicalCode c₀) (φ.obj x) =
        Quiver.refinePartitionStep^[k] (Quiver.canonicalCode c₀) x := by
    intro k
    induction k with
    | zero =>
      intro x
      exact (Quiver.canonicalCode_eq_iff c₀ (φ.obj x) x).mpr (hφ.2 x)
    | succ k ih =>
      intro x
      set Pk := Quiver.refinePartitionStep^[k] (Quiver.canonicalCode c₀)
      simp only [Function.iterate_succ_apply', Quiver.refinePartitionStep_eq_iff]
      refine ⟨ih x, (Quiver.inColorMultiset_eq_iff Pk (φ.obj x) x).mpr fun a ↦ ?_⟩
      rw [Quiver.inColorCount_eq_card_costar, Quiver.inColorCount_eq_card_costar]
      symm
      refine Finset.card_bij (fun p _ ↦ hφ.1.costarEquiv x p) (fun p hp ↦ ?_)
        (fun _ _ _ _ h ↦ (hφ.1.costarEquiv x).injective h) (fun q hq ↦ ?_)
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
        rwa [Prefunctor.IsInFibration.costarEquiv_apply, Prefunctor.costar_apply, ih p.1]
      · refine ⟨(hφ.1.costarEquiv x).symm q, ?_, (hφ.1.costarEquiv x).apply_symm_apply q⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
        have hfst : φ.obj ((hφ.1.costarEquiv x).symm q).1 = q.1 :=
          congrArg Sigma.fst (hφ.1.costarEquiv_symm_apply x q)
        rwa [← ih ((hφ.1.costarEquiv x).symm q).1, hfst]
  exact hiter _ u

/-- Any discrete in-fibration from a finite quiver to itself preserves `Quiver.fibrationColor`. -/
theorem Prefunctor.IsInFibration.fibrationColor_obj_eq_self {U : Type*} [Quiver U] [Fintype U]
    [DecidableEq U] [∀ x y : U, Fintype (x ⟶ y)] {φ : U ⥤q U} (hφ : φ.IsInFibration) (u : U) :
    Quiver.fibrationColor U (φ.obj u) = Quiver.fibrationColor U u :=
  Prefunctor.IsColoredInFibration.colorRefine_obj_eq_self ⟨hφ, fun _ ↦ rfl⟩ u

end ColorRefinement

/-! ### 5. Private Non-Vacuity Check -/

section NonVacuity

private structure NonVacuousTotal where
  val : Fin 4
  deriving DecidableEq

private structure NonVacuousBase where
  val : Fin 2
  deriving DecidableEq

private instance instFintypeNonVacuousTotal : Fintype NonVacuousTotal :=
  Fintype.ofEquiv (Fin 4) ⟨NonVacuousTotal.mk, NonVacuousTotal.val, fun _ ↦ rfl, fun _ ↦ rfl⟩

private instance instFintypeNonVacuousBase : Fintype NonVacuousBase :=
  Fintype.ofEquiv (Fin 2) ⟨NonVacuousBase.mk, NonVacuousBase.val, fun _ ↦ rfl, fun _ ↦ rfl⟩

private def nonVacuousTotalAdj : Fin 4 → Fin 4 → Bool
  | ⟨0, _⟩, ⟨0, _⟩ => true
  | ⟨2, _⟩, ⟨2, _⟩ => true
  | ⟨1, _⟩, ⟨0, _⟩ => true
  | ⟨3, _⟩, ⟨2, _⟩ => true
  | ⟨0, _⟩, ⟨1, _⟩ => true
  | ⟨2, _⟩, ⟨3, _⟩ => true
  | _, _ => false

private def nonVacuousBaseAdj : Fin 2 → Fin 2 → Bool
  | ⟨0, _⟩, ⟨0, _⟩ => true
  | ⟨1, _⟩, ⟨0, _⟩ => true
  | ⟨0, _⟩, ⟨1, _⟩ => true
  | _, _ => false

private instance instQuiverNonVacuousTotal : Quiver NonVacuousTotal where
  Hom x y := PLift (nonVacuousTotalAdj x.val y.val = true)

private instance instQuiverNonVacuousBase : Quiver NonVacuousBase where
  Hom x y := PLift (nonVacuousBaseAdj x.val y.val = true)

private noncomputable instance instFintypeHomNonVacuousTotal (x y : NonVacuousTotal) :
    Fintype (x ⟶ y) :=
  inferInstanceAs (Fintype (PLift (nonVacuousTotalAdj x.val y.val = true)))

private noncomputable instance instFintypeHomNonVacuousBase (x y : NonVacuousBase) :
    Fintype (x ⟶ y) :=
  inferInstanceAs (Fintype (PLift (nonVacuousBaseAdj x.val y.val = true)))

private def nonVacuousObj : NonVacuousTotal → NonVacuousBase
  | ⟨⟨0, _⟩⟩ => ⟨0⟩
  | ⟨⟨1, _⟩⟩ => ⟨1⟩
  | ⟨⟨2, _⟩⟩ => ⟨0⟩
  | ⟨⟨3, _⟩⟩ => ⟨1⟩

private lemma nonVacuous_map {x y : NonVacuousTotal} (h : nonVacuousTotalAdj x.val y.val = true) :
    nonVacuousBaseAdj (nonVacuousObj x).val (nonVacuousObj y).val = true := by
  rcases x with ⟨x⟩; rcases y with ⟨y⟩
  fin_cases x <;> fin_cases y <;> revert h <;> decide

private noncomputable def nonVacuousProj : NonVacuousTotal ⥤q NonVacuousBase where
  obj := nonVacuousObj
  map e := ⟨nonVacuous_map e.down⟩

private theorem nonVacuousProj_isFibrationSymmetry_and_not_injective :
    nonVacuousProj.IsFibrationSymmetry ∧ ¬ Injective nonVacuousProj.obj := by
  have hfib : nonVacuousProj.IsInFibration := by
    intro ⟨v⟩
    constructor
    · rintro ⟨⟨u₁⟩, ⟨e₁⟩⟩ ⟨⟨u₂⟩, ⟨e₂⟩⟩ h
      simp only [Prefunctor.costar_apply, Sigma.mk.inj_iff, nonVacuousProj] at h
      have hobj : (nonVacuousObj ⟨u₁⟩).val = (nonVacuousObj ⟨u₂⟩).val :=
        congrArg NonVacuousBase.val h.1
      clear h
      have hu : u₁ = u₂ := by
        fin_cases v <;> fin_cases u₁ <;> fin_cases u₂
        all_goals first | rfl | (exfalso; revert e₁ e₂ hobj; decide)
      subst hu; rfl
    · rintro ⟨⟨b⟩, ⟨a⟩⟩
      fin_cases v <;> fin_cases b
      · exact ⟨⟨⟨0⟩, ⟨rfl⟩⟩, rfl⟩
      · exact ⟨⟨⟨1⟩, ⟨rfl⟩⟩, rfl⟩
      · exact ⟨⟨⟨0⟩, ⟨rfl⟩⟩, rfl⟩
      · exact False.elim (Bool.noConfusion a)
      · exact ⟨⟨⟨2⟩, ⟨rfl⟩⟩, rfl⟩
      · exact ⟨⟨⟨3⟩, ⟨rfl⟩⟩, rfl⟩
      · exact ⟨⟨⟨2⟩, ⟨rfl⟩⟩, rfl⟩
      · exact False.elim (Bool.noConfusion a)
  have hsurj : Surjective nonVacuousProj.obj := fun ⟨b⟩ ↦ by
    fin_cases b
    exacts [⟨⟨0⟩, rfl⟩, ⟨⟨1⟩, rfl⟩]
  refine ⟨⟨hfib, hsurj, fun W _ ψ hψ ⟨x⟩ ⟨y⟩ hxy ↦ ?_⟩, fun hinj ↦ ?_⟩
  · have hcard : Fintype.card (Quiver.Costar (⟨x⟩ : NonVacuousBase)) =
        Fintype.card (Quiver.Costar (⟨y⟩ : NonVacuousBase)) :=
      Fintype.card_congr (hψ.costarEquivOfObjEq hxy)
    fin_cases x <;> fin_cases y
    all_goals first | rfl | (exfalso; revert hcard; decide)
  · have h02 : (⟨0⟩ : NonVacuousTotal) = ⟨2⟩ := hinj rfl
    exact absurd (congrArg NonVacuousTotal.val h02) (by decide)

end NonVacuity


