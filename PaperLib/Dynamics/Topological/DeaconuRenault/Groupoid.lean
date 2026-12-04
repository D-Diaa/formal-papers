module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Group.Action.Pi
public import Mathlib.CategoryTheory.Groupoid
public import Mathlib.Topology.Bases
public import Mathlib.Topology.Compactness.LocallyCompact
public import Mathlib.Topology.IsLocalHomeomorph
public import TauCeti.Topology.CategoryTheory.Groupoid.Basic

import Mathlib.Algebra.Group.Pi.Lemmas
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases

/-!
# Deaconu–Renault Groupoids of Commuting Local Homeomorphisms

Given a topological space `X` carrying an additive action `[AddAction (Fin d → ℕ) X]` whose
coordinate generators act by local homeomorphisms (`PaperLib.Dynamics.IsLocalHomeomorphAddAction`),
we construct the Deaconu–Renault groupoid `PaperLib.Dynamics.DeaconuRenaultObj d X` of Renault and
Deaconu, equip its total arrow space `Quiver.Total (DeaconuRenaultObj d X)` with the cylinder-set
topology, and prove that it is a topological groupoid (`TauCeti.IsTopologicalGroupoid`), étale,
Hausdorff when `X` is Hausdorff, and locally compact when `X` is locally compact.

## Main declarations

- `PaperLib.Dynamics.IsLocalHomeomorphAddAction`, `PaperLib.Dynamics.isLocalHomeomorph_vadd`,
  `PaperLib.Dynamics.addActionOfIterate`,
  `PaperLib.Dynamics.isLocalHomeomorphAddAction_of_isLocalHomeomorph`:
  $\mathbb{N}^d$-actions by commuting local homeomorphisms and the single-transformation case.
- `PaperLib.Dynamics.DeaconuRenaultObj`, `PaperLib.Dynamics.natToIntTuple`,
  `PaperLib.Dynamics.instGroupoidDeaconuRenaultObj`: the groupoid `G_T` with arrows
  `(y, k, x)` satisfying `k = m - n` and `m +ᵥ x = n +ᵥ y`.
- `PaperLib.Dynamics.DeaconuRenaultObj.objHomeomorph`, `PaperLib.Dynamics.deaconuRenaultCylinder`,
  `PaperLib.Dynamics.deaconuRenaultBasis`,
  `PaperLib.Dynamics.isTopologicalBasis_deaconuRenaultCylinder`:
  object and total-arrow topologies via cylinder sets forming a topological basis.
- `PaperLib.Dynamics.instIsTopologicalGroupoidDeaconuRenaultObj`,
  `PaperLib.Dynamics.isLocalHomeomorph_source_deaconuRenaultObj`,
  `PaperLib.Dynamics.isLocalHomeomorph_target_deaconuRenaultObj`,
  `PaperLib.Dynamics.instT2SpaceTotalDeaconuRenaultObj`,
  `PaperLib.Dynamics.instLocallyCompactSpaceTotalDeaconuRenaultObj`:
  locally compact Hausdorff étale topological groupoid structure.
- `PaperLib.Dynamics.deaconuRenaultCocycle`, `PaperLib.Dynamics.continuous_deaconuRenaultCocycle`,
  `PaperLib.Dynamics.deaconuRenaultCocycle_comp`, `PaperLib.Dynamics.deaconuRenaultCocycle_inv`:
  the canonical continuous $\mathbb{Z}^d$-valued cocycle.
- `PaperLib.Dynamics.oneSidedBernoulliShift`,
  `PaperLib.Dynamics.isLocalHomeomorph_oneSidedBernoulliShift`:
  the one-sided Bernoulli shift on `ℕ → Bool` as a $2$-to-$1$ local homeomorphism.

## References

- V. Deaconu, *Groupoids Associated with Endomorphisms*, Transactions of the American Mathematical
  Society (1995), DOI: `10.1090/s0002-9947-1995-1233967-5`.
- J. Renault, *Cuntz-like algebras* (1999).
- J. Renault, *A Groupoid Approach to C*-Algebras*, Lecture Notes in Mathematics, Springer (1980),
  DOI: `10.1007/bfb0091072`.
-/

public section

open CategoryTheory Set Topology

namespace PaperLib.Dynamics

/-! ### Commuting local homeomorphism actions -/

section LocalHomeomorphAddAction

/-- An additive `Fin d → ℕ` action on a topological space `X` acts by local homeomorphisms if
each standard coordinate generator `Pi.single i 1` acts as a local homeomorphism. -/
class IsLocalHomeomorphAddAction (d : ℕ) (X : Type*) [TopologicalSpace X]
    [AddAction (Fin d → ℕ) X] : Prop where
  /-- Each coordinate generator acts on `X` by a local homeomorphism. -/
  isLocalHomeomorph_single :
    ∀ i : Fin d, IsLocalHomeomorph (fun x : X ↦ (Pi.single i 1 : Fin d → ℕ) +ᵥ x)

/-- Unfolding characterization of `PaperLib.Dynamics.IsLocalHomeomorphAddAction`. -/
theorem isLocalHomeomorphAddAction_iff (d : ℕ) (X : Type*) [TopologicalSpace X]
    [AddAction (Fin d → ℕ) X] :
    IsLocalHomeomorphAddAction d X ↔
      ∀ i : Fin d, IsLocalHomeomorph (fun x : X ↦ (Pi.single i 1 : Fin d → ℕ) +ᵥ x) :=
  ⟨fun h ↦ h.isLocalHomeomorph_single, fun h ↦ ⟨h⟩⟩

private lemma isLocalHomeomorph_iterate {X : Type*} [TopologicalSpace X] {f : X → X}
    (hf : IsLocalHomeomorph f) : ∀ k : ℕ, IsLocalHomeomorph (f^[k])
  | 0 => (Homeomorph.refl X).isLocalHomeomorph
  | k + 1 => by
      simpa only [Function.iterate_succ'] using hf.comp (isLocalHomeomorph_iterate hf k)

private lemma vadd_piSingle_eq_iterate {d : ℕ} {X : Type*} [AddAction (Fin d → ℕ) X]
    (i : Fin d) (k : ℕ) (x : X) :
    (Pi.single i k : Fin d → ℕ) +ᵥ x =
      (fun y : X ↦ (Pi.single i 1 : Fin d → ℕ) +ᵥ y)^[k] x := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
      rw [Pi.single_add, add_vadd, ih, ← Function.iterate_succ_apply]

/-- Every element of `Fin d → ℕ` in an `IsLocalHomeomorphAddAction` acts by a local
homeomorphism. -/
theorem isLocalHomeomorph_vadd {d : ℕ} {X : Type*} [TopologicalSpace X]
    [AddAction (Fin d → ℕ) X] [IsLocalHomeomorphAddAction d X] (m : Fin d → ℕ) :
    IsLocalHomeomorph (fun x : X ↦ m +ᵥ x) := by
  have hsum : ∀ s : Finset (Fin d),
      IsLocalHomeomorph (fun x : X ↦ (∑ i ∈ s, (Pi.single i (m i) : Fin d → ℕ)) +ᵥ x) := by
    intro s
    classical
    induction s using Finset.induction with
    | empty =>
        simpa [Function.id_def] using (Homeomorph.refl X).isLocalHomeomorph
    | @insert i s hi ih =>
        have hsing_eq :
            (fun x : X ↦ (Pi.single i (m i) : Fin d → ℕ) +ᵥ x) =
              (fun y : X ↦ (Pi.single i 1 : Fin d → ℕ) +ᵥ y)^[m i] :=
          funext (vadd_piSingle_eq_iterate i (m i))
        have hsing : IsLocalHomeomorph (fun x : X ↦ (Pi.single i (m i) : Fin d → ℕ) +ᵥ x) := by
          rw [hsing_eq]
          exact isLocalHomeomorph_iterate
            (IsLocalHomeomorphAddAction.isLocalHomeomorph_single (d := d) (X := X) i) (m i)
        simp_rw [Finset.sum_insert hi, add_vadd]
        exact hsing.comp ih
  simpa only [Finset.univ_sum_single] using hsum Finset.univ

/-- An additive `Fin d → ℕ` action acts by coordinatewise local homeomorphisms if and only if
every groupoid-time tuple `m : Fin d → ℕ` acts by a local homeomorphism. -/
theorem isLocalHomeomorphAddAction_iff_forall (d : ℕ) (X : Type*) [TopologicalSpace X]
    [AddAction (Fin d → ℕ) X] :
    IsLocalHomeomorphAddAction d X ↔ ∀ m : Fin d → ℕ, IsLocalHomeomorph (fun x : X ↦ m +ᵥ x) :=
  ⟨fun _ m ↦ isLocalHomeomorph_vadd m, fun h ↦ ⟨fun i ↦ h (Pi.single i 1)⟩⟩

/-- Continuity of translation by any fixed tuple `m : Fin d → ℕ`. -/
@[fun_prop]
theorem continuous_vadd_const {d : ℕ} {X : Type*} [TopologicalSpace X]
    [AddAction (Fin d → ℕ) X] [IsLocalHomeomorphAddAction d X] (m : Fin d → ℕ) :
    Continuous (fun x : X ↦ m +ᵥ x) :=
  (isLocalHomeomorph_vadd m).continuous

/-- The `Fin 1 → ℕ` action generated by the iterates of a single map `T : X → X`. -/
@[expose, instance_reducible]
def addActionOfIterate {X : Type*} (T : X → X) : AddAction (Fin 1 → ℕ) X where
  vadd m x := T^[m 0] x
  zero_vadd x := by
    change T^[((0 : Fin 1 → ℕ) 0)] x = x
    simp
  add_vadd m n x := by
    change T^[((m + n) 0)] x = T^[m 0] (T^[n 0] x)
    rw [Pi.add_apply, Function.iterate_add_apply]

/-- Pointwise evaluation of `PaperLib.Dynamics.addActionOfIterate`. -/
theorem addActionOfIterate_vadd {X : Type*} (T : X → X) (m : Fin 1 → ℕ) (x : X) :
    @VAdd.vadd (Fin 1 → ℕ) X (addActionOfIterate T).toVAdd m x = T^[m 0] x :=
  rfl

/-- Iterates of a single local homeomorphism `T` define an `IsLocalHomeomorphAddAction` for
`d = 1`. -/
theorem isLocalHomeomorphAddAction_of_isLocalHomeomorph {X : Type*} [TopologicalSpace X]
    {T : X → X} (hT : IsLocalHomeomorph T) :
    @IsLocalHomeomorphAddAction 1 X _ (addActionOfIterate T) := by
  let _ : AddAction (Fin 1 → ℕ) X := addActionOfIterate T
  refine ⟨fun i ↦ ?_⟩
  have heq : (fun x : X ↦ (Pi.single i 1 : Fin 1 → ℕ) +ᵥ x) = T := by
    fin_cases i
    funext x
    change T^[((Pi.single (0 : Fin 1) 1 : Fin 1 → ℕ) 0)] x = T x
    simp
  rw [heq]
  exact hT

end LocalHomeomorphAddAction

/-! ### Objects, morphisms, and groupoid structure -/

section GroupoidStructure

/-- Objects of the Deaconu–Renault groupoid associated to a `Fin d → ℕ` action on `X`. -/
@[ext]
structure DeaconuRenaultObj (d : ℕ) (X : Type*) [AddAction (Fin d → ℕ) X] where
  /-- Underlying point of `X`. -/
  val : X

/-- Canonical coercion from `Fin d → ℕ` to `Fin d → ℤ`. -/
@[expose]
def natToIntTuple {d : ℕ} (m : Fin d → ℕ) : Fin d → ℤ :=
  fun i ↦ (m i : ℤ)

/-- Coordinate evaluation of `PaperLib.Dynamics.natToIntTuple`. -/
@[simp, grind =]
theorem natToIntTuple_apply {d : ℕ} (m : Fin d → ℕ) (i : Fin d) :
    natToIntTuple m i = (m i : ℤ) :=
  rfl

/-- `natToIntTuple` preserves zero. -/
@[simp]
theorem natToIntTuple_zero {d : ℕ} : natToIntTuple (0 : Fin d → ℕ) = 0 := by
  ext i
  simp

/-- `natToIntTuple` preserves addition. -/
@[simp]
theorem natToIntTuple_add {d : ℕ} (m n : Fin d → ℕ) :
    natToIntTuple (m + n) = natToIntTuple m + natToIntTuple n := by
  ext i
  simp

/-- `natToIntTuple` is injective. -/
theorem natToIntTuple_injective {d : ℕ} : Function.Injective (natToIntTuple (d := d)) := by
  intro m n h
  ext i
  exact Nat.cast_injective (congr_fun h i)

private lemma add_eq_of_natToIntTuple_sub_eq {d : ℕ} {m₁ n₁ m₂ n₂ : Fin d → ℕ}
    (h : natToIntTuple m₁ - natToIntTuple n₁ = natToIntTuple m₂ - natToIntTuple n₂) :
    m₁ + n₂ = m₂ + n₁ := by
  ext i
  have hi := congr_fun h i
  simp only [Pi.sub_apply, natToIntTuple_apply] at hi
  simp only [Pi.add_apply]
  omega

private lemma add_add_eq_of_natToIntTuple_sub_eq_add {d : ℕ} {m n m₁ n₁ m₂ n₂ : Fin d → ℕ}
    (h : natToIntTuple m - natToIntTuple n =
      (natToIntTuple m₂ - natToIntTuple n₂) + (natToIntTuple m₁ - natToIntTuple n₁)) :
    m + n₁ + n₂ = n + m₁ + m₂ := by
  ext i
  have hi := congr_fun h i
  simp only [Pi.add_apply, Pi.sub_apply, natToIntTuple_apply] at hi ⊢
  omega

/-- Categorical and groupoid structure on `DeaconuRenaultObj d X`, where morphisms `y ⟶ x` are
cocycle differences `k = m - n` witnessing `m +ᵥ x.val = n +ᵥ y.val`. -/
instance instGroupoidDeaconuRenaultObj (d : ℕ) (X : Type*) [AddAction (Fin d → ℕ) X] :
    Groupoid.{0} (DeaconuRenaultObj d X) where
  Hom y x := {k : Fin d → ℤ //
    ∃ m n : Fin d → ℕ, natToIntTuple m - natToIntTuple n = k ∧ m +ᵥ x.val = n +ᵥ y.val}
  id y := ⟨0, 0, 0, by simp, rfl⟩
  comp {z y x} f g := ⟨g.1 + f.1, by
    rcases f.2 with ⟨m₁, n₁, h₁, hv₁⟩
    rcases g.2 with ⟨m₂, n₂, h₂, hv₂⟩
    refine ⟨m₁ + m₂, n₁ + n₂, ?_, ?_⟩
    · simp only [natToIntTuple_add, ← h₁, ← h₂]
      abel
    · calc
        (m₁ + m₂) +ᵥ x.val = m₁ +ᵥ (m₂ +ᵥ x.val) := add_vadd m₁ m₂ x.val
        _ = m₁ +ᵥ (n₂ +ᵥ y.val) := by rw [hv₂]
        _ = (m₁ + n₂) +ᵥ y.val := (add_vadd m₁ n₂ y.val).symm
        _ = (n₂ + m₁) +ᵥ y.val := by rw [add_comm m₁ n₂]
        _ = n₂ +ᵥ (m₁ +ᵥ y.val) := add_vadd n₂ m₁ y.val
        _ = n₂ +ᵥ (n₁ +ᵥ z.val) := by rw [hv₁]
        _ = (n₂ + n₁) +ᵥ z.val := (add_vadd n₂ n₁ z.val).symm
        _ = (n₁ + n₂) +ᵥ z.val := by rw [add_comm n₂ n₁]⟩
  inv {y x} f := ⟨-f.1, by
    rcases f.2 with ⟨m, n, h, hv⟩
    refine ⟨n, m, ?_, hv.symm⟩
    simp only [← h, neg_sub]⟩
  id_comp f := Subtype.ext (add_zero _)
  comp_id f := Subtype.ext (zero_add _)
  assoc f g h := Subtype.ext (add_assoc h.1 g.1 f.1).symm
  inv_comp f := Subtype.ext (add_neg_cancel _)
  comp_inv f := Subtype.ext (neg_add_cancel _)

namespace DeaconuRenaultObj

variable {d : ℕ} {X : Type*} [AddAction (Fin d → ℕ) X]

/-- Extensionality for morphisms in `DeaconuRenaultObj d X`. -/
@[ext]
theorem hom_ext {y x : DeaconuRenaultObj d X} {f g : y ⟶ x} (h : f.1 = g.1) : f = g :=
  Subtype.ext h

/-- The cocycle value of the identity morphism is zero. -/
@[simp]
theorem id_val (y : DeaconuRenaultObj d X) : (𝟙 y : y ⟶ y).1 = 0 :=
  rfl

/-- Composition of morphisms adds their cocycle values. -/
@[simp]
theorem comp_val {z y x : DeaconuRenaultObj d X} (f : z ⟶ y) (g : y ⟶ x) :
    (f ≫ g).1 = g.1 + f.1 :=
  rfl

/-- Inversion of a morphism negates its cocycle value. -/
@[simp]
theorem inv_val {y x : DeaconuRenaultObj d X} (f : y ⟶ x) : (inv f).1 = -f.1 := by
  rw [← Groupoid.inv_eq_inv]
  rfl

/-- The cocycle value of `eqToHom` is zero. -/
@[simp]
theorem eqToHom_val {y x : DeaconuRenaultObj d X} (h : y = x) : (eqToHom h).1 = 0 := by
  subst h
  rfl

private lemma total_ext {a b : Quiver.Total (DeaconuRenaultObj d X)}
    (hl : a.left.val = b.left.val) (hr : a.right.val = b.right.val)
    (hh : a.hom.1 = b.hom.1) : a = b := by
  rcases a with ⟨⟨al⟩, ⟨ar⟩, ⟨ak, ah⟩⟩
  rcases b with ⟨⟨bl⟩, ⟨br⟩, ⟨bk, bh⟩⟩
  dsimp only at hl hr hh
  subst hl hr hh
  rfl

end DeaconuRenaultObj

end GroupoidStructure

/-! ### Object topology, cylinder sets, and arrow-space basis -/

section CylinderTopology

/-- The object topology on `DeaconuRenaultObj d X`, induced from `X` via `val`. -/
instance instTopologicalSpaceDeaconuRenaultObj (d : ℕ) (X : Type*)
    [TopologicalSpace X] [AddAction (Fin d → ℕ) X] :
    TopologicalSpace (DeaconuRenaultObj d X) :=
  TopologicalSpace.induced DeaconuRenaultObj.val inferInstance

/-- Homeomorphism identifying the object space `DeaconuRenaultObj d X` with `X`. -/
@[expose]
def DeaconuRenaultObj.objHomeomorph (d : ℕ) (X : Type*)
    [TopologicalSpace X] [AddAction (Fin d → ℕ) X] :
    DeaconuRenaultObj d X ≃ₜ X :=
  (Equiv.mk DeaconuRenaultObj.val DeaconuRenaultObj.mk (fun _ ↦ rfl)
    (fun _ ↦ rfl)).toHomeomorphOfIsInducing ⟨rfl⟩

/-- The object homeomorphism reads the underlying point of `DeaconuRenaultObj d X`. -/
@[simp]
theorem DeaconuRenaultObj.objHomeomorph_apply {d : ℕ} {X : Type*}
    [TopologicalSpace X] [AddAction (Fin d → ℕ) X] (x : DeaconuRenaultObj d X) :
    DeaconuRenaultObj.objHomeomorph d X x = x.val :=
  rfl

/-- The inverse object homeomorphism wraps a point of `X` into `DeaconuRenaultObj d X`. -/
@[simp]
theorem DeaconuRenaultObj.objHomeomorph_symm_apply {d : ℕ} {X : Type*}
    [TopologicalSpace X] [AddAction (Fin d → ℕ) X] (x : X) :
    (DeaconuRenaultObj.objHomeomorph d X).symm x = ⟨x⟩ :=
  rfl

/-- The object space of the Deaconu–Renault groupoid is Hausdorff when `X` is. -/
instance instT2SpaceDeaconuRenaultObj (d : ℕ) (X : Type*)
    [TopologicalSpace X] [T2Space X] [AddAction (Fin d → ℕ) X] :
    T2Space (DeaconuRenaultObj d X) :=
  (DeaconuRenaultObj.objHomeomorph d X).symm.t2Space

/-- A cylinder set `Z(U, m, n, V)` in the total arrow space of the Deaconu–Renault groupoid,
consisting of arrows from `V` to `U` with cocycle `m - n` and `m +ᵥ x = n +ᵥ y`. -/
@[expose]
def deaconuRenaultCylinder {d : ℕ} {X : Type*} [AddAction (Fin d → ℕ) X]
    (U : Set X) (m n : Fin d → ℕ) (V : Set X) :
    Set (Quiver.Total (DeaconuRenaultObj d X)) :=
  {a | a.right.val ∈ U ∧ a.left.val ∈ V ∧
    natToIntTuple m - natToIntTuple n = a.hom.1 ∧ m +ᵥ a.right.val = n +ᵥ a.left.val}

/-- Definitional unfolding of `PaperLib.Dynamics.deaconuRenaultCylinder`. -/
theorem deaconuRenaultCylinder_def {d : ℕ} {X : Type*} [AddAction (Fin d → ℕ) X]
    (U : Set X) (m n : Fin d → ℕ) (V : Set X) :
    deaconuRenaultCylinder U m n V =
      {a : Quiver.Total (DeaconuRenaultObj d X) |
        a.right.val ∈ U ∧ a.left.val ∈ V ∧
          natToIntTuple m - natToIntTuple n = a.hom.1 ∧
            m +ᵥ a.right.val = n +ᵥ a.left.val} :=
  rfl

/-- Membership characterization for `PaperLib.Dynamics.deaconuRenaultCylinder`. -/
@[grind =]
theorem mem_deaconuRenaultCylinder_iff {d : ℕ} {X : Type*} [AddAction (Fin d → ℕ) X]
    {U V : Set X} {m n : Fin d → ℕ} {a : Quiver.Total (DeaconuRenaultObj d X)} :
    a ∈ deaconuRenaultCylinder U m n V ↔
      a.right.val ∈ U ∧ a.left.val ∈ V ∧
        natToIntTuple m - natToIntTuple n = a.hom.1 ∧ m +ᵥ a.right.val = n +ᵥ a.left.val :=
  Iff.rfl

/-- Collection of open cylinder sets generating the Deaconu–Renault arrow-space topology. -/
@[expose]
def deaconuRenaultBasis (d : ℕ) (X : Type*) [TopologicalSpace X] [AddAction (Fin d → ℕ) X] :
    Set (Set (Quiver.Total (DeaconuRenaultObj d X))) :=
  {S | ∃ U V m n, IsOpen U ∧ IsOpen V ∧ S = deaconuRenaultCylinder U m n V}

/-- Membership characterization for `PaperLib.Dynamics.deaconuRenaultBasis`. -/
theorem mem_deaconuRenaultBasis_iff {d : ℕ} {X : Type*} [TopologicalSpace X]
    [AddAction (Fin d → ℕ) X] {S : Set (Quiver.Total (DeaconuRenaultObj d X))} :
    S ∈ deaconuRenaultBasis d X ↔
      ∃ U V m n, IsOpen U ∧ IsOpen V ∧ S = deaconuRenaultCylinder U m n V :=
  Iff.rfl

/-- Topology on the total arrow space `Quiver.Total (DeaconuRenaultObj d X)` generated by open
cylinder sets. -/
instance instTopologicalSpaceTotalDeaconuRenaultObj (d : ℕ) (X : Type*)
    [TopologicalSpace X] [AddAction (Fin d → ℕ) X] :
    TopologicalSpace (Quiver.Total (DeaconuRenaultObj d X)) :=
  TopologicalSpace.generateFrom (deaconuRenaultBasis d X)

/-- Every cylinder `deaconuRenaultCylinder U m n V` with `U, V` open is open in the arrow space. -/
theorem isOpen_deaconuRenaultCylinder {d : ℕ} {X : Type*} [TopologicalSpace X]
    [AddAction (Fin d → ℕ) X] {U V : Set X} (hU : IsOpen U) (hV : IsOpen V) (m n : Fin d → ℕ) :
    IsOpen (deaconuRenaultCylinder U m n V) :=
  TopologicalSpace.GenerateOpen.basic _ ⟨U, V, m, n, hU, hV, rfl⟩

/-- **The open cylinder sets form a topological basis** on `Quiver.Total (DeaconuRenaultObj d X)`
whenever each generator acts as a local homeomorphism. -/
theorem isTopologicalBasis_deaconuRenaultCylinder {d : ℕ} {X : Type*} [TopologicalSpace X]
    [AddAction (Fin d → ℕ) X] [IsLocalHomeomorphAddAction d X] :
    TopologicalSpace.IsTopologicalBasis (deaconuRenaultBasis d X) where
  exists_subset_inter := by
    rintro _ ⟨U₁, V₁, m₁, n₁, hU₁, hV₁, rfl⟩ _ ⟨U₂, V₂, m₂, n₂, hU₂, hV₂, rfl⟩ a ⟨ha₁, ha₂⟩
    rw [mem_deaconuRenaultCylinder_iff] at ha₁ ha₂
    rcases ha₁ with ⟨haU₁, haV₁, hk₁, hv₁⟩
    rcases ha₂ with ⟨haU₂, haV₂, hk₂, hv₂⟩
    have hm_rel : m₁ + n₂ = m₂ + n₁ :=
      add_eq_of_natToIntTuple_sub_eq (hk₁.trans hk₂.symm)
    obtain ⟨W₂, hW₂o, hW₂p, hW₂inj⟩ :=
      (isLocalHomeomorph_vadd (X := X) m₂).isLocallyInjective (m₁ +ᵥ a.right.val)
    obtain ⟨W₁, hW₁o, hW₁p, hW₁inj⟩ :=
      (isLocalHomeomorph_vadd (X := X) m₁).isLocallyInjective (m₂ +ᵥ a.right.val)
    let U₃ : Set X :=
      U₁ ∩ U₂ ∩ (fun z : X ↦ m₁ +ᵥ z) ⁻¹' W₂ ∩ (fun z : X ↦ m₂ +ᵥ z) ⁻¹' W₁
    let V₃ : Set X :=
      V₁ ∩ V₂ ∩ (fun z : X ↦ n₁ +ᵥ z) ⁻¹' W₂ ∩ (fun z : X ↦ n₂ +ᵥ z) ⁻¹' W₁
    have hU₃ : IsOpen U₃ :=
      ((hU₁.inter hU₂).inter (hW₂o.preimage (continuous_vadd_const m₁))).inter
        (hW₁o.preimage (continuous_vadd_const m₂))
    have hV₃ : IsOpen V₃ :=
      ((hV₁.inter hV₂).inter (hW₂o.preimage (continuous_vadd_const n₁))).inter
        (hW₁o.preimage (continuous_vadd_const n₂))
    refine ⟨deaconuRenaultCylinder U₃ (m₁ + m₂) (n₁ + m₂) V₃,
      ⟨U₃, V₃, m₁ + m₂, n₁ + m₂, hU₃, hV₃, rfl⟩, ?_, ?_⟩
    · refine mem_deaconuRenaultCylinder_iff.mpr
        ⟨⟨⟨⟨haU₁, haU₂⟩, hW₂p⟩, hW₁p⟩, ⟨⟨⟨haV₁, haV₂⟩, ?_⟩, ?_⟩, ?_, ?_⟩
      · simpa only [Set.mem_preimage, ← hv₁] using hW₂p
      · simpa only [Set.mem_preimage, ← hv₂] using hW₁p
      · simp only [natToIntTuple_add]
        rw [← hk₁]
        abel
      · calc
          (m₁ + m₂) +ᵥ a.right.val = m₂ +ᵥ (m₁ +ᵥ a.right.val) := by
            rw [add_comm m₁ m₂, add_vadd]
          _ = m₂ +ᵥ (n₁ +ᵥ a.left.val) := by rw [hv₁]
          _ = (n₁ + m₂) +ᵥ a.left.val := by
            rw [← add_vadd, add_comm m₂ n₁]
    · intro b hb
      rcases mem_deaconuRenaultCylinder_iff.mp hb with ⟨hbU, hbV, hbk, hbv⟩
      have hb_m₁ : m₁ +ᵥ b.right.val = n₁ +ᵥ b.left.val := by
        refine hW₂inj hbU.1.2 hbV.1.2 ?_
        calc
          m₂ +ᵥ (m₁ +ᵥ b.right.val) = (m₁ + m₂) +ᵥ b.right.val := by
            rw [← add_vadd, add_comm m₂ m₁]
          _ = (n₁ + m₂) +ᵥ b.left.val := hbv
          _ = m₂ +ᵥ (n₁ +ᵥ b.left.val) := by
            rw [add_comm n₁ m₂, add_vadd]
      have hb_m₂ : m₂ +ᵥ b.right.val = n₂ +ᵥ b.left.val := by
        refine hW₁inj hbU.2 hbV.2 ?_
        calc
          m₁ +ᵥ (m₂ +ᵥ b.right.val) = (m₁ + m₂) +ᵥ b.right.val := (add_vadd m₁ m₂ _).symm
          _ = (n₁ + m₂) +ᵥ b.left.val := hbv
          _ = (m₁ + n₂) +ᵥ b.left.val := by rw [add_comm n₁ m₂, ← hm_rel]
          _ = m₁ +ᵥ (n₂ +ᵥ b.left.val) := add_vadd m₁ n₂ _
      have hk_diff :
          natToIntTuple (m₁ + m₂) - natToIntTuple (n₁ + m₂) =
            natToIntTuple m₁ - natToIntTuple n₁ := by
        simp only [natToIntTuple_add]
        abel
      refine ⟨mem_deaconuRenaultCylinder_iff.mpr ⟨hbU.1.1.1, hbV.1.1.1, ?_, hb_m₁⟩,
        mem_deaconuRenaultCylinder_iff.mpr ⟨hbU.1.1.2, hbV.1.1.2, ?_, hb_m₂⟩⟩
      · exact hk_diff.symm.trans hbk
      · exact (hk₁.trans hk₂.symm).symm.trans (hk_diff.symm.trans hbk)
  sUnion_eq := by
    refine Set.eq_univ_of_forall fun a ↦ ?_
    rcases a.hom.2 with ⟨m, n, hk, hv⟩
    exact Set.mem_sUnion.mpr ⟨deaconuRenaultCylinder Set.univ m n Set.univ,
      ⟨Set.univ, Set.univ, m, n, isOpen_univ, isOpen_univ, rfl⟩,
      mem_deaconuRenaultCylinder_iff.mpr ⟨trivial, trivial, hk, hv⟩⟩
  eq_generateFrom := rfl

end CylinderTopology

/-! ### Continuous cocycle and topological groupoid structure -/

section TopologicalGroupoidAndCocycle

/-- The canonical $\mathbb{Z}^d$-valued $1$-cocycle on the Deaconu–Renault groupoid, reading the
degree `k = m - n` of each total arrow. -/
@[expose]
def deaconuRenaultCocycle {d : ℕ} {X : Type*} [AddAction (Fin d → ℕ) X]
    (a : Quiver.Total (DeaconuRenaultObj d X)) : Fin d → ℤ :=
  a.hom.1

/-- Definitional unfolding of `PaperLib.Dynamics.deaconuRenaultCocycle`. -/
theorem deaconuRenaultCocycle_def {d : ℕ} {X : Type*} [AddAction (Fin d → ℕ) X] :
    (deaconuRenaultCocycle : Quiver.Total (DeaconuRenaultObj d X) → Fin d → ℤ) =
      fun a ↦ a.hom.1 :=
  rfl

/-- Evaluation of `PaperLib.Dynamics.deaconuRenaultCocycle`. -/
@[simp]
theorem deaconuRenaultCocycle_apply {d : ℕ} {X : Type*} [AddAction (Fin d → ℕ) X]
    (a : Quiver.Total (DeaconuRenaultObj d X)) :
    deaconuRenaultCocycle a = a.hom.1 :=
  rfl

/-- The cocycle vanishes on identity arrows. -/
@[simp]
theorem deaconuRenaultCocycle_unit {d : ℕ} {X : Type*} [AddAction (Fin d → ℕ) X]
    (x : DeaconuRenaultObj d X) :
    deaconuRenaultCocycle (⟨x, x, 𝟙 x⟩ : Quiver.Total (DeaconuRenaultObj d X)) = 0 :=
  rfl

/-- The Deaconu–Renault cocycle is additive under composition of total arrows. -/
theorem deaconuRenaultCocycle_comp {d : ℕ} {X : Type*} [AddAction (Fin d → ℕ) X]
    (a b : Quiver.Total (DeaconuRenaultObj d X)) (h : a.right = b.left) :
    deaconuRenaultCocycle (a.comp b h) = deaconuRenaultCocycle a + deaconuRenaultCocycle b := by
  simp only [deaconuRenaultCocycle_apply, Quiver.Total.comp_def, DeaconuRenaultObj.comp_val,
    DeaconuRenaultObj.eqToHom_val, add_zero]
  exact add_comm b.hom.1 a.hom.1

/-- The Deaconu–Renault cocycle negates under arrow inversion. -/
theorem deaconuRenaultCocycle_inv {d : ℕ} {X : Type*} [AddAction (Fin d → ℕ) X]
    (a : Quiver.Total (DeaconuRenaultObj d X)) :
    deaconuRenaultCocycle (⟨a.right, a.left, inv a.hom⟩ : Quiver.Total (DeaconuRenaultObj d X)) =
      -deaconuRenaultCocycle a := by
  simp [deaconuRenaultCocycle]

/-- The canonical cocycle `deaconuRenaultCocycle` is continuous into the discrete space
`Fin d → ℤ`. -/
@[fun_prop]
theorem continuous_deaconuRenaultCocycle {d : ℕ} {X : Type*} [TopologicalSpace X]
    [AddAction (Fin d → ℕ) X] :
    Continuous (deaconuRenaultCocycle (d := d) (X := X)) := by
  refine continuous_discrete_rng.mpr fun k ↦ ?_
  have hpre :
      deaconuRenaultCocycle (d := d) (X := X) ⁻¹' {k} =
        ⋃ (m : Fin d → ℕ) (n : Fin d → ℕ) (_ : natToIntTuple m - natToIntTuple n = k),
          deaconuRenaultCylinder Set.univ m n Set.univ := by
    ext a
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iUnion,
      mem_deaconuRenaultCylinder_iff, Set.mem_univ, true_and, deaconuRenaultCocycle_apply]
    refine ⟨fun ha ↦ ?_, fun ⟨m, n, hmn, hmn', _⟩ ↦ hmn'.symm.trans hmn⟩
    rcases a.hom.2 with ⟨m, n, hmn, hv⟩
    exact ⟨m, n, hmn.trans ha, hmn, hv⟩
  rw [hpre]
  exact isOpen_iUnion fun _ ↦ isOpen_iUnion fun _ ↦ isOpen_iUnion fun _ ↦
    isOpen_deaconuRenaultCylinder isOpen_univ isOpen_univ _ _

private lemma continuous_source_deaconuRenaultObj {d : ℕ} {X : Type*} [TopologicalSpace X]
    [AddAction (Fin d → ℕ) X] :
    Continuous (Quiver.Total.left :
      Quiver.Total (DeaconuRenaultObj d X) → DeaconuRenaultObj d X) := by
  refine (DeaconuRenaultObj.objHomeomorph d X).isInducing.continuous_iff.mpr ?_
  refine continuous_def.mpr fun V hV ↦ ?_
  change IsOpen ((fun a : Quiver.Total (DeaconuRenaultObj d X) ↦ a.left.val) ⁻¹' V)
  have hpre :
      (fun a : Quiver.Total (DeaconuRenaultObj d X) ↦ a.left.val) ⁻¹' V =
        ⋃ (m : Fin d → ℕ) (n : Fin d → ℕ), deaconuRenaultCylinder Set.univ m n V := by
    ext a
    simp only [Set.mem_preimage, Set.mem_iUnion, mem_deaconuRenaultCylinder_iff,
      Set.mem_univ, true_and]
    refine ⟨fun ha ↦ ?_, ?_⟩
    · rcases a.hom.2 with ⟨m, n, hk, hv⟩
      exact ⟨m, n, ha, hk, hv⟩
    · rintro ⟨_, _, ha, -⟩
      exact ha
  rw [hpre]
  exact isOpen_iUnion fun m ↦ isOpen_iUnion fun n ↦
    isOpen_deaconuRenaultCylinder isOpen_univ hV m n

private lemma continuous_target_deaconuRenaultObj {d : ℕ} {X : Type*} [TopologicalSpace X]
    [AddAction (Fin d → ℕ) X] :
    Continuous (Quiver.Total.right :
      Quiver.Total (DeaconuRenaultObj d X) → DeaconuRenaultObj d X) := by
  refine (DeaconuRenaultObj.objHomeomorph d X).isInducing.continuous_iff.mpr ?_
  refine continuous_def.mpr fun U hU ↦ ?_
  change IsOpen ((fun a : Quiver.Total (DeaconuRenaultObj d X) ↦ a.right.val) ⁻¹' U)
  have hpre :
      (fun a : Quiver.Total (DeaconuRenaultObj d X) ↦ a.right.val) ⁻¹' U =
        ⋃ (m : Fin d → ℕ) (n : Fin d → ℕ), deaconuRenaultCylinder U m n Set.univ := by
    ext a
    simp only [Set.mem_preimage, Set.mem_iUnion, mem_deaconuRenaultCylinder_iff,
      Set.mem_univ, true_and]
    refine ⟨fun ha ↦ ?_, ?_⟩
    · rcases a.hom.2 with ⟨m, n, hk, hv⟩
      exact ⟨m, n, ha, hk, hv⟩
    · rintro ⟨_, _, ha, -⟩
      exact ha
  rw [hpre]
  exact isOpen_iUnion fun m ↦ isOpen_iUnion fun n ↦
    isOpen_deaconuRenaultCylinder hU isOpen_univ m n

private lemma continuous_unit_deaconuRenaultObj {d : ℕ} {X : Type*} [TopologicalSpace X]
    [AddAction (Fin d → ℕ) X] :
    Continuous (fun x : DeaconuRenaultObj d X ↦
      (⟨x, x, 𝟙 x⟩ : Quiver.Total (DeaconuRenaultObj d X))) := by
  refine continuous_generateFrom_iff.mpr ?_
  rintro _ ⟨U, V, m, n, hU, hV, rfl⟩
  by_cases hmn : m = n
  · subst hmn
    have hpre :
        (fun x : DeaconuRenaultObj d X ↦
          (⟨x, x, 𝟙 x⟩ : Quiver.Total (DeaconuRenaultObj d X))) ⁻¹'
            deaconuRenaultCylinder U m m V =
          DeaconuRenaultObj.val ⁻¹' (U ∩ V) := by
      ext x
      simp [mem_deaconuRenaultCylinder_iff]
    rw [hpre]
    exact (hU.inter hV).preimage (DeaconuRenaultObj.objHomeomorph d X).continuous
  · have hpre :
        (fun x : DeaconuRenaultObj d X ↦
          (⟨x, x, 𝟙 x⟩ : Quiver.Total (DeaconuRenaultObj d X))) ⁻¹'
            deaconuRenaultCylinder U m n V = ∅ := by
      ext x
      simp only [Set.mem_preimage, mem_deaconuRenaultCylinder_iff, DeaconuRenaultObj.id_val,
        Set.mem_empty_iff_false, iff_false, not_and]
      intro _ _ hsub _
      exact hmn (natToIntTuple_injective (sub_eq_zero.mp hsub))
    rw [hpre]
    exact isOpen_empty

private lemma continuous_inverse_deaconuRenaultObj {d : ℕ} {X : Type*} [TopologicalSpace X]
    [AddAction (Fin d → ℕ) X] :
    Continuous (fun a : Quiver.Total (DeaconuRenaultObj d X) ↦
      (⟨a.right, a.left, inv a.hom⟩ : Quiver.Total (DeaconuRenaultObj d X))) := by
  refine continuous_generateFrom_iff.mpr ?_
  rintro _ ⟨U, V, m, n, hU, hV, rfl⟩
  have hpre :
      (fun a : Quiver.Total (DeaconuRenaultObj d X) ↦
        (⟨a.right, a.left, inv a.hom⟩ : Quiver.Total (DeaconuRenaultObj d X))) ⁻¹'
          deaconuRenaultCylinder U m n V =
        deaconuRenaultCylinder V n m U := by
    ext a
    simp only [Set.mem_preimage, mem_deaconuRenaultCylinder_iff, DeaconuRenaultObj.inv_val]
    refine ⟨fun ⟨hl, hr, hmn, hv⟩ ↦ ⟨hr, hl, ?_, hv.symm⟩,
      fun ⟨hr, hl, hnm, hv⟩ ↦ ⟨hl, hr, ?_, hv.symm⟩⟩
    · rw [← neg_sub (natToIntTuple m) (natToIntTuple n), hmn, neg_neg]
    · rw [← neg_sub (natToIntTuple n) (natToIntTuple m), hnm]
  rw [hpre]
  exact isOpen_deaconuRenaultCylinder hV hU n m

private lemma continuous_comp_deaconuRenaultObj {d : ℕ} {X : Type*} [TopologicalSpace X]
    [AddAction (Fin d → ℕ) X] [IsLocalHomeomorphAddAction d X] :
    Continuous (fun p : {p : Quiver.Total (DeaconuRenaultObj d X) ×
        Quiver.Total (DeaconuRenaultObj d X) // p.1.right = p.2.left} ↦
      p.1.1.comp p.1.2 p.2) := by
  refine continuous_generateFrom_iff.mpr ?_
  rintro _ ⟨U, V, m, n, hU, hV, rfl⟩
  refine isOpen_iff_mem_nhds.mpr fun p₀ hp₀ ↦ ?_
  rcases p₀ with ⟨⟨a₀, b₀⟩, h₀⟩
  rcases mem_deaconuRenaultCylinder_iff.mp hp₀ with ⟨hx₀U, hz₀V, hk₀, hv₀⟩
  rw [Quiver.Total.comp_right] at hx₀U hv₀
  rw [Quiver.Total.comp_left] at hz₀V hv₀
  rw [← deaconuRenaultCocycle_apply (a₀.comp b₀ h₀),
    deaconuRenaultCocycle_comp a₀ b₀ h₀] at hk₀
  rcases a₀.hom.2 with ⟨m₁, n₁, hk₁, hv₁⟩
  rcases b₀.hom.2 with ⟨m₂, n₂, hk₂, hv₂⟩
  have hk_sum : natToIntTuple m - natToIntTuple n =
      (natToIntTuple m₂ - natToIntTuple n₂) + (natToIntTuple m₁ - natToIntTuple n₁) := by
    rw [hk₀, hk₁, hk₂, deaconuRenaultCocycle_apply, deaconuRenaultCocycle_apply, add_comm]
  have hm_sum : m + n₁ + n₂ = n + m₁ + m₂ :=
    add_add_eq_of_natToIntTuple_sub_eq_add hk_sum
  obtain ⟨W, hWo, hWp, hWinj⟩ :=
    (isLocalHomeomorph_vadd (X := X) (m₁ + m₂)).isLocallyInjective (m +ᵥ b₀.right.val)
  let V₁ : Set X := V ∩ (fun z : X ↦ n +ᵥ z) ⁻¹' W
  let U₂ : Set X := U ∩ (fun x : X ↦ m +ᵥ x) ⁻¹' W
  have hV₁ : IsOpen V₁ := hV.inter (hWo.preimage (continuous_vadd_const n))
  have hU₂ : IsOpen U₂ := hU.inter (hWo.preimage (continuous_vadd_const m))
  let A := deaconuRenaultCylinder Set.univ m₁ n₁ V₁
  let B := deaconuRenaultCylinder U₂ m₂ n₂ Set.univ
  have hA : IsOpen A := isOpen_deaconuRenaultCylinder isOpen_univ hV₁ m₁ n₁
  have hB : IsOpen B := isOpen_deaconuRenaultCylinder hU₂ isOpen_univ m₂ n₂
  have ha₀A : a₀ ∈ A :=
    mem_deaconuRenaultCylinder_iff.mpr ⟨trivial, ⟨hz₀V, by simpa [← hv₀] using hWp⟩, hk₁, hv₁⟩
  have hb₀B : b₀ ∈ B :=
    mem_deaconuRenaultCylinder_iff.mpr ⟨⟨hx₀U, hWp⟩, trivial, hk₂, hv₂⟩
  have hAB : {p : {p : Quiver.Total (DeaconuRenaultObj d X) ×
      Quiver.Total (DeaconuRenaultObj d X) // p.1.right = p.2.left} |
        p.1.1 ∈ A ∧ p.1.2 ∈ B} ∈ 𝓝 (⟨(a₀, b₀), h₀⟩ :
          {p : Quiver.Total (DeaconuRenaultObj d X) ×
            Quiver.Total (DeaconuRenaultObj d X) // p.1.right = p.2.left}) :=
    ((hA.prod hB).preimage continuous_subtype_val).mem_nhds ⟨ha₀A, hb₀B⟩
  filter_upwards [hAB] with p ⟨hpA, hpB⟩
  rcases p with ⟨⟨a, b⟩, hab⟩
  rcases mem_deaconuRenaultCylinder_iff.mp hpA with ⟨_, haV₁, hak, hav⟩
  rcases mem_deaconuRenaultCylinder_iff.mp hpB with ⟨hbU₂, _, hbk, hbv⟩
  refine mem_deaconuRenaultCylinder_iff.mpr ⟨?_, ?_, ?_, ?_⟩
  · rw [Quiver.Total.comp_right]
    exact hbU₂.1
  · rw [Quiver.Total.comp_left]
    exact haV₁.1
  · simp only [deaconuRenaultCocycle_apply] at hk₀
    rw [← deaconuRenaultCocycle_apply (a.comp b hab), deaconuRenaultCocycle_comp a b hab,
      deaconuRenaultCocycle_apply, deaconuRenaultCocycle_apply, ← hak, ← hbk, hk₁, hk₂, ← hk₀]
  · rw [Quiver.Total.comp_right, Quiver.Total.comp_left]
    refine hWinj hbU₂.2 haV₁.2 ?_
    calc
      (m₁ + m₂) +ᵥ (m +ᵥ b.right.val) = (m + m₁) +ᵥ (m₂ +ᵥ b.right.val) := by
        rw [← add_vadd, ← add_vadd]
        congr 1
        abel
      _ = (m + m₁) +ᵥ (n₂ +ᵥ b.left.val) := by rw [hbv]
      _ = (m + n₂) +ᵥ (m₁ +ᵥ a.right.val) := by
        rw [← add_vadd, ← add_vadd, hab]
        congr 1
        abel
      _ = (m + n₂) +ᵥ (n₁ +ᵥ a.left.val) := by rw [hav]
      _ = (m + n₁ + n₂) +ᵥ a.left.val := by
        rw [← add_vadd]
        congr 1
        abel
      _ = (n + m₁ + m₂) +ᵥ a.left.val := by rw [hm_sum]
      _ = (m₁ + m₂) +ᵥ (n +ᵥ a.left.val) := by
        rw [← add_vadd]
        congr 1
        abel

/-- **The Deaconu–Renault groupoid is a topological groupoid** (`TauCeti.IsTopologicalGroupoid`)
under `PaperLib.Dynamics.IsLocalHomeomorphAddAction`. -/
instance instIsTopologicalGroupoidDeaconuRenaultObj (d : ℕ) (X : Type*)
    [TopologicalSpace X] [AddAction (Fin d → ℕ) X] [IsLocalHomeomorphAddAction d X] :
    TauCeti.IsTopologicalGroupoid (DeaconuRenaultObj d X) where
  continuous_source := continuous_source_deaconuRenaultObj
  continuous_target := continuous_target_deaconuRenaultObj
  continuous_unit := continuous_unit_deaconuRenaultObj
  continuous_inverse := continuous_inverse_deaconuRenaultObj
  continuous_comp := continuous_comp_deaconuRenaultObj

/-- The total arrow space of the Deaconu–Renault groupoid is Hausdorff whenever `X` is
Hausdorff. -/
instance instT2SpaceTotalDeaconuRenaultObj (d : ℕ) (X : Type*)
    [TopologicalSpace X] [T2Space X] [AddAction (Fin d → ℕ) X] :
    T2Space (Quiver.Total (DeaconuRenaultObj d X)) := by
  refine T2Space.of_injective_continuous
    (f := fun a : Quiver.Total (DeaconuRenaultObj d X) ↦
      (a.left.val, a.right.val, deaconuRenaultCocycle a)) ?_ ?_
  · intro a b hab
    simp only [Prod.mk.injEq] at hab
    exact DeaconuRenaultObj.total_ext hab.1 hab.2.1 hab.2.2
  · exact ((DeaconuRenaultObj.objHomeomorph d X).continuous.comp
      continuous_source_deaconuRenaultObj).prodMk
        (((DeaconuRenaultObj.objHomeomorph d X).continuous.comp
          continuous_target_deaconuRenaultObj).prodMk continuous_deaconuRenaultCocycle)

private lemma exists_bisection_homeomorph {d : ℕ} {X : Type*} [TopologicalSpace X]
    [AddAction (Fin d → ℕ) X] [IsLocalHomeomorphAddAction d X]
    (a : Quiver.Total (DeaconuRenaultObj d X)) :
    ∃ (U V : Set X) (m n : Fin d → ℕ),
      IsOpen U ∧ IsOpen V ∧ a ∈ deaconuRenaultCylinder U m n V ∧
        ∃ φ : V ≃ₜ deaconuRenaultCylinder U m n V,
          ∀ b : deaconuRenaultCylinder U m n V, (φ.symm b : X) = b.1.left.val := by
  rcases a.hom.2 with ⟨m, n, hk, hv⟩
  obtain ⟨e₁, hae₁, he₁⟩ := isLocalHomeomorph_vadd (X := X) m a.right.val
  obtain ⟨e₂, hae₂, he₂⟩ := isLocalHomeomorph_vadd (X := X) n a.left.val
  have he₁' : ∀ x : X, m +ᵥ x = e₁ x := fun x ↦ congr_fun he₁ x
  have he₂' : ∀ y : X, n +ᵥ y = e₂ y := fun y ↦ congr_fun he₂ y
  let U : Set X := e₁.source ∩ e₁ ⁻¹' e₂.target
  let V : Set X := e₂.source ∩ e₂ ⁻¹' e₁.target
  have hU : IsOpen U := e₁.isOpen_inter_preimage e₂.open_target
  have hV : IsOpen V := e₂.isOpen_inter_preimage e₁.open_target
  have haU : a.right.val ∈ U := by
    refine ⟨hae₁, ?_⟩
    change e₁ a.right.val ∈ e₂.target
    rw [← he₁', hv, he₂']
    exact e₂.map_source hae₂
  have haV : a.left.val ∈ V := by
    refine ⟨hae₂, ?_⟩
    change e₂ a.left.val ∈ e₁.target
    rw [← he₂', ← hv, he₁']
    exact e₁.map_source hae₁
  have haC : a ∈ deaconuRenaultCylinder U m n V :=
    mem_deaconuRenaultCylinder_iff.mpr ⟨haU, haV, hk, hv⟩
  let uMap : V → X := fun v ↦ e₁.symm (n +ᵥ v.1)
  have hv_target : ∀ v : V, n +ᵥ v.1 ∈ e₁.target := fun v ↦ by
    rw [he₂']
    exact v.2.2
  have huMap_mem : ∀ v : V, uMap v ∈ U := fun v ↦ by
    refine ⟨e₁.map_target (hv_target v), ?_⟩
    change e₁ (e₁.symm (n +ᵥ v.1)) ∈ e₂.target
    rw [e₁.right_inv (hv_target v), he₂']
    exact e₂.map_source v.2.1
  have huMap_eq : ∀ v : V, m +ᵥ uMap v = n +ᵥ v.1 := fun v ↦ by
    rw [he₁']
    exact e₁.right_inv (hv_target v)
  have huMap_cont : Continuous uMap :=
    e₁.continuousOn_symm.comp_continuous ((continuous_vadd_const n).comp continuous_subtype_val)
      hv_target
  let toFun : V → deaconuRenaultCylinder U m n V := fun v ↦
    ⟨⟨⟨v.1⟩, ⟨uMap v⟩, ⟨natToIntTuple m - natToIntTuple n, ⟨m, n, rfl, huMap_eq v⟩⟩⟩,
      mem_deaconuRenaultCylinder_iff.mpr ⟨huMap_mem v, v.2, rfl, huMap_eq v⟩⟩
  let invFun : deaconuRenaultCylinder U m n V → V := fun b ↦
    ⟨b.1.left.val, (mem_deaconuRenaultCylinder_iff.mp b.2).2.1⟩
  have hleft : Function.LeftInverse invFun toFun := fun v ↦ Subtype.ext rfl
  have hright : Function.RightInverse invFun toFun := fun b ↦ by
    rcases mem_deaconuRenaultCylinder_iff.mp b.2 with ⟨hbU, _, hbk, hbv⟩
    refine Subtype.ext (DeaconuRenaultObj.total_ext rfl ?_ hbk)
    change e₁.symm (n +ᵥ b.1.left.val) = b.1.right.val
    rw [← hbv, he₁']
    exact e₁.left_inv hbU.1
  have hcont_to : Continuous toFun := by
    refine continuous_induced_rng.mpr (continuous_generateFrom_iff.mpr ?_)
    rintro _ ⟨U', V', m', n', hU', hV', rfl⟩
    refine isOpen_iff_mem_nhds.mpr fun v₀ hv₀ ↦ ?_
    rcases mem_deaconuRenaultCylinder_iff.mp hv₀ with ⟨hu₀U', hv₀V', hk', hv'⟩
    change natToIntTuple m' - natToIntTuple n' = natToIntTuple m - natToIntTuple n at hk'
    change m' +ᵥ uMap v₀ = n' +ᵥ v₀.1 at hv'
    have hm_rel : m' + n = m + n' := add_eq_of_natToIntTuple_sub_eq hk'
    obtain ⟨W₀, hW₀o, hW₀p, hW₀inj⟩ :=
      (isLocalHomeomorph_vadd (X := X) m).isLocallyInjective (m' +ᵥ uMap v₀)
    have hcont_m'u : Continuous (fun v : V ↦ m' +ᵥ uMap v) :=
      (continuous_vadd_const m').comp huMap_cont
    have hcont_n'v : Continuous (fun v : V ↦ n' +ᵥ v.1) :=
      (continuous_vadd_const n').comp continuous_subtype_val
    let S : Set V :=
      uMap ⁻¹' U' ∩ Subtype.val ⁻¹' V' ∩
        (fun v : V ↦ m' +ᵥ uMap v) ⁻¹' W₀ ∩ (fun v : V ↦ n' +ᵥ v.1) ⁻¹' W₀
    have hS_open : IsOpen S :=
      (((hU'.preimage huMap_cont).inter (hV'.preimage continuous_subtype_val)).inter
        (hW₀o.preimage hcont_m'u)).inter (hW₀o.preimage hcont_n'v)
    have hv₀S : v₀ ∈ S := ⟨⟨⟨hu₀U', hv₀V'⟩, hW₀p⟩, by simpa [← hv'] using hW₀p⟩
    filter_upwards [hS_open.mem_nhds hv₀S] with v hv
    refine mem_deaconuRenaultCylinder_iff.mpr ⟨hv.1.1.1, hv.1.1.2, hk', ?_⟩
    refine hW₀inj hv.1.2 hv.2 ?_
    calc
      m +ᵥ (m' +ᵥ uMap v) = (m + m') +ᵥ uMap v := (add_vadd m m' _).symm
      _ = m' +ᵥ (m +ᵥ uMap v) := by rw [add_comm m m', add_vadd]
      _ = (m' + n) +ᵥ v.1 := by rw [huMap_eq v, ← add_vadd]
      _ = (m + n') +ᵥ v.1 := by rw [hm_rel]
      _ = m +ᵥ (n' +ᵥ v.1) := add_vadd m n' _
  have hcont_inv : Continuous invFun :=
    ((DeaconuRenaultObj.objHomeomorph d X).continuous.comp
      (continuous_source_deaconuRenaultObj.comp continuous_subtype_val)).subtype_mk _
  exact ⟨U, V, m, n, hU, hV, haC,
    ⟨⟨toFun, invFun, hleft, hright⟩, hcont_to, hcont_inv⟩, fun _ ↦ rfl⟩

/-- **The source map of the Deaconu–Renault groupoid is a local homeomorphism.** -/
theorem isLocalHomeomorph_source_deaconuRenaultObj {d : ℕ} {X : Type*} [TopologicalSpace X]
    [AddAction (Fin d → ℕ) X] [IsLocalHomeomorphAddAction d X] :
    IsLocalHomeomorph (Quiver.Total.left :
      Quiver.Total (DeaconuRenaultObj d X) → DeaconuRenaultObj d X) := by
  refine isLocalHomeomorph_iff_isOpenEmbedding_restrict.mpr fun a ↦ ?_
  obtain ⟨U, V, m, n, hU, hV, haC, φ, hφ_symm⟩ := exists_bisection_homeomorph a
  have hC : IsOpen (deaconuRenaultCylinder U m n V) := isOpen_deaconuRenaultCylinder hU hV m n
  refine ⟨deaconuRenaultCylinder U m n V, hC.mem_nhds haC, ?_⟩
  have hfactor :
      (deaconuRenaultCylinder U m n V).domRestrict Quiver.Total.left =
        (DeaconuRenaultObj.objHomeomorph d X).symm ∘ Subtype.val ∘ φ.symm := by
    ext b
    exact (hφ_symm b).symm
  rw [hfactor]
  exact (DeaconuRenaultObj.objHomeomorph d X).symm.isOpenEmbedding.comp
    (hV.isOpenEmbedding_subtypeVal.comp φ.symm.isOpenEmbedding)

/-- **The target map of the Deaconu–Renault groupoid is a local homeomorphism.** -/
theorem isLocalHomeomorph_target_deaconuRenaultObj {d : ℕ} {X : Type*} [TopologicalSpace X]
    [AddAction (Fin d → ℕ) X] [IsLocalHomeomorphAddAction d X] :
    IsLocalHomeomorph (Quiver.Total.right :
      Quiver.Total (DeaconuRenaultObj d X) → DeaconuRenaultObj d X) :=
  (TauCeti.IsTopologicalGroupoid.isLocalHomeomorph_source_iff_target
    (DeaconuRenaultObj d X)).mp isLocalHomeomorph_source_deaconuRenaultObj

/-- **Local compactness:** the total arrow space of the Deaconu–Renault groupoid is locally
compact whenever `X` is locally compact (and in particular locally compact Hausdorff whenever `X`
is locally compact Hausdorff). -/
instance instLocallyCompactSpaceTotalDeaconuRenaultObj (d : ℕ) (X : Type*)
    [TopologicalSpace X] [AddAction (Fin d → ℕ) X] [IsLocalHomeomorphAddAction d X]
    [LocallyCompactSpace X] :
    LocallyCompactSpace (Quiver.Total (DeaconuRenaultObj d X)) where
  local_compact_nhds a s hs := by
    obtain ⟨U, V, m, n, hU, hV, haC, φ, _⟩ := exists_bisection_homeomorph a
    have hC : IsOpen (deaconuRenaultCylinder U m n V) := isOpen_deaconuRenaultCylinder hU hV m n
    have : LocallyCompactSpace V := hV.locallyCompactSpace
    have : LocallyCompactSpace (deaconuRenaultCylinder U m n V) :=
      φ.symm.isOpenEmbedding.locallyCompactSpace
    have hs' : Subtype.val ⁻¹' s ∈ 𝓝 (⟨a, haC⟩ : deaconuRenaultCylinder U m n V) :=
      continuous_subtype_val.continuousAt.preimage_mem_nhds hs
    obtain ⟨K, hKnhds, hKs, hKcomp⟩ := local_compact_nhds hs'
    refine ⟨Subtype.val '' K, hC.isOpenEmbedding_subtypeVal.isOpenMap.image_mem_nhds hKnhds, ?_,
      hKcomp.image continuous_subtype_val⟩
    rintro _ ⟨b, hb, rfl⟩
    exact hKs hb

end TopologicalGroupoidAndCocycle

/-! ### Example: the one-sided Bernoulli shift on `ℕ → Bool` -/

section BernoulliShift

private def prependBool (b : Bool) (y : ℕ → Bool) : ℕ → Bool
  | 0 => b
  | k + 1 => y k

/-- The one-sided Bernoulli left shift on binary sequences `ℕ → Bool`. -/
@[expose]
def oneSidedBernoulliShift (x : ℕ → Bool) : ℕ → Bool :=
  fun k ↦ x (k + 1)

/-- Pointwise evaluation of `PaperLib.Dynamics.oneSidedBernoulliShift`. -/
@[simp, grind =]
theorem oneSidedBernoulliShift_apply (x : ℕ → Bool) (k : ℕ) :
    oneSidedBernoulliShift x k = x (k + 1) :=
  rfl

/-- The one-sided Bernoulli shift is a $2$-to-$1$ local homeomorphism on `ℕ → Bool`. -/
theorem isLocalHomeomorph_oneSidedBernoulliShift :
    IsLocalHomeomorph oneSidedBernoulliShift := by
  refine IsLocalHomeomorph.mk _ fun x ↦ ?_
  let b := x 0
  have hcont_shift : Continuous oneSidedBernoulliShift :=
    continuous_pi fun k ↦ continuous_apply (k + 1)
  have hcont_prep : Continuous (prependBool b) := by
    refine continuous_pi fun k ↦ ?_
    cases k with
    | zero => exact continuous_const
    | succ k => exact continuous_apply k
  refine ⟨{
    toFun := oneSidedBernoulliShift
    invFun := prependBool b
    source := {z : ℕ → Bool | z 0 = b}
    target := Set.univ
    map_source' _ _ := trivial
    map_target' _ _ := rfl
    left_inv' z hz := by
      ext k
      cases k with
      | zero => exact hz.symm
      | succ k => rfl
    right_inv' _ _ := rfl
    open_source := by
      change IsOpen ((fun z : ℕ → Bool ↦ z 0) ⁻¹' ({b} : Set Bool))
      exact (isOpen_discrete ({b} : Set Bool)).preimage (continuous_apply 0)
    open_target := isOpen_univ
    continuousOn_toFun := hcont_shift.continuousOn
    continuousOn_invFun := hcont_prep.continuousOn }, rfl, fun _ _ ↦ rfl⟩

end BernoulliShift

end PaperLib.Dynamics
