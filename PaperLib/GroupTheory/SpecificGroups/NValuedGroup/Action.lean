module

public import PaperLib.GroupTheory.SpecificGroups.NValuedGroup.Basic

/-!
# Actions of n-valued groups

This file formalizes left actions of `n`-valued groups on arbitrary types (`NValuedGroupAction`),
equivariant maps (`IsEquivariant`, `NValuedActionHom`), equivariant isomorphisms
(`NValuedActionEquiv`), `k`-fold iterated actions (`actionIter`), invariant subsets, orbits, fixed
points, transitivity, the correspondence with ordinary `MulAction` when `n = 1`, and concrete
infinite and finite 2-valued action examples.

## Main definitions

* `PaperLib.Group.NValuedGroupAction`: typeclass for a left action `nvSmul : G → Y → Sym Y n` of
  an `n`-valued group `G` on a type `Y` satisfying multiset-monadic associativity and the unit law.
* `PaperLib.Group.NValuedGroupAction.actionIter`: `k`-fold iterated action of `g : G` starting at
  `y : Y`.
* `PaperLib.Group.NValuedGroupAction.IsInvariant`, `PaperLib.Group.NValuedGroupAction.orbit`,
  `PaperLib.Group.NValuedGroupAction.fixedPoints`,
  `PaperLib.Group.NValuedGroupAction.IsTransitive`: basic orbit and invariance theory for
  `n`-valued actions.
* `PaperLib.Group.NValuedActionHom` and `PaperLib.Group.NValuedActionEquiv`: bundled equivariant
  maps and isomorphisms of `n`-valued `G`-sets, plus pullback
  `PaperLib.Group.NValuedGroupAction.compHom` along `PaperLib.Group.NValuedGroupHom`.
* `PaperLib.Group.NValuedGroup.selfAction`: the canonical left regular action of an `n`-valued
  group on itself.
* `PaperLib.Group.NValuedGroupAction.ofMulAction`, `PaperLib.Group.NValuedGroupAction.toMulAction`,
  and `PaperLib.Group.NValuedGroupAction.mulActionEquivNValuedGroupAction`: correspondence with
  ordinary `MulAction` for `n = 1`.
* Concrete 2-valued actions: `PaperLib.Group.NValuedGroupAction.natTwoValuedSelf`,
  `PaperLib.Group.NValuedGroupAction.natTwoValuedAddCommGroupAction` (including
  `PaperLib.Group.NValuedGroupAction.natTwoValuedIntAction` with surjective `NValuedActionHom`
  `PaperLib.Group.NValuedGroupAction.natAbsActionHom`), and
  `PaperLib.Group.NValuedGroupAction.boolTwoValuedFin3Action` (with quotient
  `PaperLib.Group.NValuedGroupAction.fin3ToBoolActionHom`).

## Main results

* `PaperLib.Group.NValuedGroupAction.nvPow_bind_nvSmul` and
  `PaperLib.Group.NValuedGroupAction.mem_actionIter_iff_mem_nvPow_bind`: compatibility of iterated
  actions with `n`-valued powers `nvPow`.
* `PaperLib.Group.NValuedGroupAction.isInvariant_orbit`,
  `PaperLib.Group.NValuedGroupAction.isInvariant_fixedPoints`, and
  `PaperLib.Group.NValuedActionHom.isTransitive_of_surjective`: invariance and transitivity
  preservation under equivariant maps.
* `PaperLib.Group.NValuedGroup.selfAction_isTransitive` and
  `PaperLib.Group.NValuedGroup.actionIter_self_one`: transitivity and power recovery for the left
  regular action.
* `PaperLib.Group.NValuedGroupAction.isEquivariant_ofMulAction_iff`: identification of `1`-valued
  equivariance with ordinary `G`-equivariance.

## References

* V. M. Buchstaber and S. P. Novikov, *Formal groups, power systems and Adams operators*,
  Mat. Sb. (N.S.) **84 (126)** (1971), 81–118; English transl. Math. USSR-Sb. **13** (1971),
  80–116, DOI `10.1070/sm1971v013n01abeh001030`.
* V. M. Buchstaber and E. G. Rees, *Multivalued groups, their representations and Hopf algebras*,
  Transform. Groups **2** (1997), 325–349, DOI `10.1007/bf01234539`.
* V. M. Buchstaber, *n-valued groups: theory and applications*, Moscow Math. J. **6** (2006),
  57–84, DOI `10.17323/1609-4514-2006-6-1-57-84`.
-/

public section

open scoped PaperLib.Sym

namespace PaperLib.Group

/-- A left action of an `n`-valued group `G` on a type `Y` (Buchstaber–Novikov).
Each `g : G` sends `y : Y` to an `n`-element symmetric power `nvSmul g y : Sym Y n`, satisfying
multiset-monadic associativity in `Sym Y (n * n)` and the unit law `nvSmul one y = [y, ..., y]`. -/
class NValuedGroupAction (G Y : Type*) (n : ℕ) [NValuedGroup G n] where
  /-- The `n`-valued action sending `(g, y)` to an unordered `n`-tuple of elements of `Y`. -/
  nvSmul : G → Y → Sym Y n
  /-- Associativity of the action with `n`-valued multiplication in `Sym Y (n * n)`. -/
  nvMul_nvSmul : ∀ g₁ g₂ : G, ∀ y : Y,
    PaperLib.Sym.bind (nvSmul g₂ y) (nvSmul g₁) =
      PaperLib.Sym.bind (NValuedGroup.nvMul (n := n) g₁ g₂) (fun h ↦ nvSmul h y)
  /-- Unit law: the unit element acts by `n`-fold repetition. -/
  one_nvSmul : ∀ y : Y, nvSmul (NValuedGroup.one n) y = Sym.replicate n y

namespace NValuedGroupAction

attribute [simp] one_nvSmul

section Elementary

variable {G Y Z : Type*} {n : ℕ} [NValuedGroup G n]

/-- Extensionality for `n`-valued group actions with identical `nvSmul` maps. -/
@[ext]
theorem ext {A₁ A₂ : NValuedGroupAction G Y n}
    (h : ∀ g : G, ∀ y : Y, A₁.nvSmul g y = A₂.nvSmul g y) : A₁ = A₂ := by
  cases A₁ with
  | mk smul₁ _ _ =>
  cases A₂ with
  | mk smul₂ _ _ =>
  have h' : smul₁ = smul₂ := funext fun g ↦ funext fun y ↦ h g y
  subst h'
  rfl

variable [NValuedGroupAction G Y n]

/-- Membership in `nvSmul one y` characterizes equality with `y`. -/
theorem mem_one_nvSmul {y z : Y} :
    z ∈ nvSmul (G := G) (n := n) (NValuedGroup.one n) y ↔ z = y := by
  rw [one_nvSmul, Sym.mem_replicate, and_iff_right (NValuedGroup.n_pos (X := G) (n := n)).ne']

/-- Every element lies in the result of acting on it by the unit element. -/
theorem self_mem_one_nvSmul (y : Y) :
    y ∈ nvSmul (G := G) (n := n) (NValuedGroup.one n) y :=
  mem_one_nvSmul.2 rfl

/-- Membership characterization of action associativity: `z` appears in `g₁ • (g₂ • y)` iff it
appears in `h • y` for some `h ∈ nvMul g₁ g₂`. -/
theorem mem_nvMul_nvSmul {g₁ g₂ : G} {y z : Y} :
    (∃ x ∈ nvSmul (n := n) g₂ y, z ∈ nvSmul (n := n) g₁ x) ↔
      ∃ h ∈ NValuedGroup.nvMul (n := n) g₁ g₂, z ∈ nvSmul (n := n) h y := by
  have h := congrArg (fun s : Sym Y (n * n) ↦ z ∈ s) (nvMul_nvSmul (n := n) g₁ g₂ y)
  simpa only [PaperLib.Sym.mem_bind] using h.to_iff

/-- Acting by `g` and then by `nvInv g` always recovers `y` in the resulting multiset. -/
theorem mem_nvSmul_bind_nvInv (g : G) (y : Y) :
    y ∈ PaperLib.Sym.bind (nvSmul (n := n) g y) (nvSmul (n := n) (NValuedGroup.nvInv n g)) := by
  rw [nvMul_nvSmul, PaperLib.Sym.mem_bind]
  exact ⟨NValuedGroup.one n, NValuedGroup.nvInv_nvMul g, self_mem_one_nvSmul y⟩

/-- Acting by `nvInv g` and then by `g` always recovers `y` in the resulting multiset. -/
theorem mem_nvInv_bind_nvSmul (g : G) (y : Y) :
    y ∈ PaperLib.Sym.bind (nvSmul (n := n) (NValuedGroup.nvInv n g) y) (nvSmul (n := n) g) := by
  rw [nvMul_nvSmul, PaperLib.Sym.mem_bind]
  exact ⟨NValuedGroup.one n, NValuedGroup.nvMul_nvInv g, self_mem_one_nvSmul y⟩

/-- For any `g : G` and `y : Y`, some branch `x ∈ nvSmul g y` returns to `y` under `nvInv g`. -/
theorem exists_mem_nvSmul_nvInv (g : G) (y : Y) :
    ∃ x ∈ nvSmul (n := n) g y, y ∈ nvSmul (n := n) (NValuedGroup.nvInv n g) x :=
  PaperLib.Sym.mem_bind.1 (mem_nvSmul_bind_nvInv g y)

/-- For any `g : G` and `y : Y`, some branch `x ∈ nvSmul (nvInv g) y` returns to `y` under `g`. -/
theorem exists_mem_nvInv_nvSmul (g : G) (y : Y) :
    ∃ x ∈ nvSmul (n := n) (NValuedGroup.nvInv n g) y, y ∈ nvSmul (n := n) g x :=
  PaperLib.Sym.mem_bind.1 (mem_nvInv_bind_nvSmul g y)

end Elementary

section Constructions

private theorem multiset_bind_const_replicate {α β : Type*} (M : Multiset α) (k : ℕ) (b : β) :
    (M.bind fun _ ↦ Multiset.replicate k b) = Multiset.replicate (Multiset.card M * k) b := by
  induction M using Multiset.induction with
  | empty => simp
  | cons a t ih =>
    rw [Multiset.cons_bind, ih, Multiset.card_cons, Nat.succ_mul, add_comm,
      Multiset.replicate_add]

private theorem sym_bind_const_replicate {α β : Type*} {m k : ℕ} (s : Sym α m) (b : β) :
    PaperLib.Sym.bind s (fun _ ↦ Sym.replicate k b) = Sym.replicate (m * k) b := by
  ext
  simp only [PaperLib.Sym.coe_bind, Sym.coe_replicate, multiset_bind_const_replicate, Sym.card_coe]

/-- The trivial `n`-valued action of `G` on `Y`, sending `(g, y)` to `Sym.replicate n y`. -/
@[expose, instance_reducible]
def trivialAction (G Y : Type*) (n : ℕ) [NValuedGroup G n] : NValuedGroupAction G Y n where
  nvSmul _ y := Sym.replicate n y
  nvMul_nvSmul g₁ g₂ y := by
    have hl : PaperLib.Sym.bind (Sym.replicate n y) (fun x ↦ Sym.replicate n x) =
        PaperLib.Sym.bind (Sym.replicate n y) (fun _ ↦ Sym.replicate n y) := by
      refine PaperLib.Sym.bind_congr fun x hx ↦ ?_
      rw [(Sym.mem_replicate.1 hx).2]
    rw [hl, PaperLib.Sym.bind_replicate_const, sym_bind_const_replicate]
  one_nvSmul _ := rfl

/-- Evaluation of `trivialAction`. -/
@[simp]
theorem trivialAction_nvSmul (G Y : Type*) (n : ℕ) [NValuedGroup G n] (g : G) (y : Y) :
    (trivialAction G Y n).nvSmul g y = Sym.replicate n y := by
  rfl

/-- Pull back an `n`-valued action of `H` on `Y` along a homomorphism `φ : NValuedGroupHom G H n`
to obtain an `n`-valued action of `G` on `Y`. -/
@[expose, instance_reducible]
def compHom {G H : Type*} (Y : Type*) {n : ℕ} [NValuedGroup G n] [NValuedGroup H n]
    [NValuedGroupAction H Y n] (φ : NValuedGroupHom G H n) : NValuedGroupAction G Y n where
  nvSmul g y := nvSmul (n := n) (φ g) y
  nvMul_nvSmul g₁ g₂ y := by
    rw [nvMul_nvSmul, φ.map_nvMul, PaperLib.Sym.bind_map]
  one_nvSmul y := by
    rw [φ.map_one, one_nvSmul]

/-- Evaluation of the pulled-back action `compHom`. -/
@[simp]
theorem compHom_nvSmul {G H : Type*} (Y : Type*) {n : ℕ} [NValuedGroup G n] [NValuedGroup H n]
    [NValuedGroupAction H Y n] (φ : NValuedGroupHom G H n) (g : G) (y : Y) :
    (compHom Y φ).nvSmul g y = nvSmul (n := n) (φ g) y := by
  rfl

/-- Transfer an `n`-valued action of `G` along a bijection `e : Y ≃ Z`. -/
@[expose, instance_reducible]
def equivTransfer {G Y Z : Type*} {n : ℕ} [NValuedGroup G n] [NValuedGroupAction G Y n]
    (e : Y ≃ Z) : NValuedGroupAction G Z n where
  nvSmul g z := (nvSmul (n := n) g (e.symm z)).map e
  nvMul_nvSmul g₁ g₂ z := by
    rw [PaperLib.Sym.bind_map]
    have hcongr : PaperLib.Sym.bind (nvSmul (n := n) g₂ (e.symm z))
        (fun a ↦ (nvSmul (n := n) g₁ (e.symm (e a))).map e) =
        PaperLib.Sym.bind (nvSmul (n := n) g₂ (e.symm z))
          (fun a ↦ (nvSmul (n := n) g₁ a).map e) := by
      refine PaperLib.Sym.bind_congr fun a _ ↦ ?_
      rw [e.symm_apply_apply]
    rw [hcongr, ← PaperLib.Sym.map_bind, nvMul_nvSmul, PaperLib.Sym.map_bind]
  one_nvSmul z := by
    ext
    simp [Sym.coe_replicate, e.apply_symm_apply]

/-- Evaluation of `equivTransfer`. -/
@[simp]
theorem equivTransfer_nvSmul {G Y Z : Type*} {n : ℕ} [NValuedGroup G n]
    [NValuedGroupAction G Y n] (e : Y ≃ Z) (g : G) (z : Z) :
    (equivTransfer e).nvSmul g z = (nvSmul (n := n) g (e.symm z)).map e := by
  rfl

/-- Disjoint union of two `n`-valued `G`-actions on `Y ⊕ Z`. -/
@[expose, instance_reducible]
def sumAction (G Y Z : Type*) (n : ℕ) [NValuedGroup G n]
    [NValuedGroupAction G Y n] [NValuedGroupAction G Z n] : NValuedGroupAction G (Y ⊕ Z) n where
  nvSmul g
    | Sum.inl y => (nvSmul (n := n) g y).map Sum.inl
    | Sum.inr z => (nvSmul (n := n) g z).map Sum.inr
  nvMul_nvSmul g₁ g₂
    | Sum.inl y => by
      rw [PaperLib.Sym.bind_map]
      change PaperLib.Sym.bind (nvSmul (n := n) g₂ y) (fun y' ↦ (nvSmul (n :=
        n) g₁ y').map Sum.inl) =
        PaperLib.Sym.bind (NValuedGroup.nvMul (n := n) g₁ g₂)
          (fun h ↦ (nvSmul (n := n) h y).map Sum.inl)
      rw [← PaperLib.Sym.map_bind, nvMul_nvSmul, PaperLib.Sym.map_bind]
    | Sum.inr z => by
      rw [PaperLib.Sym.bind_map]
      change PaperLib.Sym.bind (nvSmul (n := n) g₂ z) (fun z' ↦ (nvSmul (n :=
        n) g₁ z').map Sum.inr) =
        PaperLib.Sym.bind (NValuedGroup.nvMul (n := n) g₁ g₂)
          (fun h ↦ (nvSmul (n := n) h z).map Sum.inr)
      rw [← PaperLib.Sym.map_bind, nvMul_nvSmul, PaperLib.Sym.map_bind]
  one_nvSmul
    | Sum.inl y => by
      ext
      simp [Sym.coe_replicate]
    | Sum.inr z => by
      ext
      simp [Sym.coe_replicate]

/-- Evaluation of `sumAction` on `Sum.inl`. -/
@[simp]
theorem sumAction_inl {G Y Z : Type*} {n : ℕ} [NValuedGroup G n]
    [NValuedGroupAction G Y n] [NValuedGroupAction G Z n] (g : G) (y : Y) :
    (sumAction G Y Z n).nvSmul g (Sum.inl y) = (nvSmul (n := n) g y).map Sum.inl := by
  rfl

/-- Evaluation of `sumAction` on `Sum.inr`. -/
@[simp]
theorem sumAction_inr {G Y Z : Type*} {n : ℕ} [NValuedGroup G n]
    [NValuedGroupAction G Y n] [NValuedGroupAction G Z n] (g : G) (z : Z) :
    (sumAction G Y Z n).nvSmul g (Sum.inr z) = (nvSmul (n := n) g z).map Sum.inr := by
  rfl

end Constructions

section IteratedAction

variable {G Y : Type*} {n : ℕ} [NValuedGroup G n] [NValuedGroupAction G Y n]

/-- The `k`-fold iterated action of `g : G` starting at `y : Y`, valued in `Sym Y (n ^ k)`.
At `k = 0` it is the singleton `[y]`, and at `k + 1` each element of `actionIter g y k` is acted
on by `g`. -/
def actionIter (g : G) (y : Y) : (k : ℕ) → Sym Y (n ^ k)
  | 0 => Sym.cast (Nat.pow_zero n).symm (Sym.oneEquiv y)
  | k + 1 =>
    Sym.cast (Nat.pow_succ n k).symm (PaperLib.Sym.bind (actionIter g y k) (nvSmul (n := n) g))

/-- Base case `k = 0` for `actionIter`. -/
theorem actionIter_zero (g : G) (y : Y) :
    actionIter (G := G) (n := n) g y 0 = Sym.cast (Nat.pow_zero n).symm (Sym.oneEquiv y) := by
  rfl

/-- Inductive step `k + 1` for `actionIter`. -/
theorem actionIter_succ (g : G) (y : Y) (k : ℕ) :
    actionIter (G := G) (n := n) g y (k + 1) =
      Sym.cast (Nat.pow_succ n k).symm
        (PaperLib.Sym.bind (actionIter g y k) (nvSmul (n := n) g)) := by
  rfl

/-- Membership in `actionIter g y 0` characterizes equality with `y`. -/
@[simp]
theorem mem_actionIter_zero {g : G} {y z : Y} :
    z ∈ actionIter (G := G) (n := n) g y 0 ↔ z = y := by
  rw [actionIter_zero, Sym.mem_cast, ← Sym.mem_coe, Sym.oneEquiv_apply]
  simp

/-- The first iterate `actionIter g y 1` agrees with `nvSmul g y` up to `Nat.pow_one`. -/
theorem actionIter_one (g : G) (y : Y) :
    actionIter (G := G) (n := n) g y 1 =
      Sym.cast (Nat.pow_one n).symm (nvSmul (n := n) g y) := by
  apply Sym.ext
  rw [actionIter_succ, actionIter_zero, Sym.coe_cast, PaperLib.Sym.coe_bind, Sym.coe_cast,
    Sym.coe_cast, Sym.oneEquiv_apply]
  simp

/-- Membership in `actionIter g y 1` agrees with membership in `nvSmul g y`. -/
@[simp]
theorem mem_actionIter_one {g : G} {y z : Y} :
    z ∈ actionIter (G := G) (n := n) g y 1 ↔ z ∈ nvSmul (G := G) (n := n) g y := by
  rw [actionIter_one, Sym.mem_cast]

/-- Membership characterization for `actionIter g y (k + 1)`. -/
theorem mem_actionIter_succ {g : G} {y z : Y} {k : ℕ} :
    z ∈ actionIter (G := G) (n := n) g y (k + 1) ↔
      ∃ x ∈ actionIter (G := G) (n := n) g y k, z ∈ nvSmul (n := n) g x := by
  simp [actionIter_succ]

/-- Semigroup composition law for iterated `n`-valued actions. -/
theorem actionIter_add (g : G) (y : Y) (j k : ℕ) :
    actionIter (G := G) (n := n) g y (j + k) =
      Sym.cast (Nat.pow_add n j k).symm
        (PaperLib.Sym.bind (actionIter (G := G) (n := n) g y j)
          (fun x ↦ actionIter (G := G) (n := n) g x k)) := by
  induction k with
  | zero =>
    apply Sym.ext
    simp only [Nat.add_zero, Sym.coe_cast, PaperLib.Sym.coe_bind]
    have h1 : ∀ x : Y, (actionIter (G := G) (n := n) g x 0 : Multiset Y) = {x} := by
      intro x
      rw [actionIter_zero, Sym.coe_cast, Sym.oneEquiv_apply]
      rfl
    simp_rw [h1]
    exact ((Multiset.bind_singleton _ id).trans (Multiset.map_id _)).symm
  | succ k ih =>
    have ih_coe := congrArg Sym.toMultiset ih
    apply Sym.ext
    conv_lhs =>
      rw [← Nat.add_assoc, actionIter_succ, Sym.coe_cast, PaperLib.Sym.coe_bind, ih_coe]
    simp only [actionIter_succ, Sym.coe_cast, PaperLib.Sym.coe_bind, Multiset.bind_assoc]

/-- Membership characterization for `actionIter g y (j + k)`. -/
theorem mem_actionIter_add {g : G} {y z : Y} {j k : ℕ} :
    z ∈ actionIter (G := G) (n := n) g y (j + k) ↔
      ∃ x ∈ actionIter (G := G) (n := n) g y j, z ∈ actionIter (G := G) (n := n) g x k := by
  rw [actionIter_add, Sym.mem_cast, PaperLib.Sym.mem_bind]

/-- Expanding `actionIter g y (k + 1)` from the initial step `nvSmul g y`. -/
theorem actionIter_succ_left (g : G) (y : Y) (k : ℕ) :
    actionIter (G := G) (n := n) g y (k + 1) =
      Sym.cast (by rw [Nat.pow_succ, Nat.mul_comm])
        (PaperLib.Sym.bind (nvSmul (n := n) g y)
          (fun x ↦ actionIter (G := G) (n := n) g x k)) := by
  apply Sym.ext
  have h := congrArg Sym.toMultiset (actionIter_add (G := G) (n := n) g y 1 k)
  simp only [Sym.coe_cast, PaperLib.Sym.coe_bind, actionIter_one] at h
  rw [Nat.add_comm 1 k] at h
  simpa only [Sym.coe_cast, PaperLib.Sym.coe_bind] using h

/-- Membership characterization for `actionIter g y (k + 1)` via the initial step. -/
theorem mem_actionIter_succ_left {g : G} {y z : Y} {k : ℕ} :
    z ∈ actionIter (G := G) (n := n) g y (k + 1) ↔
      ∃ x ∈ nvSmul (n := n) g y, z ∈ actionIter (G := G) (n := n) g x k := by
  rw [actionIter_succ_left, Sym.mem_cast, PaperLib.Sym.mem_bind]

/-- Iterating the unit element `one` produces `Sym.replicate (n ^ k) y`. -/
@[simp]
theorem actionIter_one_nvSmul (y : Y) (k : ℕ) :
    actionIter (G := G) (n := n) (NValuedGroup.one n) y k = Sym.replicate (n ^ k) y := by
  induction k with
  | zero =>
    apply Sym.ext
    rw [actionIter_zero, Sym.coe_cast, Sym.oneEquiv_apply, Nat.pow_zero]
    simp [Sym.coe_replicate]
  | succ k ih =>
    apply Sym.ext
    rw [actionIter_succ, ih, Sym.coe_cast, PaperLib.Sym.coe_bind, Sym.coe_replicate,
      Sym.coe_replicate]
    have hcongr : PaperLib.Sym.bind (Sym.replicate (n ^ k) y)
          (nvSmul (G := G) (n := n) (NValuedGroup.one n)) =
        PaperLib.Sym.bind (Sym.replicate (n ^ k) y) (fun _ ↦ Sym.replicate n y) := by
      refine PaperLib.Sym.bind_congr fun z hz ↦ ?_
      rw [one_nvSmul, (Sym.mem_replicate.1 hz).2]
    have hcongr_coe := congrArg Sym.toMultiset hcongr
    rw [PaperLib.Sym.coe_bind, PaperLib.Sym.coe_bind, Sym.coe_replicate] at hcongr_coe
    simp only [Sym.coe_replicate] at hcongr_coe
    have hrep := congrArg Sym.toMultiset (PaperLib.Sym.bind_replicate_const (n ^ k) n y y)
    rw [PaperLib.Sym.coe_bind, Sym.coe_replicate, Sym.coe_replicate] at hrep
    rw [hcongr_coe, hrep, Sym.coe_replicate, Nat.pow_succ]

/-- Acting via the `k`-th `n`-valued power `nvPow g k` yields the `n`-fold duplication of the
`k`-th iterate `actionIter g y k` in `Sym Y (n ^ (k + 1))`. -/
theorem nvPow_bind_nvSmul (g : G) (y : Y) (k : ℕ) :
    PaperLib.Sym.bind (NValuedGroup.nvPow (n := n) g k) (fun h ↦ nvSmul (n := n) h y) =
      Sym.cast (Nat.mul_comm n (n ^ k))
        (PaperLib.Sym.bind (Sym.replicate n (NValuedGroup.one (X := G) n))
          (fun _ ↦ actionIter (G := G) (n := n) g y k)) := by
  induction k with
  | zero =>
    apply Sym.ext
    rw [NValuedGroup.nvPow_zero, PaperLib.Sym.coe_bind, Sym.coe_cast, Sym.coe_cast,
      PaperLib.Sym.coe_bind, Sym.oneEquiv_apply, Sym.coe_mk, Multiset.singleton_bind, one_nvSmul,
      Sym.coe_replicate]
    have hrep := congrArg Sym.toMultiset
      (PaperLib.Sym.bind_replicate_const n 1 (NValuedGroup.one (X := G) n) y)
    rw [PaperLib.Sym.coe_bind, Sym.coe_replicate, Sym.coe_replicate, Nat.mul_one] at hrep
    have h0 : (fun _ : G ↦ (actionIter (G := G) (n := n) g y 0 : Multiset Y)) =
        fun _ ↦ Multiset.replicate 1 y := funext fun _ ↦ by
      rw [actionIter_zero, Sym.coe_cast, Sym.oneEquiv_apply]
      rfl
    rw [h0]
    exact hrep.symm
  | succ k ih =>
    have ih_coe := congrArg Sym.toMultiset ih
    simp only [PaperLib.Sym.coe_bind, Sym.coe_cast] at ih_coe
    apply Sym.ext
    rw [NValuedGroup.nvPow_succ_left, PaperLib.Sym.coe_bind, Sym.coe_cast, PaperLib.Sym.coe_bind,
      Sym.coe_cast, PaperLib.Sym.coe_bind, actionIter_succ, Sym.coe_cast, PaperLib.Sym.coe_bind]
    rw [Multiset.bind_assoc]
    have hassoc : ((NValuedGroup.nvPow (n := n) g k : Multiset G).bind fun t ↦
          ((NValuedGroup.nvMul (n := n) g t : Multiset G).bind fun h ↦
            (nvSmul (n := n) h y : Multiset Y))) =
        ((NValuedGroup.nvPow (n := n) g k : Multiset G).bind fun t ↦
          ((nvSmul (n := n) t y : Multiset Y).bind fun x ↦
            (nvSmul (n := n) g x : Multiset Y))) := by
      refine Multiset.bind_congr fun t _ ↦ ?_
      have ht := congrArg Sym.toMultiset (nvMul_nvSmul (n := n) g t y)
      simp only [PaperLib.Sym.coe_bind] at ht
      exact ht.symm
    rw [hassoc, ← Multiset.bind_assoc, ih_coe, Multiset.bind_assoc]

/-- An element `z` appears in `actionIter g y k` iff it appears in `nvSmul h y` for some
`h ∈ nvPow g k`. -/
theorem mem_actionIter_iff_mem_nvPow_bind {g : G} {y z : Y} {k : ℕ} :
    z ∈ actionIter (G := G) (n := n) g y k ↔
      ∃ h ∈ NValuedGroup.nvPow (n := n) g k, z ∈ nvSmul (n := n) h y := by
  have hne : n ≠ 0 := (NValuedGroup.n_pos (X := G) (n := n)).ne'
  have hdup : z ∈ actionIter (G := G) (n := n) g y k ↔
      z ∈ PaperLib.Sym.bind (Sym.replicate n (NValuedGroup.one (X := G) n))
        (fun _ ↦ actionIter (G := G) (n := n) g y k) :=
    ⟨fun hz ↦ PaperLib.Sym.mem_bind.2 ⟨NValuedGroup.one n, Sym.mem_replicate.2 ⟨hne, rfl⟩, hz⟩,
      fun hz ↦ by
        rcases PaperLib.Sym.mem_bind.1 hz with ⟨_, _, h⟩
        exact h⟩
  rw [hdup]
  have hbind := congrArg (fun s : Sym Y (n ^ k * n) ↦ z ∈ s) (nvPow_bind_nvSmul g y k)
  simp only [Sym.mem_cast, PaperLib.Sym.mem_bind] at hbind ⊢
  exact hbind.symm.to_iff

end IteratedAction

section OrbitsAndInvariance

/-- A subset `S : Set Y` is `G`-invariant if acting by any `g : G` on any `y ∈ S` keeps all
resulting elements in `S`. -/
def IsInvariant (G : Type*) {Y : Type*} (n : ℕ) [NValuedGroup G n]
    [NValuedGroupAction G Y n] (S : Set Y) : Prop :=
  ∀ g : G, ∀ y ∈ S, ∀ z ∈ nvSmul (n := n) g y, z ∈ S

/-- The `G`-orbit of `y : Y`, consisting of all points appearing in `nvSmul g y` for some
`g : G`. -/
def orbit (G : Type*) {Y : Type*} (n : ℕ) [NValuedGroup G n]
    [NValuedGroupAction G Y n] (y : Y) : Set Y :=
  {z : Y | ∃ g : G, z ∈ nvSmul (n := n) g y}

/-- The set of global fixed points of the `n`-valued action of `G` on `Y`. -/
def fixedPoints (G Y : Type*) (n : ℕ) [NValuedGroup G n] [NValuedGroupAction G Y n] : Set Y :=
  {y : Y | ∀ g : G, nvSmul (n := n) g y = Sym.replicate n y}

/-- An `n`-valued action of `G` on `Y` is transitive if every `z : Y` lies in the orbit of
every `y : Y`. -/
def IsTransitive (G Y : Type*) (n : ℕ) [NValuedGroup G n] [NValuedGroupAction G Y n] : Prop :=
  ∀ y z : Y, z ∈ orbit G n y

section OrbitLemmas

variable {G Y : Type*} {n : ℕ} [NValuedGroup G n] [NValuedGroupAction G Y n]

/-- Definitional characterization of `IsInvariant`. -/
theorem isInvariant_def {S : Set Y} :
    IsInvariant G n S ↔ ∀ g : G, ∀ y ∈ S, ∀ z ∈ nvSmul (n := n) g y, z ∈ S := by
  rfl

/-- The universal set `Set.univ` is always `G`-invariant. -/
theorem isInvariant_univ : IsInvariant G n (Set.univ : Set Y) :=
  fun _ _ _ _ _ ↦ Set.mem_univ _

/-- The empty set `∅` is always `G`-invariant. -/
theorem isInvariant_empty : IsInvariant G n (∅ : Set Y) :=
  fun _ _ hy _ _ ↦ False.elim hy

/-- Intersection of two `G`-invariant sets is `G`-invariant. -/
theorem isInvariant_inter {S T : Set Y} (hS : IsInvariant G n S) (hT : IsInvariant G n T) :
    IsInvariant G n (S ∩ T) :=
  fun g _ hy z hz ↦ ⟨hS g _ hy.1 z hz, hT g _ hy.2 z hz⟩

/-- Union of two `G`-invariant sets is `G`-invariant. -/
theorem isInvariant_union {S T : Set Y} (hS : IsInvariant G n S) (hT : IsInvariant G n T) :
    IsInvariant G n (S ∪ T) :=
  fun g _ hy z hz ↦ hy.elim (fun h ↦ Or.inl (hS g _ h z hz)) (fun h ↦ Or.inr (hT g _ h z hz))

/-- Restriction of an `n`-valued group action to an invariant subset `S`. -/
@[expose, instance_reducible]
def ofInvariant {S : Set Y} (hS : IsInvariant G n S) : NValuedGroupAction G S n where
  nvSmul g y := (nvSmul (n := n) g y.1).attach.map
    (fun x ↦ (⟨x.1, (isInvariant_def.mp hS) g y.1 y.2 x.1 x.2⟩ : S))
  nvMul_nvSmul g₁ g₂ y := by
    apply Sym.map_injective Subtype.val_injective (n * n)
    have hcoe : ∀ (g : G) (u : S),
        (((nvSmul (n := n) g u.1).attach.map
          (fun x ↦ (⟨x.1, hS g u.1 u.2 x.1 x.2⟩ : S))).map Subtype.val) =
          nvSmul (n := n) g u.1 := fun g u ↦ by
      rw [Sym.map_map]
      exact Sym.attach_map_coe _
    rw [PaperLib.Sym.map_bind, PaperLib.Sym.map_bind]
    have hl : PaperLib.Sym.bind ((nvSmul (n := n) g₂ y.1).attach.map
          (fun x ↦ (⟨x.1, hS g₂ y.1 y.2 x.1 x.2⟩ : S)))
        (fun a ↦ ((nvSmul (n := n) g₁ a.1).attach.map
          (fun x ↦ (⟨x.1, hS g₁ a.1 a.2 x.1 x.2⟩ : S))).map Subtype.val) =
        PaperLib.Sym.bind (nvSmul (n := n) g₂ y.1) (nvSmul (n := n) g₁) := by
      simp_rw [hcoe]
      rw [PaperLib.Sym.bind_map, ← PaperLib.Sym.bind_map (nvSmul (n := n) g₂ y.1).attach
        Subtype.val (nvSmul (n := n) g₁), Sym.attach_map_coe]
    have hr : PaperLib.Sym.bind (NValuedGroup.nvMul (n := n) g₁ g₂)
        (fun h ↦ ((nvSmul (n := n) h y.1).attach.map
          (fun x ↦ (⟨x.1, hS h y.1 y.2 x.1 x.2⟩ : S))).map Subtype.val) =
        PaperLib.Sym.bind (NValuedGroup.nvMul (n := n) g₁ g₂) (fun h ↦ nvSmul (n := n) h y.1) := by
      simp_rw [hcoe]
    exact hl.trans ((nvMul_nvSmul (n := n) g₁ g₂ y.1).trans hr.symm)
  one_nvSmul y := by
    apply Sym.map_injective Subtype.val_injective n
    rw [Sym.map_map]
    change (nvSmul (n := n) (NValuedGroup.one n) y.1).attach.map Subtype.val =
      (Sym.replicate n y).map Subtype.val
    rw [Sym.attach_map_coe, one_nvSmul]
    ext
    simp [Sym.coe_replicate]

/-- Characterization of membership in `orbit G n y`. -/
theorem mem_orbit_iff {y z : Y} :
    z ∈ orbit G n y ↔ ∃ g : G, z ∈ nvSmul (n := n) g y := by
  rfl

/-- Every point belongs to its own orbit. -/
theorem mem_orbit_self (y : Y) : y ∈ orbit G n y :=
  ⟨NValuedGroup.one n, self_mem_one_nvSmul y⟩

/-- Orbits are `G`-invariant subsets of `Y`. -/
theorem isInvariant_orbit (y : Y) : IsInvariant G n (orbit G n y) := by
  intro g' z hz w hw
  rcases hz with ⟨g, hzg⟩
  rcases mem_nvMul_nvSmul.1 ⟨z, hzg, hw⟩ with ⟨h, _, hwh⟩
  exact ⟨h, hwh⟩

/-- `orbit G n y` is the smallest `G`-invariant subset containing `y`. -/
theorem orbit_subset_of_isInvariant {y : Y} {S : Set Y} (hS : IsInvariant G n S) (hy : y ∈ S) :
    orbit G n y ⊆ S :=
  fun _ ⟨g, hz⟩ ↦ hS g y hy _ hz

/-- Every element reached by `actionIter g y k` belongs to `orbit G n y`. -/
theorem mem_orbit_of_mem_actionIter {g : G} {y z : Y} {k : ℕ}
    (hz : z ∈ actionIter (G := G) (n := n) g y k) : z ∈ orbit G n y := by
  rcases mem_actionIter_iff_mem_nvPow_bind.1 hz with ⟨h, _, hzh⟩
  exact ⟨h, hzh⟩

/-- Characterization of `fixedPoints` via `Sym.replicate`. -/
theorem mem_fixedPoints_iff {y : Y} :
    y ∈ fixedPoints G Y n ↔ ∀ g : G, nvSmul (n := n) g y = Sym.replicate n y := by
  rfl

/-- Elementwise characterization of `fixedPoints`. -/
theorem mem_fixedPoints_iff_forall_mem {y : Y} :
    y ∈ fixedPoints G Y n ↔ ∀ g : G, ∀ z ∈ nvSmul (n := n) g y, z = y := by
  simp only [mem_fixedPoints_iff, Sym.eq_replicate]

/-- The fixed-point set `fixedPoints G Y n` is `G`-invariant. -/
theorem isInvariant_fixedPoints : IsInvariant G n (fixedPoints G Y n) := by
  intro g y hy z hz
  have hzy : z = y := (mem_fixedPoints_iff_forall_mem.1 hy) g z hz
  subst hzy
  exact hy

/-- Definitional unfolding of `IsTransitive`. -/
theorem isTransitive_def :
    IsTransitive G Y n ↔ ∀ y z : Y, ∃ g : G, z ∈ nvSmul (n := n) g y := by
  rfl

/-- Characterization of `IsTransitive`. -/
theorem isTransitive_iff :
    IsTransitive G Y n ↔ ∀ y z : Y, ∃ g : G, z ∈ nvSmul (n := n) g y := by
  rfl

end OrbitLemmas

/-- Every point is fixed under `trivialAction`. -/
@[simp]
theorem fixedPoints_trivialAction (G Y : Type*) (n : ℕ) [NValuedGroup G n] :
    @fixedPoints G Y n _ (trivialAction G Y n) = Set.univ := by
  let _ := trivialAction G Y n
  ext y
  simp [mem_fixedPoints_iff]

/-- The trivial action on a nontrivial type is not transitive. -/
theorem not_isTransitive_trivialAction (G Y : Type*) (n : ℕ) [NValuedGroup G n] [Nontrivial Y] :
    ¬ @IsTransitive G Y n _ (trivialAction G Y n) := by
  intro h
  obtain ⟨y, z, hyz⟩ := exists_pair_ne Y
  rcases h y z with ⟨g, hg⟩
  rw [trivialAction_nvSmul, Sym.mem_replicate] at hg
  exact hyz hg.2.symm

end OrbitsAndInvariance

end NValuedGroupAction

section Equivariance

/-- Predicate asserting that `f : Y → Z` is `φ`-semiequivariant with respect to `n`-valued group
actions of `G` on `Y` and `H` on `Z`. -/
def NValuedGroupAction.IsSemiEquivariant {G H Y Z : Type*} {n : ℕ}
    [NValuedGroup G n] [NValuedGroup H n]
    [NValuedGroupAction G Y n] [NValuedGroupAction H Z n]
    (φ : G → H) (f : Y → Z) : Prop :=
  ∀ g : G, ∀ y : Y,
    (NValuedGroupAction.nvSmul (n := n) g y).map f =
      NValuedGroupAction.nvSmul (n := n) (φ g) (f y)

/-- Definitional characterization of `IsSemiEquivariant`. -/
theorem NValuedGroupAction.isSemiEquivariant_def {G H Y Z : Type*} {n : ℕ}
    [NValuedGroup G n] [NValuedGroup H n]
    [NValuedGroupAction G Y n] [NValuedGroupAction H Z n]
    (φ : G → H) (f : Y → Z) :
    NValuedGroupAction.IsSemiEquivariant (n := n) φ f ↔
      ∀ g : G, ∀ y : Y,
        (NValuedGroupAction.nvSmul (n := n) g y).map f =
          NValuedGroupAction.nvSmul (n := n) (φ g) (f y) := by
  rfl

/-- Predicate asserting that `f : Y → Z` is `G`-equivariant with respect to `n`-valued actions of
`G` on `Y` and `Z`. -/
abbrev NValuedGroupAction.IsEquivariant {G Y Z : Type*} {n : ℕ}
    [NValuedGroup G n] [NValuedGroupAction G Y n] [NValuedGroupAction G Z n]
    (f : Y → Z) : Prop :=
  NValuedGroupAction.IsSemiEquivariant (n := n) (id : G → G) f

/-- Definitional characterization of `IsEquivariant`. -/
theorem NValuedGroupAction.isEquivariant_def {G Y Z : Type*} {n : ℕ}
    [NValuedGroup G n] [NValuedGroupAction G Y n] [NValuedGroupAction G Z n]
    (f : Y → Z) :
    NValuedGroupAction.IsEquivariant (G := G) (n := n) f ↔
      ∀ g : G, ∀ y : Y,
        (NValuedGroupAction.nvSmul (n := n) g y).map f =
          NValuedGroupAction.nvSmul (n := n) g (f y) := by
  rfl

/-- Semiequivariant maps commute with `k`-fold iterated actions `actionIter`. -/
theorem NValuedGroupAction.IsSemiEquivariant.map_actionIter {G H Y Z : Type*} {n : ℕ}
    [NValuedGroup G n] [NValuedGroup H n]
    [NValuedGroupAction G Y n] [NValuedGroupAction H Z n]
    {φ : G → H} {f : Y → Z} (hf : NValuedGroupAction.IsSemiEquivariant (n := n) φ f)
    (g : G) (y : Y) (k : ℕ) :
    (NValuedGroupAction.actionIter (G := G) (n := n) g y k).map f =
      NValuedGroupAction.actionIter (G := H) (n := n) (φ g) (f y) k := by
  induction k with
  | zero =>
    apply Sym.ext
    rw [actionIter_zero, actionIter_zero, PaperLib.Sym.map_cast, Sym.coe_cast, Sym.coe_cast,
      Sym.coe_map, Sym.oneEquiv_apply, Sym.oneEquiv_apply, Sym.coe_mk, Sym.coe_mk,
      Multiset.map_singleton]
  | succ k ih =>
    have ih_coe := congrArg Sym.toMultiset ih
    apply Sym.ext
    simp only [actionIter_succ, PaperLib.Sym.map_cast, Sym.coe_cast, Sym.coe_map,
      PaperLib.Sym.coe_bind] at ih_coe ⊢
    rw [Multiset.map_bind]
    have hmap : ((actionIter (G := G) (n := n) g y k : Multiset Y).bind fun w ↦
        Multiset.map f (nvSmul (n := n) g w : Multiset Y)) =
        ((actionIter (G := G) (n := n) g y k : Multiset Y).bind fun w ↦
          (nvSmul (n := n) (φ g) (f w) : Multiset Z)) :=
      Multiset.bind_congr fun w _ ↦ by
        simpa [Sym.coe_map] using congrArg Sym.toMultiset (hf g w)
    rw [hmap, ← Multiset.bind_map (↑(actionIter (G := G) (n := n) g y k))
      (fun u ↦ (nvSmul (n := n) (φ g) u : Multiset Z)) f, ih_coe]

/-- A bundled `G`-equivariant map between two `n`-valued `G`-actions. -/
structure NValuedActionHom (G Y Z : Type*) (n : ℕ) [NValuedGroup G n]
    [NValuedGroupAction G Y n] [NValuedGroupAction G Z n] where
  /-- The underlying function. -/
  toFun : Y → Z
  /-- Equivariance with respect to the `n`-valued action of `G`. -/
  map_nvSmul' : ∀ g : G, ∀ y : Y,
    (NValuedGroupAction.nvSmul (n := n) g y).map toFun =
      NValuedGroupAction.nvSmul (n := n) g (toFun y)

namespace NValuedActionHom

/-- `FunLike` instance for `NValuedActionHom`. -/
instance instFunLike {G Y Z : Type*} {n : ℕ} [NValuedGroup G n]
    [NValuedGroupAction G Y n] [NValuedGroupAction G Z n] :
    FunLike (NValuedActionHom G Y Z n) Y Z where
  coe := NValuedActionHom.toFun
  coe_injective f g h := by
    cases f
    cases g
    congr

/-- The identity equivariant map on an `n`-valued `G`-set. -/
def id (G Y : Type*) (n : ℕ) [NValuedGroup G n] [NValuedGroupAction G Y n] :
    NValuedActionHom G Y Y n where
  toFun y := y
  map_nvSmul' _ _ := by simp

/-- The identity equivariant map acts as the identity function. -/
@[simp]
theorem id_apply {G Y : Type*} {n : ℕ} [NValuedGroup G n] [NValuedGroupAction G Y n] (y : Y) :
    id G Y n y = y := by
  rfl

section BasicHom

variable {G Y Z W : Type*} {n : ℕ} [NValuedGroup G n]
variable [NValuedGroupAction G Y n] [NValuedGroupAction G Z n] [NValuedGroupAction G W n]

/-- Extensionality for `NValuedActionHom`. -/
@[ext]
theorem ext {f₁ f₂ : NValuedActionHom G Y Z n} (h : ∀ y : Y, f₁ y = f₂ y) : f₁ = f₂ :=
  DFunLike.ext f₁ f₂ h

/-- Coercing `NValuedActionHom.mk` applies its underlying function. -/
@[simp]
theorem coe_mk (f : Y → Z) (hf) :
    ⇑(NValuedActionHom.mk (G := G) (n := n) f hf) = f := by
  rfl

/-- Underlying `toFun` agrees with function coercion. -/
@[simp]
theorem toFun_eq_coe (f : NValuedActionHom G Y Z n) : f.toFun = ⇑f := by
  rfl

/-- Equivariant maps commute with `nvSmul`. -/
@[simp]
theorem map_nvSmul (f : NValuedActionHom G Y Z n) (g : G) (y : Y) :
    (NValuedGroupAction.nvSmul (n := n) g y).map f =
      NValuedGroupAction.nvSmul (n := n) g (f y) :=
  f.map_nvSmul' g y

/-- Underlying coercion satisfies `NValuedGroupAction.IsEquivariant`. -/
theorem isEquivariant (f : NValuedActionHom G Y Z n) :
    NValuedGroupAction.IsEquivariant (G := G) (n := n) f :=
  f.map_nvSmul

/-- Equivariant maps commute with `actionIter`. -/
@[simp]
theorem map_actionIter (f : NValuedActionHom G Y Z n) (g : G) (y : Y) (k : ℕ) :
    (NValuedGroupAction.actionIter (G := G) (n := n) g y k).map f =
      NValuedGroupAction.actionIter (G := G) (n := n) g (f y) k :=
  f.isEquivariant.map_actionIter g y k

/-- Composition of `G`-equivariant maps. -/
def comp (f₂ : NValuedActionHom G Z W n) (f₁ : NValuedActionHom G Y Z n) :
    NValuedActionHom G Y W n where
  toFun y := f₂ (f₁ y)
  map_nvSmul' g y := by
    change ((NValuedGroupAction.nvSmul (n := n) g y).map (f₂ ∘ f₁)) =
      NValuedGroupAction.nvSmul (n := n) g (f₂ (f₁ y))
    rw [← Sym.map_map, f₁.map_nvSmul, f₂.map_nvSmul]

/-- Composition acts by function composition. -/
@[simp]
theorem comp_apply (f₂ : NValuedActionHom G Z W n) (f₁ : NValuedActionHom G Y Z n) (y : Y) :
    f₂.comp f₁ y = f₂ (f₁ y) := by
  rfl

/-- Composition of equivariant maps is associative. -/
theorem comp_assoc {U : Type*} [NValuedGroupAction G U n]
    (f₃ : NValuedActionHom G W U n) (f₂ : NValuedActionHom G Z W n)
    (f₁ : NValuedActionHom G Y Z n) : (f₃.comp f₂).comp f₁ = f₃.comp (f₂.comp f₁) := by
  rfl

/-- Left identity law for equivariant map composition. -/
@[simp]
theorem id_comp (f : NValuedActionHom G Y Z n) : (id G Z n).comp f = f := by
  ext y
  rfl

/-- Right identity law for equivariant map composition. -/
@[simp]
theorem comp_id (f : NValuedActionHom G Y Z n) : f.comp (id G Y n) = f := by
  ext y
  rfl

/-- Preimages of `G`-invariant subsets under equivariant maps are `G`-invariant. -/
theorem isInvariant_preimage (f : NValuedActionHom G Y Z n) {T : Set Z}
    (hT : NValuedGroupAction.IsInvariant G n T) :
    NValuedGroupAction.IsInvariant G n (f ⁻¹' T) := by
  intro g y hy z hz
  change f z ∈ T
  apply hT g (f y) hy (f z)
  rw [← f.map_nvSmul]
  exact Sym.mem_map.2 ⟨z, hz, rfl⟩

/-- Images of `G`-invariant subsets under equivariant maps are `G`-invariant. -/
theorem isInvariant_image (f : NValuedActionHom G Y Z n) {S : Set Y}
    (hS : NValuedGroupAction.IsInvariant G n S) :
    NValuedGroupAction.IsInvariant G n (f '' S) := by
  rintro g _ ⟨y, hy, rfl⟩ z hz
  rw [← f.map_nvSmul, Sym.mem_map] at hz
  rcases hz with ⟨w, hw, rfl⟩
  exact ⟨w, hS g y hy w hw, rfl⟩

/-- An equivariant map sends `orbit G n y` into `orbit G n (f y)`. -/
theorem orbit_map_subset (f : NValuedActionHom G Y Z n) (y : Y) :
    f '' NValuedGroupAction.orbit G n y ⊆ NValuedGroupAction.orbit G n (f y) := by
  rintro _ ⟨w, ⟨g, hwg⟩, rfl⟩
  refine ⟨g, ?_⟩
  rw [← f.map_nvSmul]
  exact Sym.mem_map.2 ⟨w, hwg, rfl⟩

/-- Surjective equivariant maps preserve transitivity of `n`-valued actions. -/
theorem isTransitive_of_surjective (f : NValuedActionHom G Y Z n)
    (hf : Function.Surjective f) (ht : NValuedGroupAction.IsTransitive G Y n) :
    NValuedGroupAction.IsTransitive G Z n := by
  intro z₁ z₂
  obtain ⟨y₁, rfl⟩ := hf z₁
  obtain ⟨y₂, rfl⟩ := hf z₂
  obtain ⟨g, hg⟩ := ht y₁ y₂
  refine ⟨g, ?_⟩
  rw [← f.map_nvSmul]
  exact Sym.mem_map.2 ⟨y₂, hg, rfl⟩

end BasicHom

section DerivedHom

/-- Promote a `φ`-semiequivariant map `f : Y → Z` (for `φ : NValuedGroupHom G H n`) to an
`NValuedActionHom` into the pulled-back action `compHom Z φ`. -/
def ofSemiEquivariant {G H Y Z : Type*} {n : ℕ} [NValuedGroup G n] [NValuedGroup H n]
    [NValuedGroupAction G Y n] [NValuedGroupAction H Z n]
    (φ : NValuedGroupHom G H n) (f : Y → Z)
    (hf : NValuedGroupAction.IsSemiEquivariant (n := n) φ f) :
    @NValuedActionHom G Y Z n _ _ (NValuedGroupAction.compHom Z φ) :=
  let _ := NValuedGroupAction.compHom Z φ
  { toFun := f
    map_nvSmul' := hf }

/-- Pull back an `H`-equivariant map along an `n`-valued group homomorphism `φ : G → H`. -/
def compHom {G H U V : Type*} {n : ℕ} [NValuedGroup G n] [NValuedGroup H n]
    [NValuedGroupAction H U n] [NValuedGroupAction H V n]
    (φ : NValuedGroupHom G H n) (f : NValuedActionHom H U V n) :
    @NValuedActionHom G U V n _ (NValuedGroupAction.compHom U φ)
      (NValuedGroupAction.compHom V φ) :=
  let _ := NValuedGroupAction.compHom U φ
  let _ := NValuedGroupAction.compHom V φ
  { toFun := f
    map_nvSmul' := fun g u ↦ f.map_nvSmul (φ g) u }

/-- Left inclusion into a disjoint union `sumAction` is `G`-equivariant. -/
def inlHom (G Y Z : Type*) (n : ℕ) [NValuedGroup G n]
    [NValuedGroupAction G Y n] [NValuedGroupAction G Z n] :
    @NValuedActionHom G Y (Y ⊕ Z) n _ _ (NValuedGroupAction.sumAction G Y Z n) :=
  let _ := NValuedGroupAction.sumAction G Y Z n
  { toFun := Sum.inl
    map_nvSmul' := fun _ _ ↦ rfl }

/-- Right inclusion into a disjoint union `sumAction` is `G`-equivariant. -/
def inrHom (G Y Z : Type*) (n : ℕ) [NValuedGroup G n]
    [NValuedGroupAction G Y n] [NValuedGroupAction G Z n] :
    @NValuedActionHom G Z (Y ⊕ Z) n _ _ (NValuedGroupAction.sumAction G Y Z n) :=
  let _ := NValuedGroupAction.sumAction G Y Z n
  { toFun := Sum.inr
    map_nvSmul' := fun _ _ ↦ rfl }

/-- Subtype inclusion from an invariant subset is `G`-equivariant. -/
def subtypeValHom {G Y : Type*} {n : ℕ} [NValuedGroup G n] [NValuedGroupAction G Y n]
    {S : Set Y} (hS : NValuedGroupAction.IsInvariant G n S) :
    @NValuedActionHom G S Y n _ (NValuedGroupAction.ofInvariant hS) _ :=
  let _ := NValuedGroupAction.ofInvariant hS
  { toFun := Subtype.val
    map_nvSmul' := fun g y ↦ by
      change (((NValuedGroupAction.nvSmul (n := n) g y.1).attach.map
        (fun x ↦ (⟨x.1, hS g y.1 y.2 x.1 x.2⟩ : S))).map Subtype.val) =
        NValuedGroupAction.nvSmul (n := n) g y.1
      rw [Sym.map_map]
      exact Sym.attach_map_coe _ }

end DerivedHom

end NValuedActionHom

/-- A bundled isomorphism of `n`-valued `G`-actions is a `G`-equivariant bijection. -/
structure NValuedActionEquiv (G Y Z : Type*) (n : ℕ) [NValuedGroup G n]
    [NValuedGroupAction G Y n] [NValuedGroupAction G Z n] extends Y ≃ Z where
  /-- Equivariance with respect to the `n`-valued action of `G`. -/
  map_nvSmul' : ∀ g : G, ∀ y : Y,
    (NValuedGroupAction.nvSmul (n := n) g y).map toFun =
      NValuedGroupAction.nvSmul (n := n) g (toFun y)

namespace NValuedActionEquiv

/-- `EquivLike` instance for `NValuedActionEquiv`. -/
instance instEquivLike {G Y Z : Type*} {n : ℕ} [NValuedGroup G n]
    [NValuedGroupAction G Y n] [NValuedGroupAction G Z n] :
    EquivLike (NValuedActionEquiv G Y Z n) Y Z where
  coe e := e.toFun
  inv e := e.invFun
  left_inv e := e.left_inv
  right_inv e := e.right_inv
  coe_injective' e₁ e₂ h₁ _ := by
    cases e₁
    cases e₂
    congr
    exact Equiv.coe_fn_injective h₁

/-- The identity isomorphism of an `n`-valued `G`-set. -/
def refl (G Y : Type*) (n : ℕ) [NValuedGroup G n] [NValuedGroupAction G Y n] :
    NValuedActionEquiv G Y Y n where
  toEquiv := Equiv.refl Y
  map_nvSmul' _ _ := by simp

/-- The identity isomorphism acts as the identity function. -/
@[simp]
theorem refl_apply {G Y : Type*} {n : ℕ} [NValuedGroup G n] [NValuedGroupAction G Y n] (y : Y) :
    refl G Y n y = y := by
  rfl

variable {G Y Z W : Type*} {n : ℕ} [NValuedGroup G n]
variable [NValuedGroupAction G Y n] [NValuedGroupAction G Z n] [NValuedGroupAction G W n]

/-- Extensionality for `NValuedActionEquiv`. -/
@[ext]
theorem ext {e₁ e₂ : NValuedActionEquiv G Y Z n} (h : ∀ y : Y, e₁ y = e₂ y) : e₁ = e₂ :=
  DFunLike.ext e₁ e₂ h

/-- Applying the underlying `Equiv` agrees with applying the `NValuedActionEquiv`. -/
@[simp]
theorem coe_toEquiv (e : NValuedActionEquiv G Y Z n) : ⇑e.toEquiv = e := by
  rfl

/-- Isomorphisms commute with `nvSmul`. -/
@[simp]
theorem map_nvSmul (e : NValuedActionEquiv G Y Z n) (g : G) (y : Y) :
    (NValuedGroupAction.nvSmul (n := n) g y).map e =
      NValuedGroupAction.nvSmul (n := n) g (e y) :=
  e.map_nvSmul' g y

/-- Forget the inverse map of an action isomorphism to obtain an `NValuedActionHom`. -/
def toNValuedActionHom (e : NValuedActionEquiv G Y Z n) : NValuedActionHom G Y Z n where
  toFun := e
  map_nvSmul' := e.map_nvSmul

/-- Applying `toNValuedActionHom` agrees with applying the isomorphism. -/
@[simp]
theorem toNValuedActionHom_apply (e : NValuedActionEquiv G Y Z n) (y : Y) :
    e.toNValuedActionHom y = e y := by
  rfl

/-- The forgetful map `toNValuedActionHom` is injective. -/
theorem toNValuedActionHom_injective :
    Function.Injective (toNValuedActionHom (G := G) (Y := Y) (Z := Z) (n := n)) :=
  fun _ _ h ↦ ext fun y ↦ DFunLike.congr_fun h y

/-- The inverse of an isomorphism of `n`-valued `G`-actions. -/
def symm (e : NValuedActionEquiv G Y Z n) : NValuedActionEquiv G Z Y n where
  toEquiv := e.toEquiv.symm
  map_nvSmul' g z := by
    apply Sym.map_injective e.toEquiv.injective n
    have hl : ((NValuedGroupAction.nvSmul (n := n) g z).map e.toEquiv.symm).map e.toEquiv =
        NValuedGroupAction.nvSmul (n := n) g z := by
      rw [Sym.map_map, Equiv.self_comp_symm, Sym.map_id]
    have hr : (NValuedGroupAction.nvSmul (n := n) g (e.toEquiv.symm z)).map e.toEquiv =
        NValuedGroupAction.nvSmul (n := n) g z := by
      rw [coe_toEquiv, e.map_nvSmul]
      change NValuedGroupAction.nvSmul (n := n) g (e.toEquiv (e.toEquiv.symm z)) =
        NValuedGroupAction.nvSmul (n := n) g z
      rw [e.toEquiv.apply_symm_apply]
    exact hl.trans hr.symm

/-- Left inverse cancellation for `NValuedActionEquiv.symm`. -/
@[simp]
theorem symm_apply_apply (e : NValuedActionEquiv G Y Z n) (y : Y) : e.symm (e y) = y := by
  exact e.left_inv y

/-- Right inverse cancellation for `NValuedActionEquiv.symm`. -/
@[simp]
theorem apply_symm_apply (e : NValuedActionEquiv G Y Z n) (z : Z) : e (e.symm z) = z := by
  exact e.right_inv z

/-- Double inversion recovers the original isomorphism. -/
@[simp]
theorem symm_symm (e : NValuedActionEquiv G Y Z n) : e.symm.symm = e := by
  ext y
  rfl

/-- The inverse of `refl` is `refl`. -/
@[simp]
theorem symm_refl : (refl G Y n).symm = refl G Y n := by
  rfl

/-- Composition of `n`-valued `G`-action isomorphisms. -/
def trans (e₁ : NValuedActionEquiv G Y Z n) (e₂ : NValuedActionEquiv G Z W n) :
    NValuedActionEquiv G Y W n where
  toEquiv := e₁.toEquiv.trans e₂.toEquiv
  map_nvSmul' g y := by
    change (NValuedGroupAction.nvSmul (n := n) g y).map (e₂ ∘ e₁) =
      NValuedGroupAction.nvSmul (n := n) g (e₂ (e₁ y))
    rw [← Sym.map_map, e₁.map_nvSmul, e₂.map_nvSmul]

/-- Composition of isomorphisms acts as function composition. -/
@[simp]
theorem trans_apply (e₁ : NValuedActionEquiv G Y Z n) (e₂ : NValuedActionEquiv G Z W n) (y : Y) :
    (e₁.trans e₂) y = e₂ (e₁ y) := by
  rfl

/-- Inverting a composition reverses its order. -/
@[simp]
theorem symm_trans (e₁ : NValuedActionEquiv G Y Z n) (e₂ : NValuedActionEquiv G Z W n) :
    (e₁.trans e₂).symm = e₂.symm.trans e₁.symm := by
  ext w
  rfl

/-- Isomorphic `n`-valued `G`-actions share the transitivity property. -/
theorem isTransitive_congr (e : NValuedActionEquiv G Y Z n) :
    NValuedGroupAction.IsTransitive G Y n ↔ NValuedGroupAction.IsTransitive G Z n :=
  ⟨NValuedActionHom.isTransitive_of_surjective e.toNValuedActionHom e.surjective,
    NValuedActionHom.isTransitive_of_surjective e.symm.toNValuedActionHom e.symm.surjective⟩

end NValuedActionEquiv

end Equivariance

namespace NValuedGroup

/-- The canonical left regular action of an `n`-valued group `G` on itself via `nvMul`. -/
instance (priority := 900) selfAction (G : Type*) (n : ℕ) [NValuedGroup G n] :
    NValuedGroupAction G G n where
  nvSmul := nvMul (n := n)
  nvMul_nvSmul := nvMul_assoc (n := n)
  one_nvSmul := one_nvMul (n := n)

/-- Evaluation of `selfAction.nvSmul`. -/
@[simp]
theorem selfAction_nvSmul (G : Type*) (n : ℕ) [NValuedGroup G n] (g x : G) :
    (selfAction G n).nvSmul g x = nvMul (n := n) g x := by
  rfl

/-- Under `selfAction`, iterating `g` starting at `one` recovers `nvPow g k`. -/
@[simp]
theorem actionIter_self_one (G : Type*) (n : ℕ) [NValuedGroup G n] (g : G) (k : ℕ) :
    NValuedGroupAction.actionIter (G := G) (Y := G) (n := n) g (one n) k = nvPow g k := by
  induction k with
  | zero =>
    apply Sym.ext
    rw [NValuedGroupAction.actionIter_zero, nvPow_zero]
  | succ k ih =>
    apply Sym.ext
    rw [NValuedGroupAction.actionIter_succ, ih, nvPow_succ_left]
    rfl

/-- Every `n`-valued group acts transitively on itself by left multiplication. -/
theorem selfAction_isTransitive (G : Type*) (n : ℕ) [NValuedGroup G n] :
    NValuedGroupAction.IsTransitive G G n := by
  intro y z
  have hz : z ∈ PaperLib.Sym.bind (nvMul (n := n) (nvInv n y) y) (nvMul (n := n) z) := by
    rw [PaperLib.Sym.mem_bind]
    exact ⟨one n, nvInv_nvMul y, (mem_nvMul_one z z).2 rfl⟩
  rw [nvMul_assoc (n := n) z (nvInv n y) y, PaperLib.Sym.mem_bind] at hz
  rcases hz with ⟨g, _, hzg⟩
  exact ⟨g, hzg⟩

end NValuedGroup

/-- Every homomorphism of `n`-valued groups induces an equivariant map between left regular
actions (with the target endowed with the pulled-back action `compHom`). -/
def NValuedGroupHom.toNValuedActionHom {G H : Type*} {n : ℕ}
    [NValuedGroup G n] [NValuedGroup H n] (φ : NValuedGroupHom G H n) :
    @NValuedActionHom G G H n _ (NValuedGroup.selfAction G n)
      (NValuedGroupAction.compHom H φ) :=
  let _ := NValuedGroupAction.compHom H φ
  { toFun := φ
    map_nvSmul' := fun g x ↦ (φ.map_nvMul g x).symm }

namespace NValuedGroupAction

section OneValued

/-- Every ordinary group action `MulAction G Y` yields a `1`-valued group action under
`NValuedGroup.ofGroup G`. -/
@[expose, instance_reducible]
def ofMulAction (G Y : Type*) [Group G] [MulAction G Y] :
    @NValuedGroupAction G Y 1 (NValuedGroup.ofGroup G) :=
  let _ := NValuedGroup.ofGroup G
  { nvSmul := fun g y ↦ Sym.oneEquiv (g • y)
    nvMul_nvSmul := fun g₁ g₂ y ↦ by
      simp only [NValuedGroup.ofGroup_nvMul, PaperLib.Sym.bind_oneEquiv, mul_smul]
    one_nvSmul := fun y ↦ by
      apply Sym.ext
      simp [NValuedGroup.ofGroup_one, Sym.oneEquiv_apply, Sym.coe_replicate] }

/-- Evaluation of `ofMulAction.nvSmul`. -/
@[simp]
theorem ofMulAction_nvSmul (G Y : Type*) [Group G] [MulAction G Y] (g : G) (y : Y) :
    @nvSmul G Y 1 (NValuedGroup.ofGroup G) (ofMulAction G Y) g y = Sym.oneEquiv (g • y) := by
  rfl

/-- Every `1`-valued group action of `X` on `Y` determines an ordinary `MulAction X Y` for the
induced group `NValuedGroup.toGroup X`. -/
@[expose, instance_reducible]
def toMulAction (X Y : Type*) [NValuedGroup X 1] [NValuedGroupAction X Y 1] :
    @MulAction X Y (@NValuedGroup.toGroup X _).toMonoid :=
  let _ := NValuedGroup.toGroup X
  { smul := fun g y ↦ Sym.oneEquiv.symm (nvSmul (n := 1) g y)
    one_smul := fun y ↦ by
      change Sym.oneEquiv.symm (nvSmul (n := 1) (NValuedGroup.one 1) y) = y
      rw [one_nvSmul]
      apply PaperLib.Sym.oneEquiv_symm_eq_of_mem
      simp
    mul_smul := fun g₁ g₂ y ↦ by
      have hassoc := nvMul_nvSmul (n := 1) g₁ g₂ y
      set x₂ := Sym.oneEquiv.symm (nvSmul (n := 1) g₂ y)
      set p := Sym.oneEquiv.symm (NValuedGroup.nvMul (n := 1) g₁ g₂)
      have hx₂ : nvSmul (n := 1) g₂ y = Sym.oneEquiv x₂ := (Sym.oneEquiv.apply_symm_apply _).symm
      have hp : NValuedGroup.nvMul (n := 1) g₁ g₂ = Sym.oneEquiv p :=
        (Sym.oneEquiv.apply_symm_apply _).symm
      rw [hx₂, hp, PaperLib.Sym.bind_oneEquiv, PaperLib.Sym.bind_oneEquiv] at hassoc
      have hassoc' : nvSmul (n := 1) g₁ x₂ = nvSmul (n := 1) p y :=
        (Sym.cast (Nat.one_mul 1).symm).injective hassoc
      exact (congrArg Sym.oneEquiv.symm hassoc').symm }

/-- Scalar multiplication in `toMulAction` is the unique element of `nvSmul g y`. -/
@[simp]
theorem toMulAction_smul (X Y : Type*) [NValuedGroup X 1] [NValuedGroupAction X Y 1]
    (g : X) (y : Y) :
    (toMulAction X Y).smul g y = Sym.oneEquiv.symm (nvSmul (n := 1) g y) := by
  rfl

/-- Converting a `1`-valued action to `toMulAction` and back recovers `nvSmul`. -/
theorem ofMulAction_toMulAction_nvSmul (X Y : Type*) [NValuedGroup X 1]
    [NValuedGroupAction X Y 1] (g : X) (y : Y) :
    let _ := NValuedGroup.toGroup X
    let _ := toMulAction X Y
    @nvSmul X Y 1 (NValuedGroup.ofGroup X) (ofMulAction X Y) g y = nvSmul (n := 1) g y := by
  let _ := NValuedGroup.toGroup X
  let _ := toMulAction X Y
  change Sym.oneEquiv (Sym.oneEquiv.symm (nvSmul (n := 1) g y)) = nvSmul (n := 1) g y
  exact Sym.oneEquiv.apply_symm_apply _

/-- Converting a `MulAction` to `ofMulAction` and back recovers `•`. -/
theorem toMulAction_ofMulAction_smul (G Y : Type*) [Group G] [MulAction G Y] (g : G) (y : Y) :
    let _ := NValuedGroup.ofGroup G
    let _ := ofMulAction G Y
    (toMulAction G Y).smul g y = g • y := by
  let _ := NValuedGroup.ofGroup G
  let _ := ofMulAction G Y
  change Sym.oneEquiv.symm (Sym.oneEquiv (g • y)) = g • y
  exact Equiv.symm_apply_apply _ _

/-- Ordinary `MulAction G Y` structures correspond bijectively to `1`-valued actions of
`NValuedGroup.ofGroup G` on `Y`. -/
def mulActionEquivNValuedGroupAction (G Y : Type*) [Group G] :
    MulAction G Y ≃ @NValuedGroupAction G Y 1 (NValuedGroup.ofGroup G) where
  toFun A := @ofMulAction G Y _ A
  invFun B :=
    let _ := NValuedGroup.ofGroup G
    { smul := fun g y ↦ Sym.oneEquiv.symm (B.nvSmul g y)
      one_smul := fun y ↦ by
        have h1 : B.nvSmul (1 : G) y = Sym.oneEquiv y := by
          have h := B.one_nvSmul y
          rw [NValuedGroup.ofGroup_one] at h
          rw [h]
          apply Sym.ext
          simp [Sym.oneEquiv_apply, Sym.coe_replicate]
        change Sym.oneEquiv.symm (B.nvSmul (1 : G) y) = y
        rw [h1, Equiv.symm_apply_apply]
      mul_smul := fun g₁ g₂ y ↦ by
        have hassoc := B.nvMul_nvSmul g₁ g₂ y
        set x₂ := Sym.oneEquiv.symm (B.nvSmul g₂ y)
        have hx₂ : B.nvSmul g₂ y = Sym.oneEquiv x₂ := (Sym.oneEquiv.apply_symm_apply _).symm
        rw [hx₂, NValuedGroup.ofGroup_nvMul, PaperLib.Sym.bind_oneEquiv,
          PaperLib.Sym.bind_oneEquiv] at hassoc
        have hassoc' : B.nvSmul g₁ x₂ = B.nvSmul (g₁ * g₂) y :=
          (Sym.cast (Nat.one_mul 1).symm).injective hassoc
        exact (congrArg Sym.oneEquiv.symm hassoc').symm }
  left_inv A := by
    let _ := A
    let _ := NValuedGroup.ofGroup G
    ext g y
    change Sym.oneEquiv.symm (Sym.oneEquiv (g • y)) = g • y
    exact Equiv.symm_apply_apply _ _
  right_inv B := by
    let _ := NValuedGroup.ofGroup G
    apply @NValuedGroupAction.ext G Y 1 (NValuedGroup.ofGroup G)
    intro g y
    change Sym.oneEquiv (Sym.oneEquiv.symm (B.nvSmul g y)) = B.nvSmul g y
    exact Sym.oneEquiv.apply_symm_apply _

/-- Under `ofMulAction`, `1`-valued equivariance coincides with ordinary `G`-equivariance. -/
theorem isEquivariant_ofMulAction_iff {G Y Z : Type*} [Group G] [MulAction G Y] [MulAction G Z]
    (f : Y → Z) :
    @IsEquivariant G Y Z 1 (NValuedGroup.ofGroup G) (ofMulAction G Y) (ofMulAction G Z) f ↔
      ∀ g : G, ∀ y : Y, f (g • y) = g • f y := by
  let _ := NValuedGroup.ofGroup G
  let _ := ofMulAction G Y
  let _ := ofMulAction G Z
  refine ⟨fun hf g y ↦ ?_, fun hf g y ↦ ?_⟩
  · have h := hf g y
    simp only [ofMulAction_nvSmul, id_eq] at h
    apply Sym.oneEquiv.injective
    rw [← h]
    apply Sym.ext
    simp [Sym.oneEquiv_apply]
  · apply Sym.ext
    simp [Sym.oneEquiv_apply, hf g y]

end OneValued

section TwoValuedExamples

/-- The canonical left regular action of `NValuedGroup.natTwoValued` on `ℕ`. -/
@[expose, instance_reducible]
def natTwoValuedSelf : @NValuedGroupAction ℕ ℕ 2 NValuedGroup.natTwoValued :=
  @NValuedGroup.selfAction ℕ 2 NValuedGroup.natTwoValued

/-- Evaluation of `natTwoValuedSelf.nvSmul`. -/
theorem natTwoValuedSelf_nvSmul (x y : ℕ) :
    @nvSmul ℕ ℕ 2 NValuedGroup.natTwoValued natTwoValuedSelf x y =
      (x + y) ::ₛ Int.natAbs ((x : ℤ) - y) ::ₛ Sym.nil := by
  rfl

/-- Non-triviality check for `natTwoValuedSelf`: `3` acts on `5` by `[8, 2] ≠ [5, 5]`. -/
theorem natTwoValuedSelf_nontrivial :
    8 ∈ @nvSmul ℕ ℕ 2 NValuedGroup.natTwoValued natTwoValuedSelf 3 5 ∧
      2 ∈ @nvSmul ℕ ℕ 2 NValuedGroup.natTwoValued natTwoValuedSelf 3 5 ∧
      @nvSmul ℕ ℕ 2 NValuedGroup.natTwoValued natTwoValuedSelf 3 5 ≠ Sym.replicate 2 5 := by
  refine ⟨by simp, by simp, fun h ↦ ?_⟩
  have h8 : (8 : ℕ) ∈ Sym.replicate 2 5 :=
    h ▸ (by simp : (8 : ℕ) ∈ @nvSmul ℕ ℕ 2 NValuedGroup.natTwoValued natTwoValuedSelf 3 5)
  simp at h8

/-- Helper identity for `natTwoValuedAddCommGroupAction` associativity. -/
private theorem natTwoValuedAddCommGroup_assoc {A : Type*} [AddCommGroup A] (v : A)
    (x₁ x₂ : ℕ) (a : A) :
    ((PaperLib.Sym.bind ((a + x₂ • v) ::ₛ (a - x₂ • v) ::ₛ Sym.nil)
      (fun z ↦ (z + x₁ • v) ::ₛ (z - x₁ • v) ::ₛ Sym.nil) : Sym A 4) : Multiset A) =
      ((PaperLib.Sym.bind ((x₁ + x₂) ::ₛ Int.natAbs ((x₁ : ℤ) - x₂) ::ₛ Sym.nil)
        (fun h ↦ (a + h • v) ::ₛ (a - h • v) ::ₛ Sym.nil) : Sym A 4) : Multiset A) := by
  simp only [PaperLib.Sym.coe_bind, Sym.coe_cons, Sym.coe_nil, Multiset.cons_bind,
    Multiset.zero_bind, add_zero, Multiset.cons_add, Multiset.zero_add]
  have hplus : a + (x₁ + x₂) • v = a + x₂ • v + x₁ • v := by
    rw [add_nsmul, add_comm (x₁ • v) (x₂ • v), add_assoc]
  have hminus : a - (x₁ + x₂) • v = a - x₂ • v - x₁ • v := by
    rw [add_nsmul, add_comm (x₁ • v) (x₂ • v), sub_add_eq_sub_sub]
  by_cases hle : x₂ ≤ x₁
  · have habs : Int.natAbs ((x₁ : ℤ) - x₂) = x₁ - x₂ := by omega
    have hdiff : (x₁ - x₂) • v = x₁ • v - x₂ • v :=
      eq_sub_of_add_eq (by rw [← add_nsmul, Nat.sub_add_cancel hle])
    have h1 : a + Int.natAbs ((x₁ : ℤ) - x₂) • v = a - x₂ • v + x₁ • v := by
      rw [habs, hdiff, ← add_sub_assoc, add_sub_right_comm]
    have h2 : a - Int.natAbs ((x₁ : ℤ) - x₂) • v = a + x₂ • v - x₁ • v := by
      rw [habs, hdiff, sub_sub_eq_add_sub, add_sub_right_comm]
    rw [hplus, hminus, h1, h2]
    rw [Multiset.cons_swap (a - x₂ • v - x₁ • v) (a - x₂ • v + x₁ • v)]
    rw [Multiset.cons_swap (a - x₂ • v - x₁ • v) (a + x₂ • v - x₁ • v)]
    rw [Multiset.cons_swap (a - x₂ • v + x₁ • v) (a + x₂ • v - x₁ • v)]
  · have hle' : x₁ ≤ x₂ := Nat.le_of_not_ge hle
    have habs : Int.natAbs ((x₁ : ℤ) - x₂) = x₂ - x₁ := by omega
    have hdiff : (x₂ - x₁) • v = x₂ • v - x₁ • v :=
      eq_sub_of_add_eq (by rw [← add_nsmul, Nat.sub_add_cancel hle'])
    have h1 : a + Int.natAbs ((x₁ : ℤ) - x₂) • v = a + x₂ • v - x₁ • v := by
      rw [habs, hdiff, ← add_sub_assoc]
    have h2 : a - Int.natAbs ((x₁ : ℤ) - x₂) • v = a - x₂ • v + x₁ • v := by
      rw [habs, hdiff, sub_sub_eq_add_sub, add_sub_right_comm]
    rw [hplus, hminus, h1, h2]
    rw [Multiset.cons_swap (a - x₂ • v - x₁ • v) (a + x₂ • v - x₁ • v)]
    rw [Multiset.cons_swap (a - x₂ • v - x₁ • v) (a - x₂ • v + x₁ • v)]

/-- The canonical 2-valued action of `natTwoValued` (`ℕ`) on any `AddCommGroup A` with step
`v : A`, defined by `nvSmul x a = [a + x • v, a - x • v]`. -/
@[expose, instance_reducible]
def natTwoValuedAddCommGroupAction (A : Type*) [AddCommGroup A] (v : A) :
    @NValuedGroupAction ℕ A 2 NValuedGroup.natTwoValued :=
  let _ := NValuedGroup.natTwoValued
  { nvSmul := fun x a ↦ (a + x • v) ::ₛ (a - x • v) ::ₛ Sym.nil
    nvMul_nvSmul := fun x₁ x₂ a ↦ by
      exact Sym.ext (natTwoValuedAddCommGroup_assoc v x₁ x₂ a)
    one_nvSmul := fun a ↦ by
      apply Sym.ext
      simp [Sym.coe_cons, Sym.coe_replicate] }

/-- Evaluation of `natTwoValuedAddCommGroupAction.nvSmul`. -/
@[simp]
theorem natTwoValuedAddCommGroupAction_nvSmul (A : Type*) [AddCommGroup A] (v : A)
    (x : ℕ) (a : A) :
    @nvSmul ℕ A 2 NValuedGroup.natTwoValued (natTwoValuedAddCommGroupAction A v) x a =
      (a + x • v) ::ₛ (a - x • v) ::ₛ Sym.nil := by
  rfl

/-- Concrete non-self 2-valued action of `natTwoValued` (`ℕ`) on `ℤ` given by
`nvSmul x z = [z + x, z - x]`. -/
@[expose, instance_reducible]
def natTwoValuedIntAction : @NValuedGroupAction ℕ ℤ 2 NValuedGroup.natTwoValued :=
  natTwoValuedAddCommGroupAction ℤ 1

/-- Evaluation of `natTwoValuedIntAction.nvSmul`. -/
theorem natTwoValuedIntAction_nvSmul (x : ℕ) (z : ℤ) :
    @nvSmul ℕ ℤ 2 NValuedGroup.natTwoValued natTwoValuedIntAction x z =
      (z + x) ::ₛ (z - x) ::ₛ Sym.nil := by
  change (z + x • (1 : ℤ)) ::ₛ (z - x • (1 : ℤ)) ::ₛ Sym.nil = (z + x) ::ₛ (z - x) ::ₛ Sym.nil
  simp

/-- Non-triviality check for `natTwoValuedIntAction`: `3` sends `10 : ℤ` to `[13, 7]`. -/
theorem natTwoValuedIntAction_nontrivial :
    (13 : ℤ) ∈ @nvSmul ℕ ℤ 2 NValuedGroup.natTwoValued natTwoValuedIntAction 3 10 ∧
      (7 : ℤ) ∈ @nvSmul ℕ ℤ 2 NValuedGroup.natTwoValued natTwoValuedIntAction 3 10 ∧
      @nvSmul ℕ ℤ 2 NValuedGroup.natTwoValued natTwoValuedIntAction 3 10 ≠
        Sym.replicate 2 (10 : ℤ) := by
  refine ⟨by simp, by simp, fun h ↦ ?_⟩
  have h13 : (13 : ℤ) ∈ Sym.replicate 2 (10 : ℤ) :=
    h ▸ (by simp :
      (13 : ℤ) ∈ @nvSmul ℕ ℤ 2 NValuedGroup.natTwoValued natTwoValuedIntAction 3 10)
  simp at h13

/-- The 2-valued action `natTwoValuedIntAction` of `ℕ` on `ℤ` is transitive. -/
theorem natTwoValuedIntAction_isTransitive :
    @IsTransitive ℕ ℤ 2 NValuedGroup.natTwoValued natTwoValuedIntAction := by
  let _ := NValuedGroup.natTwoValued
  let _ := natTwoValuedIntAction
  intro y z
  refine ⟨Int.natAbs (z - y), ?_⟩
  rw [natTwoValuedIntAction_nvSmul]
  simp only [Sym.mem_cons, Sym.notMem_nil, or_false]
  omega

/-- `natTwoValuedIntAction` has empty fixed-point set. -/
@[simp]
theorem natTwoValuedIntAction_fixedPoints :
    @fixedPoints ℕ ℤ 2 NValuedGroup.natTwoValued natTwoValuedIntAction = ∅ := by
  let _ := NValuedGroup.natTwoValued
  let _ := natTwoValuedIntAction
  ext z
  simp only [mem_fixedPoints_iff_forall_mem, Set.mem_empty_iff_false, iff_false, not_forall]
  refine ⟨1, z + 1, ?_, by omega⟩
  simp

/-- Taking absolute values `Int.natAbs : ℤ → ℕ` is a surjective equivariant map from
`natTwoValuedIntAction` to `natTwoValuedSelf`. -/
def natAbsActionHom :
    @NValuedActionHom ℕ ℤ ℕ 2 NValuedGroup.natTwoValued
      natTwoValuedIntAction natTwoValuedSelf :=
  @NValuedActionHom.mk ℕ ℤ ℕ 2 NValuedGroup.natTwoValued
    natTwoValuedIntAction natTwoValuedSelf Int.natAbs fun x z ↦ by
      apply Sym.ext
      simp only [natTwoValuedIntAction_nvSmul, natTwoValuedSelf_nvSmul, Sym.coe_map, Sym.coe_cons,
        Sym.coe_nil, Multiset.map_cons, Multiset.map_zero]
      by_cases hz : 0 ≤ z
      · have h1 : (z + x).natAbs = x + z.natAbs := by omega
        have h2 : (z - x).natAbs = Int.natAbs ((x : ℤ) - z.natAbs) := by omega
        rw [h1, h2]
      · have h1 : (z + x).natAbs = Int.natAbs ((x : ℤ) - z.natAbs) := by omega
        have h2 : (z - x).natAbs = x + z.natAbs := by omega
        rw [h1, h2, Multiset.cons_swap]

/-- Evaluation of `natAbsActionHom`. -/
@[simp]
theorem natAbsActionHom_apply (z : ℤ) : natAbsActionHom z = z.natAbs := by
  rfl

/-- `natAbsActionHom` is surjective. -/
theorem natAbsActionHom_surjective : Function.Surjective natAbsActionHom :=
  fun n ↦ ⟨(n : ℤ), by simp⟩

/-- The canonical left regular action of `NValuedGroup.boolTwoValued` on `Bool`. -/
@[expose, instance_reducible]
def boolTwoValuedSelf : @NValuedGroupAction Bool Bool 2 NValuedGroup.boolTwoValued :=
  @NValuedGroup.selfAction Bool 2 NValuedGroup.boolTwoValued

/-- Evaluation of `boolTwoValuedSelf.nvSmul`. -/
theorem boolTwoValuedSelf_nvSmul (x y : Bool) :
    @nvSmul Bool Bool 2 NValuedGroup.boolTwoValued boolTwoValuedSelf x y =
      NValuedGroup.boolTwoValued.nvMul x y := by
  rfl

private theorem fin3_cases (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 :=
  match i with
  | ⟨0, _⟩ => Or.inl rfl
  | ⟨1, _⟩ => Or.inr (Or.inl rfl)
  | ⟨2, _⟩ => Or.inr (Or.inr rfl)

/-- Concrete 2-valued action of `NValuedGroup.boolTwoValued` on `Fin 3`, modeling the
`{±1}`-symmetrized translation action of `ℤ / 3ℤ` on `Fin 3`. -/
@[expose, instance_reducible]
def boolTwoValuedFin3Action : @NValuedGroupAction Bool (Fin 3) 2 NValuedGroup.boolTwoValued :=
  let _ := NValuedGroup.boolTwoValued
  { nvSmul := fun g i ↦ match g with
      | false => Sym.replicate 2 i
      | true => (i + 1) ::ₛ (i - 1) ::ₛ Sym.nil
    nvMul_nvSmul := fun g₁ g₂ i ↦ by
      cases g₁ <;> cases g₂ <;> rcases fin3_cases i with rfl | rfl | rfl <;>
        · apply Sym.ext
          ext c
          rcases fin3_cases c with rfl | rfl | rfl <;>
            simp [Sym.coe_cons, Sym.coe_replicate]
    one_nvSmul := fun _ ↦ rfl }

/-- Evaluation of `boolTwoValuedFin3Action.nvSmul`. -/
@[simp]
theorem boolTwoValuedFin3Action_nvSmul (g : Bool) (i : Fin 3) :
    @nvSmul Bool (Fin 3) 2 NValuedGroup.boolTwoValued boolTwoValuedFin3Action g i = match g with
      | false => Sym.replicate 2 i
      | true => (i + 1) ::ₛ (i - 1) ::ₛ Sym.nil := by
  rfl

/-- Non-triviality check for `boolTwoValuedFin3Action`: `true` maps `0` to `[1, 2]`. -/
theorem boolTwoValuedFin3Action_nontrivial :
    (1 : Fin 3) ∈
        @nvSmul Bool (Fin 3) 2 NValuedGroup.boolTwoValued boolTwoValuedFin3Action true 0 ∧
      (2 : Fin 3) ∈
        @nvSmul Bool (Fin 3) 2 NValuedGroup.boolTwoValued boolTwoValuedFin3Action true 0 ∧
      @nvSmul Bool (Fin 3) 2 NValuedGroup.boolTwoValued boolTwoValuedFin3Action true 0 ≠
        Sym.replicate 2 (0 : Fin 3) := by
  refine ⟨by simp, by simp, fun h ↦ ?_⟩
  have h1 : (1 : Fin 3) ∈ Sym.replicate 2 (0 : Fin 3) :=
    h ▸ (by simp : (1 : Fin 3) ∈
      @nvSmul Bool (Fin 3) 2 NValuedGroup.boolTwoValued boolTwoValuedFin3Action true 0)
  simp at h1

/-- `boolTwoValuedFin3Action` is transitive on `Fin 3`. -/
theorem boolTwoValuedFin3Action_isTransitive :
    @IsTransitive Bool (Fin 3) 2 NValuedGroup.boolTwoValued boolTwoValuedFin3Action := by
  let _ := NValuedGroup.boolTwoValued
  let _ := boolTwoValuedFin3Action
  intro i j
  rcases eq_or_ne i j with rfl | hij
  · exact ⟨false, by simp⟩
  · refine ⟨true, ?_⟩
    rcases fin3_cases i with rfl | rfl | rfl <;>
      rcases fin3_cases j with rfl | rfl | rfl <;>
      first | exact absurd rfl hij | simp

/-- `boolTwoValuedFin3Action` has no global fixed points on `Fin 3`. -/
@[simp]
theorem boolTwoValuedFin3Action_fixedPoints :
    @fixedPoints Bool (Fin 3) 2 NValuedGroup.boolTwoValued boolTwoValuedFin3Action = ∅ := by
  let _ := NValuedGroup.boolTwoValued
  let _ := boolTwoValuedFin3Action
  ext i
  simp only [mem_fixedPoints_iff_forall_mem, Set.mem_empty_iff_false, iff_false, not_forall]
  refine ⟨true, i + 1, by simp, ?_⟩
  rcases fin3_cases i with rfl | rfl | rfl <;> decide

/-- The canonical quotient map `Fin 3 → Bool` sending `0 ↦ false` and `1, 2 ↦ true` is a
surjective `NValuedActionHom` from `boolTwoValuedFin3Action` to `boolTwoValuedSelf`. -/
def fin3ToBoolActionHom :
    @NValuedActionHom Bool (Fin 3) Bool 2 NValuedGroup.boolTwoValued
      boolTwoValuedFin3Action boolTwoValuedSelf :=
  @NValuedActionHom.mk Bool (Fin 3) Bool 2 NValuedGroup.boolTwoValued
    boolTwoValuedFin3Action boolTwoValuedSelf (fun i ↦ i != 0) fun g i ↦ by
      cases g
      · apply Sym.ext
        simp [Sym.coe_replicate]
      · apply Sym.ext
        rcases fin3_cases i with rfl | rfl | rfl <;>
          · ext c
            cases c <;> decide

/-- Evaluation of `fin3ToBoolActionHom`. -/
@[simp]
theorem fin3ToBoolActionHom_apply (i : Fin 3) : fin3ToBoolActionHom i = (i != 0) := by
  rfl

/-- `fin3ToBoolActionHom` is surjective. -/
theorem fin3ToBoolActionHom_surjective : Function.Surjective fin3ToBoolActionHom := by
  intro b
  cases b
  · exact ⟨0, by simp⟩
  · exact ⟨1, by simp⟩

end TwoValuedExamples

end NValuedGroupAction

end PaperLib.Group
