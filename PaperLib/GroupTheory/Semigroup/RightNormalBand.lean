module

public import PaperLib.GroupTheory.Monoid.RegularElement
public import Mathlib.Algebra.Group.Equiv.Defs
public import Mathlib.Algebra.Group.Subsemigroup.Defs
public import Mathlib.Basic.Finite.Defs
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Pi

/-!
# Right-Normal Bands, Semilattices, and Systems of Equations

This module develops the structure theory of semilattices and right-normal bands (idempotent
semigroups satisfying `r * s * t = s * r * t`), their $\mathcal{J}$-equivalence quotient
semilattice, the strong semilattice of right-zero semigroups construction, and the lifting of
minimal semilattice solutions to right-normal bands, all proved under standard Lean axioms.

## Main definitions

- `PaperLib.Semigroup.IsSemilattice`: class of commutative idempotent semigroups.
- `PaperLib.Semigroup.IsRightNormalBand`: class of idempotent semigroups satisfying
  `r * s * t = s * r * t`.
- `PaperLib.Semigroup.RightNormalBand.Quotient`: the quotient semilattice `S / ~` by Green's
  $\mathcal{J}$-equivalence `JEquiv`.
- `PaperLib.Semigroup.RightNormalBand.StrongSemilattice` and `StrongTotal`: the strong semilattice
  of right-zero semigroups `Σ α : Λ, X α` induced by functorial transition maps over `Λ`.
- `PaperLib.Semigroup.SemigroupEquations` and `PaperLib.Semigroup.SemigroupEquations.IsSolution`:
  systems of ternary product equations `x₁ * x₂ = x₃` and constant equations `x = c` over a
  semigroup.

## Main results

- `PaperLib.Semigroup.IsRightNormalBand.mul_eq_of_jEquiv`: in a right-normal band, `s ~ s'`
  implies `s * t = s' * t` for every `t`.
- `PaperLib.Semigroup.RightNormalBand.instIsSemilatticeQuotient`: the quotient `S / ~` of a
  right-normal band is a semilattice.
- `PaperLib.Semigroup.Semilattice.exists_minimal_solution`: every solvable system of equations
  over a finite semilattice has a unique minimal solution with respect to $\sqsubseteq$.
- `PaperLib.Semigroup.RightNormalBand.solvable_iff_exists_solution_in_minimal`: a system of
  equations over a right-normal band is solvable if and only if it has a solution taking values in
  the $\sim$-classes of the minimal solution of the projected semilattice system.

## References

- M. Petrich, *Lectures in Semigroups*, John Wiley & Sons, 1977.
- O. Klíma, P. Tesson, and D. Thérien, *Dichotomies in the complexity of solving systems of
  equations over finite semigroups*, Theory Comput. Syst. 40(3), 263–297, 2007,
  doi:10.1007/s00224-005-1279-2.
- A. Larrauri and S. Živný, *Solving promise equations over monoids and groups*, ACM Trans.
  Comput. Logic 26(1), Article 3, 2024, doi:10.1145/3698106.
-/

public section

namespace PaperLib

namespace Semigroup

/-- A **semilattice** (in semigroup theory) is a commutative idempotent semigroup. -/
class IsSemilattice (S : Type*) [CommSemigroup S] : Prop where
  /-- Every element is idempotent. -/
  mul_self : ∀ s : S, s * s = s

/-- A **right-normal band** is an idempotent semigroup satisfying `r * s * t = s * r * t`. -/
class IsRightNormalBand (S : Type*) [Semigroup S] : Prop where
  /-- Every element is idempotent. -/
  mul_self : ∀ s : S, s * s = s
  /-- Left-commutativity of products: `r * s * t = s * r * t`. -/
  right_normal : ∀ r s t : S, r * s * t = s * r * t

@[simp]
theorem IsSemilattice.mul_self' {S : Type*} [CommSemigroup S] [IsSemilattice S] (s : S) :
    s * s = s :=
  IsSemilattice.mul_self s

@[simp]
theorem IsRightNormalBand.mul_self' {S : Type*} [Semigroup S] [IsRightNormalBand S] (s : S) :
    s * s = s :=
  IsRightNormalBand.mul_self s

/-- Every semilattice is a right-normal band. -/
theorem IsSemilattice.toIsRightNormalBand (S : Type*) [CommSemigroup S] [IsSemilattice S] :
    IsRightNormalBand S where
  mul_self := IsSemilattice.mul_self
  right_normal r s t := by rw [mul_comm r s]

namespace IsSemilattice

variable {S : Type*} [CommSemigroup S] [IsSemilattice S]

/-- In a semilattice, `s ⊑ t` holds if and only if `s * t = s`. -/
theorem isJBelow_iff_mul_eq (s t : S) : IsJBelow s t ↔ s * t = s := by
  rw [isJBelow_iff]
  constructor
  · rintro (rfl | ⟨u, rfl⟩ | ⟨v, rfl⟩ | ⟨u, v, rfl⟩)
    · exact mul_self' s
    · rw [mul_assoc, mul_self']
    · rw [mul_comm, ← mul_assoc, mul_self']
    · rw [mul_assoc, mul_comm v t, ← mul_assoc, mul_assoc u t t, mul_self']
  · intro h
    exact Or.inr (Or.inl ⟨s, h⟩)

theorem isJBelow_antisymm {s t : S} (h1 : IsJBelow s t) (h2 : IsJBelow t s) : s = t := by
  rw [isJBelow_iff_mul_eq] at h1 h2
  rw [← h1, mul_comm, h2]

theorem isJBelow_mul_both {a b c : S} (h1 : IsJBelow a b) (h2 : IsJBelow a c) :
    IsJBelow a (b * c) := by
  rw [isJBelow_iff_mul_eq] at h1 h2 ⊢
  rw [← mul_assoc, h1, h2]

end IsSemilattice

namespace IsRightNormalBand

variable {S : Type*} [Semigroup S] [IsRightNormalBand S]

theorem mul_comm_left (r s t : S) : r * s * t = s * r * t :=
  IsRightNormalBand.right_normal r s t

theorem mul_four (a b c d : S) : (a * b) * (c * d) = (a * c) * (b * d) := by
  calc (a * b) * (c * d)
      = a * (b * c * d) := by simp only [mul_assoc]
    _ = a * (c * b * d) := by rw [mul_comm_left b c d]
    _ = (a * c) * (b * d) := by simp only [mul_assoc]

theorem mul_right_idem (a b : S) : a * b * b = a * b := by
  rw [mul_assoc, mul_self']

theorem mul_left_idem (a b : S) : a * a * b = a * b := by
  rw [mul_self']

/-- In a right-normal band, `s ⊑ t` holds if and only if `t * s = s`. -/
theorem isJBelow_iff_eq_mul_left (s t : S) : IsJBelow s t ↔ t * s = s := by
  rw [isJBelow_iff]
  constructor
  · rintro (rfl | ⟨u, rfl⟩ | ⟨v, rfl⟩ | ⟨u, v, rfl⟩)
    · exact mul_self' s
    · rw [← mul_assoc, mul_comm_left t u t, mul_assoc, mul_self']
    · rw [← mul_assoc, mul_self']
    · rw [← mul_assoc, ← mul_assoc, mul_comm_left t u t, mul_assoc u t t, mul_self', mul_assoc]
  · intro h
    exact Or.inr (Or.inr (Or.inl ⟨s, h⟩))

/-- In a right-normal band, `s ~ s'` implies `s * t = s' * t` for every `t`. -/
theorem mul_eq_of_jEquiv {s s' : S} (h : JEquiv s s') (t : S) : s * t = s' * t := by
  rw [jEquiv_iff] at h
  have hs : s' * s = s := (isJBelow_iff_eq_mul_left s s').mp h.1
  have hs' : s * s' = s' := (isJBelow_iff_eq_mul_left s' s).mp h.2
  calc s * t
      = (s' * s) * t := by rw [hs]
    _ = (s * s') * t := by rw [mul_comm_left]
    _ = s' * t := by rw [hs']

/-- In a right-normal band, `s ~ s'` implies `s * s' = s'`. -/
theorem mul_eq_right_of_jEquiv {s s' : S} (h : JEquiv s s') : s * s' = s' :=
  (isJBelow_iff_eq_mul_left s' s).mp ((jEquiv_iff s s').mp h).2

/-- In a right-normal band, `x * y ~ y * x`. -/
theorem jEquiv_mul_comm (x y : S) : JEquiv (x * y) (y * x) := by
  rw [jEquiv_iff]
  refine ⟨?_, ?_⟩
  · rw [isJBelow_iff_eq_mul_left]
    calc (y * x) * (x * y)
        = (y * (x * x)) * y := by simp only [mul_assoc]
      _ = (y * x) * y := by rw [mul_self']
      _ = (x * y) * y := mul_comm_left y x y
      _ = x * y := by rw [mul_assoc, mul_self']
  · rw [isJBelow_iff_eq_mul_left]
    calc (x * y) * (y * x)
        = (x * (y * y)) * x := by simp only [mul_assoc]
      _ = (x * y) * x := by rw [mul_self']
      _ = (y * x) * x := mul_comm_left x y x
      _ = y * x := by rw [mul_assoc, mul_self']

/-- In a right-normal band, `JEquiv` is a congruence for multiplication. -/
theorem jEquiv_mul {s₁ s₂ t₁ t₂ : S} (hs : JEquiv s₁ s₂) (ht : JEquiv t₁ t₂) :
    JEquiv (s₁ * t₁) (s₂ * t₂) := by
  rw [jEquiv_iff]
  have h1 : IsJBelow (s₁ * t₁) (s₂ * t₂) := by
    rw [isJBelow_iff_eq_mul_left]
    calc (s₂ * t₂) * (s₁ * t₁)
        = (s₂ * s₁) * (t₂ * t₁) := mul_four s₂ t₂ s₁ t₁
      _ = s₁ * t₁ := by rw [mul_eq_right_of_jEquiv (jEquiv_symm hs),
          mul_eq_right_of_jEquiv (jEquiv_symm ht)]
  have h2 : IsJBelow (s₂ * t₂) (s₁ * t₁) := by
    rw [isJBelow_iff_eq_mul_left]
    calc (s₁ * t₁) * (s₂ * t₂)
        = (s₁ * s₂) * (t₁ * t₂) := mul_four s₁ t₁ s₂ t₂
      _ = s₂ * t₂ := by rw [mul_eq_right_of_jEquiv hs, mul_eq_right_of_jEquiv ht]
  exact ⟨h1, h2⟩

end IsRightNormalBand

namespace RightNormalBand

/-- The setoid for Green's $\mathcal{J}$-equivalence on a semigroup. -/
@[expose]
def jEquivSetoid (S : Type*) [Semigroup S] : Setoid S where
  r := JEquiv
  iseqv := jEquiv_equivalence S

/-- The quotient of a right-normal band by Green's $\mathcal{J}$-equivalence `JEquiv`. -/
@[expose]
def Quotient (S : Type*) [Semigroup S] :=
  _root_.Quotient (jEquivSetoid S)

/-- Canonical quotient projection `S → Quotient S`. -/
@[expose]
def mk {S : Type*} [Semigroup S] (s : S) : Quotient S :=
  _root_.Quotient.mk (jEquivSetoid S) s

theorem mk_eq_iff {S : Type*} [Semigroup S] {s t : S} :
    mk s = mk t ↔ JEquiv s t :=
  _root_.Quotient.eq (r := jEquivSetoid S)

theorem mk_surjective {S : Type*} [Semigroup S] : Function.Surjective (mk (S := S)) :=
  _root_.Quotient.exists_rep

instance instCommSemigroupQuotient {S : Type*} [Semigroup S] [IsRightNormalBand S] :
    CommSemigroup (Quotient S) where
  mul := _root_.Quotient.lift₂ (fun s t => mk (s * t))
    (fun _ _ _ _ hs ht => mk_eq_iff.mpr (IsRightNormalBand.jEquiv_mul hs ht))
  mul_assoc a b c := by
    refine _root_.Quotient.inductionOn₃ a b c fun x y z => ?_
    exact mk_eq_iff.mpr (by rw [mul_assoc]; exact jEquiv_refl _)
  mul_comm a b := by
    refine _root_.Quotient.inductionOn₂ a b fun x y => ?_
    exact mk_eq_iff.mpr (IsRightNormalBand.jEquiv_mul_comm x y)

instance instIsSemilatticeQuotient {S : Type*} [Semigroup S] [IsRightNormalBand S] :
    IsSemilattice (Quotient S) where
  mul_self a := by
    refine _root_.Quotient.inductionOn a fun x => ?_
    exact mk_eq_iff.mpr (by rw [IsRightNormalBand.mul_self']; exact jEquiv_refl x)

@[simp]
theorem mk_mul {S : Type*} [Semigroup S] [IsRightNormalBand S] (s t : S) :
    mk (s * t) = mk s * mk t :=
  rfl

/-- The quotient projection `mk : S → Quotient S` as a semigroup homomorphism. -/
@[expose]
def mkHom (S : Type*) [Semigroup S] [IsRightNormalBand S] : S →ₙ* Quotient S where
  toFun := mk
  map_mul' _ _ := rfl

@[simp]
theorem mkHom_apply {S : Type*} [Semigroup S] [IsRightNormalBand S] (s : S) :
    mkHom S s = mk s :=
  rfl

theorem isJBelow_mk_iff {S : Type*} [Semigroup S] [IsRightNormalBand S] (s t : S) :
    IsJBelow (mk s) (mk t) ↔ IsJBelow s t := by
  rw [IsSemilattice.isJBelow_iff_mul_eq, IsRightNormalBand.isJBelow_iff_eq_mul_left,
    ← mk_mul, mk_eq_iff, jEquiv_iff]
  constructor
  · intro h
    have h2 := (IsRightNormalBand.isJBelow_iff_eq_mul_left s (s * t)).mp h.2
    calc t * s
        = t * (s * s) := by rw [IsRightNormalBand.mul_self']
      _ = (t * s) * s := (mul_assoc t s s).symm
      _ = (s * t) * s := IsRightNormalBand.mul_comm_left t s s
      _ = s := h2
  · intro h
    have hst : JEquiv (s * t) (t * s) := IsRightNormalBand.jEquiv_mul_comm s t
    rw [h] at hst
    exact (jEquiv_iff _ _).mp hst

/-- A **strong semilattice of right-zero semigroups** over a semilattice `Λ`:
a family of sets `X α` with functorial transition maps `transition h : X α → X β` whenever
`IsJBelow β α`, equipped with multiplication `⟨α, x⟩ * ⟨β, y⟩ = ⟨α * β, transition _ y⟩`. -/
structure StrongSemilattice (Λ : Type*) [CommSemigroup Λ] [IsSemilattice Λ] where
  /-- Fiber set at each semilattice element `α`. -/
  fiber : Λ → Type*
  /-- Functorial transition map from `fiber α` to `fiber β` whenever `β ⊑ α`. -/
  transition : ∀ {α β : Λ}, IsJBelow β α → fiber α → fiber β
  /-- Identity law for transitions. -/
  transition_id : ∀ {α : Λ} (x : fiber α), transition (isJBelow_refl α) x = x
  /-- Composition law for transitions. -/
  transition_comp : ∀ {α β γ : Λ} (h₁ : IsJBelow γ β) (h₂ : IsJBelow β α) (x : fiber α),
    transition h₁ (transition h₂ x) = transition (isJBelow_trans h₁ h₂) x

/-- Total space `Σ α : Λ, sys.fiber α` of a `StrongSemilattice`. -/
@[ext]
structure StrongTotal {Λ : Type*} [CommSemigroup Λ] [IsSemilattice Λ]
    (sys : StrongSemilattice Λ) where
  /-- The semilattice component. -/
  idx : Λ
  /-- The fiber element in `sys.fiber idx`. -/
  val : sys.fiber idx

namespace StrongTotal

variable {Λ : Type*} [CommSemigroup Λ] [IsSemilattice Λ] {sys : StrongSemilattice Λ}

private theorem eq_of_idx_eq {α β : Λ} (h : α = β) {x : sys.fiber α} {y : sys.fiber β}
    (hv : h ▸ x = y) : (⟨α, x⟩ : StrongTotal sys) = ⟨β, y⟩ := by
  subst h
  subst hv
  rfl

private theorem transition_eq_of_eq {α β γ : Λ} (h : α = β) (h₁ : IsJBelow α γ)
    (h₂ : IsJBelow β γ) (v : sys.fiber γ) :
    (⟨α, sys.transition h₁ v⟩ : StrongTotal sys) = ⟨β, sys.transition h₂ v⟩ := by
  subst h
  rfl

instance instSemigroup : Semigroup (StrongTotal sys) where
  mul x y := ⟨x.idx * y.idx, sys.transition (isJBelow_mul_left x.idx y.idx) y.val⟩
  mul_assoc x y z := by
    change (⟨(x.idx * y.idx) * z.idx,
      sys.transition (isJBelow_mul_left (x.idx * y.idx) z.idx) z.val⟩ : StrongTotal sys) =
      ⟨x.idx * (y.idx * z.idx),
        sys.transition (isJBelow_mul_left x.idx (y.idx * z.idx))
          (sys.transition (isJBelow_mul_left y.idx z.idx) z.val)⟩
    rw [sys.transition_comp]
    exact transition_eq_of_eq (mul_assoc x.idx y.idx z.idx) _ _ z.val

@[simp]
theorem mul_idx (x y : StrongTotal sys) : (x * y).idx = x.idx * y.idx :=
  rfl

/-- Explicit formula for multiplication in `StrongTotal sys`. -/
theorem mul_eq (x y : StrongTotal sys) :
    x * y = ⟨x.idx * y.idx, sys.transition (isJBelow_mul_left x.idx y.idx) y.val⟩ := by
  rfl

instance instIsRightNormalBand : IsRightNormalBand (StrongTotal sys) where
  mul_self x := by
    change (⟨x.idx * x.idx, sys.transition (isJBelow_mul_left x.idx x.idx) x.val⟩ :
      StrongTotal sys) = ⟨x.idx, x.val⟩
    have h1 := transition_eq_of_eq (IsSemilattice.mul_self' x.idx)
      (isJBelow_mul_left x.idx x.idx) (isJBelow_refl x.idx) x.val
    exact h1.trans (congrArg (StrongTotal.mk x.idx) (sys.transition_id x.val))
  right_normal x y z := by
    change (⟨(x.idx * y.idx) * z.idx,
      sys.transition (isJBelow_mul_left (x.idx * y.idx) z.idx) z.val⟩ : StrongTotal sys) =
      ⟨(y.idx * x.idx) * z.idx,
        sys.transition (isJBelow_mul_left (y.idx * x.idx) z.idx) z.val⟩
    exact transition_eq_of_eq (by rw [mul_comm x.idx y.idx]) _ _ z.val

/-- If every fiber of `sys` is nonempty, then `x ~ y` in `StrongTotal sys` iff `x.idx = y.idx`. -/
theorem jEquiv_iff_idx_eq (x y : StrongTotal sys) :
    JEquiv x y ↔ x.idx = y.idx := by
  rw [jEquiv_iff]
  constructor
  · intro h
    have h1 : IsJBelow x.idx y.idx := by
      have hm := (IsRightNormalBand.isJBelow_iff_eq_mul_left x y).mp h.1
      have hidx : y.idx * x.idx = x.idx := congrArg StrongTotal.idx hm
      exact (IsSemilattice.isJBelow_iff_mul_eq x.idx y.idx).mpr (by rw [mul_comm]; exact hidx)
    have h2 : IsJBelow y.idx x.idx := by
      have hm := (IsRightNormalBand.isJBelow_iff_eq_mul_left y x).mp h.2
      have hidx : x.idx * y.idx = y.idx := congrArg StrongTotal.idx hm
      exact (IsSemilattice.isJBelow_iff_mul_eq y.idx x.idx).mpr (by rw [mul_comm]; exact hidx)
    exact IsSemilattice.isJBelow_antisymm h1 h2
  · intro h
    have hbelow : ∀ a b : StrongTotal sys, a.idx = b.idx → IsJBelow a b := by
      intro a b hab
      rw [IsRightNormalBand.isJBelow_iff_eq_mul_left]
      change (⟨b.idx * a.idx, sys.transition (isJBelow_mul_left b.idx a.idx) a.val⟩ :
        StrongTotal sys) = ⟨a.idx, a.val⟩
      have hba : b.idx * a.idx = a.idx := by rw [hab, IsSemilattice.mul_self']
      exact (transition_eq_of_eq hba _ (isJBelow_refl a.idx) a.val).trans
        (congrArg (StrongTotal.mk a.idx) (sys.transition_id a.val))
    exact ⟨hbelow x y h, hbelow y x h.symm⟩

/-- Equivalence between `Quotient (StrongTotal sys)` and `Λ` when all fibers are nonempty. -/
noncomputable def quotientEquiv (hne : ∀ α : Λ, Nonempty (sys.fiber α)) :
    Quotient (StrongTotal sys) ≃* Λ where
  toFun := _root_.Quotient.lift StrongTotal.idx fun x y h => (jEquiv_iff_idx_eq x y).mp h
  invFun α := RightNormalBand.mk ⟨α, (hne α).some⟩
  left_inv q := by
    refine _root_.Quotient.inductionOn q fun x => ?_
    exact mk_eq_iff.mpr ((jEquiv_iff_idx_eq _ _).mpr rfl)
  right_inv _ := rfl
  map_mul' a b := by
    refine _root_.Quotient.inductionOn₂ a b fun x y => rfl

/-- Evaluation of `quotientEquiv` on a class `mk x`. -/
theorem quotientEquiv_mk (hne : ∀ α : Λ, Nonempty (sys.fiber α)) (x : StrongTotal sys) :
    quotientEquiv hne (RightNormalBand.mk x) = x.idx := by
  cases x; rfl

end StrongTotal

end RightNormalBand

/-- A **system of equations** over a semigroup `S` on variable type `V`: product equations
`x₁ * x₂ = x₃` and constant equations `x = c`. -/
structure SemigroupEquations (S V : Type*) where
  /-- Ternary product equations `(x₁, x₂, x₃)` representing `x₁ * x₂ = x₃`. -/
  mulEqns : List (V × V × V)
  /-- Constant equations `(x, c)` representing `x = c`. -/
  constEqns : List (V × S)

namespace SemigroupEquations

/-- An assignment `f : V → S` is a **solution** of `sys` if it satisfies all product and constant
equations. -/
def IsSolution {S V : Type*} [Semigroup S] (sys : SemigroupEquations S V) (f : V → S) : Prop :=
  (∀ e ∈ sys.mulEqns, f e.1 * f e.2.1 = f e.2.2) ∧
    (∀ e ∈ sys.constEqns, f e.1 = e.2)

/-- Unfolding lemma for `SemigroupEquations.IsSolution`. -/
theorem isSolution_iff {S V : Type*} [Semigroup S] (sys : SemigroupEquations S V) (f : V → S) :
    sys.IsSolution f ↔
      (∀ e ∈ sys.mulEqns, f e.1 * f e.2.1 = f e.2.2) ∧
        (∀ e ∈ sys.constEqns, f e.1 = e.2) := by
  rfl

/-- Map the constants of an equation system along a function `φ : S → T`. -/
@[expose] def mapConsts {S T V : Type*} (φ : S → T) (sys : SemigroupEquations S V) :
    SemigroupEquations T V where
  mulEqns := sys.mulEqns
  constEqns := sys.constEqns.map fun p => (p.1, φ p.2)

/-- Product equations of `sys.mapConsts φ`. -/
@[simp]
theorem mapConsts_mulEqns {S T V : Type*} (φ : S → T) (sys : SemigroupEquations S V) :
    (sys.mapConsts φ).mulEqns = sys.mulEqns :=
  rfl

/-- Constant equations of `sys.mapConsts φ`. -/
@[simp]
theorem mapConsts_constEqns {S T V : Type*} (φ : S → T) (sys : SemigroupEquations S V) :
    (sys.mapConsts φ).constEqns = sys.constEqns.map (fun p => (p.1, φ p.2)) :=
  rfl

theorem IsSolution.map {S T V : Type*} [Semigroup S] [Semigroup T]
    {sys : SemigroupEquations S V} {f : V → S} (hf : sys.IsSolution f) (φ : S →ₙ* T) :
    (sys.mapConsts φ).IsSolution (fun v => φ (f v)) := by
  refine ⟨fun e he => ?_, fun e he => ?_⟩
  · rw [← map_mul, hf.1 e he]
  · rcases List.mem_map.mp he with ⟨⟨v, c⟩, hmem, rfl⟩
    exact congrArg φ (hf.2 (v, c) hmem)

end SemigroupEquations

namespace Semilattice

/-- Pointwise product of two solutions of an equation system over a semilattice is a solution. -/
theorem IsSolution.mul {S V : Type*} [CommSemigroup S] [IsSemilattice S]
    {sys : SemigroupEquations S V} {f g : V → S}
    (hf : sys.IsSolution f) (hg : sys.IsSolution g) :
    sys.IsSolution (fun v => f v * g v) := by
  refine ⟨fun e he => ?_, fun e he => ?_⟩
  · dsimp only
    calc (f e.1 * g e.1) * (f e.2.1 * g e.2.1)
        = f e.1 * (g e.1 * f e.2.1) * g e.2.1 := by simp only [mul_assoc]
      _ = f e.1 * (f e.2.1 * g e.1) * g e.2.1 := by rw [mul_comm (g e.1) (f e.2.1)]
      _ = (f e.1 * f e.2.1) * (g e.1 * g e.2.1) := by simp only [mul_assoc]
      _ = f e.2.2 * g e.2.2 := by rw [hf.1 e he, hg.1 e he]
  · dsimp only
    rw [hf.2 e he, hg.2 e he, IsSemilattice.mul_self']

/-- Every solvable system of equations over a finite semilattice has a unique minimal solution
with respect to Green's $\mathcal{J}$-order $\sqsubseteq$ (Klíma–Tesson–Thérien 2007). -/
theorem exists_minimal_solution {S V : Type*} [CommSemigroup S] [IsSemilattice S]
    [Finite S] [Finite V] {sys : SemigroupEquations S V} (hsol : ∃ f : V → S, sys.IsSolution f) :
    ∃! f : V → S, sys.IsSolution f ∧
      ∀ g : V → S, sys.IsSolution g → ∀ v : V, IsJBelow (f v) (g v) := by
  classical
  have : Fintype S := Fintype.ofFinite S
  have : Fintype V := Fintype.ofFinite V
  let Sols : Finset (V → S) := Finset.univ.filter fun f => sys.IsSolution f
  rcases hsol with ⟨f₀, hf₀⟩
  have hSols_ne : Sols.Nonempty := ⟨f₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf₀⟩⟩
  have hfold : ∀ (T : Finset (V → S)), T.Nonempty → (∀ g ∈ T, sys.IsSolution g) →
      ∃ f : V → S, sys.IsSolution f ∧ ∀ g ∈ T, ∀ v : V, IsJBelow (f v) (g v) := by
    intro T
    induction T using Finset.induction_on with
    | empty => intro hne; exact absurd hne Finset.not_nonempty_empty
    | @insert a T ha ih =>
      intro _ hall
      by_cases hT : T.Nonempty
      · rcases ih hT (fun g hg => hall g (Finset.mem_insert_of_mem hg)) with
          ⟨fT, hfT_sol, hfT_le⟩
        refine ⟨fun v => a v * fT v, IsSolution.mul (hall a (Finset.mem_insert_self _ _)) hfT_sol,
          fun g hg v => ?_⟩
        rcases Finset.mem_insert.mp hg with rfl | hgT
        · exact isJBelow_mul_right (g v) (fT v)
        · exact isJBelow_trans (isJBelow_mul_left (a v) (fT v)) (hfT_le g hgT v)
      · rw [Finset.not_nonempty_iff_eq_empty] at hT
        subst hT
        exact ⟨a, hall a (Finset.mem_insert_self _ _), fun g hg v => by
          rw [Finset.mem_singleton.mp hg]; exact isJBelow_refl _⟩
  rcases hfold Sols hSols_ne (fun g hg => (Finset.mem_filter.mp hg).2) with
    ⟨fmin, hfmin_sol, hfmin_le⟩
  refine ⟨fmin, ⟨hfmin_sol, fun g hg =>
    hfmin_le g (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hg⟩)⟩, ?_⟩
  intro f' ⟨hf'_sol, hf'_le⟩
  funext v
  exact IsSemilattice.isJBelow_antisymm
    (hf'_le fmin hfmin_sol v)
    (hfmin_le f' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf'_sol⟩) v)

end Semilattice

namespace RightNormalBand

/-- **Lifting minimal semilattice solutions to right-normal bands** (Klíma–Tesson–Thérien 2007):
a system of equations `sys` over a right-normal band `S` is solvable if and only if it has a
solution `f` whose projection `mk ∘ f` equals the minimal solution `fhat` of the projected
semilattice system `sys.mapConsts mk`. -/
theorem solvable_iff_exists_solution_in_minimal {S V : Type*} [Semigroup S] [IsRightNormalBand S]
    {sys : SemigroupEquations S V} {fhat : V → Quotient S}
    (hmin : (sys.mapConsts (mkHom S)).IsSolution fhat ∧
      ∀ g : V → Quotient S, (sys.mapConsts (mkHom S)).IsSolution g →
        ∀ v : V, IsJBelow (fhat v) (g v)) :
    (∃ f : V → S, sys.IsSolution f) ↔
      ∃ f : V → S, sys.IsSolution f ∧ ∀ v : V, mk (f v) = fhat v := by
  constructor
  · rintro ⟨g, hg⟩
    have hrep : ∀ v : V, ∃ r : S, mk r = fhat v := fun v => mk_surjective (fhat v)
    choose r hr using hrep
    let f : V → S := fun v => r v * g v
    have hproj : ∀ v : V, mk (f v) = fhat v := by
      intro v
      have hle : IsJBelow (fhat v) (mk (g v)) :=
        hmin.2 (fun x => mkHom S (g x)) (hg.map (mkHom S)) v
      rw [IsSemilattice.isJBelow_iff_mul_eq] at hle
      change mk (r v * g v) = fhat v
      rw [mk_mul, hr v, hle]
    refine ⟨f, ⟨fun e he => ?_, fun e he => ?_⟩, hproj⟩
    · have hge : g e.1 * g e.2.1 = g e.2.2 := hg.1 e he
      have hhat : fhat e.1 * fhat e.2.1 = fhat e.2.2 := hmin.1.1 e he
      have hjeq : JEquiv (r e.1 * r e.2.1) (r e.2.2) := by
        rw [← mk_eq_iff, mk_mul, hr e.1, hr e.2.1, hr e.2.2, hhat]
      calc f e.1 * f e.2.1
          = (r e.1 * g e.1) * (r e.2.1 * g e.2.1) := rfl
        _ = (r e.1 * r e.2.1) * (g e.1 * g e.2.1) := IsRightNormalBand.mul_four _ _ _ _
        _ = (r e.1 * r e.2.1) * g e.2.2 := by rw [hge]
        _ = r e.2.2 * g e.2.2 := IsRightNormalBand.mul_eq_of_jEquiv hjeq (g e.2.2)
    · have hgc : g e.1 = e.2 := hg.2 e he
      have hhat : fhat e.1 = mk e.2 :=
        hmin.1.2 (e.1, mk e.2) (List.mem_map.mpr ⟨e, he, by simp [mkHom_apply]⟩)
      have hjeq : JEquiv (r e.1) e.2 := by
        rw [← mk_eq_iff, hr e.1, hhat]
      calc f e.1
          = r e.1 * g e.1 := rfl
        _ = r e.1 * e.2 := by rw [hgc]
        _ = e.2 * e.2 := IsRightNormalBand.mul_eq_of_jEquiv hjeq e.2
        _ = e.2 := IsRightNormalBand.mul_self' e.2
  · rintro ⟨f, hf, _⟩
    exact ⟨f, hf⟩

end RightNormalBand

end Semigroup

end PaperLib
