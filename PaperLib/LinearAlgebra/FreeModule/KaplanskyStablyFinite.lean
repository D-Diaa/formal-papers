module

public import PaperLib.LinearAlgebra.FreeModule.CohnRankHierarchy
public import Mathlib.Algebra.FreeMonoid.Basic
public import Mathlib.Algebra.MonoidAlgebra.Defs
public import Mathlib.Basic.Complex.Basic
public import Mathlib.GroupTheory.ResiduallyFinite
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup

import PaperLib.Analysis.CStarAlgebra.ProjectionHomotopy
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.Group.Subgroup.Finite
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.MonoidAlgebra.MapDomain
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Instances
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.LinearAlgebra.InvariantBasisNumber
import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.StarSubalgebra

/-!
# Strict Rank-Condition Separations and Kaplansky Direct-Finiteness of $\mathbb{C}[G]$

Extends `CohnRankHierarchy` with strict non-reversibility separations in P. M. Cohn and
T. Y. Lam's rank invariance hierarchy and Kaplansky's direct-finiteness theorem for complex
group algebras:

1. **Polycyclic Algebras and Strict Separations**: `PolycyclicAlgebra k n`, proving
   `IBN ↛ RC` (`PolycyclicAlgebra ℚ 2`), `(StablyFinite ∧ RC) ↛ SRC`
   (`MonoidAlgebra ℚ (FreeMonoid (Fin 2))`), and `SRC ↛ StablyFinite` (`PolycyclicAlgebra ℚ 1`).
2. **Kaplansky Direct Finiteness of $\mathbb{C}[G]$**: `kaplanskyTrace`, `groupStar`, traciality,
   positivity, faithfulness, and `IsStablyFiniteRing (MonoidAlgebra ℂ G)` for finite, residually
   finite (`IsResiduallyFiniteGroup G`), and arbitrary groups, with witnesses $S_3$, $\mathbb{Z}$,
   $\mathbb{Z} \times \mathbb{Z}$, and $\mathrm{SL}_2(\mathbb{Z})$.
-/

public section
namespace PaperLib.LinearAlgebra.RankHierarchy
universe u v
noncomputable section PolycyclicAndSeparations

/-- Polycyclic algebra $k\langle x_0, \dots, x_{n-1}, y_0, \dots, y_{n-1} \mid y_i x_j =
\delta_{ij}\rangle$ on reduced word pairs `(u, v)` denoting $x_u y_v^*$. -/
@[ext]
structure PolycyclicAlgebra (k : Type u) [Zero k] (n : ℕ) where
  /-- Underlying finitely supported coefficient function on reduced word pairs. -/
  toFinsupp : (List (Fin n) × List (Fin n)) →₀ k

/-- Cancellation of `y_{b_1} \cdots y_{b_r} x_{c_1} \cdots x_{c_s}` in `PolycyclicAlgebra`. -/
@[expose] def cancelYX {n : ℕ} :
    List (Fin n) → List (Fin n) → Option (List (Fin n) × List (Fin n))
  | [], u => some (u, [])
  | b :: v, [] => some ([], b :: v)
  | b :: v, c :: u => if b = c then cancelYX v u else none

/-- Basis-pair multiplication on `List (Fin n) × List (Fin n)` for `PolycyclicAlgebra`. -/
@[expose] def mulWord {n : ℕ} (p₁ p₂ : List (Fin n) × List (Fin n)) :
    Option (List (Fin n) × List (Fin n)) :=
  (cancelYX p₁.2 p₂.1).map fun r ↦ (p₁.1 ++ r.1, p₂.2 ++ r.2)

private def actOptWord {n : ℕ} (p : Option (List (Fin n) × List (Fin n)))
    (w : Option (List (Fin n))) : Option (List (Fin n)) :=
  match p, w with
  | some q, some w' => if q.2 <+: w' then some (q.1 ++ w'.drop q.2.length) else none
  | _, _ => none

private lemma cancelYX_eq_some_nil_iff {n : ℕ} (v u u' : List (Fin n)) :
    cancelYX v u = some (u', []) ↔ u = v ++ u' := by
  induction v generalizing u with
  | nil => simp [cancelYX, eq_comm]
  | cons b v ih => cases u with
    | nil => simp [cancelYX]
    | cons c u =>
      by_cases hbc : b = c
      · subst hbc; simp [cancelYX, ih]
      · simp [cancelYX, hbc, Ne.symm hbc]

private lemma cancelYX_eq_nil_some_iff {n : ℕ} (v u v' : List (Fin n)) :
    cancelYX v u = some ([], v') ↔ v = u ++ v' := by
  induction v generalizing u with
  | nil => cases u <;> simp [cancelYX, eq_comm]
  | cons b v ih => cases u with
    | nil => simp [cancelYX, eq_comm]
    | cons c u =>
      by_cases hbc : b = c
      · subst hbc; simp [cancelYX, ih]
      · simp [cancelYX, hbc]

private lemma cancelYX_eq_none_iff {n : ℕ} (v u : List (Fin n)) :
    cancelYX v u = none ↔ ¬ (v <+: u) ∧ ¬ (u <+: v) := by
  induction v generalizing u with
  | nil => simp [cancelYX]
  | cons b v ih => cases u with
    | nil => simp [cancelYX]
    | cons c u =>
      by_cases hbc : b = c
      · subst hbc; simp [cancelYX, ih]
      · simp [cancelYX, hbc, Ne.symm hbc]

private lemma cancelYX_some_nil_or {n : ℕ} :
    ∀ (v u a b : List (Fin n)), cancelYX v u = some (a, b) → a = [] ∨ b = []
  | [], _, _, _, h => by
    simp only [cancelYX, Option.some.injEq, Prod.mk.injEq] at h; exact Or.inr h.2.symm
  | _ :: _, [], _, _, h => by
    simp only [cancelYX, Option.some.injEq, Prod.mk.injEq] at h; exact Or.inl h.1.symm
  | b :: v, c :: u, a, b', h => by
    simp only [cancelYX] at h; split_ifs at h; exact cancelYX_some_nil_or v u a b' h

private lemma cancelYX_cases {n : ℕ} (v u : List (Fin n)) :
    (∃ r, u = v ++ r ∧ cancelYX v u = some (r, [])) ∨
    (∃ r, v = u ++ r ∧ cancelYX v u = some ([], r)) ∨
    (¬ (v <+: u) ∧ ¬ (u <+: v) ∧ cancelYX v u = none) := by
  cases hc : cancelYX v u with
  | none => have hn := (cancelYX_eq_none_iff v u).mp hc; exact Or.inr (Or.inr ⟨hn.1, hn.2, rfl⟩)
  | some p => rcases p with ⟨a, b⟩; cases b with
    | nil => exact Or.inl ⟨a, (cancelYX_eq_some_nil_iff v u a).mp hc, rfl⟩
    | cons _ _ =>
      have ha := (cancelYX_some_nil_or v u a _ hc).resolve_right (List.cons_ne_nil _ _); subst ha
      exact Or.inr (Or.inl ⟨_, (cancelYX_eq_nil_some_iff v u _).mp hc, rfl⟩)

private lemma actOptWord_inj {n : ℕ} {p₁ p₂ : Option (List (Fin n) × List (Fin n))}
    (h : ∀ w : List (Fin n), actOptWord p₁ (some w) = actOptWord p₂ (some w)) : p₁ = p₂ := by
  cases p₁ with
  | none => cases p₂ with
    | none => rfl | some q₂ => have hq := h q₂.2; simp [actOptWord] at hq
  | some q₁ => cases p₂ with
    | none => have hq := h q₁.2; simp [actOptWord] at hq
    | some q₂ =>
      have h1 := h q₁.2; have h2 := h q₂.2
      simp only [actOptWord, List.prefix_refl, ↓reduceIte, List.drop_length,
        List.append_nil] at h1 h2
      split_ifs at h1 with hp2; split_ifs at h2 with hq2
      have hlen : q₁.2 = q₂.2 := (hp2.eq_of_length (le_antisymm hp2.length_le hq2.length_le)).symm
      rw [hlen, List.drop_length, List.append_nil] at h1
      exact congrArg some (Prod.ext (Option.some.inj h1) hlen)

private lemma prefix_or_prefix_of_prefix_append {α : Type*} :
    ∀ {x y z : List α}, x <+: y ++ z → x <+: y ∨ y <+: x
  | [], _, _, _ => Or.inl List.nil_prefix
  | _ :: _, [], _, _ => Or.inr List.nil_prefix
  | a :: x, b :: y, z, ⟨t, ht⟩ => by
    simp only [List.cons_append, List.cons.injEq] at ht; obtain ⟨rfl, ht'⟩ := ht
    exact (prefix_or_prefix_of_prefix_append (x := x) (y := y) (z := z) ⟨t, ht'⟩).elim
      (fun h ↦ Or.inl (List.cons_prefix_cons.mpr ⟨rfl, h⟩))
      (fun h ↦ Or.inr (List.cons_prefix_cons.mpr ⟨rfl, h⟩))

private lemma actOptWord_mulWord {n : ℕ} (p₁ p₂ : List (Fin n) × List (Fin n)) (w : List (Fin n)) :
    actOptWord (mulWord p₁ p₂) (some w) = actOptWord (some p₁) (actOptWord (some p₂) (some w)) := by
  rcases p₁ with ⟨u₁, v₁⟩; rcases p₂ with ⟨u₂, v₂⟩
  rcases cancelYX_cases v₁ u₂ with ⟨r, rfl, hc⟩ | ⟨r, rfl, hc⟩ | ⟨h1, h2, hc⟩
  · simp only [mulWord, hc, Option.map_some, List.append_nil, actOptWord]
    by_cases hw : v₂ <+: w
    · obtain ⟨s, rfl⟩ := hw; simp [List.prefix_append, List.append_assoc]
    · simp [hw]
  · simp only [mulWord, hc, Option.map_some, List.append_nil, actOptWord]
    by_cases hw1 : v₂ ++ r <+: w
    · obtain ⟨s, rfl⟩ := hw1
      simp [List.append_assoc]
    · by_cases hw2 : v₂ <+: w
      · obtain ⟨s, rfl⟩ := hw2
        have hrs : ¬ (r <+: s) := fun ⟨t, ht⟩ ↦ hw1 ⟨t, by rw [← ht]; simp [List.append_assoc]⟩
        simp [hw1, hrs]
      · simp [hw1, hw2]
  · simp only [mulWord, hc, Option.map_none, actOptWord]
    by_cases hw : v₂ <+: w
    · obtain ⟨s, rfl⟩ := hw
      simp [show ¬ (v₁ <+: u₂ ++ s) from fun h ↦ (prefix_or_prefix_of_prefix_append h).elim h1 h2]
    · simp [hw]

theorem wordMul_assoc {n : ℕ} (p₁ p₂ p₃ : List (Fin n) × List (Fin n)) :
    (mulWord p₁ p₂).bind (mulWord · p₃) = (mulWord p₂ p₃).bind (mulWord p₁ ·) := by
  apply actOptWord_inj; intro w
  have lhs_eq : actOptWord ((mulWord p₁ p₂).bind (mulWord · p₃)) (some w) =
      actOptWord (some p₁) (actOptWord (some p₂) (actOptWord (some p₃) (some w))) := by
    cases h12 : mulWord p₁ p₂ with
    | none => simp only [Option.bind_none]; cases actOptWord (some p₃) (some w) with
      | none => rfl | some w' => have h := actOptWord_mulWord p₁ p₂ w'; rw [h12] at h; exact h
    | some q12 =>
      simp only [Option.bind_some]; rw [actOptWord_mulWord q12 p₃ w]
      cases actOptWord (some p₃) (some w) with
      | none => rfl | some w' => have h := actOptWord_mulWord p₁ p₂ w'; rw [h12] at h; exact h
  have rhs_eq : actOptWord ((mulWord p₂ p₃).bind (mulWord p₁ ·)) (some w) =
      actOptWord (some p₁) (actOptWord (some p₂) (actOptWord (some p₃) (some w))) := by
    cases h23 : mulWord p₂ p₃ with
    | none => simp only [Option.bind_none]
              exact congrArg (actOptWord (some p₁)) (h23 ▸ actOptWord_mulWord p₂ p₃ w)
    | some q23 => simp only [Option.bind_some]
                  rw [actOptWord_mulWord p₁ q23 w, ← h23, actOptWord_mulWord p₂ p₃ w]
  exact lhs_eq.trans rhs_eq.symm

/-- Single-monomial element `c · x_u y_v^*` in `PolycyclicAlgebra k n`. -/
@[expose] def polySingle {k : Type u} [Zero k] {n : ℕ}
    (p : List (Fin n) × List (Fin n)) (c : k) : PolycyclicAlgebra k n := ⟨Finsupp.single p c⟩

@[simp] theorem polySingle_toFinsupp {k : Type u} [Zero k] {n : ℕ}
    (p : List (Fin n) × List (Fin n)) (c : k) :
    (polySingle p c).toFinsupp = Finsupp.single p c := rfl

section PolycyclicInstances
variable {k : Type u} {n : ℕ}

instance [Zero k] : Zero (PolycyclicAlgebra k n) := ⟨⟨0⟩⟩

instance [AddCommMonoid k] : Add (PolycyclicAlgebra k n) := ⟨fun a b ↦ ⟨a.toFinsupp + b.toFinsupp⟩⟩

instance [AddCommMonoid k] : SMul ℕ (PolycyclicAlgebra k n) := ⟨fun m a ↦ ⟨m • a.toFinsupp⟩⟩

instance [AddCommMonoid k] : AddCommMonoid (PolycyclicAlgebra k n) where
  add_assoc _ _ _ := by ext q; exact add_assoc _ _ _
  zero_add _ := by ext q; exact zero_add _
  add_zero _ := by ext q; exact add_zero _
  nsmul := (· • ·)
  nsmul_zero a := by ext q; exact zero_smul ℕ (a.toFinsupp q)
  nsmul_succ m a := by ext q; exact succ_nsmul (a.toFinsupp q) m
  add_comm _ _ := by ext q; exact add_comm _ _

@[simp] theorem polySingle_zero [Zero k] (p : List (Fin n) × List (Fin n)) :
    polySingle p (0 : k) = 0 := by ext q; change Finsupp.single p (0 : k) q = 0; simp

@[simp] theorem polySingle_add [AddCommMonoid k] (p : List (Fin n) × List (Fin n)) (c₁ c₂ : k) :
    polySingle p (c₁ + c₂) = polySingle p c₁ + polySingle p c₂ := by
  ext q; change (Finsupp.single p (c₁ + c₂)) q = (Finsupp.single p c₁ + Finsupp.single p c₂) q
  rw [Finsupp.single_add]

instance [Semiring k] : One (PolycyclicAlgebra k n) := ⟨polySingle ([], []) 1⟩

instance [Semiring k] : Mul (PolycyclicAlgebra k n) where
  mul a b := ⟨a.toFinsupp.sum fun p₁ c₁ ↦ b.toFinsupp.sum fun p₂ c₂ ↦
    (mulWord p₁ p₂).elim 0 fun p ↦ Finsupp.single p (c₁ * c₂)⟩

instance [Semiring k] : NatCast (PolycyclicAlgebra k n) :=
  ⟨fun m ↦ ⟨Finsupp.single ([], []) (m : k)⟩⟩

instance [Semiring k] : Pow (PolycyclicAlgebra k n) ℕ := ⟨fun a m ↦ npowRec m a⟩

private lemma poly_induction [AddCommMonoid k] {P : PolycyclicAlgebra k n → Prop}
    (h0 : P 0) (hs : ∀ p c, P (polySingle p c)) (ha : ∀ a b, P a → P b → P (a + b))
    (a : PolycyclicAlgebra k n) : P a := by
  rcases a with ⟨f⟩; induction f using Finsupp.induction with
  | zero => exact h0
  | single_add p c g _ _ ih => exact ha (polySingle p c) ⟨g⟩ (hs p c) ih

@[simp] theorem polySingle_mul_polySingle [Semiring k]
    (p₁ p₂ : List (Fin n) × List (Fin n)) (c₁ c₂ : k) :
    polySingle p₁ c₁ * polySingle p₂ c₂ =
      (mulWord p₁ p₂).elim 0 fun p ↦ polySingle p (c₁ * c₂) := by
  have hz : ∀ o : Option (List (Fin n) × List (Fin n)),
      (o.elim (0 : (List (Fin n) × List (Fin n)) →₀ k) fun _ ↦ 0) = 0 := fun o ↦ by cases o <;> rfl
  ext q
  change ((Finsupp.single p₁ c₁).sum fun a₁ r₁ ↦ (Finsupp.single p₂ c₂).sum fun a₂ r₂ ↦
    (mulWord a₁ a₂).elim 0 fun p ↦ Finsupp.single p (r₁ * r₂)) q = _
  rw [Finsupp.sum_single_index (by simp [hz]),
    Finsupp.sum_single_index (by cases mulWord p₁ p₂ <;> simp)]
  cases mulWord p₁ p₂ <;> rfl

instance instSemiringPolycyclicAlgebra [Semiring k] : Semiring (PolycyclicAlgebra k n) := by
  have hz : ∀ o : Option (List (Fin n) × List (Fin n)),
      (o.elim (0 : (List (Fin n) × List (Fin n)) →₀ k) fun _ ↦ 0) = 0 := fun o ↦ by cases o <;> rfl
  have hzm : ∀ a : PolycyclicAlgebra k n, 0 * a = 0 := fun a ↦ by
    ext q; change ((0 : (List (Fin n) × List (Fin n)) →₀ k).sum fun p₁ c₁ ↦ a.toFinsupp.sum
      fun p₂ c₂ ↦ (mulWord p₁ p₂).elim 0 fun p ↦ Finsupp.single p (c₁ * c₂)) q = 0; simp
  have hmz : ∀ a : PolycyclicAlgebra k n, a * 0 = 0 := fun a ↦ by
    ext q; change (a.toFinsupp.sum fun p₁ c₁ ↦ (0 : (List (Fin n) × List (Fin n)) →₀ k).sum
      fun p₂ c₂ ↦ (mulWord p₁ p₂).elim 0 fun p ↦ Finsupp.single p (c₁ * c₂)) q = 0; simp
  have hrd : ∀ a b c : PolycyclicAlgebra k n, (a + b) * c = a * c + b * c := fun a b c ↦ by
    ext q; change ((a.toFinsupp + b.toFinsupp).sum fun p₁ c₁ ↦ c.toFinsupp.sum fun p₂ c₂ ↦
      (mulWord p₁ p₂).elim 0 fun p ↦ Finsupp.single p (c₁ * c₂)) q = _
    rw [Finsupp.sum_add_index' (fun _ ↦ by simp [hz]) (fun p c₁ c₂ ↦ by
      ext r; simp only [Finsupp.sum_apply, Finsupp.add_apply]; rw [← Finsupp.sum_add]
      congr 1; ext p₂ c₃; cases mulWord p p₂ <;> simp [add_mul])]; rfl
  have hld : ∀ a b c : PolycyclicAlgebra k n, a * (b + c) = a * b + a * c := fun a b c ↦ by
    ext q; change (a.toFinsupp.sum fun p₁ c₁ ↦ (b.toFinsupp + c.toFinsupp).sum fun p₂ c₂ ↦
      (mulWord p₁ p₂).elim 0 fun p ↦ Finsupp.single p (c₁ * c₂)) q = _
    have hs : ∀ p₁ c₁, ((b.toFinsupp + c.toFinsupp).sum fun p₂ c₂ ↦
        (mulWord p₁ p₂).elim 0 fun p ↦ Finsupp.single p (c₁ * c₂)) =
        (b.toFinsupp.sum fun p₂ c₂ ↦ (mulWord p₁ p₂).elim 0 fun p ↦ Finsupp.single p (c₁ * c₂)) +
        (c.toFinsupp.sum fun p₂ c₂ ↦ (mulWord p₁ p₂).elim 0 fun p ↦ Finsupp.single p (c₁ * c₂)) :=
      fun p₁ c₁ ↦ Finsupp.sum_add_index' (fun _ ↦ by cases mulWord p₁ _ <;> simp)
        (fun p₂ r₁ r₂ ↦ by cases mulWord p₁ p₂ <;> simp [mul_add])
    simp_rw [hs, Finsupp.sum_add]; rfl
  refine {
    add_assoc := add_assoc, zero_add := zero_add, add_zero := add_zero, nsmul := (· • ·)
    nsmul_zero := fun a ↦ by ext q; exact zero_smul ℕ (a.toFinsupp q)
    nsmul_succ := fun m a ↦ by ext q; exact succ_nsmul (a.toFinsupp q) m
    add_comm := add_comm, zero_mul := hzm, mul_zero := hmz, left_distrib := hld
    right_distrib := hrd
    one_mul := fun a ↦ by induction a using poly_induction with
      | h0 => exact hmz _
      | hs p c => change polySingle ([], []) 1 * polySingle p c = _; simp [mulWord, cancelYX]
      | ha x y ihx ihy => rw [hld, ihx, ihy]
    mul_one := fun a ↦ by induction a using poly_induction with
      | h0 => exact hzm _
      | hs p c => rcases p with ⟨u, v⟩; change polySingle (u, v) c * polySingle ([], []) 1 = _
                  cases v <;> simp [mulWord, cancelYX]
      | ha x y ihx ihy => rw [hrd, ihx, ihy]
    mul_assoc := fun a b c ↦ by induction a using poly_induction with
      | h0 => simp [hzm]
      | hs p₁ c₁ => induction b using poly_induction with
        | h0 => simp [hzm, hmz]
        | hs p₂ c₂ => induction c using poly_induction with
          | h0 => simp [hmz]
          | hs p₃ c₃ =>
            simp only [polySingle_mul_polySingle]; have h := wordMul_assoc p₁ p₂ p₃
            cases h12 : mulWord p₁ p₂ <;> cases h23 : mulWord p₂ p₃ <;> simp [h12, h23] at h
            · simp [hzm, hmz]
            · simp [hzm, ← h]
            · simp [hmz, h]
            · simp [h, mul_assoc]
          | ha x y ihx ihy => rw [hld, hld, hld, ihx, ihy]
        | ha x y ihx ihy => rw [hld, hrd, hrd, hld, ihx, ihy]
      | ha x y ihx ihy => rw [hrd, hrd, hrd, ihx, ihy]
    natCast_zero := by ext q; change Finsupp.single ([], []) ((0 : ℕ) : k) q = 0; simp
    natCast_succ := fun m ↦ by
      ext q; change (Finsupp.single ([], []) ((m + 1 : ℕ) : k)) q =
        ((Finsupp.single ([], []) (m : k) + Finsupp.single ([], []) (1 : k) :
          (List (Fin n) × List (Fin n)) →₀ k)) q
      simp [Nat.cast_succ, Finsupp.single_add]
    npow := fun m a ↦ npowRec m a, npow_zero := fun _ ↦ rfl, npow_succ := fun _ _ ↦ rfl }

instance instRingPolycyclicAlgebra [Ring k] : Ring (PolycyclicAlgebra k n) where
  neg a := ⟨-a.toFinsupp⟩; sub a b := ⟨a.toFinsupp - b.toFinsupp⟩
  zsmul z a := ⟨z • a.toFinsupp⟩; intCast z := ⟨Finsupp.single ([], []) (z : k)⟩
  neg_add_cancel a := by ext q; exact neg_add_cancel (a.toFinsupp q)
  sub_eq_add_neg a b := by ext q; exact sub_eq_add_neg (a.toFinsupp q) (b.toFinsupp q)
  zsmul_zero' a := by ext q; exact zero_smul ℤ (a.toFinsupp q)
  zsmul_succ' m a := by ext q; exact add_one_zsmul (a.toFinsupp q) m
  zsmul_neg' m a := by ext q; exact Ring.zsmul_neg' m (a.toFinsupp q)
  intCast_ofNat m := by
    ext q; change (Finsupp.single ([], []) (((m : ℕ) : ℤ) : k)) q = _; rw [Int.cast_natCast]; rfl
  intCast_negSucc m := by
    ext q; change Finsupp.single ([], []) ((Int.negSucc m : ℤ) : k) q =
      -(Finsupp.single ([], []) ((m + 1 : ℕ) : k)) q; simp [Int.cast_negSucc]

instance instNontrivialPolycyclicAlgebra [Semiring k] [Nontrivial k] :
    Nontrivial (PolycyclicAlgebra k n) :=
  ⟨⟨1, 0, fun h ↦ one_ne_zero (α := k) <| by
    have h0 := congrArg (fun a : PolycyclicAlgebra k n ↦ a.toFinsupp ([], [])) h
    change Finsupp.single ([], []) (1 : k) ([], []) =
      (0 : (List (Fin n) × List (Fin n)) →₀ k) ([], []) at h0; simp at h0⟩⟩

end PolycyclicInstances

/-- Right-shift generator `x_i` of `PolycyclicAlgebra k n`. -/
def polyX {k : Type u} [Semiring k] {n : ℕ} (i : Fin n) : PolycyclicAlgebra k n :=
  polySingle ([i], []) 1

/-- Left-inverse generator `y_i` of `PolycyclicAlgebra k n` satisfying `y_i x_j = δ_{ij}`. -/
def polyY {k : Type u} [Semiring k] {n : ℕ} (i : Fin n) : PolycyclicAlgebra k n :=
  polySingle ([], [i]) 1

@[simp] theorem polyY_mul_polyX {k : Type u} [Semiring k] {n : ℕ} (i j : Fin n) :
    polyY (k := k) i * polyX (k := k) j = if i = j then 1 else 0 := by
  rw [polyY, polyX, polySingle_mul_polySingle, mulWord]
  by_cases hij : i = j
  · subst hij; simp [cancelYX]; rfl
  · simp [cancelYX, hij]

/-- Diagonal trace `τ(∑ c_{u,v} x_u y_v^*) = ∑_u c_{u,u}` on `PolycyclicAlgebra k n`. -/
def polyTrace {k : Type u} [Semiring k] {n : ℕ} (a : PolycyclicAlgebra k n) : k :=
  a.toFinsupp.sum fun p c ↦ if p.1 = p.2 then c else 0

@[simp] theorem polyTrace_zero {k : Type u} [Semiring k] {n : ℕ} :
    polyTrace (0 : PolycyclicAlgebra k n) = 0 := by
  change (0 : (List (Fin n) × List (Fin n)) →₀ k).sum _ = 0; simp

@[simp] theorem polyTrace_one {k : Type u} [Semiring k] {n : ℕ} :
    polyTrace (1 : PolycyclicAlgebra k n) = 1 := by
  change (Finsupp.single ([], []) (1 : k)).sum (fun p c ↦ if p.1 = p.2 then c else 0) = 1; simp

theorem polyTrace_add {k : Type u} [Semiring k] {n : ℕ} (a b : PolycyclicAlgebra k n) :
    polyTrace (a + b) = polyTrace a + polyTrace b := by
  simp only [polyTrace]; change (a.toFinsupp + b.toFinsupp).sum _ = _
  rw [Finsupp.sum_add_index' (fun _ ↦ by simp) (fun _ _ _ ↦ by split_ifs <;> simp)]

@[simp] theorem polyTrace_polySingle {k : Type u} [Semiring k] {n : ℕ}
    (p : List (Fin n) × List (Fin n)) (c : k) :
    polyTrace (polySingle p c) = if p.1 = p.2 then c else 0 := by
  simp only [polyTrace, polySingle_toFinsupp]; rw [Finsupp.sum_single_index (by simp)]

private lemma mulWord_eq_diag_iff {n : ℕ} (p₁ p₂ : List (Fin n) × List (Fin n)) :
    (∃ w, mulWord p₁ p₂ = some (w, w)) ↔ ∃ w, mulWord p₂ p₁ = some (w, w) := by
  suffices h : ∀ a b : List (Fin n) × List (Fin n),
      (∃ w, mulWord a b = some (w, w)) → (∃ w, mulWord b a = some (w, w)) from ⟨h p₁ p₂, h p₂ p₁⟩
  intro ⟨u₁, v₁⟩ ⟨u₂, v₂⟩ ⟨w, hw⟩
  rcases cancelYX_cases v₁ u₂ with ⟨r, rfl, hc⟩ | ⟨r, rfl, hc⟩ | ⟨_, _, hc⟩
  · simp only [mulWord, hc, Option.map_some, List.append_nil, Option.some.injEq,
      Prod.mk.injEq] at hw; obtain ⟨rfl, rfl⟩ := hw
    exact ⟨v₁ ++ r, by simp [mulWord, (cancelYX_eq_nil_some_iff (u₁ ++ r) u₁ r).mpr rfl]⟩
  · simp only [mulWord, hc, Option.map_some, List.append_nil, Option.some.injEq,
      Prod.mk.injEq] at hw; obtain ⟨rfl, rfl⟩ := hw
    exact ⟨u₂ ++ r, by simp [mulWord, (cancelYX_eq_some_nil_iff v₂ (v₂ ++ r) r).mpr rfl]⟩
  · simp [mulWord, hc] at hw

private lemma polyTrace_mul_single_comm {k : Type u} [CommSemiring k] {n : ℕ}
    (p₁ p₂ : List (Fin n) × List (Fin n)) (c₁ c₂ : k) :
    polyTrace (polySingle p₁ c₁ * polySingle p₂ c₂) =
      polyTrace (polySingle p₂ c₂ * polySingle p₁ c₁) := by
  classical
  have h0 : ∀ (p q : List (Fin n) × List (Fin n)) (c : k),
      polyTrace ((mulWord p q).elim (0 : PolycyclicAlgebra k n) (fun r ↦ polySingle r c)) =
        if ∃ w, mulWord p q = some (w, w) then c else 0 := fun p q c ↦ by
    cases hm : mulWord p q with
    | none => simp | some r => rcases r with ⟨u, v⟩; by_cases huv : u = v <;> simp [huv, eq_comm]
  simp only [polySingle_mul_polySingle, h0, mulWord_eq_diag_iff p₁ p₂, mul_comm]

theorem polyTrace_mul_comm {k : Type u} [CommSemiring k] {n : ℕ}
    (a b : PolycyclicAlgebra k n) : polyTrace (a * b) = polyTrace (b * a) := by
  induction a using poly_induction with
  | h0 => simp
  | hs p₁ c₁ => induction b using poly_induction with
    | h0 => simp
    | hs p₂ c₂ => exact polyTrace_mul_single_comm p₁ p₂ c₁ c₂
    | ha x y ihx ihy => simp [mul_add, add_mul, polyTrace_add, ihx, ihy]
  | ha x y ihx ihy => simp [add_mul, mul_add, polyTrace_add, ihx, ihy]

theorem invariantBasisNumber_polycyclicAlgebra (k : Type u) [CommRing k] [CharZero k] (n : ℕ) :
    InvariantBasisNumber (PolycyclicAlgebra k n) := by
  rw [invariantBasisNumber_iff_matrix]; intro r s F G hFG hGF
  have hsum_tr : ∀ {m : ℕ} (u : Fin m → PolycyclicAlgebra k n),
      polyTrace (∑ j, u j) = ∑ j, polyTrace (u j) := fun {m} u ↦ by
    induction (Finset.univ : Finset (Fin m)) using Finset.induction with
    | empty => simp | insert a t ha ih => simp [Finset.sum_insert ha, polyTrace_add, ih]
  have htr : ∑ i : Fin r, polyTrace ((F * G) i i) = ∑ j : Fin s, polyTrace ((G * F) j j) := by
    simp only [Matrix.mul_apply, hsum_tr]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ polyTrace_mul_comm _ _
  have hFG_tr : ∑ i : Fin r, polyTrace ((F * G) i i) = (r : k) := by simp [hFG]
  have hGF_tr : ∑ j : Fin s, polyTrace ((G * F) j j) = (s : k) := by simp [hGF]
  exact Nat.cast_injective (hFG_tr.symm.trans (htr.trans hGF_tr))

theorem not_rankCondition_polycyclicAlgebra (k : Type u) [Semiring k] {n : ℕ}
    (hn : 2 ≤ n) : ¬ RankCondition (PolycyclicAlgebra k n) := fun hrc ↦ by
  let i₀ : Fin n := ⟨0, by omega⟩; let i₁ : Fin n := ⟨1, by omega⟩
  let F : Matrix (Fin 1) (Fin 2) (PolycyclicAlgebra k n) := Matrix.of ![![polyX i₀, polyX i₁]]
  let G : Matrix (Fin 2) (Fin 1) (PolycyclicAlgebra k n) := Matrix.of ![![polyY i₀], ![polyY i₁]]
  have hGF : G * F = 1 := by
    ext a b; fin_cases a <;> fin_cases b <;> simp [F, G, Matrix.mul_apply, i₀, i₁, Fin.ext_iff]
  have hle := rankCondition_iff_matrix.mp hrc 1 2 F G hGF; omega

/-- Strict separation `IBN ↛ RC` (and `IBN ↛ UGN`) via `PolycyclicAlgebra ℚ 2`. -/
theorem polycyclicAlgebra_rat_two_ibn_and_not_rankCondition :
    InvariantBasisNumber (PolycyclicAlgebra ℚ 2) ∧
      ¬ RankCondition (PolycyclicAlgebra ℚ 2) ∧
      ¬ HasUnboundedGeneratingNumber (PolycyclicAlgebra ℚ 2) :=
  ⟨invariantBasisNumber_polycyclicAlgebra ℚ 2, not_rankCondition_polycyclicAlgebra ℚ (by decide),
   fun h ↦ not_rankCondition_polycyclicAlgebra ℚ (by decide)
     (rankCondition_of_hasUnboundedGeneratingNumber h)⟩

private def freeMonoidDegZeroHom (k X : Type*) [Semiring k] :
    MonoidAlgebra k (FreeMonoid X) →+* k where
  toFun f := f.coeff 1
  map_one' := by simp
  map_zero' := by simp
  map_add' _ _ := by simp
  map_mul' f g := by
    classical
    have hmul1 : ∀ u v : FreeMonoid X, u * v = 1 ↔ u = 1 ∧ v = 1 := fun u v ↦ ⟨fun h ↦ by
      have hl := congrArg FreeMonoid.toList h
      simp only [FreeMonoid.toList_mul, FreeMonoid.toList_one, List.append_eq_nil_iff] at hl
      exact ⟨FreeMonoid.ext hl.1, FreeMonoid.ext hl.2⟩, by rintro ⟨rfl, rfl⟩; simp⟩
    simp only [MonoidAlgebra.coeff_mul]
    rw [Finsupp.sum_eq_single 1 (fun u _ hu ↦ by
      rw [Finsupp.sum]; exact Finset.sum_eq_zero fun v _ ↦ by
        rw [ite_eq_right_iff]; exact fun h ↦ False.elim (hu ((hmul1 u v).mp h).1)) (by simp),
      Finsupp.sum_eq_single 1 (fun v _ hv ↦ by
        rw [ite_eq_right_iff]; exact fun h ↦ False.elim (hv ((hmul1 1 v).mp h).2)) (by simp)]
    simp

/-- Word-length grading gives `IsStablyFiniteRing (MonoidAlgebra k (FreeMonoid X))`. -/
theorem isStablyFiniteRing_freeMonoidAlgebra (k X : Type*) [Semiring k] [IsCancelAdd k]
    [IsStablyFiniteRing k] : IsStablyFiniteRing (MonoidAlgebra k (FreeMonoid X)) := by
  classical
  refine ⟨fun n ↦ ⟨fun {A B} hAB ↦ ?_⟩⟩
  let M : Matrix (Fin n) (Fin n) (MonoidAlgebra k (FreeMonoid X)) := B * A
  have hM2 : M * M = M := by
    calc M * M = B * (A * B) * A := by simp only [M, Matrix.mul_assoc]
      _ = M := by rw [hAB, Matrix.mul_one]
  let ε := freeMonoidDegZeroHom k X
  have hM0 : M.map ε = 1 := by
    rw [Matrix.map_mul]; exact IsDedekindFiniteMonoid.mul_eq_one_symm
      (by rw [← Matrix.map_mul, hAB, Matrix.map_one _ (map_zero _) (map_one _)])
  have hcoeff1 : ∀ i j : Fin n, (M i j).coeff 1 = if i = j then 1 else 0 := fun i j ↦ by
    have h := congrFun (congrFun hM0 i) j; rw [Matrix.map_apply, Matrix.one_apply] at h; exact h
  have hcoeff_pos : ∀ d : ℕ, 0 < d → ∀ (w : FreeMonoid X), w.toList.length = d →
      ∀ i j : Fin n, (M i j).coeff w = 0 := by
    intro d; induction d using Nat.strong_induction_on with | ind d ih =>
    intro hd w hlen i j
    have hne1w : (1 : FreeMonoid X) ≠ w := fun h ↦ by rw [← h] at hlen; simp at hlen; omega
    have hsq : ((M * M) i j).coeff w = (M i j).coeff w :=
      congrArg (fun f : MonoidAlgebra k (FreeMonoid X) ↦ f.coeff w) (congrFun (congrFun hM2 i) j)
    have hterm : ∀ r : Fin n, (M i r * M r j).coeff w =
        (M i r).coeff 1 * (M r j).coeff w + (M i r).coeff w * (M r j).coeff 1 := fun r ↦ by
      rw [MonoidAlgebra.coeff_mul]
      have hinner : ∀ u ∈ (M i r).coeff.support,
          ((M r j).coeff.sum fun v b ↦ if u * v = w then (M i r).coeff u * b else 0) =
            (if u = 1 then (M i r).coeff 1 * (M r j).coeff w else 0) +
            (if u = w then (M i r).coeff w * (M r j).coeff 1 else 0) := by
        intro u _; by_cases hu1 : u = 1
        · subst hu1; simp only [↓reduceIte, hne1w, add_zero, one_mul]
          rw [Finsupp.sum_eq_single w (fun v _ hv ↦ by simp [hv]) (by simp)]; simp
        · by_cases huw : u = w
          · subst huw; simp only [hu1, ↓reduceIte, zero_add]
            rw [Finsupp.sum_eq_single 1 (fun v _ hv ↦ by
              split_ifs with h
              · exfalso; have hl := congrArg (fun z : FreeMonoid X ↦ z.toList.length) h
                simp only [FreeMonoid.toList_mul, List.length_append, Nat.add_eq_left] at hl
                exact hv (FreeMonoid.ext (List.eq_nil_of_length_eq_zero hl))
              · rfl) (by simp)]; simp
          · simp only [hu1, ↓reduceIte, huw, add_zero]; rw [Finsupp.sum]
            refine Finset.sum_eq_zero fun v _ ↦ ?_; split_ifs with huv
            · have hl := congrArg (fun z : FreeMonoid X ↦ z.toList.length) huv
              simp only [FreeMonoid.toList_mul, List.length_append, hlen] at hl
              have hu_pos : 0 < u.toList.length := Nat.pos_of_ne_zero fun h0 ↦
                hu1 (FreeMonoid.ext (List.eq_nil_of_length_eq_zero h0))
              have hv_pos : 0 < v.toList.length := Nat.pos_of_ne_zero fun h0 ↦ huw
                (by have hv1 : v = 1 := FreeMonoid.ext (List.eq_nil_of_length_eq_zero h0)
                    subst hv1; simp [huv.symm])
              rw [ih u.toList.length (by omega) hu_pos u rfl i r, zero_mul]
            · rfl
      rw [Finsupp.sum, Finset.sum_congr rfl hinner, Finset.sum_add_distrib,
        Finset.sum_ite_eq', Finset.sum_ite_eq']
      split_ifs with h1 hw <;> simp [Finsupp.notMem_support_iff.mp, *]
    have hsum_eq : ((M * M) i j).coeff w = (M i j).coeff w + (M i j).coeff w := by
      rw [Matrix.mul_apply, MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
      simp_rw [hterm]; rw [Finset.sum_add_distrib]
      have hs1 : (∑ r : Fin n, (M i r).coeff 1 * (M r j).coeff w) = (M i j).coeff w := by
        rw [Finset.sum_eq_single i (fun r _ hr ↦ by simp [hcoeff1, Ne.symm hr]) (by simp)]
        simp [hcoeff1]
      have hs2 : (∑ r : Fin n, (M i r).coeff w * (M r j).coeff 1) = (M i j).coeff w := by
        rw [Finset.sum_eq_single j (fun r _ hr ↦ by simp [hcoeff1, hr]) (by simp)]
        simp [hcoeff1]
      rw [hs1, hs2]
    rw [hsum_eq] at hsq; exact add_left_cancel (hsq.trans (add_zero _).symm)
  ext i j w
  change (M i j).coeff w =
    ((1 : Matrix (Fin n) (Fin n) (MonoidAlgebra k (FreeMonoid X))) i j).coeff w
  by_cases hw : w = 1
  · subst hw; simp only [Matrix.one_apply, hcoeff1]; split_ifs <;> simp
  · have hpos : 0 < w.toList.length :=
      Nat.pos_of_ne_zero fun h0 ↦ hw (FreeMonoid.ext (List.eq_nil_of_length_eq_zero h0))
    simp only [Matrix.one_apply]; split_ifs
    · simp [MonoidAlgebra.one_def, Ne.symm hw, hcoeff_pos w.toList.length hpos w rfl i j]
    · simp [hcoeff_pos w.toList.length hpos w rfl i j]

/-- Strict separation `(IsStablyFiniteRing ∧ RankCondition) ↛ HasStrongRankCondition`. -/
theorem freeMonoidAlgebra_rat_fin_two_stablyFinite_rc_and_not_src :
    IsStablyFiniteRing (MonoidAlgebra ℚ (FreeMonoid (Fin 2))) ∧
      RankCondition (MonoidAlgebra ℚ (FreeMonoid (Fin 2))) ∧
      HasUnboundedGeneratingNumber (MonoidAlgebra ℚ (FreeMonoid (Fin 2))) ∧
      InvariantBasisNumber (MonoidAlgebra ℚ (FreeMonoid (Fin 2))) ∧
      ¬ HasStrongRankCondition (MonoidAlgebra ℚ (FreeMonoid (Fin 2))) := by
  have hsf := isStablyFiniteRing_freeMonoidAlgebra ℚ (Fin 2)
  have hrc : RankCondition (MonoidAlgebra ℚ (FreeMonoid (Fin 2))) :=
    rankCondition_of_ringHom (freeMonoidDegZeroHom ℚ (Fin 2)) inferInstance
  have hugn := (hasUnboundedGeneratingNumber_iff_rankCondition _).mpr hrc
  have hibn := @invariantBasisNumber_of_rankCondition _ _ hrc
  have hnsrc : ¬ HasStrongRankCondition (MonoidAlgebra ℚ (FreeMonoid (Fin 2))) := by
    rw [hasStrongRankCondition_iff, strongRankCondition_iff_succ]; intro h
    let s0 : FreeMonoid (Fin 2) := FreeMonoid.of 1
    let s1 : FreeMonoid (Fin 2) := FreeMonoid.of 1 * FreeMonoid.of 0
    let f : (Fin 2 → MonoidAlgebra ℚ (FreeMonoid (Fin 2))) →ₗ[MonoidAlgebra ℚ (FreeMonoid (Fin 2))]
        (Fin 1 → MonoidAlgebra ℚ (FreeMonoid (Fin 2))) :=
      { toFun := fun w _ ↦ w 0 * MonoidAlgebra.single s0 1 + w 1 * MonoidAlgebra.single s1 1
        map_add' := fun a b ↦ by funext _; simp [add_mul, add_assoc, add_left_comm]
        map_smul' := fun r a ↦ by funext _; simp [smul_eq_mul, mul_add, mul_assoc] }
    refine h 1 f fun a b hab ↦ ?_
    have hcoeff : ∀ (w : Fin 2 → MonoidAlgebra ℚ (FreeMonoid (Fin 2))) (u : FreeMonoid (Fin 2)),
        (f w 0).coeff (u * s0) = (w 0).coeff u ∧ (f w 0).coeff (u * s1) = (w 1).coeff u := by
      intro w u
      have hne01 : ∀ v : FreeMonoid (Fin 2), v * s1 ≠ u * s0 := fun v heq ↦ by
        have hlast := congrArg List.getLast? (congrArg FreeMonoid.toList heq)
        simp [s0, s1] at hlast
      have hne10 : ∀ v : FreeMonoid (Fin 2), v * s0 ≠ u * s1 := fun v heq ↦ by
        have hlast := congrArg List.getLast? (congrArg FreeMonoid.toList heq)
        simp [s0, s1] at hlast
      exact ⟨by simp [f, MonoidAlgebra.coeff_mul_single_of_forall_mul_ne _ _ hne01,
          MonoidAlgebra.coeff_mul_single_mul],
        by simp [f, MonoidAlgebra.coeff_mul_single_of_forall_mul_ne _ _ hne10,
          MonoidAlgebra.coeff_mul_single_mul]⟩
    ext i u; fin_cases i
    · exact (hcoeff a u).1.symm.trans (by rw [hab]; exact (hcoeff b u).1)
    · exact (hcoeff a u).2.symm.trans (by rw [hab]; exact (hcoeff b u).2)
  exact ⟨hsf, hrc, hugn, hibn, hnsrc⟩

private lemma list_fin_one_prefix_total : ∀ u v : List (Fin 1), u <+: v ∨ v <+: u
  | [], _ => Or.inl List.nil_prefix
  | _ :: _, [] => Or.inr List.nil_prefix
  | x :: u, y :: v => by
    obtain rfl : x = y := Subsingleton.elim x y
    exact (list_fin_one_prefix_total u v).elim
      (fun h ↦ Or.inl (List.cons_prefix_cons.mpr ⟨rfl, h⟩))
      (fun h ↦ Or.inr (List.cons_prefix_cons.mpr ⟨rfl, h⟩))

private def polyOneToLaurent {k : Type u} [CommRing k] :
    PolycyclicAlgebra k 1 →+* LaurentPolynomial k where
  toFun a := a.toFinsupp.sum fun p c ↦
    LaurentPolynomial.C c * LaurentPolynomial.T ((p.1.length : ℤ) - p.2.length)
  map_zero' := by change (0 : (List (Fin 1) × List (Fin 1)) →₀ k).sum _ = 0; simp
  map_one' := by
    change (Finsupp.single ([], []) (1 : k)).sum _ = 1; simp [LaurentPolynomial.T_zero]
  map_add' a b := by
    change (a.toFinsupp + b.toFinsupp).sum _ = _; rw [Finsupp.sum_add_index'] <;> simp [add_mul]
  map_mul' a b := by
    let φ (x : PolycyclicAlgebra k 1) : LaurentPolynomial k := x.toFinsupp.sum fun p c ↦
      LaurentPolynomial.C c * LaurentPolynomial.T ((p.1.length : ℤ) - p.2.length)
    have hadd : ∀ z₁ z₂, φ (z₁ + z₂) = φ z₁ + φ z₂ := fun z₁ z₂ ↦ by
      change (z₁.toFinsupp + z₂.toFinsupp).sum _ = _; rw [Finsupp.sum_add_index'] <;> simp [add_mul]
    have h0 : φ 0 = 0 := by change (0 : (List (Fin 1) × List (Fin 1)) →₀ k).sum _ = 0; simp
    change φ (a * b) = φ a * φ b
    induction a using poly_induction with
    | h0 => rw [zero_mul, h0, zero_mul]
    | hs p₁ c₁ => induction b using poly_induction with
      | h0 => rw [mul_zero, h0, mul_zero]
      | hs p₂ c₂ =>
        rw [polySingle_mul_polySingle]
        have hsum_s : ∀ q (r : k), φ (polySingle q r) =
            LaurentPolynomial.C r * LaurentPolynomial.T ((q.1.length : ℤ) - q.2.length) :=
          fun q r ↦ by simp [φ, polySingle_toFinsupp]
        rcases cancelYX_cases p₁.2 p₂.1 with ⟨r, hr, hc⟩ | ⟨r, hr, hc⟩ | ⟨h1, h2, _⟩
        · rw [show mulWord p₁ p₂ = some (p₁.1 ++ r, p₂.2) by simp [mulWord, hc], Option.elim_some,
            hsum_s, hsum_s, hsum_s, mul_mul_mul_comm, ← map_mul, ← LaurentPolynomial.T_add]
          have hlen := congrArg List.length hr; simp at hlen; congr 2; simp; omega
        · rw [show mulWord p₁ p₂ = some (p₁.1, p₂.2 ++ r) by simp [mulWord, hc], Option.elim_some,
            hsum_s, hsum_s, hsum_s, mul_mul_mul_comm, ← map_mul, ← LaurentPolynomial.T_add]
          have hlen := congrArg List.length hr; simp at hlen; congr 2; simp; omega
        · exact ((list_fin_one_prefix_total p₁.2 p₂.1).elim h1 h2).elim
      | ha x y ihx ihy => rw [mul_add, hadd, hadd, mul_add, ihx, ihy]
    | ha x y ihx ihy => rw [add_mul, hadd, hadd, add_mul, ihx, ihy]

private lemma polyOneToLaurent_surjective {k : Type u} [CommRing k] :
    Function.Surjective (polyOneToLaurent (k := k)) := by
  intro f; induction f using LaurentPolynomial.induction_on' with
  | add p q hp hq => obtain ⟨p', rfl⟩ := hp; obtain ⟨q', rfl⟩ := hq; exact ⟨p' + q', map_add _ _ _⟩
  | C_mul_T m c =>
    by_cases hm : 0 ≤ m
    · exact ⟨polySingle (List.replicate m.toNat 0, []) c, by
        simp [polyOneToLaurent, polySingle_toFinsupp, hm]⟩
    · exact ⟨polySingle ([], List.replicate (-m).toNat 0) c, by
        simp [polyOneToLaurent, polySingle_toFinsupp, Int.toNat_of_nonneg (by omega : 0 ≤ -m)]⟩

private lemma polyY_pow_eq (k : Type u) [CommRing k] (N : ℕ) :
    (polyY (k := k) (n := 1) 0) ^ N = polySingle ([], List.replicate N 0) 1 := by
  induction N with
  | zero => rfl
  | succ N ih =>
    rw [pow_succ, ih, polyY, polySingle_mul_polySingle, mulWord,
      (cancelYX_eq_nil_some_iff (List.replicate N 0) [] (List.replicate N 0)).mpr (by simp)]
    simp only [Option.map_some, List.nil_append, Option.elim_some, mul_one]
    exact congrArg (polySingle · 1) (Prod.ext rfl List.replicate_succ.symm)

private lemma polyY_pow_mul_eq_zero_of_polyToLaurent_eq_zero {k : Type u} [CommRing k]
    (a : PolycyclicAlgebra k 1) (ha : polyOneToLaurent a = 0) :
    ∃ N : ℕ, (polyY (k := k) (n := 1) 0) ^ N * a = 0 := by
  have hz : ∀ o : Option (List (Fin 1) × List (Fin 1)),
      (o.elim (0 : (List (Fin 1) × List (Fin 1)) →₀ k) fun _ ↦ 0) = 0 := fun o ↦ by cases o <;> rfl
  let N := a.toFinsupp.support.sup fun p ↦ p.1.length
  refine ⟨N, ?_⟩; rw [polyY_pow_eq]; ext q
  have hrep_fin1 : ∀ l : List (Fin 1), l = List.replicate l.length 0 :=
    fun l ↦ List.eq_replicate_iff.mpr ⟨rfl, fun x _ ↦ Subsingleton.elim x 0⟩
  have hmul : ((polySingle ([], List.replicate N 0) (1 : k) * a).toFinsupp) q =
      ∑ p ∈ a.toFinsupp.support, if ([], List.replicate (N - p.1.length + p.2.length) 0) = q
        then a.toFinsupp p else 0 := by
    change ((Finsupp.single ([], List.replicate N 0) (1 : k)).sum fun p₁ c₁ ↦
      a.toFinsupp.sum fun p₂ c₂ ↦ (mulWord p₁ p₂).elim 0 fun p ↦ Finsupp.single p (c₁ * c₂)) q = _
    rw [Finsupp.sum_single_index (by simp [hz]), Finsupp.sum_apply]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    have hle : p.1.length ≤ N := Finset.le_sup (f := fun p ↦ p.1.length) hp
    have hrep : List.replicate N (0 : Fin 1) = p.1 ++ List.replicate (N - p.1.length) 0 := by
      conv_lhs => rw [show N = p.1.length + (N - p.1.length) by omega,
        List.replicate_add, ← hrep_fin1 p.1]
    have hc : cancelYX (List.replicate N 0) p.1 = some ([], List.replicate (N - p.1.length) 0) :=
      (cancelYX_eq_nil_some_iff _ _ _).mpr hrep
    have hword : mulWord ([], List.replicate N 0) p =
        some ([], List.replicate (N - p.1.length + p.2.length) 0) := by
      simp only [mulWord, hc, Option.map_some, List.nil_append, Option.some.injEq,
        Prod.mk.injEq, true_and]
      conv_lhs => rw [hrep_fin1 p.2, ← List.replicate_add, add_comm]
    simp [hword, one_mul, Finsupp.single_apply]
  rw [hmul]; rcases q with ⟨u, v⟩
  cases u with
  | cons _ _ => exact Finset.sum_eq_zero fun _ _ ↦ by simp [Prod.ext_iff]
  | nil =>
    have hcoeff : (polyOneToLaurent a).coeff ((N : ℤ) - v.length) = 0 := by rw [ha]; simp
    change (a.toFinsupp.sum fun p c ↦ LaurentPolynomial.C c *
      LaurentPolynomial.T ((p.1.length : ℤ) - p.2.length)).coeff ((N : ℤ) - v.length) = 0
      at hcoeff
    rw [Finsupp.sum, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply] at hcoeff
    have hmatch : ∀ p ∈ a.toFinsupp.support,
        (if ([], List.replicate (N - p.1.length + p.2.length) 0) = (([] : List (Fin 1)), v)
          then a.toFinsupp p else 0) = (LaurentPolynomial.C (a.toFinsupp p) *
            LaurentPolynomial.T ((p.1.length : ℤ) - p.2.length)).coeff ((N : ℤ) - v.length) := by
      intro p hp; have hle : p.1.length ≤ N := Finset.le_sup (f := fun p ↦ p.1.length) hp
      rw [← LaurentPolynomial.single_eq_C_mul_T]
      change _ = (Finsupp.single ((p.1.length : ℤ) - p.2.length) (a.toFinsupp p))
        ((N : ℤ) - v.length)
      rw [Finsupp.single_apply]
      have heq_iff : List.replicate (N - p.1.length + p.2.length) (0 : Fin 1) = v ↔
          (p.1.length : ℤ) - p.2.length = (N : ℤ) - v.length :=
        ⟨fun h ↦ by have hl := congrArg List.length h; simp at hl; omega,
         fun h ↦ by (conv_rhs => rw [hrep_fin1 v]); congr 1; omega⟩
      simp [heq_iff]
    rw [Finset.sum_congr rfl hmatch]; exact hcoeff

/-- `PolycyclicAlgebra k 1` satisfies `HasStrongRankCondition` yet fails `IsDedekindFiniteMonoid`
and `IsStablyFiniteRing` for any nontrivial commutative ring `k`. -/
theorem polycyclicAlgebra_one_src_and_not_stablyFinite (k : Type u) [CommRing k] [Nontrivial k] :
    HasStrongRankCondition (PolycyclicAlgebra k 1) ∧
      ¬ IsDedekindFiniteMonoid (PolycyclicAlgebra k 1) ∧
      ¬ IsStablyFiniteRing (PolycyclicAlgebra k 1) := by
  have hnotdf : ¬ IsDedekindFiniteMonoid (PolycyclicAlgebra k 1) := fun hdf ↦ by
    have h2 : polyX (k := k) (n := 1) 0 * polyY (k := k) (n := 1) 0 = 1 :=
      @IsDedekindFiniteMonoid.mul_eq_one_symm _ _ hdf _ _ (by simp)
    have hmul : polyX (k := k) (n := 1) 0 * polyY (k := k) (n := 1) 0 =
        polySingle ([0], [0]) (1 : k) := by
      rw [polyX, polyY, polySingle_mul_polySingle]; simp [mulWord, cancelYX]
    have hbad := congrArg (fun a : PolycyclicAlgebra k 1 ↦ a.toFinsupp ([], [])) (hmul ▸ h2)
    change (Finsupp.single ([0], [0]) (1 : k)) ([], []) =
      (Finsupp.single ([], []) (1 : k)) ([], []) at hbad; simp at hbad
  have hnotsf : ¬ IsStablyFiniteRing (PolycyclicAlgebra k 1) := fun _ ↦ hnotdf inferInstance
  have hsrc : HasStrongRankCondition (PolycyclicAlgebra k 1) := by
    rw [hasStrongRankCondition_iff, strongRankCondition_iff_succ]; intro m f hf
    let M : Matrix (Fin (m + 1)) (Fin m) (PolycyclicAlgebra k 1) := fun i j ↦ f (Pi.single i 1) j
    have hf_eq : ∀ (w : Fin (m + 1) → PolycyclicAlgebra k 1) (j : Fin m),
        f w j = ∑ i, w i * M i j := fun w j ↦ by
      have hw : w = ∑ i : Fin (m + 1), w i • Pi.single i (1 : PolycyclicAlgebra k 1) := by
        ext p; simp [Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [hw, map_sum]; simp [M, Finset.sum_apply, smul_eq_mul]
    let fL : (Fin (m + 1) → LaurentPolynomial k) →ₗ[LaurentPolynomial k]
        (Fin m → LaurentPolynomial k) :=
      { toFun := fun v j ↦ ∑ i, v i * polyOneToLaurent (M i j)
        map_add' := fun u v ↦ by ext j; simp [add_mul, Finset.sum_add_distrib]
        map_smul' := fun c v ↦ by ext j; simp [Finset.mul_sum, mul_assoc] }
    have hL_not_inj : ¬ Function.Injective fL :=
      (@strongRankCondition_iff_succ (LaurentPolynomial k) _).mp inferInstance m fL
    obtain ⟨v, hv_ne, hv_ker⟩ : ∃ v : Fin (m + 1) → LaurentPolynomial k, v ≠ 0 ∧ fL v = 0 := by
      by_contra! hno; refine hL_not_inj fun u v huv ↦ sub_eq_zero.mp ?_
      by_contra hne; exact hno (u - v) hne (by rw [map_sub, huv, sub_self])
    choose vTil hvTil using fun i : Fin (m + 1) ↦ polyOneToLaurent_surjective (v i)
    have hker_L : ∀ j : Fin m, polyOneToLaurent (f vTil j) = 0 := fun j ↦ by
      rw [hf_eq vTil j, map_sum]; simp_rw [map_mul, hvTil]; exact congrFun hv_ker j
    choose N_j hN_j using fun j : Fin m ↦
      polyY_pow_mul_eq_zero_of_polyToLaurent_eq_zero (f vTil j) (hker_L j)
    let N : ℕ := Finset.univ.sup N_j
    have hkill : (polyY (k := k) (n := 1) 0 ^ N) • f vTil = 0 := by
      ext j; obtain ⟨d, hd⟩ :=
        Nat.exists_eq_add_of_le (Finset.le_sup (Finset.mem_univ j) : N_j j ≤ N)
      rw [Pi.smul_apply, smul_eq_mul, show N = N_j j + d from hd, add_comm, pow_add, mul_assoc,
        hN_j j, mul_zero, Pi.zero_apply]
    have hzero : (polyY (k := k) (n := 1) 0 ^ N) • vTil = 0 :=
      hf (by rw [map_smul, hkill, map_zero])
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hv_ne
    have hbad := congrArg polyOneToLaurent (congrFun hzero i₀)
    have hyL : polyOneToLaurent (polyY (k := k) (n := 1) 0) = LaurentPolynomial.T (-1) := by
      simp [polyOneToLaurent, polyY, polySingle_toFinsupp]
    simp only [Pi.smul_apply, smul_eq_mul, map_mul, map_pow, hvTil, hyL, LaurentPolynomial.T_pow,
      Pi.zero_apply, map_zero] at hbad
    have hmulT := congrArg (LaurentPolynomial.T (N : ℤ) * ·) hbad
    rw [mul_zero, ← mul_assoc, ← LaurentPolynomial.T_add,
      show (N : ℤ) + ↑N * (-1 : ℤ) = 0 by ring, LaurentPolynomial.T_zero, one_mul] at hmulT
    rw [Pi.zero_apply] at hi₀; exact hi₀ hmulT
  exact ⟨hsrc, hnotdf, hnotsf⟩

/-- Strict separation `HasStrongRankCondition ↛ IsStablyFiniteRing` over `ℚ`. -/
theorem polycyclicAlgebra_rat_one_src_and_not_stablyFinite :
    HasStrongRankCondition (PolycyclicAlgebra ℚ 1) ∧
      ¬ IsDedekindFiniteMonoid (PolycyclicAlgebra ℚ 1) ∧
      ¬ IsStablyFiniteRing (PolycyclicAlgebra ℚ 1) :=
  polycyclicAlgebra_one_src_and_not_stablyFinite ℚ

end PolycyclicAndSeparations

/-! ### Part 3: Kaplansky Trace Positivity and Stable Finiteness of $\mathbb{C}[G]$ -/
noncomputable section KaplanskyGroupAlgebras
open scoped InnerProductSpace

/-- Canonical Kaplansky trace `τ(x) = x_1` on `MonoidAlgebra ℂ G`. -/
def kaplanskyTrace {G : Type u} [Group G] (x : MonoidAlgebra ℂ G) : ℂ := x.coeff 1

theorem kaplanskyTrace_def {G : Type u} [Group G] (x : MonoidAlgebra ℂ G) :
    kaplanskyTrace x = x.coeff 1 := by rfl

theorem kaplanskyTrace_apply {G : Type u} [Group G] (x : MonoidAlgebra ℂ G) :
    kaplanskyTrace x = x.coeff 1 := by rfl

@[simp] theorem kaplanskyTrace_zero {G : Type u} [Group G] :
    kaplanskyTrace (0 : MonoidAlgebra ℂ G) = 0 := by simp [kaplanskyTrace_apply]

@[simp] theorem kaplanskyTrace_one {G : Type u} [Group G] :
    kaplanskyTrace (1 : MonoidAlgebra ℂ G) = 1 := by simp [kaplanskyTrace_apply]

@[simp] theorem kaplanskyTrace_single {G : Type u} [Group G] [DecidableEq G] (g : G) (c : ℂ) :
    kaplanskyTrace (MonoidAlgebra.single g c) = if g = 1 then c else 0 := by
  change (Finsupp.single g c) 1 = _; simp [Finsupp.single_apply]

theorem kaplanskyTrace_add {G : Type u} [Group G] (x y : MonoidAlgebra ℂ G) :
    kaplanskyTrace (x + y) = kaplanskyTrace x + kaplanskyTrace y := by simp [kaplanskyTrace_apply]

theorem kaplanskyTrace_smul {G : Type u} [Group G] (c : ℂ) (x : MonoidAlgebra ℂ G) :
    kaplanskyTrace (c • x) = c * kaplanskyTrace x := by simp [kaplanskyTrace_apply]

/-- Canonical group-algebra involution $x^* = \sum_{g \in G} \overline{x_g} g^{-1}$ on
`MonoidAlgebra ℂ G`. -/
def groupStar {G : Type u} [Group G] (x : MonoidAlgebra ℂ G) : MonoidAlgebra ℂ G :=
  x.coeff.sum fun g c ↦ MonoidAlgebra.single g⁻¹ (star c)

theorem groupStar_def {G : Type u} [Group G] (x : MonoidAlgebra ℂ G) :
    groupStar x = x.coeff.sum fun g c ↦ MonoidAlgebra.single g⁻¹ (star c) := by rfl

@[simp] theorem groupStar_single {G : Type u} [Group G] (g : G) (c : ℂ) :
    groupStar (MonoidAlgebra.single g c) = MonoidAlgebra.single g⁻¹ (star c) := by
  simp [groupStar_def]

@[simp] theorem groupStar_apply {G : Type u} [Group G] (x : MonoidAlgebra ℂ G) (g : G) :
    (groupStar x).coeff g = star (x.coeff g⁻¹) := by
  classical
  rw [groupStar_def, Finsupp.sum, MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply,
    Finset.sum_eq_single g⁻¹]
  · simp
  · intro h _ hne; rw [MonoidAlgebra.coeff_single, Finsupp.single_apply, ite_eq_right_iff]
    exact fun heq ↦ False.elim (hne (by rw [← heq, inv_inv]))
  · intro hg; simp [Finsupp.notMem_support_iff.mp hg]

@[simp] theorem groupStar_zero {G : Type u} [Group G] :
    groupStar (0 : MonoidAlgebra ℂ G) = 0 := by ext g; simp

@[simp] theorem groupStar_one {G : Type u} [Group G] :
    groupStar (1 : MonoidAlgebra ℂ G) = 1 := by ext g; simp [MonoidAlgebra.one_def]

theorem groupStar_add {G : Type u} [Group G] (x y : MonoidAlgebra ℂ G) :
    groupStar (x + y) = groupStar x + groupStar y := by ext g; simp

theorem groupStar_smul {G : Type u} [Group G] (c : ℂ) (x : MonoidAlgebra ℂ G) :
    groupStar (c • x) = star c • groupStar x := by ext g; simp

@[simp] theorem groupStar_groupStar {G : Type u} [Group G] (x : MonoidAlgebra ℂ G) :
    groupStar (groupStar x) = x := by ext g; simp

theorem groupStar_mul {G : Type u} [Group G] (x y : MonoidAlgebra ℂ G) :
    groupStar (x * y) = groupStar y * groupStar x := by
  classical
  refine MonoidAlgebra.induction_linear x (by simp)
    (fun a b ha hb ↦ by simp [add_mul, mul_add, groupStar_add, ha, hb]) fun g a ↦ ?_
  refine MonoidAlgebra.induction_linear y (by simp)
    (fun c d hc hd ↦ by simp [mul_add, add_mul, groupStar_add, hc, hd]) fun h b ↦ ?_
  simp [MonoidAlgebra.single_mul_single, mul_inv_rev, mul_comm]

/-- Traciality of `kaplanskyTrace` on `MonoidAlgebra ℂ G`. -/
theorem kaplanskyTrace_mul_comm {G : Type u} [Group G] (x y : MonoidAlgebra ℂ G) :
    kaplanskyTrace (x * y) = kaplanskyTrace (y * x) := by
  classical
  refine MonoidAlgebra.induction_linear x (by simp)
    (fun a b ha hb ↦ by rw [add_mul, mul_add, kaplanskyTrace_add, kaplanskyTrace_add, ha, hb])
    fun g a ↦ ?_
  refine MonoidAlgebra.induction_linear y (by simp)
    (fun c d hc hd ↦ by rw [mul_add, add_mul, kaplanskyTrace_add, kaplanskyTrace_add, hc, hd])
    fun h b ↦ ?_
  simp only [MonoidAlgebra.single_mul_single, kaplanskyTrace_single]
  by_cases h1 : g * h = 1
  · simp [h1, mul_eq_one_comm.mp h1, mul_comm]
  · simp [h1, show h * g ≠ 1 from fun hc ↦ h1 (mul_eq_one_comm.mp hc)]

theorem kaplanskyTrace_groupStar_mul_self {G : Type u} [Group G] (x : MonoidAlgebra ℂ G) :
    kaplanskyTrace (groupStar x * x) = x.coeff.sum fun _ c ↦ star c * c := by
  classical
  rw [kaplanskyTrace_apply, MonoidAlgebra.coeff_mul, Finsupp.sum_comm]
  refine Finset.sum_congr rfl fun v _ ↦ ?_; dsimp only; rw [Finsupp.sum]
  by_cases hv1 : v⁻¹ ∈ (groupStar x).coeff.support
  · rw [Finset.sum_eq_single v⁻¹ (fun u _ hu ↦ by
        rw [ite_eq_right_iff]; exact fun h ↦ False.elim (hu (eq_inv_of_mul_eq_one_left h)))
        (fun h ↦ False.elim (h hv1)),
      ite_eq_left_iff.mpr fun hne ↦ False.elim (hne (inv_mul_cancel v)), groupStar_apply, inv_inv]
  · have hv0 : x.coeff v = 0 := by simpa [groupStar_apply] using Finsupp.notMem_support_iff.mp hv1
    rw [Finset.sum_eq_zero fun u hu ↦ by
      rw [ite_eq_right_iff]; exact fun h ↦ False.elim (hv1 ((eq_inv_of_mul_eq_one_left h) ▸ hu))]
    simp [hv0]

theorem kaplanskyTrace_groupStar_mul_self_nonneg {G : Type u} [Group G]
    (x : MonoidAlgebra ℂ G) : 0 ≤ (kaplanskyTrace (groupStar x * x)).re := by
  rw [kaplanskyTrace_groupStar_mul_self, Finsupp.sum, Complex.re_sum]
  refine Finset.sum_nonneg fun g _ ↦ ?_
  rw [RCLike.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im]
  nlinarith [sq_nonneg (x.coeff g).re, sq_nonneg (x.coeff g).im]

@[simp] theorem kaplanskyTrace_groupStar_mul_self_eq_zero_iff {G : Type u} [Group G]
    (x : MonoidAlgebra ℂ G) : kaplanskyTrace (groupStar x * x) = 0 ↔ x = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  have hre := congrArg Complex.re h
  rw [kaplanskyTrace_groupStar_mul_self, Finsupp.sum, Complex.re_sum, Complex.zero_re] at hre
  have hzero := (Finset.sum_eq_zero_iff_of_nonneg fun g _ ↦ by
    rw [RCLike.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im]
    nlinarith [sq_nonneg (x.coeff g).re, sq_nonneg (x.coeff g).im]).mp hre
  ext g; by_cases hg : g ∈ x.coeff.support
  · have hg0 := hzero g hg
    rw [RCLike.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im] at hg0
    simpa [MonoidAlgebra.coeff_zero, Complex.ext_iff] using And.intro
      (show (x.coeff g).re = 0 by nlinarith [sq_nonneg (x.coeff g).re, sq_nonneg (x.coeff g).im])
      (show (x.coeff g).im = 0 by nlinarith [sq_nonneg (x.coeff g).re, sq_nonneg (x.coeff g).im])
  · exact Finsupp.notMem_support_iff.mp hg

/-- Residually finite group predicate wrapping Mathlib's `Group.ResiduallyFinite`. -/
def IsResiduallyFiniteGroup (G : Type u) [Group G] : Prop := Group.ResiduallyFinite G

theorem isResiduallyFiniteGroup_def (G : Type u) [Group G] :
    IsResiduallyFiniteGroup G = Group.ResiduallyFinite G := by rfl

@[simp] theorem isResiduallyFiniteGroup_iff (G : Type u) [Group G] :
    IsResiduallyFiniteGroup G ↔ Group.ResiduallyFinite G := by rfl

/-- Stable finiteness of `MonoidAlgebra ℂ G` for any finite group `G`, proved via finite
dimensionality and left Noetherianity. -/
theorem finiteGroup_complexGroupAlgebra_isStablyFiniteRing (G : Type u) [Group G] [Finite G] :
    IsStablyFiniteRing (MonoidAlgebra ℂ G) := by
  have : Fintype G := Fintype.ofFinite G
  have : Module.Finite ℂ (MonoidAlgebra ℂ G) := Module.Finite.of_basis (MonoidAlgebra.basis G ℂ)
  have hsmul : ∀ (c : ℂ) (a : MonoidAlgebra ℂ G), c • a = (MonoidAlgebra.single (1 : G) c) * a :=
    fun c a ↦ by ext g; simp [MonoidAlgebra.coeff_single_mul_apply]
  have : IsNoetherianRing (MonoidAlgebra ℂ G) :=
    (isNoetherianRing_iff_ideal_fg (MonoidAlgebra ℂ G)).mpr fun I ↦ by
      let I0 : Submodule ℂ (MonoidAlgebra ℂ G) :=
        { carrier := I, add_mem' := fun {a b} ↦ I.add_mem, zero_mem' := I.zero_mem
          smul_mem' := fun c a ha ↦ (hsmul c a).symm ▸ I.mul_mem_left _ ha }
      obtain ⟨S, hS⟩ := (isNoetherian_def.mp (inferInstance : IsNoetherian ℂ _)) I0
      refine ⟨S, le_antisymm (Ideal.span_le.mpr fun s hs ↦
          show s ∈ I0 from hS ▸ Submodule.subset_span hs) fun x hx ↦ Submodule.span_induction
        (p := fun y _ ↦ y ∈ Ideal.span (S : Set (MonoidAlgebra ℂ G)))
        (fun _ hs ↦ Ideal.subset_span hs) (Ideal.zero_mem _) (fun _ _ _ _ ↦ Ideal.add_mem _)
        (fun c a _ ha ↦ (hsmul c a).symm ▸ Ideal.mul_mem_left _ _ ha)
        (hS.symm ▸ show x ∈ I0 from hx)⟩
  infer_instance

/-- Stable finiteness of `MonoidAlgebra ℂ G` for any residually finite group `G`. -/
theorem residuallyFiniteGroup_complexGroupAlgebra_isStablyFiniteRing (G : Type u) [Group G]
    (hG : IsResiduallyFiniteGroup G) : IsStablyFiniteRing (MonoidAlgebra ℂ G) := by
  classical
  have : Group.ResiduallyFinite G := (isResiduallyFiniteGroup_iff G).mp hG
  refine ⟨fun n ↦ ⟨fun {A B} hAB ↦ ?_⟩⟩
  let P := 1 - B * A
  let S : Finset G := Finset.univ.biUnion fun i ↦ Finset.univ.biUnion fun j ↦ (P i j).coeff.support
  let ι := {p : S × S // p.1.1 ≠ p.2.1}
  choose H hH using fun p : ι ↦
    Group.exists_finiteIndexNormalSubgroup_of_residuallyFinite p.1.1.1 p.1.2.1 p.2
  let Q := ∀ p : ι, G ⧸ (H p).toSubgroup
  have : ∀ p : ι, (H p).toSubgroup.FiniteIndex := fun p ↦ (H p).isFiniteIndex'
  have : Finite Q := Pi.finite
  let φ : G →* Q := MonoidHom.pi fun p ↦ QuotientGroup.mk' (H p).toSubgroup
  let Φ := MonoidAlgebra.mapDomainAlgHom ℂ ℂ φ
  have hΦAB : A.map Φ.toRingHom * B.map Φ.toRingHom = 1 := by
    rw [← Matrix.map_mul, hAB, Matrix.map_one _ (map_zero _) (map_one _)]
  have : IsStablyFiniteRing (MonoidAlgebra ℂ Q) :=
    finiteGroup_complexGroupAlgebra_isStablyFiniteRing Q
  have hΦBA := IsDedekindFiniteMonoid.mul_eq_one_symm hΦAB
  have hΦP : P.map Φ.toRingHom = 0 := by
    change (1 - B * A).map Φ.toRingHom = 0
    rw [Matrix.map_sub _ (map_sub Φ.toRingHom), Matrix.map_one _ (map_zero _) (map_one _),
      Matrix.map_mul, hΦBA, sub_self]
  have hP0 : P = 0 := by
    ext i j g; by_cases hg : g ∈ (P i j).coeff.support
    · have hgS : g ∈ S := Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _,
        Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, hg⟩⟩
      have h0 : (Φ (P i j)).coeff (φ g) = 0 := by
        have hp := congrFun (congrFun hΦP i) j
        simp only [Matrix.map_apply, Matrix.zero_apply] at hp
        change (Φ.toRingHom (P i j)).coeff (φ g) = 0; rw [hp]; simp
      rw [MonoidAlgebra.mapDomainAlgHom_apply, MonoidAlgebra.mapDomain, MonoidAlgebra.coeff_ofCoeff,
        Finsupp.mapDomain, Finsupp.sum_apply] at h0
      have hinj : ∀ h ∈ (P i j).coeff.support, φ h = φ g → h = g := fun h hh hφ ↦ by
        by_contra hne
        have hhS : h ∈ S := Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _,
          Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, hh⟩⟩
        exact hH ⟨(⟨h, hhS⟩, ⟨g, hgS⟩), hne⟩ (congrFun hφ _)
      have hsum : (∑ h ∈ (P i j).coeff.support, if φ h = φ g then (P i j).coeff h else 0) =
          (P i j).coeff g := by
        rw [Finset.sum_eq_single g (fun h hh hne ↦ by
          rw [ite_eq_right (fun hφ ↦ hne (hinj h hh hφ))]) (fun h ↦ False.elim (h hg)),
          ite_eq_left_iff.mpr fun hne ↦ False.elim (hne rfl)]
      simp_rw [Finsupp.single_apply] at h0; rwa [Finsupp.sum, hsum] at h0
    · exact Finsupp.notMem_support_iff.mp hg
  exact (sub_eq_zero.mp hP0).symm

private abbrev L2Vec (n : ℕ) (G : Type u) := lp (fun _ : Fin n × G ↦ ℂ) 2

private lemma tsum_fin_prod {n : ℕ} {G : Type u} {E : Type*} [AddCommMonoid E]
    [TopologicalSpace E] [ContinuousAdd E] [T3Space E] (f : Fin n × G → E)
    (hf : ∀ i : Fin n, Summable fun g : G ↦ f (i, g)) (hf_all : Summable f) :
    ∑' p : Fin n × G, f p = ∑ i : Fin n, ∑' g : G, f (i, g) := by
  rw [← (Equiv.sigmaEquivProd (Fin n) G).tsum_eq]; simp only [Equiv.sigmaEquivProd_apply]
  exact (((Equiv.sigmaEquivProd (Fin n) G).summable_iff.mpr hf_all).tsum_sigma' hf).trans
    (tsum_fintype _)

private def elemMatrixShift {n : ℕ} {G : Type u} [Group G] (i j : Fin n) (g : G) :
    L2Vec n G →L[ℂ] L2Vec n G := by
  classical
  have mem_elem : ∀ ψ : L2Vec n G, Memℓp (fun (k, h) ↦ if k = i then ψ (j, g⁻¹ * h) else 0) 2 :=
    fun ψ ↦ by
      rw [memℓp_gen_iff (by norm_num)]
      have hs : Summable fun h : G ↦ ‖ψ (j, g⁻¹ * h)‖ ^ (2 : ENNReal).toReal :=
        ((lp.memℓp ψ).summable (by norm_num)).comp_injective (i := fun h : G ↦ (j, g⁻¹ * h))
          (fun _ _ h ↦ mul_left_cancel (Prod.mk.inj h).2)
      refine (Equiv.sigmaEquivProd (Fin n) G).summable_iff.mp
        ((summable_sigma_of_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _).mpr
          ⟨fun k ↦ if hk : k = i then by simpa [Equiv.sigmaEquivProd_apply, hk] using hs
            else by simp [Equiv.sigmaEquivProd_apply, hk], Summable.of_finite⟩)
  refine LinearMap.mkContinuous
    { toFun := fun ψ ↦ ⟨fun (k, h) ↦ if k = i then ψ (j, g⁻¹ * h) else 0, mem_elem ψ⟩
      map_add' := fun a b ↦ by
        ext ⟨k, h⟩; change (if k = i then (a + b) (j, g⁻¹ * h) else 0) = _
        simp only [lp.coeFn_add, Pi.add_apply]; split_ifs <;> simp
      map_smul' := fun c a ↦ by
        ext ⟨k, h⟩; change (if k = i then (c • a) (j, g⁻¹ * h) else 0) = _
        simp only [lp.coeFn_smul, Pi.smul_apply]; split_ifs <;> simp } 1 fun ψ ↦ ?_
  rw [one_mul, lp.norm_eq_tsum_rpow (by norm_num), lp.norm_eq_tsum_rpow (by norm_num)]
  refine Real.rpow_le_rpow (tsum_nonneg fun _ ↦ by positivity) ?_ (by norm_num)
  have hs1 := (memℓp_gen_iff (by norm_num)).mp (mem_elem ψ)
  have hs2 : Summable fun p : Fin n × G ↦ ‖ψ p‖ ^ (2 : ENNReal).toReal :=
    (lp.memℓp ψ).summable (by norm_num)
  have h1 : (∑' p : Fin n × G, ‖(if p.1 = i then ψ (j, g⁻¹ * p.2) else 0)‖ ^ (2 : ENNReal).toReal) =
      ∑' h : G, ‖ψ (j, g⁻¹ * h)‖ ^ (2 : ENNReal).toReal := by
    rw [tsum_fin_prod _ (fun k ↦ if hk : k = i then by
          simpa [hk, Function.comp_def] using hs2.comp_injective (i := fun h : G ↦ (j, g⁻¹ * h))
            (fun _ _ h ↦ mul_left_cancel (Prod.mk.inj h).2)
        else by simp [hk]) hs1, Finset.sum_eq_single i (fun k _ hk ↦ by simp [hk])
          (fun h ↦ False.elim (h (Finset.mem_univ i)))]; simp
  have h2 : ∑' h : G, ‖ψ (j, h)‖ ^ (2 : ENNReal).toReal ≤
      ∑' p : Fin n × G, ‖ψ p‖ ^ (2 : ENNReal).toReal := by
    rw [tsum_fin_prod _ (fun k ↦ hs2.comp_injective (i := fun h : G ↦ (k, h))
      (fun _ _ h ↦ (Prod.mk.inj h).2)) hs2]
    exact Finset.single_le_sum (f := fun k : Fin n ↦ ∑' h : G, ‖ψ (k, h)‖ ^ (2 : ENNReal).toReal)
      (fun _ _ ↦ tsum_nonneg fun _ ↦ by positivity) (Finset.mem_univ j)
  calc _ = ∑' h : G, ‖ψ (j, g⁻¹ * h)‖ ^ (2 : ENNReal).toReal := h1
    _ = ∑' h : G, ‖ψ (j, h)‖ ^ (2 : ENNReal).toReal :=
        (Equiv.mulLeft g⁻¹).tsum_eq fun h ↦ ‖ψ (j, h)‖ ^ (2 : ENNReal).toReal
    _ ≤ _ := h2

private lemma elemMatrixShift_apply {n : ℕ} {G : Type u} [Group G]
    (i j : Fin n) (g : G) (ψ : L2Vec n G) (k : Fin n) (h : G) :
    elemMatrixShift i j g ψ (k, h) = if k = i then ψ (j, g⁻¹ * h) else 0 := rfl

private lemma tsum_elemMatrixShift_inner_left {n : ℕ} {G : Type u} [Group G] (i j : Fin n) (g : G)
    (φ ψ : L2Vec n G) :
    (∑' p : Fin n × G, ⟪elemMatrixShift i j g φ p, ψ p⟫_ℂ) =
      ∑' h : G, ⟪φ (j, g⁻¹ * h), ψ (i, h)⟫_ℂ := by
  classical
  have : Fact (1 ≤ (2 : ENNReal)) := ⟨by norm_num⟩
  have hs := lp.summable_inner (𝕜 := ℂ) (elemMatrixShift i j g φ) ψ
  have hs_col : ∀ k : Fin n, Summable fun h : G ↦ ⟪elemMatrixShift i j g φ (k, h), ψ (k, h)⟫_ℂ :=
    fun k ↦ hs.comp_injective (i := fun h : G ↦ (k, h)) (fun _ _ h ↦ (Prod.mk.inj h).2)
  rw [tsum_fin_prod _ hs_col hs, Finset.sum_eq_single i (fun k _ hk ↦ by
    simp [elemMatrixShift_apply, hk]) (fun hi ↦ False.elim (hi (Finset.mem_univ i)))]
  simp only [elemMatrixShift_apply, ↓reduceIte]

private lemma tsum_elemMatrixShift_inner_right {n : ℕ} {G : Type u} [Group G] (i j : Fin n) (g : G)
    (φ ψ : L2Vec n G) :
    (∑' p : Fin n × G, ⟪φ p, elemMatrixShift j i g⁻¹ ψ p⟫_ℂ) =
      ∑' h : G, ⟪φ (j, h), ψ (i, g * h)⟫_ℂ := by
  classical
  have : Fact (1 ≤ (2 : ENNReal)) := ⟨by norm_num⟩
  have hs := lp.summable_inner (𝕜 := ℂ) φ (elemMatrixShift j i g⁻¹ ψ)
  have hs_col : ∀ k : Fin n,
      Summable fun h : G ↦ ⟪φ (k, h), elemMatrixShift j i g⁻¹ ψ (k, h)⟫_ℂ :=
    fun k ↦ hs.comp_injective (i := fun h : G ↦ (k, h)) (fun _ _ h ↦ (Prod.mk.inj h).2)
  rw [tsum_fin_prod _ hs_col hs, Finset.sum_eq_single j (fun k _ hk ↦ by
    simp [elemMatrixShift_apply, hk]) (fun hj ↦ False.elim (hj (Finset.mem_univ j)))]
  simp only [elemMatrixShift_apply, ↓reduceIte, inv_inv]

private lemma star_elemMatrixShift {n : ℕ} {G : Type u} [Group G] (i j : Fin n) (g : G) :
    star (elemMatrixShift (n := n) i j g) = elemMatrixShift j i g⁻¹ := by
  have : Fact (1 ≤ (2 : ENNReal)) := ⟨by norm_num⟩
  refine ContinuousLinearMap.ext fun ψ ↦ ext_inner_left ℂ fun φ ↦ ?_
  rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right,
    lp.inner_eq_tsum, lp.inner_eq_tsum, tsum_elemMatrixShift_inner_left,
    tsum_elemMatrixShift_inner_right]
  simpa only [Equiv.coe_mulLeft, mul_inv_cancel_left] using
    (Equiv.mulLeft g⁻¹).tsum_eq fun h ↦ ⟪φ (j, h), ψ (i, g * h)⟫_ℂ

private lemma elemMatrixShift_mul {n : ℕ} {G : Type u} [Group G] (i j k l : Fin n) (g h : G) :
    elemMatrixShift i j g * elemMatrixShift k l h =
      if j = k then elemMatrixShift i l (g * h) else 0 := by
  classical
  ext ψ ⟨p, q⟩; change elemMatrixShift i j g (elemMatrixShift k l h ψ) (p, q) = _
  by_cases hjk : j = k
  · subst hjk; by_cases hpi : p = i <;> simp [elemMatrixShift_apply, hpi, mul_assoc]
  · simp [elemMatrixShift_apply, hjk]

private def entryOp {n : ℕ} {G : Type u} [Group G] (i j : Fin n) (a : MonoidAlgebra ℂ G) :
    L2Vec n G →L[ℂ] L2Vec n G := a.coeff.sum fun g c ↦ c • elemMatrixShift i j g

private lemma entryOp_single {n : ℕ} {G : Type u} [Group G] (i j : Fin n) (g : G) (c : ℂ) :
    entryOp i j (MonoidAlgebra.single g c) = c • elemMatrixShift i j g := by
  dsimp only [entryOp]
  rw [MonoidAlgebra.coeff_single]
  exact Finsupp.sum_single_index (zero_smul ℂ (elemMatrixShift i j g))

private def leftRegularMatRep {n : ℕ} {G : Type u} [Group G]
    (M : Matrix (Fin n) (Fin n) (MonoidAlgebra ℂ G)) : L2Vec n G →L[ℂ] L2Vec n G :=
  ∑ i : Fin n, ∑ j : Fin n, entryOp i j (M i j)

private def rightShiftOp {n : ℕ} {G : Type u} [Group G] (h : G) : L2Vec n G →L[ℂ] L2Vec n G :=
  LinearMap.mkContinuous
    { toFun := fun ψ ↦ ⟨fun (i, g) ↦ ψ (i, g * h), (memℓp_gen_iff (by norm_num)).mpr
        ((Equiv.prodCongr (Equiv.refl (Fin n)) (Equiv.mulRight h)).summable_iff.mpr
          ((lp.memℓp ψ).summable (by norm_num)))⟩
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl } 1 fun ψ ↦ by
      rw [one_mul, lp.norm_eq_tsum_rpow (by norm_num), lp.norm_eq_tsum_rpow (by norm_num)]
      exact le_of_eq (congrArg (· ^ (1 / (2 : ENNReal).toReal)) ((Equiv.prodCongr (Equiv.refl _)
        (Equiv.mulRight h)).tsum_eq fun p ↦ ‖ψ p‖ ^ (2 : ENNReal).toReal))

private lemma rightShiftOp_apply {n : ℕ} {G : Type u} [Group G] (h : G)
    (ψ : L2Vec n G) (k : Fin n) (g : G) : rightShiftOp h ψ (k, g) = ψ (k, g * h) := rfl

private lemma entryOp_add {n : ℕ} {G : Type u} [Group G] (i j : Fin n) (a b : MonoidAlgebra ℂ G) :
    entryOp i j (a + b) = entryOp i j a + entryOp i j b := by
  rw [entryOp, MonoidAlgebra.coeff_add, Finsupp.sum_add_index'
    (fun g ↦ zero_smul ℂ (elemMatrixShift i j g))
    (fun g c₁ c₂ ↦ add_smul c₁ c₂ (elemMatrixShift i j g))]; rfl

private lemma entryOp_sum {n : ℕ} {G : Type u} [Group G] {ι : Type*} (s : Finset ι)
    (i j : Fin n) (f : ι → MonoidAlgebra ℂ G) :
    entryOp i j (∑ r ∈ s, f r) = ∑ r ∈ s, entryOp i j (f r) := by
  classical
  induction s using Finset.induction with
  | empty => simp [entryOp]
  | insert a t ha ih => rw [Finset.sum_insert ha, entryOp_add, ih, Finset.sum_insert ha]

private lemma entryOp_mul {n : ℕ} {G : Type u} [Group G] (i j k l : Fin n)
    (a b : MonoidAlgebra ℂ G) :
    entryOp i j a * entryOp k l b = if j = k then entryOp i l (a * b) else 0 := by
  classical
  refine MonoidAlgebra.induction_linear a (by simp [entryOp]) (fun a₁ a₂ ha₁ ha₂ ↦ by
    simp_rw [entryOp_add, add_mul, ha₁, ha₂]; split_ifs <;> simp [entryOp_add]) fun g₁ c₁ ↦ ?_
  refine MonoidAlgebra.induction_linear b (by simp [entryOp]) (fun b₁ b₂ hb₁ hb₂ ↦ by
    simp_rw [entryOp_add, mul_add, hb₁, hb₂]; split_ifs <;> simp [entryOp_add]) fun g₂ c₂ ↦ ?_
  simp only [entryOp_single, MonoidAlgebra.single_mul_single, smul_mul_smul_comm,
    elemMatrixShift_mul]
  by_cases hjk : j = k
  · simp [hjk]
  · simp only [hjk, ↓reduceIte]
    ext ψ p
    simp

private lemma star_entryOp {n : ℕ} {G : Type u} [Group G] (i j : Fin n)
    (a : MonoidAlgebra ℂ G) : star (entryOp i j a) = entryOp j i (groupStar a) := by
  classical
  refine MonoidAlgebra.induction_linear a ?_ (fun a₁ a₂ h₁ h₂ ↦ ?_) fun g c ↦ ?_
  · rw [show entryOp i j (0 : MonoidAlgebra ℂ G) = 0 by simp [entryOp],
      groupStar_zero, show entryOp j i (0 : MonoidAlgebra ℂ G) = 0 by simp [entryOp]]
    exact star_zero (L2Vec n G →L[ℂ] L2Vec n G)
  · rw [entryOp_add, groupStar_add, entryOp_add, ← h₁, ← h₂]
    exact @star_add (L2Vec n G →L[ℂ] L2Vec n G) _ _ _ _
  · rw [entryOp_single, groupStar_single, entryOp_single, star_smul, star_elemMatrixShift]

private lemma entryOp_apply_basis {n : ℕ} {G : Type u} [Group G] [DecidableEq G]
    (i' j' j i : Fin n) (g : G) (a : MonoidAlgebra ℂ G) :
    entryOp i' j' a (lp.single 2 (j, (1 : G)) (1 : ℂ)) (i, g) =
      if i = i' ∧ j' = j then a.coeff g else 0 := by
  have : Fact (1 ≤ (2 : ENNReal)) := ⟨by norm_num⟩
  refine MonoidAlgebra.induction_linear a (by simp [entryOp]) (fun a₁ a₂ ha₁ ha₂ ↦ by
    simp only [entryOp_add, add_apply, lp.coeFn_add, Pi.add_apply, MonoidAlgebra.coeff_add,
      ha₁, ha₂]; split_ifs <;> simp) fun h c ↦ ?_
  simp only [entryOp_single, smul_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
    elemMatrixShift_apply]
  by_cases hi : i = i' <;> by_cases hj : j' = j <;> by_cases hg : h = g <;>
    simp [hi, hj, hg, inv_mul_eq_one]

private lemma commute_entryOp_rightShiftOp {n : ℕ} {G : Type u} [Group G] (i j : Fin n)
    (a : MonoidAlgebra ℂ G) (h : G) : Commute (entryOp i j a) (rightShiftOp h) := by
  classical
  refine MonoidAlgebra.induction_linear a (by simp [entryOp])
    (fun a₁ a₂ h₁ h₂ ↦ by rw [entryOp_add]; exact h₁.add_left h₂) fun g c ↦ ?_
  rw [entryOp_single, commute_iff_eq]; ext ψ ⟨k, x⟩
  change (c • elemMatrixShift i j g) (rightShiftOp h ψ) (k, x) =
    rightShiftOp h ((c • elemMatrixShift i j g) ψ) (k, x)
  rw [rightShiftOp_apply, smul_apply, smul_apply, lp.coeFn_smul, lp.coeFn_smul, Pi.smul_apply,
    Pi.smul_apply, elemMatrixShift_apply, elemMatrixShift_apply, rightShiftOp_apply, mul_assoc]

private lemma sum_kaplanskyTrace_mul_comm {n : ℕ} {G : Type u} [Group G]
    (M N : Matrix (Fin n) (Fin n) (MonoidAlgebra ℂ G)) :
    ∑ i : Fin n, kaplanskyTrace ((M * N) i i) = ∑ i : Fin n, kaplanskyTrace ((N * M) i i) := by
  simp only [Matrix.mul_apply, kaplanskyTrace_apply, MonoidAlgebra.coeff_sum,
    Finsupp.finsetSum_apply]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ kaplanskyTrace_mul_comm _ _

private lemma kaplanskyOrthogonalize_closed_starSubalgebra {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (S₀ : StarSubalgebra ℂ (H →L[ℂ] H))
    (e : S₀.topologicalClosure) (he : IsIdempotentElem e) :
    ∃ p : S₀.topologicalClosure, IsStarProjection p ∧ p * e = e ∧ e * p = p := by
  have : IsClosed (S₀.topologicalClosure : Set (H →L[ℂ] H)) := S₀.isClosed_topologicalClosure
  let _ : StarOrderedRing S₀.topologicalClosure :=
    Subtype.starOrderedRing (𝕜 := ℂ) S₀.topologicalClosure
  exact ⟨CStarAlgebra.kaplanskyOrthogonalize e,
    CStarAlgebra.isStarProjection_kaplanskyOrthogonalize he,
    CStarAlgebra.kaplanskyOrthogonalize_mul_self he, CStarAlgebra.mul_kaplanskyOrthogonalize he⟩

/-- Kaplansky's direct-finiteness theorem for arbitrary groups `G` via
`lp (fun _ : Fin n × G ↦ ℂ) 2` and `CStarAlgebra.kaplanskyOrthogonalize`. -/
theorem group_complexGroupAlgebra_isStablyFiniteRing (G : Type u) [Group G] :
    IsStablyFiniteRing (MonoidAlgebra ℂ G) := by
  classical
  have : Fact (1 ≤ (2 : ENNReal)) := ⟨by norm_num⟩
  refine ⟨fun n ↦ ⟨fun {A B} hAB ↦ ?_⟩⟩
  let eBasis : Fin n → G → L2Vec n G := fun i g ↦ lp.single 2 (i, g) (1 : ℂ)
  have heBasis_inner : ∀ (i : Fin n) (g : G) (ψ : L2Vec n G), ⟪eBasis i g, ψ⟫_ℂ = ψ (i, g) :=
    fun i g ψ ↦ by
      dsimp only [eBasis]; rw [lp.inner_single_left, RCLike.inner_apply, map_one, mul_one]
  have h_eo0 : ∀ i j : Fin n, entryOp (G := G) i j 0 = 0 := fun _ _ ↦ by simp [entryOp]
  have h_eo1 : ∀ i j : Fin n, entryOp (G := G) i j 1 = elemMatrixShift i j 1 := fun i j ↦ by
    rw [MonoidAlgebra.one_def, entryOp_single, one_smul]
  have hrep_add : ∀ M N : Matrix (Fin n) (Fin n) (MonoidAlgebra ℂ G),
      leftRegularMatRep (M + N) = leftRegularMatRep M + leftRegularMatRep N := fun M N ↦ by
    simp only [leftRegularMatRep, Matrix.add_apply, entryOp_add, Finset.sum_add_distrib]
  have hrep_smul : ∀ (c : ℂ) (M : Matrix (Fin n) (Fin n) (MonoidAlgebra ℂ G)),
      leftRegularMatRep (c • M) = c • leftRegularMatRep M := fun c M ↦ by
    simp only [leftRegularMatRep, Matrix.smul_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    let x : MonoidAlgebra ℂ G := M i j; change entryOp i j (c • x) = c • entryOp i j x
    rw [entryOp, entryOp, MonoidAlgebra.coeff_smul,
      Finsupp.sum_smul_index' (fun g ↦ zero_smul ℂ (elemMatrixShift i j g)), Finsupp.smul_sum]
    exact Finsupp.sum_congr fun g _ ↦ smul_assoc c (x.coeff g) (elemMatrixShift i j g)
  have hrep_one : leftRegularMatRep (1 : Matrix (Fin n) (Fin n) (MonoidAlgebra ℂ G)) = 1 := by
    ext ψ ⟨p, q⟩
    have h1 : ∀ i j : Fin n, entryOp (G := G) i j
        ((1 : Matrix (Fin n) (Fin n) (MonoidAlgebra ℂ G)) i j) =
        if i = j then elemMatrixShift i j 1 else 0 := fun i j ↦ by
      by_cases hij : i = j
      · subst hij; simp [h_eo1]
      · simp [hij, h_eo0]
    simp only [leftRegularMatRep, FunLike.coe_sum, lp.coeFn_sum, Finset.sum_apply,
      one_apply_eq_self]
    rw [Finset.sum_eq_single p (fun i _ hi ↦ Finset.sum_eq_zero fun j _ ↦ by
          rw [h1 i j]; split_ifs <;> simp [elemMatrixShift_apply, hi.symm])
        (fun h ↦ False.elim (h (Finset.mem_univ p))),
      Finset.sum_eq_single p (fun j _ hj ↦ by rw [h1 p j]; simp [hj.symm])
        (fun h ↦ False.elim (h (Finset.mem_univ p))), h1 p p]
    simp [elemMatrixShift_apply]
  have hrep_mul : ∀ M N : Matrix (Fin n) (Fin n) (MonoidAlgebra ℂ G),
      leftRegularMatRep (M * N) = leftRegularMatRep M * leftRegularMatRep N := fun M N ↦ by
    simp only [leftRegularMatRep, Matrix.mul_apply]; rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [Finset.sum_mul]
    have hrow : ∀ j : Fin n, entryOp i j (M i j) * (∑ k : Fin n, ∑ l : Fin n,
        entryOp k l (N k l)) = ∑ l : Fin n, entryOp i l (M i j * N j l) := fun j ↦ by
      rw [Finset.mul_sum, Finset.sum_eq_single j (fun k _ hk ↦ by
        rw [Finset.mul_sum]; exact Finset.sum_eq_zero fun l _ ↦ by simp [entryOp_mul, hk.symm])
        (fun hj ↦ False.elim (hj (Finset.mem_univ j))), Finset.mul_sum]
      exact Finset.sum_congr rfl fun l _ ↦ by simp [entryOp_mul]
    simp_rw [hrow, entryOp_sum]; exact Finset.sum_comm
  have hrep_star : ∀ M : Matrix (Fin n) (Fin n) (MonoidAlgebra ℂ G),
      star (leftRegularMatRep M) = leftRegularMatRep (M.transpose.map groupStar) := fun M ↦ by
    unfold leftRegularMatRep
    simp_rw [ContinuousLinearMap.star_eq_adjoint, map_sum,
      ← ContinuousLinearMap.star_eq_adjoint, star_entryOp]
    rw [Finset.sum_comm]
    rfl
  let S₀ : StarSubalgebra ℂ (L2Vec n G →L[ℂ] L2Vec n G) :=
    { carrier := Set.range (leftRegularMatRep (n := n) (G := G))
      zero_mem' := ⟨0, by simp [leftRegularMatRep, h_eo0]⟩
      add_mem' := by rintro _ _ ⟨M, rfl⟩ ⟨N, rfl⟩; exact ⟨M + N, hrep_add M N⟩
      one_mem' := ⟨1, hrep_one⟩
      mul_mem' := by rintro _ _ ⟨M, rfl⟩ ⟨N, rfl⟩; exact ⟨M * N, hrep_mul M N⟩
      algebraMap_mem' :=
        fun c ↦ ⟨c • 1, by rw [hrep_smul, hrep_one, Algebra.algebraMap_eq_smul_one]⟩
      star_mem' := by rintro _ ⟨M, rfl⟩; exact ⟨M.transpose.map groupStar, (hrep_star M).symm⟩ }
  let S := S₀.topologicalClosure
  let vecTr : (L2Vec n G →L[ℂ] L2Vec n G) →L[ℂ] ℂ :=
    ∑ i : Fin n, (innerSL ℂ (eBasis i 1)).comp (ContinuousLinearMap.apply ℂ _ (eBasis i 1))
  have hrep_coeff : ∀ (M : Matrix (Fin n) (Fin n) (MonoidAlgebra ℂ G)) (i j : Fin n) (g : G),
      leftRegularMatRep M (eBasis j 1) (i, g) = (M i j).coeff g := fun M i j g ↦ by
    simp only [leftRegularMatRep, FunLike.coe_sum, lp.coeFn_sum, Finset.sum_apply,
      eBasis, entryOp_apply_basis]
    rw [Finset.sum_eq_single i (fun i' _ hi ↦ Finset.sum_eq_zero fun j' _ ↦ by simp [hi.symm])
      (fun h ↦ False.elim (h (Finset.mem_univ i))),
      Finset.sum_eq_single j (fun j' _ hj ↦ by simp [hj])
        (fun h ↦ False.elim (h (Finset.mem_univ j)))]; simp
  have hvecTr_rep : ∀ M : Matrix (Fin n) (Fin n) (MonoidAlgebra ℂ G),
      vecTr (leftRegularMatRep M) = ∑ i : Fin n, kaplanskyTrace (M i i) := fun M ↦ by
    simp only [vecTr, FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.apply_apply, innerSL_apply_apply]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [heBasis_inner, hrep_coeff]; rfl
  have hvecTr_comm : ∀ x y : S, vecTr (x.1 * y.1) = vecTr (y.1 * x.1) := by
    have h0 : ∀ X ∈ S₀, ∀ Y ∈ S₀, vecTr (X * Y) = vecTr (Y * X) := by
      rintro _ ⟨M, rfl⟩ _ ⟨N, rfl⟩
      rw [← hrep_mul M N, ← hrep_mul N M, hvecTr_rep, hvecTr_rep, sum_kaplanskyTrace_mul_comm]
    have h1 : ∀ X ∈ S₀, ∀ Y ∈ S, vecTr (X * Y) = vecTr (Y * X) := fun X hX Y hY ↦
      closure_minimal (fun U hU ↦ h0 X hX U hU) (isClosed_eq (by fun_prop) (by fun_prop)) hY
    exact fun x y ↦ closure_minimal (fun U hU ↦ h1 U hU y.1 y.2)
      (isClosed_eq (by fun_prop) (by fun_prop)) x.2
  have hcomm_right : ∀ (x : S) (h : G), Commute x.1 (rightShiftOp h) := by
    have h0 : ∀ X ∈ S₀, ∀ h : G, Commute X (rightShiftOp h) := by
      rintro _ ⟨M, rfl⟩ h; exact Commute.sum_left _ _ _ fun i _ ↦
        Commute.sum_left _ _ _ fun j _ ↦ commute_entryOp_rightShiftOp i j (M i j) h
    intro x h; rw [commute_iff_eq]
    exact closure_minimal (fun U hU ↦ (h0 U hU h).eq) (isClosed_eq (by fun_prop) (by fun_prop)) x.2
  let P := 1 - B * A
  have hP2 : P * P = P := by
    calc (1 - B * A) * (1 - B * A) = 1 - B * A - B * A + B * (A * B) * A := by noncomm_ring
      _ = 1 - B * A := by rw [hAB]; noncomm_ring
  let e : S := ⟨leftRegularMatRep P, StarSubalgebra.le_topologicalClosure _ ⟨P, rfl⟩⟩
  have he_idem : IsIdempotentElem e := Subtype.ext (by
    change leftRegularMatRep P * leftRegularMatRep P = _; rw [← hrep_mul, hP2])
  obtain ⟨p, hp_proj, hpe, hep⟩ := kaplanskyOrthogonalize_closed_starSubalgebra S₀ e he_idem
  have htr_p : vecTr p.1 = 0 := by
    have he_tr : vecTr e.1 = 0 := by
      change vecTr (leftRegularMatRep P) = 0; rw [hvecTr_rep P]
      have hP_tr : ∑ i : Fin n, kaplanskyTrace (P i i) = ∑ i : Fin n, kaplanskyTrace
          ((1 : Matrix (Fin n) (Fin n) (MonoidAlgebra ℂ G)) i i) -
          ∑ i : Fin n, kaplanskyTrace ((B * A) i i) := by
        simp [P, kaplanskyTrace_apply, Finset.sum_sub_distrib]
      rw [hP_tr, sum_kaplanskyTrace_mul_comm B A, hAB, sub_self]
    exact (congrArg (fun z : S ↦ vecTr z.1) hep.symm).trans
      ((hvecTr_comm e p).trans ((congrArg (fun z : S ↦ vecTr z.1) hpe).trans he_tr))
  have hp_norm0 : ∀ i : Fin n, p.1 (eBasis i 1) = 0 := by
    have hp_star_mul : star p.1 * p.1 = p.1 := congrArg Subtype.val
      (show star p * p = p by rw [hp_proj.isSelfAdjoint.star_eq, hp_proj.isIdempotentElem.eq])
    have hnorm_sum : ∑ i : Fin n, ((‖p.1 (eBasis i 1)‖ : ℝ) : ℂ) ^ 2 = 0 :=
      calc ∑ i : Fin n, ((‖p.1 (eBasis i 1)‖ : ℝ) : ℂ) ^ 2 =
            ∑ i : Fin n, ⟪p.1 (eBasis i 1), p.1 (eBasis i 1)⟫_ℂ :=
            Finset.sum_congr rfl fun i _ ↦ by rw [inner_self_eq_norm_sq_to_K]; rfl
        _ = ∑ i : Fin n, ⟪eBasis i 1, (star p.1 * p.1) (eBasis i 1)⟫_ℂ :=
            Finset.sum_congr rfl fun i _ ↦ by
              rw [mul_apply_eq_comp, ContinuousLinearMap.star_eq_adjoint,
                ContinuousLinearMap.adjoint_inner_right]
        _ = vecTr p.1 := by
            rw [hp_star_mul]; simp only [vecTr, FunLike.coe_sum, Finset.sum_apply,
              ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply, innerSL_apply_apply]
        _ = 0 := htr_p
    have hre := congrArg Complex.re hnorm_sum
    simp only [Complex.re_sum, ← Complex.ofReal_pow, Complex.ofReal_re, Complex.zero_re] at hre
    intro i; exact norm_eq_zero.mp (sq_eq_zero_iff.mp
      ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hre i (Finset.mem_univ i)))
  have hp_basis0 : ∀ (i : Fin n) (g : G), p.1 (eBasis i g) = 0 := fun i g ↦ by
    have hshift : rightShiftOp (n := n) g⁻¹ (eBasis i 1) = eBasis i g := by
      ext ⟨k, x⟩; change rightShiftOp (n := n) g⁻¹ (eBasis i 1) (k, x) = eBasis i g (k, x)
      rw [rightShiftOp_apply]; dsimp only [eBasis]; rw [lp.single_apply, lp.single_apply]
      by_cases hkx : (k, x) = (i, g)
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hkx; simp
      · have hne : (k, x * g⁻¹) ≠ (i, 1) := fun h ↦ hkx <| by
          obtain ⟨rfl, hx⟩ := Prod.mk.inj h
          exact Prod.ext rfl (by simpa using (eq_mul_inv_iff_mul_eq.mp hx.symm).symm)
        simp [hkx, hne]
    rw [← hshift]
    have hcm := DFunLike.congr_fun (hcomm_right p g⁻¹).eq (eBasis i 1)
    change p.1 (rightShiftOp g⁻¹ (eBasis i 1)) = rightShiftOp g⁻¹ (p.1 (eBasis i 1)) at hcm
    rw [hcm, hp_norm0 i, map_zero]
  have hp0 : p = 0 := Subtype.ext (ContinuousLinearMap.ext fun ψ ↦ lp.ext (funext fun ⟨i, g⟩ ↦ by
    have hsa : IsSelfAdjoint p.1 := congrArg Subtype.val hp_proj.isSelfAdjoint.star_eq
    calc (p.1 ψ) (i, g) = ⟪eBasis i g, p.1 ψ⟫_ℂ := (heBasis_inner i g (p.1 ψ)).symm
      _ = ⟪p.1 (eBasis i g), ψ⟫_ℂ := by
          rw [← ContinuousLinearMap.adjoint_inner_left,
            ← ContinuousLinearMap.star_eq_adjoint, hsa.star_eq]
      _ = 0 := by rw [hp_basis0 i g, inner_zero_left]))
  have he0 : leftRegularMatRep P = 0 :=
    congrArg Subtype.val (show e = 0 by rw [← hpe, hp0, zero_mul])
  have hP0 : P = 0 := by
    ext i j g; simpa [hrep_coeff] using congrArg
      (fun T : L2Vec n G →L[ℂ] L2Vec n G ↦ T (eBasis j 1) (i, g)) he0
  exact (sub_eq_zero.mp hP0).symm

theorem group_complexGroupAlgebra_rankCondition_and_ibn (G : Type u) [Group G] :
    RankCondition (MonoidAlgebra ℂ G) ∧ InvariantBasisNumber (MonoidAlgebra ℂ G) := by
  have : IsStablyFiniteRing (MonoidAlgebra ℂ G) := group_complexGroupAlgebra_isStablyFiniteRing G
  exact ⟨inferInstance, inferInstance⟩

/-- `SL₂(ℤ)` is residually finite, proved directly via reduction modulo `m ≥ 2`. -/
theorem isResiduallyFiniteGroup_specialLinearGroup_int :
    IsResiduallyFiniteGroup (Matrix.SpecialLinearGroup (Fin 2) ℤ) := by
  rw [isResiduallyFiniteGroup_iff]
  refine Group.residuallyFinite_of_forall_exists_finite_monoidHom fun A hA ↦ ?_
  let m : ℕ := 2 + ∑ i : Fin 2, ∑ j : Fin 2,
    (A.1 i j - (1 : Matrix (Fin 2) (Fin 2) ℤ) i j).natAbs
  have : NeZero m := ⟨by omega⟩
  refine ⟨Matrix.SpecialLinearGroup (Fin 2) (ZMod m), inferInstance, inferInstance,
    Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod m)), fun heq ↦ ?_⟩
  apply hA; ext i j; by_contra hij
  let d : ℤ := A.1 i j - (1 : Matrix (Fin 2) (Fin 2) ℤ) i j
  have hd_lt : d.natAbs < m := by
    have h1 := Finset.single_le_sum (f := fun j' ↦ (A.1 i j' -
      (1 : Matrix (Fin 2) (Fin 2) ℤ) i j').natAbs) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
    have h2 := Finset.single_le_sum (f := fun i' ↦ ∑ j' : Fin 2, (A.1 i' j' -
      (1 : Matrix (Fin 2) (Fin 2) ℤ) i' j').natAbs) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
    omega
  have hndvd : ¬ (m : ℤ) ∣ d := fun hdvd ↦ by
    have hle := Int.le_of_dvd
      (Int.natCast_pos.mpr (Int.natAbs_pos.mpr (sub_ne_zero.mpr hij : d ≠ 0)))
      (Int.dvd_natAbs.mpr hdvd); omega
  apply fun hz ↦ hndvd ((ZMod.intCast_zmod_eq_zero_iff_dvd d m).mp hz)
  simpa [d, Matrix.one_apply, sub_eq_zero] using
    congrArg (fun M : Matrix.SpecialLinearGroup (Fin 2) (ZMod m) ↦ M.1 i j) heq

-- Concrete witnesses: `ℂ[S₃]`, `ℂ[ℤ]`, `ℂ[ℤ × ℤ]`, and `ℂ[SL₂(ℤ)]`.
example :
    (IsStablyFiniteRing (MonoidAlgebra ℂ (Equiv.Perm (Fin 3))) ∧
      RankCondition (MonoidAlgebra ℂ (Equiv.Perm (Fin 3))) ∧
      InvariantBasisNumber (MonoidAlgebra ℂ (Equiv.Perm (Fin 3)))) ∧
    (IsStablyFiniteRing (MonoidAlgebra ℂ (Multiplicative ℤ)) ∧
      RankCondition (MonoidAlgebra ℂ (Multiplicative ℤ)) ∧
      InvariantBasisNumber (MonoidAlgebra ℂ (Multiplicative ℤ))) ∧
    (IsStablyFiniteRing (MonoidAlgebra ℂ (Multiplicative (ℤ × ℤ))) ∧
      RankCondition (MonoidAlgebra ℂ (Multiplicative (ℤ × ℤ))) ∧
      InvariantBasisNumber (MonoidAlgebra ℂ (Multiplicative (ℤ × ℤ)))) ∧
    (IsStablyFiniteRing (MonoidAlgebra ℂ (Matrix.SpecialLinearGroup (Fin 2) ℤ)) ∧
      RankCondition (MonoidAlgebra ℂ (Matrix.SpecialLinearGroup (Fin 2) ℤ)) ∧
      InvariantBasisNumber (MonoidAlgebra ℂ (Matrix.SpecialLinearGroup (Fin 2) ℤ))) := by
  have hS3 := finiteGroup_complexGroupAlgebra_isStablyFiniteRing (Equiv.Perm (Fin 3))
  have hSL := residuallyFiniteGroup_complexGroupAlgebra_isStablyFiniteRing _
    isResiduallyFiniteGroup_specialLinearGroup_int
  exact ⟨⟨hS3, inferInstance, inferInstance⟩, ⟨group_complexGroupAlgebra_isStablyFiniteRing _,
    inferInstance, inferInstance⟩, ⟨group_complexGroupAlgebra_isStablyFiniteRing _,
    inferInstance, inferInstance⟩, ⟨hSL, inferInstance, inferInstance⟩⟩

end KaplanskyGroupAlgebras

end PaperLib.LinearAlgebra.RankHierarchy
