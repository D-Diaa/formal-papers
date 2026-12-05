module

public import Mathlib.GroupTheory.FreeGroup.Basic
public import TauCeti.GroupTheory.LocallyFinite
public import TauCeti.GroupTheory.SpecificGroups.Heisenberg.Basic

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Group.Commutator
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Finiteness
import Mathlib.GroupTheory.Nilpotent
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.GroupTheory.Torsion
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group
import Mathlib.Tactic.Ring

/-!
# Burnside Groups of Bounded Exponent: Levi--van der Waerden and Sanov

This module formalizes the bounded-exponent predicate, free Burnside groups $B(m, n)$, and the
classical positive solutions to the Burnside problem for exponents $3$ and $4$ under standard Lean
axioms directly on Mathlib's quotient presentation (note that
`PaperLib.GroupTheory.AsymptoticRigidity.Defs` cannot be imported here because its transitive
dependency `PaperLib.GroupTheory.ArithmeticLattice.Arithmetic` currently fails to build under
Lean `v4.36.0`, matching `BurnsideSmallExp.lean`).

## Main declarations

* `GroupTheory.BrieskornSanovSpecker.HasExponentDividing`: $1 \le n$ and $g^n = 1$ for all $g$.
* `GroupTheory.BrieskornSanovSpecker.FreeBurnsideGroup`: $B(m, n) = F_m / \langle\!\langle w^n
  \rangle\!\rangle$.
* `GroupTheory.BrieskornSanovSpecker.leviVanDerWaerden_burnsideThree_card`: Levi--van der Waerden
  theorem for exponent $3$.
* `GroupTheory.BrieskornSanovSpecker.sanov_burnsideExponentFour_locallyFinite`: Sanov's theorem
  for exponent $4$.
-/

public section

namespace GroupTheory.BrieskornSanovSpecker

open scoped commutatorElement

/-! ### 0. Bounded-Exponent Predicate and Free Burnside Groups -/

/-- A group $G$ has exponent dividing $n$ if $1 \le n$ and $g^n = 1$ for every $g \in G$. -/
def HasExponentDividing (G : Type*) [Group G] (n : ℕ) : Prop := 1 ≤ n ∧ ∀ g : G, g ^ n = 1

/-- Definitional equation for `HasExponentDividing`. -/
theorem hasExponentDividing_def (G : Type*) [Group G] :
    HasExponentDividing G = fun n ↦ 1 ≤ n ∧ ∀ g : G, g ^ n = 1 := by
  funext n; rw [HasExponentDividing]

/-- Equivalence characterizing `HasExponentDividing G n`. -/
@[simp, grind =] theorem hasExponentDividing_iff (G : Type*) [Group G] (n : ℕ) :
    HasExponentDividing G n ↔ 1 ≤ n ∧ ∀ g : G, g ^ n = 1 := by rw [HasExponentDividing]

namespace HasExponentDividing
variable {G H : Type*} [Group G] [Group H] {n : ℕ}

/-- A bounded exponent $n$ is strictly positive. -/
theorem pos (hG : HasExponentDividing G n) : 0 < n := ((hasExponentDividing_iff G n).mp hG).1

/-- Every element $g \in G$ satisfies $g^n = 1$. -/
theorem pow_eq_one (hG : HasExponentDividing G n) (g : G) : g ^ n = 1 :=
  ((hasExponentDividing_iff G n).mp hG).2 g

/-- In a group of exponent dividing $n$, $g^{-1} = g^{n - 1}$. -/
theorem inv_eq_pow_sub_one (hG : HasExponentDividing G n) (g : G) : g⁻¹ = g ^ (n - 1) :=
  inv_eq_of_mul_eq_one_right <| by rw [← pow_succ', Nat.sub_add_cancel hG.pos, hG.pow_eq_one g]

/-- Subgroups inherit bounded exponent. -/
theorem subgroup (hG : HasExponentDividing G n) (K : Subgroup G) : HasExponentDividing K n :=
  ⟨hG.pos, fun x ↦ Subtype.ext (by simp [hG.pow_eq_one (x : G)])⟩

/-- Surjective homomorphisms preserve bounded exponent. -/
theorem of_surjective (hG : HasExponentDividing G n) {φ : G →* H}
    (hφ : Function.Surjective φ) : HasExponentDividing H n :=
  ⟨hG.pos, fun y ↦ let ⟨x, hx⟩ := hφ y; hx ▸ by rw [← map_pow, hG.pow_eq_one x, map_one]⟩

/-- Injective homomorphisms pull back bounded exponent. -/
theorem of_injective (hH : HasExponentDividing H n) {φ : G →* H}
    (hφ : Function.Injective φ) : HasExponentDividing G n :=
  ⟨hH.pos, fun x ↦ hφ (by rw [map_pow, hH.pow_eq_one (φ x), map_one])⟩

/-- Any multiple of a bounding exponent is also a bounding exponent. -/
theorem of_dvd {m : ℕ} (hG : HasExponentDividing G m) (hmn : m ∣ n) (hn : 1 ≤ n) :
    HasExponentDividing G n :=
  let ⟨_, hk⟩ := hmn; ⟨hn, fun g ↦ by rw [hk, pow_mul, hG.pow_eq_one g, one_pow]⟩

/-- Bounded-exponent groups are torsion groups. -/
theorem isMulTorsion (hG : HasExponentDividing G n) : IsMulTorsion G :=
  fun g ↦ isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hG.pos, hG.pow_eq_one g⟩

end HasExponentDividing

/-- The $m$-generator free Burnside group $B(m, n) = F_m / \langle\!\langle w^n \mid w \in F_m
\rangle\!\rangle$ of exponent dividing $n$. -/
@[expose] def FreeBurnsideGroup (m n : ℕ) : Type :=
  FreeGroup (Fin m) ⧸ Subgroup.normalClosure {w ^ n | w : FreeGroup (Fin m)}

/-- Definitional equation for `FreeBurnsideGroup`. -/
theorem freeBurnsideGroup_def (m n : ℕ) : FreeBurnsideGroup m n =
    (FreeGroup (Fin m) ⧸ Subgroup.normalClosure {w ^ n | w : FreeGroup (Fin m)}) := rfl

namespace FreeBurnsideGroup

/-- Group structure on `FreeBurnsideGroup m n`. -/
instance instGroup (m n : ℕ) : Group (FreeBurnsideGroup m n) := QuotientGroup.Quotient.group _

/-- Quotient homomorphism $F_m \twoheadrightarrow B(m, n)$. -/
def mk (m n : ℕ) : FreeGroup (Fin m) →* FreeBurnsideGroup m n :=
  QuotientGroup.mk' (Subgroup.normalClosure {w ^ n | w : FreeGroup (Fin m)})

/-- Definitional equation for `FreeBurnsideGroup.mk`. -/
theorem mk_def (m n : ℕ) :
    (mk m n : FreeGroup (Fin m) → FreeBurnsideGroup m n) = QuotientGroup.mk := by rw [mk]; rfl

/-- Surjectivity of `FreeBurnsideGroup.mk`. -/
theorem mk_surjective (m n : ℕ) : Function.Surjective (mk m n) := QuotientGroup.mk_surjective

/-- Canonical generator $i \in \mathrm{Fin}\,m \mapsto \overline{x_i} \in B(m, n)$. -/
def of {m n : ℕ} (i : Fin m) : FreeBurnsideGroup m n := mk m n (FreeGroup.of i)

/-- Definitional equation for `FreeBurnsideGroup.of`. -/
theorem of_def {m n : ℕ} (i : Fin m) :
    (of i : FreeBurnsideGroup m n) = mk m n (FreeGroup.of i) := by rw [of]

/-- Every element of $B(m, n)$ satisfies $g^n = 1$. -/
@[simp, grind =] theorem pow_eq_one {m n : ℕ} (g : FreeBurnsideGroup m n) : g ^ n = 1 := by
  obtain ⟨w, rfl⟩ := mk_surjective m n g; rw [← map_pow, mk_def]
  exact (QuotientGroup.eq_one_iff _).mpr (Subgroup.subset_normalClosure ⟨w, rfl⟩)

/-- For $1 \le n$, $B(m, n)$ has exponent dividing $n$. -/
theorem hasExponentDividing (m n : ℕ) (hn : 1 ≤ n) :
    HasExponentDividing (FreeBurnsideGroup m n) n := ⟨hn, pow_eq_one⟩

/-- Universal property of $B(m, n)$: any $f : \mathrm{Fin}\,m \to G$ into a group with $g^n = 1$
extends uniquely to a homomorphism $B(m, n) \to^* G$. -/
def lift {m n : ℕ} {G : Type*} [Group G] (f : Fin m → G) (hG : ∀ g : G, g ^ n = 1) :
    FreeBurnsideGroup m n →* G :=
  QuotientGroup.lift _ (FreeGroup.lift f) <| by
    have hle : Subgroup.normalClosure {w ^ n | w : FreeGroup (Fin m)} ≤ (FreeGroup.lift f).ker :=
      Subgroup.normalClosure_le_normal <| by rintro _ ⟨w, rfl⟩; simp [MonoidHom.mem_ker, map_pow,
        hG]
    exact fun _ hx ↦ hle hx

/-- Evaluation of `FreeBurnsideGroup.lift` on quotiented free-group words. -/
@[simp, grind =] theorem lift_mk {m n : ℕ} {G : Type*} [Group G] (f : Fin m → G)
    (hG : ∀ g : G, g ^ n = 1) (w : FreeGroup (Fin m)) :
    lift f hG (mk m n w) = FreeGroup.lift f w := by rw [lift, mk]; rfl

/-- Evaluation of `FreeBurnsideGroup.lift` on the canonical generators `FreeBurnsideGroup.of`. -/
@[simp, grind =] theorem lift_of {m n : ℕ} {G : Type*} [Group G] (f : Fin m → G)
    (hG : ∀ g : G, g ^ n = 1) (i : Fin m) : lift f hG (of i) = f i := by
  rw [of_def, lift_mk, FreeGroup.lift_apply_of]

/-- Two homomorphisms out of $B(m, n)$ agree iff they agree on all generators `of i`. -/
theorem hom_ext {m n : ℕ} {G : Type*} [Group G] {φ ψ : FreeBurnsideGroup m n →* G}
    (h : ∀ i : Fin m, φ (of i) = ψ (of i)) : φ = ψ := by
  ext g; obtain ⟨w, rfl⟩ := mk_surjective m n g
  induction w using FreeGroup.induction_on with
  | one => simp | of i => exact h i | inv_of i ih => simp [map_inv, ih]
  | mul x y ihx ihy => simp [map_mul, ihx, ihy]

/-- The canonical generators `FreeBurnsideGroup.of` generate $B(m, n)$. -/
theorem closure_range_of (m n : ℕ) :
    Subgroup.closure (Set.range (of : Fin m → FreeBurnsideGroup m n)) = ⊤ := by
  rw [eq_top_iff]; rintro g -; obtain ⟨w, rfl⟩ := mk_surjective m n g
  induction w using FreeGroup.induction_on with
  | one => exact Subgroup.one_mem _ | of i => exact Subgroup.subset_closure ⟨i, rfl⟩
  | inv_of i ih => rw [map_inv]; exact Subgroup.inv_mem _ ih
  | mul x y ihx ihy => rw [map_mul]; exact Subgroup.mul_mem _ ihx ihy

/-- $B(m, n)$ is finitely generated. -/
instance instFG (m n : ℕ) : Group.FG (FreeBurnsideGroup m n) :=
  Group.fg_iff.mpr ⟨Set.range of, closure_range_of m n, Set.finite_range _⟩

end FreeBurnsideGroup

/-! ### 1. Levi--van der Waerden Theorem for Exponent $3$ -/

section LeviVanDerWaerden
section CommutatorIdentities
variable {G : Type*} [Group G]

private lemma sq_eq_inv_of_pow_three (h3 : ∀ x : G, x ^ 3 = 1) (x : G) : x * x = x⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← sq, ← pow_succ, h3 x])

private lemma mul_sandwich_of_pow_three (h3 : ∀ x : G, x ^ 3 = 1) (a b : G) :
    a * b * a = b⁻¹ * a⁻¹ * b⁻¹ := by
  have hab := sq_eq_inv_of_pow_three h3 (a * b); rw [mul_inv_rev] at hab
  calc a * b * a = (a * b * (a * b)) * b⁻¹ := by group
    _ = b⁻¹ * a⁻¹ * b⁻¹ := by rw [hab]

/-- In a group of exponent dividing $3$, every element commutes with all its conjugates. -/
theorem commute_conj_of_pow_three (h3 : ∀ x : G, x ^ 3 = 1) (x y : G) :
    Commute x (y * x * y⁻¹) := by
  have hy2 : y⁻¹ * y⁻¹ = y := by simpa only [inv_inv] using sq_eq_inv_of_pow_three h3 y⁻¹
  have hxy := mul_sandwich_of_pow_three h3 x y⁻¹; rw [inv_inv] at hxy
  change x * (y * x * y⁻¹) = (y * x * y⁻¹) * x
  calc x * (y * x * y⁻¹) = (x * y * x) * y⁻¹ := by group
    _ = y⁻¹ * x⁻¹ * (y⁻¹ * y⁻¹) := by rw [mul_sandwich_of_pow_three h3 x y]; group
    _ = (y * y) * x⁻¹ * y := by rw [hy2, sq_eq_inv_of_pow_three h3 y]
    _ = y * (x * y⁻¹ * x) := by rw [hxy]; group
    _ = (y * x * y⁻¹) * x := by group

/-- In a group of exponent dividing $3$, $[x, [x, y]] = 1$. -/
theorem commutator_self_commutator_eq_one_of_pow_three (h3 : ∀ x : G, x ^ 3 = 1) (x y : G) :
    ⁅x, ⁅x, y⁆⁆ = 1 := by
  have hc : Commute x (y * x⁻¹ * y⁻¹) := by
    have h := (commute_conj_of_pow_three h3 x y).inv_right
    rwa [show (y * x * y⁻¹)⁻¹ = y * x⁻¹ * y⁻¹ by group] at h
  rw [commutatorElement_eq_one_iff_commute,
    show ⁅x, y⁆ = x * (y * x⁻¹ * y⁻¹) by rw [commutatorElement_def]; group]
  exact (Commute.refl x).mul_right hc

/-- In a group of exponent dividing $3$, $[[x, y], y] = 1$. -/
theorem commutator_commutator_right_eq_one_of_pow_three (h3 : ∀ x : G, x ^ 3 = 1) (x y : G) :
    ⁅⁅x, y⁆, y⁆ = 1 := by
  rw [commutatorElement_eq_one_iff_commute, ← commutatorElement_inv y x]
  exact (commutatorElement_eq_one_iff_commute.mp
    (commutator_self_commutator_eq_one_of_pow_three h3 y x)).symm.inv_left

private lemma commute_comm_left (h2 : ∀ x y : G, ⁅x, ⁅x, y⁆⁆ = 1) (x y : G) :
    Commute x ⁅x, y⁆ := commutatorElement_eq_one_iff_commute.mp (h2 x y)

private lemma commute_comm_right (h2 : ∀ x y : G, ⁅x, ⁅x, y⁆⁆ = 1) (x y : G) :
    Commute ⁅x, y⁆ y := commutatorElement_inv y x ▸ (commute_comm_left h2 y x).symm.inv_left

private lemma comm_inv_right (h2 : ∀ x y : G, ⁅x, ⁅x, y⁆⁆ = 1) (x y : G) :
    ⁅x, y⁻¹⁆ = ⁅x, y⁆⁻¹ := by
  have hy : y⁻¹ * ⁅x, y⁆ * y = ⁅x, y⁆ := by rw [mul_assoc, (commute_comm_right h2 x y).eq]; group
  have hid : ⁅x, y⁆ * (y * ⁅x, y⁻¹⁆ * y⁻¹) = 1 := by simp only [commutatorElement_def]; group
  exact eq_inv_of_mul_eq_one_right <| by
    calc ⁅x, y⁆ * ⁅x, y⁻¹⁆ = y⁻¹ * (⁅x, y⁆ * (y * ⁅x, y⁻¹⁆ * y⁻¹)) * y := by
          conv_lhs => rw [← hy]
          group
      _ = 1 := by rw [hid]; group

private lemma comm_inv_left (h2 : ∀ x y : G, ⁅x, ⁅x, y⁆⁆ = 1) (x y : G) :
    ⁅x⁻¹, y⁆ = ⁅x, y⁆⁻¹ := by
  rw [← commutatorElement_inv y x⁻¹, comm_inv_right h2 y x, inv_inv, commutatorElement_inv]

private lemma commute_nested_left (h2 : ∀ x y : G, ⁅x, ⁅x, y⁆⁆ = 1) (x y z : G) :
    Commute x ⁅y, ⁅x, z⁆⁆ := by
  have hxyz := commute_comm_left h2 x (y * z)
  have hxy := commute_comm_left h2 x y; have hxz := commute_comm_left h2 x z
  rw [show ⁅x, y * z⁆ = ⁅x, y⁆ * (y * ⁅x, z⁆ * y⁻¹) by simp only [commutatorElement_def]; group]
    at hxyz
  have hconj : Commute x (y * ⁅x, z⁆ * y⁻¹) := by
    change x * (y * ⁅x, z⁆ * y⁻¹) = (y * ⁅x, z⁆ * y⁻¹) * x
    calc x * (y * ⁅x, z⁆ * y⁻¹) = ⁅x, y⁆⁻¹ * (⁅x, y⁆ * x * (y * ⁅x, z⁆ * y⁻¹)) := by group
      _ = ⁅x, y⁆⁻¹ * (x * (⁅x, y⁆ * (y * ⁅x, z⁆ * y⁻¹))) := by rw [← hxy.eq]; group
      _ = (y * ⁅x, z⁆ * y⁻¹) * x := by rw [hxyz.eq]; group
  rw [show y * ⁅x, z⁆ * y⁻¹ = ⁅y, ⁅x, z⁆⁆ * ⁅x, z⁆ by rw [commutatorElement_def]; group] at hconj
  change x * ⁅y, ⁅x, z⁆⁆ = ⁅y, ⁅x, z⁆⁆ * x
  calc x * ⁅y, ⁅x, z⁆⁆ = (x * (⁅y, ⁅x, z⁆⁆ * ⁅x, z⁆)) * ⁅x, z⁆⁻¹ := by group
    _ = (⁅y, ⁅x, z⁆⁆ * (⁅x, z⁆ * x)) * ⁅x, z⁆⁻¹ := by rw [hconj.eq]; group
    _ = ⁅y, ⁅x, z⁆⁆ * (x * ⁅x, z⁆) * ⁅x, z⁆⁻¹ := by rw [← hxz.eq]
    _ = ⁅y, ⁅x, z⁆⁆ * x := by group

private lemma commute_triple_all (h2 : ∀ x y : G, ⁅x, ⁅x, y⁆⁆ = 1) (a b c : G) :
    Commute a ⁅⁅a, b⁆, c⁆ ∧ Commute b ⁅⁅a, b⁆, c⁆ ∧ Commute c ⁅⁅a, b⁆, c⁆ := by
  refine ⟨?_, ?_, (commute_comm_right h2 ⁅a, b⁆ c).symm⟩
  · have h := commute_nested_left h2 a c b⁻¹
    rwa [comm_inv_right h2 a b, comm_inv_right h2 c ⁅a, b⁆, commutatorElement_inv] at h
  · have h := commute_nested_left h2 b c a⁻¹
    rw [comm_inv_right h2 b a, commutatorElement_inv, ← commutatorElement_inv] at h
    exact Commute.inv_right_iff.mp h

private lemma comm_rotate_two_engel (h2 : ∀ x y : G, ⁅x, ⁅x, y⁆⁆ = 1) (a b c : G) :
    ⁅⁅a, b⁆, c⁆ = ⁅⁅b, c⁆, a⁆ := by
  let u := ⁅c, b⁆; let v := ⁅a, b⁆; let X := ⁅v, c⁆; let Y := ⁅⁅b, c⁆, a⁆
  have hYu : Y = ⁅a, u⁆ := by
    dsimp [Y, u]; rw [← commutatorElement_inv b c, comm_inv_right h2 a ⁅b, c⁆,
      commutatorElement_inv]
  have ⟨_, hYc, hYa⟩ := commute_triple_all h2 b c a
  have hXa := (commute_triple_all h2 a b c).1; have hXv := commute_comm_left h2 v c
  have huY : Commute u Y := by rw [hYu]; exact (commute_comm_right h2 a u).symm
  have hcu := commute_comm_left h2 c b; have hav := commute_comm_left h2 a b
  have hac_comm : Commute (a * c) (Y * u * v) := by
    rw [show Y * u * v = ⁅a * c, b⁆ by
      rw [hYu]; dsimp [u, v]; simp only [commutatorElement_def]; group]
    exact commute_comm_left h2 (a * c) b
  have h1 : a * c * u * v = u * v * a * c := mul_left_cancel (a := Y) <| by
    calc Y * (a * c * u * v) = (Y * (a * c)) * u * v := by group
      _ = (a * c * Y) * u * v := by rw [← (hYa.mul_left hYc).eq]
      _ = (a * c) * (Y * u * v) := by group
      _ = (Y * u * v) * (a * c) := hac_comm.eq
      _ = Y * (u * v * a * c) := by group
  have hcv : c * v = v * X⁻¹ * c := by
    dsimp [X]; rw [hXv.inv_right.eq, commutatorElement_def]; group
  have hau : a * u = Y * u * a := by rw [hYu, commutatorElement_def]; group
  have h2' : Y * u * a * v * X⁻¹ * c = u * a * v * c := by
    calc Y * u * a * v * X⁻¹ * c = (a * u) * (v * X⁻¹ * c) := by rw [hau]; group
      _ = a * (u * c) * v := by rw [← hcv]; group
      _ = a * (c * u) * v := by rw [hcu.eq]
      _ = u * v * a * c := by rw [← mul_assoc a c u, h1]
      _ = u * (v * a) * c := by group
      _ = u * a * v * c := by dsimp [v]; rw [← hav.eq]; group
  have h5 : Y * u * X⁻¹ = u := mul_right_cancel (b := a * v) <| by
    calc Y * u * X⁻¹ * (a * v) = Y * u * (X⁻¹ * (a * v)) := by group
      _ = Y * u * ((a * v) * X⁻¹) := by rw [(hXa.mul_left hXv).inv_right.eq]
      _ = Y * u * a * v * X⁻¹ := by group
      _ = u * a * v := mul_right_cancel h2'
      _ = u * (a * v) := by group
  have h7 : Y * X⁻¹ = 1 := mul_left_cancel (a := u) <| by
    calc u * (Y * X⁻¹) = (u * Y) * X⁻¹ := by group
      _ = Y * u * X⁻¹ := by rw [← huY.eq]
      _ = u * 1 := by rw [h5, mul_one]
  exact (eq_of_mul_inv_eq_one h7).symm

/-- Cyclic invariance of triple commutators in exponent $3$: $[[a, b], c] = [[b, c], a]$. -/
theorem commutator_commutator_rotate_of_pow_three (h3 : ∀ x : G, x ^ 3 = 1) (a b c : G) :
    ⁅⁅a, b⁆, c⁆ = ⁅⁅b, c⁆, a⁆ :=
  comm_rotate_two_engel (commutator_self_commutator_eq_one_of_pow_three h3) a b c

/-- Every triple commutator $[[a, b], c]$ lies in the center of a group of exponent $3$. -/
theorem commutator_commutator_mem_center_of_pow_three (h3 : ∀ x : G, x ^ 3 = 1) (a b c : G) :
    ⁅⁅a, b⁆, c⁆ ∈ Subgroup.center G := by
  have h2 := commutator_self_commutator_eq_one_of_pow_three h3
  let q : G → G → G → G → G := fun x y z w ↦ ⁅⁅⁅x, y⁆, z⁆, w⁆
  have hswap34 : ∀ x y z w, q x y w z = (q x y z w)⁻¹ := fun x y z w ↦ by
    dsimp [q]; rw [comm_rotate_two_engel h2 ⁅x, y⁆ w z, ← commutatorElement_inv z w,
      comm_inv_left h2 ⁅z, w⁆ ⁅x, y⁆, ← comm_rotate_two_engel h2 ⁅x, y⁆ z w]
  have hrot4 : ∀ x y z w, q x y z w = q y z w x := fun x y z w ↦ by
    dsimp [q]; rw [comm_rotate_two_engel h2 ⁅x, y⁆ z w, ← commutatorElement_inv,
      comm_rotate_two_engel h2 x y ⁅z, w⁆, ← commutatorElement_inv ⁅z, w⁆ y,
      comm_rotate_two_engel h2 y z w, comm_inv_left h2 ⁅⁅z, w⁆, y⁆ x, inv_inv]
  rw [Subgroup.mem_center_iff]; intro d
  have hqinv : q a b c d = (q a b c d)⁻¹ := by
    calc q a b c d = q b c a d := by dsimp [q]; rw [comm_rotate_two_engel h2 a b c]
      _ = (q a b c d)⁻¹ := (hswap34 b c d a).trans (by rw [← hrot4 a b c d])
  have h2' : q a b c d ^ 2 = 1 := by
    calc q a b c d ^ 2 = q a b c d * (q a b c d)⁻¹ := by rw [sq]; conv_lhs => rhs; rw [hqinv]
      _ = 1 := mul_inv_cancel _
  have hq : q a b c d = 1 := by
    calc q a b c d = q a b c d ^ 3 * (q a b c d ^ 2)⁻¹ := by group
      _ = 1 := by rw [h3 _, h2']; group
  exact (commutatorElement_eq_one_iff_commute.mp hq).eq.symm

/-- In a group of exponent dividing $3$, $\gamma_3(G) = \{1\}$. -/
theorem lowerCentralSeries_three_eq_bot_of_pow_three (h3 : ∀ x : G, x ^ 3 = 1) :
    (⊤ : Subgroup G).lowerCentralSeries 3 = ⊥ := by
  have h1 : (⊤ : Subgroup G).lowerCentralSeries 1 ≤ Subgroup.upperCentralSeries G 2 := by
    rw [Subgroup.lowerCentralSeries_succ, Subgroup.lowerCentralSeries_zero, Subgroup.commutator_le]
    intro a _ b _; rw [Subgroup.mem_upperCentralSeries_succ_iff, Subgroup.upperCentralSeries_one]
    exact fun c ↦ commutator_commutator_mem_center_of_pow_three h3 a b c
  have h2 : (⊤ : Subgroup G).lowerCentralSeries 2 ≤ Subgroup.upperCentralSeries G 1 := by
    rw [Subgroup.lowerCentralSeries_succ]
    exact (Subgroup.commutator_mono_left h1).trans
      (Subgroup.commutator_upperCentralSeries_top_le G 1)
  refine le_bot_iff.mp ?_; rw [Subgroup.lowerCentralSeries_succ]
  exact (Subgroup.commutator_mono_left h2).trans <| by
    simpa [Subgroup.upperCentralSeries_zero] using Subgroup.commutator_upperCentralSeries_top_le G 0

/-- Every group of exponent dividing $3$ is nilpotent. -/
theorem isNilpotent_of_pow_three (h3 : ∀ x : G, x ^ 3 = 1) : Group.IsNilpotent G :=
  Subgroup.nilpotent_iff_lowerCentralSeries.mpr ⟨3, lowerCentralSeries_three_eq_bot_of_pow_three h3⟩

/-- Every group of exponent dividing $3$ has nilpotency class at most $3$. -/
theorem nilpotencyClass_le_three_of_pow_three (h3 : ∀ x : G, x ^ 3 = 1) :
    Group.nilpotencyClass G ≤ 3 :=
  let _ := isNilpotent_of_pow_three h3
  Subgroup.lowerCentralSeries_eq_bot_iff_nilpotencyClass_le.mp
    (lowerCentralSeries_three_eq_bot_of_pow_three h3)

end CommutatorIdentities

section IndexCombinatorics
private abbrev LeviPair (m : ℕ) := {p : Fin m × Fin m // p.1 < p.2}

private abbrev LeviTriple (m : ℕ) := {t : Fin m × Fin m × Fin m // t.1 < t.2.1 ∧ t.2.1 < t.2.2}

private def idxPairEquiv (m : ℕ) : LeviPair (m + 1) ≃ Fin m ⊕ LeviPair m where
  toFun p := if h : p.1.2 = Fin.last m then
    Sum.inl ⟨p.1.1.val, Nat.lt_of_lt_of_eq p.2 (congrArg Fin.val h)⟩
  else Sum.inr ⟨(⟨p.1.1.val, lt_trans p.2 (Fin.val_lt_last h)⟩,
    ⟨p.1.2.val, Fin.val_lt_last h⟩), p.2⟩
  invFun s := match s with
    | Sum.inl i => ⟨(i.castSucc, Fin.last m), i.isLt⟩
    | Sum.inr p => ⟨(p.1.1.castSucc, p.1.2.castSucc), p.2⟩
  left_inv p := by rcases p with ⟨⟨i, j⟩, _⟩; by_cases hj : j = Fin.last m <;> simp [hj]
  right_inv s := by rcases s with i | ⟨⟨i, j⟩, _⟩ <;> simp [(Fin.castSucc_lt_last _).ne]

private lemma card_lt_pair (m : ℕ) : Fintype.card (LeviPair m) = Nat.choose m 2 := by
  induction m with | zero => simp | succ m ih =>
    rw [Fintype.card_congr (idxPairEquiv m), Fintype.card_sum, Fintype.card_fin, ih,
      Nat.choose_succ_succ m 1, Nat.choose_one_right]

private def idxTripleEquiv (m : ℕ) : LeviTriple (m + 1) ≃ LeviPair m ⊕ LeviTriple m where
  toFun t := if h : t.1.2.2 = Fin.last m then
    Sum.inl ⟨(⟨t.1.1.val, Nat.lt_of_lt_of_eq (lt_trans t.2.1 t.2.2) (congrArg Fin.val h)⟩,
      ⟨t.1.2.1.val, Nat.lt_of_lt_of_eq t.2.2 (congrArg Fin.val h)⟩), t.2.1⟩
  else Sum.inr ⟨(⟨t.1.1.val, lt_trans (lt_trans t.2.1 t.2.2) (Fin.val_lt_last h)⟩,
    ⟨t.1.2.1.val, lt_trans t.2.2 (Fin.val_lt_last h)⟩, ⟨t.1.2.2.val, Fin.val_lt_last h⟩), t.2⟩
  invFun s := match s with
    | Sum.inl p => ⟨(p.1.1.castSucc, p.1.2.castSucc, Fin.last m), ⟨p.2, p.1.2.isLt⟩⟩
    | Sum.inr t => ⟨(t.1.1.castSucc, t.1.2.1.castSucc, t.1.2.2.castSucc), t.2⟩
  left_inv t := by rcases t with ⟨⟨i, j, k⟩, _⟩; by_cases hk : k = Fin.last m <;> simp [hk]
  right_inv s := by
    rcases s with ⟨⟨i, j⟩, _⟩ | ⟨⟨i, j, k⟩, _⟩ <;> simp [(Fin.castSucc_lt_last _).ne]

private lemma card_lt_triple (m : ℕ) : Fintype.card (LeviTriple m) = Nat.choose m 3 := by
  induction m with | zero => simp | succ m ih =>
    rw [Fintype.card_congr (idxTripleEquiv m), Fintype.card_sum, card_lt_pair, ih,
      Nat.choose_succ_succ]
end IndexCombinatorics

section UpperBound
private lemma pow_mod_eq_of_pow_three {G : Type*} [Group G]
    (h3 : ∀ x : G, x ^ 3 = 1) (x : G) (k : ℕ) : x ^ (k % 3) = x ^ k := by
  conv_rhs => rw [← Nat.div_add_mod k 3, pow_add, pow_mul, h3 x, one_pow, one_mul]

private lemma finite_and_card_le_of_comm_pow_three {A ι : Type*} [Group A] [Fintype ι]
    (hcomm : ∀ a b : A, Commute a b) (h3 : ∀ x : A, x ^ 3 = 1) (g : ι → A)
    (hg : Subgroup.closure (Set.range g) = ⊤) : Finite A ∧ Nat.card A ≤ 3 ^ Fintype.card ι := by
  classical
  let _ : CommGroup A := { ‹Group A› with mul_comm := fun a b ↦ (hcomm a b).eq }
  let φ : (ι → Multiplicative (ZMod 3)) →* A :=
    { toFun := fun e ↦ ∏ i : ι, g i ^ (e i).toAdd.val, map_one' := by simp
      map_mul' := fun e₁ e₂ ↦ by
        simp only [Pi.mul_apply, toAdd_mul, ZMod.val_add, ← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun i _ ↦ by rw [pow_mod_eq_of_pow_three h3, pow_add] }
  have hsur : Function.Surjective φ := by
    rw [← MonoidHom.range_eq_top, eq_top_iff, ← hg, Subgroup.closure_le]
    rintro _ ⟨i, rfl⟩; refine ⟨Pi.mulSingle i (Multiplicative.ofAdd (1 : ZMod 3)), ?_⟩
    dsimp [φ]; rw [Finset.prod_eq_single i (fun j _ hj ↦ by simp [Pi.mulSingle_eq_of_ne hj])
      (fun h ↦ (h (Finset.mem_univ i)).elim)]; simp [ZMod.val_one]
  have : Finite A := Finite.of_surjective φ hsur; have : Fintype A := Fintype.ofFinite A
  have hle : Nat.card A ≤ Nat.card (ι → Multiplicative (ZMod 3)) := by
    rw [Nat.card_eq_fintype_card,
      Nat.card_eq_fintype_card]; exact Fintype.card_le_of_surjective φ hsur
  exact ⟨‹_›, hle.trans_eq (by
    rw [Nat.card_pi]; simp [Nat.card_eq_fintype_card, Fintype.card_congr Multiplicative.toAdd])⟩

private lemma closure_mem_of_hom_gen {G H : Type*} [Group G] [Group H] {ι : Type*}
    (gen : ι → G) (hgen : Subgroup.closure (Set.range gen) = ⊤) (K : Subgroup H)
    (F : G → H) (hone : F 1 = 1) (hmul : ∀ a b : G, F (a * b) = F a * F b)
    (hval : ∀ i : ι, F (gen i) ∈ K) (x : G) : F x ∈ K := by
  have hx : x ∈ Subgroup.closure (Set.range gen) := hgen.symm ▸ Subgroup.mem_top x
  induction hx using Subgroup.closure_induction with
  | mem _ hy => rcases hy with ⟨i, rfl⟩; exact hval i | one => rw [hone]; exact K.one_mem
  | mul _ _ _ _ ha hb => rw [hmul]; exact K.mul_mem ha hb
  | inv a _ ha =>
    rw [show F a⁻¹ = (F a)⁻¹ from eq_inv_of_mul_eq_one_left (by rw [← hmul, inv_mul_cancel, hone])]
    exact K.inv_mem ha

private lemma lcs_mem_one {G : Type*} [Group G] (a b : G) :
    ⁅a, b⁆ ∈ (⊤ : Subgroup G).lowerCentralSeries 1 := by
  rw [Subgroup.top_lowerCentralSeries_one]
  exact Subgroup.commutator_mem_commutator (Subgroup.mem_top a) (Subgroup.mem_top b)

private lemma lcs_mem_two {G : Type*} [Group G] {u : G}
    (hu : u ∈ (⊤ : Subgroup G).lowerCentralSeries 1) (c : G) :
    ⁅u, c⁆ ∈ (⊤ : Subgroup G).lowerCentralSeries 2 := by
  rw [Subgroup.lowerCentralSeries_succ]
  exact Subgroup.commutator_mem_commutator hu (Subgroup.mem_top c)

private lemma layer1_card_le {G : Type*} [Group G] (m : ℕ)
    (h3 : ∀ x : G, x ^ 3 = 1) (f : Fin m → G) (hf : Subgroup.closure (Set.range f) = ⊤) :
    Finite (G ⧸ (⊤ : Subgroup G).lowerCentralSeries 1) ∧
      Nat.card (G ⧸ (⊤ : Subgroup G).lowerCentralSeries 1) ≤ 3 ^ m := by
  let γ₁ := (⊤ : Subgroup G).lowerCentralSeries 1
  have hcomm : ∀ a b : G ⧸ γ₁, Commute a b := fun a b ↦ by
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective a; obtain ⟨y, rfl⟩ :=
      QuotientGroup.mk_surjective b
    change Commute (QuotientGroup.mk' γ₁ x) (QuotientGroup.mk' γ₁ y)
    rw [← commutatorElement_eq_one_iff_commute, ← map_commutatorElement, QuotientGroup.mk'_apply,
      QuotientGroup.eq_one_iff]; exact lcs_mem_one x y
  have hq3 : ∀ q : G ⧸ γ₁, q ^ 3 = 1 := fun q ↦ by
    obtain ⟨x, rfl⟩ :=
      QuotientGroup.mk_surjective q; rw [← QuotientGroup.mk_pow, h3 x, QuotientGroup.mk_one]
  have hgen : Subgroup.closure (Set.range fun i ↦ QuotientGroup.mk' γ₁ (f i)) = ⊤ := by
    change Subgroup.closure (Set.range (QuotientGroup.mk' γ₁ ∘ f)) = ⊤
    rw [Set.range_comp, ← MonoidHom.map_closure, hf,
      Subgroup.map_top_of_surjective _ QuotientGroup.mk_surjective]
  have hres :=
    finite_and_card_le_of_comm_pow_three hcomm hq3 (fun i ↦ QuotientGroup.mk' γ₁ (f i)) hgen
  rw [Fintype.card_fin] at hres
  exact hres

private lemma layer2_card_le {G : Type*} [Group G] (m : ℕ)
    (h3 : ∀ x : G, x ^ 3 = 1) (f : Fin m → G) (hf : Subgroup.closure (Set.range f) = ⊤) :
    Finite (↥((⊤ : Subgroup G).lowerCentralSeries 1) ⧸
      ((⊤ : Subgroup G).lowerCentralSeries 2).subgroupOf ((⊤ : Subgroup G).lowerCentralSeries 1)) ∧
      Nat.card (↥((⊤ : Subgroup G).lowerCentralSeries 1) ⧸
        ((⊤ : Subgroup G).lowerCentralSeries 2).subgroupOf
          ((⊤ : Subgroup G).lowerCentralSeries 1)) ≤ 3 ^ Nat.choose m 2 := by
  let γ₁ := (⊤ : Subgroup G).lowerCentralSeries 1; let γ₂ := (⊤ : Subgroup G).lowerCentralSeries 2
  let N₂ := γ₂.subgroupOf γ₁; let π₂ : ↥γ₁ →* ↥γ₁ ⧸ N₂ := QuotientGroup.mk' N₂
  let g₂ : LeviPair m → ↥γ₁ ⧸ N₂ := fun p ↦ π₂ ⟨⁅f p.1.1, f p.1.2⁆, lcs_mem_one _ _⟩
  have hcomm : ∀ a b : ↥γ₁ ⧸ N₂, Commute a b := fun a b ↦ by
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective a; obtain ⟨y, rfl⟩ :=
      QuotientGroup.mk_surjective b
    change Commute (π₂ x) (π₂ y)
    rw [← commutatorElement_eq_one_iff_commute, ← map_commutatorElement, QuotientGroup.mk'_apply,
      QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf]; exact lcs_mem_two x.2 (y : G)
  have hq3 : ∀ q : ↥γ₁ ⧸ N₂, q ^ 3 = 1 := fun q ↦ by
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
    rw [← QuotientGroup.mk_pow, show x ^ 3 = 1 from Subtype.ext (by simp [h3 (x : G)]),
      QuotientGroup.mk_one]
  have hg₂_gen : Subgroup.closure (Set.range g₂) = ⊤ := by
    let B (a b : G) : ↥γ₁ ⧸ N₂ := π₂ ⟨⁅a, b⁆, lcs_mem_one a b⟩
    have hconj : ∀ a x y : G, π₂ ⟨a * ⁅x, y⁆ * a⁻¹,
        γ₁.normal_of_characteristic.conj_mem _ (lcs_mem_one x y) a⟩ = B x y := fun a x y ↦ by
      have hid : a * ⁅x, y⁆ * a⁻¹ = ⁅a, ⁅x, y⁆⁆ * ⁅x, y⁆ := by rw [commutatorElement_def]; group
      have h32 : ⁅a, ⁅x, y⁆⁆ ∈ γ₂ := by
        change ⁅a, ⁅x, y⁆⁆ ∈ (⊤ : Subgroup G).lowerCentralSeries 2
        rw [Subgroup.lowerCentralSeries_succ, Subgroup.commutator_comm]
        exact Subgroup.commutator_mem_commutator (Subgroup.mem_top a) (lcs_mem_one x y)
      rw [show (⟨a * ⁅x, y⁆ * a⁻¹,
          γ₁.normal_of_characteristic.conj_mem _ (lcs_mem_one x y) a⟩ : ↥γ₁) =
        ⟨⁅a, ⁅x, y⁆⁆, (⊤ : Subgroup G).lowerCentralSeries_antitone (by decide) h32⟩ *
          ⟨⁅x, y⁆, lcs_mem_one x y⟩ from Subtype.ext hid, map_mul,
        show π₂ ⟨⁅a, ⁅x, y⁆⁆, _⟩ = 1 from
          (QuotientGroup.eq_one_iff _).mpr (Subgroup.mem_subgroupOf.mpr h32), one_mul]
    have hmul_l : ∀ a₁ a₂ b : G, B (a₁ * a₂) b = B a₁ b * B a₂ b := fun a₁ a₂ b ↦ by
      have h1 : B (a₁ * a₂) b = π₂ ⟨a₁ * ⁅a₂, b⁆ * a₁⁻¹,
          γ₁.normal_of_characteristic.conj_mem _ (lcs_mem_one a₂ b) a₁⟩ * B a₁ b := by
        dsimp [B]; rw [← map_mul]; congr 1
        exact Subtype.ext (by simp only [Subgroup.coe_mul, commutatorElement_def]; group)
      rw [h1, hconj, (hcomm (B a₂ b) (B a₁ b)).eq]
    have hinv : ∀ u v : G, B u v = (B v u)⁻¹ := fun u v ↦ by
      dsimp [B]; rw [← map_inv]; congr 1; exact Subtype.ext (commutatorElement_inv v u).symm
    have hmul_r : ∀ a b₁ b₂ : G, B a (b₁ * b₂) = B a b₁ * B a b₂ := fun a b₁ b₂ ↦ by
      rw [hinv a (b₁ * b₂), hmul_l b₁ b₂ a, mul_inv_rev, ← hinv a b₁, ← hinv a b₂,
        (hcomm (B a b₂) (B a b₁)).eq]
    have hgen_mem : ∀ i j : Fin m, B (f i) (f j) ∈ Subgroup.closure (Set.range g₂) := fun i j ↦ by
      rcases lt_trichotomy i j with hij | rfl | hji
      · exact Subgroup.subset_closure ⟨⟨(i, j), hij⟩, rfl⟩
      · exact (show B (f i) (f i) = 1 from by
          dsimp [B]; simp only [commutatorElement_self]; exact map_one _) ▸ Subgroup.one_mem _
      · rw [hinv]; exact Subgroup.inv_mem _ (Subgroup.subset_closure ⟨⟨(j, i), hji⟩, rfl⟩)
    have hB_mem : ∀ a b : G, B a b ∈ Subgroup.closure (Set.range g₂) := fun a b ↦
      closure_mem_of_hom_gen f hf _ (fun b' ↦ B a b')
        (by dsimp [B]; simp only [commutatorElement_one_right]; exact map_one _) (hmul_r a)
        (fun j ↦ closure_mem_of_hom_gen f hf _ (fun a' ↦ B a' (f j))
          (by dsimp [B]; simp only [commutatorElement_one_left]; exact map_one _)
          (fun x y ↦ hmul_l x y _) (fun i ↦ hgen_mem i j) a) b
    rw [eq_top_iff]; rintro q -; obtain ⟨⟨z, hz⟩, rfl⟩ := QuotientGroup.mk_surjective q
    have hle : γ₁ ≤
        Subgroup.map γ₁.subtype (Subgroup.comap π₂ (Subgroup.closure (Set.range g₂))) := by
      change (⊤ : Subgroup G).lowerCentralSeries 1 ≤ _
      rw [Subgroup.top_lowerCentralSeries_one, _root_.commutator_def, Subgroup.commutator_le]
      exact fun a _ b _ ↦ ⟨⟨⁅a, b⁆, lcs_mem_one a b⟩, hB_mem a b, rfl⟩
    obtain ⟨⟨w, _⟩, hw, hwz⟩ := hle hz; simp only [Subgroup.coe_subtype] at hwz; subst hwz; exact hw
  have res := finite_and_card_le_of_comm_pow_three hcomm hq3 g₂ hg₂_gen; rwa [card_lt_pair] at res

private lemma layer3_card_le {G : Type*} [Group G] (m : ℕ)
    (h3 : ∀ x : G, x ^ 3 = 1) (f : Fin m → G) (hf : Subgroup.closure (Set.range f) = ⊤) :
    Finite ↥((⊤ : Subgroup G).lowerCentralSeries 2) ∧
      Nat.card ↥((⊤ : Subgroup G).lowerCentralSeries 2) ≤ 3 ^ Nat.choose m 3 := by
  let γ₁ := (⊤ : Subgroup G).lowerCentralSeries 1; let γ₂ := (⊤ : Subgroup G).lowerCentralSeries 2
  have hγ₂_center : (⊤ : Subgroup G).lowerCentralSeries 2 ≤ Subgroup.center G :=
    Subgroup.commutator_top_right_eq_bot_iff_le_center.mp <| by
      rw [← Subgroup.lowerCentralSeries_succ]; exact lowerCentralSeries_three_eq_bot_of_pow_three h3
  have hcomm : ∀ a b : ↥γ₂, Commute a b := fun a b ↦
    Subtype.ext (Subgroup.mem_center_iff.mp (hγ₂_center a.2) (b : G)).symm
  have hq3 : ∀ z : ↥γ₂, z ^ 3 = 1 := fun z ↦ Subtype.ext (by simp [h3 (z : G)])
  let g₃ : LeviTriple m → ↥γ₂ := fun t ↦
    ⟨⁅⁅f t.1.1, f t.1.2.1⁆, f t.1.2.2⁆, lcs_mem_two (lcs_mem_one _ _) _⟩
  have hg₃_gen : Subgroup.closure (Set.range g₃) = ⊤ := by
    let K := Subgroup.closure (Set.range g₃)
    have h2 := commutator_self_commutator_eq_one_of_pow_three h3
    have hrot := commutator_commutator_rotate_of_pow_three h3
    have hcen := commutator_commutator_mem_center_of_pow_three h3
    have hswap12 : ∀ a b c : G, ⁅⁅b, a⁆, c⁆ = ⁅⁅a, b⁆, c⁆⁻¹ := fun a b c ↦ by
      rw [← commutatorElement_inv a b, comm_inv_left h2]
    have hswap23 : ∀ a b c : G, ⁅⁅a, c⁆, b⁆ = ⁅⁅a, b⁆, c⁆⁻¹ := fun a b c ↦ by
      rw [hrot a c b, hswap12 b c a, ← hrot a b c]
    let T (a b c : G) : ↥γ₂ := ⟨⁅⁅a, b⁆, c⁆, lcs_mem_two (lcs_mem_one a b) c⟩
    have hT_c : ∀ a b c₁ c₂ : G, T a b (c₁ * c₂) = T a b c₁ * T a b c₂ := fun a b c₁ c₂ ↦
      Subtype.ext <| by
        have hc : c₁ * ⁅⁅a, b⁆, c₂⁆ * c₁⁻¹ = ⁅⁅a, b⁆, c₂⁆ := by
          rw [← (Subgroup.mem_center_iff.mp (hcen a b c₂) c₁).symm]; group
        dsimp [T]; rw [show ⁅⁅a, b⁆, c₁ * c₂⁆ = ⁅⁅a, b⁆, c₁⁆ * (c₁ * ⁅⁅a, b⁆, c₂⁆ * c₁⁻¹) by
          simp only [commutatorElement_def]; group, hc]
    have hT_a : ∀ a₁ a₂ b c : G, T (a₁ * a₂) b c = T a₁ b c * T a₂ b c := fun a₁ a₂ b c ↦
      Subtype.ext <| by
        dsimp [T]; rw [hrot (a₁ * a₂) b c]
        exact (congrArg Subtype.val (hT_c b c a₁ a₂)).trans
          (by dsimp [T]; rw [hrot b c a₁, hrot c a₁ b, hrot b c a₂, hrot c a₂ b])
    have hT_b : ∀ a b₁ b₂ c : G, T a (b₁ * b₂) c = T a b₁ c * T a b₂ c := fun a b₁ b₂ c ↦
      Subtype.ext <| by
        dsimp [T]; rw [hrot a (b₁ * b₂) c, hrot (b₁ * b₂) c a]
        exact (congrArg Subtype.val (hT_c c a b₁ b₂)).trans
          (by dsimp [T]; rw [hrot c a b₁, hrot a b₁ c, hrot c a b₂, hrot a b₂ c])
    have hord2 : ∀ a b c : Fin m, a < b → a ≠ c → b ≠ c → T (f a) (f b) (f c) ∈ K :=
      fun a b c hab hac hbc ↦ by
      rcases lt_or_gt_of_ne hbc with hbc' | hcb'
      · exact Subgroup.subset_closure ⟨⟨(a, b, c), hab, hbc'⟩, rfl⟩
      · rcases lt_or_gt_of_ne hac with hac' | hca'
        · rw [show T (f a) (f b) (f c) = (T (f a) (f c) (f b))⁻¹ from
            Subtype.ext (by dsimp [T]; rw [hswap23])]
          exact K.inv_mem (Subgroup.subset_closure ⟨⟨(a, c, b), hac', hcb'⟩, rfl⟩)
        · rw [show T (f a) (f b) (f c) = T (f c) (f a) (f b) from
            Subtype.ext (hrot (f c) (f a) (f b)).symm]
          exact Subgroup.subset_closure ⟨⟨(c, a, b), hca', hab⟩, rfl⟩
    have hT_gen : ∀ i j k : Fin m, T (f i) (f j) (f k) ∈ K := fun i j k ↦ by
      by_cases hij : i = j
      · subst hij; exact (Subtype.ext (by simp [T]) : T (f i) (f i) (f k) = 1) ▸ K.one_mem
      by_cases hjk : j = k
      · subst hjk; exact (Subtype.ext (commutator_commutator_right_eq_one_of_pow_three h3 _ _) :
          T (f i) (f j) (f j) = 1) ▸ K.one_mem
      by_cases hik : i = k
      · subst hik; exact (Subtype.ext (by
          dsimp [T]; rw [hrot, commutator_commutator_right_eq_one_of_pow_three h3]) :
          T (f i) (f j) (f i) = 1) ▸ K.one_mem
      rcases lt_or_gt_of_ne hij with h1 | h1
      · exact hord2 i j k h1 hik hjk
      · rw [show T (f i) (f j) (f k) = (T (f j) (f i) (f k))⁻¹ from
          Subtype.ext (by dsimp [T]; rw [hswap12])]
        exact K.inv_mem (hord2 j i k h1 hjk hik)
    have hT_all : ∀ a b c : G, T a b c ∈ K := fun a b c ↦
      closure_mem_of_hom_gen f hf K (fun c' ↦ T a b c') (Subtype.ext (by simp [T])) (hT_c a b)
        (fun k ↦ closure_mem_of_hom_gen f hf K (fun b' ↦ T a b' (f k))
          (Subtype.ext (by simp [T])) (fun x y ↦ hT_b a x y _) (fun j ↦
            closure_mem_of_hom_gen f hf K (fun a' ↦ T a' (f j) (f k))
              (Subtype.ext (by simp [T])) (fun x y ↦ hT_a x y _ _) (fun i ↦ hT_gen i j k) a) b) c
    have hγ₁_mem : ∀ u (hu : u ∈ γ₁) (c : G), (⟨⁅u, c⁆, lcs_mem_two hu c⟩ : ↥γ₂) ∈ K :=
      fun u hu c ↦ by
      let S₁ : Subgroup G :=
        { carrier := {x : G | ∃ hx : x ∈ γ₁, (⟨⁅x, c⁆, lcs_mem_two hx c⟩ : ↥γ₂) ∈ K}
          one_mem' := ⟨γ₁.one_mem, (Subtype.ext (commutatorElement_one_left c) :
            (⟨⁅1, c⁆, lcs_mem_two γ₁.one_mem c⟩ : ↥γ₂) = 1) ▸ K.one_mem⟩
          mul_mem' := fun {x y} ⟨hx, hKx⟩ ⟨hy, hKy⟩ ↦ ⟨γ₁.mul_mem hx hy, by
            have hid : ⁅x * y, c⁆ = (x * ⁅y, c⁆ * x⁻¹) * ⁅x, c⁆ := by
              simp only [commutatorElement_def]; group
            have hxc : x * ⁅y, c⁆ * x⁻¹ = ⁅y, c⁆ := by
              rw [← (Subgroup.mem_center_iff.mp (hγ₂_center (lcs_mem_two hy c)) x).symm]; group
            rw [show (⟨⁅x * y, c⁆, lcs_mem_two (γ₁.mul_mem hx hy) c⟩ : ↥γ₂) =
              ⟨⁅y, c⁆, lcs_mem_two hy c⟩ * ⟨⁅x, c⁆, lcs_mem_two hx c⟩ from
              Subtype.ext (by simp [hid, hxc])]; exact K.mul_mem hKy hKx⟩
          inv_mem' := fun {x} ⟨hx, hKx⟩ ↦ ⟨γ₁.inv_mem hx, by
            have hid : (x⁻¹ * ⁅x, c⁆ * x) * ⁅x⁻¹, c⁆ = 1 := by
              simp only [commutatorElement_def]; group
            have hxc : x⁻¹ * ⁅x, c⁆ * x = ⁅x, c⁆ := by
              rw [← (Subgroup.mem_center_iff.mp (hγ₂_center (lcs_mem_two hx c)) x⁻¹).symm]; group
            rw [hxc] at hid
            rw [show (⟨⁅x⁻¹, c⁆, lcs_mem_two (γ₁.inv_mem hx) c⟩ : ↥γ₂) =
              (⟨⁅x, c⁆, lcs_mem_two hx c⟩
                : ↥γ₂)⁻¹ from Subtype.ext (eq_inv_of_mul_eq_one_right hid)]
            exact K.inv_mem hKx⟩ }
      have hγ₁_le_S₁ : γ₁ ≤ S₁ := by
        change (⊤ : Subgroup G).lowerCentralSeries 1 ≤ S₁
        rw [Subgroup.top_lowerCentralSeries_one, _root_.commutator_def, Subgroup.commutator_le]
        exact fun a _ b _ ↦ ⟨lcs_mem_one a b, hT_all a b c⟩
      exact (hγ₁_le_S₁ hu).2
    rw [eq_top_iff]; rintro ⟨z, hz⟩ -
    have hγ₂_le : γ₂ ≤ Subgroup.map γ₂.subtype K := by
      change (⊤ : Subgroup G).lowerCentralSeries 2 ≤ _
      rw [Subgroup.lowerCentralSeries_succ, Subgroup.commutator_le]
      exact fun u hu c _ ↦ ⟨⟨⁅u, c⁆, lcs_mem_two hu c⟩, hγ₁_mem u hu c, rfl⟩
    obtain ⟨⟨w, _⟩, hw, hwz⟩ :=
      hγ₂_le hz; simp only [Subgroup.coe_subtype] at hwz; subst hwz; exact hw
  have res := finite_and_card_le_of_comm_pow_three hcomm hq3 g₃ hg₃_gen; rwa [card_lt_triple] at res

private lemma card_le_of_pow_three_closure_aux {G : Type*} [Group G] (m : ℕ)
    (h3 : ∀ x : G, x ^ 3 = 1) (f : Fin m → G) (hf : Subgroup.closure (Set.range f) = ⊤) :
    Finite G ∧ Nat.card G ≤ 3 ^ (m + Nat.choose m 2 + Nat.choose m 3) := by
  let γ₁ := (⊤ : Subgroup G).lowerCentralSeries 1; let γ₂ := (⊤ : Subgroup G).lowerCentralSeries 2
  let N₂ := γ₂.subgroupOf γ₁
  have hγ₂_le_γ₁ : γ₂ ≤ γ₁ := (⊤ : Subgroup G).lowerCentralSeries_antitone (by decide)
  obtain ⟨_, h1⟩ := layer1_card_le m h3 f hf; obtain ⟨_, h2⟩ := layer2_card_le m h3 f hf
  obtain ⟨_, h3'⟩ := layer3_card_le m h3 f hf
  have hcard_N₂ : Nat.card N₂ = Nat.card ↥γ₂ :=
    Nat.card_congr (Subgroup.subgroupOfEquivOfLe hγ₂_le_γ₁).toEquiv
  have hpos : 0 < Nat.card G := by
    rw [Subgroup.card_eq_card_quotient_mul_card_subgroup γ₁,
      Subgroup.card_eq_card_quotient_mul_card_subgroup N₂, hcard_N₂]
    exact mul_pos Nat.card_pos (mul_pos Nat.card_pos Nat.card_pos)
  refine ⟨(Nat.card_pos_iff.mp hpos).2, ?_⟩
  rw [Subgroup.card_eq_card_quotient_mul_card_subgroup γ₁,
    Subgroup.card_eq_card_quotient_mul_card_subgroup N₂, hcard_N₂, pow_add, pow_add, mul_assoc]
  exact Nat.mul_le_mul h1 (Nat.mul_le_mul h2 h3')

/-- Cardinality upper bound for $B(m, 3)$: $|B(m, 3)| \le 3^{m + \binom{m}{2} + \binom{m}{3}}$. -/
theorem card_freeBurnsideGroup_three_le (m : ℕ) :
    Nat.card (FreeBurnsideGroup m 3) ≤ 3 ^ (m + Nat.choose m 2 + Nat.choose m 3) :=
  (card_le_of_pow_three_closure_aux m FreeBurnsideGroup.pow_eq_one
    FreeBurnsideGroup.of (FreeBurnsideGroup.closure_range_of m 3)).2

/-- Every finitely generated group of exponent dividing $3$ is finite. -/
theorem finite_of_fg_of_pow_three {G : Type*} [Group G] [Group.FG G] (h3 : ∀ x : G, x ^ 3 = 1) :
    Finite G := by
  obtain ⟨S, hS, hfin⟩ := Group.fg_iff.mp ‹Group.FG G›; have : Finite S := hfin.to_subtype
  let e : Fin (Nat.card S) ≃ S := (Finite.equivFin S).symm
  exact (card_le_of_pow_three_closure_aux (Nat.card S) h3 (fun i ↦ (e i : G)) <| by
    have hr : Set.range (fun i ↦ (e i : G)) = S := by
      ext g; refine ⟨fun ⟨i, hi⟩ ↦ hi ▸ (e i).2, fun hg ↦ ⟨e.symm ⟨g, hg⟩, ?_⟩⟩
      change ↑(e (e.symm ⟨g, hg⟩)) = g; rw [Equiv.apply_symm_apply]
    rw [hr, hS]).1
end UpperBound

section LowerBound

private structure LeviModel (m : ℕ) where
  a : Fin m → ZMod 3
  b : LeviPair m → ZMod 3
  c : LeviTriple m → ZMod 3

@[ext] private lemma leviModel_ext {m : ℕ} {x y : LeviModel m}
    (ha : x.a = y.a) (hb : x.b = y.b) (hc : x.c = y.c) : x = y := by cases x; cases y; simp_all

private def leviModelEquiv (m : ℕ) :
    LeviModel m ≃ (Fin m → ZMod 3) × (LeviPair m → ZMod 3) × (LeviTriple m → ZMod 3) where
  toFun x := (x.a, x.b, x.c); invFun t := ⟨t.1, t.2.1, t.2.2⟩; left_inv _ := rfl; right_inv _ := rfl

private instance (m : ℕ) : Fintype (LeviModel m) := Fintype.ofEquiv _ (leviModelEquiv m).symm

private lemma card_leviModel (m : ℕ) :
    Fintype.card (LeviModel m) = 3 ^ (m + Nat.choose m 2 + Nat.choose m 3) := by
  rw [Fintype.card_congr (leviModelEquiv m), Fintype.card_prod, Fintype.card_prod,
    Fintype.card_fun, Fintype.card_fun, Fintype.card_fun, ZMod.card,
    Fintype.card_fin, card_lt_pair, card_lt_triple, pow_add, pow_add, mul_assoc]

private def leviMul {m : ℕ} (x y : LeviModel m) : LeviModel m where
  a i := x.a i + y.a i
  b p := x.b p + y.b p - x.a p.1.2 * y.a p.1.1
  c t := x.c t + y.c t +
    y.a t.1.1 * (y.a t.1.2.1 * x.a t.1.2.2 - x.a t.1.2.1 * x.a t.1.2.2 -
      x.a t.1.2.1 * y.a t.1.2.2) +
    x.b ⟨(t.1.1, t.1.2.1), t.2.1⟩ * y.a t.1.2.2 -
    x.b ⟨(t.1.1, t.1.2.2), lt_trans t.2.1 t.2.2⟩ * y.a t.1.2.1 +
    x.b ⟨(t.1.2.1, t.1.2.2), t.2.2⟩ * y.a t.1.1

private instance (m : ℕ) : Group (LeviModel m) where
  mul := leviMul; one := ⟨0, 0, 0⟩; inv x := leviMul x x
  mul_assoc x y z := by
    have h3 : (3 : ZMod 3) = 0 := rfl; apply leviModel_ext
    · ext i; change (x.a i + y.a i) + z.a i = x.a i + (y.a i + z.a i); ring
    · ext p; change (x.b p + y.b p - x.a p.1.2 * y.a p.1.1) + z.b p -
          (x.a p.1.2 + y.a p.1.2) * z.a p.1.1 =
        x.b p + (y.b p + z.b p - y.a p.1.2 * z.a p.1.1) - x.a p.1.2 * (y.a p.1.1 + z.a p.1.1); ring
    · ext t; rw [← sub_eq_zero]
      change (leviMul (leviMul x y) z).c t - (leviMul x (leviMul y z)).c t = 0; dsimp [leviMul]
      calc _ = 3 * (-(z.a t.1.1 * y.a t.1.2.1 * x.a t.1.2.2)) := by ring
        _ = 0 := by rw [h3, zero_mul]
  one_mul x := by
    apply leviModel_ext <;> ext
    · change 0 + x.a _ = x.a _; ring
    · change 0 + x.b _ - 0 * x.a _ = x.b _; ring
    · change 0 + x.c _ + x.a _ * (x.a _ * 0 - 0 * 0 - 0 * x.a _) +
        0 * x.a _ - 0 * x.a _ + 0 * x.a _ = x.c _; ring
  mul_one x := by
    apply leviModel_ext <;> ext
    · change x.a _ + 0 = x.a _; ring
    · change x.b _ + 0 - x.a _ * 0 = x.b _; ring
    · change x.c _ + 0 + 0 * (0 * x.a _ - x.a _ * x.a _ - x.a _ * 0) +
        x.b _ * 0 - x.b _ * 0 + x.b _ * 0 = x.c _; ring
  inv_mul_cancel x := by
    have h3 : (3 : ZMod 3) = 0 := rfl; apply leviModel_ext
    · ext i; change (leviMul (leviMul x x) x).a i = 0; dsimp [leviMul]
      calc x.a i + x.a i + x.a i = 3 * x.a i := by ring
        _ = 0 := by rw [h3, zero_mul]
    · ext p; change (leviMul (leviMul x x) x).b p = 0; dsimp [leviMul]
      calc _ = 3 * (x.b p - x.a p.1.2 * x.a p.1.1) := by ring
        _ = 0 := by rw [h3, zero_mul]
    · ext t; change (leviMul (leviMul x x) x).c t = 0; dsimp [leviMul]
      calc _ = 3 * (x.c t - 2 * x.a t.1.1 * x.a t.1.2.1 * x.a t.1.2.2 +
            x.b ⟨(t.1.1, t.1.2.1), t.2.1⟩ * x.a t.1.2.2 -
            x.b ⟨(t.1.1, t.1.2.2), lt_trans t.2.1 t.2.2⟩ * x.a t.1.2.1 +
            x.b ⟨(t.1.2.1, t.1.2.2), t.2.2⟩ * x.a t.1.1) := by ring
        _ = 0 := by rw [h3, zero_mul]

@[simp] private lemma leviModel_one_a {m : ℕ} (i : Fin m) : (1 : LeviModel m).a i = 0 := rfl

@[simp] private lemma leviModel_mul_a {m : ℕ} (x y : LeviModel m) (i : Fin m) :
    (x * y).a i = x.a i + y.a i := rfl

@[simp] private lemma leviModel_mul_b {m : ℕ} (x y : LeviModel m) (p : LeviPair m) :
    (x * y).b p = x.b p + y.b p - x.a p.1.2 * y.a p.1.1 := rfl

@[simp] private lemma leviModel_mul_c {m : ℕ} (x y : LeviModel m) (t : LeviTriple m) :
    (x * y).c t = x.c t + y.c t +
      y.a t.1.1 * (y.a t.1.2.1 * x.a t.1.2.2 - x.a t.1.2.1 * x.a t.1.2.2 -
        x.a t.1.2.1 * y.a t.1.2.2) +
      x.b ⟨(t.1.1, t.1.2.1), t.2.1⟩ * y.a t.1.2.2 -
      x.b ⟨(t.1.1, t.1.2.2), lt_trans t.2.1 t.2.2⟩ * y.a t.1.2.1 +
      x.b ⟨(t.1.2.1, t.1.2.2), t.2.2⟩ * y.a t.1.1 := rfl

private lemma leviModel_pow_three {m : ℕ} (x : LeviModel m) : x ^ 3 = 1 := by
  have hinv : x⁻¹ = x * x := rfl; rw [pow_succ, sq, ← hinv, inv_mul_cancel]

private lemma leviModel_inv_a {m : ℕ} (x : LeviModel m) (i : Fin m) : x⁻¹.a i = -x.a i := by
  have h3 : (3 : ZMod 3) = 0 := rfl; change (x * x).a i = -x.a i
  rw [← sub_eq_zero, leviModel_mul_a, show x.a i + x.a i - -x.a i = 3 * x.a i by ring, h3, zero_mul]

private def singleZ3 {α : Type*} [DecidableEq α] (i : α) : α → ZMod 3 := Pi.single i 1

@[simp] private lemma singleZ3_self {α : Type*} [DecidableEq α] (i : α) : singleZ3 i i = 1 :=
  Pi.single_eq_same _ _

private lemma singleZ3_ne {α : Type*} [DecidableEq α] {i u : α} (h : u ≠ i) : singleZ3 i u = 0 :=
  Pi.single_eq_of_ne h _

private lemma singleZ3_mul_eq_zero {α β : Type*} [DecidableEq α] [DecidableEq β]
    {i : α} {j : β} {u : α} {v : β} (h : ¬(u = i ∧ v = j)) :
    singleZ3 i u * singleZ3 j v = 0 := by
  by_cases hu : u = i <;> by_cases hv : v = j <;> simp [singleZ3, hu, hv] at h ⊢

private lemma singleZ3_mul_same_zero {α : Type*} [DecidableEq α] {i u v : α} (h : u ≠ v) :
    singleZ3 i u * singleZ3 i v = 0 := singleZ3_mul_eq_zero fun ⟨hu, hv⟩ ↦ h (hu.trans hv.symm)

private lemma singleZ3_lt_mul_zero {m : ℕ} {i j p q : Fin m} (hij : i < j) (hpq : p < q) :
    singleZ3 j p * singleZ3 i q = 0 :=
  singleZ3_mul_eq_zero fun ⟨hp, hq⟩ ↦ (lt_trans hij (hp ▸ hq ▸ hpq)).ne rfl

private lemma single_pair_mul_single_zero {m : ℕ} {i j : Fin m} (hij : i < j)
    {u v k w : Fin m} (huv : u < v) (h : u = i → v = j → w ≠ k) :
    singleZ3 (⟨(i, j), hij⟩ : LeviPair m) ⟨(u, v), huv⟩ * singleZ3 k w = 0 :=
  singleZ3_mul_eq_zero fun ⟨h1, h2⟩ ↦ h (congrArg (·.1.1) h1) (congrArg (·.1.2) h1) h2

private def leviGen {m : ℕ} (r : Fin m) : LeviModel m := ⟨singleZ3 r, 0, 0⟩

private lemma leviGen_comm {m : ℕ} {i j : Fin m} (hij : i < j) :
    ⁅leviGen i, leviGen j⁆ = ⟨0, singleZ3 ⟨(i, j), hij⟩, 0⟩ := by
  rw [commutatorElement_def]; refine mul_inv_eq_of_eq_mul (mul_inv_eq_of_eq_mul ?_)
  apply leviModel_ext
  · ext r; simp [leviGen]; ring
  · ext ⟨⟨p, q⟩, hpq⟩; simp only [leviModel_mul_b, leviModel_mul_a, leviGen]
    rw [mul_comm (singleZ3 i q), singleZ3_lt_mul_zero hij hpq]
    simp only [Pi.zero_apply, add_zero, zero_add, sub_zero]
    by_cases hpi : p = i <;> by_cases hqj : q = j
    · subst hpi; subst hqj; simp [singleZ3_self]
    · have hne : (⟨(p, q), hpq⟩ : LeviPair m) ≠ ⟨(i, j), hij⟩ := fun h ↦ hqj (congrArg (·.1.2) h)
      rw [singleZ3_ne hne, singleZ3_mul_eq_zero fun ⟨h, _⟩ ↦ hqj h]; ring
    · have hne : (⟨(p, q), hpq⟩ : LeviPair m) ≠ ⟨(i, j), hij⟩ := fun h ↦ hpi (congrArg (·.1.1) h)
      rw [singleZ3_ne hne, singleZ3_mul_eq_zero fun ⟨_, h⟩ ↦ hpi h]; ring
    · have hne : (⟨(p, q), hpq⟩ : LeviPair m) ≠ ⟨(i, j), hij⟩ := fun h ↦ hpi (congrArg (·.1.1) h)
      rw [singleZ3_ne hne, singleZ3_mul_eq_zero fun ⟨_, h⟩ ↦ hpi h]; ring
  · ext ⟨⟨p, q, r⟩, hpq, hqr⟩; simp only [leviModel_mul_c, leviModel_mul_b, leviModel_mul_a,
      leviGen, Pi.zero_apply, add_zero, zero_add, mul_zero, zero_mul, sub_zero]
    have hL : singleZ3 j p * (singleZ3 j q * singleZ3 i r - singleZ3 i q * singleZ3 i r -
        singleZ3 i q * singleZ3 j r) = 0 := by
      rw [mul_sub, mul_sub, ← mul_assoc, singleZ3_mul_same_zero hpq.ne, ← mul_assoc,
        singleZ3_lt_mul_zero hij hpq, ← mul_assoc, singleZ3_lt_mul_zero hij hpq]; ring
    have hR1 : singleZ3 i p * (singleZ3 i q * singleZ3 j r - singleZ3 j q * singleZ3 j r -
        singleZ3 j q * singleZ3 i r) = 0 := by
      rw [mul_sub, mul_sub, ← mul_assoc, singleZ3_mul_same_zero hpq.ne, zero_mul,
        singleZ3_mul_same_zero hqr.ne, mul_zero,
        show singleZ3 i p * (singleZ3 j q * singleZ3 i r) =
          singleZ3 j q * (singleZ3 i p * singleZ3 i r) by ring,
        singleZ3_mul_same_zero (lt_trans hpq hqr).ne]; ring
    rw [hL, hR1,
      single_pair_mul_single_zero hij hpq (by rintro rfl rfl; exact hqr.ne'),
      single_pair_mul_single_zero hij hpq (by rintro rfl rfl; exact (lt_trans hij hqr).ne'),
      single_pair_mul_single_zero hij (lt_trans hpq hqr) (by rintro rfl rfl; exact hqr.ne),
      single_pair_mul_single_zero hij (lt_trans hpq hqr) (by rintro rfl rfl; exact hpq.ne'),
      single_pair_mul_single_zero hij hqr (by rintro rfl rfl; exact (lt_trans hpq hij).ne),
      single_pair_mul_single_zero hij hqr (by rintro rfl rfl; exact hpq.ne)]; ring

private lemma leviGen_triple_comm {m : ℕ} {i j k : Fin m} (hij : i < j) (hjk : j < k) :
    ⁅⁅leviGen i, leviGen j⁆, leviGen k⁆ = ⟨0, 0, singleZ3 ⟨(i, j, k), hij, hjk⟩⟩ := by
  rw [leviGen_comm hij,
    commutatorElement_def]; refine mul_inv_eq_of_eq_mul (mul_inv_eq_of_eq_mul ?_)
  apply leviModel_ext
  · ext r; simp [leviGen]
  · ext p; simp [leviGen]
  · ext ⟨⟨p, q, r⟩, hpq, hqr⟩; simp only [leviModel_mul_c, leviModel_mul_a, leviGen,
      Pi.zero_apply, add_zero, zero_add, mul_zero, zero_mul, sub_zero]
    by_cases ht : (⟨(p, q, r), hpq, hqr⟩ : LeviTriple m) = ⟨(i, j, k), hij, hjk⟩
    · have hp : p = i := congrArg (·.1.1) ht; have hq : q = j := congrArg (·.1.2.1) ht
      have hr : r = k := congrArg (·.1.2.2) ht; subst hp; subst hq; subst hr
      simp [singleZ3_self, singleZ3_ne hqr.ne, singleZ3_ne (lt_trans hpq hqr).ne]
    · rw [singleZ3_ne ht,
        single_pair_mul_single_zero hij hpq (by rintro rfl rfl h; exact ht (by subst h; rfl)),
        single_pair_mul_single_zero hij (lt_trans hpq hqr)
          (by rintro rfl rfl; exact (lt_trans hqr hjk).ne),
        single_pair_mul_single_zero hij hqr
          (by rintro rfl rfl; exact (lt_trans hpq (lt_trans hij hjk)).ne)]; ring

private lemma zmod3_prod_mem {m : ℕ} {H : Subgroup (LeviModel m)} {ι : Type*} [Finite ι]
    [DecidableEq ι] (embed : (ι → ZMod 3) → LeviModel m) (hembed_zero : embed 0 = 1)
    (hembed_add : ∀ u v, embed u * embed v = embed (u + v))
    (hgen : ∀ i : ι, embed (singleZ3 i) ∈ H) (u : ι → ZMod 3) : embed u ∈ H := by
  have : Fintype ι := Fintype.ofFinite ι
  have hpow : ∀ (i : ι) (k : ℕ), embed (singleZ3 i) ^ k = embed (Pi.single i (k : ZMod 3)) :=
    fun i k ↦ by
    induction k with | zero => simpa using hembed_zero.symm | succ k ih =>
      rw [pow_succ, ih, hembed_add]; congr 1; ext j
      by_cases hj : j = i; · subst hj; simp [singleZ3]
      · simp [singleZ3, Pi.single_eq_of_ne hj]
  have hsingle : ∀ i : ι, embed (Pi.single i (u i)) ∈ H := fun i ↦ by
    have h := hpow i (u i).val; rw [ZMod.natCast_zmod_val] at h; exact h ▸ H.pow_mem (hgen i)
      (u i).val
  have hsum : ∀ s : Finset ι, embed (∑ i ∈ s, Pi.single i (u i)) ∈ H := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simpa using hembed_zero ▸ H.one_mem
    | @insert i s his ih => rw [Finset.sum_insert his, ← hembed_add]; exact H.mul_mem (hsingle i) ih
  exact (show (∑ i : ι, Pi.single i (u i)) = u by ext i; simp [Finset.sum_apply]) ▸ hsum Finset.univ

private lemma subgroup_commutator_mem {G : Type*} [Group G] (H : Subgroup G) {a b : G}
    (ha : a ∈ H) (hb : b ∈ H) : ⁅a, b⁆ ∈ H := by
  rw [commutatorElement_def]; exact H.mul_mem (H.mul_mem (H.mul_mem ha hb) (H.inv_mem ha))
    (H.inv_mem hb)

/-- Cardinality lower bound for $B(m, 3)$: $3^{m + \binom{m}{2} + \binom{m}{3}} \le |B(m, 3)|$. -/
theorem le_card_freeBurnsideGroup_three (m : ℕ) :
    3 ^ (m + Nat.choose m 2 + Nat.choose m 3) ≤ Nat.card (FreeBurnsideGroup m 3) := by
  classical
  let φ : FreeBurnsideGroup m 3 →* LeviModel m := FreeBurnsideGroup.lift leviGen leviModel_pow_three
  have hsur : Function.Surjective φ := by
    rw [← MonoidHom.range_eq_top, eq_top_iff]; let H := φ.range
    have hgen : ∀ r : Fin m, leviGen r ∈ H := fun r ↦
      ⟨FreeBurnsideGroup.of r, FreeBurnsideGroup.lift_of leviGen leviModel_pow_three r⟩
    have hc_mem : ∀ c, (⟨0, 0, c⟩ : LeviModel m) ∈ H := zmod3_prod_mem (fun c ↦ ⟨0, 0, c⟩) rfl
      (fun c₁ c₂ ↦ by apply leviModel_ext <;> ext <;> simp) fun t ↦ by
        rw [← leviGen_triple_comm t.2.1 t.2.2]
        exact subgroup_commutator_mem H
          (subgroup_commutator_mem H (hgen t.1.1) (hgen t.1.2.1)) (hgen t.1.2.2)
    have hb_mem : ∀ b, (⟨0, b, 0⟩ : LeviModel m) ∈ H := zmod3_prod_mem (fun b ↦ ⟨0, b, 0⟩) rfl
      (fun b₁ b₂ ↦ by apply leviModel_ext <;> ext <;> simp) fun p ↦ by
        rw [← leviGen_comm p.2]; exact subgroup_commutator_mem H (hgen p.1.1) (hgen p.1.2)
    rintro x -
    have hprod_a : ∃ g ∈ H, g.a = x.a := by
      have hP : ∀ s : Finset (Fin m), ∃ g ∈ H, g.a = ∑ j ∈ s, Pi.single j (x.a j) := fun s ↦ by
        induction s using Finset.induction_on with
        | empty => exact ⟨1, H.one_mem, rfl⟩
        | @insert r s hrs ih =>
          obtain ⟨g, hgH, hg⟩ := ih
          have hpow : ∀ k : ℕ, (leviGen r ^ k).a = Pi.single r (k : ZMod 3) := fun k ↦ by
            induction k with | zero => ext i; simp | succ k ihk =>
              ext i; rw [pow_succ, leviModel_mul_a, ihk]
              by_cases h : i = r; · subst h; simp [leviGen]
              · simp [leviGen, singleZ3_ne h, Pi.single_eq_of_ne h]
          refine ⟨leviGen r ^ (x.a r).val * g, H.mul_mem (H.pow_mem (hgen r) _) hgH, ?_⟩
          ext i; rw [leviModel_mul_a, hpow, ZMod.natCast_zmod_val, hg]
          simp only [Finset.sum_insert hrs, Finset.sum_apply]
      obtain ⟨g, hgH, hg⟩ := hP Finset.univ
      exact ⟨g, hgH, by rw [hg]; ext i; simp [Finset.sum_apply]⟩
    obtain ⟨g, hgH, hga⟩ := hprod_a; let d := g⁻¹ * x
    have hda : d.a = 0 := by ext i; rw [leviModel_mul_a, leviModel_inv_a, hga]; simp
    have hd_split : d = ⟨0, d.b, 0⟩ * ⟨0, 0, d.c⟩ := by
      apply leviModel_ext <;> [exact hda; (ext; simp); (ext; simp)]
    rw [show x = g * d by dsimp [d]; group, hd_split]
    exact H.mul_mem hgH (H.mul_mem (hb_mem d.b) (hc_mem d.c))
  have : Finite (FreeBurnsideGroup m 3) :=
    (card_le_of_pow_three_closure_aux m FreeBurnsideGroup.pow_eq_one
      FreeBurnsideGroup.of (FreeBurnsideGroup.closure_range_of m 3)).1
  have : Fintype (FreeBurnsideGroup m 3) := Fintype.ofFinite _
  have hle := Fintype.card_le_of_surjective φ hsur
  rwa [← Nat.card_eq_fintype_card (α := FreeBurnsideGroup m 3), card_leviModel] at hle

/-- **Levi--van der Waerden Theorem** for $B(m, 3)$: $B(m, 3)$ is nilpotent of class at most $3$,
satisfies the $2$-Engel law $[x, [x, y]] = 1$, and has exact cardinality
$3^{m + \binom{m}{2} + \binom{m}{3}}$. -/
theorem leviVanDerWaerden_burnsideThree_card (m : ℕ) :
    Group.IsNilpotent (FreeBurnsideGroup m 3) ∧
      Group.nilpotencyClass (FreeBurnsideGroup m 3) ≤ 3 ∧
      (∀ x y : FreeBurnsideGroup m 3, ⁅x, ⁅x, y⁆⁆ = 1) ∧
      Nat.card (FreeBurnsideGroup m 3) = 3 ^ (m + Nat.choose m 2 + Nat.choose m 3) :=
  ⟨isNilpotent_of_pow_three FreeBurnsideGroup.pow_eq_one,
    nilpotencyClass_le_three_of_pow_three FreeBurnsideGroup.pow_eq_one,
    commutator_self_commutator_eq_one_of_pow_three FreeBurnsideGroup.pow_eq_one,
    le_antisymm (card_freeBurnsideGroup_three_le m) (le_card_freeBurnsideGroup_three m)⟩

end LowerBound
end LeviVanDerWaerden

/-! ### 2. Sanov's Theorem for Exponent $4$ -/

section Sanov

private def sanovTail {G : Type*} [Group G] (c : G) (H : Subgroup G) : List H → G
  | [] => 1 | a :: l => c * (a : G) * sanovTail c H l

private def sanovEval {G : Type*} [Group G] (c : G) (H : Subgroup G) (hL : H) (l : List H) : G :=
  (hL : G) * sanovTail c H l

private lemma sanovTail_append {G : Type*} [Group G] (c : G) (H : Subgroup G) (l₁ l₂ : List H) :
    sanovTail c H (l₁ ++ l₂) = sanovTail c H l₁ * sanovTail c H l₂ := by
  induction l₁ with
  | nil => simp [sanovTail] | cons a as ih => simp only [List.cons_append, sanovTail, ih]; group

private lemma sanovEval_append {G : Type*} [Group G] (c : G) (H : Subgroup G) (hL : H)
    (l₁ l₂ : List H) : sanovEval c H hL (l₁ ++ l₂) = sanovEval c H hL l₁ * sanovTail c H l₂ := by
  dsimp [sanovEval]; rw [sanovTail_append, mul_assoc]

private lemma sanovEval_split {G : Type*} [Group G] (c : G) (H : Subgroup G) (hL : H)
    (pref suff : List H) (u v : H) :
    sanovEval c H hL (pref ++ u :: v :: suff) =
      sanovEval c H hL pref * (c * (u : G) * c) * (v : G) * sanovTail c H suff := by
  rw [sanovEval_append, sanovTail, sanovTail]; group

private lemma sanovEval_mul_sub {G : Type*} [Group G] (c : G) (H : Subgroup G)
    (l : List H) (hL h' : H) :
    ∃ hL' l', l'.length = l.length ∧ sanovEval c H hL l * (h' : G) = sanovEval c H hL' l' := by
  induction l using List.reverseRecOn with
  | nil => exact ⟨hL * h', [], rfl, by simp [sanovEval, sanovTail]⟩
  | append_singleton l₀ hLast _ =>
    refine ⟨hL, l₀ ++ [hLast * h'], by simp, ?_⟩
    rw [sanovEval_append, sanovEval_append]
    simp only [sanovTail, Subgroup.coe_mul, mul_one, mul_assoc]

private lemma sanovEval_surjective {G : Type*} [Group G] {c : G} (hc : c ^ 2 = 1)
    (H : Subgroup G) : ∀ x ∈ H ⊔ Subgroup.zpowers c, ∃ hL l, sanovEval c H hL l = x := by
  have hcinv : c⁻¹ = c := (eq_inv_of_mul_eq_one_left (show c * c = 1 by rw [← sq, hc])).symm
  have hle : H ⊔ Subgroup.zpowers c ≤ Subgroup.closure ((H : Set G) ∪ {c}) :=
    sup_le (fun _ hh ↦ Subgroup.subset_closure (Or.inl hh))
      (Subgroup.zpowers_le.mpr (Subgroup.subset_closure (Or.inr rfl)))
  let P (x : G) : Prop :=
    (∀ hL l, ∃ hL' l', sanovEval c H hL l * x = sanovEval c H hL' l') ∧
    (∀ hL l, ∃ hL' l', sanovEval c H hL l * x⁻¹ = sanovEval c H hL' l')
  have hP : ∀ x ∈ Subgroup.closure ((H : Set G) ∪ {c}), P x := fun x hx ↦ by
    induction hx using Subgroup.closure_induction with
    | mem y hy =>
      rcases hy with hy | hy
      · exact ⟨fun hL l ↦ let ⟨hL', l', _, h⟩ := sanovEval_mul_sub c H l hL ⟨y, hy⟩; ⟨hL', l', h⟩,
          fun hL l ↦ let ⟨hL', l', _, h⟩ := sanovEval_mul_sub c H l hL ⟨y⁻¹, H.inv_mem hy⟩
            ⟨hL', l', h⟩⟩
      · rw [Set.mem_singleton_iff] at hy
        have hc_step : ∀ hL l, ∃ hL' l', sanovEval c H hL l * c = sanovEval c H hL' l' :=
          fun hL l ↦ ⟨hL, l ++ [1], by
            rw [sanovEval_append, sanovTail, sanovTail, Subgroup.coe_one, mul_one, mul_one]⟩
        exact ⟨fun hL l ↦ by rw [hy]; exact hc_step hL l,
          fun hL l ↦ by rw [hy, hcinv]; exact hc_step hL l⟩
    | one => exact ⟨fun hL l ↦ ⟨hL, l, mul_one _⟩, fun hL l ↦ ⟨hL, l, by simp⟩⟩
    | mul a b _ _ ha hb =>
      refine ⟨fun hL l ↦ ?_, fun hL l ↦ ?_⟩
      · obtain ⟨h1, l1, e1⟩ := ha.1 hL l; obtain ⟨h2, l2, e2⟩ := hb.1 h1 l1
        exact ⟨h2, l2, by rw [← mul_assoc, e1, e2]⟩
      · rw [mul_inv_rev]; obtain ⟨h1, l1, e1⟩ := hb.2 hL l; obtain ⟨h2, l2, e2⟩ := ha.2 h1 l1
        exact ⟨h2, l2, by rw [← mul_assoc, e1, e2]⟩
    | inv _ _ ha => exact ⟨ha.2, fun hL l ↦ by simpa using ha.1 hL l⟩
  intro x hx; obtain ⟨hL, l, h⟩ := (hP x (hle hx)).1 1 []
  exact ⟨hL, l, by simpa [sanovEval, sanovTail] using h.symm⟩

private lemma sanov_involution_move {G : Type*} [Group G] (h4 : ∀ g : G, g ^ 4 = 1)
    {c : G} (hc : c ^ 2 = 1) (h : G) : c * h * c = h⁻¹ * c * h⁻¹ * c * h⁻¹ := by
  have hcinv : c⁻¹ = c := (eq_inv_of_mul_eq_one_left (show c * c = 1 by rw [← sq, hc])).symm
  have hcc : c * c = 1 := by rw [← sq, hc]
  have hu3 : (c * h) ^ 3 = h⁻¹ * c := by
    have h1 : (c * h) ^ 3 = (c * h)⁻¹ :=
      eq_inv_of_mul_eq_one_left (show (c * h) ^ 3 * (c * h) = 1 by rw [← pow_succ, h4 (c * h)])
    rwa [mul_inv_rev, hcinv] at h1
  have hprod : (c * h * c) * (h * c * h) = (c * h) ^ 3 := by
    simp only [pow_succ, pow_zero, one_mul]; group
  have hrinv : (h * c * h) * (h⁻¹ * c * h⁻¹) = 1 := by
    calc (h * c * h) * (h⁻¹ * c * h⁻¹) = h * (c * (h * h⁻¹) * c) * h⁻¹ := by group
      _ = 1 := by rw [mul_inv_cancel, mul_one, hcc, mul_one, mul_inv_cancel]
  calc c * h * c = (c * h * c) * ((h * c * h) * (h⁻¹ * c * h⁻¹)) := by rw [hrinv, mul_one]
    _ = ((c * h * c) * (h * c * h)) * (h⁻¹ * c * h⁻¹) := by group
    _ = h⁻¹ * c * h⁻¹ * c * h⁻¹ := by rw [hprod, hu3]; group

private lemma list_split_pair {α : Type*} (l : List α) {j : ℕ} (hj : j + 1 < l.length) :
    l = l.take j ++ l[j] :: l[j + 1] :: l.drop (j + 2) := by
  conv_lhs => rw [← List.take_append_drop j l]
  congr 1; rw [List.drop_eq_getElem_cons (by omega), List.drop_eq_getElem_cons hj]

private lemma sanov_involution_adjunction_finite {G : Type*} [Group G]
    (h4 : ∀ g : G, g ^ 4 = 1) (H : Subgroup G) [Finite H] {c : G} (hc : c ^ 2 = 1) :
    Finite ↥(H ⊔ Subgroup.zpowers c) := by
  classical
  have : Fintype H := Fintype.ofFinite H
  have hcc : c * c = 1 := by rw [← sq, hc]
  have hlen_bound : ∀ x ∈ H ⊔ Subgroup.zpowers c,
      ∃ hL : H, ∃ l : List H, l.length ≤ Fintype.card H ∧ sanovEval c H hL l = x := by
    intro x hx
    let P (n : ℕ) : Prop := ∃ hL : H, ∃ l : List H, l.length = n ∧ sanovEval c H hL l = x
    have hex : ∃ n, P n := by
      obtain ⟨hL, l, h⟩ := sanovEval_surjective hc H x hx; exact ⟨l.length, hL, l, rfl, h⟩
    let r := Nat.find hex; obtain ⟨hL, l, hlr, hlx⟩ := Nat.find_spec hex
    have hmin : ∀ hL' l', sanovEval c H hL' l' = x → r ≤ l'.length :=
      fun hL' l' h ↦ Nat.find_min' hex ⟨hL', l', rfl, h⟩
    have hne_one : ∀ hL' l', l'.length = r → sanovEval c H hL' l' = x →
        ∀ j, (hj : j + 1 < l'.length) → l'[j] ≠ 1 := by
      intro hL' l' _ heval j hj h1; have hsp := list_split_pair l' hj
      obtain ⟨hL'', pref', hpref, hpeq⟩ := sanovEval_mul_sub c H (l'.take j) hL' l'[j + 1]
      have hev : sanovEval c H hL'' (pref' ++ l'.drop (j + 2)) = x := by
        rw [sanovEval_append, ← hpeq, mul_assoc]
        calc sanovEval c H hL' (l'.take j) * ((l'[j + 1] : G) * sanovTail c H (l'.drop (j + 2))) =
              sanovEval c H hL' (l'.take j) * (c * (l'[j] : G) * c) * (l'[j + 1] : G) *
                sanovTail c H (l'.drop (j + 2)) := by rw [h1]; simp [hcc, mul_assoc]
          _ = x := by rw [← sanovEval_split, ← hsp, heval]
      have hlt : (pref' ++ l'.drop (j + 2)).length < r := by
        simp [hpref, List.length_take, List.length_drop]; omega
      exact (lt_self_iff_false _).mp (lt_of_le_of_lt (hmin hL'' _ hev) hlt)
    have hswap : ∀ hL' l' k, (hk : k + 1 < l'.length) → sanovEval c H hL' l' = x →
        ∃ hL'' l'', l''.length = l'.length ∧ sanovEval c H hL'' l'' = x ∧
          l''.drop (k + 1) = (l'[k]⁻¹ * l'[k + 1]) :: l'.drop (k + 2) := by
      intro hL' l' k hk heval; have hsp := list_split_pair l' hk
      have hmv := sanov_involution_move h4 hc (l'[k] : G)
      obtain ⟨hL'', pref', hpref, hpeq⟩ := sanovEval_mul_sub c H (l'.take k) hL' l'[k]⁻¹
      refine ⟨hL'', pref' ++ l'[k]⁻¹ :: (l'[k]⁻¹ * l'[k + 1]) :: l'.drop (k + 2), ?_, ?_, ?_⟩
      · simp [hpref, List.length_take, List.length_drop]; omega
      · rw [sanovEval_split, ← hpeq]; simp only [Subgroup.coe_inv, Subgroup.coe_mul]
        have hstep1 : sanovEval c H hL' (l'.take k) * (l'[k] : G)⁻¹ * (c * (l'[k] : G)⁻¹ * c) *
              ((l'[k] : G)⁻¹ * (l'[k + 1] : G)) * sanovTail c H (l'.drop (k + 2)) =
            sanovEval c H hL' (l'.take k) * ((l'[k] : G)⁻¹ * c * (l'[k] : G)⁻¹ * c *
              (l'[k] : G)⁻¹) * (l'[k + 1] : G) * sanovTail c H (l'.drop (k + 2)) := by group
        rw [hstep1, ← hmv, ← sanovEval_split, ← hsp, heval]
      · have hlen1 : (pref' ++ [l'[k]⁻¹]).length = k + 1 := by simp [hpref, List.length_take]; omega
        rw [show pref' ++ l'[k]⁻¹ :: (l'[k]⁻¹ * l'[k + 1]) :: l'.drop (k + 2) =
          (pref' ++ [l'[k]⁻¹]) ++ (l'[k]⁻¹ * l'[k + 1]) :: l'.drop (k + 2) by simp,
          List.drop_append, List.drop_eq_nil_of_le hlen1.le, hlen1, Nat.sub_self, List.drop_zero,
          List.nil_append]
    have hr_le : r ≤ Fintype.card H := by
      by_cases hr1 : r ≤ 1
      · exact hr1.trans (Fintype.card_pos_iff.mpr ⟨1⟩)
      · have hr2 : 2 ≤ r := by omega
        have hind : ∀ k, k + 1 < r → ∃ S : Finset H, S.card = k + 1 ∧ (1 : H) ∉ S ∧
            ∀ u ∈ S, ∃ hL' l', l'.length = r ∧ sanovEval c H hL' l' = x ∧
              l'.drop k = u :: l.drop (k + 1) := by
          intro k hk; induction k with
          | zero =>
            refine ⟨{l[0]}, Finset.card_singleton _, ?_, fun u hu ↦ ?_⟩
            · simp only [Finset.mem_singleton]; exact (hne_one hL l hlr hlx 0 (hlr ▸ hk)).symm
            · rw [Finset.mem_singleton] at hu; subst hu; refine ⟨hL, l, hlr, hlx, ?_⟩
              have h0 := List.drop_eq_getElem_cons (l := l) (i := 0) (by omega)
              rwa [List.drop_zero] at h0
          | succ k ih =>
            obtain ⟨S, hScard, h1S, hS⟩ := ih (by omega)
            let f : H → H := fun u ↦ u⁻¹ * l[k + 1]
            have hfinj : Function.Injective f := fun u v huv ↦ inv_inj.mp (mul_right_cancel huv)
            have hnot : l[k + 1] ∉ S.image f := by
              intro hmem; obtain ⟨u, huS, hu_eq⟩ := Finset.mem_image.mp hmem; dsimp [f] at hu_eq
              exact h1S (inv_eq_one.mp (mul_right_cancel (hu_eq.trans (one_mul _).symm)) ▸ huS)
            have hreach : ∀ v ∈ insert l[k + 1] (S.image f), ∃ hL' l', l'.length = r ∧
                sanovEval c H hL' l' = x ∧ l'.drop (k + 1) = v :: l.drop (k + 2) := by
              intro v hv; rcases Finset.mem_insert.mp hv with rfl | hvim
              · exact ⟨hL, l, hlr, hlx, List.drop_eq_getElem_cons (by omega)⟩
              · obtain ⟨u, huS, rfl⟩ := Finset.mem_image.mp hvim
                obtain ⟨hL', l', hl'len, hl'x, hl'drop⟩ := hS u huS
                have hlt' : k + 1 < l'.length := by omega
                obtain ⟨hL'', l'', hl''len, hl''x, hl''drop⟩ := hswap hL' l' k hlt' hl'x
                have hdrop_eq := List.drop_eq_getElem_cons (l := l') (i := k) (by omega)
                rw [hl'drop, List.cons.injEq] at hdrop_eq
                have hdrop_eq2 := List.drop_eq_getElem_cons (l := l) (i := k + 1) (by omega)
                rw [hdrop_eq.2, List.drop_eq_getElem_cons hlt', List.cons.injEq] at hdrop_eq2
                refine ⟨hL'', l'', hl''len.trans hl'len, hl''x, ?_⟩
                rw [hl''drop, hdrop_eq.1, hdrop_eq2.1, ← hdrop_eq2.2]
            refine ⟨insert l[k + 1] (S.image f), ?_, fun h1 ↦ ?_, hreach⟩
            · rw [Finset.card_insert_of_notMem hnot, Finset.card_image_of_injective S hfinj, hScard]
            · obtain ⟨hL'', l'', hl''len, hl''x, hl''drop⟩ := hreach 1 h1
              have h1get := List.drop_eq_getElem_cons (l := l'') (i := k + 1) (by omega)
              rw [hl''drop, List.cons.injEq] at h1get
              exact hne_one hL'' l'' hl''len hl''x (k + 1) (by omega) h1get.1.symm
        obtain ⟨S, hScard, h1S, _⟩ := hind (r - 2) (by omega)
        have hle : S.card ≤ (Finset.univ.erase (1 : H)).card :=
          Finset.card_le_card fun u hu ↦ Finset.mem_erase.mpr ⟨fun h ↦ h1S (h ▸ hu),
            Finset.mem_univ u⟩
        rw [Finset.card_erase_of_mem (Finset.mem_univ (1 : H)), Finset.card_univ, hScard] at hle
        omega
    exact ⟨hL, l, hlr ▸ hr_le, hlx⟩
  let evalD : (H × Σ k : Fin (Fintype.card H + 1), (Fin k → H)) → G :=
    fun ⟨hL, ⟨_, f⟩⟩ ↦ sanovEval c H hL (List.ofFn f)
  have hsub : ((H ⊔ Subgroup.zpowers c : Subgroup G) : Set G) ⊆ Set.range evalD := fun x hx ↦ by
    obtain ⟨hL, l, hl, rfl⟩ := hlen_bound x hx
    exact ⟨⟨hL, ⟨⟨l.length, Nat.lt_succ_of_le hl⟩, fun i ↦ l[i]⟩⟩,
      by simp [evalD, List.ofFn_getElem]⟩
  exact Finite.Set.subset _ hsub

private lemma sanov_closure_involutions_finite {G : Type*} [Group G] (h4 : ∀ g : G, g ^ 4 = 1)
    (l : List G) (hl : ∀ c ∈ l, c ^ 2 = 1) (K : Subgroup G) [Finite K] :
    Finite ↥(K ⊔ Subgroup.closure {g : G | g ∈ l}) := by
  induction l generalizing K with
  | nil =>
    have : {g : G | g ∈ ([] : List G)} = ∅ := by ext; simp
    rw [this, Subgroup.closure_empty, sup_bot_eq]; exact ‹Finite K›
  | @cons c cs ih =>
    have hfin1 := sanov_involution_adjunction_finite h4 K (hl c List.mem_cons_self)
    have hfin2 := @ih (fun u hu ↦ hl u (List.mem_cons_of_mem c hu)) (K ⊔ Subgroup.zpowers c) hfin1
    have heq : {g : G | g ∈ c :: cs} = {c} ∪ {g : G | g ∈ cs} := by ext; simp
    rwa [heq, Subgroup.closure_union, ← Subgroup.zpowers_eq_closure, ← sup_assoc]

private lemma sanov_adjunction_finite {G : Type*} [Group G] (h4 : ∀ g : G, g ^ 4 = 1)
    (H : Subgroup G) [Finite H] (b : G) : Finite ↥(H ⊔ Subgroup.zpowers b) := by
  classical
  let H₁ := H ⊔ Subgroup.zpowers (b ^ 2)
  have hfin1 : Finite H₁ := sanov_involution_adjunction_finite h4 H (by rw [← pow_mul, h4 b])
  have : Fintype H₁ := Fintype.ofFinite H₁
  let gens : List G := (Finset.univ : Finset H₁).toList.map fun h : H₁ ↦ (b * h.1) ^ 2
  have hgens2 : ∀ c ∈ gens, c ^ 2 = 1 := by
    rintro c hc; obtain ⟨h, _, rfl⟩ := List.mem_map.mp hc; rw [← pow_mul, h4]
  let Hstar := H₁ ⊔ Subgroup.closure {g : G | g ∈ gens}
  have hfin_star : Finite Hstar := sanov_closure_involutions_finite h4 gens hgens2 H₁
  have hb_inv : b⁻¹ = b ^ 3 :=
    (eq_inv_of_mul_eq_one_left (show b ^ 3 * b = 1 by rw [← pow_succ, h4 b])).symm
  have hb2_mem : b ^ 2 ∈ Hstar :=
    Subgroup.mem_sup_left (Subgroup.mem_sup_right (Subgroup.mem_zpowers (b ^ 2)))
  have hconj_H₁ : ∀ h ∈ H₁, b * h * b⁻¹ ∈ Hstar := fun h hh ↦ by
    have hsq : (b * h) ^ 2 ∈ Hstar := Subgroup.mem_sup_right <| Subgroup.subset_closure <| by
      change (b * h) ^ 2 ∈ gens
      exact List.mem_map.mpr ⟨⟨h, hh⟩, Finset.mem_toList.mpr (Finset.mem_univ _), rfl⟩
    have hid : b * h * b⁻¹ = (b * h) ^ 2 * h⁻¹ * b ^ 2 := by
      calc b * h * b⁻¹ = b * h * b ^ 3 := by rw [hb_inv]
        _ = (b * h) ^ 2 * h⁻¹ * b ^ 2 := by simp only [pow_succ, pow_zero, one_mul]; group
    rw [hid]
    exact Hstar.mul_mem (Hstar.mul_mem hsq (Subgroup.mem_sup_left (H₁.inv_mem hh))) hb2_mem
  have hconj_sub : ∀ y ∈ Subgroup.closure ((H₁ : Set G) ∪ {g : G | g ∈ gens}),
      b * y * b⁻¹ ∈ Hstar := fun y hy ↦ by
    induction hy using Subgroup.closure_induction with
    | mem z hz =>
      rcases hz with hz | hz
      · exact hconj_H₁ z hz
      · change z ∈ gens at hz; obtain ⟨h, _, rfl⟩ := List.mem_map.mp hz
        rw [show b * (b * h.1) ^ 2 * b⁻¹ = b ^ 2 * h.1 * (b * h.1 * b⁻¹) by simp only [sq]; group]
        exact Hstar.mul_mem (Hstar.mul_mem hb2_mem (Subgroup.mem_sup_left h.2)) (hconj_H₁ h.1 h.2)
    | one => simp [Hstar.one_mem]
    | mul u v _ _ hu hv =>
      rw [show b * (u * v) * b⁻¹ =
        (b * u * b⁻¹) * (b * v * b⁻¹) by group]; exact Hstar.mul_mem hu hv
    | inv u _ hu => rw [show b * u⁻¹ * b⁻¹ = (b * u * b⁻¹)⁻¹ by group]; exact Hstar.inv_mem hu
  have hconj_star : ∀ x ∈ Hstar, b * x * b⁻¹ ∈ Hstar := fun x hx ↦
    hconj_sub x (sup_le (fun _ hu ↦ Subgroup.subset_closure (Or.inl hu))
      (Subgroup.closure_mono (fun _ hu ↦ Or.inr hu)) hx)
  let prodSet : Set G := {g | ∃ x ∈ Hstar, ∃ k : Fin 4, g = x * b ^ (k : ℕ)}
  have hsub_le : H ⊔ Subgroup.zpowers b ≤ Hstar ⊔ Subgroup.zpowers b :=
    sup_le (le_sup_of_le_left (le_sup_of_le_left le_sup_left)) le_sup_right
  have hle_clo : Hstar ⊔ Subgroup.zpowers b ≤ Subgroup.closure ((Hstar : Set G) ∪ {b}) :=
    sup_le (fun _ hu ↦ Subgroup.subset_closure (Or.inl hu))
      (Subgroup.zpowers_le.mpr (Subgroup.subset_closure (Or.inr rfl)))
  let Q (g : G) : Prop := g ∈ prodSet ∧ g⁻¹ ∈ prodSet
  have hQ : ∀ g ∈ Subgroup.closure ((Hstar : Set G) ∪ {b}), Q g := fun g hg ↦ by
    induction hg using Subgroup.closure_induction with
    | mem y hy =>
      rcases hy with hy | rfl
      · exact ⟨⟨y, hy, 0, by simp⟩, ⟨y⁻¹, Hstar.inv_mem hy, 0, by simp⟩⟩
      · exact ⟨⟨1, Hstar.one_mem, 1, by simp⟩, ⟨1, Hstar.one_mem, 3, by simp [hb_inv]⟩⟩
    | one => exact ⟨⟨1, Hstar.one_mem, 0, by simp⟩, ⟨1, Hstar.one_mem, 0, by simp⟩⟩
    | mul u v _ _ hu hv =>
      have hmul_prod : ∀ g₁ ∈ prodSet, ∀ g₂ ∈ prodSet, g₁ * g₂ ∈ prodSet := by
        rintro _ ⟨x₁, hx₁, k₁, rfl⟩ _ ⟨x₂, hx₂, k₂, rfl⟩
        have hmove : ∀ k : ℕ, ∃ y ∈ Hstar, b ^ k * x₂ = y * b ^ k := fun k ↦ by
          induction k with | zero => exact ⟨x₂, hx₂, by simp⟩ | succ k ihk =>
            obtain ⟨y, hy, heq⟩ := ihk; refine ⟨b * y * b⁻¹, hconj_star y hy, ?_⟩
            calc b ^ (k + 1) * x₂ = b * (y * b ^ k) := by rw [pow_succ', mul_assoc, heq]
              _ = (b * y * b⁻¹) * b ^ (k + 1) := by rw [pow_succ']; group
        obtain ⟨y, hy, heq⟩ := hmove k₁
        have hstep : ∃ k : Fin 4, b ^ ((k₁ : ℕ) + (k₂ : ℕ)) = b ^ (k : ℕ) :=
          ⟨⟨((k₁ : ℕ) + (k₂ : ℕ)) % 4, Nat.mod_lt _ (by decide)⟩, by
            conv_lhs => rw [← Nat.div_add_mod ((k₁ : ℕ) + (k₂ : ℕ)) 4, pow_add, pow_mul, h4 b,
              one_pow, one_mul]⟩
        obtain ⟨k, hk⟩ := hstep
        refine ⟨x₁ * y, Hstar.mul_mem hx₁ hy, k, ?_⟩
        calc (x₁ * b ^ (k₁ : ℕ)) * (x₂ * b ^ (k₂ : ℕ)) =
              x₁ * (y * b ^ (k₁ : ℕ)) * b ^ (k₂ : ℕ) := by rw [← heq]; group
          _ = (x₁ * y) * b ^ (k : ℕ) := by rw [← hk, pow_add]; group
      exact ⟨hmul_prod u hu.1 v hv.1, by rw [mul_inv_rev]; exact hmul_prod v⁻¹ hv.2 u⁻¹ hu.2⟩
    | inv _ _ hu => exact ⟨hu.2, by simpa using hu.1⟩
  have hcov : ((H ⊔ Subgroup.zpowers b : Subgroup G) : Set G) ⊆
      Set.range (fun p : Hstar × Fin 4 ↦ (p.1 : G) * b ^ (p.2 : ℕ)) := fun g hg ↦ by
    obtain ⟨x, hx, k, rfl⟩ := (hQ g (hle_clo (hsub_le hg))).1; exact ⟨⟨⟨x, hx⟩, k⟩, rfl⟩
  exact Finite.Set.subset _ hcov

private lemma finite_closure_finset_pow_four {G : Type*} [Group G] (h4 : ∀ g : G, g ^ 4 = 1)
    (s : Finset G) : Finite ↥(Subgroup.closure (s : Set G)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [show Subgroup.closure ((∅ : Finset G) : Set G) = ⊥ by
      rw [Finset.coe_empty, Subgroup.closure_empty]]; infer_instance
  | @insert b s hbs ih =>
    rw [Finset.coe_insert, Set.insert_eq, Subgroup.closure_union, sup_comm,
      ← Subgroup.zpowers_eq_closure]
    exact sanov_adjunction_finite h4 (Subgroup.closure (s : Set G)) b

/-- Every finitely generated group of exponent dividing $4$ is finite. -/
theorem finite_of_fg_of_pow_four {G : Type*} [Group G] [Group.FG G] (h4 : ∀ g : G, g ^ 4 = 1) :
    Finite G := by
  obtain ⟨S, hS, hfin⟩ := Group.fg_iff.mp ‹Group.FG G›
  have hfin_clo := finite_closure_finset_pow_four h4 hfin.toFinset
  rw [Set.Finite.coe_toFinset, hS] at hfin_clo; exact Finite.of_equiv _ (Subgroup.topEquiv).toEquiv

/-- The $m$-generator free Burnside group $B(m, 4)$ is finite. -/
theorem finite_freeBurnsideGroup_four (m : ℕ) : Finite (FreeBurnsideGroup m 4) :=
  finite_of_fg_of_pow_four FreeBurnsideGroup.pow_eq_one

/-- **Sanov's Theorem**: every group of exponent dividing $4$ is locally finite. -/
theorem sanov_burnsideExponentFour_locallyFinite {G : Type*} [Group G]
    (hG : HasExponentDividing G 4) : TauCeti.Group.IsLocallyFinite G :=
  TauCeti.Group.isLocallyFinite_iff_forall_fg.mpr fun H _ ↦
    finite_of_fg_of_pow_four (hG.subgroup H).pow_eq_one

end Sanov


/-! ### 3. Cardinality Values, Sharpness, and Non-Vacuity Witnesses -/

section Witnesses

/-- $B(0, 3)$ has cardinality $1$. -/
theorem card_freeBurnsideGroup_zero_three : Nat.card (FreeBurnsideGroup 0 3) = 1 := by
  simpa using (leviVanDerWaerden_burnsideThree_card 0).2.2.2

/-- $B(1, 3)$ has cardinality $3$. -/
theorem card_freeBurnsideGroup_one_three : Nat.card (FreeBurnsideGroup 1 3) = 3 := by
  have h := (leviVanDerWaerden_burnsideThree_card 1).2.2.2; norm_num [Nat.choose] at h; exact h

/-- $B(2, 3)$ has cardinality $27$. -/
theorem card_freeBurnsideGroup_two_three : Nat.card (FreeBurnsideGroup 2 3) = 27 := by
  have h := (leviVanDerWaerden_burnsideThree_card 2).2.2.2; norm_num [Nat.choose] at h; exact h

/-- $B(3, 3)$ has cardinality $2187$. -/
theorem card_freeBurnsideGroup_three_three : Nat.card (FreeBurnsideGroup 3 3) = 2187 := by
  have h := (leviVanDerWaerden_burnsideThree_card 3).2.2.2; norm_num [Nat.choose] at h; exact h

/-- $B(2, 4)$ is finite. -/
theorem finite_freeBurnsideGroup_two_four : Finite (FreeBurnsideGroup 2 4) :=
  finite_freeBurnsideGroup_four 2

/-- Sharpness witness: $S_3$ fails the exponent-$3$ condition and fails the $2$-Engel identity. -/
theorem perm_fin_three_sharpness :
    ¬ HasExponentDividing (Equiv.Perm (Fin 3)) 3 ∧
      ∃ x y : Equiv.Perm (Fin 3), ⁅x, ⁅x, y⁆⁆ ≠ 1 := by
  refine ⟨fun h ↦ ?_, Equiv.swap 0 1, Equiv.swap 1 2, by decide⟩
  have hsq : (Equiv.swap (0 : Fin 3) 1) ^ 3 = 1 := h.pow_eq_one _; revert hsq; decide

/-- Non-vacuity and sharpness witness for exponent $3$: $\mathrm{Heis}_3(\mathbb{Z}/3\mathbb{Z})$
has exponent dividing $3$, cardinality $27$, is nilpotent, and is non-abelian. -/
theorem heisenberg_zmod_three_witness :
    HasExponentDividing (TauCeti.HeisenbergGroup (ZMod 3)) 3 ∧
      Nat.card (TauCeti.HeisenbergGroup (ZMod 3)) = 27 ∧
      Group.IsNilpotent (TauCeti.HeisenbergGroup (ZMod 3)) ∧
      ∃ x y : TauCeti.HeisenbergGroup (ZMod 3), ⁅x, y⁆ ≠ 1 := by
  have hexp : HasExponentDividing (TauCeti.HeisenbergGroup (ZMod 3)) 3 := by
    have h3 : ∀ t : ZMod 3, (3 : ℕ) • t = 0 := fun t ↦ by
      rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]
    refine ⟨by omega, fun a ↦ ?_⟩; rw [TauCeti.HeisenbergGroup.pow_eq]; ext <;> simp [h3]
  refine ⟨hexp, ?_, isNilpotent_of_pow_three hexp.pow_eq_one, ⟨1, 0, 0⟩, ⟨0, 1, 0⟩, ?_⟩
  · rw [TauCeti.HeisenbergGroup.card_eq, Nat.card_zmod]; norm_num
  · rw [TauCeti.HeisenbergGroup.commutatorElement_eq]
    intro h; have hz := congrArg TauCeti.HeisenbergGroup.z h
    simp [TauCeti.HeisenbergGroup.one_z] at hz


end Witnesses

end GroupTheory.BrieskornSanovSpecker
