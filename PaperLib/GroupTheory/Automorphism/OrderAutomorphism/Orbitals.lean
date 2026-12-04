module

public import Mathlib.Algebra.Group.Units.Equiv
public import Mathlib.Algebra.Order.Group.End
public import Mathlib.Basic.Real.Basic
public import Mathlib.Basic.SetLike.Basic
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Rat.Defs
public import Mathlib.Order.Hom.Basic
public import Mathlib.Order.Interval.Set.OrdConnected
import Mathlib.Tactic.DeriveFintype

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith

/-!
# Orbitals, Parity, Restrictions, and Bump Structure of Order Automorphisms

This module develops the orbital decomposition, parity classification, orbital restrictions,
bump/coterminal/cofinal structure, and monoid unit-group isomorphisms for groups of order
automorphisms $\mathrm{Aut}(\alpha, \le)$ (`α ≃o α`):

1. **Orbitals, Convexity, Parity, Linear Order, and Support (`namespace PaperLib.OrderIso`)**:
   - The orbital equivalence relation `PaperLib.OrderIso.orbitalRel`, setoid
     `PaperLib.OrderIso.orbitalSetoid`, quotient `PaperLib.OrderIso.Orbital`, and
     `SetLike (PaperLib.OrderIso.Orbital f) α` membership API.
   - Order-convexity of orbitals (`PaperLib.OrderIso.mem_orbital_of_le`,
     `PaperLib.OrderIso.ordConnected_orbital`).
   - Three-valued parity `PaperLib.OrderIso.OrbitalParity` (`.pos`, `.neg`, `.zero`) and
     `PaperLib.OrderIso.orbitalParity`, with full universal and existential characterizations
     (`orbitalParity_eq_pos_iff`, `orbitalParity_eq_neg_iff`, `orbitalParity_eq_zero_iff`,
     and singleton collapse `eq_of_mem_orbital_of_parity_zero`).
   - Induced `LinearOrder (PaperLib.OrderIso.Orbital f)` (`mk_lt_mk_iff`, `lt_of_mk_lt_mk`).
   - Support `PaperLib.OrderIso.support` (`mem_support_iff`, `support_one`, `support_inv`,
     `support_conj`) and nontrivial orbitals `PaperLib.OrderIso.NontrivialOrbital`
     (`mem_support_iff_parity_ne_zero`).
2. **Orbital Restrictions and Positive/Negative Decomposition (`namespace PaperLib.OrderIso`)**:
   - Restriction `PaperLib.OrderIso.restrictOrbitals` of `f : α ≃o α` to a predicate `P` on
     `Orbital f`, with evaluation, inverse, support (`support_restrictOrbitals`),
     disjointness-commutativity (`commute_restrictOrbitals`), complement factorization
     (`mul_restrictOrbitals_compl`), and the canonical bijection `orbitalRestrictOrbitalsEquiv`
     onto nontrivial orbitals.
   - Canonical positive and negative parts `PaperLib.OrderIso.posPart` and
     `PaperLib.OrderIso.negPart`, with `posPart_mul_negPart`, `disjoint_support_posPart_negPart`,
     `commute_posPart_of_commute`, and `commute_negPart_of_commute`.
3. **Bumps, Coterminal Elements, and Cofinal Elements (`namespace PaperLib.OrderIso`)**:
   - Single-orbital bumps `PaperLib.OrderIso.IsBump`, globally moving automorphisms
     `PaperLib.OrderIso.IsCoterminal`, and half-line supported automorphisms
     `PaperLib.OrderIso.IsCofinal` on `ℚ` with unique real endpoint
     `PaperLib.OrderIso.cofinalEndpoint` (`cofinalEndpoint_spec`, `eq_cofinalEndpoint`).
4. **Unit Group Isomorphisms (`PaperLib.OrderEmbedding.unitsMulEquiv`,
   `PaperLib.OrderHom.unitsMulEquiv`)**:
   - Canonical group isomorphisms `Units (α ↪o α) ≃* (α ≃o α)` on linear orders and
     `Units (α →o α) ≃* (α ≃o α)` on partial orders.
5. **Canonical Witnesses on `ℤ` and `ℚ`**:
   - Integer translation as a coterminal positive bump, and a two-bump piecewise-linear order
     automorphism of `ℚ` with nontrivial cofinal positive and negative parts.

## Main definitions

- `PaperLib.OrderIso.orbitalRel`, `PaperLib.OrderIso.orbitalSetoid`, `PaperLib.OrderIso.Orbital`,
  `PaperLib.OrderIso.OrbitalParity`, `PaperLib.OrderIso.orbitalParity`,
  `PaperLib.OrderIso.instLinearOrderOrbital`, `PaperLib.OrderIso.support`,
  `PaperLib.OrderIso.NontrivialOrbital`
- `PaperLib.OrderIso.restrictOrbitals`, `PaperLib.OrderIso.orbitalRestrictOrbitalsEquiv`,
  `PaperLib.OrderIso.posPart`, `PaperLib.OrderIso.negPart`
- `PaperLib.OrderIso.IsBump`, `PaperLib.OrderIso.IsCoterminal`, `PaperLib.OrderIso.IsCofinal`,
  `PaperLib.OrderIso.cofinalEndpoint`
- `PaperLib.OrderEmbedding.unitsMulEquiv`, `PaperLib.OrderHom.unitsMulEquiv`

## Main results

- `PaperLib.OrderIso.mem_orbital_of_le`, `PaperLib.OrderIso.ordConnected_orbital`,
  `PaperLib.OrderIso.orbitalParity_eq_pos_iff`, `PaperLib.OrderIso.orbitalParity_eq_neg_iff`,
  `PaperLib.OrderIso.orbitalParity_eq_zero_iff`,
  `PaperLib.OrderIso.eq_of_mem_orbital_of_parity_zero`
- `PaperLib.OrderIso.mk_lt_mk_iff`, `PaperLib.OrderIso.lt_of_mk_lt_mk`,
  `PaperLib.OrderIso.mem_support_iff`, `PaperLib.OrderIso.support_inv`,
  `PaperLib.OrderIso.support_conj`, `PaperLib.OrderIso.support_one`,
  `PaperLib.OrderIso.mem_support_iff_parity_ne_zero`
- `PaperLib.OrderIso.restrictOrbitals_apply_of_mem`,
  `PaperLib.OrderIso.restrictOrbitals_apply_of_notMem`,
  `PaperLib.OrderIso.support_restrictOrbitals`, `PaperLib.OrderIso.commute_restrictOrbitals`,
  `PaperLib.OrderIso.mul_restrictOrbitals_compl`, `PaperLib.OrderIso.posPart_mul_negPart`,
  `PaperLib.OrderIso.disjoint_support_posPart_negPart`,
  `PaperLib.OrderIso.commute_posPart_of_commute`, `PaperLib.OrderIso.commute_negPart_of_commute`
- `PaperLib.OrderIso.cofinalEndpoint_spec`, `PaperLib.OrderIso.eq_cofinalEndpoint`

## References

- A. M. W. Glass, *Ordered Permutation Groups*, Cambridge University Press, 1982,
  DOI `10.1017/cbo9780511721243`.
- A. M. W. Glass, *Partially Ordered Groups*, World Scientific, 1999,
  DOI `10.1142/3811`.
- C. Holland, *The lattice-ordered groups of automorphisms of an ordered set*,
  Michigan Math. J. 10 (1963), 399–408, DOI `10.1307/mmj/1028998976`.
- S. McCleary, *o-primitive ordered permutation groups. II*,
  Pacific J. Math. 49 (1973), 431–443, DOI `10.2140/pjm.1973.49.431`.
-/

public section

namespace PaperLib.OrderIso

section Orbitals

variable {α : Type*}

private lemma zpow_apply_add [LE α] (f : α ≃o α) (m n : ℤ) (a : α) :
    (f ^ (m + n)) a = (f ^ m) ((f ^ n) a) := by
  rw [zpow_add, RelIso.mul_apply]

private lemma zpow_neg_apply_zpow [LE α] (f : α ≃o α) (m : ℤ) (a : α) :
    (f ^ (-m)) ((f ^ m) a) = a := by
  rw [← RelIso.mul_apply, ← zpow_add, neg_add_cancel, zpow_zero, RelIso.one_apply]

/-- Two points `a` and `b` lie in the same orbital of an order automorphism `f` if `b` is
sandwiched between two integer iterates `(f ^ m) a ≤ b ≤ (f ^ n) a`. -/
def orbitalRel [LE α] (f : α ≃o α) (a b : α) : Prop :=
  ∃ m n : ℤ, (f ^ m) a ≤ b ∧ b ≤ (f ^ n) a

/-- Definitional unfolding of `PaperLib.OrderIso.orbitalRel`. -/
theorem orbitalRel_def [LE α] (f : α ≃o α) :
    orbitalRel f = fun a b ↦ ∃ m n : ℤ, (f ^ m) a ≤ b ∧ b ≤ (f ^ n) a := by rfl

/-- Pointwise characterization of `PaperLib.OrderIso.orbitalRel`. -/
theorem orbitalRel_iff [LE α] (f : α ≃o α) (a b : α) :
    orbitalRel f a b ↔ ∃ m n : ℤ, (f ^ m) a ≤ b ∧ b ≤ (f ^ n) a := by rfl

/-- Reflexivity of the orbital relation `PaperLib.OrderIso.orbitalRel`. -/
theorem orbitalRel_refl [Preorder α] (f : α ≃o α) (a : α) : orbitalRel f a a :=
  ⟨0, 0, by simp, by simp⟩

/-- Symmetry of the orbital relation `PaperLib.OrderIso.orbitalRel`. -/
theorem orbitalRel_symm [Preorder α] (f : α ≃o α) {a b : α} (h : orbitalRel f a b) :
    orbitalRel f b a := by
  obtain ⟨m, n, hm, hn⟩ := h
  refine ⟨-n, -m, ?_, ?_⟩
  · calc
      (f ^ (-n)) b ≤ (f ^ (-n)) ((f ^ n) a) := (f ^ (-n)).monotone hn
      _ = a := zpow_neg_apply_zpow f n a
  · calc
      a = (f ^ (-m)) ((f ^ m) a) := (zpow_neg_apply_zpow f m a).symm
      _ ≤ (f ^ (-m)) b := (f ^ (-m)).monotone hm

/-- Transitivity of the orbital relation `PaperLib.OrderIso.orbitalRel`. -/
theorem orbitalRel_trans [Preorder α] (f : α ≃o α) {a b c : α}
    (hab : orbitalRel f a b) (hbc : orbitalRel f b c) : orbitalRel f a c := by
  obtain ⟨m₁, n₁, hm₁, hn₁⟩ := hab
  obtain ⟨m₂, n₂, hm₂, hn₂⟩ := hbc
  refine ⟨m₂ + m₁, n₂ + n₁, ?_, ?_⟩
  · rw [zpow_apply_add]
    exact ((f ^ m₂).monotone hm₁).trans hm₂
  · rw [zpow_apply_add]
    exact hn₂.trans ((f ^ n₂).monotone hn₁)

private lemma orbitalRel_of_between [Preorder α] {f : α ≃o α} {a b c : α}
    (hab : orbitalRel f a b) (hac : a ≤ c) (hcb : c ≤ b) : orbitalRel f a c := by
  obtain ⟨_, n, _, hn⟩ := hab
  exact ⟨0, n, by simpa using hac, hcb.trans hn⟩

/-- The equivalence relation partitioning `α` into the orbitals of `f : α ≃o α`. -/
@[expose] def orbitalSetoid [Preorder α] (f : α ≃o α) : Setoid α where
  r := orbitalRel f
  iseqv := ⟨orbitalRel_refl f, @orbitalRel_symm _ _ f, @orbitalRel_trans _ _ f⟩

/-- The type of orbitals (convex closures of orbits) of an order automorphism `f : α ≃o α`. -/
abbrev Orbital [Preorder α] (f : α ≃o α) : Type _ := Quotient (orbitalSetoid f)

/-- Set-like membership of elements of `α` in orbitals of `f : α ≃o α`. -/
instance instSetLikeOrbital [Preorder α] (f : α ≃o α) : SetLike (Orbital f) α where
  coe X := {a : α | Quotient.mk (orbitalSetoid f) a = X}
  coe_injective X Y h := by
    obtain ⟨a, rfl⟩ := Quotient.exists_rep X
    change {x : α | Quotient.mk (orbitalSetoid f) x = ⟦a⟧} =
      {x : α | Quotient.mk (orbitalSetoid f) x = Y} at h
    exact (Set.ext_iff.mp h a).mp rfl

/-- A point `a` belongs to an orbital `X` iff its `orbitalSetoid f`-class equals `X`. -/
@[simp, grind =]
theorem mem_orbital_iff [Preorder α] {f : α ≃o α} {X : Orbital f} {a : α} :
    a ∈ X ↔ Quotient.mk (orbitalSetoid f) a = X := by rfl

/-- Membership in the orbital `⟦b⟧` holds iff `orbitalRel f a b`. -/
theorem mem_mk_iff [Preorder α] {f : α ≃o α} {a b : α} :
    a ∈ (Quotient.mk (orbitalSetoid f) b : Orbital f) ↔ orbitalRel f a b := Quotient.eq

/-- Every point lies in the same orbital as all of its integer iterates `(f ^ k) a`. -/
theorem orbitalRel_zpow [Preorder α] (f : α ≃o α) (k : ℤ) (a : α) :
    orbitalRel f a ((f ^ k) a) := ⟨k, k, le_rfl, le_rfl⟩

/-- Integer iterates of `f` preserve orbitals. -/
@[simp]
theorem mk_zpow_apply [Preorder α] (f : α ≃o α) (k : ℤ) (a : α) :
    (Quotient.mk (orbitalSetoid f) ((f ^ k) a) : Orbital f) =
      Quotient.mk (orbitalSetoid f) a :=
  Quotient.sound (orbitalRel_symm f (orbitalRel_zpow f k a))

/-- Applying `f` preserves the orbital of a point. -/
@[simp]
theorem mk_apply [Preorder α] (f : α ≃o α) (a : α) :
    (Quotient.mk (orbitalSetoid f) (f a) : Orbital f) = Quotient.mk (orbitalSetoid f) a := by
  simpa using mk_zpow_apply f 1 a

/-- Applying `f⁻¹` preserves the orbital of a point. -/
@[simp]
theorem mk_inv_apply [Preorder α] (f : α ≃o α) (a : α) :
    (Quotient.mk (orbitalSetoid f) (f⁻¹ a) : Orbital f) = Quotient.mk (orbitalSetoid f) a := by
  simpa using mk_zpow_apply f (-1) a

/-- An orbital contains `f a` iff it contains `a`. -/
theorem apply_mem_orbital_iff [Preorder α] {f : α ≃o α} {X : Orbital f} {a : α} :
    f a ∈ X ↔ a ∈ X := by rw [mem_orbital_iff, mk_apply, ← mem_orbital_iff]

/-- An orbital contains `f⁻¹ a` iff it contains `a`. -/
theorem inv_apply_mem_orbital_iff [Preorder α] {f : α ≃o α} {X : Orbital f} {a : α} :
    f⁻¹ a ∈ X ↔ a ∈ X := by rw [mem_orbital_iff, mk_inv_apply, ← mem_orbital_iff]

/-- An order automorphism `f` and its inverse `f⁻¹` induce the same orbital relation. -/
theorem orbitalRel_inv_iff [Preorder α] (f : α ≃o α) (a b : α) :
    orbitalRel f⁻¹ a b ↔ orbitalRel f a b := by
  constructor <;> rintro ⟨m, n, hm, hn⟩ <;>
    exact ⟨-m, -n, by simpa [inv_zpow] using hm, by simpa [inv_zpow] using hn⟩

/-- Orbitals are order-convex: if `a ≤ c ≤ b` with `a` and `b` in `X`, then `c ∈ X`. -/
theorem mem_orbital_of_le [Preorder α] {f : α ≃o α} {X : Orbital f} {a b c : α}
    (ha : a ∈ X) (hb : b ∈ X) (hac : a ≤ c) (hcb : c ≤ b) : c ∈ X := by
  have hab : orbitalRel f a b := Quotient.exact (ha.trans hb.symm)
  exact (Quotient.sound (orbitalRel_of_between hab hac hcb)).symm.trans ha

/-- Every orbital of an order automorphism is an order-connected (`OrdConnected`) subset. -/
theorem ordConnected_orbital [Preorder α] (f : α ≃o α) (X : Orbital f) :
    Set.OrdConnected (X : Set α) := by
  rw [Set.ordConnected_iff]
  intro a ha b hb _ c ⟨hac, hcb⟩
  exact mem_orbital_of_le ha hb hac hcb

/-! ### Parity of orbitals -/

end Orbitals

/-- The three possible sign behaviors of an order automorphism on an orbital. -/
inductive OrbitalParity
  /-- Strict upward motion `a < f a` on the orbital. -/
  | pos
  /-- Strict downward motion `f a < a` on the orbital. -/
  | neg
  /-- Pointwise fixation `f a = a` on the singleton orbital. -/
  | zero
  deriving DecidableEq, Repr

/-- Finite enumeration of the three orbital parities. -/
instance instFintypeOrbitalParity : Fintype OrbitalParity where
  elems := ⟨[OrbitalParity.pos, OrbitalParity.neg, OrbitalParity.zero], by decide⟩
  complete x := by cases x <;> decide

section Orbitals

variable {α : Type*}

private lemma zpow_lt_zpow_succ_of_lt [LinearOrder α] {f : α ≃o α} {a : α}
    (ha : a < f a) (r : ℤ) : (f ^ r) a < (f ^ (r + 1)) a := by
  calc
    (f ^ r) a < (f ^ r) (f a) := (f ^ r).strictMono ha
    _ = (f ^ (r + 1)) a := by rw [← RelIso.mul_apply, ← zpow_add_one]

private lemma zpow_le_zpow_of_le [LinearOrder α] {f : α ≃o α} {a : α}
    (ha : a < f a) {r s : ℤ} (hrs : r ≤ s) : (f ^ r) a ≤ (f ^ s) a := by
  have hnat : ∀ k : ℕ, (f ^ r) a ≤ (f ^ (r + (k : ℤ))) a := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hstep := (zpow_lt_zpow_succ_of_lt ha (r + (k : ℤ))).le
      have hexp : r + ((k + 1 : ℕ) : ℤ) = r + (k : ℤ) + 1 := by omega
      rw [hexp]
      exact ih.trans hstep
  have hs : s = r + ((s - r).toNat : ℤ) := by omega
  rw [hs]
  exact hnat (s - r).toNat

private lemma lt_apply_of_orbitalRel [LinearOrder α] {f : α ≃o α} {a b : α}
    (ha : a < f a) (hab : orbitalRel f a b) : b < f b := by
  obtain ⟨m, n, hm, hn⟩ := hab
  by_contra! hb
  have hmk : ∀ k : ℕ, (f ^ (m + (k : ℤ))) a ≤ b := by
    intro k
    induction k with
    | zero => simpa using hm
    | succ k ih =>
      have hexp : m + ((k + 1 : ℕ) : ℤ) = 1 + (m + (k : ℤ)) := by omega
      rw [hexp, zpow_apply_add, zpow_one]
      exact (f.monotone ih).trans hb
  set k : ℕ := (n - m).toNat
  have hnk : n ≤ m + (k : ℤ) := by omega
  have hbeq : b = (f ^ (m + (k : ℤ))) a :=
    le_antisymm (hn.trans (zpow_le_zpow_of_le ha hnk)) (hmk k)
  have hlt : b < f b := by
    calc
      b = (f ^ (m + (k : ℤ))) a := hbeq
      _ < (f ^ (m + (k : ℤ) + 1)) a := zpow_lt_zpow_succ_of_lt ha (m + (k : ℤ))
      _ = f ((f ^ (m + (k : ℤ))) a) := by
        have hexp : m + (k : ℤ) + 1 = 1 + (m + (k : ℤ)) := by omega
        rw [hexp, zpow_apply_add, zpow_one]
      _ = f b := by rw [← hbeq]
  exact absurd hlt hb.not_gt

private lemma apply_lt_of_orbitalRel [LinearOrder α] {f : α ≃o α} {a b : α}
    (ha : f a < a) (hab : orbitalRel f a b) : f b < b := by
  have ha' : a < f⁻¹ a := by
    calc
      a = f⁻¹ (f a) := (RelIso.inv_apply_self f a).symm
      _ < f⁻¹ a := f⁻¹.strictMono ha
  have hb' : b < f⁻¹ b := lt_apply_of_orbitalRel ha' ((orbitalRel_inv_iff f a b).mpr hab)
  calc
    f b < f (f⁻¹ b) := f.strictMono hb'
    _ = b := RelIso.apply_inv_self f b

private lemma zpow_apply_eq_of_apply_eq [Preorder α] {f : α ≃o α} {a : α}
    (ha : f a = a) (m : ℤ) : (f ^ m) a = a := by
  have hnat : ∀ (g : α ≃o α), g a = a → ∀ k : ℕ, (g ^ k) a = a := by
    intro g hg k
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ', RelIso.mul_apply, ih, hg]
  cases m with
  | ofNat k => simpa using hnat f ha k
  | negSucc k =>
    have hinv : f⁻¹ a = a := by
      calc
        f⁻¹ a = f⁻¹ (f a) := by rw [ha]
        _ = a := RelIso.inv_apply_self f a
    rw [zpow_negSucc, ← inv_pow]
    exact hnat f⁻¹ hinv (k + 1)

private lemma eq_of_apply_eq_of_orbitalRel [PartialOrder α] {f : α ≃o α} {a b : α}
    (ha : f a = a) (hab : orbitalRel f a b) : b = a := by
  obtain ⟨m, n, hm, hn⟩ := hab
  rw [zpow_apply_eq_of_apply_eq ha m] at hm
  rw [zpow_apply_eq_of_apply_eq ha n] at hn
  exact le_antisymm hn hm

private lemma pointParity_eq_of_orbitalRel [LinearOrder α] (f : α ≃o α) {a b : α}
    (h : orbitalRel f a b) :
    (if a < f a then OrbitalParity.pos else if f a < a then .neg else .zero) =
      (if b < f b then OrbitalParity.pos else if f b < b then .neg else .zero) := by
  rcases lt_trichotomy a (f a) with ha | ha | ha
  · have hb : b < f b := lt_apply_of_orbitalRel ha h
    simp [ha, hb]
  · have hba : b = a := eq_of_apply_eq_of_orbitalRel ha.symm h
    rw [hba]
  · have hb : f b < b := apply_lt_of_orbitalRel ha h
    simp [ha, hb, ha.not_gt, hb.not_gt]

/-- The parity (`.pos`, `.neg`, or `.zero`) of an orbital of `f : α ≃o α`. -/
def orbitalParity [LinearOrder α] (f : α ≃o α) : Orbital f → OrbitalParity :=
  Quotient.lift
    (fun a ↦ if a < f a then .pos else if f a < a then .neg else .zero)
    (by intro a b h; exact pointParity_eq_of_orbitalRel f h)

/-- Parity of the orbital `⟦a⟧` in terms of trichotomy between `a` and `f a`. -/
theorem orbitalParity_mk [LinearOrder α] (f : α ≃o α) (a : α) :
    orbitalParity f ⟦a⟧ = if a < f a then .pos else if f a < a then .neg else .zero := by rfl

/-- An orbital has parity `.pos` iff `a < f a` for every point `a` in the orbital. -/
theorem orbitalParity_eq_pos_iff [LinearOrder α] {f : α ≃o α} {X : Orbital f} :
    orbitalParity f X = .pos ↔ ∀ a ∈ X, a < f a := by
  obtain ⟨a, rfl⟩ := Quotient.exists_rep X
  refine ⟨fun h b hb ↦ ?_, fun h ↦ by simp [orbitalParity_mk, h a rfl]⟩
  rw [orbitalParity_mk] at h; split_ifs at h with h1 h2
  exact lt_apply_of_orbitalRel h1 (orbitalRel_symm f (mem_mk_iff.mp hb))

/-- An orbital has parity `.pos` iff `a < f a` for some point `a` in the orbital. -/
theorem orbitalParity_eq_pos_iff_exists [LinearOrder α] {f : α ≃o α} {X : Orbital f} :
    orbitalParity f X = .pos ↔ ∃ a ∈ X, a < f a := by
  rw [orbitalParity_eq_pos_iff]; obtain ⟨a, rfl⟩ := Quotient.exists_rep X
  exact ⟨fun h ↦ ⟨a, rfl, h a rfl⟩, fun ⟨b, hb, hfb⟩ c hc ↦
    lt_apply_of_orbitalRel hfb
      (orbitalRel_trans f (mem_mk_iff.mp hb) (orbitalRel_symm f (mem_mk_iff.mp hc)))⟩

/-- An orbital has parity `.neg` iff `f a < a` for every point `a` in the orbital. -/
theorem orbitalParity_eq_neg_iff [LinearOrder α] {f : α ≃o α} {X : Orbital f} :
    orbitalParity f X = .neg ↔ ∀ a ∈ X, f a < a := by
  obtain ⟨a, rfl⟩ := Quotient.exists_rep X
  refine ⟨fun h b hb ↦ ?_, fun h ↦ by have ha := h a rfl; simp [orbitalParity_mk, ha, ha.not_gt]⟩
  rw [orbitalParity_mk] at h; split_ifs at h with h1 h2
  exact apply_lt_of_orbitalRel h2 (orbitalRel_symm f (mem_mk_iff.mp hb))

/-- An orbital has parity `.neg` iff `f a < a` for some point `a` in the orbital. -/
theorem orbitalParity_eq_neg_iff_exists [LinearOrder α] {f : α ≃o α} {X : Orbital f} :
    orbitalParity f X = .neg ↔ ∃ a ∈ X, f a < a := by
  rw [orbitalParity_eq_neg_iff]; obtain ⟨a, rfl⟩ := Quotient.exists_rep X
  exact ⟨fun h ↦ ⟨a, rfl, h a rfl⟩, fun ⟨b, hb, hfb⟩ c hc ↦
    apply_lt_of_orbitalRel hfb
      (orbitalRel_trans f (mem_mk_iff.mp hb) (orbitalRel_symm f (mem_mk_iff.mp hc)))⟩

/-- An orbital has parity `.zero` iff `f` fixes every point of the orbital. -/
theorem orbitalParity_eq_zero_iff [LinearOrder α] {f : α ≃o α} {X : Orbital f} :
    orbitalParity f X = .zero ↔ ∀ a ∈ X, f a = a := by
  obtain ⟨a, rfl⟩ := Quotient.exists_rep X
  refine ⟨fun h b hb ↦ ?_, fun h ↦ by simp [orbitalParity_mk, h a rfl]⟩
  rw [orbitalParity_mk] at h; split_ifs at h with h1 h2
  have ha : f a = a := le_antisymm (not_lt.mp h1) (not_lt.mp h2)
  rw [eq_of_apply_eq_of_orbitalRel ha (orbitalRel_symm f (mem_mk_iff.mp hb)), ha]

/-- An orbital has parity `.zero` iff `f` fixes at least one point of the orbital. -/
theorem orbitalParity_eq_zero_iff_exists [LinearOrder α] {f : α ≃o α} {X : Orbital f} :
    orbitalParity f X = .zero ↔ ∃ a ∈ X, f a = a := by
  rw [orbitalParity_eq_zero_iff]; obtain ⟨a, rfl⟩ := Quotient.exists_rep X
  refine ⟨fun h ↦ ⟨a, rfl, h a rfl⟩, fun ⟨b, hb, hfb⟩ c hc ↦ ?_⟩
  have hbc : orbitalRel f b c :=
    orbitalRel_trans f (mem_mk_iff.mp hb) (orbitalRel_symm f (mem_mk_iff.mp hc))
  rw [eq_of_apply_eq_of_orbitalRel hfb hbc, hfb]

/-- Any orbital of parity `.zero` is a singleton: all its elements are equal. -/
theorem eq_of_mem_orbital_of_parity_zero [LinearOrder α] {f : α ≃o α} {X : Orbital f}
    (hX : orbitalParity f X = .zero) {a b : α} (ha : a ∈ X) (hb : b ∈ X) : a = b :=
  (eq_of_apply_eq_of_orbitalRel (orbitalParity_eq_zero_iff.mp hX a ha)
    (Quotient.exact (ha.trans hb.symm))).symm

/-! ### Induced linear order on orbitals -/

private lemma lt_of_not_orbitalRel_of_lt [LinearOrder α] {f : α ≃o α} {a b a' b' : α}
    (hnot : ¬ orbitalRel f a b) (hab : a < b)
    (ha : orbitalRel f a a') (hb : orbitalRel f b b') : a' < b' := by
  by_contra! hba
  rcases le_total b' a with hb'a | hab'
  · have hmem : orbitalRel f b' a := orbitalRel_of_between (orbitalRel_symm f hb) hb'a hab.le
    exact hnot (orbitalRel_symm f (orbitalRel_trans f hb hmem))
  · exact hnot (orbitalRel_trans f (orbitalRel_of_between ha hab' hba) (orbitalRel_symm f hb))

private lemma ltRel_wd [LinearOrder α] (f : α ≃o α) {a b a' b' : α}
    (ha : orbitalRel f a a') (hb : orbitalRel f b b') :
    (¬ orbitalRel f a b ∧ a < b) = (¬ orbitalRel f a' b' ∧ a' < b') := by
  apply propext
  have heq : orbitalRel f a b ↔ orbitalRel f a' b' :=
    ⟨fun h ↦ orbitalRel_trans f (orbitalRel_symm f ha) (orbitalRel_trans f h hb),
     fun h ↦ orbitalRel_trans f ha (orbitalRel_trans f h (orbitalRel_symm f hb))⟩
  exact ⟨fun ⟨hnot, hlt⟩ ↦ ⟨fun h ↦ hnot (heq.mpr h), lt_of_not_orbitalRel_of_lt hnot hlt ha hb⟩,
    fun ⟨hnot, hlt⟩ ↦ ⟨fun h ↦ hnot (heq.mp h),
      lt_of_not_orbitalRel_of_lt hnot hlt (orbitalRel_symm f ha) (orbitalRel_symm f hb)⟩⟩

private lemma leRel_wd [LinearOrder α] (f : α ≃o α) {a b a' b' : α}
    (ha : orbitalRel f a a') (hb : orbitalRel f b b') :
    (orbitalRel f a b ∨ a ≤ b) = (orbitalRel f a' b' ∨ a' ≤ b') := by
  apply propext
  have heq : orbitalRel f a b ↔ orbitalRel f a' b' :=
    ⟨fun h ↦ orbitalRel_trans f (orbitalRel_symm f ha) (orbitalRel_trans f h hb),
     fun h ↦ orbitalRel_trans f ha (orbitalRel_trans f h (orbitalRel_symm f hb))⟩
  by_cases h : orbitalRel f a b
  · simp [h, heq.mp h]
  · have h' : ¬ orbitalRel f a' b' := fun h1 ↦ h (heq.mpr h1)
    have hne : a ≠ b := by rintro rfl; exact h (orbitalRel_refl f a)
    have hne' : a' ≠ b' := by rintro rfl; exact h' (orbitalRel_refl f a')
    simp only [h, false_or, h']
    exact ⟨fun hab ↦ (lt_of_not_orbitalRel_of_lt h (lt_of_le_of_ne hab hne) ha hb).le,
      fun ha'b' ↦ (lt_of_not_orbitalRel_of_lt h' (lt_of_le_of_ne ha'b' hne')
        (orbitalRel_symm f ha) (orbitalRel_symm f hb)).le⟩

/-- The canonical linear order on `Orbital f` induced by the linear order on `α`. -/
noncomputable instance instLinearOrderOrbital [LinearOrder α] (f : α ≃o α) :
    LinearOrder (Orbital f) where
  le := Quotient.lift₂ (fun a b ↦ orbitalRel f a b ∨ a ≤ b) (by intro _ _ _ _; exact leRel_wd f)
  lt := Quotient.lift₂ (fun a b ↦ ¬ orbitalRel f a b ∧ a < b) (by intro _ _ _ _; exact ltRel_wd f)
  le_refl X := by obtain ⟨a, rfl⟩ := Quotient.exists_rep X; exact Or.inl (orbitalRel_refl f a)
  le_trans X Y Z := by
    obtain ⟨a, rfl⟩ := Quotient.exists_rep X; obtain ⟨b, rfl⟩ := Quotient.exists_rep Y
    obtain ⟨c, rfl⟩ := Quotient.exists_rep Z
    change (orbitalRel f a b ∨ a ≤ b) → (orbitalRel f b c ∨ b ≤ c) → (orbitalRel f a c ∨ a ≤ c)
    rintro (hab | hab) (hbc | hbc)
    · exact Or.inl (orbitalRel_trans f hab hbc)
    · by_cases hac : orbitalRel f a c
      · exact Or.inl hac
      · refine Or.inr (le_of_not_gt fun hca ↦ hac ?_)
        exact orbitalRel_trans f hab (orbitalRel_of_between (orbitalRel_symm f hab) hbc hca.le)
    · by_cases hac : orbitalRel f a c
      · exact Or.inl hac
      · refine Or.inr (le_of_not_gt fun hca ↦ hac ?_)
        exact orbitalRel_symm f (orbitalRel_of_between (orbitalRel_symm f hbc) hca.le hab)
    · exact Or.inr (hab.trans hbc)
  lt_iff_le_not_ge X Y := by
    obtain ⟨a, rfl⟩ := Quotient.exists_rep X; obtain ⟨b, rfl⟩ := Quotient.exists_rep Y
    change (¬ orbitalRel f a b ∧ a < b) ↔
      (orbitalRel f a b ∨ a ≤ b) ∧ ¬ (orbitalRel f b a ∨ b ≤ a)
    constructor
    · rintro ⟨hnot, hlt⟩
      exact ⟨Or.inr hlt.le, fun h ↦ h.elim (fun h1 ↦ hnot (orbitalRel_symm f h1)) hlt.not_ge⟩
    · rintro ⟨hab | hab, hnot⟩
      · exact False.elim (hnot (Or.inl (orbitalRel_symm f hab)))
      · exact ⟨fun h ↦ hnot (Or.inl (orbitalRel_symm f h)),
          lt_of_le_not_ge hab fun hba ↦ hnot (Or.inr hba)⟩
  le_antisymm X Y := by
    obtain ⟨a, rfl⟩ := Quotient.exists_rep X; obtain ⟨b, rfl⟩ := Quotient.exists_rep Y
    change (orbitalRel f a b ∨ a ≤ b) → (orbitalRel f b a ∨ b ≤ a) → ⟦a⟧ = ⟦b⟧
    rintro (hab | hab') (hba | hba')
    · exact Quotient.sound hab
    · exact Quotient.sound hab
    · exact Quotient.sound (orbitalRel_symm f hba)
    · rw [le_antisymm hab' hba']
  le_total X Y := by
    obtain ⟨a, rfl⟩ := Quotient.exists_rep X; obtain ⟨b, rfl⟩ := Quotient.exists_rep Y
    exact (le_total a b).imp Or.inr Or.inr
  toDecidableLE := Classical.decRel _
  toDecidableLT := Classical.decRel _
  toDecidableEq := Classical.decEq _

/-- Strict inequality `⟦a⟧ < ⟦b⟧` between orbitals holds iff `¬ orbitalRel f a b` and `a < b`. -/
theorem mk_lt_mk_iff [LinearOrder α] (f : α ≃o α) (a b : α) :
    Quotient.mk (orbitalSetoid f) a < Quotient.mk (orbitalSetoid f) b ↔
      ¬ orbitalRel f a b ∧ a < b := by rfl

/-- Non-strict inequality `⟦a⟧ ≤ ⟦b⟧` between orbitals holds iff `orbitalRel f a b` or `a ≤ b`. -/
theorem mk_le_mk_iff [LinearOrder α] (f : α ≃o α) (a b : α) :
    Quotient.mk (orbitalSetoid f) a ≤ Quotient.mk (orbitalSetoid f) b ↔
      orbitalRel f a b ∨ a ≤ b := by rfl

/-- If `⟦a⟧ < ⟦b⟧` in `Orbital f`, then `a < b` in `α`. -/
theorem lt_of_mk_lt_mk [LinearOrder α] {f : α ≃o α} {a b : α}
    (h : Quotient.mk (orbitalSetoid f) a < Quotient.mk (orbitalSetoid f) b) : a < b := h.2

/-- If `X < Y` in `Orbital f`, every element of `X` is strictly less than every element of `Y`. -/
theorem lt_of_mem_of_lt [LinearOrder α] {f : α ≃o α} {X Y : Orbital f}
    (hXY : X < Y) {a b : α} (ha : a ∈ X) (hb : b ∈ Y) : a < b := by
  rw [mem_orbital_iff] at ha hb; rw [← ha, ← hb] at hXY; exact lt_of_mk_lt_mk hXY

/-- The quotient projection `a ↦ ⟦a⟧` onto `Orbital f` is monotone. -/
theorem mk_le_mk_of_le [LinearOrder α] (f : α ≃o α) {a b : α} (h : a ≤ b) :
    Quotient.mk (orbitalSetoid f) a ≤ Quotient.mk (orbitalSetoid f) b := Or.inr h

/-! ### Support and nontrivial orbitals -/

/-- The support of an order automorphism `f : α ≃o α` is the set of points not fixed by `f`. -/
def support [LE α] (f : α ≃o α) : Set α := {a : α | f a ≠ a}

/-- A point belongs to `support f` iff it is moved by `f`. -/
@[simp, grind =]
theorem mem_support_iff [LE α] (f : α ≃o α) (a : α) : a ∈ support f ↔ f a ≠ a := by rfl

/-- The identity order automorphism has empty support. -/
@[simp]
theorem support_one [LE α] : support (1 : α ≃o α) = ∅ := by ext a; simp

/-- An order automorphism and its inverse have the same support. -/
@[simp]
theorem support_inv [LE α] (f : α ≃o α) : support f⁻¹ = support f := by
  ext a; simp only [mem_support_iff, ne_eq]
  refine ⟨fun h ha ↦ h ?_, fun h ha ↦ h ?_⟩
  · have h1 := congrArg (fun x ↦ f⁻¹ x) ha; rw [RelIso.inv_apply_self] at h1; exact h1.symm
  · have h1 := congrArg (fun x ↦ f x) ha; rw [RelIso.apply_inv_self] at h1; exact h1.symm

/-- Conjugating `f` by `g` translates `support f` by the image under `g`. -/
theorem support_conj [LE α] (f g : α ≃o α) :
    support (g * f * g⁻¹) = g '' support f := by
  ext a; simp only [mem_support_iff, RelIso.mul_apply, Set.mem_image]
  refine ⟨fun h ↦ ⟨g⁻¹ a, fun heq ↦ h (by rw [heq, RelIso.apply_inv_self]),
    RelIso.apply_inv_self g a⟩, ?_⟩
  rintro ⟨b, hb, rfl⟩ heq; rw [RelIso.inv_apply_self] at heq; exact hb (g.injective heq)

/-- The support of a composition `f * g` is contained in `support f ∪ support g`. -/
theorem support_mul_subset [LE α] (f g : α ≃o α) :
    support (f * g) ⊆ support f ∪ support g := by
  intro a ha
  by_cases hg : g a = a
  · exact Or.inl (by simpa [mem_support_iff, RelIso.mul_apply, hg] using ha)
  · exact Or.inr hg

/-- The support of `f` is empty iff `f = 1`. -/
theorem support_eq_empty_iff [LE α] (f : α ≃o α) : support f = ∅ ↔ f = 1 := by
  rw [Set.eq_empty_iff_forall_notMem]
  exact ⟨fun h ↦ by ext x; exact not_ne_iff.mp (h x), by rintro rfl a ha; exact ha rfl⟩

/-- Two order automorphisms with disjoint supports commute. -/
theorem disjoint_support_commute [LE α] {f g : α ≃o α}
    (h : Disjoint (support f) (support g)) : Commute f g := by
  ext a; change f (g a) = g (f a)
  by_cases ha : a ∈ support g
  · have haf : f a = a := not_ne_iff.mp (Set.disjoint_right.mp h ha)
    have hga : g a ∉ support f := fun hmem ↦
      ha (g.injective (not_ne_iff.mp (Set.disjoint_left.mp h hmem)))
    rw [haf, not_ne_iff.mp hga]
  · have hag : g a = a := not_ne_iff.mp ha
    have hfa : f a ∉ support g := fun hmem ↦
      ha (by simpa [f.injective (not_ne_iff.mp (Set.disjoint_right.mp h hmem))] using hmem)
    rw [hag, not_ne_iff.mp hfa]

/-- The subtype of nontrivial orbitals of `f : α ≃o α` (those of parity `.pos` or `.neg`). -/
abbrev NontrivialOrbital [LinearOrder α] (f : α ≃o α) : Type _ :=
  {X : Orbital f // orbitalParity f X ≠ .zero}

/-- A point lies in `support f` iff its orbital has nonzero parity. -/
theorem mem_support_iff_parity_ne_zero [LinearOrder α] (f : α ≃o α) (a : α) :
    a ∈ support f ↔ orbitalParity f ⟦a⟧ ≠ .zero := by
  rw [mem_support_iff, not_iff_not]
  exact ⟨fun h ↦ orbitalParity_eq_zero_iff_exists.mpr ⟨a, rfl, h⟩,
    fun h ↦ orbitalParity_eq_zero_iff.mp h a rfl⟩

end Orbitals

/-! ### Orbital restrictions and positive/negative decomposition -/

section RestrictOrbitals

variable {α : Type*} [LinearOrder α]

private lemma restrictOrbitals_strictMono (f : α ≃o α)
    (P : Orbital f → Prop) [DecidablePred P] :
    StrictMono (fun a ↦ if P ⟦a⟧ then f a else a) := by
  intro a b hab
  by_cases ha : P ⟦a⟧ <;> by_cases hb : P ⟦b⟧
  · simp only [ha, ↓reduceIte, hb]; exact f.strictMono hab
  · simp only [ha, ↓reduceIte, hb]; by_contra! hba
    have hmem : b ∈ (Quotient.mk (orbitalSetoid f) a : Orbital f) :=
      mem_orbital_of_le rfl (by simp) hab.le hba
    rw [mem_orbital_iff] at hmem; exact hb (hmem ▸ ha)
  · simp only [ha, ↓reduceIte, hb]; by_contra! hba
    have hmem : a ∈ (Quotient.mk (orbitalSetoid f) b : Orbital f) :=
      mem_orbital_of_le (by simp) rfl hba hab.le
    rw [mem_orbital_iff] at hmem; exact ha (hmem ▸ hb)
  · simp only [ha, ↓reduceIte, hb]; exact hab

/-- Restrict an order automorphism `f : α ≃o α` to the union of orbitals satisfying `P`,
fixing all other points. -/
def restrictOrbitals (f : α ≃o α) (P : Orbital f → Prop) [DecidablePred P] : α ≃o α where
  toFun a := if P ⟦a⟧ then f a else a
  invFun a := if P ⟦a⟧ then f⁻¹ a else a
  left_inv a := by by_cases ha : P ⟦a⟧ <;> simp [ha]
  right_inv a := by by_cases ha : P ⟦a⟧ <;> simp [ha]
  map_rel_iff' := by exact (restrictOrbitals_strictMono f P).le_iff_le

/-- Pointwise formula for `restrictOrbitals f P`. -/
theorem restrictOrbitals_apply (f : α ≃o α) (P : Orbital f → Prop) [DecidablePred P] (a : α) :
    restrictOrbitals f P a = if P ⟦a⟧ then f a else a := by rfl

/-- On orbitals satisfying `P`, `restrictOrbitals f P` agrees with `f`. -/
@[simp]
theorem restrictOrbitals_apply_of_mem {f : α ≃o α} {P : Orbital f → Prop} [DecidablePred P]
    {a : α} (ha : P ⟦a⟧) : restrictOrbitals f P a = f a := by simp [restrictOrbitals_apply, ha]

/-- Outside orbitals satisfying `P`, `restrictOrbitals f P` acts as the identity. -/
@[simp]
theorem restrictOrbitals_apply_of_notMem {f : α ≃o α} {P : Orbital f → Prop} [DecidablePred P]
    {a : α} (ha : ¬ P ⟦a⟧) : restrictOrbitals f P a = a := by simp [restrictOrbitals_apply, ha]

/-- Pointwise formula for `(restrictOrbitals f P)⁻¹`. -/
theorem restrictOrbitals_symm_apply (f : α ≃o α) (P : Orbital f → Prop) [DecidablePred P]
    (a : α) : (restrictOrbitals f P)⁻¹ a = if P ⟦a⟧ then f⁻¹ a else a := by rfl

/-- On orbitals satisfying `P`, `(restrictOrbitals f P)⁻¹` agrees with `f⁻¹`. -/
@[simp]
theorem restrictOrbitals_symm_apply_of_mem {f : α ≃o α} {P : Orbital f → Prop}
    [DecidablePred P] {a : α} (ha : P ⟦a⟧) : (restrictOrbitals f P)⁻¹ a = f⁻¹ a := by
  simp [restrictOrbitals_symm_apply, ha]

/-- Outside orbitals satisfying `P`, `(restrictOrbitals f P)⁻¹` acts as the identity. -/
@[simp]
theorem restrictOrbitals_symm_apply_of_notMem {f : α ≃o α} {P : Orbital f → Prop}
    [DecidablePred P] {a : α} (ha : ¬ P ⟦a⟧) : (restrictOrbitals f P)⁻¹ a = a := by
  simp [restrictOrbitals_symm_apply, ha]

/-- Canonical order isomorphism between the orbitals of `f` and the orbitals of `f⁻¹`. -/
def orbitalOrderIsoInv (f : α ≃o α) : Orbital f ≃o Orbital f⁻¹ where
  toFun := Quotient.map' id fun a b h ↦ (orbitalRel_inv_iff f a b).mpr h
  invFun := Quotient.map' id fun a b h ↦ (orbitalRel_inv_iff f a b).mp h
  left_inv X := by obtain ⟨a, rfl⟩ := Quotient.exists_rep X; rfl
  right_inv X := by obtain ⟨a, rfl⟩ := Quotient.exists_rep X; rfl
  map_rel_iff' {X Y} := by
    obtain ⟨a, rfl⟩ := Quotient.exists_rep X; obtain ⟨b, rfl⟩ := Quotient.exists_rep Y
    change (⟦a⟧ : Orbital f⁻¹) ≤ ⟦b⟧ ↔ (⟦a⟧ : Orbital f) ≤ ⟦b⟧
    simp only [mk_le_mk_iff, orbitalRel_inv_iff]

/-- `orbitalOrderIsoInv f` maps the orbital `⟦a⟧` of `f` to the orbital `⟦a⟧` of `f⁻¹`. -/
@[simp]
theorem orbitalOrderIsoInv_mk (f : α ≃o α) (a : α) :
    orbitalOrderIsoInv f (Quotient.mk (orbitalSetoid f) a) =
      Quotient.mk (orbitalSetoid f⁻¹) a := by rfl

/-- Inversion commutes with orbital restriction via `orbitalOrderIsoInv`. -/
theorem restrictOrbitals_inv (f : α ≃o α) (P : Orbital f → Prop) [DecidablePred P] :
    (restrictOrbitals f P)⁻¹ =
      restrictOrbitals f⁻¹ (fun X ↦ P ((orbitalOrderIsoInv f).symm X)) := by ext a; rfl

/-- The support of `restrictOrbitals f P` is `{a | P ⟦a⟧} ∩ support f`. -/
theorem support_restrictOrbitals (f : α ≃o α) (P : Orbital f → Prop) [DecidablePred P] :
    support (restrictOrbitals f P) = {a : α | P ⟦a⟧} ∩ support f := by
  ext a; by_cases ha : P ⟦a⟧ <;> simp [mem_support_iff, ha]

/-- Membership characterization for `support (restrictOrbitals f P)`. -/
theorem mem_support_restrictOrbitals_iff (f : α ≃o α) (P : Orbital f → Prop)
    [DecidablePred P] (a : α) :
    a ∈ support (restrictOrbitals f P) ↔ P ⟦a⟧ ∧ a ∈ support f := by
  rw [support_restrictOrbitals]; rfl

/-- Restrictions of `f` to disjoint orbital predicates commute. -/
theorem commute_restrictOrbitals (f : α ≃o α) {P Q : Orbital f → Prop}
    [DecidablePred P] [DecidablePred Q] (hPQ : Disjoint P Q) :
    Commute (restrictOrbitals f P) (restrictOrbitals f Q) := by
  refine disjoint_support_commute (Set.disjoint_left.mpr fun a haP haQ ↦ ?_)
  rw [mem_support_restrictOrbitals_iff] at haP haQ
  exact (hPQ (fun _ h ↦ h.1) (fun _ h ↦ h.2) : (fun X ↦ P X ∧ Q X) ≤ ⊥) ⟦a⟧ ⟨haP.1, haQ.1⟩

/-- An order automorphism factors as `restrictOrbitals f P * restrictOrbitals f Pᶜ`. -/
@[simp]
theorem mul_restrictOrbitals_compl (f : α ≃o α) (P : Orbital f → Prop) [DecidablePred P]
    [DecidablePred Pᶜ] : restrictOrbitals f P * restrictOrbitals f Pᶜ = f := by
  ext a; change restrictOrbitals f P (restrictOrbitals f Pᶜ a) = f a
  by_cases ha : P ⟦a⟧
  · have hac : ¬ Pᶜ ⟦a⟧ := not_not.mpr ha
    rw [restrictOrbitals_apply_of_notMem hac, restrictOrbitals_apply_of_mem ha]
  · have hac : Pᶜ ⟦a⟧ := ha
    rw [restrictOrbitals_apply_of_mem hac,
      restrictOrbitals_apply_of_notMem (by simpa [mk_apply] using ha)]

/-- An order automorphism factors as `restrictOrbitals f Pᶜ * restrictOrbitals f P`. -/
@[simp]
theorem restrictOrbitals_compl_mul (f : α ≃o α) (P : Orbital f → Prop) [DecidablePred P]
    [DecidablePred Pᶜ] : restrictOrbitals f Pᶜ * restrictOrbitals f P = f := by
  rw [← (commute_restrictOrbitals f disjoint_compl_right).eq, mul_restrictOrbitals_compl]

private lemma zpow_restrictOrbitals_of_mem {f : α ≃o α} {P : Orbital f → Prop}
    [DecidablePred P] {a : α} (ha : P ⟦a⟧) (m : ℤ) :
    (restrictOrbitals f P ^ m) a = (f ^ m) a := by
  have hnat : ∀ k : ℕ, (restrictOrbitals f P ^ k) a = (f ^ k) a := by
    intro k; induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', RelIso.mul_apply, ih, pow_succ', RelIso.mul_apply]
      exact restrictOrbitals_apply_of_mem (by simpa [← zpow_natCast] using ha)
  have hinv_nat : ∀ k : ℕ, ((restrictOrbitals f P)⁻¹ ^ k) a = (f⁻¹ ^ k) a := by
    intro k; induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', RelIso.mul_apply, ih, pow_succ', RelIso.mul_apply]
      have heq : (f⁻¹ ^ k) a = (f ^ (-(k : ℤ))) a := by rw [inv_pow, ← zpow_natCast, ← zpow_neg]
      exact restrictOrbitals_symm_apply_of_mem (by rw [heq, mk_zpow_apply]; exact ha)
  cases m with
  | ofNat k => simpa using hnat k
  | negSucc k => rw [zpow_negSucc, ← inv_pow, zpow_negSucc, ← inv_pow]; exact hinv_nat (k + 1)

private lemma orbitalRel_restrictOrbitals_iff_of_mem {f : α ≃o α} {P : Orbital f → Prop}
    [DecidablePred P] {a : α} (ha : P ⟦a⟧) (b : α) :
    orbitalRel (restrictOrbitals f P) a b ↔ orbitalRel f a b := by
  simp only [orbitalRel, zpow_restrictOrbitals_of_mem ha]

private lemma mem_of_orbitalParity_restrictOrbitals_ne_zero {f : α ≃o α}
    {P : Orbital f → Prop} [DecidablePred P] {a : α}
    (ha : orbitalParity (restrictOrbitals f P) ⟦a⟧ ≠ .zero) : P ⟦a⟧ := by
  by_contra hnot
  exact ha (orbitalParity_eq_zero_iff_exists.mpr ⟨a, rfl, restrictOrbitals_apply_of_notMem hnot⟩)

private lemma orbitalParity_restrictOrbitals_ne_zero_iff {f : α ≃o α}
    {P : Orbital f → Prop} [DecidablePred P] {a : α} (ha : P ⟦a⟧) :
    orbitalParity (restrictOrbitals f P) ⟦a⟧ ≠ .zero ↔ orbitalParity f ⟦a⟧ ≠ .zero := by
  rw [← mem_support_iff_parity_ne_zero, ← mem_support_iff_parity_ne_zero,
    mem_support_restrictOrbitals_iff]
  simp [ha]

/-- Canonical bijection between nontrivial orbitals of `f` satisfying `P` and nontrivial
orbitals of `restrictOrbitals f P`. -/
noncomputable def orbitalRestrictOrbitalsEquiv (f : α ≃o α) (P : Orbital f → Prop)
    [DecidablePred P] :
    {X : Orbital f // P X ∧ orbitalParity f X ≠ .zero} ≃
      NontrivialOrbital (restrictOrbitals f P) where
  toFun X :=
    ⟨⟦Quotient.out X.1⟧, by
      have hPa : P ⟦Quotient.out X.1⟧ := by simpa [Quotient.out_eq] using X.2.1
      have hne : orbitalParity f ⟦Quotient.out X.1⟧ ≠ .zero := by
        simpa [Quotient.out_eq] using X.2.2
      exact (orbitalParity_restrictOrbitals_ne_zero_iff hPa).mpr hne⟩
  invFun Y :=
    ⟨⟦Quotient.out Y.1⟧, by
      have hY : orbitalParity (restrictOrbitals f P) ⟦Quotient.out Y.1⟧ ≠ .zero := by
        simpa [Quotient.out_eq] using Y.2
      have hPa : P ⟦Quotient.out Y.1⟧ := mem_of_orbitalParity_restrictOrbitals_ne_zero hY
      exact ⟨hPa, (orbitalParity_restrictOrbitals_ne_zero_iff hPa).mp hY⟩⟩
  left_inv X := by
    rcases X with ⟨X, hPX, hne⟩; apply Subtype.ext
    set a : α := Quotient.out X
    have ha : (⟦a⟧ : Orbital f) = X := Quotient.out_eq X
    have hPa : P ⟦a⟧ := ha ▸ hPX
    set b : α := Quotient.out (⟦a⟧ : Orbital (restrictOrbitals f P))
    have hb_rel : orbitalRel (restrictOrbitals f P) b a :=
      Quotient.exact (Quotient.out_eq (⟦a⟧ : Orbital (restrictOrbitals f P)))
    have hba : orbitalRel f b a :=
      orbitalRel_symm f ((orbitalRel_restrictOrbitals_iff_of_mem hPa b).mp
        (orbitalRel_symm _ hb_rel))
    exact (Quotient.sound hba).trans ha
  right_inv Y := by
    rcases Y with ⟨Y, hY⟩; apply Subtype.ext
    set a : α := Quotient.out Y
    have ha : (⟦a⟧ : Orbital (restrictOrbitals f P)) = Y := Quotient.out_eq Y
    have hPa : P ⟦a⟧ := mem_of_orbitalParity_restrictOrbitals_ne_zero (ha ▸ hY)
    set b : α := Quotient.out (⟦a⟧ : Orbital f)
    have hb_rel : orbitalRel f b a := Quotient.exact (Quotient.out_eq (⟦a⟧ : Orbital f))
    have hba : orbitalRel (restrictOrbitals f P) b a :=
      orbitalRel_symm _ ((orbitalRel_restrictOrbitals_iff_of_mem hPa b).mpr
        (orbitalRel_symm f hb_rel))
    exact (Quotient.sound hba).trans ha

/-! ### Positive and negative parts -/

/-- The positive part of `f : α ≃o α`, acting as `f` on positive orbitals and as the identity
elsewhere. -/
def posPart (f : α ≃o α) : α ≃o α :=
  restrictOrbitals f (fun X ↦ orbitalParity f X = .pos)

/-- The negative part of `f : α ≃o α`, acting as `f` on negative orbitals and as the identity
elsewhere. -/
def negPart (f : α ≃o α) : α ≃o α :=
  restrictOrbitals f (fun X ↦ orbitalParity f X = .neg)

/-- Definitional unfolding of `PaperLib.OrderIso.posPart`. -/
theorem posPart_def (f : α ≃o α) :
    posPart f = restrictOrbitals f (fun X ↦ orbitalParity f X = .pos) := by rfl

/-- Definitional unfolding of `PaperLib.OrderIso.negPart`. -/
theorem negPart_def (f : α ≃o α) :
    negPart f = restrictOrbitals f (fun X ↦ orbitalParity f X = .neg) := by rfl

/-- A point belongs to `support (posPart f)` iff `a < f a`. -/
theorem mem_support_posPart_iff (f : α ≃o α) (a : α) :
    a ∈ support (posPart f) ↔ a < f a := by
  rw [posPart_def, mem_support_restrictOrbitals_iff]
  exact ⟨fun ⟨h, _⟩ ↦ orbitalParity_eq_pos_iff.mp h a rfl,
    fun ha ↦ ⟨orbitalParity_eq_pos_iff_exists.mpr ⟨a, rfl, ha⟩, ne_of_gt ha⟩⟩

/-- A point belongs to `support (negPart f)` iff `f a < a`. -/
theorem mem_support_negPart_iff (f : α ≃o α) (a : α) :
    a ∈ support (negPart f) ↔ f a < a := by
  rw [negPart_def, mem_support_restrictOrbitals_iff]
  exact ⟨fun ⟨h, _⟩ ↦ orbitalParity_eq_neg_iff.mp h a rfl,
    fun ha ↦ ⟨orbitalParity_eq_neg_iff_exists.mpr ⟨a, rfl, ha⟩, ne_of_lt ha⟩⟩

/-- The positive and negative parts of `f` have disjoint supports. -/
theorem disjoint_support_posPart_negPart (f : α ≃o α) :
    Disjoint (support (posPart f)) (support (negPart f)) := by
  rw [Set.disjoint_left]; intro a hpos hneg
  exact ((mem_support_posPart_iff f a).mp hpos).asymm ((mem_support_negPart_iff f a).mp hneg)

/-- The positive and negative parts of `f` commute. -/
theorem commute_posPart_negPart (f : α ≃o α) : Commute (posPart f) (negPart f) :=
  disjoint_support_commute (disjoint_support_posPart_negPart f)

/-- Every order automorphism factors as `posPart f * negPart f`. -/
@[simp]
theorem posPart_mul_negPart (f : α ≃o α) : posPart f * negPart f = f := by
  ext a; change posPart f (negPart f a) = f a
  rcases lt_trichotomy a (f a) with ha | ha | ha
  · have hneg : orbitalParity f ⟦a⟧ ≠ .neg :=
      fun h ↦ ha.asymm (orbitalParity_eq_neg_iff.mp h a rfl)
    have hpos : orbitalParity f ⟦a⟧ = .pos :=
      orbitalParity_eq_pos_iff_exists.mpr ⟨a, rfl, ha⟩
    rw [negPart_def, restrictOrbitals_apply_of_notMem hneg,
      posPart_def, restrictOrbitals_apply_of_mem hpos]
  · have hneg : orbitalParity f ⟦a⟧ ≠ .neg :=
      fun h ↦ (orbitalParity_eq_neg_iff.mp h a rfl).ne ha.symm
    have hpos : orbitalParity f ⟦a⟧ ≠ .pos :=
      fun h ↦ (orbitalParity_eq_pos_iff.mp h a rfl).ne ha
    rw [negPart_def, restrictOrbitals_apply_of_notMem hneg,
      posPart_def, restrictOrbitals_apply_of_notMem hpos, ← ha]
  · have hneg : orbitalParity f ⟦a⟧ = .neg :=
      orbitalParity_eq_neg_iff_exists.mpr ⟨a, rfl, ha⟩
    have hpos : orbitalParity f ⟦f a⟧ ≠ .pos := fun h ↦
      ha.asymm (orbitalParity_eq_pos_iff.mp (by simpa [mk_apply] using h) a rfl)
    rw [negPart_def, restrictOrbitals_apply_of_mem hneg,
      posPart_def, restrictOrbitals_apply_of_notMem hpos]

/-- Every order automorphism factors as `negPart f * posPart f`. -/
@[simp]
theorem negPart_mul_posPart (f : α ≃o α) : negPart f * posPart f = f := by
  rw [← (commute_posPart_negPart f).eq, posPart_mul_negPart]

private lemma orbitalParity_conj_apply {f g : α ≃o α} (h : Commute f g) (a : α) :
    orbitalParity f ⟦g a⟧ = orbitalParity f ⟦a⟧ := by
  have hfg : ∀ x, f (g x) = g (f x) := DFunLike.congr_fun h.eq
  simp only [orbitalParity_mk, hfg, g.lt_iff_lt]

/-- Any order automorphism commuting with `f` commutes with `posPart f`. -/
theorem commute_posPart_of_commute {f g : α ≃o α} (h : Commute f g) :
    Commute (posPart f) g := by
  ext a; change posPart f (g a) = g (posPart f a)
  have hfg : f (g a) = g (f a) := DFunLike.congr_fun h.eq a
  by_cases ha : orbitalParity f ⟦a⟧ = .pos
  · have hga : orbitalParity f ⟦g a⟧ = .pos := (orbitalParity_conj_apply h a).trans ha
    rw [posPart_def, restrictOrbitals_apply_of_mem hga, restrictOrbitals_apply_of_mem ha, hfg]
  · have hga : orbitalParity f ⟦g a⟧ ≠ .pos := by rwa [orbitalParity_conj_apply h a]
    rw [posPart_def, restrictOrbitals_apply_of_notMem hga, restrictOrbitals_apply_of_notMem ha]

/-- Any order automorphism commuting with `f` commutes with `negPart f`. -/
theorem commute_negPart_of_commute {f g : α ≃o α} (h : Commute f g) :
    Commute (negPart f) g := by
  ext a; change negPart f (g a) = g (negPart f a)
  have hfg : f (g a) = g (f a) := DFunLike.congr_fun h.eq a
  by_cases ha : orbitalParity f ⟦a⟧ = .neg
  · have hga : orbitalParity f ⟦g a⟧ = .neg := (orbitalParity_conj_apply h a).trans ha
    rw [negPart_def, restrictOrbitals_apply_of_mem hga, restrictOrbitals_apply_of_mem ha, hfg]
  · have hga : orbitalParity f ⟦g a⟧ ≠ .neg := by rwa [orbitalParity_conj_apply h a]
    rw [negPart_def, restrictOrbitals_apply_of_notMem hga, restrictOrbitals_apply_of_notMem ha]

/-- Commuting order automorphisms have commuting positive parts. -/
theorem commute_posPart_posPart_of_commute {f g : α ≃o α} (h : Commute f g) :
    Commute (posPart f) (posPart g) :=
  (commute_posPart_of_commute (commute_posPart_of_commute h).symm).symm

/-- Commuting order automorphisms have commuting negative parts. -/
theorem commute_negPart_negPart_of_commute {f g : α ≃o α} (h : Commute f g) :
    Commute (negPart f) (negPart g) :=
  (commute_negPart_of_commute (commute_negPart_of_commute h).symm).symm

end RestrictOrbitals

/-! ### Bumps, coterminal elements, and cofinal elements -/

section BumpsCoterminalCofinal

variable {α : Type*} [LinearOrder α]

/-- An order automorphism `f : α ≃o α` is a bump if it has a unique nontrivial orbital. -/
def IsBump (f : α ≃o α) : Prop :=
  Nonempty (NontrivialOrbital f) ∧ Subsingleton (NontrivialOrbital f)

/-- Definitional unfolding of `PaperLib.OrderIso.IsBump`. -/
theorem isBump_def (f : α ≃o α) :
    IsBump f ↔ Nonempty (NontrivialOrbital f) ∧ Subsingleton (NontrivialOrbital f) := by rfl

/-- An order automorphism is a bump iff it has a unique orbital of nonzero parity. -/
theorem isBump_iff_existsUnique (f : α ≃o α) :
    IsBump f ↔ ∃! X : Orbital f, orbitalParity f X ≠ .zero := by
  constructor
  · rintro ⟨⟨X, hX⟩, _⟩
    exact ⟨X, hX, fun Y hY ↦
      congrArg Subtype.val (Subsingleton.elim (⟨Y, hY⟩ : NontrivialOrbital f) ⟨X, hX⟩)⟩
  · rintro ⟨X, hX, huniq⟩
    exact ⟨⟨X, hX⟩, ⟨fun ⟨Y, hY⟩ ⟨Z, hZ⟩ ↦ Subtype.ext ((huniq Y hY).trans (huniq Z hZ).symm)⟩⟩

/-- No bump is equal to the identity automorphism. -/
theorem IsBump.ne_one {f : α ≃o α} (hf : IsBump f) : f ≠ 1 := by
  rintro rfl
  obtain ⟨⟨X, hX⟩⟩ := hf.1
  obtain ⟨a, rfl⟩ := Quotient.exists_rep X
  exact hX (orbitalParity_eq_zero_iff_exists.mpr ⟨a, rfl, rfl⟩)

private lemma orbitalParity_inv_mk (f : α ≃o α) (a : α) :
    orbitalParity f⁻¹ ⟦a⟧ =
      match orbitalParity f ⟦a⟧ with
      | .pos => .neg
      | .neg => .pos
      | .zero => .zero := by
  rcases lt_trichotomy a (f a) with ha | ha | ha
  · have hinv : f⁻¹ a < a := by simpa using f⁻¹.strictMono ha
    have hnot : ¬ (a < f⁻¹ a) := hinv.not_gt
    simp only [orbitalParity_mk, ha, ↓reduceIte, hnot, hinv]
  · have hinv : f⁻¹ a = a := by simpa using congrArg (fun x ↦ f⁻¹ x) ha
    simp only [orbitalParity_mk, ← ha, hinv, lt_self_iff_false, ↓reduceIte]
  · have hinv : a < f⁻¹ a := by simpa using f⁻¹.strictMono ha
    have hnot : ¬ (a < f a) := ha.not_gt
    simp only [orbitalParity_mk, hnot, ↓reduceIte, ha, hinv]

/-- Canonical equivalence between nontrivial orbitals of `f` and nontrivial orbitals of `f⁻¹`. -/
noncomputable def nontrivialOrbitalInv (f : α ≃o α) :
    NontrivialOrbital f ≃ NontrivialOrbital f⁻¹ where
  toFun X := ⟨orbitalOrderIsoInv f X.1, by
    rcases X with ⟨X, hX⟩
    obtain ⟨a, rfl⟩ := Quotient.exists_rep X
    change orbitalParity f⁻¹ ⟦a⟧ ≠ .zero
    rw [orbitalParity_inv_mk]
    cases h : orbitalParity f ⟦a⟧ <;> simp_all⟩
  invFun Y := ⟨(orbitalOrderIsoInv f).symm Y.1, by
    rcases Y with ⟨Y, hY⟩
    obtain ⟨a, rfl⟩ := Quotient.exists_rep Y
    change orbitalParity f ⟦a⟧ ≠ .zero
    have hY' : orbitalParity f⁻¹ ⟦a⟧ ≠ .zero := hY
    rw [orbitalParity_inv_mk] at hY'
    cases h : orbitalParity f ⟦a⟧ <;> simp_all⟩
  left_inv X := by rcases X with ⟨X, hX⟩; obtain ⟨a, rfl⟩ := Quotient.exists_rep X; rfl
  right_inv Y := by rcases Y with ⟨Y, hY⟩; obtain ⟨a, rfl⟩ := Quotient.exists_rep Y; rfl

/-- The inverse of a bump is a bump. -/
theorem IsBump.inv {f : α ≃o α} (hf : IsBump f) : IsBump f⁻¹ :=
  ⟨(nontrivialOrbitalInv f).nonempty_congr.mp hf.1,
   (nontrivialOrbitalInv f).subsingleton_congr.mp hf.2⟩

private lemma conj_zpow_apply (f g : α ≃o α) (m : ℤ) (a : α) :
    ((g * f * g⁻¹) ^ m) (g a) = g ((f ^ m) a) := by
  have hnat : ∀ k : ℕ, ((g * f * g⁻¹) ^ k) (g a) = g ((f ^ k) a) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', RelIso.mul_apply, ih, pow_succ', RelIso.mul_apply]
      simp [RelIso.mul_apply]
  have hinv_nat : ∀ k : ℕ, ((g * f * g⁻¹)⁻¹ ^ k) (g a) = g ((f⁻¹ ^ k) a) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', RelIso.mul_apply, ih, pow_succ', RelIso.mul_apply]
      have hinv : (g * f * g⁻¹)⁻¹ = g * f⁻¹ * g⁻¹ := by simp [mul_assoc]
      rw [hinv]
      simp [RelIso.mul_apply]
  cases m with
  | ofNat k => simpa using hnat k
  | negSucc k =>
    rw [zpow_negSucc, ← inv_pow, zpow_negSucc, ← inv_pow]
    exact hinv_nat (k + 1)

private lemma orbitalRel_conj_iff (f g : α ≃o α) (a b : α) :
    orbitalRel (g * f * g⁻¹) (g a) (g b) ↔ orbitalRel f a b := by
  simp only [orbitalRel, conj_zpow_apply, g.le_iff_le]

private lemma orbitalParity_conj_mk (f g : α ≃o α) (a : α) :
    orbitalParity (g * f * g⁻¹) ⟦g a⟧ = orbitalParity f ⟦a⟧ := by
  simp [orbitalParity_mk, RelIso.mul_apply, RelIso.inv_apply_self, g.lt_iff_lt]

/-- Canonical equivalence between nontrivial orbitals of `f` and `g * f * g⁻¹`. -/
def nontrivialOrbitalConj (f g : α ≃o α) :
    NontrivialOrbital f ≃ NontrivialOrbital (g * f * g⁻¹) where
  toFun X :=
    ⟨Quotient.map' g (by intro a b h; exact (orbitalRel_conj_iff f g a b).mpr h) X.1,
    by
      rcases X with ⟨X, hX⟩
      obtain ⟨a, rfl⟩ := Quotient.exists_rep X
      change orbitalParity (g * f * g⁻¹) ⟦g a⟧ ≠ .zero
      rwa [orbitalParity_conj_mk]⟩
  invFun Y :=
    ⟨Quotient.map' (fun x ↦ g⁻¹ x) (by
        intro a b h
        change orbitalRel (g * f * g⁻¹) a b at h
        have h' : orbitalRel (g * f * g⁻¹) (g (g⁻¹ a)) (g (g⁻¹ b)) := by
          simpa [RelIso.apply_inv_self] using h
        exact (orbitalRel_conj_iff f g (g⁻¹ a) (g⁻¹ b)).mp h') Y.1,
    by
      rcases Y with ⟨Y, hY⟩
      obtain ⟨a, rfl⟩ := Quotient.exists_rep Y
      change orbitalParity f ⟦g⁻¹ a⟧ ≠ .zero
      rw [← orbitalParity_conj_mk f g (g⁻¹ a), RelIso.apply_inv_self]
      exact hY⟩
  left_inv X := by
    rcases X with ⟨X, hX⟩
    obtain ⟨a, rfl⟩ := Quotient.exists_rep X
    apply Subtype.ext
    change (⟦g⁻¹ (g a)⟧ : Orbital f) = ⟦a⟧
    rw [RelIso.inv_apply_self]
  right_inv Y := by
    rcases Y with ⟨Y, hY⟩
    obtain ⟨a, rfl⟩ := Quotient.exists_rep Y
    apply Subtype.ext
    change (⟦g (g⁻¹ a)⟧ : Orbital (g * f * g⁻¹)) = ⟦a⟧
    rw [RelIso.apply_inv_self]

/-- Any conjugate of a bump is a bump. -/
theorem IsBump.conj {f : α ≃o α} (hf : IsBump f) (g : α ≃o α) : IsBump (g * f * g⁻¹) :=
  ⟨(nontrivialOrbitalConj f g).nonempty_congr.mp hf.1,
   (nontrivialOrbitalConj f g).subsingleton_congr.mp hf.2⟩

/-- Every bump equals either its positive part or its negative part. -/
theorem IsBump.posPart_or_negPart {f : α ≃o α} (hf : IsBump f) :
    f = posPart f ∨ f = negPart f := by
  obtain ⟨⟨X, hX⟩⟩ := hf.1
  have hsub := hf.2
  cases hp : orbitalParity f X
  · left; ext a
    by_cases ha : a ∈ support f
    · have ha' : orbitalParity f ⟦a⟧ ≠ .zero := (mem_support_iff_parity_ne_zero f a).mp ha
      have heq : (⟨⟦a⟧, ha'⟩ : NontrivialOrbital f) = ⟨X, hX⟩ := Subsingleton.elim _ _
      have hpar : orbitalParity f ⟦a⟧ = .pos :=
        (congrArg (orbitalParity f) (congrArg Subtype.val heq)).trans hp
      rw [posPart_def, restrictOrbitals_apply_of_mem hpar]
    · have hfa : f a = a := not_ne_iff.mp ha
      have hpar : orbitalParity f ⟦a⟧ ≠ .pos :=
        fun hpos ↦ ha ((mem_support_iff_parity_ne_zero f a).mpr (by simp [hpos]))
      rw [posPart_def, restrictOrbitals_apply_of_notMem hpar, hfa]
  · right; ext a
    by_cases ha : a ∈ support f
    · have ha' : orbitalParity f ⟦a⟧ ≠ .zero := (mem_support_iff_parity_ne_zero f a).mp ha
      have heq : (⟨⟦a⟧, ha'⟩ : NontrivialOrbital f) = ⟨X, hX⟩ := Subsingleton.elim _ _
      have hpar : orbitalParity f ⟦a⟧ = .neg :=
        (congrArg (orbitalParity f) (congrArg Subtype.val heq)).trans hp
      rw [negPart_def, restrictOrbitals_apply_of_mem hpar]
    · have hfa : f a = a := not_ne_iff.mp ha
      have hpar : orbitalParity f ⟦a⟧ ≠ .neg :=
        fun hneg ↦ ha ((mem_support_iff_parity_ne_zero f a).mpr (by simp [hneg]))
      rw [negPart_def, restrictOrbitals_apply_of_notMem hpar, hfa]
  · exact False.elim (hX hp)

/-- An order automorphism `f : α ≃o α` is coterminal if it moves every point strictly up or
moves every point strictly down. -/
def IsCoterminal (f : α ≃o α) : Prop :=
  (∀ a : α, a < f a) ∨ (∀ a : α, f a < a)

/-- Definitional unfolding of `PaperLib.OrderIso.IsCoterminal`. -/
theorem isCoterminal_def (f : α ≃o α) :
    IsCoterminal f ↔ (∀ a : α, a < f a) ∨ (∀ a : α, f a < a) := by rfl

/-- The inverse of a coterminal automorphism is coterminal. -/
theorem IsCoterminal.inv {f : α ≃o α} (hf : IsCoterminal f) : IsCoterminal f⁻¹ := by
  rcases hf with h | h
  · exact Or.inr fun a ↦ by simpa using f⁻¹.strictMono (h (f⁻¹ a))
  · exact Or.inl fun a ↦ by simpa using f⁻¹.strictMono (h (f⁻¹ a))

/-- Any conjugate of a coterminal automorphism is coterminal. -/
theorem IsCoterminal.conj {f : α ≃o α} (hf : IsCoterminal f) (g : α ≃o α) :
    IsCoterminal (g * f * g⁻¹) := by
  rcases hf with h | h
  · exact Or.inl fun a ↦ by simpa [RelIso.mul_apply] using g.strictMono (h (g⁻¹ a))
  · exact Or.inr fun a ↦ by simpa [RelIso.mul_apply] using g.strictMono (h (g⁻¹ a))

/-- A coterminal automorphism has full support `Set.univ`. -/
theorem IsCoterminal.support_eq_univ {f : α ≃o α} (hf : IsCoterminal f) :
    support f = (_root_.Set.univ : Set α) := by
  ext a; simp only [mem_support_iff, _root_.Set.mem_univ, iff_true]
  rcases hf with h | h
  · exact (h a).ne'
  · exact (h a).ne

/-- A coterminal automorphism on a nonempty linear order with at most one orbital is a bump. -/
theorem IsCoterminal.isBump_of_subsingleton_orbital [Nonempty α] {f : α ≃o α}
    (hf : IsCoterminal f) (hsub : Subsingleton (Orbital f)) : IsBump f := by
  obtain ⟨a₀⟩ := ‹Nonempty α›
  refine ⟨⟨⟨⟦a₀⟧, (mem_support_iff_parity_ne_zero f a₀).mp
    (by rw [hf.support_eq_univ]; trivial)⟩⟩, ⟨?_⟩⟩
  rintro ⟨X, _⟩ ⟨Y, _⟩
  exact Subtype.ext (Subsingleton.elim X Y)

/-- An order automorphism `f : ℚ ≃o ℚ` is cofinal if its support is an open half-line
`(-∞, a) ∩ ℚ` or `(a, ∞) ∩ ℚ` for some real number `a : ℝ`. -/
def IsCofinal (f : ℚ ≃o ℚ) : Prop :=
  ∃ a : ℝ, (support f = {q : ℚ | (q : ℝ) < a}) ∨ (support f = {q : ℚ | a < (q : ℝ)})

/-- Definitional unfolding of `PaperLib.OrderIso.IsCofinal`. -/
theorem isCofinal_def (f : ℚ ≃o ℚ) :
    IsCofinal f ↔
      ∃ a : ℝ, (support f = {q : ℚ | (q : ℝ) < a}) ∨ (support f = {q : ℚ | a < (q : ℝ)}) := by rfl

private lemma eq_of_support_eq_Iio {f : ℚ ≃o ℚ} {a₁ a₂ : ℝ}
    (h1 : support f = {q : ℚ | (q : ℝ) < a₁})
    (h2 : support f = {q : ℚ | (q : ℝ) < a₂}) : a₁ = a₂ := by
  rcases lt_trichotomy a₁ a₂ with hlt | rfl | hlt
  · obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hlt
    have hmem : q ∈ support f := by rw [h2]; exact hq2
    rw [h1] at hmem; exact False.elim (hq1.asymm hmem)
  · rfl
  · obtain ⟨q, hq2, hq1⟩ := exists_rat_btwn hlt
    have hmem : q ∈ support f := by rw [h1]; exact hq1
    rw [h2] at hmem; exact False.elim (hq2.asymm hmem)

private lemma eq_of_support_eq_Ioi {f : ℚ ≃o ℚ} {a₁ a₂ : ℝ}
    (h1 : support f = {q : ℚ | a₁ < (q : ℝ)})
    (h2 : support f = {q : ℚ | a₂ < (q : ℝ)}) : a₁ = a₂ := by
  rcases lt_trichotomy a₁ a₂ with hlt | rfl | hlt
  · obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hlt
    have hmem : q ∈ support f := by rw [h1]; exact hq1
    rw [h2] at hmem; exact False.elim (hq2.asymm hmem)
  · rfl
  · obtain ⟨q, hq2, hq1⟩ := exists_rat_btwn hlt
    have hmem : q ∈ support f := by rw [h2]; exact hq2
    rw [h1] at hmem; exact False.elim (hq1.asymm hmem)

private lemma false_of_support_eq_Iio_of_eq_Ioi {f : ℚ ≃o ℚ} {a₁ a₂ : ℝ}
    (h1 : support f = {q : ℚ | (q : ℝ) < a₁})
    (h2 : support f = {q : ℚ | a₂ < (q : ℝ)}) : False := by
  obtain ⟨q, hq⟩ := exists_rat_gt (max a₁ a₂)
  have hmem : q ∈ support f := by rw [h2]; exact lt_of_le_of_lt (le_max_right a₁ a₂) hq
  rw [h1] at hmem
  exact (lt_of_le_of_lt (le_max_left a₁ a₂) hq).asymm hmem

/-- Uniqueness of the real endpoint witnessing `IsCofinal f`. -/
theorem isCofinal_unique {f : ℚ ≃o ℚ} {a₁ a₂ : ℝ}
    (h1 : (support f = {q : ℚ | (q : ℝ) < a₁}) ∨ (support f = {q : ℚ | a₁ < (q : ℝ)}))
    (h2 : (support f = {q : ℚ | (q : ℝ) < a₂}) ∨ (support f = {q : ℚ | a₂ < (q : ℝ)})) :
    a₁ = a₂ := by
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
  · exact eq_of_support_eq_Iio h1 h2
  · exact False.elim (false_of_support_eq_Iio_of_eq_Ioi h1 h2)
  · exact False.elim (false_of_support_eq_Iio_of_eq_Ioi h2 h1)
  · exact eq_of_support_eq_Ioi h1 h2

/-- The unique real endpoint `a : ℝ` of the half-line support of a cofinal order automorphism
`f : ℚ ≃o ℚ`. -/
noncomputable def cofinalEndpoint (f : ℚ ≃o ℚ) (hf : IsCofinal f) : ℝ :=
  Classical.choose hf

/-- The support of a cofinal automorphism of `ℚ` is an open ray bounded by `cofinalEndpoint`. -/
theorem cofinalEndpoint_spec (f : ℚ ≃o ℚ) (hf : IsCofinal f) :
    (support f = {q : ℚ | (q : ℝ) < cofinalEndpoint f hf}) ∨
      (support f = {q : ℚ | cofinalEndpoint f hf < (q : ℝ)}) :=
  Classical.choose_spec hf

/-- Any real number bounding the half-line support of `f` equals `cofinalEndpoint f hf`. -/
theorem eq_cofinalEndpoint {f : ℚ ≃o ℚ} (hf : IsCofinal f) {a : ℝ}
    (ha : (support f = {q : ℚ | (q : ℝ) < a}) ∨ (support f = {q : ℚ | a < (q : ℝ)})) :
    a = cofinalEndpoint f hf :=
  isCofinal_unique ha (cofinalEndpoint_spec f hf)

/-- Characterization of `cofinalEndpoint f hf = a` via the half-line support of `f`. -/
theorem cofinalEndpoint_eq_iff {f : ℚ ≃o ℚ} (hf : IsCofinal f) (a : ℝ) :
    cofinalEndpoint f hf = a ↔
      (support f = {q : ℚ | (q : ℝ) < a}) ∨ (support f = {q : ℚ | a < (q : ℝ)}) :=
  ⟨fun h ↦ h ▸ cofinalEndpoint_spec f hf, fun h ↦ (eq_cofinalEndpoint hf h).symm⟩

/-- The inverse of a cofinal automorphism of `ℚ` is cofinal. -/
theorem IsCofinal.inv {f : ℚ ≃o ℚ} (hf : IsCofinal f) : IsCofinal f⁻¹ := by
  obtain ⟨a, ha⟩ := hf; exact ⟨a, by simpa [support_inv] using ha⟩

/-- Inversion preserves `cofinalEndpoint`. -/
theorem cofinalEndpoint_inv {f : ℚ ≃o ℚ} (hf : IsCofinal f) :
    cofinalEndpoint f⁻¹ hf.inv = cofinalEndpoint f hf := by
  rw [cofinalEndpoint_eq_iff]; simpa [support_inv] using cofinalEndpoint_spec f hf

/-- No cofinal automorphism of `ℚ` is equal to the identity. -/
theorem IsCofinal.ne_one {f : ℚ ≃o ℚ} (hf : IsCofinal f) : f ≠ 1 := by
  rintro rfl
  rcases cofinalEndpoint_spec (1 : ℚ ≃o ℚ) hf with h | h
  · obtain ⟨q, hq⟩ := exists_rat_lt (cofinalEndpoint 1 hf)
    have hmem : q ∈ support (1 : ℚ ≃o ℚ) := by rw [h]; exact hq
    simp at hmem
  · obtain ⟨q, hq⟩ := exists_rat_gt (cofinalEndpoint 1 hf)
    have hmem : q ∈ support (1 : ℚ ≃o ℚ) := by rw [h]; exact hq
    simp at hmem

end BumpsCoterminalCofinal

end PaperLib.OrderIso

/-! ### Unit group isomorphisms for order embeddings and order endomorphisms -/

namespace PaperLib.OrderEmbedding

/-- The group of units of the monoid of order self-embeddings `α ↪o α` on a linear order `α`
is canonically isomorphic to the order automorphism group `α ≃o α`. -/
def unitsMulEquiv (α : Type*) [LinearOrder α] : Units (α ↪o α) ≃* (α ≃o α) where
  toFun u :=
    { toFun := (u : α ↪o α)
      invFun := (↑u⁻¹ : α ↪o α)
      left_inv := fun a ↦ DFunLike.congr_fun u.inv_val a
      right_inv := fun a ↦ DFunLike.congr_fun u.val_inv a
      map_rel_iff' := (u : α ↪o α).map_rel_iff' }
  invFun e :=
    { val := e.toOrderEmbedding
      inv := e.symm.toOrderEmbedding
      val_inv := by ext a; exact e.apply_symm_apply a
      inv_val := by ext a; exact e.symm_apply_apply a }
  left_inv u := by ext a; rfl
  right_inv e := by ext a; rfl
  map_mul' _ _ := by ext a; rfl

/-- Evaluation of `PaperLib.OrderEmbedding.unitsMulEquiv` on an invertible order embedding. -/
@[simp]
theorem unitsMulEquiv_apply {α : Type*} [LinearOrder α] (u : Units (α ↪o α)) (a : α) :
    unitsMulEquiv α u a = (u : α ↪o α) a := by rfl

/-- Underlying order embedding of `(PaperLib.OrderEmbedding.unitsMulEquiv α).symm e`. -/
@[simp]
theorem unitsMulEquiv_symm_apply {α : Type*} [LinearOrder α] (e : α ≃o α) :
    ((unitsMulEquiv α).symm e : α ↪o α) = e.toOrderEmbedding := by rfl

/-- Pointwise evaluation of `(PaperLib.OrderEmbedding.unitsMulEquiv α).symm e`. -/
theorem unitsMulEquiv_symm_apply_apply {α : Type*} [LinearOrder α] (e : α ≃o α) (a : α) :
    ((unitsMulEquiv α).symm e : α ↪o α) a = e a := by rfl

end PaperLib.OrderEmbedding

namespace PaperLib.OrderHom

/-- The group of units of the monoid of monotone self-maps `α →o α` on a partial order `α`
is canonically isomorphic to the order automorphism group `α ≃o α`. -/
def unitsMulEquiv (α : Type*) [PartialOrder α] : Units (α →o α) ≃* (α ≃o α) where
  toFun u :=
    { toFun := (u : α →o α)
      invFun := (↑u⁻¹ : α →o α)
      left_inv := fun a ↦ DFunLike.congr_fun u.inv_val a
      right_inv := fun a ↦ DFunLike.congr_fun u.val_inv a
      map_rel_iff' := by
        intro a b
        constructor
        · intro h
          have h1 : (↑u⁻¹ : α →o α) ((u : α →o α) a) ≤ (↑u⁻¹ : α →o α) ((u : α →o α) b) :=
            (↑u⁻¹ : α →o α).monotone h
          have ha : (↑u⁻¹ : α →o α) ((u : α →o α) a) = a := DFunLike.congr_fun u.inv_val a
          have hb : (↑u⁻¹ : α →o α) ((u : α →o α) b) = b := DFunLike.congr_fun u.inv_val b
          rwa [ha, hb] at h1
        · exact fun h ↦ (u : α →o α).monotone h }
  invFun e :=
    { val := (e : α →o α)
      inv := (e.symm : α →o α)
      val_inv := by ext a; exact e.apply_symm_apply a
      inv_val := by ext a; exact e.symm_apply_apply a }
  left_inv u := by ext a; rfl
  right_inv e := by ext a; rfl
  map_mul' _ _ := by ext a; rfl

/-- Evaluation of `PaperLib.OrderHom.unitsMulEquiv` on an invertible monotone self-map. -/
@[simp]
theorem unitsMulEquiv_apply {α : Type*} [PartialOrder α] (u : Units (α →o α)) (a : α) :
    unitsMulEquiv α u a = (u : α →o α) a := by rfl

/-- Underlying monotone map of `(PaperLib.OrderHom.unitsMulEquiv α).symm e`. -/
@[simp]
theorem unitsMulEquiv_symm_apply {α : Type*} [PartialOrder α] (e : α ≃o α) :
    ((unitsMulEquiv α).symm e : α →o α) = (e : α →o α) := by rfl

/-- Pointwise evaluation of `(PaperLib.OrderHom.unitsMulEquiv α).symm e`. -/
theorem unitsMulEquiv_symm_apply_apply {α : Type*} [PartialOrder α] (e : α ≃o α) (a : α) :
    ((unitsMulEquiv α).symm e : α →o α) a = e a := by rfl

end PaperLib.OrderHom

/-! ### Canonical witnesses on `ℤ` and `ℚ` -/

namespace PaperLib.OrderIso

/-- Translation by `+1` on `ℤ` as an order automorphism. -/
def intShift : ℤ ≃o ℤ where
  toFun n := n + 1
  invFun n := n - 1
  left_inv n := by simp
  right_inv n := by simp
  map_rel_iff' := add_le_add_iff_right 1

private lemma intShift_orbitalRel (a b : ℤ) : orbitalRel intShift a b := by
  have hpow : ∀ m : ℤ, (intShift ^ m) a = a + m := by
    intro m
    have hnat : ∀ k : ℕ, (intShift ^ k) a = a + k := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ', RelIso.mul_apply, ih]
        change (a + k) + 1 = a + ((k + 1 : ℕ) : ℤ)
        omega
    cases m with
    | ofNat k => simpa using hnat k
    | negSucc k =>
      have hinv : ∀ j : ℕ, (intShift⁻¹ ^ j) a = a - j := by
        intro j
        induction j with
        | zero => simp
        | succ j ih =>
          rw [pow_succ', RelIso.mul_apply, ih]
          change (a - j) - 1 = a - ((j + 1 : ℕ) : ℤ)
          omega
      rw [zpow_negSucc, ← inv_pow]
      have h1 := hinv (k + 1)
      have h2 : a - ((k + 1 : ℕ) : ℤ) = a + Int.negSucc k := by omega
      exact h1.trans h2
  refine ⟨b - a, b - a, ?_, ?_⟩ <;> rw [hpow] <;> omega

/-- Integer translation `intShift` is coterminal. -/
theorem isCoterminal_intShift : IsCoterminal intShift :=
  Or.inl fun n ↦ by change n < n + 1; omega

/-- Integer translation `intShift` is a bump. -/
theorem isBump_intShift : IsBump intShift :=
  IsCoterminal.isBump_of_subsingleton_orbital isCoterminal_intShift
    ⟨fun X Y ↦ by
      obtain ⟨a, rfl⟩ := Quotient.exists_rep X
      obtain ⟨b, rfl⟩ := Quotient.exists_rep Y
      exact Quotient.sound (intShift_orbitalRel a b)⟩

private lemma ratTwoBump_strictMono :
    StrictMono (fun q : ℚ ↦ if q < 0 then q / 2 else if 1 < q then (q + 1) / 2 else q) := by
  intro a b hab; dsimp only; split_ifs <;> linarith

/-- A piecewise-linear order automorphism of `ℚ` with a positive orbital on `(-∞, 0)` and a
negative orbital on `(1, ∞)`. -/
def ratTwoBump : ℚ ≃o ℚ where
  toFun q := if q < 0 then q / 2 else if 1 < q then (q + 1) / 2 else q
  invFun q := if q < 0 then 2 * q else if 1 < q then 2 * q - 1 else q
  left_inv q := by dsimp only; split_ifs <;> linarith
  right_inv q := by dsimp only; split_ifs <;> linarith
  map_rel_iff' := by exact ratTwoBump_strictMono.le_iff_le

private lemma ratTwoBump_apply (q : ℚ) :
    ratTwoBump q = if q < 0 then q / 2 else if 1 < q then (q + 1) / 2 else q := by rfl

private lemma support_posPart_ratTwoBump :
    support (posPart ratTwoBump) = {q : ℚ | (q : ℝ) < 0} := by
  ext q; rw [mem_support_posPart_iff, ratTwoBump_apply]
  change (q < if q < 0 then q / 2 else if 1 < q then (q + 1) / 2 else q) ↔ (q : ℝ) < 0
  have h0 : (0 : ℝ) = ((0 : ℚ) : ℝ) := Rat.cast_zero.symm
  rw [h0, Rat.cast_lt]; split_ifs <;> constructor <;> intro <;> linarith

private lemma support_negPart_ratTwoBump :
    support (negPart ratTwoBump) = {q : ℚ | (1 : ℝ) < (q : ℝ)} := by
  ext q; rw [mem_support_negPart_iff, ratTwoBump_apply]
  change ((if q < 0 then q / 2 else if 1 < q then (q + 1) / 2 else q) < q) ↔ (1 : ℝ) < (q : ℝ)
  have h1 : (1 : ℝ) = ((1 : ℚ) : ℝ) := Rat.cast_one.symm
  rw [h1, Rat.cast_lt]; split_ifs <;> constructor <;> intro <;> linarith

/-- The positive part of `ratTwoBump` is nontrivial. -/
theorem posPart_ratTwoBump_ne_one : posPart ratTwoBump ≠ 1 := by
  intro h
  have hmem : (-1 : ℚ) ∈ support (posPart ratTwoBump) := by
    rw [support_posPart_ratTwoBump]; norm_num
  rw [h, support_one] at hmem; exact hmem

/-- The negative part of `ratTwoBump` is nontrivial. -/
theorem negPart_ratTwoBump_ne_one : negPart ratTwoBump ≠ 1 := by
  intro h
  have hmem : (2 : ℚ) ∈ support (negPart ratTwoBump) := by
    rw [support_negPart_ratTwoBump]; norm_num
  rw [h, support_one] at hmem; exact hmem

/-- The positive part of `ratTwoBump` is cofinal on `ℚ`. -/
theorem isCofinal_posPart_ratTwoBump : IsCofinal (posPart ratTwoBump) :=
  ⟨0, Or.inl support_posPart_ratTwoBump⟩

/-- The cofinal endpoint of `posPart ratTwoBump` is `0`. -/
theorem cofinalEndpoint_posPart_ratTwoBump :
    cofinalEndpoint (posPart ratTwoBump) isCofinal_posPart_ratTwoBump = 0 := by
  rw [cofinalEndpoint_eq_iff]; exact Or.inl support_posPart_ratTwoBump

/-- The negative part of `ratTwoBump` is cofinal on `ℚ`. -/
theorem isCofinal_negPart_ratTwoBump : IsCofinal (negPart ratTwoBump) :=
  ⟨1, Or.inr support_negPart_ratTwoBump⟩

/-- The cofinal endpoint of `negPart ratTwoBump` is `1`. -/
theorem cofinalEndpoint_negPart_ratTwoBump :
    cofinalEndpoint (negPart ratTwoBump) isCofinal_negPart_ratTwoBump = 1 := by
  rw [cofinalEndpoint_eq_iff]; exact Or.inr support_negPart_ratTwoBump

end PaperLib.OrderIso
