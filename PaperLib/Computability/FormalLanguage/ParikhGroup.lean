module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.FreeMonoid.Basic
public import Mathlib.Computability.DFA
public import Mathlib.Data.Set.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Group.PUnit
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.List.Count
import Mathlib.Data.List.Perm.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Order.Antichain
import Mathlib.Order.WellQuasiOrder
import Mathlib.Tactic.Ring

/-!
# Parikh Images, Commutative Closure of Group Languages, and Relational Morphisms

This module formalizes Parikh images and commutative closures of formal languages, proves the
theorem of Cano Gómez, Guaiana, and Pin that the commutative closure of every group language over a
finite alphabet is regular (and recognized by a finite commutative monoid), and develops Eilenberg's
relational morphisms from finite commutative monoids to finite groups, including constancy of image
cardinality on fully recurrent elements, under standard Lean axioms.

## Main definitions

* `PaperLib.Language.parikhWord`: the Parikh vector `a ↦ |w|_a` counting letter occurrences in `w`.
* `PaperLib.Language.parikhImage`: the set of Parikh vectors of words in a language `L`.
* `PaperLib.Language.commClosure`: the commutative closure `parikhWord ⁻¹' (parikhImage L)`.
* `PaperLib.Language.RecognizedBy`: recognition of a language `L` by a monoid morphism
  `FreeMonoid α →* M`.
* `PaperLib.Language.IsGroupLanguage`: languages recognized by a morphism into a finite group.
* `PaperLib.Monoid.IsIdempotentPower`: positive exponents `ω > 0` satisfying `x ^ (2 * ω) = x ^ ω`
  for all `x : M`.
* `PaperLib.Monoid.IsFullyRecurrent`: elements expressible as `∏ s ∈ S, s ^ (r s)` over a finite
  generating set `S` of a commutative monoid with `r s ≥ ω` for all `s ∈ S`.
* `PaperLib.Monoid.RelationalMorphism`: Eilenberg relational morphisms `τ : M → Set H` with
  nonempty images and submultiplicativity `τ m₁ * τ m₂ ⊆ τ (m₁ * m₂)`.

## Main results

* `PaperLib.Language.IsRegular.of_recognizedBy`: every language recognized by a finite monoid is
  regular.
* `PaperLib.Language.exists_commMonoid_recognizing_commClosure_fibers`: for any finite alphabet `α`,
  finite group `H`, and morphism `μ : FreeMonoid α →* H`, there exists a finite commutative monoid
  `N` and surjective morphism `η : FreeMonoid α →* N` simultaneously recognizing
  `commClosure (μ ⁻¹' {g})` for every `g : H`.
* `PaperLib.Language.IsGroupLanguage.isRegular_commClosure`: the commutative closure of any group
  language over a finite alphabet is regular (Cano Gómez, Guaiana, and Pin, 2008, Theorem 3.1).
* `PaperLib.Monoid.exists_isIdempotentPower`: every finite monoid admits a positive idempotent
  power.
* `PaperLib.Monoid.RelationalMorphism.ncard_eq_of_isFullyRecurrent`: for any relational morphism
  from a commutative monoid to a finite group, all fully recurrent elements have images of the same
  cardinality.

## References

* A. Cano Gómez, G. Guaiana, and J.-É. Pin, "When does partial commutative closure preserve
  regularity?", in *Automata, Languages and Programming (ICALP 2008)*, Lecture Notes in Computer
  Science 5126, Springer, 2008, 209--220, doi:10.1007/978-3-540-70583-3_18.
* S. Eilenberg, *Automata, Languages, and Machines, Vol. A*, Academic Press, 1974,
  ISBN 978-0-12-234001-7.
* J.-É. Pin, "Syntactic semigroups", in *Handbook of Formal Languages, Vol. 1*, Springer, 1997,
  679--746, doi:10.1007/978-3-642-59136-5_10.

## Tags

Parikh image, commutative closure, group language, relational morphism, idempotent power
-/

public section

namespace PaperLib

namespace Monoid

section IdempotentPower

variable {M N : Type*}

/-- A positive integer `ω` is an idempotent power of a monoid `M` if `x ^ (2 * ω) = x ^ ω` for
every element `x : M`. -/
@[expose]
def IsIdempotentPower (M : Type*) [Monoid M] (ω : ℕ) : Prop :=
  0 < ω ∧ ∀ x : M, x ^ (2 * ω) = x ^ ω

/-- An idempotent power is strictly positive. -/
theorem IsIdempotentPower.pos [Monoid M] {ω : ℕ} (h : IsIdempotentPower M ω) : 0 < ω :=
  h.1

/-- An idempotent power is at least `1`. -/
theorem IsIdempotentPower.one_le [Monoid M] {ω : ℕ} (h : IsIdempotentPower M ω) : 1 ≤ ω :=
  h.1

/-- Under an idempotent power `ω`, `x ^ (2 * ω) = x ^ ω` for every `x : M`. -/
theorem IsIdempotentPower.pow_two_mul [Monoid M] {ω : ℕ} (h : IsIdempotentPower M ω) (x : M) :
    x ^ (2 * ω) = x ^ ω :=
  h.2 x

/-- Under an idempotent power `ω`, `x ^ ω` is idempotent for every `x : M`. -/
theorem IsIdempotentPower.mul_self [Monoid M] {ω : ℕ} (h : IsIdempotentPower M ω) (x : M) :
    x ^ ω * x ^ ω = x ^ ω := by
  rw [← pow_add, ← two_mul, h.2 x]

/-- Under an idempotent power `ω`, any positive multiple `k * ω` yields the same power `x ^ ω`. -/
theorem IsIdempotentPower.pow_mul [Monoid M] {ω : ℕ} (h : IsIdempotentPower M ω) (x : M) :
    ∀ {k : ℕ}, 1 ≤ k → (x ^ ω) ^ k = x ^ ω
  | 0, hk => absurd hk (Nat.not_succ_le_zero 0)
  | 1, _ => pow_one _
  | k + 2, _ => by
    rw [pow_succ, h.pow_mul x (Nat.succ_pos k), h.mul_self x]

/-- Any positive multiple of an idempotent power is again an idempotent power. -/
theorem IsIdempotentPower.mul_right [Monoid M] {ω k : ℕ} (h : IsIdempotentPower M ω)
    (hk : 0 < k) : IsIdempotentPower M (ω * k) := by
  refine ⟨Nat.mul_pos h.1 hk, fun x ↦ ?_⟩
  calc
    x ^ (2 * (ω * k)) = (x ^ ω) ^ (2 * k) := by rw [← _root_.pow_mul]; ring_nf
    _ = x ^ ω := h.pow_mul x (by omega)
    _ = (x ^ ω) ^ k := (h.pow_mul x hk).symm
    _ = x ^ (ω * k) := (_root_.pow_mul x ω k).symm

/-- Two idempotent powers of `M` induce the exact same idempotent `x ^ ω` on every element `x`. -/
theorem IsIdempotentPower.pow_eq [Monoid M] {ω₁ ω₂ : ℕ}
    (h₁ : IsIdempotentPower M ω₁) (h₂ : IsIdempotentPower M ω₂) (x : M) :
    x ^ ω₁ = x ^ ω₂ := by
  calc
    x ^ ω₁ = (x ^ ω₁) ^ ω₂ := (h₁.pow_mul x h₂.1).symm
    _ = x ^ (ω₂ * ω₁) := by rw [← _root_.pow_mul, mul_comm]
    _ = (x ^ ω₂) ^ ω₁ := _root_.pow_mul x ω₂ ω₁
    _ = x ^ ω₂ := h₂.pow_mul x h₁.1

/-- Adding `ω` to any exponent `r ≥ ω` leaves `x ^ r` unchanged. -/
theorem IsIdempotentPower.pow_add_eq [Monoid M] {ω : ℕ} (h : IsIdempotentPower M ω)
    (x : M) {r : ℕ} (hr : ω ≤ r) : x ^ (r + ω) = x ^ r := by
  calc
    x ^ (r + ω) = x ^ (r - ω) * x ^ (2 * ω) := by
      rw [← pow_add]
      congr 1
      omega
    _ = x ^ (r - ω) * x ^ ω := by rw [h.2 x]
    _ = x ^ r := by
      rw [← pow_add]
      congr 1
      omega

/-- Adding any multiple `m * ω` to an exponent `r ≥ ω` leaves `x ^ r` unchanged. -/
theorem IsIdempotentPower.pow_add_mul_eq [Monoid M] {ω : ℕ} (h : IsIdempotentPower M ω)
    (x : M) {r : ℕ} (hr : ω ≤ r) : ∀ m : ℕ, x ^ (r + m * ω) = x ^ r
  | 0 => by simp
  | m + 1 => by
    calc
      x ^ (r + (m + 1) * ω) = x ^ ((r + m * ω) + ω) := by ring_nf
      _ = x ^ (r + m * ω) := h.pow_add_eq x (by omega)
      _ = x ^ r := h.pow_add_mul_eq x hr m

/-- An idempotent element is fixed by raising to any idempotent power `ω`. -/
theorem IsIdempotentPower.pow_of_idem [Monoid M] {ω : ℕ} (h : IsIdempotentPower M ω)
    {e : M} (he : e * e = e) : e ^ ω = e := by
  have hpow : ∀ k : ℕ, 1 ≤ k → e ^ k = e := by
    intro k hk
    induction k with
    | zero => omega
    | succ k ih =>
      cases k with
      | zero => exact pow_one e
      | succ k => rw [pow_succ, ih (Nat.succ_pos k), he]
  exact hpow ω h.1

/-- In a finite group, every element raised to an idempotent power equals `1`. -/
theorem IsIdempotentPower.pow_eq_one_of_group {G : Type*} [Group G] {ω : ℕ}
    (h : IsIdempotentPower G ω) (g : G) : g ^ ω = 1 :=
  mul_left_cancel ((h.mul_self g).trans (mul_one (g ^ ω)).symm)

/-- Every element of a finite monoid has a positive exponent `k` with `x ^ (2 * k) = x ^ k`. -/
private theorem exists_elem_idempotent_pow [Monoid M] [Finite M] (x : M) :
    ∃ k : ℕ, 0 < k ∧ x ^ (2 * k) = x ^ k := by
  cases nonempty_fintype M
  obtain ⟨a, b, hab, hpow_eq⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun i : Fin (Fintype.card M + 1) ↦ x ^ i.val) (by simp)
  have hne : a.val ≠ b.val := Fin.val_ne_of_ne hab
  obtain ⟨i, j, hne, hij⟩ : ∃ i j : ℕ, i ≠ j ∧ x ^ i = x ^ j := ⟨a.val, b.val, hne, hpow_eq⟩
  wlog hlt : i < j generalizing i j
  · exact this j i hne.symm hij.symm (Nat.lt_of_le_of_ne (le_of_not_gt hlt) hne.symm)
  set p := j - i
  have hp : 0 < p := Nat.sub_pos_of_lt hlt
  have hstep : ∀ n ≥ i, x ^ (n + p) = x ^ n := by
    intro n hn
    calc
      x ^ (n + p) = x ^ (n - i) * x ^ j := by
        rw [← pow_add]
        congr 1
        omega
      _ = x ^ (n - i) * x ^ i := by rw [hij]
      _ = x ^ n := by
        rw [← pow_add]
        congr 1
        omega
  have hmult : ∀ m : ℕ, ∀ n ≥ i, x ^ (n + m * p) = x ^ n := by
    intro m
    induction m with
    | zero => intro n _; simp
    | succ m ih =>
      intro n hn
      calc
        x ^ (n + (m + 1) * p) = x ^ ((n + m * p) + p) := by ring_nf
        _ = x ^ (n + m * p) := hstep _ (by omega)
        _ = x ^ n := ih n hn
  refine ⟨(i + 1) * p, Nat.mul_pos (Nat.succ_pos i) hp, ?_⟩
  have hge : i ≤ (i + 1) * p := by
    have : i + 1 ≤ (i + 1) * p := Nat.le_mul_of_pos_right _ hp
    omega
  rw [two_mul]
  exact hmult (i + 1) ((i + 1) * p) hge

/-- Every finite monoid possesses a positive idempotent power `ω`. -/
theorem exists_isIdempotentPower (M : Type*) [Monoid M] [Finite M] :
    ∃ ω : ℕ, IsIdempotentPower M ω := by
  classical
  cases nonempty_fintype M
  choose k hk_pos hk_idem using exists_elem_idempotent_pow (M := M)
  let ω : ℕ := Finset.univ.lcm k
  have hω_pos : 0 < ω := by
    refine Nat.pos_of_ne_zero fun h0 ↦ ?_
    rw [Finset.lcm_eq_zero_iff] at h0
    obtain ⟨x, -, hkx⟩ := h0
    exact (hk_pos x).ne' hkx
  refine ⟨ω, hω_pos, fun x ↦ ?_⟩
  obtain ⟨m, hm⟩ : k x ∣ ω := Finset.dvd_lcm (Finset.mem_univ x)
  have hm_pos : 0 < m := by
    rcases Nat.eq_zero_or_pos m with rfl | hmp
    · simp [hm] at hω_pos
    · exact hmp
  have hpow : ∀ t : ℕ, 1 ≤ t → (x ^ k x) ^ t = x ^ k x := by
    intro t ht
    induction t with
    | zero => omega
    | succ t ih =>
      cases t with
      | zero => exact pow_one _
      | succ t =>
        rw [pow_succ, ih (Nat.succ_pos t), ← pow_add, ← two_mul, hk_idem x]
  calc
    x ^ (2 * ω) = (x ^ k x) ^ (2 * m) := by rw [hm, ← pow_mul]; ring_nf
    _ = x ^ k x := hpow (2 * m) (by omega)
    _ = (x ^ k x) ^ m := (hpow m hm_pos).symm
    _ = x ^ ω := by rw [hm, pow_mul]

end IdempotentPower

section RelationalMorphism

variable {N H : Type*}

/-- An Eilenberg relational morphism `τ` from a monoid `N` to a monoid `H` assigns to each element
`n : N` a nonempty subset `τ n ⊆ H` such that products of elements in `τ n₁` and `τ n₂` belong to
`τ (n₁ * n₂)`. -/
@[ext]
structure RelationalMorphism (N H : Type*) [Monoid N] [Monoid H] where
  /-- Underlying set-valued map. -/
  toFun : N → Set H
  /-- Every image `toFun n` is nonempty. -/
  nonempty' : ∀ n : N, (toFun n).Nonempty
  /-- Submultiplicativity: `h₁ ∈ toFun n₁ → h₂ ∈ toFun n₂ → h₁ * h₂ ∈ toFun (n₁ * n₂)`. -/
  mul_mem' : ∀ {n₁ n₂ : N} {h₁ h₂ : H}, h₁ ∈ toFun n₁ → h₂ ∈ toFun n₂ →
    h₁ * h₂ ∈ toFun (n₁ * n₂)

instance instFunLikeRelationalMorphism [Monoid N] [Monoid H] :
    FunLike (RelationalMorphism N H) N (Set H) where
  coe := RelationalMorphism.toFun
  coe_injective f g h := by cases f; cases g; congr

/-- Every value `τ n` of a relational morphism is nonempty. -/
theorem RelationalMorphism.nonempty [Monoid N] [Monoid H] (τ : RelationalMorphism N H) (n : N) :
    (τ n).Nonempty :=
  τ.nonempty' n

/-- Products of elements from `τ n₁` and `τ n₂` lie in `τ (n₁ * n₂)`. -/
theorem RelationalMorphism.mul_mem [Monoid N] [Monoid H] (τ : RelationalMorphism N H)
    {n₁ n₂ : N} {h₁ h₂ : H} (h₁m : h₁ ∈ τ n₁) (h₂m : h₂ ∈ τ n₂) :
    h₁ * h₂ ∈ τ (n₁ * n₂) :=
  τ.mul_mem' h₁m h₂m

/-- Canonical relational morphism `n ↦ μ '' (η ⁻¹' {n})` induced by a surjective morphism
`η : M →* N` and a morphism `μ : M →* H`. -/
def RelationalMorphism.ofSurjective {M : Type*} [Monoid M] [Monoid N] [Monoid H]
    (η : M →* N) (hη : Function.Surjective η) (μ : M →* H) : RelationalMorphism N H where
  toFun n := μ '' (η ⁻¹' {n})
  nonempty' n := by
    obtain ⟨m, rfl⟩ := hη n
    exact ⟨μ m, m, rfl, rfl⟩
  mul_mem' := by
    rintro n₁ n₂ _ _ ⟨m₁, hm₁, rfl⟩ ⟨m₂, hm₂, rfl⟩
    refine ⟨m₁ * m₂, ?_, map_mul μ m₁ m₂⟩
    simp only [Set.mem_preimage, Set.mem_singleton_iff] at hm₁ hm₂ ⊢
    rw [map_mul, hm₁, hm₂]

theorem RelationalMorphism.mem_ofSurjective_iff {M : Type*} [Monoid M] [Monoid N] [Monoid H]
    (η : M →* N) (hη : Function.Surjective η) (μ : M →* H) {n : N} {h : H} :
    h ∈ RelationalMorphism.ofSurjective η hη μ n ↔ ∃ m : M, η m = n ∧ μ m = h :=
  Iff.rfl

/-- Right-multiplying `τ n₁` by an element `g ∈ τ n₂` lands inside `τ (n₁ * n₂)`. -/
theorem RelationalMorphism.image_mul_right_subset [Monoid N] [Monoid H]
    (τ : RelationalMorphism N H) (n₁ : N) {n₂ : N} {g : H} (hg : g ∈ τ n₂) :
    (· * g) '' τ n₁ ⊆ τ (n₁ * n₂) := by
  rintro _ ⟨h₁, hh₁, rfl⟩
  exact τ.mul_mem hh₁ hg

/-- When the codomain `H` is a finite group, `ncard (τ n₁) ≤ ncard (τ (n₁ * n₂))`. -/
theorem RelationalMorphism.ncard_le_mul_right [Monoid N] [Group H] [Finite H]
    (τ : RelationalMorphism N H) (n₁ n₂ : N) :
    (τ n₁).ncard ≤ (τ (n₁ * n₂)).ncard := by
  obtain ⟨g, hg⟩ := τ.nonempty n₂
  calc
    (τ n₁).ncard = ((· * g) '' τ n₁).ncard :=
      (Set.ncard_image_of_injective (τ n₁) (mul_left_injective g)).symm
    _ ≤ (τ (n₁ * n₂)).ncard :=
      Set.ncard_le_ncard (τ.image_mul_right_subset n₁ hg) (Set.toFinite _)

/-- When `ncard (τ n₁) = ncard (τ (n₁ * n₂))` in a finite group `H` and `g ∈ τ n₂`, we have
`τ (n₁ * n₂) = (· * g) '' τ n₁`. -/
theorem RelationalMorphism.eq_image_mul_right_of_ncard_eq [Monoid N] [Group H] [Finite H]
    (τ : RelationalMorphism N H) {n₁ n₂ : N} {g : H} (hg : g ∈ τ n₂)
    (hcard : (τ (n₁ * n₂)).ncard = (τ n₁).ncard) :
    τ (n₁ * n₂) = (· * g) '' τ n₁ := by
  refine (Set.eq_of_subset_of_ncard_le (τ.image_mul_right_subset n₁ hg) ?_ (Set.toFinite _)).symm
  rw [Set.ncard_image_of_injective (τ n₁) (mul_left_injective g), hcard]

/-- An element `p` of a commutative monoid `N` is `ω`-fully recurrent if there exist a finite
generating set `S : Finset N` (with `Submonoid.closure S = ⊤`) and exponents `r : N → ℕ` with
`ω ≤ r s` for all `s ∈ S` such that `p = ∏ s ∈ S, s ^ r s`. -/
def IsFullyRecurrent [CommMonoid N] (ω : ℕ) (p : N) : Prop :=
  ∃ (S : Finset N) (r : N → ℕ), Submonoid.closure (S : Set N) = ⊤ ∧
    (∀ s ∈ S, ω ≤ r s) ∧ p = ∏ s ∈ S, s ^ r s

/-- Raising an `ω`-fully recurrent element `p = ∏ s ∈ S, s ^ r s` to power `ω` yields the
generator idempotent `∏ s ∈ S, s ^ ω`. -/
private theorem isFullyRecurrent_pow_idem [CommMonoid N] {ω : ℕ} (hω : IsIdempotentPower N ω)
    {S : Finset N} {r : N → ℕ} (hr : ∀ s ∈ S, ω ≤ r s) :
    (∏ s ∈ S, s ^ r s) ^ ω = ∏ s ∈ S, s ^ ω := by
  rw [← Finset.prod_pow]
  refine Finset.prod_congr rfl fun s hs ↦ ?_
  have hrs : 1 ≤ r s := le_trans hω.1 (hr s hs)
  rw [← pow_mul, mul_comm, pow_mul, hω.pow_mul s hrs]

/-- The generator idempotent `∏ s ∈ S, s ^ ω` is independent of the choice of finite generating
set `S`. -/
private theorem prod_generators_pow_idem_eq [CommMonoid N] {ω : ℕ} (hω : IsIdempotentPower N ω)
    {S₁ S₂ : Finset N} (hS₁ : Submonoid.closure (S₁ : Set N) = ⊤)
    (hS₂ : Submonoid.closure (S₂ : Set N) = ⊤) :
    (∏ s ∈ S₁, s ^ ω) = ∏ t ∈ S₂, t ^ ω := by
  have absorb : ∀ {S : Finset N}, Submonoid.closure (S : Set N) = ⊤ →
      ∀ x : N, (∏ s ∈ S, s ^ ω) * x ^ ω = ∏ s ∈ S, s ^ ω := by
    intro S hS x
    have hx : x ∈ Submonoid.closure (S : Set N) := hS ▸ Submonoid.mem_top x
    refine Submonoid.closure_induction (fun a ha ↦ ?_) (by simp) (fun a b _ _ iha ihb ↦ ?_) hx
    · classical
      rw [← Finset.mul_prod_erase S (fun s ↦ s ^ ω) ha]
      calc
        a ^ ω * (∏ s ∈ S.erase a, s ^ ω) * a ^ ω
            = (a ^ ω * a ^ ω) * ∏ s ∈ S.erase a, s ^ ω := by
              rw [mul_comm (a ^ ω), mul_assoc, mul_comm (∏ s ∈ S.erase a, s ^ ω)]
        _ = a ^ ω * ∏ s ∈ S.erase a, s ^ ω := by rw [hω.mul_self a]
    · rw [mul_pow, ← mul_assoc, iha, ihb]
  have absorb_prod : ∀ {S : Finset N}, Submonoid.closure (S : Set N) = ⊤ →
      ∀ T : Finset N, (∏ s ∈ S, s ^ ω) * (∏ t ∈ T, t ^ ω) = ∏ s ∈ S, s ^ ω := by
    intro S hS T
    classical
    induction T using Finset.induction_on with
    | empty => simp
    | insert t T ht ih =>
      rw [Finset.prod_insert ht, ← mul_assoc, absorb hS t, ih]
  rw [← absorb_prod hS₁ S₂, mul_comm, absorb_prod hS₂ S₁]

/-- Every two `ω`-fully recurrent elements have the exact same `ω`-th power. -/
theorem IsFullyRecurrent.pow_idem_eq [CommMonoid N] {ω : ℕ} (hω : IsIdempotentPower N ω)
    {p q : N} (hp : IsFullyRecurrent ω p) (hq : IsFullyRecurrent ω q) :
    p ^ ω = q ^ ω := by
  obtain ⟨S₁, r₁, hS₁, hr₁, rfl⟩ := hp
  obtain ⟨S₂, r₂, hS₂, hr₂, rfl⟩ := hq
  rw [isFullyRecurrent_pow_idem hω hr₁, isFullyRecurrent_pow_idem hω hr₂]
  exact prod_generators_pow_idem_eq hω hS₁ hS₂

/-- Every `ω`-fully recurrent element `p` satisfies `p ^ (ω + 1) = p`. -/
theorem IsFullyRecurrent.pow_succ_eq [CommMonoid N] {ω : ℕ} (hω : IsIdempotentPower N ω)
    {p : N} (hp : IsFullyRecurrent ω p) : p ^ (ω + 1) = p := by
  obtain ⟨S, r, -, hr, rfl⟩ := hp
  rw [← Finset.prod_pow]
  refine Finset.prod_congr rfl fun s hs ↦ ?_
  rw [← _root_.pow_mul, mul_add, mul_one, add_comm]
  exact hω.pow_add_mul_eq s (hr s hs) (r s)

/-- The image of a surjective morphism evaluated on a word containing at least `ω` occurrences of
every alphabet letter is `ω`-fully recurrent. -/
theorem isFullyRecurrent_of_surjective {α : Type*} [Fintype α] [CommMonoid N]
    {ω : ℕ} (η : FreeMonoid α →* N) (hη : Function.Surjective η)
    (cnt : α → ℕ) (hcnt : ∀ a : α, ω ≤ cnt a) :
    IsFullyRecurrent ω (∏ a : α, η (FreeMonoid.of a) ^ cnt a) := by
  classical
  let S : Finset N := Finset.univ.image fun a : α ↦ η (FreeMonoid.of a)
  let r : N → ℕ := fun s ↦ ∑ a ∈ Finset.univ.filter (fun a : α ↦ η (FreeMonoid.of a) = s), cnt a
  refine ⟨S, r, ?_, ?_, ?_⟩
  · rw [eq_top_iff]
    rintro n -
    obtain ⟨w, rfl⟩ := hη n
    induction w using FreeMonoid.inductionOn' with
    | one => rw [map_one]; exact Submonoid.one_mem _
    | of_mul a w ih =>
      rw [map_mul]
      refine Submonoid.mul_mem _ (Submonoid.subset_closure ?_) ih
      exact Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ a))
  · intro s hs
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp hs
    have ha : a ∈ Finset.univ.filter (fun b : α ↦ η (FreeMonoid.of b) = η (FreeMonoid.of a)) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ a, rfl⟩
    exact le_trans (hcnt a) (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) ha)
  · have hpart := (Finset.prod_fiberwise_of_maps_to
      (s := (Finset.univ : Finset α)) (t := S)
      (g := fun a : α ↦ η (FreeMonoid.of a))
      (fun a ha ↦ Finset.mem_image_of_mem _ ha)
      (fun a : α ↦ η (FreeMonoid.of a) ^ cnt a)).symm
    refine hpart.trans (Finset.prod_congr rfl fun s _ ↦ ?_)
    calc
      ∏ a ∈ Finset.univ.filter (fun a : α ↦ η (FreeMonoid.of a) = s),
          η (FreeMonoid.of a) ^ cnt a
          = ∏ a ∈ Finset.univ.filter (fun a : α ↦ η (FreeMonoid.of a) = s), s ^ cnt a :=
            Finset.prod_congr rfl fun a ha ↦ by rw [(Finset.mem_filter.mp ha).2]
      _ = s ^ r s := Finset.prod_pow_eq_pow_sum _ _ _

/-- For any relational morphism `τ` from a commutative monoid `N` (with idempotent power `ω`) to a
finite group `H`, and any `ω`-fully recurrent elements `p, q : N`, `τ p` and `τ q` have the same
cardinality. -/
theorem RelationalMorphism.ncard_eq_of_isFullyRecurrent [CommMonoid N] [Group H] [Finite H]
    (τ : RelationalMorphism N H) {ω : ℕ} (hω : IsIdempotentPower N ω)
    {p q : N} (hp : IsFullyRecurrent ω p) (hq : IsFullyRecurrent ω q) :
    (τ p).ncard = (τ q).ncard := by
  have const_pow : ∀ {r : N}, IsFullyRecurrent ω r → ∀ i ≥ 1, (τ (r ^ i)).ncard = (τ r).ncard := by
    intro r hr i hi
    have mono : ∀ a b : ℕ, 1 ≤ a → a ≤ b → (τ (r ^ a)).ncard ≤ (τ (r ^ b)).ncard := by
      intro a b ha hab
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
      induction d with
      | zero => simp
      | succ d ih =>
        refine (ih (Nat.le_add_right a d)).trans ?_
        rw [Nat.add_succ, pow_succ]
        exact τ.ncard_le_mul_right (r ^ (a + d)) r
    have hcycle : ∀ m : ℕ, r ^ (m * ω + 1) = r := by
      intro m
      induction m with
      | zero => simp
      | succ j ih =>
        calc
          r ^ ((j + 1) * ω + 1) = r ^ (j * ω) * r ^ (ω + 1) := by rw [← pow_add]; ring_nf
          _ = r ^ (j * ω) * r := by rw [hr.pow_succ_eq hω]
          _ = r ^ (j * ω + 1) := (pow_succ _ _).symm
          _ = r := ih
    have hle₁ : (τ r).ncard ≤ (τ (r ^ i)).ncard := by
      simpa only [pow_one] using mono 1 i le_rfl hi
    have hle₂ : (τ (r ^ i)).ncard ≤ (τ r).ncard := by
      have hib : i ≤ i * ω + 1 := by
        have : i ≤ i * ω := Nat.le_mul_of_pos_right i hω.1
        omega
      simpa only [hcycle i] using mono i (i * ω + 1) hi hib
    exact le_antisymm hle₂ hle₁
  rw [← const_pow hp ω hω.1, hp.pow_idem_eq hω hq, const_pow hq ω hω.1]

end RelationalMorphism

end Monoid

namespace Language

section Parikh

variable {α : Type*}

/-- The Parikh vector of a word `w : List α`, counting occurrences of each letter `a : α`. -/
def parikhWord [DecidableEq α] (w : List α) (a : α) : ℕ :=
  w.count a

/-- The Parikh image of a language `L : Language α`, i.e., `{parikhWord w | w ∈ L}`. -/
def parikhImage [DecidableEq α] (L : _root_.Language α) : Set (α → ℕ) :=
  parikhWord '' L

/-- The commutative closure of a language `L : Language α`: all words sharing their Parikh vector
with some word in `L` (equivalently, all permutations of words in `L`). -/
def commClosure [DecidableEq α] (L : _root_.Language α) : _root_.Language α :=
  parikhWord ⁻¹' parikhImage L

@[simp]
theorem parikhWord_nil [DecidableEq α] : parikhWord ([] : List α) = 0 := by
  ext a
  simp [parikhWord]

theorem parikhWord_append [DecidableEq α] (u v : List α) :
    parikhWord (u ++ v) = parikhWord u + parikhWord v := by
  ext a
  simp [parikhWord, List.count_append]

/-- Two words have the same Parikh vector iff they are permutations of one another. -/
theorem parikhWord_eq_iff_perm [DecidableEq α] {u v : List α} :
    parikhWord u = parikhWord v ↔ u.Perm v := by
  rw [funext_iff, List.perm_iff_count]
  rfl

/-- Membership in `commClosure L` holds iff the word shares its Parikh vector with a word in `L`. -/
theorem mem_commClosure_iff [DecidableEq α] {L : _root_.Language α} {w : List α} :
    w ∈ commClosure L ↔ parikhWord w ∈ parikhImage L :=
  Iff.rfl

/-- Membership in `commClosure L` holds iff the word is a permutation of some word in `L`. -/
theorem mem_commClosure_iff_exists_perm [DecidableEq α] {L : _root_.Language α} {w : List α} :
    w ∈ commClosure L ↔ ∃ u ∈ L, w.Perm u := by
  change (∃ u ∈ L, parikhWord u = parikhWord w) ↔ ∃ u ∈ L, w.Perm u
  exact ⟨fun ⟨u, hu, heq⟩ ↦ ⟨u, hu, parikhWord_eq_iff_perm.mp heq.symm⟩,
    fun ⟨u, hu, hp⟩ ↦ ⟨u, hu, parikhWord_eq_iff_perm.mpr hp.symm⟩⟩

/-- Any homomorphic image of `w` into a commutative monoid depends only on `parikhWord w`. -/
theorem map_freeMonoid_eq_prod_parikhWord [Fintype α] [DecidableEq α] {N : Type*} [CommMonoid N]
    (η : FreeMonoid α →* N) (w : List α) :
    η (FreeMonoid.ofList w) = ∏ a : α, η (FreeMonoid.of a) ^ parikhWord w a := by
  induction w with
  | nil => simp [parikhWord]
  | cons b w ih =>
    rw [FreeMonoid.ofList_cons, map_mul, ih]
    classical
    rw [← Finset.mul_prod_erase Finset.univ (fun a : α ↦ η (FreeMonoid.of a) ^ parikhWord w a)
      (Finset.mem_univ b)]
    rw [← Finset.mul_prod_erase Finset.univ
      (fun a : α ↦ η (FreeMonoid.of a) ^ parikhWord (b :: w) a) (Finset.mem_univ b)]
    have hb : parikhWord (b :: w) b = parikhWord w b + 1 := by simp [parikhWord]
    rw [hb, pow_succ', ← mul_assoc]
    congr 1
    refine Finset.prod_congr rfl fun a ha ↦ ?_
    have hne : a ≠ b := (Finset.mem_erase.mp ha).1
    have ha' : parikhWord (b :: w) a = parikhWord w a := by
      simp [parikhWord, List.count_cons, beq_false_of_ne hne.symm]
    rw [ha']

/-- A language `L : Language α` is recognized by a monoid morphism `φ : FreeMonoid α →* M` if
`L = {w | φ (FreeMonoid.ofList w) ∈ P}` for some accepting set `P : Set M`. -/
@[expose]
def RecognizedBy {M : Type*} [Monoid M] (L : _root_.Language α) (φ : FreeMonoid α →* M) : Prop :=
  ∃ P : Set M, L = (φ ∘ FreeMonoid.ofList) ⁻¹' P

/-- A language `L` is recognized by `φ` iff `φ` separates `L` from its complement. -/
theorem recognizedBy_iff_forall {M : Type*} [Monoid M] {L : _root_.Language α}
    {φ : FreeMonoid α →* M} :
    RecognizedBy L φ ↔
      ∀ u v : List α, φ (FreeMonoid.ofList u) = φ (FreeMonoid.ofList v) → (u ∈ L ↔ v ∈ L) := by
  constructor
  · rintro ⟨P, rfl⟩ u v huv
    change φ (FreeMonoid.ofList u) ∈ P ↔ φ (FreeMonoid.ofList v) ∈ P
    rw [huv]
  · intro h
    refine ⟨(φ ∘ FreeMonoid.ofList) '' L, ?_⟩
    ext w
    change w ∈ L ↔ ∃ u ∈ L, φ (FreeMonoid.ofList u) = φ (FreeMonoid.ofList w)
    exact ⟨fun hw ↦ ⟨w, hw, rfl⟩, fun ⟨u, hu, huw⟩ ↦ (h u w huw).mp hu⟩

/-- Every language recognized by a morphism into a finite monoid is regular. -/
theorem IsRegular.of_recognizedBy {M : Type*} [Monoid M] [Finite M] {L : _root_.Language α}
    {φ : FreeMonoid α →* M} (h : RecognizedBy L φ) : L.IsRegular := by
  classical
  cases nonempty_fintype M
  obtain ⟨P, rfl⟩ := h
  let e : M ≃ Fin (Fintype.card M) := Fintype.equivFin M
  let dfa : DFA α (Fin (Fintype.card M)) :=
    { step := fun s a ↦ e (e.symm s * φ (FreeMonoid.of a))
      start := e 1
      accept := e '' P }
  have heval : ∀ (m : M) (w : List α), dfa.evalFrom (e m) w = e (m * φ (FreeMonoid.ofList w)) := by
    intro m w
    induction w generalizing m with
    | nil => simp [dfa]
    | cons a w ih =>
      change dfa.evalFrom (e (e.symm (e m) * φ (FreeMonoid.of a))) w = _
      rw [e.symm_apply_apply, ih, FreeMonoid.ofList_cons, map_mul φ, mul_assoc]
  refine ⟨Fin (Fintype.card M), inferInstance, dfa, ?_⟩
  ext w
  change dfa.evalFrom (e 1) w ∈ e '' P ↔ φ (FreeMonoid.ofList w) ∈ P
  rw [heval, one_mul, e.injective.mem_set_image]

/-- A language `L : Language α` is a *group language* if it is recognized by a monoid morphism
`FreeMonoid α →* H` into some finite group `H`. -/
@[expose]
def IsGroupLanguage (L : _root_.Language α) : Prop :=
  ∃ (H : Type) (_ : Group H) (_ : Finite H) (μ : FreeMonoid α →* H), RecognizedBy L μ

/-- Every group language is regular. -/
theorem IsGroupLanguage.isRegular {L : _root_.Language α} (h : IsGroupLanguage L) :
    L.IsRegular := by
  obtain ⟨H, _, _, μ, hrec⟩ := h
  exact IsRegular.of_recognizedBy hrec

/-- Every universal subalphabet language `{w | ∀ a ∈ w, a ∈ B}` is a group language over `B`
(recognized by the trivial one-element group). -/
theorem isGroupLanguage_univ : IsGroupLanguage (⊤ : _root_.Language α) :=
  ⟨PUnit, inferInstance, inferInstance, 1, Set.univ, rfl⟩

/-- The empty language is a group language (via the trivial group with empty accept set). -/
theorem isGroupLanguage_zero : IsGroupLanguage (0 : _root_.Language α) :=
  ⟨PUnit, inferInstance, inferInstance, 1, ∅, rfl⟩

/-! ### Threshold-modulo congruence and Cano Gómez–Guaiana–Pin theorem -/

/-- Threshold-modulo equivalence relation on `ℕ` with threshold `K` and positive period `d`:
`x ≈ y` iff `x = y` or both `x ≥ K`, `y ≥ K`, and `x % d = y % d`. -/
private def threshModRel (K d : ℕ) (x y : ℕ) : Prop :=
  x = y ∨ (K ≤ x ∧ K ≤ y ∧ x % d = y % d)

private def threshModSetoid (K d : ℕ) : Setoid ℕ where
  r := threshModRel K d
  iseqv :=
    { refl := fun _ ↦ Or.inl rfl
      symm := by
        rintro x y (rfl | ⟨hx, hy, hm⟩)
        · exact Or.inl rfl
        · exact Or.inr ⟨hy, hx, hm.symm⟩
      trans := by
        rintro x y z (rfl | ⟨hx, hy, hxy⟩) (rfl | ⟨_, hz, hyz⟩)
        · exact Or.inl rfl
        · exact Or.inr ⟨‹K ≤ x›, hz, hyz⟩
        · exact Or.inr ⟨hx, hy, hxy⟩
        · exact Or.inr ⟨hx, hz, hxy.trans hyz⟩ }

private theorem threshModRel_add {K d x₁ x₂ y₁ y₂ : ℕ}
    (hx : threshModRel K d x₁ x₂) (hy : threshModRel K d y₁ y₂) :
    threshModRel K d (x₁ + y₁) (x₂ + y₂) := by
  rcases hx with rfl | ⟨hx₁, hx₂, hxm⟩ <;> rcases hy with rfl | ⟨hy₁, hy₂, hym⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨by omega, by omega, by rw [Nat.add_mod, hym, ← Nat.add_mod]⟩
  · exact Or.inr ⟨by omega, by omega, by rw [Nat.add_mod, hxm, ← Nat.add_mod]⟩
  · exact Or.inr ⟨by omega, by omega, by rw [Nat.add_mod, hxm, hym, ← Nat.add_mod]⟩

/-- Canonical representative in `Fin (K + d)` of a natural number under `threshModRel K d`. -/
private def threshModCanon (K d : ℕ) (hd : 0 < d) (x : ℕ) : Fin (K + d) :=
  if hx : x < K then ⟨x, by omega⟩
  else ⟨K + (x - K) % d, Nat.add_lt_add_left (Nat.mod_lt _ hd) K⟩

private theorem threshModRel_canon {K d : ℕ} (hd : 0 < d) (x : ℕ) :
    threshModRel K d x (threshModCanon K d hd x).val := by
  unfold threshModCanon
  split_ifs with hx
  · exact Or.inl rfl
  · dsimp only
    refine Or.inr ⟨by omega, by omega, ?_⟩
    have hx' : x = (K + (x - K) % d) + (x - K) / d * d := by
      have hdm := Nat.div_add_mod (x - K) d
      rw [Nat.mul_comm d] at hdm
      omega
    conv_lhs => rw [hx']
    rw [Nat.add_mul_mod_self_right]

/-- Multiplicative quotient of `ℕ` by `threshModRel K d`, forming a finite commutative monoid. -/
private def ThreshMod (K d : ℕ) : Type :=
  Quotient (threshModSetoid K d)

private instance instCommMonoidThreshMod (K d : ℕ) : CommMonoid (ThreshMod K d) where
  one := Quotient.mk (threshModSetoid K d) 0
  mul := Quotient.map₂ (· + ·) fun _ _ hx _ _ hy ↦ threshModRel_add hx hy
  mul_assoc a b c := Quotient.inductionOn₃ a b c fun x y z ↦
    Quotient.sound (Or.inl (Nat.add_assoc x y z))
  one_mul a := Quotient.inductionOn a fun x ↦ Quotient.sound (Or.inl (Nat.zero_add x))
  mul_one a := Quotient.inductionOn a fun x ↦ Quotient.sound (Or.inl (Nat.add_zero x))
  mul_comm a b := Quotient.inductionOn₂ a b fun x y ↦
    Quotient.sound (Or.inl (Nat.add_comm x y))

private theorem finite_threshMod (K d : ℕ) (hd : 0 < d) : Finite (ThreshMod K d) := by
  refine Finite.of_surjective
    (fun i : Fin (K + d) ↦ (Quotient.mk (threshModSetoid K d) i.val : ThreshMod K d)) ?_
  intro q
  refine Quotient.inductionOn q fun x ↦ ⟨threshModCanon K d hd x, ?_⟩
  exact (Quotient.sound (threshModRel_canon hd x)).symm

private def threshModOfNat (K d : ℕ) (n : ℕ) : ThreshMod K d :=
  Quotient.mk (threshModSetoid K d) n

private theorem threshModOfNat_add (K d m n : ℕ) :
    threshModOfNat K d (m + n) = threshModOfNat K d m * threshModOfNat K d n :=
  rfl

private theorem threshModOfNat_eq_iff {K d m n : ℕ} :
    threshModOfNat K d m = threshModOfNat K d n ↔ threshModRel K d m n :=
  Quotient.eq (r := threshModSetoid K d)

/-- Upward-closed subsets of `α → ℕ` on a finite type `α` admit a finite set of minimal generators
(by Dickson's lemma `Set.IsPWO.pi`). -/
private theorem exists_finset_minimal_of_upwardClosed [Finite α] (T : Set (α → ℕ))
    (hup : ∀ ⦃p q : α → ℕ⦄, p ∈ T → p ≤ q → q ∈ T) :
    ∃ M : Finset (α → ℕ), (M : Set (α → ℕ)) ⊆ T ∧ ∀ q : α → ℕ, q ∈ T ↔ ∃ m ∈ M, m ≤ q := by
  have hpwo_nat : (Set.univ : Set ℕ).IsPWO := by
    rw [Set.isPWO_iff_exists_monotone_subseq]
    intro f _
    let step : ∀ k : ℕ, {i : ℕ // k ≤ i ∧ ∀ j ≥ i, f i ≤ f j} := fun k ↦ by
      classical
      have hex_m : ∃ m : ℕ, ∃ j : ℕ, k ≤ j ∧ f j = m := ⟨f k, k, le_rfl, rfl⟩
      let m := Nat.find hex_m
      have hex_i : ∃ i : ℕ, k ≤ i ∧ f i = m := Nat.find_spec hex_m
      refine ⟨Classical.choose hex_i, (Classical.choose_spec hex_i).1, fun j hj ↦ ?_⟩
      rw [(Classical.choose_spec hex_i).2]
      exact Nat.find_min' hex_m ⟨j, le_trans (Classical.choose_spec hex_i).1 hj, rfl⟩
    let g : ℕ → ℕ := fun n ↦ Nat.rec (step 0).1 (fun _ prev ↦ (step (prev + 1)).1) n
    have hg_strict : StrictMono g := strictMono_nat_of_lt_succ fun n ↦
      Nat.lt_of_succ_le (step (g n + 1)).2.1
    have hg_prop : ∀ n : ℕ, ∀ j ≥ g n, f (g n) ≤ f j := fun n ↦ by
      cases n with
      | zero => exact (step 0).2.2
      | succ n => exact (step (g n + 1)).2.2
    exact ⟨⟨⟨g, hg_strict.injective⟩, hg_strict.le_iff_le⟩,
      fun a b hab ↦ hg_prop a (g b) (hg_strict.monotone hab)⟩
  have hpwo_univ : (Set.univ : Set (α → ℕ)).IsPWO := by
    have hpi : (Set.univ.pi fun _ : α ↦ (Set.univ : Set ℕ)) = Set.univ := by ext; simp
    rw [← hpi]
    exact Set.IsPWO.pi fun _ : α ↦ hpwo_nat
  have hpwo : T.IsPWO := hpwo_univ.mono (Set.subset_univ T)
  let mins : Set (α → ℕ) := {m | m ∈ T ∧ ∀ p ∈ T, p ≤ m → m ≤ p}
  have hsub_mins : mins ⊆ T := fun _ h ↦ h.1
  have hanti : IsAntichain (· ≤ ·) mins := by
    rintro x ⟨hxT, -⟩ y ⟨-, hy⟩ hne hle
    exact hne (le_antisymm hle (hy x hxT hle))
  have hfin : mins.Finite := by
    by_contra hinf
    let emb : ℕ ↪ mins := Set.Infinite.natEmbedding mins hinf
    obtain ⟨m, n, hmn, hle⟩ := (hpwo.mono hsub_mins) emb
    have hne : (emb m).1 ≠ (emb n).1 := fun heq ↦ hmn.ne (emb.injective (Subtype.ext heq))
    exact hanti (emb m).2 (emb n).2 hne hle
  refine ⟨hfin.toFinset, fun x hx ↦ (hfin.mem_toFinset.mp hx).1, fun q ↦ ?_⟩
  constructor
  · intro hq
    let sub : Set (α → ℕ) := {p | p ∈ T ∧ p ≤ q}
    have hsub_T : sub ⊆ T := fun _ h ↦ h.1
    have hwf : sub.IsWF := (hpwo.mono hsub_T).isWF
    have hne : sub.Nonempty := ⟨q, hq, le_rfl⟩
    let m : α → ℕ := hwf.min hne
    have hm_sub : m ∈ sub := hwf.min_mem hne
    have hm_min : m ∈ mins := by
      refine ⟨hm_sub.1, fun p hp hpm ↦ ?_⟩
      by_contra hnot
      exact hwf.not_lt_min hne ⟨hp, hpm.trans hm_sub.2⟩
        (lt_of_le_of_ne hpm fun heq ↦ hnot heq.symm.le)
    exact ⟨m, hfin.mem_toFinset.mpr hm_min, hm_sub.2⟩
  · rintro ⟨m, hm, hmq⟩
    exact hup (hfin.mem_toFinset.mp hm).1 hmq

/-- Every subset `S ⊆ (α → ℕ)` on a finite alphabet `α` that is closed under adding `d > 0` to any
single coordinate is saturated under componentwise `threshModRel K d` for some threshold `K`. -/
private theorem exists_threshold_of_mod_upwardClosed [Finite α] [DecidableEq α]
    {d : ℕ} (hd : 0 < d) (S : Set (α → ℕ))
    (hstep : ∀ v ∈ S, ∀ a : α, Function.update v a (v a + d) ∈ S) :
    ∃ K : ℕ, ∀ v₁ v₂ : α → ℕ, (∀ a : α, threshModRel K d (v₁ a) (v₂ a)) →
      (v₁ ∈ S ↔ v₂ ∈ S) := by
  cases nonempty_fintype α
  have hshift : ∀ (r : α → Fin d) {q₁ q₂ : α → ℕ},
      (fun a ↦ (r a).val + d * q₁ a) ∈ S → q₁ ≤ q₂ →
      (fun a ↦ (r a).val + d * q₂ a) ∈ S := by
    intro r q₁ q₂ hq₁ hle
    have hsum : ∀ n : ℕ, ∀ {p q : α → ℕ}, p ≤ q → (∑ a : α, (q a - p a)) = n →
        (fun a ↦ (r a).val + d * p a) ∈ S → (fun a ↦ (r a).val + d * q a) ∈ S := by
      intro n
      induction n with
      | zero =>
        intro p q hpq h0 hpS
        have hpq_eq : p = q := by
          ext a
          have ha : q a - p a = 0 :=
            Nat.eq_zero_of_le_zero ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
              (Finset.mem_univ a)).trans h0.le)
          have hle_a : p a ≤ q a := hpq a
          omega
        exact hpq_eq ▸ hpS
      | succ n ih =>
        intro p q hpq hsn hpS
        have hex : ∃ a : α, p a < q a := by
          by_contra hno
          push Not at hno
          have : (∑ a : α, (q a - p a)) = 0 :=
            Finset.sum_eq_zero fun a _ ↦ Nat.sub_eq_zero_of_le (hno a)
          omega
        obtain ⟨a₀, ha₀⟩ := hex
        let p' : α → ℕ := Function.update p a₀ (p a₀ + 1)
        have hp'q : p' ≤ q := by
          intro a
          by_cases ha : a = a₀
          · subst ha; simp only [p', Function.update_self]; omega
          · simp only [p', Function.update_of_ne ha]; exact hpq a
        have hp'S : (fun a ↦ (r a).val + d * p' a) ∈ S := by
          have heq : (fun a ↦ (r a).val + d * p' a) =
              Function.update (fun a ↦ (r a).val + d * p a) a₀
                (((r a₀).val + d * p a₀) + d) := by
            ext a
            by_cases ha : a = a₀
            · subst ha; simp only [p', Function.update_self]; ring
            · simp [p', Function.update_of_ne ha]
          rw [heq]
          exact hstep _ hpS a₀
        refine ih hp'q ?_ hp'S
        rw [← Finset.add_sum_erase Finset.univ (fun a ↦ q a - p' a) (Finset.mem_univ a₀)]
        have hsum_old :=
          (Finset.add_sum_erase Finset.univ (fun a ↦ q a - p a) (Finset.mem_univ a₀)).symm
        have hrest : ∑ a ∈ Finset.univ.erase a₀, (q a - p' a) =
            ∑ a ∈ Finset.univ.erase a₀, (q a - p a) :=
          Finset.sum_congr rfl fun a ha ↦ by
            simp [p', Function.update_of_ne (Finset.mem_erase.mp ha).1]
        rw [hrest]
        simp only [p', Function.update_self]
        omega
    exact hsum (∑ a : α, (q₂ a - q₁ a)) hle rfl hq₁
  choose M _ hM using fun r : α → Fin d ↦
    exists_finset_minimal_of_upwardClosed {q : α → ℕ | (fun a ↦ (r a).val + d * q a) ∈ S}
      (fun _ _ hp hpq ↦ hshift r hp hpq)
  let boundOf (r : α → Fin d) : ℕ :=
    (M r).sup fun m ↦ Finset.univ.sup fun a : α ↦ (r a).val + d * m a
  let K : ℕ := Finset.univ.sup boundOf
  have hK_ge : ∀ (r : α → Fin d) {m : α → ℕ}, m ∈ M r → ∀ a : α,
      (r a).val + d * m a ≤ K := by
    intro r m hm a
    refine le_trans ?_ (Finset.le_sup (f := boundOf) (Finset.mem_univ r))
    refine le_trans ?_ (Finset.le_sup (f := fun m : α → ℕ ↦
      Finset.univ.sup fun b : α ↦ (r b).val + d * m b) hm)
    exact Finset.le_sup (f := fun b : α ↦ (r b).val + d * m b) (Finset.mem_univ a)
  have one_dir : ∀ {v₁ v₂ : α → ℕ}, (∀ a : α, threshModRel K d (v₁ a) (v₂ a)) →
      v₁ ∈ S → v₂ ∈ S := by
    intro v₁ v₂ hrel hv₁
    let r : α → Fin d := fun a ↦ ⟨v₁ a % d, Nat.mod_lt _ hd⟩
    have hrmod : ∀ a : α, v₂ a % d = (r a).val := by
      intro a
      rcases hrel a with heq | ⟨_, _, hm⟩
      · simp [r, heq]
      · simp [r, hm]
    let q₁ : α → ℕ := fun a ↦ v₁ a / d
    let q₂ : α → ℕ := fun a ↦ v₂ a / d
    have hv₁_eq : (fun a ↦ (r a).val + d * q₁ a) = v₁ := by
      ext a
      exact Nat.mod_add_div (v₁ a) d
    have hv₂_eq : (fun a ↦ (r a).val + d * q₂ a) = v₂ := by
      ext a
      simpa only [hrmod a] using Nat.mod_add_div (v₂ a) d
    have hq₁S : (fun a ↦ (r a).val + d * q₁ a) ∈ S := by rwa [hv₁_eq]
    obtain ⟨m, hm, hmq₁⟩ := (hM r q₁).mp hq₁S
    have hmq₂ : m ≤ q₂ := by
      intro a
      rcases hrel a with heq | ⟨_, hv₂K, _⟩
      · simpa only [q₁, q₂, heq] using hmq₁ a
      · have hle : (r a).val + d * m a ≤ (r a).val + d * q₂ a := by
          calc
            (r a).val + d * m a ≤ K := hK_ge r hm a
            _ ≤ v₂ a := hv₂K
            _ = (r a).val + d * q₂ a := (congr_fun hv₂_eq a).symm
        exact Nat.le_of_mul_le_mul_left (Nat.le_of_add_le_add_left hle) hd
    exact hv₂_eq ▸ (hM r q₂).mpr ⟨m, hm, hmq₂⟩
  refine ⟨K, fun v₁ v₂ hrel ↦ ⟨one_dir hrel, one_dir fun a ↦ ?_⟩⟩
  exact (threshModSetoid K d).symm (hrel a)

/-- For any finite alphabet `α`, finite group `H`, and monoid morphism `μ : FreeMonoid α →* H`,
there exist a finite commutative monoid `N` and a surjective morphism `η : FreeMonoid α →* N` that
simultaneously recognizes `commClosure ((μ ∘ FreeMonoid.ofList) ⁻¹' {g})` for every `g : H`. -/
theorem exists_commMonoid_recognizing_commClosure_fibers [Finite α] [DecidableEq α]
    {H : Type*} [Group H] [Finite H] (μ : FreeMonoid α →* H) :
    ∃ (N : Type) (_ : CommMonoid N) (_ : Finite N) (η : FreeMonoid α →* N),
      Function.Surjective η ∧
      ∀ g : H, RecognizedBy (commClosure ((μ ∘ FreeMonoid.ofList) ⁻¹' {g})) η := by
  classical
  cases nonempty_fintype α
  cases nonempty_fintype H
  let d : ℕ := Fintype.card H
  have hd : 0 < d := Fintype.card_pos
  have hstep : ∀ (g : H) (v : α → ℕ),
      v ∈ parikhImage ((μ ∘ FreeMonoid.ofList) ⁻¹' {g}) →
      ∀ a : α, Function.update v a (v a + d) ∈ parikhImage ((μ ∘ FreeMonoid.ofList) ⁻¹' {g}) := by
    rintro g _ ⟨w, hw, rfl⟩ a
    simp only [Set.mem_preimage, Function.comp_apply, Set.mem_singleton_iff] at hw
    let w' : List α := List.replicate d a ++ w
    refine ⟨w', ?_, ?_⟩
    · simp only [Set.mem_preimage, Function.comp_apply, Set.mem_singleton_iff, w']
      rw [FreeMonoid.ofList_append, map_mul, hw]
      have hrep : ∀ n : ℕ, μ (FreeMonoid.ofList (List.replicate n a)) =
        μ (FreeMonoid.of a) ^ n := by
        intro n
        induction n with
        | zero => simp
        | succ n ih =>
          rw [List.replicate_succ, FreeMonoid.ofList_cons, map_mul, ih, pow_succ']
      rw [hrep d, pow_card_eq_one, one_mul]
    · ext b
      by_cases hb : b = a
      · subst hb
        simp [w', parikhWord, List.count_append, Nat.add_comm]
      · simp [w', parikhWord, List.count_append, List.count_replicate, hb, Ne.symm hb]
  choose Kg hKg using fun g : H ↦
    exists_threshold_of_mod_upwardClosed hd (parikhImage ((μ ∘ FreeMonoid.ofList) ⁻¹' {g}))
      (hstep g)
  let K : ℕ := Finset.univ.sup Kg
  have hmono : ∀ {K₁ K₂ x y : ℕ}, K₁ ≤ K₂ → threshModRel K₂ d x y → threshModRel K₁ d x y := by
    rintro K₁ K₂ x y hle (rfl | ⟨hx, hy, hm⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨le_trans hle hx, le_trans hle hy, hm⟩
  let M₀ := α → ThreshMod K d
  have : Finite (ThreshMod K d) := finite_threshMod K d hd
  have : Finite M₀ := Pi.finite
  let η₀ : FreeMonoid α →* M₀ :=
    FreeMonoid.lift fun a : α ↦ fun b : α ↦ threshModOfNat K d (if a = b then 1 else 0)
  have hη₀_apply : ∀ (w : List α) (b : α),
      η₀ (FreeMonoid.ofList w) b = threshModOfNat K d (parikhWord w b) := by
    intro w b
    induction w with
    | nil => rfl
    | cons a w ih =>
      rw [FreeMonoid.ofList_cons, map_mul, Pi.mul_apply, ih]
      change threshModOfNat K d (if a = b then 1 else 0) * threshModOfNat K d (w.count b) =
        threshModOfNat K d ((a :: w).count b)
      rw [← threshModOfNat_add]
      congr 1
      by_cases hab : a = b
      · subst hab; simp [Nat.add_comm]
      · simp [hab]
  let SubN : Submonoid M₀ := MonoidHom.mrange η₀
  have : Finite SubN := Subtype.finite
  cases nonempty_fintype SubN
  let nCard := Fintype.card SubN
  let e : SubN ≃ Fin nCard := Fintype.equivFin SubN
  let cmFin : CommMonoid (Fin nCard) :=
    { one := e 1
      mul := fun x y ↦ e (e.symm x * e.symm y)
      npow := fun k x ↦ e (e.symm x ^ k)
      npow_zero := fun x ↦ by change e (e.symm x ^ 0) = e 1; rw [pow_zero]
      npow_succ := fun k x ↦ by
        change e (e.symm x ^ (k + 1)) = e (e.symm (e (e.symm x ^ k)) * e.symm x)
        rw [pow_succ, e.symm_apply_apply]
      mul_assoc := fun x y z ↦ by
        change e (e.symm (e (e.symm x * e.symm y)) * e.symm z) =
          e (e.symm x * e.symm (e (e.symm y * e.symm z)))
        simp only [e.symm_apply_apply, mul_assoc]
      one_mul := fun x ↦ by
        change e (e.symm (e 1) * e.symm x) = x
        simp only [e.symm_apply_apply, one_mul, e.apply_symm_apply]
      mul_one := fun x ↦ by
        change e (e.symm x * e.symm (e 1)) = x
        simp only [e.symm_apply_apply, mul_one, e.apply_symm_apply]
      mul_comm := fun x y ↦ by
        change e (e.symm x * e.symm y) = e (e.symm y * e.symm x)
        rw [mul_comm] }
  let eHom : @MonoidHom SubN (Fin nCard) _ cmFin.toMulOneClass.toMulOne :=
    let _ := cmFin
    { toFun := e
      map_one' := rfl
      map_mul' := fun x y ↦ by
        change e (x * y) = e (e.symm (e x) * e.symm (e y))
        simp only [e.symm_apply_apply] }
  refine ⟨Fin nCard, cmFin, inferInstance,
    let _ := cmFin; eHom.comp (MonoidHom.mrangeRestrict η₀),
    e.surjective.comp (MonoidHom.mrangeRestrict_surjective η₀), fun g ↦ ?_⟩
  rw [recognizedBy_iff_forall]
  intro u v huv
  have huv' : η₀ (FreeMonoid.ofList u) = η₀ (FreeMonoid.ofList v) :=
    congrArg Subtype.val (e.injective huv)
  have hrel : ∀ a : α, threshModRel (Kg g) d (parikhWord u a) (parikhWord v a) := by
    intro a
    refine hmono (Finset.le_sup (f := Kg) (Finset.mem_univ g)) ?_
    exact threshModOfNat_eq_iff.mp (by rw [← hη₀_apply u a, ← hη₀_apply v a, huv'])
  exact hKg g (parikhWord u) (parikhWord v) hrel

/-- **Cano Gómez–Guaiana–Pin Theorem** (ICALP 2008, Theorem 3.1): the commutative closure of any
group language over a finite alphabet is regular. -/
theorem IsGroupLanguage.isRegular_commClosure [Finite α] [DecidableEq α] {L : _root_.Language α}
    (hL : IsGroupLanguage L) : (commClosure L).IsRegular := by
  obtain ⟨H, _, _, μ, P, rfl⟩ := hL
  obtain ⟨N, _, _, η, -, hfib⟩ := exists_commMonoid_recognizing_commClosure_fibers μ
  refine IsRegular.of_recognizedBy (φ := η) ?_
  rw [recognizedBy_iff_forall]
  intro u v huv
  have step : ∀ {x y : List α}, η (FreeMonoid.ofList x) = η (FreeMonoid.ofList y) →
      x ∈ commClosure ((μ ∘ FreeMonoid.ofList) ⁻¹' P) →
      y ∈ commClosure ((μ ∘ FreeMonoid.ofList) ⁻¹' P) := by
    rintro x y hxy ⟨w, hwP, hwx⟩
    have hx_fib : x ∈ commClosure ((μ ∘ FreeMonoid.ofList) ⁻¹' {μ (FreeMonoid.ofList w)}) :=
      ⟨w, rfl, hwx⟩
    have hy_fib : y ∈ commClosure ((μ ∘ FreeMonoid.ofList) ⁻¹' {μ (FreeMonoid.ofList w)}) :=
      ((recognizedBy_iff_forall.mp (hfib _)) x y hxy).mp hx_fib
    obtain ⟨w', hw', hw'y⟩ := hy_fib
    simp only [Set.mem_preimage, Function.comp_apply, Set.mem_singleton_iff] at hw'
    exact ⟨w', by simpa [hw'] using hwP, hw'y⟩
  exact ⟨step huv, step huv.symm⟩

-- Non-vacuity check: parity of `true`-occurrences in `List Bool` is a group language whose
-- commutative closure is regular.
private theorem evenTrue_isGroupLanguage :
    IsGroupLanguage ({w : List Bool | Even (w.count true)} : _root_.Language Bool) := by
  let grpBool : Group Bool :=
    { one := false
      mul := xor
      inv := id
      mul_assoc := Bool.xor_assoc
      one_mul := Bool.false_xor
      mul_one := Bool.xor_false
      inv_mul_cancel := Bool.xor_self }
  let μ : @MonoidHom (FreeMonoid Bool) Bool _ grpBool.toMulOneClass.toMulOne :=
    let _ := grpBool; FreeMonoid.lift id
  refine ⟨Bool, grpBool, inferInstance, μ, {false}, ?_⟩
  let _ := grpBool
  ext w
  change Even (w.count true) ↔ μ (FreeMonoid.ofList w) = false
  induction w with
  | nil => simp; rfl
  | cons b w ih =>
    have hmul : ∀ x y : Bool, x * y = xor x y := fun _ _ ↦ rfl
    cases b
    · simpa [μ, FreeMonoid.ofList_cons, map_mul μ, hmul] using ih
    · simp only [List.count_cons_self, FreeMonoid.ofList_cons, map_mul μ, μ,
        FreeMonoid.lift_eval_of, id_eq, hmul, Nat.even_add_one, ih]
      cases (μ (FreeMonoid.ofList w)) <;> simp

end Parikh

end Language

end PaperLib
