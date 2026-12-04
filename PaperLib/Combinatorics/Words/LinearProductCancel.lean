module

public import Mathlib.Algebra.FreeMonoid.Basic
public import Mathlib.Algebra.Group.TypeTags.Basic
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Finset.Union
public import Mathlib.Data.Finsupp.Basic
public import Mathlib.Data.Finsupp.Defs
public import Mathlib.Data.Finsupp.Single

import Mathlib.Data.Finset.Max
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.TakeDrop

/-!
# Linear-Product Cancellation in Free Monoids and Free Commutative Monoids

This module develops finite-set product cancellation under linearity (squarefreeness) in both the
noncommutative free monoid `FreeMonoid α` and the free commutative monoid
`Multiplicative (α →₀ ℕ)`:

1. **Free monoid (`FreeMonoid α`)**: a word `w` is *linear* (`FreeMonoid.IsLinearWord w`) if its
   letter list `w.toList` has no duplicates (`Nodup`). For finite sets `P Q : Finset (FreeMonoid α)`
   with product `FreeMonoid.mulWordFinset P Q`, whenever `P` is nonempty and every product in
   `mulFinset P Q` is linear, `mulFinset P Q = mulFinset P R` implies `Q = R` (both left and
   right cancellation).
2. **Free commutative monoid (`Multiplicative (α →₀ ℕ)`)**: an element `w` is *linear*
   (`Finsupp.IsLinearMult w`) if every multiplicity is at most `1`. Whenever `P` is nonempty and
   every product in `Finsupp.mulMultFinset P Q` is linear, `mulFinset P Q = mulFinset P R` implies
   `Q = R` (both left and right cancellation).
3. **Sharpness counterexamples and positive witnesses**: explicit counterexamples on a single
   generator `x` (`P = {x, x^2}`, `Q = {x, x^3}`, `R = {x, x^2, x^3}`) show that cancellation
   fails in both monoids without the linearity assumption, accompanied by positive linear witnesses.

## Main declarations

* `FreeMonoid.IsLinearWord`, `FreeMonoid.isLinearWord_def`, `FreeMonoid.isLinearWord_iff`,
  `FreeMonoid.isLinearWord_one`, `FreeMonoid.isLinearWord_of`,
  `FreeMonoid.isLinearWord_mul_disjoint_iff`: squarefree words in `FreeMonoid α`.
* `FreeMonoid.mulWordFinset`, `FreeMonoid.mulWordFinset_def`, `FreeMonoid.mem_mulWordFinset`,
  `FreeMonoid.mul_mem_mulFinset`, `FreeMonoid.mulWordFinset_nonempty`,
  `FreeMonoid.mulWordFinset_assoc`,
  `FreeMonoid.mulFinset_cancel_left_of_linear`, `FreeMonoid.mulFinset_cancel_right_of_linear`,
  `FreeMonoid.exists_non_cancel_mulFinset`, `FreeMonoid.linear_cancel_witness_fin_three`:
  finite-set product cancellation in `FreeMonoid α` and witnesses.
* `Finsupp.IsLinearMult`, `Finsupp.isLinearMult_def`, `Finsupp.isLinearMult_iff`,
  `Finsupp.isLinearMult_one`, `Finsupp.isLinearMult_ofAdd_single`,
  `Finsupp.isLinearMult_mul_disjoint_iff`: squarefree monomials in `Multiplicative (α →₀ ℕ)`.
* `Finsupp.mulMultFinset`, `Finsupp.mulMultFinset_def`, `Finsupp.mem_mulMultFinset`,
  `Finsupp.mul_mem_mulFinset`, `Finsupp.mulMultFinset_nonempty`, `Finsupp.mulFinset_comm`,
  `Finsupp.mulMultFinset_assoc`, `Finsupp.mulFinset_cancel_left_of_linear`,
  `Finsupp.mulFinset_cancel_right_of_linear`, `Finsupp.exists_non_cancel_mulFinset`,
  `Finsupp.linear_cancel_witness_fin_three`: finite-set product cancellation in
  `Multiplicative (α →₀ ℕ)` and witnesses.
-/

public section

namespace FreeMonoid

section LinearWord

variable {α : Type*}

/-- A word `w : FreeMonoid α` is *linear* (squarefree) if its underlying list has no repeated
letters (`w.toList.Nodup`). -/
@[expose] def IsLinearWord (w : FreeMonoid α) : Prop :=
  w.toList.Nodup

/-- Definitional equation for `FreeMonoid.IsLinearWord`. -/
theorem isLinearWord_def (w : FreeMonoid α) : IsLinearWord w = w.toList.Nodup := rfl

@[simp, grind =]
theorem isLinearWord_iff {w : FreeMonoid α} : w.IsLinearWord ↔ w.toList.Nodup := Iff.rfl

/-- The empty word `1 : FreeMonoid α` is linear. -/
theorem isLinearWord_one : (1 : FreeMonoid α).IsLinearWord := by
  simp [isLinearWord_iff]

/-- Every single-letter word `FreeMonoid.of a` is linear. -/
theorem isLinearWord_of (a : α) : (of a).IsLinearWord := by
  simp [isLinearWord_iff]

/-- A product `u * v` in `FreeMonoid α` is linear if and only if `u` and `v` are linear and their
letter lists are disjoint. -/
theorem isLinearWord_mul_disjoint_iff {u v : FreeMonoid α} :
    (u * v).IsLinearWord ↔ u.IsLinearWord ∧ v.IsLinearWord ∧ List.Disjoint u.toList v.toList := by
  simp only [isLinearWord_iff, toList_mul, List.nodup_append']

/-- If `u * v` is linear, then `u` is linear. -/
theorem IsLinearWord.left_of_mul {u v : FreeMonoid α} (h : (u * v).IsLinearWord) :
    u.IsLinearWord :=
  (isLinearWord_mul_disjoint_iff.mp h).1

/-- If `u * v` is linear, then `v` is linear. -/
theorem IsLinearWord.right_of_mul {u v : FreeMonoid α} (h : (u * v).IsLinearWord) :
    v.IsLinearWord :=
  (isLinearWord_mul_disjoint_iff.mp h).2.1

/-- If `u * v` is linear, then `u.toList` and `v.toList` are disjoint. -/
theorem IsLinearWord.disjoint_of_mul {u v : FreeMonoid α} (h : (u * v).IsLinearWord) :
    List.Disjoint u.toList v.toList :=
  (isLinearWord_mul_disjoint_iff.mp h).2.2

end LinearWord

section MulFinset

variable {α : Type*} [DecidableEq α]

/-- Local decidable equality on `FreeMonoid α` induced by equality of letter lists. -/
local instance instDecidableEqFreeMonoidLinearProductCancel :
    DecidableEq (FreeMonoid α) :=
  fun a b ↦ decidable_of_iff (a.toList = b.toList) FreeMonoid.ext_iff.symm

/-- Elementwise product `P * Q` of two finite subsets `P Q : Finset (FreeMonoid α)`. -/
@[expose] def mulWordFinset (P Q : Finset (FreeMonoid α)) : Finset (FreeMonoid α) :=
  P.biUnion fun u ↦ Q.image (u * ·)

/-- Definitional equation for `FreeMonoid.mulWordFinset` under the decidable equality derived from
`toList`. -/
theorem mulWordFinset_def (P Q : Finset (FreeMonoid α)) :
    mulWordFinset P Q = P.biUnion fun u ↦ Q.image (u * ·) := rfl

@[simp, grind =]
theorem mem_mulWordFinset {P Q : Finset (FreeMonoid α)} {w : FreeMonoid α} :
    w ∈ mulWordFinset P Q ↔ ∃ u ∈ P, ∃ v ∈ Q, u * v = w := by
  simp [mulWordFinset_def]

/-- If `u ∈ P` and `v ∈ Q`, then `u * v ∈ mulWordFinset P Q`. -/
theorem mul_mem_mulFinset {P Q : Finset (FreeMonoid α)} {u v : FreeMonoid α}
    (hu : u ∈ P) (hv : v ∈ Q) : u * v ∈ mulWordFinset P Q :=
  mem_mulWordFinset.mpr ⟨u, hu, v, hv, rfl⟩

/-- Nonemptiness of `FreeMonoid.mulWordFinset`. -/
@[simp]
theorem mulWordFinset_nonempty {P Q : Finset (FreeMonoid α)} :
    (mulWordFinset P Q).Nonempty ↔ P.Nonempty ∧ Q.Nonempty := by
  constructor
  · rintro ⟨w, hw⟩
    obtain ⟨u, hu, v, hv, _⟩ := mem_mulWordFinset.mp hw
    exact ⟨⟨u, hu⟩, ⟨v, hv⟩⟩
  · rintro ⟨⟨u, hu⟩, ⟨v, hv⟩⟩
    exact ⟨u * v, mul_mem_mulFinset hu hv⟩

@[simp]
theorem mulFinset_empty_left (Q : Finset (FreeMonoid α)) : mulWordFinset ∅ Q = ∅ := by
  ext w
  simp

@[simp]
theorem mulFinset_empty_right (P : Finset (FreeMonoid α)) : mulWordFinset P ∅ = ∅ := by
  ext w
  simp

@[simp]
theorem mulFinset_one_left (Q : Finset (FreeMonoid α)) : mulWordFinset {1} Q = Q := by
  ext w
  simp

@[simp]
theorem mulFinset_one_right (P : Finset (FreeMonoid α)) : mulWordFinset P {1} = P := by
  ext w
  simp

/-- Associativity of `FreeMonoid.mulWordFinset`. -/
theorem mulWordFinset_assoc (P Q R : Finset (FreeMonoid α)) :
    mulWordFinset (mulWordFinset P Q) R = mulWordFinset P (mulWordFinset Q R) := by
  ext w
  simp only [mem_mulWordFinset]
  constructor
  · rintro ⟨uv, ⟨u, hu, v, hv, rfl⟩, z, hz, rfl⟩
    exact ⟨u, hu, v * z, ⟨v, hv, z, hz, rfl⟩, (mul_assoc u v z).symm⟩
  · rintro ⟨u, hu, vz, ⟨v, hv, z, hz, rfl⟩, rfl⟩
    exact ⟨u * v, ⟨u, hu, v, hv, rfl⟩, z, hz, mul_assoc u v z⟩

private theorem list_append_eq_append_of_length_le {β : Type*} {a b c d : List β}
    (h : a ++ b = c ++ d) (hle : c.length ≤ a.length) :
    ∃ t : List β, a = c ++ t ∧ d = t ++ b := by
  have htake : a.take c.length = c := by
    calc
      a.take c.length = (a ++ b).take c.length := (List.take_append_of_le_length hle).symm
      _ = (c ++ d).take c.length := by rw [h]
      _ = c := List.take_left
  have ha : a = c ++ a.drop c.length := by
    nth_rw 1 [← List.take_append_drop c.length a]
    rw [htake]
  refine ⟨a.drop c.length, ha, ?_⟩
  rw [ha, List.append_assoc] at h
  exact (List.append_cancel_left h).symm

private theorem list_append_eq_append_of_length_le_right {β : Type*} {a b c d : List β}
    (h : a ++ b = c ++ d) (hle : d.length ≤ b.length) :
    ∃ t : List β, b = t ++ d ∧ c = a ++ t := by
  have hrev : b.reverse ++ a.reverse = d.reverse ++ c.reverse := by
    simpa [List.reverse_append] using congrArg List.reverse h
  have hlen : d.reverse.length ≤ b.reverse.length := by simpa using hle
  obtain ⟨t, ht1, ht2⟩ := list_append_eq_append_of_length_le hrev hlen
  refine ⟨t.reverse, ?_, ?_⟩
  · simpa [List.reverse_append] using congrArg List.reverse ht1
  · simpa [List.reverse_append] using congrArg List.reverse ht2

private theorem subset_of_mulFinset_subset_left {P Q R : Finset (FreeMonoid α)}
    (hP : P.Nonempty) (hsub : mulWordFinset P Q ⊆ mulWordFinset P R)
    (hlin : ∀ w ∈ mulWordFinset P R, w.IsLinearWord) : Q ⊆ R := by
  obtain ⟨p₀, hp₀, hp₀_max⟩ := Finset.exists_max_image P (fun p ↦ p.toList.length) hP
  intro q hq
  have hpq : p₀ * q ∈ mulWordFinset P R := hsub (mul_mem_mulFinset hp₀ hq)
  obtain ⟨p', hp', r, hr, h_eq⟩ := mem_mulWordFinset.mp hpq
  have hlist : p₀.toList ++ q.toList = p'.toList ++ r.toList := by
    simpa only [toList_mul] using congrArg FreeMonoid.toList h_eq.symm
  obtain ⟨t, hp₀_eq, hr_eq⟩ :=
    list_append_eq_append_of_length_le hlist (hp₀_max p' hp')
  have hlin_pr : (p₀ * r).IsLinearWord := hlin (p₀ * r) (mul_mem_mulFinset hp₀ hr)
  have hdisj : List.Disjoint p₀.toList r.toList := hlin_pr.disjoint_of_mul
  have ht : t = [] := by
    rw [List.eq_nil_iff_forall_not_mem]
    intro x hx
    have hx1 : x ∈ p₀.toList := hp₀_eq ▸ List.mem_append_right _ hx
    have hx2 : x ∈ r.toList := hr_eq ▸ List.mem_append_left _ hx
    exact hdisj hx1 hx2
  rw [ht, List.nil_append] at hr_eq
  have hqr : q = r := FreeMonoid.ext hr_eq.symm
  exact hqr ▸ hr

private theorem subset_of_mulFinset_subset_right {P Q R : Finset (FreeMonoid α)}
    (hP : P.Nonempty) (hsub : mulWordFinset Q P ⊆ mulWordFinset R P)
    (hlin : ∀ w ∈ mulWordFinset R P, w.IsLinearWord) : Q ⊆ R := by
  obtain ⟨p₀, hp₀, hp₀_max⟩ := Finset.exists_max_image P (fun p ↦ p.toList.length) hP
  intro q hq
  have hqp : q * p₀ ∈ mulWordFinset R P := hsub (mul_mem_mulFinset hq hp₀)
  obtain ⟨r, hr, p', hp', h_eq⟩ := mem_mulWordFinset.mp hqp
  have hlist : q.toList ++ p₀.toList = r.toList ++ p'.toList := by
    simpa only [toList_mul] using congrArg FreeMonoid.toList h_eq.symm
  obtain ⟨t, hp₀_eq, hr_eq⟩ :=
    list_append_eq_append_of_length_le_right hlist (hp₀_max p' hp')
  have hlin_rp : (r * p₀).IsLinearWord := hlin (r * p₀) (mul_mem_mulFinset hr hp₀)
  have hdisj : List.Disjoint r.toList p₀.toList := hlin_rp.disjoint_of_mul
  have ht : t = [] := by
    rw [List.eq_nil_iff_forall_not_mem]
    intro x hx
    have hx1 : x ∈ r.toList := hr_eq ▸ List.mem_append_right _ hx
    have hx2 : x ∈ p₀.toList := hp₀_eq ▸ List.mem_append_left _ hx
    exact hdisj hx1 hx2
  rw [ht, List.append_nil] at hr_eq
  have hqr : q = r := FreeMonoid.ext hr_eq.symm
  exact hqr ▸ hr

/-- Left cancellation for linear products in `FreeMonoid α`: if `P` is nonempty,
`mulWordFinset P Q = mulWordFinset P R`, and every word in `mulWordFinset P Q` is linear,
then `Q = R`. -/
theorem mulFinset_cancel_left_of_linear {P Q R : Finset (FreeMonoid α)}
    (hP : P.Nonempty) (heq : mulWordFinset P Q = mulWordFinset P R)
    (hlin : ∀ w ∈ mulWordFinset P Q, w.IsLinearWord) : Q = R := by
  have hlinR : ∀ w ∈ mulWordFinset P R, w.IsLinearWord := fun w hw ↦ hlin w (heq ▸ hw)
  exact Finset.Subset.antisymm
    (subset_of_mulFinset_subset_left hP heq.subset hlinR)
    (subset_of_mulFinset_subset_left hP heq.symm.subset hlin)

/-- Right cancellation for linear products in `FreeMonoid α`: if `P` is nonempty,
`mulWordFinset Q P = mulWordFinset R P`, and every word in `mulWordFinset Q P` is linear,
then `Q = R`. -/
theorem mulFinset_cancel_right_of_linear {P Q R : Finset (FreeMonoid α)}
    (hP : P.Nonempty) (heq : mulWordFinset Q P = mulWordFinset R P)
    (hlin : ∀ w ∈ mulWordFinset Q P, w.IsLinearWord) : Q = R := by
  have hlinR : ∀ w ∈ mulWordFinset R P, w.IsLinearWord := fun w hw ↦ hlin w (heq ▸ hw)
  exact Finset.Subset.antisymm
    (subset_of_mulFinset_subset_right hP heq.subset hlinR)
    (subset_of_mulFinset_subset_right hP heq.symm.subset hlin)

/-- Counterexample showing that product cancellation in `FreeMonoid` fails without the linearity
assumption: for `x = FreeMonoid.of (0 : Fin 1)`, `P = {x, x ^ 2}`, `Q = {x, x ^ 3}`, and
`R = {x, x ^ 2, x ^ 3}` satisfy `mulWordFinset P Q = mulWordFinset P R` and `Q ≠ R`. -/
theorem exists_non_cancel_mulFinset :
    ∃ P Q R : Finset (FreeMonoid (Fin 1)),
      P.Nonempty ∧ Q.Nonempty ∧ R.Nonempty ∧ mulWordFinset P Q = mulWordFinset P R ∧ Q ≠ R := by
  let x : FreeMonoid (Fin 1) := of 0
  let P : Finset (FreeMonoid (Fin 1)) := {x, x ^ 2}
  let Q : Finset (FreeMonoid (Fin 1)) := {x, x ^ 3}
  let R : Finset (FreeMonoid (Fin 1)) := {x, x ^ 2, x ^ 3}
  refine ⟨P, Q, R, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨x, Finset.mem_insert_self x _⟩
  · exact ⟨x, Finset.mem_insert_self x _⟩
  · exact ⟨x, Finset.mem_insert_self x _⟩
  · ext w
    simp only [mem_mulWordFinset, P, Q, R, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨u, (rfl | rfl), v, (rfl | rfl), rfl⟩
      · exact ⟨x, Or.inl rfl, x, Or.inl rfl, rfl⟩
      · exact ⟨x, Or.inl rfl, x ^ 3, Or.inr (Or.inr rfl), rfl⟩
      · exact ⟨x ^ 2, Or.inr rfl, x, Or.inl rfl, rfl⟩
      · exact ⟨x ^ 2, Or.inr rfl, x ^ 3, Or.inr (Or.inr rfl), rfl⟩
    · rintro ⟨u, (rfl | rfl), v, (rfl | rfl | rfl), rfl⟩
      · exact ⟨x, Or.inl rfl, x, Or.inl rfl, rfl⟩
      · exact ⟨x ^ 2, Or.inr rfl, x, Or.inl rfl, by rw [pow_two, mul_assoc]⟩
      · exact ⟨x, Or.inl rfl, x ^ 3, Or.inr rfl, rfl⟩
      · exact ⟨x ^ 2, Or.inr rfl, x, Or.inl rfl, rfl⟩
      · refine ⟨x, Or.inl rfl, x ^ 3, Or.inr rfl, ?_⟩
        rw [pow_two, pow_succ, pow_two, mul_assoc, mul_assoc]
      · exact ⟨x ^ 2, Or.inr rfl, x ^ 3, Or.inr rfl, rfl⟩
  · intro hQR
    have hx2 : x ^ 2 ∈ R := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
    rw [← hQR] at hx2
    simp only [Q, Finset.mem_insert, Finset.mem_singleton] at hx2
    rcases hx2 with h | h
    · have hlen := congrArg (fun z : FreeMonoid (Fin 1) ↦ z.toList.length) h
      simp [x, pow_two] at hlen
    · have hlen := congrArg (fun z : FreeMonoid (Fin 1) ↦ z.toList.length) h
      simp [x, pow_two, pow_three] at hlen

/-- Positive non-vacuity witness on `FreeMonoid (Fin 3)` where every product word in
`mulWordFinset P Q` is linear and cancellation holds. -/
theorem linear_cancel_witness_fin_three :
    let P : Finset (FreeMonoid (Fin 3)) := {of 0, of 1}
    let Q : Finset (FreeMonoid (Fin 3)) := {1, of 2}
    P.Nonempty ∧ Q.Nonempty ∧ (∀ w ∈ mulWordFinset P Q, w.IsLinearWord) ∧
      ∀ R : Finset (FreeMonoid (Fin 3)), mulWordFinset P Q = mulWordFinset P R → Q = R := by
  intro P Q
  refine ⟨⟨of 0, Finset.mem_insert_self _ _⟩, ⟨1, Finset.mem_insert_self _ _⟩, ?_, ?_⟩
  · intro w hw
    simp only [mem_mulWordFinset, P, Q, Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with ⟨u, (rfl | rfl), v, (rfl | rfl), rfl⟩
    · simp
    · simp [isLinearWord_iff]
    · simp
    · simp [isLinearWord_iff]
  · intro R heq
    refine mulFinset_cancel_left_of_linear (P := P) ⟨of 0, Finset.mem_insert_self _ _⟩ heq ?_
    intro w hw
    simp only [mem_mulWordFinset, P, Q, Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with ⟨u, (rfl | rfl), v, (rfl | rfl), rfl⟩ <;> simp [isLinearWord_iff]

end MulFinset

end FreeMonoid

namespace Finsupp

section LinearMult

variable {α : Type*}

/-- An element `w : Multiplicative (α →₀ ℕ)` is *linear* (squarefree) if every generator occurs
with multiplicity at most `1`. -/
@[expose] def IsLinearMult (w : Multiplicative (α →₀ ℕ)) : Prop :=
  ∀ a : α, Multiplicative.toAdd w a ≤ 1

/-- Definitional equation for `Finsupp.IsLinearMult`. -/
theorem isLinearMult_def (w : Multiplicative (α →₀ ℕ)) :
    IsLinearMult w = ∀ a : α, Multiplicative.toAdd w a ≤ 1 := rfl

@[simp, grind =]
theorem isLinearMult_iff {w : Multiplicative (α →₀ ℕ)} :
    IsLinearMult w ↔ ∀ a : α, Multiplicative.toAdd w a ≤ 1 := Iff.rfl

/-- The unit element `1 : Multiplicative (α →₀ ℕ)` is linear. -/
theorem isLinearMult_one : IsLinearMult (1 : Multiplicative (α →₀ ℕ)) := by
  simp [isLinearMult_iff]

/-- Every single generator `Multiplicative.ofAdd (Finsupp.single a 1)` is linear. -/
theorem isLinearMult_ofAdd_single (a : α) :
    IsLinearMult (Multiplicative.ofAdd (Finsupp.single a (1 : ℕ))) := by
  classical
  intro b
  simp only [toAdd_ofAdd]
  by_cases h : a = b
  · subst h; simp
  · simp [Finsupp.single_eq_of_ne (Ne.symm h)]

/-- A product `u * v` in `Multiplicative (α →₀ ℕ)` is linear if and only if `u` and `v` are
linear and have disjoint supports. -/
theorem isLinearMult_mul_disjoint_iff {u v : Multiplicative (α →₀ ℕ)} :
    IsLinearMult (u * v) ↔
      IsLinearMult u ∧ IsLinearMult v ∧
        Disjoint (Multiplicative.toAdd u).support (Multiplicative.toAdd v).support := by
  simp only [isLinearMult_iff, toAdd_mul, Finsupp.coe_add, Pi.add_apply, Finset.disjoint_left,
    Finsupp.mem_support_iff, ne_eq]
  constructor
  · intro h
    refine ⟨fun a ↦ ?_, fun a ↦ ?_, fun a hau hav ↦ ?_⟩
    · have := h a; omega
    · have := h a; omega
    · have := h a; omega
  · rintro ⟨hu, hv, hdisj⟩ a
    by_cases ha : Multiplicative.toAdd u a = 0
    · have := hv a; omega
    · have h0 : Multiplicative.toAdd v a = 0 := not_not.mp (hdisj ha)
      have := hu a; omega

end LinearMult

section MulFinset

variable {α : Type*} [DecidableEq α]

/-- Elementwise product `P * Q` of two finite subsets `P Q : Finset (Multiplicative (α →₀ ℕ))`. -/
@[expose] noncomputable def mulMultFinset (P Q : Finset (Multiplicative (α →₀ ℕ))) :
    Finset (Multiplicative (α →₀ ℕ)) :=
  P.biUnion fun u ↦ Q.image (u * ·)

/-- Definitional equation for `Finsupp.mulMultFinset`. -/
theorem mulMultFinset_def (P Q : Finset (Multiplicative (α →₀ ℕ))) :
    mulMultFinset P Q = P.biUnion fun u ↦ Q.image (u * ·) := rfl

@[simp, grind =]
theorem mem_mulMultFinset {P Q : Finset (Multiplicative (α →₀ ℕ))}
    {w : Multiplicative (α →₀ ℕ)} :
    w ∈ mulMultFinset P Q ↔ ∃ u ∈ P, ∃ v ∈ Q, u * v = w := by
  simp [mulMultFinset_def]

/-- If `u ∈ P` and `v ∈ Q`, then `u * v ∈ Finsupp.mulMultFinset P Q`. -/
theorem mul_mem_mulFinset {P Q : Finset (Multiplicative (α →₀ ℕ))}
    {u v : Multiplicative (α →₀ ℕ)} (hu : u ∈ P) (hv : v ∈ Q) :
    u * v ∈ mulMultFinset P Q :=
  mem_mulMultFinset.mpr ⟨u, hu, v, hv, rfl⟩

/-- Nonemptiness of `Finsupp.mulMultFinset`. -/
@[simp]
theorem mulMultFinset_nonempty {P Q : Finset (Multiplicative (α →₀ ℕ))} :
    (mulMultFinset P Q).Nonempty ↔ P.Nonempty ∧ Q.Nonempty := by
  constructor
  · rintro ⟨w, hw⟩
    obtain ⟨u, hu, v, hv, _⟩ := mem_mulMultFinset.mp hw
    exact ⟨⟨u, hu⟩, ⟨v, hv⟩⟩
  · rintro ⟨⟨u, hu⟩, ⟨v, hv⟩⟩
    exact ⟨u * v, mul_mem_mulFinset hu hv⟩

@[simp]
theorem mulFinset_empty_left (Q : Finset (Multiplicative (α →₀ ℕ))) :
    mulMultFinset ∅ Q = ∅ := by
  ext w
  simp

@[simp]
theorem mulFinset_empty_right (P : Finset (Multiplicative (α →₀ ℕ))) :
    mulMultFinset P ∅ = ∅ := by
  ext w
  simp

@[simp]
theorem mulFinset_one_left (Q : Finset (Multiplicative (α →₀ ℕ))) :
    mulMultFinset {1} Q = Q := by
  ext w
  simp only [mem_mulMultFinset, Finset.mem_singleton, exists_eq_left, one_mul, exists_eq_right]

@[simp]
theorem mulFinset_one_right (P : Finset (Multiplicative (α →₀ ℕ))) :
    mulMultFinset P {1} = P := by
  ext w
  simp only [mem_mulMultFinset, Finset.mem_singleton, exists_eq_left, mul_one, exists_eq_right]

/-- Commutativity of `Finsupp.mulMultFinset`. -/
theorem mulFinset_comm (P Q : Finset (Multiplicative (α →₀ ℕ))) :
    mulMultFinset P Q = mulMultFinset Q P := by
  ext w
  simp only [mem_mulMultFinset]
  constructor <;> rintro ⟨u, hu, v, hv, rfl⟩ <;> exact ⟨v, hv, u, hu, mul_comm v u⟩

/-- Associativity of `Finsupp.mulMultFinset`. -/
theorem mulMultFinset_assoc (P Q R : Finset (Multiplicative (α →₀ ℕ))) :
    mulMultFinset (mulMultFinset P Q) R = mulMultFinset P (mulMultFinset Q R) := by
  ext w
  simp only [mem_mulMultFinset]
  constructor
  · rintro ⟨uv, ⟨u, hu, v, hv, rfl⟩, z, hz, rfl⟩
    exact ⟨u, hu, v * z, ⟨v, hv, z, hz, rfl⟩, (mul_assoc u v z).symm⟩
  · rintro ⟨u, hu, vz, ⟨v, hv, z, hz, rfl⟩, rfl⟩
    exact ⟨u * v, ⟨u, hu, v, hv, rfl⟩, z, hz, mul_assoc u v z⟩

private theorem subset_of_mulFinset_subset_left {P Q R : Finset (Multiplicative (α →₀ ℕ))}
    (hP : P.Nonempty) (hsub : mulMultFinset P Q ⊆ mulMultFinset P R)
    (hlin : ∀ w ∈ mulMultFinset P R, IsLinearMult w) : Q ⊆ R := by
  obtain ⟨p₀, hp₀, hp₀_max⟩ :=
    Finset.exists_max_image P (fun p ↦ (Multiplicative.toAdd p).support.card) hP
  intro q hq
  have hpq : p₀ * q ∈ mulMultFinset P R := hsub (mul_mem_mulFinset hp₀ hq)
  obtain ⟨p', hp', r, hr, h_eq⟩ := mem_mulMultFinset.mp hpq
  have hlin_pr : IsLinearMult (p₀ * r) := hlin (p₀ * r) (mul_mem_mulFinset hp₀ hr)
  have hlin_p'r : IsLinearMult (p' * r) := hlin (p' * r) (mul_mem_mulFinset hp' hr)
  have hlin_p₀ : IsLinearMult p₀ := (isLinearMult_mul_disjoint_iff.mp hlin_pr).1
  have hlin_p' : IsLinearMult p' := (isLinearMult_mul_disjoint_iff.mp hlin_p'r).1
  have hsupp_sub : (Multiplicative.toAdd p₀).support ⊆ (Multiplicative.toAdd p').support := by
    intro a ha
    rw [Finsupp.mem_support_iff] at ha ⊢
    have hr0 : Multiplicative.toAdd r a = 0 := by
      have := hlin_pr a
      simp only [toAdd_mul, Finsupp.coe_add, Pi.add_apply] at this
      omega
    have hsum : Multiplicative.toAdd p' a + Multiplicative.toAdd r a =
        Multiplicative.toAdd p₀ a + Multiplicative.toAdd q a := by
      simpa [toAdd_mul] using
        congrArg (fun z : Multiplicative (α →₀ ℕ) ↦ Multiplicative.toAdd z a) h_eq
    omega
  have hsupp_eq : (Multiplicative.toAdd p₀).support = (Multiplicative.toAdd p').support :=
    Finset.eq_of_subset_of_card_le hsupp_sub (hp₀_max p' hp')
  have hp_eq : p₀ = p' := by
    apply Multiplicative.toAdd.injective
    ext a
    by_cases ha : a ∈ (Multiplicative.toAdd p₀).support
    · have ha' : a ∈ (Multiplicative.toAdd p').support := hsupp_eq ▸ ha
      rw [Finsupp.mem_support_iff] at ha ha'
      have h1 := hlin_p₀ a
      have h2 := hlin_p' a
      omega
    · have ha' : a ∉ (Multiplicative.toAdd p').support := hsupp_eq ▸ ha
      rw [Finsupp.notMem_support_iff] at ha ha'
      rw [ha, ha']
  rw [← hp_eq] at h_eq
  have hqr : r = q := mul_left_cancel h_eq
  exact hqr ▸ hr

/-- Left cancellation for linear products in the free commutative monoid
`Multiplicative (α →₀ ℕ)`: if `P` is nonempty, `mulMultFinset P Q = mulMultFinset P R`, and every
element of `mulMultFinset P Q` is linear, then `Q = R`. -/
theorem mulFinset_cancel_left_of_linear {P Q R : Finset (Multiplicative (α →₀ ℕ))}
    (hP : P.Nonempty) (heq : mulMultFinset P Q = mulMultFinset P R)
    (hlin : ∀ w ∈ mulMultFinset P Q, IsLinearMult w) : Q = R := by
  have hlinR : ∀ w ∈ mulMultFinset P R, IsLinearMult w := fun w hw ↦ hlin w (heq ▸ hw)
  exact Finset.Subset.antisymm
    (subset_of_mulFinset_subset_left hP heq.subset hlinR)
    (subset_of_mulFinset_subset_left hP heq.symm.subset hlin)

/-- Right cancellation for linear products in the free commutative monoid
`Multiplicative (α →₀ ℕ)`: if `P` is nonempty, `mulMultFinset Q P = mulMultFinset R P`, and every
element of `mulMultFinset Q P` is linear, then `Q = R`. -/
theorem mulFinset_cancel_right_of_linear {P Q R : Finset (Multiplicative (α →₀ ℕ))}
    (hP : P.Nonempty) (heq : mulMultFinset Q P = mulMultFinset R P)
    (hlin : ∀ w ∈ mulMultFinset Q P, IsLinearMult w) : Q = R := by
  rw [mulFinset_comm Q P, mulFinset_comm R P] at heq
  rw [mulFinset_comm Q P] at hlin
  exact mulFinset_cancel_left_of_linear hP heq hlin

/-- Counterexample showing that product cancellation in `Multiplicative (α →₀ ℕ)` fails without
the linearity assumption: for `x = Multiplicative.ofAdd (Finsupp.single (0 : Fin 1) 1)`,
`P = {x, x ^ 2}`, `Q = {x, x ^ 3}`, and `R = {x, x ^ 2, x ^ 3}` satisfy
`mulMultFinset P Q = mulMultFinset P R` and `Q ≠ R`. -/
theorem exists_non_cancel_mulFinset :
    ∃ P Q R : Finset (Multiplicative (Fin 1 →₀ ℕ)),
      P.Nonempty ∧ Q.Nonempty ∧ R.Nonempty ∧ mulMultFinset P Q = mulMultFinset P R ∧ Q ≠ R := by
  let x : Multiplicative (Fin 1 →₀ ℕ) := Multiplicative.ofAdd (Finsupp.single (0 : Fin 1) 1)
  let P : Finset (Multiplicative (Fin 1 →₀ ℕ)) := {x, x ^ 2}
  let Q : Finset (Multiplicative (Fin 1 →₀ ℕ)) := {x, x ^ 3}
  let R : Finset (Multiplicative (Fin 1 →₀ ℕ)) := {x, x ^ 2, x ^ 3}
  refine ⟨P, Q, R, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨x, Finset.mem_insert_self x _⟩
  · exact ⟨x, Finset.mem_insert_self x _⟩
  · exact ⟨x, Finset.mem_insert_self x _⟩
  · ext w
    simp only [mem_mulMultFinset, P, Q, R, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨u, (rfl | rfl), v, (rfl | rfl), rfl⟩
      · exact ⟨x, Or.inl rfl, x, Or.inl rfl, rfl⟩
      · exact ⟨x, Or.inl rfl, x ^ 3, Or.inr (Or.inr rfl), rfl⟩
      · exact ⟨x ^ 2, Or.inr rfl, x, Or.inl rfl, rfl⟩
      · exact ⟨x ^ 2, Or.inr rfl, x ^ 3, Or.inr (Or.inr rfl), rfl⟩
    · rintro ⟨u, (rfl | rfl), v, (rfl | rfl | rfl), rfl⟩
      · exact ⟨x, Or.inl rfl, x, Or.inl rfl, rfl⟩
      · exact ⟨x ^ 2, Or.inr rfl, x, Or.inl rfl, by rw [pow_two, mul_assoc]⟩
      · exact ⟨x, Or.inl rfl, x ^ 3, Or.inr rfl, rfl⟩
      · exact ⟨x ^ 2, Or.inr rfl, x, Or.inl rfl, rfl⟩
      · refine ⟨x, Or.inl rfl, x ^ 3, Or.inr rfl, ?_⟩
        rw [pow_two, pow_succ, pow_two, mul_assoc, mul_assoc]
      · exact ⟨x ^ 2, Or.inr rfl, x ^ 3, Or.inr rfl, rfl⟩
  · intro hQR
    have hx2 : x ^ 2 ∈ R := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
    rw [← hQR] at hx2
    simp only [Q, Finset.mem_insert, Finset.mem_singleton] at hx2
    rcases hx2 with h | h
    · have hv := congrArg (fun z : Multiplicative (Fin 1 →₀ ℕ) ↦ Multiplicative.toAdd z 0) h
      simp [x, pow_two] at hv
    · have hv := congrArg (fun z : Multiplicative (Fin 1 →₀ ℕ) ↦ Multiplicative.toAdd z 0) h
      simp [x, pow_two, pow_three] at hv

/-- Positive non-vacuity witness on `Multiplicative (Fin 3 →₀ ℕ)` where every product in
`mulMultFinset P Q` is linear and cancellation holds. -/
theorem linear_cancel_witness_fin_three :
    let e : Fin 3 → Multiplicative (Fin 3 →₀ ℕ) :=
      fun i ↦ Multiplicative.ofAdd (Finsupp.single i 1)
    let P : Finset (Multiplicative (Fin 3 →₀ ℕ)) := {e 0, e 1}
    let Q : Finset (Multiplicative (Fin 3 →₀ ℕ)) := {1, e 2}
    P.Nonempty ∧ Q.Nonempty ∧ (∀ w ∈ mulMultFinset P Q, IsLinearMult w) ∧
      ∀ R : Finset (Multiplicative (Fin 3 →₀ ℕ)),
        mulMultFinset P Q = mulMultFinset P R → Q = R := by
  intro e P Q
  refine ⟨⟨e 0, Finset.mem_insert_self _ _⟩, ⟨1, Finset.mem_insert_self _ _⟩, ?_, ?_⟩
  · intro w hw
    simp only [mem_mulMultFinset, P, Q, Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with ⟨u, (rfl | rfl), v, (rfl | rfl), rfl⟩
    · rw [mul_one]; exact isLinearMult_ofAdd_single 0
    · rw [isLinearMult_mul_disjoint_iff]
      refine ⟨isLinearMult_ofAdd_single 0, isLinearMult_ofAdd_single 2, ?_⟩
      simp [e]
    · rw [mul_one]; exact isLinearMult_ofAdd_single 1
    · rw [isLinearMult_mul_disjoint_iff]
      refine ⟨isLinearMult_ofAdd_single 1, isLinearMult_ofAdd_single 2, ?_⟩
      simp [e]
  · intro R heq
    refine mulFinset_cancel_left_of_linear (P := P) ⟨e 0, Finset.mem_insert_self _ _⟩ heq ?_
    intro w hw
    simp only [mem_mulMultFinset, P, Q, Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with ⟨u, (rfl | rfl), v, (rfl | rfl), rfl⟩
    · rw [mul_one]; exact isLinearMult_ofAdd_single 0
    · rw [isLinearMult_mul_disjoint_iff]
      refine ⟨isLinearMult_ofAdd_single 0, isLinearMult_ofAdd_single 2, ?_⟩
      simp [e]
    · rw [mul_one]; exact isLinearMult_ofAdd_single 1
    · rw [isLinearMult_mul_disjoint_iff]
      refine ⟨isLinearMult_ofAdd_single 1, isLinearMult_ofAdd_single 2, ?_⟩
      simp [e]

end MulFinset

end Finsupp
