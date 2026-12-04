module

public import Mathlib.Algebra.Group.Commute.Defs
public import Mathlib.Algebra.Group.Submonoid.Defs
public import Mathlib.Basic.Finite.Defs
public import Mathlib.Data.List.TFAE
import Mathlib.Algebra.Group.Commute.Units
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.GroupTheory.Perm.Fin

/-!
# Regular Elements, Green's $\mathcal{J}$-Preorder, and Unions of Subgroups in Monoids

This module develops the basic algebraic theory of group-regular (strongly regular) elements,
subgroups of monoids (subsets forming a group under the ambient multiplication), Green's
$\mathcal{J}$-preorder, and the commuting divisibility relation in semigroups and monoids,
proved under standard Lean axioms.

## Main definitions

- `PaperLib.Semigroup.IsJBelow` and `PaperLib.Semigroup.JEquiv`: Green's $\mathcal{J}$-preorder
  and equivalence relation on a semigroup.
- `PaperLib.Monoid.IsRegular`: group-regularity of an element `s` of a monoid (`∃ t, s * s * t = s`
  and `t * s = s * t`).
- `PaperLib.Monoid.IsSubgroupSet`: a subset `G` of a monoid that forms a group under the ambient
  binary operation (with its own identity element `e ∈ G`).
- `PaperLib.Monoid.IsUnionOfSubgroups` and `PaperLib.Submonoid.IsUnionOfSubgroups`: a monoid (or
  submonoid) whose elements all belong to subgroups of itself.
- `PaperLib.Monoid.IsAbelianBelow` and `PaperLib.Monoid.IsAbelianStrictlyBelow`: the commuting
  divisibility relation `a ⊑ᴬ b` (`∃ c, Commute b c ∧ b * c = a`) and its strict part.

## Main results

- `PaperLib.Monoid.isRegular_tfae`: in a finite monoid, `IsRegular s`, `∃ k > 1, s ^ k = s`,
  `∃ G, IsSubgroupSet G ∧ s ∈ G`, and `Semigroup.IsJBelow s (s * s)` are equivalent.
- `PaperLib.Monoid.isUnionOfSubgroups_iff_exists_pow_eq_self`: a finite monoid is a union of
  subgroups if and only if there is a uniform exponent `k > 1` with `s ^ k = s` for all `s`.
- `PaperLib.Monoid.isAbelianStrictlyBelow_mul_right_of_commute`: if `a, b, c` commute pairwise and
  `a * b * c ⊏ᴬ a * b`, then `a * c ⊏ᴬ a`.

## References

- A. H. Clifford and G. B. Preston, *The Algebraic Theory of Semigroups*, Vol. I, Mathematical
  Surveys 7, AMS, 1961.
- M. Petrich, *Introduction to Semigroups*, Merrill, 1973.
- A. Larrauri and S. Živný, *Solving promise equations over monoids and groups*, ACM Trans.
  Comput. Logic 26(1), Article 3, 2024, doi:10.1145/3698106.
-/

public section

namespace PaperLib

namespace Semigroup

/-- Green's $\mathcal{J}$-preorder on a semigroup: `IsJBelow s t` holds when `s` can be expressed
as a product of elements of `S` including `t`. -/
def IsJBelow {S : Type*} [Semigroup S] (s t : S) : Prop :=
  s = t ∨ (∃ u : S, u * t = s) ∨ (∃ v : S, t * v = s) ∨ (∃ u v : S, u * t * v = s)

/-- Green's $\mathcal{J}$-equivalence relation on a semigroup. -/
def JEquiv {S : Type*} [Semigroup S] (s t : S) : Prop :=
  IsJBelow s t ∧ IsJBelow t s

theorem isJBelow_iff {S : Type*} [Semigroup S] (s t : S) :
    IsJBelow s t ↔
      s = t ∨ (∃ u : S, u * t = s) ∨ (∃ v : S, t * v = s) ∨ (∃ u v : S, u * t * v = s) :=
  Iff.rfl

theorem jEquiv_iff {S : Type*} [Semigroup S] (s t : S) :
    JEquiv s t ↔ IsJBelow s t ∧ IsJBelow t s :=
  Iff.rfl

@[simp]
theorem isJBelow_refl {S : Type*} [Semigroup S] (s : S) : IsJBelow s s :=
  Or.inl rfl

theorem isJBelow_trans {S : Type*} [Semigroup S] {r s t : S}
    (hrs : IsJBelow r s) (hst : IsJBelow s t) : IsJBelow r t := by
  rcases hrs with rfl | ⟨u, rfl⟩ | ⟨v, rfl⟩ | ⟨u, v, rfl⟩
  · exact hst
  · rcases hst with rfl | ⟨u', rfl⟩ | ⟨v', rfl⟩ | ⟨u', v', rfl⟩
    · exact Or.inr (Or.inl ⟨u, rfl⟩)
    · exact Or.inr (Or.inl ⟨u * u', by rw [mul_assoc]⟩)
    · exact Or.inr (Or.inr (Or.inr ⟨u, v', by rw [mul_assoc]⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨u * u', v', by simp [mul_assoc]⟩))
  · rcases hst with rfl | ⟨u', rfl⟩ | ⟨v', rfl⟩ | ⟨u', v', rfl⟩
    · exact Or.inr (Or.inr (Or.inl ⟨v, rfl⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨u', v, rfl⟩))
    · exact Or.inr (Or.inr (Or.inl ⟨v' * v, by rw [mul_assoc]⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨u', v' * v, by simp [mul_assoc]⟩))
  · rcases hst with rfl | ⟨u', rfl⟩ | ⟨v', rfl⟩ | ⟨u', v', rfl⟩
    · exact Or.inr (Or.inr (Or.inr ⟨u, v, rfl⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨u * u', v, by simp [mul_assoc]⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨u, v' * v, by simp [mul_assoc]⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨u * u', v' * v, by simp [mul_assoc]⟩))

theorem isJBelow_mul_left {S : Type*} [Semigroup S] (s t : S) : IsJBelow (s * t) t :=
  Or.inr (Or.inl ⟨s, rfl⟩)

theorem isJBelow_mul_right {S : Type*} [Semigroup S] (s t : S) : IsJBelow (s * t) s :=
  Or.inr (Or.inr (Or.inl ⟨t, rfl⟩))

theorem isJBelow_of_mem_list {S : Type*} [Semigroup S] {l : List S} {a t : S}
    (ht : t ∈ a :: l) : IsJBelow (l.foldl (· * ·) a) t := by
  induction l generalizing a with
  | nil =>
    simp only [List.mem_singleton] at ht
    simp [ht]
  | cons b bs ih =>
    have hfold : ∀ (xs : List S) (x y : S), xs.foldl (· * ·) (x * y) = x * xs.foldl (· * ·) y := by
      intro xs
      induction xs with
      | nil => intro _ _; rfl
      | cons z zs ihz =>
        intro x y
        simp only [List.foldl_cons, mul_assoc]
        exact ihz x (y * z)
    simp only [List.foldl_cons, hfold]
    rcases List.mem_cons.mp ht with rfl | ht'
    · exact isJBelow_mul_right t (bs.foldl (· * ·) b)
    · exact isJBelow_trans (isJBelow_mul_left a (bs.foldl (· * ·) b)) (ih ht')

theorem isJBelow_monoid_iff {M : Type*} [Monoid M] (s t : M) :
    IsJBelow s t ↔ ∃ u v : M, u * t * v = s := by
  constructor
  · rintro (rfl | ⟨u, rfl⟩ | ⟨v, rfl⟩ | ⟨u, v, rfl⟩)
    · exact ⟨1, 1, by simp⟩
    · exact ⟨u, 1, by simp⟩
    · exact ⟨1, v, by simp⟩
    · exact ⟨u, v, rfl⟩
  · rintro ⟨u, v, rfl⟩
    exact Or.inr (Or.inr (Or.inr ⟨u, v, rfl⟩))

theorem jEquiv_refl {S : Type*} [Semigroup S] (s : S) : JEquiv s s :=
  ⟨isJBelow_refl s, isJBelow_refl s⟩

theorem jEquiv_symm {S : Type*} [Semigroup S] {s t : S} (h : JEquiv s t) : JEquiv t s :=
  ⟨h.2, h.1⟩

theorem jEquiv_trans {S : Type*} [Semigroup S] {r s t : S}
    (hrs : JEquiv r s) (hst : JEquiv s t) : JEquiv r t :=
  ⟨isJBelow_trans hrs.1 hst.1, isJBelow_trans hst.2 hrs.2⟩

theorem jEquiv_equivalence (S : Type*) [Semigroup S] : Equivalence (JEquiv (S := S)) :=
  ⟨jEquiv_refl, fun h => jEquiv_symm h, fun h1 h2 => jEquiv_trans h1 h2⟩

theorem isJBelow_mul_of_isJBelow {S : Type*} [Semigroup S] {s s' t t' : S}
    (hs : IsJBelow s s') (ht : IsJBelow t t') :
    IsJBelow (s * t) s' ∧ IsJBelow (s * t) t' :=
  ⟨isJBelow_trans (isJBelow_mul_right s t) hs, isJBelow_trans (isJBelow_mul_left s t) ht⟩

end Semigroup

namespace Monoid

/-- An element `s` of a monoid `M` is **regular** (group-regular / strongly regular) if there
exists `t ∈ M` commuting with `s` such that `s * s * t = s`. -/
def IsRegular {M : Type*} [Monoid M] (s : M) : Prop :=
  ∃ t : M, s * s * t = s ∧ t * s = s * t

/-- A subset `G` of a monoid `M` is a **subgroup** of `M` (in the semigroup-theoretic sense) if
`G` is closed under multiplication and forms a group under `M`'s operation with some identity
element `e ∈ G` (not necessarily equal to `1 : M`). -/
def IsSubgroupSet {M : Type*} [Monoid M] (G : Set M) : Prop :=
  ∃ e ∈ G,
    (∀ x ∈ G, ∀ y ∈ G, x * y ∈ G) ∧
    (∀ g ∈ G, e * g = g ∧ g * e = g) ∧
    (∀ g ∈ G, ∃ h ∈ G, g * h = e ∧ h * g = e)

/-- A monoid `M` is a **union of subgroups** if every element belongs to a subgroup of `M`. -/
def IsUnionOfSubgroups (M : Type*) [Monoid M] : Prop :=
  ∀ s : M, ∃ G : Set M, IsSubgroupSet G ∧ s ∈ G

/-- Commuting divisibility on a monoid: `IsAbelianBelow a b` (`a ⊑ᴬ b`) holds when `b * c = a`
for some `c` commuting with `b`. -/
def IsAbelianBelow {M : Type*} [Monoid M] (a b : M) : Prop :=
  ∃ c : M, Commute b c ∧ b * c = a

/-- Strict commuting divisibility on a monoid: `a ⊏ᴬ b` means `a ⊑ᴬ b` and `¬ b ⊑ᴬ a`. -/
def IsAbelianStrictlyBelow {M : Type*} [Monoid M] (a b : M) : Prop :=
  IsAbelianBelow a b ∧ ¬ IsAbelianBelow b a

theorem isRegular_iff {M : Type*} [Monoid M] (s : M) :
    IsRegular s ↔ ∃ t : M, s * s * t = s ∧ t * s = s * t :=
  Iff.rfl

theorem isAbelianBelow_iff {M : Type*} [Monoid M] (a b : M) :
    IsAbelianBelow a b ↔ ∃ c : M, Commute b c ∧ b * c = a :=
  Iff.rfl

theorem isAbelianStrictlyBelow_iff {M : Type*} [Monoid M] (a b : M) :
    IsAbelianStrictlyBelow a b ↔ IsAbelianBelow a b ∧ ¬ IsAbelianBelow b a :=
  Iff.rfl

theorem isAbelianBelow_refl {M : Type*} [Monoid M] (a : M) : IsAbelianBelow a a :=
  ⟨1, Commute.one_right a, mul_one a⟩

theorem isAbelianBelow_mul_of_commute {M : Type*} [Monoid M] {a b : M} (h : Commute a b) :
    IsAbelianBelow (a * b) a :=
  ⟨b, h, rfl⟩

/-- If `x ⊑ᴬ a` and `y` commutes with `a`, then `x * y ⊑ᴬ a`. -/
theorem isAbelianBelow_mul_right_of_commute {M : Type*} [Monoid M] {a x y : M}
    (hx : IsAbelianBelow x a) (hy : Commute a y) : IsAbelianBelow (x * y) a := by
  rcases hx with ⟨d, hd, rfl⟩
  exact ⟨d * y, hd.mul_right hy, (mul_assoc a d y).symm⟩

/-- Pairwise commuting elements satisfy the cancellation property for `⊏ᴬ`:
if `a, b, c` commute pairwise and `a * b * c ⊏ᴬ a * b`, then `a * c ⊏ᴬ a`. -/
theorem isAbelianStrictlyBelow_mul_right_of_commute {M : Type*} [Monoid M] {a b c : M}
    (hab : Commute a b) (hac : Commute a c) (hbc : Commute b c)
    (h : IsAbelianStrictlyBelow (a * b * c) (a * b)) :
    IsAbelianStrictlyBelow (a * c) a := by
  refine ⟨⟨c, hac, rfl⟩, ?_⟩
  rintro ⟨d, hd, hda⟩
  apply h.2
  refine ⟨d, ?_, ?_⟩
  · have hcomm_ac_d : (a * c) * d = d * (a * c) := hd
    have h1 : d * (a * b * c) = a * b := by
      calc d * (a * b * c)
          = d * (a * (b * c)) := by rw [mul_assoc a b c]
        _ = d * (a * (c * b)) := by rw [hbc.eq]
        _ = (d * (a * c)) * b := by simp only [mul_assoc]
        _ = ((a * c) * d) * b := by rw [hcomm_ac_d]
        _ = a * b := by rw [hda]
    have h2 : (a * b * c) * d = a * b := by
      calc (a * b * c) * d
          = (b * (a * c)) * d := by rw [hab.eq, mul_assoc b a c]
        _ = b * ((a * c) * d) := by rw [mul_assoc]
        _ = b * a := by rw [hda]
        _ = a * b := hab.symm.eq
    exact h2.trans h1.symm
  · calc (a * b * c) * d
        = (b * (a * c)) * d := by rw [hab.eq, mul_assoc b a c]
      _ = b * ((a * c) * d) := by rw [mul_assoc]
      _ = b * a := by rw [hda]
      _ = a * b := hab.symm.eq

private theorem exists_idempotent_pow {M : Type*} [Monoid M] [Finite M] (s : M) :
    ∃ n : ℕ, 0 < n ∧ s ^ (2 * n) = s ^ n := by
  classical
  have ⟨i, j, hij, hEq⟩ := Finite.exists_ne_map_eq_of_infinite (fun k : ℕ => s ^ (k + 1))
  wlog hlt : i < j generalizing i j
  · exact this j i hij.symm hEq.symm (lt_of_le_of_ne (not_lt.mp hlt) hij.symm)
  set p := j - i with hp_def
  have hp_pos : 0 < p := Nat.sub_pos_of_lt hlt
  have hstep : ∀ m : ℕ, s ^ (i + 1 + m * p) = s ^ (i + 1) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have hadd : i + 1 + (m + 1) * p = (i + 1 + m * p) + p := by
        rw [Nat.add_mul, one_mul, ← Nat.add_assoc]
      rw [hadd, pow_add, ih, ← pow_add]
      have hj : i + 1 + p = j + 1 := by omega
      rw [hj, ← hEq]
  have hmul : ∃ q : ℕ, 0 < q ∧ i + 1 ≤ q * p :=
    ⟨i + 1, Nat.succ_pos i, Nat.le_mul_of_pos_right _ hp_pos⟩
  rcases hmul with ⟨q, hq_pos, hqp⟩
  refine ⟨q * p, Nat.mul_pos hq_pos hp_pos, ?_⟩
  have hsplit : q * p = (i + 1) + (q * p - (i + 1)) := by omega
  have h2 : 2 * (q * p) = (i + 1 + q * p) + (q * p - (i + 1)) := by omega
  rw [h2, pow_add, hstep q, ← pow_add, ← hsplit]

private theorem pow_add_one_mul_pow_eq_of_sq_mul {M : Type*} [Monoid M] {s y : M}
    (hy : s * s * y = s) : ∀ k : ℕ, s ^ (k + 1) * y ^ k = s
  | 0 => by simp
  | k + 1 => by
    have ih := pow_add_one_mul_pow_eq_of_sq_mul hy k
    calc s ^ (k + 2) * y ^ (k + 1)
        = s ^ k * (s * s * y) * y ^ k := by
          rw [pow_succ, pow_succ, pow_succ']
          simp only [mul_assoc]
      _ = s ^ (k + 1) * y ^ k := by rw [hy, pow_succ]
      _ = s := ih

private theorem exists_pow_eq_self_of_isJBelow_sq {M : Type*} [Monoid M] [Finite M] {s : M}
    (h : Semigroup.IsJBelow s (s * s)) : ∃ k : ℕ, 1 < k ∧ s ^ k = s := by
  classical
  have : Fintype M := Fintype.ofFinite M
  rw [Semigroup.isJBelow_monoid_iff] at h
  rcases h with ⟨u, v, huv⟩
  -- In a finite monoid, `s * M ⊆ u * s^2 * M` forces `|s * M| ≤ |s^2 * M|`, so `s * M = s^2 * M`.
  let R1 : Finset M := Finset.univ.image (fun x : M => s * x)
  let R2 : Finset M := Finset.univ.image (fun x : M => s * s * x)
  have hsub : R2 ⊆ R1 := by
    intro z hz
    rcases Finset.mem_image.mp hz with ⟨x, _, rfl⟩
    exact Finset.mem_image.mpr ⟨s * x, Finset.mem_univ _, by rw [mul_assoc]⟩
  have hcard : R1.card ≤ R2.card := by
    have hR1_sub : R1 ⊆ R2.image (fun z => u * z) := by
      intro z hz
      rcases Finset.mem_image.mp hz with ⟨x, _, rfl⟩
      refine Finset.mem_image.mpr
        ⟨s * s * (v * x), Finset.mem_image.mpr ⟨v * x, Finset.mem_univ _, rfl⟩, ?_⟩
      calc u * (s * s * (v * x))
          = (u * (s * s) * v) * x := by simp only [mul_assoc]
        _ = s * x := by rw [huv]
    exact (Finset.card_le_card hR1_sub).trans Finset.card_image_le
  have hEq : R2 = R1 := Finset.eq_of_subset_of_card_le hsub hcard
  have hs_mem : s ∈ R2 := by
    rw [hEq]
    exact Finset.mem_image.mpr ⟨1, Finset.mem_univ _, mul_one s⟩
  rcases Finset.mem_image.mp hs_mem with ⟨y, _, hy⟩
  rcases exists_idempotent_pow s with ⟨n, hn_pos, hn_idem⟩
  have hpow := pow_add_one_mul_pow_eq_of_sq_mul hy
  have hsy : s * y ^ n = s := by
    calc s * y ^ n
        = (s ^ (n + 1) * y ^ n) * y ^ n := by rw [hpow n]
      _ = s ^ (n + 1) * y ^ (2 * n) := by rw [mul_assoc, ← pow_add, two_mul]
      _ = (s ^ n * s) * y ^ (2 * n) := by rw [pow_succ]
      _ = (s ^ (2 * n) * s) * y ^ (2 * n) := by rw [hn_idem]
      _ = s ^ (2 * n + 1) * y ^ (2 * n) := by rw [pow_succ]
      _ = s := hpow (2 * n)
  refine ⟨n + 1, by omega, ?_⟩
  calc s ^ (n + 1)
      = s ^ n * s := pow_succ s n
    _ = s ^ n * (s * y ^ n) := by rw [hsy]
    _ = s ^ (n + 1) * y ^ n := by rw [← mul_assoc, ← pow_succ]
    _ = s := hpow n

/-- **Characterization of regular elements in a finite monoid**: the following four conditions are
equivalent for an element `s` of a finite monoid `M`:
1. `s` is regular (`∃ t, s * s * t = s ∧ t * s = s * t`),
2. `s ^ k = s` for some `k > 1`,
3. `s` belongs to a subgroup of `M`,
4. `s ⊑ s * s` in Green's $\mathcal{J}$-preorder. -/
theorem isRegular_tfae {M : Type*} [Monoid M] [Finite M] (s : M) :
    List.TFAE [
      IsRegular s,
      ∃ k : ℕ, 1 < k ∧ s ^ k = s,
      ∃ G : Set M, IsSubgroupSet G ∧ s ∈ G,
      Semigroup.IsJBelow s (s * s)
    ] := by
  tfae_have 2 → 1 := by
    rintro ⟨k, hk, hsk⟩
    refine ⟨s ^ (k - 2), ?_, (Commute.self_pow s (k - 2)).symm⟩
    have hadd : 2 + (k - 2) = k := by omega
    calc s * s * s ^ (k - 2)
        = s ^ 2 * s ^ (k - 2) := by rw [sq]
      _ = s ^ (2 + (k - 2)) := (pow_add s 2 (k - 2)).symm
      _ = s ^ k := by rw [hadd]
      _ = s := hsk
  tfae_have 1 → 4 := by
    rintro ⟨t, ht, _⟩
    exact Or.inr (Or.inr (Or.inl ⟨t, ht⟩))
  tfae_have 4 → 2 := exists_pow_eq_self_of_isJBelow_sq
  tfae_have 2 → 3 := by
    rintro ⟨k, hk, hsk⟩
    let G : Set M := {x | ∃ m : ℕ, 1 ≤ m ∧ m < k ∧ x = s ^ m}
    have hpow_mod : ∀ m : ℕ, 1 ≤ m → s ^ m ∈ G := by
      intro m hm
      induction m using Nat.strong_induction_on with
      | _ m ih =>
        by_cases hlt : m < k
        · exact ⟨m, hm, hlt, rfl⟩
        · have hm' : 1 ≤ m - (k - 1) := by omega
          have hlt' : m - (k - 1) < m := by omega
          have heq : s ^ m = s ^ (m - (k - 1)) := by
            have h1 : m = (m - (k - 1) - 1) + k := by omega
            have h2 : m - (k - 1) = (m - (k - 1) - 1) + 1 := by omega
            conv_lhs => rw [h1, pow_add, hsk, ← pow_succ, ← h2]
          rw [heq]
          exact ih _ hlt' hm'
    refine ⟨G, ⟨s ^ (k - 1), ⟨k - 1, by omega, by omega, rfl⟩, ?_, ?_, ?_⟩,
      ⟨1, le_rfl, hk, (pow_one s).symm⟩⟩
    · rintro _ ⟨m, hm, _, rfl⟩ _ ⟨n, hn, _, rfl⟩
      rw [← pow_add]
      exact hpow_mod (m + n) (by omega)
    · rintro _ ⟨m, hm, _, rfl⟩
      have hL : s ^ (k - 1) * s ^ m = s ^ m := by
        rw [← pow_add]
        have h1 : k - 1 + m = (m - 1) + k := by omega
        have h2 : (m - 1) + 1 = m := by omega
        rw [h1, pow_add, hsk, ← pow_succ, h2]
      have hR : s ^ m * s ^ (k - 1) = s ^ m := by
        rw [← pow_add, Nat.add_comm, pow_add]
        exact hL
      exact ⟨hL, hR⟩
    · rintro _ ⟨m, hm, hmk, rfl⟩
      by_cases hm' : m = k - 1
      · refine ⟨s ^ (k - 1), ⟨k - 1, by omega, by omega, rfl⟩, ?_, ?_⟩
        · rw [hm', ← pow_add]
          have h1 : k - 1 + (k - 1) = (k - 2) + k := by omega
          have h2 : k - 2 + 1 = k - 1 := by omega
          rw [h1, pow_add, hsk, ← pow_succ, h2]
        · rw [hm', ← pow_add]
          have h1 : k - 1 + (k - 1) = (k - 2) + k := by omega
          have h2 : k - 2 + 1 = k - 1 := by omega
          rw [h1, pow_add, hsk, ← pow_succ, h2]
      · refine ⟨s ^ (k - 1 - m), ⟨k - 1 - m, by omega, by omega, rfl⟩, ?_, ?_⟩
        · rw [← pow_add, show m + (k - 1 - m) = k - 1 by omega]
        · rw [← pow_add, show k - 1 - m + m = k - 1 by omega]
  tfae_have 3 → 2 := by
    rintro ⟨G, ⟨e, heG, hmul, hid, hinv⟩, hsG⟩
    have hpow_mem : ∀ n : ℕ, s ^ (n + 1) ∈ G := by
      intro n
      induction n with
      | zero => simpa using hsG
      | succ n ih => rw [pow_succ]; exact hmul _ ih _ hsG
    have ⟨i, j, hij, hEq⟩ := Finite.exists_ne_map_eq_of_infinite (fun n : ℕ => s ^ (n + 1))
    wlog hlt : i < j generalizing i j
    · exact this j i hij.symm hEq.symm (lt_of_le_of_ne (not_lt.mp hlt) hij.symm)
    set p := j - i with hp_def
    have hp_pos : 0 < p := Nat.sub_pos_of_lt hlt
    -- Multiply `s ^ (i + 1) = s ^ (j + 1)` repeatedly by the group inverse `t` of `s` in `G`.
    rcases hinv s hsG with ⟨t, htG, hst, hts⟩
    have hmul_t : ∀ (x : M), x ∈ G → (x * s) * t = x := fun x hx => by
      rw [mul_assoc, hst, (hid x hx).2]
    have hcancel : ∀ m : ℕ, s ^ (m + 1) = s ^ (m + 1 + p) → m = 0 ∨ s ^ m = s ^ (m + p) := by
      intro m hEqm
      rcases m with _ | m
      · exact Or.inl rfl
      · right
        have hL := hmul_t (s ^ (m + 1)) (hpow_mem m)
        have hR := hmul_t (s ^ (m + 1 + p)) (by
          simpa [show m + p + 1 = m + 1 + p by omega] using hpow_mem (m + p))
        rw [← pow_succ] at hL hR
        have hEq' : s ^ (m + 2) * t = s ^ (m + 1 + p + 1) * t := by
          have hidx : m + 1 + 1 + p = m + 1 + p + 1 := by omega
          rw [show m + 2 = m + 1 + 1 by omega, ← hidx]
          exact congrArg (· * t) hEqm
        rw [← hL, ← hR]
        exact hEq'
    have hbase : s ^ 1 = s ^ (1 + p) := by
      have hdesc : ∀ d : ℕ, d ≤ i → s ^ (i - d + 1) = s ^ (i - d + 1 + p) := by
        intro d
        induction d with
        | zero =>
          intro _
          simpa [show i + 1 + p = j + 1 by omega] using hEq
        | succ d ih =>
          intro hd
          have hprev := ih (Nat.le_of_succ_le hd)
          have hpos : 0 < i - d := by omega
          have hstep := hcancel (i - d)
            (by simpa [show i - d + 1 = (i - d) + 1 by omega] using hprev)
          rcases hstep with h0 | hstep
          · omega
          · simpa [show i - (d + 1) + 1 = i - d by omega] using hstep
      simpa using hdesc i le_rfl
    exact ⟨1 + p, by omega, by simpa using hbase.symm⟩
  tfae_finish

/-- A finite monoid is a union of subgroups if and only if there exists a uniform exponent `k > 1`
such that `s ^ k = s` for every `s : M`. -/
theorem isUnionOfSubgroups_iff_exists_pow_eq_self {M : Type*} [Monoid M] [Finite M] :
    IsUnionOfSubgroups M ↔ ∃ k : ℕ, 1 < k ∧ ∀ s : M, s ^ k = s := by
  classical
  have : Fintype M := Fintype.ofFinite M
  constructor
  · intro hU
    have hper : ∀ s : M, ∃ d : ℕ, 0 < d ∧ s ^ (d + 1) = s := by
      intro s
      have h2 : ∃ k : ℕ, 1 < k ∧ s ^ k = s := ((isRegular_tfae s).out 3 2).mp (hU s)
      rcases h2 with ⟨k, hk, hsk⟩
      exact ⟨k - 1, by omega, by simpa [show k - 1 + 1 = k by omega] using hsk⟩
    choose d hd_pos hd_eq using hper
    let D : ℕ := Finset.univ.prod d
    have hD_pos : 0 < D := by
      have haux : ∀ S : Finset M, 0 < S.prod d := by
        intro S
        induction S using Finset.induction_on with
        | empty => simp
        | @insert a S ha ih =>
          rw [Finset.prod_insert ha]
          exact Nat.mul_pos (hd_pos a) ih
      exact haux Finset.univ
    refine ⟨D + 1, by omega, fun s => ?_⟩
    have hdvd : d s ∣ D := Finset.dvd_prod_of_mem d (Finset.mem_univ s)
    rcases hdvd with ⟨q, hq⟩
    have hiter : ∀ m : ℕ, s ^ (m * d s + 1) = s := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Nat.add_mul, one_mul, show m * d s + d s + 1 = (m * d s + 1) + d s by omega,
          pow_add, ih, ← pow_succ']
        exact hd_eq s
    rw [hq, mul_comm]
    exact hiter q
  · rintro ⟨k, hk, hsk⟩ s
    have h : ∃ m : ℕ, 1 < m ∧ s ^ m = s := ⟨k, hk, hsk s⟩
    exact ((isRegular_tfae s).out 2 3).mp h

/-- A submonoid `N ≤ M` is a union of subgroups if and only if `IsUnionOfSubgroups N` holds on the
bundled subtype `N`. -/
theorem submonoid_isUnionOfSubgroups_iff {M : Type*} [Monoid M] [Finite M] (N : Submonoid M) :
    IsUnionOfSubgroups N ↔ ∀ s ∈ N, IsRegular s := by
  constructor
  · intro hU s hs
    have h2 : ∃ k : ℕ, 1 < k ∧ (⟨s, hs⟩ : N) ^ k = ⟨s, hs⟩ :=
      ((isRegular_tfae (⟨s, hs⟩ : N)).out 3 2).mp (hU ⟨s, hs⟩)
    rcases h2 with ⟨k, hk, hsk⟩
    have h : ∃ m : ℕ, 1 < m ∧ s ^ m = s := ⟨k, hk, congrArg Subtype.val hsk⟩
    exact ((isRegular_tfae s).out 2 1).mp h
  · intro hreg ⟨s, hs⟩
    have h2 : ∃ k : ℕ, 1 < k ∧ s ^ k = s := ((isRegular_tfae s).out 1 2).mp (hreg s hs)
    rcases h2 with ⟨k, hk, hsk⟩
    have h : ∃ m : ℕ, 1 < m ∧ (⟨s, hs⟩ : N) ^ m = ⟨s, hs⟩ := ⟨k, hk, Subtype.ext hsk⟩
    exact ((isRegular_tfae (⟨s, hs⟩ : N)).out 2 3).mp h

private theorem not_transitive_isAbelianBelow_perm3 :
    ¬ ∀ a b c : Equiv.Perm (Fin 3),
      IsAbelianBelow a b → IsAbelianBelow b c → IsAbelianBelow a c := by
  intro htrans
  let s : Equiv.Perm (Fin 3) := Equiv.swap 0 1
  let t : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 1 2
  have h1 : IsAbelianBelow (1 : Equiv.Perm (Fin 3)) s :=
    ⟨s, Commute.refl s, by simp [s]⟩
  have h2 : IsAbelianBelow t (1 : Equiv.Perm (Fin 3)) :=
    ⟨t, Commute.one_left t, one_mul t⟩
  rcases htrans t 1 s h2 h1 with ⟨w, hw, hsw⟩
  have hw_eq : w = Equiv.swap 1 2 := by
    have h := congrArg (s * ·) hsw
    simpa [s, t, ← mul_assoc] using h
  rw [hw_eq] at hw
  have hne : (s * (Equiv.swap 1 2 : Equiv.Perm (Fin 3))) 0 ≠
      ((Equiv.swap 1 2 : Equiv.Perm (Fin 3)) * s) 0 := by decide
  exact hne (congrArg (fun p : Equiv.Perm (Fin 3) => p 0) hw.eq)

end Monoid

end PaperLib
