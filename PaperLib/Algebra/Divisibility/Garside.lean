module

public import PaperLib.Algebra.Divisibility.Lcm
public import PaperLib.GroupTheory.Semigroup.EnvelopingGroup
public import Mathlib.Data.ZMod.Defs
public import Mathlib.GroupTheory.OreLocalization.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.ZMod.Basic

/-!
# Garside Monoids, Gaussian Monoids, and Garside Groups

This module develops the foundational theory of atomic monoids, lcm-monoids, Gaussian monoids,
quasi-Garside and Garside monoids, groups of fractions via left Ore localization, and Gaussian
and Garside groups, following Dehornoy--Paris (1999) and Dehornoy (2002). All results are proved
under standard Lean axioms.

## Main declarations

- `Monoid.IsAtom`, `Monoid.IsAtomGenerated`, `Monoid.IsAtomic`, `Monoid.IsAtomic.atomBound`,
  `Monoid.IsAtomic.hasNoNontrivialUnit`, `Monoid.IsAtomic.isAtomGenerated`,
  `Monoid.isAtomic_of_length_function`: atoms, atom-generated monoids, bounded atomicity, and
  factorization into atoms.
- `Monoid.IsLcmMonoid`, `Monoid.IsRightDivLcmMonoid`, `Monoid.isRightDivLcmMonoid_mulOpposite_iff`,
  `Monoid.IsGaussianMonoid`: lcm-monoids, opposite duality, and Gaussian monoids.
- `Monoid.leftDivisors`, `Monoid.rightDivisors`, `Monoid.IsBalanced`,
  `Monoid.IsQuasiGarsideMonoid`, `Monoid.IsGarsideMonoid`: left and right divisor sets, balanced
  elements, quasi-Garside monoids, and Garside monoids.
- `Monoid.IsGroupOfFractions`, `Monoid.IsGroupOfFractions.mulEquivEnvelopingGroup`,
  `Monoid.oreSetTop`, `Monoid.oreGroupTop`, `Monoid.envelopingGroup_ofMonoidHom_injective`,
  `Monoid.isGroupOfFractions_envelopingGroup`, `Monoid.IsGaussianGroup`, `Monoid.IsGarsideGroup`:
  groups of fractions, Ore embedding into the universal enveloping group, and Gaussian and Garside
  groups.
- `Monoid.isGarsideMonoid_multiplicative_nat`, `Monoid.isGarsideMonoid_multiplicative_nat_prod`,
  `Monoid.isGarsideGroup_multiplicative_int`, `Monoid.isGaussianGroup_multiplicative_int`,
  `Monoid.isAtomGenerated_multiplicative_zmod_two`, `Monoid.not_isAtomic_multiplicative_zmod_two`,
  `Monoid.not_isLcmMonoid_numSemigroup`, `Monoid.not_isLcmMonoid_multiplicative_int`: concrete
  positive and separation witnesses.
-/

public section

universe u v

namespace Monoid

section AtomsAndAtomicity

section

variable {M : Type*} [Monoid M]

/-- An element $a$ of a monoid $M$ is an atom if $a \neq 1$ and every factorization $a = b c$
has $b = 1$ or $c = 1$. -/
def IsAtom (a : M) : Prop :=
  a ≠ 1 ∧ ∀ b c : M, a = b * c → b = 1 ∨ c = 1

/-- Definitional equation for `Monoid.IsAtom`. -/
theorem isAtom_def :
    (IsAtom : M → Prop) = fun a ↦ a ≠ 1 ∧ ∀ b c : M, a = b * c → b = 1 ∨ c = 1 := by
  rfl

/-- Unfolding characterization of `Monoid.IsAtom`. -/
@[simp, grind =]
theorem isAtom_iff (a : M) :
    IsAtom a ↔ a ≠ 1 ∧ ∀ b c : M, a = b * c → b = 1 ∨ c = 1 :=
  Iff.rfl

/-- An atom is not equal to the identity element. -/
theorem IsAtom.ne_one {a : M} (ha : IsAtom a) : a ≠ 1 :=
  ha.1

/-- Every binary factorization of an atom has a trivial factor. -/
theorem IsAtom.eq_one_or_eq_one {a b c : M} (ha : IsAtom a) (h : a = b * c) :
    b = 1 ∨ c = 1 :=
  ha.2 b c h

end

/-- A monoid $M$ is atom-generated if every element of $M$ is a finite product of atoms. -/
def IsAtomGenerated (M : Type*) [Monoid M] : Prop :=
  ∀ x : M, ∃ l : List M, (∀ a ∈ l, IsAtom a) ∧ l.prod = x

/-- Definitional equation for `Monoid.IsAtomGenerated`. -/
theorem isAtomGenerated_def (M : Type*) [Monoid M] :
    IsAtomGenerated M = ∀ x : M, ∃ l : List M, (∀ a ∈ l, IsAtom a) ∧ l.prod = x := by
  rfl

/-- Unfolding characterization of `Monoid.IsAtomGenerated`. -/
@[simp, grind =]
theorem isAtomGenerated_iff (M : Type*) [Monoid M] :
    IsAtomGenerated M ↔ ∀ x : M, ∃ l : List M, (∀ a ∈ l, IsAtom a) ∧ l.prod = x :=
  Iff.rfl

private theorem prod_mem_closure_of_forall {M : Type*} [Monoid M] {S : Set M} {l : List M}
    (hl : ∀ a ∈ l, a ∈ S) : l.prod ∈ Submonoid.closure S := by
  induction l with
  | nil => exact one_mem _
  | cons a t ih =>
    rw [List.prod_cons]
    exact mul_mem (Submonoid.subset_closure (hl a List.mem_cons_self))
      (ih fun b hb ↦ hl b (List.mem_cons_of_mem a hb))

private theorem exists_list_prod_of_mem_closure {M : Type*} [Monoid M] {S : Set M} {x : M}
    (hx : x ∈ Submonoid.closure S) :
    ∃ l : List M, (∀ a ∈ l, a ∈ S) ∧ l.prod = x := by
  refine Submonoid.closure_induction ?_ ?_ ?_ hx
  · intro a ha
    exact ⟨[a], fun b hb ↦ by rwa [List.mem_singleton.mp hb], List.prod_singleton⟩
  · exact ⟨[], by simp, by simp⟩
  · rintro _ _ _ _ ⟨l₁, hl₁, rfl⟩ ⟨l₂, hl₂, rfl⟩
    refine ⟨l₁ ++ l₂, ?_, List.prod_append⟩
    intro a ha
    rcases List.mem_append.mp ha with h | h
    · exact hl₁ a h
    · exact hl₂ a h

/-- A monoid $M$ is atom-generated if and only if its atoms generate $M$ as a submonoid. -/
theorem isAtomGenerated_iff_closure_eq_top (M : Type*) [Monoid M] :
    IsAtomGenerated M ↔ Submonoid.closure {a : M | IsAtom a} = ⊤ := by
  constructor
  · intro h
    rw [Submonoid.eq_top_iff']
    intro x
    rcases h x with ⟨l, hl, rfl⟩
    exact prod_mem_closure_of_forall hl
  · intro h x
    have hx : x ∈ Submonoid.closure {a : M | IsAtom a} := by
      rw [h]
      trivial
    exact exists_list_prod_of_mem_closure hx

/-- A monoid $M$ is atomic (in the Dehornoy--Paris bounded-length sense) if for every $x \in M$,
the lengths of decompositions of $x$ into non-identity factors are uniformly bounded. -/
def IsAtomic (M : Type*) [Monoid M] : Prop :=
  ∀ x : M, ∃ N : ℕ, ∀ l : List M, (∀ a ∈ l, a ≠ 1) → l.prod = x → l.length ≤ N

/-- Definitional equation for `Monoid.IsAtomic`. -/
theorem isAtomic_def (M : Type*) [Monoid M] :
    IsAtomic M =
      ∀ x : M, ∃ N : ℕ, ∀ l : List M, (∀ a ∈ l, a ≠ 1) → l.prod = x → l.length ≤ N := by
  rfl

/-- Unfolding characterization of `Monoid.IsAtomic`. -/
@[simp, grind =]
theorem isAtomic_iff (M : Type*) [Monoid M] :
    IsAtomic M ↔ ∀ x : M, ∃ N : ℕ, ∀ l : List M, (∀ a ∈ l, a ≠ 1) → l.prod = x → l.length ≤ N :=
  Iff.rfl

variable {M N : Type*} [Monoid M] [Monoid N]

private theorem prod_replicate_pair_flatten {x y : M} (hxy : x * y = 1) (n : ℕ) :
    ((List.replicate n [x, y]).flatten).prod = 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp [List.replicate_succ, List.flatten_cons, hxy, ih]

/-- Every atomic monoid has no nontrivial units. -/
theorem IsAtomic.hasNoNontrivialUnit (hM : IsAtomic M) : HasNoNontrivialUnit M := by
  rw [hasNoNontrivialUnit_iff]
  intro x y hxy
  by_cases hx : x = 1
  · exact ⟨hx, by simpa [hx] using hxy⟩
  · exfalso
    have hy : y ≠ 1 := by
      intro hy
      exact hx (by simpa [hy] using hxy)
    rcases hM 1 with ⟨N, hN⟩
    let l : List M := (List.replicate (N + 1) [x, y]).flatten
    have hl_ne : ∀ a ∈ l, a ≠ 1 := by
      intro a ha
      rw [List.mem_flatten] at ha
      rcases ha with ⟨s, hs, has⟩
      rw [List.mem_replicate] at hs
      rw [hs.2] at has
      simp only [List.mem_cons, List.not_mem_nil, or_false] at has
      rcases has with rfl | rfl
      · exact hx
      · exact hy
    have hl_prod : l.prod = 1 := prod_replicate_pair_flatten hxy (N + 1)
    have hl_len : l.length = 2 * (N + 1) := by
      simp [l, List.length_flatten, List.map_replicate, List.sum_replicate, mul_comm]
    have hle := hN l hl_ne hl_prod
    omega

/-- The supremum of lengths of non-identity factorizations of an element $x$ in an atomic monoid,
defined as the least upper bound via `Nat.find`. -/
noncomputable def IsAtomic.atomBound (hM : IsAtomic M) (x : M) : ℕ := by
  classical
  exact Nat.find ((isAtomic_iff M).mp hM x)

/-- Definitional equation for `Monoid.IsAtomic.atomBound`. -/
theorem IsAtomic.atomBound_def (hM : IsAtomic M) (x : M) :
    hM.atomBound x = @Nat.find _ (Classical.decPred _) ((isAtomic_iff M).mp hM x) := by
  rfl

/-- Every non-identity factorization of $x$ in an atomic monoid has length at most
`hM.atomBound x`. -/
theorem IsAtomic.length_le_atomBound (hM : IsAtomic M) {x : M} {l : List M}
    (hl : ∀ a ∈ l, a ≠ 1) (hprod : l.prod = x) : l.length ≤ hM.atomBound x := by
  classical
  exact Nat.find_spec ((isAtomic_iff M).mp hM x) l hl hprod

private theorem exists_list_length_eq_atomBound (hM : IsAtomic M) (x : M) :
    ∃ l : List M, (∀ a ∈ l, a ≠ 1) ∧ l.prod = x ∧ l.length = hM.atomBound x := by
  classical
  cases h : hM.atomBound x with
  | zero =>
    have hx1 : x = 1 := by
      by_contra hx
      have h1 := hM.length_le_atomBound (x := x) (l := [x]) (by simp [hx]) (by simp)
      rw [h] at h1
      simp at h1
    exact ⟨[], by simp, by simp [hx1], by simp⟩
  | succ n =>
    have hlt : n < @Nat.find _ (Classical.decPred _) ((isAtomic_iff M).mp hM x) := by
      rw [← hM.atomBound_def x, h]
      omega
    have hnot := Nat.find_min ((isAtomic_iff M).mp hM x) hlt
    push Not at hnot
    rcases hnot with ⟨l, hl_ne, hl_prod, hl_gt⟩
    have hl_le : l.length ≤ n + 1 := by
      have := hM.length_le_atomBound hl_ne hl_prod
      omega
    exact ⟨l, hl_ne, hl_prod, by omega⟩

private theorem atomBound_pos_of_ne_one (hM : IsAtomic M) {x : M} (hx : x ≠ 1) :
    0 < hM.atomBound x := by
  have h1 := hM.length_le_atomBound (x := x) (l := [x]) (by simp [hx]) (by simp)
  simp only [List.length_singleton] at h1
  omega

private theorem atomBound_add_le_mul (hM : IsAtomic M) (b c : M) :
    hM.atomBound b + hM.atomBound c ≤ hM.atomBound (b * c) := by
  rcases exists_list_length_eq_atomBound hM b with ⟨l₁, hl₁_ne, hl₁_prod, hl₁_len⟩
  rcases exists_list_length_eq_atomBound hM c with ⟨l₂, hl₂_ne, hl₂_prod, hl₂_len⟩
  have hl_ne : ∀ a ∈ l₁ ++ l₂, a ≠ 1 := by
    intro a ha
    rcases List.mem_append.mp ha with h | h
    · exact hl₁_ne a h
    · exact hl₂_ne a h
  have hl_prod : (l₁ ++ l₂).prod = b * c := by
    rw [List.prod_append, hl₁_prod, hl₂_prod]
  have hle := hM.length_le_atomBound hl_ne hl_prod
  rw [List.length_append, hl₁_len, hl₂_len] at hle
  exact hle

/-- Every atomic monoid is generated by its atoms. -/
theorem IsAtomic.isAtomGenerated (hM : IsAtomic M) : IsAtomGenerated M := by
  intro x
  suffices h : ∀ n : ℕ, ∀ y : M, hM.atomBound y ≤ n →
      ∃ l : List M, (∀ a ∈ l, IsAtom a) ∧ l.prod = y by
    exact h (hM.atomBound x) x le_rfl
  intro n
  induction n with
  | zero =>
    intro y hy
    have hy1 : y = 1 := by
      by_contra hne
      have := atomBound_pos_of_ne_one hM hne
      omega
    exact ⟨[], by simp, by simp [hy1]⟩
  | succ n ih =>
    intro y hy
    by_cases hy1 : y = 1
    · exact ⟨[], by simp, by simp [hy1]⟩
    · by_cases hat : IsAtom y
      · exact ⟨[y], fun a ha ↦ by rwa [List.mem_singleton.mp ha], List.prod_singleton⟩
      · rw [isAtom_iff] at hat
        push Not at hat
        rcases hat hy1 with ⟨b, c, hbc, hb, hc⟩
        have hsum := atomBound_add_le_mul hM b c
        rw [← hbc] at hsum
        have hb_pos := atomBound_pos_of_ne_one hM hb
        have hc_pos := atomBound_pos_of_ne_one hM hc
        rcases ih b (by omega) with ⟨l₁, hl₁, hl₁_prod⟩
        rcases ih c (by omega) with ⟨l₂, hl₂, hl₂_prod⟩
        refine ⟨l₁ ++ l₂, ?_, by rw [List.prod_append, hl₁_prod, hl₂_prod, ← hbc]⟩
        intro a ha
        rcases List.mem_append.mp ha with h | h
        · exact hl₁ a h
        · exact hl₂ a h

/-- A monoid admitting an additive length function vanishing only at $1$ is atomic. -/
theorem isAtomic_of_length_function (ℓ : M → ℕ)
    (h_add : ∀ x y : M, ℓ (x * y) = ℓ x + ℓ y)
    (h_zero : ∀ x : M, ℓ x = 0 ↔ x = 1) : IsAtomic M := by
  intro x
  refine ⟨ℓ x, fun l hl hprod ↦ ?_⟩
  subst hprod
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.prod_cons, h_add, List.length_cons]
    have ha : 1 ≤ ℓ a := by
      have hne : a ≠ 1 := hl a List.mem_cons_self
      have hnz : ℓ a ≠ 0 := mt (h_zero a).mp hne
      omega
    have ht : t.length ≤ ℓ t.prod := ih fun b hb ↦ hl b (List.mem_cons_of_mem a hb)
    omega

/-- Atomicity is preserved under monoid isomorphisms. -/
theorem IsAtomic.of_mulEquiv (hM : IsAtomic M) (e : M ≃* N) : IsAtomic N := by
  intro y
  rcases hM (e.symm y) with ⟨K, hK⟩
  refine ⟨K, fun l hl hprod ↦ ?_⟩
  have hl' : ∀ a ∈ l.map e.symm, a ≠ 1 := by
    intro a ha
    rcases List.mem_map.mp ha with ⟨b, hb, rfl⟩
    intro h1
    apply hl b hb
    exact e.symm.injective (h1.trans (map_one e.symm).symm)
  have hprod' : (l.map e.symm).prod = e.symm y := by
    rw [← map_list_prod e.symm l, hprod]
  simpa using hK (l.map e.symm) hl' hprod'

end AtomsAndAtomicity

section LcmAndGaussianMonoids

section

variable {M N : Type*} [Monoid M] [Monoid N]

private theorem hasNoNontrivialUnit_of_mulEquiv (hM : HasNoNontrivialUnit M) (e : M ≃* N) :
    HasNoNontrivialUnit N := by
  rw [hasNoNontrivialUnit_iff] at hM ⊢
  intro x y hxy
  have h : e.symm x * e.symm y = 1 := by
    rw [← map_mul, hxy, map_one]
  rcases hM (e.symm x) (e.symm y) h with ⟨hx, hy⟩
  exact ⟨e.symm.injective (hx.trans (map_one e.symm).symm),
    e.symm.injective (hy.trans (map_one e.symm).symm)⟩

private theorem isLeftCancelMul_of_mulEquiv (hM : IsLeftCancelMul M) (e : M ≃* N) :
    IsLeftCancelMul N :=
  ⟨fun a b c h ↦ by
    dsimp only at h
    exact e.symm.injective <|
      mul_left_cancel (a := e.symm a) (by rw [← map_mul, ← map_mul, h])⟩

private theorem isRightCancelMul_of_mulEquiv (hM : IsRightCancelMul M) (e : M ≃* N) :
    IsRightCancelMul N :=
  ⟨fun a b c h ↦ by
    dsimp only at h
    exact e.symm.injective <|
      mul_right_cancel (b := e.symm a) (by rw [← map_mul, ← map_mul, h])⟩

private theorem isCancelMul_of_mulEquiv (hM : IsCancelMul M) (e : M ≃* N) :
    IsCancelMul N :=
  have _ : IsLeftCancelMul N := isLeftCancelMul_of_mulEquiv hM.toIsLeftCancelMul e
  have _ : IsRightCancelMul N := isRightCancelMul_of_mulEquiv hM.toIsRightCancelMul e
  {}

private theorem hasRightLcm_of_mulEquiv (h : ∀ x y : M, HasRightLcm x y) (e : M ≃* N) :
    ∀ x y : N, HasRightLcm x y := by
  intro x y
  rcases h (e.symm x) (e.symm y) with ⟨m, hxm, hym, hmin⟩
  refine ⟨e m, ?_, ?_, ?_⟩
  · simpa using e.toMonoidHom.map_leftDvd hxm
  · simpa using e.toMonoidHom.map_leftDvd hym
  · intro z hxz hyz
    have h1 : LeftDvd (e.symm x) (e.symm z) := e.symm.toMonoidHom.map_leftDvd hxz
    have h2 : LeftDvd (e.symm y) (e.symm z) := e.symm.toMonoidHom.map_leftDvd hyz
    simpa using e.toMonoidHom.map_leftDvd (hmin (e.symm z) h1 h2)

private theorem hasLeftLcm_of_mulEquiv (h : ∀ x y : M, HasLeftLcm x y) (e : M ≃* N) :
    ∀ x y : N, HasLeftLcm x y := by
  intro x y
  rcases h (e.symm x) (e.symm y) with ⟨m, hxm, hym, hmin⟩
  refine ⟨e m, ?_, ?_, ?_⟩
  · simpa using e.toMonoidHom.map_rightDvd hxm
  · simpa using e.toMonoidHom.map_rightDvd hym
  · intro z hxz hyz
    have h1 : RightDvd (e.symm z) (e.symm x) := e.symm.toMonoidHom.map_rightDvd hxz
    have h2 : RightDvd (e.symm z) (e.symm y) := e.symm.toMonoidHom.map_rightDvd hyz
    simpa using e.toMonoidHom.map_rightDvd (hmin (e.symm z) h1 h2)

private theorem hasLeftGcd_of_mulEquiv (h : ∀ x y : M, HasLeftGcd x y) (e : M ≃* N) :
    ∀ x y : N, HasLeftGcd x y := by
  intro x y
  rcases h (e.symm x) (e.symm y) with ⟨d, hdx, hdy, hmax⟩
  refine ⟨e d, ?_, ?_, ?_⟩
  · simpa using e.toMonoidHom.map_leftDvd hdx
  · simpa using e.toMonoidHom.map_leftDvd hdy
  · intro z hzx hzy
    have h1 : LeftDvd (e.symm z) (e.symm x) := e.symm.toMonoidHom.map_leftDvd hzx
    have h2 : LeftDvd (e.symm z) (e.symm y) := e.symm.toMonoidHom.map_leftDvd hzy
    simpa using e.toMonoidHom.map_leftDvd (hmax (e.symm z) h1 h2)

private theorem hasRightGcd_of_mulEquiv (h : ∀ x y : M, HasRightGcd x y) (e : M ≃* N) :
    ∀ x y : N, HasRightGcd x y := by
  intro x y
  rcases h (e.symm x) (e.symm y) with ⟨d, hdx, hdy, hmax⟩
  refine ⟨e d, ?_, ?_, ?_⟩
  · simpa using e.toMonoidHom.map_rightDvd hdx
  · simpa using e.toMonoidHom.map_rightDvd hdy
  · intro z hzx hzy
    have h1 : RightDvd (e.symm x) (e.symm z) := e.symm.toMonoidHom.map_rightDvd hzx
    have h2 : RightDvd (e.symm y) (e.symm z) := e.symm.toMonoidHom.map_rightDvd hzy
    simpa using e.toMonoidHom.map_rightDvd (hmax (e.symm z) h1 h2)

end

/-- A monoid $M$ is an lcm-monoid (left-divisibility convention) if it has no nontrivial units,
is left-cancellative, and admits binary right least common multiples. -/
def IsLcmMonoid (M : Type*) [Monoid M] : Prop :=
  HasNoNontrivialUnit M ∧ IsLeftCancelMul M ∧ ∀ x y : M, HasRightLcm x y

/-- Definitional equation for `Monoid.IsLcmMonoid`. -/
theorem isLcmMonoid_def (M : Type*) [Monoid M] :
    IsLcmMonoid M =
      (HasNoNontrivialUnit M ∧ IsLeftCancelMul M ∧ ∀ x y : M, HasRightLcm x y) := by
  rfl

/-- Unfolding characterization of `Monoid.IsLcmMonoid`. -/
@[simp, grind =]
theorem isLcmMonoid_iff (M : Type*) [Monoid M] :
    IsLcmMonoid M ↔ HasNoNontrivialUnit M ∧ IsLeftCancelMul M ∧ ∀ x y : M, HasRightLcm x y :=
  Iff.rfl

section

variable {M N : Type*} [Monoid M] [Monoid N]

/-- An lcm-monoid has no nontrivial units. -/
theorem IsLcmMonoid.hasNoNontrivialUnit (hM : IsLcmMonoid M) : HasNoNontrivialUnit M :=
  hM.1

/-- An lcm-monoid is left-cancellative. -/
theorem IsLcmMonoid.isLeftCancelMul (hM : IsLcmMonoid M) : IsLeftCancelMul M :=
  hM.2.1

/-- Every pair of elements in an lcm-monoid admits a right least common multiple. -/
theorem IsLcmMonoid.hasRightLcm (hM : IsLcmMonoid M) (x y : M) : HasRightLcm x y :=
  hM.2.2 x y

/-- Being an lcm-monoid is preserved under monoid isomorphisms. -/
theorem IsLcmMonoid.of_mulEquiv (hM : IsLcmMonoid M) (e : M ≃* N) : IsLcmMonoid N :=
  ⟨hasNoNontrivialUnit_of_mulEquiv hM.1 e, isLeftCancelMul_of_mulEquiv hM.2.1 e,
    hasRightLcm_of_mulEquiv hM.2.2 e⟩

end

/-- A monoid $M$ is a right-divisibility lcm-monoid if it has no nontrivial units,
is right-cancellative, and admits binary left least common multiples. -/
def IsRightDivLcmMonoid (M : Type*) [Monoid M] : Prop :=
  HasNoNontrivialUnit M ∧ IsRightCancelMul M ∧ ∀ x y : M, HasLeftLcm x y

/-- Definitional equation for `Monoid.IsRightDivLcmMonoid`. -/
theorem isRightDivLcmMonoid_def (M : Type*) [Monoid M] :
    IsRightDivLcmMonoid M =
      (HasNoNontrivialUnit M ∧ IsRightCancelMul M ∧ ∀ x y : M, HasLeftLcm x y) := by
  rfl

/-- Unfolding characterization of `Monoid.IsRightDivLcmMonoid`. -/
@[simp, grind =]
theorem isRightDivLcmMonoid_iff (M : Type*) [Monoid M] :
    IsRightDivLcmMonoid M ↔
      HasNoNontrivialUnit M ∧ IsRightCancelMul M ∧ ∀ x y : M, HasLeftLcm x y :=
  Iff.rfl

section

variable {M N : Type*} [Monoid M] [Monoid N]

/-- A right-divisibility lcm-monoid has no nontrivial units. -/
theorem IsRightDivLcmMonoid.hasNoNontrivialUnit (hM : IsRightDivLcmMonoid M) :
    HasNoNontrivialUnit M :=
  hM.1

/-- A right-divisibility lcm-monoid is right-cancellative. -/
theorem IsRightDivLcmMonoid.isRightCancelMul (hM : IsRightDivLcmMonoid M) :
    IsRightCancelMul M :=
  hM.2.1

/-- Every pair of elements in a right-divisibility lcm-monoid admits a left least common
multiple. -/
theorem IsRightDivLcmMonoid.hasLeftLcm (hM : IsRightDivLcmMonoid M) (x y : M) :
    HasLeftLcm x y :=
  hM.2.2 x y

/-- Being a right-divisibility lcm-monoid is preserved under monoid isomorphisms. -/
theorem IsRightDivLcmMonoid.of_mulEquiv (hM : IsRightDivLcmMonoid M) (e : M ≃* N) :
    IsRightDivLcmMonoid N :=
  ⟨hasNoNontrivialUnit_of_mulEquiv hM.1 e, isRightCancelMul_of_mulEquiv hM.2.1 e,
    hasLeftLcm_of_mulEquiv hM.2.2 e⟩

private theorem rightDvd_op_iff_leftDvd (x y : M) :
    RightDvd (MulOpposite.op x) (MulOpposite.op y) ↔ LeftDvd y x := by
  constructor
  · rintro ⟨z, hz⟩
    refine ⟨MulOpposite.unop z, ?_⟩
    have := congrArg MulOpposite.unop hz
    simpa using this
  · rintro ⟨w, hw⟩
    exact ⟨MulOpposite.op w, by rw [hw, MulOpposite.op_mul]⟩

end

/-- Opposite duality between lcm-monoids and right-divisibility lcm-monoids:
$M^{\mathrm{op}}$ is a right-divisibility lcm-monoid if and only if $M$ is an lcm-monoid. -/
theorem isRightDivLcmMonoid_mulOpposite_iff (M : Type*) [Monoid M] :
    IsRightDivLcmMonoid Mᵐᵒᵖ ↔ IsLcmMonoid M := by
  constructor
  · rintro ⟨hunit, hrc, hlcm⟩
    refine ⟨?_, ?_, ?_⟩
    · rw [hasNoNontrivialUnit_iff] at hunit ⊢
      intro x y hxy
      have h : MulOpposite.op y * MulOpposite.op x = 1 := by
        rw [← MulOpposite.op_mul, hxy, MulOpposite.op_one]
      rcases hunit (MulOpposite.op y) (MulOpposite.op x) h with ⟨hy, hx⟩
      exact ⟨MulOpposite.op_injective hx, MulOpposite.op_injective hy⟩
    · refine ⟨fun a b c h ↦ MulOpposite.op_injective ?_⟩
      dsimp only at h
      have h' : MulOpposite.op b * MulOpposite.op a = MulOpposite.op c * MulOpposite.op a := by
        rw [← MulOpposite.op_mul, ← MulOpposite.op_mul, h]
      exact mul_right_cancel h'
    · intro x y
      rcases hlcm (MulOpposite.op x) (MulOpposite.op y) with ⟨m, hmx, hmy, hmin⟩
      refine ⟨MulOpposite.unop m, ?_, ?_, ?_⟩
      · exact (rightDvd_op_iff_leftDvd (MulOpposite.unop m) x).mp (by simpa using hmx)
      · exact (rightDvd_op_iff_leftDvd (MulOpposite.unop m) y).mp (by simpa using hmy)
      · intro z hxz hyz
        have h1 : RightDvd (MulOpposite.op z) (MulOpposite.op x) :=
          (rightDvd_op_iff_leftDvd z x).mpr hxz
        have h2 : RightDvd (MulOpposite.op z) (MulOpposite.op y) :=
          (rightDvd_op_iff_leftDvd z y).mpr hyz
        have h3 := hmin (MulOpposite.op z) h1 h2
        exact (rightDvd_op_iff_leftDvd z (MulOpposite.unop m)).mp (by simpa using h3)
  · rintro ⟨hunit, hlc, hrlcm⟩
    refine ⟨?_, ?_, ?_⟩
    · rw [hasNoNontrivialUnit_iff] at hunit ⊢
      intro x y hxy
      have h : MulOpposite.unop y * MulOpposite.unop x = 1 := by
        have := congrArg MulOpposite.unop hxy
        simpa using this
      rcases hunit (MulOpposite.unop y) (MulOpposite.unop x) h with ⟨hy, hx⟩
      exact ⟨MulOpposite.unop_injective hx, MulOpposite.unop_injective hy⟩
    · refine ⟨fun a b c h ↦ MulOpposite.unop_injective ?_⟩
      dsimp only at h
      have h' : MulOpposite.unop a * MulOpposite.unop b =
          MulOpposite.unop a * MulOpposite.unop c := by
        have := congrArg MulOpposite.unop h
        simpa using this
      exact mul_left_cancel h'
    · intro x y
      rcases hrlcm (MulOpposite.unop x) (MulOpposite.unop y) with ⟨m, hxm, hym, hmin⟩
      refine ⟨MulOpposite.op m, ?_, ?_, ?_⟩
      · simpa using (rightDvd_op_iff_leftDvd m (MulOpposite.unop x)).mpr hxm
      · simpa using (rightDvd_op_iff_leftDvd m (MulOpposite.unop y)).mpr hym
      · intro z hzx hzy
        have h1 : LeftDvd (MulOpposite.unop x) (MulOpposite.unop z) :=
          (rightDvd_op_iff_leftDvd (MulOpposite.unop z) (MulOpposite.unop x)).mp
            (by simpa using hzx)
        have h2 : LeftDvd (MulOpposite.unop y) (MulOpposite.unop z) :=
          (rightDvd_op_iff_leftDvd (MulOpposite.unop z) (MulOpposite.unop y)).mp
            (by simpa using hzy)
        have h3 := hmin (MulOpposite.unop z) h1 h2
        simpa using (rightDvd_op_iff_leftDvd (MulOpposite.unop z) m).mpr h3

/-- A monoid $M$ is Gaussian if it is atomic, two-sided cancellative, and admits binary right
and left least common multiples as well as binary left and right greatest common divisors. -/
def IsGaussianMonoid (M : Type*) [Monoid M] : Prop :=
  IsAtomic M ∧ IsCancelMul M ∧
    ∀ x y : M, HasRightLcm x y ∧ HasLeftLcm x y ∧ HasLeftGcd x y ∧ HasRightGcd x y

/-- Definitional equation for `Monoid.IsGaussianMonoid`. -/
theorem isGaussianMonoid_def (M : Type*) [Monoid M] :
    IsGaussianMonoid M =
      (IsAtomic M ∧ IsCancelMul M ∧
        ∀ x y : M, HasRightLcm x y ∧ HasLeftLcm x y ∧ HasLeftGcd x y ∧ HasRightGcd x y) := by
  rfl

/-- Unfolding characterization of `Monoid.IsGaussianMonoid`. -/
@[simp, grind =]
theorem isGaussianMonoid_iff (M : Type*) [Monoid M] :
    IsGaussianMonoid M ↔
      IsAtomic M ∧ IsCancelMul M ∧
        ∀ x y : M, HasRightLcm x y ∧ HasLeftLcm x y ∧ HasLeftGcd x y ∧ HasRightGcd x y :=
  Iff.rfl

variable {M N : Type*} [Monoid M] [Monoid N]

/-- A Gaussian monoid is atomic. -/
theorem IsGaussianMonoid.isAtomic (hM : IsGaussianMonoid M) : IsAtomic M :=
  hM.1

/-- A Gaussian monoid is two-sided cancellative. -/
theorem IsGaussianMonoid.isCancelMul (hM : IsGaussianMonoid M) : IsCancelMul M :=
  hM.2.1

/-- Every pair of elements in a Gaussian monoid has a right least common multiple. -/
theorem IsGaussianMonoid.hasRightLcm (hM : IsGaussianMonoid M) (x y : M) : HasRightLcm x y :=
  (hM.2.2 x y).1

/-- Every pair of elements in a Gaussian monoid has a left least common multiple. -/
theorem IsGaussianMonoid.hasLeftLcm (hM : IsGaussianMonoid M) (x y : M) : HasLeftLcm x y :=
  (hM.2.2 x y).2.1

/-- Every pair of elements in a Gaussian monoid has a left greatest common divisor. -/
theorem IsGaussianMonoid.hasLeftGcd (hM : IsGaussianMonoid M) (x y : M) : HasLeftGcd x y :=
  (hM.2.2 x y).2.2.1

/-- Every pair of elements in a Gaussian monoid has a right greatest common divisor. -/
theorem IsGaussianMonoid.hasRightGcd (hM : IsGaussianMonoid M) (x y : M) : HasRightGcd x y :=
  (hM.2.2 x y).2.2.2

/-- Every Gaussian monoid is an lcm-monoid. -/
theorem IsGaussianMonoid.isLcmMonoid (hM : IsGaussianMonoid M) : IsLcmMonoid M :=
  ⟨hM.isAtomic.hasNoNontrivialUnit, hM.isCancelMul.toIsLeftCancelMul, hM.hasRightLcm⟩

/-- Every Gaussian monoid is a right-divisibility lcm-monoid. -/
theorem IsGaussianMonoid.isRightDivLcmMonoid (hM : IsGaussianMonoid M) :
    IsRightDivLcmMonoid M :=
  ⟨hM.isAtomic.hasNoNontrivialUnit, hM.isCancelMul.toIsRightCancelMul, hM.hasLeftLcm⟩

/-- Being a Gaussian monoid is preserved under monoid isomorphisms. -/
theorem IsGaussianMonoid.of_mulEquiv (hM : IsGaussianMonoid M) (e : M ≃* N) :
    IsGaussianMonoid N :=
  ⟨hM.isAtomic.of_mulEquiv e, isCancelMul_of_mulEquiv hM.isCancelMul e,
    fun x y ↦
      ⟨hasRightLcm_of_mulEquiv hM.hasRightLcm e x y,
        hasLeftLcm_of_mulEquiv hM.hasLeftLcm e x y,
        hasLeftGcd_of_mulEquiv hM.hasLeftGcd e x y,
        hasRightGcd_of_mulEquiv hM.hasRightGcd e x y⟩⟩

end LcmAndGaussianMonoids

section DivisorsAndGarsideMonoids

section

variable {M N : Type*} [Monoid M] [Monoid N]

/-- The set of left divisors of an element $\Delta \in M$. -/
def leftDivisors (Δ : M) : Set M :=
  {x : M | LeftDvd x Δ}

/-- Definitional equation for `Monoid.leftDivisors`. -/
theorem leftDivisors_def : (leftDivisors : M → Set M) = fun Δ ↦ {x : M | LeftDvd x Δ} := by
  rfl

/-- Membership characterization of `Monoid.leftDivisors`. -/
@[simp, grind =]
theorem mem_leftDivisors_iff {Δ x : M} : x ∈ leftDivisors Δ ↔ LeftDvd x Δ :=
  Iff.rfl

/-- The set of right divisors of an element $\Delta \in M$. -/
def rightDivisors (Δ : M) : Set M :=
  {x : M | RightDvd Δ x}

/-- Definitional equation for `Monoid.rightDivisors`. -/
theorem rightDivisors_def : (rightDivisors : M → Set M) = fun Δ ↦ {x : M | RightDvd Δ x} := by
  rfl

/-- Membership characterization of `Monoid.rightDivisors`. -/
@[simp, grind =]
theorem mem_rightDivisors_iff {Δ x : M} : x ∈ rightDivisors Δ ↔ RightDvd Δ x :=
  Iff.rfl

/-- An element $\Delta \in M$ is balanced if its sets of left and right divisors coincide. -/
def IsBalanced (Δ : M) : Prop :=
  leftDivisors Δ = rightDivisors Δ

/-- Definitional equation for `Monoid.IsBalanced`. -/
theorem isBalanced_def :
    (IsBalanced : M → Prop) = fun Δ ↦ leftDivisors Δ = rightDivisors Δ := by
  rfl

/-- Unfolding characterization of `Monoid.IsBalanced`. -/
@[simp, grind =]
theorem isBalanced_iff (Δ : M) : IsBalanced Δ ↔ leftDivisors Δ = rightDivisors Δ :=
  Iff.rfl

/-- For a balanced element $\Delta$, left divisibility and right divisibility of $\Delta$ are
equivalent. -/
theorem IsBalanced.leftDvd_iff_rightDvd {Δ : M} (hΔ : IsBalanced Δ) (x : M) :
    LeftDvd x Δ ↔ RightDvd Δ x := by
  simpa only [mem_leftDivisors_iff, mem_rightDivisors_iff] using Set.ext_iff.mp hΔ x

private theorem image_leftDivisors_mulEquiv (e : M ≃* N) (Δ : M) :
    e '' leftDivisors Δ = leftDivisors (e Δ) := by
  ext y
  simp only [Set.mem_image, mem_leftDivisors_iff]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact e.toMonoidHom.map_leftDvd hx
  · intro hy
    refine ⟨e.symm y, ?_, e.apply_symm_apply y⟩
    simpa using e.symm.toMonoidHom.map_leftDvd hy

private theorem image_rightDivisors_mulEquiv (e : M ≃* N) (Δ : M) :
    e '' rightDivisors Δ = rightDivisors (e Δ) := by
  ext y
  simp only [Set.mem_image, mem_rightDivisors_iff]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact e.toMonoidHom.map_rightDvd hx
  · intro hy
    refine ⟨e.symm y, ?_, e.apply_symm_apply y⟩
    simpa using e.symm.toMonoidHom.map_rightDvd hy

private theorem isBalanced_map_mulEquiv (e : M ≃* N) {Δ : M} (hΔ : IsBalanced Δ) :
    IsBalanced (e Δ) := by
  rw [isBalanced_iff, ← image_leftDivisors_mulEquiv e Δ, ← image_rightDivisors_mulEquiv e Δ, hΔ]

private theorem closure_leftDivisors_map_mulEquiv (e : M ≃* N) {Δ : M}
    (hgen : Submonoid.closure (leftDivisors Δ) = ⊤) :
    Submonoid.closure (leftDivisors (e Δ)) = ⊤ := by
  rw [← image_leftDivisors_mulEquiv e Δ]
  change Submonoid.closure (e.toMonoidHom '' leftDivisors Δ) = ⊤
  rw [← MonoidHom.map_mclosure, hgen, Submonoid.eq_top_iff']
  intro y
  exact ⟨e.symm y, trivial, e.apply_symm_apply y⟩

end

/-- A monoid $M$ is quasi-Garside if it is Gaussian and contains a balanced element $\Delta$ whose
divisors generate $M$. -/
def IsQuasiGarsideMonoid (M : Type*) [Monoid M] : Prop :=
  IsGaussianMonoid M ∧ ∃ Δ : M, IsBalanced Δ ∧ Submonoid.closure (leftDivisors Δ) = ⊤

/-- Definitional equation for `Monoid.IsQuasiGarsideMonoid`. -/
theorem isQuasiGarsideMonoid_def (M : Type*) [Monoid M] :
    IsQuasiGarsideMonoid M =
      (IsGaussianMonoid M ∧
        ∃ Δ : M, IsBalanced Δ ∧ Submonoid.closure (leftDivisors Δ) = ⊤) := by
  rfl

/-- Unfolding characterization of `Monoid.IsQuasiGarsideMonoid`. -/
@[simp, grind =]
theorem isQuasiGarsideMonoid_iff (M : Type*) [Monoid M] :
    IsQuasiGarsideMonoid M ↔
      IsGaussianMonoid M ∧ ∃ Δ : M, IsBalanced Δ ∧ Submonoid.closure (leftDivisors Δ) = ⊤ :=
  Iff.rfl

section

variable {M N : Type*} [Monoid M] [Monoid N]

/-- Every quasi-Garside monoid is Gaussian. -/
theorem IsQuasiGarsideMonoid.isGaussianMonoid (hM : IsQuasiGarsideMonoid M) :
    IsGaussianMonoid M :=
  hM.1

/-- Being a quasi-Garside monoid is preserved under monoid isomorphisms. -/
theorem IsQuasiGarsideMonoid.of_mulEquiv (hM : IsQuasiGarsideMonoid M) (e : M ≃* N) :
    IsQuasiGarsideMonoid N := by
  rcases hM with ⟨hG, Δ, hbal, hgen⟩
  exact ⟨hG.of_mulEquiv e, e Δ, isBalanced_map_mulEquiv e hbal,
    closure_leftDivisors_map_mulEquiv e hgen⟩

end

/-- A monoid $M$ is Garside if it is Gaussian and contains a balanced element $\Delta$ whose set
of divisors is finite and generates $M$. -/
def IsGarsideMonoid (M : Type*) [Monoid M] : Prop :=
  IsGaussianMonoid M ∧
    ∃ Δ : M, IsBalanced Δ ∧ (leftDivisors Δ).Finite ∧ Submonoid.closure (leftDivisors Δ) = ⊤

/-- Definitional equation for `Monoid.IsGarsideMonoid`. -/
theorem isGarsideMonoid_def (M : Type*) [Monoid M] :
    IsGarsideMonoid M =
      (IsGaussianMonoid M ∧
        ∃ Δ : M, IsBalanced Δ ∧ (leftDivisors Δ).Finite ∧
          Submonoid.closure (leftDivisors Δ) = ⊤) := by
  rfl

/-- Unfolding characterization of `Monoid.IsGarsideMonoid`. -/
@[simp, grind =]
theorem isGarsideMonoid_iff (M : Type*) [Monoid M] :
    IsGarsideMonoid M ↔
      IsGaussianMonoid M ∧
        ∃ Δ : M, IsBalanced Δ ∧ (leftDivisors Δ).Finite ∧
          Submonoid.closure (leftDivisors Δ) = ⊤ :=
  Iff.rfl

section

variable {M N : Type*} [Monoid M] [Monoid N]

/-- Every Garside monoid is quasi-Garside. -/
theorem IsGarsideMonoid.isQuasiGarsideMonoid (hM : IsGarsideMonoid M) :
    IsQuasiGarsideMonoid M := by
  rcases hM with ⟨hG, Δ, hbal, _, hgen⟩
  exact ⟨hG, Δ, hbal, hgen⟩

/-- Every Garside monoid is Gaussian. -/
theorem IsGarsideMonoid.isGaussianMonoid (hM : IsGarsideMonoid M) :
    IsGaussianMonoid M :=
  hM.1

/-- Being a Garside monoid is preserved under monoid isomorphisms. -/
theorem IsGarsideMonoid.of_mulEquiv (hM : IsGarsideMonoid M) (e : M ≃* N) :
    IsGarsideMonoid N := by
  rcases hM with ⟨hG, Δ, hbal, hfin, hgen⟩
  refine ⟨hG.of_mulEquiv e, e Δ, isBalanced_map_mulEquiv e hbal, ?_,
    closure_leftDivisors_map_mulEquiv e hgen⟩
  rw [← image_leftDivisors_mulEquiv e Δ]
  exact hfin.image e

end

end DivisorsAndGarsideMonoids

section GroupsOfFractionsAndOre

/-- A group $G$ is a (two-sided) group of fractions of a monoid $M$ if there exists an injective
monoid homomorphism $\iota : M \to G$ such that every element of $G$ can be written both as a
right fraction $\iota(a)\iota(b)^{-1}$ and as a left fraction $\iota(c)^{-1}\iota(d)$. -/
def IsGroupOfFractions (M G : Type*) [Monoid M] [Group G] : Prop :=
  ∃ ι : M →* G, Function.Injective ι ∧
    (∀ g : G, ∃ a b : M, g = ι a * (ι b)⁻¹) ∧
    (∀ g : G, ∃ c d : M, g = (ι c)⁻¹ * ι d)

/-- Definitional equation for `Monoid.IsGroupOfFractions`. -/
theorem isGroupOfFractions_def (M G : Type*) [Monoid M] [Group G] :
    IsGroupOfFractions M G =
      (∃ ι : M →* G, Function.Injective ι ∧
        (∀ g : G, ∃ a b : M, g = ι a * (ι b)⁻¹) ∧
        (∀ g : G, ∃ c d : M, g = (ι c)⁻¹ * ι d)) := by
  rfl

/-- Unfolding characterization of `Monoid.IsGroupOfFractions`. -/
@[simp, grind =]
theorem isGroupOfFractions_iff (M G : Type*) [Monoid M] [Group G] :
    IsGroupOfFractions M G ↔
      ∃ ι : M →* G, Function.Injective ι ∧
        (∀ g : G, ∃ a b : M, g = ι a * (ι b)⁻¹) ∧
        (∀ g : G, ∃ c d : M, g = (ι c)⁻¹ * ι d) :=
  Iff.rfl

variable {M : Type*} [Monoid M]

private theorem envelopingGroup_exists_left_fraction
    (hOreL : ∀ x y : M, ∃ u v : M, u * x = v * y) (g : Semigroup.EnvelopingGroup M) :
    ∃ c d : M, g = (Semigroup.EnvelopingGroup.ofMonoidHom c)⁻¹ *
      Semigroup.EnvelopingGroup.ofMonoidHom d := by
  let ι : M →* Semigroup.EnvelopingGroup M := Semigroup.EnvelopingGroup.ofMonoidHom
  let H : Subgroup (Semigroup.EnvelopingGroup M) :=
    { carrier := {w | ∃ c d : M, w = (ι c)⁻¹ * ι d}
      one_mem' := ⟨1, 1, by simp⟩
      mul_mem' := by
        rintro _ _ ⟨c₁, d₁, rfl⟩ ⟨c₂, d₂, rfl⟩
        rcases hOreL d₁ c₂ with ⟨u, v, huv⟩
        refine ⟨u * c₁, v * d₂, ?_⟩
        have hmid : ι d₁ * (ι c₂)⁻¹ = (ι u)⁻¹ * ι v := by
          rw [eq_inv_mul_iff_mul_eq, ← mul_assoc, ← map_mul, huv, map_mul, mul_assoc,
            mul_inv_cancel, mul_one]
        calc
          (ι c₁)⁻¹ * ι d₁ * ((ι c₂)⁻¹ * ι d₂)
              = (ι c₁)⁻¹ * (ι d₁ * (ι c₂)⁻¹) * ι d₂ := by simp only [mul_assoc]
          _ = (ι c₁)⁻¹ * ((ι u)⁻¹ * ι v) * ι d₂ := by rw [hmid]
          _ = (ι (u * c₁))⁻¹ * ι (v * d₂) := by
              rw [map_mul, map_mul, mul_inv_rev]
              simp only [mul_assoc]
      inv_mem' := by
        rintro _ ⟨c, d, rfl⟩
        exact ⟨d, c, by simp⟩ }
  exact Semigroup.EnvelopingGroup.mem_of_forall_of_mem H
    (fun x ↦ ⟨1, x, by simp [ι, Semigroup.EnvelopingGroup.ofMonoidHom_apply]⟩) g

private theorem envelopingGroup_exists_right_fraction
    (hOreR : ∀ x y : M, ∃ u v : M, x * u = y * v) (g : Semigroup.EnvelopingGroup M) :
    ∃ a b : M, g = Semigroup.EnvelopingGroup.ofMonoidHom a *
      (Semigroup.EnvelopingGroup.ofMonoidHom b)⁻¹ := by
  let ι : M →* Semigroup.EnvelopingGroup M := Semigroup.EnvelopingGroup.ofMonoidHom
  let H : Subgroup (Semigroup.EnvelopingGroup M) :=
    { carrier := {w | ∃ a b : M, w = ι a * (ι b)⁻¹}
      one_mem' := ⟨1, 1, by simp⟩
      mul_mem' := by
        rintro _ _ ⟨a₁, b₁, rfl⟩ ⟨a₂, b₂, rfl⟩
        rcases hOreR b₁ a₂ with ⟨u, v, huv⟩
        refine ⟨a₁ * u, b₂ * v, ?_⟩
        have hmid : (ι b₁)⁻¹ * ι a₂ = ι u * (ι v)⁻¹ := by
          rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, ← map_mul, huv, map_mul, mul_assoc,
            mul_inv_cancel, mul_one]
        calc
          ι a₁ * (ι b₁)⁻¹ * (ι a₂ * (ι b₂)⁻¹)
              = ι a₁ * ((ι b₁)⁻¹ * ι a₂) * (ι b₂)⁻¹ := by simp only [mul_assoc]
          _ = ι a₁ * (ι u * (ι v)⁻¹) * (ι b₂)⁻¹ := by rw [hmid]
          _ = ι (a₁ * u) * (ι (b₂ * v))⁻¹ := by
              rw [map_mul, map_mul, mul_inv_rev]
              simp only [mul_assoc]
      inv_mem' := by
        rintro _ ⟨a, b, rfl⟩
        exact ⟨b, a, by simp⟩ }
  exact Semigroup.EnvelopingGroup.mem_of_forall_of_mem H
    (fun x ↦ ⟨x, 1, by simp [ι, Semigroup.EnvelopingGroup.ofMonoidHom_apply]⟩) g

/-- Any group of fractions $G$ of a monoid $M$ is canonically isomorphic to the universal
enveloping group $\mathcal{G}(M)$. -/
noncomputable def IsGroupOfFractions.mulEquivEnvelopingGroup {G : Type*} [Group G]
    (h : IsGroupOfFractions M G) : G ≃* Semigroup.EnvelopingGroup M := by
  classical
  let ι : M →* G := h.choose
  have hι : Function.Injective ι ∧ (∀ g : G, ∃ a b : M, g = ι a * (ι b)⁻¹) ∧
      (∀ g : G, ∃ c d : M, g = (ι c)⁻¹ * ι d) := h.choose_spec
  have hOreL : ∀ x y : M, ∃ u v : M, u * x = v * y := by
    intro x y
    rcases hι.2.2 (ι x * (ι y)⁻¹) with ⟨u, v, huv⟩
    refine ⟨u, v, hι.1 ?_⟩
    rw [map_mul, map_mul]
    calc
      ι u * ι x = ι u * (ι x * (ι y)⁻¹) * ι y := by
        rw [mul_assoc, mul_assoc, inv_mul_cancel, mul_one]
      _ = ι u * ((ι u)⁻¹ * ι v) * ι y := by rw [huv]
      _ = ι v * ι y := by simp
  let φ : Semigroup.EnvelopingGroup M →* G := Semigroup.EnvelopingGroup.lift ι.toMulHom
  have hsurj : Function.Surjective φ := by
    intro g
    rcases hι.2.2 g with ⟨c, d, rfl⟩
    refine ⟨(Semigroup.EnvelopingGroup.ofMonoidHom c)⁻¹ *
      Semigroup.EnvelopingGroup.ofMonoidHom d, ?_⟩
    simp [φ, Semigroup.EnvelopingGroup.ofMonoidHom_apply, Semigroup.EnvelopingGroup.lift_of]
  have hinj : Function.Injective φ := by
    intro x y hxy
    have h1 : φ (x * y⁻¹) = 1 := by rw [map_mul, map_inv, hxy, mul_inv_cancel]
    rcases envelopingGroup_exists_left_fraction hOreL (x * y⁻¹) with ⟨c, d, hcd⟩
    rw [hcd, map_mul, map_inv] at h1
    simp only [φ, Semigroup.EnvelopingGroup.ofMonoidHom_apply,
      Semigroup.EnvelopingGroup.lift_of] at h1
    have heq : c = d := hι.1 (inv_mul_eq_one.mp h1)
    have hxy1 : x * y⁻¹ = 1 := by rw [hcd, heq, inv_mul_cancel]
    exact mul_inv_eq_one.mp hxy1
  exact (MulEquiv.ofBijective φ ⟨hinj, hsurj⟩).symm

/-- Left Ore set structure on the entire submonoid $\top \le M$ of a two-sided cancellative monoid
with binary left least common multiples. -/
@[instance_reducible]
noncomputable def oreSetTop [IsCancelMul M] (hL : ∀ x y : M, HasLeftLcm x y) :
    OreLocalization.OreSet (⊤ : Submonoid M) where
  ore_right_cancel r₁ r₂ s h := ⟨1, by simpa using mul_right_cancel h⟩
  oreNum r s := (hL r s.1).isLeftLcm_leftLcm.2.1.choose
  oreDenom r s := ⟨(hL r s.1).isLeftLcm_leftLcm.1.choose, trivial⟩
  ore_eq r s := by
    have h1 := (hL r s.1).isLeftLcm_leftLcm.1.choose_spec
    have h2 := (hL r s.1).isLeftLcm_leftLcm.2.1.choose_spec
    exact h1.symm.trans h2

/-- Group structure on the left Ore localization of a two-sided cancellative monoid with binary
left least common multiples at $\top$. -/
@[instance_reducible]
noncomputable def oreGroupTop [IsCancelMul M] (hL : ∀ x y : M, HasLeftLcm x y) :
    Group (@OreLocalization M _ (⊤ : Submonoid M) (oreSetTop hL) M _) := by
  let _ : OreLocalization.OreSet (⊤ : Submonoid M) := oreSetTop hL
  let invFun : OreLocalization (⊤ : Submonoid M) M → OreLocalization (⊤ : Submonoid M) M :=
    OreLocalization.liftExpand (fun r s ↦ OreLocalization.oreDiv (s : M) ⟨r, trivial⟩)
      (fun r t s ht ↦ by
        simpa [smul_eq_mul] using OreLocalization.expand (s : M) ⟨r, trivial⟩ t trivial)
  exact
    { inv := invFun
      inv_mul_cancel := fun x ↦ by
        induction x with
        | _ r s =>
          simpa [invFun] using OreLocalization.mul_inv s ⟨r, trivial⟩ }

/-- In a two-sided cancellative monoid with binary left least common multiples, the canonical
homomorphism $M \to \mathcal{G}(M)$ into the universal enveloping group is injective. -/
theorem envelopingGroup_ofMonoidHom_injective [IsCancelMul M] (hL : ∀ x y : M, HasLeftLcm x y) :
    Function.Injective (Semigroup.EnvelopingGroup.ofMonoidHom (M := M)) := by
  let _ : OreLocalization.OreSet (⊤ : Submonoid M) := oreSetTop hL
  let _ : Group (OreLocalization (⊤ : Submonoid M) M) := oreGroupTop hL
  let f : M →ₙ* OreLocalization (⊤ : Submonoid M) M :=
    (OreLocalization.numeratorHom (R := M) (S := (⊤ : Submonoid M))).toMulHom
  let ψ : Semigroup.EnvelopingGroup M →* OreLocalization (⊤ : Submonoid M) M :=
    Semigroup.EnvelopingGroup.lift f
  intro x y hxy
  have hnum : OreLocalization.oreDiv x (1 : (⊤ : Submonoid M)) =
      OreLocalization.oreDiv y (1 : (⊤ : Submonoid M)) := by
    have hψ : ψ (Semigroup.EnvelopingGroup.of x) = ψ (Semigroup.EnvelopingGroup.of y) := by
      simpa only [Semigroup.EnvelopingGroup.ofMonoidHom_apply] using congrArg ψ hxy
    rw [Semigroup.EnvelopingGroup.lift_of, Semigroup.EnvelopingGroup.lift_of] at hψ
    exact hψ
  rw [OreLocalization.oreDiv_eq_iff] at hnum
  rcases hnum with ⟨u, v, huv, h1⟩
  have hvu : (u : M) = v := by simpa using h1
  rw [Submonoid.smul_def, smul_eq_mul, smul_eq_mul, hvu] at huv
  exact (mul_left_cancel huv).symm

/-- A two-sided cancellative monoid with binary left and right least common multiples has its
universal enveloping group $\mathcal{G}(M)$ as a two-sided group of fractions. -/
theorem isGroupOfFractions_envelopingGroup [IsCancelMul M]
    (hL : ∀ x y : M, HasLeftLcm x y) (hR : ∀ x y : M, HasRightLcm x y) :
    IsGroupOfFractions M (Semigroup.EnvelopingGroup M) := by
  refine ⟨Semigroup.EnvelopingGroup.ofMonoidHom, envelopingGroup_ofMonoidHom_injective hL, ?_, ?_⟩
  · refine envelopingGroup_exists_right_fraction fun x y ↦ ?_
    rcases (hR x y).isRightLcm_rightLcm with ⟨⟨u, hu⟩, ⟨v, hv⟩, _⟩
    exact ⟨u, v, hu.symm.trans hv⟩
  · refine envelopingGroup_exists_left_fraction fun x y ↦ ?_
    rcases (hL x y).isLeftLcm_leftLcm with ⟨⟨u, hu⟩, ⟨v, hv⟩, _⟩
    exact ⟨u, v, hu.symm.trans hv⟩

/-- For every Gaussian monoid $M$, its universal enveloping group $\mathcal{G}(M)$ is a group of
fractions of $M$. -/
theorem IsGaussianMonoid.isGroupOfFractions_envelopingGroup (hM : IsGaussianMonoid M) :
    IsGroupOfFractions M (Semigroup.EnvelopingGroup M) := by
  have _ : IsCancelMul M := hM.isCancelMul
  exact Monoid.isGroupOfFractions_envelopingGroup hM.hasLeftLcm hM.hasRightLcm

private theorem isGroupOfFractions_of_mulEquiv_right {G H : Type*} [Group G] [Group H]
    (h : IsGroupOfFractions M G) (e : G ≃* H) : IsGroupOfFractions M H := by
  rcases h with ⟨ι, hinj, hR, hL⟩
  refine ⟨e.toMonoidHom.comp ι, e.injective.comp hinj, ?_, ?_⟩
  · intro y
    rcases hR (e.symm y) with ⟨a, b, hab⟩
    refine ⟨a, b, ?_⟩
    have := congrArg e hab
    simpa [map_mul, map_inv] using this
  · intro y
    rcases hL (e.symm y) with ⟨c, d, hcd⟩
    refine ⟨c, d, ?_⟩
    have := congrArg e hcd
    simpa [map_mul, map_inv] using this

private theorem exists_submonoid_equiv_of_isGroupOfFractions
    {G : Type u} [Group G] {M' : Type v} [Monoid M'] (hG : IsGroupOfFractions M' G) :
    ∃ (S : Submonoid G), Nonempty (M' ≃* S) ∧ IsGroupOfFractions S G := by
  rcases hG with ⟨ι, hinj, hR, hL⟩
  let S : Submonoid G := MonoidHom.mrange ι
  let e : M' ≃* S :=
    MulEquiv.ofBijective (MonoidHom.mrangeRestrict ι)
      ⟨fun a b hab ↦ hinj (congrArg Subtype.val hab), MonoidHom.mrangeRestrict_surjective ι⟩
  refine ⟨S, ⟨e⟩, S.subtype, Subtype.val_injective, ?_, ?_⟩
  · intro g
    rcases hR g with ⟨a, b, rfl⟩
    exact ⟨⟨ι a, ⟨a, rfl⟩⟩, ⟨ι b, ⟨b, rfl⟩⟩, rfl⟩
  · intro g
    rcases hL g with ⟨c, d, rfl⟩
    exact ⟨⟨ι c, ⟨c, rfl⟩⟩, ⟨ι d, ⟨d, rfl⟩⟩, rfl⟩

/-- A group $G$ is a Gaussian group if it is the group of fractions of some Gaussian monoid. -/
def IsGaussianGroup (G : Type u) [Group G] : Prop :=
  ∃ (M : Type u) (_ : Monoid M), IsGaussianMonoid M ∧ IsGroupOfFractions M G

/-- Definitional equation for `Monoid.IsGaussianGroup`. -/
theorem isGaussianGroup_def (G : Type u) [Group G] :
    IsGaussianGroup G =
      ∃ (M : Type u) (_ : Monoid M), IsGaussianMonoid M ∧ IsGroupOfFractions M G := by
  rfl

/-- Unfolding characterization of `Monoid.IsGaussianGroup`. -/
@[simp, grind =]
theorem isGaussianGroup_iff (G : Type u) [Group G] :
    IsGaussianGroup G ↔
      ∃ (M : Type u) (_ : Monoid M), IsGaussianMonoid M ∧ IsGroupOfFractions M G :=
  Iff.rfl

/-- Cross-universe constructor for `Monoid.IsGaussianGroup`: if a group $G$ is the group of
fractions of a Gaussian monoid $M'$ in any universe, then $G$ is a Gaussian group. -/
theorem isGaussianGroup_of_exists {G : Type u} [Group G] {M' : Type v} [Monoid M']
    (hM : IsGaussianMonoid M') (hG : IsGroupOfFractions M' G) : IsGaussianGroup G := by
  rcases exists_submonoid_equiv_of_isGroupOfFractions hG with ⟨S, ⟨e⟩, hS⟩
  exact ⟨S, inferInstance, hM.of_mulEquiv e, hS⟩

/-- The universal enveloping group of a Gaussian monoid is a Gaussian group. -/
theorem IsGaussianMonoid.isGaussianGroup_envelopingGroup (hM : IsGaussianMonoid M) :
    IsGaussianGroup (Semigroup.EnvelopingGroup M) :=
  isGaussianGroup_of_exists hM hM.isGroupOfFractions_envelopingGroup

/-- Being a Gaussian group is preserved under group isomorphisms. -/
theorem IsGaussianGroup.of_mulEquiv {G : Type u} {H : Type v} [Group G] [Group H]
    (hG : IsGaussianGroup G) (e : G ≃* H) : IsGaussianGroup H := by
  rcases hG with ⟨M', _, hM, hfrac⟩
  exact isGaussianGroup_of_exists hM (isGroupOfFractions_of_mulEquiv_right hfrac e)

/-- A group $G$ is a Garside group if it is the group of fractions of some Garside monoid. -/
def IsGarsideGroup (G : Type u) [Group G] : Prop :=
  ∃ (M : Type u) (_ : Monoid M), IsGarsideMonoid M ∧ IsGroupOfFractions M G

/-- Definitional equation for `Monoid.IsGarsideGroup`. -/
theorem isGarsideGroup_def (G : Type u) [Group G] :
    IsGarsideGroup G =
      ∃ (M : Type u) (_ : Monoid M), IsGarsideMonoid M ∧ IsGroupOfFractions M G := by
  rfl

/-- Unfolding characterization of `Monoid.IsGarsideGroup`. -/
@[simp, grind =]
theorem isGarsideGroup_iff (G : Type u) [Group G] :
    IsGarsideGroup G ↔
      ∃ (M : Type u) (_ : Monoid M), IsGarsideMonoid M ∧ IsGroupOfFractions M G :=
  Iff.rfl

/-- Cross-universe constructor for `Monoid.IsGarsideGroup`: if a group $G$ is the group of
fractions of a Garside monoid $M'$ in any universe, then $G$ is a Garside group. -/
theorem isGarsideGroup_of_exists {G : Type u} [Group G] {M' : Type v} [Monoid M']
    (hM : IsGarsideMonoid M') (hG : IsGroupOfFractions M' G) : IsGarsideGroup G := by
  rcases exists_submonoid_equiv_of_isGroupOfFractions hG with ⟨S, ⟨e⟩, hS⟩
  exact ⟨S, inferInstance, hM.of_mulEquiv e, hS⟩

/-- The universal enveloping group of a Garside monoid is a Garside group. -/
theorem IsGarsideMonoid.isGarsideGroup_envelopingGroup (hM : IsGarsideMonoid M) :
    IsGarsideGroup (Semigroup.EnvelopingGroup M) :=
  isGarsideGroup_of_exists hM hM.isGaussianMonoid.isGroupOfFractions_envelopingGroup

/-- Every Garside group is a Gaussian group. -/
theorem IsGarsideGroup.isGaussianGroup {G : Type u} [Group G] (hG : IsGarsideGroup G) :
    IsGaussianGroup G := by
  rcases hG with ⟨M', _, hM, hfrac⟩
  exact ⟨M', inferInstance, hM.isGaussianMonoid, hfrac⟩

/-- Being a Garside group is preserved under group isomorphisms. -/
theorem IsGarsideGroup.of_mulEquiv {G : Type u} {H : Type v} [Group G] [Group H]
    (hG : IsGarsideGroup G) (e : G ≃* H) : IsGarsideGroup H := by
  rcases hG with ⟨M', _, hM, hfrac⟩
  exact isGarsideGroup_of_exists hM (isGroupOfFractions_of_mulEquiv_right hfrac e)

end GroupsOfFractionsAndOre

section Witnesses

/-- The free monogenic monoid `Multiplicative ℕ` is a Garside monoid with Garside element
`Multiplicative.ofAdd 1`. -/
theorem isGarsideMonoid_multiplicative_nat : IsGarsideMonoid (Multiplicative ℕ) := by
  have hatom : IsAtomic (Multiplicative ℕ) :=
    isAtomic_of_length_function (fun x ↦ Multiplicative.toAdd x)
      (fun x y ↦ rfl) (fun x ↦ by simp)
  have hgauss : IsGaussianMonoid (Multiplicative ℕ) :=
    ⟨hatom, isCancelMul_multiplicative_nat, fun x y ↦
      ⟨by simpa using hasRightLcm_ofAdd (Multiplicative.toAdd x) (Multiplicative.toAdd y),
        by simpa using hasLeftLcm_ofAdd (Multiplicative.toAdd x) (Multiplicative.toAdd y),
        by simpa using hasLeftGcd_ofAdd (Multiplicative.toAdd x) (Multiplicative.toAdd y),
        by simpa using hasRightGcd_ofAdd (Multiplicative.toAdd x) (Multiplicative.toAdd y)⟩⟩
  refine ⟨hgauss, Multiplicative.ofAdd 1, ?_, ?_, ?_⟩
  · ext x
    rw [mem_leftDivisors_iff, mem_rightDivisors_iff, rightDvd_iff_leftDvd]
  · have hsub : leftDivisors (Multiplicative.ofAdd (1 : ℕ)) ⊆
        {1, Multiplicative.ofAdd (1 : ℕ)} := by
      intro x hx
      rw [mem_leftDivisors_iff] at hx
      have hx' : LeftDvd (Multiplicative.ofAdd (Multiplicative.toAdd x))
          (Multiplicative.ofAdd (1 : ℕ)) := by simpa using hx
      have hle : Multiplicative.toAdd x ≤ 1 := leftDvd_ofAdd_iff.mp hx'
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle with h0 | h1
      · left; exact Multiplicative.toAdd.injective (by simpa using h0)
      · right; exact Multiplicative.toAdd.injective (by simpa using h1)
    exact ((Set.finite_singleton _).insert _).subset hsub
  · rw [Submonoid.eq_top_iff']
    intro x
    have hmem : Multiplicative.ofAdd (1 : ℕ) ∈
        Submonoid.closure (leftDivisors (Multiplicative.ofAdd (1 : ℕ))) :=
      Submonoid.subset_closure (leftDvd_refl _)
    have hpow : (Multiplicative.ofAdd (1 : ℕ)) ^ Multiplicative.toAdd x = x := by
      apply Multiplicative.toAdd.injective
      simp
    rw [← hpow]
    exact pow_mem hmem _

private theorem prod_leftDvd_iff {A B : Type*} [Monoid A] [Monoid B] {x y : A × B} :
    LeftDvd x y ↔ LeftDvd x.1 y.1 ∧ LeftDvd x.2 y.2 := by
  constructor
  · rintro ⟨⟨z₁, z₂⟩, hz⟩
    exact ⟨⟨z₁, congrArg Prod.fst hz⟩, ⟨z₂, congrArg Prod.snd hz⟩⟩
  · rintro ⟨⟨z₁, h₁⟩, ⟨z₂, h₂⟩⟩
    exact ⟨(z₁, z₂), Prod.ext h₁ h₂⟩

private theorem prod_rightDvd_iff {A B : Type*} [Monoid A] [Monoid B] {x y : A × B} :
    RightDvd x y ↔ RightDvd x.1 y.1 ∧ RightDvd x.2 y.2 := by
  constructor
  · rintro ⟨⟨z₁, z₂⟩, hz⟩
    exact ⟨⟨z₁, congrArg Prod.fst hz⟩, ⟨z₂, congrArg Prod.snd hz⟩⟩
  · rintro ⟨⟨z₁, h₁⟩, ⟨z₂, h₂⟩⟩
    exact ⟨(z₁, z₂), Prod.ext h₁ h₂⟩

/-- The direct product `Multiplicative ℕ × Multiplicative ℕ` is a Garside monoid with Garside
element `(Multiplicative.ofAdd 1, Multiplicative.ofAdd 1)`. -/
theorem isGarsideMonoid_multiplicative_nat_prod :
    IsGarsideMonoid (Multiplicative ℕ × Multiplicative ℕ) := by
  have hatom : IsAtomic (Multiplicative ℕ × Multiplicative ℕ) :=
    isAtomic_of_length_function
      (fun p ↦ Multiplicative.toAdd p.1 + Multiplicative.toAdd p.2)
      (fun p q ↦ by
        change (Multiplicative.toAdd p.1 + Multiplicative.toAdd q.1) +
            (Multiplicative.toAdd p.2 + Multiplicative.toAdd q.2) =
          (Multiplicative.toAdd p.1 + Multiplicative.toAdd p.2) +
            (Multiplicative.toAdd q.1 + Multiplicative.toAdd q.2)
        omega)
      (fun p ↦ by
        constructor
        · intro h
          have h1 : Multiplicative.toAdd p.1 = 0 := by omega
          have h2 : Multiplicative.toAdd p.2 = 0 := by omega
          exact Prod.ext (Multiplicative.toAdd.injective (by simpa using h1))
            (Multiplicative.toAdd.injective (by simpa using h2))
        · rintro rfl
          simp)
  have hcancel : IsCancelMul (Multiplicative ℕ × Multiplicative ℕ) :=
    have _ : IsCancelMul (Multiplicative ℕ) := isCancelMul_multiplicative_nat
    have _ : IsLeftCancelMul (Multiplicative ℕ × Multiplicative ℕ) :=
      ⟨fun a b c h ↦ by
        dsimp only at h
        exact Prod.ext (mul_left_cancel (congrArg Prod.fst h))
          (mul_left_cancel (congrArg Prod.snd h))⟩
    have _ : IsRightCancelMul (Multiplicative ℕ × Multiplicative ℕ) :=
      ⟨fun a b c h ↦ by
        dsimp only at h
        exact Prod.ext (mul_right_cancel (congrArg Prod.fst h))
          (mul_right_cancel (congrArg Prod.snd h))⟩
    {}
  have hgauss : IsGaussianMonoid (Multiplicative ℕ × Multiplicative ℕ) := by
    refine ⟨hatom, hcancel, fun x y ↦ ?_⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · refine ⟨(Multiplicative.ofAdd (max (Multiplicative.toAdd x.1) (Multiplicative.toAdd y.1)),
          Multiplicative.ofAdd (max (Multiplicative.toAdd x.2) (Multiplicative.toAdd y.2))),
        ?_, ?_, ?_⟩
      · rw [prod_leftDvd_iff]
        exact ⟨(isRightLcm_ofAdd _ _).1, (isRightLcm_ofAdd _ _).1⟩
      · rw [prod_leftDvd_iff]
        exact ⟨(isRightLcm_ofAdd _ _).2.1, (isRightLcm_ofAdd _ _).2.1⟩
      · intro z hxz hyz
        rw [prod_leftDvd_iff] at hxz hyz ⊢
        exact ⟨(isRightLcm_ofAdd _ _).2.2 z.1 hxz.1 hyz.1,
          (isRightLcm_ofAdd _ _).2.2 z.2 hxz.2 hyz.2⟩
    · refine ⟨(Multiplicative.ofAdd (max (Multiplicative.toAdd x.1) (Multiplicative.toAdd y.1)),
          Multiplicative.ofAdd (max (Multiplicative.toAdd x.2) (Multiplicative.toAdd y.2))),
        ?_, ?_, ?_⟩
      · rw [prod_rightDvd_iff]
        exact ⟨(isLeftLcm_ofAdd _ _).1, (isLeftLcm_ofAdd _ _).1⟩
      · rw [prod_rightDvd_iff]
        exact ⟨(isLeftLcm_ofAdd _ _).2.1, (isLeftLcm_ofAdd _ _).2.1⟩
      · intro z hxz hyz
        rw [prod_rightDvd_iff] at hxz hyz ⊢
        exact ⟨(isLeftLcm_ofAdd _ _).2.2 z.1 hxz.1 hyz.1,
          (isLeftLcm_ofAdd _ _).2.2 z.2 hxz.2 hyz.2⟩
    · refine ⟨(Multiplicative.ofAdd (min (Multiplicative.toAdd x.1) (Multiplicative.toAdd y.1)),
          Multiplicative.ofAdd (min (Multiplicative.toAdd x.2) (Multiplicative.toAdd y.2))),
        ?_, ?_, ?_⟩
      · rw [prod_leftDvd_iff]
        exact ⟨(isLeftGcd_ofAdd _ _).1, (isLeftGcd_ofAdd _ _).1⟩
      · rw [prod_leftDvd_iff]
        exact ⟨(isLeftGcd_ofAdd _ _).2.1, (isLeftGcd_ofAdd _ _).2.1⟩
      · intro z hzx hzy
        rw [prod_leftDvd_iff] at hzx hzy ⊢
        exact ⟨(isLeftGcd_ofAdd _ _).2.2 z.1 hzx.1 hzy.1,
          (isLeftGcd_ofAdd _ _).2.2 z.2 hzx.2 hzy.2⟩
    · refine ⟨(Multiplicative.ofAdd (min (Multiplicative.toAdd x.1) (Multiplicative.toAdd y.1)),
          Multiplicative.ofAdd (min (Multiplicative.toAdd x.2) (Multiplicative.toAdd y.2))),
        ?_, ?_, ?_⟩
      · rw [prod_rightDvd_iff]
        exact ⟨(isRightGcd_ofAdd _ _).1, (isRightGcd_ofAdd _ _).1⟩
      · rw [prod_rightDvd_iff]
        exact ⟨(isRightGcd_ofAdd _ _).2.1, (isRightGcd_ofAdd _ _).2.1⟩
      · intro z hzx hzy
        rw [prod_rightDvd_iff] at hzx hzy ⊢
        exact ⟨(isRightGcd_ofAdd _ _).2.2 z.1 hzx.1 hzy.1,
          (isRightGcd_ofAdd _ _).2.2 z.2 hzx.2 hzy.2⟩
  let Δ : Multiplicative ℕ × Multiplicative ℕ :=
    (Multiplicative.ofAdd 1, Multiplicative.ofAdd 1)
  refine ⟨hgauss, Δ, ?_, ?_, ?_⟩
  · ext p
    rw [mem_leftDivisors_iff, mem_rightDivisors_iff, rightDvd_iff_leftDvd]
  · have hsub : leftDivisors Δ ⊆
        {(1, 1), (Multiplicative.ofAdd 1, 1), (1, Multiplicative.ofAdd 1), Δ} := by
      intro p hp
      rw [mem_leftDivisors_iff, prod_leftDvd_iff] at hp
      have hp1' : LeftDvd (Multiplicative.ofAdd (Multiplicative.toAdd p.1))
          (Multiplicative.ofAdd (1 : ℕ)) := by simpa using hp.1
      have hp2' : LeftDvd (Multiplicative.ofAdd (Multiplicative.toAdd p.2))
          (Multiplicative.ofAdd (1 : ℕ)) := by simpa using hp.2
      have h1 : Multiplicative.toAdd p.1 ≤ 1 := leftDvd_ofAdd_iff.mp hp1'
      have h2 : Multiplicative.toAdd p.2 ≤ 1 := leftDvd_ofAdd_iff.mp hp2'
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h1 with hp1 | hp1 <;>
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h2 with hp2 | hp2
      · left; exact Prod.ext (Multiplicative.toAdd.injective (by simpa using hp1))
          (Multiplicative.toAdd.injective (by simpa using hp2))
      · right; right; left; exact Prod.ext (Multiplicative.toAdd.injective (by simpa using hp1))
          (Multiplicative.toAdd.injective (by simpa using hp2))
      · right; left; exact Prod.ext (Multiplicative.toAdd.injective (by simpa using hp1))
          (Multiplicative.toAdd.injective (by simpa using hp2))
      · right; right; right
        exact Prod.ext (Multiplicative.toAdd.injective (by simpa [Δ] using hp1))
          (Multiplicative.toAdd.injective (by simpa [Δ] using hp2))
    exact ((((Set.finite_singleton _).insert _).insert _).insert _).subset hsub
  · rw [Submonoid.eq_top_iff']
    intro p
    have h1 : (Multiplicative.ofAdd (1 : ℕ), (1 : Multiplicative ℕ)) ∈
        Submonoid.closure (leftDivisors Δ) :=
      Submonoid.subset_closure (prod_leftDvd_iff.mpr ⟨leftDvd_refl _, one_leftDvd _⟩)
    have h2 : ((1 : Multiplicative ℕ), Multiplicative.ofAdd (1 : ℕ)) ∈
        Submonoid.closure (leftDivisors Δ) :=
      Submonoid.subset_closure (prod_leftDvd_iff.mpr ⟨one_leftDvd _, leftDvd_refl _⟩)
    have hprod :
        (Multiplicative.ofAdd (1 : ℕ), (1 : Multiplicative ℕ)) ^ Multiplicative.toAdd p.1 *
          ((1 : Multiplicative ℕ), Multiplicative.ofAdd (1 : ℕ)) ^
            Multiplicative.toAdd p.2 = p := by
      apply Prod.ext <;> apply Multiplicative.toAdd.injective <;> simp
    rw [← hprod]
    exact mul_mem (pow_mem h1 _) (pow_mem h2 _)

/-- The infinite cyclic group `Multiplicative ℤ` is a Garside group. -/
theorem isGarsideGroup_multiplicative_int : IsGarsideGroup (Multiplicative ℤ) :=
  isGarsideMonoid_multiplicative_nat.isGarsideGroup_envelopingGroup.of_mulEquiv
    Semigroup.EnvelopingGroup.mulEquivMultiplicativeInt

/-- The infinite cyclic group `Multiplicative ℤ` is a Gaussian group. -/
theorem isGaussianGroup_multiplicative_int : IsGaussianGroup (Multiplicative ℤ) :=
  isGarsideGroup_multiplicative_int.isGaussianGroup

/-- The cyclic group of order $2$ written multiplicatively is atom-generated. -/
theorem isAtomGenerated_multiplicative_zmod_two :
    IsAtomGenerated (Multiplicative (ZMod 2)) := by
  have hzmod2 : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
  have hat : IsAtom (Multiplicative.ofAdd (1 : ZMod 2)) := by
    refine ⟨by decide, fun b c hbc ↦ ?_⟩
    have hadd : (1 : ZMod 2) = Multiplicative.toAdd b + Multiplicative.toAdd c :=
      congrArg Multiplicative.toAdd hbc
    rcases hzmod2 (Multiplicative.toAdd b) with hb | hb
    · left; exact Multiplicative.toAdd.injective (by simpa using hb)
    · rcases hzmod2 (Multiplicative.toAdd c) with hc | hc
      · right; exact Multiplicative.toAdd.injective (by simpa using hc)
      · rw [hb, hc] at hadd
        exact absurd hadd (by decide)
  intro x
  rcases hzmod2 (Multiplicative.toAdd x) with hx | hx
  · exact ⟨[], by simp, Multiplicative.toAdd.injective (by simpa using hx.symm)⟩
  · refine ⟨[Multiplicative.ofAdd (1 : ZMod 2)],
      fun a ha ↦ by rwa [List.mem_singleton.mp ha], ?_⟩
    rw [List.prod_singleton]
    exact Multiplicative.toAdd.injective (by simpa using hx.symm)

/-- The cyclic group of order $2$ written multiplicatively is not atomic, separating atom
generation from bounded atomicity. -/
theorem not_isAtomic_multiplicative_zmod_two : ¬ IsAtomic (Multiplicative (ZMod 2)) := by
  intro h
  have hunit := h.hasNoNontrivialUnit
  rw [hasNoNontrivialUnit_iff] at hunit
  have hmul : Multiplicative.ofAdd (1 : ZMod 2) * Multiplicative.ofAdd (1 : ZMod 2) = 1 := by
    apply Multiplicative.toAdd.injective
    decide
  have h1 := (hunit _ _ hmul).1
  exact absurd (congrArg Multiplicative.toAdd h1) (by decide)

/-- The numerical submonoid $\{e^n \mid n \neq 1\}$ is not an lcm-monoid. -/
theorem not_isLcmMonoid_numSemigroup : ¬ IsLcmMonoid numSemigroup :=
  fun h ↦ not_hasRightLcm_numSemigroup_two_three (h.hasRightLcm _ _)

/-- The group `Multiplicative ℤ` is not an lcm-monoid because it has nontrivial units. -/
theorem not_isLcmMonoid_multiplicative_int : ¬ IsLcmMonoid (Multiplicative ℤ) :=
  fun h ↦ not_hasNoNontrivialUnit_multiplicative_int h.hasNoNontrivialUnit

end Witnesses

end Monoid
