/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Data.ZMod.Defs
public import Mathlib.GroupTheory.MonoidLocalization.Away
public import Mathlib.GroupTheory.MonoidLocalization.GrothendieckGroup

import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Cofinal Elements and Algebraic Mapping Telescope Group Completion

This module develops additive and multiplicative cofinal elements in monoids, finite generator-sum
complement stabilization and cofinality of finite generating sums in commutative monoids, the
McDuff–Segal / Ramras algebraic mapping telescope isomorphism
`AddLocalization.Away m ≃+ Algebra.GrothendieckAddGroup P` on Mathlib's `AddLocalization.Away`, and
the product Grothendieck completion `Algebra.GrothendieckAddGroup (ℕ × A) ≃+ ℤ × A` (including its
specialization to `ℕ × ZMod 2`). All results are proved unconditionally under standard Lean axioms.

## Main definitions

* `PaperLib.AddCommMonoid.IsCofinalElement`, `PaperLib.Monoid.IsCofinalElement`: additive and
  multiplicative cofinality predicates on monoids.
* `PaperLib.AddCommMonoid.complementCoeff`, `PaperLib.AddCommMonoid.finGeneratorSum`,
  `PaperLib.AddCommMonoid.finLinearComb`, `PaperLib.AddCommMonoid.finComplementCoeff`:
  complementary coefficients, finite generator sums, and finite $\mathbb{N}$-linear combinations.
* `PaperLib.AddCommMonoid.IsCofinalElement.grothendieckAwayMap`,
  `PaperLib.AddCommMonoid.IsCofinalElement.awayAddEquivGrothendieck`: localization map and canonical
  additive group isomorphism `AddLocalization.Away m ≃+ Algebra.GrothendieckAddGroup P`.
* `PaperLib.Algebra.GrothendieckAddGroup.natProdCastHom`,
  `PaperLib.Algebra.GrothendieckAddGroup.natProdLocalizationMap`,
  `PaperLib.Algebra.GrothendieckAddGroup.natProdAddEquiv`,
  `PaperLib.Algebra.GrothendieckAddGroup.natProdZModTwoAddEquiv`: product Grothendieck group
  completion $\mathrm{Gr}(\mathbb{N} \times A) \simeq_+ \mathbb{Z} \times A$, specialized to
  $\mathbb{N} \times (\mathbb{Z}/2\mathbb{Z})$.

## Main results

* `PaperLib.AddCommMonoid.IsCofinalElement.map_of_surjective`,
  `PaperLib.AddEquiv.isCofinalElement_iff`, `PaperLib.Monoid.IsCofinalElement.map_of_surjective`,
  `PaperLib.MulEquiv.isCofinalElement_iff`, `PaperLib.Monoid.isCofinalElement_ofAdd_iff`,
  `PaperLib.AddCommMonoid.isCofinalElement_ofMul_iff`: functoriality, equivalence invariance,
  additive–multiplicative duality, and positive/negative witnesses on $\mathbb{N}$ and
  `Multiplicative ℕ`.
* `PaperLib.AddCommMonoid.linearComb_add_complementCoeff_eq_nsmul_sum`,
  `PaperLib.AddCommMonoid.finLinearComb_add_complement_eq_nsmul_finGeneratorSum`,
  `PaperLib.AddCommMonoid.isCofinalElement_sum_of_closure_eq_top`,
  `PaperLib.AddCommMonoid.isCofinalElement_sum_mem_of_closure_eq_top`: finite generator-sum
  stabilization and cofinality of finite generating sums.
* `PaperLib.AddCommMonoid.isCofinalElement_one_zero_prod`,
  `PaperLib.AddCommMonoid.not_isCofinalElement_zero_prod`,
  `PaperLib.AddCommMonoid.isCofinalElement_one_zero_zmod_two`: cofinality of $(1, 0)$ and
  non-cofinality of $(0, a)$ in $\mathbb{N} \times A$, specialized to $\mathbb{N} \times ZMod 2$.

## References

* [S. Lang, *Algebra*][serge_lang_algebra] (2002), 3rd ed., Graduate Texts in Mathematics,
  Springer New York, NY, Chapter I, Sections 1–4, doi:10.1007/978-1-4613-0041-0,
  ISBN 978-0-387-95385-4.
* [C. A. Weibel, *The K-book: an introduction to algebraic K-theory*][Weibel2013] (2013), Graduate
  Studies in Mathematics 145, American Mathematical Society, Chapter II, Section 1,
  ISBN 978-0-8218-9132-2.

## Tags

cofinal element, monoid localization, Grothendieck group, mapping telescope
-/

public section

namespace PaperLib

section CofinalElements

namespace AddCommMonoid

/-- An element $m$ of an additive commutative monoid $P$ is additively cofinal if the submonoid
$\mathbb{N} \cdot m$ (`AddSubmonoid.multiples m`) is cofinal in $P$, i.e., for every $x \in P$
there exist $y \in P$ and $n \in \mathbb{N}$ such that $x + y = n \cdot m$. -/
def IsCofinalElement {P : Type*} [AddCommMonoid P] (m : P) : Prop :=
  ∀ x : P, ∃ y : P, ∃ n : ℕ, x + y = n • m

/-- Unfolding characterization of `PaperLib.AddCommMonoid.IsCofinalElement m`. -/
@[grind =]
theorem isCofinalElement_iff {P : Type*} [AddCommMonoid P] (m : P) :
    IsCofinalElement m ↔ ∀ x : P, ∃ y : P, ∃ n : ℕ, x + y = n • m :=
  Iff.rfl

/-- Extracts a complementary summand `y` and multiple `n` witnessing `x + y = n • m` for any
element `x` when `m` is additively cofinal. -/
theorem IsCofinalElement.exists_add_eq_nsmul {P : Type*} [AddCommMonoid P] {m : P}
    (hm : IsCofinalElement m) (x : P) : ∃ y : P, ∃ n : ℕ, x + y = n • m :=
  hm x

/-- Every element of a subsingleton additive commutative monoid is additively cofinal. -/
@[simp]
theorem isCofinalElement_of_subsingleton {P : Type*} [AddCommMonoid P] [Subsingleton P]
    (m : P) : IsCofinalElement m :=
  fun _ ↦ ⟨0, 0, Subsingleton.elim _ _⟩

/-- Every element of an additive commutative group is additively cofinal. -/
theorem isCofinalElement_of_addCommGroup {G : Type*} [AddCommGroup G] (m : G) :
    IsCofinalElement m :=
  fun x ↦ ⟨-x, 0, by simp⟩

/-- Adding an element on the right preserves additive cofinality in an additive commutative
monoid. -/
theorem IsCofinalElement.add_right {P : Type*} [AddCommMonoid P] {m : P}
    (hm : IsCofinalElement m) (a : P) : IsCofinalElement (m + a) := by
  intro x
  obtain ⟨y, n, hxy⟩ := hm x
  exact ⟨y + n • a, n, by rw [← add_assoc, hxy, nsmul_add]⟩

/-- Adding an element on the left preserves additive cofinality in an additive commutative
monoid. -/
theorem IsCofinalElement.add_left {P : Type*} [AddCommMonoid P] {m : P}
    (hm : IsCofinalElement m) (a : P) : IsCofinalElement (a + m) := by
  rw [add_comm]
  exact hm.add_right a

/-- Any positive natural-number multiple of an additively cofinal element is additively cofinal. -/
theorem IsCofinalElement.nsmul {P : Type*} [AddCommMonoid P] {m : P}
    (hm : IsCofinalElement m) {k : ℕ} (hk : 0 < k) : IsCofinalElement (k • m) := by
  intro x
  obtain ⟨y, n, hxy⟩ := hm x
  have hle : n ≤ n * k := Nat.le_mul_of_pos_right n hk
  refine ⟨y + (n * k - n) • m, n, ?_⟩
  rw [← add_assoc, hxy, ← add_nsmul, Nat.add_sub_of_le hle, mul_nsmul']

/-- If `k • m` is additively cofinal in `P`, then `m` is also additively cofinal. -/
theorem IsCofinalElement.of_nsmul {P : Type*} [AddCommMonoid P] {m : P} {k : ℕ}
    (hm : IsCofinalElement (k • m)) : IsCofinalElement m := by
  intro x
  obtain ⟨y, n, hxy⟩ := hm x
  exact ⟨y, n * k, by rw [hxy, mul_nsmul']⟩

/-- For any `k > 0`, `k • m` is additively cofinal if and only if `m` is additively cofinal. -/
theorem isCofinalElement_nsmul_iff {P : Type*} [AddCommMonoid P] {m : P} {k : ℕ}
    (hk : 0 < k) : IsCofinalElement (k • m) ↔ IsCofinalElement m :=
  ⟨IsCofinalElement.of_nsmul, fun hm ↦ hm.nsmul hk⟩

/-- Surjective additive monoid homomorphisms preserve additively cofinal elements. -/
theorem IsCofinalElement.map_of_surjective {P Q : Type*} [AddCommMonoid P] [AddCommMonoid Q]
    {m : P} (hm : IsCofinalElement m) (f : P →+ Q) (hf : Function.Surjective f) :
    IsCofinalElement (f m) := by
  intro q
  obtain ⟨x, rfl⟩ := hf q
  obtain ⟨y, n, hxy⟩ := hm x
  exact ⟨f y, n, by rw [← map_add, hxy, map_nsmul]⟩

/-- In the additive monoid $\mathbb{N}$, $1 \in \mathbb{N}$ is additively cofinal. -/
theorem isCofinalElement_one_nat : IsCofinalElement (1 : ℕ) :=
  fun x ↦ ⟨0, x, by simp⟩

/-- Negative witness: in $\mathbb{N}$, $0$ is not additively cofinal. -/
theorem not_isCofinalElement_zero_nat : ¬ IsCofinalElement (0 : ℕ) := by
  intro h
  rcases h 1 with ⟨y, n, hy⟩
  simp at hy

end AddCommMonoid

namespace AddEquiv

/-- Additive monoid equivalences preserve and reflect `PaperLib.AddCommMonoid.IsCofinalElement`. -/
theorem isCofinalElement_iff {P Q : Type*} [AddCommMonoid P] [AddCommMonoid Q]
    (e : P ≃+ Q) (m : P) :
    AddCommMonoid.IsCofinalElement (e m) ↔ AddCommMonoid.IsCofinalElement m :=
  ⟨fun hm ↦ by simpa using hm.map_of_surjective e.symm.toAddMonoidHom e.symm.surjective,
    fun hm ↦ hm.map_of_surjective e.toAddMonoidHom e.surjective⟩

end AddEquiv

namespace Monoid

/-- An element $m$ of a multiplicative monoid $M$ is multiplicatively cofinal if for every
$x \in M$ there exist $y \in M$ and $n \in \mathbb{N}$ such that $x \cdot y = m^n$. -/
def IsCofinalElement {M : Type*} [Monoid M] (m : M) : Prop :=
  ∀ x : M, ∃ y : M, ∃ n : ℕ, x * y = m ^ n

/-- Unfolding characterization of `PaperLib.Monoid.IsCofinalElement m`. -/
@[grind =]
theorem isCofinalElement_iff {M : Type*} [Monoid M] (m : M) :
    IsCofinalElement m ↔ ∀ x : M, ∃ y : M, ∃ n : ℕ, x * y = m ^ n :=
  Iff.rfl

/-- Extracts a complementary factor `y` and exponent `n` witnessing `x * y = m ^ n` when `m` is
multiplicatively cofinal. -/
theorem IsCofinalElement.exists_mul_eq_pow {M : Type*} [Monoid M] {m : M}
    (hm : IsCofinalElement m) (x : M) : ∃ y : M, ∃ n : ℕ, x * y = m ^ n :=
  hm x

/-- Every element of a subsingleton monoid is multiplicatively cofinal. -/
@[simp]
theorem isCofinalElement_of_subsingleton {M : Type*} [Monoid M] [Subsingleton M]
    (m : M) : IsCofinalElement m :=
  fun _ ↦ ⟨1, 0, Subsingleton.elim _ _⟩

/-- Every element of a group is multiplicatively cofinal. -/
theorem isCofinalElement_of_group {G : Type*} [Group G] (m : G) : IsCofinalElement m :=
  fun x ↦ ⟨x⁻¹, 0, by simp⟩

/-- Right multiplication by a commuting element preserves multiplicative cofinality. -/
theorem IsCofinalElement.mul_right_of_commute {M : Type*} [Monoid M] {m a : M}
    (hm : IsCofinalElement m) (hcomm : Commute m a) : IsCofinalElement (m * a) := by
  intro x
  obtain ⟨y, n, hxy⟩ := hm x
  exact ⟨y * a ^ n, n, by rw [← mul_assoc, hxy, hcomm.mul_pow]⟩

/-- Left multiplication by a commuting element preserves multiplicative cofinality. -/
theorem IsCofinalElement.mul_left_of_commute {M : Type*} [Monoid M] {m a : M}
    (hm : IsCofinalElement m) (hcomm : Commute m a) : IsCofinalElement (a * m) := by
  rw [← hcomm.eq]
  exact hm.mul_right_of_commute hcomm

/-- Any positive natural-number power of a multiplicatively cofinal element is multiplicatively
cofinal. -/
theorem IsCofinalElement.pow {M : Type*} [Monoid M] {m : M}
    (hm : IsCofinalElement m) {k : ℕ} (hk : 0 < k) : IsCofinalElement (m ^ k) := by
  intro x
  obtain ⟨y, n, hxy⟩ := hm x
  have hle : n ≤ n * k := Nat.le_mul_of_pos_right n hk
  refine ⟨y * m ^ (n * k - n), n, ?_⟩
  rw [← mul_assoc, hxy, ← pow_add, Nat.add_sub_of_le hle, mul_comm n k, pow_mul]

/-- If `m ^ k` is multiplicatively cofinal in `M`, then `m` is also multiplicatively cofinal. -/
theorem IsCofinalElement.of_pow {M : Type*} [Monoid M] {m : M} {k : ℕ}
    (hm : IsCofinalElement (m ^ k)) : IsCofinalElement m := by
  intro x
  obtain ⟨y, n, hxy⟩ := hm x
  exact ⟨y, k * n, by rw [hxy, pow_mul]⟩

/-- For any `k > 0`, `m ^ k` is multiplicatively cofinal if and only if `m` is multiplicatively
cofinal. -/
theorem isCofinalElement_pow_iff {M : Type*} [Monoid M] {m : M} {k : ℕ}
    (hk : 0 < k) : IsCofinalElement (m ^ k) ↔ IsCofinalElement m :=
  ⟨IsCofinalElement.of_pow, fun hm ↦ hm.pow hk⟩

/-- Surjective monoid homomorphisms preserve multiplicatively cofinal elements. -/
theorem IsCofinalElement.map_of_surjective {M N : Type*} [Monoid M] [Monoid N]
    {m : M} (hm : IsCofinalElement m) (f : M →* N) (hf : Function.Surjective f) :
    IsCofinalElement (f m) := by
  intro q
  obtain ⟨x, rfl⟩ := hf q
  obtain ⟨y, n, hxy⟩ := hm x
  exact ⟨f y, n, by rw [← map_mul, hxy, map_pow]⟩

/-- Under `Multiplicative.ofAdd`, multiplicative cofinality on `Multiplicative P` is equivalent to
additive cofinality on an additive commutative monoid $P$. -/
theorem isCofinalElement_ofAdd_iff {P : Type*} [AddCommMonoid P] (m : P) :
    IsCofinalElement (Multiplicative.ofAdd m) ↔ AddCommMonoid.IsCofinalElement m := by
  constructor
  · intro hm x
    obtain ⟨y, n, hxy⟩ := hm (Multiplicative.ofAdd x)
    refine ⟨Multiplicative.toAdd y, n, ?_⟩
    have h := congr_arg Multiplicative.toAdd hxy
    rwa [toAdd_mul, toAdd_ofAdd, ← ofAdd_nsmul, toAdd_ofAdd] at h
  · intro hm x
    obtain ⟨y, n, hxy⟩ := hm (Multiplicative.toAdd x)
    exact ⟨Multiplicative.ofAdd y, n, by rw [← ofAdd_nsmul, ← hxy, ofAdd_add, ofAdd_toAdd]⟩

/-- Positive witness for `PaperLib.Monoid.IsCofinalElement` on `Multiplicative ℕ`:
`Multiplicative.ofAdd 1` is multiplicatively cofinal. -/
theorem isCofinalElement_ofAdd_one_nat :
    IsCofinalElement (Multiplicative.ofAdd (1 : ℕ)) :=
  (isCofinalElement_ofAdd_iff (1 : ℕ)).mpr AddCommMonoid.isCofinalElement_one_nat

/-- Negative witness for `PaperLib.Monoid.IsCofinalElement`: the multiplicative identity $1$ in
`Multiplicative ℕ` is not multiplicatively cofinal. -/
theorem not_isCofinalElement_one_multiplicative_nat :
    ¬ IsCofinalElement (1 : Multiplicative ℕ) := by
  rw [← ofAdd_zero, isCofinalElement_ofAdd_iff]
  exact AddCommMonoid.not_isCofinalElement_zero_nat

end Monoid

namespace MulEquiv

/-- Multiplicative equivalences preserve and reflect `PaperLib.Monoid.IsCofinalElement`. -/
theorem isCofinalElement_iff {M N : Type*} [Monoid M] [Monoid N]
    (e : M ≃* N) (m : M) :
    Monoid.IsCofinalElement (e m) ↔ Monoid.IsCofinalElement m :=
  ⟨fun hm ↦ by simpa using hm.map_of_surjective e.symm.toMonoidHom e.symm.surjective,
    fun hm ↦ hm.map_of_surjective e.toMonoidHom e.surjective⟩

end MulEquiv

namespace AddCommMonoid

/-- Under `Additive.ofMul`, additive cofinality on `Additive M` is equivalent to multiplicative
cofinality on a commutative monoid $M$. -/
theorem isCofinalElement_ofMul_iff {M : Type*} [CommMonoid M] (m : M) :
    IsCofinalElement (Additive.ofMul m) ↔ Monoid.IsCofinalElement m := by
  constructor
  · intro hm x
    obtain ⟨y, n, hxy⟩ := hm (Additive.ofMul x)
    refine ⟨Additive.toMul y, n, ?_⟩
    have h := congr_arg Additive.toMul hxy
    rwa [toMul_add, toMul_ofMul, ← ofMul_pow, toMul_ofMul] at h
  · intro hm x
    obtain ⟨y, n, hxy⟩ := hm (Additive.toMul x)
    exact ⟨Additive.ofMul y, n, by rw [← ofMul_pow, ← hxy, ofMul_mul, ofMul_toMul]⟩

end AddCommMonoid

end CofinalElements

namespace AddCommMonoid

section FiniteGeneratorStabilization

/-- For a finite index type $\iota$ and a natural-number coefficient family
$c : \iota \to \mathbb{N}$, the complementary coefficient at $i \in \iota$ is
$\bigl(\sum_{j \in \iota} c_j\bigr) - c_i$. -/
def complementCoeff {ι : Type*} [Fintype ι] (c : ι → ℕ) (i : ι) : ℕ :=
  (∑ j : ι, c j) - c i

/-- Evaluation of `PaperLib.AddCommMonoid.complementCoeff c` at an index `i : ι`. -/
@[grind =]
theorem complementCoeff_apply {ι : Type*} [Fintype ι] (c : ι → ℕ) (i : ι) :
    complementCoeff c i = (∑ j : ι, c j) - c i := by
  rfl

/-- The complementary coefficients of the zero family vanish identically. -/
@[simp]
theorem complementCoeff_zero {ι : Type*} [Fintype ι] (i : ι) :
    complementCoeff (0 : ι → ℕ) i = 0 := by
  simp [complementCoeff_apply]

/-- Each complementary coefficient is bounded above by the total coefficient sum. -/
theorem complementCoeff_le_sum {ι : Type*} [Fintype ι] (c : ι → ℕ) (i : ι) :
    complementCoeff c i ≤ ∑ j : ι, c j :=
  Nat.sub_le _ _

/-- On a unique index type, every complementary coefficient is `0`. -/
@[simp]
theorem complementCoeff_unique {ι : Type*} [Fintype ι] [Unique ι] (c : ι → ℕ) (i : ι) :
    complementCoeff c i = 0 := by
  rw [complementCoeff_apply, Fintype.sum_unique, Unique.eq_default i, Nat.sub_self]

/-- The complementary coefficient of `Pi.single i k` at `i` is `0`. -/
@[simp]
theorem complementCoeff_single_same {ι : Type*} [Fintype ι] [DecidableEq ι] (i : ι) (k : ℕ) :
    complementCoeff (Pi.single i k) i = 0 := by
  rw [complementCoeff_apply, Finset.sum_eq_single i
    (fun j _ hj ↦ Pi.single_eq_of_ne (M := fun _ ↦ ℕ) hj k)
    (fun hi ↦ absurd (Finset.mem_univ i) hi), Pi.single_eq_same, Nat.sub_self]

/-- For `j ≠ i`, the complementary coefficient of `Pi.single j k` at `i` equals `k`. -/
theorem complementCoeff_single_of_ne {ι : Type*} [Fintype ι] [DecidableEq ι] {i j : ι}
    (hji : j ≠ i) (k : ℕ) :
    complementCoeff (Pi.single j k) i = k := by
  rw [complementCoeff_apply, Finset.sum_eq_single j
    (fun m _ hm ↦ Pi.single_eq_of_ne (M := fun _ ↦ ℕ) hm k)
    (fun hj ↦ absurd (Finset.mem_univ j) hj), Pi.single_eq_same,
    Pi.single_eq_of_ne (M := fun _ ↦ ℕ) hji.symm k, Nat.sub_zero]

/-- Unconditional non-clamping identity: $c_i + c_i^{\mathrm{comp}} = \sum_{j \in \iota} c_j$. -/
theorem add_complementCoeff {ι : Type*} [Fintype ι] (c : ι → ℕ) (i : ι) :
    c i + complementCoeff c i = ∑ j : ι, c j :=
  Nat.add_sub_of_le (Finset.single_le_sum (fun j _ ↦ Nat.zero_le (c j)) (Finset.mem_univ i))

/-- Complementary coefficients are additive in the coefficient family. -/
theorem complementCoeff_add {ι : Type*} [Fintype ι] (c₁ c₂ : ι → ℕ) (i : ι) :
    complementCoeff (c₁ + c₂) i = complementCoeff c₁ i + complementCoeff c₂ i := by
  have h1 : c₁ i ≤ ∑ j : ι, c₁ j :=
    Finset.single_le_sum (fun j _ ↦ Nat.zero_le (c₁ j)) (Finset.mem_univ i)
  have h2 : c₂ i ≤ ∑ j : ι, c₂ j :=
    Finset.single_le_sum (fun j _ ↦ Nat.zero_le (c₂ j)) (Finset.mem_univ i)
  simp only [complementCoeff_apply, Pi.add_apply, Finset.sum_add_distrib]
  omega

/-- Complementary coefficients commute with scalar multiplication by natural numbers. -/
theorem complementCoeff_smul {ι : Type*} [Fintype ι] (k : ℕ) (c : ι → ℕ) (i : ι) :
    complementCoeff (k • c) i = k * complementCoeff c i := by
  have hmul : ∑ j : ι, k * c j = k * ∑ j : ι, c j := by
    have hnsmul : ∑ j : ι, k • c j = k • ∑ j : ι, c j :=
      (map_sum (nsmulAddMonoidHom k : ℕ →+ ℕ) c Finset.univ).symm
    simpa only [smul_eq_mul] using hnsmul
  simp only [complementCoeff_apply, Pi.smul_apply, smul_eq_mul, hmul, Nat.mul_sub]

/-- Finite generator-sum stabilization identity over any finite index type $\iota$: adding the
`PaperLib.AddCommMonoid.complementCoeff` linear combination to $\sum_i c_i \cdot g_i$ yields
$\bigl(\sum_j c_j\bigr) \cdot \sum_i g_i$. -/
theorem linearComb_add_complementCoeff_eq_nsmul_sum {ι P : Type*} [Fintype ι] [AddCommMonoid P]
    (g : ι → P) (c : ι → ℕ) :
    (∑ i : ι, c i • g i) + (∑ i : ι, complementCoeff c i • g i) =
      (∑ j : ι, c j) • (∑ i : ι, g i) := by
  rw [← Finset.sum_add_distrib, ← Finset.sum_nsmul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← add_nsmul, add_complementCoeff]

/-- Generator sum $\Phi_r(g) = \sum_{i=0}^{r-1} g_i \in P$ of a finite family
$g : \mathrm{Fin}\, r \to P$ in an additive commutative monoid $P$. -/
def finGeneratorSum {P : Type*} [AddCommMonoid P] {r : ℕ} (g : Fin r → P) : P :=
  ∑ i : Fin r, g i

/-- Evaluation of `PaperLib.AddCommMonoid.finGeneratorSum` on a tuple `g : Fin r → P`. -/
@[grind =]
theorem finGeneratorSum_apply {P : Type*} [AddCommMonoid P] {r : ℕ} (g : Fin r → P) :
    finGeneratorSum g = ∑ i : Fin r, g i := by
  rfl

/-- The generator sum of the zero family vanishes. -/
@[simp]
theorem finGeneratorSum_zero {P : Type*} [AddCommMonoid P] (r : ℕ) :
    finGeneratorSum (0 : Fin r → P) = 0 := by
  simp [finGeneratorSum_apply]

/-- `PaperLib.AddCommMonoid.finGeneratorSum` is additive in the generator tuple. -/
theorem finGeneratorSum_add {P : Type*} [AddCommMonoid P] {r : ℕ} (g₁ g₂ : Fin r → P) :
    finGeneratorSum (g₁ + g₂) = finGeneratorSum g₁ + finGeneratorSum g₂ := by
  simp [finGeneratorSum_apply, Finset.sum_add_distrib]

/-- `PaperLib.AddCommMonoid.finGeneratorSum` commutes with `ℕ`-scalar multiplication. -/
theorem finGeneratorSum_nsmul {P : Type*} [AddCommMonoid P] {r : ℕ} (k : ℕ) (g : Fin r → P) :
    finGeneratorSum (k • g) = k • finGeneratorSum g := by
  simp only [finGeneratorSum_apply, Pi.smul_apply]
  exact (map_sum (nsmulAddMonoidHom k : P →+ P) g Finset.univ).symm

/-- The empty generator sum over `Fin 0` is `0`. -/
@[simp]
theorem finGeneratorSum_fin_zero {P : Type*} [AddCommMonoid P] (g : Fin 0 → P) :
    finGeneratorSum g = 0 := by
  simp [finGeneratorSum_apply]

/-- The singleton generator sum over `Fin 1` is `g 0`. -/
@[simp]
theorem finGeneratorSum_fin_one {P : Type*} [AddCommMonoid P] (g : Fin 1 → P) :
    finGeneratorSum g = g 0 := by
  simp [finGeneratorSum_apply]

/-- Additive monoid homomorphisms commute with `PaperLib.AddCommMonoid.finGeneratorSum`. -/
theorem map_finGeneratorSum {P Q : Type*} [AddCommMonoid P] [AddCommMonoid Q]
    (f : P →+ Q) {r : ℕ} (g : Fin r → P) :
    f (finGeneratorSum g) = finGeneratorSum (f ∘ g) := by
  simp [finGeneratorSum_apply, map_sum, Function.comp_def]

/-- The $\mathbb{N}$-linear combination $L_g(c) = \sum_{i=0}^{r-1} c_i \cdot g_i \in P$ of
$g : \mathrm{Fin}\, r \to P$ with coefficients $c : \mathrm{Fin}\, r \to \mathbb{N}$. -/
def finLinearComb {P : Type*} [AddCommMonoid P] {r : ℕ} (g : Fin r → P) (c : Fin r → ℕ) : P :=
  ∑ i : Fin r, c i • g i

/-- Evaluation of `PaperLib.AddCommMonoid.finLinearComb g` on coefficients `c : Fin r → ℕ`. -/
@[grind =]
theorem finLinearComb_apply {P : Type*} [AddCommMonoid P] {r : ℕ} (g : Fin r → P)
    (c : Fin r → ℕ) :
    finLinearComb g c = ∑ i : Fin r, c i • g i := by
  rfl

/-- Evaluating `PaperLib.AddCommMonoid.finLinearComb` on the zero generator family gives `0`. -/
@[simp]
theorem finLinearComb_zero_left {P : Type*} [AddCommMonoid P] {r : ℕ} (c : Fin r → ℕ) :
    finLinearComb (0 : Fin r → P) c = 0 := by
  simp [finLinearComb_apply]

/-- Evaluating `PaperLib.AddCommMonoid.finLinearComb` at zero coefficients gives `0`. -/
@[simp]
theorem finLinearComb_zero_right {P : Type*} [AddCommMonoid P] {r : ℕ} (g : Fin r → P) :
    finLinearComb g 0 = 0 := by
  simp [finLinearComb_apply]

/-- `PaperLib.AddCommMonoid.finLinearComb` is additive in the coefficient tuple. -/
theorem finLinearComb_add_right {P : Type*} [AddCommMonoid P] {r : ℕ}
    (g : Fin r → P) (c₁ c₂ : Fin r → ℕ) :
    finLinearComb g (c₁ + c₂) = finLinearComb g c₁ + finLinearComb g c₂ := by
  simp [finLinearComb_apply, add_nsmul, Finset.sum_add_distrib]

/-- `PaperLib.AddCommMonoid.finLinearComb` is additive in the generator tuple. -/
theorem finLinearComb_add_left {P : Type*} [AddCommMonoid P] {r : ℕ}
    (g₁ g₂ : Fin r → P) (c : Fin r → ℕ) :
    finLinearComb (g₁ + g₂) c = finLinearComb g₁ c + finLinearComb g₂ c := by
  simp [finLinearComb_apply, nsmul_add, Finset.sum_add_distrib]

/-- `PaperLib.AddCommMonoid.finLinearComb` is homogeneous in the coefficient tuple. -/
theorem finLinearComb_smul_right {P : Type*} [AddCommMonoid P] {r : ℕ}
    (g : Fin r → P) (k : ℕ) (c : Fin r → ℕ) :
    finLinearComb g (k • c) = k • finLinearComb g c := by
  simp only [finLinearComb_apply, Pi.smul_apply, smul_eq_mul, mul_nsmul']
  exact (map_sum (nsmulAddMonoidHom k : P →+ P) (fun i ↦ c i • g i) Finset.univ).symm

/-- Evaluating `PaperLib.AddCommMonoid.finLinearComb` on a basis coefficient vector
`Pi.single i k` yields `k • g i`. -/
@[simp]
theorem finLinearComb_single {P : Type*} [AddCommMonoid P] {r : ℕ}
    (g : Fin r → P) (i : Fin r) (k : ℕ) :
    finLinearComb g (Pi.single i k) = k • g i := by
  rw [finLinearComb_apply, Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    simp [Pi.single_eq_of_ne hji]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

/-- Evaluating `PaperLib.AddCommMonoid.finLinearComb` with all coefficients equal to `1` yields
`PaperLib.AddCommMonoid.finGeneratorSum`. -/
theorem finLinearComb_ones {P : Type*} [AddCommMonoid P] {r : ℕ} (g : Fin r → P) :
    finLinearComb g (fun _ ↦ 1) = finGeneratorSum g := by
  simp only [finLinearComb_apply, one_nsmul, finGeneratorSum_apply]

/-- Additive monoid homomorphisms commute with `PaperLib.AddCommMonoid.finLinearComb`. -/
theorem map_finLinearComb {P Q : Type*} [AddCommMonoid P] [AddCommMonoid Q]
    (f : P →+ Q) {r : ℕ} (g : Fin r → P) (c : Fin r → ℕ) :
    f (finLinearComb g c) = finLinearComb (f ∘ g) c := by
  simp [finLinearComb_apply, map_sum, map_nsmul, Function.comp_def]

/-- The complementary coefficient tuple $i \mapsto \bigl(\sum_{j=0}^{r-1} c_j\bigr) - c_i$ on
`Fin r`. -/
def finComplementCoeff {r : ℕ} (c : Fin r → ℕ) (i : Fin r) : ℕ :=
  complementCoeff c i

/-- Evaluation of `PaperLib.AddCommMonoid.finComplementCoeff c` at an index `i : Fin r`. -/
@[grind =]
theorem finComplementCoeff_apply {r : ℕ} (c : Fin r → ℕ) (i : Fin r) :
    finComplementCoeff c i = (∑ j : Fin r, c j) - c i := by
  rfl

/-- On `Fin r`, `PaperLib.AddCommMonoid.finComplementCoeff` coincides with
`PaperLib.AddCommMonoid.complementCoeff`. -/
theorem finComplementCoeff_eq_complementCoeff {r : ℕ} (c : Fin r → ℕ) :
    finComplementCoeff c = complementCoeff c := by
  rfl

/-- Adding a `Fin r` coefficient to its complementary coefficient yields the total sum. -/
theorem add_finComplementCoeff {r : ℕ} (c : Fin r → ℕ) (i : Fin r) :
    c i + finComplementCoeff c i = ∑ j : Fin r, c j :=
  add_complementCoeff c i

/-- The complementary coefficients of the zero tuple on `Fin r` vanish identically. -/
@[simp]
theorem finComplementCoeff_zero {r : ℕ} (i : Fin r) :
    finComplementCoeff (0 : Fin r → ℕ) i = 0 :=
  complementCoeff_zero i

/-- `PaperLib.AddCommMonoid.finComplementCoeff` is additive in the coefficient tuple. -/
theorem finComplementCoeff_add {r : ℕ} (c₁ c₂ : Fin r → ℕ) (i : Fin r) :
    finComplementCoeff (c₁ + c₂) i = finComplementCoeff c₁ i + finComplementCoeff c₂ i :=
  complementCoeff_add c₁ c₂ i

/-- `PaperLib.AddCommMonoid.finComplementCoeff` commutes with natural-number scaling. -/
theorem finComplementCoeff_smul {r : ℕ} (k : ℕ) (c : Fin r → ℕ) (i : Fin r) :
    finComplementCoeff (k • c) i = k * finComplementCoeff c i :=
  complementCoeff_smul k c i

/-- Stabilization identity on `Fin r`:
$L_g(c) + L_g(c^{\mathrm{comp}}) = \bigl(\sum_{j=0}^{r-1} c_j\bigr) \cdot \Phi_r(g)$. -/
theorem finLinearComb_add_complement_eq_nsmul_finGeneratorSum
    {P : Type*} [AddCommMonoid P] {r : ℕ} (g : Fin r → P) (c : Fin r → ℕ) :
    finLinearComb g c + finLinearComb g (finComplementCoeff c) =
      (∑ j : Fin r, c j) • finGeneratorSum g :=
  linearComb_add_complementCoeff_eq_nsmul_sum g c

/-- If a finite family $g : \iota \to P$ generates an additive commutative monoid $P$ as an
additive submonoid, then $\sum_{i \in \iota} g_i$ is additively cofinal in $P$. -/
theorem isCofinalElement_sum_of_closure_eq_top {ι P : Type*} [Fintype ι] [AddCommMonoid P]
    (g : ι → P) (hg : AddSubmonoid.closure (Set.range g) = ⊤) :
    IsCofinalElement (∑ i : ι, g i) := by
  classical
  intro x
  have hx : x ∈ AddSubmonoid.closure (Set.range g) := hg ▸ AddSubmonoid.mem_top x
  refine AddSubmonoid.closure_induction ?_ ?_ ?_ hx
  · rintro _ ⟨i₀, rfl⟩
    exact ⟨∑ i ∈ Finset.univ.erase i₀, g i, 1,
      by rw [one_nsmul, Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]⟩
  · exact ⟨0, 0, by simp⟩
  · rintro a b - - ⟨y₁, n₁, h₁⟩ ⟨y₂, n₂, h₂⟩
    refine ⟨y₁ + y₂, n₁ + n₂, ?_⟩
    calc
      (a + b) + (y₁ + y₂) = (a + y₁) + (b + y₂) := add_add_add_comm a b y₁ y₂
      _ = n₁ • (∑ i : ι, g i) + n₂ • (∑ i : ι, g i) := by rw [h₁, h₂]
      _ = (n₁ + n₂) • (∑ i : ι, g i) := (add_nsmul _ n₁ n₂).symm

/-- If $g : \mathrm{Fin}\, r \to P$ generates $P$ as an additive submonoid, then
`PaperLib.AddCommMonoid.finGeneratorSum g` is additively cofinal in $P$. -/
theorem isCofinalElement_finGeneratorSum_of_closure_eq_top {P : Type*} [AddCommMonoid P]
    {r : ℕ} (g : Fin r → P) (hg : AddSubmonoid.closure (Set.range g) = ⊤) :
    IsCofinalElement (finGeneratorSum g) :=
  isCofinalElement_sum_of_closure_eq_top g hg

/-- If a finite subset $S \subseteq P$ generates an additive commutative monoid $P$ as an additive
submonoid, then $\sum_{s \in S} s$ is additively cofinal in $P$. -/
theorem isCofinalElement_sum_mem_of_closure_eq_top {P : Type*} [AddCommMonoid P]
    (S : Finset P) (hS : AddSubmonoid.closure (S : Set P) = ⊤) :
    IsCofinalElement (∑ s ∈ S, s) := by
  have hrange : Set.range (fun s : S ↦ (s : P)) = (S : Set P) := by
    ext x
    simp
  have hc := isCofinalElement_sum_of_closure_eq_top (fun s : S ↦ (s : P)) (hrange.symm ▸ hS)
  rwa [Finset.sum_coe_sort S (fun s ↦ s)] at hc

end FiniteGeneratorStabilization

section TelescopeCompletion

variable {P : Type*} [AddCommMonoid P]

/-- When $m \in P$ is additively cofinal (`PaperLib.AddCommMonoid.IsCofinalElement m`), the
canonical Grothendieck group map `Algebra.GrothendieckAddGroup.of` is an away localization map
for `AddSubmonoid.multiples m`. -/
def IsCofinalElement.grothendieckAwayMap {m : P} (hm : IsCofinalElement m) :
    AddSubmonoid.LocalizationMap.AwayMap m (_root_.Algebra.GrothendieckAddGroup P) :=
  AddMonoidHom.toLocalizationMap (_root_.Algebra.GrothendieckAddGroup.of (M := P))
    (fun _ ↦ AddGroup.isAddUnit _)
    (fun z ↦ by
      obtain ⟨⟨a, b⟩, hab⟩ := (AddLocalization.addMonoidOf (⊤ : AddSubmonoid P)).surj z
      obtain ⟨y, n, hby⟩ := hm b.1
      refine ⟨(a + y, ⟨n • m, n, rfl⟩), ?_⟩
      have hab' : z + (AddLocalization.addMonoidOf (⊤ : AddSubmonoid P)) b.1 =
          (AddLocalization.addMonoidOf (⊤ : AddSubmonoid P)) a := hab
      calc
        z + (AddLocalization.addMonoidOf (⊤ : AddSubmonoid P)) (n • m)
          = z + (AddLocalization.addMonoidOf (⊤ : AddSubmonoid P)) (b.1 + y) := by rw [← hby]
        _ = (z + (AddLocalization.addMonoidOf (⊤ : AddSubmonoid P)) b.1) +
              (AddLocalization.addMonoidOf (⊤ : AddSubmonoid P)) y := by rw [map_add, add_assoc]
        _ = (AddLocalization.addMonoidOf (⊤ : AddSubmonoid P)) a +
              (AddLocalization.addMonoidOf (⊤ : AddSubmonoid P)) y := by rw [hab']
        _ = (AddLocalization.addMonoidOf (⊤ : AddSubmonoid P)) (a + y) := by rw [← map_add])
    (fun x y hxy ↦ by
      obtain ⟨d, hd⟩ := (AddLocalization.addMonoidOf (⊤ : AddSubmonoid P)).eq_iff_exists.mp hxy
      obtain ⟨w, n, hdw⟩ := hm d.1
      refine ⟨⟨n • m, n, rfl⟩, ?_⟩
      calc
        n • m + x = w + (d.1 + x) := by rw [← hdw, add_comm d.1 w, add_assoc]
        _ = w + (d.1 + y) := by rw [hd]
        _ = n • m + y := by rw [← add_assoc, add_comm w d.1, hdw])

/-- Evaluation of `PaperLib.AddCommMonoid.IsCofinalElement.grothendieckAwayMap` at `x : P`. -/
@[simp, grind =]
theorem IsCofinalElement.grothendieckAwayMap_apply {m : P} (hm : IsCofinalElement m) (x : P) :
    hm.grothendieckAwayMap x = _root_.Algebra.GrothendieckAddGroup.of x := by
  rfl

/-- The underlying additive monoid homomorphism of
`PaperLib.AddCommMonoid.IsCofinalElement.grothendieckAwayMap` is
`Algebra.GrothendieckAddGroup.of`. -/
theorem IsCofinalElement.grothendieckAwayMap_toAddMonoidHom {m : P} (hm : IsCofinalElement m) :
    hm.grothendieckAwayMap.toAddMonoidHom = _root_.Algebra.GrothendieckAddGroup.of := by
  rfl

/-- McDuff–Segal / Ramras algebraic mapping telescope group completion theorem: when $m \in P$ is
additively cofinal in an additive commutative monoid $P$, the away localization
`AddLocalization.Away m` is canonically isomorphic as an additive commutative group to
`Algebra.GrothendieckAddGroup P`. -/
noncomputable def IsCofinalElement.awayAddEquivGrothendieck {m : P} (hm : IsCofinalElement m) :
    AddLocalization.Away m ≃+ _root_.Algebra.GrothendieckAddGroup P :=
  AddLocalization.Away.addEquivOfQuotient m hm.grothendieckAwayMap

/-- Forward action of `PaperLib.AddCommMonoid.IsCofinalElement.awayAddEquivGrothendieck` on
`AddLocalization.addMonoidOf (AddSubmonoid.multiples m) x`. -/
@[simp, grind =]
theorem IsCofinalElement.awayAddEquivGrothendieck_addMonoidOf {m : P} (hm : IsCofinalElement m)
    (x : P) :
    hm.awayAddEquivGrothendieck (AddLocalization.addMonoidOf (AddSubmonoid.multiples m) x) =
      _root_.Algebra.GrothendieckAddGroup.of x :=
  AddSubmonoid.LocalizationMap.lift_eq _ hm.grothendieckAwayMap.map_addUnits x

/-- Forward action of `PaperLib.AddCommMonoid.IsCofinalElement.awayAddEquivGrothendieck` on
`AddLocalization.Away.addMonoidOf m x`. -/
@[grind =]
theorem IsCofinalElement.awayAddEquivGrothendieck_of {m : P} (hm : IsCofinalElement m) (x : P) :
    hm.awayAddEquivGrothendieck (AddLocalization.Away.addMonoidOf m x) =
      _root_.Algebra.GrothendieckAddGroup.of x :=
  hm.awayAddEquivGrothendieck_addMonoidOf x

/-- Inverse action of `PaperLib.AddCommMonoid.IsCofinalElement.awayAddEquivGrothendieck` on
`AddLocalization.addMonoidOf (⊤ : AddSubmonoid P) x`. -/
@[simp, grind =]
theorem IsCofinalElement.awayAddEquivGrothendieck_symm_addMonoidOf
    {m : P} (hm : IsCofinalElement m) (x : P) :
    hm.awayAddEquivGrothendieck.symm ((AddLocalization.addMonoidOf (⊤ : AddSubmonoid P)) x) =
      AddLocalization.Away.addMonoidOf m x :=
  AddSubmonoid.LocalizationMap.lift_eq _ (AddLocalization.Away.addMonoidOf m).map_addUnits x

/-- Inverse action of `PaperLib.AddCommMonoid.IsCofinalElement.awayAddEquivGrothendieck` on
`Algebra.GrothendieckAddGroup.of x`. -/
@[grind =]
theorem IsCofinalElement.awayAddEquivGrothendieck_symm_of {m : P} (hm : IsCofinalElement m)
    (x : P) :
    hm.awayAddEquivGrothendieck.symm (_root_.Algebra.GrothendieckAddGroup.of x) =
      AddLocalization.Away.addMonoidOf m x :=
  hm.awayAddEquivGrothendieck_symm_addMonoidOf x

/-- Forward action of `PaperLib.AddCommMonoid.IsCofinalElement.awayAddEquivGrothendieck` on
localization fractions `(AddLocalization.Away.addMonoidOf m).mk' x s`. -/
theorem IsCofinalElement.awayAddEquivGrothendieck_mk' {m : P} (hm : IsCofinalElement m)
    (x : P) (s : AddSubmonoid.multiples m) :
    hm.awayAddEquivGrothendieck ((AddLocalization.Away.addMonoidOf m).mk' x s) =
      _root_.Algebra.GrothendieckAddGroup.of x - _root_.Algebra.GrothendieckAddGroup.of s.1 := by
  apply eq_sub_of_add_eq
  rw [← hm.awayAddEquivGrothendieck_of s.1, ← map_add, ← hm.awayAddEquivGrothendieck_of x]
  exact congr_arg hm.awayAddEquivGrothendieck ((AddLocalization.Away.addMonoidOf m).mk'_spec x s)

/-- Forward action of `PaperLib.AddCommMonoid.IsCofinalElement.awayAddEquivGrothendieck` on
`AddLocalization.Away.negSelf m`. -/
@[simp]
theorem IsCofinalElement.awayAddEquivGrothendieck_negSelf {m : P} (hm : IsCofinalElement m) :
    hm.awayAddEquivGrothendieck (AddLocalization.Away.negSelf m) =
      -_root_.Algebra.GrothendieckAddGroup.of m := by
  have hneg : AddLocalization.Away.negSelf m =
      (AddLocalization.Away.addMonoidOf m).mk' 0 ⟨m, AddSubmonoid.mem_multiples m⟩ :=
    AddLocalization.mk_eq_addMonoidOf_mk'_apply 0 ⟨m, AddSubmonoid.mem_multiples m⟩
  rw [hneg, hm.awayAddEquivGrothendieck_mk', map_zero, zero_sub]

end TelescopeCompletion

section ProductWitnesses

/-- For any additive commutative group $A$, the element $(1, 0)$ is additively cofinal in the
product additive monoid $\mathbb{N} \times A$, since $(k, a) + (0, -a) = k \cdot (1, 0)$. -/
theorem isCofinalElement_one_zero_prod (A : Type*) [AddCommGroup A] :
    IsCofinalElement ((1 : ℕ), (0 : A)) := by
  rintro ⟨k, a⟩
  exact ⟨(0, -a), k, by ext <;> simp⟩

/-- Negative witness on $\mathbb{N} \times A$: for any additive commutative group $A$ and
$a \in A$, $(0, a)$ is not additively cofinal in $\mathbb{N} \times A$. -/
theorem not_isCofinalElement_zero_prod (A : Type*) [AddCommGroup A] (a : A) :
    ¬ IsCofinalElement ((0 : ℕ), a) := by
  intro h
  rcases h (1, 0) with ⟨⟨y, _⟩, n, hxy⟩
  have h1 := congr_arg Prod.fst hxy
  simp at h1

/-- Every natural-number multiple of $(1, 0) \in \mathbb{N} \times \mathrm{ZMod}\ 2$ equals
$(n, 0)$. -/
@[grind =]
theorem nsmul_one_zero_zmod_two (n : ℕ) :
    n • ((1 : ℕ), (0 : ZMod 2)) = (n, 0) := by
  ext <;> simp

/-- Specialization: $(1, 0)$ is additively cofinal in $\mathbb{N} \times \mathrm{ZMod}\ 2$. -/
theorem isCofinalElement_one_zero_zmod_two :
    IsCofinalElement ((1 : ℕ), (0 : ZMod 2)) :=
  isCofinalElement_one_zero_prod (ZMod 2)

end ProductWitnesses

end AddCommMonoid

namespace Algebra.GrothendieckAddGroup

open _root_.Algebra (GrothendieckAddGroup)
open _root_.Algebra.GrothendieckAddGroup (of)

/-- Canonical additive monoid homomorphism $\mathbb{N} \times A \to \mathbb{Z} \times A$ casting
the first coordinate from $\mathbb{N}$ to $\mathbb{Z}$ and acting as the identity on $A$. -/
def natProdCastHom (A : Type*) [AddCommGroup A] : (ℕ × A) →+ ℤ × A where
  toFun := fun p : ℕ × A ↦ ((p.1 : ℤ), p.2)
  map_zero' := rfl
  map_add' _ _ := by ext <;> simp

/-- Evaluation of `PaperLib.Algebra.GrothendieckAddGroup.natProdCastHom A` on a pair
`p : ℕ × A`. -/
@[simp, grind =]
theorem natProdCastHom_apply {A : Type*} [AddCommGroup A] (p : ℕ × A) :
    natProdCastHom A p = ((p.1 : ℤ), p.2) := by
  rfl

/-- `PaperLib.Algebra.GrothendieckAddGroup.natProdCastHom A` is injective. -/
theorem natProdCastHom_injective (A : Type*) [AddCommGroup A] :
    Function.Injective (natProdCastHom A) := by
  rintro ⟨x₁, a₁⟩ ⟨x₂, a₂⟩ hxy
  have h1 : (x₁ : ℤ) = (x₂ : ℤ) := congr_arg Prod.fst hxy
  have h2 : a₁ = a₂ := congr_arg Prod.snd hxy
  ext
  · dsimp only; omega
  · exact h2

/-- For any additive commutative group $A$, `PaperLib.Algebra.GrothendieckAddGroup.natProdCastHom A`
is a localization map for the top additive submonoid $\top \le \mathbb{N} \times A$ onto
$\mathbb{Z} \times A$. -/
def natProdLocalizationMap (A : Type*) [AddCommGroup A] :
    (⊤ : AddSubmonoid (ℕ × A)).LocalizationMap (ℤ × A) :=
  AddMonoidHom.toLocalizationMap (natProdCastHom A)
    (fun _ ↦ AddGroup.isAddUnit _)
    (fun ⟨z, a⟩ ↦ ⟨((Int.toNat z, a), ⟨(Int.toNat (-z), 0), AddSubmonoid.mem_top _⟩), by
      ext
      · simp only [natProdCastHom_apply, Prod.fst_add]; omega
      · simp only [natProdCastHom_apply, Prod.snd_add, add_zero]⟩)
    (fun x y hxy ↦ ⟨⟨(0, 0), AddSubmonoid.mem_top _⟩, by
      change (0 : ℕ × A) + x = (0 : ℕ × A) + y
      rw [zero_add, zero_add]
      exact natProdCastHom_injective A hxy⟩)

/-- Evaluation of `PaperLib.Algebra.GrothendieckAddGroup.natProdLocalizationMap A` on a pair
`p : ℕ × A`. -/
@[simp, grind =]
theorem natProdLocalizationMap_apply {A : Type*} [AddCommGroup A] (p : ℕ × A) :
    natProdLocalizationMap A p = ((p.1 : ℤ), p.2) := by
  rfl

/-- The underlying additive monoid homomorphism of `natProdLocalizationMap A` is
`natProdCastHom A`. -/
theorem natProdLocalizationMap_toAddMonoidHom (A : Type*) [AddCommGroup A] :
    (natProdLocalizationMap A).toAddMonoidHom = natProdCastHom A := by
  rfl

/-- For any additive commutative group $A$, the Grothendieck group completion of
$\mathbb{N} \times A$ is canonically isomorphic to $\mathbb{Z} \times A$. -/
noncomputable def natProdAddEquiv (A : Type*) [AddCommGroup A] :
    GrothendieckAddGroup (ℕ × A) ≃+ ℤ × A :=
  (AddLocalization.addMonoidOf (⊤ : AddSubmonoid (ℕ × A))).addEquivOfLocalizations
    (natProdLocalizationMap A)

/-- Forward evaluation of `PaperLib.Algebra.GrothendieckAddGroup.natProdAddEquiv A` on
`AddLocalization.addMonoidOf (⊤ : AddSubmonoid (ℕ × A)) (k, a)`. -/
@[simp, grind =]
theorem natProdAddEquiv_addMonoidOf {A : Type*} [AddCommGroup A] (k : ℕ) (a : A) :
    natProdAddEquiv A ((AddLocalization.addMonoidOf (⊤ : AddSubmonoid (ℕ × A))) (k, a)) =
      ((k : ℤ), a) :=
  (AddLocalization.addMonoidOf (⊤ : AddSubmonoid (ℕ × A))).lift_eq
    (natProdLocalizationMap A).map_addUnits (k, a)

/-- On a generator $(k, a) \in \mathbb{N} \times A$, `natProdAddEquiv A` evaluates to
$((k : \mathbb{Z}), a)$. -/
@[grind =]
theorem natProdAddEquiv_of {A : Type*} [AddCommGroup A] (k : ℕ) (a : A) :
    natProdAddEquiv A (of (k, a)) = ((k : ℤ), a) :=
  natProdAddEquiv_addMonoidOf k a

/-- Inverse evaluation of `natProdAddEquiv A` on $((k : \mathbb{Z}), a)$. -/
@[simp, grind =]
theorem natProdAddEquiv_symm_apply {A : Type*} [AddCommGroup A] (k : ℕ) (a : A) :
    (natProdAddEquiv A).symm ((k : ℤ), a) = of (k, a) :=
  (natProdLocalizationMap A).lift_eq
    (AddLocalization.addMonoidOf (⊤ : AddSubmonoid (ℕ × A))).map_addUnits (k, a)

/-- Inverse evaluation of `natProdAddEquiv A` on an arbitrary element `(z, a) : ℤ × A`. -/
theorem natProdAddEquiv_symm_apply_int {A : Type*} [AddCommGroup A] (z : ℤ) (a : A) :
    (natProdAddEquiv A).symm (z, a) = of (z.toNat, a) - of ((-z).toNat, 0) := by
  apply (natProdAddEquiv A).injective
  rw [AddEquiv.apply_symm_apply, map_sub, natProdAddEquiv_of, natProdAddEquiv_of]
  ext <;> dsimp only [Prod.fst_sub, Prod.snd_sub]
  · omega
  · simp

/-- Canonical isomorphism
$\mathrm{Gr}\bigl(\mathbb{N} \times (\mathbb{Z}/2\mathbb{Z})\bigr) \simeq_+
\mathbb{Z} \times (\mathbb{Z}/2\mathbb{Z})$. -/
noncomputable def natProdZModTwoAddEquiv :
    GrothendieckAddGroup (ℕ × ZMod 2) ≃+ ℤ × ZMod 2 :=
  natProdAddEquiv (ZMod 2)

/-- Forward evaluation of `natProdZModTwoAddEquiv` on
`AddLocalization.addMonoidOf (⊤ : AddSubmonoid (ℕ × ZMod 2)) (k, c)`. -/
@[simp, grind =]
theorem natProdZModTwoAddEquiv_addMonoidOf (k : ℕ) (c : ZMod 2) :
    natProdZModTwoAddEquiv
      ((AddLocalization.addMonoidOf (⊤ : AddSubmonoid (ℕ × ZMod 2))) (k, c)) =
      ((k : ℤ), c) :=
  natProdAddEquiv_addMonoidOf k c

/-- Forward evaluation of `natProdZModTwoAddEquiv` on `of (k, c)`. -/
@[grind =]
theorem natProdZModTwoAddEquiv_of (k : ℕ) (c : ZMod 2) :
    natProdZModTwoAddEquiv (of (k, c)) = ((k : ℤ), c) :=
  natProdAddEquiv_of k c

/-- Inverse evaluation of `natProdZModTwoAddEquiv` on $((k : \mathbb{Z}), c)$. -/
@[simp, grind =]
theorem natProdZModTwoAddEquiv_symm_apply (k : ℕ) (c : ZMod 2) :
    natProdZModTwoAddEquiv.symm ((k : ℤ), c) = of (k, c) :=
  natProdAddEquiv_symm_apply k c

/-- Inverse evaluation of `natProdZModTwoAddEquiv` on an arbitrary `(z, c) : ℤ × ZMod 2`. -/
theorem natProdZModTwoAddEquiv_symm_apply_int (z : ℤ) (c : ZMod 2) :
    natProdZModTwoAddEquiv.symm (z, c) = of (z.toNat, c) - of ((-z).toNat, 0) :=
  natProdAddEquiv_symm_apply_int z c

end Algebra.GrothendieckAddGroup

section Examples

-- Non-vacuity and sharpness checks on `ℕ`, `ℕ × ZMod 2`, and `AddLocalization.Away`.
example :
    AddCommMonoid.IsCofinalElement (1 : ℕ) ∧
      ¬ AddCommMonoid.IsCofinalElement (0 : ℕ) ∧
        AddCommMonoid.IsCofinalElement ((1 : ℕ), (0 : ZMod 2)) ∧
          ¬ AddCommMonoid.IsCofinalElement ((0 : ℕ), (1 : ZMod 2)) :=
  ⟨AddCommMonoid.isCofinalElement_one_nat,
    AddCommMonoid.not_isCofinalElement_zero_nat,
    AddCommMonoid.isCofinalElement_one_zero_zmod_two,
    AddCommMonoid.not_isCofinalElement_zero_prod (ZMod 2) 1⟩

example :
    let e := AddCommMonoid.isCofinalElement_one_zero_zmod_two.awayAddEquivGrothendieck.trans
      Algebra.GrothendieckAddGroup.natProdZModTwoAddEquiv
    e (AddLocalization.Away.addMonoidOf ((1 : ℕ), (0 : ZMod 2)) (3, 1)) = ((3 : ℤ), 1) ∧
      e (AddLocalization.Away.negSelf ((1 : ℕ), (0 : ZMod 2))) = ((-1 : ℤ), 0) := by
  intro e
  refine ⟨?_, ?_⟩
  · simp [e]
  · simp [e]

end Examples

end PaperLib
