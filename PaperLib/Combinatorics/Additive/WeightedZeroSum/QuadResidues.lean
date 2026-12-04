module

public import PaperLib.Combinatorics.Additive.WeightedZeroSum.Units
public import Mathlib.NumberTheory.LegendreSymbol.Basic

import Mathlib.Combinatorics.Additive.CauchyDavenport

/-!
# Quadratic-Residue Weight Sets, Three-Coset Covering, and Extremal Sequences Modulo Odd Primes

Theory of quadratic-residue weight sets $Q_p = U(p)^2$ and quadratic-nonresidue cosets
$U(p) \setminus Q_p$ in prime residue fields $\mathbb{Z}/p\mathbb{Z}$, Legendre-symbol and
index-$2$ coset characterizations, the Cauchy--Davenport three-coset covering theorem and
prescribed Legendre-symbol zero-sum weight existence for primes $p \ge 7$, exact evaluation of the
quadratic-residue Davenport and consecutive zero-sum constants
$D_{Q_p}(\mathbb{Z}/p\mathbb{Z}) = C_{Q_p}(\mathbb{Z}/p\mathbb{Z}) = 3$ for every odd prime $p$,
and the complete classification of $D$-extremal and $C$-extremal sequences modulo odd primes
including their $p \bmod 4$ permutation dichotomy.

## Main declarations

* **Quadratic nonresidue coset, Legendre-symbol bridges, and coset structure**:
  `ZMod.quadNonresidueSet`, `ZMod.quadNonresidueSet_def`, `ZMod.mem_quadNonresidueSet_iff`,
  `ZMod.quadNonresidueSet_subset_unitSet`, `ZMod.disjoint_unitSquareSet_quadNonresidueSet`,
  `ZMod.unitSquareSet_union_quadNonresidueSet`, `ZMod.zero_notMem_quadNonresidueSet`,
  `ZMod.one_notMem_quadNonresidueSet`, `ZMod.inv_mem_quadNonresidueSet`,
  `ZMod.mem_unitSquareSet_prime_iff_legendreSym`,
  `ZMod.mem_quadNonresidueSet_prime_iff_legendreSym`,
  `ZMod.mul_mem_unitSquareSet_of_quadNonresidue`,
  `ZMod.mul_mem_quadNonresidueSet_of_unitSquare_of_quadNonresidue`,
  `ZMod.mul_mem_quadNonresidueSet_of_quadNonresidue_of_unitSquare`,
  `ZMod.neg_one_mem_unitSquareSet_prime_iff`, `ZMod.neg_one_mem_quadNonresidueSet_prime_iff`,
  `ZMod.quadNonresidueSet_prime_nonempty`, `ZMod.exists_mem_unitSet_legendreSym_eq`,
  `ZMod.ncard_unitSet_prime`, `ZMod.ncard_unitSquareSet_prime`,
  `ZMod.ncard_quadNonresidueSet_prime`.
* **Three-coset covering and prescribed Legendre-symbol zero-sum weights**:
  `ZMod.three_coset_add_eq_univ`,
  `ZMod.exists_unitSet_weights_legendreSym_eq_and_sum_eq_zero_of_card_filter`,
  `ZMod.exists_unitSet_weights_legendreSym_eq_and_sum_eq_zero`,
  `ZMod.isWeightedZeroSumSeq_unitSquareSet_of_three_ne_zero_card`,
  `ZMod.isWeightedZeroSumSeq_unitSquareSet_of_three_ne_zero`,
  `ZMod.unitSquareSet_three_add_three_ne_univ`, `ZMod.unitSquareSet_five_add_three_ne_univ`,
  `ZMod.not_isWeightedZeroSumSeq_unitSquareSet_three_triple`,
  `ZMod.not_isWeightedZeroSumSeq_unitSquareSet_five_triple`.
* **Quadratic-residue zero-sum constants modulo odd primes**:
  `ZMod.not_hasWeightedZeroSumSubseq_unitSquareSet_pair_iff`,
  `ZMod.not_hasWeightedZeroSumInfix_unitSquareSet_pair_iff`,
  `ZMod.weightedDavenportConst_unitSquareSet_prime`,
  `ZMod.weightedConsecZeroSumConst_unitSquareSet_prime`.
* **Characterization of quadratic-residue extremal sequences**:
  `ZMod.isDExtremalSeq_unitSquareSet_prime_iff_isCExtremalSeq`,
  `ZMod.isDExtremalSeq_unitSquareSet_prime_iff_neg_mul_inv`,
  `ZMod.isCExtremalSeq_unitSquareSet_prime_iff_neg_mul_inv`,
  `ZMod.isDExtremalSeq_unitSquareSet_prime_iff_opposite`,
  `ZMod.isCExtremalSeq_unitSquareSet_prime_iff_opposite`,
  `ZMod.isDExtremalSeq_unitSquareSet_prime_iff_perm_of_mod_four_eq_one`,
  `ZMod.isCExtremalSeq_unitSquareSet_prime_iff_perm_of_mod_four_eq_one`,
  `ZMod.isDExtremalSeq_unitSquareSet_prime_iff_perm_neg_of_mod_four_eq_one`,
  `ZMod.isCExtremalSeq_unitSquareSet_prime_iff_perm_neg_of_mod_four_eq_one`,
  `ZMod.isDExtremalSeq_unitSquareSet_prime_iff_of_mod_four_eq_three`,
  `ZMod.isCExtremalSeq_unitSquareSet_prime_iff_of_mod_four_eq_three`,
  `ZMod.isDExtremalSeq_unitSquareSet_pair_of_quadNonresidue_of_mod_four_eq_three`,
  `ZMod.isDExtremalSeq_unitSquareSet_seven_three_three`.
-/

public section

open scoped List Pointwise

private lemma card_filter_fin_getElem_eq_length_filter {α : Type*} (P : α → Prop)
    [DecidablePred P] : ∀ S : List α,
      (Finset.univ.filter fun i : Fin S.length ↦ P S[i]).card =
        (S.filter (fun x ↦ decide (P x))).length
  | [] => by simp
  | x :: S => by
    let s := Finset.univ.filter fun i : Fin (x :: S).length ↦ P (x :: S)[i]
    let t := Finset.univ.filter fun j : Fin S.length ↦ P S[j]
    have herase : (s.erase 0).card = t.card := by
      refine Finset.card_bij (fun i hi ↦ i.pred (Finset.mem_erase.mp hi).1) ?_
        (fun _ _ _ _ heq ↦ Fin.pred_inj.mp heq) fun j hj ↦
          ⟨j.succ, Finset.mem_erase.mpr ⟨Fin.succ_ne_zero j, by simpa [s, t] using hj⟩,
            Fin.pred_succ j⟩
      intro i hi
      obtain ⟨hi0, his⟩ := Finset.mem_erase.mp hi
      obtain ⟨k, rfl⟩ := Fin.eq_succ_of_ne_zero hi0
      simpa [s, t] using his
    change s.card = (List.filter (fun y ↦ decide (P y)) (x :: S)).length
    have ih : t.card = (List.filter (fun y ↦ decide (P y)) S).length :=
      card_filter_fin_getElem_eq_length_filter P S
    by_cases hx : P x
    · have h0 : (0 : Fin (x :: S).length) ∈ s := by simp [s, hx]
      have hscard : s.card = t.card + 1 := by rw [← herase, Finset.card_erase_add_one h0]
      simp [List.filter, hx, hscard, ih]
    · have h0 : (0 : Fin (x :: S).length) ∉ s := by simp [s, hx]
      have hscard : s.card = t.card := by rw [← herase, Finset.erase_eq_of_notMem h0]
      simp [List.filter, hx, hscard, ih]

private lemma hasWeightedZeroSumSubseq_pair_iff {R M : Type*} [AddCommMonoid M] [SMul R M]
    {A : Set R} {x₁ x₂ : M} :
    AddCommMonoid.HasWeightedZeroSumSubseq A [x₁, x₂] ↔
      (∃ a ∈ A, a • x₁ = 0) ∨ (∃ a ∈ A, a • x₂ = 0) ∨
        AddCommMonoid.IsWeightedZeroSumSeq A [x₁, x₂] := by
  rw [AddCommMonoid.hasWeightedZeroSumSubseq_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨T, hT, hTwzs⟩
    cases hT with
    | cons _ hsub =>
      rcases List.sublist_singleton.mp hsub with rfl | rfl
      · exact absurd rfl hTwzs.ne_nil
      · exact Or.inr (Or.inl (AddCommMonoid.isWeightedZeroSumSeq_singleton_iff.mp hTwzs))
    | cons_cons _ hsub =>
      rcases List.sublist_singleton.mp hsub with rfl | rfl
      · exact Or.inl (AddCommMonoid.isWeightedZeroSumSeq_singleton_iff.mp hTwzs)
      · exact Or.inr (Or.inr hTwzs)
  · rintro (h₁ | h₂ | h₁₂)
    · exact ⟨[x₁], .cons_cons x₁ (List.nil_sublist _),
        AddCommMonoid.isWeightedZeroSumSeq_singleton_iff.mpr h₁⟩
    · exact ⟨[x₂], .cons x₁ (.refl [x₂]), AddCommMonoid.isWeightedZeroSumSeq_singleton_iff.mpr h₂⟩
    · exact ⟨[x₁, x₂], .refl _, h₁₂⟩

private lemma hasWeightedZeroSumInfix_pair_iff {R M : Type*} [AddCommMonoid M] [SMul R M]
    {A : Set R} {x₁ x₂ : M} :
    AddCommMonoid.HasWeightedZeroSumInfix A [x₁, x₂] ↔
      (∃ a ∈ A, a • x₁ = 0) ∨ (∃ a ∈ A, a • x₂ = 0) ∨
        AddCommMonoid.IsWeightedZeroSumSeq A [x₁, x₂] := by
  refine ⟨fun h ↦ hasWeightedZeroSumSubseq_pair_iff.mp h.hasWeightedZeroSumSubseq, ?_⟩
  rw [AddCommMonoid.hasWeightedZeroSumInfix_iff]
  rintro (h₁ | h₂ | h₁₂)
  · exact ⟨[x₁], ⟨[], [x₂], rfl⟩, AddCommMonoid.isWeightedZeroSumSeq_singleton_iff.mpr h₁⟩
  · exact ⟨[x₂], ⟨[x₁], [], rfl⟩, AddCommMonoid.isWeightedZeroSumSeq_singleton_iff.mpr h₂⟩
  · exact ⟨[x₁, x₂], List.infix_rfl, h₁₂⟩

namespace ZMod

/-! ### 1. Quadratic nonresidue coset, Legendre-symbol bridges, and coset structure -/

/-- The set $U(p) \setminus U(p)^2$ of unit non-squares in $\mathbb{Z}/p\mathbb{Z}$ (specializing to
the quadratic-nonresidue coset $U(p) \setminus Q_p$ of index $2$ in $U(p)$ when $p$ is an odd
prime). -/
def quadNonresidueSet (p : ℕ) : Set (ZMod p) :=
  unitSet p \ unitSquareSet p

theorem quadNonresidueSet_def (p : ℕ) :
    quadNonresidueSet p = unitSet p \ unitSquareSet p := by rfl

@[grind =] theorem mem_quadNonresidueSet_iff {p : ℕ} {x : ZMod p} :
    x ∈ quadNonresidueSet p ↔ x ∈ unitSet p ∧ x ∉ unitSquareSet p := Iff.rfl

/-- Every element of `ZMod.quadNonresidueSet p` is a unit in $\mathbb{Z}/p\mathbb{Z}$. -/
theorem quadNonresidueSet_subset_unitSet (p : ℕ) : quadNonresidueSet p ⊆ unitSet p :=
  Set.sdiff_subset

/-- Disjointness of `ZMod.unitSquareSet p` and `ZMod.quadNonresidueSet p`. -/
theorem disjoint_unitSquareSet_quadNonresidueSet (p : ℕ) :
    Disjoint (unitSquareSet p) (quadNonresidueSet p) :=
  disjoint_sdiff_self_right

/-- Partition of `ZMod.unitSet p` into unit squares and unit non-squares. -/
theorem unitSquareSet_union_quadNonresidueSet (p : ℕ) :
    unitSquareSet p ∪ quadNonresidueSet p = unitSet p :=
  Set.union_sdiff_cancel (unitSquareSet_subset_unitSet p)

@[simp] theorem zero_notMem_quadNonresidueSet (p : ℕ) : (0 : ZMod p) ∉ quadNonresidueSet p := by
  rw [mem_quadNonresidueSet_iff, zero_mem_unitSet_iff, zero_mem_unitSquareSet_iff]
  exact fun ⟨h, hnot⟩ ↦ hnot h

@[simp] theorem one_notMem_quadNonresidueSet (p : ℕ) : (1 : ZMod p) ∉ quadNonresidueSet p :=
  fun h ↦ h.2 (one_mem_unitSquareSet p)

/-- Closure of `ZMod.quadNonresidueSet p` under `ZMod` inversion `x⁻¹`. -/
theorem inv_mem_quadNonresidueSet {p : ℕ} {x : ZMod p} (hx : x ∈ quadNonresidueSet p) :
    x⁻¹ ∈ quadNonresidueSet p := by
  rw [mem_quadNonresidueSet_iff] at hx ⊢
  refine ⟨inv_mem_unitSet hx.1, fun hinv ↦ hx.2 ?_⟩
  have hprod := mul_mem_unitSquareSet (sq_mem_unitSquareSet hx.1) hinv
  rwa [sq, mul_assoc, mul_inv_of_mem_unitSet hx.1, mul_one] at hprod

private lemma legendreSym_val_eq_quadraticChar (p : ℕ) [Fact p.Prime] (x : ZMod p) :
    legendreSym p (x.val : ℤ) = quadraticChar (ZMod p) x := by simp [legendreSym]

private lemma legendreSym_val_mul (p : ℕ) [Fact p.Prime] (x y : ZMod p) :
    legendreSym p ((x * y).val : ℤ) = legendreSym p (x.val : ℤ) * legendreSym p (y.val : ℤ) := by
  rw [legendreSym_val_eq_quadraticChar, legendreSym_val_eq_quadraticChar,
    legendreSym_val_eq_quadraticChar, map_mul]

private lemma legendreSym_val_inv (p : ℕ) [Fact p.Prime] {x : ZMod p} (hx : x ∈ unitSet p) :
    legendreSym p ((x⁻¹).val : ℤ) = legendreSym p (x.val : ℤ) := by
  have hp : p.Prime := Fact.out
  have hx0 : ((x.val : ℤ) : ZMod p) ≠ 0 := by simpa using (mem_unitSet_prime_iff hp).mp hx
  have hprod : legendreSym p (x.val : ℤ) * legendreSym p ((x⁻¹).val : ℤ) = 1 := by
    rw [← legendreSym_val_mul, mul_inv_of_mem_unitSet hx, ZMod.val_one p, Nat.cast_one,
      legendreSym.at_one]
  rcases legendreSym.eq_one_or_neg_one p hx0 with h | h <;> rw [h] at hprod ⊢ <;> omega

/-- Modulo a prime $p$, an element $x \in \mathbb{Z}/p\mathbb{Z}$ lies in $Q_p = U(p)^2$ if and
only if its Legendre symbol $\left(\frac{x}{p}\right)$ equals $1$. -/
theorem mem_unitSquareSet_prime_iff_legendreSym (p : ℕ) [Fact p.Prime] {x : ZMod p} :
    x ∈ unitSquareSet p ↔ legendreSym p (x.val : ℤ) = 1 := by
  have hp : p.Prime := Fact.out
  rw [mem_unitSquareSet_iff_isUnit_and_isSquare, ← mem_unitSet_iff, mem_unitSet_prime_iff hp]
  by_cases hx : x = 0
  · subst hx; simp
  · have hx' : ((x.val : ℤ) : ZMod p) ≠ 0 := by simpa using hx
    rw [legendreSym.eq_one_iff p hx']
    simpa using (iff_of_true hx trivial).and Iff.rfl

/-- Modulo a prime $p$, an element $x \in \mathbb{Z}/p\mathbb{Z}$ lies in $U(p) \setminus Q_p$ if
and only if its Legendre symbol $\left(\frac{x}{p}\right)$ equals $-1$. -/
theorem mem_quadNonresidueSet_prime_iff_legendreSym (p : ℕ) [Fact p.Prime] {x : ZMod p} :
    x ∈ quadNonresidueSet p ↔ legendreSym p (x.val : ℤ) = -1 := by
  have hp : p.Prime := Fact.out
  rw [mem_quadNonresidueSet_iff, mem_unitSquareSet_iff_isUnit_and_isSquare, ← mem_unitSet_iff,
    mem_unitSet_prime_iff hp, legendreSym.eq_neg_one_iff p, show ((x.val : ℤ) : ZMod p) = x by simp]
  exact ⟨fun ⟨hx0, hnot⟩ hsq ↦ hnot ⟨hx0, hsq⟩,
    fun hnsq ↦ ⟨fun hx0 ↦ hnsq (hx0 ▸ IsSquare.zero), fun ⟨_, hsq⟩ ↦ hnsq hsq⟩⟩

/-- The product of two quadratic nonresidues modulo a prime $p$ is a unit square in $Q_p$. -/
theorem mul_mem_unitSquareSet_of_quadNonresidue {p : ℕ} (hp : p.Prime) {x y : ZMod p}
    (hx : x ∈ quadNonresidueSet p) (hy : y ∈ quadNonresidueSet p) : x * y ∈ unitSquareSet p := by
  have : Fact p.Prime := ⟨hp⟩
  rw [mem_unitSquareSet_prime_iff_legendreSym p, legendreSym_val_mul,
    (mem_quadNonresidueSet_prime_iff_legendreSym p).mp hx,
    (mem_quadNonresidueSet_prime_iff_legendreSym p).mp hy]
  norm_num

/-- The product of a unit square in $Q_p$ and a quadratic nonresidue in $U(p) \setminus Q_p$ modulo
a prime $p$ is a quadratic nonresidue. -/
theorem mul_mem_quadNonresidueSet_of_unitSquare_of_quadNonresidue {p : ℕ} (hp : p.Prime)
    {x y : ZMod p} (hx : x ∈ unitSquareSet p) (hy : y ∈ quadNonresidueSet p) :
    x * y ∈ quadNonresidueSet p := by
  have : Fact p.Prime := ⟨hp⟩
  rw [mem_quadNonresidueSet_prime_iff_legendreSym p, legendreSym_val_mul,
    (mem_unitSquareSet_prime_iff_legendreSym p).mp hx,
    (mem_quadNonresidueSet_prime_iff_legendreSym p).mp hy]
  norm_num

/-- Symmetric coset product law: a quadratic nonresidue times a unit square modulo a prime $p$ is a
quadratic nonresidue. -/
theorem mul_mem_quadNonresidueSet_of_quadNonresidue_of_unitSquare {p : ℕ} (hp : p.Prime)
    {x y : ZMod p} (hx : x ∈ quadNonresidueSet p) (hy : y ∈ unitSquareSet p) :
    x * y ∈ quadNonresidueSet p :=
  mul_comm x y ▸ mul_mem_quadNonresidueSet_of_unitSquare_of_quadNonresidue hp hy hx

private lemma image_mul_unitSquareSet_of_mem_unitSquareSet {p : ℕ} {x : ZMod p}
    (hx : x ∈ unitSquareSet p) : (· * x) '' unitSquareSet p = unitSquareSet p := by
  ext y
  refine ⟨fun ⟨a, ha, hay⟩ ↦ hay ▸ mul_mem_unitSquareSet ha hx,
    fun hy ↦ ⟨y * x⁻¹, mul_mem_unitSquareSet hy (inv_mem_unitSquareSet hx), ?_⟩⟩
  dsimp only; rw [mul_assoc, inv_mul_of_mem_unitSet (unitSquareSet_subset_unitSet p hx), mul_one]

private lemma image_mul_unitSquareSet_of_mem_quadNonresidueSet {p : ℕ} (hp : p.Prime) {x : ZMod p}
    (hx : x ∈ quadNonresidueSet p) : (· * x) '' unitSquareSet p = quadNonresidueSet p := by
  ext y
  refine ⟨fun ⟨a, ha, hay⟩ ↦
    hay ▸ mul_mem_quadNonresidueSet_of_unitSquare_of_quadNonresidue hp ha hx, fun hy ↦
      ⟨y * x⁻¹, mul_mem_unitSquareSet_of_quadNonresidue hp hy (inv_mem_quadNonresidueSet hx), ?_⟩⟩
  dsimp only
  rw [mul_assoc, inv_mul_of_mem_unitSet (quadNonresidueSet_subset_unitSet p hx), mul_one]

/-- First supplementary law for $Q_p$: for an odd prime $p$, $-1 \in Q_p$ holds if and only if
$p \equiv 1 \pmod 4$. -/
theorem neg_one_mem_unitSquareSet_prime_iff {p : ℕ} (hp : p.Prime) (hodd : Odd p) :
    (-1 : ZMod p) ∈ unitSquareSet p ↔ p % 4 = 1 := by
  have : Fact p.Prime := ⟨hp⟩
  rw [mem_unitSquareSet_iff_isUnit_and_isSquare, ← mem_unitSet_iff,
    iff_of_true (neg_one_mem_unitSet p) trivial, true_and, ZMod.exists_sq_eq_neg_one_iff]
  obtain ⟨k, rfl⟩ := hodd; omega

/-- Companion supplementary law for $U(p) \setminus Q_p$: for an odd prime $p$,
$-1 \in U(p) \setminus Q_p$ holds if and only if $p \equiv 3 \pmod 4$. -/
theorem neg_one_mem_quadNonresidueSet_prime_iff {p : ℕ} (hp : p.Prime) (hodd : Odd p) :
    (-1 : ZMod p) ∈ quadNonresidueSet p ↔ p % 4 = 3 := by
  rw [mem_quadNonresidueSet_iff, iff_of_true (neg_one_mem_unitSet p) trivial, true_and,
    neg_one_mem_unitSquareSet_prime_iff hp hodd]
  obtain ⟨k, rfl⟩ := hodd; omega

private lemma neg_mem_unitSquareSet_prime_iff_of_mod_four_eq_one {p : ℕ} (hp : p.Prime)
    (hodd : Odd p) (hp4 : p % 4 = 1) {x : ZMod p} :
    -x ∈ unitSquareSet p ↔ x ∈ unitSquareSet p := by
  have hm1 := (neg_one_mem_unitSquareSet_prime_iff hp hodd).mpr hp4
  exact ⟨fun h ↦ by simpa using mul_mem_unitSquareSet hm1 h,
    fun h ↦ by simpa using mul_mem_unitSquareSet hm1 h⟩

private lemma neg_mem_quadNonresidueSet_prime_iff_of_mod_four_eq_one {p : ℕ} (hp : p.Prime)
    (hodd : Odd p) (hp4 : p % 4 = 1) {x : ZMod p} :
    -x ∈ quadNonresidueSet p ↔ x ∈ quadNonresidueSet p := by
  rw [mem_quadNonresidueSet_iff, mem_quadNonresidueSet_iff, neg_mem_unitSet_iff,
    neg_mem_unitSquareSet_prime_iff_of_mod_four_eq_one hp hodd hp4]

private lemma neg_mem_quadNonresidueSet_prime_iff_of_mod_four_eq_three {p : ℕ} (hp : p.Prime)
    (hodd : Odd p) (hp4 : p % 4 = 3) {x : ZMod p} :
    -x ∈ quadNonresidueSet p ↔ x ∈ unitSquareSet p := by
  have hm1 := (neg_one_mem_quadNonresidueSet_prime_iff hp hodd).mpr hp4
  exact ⟨fun h ↦ by simpa using mul_mem_unitSquareSet_of_quadNonresidue hp hm1 h,
    fun h ↦ by simpa using mul_mem_quadNonresidueSet_of_quadNonresidue_of_unitSquare hp hm1 h⟩

private lemma neg_mem_unitSquareSet_prime_iff_of_mod_four_eq_three {p : ℕ} (hp : p.Prime)
    (hodd : Odd p) (hp4 : p % 4 = 3) {x : ZMod p} :
    -x ∈ unitSquareSet p ↔ x ∈ quadNonresidueSet p := by
  simpa using (neg_mem_quadNonresidueSet_prime_iff_of_mod_four_eq_three hp hodd hp4 (x := -x)).symm

/-- For every odd prime $p$, the quadratic-nonresidue coset $U(p) \setminus Q_p$ is nonempty. -/
theorem quadNonresidueSet_prime_nonempty {p : ℕ} (hp : p.Prime) (hodd : Odd p) :
    (quadNonresidueSet p).Nonempty := by
  have : Fact p.Prime := ⟨hp⟩
  have hchar : ringChar (ZMod p) ≠ 2 := by
    rw [ZMod.ringChar_zmod_n]; rintro rfl; exact Nat.not_even_iff_odd.mpr hodd even_two
  obtain ⟨x, hx⟩ := quadraticChar_exists_neg_one (F := ZMod p) hchar
  exact ⟨x, (mem_quadNonresidueSet_prime_iff_legendreSym p).mpr
    (by rwa [legendreSym_val_eq_quadraticChar])⟩

/-- For every odd prime $p$ and prescribed sign $\varepsilon \in \{1, -1\}$, there exists a unit
$u \in U(p)$ with Legendre symbol $\left(\frac{u}{p}\right) = \varepsilon$. -/
theorem exists_mem_unitSet_legendreSym_eq (p : ℕ) [Fact p.Prime] (hodd : Odd p) {ε : ℤ}
    (hε : ε = 1 ∨ ε = -1) : ∃ u ∈ unitSet p, legendreSym p (u.val : ℤ) = ε := by
  rcases hε with rfl | rfl
  · exact ⟨1, one_mem_unitSet p, by rw [ZMod.val_one p, Nat.cast_one, legendreSym.at_one]⟩
  · obtain ⟨u, hu⟩ := quadNonresidueSet_prime_nonempty Fact.out hodd
    exact ⟨u, quadNonresidueSet_subset_unitSet p hu,
      (mem_quadNonresidueSet_prime_iff_legendreSym p).mp hu⟩

/-- Modulo a prime $p$, the unit group $U(p)$ has cardinality $p - 1$. -/
theorem ncard_unitSet_prime {p : ℕ} (hp : p.Prime) : (unitSet p).ncard = p - 1 := by
  have : Fact p.Prime := ⟨hp⟩
  have heq : unitSet p = ({0} : Set (ZMod p))ᶜ := by ext x; simp [mem_unitSet_prime_iff hp]
  rw [heq, Set.ncard_compl, Nat.card_zmod, Set.ncard_singleton]

/-- For every odd prime $p$, $|Q_p| = |U(p)^2| = (p - 1) / 2$. -/
theorem ncard_unitSquareSet_prime {p : ℕ} (hp : p.Prime) (hodd : Odd p) :
    (unitSquareSet p).ncard = (p - 1) / 2 := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨g, hg⟩ := quadNonresidueSet_prime_nonempty hp hodd
  have hg0 : g ≠ 0 := (mem_unitSet_prime_iff hp).mp (quadNonresidueSet_subset_unitSet p hg)
  have hcard_eq : (quadNonresidueSet p).ncard = (unitSquareSet p).ncard := by
    rw [← image_mul_unitSquareSet_of_mem_quadNonresidueSet hp hg,
      Set.ncard_image_of_injective _ (mul_left_injective₀ hg0)]
  have hunion : (unitSquareSet p).ncard + (quadNonresidueSet p).ncard = p - 1 := by
    rw [← Set.ncard_union_eq (disjoint_unitSquareSet_quadNonresidueSet p),
      unitSquareSet_union_quadNonresidueSet, ncard_unitSet_prime hp]
  obtain ⟨k, rfl⟩ := hodd; omega

/-- For every odd prime $p$, $|U(p) \setminus Q_p| = (p - 1) / 2$. -/
theorem ncard_quadNonresidueSet_prime {p : ℕ} (hp : p.Prime) (hodd : Odd p) :
    (quadNonresidueSet p).ncard = (p - 1) / 2 := by
  have : Fact p.Prime := ⟨hp⟩
  have hunion : (unitSquareSet p).ncard + (quadNonresidueSet p).ncard = p - 1 := by
    rw [← Set.ncard_union_eq (disjoint_unitSquareSet_quadNonresidueSet p),
      unitSquareSet_union_quadNonresidueSet, ncard_unitSet_prime hp]
  rw [ncard_unitSquareSet_prime hp hodd] at hunion
  obtain ⟨k, rfl⟩ := hodd; omega

/-! ### 2. Three-coset covering and prescribed Legendre-symbol zero-sum weights -/

/-- Three-coset covering modulo primes $p \ge 7$: for any three cosets
$A_1, A_2, A_3 \in \{Q_p, U(p) \setminus Q_p\}$, we have
$A_1 + A_2 + A_3 = \mathbb{Z}/p\mathbb{Z}$. -/
theorem three_coset_add_eq_univ {p : ℕ} (hp : p.Prime) (hp7 : 7 ≤ p) {A₁ A₂ A₃ : Set (ZMod p)}
    (hA₁ : A₁ = unitSquareSet p ∨ A₁ = quadNonresidueSet p)
    (hA₂ : A₂ = unitSquareSet p ∨ A₂ = quadNonresidueSet p)
    (hA₃ : A₃ = unitSquareSet p ∨ A₃ = quadNonresidueSet p) :
    A₁ + A₂ + A₃ = Set.univ := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  have hodd : Odd p := hp.odd_of_ne_two (by omega)
  have hcard : ∀ {A : Set (ZMod p)},
      (A = unitSquareSet p ∨ A = quadNonresidueSet p) → A.toFinset.card = (p - 1) / 2 := by
    rintro A (rfl | rfl)
    · rw [← Set.ncard_eq_toFinset_card', ncard_unitSquareSet_prime hp hodd]
    · rw [← Set.ncard_eq_toFinset_card', ncard_quadNonresidueSet_prime hp hodd]
  let s₁ := A₁.toFinset; let s₂ := A₂.toFinset; let s₃ := A₃.toFinset
  have hc₁ : s₁.card = (p - 1) / 2 := hcard hA₁
  have hc₂ : s₂.card = (p - 1) / 2 := hcard hA₂
  have hc₃ : s₃.card = (p - 1) / 2 := hcard hA₃
  have hs₁ : s₁.Nonempty := Finset.card_pos.mp (by omega)
  have hs₂ : s₂.Nonempty := Finset.card_pos.mp (by omega)
  have hs₃ : s₃.Nonempty := Finset.card_pos.mp (by omega)
  have hcd₁₂ : min p (s₁.card + s₂.card - 1) ≤ (s₁ + s₂).card :=
    ZMod.cauchy_davenport hp hs₁ hs₂
  have hcd₁₂₃ : min p ((s₁ + s₂).card + s₃.card - 1) ≤ (s₁ + s₂ + s₃).card :=
    ZMod.cauchy_davenport hp (hs₁.add hs₂) hs₃
  have hle_univ : (s₁ + s₂ + s₃).card ≤ p := by
    simpa [ZMod.card p] using Finset.card_le_univ (s₁ + s₂ + s₃)
  have hp_card : (s₁ + s₂ + s₃).card = Fintype.card (ZMod p) := by
    rw [ZMod.card p]; obtain ⟨k, rfl⟩ := hodd; omega
  have hcoe := congrArg (fun t : Finset (ZMod p) ↦ (t : Set (ZMod p)))
    (Finset.eq_univ_of_card _ hp_card)
  simpa only [s₁, s₂, s₃, Finset.coe_add, Set.coe_toFinset, Finset.coe_univ] using hcoe

/-- `Finset.card` form of prescribed Legendre-symbol zero-sum weight existence: for every prime
$p \ge 7$, sequence $S$ in $\mathbb{Z}/p\mathbb{Z}$ with at least three nonzero entries, and signs
$\varepsilon_i \in \{1, -1\}$, there exist unit weights $u_i \in U(p)$ with
$\left(\frac{u_i}{p}\right) = \varepsilon_i$ for all $i$ and $\sum_i u_i \cdot S[i] = 0$. -/
theorem exists_unitSet_weights_legendreSym_eq_and_sum_eq_zero_of_card_filter {p : ℕ}
    [Fact p.Prime] (hp7 : 7 ≤ p) {S : List (ZMod p)}
    (h3 : 3 ≤ (Finset.univ.filter fun i : Fin S.length ↦ S[i] ≠ 0).card)
    {ε : Fin S.length → ℤ} (hε : ∀ i, ε i = 1 ∨ ε i = -1) :
    ∃ u : Fin S.length → ZMod p,
      (∀ i, u i ∈ unitSet p) ∧
      (∀ i, legendreSym p ((u i).val : ℤ) = ε i) ∧
      ∑ i : Fin S.length, u i • S[i] = 0 := by
  have hp : p.Prime := Fact.out
  have hodd : Odd p := hp.odd_of_ne_two (by omega)
  let nz := Finset.univ.filter fun i : Fin S.length ↦ S[i] ≠ 0
  have hnz : 3 ≤ nz.card := h3
  obtain ⟨i₁, hi₁, i₂, hi₂, h₁₂⟩ := Finset.one_lt_card.mp (by omega : 1 < nz.card)
  have hcard_erase : 0 < ((nz.erase i₁).erase i₂).card := by
    have hi₂_mem : i₂ ∈ nz.erase i₁ := Finset.mem_erase.mpr ⟨h₁₂.symm, hi₂⟩
    rw [Finset.card_erase_of_mem hi₂_mem, Finset.card_erase_of_mem hi₁]; omega
  obtain ⟨i₃, hi₃_er⟩ := Finset.card_pos.mp hcard_erase
  obtain ⟨h₃₂, hi₃_er₁⟩ := Finset.mem_erase.mp hi₃_er
  obtain ⟨h₃₁, hi₃⟩ := Finset.mem_erase.mp hi₃_er₁
  have hx₁ : S[i₁] ∈ unitSet p := (mem_unitSet_prime_iff hp).mpr (Finset.mem_filter.mp hi₁).2
  have hx₂ : S[i₂] ∈ unitSet p := (mem_unitSet_prime_iff hp).mpr (Finset.mem_filter.mp hi₂).2
  have hx₃ : S[i₃] ∈ unitSet p := (mem_unitSet_prime_iff hp).mpr (Finset.mem_filter.mp hi₃).2
  choose u₀ hu₀_unit hu₀_leg using fun i ↦ exists_mem_unitSet_legendreSym_eq p hodd (hε i)
  let cosetOf : Fin S.length → Set (ZMod p) := fun i ↦
    if ε i * legendreSym p (S[i].val : ℤ) = 1 then unitSquareSet p else quadNonresidueSet p
  have hcoset_or : ∀ i, cosetOf i = unitSquareSet p ∨ cosetOf i = quadNonresidueSet p := fun i ↦ by
    dsimp only [cosetOf]; split_ifs <;> [exact Or.inl rfl; exact Or.inr rfl]
  have hcoset_spec : ∀ {i : Fin S.length} {v : ZMod p}, S[i] ∈ unitSet p → v ∈ cosetOf i →
      v ∈ unitSet p ∧ legendreSym p (v.val : ℤ) = ε i * legendreSym p (S[i].val : ℤ) := by
    intro i v hxi hv
    have hx0 : ((S[i].val : ℤ) : ZMod p) ≠ 0 := by simpa using (mem_unitSet_prime_iff hp).mp hxi
    have hprod_pm : ε i * legendreSym p (S[i].val : ℤ) = 1 ∨
        ε i * legendreSym p (S[i].val : ℤ) = -1 := by
      rcases hε i with h1 | h1 <;> rcases legendreSym.eq_one_or_neg_one p hx0 with h2 | h2 <;>
        rw [h1, h2] <;> decide
    dsimp only [cosetOf] at hv; split_ifs at hv with h1
    · exact ⟨unitSquareSet_subset_unitSet p hv,
        ((mem_unitSquareSet_prime_iff_legendreSym p).mp hv).trans h1.symm⟩
    · exact ⟨quadNonresidueSet_subset_unitSet p hv,
        ((mem_quadNonresidueSet_prime_iff_legendreSym p).mp hv).trans
          (hprod_pm.resolve_left h1).symm⟩
  let rem := ((Finset.univ.erase i₁).erase i₂).erase i₃
  let rest : ZMod p := ∑ i ∈ rem, u₀ i • S[i]
  have hcov : -rest ∈ cosetOf i₁ + cosetOf i₂ + cosetOf i₃ := by
    rw [three_coset_add_eq_univ hp hp7 (hcoset_or i₁) (hcoset_or i₂) (hcoset_or i₃)]
    exact Set.mem_univ _
  obtain ⟨v₁₂, hv₁₂, v₃, hv₃, hv₁₂₃⟩ := Set.mem_add.mp hcov
  obtain ⟨v₁, hv₁, v₂, hv₂, rfl⟩ := Set.mem_add.mp hv₁₂
  obtain ⟨hv₁_u, hv₁_l⟩ := hcoset_spec hx₁ hv₁
  obtain ⟨hv₂_u, hv₂_l⟩ := hcoset_spec hx₂ hv₂
  obtain ⟨hv₃_u, hv₃_l⟩ := hcoset_spec hx₃ hv₃
  let u : Fin S.length → ZMod p := fun i ↦
    if i = i₁ then v₁ * S[i₁]⁻¹ else if i = i₂ then v₂ * S[i₂]⁻¹
    else if i = i₃ then v₃ * S[i₃]⁻¹ else u₀ i
  have hleg_cancel : ∀ {i : Fin S.length} {v : ZMod p}, S[i] ∈ unitSet p →
      legendreSym p (v.val : ℤ) = ε i * legendreSym p (S[i].val : ℤ) →
      legendreSym p ((v * S[i]⁻¹).val : ℤ) = ε i := by
    intro i v hxi hvl
    have hx0 : ((S[i].val : ℤ) : ZMod p) ≠ 0 := by simpa using (mem_unitSet_prime_iff hp).mp hxi
    rw [legendreSym_val_mul, legendreSym_val_inv p hxi, hvl, mul_assoc, ← sq,
      legendreSym.sq_one p hx0, mul_one]
  refine ⟨u, fun i ↦ ?_, fun i ↦ ?_, ?_⟩
  · dsimp only [u]
    by_cases h1 : i = i₁
    · subst h1; simp only [↓reduceIte]; exact mul_mem_unitSet hv₁_u (inv_mem_unitSet hx₁)
    · by_cases h2 : i = i₂
      · subst h2; simp only [h1, ↓reduceIte]; exact mul_mem_unitSet hv₂_u (inv_mem_unitSet hx₂)
      · by_cases h3' : i = i₃
        · subst h3'; simp only [h1, h2, ↓reduceIte]
          exact mul_mem_unitSet hv₃_u (inv_mem_unitSet hx₃)
        · simp only [h1, h2, h3', ↓reduceIte]; exact hu₀_unit i
  · dsimp only [u]
    by_cases h1 : i = i₁
    · subst h1; simp only [↓reduceIte]; exact hleg_cancel hx₁ hv₁_l
    · by_cases h2 : i = i₂
      · subst h2; simp only [h1, ↓reduceIte]; exact hleg_cancel hx₂ hv₂_l
      · by_cases h3' : i = i₃
        · subst h3'; simp only [h1, h2, ↓reduceIte]; exact hleg_cancel hx₃ hv₃_l
        · simp only [h1, h2, h3', ↓reduceIte]; exact hu₀_leg i
  · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₁),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨h₁₂.symm, Finset.mem_univ i₂⟩),
      ← Finset.add_sum_erase _ _
        (Finset.mem_erase.mpr ⟨h₃₂, Finset.mem_erase.mpr ⟨h₃₁, Finset.mem_univ i₃⟩⟩)]
    have ht₁ : u i₁ • S[i₁] = v₁ := by
      simp only [u, ↓reduceIte, smul_eq_mul, mul_assoc, inv_mul_of_mem_unitSet hx₁, mul_one]
    have ht₂ : u i₂ • S[i₂] = v₂ := by
      simp only [u, h₁₂.symm, ↓reduceIte, smul_eq_mul, mul_assoc, inv_mul_of_mem_unitSet hx₂,
        mul_one]
    have ht₃ : u i₃ • S[i₃] = v₃ := by
      simp only [u, h₃₁, h₃₂, ↓reduceIte, smul_eq_mul, mul_assoc, inv_mul_of_mem_unitSet hx₃,
        mul_one]
    have hrem_eq : ∑ i ∈ rem, u i • S[i] = rest := Finset.sum_congr rfl fun i hi ↦ by
      obtain ⟨hi₃', hi'⟩ := Finset.mem_erase.mp hi
      obtain ⟨hi₂', hi''⟩ := Finset.mem_erase.mp hi'
      simp [u, (Finset.mem_erase.mp hi'').1, hi₂', hi₃']
    rw [ht₁, ht₂, ht₃, hrem_eq, ← add_assoc, ← add_assoc, hv₁₂₃, neg_add_cancel]

/-- Prescribed Legendre-symbol zero-sum weights (`List.filter` form): for every prime $p \ge 7$,
sequence $S$ in $\mathbb{Z}/p\mathbb{Z}$ with at least three nonzero entries, and signs
$\varepsilon_i \in \{1, -1\}$, there exist unit weights $u_i \in U(p)$ satisfying
$\left(\frac{u_i}{p}\right) = \varepsilon_i$ for all $i$ and $\sum_i u_i \cdot S[i] = 0$. -/
theorem exists_unitSet_weights_legendreSym_eq_and_sum_eq_zero {p : ℕ} [Fact p.Prime] (hp7 : 7 ≤ p)
    {S : List (ZMod p)} (h3 : 3 ≤ (S.filter (· ≠ 0)).length) {ε : Fin S.length → ℤ}
    (hε : ∀ i, ε i = 1 ∨ ε i = -1) :
    ∃ u : Fin S.length → ZMod p,
      (∀ i, u i ∈ unitSet p) ∧
      (∀ i, legendreSym p ((u i).val : ℤ) = ε i) ∧
      ∑ i : Fin S.length, u i • S[i] = 0 := by
  refine exists_unitSet_weights_legendreSym_eq_and_sum_eq_zero_of_card_filter hp7 ?_ hε
  rwa [card_filter_fin_getElem_eq_length_filter (fun x : ZMod p ↦ x ≠ 0) S]

/-- `Finset.card` form: for every prime $p \ge 7$, any sequence $S$ in $\mathbb{Z}/p\mathbb{Z}$
with at least three nonzero entries is a $Q_p$-weighted zero-sum sequence. -/
theorem isWeightedZeroSumSeq_unitSquareSet_of_three_ne_zero_card {p : ℕ} (hp : p.Prime)
    (hp7 : 7 ≤ p) {S : List (ZMod p)}
    (h3 : 3 ≤ (Finset.univ.filter fun i : Fin S.length ↦ S[i] ≠ 0).card) :
    AddCommMonoid.IsWeightedZeroSumSeq (unitSquareSet p) S := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨i₀, -⟩ := Finset.card_pos.mp (by omega : 0 <
    (Finset.univ.filter fun i : Fin S.length ↦ S[i] ≠ 0).card)
  obtain ⟨u, -, hleg, hsum⟩ :=
    exists_unitSet_weights_legendreSym_eq_and_sum_eq_zero_of_card_filter hp7 h3
      (ε := fun _ ↦ 1) (fun _ ↦ Or.inl rfl)
  exact AddCommMonoid.isWeightedZeroSumSeq_iff_fin.mpr
    ⟨List.ne_nil_of_length_pos (Nat.zero_lt_of_lt i₀.isLt), u,
      fun i ↦ (mem_unitSquareSet_prime_iff_legendreSym p).mpr (hleg i), hsum⟩

/-- For every prime $p \ge 7$, any sequence $S$ in $\mathbb{Z}/p\mathbb{Z}$ with at least three
nonzero entries is a $Q_p$-weighted zero-sum sequence. -/
theorem isWeightedZeroSumSeq_unitSquareSet_of_three_ne_zero {p : ℕ} (hp : p.Prime) (hp7 : 7 ≤ p)
    {S : List (ZMod p)} (h3 : 3 ≤ (S.filter (· ≠ 0)).length) :
    AddCommMonoid.IsWeightedZeroSumSeq (unitSquareSet p) S := by
  refine isWeightedZeroSumSeq_unitSquareSet_of_three_ne_zero_card hp hp7 ?_
  rwa [card_filter_fin_getElem_eq_length_filter (fun x : ZMod p ↦ x ≠ 0) S]

private lemma eq_one_of_mem_unitSquareSet_three {a : ZMod 3} (ha : a ∈ unitSquareSet 3) : a = 1 :=
  (by decide : ∀ x : ZMod 3, IsUnit x ∧ IsSquare x → x = 1) a
    (mem_unitSquareSet_iff_isUnit_and_isSquare.mp ha)

private lemma eq_one_or_four_of_mem_unitSquareSet_five {a : ZMod 5} (ha : a ∈ unitSquareSet 5) :
    a = 1 ∨ a = 4 :=
  (by decide : ∀ x : ZMod 5, IsUnit x ∧ IsSquare x → x = 1 ∨ x = 4) a
    (mem_unitSquareSet_iff_isUnit_and_isSquare.mp ha)

/-- Sharpness of $p \ge 7$ in `ZMod.three_coset_add_eq_univ` at $p = 3$:
$Q_3 + Q_3 + Q_3 \ne \mathbb{Z}/3\mathbb{Z}$. -/
theorem unitSquareSet_three_add_three_ne_univ :
    unitSquareSet 3 + unitSquareSet 3 + unitSquareSet 3 ≠ Set.univ := by
  intro heq
  obtain ⟨xy, hxy, a₃, ha₃, hsum⟩ := Set.mem_add.mp (heq ▸ Set.mem_univ (1 : ZMod 3))
  obtain ⟨a₁, ha₁, a₂, ha₂, rfl⟩ := Set.mem_add.mp hxy
  rw [eq_one_of_mem_unitSquareSet_three ha₁, eq_one_of_mem_unitSquareSet_three ha₂,
    eq_one_of_mem_unitSquareSet_three ha₃] at hsum
  exact absurd hsum (by decide)

/-- Sharpness of $p \ge 7$ in `ZMod.three_coset_add_eq_univ` at $p = 5$:
$Q_5 + Q_5 + Q_5 \ne \mathbb{Z}/5\mathbb{Z}$ since $0 \notin Q_5 + Q_5 + Q_5$. -/
theorem unitSquareSet_five_add_three_ne_univ :
    unitSquareSet 5 + unitSquareSet 5 + unitSquareSet 5 ≠ Set.univ := by
  intro heq
  obtain ⟨xy, hxy, a₃, ha₃, hsum⟩ := Set.mem_add.mp (heq ▸ Set.mem_univ (0 : ZMod 5))
  obtain ⟨a₁, ha₁, a₂, ha₂, rfl⟩ := Set.mem_add.mp hxy
  rcases eq_one_or_four_of_mem_unitSquareSet_five ha₁ with rfl | rfl <;>
    rcases eq_one_or_four_of_mem_unitSquareSet_five ha₂ with rfl | rfl <;>
    rcases eq_one_or_four_of_mem_unitSquareSet_five ha₃ with rfl | rfl <;>
    exact absurd hsum (by decide)

/-- Sharpness of $p \ge 7$ in `ZMod.isWeightedZeroSumSeq_unitSquareSet_of_three_ne_zero` at
$p = 3$: the sequence $[1, 1, 2]$ in $\mathbb{Z}/3\mathbb{Z}$ has three nonzero entries yet is not
$Q_3$-weighted zero-sum. -/
theorem not_isWeightedZeroSumSeq_unitSquareSet_three_triple :
    ¬ AddCommMonoid.IsWeightedZeroSumSeq (unitSquareSet 3) ([1, 1, 2] : List (ZMod 3)) := by
  rw [AddCommMonoid.isWeightedZeroSumSeq_triple_iff]
  rintro ⟨a₁, ha₁, a₂, ha₂, a₃, ha₃, hsum⟩
  rw [eq_one_of_mem_unitSquareSet_three ha₁, eq_one_of_mem_unitSquareSet_three ha₂,
    eq_one_of_mem_unitSquareSet_three ha₃] at hsum
  exact absurd hsum (by decide)

/-- Sharpness of $p \ge 7$ in `ZMod.isWeightedZeroSumSeq_unitSquareSet_of_three_ne_zero` at
$p = 5$: the sequence $[1, 1, 1]$ in $\mathbb{Z}/5\mathbb{Z}$ has three nonzero entries yet is not
$Q_5$-weighted zero-sum. -/
theorem not_isWeightedZeroSumSeq_unitSquareSet_five_triple :
    ¬ AddCommMonoid.IsWeightedZeroSumSeq (unitSquareSet 5) ([1, 1, 1] : List (ZMod 5)) := by
  rw [AddCommMonoid.isWeightedZeroSumSeq_triple_iff]
  rintro ⟨a₁, ha₁, a₂, ha₂, a₃, ha₃, hsum⟩
  rcases eq_one_or_four_of_mem_unitSquareSet_five ha₁ with rfl | rfl <;>
    rcases eq_one_or_four_of_mem_unitSquareSet_five ha₂ with rfl | rfl <;>
    rcases eq_one_or_four_of_mem_unitSquareSet_five ha₃ with rfl | rfl <;>
    exact absurd hsum (by decide)

/-! ### 3. Quadratic-residue zero-sum constants modulo odd primes -/

/-- Avoidance criterion for a pair $[x_1, x_2]$ in $\mathbb{Z}/p\mathbb{Z}$ ($p$ prime) with
respect to $Q_p$-weighted zero-sum subsequences. -/
theorem not_hasWeightedZeroSumSubseq_unitSquareSet_pair_iff {p : ℕ} (hp : p.Prime)
    {x₁ x₂ : ZMod p} :
    ¬ AddCommMonoid.HasWeightedZeroSumSubseq (unitSquareSet p) [x₁, x₂] ↔
      x₁ ∈ unitSet p ∧ x₂ ∈ unitSet p ∧ -x₂ * x₁⁻¹ ∈ quadNonresidueSet p := by
  have : Fact p.Prime := ⟨hp⟩
  rw [hasWeightedZeroSumSubseq_pair_iff]
  have hsing : ∀ x : ZMod p, (¬ ∃ a ∈ unitSquareSet p, a • x = 0) ↔ x ∈ unitSet p := fun x ↦ by
    rw [mem_unitSet_prime_iff hp]
    refine ⟨fun h hx0 ↦ h ⟨1, one_mem_unitSquareSet p, by simp [hx0]⟩, fun hx0 ⟨a, ha, hax⟩ ↦ ?_⟩
    exact mul_ne_zero ((mem_unitSet_prime_iff hp).mp (unitSquareSet_subset_unitSet p ha)) hx0
      (by simpa [smul_eq_mul] using hax)
  rw [not_or, not_or, hsing x₁, hsing x₂]
  refine and_congr_right fun hx₁ ↦ and_congr_right fun hx₂ ↦ ?_
  have hquot_unit := mul_mem_unitSet (neg_mem_unitSet_iff.mpr hx₂) (inv_mem_unitSet hx₁)
  rw [mem_quadNonresidueSet_iff, iff_of_true hquot_unit trivial, true_and,
    AddCommMonoid.isWeightedZeroSumSeq_pair_iff]
  refine not_congr ⟨?_, fun hsq ↦ ⟨-x₂ * x₁⁻¹, hsq, 1, one_mem_unitSquareSet p,
    by simp only [smul_eq_mul, mul_assoc, inv_mul_of_mem_unitSet hx₁, mul_one, one_mul,
      neg_add_cancel]⟩⟩
  rintro ⟨a₁, ha₁, a₂, ha₂, hsum⟩
  have h1 : a₁ * x₁ = a₂ * (-x₂) := by simpa [smul_eq_mul, add_eq_zero_iff_eq_neg] using hsum
  have heq : -x₂ * x₁⁻¹ = a₂⁻¹ * a₁ := calc
    -x₂ * x₁⁻¹ = a₂⁻¹ * (a₂ * (-x₂)) * x₁⁻¹ := by
      rw [← mul_assoc, inv_mul_of_mem_unitSet (unitSquareSet_subset_unitSet p ha₂), one_mul]
    _ = a₂⁻¹ * a₁ * (x₁ * x₁⁻¹) := by rw [← h1]; ring
    _ = a₂⁻¹ * a₁ := by rw [mul_inv_of_mem_unitSet hx₁, mul_one]
  exact heq ▸ mul_mem_unitSquareSet (inv_mem_unitSquareSet ha₂) ha₁

/-- Avoidance criterion for a pair $[x_1, x_2]$ in $\mathbb{Z}/p\mathbb{Z}$ ($p$ prime) with
respect to $Q_p$-weighted zero-sum infixes. -/
theorem not_hasWeightedZeroSumInfix_unitSquareSet_pair_iff {p : ℕ} (hp : p.Prime)
    {x₁ x₂ : ZMod p} :
    ¬ AddCommMonoid.HasWeightedZeroSumInfix (unitSquareSet p) [x₁, x₂] ↔
      x₁ ∈ unitSet p ∧ x₂ ∈ unitSet p ∧ -x₂ * x₁⁻¹ ∈ quadNonresidueSet p := by
  rw [hasWeightedZeroSumInfix_pair_iff, ← hasWeightedZeroSumSubseq_pair_iff,
    not_hasWeightedZeroSumSubseq_unitSquareSet_pair_iff hp]

private lemma opposite_coset_of_quot_mem_quadNonresidueSet {p : ℕ} (hp : p.Prime) {x y : ZMod p}
    (hx : x ∈ unitSet p) (hquot : y * x⁻¹ ∈ quadNonresidueSet p) :
    (x ∈ unitSquareSet p ∧ y ∈ quadNonresidueSet p) ∨
      (x ∈ quadNonresidueSet p ∧ y ∈ unitSquareSet p) := by
  rcases (unitSquareSet_union_quadNonresidueSet p) ▸ hx with hxQ | hxN
  · have hy := mul_mem_quadNonresidueSet_of_quadNonresidue_of_unitSquare hp hquot hxQ
    rw [mul_assoc, inv_mul_of_mem_unitSet hx, mul_one] at hy
    exact Or.inl ⟨hxQ, hy⟩
  · have hy := mul_mem_unitSquareSet_of_quadNonresidue hp hquot hxN
    rw [mul_assoc, inv_mul_of_mem_unitSet hx, mul_one] at hy
    exact Or.inr ⟨hxN, hy⟩

private lemma weightedConsecZeroSumConst_unitSquareSet_five_le_three :
    AddCommMonoid.weightedConsecZeroSumConst (ZMod 5) (unitSquareSet 5) ≤ 3 := by
  have hp5 : Nat.Prime 5 := by decide
  have hodd5 : Odd 5 := ⟨2, rfl⟩
  refine (AddCommMonoid.weightedConsecZeroSumConst_le_iff (unitSquareSet_nonempty 5)
    (by decide : 0 < 3)).mpr fun S hlen ↦ ?_
  obtain ⟨x₁, x₂, x₃, rfl⟩ := List.length_eq_three.mp hlen
  by_cases h0 : (0 : ZMod 5) ∈ ([x₁, x₂, x₃] : List (ZMod 5))
  · exact AddCommMonoid.hasWeightedZeroSumInfix_of_zero_mem (unitSquareSet_nonempty 5) h0
  by_cases h12 : AddCommMonoid.HasWeightedZeroSumInfix (unitSquareSet 5) [x₁, x₂]
  · exact h12.append_right [x₃]
  obtain ⟨hx₁, _, hquot⟩ := (not_hasWeightedZeroSumInfix_unitSquareSet_pair_iff hp5).mp h12
  have hx₃ : x₃ ∈ unitSet 5 := (mem_unitSet_prime_iff hp5).mpr fun hx₃0 ↦ h0 (by simp [hx₃0])
  rw [neg_mul] at hquot
  have hquot' := (neg_mem_quadNonresidueSet_prime_iff_of_mod_four_eq_one hp5 hodd5 rfl).mp hquot
  have hdiff := opposite_coset_of_quot_mem_quadNonresidueSet hp5 hx₁ hquot'
  have h2N : (2 : ZMod 5) ∈ quadNonresidueSet 5 := by
    rw [mem_quadNonresidueSet_iff, mem_unitSet_iff, mem_unitSquareSet_iff_isUnit_and_isSquare]
    decide
  have h3N : (3 : ZMod 5) ∈ quadNonresidueSet 5 := by
    rw [mem_quadNonresidueSet_iff, mem_unitSet_iff, mem_unitSquareSet_iff_isUnit_and_isSquare]
    decide
  have h1Q : (1 : ZMod 5) ∈ unitSquareSet 5 := one_mem_unitSquareSet 5
  have hmk : ∀ {y t : ZMod 5},
      ((y ∈ unitSquareSet 5 ∧ t ∈ unitSquareSet 5) ∨
        (y ∈ quadNonresidueSet 5 ∧ t ∈ quadNonresidueSet 5)) →
      ∃ a ∈ unitSquareSet 5, a * y = t := by
    rintro y t (⟨hy, ht⟩ | ⟨hy, ht⟩)
    · rwa [← image_mul_unitSquareSet_of_mem_unitSquareSet hy] at ht
    · rwa [← image_mul_unitSquareSet_of_mem_quadNonresidueSet hp5 hy] at ht
  have hmk3 : ∀ {t₁ t₂ t₃ : ZMod 5},
      ((x₁ ∈ unitSquareSet 5 ∧ t₁ ∈ unitSquareSet 5) ∨
        (x₁ ∈ quadNonresidueSet 5 ∧ t₁ ∈ quadNonresidueSet 5)) →
      ((x₂ ∈ unitSquareSet 5 ∧ t₂ ∈ unitSquareSet 5) ∨
        (x₂ ∈ quadNonresidueSet 5 ∧ t₂ ∈ quadNonresidueSet 5)) →
      ((x₃ ∈ unitSquareSet 5 ∧ t₃ ∈ unitSquareSet 5) ∨
        (x₃ ∈ quadNonresidueSet 5 ∧ t₃ ∈ quadNonresidueSet 5)) →
      t₁ + t₂ + t₃ = 0 →
      AddCommMonoid.HasWeightedZeroSumInfix (unitSquareSet 5) [x₁, x₂, x₃] := by
    intro t₁ t₂ t₃ h₁ h₂ h₃ ht
    obtain ⟨a₁, ha₁, he₁⟩ := hmk h₁
    obtain ⟨a₂, ha₂, he₂⟩ := hmk h₂
    obtain ⟨a₃, ha₃, he₃⟩ := hmk h₃
    exact (AddCommMonoid.isWeightedZeroSumSeq_triple_iff.mpr
      ⟨a₁, ha₁, a₂, ha₂, a₃, ha₃, by simpa [smul_eq_mul, he₁, he₂, he₃] using ht⟩
      ).hasWeightedZeroSumInfix
  rcases hdiff with ⟨hx₁Q, hx₂N⟩ | ⟨hx₁N, hx₂Q⟩ <;>
    rcases (unitSquareSet_union_quadNonresidueSet 5) ▸ hx₃ with hx₃Q | hx₃N
  · exact hmk3 (Or.inl ⟨hx₁Q, h1Q⟩) (Or.inr ⟨hx₂N, h3N⟩) (Or.inl ⟨hx₃Q, h1Q⟩) (by decide)
  · exact hmk3 (Or.inl ⟨hx₁Q, h1Q⟩) (Or.inr ⟨hx₂N, h2N⟩) (Or.inr ⟨hx₃N, h2N⟩) (by decide)
  · exact hmk3 (Or.inr ⟨hx₁N, h3N⟩) (Or.inl ⟨hx₂Q, h1Q⟩) (Or.inl ⟨hx₃Q, h1Q⟩) (by decide)
  · exact hmk3 (Or.inr ⟨hx₁N, h2N⟩) (Or.inl ⟨hx₂Q, h1Q⟩) (Or.inr ⟨hx₃N, h2N⟩) (by decide)

private lemma weightedConsecZeroSumConst_unitSquareSet_prime_le_three {p : ℕ} (hp : p.Prime)
    (hodd : Odd p) : AddCommMonoid.weightedConsecZeroSumConst (ZMod p) (unitSquareSet p) ≤ 3 := by
  have hp_ge_two := hp.two_le
  rcases (by obtain ⟨k, rfl⟩ := hodd; omega : p = 3 ∨ p = 5 ∨ 7 ≤ p) with rfl | rfl | hp7
  · exact (AddCommMonoid.weightedConsecZeroSumConst_le_card (ZMod 3)
      (unitSquareSet_nonempty 3)).trans_eq (Nat.card_zmod 3)
  · exact weightedConsecZeroSumConst_unitSquareSet_five_le_three
  · have : Fact p.Prime := ⟨hp⟩
    refine (AddCommMonoid.weightedConsecZeroSumConst_le_iff (unitSquareSet_nonempty p)
      (by decide : 0 < 3)).mpr fun S hlen ↦ ?_
    by_cases h0 : (0 : ZMod p) ∈ S
    · exact AddCommMonoid.hasWeightedZeroSumInfix_of_zero_mem (unitSquareSet_nonempty p) h0
    · have hfilt : S.filter (· ≠ 0) = S :=
        List.filter_eq_self.mpr fun x hx ↦ decide_eq_true fun hx0 ↦ h0 (hx0 ▸ hx)
      exact (isWeightedZeroSumSeq_unitSquareSet_of_three_ne_zero hp hp7
        (by rw [hfilt, hlen])).hasWeightedZeroSumInfix

private lemma three_le_weightedDavenportConst_unitSquareSet_prime {p : ℕ} (hp : p.Prime)
    (hodd : Odd p) : 3 ≤ AddCommMonoid.weightedDavenportConst (ZMod p) (unitSquareSet p) := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨z, hz⟩ := quadNonresidueSet_prime_nonempty hp hodd
  have hlt : 2 < AddCommMonoid.weightedDavenportConst (ZMod p) (unitSquareSet p) :=
    (AddCommMonoid.lt_weightedDavenportConst_iff (unitSquareSet_nonempty p)).mpr
      ⟨[1, -z], rfl, (not_hasWeightedZeroSumSubseq_unitSquareSet_pair_iff hp).mpr
        ⟨one_mem_unitSet p, neg_mem_unitSet_iff.mpr (quadNonresidueSet_subset_unitSet p hz),
          by simpa using hz⟩⟩
  omega

/-- For every odd prime $p$, the quadratic-residue Davenport constant equals $3$:
$D_{Q_p}(\mathbb{Z}/p\mathbb{Z}) = 3$. -/
theorem weightedDavenportConst_unitSquareSet_prime {p : ℕ} (hp : p.Prime) (hodd : Odd p) :
    AddCommMonoid.weightedDavenportConst (ZMod p) (unitSquareSet p) = 3 := by
  have : Fact p.Prime := ⟨hp⟩
  exact le_antisymm
    ((AddCommMonoid.weightedDavenportConst_le_weightedConsecZeroSumConst (ZMod p)
      (unitSquareSet_nonempty p)).trans
      (weightedConsecZeroSumConst_unitSquareSet_prime_le_three hp hodd))
    (three_le_weightedDavenportConst_unitSquareSet_prime hp hodd)

/-- For every odd prime $p$, the quadratic-residue consecutive zero-sum constant equals $3$:
$C_{Q_p}(\mathbb{Z}/p\mathbb{Z}) = 3$. -/
theorem weightedConsecZeroSumConst_unitSquareSet_prime {p : ℕ} (hp : p.Prime) (hodd : Odd p) :
    AddCommMonoid.weightedConsecZeroSumConst (ZMod p) (unitSquareSet p) = 3 := by
  have : Fact p.Prime := ⟨hp⟩
  exact le_antisymm
    (weightedConsecZeroSumConst_unitSquareSet_prime_le_three hp hodd)
    ((weightedDavenportConst_unitSquareSet_prime hp hodd).symm.trans_le
      (AddCommMonoid.weightedDavenportConst_le_weightedConsecZeroSumConst (ZMod p)
        (unitSquareSet_nonempty p)))

/-! ### 4. Characterization of quadratic-residue extremal sequences -/

/-- Modulo any odd prime $p$, $D$-extremal and $C$-extremal sequences for $Q_p$ coincide. -/
theorem isDExtremalSeq_unitSquareSet_prime_iff_isCExtremalSeq {p : ℕ} (hp : p.Prime)
    (hodd : Odd p) {S : List (ZMod p)} :
    AddCommMonoid.IsDExtremalSeq (unitSquareSet p) S ↔
      AddCommMonoid.IsCExtremalSeq (unitSquareSet p) S := by
  rw [AddCommMonoid.isDExtremalSeq_iff, AddCommMonoid.isCExtremalSeq_iff,
    weightedDavenportConst_unitSquareSet_prime hp hodd,
    weightedConsecZeroSumConst_unitSquareSet_prime hp hodd]
  refine and_congr_right fun hlen ↦ ?_
  obtain ⟨x₁, x₂, rfl⟩ := List.length_eq_two.mp (by omega : S.length = 2)
  rw [hasWeightedZeroSumSubseq_pair_iff, hasWeightedZeroSumInfix_pair_iff]

/-- Quotient characterization of $D$-extremal sequences for $Q_p$ ($p$ odd prime): $S$ is
$D$-extremal if and only if $S = [x_1, x_2]$ with $x_1, x_2 \in U(p)$ and
$-x_2 x_1^{-1} \in U(p) \setminus Q_p$. -/
theorem isDExtremalSeq_unitSquareSet_prime_iff_neg_mul_inv {p : ℕ} (hp : p.Prime) (hodd : Odd p)
    {S : List (ZMod p)} :
    AddCommMonoid.IsDExtremalSeq (unitSquareSet p) S ↔
      ∃ x₁ ∈ unitSet p, ∃ x₂ ∈ unitSet p, S = [x₁, x₂] ∧ -x₂ * x₁⁻¹ ∈ quadNonresidueSet p := by
  rw [AddCommMonoid.isDExtremalSeq_iff, weightedDavenportConst_unitSquareSet_prime hp hodd]
  refine ⟨?_, fun ⟨x₁, hx₁, x₂, hx₂, hS, hquot⟩ ↦
    hS ▸ ⟨rfl, (not_hasWeightedZeroSumSubseq_unitSquareSet_pair_iff hp).mpr ⟨hx₁, hx₂, hquot⟩⟩⟩
  rintro ⟨hlen, hnot⟩
  obtain ⟨x₁, x₂, rfl⟩ := List.length_eq_two.mp (by omega : S.length = 2)
  obtain ⟨hx₁, hx₂, hquot⟩ := (not_hasWeightedZeroSumSubseq_unitSquareSet_pair_iff hp).mp hnot
  exact ⟨x₁, hx₁, x₂, hx₂, rfl, hquot⟩

/-- Quotient characterization of $C$-extremal sequences for $Q_p$ ($p$ odd prime). -/
theorem isCExtremalSeq_unitSquareSet_prime_iff_neg_mul_inv {p : ℕ} (hp : p.Prime) (hodd : Odd p)
    {S : List (ZMod p)} :
    AddCommMonoid.IsCExtremalSeq (unitSquareSet p) S ↔
      ∃ x₁ ∈ unitSet p, ∃ x₂ ∈ unitSet p, S = [x₁, x₂] ∧ -x₂ * x₁⁻¹ ∈ quadNonresidueSet p := by
  rw [← isDExtremalSeq_unitSquareSet_prime_iff_isCExtremalSeq hp hodd,
    isDExtremalSeq_unitSquareSet_prime_iff_neg_mul_inv hp hodd]

/-- Opposite-coset characterization of $D$-extremal sequences for $Q_p$ ($p$ odd prime): $S$ is
$D$-extremal if and only if $S = [x_1, x_2]$ where one of $x_1, -x_2$ lies in $Q_p$ and the other
lies in $U(p) \setminus Q_p$. -/
theorem isDExtremalSeq_unitSquareSet_prime_iff_opposite {p : ℕ} (hp : p.Prime) (hodd : Odd p)
    {S : List (ZMod p)} :
    AddCommMonoid.IsDExtremalSeq (unitSquareSet p) S ↔
      ∃ x₁ x₂ : ZMod p, S = [x₁, x₂] ∧
        ((x₁ ∈ unitSquareSet p ∧ -x₂ ∈ quadNonresidueSet p) ∨
          (x₁ ∈ quadNonresidueSet p ∧ -x₂ ∈ unitSquareSet p)) := by
  rw [isDExtremalSeq_unitSquareSet_prime_iff_neg_mul_inv hp hodd]
  refine ⟨fun ⟨x₁, hx₁, x₂, _, hS, hquot⟩ ↦
    ⟨x₁, x₂, hS, opposite_coset_of_quot_mem_quadNonresidueSet hp hx₁ hquot⟩, ?_⟩
  rintro ⟨x₁, x₂, rfl, ⟨hx₁Q, hx₂N⟩ | ⟨hx₁N, hx₂Q⟩⟩
  · exact ⟨x₁, unitSquareSet_subset_unitSet p hx₁Q,
      x₂, neg_mem_unitSet_iff.mp (quadNonresidueSet_subset_unitSet p hx₂N), rfl,
      mul_mem_quadNonresidueSet_of_quadNonresidue_of_unitSquare hp hx₂N
        (inv_mem_unitSquareSet hx₁Q)⟩
  · exact ⟨x₁, quadNonresidueSet_subset_unitSet p hx₁N,
      x₂, neg_mem_unitSet_iff.mp (unitSquareSet_subset_unitSet p hx₂Q), rfl,
      mul_mem_quadNonresidueSet_of_unitSquare_of_quadNonresidue hp hx₂Q
        (inv_mem_quadNonresidueSet hx₁N)⟩

/-- Opposite-coset characterization of $C$-extremal sequences for $Q_p$ ($p$ odd prime). -/
theorem isCExtremalSeq_unitSquareSet_prime_iff_opposite {p : ℕ} (hp : p.Prime) (hodd : Odd p)
    {S : List (ZMod p)} :
    AddCommMonoid.IsCExtremalSeq (unitSquareSet p) S ↔
      ∃ x₁ x₂ : ZMod p, S = [x₁, x₂] ∧
        ((x₁ ∈ unitSquareSet p ∧ -x₂ ∈ quadNonresidueSet p) ∨
          (x₁ ∈ quadNonresidueSet p ∧ -x₂ ∈ unitSquareSet p)) := by
  rw [← isDExtremalSeq_unitSquareSet_prime_iff_isCExtremalSeq hp hodd,
    isDExtremalSeq_unitSquareSet_prime_iff_opposite hp hodd]

/-- Modulo an odd prime $p \equiv 1 \pmod 4$, a sequence $S$ in $\mathbb{Z}/p\mathbb{Z}$ is
$D$-extremal for $Q_p$ if and only if $S$ is a permutation of $[z_1, z_2]$ with $z_1 \in Q_p$ and
$z_2 \in U(p) \setminus Q_p$. -/
theorem isDExtremalSeq_unitSquareSet_prime_iff_perm_of_mod_four_eq_one {p : ℕ} (hp : p.Prime)
    (hodd : Odd p) (hp4 : p % 4 = 1) {S : List (ZMod p)} :
    AddCommMonoid.IsDExtremalSeq (unitSquareSet p) S ↔
      ∃ z₁ ∈ unitSquareSet p, ∃ z₂ ∈ quadNonresidueSet p, S.Perm [z₁, z₂] := by
  refine ⟨fun hS ↦ ?_, fun ⟨z₁, hz₁, z₂, hz₂, hpS⟩ ↦ ?_⟩
  · obtain ⟨x₁, x₂, rfl, ⟨hx₁Q, hx₂N⟩ | ⟨hx₁N, hx₂Q⟩⟩ :=
      (isDExtremalSeq_unitSquareSet_prime_iff_opposite hp hodd).mp hS
    · exact ⟨x₁, hx₁Q, x₂,
        (neg_mem_quadNonresidueSet_prime_iff_of_mod_four_eq_one hp hodd hp4).mp hx₂N, .refl _⟩
    · exact ⟨x₂, (neg_mem_unitSquareSet_prime_iff_of_mod_four_eq_one hp hodd hp4).mp hx₂Q,
        x₁, hx₁N, List.Perm.swap x₂ x₁ []⟩
  · rw [hpS.isDExtremalSeq_iff, isDExtremalSeq_unitSquareSet_prime_iff_opposite hp hodd]
    exact ⟨z₁, z₂, rfl, Or.inl ⟨hz₁,
      (neg_mem_quadNonresidueSet_prime_iff_of_mod_four_eq_one hp hodd hp4).mpr hz₂⟩⟩

/-- $C$-extremal twin of `ZMod.isDExtremalSeq_unitSquareSet_prime_iff_perm_of_mod_four_eq_one`. -/
theorem isCExtremalSeq_unitSquareSet_prime_iff_perm_of_mod_four_eq_one {p : ℕ} (hp : p.Prime)
    (hodd : Odd p) (hp4 : p % 4 = 1) {S : List (ZMod p)} :
    AddCommMonoid.IsCExtremalSeq (unitSquareSet p) S ↔
      ∃ z₁ ∈ unitSquareSet p, ∃ z₂ ∈ quadNonresidueSet p, S.Perm [z₁, z₂] := by
  rw [← isDExtremalSeq_unitSquareSet_prime_iff_isCExtremalSeq hp hodd,
    isDExtremalSeq_unitSquareSet_prime_iff_perm_of_mod_four_eq_one hp hodd hp4]

/-- Negated-second-entry permutation characterization of $D$-extremality when
$p \equiv 1 \pmod 4$: $S$ is $D$-extremal for $Q_p$ if and only if $S$ is a permutation of
$[z_1, z_2]$ with $z_1 \in Q_p$ and $-z_2 \in U(p) \setminus Q_p$. -/
theorem isDExtremalSeq_unitSquareSet_prime_iff_perm_neg_of_mod_four_eq_one {p : ℕ} (hp : p.Prime)
    (hodd : Odd p) (hp4 : p % 4 = 1) {S : List (ZMod p)} :
    AddCommMonoid.IsDExtremalSeq (unitSquareSet p) S ↔
      ∃ z₁ ∈ unitSquareSet p, ∃ z₂ : ZMod p, -z₂ ∈ quadNonresidueSet p ∧ S.Perm [z₁, z₂] := by
  rw [isDExtremalSeq_unitSquareSet_prime_iff_perm_of_mod_four_eq_one hp hodd hp4]
  refine exists_congr fun z₁ ↦ and_congr_right fun _ ↦ exists_congr fun z₂ ↦ ?_
  rw [neg_mem_quadNonresidueSet_prime_iff_of_mod_four_eq_one hp hodd hp4]

/-- $C$-extremal twin of
`ZMod.isDExtremalSeq_unitSquareSet_prime_iff_perm_neg_of_mod_four_eq_one`. -/
theorem isCExtremalSeq_unitSquareSet_prime_iff_perm_neg_of_mod_four_eq_one {p : ℕ} (hp : p.Prime)
    (hodd : Odd p) (hp4 : p % 4 = 1) {S : List (ZMod p)} :
    AddCommMonoid.IsCExtremalSeq (unitSquareSet p) S ↔
      ∃ z₁ ∈ unitSquareSet p, ∃ z₂ : ZMod p, -z₂ ∈ quadNonresidueSet p ∧ S.Perm [z₁, z₂] := by
  rw [← isDExtremalSeq_unitSquareSet_prime_iff_isCExtremalSeq hp hodd,
    isDExtremalSeq_unitSquareSet_prime_iff_perm_neg_of_mod_four_eq_one hp hodd hp4]

/-- Modulo an odd prime $p \equiv 3 \pmod 4$, a sequence $S$ in $\mathbb{Z}/p\mathbb{Z}$ is
$D$-extremal for $Q_p$ if and only if $S = [x_1, x_2]$ with either $x_1, x_2 \in Q_p$ or
$x_1, x_2 \in U(p) \setminus Q_p$. -/
theorem isDExtremalSeq_unitSquareSet_prime_iff_of_mod_four_eq_three {p : ℕ} (hp : p.Prime)
    (hodd : Odd p) (hp4 : p % 4 = 3) {S : List (ZMod p)} :
    AddCommMonoid.IsDExtremalSeq (unitSquareSet p) S ↔
      ∃ x₁ x₂ : ZMod p, S = [x₁, x₂] ∧
        ((x₁ ∈ unitSquareSet p ∧ x₂ ∈ unitSquareSet p) ∨
          (x₁ ∈ quadNonresidueSet p ∧ x₂ ∈ quadNonresidueSet p)) := by
  rw [isDExtremalSeq_unitSquareSet_prime_iff_opposite hp hodd]
  refine exists_congr fun x₁ ↦ exists_congr fun x₂ ↦ and_congr_right fun _ ↦ ?_
  rw [neg_mem_quadNonresidueSet_prime_iff_of_mod_four_eq_three hp hodd hp4,
    neg_mem_unitSquareSet_prime_iff_of_mod_four_eq_three hp hodd hp4]

/-- $C$-extremal twin of `ZMod.isDExtremalSeq_unitSquareSet_prime_iff_of_mod_four_eq_three`. -/
theorem isCExtremalSeq_unitSquareSet_prime_iff_of_mod_four_eq_three {p : ℕ} (hp : p.Prime)
    (hodd : Odd p) (hp4 : p % 4 = 3) {S : List (ZMod p)} :
    AddCommMonoid.IsCExtremalSeq (unitSquareSet p) S ↔
      ∃ x₁ x₂ : ZMod p, S = [x₁, x₂] ∧
        ((x₁ ∈ unitSquareSet p ∧ x₂ ∈ unitSquareSet p) ∨
          (x₁ ∈ quadNonresidueSet p ∧ x₂ ∈ quadNonresidueSet p)) := by
  rw [← isDExtremalSeq_unitSquareSet_prime_iff_isCExtremalSeq hp hodd,
    isDExtremalSeq_unitSquareSet_prime_iff_of_mod_four_eq_three hp hodd hp4]

/-- When $p \equiv 3 \pmod 4$, every pair $[y_1, y_2]$ of quadratic nonresidues is both
$D$-extremal and $C$-extremal for $Q_p$, yet admits no permutation beginning with an element of
$Q_p$. -/
theorem isDExtremalSeq_unitSquareSet_pair_of_quadNonresidue_of_mod_four_eq_three {p : ℕ}
    (hp : p.Prime) (hodd : Odd p) (hp4 : p % 4 = 3) {y₁ y₂ : ZMod p}
    (hy₁ : y₁ ∈ quadNonresidueSet p) (hy₂ : y₂ ∈ quadNonresidueSet p) :
    AddCommMonoid.IsDExtremalSeq (unitSquareSet p) [y₁, y₂] ∧
      AddCommMonoid.IsCExtremalSeq (unitSquareSet p) [y₁, y₂] ∧
      ¬ ∃ z₁ ∈ unitSquareSet p, ∃ z₂ : ZMod p, ([y₁, y₂] : List (ZMod p)).Perm [z₁, z₂] := by
  have hd : AddCommMonoid.IsDExtremalSeq (unitSquareSet p) [y₁, y₂] :=
    (isDExtremalSeq_unitSquareSet_prime_iff_of_mod_four_eq_three hp hodd hp4).mpr
      ⟨y₁, y₂, rfl, Or.inr ⟨hy₁, hy₂⟩⟩
  refine ⟨hd, (isDExtremalSeq_unitSquareSet_prime_iff_isCExtremalSeq hp hodd).mp hd, ?_⟩
  rintro ⟨z₁, hz₁, z₂, hperm⟩
  rcases List.mem_cons.mp (hperm.mem_iff.mpr List.mem_cons_self) with rfl | hmem'
  · exact hy₁.2 hz₁
  · exact (List.mem_singleton.mp hmem' ▸ hy₂).2 hz₁

/-- Concrete $p = 7 \equiv 3 \pmod 4$ witness: the pair $[3, 3]$ in $\mathbb{Z}/7\mathbb{Z}$ is
both $D$-extremal and $C$-extremal for $Q_7$, yet admits no permutation $[y_1, y_2]$ with
$y_1 \in Q_7$. -/
theorem isDExtremalSeq_unitSquareSet_seven_three_three :
    AddCommMonoid.IsDExtremalSeq (unitSquareSet 7) ([3, 3] : List (ZMod 7)) ∧
      AddCommMonoid.IsCExtremalSeq (unitSquareSet 7) ([3, 3] : List (ZMod 7)) ∧
      ¬ ∃ y₁ ∈ unitSquareSet 7, ∃ y₂ : ZMod 7, ([3, 3] : List (ZMod 7)).Perm [y₁, y₂] := by
  have h3 : (3 : ZMod 7) ∈ quadNonresidueSet 7 := by
    rw [mem_quadNonresidueSet_iff, mem_unitSet_iff, mem_unitSquareSet_iff_isUnit_and_isSquare]
    decide
  exact isDExtremalSeq_unitSquareSet_pair_of_quadNonresidue_of_mod_four_eq_three
    (by decide) ⟨3, rfl⟩ rfl h3 h3

end ZMod
