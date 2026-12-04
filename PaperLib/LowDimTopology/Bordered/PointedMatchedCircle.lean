/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import TauCeti.Combinatorics.ChordDiagram
public import TauCeti.LowDimTopology.Bordered.PointedMatchedCircle
public import TauCeti.LowDimTopology.Bordered.StrandsAlgebra.Occupancy
public import TauCeti.LowDimTopology.Bordered.StrandsAlgebra.Opposite

/-!
# Genus, Chord Interleaving, Symmetries, and Reversal Duality of Pointed Matched Circles

This module develops the combinatorial topology and strands-algebraic duality of pointed matched
circles (`TauCeti.PointedMatchedCircle`), bridging `TauCeti.LowDimTopology.Bordered` with the
one-vertex chord diagram theory of `TauCeti.Combinatorics.ChordDiagram` and the matched and
occupancy strands algebras of `TauCeti.LowDimTopology.Bordered.StrandsAlgebra`.

For a pointed matched circle `Z` on `n` points:
1. Since `4 ∣ n` (`TauCeti.PointedMatchedCircle.four_dvd`), its boundary genus `genus Z = n / 4`
   satisfies `4 * genus Z = n` without floor-division truncation, and its finite set `pairs Z` of
   unordered matched pairs has cardinality `#(pairs Z) = 2 * genus Z`, yielding the closed-surface
   ribbon Euler characteristic `1 - #(pairs Z) + 1 = 2 - 2 * genus Z`.
2. Combining the single-boundary condition `orbitCount (finRotate n * Z.matching) ≤ 1` with the
   chord-diagram planarity equality `orbitCount (finRotate n * σ) + orbitCount σ = n + 1` shows
   that `Z.matching` is noncrossing if and only if `n = 0`; consequently every positive-genus
   pointed matched circle admits a strictly interleaved pair of chords `a < b < σ a < σ b`.
3. Pointed matched circles are unique at `n = 0` (`Unique (PointedMatchedCircle 0)`) and `n = 4`,
   whereas `split k ≠ antipodal k` for all `k ≥ 2`, witnessing `Nontrivial (PointedMatchedCircle
   (4 * k))`. Both `split k` and `antipodal k` are orientation self-reversible, while connected sum
   reverses anti-homomorphically.
4. Any two matchings `M : α → β` and `M' : α → γ` with identical kernel (`M x = M y ↔ M' x = M' y`)
   have identical matched subalgebras, occupancy summands, and units, inducing canonical `R`-algebra
   isomorphisms `matchedKernelAlgEquiv` and `matchedSummandKernelAlgEquiv` compatible with the
   differential. Composing half-turn strand rotation with kernel invariance between `Z.pair ∘
   Fin.rev` and `Z.reverse.pair` yields canonical differential-preserving `R`-algebra isomorphisms
   `A(Z) ≃ₐ[R] A(-Z)ᵐᵒᵖ` on both the full matched algebra and each `k`-strand occupancy summand.

All results are proved unconditionally under standard Lean axioms.

## Main definitions

* `PaperLib.PointedMatchedCircle.genus`: the surface genus `n / 4` of `Z : PointedMatchedCircle n`.
* `PaperLib.PointedMatchedCircle.congr`: relabelling equivalence `PointedMatchedCircle m ≃
  PointedMatchedCircle n` across `m = n`.
* `PaperLib.PointedMatchedCircle.pairs`: the `Finset (Sym2 (Fin n))` of matched pairs of `Z`.
* `PaperLib.StrandsAlgebra.matchedKernelAlgEquiv` and
  `PaperLib.StrandsAlgebra.matchedSummandKernelAlgEquiv`: kernel-invariance algebra isomorphisms of
  matched subalgebras and occupancy summands.
* `PaperLib.StrandsAlgebra.matchedSummandRevAlgEquiv`: half-turn reversal isomorphism on `k`-strand
  matched occupancy summands over `Fin n`.
* `PaperLib.PointedMatchedCircle.matchedAlgEquivReverse` and
  `PaperLib.PointedMatchedCircle.matchedSummandAlgEquivReverse`: canonical differential-compatible
  isomorphisms `A(Z) ≃ₐ[R] A(-Z)ᵐᵒᵖ` and `A(Z, k) ≃ₐ[R] A(-Z, k)ᵐᵒᵖ`.

## Main results

* `PaperLib.PointedMatchedCircle.four_mul_genus`, `PaperLib.PointedMatchedCircle.card_pairs`,
  `PaperLib.PointedMatchedCircle.eulerChar_closedSurface_eq`: exactness of genus division, pair
  counting `#(pairs Z) = 2 * genus Z`, and the ribbon Euler characteristic identity.
* `PaperLib.PointedMatchedCircle.isNoncrossingMatching_iff` and
  `PaperLib.PointedMatchedCircle.exists_interleaved_of_genus_pos`: noncrossing obstruction and
  strict chord interleaving for positive genus.
* `PaperLib.PointedMatchedCircle.connectedSum_reverse`, `antipodal_reverse`, `split_reverse`,
  `split_eq_antipodal_iff`, and `nontrivial_four_mul`: orientation-reversal symmetries and
  higher-genus separation.
* `PaperLib.StrandsAlgebra.matchedSubalgebra_eq_of_ker_eq`,
  `PaperLib.StrandsAlgebra.matchedKernelAlgEquiv_matchedDifferential`,
  `PaperLib.PointedMatchedCircle.unop_matchedAlgEquivReverse_matchedDifferential`, and
  `PaperLib.PointedMatchedCircle.unop_matchedSummandAlgEquivReverse_matchedSummandDifferential`:
  kernel invariance and differential-compatible opposite-algebra reversal duality.

## References

* R. Lipshitz, P. S. Ozsváth, and D. P. Thurston, *Bordered Heegaard Floer homology* (2018), Memoirs
  of the American Mathematical Society 254(1216), Chapter 3, §§3.1–3.2, doi:10.1090/memo/1216.
* S. K. Lando and A. K. Zvonkin, *Graphs on Surfaces and Their Applications* (2004), Encyclopaedia
  of Mathematical Sciences 141, Springer-Verlag, Berlin, doi:10.1007/978-3-540-38361-1.

## Tags

bordered Heegaard Floer homology, pointed matched circle, chord diagram, strands algebra,
opposite algebra
-/

public section

open Finset Function MulOpposite OrderDual

namespace PaperLib

namespace PointedMatchedCircle

open TauCeti TauCeti.PointedMatchedCircle

/-! ### Genus, relabelling, matched pairs, and ribbon Euler characteristic -/

section GenusAndPairs

variable {l m n : ℕ}

/-- The genus `g = n / 4` of the closed oriented surface `F(Z)` parameterized by a pointed matched
circle `Z : PointedMatchedCircle n`. Because `4 ∣ n` holds for every pointed matched circle
(`TauCeti.PointedMatchedCircle.four_dvd`), division by `4` is exact (`four_mul_genus`). -/
def genus : TauCeti.PointedMatchedCircle n → ℕ :=
  fun _ ↦ n / 4

/-- Explicit formula `genus Z = n / 4` for the genus of a pointed matched circle on `n` points. -/
theorem genus_def (Z : TauCeti.PointedMatchedCircle n) : genus Z = n / 4 := by
  rfl

/-- Four times the genus of a pointed matched circle equals its number of matched points. -/
@[simp, grind =]
theorem four_mul_genus (Z : TauCeti.PointedMatchedCircle n) : 4 * genus Z = n := by
  obtain ⟨k, hk⟩ := Z.four_dvd
  rw [genus_def]
  omega

/-- Right-multiplied form `genus Z * 4 = n` of `four_mul_genus`. -/
theorem genus_mul_four (Z : TauCeti.PointedMatchedCircle n) : genus Z * 4 = n := by
  have h := four_mul_genus Z
  omega

/-- A pointed matched circle on `n` points has genus `0` if and only if `n = 0`. -/
@[simp, grind =]
theorem genus_eq_zero_iff (Z : TauCeti.PointedMatchedCircle n) : genus Z = 0 ↔ n = 0 := by
  have h := four_mul_genus Z
  omega

/-- A pointed matched circle on `n` points has positive genus if and only if `0 < n`. -/
@[simp, grind =]
theorem genus_pos_iff (Z : TauCeti.PointedMatchedCircle n) : 0 < genus Z ↔ 0 < n := by
  have h := four_mul_genus Z
  omega

/-- The empty pointed matched circle has genus `0`. -/
@[simp, grind =]
theorem genus_empty : genus empty = 0 := by
  rfl

/-- The genus-one pointed matched circle has genus `1`. -/
@[simp, grind =]
theorem genus_genusOne : genus genusOne = 1 := by
  rfl

/-- Orientation reversal preserves the genus of a pointed matched circle. -/
@[simp, grind =]
theorem genus_reverse (Z : TauCeti.PointedMatchedCircle n) : genus Z.reverse = genus Z := by
  rfl

/-- Genus is additive under connected sum of pointed matched circles. -/
@[simp, grind =]
theorem genus_connectedSum (Z₁ : TauCeti.PointedMatchedCircle m)
    (Z₂ : TauCeti.PointedMatchedCircle n) :
    genus (Z₁.connectedSum Z₂) = genus Z₁ + genus Z₂ := by
  have h₁ := four_mul_genus Z₁
  have h₂ := four_mul_genus Z₂
  have h₁₂ := four_mul_genus (Z₁.connectedSum Z₂)
  omega

/-- The split pointed matched circle `split k` has genus `k`. -/
@[simp, grind =]
theorem genus_split (k : ℕ) : genus (split k) = k := by
  have h := four_mul_genus (split k)
  omega

/-- The antipodal pointed matched circle `antipodal k` has genus `k`. -/
@[simp, grind =]
theorem genus_antipodal (k : ℕ) : genus (antipodal k) = k := by
  have h := four_mul_genus (antipodal k)
  omega

private def congrAux (h : m = n) (Z : TauCeti.PointedMatchedCircle m) :
    TauCeti.PointedMatchedCircle n where
  matching := (finCongr h).permCongr Z.matching
  isPerfectMatching :=
    PerfectMatching.isPerfectMatching_permCongr (finCongr h) Z.isPerfectMatching
  orbitCount_finRotate_mul_le_one := by
    subst h
    have he : (finCongr rfl).permCongr Z.matching = Z.matching := by
      ext i
      simp
    rw [he]
    exact Z.orbitCount_finRotate_mul_le_one

/-- Relabelling equivalence of pointed matched circles across an equality `m = n` of point
counts, transporting the matching along `finCongr h`. -/
def congr (h : m = n) : TauCeti.PointedMatchedCircle m ≃ TauCeti.PointedMatchedCircle n where
  toFun := congrAux h
  invFun := congrAux h.symm
  left_inv Z := by
    subst h
    ext i
    simp [congrAux]
  right_inv Z := by
    subst h
    ext i
    simp [congrAux]

/-- The matching of `congr h Z` is `Z.matching` conjugated by `finCongr h`. -/
theorem congr_matching (h : m = n) (Z : TauCeti.PointedMatchedCircle m) :
    (congr h Z).matching = (finCongr h).permCongr Z.matching := by
  rfl

/-- Pointwise evaluation of the matching of `congr h Z` via `Fin.cast`. -/
@[simp, grind =]
theorem congr_matching_apply (h : m = n) (Z : TauCeti.PointedMatchedCircle m) (i : Fin n) :
    (congr h Z).matching i = Fin.cast h (Z.matching (Fin.cast h.symm i)) := by
  rw [congr_matching, Equiv.permCongr_apply]
  rfl

/-- Relabelling along `rfl` is the identity on pointed matched circles. -/
@[simp]
theorem congr_refl (Z : TauCeti.PointedMatchedCircle n) : congr rfl Z = Z := by
  ext i
  simp

/-- The inverse of `congr h` is `congr h.symm`. -/
@[simp]
theorem congr_symm (h : m = n) : (congr h).symm = congr h.symm :=
  Equiv.ext fun _ ↦ rfl

/-- Composing relabelling equivalences `congr h₁` and `congr h₂` equals
`congr (h₁.trans h₂)`. -/
@[simp]
theorem congr_trans (h₁ : l = m) (h₂ : m = n) (Z : TauCeti.PointedMatchedCircle l) :
    congr h₂ (congr h₁ Z) = congr (h₁.trans h₂) Z := by
  subst h₁
  subst h₂
  simp

/-- Relabelling along `h : m = n` preserves surface genus. -/
@[simp, grind =]
theorem genus_congr (h : m = n) (Z : TauCeti.PointedMatchedCircle m) :
    genus (congr h Z) = genus Z := by
  subst h
  rfl

/-- Orientation reversal commutes with relabelling `congr h`. -/
@[simp]
theorem reverse_congr (h : m = n) (Z : TauCeti.PointedMatchedCircle m) :
    (congr h Z).reverse = congr h Z.reverse := by
  subst h
  rfl

/-- The finite set of unordered matched pairs `{i, Z.matching i}` of a pointed matched circle `Z`,
forming the one-handles (bands) attached to the base disc in the ribbon surface of `Z`. -/
def pairs (Z : TauCeti.PointedMatchedCircle n) : Finset (Sym2 (Fin n)) :=
  Finset.univ.image Z.pair

/-- Explicit formula `pairs Z = Finset.univ.image Z.pair` for the finset of matched pairs. -/
theorem pairs_def (Z : TauCeti.PointedMatchedCircle n) : pairs Z = Finset.univ.image Z.pair := by
  rfl

/-- An unordered pair `p` belongs to `pairs Z` iff it equals `Z.pair i` for some `i : Fin n`. -/
@[grind =]
theorem mem_pairs_iff (Z : TauCeti.PointedMatchedCircle n) {p : Sym2 (Fin n)} :
    p ∈ pairs Z ↔ ∃ i : Fin n, Z.pair i = p := by
  simp [pairs_def]

/-- Every matched pair `Z.pair i` belongs to `pairs Z`. -/
theorem pair_mem_pairs (Z : TauCeti.PointedMatchedCircle n) (i : Fin n) : Z.pair i ∈ pairs Z :=
  Finset.mem_image_of_mem Z.pair (Finset.mem_univ i)

/-- The set of matched pairs `pairs Z` is empty if and only if `n = 0`. -/
@[simp, grind =]
theorem pairs_eq_empty_iff (Z : TauCeti.PointedMatchedCircle n) : pairs Z = ∅ ↔ n = 0 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [pairs_def]
  · refine iff_of_false ?_ hn.ne'
    exact Finset.Nonempty.ne_empty ⟨Z.pair ⟨0, hn⟩, pair_mem_pairs Z ⟨0, hn⟩⟩

/-- Every fibre of `Z.pair` consists of a point and its distinct partner under `Z.matching`. -/
theorem filter_pair_eq (Z : TauCeti.PointedMatchedCircle n) (i : Fin n) :
    ({j : Fin n | Z.pair j = Z.pair i} : Finset (Fin n)) = {i, Z.matching i} := by
  ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.mem_singleton]
  rw [eq_comm, Z.pair_eq_pair_iff]

/-- Every fibre of `Z.pair` has cardinality `2`. -/
@[scoped simp]
theorem card_filter_pair_eq (Z : TauCeti.PointedMatchedCircle n) (i : Fin n) :
    #{j : Fin n | Z.pair j = Z.pair i} = 2 := by
  rw [filter_pair_eq Z i]
  exact Finset.card_pair (Z.matching_ne i).symm

/-- Each matched pair has two endpoints, so twice the number of matched pairs is `n`. -/
theorem two_mul_card_pairs (Z : TauCeti.PointedMatchedCircle n) : 2 * #(pairs Z) = n := by
  have hsum := Finset.card_eq_sum_card_image Z.pair (Finset.univ : Finset (Fin n))
  rw [Finset.card_univ, Fintype.card_fin, ← pairs_def Z] at hsum
  have hconst : ∑ p ∈ pairs Z, #{j : Fin n | Z.pair j = p} = #(pairs Z) * 2 := by
    refine Finset.sum_const_nat fun p hp ↦ ?_
    obtain ⟨i, rfl⟩ := (mem_pairs_iff Z).mp hp
    exact card_filter_pair_eq Z i
  omega

/-- A pointed matched circle of genus `g` has `2g` matched pairs. -/
@[simp, grind =]
theorem card_pairs (Z : TauCeti.PointedMatchedCircle n) : #(pairs Z) = 2 * genus Z := by
  have h₁ := two_mul_card_pairs Z
  have h₂ := four_mul_genus Z
  omega

/-- **Ribbon Euler characteristic identity.** One base disc (`+1`), `#(pairs Z)` attached untwisted
one-handles (`-#(pairs Z)`), and one boundary-capping disc (`+1`) build a closed oriented surface
of Euler characteristic `2 - 2 * genus Z`. -/
theorem eulerChar_closedSurface_eq (Z : TauCeti.PointedMatchedCircle n) :
    (1 : ℤ) - #(pairs Z) + 1 = 2 - 2 * genus Z := by
  have h := card_pairs Z
  omega

end GenusAndPairs

/-! ### Noncrossing chord obstruction and interleaving dichotomy -/

section NoncrossingAndInterleaving

variable {n : ℕ}

/-- No pointed matched circle exists on `n` points when `n` is not divisible by `4`. -/
theorem isEmpty_of_not_four_dvd (h : ¬ 4 ∣ n) : IsEmpty (TauCeti.PointedMatchedCircle n) :=
  ⟨fun Z ↦ h Z.four_dvd⟩

/-- **Noncrossing chord obstruction.** The perfect matching of a pointed matched circle `Z` on `n`
points is noncrossing if and only if `n = 0`: for `n = 4k > 0`, noncrossing would force `2k + 1 ≥
3` boundary cycles via `Equiv.Perm.IsNoncrossingMatching.orbitCount_finRotate_mul_add_orbitCount`,
contradicting the single-boundary condition `orbitCount (finRotate n * Z.matching) ≤ 1`. -/
@[scoped simp, scoped grind =]
theorem isNoncrossingMatching_iff (Z : TauCeti.PointedMatchedCircle n) :
    Z.matching.IsNoncrossingMatching ↔ n = 0 := by
  refine ⟨fun hnc ↦ ?_, fun hn ↦ ?_⟩
  · by_contra hn
    have : NeZero n := ⟨hn⟩
    have hbound := hnc.orbitCount_finRotate_mul_add_orbitCount Z.isPerfectMatching.involutive
    have htwo := Z.isPerfectMatching.two_mul_orbitCount
    rw [Nat.card_eq_fintype_card, Fintype.card_fin] at htwo
    have hle := Z.orbitCount_finRotate_mul_le_one
    omega
  · subst hn
    exact Equiv.Perm.isNoncrossingMatching_iff.mpr fun a ↦ a.elim0

/-- The matching of a pointed matched circle is noncrossing if and only if its genus vanishes. -/
theorem isNoncrossingMatching_iff_genus_eq_zero (Z : TauCeti.PointedMatchedCircle n) :
    Z.matching.IsNoncrossingMatching ↔ genus Z = 0 := by
  rw [isNoncrossingMatching_iff Z, genus_eq_zero_iff Z]

/-- Every pointed matched circle with `0 < n` points has two strictly interleaved chords. -/
theorem exists_interleaved_of_pos {Z : TauCeti.PointedMatchedCircle n} (hn : 0 < n) :
    ∃ a b : Fin n, a < b ∧ b < Z.matching a ∧ Z.matching a < Z.matching b := by
  refine Equiv.Perm.not_isNoncrossingMatching_iff.mp ?_
  rw [isNoncrossingMatching_iff Z]
  exact hn.ne'

/-- **Interleaving dichotomy.** Every pointed matched circle of positive genus contains at least
one pair of strictly interleaved chords `a < b < Z.matching a < Z.matching b`. -/
theorem exists_interleaved_of_genus_pos {Z : TauCeti.PointedMatchedCircle n} (h : 0 < genus Z) :
    ∃ a b : Fin n, a < b ∧ b < Z.matching a ∧ Z.matching a < Z.matching b :=
  exists_interleaved_of_pos ((genus_pos_iff Z).mp h)

end NoncrossingAndInterleaving

/-! ### Symmetries, uniqueness at genus `0` and `1`, and higher-genus separation -/

section SymmetriesAndSeparation

/-- `TauCeti.PointedMatchedCircle.empty` is the only pointed matched circle with zero points. -/
theorem eq_empty (Z : TauCeti.PointedMatchedCircle 0) : Z = empty := by
  ext i
  exact i.elim0

/-- There is a unique pointed matched circle with zero points. -/
scoped instance instUniqueZero : Unique (TauCeti.PointedMatchedCircle 0) where
  default := empty
  uniq := eq_empty

/-- The empty pointed matched circle is fixed by orientation reversal. -/
@[scoped simp]
theorem empty_reverse :
    TauCeti.PointedMatchedCircle.empty.reverse = TauCeti.PointedMatchedCircle.empty :=
  eq_empty empty.reverse

/-- The genus-one pointed matched circle is fixed by orientation reversal. -/
@[scoped simp]
theorem genusOne_reverse : genusOne.reverse = genusOne :=
  eq_genusOne genusOne.reverse

private theorem rev_castAdd_eq {m n : ℕ} (i : Fin m) :
    (Fin.castAdd n i).rev = Fin.cast (Nat.add_comm n m) (Fin.natAdd n i.rev) := by
  ext
  have := i.isLt
  simp only [Fin.val_rev, Fin.val_castAdd, Fin.val_cast, Fin.val_natAdd]
  omega

private theorem rev_natAdd_eq {m n : ℕ} (j : Fin n) :
    (Fin.natAdd m j).rev = Fin.cast (Nat.add_comm n m) (Fin.castAdd m j.rev) := by
  ext
  have := j.isLt
  simp only [Fin.val_rev, Fin.val_natAdd, Fin.val_cast, Fin.val_castAdd]
  omega

/-- Orientation reversal is anti-homomorphic with respect to connected sum: reversing `Z₁ # Z₂`
places the reversed points of `Z₂` before those of `Z₁`. -/
theorem connectedSum_reverse {m n : ℕ} (Z₁ : TauCeti.PointedMatchedCircle m)
    (Z₂ : TauCeti.PointedMatchedCircle n) :
    (Z₁.connectedSum Z₂).reverse =
      congr (Nat.add_comm n m) (Z₂.reverse.connectedSum Z₁.reverse) := by
  refine TauCeti.PointedMatchedCircle.ext (Equiv.ext fun x ↦ ?_)
  obtain ⟨y, rfl⟩ : ∃ y : Fin (n + m), Fin.cast (Nat.add_comm n m) y = x :=
    ⟨Fin.cast (Nat.add_comm m n) x, by simp⟩
  have hcast : Fin.cast (Nat.add_comm n m).symm (Fin.cast (Nat.add_comm n m) y) = y := by
    ext
    simp
  rw [congr_matching_apply, hcast, reverse_matching_apply]
  induction y using Fin.addCases with
  | left j =>
    have h₁ : (Fin.cast (Nat.add_comm n m) (Fin.castAdd m j)).rev = Fin.natAdd m j.rev := by
      ext
      have := j.isLt
      simp only [Fin.val_rev, Fin.val_cast, Fin.val_castAdd, Fin.val_natAdd]
      omega
    rw [h₁, connectedSum_matching_natAdd, rev_natAdd_eq, connectedSum_matching_castAdd,
      reverse_matching_apply]
  | right i =>
    have h₂ : (Fin.cast (Nat.add_comm n m) (Fin.natAdd n i)).rev = Fin.castAdd n i.rev := by
      ext
      have := i.isLt
      simp only [Fin.val_rev, Fin.val_cast, Fin.val_natAdd, Fin.val_castAdd]
      omega
    rw [h₂, connectedSum_matching_castAdd, rev_castAdd_eq, connectedSum_matching_natAdd,
      reverse_matching_apply]

/-- The antipodal pointed matched circle of any genus `k` is orientation self-reversible. -/
@[scoped simp]
theorem antipodal_reverse (k : ℕ) : (antipodal k).reverse = antipodal k := by
  ext i
  have hi := i.isLt
  have hrev := i.rev.isLt
  rw [reverse_matching_apply, Fin.val_rev, coe_antipodal_matching_apply,
    coe_antipodal_matching_apply, Fin.val_rev]
  rcases lt_or_ge (i : ℕ) (2 * k) with hlt | hge
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    omega

/-- The split pointed matched circle of any genus `k` is orientation self-reversible. -/
@[scoped simp]
theorem split_reverse (k : ℕ) : (split k).reverse = split k := by
  ext i
  have hi := i.isLt
  rw [reverse_matching_apply, Fin.val_rev, coe_split_matching_apply, coe_split_matching_apply,
    Fin.val_rev]
  split_ifs <;> omega

/-- **Higher-genus separation.** The split and antipodal pointed matched circles of genus `k`
coincide if and only if `k ≤ 1`: for `k ≥ 2`, `split k` pairs `0` with `2` whereas `antipodal k`
pairs `0` with `2 * k`. -/
@[scoped simp, scoped grind =]
theorem split_eq_antipodal_iff {k : ℕ} : split k = antipodal k ↔ k ≤ 1 := by
  refine ⟨fun h ↦ ?_, fun hk ↦ ?_⟩
  · by_contra hk
    have h0 := congrArg (fun Z ↦ (Z.matching ⟨0, by omega⟩ : ℕ)) h
    rw [coe_split_matching_apply, coe_antipodal_matching_apply] at h0
    dsimp only at h0
    rw [ite_eq_left (by decide), zero_add, Nat.mod_eq_of_lt (by omega)] at h0
    omega
  · rcases k with _ | _ | k
    · ext i
      exact i.elim0
    · exact (eq_genusOne (split 1)).trans (eq_genusOne (antipodal 1)).symm
    · omega

/-- For genus `k ≥ 2`, the split and antipodal pointed matched circles are distinct. -/
theorem split_ne_antipodal {k : ℕ} (hk : 2 ≤ k) : split k ≠ antipodal k :=
  mt split_eq_antipodal_iff.mp (by omega)

/-- For every genus `k ≥ 2`, there exist at least two distinct pointed matched circles on `4 * k`
points (`split k` and `antipodal k`). -/
theorem nontrivial_four_mul {k : ℕ} (hk : 2 ≤ k) :
    Nontrivial (TauCeti.PointedMatchedCircle (4 * k)) :=
  ⟨⟨split k, antipodal k, split_ne_antipodal hk⟩⟩

/-- `PointedMatchedCircle 8` (genus `2`) is nontrivial. -/
scoped instance instNontrivialEight : Nontrivial (TauCeti.PointedMatchedCircle 8) :=
  nontrivial_four_mul (k := 2) (by decide)

end SymmetriesAndSeparation

end PointedMatchedCircle

/-! ### Kernel invariance of matched algebras and occupancy reversal -/

namespace StrandsAlgebra

open TauCeti TauCeti.StrandsAlgebra

section KernelInvariance

private theorem injOn_iff_of_ker_eq {α β γ : Type*} {M : α → β} {M' : α → γ} {s : Set α}
    (hM : ∀ x y, M x = M y ↔ M' x = M' y) :
    Set.InjOn M s ↔ Set.InjOn M' s :=
  ⟨fun h x hx y hy hxy ↦ h hx hy ((hM x y).mpr hxy),
    fun h x hx y hy hxy ↦ h hx hy ((hM x y).mp hxy)⟩

variable {R α β γ δ : Type*} [CommSemiring R] [LinearOrder α] [Fintype α]
  {M : α → β} {M' : α → γ} {M'' : α → δ}

/-- **Kernel invariance of the matched subalgebra.** Two matchings on `α` with identical point-pair
kernels cut out the exact same matched non-unital subalgebra of `StrandsAlgebra R α`. -/
theorem matchedSubalgebra_eq_of_ker_eq (hM : ∀ x y, M x = M y ↔ M' x = M' y) :
    matchedSubalgebra R M = matchedSubalgebra R M' := by
  ext x
  simp only [mem_matchedSubalgebra, injOn_iff_of_ker_eq hM, hM]

/-- Membership in `matchedSubalgebra` is invariant under point-pair kernel equality. -/
theorem mem_matchedSubalgebra_iff_of_ker_eq (hM : ∀ x y, M x = M y ↔ M' x = M' y)
    {x : TauCeti.StrandsAlgebra R α} :
    x ∈ matchedSubalgebra R M ↔ x ∈ matchedSubalgebra R M' := by
  rw [matchedSubalgebra_eq_of_ker_eq hM]

/-- Two matchings on `α` with identical kernels have the same `k`-strand occupancy summand. -/
theorem matchedSummand_eq_of_ker_eq (hM : ∀ x y, M x = M y ↔ M' x = M' y) (k : ℕ) :
    matchedSummand R M k = matchedSummand R M' k := by
  ext x
  rw [mem_matchedSummand, mem_matchedSummand, matchedSubalgebra_eq_of_ker_eq hM]

/-- Membership in `matchedSummand` is invariant under point-pair kernel equality. -/
theorem mem_matchedSummand_iff_of_ker_eq (hM : ∀ x y, M x = M y ↔ M' x = M' y) (k : ℕ)
    {x : TauCeti.StrandsAlgebra R α} :
    x ∈ matchedSummand R M k ↔ x ∈ matchedSummand R M' k := by
  rw [matchedSummand_eq_of_ker_eq hM k]

/-- Two matchings on `α` with identical kernels have the same matched unit `∑ₛ I(s)`. -/
theorem matchedOne_eq_of_ker_eq [DecidableEq β] [DecidableEq γ]
    (hM : ∀ x y, M x = M y ↔ M' x = M' y) :
    matchedOne R M = matchedOne R M' := by
  rw [matchedOne_eq_sum_idem, matchedOne_eq_sum_idem]
  congr 1
  exact Finset.filter_congr fun _ _ ↦ injOn_iff_of_ker_eq hM

/-- Two matchings on `α` with identical kernels have the same `k`-strand summand unit. -/
theorem matchedSummandOne_eq_of_ker_eq [DecidableEq β] [DecidableEq γ]
    (hM : ∀ x y, M x = M y ↔ M' x = M' y) (k : ℕ) :
    matchedSummandOne R M k = matchedSummandOne R M' k := by
  rw [← strandSummandOne_mul_matchedOne, ← strandSummandOne_mul_matchedOne,
    matchedOne_eq_of_ker_eq hM]

/-- Postcomposing a matching `M` with an injective label map `f` sends the matched idempotent on
`s` to that on `s.image f`. -/
theorem matchedIdem_comp_of_injective [DecidableEq β] [DecidableEq γ]
    {f : β → γ} (hf : Function.Injective f) (M : α → β) (s : Finset β) :
    matchedIdem R (f ∘ M) (s.image f) = matchedIdem R M s := by
  rw [matchedIdem_def, matchedIdem_def]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext S
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.card_image_of_injective s hf,
    ← Finset.image_image, Finset.image_inj hf]

/-- Canonical `R`-algebra isomorphism `matchedSubalgebra R M ≃ₐ[R] matchedSubalgebra R M'`
induced by kernel equality `∀ x y, M x = M y ↔ M' x = M' y`, acting as the identity on the ambient
`StrandsAlgebra R α`. -/
noncomputable def matchedKernelAlgEquiv [DecidableEq β] [DecidableEq γ]
    (hM : ∀ x y, M x = M y ↔ M' x = M' y) :
    matchedSubalgebra R M ≃ₐ[R] matchedSubalgebra R M' where
  toFun x := ⟨(x : TauCeti.StrandsAlgebra R α), (mem_matchedSubalgebra_iff_of_ker_eq hM).mp x.2⟩
  invFun y := ⟨(y : TauCeti.StrandsAlgebra R α), (mem_matchedSubalgebra_iff_of_ker_eq hM).mpr y.2⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext rfl
  map_mul' _ _ := Subtype.ext rfl
  map_add' _ _ := Subtype.ext rfl
  commutes' r := Subtype.ext (by
    simp [Algebra.algebraMap_eq_smul_one, matchedOne_eq_of_ker_eq hM])

/-- Coercing `matchedKernelAlgEquiv hM x` to `StrandsAlgebra R α` leaves `x` unchanged. -/
@[simp, grind =]
theorem coe_matchedKernelAlgEquiv [DecidableEq β] [DecidableEq γ]
    (hM : ∀ x y, M x = M y ↔ M' x = M' y) (x : matchedSubalgebra R M) :
    (matchedKernelAlgEquiv hM x : TauCeti.StrandsAlgebra R α) = x := by
  rfl

/-- The inverse of `matchedKernelAlgEquiv hM` is `matchedKernelAlgEquiv` for the symmetric kernel
equivalence. -/
@[simp]
theorem matchedKernelAlgEquiv_symm [DecidableEq β] [DecidableEq γ]
    (hM : ∀ x y, M x = M y ↔ M' x = M' y) :
    (matchedKernelAlgEquiv (R := R) hM).symm = matchedKernelAlgEquiv fun x y ↦ (hM x y).symm :=
  AlgEquiv.ext fun _ ↦ rfl

/-- `matchedKernelAlgEquiv` for the reflexive kernel equivalence is `AlgEquiv.refl`. -/
@[simp]
theorem matchedKernelAlgEquiv_refl [DecidableEq β] :
    matchedKernelAlgEquiv (R := R) (M := M) (M' := M) (fun _ _ ↦ Iff.rfl) = AlgEquiv.refl :=
  AlgEquiv.ext fun _ ↦ rfl

/-- Composition of two `matchedKernelAlgEquiv` isomorphisms equals `matchedKernelAlgEquiv` for the
composite kernel equivalence. -/
@[simp]
theorem matchedKernelAlgEquiv_trans [DecidableEq β] [DecidableEq γ] [DecidableEq δ]
    (h₁ : ∀ x y, M x = M y ↔ M' x = M' y) (h₂ : ∀ x y, M' x = M' y ↔ M'' x = M'' y)
    (x : matchedSubalgebra R M) :
    matchedKernelAlgEquiv h₂ (matchedKernelAlgEquiv h₁ x) =
      matchedKernelAlgEquiv (fun a b ↦ (h₁ a b).trans (h₂ a b)) x :=
  Subtype.ext (by simp)

/-- `matchedKernelAlgEquiv` commutes with the restricted matched differential. -/
theorem matchedKernelAlgEquiv_matchedDifferential [DecidableEq β] [DecidableEq γ]
    (hM : ∀ x y, M x = M y ↔ M' x = M' y) (x : matchedSubalgebra R M) :
    matchedKernelAlgEquiv hM (matchedDifferential R M x) =
      matchedDifferential R M' (matchedKernelAlgEquiv hM x) :=
  Subtype.ext (by simp)

/-- Canonical `R`-algebra isomorphism `matchedSummand R M k ≃ₐ[R] matchedSummand R M' k` on the
`k`-strand occupancy summand induced by kernel equality `∀ x y, M x = M y ↔ M' x = M' y`. -/
noncomputable def matchedSummandKernelAlgEquiv [DecidableEq β] [DecidableEq γ] (k : ℕ)
    (hM : ∀ x y, M x = M y ↔ M' x = M' y) :
    matchedSummand R M k ≃ₐ[R] matchedSummand R M' k where
  toFun x := ⟨(x : TauCeti.StrandsAlgebra R α), (mem_matchedSummand_iff_of_ker_eq hM k).mp x.2⟩
  invFun y := ⟨(y : TauCeti.StrandsAlgebra R α), (mem_matchedSummand_iff_of_ker_eq hM k).mpr y.2⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext rfl
  map_mul' _ _ := Subtype.ext rfl
  map_add' _ _ := Subtype.ext rfl
  commutes' r := Subtype.ext (by
    simp [Algebra.algebraMap_eq_smul_one, matchedSummandOne_eq_of_ker_eq hM k])

/-- Coercing `matchedSummandKernelAlgEquiv k hM x` to `StrandsAlgebra R α` leaves `x` unchanged. -/
@[simp, grind =]
theorem coe_matchedSummandKernelAlgEquiv [DecidableEq β] [DecidableEq γ] (k : ℕ)
    (hM : ∀ x y, M x = M y ↔ M' x = M' y) (x : matchedSummand R M k) :
    (matchedSummandKernelAlgEquiv k hM x : TauCeti.StrandsAlgebra R α) = x := by
  rfl

/-- The inverse of `matchedSummandKernelAlgEquiv k hM` is `matchedSummandKernelAlgEquiv k` for
the symmetric kernel equivalence. -/
@[simp]
theorem matchedSummandKernelAlgEquiv_symm [DecidableEq β] [DecidableEq γ] (k : ℕ)
    (hM : ∀ x y, M x = M y ↔ M' x = M' y) :
    (matchedSummandKernelAlgEquiv (R := R) k hM).symm =
      matchedSummandKernelAlgEquiv k fun x y ↦ (hM x y).symm :=
  AlgEquiv.ext fun _ ↦ rfl

/-- `matchedSummandKernelAlgEquiv k` for the reflexive kernel equivalence is `AlgEquiv.refl`. -/
@[simp]
theorem matchedSummandKernelAlgEquiv_refl [DecidableEq β] (k : ℕ) :
    matchedSummandKernelAlgEquiv (R := R) (M := M) (M' := M) k (fun _ _ ↦ Iff.rfl) =
      AlgEquiv.refl :=
  AlgEquiv.ext fun _ ↦ rfl

/-- Composition of two `matchedSummandKernelAlgEquiv k` isomorphisms equals
`matchedSummandKernelAlgEquiv k` for the composite kernel equivalence. -/
@[simp]
theorem matchedSummandKernelAlgEquiv_trans [DecidableEq β] [DecidableEq γ] [DecidableEq δ]
    (k : ℕ) (h₁ : ∀ x y, M x = M y ↔ M' x = M' y) (h₂ : ∀ x y, M' x = M' y ↔ M'' x = M'' y)
    (x : matchedSummand R M k) :
    matchedSummandKernelAlgEquiv k h₂ (matchedSummandKernelAlgEquiv k h₁ x) =
      matchedSummandKernelAlgEquiv k (fun a b ↦ (h₁ a b).trans (h₂ a b)) x :=
  Subtype.ext (by simp)

/-- `matchedSummandKernelAlgEquiv` commutes with the restricted summand differential. -/
theorem matchedSummandKernelAlgEquiv_matchedSummandDifferential [DecidableEq β] [DecidableEq γ]
    (k : ℕ) (hM : ∀ x y, M x = M y ↔ M' x = M' y) (x : matchedSummand R M k) :
    matchedSummandKernelAlgEquiv k hM (matchedSummandDifferential R M k x) =
      matchedSummandDifferential R M' k (matchedSummandKernelAlgEquiv k hM x) :=
  Subtype.ext (by simp)

end KernelInvariance

section SummandReversal

variable {R α β γ : Type*} [CommSemiring R] [LinearOrder α] [Fintype α]
  [LinearOrder γ] [Fintype γ]

/-- Relabelling points along an order isomorphism `e : α ≃o γ` preserves membership in the
`k`-strand summand. -/
theorem mapAlgEquiv_mem_strandSummand_iff (e : α ≃o γ) {k : ℕ} {x : TauCeti.StrandsAlgebra R α} :
    mapAlgEquiv e x ∈ strandSummand R γ k ↔ x ∈ strandSummand R α k := by
  rw [mem_strandSummand, mem_strandSummand, ← (StrandDiagram.mapEquiv e).forall_congr_right]
  refine forall_congr' fun φ ↦ ?_
  simp [StrandDiagram.mapEquiv_apply]

/-- Half-turn strand reversal `reverseAlgEquiv` preserves membership in the `k`-strand summand. -/
theorem unop_reverseAlgEquiv_mem_strandSummand_iff {k : ℕ} {x : TauCeti.StrandsAlgebra R α} :
    unop (reverseAlgEquiv x) ∈ strandSummand R αᵒᵈ k ↔ x ∈ strandSummand R α k := by
  rw [mem_strandSummand, mem_strandSummand, ← StrandDiagram.reverseEquiv.forall_congr_right]
  refine forall_congr' fun φ ↦ ?_
  simp [StrandDiagram.reverseEquiv_apply, Module.Basis.repr_unop_eq_mulOpposite_repr,
    StrandDiagram.card_target]

/-- Relabelling points along an order isomorphism preserves the `k`-strand summand unit. -/
theorem mapAlgEquiv_strandSummandOne (e : α ≃o γ) (k : ℕ) :
    mapAlgEquiv e (strandSummandOne R α k) = strandSummandOne R γ k := by
  rw [strandSummandOne_def, strandSummandOne_def, map_sum]
  refine Finset.sum_equiv e.toEquiv.finsetCongr (fun S ↦ ?_) fun S _ ↦ ?_
  · simp [Equiv.finsetCongr_apply]
  · rw [mapAlgEquiv_idem, Equiv.finsetCongr_apply]

/-- Half-turn strand reversal maps the `k`-strand summand unit of `α` to `op` of the `k`-strand
summand unit of `αᵒᵈ`. -/
@[scoped simp]
theorem reverseAlgEquiv_strandSummandOne (k : ℕ) :
    reverseAlgEquiv (strandSummandOne R α k) = op (strandSummandOne R αᵒᵈ k) := by
  rw [strandSummandOne_def, strandSummandOne_def, map_sum, op_sum]
  refine Finset.sum_equiv toDual.finsetCongr (fun S ↦ ?_) fun S _ ↦ ?_
  · simp [Equiv.finsetCongr_apply]
  · rw [reverseAlgEquiv_idem, Equiv.finsetCongr_apply]

/-- Half-turn strand rotation on `Fin n` preserves membership in the `k`-strand summand. -/
theorem unop_revAlgEquiv_mem_strandSummand_iff {n k : ℕ} {x : TauCeti.StrandsAlgebra R (Fin n)} :
    unop (revAlgEquiv n x) ∈ strandSummand R (Fin n) k ↔ x ∈ strandSummand R (Fin n) k := by
  rw [unop_revAlgEquiv_apply, mapAlgEquiv_mem_strandSummand_iff,
    unop_reverseAlgEquiv_mem_strandSummand_iff]

/-- Half-turn strand rotation on `Fin n` carries `matchedSubalgebra R M` onto
`matchedSubalgebra R (M ∘ Fin.rev)`. -/
theorem unop_revAlgEquiv_mem_matchedSubalgebra_iff {n : ℕ} (M : Fin n → β)
    {x : TauCeti.StrandsAlgebra R (Fin n)} :
    unop (revAlgEquiv n x) ∈ matchedSubalgebra R (M ∘ Fin.rev) ↔ x ∈ matchedSubalgebra R M := by
  rw [unop_revAlgEquiv_apply,
    mapAlgEquiv_mem_matchedSubalgebra_iff (M := M ∘ ofDual) Fin.revOrderIso (fun i ↦ by simp),
    unop_reverseAlgEquiv_mem_matchedSubalgebra_iff]

/-- Half-turn strand rotation on `Fin n` carries `matchedSummand R M k` onto
`matchedSummand R (M ∘ Fin.rev) k`. -/
theorem unop_revAlgEquiv_mem_matchedSummand_iff {n k : ℕ} (M : Fin n → β)
    {x : TauCeti.StrandsAlgebra R (Fin n)} :
    unop (revAlgEquiv n x) ∈ matchedSummand R (M ∘ Fin.rev) k ↔ x ∈ matchedSummand R M k := by
  rw [mem_matchedSummand, mem_matchedSummand, unop_revAlgEquiv_mem_matchedSubalgebra_iff,
    unop_revAlgEquiv_mem_strandSummand_iff]

/-- Half-turn strand rotation on `Fin n` fixes the `k`-strand summand unit. -/
@[scoped simp]
theorem unop_revAlgEquiv_strandSummandOne {n k : ℕ} :
    unop (revAlgEquiv n (strandSummandOne R (Fin n) k)) = strandSummandOne R (Fin n) k := by
  rw [unop_revAlgEquiv_apply, reverseAlgEquiv_strandSummandOne, unop_op,
    mapAlgEquiv_strandSummandOne]

/-- Half-turn strand rotation on `Fin n` carries `matchedOne R M` to
`matchedOne R (M ∘ Fin.rev)`. -/
@[scoped simp]
theorem unop_revAlgEquiv_matchedOne [DecidableEq β] {n : ℕ} (M : Fin n → β) :
    unop (revAlgEquiv n (matchedOne R M)) = matchedOne R (M ∘ Fin.rev) := by
  rw [unop_revAlgEquiv_apply, reverseAlgEquiv_matchedOne, unop_op,
    mapAlgEquiv_matchedOne (M' := M ∘ Fin.rev) Fin.revOrderIso (fun i ↦ by simp)]

/-- Half-turn strand rotation on `Fin n` carries `matchedSummandOne R M k` to
`matchedSummandOne R (M ∘ Fin.rev) k`. -/
@[scoped simp]
theorem unop_revAlgEquiv_matchedSummandOne [DecidableEq β] {n k : ℕ} (M : Fin n → β) :
    unop (revAlgEquiv n (matchedSummandOne R M k)) = matchedSummandOne R (M ∘ Fin.rev) k := by
  rw [← strandSummandOne_mul_matchedOne, map_mul, unop_mul, unop_revAlgEquiv_matchedOne,
    unop_revAlgEquiv_strandSummandOne, matchedOne_mul_strandSummandOne]

/-- Rotating strand diagrams by half a turn on `Fin n` twice recovers the original element. -/
@[scoped simp]
theorem unop_revAlgEquiv_unop_revAlgEquiv {n : ℕ} (x : TauCeti.StrandsAlgebra R (Fin n)) :
    unop (revAlgEquiv n (unop (revAlgEquiv n x))) = x := by
  induction x using induction_on with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | smul_of r φ =>
    simp only [map_smul, unop_smul, revAlgEquiv_of, unop_op]
    refine congrArg (fun ψ ↦ r • of ψ) ?_
    rw [StrandDiagram.reverse_map, StrandDiagram.reverse_reverse, StrandDiagram.map_map,
      StrandDiagram.map_map]
    have he : (OrderIso.dualDual (Fin n)).trans (Fin.revOrderIso.dual.trans Fin.revOrderIso) =
        OrderIso.refl (Fin n) := by
      ext i
      simp
    rw [he, StrandDiagram.map_refl]

variable (R) in
/-- Half-turn strand rotation restricted to the `k`-strand matched occupancy summand on `Fin n`,
identifying `matchedSummand R M k` with `(matchedSummand R (M ∘ Fin.rev) k)ᵐᵒᵖ`. -/
noncomputable def matchedSummandRevAlgEquiv [DecidableEq β] {n : ℕ} (M : Fin n → β) (k : ℕ) :
    matchedSummand R M k ≃ₐ[R] (matchedSummand R (M ∘ Fin.rev) k)ᵐᵒᵖ where
  toFun x := op ⟨unop (revAlgEquiv n (x : TauCeti.StrandsAlgebra R (Fin n))),
    (unop_revAlgEquiv_mem_matchedSummand_iff M).mpr x.2⟩
  invFun y := ⟨(revAlgEquiv n).symm
      (op ((unop y : matchedSummand R (M ∘ Fin.rev) k) : TauCeti.StrandsAlgebra R (Fin n))),
    (unop_revAlgEquiv_mem_matchedSummand_iff M).mp (by
      rw [AlgEquiv.apply_symm_apply, unop_op]
      exact (unop y).2)⟩
  left_inv _ := Subtype.ext (by simp)
  right_inv _ := unop_injective (Subtype.ext (by simp))
  map_mul' _ _ := unop_injective (Subtype.ext (by simp))
  map_add' _ _ := unop_injective (Subtype.ext (by simp))
  commutes' _ := unop_injective (Subtype.ext (by
    simp [Algebra.algebraMap_eq_smul_one, unop_revAlgEquiv_matchedSummandOne]))

/-- Coercion of `unop (matchedSummandRevAlgEquiv R M k x)` to `StrandsAlgebra R (Fin n)` equals
`unop (revAlgEquiv n x)`. -/
@[simp, grind =]
theorem coe_unop_matchedSummandRevAlgEquiv [DecidableEq β] {n k : ℕ} (M : Fin n → β)
    (x : matchedSummand R M k) :
    ((unop (matchedSummandRevAlgEquiv R M k x) : matchedSummand R (M ∘ Fin.rev) k) :
      TauCeti.StrandsAlgebra R (Fin n)) =
      unop (revAlgEquiv n (x : TauCeti.StrandsAlgebra R (Fin n))) := by
  rfl

/-- `matchedSummandRevAlgEquiv` commutes with the restricted `k`-strand summand differential. -/
theorem unop_matchedSummandRevAlgEquiv_matchedSummandDifferential [DecidableEq β] {n k : ℕ}
    (M : Fin n → β) (x : matchedSummand R M k) :
    unop (matchedSummandRevAlgEquiv R M k (matchedSummandDifferential R M k x)) =
      matchedSummandDifferential R (M ∘ Fin.rev) k (unop (matchedSummandRevAlgEquiv R M k x)) :=
  Subtype.ext (by simp [unop_revAlgEquiv_differential])

end SummandReversal

end StrandsAlgebra

/-! ### Canonical reversal opposite-algebra isomorphism `A(Z) ≃ₐ[R] A(-Z)ᵐᵒᵖ` -/

namespace PointedMatchedCircle

open TauCeti TauCeti.PointedMatchedCircle

section ReversalOppositeAlgebra

variable {n : ℕ}

/-- The unordered pair of `i` in the reversed pointed matched circle `-Z` is the image under
`Fin.revPerm` of the unordered pair of `i.rev` in `Z`. -/
@[scoped simp, scoped grind =]
theorem reverse_pair_apply (Z : TauCeti.PointedMatchedCircle n) (i : Fin n) :
    Z.reverse.pair i = (Z.pair i.rev).map Fin.revPerm := by
  rw [pair_def, pair_def, reverse_matching_apply, Sym2.map_mk, Fin.revPerm_apply,
    Fin.revPerm_apply, Fin.rev_rev]

/-- Two points have the same matched pair in `-Z` if and only if their `Fin.rev`-reflections have
the same matched pair in `Z`. -/
@[scoped grind =]
theorem reverse_pair_eq_iff (Z : TauCeti.PointedMatchedCircle n) {i j : Fin n} :
    Z.reverse.pair i = Z.reverse.pair j ↔ Z.pair i.rev = Z.pair j.rev := by
  rw [reverse_pair_apply Z i, reverse_pair_apply Z j]
  exact (Sym2.map.injective Fin.revPerm.injective).eq_iff

/-- The matched pairs of `-Z` are the images of the matched pairs of `Z` under
`Sym2.map Fin.revPerm`. -/
@[simp]
theorem pairs_reverse (Z : TauCeti.PointedMatchedCircle n) :
    pairs Z.reverse = (pairs Z).image (Sym2.map Fin.revPerm) := by
  ext p
  simp only [mem_pairs_iff, Finset.mem_image]
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨Z.pair i.rev, ⟨i.rev, rfl⟩, (reverse_pair_apply Z i).symm⟩
  · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
    exact ⟨i.rev, by rw [reverse_pair_apply, Fin.rev_rev]⟩

/-- **Canonical reversal isomorphism `A(Z) ≃ₐ[R] A(-Z)ᵐᵒᵖ`.** Composing half-turn strand rotation
(`TauCeti.StrandsAlgebra.matchedRevAlgEquiv`) with kernel invariance
(`PaperLib.StrandsAlgebra.matchedKernelAlgEquiv`) identifies the bordered strands algebra of `Z`
with the opposite algebra of `-Z`. -/
noncomputable def matchedAlgEquivReverse (R : Type*) [CommSemiring R]
    (Z : TauCeti.PointedMatchedCircle n) :
    TauCeti.StrandsAlgebra.matchedSubalgebra R Z.pair ≃ₐ[R]
      (TauCeti.StrandsAlgebra.matchedSubalgebra R Z.reverse.pair)ᵐᵒᵖ :=
  (TauCeti.StrandsAlgebra.matchedRevAlgEquiv R Z.pair).trans
    (AlgEquiv.op (PaperLib.StrandsAlgebra.matchedKernelAlgEquiv
      fun _ _ ↦ (reverse_pair_eq_iff Z).symm))

/-- Explicit composite definition of `matchedAlgEquivReverse`. -/
theorem matchedAlgEquivReverse_def (R : Type*) [CommSemiring R]
    (Z : TauCeti.PointedMatchedCircle n) :
    matchedAlgEquivReverse R Z =
      (TauCeti.StrandsAlgebra.matchedRevAlgEquiv R Z.pair).trans
        (AlgEquiv.op (PaperLib.StrandsAlgebra.matchedKernelAlgEquiv
          fun _ _ ↦ (reverse_pair_eq_iff Z).symm)) := by
  rfl

/-- Coercion of `unop (matchedAlgEquivReverse R Z x)` to `StrandsAlgebra R (Fin n)` equals
`unop (TauCeti.StrandsAlgebra.revAlgEquiv n x)`. -/
@[simp, grind =]
theorem coe_unop_matchedAlgEquivReverse (R : Type*) [CommSemiring R]
    (Z : TauCeti.PointedMatchedCircle n) (x : TauCeti.StrandsAlgebra.matchedSubalgebra R Z.pair) :
    ((unop (matchedAlgEquivReverse R Z x) :
        TauCeti.StrandsAlgebra.matchedSubalgebra R Z.reverse.pair) :
      TauCeti.StrandsAlgebra R (Fin n)) =
      unop (TauCeti.StrandsAlgebra.revAlgEquiv n (x : TauCeti.StrandsAlgebra R (Fin n))) := by
  simp [matchedAlgEquivReverse_def, AlgEquiv.op]

/-- Under `matchedAlgEquivReverse`, the idempotent `I(s)` of `A(Z)` maps to `op` of the idempotent
of `A(-Z)` on the `Fin.revPerm`-relabelled set of pairs. -/
@[simp]
theorem matchedAlgEquivReverse_matchedIdem (R : Type*) [CommSemiring R]
    (Z : TauCeti.PointedMatchedCircle n) (s : Finset (Sym2 (Fin n))) :
    matchedAlgEquivReverse R Z
        ⟨TauCeti.StrandsAlgebra.matchedIdem R Z.pair s,
          TauCeti.StrandsAlgebra.matchedIdem_mem_matchedSubalgebra Z.pair s⟩ =
      op ⟨TauCeti.StrandsAlgebra.matchedIdem R Z.reverse.pair (s.image (Sym2.map Fin.revPerm)),
        TauCeti.StrandsAlgebra.matchedIdem_mem_matchedSubalgebra Z.reverse.pair _⟩ := by
  refine unop_injective (Subtype.ext ?_)
  dsimp only [unop_op]
  rw [coe_unop_matchedAlgEquivReverse R Z, TauCeti.StrandsAlgebra.unop_revAlgEquiv_apply,
    TauCeti.StrandsAlgebra.reverseAlgEquiv_matchedIdem, unop_op,
    TauCeti.StrandsAlgebra.mapAlgEquiv_matchedIdem Fin.revOrderIso (M' := Z.pair ∘ Fin.rev)
      (fun i ↦ by simp)]
  have hcomp : Z.reverse.pair = Sym2.map Fin.revPerm ∘ (Z.pair ∘ Fin.rev) :=
    funext fun i ↦ reverse_pair_apply Z i
  rw [hcomp, PaperLib.StrandsAlgebra.matchedIdem_comp_of_injective
    (Sym2.map.injective Fin.revPerm.injective)]

/-- Applying `matchedAlgEquivReverse` for `Z` and then for `-Z` is the identity on the ambient
strands algebra. -/
theorem coe_unop_matchedAlgEquivReverse_unop_matchedAlgEquivReverse (R : Type*) [CommSemiring R]
    (Z : TauCeti.PointedMatchedCircle n) (x : TauCeti.StrandsAlgebra.matchedSubalgebra R Z.pair) :
    ((unop (matchedAlgEquivReverse R Z.reverse (unop (matchedAlgEquivReverse R Z x))) :
        TauCeti.StrandsAlgebra.matchedSubalgebra R Z.reverse.reverse.pair) :
      TauCeti.StrandsAlgebra R (Fin n)) = x := by
  simp [PaperLib.StrandsAlgebra.unop_revAlgEquiv_unop_revAlgEquiv]

/-- Involutivity of `matchedAlgEquivReverse` along `Z.reverse_reverse`. -/
@[simp]
theorem matchedKernelAlgEquiv_unop_matchedAlgEquivReverse_twice (R : Type*) [CommSemiring R]
    (Z : TauCeti.PointedMatchedCircle n) (x : TauCeti.StrandsAlgebra.matchedSubalgebra R Z.pair) :
    PaperLib.StrandsAlgebra.matchedKernelAlgEquiv (fun i j ↦ by rw [Z.reverse_reverse])
      (unop (matchedAlgEquivReverse R Z.reverse (unop (matchedAlgEquivReverse R Z x)))) = x :=
  Subtype.ext (coe_unop_matchedAlgEquivReverse_unop_matchedAlgEquivReverse R Z x)

/-- **Differential compatibility of `A(Z) ≃ₐ[R] A(-Z)ᵐᵒᵖ`.** -/
theorem unop_matchedAlgEquivReverse_matchedDifferential (R : Type*) [CommSemiring R]
    (Z : TauCeti.PointedMatchedCircle n) (x : TauCeti.StrandsAlgebra.matchedSubalgebra R Z.pair) :
    unop (matchedAlgEquivReverse R Z (TauCeti.StrandsAlgebra.matchedDifferential R Z.pair x)) =
      TauCeti.StrandsAlgebra.matchedDifferential R Z.reverse.pair
        (unop (matchedAlgEquivReverse R Z x)) :=
  Subtype.ext (by simp [TauCeti.StrandsAlgebra.unop_revAlgEquiv_differential])

/-- **Canonical occupancy-summand reversal isomorphism `A(Z, k) ≃ₐ[R] A(-Z, k)ᵐᵒᵖ`.** Identifies
the `k`-strand occupancy summand of `Z` with the opposite algebra of the `k`-strand occupancy
summand of `-Z`. -/
noncomputable def matchedSummandAlgEquivReverse (R : Type*) [CommSemiring R]
    (Z : TauCeti.PointedMatchedCircle n) (k : ℕ) :
    TauCeti.StrandsAlgebra.matchedSummand R Z.pair k ≃ₐ[R]
      (TauCeti.StrandsAlgebra.matchedSummand R Z.reverse.pair k)ᵐᵒᵖ :=
  (PaperLib.StrandsAlgebra.matchedSummandRevAlgEquiv R Z.pair k).trans
    (AlgEquiv.op (PaperLib.StrandsAlgebra.matchedSummandKernelAlgEquiv k
      fun _ _ ↦ (reverse_pair_eq_iff Z).symm))

/-- Explicit composite definition of `matchedSummandAlgEquivReverse`. -/
theorem matchedSummandAlgEquivReverse_def (R : Type*) [CommSemiring R]
    (Z : TauCeti.PointedMatchedCircle n) (k : ℕ) :
    matchedSummandAlgEquivReverse R Z k =
      (PaperLib.StrandsAlgebra.matchedSummandRevAlgEquiv R Z.pair k).trans
        (AlgEquiv.op (PaperLib.StrandsAlgebra.matchedSummandKernelAlgEquiv k
          fun _ _ ↦ (reverse_pair_eq_iff Z).symm)) := by
  rfl

/-- Coercion of `unop (matchedSummandAlgEquivReverse R Z k x)` to `StrandsAlgebra R (Fin n)` equals
`unop (TauCeti.StrandsAlgebra.revAlgEquiv n x)`. -/
@[simp, grind =]
theorem coe_unop_matchedSummandAlgEquivReverse (R : Type*) [CommSemiring R]
    (Z : TauCeti.PointedMatchedCircle n) (k : ℕ)
    (x : TauCeti.StrandsAlgebra.matchedSummand R Z.pair k) :
    ((unop (matchedSummandAlgEquivReverse R Z k x) :
        TauCeti.StrandsAlgebra.matchedSummand R Z.reverse.pair k) :
      TauCeti.StrandsAlgebra R (Fin n)) =
      unop (TauCeti.StrandsAlgebra.revAlgEquiv n (x : TauCeti.StrandsAlgebra R (Fin n))) := by
  simp [matchedSummandAlgEquivReverse_def, AlgEquiv.op]

/-- Applying `matchedSummandAlgEquivReverse` for `Z` and then for `-Z` is the identity on the
ambient strands algebra. -/
theorem coe_unop_matchedSummandAlgEquivReverse_unop_matchedSummandAlgEquivReverse
    (R : Type*) [CommSemiring R] (Z : TauCeti.PointedMatchedCircle n) (k : ℕ)
    (x : TauCeti.StrandsAlgebra.matchedSummand R Z.pair k) :
    ((unop (matchedSummandAlgEquivReverse R Z.reverse k
        (unop (matchedSummandAlgEquivReverse R Z k x))) :
        TauCeti.StrandsAlgebra.matchedSummand R Z.reverse.reverse.pair k) :
      TauCeti.StrandsAlgebra R (Fin n)) = x := by
  simp [PaperLib.StrandsAlgebra.unop_revAlgEquiv_unop_revAlgEquiv]

/-- Involutivity of `matchedSummandAlgEquivReverse` along `Z.reverse_reverse`. -/
@[simp]
theorem matchedSummandKernelAlgEquiv_unop_matchedSummandAlgEquivReverse_twice
    (R : Type*) [CommSemiring R] (Z : TauCeti.PointedMatchedCircle n) (k : ℕ)
    (x : TauCeti.StrandsAlgebra.matchedSummand R Z.pair k) :
    PaperLib.StrandsAlgebra.matchedSummandKernelAlgEquiv k (fun i j ↦ by rw [Z.reverse_reverse])
      (unop (matchedSummandAlgEquivReverse R Z.reverse k
        (unop (matchedSummandAlgEquivReverse R Z k x)))) = x :=
  Subtype.ext (coe_unop_matchedSummandAlgEquivReverse_unop_matchedSummandAlgEquivReverse R Z k x)

/-- **Differential compatibility of `A(Z, k) ≃ₐ[R] A(-Z, k)ᵐᵒᵖ`.** -/
theorem unop_matchedSummandAlgEquivReverse_matchedSummandDifferential (R : Type*) [CommSemiring R]
    (Z : TauCeti.PointedMatchedCircle n) (k : ℕ)
    (x : TauCeti.StrandsAlgebra.matchedSummand R Z.pair k) :
    unop (matchedSummandAlgEquivReverse R Z k
        (TauCeti.StrandsAlgebra.matchedSummandDifferential R Z.pair k x)) =
      TauCeti.StrandsAlgebra.matchedSummandDifferential R Z.reverse.pair k
        (unop (matchedSummandAlgEquivReverse R Z k x)) :=
  Subtype.ext (by simp [TauCeti.StrandsAlgebra.unop_revAlgEquiv_differential])

end ReversalOppositeAlgebra

end PointedMatchedCircle

end PaperLib
