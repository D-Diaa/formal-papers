module

public import PaperLib.RepresentationTheory.RealReductive.PaulConservationIndex
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Finset.Sort

/-!
# Discrete-Series Harish-Chandra Parameter Transfer for Real Unitary Theta Lifts

For an equal-rank real unitary group `U(r, s)` (`r + s = n`) and its determinantal metaplectic
cover paired with `U(p, q)` (`p + q = m ≥ n`, excess dimension `k = m - n`), discrete series
representations `π_Λ` are parameterized modulo the compact Weyl group `S_r × S_s` by regular
Harish-Chandra parameters whose doubled coordinates `(2 α_1 > ... > 2 α_r, 2 β_1 > ... > 2 β_s)`
have uniform parity `m + n - 1 (mod 2)` and pairwise distinct entries across both blocks.

In Theorem 6.1 of *Howe correspondence for real unitary groups* (1998), Annegret Paul determined
the explicit theta lifts of discrete series representations in the chamber-separated range
`m - n < |2 α_i|, |2 β_j|`:
1. Counting positive and negative entries `(r₊, r₋)` in the `U(r)`-block and `(s₊, s₋)` in the
   `U(s)`-block defines the base target signature `(p₀(Λ), q₀(Λ)) = (r₊ + s₋, r₋ + s₊)` of
   ambient dimension `r + s = n`, transferring `{2 α_i > 0} ∪ {2 β_j < 0}` to the positive
   compact block and `{2 β_j > 0} ∪ {2 α_i < 0}` to the negative compact block.
2. Adjoining the neutral central string
   `S_k = {k - 1, k - 3, ..., -(k - 1)}` of length `k = m - n` in its entirety to either the
   positive compact block or the negative compact block produces the two discrete-series theta
   lifts `plusDiscreteLift Λ k` on `U(p₀(Λ) + k, q₀(Λ))` and `minusDiscreteLift Λ k` on
   `U(p₀(Λ), q₀(Λ) + k)` (which coincide at `k = 0` and live in distinct Witt towers `d₀ ± k`
   for `k ≥ 1`).
3. Deleting `S_k` via `inverseDiscreteLift` recovers `Λ` on the nose, and compatible Kudla
   splitting shifts `DualSplittingShift` conjugate metaplectic discrete-series transfer into linear
   `U(r, s) ↔ U(p, q)` discrete-series transfer.

## Main declarations

* `RealReductive.DiscreteThetaParameter.DoubledHCParameter`
* `RealReductive.DiscreteThetaParameter.IsRegularHCParameter`
* `RealReductive.DiscreteThetaParameter.HasTargetCoverParity`
* `RealReductive.DiscreteThetaParameter.IsChamberSeparated`
* `RealReductive.DiscreteThetaParameter.neutralStringSet`
* `RealReductive.DiscreteThetaParameter.plusDiscreteLift`
* `RealReductive.DiscreteThetaParameter.minusDiscreteLift`
* `RealReductive.DiscreteThetaParameter.inverseDiscreteLift`
* `RealReductive.DiscreteThetaParameter.inverseDiscreteLift_plusDiscreteLift`
* `RealReductive.DiscreteThetaParameter.inverseDiscreteLift_minusDiscreteLift`
* `RealReductive.DiscreteThetaParameter.isDiscreteThetaLiftAt_iff`
* `RealReductive.DiscreteThetaParameter.DualSplittingShift`
* `RealReductive.DiscreteThetaParameter.linearPlusDiscreteLift`

## References

* A. Paul, *Howe correspondence for real unitary groups*, J. Funct. Anal. **159** (1998),
  384–431, Theorem 0.1 and Theorem 6.1.
* A. Paul, *Howe correspondence for real unitary groups II*, Proc. Amer. Math. Soc. **128**
  (2000), 3129–3136, Theorem 1.4.
-/

@[expose] public section

namespace RealReductive.DiscreteThetaParameter

open RealReductive.PaulConservationIndex

/-! ### 1. Strictly Decreasing Finite-Set Enumeration and Uniqueness -/

/-- Strictly decreasing `Fin k → ℤ` enumeration of a finite integer set `S : Finset ℤ` of
cardinality `S.card = k`, defined by reversing `Finset.orderEmbOfFin`. -/
def descTupleOfFinset (S : Finset ℤ) {k : ℕ} (hk : S.card = k) (i : Fin k) : ℤ :=
  S.orderEmbOfFin hk i.rev

theorem descTupleOfFinset_mem (S : Finset ℤ) {k : ℕ} (hk : S.card = k) (i : Fin k) :
    descTupleOfFinset S hk i ∈ S :=
  S.orderEmbOfFin_mem hk i.rev

theorem strictAnti_descTupleOfFinset (S : Finset ℤ) {k : ℕ} (hk : S.card = k) :
    StrictAnti (descTupleOfFinset S hk) := by
  intro i j hij
  exact (S.orderEmbOfFin hk).strictMono (Fin.rev_lt_rev.mpr hij)

@[scoped simp]
theorem image_descTupleOfFinset_univ (S : Finset ℤ) {k : ℕ} (hk : S.card = k) :
    Finset.image (descTupleOfFinset S hk) Finset.univ = S := by
  ext x
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨i, rfl⟩
    exact descTupleOfFinset_mem S hk i
  · intro hx
    have hx' : x ∈ Finset.image (S.orderEmbOfFin hk) Finset.univ := by
      rw [Finset.image_orderEmbOfFin_univ]
      exact hx
    rcases Finset.mem_image.mp hx' with ⟨j, _, rfl⟩
    refine ⟨j.rev, ?_⟩
    dsimp [descTupleOfFinset]
    rw [Fin.rev_rev]

/-- Any strictly decreasing map `f : Fin k → ℤ` into a finite set `S` of cardinality `k` coincides
with `descTupleOfFinset S hk`. -/
theorem eq_descTupleOfFinset_of_strictAnti {S : Finset ℤ} {k : ℕ} (hk : S.card = k)
    {f : Fin k → ℤ} (hfs : ∀ i : Fin k, f i ∈ S) (hanti : StrictAnti f) :
    f = descTupleOfFinset S hk := by
  have hmono : StrictMono (fun j : Fin k => f j.rev) := by
    intro j₁ j₂ hj
    exact hanti (Fin.rev_lt_rev.mpr hj)
  have huniq : (fun j : Fin k => f j.rev) = S.orderEmbOfFin hk :=
    Finset.orderEmbOfFin_unique hk (fun j => hfs j.rev) hmono
  ext i
  have hi := congr_fun huniq i.rev
  change f i.rev.rev = S.orderEmbOfFin hk i.rev at hi
  rw [Fin.rev_rev] at hi
  exact hi

/-! ### 2. Doubled Harish-Chandra Parameters, Regularity, Cover Parity, and Sign Counts -/

/-- Doubled Harish-Chandra parameter `(2 α_1, ..., 2 α_r; 2 β_1, ..., 2 β_s)` of a discrete
series representation of the determinantal cover of `U(r, s)` relative to its maximal compact
subgroup `U(r) × U(s)` (Paul 1998, Section 1.2 and Section 6). -/
@[scoped ext]
structure DoubledHCParameter where
  /-- Signature `(r, s)` of the source real unitary group `U(r, s)`. -/
  sig : HermitianSignature
  /-- Doubled compact `U(r)`-block Harish-Chandra coordinates `2 α_1, ..., 2 α_r ∈ ℤ`. -/
  posCoords : Fin sig.pos → ℤ
  /-- Doubled compact `U(s)`-block Harish-Chandra coordinates `2 β_1, ..., 2 β_s ∈ ℤ`. -/
  negCoords : Fin sig.neg → ℤ

/-- Ground Harish-Chandra parameter `(13, 9, 7, -5; 11, -15)` of a strongly separated linear
discrete series of `U(4, 2)`. -/
def indefiniteU42LinearParam : DoubledHCParameter where
  sig := indefiniteU42Signature
  posCoords := ![13, 9, 7, -5]
  negCoords := ![11, -15]

/-- Ground Harish-Chandra parameter `(9, -5; 11, 7, -3, -13)` of a balanced strongly separated
linear discrete series of `U(2, 4)`. -/
def indefiniteU24BalancedParam : DoubledHCParameter where
  sig := indefiniteU24Signature
  posCoords := ![9, -5]
  negCoords := ![11, 7, -3, -13]

/-- Ground Harish-Chandra parameter `(8, -4, -10; 6, -2)` of a linear discrete series of `U(3, 2)`
paired with even-dimensional Hermitian spaces. -/
def indefiniteU32EvenParam : DoubledHCParameter where
  sig := indefiniteU32Signature
  posCoords := ![8, -4, -10]
  negCoords := ![6, -2]

/-- Ground Harish-Chandra parameter `(11, 7, -5; 9, -3)` of a strongly chamber-separated genuine
discrete series of the double cover of `U(3, 2)` paired with odd-dimensional Hermitian spaces. -/
def indefiniteU32StrongOddParam : DoubledHCParameter where
  sig := indefiniteU32Signature
  posCoords := ![11, 7, -5]
  negCoords := ![9, -3]

/-- Regularity and `W_K`-dominance of a doubled Harish-Chandra parameter: both compact blocks are
strictly decreasing, cross-block entries are disjoint, and all coordinates share a common parity
modulo `2` (Paul 1998, Section 1.2). -/
def IsRegularHCParameter (Λ : DoubledHCParameter) : Prop :=
  StrictAnti Λ.posCoords ∧
    StrictAnti Λ.negCoords ∧
    (∀ (i : Fin Λ.sig.pos) (j : Fin Λ.sig.neg), Λ.posCoords i ≠ Λ.negCoords j) ∧
    ∃ ε : ℕ, ε < 2 ∧
      (∀ i : Fin Λ.sig.pos, (Λ.posCoords i).natAbs % 2 = ε) ∧
      (∀ j : Fin Λ.sig.neg, (Λ.negCoords j).natAbs % 2 = ε)

/-- Metaplectic cover-parity compatibility `2 λ_i ≡ m + n - 1 (mod 2)` (written subtraction-free
as `(m + n + 1) % 2`) for pairing `Λ` on `U(r, s)` (`r + s = n`) with a Hermitian space of
target dimension `m` (Paul 1998, Section 1.2). -/
def HasTargetCoverParity (Λ : DoubledHCParameter) (m : ℕ) : Prop :=
  (∀ i : Fin Λ.sig.pos, (Λ.posCoords i).natAbs % 2 = (m + Λ.sig.ambientDim + 1) % 2) ∧
    (∀ j : Fin Λ.sig.neg, (Λ.negCoords j).natAbs % 2 = (m + Λ.sig.ambientDim + 1) % 2)

/-- Linear Harish-Chandra parity `2 λ_i ≡ n - 1 (mod 2)` for genuine linear discrete series of
the matrix group `U(r, s)` itself (`m ≡ 0 (mod 2)`). -/
def HasLinearHCParity (Λ : DoubledHCParameter) : Prop :=
  HasTargetCoverParity Λ 0

/-- Strict chamber separation `k < |2 α_i|` and `k < |2 β_j|` from the neutral string of excess
length `k = m - n` (Paul 1998, Theorem 6.1). -/
def IsChamberSeparated (Λ : DoubledHCParameter) (k : ℕ) : Prop :=
  (∀ i : Fin Λ.sig.pos, k < (Λ.posCoords i).natAbs) ∧
    (∀ j : Fin Λ.sig.neg, k < (Λ.negCoords j).natAbs)

/-- All four higher-rank ground Harish-Chandra parameters satisfy `IsRegularHCParameter`. -/
theorem groundHCParameters_regular :
    IsRegularHCParameter indefiniteU42LinearParam ∧
      IsRegularHCParameter indefiniteU24BalancedParam ∧
      IsRegularHCParameter indefiniteU32EvenParam ∧
      IsRegularHCParameter indefiniteU32StrongOddParam := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, ⟨1, by decide, by decide, by decide⟩⟩
  · exact ⟨by decide, by decide, by decide, ⟨1, by decide, by decide, by decide⟩⟩
  · exact ⟨by decide, by decide, by decide, ⟨0, by decide, by decide, by decide⟩⟩
  · exact ⟨by decide, by decide, by decide, ⟨1, by decide, by decide, by decide⟩⟩

/-- Ground Harish-Chandra parameters satisfy target cover-parity compatibility, linear parity
(on `U(4, 2)`, `U(2, 4)`, and `U(3, 2)`), and strict chamber separation. -/
theorem groundHCParameters_parity_and_separated :
    HasLinearHCParity indefiniteU42LinearParam ∧
      HasLinearHCParity indefiniteU24BalancedParam ∧
      HasLinearHCParity indefiniteU32EvenParam ∧
      HasTargetCoverParity indefiniteU32EvenParam 6 ∧
      HasTargetCoverParity indefiniteU32StrongOddParam 7 ∧
      IsChamberSeparated indefiniteU42LinearParam 2 ∧
      IsChamberSeparated indefiniteU24BalancedParam 2 ∧
      IsChamberSeparated indefiniteU32EvenParam 1 ∧
      IsChamberSeparated indefiniteU32StrongOddParam 2 := by
  refine ⟨⟨by decide, by decide⟩, ⟨by decide, by decide⟩, ⟨by decide, by decide⟩,
    ⟨by decide, by decide⟩, ⟨by decide, by decide⟩, ⟨by decide, by decide⟩,
    ⟨by decide, by decide⟩, ⟨by decide, by decide⟩, ⟨by decide, by decide⟩⟩

namespace DoubledHCParameter

/-- Finite set of doubled coordinates in the `U(r)`-block of `Λ`. -/
def posCoordSet (Λ : DoubledHCParameter) : Finset ℤ :=
  Finset.image Λ.posCoords Finset.univ

/-- Finite set of doubled coordinates in the `U(s)`-block of `Λ`. -/
def negCoordSet (Λ : DoubledHCParameter) : Finset ℤ :=
  Finset.image Λ.negCoords Finset.univ

/-- Positive coordinates `{2 α_i > 0}` inside the `U(r)`-block. -/
def posPlusSet (Λ : DoubledHCParameter) : Finset ℤ :=
  Λ.posCoordSet.filter (fun z => 0 < z)

/-- Negative coordinates `{2 α_i < 0}` inside the `U(r)`-block. -/
def posMinusSet (Λ : DoubledHCParameter) : Finset ℤ :=
  Λ.posCoordSet.filter (fun z => z < 0)

/-- Positive coordinates `{2 β_j > 0}` inside the `U(s)`-block. -/
def negPlusSet (Λ : DoubledHCParameter) : Finset ℤ :=
  Λ.negCoordSet.filter (fun z => 0 < z)

/-- Negative coordinates `{2 β_j < 0}` inside the `U(s)`-block. -/
def negMinusSet (Λ : DoubledHCParameter) : Finset ℤ :=
  Λ.negCoordSet.filter (fun z => z < 0)

/-- Base positive transferred set `{2 α_i > 0} ∪ {2 β_j < 0}` (Paul 1998, Theorem 6.1). -/
def basePosFinset (Λ : DoubledHCParameter) : Finset ℤ :=
  Λ.posPlusSet ∪ Λ.negMinusSet

/-- Base negative transferred set `{2 β_j > 0} ∪ {2 α_i < 0}` (Paul 1998, Theorem 6.1). -/
def baseNegFinset (Λ : DoubledHCParameter) : Finset ℤ :=
  Λ.negPlusSet ∪ Λ.posMinusSet

/-- Base discrete-series target signature `(r₊ + s₋, r₋ + s₊)` at excess `k = 0` (`m = n`). -/
def baseTargetSig (Λ : DoubledHCParameter) : HermitianSignature where
  pos := Λ.basePosFinset.card
  neg := Λ.baseNegFinset.card

theorem card_posCoordSet_of_regular {Λ : DoubledHCParameter} (hreg : IsRegularHCParameter Λ) :
    Λ.posCoordSet.card = Λ.sig.pos := by
  dsimp [posCoordSet]
  rw [Finset.card_image_of_injective _ hreg.1.injective, Finset.card_univ, Fintype.card_fin]

theorem card_negCoordSet_of_regular {Λ : DoubledHCParameter} (hreg : IsRegularHCParameter Λ) :
    Λ.negCoordSet.card = Λ.sig.neg := by
  dsimp [negCoordSet]
  rw [Finset.card_image_of_injective _ hreg.2.1.injective, Finset.card_univ, Fintype.card_fin]

theorem disjoint_posCoordSet_negCoordSet {Λ : DoubledHCParameter}
    (hreg : IsRegularHCParameter Λ) :
    Disjoint Λ.posCoordSet Λ.negCoordSet := by
  rw [Finset.disjoint_left]
  intro z hz1 hz2
  rcases Finset.mem_image.mp hz1 with ⟨i, _, rfl⟩
  rcases Finset.mem_image.mp hz2 with ⟨j, _, hj⟩
  exact hreg.2.2.1 i j hj.symm

/-- Two regular doubled Harish-Chandra parameters are equal if and only if they have the same
`U(r)`-coordinate set and the same `U(s)`-coordinate set. -/
theorem eq_iff_coordSets_eq {Λ₁ Λ₂ : DoubledHCParameter}
    (hreg₁ : IsRegularHCParameter Λ₁) (hreg₂ : IsRegularHCParameter Λ₂) :
    Λ₁ = Λ₂ ↔ Λ₁.posCoordSet = Λ₂.posCoordSet ∧ Λ₁.negCoordSet = Λ₂.negCoordSet := by
  constructor
  · rintro rfl
    exact ⟨rfl, rfl⟩
  · rintro ⟨hpos, hneg⟩
    have hsig : Λ₁.sig = Λ₂.sig := by
      ext
      · rw [← card_posCoordSet_of_regular hreg₁, ← card_posCoordSet_of_regular hreg₂, hpos]
      · rw [← card_negCoordSet_of_regular hreg₁, ← card_negCoordSet_of_regular hreg₂, hneg]
    cases Λ₁ with
    | mk sig₁ pos₁ neg₁ =>
      cases Λ₂ with
      | mk sig₂ pos₂ neg₂ =>
        dsimp at hsig
        subst hsig
        let Λ₁' : DoubledHCParameter := { sig := sig₁, posCoords := pos₁, negCoords := neg₁ }
        have hcp : Λ₁'.posCoordSet.card = sig₁.pos :=
          card_posCoordSet_of_regular hreg₁
        have hcq : Λ₁'.negCoordSet.card = sig₁.neg :=
          card_negCoordSet_of_regular hreg₁
        have hp_eq1 : pos₁ = descTupleOfFinset Λ₁'.posCoordSet hcp :=
          eq_descTupleOfFinset_of_strictAnti hcp
            (fun i => Finset.mem_image_of_mem pos₁ (Finset.mem_univ i)) hreg₁.1
        have hp_eq2 : pos₂ = descTupleOfFinset Λ₁'.posCoordSet hcp := by
          refine eq_descTupleOfFinset_of_strictAnti hcp ?_ hreg₂.1
          intro i
          have hi : pos₂ i ∈ Finset.image pos₂ Finset.univ :=
            Finset.mem_image_of_mem pos₂ (Finset.mem_univ i)
          dsimp [posCoordSet] at hpos
          dsimp [Λ₁', posCoordSet]
          rwa [hpos]
        have hq_eq1 : neg₁ = descTupleOfFinset Λ₁'.negCoordSet hcq :=
          eq_descTupleOfFinset_of_strictAnti hcq
            (fun j => Finset.mem_image_of_mem neg₁ (Finset.mem_univ j)) hreg₁.2.1
        have hq_eq2 : neg₂ = descTupleOfFinset Λ₁'.negCoordSet hcq := by
          refine eq_descTupleOfFinset_of_strictAnti hcq ?_ hreg₂.2.1
          intro j
          have hj : neg₂ j ∈ Finset.image neg₂ Finset.univ :=
            Finset.mem_image_of_mem neg₂ (Finset.mem_univ j)
          dsimp [negCoordSet] at hneg
          dsimp [Λ₁', negCoordSet]
          rwa [hneg]
        rw [hp_eq1, hp_eq2, hq_eq1, hq_eq2]

theorem ne_zero_of_chamberSeparated {Λ : DoubledHCParameter} {k : ℕ}
    (hsep : IsChamberSeparated Λ k) {z : ℤ}
    (hz : z ∈ Λ.posCoordSet ∪ Λ.negCoordSet) :
    k < z.natAbs ∧ z ≠ 0 := by
  rcases Finset.mem_union.mp hz with hzp | hzn
  · rcases Finset.mem_image.mp hzp with ⟨i, _, rfl⟩
    have hk := hsep.1 i
    exact ⟨hk, by omega⟩
  · rcases Finset.mem_image.mp hzn with ⟨j, _, rfl⟩
    have hk := hsep.2 j
    exact ⟨hk, by omega⟩

theorem posCoordSet_eq_of_chamberSeparated {Λ : DoubledHCParameter} {k : ℕ}
    (hsep : IsChamberSeparated Λ k) :
    Λ.posPlusSet ∪ Λ.posMinusSet = Λ.posCoordSet := by
  ext z
  simp only [posPlusSet, posMinusSet, Finset.mem_union, Finset.mem_filter]
  constructor
  · rintro (⟨hz, _⟩ | ⟨hz, _⟩)
    · exact hz
    · exact hz
  · intro hz
    have hne := (ne_zero_of_chamberSeparated hsep (Finset.mem_union_left _ hz)).2
    by_cases hgt : 0 < z
    · exact Or.inl ⟨hz, hgt⟩
    · exact Or.inr ⟨hz, by omega⟩

theorem negCoordSet_eq_of_chamberSeparated {Λ : DoubledHCParameter} {k : ℕ}
    (hsep : IsChamberSeparated Λ k) :
    Λ.negPlusSet ∪ Λ.negMinusSet = Λ.negCoordSet := by
  ext z
  simp only [negPlusSet, negMinusSet, Finset.mem_union, Finset.mem_filter]
  constructor
  · rintro (⟨hz, _⟩ | ⟨hz, _⟩)
    · exact hz
    · exact hz
  · intro hz
    have hne := (ne_zero_of_chamberSeparated hsep (Finset.mem_union_right _ hz)).2
    by_cases hgt : 0 < z
    · exact Or.inl ⟨hz, hgt⟩
    · exact Or.inr ⟨hz, by omega⟩

/-- Under regularity and chamber separation, `basePosFinset` and `baseNegFinset` are disjoint
and their cardinalities sum to `r + s = Λ.sig.ambientDim`. -/
theorem ambientDim_baseTargetSig_eq {Λ : DoubledHCParameter} {k : ℕ}
    (hreg : IsRegularHCParameter Λ) (hsep : IsChamberSeparated Λ k) :
    Disjoint Λ.basePosFinset Λ.baseNegFinset ∧
      Λ.basePosFinset ∪ Λ.baseNegFinset = Λ.posCoordSet ∪ Λ.negCoordSet ∧
      Λ.baseTargetSig.ambientDim = Λ.sig.ambientDim := by
  have hdisj_pn := disjoint_posCoordSet_negCoordSet hreg
  have hdisj : Disjoint Λ.basePosFinset Λ.baseNegFinset := by
    rw [Finset.disjoint_left]
    intro z hz1 hz2
    simp only [basePosFinset, baseNegFinset, posPlusSet, negMinusSet, negPlusSet, posMinusSet,
      Finset.mem_union, Finset.mem_filter] at hz1 hz2
    rcases hz1 with ⟨hzp, hgt⟩ | ⟨hzn, hlt⟩
    · rcases hz2 with ⟨hzn', _⟩ | ⟨_, hlt'⟩
      · exact Finset.disjoint_left.mp hdisj_pn hzp hzn'
      · omega
    · rcases hz2 with ⟨_, hgt'⟩ | ⟨hzp', _⟩
      · omega
      · exact Finset.disjoint_left.mp hdisj_pn hzp' hzn
  have hunion : Λ.basePosFinset ∪ Λ.baseNegFinset = Λ.posCoordSet ∪ Λ.negCoordSet := by
    calc
      Λ.basePosFinset ∪ Λ.baseNegFinset =
          (Λ.posPlusSet ∪ Λ.posMinusSet) ∪ (Λ.negPlusSet ∪ Λ.negMinusSet) := by
        ext z
        simp only [basePosFinset, baseNegFinset, Finset.mem_union]
        tauto
      _ = Λ.posCoordSet ∪ Λ.negCoordSet := by
        rw [posCoordSet_eq_of_chamberSeparated hsep,
          negCoordSet_eq_of_chamberSeparated hsep]
  refine ⟨hdisj, hunion, ?_⟩
  dsimp [baseTargetSig]
  rw [HermitianSignature.ambientDim_mk, HermitianSignature.ambientDim_def,
    ← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_union_of_disjoint hdisj_pn,
    card_posCoordSet_of_regular hreg, card_negCoordSet_of_regular hreg]

end DoubledHCParameter

/-! ### 3. Neutral Central String `S_k` and Paul's Discrete-Series Transfer (`Theorem 6.1`) -/

/-- `u`-th coordinate `(k : ℤ) - 1 - 2 u` of the neutral central string
`S_k = {k - 1, k - 3, ..., -(k - 1)}` of length `k` (Paul 1998, Theorem 6.1). -/
def neutralStringCoord (k : ℕ) (u : Fin k) : ℤ :=
  (k : ℤ) - 1 - 2 * (u.1 : ℤ)

/-- Finite set `S_k` of the `k` neutral central string coordinates. -/
def neutralStringSet (k : ℕ) : Finset ℤ :=
  Finset.image (neutralStringCoord k) Finset.univ

theorem strictAnti_neutralStringCoord (k : ℕ) :
    StrictAnti (neutralStringCoord k) := by
  intro u v huv
  dsimp [neutralStringCoord]
  have hlt : u.1 < v.1 := huv
  omega

@[scoped simp]
theorem card_neutralStringSet (k : ℕ) :
    (neutralStringSet k).card = k := by
  dsimp [neutralStringSet]
  rw [Finset.card_image_of_injective _ (strictAnti_neutralStringCoord k).injective,
    Finset.card_univ, Fintype.card_fin]

theorem natAbs_lt_of_mem_neutralStringSet {k : ℕ} {z : ℤ} (hz : z ∈ neutralStringSet k) :
    z.natAbs < k ∧ z.natAbs % 2 = (k + 1) % 2 := by
  rcases Finset.mem_image.mp hz with ⟨u, _, rfl⟩
  dsimp [neutralStringCoord]
  have hu : u.1 < k := u.2
  omega

/-- Exact membership criterion for the neutral central string `S_k`: an integer `z` belongs to
`S_k` if and only if `|z| < k` and `|z| ≡ k + 1 (mod 2)`. -/
theorem mem_neutralStringSet_iff (k : ℕ) (z : ℤ) :
    z ∈ neutralStringSet k ↔ z.natAbs < k ∧ z.natAbs % 2 = (k + 1) % 2 := by
  constructor
  · exact natAbs_lt_of_mem_neutralStringSet
  · rintro ⟨hlt, hpar⟩
    dsimp [neutralStringSet]
    rw [Finset.mem_image]
    have h_even : ∃ u : ℕ, u < k ∧ (k : ℤ) - 1 - 2 * (u : ℤ) = z := by
      refine ⟨Int.natAbs ((k : ℤ) - 1 - z) / 2, ?_, ?_⟩
      · omega
      · omega
    rcases h_even with ⟨u, hu, heq⟩
    exact ⟨⟨u, hu⟩, Finset.mem_univ _, heq⟩

/-- Negation symmetry `z ∈ S_k ↔ -z ∈ S_k` of the neutral central string. -/
theorem neg_mem_neutralStringSet_iff (k : ℕ) (z : ℤ) :
    -z ∈ neutralStringSet k ↔ z ∈ neutralStringSet k := by
  rw [mem_neutralStringSet_iff, mem_neutralStringSet_iff, Int.natAbs_neg]

/-- Under `IsChamberSeparated Λ k`, the neutral string `S_k` is disjoint from every coordinate of
`Λ`. -/
theorem disjoint_coordSets_neutralStringSet {Λ : DoubledHCParameter} {k : ℕ}
    (hsep : IsChamberSeparated Λ k) :
    Disjoint (Λ.posCoordSet ∪ Λ.negCoordSet) (neutralStringSet k) := by
  rw [Finset.disjoint_left]
  intro z hz1 hz2
  have hgt := (Λ.ne_zero_of_chamberSeparated hsep hz1).1
  have hlt := (natAbs_lt_of_mem_neutralStringSet hz2).1
  omega

/-- Construct a regular `DoubledHCParameter` directly from any two finite integer sets `(P, Q)` by
sorting each block in strictly decreasing order. -/
def parameterOfFinsets (P Q : Finset ℤ) : DoubledHCParameter where
  sig := { pos := P.card, neg := Q.card }
  posCoords := descTupleOfFinset P rfl
  negCoords := descTupleOfFinset Q rfl

@[scoped simp]
theorem posCoordSet_parameterOfFinsets (P Q : Finset ℤ) :
    (parameterOfFinsets P Q).posCoordSet = P := by
  dsimp [DoubledHCParameter.posCoordSet, parameterOfFinsets]
  exact image_descTupleOfFinset_univ P rfl

@[scoped simp]
theorem negCoordSet_parameterOfFinsets (P Q : Finset ℤ) :
    (parameterOfFinsets P Q).negCoordSet = Q := by
  dsimp [DoubledHCParameter.negCoordSet, parameterOfFinsets]
  exact image_descTupleOfFinset_univ Q rfl

theorem isRegularHCParameter_parameterOfFinsets {P Q : Finset ℤ} (hdisj : Disjoint P Q)
    {ε : ℕ} (hε : ε < 2) (hpar : ∀ z ∈ P ∪ Q, z.natAbs % 2 = ε) :
    IsRegularHCParameter (parameterOfFinsets P Q) := by
  refine ⟨strictAnti_descTupleOfFinset P rfl, strictAnti_descTupleOfFinset Q rfl, ?_,
    ⟨ε, hε, ?_, ?_⟩⟩
  · intro i j heq
    have hp : (parameterOfFinsets P Q).posCoords i ∈ P := by
      change descTupleOfFinset P rfl ⟨i.1, i.2⟩ ∈ P
      exact descTupleOfFinset_mem P rfl ⟨i.1, i.2⟩
    have hq : (parameterOfFinsets P Q).negCoords j ∈ Q := by
      change descTupleOfFinset Q rfl ⟨j.1, j.2⟩ ∈ Q
      exact descTupleOfFinset_mem Q rfl ⟨j.1, j.2⟩
    rw [← heq] at hq
    exact Finset.disjoint_left.mp hdisj hp hq
  · intro i
    have hp : (parameterOfFinsets P Q).posCoords i ∈ P := by
      change descTupleOfFinset P rfl ⟨i.1, i.2⟩ ∈ P
      exact descTupleOfFinset_mem P rfl ⟨i.1, i.2⟩
    exact hpar _ (Finset.mem_union_left _ hp)
  · intro j
    have hq : (parameterOfFinsets P Q).negCoords j ∈ Q := by
      change descTupleOfFinset Q rfl ⟨j.1, j.2⟩ ∈ Q
      exact descTupleOfFinset_mem Q rfl ⟨j.1, j.2⟩
    exact hpar _ (Finset.mem_union_right _ hq)

/-- **Paul's Plus Discrete-Series Theta Lift** (`Paul 1998, Theorem 6.1`): transfers `Λ` to
`U(p₀(Λ) + k, q₀(Λ))` by adjoining the neutral string `S_k` to the positive compact block. -/
def plusDiscreteLift (Λ : DoubledHCParameter) (k : ℕ) : DoubledHCParameter :=
  parameterOfFinsets (Λ.basePosFinset ∪ neutralStringSet k) Λ.baseNegFinset

/-- **Paul's Minus Discrete-Series Theta Lift** (`Paul 1998, Theorem 6.1`): transfers `Λ` to
`U(p₀(Λ), q₀(Λ) + k)` by adjoining the neutral string `S_k` to the negative compact block. -/
def minusDiscreteLift (Λ : DoubledHCParameter) (k : ℕ) : DoubledHCParameter :=
  parameterOfFinsets Λ.basePosFinset (Λ.baseNegFinset ∪ neutralStringSet k)

/-- **Inverse (Going-Down) Discrete-Series Parameter Transfer**: strips `S_k` from both blocks of
`Λ'` and restores positive/negative entries to the `(U(r), U(s))` sign blocks. -/
def inverseDiscreteLift (Λ' : DoubledHCParameter) (k : ℕ) : DoubledHCParameter :=
  parameterOfFinsets
    (((Λ'.posCoordSet \ neutralStringSet k).filter (fun z => 0 < z)) ∪
      ((Λ'.negCoordSet \ neutralStringSet k).filter (fun z => z < 0)))
    (((Λ'.negCoordSet \ neutralStringSet k).filter (fun z => 0 < z)) ∪
      ((Λ'.posCoordSet \ neutralStringSet k).filter (fun z => z < 0)))

private lemma disjoint_baseFinsets_neutralStringSet {Λ : DoubledHCParameter} {k : ℕ}
    (hreg : IsRegularHCParameter Λ) (hsep : IsChamberSeparated Λ k) :
    Disjoint Λ.basePosFinset (neutralStringSet k) ∧
      Disjoint Λ.baseNegFinset (neutralStringSet k) := by
  have hbase := Λ.ambientDim_baseTargetSig_eq hreg hsep
  have hdisj_all := disjoint_coordSets_neutralStringSet hsep
  constructor
  · refine Disjoint.mono_left ?_ hdisj_all
    rw [← hbase.2.1]
    exact Finset.subset_union_left
  · refine Disjoint.mono_left ?_ hdisj_all
    rw [← hbase.2.1]
    exact Finset.subset_union_right

/-- Signatures and ambient dimensions of `plusDiscreteLift Λ k` and `minusDiscreteLift Λ k`
under regularity and chamber separation (Paul 1998, Theorem 6.1). -/
theorem sig_plusDiscreteLift_and_minusDiscreteLift {Λ : DoubledHCParameter} {k : ℕ}
    (hreg : IsRegularHCParameter Λ) (hsep : IsChamberSeparated Λ k) :
    (plusDiscreteLift Λ k).sig =
        { pos := Λ.baseTargetSig.pos + k, neg := Λ.baseTargetSig.neg } ∧
      (minusDiscreteLift Λ k).sig =
        { pos := Λ.baseTargetSig.pos, neg := Λ.baseTargetSig.neg + k } ∧
      (plusDiscreteLift Λ k).sig.ambientDim = Λ.sig.ambientDim + k ∧
      (minusDiscreteLift Λ k).sig.ambientDim = Λ.sig.ambientDim + k ∧
      (plusDiscreteLift Λ k).sig.signatureDiff = Λ.baseTargetSig.signatureDiff + (k : ℤ) ∧
      (minusDiscreteLift Λ k).sig.signatureDiff = Λ.baseTargetSig.signatureDiff - (k : ℤ) := by
  have hbase := Λ.ambientDim_baseTargetSig_eq hreg hsep
  rcases disjoint_baseFinsets_neutralStringSet hreg hsep with ⟨hdisj_pos, hdisj_neg⟩
  have hsig_p : (plusDiscreteLift Λ k).sig =
      { pos := Λ.baseTargetSig.pos + k, neg := Λ.baseTargetSig.neg } := by
    dsimp [plusDiscreteLift, parameterOfFinsets, DoubledHCParameter.baseTargetSig]
    rw [Finset.card_union_of_disjoint hdisj_pos, card_neutralStringSet]
  have hsig_m : (minusDiscreteLift Λ k).sig =
      { pos := Λ.baseTargetSig.pos, neg := Λ.baseTargetSig.neg + k } := by
    dsimp [minusDiscreteLift, parameterOfFinsets, DoubledHCParameter.baseTargetSig]
    rw [Finset.card_union_of_disjoint hdisj_neg, card_neutralStringSet]
  refine ⟨hsig_p, hsig_m, ?_, ?_, ?_, ?_⟩
  · rw [hsig_p, HermitianSignature.ambientDim_mk]
    have hamb := hbase.2.2
    rw [HermitianSignature.ambientDim_def] at hamb
    omega
  · rw [hsig_m, HermitianSignature.ambientDim_mk]
    have hamb := hbase.2.2
    rw [HermitianSignature.ambientDim_def] at hamb
    omega
  · rw [hsig_p, HermitianSignature.signatureDiff_mk, HermitianSignature.signatureDiff_def]
    omega
  · rw [hsig_m, HermitianSignature.signatureDiff_mk, HermitianSignature.signatureDiff_def]
    omega

/-- Both `plusDiscreteLift Λ k` and `minusDiscreteLift Λ k` preserve Harish-Chandra regularity
and acquire the exact dual cover parity `HasTargetCoverParity ... Λ.sig.ambientDim` for lifting
back to `U(r, s)` (Paul 1998, Theorem 6.1). -/
theorem isRegular_and_dualParity_discreteLifts {Λ : DoubledHCParameter} {k : ℕ}
    (hreg : IsRegularHCParameter Λ)
    (hpar : HasTargetCoverParity Λ (Λ.sig.ambientDim + k))
    (hsep : IsChamberSeparated Λ k) :
    IsRegularHCParameter (plusDiscreteLift Λ k) ∧
      IsRegularHCParameter (minusDiscreteLift Λ k) ∧
      HasTargetCoverParity (plusDiscreteLift Λ k) Λ.sig.ambientDim ∧
      HasTargetCoverParity (minusDiscreteLift Λ k) Λ.sig.ambientDim := by
  have hbase := Λ.ambientDim_baseTargetSig_eq hreg hsep
  have hdisj_all := disjoint_coordSets_neutralStringSet hsep
  have hsig := sig_plusDiscreteLift_and_minusDiscreteLift hreg hsep
  let ε : ℕ := (k + 1) % 2
  have hε : ε < 2 := Nat.mod_lt _ (by decide)
  have hpar_coord : ∀ z ∈ Λ.posCoordSet ∪ Λ.negCoordSet, z.natAbs % 2 = ε := by
    intro z hz
    rcases Finset.mem_union.mp hz with hzp | hzn
    · rcases Finset.mem_image.mp hzp with ⟨i, _, rfl⟩
      have hi := hpar.1 i
      dsimp [ε]
      omega
    · rcases Finset.mem_image.mp hzn with ⟨j, _, rfl⟩
      have hj := hpar.2 j
      dsimp [ε]
      omega
  have hpar_all : ∀ z ∈ (Λ.basePosFinset ∪ Λ.baseNegFinset) ∪ neutralStringSet k,
      z.natAbs % 2 = ε := by
    intro z hz
    rcases Finset.mem_union.mp hz with hzb | hzs
    · rw [hbase.2.1] at hzb
      exact hpar_coord z hzb
    · exact (natAbs_lt_of_mem_neutralStringSet hzs).2
  have hdisj_plus : Disjoint (Λ.basePosFinset ∪ neutralStringSet k) Λ.baseNegFinset := by
    rw [Finset.disjoint_union_left]
    refine ⟨hbase.1, ?_⟩
    refine (Disjoint.mono_left ?_ hdisj_all).symm
    rw [← hbase.2.1]
    exact Finset.subset_union_right
  have hdisj_minus : Disjoint Λ.basePosFinset (Λ.baseNegFinset ∪ neutralStringSet k) := by
    rw [Finset.disjoint_union_right]
    refine ⟨hbase.1, ?_⟩
    refine Disjoint.mono_left ?_ hdisj_all
    rw [← hbase.2.1]
    exact Finset.subset_union_left
  have hreg_p : IsRegularHCParameter (plusDiscreteLift Λ k) := by
    refine isRegularHCParameter_parameterOfFinsets hdisj_plus hε ?_
    intro z hz
    refine hpar_all z ?_
    simp only [Finset.mem_union] at hz ⊢
    tauto
  have hreg_m : IsRegularHCParameter (minusDiscreteLift Λ k) := by
    refine isRegularHCParameter_parameterOfFinsets hdisj_minus hε ?_
    intro z hz
    refine hpar_all z ?_
    simp only [Finset.mem_union] at hz ⊢
    tauto
  refine ⟨hreg_p, hreg_m, ?_, ?_⟩
  · constructor
    · intro i
      have hi : (plusDiscreteLift Λ k).posCoords i ∈ Λ.basePosFinset ∪ neutralStringSet k := by
        rw [← posCoordSet_parameterOfFinsets (Λ.basePosFinset ∪ neutralStringSet k)
          Λ.baseNegFinset]
        exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
      have hm : ((plusDiscreteLift Λ k).posCoords i).natAbs % 2 = ε :=
        hpar_all _ (by
          simp only [Finset.mem_union] at hi ⊢
          tauto)
      rw [hm, hsig.2.2.1]
      dsimp [ε]
      omega
    · intro j
      have hj : (plusDiscreteLift Λ k).negCoords j ∈ Λ.baseNegFinset := by
        rw [← negCoordSet_parameterOfFinsets (Λ.basePosFinset ∪ neutralStringSet k)
          Λ.baseNegFinset]
        exact Finset.mem_image_of_mem _ (Finset.mem_univ j)
      have hm : ((plusDiscreteLift Λ k).negCoords j).natAbs % 2 = ε :=
        hpar_all _ (by
          simp only [Finset.mem_union]
          exact Or.inl (Or.inr hj))
      rw [hm, hsig.2.2.1]
      dsimp [ε]
      omega
  · constructor
    · intro i
      have hi : (minusDiscreteLift Λ k).posCoords i ∈ Λ.basePosFinset := by
        rw [← posCoordSet_parameterOfFinsets Λ.basePosFinset
          (Λ.baseNegFinset ∪ neutralStringSet k)]
        exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
      have hm : ((minusDiscreteLift Λ k).posCoords i).natAbs % 2 = ε :=
        hpar_all _ (by
          simp only [Finset.mem_union]
          exact Or.inl (Or.inl hi))
      rw [hm, hsig.2.2.2.1]
      dsimp [ε]
      omega
    · intro j
      have hj : (minusDiscreteLift Λ k).negCoords j ∈ Λ.baseNegFinset ∪ neutralStringSet k := by
        rw [← negCoordSet_parameterOfFinsets Λ.basePosFinset
          (Λ.baseNegFinset ∪ neutralStringSet k)]
        exact Finset.mem_image_of_mem _ (Finset.mem_univ j)
      have hm : ((minusDiscreteLift Λ k).negCoords j).natAbs % 2 = ε :=
        hpar_all _ (by
          simp only [Finset.mem_union] at hj ⊢
          tauto)
      rw [hm, hsig.2.2.2.1]
      dsimp [ε]
      omega

private lemma sdiff_neutralStringSet_eq_of_disjoint {A B : Finset ℤ}
    (hdisj : Disjoint A B) :
    (A ∪ B) \ B = A ∧ A \ B = A := by
  constructor
  · ext z
    simp only [Finset.mem_sdiff, Finset.mem_union]
    constructor
    · rintro ⟨h | h, hnot⟩
      · exact h
      · exact False.elim (hnot h)
    · intro ha
      exact ⟨Or.inl ha, Finset.disjoint_left.mp hdisj ha⟩
  · exact Finset.sdiff_eq_self_of_disjoint hdisj

private lemma recover_pos_neg_sets {Λ : DoubledHCParameter} {k : ℕ}
    (hsep : IsChamberSeparated Λ k) :
    (Λ.basePosFinset.filter (fun z => 0 < z)) ∪
        (Λ.baseNegFinset.filter (fun z => z < 0)) = Λ.posCoordSet ∧
      (Λ.baseNegFinset.filter (fun z => 0 < z)) ∪
        (Λ.basePosFinset.filter (fun z => z < 0)) = Λ.negCoordSet := by
  have hp1 : Λ.basePosFinset.filter (fun z => 0 < z) = Λ.posPlusSet := by
    ext z
    simp only [DoubledHCParameter.basePosFinset, DoubledHCParameter.posPlusSet,
      DoubledHCParameter.negMinusSet, Finset.mem_filter, Finset.mem_union]
    constructor
    · rintro ⟨⟨hz, _⟩ | ⟨_, hlt⟩, hgt⟩
      · exact ⟨hz, hgt⟩
      · omega
    · rintro ⟨hz, hgt⟩
      exact ⟨Or.inl ⟨hz, hgt⟩, hgt⟩
  have hp2 : Λ.baseNegFinset.filter (fun z => z < 0) = Λ.posMinusSet := by
    ext z
    simp only [DoubledHCParameter.baseNegFinset, DoubledHCParameter.negPlusSet,
      DoubledHCParameter.posMinusSet, Finset.mem_filter, Finset.mem_union]
    constructor
    · rintro ⟨⟨_, hgt⟩ | ⟨hz, _⟩, hlt⟩
      · omega
      · exact ⟨hz, hlt⟩
    · rintro ⟨hz, hlt⟩
      exact ⟨Or.inr ⟨hz, hlt⟩, hlt⟩
  have hn1 : Λ.baseNegFinset.filter (fun z => 0 < z) = Λ.negPlusSet := by
    ext z
    simp only [DoubledHCParameter.baseNegFinset, DoubledHCParameter.negPlusSet,
      DoubledHCParameter.posMinusSet, Finset.mem_filter, Finset.mem_union]
    constructor
    · rintro ⟨⟨hz, _⟩ | ⟨_, hlt⟩, hgt⟩
      · exact ⟨hz, hgt⟩
      · omega
    · rintro ⟨hz, hgt⟩
      exact ⟨Or.inl ⟨hz, hgt⟩, hgt⟩
  have hn2 : Λ.basePosFinset.filter (fun z => z < 0) = Λ.negMinusSet := by
    ext z
    simp only [DoubledHCParameter.basePosFinset, DoubledHCParameter.posPlusSet,
      DoubledHCParameter.negMinusSet, Finset.mem_filter, Finset.mem_union]
    constructor
    · rintro ⟨⟨_, hgt⟩ | ⟨hz, _⟩, hlt⟩
      · omega
      · exact ⟨hz, hlt⟩
    · rintro ⟨hz, hlt⟩
      exact ⟨Or.inr ⟨hz, hlt⟩, hlt⟩
  rw [hp1, hp2, hn1, hn2]
  exact ⟨Λ.posCoordSet_eq_of_chamberSeparated hsep,
    Λ.negCoordSet_eq_of_chamberSeparated hsep⟩

/-- **Exact Going-Down Inversion for `plusDiscreteLift`**: stripping the neutral string `S_k`
from `plusDiscreteLift Λ k` recovers `Λ` identically. -/
theorem inverseDiscreteLift_plusDiscreteLift {Λ : DoubledHCParameter} {k : ℕ}
    (hreg : IsRegularHCParameter Λ) (hsep : IsChamberSeparated Λ k) :
    inverseDiscreteLift (plusDiscreteLift Λ k) k = Λ := by
  rcases disjoint_baseFinsets_neutralStringSet hreg hsep with ⟨hdisj_pos, hdisj_neg⟩
  have hs_pos := (sdiff_neutralStringSet_eq_of_disjoint hdisj_pos).1
  have hs_neg := (sdiff_neutralStringSet_eq_of_disjoint hdisj_neg).2
  have hrec := recover_pos_neg_sets hsep
  have hp_set : (inverseDiscreteLift (plusDiscreteLift Λ k) k).posCoordSet = Λ.posCoordSet := by
    dsimp [inverseDiscreteLift, plusDiscreteLift]
    rw [posCoordSet_parameterOfFinsets, posCoordSet_parameterOfFinsets,
      negCoordSet_parameterOfFinsets, hs_pos, hs_neg, hrec.1]
  have hq_set : (inverseDiscreteLift (plusDiscreteLift Λ k) k).negCoordSet = Λ.negCoordSet := by
    dsimp [inverseDiscreteLift, plusDiscreteLift]
    rw [negCoordSet_parameterOfFinsets, posCoordSet_parameterOfFinsets,
      negCoordSet_parameterOfFinsets, hs_pos, hs_neg, hrec.2]
  rcases hreg.2.2.2 with ⟨ε, hε, hεp, hεq⟩
  have hreg_inv : IsRegularHCParameter (inverseDiscreteLift (plusDiscreteLift Λ k) k) := by
    dsimp [inverseDiscreteLift]
    rw [show (((plusDiscreteLift Λ k).posCoordSet \ neutralStringSet k).filter (fun z => 0 < z)) ∪
        (((plusDiscreteLift Λ k).negCoordSet \ neutralStringSet k).filter (fun z => z < 0)) =
        Λ.posCoordSet by
      dsimp [plusDiscreteLift]
      rw [posCoordSet_parameterOfFinsets, negCoordSet_parameterOfFinsets, hs_pos, hs_neg, hrec.1]]
    rw [show (((plusDiscreteLift Λ k).negCoordSet \ neutralStringSet k).filter (fun z => 0 < z)) ∪
        (((plusDiscreteLift Λ k).posCoordSet \ neutralStringSet k).filter (fun z => z < 0)) =
        Λ.negCoordSet by
      dsimp [plusDiscreteLift]
      rw [posCoordSet_parameterOfFinsets, negCoordSet_parameterOfFinsets, hs_pos, hs_neg, hrec.2]]
    refine isRegularHCParameter_parameterOfFinsets (Λ.disjoint_posCoordSet_negCoordSet hreg) hε ?_
    intro z hz
    rcases Finset.mem_union.mp hz with hzp | hzn
    · rcases Finset.mem_image.mp hzp with ⟨i, _, rfl⟩
      exact hεp i
    · rcases Finset.mem_image.mp hzn with ⟨j, _, rfl⟩
      exact hεq j
  exact (DoubledHCParameter.eq_iff_coordSets_eq hreg_inv hreg).mpr ⟨hp_set, hq_set⟩

/-- **Exact Going-Down Inversion for `minusDiscreteLift`**: stripping the neutral string `S_k`
from `minusDiscreteLift Λ k` recovers `Λ` identically. -/
theorem inverseDiscreteLift_minusDiscreteLift {Λ : DoubledHCParameter} {k : ℕ}
    (hreg : IsRegularHCParameter Λ) (hsep : IsChamberSeparated Λ k) :
    inverseDiscreteLift (minusDiscreteLift Λ k) k = Λ := by
  rcases disjoint_baseFinsets_neutralStringSet hreg hsep with ⟨hdisj_pos, hdisj_neg⟩
  have hs_pos := (sdiff_neutralStringSet_eq_of_disjoint hdisj_pos).2
  have hs_neg := (sdiff_neutralStringSet_eq_of_disjoint hdisj_neg).1
  have hrec := recover_pos_neg_sets hsep
  have hp_set : (inverseDiscreteLift (minusDiscreteLift Λ k) k).posCoordSet = Λ.posCoordSet := by
    dsimp [inverseDiscreteLift, minusDiscreteLift]
    rw [posCoordSet_parameterOfFinsets, posCoordSet_parameterOfFinsets,
      negCoordSet_parameterOfFinsets, hs_pos, hs_neg, hrec.1]
  have hq_set : (inverseDiscreteLift (minusDiscreteLift Λ k) k).negCoordSet = Λ.negCoordSet := by
    dsimp [inverseDiscreteLift, minusDiscreteLift]
    rw [negCoordSet_parameterOfFinsets, posCoordSet_parameterOfFinsets,
      negCoordSet_parameterOfFinsets, hs_pos, hs_neg, hrec.2]
  rcases hreg.2.2.2 with ⟨ε, hε, hεp, hεq⟩
  have hreg_inv : IsRegularHCParameter (inverseDiscreteLift (minusDiscreteLift Λ k) k) := by
    dsimp [inverseDiscreteLift]
    rw [show (((minusDiscreteLift Λ k).posCoordSet \ neutralStringSet k).filter (fun z => 0 < z)) ∪
        (((minusDiscreteLift Λ k).negCoordSet \ neutralStringSet k).filter (fun z => z < 0)) =
        Λ.posCoordSet by
      dsimp [minusDiscreteLift]
      rw [posCoordSet_parameterOfFinsets, negCoordSet_parameterOfFinsets, hs_pos, hs_neg, hrec.1]]
    rw [show (((minusDiscreteLift Λ k).negCoordSet \ neutralStringSet k).filter (fun z => 0 < z)) ∪
        (((minusDiscreteLift Λ k).posCoordSet \ neutralStringSet k).filter (fun z => z < 0)) =
        Λ.negCoordSet by
      dsimp [minusDiscreteLift]
      rw [posCoordSet_parameterOfFinsets, negCoordSet_parameterOfFinsets, hs_pos, hs_neg, hrec.2]]
    refine isRegularHCParameter_parameterOfFinsets (Λ.disjoint_posCoordSet_negCoordSet hreg) hε ?_
    intro z hz
    rcases Finset.mem_union.mp hz with hzp | hzn
    · rcases Finset.mem_image.mp hzp with ⟨i, _, rfl⟩
      exact hεp i
    · rcases Finset.mem_image.mp hzn with ⟨j, _, rfl⟩
      exact hεq j
  exact (DoubledHCParameter.eq_iff_coordSets_eq hreg_inv hreg).mpr ⟨hp_set, hq_set⟩

/-- Predicate characterizing an admissible discrete-series theta lift `(S, Λ')` of `Λ` at excess
dimension `k = m - n` in Paul's Theorem 6.1: `Λ'` is regular of signature `S` (`S.ambientDim =
n + k`), its full coordinate set equals `coords(Λ) ∪ S_k`, the base coordinates obey Paul's sign
rule (`basePosFinset ⊆ posCoordSet Λ'` and `baseNegFinset ⊆ negCoordSet Λ'`), and the neutral
string `S_k` lies contiguously inside one compact sign block. -/
def IsDiscreteThetaLiftAt (Λ : DoubledHCParameter) (k : ℕ) (S : HermitianSignature)
    (Λ' : DoubledHCParameter) : Prop :=
  Λ'.sig = S ∧
    IsRegularHCParameter Λ' ∧
    Λ'.posCoordSet ∪ Λ'.negCoordSet =
      (Λ.posCoordSet ∪ Λ.negCoordSet) ∪ neutralStringSet k ∧
    Λ.basePosFinset ⊆ Λ'.posCoordSet ∧
    Λ.baseNegFinset ⊆ Λ'.negCoordSet ∧
    (neutralStringSet k ⊆ Λ'.posCoordSet ∨ neutralStringSet k ⊆ Λ'.negCoordSet)

/-- **Paul's Discrete-Series Theta-Lift Classification (`Paul 1998, Theorem 6.1`)**: under
regularity, cover-parity compatibility, and strict chamber separation `IsChamberSeparated Λ k`,
`(S, Λ')` is an admissible discrete-series theta lift of `Λ` at excess `k` if and only if
`(S, Λ')` equals `((plusDiscreteLift Λ k).sig, plusDiscreteLift Λ k)` or
`((minusDiscreteLift Λ k).sig, minusDiscreteLift Λ k)` (which coincide at `k = 0` and have
distinct signatures when `0 < k`). -/
theorem isDiscreteThetaLiftAt_iff {Λ : DoubledHCParameter} {k : ℕ}
    (hreg : IsRegularHCParameter Λ)
    (hpar : HasTargetCoverParity Λ (Λ.sig.ambientDim + k))
    (hsep : IsChamberSeparated Λ k)
    (S : HermitianSignature) (Λ' : DoubledHCParameter) :
    IsDiscreteThetaLiftAt Λ k S Λ' ↔
      (S = (plusDiscreteLift Λ k).sig ∧ Λ' = plusDiscreteLift Λ k) ∨
        (S = (minusDiscreteLift Λ k).sig ∧ Λ' = minusDiscreteLift Λ k) := by
  have hbase := Λ.ambientDim_baseTargetSig_eq hreg hsep
  have hreg_lifts := isRegular_and_dualParity_discreteLifts hreg hpar hsep
  constructor
  · rintro ⟨rfl, hreg', hunion, hsub_p, hsub_n, hstr_p | hstr_n⟩
    · left
      have hdisj' := Λ'.disjoint_posCoordSet_negCoordSet hreg'
      have hp_eq : Λ'.posCoordSet = Λ.basePosFinset ∪ neutralStringSet k := by
        apply Finset.Subset.antisymm
        · intro z hz
          have hmem : z ∈ (Λ.basePosFinset ∪ Λ.baseNegFinset) ∪ neutralStringSet k := by
            rw [hbase.2.1, ← hunion]
            exact Finset.mem_union_left _ hz
          simp only [Finset.mem_union] at hmem
          rcases hmem with (hzbp | hzbn) | hzs
          · exact Finset.mem_union_left _ hzbp
          · exact False.elim (Finset.disjoint_left.mp hdisj' hz (hsub_n hzbn))
          · exact Finset.mem_union_right _ hzs
        · exact Finset.union_subset hsub_p hstr_p
      have hq_eq : Λ'.negCoordSet = Λ.baseNegFinset := by
        apply Finset.Subset.antisymm
        · intro z hz
          have hmem : z ∈ (Λ.basePosFinset ∪ Λ.baseNegFinset) ∪ neutralStringSet k := by
            rw [hbase.2.1, ← hunion]
            exact Finset.mem_union_right _ hz
          simp only [Finset.mem_union] at hmem
          rcases hmem with (hzbp | hzbn) | hzs
          · exact False.elim (Finset.disjoint_left.mp hdisj' (hsub_p hzbp) hz)
          · exact hzbn
          · exact False.elim (Finset.disjoint_left.mp hdisj' (hstr_p hzs) hz)
        · exact hsub_n
      have heq : Λ' = plusDiscreteLift Λ k := by
        refine (DoubledHCParameter.eq_iff_coordSets_eq hreg' hreg_lifts.1).mpr ⟨?_, ?_⟩
        · dsimp [plusDiscreteLift]
          rw [posCoordSet_parameterOfFinsets]
          exact hp_eq
        · dsimp [plusDiscreteLift]
          rw [negCoordSet_parameterOfFinsets]
          exact hq_eq
      exact ⟨congr_arg DoubledHCParameter.sig heq, heq⟩
    · right
      have hdisj' := Λ'.disjoint_posCoordSet_negCoordSet hreg'
      have hp_eq : Λ'.posCoordSet = Λ.basePosFinset := by
        apply Finset.Subset.antisymm
        · intro z hz
          have hmem : z ∈ (Λ.basePosFinset ∪ Λ.baseNegFinset) ∪ neutralStringSet k := by
            rw [hbase.2.1, ← hunion]
            exact Finset.mem_union_left _ hz
          simp only [Finset.mem_union] at hmem
          rcases hmem with (hzbp | hzbn) | hzs
          · exact hzbp
          · exact False.elim (Finset.disjoint_left.mp hdisj' hz (hsub_n hzbn))
          · exact False.elim (Finset.disjoint_left.mp hdisj' hz (hstr_n hzs))
        · exact hsub_p
      have hq_eq : Λ'.negCoordSet = Λ.baseNegFinset ∪ neutralStringSet k := by
        apply Finset.Subset.antisymm
        · intro z hz
          have hmem : z ∈ (Λ.basePosFinset ∪ Λ.baseNegFinset) ∪ neutralStringSet k := by
            rw [hbase.2.1, ← hunion]
            exact Finset.mem_union_right _ hz
          simp only [Finset.mem_union] at hmem
          rcases hmem with (hzbp | hzbn) | hzs
          · exact False.elim (Finset.disjoint_left.mp hdisj' (hsub_p hzbp) hz)
          · exact Finset.mem_union_left _ hzbn
          · exact Finset.mem_union_right _ hzs
        · exact Finset.union_subset hsub_n hstr_n
      have heq : Λ' = minusDiscreteLift Λ k := by
        refine (DoubledHCParameter.eq_iff_coordSets_eq hreg' hreg_lifts.2.1).mpr ⟨?_, ?_⟩
        · dsimp [minusDiscreteLift]
          rw [posCoordSet_parameterOfFinsets]
          exact hp_eq
        · dsimp [minusDiscreteLift]
          rw [negCoordSet_parameterOfFinsets]
          exact hq_eq
      exact ⟨congr_arg DoubledHCParameter.sig heq, heq⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · refine ⟨rfl, hreg_lifts.1, ?_, ?_, ?_, Or.inl ?_⟩
      · dsimp [plusDiscreteLift]
        rw [posCoordSet_parameterOfFinsets, negCoordSet_parameterOfFinsets, ← hbase.2.1]
        ext z
        simp only [Finset.mem_union]
        tauto
      · dsimp [plusDiscreteLift]
        rw [posCoordSet_parameterOfFinsets]
        exact Finset.subset_union_left
      · dsimp [plusDiscreteLift]
        rw [negCoordSet_parameterOfFinsets]
      · dsimp [plusDiscreteLift]
        rw [posCoordSet_parameterOfFinsets]
        exact Finset.subset_union_right
    · refine ⟨rfl, hreg_lifts.2.1, ?_, ?_, ?_, Or.inr ?_⟩
      · dsimp [minusDiscreteLift]
        rw [posCoordSet_parameterOfFinsets, negCoordSet_parameterOfFinsets, ← hbase.2.1]
        ext z
        simp only [Finset.mem_union]
        tauto
      · dsimp [minusDiscreteLift]
        rw [posCoordSet_parameterOfFinsets]
      · dsimp [minusDiscreteLift]
        rw [negCoordSet_parameterOfFinsets]
        exact Finset.subset_union_left
      · dsimp [minusDiscreteLift]
        rw [negCoordSet_parameterOfFinsets]
        exact Finset.subset_union_right

/-- At `k = 0` (`m = n`), `plusDiscreteLift Λ 0 = minusDiscreteLift Λ 0`; for `0 < k` (`m > n`),
`plusDiscreteLift Λ k` and `minusDiscreteLift Λ k` live on distinct Hermitian signatures. -/
theorem plusDiscreteLift_eq_or_sig_ne_minusDiscreteLift {Λ : DoubledHCParameter}
    (hreg : IsRegularHCParameter Λ) :
    plusDiscreteLift Λ 0 = minusDiscreteLift Λ 0 ∧
      ∀ k : ℕ, 0 < k → IsChamberSeparated Λ k →
        (plusDiscreteLift Λ k).sig ≠ (minusDiscreteLift Λ k).sig := by
  constructor
  · have hemp : neutralStringSet 0 = ∅ := by
      rw [← Finset.card_eq_zero]
      exact card_neutralStringSet 0
    dsimp [plusDiscreteLift, minusDiscreteLift]
    rw [hemp, Finset.union_empty, Finset.union_empty]
  · intro k hk hsep hsig_eq
    have hsig := sig_plusDiscreteLift_and_minusDiscreteLift hreg hsep
    have hd1 := hsig.2.2.2.2.1
    have hd2 := hsig.2.2.2.2.2
    rw [hsig_eq] at hd1
    omega

/-- Unconditional ground discrete-series theta lifts on `U(4, 2)` (at `k = 2`) and `U(3, 2)`
(at `k = 1`). -/
theorem isDiscreteThetaLiftAt_groundModels :
    IsDiscreteThetaLiftAt indefiniteU42LinearParam 2
        (plusDiscreteLift indefiniteU42LinearParam 2).sig
        (plusDiscreteLift indefiniteU42LinearParam 2) ∧
      IsDiscreteThetaLiftAt indefiniteU32EvenParam 1
        (minusDiscreteLift indefiniteU32EvenParam 1).sig
        (minusDiscreteLift indefiniteU32EvenParam 1) := by
  constructor
  · exact (isDiscreteThetaLiftAt_iff groundHCParameters_regular.1
      ⟨by decide, by decide⟩
      groundHCParameters_parity_and_separated.2.2.2.2.2.1 _ _).mpr (Or.inl ⟨rfl, rfl⟩)
  · exact (isDiscreteThetaLiftAt_iff groundHCParameters_regular.2.2.1
      groundHCParameters_parity_and_separated.2.2.2.1
      groundHCParameters_parity_and_separated.2.2.2.2.2.2.2.1 _ _).mpr (Or.inr ⟨rfl, rfl⟩)

/-! ### 4. Kudla Splitting-Character Shifts and Linear Discrete-Series Parameter Transfer -/

/-- Pair of Kudla splitting-character exponents `(sourceShift, targetShift) = (k₁, k₂) ∈ ℤ × ℤ`
trivializing the metaplectic covers of `U(r, s)` and `U(p, q)` via `det^{k₁/2}` and `det^{k₂/2}`. -/
@[scoped ext]
structure DualSplittingShift where
  /-- Splitting shift `k₁ ∈ ℤ` applied to doubled coordinates on `U(r, s)`. -/
  sourceShift : ℤ
  /-- Splitting shift `k₂ ∈ ℤ` removed from doubled coordinates on `U(p, q)`. -/
  targetShift : ℤ

/-- Nonzero even-parity splitting shift `(2, -4)` for pairs of even-dimensional Hermitian spaces. -/
def evenPairSplitting : DualSplittingShift :=
  { sourceShift := 2, targetShift := -4 }

/-- Nonzero odd-parity splitting shift `(3, -1)` for pairs of odd-dimensional Hermitian spaces. -/
def oddPairSplitting : DualSplittingShift :=
  { sourceShift := 3, targetShift := -1 }

/-- Nonzero mixed-parity splitting shift `(2, 1)` for `(n, m)` with `n` odd and `m` even. -/
def mixedPairSplitting : DualSplittingShift :=
  { sourceShift := 2, targetShift := 1 }

/-- Kudla splitting parity condition `Even (m + k₁) ∧ Even (n + k₂)` ensuring that `χ₁` splits
the `m`-cover of `U(r, s)` and `χ₂` splits the `n`-cover of `U(p, q)`. -/
def IsCompatibleDualSplitting (χ : DualSplittingShift) (n m : ℕ) : Prop :=
  Even ((m : ℤ) + χ.sourceShift) ∧ Even ((n : ℤ) + χ.targetShift)

/-- All three ground splitting shifts satisfy `IsCompatibleDualSplitting` at their corresponding
higher-rank `(n, m)` parity pairs `(6, 8)`, `(5, 7)`, and `(5, 6)`. -/
theorem isCompatibleDualSplitting_groundSplittings :
    IsCompatibleDualSplitting evenPairSplitting 6 8 ∧
      IsCompatibleDualSplitting oddPairSplitting 5 7 ∧
      IsCompatibleDualSplitting mixedPairSplitting 5 6 := by
  refine ⟨⟨⟨5, by decide⟩, ⟨1, by decide⟩⟩, ⟨⟨5, by decide⟩, ⟨2, by decide⟩⟩,
    ⟨⟨4, by decide⟩, ⟨3, by decide⟩⟩⟩

/-- Uniform central shift `2 λ ↦ 2 λ + c` on all doubled Harish-Chandra coordinates of `Λ`. -/
def shiftParameter (Λ : DoubledHCParameter) (c : ℤ) : DoubledHCParameter where
  sig := Λ.sig
  posCoords i := Λ.posCoords i + c
  negCoords j := Λ.negCoords j + c

@[scoped simp]
theorem sig_shiftParameter (Λ : DoubledHCParameter) (c : ℤ) :
    (shiftParameter Λ c).sig = Λ.sig :=
  rfl

@[scoped simp]
theorem shiftParameter_add (Λ : DoubledHCParameter) (c₁ c₂ : ℤ) :
    shiftParameter (shiftParameter Λ c₁) c₂ = shiftParameter Λ (c₁ + c₂) := by
  cases Λ with
  | mk sig pos neg =>
    dsimp [shiftParameter]
    congr 1
    · ext i
      ring
    · ext j
      ring

@[scoped simp]
theorem shiftParameter_zero (Λ : DoubledHCParameter) :
    shiftParameter Λ 0 = Λ := by
  cases Λ with
  | mk sig pos neg =>
    dsimp [shiftParameter]
    simp

/-- Linear-to-linear plus discrete-series parameter transfer under a Kudla splitting pair `χ`:
twist `Λ_lin` by `+ χ.sourceShift`, apply `plusDiscreteLift _ k`, and untwist by
`- χ.targetShift`. -/
def linearPlusDiscreteLift (Λ : DoubledHCParameter) (χ : DualSplittingShift) (k : ℕ) :
    DoubledHCParameter :=
  shiftParameter (plusDiscreteLift (shiftParameter Λ χ.sourceShift) k) (-χ.targetShift)

/-- Under a compatible Kudla splitting `IsCompatibleDualSplitting χ n (n + k)`, twisting a linear
Harish-Chandra parameter `Λ` (`HasLinearHCParity Λ`) produces a regular metaplectic parameter
with `HasTargetCoverParity ... (n + k)`, and `linearPlusDiscreteLift Λ χ k` lands in regular
linear Harish-Chandra parity `HasLinearHCParity` on `U(p₀ + k, q₀)` with exact inverse. -/
theorem linearPlusDiscreteLift_linearParity_and_inv
    {Λ : DoubledHCParameter} {χ : DualSplittingShift} {k : ℕ}
    (hreg : IsRegularHCParameter Λ)
    (hlin : HasLinearHCParity Λ)
    (hχ : IsCompatibleDualSplitting χ Λ.sig.ambientDim (Λ.sig.ambientDim + k))
    (hsep : IsChamberSeparated (shiftParameter Λ χ.sourceShift) k) :
    IsRegularHCParameter (linearPlusDiscreteLift Λ χ k) ∧
      HasLinearHCParity (linearPlusDiscreteLift Λ χ k) ∧
      shiftParameter
        (inverseDiscreteLift (shiftParameter (linearPlusDiscreteLift Λ χ k) χ.targetShift) k)
        (-χ.sourceShift) = Λ := by
  rcases hχ with ⟨⟨u, hu⟩, ⟨v, hv⟩⟩
  have hreg_tw : IsRegularHCParameter (shiftParameter Λ χ.sourceShift) := by
    refine ⟨?_, ?_, ?_, ⟨(Λ.sig.ambientDim + k + Λ.sig.ambientDim + 1) % 2,
      Nat.mod_lt _ (by decide), ?_, ?_⟩⟩
    · intro i₁ i₂ hi
      have hlt := hreg.1 hi
      dsimp [shiftParameter]
      omega
    · intro j₁ j₂ hj
      have hlt := hreg.2.1 hj
      dsimp [shiftParameter]
      omega
    · intro i j heq
      dsimp [shiftParameter] at heq
      exact hreg.2.2.1 i j (by omega)
    · intro i
      have hi := hlin.1 i
      dsimp [shiftParameter]
      omega
    · intro j
      have hj := hlin.2 j
      dsimp [shiftParameter]
      omega
  have hpar_tw : HasTargetCoverParity (shiftParameter Λ χ.sourceShift)
      (Λ.sig.ambientDim + k) := by
    constructor
    · intro i
      have hi := hlin.1 i
      dsimp [shiftParameter]
      omega
    · intro j
      have hj := hlin.2 j
      dsimp [shiftParameter]
      omega
  have hlifts := isRegular_and_dualParity_discreteLifts hreg_tw hpar_tw hsep
  have hsig_lift := (sig_plusDiscreteLift_and_minusDiscreteLift hreg_tw hsep).2.2.1
  rw [sig_shiftParameter] at hsig_lift
  have hlin_out : HasLinearHCParity (linearPlusDiscreteLift Λ χ k) := by
    dsimp [HasLinearHCParity, HasTargetCoverParity, linearPlusDiscreteLift]
    constructor
    · intro i
      have hi := hlifts.2.2.1.1 i
      change ((plusDiscreteLift (shiftParameter Λ χ.sourceShift) k).posCoords i).natAbs % 2 =
        (Λ.sig.ambientDim + (plusDiscreteLift (shiftParameter Λ χ.sourceShift) k).sig.ambientDim +
          1) % 2 at hi
      change ((plusDiscreteLift (shiftParameter Λ χ.sourceShift) k).posCoords i +
          -χ.targetShift).natAbs % 2 =
        (0 + (plusDiscreteLift (shiftParameter Λ χ.sourceShift) k).sig.ambientDim + 1) % 2
      rw [hsig_lift] at hi ⊢
      omega
    · intro j
      have hj := hlifts.2.2.1.2 j
      change ((plusDiscreteLift (shiftParameter Λ χ.sourceShift) k).negCoords j).natAbs % 2 =
        (Λ.sig.ambientDim + (plusDiscreteLift (shiftParameter Λ χ.sourceShift) k).sig.ambientDim +
          1) % 2 at hj
      change ((plusDiscreteLift (shiftParameter Λ χ.sourceShift) k).negCoords j +
          -χ.targetShift).natAbs % 2 =
        (0 + (plusDiscreteLift (shiftParameter Λ χ.sourceShift) k).sig.ambientDim + 1) % 2
      rw [hsig_lift] at hj ⊢
      omega
  have hreg_out : IsRegularHCParameter (linearPlusDiscreteLift Λ χ k) := by
    refine ⟨?_, ?_, ?_, ⟨((linearPlusDiscreteLift Λ χ k).sig.ambientDim + 1) % 2,
      Nat.mod_lt _ (by decide), ?_, ?_⟩⟩
    · intro i₁ i₂ hi
      have hlt := hlifts.1.1 hi
      change (plusDiscreteLift (shiftParameter Λ χ.sourceShift) k).posCoords i₂ +
          -χ.targetShift <
        (plusDiscreteLift (shiftParameter Λ χ.sourceShift) k).posCoords i₁ + -χ.targetShift
      omega
    · intro j₁ j₂ hj
      have hlt := hlifts.1.2.1 hj
      change (plusDiscreteLift (shiftParameter Λ χ.sourceShift) k).negCoords j₂ +
          -χ.targetShift <
        (plusDiscreteLift (shiftParameter Λ χ.sourceShift) k).negCoords j₁ + -χ.targetShift
      omega
    · intro i j heq
      change (plusDiscreteLift (shiftParameter Λ χ.sourceShift) k).posCoords i +
          -χ.targetShift =
        (plusDiscreteLift (shiftParameter Λ χ.sourceShift) k).negCoords j +
          -χ.targetShift at heq
      exact hlifts.1.2.2.1 i j (by omega)
    · intro i
      simpa using hlin_out.1 i
    · intro j
      simpa using hlin_out.2 j
  refine ⟨hreg_out, hlin_out, ?_⟩
  dsimp [linearPlusDiscreteLift]
  rw [shiftParameter_add, neg_add_cancel, shiftParameter_zero,
    inverseDiscreteLift_plusDiscreteLift hreg_tw hsep, shiftParameter_add, add_neg_cancel,
    shiftParameter_zero]

end RealReductive.DiscreteThetaParameter
