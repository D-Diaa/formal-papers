/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.ClusterAlgebra.Duality

/-!
# Green and Red Cluster Vertices, Reddening Sequences, and Donaldson–Thomas Permutations

Develops Bernhard Keller's and Goncharov–Shen's tropical theory of green and red mutable vertices,
green mutation sequences, reddening sequences, maximal green sequences, and combinatorial
Donaldson–Thomas (DT) permutations on top of `PaperLib.Algebra.ClusterScattering.TropicalSeed`
and `PaperLib.Algebra.ClusterAlgebra.Duality`, verified under standard Lean axioms:

1. **Green and red vertex predicates**: `ClusterAlgebra.IsGreenVertex` (`cVectorSign = 1`) and
   `ClusterAlgebra.IsRedVertex` (`cVectorSign = -1`), partition dichotomy, all-green initial seed
   `ClusterAlgebra.isGreenVertex_nil`, sign-coherent color reversal under pivot mutation
   `ClusterAlgebra.isRedVertex_append_singleton_same_iff`, and local unit `c`-vector edge-migration
   color transfer `ClusterAlgebra.color_transfer_of_unit_cVector`.
2. **Green, reddening, and maximal green mutation sequences**: `ClusterAlgebra.IsGreenSequence`
   (inductively tracking prefixes from the initial seed), concatenation characterization
   `ClusterAlgebra.isGreenSequence_append_iff`, `ClusterAlgebra.IsReddeningSequence`,
   `ClusterAlgebra.IsMaximalGreenSequence`, and nonemptiness on nonempty index types.
3. **Combinatorial Donaldson–Thomas permutations**:
   `ClusterAlgebra.RealizesDTPermutation` (`C_w(B₀) = -P_σ`), automatic reddening
   `ClusterAlgebra.RealizesDTPermutation.isReddeningSequence`, uniqueness of the induced DT
   permutation `ClusterAlgebra.RealizesDTPermutation.unique_perm`, and tropical `g`-matrix formula
   `ClusterAlgebra.gMatrix_of_realizesDTPermutation_neg_transpose` via second duality.
4. **Rank-two `A₂` examples**: explicit skew-symmetric `A₂` matrix `ClusterAlgebra.a2SkewMatrix`
   admitting both length-2 (`[1, 0]`, identity permutation) and length-3 (`[0, 1, 0]`, swap
   permutation) maximal green sequences, together with the non-green reddening sequence
   `[1, 1, 1, 0]` demonstrating that reddening sequences need not be maximal green.

## Main definitions

- `ClusterAlgebra.IsGreenVertex`, `ClusterAlgebra.IsRedVertex`: green and red vertex predicates
  determined by `cVectorSign`.
- `ClusterAlgebra.IsGreenSequenceFrom`, `ClusterAlgebra.IsGreenSequence`: green mutation sequences
  from an arbitrary tropical `Y`-seed or from `initialYSeed B₀`.
- `ClusterAlgebra.IsReddeningSequence`, `ClusterAlgebra.IsMaximalGreenSequence`: reddening and
  maximal green mutation sequences.
- `ClusterAlgebra.RealizesDTPermutation`: combinatorial Donaldson–Thomas permutation realization.
- `ClusterAlgebra.a2SkewMatrix`: oriented rank-two `A₂` skew-symmetric exchange matrix.

## Main results

- `ClusterAlgebra.isRedVertex_iff_not_isGreenVertex`, `ClusterAlgebra.isGreenVertex_nil`,
  `ClusterAlgebra.isRedVertex_singleton_same`,
  `ClusterAlgebra.isRedVertex_append_singleton_same_iff`,
  `ClusterAlgebra.isGreenVertex_append_singleton_same_iff`,
  `ClusterAlgebra.color_transfer_of_unit_cVector`
- `ClusterAlgebra.isGreenSequence_append_iff`, `ClusterAlgebra.not_isReddeningSequence_nil`,
  `ClusterAlgebra.IsMaximalGreenSequence.ne_nil`
- `ClusterAlgebra.RealizesDTPermutation.isReddeningSequence`,
  `ClusterAlgebra.RealizesDTPermutation.unique_perm`,
  `ClusterAlgebra.gMatrix_of_realizesDTPermutation_neg_transpose`
- `ClusterAlgebra.isMaximalGreenSequence_a2_one_zero`,
  `ClusterAlgebra.isMaximalGreenSequence_a2_zero_one_zero`,
  `ClusterAlgebra.realizesDTPermutation_a2_zero_one_zero`,
  `ClusterAlgebra.exists_isReddeningSequence_not_isMaximalGreenSequence`

## References

* [B. Keller, *On cluster theory and quantum dilogarithm identities*][Keller2011],
  EMS Ser. Congr. Rep., 2011 (`doi:10.4171/101-1/3`).
* [T. Brüstle, G. Dupont, and M. Pérotin, *On maximal green sequences*][BrustleDupontPerotin2014],
  Int. Math. Res. Not. IMRN (2014), `doi:10.1093/imrn/rnt075`.
* [G. Muller, *The existence of a maximal green sequence is not invariant under quiver
  mutation*][Muller2016], Electron. J. Combin. 23 (2016), `doi:10.37236/5412`.
* [A. Goncharov and L. Shen, *Donaldson–Thomas transformations of moduli spaces of G-local
  systems*][GoncharovShen2018], Adv. Math. 327 (2018), `doi:10.1016/j.aim.2017.06.017`.
-/

public section

open Matrix TauCeti

namespace ClusterAlgebra

/-! ### 1. Green and Red Cluster Vertices and Local Color Transitions -/

section GreenAndRedVertices

variable {I : Type*} [Fintype I]

/-- Mutable vertex `k` is **green** at mutation word `w` from initial matrix `B₀` if its tropical
`c`-vector `(ySeedAtWord B₀ w).cMatrix k` has positive tropical sign (`cVectorSign = 1`). -/
def IsGreenVertex [DecidableEq I] (B₀ : Matrix I I ℤ) (w : List I) (k : I) : Prop :=
  cVectorSign ((ySeedAtWord B₀ w).cMatrix k) = 1

/-- Definitional unfolding of `IsGreenVertex`. -/
theorem isGreenVertex_def [DecidableEq I] (B₀ : Matrix I I ℤ) (w : List I) (k : I) :
    IsGreenVertex B₀ w k = (cVectorSign ((ySeedAtWord B₀ w).cMatrix k) = 1) := by
  rfl

/-- Mutable vertex `k` is **red** at mutation word `w` from initial matrix `B₀` if its tropical
`c`-vector `(ySeedAtWord B₀ w).cMatrix k` has negative tropical sign (`cVectorSign = -1`, i.e.,
every entry is nonpositive). -/
def IsRedVertex [DecidableEq I] (B₀ : Matrix I I ℤ) (w : List I) (k : I) : Prop :=
  cVectorSign ((ySeedAtWord B₀ w).cMatrix k) = -1

/-- Definitional unfolding of `IsRedVertex`. -/
theorem isRedVertex_def [DecidableEq I] (B₀ : Matrix I I ℤ) (w : List I) (k : I) :
    IsRedVertex B₀ w k = (cVectorSign ((ySeedAtWord B₀ w).cMatrix k) = -1) := by
  rfl

/-- Vertex `k` is green at `w` if and only if its tropical `c`-vector has a strictly positive
entry. -/
theorem isGreenVertex_iff_exists_pos [DecidableEq I] {B₀ : Matrix I I ℤ} {w : List I} {k : I} :
    IsGreenVertex B₀ w k ↔ ∃ j : I, 0 < (ySeedAtWord B₀ w).cMatrix k j := by
  exact cVectorSign_eq_one_iff

/-- Vertex `k` is red at `w` if and only if every entry of its tropical `c`-vector is
nonpositive. -/
theorem isRedVertex_iff_forall_nonpos [DecidableEq I] {B₀ : Matrix I I ℤ} {w : List I} {k : I} :
    IsRedVertex B₀ w k ↔ ∀ j : I, (ySeedAtWord B₀ w).cMatrix k j ≤ 0 := by
  exact cVectorSign_eq_neg_one_iff

/-- Decidability of `IsGreenVertex` on finite index sets. -/
instance instDecidableIsGreenVertex [DecidableEq I] (B₀ : Matrix I I ℤ) (w : List I) (k : I) :
    Decidable (IsGreenVertex B₀ w k) :=
  decidable_of_iff (∃ j : I, 0 < (ySeedAtWord B₀ w).cMatrix k j)
    isGreenVertex_iff_exists_pos.symm

/-- Decidability of `IsRedVertex` on finite index sets. -/
instance instDecidableIsRedVertex [DecidableEq I] (B₀ : Matrix I I ℤ) (w : List I) (k : I) :
    Decidable (IsRedVertex B₀ w k) :=
  decidable_of_iff (∀ j : I, (ySeedAtWord B₀ w).cMatrix k j ≤ 0)
    isRedVertex_iff_forall_nonpos.symm

/-- Every mutable vertex is either green or red, and never both. -/
theorem isRedVertex_iff_not_isGreenVertex [DecidableEq I]
    {B₀ : Matrix I I ℤ} {w : List I} {k : I} :
    IsRedVertex B₀ w k ↔ ¬ IsGreenVertex B₀ w k := by
  rw [IsRedVertex, IsGreenVertex]
  rcases cVectorSign_eq_one_or_neg_one ((ySeedAtWord B₀ w).cMatrix k) with h | h <;> simp [h]

/-- A mutable vertex is green if and only if it is not red. -/
theorem isGreenVertex_iff_not_isRedVertex [DecidableEq I]
    {B₀ : Matrix I I ℤ} {w : List I} {k : I} :
    IsGreenVertex B₀ w k ↔ ¬ IsRedVertex B₀ w k := by
  rw [isRedVertex_iff_not_isGreenVertex, not_not]

/-- At the initial word `[]`, every vertex `k` has `c`-vector `e_k` and is therefore green. -/
@[simp]
theorem isGreenVertex_nil [DecidableEq I] (B₀ : Matrix I I ℤ) (k : I) :
    IsGreenVertex B₀ [] k := by
  rw [isGreenVertex_iff_exists_pos, ySeedAtWord_nil, initialYSeed_cMatrix]
  exact ⟨k, by simp⟩

/-- At the initial word `[]`, no vertex is red. -/
@[simp]
theorem not_isRedVertex_nil [DecidableEq I] (B₀ : Matrix I I ℤ) (k : I) :
    ¬ IsRedVertex B₀ [] k := by
  rw [isRedVertex_iff_not_isGreenVertex, not_not]
  exact isGreenVertex_nil B₀ k

/-- Mutating the initial seed once at `k` turns `k` red (`c`-vector `-e_k`). -/
@[simp]
theorem isRedVertex_singleton_same [DecidableEq I] (B₀ : Matrix I I ℤ) (k : I) :
    IsRedVertex B₀ [k] k := by
  rw [isRedVertex_iff_forall_nonpos, ySeedAtWord_singleton, TropicalYSeed.mutate_cMatrix,
    initialYSeed_cMatrix, cMatrixMutation_apply_same]
  intro j
  by_cases hj : k = j
  · subst hj; simp
  · simp [hj]

/-- Whenever the `k`-th `c`-vector at `w` is nonzero and sign-coherent (in particular, for every
skew-symmetrizable initial matrix `B₀`), mutating at `k` flips `k` from green to red and from red
to green. -/
theorem isRedVertex_append_singleton_same_iff [DecidableEq I] {B₀ : Matrix I I ℤ}
    {w : List I} {k : I} (hc0 : (ySeedAtWord B₀ w).cMatrix k ≠ 0)
    (hc : IsSignCoherentVec ((ySeedAtWord B₀ w).cMatrix k)) :
    IsRedVertex B₀ (w ++ [k]) k ↔ IsGreenVertex B₀ w k := by
  rw [IsRedVertex, IsGreenVertex, ySeedAtWord_append_singleton, TropicalYSeed.mutate_cMatrix,
    cMatrixMutation_apply_same, cVectorSign_neg_of_isSignCoherentVec hc0 hc]
  omega

/-- Whenever the `k`-th `c`-vector at `w` is nonzero and sign-coherent, mutating at `k` flips `k`
from red to green. -/
theorem isGreenVertex_append_singleton_same_iff [DecidableEq I] {B₀ : Matrix I I ℤ} {w : List I}
    {k : I} (hc0 : (ySeedAtWord B₀ w).cMatrix k ≠ 0)
    (hc : IsSignCoherentVec ((ySeedAtWord B₀ w).cMatrix k)) :
    IsGreenVertex B₀ (w ++ [k]) k ↔ IsRedVertex B₀ w k := by
  rw [isGreenVertex_iff_not_isRedVertex, isRedVertex_append_singleton_same_iff hc0 hc,
    ← isRedVertex_iff_not_isGreenVertex]

/-- **Local unit color transfer**: if at word `w` vertex `k` has `c`-vector `e_a + e_b` (`a ≠ b`,
green), a neighbor `i ≠ k` has `c`-vector `-e_b` (red), and `B_w(k, i) = 1`, then mutating at `k`
turns `k` red (`-e_a - e_b`) and restores `i` to green with positive unit `c`-vector `e_a`. -/
theorem color_transfer_of_unit_cVector [DecidableEq I] {B₀ : Matrix I I ℤ} {w : List I}
    {k i a b : I} (hik : i ≠ k) (hab : a ≠ b)
    (hck : (ySeedAtWord B₀ w).cMatrix k = Pi.single a 1 + Pi.single b 1)
    (hci : (ySeedAtWord B₀ w).cMatrix i = -Pi.single b 1)
    (hB : (ySeedAtWord B₀ w).exchange k i = 1) :
    IsRedVertex B₀ (w ++ [k]) k ∧
      (ySeedAtWord B₀ (w ++ [k])).cMatrix i = Pi.single a 1 ∧
      IsGreenVertex B₀ (w ++ [k]) i := by
  have hgreen_k : cVectorSign ((ySeedAtWord B₀ w).cMatrix k) = 1 := by
    rw [cVectorSign_eq_one_iff]
    refine ⟨a, ?_⟩
    rw [hck, Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne hab]
    omega
  have hred_k' : IsRedVertex B₀ (w ++ [k]) k := by
    rw [isRedVertex_iff_forall_nonpos, ySeedAtWord_append_singleton,
      TropicalYSeed.mutate_cMatrix, cMatrixMutation_apply_same, hck]
    intro j
    simp only [Pi.neg_apply, Pi.add_apply]
    by_cases hja : j = a
    · subst hja; simp [hab.symm]
    · by_cases hjb : j = b
      · subst hjb; simp [hja]
      · simp [hja, hjb]
  have hci' : (ySeedAtWord B₀ (w ++ [k])).cMatrix i = Pi.single a 1 := by
    ext j
    rw [ySeedAtWord_append_singleton, TropicalYSeed.mutate_cMatrix,
      cMatrixMutation_apply_of_ne hik, hgreen_k, one_mul, hB]
    have hpos1 : (1 : ℤ)⁺ = 1 := rfl
    rw [hpos1, one_mul, congrFun hci j, congrFun hck j]
    simp
  refine ⟨hred_k', hci', ?_⟩
  rw [IsGreenVertex, hci', cVectorSign_single_one]

end GreenAndRedVertices

/-! ### 2. Green Sequences, Reddening Sequences, and Maximal Green Sequences -/

section ReddeningAndMaximalGreen

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Starting from Tropical `Y`-seed `S`, every mutation along `u` occurs at a vertex whose current
`c`-vector has positive tropical sign (`cVectorSign = 1`). -/
def IsGreenSequenceFrom : TropicalYSeed I → List I → Prop
  | _, [] => True
  | S, k :: u => cVectorSign (S.cMatrix k) = 1 ∧ IsGreenSequenceFrom (S.mutate k) u

/-- The empty mutation sequence from any tropical `Y`-seed `S` is green. -/
@[simp]
theorem isGreenSequenceFrom_nil (S : TropicalYSeed I) : IsGreenSequenceFrom S [] := by
  trivial

/-- A nonempty sequence `k :: u` is green from `S` iff `k` is green at `S` and `u` is green
from `S.mutate k`. -/
@[simp]
theorem isGreenSequenceFrom_cons (S : TropicalYSeed I) (k : I) (u : List I) :
    IsGreenSequenceFrom S (k :: u) ↔
      cVectorSign (S.cMatrix k) = 1 ∧ IsGreenSequenceFrom (S.mutate k) u := by
  rfl

/-- Concatenation `u₁ ++ u₂` is green from `S` iff `u₁` is green from `S` and `u₂` is green from
the seed reached after mutating along `u₁`. -/
theorem isGreenSequenceFrom_append (S : TropicalYSeed I) (u₁ u₂ : List I) :
    IsGreenSequenceFrom S (u₁ ++ u₂) ↔
      IsGreenSequenceFrom S u₁ ∧ IsGreenSequenceFrom (u₁.foldl TropicalYSeed.mutate S) u₂ := by
  induction u₁ generalizing S with
  | nil => simp
  | cons k u₁ ih =>
    simp only [List.cons_append, isGreenSequenceFrom_cons, List.foldl_cons, ih, and_assoc]

/-- Decidability of `IsGreenSequenceFrom` on finite index sets. -/
instance instDecidableIsGreenSequenceFrom :
    ∀ (S : TropicalYSeed I) (u : List I), Decidable (IsGreenSequenceFrom S u)
  | S, [] => decidable_of_iff True ⟨fun _ ↦ isGreenSequenceFrom_nil S, fun _ ↦ trivial⟩
  | S, k :: u =>
    let d1 : Decidable (cVectorSign (S.cMatrix k) = 1) :=
      decidable_of_iff (∃ j : I, 0 < S.cMatrix k j) cVectorSign_eq_one_iff.symm
    let d2 : Decidable (IsGreenSequenceFrom (S.mutate k) u) :=
      instDecidableIsGreenSequenceFrom (S.mutate k) u
    @decidable_of_iff _ _ (isGreenSequenceFrom_cons S k u).symm (@instDecidableAnd _ _ d1 d2)

/-- A mutation word `w` is a **green sequence** for `B₀` if every step mutates at a currently
green vertex starting from `initialYSeed B₀`. -/
def IsGreenSequence (B₀ : Matrix I I ℤ) (w : List I) : Prop :=
  IsGreenSequenceFrom (initialYSeed B₀) w

/-- Definitional unfolding of `IsGreenSequence`. -/
theorem isGreenSequence_def (B₀ : Matrix I I ℤ) (w : List I) :
    IsGreenSequence B₀ w = IsGreenSequenceFrom (initialYSeed B₀) w := by
  rfl

/-- The empty mutation word `[]` is a green sequence for any `B₀`. -/
@[simp]
theorem isGreenSequence_nil (B₀ : Matrix I I ℤ) : IsGreenSequence B₀ [] := by
  exact isGreenSequenceFrom_nil _

/-- A concatenated word `w₁ ++ w₂` is green for `B₀` iff `w₁` is green for `B₀` and `w₂` is
green from `ySeedAtWord B₀ w₁`. -/
theorem isGreenSequence_append_iff (B₀ : Matrix I I ℤ) (w₁ w₂ : List I) :
    IsGreenSequence B₀ (w₁ ++ w₂) ↔
      IsGreenSequence B₀ w₁ ∧ IsGreenSequenceFrom (ySeedAtWord B₀ w₁) w₂ := by
  rw [isGreenSequence_def, isGreenSequence_def, isGreenSequenceFrom_append, ← ySeedAtWord_def]

/-- Extending a word `w` by a single mutation `k` yields a green sequence iff `w` is green and
`k` is green at `w`. -/
theorem isGreenSequence_append_singleton_iff (B₀ : Matrix I I ℤ) (w : List I) (k : I) :
    IsGreenSequence B₀ (w ++ [k]) ↔ IsGreenSequence B₀ w ∧ IsGreenVertex B₀ w k := by
  rw [isGreenSequence_append_iff, isGreenSequenceFrom_cons, ← isGreenVertex_def]
  simp only [isGreenSequenceFrom_nil, and_true]

/-- Decidability of `IsGreenSequence` on finite index sets. -/
instance instDecidableIsGreenSequence (B₀ : Matrix I I ℤ) (w : List I) :
    Decidable (IsGreenSequence B₀ w) :=
  decidable_of_iff (IsGreenSequenceFrom (initialYSeed B₀) w) (by rw [isGreenSequence_def])

/-- A mutation word `w` is a **reddening sequence** for `B₀` if every mutable vertex `k : I` is
red at the end of `w`. -/
def IsReddeningSequence (B₀ : Matrix I I ℤ) (w : List I) : Prop :=
  ∀ k : I, IsRedVertex B₀ w k

/-- Definitional unfolding of `IsReddeningSequence`. -/
theorem isReddeningSequence_def (B₀ : Matrix I I ℤ) (w : List I) :
    IsReddeningSequence B₀ w = (∀ k : I, IsRedVertex B₀ w k) := by
  rfl

/-- Characterization of `IsReddeningSequence` as all vertices being red at the end of `w`. -/
@[simp]
theorem isReddeningSequence_iff {B₀ : Matrix I I ℤ} {w : List I} :
    IsReddeningSequence B₀ w ↔ ∀ k : I, IsRedVertex B₀ w k := by
  rfl

/-- Decidability of `IsReddeningSequence` on finite index sets. -/
instance instDecidableIsReddeningSequence (B₀ : Matrix I I ℤ) (w : List I) :
    Decidable (IsReddeningSequence B₀ w) :=
  decidable_of_iff (∀ k : I, IsRedVertex B₀ w k) isReddeningSequence_iff.symm

/-- On a nonempty mutable index set `I`, the empty word `[]` is never a reddening sequence. -/
theorem not_isReddeningSequence_nil [Nonempty I] (B₀ : Matrix I I ℤ) :
    ¬ IsReddeningSequence B₀ [] := by
  obtain ⟨k⟩ := ‹Nonempty I›
  intro h
  exact not_isRedVertex_nil B₀ k (h k)

/-- A mutation word `w` is a **maximal green sequence** for `B₀` if it is simultaneously a green
sequence and a reddening sequence. -/
def IsMaximalGreenSequence (B₀ : Matrix I I ℤ) (w : List I) : Prop :=
  IsGreenSequence B₀ w ∧ IsReddeningSequence B₀ w

/-- Definitional unfolding of `IsMaximalGreenSequence`. -/
theorem isMaximalGreenSequence_def (B₀ : Matrix I I ℤ) (w : List I) :
    IsMaximalGreenSequence B₀ w = (IsGreenSequence B₀ w ∧ IsReddeningSequence B₀ w) := by
  rfl

/-- Characterization of `IsMaximalGreenSequence` as a green reddening sequence. -/
@[simp]
theorem isMaximalGreenSequence_iff {B₀ : Matrix I I ℤ} {w : List I} :
    IsMaximalGreenSequence B₀ w ↔ IsGreenSequence B₀ w ∧ IsReddeningSequence B₀ w := by
  rfl

/-- Decidability of `IsMaximalGreenSequence` on finite index sets. -/
instance instDecidableIsMaximalGreenSequence (B₀ : Matrix I I ℤ) (w : List I) :
    Decidable (IsMaximalGreenSequence B₀ w) :=
  decidable_of_iff (IsGreenSequence B₀ w ∧ IsReddeningSequence B₀ w)
    isMaximalGreenSequence_iff.symm

/-- Every maximal green sequence is a green sequence. -/
theorem IsMaximalGreenSequence.isGreenSequence {B₀ : Matrix I I ℤ} {w : List I}
    (h : IsMaximalGreenSequence B₀ w) : IsGreenSequence B₀ w := by
  exact h.1

/-- Every maximal green sequence is a reddening sequence. -/
theorem IsMaximalGreenSequence.isReddeningSequence {B₀ : Matrix I I ℤ} {w : List I}
    (h : IsMaximalGreenSequence B₀ w) : IsReddeningSequence B₀ w := by
  exact h.2

/-- On a nonempty mutable index set `I`, every maximal green sequence is nonempty. -/
theorem IsMaximalGreenSequence.ne_nil [Nonempty I] {B₀ : Matrix I I ℤ} {w : List I}
    (h : IsMaximalGreenSequence B₀ w) : w ≠ [] := by
  rintro rfl
  exact not_isReddeningSequence_nil B₀ h.isReddeningSequence

end ReddeningAndMaximalGreen

/-! ### 3. Combinatorial Donaldson–Thomas Permutations and Second Duality -/

section DonaldsonThomasPermutations

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- A mutation word `w` **realizes the combinatorial Donaldson–Thomas transformation** with
permutation `σ : Perm I` if the final tropical `c`-matrix equals the negative permutation matrix
`-submatrix 1 σ id` (row `i` equals `-e_{σ(i)}`) and the final exchange matrix equals the
`σ`-reindexed initial exchange matrix `B₀.submatrix σ σ`. -/
def RealizesDTPermutation (B₀ : Matrix I I ℤ) (w : List I) (σ : Equiv.Perm I) : Prop :=
  (ySeedAtWord B₀ w).cMatrix = -(1 : Matrix I I ℤ).submatrix σ id ∧
    (ySeedAtWord B₀ w).exchange = B₀.submatrix σ σ

/-- Definitional unfolding of `RealizesDTPermutation`. -/
theorem realizesDTPermutation_def (B₀ : Matrix I I ℤ) (w : List I) (σ : Equiv.Perm I) :
    RealizesDTPermutation B₀ w σ =
      ((ySeedAtWord B₀ w).cMatrix = -(1 : Matrix I I ℤ).submatrix σ id ∧
        (ySeedAtWord B₀ w).exchange = B₀.submatrix σ σ) := by
  rfl

/-- Every mutation word realizing a combinatorial DT permutation is a reddening sequence. -/
theorem RealizesDTPermutation.isReddeningSequence {B₀ : Matrix I I ℤ} {w : List I}
    {σ : Equiv.Perm I} (h : RealizesDTPermutation B₀ w σ) :
    IsReddeningSequence B₀ w := by
  intro k
  rw [isRedVertex_iff_forall_nonpos, h.1]
  intro j
  simp only [Matrix.neg_apply, Matrix.submatrix_apply, id_eq, Matrix.one_apply]
  split_ifs <;> omega

/-- **Uniqueness of the DT permutation**: for a fixed initial matrix `B₀` and word `w`, at most
one permutation `σ : Perm I` can satisfy `RealizesDTPermutation B₀ w σ`. -/
theorem RealizesDTPermutation.unique_perm {B₀ : Matrix I I ℤ} {w : List I}
    {σ₁ σ₂ : Equiv.Perm I} (h₁ : RealizesDTPermutation B₀ w σ₁)
    (h₂ : RealizesDTPermutation B₀ w σ₂) : σ₁ = σ₂ := by
  ext i
  have hmat : -(1 : Matrix I I ℤ).submatrix σ₁ id = -(1 : Matrix I I ℤ).submatrix σ₂ id :=
    h₁.1.symm.trans h₂.1
  have hent := congrFun (congrFun hmat i) (σ₁ i)
  simp only [Matrix.neg_apply, Matrix.submatrix_apply, id_eq, Matrix.one_apply, ↓reduceIte,
    neg_inj] at hent
  split_ifs at hent with h
  · exact h.symm
  · omega

/-- **Tropical `g`-matrix at a DT sequence via Nakanishi–Zelevinsky second duality**: when `B₀` is
skew-symmetrizable over a finite index set `I` and `w` realizes the DT permutation `σ` for `-B₀ᵀ`,
the tropical `g`-matrix `gMatrix B₀ w` equals `-(1 : Matrix I I ℤ).submatrix id σ`. -/
theorem gMatrix_of_realizesDTPermutation_neg_transpose {B₀ : Matrix I I ℤ}
    {d : I → ℤ} (hd : B₀.IsSkewSymmetrizer d) {w : List I} {σ : Equiv.Perm I}
    (hw : RealizesDTPermutation (-B₀ᵀ) w σ) :
    gMatrix B₀ w = -(1 : Matrix I I ℤ).submatrix id σ := by
  have hinv := cMatrix_neg_transpose_mul_gMatrix hd w
  rw [hw.1] at hinv
  let P : Matrix I I ℤ := -(1 : Matrix I I ℤ).submatrix id σ
  have hP_right : P * (-(1 : Matrix I I ℤ).submatrix σ id) = 1 := by
    ext i j
    simp only [P, Matrix.mul_apply, Matrix.neg_apply, Matrix.submatrix_apply, id_eq,
      Matrix.one_apply, neg_mul_neg]
    have hsum : (∑ k : I, (if i = σ k then (1 : ℤ) else 0) * if σ k = j then 1 else 0) =
        ∑ m : I, (if i = m then (1 : ℤ) else 0) * if m = j then 1 else 0 :=
      Equiv.sum_comp σ fun m ↦ (if i = m then (1 : ℤ) else 0) * if m = j then 1 else 0
    rw [hsum]
    by_cases hij : i = j
    · subst hij; simp
    · simp only [hij, ↓reduceIte]
      refine Finset.sum_eq_zero fun m _ ↦ ?_
      by_cases him : i = m
      · subst him; simp [hij]
      · simp [him]
  have hstep1 : P * ((-(1 : Matrix I I ℤ).submatrix σ id) * gMatrix B₀ w) = P := by
    rw [hinv, Matrix.mul_one]
  rw [← Matrix.mul_assoc, hP_right, Matrix.one_mul] at hstep1
  exact hstep1

end DonaldsonThomasPermutations

/-! ### 4. Concrete Rank-Two `A₂` Maximal Green and Non-Green Reddening Sequences -/

section A2Examples

/-- The oriented `A₂` skew-symmetric exchange matrix `[[0, 1], [-1, 0]]` on `Fin 2`. -/
def a2SkewMatrix : Matrix (Fin 2) (Fin 2) ℤ :=
  Matrix.of fun i j ↦
    if i = 0 ∧ j = 1 then 1 else if i = 1 ∧ j = 0 then -1 else 0

private theorem a2SkewMatrix_apply (i j : Fin 2) :
    a2SkewMatrix i j = if i = 0 ∧ j = 1 then 1 else if i = 1 ∧ j = 0 then -1 else 0 := by
  rfl

private theorem a2_step_one_cMatrix_zero :
    (ySeedAtWord a2SkewMatrix [1]).cMatrix 0 = Pi.single 0 1 := by
  have h1 : cVectorSign ((1 : Matrix (Fin 2) (Fin 2) ℤ) 1) = 1 :=
    cVectorSign_eq_one_iff.mpr ⟨1, by simp⟩
  ext j
  rw [ySeedAtWord_singleton, TropicalYSeed.mutate_cMatrix, initialYSeed_exchange,
    initialYSeed_cMatrix, cMatrixMutation_apply_of_ne (by decide) j, h1, a2SkewMatrix_apply]
  have hp : ((1 : ℤ) * (if (1 : Fin 2) = 0 ∧ (0 : Fin 2) = 1 then 1
      else if (1 : Fin 2) = 1 ∧ (0 : Fin 2) = 0 then -1 else 0))⁺ = 0 := by decide
  rw [hp, zero_mul, add_zero]
  rcases Fin.exists_fin_two.mp ⟨j, rfl⟩ with rfl | rfl <;> simp

/-- The length-2 word `[1, 0]` is a maximal green sequence for `a2SkewMatrix`. -/
theorem isMaximalGreenSequence_a2_one_zero :
    IsMaximalGreenSequence a2SkewMatrix [1, 0] := by
  have hpair : ([1, 0] : List (Fin 2)) = [1] ++ [0] := rfl
  have hgreen : IsGreenSequence a2SkewMatrix [1, 0] := by
    rw [hpair, isGreenSequence_append_singleton_iff]
    refine ⟨?_, by rw [IsGreenVertex, a2_step_one_cMatrix_zero, cVectorSign_single_one]⟩
    rw [show ([1] : List (Fin 2)) = [] ++ [1] from rfl, isGreenSequence_append_singleton_iff]
    exact ⟨isGreenSequence_nil _, isGreenVertex_nil _ 1⟩
  refine ⟨hgreen, fun k ↦ ?_⟩
  rcases Fin.exists_fin_two.mp ⟨k, rfl⟩ with rfl | rfl
  · rw [hpair]
    exact (isRedVertex_append_singleton_same_iff
      (by rw [a2_step_one_cMatrix_zero]; intro h; have := congrFun h 0; simp at this)
      (by rw [a2_step_one_cMatrix_zero]; exact isSignCoherentVec_single 0 1)).mpr
      (by rw [IsGreenVertex, a2_step_one_cMatrix_zero, cVectorSign_single_one])
  · rw [isRedVertex_iff_forall_nonpos, hpair, ySeedAtWord_append_singleton,
      TropicalYSeed.mutate_cMatrix]
    intro j
    rw [cMatrixMutation_apply_of_ne (by decide) j]
    have hs0 : cVectorSign ((ySeedAtWord a2SkewMatrix [1]).cMatrix 0) = 1 := by
      rw [a2_step_one_cMatrix_zero, cVectorSign_single_one]
    have hB01 : (ySeedAtWord a2SkewMatrix [1]).exchange 0 1 = -1 := by
      rw [ySeedAtWord_singleton, TropicalYSeed.mutate_exchange, initialYSeed_exchange,
        squareMatrixMutation_apply_col, a2SkewMatrix_apply]
      decide
    have hc1 : (ySeedAtWord a2SkewMatrix [1]).cMatrix 1 = -Pi.single 1 1 := by
      ext m
      rw [ySeedAtWord_singleton, TropicalYSeed.mutate_cMatrix, initialYSeed_cMatrix,
        cMatrixMutation_apply_same]
      rcases Fin.exists_fin_two.mp ⟨m, rfl⟩ with rfl | rfl <;> simp
    rw [hs0, hB01, congrFun hc1 j]
    have hp : ((1 : ℤ) * (-1))⁺ = 0 := rfl
    rw [hp, zero_mul, add_zero]
    rcases Fin.exists_fin_two.mp ⟨j, rfl⟩ with rfl | rfl <;> simp

private theorem a2_step_zero_cMatrix_zero :
    (ySeedAtWord a2SkewMatrix [0]).cMatrix 0 = -Pi.single 0 1 := by
  ext j
  rw [ySeedAtWord_singleton, TropicalYSeed.mutate_cMatrix, initialYSeed_cMatrix,
    cMatrixMutation_apply_same]
  rcases Fin.exists_fin_two.mp ⟨j, rfl⟩ with rfl | rfl <;> simp

private theorem a2_step_zero_cMatrix_one :
    (ySeedAtWord a2SkewMatrix [0]).cMatrix 1 = Pi.single 1 1 + Pi.single 0 1 := by
  have hs0 : cVectorSign ((1 : Matrix (Fin 2) (Fin 2) ℤ) 0) = 1 :=
    cVectorSign_eq_one_iff.mpr ⟨0, by simp⟩
  ext j
  rw [ySeedAtWord_singleton, TropicalYSeed.mutate_cMatrix, initialYSeed_exchange,
    initialYSeed_cMatrix, cMatrixMutation_apply_of_ne (by decide) j, hs0, a2SkewMatrix_apply]
  have hp : ((1 : ℤ) * (if (0 : Fin 2) = 0 ∧ (1 : Fin 2) = 1 then 1
      else if (0 : Fin 2) = 1 ∧ (1 : Fin 2) = 0 then -1 else 0))⁺ = 1 := by decide
  rw [hp, one_mul]
  rcases Fin.exists_fin_two.mp ⟨j, rfl⟩ with rfl | rfl <;> simp

private theorem a2_step_zero_exchange_one_zero :
    (ySeedAtWord a2SkewMatrix [0]).exchange 1 0 = 1 := by
  rw [ySeedAtWord_singleton, TropicalYSeed.mutate_exchange, initialYSeed_exchange,
    squareMatrixMutation_apply_col, a2SkewMatrix_apply]
  decide

private theorem a2_step_zero_one_color_transfer :
    IsRedVertex a2SkewMatrix [0, 1] 1 ∧
      (ySeedAtWord a2SkewMatrix [0, 1]).cMatrix 0 = Pi.single 1 1 ∧
      IsGreenVertex a2SkewMatrix [0, 1] 0 :=
  color_transfer_of_unit_cVector (B₀ := a2SkewMatrix) (w := [0])
    (k := 1) (i := 0) (a := 1) (b := 0) (by decide) (by decide)
    a2_step_zero_cMatrix_one a2_step_zero_cMatrix_zero a2_step_zero_exchange_one_zero

private theorem a2_step_zero_one_cMatrix_one :
    (ySeedAtWord a2SkewMatrix [0, 1]).cMatrix 1 = -(Pi.single 1 1 + Pi.single 0 1) := by
  rw [show ([0, 1] : List (Fin 2)) = [0] ++ [1] from rfl, ySeedAtWord_append_singleton,
    TropicalYSeed.mutate_cMatrix, cMatrixMutation_apply_same, a2_step_zero_cMatrix_one]

private theorem a2_step_zero_one_exchange :
    (ySeedAtWord a2SkewMatrix [0, 1]).exchange = a2SkewMatrix := by
  ext i j
  rw [show ([0, 1] : List (Fin 2)) = [0] ++ [1] from rfl, ySeedAtWord_append_singleton,
    TropicalYSeed.mutate_exchange, ySeedAtWord_singleton, TropicalYSeed.mutate_exchange,
    initialYSeed_exchange]
  rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl <;>
    rcases Fin.exists_fin_two.mp ⟨j, rfl⟩ with rfl | rfl
  · rw [squareMatrixMutation_apply_of_ne (by decide) (by decide),
      squareMatrixMutation_apply_row, squareMatrixMutation_apply_col,
      squareMatrixMutation_apply_row]
    simp [a2SkewMatrix_apply]
  · rw [squareMatrixMutation_apply_col, squareMatrixMutation_apply_row, a2SkewMatrix_apply]
    decide
  · rw [squareMatrixMutation_apply_row, squareMatrixMutation_apply_col, a2SkewMatrix_apply]
    decide
  · rw [squareMatrixMutation_apply_row, squareMatrixMutation_apply_of_ne (by decide) (by decide)]
    simp [a2SkewMatrix_apply]

/-- The length-3 word `[0, 1, 0]` realizes the combinatorial DT transformation of `a2SkewMatrix`
with nontrivial transposition `Equiv.swap 0 1`. -/
theorem realizesDTPermutation_a2_zero_one_zero :
    RealizesDTPermutation a2SkewMatrix [0, 1, 0] (Equiv.swap 0 1) := by
  have hc0_step2 := a2_step_zero_one_color_transfer.2.1
  rw [realizesDTPermutation_def]
  have hw3 : ([0, 1, 0] : List (Fin 2)) = [0, 1] ++ [0] := rfl
  constructor
  · ext i j
    rw [hw3, ySeedAtWord_append_singleton, TropicalYSeed.mutate_cMatrix]
    rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl
    · rw [congrFun (cMatrixMutation_apply_same _ _ 0) j, hc0_step2]
      rcases Fin.exists_fin_two.mp ⟨j, rfl⟩ with rfl | rfl <;> simp [Matrix.one_apply]
    · rw [cMatrixMutation_apply_of_ne (by decide) j, hc0_step2, cVectorSign_single_one,
        a2_step_zero_one_exchange, a2SkewMatrix_apply,
        congrFun a2_step_zero_one_cMatrix_one j]
      have hp : ((1 : ℤ) * (if (0 : Fin 2) = 0 ∧ (1 : Fin 2) = 1 then 1
          else if (0 : Fin 2) = 1 ∧ (1 : Fin 2) = 0 then -1 else 0))⁺ = 1 := by decide
      rw [hp, one_mul]
      rcases Fin.exists_fin_two.mp ⟨j, rfl⟩ with rfl | rfl <;> simp [Matrix.one_apply]
  · ext i j
    rw [hw3, ySeedAtWord_append_singleton, TropicalYSeed.mutate_exchange,
      a2_step_zero_one_exchange]
    rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl <;>
      rcases Fin.exists_fin_two.mp ⟨j, rfl⟩ with rfl | rfl
    · rw [squareMatrixMutation_apply_row]; simp [a2SkewMatrix_apply]
    · rw [squareMatrixMutation_apply_row]; simp [a2SkewMatrix_apply]
    · rw [squareMatrixMutation_apply_col]; simp [a2SkewMatrix_apply]
    · rw [squareMatrixMutation_apply_of_ne (by decide) (by decide)]
      simp [a2SkewMatrix_apply]

/-- The length-3 word `[0, 1, 0]` (pentagon half-period) is also a maximal green sequence for
`a2SkewMatrix`. -/
theorem isMaximalGreenSequence_a2_zero_one_zero :
    IsMaximalGreenSequence a2SkewMatrix [0, 1, 0] := by
  refine ⟨?_, realizesDTPermutation_a2_zero_one_zero.isReddeningSequence⟩
  rw [show ([0, 1, 0] : List (Fin 2)) = ([0] ++ [1]) ++ [0] from rfl,
    isGreenSequence_append_singleton_iff, isGreenSequence_append_singleton_iff]
  refine ⟨⟨?_, ?_⟩, a2_step_zero_one_color_transfer.2.2⟩
  · rw [show ([0] : List (Fin 2)) = [] ++ [0] from rfl, isGreenSequence_append_singleton_iff]
    exact ⟨isGreenSequence_nil _, isGreenVertex_nil _ 0⟩
  · rw [isGreenVertex_iff_exists_pos, a2_step_zero_cMatrix_one]
    exact ⟨0, by simp⟩

/-- **Reddening does not imply maximal green**: the word `[1, 1, 1, 0]` is a reddening sequence for
`a2SkewMatrix` (having the same final tropical seed as `[1, 0]`), yet is not a maximal green
sequence because its second step mutates at the already-red vertex `1`. -/
theorem exists_isReddeningSequence_not_isMaximalGreenSequence :
    IsReddeningSequence a2SkewMatrix [1, 1, 1, 0] ∧
      ¬ IsMaximalGreenSequence a2SkewMatrix [1, 1, 1, 0] := by
  have hc1 : (initialYSeed a2SkewMatrix).cMatrix 1 ≠ 0 := by
    intro h; have := congrFun h 1; simp [initialYSeed_cMatrix] at this
  have hsc1 : IsSignCoherentVec ((initialYSeed a2SkewMatrix).cMatrix 1) := by
    rw [initialYSeed_cMatrix]
    refine Or.inl fun j ↦ ?_
    rcases Fin.exists_fin_two.mp ⟨j, rfl⟩ with rfl | rfl <;> simp
  have hmut2 : ((initialYSeed a2SkewMatrix).mutate 1).mutate 1 = initialYSeed a2SkewMatrix :=
    mutate_mutate_of_isSignCoherentVec _ hc1 hsc1
  have hseed_eq : ySeedAtWord a2SkewMatrix [1, 1, 1, 0] = ySeedAtWord a2SkewMatrix [1, 0] := by
    simp only [ySeedAtWord_def, List.foldl_cons, hmut2]
  refine ⟨fun k ↦ ?_, fun hmg ↦ ?_⟩
  · rw [IsRedVertex, hseed_eq]
    exact isMaximalGreenSequence_a2_one_zero.isReddeningSequence k
  · have hg := hmg.isGreenSequence
    rw [show ([1, 1, 1, 0] : List (Fin 2)) = [1, 1] ++ [1, 0] from rfl,
      isGreenSequence_append_iff] at hg
    have hg2 := hg.1
    rw [show ([1, 1] : List (Fin 2)) = [1] ++ [1] from rfl,
      isGreenSequence_append_singleton_iff] at hg2
    exact (isRedVertex_iff_not_isGreenVertex.mp (isRedVertex_singleton_same a2SkewMatrix 1))
      hg2.2

end A2Examples

end ClusterAlgebra
