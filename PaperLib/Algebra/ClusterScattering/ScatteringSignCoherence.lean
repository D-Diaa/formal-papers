module

public import PaperLib.Algebra.ClusterScattering.SignCoherence

import PaperLib.Algebra.ClusterScattering.ScatteringMutation

/-!
# Gross–Hacking–Keel–Kontsevich $c$-Vector Sign-Coherence Theorem

This module proves the canonical Gross–Hacking–Keel–Kontsevich (GHKK) sign-coherence theorem for
skew-symmetrizable integer exchange matrices on finite index sets under standard Lean axioms (via
formal cluster
scattering diagrams and mutation invariance in `ScatteringMutation`), derives its standard
consequences across tropical $Y$-seeds and principal framed extended matrices, and records
elementary base-case witnesses and hypothesis-sharpness counterexamples:

1. **Canonical GHKK theorem (`thm:cs-ghkk-sign-coherence`)**: proves
   `TauCeti.grossHackingKeelKontsevich_signCoherence`, asserting `HasSignCoherentYSeedPattern B₀`
   for every skew-symmetrizable `B₀ : Matrix I I ℤ` on a finite index set `I`.
2. **Standard GHKK corollaries (`cor:cs-ghkk-corollaries`)**: derives universal, skew-symmetric,
   principal-framed, and `ExchangeMatrix` forms of sign coherence; all-word tropical and framed
   sign coherence; strict positivity or negativity of every $c$-vector; green/red dichotomy and
   step-sequence sign coherence; exact Fomin–Zelevinsky tropical-framed alignment; unimodularity
   (`det = (-1) ^ w.length`, `±1`, `IsUnit`), `ℤ`-basis properties, and row nonvanishing of
   `framedCMatrix (principalExtendedAtWord B₀ w)`; involutivity, adjacent-pair cancellation, and
   reverse-word cancellation for `ySeedAtWord`; and mutation-class invariance of sign coherence.
3. **Elementary base-case witnesses and sharpness counterexamples
   (`prop:cs-ghkk-base-and-sharpness`)**: proves directly that sign coherence holds on `Fin 1`, for
   the non-skew-symmetric type $B_2$ exchange matrix and an infinite-mutation-class wild rank-$2$
   matrix (`|b_{01} b_{10}| = 6 ≥ 4`) on `Fin 2`, and for the zero matrix in arbitrary finite rank;
   and exhibits explicit zero-diagonal non-skew-symmetrizable counterexamples on `Fin 2` and on
   every nontrivial finite index type `I` where both tropical and principal framed sign coherence
   fail at a reduced word of length `2`.

## Main declarations

- `TauCeti.grossHackingKeelKontsevich_signCoherence`
- `TauCeti.hasSkewSymmetrizableSignCoherence`,
  `TauCeti.grossHackingKeelKontsevichSignCoherence`,
  `TauCeti.hasSkewSymmetricSignCoherence`,
  `TauCeti.hasSkewSymmetrizableFramedSignCoherence`,
  `TauCeti.hasSkewSymmetricFramedSignCoherence`,
  `TauCeti.hasSignCoherentYSeedPattern_of_skewSymmetric`,
  `TauCeti.ExchangeMatrix.hasSignCoherentYSeedPattern`
- `TauCeti.isSignCoherent_ySeedAtWord_of_isSkewSymmetrizer`,
  `TauCeti.isSignCoherentVec_cMatrix_of_isSkewSymmetrizer`,
  `TauCeti.pos_or_neg_cMatrix_of_isSkewSymmetrizer`,
  `TauCeti.isSignCoherentExtended_principalExtendedAtWord_of_isSkewSymmetrizer`,
  `TauCeti.isGreenDirection_or_isRedDirection_of_isSkewSymmetrizer`,
  `TauCeti.isSignCoherentStepSeq_of_isSkewSymmetrizer`
- `TauCeti.framedCMatrix_principalExtendedAtWord_eq_cMatrix_of_isSkewSymmetrizer`,
  `TauCeti.det_framedCMatrix_principalExtendedAtWord_of_isSkewSymmetrizer`,
  `TauCeti.det_framedCMatrix_eq_one_or_neg_one_of_isSkewSymmetrizer`,
  `TauCeti.isUnit_det_framedCMatrix_of_isSkewSymmetrizer`,
  `TauCeti.linearIndependent_framedCMatrix_of_isSkewSymmetrizer`,
  `TauCeti.span_framedCMatrix_eq_top_of_isSkewSymmetrizer`,
  `TauCeti.framedCMatrix_ne_zero_of_isSkewSymmetrizer`
- `TauCeti.mutate_mutate_ySeedAtWord_of_isSkewSymmetrizer`,
  `TauCeti.ySeedAtWord_append_cons_cons_of_isSkewSymmetrizer`,
  `TauCeti.ySeedAtWord_append_reverse_of_isSkewSymmetrizer`,
  `TauCeti.hasSignCoherentYSeedPattern_matrixAtWord_of_isSkewSymmetrizer`
- `TauCeti.hasSkewSymmetrizableSignCoherence_fin_one_pureZFC`,
  `TauCeti.hasSignCoherentYSeedPattern_typeB2_pureZFC`,
  `TauCeti.hasSignCoherentYSeedPattern_wildRankTwo_pureZFC`,
  `TauCeti.hasSignCoherentYSeedPattern_zero_of_pos_pureZFC`,
  `TauCeti.sharpness_nonSkewSymmetrizable_fin_two_pureZFC`,
  `TauCeti.sharpness_nonSkewSymmetrizable_nontrivial_pureZFC`
-/

@[expose] public section

open Matrix

namespace TauCeti

/-! ### 1. Canonical Gross–Hacking–Keel–Kontsevich Sign-Coherence Theorem -/

section MainTheorem

/-- **Gross–Hacking–Keel–Kontsevich $c$-vector sign-coherence theorem**
(Gross–Hacking–Keel–Kontsevich 2018, *J. Amer. Math. Soc.* 31, 497–608): every skew-symmetrizable
square integer exchange matrix `B₀ : Matrix I I ℤ` on a finite index set `I` has a sign-coherent
tropical `Y`-seed pattern. -/
theorem grossHackingKeelKontsevich_signCoherence.{u}
    {I : Type u} [Fintype I] [DecidableEq I] {B₀ : Matrix I I ℤ} {d : I → ℤ}
    (hB₀ : B₀.IsSkewSymmetrizer d) : HasSignCoherentYSeedPattern B₀ :=
  grossHackingKeelKontsevich_signCoherence_proof hB₀

end MainTheorem

/-! ### 2. Standard Consequences -/

section Corollaries

universe u

private theorem pos_or_neg_of_isSignCoherentVec_of_ne_zero {I : Type*} {c : I → ℤ}
    (hc0 : c ≠ 0) (hc : IsSignCoherentVec c) : 0 < c ∨ c < 0 := by
  obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hc0
  rcases isSignCoherentVec_iff.mp hc with hpos | hneg
  · exact Or.inl (Pi.lt_def.mpr ⟨hpos, j₀, lt_of_le_of_ne (hpos j₀) (Ne.symm hj₀)⟩)
  · exact Or.inr (Pi.lt_def.mpr ⟨hneg, j₀, lt_of_le_of_ne (hneg j₀) hj₀⟩)

/-- Every finite index type `I` satisfies skew-symmetrizable $c$-vector sign coherence. -/
theorem hasSkewSymmetrizableSignCoherence (I : Type u) [Fintype I] [DecidableEq I] :
    HasSkewSymmetrizableSignCoherence I :=
  fun _ _ hB₀ ↦ grossHackingKeelKontsevich_signCoherence hB₀

/-- Universal Gross–Hacking–Keel–Kontsevich skew-symmetrizable $c$-vector sign coherence holds
across all finite index types `Fin n`. -/
theorem grossHackingKeelKontsevichSignCoherence : GrossHackingKeelKontsevichSignCoherence :=
  fun n ↦ hasSkewSymmetrizableSignCoherence (Fin n)

/-- Every finite index type `I` satisfies skew-symmetric $c$-vector sign coherence. -/
theorem hasSkewSymmetricSignCoherence (I : Type u) [Fintype I] [DecidableEq I] :
    HasSkewSymmetricSignCoherence I :=
  (hasSkewSymmetrizableSignCoherence I).to_skewSymmetric

/-- Every finite index type `I` satisfies skew-symmetrizable principal framed sign coherence. -/
theorem hasSkewSymmetrizableFramedSignCoherence (I : Type u) [Finite I] [DecidableEq I] :
    HasSkewSymmetrizableFramedSignCoherence I := by
  let _ : Fintype I := Fintype.ofFinite I
  exact (hasSkewSymmetrizableSignCoherence_iff_framed I).mp (hasSkewSymmetrizableSignCoherence I)

/-- Every finite index type `I` satisfies skew-symmetric principal framed sign coherence. -/
theorem hasSkewSymmetricFramedSignCoherence (I : Type u) [Finite I] [DecidableEq I] :
    HasSkewSymmetricFramedSignCoherence I :=
  (hasSkewSymmetrizableFramedSignCoherence I).to_skewSymmetricFramed

section CorollariesFintype

variable {I : Type u} [Fintype I] [DecidableEq I]

/-- Every skew-symmetric square integer matrix `B₀ : Matrix I I ℤ` on a finite index set `I` has a
sign-coherent tropical `Y`-seed pattern. -/
theorem hasSignCoherentYSeedPattern_of_skewSymmetric {B₀ : Matrix I I ℤ}
    (hB₀ : B₀.IsSkewSymmetrizer (fun _ ↦ 1)) : HasSignCoherentYSeedPattern B₀ :=
  grossHackingKeelKontsevich_signCoherence hB₀

/-- Every square `TauCeti.ExchangeMatrix` on a finite index set `I` has a sign-coherent tropical
`Y`-seed pattern. -/
theorem ExchangeMatrix.hasSignCoherentYSeedPattern
    (B : ExchangeMatrix (Function.Embedding.refl I)) : HasSignCoherentYSeedPattern B.matrix :=
  grossHackingKeelKontsevich_signCoherence B.isSkewSymmetrizer

/-- For every skew-symmetrizable `B₀ : Matrix I I ℤ` and every mutation word `w : List I`, the
tropical `Y`-seed `ySeedAtWord B₀ w` is sign-coherent. -/
theorem isSignCoherent_ySeedAtWord_of_isSkewSymmetrizer {B₀ : Matrix I I ℤ} {d : I → ℤ}
    (hB₀ : B₀.IsSkewSymmetrizer d) (w : List I) : (ySeedAtWord B₀ w).IsSignCoherent :=
  (hasSignCoherentYSeedPattern_iff_forall_word B₀).mp
    (grossHackingKeelKontsevich_signCoherence hB₀) w

/-- For every skew-symmetrizable `B₀ : Matrix I I ℤ`, mutation word `w : List I`, and index `i`,
the `i`-th tropical `c`-vector `(ySeedAtWord B₀ w).cMatrix i` is sign-coherent. -/
theorem isSignCoherentVec_cMatrix_of_isSkewSymmetrizer {B₀ : Matrix I I ℤ} {d : I → ℤ}
    (hB₀ : B₀.IsSkewSymmetrizer d) (w : List I) (i : I) :
    IsSignCoherentVec ((ySeedAtWord B₀ w).cMatrix i) :=
  TropicalYSeed.isSignCoherent_iff.mp (isSignCoherent_ySeedAtWord_of_isSkewSymmetrizer hB₀ w) i

/-- Every tropical `c`-vector `(ySeedAtWord B₀ w).cMatrix i` of a skew-symmetrizable exchange matrix
`B₀` is strictly positive or strictly negative in the pointwise order on `I → ℤ`. -/
theorem pos_or_neg_cMatrix_of_isSkewSymmetrizer {B₀ : Matrix I I ℤ} {d : I → ℤ}
    (hB₀ : B₀.IsSkewSymmetrizer d) (w : List I) (i : I) :
    0 < (ySeedAtWord B₀ w).cMatrix i ∨ (ySeedAtWord B₀ w).cMatrix i < 0 :=
  pos_or_neg_of_isSignCoherentVec_of_ne_zero (ySeedAtWord_cMatrix_ne_zero B₀ w i)
    (isSignCoherentVec_cMatrix_of_isSkewSymmetrizer hB₀ w i)

/-- For every skew-symmetrizable `B₀ : Matrix I I ℤ` and mutation word `w : List I`, the framed
`c`-matrix of `principalExtendedAtWord B₀ w` equals `(ySeedAtWord B₀ w).cMatrix`. -/
theorem framedCMatrix_principalExtendedAtWord_eq_cMatrix_of_isSkewSymmetrizer
    {B₀ : Matrix I I ℤ} {d : I → ℤ} (hB₀ : B₀.IsSkewSymmetrizer d) (w : List I) :
    framedCMatrix (principalExtendedAtWord B₀ w) = (ySeedAtWord B₀ w).cMatrix :=
  (hasSkewSymmetrizableSignCoherence I).framedCMatrix_eq_cMatrix hB₀ w

/-- For every skew-symmetrizable `B₀ : Matrix I I ℤ` and mutation word `w : List I`, the framed
`c`-matrix `framedCMatrix (principalExtendedAtWord B₀ w)` has determinant `(-1) ^ w.length`. -/
theorem det_framedCMatrix_principalExtendedAtWord_of_isSkewSymmetrizer
    {B₀ : Matrix I I ℤ} {d : I → ℤ} (hB₀ : B₀.IsSkewSymmetrizer d) (w : List I) :
    (framedCMatrix (principalExtendedAtWord B₀ w)).det = (-1 : ℤ) ^ w.length :=
  (hasSkewSymmetrizableSignCoherence I).det_framedCMatrix hB₀ w

/-- For every skew-symmetrizable `B₀ : Matrix I I ℤ` and mutation word `w : List I`, the framed
`c`-matrix `framedCMatrix (principalExtendedAtWord B₀ w)` has determinant `1` or `-1`. -/
theorem det_framedCMatrix_eq_one_or_neg_one_of_isSkewSymmetrizer
    {B₀ : Matrix I I ℤ} {d : I → ℤ} (hB₀ : B₀.IsSkewSymmetrizer d) (w : List I) :
    (framedCMatrix (principalExtendedAtWord B₀ w)).det = 1 ∨
      (framedCMatrix (principalExtendedAtWord B₀ w)).det = -1 :=
  (hasSkewSymmetrizableSignCoherence I).det_framedCMatrix_eq_one_or_neg_one hB₀ w

/-- For every skew-symmetrizable `B₀ : Matrix I I ℤ` and mutation word `w : List I`, the framed
`c`-matrix `framedCMatrix (principalExtendedAtWord B₀ w)` is unimodular over `ℤ`. -/
theorem isUnit_det_framedCMatrix_of_isSkewSymmetrizer {B₀ : Matrix I I ℤ} {d : I → ℤ}
    (hB₀ : B₀.IsSkewSymmetrizer d) (w : List I) :
    IsUnit (framedCMatrix (principalExtendedAtWord B₀ w)).det :=
  (hasSkewSymmetrizableSignCoherence I).isUnit_det_framedCMatrix hB₀ w

/-- Mutating `ySeedAtWord B₀ w` twice in direction `k` recovers `ySeedAtWord B₀ w` for every
skew-symmetrizable `B₀ : Matrix I I ℤ`, mutation word `w : List I`, and direction `k : I`. -/
theorem mutate_mutate_ySeedAtWord_of_isSkewSymmetrizer {B₀ : Matrix I I ℤ} {d : I → ℤ}
    (hB₀ : B₀.IsSkewSymmetrizer d) (w : List I) (k : I) :
    ((ySeedAtWord B₀ w).mutate k).mutate k = ySeedAtWord B₀ w :=
  mutate_mutate_of_isSignCoherentVec (ySeedAtWord B₀ w) (ySeedAtWord_cMatrix_ne_zero B₀ w k)
    (isSignCoherentVec_cMatrix_of_isSkewSymmetrizer hB₀ w k)

/-- Adjacent equal mutation directions `k :: k` cancel in `ySeedAtWord B₀` for every
skew-symmetrizable `B₀ : Matrix I I ℤ`. -/
theorem ySeedAtWord_append_cons_cons_of_isSkewSymmetrizer {B₀ : Matrix I I ℤ} {d : I → ℤ}
    (hB₀ : B₀.IsSkewSymmetrizer d) (u : List I) (k : I) (v : List I) :
    ySeedAtWord B₀ (u ++ k :: k :: v) = ySeedAtWord B₀ (u ++ v) :=
  ySeedAtWord_append_cons_cons_of_isSignCoherentVec
    (isSignCoherentVec_cMatrix_of_isSkewSymmetrizer hB₀ u k) v

/-- Evaluating `ySeedAtWord B₀` along `w ++ w.reverse` recovers `initialYSeed B₀` for every
skew-symmetrizable `B₀ : Matrix I I ℤ` and mutation word `w : List I`. -/
theorem ySeedAtWord_append_reverse_of_isSkewSymmetrizer {B₀ : Matrix I I ℤ} {d : I → ℤ}
    (hB₀ : B₀.IsSkewSymmetrizer d) (w : List I) :
    ySeedAtWord B₀ (w ++ w.reverse) = initialYSeed B₀ := by
  induction w using List.reverseRecOn with
  | nil => rfl
  | append_singleton u k ih =>
    have hsplit : (u ++ [k]) ++ (u ++ [k]).reverse = u ++ k :: k :: u.reverse := by
      simp [List.append_assoc]
    rw [hsplit, ySeedAtWord_append_cons_cons_of_isSkewSymmetrizer hB₀ u k u.reverse, ih]

/-- Every matrix `matrixAtWord B₀ w` in the mutation class of a skew-symmetrizable `B₀` has a
sign-coherent tropical `Y`-seed pattern. -/
theorem hasSignCoherentYSeedPattern_matrixAtWord_of_isSkewSymmetrizer
    {B₀ : Matrix I I ℤ} {d : I → ℤ} (hB₀ : B₀.IsSkewSymmetrizer d) (w : List I) :
    HasSignCoherentYSeedPattern (matrixAtWord B₀ w) :=
  grossHackingKeelKontsevich_signCoherence (hB₀.matrixAtWord w)

end CorollariesFintype

section CorollariesFinite

variable {I : Type u} [Finite I] [DecidableEq I]

/-- For every skew-symmetrizable `B₀ : Matrix I I ℤ` and mutation word `w : List I`, the principal
extended matrix `principalExtendedAtWord B₀ w` is sign-coherent. -/
theorem isSignCoherentExtended_principalExtendedAtWord_of_isSkewSymmetrizer
    {B₀ : Matrix I I ℤ} {d : I → ℤ} (hB₀ : B₀.IsSkewSymmetrizer d) (w : List I) :
    IsSignCoherentExtended (principalExtendedAtWord B₀ w) :=
  hasSkewSymmetrizableFramedSignCoherence I B₀ d hB₀ w

/-- For every skew-symmetrizable `B₀ : Matrix I I ℤ`, mutation word `w : List I`, and direction
`k : I`, direction `k` in `principalExtendedAtWord B₀ w` is either green or red. -/
theorem isGreenDirection_or_isRedDirection_of_isSkewSymmetrizer
    {B₀ : Matrix I I ℤ} {d : I → ℤ} (hB₀ : B₀.IsSkewSymmetrizer d) (w : List I) (k : I) :
    IsGreenDirection (principalExtendedAtWord B₀ w) k ∨
      IsRedDirection (principalExtendedAtWord B₀ w) k :=
  isGreenDirection_or_isRedDirection_iff.mpr
    (isSignCoherentExtended_iff.mp
      (isSignCoherentExtended_principalExtendedAtWord_of_isSkewSymmetrizer hB₀ w) k)

/-- Every mutation word `w : List I` is a sign-coherent step sequence from any skew-symmetrizable
exchange matrix `B₀ : Matrix I I ℤ`. -/
theorem isSignCoherentStepSeq_of_isSkewSymmetrizer {B₀ : Matrix I I ℤ} {d : I → ℤ}
    (hB₀ : B₀.IsSkewSymmetrizer d) (w : List I) : IsSignCoherentStepSeq B₀ w :=
  isSignCoherentStepSeq_iff.mpr fun u k _ _ ↦
    isGreenDirection_or_isRedDirection_of_isSkewSymmetrizer hB₀ u k

/-- For every skew-symmetrizable `B₀ : Matrix I I ℤ` and mutation word `w : List I`, the rows of
`framedCMatrix (principalExtendedAtWord B₀ w)` are `ℤ`-linearly independent. -/
theorem linearIndependent_framedCMatrix_of_isSkewSymmetrizer {B₀ : Matrix I I ℤ} {d : I → ℤ}
    (hB₀ : B₀.IsSkewSymmetrizer d) (w : List I) :
    LinearIndependent ℤ (fun i : I ↦ framedCMatrix (principalExtendedAtWord B₀ w) i) :=
  linearIndependent_framedCMatrix_of_isSignCoherentStepSeq
    (isSignCoherentStepSeq_of_isSkewSymmetrizer hB₀ w)

/-- For every skew-symmetrizable `B₀ : Matrix I I ℤ` and mutation word `w : List I`, the rows of
`framedCMatrix (principalExtendedAtWord B₀ w)` span `I → ℤ` over `ℤ`. -/
theorem span_framedCMatrix_eq_top_of_isSkewSymmetrizer {B₀ : Matrix I I ℤ} {d : I → ℤ}
    (hB₀ : B₀.IsSkewSymmetrizer d) (w : List I) :
    Submodule.span ℤ
      (Set.range fun i : I ↦ framedCMatrix (principalExtendedAtWord B₀ w) i) = ⊤ :=
  span_framedCMatrix_eq_top_of_isSignCoherentStepSeq
    (isSignCoherentStepSeq_of_isSkewSymmetrizer hB₀ w)

/-- For every skew-symmetrizable `B₀ : Matrix I I ℤ`, mutation word `w : List I`, and index `i`,
row `i` of `framedCMatrix (principalExtendedAtWord B₀ w)` is nonzero. -/
theorem framedCMatrix_ne_zero_of_isSkewSymmetrizer {B₀ : Matrix I I ℤ} {d : I → ℤ}
    (hB₀ : B₀.IsSkewSymmetrizer d) (w : List I) (i : I) :
    framedCMatrix (principalExtendedAtWord B₀ w) i ≠ 0 :=
  (linearIndependent_framedCMatrix_of_isSkewSymmetrizer hB₀ w).ne_zero i

end CorollariesFinite

end Corollaries

/-! ### 3. Base-Case (under standard Lean axioms) Witnesses and Hypothesis-Sharpness Counterexamples
-/

section StandardAxiomsWitnesses

/-- Under standard Lean axioms, rank-$1$ base case: skew-symmetrizable $c$-vector sign coherence
holds on `Fin 1`. -/
theorem hasSkewSymmetrizableSignCoherence_fin_one_pureZFC :
    HasSkewSymmetrizableSignCoherence (Fin 1) :=
  hasSkewSymmetrizableSignCoherence_of_card_le_two (by decide)

/-- Under standard Lean axioms, non-skew-symmetric rank-$2$ base case (witnessed by Cartan type
$B_2$): there exist a
nonzero integer matrix `B₀` on `Fin 2` with `|B₀ 0 1 * B₀ 1 0| = 2` and a positive weight family
`d` such that `B₀` is not skew-symmetric, `B₀` is `d`-skew-symmetrizable, and `B₀` has a
sign-coherent tropical `Y`-seed pattern. -/
theorem hasSignCoherentYSeedPattern_typeB2_pureZFC :
    ∃ (B₀ : Matrix (Fin 2) (Fin 2) ℤ) (d : Fin 2 → ℤ),
      B₀ ≠ 0 ∧
      |B₀ 0 1 * B₀ 1 0| = 2 ∧
      (¬ B₀.IsSkewSymmetrizer fun _ ↦ 1) ∧
      B₀.IsSkewSymmetrizer d ∧
      HasSignCoherentYSeedPattern B₀ := by
  let B₀ : Matrix (Fin 2) (Fin 2) ℤ :=
    Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 2 else if i = 1 ∧ j = 0 then -1 else 0
  let d : Fin 2 → ℤ := ![1, 2]
  have hB₀ : B₀.IsSkewSymmetrizer d := by
    refine ⟨fun i ↦ by fin_cases i <;> decide, fun i j ↦ ?_⟩
    fin_cases i <;> fin_cases j <;> simp [B₀, d]
  refine ⟨B₀, d, ?_, by simp [B₀], ?_, hB₀,
    hasSignCoherentYSeedPattern_of_card_le_two (by decide) hB₀⟩
  · intro hzero
    have h01 : B₀ 0 1 = 0 := by rw [hzero]; rfl
    simp [B₀] at h01
  · intro hskew
    have h01 := hskew.mul_apply 0 1
    simp [B₀] at h01

/-- Under standard Lean axioms, wild rank-$2$ base case: there exist a nonzero integer matrix `B₀`
on `Fin 2`
satisfying the wild bound `4 ≤ |B₀ 0 1 * B₀ 1 0|` and a positive weight family `d` such that `B₀`
is `d`-skew-symmetrizable and has a sign-coherent tropical `Y`-seed pattern. -/
theorem hasSignCoherentYSeedPattern_wildRankTwo_pureZFC :
    ∃ (B₀ : Matrix (Fin 2) (Fin 2) ℤ) (d : Fin 2 → ℤ),
      B₀ ≠ 0 ∧
      4 ≤ |B₀ 0 1 * B₀ 1 0| ∧
      B₀.IsSkewSymmetrizer d ∧
      HasSignCoherentYSeedPattern B₀ := by
  let B₀ : Matrix (Fin 2) (Fin 2) ℤ :=
    Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 3 else if i = 1 ∧ j = 0 then -2 else 0
  let d : Fin 2 → ℤ := ![2, 3]
  have hB₀ : B₀.IsSkewSymmetrizer d := by
    refine ⟨fun i ↦ by fin_cases i <;> decide, fun i j ↦ ?_⟩
    fin_cases i <;> fin_cases j <;> simp [B₀, d]
  refine ⟨B₀, d, ?_, ?_, hB₀, hasSignCoherentYSeedPattern_of_card_le_two (by decide) hB₀⟩
  · intro hzero
    have h01 : B₀ 0 1 = 0 := by rw [hzero]; rfl
    simp [B₀] at h01
  · simp [B₀]

/-- Under standard Lean axioms, arbitrary-rank base case: on any finite index set `I`, the zero
exchange matrix is
skew-symmetrized by every positive weight family `d : I → ℤ` and unconditionally has a
sign-coherent tropical `Y`-seed pattern. -/
theorem hasSignCoherentYSeedPattern_zero_of_pos_pureZFC {I : Type*} [Fintype I] [DecidableEq I]
    {d : I → ℤ} (hd : ∀ i : I, 0 < d i) :
    (0 : Matrix I I ℤ).IsSkewSymmetrizer d ∧ HasSignCoherentYSeedPattern (0 : Matrix I I ℤ) :=
  ⟨⟨hd, fun _ _ ↦ by simp⟩, hasSignCoherentYSeedPattern_zero⟩

/-- Under standard Lean axioms, rank-$2$ sharpness counterexample: `nonSkewSymmetrizablePairMatrix
0 1` on `Fin 2`
has zero diagonal, admits no skew-symmetrizer, fails tropical `Y`-seed sign coherence, and fails
principal framed sign coherence at the reduced word `[0, 1]`. -/
theorem sharpness_nonSkewSymmetrizable_fin_two_pureZFC :
    (∀ i : Fin 2, nonSkewSymmetrizablePairMatrix (0 : Fin 2) 1 i i = 0) ∧
      (∀ d : Fin 2 → ℤ, ¬ (nonSkewSymmetrizablePairMatrix (0 : Fin 2) 1).IsSkewSymmetrizer d) ∧
      ¬ HasSignCoherentYSeedPattern (nonSkewSymmetrizablePairMatrix (0 : Fin 2) 1) ∧
      ¬ IsSignCoherentExtended
        (principalExtendedAtWord (nonSkewSymmetrizablePairMatrix (0 : Fin 2) 1) [0, 1]) :=
  ⟨nonSkewSymmetrizablePairMatrix_apply_self (by decide),
    not_isSkewSymmetrizer_nonSkewSymmetrizablePairMatrix (by decide),
    not_hasSignCoherentYSeedPattern_nonSkewSymmetrizablePairMatrix (by decide),
    not_isSignCoherentExtended_nonSkewSymmetrizablePairMatrix (by decide)⟩

/-- Under standard Lean axioms, arbitrary-rank sharpness counterexample: on every nontrivial
finite index type `I`,
there exist a zero-diagonal non-skew-symmetrizable integer matrix `B₀` and a reduced mutation word
`w` of length `2` at which both tropical `Y`-seed sign coherence and principal framed sign
coherence fail. -/
theorem sharpness_nonSkewSymmetrizable_nontrivial_pureZFC {I : Type*} [Fintype I] [DecidableEq I]
    [Nontrivial I] :
    ∃ (B₀ : Matrix I I ℤ) (w : List I),
      (∀ i : I, B₀ i i = 0) ∧
      (∀ d : I → ℤ, ¬ B₀.IsSkewSymmetrizer d) ∧
      IsReducedWord w ∧
      w.length = 2 ∧
      ¬ HasSignCoherentYSeedPattern B₀ ∧
      ¬ IsSignCoherentExtended (principalExtendedAtWord B₀ w) := by
  obtain ⟨u, v, huv⟩ := exists_pair_ne I
  exact ⟨nonSkewSymmetrizablePairMatrix u v, [u, v],
    nonSkewSymmetrizablePairMatrix_apply_self huv,
    not_isSkewSymmetrizer_nonSkewSymmetrizablePairMatrix huv,
    isReducedWord_pair huv, rfl,
    not_hasSignCoherentYSeedPattern_nonSkewSymmetrizablePairMatrix huv,
    not_isSignCoherentExtended_nonSkewSymmetrizablePairMatrix huv⟩

end StandardAxiomsWitnesses

end TauCeti
