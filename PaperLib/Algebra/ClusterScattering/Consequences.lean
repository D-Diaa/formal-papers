module

public import PaperLib.Algebra.ClusterScattering.SevenCompanion

import PaperLib.Algebra.ClusterScattering.ReadingSpeyer
import PaperLib.Algebra.ClusterScattering.ScatteringSignCoherence

/-!
# Extended Consequences of GHKK Sign Coherence and the Reading–Speyer Theorem

This module derives additional consequences under standard Lean axioms of the
Gross–Hacking–Keel–Kontsevich sign-coherence theorem
(`grossHackingKeelKontsevich_signCoherence`) and the Reading–Speyer
acyclic real-root theorem (`readingSpeyer_acyclicRealRoot`), combining them with Seven's
admissible-cut, companion $\varepsilon$-mutation, sign-flip uniqueness, and non-skew-symmetric
rank-$4$ obstruction theory from `SevenCompanion`:

1. **Additional Gross–Hacking–Keel–Kontsevich sign-coherence corollaries**: transpose sign
   coherence via the dual skew-symmetrizer $d'_i = \prod_{k \ne i} d_k$; explicit skew-symmetric
   (`B₀ᵀ = -B₀`) specializations for framed sign coherence, tropical–framed alignment, determinant
   `(-1) ^ w.length` and `±1`, unimodularity, `ℤ`-linear independence, `ℤ`-span, row nonvanishing,
   and sign-coherent step sequences; and strict sign flip of the pivot `c`-vector under single-step
   mutation.
2. **Reading–Speyer and Seven companion corollaries for acyclic exchange matrices**: explicit Weyl
   orbit witnesses, quasi-Cartan companion and Kac–Moody root-reflection updates, companion
   $\varepsilon$-mutation and signed companion mutation families, admissible positive companion
   cuts, chordless directed path and oriented/non-oriented chordless cycle positive-entry counts,
   Barot–Geiss–Zelevinsky / Seven sign-flip uniqueness and characterizations of admissible
   companions, transpose real-root and sign-coherence transfer, unimodularity, green/red step
   sequences, tropical `Y`-seed involutivity and cancellation, admissible-cut existence for
   mutation-acyclic matrices, and mutation-acyclicity obstruction for Seven's non-skew-symmetric
   rank-$4$ matrix `sevenNonSkewSymmMatrix`.

## Main declarations

- `TauCeti.hasSignCoherentYSeedPattern_transpose_of_isSkewSymmetrizer`,
  `TauCeti.isSignCoherentExtended_principalExtendedAtWord_transpose_of_isSkewSymmetrizer`,
  `TauCeti.isSignCoherentExtended_of_skewSymmetric`,
  `TauCeti.framedCMatrix_principalExtendedAtWord_eq_cMatrix_of_skewSymmetric`,
  `TauCeti.det_framedCMatrix_principalExtendedAtWord_of_skewSymmetric`,
  `TauCeti.det_framedCMatrix_eq_one_or_neg_one_of_skewSymmetric`,
  `TauCeti.isUnit_det_framedCMatrix_of_skewSymmetric`,
  `TauCeti.linearIndependent_framedCMatrix_of_skewSymmetric`,
  `TauCeti.span_framedCMatrix_eq_top_of_skewSymmetric`,
  `TauCeti.framedCMatrix_ne_zero_of_skewSymmetric`,
  `TauCeti.isSignCoherentStepSeq_of_skewSymmetric`,
  `TauCeti.cVectorSign_cMatrix_append_singleton_same_of_isSkewSymmetrizer`:
  extended consequences under standard Lean axioms of `grossHackingKeelKontsevich_signCoherence`.
- `TauCeti.exists_weylGroup_apply_simpleRoot_of_isAcyclicDiagram`,
  `TauCeti.isQuasiCartanCompanion_canonicalYSeedCompanion_of_isAcyclicDiagram`,
  `TauCeti.exists_rootReflection_cMatrix_append_singleton_of_isAcyclicDiagram`,
  `TauCeti.cMatrix_append_singleton_eq_sub_smul_of_ne_of_isAcyclicDiagram`,
  `TauCeti.canonicalYSeedCompanion_append_singleton_of_isAcyclicDiagram`,
  `TauCeti.isSignedCompanionMutationFamily_reachable_of_isAcyclicDiagram`,
  `TauCeti.isAdmissibleCut_companionPosCut_of_isAcyclicDiagram`,
  `TauCeti.companionPathPosCount_le_one_of_isAcyclicDiagram`,
  `TauCeti.companionCyclePosCount_eq_one_of_isAcyclicDiagram`,
  `TauCeti.even_companionCyclePosCount_of_isAcyclicDiagram`,
  `TauCeti.exists_companionTupleSignFlip_eq_of_isAcyclicDiagram`,
  `TauCeti.exists_companionSignFlipSeq_eq_of_isAcyclicDiagram`,
  `TauCeti.isAdmissibleQuasiCartanCompanion_iff_exists_companionTupleSignFlip_of_isAcyclic`,
  `TauCeti.isAdmissibleQuasiCartanCompanion_iff_exists_companionSignFlipSeq_of_isAcyclic`,
  `TauCeti.hasRealRootYSeedPattern_transpose_of_isAcyclicDiagram`,
  `TauCeti.hasSignCoherentYSeedPattern_transpose_of_isAcyclicDiagram`,
  `TauCeti.isSignCoherentExtended_transpose_of_isAcyclicDiagram`,
  `TauCeti.det_framedCMatrix_eq_one_or_neg_one_of_isAcyclicDiagram`,
  `TauCeti.isUnit_det_framedCMatrix_of_isAcyclicDiagram`,
  `TauCeti.framedCMatrix_ne_zero_of_isAcyclicDiagram`,
  `TauCeti.isGreenDirection_or_isRedDirection_of_isAcyclicDiagram`,
  `TauCeti.isSignCoherentStepSeq_of_isAcyclicDiagram`,
  `TauCeti.mutate_mutate_ySeedAtWord_of_isAcyclicDiagram`,
  `TauCeti.ySeedAtWord_append_cons_cons_of_isAcyclicDiagram`,
  `TauCeti.ySeedAtWord_append_reverse_of_isAcyclicDiagram`,
  `TauCeti.exists_isAdmissibleCut_of_mutationAcyclic`,
  `TauCeti.matrixAtWord_ne_sevenNonSkewSymmMatrix_of_isAcyclicDiagram`,
  `TauCeti.not_isAcyclicDiagram_matrixAtWord_sevenNonSkewSymmMatrix`,
  `TauCeti.not_exists_acyclic_mutation_equiv_sevenNonSkewSymmMatrix`:
  extended consequences under standard Lean axioms of `readingSpeyer_acyclicRealRoot`.
-/

@[expose] public section

open Matrix PaperLib.Algebra.ClusterScattering

namespace TauCeti

private theorem isSkewSymmetrizer_transpose_dual {I : Type*} [Fintype I] [DecidableEq I]
    {B₀ : Matrix I I ℤ} {d : I → ℤ} (hB₀ : B₀.IsSkewSymmetrizer d) :
    B₀ᵀ.IsSkewSymmetrizer (fun i ↦ ∏ k ∈ Finset.univ.erase i, d k) := by
  let d' : I → ℤ := fun i ↦ ∏ k ∈ Finset.univ.erase i, d k
  refine ⟨fun i ↦ Finset.prod_pos fun k _ ↦ hB₀.pos k, fun i j ↦ ?_⟩
  apply mul_left_cancel₀ (mul_pos (hB₀.pos i) (hB₀.pos j)).ne'
  have hi : d i * d' i = ∏ k : I, d k := Finset.mul_prod_erase Finset.univ d (Finset.mem_univ i)
  have hj : d j * d' j = ∏ k : I, d k := Finset.mul_prod_erase Finset.univ d (Finset.mem_univ j)
  have hmul : d j * B₀ j i = -(d i * B₀ i j) := hB₀.mul_apply j i
  simp only [transpose_apply]
  linear_combination (d j * B₀ j i) * hi + (∏ k : I, d k) * hmul + (d i * B₀ i j) * hj

private theorem isSkewSymmetrizer_one_of_skewSymmetric {I : Type*} {B₀ : Matrix I I ℤ}
    (hB₀ : B₀ᵀ = -B₀) : B₀.IsSkewSymmetrizer (fun _ ↦ 1) :=
  ⟨fun _ ↦ zero_lt_one, fun i j ↦ by
    have hij : B₀ j i = -B₀ i j := congr_fun (congr_fun hB₀ i) j
    omega⟩

/-! ### 1. Additional Gross–Hacking–Keel–Kontsevich Sign-Coherence Corollaries -/

section GHKKConsequencesFintype

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- The transpose `B₀ᵀ` of every skew-symmetrizable integer matrix `B₀` on a finite index set `I`
has a sign-coherent tropical `Y`-seed pattern (skew-symmetrized by the dual weights
$d'_i = \prod_{k \ne i} d_k$). -/
theorem hasSignCoherentYSeedPattern_transpose_of_isSkewSymmetrizer {B₀ : Matrix I I ℤ}
    {d : I → ℤ} (hB₀ : B₀.IsSkewSymmetrizer d) : HasSignCoherentYSeedPattern B₀ᵀ :=
  grossHackingKeelKontsevich_signCoherence (isSkewSymmetrizer_transpose_dual hB₀)

/-- For every skew-symmetric (`B₀ᵀ = -B₀`) square integer matrix `B₀` and mutation word `w`, the
principal framed `c`-matrix `framedCMatrix (principalExtendedAtWord B₀ w)` equals
`(ySeedAtWord B₀ w).cMatrix`. -/
theorem framedCMatrix_principalExtendedAtWord_eq_cMatrix_of_skewSymmetric {B₀ : Matrix I I ℤ}
    (hB₀ : B₀ᵀ = -B₀) (w : List I) :
    framedCMatrix (principalExtendedAtWord B₀ w) = (ySeedAtWord B₀ w).cMatrix :=
  framedCMatrix_principalExtendedAtWord_eq_cMatrix_of_isSkewSymmetrizer
    (isSkewSymmetrizer_one_of_skewSymmetric hB₀) w

/-- For every skew-symmetric (`B₀ᵀ = -B₀`) square integer matrix `B₀` and mutation word `w`, the
principal framed `c`-matrix `framedCMatrix (principalExtendedAtWord B₀ w)` has determinant
`(-1) ^ w.length`. -/
theorem det_framedCMatrix_principalExtendedAtWord_of_skewSymmetric {B₀ : Matrix I I ℤ}
    (hB₀ : B₀ᵀ = -B₀) (w : List I) :
    (framedCMatrix (principalExtendedAtWord B₀ w)).det = (-1 : ℤ) ^ w.length := by
  rw [framedCMatrix_principalExtendedAtWord_eq_cMatrix_of_skewSymmetric hB₀ w,
    det_cMatrix_ySeedAtWord]

/-- For every skew-symmetric (`B₀ᵀ = -B₀`) square integer matrix `B₀` and mutation word `w`, the
principal framed `c`-matrix `framedCMatrix (principalExtendedAtWord B₀ w)` has determinant `1` or
`-1`. -/
theorem det_framedCMatrix_eq_one_or_neg_one_of_skewSymmetric {B₀ : Matrix I I ℤ}
    (hB₀ : B₀ᵀ = -B₀) (w : List I) :
    (framedCMatrix (principalExtendedAtWord B₀ w)).det = 1 ∨
      (framedCMatrix (principalExtendedAtWord B₀ w)).det = -1 := by
  rw [framedCMatrix_principalExtendedAtWord_eq_cMatrix_of_skewSymmetric hB₀ w]
  exact det_cMatrix_ySeedAtWord_eq_one_or_neg_one B₀ w

/-- For every skew-symmetric (`B₀ᵀ = -B₀`) square integer matrix `B₀` and mutation word `w`, the
principal framed `c`-matrix `framedCMatrix (principalExtendedAtWord B₀ w)` is unimodular over
`ℤ`. -/
theorem isUnit_det_framedCMatrix_of_skewSymmetric {B₀ : Matrix I I ℤ}
    (hB₀ : B₀ᵀ = -B₀) (w : List I) :
    IsUnit (framedCMatrix (principalExtendedAtWord B₀ w)).det := by
  rw [framedCMatrix_principalExtendedAtWord_eq_cMatrix_of_skewSymmetric hB₀ w]
  exact isUnit_det_cMatrix_ySeedAtWord B₀ w

/-- Mutating a skew-symmetrizable matrix `B₀` at direction `k` strictly negates the tropical sign
`cVectorSign` of the `k`-th `c`-vector. -/
theorem cVectorSign_cMatrix_append_singleton_same_of_isSkewSymmetrizer {B₀ : Matrix I I ℤ}
    {d : I → ℤ} (hB₀ : B₀.IsSkewSymmetrizer d) (w : List I) (k : I) :
    cVectorSign ((ySeedAtWord B₀ (w ++ [k])).cMatrix k) =
      -cVectorSign ((ySeedAtWord B₀ w).cMatrix k) := by
  rw [ySeedAtWord_append_singleton, TropicalYSeed.mutate_cMatrix, cMatrixMutation_apply_same]
  exact cVectorSign_neg_of_isSignCoherentVec (ySeedAtWord_cMatrix_ne_zero B₀ w k)
    (isSignCoherentVec_cMatrix_of_isSkewSymmetrizer hB₀ w k)

end GHKKConsequencesFintype

section GHKKConsequencesFinite

variable {I : Type*} [Finite I] [DecidableEq I]

/-- For every skew-symmetrizable `B₀ : Matrix I I ℤ` and mutation word `w`, the principal extended
matrix `principalExtendedAtWord B₀ᵀ w` of the transpose is sign-coherent. -/
theorem isSignCoherentExtended_principalExtendedAtWord_transpose_of_isSkewSymmetrizer
    {B₀ : Matrix I I ℤ} {d : I → ℤ} (hB₀ : B₀.IsSkewSymmetrizer d) (w : List I) :
    IsSignCoherentExtended (principalExtendedAtWord B₀ᵀ w) := by
  let _ : Fintype I := Fintype.ofFinite I
  exact (hasSignCoherentYSeedPattern_iff_forall_isSignCoherentExtended B₀ᵀ).mp
    (hasSignCoherentYSeedPattern_transpose_of_isSkewSymmetrizer hB₀) w

/-- For every skew-symmetric (`B₀ᵀ = -B₀`) square integer matrix `B₀` and mutation word `w`, the
principal extended matrix `principalExtendedAtWord B₀ w` is sign-coherent. -/
theorem isSignCoherentExtended_of_skewSymmetric {B₀ : Matrix I I ℤ}
    (hB₀ : B₀ᵀ = -B₀) (w : List I) :
    IsSignCoherentExtended (principalExtendedAtWord B₀ w) :=
  isSignCoherentExtended_principalExtendedAtWord_of_isSkewSymmetrizer
    (isSkewSymmetrizer_one_of_skewSymmetric hB₀) w

/-- For every skew-symmetric (`B₀ᵀ = -B₀`) square integer matrix `B₀` and mutation word `w`, the
rows of `framedCMatrix (principalExtendedAtWord B₀ w)` are `ℤ`-linearly independent. -/
theorem linearIndependent_framedCMatrix_of_skewSymmetric {B₀ : Matrix I I ℤ}
    (hB₀ : B₀ᵀ = -B₀) (w : List I) :
    LinearIndependent ℤ (fun i : I ↦ framedCMatrix (principalExtendedAtWord B₀ w) i) :=
  linearIndependent_framedCMatrix_of_isSkewSymmetrizer
    (isSkewSymmetrizer_one_of_skewSymmetric hB₀) w

/-- For every skew-symmetric (`B₀ᵀ = -B₀`) square integer matrix `B₀` and mutation word `w`, the
rows of `framedCMatrix (principalExtendedAtWord B₀ w)` span `I → ℤ` over `ℤ`. -/
theorem span_framedCMatrix_eq_top_of_skewSymmetric {B₀ : Matrix I I ℤ}
    (hB₀ : B₀ᵀ = -B₀) (w : List I) :
    Submodule.span ℤ
      (Set.range fun i : I ↦ framedCMatrix (principalExtendedAtWord B₀ w) i) = ⊤ :=
  span_framedCMatrix_eq_top_of_isSkewSymmetrizer
    (isSkewSymmetrizer_one_of_skewSymmetric hB₀) w

/-- For every skew-symmetric (`B₀ᵀ = -B₀`) square integer matrix `B₀`, mutation word `w`, and
index `i`, row `i` of `framedCMatrix (principalExtendedAtWord B₀ w)` is nonzero. -/
theorem framedCMatrix_ne_zero_of_skewSymmetric {B₀ : Matrix I I ℤ}
    (hB₀ : B₀ᵀ = -B₀) (w : List I) (i : I) :
    framedCMatrix (principalExtendedAtWord B₀ w) i ≠ 0 :=
  (linearIndependent_framedCMatrix_of_skewSymmetric hB₀ w).ne_zero i

/-- Every mutation word `w : List I` is a sign-coherent step sequence from any skew-symmetric
(`B₀ᵀ = -B₀`) square integer matrix `B₀`. -/
theorem isSignCoherentStepSeq_of_skewSymmetric {B₀ : Matrix I I ℤ}
    (hB₀ : B₀ᵀ = -B₀) (w : List I) : IsSignCoherentStepSeq B₀ w :=
  isSignCoherentStepSeq_of_forall_isSignCoherentExtended
    (isSignCoherentExtended_of_skewSymmetric hB₀) w

end GHKKConsequencesFinite

/-! ### 2. Reading–Speyer and Seven Companion Corollaries for Acyclic Exchange Matrices -/

section ReadingSpeyerConsequencesFintype

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Every `i`-th `c`-vector `(ySeedAtWord B₀ w).cMatrix i` of an acyclic `d`-skew-symmetrizable
matrix `B₀` is the image of the `i`-th simple root `Pi.single i 1` under an element of
`cartanWeylGroup (cartanCounterpart B₀)`. -/
theorem exists_weylGroup_apply_simpleRoot_of_isAcyclicDiagram {B₀ : Matrix I I ℤ} {d : I → ℤ}
    (hB₀ : B₀.IsSkewSymmetrizer d) (hacyc : IsAcyclicDiagram B₀) (w : List I) (i : I) :
    ∃ g ∈ cartanWeylGroup (cartanCounterpart B₀) (cartanCounterpart_apply_self B₀),
      g (Pi.single i 1) = (ySeedAtWord B₀ w).cMatrix i :=
  (isCartanRealRootOf_iff _ _ i _).mp
    (isCartanRealRootOf_cMatrix_of_isAcyclicDiagram hB₀ hacyc w i)

/-- For every acyclic `d`-skew-symmetrizable matrix `B₀` and every mutation word `w`,
`canonicalYSeedCompanion B₀ w` is a quasi-Cartan companion of `(matrixAtWord B₀ w, d)`. -/
theorem isQuasiCartanCompanion_canonicalYSeedCompanion_of_isAcyclicDiagram {B₀ : Matrix I I ℤ}
    {d : I → ℤ} (hB₀ : B₀.IsSkewSymmetrizer d) (hacyc : IsAcyclicDiagram B₀) (w : List I) :
    IsQuasiCartanCompanion (matrixAtWord B₀ w) (canonicalYSeedCompanion B₀ w) d :=
  (hasRealRootYSeedPattern_of_isAcyclicDiagram hB₀ hacyc w).isQuasiCartanCompanion

/-- Explicit Kac–Moody root-reflection update of `c`-vectors along `w ++ [k]` for an acyclic
`d`-skew-symmetrizable exchange matrix `B₀`. -/
theorem exists_rootReflection_cMatrix_append_singleton_of_isAcyclicDiagram {B₀ : Matrix I I ℤ}
    {d : I → ℤ} (hB₀ : B₀.IsSkewSymmetrizer d) (hacyc : IsAcyclicDiagram B₀) (w : List I)
    (k : I) :
    ∃ r ∈ cartanWeylGroup (cartanCounterpart B₀) (cartanCounterpart_apply_self B₀),
      (∀ β : I → ℤ, ∀ m : ℤ,
        cartanBilinForm (cartanCounterpart B₀) d ((ySeedAtWord B₀ w).cMatrix k) β = d k * m →
          r β = β - m • (ySeedAtWord B₀ w).cMatrix k) ∧
      (ySeedAtWord B₀ (w ++ [k])).cMatrix k = r ((ySeedAtWord B₀ w).cMatrix k) ∧
      ∀ i : I, i ≠ k →
        (ySeedAtWord B₀ (w ++ [k])).cMatrix i =
          if 0 < cVectorSign ((ySeedAtWord B₀ w).cMatrix k) * matrixAtWord B₀ w k i then
            r ((ySeedAtWord B₀ w).cMatrix i)
          else (ySeedAtWord B₀ w).cMatrix i :=
  exists_rootReflection_cMatrix_append_singleton_of_isRealRootYSeedAt
    (hasRealRootYSeedPattern_of_isAcyclicDiagram hB₀ hacyc w) k

/-- For an acyclic `d`-skew-symmetrizable matrix `B₀`, whenever mutating at `k` changes the `i`-th
`c`-vector, the updated `c`-vector equals `(ySeedAtWord B₀ w).cMatrix i -
canonicalYSeedCompanion B₀ w k i • (ySeedAtWord B₀ w).cMatrix k`. -/
theorem cMatrix_append_singleton_eq_sub_smul_of_ne_of_isAcyclicDiagram {B₀ : Matrix I I ℤ}
    {d : I → ℤ} (hB₀ : B₀.IsSkewSymmetrizer d) (hacyc : IsAcyclicDiagram B₀) (w : List I)
    {k i : I} (hne : (ySeedAtWord B₀ (w ++ [k])).cMatrix i ≠ (ySeedAtWord B₀ w).cMatrix i) :
    (ySeedAtWord B₀ (w ++ [k])).cMatrix i =
      (ySeedAtWord B₀ w).cMatrix i -
        canonicalYSeedCompanion B₀ w k i • (ySeedAtWord B₀ w).cMatrix k :=
  cMatrix_append_singleton_eq_sub_smul_of_ne_of_isRealRootYSeedAt
    (hasRealRootYSeedPattern_of_isAcyclicDiagram hB₀ hacyc w) hne

/-- For an acyclic `d`-skew-symmetrizable matrix `B₀`, the canonical companion
`canonicalYSeedCompanion B₀` evolves along every mutation step by Seven's companion
$\varepsilon$-mutation with sign `cVectorSign ((ySeedAtWord B₀ w).cMatrix k)`. -/
theorem canonicalYSeedCompanion_append_singleton_of_isAcyclicDiagram {B₀ : Matrix I I ℤ}
    {d : I → ℤ} (hB₀ : B₀.IsSkewSymmetrizer d) (hacyc : IsAcyclicDiagram B₀) (w : List I)
    (k : I) :
    canonicalYSeedCompanion B₀ (w ++ [k]) =
      companionMutation (matrixAtWord B₀ w) (canonicalYSeedCompanion B₀ w) k
        (cVectorSign ((ySeedAtWord B₀ w).cMatrix k)) :=
  canonicalYSeedCompanion_append_singleton_of_isRealRootYSeedAt
    (hasRealRootYSeedPattern_of_isAcyclicDiagram hB₀ hacyc w) k

/-- For an acyclic `d`-skew-symmetrizable matrix `B₀`, the reachable `(matrixAtWord B₀ w,
canonicalYSeedCompanion B₀ w)` pairs form a signed companion mutation family. -/
theorem isSignedCompanionMutationFamily_reachable_of_isAcyclicDiagram {B₀ : Matrix I I ℤ}
    {d : I → ℤ} (hB₀ : B₀.IsSkewSymmetrizer d) (hacyc : IsAcyclicDiagram B₀) :
    IsSignedCompanionMutationFamily d (IsReachableYSeedCompanionPair B₀) :=
  HasRealRootYSeedPattern.isSignedCompanionMutationFamily
    (hasRealRootYSeedPattern_of_isAcyclicDiagram hB₀ hacyc)

/-- For an acyclic `d`-skew-symmetrizable matrix `B₀` and every word `w`, the positive companion
edge set `companionPosCut (matrixAtWord B₀ w) (canonicalYSeedCompanion B₀ w)` is an admissible cut
of `matrixAtWord B₀ w`. -/
theorem isAdmissibleCut_companionPosCut_of_isAcyclicDiagram {B₀ : Matrix I I ℤ} {d : I → ℤ}
    (hB₀ : B₀.IsSkewSymmetrizer d) (hacyc : IsAcyclicDiagram B₀) (w : List I) :
    IsAdmissibleCut (matrixAtWord B₀ w)
      (companionPosCut (matrixAtWord B₀ w) (canonicalYSeedCompanion B₀ w)) :=
  (hasRealRootYSeedPattern_of_isAcyclicDiagram hB₀ hacyc).isAdmissibleCut_companionPosCut w

/-- For an acyclic `d`-skew-symmetrizable matrix `B₀` and every word `w`,
`canonicalYSeedCompanion B₀ w` has at most one positive entry along every chordless directed path
of `matrixAtWord B₀ w`. -/
theorem companionPathPosCount_le_one_of_isAcyclicDiagram {B₀ : Matrix I I ℤ} {d : I → ℤ}
    (hB₀ : B₀.IsSkewSymmetrizer d) (hacyc : IsAcyclicDiagram B₀) (w : List I) {p : List I}
    (hp : IsChordlessDirectedPath (matrixAtWord B₀ w) p) :
    companionPathPosCount (canonicalYSeedCompanion B₀ w) p ≤ 1 :=
  (hasRealRootYSeedPattern_of_isAcyclicDiagram hB₀ hacyc).companionPathPosCount_le_one w hp

/-- For an acyclic `d`-skew-symmetrizable matrix `B₀` and every word `w`,
`canonicalYSeedCompanion B₀ w` has exactly one positive entry along every oriented chordless cycle
of `matrixAtWord B₀ w`. -/
theorem companionCyclePosCount_eq_one_of_isAcyclicDiagram {B₀ : Matrix I I ℤ} {d : I → ℤ}
    (hB₀ : B₀.IsSkewSymmetrizer d) (hacyc : IsAcyclicDiagram B₀) (w : List I) {c : List I}
    (hc : IsOrientedChordlessCycle (matrixAtWord B₀ w) c) :
    companionCyclePosCount (canonicalYSeedCompanion B₀ w) c = 1 :=
  (hasRealRootYSeedPattern_of_isAcyclicDiagram hB₀ hacyc).companionCyclePosCount_eq_one w hc

/-- For an acyclic `d`-skew-symmetrizable matrix `B₀` and every word `w`,
`canonicalYSeedCompanion B₀ w` has an even number of positive entries along every non-oriented
chordless cycle of `matrixAtWord B₀ w`. -/
theorem even_companionCyclePosCount_of_isAcyclicDiagram {B₀ : Matrix I I ℤ} {d : I → ℤ}
    (hB₀ : B₀.IsSkewSymmetrizer d) (hacyc : IsAcyclicDiagram B₀) (w : List I) {c : List I}
    (hc : IsNonOrientedChordlessCycle (matrixAtWord B₀ w) c) :
    Even (companionCyclePosCount (canonicalYSeedCompanion B₀ w) c) :=
  (hasRealRootYSeedPattern_of_isAcyclicDiagram hB₀ hacyc).even_companionCyclePosCount w hc

/-- For an acyclic `d`-skew-symmetrizable matrix `B₀` and every word `w`, every admissible
quasi-Cartan companion `A'` of `(matrixAtWord B₀ w, d)` differs from `canonicalYSeedCompanion B₀ w`
by a simultaneous row-and-column sign flip $D_\sigma A D_\sigma$. -/
theorem exists_companionTupleSignFlip_eq_of_isAcyclicDiagram {B₀ : Matrix I I ℤ} {d : I → ℤ}
    (hB₀ : B₀.IsSkewSymmetrizer d) (hacyc : IsAcyclicDiagram B₀) (w : List I)
    {A' : Matrix I I ℤ} (hA' : IsAdmissibleQuasiCartanCompanion (matrixAtWord B₀ w) A' d) :
    ∃ σ : I → ℤ, (∀ i : I, σ i = 1 ∨ σ i = -1) ∧
      companionTupleSignFlip σ (canonicalYSeedCompanion B₀ w) = A' :=
  (hasRealRootYSeedPattern_of_isAcyclicDiagram hB₀ hacyc).exists_companionTupleSignFlip_eq w hA'

/-- For an acyclic `d`-skew-symmetrizable matrix `B₀` and every word `w`, every admissible
quasi-Cartan companion `A'` of `(matrixAtWord B₀ w, d)` is obtained from
`canonicalYSeedCompanion B₀ w` by a duplicate-free finite sequence of vertex sign flips. -/
theorem exists_companionSignFlipSeq_eq_of_isAcyclicDiagram {B₀ : Matrix I I ℤ} {d : I → ℤ}
    (hB₀ : B₀.IsSkewSymmetrizer d) (hacyc : IsAcyclicDiagram B₀) (w : List I)
    {A' : Matrix I I ℤ} (hA' : IsAdmissibleQuasiCartanCompanion (matrixAtWord B₀ w) A' d) :
    ∃ ks : List I, ks.Nodup ∧ companionSignFlipSeq (canonicalYSeedCompanion B₀ w) ks = A' :=
  (hasRealRootYSeedPattern_of_isAcyclicDiagram hB₀ hacyc).exists_companionSignFlipSeq_eq w hA'

/-- For an acyclic `d`-skew-symmetrizable matrix `B₀` and every word `w`, a matrix `A'` is an
admissible quasi-Cartan companion of `(matrixAtWord B₀ w, d)` if and only if it equals
`companionTupleSignFlip σ (canonicalYSeedCompanion B₀ w)` for some sign tuple `σ : I → {1, -1}`. -/
theorem isAdmissibleQuasiCartanCompanion_iff_exists_companionTupleSignFlip_of_isAcyclic
    {B₀ : Matrix I I ℤ} {d : I → ℤ} (hB₀ : B₀.IsSkewSymmetrizer d)
    (hacyc : IsAcyclicDiagram B₀) (w : List I) (A' : Matrix I I ℤ) :
    IsAdmissibleQuasiCartanCompanion (matrixAtWord B₀ w) A' d ↔
      ∃ σ : I → ℤ, (∀ i : I, σ i = 1 ∨ σ i = -1) ∧
        companionTupleSignFlip σ (canonicalYSeedCompanion B₀ w) = A' :=
  isAdmissibleQuasiCartanCompanion_iff_exists_companionTupleSignFlip
    (isAdmissibleQuasiCartanCompanion_canonicalYSeedCompanion_of_isAcyclic hB₀ hacyc w)

/-- For an acyclic `d`-skew-symmetrizable matrix `B₀` and every word `w`, a matrix `A'` is an
admissible quasi-Cartan companion of `(matrixAtWord B₀ w, d)` if and only if it is obtained from
`canonicalYSeedCompanion B₀ w` by a finite sequence of vertex sign flips. -/
theorem isAdmissibleQuasiCartanCompanion_iff_exists_companionSignFlipSeq_of_isAcyclic
    {B₀ : Matrix I I ℤ} {d : I → ℤ} (hB₀ : B₀.IsSkewSymmetrizer d)
    (hacyc : IsAcyclicDiagram B₀) (w : List I) (A' : Matrix I I ℤ) :
    IsAdmissibleQuasiCartanCompanion (matrixAtWord B₀ w) A' d ↔
      ∃ ks : List I, companionSignFlipSeq (canonicalYSeedCompanion B₀ w) ks = A' :=
  isAdmissibleQuasiCartanCompanion_iff_exists_companionSignFlipSeq
    (isAdmissibleQuasiCartanCompanion_canonicalYSeedCompanion_of_isAcyclic hB₀ hacyc w)

/-- The transpose `B₀ᵀ` of an acyclic `d`-skew-symmetrizable matrix `B₀` has a real-root `Y`-seed
pattern with respect to the dual skew-symmetrizer $d'_i = \prod_{k \ne i} d_k$. -/
theorem hasRealRootYSeedPattern_transpose_of_isAcyclicDiagram {B₀ : Matrix I I ℤ} {d : I → ℤ}
    (hB₀ : B₀.IsSkewSymmetrizer d) (hacyc : IsAcyclicDiagram B₀) :
    HasRealRootYSeedPattern B₀ᵀ (fun i ↦ ∏ k ∈ Finset.univ.erase i, d k) :=
  hasRealRootYSeedPattern_of_isAcyclicDiagram (isSkewSymmetrizer_transpose_dual hB₀)
    ((isAcyclicDiagram_transpose B₀).mpr hacyc)

/-- The transpose `B₀ᵀ` of an acyclic `d`-skew-symmetrizable matrix `B₀` has a sign-coherent
tropical `Y`-seed pattern (deduced directly from Reading–Speyer real-rootness). -/
theorem hasSignCoherentYSeedPattern_transpose_of_isAcyclicDiagram {B₀ : Matrix I I ℤ} {d : I → ℤ}
    (hB₀ : B₀.IsSkewSymmetrizer d) (hacyc : IsAcyclicDiagram B₀) :
    HasSignCoherentYSeedPattern B₀ᵀ :=
  (hasRealRootYSeedPattern_transpose_of_isAcyclicDiagram hB₀ hacyc).hasSignCoherentYSeedPattern

/-- For every acyclic `d`-skew-symmetrizable matrix `B₀` and every word `w`, the principal framed
`c`-matrix `framedCMatrix (principalExtendedAtWord B₀ w)` has determinant `1` or `-1`. -/
theorem det_framedCMatrix_eq_one_or_neg_one_of_isAcyclicDiagram {B₀ : Matrix I I ℤ} {d : I → ℤ}
    (hB₀ : B₀.IsSkewSymmetrizer d) (hacyc : IsAcyclicDiagram B₀) (w : List I) :
    (framedCMatrix (principalExtendedAtWord B₀ w)).det = 1 ∨
      (framedCMatrix (principalExtendedAtWord B₀ w)).det = -1 := by
  rw [framedCMatrix_principalExtendedAtWord_eq_cMatrix_of_isAcyclicDiagram hB₀ hacyc w]
  exact det_cMatrix_ySeedAtWord_eq_one_or_neg_one B₀ w

/-- For every acyclic `d`-skew-symmetrizable matrix `B₀` and every word `w`, the principal framed
`c`-matrix `framedCMatrix (principalExtendedAtWord B₀ w)` is unimodular over `ℤ`. -/
theorem isUnit_det_framedCMatrix_of_isAcyclicDiagram {B₀ : Matrix I I ℤ} {d : I → ℤ}
    (hB₀ : B₀.IsSkewSymmetrizer d) (hacyc : IsAcyclicDiagram B₀) (w : List I) :
    IsUnit (framedCMatrix (principalExtendedAtWord B₀ w)).det := by
  rw [framedCMatrix_principalExtendedAtWord_eq_cMatrix_of_isAcyclicDiagram hB₀ hacyc w]
  exact isUnit_det_cMatrix_ySeedAtWord B₀ w

/-- Mutating `ySeedAtWord B₀ w` twice in direction `k` recovers `ySeedAtWord B₀ w` for every
acyclic `d`-skew-symmetrizable matrix `B₀` (deduced directly from Reading–Speyer). -/
theorem mutate_mutate_ySeedAtWord_of_isAcyclicDiagram {B₀ : Matrix I I ℤ} {d : I → ℤ}
    (hB₀ : B₀.IsSkewSymmetrizer d) (hacyc : IsAcyclicDiagram B₀) (w : List I) (k : I) :
    ((ySeedAtWord B₀ w).mutate k).mutate k = ySeedAtWord B₀ w :=
  mutate_mutate_of_isSignCoherentVec (ySeedAtWord B₀ w) (ySeedAtWord_cMatrix_ne_zero B₀ w k)
    (TropicalYSeed.isSignCoherent_iff.mp
      (hasRealRootYSeedPattern_of_isAcyclicDiagram hB₀ hacyc w).isSignCoherent k)

/-- Adjacent equal mutation directions `k :: k` cancel in `ySeedAtWord B₀` for every acyclic
`d`-skew-symmetrizable matrix `B₀` (deduced directly from Reading–Speyer). -/
theorem ySeedAtWord_append_cons_cons_of_isAcyclicDiagram {B₀ : Matrix I I ℤ} {d : I → ℤ}
    (hB₀ : B₀.IsSkewSymmetrizer d) (hacyc : IsAcyclicDiagram B₀) (u : List I) (k : I)
    (v : List I) :
    ySeedAtWord B₀ (u ++ k :: k :: v) = ySeedAtWord B₀ (u ++ v) :=
  ySeedAtWord_append_cons_cons_of_isSignCoherentVec
    (TropicalYSeed.isSignCoherent_iff.mp
      (hasRealRootYSeedPattern_of_isAcyclicDiagram hB₀ hacyc u).isSignCoherent k) v

/-- Evaluating `ySeedAtWord B₀` along `w ++ w.reverse` recovers `initialYSeed B₀` for every acyclic
`d`-skew-symmetrizable matrix `B₀` (deduced directly from Reading–Speyer). -/
theorem ySeedAtWord_append_reverse_of_isAcyclicDiagram {B₀ : Matrix I I ℤ} {d : I → ℤ}
    (hB₀ : B₀.IsSkewSymmetrizer d) (hacyc : IsAcyclicDiagram B₀) (w : List I) :
    ySeedAtWord B₀ (w ++ w.reverse) = initialYSeed B₀ := by
  induction w using List.reverseRecOn with
  | nil => rfl
  | append_singleton u k ih =>
    have hsplit : (u ++ [k]) ++ (u ++ [k]).reverse = u ++ k :: k :: u.reverse := by
      simp [List.append_assoc]
    rw [hsplit, ySeedAtWord_append_cons_cons_of_isAcyclicDiagram hB₀ hacyc u k u.reverse, ih]

end ReadingSpeyerConsequencesFintype

section ReadingSpeyerConsequencesFinite

variable {I : Type*} [Finite I] [DecidableEq I]

/-- Every principal extended matrix reached from the transpose `B₀ᵀ` of an acyclic
`d`-skew-symmetrizable matrix `B₀` along any mutation word `w` is sign-coherent. -/
theorem isSignCoherentExtended_transpose_of_isAcyclicDiagram {B₀ : Matrix I I ℤ} {d : I → ℤ}
    (hB₀ : B₀.IsSkewSymmetrizer d) (hacyc : IsAcyclicDiagram B₀) (w : List I) :
    IsSignCoherentExtended (principalExtendedAtWord B₀ᵀ w) := by
  let _ : Fintype I := Fintype.ofFinite I
  exact (hasSignCoherentYSeedPattern_iff_forall_isSignCoherentExtended B₀ᵀ).mp
    (hasSignCoherentYSeedPattern_transpose_of_isAcyclicDiagram hB₀ hacyc) w

/-- For every acyclic `d`-skew-symmetrizable matrix `B₀`, mutation word `w`, and index `i`, row `i`
of `framedCMatrix (principalExtendedAtWord B₀ w)` is nonzero. -/
theorem framedCMatrix_ne_zero_of_isAcyclicDiagram {B₀ : Matrix I I ℤ} {d : I → ℤ}
    (hB₀ : B₀.IsSkewSymmetrizer d) (hacyc : IsAcyclicDiagram B₀) (w : List I) (i : I) :
    framedCMatrix (principalExtendedAtWord B₀ w) i ≠ 0 :=
  (linearIndependent_framedCMatrix_of_isAcyclicDiagram hB₀ hacyc w).ne_zero i

/-- For every acyclic `d`-skew-symmetrizable matrix `B₀`, mutation word `w`, and direction `k`,
direction `k` in `principalExtendedAtWord B₀ w` is either green or red. -/
theorem isGreenDirection_or_isRedDirection_of_isAcyclicDiagram {B₀ : Matrix I I ℤ} {d : I → ℤ}
    (hB₀ : B₀.IsSkewSymmetrizer d) (hacyc : IsAcyclicDiagram B₀) (w : List I) (k : I) :
    IsGreenDirection (principalExtendedAtWord B₀ w) k ∨
      IsRedDirection (principalExtendedAtWord B₀ w) k :=
  isGreenDirection_or_isRedDirection_iff.mpr
    (isSignCoherentExtended_iff.mp (isSignCoherentExtended_of_isAcyclicDiagram hB₀ hacyc w) k)

/-- Every mutation word `w : List I` is a sign-coherent step sequence from any acyclic
`d`-skew-symmetrizable matrix `B₀`. -/
theorem isSignCoherentStepSeq_of_isAcyclicDiagram {B₀ : Matrix I I ℤ} {d : I → ℤ}
    (hB₀ : B₀.IsSkewSymmetrizer d) (hacyc : IsAcyclicDiagram B₀) (w : List I) :
    IsSignCoherentStepSeq B₀ w :=
  isSignCoherentStepSeq_iff.mpr fun u k _ _ ↦
    isGreenDirection_or_isRedDirection_of_isAcyclicDiagram hB₀ hacyc u k

/-- Every mutation-acyclic `d`-skew-symmetrizable matrix `B` admits an admissible cut
$C \subseteq \mathrm{Sym}^2(I)$. -/
theorem exists_isAdmissibleCut_of_mutationAcyclic {B : Matrix I I ℤ} {d : I → ℤ}
    (hB : B.IsSkewSymmetrizer d)
    (hmut : ∃ w : List I, IsAcyclicDiagram (matrixAtWord B w)) :
    ∃ C : Set (Sym2 I), IsAdmissibleCut B C := by
  let _ : Fintype I := Fintype.ofFinite I
  obtain ⟨w, hacyc⟩ := hmut
  have hcut :=
    isAdmissibleCut_companionPosCut_of_isAcyclicDiagram (hB.matrixAtWord w) hacyc w.reverse
  rw [matrixAtWord_reverse_matrixAtWord B w] at hcut
  exact ⟨_, hcut⟩

end ReadingSpeyerConsequencesFinite

section SevenNonSkewSymmObstructionCorollaries

/-- No acyclic `d`-skew-symmetrizable matrix `B₀` on `Fin 4` can reach Seven's non-skew-symmetric
rank-$4$ matrix `sevenNonSkewSymmMatrix` along any mutation word `v : List (Fin 4)`. -/
theorem matrixAtWord_ne_sevenNonSkewSymmMatrix_of_isAcyclicDiagram
    {B₀ : Matrix (Fin 4) (Fin 4) ℤ} {d : Fin 4 → ℤ} (hB₀ : B₀.IsSkewSymmetrizer d)
    (hacyc : IsAcyclicDiagram B₀) (v : List (Fin 4)) :
    matrixAtWord B₀ v ≠ sevenNonSkewSymmMatrix := by
  intro heq
  have hadm :=
    isAdmissibleQuasiCartanCompanion_canonicalYSeedCompanion_of_isAcyclic hB₀ hacyc v
  rw [heq] at hadm
  exact not_isAdmissibleQuasiCartanCompanion_sevenNonSkewSymmMatrix _ d hadm

/-- Every matrix in the mutation class of Seven's non-skew-symmetric rank-$4$ obstruction matrix
`sevenNonSkewSymmMatrix` is non-acyclic. -/
theorem not_isAcyclicDiagram_matrixAtWord_sevenNonSkewSymmMatrix (w : List (Fin 4)) :
    ¬ IsAcyclicDiagram (matrixAtWord sevenNonSkewSymmMatrix w) := fun hacyc ↦
  matrixAtWord_ne_sevenNonSkewSymmMatrix_of_isAcyclicDiagram
    (isSkewSymmetrizer_sevenNonSkewSymmMatrix.matrixAtWord w) hacyc w.reverse
    (matrixAtWord_reverse_matrixAtWord sevenNonSkewSymmMatrix w)

/-- Seven's non-skew-symmetric rank-$4$ obstruction matrix `sevenNonSkewSymmMatrix` is not
mutation-equivalent to any acyclic integer matrix. -/
theorem not_exists_acyclic_mutation_equiv_sevenNonSkewSymmMatrix :
    ¬ ∃ w : List (Fin 4), IsAcyclicDiagram (matrixAtWord sevenNonSkewSymmMatrix w) :=
  fun ⟨w, hacyc⟩ ↦ not_isAcyclicDiagram_matrixAtWord_sevenNonSkewSymmMatrix w hacyc

end SevenNonSkewSymmObstructionCorollaries

end TauCeti
