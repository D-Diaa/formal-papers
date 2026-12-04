module

public import PaperLib.Combinatorics.KeyPolynomial.Basic
public import PaperLib.Combinatorics.KeyPolynomial.CompositionPattern
public import PaperLib.Combinatorics.KeyPolynomial.Demazure
public import PaperLib.Combinatorics.KeyPolynomial.DiagramOfTableau
public import PaperLib.Combinatorics.KeyPolynomial.GreedyMatching
public import PaperLib.Combinatorics.KeyPolynomial.GreedyPerturbation
public import PaperLib.Combinatorics.KeyPolynomial.Kohnert
public import PaperLib.Combinatorics.KeyPolynomial.KohnertCrystal
public import PaperLib.Combinatorics.KeyPolynomial.KohnertMatching
public import PaperLib.Combinatorics.KeyPolynomial.KohnertPlacement
public import PaperLib.Combinatorics.KeyPolynomial.KohnertTheorem
public import PaperLib.Combinatorics.KeyPolynomial.KohnertThread
public import PaperLib.Combinatorics.KeyPolynomial.QuasiKeyBijection
public import PaperLib.Combinatorics.KeyPolynomial.QuasiKeyExpansion
public import PaperLib.Combinatorics.KeyPolynomial.QuasiKeyTableau
public import PaperLib.Combinatorics.KeyPolynomial.ThreadStep
public import PaperLib.Combinatorics.KeyPolynomial.ThreadStepSwap

/-!
# Key Polynomials, Kohnert Diagrams, and Assaf–Searles Quasi-Key Tableaux

Curated Layer 3 umbrella for `PaperLib.Combinatorics.KeyPolynomial`, developing the complete
algebraic and combinatorial theory of type-`A` key polynomials (Demazure characters) over arbitrary
commutative rings across five pillars:

1. **Weak compositions, dominance order, and left-swaps** (`KeyPolynomial.Basic`):
   weak-composition monomials `KeyPolynomial.compMonomial`, uniform shifts
   `KeyPolynomial.compShiftRight`, adjacent swaps `KeyPolynomial.adjSwap`, composition inversion
   counts `KeyPolynomial.compInvCount`, dominance order `KeyPolynomial.CompDominates`, left-swaps
   `KeyPolynomial.lswap`, flattening `KeyPolynomial.flat`, and quasi-left-swaps
   `KeyPolynomial.qlswap`.
2. **Isobaric Demazure operators and key polynomials** (`KeyPolynomial.Demazure`):
   isobaric Demazure operators `KeyPolynomial.isobaricDemazure` built directly on
   `MvPolynomial.adjDividedDiff`, idempotence, distant commutation, the `0`-Hecke braid relation,
   monomial action formulas, well-defined key polynomials `KeyPolynomial.keyPolynomial`, Demazure
   recursion, base-change functoriality, and shift invariance of multiplicity-freeness.
3. **Kohnert diagrams and Kohnert's theorem** (`KeyPolynomial.Kohnert`,
   `KeyPolynomial.KohnertPlacement`, `KeyPolynomial.KohnertMatching`,
   `KeyPolynomial.KohnertCrystal`, `KeyPolynomial.KohnertTheorem`): skyline diagrams, Kohnert
   moves and reachability, Kohnert placements, adjacent-row balanced-parenthesis crystal operators,
   Demazure string decomposition, and Kohnert's theorem
   `KeyPolynomial.keyPolynomial_eq_kohnertPolynomial` /
   `KeyPolynomial.keyPolynomial_eq_sum_kohnertDiagrams`.
4. **Assaf–Searles quasi-key tableaux and quasi-key polynomials**
   (`KeyPolynomial.QuasiKeyTableau`): skyline fillings, axioms `(QK1)–(QK4)`
   (`KeyPolynomial.IsQuasiKeyTableau`), super fillings, dominance and southwest-rectangle rigidity,
   and quasi-key polynomials `KeyPolynomial.quasiKeyPolynomial`.
5. **Assaf–Searles combinatorial bijection and quasi-key expansion**
   (`KeyPolynomial.QuasiKeyBijection`, `KeyPolynomial.GreedyMatching`,
   `KeyPolynomial.GreedyPerturbation`, `KeyPolynomial.ThreadStep`, `KeyPolynomial.ThreadStepSwap`,
   `KeyPolynomial.DiagramOfTableau`, `KeyPolynomial.KohnertThread`,
   `KeyPolynomial.QuasiKeyExpansion`): right-to-left greedy thread extraction, the weight-preserving
   bijection `KeyPolynomial.kohnertDiagramsEquivQuasiKeyTableaux`, and the Assaf–Searles expansion
   `KeyPolynomial.keyPolynomial_eq_sum_qlswap_quasiKeyPolynomial`.
6. **Composition pattern avoidance and extremal `(0, 2)` witnesses**
   (`KeyPolynomial.CompositionPattern`): Hodges–Yong and Fan–Guo composition pattern containment
   `KeyPolynomial.ContainsCompPattern` and avoidance `KeyPolynomial.AvoidsCompPattern`, canonical
   patterns `KeyPolynomial.compPat02` and the five Hodges–Yong multiplicity-free patterns, and
   extremal `(0, 2)` selectors `KeyPolynomial.extremalCompPat02First` /
   `KeyPolynomial.extremalCompPat02Second`.

## Main declarations

- `KeyPolynomial.compMonomial`, `KeyPolynomial.compShiftRight`, `KeyPolynomial.CompDominates`,
  `KeyPolynomial.IsLeftSwap`, `KeyPolynomial.lswap`, `KeyPolynomial.flat`, `KeyPolynomial.qlswap`
  (`KeyPolynomial.Basic`).
- `KeyPolynomial.isobaricDemazure`, `KeyPolynomial.isobaricDemazure_sq`,
  `KeyPolynomial.isobaricDemazure_comm`, `KeyPolynomial.isobaricDemazure_braid`,
  `KeyPolynomial.keyPolynomial`, `KeyPolynomial.keyPolynomial_of_antitone`,
  `KeyPolynomial.keyPolynomial_eq_isobaricDemazure_of_lt`,
  `KeyPolynomial.keyPolynomial_compShiftRight` (`KeyPolynomial.Demazure`).
- `KeyPolynomial.Diagram`, `KeyPolynomial.skylineDiagram`, `KeyPolynomial.KohnertStep`,
  `KeyPolynomial.KohnertReach`, `KeyPolynomial.kohnertDiagrams`, `KeyPolynomial.kohnertPolynomial`
  (`KeyPolynomial.Kohnert`).
- `KeyPolynomial.keyPolynomial_eq_kohnertPolynomial`,
  `KeyPolynomial.keyPolynomial_eq_sum_kohnertDiagrams`,
  `KeyPolynomial.isMultiplicityFree_keyPolynomial_iff_injOn_kohnertDiagrams`
  (`KeyPolynomial.KohnertTheorem`).
- `KeyPolynomial.SkylineFilling`, `KeyPolynomial.IsQuasiKeyTableau`,
  `KeyPolynomial.QuasiKeyTableau`, `KeyPolynomial.quasiKeyTableaux`,
  `KeyPolynomial.quasiKeyPolynomial` (`KeyPolynomial.QuasiKeyTableau`).
- `KeyPolynomial.kohnertDiagramsEquivQuasiKeyTableaux`,
  `KeyPolynomial.kohnertPolynomial_eq_sum_qlswap_quasiKeyPolynomial`,
  `KeyPolynomial.keyPolynomial_eq_sum_qlswap_quasiKeyPolynomial`
  (`KeyPolynomial.QuasiKeyExpansion`, umbrella).
- `KeyPolynomial.ContainsCompPattern`, `KeyPolynomial.AvoidsCompPattern`,
  `KeyPolynomial.compPat02`, `KeyPolynomial.avoidsCompPattern_compPat02_iff`,
  `KeyPolynomial.extremalCompPat02First`, `KeyPolynomial.extremalCompPat02Second`
  (`KeyPolynomial.CompositionPattern`).
-/

@[expose] public section

namespace KeyPolynomial

/-- **Assaf–Searles quasi-key expansion of key polynomials.** Over any commutative ring `R`, the
key polynomial `κ_α` expands as the sum of quasi-key polynomials `𝔇_β` over `β ∈ qlswap α`. -/
theorem keyPolynomial_eq_sum_qlswap_quasiKeyPolynomial (R : Type*) [CommRing R] {n : ℕ}
    (α : Fin n → ℕ) :
    keyPolynomial R α = ∑ β ∈ qlswap α, quasiKeyPolynomial R β := by
  rw [keyPolynomial_eq_kohnertPolynomial, kohnertPolynomial_eq_sum_qlswap_quasiKeyPolynomial]

/-- Over any commutative ring `R`, `κ_α` is multiplicity-free if and only if the sum of quasi-key
polynomials over `qlswap α` is multiplicity-free. -/
theorem isMultiplicityFree_keyPolynomial_iff_sum_qlswap (R : Type*) [CommRing R] {n : ℕ}
    (α : Fin n → ℕ) :
    (keyPolynomial R α).IsMultiplicityFree ↔
      (∑ β ∈ qlswap α, quasiKeyPolynomial R β).IsMultiplicityFree := by
  rw [keyPolynomial_eq_sum_qlswap_quasiKeyPolynomial]

end KeyPolynomial
