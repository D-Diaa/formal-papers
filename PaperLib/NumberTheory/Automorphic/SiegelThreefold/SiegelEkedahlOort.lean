/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Rat.Defs
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.GroupTheory.Perm.Fin
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import PaperLib.NumberTheory.Automorphic.SiegelThreefold.SiegelNewtonPoly

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Data.Fintype.Perm
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Ring

/-!
# Ekedahl--Oort Stratification of $\mathcal{A}_2 \otimes \mathbb{F}_p$

Formalizes the Ekedahl--Oort stratification of the special fiber
$\mathcal{A}_2 \otimes \mathbb{F}_p$ of the genus-$2$ Siegel modular threefold via final
Weyl-group elements in $W(\mathrm{Sp}_4) / W(\mathrm{GL}_2)$, rank-$4$ symplectic $BT_1$
Dieudonné modules, comparison with the Newton polygon stratification of `SiegelNewtonPoly`,
and tautological Chow-ring cycle-class formulas, proved unconditionally under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Symplectic Weyl Group $W(\mathrm{Sp}_4)$ and Final Elements $W^P$**:
   realizes $W(\mathrm{Sp}_4)$ as the centralizer of the order-reversal involution inside
   `Equiv.Perm (Fin 4)`, proves it has order $8$ with Coxeter generators $s_1 = (0\;1)(2\;3)$
   and $s_2 = (1\;2)$ satisfying $s_1^2 = s_2^2 = (s_1 s_2)^4 = 1$, defines the exact
   $C_2$-root inversion length $\ell(w)$, identifies the $2$-element Levi subgroup
   $W(\mathrm{GL}_2) = \{1, s_1\}$ and the $4$-element final set
   $W^P = \{1, s_2, s_1 s_2, s_2 s_1 s_2\}$ of lengths $0, 1, 2, 3$, and proves unique
   length-additive coset factorization $W(\mathrm{Sp}_4) \simeq W^P \times W(\mathrm{GL}_2)$.
2. **Canonical Ekedahl--Oort Types and Elementary Sequences**: models the four canonical types
   `∅`, `[1]`, `[2, 1]`, `[2, 1, 0]` (`EkedahlOortType`), their Oort elementary sequences
   $\varphi \in \{(1, 2), (1, 1), (0, 1), (0, 0)\}$, dimension $\sum \varphi(i) \in \{3, 2, 1, 0\}$,
   codimension $\in \{0, 1, 2, 3\}$, $p$-rank, and $a$-number $2 - \varphi(2)$.
3. **Symplectic $BT_1$ Dieudonné Modules over Any Field**: defines symplectic $BT_1$ pairs
   $(F, V)$ of $4 \times 4$ matrices with $FV = VF = 0$, $\mathrm{im}\,F = \ker V$,
   $\mathrm{im}\,V = \ker F$, and $\langle Fx, y \rangle = \langle x, Vy \rangle$, constructs
   the four canonical symplectic $BT_1$ modules over any field $k$, and proves their exact
   linear-algebraic invariants (`Module.finrank` of $\ker F$, $\ker V$, $\ker F \cap \ker V$,
   $\mathrm{im}\,F^4$, and $\mathrm{im}\,V^2$) match $(a, f, 2 - a)$ identically.
4. **Closure Relations, Newton Comparison, and Tautological Chow Ring**: establishes the linear
   closure order on `EkedahlOortType`, proves it is order-isomorphic to `NewtonPolyStratum` and
   strictly refines `NewtonPolyPolygon` (splitting the supersingular locus into open dense
   `[2, 1]` and closed superspecial `[2, 1, 0]`), constructs the graded tautological Chow ring
   $R^*(\tilde{\mathcal{A}}_2) = \mathbb{Q}[\lambda_1, \lambda_2]/(\lambda_1^2 - 2\lambda_2,
   \lambda_2^2)$ as a `CommRing`, proves Mumford's relation $c(\mathbb{E}) c(\mathbb{E}^\vee) = 1$,
   derives all four Ekedahl--van der Geer cycle classes including the Hasse invariant
   $(p - 1)\lambda_1$ and the Fulton--Pragacz Lagrangian degeneracy formula
   $Q_{2, 1}(p) = (p - 1)(p^2 + 1)\lambda_1 \lambda_2$, and recovers the Ekedahl--Katsura--Oort
   superspecial mass $\frac{(p - 1)(p^2 + 1)}{5760}$.
5. **Ground Realizations ($p = 2, 3, 5, 7$) and Sharpness Suite**: verifies exact superspecial
   masses at $p = 2, 3, 5, 7$ and concrete $BT_1$ realizations over $\mathbb{F}_p$, paired with
   four sharpness obstructions.

## Main definitions

* `EkedahlOortIsSympWeyl`, `ekedahlOortWeylSubgroup`, `ekedahlOortS1`, `ekedahlOortS2`,
  `ekedahlOortWeylLen`, `EkedahlOortIsLevi`, `EkedahlOortIsFinal`, `ekedahlOortFinalList`.
* `EkedahlOortType`, `ekedahlOortCanonList`, `ekedahlOortCodimWeyl`, `ekedahlOortDimWeyl`,
  `ekedahlOortElemSeq`, `ekedahlOortDim`, `ekedahlOortCodim`, `ekedahlOortANumber`,
  `ekedahlOortPRank`.
* `ekedahlOortSympJ`, `ekedahlOortSympPairing`, `EkedahlOortIsSympBT1`,
  `ekedahlOortCanonF`, `ekedahlOortCanonV`, `ekedahlOortBT1ANumber`, `ekedahlOortBT1PRank`.
* `ekedahlOortToNewtonStratum`, `ekedahlOortToNewtonPolygon`, `ekedahlOortTypeRank`,
  `EkedahlOortChow`, `ekedahlOortLambda1`, `ekedahlOortLambda2`, `ekedahlOortChernE`,
  `ekedahlOortChernEDual`, `ekedahlOortChernEFrob`, `ekedahlOortHasseClass`,
  `ekedahlOortLagrangianQ21`, `ekedahlOortCycleClass`, `ekedahlOortDegree`.

## Main results

* `ekedahlOort_weyl_and_final_classification`, `ekedahlOort_type_invariants_and_elemSeq`.
* `ekedahlOort_sympJ_sq_and_transpose`, `ekedahlOort_canon_matrix_forms`,
  `ekedahlOort_canonBT1_axioms_and_invariants`.
* `ekedahlOort_closure_and_newton_comparison`, `ekedahlOort_chow_lambda_relations`,
  `ekedahlOort_chow_and_cycle_classes`.
* `ekedahlOort_ground_realizations_primes`, `ekedahlOort_sharpness_suite`.

## References

* J. H. Bruinier, G. van der Geer, G. Harder, and D. Zagier, *The 1-2-3 of Modular Forms*,
  Universitext, Springer-Verlag, Berlin, 2008, doi:10.1007/978-3-540-74119-0.
* B. Moonen, *Group schemes with additional structures and Weyl group cosets*, in *Moduli of
  Abelian Varieties* (Texel Island, 1999), Progr. Math. **195**, Birkhäuser, Basel, 2001,
  pp. 255--298, doi:10.1007/978-3-0348-8303-0_10.
* B. Moonen, *A dimension formula for Ekedahl--Oort strata*, Ann. Inst. Fourier (Grenoble)
  **54** (2004), no. 3, 666--698, doi:10.5802/aif.2029.
* T. Oda, *The first de Rham cohomology group and Dieudonné modules*, Ann. Sci. Éc. Norm.
  Supér. (4) **2** (1969), 63--135, doi:10.24033/asens.1175.
* F. Oort, *A stratification of a moduli space of abelian varieties*, in *Moduli of Abelian
  Varieties* (Texel Island, 1999), Progr. Math. **195**, Birkhäuser, Basel, 2001, pp. 345--416,
  doi:10.1007/978-3-0348-8303-0_13.
* E. Viehmann and T. Wedhorn, *Ekedahl--Oort and Newton strata for Shimura varieties of PEL
  type*, Math. Ann. **356** (2013), no. 4, 1493--1550, doi:10.1007/s00208-012-0892-z.

## Tags

Ekedahl-Oort stratification, BT1 group scheme, symplectic Dieudonne module, Weyl group,
final elements, Hasse invariant, Chow ring, Siegel modular threefold
-/

public section

open Matrix Finset Polynomial Submodule
open scoped BigOperators

namespace PaperLib.NumberTheory.Automorphic.SiegelThreefold

/-! ### 1. Symplectic Weyl Group $W(\mathrm{Sp}_4)$ and Final Elements $W^P$ -/

section WeylGroupAndFinalElements

/-- Symplectic Weyl-group membership inside `Equiv.Perm (Fin 4)`: a permutation $w$ belongs to
$W(\mathrm{Sp}_4) \cong D_4$ iff it commutes with the order-reversal involution
$\tau(i) = 3 - i$. -/
@[expose]
def EkedahlOortIsSympWeyl (w : Equiv.Perm (Fin 4)) : Prop :=
  ∀ i : Fin 4, w i.rev = (w i).rev

instance instDecidablePredIsSympWeyl : DecidablePred EkedahlOortIsSympWeyl :=
  fun w ↦ inferInstanceAs (Decidable (∀ i : Fin 4, w i.rev = (w i).rev))

/-- The genus-$2$ symplectic Weyl group $W(\mathrm{Sp}_4) \le S_4$ realized as the centralizer
of `Fin.rev` in `Equiv.Perm (Fin 4)`. -/
@[expose]
def ekedahlOortWeylSubgroup : Subgroup (Equiv.Perm (Fin 4)) where
  carrier := { w | EkedahlOortIsSympWeyl w }
  one_mem' _ := rfl
  mul_mem' {u v} hu hv i := by simp only [Equiv.Perm.mul_apply, hv i, hu (v i)]
  inv_mem' {w} hw i := by
    have h1 : w (w⁻¹ i).rev = (w (w⁻¹ i)).rev := hw (w⁻¹ i)
    have h2 : w (w⁻¹ i) = i := Equiv.apply_symm_apply w i
    rw [h2] at h1
    exact ((Equiv.eq_symm_apply w).mpr h1).symm

/-- First simple reflection $s_1 = (0\;1)(2\;3) \in W(\mathrm{GL}_2) \subset W(\mathrm{Sp}_4)$
generating the Siegel Levi Weyl group. -/
@[expose]
def ekedahlOortS1 : Equiv.Perm (Fin 4) :=
  Equiv.swap 0 1 * Equiv.swap 2 3

/-- Second simple reflection $s_2 = (1\;2) \in W(\mathrm{Sp}_4)$ corresponding to the long
simple root $2e_2$. -/
@[expose]
def ekedahlOortS2 : Equiv.Perm (Fin 4) :=
  Equiv.swap 1 2

/-- Type-$C_2$ Coxeter length $\ell(w) \in \{0, 1, 2, 3, 4\}$ computed as the exact number of
positive roots $\{e_1 - e_2, e_1 + e_2, 2e_1, 2e_2\}$ inverted by $w$. -/
@[expose]
def ekedahlOortWeylLen (w : Equiv.Perm (Fin 4)) : ℕ :=
  (if w 1 < w 0 then 1 else 0) + (if w 2 < w 0 then 1 else 0) +
    (if w 3 < w 0 then 1 else 0) + (if w 2 < w 1 then 1 else 0)

/-- Membership in the Siegel Levi Weyl subgroup $W(\mathrm{GL}_2) \subset W(\mathrm{Sp}_4)$:
symplectic permutations preserving the subset $\{0, 1\}$. -/
@[expose]
def EkedahlOortIsLevi (w : Equiv.Perm (Fin 4)) : Prop :=
  EkedahlOortIsSympWeyl w ∧ w 0 < 2 ∧ w 1 < 2

instance instDecidablePredIsLevi : DecidablePred EkedahlOortIsLevi :=
  fun w ↦ inferInstanceAs (Decidable (EkedahlOortIsSympWeyl w ∧ w 0 < 2 ∧ w 1 < 2))

/-- Final-element predicate for minimal-length coset representatives
$W^P = W(\mathrm{Sp}_4) / W(\mathrm{GL}_2)$: symplectic permutations satisfying
$w(0) < w(1)$. -/
@[expose]
def EkedahlOortIsFinal (w : Equiv.Perm (Fin 4)) : Prop :=
  EkedahlOortIsSympWeyl w ∧ w 0 < w 1

instance instDecidablePredIsFinal : DecidablePred EkedahlOortIsFinal :=
  fun w ↦ inferInstanceAs (Decidable (EkedahlOortIsSympWeyl w ∧ w 0 < w 1))

/-- The four minimal-length final representatives $1$, $s_2$, $s_1 s_2$, $s_2 s_1 s_2$ of
$W(\mathrm{Sp}_4) / W(\mathrm{GL}_2)$ ordered by increasing Coxeter length $0, 1, 2, 3$. -/
@[expose]
def ekedahlOortFinalList : Fin 4 → Equiv.Perm (Fin 4)
  | 0 => 1
  | 1 => ekedahlOortS2
  | 2 => ekedahlOortS1 * ekedahlOortS2
  | 3 => ekedahlOortS2 * ekedahlOortS1 * ekedahlOortS2

/-- Classification of $W(\mathrm{Sp}_4)$, its Coxeter presentation, its Levi subgroup
$W(\mathrm{GL}_2)$, and its four final coset representatives $W^P$:
(i) $|W(\mathrm{Sp}_4)| = 8$, with $s_1, s_2 \in W(\mathrm{Sp}_4)$ satisfying
$s_1^2 = s_2^2 = (s_1 s_2)^4 = 1$ and $(s_1 s_2)^2 \ne 1$;
(ii) $|W(\mathrm{GL}_2)| = 2$ and $w \in W(\mathrm{GL}_2) \iff w = 1 \lor w = s_1$;
(iii) $|W^P| = 4$ and $w \in W^P \iff \exists i : \mathrm{Fin}\,4,\; w = \text{finalList } i$,
with exact lengths $\ell(\text{finalList } i) = i$;
(iv) unique length-additive coset factorization $w = v \cdot u$ ($v \in W^P$,
$u \in W(\mathrm{GL}_2)$) with $\ell(v u) = \ell(v) + \ell(u)$. -/
theorem ekedahlOort_weyl_and_final_classification :
    (Finset.univ.filter EkedahlOortIsSympWeyl).card = 8 ∧
      (ekedahlOortS1 ∈ ekedahlOortWeylSubgroup ∧ ekedahlOortS2 ∈ ekedahlOortWeylSubgroup) ∧
      (ekedahlOortS1 * ekedahlOortS1 = 1 ∧ ekedahlOortS2 * ekedahlOortS2 = 1 ∧
        (ekedahlOortS1 * ekedahlOortS2) ^ 4 = 1 ∧ (ekedahlOortS1 * ekedahlOortS2) ^ 2 ≠ 1) ∧
      (Finset.univ.filter EkedahlOortIsLevi).card = 2 ∧
      (∀ w : Equiv.Perm (Fin 4), EkedahlOortIsLevi w ↔ w = 1 ∨ w = ekedahlOortS1) ∧
      (Finset.univ.filter EkedahlOortIsFinal).card = 4 ∧
      (∀ w : Equiv.Perm (Fin 4),
        EkedahlOortIsFinal w ↔ ∃ i : Fin 4, w = ekedahlOortFinalList i) ∧
      (∀ i : Fin 4, ekedahlOortWeylLen (ekedahlOortFinalList i) = i.val) ∧
      (∀ w : Equiv.Perm (Fin 4), EkedahlOortIsSympWeyl w →
        ∃! vu : Equiv.Perm (Fin 4) × Equiv.Perm (Fin 4),
          EkedahlOortIsFinal vu.1 ∧ EkedahlOortIsLevi vu.2 ∧ w = vu.1 * vu.2 ∧
            ekedahlOortWeylLen w = ekedahlOortWeylLen vu.1 + ekedahlOortWeylLen vu.2) := by
  have hcardW : (Finset.univ.filter EkedahlOortIsSympWeyl).card = 8 := by decide
  have hgen : ekedahlOortS1 ∈ ekedahlOortWeylSubgroup ∧
      ekedahlOortS2 ∈ ekedahlOortWeylSubgroup :=
    ⟨show EkedahlOortIsSympWeyl ekedahlOortS1 by decide,
      show EkedahlOortIsSympWeyl ekedahlOortS2 by decide⟩
  have hcox : ekedahlOortS1 * ekedahlOortS1 = 1 ∧ ekedahlOortS2 * ekedahlOortS2 = 1 ∧
      (ekedahlOortS1 * ekedahlOortS2) ^ 4 = 1 ∧ (ekedahlOortS1 * ekedahlOortS2) ^ 2 ≠ 1 := by
    decide
  have hcardL : (Finset.univ.filter EkedahlOortIsLevi).card = 2 := by decide
  have hlevi : ∀ w : Equiv.Perm (Fin 4), EkedahlOortIsLevi w ↔ w = 1 ∨ w = ekedahlOortS1 := by
    decide
  have hcardF : (Finset.univ.filter EkedahlOortIsFinal).card = 4 := by decide
  have hfin : ∀ w : Equiv.Perm (Fin 4),
      EkedahlOortIsFinal w ↔ ∃ i : Fin 4, w = ekedahlOortFinalList i := by
    decide
  have hlen : ∀ i : Fin 4, ekedahlOortWeylLen (ekedahlOortFinalList i) = i.val := by decide
  have hs1_swap : ekedahlOortS1 0 = 1 ∧ ekedahlOortS1 1 = 0 := by decide
  have hfac : ∀ w : Equiv.Perm (Fin 4), EkedahlOortIsSympWeyl w →
      ∃! vu : Equiv.Perm (Fin 4) × Equiv.Perm (Fin 4),
        EkedahlOortIsFinal vu.1 ∧ EkedahlOortIsLevi vu.2 ∧ w = vu.1 * vu.2 ∧
          ekedahlOortWeylLen w = ekedahlOortWeylLen vu.1 + ekedahlOortWeylLen vu.2 := by
    intro w hw
    have hex : ∀ w : Equiv.Perm (Fin 4), EkedahlOortIsSympWeyl w →
        (EkedahlOortIsFinal w ∧ EkedahlOortIsLevi 1 ∧ w = w * 1 ∧
          ekedahlOortWeylLen w = ekedahlOortWeylLen w + ekedahlOortWeylLen 1) ∨
        (EkedahlOortIsFinal (w * ekedahlOortS1) ∧ EkedahlOortIsLevi ekedahlOortS1 ∧
          w = (w * ekedahlOortS1) * ekedahlOortS1 ∧
          ekedahlOortWeylLen w =
            ekedahlOortWeylLen (w * ekedahlOortS1) + ekedahlOortWeylLen ekedahlOortS1) := by
      decide
    have huniq : ∀ v1 v2 u1 u2 : Equiv.Perm (Fin 4),
        EkedahlOortIsFinal v1 → EkedahlOortIsLevi u1 →
        EkedahlOortIsFinal v2 → EkedahlOortIsLevi u2 →
        v1 * u1 = v2 * u2 → v1 = v2 ∧ u1 = u2 := by
      intro v1 v2 u1 u2 hv1 hu1 hv2 hu2 heq
      rcases (hlevi u1).mp hu1 with rfl | rfl <;> rcases (hlevi u2).mp hu2 with rfl | rfl
      · exact ⟨by simpa using heq, rfl⟩
      · exfalso
        have h0 : v1 0 = v2 1 := by
          have := congrArg (fun p : Equiv.Perm (Fin 4) ↦ p 0) heq
          simpa [Equiv.Perm.mul_apply, hs1_swap.1] using this
        have h1 : v1 1 = v2 0 := by
          have := congrArg (fun p : Equiv.Perm (Fin 4) ↦ p 1) heq
          simpa [Equiv.Perm.mul_apply, hs1_swap.2] using this
        have := hv1.2; have := hv2.2; omega
      · exfalso
        have h0 : v1 1 = v2 0 := by
          have := congrArg (fun p : Equiv.Perm (Fin 4) ↦ p 0) heq
          simpa [Equiv.Perm.mul_apply, hs1_swap.1] using this
        have h1 : v1 0 = v2 1 := by
          have := congrArg (fun p : Equiv.Perm (Fin 4) ↦ p 1) heq
          simpa [Equiv.Perm.mul_apply, hs1_swap.2] using this
        have := hv1.2; have := hv2.2; omega
      · exact ⟨mul_right_cancel heq, rfl⟩
    rcases hex w hw with h1 | h2
    · refine ⟨(w, 1), h1, fun ⟨v, u⟩ ⟨hv, hu, heq, _⟩ ↦ ?_⟩
      obtain ⟨hv1, hu1⟩ := huniq v w u 1 hv hu h1.1 h1.2.1 (heq.symm.trans h1.2.2.1)
      exact Prod.ext hv1 hu1
    · refine ⟨(w * ekedahlOortS1, ekedahlOortS1), h2, fun ⟨v, u⟩ ⟨hv, hu, heq, _⟩ ↦ ?_⟩
      obtain ⟨hv1, hu1⟩ := huniq v (w * ekedahlOortS1) u ekedahlOortS1
        hv hu h2.1 h2.2.1 (heq.symm.trans h2.2.2.1)
      exact Prod.ext hv1 hu1
  exact ⟨hcardW, hgen, hcox, hcardL, hlevi, hcardF, hfin, hlen, hfac⟩

end WeylGroupAndFinalElements

/-! ### 2. Canonical Ekedahl--Oort Types and Oort Elementary Sequences -/

section CanonicalTypesAndElementarySequences

/-- The four Ekedahl--Oort strata of $\mathcal{A}_2 \otimes \mathbb{F}_p$, indexed by canonical
types $\emptyset$, $[1]$, $[2, 1]$, $[2, 1, 0]$. -/
inductive EkedahlOortType : Type
  | empty
  | type1
  | type21
  | type210
  deriving DecidableEq, Repr

instance instFintypeEkedahlOortType : Fintype EkedahlOortType where
  elems := {.empty, .type1, .type21, .type210}
  complete x := by cases x <;> decide

/-- Canonical type list representation $w \in \{\emptyset, [1], [2, 1], [2, 1, 0]\}$, whose
length equals the exact codimension in $\mathcal{A}_2 \otimes \mathbb{F}_p$. -/
@[expose]
def ekedahlOortCanonList : EkedahlOortType → List ℕ
  | .empty => []
  | .type1 => [1]
  | .type21 => [2, 1]
  | .type210 => [2, 1, 0]

/-- Minimal-length final Weyl element in $W^P$ indexed by codimension ($0, 1, 2, 3$). -/
@[expose]
def ekedahlOortCodimWeyl : EkedahlOortType → Equiv.Perm (Fin 4)
  | .empty => ekedahlOortFinalList 0
  | .type1 => ekedahlOortFinalList 1
  | .type21 => ekedahlOortFinalList 2
  | .type210 => ekedahlOortFinalList 3

/-- Minimal-length final Weyl element in $W^P$ indexed by dimension ($3, 2, 1, 0$). -/
@[expose]
def ekedahlOortDimWeyl : EkedahlOortType → Equiv.Perm (Fin 4)
  | .empty => ekedahlOortFinalList 3
  | .type1 => ekedahlOortFinalList 2
  | .type21 => ekedahlOortFinalList 1
  | .type210 => ekedahlOortFinalList 0

/-- Oort's elementary sequence $\varphi = (\varphi(1), \varphi(2))$ attached to each
Ekedahl--Oort type in genus $2$. -/
@[expose]
def ekedahlOortElemSeq : EkedahlOortType → Fin 2 → ℕ
  | .empty => ![1, 2]
  | .type1 => ![1, 1]
  | .type21 => ![0, 1]
  | .type210 => ![0, 0]

/-- Dimension $\dim(\mathcal{Z}_t) = \varphi(1) + \varphi(2) = \ell(w_{\dim}(t))$ of each
Ekedahl--Oort stratum. -/
@[expose]
def ekedahlOortDim (t : EkedahlOortType) : ℕ :=
  ekedahlOortElemSeq t 0 + ekedahlOortElemSeq t 1

/-- Codimension $\mathrm{codim}(\mathcal{Z}_t) = \ell(w_{\mathrm{codim}}(t))$ of each
Ekedahl--Oort stratum in $\mathcal{A}_2 \otimes \mathbb{F}_p$. -/
@[expose]
def ekedahlOortCodim (t : EkedahlOortType) : ℕ :=
  (ekedahlOortCanonList t).length

/-- The $a$-number $a(t) = 2 - \varphi(2)$ derived from Oort's elementary sequence. -/
@[expose]
def ekedahlOortANumber (t : EkedahlOortType) : ℕ :=
  2 - ekedahlOortElemSeq t 1

/-- The $p$-rank $f(t) = \max\{i \in \{0, 1, 2\} \mid \varphi(i) = i\}$ derived from Oort's
elementary sequence. -/
@[expose]
def ekedahlOortPRank (t : EkedahlOortType) : ℕ :=
  if ekedahlOortElemSeq t 1 = 2 then 2
  else if ekedahlOortElemSeq t 0 = 1 then 1
  else 0

/-- Canonical type list, Weyl length, Oort elementary-sequence axioms, dimension, codimension,
$a$-number, and $p$-rank laws for all four Ekedahl--Oort types on
$\mathcal{A}_2 \otimes \mathbb{F}_p$. -/
theorem ekedahlOort_type_invariants_and_elemSeq :
    Fintype.card EkedahlOortType = 4 ∧
      (∀ t : EkedahlOortType,
        EkedahlOortIsFinal (ekedahlOortCodimWeyl t) ∧
          EkedahlOortIsFinal (ekedahlOortDimWeyl t) ∧
          ekedahlOortElemSeq t 0 ≤ 1 ∧
          ekedahlOortElemSeq t 0 ≤ ekedahlOortElemSeq t 1 ∧
          ekedahlOortElemSeq t 1 ≤ ekedahlOortElemSeq t 0 + 1 ∧
          ekedahlOortDim t = ekedahlOortWeylLen (ekedahlOortDimWeyl t) ∧
          ekedahlOortCodim t = ekedahlOortWeylLen (ekedahlOortCodimWeyl t) ∧
          ekedahlOortDim t + ekedahlOortCodim t = 3 ∧
          ekedahlOortPRank t + ekedahlOortANumber t ≤ 2) ∧
      (ekedahlOortPRank .empty = 2 ∧ ekedahlOortANumber .empty = 0 ∧
        ekedahlOortDim .empty = 3 ∧ ekedahlOortCodim .empty = 0) ∧
      (ekedahlOortPRank .type1 = 1 ∧ ekedahlOortANumber .type1 = 1 ∧
        ekedahlOortDim .type1 = 2 ∧ ekedahlOortCodim .type1 = 1) ∧
      (ekedahlOortPRank .type21 = 0 ∧ ekedahlOortANumber .type21 = 1 ∧
        ekedahlOortDim .type21 = 1 ∧ ekedahlOortCodim .type21 = 2) ∧
      (ekedahlOortPRank .type210 = 0 ∧ ekedahlOortANumber .type210 = 2 ∧
        ekedahlOortDim .type210 = 0 ∧ ekedahlOortCodim .type210 = 3) := by
  refine ⟨by decide, fun t ↦ ?_, by decide, by decide, by decide, by decide⟩
  cases t <;> decide

end CanonicalTypesAndElementarySequences

/-! ### 3. Symplectic $BT_1$ Dieudonné Modules over Any Field -/

section SymplecticBT1Modules

/-- Standard $4 \times 4$ symplectic form matrix
$J_4 = \begin{pmatrix} 0 & I_2 \\ -I_2 & 0 \end{pmatrix}$ over any commutative ring $R$. -/
@[expose]
def ekedahlOortSympJ (R : Type*) [CommRing R] : Matrix (Fin 4) (Fin 4) R :=
  Matrix.of fun i j ↦
    match i.val, j.val with
    | 0, 2 => 1
    | 1, 3 => 1
    | 2, 0 => -1
    | 3, 1 => -1
    | _, _ => 0

/-- Alternating symplectic bilinear pairing $\langle x, y \rangle = x^{\mathsf{T}} J_4 y$ on
$R^4$. -/
@[expose]
def ekedahlOortSympPairing {R : Type*} [CommRing R] (x y : Fin 4 → R) : R :=
  dotProduct x ((ekedahlOortSympJ R).mulVec y)

/-- Basic algebraic identities for the symplectic form $J_4$: $J_4^{\mathsf{T}} = -J_4$,
$J_4^2 = -I_4$, alternating skew-symmetry $\langle x, x \rangle = 0$ and
$\langle y, x \rangle = -\langle x, y \rangle$, explicit block form of $J_4$, and coordinate
expansion of $\langle x, y \rangle$ over any commutative ring $R$. -/
theorem ekedahlOort_sympJ_sq_and_transpose (R : Type*) [CommRing R] :
    (ekedahlOortSympJ R).transpose = -ekedahlOortSympJ R ∧
      ekedahlOortSympJ R * ekedahlOortSympJ R = -(1 : Matrix (Fin 4) (Fin 4) R) ∧
      (∀ x : Fin 4 → R, ekedahlOortSympPairing x x = 0) ∧
      (∀ x y : Fin 4 → R, ekedahlOortSympPairing y x = -ekedahlOortSympPairing x y) ∧
      ekedahlOortSympJ R = !![0, 0, 1, 0; 0, 0, 0, 1; -1, 0, 0, 0; 0, -1, 0, 0] ∧
      (∀ x y : Fin 4 → R,
        ekedahlOortSympPairing x y = x 0 * y 2 + x 1 * y 3 - x 2 * y 0 - x 3 * y 1) := by
  have hpair : ∀ x y : Fin 4 → R,
      ekedahlOortSympPairing x y = x 0 * y 2 + x 1 * y 3 - x 2 * y 0 - x 3 * y 1 := fun x y ↦ by
    have h3 : (3 : Fin 4).val = 3 := rfl
    simp only [ekedahlOortSympPairing, dotProduct, Matrix.mulVec, Fin.sum_univ_four,
      ekedahlOortSympJ, Matrix.of_apply, Fin.val_zero, Fin.val_one, Fin.val_two, h3]
    ring
  refine ⟨?_, ?_, fun x ↦ by rw [hpair]; ring, fun x y ↦ by rw [hpair, hpair]; ring, ?_, hpair⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp [ekedahlOortSympJ]
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, ekedahlOortSympJ]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [ekedahlOortSympJ]

/-- Symplectic $BT_1$ Dieudonné module predicate for a pair $(F, V)$ of $4 \times 4$ matrices
over a field $k$: $FV = VF = 0$, exactness $\mathrm{im}\,F = \ker V$ and
$\mathrm{im}\,V = \ker F$, and symplectic adjointness $F^{\mathsf{T}} J_4 = J_4 V$. -/
@[expose]
def EkedahlOortIsSympBT1 {k : Type*} [Field k] (F V : Matrix (Fin 4) (Fin 4) k) : Prop :=
  F * V = 0 ∧ V * F = 0 ∧
    LinearMap.range F.mulVecLin = LinearMap.ker V.mulVecLin ∧
    LinearMap.range V.mulVecLin = LinearMap.ker F.mulVecLin ∧
    F.transpose * ekedahlOortSympJ k = ekedahlOortSympJ k * V

/-- Canonical $4 \times 4$ Frobenius matrix $F_t$ of the symplectic $BT_1$ Dieudonné module
for each of the four Ekedahl--Oort types $t$, defined uniformly over any commutative ring $R$. -/
@[expose]
def ekedahlOortCanonF (R : Type*) [CommRing R] : EkedahlOortType → Matrix (Fin 4) (Fin 4) R
  | .empty => Matrix.of fun i j ↦
      match i.val, j.val with
      | 0, 0 => 1
      | 1, 1 => 1
      | _, _ => 0
  | .type1 => Matrix.of fun i j ↦
      match i.val, j.val with
      | 0, 0 => 1
      | 3, 1 => 1
      | _, _ => 0
  | .type21 => Matrix.of fun i j ↦
      match i.val, j.val with
      | 1, 0 => 1
      | 2, 1 => 1
      | _, _ => 0
  | .type210 => Matrix.of fun i j ↦
      match i.val, j.val with
      | 2, 0 => 1
      | 3, 1 => 1
      | _, _ => 0

/-- Canonical $4 \times 4$ Verschiebung matrix $V_t = -J_4 F_t^{\mathsf{T}} J_4$ of the
symplectic $BT_1$ Dieudonné module for each Ekedahl--Oort type $t$, defined uniformly over
any commutative ring $R$. -/
@[expose]
def ekedahlOortCanonV (R : Type*) [CommRing R] : EkedahlOortType → Matrix (Fin 4) (Fin 4) R
  | .empty => Matrix.of fun i j ↦
      match i.val, j.val with
      | 2, 2 => 1
      | 3, 3 => 1
      | _, _ => 0
  | .type1 => Matrix.of fun i j ↦
      match i.val, j.val with
      | 2, 2 => 1
      | 3, 1 => -1
      | _, _ => 0
  | .type21 => Matrix.of fun i j ↦
      match i.val, j.val with
      | 2, 3 => 1
      | 3, 0 => -1
      | _, _ => 0
  | .type210 => Matrix.of fun i j ↦
      match i.val, j.val with
      | 2, 0 => -1
      | 3, 1 => -1
      | _, _ => 0

/-- Explicit $4 \times 4$ matrix forms of the canonical $BT_1$ operators `ekedahlOortCanonF` and
`ekedahlOortCanonV` over any commutative ring $R$. -/
theorem ekedahlOort_canon_matrix_forms (R : Type*) [CommRing R] :
    ekedahlOortCanonF R .empty = !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0] ∧
      ekedahlOortCanonV R .empty = !![0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1] ∧
      ekedahlOortCanonF R .type1 = !![1, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0; 0, 1, 0, 0] ∧
      ekedahlOortCanonV R .type1 = !![0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 1, 0; 0, -1, 0, 0] ∧
      ekedahlOortCanonF R .type21 = !![0, 0, 0, 0; 1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 0, 0] ∧
      ekedahlOortCanonV R .type21 = !![0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 1; -1, 0, 0, 0] ∧
      ekedahlOortCanonF R .type210 = !![0, 0, 0, 0; 0, 0, 0, 0; 1, 0, 0, 0; 0, 1, 0, 0] ∧
      ekedahlOortCanonV R .type210 = !![0, 0, 0, 0; 0, 0, 0, 0; -1, 0, 0, 0; 0, -1, 0, 0] := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (ext i j; fin_cases i <;> fin_cases j <;> simp [ekedahlOortCanonF, ekedahlOortCanonV])

/-- Linear-algebraic $a$-number $\dim_k(\ker F \cap \ker V)$ of a $BT_1$ Dieudonné module over
a field $k$. -/
@[expose]
noncomputable def ekedahlOortBT1ANumber {k : Type*} [Field k]
    (F V : Matrix (Fin 4) (Fin 4) k) : ℕ :=
  Module.finrank k (LinearMap.ker F.mulVecLin ⊓ LinearMap.ker V.mulVecLin : Submodule k (Fin 4 → k))

/-- Linear-algebraic $p$-rank $\dim_k(\mathrm{im}\,F^4)$ (stable image of Frobenius) of a
$BT_1$ Dieudonné module over a field $k$. -/
@[expose]
noncomputable def ekedahlOortBT1PRank {k : Type*} [Field k]
    (F : Matrix (Fin 4) (Fin 4) k) : ℕ :=
  Module.finrank k (LinearMap.range (F ^ 4).mulVecLin)

private lemma coordSub1_finrank {k : Type*} [Field k] (a : Fin 4)
    (S : Submodule k (Fin 4 → k))
    (hS : ∀ v : Fin 4 → k, v ∈ S ↔ ∀ i : Fin 4, i ≠ a → v i = 0) :
    Module.finrank k S = 1 := by
  let e : S ≃ₗ[k] k :=
    { toFun := fun v ↦ v.1 a
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      invFun := fun c ↦
        ⟨fun i ↦ if i = a then c else 0, (hS _).mpr fun i hi ↦ by simp [hi]⟩
      left_inv := fun ⟨v, hv⟩ ↦ Subtype.ext <| funext fun i ↦ by
        by_cases hi : i = a
        · subst hi; simp
        · simp [hi, (hS v).mp hv i hi]
      right_inv := fun c ↦ by simp }
  rw [e.finrank_eq, Module.finrank_self]

private lemma coordSub2_finrank {k : Type*} [Field k] {a b : Fin 4} (hab : a ≠ b)
    (S : Submodule k (Fin 4 → k))
    (hS : ∀ v : Fin 4 → k, v ∈ S ↔ ∀ i : Fin 4, i ≠ a → i ≠ b → v i = 0) :
    Module.finrank k S = 2 := by
  let e : S ≃ₗ[k] (k × k) :=
    { toFun := fun v ↦ (v.1 a, v.1 b)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      invFun := fun p ↦
        ⟨fun i ↦ if i = a then p.1 else if i = b then p.2 else 0,
          (hS _).mpr fun i ha hb ↦ by simp [ha, hb]⟩
      left_inv := fun ⟨v, hv⟩ ↦ Subtype.ext <| funext fun i ↦ by
        by_cases ha : i = a
        · subst ha; simp
        · by_cases hb : i = b
          · subst hb; simp [ha]
          · simp [ha, hb, (hS v).mp hv i ha hb]
      right_inv := fun ⟨x, y⟩ ↦ by ext <;> simp [hab.symm] }
  rw [e.finrank_eq, Module.finrank_prod, Module.finrank_self]

private lemma canon_mulVec_eval {k : Type*} [Field k] (v : Fin 4 → k) :
    (ekedahlOortCanonF k .empty).mulVec v = ![v 0, v 1, 0, 0] ∧
      (ekedahlOortCanonV k .empty).mulVec v = ![0, 0, v 2, v 3] ∧
      (ekedahlOortCanonF k .type1).mulVec v = ![v 0, 0, 0, v 1] ∧
      (ekedahlOortCanonV k .type1).mulVec v = ![0, 0, v 2, -v 1] ∧
      (ekedahlOortCanonF k .type21).mulVec v = ![0, v 0, v 1, 0] ∧
      (ekedahlOortCanonV k .type21).mulVec v = ![0, 0, v 3, -v 0] ∧
      (ekedahlOortCanonF k .type210).mulVec v = ![0, 0, v 0, v 1] ∧
      (ekedahlOortCanonV k .type210).mulVec v = ![0, 0, -v 0, -v 1] := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (funext i; fin_cases i <;>
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, ekedahlOortCanonF, ekedahlOortCanonV])

private lemma canon_pow_eval {k : Type*} [Field k] :
    ekedahlOortCanonF k .empty ^ 4 = ekedahlOortCanonF k .empty ∧
      ekedahlOortCanonV k .empty ^ 2 = ekedahlOortCanonV k .empty ∧
      (ekedahlOortCanonF k .type1 ^ 4) =
        Matrix.of (fun i j : Fin 4 ↦ if i = 0 ∧ j = 0 then (1 : k) else 0) ∧
      (ekedahlOortCanonV k .type1 ^ 2) =
        Matrix.of (fun i j : Fin 4 ↦ if i = 2 ∧ j = 2 then (1 : k) else 0) ∧
      ekedahlOortCanonF k .type21 ^ 4 = 0 ∧
      (ekedahlOortCanonV k .type21 ^ 2) =
        Matrix.of (fun i j : Fin 4 ↦ if i = 2 ∧ j = 0 then (-1 : k) else 0) ∧
      ekedahlOortCanonF k .type210 ^ 4 = 0 ∧
      ekedahlOortCanonV k .type210 ^ 2 = 0 := by
  have heF2 : ekedahlOortCanonF k .empty * ekedahlOortCanonF k .empty =
      ekedahlOortCanonF k .empty := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, ekedahlOortCanonF]
  have heV2 : ekedahlOortCanonV k .empty * ekedahlOortCanonV k .empty =
      ekedahlOortCanonV k .empty := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, ekedahlOortCanonV]
  have h1F2 : ekedahlOortCanonF k .type1 * ekedahlOortCanonF k .type1 =
      Matrix.of (fun i j : Fin 4 ↦ if i = 0 ∧ j = 0 then (1 : k) else 0) := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, ekedahlOortCanonF]
  have h1F4 : Matrix.of (fun i j : Fin 4 ↦ if i = 0 ∧ j = 0 then (1 : k) else 0) *
      Matrix.of (fun i j : Fin 4 ↦ if i = 0 ∧ j = 0 then (1 : k) else 0) =
      Matrix.of (fun i j : Fin 4 ↦ if i = 0 ∧ j = 0 then (1 : k) else 0) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]
  have h1V2 : ekedahlOortCanonV k .type1 * ekedahlOortCanonV k .type1 =
      Matrix.of (fun i j : Fin 4 ↦ if i = 2 ∧ j = 2 then (1 : k) else 0) := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, ekedahlOortCanonV]
  have h21F2 : ekedahlOortCanonF k .type21 * ekedahlOortCanonF k .type21 =
      Matrix.of (fun i j : Fin 4 ↦ if i = 2 ∧ j = 0 then (1 : k) else 0) := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, ekedahlOortCanonF]
  have h21F4 : Matrix.of (fun i j : Fin 4 ↦ if i = 2 ∧ j = 0 then (1 : k) else 0) *
      Matrix.of (fun i j : Fin 4 ↦ if i = 2 ∧ j = 0 then (1 : k) else 0) = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]
  have h21V2 : ekedahlOortCanonV k .type21 * ekedahlOortCanonV k .type21 =
      Matrix.of (fun i j : Fin 4 ↦ if i = 2 ∧ j = 0 then (-1 : k) else 0) := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, ekedahlOortCanonV]
  have h210F2 : ekedahlOortCanonF k .type210 * ekedahlOortCanonF k .type210 = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, ekedahlOortCanonF]
  have h210V2 : ekedahlOortCanonV k .type210 * ekedahlOortCanonV k .type210 = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, ekedahlOortCanonV]
  have hpow4 : ∀ A : Matrix (Fin 4) (Fin 4) k, A ^ 4 = (A * A) * (A * A) := fun A ↦ by
    simp only [pow_succ, pow_zero, one_mul, Matrix.mul_assoc]
  refine ⟨by rw [hpow4, heF2, heF2], by rw [sq, heV2], by rw [hpow4, h1F2, h1F4],
    by rw [sq, h1V2], by rw [hpow4, h21F2, h21F4], by rw [sq, h21V2],
    by rw [hpow4, h210F2, zero_mul], by rw [sq, h210V2]⟩

private lemma canon_fv_zero {k : Type*} [Field k] (t : EkedahlOortType) :
    ekedahlOortCanonF k t * ekedahlOortCanonV k t = 0 ∧
      ekedahlOortCanonV k t * ekedahlOortCanonF k t = 0 := by
  cases t <;> constructor <;>
    (ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, ekedahlOortCanonF, ekedahlOortCanonV])

private lemma canon_symp_adj {k : Type*} [Field k] (t : EkedahlOortType) :
    (ekedahlOortCanonF k t).transpose * ekedahlOortSympJ k =
      ekedahlOortSympJ k * ekedahlOortCanonV k t := by
  cases t <;>
    (ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Function.swap, Fin.sum_univ_four, ekedahlOortCanonF,
        ekedahlOortCanonV, ekedahlOortSympJ])

private lemma canon_pairing_law {R : Type*} [CommRing R] {F V : Matrix (Fin 4) (Fin 4) R}
    (hadj : F.transpose * ekedahlOortSympJ R = ekedahlOortSympJ R * V) (x y : Fin 4 → R) :
    ekedahlOortSympPairing (F.mulVec x) y = ekedahlOortSympPairing x (V.mulVec y) := by
  unfold ekedahlOortSympPairing
  have h1 : dotProduct (F.mulVec x) ((ekedahlOortSympJ R).mulVec y) =
      dotProduct x ((F.transpose * ekedahlOortSympJ R).mulVec y) := by
    simp only [dotProduct, Matrix.mulVec, Matrix.mul_apply, Matrix.transpose_apply,
      Fin.sum_univ_four]
    ring
  rw [h1, hadj, Matrix.mulVec_mulVec]

/-- Classification theorem for the four canonical symplectic $BT_1$ Dieudonné modules over any
field $k$: each satisfies the full symplectic $BT_1$ axioms ($FV = VF = 0$,
$\mathrm{im}\,F = \ker V$, $\mathrm{im}\,V = \ker F$, and
$\langle Fx, y \rangle = \langle x, Vy \rangle$), has $\dim_k \ker F = \dim_k \ker V = 2$,
and its linear-algebraic $a$-number $\dim_k(\ker F \cap \ker V)$, $p$-rank
$\dim_k(\mathrm{im}\,F^4)$, and Verschiebung square rank $\dim_k(\mathrm{im}\,V^2)$ coincide
identically with `ekedahlOortANumber t`, `ekedahlOortPRank t`, and `2 - ekedahlOortANumber t`. -/
theorem ekedahlOort_canonBT1_axioms_and_invariants (k : Type*) [Field k] (t : EkedahlOortType) :
    EkedahlOortIsSympBT1 (ekedahlOortCanonF k t) (ekedahlOortCanonV k t) ∧
      (∀ x y : Fin 4 → k,
        ekedahlOortSympPairing ((ekedahlOortCanonF k t).mulVec x) y =
          ekedahlOortSympPairing x ((ekedahlOortCanonV k t).mulVec y)) ∧
      Module.finrank k (LinearMap.ker (ekedahlOortCanonF k t).mulVecLin) = 2 ∧
      Module.finrank k (LinearMap.ker (ekedahlOortCanonV k t).mulVecLin) = 2 ∧
      ekedahlOortBT1ANumber (ekedahlOortCanonF k t) (ekedahlOortCanonV k t) =
        ekedahlOortANumber t ∧
      ekedahlOortBT1PRank (ekedahlOortCanonF k t) = ekedahlOortPRank t ∧
      Module.finrank k (LinearMap.range ((ekedahlOortCanonV k t) ^ 2).mulVecLin) =
        2 - ekedahlOortANumber t := by
  obtain ⟨hfv, hvf⟩ := canon_fv_zero (k := k) t
  have hadj := canon_symp_adj (k := k) t
  have hpair := canon_pairing_law hadj
  obtain ⟨hp_eF, hp_eV, hp_1F, hp_1V, hp_21F, hp_21V, hp_210F, hp_210V⟩ := canon_pow_eval (k := k)
  cases t
  · -- Case 1: Ordinary (∅): im F = ker V = span(e0, e1), im V = ker F = span(e2, e3).
    have hkerF : ∀ v : Fin 4 → k, v ∈ LinearMap.ker (ekedahlOortCanonF k .empty).mulVecLin ↔
        ∀ i : Fin 4, i ≠ 2 → i ≠ 3 → v i = 0 := fun v ↦ by
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, (canon_mulVec_eval v).1]
      refine ⟨fun h i h2 h3 ↦ ?_, fun h ↦ funext fun i ↦ by
        fin_cases i <;> simp [h 0 (by decide) (by decide), h 1 (by decide) (by decide)]⟩
      have hv0 : v 0 = 0 := by simpa using congrFun h 0
      have hv1 : v 1 = 0 := by simpa using congrFun h 1
      fin_cases i <;> first | exact hv0 | exact hv1 | exact absurd rfl h2 | exact absurd rfl h3
    have hkerV : ∀ v : Fin 4 → k, v ∈ LinearMap.ker (ekedahlOortCanonV k .empty).mulVecLin ↔
        ∀ i : Fin 4, i ≠ 0 → i ≠ 1 → v i = 0 := fun v ↦ by
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, (canon_mulVec_eval v).2.1]
      refine ⟨fun h i h0 h1 ↦ ?_, fun h ↦ funext fun i ↦ by
        fin_cases i <;> simp [h 2 (by decide) (by decide), h 3 (by decide) (by decide)]⟩
      have hv2 : v 2 = 0 := by simpa using congrFun h 2
      have hv3 : v 3 = 0 := by simpa using congrFun h 3
      fin_cases i <;> first | exact absurd rfl h0 | exact absurd rfl h1 | exact hv2 | exact hv3
    have hrf : LinearMap.range (ekedahlOortCanonF k .empty).mulVecLin =
        LinearMap.ker (ekedahlOortCanonV k .empty).mulVecLin := by
      ext v; rw [LinearMap.mem_range, hkerV]
      constructor
      · rintro ⟨u, rfl⟩ i h0 h1
        rw [Matrix.mulVecLin_apply, (canon_mulVec_eval u).1]; fin_cases i <;> simp_all
      · intro hv
        refine ⟨![v 0, v 1, 0, 0], ?_⟩
        rw [Matrix.mulVecLin_apply, (canon_mulVec_eval _).1]
        funext i; fin_cases i <;> simp [hv 2 (by decide) (by decide), hv 3 (by decide) (by decide)]
    have hrv : LinearMap.range (ekedahlOortCanonV k .empty).mulVecLin =
        LinearMap.ker (ekedahlOortCanonF k .empty).mulVecLin := by
      ext v; rw [LinearMap.mem_range, hkerF]
      constructor
      · rintro ⟨u, rfl⟩ i h2 h3
        rw [Matrix.mulVecLin_apply, (canon_mulVec_eval u).2.1]; fin_cases i <;> simp_all
      · intro hv
        refine ⟨![0, 0, v 2, v 3], ?_⟩
        rw [Matrix.mulVecLin_apply, (canon_mulVec_eval _).2.1]
        funext i; fin_cases i <;> simp [hv 0 (by decide) (by decide), hv 1 (by decide) (by decide)]
    have hdimF := coordSub2_finrank (by decide : (2 : Fin 4) ≠ 3) _ hkerF
    have hdimV := coordSub2_finrank (by decide : (0 : Fin 4) ≠ 1) _ hkerV
    have hbot : (LinearMap.ker (ekedahlOortCanonF k .empty).mulVecLin ⊓
        LinearMap.ker (ekedahlOortCanonV k .empty).mulVecLin) = ⊥ := by
      rw [eq_bot_iff]; intro v ⟨h1, h2⟩
      funext i; fin_cases i
      · exact (hkerF v).mp h1 0 (by decide) (by decide)
      · exact (hkerF v).mp h1 1 (by decide) (by decide)
      · exact (hkerV v).mp h2 2 (by decide) (by decide)
      · exact (hkerV v).mp h2 3 (by decide) (by decide)
    refine ⟨⟨hfv, hvf, hrf, hrv, hadj⟩, hpair, hdimF, hdimV, ?_, ?_, ?_⟩
    · simp [ekedahlOortBT1ANumber, hbot, ekedahlOortANumber, ekedahlOortElemSeq]
    · rw [ekedahlOortBT1PRank, hp_eF, hrf, hdimV]; decide
    · rw [hp_eV, hrv, hdimF]; decide
  · -- Case 2: p-rank 1 ([1]): ker F = im V = span(e2, e3), ker V = im F = span(e0, e3).
    have hkerF : ∀ v : Fin 4 → k, v ∈ LinearMap.ker (ekedahlOortCanonF k .type1).mulVecLin ↔
        ∀ i : Fin 4, i ≠ 2 → i ≠ 3 → v i = 0 := fun v ↦ by
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, (canon_mulVec_eval v).2.2.1]
      refine ⟨fun h i h2 h3 ↦ ?_, fun h ↦ funext fun i ↦ by
        fin_cases i <;> simp [h 0 (by decide) (by decide), h 1 (by decide) (by decide)]⟩
      have hv0 : v 0 = 0 := by simpa using congrFun h 0
      have hv1 : v 1 = 0 := by simpa using congrFun h 3
      fin_cases i <;> first | exact hv0 | exact hv1 | exact absurd rfl h2 | exact absurd rfl h3
    have hkerV : ∀ v : Fin 4 → k, v ∈ LinearMap.ker (ekedahlOortCanonV k .type1).mulVecLin ↔
        ∀ i : Fin 4, i ≠ 0 → i ≠ 3 → v i = 0 := by
      intro v; rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, (canon_mulVec_eval v).2.2.2.1]
      constructor
      · intro h i h0 h3
        have hv2 := congrFun h 2; have hv3 := congrFun h 3
        simp only [Matrix.cons_val_two, Matrix.cons_val_three, Pi.zero_apply] at hv2 hv3
        fin_cases i <;> simp_all
      · intro h; funext i; fin_cases i <;> simp [h 1 (by decide) (by decide),
          h 2 (by decide) (by decide)]
    have hrf : LinearMap.range (ekedahlOortCanonF k .type1).mulVecLin =
        LinearMap.ker (ekedahlOortCanonV k .type1).mulVecLin := by
      ext v; rw [LinearMap.mem_range, hkerV]
      constructor
      · rintro ⟨u, rfl⟩ i h0 h3
        rw [Matrix.mulVecLin_apply, (canon_mulVec_eval u).2.2.1]; fin_cases i <;> simp_all
      · intro hv; refine ⟨![v 0, v 3, 0, 0], ?_⟩
        rw [Matrix.mulVecLin_apply, (canon_mulVec_eval _).2.2.1]
        funext i; fin_cases i <;> simp [hv 1 (by decide) (by decide), hv 2 (by decide) (by decide)]
    have hrv : LinearMap.range (ekedahlOortCanonV k .type1).mulVecLin =
        LinearMap.ker (ekedahlOortCanonF k .type1).mulVecLin := by
      ext v; rw [LinearMap.mem_range, hkerF]
      constructor
      · rintro ⟨u, rfl⟩ i h2 h3
        rw [Matrix.mulVecLin_apply, (canon_mulVec_eval u).2.2.2.1]; fin_cases i <;> simp_all
      · intro hv; refine ⟨![0, -v 3, v 2, 0], ?_⟩
        rw [Matrix.mulVecLin_apply, (canon_mulVec_eval _).2.2.2.1]
        funext i; fin_cases i <;> simp [hv 0 (by decide) (by decide), hv 1 (by decide) (by decide)]
    have hdimF := coordSub2_finrank (by decide : (2 : Fin 4) ≠ 3) _ hkerF
    have hdimV := coordSub2_finrank (by decide : (0 : Fin 4) ≠ 3) _ hkerV
    have hcap : ∀ v : Fin 4 → k,
        v ∈ (LinearMap.ker (ekedahlOortCanonF k .type1).mulVecLin ⊓
          LinearMap.ker (ekedahlOortCanonV k .type1).mulVecLin) ↔
        ∀ i : Fin 4, i ≠ 3 → v i = 0 := by
      intro v; simp only [Submodule.mem_inf, hkerF, hkerV]
      constructor
      · rintro ⟨h1, h2⟩ i hi3
        fin_cases i
        · exact h1 0 (by decide) (by decide)
        · exact h1 1 (by decide) (by decide)
        · exact h2 2 (by decide) (by decide)
        · exact absurd rfl hi3
      · intro h; exact ⟨fun i _ h3 ↦ h i h3, fun i _ h3 ↦ h i h3⟩
    have hrf4 : ∀ v : Fin 4 → k,
        v ∈ LinearMap.range ((ekedahlOortCanonF k .type1) ^ 4).mulVecLin ↔
        ∀ i : Fin 4, i ≠ 0 → v i = 0 := by
      intro v; rw [hp_1F, LinearMap.mem_range]
      constructor
      · rintro ⟨u, rfl⟩ i hi0
        rw [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
        fin_cases i <;> simp_all
      · intro hv; refine ⟨![v 0, 0, 0, 0], ?_⟩
        funext i; rw [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
        fin_cases i <;> simp [hv 1 (by decide), hv 2 (by decide), hv 3 (by decide)]
    have hrv2 : ∀ v : Fin 4 → k,
        v ∈ LinearMap.range ((ekedahlOortCanonV k .type1) ^ 2).mulVecLin ↔
        ∀ i : Fin 4, i ≠ 2 → v i = 0 := by
      intro v; rw [hp_1V, LinearMap.mem_range]
      constructor
      · rintro ⟨u, rfl⟩ i hi2
        rw [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
        fin_cases i <;> simp_all
      · intro hv; refine ⟨![0, 0, v 2, 0], ?_⟩
        funext i; rw [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
        fin_cases i <;> simp [hv 0 (by decide), hv 1 (by decide), hv 3 (by decide)]
    refine ⟨⟨hfv, hvf, hrf, hrv, hadj⟩, hpair, hdimF, hdimV,
      coordSub1_finrank 3 _ hcap, coordSub1_finrank 0 _ hrf4, coordSub1_finrank 2 _ hrv2⟩
  · -- Case 3: Supersingular non-superspecial ([2, 1]): ker F = im V = span(e2, e3),
    -- ker V = im F = span(e1, e2), intersection = span(e2).
    have hkerF : ∀ v : Fin 4 → k, v ∈ LinearMap.ker (ekedahlOortCanonF k .type21).mulVecLin ↔
        ∀ i : Fin 4, i ≠ 2 → i ≠ 3 → v i = 0 := fun v ↦ by
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, (canon_mulVec_eval v).2.2.2.2.1]
      refine ⟨fun h i h2 h3 ↦ ?_, fun h ↦ funext fun i ↦ by
        fin_cases i <;> simp [h 0 (by decide) (by decide), h 1 (by decide) (by decide)]⟩
      have hv0 : v 0 = 0 := by simpa using congrFun h 1
      have hv1 : v 1 = 0 := by simpa using congrFun h 2
      fin_cases i <;> first | exact hv0 | exact hv1 | exact absurd rfl h2 | exact absurd rfl h3
    have hkerV : ∀ v : Fin 4 → k, v ∈ LinearMap.ker (ekedahlOortCanonV k .type21).mulVecLin ↔
        ∀ i : Fin 4, i ≠ 1 → i ≠ 2 → v i = 0 := by
      intro v; rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, (canon_mulVec_eval v).2.2.2.2.2.1]
      constructor
      · intro h i h1 h2
        have hv2 := congrFun h 2; have hv3 := congrFun h 3
        simp only [Matrix.cons_val_two, Matrix.cons_val_three, Pi.zero_apply] at hv2 hv3
        fin_cases i <;> simp_all
      · intro h; funext i; fin_cases i <;> simp [h 0 (by decide) (by decide),
          h 3 (by decide) (by decide)]
    have hrf : LinearMap.range (ekedahlOortCanonF k .type21).mulVecLin =
        LinearMap.ker (ekedahlOortCanonV k .type21).mulVecLin := by
      ext v; rw [LinearMap.mem_range, hkerV]
      constructor
      · rintro ⟨u, rfl⟩ i h1 h2
        rw [Matrix.mulVecLin_apply, (canon_mulVec_eval u).2.2.2.2.1]; fin_cases i <;> simp_all
      · intro hv; refine ⟨![v 1, v 2, 0, 0], ?_⟩
        rw [Matrix.mulVecLin_apply, (canon_mulVec_eval _).2.2.2.2.1]
        funext i; fin_cases i <;> simp [hv 0 (by decide) (by decide), hv 3 (by decide) (by decide)]
    have hrv : LinearMap.range (ekedahlOortCanonV k .type21).mulVecLin =
        LinearMap.ker (ekedahlOortCanonF k .type21).mulVecLin := by
      ext v; rw [LinearMap.mem_range, hkerF]
      constructor
      · rintro ⟨u, rfl⟩ i h2 h3
        rw [Matrix.mulVecLin_apply, (canon_mulVec_eval u).2.2.2.2.2.1]; fin_cases i <;> simp_all
      · intro hv; refine ⟨![-v 3, 0, 0, v 2], ?_⟩
        rw [Matrix.mulVecLin_apply, (canon_mulVec_eval _).2.2.2.2.2.1]
        funext i; fin_cases i <;> simp [hv 0 (by decide) (by decide), hv 1 (by decide) (by decide)]
    have hdimF := coordSub2_finrank (by decide : (2 : Fin 4) ≠ 3) _ hkerF
    have hdimV := coordSub2_finrank (by decide : (1 : Fin 4) ≠ 2) _ hkerV
    have hcap : ∀ v : Fin 4 → k,
        v ∈ (LinearMap.ker (ekedahlOortCanonF k .type21).mulVecLin ⊓
          LinearMap.ker (ekedahlOortCanonV k .type21).mulVecLin) ↔
        ∀ i : Fin 4, i ≠ 2 → v i = 0 := by
      intro v; simp only [Submodule.mem_inf, hkerF, hkerV]
      constructor
      · rintro ⟨h1, h2⟩ i hi2
        fin_cases i
        · exact h1 0 (by decide) (by decide)
        · exact h1 1 (by decide) (by decide)
        · exact absurd rfl hi2
        · exact h2 3 (by decide) (by decide)
      · intro h; exact ⟨fun i h2 _ ↦ h i h2, fun i _ h2 ↦ h i h2⟩
    have hrv2 : ∀ v : Fin 4 → k,
        v ∈ LinearMap.range ((ekedahlOortCanonV k .type21) ^ 2).mulVecLin ↔
        ∀ i : Fin 4, i ≠ 2 → v i = 0 := by
      intro v; rw [hp_21V, LinearMap.mem_range]
      constructor
      · rintro ⟨u, rfl⟩ i hi2
        rw [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
        fin_cases i <;> simp_all
      · intro hv; refine ⟨![-v 2, 0, 0, 0], ?_⟩
        funext i; rw [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
        fin_cases i <;> simp [hv 0 (by decide), hv 1 (by decide), hv 3 (by decide)]
    refine ⟨⟨hfv, hvf, hrf, hrv, hadj⟩, hpair, hdimF, hdimV,
      coordSub1_finrank 2 _ hcap,
      by simp [ekedahlOortBT1PRank, hp_21F, ekedahlOortPRank, ekedahlOortElemSeq],
      coordSub1_finrank 2 _ hrv2⟩
  · -- Case 4: Superspecial ([2, 1, 0]): ker F = ker V = im F = im V = span(e2, e3).
    have hkerF : ∀ v : Fin 4 → k, v ∈ LinearMap.ker (ekedahlOortCanonF k .type210).mulVecLin ↔
        ∀ i : Fin 4, i ≠ 2 → i ≠ 3 → v i = 0 := fun v ↦ by
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, (canon_mulVec_eval v).2.2.2.2.2.2.1]
      refine ⟨fun h i h2 h3 ↦ ?_, fun h ↦ funext fun i ↦ by
        fin_cases i <;> simp [h 0 (by decide) (by decide), h 1 (by decide) (by decide)]⟩
      have hv0 : v 0 = 0 := by simpa using congrFun h 2
      have hv1 : v 1 = 0 := by simpa using congrFun h 3
      fin_cases i <;> first | exact hv0 | exact hv1 | exact absurd rfl h2 | exact absurd rfl h3
    have hkerV : ∀ v : Fin 4 → k, v ∈ LinearMap.ker (ekedahlOortCanonV k .type210).mulVecLin ↔
        ∀ i : Fin 4, i ≠ 2 → i ≠ 3 → v i = 0 := by
      intro v; rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, (canon_mulVec_eval v).2.2.2.2.2.2.2]
      constructor
      · intro h i h2 h3
        have hv2 := congrFun h 2; have hv3 := congrFun h 3
        simp only [Matrix.cons_val_two, Matrix.cons_val_three, Pi.zero_apply] at hv2 hv3
        fin_cases i <;> simp_all
      · intro h; funext i; fin_cases i <;> simp [h 0 (by decide) (by decide),
          h 1 (by decide) (by decide)]
    have hrf : LinearMap.range (ekedahlOortCanonF k .type210).mulVecLin =
        LinearMap.ker (ekedahlOortCanonV k .type210).mulVecLin := by
      ext v; rw [LinearMap.mem_range, hkerV]
      constructor
      · rintro ⟨u, rfl⟩ i h2 h3
        rw [Matrix.mulVecLin_apply, (canon_mulVec_eval u).2.2.2.2.2.2.1]; fin_cases i <;> simp_all
      · intro hv; refine ⟨![v 2, v 3, 0, 0], ?_⟩
        rw [Matrix.mulVecLin_apply, (canon_mulVec_eval _).2.2.2.2.2.2.1]
        funext i; fin_cases i <;> simp [hv 0 (by decide) (by decide), hv 1 (by decide) (by decide)]
    have hrv : LinearMap.range (ekedahlOortCanonV k .type210).mulVecLin =
        LinearMap.ker (ekedahlOortCanonF k .type210).mulVecLin := by
      ext v; rw [LinearMap.mem_range, hkerF]
      constructor
      · rintro ⟨u, rfl⟩ i h2 h3
        rw [Matrix.mulVecLin_apply, (canon_mulVec_eval u).2.2.2.2.2.2.2]; fin_cases i <;> simp_all
      · intro hv; refine ⟨![-v 2, -v 3, 0, 0], ?_⟩
        rw [Matrix.mulVecLin_apply, (canon_mulVec_eval _).2.2.2.2.2.2.2]
        funext i; fin_cases i <;> simp [hv 0 (by decide) (by decide), hv 1 (by decide) (by decide)]
    have hdimF := coordSub2_finrank (by decide : (2 : Fin 4) ≠ 3) _ hkerF
    have hdimV := coordSub2_finrank (by decide : (2 : Fin 4) ≠ 3) _ hkerV
    have hkerEq : LinearMap.ker (ekedahlOortCanonF k .type210).mulVecLin =
        LinearMap.ker (ekedahlOortCanonV k .type210).mulVecLin := by
      ext v; rw [hkerF, hkerV]
    refine ⟨⟨hfv, hvf, hrf, hrv, hadj⟩, hpair, hdimF, hdimV, ?_, ?_, ?_⟩
    · rw [ekedahlOortBT1ANumber, hkerEq, inf_idem, hdimV]; decide
    · simp [ekedahlOortBT1PRank, hp_210F, ekedahlOortPRank, ekedahlOortElemSeq]
    · simp [hp_210V, ekedahlOortANumber, ekedahlOortElemSeq]

end SymplecticBT1Modules

/-! ### 4. Closure Relations, Newton Comparison, and Tautological Chow Ring -/

section ClosureNewtonAndChowRing

/-- Bijection identifying the four Ekedahl--Oort strata of $\mathcal{A}_2 \otimes \mathbb{F}_p$
with the four geometric Newton-type strata `NewtonPolyStratum` of `SiegelNewtonPoly`. -/
@[expose]
def ekedahlOortToNewtonStratum : EkedahlOortType → NewtonPolyStratum
  | .empty => .ordinary
  | .type1 => .pRankOne
  | .type21 => .supersingular
  | .type210 => .superspecial

/-- Underlying Newton polygon of each Ekedahl--Oort stratum on
$\mathcal{A}_2 \otimes \mathbb{F}_p$. -/
@[expose]
def ekedahlOortToNewtonPolygon (t : EkedahlOortType) : NewtonPolyPolygon :=
  newtonPolyStratumToPolygon (ekedahlOortToNewtonStratum t)

/-- Dimension rank encoding of the Ekedahl--Oort Zariski closure order
(`[2, 1, 0] < [2, 1] < [1] < ∅`). -/
@[expose]
def ekedahlOortTypeRank : EkedahlOortType → ℕ
  | .type210 => 0
  | .type21 => 1
  | .type1 => 2
  | .empty => 3

instance instLEEkedahlOortType : LE EkedahlOortType where
  le a b := ekedahlOortTypeRank a ≤ ekedahlOortTypeRank b

instance instLTEkedahlOortType : LT EkedahlOortType where
  lt a b := ekedahlOortTypeRank a < ekedahlOortTypeRank b

instance instDecidableLEEOType : DecidableRel ((· ≤ ·) : EkedahlOortType → _ → Prop) :=
  fun a b ↦ inferInstanceAs (Decidable (ekedahlOortTypeRank a ≤ ekedahlOortTypeRank b))

instance instDecidableLTEOType : DecidableRel ((· < ·) : EkedahlOortType → _ → Prop) :=
  fun a b ↦ inferInstanceAs (Decidable (ekedahlOortTypeRank a < ekedahlOortTypeRank b))

instance instLinearOrderEkedahlOortType : LinearOrder EkedahlOortType where
  le_refl a := Nat.le_refl (ekedahlOortTypeRank a)
  le_trans _ _ _ := Nat.le_trans
  lt_iff_le_not_ge a b := lt_iff_le_not_ge (a := ekedahlOortTypeRank a)
  le_antisymm a b hab hba := by
    have heq : ekedahlOortTypeRank a = ekedahlOortTypeRank b := Nat.le_antisymm hab hba
    cases a <;> cases b <;> first | rfl | exact absurd heq (by decide)
  le_total a b := le_total (ekedahlOortTypeRank a) (ekedahlOortTypeRank b)
  toDecidableLE := instDecidableLEEOType
  toDecidableEq := inferInstance
  toDecidableLT := instDecidableLTEOType

/-- Closure-relation and Newton-stratum comparison theorem on
$\mathcal{A}_2 \otimes \mathbb{F}_p$:
(i) Zariski closure forms the linear chain `[2, 1, 0] < [2, 1] < [1] < ∅`;
(ii) `ekedahlOortToNewtonStratum` is an order isomorphism preserving dimension, codimension,
$p$-rank, and $a$-number identically;
(iii) the Ekedahl--Oort stratification strictly refines the Newton polygon stratification: the
ordinary and $p$-rank-$1$ Newton strata each contain a single EO stratum, while the
supersingular Newton stratum splits into the open dense $1$-dimensional stratum `[2, 1]` and
the closed $0$-dimensional superspecial stratum `[2, 1, 0]`. -/
theorem ekedahlOort_closure_and_newton_comparison :
    ((EkedahlOortType.type210 : EkedahlOortType) < .type21 ∧
        (EkedahlOortType.type21 : EkedahlOortType) < .type1 ∧
        (EkedahlOortType.type1 : EkedahlOortType) < .empty) ∧
      (∀ t₁ t₂ : EkedahlOortType,
        t₁ ≤ t₂ ↔ ekedahlOortToNewtonStratum t₁ ≤ ekedahlOortToNewtonStratum t₂) ∧
      (∀ t : EkedahlOortType,
        ekedahlOortDim t = newtonPolyStratumDim (ekedahlOortToNewtonStratum t) ∧
          ekedahlOortCodim t = newtonPolyStratumCodim (ekedahlOortToNewtonStratum t) ∧
          ekedahlOortPRank t = newtonPolyStratumPRank (ekedahlOortToNewtonStratum t) ∧
          ekedahlOortANumber t = newtonPolyStratumANumber (ekedahlOortToNewtonStratum t)) ∧
      (Finset.univ.filter (fun t ↦ ekedahlOortToNewtonPolygon t = .ordinary) = {.empty} ∧
        Finset.univ.filter (fun t ↦ ekedahlOortToNewtonPolygon t = .pRankOne) = {.type1} ∧
        Finset.univ.filter (fun t ↦ ekedahlOortToNewtonPolygon t = .supersingular) =
          {.type21, .type210}) := by
  obtain ⟨_, _, hc0, hc1, hc2, hc3, hd0, hd1, hd2, hd3, hp0, hp1, hp2, hp3, _⟩ :=
    newtonPoly_stratum_invariants_and_codim
  refine ⟨⟨by decide, by decide, by decide⟩, ?_, ?_, ?_⟩
  · intro t₁ t₂; cases t₁ <;> cases t₂ <;> decide
  · intro t
    cases t
    · exact ⟨by rw [ekedahlOortToNewtonStratum, hd0]; decide,
        by rw [ekedahlOortToNewtonStratum, hc0]; decide,
        by rw [ekedahlOortToNewtonStratum, hp0]; decide, rfl⟩
    · exact ⟨by rw [ekedahlOortToNewtonStratum, hd1]; decide,
        by rw [ekedahlOortToNewtonStratum, hc1]; decide,
        by rw [ekedahlOortToNewtonStratum, hp1]; decide, rfl⟩
    · exact ⟨by rw [ekedahlOortToNewtonStratum, hd2]; decide,
        by rw [ekedahlOortToNewtonStratum, hc2]; decide,
        by rw [ekedahlOortToNewtonStratum, hp2]; decide, rfl⟩
    · exact ⟨by rw [ekedahlOortToNewtonStratum, hd3]; decide,
        by rw [ekedahlOortToNewtonStratum, hc3]; decide,
        by rw [ekedahlOortToNewtonStratum, hp3]; decide, rfl⟩
  · exact ⟨by decide, by decide, by decide⟩

/-- Graded tautological Chow ring $R^*(\tilde{\mathcal{A}}_2) \cong
\mathbb{Q}[\lambda_1, \lambda_2]/(\lambda_1^2 - 2\lambda_2, \lambda_2^2)$ with basis
$(1, \lambda_1, \lambda_2, \lambda_1 \lambda_2)$ in codimensions $0, 1, 2, 3$. -/
@[ext]
structure EkedahlOortChow : Type where
  /-- Codimension-$0$ coefficient of $1$. -/
  c0 : ℚ
  /-- Codimension-$1$ coefficient of $\lambda_1$. -/
  c1 : ℚ
  /-- Codimension-$2$ coefficient of $\lambda_2$. -/
  c2 : ℚ
  /-- Codimension-$3$ coefficient of $\lambda_1 \lambda_2$. -/
  c3 : ℚ
  deriving DecidableEq, Repr

instance instZeroEkedahlOortChow : Zero EkedahlOortChow where
  zero := ⟨0, 0, 0, 0⟩

instance instOneEkedahlOortChow : One EkedahlOortChow where
  one := ⟨1, 0, 0, 0⟩

instance instAddEkedahlOortChow : Add EkedahlOortChow where
  add a b := ⟨a.c0 + b.c0, a.c1 + b.c1, a.c2 + b.c2, a.c3 + b.c3⟩

instance instNegEkedahlOortChow : Neg EkedahlOortChow where
  neg a := ⟨-a.c0, -a.c1, -a.c2, -a.c3⟩

instance instSubEkedahlOortChow : Sub EkedahlOortChow where
  sub a b := ⟨a.c0 - b.c0, a.c1 - b.c1, a.c2 - b.c2, a.c3 - b.c3⟩

instance instMulEkedahlOortChow : Mul EkedahlOortChow where
  mul a b :=
    ⟨a.c0 * b.c0,
      a.c0 * b.c1 + a.c1 * b.c0,
      a.c0 * b.c2 + 2 * a.c1 * b.c1 + a.c2 * b.c0,
      a.c0 * b.c3 + a.c1 * b.c2 + a.c2 * b.c1 + a.c3 * b.c0⟩

instance instNatCastEkedahlOortChow : NatCast EkedahlOortChow where
  natCast n := ⟨n, 0, 0, 0⟩

instance instIntCastEkedahlOortChow : IntCast EkedahlOortChow where
  intCast z := ⟨z, 0, 0, 0⟩

private lemma chow_zero_c0 : (0 : EkedahlOortChow).c0 = 0 := rfl
private lemma chow_zero_c1 : (0 : EkedahlOortChow).c1 = 0 := rfl
private lemma chow_zero_c2 : (0 : EkedahlOortChow).c2 = 0 := rfl
private lemma chow_zero_c3 : (0 : EkedahlOortChow).c3 = 0 := rfl
private lemma chow_one_c0 : (1 : EkedahlOortChow).c0 = 1 := rfl
private lemma chow_one_c1 : (1 : EkedahlOortChow).c1 = 0 := rfl
private lemma chow_one_c2 : (1 : EkedahlOortChow).c2 = 0 := rfl
private lemma chow_one_c3 : (1 : EkedahlOortChow).c3 = 0 := rfl
private lemma chow_add_c0 (a b : EkedahlOortChow) : (a + b).c0 = a.c0 + b.c0 := rfl
private lemma chow_add_c1 (a b : EkedahlOortChow) : (a + b).c1 = a.c1 + b.c1 := rfl
private lemma chow_add_c2 (a b : EkedahlOortChow) : (a + b).c2 = a.c2 + b.c2 := rfl
private lemma chow_add_c3 (a b : EkedahlOortChow) : (a + b).c3 = a.c3 + b.c3 := rfl
private lemma chow_sub_c0 (a b : EkedahlOortChow) : (a - b).c0 = a.c0 - b.c0 := rfl
private lemma chow_sub_c1 (a b : EkedahlOortChow) : (a - b).c1 = a.c1 - b.c1 := rfl
private lemma chow_sub_c2 (a b : EkedahlOortChow) : (a - b).c2 = a.c2 - b.c2 := rfl
private lemma chow_sub_c3 (a b : EkedahlOortChow) : (a - b).c3 = a.c3 - b.c3 := rfl
private lemma chow_mul_c0 (a b : EkedahlOortChow) : (a * b).c0 = a.c0 * b.c0 := rfl
private lemma chow_mul_c1 (a b : EkedahlOortChow) : (a * b).c1 = a.c0 * b.c1 + a.c1 * b.c0 := rfl
private lemma chow_mul_c2 (a b : EkedahlOortChow) :
    (a * b).c2 = a.c0 * b.c2 + 2 * a.c1 * b.c1 + a.c2 * b.c0 := rfl
private lemma chow_mul_c3 (a b : EkedahlOortChow) :
    (a * b).c3 = a.c0 * b.c3 + a.c1 * b.c2 + a.c2 * b.c1 + a.c3 * b.c0 := rfl

instance instCommRingEkedahlOortChow : CommRing EkedahlOortChow where
  nsmul := nsmulRec
  zsmul := zsmulRec
  add_assoc a b c := by ext <;> exact add_assoc _ _ _
  zero_add a := by ext <;> exact zero_add _
  add_zero a := by ext <;> exact add_zero _
  add_comm a b := by ext <;> exact add_comm _ _
  neg_add_cancel a := by ext <;> exact neg_add_cancel _
  sub_eq_add_neg a b := by ext <;> exact sub_eq_add_neg _ _
  mul_assoc a b c := by
    ext <;> simp only [chow_mul_c0, chow_mul_c1, chow_mul_c2, chow_mul_c3] <;> ring
  one_mul a := by
    ext <;> simp only [chow_mul_c0, chow_mul_c1, chow_mul_c2, chow_mul_c3,
      chow_one_c0, chow_one_c1, chow_one_c2, chow_one_c3] <;> ring
  mul_one a := by
    ext <;> simp only [chow_mul_c0, chow_mul_c1, chow_mul_c2, chow_mul_c3,
      chow_one_c0, chow_one_c1, chow_one_c2, chow_one_c3] <;> ring
  left_distrib a b c := by
    ext <;> simp only [chow_mul_c0, chow_mul_c1, chow_mul_c2, chow_mul_c3,
      chow_add_c0, chow_add_c1, chow_add_c2, chow_add_c3] <;> ring
  right_distrib a b c := by
    ext <;> simp only [chow_mul_c0, chow_mul_c1, chow_mul_c2, chow_mul_c3,
      chow_add_c0, chow_add_c1, chow_add_c2, chow_add_c3] <;> ring
  zero_mul a := by
    ext <;> simp only [chow_mul_c0, chow_mul_c1, chow_mul_c2, chow_mul_c3,
      chow_zero_c0, chow_zero_c1, chow_zero_c2, chow_zero_c3] <;> ring
  mul_zero a := by
    ext <;> simp only [chow_mul_c0, chow_mul_c1, chow_mul_c2, chow_mul_c3,
      chow_zero_c0, chow_zero_c1, chow_zero_c2, chow_zero_c3] <;> ring
  mul_comm a b := by
    ext <;> simp only [chow_mul_c0, chow_mul_c1, chow_mul_c2, chow_mul_c3] <;> ring
  natCast_zero := by ext <;> exact Nat.cast_zero
  natCast_succ n := by ext <;> first | exact Nat.cast_succ n | exact (add_zero 0).symm
  intCast_ofNat n := by ext <;> first | exact Int.cast_natCast n | rfl
  intCast_negSucc n := by ext <;> first | exact Int.cast_negSucc n | exact neg_zero.symm

/-- Scalar embedding $\mathbb{Q} \hookrightarrow R^*(\tilde{\mathcal{A}}_2)$ into codimension
$0$. -/
@[expose]
def ekedahlOortChowScalar (q : ℚ) : EkedahlOortChow :=
  ⟨q, 0, 0, 0⟩

/-- First Hodge Chern class $\lambda_1 = c_1(\mathbb{E}) \in R^1(\tilde{\mathcal{A}}_2)$. -/
@[expose]
def ekedahlOortLambda1 : EkedahlOortChow :=
  ⟨0, 1, 0, 0⟩

/-- Second Hodge Chern class $\lambda_2 = c_2(\mathbb{E}) \in R^2(\tilde{\mathcal{A}}_2)$. -/
@[expose]
def ekedahlOortLambda2 : EkedahlOortChow :=
  ⟨0, 0, 1, 0⟩

/-- Chern polynomial $c_T(\mathbb{E}) = 1 + \lambda_1 T + \lambda_2 T^2$ of the rank-$2$ Hodge
bundle over $R^*(\tilde{\mathcal{A}}_2)$. -/
@[expose]
noncomputable def ekedahlOortChernE : Polynomial EkedahlOortChow :=
  1 + C ekedahlOortLambda1 * X + C ekedahlOortLambda2 * X ^ 2

/-- Chern polynomial $c_T(\mathbb{E}^\vee) = 1 - \lambda_1 T + \lambda_2 T^2$ of the dual
Hodge bundle. -/
@[expose]
noncomputable def ekedahlOortChernEDual : Polynomial EkedahlOortChow :=
  1 - C ekedahlOortLambda1 * X + C ekedahlOortLambda2 * X ^ 2

/-- Chern polynomial $c_T(\mathbb{E}^{(p)}) = 1 + p \lambda_1 T + p^2 \lambda_2 T^2$ of the
Frobenius-twisted Hodge bundle. -/
@[expose]
noncomputable def ekedahlOortChernEFrob (p : ℚ) : Polynomial EkedahlOortChow :=
  1 + C (ekedahlOortChowScalar p * ekedahlOortLambda1) * X +
    C (ekedahlOortChowScalar (p ^ 2) * ekedahlOortLambda2) * X ^ 2

/-- Hasse invariant divisor class $[h] = (p - 1)\lambda_1 \in R^1(\tilde{\mathcal{A}}_2)$. -/
@[expose]
def ekedahlOortHasseClass (p : ℚ) : EkedahlOortChow :=
  ekedahlOortChowScalar (p - 1) * ekedahlOortLambda1

/-- Fulton--Pragacz Lagrangian degeneracy class $Q_{2, 1}(p) = q_1 q_2 - 2 q_3$ extracted from
the difference Chern series $c_T(\mathbb{E}^\vee) \cdot c_T(\mathbb{E}^{(p)})$. -/
@[expose]
noncomputable def ekedahlOortLagrangianQ21 (p : ℚ) : EkedahlOortChow :=
  let S := ekedahlOortChernEDual * ekedahlOortChernEFrob p
  S.coeff 1 * S.coeff 2 - ekedahlOortChowScalar 2 * S.coeff 3

/-- Ekedahl--van der Geer cycle class $[\overline{\mathcal{Z}_t}] \in R^*(\tilde{\mathcal{A}}_2)$
of each closed Ekedahl--Oort stratum on $\tilde{\mathcal{A}}_2 \otimes \mathbb{F}_p$. -/
@[expose]
def ekedahlOortCycleClass (p : ℚ) : EkedahlOortType → EkedahlOortChow
  | .empty => 1
  | .type1 => ekedahlOortHasseClass p
  | .type21 => ekedahlOortChowScalar ((p - 1) * (p ^ 2 - 1)) * ekedahlOortLambda2
  | .type210 =>
      ekedahlOortChowScalar ((p - 1) * (p ^ 2 + 1)) * (ekedahlOortLambda1 * ekedahlOortLambda2)

/-- Stack degree functional $\int_{\tilde{\mathcal{A}}_2} : R^*(\tilde{\mathcal{A}}_2) \to
\mathbb{Q}$ normalized by $\int_{\tilde{\mathcal{A}}_2} \lambda_1 \lambda_2 = \frac{1}{5760}$. -/
@[expose]
def ekedahlOortDegree (x : EkedahlOortChow) : ℚ :=
  x.c3 / 5760

/-- Codimension-$0$ ordinary cycle class equals $1$. -/
@[simp]
theorem ekedahlOort_cycleClass_empty (p : ℚ) :
    ekedahlOortCycleClass p .empty = 1 :=
  rfl

/-- Top-degree evaluation $\int_{\tilde{\mathcal{A}}_2} \lambda_1 \lambda_2 = \frac{1}{5760}$. -/
@[simp]
theorem ekedahlOort_degree_lambda1_mul_lambda2 :
    ekedahlOortDegree (ekedahlOortLambda1 * ekedahlOortLambda2) = 1 / 5760 := by
  change (0 * 0 + 1 * 1 + 0 * 0 + 0 * 0 : ℚ) / 5760 = 1 / 5760
  norm_num

/-- Fundamental tautological relations in $R^*(\tilde{\mathcal{A}}_2)$:
$\lambda_1^2 = 2\lambda_2$, $\lambda_2^2 = 0$, $\lambda_1^3 = 2\lambda_1 \lambda_2$, and
Mumford's Chern-polynomial relation $c_T(\mathbb{E}) \cdot c_T(\mathbb{E}^\vee) = 1$. -/
theorem ekedahlOort_chow_lambda_relations :
    ekedahlOortLambda1 ^ 2 = ekedahlOortChowScalar 2 * ekedahlOortLambda2 ∧
      ekedahlOortLambda2 ^ 2 = 0 ∧
      ekedahlOortLambda1 ^ 3 = ekedahlOortChowScalar 2 * (ekedahlOortLambda1 * ekedahlOortLambda2) ∧
      ekedahlOortChernE * ekedahlOortChernEDual = 1 := by
  have h1 : ekedahlOortLambda1 ^ 2 = ekedahlOortChowScalar 2 * ekedahlOortLambda2 := by
    rw [sq]; ext <;> simp only [chow_mul_c0, chow_mul_c1, chow_mul_c2, chow_mul_c3,
      ekedahlOortLambda1, ekedahlOortLambda2, ekedahlOortChowScalar] <;> norm_num
  have h2 : ekedahlOortLambda2 ^ 2 = 0 := by
    rw [sq]; ext <;> simp only [chow_mul_c0, chow_mul_c1, chow_mul_c2, chow_mul_c3,
      chow_zero_c0, chow_zero_c1, chow_zero_c2, chow_zero_c3, ekedahlOortLambda2] <;> norm_num
  have h3 : ekedahlOortLambda1 ^ 3 =
      ekedahlOortChowScalar 2 * (ekedahlOortLambda1 * ekedahlOortLambda2) := by
    rw [pow_succ, h1]; ext <;> simp only [chow_mul_c0, chow_mul_c1, chow_mul_c2, chow_mul_c3,
      ekedahlOortLambda1, ekedahlOortLambda2, ekedahlOortChowScalar] <;> norm_num
  have h4 : ekedahlOortChernE * ekedahlOortChernEDual = 1 := by
    rw [ekedahlOortChernE, ekedahlOortChernEDual]
    have h2c : (2 : EkedahlOortChow) = ekedahlOortChowScalar 2 := by
      have htwo : (2 : EkedahlOortChow) = (1 : EkedahlOortChow) + 1 := one_add_one_eq_two.symm
      rw [htwo]; ext <;> simp only [chow_add_c0, chow_add_c1, chow_add_c2, chow_add_c3,
        chow_one_c0, chow_one_c1, chow_one_c2, chow_one_c3, ekedahlOortChowScalar] <;> norm_num
    have hexp : (1 + C ekedahlOortLambda1 * X + C ekedahlOortLambda2 * X ^ 2) *
        (1 - C ekedahlOortLambda1 * X + C ekedahlOortLambda2 * X ^ 2) =
        1 + C (ekedahlOortChowScalar 2 * ekedahlOortLambda2 - ekedahlOortLambda1 ^ 2) * X ^ 2 +
          C (ekedahlOortLambda2 ^ 2) * X ^ 4 := by
      rw [← h2c, map_sub, map_mul, map_pow, map_pow, map_ofNat]; ring
    rw [hexp, h1, sub_self, h2, map_zero, zero_mul, add_zero, zero_mul, add_zero]
  exact ⟨h1, h2, h3, h4⟩

private lemma poly_cubic_coeffs {R : Type*} [CommRing R] (a b c : R) :
    (1 + C a * X + C b * X ^ 2 + C c * X ^ 3).coeff 1 = a ∧
      (1 + C a * X + C b * X ^ 2 + C c * X ^ 3).coeff 2 = b ∧
      (1 + C a * X + C b * X ^ 2 + C c * X ^ 3).coeff 3 = c := by
  refine ⟨by simp [Polynomial.coeff_one], by simp [Polynomial.coeff_one],
    by simp [Polynomial.coeff_one]⟩

/-- Ekedahl--van der Geer Chow-ring cycle-class theorem and superspecial mass formula on
$\tilde{\mathcal{A}}_2 \otimes \mathbb{F}_p$:
(i) the Hasse invariant class $[h] = (p - 1)\lambda_1$ is the $p$-rank $\le 1$ cycle class;
(ii) the supersingular cycle class satisfies
$[Z_{[2, 1]}] = (p - 1)(p^2 - 1)\lambda_2 = \frac{1}{2}(p - 1)(p^2 - 1)\lambda_1^2$;
(iii) the Fulton--Pragacz Lagrangian degeneracy class $Q_{2, 1}(p) = q_1 q_2 - 2 q_3$ of
$c_T(\mathbb{E}^\vee) c_T(\mathbb{E}^{(p)})$ equals the superspecial cycle class
$[Z_{[2, 1, 0]}] = (p - 1)(p^2 + 1)\lambda_1 \lambda_2$;
(iv) stack degrees recover $\int \lambda_1^3 = \frac{1}{2880}$ and the Ekedahl--Katsura--Oort
superspecial mass $\int [Z_{[2, 1, 0]}] = \frac{(p - 1)(p^2 + 1)}{5760}$. -/
theorem ekedahlOort_chow_and_cycle_classes (p : ℚ) :
    ekedahlOortCycleClass p .type1 = ekedahlOortHasseClass p ∧
      ekedahlOortCycleClass p .type21 =
        ekedahlOortChowScalar ((p - 1) * (p ^ 2 - 1) / 2) * ekedahlOortLambda1 ^ 2 ∧
      ekedahlOortLagrangianQ21 p = ekedahlOortCycleClass p .type210 ∧
      ekedahlOortDegree (ekedahlOortLambda1 ^ 3) = 1 / 2880 ∧
      ekedahlOortDegree (ekedahlOortCycleClass p .type210) = (p - 1) * (p ^ 2 + 1) / 5760 := by
  have hS : ekedahlOortChernEDual * ekedahlOortChernEFrob p =
      1 + C (ekedahlOortChowScalar (p - 1) * ekedahlOortLambda1) * X +
        C (ekedahlOortChowScalar ((p - 1) ^ 2) * ekedahlOortLambda2) * X ^ 2 +
        C (ekedahlOortChowScalar (-p * (p - 1)) * (ekedahlOortLambda1 * ekedahlOortLambda2)) *
          X ^ 3 := by
    rw [ekedahlOortChernEDual, ekedahlOortChernEFrob]
    have hcoeff1 : ekedahlOortChowScalar p * ekedahlOortLambda1 - ekedahlOortLambda1 =
        ekedahlOortChowScalar (p - 1) * ekedahlOortLambda1 := by
      ext <;> simp only [chow_sub_c0, chow_sub_c1, chow_sub_c2, chow_sub_c3,
        chow_mul_c0, chow_mul_c1, chow_mul_c2, chow_mul_c3,
        ekedahlOortChowScalar, ekedahlOortLambda1] <;> ring
    have hcoeff2 : ekedahlOortChowScalar (p ^ 2) * ekedahlOortLambda2 -
        ekedahlOortLambda1 * (ekedahlOortChowScalar p * ekedahlOortLambda1) +
        ekedahlOortLambda2 = ekedahlOortChowScalar ((p - 1) ^ 2) * ekedahlOortLambda2 := by
      ext <;> simp only [chow_add_c0, chow_add_c1, chow_add_c2, chow_add_c3,
        chow_sub_c0, chow_sub_c1, chow_sub_c2, chow_sub_c3,
        chow_mul_c0, chow_mul_c1, chow_mul_c2, chow_mul_c3,
        ekedahlOortChowScalar, ekedahlOortLambda1, ekedahlOortLambda2] <;> ring
    have hcoeff3 : ekedahlOortLambda2 * (ekedahlOortChowScalar p * ekedahlOortLambda1) -
        ekedahlOortLambda1 * (ekedahlOortChowScalar (p ^ 2) * ekedahlOortLambda2) =
        ekedahlOortChowScalar (-p * (p - 1)) * (ekedahlOortLambda1 * ekedahlOortLambda2) := by
      ext <;> simp only [chow_sub_c0, chow_sub_c1, chow_sub_c2, chow_sub_c3,
        chow_mul_c0, chow_mul_c1, chow_mul_c2, chow_mul_c3,
        ekedahlOortChowScalar, ekedahlOortLambda1, ekedahlOortLambda2] <;> ring
    have hcoeff4 : ekedahlOortLambda2 * (ekedahlOortChowScalar (p ^ 2) * ekedahlOortLambda2) =
        0 := by
      ext <;> simp only [chow_mul_c0, chow_mul_c1, chow_mul_c2, chow_mul_c3,
        chow_zero_c0, chow_zero_c1, chow_zero_c2, chow_zero_c3,
        ekedahlOortChowScalar, ekedahlOortLambda2] <;> ring
    calc
      (1 - C ekedahlOortLambda1 * X + C ekedahlOortLambda2 * X ^ 2) *
          (1 + C (ekedahlOortChowScalar p * ekedahlOortLambda1) * X +
            C (ekedahlOortChowScalar (p ^ 2) * ekedahlOortLambda2) * X ^ 2)
        = 1 + C (ekedahlOortChowScalar p * ekedahlOortLambda1 - ekedahlOortLambda1) * X +
            C (ekedahlOortChowScalar (p ^ 2) * ekedahlOortLambda2 -
              ekedahlOortLambda1 * (ekedahlOortChowScalar p * ekedahlOortLambda1) +
              ekedahlOortLambda2) * X ^ 2 +
            C (ekedahlOortLambda2 * (ekedahlOortChowScalar p * ekedahlOortLambda1) -
              ekedahlOortLambda1 * (ekedahlOortChowScalar (p ^ 2) * ekedahlOortLambda2)) * X ^ 3 +
            C (ekedahlOortLambda2 * (ekedahlOortChowScalar (p ^ 2) * ekedahlOortLambda2)) *
              X ^ 4 := by
          simp only [map_add, map_sub, map_mul]; ring
      _ = _ := by rw [hcoeff1, hcoeff2, hcoeff3, hcoeff4, map_zero, zero_mul, add_zero]
  have hQ : ekedahlOortLagrangianQ21 p = ekedahlOortCycleClass p .type210 := by
    unfold ekedahlOortLagrangianQ21
    dsimp only
    rw [hS]
    obtain ⟨hc1, hc2, hc3⟩ := poly_cubic_coeffs
      (ekedahlOortChowScalar (p - 1) * ekedahlOortLambda1)
      (ekedahlOortChowScalar ((p - 1) ^ 2) * ekedahlOortLambda2)
      (ekedahlOortChowScalar (-p * (p - 1)) * (ekedahlOortLambda1 * ekedahlOortLambda2))
    rw [hc1, hc2, hc3]
    ext <;> simp only [chow_sub_c0, chow_sub_c1, chow_sub_c2, chow_sub_c3,
      chow_mul_c0, chow_mul_c1, chow_mul_c2, chow_mul_c3, ekedahlOortCycleClass,
      ekedahlOortChowScalar, ekedahlOortLambda1, ekedahlOortLambda2] <;> ring
  refine ⟨rfl, ?_, hQ, ?_, ?_⟩
  · rw [ekedahlOort_chow_lambda_relations.1]
    ext <;> simp only [chow_mul_c0, chow_mul_c1, chow_mul_c2, chow_mul_c3, ekedahlOortCycleClass,
      ekedahlOortChowScalar, ekedahlOortLambda2] <;> ring
  · rw [ekedahlOort_chow_lambda_relations.2.2.1]
    simp only [ekedahlOortDegree, chow_mul_c0, chow_mul_c1, chow_mul_c2, chow_mul_c3,
      ekedahlOortChowScalar, ekedahlOortLambda1, ekedahlOortLambda2]
    norm_num
  · simp only [ekedahlOortDegree, ekedahlOortCycleClass, chow_mul_c0, chow_mul_c1, chow_mul_c2,
      chow_mul_c3, ekedahlOortChowScalar, ekedahlOortLambda1, ekedahlOortLambda2]
    ring

end ClosureNewtonAndChowRing

/-! ### 5. Ground Realizations ($p = 2, 3, 5, 7$) and Sharpness Suite -/

section GroundRealizationsAndSharpness

/-- Ground realizations at $p \in \{2, 3, 5, 7\}$ and every prime finite field $\mathbb{F}_p$:
exact Ekedahl--Katsura--Oort superspecial masses $\frac{1}{1152}$ ($p = 2$), $\frac{1}{288}$
($p = 3$), $\frac{13}{720} = \frac{1}{72} + \frac{1}{240}$ ($p = 5$), and $\frac{5}{96}$
($p = 7$), together with concrete symplectic $BT_1$ realizations of all four Ekedahl--Oort
strata over $\mathbb{F}_p = \mathrm{ZMod}\,p$ for every prime $p$. -/
theorem ekedahlOort_ground_realizations_primes (p : ℕ) [Fact p.Prime] :
    ekedahlOortDegree (ekedahlOortCycleClass 2 .type210) = 1 / 1152 ∧
      ekedahlOortDegree (ekedahlOortCycleClass 3 .type210) = 1 / 288 ∧
      ekedahlOortDegree (ekedahlOortCycleClass 5 .type210) = 1 / 72 + 1 / 240 ∧
      ekedahlOortDegree (ekedahlOortCycleClass 7 .type210) = 5 / 96 ∧
      (∀ t : EkedahlOortType,
        EkedahlOortIsSympBT1 (ekedahlOortCanonF (ZMod p) t) (ekedahlOortCanonV (ZMod p) t)) := by
  refine ⟨by rw [(ekedahlOort_chow_and_cycle_classes 2).2.2.2.2]; norm_num,
    by rw [(ekedahlOort_chow_and_cycle_classes 3).2.2.2.2]; norm_num,
    by rw [(ekedahlOort_chow_and_cycle_classes 5).2.2.2.2]; norm_num,
    by rw [(ekedahlOort_chow_and_cycle_classes 7).2.2.2.2]; norm_num,
    fun t ↦ (ekedahlOort_canonBT1_axioms_and_invariants (ZMod p) t).1⟩

/-- Four-way sharpness obstructions for the Ekedahl--Oort theory on
$\mathcal{A}_2 \otimes \mathbb{F}_p$:
(i) all four non-final elements of $W(\mathrm{Sp}_4)$ ($s_1$, $s_2 s_1$, $s_1 s_2 s_1$, $w_0$)
belong to $W(\mathrm{Sp}_4)$ yet fail `EkedahlOortIsFinal`;
(ii) the zero pair $(0, 0)$ satisfies $FV = VF = 0$ and symplectic adjointness yet fails
$BT_1$ exactness $\mathrm{im}\,F = \ker V$;
(iii) the asymmetric diagonal pair $(\mathrm{diag}(1, 0, 0, 0), \mathrm{diag}(0, 1, 1, 1))$
satisfies $FV = VF = 0$ yet violates symplectic adjointness $F^{\mathsf{T}} J_4 = J_4 V$;
(iv) at $p = 1$, all positive-codimension Ekedahl--Oort cycle classes and the superspecial
mass collapse identically to $0$. -/
theorem ekedahlOort_sharpness_suite (k : Type*) [Field k] :
    (EkedahlOortIsSympWeyl ekedahlOortS1 ∧ ¬ EkedahlOortIsFinal ekedahlOortS1 ∧
        EkedahlOortIsSympWeyl (ekedahlOortS2 * ekedahlOortS1) ∧
        ¬ EkedahlOortIsFinal (ekedahlOortS2 * ekedahlOortS1) ∧
        EkedahlOortIsSympWeyl ((ekedahlOortS1 * ekedahlOortS2) ^ 2) ∧
        ¬ EkedahlOortIsFinal ((ekedahlOortS1 * ekedahlOortS2) ^ 2)) ∧
      ¬ EkedahlOortIsSympBT1 (0 : Matrix (Fin 4) (Fin 4) k) 0 ∧
      ¬ EkedahlOortIsSympBT1
          (Matrix.diagonal (![1, 0, 0, 0] : Fin 4 → k))
          (Matrix.diagonal (![0, 1, 1, 1] : Fin 4 → k)) ∧
      (ekedahlOortCycleClass 1 .type1 = 0 ∧
        ekedahlOortCycleClass 1 .type21 = 0 ∧
        ekedahlOortCycleClass 1 .type210 = 0 ∧
        ekedahlOortDegree (ekedahlOortCycleClass 1 .type210) = 0) := by
  refine ⟨by decide, ?_, ?_, ?_⟩
  · intro h
    have hmem : (fun _ : Fin 4 ↦ (1 : k)) ∈
        LinearMap.ker (0 : Matrix (Fin 4) (Fin 4) k).mulVecLin := by simp
    rw [← h.2.2.1] at hmem
    obtain ⟨u, hu⟩ := hmem
    have h0 := congrFun hu 0
    simp at h0
  · intro h
    have hadj := congrFun (congrFun h.2.2.2.2 1) 3
    simp [Matrix.mul_apply, Fin.sum_univ_four, ekedahlOortSympJ] at hadj
  · refine ⟨?_, ?_, ?_, by rw [(ekedahlOort_chow_and_cycle_classes 1).2.2.2.2]; norm_num⟩ <;>
      (ext <;> simp only [chow_mul_c0, chow_mul_c1, chow_mul_c2, chow_mul_c3,
        chow_zero_c0, chow_zero_c1, chow_zero_c2, chow_zero_c3, ekedahlOortCycleClass,
        ekedahlOortHasseClass, ekedahlOortChowScalar, ekedahlOortLambda1,
        ekedahlOortLambda2] <;> norm_num)

end GroundRealizationsAndSharpness

end PaperLib.NumberTheory.Automorphic.SiegelThreefold
