module

public import PaperLib.Meta.Megatheorem
public import PaperLib.Order.Extension.SelectionComplexity

/-!
# Exact Selection Comparison Lower Bounds of Dörrer et al. (SEA 2025)

This pillar module declares the three atomic peer-reviewed published lower-bound megatheorems on
worst-case selection complexity $V_i(P)$ established by J. Dörrer, K. Gendle, J. Betz,
J. von Smercek, A. Steding, and F. Stober (*23rd International Symposium on Experimental Algorithms
(SEA 2025)*, LIPIcs vol. 338, pp. 16:1--16:15, 2025, DOI `10.4230/LIPIcs.SEA.2025.16`, Table 3),
together with their `@[megatheorem_corollary]` consequences for $V_i(n)$ and unmarked base-case and
hypothesis-sharpness theorems proved under standard Lean axioms:

1. **Canonical `megatheorem` lower bounds on 15- and 16-element antichain posets**:
   - `PaperLib.Order.doerrer_et_al_posetSelectionComplexity_sixteen_seven`:
     $28 \le V_7(P)$ for $|P| = 16$.
   - `PaperLib.Order.doerrer_et_al_posetSelectionComplexity_fifteen_eight`:
     $27 \le V_8(P)$ for $|P| = 15$.
   - `PaperLib.Order.doerrer_et_al_posetSelectionComplexity_sixteen_five`:
     $26 \le V_5(P)$ for $|P| = 16$.
2. **`@[megatheorem_corollary]` unstructured selection bounds and dual ranks**:
   - `PaperLib.Order.selectionComplexity_sixteen_seven_ge` ($28 \le V_7(16)$) and
     `PaperLib.Order.selectionComplexity_sixteen_ten_ge` ($28 \le V_{10}(16)$).
   - `PaperLib.Order.selectionComplexity_fifteen_eight_ge` ($27 \le V_8(15)$).
   - `PaperLib.Order.selectionComplexity_sixteen_five_ge` ($26 \le V_5(16)$) and
     `PaperLib.Order.selectionComplexity_sixteen_twelve_ge` ($26 \le V_{12}(16)$).
3. **Unmarked base cases and hypothesis-sharpness counterexamples under standard Lean axioms**:
   - `PaperLib.Order.selectionComplexity_sixteen_one` ($V_1(16) = 15$) and
     `PaperLib.Order.selectionComplexity_fifteen_one` ($V_1(15) = 14$).
   - `PaperLib.Order.posetSelectionComplexity_fin_sixteen_seven`: dropping `IsAntichain` on the
     16-element chain `Fin 16` collapses $V_7(\mathrm{Fin}\,16) = 0 < 28$.
   - `PaperLib.Order.selectionComplexity_seven_seven`: dropping `Fintype.card α = 16` to $n = 7$
     on an antichain yields $V_7(7) = 6 < 28$.

## Main declarations

- `PaperLib.Order.doerrer_et_al_posetSelectionComplexity_sixteen_seven` (`megatheorem`)
- `PaperLib.Order.doerrer_et_al_posetSelectionComplexity_fifteen_eight` (`megatheorem`)
- `PaperLib.Order.doerrer_et_al_posetSelectionComplexity_sixteen_five` (`megatheorem`)
- `PaperLib.Order.selectionComplexity_sixteen_seven_ge`,
  `PaperLib.Order.selectionComplexity_sixteen_ten_ge`,
  `PaperLib.Order.selectionComplexity_fifteen_eight_ge`,
  `PaperLib.Order.selectionComplexity_sixteen_five_ge`,
  `PaperLib.Order.selectionComplexity_sixteen_twelve_ge` (`@[megatheorem_corollary]`)
- `PaperLib.Order.selectionComplexity_sixteen_one`,
  `PaperLib.Order.selectionComplexity_fifteen_one`,
  `PaperLib.Order.posetSelectionComplexity_fin_sixteen_seven`,
  `PaperLib.Order.selectionComplexity_seven_seven` (proved under standard Lean axioms)
-/

public section

universe u

namespace PaperLib.Order

open _root_.Order

/-- **Dörrer et al. (SEA 2025) lower bound for $V_7(16)$** (J. Dörrer, K. Gendle, J. Betz,
J. von Smercek, A. Steding, and F. Stober, *23rd International Symposium on Experimental Algorithms
(SEA 2025)*, LIPIcs vol. 338, pp. 16:1--16:15, Table 3): on every finite 16-element partially
ordered set $(\alpha, P)$ whose carrier is an antichain, selecting the 7th smallest element requires
at least 28 comparisons in the worst case ($28 \le V_7(P)$). -/
megatheorem doerrer_et_al_posetSelectionComplexity_sixteen_seven {α : Type u} [Fintype α]
    (P : PartialOrder α) (hanti : IsAntichain P.le Set.univ) (hcard : Fintype.card α = 16) :
    28 ≤ posetSelectionComplexity P 7

/-- **Dörrer et al. (SEA 2025) lower bound for $V_8(15)$** (J. Dörrer, K. Gendle, J. Betz,
J. von Smercek, A. Steding, and F. Stober, *23rd International Symposium on Experimental Algorithms
(SEA 2025)*, LIPIcs vol. 338, pp. 16:1--16:15, Table 3): on every finite 15-element partially
ordered set $(\alpha, P)$ whose carrier is an antichain, selecting the median (8th smallest element)
requires at least 27 comparisons in the worst case ($27 \le V_8(P)$). -/
megatheorem doerrer_et_al_posetSelectionComplexity_fifteen_eight {α : Type u} [Fintype α]
    (P : PartialOrder α) (hanti : IsAntichain P.le Set.univ) (hcard : Fintype.card α = 15) :
    27 ≤ posetSelectionComplexity P 8

/-- **Dörrer et al. (SEA 2025) lower bound for $V_5(16)$** (J. Dörrer, K. Gendle, J. Betz,
J. von Smercek, A. Steding, and F. Stober, *23rd International Symposium on Experimental Algorithms
(SEA 2025)*, LIPIcs vol. 338, pp. 16:1--16:15, Table 3): on every finite 16-element partially
ordered set $(\alpha, P)$ whose carrier is an antichain, selecting the 5th smallest element requires
at least 26 comparisons in the worst case ($26 \le V_5(P)$). -/
megatheorem doerrer_et_al_posetSelectionComplexity_sixteen_five {α : Type u} [Fintype α]
    (P : PartialOrder α) (hanti : IsAntichain P.le Set.univ) (hcard : Fintype.card α = 16) :
    26 ≤ posetSelectionComplexity P 5

/-- Selecting the 7th smallest of 16 unstructured elements requires at least 28 comparisons. -/
@[megatheorem_corollary]
theorem selectionComplexity_sixteen_seven_ge : 28 ≤ selectionComplexity 16 7 :=
  doerrer_et_al_posetSelectionComplexity_sixteen_seven (discretePartialOrder (Fin 16))
    (isAntichain_univ_discretePartialOrder (Fin 16)) (Fintype.card_fin 16)

/-- By rank duality $V_{10}(16) = V_7(16)$, selecting the 10th smallest of 16 unstructured elements
requires at least 28 comparisons. -/
@[megatheorem_corollary]
theorem selectionComplexity_sixteen_ten_ge : 28 ≤ selectionComplexity 16 10 := by
  have hsymm : selectionComplexity 16 7 = selectionComplexity 16 10 :=
    selectionComplexity_symm (by omega) (by omega)
  exact hsymm ▸ selectionComplexity_sixteen_seven_ge

/-- Selecting the median (8th smallest) of 15 unstructured elements requires at least 27
comparisons. -/
@[megatheorem_corollary]
theorem selectionComplexity_fifteen_eight_ge : 27 ≤ selectionComplexity 15 8 :=
  doerrer_et_al_posetSelectionComplexity_fifteen_eight (discretePartialOrder (Fin 15))
    (isAntichain_univ_discretePartialOrder (Fin 15)) (Fintype.card_fin 15)

/-- Selecting the 5th smallest of 16 unstructured elements requires at least 26 comparisons. -/
@[megatheorem_corollary]
theorem selectionComplexity_sixteen_five_ge : 26 ≤ selectionComplexity 16 5 :=
  doerrer_et_al_posetSelectionComplexity_sixteen_five (discretePartialOrder (Fin 16))
    (isAntichain_univ_discretePartialOrder (Fin 16)) (Fintype.card_fin 16)

/-- By rank duality $V_{12}(16) = V_5(16)$, selecting the 12th smallest of 16 unstructured elements
requires at least 26 comparisons. -/
@[megatheorem_corollary]
theorem selectionComplexity_sixteen_twelve_ge : 26 ≤ selectionComplexity 16 12 := by
  have hsymm : selectionComplexity 16 5 = selectionComplexity 16 12 :=
    selectionComplexity_symm (by omega) (by omega)
  exact hsymm ▸ selectionComplexity_sixteen_five_ge

/-- Unconditional minimum-selection base case on 16 elements (proved under standard Lean axioms):
$V_1(16) = 15$. -/
theorem selectionComplexity_sixteen_one : selectionComplexity 16 1 = 15 :=
  selectionComplexity_one (by omega)

/-- Unconditional minimum-selection base case on 15 elements (proved under standard Lean axioms):
$V_1(15) = 14$. -/
theorem selectionComplexity_fifteen_one : selectionComplexity 15 1 = 14 :=
  selectionComplexity_one (by omega)

/-- Hypothesis-sharpness counterexample (proved under standard Lean axioms): dropping the antichain
hypothesis `IsAntichain P.le Set.univ` on a 16-element poset allows the standard chain `Fin 16`, on
which selecting rank 7 requires $0 < 28$ comparisons. -/
theorem posetSelectionComplexity_fin_sixteen_seven :
    posetSelectionComplexity (inferInstance : PartialOrder (Fin 16)) 7 = 0 :=
  posetSelectionComplexity_of_linearOrder 7

/-- Hypothesis-sharpness counterexample (proved under standard Lean axioms): dropping the
cardinality hypothesis `Fintype.card α = 16` while keeping `IsAntichain` and rank $i = 7$ allows a
7-element antichain, on which $V_7(7) = 6 < 28$. -/
theorem selectionComplexity_seven_seven : selectionComplexity 7 7 = 6 :=
  selectionComplexity_self (by omega)

end PaperLib.Order
