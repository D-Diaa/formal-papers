module

public import PaperLib.KnotTheory.FloerHomology.GradedPolynomialTorsion
public import PaperLib.KnotTheory.FloerHomology.GridConcordance

import PaperLib.KnotTheory.FloerHomology.CrossingChangeHomotopy
import Mathlib.Algebra.Field.ZMod
import TauCeti.KnotTheory.Grid.CrossingChange.Tau
import TauCeti.KnotTheory.Grid.Unknot.Homology

/-!
# Grid Crossing-Change Homotopies, the Milnor Unknotting Formula, and Torsion-Order Bounds

In combinatorial knot Floer homology (Ozsváth--Stipsicz--Szabó, *Grid Homology for Knots and
Links*, Chapter 6; Sarkar 2011; Alishahi--Eftekhary 2020), exchanging two cyclically adjacent
interleaving columns of a grid diagram `G` realizes a crossing change on the presented link. The
pentagon-counting commutation maps `Φ : GC⁻(G) → GC⁻(G')` and `Ψ : GC⁻(G') → GC⁻(G)` turning in
rows `G.O a` and `G.X b` satisfy the hexagon chain-homotopy identities `∂H + H∂ = V_b + ΨΦ` and
`∂'H' + H'∂' = V_a + ΦΨ`, proved unconditionally under standard Lean axioms in
`PaperLib.Topology.FloerKnotHomology.CrossingChangeHomotopy`.

This entire module is proved in **proved under standard Lean axioms** (including Milnor's
unknotting formula on grid
links, exact Gordian distances between `(2, 2k + 1)` torus knots, and the Alishahi--Eftekhary
torsion-order bounds) across two layers:

1. **Knot-level torsion order, homotopy algebra, witnesses, and sharpness**:
   - Knot-level polynomial torsion order `TauCeti.GridLink.IsKnot.torsionOrder`, its evaluation on
     presenting diagrams, its vanishing on every standard unknot grid and on `GridLink.unknot`,
     and its invariance under diagonal reflection.
   - Homotopy-to-`HasMutualXPowMaps` bridge turning the two crossing-change chain homotopies into
     mutual `U¹`-intertwining maps on `GH⁻` and into the Lipschitz torsion-order bound
     `|t_K(G) - t_K(G')| ≤ 1`, together with the walk-induction principle bounding any
     `1`-Lipschitz knot invariant by `GridLink.gordianEdist`.
   - Concrete base-case witnesses on the unknot and trefoil, plus sharpness counterexamples
     showing that the orientation condition `G.O a ∈ G.columnArc b` is sharp for the one-sided
     inequality `τ(G') ≤ τ(G)` and that non-interleaving column commutations yield exact equality
     (`HasMutualXPowMaps K _ _ 0`).
2. **Unconditional consequences of `TauCeti.GridDiagram.crossingChange_homotopy`**:
   - Diagram- and link-level crossing-change bounds for `τ`, mutual `U¹`-intertwining maps, and
     polynomial torsion order `t_K`, across both column and row cross-commutations.
   - Gordian-distance and unknotting-number lower bounds `|τ(L) - τ(L')| ≤ d_G(L, L')`,
     `|τ(L)| ≤ u(L)`, `|t_K(L) - t_K(L')| ≤ d_G(L, L')`, and `t_K(L) ≤ u(L)`.
   - Exact **Milnor unknotting formula** `u(T_{p+1, q+1}) = p q / 2` for all coprime `p + 1, q + 1`,
     specialized to `(2, 2k + 1)` torus knots (`u = k`) and the `(3, 4)` torus knot (`u = 3`), and
     the exact Gordian distance `d_G(T_{2, 2k + 1}, T_{2, 2m + 1}) = |k - m|`.
   - Non-torsion persistence: every knot grid diagram with finite unknotting number has
     non-torsion unblocked grid homology `GH⁻(G; K)`.

## Main declarations

* `TauCeti.GridLink.IsKnot.torsionOrder`, `TauCeti.GridLink.IsKnot.torsionOrder_toGridLink`,
  `TauCeti.GridDiagram.IsKnot.torsionOrder_unknot`, `TauCeti.GridLink.IsKnot.torsionOrder_unknot`,
  `TauCeti.GridDiagram.IsKnot.torsionOrder_transpose`,
  `TauCeti.GridLink.IsKnot.torsionOrder_transpose`: knot-level polynomial torsion order, exact
  vanishing on unknots, and diagonal-reflection invariance.
* `TauCeti.GridDiagram.IsKnot.hasMutualXPowMaps_swapColumns_one_of_homotopy`,
  `TauCeti.GridDiagram.IsKnot.abs_torsionOrder_swapColumns_sub_le_one_of_homotopy`,
  `TauCeti.GridLink.natAbs_sub_le_gordianEdist_of_isCrossingChange`: algebraic bridge from chain
  homotopies to `Module.HasMutualXPowMaps`, torsion-order Lipschitz bounds, and Gordian distance
  bounds.
* `TauCeti.GridLink.unknot_crossingChange_base_witness`,
  `TauCeti.GridLink.trefoil_crossingChange_base_witness`,
  `TauCeti.GridDiagram.crossingChange_sharpness_reverse_order`,
  `TauCeti.GridDiagram.IsKnot.crossingChange_sharpness_non_interleaving`: base-case witnesses and
  hypothesis-sharpness counterexamples.
* `TauCeti.GridDiagram.IsKnot.tau_swapColumns_mem_Icc`,
  `TauCeti.GridDiagram.IsKnot.abs_tau_swapColumns_sub_le_one`,
  `TauCeti.GridDiagram.IsKnot.hasMutualXPowMaps_swapColumns_one`,
  `TauCeti.GridDiagram.IsKnot.abs_torsionOrder_swapColumns_sub_le_one`,
  `TauCeti.GridLink.IsKnot.abs_tau_sub_le_one_of_isCrossingChange`,
  `TauCeti.GridLink.IsKnot.abs_tau_sub_le_gordianEdist`,
  `TauCeti.GridLink.IsKnot.natAbs_tau_le_unknottingNumber_grid_crossing_change`,
  `TauCeti.GridLink.unknottingNumber_toGridLink_torusLink`,
  `TauCeti.GridLink.unknottingNumber_toGridLink_torusLink_one_two_mul`,
  `TauCeti.GridLink.unknottingNumber_toGridLink_torusLink_two_three`,
  `TauCeti.GridLink.gordianEdist_toGridLink_torusLink_one_two_mul`,
  `TauCeti.GridLink.IsKnot.abs_torsionOrder_sub_le_one_of_isCrossingChange`,
  `TauCeti.GridLink.IsKnot.abs_torsionOrder_sub_le_gordianEdist`,
  `TauCeti.GridLink.IsKnot.torsionOrder_le_unknottingNumber`,
  `TauCeti.GridDiagram.IsKnot.not_isTorsion_unblockedHomology_of_unknottingNumber_ne_top`:
  unconditional consequences under standard Lean axioms of
  `TauCeti.GridDiagram.crossingChange_homotopy`.
-/

public section

open MvPolynomial Polynomial

namespace TauCeti

/-! ### Part 1: Knot-level torsion order, homotopy algebra, witnesses, and sharpness -/

/-! #### 1.1 Unknot torsion vanishing and knot-level polynomial torsion order -/

namespace GridDiagram

section TwoByTwoUnblocked

/-- Every grid state of size `2` is either the `O`-marking state or the `X`-marking state of the
standard `2 × 2` unknot grid `unknot 0`. -/
private theorem eq_unknot_zero_O_or_X (x : GridState 2) :
    x = (unknot 0).O ∨ x = (unknot 0).X := by
  rcases GridState.eq_twoByTwoId_or_eq_twoByTwoSwap x with rfl | rfl
  · exact Or.inl (by rw [unknot_zero, twoByTwo_O])
  · exact Or.inr (by rw [unknot_zero, twoByTwo_X])

/-- The `O`-marking state and `X`-marking state of `unknot 0` are distinct. -/
private theorem unknot_zero_O_ne_X : (unknot 0).O ≠ (unknot 0).X :=
  fun h ↦ (unknot 0).disjoint 0 (congrArg (fun s : GridState 2 ↦ s 0) h)

/-- The unblocked matrix coefficient from `(unknot 0).O` to `(unknot 0).X` equals `V₀ + V₁`. -/
private theorem unblockedCoefficient_unknot_zero_O_X (K : Type*) [CommRing K] :
    (unknot 0).unblockedCoefficient K (unknot 0).O (unknot 0).X =
      (MvPolynomial.X 0 + MvPolynomial.X 1 : MvPolynomial (Fin 2) K) := by
  have hX : (unknot 0).X.toPerm = finRotate 2 ^ 1 := by simp
  rw [unblockedCoefficient_def,
    (unknot 0).unblockedRectangles_X_of_X_toPerm_eq_finRotate_pow _ hX]
  let r0 : GridRectangleBetween (unknot 0).O (unknot 0).X :=
    GridRectangleBetween.ofSwapColumns (unknot 0).O (unknot 0).X 0 1 (by decide)
      (GridState.ext fun c ↦ by
        simp only [unknot_X_apply, GridState.swapColumns_apply, unknot_O_apply]
        fin_cases c <;> decide)
  let r1 : GridRectangleBetween (unknot 0).O (unknot 0).X := r0.swapSides
  have hne : r0 ≠ r1 := (GridRectangleBetween.swapSides_ne_self r0).symm
  have huniv : (Finset.univ : Finset (GridRectangleBetween (unknot 0).O (unknot 0).X)) =
      {r0, r1} := r0.univ_eq_pair
  have hO0 : (unknot 0).OColumns r0.toGridRectangle = {0} := by
    ext c
    simp only [mem_OColumns, GridRectangle.mem_coveredSquares, GridRectangle.mem_coveredColumns,
      GridRectangle.mem_coveredRows, GridRectangleBetween.toGridRectangle_left,
      GridRectangleBetween.toGridRectangle_right, GridRectangleBetween.toGridRectangle_bottom,
      GridRectangleBetween.toGridRectangle_top, GridRectangleBetween.bottom_def,
      GridRectangleBetween.top_def, GridRectangleBetween.ofSwapColumns_left,
      GridRectangleBetween.ofSwapColumns_right, unknot_O_apply, Finset.mem_singleton,
      Grid.mem_cIco, r0]
    fin_cases c <;> decide
  have hO1 : (unknot 0).OColumns r1.toGridRectangle = {1} := by
    ext c
    simp only [mem_OColumns, GridRectangle.mem_coveredSquares, GridRectangle.mem_coveredColumns,
      GridRectangle.mem_coveredRows, GridRectangleBetween.toGridRectangle_left,
      GridRectangleBetween.toGridRectangle_right, GridRectangleBetween.toGridRectangle_bottom,
      GridRectangleBetween.toGridRectangle_top, GridRectangleBetween.bottom_def,
      GridRectangleBetween.top_def, GridRectangleBetween.swapSides_left,
      GridRectangleBetween.swapSides_right, GridRectangleBetween.ofSwapColumns_left,
      GridRectangleBetween.ofSwapColumns_right, unknot_O_apply, Finset.mem_singleton,
      Grid.mem_cIco, r1, r0]
    fin_cases c <;> decide
  rw [huniv, Finset.sum_pair hne, OMonomial_eq_prod_OColumns, OMonomial_eq_prod_OColumns,
    hO0, hO1, Finset.prod_singleton, Finset.prod_singleton]

/-- On `unknot 0`, the unblocked differential of any chain `c` is supported at `(unknot 0).X` with
coefficient `c (unknot 0).O * (V₀ + V₁)`. -/
private theorem unblockedDifferential_unknot_zero (K : Type*) [CommRing K]
    (c : GridChainMinus K 2) :
    (unknot 0).unblockedDifferential K c =
      Finsupp.single (unknot 0).X
        (c (unknot 0).O * (MvPolynomial.X 0 + MvPolynomial.X 1 : MvPolynomial (Fin 2) K)) := by
  ext y
  rw [unblockedDifferential_apply_apply]
  have hsupp : (Finset.univ : Finset (GridState 2)) = {(unknot 0).O, (unknot 0).X} := by
    ext x
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    exact eq_unknot_zero_O_or_X x
  have hsum : (c.sum fun x a ↦ a * (unknot 0).unblockedCoefficient K x y) =
      ∑ x ∈ (Finset.univ : Finset (GridState 2)),
        c x * (unknot 0).unblockedCoefficient K x y :=
    Finsupp.sum_fintype c _ (fun _ ↦ zero_mul _)
  rw [hsum, hsupp, Finset.sum_pair unknot_zero_O_ne_X]
  have hXy : (unknot 0).unblockedCoefficient K (unknot 0).X y = 0 := by
    rw [unblockedCoefficient_def, unblockedRectangles_X_eq_empty, Finset.sum_empty]
  rw [hXy, mul_zero, add_zero]
  rcases eq_unknot_zero_O_or_X y with rfl | rfl
  · simp [unknot_zero_O_ne_X]
  · simp [unblockedCoefficient_unknot_zero_O_X]

/-- In `K[V₀, V₁]` over a nontrivial commutative ring `K`, `V₀ + V₁` is nonzero. -/
private theorem mvPolynomial_X_zero_add_X_one_ne_zero (K : Type*) [CommRing K] [Nontrivial K] :
    (MvPolynomial.X 0 + MvPolynomial.X 1 : MvPolynomial (Fin 2) K) ≠ 0 := by
  intro h
  have hev := congrArg (MvPolynomial.eval (fun i : Fin 2 ↦ if i = 0 then (1 : K) else 0)) h
  simp at hev

/-- Over a field `K` of characteristic two, the unblocked grid homology of the standard `2 × 2`
unknot grid `unknot 0` is `K[U]`-torsion-free. -/
private theorem torsion_unblockedHomology_unknot_zero_eq_bot (K : Type*) [Field K] [CharP K 2] :
    let _ := (isKnot_unknot 0).unblockedHomologyModule K
    Submodule.torsion (Polynomial K) ((unknot 0).unblockedHomology K) = ⊥ := by
  let _ := (isKnot_unknot 0).unblockedHomologyModule K
  -- First, every polynomial multiple `f • XMarkingClass` vanishes only when `f = 0`.
  have hfree : ∀ f : Polynomial K, f • (unknot 0).XMarkingClass K = 0 → f = 0 := by
    intro f hf
    let p : MvPolynomial (Fin 2) K :=
      Polynomial.aeval (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) K) f
    have hp : MvPolynomial.aeval (fun _ : Fin 2 ↦ (Polynomial.X : Polynomial K)) p = f := by
      have hcomp :
          (MvPolynomial.aeval (fun _ : Fin 2 ↦ (Polynomial.X : Polynomial K))).comp
            (Polynomial.aeval (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) K)) =
            AlgHom.id K (Polynomial K) := by
        ext
        simp
      exact AlgHom.congr_fun hcomp f
    have hpm : p • (unknot 0).XMarkingClass K = 0 := by
      rw [← (isKnot_unknot 0).aeval_smul_unblockedHomology, hp]
      exact hf
    rw [XMarkingClass_def, ← map_smul, unblockedHomologyClass_eq_zero_iff] at hpm
    obtain ⟨c, hc⟩ := hpm
    have hcoeff := congrArg (fun d : GridChainMinus K 2 ↦ d (unknot 0).X) hc
    rw [unblockedDifferential_unknot_zero, Finsupp.single_eq_same, Submodule.coe_smul,
      coe_XMarkingCycle, Finsupp.smul_apply, Finsupp.single_eq_same, smul_eq_mul,
      mul_one] at hcoeff
    have hev := congrArg (MvPolynomial.aeval (fun _ : Fin 2 ↦ (Polynomial.X : Polynomial K)))
      hcoeff
    rw [map_mul, map_add, MvPolynomial.aeval_X, MvPolynomial.aeval_X, CharTwo.add_self_eq_zero,
      mul_zero, hp] at hev
    exact hev.symm
  -- Second, every element of `GH⁻(unknot 0)` is a `K[U]`-multiple of `XMarkingClass`.
  have hgen : ∀ y : (unknot 0).unblockedHomology K,
      ∃ q : Polynomial K, y = q • (unknot 0).XMarkingClass K := by
    intro y
    obtain ⟨z, rfl⟩ := (unknot 0).unblockedHomologyClass_surjective K y
    have hker : (unknot 0).unblockedDifferential K z.1 = 0 := LinearMap.mem_ker.mp z.2
    rw [unblockedDifferential_unknot_zero, Finsupp.single_eq_zero] at hker
    have hzO : z.1 (unknot 0).O = 0 :=
      (mul_eq_zero.mp hker).resolve_right (mvPolynomial_X_zero_add_X_one_ne_zero K)
    have hz_eq : z = z.1 (unknot 0).X • (unknot 0).XMarkingCycle K := by
      apply Subtype.ext
      ext x
      rcases eq_unknot_zero_O_or_X x with rfl | rfl
      · simp [hzO, coe_XMarkingCycle, unknot_zero_O_ne_X]
      · simp [coe_XMarkingCycle]
    refine ⟨MvPolynomial.aeval (fun _ : Fin 2 ↦ (Polynomial.X : Polynomial K)) (z.1 (unknot 0).X),
      ?_⟩
    rw [(isKnot_unknot 0).aeval_smul_unblockedHomology, XMarkingClass_def, ← map_smul, ← hz_eq]
  rw [Submodule.eq_bot_iff]
  intro y hy
  obtain ⟨q, rfl⟩ := hgen y
  obtain ⟨⟨r, hr⟩, hry⟩ := (Submodule.mem_torsion_iff _).mp hy
  rw [Submonoid.smul_def, smul_smul] at hry
  have hrq : r * q = 0 := hfree (r * q) hry
  have hr0 : r ≠ 0 := nonZeroDivisors.ne_zero hr
  have hq0 : q = 0 := (mul_eq_zero.mp hrq).resolve_left hr0
  rw [hq0, zero_smul]

end TwoByTwoUnblocked

namespace IsKnot

/-- Over any field `K` of characteristic two, every standard unknot grid `GridDiagram.unknot p`
has polynomial torsion order zero. -/
@[simp]
theorem torsionOrder_unknot (K : Type*) [Field K] [CharP K 2] {p : ℕ}
    (hU : (GridDiagram.unknot p).IsKnot) :
    hU.torsionOrder K = 0 := by
  have hmoves : (GridDiagram.unknot p).MovesTo (GridDiagram.unknot 0) :=
    ((GridDiagram.unknot p).toGridLink_eq_iff_movesTo).mp
      (by rw [GridDiagram.toGridLink_unknot, GridDiagram.toGridLink_unknot])
  rw [hU.torsionOrder_eq_of_movesTo K (GridDiagram.isKnot_unknot 0) hmoves]
  exact ((GridDiagram.isKnot_unknot 0).torsionOrder_eq_zero_iff K).mpr
    (torsion_unblockedHomology_unknot_zero_eq_bot K)

/-- Diagonal reflection preserves the polynomial torsion order of a knot grid diagram over any
commutative ring of characteristic two. -/
@[simp]
theorem torsionOrder_transpose {n : ℕ} {G : GridDiagram n} (hG : G.IsKnot)
    (K : Type*) [CommRing K] [CharP K 2] :
    ((G.isKnot_transpose).mpr hG).torsionOrder K = hG.torsionOrder K :=
  (hG.unblockedHomologyIsomorphic_transpose K).torsionOrder_eq.symm

/-- Evaluating `torsionOrder` on any knot witness for `G.transpose` agrees with `torsionOrder` on
`G`. -/
theorem torsionOrder_of_isKnot_transpose {n : ℕ} {G : GridDiagram n} (hG' : G.transpose.IsKnot)
    (K : Type*) [CommRing K] [CharP K 2] :
    hG'.torsionOrder K = ((G.isKnot_transpose).mp hG').torsionOrder K := by
  have heq : hG' = (G.isKnot_transpose).mpr ((G.isKnot_transpose).mp hG') :=
    Subsingleton.elim _ _
  rw [heq, torsionOrder_transpose]

end IsKnot

end GridDiagram

namespace GridLink.IsKnot

section TorsionOrder

variable {L : GridLink} (hL : L.IsKnot) (K : Type*) [CommRing K] [CharP K 2]

/-- The polynomial torsion order `t_K(L) ∈ ℕ` of a grid knot `L`, evaluated on any presenting knot
grid diagram. It is independent of the chosen diagram by
`GridDiagram.IsKnot.torsionOrder_eq_of_movesTo`. -/
noncomputable def torsionOrder : ℕ :=
  let G := Classical.choose L.exists_gridDiagram
  ((isKnot_toGridLink G.2).mp ((Classical.choose_spec L.exists_gridDiagram).symm ▸ hL)).torsionOrder
    K

/-- Evaluate `GridLink.IsKnot.torsionOrder` on any knot diagram presenting `L`. -/
theorem torsionOrder_eq_of_toGridLink_eq {n : ℕ} {G : GridDiagram n} (hG : G.IsKnot)
    (h : G.toGridLink = L) : hL.torsionOrder K = hG.torsionOrder K :=
  GridDiagram.IsKnot.torsionOrder_eq_of_movesTo _ K hG
    (((Classical.choose L.exists_gridDiagram).2.toGridLink_eq_iff_movesTo).mp
      ((Classical.choose_spec L.exists_gridDiagram).trans h.symm))

/-- On the grid knot presented by a diagram `G`, `torsionOrder` equals the diagram's invariant. -/
@[simp]
theorem torsionOrder_toGridLink {n : ℕ} {G : GridDiagram n} (hG : G.toGridLink.IsKnot) :
    hG.torsionOrder K = ((isKnot_toGridLink G).mp hG).torsionOrder K :=
  torsionOrder_eq_of_toGridLink_eq hG K ((isKnot_toGridLink G).mp hG) rfl

/-- Diagonal reflection preserves the polynomial torsion order of a grid knot over any commutative
ring of characteristic two. -/
@[simp]
theorem torsionOrder_transpose :
    (GridLink.isKnot_transpose.mpr hL).torsionOrder K = hL.torsionOrder K := by
  obtain ⟨⟨n, G⟩, rfl⟩ := L.exists_gridDiagram
  have hG : G.IsKnot := (isKnot_toGridLink G).mp hL
  have htrans : G.transpose.toGridLink = G.toGridLink.transpose :=
    (transpose_toGridLink G).symm
  rw [torsionOrder_eq_of_toGridLink_eq _ K ((G.isKnot_transpose).mpr hG) htrans,
    torsionOrder_eq_of_toGridLink_eq hL K hG rfl, GridDiagram.IsKnot.torsionOrder_transpose]

/-- Evaluating `torsionOrder` on any knot witness for `L.transpose` agrees with `torsionOrder` on
`L`. -/
theorem torsionOrder_of_isKnot_transpose (hL' : L.transpose.IsKnot) :
    hL'.torsionOrder K = (GridLink.isKnot_transpose.mp hL').torsionOrder K := by
  have heq : hL' = GridLink.isKnot_transpose.mpr (GridLink.isKnot_transpose.mp hL') :=
    Subsingleton.elim _ _
  rw [heq, torsionOrder_transpose]

end TorsionOrder

/-- Over any field `K` of characteristic two, the unknot has polynomial torsion order zero. -/
@[simp]
theorem torsionOrder_unknot (K : Type*) [Field K] [CharP K 2] :
    isKnot_unknot.torsionOrder K = 0 := by
  rw [torsionOrder_eq_of_toGridLink_eq _ K (GridDiagram.isKnot_unknot 0)
    (GridDiagram.toGridLink_unknot 0)]
  exact GridDiagram.IsKnot.torsionOrder_unknot K _

end GridLink.IsKnot

/-! #### 1.2 Under standard Lean axioms, homotopy-to-`HasMutualXPowMaps` bridge and Gordian walk
induction -/

namespace GridDiagram.IsKnot

section HomotopyBridge

variable {n : ℕ} {G : GridDiagram n} (hG : G.IsKnot) (K : Type*) [CommRing K] [CharP K 2]

/-- The identity `K[U]`-linear equivalence on `GH⁻` between two equal knot grid diagrams. -/
private noncomputable def linearEquivOfEq {G₁ : GridDiagram n} (h₁ : G₁.IsKnot) (h : G₁ = G) :
    let _ := h₁.unblockedHomologyModule K
    let _ := hG.unblockedHomologyModule K
    G₁.unblockedHomology K ≃ₗ[Polynomial K] G.unblockedHomology K := by
  subst h
  let _ := hG.unblockedHomologyModule K
  exact LinearEquiv.refl _ _

/-- `linearEquivOfEq` sends the class of a cycle to the class of the same underlying chain. -/
private theorem linearEquivOfEq_unblockedHomologyClass {G₁ : GridDiagram n} (h₁ : G₁.IsKnot)
    (h : G₁ = G) {z : GridChainMinus K n} (hz : z ∈ LinearMap.ker (G₁.unblockedDifferential K))
    (hz' : z ∈ LinearMap.ker (G.unblockedDifferential K)) :
    hG.linearEquivOfEq K h₁ h (G₁.unblockedHomologyClass K ⟨z, hz⟩) =
      G.unblockedHomologyClass K ⟨z, hz'⟩ := by
  subst h
  rfl

omit [CharP K 2] in
/-- Applying `unblockedHomologyCommutationMap` of `G₁` along `C₁` after identifying `G₁ = G` and
`C₁ = C` yields the class of `G.commutationMap K C` on the same cycle. -/
private theorem commutationMap_eq_of_eq {G₁ : GridDiagram n} {C₁ C : ColumnTurn n}
    (hGeq : G₁ = G) (hCeq : C₁ = C) (c : GridChainMinus K n) :
    G₁.commutationMap K C₁ c = G.commutationMap K C c := by
  subst hGeq
  subst hCeq
  rfl

/-- **Under standard Lean axioms, homotopy-to-`HasMutualXPowMaps` bridge**: if the commutation map
`Φ` of a column
turn `C` turning in row `G.O a` and the return commutation map `Ψ` of `G' = G.swapColumns a b`
turning in row `G.X b` satisfy the crossing-change chain homotopies `∂H + H∂ = V_b + ΨΦ` and
`∂'H' + H'∂' = V_a + ΦΨ`, then `GH⁻(G; K)` and `GH⁻(G'; K)` are mutually `U¹`-intertwined over
`K[U]`. -/
theorem hasMutualXPowMaps_swapColumns_one_of_homotopy {C : ColumnTurn n}
    (hs : C.turnRow = G.O C.column)
    (hH : ∃ H : GridChainMinus K n →ₗ[MvPolynomial (Fin n) K] GridChainMinus K n,
      ∀ c, G.unblockedDifferential K (H c) + H (G.unblockedDifferential K c) =
        (MvPolynomial.X (finRotate n C.column) : MvPolynomial (Fin n) K) • c +
          (G.swapColumns C.column (finRotate n C.column)).commutationMap K
            (C.withTurnRow (G.X (finRotate n C.column))) (G.commutationMap K C c))
    (hH' : ∃ H' : GridChainMinus K n →ₗ[MvPolynomial (Fin n) K] GridChainMinus K n,
      ∀ c, (G.swapColumns C.column (finRotate n C.column)).unblockedDifferential K (H' c) +
        H' ((G.swapColumns C.column (finRotate n C.column)).unblockedDifferential K c) =
        (MvPolynomial.X C.column : MvPolynomial (Fin n) K) • c +
          ((G.swapColumns C.column (finRotate n C.column)).swapColumns C.column
              (finRotate n C.column)).commutationMap K
            ((C.withTurnRow (G.X (finRotate n C.column))).withTurnRow (G.O C.column))
            ((G.swapColumns C.column (finRotate n C.column)).commutationMap K
              (C.withTurnRow (G.X (finRotate n C.column))) c)) :
    let _ := hG.unblockedHomologyModule K
    let _ := (hG.swapColumns C.column (finRotate n C.column)).unblockedHomologyModule K
    Module.HasMutualXPowMaps K (G.unblockedHomology K)
      ((G.swapColumns C.column (finRotate n C.column)).unblockedHomology K) 1 := by
  let a := C.column
  let b := finRotate n C.column
  let G' := G.swapColumns a b
  let hG' : G'.IsKnot := hG.swapColumns a b
  let hG'' : (G'.swapColumns a b).IsKnot := hG'.swapColumns a b
  let _ := hG.unblockedHomologyModule K
  let _ := hG'.unblockedHomologyModule K
  let _ := hG''.unblockedHomologyModule K
  obtain ⟨H, hH⟩ := hH
  obtain ⟨H', hH'⟩ := hH'
  let f : G.unblockedHomology K →ₗ[Polynomial K] G'.unblockedHomology K :=
    hG.unblockedHomologyCommutationLinearMap K C
  let g : G'.unblockedHomology K →ₗ[Polynomial K] G.unblockedHomology K :=
    (hG.linearEquivOfEq K hG'' (swapColumns_swapColumns ..)).toLinearMap ∘ₗ
      hG'.unblockedHomologyCommutationLinearMap K (C.withTurnRow (G.X b))
  have hCret : (C.withTurnRow (G.X b)).withTurnRow (G.O a) = C := by
    cases C with
    | mk col row hne =>
      dsimp only [ColumnTurn.withTurnRow, a] at hs ⊢
      subst hs
      rfl
  refine Module.hasMutualXPowMaps_iff.mpr ⟨f, g, fun x ↦ ?_, fun y ↦ ?_⟩
  · obtain ⟨z, rfl⟩ := G.unblockedHomologyClass_surjective K x
    have hpb : aeval (fun _ : Fin n ↦ (Polynomial.X : Polynomial K))
        (MvPolynomial.X b : MvPolynomial (Fin n) K) = Polynomial.X ^ 1 := by
      rw [MvPolynomial.aeval_X, pow_one]
    rw [← hpb, hG.aeval_smul_unblockedHomology,
      ← G.unblockedHomologyClass_commutationMap_withTurnRow_commutationMap K C (G.X b) H
        (MvPolynomial.X b) hH z]
    simp only [f, g, G', a, b, LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
      unblockedHomologyCommutationLinearMap_apply,
      unblockedHomologyCommutationMap_unblockedHomologyClass]
    exact hG.linearEquivOfEq_unblockedHomologyClass K hG'' (swapColumns_swapColumns ..) _ _
  · obtain ⟨w, rfl⟩ := G'.unblockedHomologyClass_surjective K y
    have hpa : aeval (fun _ : Fin n ↦ (Polynomial.X : Polynomial K))
        (MvPolynomial.X a : MvPolynomial (Fin n) K) = Polynomial.X ^ 1 := by
      rw [MvPolynomial.aeval_X, pow_one]
    rw [← hpa, hG'.aeval_smul_unblockedHomology,
      ← G'.unblockedHomologyClass_commutationMap_withTurnRow_commutationMap K
        (C.withTurnRow (G.X b)) (G.O a) H' (MvPolynomial.X a) hH' w]
    simp only [f, g, G', a, b, LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
      unblockedHomologyCommutationLinearMap_apply,
      unblockedHomologyCommutationMap_unblockedHomologyClass]
    have hmem : G'.commutationMap K (C.withTurnRow (G.X b)) w ∈
        LinearMap.ker (G.unblockedDifferential K) := by
      simpa only [G', a, b, ColumnTurn.withTurnRow_column, swapColumns_swapColumns] using
        G'.commutationMap_mem_ker_unblockedDifferential K (C.withTurnRow (G.X b)) w.2
    rw [hG.linearEquivOfEq_unblockedHomologyClass K hG'' (swapColumns_swapColumns ..) _ hmem,
      G.unblockedHomologyCommutationMap_unblockedHomologyClass K C]
    refine congrArg (G'.unblockedHomologyClass K) (Subtype.ext ?_)
    exact (commutationMap_eq_of_eq K (swapColumns_swapColumns G a b) hCret _).symm

end HomotopyBridge

/-- **Under standard Lean axioms, crossing-change torsion-order bound from chain homotopies**:
over a field `K` of
characteristic two, the crossing-change chain homotopies imply
`|t_K(G) - t_K(G.swapColumns a b)| ≤ 1`. -/
theorem abs_torsionOrder_swapColumns_sub_le_one_of_homotopy {n : ℕ} {G : GridDiagram n}
    (hG : G.IsKnot) (K : Type*) [Field K] [CharP K 2]
    {C : ColumnTurn n} (hs : C.turnRow = G.O C.column)
    (hH : ∃ H : GridChainMinus K n →ₗ[MvPolynomial (Fin n) K] GridChainMinus K n,
      ∀ c, G.unblockedDifferential K (H c) + H (G.unblockedDifferential K c) =
        (MvPolynomial.X (finRotate n C.column) : MvPolynomial (Fin n) K) • c +
          (G.swapColumns C.column (finRotate n C.column)).commutationMap K
            (C.withTurnRow (G.X (finRotate n C.column))) (G.commutationMap K C c))
    (hH' : ∃ H' : GridChainMinus K n →ₗ[MvPolynomial (Fin n) K] GridChainMinus K n,
      ∀ c, (G.swapColumns C.column (finRotate n C.column)).unblockedDifferential K (H' c) +
        H' ((G.swapColumns C.column (finRotate n C.column)).unblockedDifferential K c) =
        (MvPolynomial.X C.column : MvPolynomial (Fin n) K) • c +
          ((G.swapColumns C.column (finRotate n C.column)).swapColumns C.column
              (finRotate n C.column)).commutationMap K
            ((C.withTurnRow (G.X (finRotate n C.column))).withTurnRow (G.O C.column))
            ((G.swapColumns C.column (finRotate n C.column)).commutationMap K
              (C.withTurnRow (G.X (finRotate n C.column))) c)) :
    |(hG.torsionOrder K : ℤ) -
        ((hG.swapColumns C.column (finRotate n C.column)).torsionOrder K : ℤ)| ≤ 1 := by
  simpa using hG.abs_torsionOrder_sub_le_of_hasMutualXPowMaps
    (hG.swapColumns C.column (finRotate n C.column)) K
    (hG.hasMutualXPowMaps_swapColumns_one_of_homotopy K hs hH hH')

end GridDiagram.IsKnot

namespace GridLink

/-- **standard Lean axioms Gordian walk-induction principle**: any integer-valued knot
invariant `f` changing
by at most `1` across every single crossing change satisfies `|f(L) - f(L')| ≤ d_G(L, L')` for all
grid knots `L` and `L'`. -/
theorem natAbs_sub_le_gordianEdist_of_isCrossingChange
    (f : ∀ {L : GridLink}, L.IsKnot → ℤ)
    (hf : ∀ {L L' : GridLink} (hL : L.IsKnot) (hL' : L'.IsKnot),
      IsCrossingChange L L' → |f hL - f hL'| ≤ 1)
    {L L' : GridLink} (hL : L.IsKnot) (hL' : L'.IsKnot) :
    ((f hL - f hL').natAbs : ℕ∞) ≤ gordianEdist L L' := by
  by_cases htop : gordianEdist L L' = ⊤
  · rw [htop]
    exact le_top
  · rw [gordianEdist_def] at htop ⊢
    obtain ⟨p, hp⟩ := SimpleGraph.exists_walk_of_edist_ne_top htop
    rw [← hp]
    suffices hwalk : ∀ {A B : GridLink} (q : crossingChangeGraph.Walk A B)
        (hA : A.IsKnot) (hB : B.IsKnot), (f hA - f hB).natAbs ≤ q.length by
      exact_mod_cast hwalk p hL hL'
    intro A B q
    induction q with
    | nil =>
      intro hA hB
      have heq : hA = hB := Subsingleton.elim _ _
      subst heq
      simp
    | @cons u v w hadj q ih =>
      intro hu hw
      have hcc : IsCrossingChange u v := (crossingChangeGraph_adj.mp hadj).2
      have hv : v.IsKnot := by
        rw [isKnot_def, hcc.componentCount_eq, ← isKnot_def]
        exact hu
      have h1 : |f hu - f hv| ≤ 1 := hf hu hv hcc
      have h2 : (f hv - f hw).natAbs ≤ q.length := ih hv hw
      have h1' : (f hu - f hv).natAbs ≤ 1 := by
        rw [abs_le] at h1
        omega
      have htri : (f hu - f hw).natAbs ≤ (f hu - f hv).natAbs + (f hv - f hw).natAbs := by
        have hsplit : f hu - f hw = (f hu - f hv) + (f hv - f hw) := by ring
        rw [hsplit]
        exact Int.natAbs_add_le _ _
      simp only [SimpleGraph.Walk.length_cons]
      omega

/-! #### 1.3 Base-case (under standard Lean axioms) witnesses and sharpness counterexamples -/

/-- **Base-case witness 1 (unknot)**: on `GridLink.unknot`, over any field `K` of characteristic
two, `τ = 0`, `t_K = 0`, and `u = 0`. -/
theorem unknot_crossingChange_base_witness (K : Type*) [Field K] [CharP K 2] :
    isKnot_unknot.tau K = 0 ∧
      isKnot_unknot.torsionOrder K = 0 ∧
      unknot.unknottingNumber = 0 :=
  ⟨tau_unknot K, IsKnot.torsionOrder_unknot K, unknottingNumber_unknot⟩

/-- **Base-case witness 2 (trefoil)**: on the `(2, 3)` torus knot grid link
`L = (GridDiagram.torusLink 1 2).toGridLink`, over any field `K` of characteristic two,
`τ = -1`, `u = 1`, `d_G(T_{2,3}, unknot) = 1`, and both `|τ| = u` and
`|τ(T_{2,3}) - τ(unknot)| = d_G(T_{2,3}, unknot)` hold with equality under standard Lean axioms.
-/
theorem trefoil_crossingChange_base_witness (K : Type*) [Field K] [CharP K 2] :
    let L := (GridDiagram.torusLink 1 2).toGridLink
    let hL : L.IsKnot := isKnot_toGridLink_torusLink_one_two_mul 1
    hL.tau K = -1 ∧
      L.unknottingNumber = 1 ∧
      gordianEdist L unknot = 1 ∧
      ((hL.tau K).natAbs : ℕ∞) = L.unknottingNumber ∧
      ((hL.tau K - isKnot_unknot.tau K).natAbs : ℕ∞) = gordianEdist L unknot := by
  dsimp only
  have htau : (isKnot_toGridLink_torusLink_one_two_mul 1).tau K = -1 := by
    simp
  have hu : (GridDiagram.torusLink 1 2).toGridLink.unknottingNumber = 1 :=
    unknottingNumber_toGridLink_torusLink_one_two
  have hed : gordianEdist (GridDiagram.torusLink 1 2).toGridLink unknot = 1 := by
    rw [gordianEdist_unknot_right, hu]
  refine ⟨htau, hu, hed, ?_, ?_⟩
  · rw [htau, hu]
    rfl
  · rw [htau, tau_unknot K, sub_zero, hed]
    rfl

end GridLink

namespace GridDiagram

/-- Concrete `5 × 5` trefoil-to-unknot grid-move relation: exchanging columns `0` and `1` of
`torusLink 1 2` yields a twofold `X`-stabilization of `torusLink 1 0 = unknot 1`, hence is
connected to `unknot 1` by grid moves. -/
private theorem movesTo_swapColumns_torusLink_one_two_unknot :
    ((torusLink 1 2).swapColumns 0 1).MovesTo (unknot 1) := by
  set H₁ := (torusLink 1 0).stabilizeX 1 0 1
  have hX10 : ∀ c : Fin (1 + 1 + (0 + 1)),
      ((torusLink 1 0).X c : ℕ) = if (c : ℕ) ≤ 1 then (c : ℕ) + 1 else (c : ℕ) - 2 := fun c ↦ by
    split_ifs with h
    · exact torusLink_X_val_of_le 1 0 h
    · exact torusLink_X_val_of_lt 1 0 (by omega)
  have hX12 : ∀ c : Fin (1 + 1 + (2 + 1)),
      ((torusLink 1 2).X c : ℕ) = if (c : ℕ) ≤ 1 then (c : ℕ) + 3 else (c : ℕ) - 2 := fun c ↦ by
    split_ifs with h
    · exact torusLink_X_val_of_le 1 2 h
    · exact torusLink_X_val_of_lt 1 2 (by omega)
  have hH1O : ∀ j : Fin (1 + 1 + (0 + 1) + 1),
      (H₁.O j : ℕ) = if (j : ℕ) = 0 then 1 else if (j : ℕ) = 1 then 0 else (j : ℕ) := fun j ↦ by
    rw [stabilizeX_O]
    induction j using Fin.succAboveCases 1 with
    | x => simp
    | p i =>
      rw [GridState.insertPoint_apply_succAbove, torusLink_O_apply]
      fin_cases i <;> decide
  have hH1X : ∀ j : Fin (1 + 1 + (0 + 1) + 1),
      (H₁.X j : ℕ) = if (j : ℕ) = 0 then 2 else if (j : ℕ) = 1 then 3 else (j : ℕ) - 2 := by
    intro j
    rw [stabilizeX_X]
    induction j using Fin.succAboveCases 1 with
    | x =>
      rw [GridState.splitPoint_apply_newColumn]
      simp only [Fin.succAbove, Fin.lt_def, apply_ite Fin.val, Fin.val_castSucc, Fin.val_succ,
        Fin.val_zero, hX10]
      decide
    | p i =>
      rw [GridState.splitPoint_apply_succAbove]
      fin_cases i
      · simp [Fin.succAbove]
      · simp [Fin.succAbove]
      · simp [Fin.succAbove, Fin.lt_def]
  have hstab : H₁.stabilizeX (Fin.last _) (Fin.last _) 0 = (torusLink 1 2).swapColumns 0 1 := by
    refine GridDiagram.ext (GridState.ext fun c ↦ Fin.ext ?_) (GridState.ext fun c ↦ Fin.ext ?_)
    · rw [stabilizeX_O, swapColumns_O, GridState.swapColumns_apply, torusLink_O_apply,
        Equiv.swap_apply_def]
      induction c using Fin.lastCases with
      | last =>
        rw [GridState.insertPoint_apply_newColumn]
        decide
      | cast j =>
        rw [← Fin.succAbove_last_apply, GridState.insertPoint_apply_succAbove,
          Fin.succAbove_last_apply, Fin.val_castSucc, hH1O]
        fin_cases j <;> decide
    · rw [stabilizeX_X, swapColumns_X, GridState.swapColumns_apply, hX12, Equiv.swap_apply_def]
      induction c using Fin.lastCases with
      | last =>
        rw [GridState.splitPoint_apply_newColumn, Fin.succAbove_last_apply, Fin.val_castSucc,
          hH1X]
        decide
      | cast j =>
        rw [← Fin.succAbove_last_apply, GridState.splitPoint_apply_succAbove,
          Fin.succAbove_last_apply]
        fin_cases j
        · simp only [Nat.reduceAdd, Fin.zero_eta, Fin.isValue, ↓reduceIte, Fin.val_last]
          decide
        · simp only [Nat.reduceAdd, Fin.mk_one, Fin.isValue, one_ne_zero, ↓reduceIte,
            Fin.val_castSucc, hH1X]
          decide
        · simp only [Nat.reduceAdd, Fin.reduceFinMk, Fin.isValue, Fin.reduceEq, ↓reduceIte,
            Fin.val_castSucc, hH1X]
          decide
        · simp only [Nat.reduceAdd, Fin.reduceFinMk, Fin.isValue, Fin.reduceEq, ↓reduceIte,
            Fin.val_castSucc, hH1X]
          decide
  have h₂ : (H₁.stabilizeX (Fin.last _) (Fin.last _) 0).MovesTo H₁ := by
    refine (cyclicColumns_movesTo _).trans ?_
    rw [stabilizeX_last_relabelColumns, ← Fin.castSucc_zero]
    exact H₁.movesTo_stabilizeX_castSucc 0 _
  have h₁ : (1 : Fin (1 + 1 + (0 + 1))).castSucc = 1 := by decide
  have h₃ : H₁.MovesTo (torusLink 1 0) := by
    simp only [H₁, ← h₁]
    exact (torusLink 1 0).movesTo_stabilizeX_castSucc 1 _
  rw [← hstab, ← torusLink_zero_right]
  exact h₂.trans h₃

/-- **Sharpness counterexample 1 (reversed marking order)**: on the `5 × 5` trefoil grid
`G = torusLink 1 2`, columns `0` and `1 = finRotate 5 0` interleave with
`G.O 0 ∉ G.columnArc 1`. Exchanging them yields a diagram `MovesTo` the unknot grid `unknot 1`
with `τ = 0 > -1 = τ(torusLink 1 2)`, proving that the hypothesis `G.O a ∈ G.columnArc b` is sharp
for the one-sided inequality `τ(G.swapColumns a b) ≤ τ(G)`. -/
theorem crossingChange_sharpness_reverse_order (K : Type*) [Field K] [CharP K 2] :
    let G := torusLink 1 2
    let hG : G.IsKnot := isKnot_torusLink_one_two_mul 1
    G.ColumnsInterleaving 0 (finRotate 5 0) ∧
      G.O 0 ∉ G.columnArc (finRotate 5 0) ∧
      (G.swapColumns 0 (finRotate 5 0)).MovesTo (unknot 1) ∧
      (hG.swapColumns 0 (finRotate 5 0)).tau K = 0 ∧
      hG.tau K = -1 ∧
      ¬ ((hG.swapColumns 0 (finRotate 5 0)).tau K ≤ hG.tau K) := by
  dsimp only
  have hrot : finRotate 5 0 = 1 := by decide
  have hX0 : ((torusLink 1 2).X 0 : ℕ) = 3 := by
    simpa using torusLink_X_val_of_le 1 2 (c := 0) (by decide)
  have hX1 : ((torusLink 1 2).X 1 : ℕ) = 4 := by
    simpa using torusLink_X_val_of_le 1 2 (c := 1) (by decide)
  have h1val : ((1 : Fin 5) : ℕ) = 1 := by decide
  have hinter : (torusLink 1 2).ColumnsInterleaving 0 (finRotate 5 0) := by
    rw [hrot, columnsInterleaving_iff, mem_columnArc, mem_columnArc]
    refine Or.inr ⟨?_, ?_⟩
    · simp only [Grid.mem_cIoo, torusLink_O_apply, ne_eq, Fin.ext_iff, hX1, Fin.val_zero, h1val]
      split_ifs <;> omega
    · simp only [Grid.mem_cIoo, torusLink_O_apply, ne_eq, Fin.ext_iff, hX0, hX1, h1val]
      split_ifs <;> omega
  have hnotO : (torusLink 1 2).O 0 ∉ (torusLink 1 2).columnArc (finRotate 5 0) := by
    rw [hrot, mem_columnArc]
    simp only [Grid.mem_cIoo, torusLink_O_apply, ne_eq, Fin.ext_iff, hX1, Fin.val_zero, h1val]
    split_ifs <;> omega
  have hmoves : ((torusLink 1 2).swapColumns 0 (finRotate 5 0)).MovesTo (unknot 1) := by
    rw [hrot]
    exact movesTo_swapColumns_torusLink_one_two_unknot
  have htau' :
      ((isKnot_torusLink_one_two_mul 1).swapColumns 0 (finRotate 5 0)).tau K = 0 := by
    rw [IsKnot.tau_eq_of_movesTo _ K (isKnot_unknot 1) hmoves, tau_unknot K]
  have htau : (isKnot_torusLink_one_two_mul 1).tau K = -1 := by
    simp
  refine ⟨hinter, hnotO, hmoves, htau', htau, ?_⟩
  omega

/-- **Sharpness counterexample 2 (non-interleaving column commutation)**: across any column
commutation (non-interleaving columns), both `τ` and `torsionOrder` are preserved with zero error,
and `GH⁻(G; K)` and `GH⁻(G'; K)` are mutually `U⁰`-intertwined. -/
theorem IsKnot.crossingChange_sharpness_non_interleaving {n : ℕ} {G G' : GridDiagram n}
    (hG : G.IsKnot) (hG' : G'.IsKnot) (K : Type*) [CommRing K] [CharP K 2]
    (h : IsColumnCommutation G G') :
    let _ := hG.unblockedHomologyModule K
    let _ := hG'.unblockedHomologyModule K
    hG'.tau K = hG.tau K ∧
      hG'.torsionOrder K = hG.torsionOrder K ∧
      Module.HasMutualXPowMaps K (G.unblockedHomology K) (G'.unblockedHomology K) 0 := by
  let _ := hG.unblockedHomologyModule K
  let _ := hG'.unblockedHomologyModule K
  have hiso := hG.unblockedHomologyIsomorphic_of_isColumnCommutation K hG' h
  obtain ⟨e, -⟩ := unblockedHomologyIsomorphic_def.mp hiso
  exact ⟨hiso.tau_eq.symm, hiso.torsionOrder_eq.symm, Module.HasMutualXPowMaps.of_linearEquiv e⟩

end GridDiagram

/-! ### Part 2: Consequences of the crossing-change chain homotopies -/

namespace GridDiagram.IsKnot

section DiagramCorollaries

variable {n : ℕ} {G : GridDiagram n} (hG : G.IsKnot)

/-- Helper: exchanging two columns twice restores the diagram and therefore preserves `τ`. -/
private theorem tau_swapColumns_swapColumns_eq (K : Type*) [CommRing K] [CharP K 2]
    (a b : Fin n) :
    ((hG.swapColumns a b).swapColumns a b).tau K = hG.tau K := by
  have key : ∀ {G₁ : GridDiagram n} (h₁ : G₁.IsKnot), G₁ = G → h₁.tau K = hG.tau K := by
    rintro _ _ rfl
    rfl
  exact key _ (swapColumns_swapColumns ..)

/-- **One-sided crossing-change inequality for `τ`**: if cyclically adjacent columns `a` and
`b = finRotate n a` of a knot grid `G` interleave with `G.O a ∈ G.columnArc b`, then
`τ(G) - 1 ≤ τ(G.swapColumns a b) ≤ τ(G)`. -/
theorem tau_swapColumns_mem_Icc (K : Type*) [CommRing K] [CharP K 2] {a : Fin n}
    (h : G.ColumnsInterleaving a (finRotate n a))
    (hO : G.O a ∈ G.columnArc (finRotate n a)) :
    (hG.swapColumns a (finRotate n a)).tau K ∈ Set.Icc (hG.tau K - 1) (hG.tau K) :=
  hG.tau_swapColumns_mem_Icc_of_mem_columnArc K h hO

/-- **Symmetric diagram-level crossing-change bound for `τ`**: across any column
cross-commutation of a knot grid `G`, `|τ(G) - τ(G.swapColumns a (finRotate n a))| ≤ 1`. -/
theorem abs_tau_swapColumns_sub_le_one (K : Type*) [CommRing K] [CharP K 2] {a : Fin n}
    (h : G.ColumnsInterleaving a (finRotate n a)) :
    |hG.tau K - (hG.swapColumns a (finRotate n a)).tau K| ≤ 1 := by
  by_cases hO : G.O a ∈ G.columnArc (finRotate n a)
  · obtain ⟨hlo, hhi⟩ := hG.tau_swapColumns_mem_Icc K h hO
    exact abs_le.mpr ⟨by omega, by omega⟩
  · have h' : (G.swapColumns a (finRotate n a)).ColumnsInterleaving a (finRotate n a) :=
      (columnsInterleaving_swapColumns G a (finRotate n a)).mpr h.symm
    have hO' : (G.swapColumns a (finRotate n a)).O a ∈
        (G.swapColumns a (finRotate n a)).columnArc (finRotate n a) :=
      h.O_swapColumns_mem_columnArc_iff.mpr hO
    obtain ⟨hlo, hhi⟩ := (hG.swapColumns a (finRotate n a)).tau_swapColumns_mem_Icc K h' hO'
    rw [tau_swapColumns_swapColumns_eq hG K a (finRotate n a)] at hlo hhi
    exact abs_le.mpr ⟨by omega, by omega⟩

/-- **Mutual `U¹`-intertwining maps across any column cross-commutation**: for any cyclically
adjacent interleaving columns `a` and `b = finRotate n a` of a knot grid `G`, the unblocked grid
homologies `GH⁻(G; K)` and `GH⁻(G.swapColumns a b; K)` are mutually `U¹`-intertwined over
`K[U]`. -/
theorem hasMutualXPowMaps_swapColumns_one (K : Type*) [CommRing K] [CharP K 2] {a : Fin n}
    (h : G.ColumnsInterleaving a (finRotate n a)) :
    let _ := hG.unblockedHomologyModule K
    let _ := (hG.swapColumns a (finRotate n a)).unblockedHomologyModule K
    Module.HasMutualXPowMaps K (G.unblockedHomology K)
      ((G.swapColumns a (finRotate n a)).unblockedHomology K) 1 := by
  let _ := hG.unblockedHomologyModule K
  let _ := (hG.swapColumns a (finRotate n a)).unblockedHomologyModule K
  by_cases hO : G.O a ∈ G.columnArc (finRotate n a)
  · let C : ColumnTurn n := ⟨a, G.O a, h.ne⟩
    obtain ⟨hH, hH'⟩ := G.crossingChange_homotopy K C h hO rfl
    exact hG.hasMutualXPowMaps_swapColumns_one_of_homotopy K rfl hH hH'
  · let G' := G.swapColumns a (finRotate n a)
    let hG' : G'.IsKnot := hG.swapColumns a (finRotate n a)
    let hG'' : (G'.swapColumns a (finRotate n a)).IsKnot := hG'.swapColumns a (finRotate n a)
    let _ := hG''.unblockedHomologyModule K
    have h' : G'.ColumnsInterleaving a (finRotate n a) :=
      (columnsInterleaving_swapColumns G a (finRotate n a)).mpr h.symm
    have hO' : G'.O a ∈ G'.columnArc (finRotate n a) :=
      h.O_swapColumns_mem_columnArc_iff.mpr hO
    let C' : ColumnTurn n := ⟨a, G'.O a, h'.ne⟩
    obtain ⟨hH, hH'⟩ := G'.crossingChange_homotopy K C' h' hO' rfl
    have hmut := hG'.hasMutualXPowMaps_swapColumns_one_of_homotopy K rfl hH hH'
    have heq : Module.HasMutualXPowMaps K ((G'.swapColumns a (finRotate n a)).unblockedHomology K)
        (G.unblockedHomology K) 0 :=
      Module.HasMutualXPowMaps.of_linearEquiv
        (hG.linearEquivOfEq K hG'' (swapColumns_swapColumns ..))
    simpa only [add_zero] using (hmut.trans heq).symm

/-- **Diagram-level crossing-change torsion-order bound**: over a field `K` of characteristic two,
exchanging any cyclically adjacent interleaving pair of columns changes `torsionOrder` by at most
`1`. -/
theorem abs_torsionOrder_swapColumns_sub_le_one (K : Type*) [Field K] [CharP K 2] {a : Fin n}
    (h : G.ColumnsInterleaving a (finRotate n a)) :
    |(hG.torsionOrder K : ℤ) -
        ((hG.swapColumns a (finRotate n a)).torsionOrder K : ℤ)| ≤ 1 := by
  simpa using hG.abs_torsionOrder_sub_le_of_hasMutualXPowMaps
    (hG.swapColumns a (finRotate n a)) K (hG.hasMutualXPowMaps_swapColumns_one K h)

end DiagramCorollaries

end GridDiagram.IsKnot

namespace GridLink.IsKnot

/-- Helper: any grid-knot invariant lifted from a transpose-invariant diagram invariant that
changes by at most `1` under every column cross-commutation changes by at most `1` under every
link-level crossing change (including row cross-commutations). -/
private theorem abs_sub_le_one_of_isCrossingChange_of_swapColumns
    (fL : ∀ {L : GridLink}, L.IsKnot → ℤ)
    (fG : ∀ {n : ℕ} {G : GridDiagram n}, G.IsKnot → ℤ)
    (hlift : ∀ {n : ℕ} {G : GridDiagram n} (hG : G.toGridLink.IsKnot),
      fL hG = fG ((isKnot_toGridLink G).mp hG))
    (htrans : ∀ {n : ℕ} {G : GridDiagram n} (hG : G.IsKnot),
      fG ((G.isKnot_transpose).mpr hG) = fG hG)
    (hswap : ∀ {n : ℕ} {G : GridDiagram n} (hG : G.IsKnot) {a : Fin n},
      G.ColumnsInterleaving a (finRotate n a) →
        |fG hG - fG (hG.swapColumns a (finRotate n a))| ≤ 1)
    {L L' : GridLink} (hL : L.IsKnot) (hL' : L'.IsKnot) (h : IsCrossingChange L L') :
    |fL hL - fL hL'| ≤ 1 := by
  obtain ⟨n, G, G', hcross, rfl, rfl⟩ := (isCrossingChange_iff _ _).mp h
  have hG : G.IsKnot := (isKnot_toGridLink G).mp hL
  have hG' : G'.IsKnot := (isKnot_toGridLink G').mp hL'
  rw [hlift hL, hlift hL']
  rcases (GridDiagram.isCrossCommutation_iff G G').mp hcross with hrow | hcol
  · obtain ⟨a, hinter, heq⟩ := (GridDiagram.isColumnCrossCommutation_iff _ _).mp
      ((GridDiagram.isColumnCrossCommutation_transpose G G').mpr hrow)
    have hGt : G.transpose.IsKnot := (G.isKnot_transpose).mpr hG
    have hGt' : G'.transpose.IsKnot := (G'.isKnot_transpose).mpr hG'
    rw [← htrans hG, ← htrans hG']
    have hf_eq : fG hGt' = fG (hGt.swapColumns a (finRotate n a)) := by
      have key : ∀ {H₁ H₂ : GridDiagram n} (h₁ : H₁.IsKnot) (h₂ : H₂.IsKnot),
          H₁ = H₂ → fG h₁ = fG h₂ := by
        rintro _ _ _ _ rfl
        rfl
      exact key hGt' _ heq
    rw [hf_eq]
    exact hswap hGt hinter
  · obtain ⟨a, hinter, rfl⟩ := (GridDiagram.isColumnCrossCommutation_iff G G').mp hcol
    exact hswap hG hinter

/-- **Link-level single-crossing-change bound for `τ`**: across any crossing change between grid
knots (whether realized by a column or row cross-commutation), `|τ(L) - τ(L')| ≤ 1`. -/
theorem abs_tau_sub_le_one_of_isCrossingChange {L L' : GridLink} (hL : L.IsKnot)
    (hL' : L'.IsKnot) (K : Type*) [CommRing K] [CharP K 2] (h : IsCrossingChange L L') :
    |hL.tau K - hL'.tau K| ≤ 1 :=
  abs_sub_le_one_of_isCrossingChange_of_swapColumns (fun h' ↦ h'.tau K) (fun h' ↦ h'.tau K)
    (fun h' ↦ tau_toGridLink K h') (fun _ ↦ GridDiagram.IsKnot.tau_transpose K _)
    (fun h' _ hinter ↦ h'.abs_tau_swapColumns_sub_le_one K hinter) hL hL' h

/-- **Gordian-distance lower bound from `τ`**: for any two grid knots `L` and `L'` over any
commutative ring `K` of characteristic two, `|τ(L) - τ(L')| ≤ d_G(L, L')`. -/
theorem abs_tau_sub_le_gordianEdist {L L' : GridLink} (hL : L.IsKnot) (hL' : L'.IsKnot)
    (K : Type*) [CommRing K] [CharP K 2] :
    ((hL.tau K - hL'.tau K).natAbs : ℕ∞) ≤ gordianEdist L L' :=
  natAbs_sub_le_gordianEdist_of_isCrossingChange (fun h ↦ h.tau K)
    (fun h₁ h₂ hcc ↦ abs_tau_sub_le_one_of_isCrossingChange h₁ h₂ K hcc) hL hL'

/-- **Ozsváth--Szabó unknotting-number bound from `τ`**: over any field `K` of characteristic two,
every grid knot `L` satisfies `|τ(L)| ≤ u(L)`. -/
theorem natAbs_tau_le_unknottingNumber_grid_crossing_change {L : GridLink} (hL : L.IsKnot)
    (K : Type*) [Field K] [CharP K 2] :
    ((hL.tau K).natAbs : ℕ∞) ≤ L.unknottingNumber := by
  have h := abs_tau_sub_le_gordianEdist hL isKnot_unknot K
  rwa [tau_unknot K, sub_zero, gordianEdist_unknot_right] at h

/-- **Link-level single-crossing-change bound for polynomial torsion order**: over any field `K`
of characteristic two, across any crossing change between grid knots (whether column or row
cross-commutation), `|t_K(L) - t_K(L')| ≤ 1`. -/
theorem abs_torsionOrder_sub_le_one_of_isCrossingChange {L L' : GridLink} (hL : L.IsKnot)
    (hL' : L'.IsKnot) (K : Type*) [Field K] [CharP K 2] (h : IsCrossingChange L L') :
    |(hL.torsionOrder K : ℤ) - (hL'.torsionOrder K : ℤ)| ≤ 1 :=
  abs_sub_le_one_of_isCrossingChange_of_swapColumns (fun h' ↦ (h'.torsionOrder K : ℤ))
    (fun h' ↦ (h'.torsionOrder K : ℤ))
    (fun h' ↦ by rw [torsionOrder_toGridLink K h'])
    (fun h' ↦ by rw [GridDiagram.IsKnot.torsionOrder_transpose h' K])
    (fun h' _ hinter ↦ h'.abs_torsionOrder_swapColumns_sub_le_one K hinter) hL hL' h

/-- **Alishahi--Eftekhary Gordian-distance lower bound**: over any field `K` of characteristic
two, for any two grid knots `L` and `L'`, `|t_K(L) - t_K(L')| ≤ d_G(L, L')`. -/
theorem abs_torsionOrder_sub_le_gordianEdist {L L' : GridLink} (hL : L.IsKnot) (hL' : L'.IsKnot)
    (K : Type*) [Field K] [CharP K 2] :
    (((hL.torsionOrder K : ℤ) - (hL'.torsionOrder K : ℤ)).natAbs : ℕ∞) ≤ gordianEdist L L' :=
  natAbs_sub_le_gordianEdist_of_isCrossingChange (fun h ↦ (h.torsionOrder K : ℤ))
    (fun h₁ h₂ hcc ↦ abs_torsionOrder_sub_le_one_of_isCrossingChange h₁ h₂ K hcc) hL hL'

/-- **Alishahi--Eftekhary unknotting-number bound**: over any field `K` of characteristic two,
every grid knot `L` satisfies `t_K(L) ≤ u(L)`. -/
theorem torsionOrder_le_unknottingNumber {L : GridLink} (hL : L.IsKnot)
    (K : Type*) [Field K] [CharP K 2] :
    (hL.torsionOrder K : ℕ∞) ≤ L.unknottingNumber := by
  have h := abs_torsionOrder_sub_le_gordianEdist hL isKnot_unknot K
  rw [torsionOrder_unknot K, Nat.cast_zero, sub_zero, Int.natAbs_natCast,
    gordianEdist_unknot_right] at h
  exact h

end GridLink.IsKnot

namespace GridLink

/-- **Exact Milnor unknotting formula on grid links** (Kronheimer--Mrowka 1993;
Ozsváth--Stipsicz--Szabó 2015, Chapter 6): for all coprime `p + 1` and `q + 1`, the standard
`(p + 1, q + 1)` torus knot grid link has exact unknotting number `p * q / 2`. -/
theorem unknottingNumber_toGridLink_torusLink {p q : ℕ} (h : (p + 1).Coprime (q + 1)) :
    (GridDiagram.torusLink p q).toGridLink.unknottingNumber = ((p * q / 2 : ℕ) : ℕ∞) := by
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  refine le_antisymm (unknottingNumber_toGridLink_torusLink_le p q h) ?_
  have hL : (GridDiagram.torusLink p q).toGridLink.IsKnot :=
    (isKnot_toGridLink _).mpr ((GridDiagram.isKnot_torusLink_iff p q).mpr h)
  have hlo := IsKnot.natAbs_tau_le_unknottingNumber_grid_crossing_change hL (ZMod 2)
  rwa [natAbs_tau_toGridLink_torusLink (ZMod 2) h] at hlo

/-- Exact unknotting number of the `(2, 2k + 1)` torus knot grid link: `u(T_{2, 2k+1}) = k`. -/
theorem unknottingNumber_toGridLink_torusLink_one_two_mul (k : ℕ) :
    (GridDiagram.torusLink 1 (2 * k)).toGridLink.unknottingNumber = (k : ℕ∞) := by
  have hcop : (1 + 1).Coprime (2 * k + 1) :=
    (GridDiagram.isKnot_torusLink_iff 1 (2 * k)).mp (GridDiagram.isKnot_torusLink_one_two_mul k)
  rw [unknottingNumber_toGridLink_torusLink hcop, one_mul, Nat.mul_div_right k Nat.zero_lt_two]

/-- Exact unknotting number of the `(3, 4)` torus knot grid link: `u(T_{3,4}) = 3`. -/
theorem unknottingNumber_toGridLink_torusLink_two_three :
    (GridDiagram.torusLink 2 3).toGridLink.unknottingNumber = (3 : ℕ∞) := by
  simpa using unknottingNumber_toGridLink_torusLink (p := 2) (q := 3) (by decide)

/-- **Exact Gordian distance between `(2, 2k + 1)` torus knots**: for all `k, m : ℕ`,
`d_G(T_{2, 2k+1}, T_{2, 2m+1}) = |k - m|`. -/
theorem gordianEdist_toGridLink_torusLink_one_two_mul (k m : ℕ) :
    gordianEdist (GridDiagram.torusLink 1 (2 * k)).toGridLink
      (GridDiagram.torusLink 1 (2 * m)).toGridLink = (((k : ℤ) - m).natAbs : ℕ∞) := by
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  refine le_antisymm (gordianEdist_toGridLink_torusLink_one_two_mul_le k m) ?_
  have hlo := IsKnot.abs_tau_sub_le_gordianEdist
    (isKnot_toGridLink_torusLink_one_two_mul k)
    (isKnot_toGridLink_torusLink_one_two_mul m) (ZMod 2)
  rw [tau_toGridLink_torusLink_one_two_mul (ZMod 2) k,
    tau_toGridLink_torusLink_one_two_mul (ZMod 2) m] at hlo
  have heq : (-(k : ℤ) - -(m : ℤ)).natAbs = ((k : ℤ) - m).natAbs := by
    have hsub : -(k : ℤ) - -(m : ℤ) = -((k : ℤ) - m) := by ring
    rw [hsub, Int.natAbs_neg]
  rwa [heq] at hlo

end GridLink

namespace GridDiagram.IsKnot

/-- Helper: isomorphic Alexander-graded `K[U]`-modules have equivalent `IsTorsion` predicates. -/
private theorem isTorsion_iff_of_unblockedHomologyIsomorphic {n m : ℕ} {G : GridDiagram n}
    {G' : GridDiagram m} {hG : G.IsKnot} {hG' : G'.IsKnot} {K : Type*} [CommRing K] [CharP K 2]
    (h : hG.UnblockedHomologyIsomorphic hG' K) :
    let _ := hG.unblockedHomologyModule K
    let _ := hG'.unblockedHomologyModule K
    Module.IsTorsion (Polynomial K) (G.unblockedHomology K) ↔
      Module.IsTorsion (Polynomial K) (G'.unblockedHomology K) := by
  let _ := hG.unblockedHomologyModule K
  let _ := hG'.unblockedHomologyModule K
  obtain ⟨e, -⟩ := unblockedHomologyIsomorphic_def.mp h
  exact (Module.HasMutualXPowMaps.of_linearEquiv e).isTorsion_iff

/-- Helper: equal knot grid diagrams have equivalent `IsTorsion` predicates on `GH⁻`. -/
private theorem isTorsion_iff_of_eq {n : ℕ} {D₁ D₂ : GridDiagram n} (h₁ : D₁.IsKnot)
    (h₂ : D₂.IsKnot) (K : Type*) [CommRing K] [CharP K 2] (h : D₁ = D₂) :
    let _ := h₁.unblockedHomologyModule K
    let _ := h₂.unblockedHomologyModule K
    Module.IsTorsion (Polynomial K) (D₁.unblockedHomology K) ↔
      Module.IsTorsion (Polynomial K) (D₂.unblockedHomology K) := by
  subst h
  exact Iff.rfl

/-- Helper: a single crossing change between grid knots preserves whether `GH⁻` is torsion. -/
private theorem isTorsion_iff_of_isCrossingChange {n m : ℕ} {G : GridDiagram n}
    {G' : GridDiagram m} (hG : G.IsKnot) (hG' : G'.IsKnot) (K : Type*) [CommRing K] [CharP K 2]
    (h : GridLink.IsCrossingChange G.toGridLink G'.toGridLink) :
    let _ := hG.unblockedHomologyModule K
    let _ := hG'.unblockedHomologyModule K
    Module.IsTorsion (Polynomial K) (G.unblockedHomology K) ↔
      Module.IsTorsion (Polynomial K) (G'.unblockedHomology K) := by
  let _ := hG.unblockedHomologyModule K
  let _ := hG'.unblockedHomologyModule K
  obtain ⟨k, H, H', hcross, hHL, hH'L⟩ := (GridLink.isCrossingChange_iff _ _).mp h
  have hH : H.IsKnot := (GridLink.isKnot_toGridLink H).mp
    (hHL.symm ▸ (GridLink.isKnot_toGridLink G).mpr hG)
  have hH' : H'.IsKnot := (GridLink.isKnot_toGridLink H').mp
    (hH'L.symm ▸ (GridLink.isKnot_toGridLink G').mpr hG')
  have hm1 : G.MovesTo H := (G.toGridLink_eq_iff_movesTo).mp hHL.symm
  have hm2 : H'.MovesTo G' := (H'.toGridLink_eq_iff_movesTo).mp hH'L
  let _ := hH.unblockedHomologyModule K
  let _ := hH'.unblockedHomologyModule K
  have h1 := isTorsion_iff_of_unblockedHomologyIsomorphic
    (hG.unblockedHomologyIsomorphic_of_movesTo K hH hm1)
  have h2 := isTorsion_iff_of_unblockedHomologyIsomorphic
    (hH'.unblockedHomologyIsomorphic_of_movesTo K hG' hm2)
  have hmid : Module.IsTorsion (Polynomial K) (H.unblockedHomology K) ↔
      Module.IsTorsion (Polynomial K) (H'.unblockedHomology K) := by
    rcases (GridDiagram.isCrossCommutation_iff H H').mp hcross with hrow | hcol
    · obtain ⟨a, hinter, hswap⟩ := (GridDiagram.isColumnCrossCommutation_iff _ _).mp
        ((GridDiagram.isColumnCrossCommutation_transpose H H').mpr hrow)
      have hHt : H.transpose.IsKnot := (H.isKnot_transpose).mpr hH
      have hHt' : H'.transpose.IsKnot := (H'.isKnot_transpose).mpr hH'
      let _ := hHt.unblockedHomologyModule K
      let _ := hHt'.unblockedHomologyModule K
      let _ := (hHt.swapColumns a (finRotate k a)).unblockedHomologyModule K
      have ht1 := isTorsion_iff_of_unblockedHomologyIsomorphic
        (hH.unblockedHomologyIsomorphic_transpose K)
      have ht2 := isTorsion_iff_of_unblockedHomologyIsomorphic
        (hH'.unblockedHomologyIsomorphic_transpose K)
      have htswap : Module.IsTorsion (Polynomial K) (H.transpose.unblockedHomology K) ↔
          Module.IsTorsion (Polynomial K) (H'.transpose.unblockedHomology K) :=
        (hHt.hasMutualXPowMaps_swapColumns_one K hinter).isTorsion_iff.trans
          (isTorsion_iff_of_eq _ hHt' K hswap.symm)
      exact ht1.trans (htswap.trans ht2.symm)
    · obtain ⟨a, hinter, rfl⟩ := (GridDiagram.isColumnCrossCommutation_iff H H').mp hcol
      exact (hH.hasMutualXPowMaps_swapColumns_one K hinter).isTorsion_iff
  exact h1.trans (hmid.trans h2)

/-- **Non-torsion persistence under finite unknotting number**: over any field `K` of
characteristic two, every knot grid diagram `G` whose grid link has finite unknotting number has
non-torsion unblocked grid homology `GH⁻(G; K)`. -/
theorem not_isTorsion_unblockedHomology_of_unknottingNumber_ne_top {n : ℕ} {G : GridDiagram n}
    (hG : G.IsKnot) (K : Type*) [Field K] [CharP K 2]
    (h : G.toGridLink.unknottingNumber ≠ ⊤) :
    let _ := hG.unblockedHomologyModule K
    ¬ Module.IsTorsion (Polynomial K) (G.unblockedHomology K) := by
  dsimp only
  let _ := hG.unblockedHomologyModule K
  rw [GridLink.unknottingNumber_def] at h
  obtain ⟨p, -⟩ := SimpleGraph.exists_walk_of_edist_ne_top h
  suffices hwalk : ∀ {A B : GridLink} (q : GridLink.crossingChangeGraph.Walk A B)
      {nA nB : ℕ} {GA : GridDiagram nA} {GB : GridDiagram nB}
      (hGA : GA.IsKnot) (hGB : GB.IsKnot),
      GA.toGridLink = A → GB.toGridLink = B →
      (let _ := hGA.unblockedHomologyModule K
       let _ := hGB.unblockedHomologyModule K
       Module.IsTorsion (Polynomial K) (GA.unblockedHomology K) ↔
         Module.IsTorsion (Polynomial K) (GB.unblockedHomology K)) by
    have hiff := hwalk p hG (GridDiagram.isKnot_unknot 0) rfl (GridDiagram.toGridLink_unknot 0)
    intro hT
    have hT0 := hiff.mp hT
    have htor := GridDiagram.not_isTorsion_unblockedHomology_torusLink (p := 0) (q := 0)
      (by decide) K
    exact htor ((isTorsion_iff_of_eq ((GridDiagram.isKnot_torusLink_iff 0 0).mpr (by decide))
      (GridDiagram.isKnot_unknot 0) K (GridDiagram.torusLink_zero_right 0)).mpr hT0)
  intro A B q
  induction q with
  | nil =>
    intro _ _ GA GB hGA hGB hA hB
    have hmoves : GA.MovesTo GB := (GA.toGridLink_eq_iff_movesTo).mp (hA.trans hB.symm)
    exact isTorsion_iff_of_unblockedHomologyIsomorphic
      (hGA.unblockedHomologyIsomorphic_of_movesTo K hGB hmoves)
  | @cons u v w hadj q ih =>
    intro _ _ GA GB hGA hGB hA hB
    obtain ⟨⟨nv, Gv⟩, hGv_eq⟩ := v.exists_gridDiagram
    have hcc : GridLink.IsCrossingChange u v := (GridLink.crossingChangeGraph_adj.mp hadj).2
    have hGv : Gv.IsKnot := by
      rw [← GridLink.isKnot_toGridLink, hGv_eq, GridLink.isKnot_def, hcc.componentCount_eq,
        ← GridLink.isKnot_def, ← hA, GridLink.isKnot_toGridLink]
      exact hGA
    have hcc' : GridLink.IsCrossingChange GA.toGridLink Gv.toGridLink := by
      rwa [hA, hGv_eq]
    exact (isTorsion_iff_of_isCrossingChange hGA hGv K hcc').trans
      (ih hGv hGB hGv_eq hB)

end GridDiagram.IsKnot

end TauCeti
