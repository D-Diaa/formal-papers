/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.SphericalFlagVariety.PopovSliceE6
public import PaperLib.AlgebraicGeometry.SphericalFlagVariety.PopovTable

/-!
# Type $E_6$ Maximal-Parabolic Generic Multi-Transitivity Classification

This module classifies generic $n$-transitivity of a split simple algebraic group $G_D(K)$ of
type $E_6$ on maximal-parabolic flag varieties $G_D(K) / P_{\{i\}^c}(K)$ over an algebraically
closed field $K$ of characteristic zero. Here `i : Fin DynkinType.E6.rank` is $0$-indexed
(`i.1 ∈ {0, ..., 5}`) and corresponds to the $1$-indexed Bourbaki simple-root node
$p = i + 1 \in \{1, \dots, 6\}$ (`i.1 + 1`), omitting simple root $\alpha_{i + 1}$:
`IsGenericallyTransitiveOnFlag D K ({i}ᶜ) n ↔`
`n ≤ 2 ∨ DynkinType.E6.InPopovMaximalParabolicTable n (i.1 + 1)`.

All declarations live in `namespace TauCeti.PopovProof` and are completely unconditional under
standard Lean axioms
. Using the shell Lie algebra realization `shellLieEquivOfCartan` for `CartanMatrix.E 6`:
- Node `3` (Bourbaki `4`) carries at least `27` negative roots (`3 * 27 = 81 > 78 = dim E_6`),
  ruling out `n ≥ 3`.
- Node `1` (Bourbaki `2`) induces a $5$-grading with $1$-dimensional $\mathfrak{g}_2$ (highest
  root $\theta$, uniqueness from `PopovSliceE6`), obstructed at $n = 3$ via
  `not_isGenericallyTransitiveOnFlag_three_of_fiveGrading_injective`.
- Node `2` (Bourbaki `3`) is obstructed at $n = 3$ via `e6_node2_not_three` in `PopovSliceE6`.
- Node `0` (Bourbaki `1`) induces a $3$-grading with $16$-dimensional $\mathfrak{g}_{\pm 1}$:
  generic $4$-transitivity (hence also $3$-transitivity) holds via
  `isGenericallyTransitiveOnFlag_of_threeGrading_surjective` and a $32$-dimensional sparse integer
  preimage certificate for the Riccati differential on $\mathfrak{q}_{\{0\}^c}$, while $n \ge 5$
  fails by the dimension bound (`5 * 16 = 80 > 78 = dim E_6`).
- Nodes `4, 5` (Bourbaki `5, 6`) follow from nodes `2, 0` by the diagram involution `graphPermE6`.

## Main declarations

- `TauCeti.PopovProof.popov_typeE6_iff`: complete classification of generic $n$-transitivity of
  $G_D(K)$ on maximal-parabolic flag varieties $G_D(K) / P_{\{i\}^c}(K)$ for `DynkinType.E6`,
  matching `n ≤ 2 ∨ DynkinType.E6.InPopovMaximalParabolicTable n (i.1 + 1)` (equivalently,
  `n ≤ 2`, or `n ∈ {3, 4}` and `i.1 + 1 ∈ {1, 6}`).
-/

public section

namespace TauCeti.PopovProof

universe u

open TauCeti TauCeti.DynkinType
open PaperLib.AlgebraicGeometry.SphericalFlagVariety.ChevalleyParabolic
open PaperLib.AlgebraicGeometry.SphericalFlagVariety
open scoped TensorProduct _root_.Matrix

section TypeE6

/-! ### Section 1: $E_6$ Shell Setup and Helpers -/

private abbrev e6I0 : Fin DynkinType.E6.rank := ⟨0, by decide⟩

private abbrev e6I1 : Fin DynkinType.E6.rank := ⟨1, by decide⟩

private abbrev e6I2 : Fin DynkinType.E6.rank := ⟨2, by decide⟩

private abbrev e6I3 : Fin DynkinType.E6.rank := ⟨3, by decide⟩

private abbrev e6I4 : Fin DynkinType.E6.rank := ⟨4, by decide⟩

private abbrev e6I5 : Fin DynkinType.E6.rank := ⟨5, by decide⟩

private def e6r (x0 x1 x2 x3 x4 x5 : ℤ) : List ℤ :=
  [x0, x1, x2, x3, x4, x5]

private theorem vecOfList6_eq_iff (v : Fin 6 → ℤ) (c0 c1 c2 c3 c4 c5 : ℤ)
    (h0 : c0 = v 0) (h1 : c1 = v 1) (h2 : c2 = v 2)
    (h3 : c3 = v 3) (h4 : c4 = v 4) (h5 : c5 = v 5) :
    vecOfList 6 (e6r c0 c1 c2 c3 c4 c5) = v := by
  ext i; fin_cases i
  · exact vecOfList_length_getD.trans h0
  · exact vecOfList_length_getD.trans h1
  · exact vecOfList_length_getD.trans h2
  · exact vecOfList_length_getD.trans h3
  · exact vecOfList_length_getD.trans h4
  · exact vecOfList_length_getD.trans h5

private theorem e6_hCM : DynkinType.E6.cartanMatrixᵀ = CartanMatrix.E 6 := by
  rw [DynkinType.cartanMatrix_E6]; exact CartanMatrix.E_isSymm 6

private noncomputable abbrev e6Phi (K : Type u) [Field K] [IsAlgClosed K] [CharZero K]
    (ht : DynkinType.E6.Valid) :
    (K ⊗[ℚ] DynkinType.E6.lieAlgebra ht) ≃ₗ⁅K⁆
      (K ⊗[ℤ] _root_.Matrix.ShellLieAlgebra (CartanMatrix.E 6)) :=
  shellLieEquivOfCartan (t := .E6) (ht := ht) K (CartanMatrix.E 6)
    (hB := instFactPosDefE6) (hev := instFactEvenDiagE 6)
    (CartanMatrix.E_diag 6) (CartanMatrix.E_off_diag_nonpos 6) e6_hCM

private def e6SumSpec : List (List ℤ) → ShellSpec
  | [] => cartanSpec (vecZero 6)
  | r :: rest => addSpec 6 (rootSpec 6 r) (e6SumSpec rest)

private theorem e6SumSpec_valid {rs : List (List ℤ)} (hrs : rs.all (eIsRoot 6) = true) :
    (e6SumSpec rs).Valid 6 = true := by
  induction rs with
  | nil => exact cartanSpec_valid (vecZero_length 6)
  | cons r rest ih =>
    simp only [List.all_cons, Bool.and_eq_true] at hrs
    exact addSpec_valid (rootSpec_valid hrs.1) (ih hrs.2)

private theorem e6_shellRoot_mem_grade (K : Type u) [Field K] [IsAlgClosed K] [CharZero K]
    (ht : DynkinType.E6.Valid) (j : Fin DynkinType.E6.rank) (m : ℤ)
    (a : (CartanMatrix.E 6).normTwoShell) (ha : a.1 j = m) :
    (e6Phi K ht).symm (shellRoot (CartanMatrix.E 6) K a) ∈ gradeSubmodule .E6 ht j m K := by
  rw [shell_mem_gradeSubmodule_iff K (ht := ht) (CartanMatrix.E 6) (hB := instFactPosDefE6)
    (hev := instFactEvenDiagE 6) (CartanMatrix.E_diag 6) (CartanMatrix.E_off_diag_nonpos 6)
    e6_hCM j m]
  have happ : shellLieEquivOfCartan (t := .E6) (ht := ht) K (CartanMatrix.E 6)
      (hB := instFactPosDefE6) (hev := instFactEvenDiagE 6) (CartanMatrix.E_diag 6)
      (CartanMatrix.E_off_diag_nonpos 6) e6_hCM
      ((e6Phi K ht).symm (shellRoot (CartanMatrix.E 6) K a)) =
      shellRoot (CartanMatrix.E 6) K a := LieEquiv.apply_symm_apply (e6Phi K ht) _
  rw [happ]
  refine ⟨fun _ q ↦ shellBasis_repr_shellRoot_inl (CartanMatrix.E 6) K a q, fun c hc ↦ ?_⟩
  have hne : a ≠ c := fun heq ↦ hc (heq ▸ ha)
  exact (shellBasis_repr_shellRoot_inr (CartanMatrix.E 6) K a c).trans (by simp [hne])

private theorem e6_shellCartan_mem_grade_zero (K : Type u) [Field K] [IsAlgClosed K] [CharZero K]
    (ht : DynkinType.E6.Valid) (j : Fin DynkinType.E6.rank) (v : Fin 6 → ℤ) :
    (e6Phi K ht).symm (shellCartan (CartanMatrix.E 6) K v) ∈ gradeSubmodule .E6 ht j 0 K := by
  rw [shell_mem_gradeSubmodule_iff K (ht := ht) (CartanMatrix.E 6) (hB := instFactPosDefE6)
    (hev := instFactEvenDiagE 6) (CartanMatrix.E_diag 6) (CartanMatrix.E_off_diag_nonpos 6)
    e6_hCM j 0]
  have happ : shellLieEquivOfCartan (t := .E6) (ht := ht) K (CartanMatrix.E 6)
      (hB := instFactPosDefE6) (hev := instFactEvenDiagE 6) (CartanMatrix.E_diag 6)
      (CartanMatrix.E_off_diag_nonpos 6) e6_hCM
      ((e6Phi K ht).symm (shellCartan (CartanMatrix.E 6) K v)) =
      shellCartan (CartanMatrix.E 6) K v := LieEquiv.apply_symm_apply (e6Phi K ht) _
  rw [happ]
  exact ⟨fun h0 _ ↦ absurd rfl h0, fun c _ ↦ shellBasis_repr_shellCartan_inr _ K v c⟩

private theorem e6SumSpec_mem_grade (K : Type u) [Field K] [IsAlgClosed K] [CharZero K]
    (ht : DynkinType.E6.Valid) (j : Fin DynkinType.E6.rank) (m : ℤ) {rs : List (List ℤ)}
    (hrs : rs.all (fun r ↦ eIsRoot 6 r && decide (r.getD j.1 0 = m)) = true) :
    (e6Phi K ht).symm (evalShellK K (CartanMatrix.E 6) (e6SumSpec rs)) ∈
      gradeSubmodule .E6 ht j m K := by
  induction rs with
  | nil =>
    change (e6Phi K ht).symm (evalShellK K (CartanMatrix.E 6) (cartanSpec (vecZero 6))) ∈ _
    rw [evalShellK_cartanSpec]
    have hzero : shellCartan (CartanMatrix.E 6) K (vecOfList 6 (vecZero 6)) = 0 := by
      rw [show vecOfList 6 (vecZero 6) = 0 from by
        ext k; fin_cases k <;> exact vecOfList_length_getD]
      exact (shellBasis (CartanMatrix.E 6) K).repr.injective (by
        ext (q | c)
        · simp
        · simp)
    rw [hzero, map_zero]; exact Submodule.zero_mem _
  | cons r rest ih =>
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hrs
    change (e6Phi K ht).symm
      (evalShellK K (CartanMatrix.E 6) (addSpec 6 (rootSpec 6 r) (e6SumSpec rest))) ∈ _
    rw [evalShellK_addSpec, evalShellK_rootSpec K hrs.1.1, map_add]
    refine Submodule.add_mem _ (e6_shellRoot_mem_grade K ht j m _ ?_) (ih hrs.2)
    change vecOfList 6 r ⟨j.1, j.2⟩ = m
    rw [vecOfList_length_getD]; exact hrs.1.2

/-! ### Section 2: Node 3 (Bourbaki 4) Dimension Bound -/

private def e6Neg27Node3 : List (List ℤ) :=
  [ e6r (-1) (-2) (-2) (-3) (-2) (-1), e6r (-1) (-1) (-2) (-3) (-2) (-1),
    e6r (-1) (-1) (-2) (-2) (-2) (-1), e6r (-1) (-1) (-2) (-2) (-1) (-1),
    e6r (-1) (-1) (-2) (-2) (-1) 0, e6r (-1) (-1) (-1) (-2) (-2) (-1),
    e6r (-1) (-1) (-1) (-2) (-1) (-1), e6r (-1) (-1) (-1) (-2) (-1) 0,
    e6r (-1) (-1) (-1) (-1) (-1) (-1), e6r (-1) (-1) (-1) (-1) (-1) 0,
    e6r (-1) (-1) (-1) (-1) 0 0, e6r (-1) 0 (-1) (-1) (-1) (-1),
    e6r (-1) 0 (-1) (-1) (-1) 0, e6r (-1) 0 (-1) (-1) 0 0,
    e6r 0 (-1) (-1) (-2) (-2) (-1), e6r 0 (-1) (-1) (-2) (-1) (-1),
    e6r 0 (-1) (-1) (-2) (-1) 0, e6r 0 (-1) (-1) (-1) (-1) (-1),
    e6r 0 (-1) (-1) (-1) (-1) 0, e6r 0 (-1) (-1) (-1) 0 0,
    e6r 0 (-1) 0 (-1) (-1) (-1), e6r 0 (-1) 0 (-1) (-1) 0,
    e6r 0 (-1) 0 (-1) 0 0, e6r 0 0 (-1) (-1) (-1) (-1),
    e6r 0 0 (-1) (-1) (-1) 0, e6r 0 0 (-1) (-1) 0 0,
    e6r 0 0 0 (-1) (-1) (-1) ]

private theorem e6_neg27_node3_check :
    checkNegRootsList 6 3 e6Neg27Node3 = true := by decide

private theorem e6_node3_not_three {ht : DynkinType.E6.Valid}
    (D : DynkinType.ChevalleyDatum .E6 ht) (K : Type u) [Field K] [IsAlgClosed K] [CharZero K] :
    ¬ IsGenericallyTransitiveOnFlag D K ({e6I3}ᶜ) 3 := by
  intro h3
  have hdim := dim_bound_of_isGenericallyTransitiveOnFlag D K ({e6I3}ᶜ) 3 h3
  have hcard := shell_card_negRoots_ge_of_checkNegRootsList (ht := ht) K (CartanMatrix.E 6)
    (hB := instFactPosDefE6) (hev := instFactEvenDiagE 6) (CartanMatrix.E_diag 6)
    (CartanMatrix.E_off_diag_nonpos 6) e6_hCM rfl e6I3 e6Neg27Node3 e6_neg27_node3_check
  have hlen : e6Neg27Node3.length = 27 := by decide
  rw [hlen] at hcard
  simp only [DynkinType.rank_E6, DynkinType.numRoots_E6] at hdim
  have hle : 3 * 27 ≤ 6 + 72 := (Nat.mul_le_mul_left 3 hcard).trans hdim
  omega

/-! ### Section 3: Node 1 (Bourbaki 2) 5-Grading Obstruction (`n = 3`) -/

private theorem e6_dual_i1 :
    CartanMatrix.E 6 *ᵥ ![1, 2, 2, 3, 2, 1] = (1 : ℤ) • Pi.single (1 : Fin 6) 1 := by decide

private theorem e6_hself_i1 (ht : DynkinType.E6.Valid) (γ : Fin DynkinType.E6.numRoots) :
    rootCoord .E6 ht (longestRootPerm .E6 ht γ) e6I1 = -rootCoord .E6 ht γ e6I1 := by
  have h := e6_rootCoord_longestRootPerm ht γ e6I1
  rwa [show graphPermE6 e6I1 = e6I1 from graphPermE6_apply_one] at h

private def e6HighRoot : List ℤ := e6r 1 2 2 3 2 1

private def e6LowRoot : List ℤ := e6r (-1) (-2) (-2) (-3) (-2) (-1)

private def e6Node1W1 : List (List ℤ) :=
  [ e6r (-1) (-1) (-2) (-2) (-1) (-1), e6r 0 (-1) 0 (-1) (-1) 0 ]

private def e6Node1Y2 : List (List ℤ) := [ e6LowRoot ]

private theorem e6_node1_check :
    eIsRoot 6 e6HighRoot && eIsRoot 6 e6LowRoot &&
    e6Node1W1.all (fun r ↦ eIsRoot 6 r && decide (r.getD 1 0 = -1)) &&
    e6Node1Y2.all (fun r ↦ eIsRoot 6 r && decide (r.getD 1 0 = -2)) &&
    decide (rootCoeffSpec
      (iterBracketSpec 6 4 (e6SumSpec e6Node1W1) (rootSpec 6 e6HighRoot)) e6LowRoot = 6) &&
    decide (rootCoeffSpec
      (iterBracketSpec 6 2 (e6SumSpec e6Node1Y2) (rootSpec 6 e6HighRoot)) e6LowRoot = -2) =
      true := by decide

private theorem e6_node1_not_three {ht : DynkinType.E6.Valid}
    (D : DynkinType.ChevalleyDatum .E6 ht) (K : Type u) [Field K] [IsAlgClosed K] [CharZero K] :
    ¬ IsGenericallyTransitiveOnFlag D K ({e6I1}ᶜ) 3 := by
  let φ := e6Phi K ht
  let sb := shellBasis (CartanMatrix.E 6) K
  have hc := e6_node1_check
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
  have hHigh : eIsRoot 6 e6HighRoot = true := hc.1.1.1.1.1
  have hLow : eIsRoot 6 e6LowRoot = true := hc.1.1.1.1.2
  have hW1_all := hc.1.1.1.2
  have hY2_all := hc.1.1.2
  have hW1_val := hc.1.2
  have hY2_val := hc.2
  have hW1_r : e6Node1W1.all (eIsRoot 6) = true :=
    List.all_eq_true.mpr fun r hr ↦
      (Bool.and_eq_true _ _ |>.mp (List.all_eq_true.mp hW1_all r hr)).1
  have hY2_r : e6Node1Y2.all (eIsRoot 6) = true :=
    List.all_eq_true.mpr fun r hr ↦
      (Bool.and_eq_true _ _ |>.mp (List.all_eq_true.mp hY2_all r hr)).1
  have h5 : ∀ γ : Fin DynkinType.E6.numRoots, |rootCoord .E6 ht γ e6I1| ≤ 2 := by
    refine shell_abs_rootCoord_le (ht := ht) K (CartanMatrix.E 6) (hB := instFactPosDefE6)
      (hev := instFactEvenDiagE 6) (CartanMatrix.E_diag 6) (CartanMatrix.E_off_diag_nonpos 6)
      e6_hCM e6I1 (by omega) fun a ↦ ?_
    have hsq := abs_coord_le_of_dualVec (B := CartanMatrix.E 6) instFactPosDefE6.out
      (i := (1 : Fin 6)) (w := ![1, 2, 2, 3, 2, 1]) (d := 1) (by omega) e6_dual_i1 a
    have h4 : a.1 e6I1 ^ 2 ≤ 4 := by change 1 * a.1 e6I1 ^ 2 ≤ 2 * 2 at hsq; omega
    rw [abs_le]; constructor <;> nlinarith
  let raHigh : (CartanMatrix.E 6).normTwoShell :=
    ⟨vecOfList 6 e6HighRoot, ((eIsRoot_eq_true_iff 6 e6HighRoot).mp hHigh).2⟩
  let raLow : (CartanMatrix.E 6).normTwoShell :=
    ⟨vecOfList 6 e6LowRoot, ((eIsRoot_eq_true_iff 6 e6LowRoot).mp hLow).2⟩
  have h2_nonempty : ∃ γ : Fin DynkinType.E6.numRoots, rootCoord .E6 ht γ e6I1 = 2 := by
    obtain ⟨γ, _, hcoord, _⟩ := exists_chevalleySystem_eq_smul_shellRoot K (ht := ht)
      (CartanMatrix.E 6) (hB := instFactPosDefE6) (hev := instFactEvenDiagE 6)
      (CartanMatrix.E_diag 6) (CartanMatrix.E_off_diag_nonpos 6) e6_hCM raHigh
    refine ⟨γ, (hcoord e6I1).trans ?_⟩
    change vecOfList 6 e6HighRoot (1 : Fin 6) = 2
    rw [vecOfList_length_getD]; decide
  have hy_eq : ∀ y : gradeSubmodule .E6 ht e6I1 2 K,
      y.1 = sb.repr (φ y.1) (.inr raHigh) • φ.symm (shellRoot (CartanMatrix.E 6) K raHigh) := by
    intro y
    apply φ.injective
    rw [map_smul]
    change φ y.1 =
      sb.repr (φ y.1) (.inr raHigh) • φ (φ.symm (shellRoot (CartanMatrix.E 6) K raHigh))
    rw [LieEquiv.apply_symm_apply]
    apply sb.repr.injective
    rw [map_smul]
    obtain ⟨hyc, hyr⟩ := (shell_mem_gradeSubmodule_iff K (ht := ht) (CartanMatrix.E 6)
      (hB := instFactPosDefE6) (hev := instFactEvenDiagE 6) (CartanMatrix.E_diag 6)
      (CartanMatrix.E_off_diag_nonpos 6) e6_hCM e6I1 2 y.1).mp y.2
    ext (q | a)
    · rw [show sb.repr (φ y.1) (.inl q) = 0 from hyc (by decide) q, Finsupp.smul_apply,
        shellBasis_repr_shellRoot_inl, smul_zero]
    · by_cases ha : a.1 (1 : Fin 6) = 2
      · have ha_eq : raHigh = a := Subtype.ext (e6_node1_g2_unique ha).symm
        rw [Finsupp.smul_apply, smul_eq_mul, shellBasis_repr_shellRoot_inr]
        simp [ha_eq]
      · have hne : raHigh ≠ a := fun heq ↦ ha (by
          rw [← heq]; change vecOfList 6 e6HighRoot (1 : Fin 6) = 2
          rw [vecOfList_length_getD]; decide)
        rw [show sb.repr (φ y.1) (.inr a) = 0 from hyr a ha, Finsupp.smul_apply, smul_eq_mul,
          shellBasis_repr_shellRoot_inr]
        simp [hne]
  let W₁ : gradeSubmodule .E6 ht e6I1 (-1) K :=
    ⟨φ.symm (evalShellK K (CartanMatrix.E 6) (e6SumSpec e6Node1W1)),
      e6SumSpec_mem_grade K ht e6I1 (-1) hW1_all⟩
  let Y₂ : gradeSubmodule .E6 ht e6I1 (-2) K :=
    ⟨φ.symm (evalShellK K (CartanMatrix.E 6) (e6SumSpec e6Node1Y2)),
      e6SumSpec_mem_grade K ht e6I1 (-2) hY2_all⟩
  refine not_isGenericallyTransitiveOnFlag_three_of_fiveGrading_injective K D h5 (e6_hself_i1 ht)
    h2_nonempty W₁ (fun y hy ↦ ?_) Y₂ (fun y hy ↦ ?_)
  · have h0 :
        sb.repr (φ ⁅W₁.1, ⁅W₁.1, ⁅W₁.1, ⁅W₁.1, y.1⁆⁆⁆⁆) (.inr raLow) = 0 := by
      rw [hy, map_zero, map_zero, Finsupp.zero_apply]
    rw [hy_eq y, lie_smul, lie_smul, lie_smul, lie_smul, map_smul, map_smul, Finsupp.smul_apply,
      smul_eq_mul] at h0
    have hbr : φ ⁅W₁.1, ⁅W₁.1, ⁅W₁.1, ⁅W₁.1,
        φ.symm (shellRoot (CartanMatrix.E 6) K raHigh)⁆⁆⁆⁆ =
        evalShellK K (CartanMatrix.E 6)
          (iterBracketSpec 6 4 (e6SumSpec e6Node1W1) (rootSpec 6 e6HighRoot)) := by
      simp only [LieEquiv.map_lie, W₁, LieEquiv.apply_symm_apply]
      rw [← evalShellK_rootSpec K hHigh,
        ← evalShellK_bracketSpec K (e6SumSpec_valid hW1_r) (rootSpec_valid hHigh),
        ← evalShellK_bracketSpec K (e6SumSpec_valid hW1_r)
          (bracketSpec_valid (e6SumSpec_valid hW1_r) (rootSpec_valid hHigh)),
        ← evalShellK_bracketSpec K (e6SumSpec_valid hW1_r)
          (bracketSpec_valid (e6SumSpec_valid hW1_r)
            (bracketSpec_valid (e6SumSpec_valid hW1_r) (rootSpec_valid hHigh))),
        ← evalShellK_bracketSpec K (e6SumSpec_valid hW1_r)
          (bracketSpec_valid (e6SumSpec_valid hW1_r)
            (bracketSpec_valid (e6SumSpec_valid hW1_r)
              (bracketSpec_valid (e6SumSpec_valid hW1_r) (rootSpec_valid hHigh))))]
      rfl
    rw [hbr, shellBasis_repr_evalShellK_inr K
      (iterBracketSpec_valid 4 (e6SumSpec_valid hW1_r) (rootSpec_valid hHigh)) hLow,
      hW1_val] at h0
    have h6 : ((6 : ℤ) : K) ≠ 0 := by norm_num
    have hc0 : sb.repr (φ y.1) (.inr raHigh) = 0 := (mul_eq_zero.mp h0).resolve_right h6
    exact Subtype.ext ((hy_eq y).trans (by rw [hc0, zero_smul]; rfl))
  · have h0 : sb.repr (φ ⁅Y₂.1, ⁅Y₂.1, y.1⁆⁆) (.inr raLow) = 0 := by
      rw [hy, map_zero, map_zero, Finsupp.zero_apply]
    rw [hy_eq y, lie_smul, lie_smul, map_smul, map_smul, Finsupp.smul_apply, smul_eq_mul] at h0
    have hbr : φ ⁅Y₂.1, ⁅Y₂.1, φ.symm (shellRoot (CartanMatrix.E 6) K raHigh)⁆⁆ =
        evalShellK K (CartanMatrix.E 6)
          (iterBracketSpec 6 2 (e6SumSpec e6Node1Y2) (rootSpec 6 e6HighRoot)) := by
      simp only [LieEquiv.map_lie, Y₂, LieEquiv.apply_symm_apply]
      rw [← evalShellK_rootSpec K hHigh,
        ← evalShellK_bracketSpec K (e6SumSpec_valid hY2_r) (rootSpec_valid hHigh),
        ← evalShellK_bracketSpec K (e6SumSpec_valid hY2_r)
          (bracketSpec_valid (e6SumSpec_valid hY2_r) (rootSpec_valid hHigh))]
      rfl
    rw [hbr, shellBasis_repr_evalShellK_inr K
      (iterBracketSpec_valid 2 (e6SumSpec_valid hY2_r) (rootSpec_valid hHigh)) hLow,
      hY2_val] at h0
    have hm2 : ((-2 : ℤ) : K) ≠ 0 := by norm_num
    have hc0 : sb.repr (φ y.1) (.inr raHigh) = 0 := (mul_eq_zero.mp h0).resolve_right hm2
    exact Subtype.ext ((hy_eq y).trans (by rw [hc0, zero_smul]; rfl))

/-! ### Section 4: Node 0 (Bourbaki 1) 3-Grading (`n = 4` POS, `n ≥ 5` NEG) -/

private theorem e6_dual_i0 :
    CartanMatrix.E 6 *ᵥ ![4, 3, 5, 6, 4, 2] = (3 : ℤ) • Pi.single (0 : Fin 6) 1 := by decide

private theorem e6_hopp_i0 (ht : DynkinType.E6.Valid) (γ : Fin DynkinType.E6.numRoots) :
    rootCoord .E6 ht (longestRootPerm .E6 ht γ) e6I0 = -rootCoord .E6 ht γ e6I5 := by
  have hgp : graphPermE6 e6I0 = e6I5 := graphPermE6_apply_zero
  rw [← hgp]
  exact e6_rootCoord_longestRootPerm ht γ e6I0

private theorem e6_node0_three_grading (K : Type u) [Field K] [IsAlgClosed K] [CharZero K]
    (ht : DynkinType.E6.Valid) :
    ∀ γ : Fin DynkinType.E6.numRoots, |rootCoord .E6 ht γ e6I0| ≤ 1 := by
  refine shell_abs_rootCoord_le (ht := ht) K (CartanMatrix.E 6) (hB := instFactPosDefE6)
    (hev := instFactEvenDiagE 6) (CartanMatrix.E_diag 6) (CartanMatrix.E_off_diag_nonpos 6)
    e6_hCM e6I0 (by omega) fun a ↦ ?_
  have hsq := abs_coord_le_of_dualVec (B := CartanMatrix.E 6) instFactPosDefE6.out
    (i := (0 : Fin 6)) (w := ![4, 3, 5, 6, 4, 2]) (d := 3) (by omega) e6_dual_i0 a
  have h2 : a.1 e6I0 ^ 2 ≤ 2 := by change 3 * a.1 e6I0 ^ 2 ≤ 2 * 4 at hsq; omega
  rw [abs_le]; constructor <;> nlinarith

private def e6Node0X0 : List (List ℤ) :=
  [ e6r (-1) 0 (-1) (-1) (-1) 0, e6r (-1) (-1) (-1) (-1) 0 0,
    e6r (-1) (-1) (-1) (-2) (-2) (-1), e6r (-1) (-2) (-2) (-3) (-2) (-1) ]

private def e6Node0X1 : List (List ℤ) :=
  [ e6r (-1) 0 0 0 0 0, e6r (-1) (-1) (-1) (-2) (-1) (-1),
    e6r (-1) (-1) (-1) (-2) (-1) 0, e6r (-1) (-1) (-2) (-2) (-1) 0,
    e6r (-1) (-1) (-2) (-2) (-2) (-1) ]

private def e6Node0Gm1 : List (List ℤ) :=
  [ e6r (-1) (-2) (-2) (-3) (-2) (-1), e6r (-1) (-1) (-2) (-3) (-2) (-1),
    e6r (-1) (-1) (-2) (-2) (-2) (-1), e6r (-1) (-1) (-2) (-2) (-1) (-1),
    e6r (-1) (-1) (-2) (-2) (-1) 0, e6r (-1) (-1) (-1) (-2) (-2) (-1),
    e6r (-1) (-1) (-1) (-2) (-1) (-1), e6r (-1) (-1) (-1) (-2) (-1) 0,
    e6r (-1) (-1) (-1) (-1) (-1) (-1), e6r (-1) (-1) (-1) (-1) (-1) 0,
    e6r (-1) (-1) (-1) (-1) 0 0, e6r (-1) 0 (-1) (-1) (-1) (-1),
    e6r (-1) 0 (-1) (-1) (-1) 0, e6r (-1) 0 (-1) (-1) 0 0,
    e6r (-1) 0 (-1) 0 0 0, e6r (-1) 0 0 0 0 0 ]

private def e6Node0Gens : List (Nat × List ℤ) :=
  [ (0, e6r 1 0 0 0 0 0), (0, e6r 0 1 0 0 0 0),
    (0, e6r 0 0 1 0 0 0), (0, e6r 0 0 0 1 0 0),
    (0, e6r 0 0 0 0 1 0), (0, e6r 0 0 0 0 0 1),
    (1, e6r 0 (-1) (-1) (-2) (-2) (-1)), (1, e6r 0 (-1) (-1) (-2) (-1) (-1)),
    (1, e6r 0 (-1) (-1) (-2) (-1) 0), (1, e6r 0 (-1) (-1) (-1) (-1) (-1)),
    (1, e6r 0 (-1) (-1) (-1) (-1) 0), (1, e6r 0 (-1) (-1) (-1) 0 0),
    (1, e6r 0 (-1) 0 (-1) (-1) (-1)), (1, e6r 0 (-1) 0 (-1) 0 0),
    (1, e6r 0 (-1) 0 0 0 0), (1, e6r 0 0 (-1) (-1) (-1) (-1)),
    (1, e6r 0 0 (-1) (-1) (-1) 0), (1, e6r 0 0 (-1) (-1) 0 0),
    (1, e6r 0 0 (-1) 0 0 0), (1, e6r 0 0 0 (-1) (-1) (-1)),
    (1, e6r 0 0 0 (-1) (-1) 0), (1, e6r 0 0 0 (-1) 0 0),
    (1, e6r 0 0 0 0 (-1) (-1)), (1, e6r 0 0 0 0 0 (-1)),
    (1, e6r 0 0 0 0 1 0), (1, e6r 0 0 0 1 0 0),
    (1, e6r 0 0 0 1 1 0), (1, e6r 0 0 1 1 1 0),
    (1, e6r 0 1 0 0 0 0), (1, e6r 0 1 0 1 0 0),
    (2, e6r 1 0 0 0 0 0), (2, e6r 1 0 1 1 1 0) ]

private def e6Node0Pre : List (ℤ × List (Nat × ℤ)) :=
  [ (1, [(1, -1), (3, -1), (4, -1), (8, 1), (12, 1), (13, 1), (20, -1)]),
    (3, [(0, 1), (2, 2), (3, 3), (4, 1), (5, 2), (7, -3)]),
    (1, [(9, 1), (10, 1), (25, 1)]),
    (3, [(0, 1), (2, 2), (4, 1), (5, 2), (6, 3), (8, 3), (9, -3), (10, -3), (11, -3), (15, 3),
      (16, 3), (22, -3), (25, -3), (26, -3), (29, 3)]),
    (12, [(0, -4), (1, -12), (2, -2), (3, -18), (4, -16), (5, -2), (8, 12), (10, -6), (11, 6),
      (12, 12), (13, 12), (20, -12), (25, -6), (30, 3), (31, -3)]),
    (1, [(12, -1), (13, -1), (20, 1)]),
    (1, [(19, -1), (21, -1)]),
    (1, [(20, -1)]),
    (3, [(0, 1), (1, -3), (2, 2), (3, -3), (4, -2), (5, 2), (6, 3), (8, 6), (12, 3), (13, 3),
      (20, -3), (22, -3)]),
    (1, [(14, 1)]),
    (12, [(0, -4), (2, -2), (3, 6), (4, 8), (5, -2), (8, -12), (10, 6), (11, -6), (25, 6),
      (30, 3), (31, 3)]),
    (3, [(0, 2), (2, 4), (3, 6), (4, 2), (5, 4), (7, -3), (19, -3), (21, -3), (23, -3),
      (24, -3), (28, -3)]),
    (12, [(0, -4), (2, -2), (3, -6), (4, -4), (5, -2), (10, 6), (11, -6), (12, 12), (13, 12),
      (20, -12), (25, 6), (30, 3), (31, 3)]),
    (3, [(0, -1), (2, -2), (3, -3), (4, -1), (5, -2), (7, 3), (28, 3)]),
    (4, [(1, 4), (2, -2), (3, 6), (4, 4), (5, -2), (6, -4), (8, -8), (10, 2), (11, 2),
      (12, -4), (13, -4), (20, 4), (22, 4), (25, 2), (26, 4), (30, -1), (31, 1)]),
    (12, [(0, -4), (2, -2), (3, -6), (4, -4), (5, -2), (10, 6), (11, -6), (13, -12), (20, 12),
      (25, 6), (27, -12), (30, 3), (31, -3)]),
    (1, [(13, -1), (20, 1)]),
    (1, [(21, -1)]),
    (3, [(0, -1), (2, -2), (4, -1), (5, -2), (8, -3)]),
    (3, [(0, -1), (2, -2), (3, -3), (4, -1), (5, -2), (7, 3), (19, 3), (21, 3), (24, 3), (28, 3)]),
    (4, [(2, -2), (3, -2), (5, 2), (8, 4), (10, -2), (11, 2), (12, -4), (13, -4), (20, 4),
      (25, -2), (30, -1), (31, -1)]),
    (1, [(1, 1), (3, 1), (4, 1), (6, -1), (8, -1), (12, -1), (13, -1), (20, 1)]),
    (3, [(0, -1), (2, -2), (3, -3), (4, -1), (5, -2)]),
    (1, [(8, -1)]),
    (1, [(10, 1), (13, -1), (20, 1), (25, 1)]),
    (1, [(10, -1), (13, 1), (20, -1)]),
    (12, [(0, -4), (2, -2), (3, -6), (4, -4), (5, -2), (10, -6), (11, -6), (25, -6), (30, 3),
      (31, -3)]),
    (3, [(0, 1), (2, 2), (4, 1), (5, 2), (6, 3), (8, 3), (9, -3), (10, -3), (11, -3), (16, 3),
      (21, -3), (22, -3), (25, -3), (26, -3), (29, 3)]),
    (12, [(0, -4), (1, -12), (2, -2), (3, -18), (4, -16), (5, -2), (8, 12), (10, -6), (11, 6),
      (12, 12), (13, 12), (16, -12), (20, -12), (21, 12), (25, -6), (30, 3), (31, -3)]),
    (3, [(0, -1), (2, -2), (3, -3), (4, -1), (5, -2), (7, 3), (17, -3)]),
    (12, [(0, 4), (2, 14), (3, 18), (4, 4), (5, 2), (7, -12), (8, -12), (9, -12), (10, -6),
      (11, -6), (12, 12), (13, 12), (18, -12), (19, -12), (20, -12), (21, -12), (24, -12),
      (25, -6), (28, -12), (30, 3), (31, 3)]),
    (4, [(2, 2), (3, 2), (5, 2), (8, 4), (10, -2), (11, 2), (25, -2), (30, -1), (31, -1)]) ]

private def e6Node0GenOk (g : Nat × List ℤ) : Bool :=
  match g.1 with
  | 0 => g.2.length == 6
  | 1 => eIsRoot 6 g.2 && decide (g.2.getD 0 0 = 0 ∧ g.2.getD 5 0 ≤ 0)
  | 2 => eIsRoot 6 g.2 && decide (g.2.getD 0 0 = 1 ∧ g.2.getD 5 0 ≤ 0)
  | _ => false

private def e6Node0ImgSpec (g : Nat × List ℤ) (X : ShellSpec) : ShellSpec :=
  match g.1 with
  | 0 => bracketSpec 6 (cartanSpec g.2) X
  | 1 => bracketSpec 6 (rootSpec 6 g.2) X
  | _ => bracketSpec 6 (bracketSpec 6 (rootSpec 6 g.2) X) X

private def e6Node0Mat : List (List ℤ) :=
  let sX0 := e6SumSpec e6Node0X0
  let sX1 := e6SumSpec e6Node0X1
  e6Node0Gens.map fun g ↦
    e6Node0Gm1.map (rootCoeffSpec (e6Node0ImgSpec g sX0)) ++
      e6Node0Gm1.map (rootCoeffSpec (e6Node0ImgSpec g sX1))

private def e6Node0CheckPreRow (mat : List (List ℤ)) (k : Nat)
    (pre : ℤ × List (Nat × ℤ)) : Bool :=
  decide (pre.1 ≠ 0) &&
    pre.2.all (fun p ↦ decide (p.1 < 32)) &&
    (List.finRange 32).all fun m ↦
      let lhs := (pre.2.map fun p ↦ p.2 * (mat.getD p.1 []).getD m.1 0).sum
      decide (lhs = if m.1 = k then pre.1 else 0)

private theorem e6_node0_roots_check :
    checkNegRootsList 6 0 e6Node0Gm1 &&
    e6Node0X0.all (fun r ↦ eIsRoot 6 r && decide (r.getD 0 0 = -1)) &&
    e6Node0X1.all (fun r ↦ eIsRoot 6 r && decide (r.getD 0 0 = -1)) &&
    e6Node0Gm1.all (fun r ↦ eIsRoot 6 r && decide (r.getD 0 0 = -1)) &&
    e6Node0Gens.all e6Node0GenOk = true := by decide

private theorem e6_node0_gm1_nodup : e6Node0Gm1.Nodup := by decide

private theorem e6_node0_surj_check :
    let mat := e6Node0Mat
    (List.finRange 32).all (fun k ↦
      e6Node0CheckPreRow mat k.1 (e6Node0Pre.getD k.1 (0, []))) = true := by decide

private def e6SignPm (b : Bool) : ℤ := if b then 1 else -1

private def e6Node0FromU (u0 u1 u2 u3 u4 : ℤ) : List ℤ :=
  e6r (-1) (-((u0 + u1 + u2 + u3 + u4 + 3) / 4)) (-((u0 + u1 + u2 + u3 - u4 + 5) / 4))
    (-((u0 + u1 + u2 + 3) / 2)) (-((u0 + u1 + 2) / 2)) (-((u0 + 1) / 2))

private theorem e6_node0_gm1_bool5 :
    ∀ b0 b1 b2 b3 b4 : Bool,
      let u0 := e6SignPm b0; let u1 := e6SignPm b1; let u2 := e6SignPm b2
      let u3 := e6SignPm b3; let u4 := e6SignPm b4
      (u0 + u1 + u2 + u3 + u4 + 3) % 4 = 0 →
      e6Node0FromU u0 u1 u2 u3 u4 ∈ e6Node0Gm1 := by decide

private theorem e6_odd_sq_ge_one {z : ℤ} (hodd : z % 2 ≠ 0) : 1 ≤ z ^ 2 := by
  rcases le_or_gt z (-1) with h | h
  · nlinarith
  · have h1 : 1 ≤ z := by omega
    nlinarith

private theorem e6_exists_signPm {z : ℤ} (hz : z ^ 2 ≤ 1) (hodd : z % 2 ≠ 0) :
    ∃ b : Bool, e6SignPm b = z := by
  rcases le_or_gt z (-2) with h | h
  · nlinarith
  · rcases le_or_gt 2 z with h2 | h2
    · nlinarith
    · have hc : z = -1 ∨ z = 1 := by omega
      rcases hc with rfl | rfl
      · exact ⟨false, rfl⟩
      · exact ⟨true, rfl⟩

private theorem e6_node0_gm1_classify {a : (CartanMatrix.E 6).normTwoShell}
    (h0 : a.1 e6I0 < 0) : a.1 ∈ e6Node0Gm1.map (vecOfList 6) := by
  let na : (CartanMatrix.E 6).normTwoShell :=
    ⟨-a.1, _root_.Matrix.neg_mem_normTwoShell.mpr a.2⟩
  have hsos := e6_quad_sos na
  have hnn : 0 ≤ (2 * na.1 5 - na.1 0) ^ 2 ∧ 0 ≤ (2 * (na.1 4 - na.1 5) - na.1 0) ^ 2 ∧
      0 ≤ (2 * (na.1 3 - na.1 4) - na.1 0) ^ 2 ∧
      0 ≤ (2 * (na.1 1 + na.1 2 - na.1 3) - na.1 0) ^ 2 ∧
      0 ≤ (2 * (na.1 1 - na.1 2) + na.1 0) ^ 2 :=
    ⟨sq_nonneg _, sq_nonneg _, sq_nonneg _, sq_nonneg _, sq_nonneg _⟩
  have hna_pos : 0 < na.1 0 := by change 0 < -a.1 e6I0; omega
  have hna0 : na.1 0 = 1 := by
    have hlt2 : na.1 0 < 2 := by by_contra hge; nlinarith
    omega
  rw [hna0] at hsos
  have g0 := e6_odd_sq_ge_one (z := 2 * na.1 5 - 1) (by omega)
  have g1 := e6_odd_sq_ge_one (z := 2 * (na.1 4 - na.1 5) - 1) (by omega)
  have g2 := e6_odd_sq_ge_one (z := 2 * (na.1 3 - na.1 4) - 1) (by omega)
  have g3 := e6_odd_sq_ge_one (z := 2 * (na.1 1 + na.1 2 - na.1 3) - 1) (by omega)
  have g4 := e6_odd_sq_ge_one (z := 2 * (na.1 1 - na.1 2) + 1) (by omega)
  obtain ⟨b0, hb0⟩ := e6_exists_signPm (z := 2 * na.1 5 - 1) (by omega) (by omega)
  obtain ⟨b1, hb1⟩ := e6_exists_signPm (z := 2 * (na.1 4 - na.1 5) - 1) (by omega) (by omega)
  obtain ⟨b2, hb2⟩ := e6_exists_signPm (z := 2 * (na.1 3 - na.1 4) - 1) (by omega) (by omega)
  obtain ⟨b3, hb3⟩ :=
    e6_exists_signPm (z := 2 * (na.1 1 + na.1 2 - na.1 3) - 1) (by omega) (by omega)
  obtain ⟨b4, hb4⟩ := e6_exists_signPm (z := 2 * (na.1 1 - na.1 2) + 1) (by omega) (by omega)
  have hmod : (e6SignPm b0 + e6SignPm b1 + e6SignPm b2 +
      e6SignPm b3 + e6SignPm b4 + 3) % 4 = 0 := by
    rw [hb0, hb1, hb2, hb3, hb4]; omega
  refine List.mem_map.mpr ⟨e6Node0FromU (e6SignPm b0) (e6SignPm b1) (e6SignPm b2)
    (e6SignPm b3) (e6SignPm b4), e6_node0_gm1_bool5 b0 b1 b2 b3 b4 hmod, ?_⟩
  have hneg : ∀ k : Fin 6, na.1 k = -a.1 k := fun _ ↦ rfl
  dsimp only [e6Node0FromU]
  exact vecOfList6_eq_iff a.1 _ _ _ _ _ _
    (by have := hneg 0; omega)
    (by rw [hb0, hb1, hb2, hb3, hb4]; have := hneg 1; omega)
    (by rw [hb0, hb1, hb2, hb3, hb4]; have := hneg 2; omega)
    (by rw [hb0, hb1, hb2]; have := hneg 3; omega)
    (by rw [hb0, hb1]; have := hneg 4; omega)
    (by rw [hb0]; have := hneg 5; omega)

private theorem e6_node0_not_five {ht : DynkinType.E6.Valid}
    (D : DynkinType.ChevalleyDatum .E6 ht) (K : Type u) [Field K] [IsAlgClosed K] [CharZero K] :
    ¬ IsGenericallyTransitiveOnFlag D K ({e6I0}ᶜ) 5 := by
  intro h5
  have hc := e6_node0_roots_check
  simp only [Bool.and_eq_true] at hc
  have hdim := dim_bound_of_isGenericallyTransitiveOnFlag D K ({e6I0}ᶜ) 5 h5
  have hcard := shell_card_negRoots_ge_of_checkNegRootsList (ht := ht) K (CartanMatrix.E 6)
    (hB := instFactPosDefE6) (hev := instFactEvenDiagE 6) (CartanMatrix.E_diag 6)
    (CartanMatrix.E_off_diag_nonpos 6) e6_hCM rfl e6I0 e6Node0Gm1 hc.1.1.1.1
  have hlen : e6Node0Gm1.length = 16 := by decide
  rw [hlen] at hcard
  simp only [DynkinType.rank_E6, DynkinType.numRoots_E6] at hdim
  have hle : 5 * 16 ≤ 6 + 72 := (Nat.mul_le_mul_left 5 hcard).trans hdim
  omega

private theorem e6_node0_mat_getD {j m : Nat} (hj : j < 32) (hm : m < 32) :
    (e6Node0Mat.getD j []).getD m 0 =
      if m < 16 then
        rootCoeffSpec (e6Node0ImgSpec (e6Node0Gens.getD j (0, [])) (e6SumSpec e6Node0X0))
          (e6Node0Gm1.getD m [])
      else
        rootCoeffSpec (e6Node0ImgSpec (e6Node0Gens.getD j (0, [])) (e6SumSpec e6Node0X1))
          (e6Node0Gm1.getD (m - 16) []) := by
  have hlenG : e6Node0Gens.length = 32 := by decide
  have hlenN : e6Node0Gm1.length = 16 := by decide
  have hlenM : e6Node0Mat.length = 32 := by
    change (e6Node0Gens.map _).length = 32; simp [hlenG]
  rw [List.getD_eq_getElem?_getD (l := e6Node0Mat),
    List.getElem?_eq_getElem (by omega : j < e6Node0Mat.length), Option.getD_some]
  change ((e6Node0Gens.map (fun g ↦
    e6Node0Gm1.map (rootCoeffSpec (e6Node0ImgSpec g (e6SumSpec e6Node0X0))) ++
      e6Node0Gm1.map (rootCoeffSpec (e6Node0ImgSpec g (e6SumSpec e6Node0X1)))))[j]'(by
        simp only [List.length_map, hlenG]; omega)).getD m 0 = _
  rw [List.getElem_map]
  have hlenRow :
      (e6Node0Gm1.map (rootCoeffSpec (e6Node0ImgSpec e6Node0Gens[j] (e6SumSpec e6Node0X0))) ++
        e6Node0Gm1.map (rootCoeffSpec (e6Node0ImgSpec e6Node0Gens[j] (e6SumSpec e6Node0X1)))).length
        = 32 := by simp [hlenN]
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : m < _), Option.getD_some]
  have hgetG : e6Node0Gens.getD j (0, []) = e6Node0Gens[j]'(by omega) := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
  rw [hgetG]
  by_cases hm16 : m < 16
  · simp only [hm16, ↓reduceIte]
    have hlenL :
        (e6Node0Gm1.map
          (rootCoeffSpec (e6Node0ImgSpec e6Node0Gens[j] (e6SumSpec e6Node0X0)))).length = 16 := by
      simp [hlenN]
    rw [List.getElem_append_left (by omega), List.getElem_map,
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : m < e6Node0Gm1.length),
      Option.getD_some]
  · simp only [hm16, ↓reduceIte]
    have hlenL :
        (e6Node0Gm1.map
          (rootCoeffSpec (e6Node0ImgSpec e6Node0Gens[j] (e6SumSpec e6Node0X0)))).length = 16 := by
      simp [hlenN]
    rw [List.getElem_append_right (by omega), List.getElem_map,
      List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by omega : m - 16 < e6Node0Gm1.length), Option.getD_some]
    refine congrArg (rootCoeffSpec _) ?_
    congr 1

private noncomputable def e6Node0GenElem {ht : DynkinType.E6.Valid}
    (K : Type u) [Field K] [IsAlgClosed K] [CharZero K]
    (g : Nat × List ℤ) : K ⊗[ℚ] DynkinType.E6.lieAlgebra ht :=
  match g.1 with
  | 0 => (e6Phi K ht).symm (evalShellK K (CartanMatrix.E 6) (cartanSpec g.2))
  | 1 => (e6Phi K ht).symm (evalShellK K (CartanMatrix.E 6) (rootSpec 6 g.2))
  | _ => (2 : K) • (e6Phi K ht).symm (evalShellK K (CartanMatrix.E 6) (rootSpec 6 g.2))

private theorem e6_node0_gen_mem_q0 {ht : DynkinType.E6.Valid}
    (D : DynkinType.ChevalleyDatum .E6 ht) (K : Type u) [Field K] [IsAlgClosed K] [CharZero K]
    (g : Nat × List ℤ) (hg : e6Node0GenOk g = true) :
    e6Node0GenElem (ht := ht) K g ∈ parabolicIntersectOpp D K ({e6I0}ᶜ) := by
  rcases g with ⟨tag, v⟩
  match tag with
  | 0 =>
    simp only [e6Node0GenElem]
    rw [shell_mem_parabolicIntersectOpp_iff D K (CartanMatrix.E 6) (hB := instFactPosDefE6)
      (hev := instFactEvenDiagE 6) (CartanMatrix.E_diag 6) (CartanMatrix.E_off_diag_nonpos 6)
      e6_hCM (e6_hopp_i0 ht)]
    intro a _
    have happ : shellLieEquivOfCartan (t := .E6) (ht := ht) K (CartanMatrix.E 6)
        (hB := instFactPosDefE6) (hev := instFactEvenDiagE 6) (CartanMatrix.E_diag 6)
        (CartanMatrix.E_off_diag_nonpos 6) e6_hCM
        ((e6Phi K ht).symm (evalShellK K (CartanMatrix.E 6) (cartanSpec v))) =
        evalShellK K (CartanMatrix.E 6) (cartanSpec v) := LieEquiv.apply_symm_apply (e6Phi K ht) _
    rw [happ, evalShellK_cartanSpec]
    exact shellBasis_repr_shellCartan_inr (CartanMatrix.E 6) K _ a
  | 1 =>
    simp only [e6Node0GenOk, Bool.and_eq_true, decide_eq_true_eq] at hg
    simp only [e6Node0GenElem]
    rw [shell_mem_parabolicIntersectOpp_iff D K (CartanMatrix.E 6) (hB := instFactPosDefE6)
      (hev := instFactEvenDiagE 6) (CartanMatrix.E_diag 6) (CartanMatrix.E_off_diag_nonpos 6)
      e6_hCM (e6_hopp_i0 ht)]
    intro a ha
    have happ : shellLieEquivOfCartan (t := .E6) (ht := ht) K (CartanMatrix.E 6)
        (hB := instFactPosDefE6) (hev := instFactEvenDiagE 6) (CartanMatrix.E_diag 6)
        (CartanMatrix.E_off_diag_nonpos 6) e6_hCM
        ((e6Phi K ht).symm (evalShellK K (CartanMatrix.E 6) (rootSpec 6 v))) =
        evalShellK K (CartanMatrix.E 6) (rootSpec 6 v) := LieEquiv.apply_symm_apply (e6Phi K ht) _
    rw [happ, evalShellK_rootSpec K hg.1]
    have hne : (⟨vecOfList 6 v, ((eIsRoot_eq_true_iff 6 v).mp hg.1).2⟩ :
        (CartanMatrix.E 6).normTwoShell) ≠ a := by
      intro heq
      have h0 : vecOfList 6 v (0 : Fin 6) = a.1 e6I0 := congrFun (congrArg Subtype.val heq) 0
      have h5 : vecOfList 6 v (5 : Fin 6) = a.1 e6I5 := congrFun (congrArg Subtype.val heq) 5
      rw [vecOfList_length_getD] at h0 h5
      change v.getD 0 0 = a.1 e6I0 at h0
      change v.getD 5 0 = a.1 e6I5 at h5
      rcases ha with hlt | hgt <;> omega
    exact (shellBasis_repr_shellRoot_inr (CartanMatrix.E 6) K _ a).trans (by simp [hne])
  | 2 =>
    simp only [e6Node0GenOk, Bool.and_eq_true, decide_eq_true_eq] at hg
    simp only [e6Node0GenElem]
    refine Submodule.smul_mem (parabolicIntersectOpp D K ({e6I0}ᶜ)).toSubmodule (2 : K) ?_
    change _ ∈ parabolicIntersectOpp D K ({e6I0}ᶜ)
    rw [shell_mem_parabolicIntersectOpp_iff D K (CartanMatrix.E 6) (hB := instFactPosDefE6)
      (hev := instFactEvenDiagE 6) (CartanMatrix.E_diag 6) (CartanMatrix.E_off_diag_nonpos 6)
      e6_hCM (e6_hopp_i0 ht)]
    intro a ha
    have happ : shellLieEquivOfCartan (t := .E6) (ht := ht) K (CartanMatrix.E 6)
        (hB := instFactPosDefE6) (hev := instFactEvenDiagE 6) (CartanMatrix.E_diag 6)
        (CartanMatrix.E_off_diag_nonpos 6) e6_hCM
        ((e6Phi K ht).symm (evalShellK K (CartanMatrix.E 6) (rootSpec 6 v))) =
        evalShellK K (CartanMatrix.E 6) (rootSpec 6 v) := LieEquiv.apply_symm_apply (e6Phi K ht) _
    rw [happ, evalShellK_rootSpec K hg.1]
    have hne : (⟨vecOfList 6 v, ((eIsRoot_eq_true_iff 6 v).mp hg.1).2⟩ :
        (CartanMatrix.E 6).normTwoShell) ≠ a := by
      intro heq
      have h0 : vecOfList 6 v (0 : Fin 6) = a.1 e6I0 := congrFun (congrArg Subtype.val heq) 0
      have h5 : vecOfList 6 v (5 : Fin 6) = a.1 e6I5 := congrFun (congrArg Subtype.val heq) 5
      rw [vecOfList_length_getD] at h0 h5
      change v.getD 0 0 = a.1 e6I0 at h0
      change v.getD 5 0 = a.1 e6I5 at h5
      rcases ha with hlt | hgt <;> omega
    exact (shellBasis_repr_shellRoot_inr (CartanMatrix.E 6) K _ a).trans (by simp [hne])
  | n + 3 =>
    simp only [e6Node0GenOk, Bool.false_eq_true] at hg

private theorem e6_node0_gen_riccati {ht : DynkinType.E6.Valid}
    (K : Type u) [Field K] [IsAlgClosed K] [CharZero K]
    (g : Nat × List ℤ) (hg : e6Node0GenOk g = true)
    (Xspec : ShellSpec) (hXv : Xspec.Valid 6 = true) :
    e6Phi K ht
      (⁅(gradeProj .E6 ht e6I0 0 K (e6Node0GenElem (ht := ht) K g)).1,
          (e6Phi K ht).symm (evalShellK K (CartanMatrix.E 6) Xspec)⁆ +
        (2⁻¹ : K) • ⁅⁅(gradeProj .E6 ht e6I0 1 K (e6Node0GenElem (ht := ht) K g)).1,
          (e6Phi K ht).symm (evalShellK K (CartanMatrix.E 6) Xspec)⁆,
          (e6Phi K ht).symm (evalShellK K (CartanMatrix.E 6) Xspec)⁆) =
      evalShellK K (CartanMatrix.E 6) (e6Node0ImgSpec g Xspec) := by
  rcases g with ⟨tag, v⟩
  match tag with
  | 0 =>
    simp only [e6Node0GenOk, beq_iff_eq] at hg
    simp only [e6Node0GenElem, e6Node0ImgSpec]
    have hmem0 : (e6Phi K ht).symm (evalShellK K (CartanMatrix.E 6) (cartanSpec v)) ∈
        gradeSubmodule .E6 ht e6I0 0 K := by
      rw [evalShellK_cartanSpec]
      exact e6_shellCartan_mem_grade_zero K ht e6I0 _
    have hp0 : (gradeProj .E6 ht e6I0 0 K
        ((e6Phi K ht).symm (evalShellK K (CartanMatrix.E 6) (cartanSpec v)))).1 =
        (e6Phi K ht).symm (evalShellK K (CartanMatrix.E 6) (cartanSpec v)) :=
      congrArg Subtype.val (gradeProj_apply_mem K e6I0 0 ⟨_, hmem0⟩)
    have hp1 : (gradeProj .E6 ht e6I0 1 K
        ((e6Phi K ht).symm (evalShellK K (CartanMatrix.E 6) (cartanSpec v)))).1 = 0 :=
      congrArg Subtype.val (gradeProj_apply_mem_ne K e6I0 (by decide) hmem0)
    rw [hp0, hp1, zero_lie, zero_lie, smul_zero, add_zero, LieEquiv.map_lie,
      LieEquiv.apply_symm_apply, LieEquiv.apply_symm_apply,
      evalShellK_bracketSpec K (cartanSpec_valid hg) hXv]
  | 1 =>
    simp only [e6Node0GenOk, Bool.and_eq_true, decide_eq_true_eq] at hg
    simp only [e6Node0GenElem, e6Node0ImgSpec]
    have hmem0 : (e6Phi K ht).symm (evalShellK K (CartanMatrix.E 6) (rootSpec 6 v)) ∈
        gradeSubmodule .E6 ht e6I0 0 K := by
      rw [evalShellK_rootSpec K hg.1]
      refine e6_shellRoot_mem_grade K ht e6I0 0 _ ?_
      change vecOfList 6 v (0 : Fin 6) = 0
      rw [vecOfList_length_getD]; exact hg.2.1
    have hp0 : (gradeProj .E6 ht e6I0 0 K
        ((e6Phi K ht).symm (evalShellK K (CartanMatrix.E 6) (rootSpec 6 v)))).1 =
        (e6Phi K ht).symm (evalShellK K (CartanMatrix.E 6) (rootSpec 6 v)) :=
      congrArg Subtype.val (gradeProj_apply_mem K e6I0 0 ⟨_, hmem0⟩)
    have hp1 : (gradeProj .E6 ht e6I0 1 K
        ((e6Phi K ht).symm (evalShellK K (CartanMatrix.E 6) (rootSpec 6 v)))).1 = 0 :=
      congrArg Subtype.val (gradeProj_apply_mem_ne K e6I0 (by decide) hmem0)
    rw [hp0, hp1, zero_lie, zero_lie, smul_zero, add_zero, LieEquiv.map_lie,
      LieEquiv.apply_symm_apply, LieEquiv.apply_symm_apply,
      evalShellK_bracketSpec K (rootSpec_valid hg.1) hXv]
  | 2 =>
    simp only [e6Node0GenOk, Bool.and_eq_true, decide_eq_true_eq] at hg
    simp only [e6Node0GenElem, e6Node0ImgSpec]
    have hmem1 : (2 : K) • (e6Phi K ht).symm (evalShellK K (CartanMatrix.E 6) (rootSpec 6 v)) ∈
        gradeSubmodule .E6 ht e6I0 1 K := by
      refine Submodule.smul_mem _ _ ?_
      rw [evalShellK_rootSpec K hg.1]
      refine e6_shellRoot_mem_grade K ht e6I0 1 _ ?_
      change vecOfList 6 v (0 : Fin 6) = 1
      rw [vecOfList_length_getD]; exact hg.2.1
    have hp0 : (gradeProj .E6 ht e6I0 0 K
        ((2 : K) • (e6Phi K ht).symm (evalShellK K (CartanMatrix.E 6) (rootSpec 6 v)))).1 = 0 :=
      congrArg Subtype.val (gradeProj_apply_mem_ne K e6I0 (by decide) hmem1)
    have hp1 : (gradeProj .E6 ht e6I0 1 K
        ((2 : K) • (e6Phi K ht).symm (evalShellK K (CartanMatrix.E 6) (rootSpec 6 v)))).1 =
        (2 : K) • (e6Phi K ht).symm (evalShellK K (CartanMatrix.E 6) (rootSpec 6 v)) :=
      congrArg Subtype.val (gradeProj_apply_mem K e6I0 1 ⟨_, hmem1⟩)
    rw [hp0, hp1, zero_lie, zero_add, smul_lie, smul_lie, smul_smul,
      inv_mul_cancel₀ (two_ne_zero : (2 : K) ≠ 0), one_smul,
      LieEquiv.map_lie, LieEquiv.map_lie, LieEquiv.apply_symm_apply, LieEquiv.apply_symm_apply,
      evalShellK_bracketSpec K (bracketSpec_valid (rootSpec_valid hg.1) hXv) hXv,
      evalShellK_bracketSpec K (rootSpec_valid hg.1) hXv]
  | n + 3 =>
    simp only [e6Node0GenOk, Bool.false_eq_true] at hg

private theorem e6_node0_imgSpec_valid {g : Nat × List ℤ} (hg : e6Node0GenOk g = true)
    {Xspec : ShellSpec} (hXv : Xspec.Valid 6 = true) :
    (e6Node0ImgSpec g Xspec).Valid 6 = true := by
  rcases g with ⟨tag, v⟩
  match tag with
  | 0 =>
    simp only [e6Node0GenOk, beq_iff_eq] at hg
    exact bracketSpec_valid (cartanSpec_valid hg) hXv
  | 1 =>
    simp only [e6Node0GenOk, Bool.and_eq_true] at hg
    exact bracketSpec_valid (rootSpec_valid hg.1) hXv
  | 2 =>
    simp only [e6Node0GenOk, Bool.and_eq_true] at hg
    exact bracketSpec_valid (bracketSpec_valid (rootSpec_valid hg.1) hXv) hXv
  | n + 3 =>
    simp only [e6Node0GenOk, Bool.false_eq_true] at hg

private theorem e6_node0_checkPreRow_spec (mat : List (List ℤ)) (k : Fin 32)
    (pre : ℤ × List (Nat × ℤ))
    (hchk : e6Node0CheckPreRow mat k.1 pre = true) :
    pre.1 ≠ 0 ∧
      pre.2.all (fun p ↦ decide (p.1 < 32)) = true ∧
      ∀ m : Fin 32,
        (pre.2.map fun p ↦ p.2 * (mat.getD p.1 []).getD m.1 0).sum =
          if m.1 = k.1 then pre.1 else 0 := by
  simp only [e6Node0CheckPreRow, Bool.and_eq_true, decide_eq_true_eq] at hchk
  refine ⟨hchk.1.1, hchk.1.2, fun m ↦ ?_⟩
  exact of_decide_eq_true (List.all_eq_true.mp hchk.2 m (List.mem_finRange m))

private def e6Node0NegRoot
    (hgm1 : e6Node0Gm1.all (fun r ↦ eIsRoot 6 r && decide (r.getD 0 0 = -1)) = true)
    (m : Fin 16) : (CartanMatrix.E 6).normTwoShell :=
  have hlenN : e6Node0Gm1.length = 16 := by decide
  have hm : m.1 < e6Node0Gm1.length := by omega
  have hmr := (Bool.and_eq_true _ _ |>.mp
    (List.all_eq_true.mp hgm1 _ (List.getElem_mem hm))).1
  ⟨vecOfList 6 (e6Node0Gm1[m.1]'hm), ((eIsRoot_eq_true_iff 6 _).mp hmr).2⟩

private theorem e6_node0_negRoot_lt
    (hgm1 : e6Node0Gm1.all (fun r ↦ eIsRoot 6 r && decide (r.getD 0 0 = -1)) = true)
    (m : Fin 16) : (e6Node0NegRoot hgm1 m).1 e6I0 < 0 := by
  have hlenN : e6Node0Gm1.length = 16 := by decide
  have hm : m.1 < e6Node0Gm1.length := by omega
  have hmc := Bool.and_eq_true _ _ |>.mp (List.all_eq_true.mp hgm1 _ (List.getElem_mem hm))
  have hval := of_decide_eq_true hmc.2
  change vecOfList 6 (e6Node0Gm1[m.1]'hm) (0 : Fin 6) < 0
  rw [vecOfList_length_getD]
  change (e6Node0Gm1[m.1]'hm).getD 0 0 < 0
  omega

private theorem e6_node0_negRoot_inj
    (hgm1 : e6Node0Gm1.all (fun r ↦ eIsRoot 6 r && decide (r.getD 0 0 = -1)) = true)
    (k m : Fin 16) : e6Node0NegRoot hgm1 k = e6Node0NegRoot hgm1 m ↔ k = m := by
  have hlenN : e6Node0Gm1.length = 16 := by decide
  have hk : k.1 < e6Node0Gm1.length := by omega
  have hm : m.1 < e6Node0Gm1.length := by omega
  have hkr := (Bool.and_eq_true _ _ |>.mp
    (List.all_eq_true.mp hgm1 _ (List.getElem_mem hk))).1
  have hmr := (Bool.and_eq_true _ _ |>.mp
    (List.all_eq_true.mp hgm1 _ (List.getElem_mem hm))).1
  rw [Subtype.ext_iff]
  change vecOfList 6 (e6Node0Gm1[k.1]'hk) = vecOfList 6 (e6Node0Gm1[m.1]'hm) ↔ k = m
  rw [vecOfList_eq_iff ((eIsRoot_eq_true_iff 6 _).mp hkr).1
    ((eIsRoot_eq_true_iff 6 _).mp hmr).1]
  constructor
  · intro h; exact Fin.ext ((List.Nodup.getElem_inj_iff e6_node0_gm1_nodup).mp h)
  · intro h; subst h; rfl

private noncomputable def e6Node0NegVec {ht : DynkinType.E6.Valid}
    (K : Type u) [Field K] [IsAlgClosed K] [CharZero K]
    (hgm1 : e6Node0Gm1.all (fun r ↦ eIsRoot 6 r && decide (r.getD 0 0 = -1)) = true)
    (m : Fin 16) : negUnipotentSubmodule .E6 ht ({e6I0}ᶜ) K :=
  ⟨(e6Phi K ht).symm (shellRoot (CartanMatrix.E 6) K (e6Node0NegRoot hgm1 m)), by
    rw [shell_mem_negUnipotentSubmodule_iff K (ht := ht) (CartanMatrix.E 6)
      (hB := instFactPosDefE6) (hev := instFactEvenDiagE 6)
      (CartanMatrix.E_diag 6) (CartanMatrix.E_off_diag_nonpos 6) e6_hCM e6I0]
    have happ : shellLieEquivOfCartan (t := .E6) (ht := ht) K (CartanMatrix.E 6)
        (hB := instFactPosDefE6) (hev := instFactEvenDiagE 6)
        (CartanMatrix.E_diag 6) (CartanMatrix.E_off_diag_nonpos 6) e6_hCM
        ((e6Phi K ht).symm (shellRoot (CartanMatrix.E 6) K (e6Node0NegRoot hgm1 m))) =
        shellRoot (CartanMatrix.E 6) K (e6Node0NegRoot hgm1 m) :=
      LieEquiv.apply_symm_apply (e6Phi K ht) _
    rw [happ]
    refine ⟨fun q ↦ shellBasis_repr_shellRoot_inl _ K _ q, fun a ha ↦ ?_⟩
    have hne : e6Node0NegRoot hgm1 m ≠ a := fun heq ↦ by
      have := e6_node0_negRoot_lt hgm1 m; rw [heq] at this; omega
    exact (shellBasis_repr_shellRoot_inr _ K _ a).trans (by simp [hne])⟩

private theorem e6_node0_heq_of_gm1 {ht : DynkinType.E6.Valid}
    (K : Type u) [Field K] [IsAlgClosed K] [CharZero K]
    (hgm1 : e6Node0Gm1.all (fun r ↦ eIsRoot 6 r && decide (r.getD 0 0 = -1)) = true)
    (u v : negUnipotentSubmodule .E6 ht ({e6I0}ᶜ) K)
    (hcoords : ∀ m : Fin 16,
      (shellBasis (CartanMatrix.E 6) K).repr (e6Phi K ht u.1) (.inr (e6Node0NegRoot hgm1 m)) =
        (shellBasis (CartanMatrix.E 6) K).repr (e6Phi K ht v.1) (.inr (e6Node0NegRoot hgm1 m))) :
    u = v := by
  have hlenN : e6Node0Gm1.length = 16 := by decide
  apply Subtype.ext; apply (e6Phi K ht).injective
  apply (shellBasis (CartanMatrix.E 6) K).repr.injective
  obtain ⟨hcu, hru⟩ := (shell_mem_negUnipotentSubmodule_iff K (ht := ht) (CartanMatrix.E 6)
    (hB := instFactPosDefE6) (hev := instFactEvenDiagE 6)
    (CartanMatrix.E_diag 6) (CartanMatrix.E_off_diag_nonpos 6) e6_hCM e6I0 u.1).mp u.2
  obtain ⟨hcv, hrv⟩ := (shell_mem_negUnipotentSubmodule_iff K (ht := ht) (CartanMatrix.E 6)
    (hB := instFactPosDefE6) (hev := instFactEvenDiagE 6)
    (CartanMatrix.E_diag 6) (CartanMatrix.E_off_diag_nonpos 6) e6_hCM e6I0 v.1).mp v.2
  ext (q | a)
  · exact (hcu q).trans (hcv q).symm
  · by_cases ha : 0 ≤ a.1 e6I0
    · exact (hru a ha).trans (hrv a ha).symm
    · push Not at ha
      obtain ⟨r, hr, hreq⟩ := List.mem_map.mp (e6_node0_gm1_classify ha)
      obtain ⟨idx, hidx_lt, hidx_eq⟩ := List.getElem_of_mem hr
      have ha_eq : a = e6Node0NegRoot hgm1 ⟨idx, by omega⟩ :=
        Subtype.ext (by rw [← hreq, ← hidx_eq]; rfl)
      rw [ha_eq]; exact hcoords ⟨idx, by omega⟩

private noncomputable def e6Node0CoordOf {ht : DynkinType.E6.Valid}
    (K : Type u) [Field K] [IsAlgClosed K] [CharZero K]
    (hgm1 : e6Node0Gm1.all (fun r ↦ eIsRoot 6 r && decide (r.getD 0 0 = -1)) = true)
    (y : Fin 2 → negUnipotentSubmodule .E6 ht ({e6I0}ᶜ) K) (m : Fin 32) : K :=
  if hm : m.1 < 16 then
    (shellBasis (CartanMatrix.E 6) K).repr (e6Phi K ht (y 0).1)
      (.inr (e6Node0NegRoot hgm1 ⟨m.1, hm⟩))
  else
    (shellBasis (CartanMatrix.E 6) K).repr (e6Phi K ht (y 1).1)
      (.inr (e6Node0NegRoot hgm1 ⟨m.1 - 16, by omega⟩))

private theorem e6_node0_heq_target {ht : DynkinType.E6.Valid}
    (K : Type u) [Field K] [IsAlgClosed K] [CharZero K]
    (hgm1 : e6Node0Gm1.all (fun r ↦ eIsRoot 6 r && decide (r.getD 0 0 = -1)) = true)
    (u v : Fin 2 → negUnipotentSubmodule .E6 ht ({e6I0}ᶜ) K)
    (hcoords : ∀ m : Fin 32, e6Node0CoordOf K hgm1 u m = e6Node0CoordOf K hgm1 v m) :
    u = v := by
  funext s
  fin_cases s
  · refine e6_node0_heq_of_gm1 K hgm1 (u 0) (v 0) fun m ↦ ?_
    have h := hcoords ⟨m.1, by omega⟩
    simp only [e6Node0CoordOf, m.2, ↓reduceDIte] at h
    exact h
  · refine e6_node0_heq_of_gm1 K hgm1 (u 1) (v 1) fun m ↦ ?_
    have h := hcoords ⟨m.1 + 16, by omega⟩
    have hnot : ¬ (m.1 + 16 < 16) := by omega
    have hsub : (⟨m.1 + 16 - 16, by omega⟩ : Fin 16) = m := Fin.ext (by dsimp; omega)
    simp only [e6Node0CoordOf, hnot, ↓reduceDIte, hsub] at h
    exact h

private noncomputable def e6Node0TargetVec {ht : DynkinType.E6.Valid}
    (K : Type u) [Field K] [IsAlgClosed K] [CharZero K]
    (hgm1 : e6Node0Gm1.all (fun r ↦ eIsRoot 6 r && decide (r.getD 0 0 = -1)) = true)
    (k : Fin 32) : Fin 2 → negUnipotentSubmodule .E6 ht ({e6I0}ᶜ) K :=
  if hk : k.1 < 16 then
    fun s ↦ if s = 0 then e6Node0NegVec K hgm1 ⟨k.1, hk⟩ else 0
  else
    fun s ↦ if s = 1 then e6Node0NegVec K hgm1 ⟨k.1 - 16, by omega⟩ else 0

private theorem e6_node0_coord_target {ht : DynkinType.E6.Valid}
    (K : Type u) [Field K] [IsAlgClosed K] [CharZero K]
    (hgm1 : e6Node0Gm1.all (fun r ↦ eIsRoot 6 r && decide (r.getD 0 0 = -1)) = true)
    (k m : Fin 32) :
    e6Node0CoordOf (ht := ht) K hgm1 (e6Node0TargetVec K hgm1 k) m =
      if m.1 = k.1 then 1 else 0 := by
  by_cases hk : k.1 < 16 <;> by_cases hm : m.1 < 16
  · have ht1 : e6Node0TargetVec (ht := ht) K hgm1 k =
        fun s ↦ if s = 0 then e6Node0NegVec K hgm1 ⟨k.1, hk⟩ else 0 := by
      simp only [e6Node0TargetVec, hk, ↓reduceDIte]
    have hc1 : e6Node0CoordOf (ht := ht) K hgm1 (e6Node0TargetVec K hgm1 k) m =
        (shellBasis (CartanMatrix.E 6) K).repr (e6Phi K ht (e6Node0TargetVec K hgm1 k 0).1)
          (.inr (e6Node0NegRoot hgm1 ⟨m.1, hm⟩)) := by
      simp only [e6Node0CoordOf, hm, ↓reduceDIte]
    rw [hc1, ht1]
    simp only [↓reduceIte, show e6Phi K ht (e6Node0NegVec (ht := ht) K hgm1 ⟨k.1, hk⟩).1 =
        shellRoot (CartanMatrix.E 6) K (e6Node0NegRoot hgm1 ⟨k.1, hk⟩) from
        LieEquiv.apply_symm_apply (e6Phi K ht) _,
      shellBasis_repr_shellRoot_inr]
    by_cases hmk : m.1 = k.1
    · have heq : (⟨k.1, hk⟩ : Fin 16) = ⟨m.1, hm⟩ := Fin.ext hmk.symm
      simp [hmk, heq]
    · have hne : e6Node0NegRoot hgm1 ⟨k.1, hk⟩ ≠ e6Node0NegRoot hgm1 ⟨m.1, hm⟩ :=
        mt (e6_node0_negRoot_inj hgm1 _ _).mp (fun h ↦ hmk (congrArg Fin.val h).symm)
      simp [hmk, hne]
  · have ht1 : e6Node0TargetVec (ht := ht) K hgm1 k =
        fun s ↦ if s = 0 then e6Node0NegVec K hgm1 ⟨k.1, hk⟩ else 0 := by
      simp only [e6Node0TargetVec, hk, ↓reduceDIte]
    have hc1 : e6Node0CoordOf (ht := ht) K hgm1 (e6Node0TargetVec K hgm1 k) m =
        (shellBasis (CartanMatrix.E 6) K).repr (e6Phi K ht (e6Node0TargetVec K hgm1 k 1).1)
          (.inr (e6Node0NegRoot hgm1 ⟨m.1 - 16, by omega⟩)) := by
      simp only [e6Node0CoordOf, hm, ↓reduceDIte]
    have hne : m.1 ≠ k.1 := by omega
    rw [hc1, ht1]; simp [hne]
  · have ht1 : e6Node0TargetVec (ht := ht) K hgm1 k =
        fun s ↦ if s = 1 then e6Node0NegVec K hgm1 ⟨k.1 - 16, by omega⟩ else 0 := by
      simp only [e6Node0TargetVec, hk, ↓reduceDIte]
    have hc1 : e6Node0CoordOf (ht := ht) K hgm1 (e6Node0TargetVec K hgm1 k) m =
        (shellBasis (CartanMatrix.E 6) K).repr (e6Phi K ht (e6Node0TargetVec K hgm1 k 0).1)
          (.inr (e6Node0NegRoot hgm1 ⟨m.1, hm⟩)) := by
      simp only [e6Node0CoordOf, hm, ↓reduceDIte]
    have hne : m.1 ≠ k.1 := by omega
    rw [hc1, ht1]; simp [hne]
  · have ht1 : e6Node0TargetVec (ht := ht) K hgm1 k =
        fun s ↦ if s = 1 then e6Node0NegVec K hgm1 ⟨k.1 - 16, by omega⟩ else 0 := by
      simp only [e6Node0TargetVec, hk, ↓reduceDIte]
    have hc1 : e6Node0CoordOf (ht := ht) K hgm1 (e6Node0TargetVec K hgm1 k) m =
        (shellBasis (CartanMatrix.E 6) K).repr (e6Phi K ht (e6Node0TargetVec K hgm1 k 1).1)
          (.inr (e6Node0NegRoot hgm1 ⟨m.1 - 16, by omega⟩)) := by
      simp only [e6Node0CoordOf, hm, ↓reduceDIte]
    rw [hc1, ht1]
    simp only [↓reduceIte,
      show e6Phi K ht (e6Node0NegVec (ht := ht) K hgm1 ⟨k.1 - 16, by omega⟩).1 =
        shellRoot (CartanMatrix.E 6) K (e6Node0NegRoot hgm1 ⟨k.1 - 16, by omega⟩) from
        LieEquiv.apply_symm_apply (e6Phi K ht) _,
      shellBasis_repr_shellRoot_inr]
    by_cases hmk : m.1 = k.1
    · have heq : (⟨k.1 - 16, by omega⟩ : Fin 16) = ⟨m.1 - 16, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      simp [hmk, heq]
    · have hne : e6Node0NegRoot hgm1 ⟨k.1 - 16, by omega⟩ ≠
          e6Node0NegRoot hgm1 ⟨m.1 - 16, by omega⟩ :=
        mt (e6_node0_negRoot_inj hgm1 _ _).mp
          (fun h ↦ hmk (by have := congrArg Fin.val h; dsimp at this; omega))
      simp [hmk, hne]

private theorem e6_node0_coord_add {ht : DynkinType.E6.Valid}
    (K : Type u) [Field K] [IsAlgClosed K] [CharZero K]
    (hgm1 : e6Node0Gm1.all (fun r ↦ eIsRoot 6 r && decide (r.getD 0 0 = -1)) = true)
    (u v : Fin 2 → negUnipotentSubmodule .E6 ht ({e6I0}ᶜ) K) (m : Fin 32) :
    e6Node0CoordOf K hgm1 (u + v) m =
      e6Node0CoordOf K hgm1 u m + e6Node0CoordOf K hgm1 v m := by
  dsimp only [e6Node0CoordOf]
  split_ifs <;> simp only [Pi.add_apply, Submodule.coe_add, map_add, Finsupp.add_apply]

private theorem e6_node0_coord_smul {ht : DynkinType.E6.Valid}
    (K : Type u) [Field K] [IsAlgClosed K] [CharZero K]
    (hgm1 : e6Node0Gm1.all (fun r ↦ eIsRoot 6 r && decide (r.getD 0 0 = -1)) = true)
    (r : K) (u : Fin 2 → negUnipotentSubmodule .E6 ht ({e6I0}ᶜ) K) (m : Fin 32) :
    e6Node0CoordOf K hgm1 (r • u) m = r * e6Node0CoordOf K hgm1 u m := by
  dsimp only [e6Node0CoordOf]
  split_ifs <;> simp only [Pi.smul_apply, SetLike.val_smul, map_smul, Finsupp.smul_apply,
    smul_eq_mul]

private theorem e6_node0_coord_zero {ht : DynkinType.E6.Valid}
    (K : Type u) [Field K] [IsAlgClosed K] [CharZero K]
    (hgm1 : e6Node0Gm1.all (fun r ↦ eIsRoot 6 r && decide (r.getD 0 0 = -1)) = true)
    (m : Fin 32) :
    e6Node0CoordOf (ht := ht) K hgm1 0 m = 0 := by
  dsimp only [e6Node0CoordOf]
  split_ifs <;> simp only [Pi.zero_apply, ZeroMemClass.coe_zero, map_zero, Finsupp.zero_apply]

private theorem e6_node0_hspan_target {ht : DynkinType.E6.Valid}
    (K : Type u) [Field K] [IsAlgClosed K] [CharZero K]
    (hgm1 : e6Node0Gm1.all (fun r ↦ eIsRoot 6 r && decide (r.getD 0 0 = -1)) = true) :
    Submodule.span K (Set.range (e6Node0TargetVec (ht := ht) K hgm1)) = ⊤ := by
  rw [eq_top_iff]
  intro y _
  have hy_eq : y = ∑ k : Fin 32,
      e6Node0CoordOf K hgm1 y k • e6Node0TargetVec (ht := ht) K hgm1 k := by
    refine e6_node0_heq_target K hgm1 y _ fun m ↦ ?_
    have hsum : ∀ (S : Finset (Fin 32))
        (f : Fin 32 → Fin 2 → negUnipotentSubmodule .E6 ht ({e6I0}ᶜ) K),
        e6Node0CoordOf K hgm1 (∑ k ∈ S, f k) m = ∑ k ∈ S, e6Node0CoordOf K hgm1 (f k) m := by
      intro S f
      induction S using Finset.induction_on with
      | empty => simp [e6_node0_coord_zero]
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, e6_node0_coord_add, ih]
    rw [hsum, Finset.sum_eq_single m]
    · rw [e6_node0_coord_smul, e6_node0_coord_target]; simp
    · intro k _ hkm
      rw [e6_node0_coord_smul, e6_node0_coord_target]
      have hne : m.1 ≠ k.1 := fun h ↦ hkm (Fin.ext h.symm)
      simp [hne]
    · intro hm; exact absurd (Finset.mem_univ m) hm
  rw [hy_eq]
  exact Submodule.sum_mem _ fun k _ ↦
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)

private theorem e6_node0_fRiccati_surj {ht : DynkinType.E6.Valid}
    (K : Type u) [Field K] [IsAlgClosed K] [CharZero K]
    (hgm1 : e6Node0Gm1.all (fun r ↦ eIsRoot 6 r && decide (r.getD 0 0 = -1)) = true)
    (mat : List (List ℤ))
    (hmat_chk : (List.finRange 32).all (fun k ↦
      e6Node0CheckPreRow mat k.1 (e6Node0Pre.getD k.1 (0, []))) = true)
    (genImg : Fin 32 → (Fin 2 → negUnipotentSubmodule .E6 ht ({e6I0}ᶜ) K))
    (hgen_coord : ∀ (j : Nat) (hj : j < 32) (m : Fin 32),
      e6Node0CoordOf K hgm1 (genImg ⟨j, hj⟩) m = ((mat.getD j []).getD m.1 0 : K)) :
    ∀ y : Fin 2 → negUnipotentSubmodule .E6 ht ({e6I0}ᶜ) K,
      ∃ x : Fin 32 → K, ∑ j : Fin 32, x j • genImg j = y := by
  let fRiccati : (Fin 32 → K) →ₗ[K] (Fin 2 → negUnipotentSubmodule .E6 ht ({e6I0}ᶜ) K) :=
    { toFun := fun x ↦ ∑ j : Fin 32, x j • genImg j
      map_add' := fun x y ↦ by
        simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun r x ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum, smul_smul] }
  let src : Nat → (Fin 32 → K) := fun j ↦
    if hj : j < 32 then Pi.single ⟨j, hj⟩ (1 : K) else 0
  have hfRic_src : ∀ (j : Nat) (hj : j < 32), fRiccati (src j) = genImg ⟨j, hj⟩ := fun j hj ↦ by
    have hsrcj : src j = Pi.single (⟨j, hj⟩ : Fin 32) (1 : K) := by
      dsimp only [src]; split_ifs; rfl
    rw [hsrcj]
    dsimp only [fRiccati, LinearMap.coe_mk, AddHom.coe_mk]
    rw [Finset.sum_eq_single ⟨j, hj⟩]
    · simp
    · intro k _ hkj; rw [Pi.single_eq_of_ne hkj, zero_smul]
    · intro hnot; exact absurd (Finset.mem_univ _) hnot
  have hsurj := surjective_of_shellPreimages fRiccati (e6Node0TargetVec (ht := ht) K hgm1)
    (e6_node0_hspan_target K hgm1) fun k ↦ by
      let pre := e6Node0Pre.getD k.1 (0, [])
      obtain ⟨hne0, hall, hrow⟩ := e6_node0_checkPreRow_spec mat k pre
        (List.all_eq_true.mp hmat_chk k (List.mem_finRange k))
      refine ⟨(pre.2.map fun p ↦ (p.2 : K) • src p.1).sum, pre.1, hne0, ?_⟩
      refine e6_node0_heq_target K hgm1 _ _ fun m ↦ ?_
      have hlist : ∀ (l : List (Nat × ℤ)), l.all (fun p ↦ decide (p.1 < 32)) = true →
          e6Node0CoordOf K hgm1 (fRiccati (l.map fun p ↦ (p.2 : K) • src p.1).sum) m =
            ((l.map fun p ↦ p.2 * (mat.getD p.1 []).getD m.1 0).sum : K) := by
        intro l hl
        induction l with
        | nil => simp [e6_node0_coord_zero]
        | cons p rest ih =>
          simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hl
          simp only [List.map_cons, List.sum_cons, map_add, map_smul, e6_node0_coord_add,
            e6_node0_coord_smul, Int.cast_add, Int.cast_mul, hfRic_src p.1 hl.1,
            hgen_coord p.1 hl.1 m, ih hl.2]
      rw [hlist pre.2 hall, hrow m, e6_node0_coord_smul, e6_node0_coord_target]
      by_cases hmk : m.1 = k.1
      · simp [hmk]
      · simp [hmk]
  exact hsurj

private theorem e6_node0_four_of_mat {ht : DynkinType.E6.Valid}
    (D : DynkinType.ChevalleyDatum .E6 ht) (K : Type u) [Field K] [IsAlgClosed K] [CharZero K]
    (mat : List (List ℤ))
    (hmat : ∀ {j m : Nat}, j < 32 → m < 32 →
      (mat.getD j []).getD m 0 =
        if m < 16 then
          rootCoeffSpec (e6Node0ImgSpec (e6Node0Gens.getD j (0, [])) (e6SumSpec e6Node0X0))
            (e6Node0Gm1.getD m [])
        else
          rootCoeffSpec (e6Node0ImgSpec (e6Node0Gens.getD j (0, [])) (e6SumSpec e6Node0X1))
            (e6Node0Gm1.getD (m - 16) []))
    (hmat_chk : (List.finRange 32).all (fun k ↦
      e6Node0CheckPreRow mat k.1 (e6Node0Pre.getD k.1 (0, []))) = true) :
    IsGenericallyTransitiveOnFlag D K ({e6I0}ᶜ) 4 := by
  have hrc := e6_node0_roots_check
  simp only [Bool.and_eq_true] at hrc
  have hX0_all := hrc.1.1.1.2
  have hX1_all := hrc.1.1.2
  have hgm1_all := hrc.1.2
  have hgens_all : e6Node0Gens.all e6Node0GenOk = true := of_decide_eq_true hrc.2
  have hX0_r : e6Node0X0.all (eIsRoot 6) = true :=
    List.all_eq_true.mpr fun r hr ↦
      (Bool.and_eq_true _ _ |>.mp (List.all_eq_true.mp hX0_all r hr)).1
  have hX1_r : e6Node0X1.all (eIsRoot 6) = true :=
    List.all_eq_true.mpr fun r hr ↦
      (Bool.and_eq_true _ _ |>.mp (List.all_eq_true.mp hX1_all r hr)).1
  have h3 := e6_node0_three_grading K ht
  let X0 : negUnipotentSubmodule .E6 ht ({e6I0}ᶜ) K :=
    ⟨(e6Phi K ht).symm (evalShellK K (CartanMatrix.E 6) (e6SumSpec e6Node0X0)),
      gradeSubmodule_le_negUnipotent K (by omega)
        (e6SumSpec_mem_grade K ht e6I0 (-1) hX0_all)⟩
  let X1 : negUnipotentSubmodule .E6 ht ({e6I0}ᶜ) K :=
    ⟨(e6Phi K ht).symm (evalShellK K (CartanMatrix.E 6) (e6SumSpec e6Node0X1)),
      gradeSubmodule_le_negUnipotent K (by omega)
        (e6SumSpec_mem_grade K ht e6I0 (-1) hX1_all)⟩
  let X : Fin 2 → negUnipotentSubmodule .E6 ht ({e6I0}ᶜ) K := ![X0, X1]
  have hX_mem : ∀ s : Fin 2, (X s).1 ∈ gradeSubmodule .E6 ht e6I0 (-1) K := fun s ↦ by
    fin_cases s
    · exact e6SumSpec_mem_grade K ht e6I0 (-1) hX0_all
    · exact e6SumSpec_mem_grade K ht e6I0 (-1) hX1_all
  refine isGenericallyTransitiveOnFlag_of_threeGrading_surjective K D h3 (r := 2) X ?_
  have hlenN : e6Node0Gm1.length = 16 := by decide
  have hlenG : e6Node0Gens.length = 32 := by decide
  let mkGen : Fin 32 → parabolicIntersectOpp D K ({e6I0}ᶜ) := fun j ↦
    have hjG : j.1 < e6Node0Gens.length := by omega
    ⟨e6Node0GenElem (ht := ht) K (e6Node0Gens[j.1]'hjG),
      e6_node0_gen_mem_q0 D K _ (List.all_eq_true.mp hgens_all _ (List.getElem_mem hjG))⟩
  let genImg : Fin 32 → (Fin 2 → negUnipotentSubmodule .E6 ht ({e6I0}ᶜ) K) := fun j s ↦
    ⟨⁅(gradeProj .E6 ht e6I0 0 K (mkGen j).1).1, (X s).1⁆ +
      (2⁻¹ : K) • ⁅⁅(gradeProj .E6 ht e6I0 1 K (mkGen j).1).1, (X s).1⁆, (X s).1⁆, by
      have hm1 := lie_gradeSubmodule_mem K e6I0 (gradeProj .E6 ht e6I0 0 K (mkGen j).1).2 (hX_mem s)
      rw [zero_add] at hm1
      have hm2 := lie_gradeSubmodule_mem K e6I0 (gradeProj .E6 ht e6I0 1 K (mkGen j).1).2 (hX_mem s)
      rw [show (1 : ℤ) + (-1) = 0 by omega] at hm2
      have hm3 := lie_gradeSubmodule_mem K e6I0 hm2 (hX_mem s)
      rw [zero_add] at hm3
      exact Submodule.add_mem _ (gradeSubmodule_le_negUnipotent K (by omega) hm1)
        (Submodule.smul_mem _ _ (gradeSubmodule_le_negUnipotent K (by omega) hm3))⟩
  have hgen_coord : ∀ (j : Nat) (hj : j < 32) (m : Fin 32),
      e6Node0CoordOf K hgm1_all (genImg ⟨j, hj⟩) m = ((mat.getD j []).getD m.1 0 : K) := by
    intro j hj m
    have hjG : j < e6Node0Gens.length := by omega
    have hgj : e6Node0GenOk (e6Node0Gens[j]'hjG) = true :=
      List.all_eq_true.mp hgens_all _ (List.getElem_mem hjG)
    have hgetG : e6Node0Gens.getD j (0, []) = e6Node0Gens[j]'hjG := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjG, Option.getD_some]
    rw [hmat hj m.2, hgetG]
    by_cases hm16 : m.1 < 16
    · have hmN : m.1 < e6Node0Gm1.length := by omega
      have hmc := Bool.and_eq_true _ _ |>.mp (List.all_eq_true.mp hgm1_all _ (List.getElem_mem hmN))
      have hgetN : e6Node0Gm1[m.1]'hmN = e6Node0Gm1.getD m.1 [] := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hmN, Option.getD_some]
      simp only [hm16, ↓reduceIte]
      have hco : e6Node0CoordOf K hgm1_all (genImg ⟨j, hj⟩) m =
          (shellBasis (CartanMatrix.E 6) K).repr (e6Phi K ht (genImg ⟨j, hj⟩ 0).1)
            (.inr (e6Node0NegRoot hgm1_all ⟨m.1, hm16⟩)) := by
        simp only [e6Node0CoordOf, hm16, ↓reduceDIte]
      rw [hco]
      have hric := e6_node0_gen_riccati (ht := ht) K (e6Node0Gens[j]'hjG) hgj
        (e6SumSpec e6Node0X0) (e6SumSpec_valid hX0_r)
      change (shellBasis (CartanMatrix.E 6) K).repr (e6Phi K ht
        (⁅(gradeProj .E6 ht e6I0 0 K (e6Node0GenElem K (e6Node0Gens[j]'hjG))).1,
            (e6Phi K ht).symm (evalShellK K (CartanMatrix.E 6) (e6SumSpec e6Node0X0))⁆ +
          (2⁻¹ : K) • ⁅⁅(gradeProj .E6 ht e6I0 1 K (e6Node0GenElem K (e6Node0Gens[j]'hjG))).1,
            (e6Phi K ht).symm (evalShellK K (CartanMatrix.E 6) (e6SumSpec e6Node0X0))⁆,
            (e6Phi K ht).symm (evalShellK K (CartanMatrix.E 6) (e6SumSpec e6Node0X0))⁆))
        (.inr (e6Node0NegRoot hgm1_all ⟨m.1, hm16⟩)) = _
      rw [hric, ← hgetN]
      exact shellBasis_repr_evalShellK_inr K
        (e6_node0_imgSpec_valid hgj (e6SumSpec_valid hX0_r)) hmc.1
    · have hmN : m.1 - 16 < e6Node0Gm1.length := by omega
      have hmc := Bool.and_eq_true _ _ |>.mp (List.all_eq_true.mp hgm1_all _ (List.getElem_mem hmN))
      have hgetN : e6Node0Gm1[m.1 - 16]'hmN = e6Node0Gm1.getD (m.1 - 16) [] := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hmN, Option.getD_some]
      simp only [hm16, ↓reduceIte]
      have hco : e6Node0CoordOf K hgm1_all (genImg ⟨j, hj⟩) m =
          (shellBasis (CartanMatrix.E 6) K).repr (e6Phi K ht (genImg ⟨j, hj⟩ 1).1)
            (.inr (e6Node0NegRoot hgm1_all ⟨m.1 - 16, by omega⟩)) := by
        simp only [e6Node0CoordOf, hm16, ↓reduceDIte]
      rw [hco]
      have hric := e6_node0_gen_riccati (ht := ht) K (e6Node0Gens[j]'hjG) hgj
        (e6SumSpec e6Node0X1) (e6SumSpec_valid hX1_r)
      change (shellBasis (CartanMatrix.E 6) K).repr (e6Phi K ht
        (⁅(gradeProj .E6 ht e6I0 0 K (e6Node0GenElem K (e6Node0Gens[j]'hjG))).1,
            (e6Phi K ht).symm (evalShellK K (CartanMatrix.E 6) (e6SumSpec e6Node0X1))⁆ +
          (2⁻¹ : K) • ⁅⁅(gradeProj .E6 ht e6I0 1 K (e6Node0GenElem K (e6Node0Gens[j]'hjG))).1,
            (e6Phi K ht).symm (evalShellK K (CartanMatrix.E 6) (e6SumSpec e6Node0X1))⁆,
            (e6Phi K ht).symm (evalShellK K (CartanMatrix.E 6) (e6SumSpec e6Node0X1))⁆))
        (.inr (e6Node0NegRoot hgm1_all ⟨m.1 - 16, by omega⟩)) = _
      rw [hric, ← hgetN]
      exact shellBasis_repr_evalShellK_inr K
        (e6_node0_imgSpec_valid hgj (e6SumSpec_valid hX1_r)) hmc.1
  intro y
  obtain ⟨x, hx⟩ := e6_node0_fRiccati_surj K hgm1_all mat hmat_chk genImg hgen_coord y
  let hVal : K ⊗[ℚ] DynkinType.E6.lieAlgebra ht := ∑ j : Fin 32, x j • (mkGen j).1
  have hhMem : hVal ∈ parabolicIntersectOpp D K ({e6I0}ᶜ) :=
    Submodule.sum_mem (parabolicIntersectOpp D K ({e6I0}ᶜ)).toSubmodule fun j _ ↦
      Submodule.smul_mem _ _ (mkGen j).2
  refine ⟨⟨hVal, hhMem⟩, ?_⟩
  rw [← hx]
  funext s
  apply Subtype.ext
  change ⁅(gradeProj .E6 ht e6I0 0 K hVal).1, (X s).1⁆ +
      (2⁻¹ : K) • ⁅⁅(gradeProj .E6 ht e6I0 1 K hVal).1, (X s).1⁆, (X s).1⁆ =
    ((∑ j : Fin 32, x j • genImg j) s).1
  rw [Finset.sum_apply, Submodule.coe_sum]
  simp only [hVal, map_sum, map_smul, Submodule.coe_sum, SetLike.val_smul, sum_lie,
    smul_lie, Finset.smul_sum, ← Finset.sum_add_distrib, Pi.smul_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  change _ = x j • (⁅(gradeProj .E6 ht e6I0 0 K (mkGen j).1).1, (X s).1⁆ +
    (2⁻¹ : K) • ⁅⁅(gradeProj .E6 ht e6I0 1 K (mkGen j).1).1, (X s).1⁆, (X s).1⁆)
  rw [smul_add, smul_comm (2⁻¹ : K) (x j)]

private theorem e6_node0_four {ht : DynkinType.E6.Valid}
    (D : DynkinType.ChevalleyDatum .E6 ht) (K : Type u) [Field K] [IsAlgClosed K] [CharZero K] :
    IsGenericallyTransitiveOnFlag D K ({e6I0}ᶜ) 4 :=
  e6_node0_four_of_mat D K e6Node0Mat e6_node0_mat_getD e6_node0_surj_check

private theorem e6_node0_three {ht : DynkinType.E6.Valid}
    (D : DynkinType.ChevalleyDatum .E6 ht) (K : Type u) [Field K] [IsAlgClosed K] [CharZero K] :
    IsGenericallyTransitiveOnFlag D K ({e6I0}ᶜ) 3 :=
  isGenericallyTransitiveOnFlag_mono_nat D (by omega) (e6_node0_four D K)

/-! ### Section 5: Main Type $E_6$ Classification Theorem -/

/-- **Popov's Type $E_6$ Maximal-Parabolic Generic Multi-Transitivity Classification**:
for a validity witness `ht : DynkinType.E6.Valid`, a Chevalley datum
`D : DynkinType.ChevalleyDatum .E6 ht`, an algebraically closed field `K : Type u` (`[Field K]`,
`[IsAlgClosed K]`) of characteristic zero (`[CharZero K]`), a $0$-indexed simple-root index
`i : Fin DynkinType.E6.rank` (corresponding to the $1$-indexed Bourbaki node
$p = i + 1 \in \{1, \dots, 6\}$, i.e. `i.1 + 1`), and tuple length `n : ℕ`, the Chevalley group
$G_D(K)$ acts generically $n$-transitively on the maximal-parabolic flag variety
$G_D(K) / P_{\{i\}^c}(K)$ (`IsGenericallyTransitiveOnFlag D K ({i}ᶜ) n`) if and only if
`n ≤ 2` or `DynkinType.E6.InPopovMaximalParabolicTable n (i.1 + 1)` (equivalently, `n ≤ 2`, or
`n ∈ {3, 4}` and `i.1 + 1 ∈ {1, 6}` in Bourbaki numbering). -/
theorem popov_typeE6_iff {ht : DynkinType.E6.Valid} (D : DynkinType.ChevalleyDatum .E6 ht)
    (K : Type u) [Field K] [IsAlgClosed K] [CharZero K]
    (i : Fin DynkinType.E6.rank) (n : ℕ) :
    IsGenericallyTransitiveOnFlag D K ({i}ᶜ) n ↔
      n ≤ 2 ∨ DynkinType.E6.InPopovMaximalParabolicTable n (i.1 + 1) := by
  simp only [inPopovMaximalParabolicTable_E6]
  have hgraph : graphPermE6 ∈ DynkinType.E6.diagramSymmetry :=
    (mem_diagramSymmetry_E6_iff graphPermE6).mpr (Or.inr rfl)
  have hsym05 : ∀ m, IsGenericallyTransitiveOnFlag D K ({e6I5}ᶜ) m ↔
      IsGenericallyTransitiveOnFlag D K ({e6I0}ᶜ) m := fun m ↦ by
    have h05 : (graphPermE6 : Equiv.Perm (Fin DynkinType.E6.rank)) e6I0 = e6I5 :=
      graphPermE6_apply_zero
    rw [← h05]
    exact isGenericallyTransitiveOnFlag_diagramSymmetry_compl_singleton D K hgraph e6I0 m
  have hsym24 : ∀ m, IsGenericallyTransitiveOnFlag D K ({e6I4}ᶜ) m ↔
      IsGenericallyTransitiveOnFlag D K ({e6I2}ᶜ) m := fun m ↦ by
    have h24 : (graphPermE6 : Equiv.Perm (Fin DynkinType.E6.rank)) e6I2 = e6I4 :=
      graphPermE6_apply_two
    rw [← h24]
    exact isGenericallyTransitiveOnFlag_diagramSymmetry_compl_singleton D K hgraph e6I2 m
  constructor
  · intro hgen
    by_cases hn2 : n ≤ 2
    · exact Or.inl hn2
    · have hn3 : 3 ≤ n := by omega
      have h3 : IsGenericallyTransitiveOnFlag D K ({i}ᶜ) 3 :=
        isGenericallyTransitiveOnFlag_mono_nat D hn3 hgen
      fin_cases i
      · by_cases hn5 : 5 ≤ n
        · exact absurd (isGenericallyTransitiveOnFlag_mono_nat D hn5 hgen) (e6_node0_not_five D K)
        · exact Or.inr ⟨by omega, Or.inl rfl⟩
      · exact absurd h3 (e6_node1_not_three D K)
      · exact absurd h3 (e6_node2_not_three D K)
      · exact absurd h3 (e6_node3_not_three D K)
      · exact absurd ((hsym24 3).mp h3) (e6_node2_not_three D K)
      · by_cases hn5 : 5 ≤ n
        · exact absurd ((hsym05 5).mp (isGenericallyTransitiveOnFlag_mono_nat D hn5 hgen))
            (e6_node0_not_five D K)
        · exact Or.inr ⟨by omega, Or.inr rfl⟩
  · rintro (hn | ⟨hn34, hi⟩)
    · exact isGenericallyTransitiveOnFlag_le_two D K ({i}ᶜ) hn
    · rcases hi with hi1 | hi6
      · have hieq : i = e6I0 := Fin.ext (by change i.1 = 0; omega)
        rw [hieq]
        rcases hn34 with rfl | rfl
        · exact e6_node0_three D K
        · exact e6_node0_four D K
      · have hieq : i = e6I5 := Fin.ext (by change i.1 = 5; omega)
        rw [hieq, hsym05]
        rcases hn34 with rfl | rfl
        · exact e6_node0_three D K
        · exact e6_node0_four D K

end TypeE6

end TauCeti.PopovProof
