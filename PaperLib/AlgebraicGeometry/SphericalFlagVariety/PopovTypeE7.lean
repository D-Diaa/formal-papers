/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.SphericalFlagVariety.PopovSlice
public import PaperLib.AlgebraicGeometry.SphericalFlagVariety.PopovTable

/-!
# Type $E_7$ Maximal-Parabolic Generic Multi-Transitivity Classification

This module completely classifies generic $n$-transitivity of a split Chevalley group of type
$E_7$ (`D : TauCeti.DynkinType.ChevalleyDatum .E7 ht`) on maximal-parabolic flag varieties
$G_D(K) / P_{\{i\}^c}(K)$ over an algebraically closed field $K$ of characteristic zero, for
0-indexed simple-root node `i : Fin DynkinType.E7.rank` (corresponding to Bourbaki node
`i.1 + 1` in $\{1, \dots, 7\}$) and `n : ℕ`:
`IsGenericallyTransitiveOnFlag D K ({i}ᶜ) n ↔`
`n ≤ 2 ∨ DynkinType.E7.InPopovMaximalParabolicTable n (i.1 + 1)`.

Using the shell Lie algebra realization `shellLieEquivOfCartan` for `CartanMatrix.E 7`
($\dim E_7 = 7 + 126 = 133$, trivial diagram opposition $-w_0 = \mathrm{id}$):
- Nodes `2, 3, 4` (Bourbaki `3, 4, 5`) each carry at least $45$ negative roots, giving
  $3 \cdot 45 = 135 > 133 = \dim E_7$ via `dim_bound_of_isGenericallyTransitiveOnFlag`.
- Node `0` (Bourbaki `1`) induces a $5$-grading with $1$-dimensional $\mathfrak{g}_2$ (highest
  root $\theta$), obstructed at $n = 3$ via
  `not_isGenericallyTransitiveOnFlag_three_of_fiveGrading_injective`.
- Node `5` (Bourbaki `6`) induces a $5$-grading with $10$-dimensional $\mathfrak{g}_2$, obstructed
  at $n = 3$ via triangular certificates for $(\mathrm{ad}\, W_1)^4$ and $(\mathrm{ad}\, Y_2)^2$.
- Node `1` (Bourbaki `2`) induces a $5$-grading with $7$-dimensional $\mathfrak{g}_2$, obstructed
  at $n = 3$ via `not_isGenericallyTransitiveOnFlag_three_of_fiveGrading_adW4_injective`.
- Node `6` (Bourbaki `7`) induces a $3$-grading with $27$-dimensional $\mathfrak{g}_{\pm 1}$:
  generic $3$-transitivity holds via `isGenericallyTransitiveOnFlag_of_threeGrading_levi_surjective`
  and $27$ sparse integer preimages, while $n \ge 4$ is obstructed at $n = 4$ by a $27$-dimensional
  triangular certificate for $(\mathrm{ad}\, X_0)^2$.

## Main declarations

- `TauCeti.PopovProof.popov_typeE7_iff`: complete classification of generic $n$-transitivity on
  maximal-parabolic flag varieties of type $E_7$ over algebraically closed fields of
  characteristic zero.
-/

public section

namespace TauCeti.PopovProof

universe u

open TauCeti TauCeti.DynkinType
open PaperLib.AlgebraicGeometry.SphericalFlagVariety.ChevalleyParabolic
open PaperLib.AlgebraicGeometry.SphericalFlagVariety
open scoped TensorProduct _root_.Matrix

section TypeE7

/-! ### Section 1: `E_7` Shell Setup, Diagram Symmetry, and Generic Shell Helpers -/

private abbrev e7I0 : Fin DynkinType.E7.rank := ⟨0, by decide⟩

private abbrev e7I1 : Fin DynkinType.E7.rank := ⟨1, by decide⟩

private abbrev e7I2 : Fin DynkinType.E7.rank := ⟨2, by decide⟩

private abbrev e7I3 : Fin DynkinType.E7.rank := ⟨3, by decide⟩

private abbrev e7I4 : Fin DynkinType.E7.rank := ⟨4, by decide⟩

private abbrev e7I5 : Fin DynkinType.E7.rank := ⟨5, by decide⟩

private abbrev e7I6 : Fin DynkinType.E7.rank := ⟨6, by decide⟩

private def e7r (x0 x1 x2 x3 x4 x5 x6 : ℤ) : List ℤ :=
  [x0, x1, x2, x3, x4, x5, x6]

private theorem vecOfList7_eq_iff (v : Fin 7 → ℤ) (c0 c1 c2 c3 c4 c5 c6 : ℤ)
    (h0 : c0 = v 0) (h1 : c1 = v 1) (h2 : c2 = v 2) (h3 : c3 = v 3)
    (h4 : c4 = v 4) (h5 : c5 = v 5) (h6 : c6 = v 6) :
    vecOfList 7 (e7r c0 c1 c2 c3 c4 c5 c6) = v := by
  ext i; fin_cases i
  · exact vecOfList_length_getD.trans h0
  · exact vecOfList_length_getD.trans h1
  · exact vecOfList_length_getD.trans h2
  · exact vecOfList_length_getD.trans h3
  · exact vecOfList_length_getD.trans h4
  · exact vecOfList_length_getD.trans h5
  · exact vecOfList_length_getD.trans h6

private theorem e7_hCM : DynkinType.E7.cartanMatrixᵀ = CartanMatrix.E 7 := by
  rw [DynkinType.cartanMatrix_E7]; exact CartanMatrix.E_isSymm 7

private noncomputable abbrev e7Phi (K : Type u) [Field K] [IsAlgClosed K] [CharZero K]
    (ht : DynkinType.E7.Valid) :
    (K ⊗[ℚ] DynkinType.E7.lieAlgebra ht) ≃ₗ⁅K⁆
      (K ⊗[ℤ] _root_.Matrix.ShellLieAlgebra (CartanMatrix.E 7)) :=
  shellLieEquivOfCartan (t := .E7) (ht := ht) K (CartanMatrix.E 7)
    (hB := instFactPosDefE7) (hev := instFactEvenDiagE 7)
    (CartanMatrix.E_diag 7) (CartanMatrix.E_off_diag_nonpos 7) e7_hCM

private theorem e7_hself (ht : DynkinType.E7.Valid) (j : Fin DynkinType.E7.rank)
    (γ : Fin DynkinType.E7.numRoots) :
    rootCoord .E7 ht (longestRootPerm .E7 ht γ) j = -rootCoord .E7 ht γ j :=
  rootCoord_longestRootPerm_self_of_forall_diagramSymmetry .E7 ht (i := j)
    (fun σ hσ ↦ by rw [diagramSymmetry_E7_eq_bot, Subgroup.mem_bot] at hσ; rw [hσ]; rfl) γ

private theorem e7_ad_pow_apply (K : Type u) [Field K] [IsAlgClosed K] [CharZero K]
    (ht : DynkinType.E7.Valid) (W : K ⊗[ℚ] DynkinType.E7.lieAlgebra ht) (r : ℕ)
    (z : K ⊗[ℚ] DynkinType.E7.lieAlgebra ht) :
    e7Phi K ht ((LieAlgebra.ad K _ W ^ r) z) =
      (LieAlgebra.ad K _ (e7Phi K ht W) ^ r) (e7Phi K ht z) := by
  induction r generalizing z with
  | zero => rfl
  | succ r ih =>
    rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp]
    change e7Phi K ht ⁅W, (LieAlgebra.ad K _ W ^ r) z⁆ = _
    rw [LieEquiv.map_lie, ih]; rfl

private theorem e7_ad_pow_four_apply (K : Type u) [Field K] {L : Type*} [LieRing L]
    [LieAlgebra K L] (W y : L) :
    (LieAlgebra.ad K L W ^ 4) y = ⁅W, ⁅W, ⁅W, ⁅W, y⁆⁆⁆⁆ := by
  rw [show (4 : ℕ) = 3 + 1 from rfl, pow_succ', mul_apply_eq_comp,
    show (3 : ℕ) = 2 + 1 from rfl, pow_succ', mul_apply_eq_comp,
    show (2 : ℕ) = 1 + 1 from rfl, pow_succ', mul_apply_eq_comp, pow_one]; rfl

private theorem e7_ad_pow_two_apply (K : Type u) [Field K] {L : Type*} [LieRing L]
    [LieAlgebra K L] (W y : L) :
    (LieAlgebra.ad K L W ^ 2) y = ⁅W, ⁅W, y⁆⁆ := by
  rw [sq, mul_apply_eq_comp]; rfl

private def e7SumSpec : List (List ℤ) → ShellSpec
  | [] => cartanSpec (vecZero 7)
  | r :: rest => addSpec 7 (rootSpec 7 r) (e7SumSpec rest)

private theorem e7SumSpec_valid {rs : List (List ℤ)} (hrs : rs.all (eIsRoot 7) = true) :
    (e7SumSpec rs).Valid 7 = true := by
  induction rs with
  | nil => exact cartanSpec_valid (vecZero_length 7)
  | cons r rest ih =>
    simp only [List.all_cons, Bool.and_eq_true] at hrs
    exact addSpec_valid (rootSpec_valid hrs.1) (ih hrs.2)

private def e7LinSpec : List (List ℤ × ℤ) → ShellSpec
  | [] => cartanSpec (vecZero 7)
  | (r, c) :: rest => addSpec 7 (scaleSpec 7 c (rootSpec 7 r)) (e7LinSpec rest)

private theorem e7LinSpec_valid {ts : List (List ℤ × ℤ)}
    (hts : ts.all (fun p ↦ eIsRoot 7 p.1) = true) :
    (e7LinSpec ts).Valid 7 = true := by
  induction ts with
  | nil => exact cartanSpec_valid (vecZero_length 7)
  | cons p rest ih =>
    simp only [List.all_cons, Bool.and_eq_true] at hts
    exact addSpec_valid (scaleSpec_valid p.2 (rootSpec_valid hts.1)) (ih hts.2)

private theorem e7_shellRoot_mem_grade (K : Type u) [Field K] [IsAlgClosed K] [CharZero K]
    (ht : DynkinType.E7.Valid) (j : Fin DynkinType.E7.rank) (m : ℤ)
    (a : (CartanMatrix.E 7).normTwoShell) (ha : a.1 j = m) :
    (e7Phi K ht).symm (shellRoot (CartanMatrix.E 7) K a) ∈ gradeSubmodule .E7 ht j m K := by
  rw [shell_mem_gradeSubmodule_iff K (ht := ht) (CartanMatrix.E 7) (hB := instFactPosDefE7)
    (hev := instFactEvenDiagE 7) (CartanMatrix.E_diag 7) (CartanMatrix.E_off_diag_nonpos 7)
    e7_hCM j m]
  have happ : shellLieEquivOfCartan (t := .E7) (ht := ht) K (CartanMatrix.E 7)
      (hB := instFactPosDefE7) (hev := instFactEvenDiagE 7) (CartanMatrix.E_diag 7)
      (CartanMatrix.E_off_diag_nonpos 7) e7_hCM
      ((e7Phi K ht).symm (shellRoot (CartanMatrix.E 7) K a)) =
      shellRoot (CartanMatrix.E 7) K a := LieEquiv.apply_symm_apply (e7Phi K ht) _
  rw [happ]
  refine ⟨fun _ q ↦ shellBasis_repr_shellRoot_inl (CartanMatrix.E 7) K a q, fun c hc ↦ ?_⟩
  have hne : a ≠ c := fun heq ↦ hc (heq ▸ ha)
  exact (shellBasis_repr_shellRoot_inr (CartanMatrix.E 7) K a c).trans (by simp [hne])

private theorem e7_shellCartan_mem_grade_zero (K : Type u) [Field K] [IsAlgClosed K] [CharZero K]
    (ht : DynkinType.E7.Valid) (j : Fin DynkinType.E7.rank) (v : Fin 7 → ℤ) :
    (e7Phi K ht).symm (shellCartan (CartanMatrix.E 7) K v) ∈ gradeSubmodule .E7 ht j 0 K := by
  rw [shell_mem_gradeSubmodule_iff K (ht := ht) (CartanMatrix.E 7) (hB := instFactPosDefE7)
    (hev := instFactEvenDiagE 7) (CartanMatrix.E_diag 7) (CartanMatrix.E_off_diag_nonpos 7)
    e7_hCM j 0]
  have happ : shellLieEquivOfCartan (t := .E7) (ht := ht) K (CartanMatrix.E 7)
      (hB := instFactPosDefE7) (hev := instFactEvenDiagE 7) (CartanMatrix.E_diag 7)
      (CartanMatrix.E_off_diag_nonpos 7) e7_hCM
      ((e7Phi K ht).symm (shellCartan (CartanMatrix.E 7) K v)) =
      shellCartan (CartanMatrix.E 7) K v := LieEquiv.apply_symm_apply (e7Phi K ht) _
  rw [happ]
  exact ⟨fun h0 _ ↦ absurd rfl h0, fun c _ ↦ shellBasis_repr_shellCartan_inr _ K v c⟩

private theorem e7SumSpec_mem_grade (K : Type u) [Field K] [IsAlgClosed K] [CharZero K]
    (ht : DynkinType.E7.Valid) (j : Fin DynkinType.E7.rank) (m : ℤ) {rs : List (List ℤ)}
    (hrs : rs.all (fun r ↦ eIsRoot 7 r && decide (r.getD j.1 0 = m)) = true) :
    (e7Phi K ht).symm (evalShellK K (CartanMatrix.E 7) (e7SumSpec rs)) ∈
      gradeSubmodule .E7 ht j m K := by
  induction rs with
  | nil =>
    simp only [e7SumSpec, evalShellK_cartanSpec, vecOfList_vecZero, shellCartan_def, map_zero,
      TensorProduct.tmul_zero]
    exact (gradeSubmodule .E7 ht j m K).zero_mem
  | cons r rest ih =>
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hrs
    simp only [e7SumSpec, evalShellK_addSpec, evalShellK_rootSpec K hrs.1.1, map_add]
    exact (gradeSubmodule .E7 ht j m K).add_mem
      (e7_shellRoot_mem_grade K ht j m _ hrs.1.2) (ih hrs.2)

private theorem e7LinSpec_mem_grade (K : Type u) [Field K] [IsAlgClosed K] [CharZero K]
    (ht : DynkinType.E7.Valid) (j : Fin DynkinType.E7.rank) (m : ℤ) {ts : List (List ℤ × ℤ)}
    (hts : ts.all (fun p ↦ eIsRoot 7 p.1 && decide (p.1.getD j.1 0 = m)) = true) :
    (e7Phi K ht).symm (evalShellK K (CartanMatrix.E 7) (e7LinSpec ts)) ∈
      gradeSubmodule .E7 ht j m K := by
  induction ts with
  | nil =>
    simp only [e7LinSpec, evalShellK_cartanSpec, vecOfList_vecZero, shellCartan_def, map_zero,
      TensorProduct.tmul_zero]
    exact (gradeSubmodule .E7 ht j m K).zero_mem
  | cons p rest ih =>
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hts
    simp only [e7LinSpec, evalShellK_addSpec, evalShellK_scaleSpec, evalShellK_rootSpec K hts.1.1,
      map_add, map_smul]
    exact (gradeSubmodule .E7 ht j m K).add_mem
      ((gradeSubmodule .E7 ht j m K).smul_mem _ (e7_shellRoot_mem_grade K ht j m _ hts.1.2))
      (ih hts.2)

private theorem e7_grade_eq_sum_roots {ht : DynkinType.E7.Valid}
    (K : Type u) [Field K] [IsAlgClosed K] [CharZero K]
    (j : Fin DynkinType.E7.rank) (grd : ℤ) (hgrd : grd ≠ 0)
    (gList ord : List (List ℤ))
    (hcls : ∀ a : (CartanMatrix.E 7).normTwoShell, a.1 j = grd → a.1 ∈ gList.map (vecOfList 7))
    (hord : ord.all (fun r ↦ eIsRoot 7 r && decide (r.getD j.1 0 = grd)) = true)
    (hcov : gList.all (fun r ↦ decide (r ∈ ord)) = true)
    (hnodup : ord.Nodup) (y : gradeSubmodule .E7 ht j grd K) :
    let φ := e7Phi K ht
    let sb := shellBasis (CartanMatrix.E 7) K
    let rootOf : Fin ord.length → (CartanMatrix.E 7).normTwoShell := fun k ↦
      have hk := Bool.and_eq_true _ _ |>.mp
        (List.all_eq_true.mp hord (ord.get k) (List.get_mem _ k))
      ⟨vecOfList 7 (ord.get k), ((eIsRoot_eq_true_iff 7 _).mp hk.1).2⟩
    let mkG : Fin ord.length → gradeSubmodule .E7 ht j grd K := fun k ↦
      have hk := Bool.and_eq_true _ _ |>.mp
        (List.all_eq_true.mp hord (ord.get k) (List.get_mem _ k))
      ⟨φ.symm (shellRoot (CartanMatrix.E 7) K (rootOf k)),
        e7_shellRoot_mem_grade K ht j grd (rootOf k) (of_decide_eq_true hk.2)⟩
    y = ∑ k : Fin ord.length, sb.repr (φ y.1) (.inr (rootOf k)) • mkG k := by
  intro φ sb rootOf mkG
  let c : Fin ord.length → K := fun k ↦ sb.repr (φ y.1) (.inr (rootOf k))
  apply Subtype.ext; apply φ.injective
  obtain ⟨hcart, hroot⟩ := (shell_mem_gradeSubmodule_iff (ht := ht) K (CartanMatrix.E 7)
    (hB := instFactPosDefE7) (hev := instFactEvenDiagE 7) (CartanMatrix.E_diag 7)
    (CartanMatrix.E_off_diag_nonpos 7) e7_hCM j grd y.1).mp y.2
  rw [Submodule.coe_sum, map_sum]
  change φ y.1 = ∑ k : Fin ord.length, φ (c k • mkG k).1
  have hsum_val : ∑ k : Fin ord.length, φ (c k • mkG k).1 =
      ∑ k : Fin ord.length, c k • shellRoot (CartanMatrix.E 7) K (rootOf k) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [SetLike.val_smul, map_smul]; exact congrArg (c k • ·) (LieEquiv.apply_symm_apply φ _)
  rw [hsum_val]; apply sb.repr.injective; ext (q | a)
  · have hcq : sb.repr (φ y.1) (.inl q) = 0 := hcart hgrd q
    rw [hcq, map_sum, Finsupp.coe_finsetSum, Finset.sum_apply]
    symm; refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [map_smul, Finsupp.smul_apply, smul_eq_mul, shellBasis_repr_shellRoot_inl, mul_zero]
  · rw [map_sum, Finsupp.coe_finsetSum, Finset.sum_apply]
    by_cases ha : a.1 j = grd
    · obtain ⟨r, hr_g, hr_eq⟩ := List.mem_map.mp (hcls a ha)
      have hr_ord : r ∈ ord := of_decide_eq_true (List.all_eq_true.mp hcov r hr_g)
      obtain ⟨idx, hidx⟩ := List.mem_iff_get.mp hr_ord
      have ha_eq : a = rootOf idx := Subtype.ext (by rw [← hr_eq, ← hidx])
      rw [ha_eq]
      have hterm : ∀ k : Fin ord.length,
          sb.repr (c k • shellRoot (CartanMatrix.E 7) K (rootOf k)) (.inr (rootOf idx)) =
            if k = idx then c idx else 0 := by
        intro k
        rw [map_smul, Finsupp.smul_apply, smul_eq_mul, shellBasis_repr_shellRoot_inr]
        have hk_r := (Bool.and_eq_true _ _ |>.mp
          (List.all_eq_true.mp hord (ord.get k) (List.get_mem _ k))).1
        have hi_r := (Bool.and_eq_true _ _ |>.mp
          (List.all_eq_true.mp hord (ord.get idx) (List.get_mem _ idx))).1
        have hiff : rootOf k = rootOf idx ↔ k = idx := by
          rw [Subtype.ext_iff, vecOfList_eq_iff ((eIsRoot_eq_true_iff 7 _).mp hk_r).1
            ((eIsRoot_eq_true_iff 7 _).mp hi_r).1, List.Nodup.get_inj_iff hnodup]
        by_cases hki : k = idx
        · subst hki; simp
        · have hne := mt hiff.mp hki; simp [hne, hki]
      simp_rw [hterm]; simp [c]
    · have hra : sb.repr (φ y.1) (.inr a) = 0 := hroot a ha
      rw [hra]; symm; refine Finset.sum_eq_zero fun k _ ↦ ?_
      rw [map_smul, Finsupp.smul_apply, smul_eq_mul, shellBasis_repr_shellRoot_inr]
      have hk := Bool.and_eq_true _ _ |>.mp
        (List.all_eq_true.mp hord (ord.get k) (List.get_mem _ k))
      have hne : rootOf k ≠ a := fun heq ↦ ha (by rw [← heq]; exact of_decide_eq_true hk.2)
      simp [hne]

private def e7Imgs (m : ℕ) (wRoots ord : List (List ℤ)) : List ShellSpec :=
  ord.map fun r ↦ iterBracketSpec 7 m (e7SumSpec wRoots) (rootSpec 7 r)

private theorem e7_inj_iter {ht : DynkinType.E7.Valid}
    (K : Type u) [Field K] [IsAlgClosed K] [CharZero K]
    (j : Fin DynkinType.E7.rank) (grd : ℤ) (hgrd : grd ≠ 0)
    (gList : List (List ℤ))
    (hcls : ∀ a : (CartanMatrix.E 7).normTwoShell, a.1 j = grd → a.1 ∈ gList.map (vecOfList 7))
    (m : ℕ) (wRoots ord targets : List (List ℤ))
    (hwr : wRoots.all (eIsRoot 7) = true)
    (hord : ord.all (fun r ↦ eIsRoot 7 r && decide (r.getD j.1 0 = grd)) = true)
    (hcov : gList.all (fun r ↦ decide (r ∈ ord)) = true)
    (hnodup : ord.Nodup)
    (hlen_ot : ord.length = targets.length)
    (hvi : (e7Imgs m wRoots ord).all (ShellSpec.Valid 7) = true)
    (hvt : checkValidRoots 7 targets = true)
    (htri : checkTriangular (e7Imgs m wRoots ord) targets = true)
    (W : K ⊗[ℚ] DynkinType.E7.lieAlgebra ht)
    (hW : e7Phi K ht W = evalShellK K (CartanMatrix.E 7) (e7SumSpec wRoots))
    (y : gradeSubmodule .E7 ht j grd K)
    (hy : (LieAlgebra.ad K _ W ^ m) y.1 = 0) : y = 0 := by
  let φ := e7Phi K ht
  let sb := shellBasis (CartanMatrix.E 7) K
  let rootOf : Fin ord.length → (CartanMatrix.E 7).normTwoShell := fun k ↦
    have hk := Bool.and_eq_true _ _ |>.mp
      (List.all_eq_true.mp hord (ord.get k) (List.get_mem _ k))
    ⟨vecOfList 7 (ord.get k), ((eIsRoot_eq_true_iff 7 _).mp hk.1).2⟩
  let mkG : Fin ord.length → gradeSubmodule .E7 ht j grd K := fun k ↦
    have hk := Bool.and_eq_true _ _ |>.mp
      (List.all_eq_true.mp hord (ord.get k) (List.get_mem _ k))
    ⟨φ.symm (shellRoot (CartanMatrix.E 7) K (rootOf k)),
      e7_shellRoot_mem_grade K ht j grd (rootOf k) (of_decide_eq_true hk.2)⟩
  let c : Fin ord.length → K := fun k ↦ sb.repr (φ y.1) (.inr (rootOf k))
  have hy_eq : y = ∑ k : Fin ord.length, c k • mkG k :=
    e7_grade_eq_sum_roots K j grd hgrd gList ord hcls hord hcov hnodup y
  let xs : List (gradeSubmodule .E7 ht j grd K) := (List.finRange ord.length).map mkG
  let f : gradeSubmodule .E7 ht j grd K →ₗ[K]
      (K ⊗[ℤ] _root_.Matrix.ShellLieAlgebra (CartanMatrix.E 7)) :=
    φ.toLinearMap.comp ((LieAlgebra.ad K _ W ^ m).comp (Submodule.subtype _))
  have hlen_xs : xs.length = targets.length := by
    simp only [xs, List.length_map, List.length_finRange, hlen_ot]
  have hf0 : f (∑ k : Fin targets.length,
      c ⟨k.1, by omega⟩ • xs.get ⟨k.1, by omega⟩) = 0 := by
    have hsum_eq : (∑ k : Fin targets.length,
          c ⟨k.1, by omega⟩ • xs.get ⟨k.1, by omega⟩) =
        ∑ k : Fin ord.length, c k • mkG k :=
      Finset.sum_equiv (finCongr hlen_ot.symm) (fun _ ↦ by simp) fun k _ ↦ by
        simp only [xs, List.get_eq_getElem, List.getElem_map, List.getElem_finRange]; rfl
    rw [hsum_eq, ← hy_eq]
    change φ ((LieAlgebra.ad K _ W ^ m) y.1) = 0
    rw [hy, map_zero]
  have h0 := injective_on_span_of_checkTriangular K f xs (e7Imgs m wRoots ord) targets
    hlen_xs hvi hvt htri (fun k ↦ by
      have hk_ord : k.1 < ord.length := by omega
      have hkm : k.1 < (e7Imgs m wRoots ord).length := by
        simp only [e7Imgs, List.length_map]; exact hk_ord
      have hkr : eIsRoot 7 (ord.get ⟨k.1, hk_ord⟩) = true :=
        (Bool.and_eq_true _ _ |>.mp (List.all_eq_true.mp hord _ (List.get_mem _ _))).1
      have hyk : φ (mkG ⟨k.1, hk_ord⟩).1 =
          evalShellK K (CartanMatrix.E 7) (rootSpec 7 (ord.get ⟨k.1, hk_ord⟩)) := by
        rw [evalShellK_rootSpec K hkr]; exact LieEquiv.apply_symm_apply φ _
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hkm, Option.getD_some]
      simp only [xs, e7Imgs, List.get_eq_getElem, List.getElem_map, List.getElem_finRange]
      change φ ((LieAlgebra.ad K _ W ^ m) (mkG ⟨k.1, hk_ord⟩).1) = _
      rw [e7_ad_pow_apply, hW, hyk, ← evalShellK_iterBracketSpec K m (e7SumSpec_valid hwr)
        (rootSpec_valid hkr)]
      congr 1) (fun k ↦ c ⟨k.1, by omega⟩) hf0
  rw [hy_eq]
  exact Finset.sum_eq_zero fun k _ ↦ by rw [h0 ⟨k.1, by omega⟩, zero_smul]

private theorem int_sq_le_one_cases {z : ℤ} (hz : z ^ 2 ≤ 1) : z = -1 ∨ z = 0 ∨ z = 1 := by
  rcases le_or_gt z (-2) with h | h
  · nlinarith
  · rcases le_or_gt 2 z with h2 | h2
    · nlinarith
    · omega

private def e7Fin3Val (b : Fin 3) : ℤ := (b.1 : ℤ) - 1

private theorem exists_fin3_eq_of_sq_le_one {z : ℤ} (hz : z ^ 2 ≤ 1) :
    ∃ b : Fin 3, e7Fin3Val b = z := by
  rcases int_sq_le_one_cases hz with rfl | rfl | rfl
  · exact ⟨0, rfl⟩
  · exact ⟨1, rfl⟩
  · exact ⟨2, rfl⟩

/-! ### Section 2: Nodes `2, 3, 4` (`dim_bound`: `3 * 45 = 135 > 133`) -/

private def e7NegCommon : List (List ℤ) :=
  [ e7r (-2) (-2) (-3) (-4) (-3) (-2) (-1), e7r (-1) (-2) (-3) (-4) (-3) (-2) (-1),
    e7r (-1) (-2) (-2) (-4) (-3) (-2) (-1), e7r (-1) (-2) (-2) (-3) (-3) (-2) (-1),
    e7r (-1) (-2) (-2) (-3) (-2) (-2) (-1), e7r (-1) (-2) (-2) (-3) (-2) (-1) (-1),
    e7r (-1) (-2) (-2) (-3) (-2) (-1) 0, e7r (-1) (-1) (-2) (-3) (-3) (-2) (-1),
    e7r (-1) (-1) (-2) (-3) (-2) (-2) (-1), e7r (-1) (-1) (-2) (-3) (-2) (-1) (-1),
    e7r (-1) (-1) (-2) (-3) (-2) (-1) 0, e7r (-1) (-1) (-2) (-2) (-2) (-2) (-1),
    e7r (-1) (-1) (-2) (-2) (-2) (-1) (-1), e7r (-1) (-1) (-2) (-2) (-2) (-1) 0,
    e7r (-1) (-1) (-2) (-2) (-1) (-1) (-1), e7r (-1) (-1) (-2) (-2) (-1) (-1) 0,
    e7r (-1) (-1) (-2) (-2) (-1) 0 0, e7r (-1) (-1) (-1) (-2) (-2) (-2) (-1),
    e7r (-1) (-1) (-1) (-2) (-2) (-1) (-1), e7r (-1) (-1) (-1) (-2) (-2) (-1) 0,
    e7r (-1) (-1) (-1) (-2) (-1) (-1) (-1), e7r (-1) (-1) (-1) (-2) (-1) (-1) 0 ]

private def e7Neg2b : List (List ℤ) :=
  [ e7r (-1) (-1) (-1) (-2) (-1) 0 0, e7r (-1) (-1) (-1) (-1) (-1) (-1) (-1),
    e7r (-1) (-1) (-1) (-1) (-1) (-1) 0, e7r (-1) (-1) (-1) (-1) (-1) 0 0,
    e7r (-1) (-1) (-1) (-1) 0 0 0, e7r (-1) 0 (-1) (-1) (-1) (-1) (-1),
    e7r (-1) 0 (-1) (-1) (-1) (-1) 0, e7r (-1) 0 (-1) (-1) (-1) 0 0, e7r (-1) 0 (-1) (-1) 0 0 0,
    e7r (-1) 0 (-1) 0 0 0 0, e7r 0 (-1) (-1) (-2) (-2) (-2) (-1),
    e7r 0 (-1) (-1) (-2) (-2) (-1) (-1), e7r 0 (-1) (-1) (-2) (-2) (-1) 0,
    e7r 0 (-1) (-1) (-2) (-1) (-1) (-1), e7r 0 (-1) (-1) (-2) (-1) (-1) 0,
    e7r 0 (-1) (-1) (-2) (-1) 0 0, e7r 0 (-1) (-1) (-1) (-1) (-1) (-1),
    e7r 0 (-1) (-1) (-1) (-1) (-1) 0, e7r 0 (-1) (-1) (-1) (-1) 0 0, e7r 0 (-1) (-1) (-1) 0 0 0,
    e7r 0 0 (-1) (-1) (-1) (-1) (-1), e7r 0 0 (-1) (-1) (-1) (-1) 0, e7r 0 0 (-1) (-1) (-1) 0 0 ]

private def e7Neg2 : List (List ℤ) := e7NegCommon ++ e7Neg2b

private def e7Neg3b : List (List ℤ) :=
  [ e7r (-1) (-1) (-1) (-2) (-1) 0 0, e7r (-1) (-1) (-1) (-1) (-1) (-1) (-1),
    e7r (-1) (-1) (-1) (-1) (-1) (-1) 0, e7r (-1) (-1) (-1) (-1) (-1) 0 0,
    e7r (-1) (-1) (-1) (-1) 0 0 0, e7r (-1) 0 (-1) (-1) (-1) (-1) (-1),
    e7r (-1) 0 (-1) (-1) (-1) (-1) 0, e7r (-1) 0 (-1) (-1) (-1) 0 0, e7r (-1) 0 (-1) (-1) 0 0 0,
    e7r 0 (-1) (-1) (-2) (-2) (-2) (-1), e7r 0 (-1) (-1) (-2) (-2) (-1) (-1),
    e7r 0 (-1) (-1) (-2) (-2) (-1) 0, e7r 0 (-1) (-1) (-2) (-1) (-1) (-1),
    e7r 0 (-1) (-1) (-2) (-1) (-1) 0, e7r 0 (-1) (-1) (-2) (-1) 0 0,
    e7r 0 (-1) (-1) (-1) (-1) (-1) (-1), e7r 0 (-1) (-1) (-1) (-1) (-1) 0,
    e7r 0 (-1) (-1) (-1) (-1) 0 0, e7r 0 (-1) (-1) (-1) 0 0 0, e7r 0 (-1) 0 (-1) (-1) (-1) (-1),
    e7r 0 (-1) 0 (-1) (-1) (-1) 0, e7r 0 (-1) 0 (-1) (-1) 0 0, e7r 0 (-1) 0 (-1) 0 0 0 ]

private def e7Neg3 : List (List ℤ) := e7NegCommon ++ e7Neg3b

private def e7Neg4b : List (List ℤ) :=
  [ e7r (-1) (-1) (-1) (-2) (-1) 0 0, e7r (-1) (-1) (-1) (-1) (-1) (-1) (-1),
    e7r (-1) (-1) (-1) (-1) (-1) (-1) 0, e7r (-1) (-1) (-1) (-1) (-1) 0 0,
    e7r (-1) 0 (-1) (-1) (-1) (-1) (-1), e7r (-1) 0 (-1) (-1) (-1) (-1) 0,
    e7r (-1) 0 (-1) (-1) (-1) 0 0, e7r 0 (-1) (-1) (-2) (-2) (-2) (-1),
    e7r 0 (-1) (-1) (-2) (-2) (-1) (-1), e7r 0 (-1) (-1) (-2) (-2) (-1) 0,
    e7r 0 (-1) (-1) (-2) (-1) (-1) (-1), e7r 0 (-1) (-1) (-2) (-1) (-1) 0,
    e7r 0 (-1) (-1) (-2) (-1) 0 0, e7r 0 (-1) (-1) (-1) (-1) (-1) (-1),
    e7r 0 (-1) (-1) (-1) (-1) (-1) 0, e7r 0 (-1) (-1) (-1) (-1) 0 0,
    e7r 0 (-1) 0 (-1) (-1) (-1) (-1), e7r 0 (-1) 0 (-1) (-1) (-1) 0, e7r 0 (-1) 0 (-1) (-1) 0 0,
    e7r 0 0 (-1) (-1) (-1) (-1) (-1), e7r 0 0 (-1) (-1) (-1) (-1) 0, e7r 0 0 (-1) (-1) (-1) 0 0,
    e7r 0 0 0 (-1) (-1) (-1) (-1) ]

private def e7Neg4 : List (List ℤ) := e7NegCommon ++ e7Neg4b

private theorem e7_neg2_check : checkNegRootsList 7 2 e7Neg2 = true := by decide

private theorem e7_neg3_check : checkNegRootsList 7 3 e7Neg3 = true := by decide

private theorem e7_neg4_check : checkNegRootsList 7 4 e7Neg4 = true := by decide

/-! ### Section 3: Node 0 (5-Grading with 1D `𝔤_2`) -/

private def e7HighestRoot : List ℤ := e7r 2 2 3 4 3 2 1

private def e7NegHighestRoot : List ℤ := e7r (-2) (-2) (-3) (-4) (-3) (-2) (-1)

private def e7Node0W1 : List (List ℤ) :=
  [ e7r (-1) (-2) (-2) (-3) (-2) (-1) 0,
    e7r (-1) 0 (-1) (-1) (-1) (-1) (-1) ]

private def e7Node0Y2 : List (List ℤ) :=
  [ e7r (-2) (-2) (-3) (-4) (-3) (-2) (-1) ]

private theorem e7_node0_check :
    eIsRoot 7 e7HighestRoot && eIsRoot 7 e7NegHighestRoot &&
    e7Node0W1.all (fun r ↦ eIsRoot 7 r && decide (r.getD 0 0 = -1)) &&
    e7Node0Y2.all (fun r ↦ eIsRoot 7 r && decide (r.getD 0 0 = -2)) &&
    decide (rootCoeffSpec (iterBracketSpec 7 4 (e7SumSpec e7Node0W1)
      (rootSpec 7 e7HighestRoot)) e7NegHighestRoot ≠ 0) &&
    decide (rootCoeffSpec (iterBracketSpec 7 2 (e7SumSpec e7Node0Y2)
      (rootSpec 7 e7HighestRoot)) e7NegHighestRoot ≠ 0) = true := by decide

private theorem e7_dual_i0 :
    CartanMatrix.E 7 *ᵥ ![2, 2, 3, 4, 3, 2, 1] = (1 : ℤ) • Pi.single (0 : Fin 7) 1 := by
  ext j; fin_cases j <;> decide

private theorem e7_highestRoot_B :
    CartanMatrix.E 7 *ᵥ vecOfList 7 e7HighestRoot = Pi.single (0 : Fin 7) 1 := by
  ext j; fin_cases j <;> decide

private theorem e7_dual_i1 :
    CartanMatrix.E 7 *ᵥ ![4, 7, 8, 12, 9, 6, 3] = (2 : ℤ) • Pi.single (1 : Fin 7) 1 := by
  ext j; fin_cases j <;> decide

private theorem e7_dual_i5 :
    CartanMatrix.E 7 *ᵥ ![2, 3, 4, 6, 5, 4, 2] = (1 : ℤ) • Pi.single (5 : Fin 7) 1 := by
  ext j; fin_cases j <;> decide

private theorem e7_dual_i6 :
    CartanMatrix.E 7 *ᵥ ![2, 3, 4, 6, 5, 4, 3] = (2 : ℤ) • Pi.single (6 : Fin 7) 1 := by
  ext j; fin_cases j <;> decide

private theorem e7_highestRoot_isRoot : eIsRoot 7 e7HighestRoot = true := by decide

private theorem e7_node0_not_three {ht : DynkinType.E7.Valid}
    (D : DynkinType.ChevalleyDatum .E7 ht) (K : Type u) [Field K] [IsAlgClosed K] [CharZero K] :
    ¬ IsGenericallyTransitiveOnFlag D K ({e7I0}ᶜ) 3 := by
  let φ := e7Phi K ht
  let sb := shellBasis (CartanMatrix.E 7) K
  have hchk := e7_node0_check
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  have hθ_isRoot : eIsRoot 7 e7HighestRoot = true := hchk.1.1.1.1.1
  have hnθ_isRoot : eIsRoot 7 e7NegHighestRoot = true := hchk.1.1.1.1.2
  have hW1_grd : e7Node0W1.all (fun r ↦ eIsRoot 7 r && decide (r.getD 0 0 = -1)) = true :=
    hchk.1.1.1.2
  have hY2_grd : e7Node0Y2.all (fun r ↦ eIsRoot 7 r && decide (r.getD 0 0 = -2)) = true :=
    hchk.1.1.2
  have hW1_r : e7Node0W1.all (eIsRoot 7) = true :=
    List.all_eq_true.mpr fun r hr ↦
      (Bool.and_eq_true _ _ |>.mp (List.all_eq_true.mp hW1_grd r hr)).1
  have hY2_r : e7Node0Y2.all (eIsRoot 7) = true :=
    List.all_eq_true.mpr fun r hr ↦
      (Bool.and_eq_true _ _ |>.mp (List.all_eq_true.mp hY2_grd r hr)).1
  let aθ : (CartanMatrix.E 7).normTwoShell :=
    ⟨vecOfList 7 e7HighestRoot, ((eIsRoot_eq_true_iff 7 e7HighestRoot).mp hθ_isRoot).2⟩
  let anθ : (CartanMatrix.E 7).normTwoShell :=
    ⟨vecOfList 7 e7NegHighestRoot, ((eIsRoot_eq_true_iff 7 e7NegHighestRoot).mp hnθ_isRoot).2⟩
  have h5 : ∀ γ : Fin DynkinType.E7.numRoots, |rootCoord .E7 ht γ e7I0| ≤ 2 := by
    refine shell_abs_rootCoord_le (ht := ht) K (CartanMatrix.E 7) (hB := instFactPosDefE7)
      (hev := instFactEvenDiagE 7) (CartanMatrix.E_diag 7) (CartanMatrix.E_off_diag_nonpos 7)
      e7_hCM e7I0 (by omega) fun a ↦ ?_
    have hsq := abs_coord_le_of_dualVec (B := CartanMatrix.E 7) instFactPosDefE7.out
      (i := e7I0) (w := ![2, 2, 3, 4, 3, 2, 1]) (d := 1) (by omega) e7_dual_i0 a
    have h4 : a.1 e7I0 ^ 2 ≤ 4 := by change 1 * a.1 e7I0 ^ 2 ≤ 2 * 2 at hsq; omega
    rw [abs_le]; constructor <;> nlinarith
  have h2_nonempty : ∃ γ : Fin DynkinType.E7.numRoots, rootCoord .E7 ht γ e7I0 = 2 :=
    shell_exists_rootCoord_eq (ht := ht) K (CartanMatrix.E 7) (hB := instFactPosDefE7)
      (hev := instFactEvenDiagE 7) (CartanMatrix.E_diag 7) (CartanMatrix.E_off_diag_nonpos 7)
      e7_hCM e7I0 (by decide) aθ rfl
  let yθ : gradeSubmodule .E7 ht e7I0 2 K :=
    ⟨φ.symm (shellRoot (CartanMatrix.E 7) K aθ), e7_shellRoot_mem_grade K ht e7I0 2 aθ rfl⟩
  have hspan_y : ∀ y : gradeSubmodule .E7 ht e7I0 2 K, ∃ c : K, y = c • yθ := by
    intro y
    refine ⟨sb.repr (φ y.1) (.inr aθ), Subtype.ext (φ.injective ?_)⟩
    obtain ⟨hcart, hroot⟩ := (shell_mem_gradeSubmodule_iff (ht := ht) K (CartanMatrix.E 7)
      (hB := instFactPosDefE7) (hev := instFactEvenDiagE 7) (CartanMatrix.E_diag 7)
      (CartanMatrix.E_off_diag_nonpos 7) e7_hCM e7I0 2 y.1).mp y.2
    rw [SetLike.val_smul, map_smul]
    change φ y.1 = sb.repr (φ y.1) (.inr aθ) • φ yθ.1
    rw [show φ yθ.1 = shellRoot (CartanMatrix.E 7) K aθ from LieEquiv.apply_symm_apply φ _]
    apply sb.repr.injective; ext (q | a)
    · have hcq : sb.repr (φ y.1) (.inl q) = 0 := hcart (by decide) q
      rw [hcq, map_smul, Finsupp.smul_apply, smul_eq_mul,
        shellBasis_repr_shellRoot_inl, mul_zero]
    · rw [map_smul, Finsupp.smul_apply, smul_eq_mul, shellBasis_repr_shellRoot_inr]
      by_cases ha : a.1 e7I0 = 2
      · have haeq : a = aθ := Subtype.ext (eq_highestRoot_of_coord_eq_two instFactPosDefE7.out
          (i := e7I0) (θ := vecOfList 7 e7HighestRoot) aθ.2 e7_highestRoot_B ha)
        subst haeq; simp
      · have hne : aθ ≠ a := fun heq ↦ ha (by rw [← heq]; rfl)
        have hra : sb.repr (φ y.1) (.inr a) = 0 := hroot a ha
        rw [hra]; simp [hne]
  have h1d_inj : ∀ (m : ℕ) (rs : List (List ℤ)) (hvr : rs.all (eIsRoot 7) = true)
      (hrc : rootCoeffSpec (iterBracketSpec 7 m (e7SumSpec rs) (rootSpec 7 e7HighestRoot))
        e7NegHighestRoot ≠ 0)
      (W : K ⊗[ℚ] DynkinType.E7.lieAlgebra ht)
      (hW : φ W = evalShellK K (CartanMatrix.E 7) (e7SumSpec rs))
      (y : gradeSubmodule .E7 ht e7I0 2 K),
      (LieAlgebra.ad K _ W ^ m) y.1 = 0 → y = 0 := by
    intro m rs hvr hrc W hW y hy
    obtain ⟨c, rfl⟩ := hspan_y y
    have hy0 : φ yθ.1 = evalShellK K (CartanMatrix.E 7) (rootSpec 7 e7HighestRoot) := by
      rw [evalShellK_rootSpec K hθ_isRoot]; exact LieEquiv.apply_symm_apply φ _
    have h0 : c • evalShellK K (CartanMatrix.E 7)
        (iterBracketSpec 7 m (e7SumSpec rs) (rootSpec 7 e7HighestRoot)) = 0 := by
      rw [evalShellK_iterBracketSpec K m (e7SumSpec_valid hvr) (rootSpec_valid hθ_isRoot),
        ← hW, ← hy0]
      have hmap := congrArg φ hy
      rw [e7_ad_pow_apply, SetLike.val_smul, map_smul, map_smul, map_zero] at hmap
      exact hmap
    have hval := congrArg (fun z ↦ sb.repr z (.inr anθ)) h0
    rw [map_smul, Finsupp.smul_apply, smul_eq_mul, map_zero, Finsupp.zero_apply,
      shellBasis_repr_evalShellK_inr K (iterBracketSpec_valid m (e7SumSpec_valid hvr)
        (rootSpec_valid hθ_isRoot)) hnθ_isRoot] at hval
    rw [(mul_eq_zero.mp hval).resolve_right (Int.cast_ne_zero.mpr hrc), zero_smul]
  let W₁ : gradeSubmodule .E7 ht e7I0 (-1) K :=
    ⟨φ.symm (evalShellK K (CartanMatrix.E 7) (e7SumSpec e7Node0W1)),
      e7SumSpec_mem_grade K ht e7I0 (-1) hW1_grd⟩
  let Y₂ : gradeSubmodule .E7 ht e7I0 (-2) K :=
    ⟨φ.symm (evalShellK K (CartanMatrix.E 7) (e7SumSpec e7Node0Y2)),
      e7SumSpec_mem_grade K ht e7I0 (-2) hY2_grd⟩
  refine not_isGenericallyTransitiveOnFlag_three_of_fiveGrading_injective K D h5
    (e7_hself ht e7I0) h2_nonempty W₁
    (fun y hy ↦ h1d_inj 4 e7Node0W1 hW1_r hchk.1.2 W₁.1 (LieEquiv.apply_symm_apply φ _) y
      (by rw [e7_ad_pow_four_apply]; exact hy))
    Y₂ (fun y hy ↦ h1d_inj 2 e7Node0Y2 hY2_r hchk.2 Y₂.1 (LieEquiv.apply_symm_apply φ _) y
      (by rw [e7_ad_pow_two_apply]; exact hy))

/-! ### Section 4: Node 5 (5-Grading with 10D `𝔤_2`) -/

private def e7Node5G2 : List (List ℤ) :=
  [ e7r 0 1 1 2 2 2 1, e7r 1 1 1 2 2 2 1, e7r 1 1 2 2 2 2 1, e7r 1 1 2 3 2 2 1, e7r 1 1 2 3 3 2 1,
    e7r 1 2 2 3 2 2 1, e7r 1 2 2 3 3 2 1, e7r 1 2 2 4 3 2 1, e7r 1 2 3 4 3 2 1,
    e7r 2 2 3 4 3 2 1 ]

private def e7Node5W1 : List (List ℤ) :=
  [ e7r (-1) (-1) (-2) (-3) (-2) (-1) (-1), e7r (-1) (-1) (-2) (-3) (-2) (-1) 0,
    e7r (-1) (-1) (-1) (-1) (-1) (-1) (-1), e7r 0 (-1) 0 (-1) (-1) (-1) 0,
    e7r 0 0 (-1) (-1) (-1) (-1) 0 ]

private def e7Node5W1Ord : List (List ℤ) :=
  [ e7r 1 1 1 2 2 2 1, e7r 1 1 2 3 2 2 1, e7r 1 1 2 3 3 2 1, e7r 1 2 2 3 2 2 1, e7r 1 2 2 3 3 2 1,
    e7r 1 2 3 4 3 2 1, e7r 2 2 3 4 3 2 1, e7r 1 2 2 4 3 2 1, e7r 1 1 2 2 2 2 1,
    e7r 0 1 1 2 2 2 1 ]

private def e7Node5W1Targets : List (List ℤ) :=
  [ e7r (-1) (-2) (-3) (-4) (-3) (-2) (-1), e7r (-1) (-2) (-2) (-3) (-3) (-2) (-1),
    e7r (-1) (-2) (-2) (-3) (-2) (-2) (-1), e7r (-1) (-1) (-2) (-3) (-3) (-2) (-1),
    e7r (-1) (-1) (-2) (-3) (-2) (-2) (-1), e7r (-1) (-1) (-1) (-2) (-2) (-2) (-1),
    e7r 0 (-1) (-1) (-2) (-2) (-2) (-1), e7r (-1) (-2) (-2) (-4) (-3) (-2) (-1),
    e7r (-1) (-1) (-2) (-2) (-2) (-2) (-1), e7r (-2) (-2) (-3) (-4) (-3) (-2) (-1) ]

private def e7Node5Y2 : List (List ℤ) :=
  [ e7r (-1) (-2) (-3) (-4) (-3) (-2) (-1), e7r (-1) (-1) (-1) (-2) (-2) (-2) (-1) ]

private def e7Node5Y2Ord : List (List ℤ) :=
  [ e7r 0 1 1 2 2 2 1, e7r 1 2 3 4 3 2 1, e7r 1 1 2 2 2 2 1, e7r 1 1 2 3 2 2 1, e7r 1 1 2 3 3 2 1,
    e7r 1 2 2 3 2 2 1, e7r 1 2 2 3 3 2 1, e7r 1 2 2 4 3 2 1, e7r 1 1 1 2 2 2 1,
    e7r 2 2 3 4 3 2 1 ]

private def e7Node5Y2Targets : List (List ℤ) :=
  [ e7r (-2) (-2) (-3) (-4) (-3) (-2) (-1), e7r (-1) (-2) (-3) (-4) (-3) (-2) (-1),
    e7r (-1) (-2) (-2) (-4) (-3) (-2) (-1), e7r (-1) (-2) (-2) (-3) (-3) (-2) (-1),
    e7r (-1) (-2) (-2) (-3) (-2) (-2) (-1), e7r (-1) (-1) (-2) (-3) (-3) (-2) (-1),
    e7r (-1) (-1) (-2) (-3) (-2) (-2) (-1), e7r (-1) (-1) (-2) (-2) (-2) (-2) (-1),
    e7r (-1) (-1) (-1) (-2) (-2) (-2) (-1), e7r 0 (-1) (-1) (-2) (-2) (-2) (-1) ]

private theorem e7_node5_W1_check :
    e7Node5W1.all (fun r ↦ eIsRoot 7 r && decide (r.getD 5 0 = -1)) &&
    e7Node5W1Ord.all (fun r ↦ eIsRoot 7 r && decide (r.getD 5 0 = 2)) &&
    e7Node5G2.all (fun r ↦ decide (r ∈ e7Node5W1Ord)) &&
    (e7Imgs 4 e7Node5W1 e7Node5W1Ord).all (ShellSpec.Valid 7) &&
    checkValidRoots 7 e7Node5W1Targets &&
    checkTriangular (e7Imgs 4 e7Node5W1 e7Node5W1Ord) e7Node5W1Targets = true := by decide

private theorem e7_node5_Y2_check :
    e7Node5Y2.all (fun r ↦ eIsRoot 7 r && decide (r.getD 5 0 = -2)) &&
    e7Node5Y2Ord.all (fun r ↦ eIsRoot 7 r && decide (r.getD 5 0 = 2)) &&
    e7Node5G2.all (fun r ↦ decide (r ∈ e7Node5Y2Ord)) &&
    (e7Imgs 2 e7Node5Y2 e7Node5Y2Ord).all (ShellSpec.Valid 7) &&
    checkValidRoots 7 e7Node5Y2Targets &&
    checkTriangular (e7Imgs 2 e7Node5Y2 e7Node5Y2Ord) e7Node5Y2Targets = true := by decide

private theorem e7_node5_W1Ord_nodup : e7Node5W1Ord.Nodup := by decide

private theorem e7_node5_Y2Ord_nodup : e7Node5Y2Ord.Nodup := by decide

private def e7Node5FromU (u0 u1 u2 u3 u4 : ℤ) : List ℤ :=
  e7r (u0 + 1) ((u0 + u1 + u2 + u3 + u4 + 3) / 2) (u0 + u1 + 2)
    (u0 + u1 + u2 + 3) ((u0 + u1 + u2 + u3 - u4 + 5) / 2) 2 1

private theorem e7_node5_fin3 :
    ∀ b0 b1 b2 b3 b4 : Fin 3,
      let u0 := e7Fin3Val b0; let u1 := e7Fin3Val b1; let u2 := e7Fin3Val b2
      let u3 := e7Fin3Val b3; let u4 := e7Fin3Val b4
      u0 ^ 2 + u1 ^ 2 + u2 ^ 2 + u3 ^ 2 + u4 ^ 2 = 1 →
      (u0 + u1 + u2 + u3 + u4 + 3) % 2 = 0 →
      e7Node5FromU u0 u1 u2 u3 u4 ∈ e7Node5G2 := by decide

private theorem e7_quad_sos_a1_two {a : (CartanMatrix.E 7).normTwoShell} (h1 : a.1 1 = 2) :
    (a.1 0 - 1) ^ 2 + (a.1 2 - a.1 0 - 1) ^ 2 + (a.1 3 - a.1 2 - 1) ^ 2 +
      (a.1 4 - a.1 3 + 1) ^ 2 + (a.1 5 - a.1 4 + 1) ^ 2 + (a.1 6 - a.1 5 + 1) ^ 2 +
      (1 - a.1 6) ^ 2 = 1 := by
  have h := _root_.Matrix.mem_normTwoShell.mp a.2; rw [e7_quad_eq, h1] at h; linarith

private theorem e7_quad_sos_a5_two {a : (CartanMatrix.E 7).normTwoShell} (h5 : a.1 5 = 2) :
    (a.1 0 - 1) ^ 2 + (a.1 2 - a.1 0 - 1) ^ 2 + (a.1 3 - a.1 2 - 1) ^ 2 +
      (a.1 1 + a.1 4 - a.1 3 - 1) ^ 2 + (a.1 1 - a.1 4 + 1) ^ 2 + 2 * (a.1 6 - 1) ^ 2 = 1 := by
  have h := _root_.Matrix.mem_normTwoShell.mp a.2; rw [e7_quad_eq, h5] at h; linarith

private theorem e7_quad_sos_a6_one {a : (CartanMatrix.E 7).normTwoShell} (h6 : a.1 6 = 1) :
    (2 * a.1 5 - a.1 0 - 2) ^ 2 + (2 * (a.1 4 - a.1 5) - a.1 0) ^ 2 +
      (2 * (a.1 3 - a.1 4) - a.1 0) ^ 2 + (2 * (a.1 1 + a.1 2 - a.1 3) - a.1 0) ^ 2 +
      (2 * (a.1 1 - a.1 2) + a.1 0) ^ 2 + 3 * a.1 0 ^ 2 - 4 * a.1 0 = 4 := by
  have h := _root_.Matrix.mem_normTwoShell.mp a.2; rw [e7_quad_eq, h6] at h; linarith

private theorem e7_node5_g2_classify {a : (CartanMatrix.E 7).normTwoShell} (h5 : a.1 5 = 2) :
    a.1 ∈ e7Node5G2.map (vecOfList 7) := by
  have hsos := e7_quad_sos_a5_two h5
  have hnn : 0 ≤ (a.1 0 - 1) ^ 2 ∧ 0 ≤ (a.1 2 - a.1 0 - 1) ^ 2 ∧
      0 ≤ (a.1 3 - a.1 2 - 1) ^ 2 ∧ 0 ≤ (a.1 1 + a.1 4 - a.1 3 - 1) ^ 2 ∧
      0 ≤ (a.1 1 - a.1 4 + 1) ^ 2 ∧ 0 ≤ (a.1 6 - 1) ^ 2 :=
    ⟨sq_nonneg _, sq_nonneg _, sq_nonneg _, sq_nonneg _, sq_nonneg _, sq_nonneg _⟩
  have ha6_sq : (a.1 6 - 1) ^ 2 = 0 := by omega
  have ha6 : a.1 6 = 1 := by
    have := sq_eq_zero_iff.mp ha6_sq; omega
  obtain ⟨b0, hb0⟩ := exists_fin3_eq_of_sq_le_one (z := a.1 0 - 1) (by omega)
  obtain ⟨b1, hb1⟩ := exists_fin3_eq_of_sq_le_one (z := a.1 2 - a.1 0 - 1) (by omega)
  obtain ⟨b2, hb2⟩ := exists_fin3_eq_of_sq_le_one (z := a.1 3 - a.1 2 - 1) (by omega)
  obtain ⟨b3, hb3⟩ := exists_fin3_eq_of_sq_le_one (z := a.1 1 + a.1 4 - a.1 3 - 1) (by omega)
  obtain ⟨b4, hb4⟩ := exists_fin3_eq_of_sq_le_one (z := a.1 1 - a.1 4 + 1) (by omega)
  have hsum : e7Fin3Val b0 ^ 2 + e7Fin3Val b1 ^ 2 + e7Fin3Val b2 ^ 2 +
      e7Fin3Val b3 ^ 2 + e7Fin3Val b4 ^ 2 = 1 := by
    rw [hb0, hb1, hb2, hb3, hb4]; omega
  have hmod : (e7Fin3Val b0 + e7Fin3Val b1 + e7Fin3Val b2 +
      e7Fin3Val b3 + e7Fin3Val b4 + 3) % 2 = 0 := by
    rw [hb0, hb1, hb2, hb3, hb4]; omega
  refine List.mem_map.mpr ⟨e7Node5FromU (e7Fin3Val b0) (e7Fin3Val b1) (e7Fin3Val b2)
    (e7Fin3Val b3) (e7Fin3Val b4), e7_node5_fin3 b0 b1 b2 b3 b4 hsum hmod, ?_⟩
  dsimp only [e7Node5FromU]
  exact vecOfList7_eq_iff a.1 _ _ _ _ _ _ _
    (by rw [hb0]; omega) (by rw [hb0, hb1, hb2, hb3, hb4]; omega)
    (by rw [hb0, hb1]; omega) (by rw [hb0, hb1, hb2]; omega)
    (by rw [hb0, hb1, hb2, hb3, hb4]; omega) (by omega) (by omega)

private theorem e7_node5_not_three {ht : DynkinType.E7.Valid}
    (D : DynkinType.ChevalleyDatum .E7 ht) (K : Type u) [Field K] [IsAlgClosed K] [CharZero K] :
    ¬ IsGenericallyTransitiveOnFlag D K ({e7I5}ᶜ) 3 := by
  let φ := e7Phi K ht
  have h5 : ∀ γ : Fin DynkinType.E7.numRoots, |rootCoord .E7 ht γ e7I5| ≤ 2 := by
    refine shell_abs_rootCoord_le (ht := ht) K (CartanMatrix.E 7) (hB := instFactPosDefE7)
      (hev := instFactEvenDiagE 7) (CartanMatrix.E_diag 7) (CartanMatrix.E_off_diag_nonpos 7)
      e7_hCM e7I5 (by omega) fun a ↦ ?_
    have hsq := abs_coord_le_of_dualVec (B := CartanMatrix.E 7) instFactPosDefE7.out
      (i := e7I5) (w := ![2, 3, 4, 6, 5, 4, 2]) (d := 1) (by omega) e7_dual_i5 a
    have h8 : a.1 e7I5 ^ 2 ≤ 8 := by change 1 * a.1 e7I5 ^ 2 ≤ 2 * 4 at hsq; omega
    rw [abs_le]; constructor <;> nlinarith
  have h2_nonempty : ∃ γ : Fin DynkinType.E7.numRoots, rootCoord .E7 ht γ e7I5 = 2 := by
    let aθ : (CartanMatrix.E 7).normTwoShell :=
      ⟨vecOfList 7 e7HighestRoot,
        ((eIsRoot_eq_true_iff 7 e7HighestRoot).mp e7_highestRoot_isRoot).2⟩
    exact shell_exists_rootCoord_eq (ht := ht) K (CartanMatrix.E 7) (hB := instFactPosDefE7)
      (hev := instFactEvenDiagE 7) (CartanMatrix.E_diag 7) (CartanMatrix.E_off_diag_nonpos 7)
      e7_hCM e7I5 (by decide) aθ rfl
  have hW1_c := e7_node5_W1_check
  simp only [Bool.and_eq_true] at hW1_c
  have hW1_r : e7Node5W1.all (eIsRoot 7) = true :=
    List.all_eq_true.mpr fun r hr ↦
      (Bool.and_eq_true _ _ |>.mp (List.all_eq_true.mp hW1_c.1.1.1.1.1 r hr)).1
  let W₁ : gradeSubmodule .E7 ht e7I5 (-1) K :=
    ⟨φ.symm (evalShellK K (CartanMatrix.E 7) (e7SumSpec e7Node5W1)),
      e7SumSpec_mem_grade K ht e7I5 (-1) hW1_c.1.1.1.1.1⟩
  have hY2_c := e7_node5_Y2_check
  simp only [Bool.and_eq_true] at hY2_c
  have hY2_r : e7Node5Y2.all (eIsRoot 7) = true :=
    List.all_eq_true.mpr fun r hr ↦
      (Bool.and_eq_true _ _ |>.mp (List.all_eq_true.mp hY2_c.1.1.1.1.1 r hr)).1
  let Y₂ : gradeSubmodule .E7 ht e7I5 (-2) K :=
    ⟨φ.symm (evalShellK K (CartanMatrix.E 7) (e7SumSpec e7Node5Y2)),
      e7SumSpec_mem_grade K ht e7I5 (-2) hY2_c.1.1.1.1.1⟩
  refine not_isGenericallyTransitiveOnFlag_three_of_fiveGrading_injective K D h5
    (e7_hself ht e7I5) h2_nonempty W₁
    (fun y hy ↦ e7_inj_iter K e7I5 2 (by decide) e7Node5G2 (fun _ h ↦ e7_node5_g2_classify h)
      4 e7Node5W1 e7Node5W1Ord e7Node5W1Targets hW1_r hW1_c.1.1.1.1.2 hW1_c.1.1.1.2
      e7_node5_W1Ord_nodup rfl hW1_c.1.1.2 hW1_c.1.2 hW1_c.2 W₁.1
      (LieEquiv.apply_symm_apply φ _) y (by rw [e7_ad_pow_four_apply]; exact hy))
    Y₂ (fun y hy ↦ e7_inj_iter K e7I5 2 (by decide) e7Node5G2 (fun _ h ↦ e7_node5_g2_classify h)
      2 e7Node5Y2 e7Node5Y2Ord e7Node5Y2Targets hY2_r hY2_c.1.1.1.1.2 hY2_c.1.1.1.2
      e7_node5_Y2Ord_nodup rfl hY2_c.1.1.2 hY2_c.1.2 hY2_c.2 Y₂.1
      (LieEquiv.apply_symm_apply φ _) y (by rw [e7_ad_pow_two_apply]; exact hy))

/-! ### Section 5: Node 1 (5-Grading with 7D `𝔤_2`, `adW4` Obstruction) -/

private def e7Node1G2 : List (List ℤ) :=
  [ e7r 1 2 2 3 2 2 1, e7r 1 2 2 3 2 1 1, e7r 2 2 3 4 3 2 1, e7r 1 2 2 3 3 2 1, e7r 1 2 2 4 3 2 1,
    e7r 1 2 2 3 2 1 0, e7r 1 2 3 4 3 2 1 ]

private def e7Node1W1 : List (List ℤ) :=
  [ e7r 0 (-1) 0 (-1) 0 0 0, e7r (-1) (-1) (-1) (-1) (-1) (-1) (-1),
    e7r (-1) (-1) (-2) (-3) (-3) (-2) (-1), e7r (-1) (-1) (-2) (-2) (-1) (-1) (-1),
    e7r 0 (-1) (-1) (-2) (-2) (-1) (-1), e7r 0 (-1) (-1) (-1) (-1) 0 0,
    e7r (-1) (-1) (-1) (-1) (-1) (-1) 0 ]

private def e7Node1Targets : List (List ℤ) :=
  [ e7r (-2) (-2) (-3) (-4) (-3) (-2) (-1), e7r (-1) (-2) (-3) (-4) (-3) (-2) (-1),
    e7r (-1) (-2) (-2) (-3) (-2) (-2) (-1), e7r (-1) (-2) (-2) (-3) (-2) (-1) 0,
    e7r (-1) (-2) (-2) (-4) (-3) (-2) (-1), e7r (-1) (-2) (-2) (-3) (-3) (-2) (-1),
    e7r (-1) (-2) (-2) (-3) (-2) (-1) (-1) ]

private def e7Node1Y2 : List (List ℤ × ℤ) :=
  [ (e7r (-2) (-2) (-3) (-4) (-3) (-2) (-1), 1),
    (e7r (-1) (-2) (-3) (-4) (-3) (-2) (-1), 1) ]

private def e7Node1Y0 : List (List ℤ × ℤ) :=
  [ (e7r 1 2 2 3 2 1 1, 1),
    (e7r 1 2 2 3 2 2 1, (-1)),
    (e7r 1 2 2 3 3 2 1, 2) ]

private def e7Node1Probe : List ℤ := e7r 1 2 2 3 2 1 1

private theorem e7_node1_W1_check :
    e7Node1W1.all (fun r ↦ eIsRoot 7 r && decide (r.getD 1 0 = -1)) &&
    e7Node1G2.all (fun r ↦ eIsRoot 7 r && decide (r.getD 1 0 = 2)) &&
    (e7Imgs 4 e7Node1W1 e7Node1G2).all (ShellSpec.Valid 7) &&
    checkValidRoots 7 e7Node1Targets &&
    checkTriangular (e7Imgs 4 e7Node1W1 e7Node1G2) e7Node1Targets = true := by decide

private def e7Ad4LinSpec (W : ShellSpec) : List (List ℤ × ℤ) → ShellSpec
  | [] => cartanSpec (vecZero 7)
  | (r, c) :: rest =>
    addSpec 7 (scaleSpec 7 c (iterBracketSpec 7 4 W (rootSpec 7 r))) (e7Ad4LinSpec W rest)

private theorem e7Ad4LinSpec_valid {W : ShellSpec} (hW : W.Valid 7 = true)
    {ts : List (List ℤ × ℤ)} (hts : ts.all (fun p ↦ eIsRoot 7 p.1) = true) :
    (e7Ad4LinSpec W ts).Valid 7 = true := by
  induction ts with
  | nil => exact cartanSpec_valid (vecZero_length 7)
  | cons p rest ih =>
    simp only [List.all_cons, Bool.and_eq_true] at hts
    exact addSpec_valid (scaleSpec_valid p.2 (iterBracketSpec_valid 4 hW (rootSpec_valid hts.1)))
      (ih hts.2)

private theorem evalShellK_e7Ad4LinSpec (K : Type u) [Field K] {W : ShellSpec}
    (hW : W.Valid 7 = true) {ts : List (List ℤ × ℤ)}
    (hts : ts.all (fun p ↦ eIsRoot 7 p.1) = true) :
    evalShellK K (CartanMatrix.E 7) (e7Ad4LinSpec W ts) =
      (LieAlgebra.ad K _ (evalShellK K (CartanMatrix.E 7) W) ^ 4)
        (evalShellK K (CartanMatrix.E 7) (e7LinSpec ts)) := by
  induction ts with
  | nil =>
    simp only [e7Ad4LinSpec, e7LinSpec, evalShellK_cartanSpec, vecOfList_vecZero, shellCartan_def,
      map_zero, TensorProduct.tmul_zero]
  | cons p rest ih =>
    simp only [List.all_cons, Bool.and_eq_true] at hts
    rw [e7Ad4LinSpec, e7LinSpec, evalShellK_addSpec, evalShellK_addSpec, evalShellK_scaleSpec,
      evalShellK_scaleSpec, evalShellK_iterBracketSpec K 4 hW (rootSpec_valid hts.1), ih hts.2,
      map_add, map_smul]

private theorem e7_node1_ker_valid :
    e7Node1Y2.all (fun p ↦ eIsRoot 7 p.1 && decide (p.1.getD 1 0 = -2)) &&
    e7Node1Y0.all (fun p ↦ eIsRoot 7 p.1 && decide (p.1.getD 1 0 = 2)) &&
    eIsRoot 7 e7Node1Probe &&
    decide (rootCoeffSpec (e7LinSpec e7Node1Y0) e7Node1Probe ≠ 0) = true := by decide

private theorem e7_node1_ker_zero :
    isZeroSpec (addSpec 7
      (e7Ad4LinSpec (e7SumSpec e7Node1W1) e7Node1Y0)
      (scaleSpec 7 6 (iterBracketSpec 7 2 (e7SumSpec e7Node1W1)
        (bracketSpec 7 (e7LinSpec e7Node1Y2) (e7LinSpec e7Node1Y0))))) = true := by decide

private theorem e7_node1_G2_nodup : e7Node1G2.Nodup := by decide

private theorem e7_node1_G2_cov : e7Node1G2.all (fun r ↦ decide (r ∈ e7Node1G2)) = true := by decide

private def e7Bool01 (b : Bool) : ℤ := if b then 1 else 0

private def e7Node1FromU (u0 u1 u2 u3 u4 u6 : ℤ) : List ℤ :=
  e7r (u0 + 1) 2 (u0 + u1 + 2) (u0 + u1 + u2 + 3)
    (u0 + u1 + u2 + u3 + 2) (u0 + u1 + u2 + u3 + u4 + 1) (1 - u6)

private theorem e7_node1_bool7 :
    ∀ b0 b1 b2 b3 b4 b5 b6 : Bool,
      e7Bool01 b0 + e7Bool01 b1 + e7Bool01 b2 + e7Bool01 b3 +
        e7Bool01 b4 + e7Bool01 b5 + e7Bool01 b6 = 1 →
      e7Node1FromU (e7Bool01 b0) (e7Bool01 b1) (e7Bool01 b2)
        (e7Bool01 b3) (e7Bool01 b4) (e7Bool01 b6) ∈ e7Node1G2 := by decide

private theorem exists_bool01_eq_of_sq_eq {z : ℤ} (hz : z ^ 2 = z) :
    ∃ b : Bool, e7Bool01 b = z := by
  have hle : z ^ 2 ≤ 1 := by nlinarith
  rcases int_sq_le_one_cases hle with rfl | rfl | rfl
  · norm_num at hz
  · exact ⟨false, rfl⟩
  · exact ⟨true, rfl⟩

private theorem e7_node1_g2_classify {a : (CartanMatrix.E 7).normTwoShell} (h1 : a.1 1 = 2) :
    a.1 ∈ e7Node1G2.map (vecOfList 7) := by
  have hsos := e7_quad_sos_a1_two h1
  have hge : ∀ z : ℤ, z ^ 2 ≤ 1 → 0 ≤ z ^ 2 - z := fun z hz ↦ by
    rcases int_sq_le_one_cases hz with rfl | rfl | rfl <;> norm_num
  have hnn : 0 ≤ (a.1 0 - 1) ^ 2 ∧ 0 ≤ (a.1 2 - a.1 0 - 1) ^ 2 ∧
      0 ≤ (a.1 3 - a.1 2 - 1) ^ 2 ∧ 0 ≤ (a.1 4 - a.1 3 + 1) ^ 2 ∧
      0 ≤ (a.1 5 - a.1 4 + 1) ^ 2 ∧ 0 ≤ (a.1 6 - a.1 5 + 1) ^ 2 ∧ 0 ≤ (1 - a.1 6) ^ 2 :=
    ⟨sq_nonneg _, sq_nonneg _, sq_nonneg _, sq_nonneg _, sq_nonneg _, sq_nonneg _, sq_nonneg _⟩
  have d0 := hge (a.1 0 - 1) (by omega)
  have d1 := hge (a.1 2 - a.1 0 - 1) (by omega)
  have d2 := hge (a.1 3 - a.1 2 - 1) (by omega)
  have d3 := hge (a.1 4 - a.1 3 + 1) (by omega)
  have d4 := hge (a.1 5 - a.1 4 + 1) (by omega)
  have d5 := hge (a.1 6 - a.1 5 + 1) (by omega)
  have d6 := hge (1 - a.1 6) (by omega)
  obtain ⟨b0, hb0⟩ := exists_bool01_eq_of_sq_eq (z := a.1 0 - 1) (by omega)
  obtain ⟨b1, hb1⟩ := exists_bool01_eq_of_sq_eq (z := a.1 2 - a.1 0 - 1) (by omega)
  obtain ⟨b2, hb2⟩ := exists_bool01_eq_of_sq_eq (z := a.1 3 - a.1 2 - 1) (by omega)
  obtain ⟨b3, hb3⟩ := exists_bool01_eq_of_sq_eq (z := a.1 4 - a.1 3 + 1) (by omega)
  obtain ⟨b4, hb4⟩ := exists_bool01_eq_of_sq_eq (z := a.1 5 - a.1 4 + 1) (by omega)
  obtain ⟨b5, hb5⟩ := exists_bool01_eq_of_sq_eq (z := a.1 6 - a.1 5 + 1) (by omega)
  obtain ⟨b6, hb6⟩ := exists_bool01_eq_of_sq_eq (z := 1 - a.1 6) (by omega)
  have hsum : e7Bool01 b0 + e7Bool01 b1 + e7Bool01 b2 + e7Bool01 b3 +
      e7Bool01 b4 + e7Bool01 b5 + e7Bool01 b6 = 1 := by
    rw [hb0, hb1, hb2, hb3, hb4, hb5, hb6]; omega
  refine List.mem_map.mpr ⟨e7Node1FromU (e7Bool01 b0) (e7Bool01 b1) (e7Bool01 b2)
    (e7Bool01 b3) (e7Bool01 b4) (e7Bool01 b6),
    e7_node1_bool7 b0 b1 b2 b3 b4 b5 b6 hsum, ?_⟩
  dsimp only [e7Node1FromU]
  exact vecOfList7_eq_iff a.1 _ _ _ _ _ _ _
    (by rw [hb0]; omega) (by omega) (by rw [hb0, hb1]; omega)
    (by rw [hb0, hb1, hb2]; omega) (by rw [hb0, hb1, hb2, hb3]; omega)
    (by rw [hb0, hb1, hb2, hb3, hb4]; omega) (by rw [hb6]; omega)

private theorem e7_node1_ker_eq (K : Type u) [Field K] [IsAlgClosed K] [CharZero K]
    (ht : DynkinType.E7.Valid)
    (hW1_r : e7Node1W1.all (eIsRoot 7) = true)
    (hY2_r : e7Node1Y2.all (fun p ↦ eIsRoot 7 p.1) = true)
    (hy0_r : e7Node1Y0.all (fun p ↦ eIsRoot 7 p.1) = true) :
    let φ := e7Phi K ht
    let W₁ := φ.symm (evalShellK K (CartanMatrix.E 7) (e7SumSpec e7Node1W1))
    let Y₂ := φ.symm (evalShellK K (CartanMatrix.E 7) (e7LinSpec e7Node1Y2))
    let y₀ := φ.symm (evalShellK K (CartanMatrix.E 7) (e7LinSpec e7Node1Y0))
    ⁅W₁, ⁅W₁, ⁅W₁, ⁅W₁, y₀⁆⁆⁆⁆ + (6 : K) • ⁅W₁, ⁅W₁, ⁅Y₂, y₀⁆⁆⁆ = 0 := by
  intro φ W₁ Y₂ y₀
  apply φ.injective
  rw [map_zero, map_add, map_smul]
  change φ ⁅W₁, ⁅W₁, ⁅W₁, ⁅W₁, y₀⁆⁆⁆⁆ + (6 : K) • φ ⁅W₁, ⁅W₁, ⁅Y₂, y₀⁆⁆⁆ = 0
  rw [← e7_ad_pow_four_apply K, ← e7_ad_pow_two_apply K,
    e7_ad_pow_apply, e7_ad_pow_apply, LieEquiv.map_lie]
  have hW1v : φ W₁ = evalShellK K (CartanMatrix.E 7) (e7SumSpec e7Node1W1) :=
    LieEquiv.apply_symm_apply φ _
  have hY2v : φ Y₂ = evalShellK K (CartanMatrix.E 7) (e7LinSpec e7Node1Y2) :=
    LieEquiv.apply_symm_apply φ _
  have hy0v : φ y₀ = evalShellK K (CartanMatrix.E 7) (e7LinSpec e7Node1Y0) :=
    LieEquiv.apply_symm_apply φ _
  rw [hW1v, hY2v, hy0v,
    ← evalShellK_bracketSpec K (e7LinSpec_valid hY2_r) (e7LinSpec_valid hy0_r),
    ← evalShellK_e7Ad4LinSpec K (e7SumSpec_valid hW1_r) hy0_r,
    ← evalShellK_iterBracketSpec K 2 (e7SumSpec_valid hW1_r)
      (bracketSpec_valid (e7LinSpec_valid hY2_r) (e7LinSpec_valid hy0_r)),
    show (6 : K) = ((6 : ℤ) : K) by norm_num,
    ← evalShellK_scaleSpec, ← evalShellK_addSpec]
  exact evalShellK_eq_zero_of_isZeroSpec K
    (addSpec_valid (e7Ad4LinSpec_valid (e7SumSpec_valid hW1_r) hy0_r)
      (scaleSpec_valid 6 (iterBracketSpec_valid 2 (e7SumSpec_valid hW1_r)
        (bracketSpec_valid (e7LinSpec_valid hY2_r) (e7LinSpec_valid hy0_r)))))
    e7_node1_ker_zero

private theorem e7_node1_not_three {ht : DynkinType.E7.Valid}
    (D : DynkinType.ChevalleyDatum .E7 ht) (K : Type u) [Field K] [IsAlgClosed K] [CharZero K] :
    ¬ IsGenericallyTransitiveOnFlag D K ({e7I1}ᶜ) 3 := by
  let φ := e7Phi K ht
  let sb := shellBasis (CartanMatrix.E 7) K
  have h5 : ∀ γ : Fin DynkinType.E7.numRoots, |rootCoord .E7 ht γ e7I1| ≤ 2 := by
    refine shell_abs_rootCoord_le (ht := ht) K (CartanMatrix.E 7) (hB := instFactPosDefE7)
      (hev := instFactEvenDiagE 7) (CartanMatrix.E_diag 7) (CartanMatrix.E_off_diag_nonpos 7)
      e7_hCM e7I1 (by omega) fun a ↦ ?_
    have hsq := abs_coord_le_of_dualVec (B := CartanMatrix.E 7) instFactPosDefE7.out
      (i := e7I1) (w := ![4, 7, 8, 12, 9, 6, 3]) (d := 2) (by omega) e7_dual_i1 a
    have h7 : a.1 e7I1 ^ 2 ≤ 7 := by change 2 * a.1 e7I1 ^ 2 ≤ 2 * 7 at hsq; omega
    rw [abs_le]; constructor <;> nlinarith
  have hW1_c := e7_node1_W1_check
  simp only [Bool.and_eq_true] at hW1_c
  have hW1_r : e7Node1W1.all (eIsRoot 7) = true :=
    List.all_eq_true.mpr fun r hr ↦
      (Bool.and_eq_true _ _ |>.mp (List.all_eq_true.mp hW1_c.1.1.1.1 r hr)).1
  have hker_v := e7_node1_ker_valid
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hker_v
  have hY2_r : e7Node1Y2.all (fun p ↦ eIsRoot 7 p.1) = true :=
    List.all_eq_true.mpr fun p hp ↦
      (Bool.and_eq_true _ _ |>.mp (List.all_eq_true.mp hker_v.1.1.1 p hp)).1
  have hy0_r : e7Node1Y0.all (fun p ↦ eIsRoot 7 p.1) = true :=
    List.all_eq_true.mpr fun p hp ↦
      (Bool.and_eq_true _ _ |>.mp (List.all_eq_true.mp hker_v.1.1.2 p hp)).1
  let W₁ : gradeSubmodule .E7 ht e7I1 (-1) K :=
    ⟨φ.symm (evalShellK K (CartanMatrix.E 7) (e7SumSpec e7Node1W1)),
      e7SumSpec_mem_grade K ht e7I1 (-1) hW1_c.1.1.1.1⟩
  let Y₂ : gradeSubmodule .E7 ht e7I1 (-2) K :=
    ⟨φ.symm (evalShellK K (CartanMatrix.E 7) (e7LinSpec e7Node1Y2)),
      e7LinSpec_mem_grade K ht e7I1 (-2) hker_v.1.1.1⟩
  let y₀ : gradeSubmodule .E7 ht e7I1 2 K :=
    ⟨φ.symm (evalShellK K (CartanMatrix.E 7) (e7LinSpec e7Node1Y0)),
      e7LinSpec_mem_grade K ht e7I1 2 hker_v.1.1.2⟩
  have hy₀_ne : y₀ ≠ 0 := by
    intro h0
    have hval : sb.repr (φ y₀.1)
        (.inr ⟨vecOfList 7 e7Node1Probe,
          ((eIsRoot_eq_true_iff 7 e7Node1Probe).mp hker_v.1.2).2⟩) = 0 := by
      rw [h0, Submodule.coe_zero, map_zero, map_zero, Finsupp.zero_apply]
    rw [show φ y₀.1 = evalShellK K (CartanMatrix.E 7) (e7LinSpec e7Node1Y0) from
      LieEquiv.apply_symm_apply φ _,
      shellBasis_repr_evalShellK_inr K (e7LinSpec_valid hy0_r) hker_v.1.2] at hval
    exact Int.cast_ne_zero.mpr hker_v.2 hval
  refine not_isGenericallyTransitiveOnFlag_three_of_fiveGrading_adW4_injective K D h5
    (e7_hself ht e7I1) W₁ Y₂ (6 : K)
    (fun y hy ↦ e7_inj_iter K e7I1 2 (by decide) e7Node1G2 (fun _ h ↦ e7_node1_g2_classify h)
      4 e7Node1W1 e7Node1G2 e7Node1Targets hW1_r hW1_c.1.1.1.2 e7_node1_G2_cov
      e7_node1_G2_nodup rfl hW1_c.1.1.2 hW1_c.1.2 hW1_c.2 W₁.1
      (LieEquiv.apply_symm_apply φ _) y (by rw [e7_ad_pow_four_apply]; exact hy))
    y₀ hy₀_ne (e7_node1_ker_eq K ht hW1_r hY2_r hy0_r)

/-! ### Section 6: Node 6 (3-Grading with 27D `𝔤_{±1}`: `n = 3` POS, `n ≥ 4` NEG) -/

private def e7Node6G1 : List (List ℤ) :=
  [ e7r 0 0 0 0 0 1 1, e7r 0 0 0 1 1 1 1, e7r 0 0 1 1 1 1 1, e7r 0 0 0 0 0 0 1, e7r 1 0 1 1 1 1 1,
    e7r 0 0 0 0 1 1 1, e7r 0 1 1 2 1 1 1, e7r 1 1 2 3 2 2 1, e7r 0 1 1 2 2 2 1, e7r 1 1 1 2 1 1 1,
    e7r 0 1 0 1 1 1 1, e7r 1 1 1 2 2 2 1, e7r 1 1 2 2 1 1 1, e7r 0 1 1 1 1 1 1, e7r 1 1 2 2 2 2 1,
    e7r 1 1 1 1 1 1 1, e7r 1 2 2 3 2 2 1, e7r 1 1 2 3 2 1 1, e7r 0 1 1 2 2 1 1, e7r 1 1 2 3 3 2 1,
    e7r 1 1 1 2 2 1 1, e7r 1 1 2 2 2 1 1, e7r 1 2 2 4 3 2 1, e7r 1 2 3 4 3 2 1, e7r 1 2 2 3 2 1 1,
    e7r 2 2 3 4 3 2 1, e7r 1 2 2 3 3 2 1 ]

private def e7Node6Gm1 : List (List ℤ) :=
  [ e7r (-2) (-2) (-3) (-4) (-3) (-2) (-1), e7r (-1) (-2) (-3) (-4) (-3) (-2) (-1),
    e7r (-1) (-2) (-2) (-4) (-3) (-2) (-1), e7r (-1) (-2) (-2) (-3) (-3) (-2) (-1),
    e7r (-1) (-2) (-2) (-3) (-2) (-2) (-1), e7r (-1) (-2) (-2) (-3) (-2) (-1) (-1),
    e7r (-1) (-1) (-2) (-3) (-3) (-2) (-1), e7r (-1) (-1) (-2) (-3) (-2) (-2) (-1),
    e7r (-1) (-1) (-2) (-3) (-2) (-1) (-1), e7r (-1) (-1) (-2) (-2) (-2) (-2) (-1),
    e7r (-1) (-1) (-2) (-2) (-2) (-1) (-1), e7r (-1) (-1) (-2) (-2) (-1) (-1) (-1),
    e7r (-1) (-1) (-1) (-2) (-2) (-2) (-1), e7r (-1) (-1) (-1) (-2) (-2) (-1) (-1),
    e7r (-1) (-1) (-1) (-2) (-1) (-1) (-1), e7r (-1) (-1) (-1) (-1) (-1) (-1) (-1),
    e7r (-1) 0 (-1) (-1) (-1) (-1) (-1), e7r 0 (-1) (-1) (-2) (-2) (-2) (-1),
    e7r 0 (-1) (-1) (-2) (-2) (-1) (-1), e7r 0 (-1) (-1) (-2) (-1) (-1) (-1),
    e7r 0 (-1) (-1) (-1) (-1) (-1) (-1), e7r 0 (-1) 0 (-1) (-1) (-1) (-1),
    e7r 0 0 (-1) (-1) (-1) (-1) (-1), e7r 0 0 0 (-1) (-1) (-1) (-1), e7r 0 0 0 0 (-1) (-1) (-1),
    e7r 0 0 0 0 0 (-1) (-1), e7r 0 0 0 0 0 0 (-1) ]

private def e7Node6X0 : List (List ℤ) :=
  [ e7r 0 (-1) (-1) (-2) (-2) (-1) (-1), e7r (-1) (-1) (-1) (-1) (-1) (-1) (-1),
    e7r (-1) (-1) (-2) (-3) (-2) (-2) (-1) ]

private def e7Node6G0Gens : List (Bool × List ℤ) :=
  [ (true, e7r 1 0 0 0 0 0 0),
    (true, e7r 0 1 0 0 0 0 0),
    (true, e7r 0 0 0 0 0 0 1),
    (false, e7r (-1) (-1) (-2) (-3) (-2) (-1) 0),
    (false, e7r (-1) (-1) (-2) (-2) (-1) (-1) 0),
    (false, e7r (-1) (-1) (-1) (-2) (-1) (-1) 0),
    (false, e7r (-1) (-1) (-1) (-1) (-1) (-1) 0),
    (false, e7r (-1) (-1) (-1) (-1) 0 0 0),
    (false, e7r (-1) 0 (-1) (-1) (-1) (-1) 0),
    (false, e7r (-1) 0 (-1) (-1) 0 0 0),
    (false, e7r (-1) 0 (-1) 0 0 0 0),
    (false, e7r (-1) 0 0 0 0 0 0),
    (false, e7r 0 (-1) (-1) (-2) (-1) (-1) 0),
    (false, e7r 0 0 (-1) (-1) (-1) (-1) 0),
    (false, e7r 0 0 (-1) (-1) 0 0 0),
    (false, e7r 0 0 0 (-1) (-1) (-1) 0),
    (false, e7r 0 0 0 (-1) 0 0 0),
    (false, e7r 0 0 0 0 0 (-1) 0),
    (false, e7r 0 0 0 0 1 0 0),
    (false, e7r 0 0 0 1 1 0 0),
    (false, e7r 0 0 1 1 1 0 0),
    (false, e7r 0 1 0 0 0 0 0),
    (false, e7r 0 1 0 1 1 0 0),
    (false, e7r 0 1 1 1 1 0 0),
    (false, e7r 0 1 1 2 1 0 0),
    (false, e7r 0 1 1 2 2 1 0),
    (false, e7r 1 1 1 1 1 0 0) ]

private def e7Node6Preimages : List (ℤ × List (ℕ × ℤ)) :=
  [ (1, [(3, -1)]),
    (1, [(4, 1)]),
    (1, [(5, 1)]),
    (1, [(6, 1)]),
    (1, [(12, -1)]),
    (1, [(7, 1)]),
    (1, [(8, 1)]),
    (2, [(0, -1), (1, 2), (2, -1)]),
    (1, [(9, 1)]),
    (1, [(13, -1)]),
    (1, [(10, 1)]),
    (1, [(14, -1)]),
    (1, [(15, 1)]),
    (1, [(11, 1)]),
    (1, [(16, 1)]),
    (2, [(0, -1), (2, -1)]),
    (1, [(21, 1)]),
    (1, [(17, 1)]),
    (2, [(0, 1), (2, -1)]),
    (1, [(18, 1)]),
    (1, [(19, 1)]),
    (1, [(20, 1)]),
    (1, [(22, 1)]),
    (1, [(23, 1)]),
    (1, [(24, 1)]),
    (1, [(26, 1)]),
    (1, [(25, 1)]) ]

private def e7G0GenSpec (g : Bool × List ℤ) : ShellSpec :=
  if g.1 then cartanSpec g.2 else rootSpec 7 g.2

private def e7G0LinSpec : List (ℕ × ℤ) → ShellSpec
  | [] => cartanSpec (vecZero 7)
  | (idx, c) :: rest =>
    addSpec 7 (scaleSpec 7 c (e7G0GenSpec (e7Node6G0Gens.getD idx (true, vecZero 7))))
      (e7G0LinSpec rest)

private theorem e7_node6_g0_gens_valid :
    e7Node6G0Gens.all (fun g ↦
      if g.1 then g.2.length == 7 else eIsRoot 7 g.2 && decide (g.2.getD 6 0 = 0)) = true := by
  decide

private theorem e7G0GenSpec_valid {g : Bool × List ℤ}
    (hg : (if g.1 then g.2.length == 7
      else eIsRoot 7 g.2 && decide (g.2.getD 6 0 = 0)) = true) :
    (e7G0GenSpec g).Valid 7 = true := by
  cases hb : g.1
  · simp only [hb, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hg
    simp only [e7G0GenSpec, hb, Bool.false_eq_true, ↓reduceIte]
    exact rootSpec_valid hg.1
  · simp only [hb, ↓reduceIte, beq_iff_eq] at hg
    simp only [e7G0GenSpec, hb, ↓reduceIte]
    exact cartanSpec_valid hg

private theorem e7G0LinSpec_valid (terms : List (ℕ × ℤ)) :
    (e7G0LinSpec terms).Valid 7 = true := by
  induction terms with
  | nil => exact cartanSpec_valid (vecZero_length 7)
  | cons p rest ih =>
    have hg : (if (e7Node6G0Gens.getD p.1 (true, vecZero 7)).1 then
        (e7Node6G0Gens.getD p.1 (true, vecZero 7)).2.length == 7
      else eIsRoot 7 (e7Node6G0Gens.getD p.1 (true, vecZero 7)).2 &&
        decide ((e7Node6G0Gens.getD p.1 (true, vecZero 7)).2.getD 6 0 = 0)) = true := by
      by_cases hlt : p.1 < e7Node6G0Gens.length
      · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
        exact List.all_eq_true.mp e7_node6_g0_gens_valid _ (List.getElem_mem hlt)
      · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega), Option.getD_none]
        decide
    exact addSpec_valid (scaleSpec_valid p.2 (e7G0GenSpec_valid hg)) ih

private theorem e7G0LinSpec_mem_levi (K : Type u) [Field K] [IsAlgClosed K] [CharZero K]
    (ht : DynkinType.E7.Valid) (terms : List (ℕ × ℤ)) :
    (e7Phi K ht).symm (evalShellK K (CartanMatrix.E 7) (e7G0LinSpec terms)) ∈
      leviSubalgebra .E7 ht e7I6 K := by
  rw [mem_leviSubalgebra_iff_mem_gradeSubmodule_zero K e7I6]
  induction terms with
  | nil =>
    simp only [e7G0LinSpec, evalShellK_cartanSpec, vecOfList_vecZero, shellCartan_def, map_zero,
      TensorProduct.tmul_zero]
    exact (gradeSubmodule .E7 ht e7I6 0 K).zero_mem
  | cons p rest ih =>
    let g := e7Node6G0Gens.getD p.1 (true, vecZero 7)
    have hg : (if g.1 then g.2.length == 7
        else eIsRoot 7 g.2 && decide (g.2.getD 6 0 = 0)) = true := by
      by_cases hlt : p.1 < e7Node6G0Gens.length
      · have hgeq : g = e7Node6G0Gens[p.1] := by
          dsimp only [g]
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
        rw [hgeq]
        exact List.all_eq_true.mp e7_node6_g0_gens_valid _ (List.getElem_mem hlt)
      · have hgeq : g = (true, vecZero 7) := by
          dsimp only [g]
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega), Option.getD_none]
        rw [hgeq]; decide
    have hgm : (e7Phi K ht).symm (evalShellK K (CartanMatrix.E 7) (e7G0GenSpec g)) ∈
        gradeSubmodule .E7 ht e7I6 0 K := by
      cases hb : g.1
      · simp only [hb, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hg
        simp only [e7G0GenSpec, hb, Bool.false_eq_true, ↓reduceIte, evalShellK_rootSpec K hg.1]
        exact e7_shellRoot_mem_grade K ht e7I6 0 _ hg.2
      · simp only [e7G0GenSpec, hb, ↓reduceIte, evalShellK_cartanSpec]
        exact e7_shellCartan_mem_grade_zero K ht e7I6 _
    simp only [e7G0LinSpec, evalShellK_addSpec, evalShellK_scaleSpec, map_add, map_smul]
    exact (gradeSubmodule .E7 ht e7I6 0 K).add_mem
      ((gradeSubmodule .E7 ht e7I6 0 K).smul_mem _ hgm) ih

private theorem e7_node6_X0_check :
    e7Node6X0.all (fun r ↦ eIsRoot 7 r && decide (r.getD 6 0 = -1)) &&
    e7Node6G1.all (fun r ↦ eIsRoot 7 r && decide (r.getD 6 0 = 1)) &&
    e7Node6Gm1.all (fun r ↦ eIsRoot 7 r && decide (r.getD 6 0 = -1)) &&
    (e7Imgs 2 e7Node6X0 e7Node6G1).all (ShellSpec.Valid 7) &&
    checkValidRoots 7 e7Node6Gm1 &&
    checkTriangular (e7Imgs 2 e7Node6X0 e7Node6G1) e7Node6Gm1 = true := by decide

private theorem e7_node6_preimages_check :
    (e7Node6Preimages.length == e7Node6Gm1.length) &&
    (List.range e7Node6Gm1.length).all (fun k ↦
      let pr := e7Node6Preimages.getD k (0, [])
      let r := e7Node6Gm1.getD k []
      decide (pr.1 ≠ 0) &&
      isZeroSpec (addSpec 7
        (bracketSpec 7 (e7G0LinSpec pr.2) (e7SumSpec e7Node6X0))
        (scaleSpec 7 (-pr.1) (rootSpec 7 r)))) = true := by decide

private theorem e7_node6_G1_nodup : e7Node6G1.Nodup := by decide

private theorem e7_node6_Gm1_nodup : e7Node6Gm1.Nodup := by decide

private theorem e7_node6_G1_cov : e7Node6G1.all (fun r ↦ decide (r ∈ e7Node6G1)) = true := by decide

private theorem e7_node6_Gm1_cov :
    e7Node6Gm1.all (fun r ↦ decide (r ∈ e7Node6Gm1)) = true := by decide

private theorem e7_node6_neg_mem :
    e7Node6G1.all (fun r ↦ decide (vecNeg 7 r ∈ e7Node6Gm1)) = true := by decide

private def e7Node6FromV (v0 v1 v2 v3 v4 : ℤ) : List ℤ :=
  e7r 0 ((v0 + v1 + v2 + v3 + v4 + 1) / 2) ((v0 + v1 + v2 + v3 - v4 + 1) / 2)
    (v0 + v1 + v2 + 1) (v0 + v1 + 1) (v0 + 1) 1

private theorem e7_node6_a0_zero_fin3 :
    ∀ b0 b1 b2 b3 b4 : Fin 3,
      let v0 := e7Fin3Val b0; let v1 := e7Fin3Val b1; let v2 := e7Fin3Val b2
      let v3 := e7Fin3Val b3; let v4 := e7Fin3Val b4
      v0 ^ 2 + v1 ^ 2 + v2 ^ 2 + v3 ^ 2 + v4 ^ 2 = 1 →
      (v0 + v1 + v2 + v3 + v4 + 1) % 2 = 0 →
      e7Node6FromV v0 v1 v2 v3 v4 ∈ e7Node6G1 := by decide

private def e7SignPm (b : Bool) : ℤ := if b then 1 else -1

private def e7Node6FromU (u0 u1 u2 u3 u4 : ℤ) : List ℤ :=
  e7r 1 ((u0 + u1 + u2 + u3 + u4 + 5) / 4) ((u0 + u1 + u2 + u3 - u4 + 7) / 4)
    ((u0 + u1 + u2 + 5) / 2) ((u0 + u1 + 4) / 2) ((u0 + 3) / 2) 1

private theorem e7_node6_a0_one_bool5 :
    ∀ b0 b1 b2 b3 b4 : Bool,
      let u0 := e7SignPm b0; let u1 := e7SignPm b1; let u2 := e7SignPm b2
      let u3 := e7SignPm b3; let u4 := e7SignPm b4
      (u0 + u1 + u2 + u3 + u4 + 5) % 4 = 0 →
      e7Node6FromU u0 u1 u2 u3 u4 ∈ e7Node6G1 := by decide

private theorem e7_node6_a0_two_mem : e7r 2 2 3 4 3 2 1 ∈ e7Node6G1 := by decide

private theorem exists_signPm_eq_of_odd_sq_le_one {z : ℤ} (hz : z ^ 2 ≤ 1) (hodd : z % 2 ≠ 0) :
    ∃ b : Bool, e7SignPm b = z := by
  rcases int_sq_le_one_cases hz with rfl | rfl | rfl
  · exact ⟨false, rfl⟩
  · exact absurd (by decide) hodd
  · exact ⟨true, rfl⟩

private theorem odd_sq_ge_one {z : ℤ} (hodd : z % 2 ≠ 0) : 1 ≤ z ^ 2 := by
  rcases le_or_gt z (-1) with h | h
  · nlinarith
  · have h1 : 1 ≤ z := by omega
    nlinarith

private theorem e7_node6_g1_classify {a : (CartanMatrix.E 7).normTwoShell} (h6 : a.1 6 = 1) :
    a.1 ∈ e7Node6G1.map (vecOfList 7) := by
  have hsos := e7_quad_sos_a6_one h6
  have hnn : 0 ≤ (2 * a.1 5 - a.1 0 - 2) ^ 2 ∧ 0 ≤ (2 * (a.1 4 - a.1 5) - a.1 0) ^ 2 ∧
      0 ≤ (2 * (a.1 3 - a.1 4) - a.1 0) ^ 2 ∧
      0 ≤ (2 * (a.1 1 + a.1 2 - a.1 3) - a.1 0) ^ 2 ∧
      0 ≤ (2 * (a.1 1 - a.1 2) + a.1 0) ^ 2 :=
    ⟨sq_nonneg _, sq_nonneg _, sq_nonneg _, sq_nonneg _, sq_nonneg _⟩
  have ha0_bnd : 3 * a.1 0 ^ 2 - 4 * a.1 0 ≤ 4 := by omega
  have ha0_cases : a.1 0 = 0 ∨ a.1 0 = 1 ∨ a.1 0 = 2 := by
    rcases le_or_gt (a.1 0) (-1) with h | h
    · nlinarith
    · rcases le_or_gt 3 (a.1 0) with h2 | h2
      · nlinarith
      · omega
  rcases ha0_cases with h0 | h0 | h0
  · rw [h0] at hsos
    have hdiv : (a.1 5 - 1) ^ 2 + (a.1 4 - a.1 5) ^ 2 + (a.1 3 - a.1 4) ^ 2 +
        (a.1 1 + a.1 2 - a.1 3) ^ 2 + (a.1 1 - a.1 2) ^ 2 = 1 := by linarith
    have hnn0 : 0 ≤ (a.1 5 - 1) ^ 2 ∧ 0 ≤ (a.1 4 - a.1 5) ^ 2 ∧ 0 ≤ (a.1 3 - a.1 4) ^ 2 ∧
        0 ≤ (a.1 1 + a.1 2 - a.1 3) ^ 2 ∧ 0 ≤ (a.1 1 - a.1 2) ^ 2 :=
      ⟨sq_nonneg _, sq_nonneg _, sq_nonneg _, sq_nonneg _, sq_nonneg _⟩
    obtain ⟨b0, hb0⟩ := exists_fin3_eq_of_sq_le_one (z := a.1 5 - 1) (by omega)
    obtain ⟨b1, hb1⟩ := exists_fin3_eq_of_sq_le_one (z := a.1 4 - a.1 5) (by omega)
    obtain ⟨b2, hb2⟩ := exists_fin3_eq_of_sq_le_one (z := a.1 3 - a.1 4) (by omega)
    obtain ⟨b3, hb3⟩ := exists_fin3_eq_of_sq_le_one (z := a.1 1 + a.1 2 - a.1 3) (by omega)
    obtain ⟨b4, hb4⟩ := exists_fin3_eq_of_sq_le_one (z := a.1 1 - a.1 2) (by omega)
    have hsum : e7Fin3Val b0 ^ 2 + e7Fin3Val b1 ^ 2 + e7Fin3Val b2 ^ 2 +
        e7Fin3Val b3 ^ 2 + e7Fin3Val b4 ^ 2 = 1 := by
      rw [hb0, hb1, hb2, hb3, hb4]; exact hdiv
    have hmod : (e7Fin3Val b0 + e7Fin3Val b1 + e7Fin3Val b2 +
        e7Fin3Val b3 + e7Fin3Val b4 + 1) % 2 = 0 := by
      rw [hb0, hb1, hb2, hb3, hb4]; omega
    refine List.mem_map.mpr ⟨e7Node6FromV (e7Fin3Val b0) (e7Fin3Val b1) (e7Fin3Val b2)
      (e7Fin3Val b3) (e7Fin3Val b4), e7_node6_a0_zero_fin3 b0 b1 b2 b3 b4 hsum hmod, ?_⟩
    dsimp only [e7Node6FromV]
    exact vecOfList7_eq_iff a.1 _ _ _ _ _ _ _
      (by omega) (by rw [hb0, hb1, hb2, hb3, hb4]; omega)
      (by rw [hb0, hb1, hb2, hb3, hb4]; omega) (by rw [hb0, hb1, hb2]; omega)
      (by rw [hb0, hb1]; omega) (by rw [hb0]; omega) (by omega)
  · rw [h0] at hsos
    have g0 := odd_sq_ge_one (z := 2 * a.1 5 - 1 - 2) (by omega)
    have g1 := odd_sq_ge_one (z := 2 * (a.1 4 - a.1 5) - 1) (by omega)
    have g2 := odd_sq_ge_one (z := 2 * (a.1 3 - a.1 4) - 1) (by omega)
    have g3 := odd_sq_ge_one (z := 2 * (a.1 1 + a.1 2 - a.1 3) - 1) (by omega)
    have g4 := odd_sq_ge_one (z := 2 * (a.1 1 - a.1 2) + 1) (by omega)
    obtain ⟨b0, hb0⟩ := exists_signPm_eq_of_odd_sq_le_one
      (z := 2 * a.1 5 - 1 - 2) (by omega) (by omega)
    obtain ⟨b1, hb1⟩ := exists_signPm_eq_of_odd_sq_le_one
      (z := 2 * (a.1 4 - a.1 5) - 1) (by omega) (by omega)
    obtain ⟨b2, hb2⟩ := exists_signPm_eq_of_odd_sq_le_one
      (z := 2 * (a.1 3 - a.1 4) - 1) (by omega) (by omega)
    obtain ⟨b3, hb3⟩ := exists_signPm_eq_of_odd_sq_le_one
      (z := 2 * (a.1 1 + a.1 2 - a.1 3) - 1) (by omega) (by omega)
    obtain ⟨b4, hb4⟩ := exists_signPm_eq_of_odd_sq_le_one
      (z := 2 * (a.1 1 - a.1 2) + 1) (by omega) (by omega)
    have hmod : (e7SignPm b0 + e7SignPm b1 + e7SignPm b2 +
        e7SignPm b3 + e7SignPm b4 + 5) % 4 = 0 := by
      rw [hb0, hb1, hb2, hb3, hb4]; omega
    refine List.mem_map.mpr ⟨e7Node6FromU (e7SignPm b0) (e7SignPm b1) (e7SignPm b2)
      (e7SignPm b3) (e7SignPm b4), e7_node6_a0_one_bool5 b0 b1 b2 b3 b4 hmod, ?_⟩
    dsimp only [e7Node6FromU]
    exact vecOfList7_eq_iff a.1 _ _ _ _ _ _ _
      (by omega) (by rw [hb0, hb1, hb2, hb3, hb4]; omega)
      (by rw [hb0, hb1, hb2, hb3, hb4]; omega) (by rw [hb0, hb1, hb2]; omega)
      (by rw [hb0, hb1]; omega) (by rw [hb0]; omega) (by omega)
  · rw [h0] at hsos hnn
    have z0 := sq_eq_zero_iff.mp (by omega : (2 * a.1 5 - 2 - 2) ^ 2 = 0)
    have z1 := sq_eq_zero_iff.mp (by omega : (2 * (a.1 4 - a.1 5) - 2) ^ 2 = 0)
    have z2 := sq_eq_zero_iff.mp (by omega : (2 * (a.1 3 - a.1 4) - 2) ^ 2 = 0)
    have z3 := sq_eq_zero_iff.mp (by omega : (2 * (a.1 1 + a.1 2 - a.1 3) - 2) ^ 2 = 0)
    have z4 := sq_eq_zero_iff.mp (by omega : (2 * (a.1 1 - a.1 2) + 2) ^ 2 = 0)
    refine List.mem_map.mpr ⟨e7r 2 2 3 4 3 2 1, e7_node6_a0_two_mem, ?_⟩
    exact vecOfList7_eq_iff a.1 2 2 3 4 3 2 1
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)

private theorem e7_node6_gm1_classify {a : (CartanMatrix.E 7).normTwoShell} (h6 : a.1 6 = -1) :
    a.1 ∈ e7Node6Gm1.map (vecOfList 7) := by
  let na : (CartanMatrix.E 7).normTwoShell := ⟨-a.1, _root_.Matrix.neg_mem_normTwoShell.mpr a.2⟩
  have hna : na.1 6 = 1 := by change -a.1 6 = 1; omega
  obtain ⟨r, hr, hreq⟩ := List.mem_map.mp (e7_node6_g1_classify hna)
  refine List.mem_map.mpr ⟨vecNeg 7 r,
    of_decide_eq_true (List.all_eq_true.mp e7_node6_neg_mem r hr), ?_⟩
  rw [vecOfList_vecNeg, hreq]; exact neg_neg a.1

private theorem e7_node6_three_grading (K : Type u) [Field K] [IsAlgClosed K] [CharZero K]
    (ht : DynkinType.E7.Valid) (γ : Fin DynkinType.E7.numRoots) :
    |rootCoord .E7 ht γ e7I6| ≤ 1 := by
  refine shell_abs_rootCoord_le (ht := ht) K (CartanMatrix.E 7) (hB := instFactPosDefE7)
    (hev := instFactEvenDiagE 7) (CartanMatrix.E_diag 7) (CartanMatrix.E_off_diag_nonpos 7)
    e7_hCM e7I6 (by omega) (fun a ↦ ?_) γ
  have hsq := abs_coord_le_of_dualVec (B := CartanMatrix.E 7) instFactPosDefE7.out
    (i := e7I6) (w := ![2, 3, 4, 6, 5, 4, 3]) (d := 2) (by omega) e7_dual_i6 a
  have h3 : a.1 e7I6 ^ 2 ≤ 3 := by change 2 * a.1 e7I6 ^ 2 ≤ 2 * 3 at hsq; omega
  rw [abs_le]; constructor <;> nlinarith

private theorem e7_node6_three {ht : DynkinType.E7.Valid}
    (D : DynkinType.ChevalleyDatum .E7 ht) (K : Type u) [Field K] [IsAlgClosed K] [CharZero K] :
    IsGenericallyTransitiveOnFlag D K ({e7I6}ᶜ) 3 := by
  let φ := e7Phi K ht
  have hX_c := e7_node6_X0_check
  simp only [Bool.and_eq_true] at hX_c
  have hX0_r : e7Node6X0.all (eIsRoot 7) = true :=
    List.all_eq_true.mpr fun r hr ↦
      (Bool.and_eq_true _ _ |>.mp (List.all_eq_true.mp hX_c.1.1.1.1.1 r hr)).1
  let X₀ : gradeSubmodule .E7 ht e7I6 (-1) K :=
    ⟨φ.symm (evalShellK K (CartanMatrix.E 7) (e7SumSpec e7Node6X0)),
      e7SumSpec_mem_grade K ht e7I6 (-1) hX_c.1.1.1.1.1⟩
  have h3 := e7_node6_three_grading K ht
  refine isGenericallyTransitiveOnFlag_of_threeGrading_levi_surjective K D h3 (e7_hself ht e7I6)
    (r := 1) (fun _ ↦ X₀) ?_
  let f : leviSubalgebra .E7 ht e7I6 K →ₗ[K] gradeSubmodule .E7 ht e7I6 (-1) K :=
    { toFun := fun h ↦ ⟨⁅h.1, X₀.1⁆, by
        have hh0 := (mem_leviSubalgebra_iff_mem_gradeSubmodule_zero K e7I6 h.1).mp h.2
        have hm := lie_gradeSubmodule_mem K e7I6 hh0 X₀.2
        rwa [zero_add] at hm⟩
      map_add' := fun _ _ ↦ Subtype.ext (add_lie _ _ _)
      map_smul' := fun _ _ ↦ Subtype.ext (by
        simp only [RingHom.id_apply, SetLike.val_smul, smul_lie]) }
  have hgm1_all := hX_c.1.1.1.2
  let rootOf : Fin e7Node6Gm1.length → (CartanMatrix.E 7).normTwoShell := fun k ↦
    have hk := Bool.and_eq_true _ _ |>.mp
      (List.all_eq_true.mp hgm1_all (e7Node6Gm1.get k) (List.get_mem _ k))
    ⟨vecOfList 7 (e7Node6Gm1.get k), ((eIsRoot_eq_true_iff 7 _).mp hk.1).2⟩
  let vs : Fin e7Node6Gm1.length → gradeSubmodule .E7 ht e7I6 (-1) K := fun k ↦
    have hk := Bool.and_eq_true _ _ |>.mp
      (List.all_eq_true.mp hgm1_all (e7Node6Gm1.get k) (List.get_mem _ k))
    ⟨φ.symm (shellRoot (CartanMatrix.E 7) K (rootOf k)),
      e7_shellRoot_mem_grade K ht e7I6 (-1) (rootOf k) (of_decide_eq_true hk.2)⟩
  have hspan : Submodule.span K (Set.range vs) = ⊤ := by
    rw [eq_top_iff]
    intro y _
    rw [e7_grade_eq_sum_roots K e7I6 (-1) (by decide) e7Node6Gm1 e7Node6Gm1
      (fun _ h ↦ e7_node6_gm1_classify h) hgm1_all e7_node6_Gm1_cov e7_node6_Gm1_nodup y]
    exact Submodule.sum_mem _ fun k _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
  have hpre_c := e7_node6_preimages_check
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range,
    decide_eq_true_eq] at hpre_c
  have hf_surj : Function.Surjective f := surjective_of_shellPreimages f vs hspan fun k ↦ by
    obtain ⟨hden, hz⟩ := hpre_c.2 k.1 k.2
    let pr := e7Node6Preimages.getD k.1 (0, [])
    let h_elem : leviSubalgebra .E7 ht e7I6 K :=
      ⟨φ.symm (evalShellK K (CartanMatrix.E 7) (e7G0LinSpec pr.2)),
        e7G0LinSpec_mem_levi K ht pr.2⟩
    refine ⟨h_elem, pr.1, hden, ?_⟩
    apply Subtype.ext; apply φ.injective
    have hrk_r : eIsRoot 7 (e7Node6Gm1.get k) = true :=
      (Bool.and_eq_true _ _ |>.mp (List.all_eq_true.mp hgm1_all _ (List.get_mem _ k))).1
    have hgetD : e7Node6Gm1.getD k.1 [] = e7Node6Gm1.get k := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem k.2, Option.getD_some]; rfl
    rw [hgetD] at hz
    have h0 := evalShellK_eq_zero_of_isZeroSpec K
      (addSpec_valid (bracketSpec_valid (e7G0LinSpec_valid pr.2) (e7SumSpec_valid hX0_r))
        (scaleSpec_valid (-pr.1) (rootSpec_valid hrk_r))) hz
    rw [evalShellK_addSpec,
      evalShellK_bracketSpec K (e7G0LinSpec_valid pr.2) (e7SumSpec_valid hX0_r),
      evalShellK_scaleSpec, evalShellK_rootSpec K hrk_r, Int.cast_neg, neg_smul,
      add_neg_eq_zero] at h0
    change φ ⁅h_elem.1, X₀.1⁆ = φ ((pr.1 : K) • (vs k).1)
    rw [LieEquiv.map_lie, map_smul, show φ h_elem.1 = _ from LieEquiv.apply_symm_apply φ _,
      show φ X₀.1 = _ from LieEquiv.apply_symm_apply φ _,
      show φ (vs k).1 = _ from LieEquiv.apply_symm_apply φ _]
    exact h0
  intro Y
  obtain ⟨h, hh⟩ := hf_surj (Y 0)
  exact ⟨h, funext fun k ↦ by fin_cases k; exact hh⟩

private theorem e7_node6_not_four {ht : DynkinType.E7.Valid}
    (D : DynkinType.ChevalleyDatum .E7 ht) (K : Type u) [Field K] [IsAlgClosed K] [CharZero K] :
    ¬ IsGenericallyTransitiveOnFlag D K ({e7I6}ᶜ) 4 := by
  let φ := e7Phi K ht
  have hX_c := e7_node6_X0_check
  simp only [Bool.and_eq_true] at hX_c
  have hX0_r : e7Node6X0.all (eIsRoot 7) = true :=
    List.all_eq_true.mpr fun r hr ↦
      (Bool.and_eq_true _ _ |>.mp (List.all_eq_true.mp hX_c.1.1.1.1.1 r hr)).1
  let X₀ : gradeSubmodule .E7 ht e7I6 (-1) K :=
    ⟨φ.symm (evalShellK K (CartanMatrix.E 7) (e7SumSpec e7Node6X0)),
      e7SumSpec_mem_grade K ht e7I6 (-1) hX_c.1.1.1.1.1⟩
  refine not_isGenericallyTransitiveOnFlag_four_of_threeGrading_injective K D
    (e7_node6_three_grading K ht) (e7_hself ht e7I6) X₀ fun y hy ↦
      e7_inj_iter K e7I6 1 (by decide) e7Node6G1 (fun _ h ↦ e7_node6_g1_classify h)
        2 e7Node6X0 e7Node6G1 e7Node6Gm1 hX0_r hX_c.1.1.1.1.2 e7_node6_G1_cov
        e7_node6_G1_nodup rfl hX_c.1.1.2 hX_c.1.2 hX_c.2 X₀.1
        (LieEquiv.apply_symm_apply φ _) y (by rw [e7_ad_pow_two_apply]; exact hy)

/-! ### Section 7: Main Type $E_7$ Classification Theorem -/

/-- **Type $E_7$ Popov classification**: for a valid type-$E_7$ Chevalley datum
`D : DynkinType.ChevalleyDatum .E7 ht` (with `ht : DynkinType.E7.Valid`), an algebraically closed
field `K` (`[Field K]`, `[IsAlgClosed K]`, `[CharZero K]`), a 0-indexed simple-root node
`i : Fin DynkinType.E7.rank` (corresponding to Bourbaki node `i.1 + 1` in $\{1, \dots, 7\}$), and
`n : ℕ`, the group acts generically $n$-transitively on the maximal-parabolic flag variety
$G_D(K) / P_{\{i\}^c}(K)$ (`IsGenericallyTransitiveOnFlag D K ({i}ᶜ) n`) if and only if
`n ≤ 2` or `DynkinType.E7.InPopovMaximalParabolicTable n (i.1 + 1)` (equivalently,
`(n, i.1 + 1) = (3, 7)` in Bourbaki numbering). -/
theorem popov_typeE7_iff {ht : DynkinType.E7.Valid} (D : DynkinType.ChevalleyDatum .E7 ht)
    (K : Type u) [Field K] [IsAlgClosed K] [CharZero K]
    (i : Fin DynkinType.E7.rank) (n : ℕ) :
    IsGenericallyTransitiveOnFlag D K ({i}ᶜ) n ↔
      n ≤ 2 ∨ DynkinType.E7.InPopovMaximalParabolicTable n (i.1 + 1) := by
  simp only [inPopovMaximalParabolicTable_E7]
  have hdim45 : ∀ (j : Fin DynkinType.E7.rank) (rs : List (List ℤ)),
      rs.length = 45 → checkNegRootsList 7 j.1 rs = true →
      ¬ IsGenericallyTransitiveOnFlag D K ({j}ᶜ) 3 := fun j rs hlen hchk h3j ↦ by
    have hdim := dim_bound_of_isGenericallyTransitiveOnFlag D K ({j}ᶜ) 3 h3j
    have hcard := shell_card_negRoots_ge_of_checkNegRootsList (ht := ht) K (CartanMatrix.E 7)
      (hB := instFactPosDefE7) (hev := instFactEvenDiagE 7) (CartanMatrix.E_diag 7)
      (CartanMatrix.E_off_diag_nonpos 7) e7_hCM rfl j rs hchk
    rw [hlen] at hcard
    simp only [DynkinType.rank_E7, DynkinType.numRoots_E7] at hdim
    have hle : 3 * 45 ≤ 7 + 126 := (Nat.mul_le_mul_left 3 hcard).trans hdim
    omega
  constructor
  · intro hgen
    by_cases hn2 : n ≤ 2
    · exact Or.inl hn2
    · have hn3 : 3 ≤ n := by omega
      have h3 : IsGenericallyTransitiveOnFlag D K ({i}ᶜ) 3 :=
        isGenericallyTransitiveOnFlag_mono_nat D hn3 hgen
      fin_cases i
      · exact absurd h3 (e7_node0_not_three D K)
      · exact absurd h3 (e7_node1_not_three D K)
      · exact absurd h3 (hdim45 e7I2 e7Neg2 rfl e7_neg2_check)
      · exact absurd h3 (hdim45 e7I3 e7Neg3 rfl e7_neg3_check)
      · exact absurd h3 (hdim45 e7I4 e7Neg4 rfl e7_neg4_check)
      · exact absurd h3 (e7_node5_not_three D K)
      · by_cases hn4 : 4 ≤ n
        · exact absurd (isGenericallyTransitiveOnFlag_mono_nat D hn4 hgen) (e7_node6_not_four D K)
        · exact Or.inr ⟨by omega, rfl⟩
  · rintro (hn | ⟨rfl, hi⟩)
    · exact isGenericallyTransitiveOnFlag_le_two D K ({i}ᶜ) hn
    · have hieq : i = e7I6 := Fin.ext (by change i.1 = 6; omega)
      rw [hieq]
      exact e7_node6_three D K

end TypeE7

end TauCeti.PopovProof
