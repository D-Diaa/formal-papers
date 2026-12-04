/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Normed.Affine.AddTorsor
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import PaperLib.KnotTheory.Reidemeister.LinkPLIsotopy
public import PaperLib.KnotTheory.Reidemeister.PolygonalEquivalence
public import PaperLib.KnotTheory.Reidemeister.PolygonalSubdivision

import Mathlib.LinearAlgebra.AffineSpace.Basis
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PaperLib.Geometry.Polygon.Basic
import PaperLib.KnotTheory.Reidemeister.PolyhedralPush

/-!
# Piecewise-Linear Ambient Isotopy Realization of Δ-Moves

This module realizes elementary Δ-expansions, component-preserving Δ-equivalences, and link
equivalences on polygonal links in a finite-dimensional real normed affine space `P` (modeled on
`V`) by compactly supported jointly piecewise-linear and slicewise piecewise-linear ambient
isotopies (`octahedronPushJointPL` and `octahedronPushSlicePL`) with identical final
homeomorphisms, keeping the support of the isotopies inside any prescribed open neighborhood of the
Δ-move triangle and fixing `K.support \ openSegment ℝ a b` pointwise at all times `t ∈ [0, 1]`.

## Main results

* `PaperLib.KnotTheory.IsDeltaExpansion.exists_joint_and_slice_plAmbientIsotopy`,
  `PaperLib.KnotTheory.IsDeltaExpansion.exists_plAmbientIsotopy`,
  `PaperLib.KnotTheory.IsDeltaExpansion.exists_slicePLAmbientIsotopy`: a single Δ-expansion is
  realized by compactly supported jointly PL and slicewise PL ambient isotopies with identical
  final homeomorphism, fixing `K.support \ (a, b)` at all times and supported inside any open
  neighborhood of the Δ-triangle.
* `PaperLib.KnotTheory.IsDeltaExpansion.plAmbientIsotopic`,
  `PaperLib.KnotTheory.IsDeltaExpansion.slicePLAmbientIsotopic`.
* `PaperLib.KnotTheory.DeltaEquiv.exists_plAmbientIsotopy`,
  `PaperLib.KnotTheory.DeltaEquiv.exists_slicePLAmbientIsotopy`,
  `PaperLib.KnotTheory.LinkEquiv.exists_plAmbientIsotopy`: PL ambient isotopy realization of
  `DeltaEquiv` and `LinkEquiv`.

## References

* G. Burde and H. Zieschang, *Knots*, 2nd ed., De Gruyter Stud. Math. 5 (2003), Chapter 1.
* W. B. R. Lickorish, *An Introduction to Knot Theory*, GTM 175, Springer (1997), Chapter 1.
-/

public section

open Set Function Filter Topology Metric Module TauCeti KnotTheory
open scoped unitInterval

namespace PaperLib.KnotTheory

section BasisAndTriangle

variable {V P : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [MetricSpace P]
  [NormedAddTorsor V P]

private lemma linearIndependent_half_diff_midpoint {a b c : P}
    (h : AffineIndependent ℝ ![a, b, c]) :
    LinearIndependent ℝ ![((1 / 2 : ℝ) • (b -ᵥ a)), c -ᵥ midpoint ℝ a b] := by
  have hli := (affineIndependent_iff_linearIndependent_vsub ℝ ![a, b, c] 0).mp h
  rw [Fintype.linearIndependent_iff] at hli ⊢
  intro g hg i
  have hcm : c -ᵥ midpoint ℝ a b = (c -ᵥ a) - (1 / 2 : ℝ) • (b -ᵥ a) := by
    rw [← vsub_add_vsub_cancel c a (midpoint ℝ a b), left_vsub_midpoint, invOf_eq_inv,
      ← neg_vsub_eq_vsub_rev b a, smul_neg, one_div]; module
  have hlin : ((1 / 2 : ℝ) * (g 0 - g 1)) • (b -ᵥ a) + g 1 • (c -ᵥ a) = 0 := by
    calc ((1 / 2 : ℝ) * (g 0 - g 1)) • (b -ᵥ a) + g 1 • (c -ᵥ a)
        = g 0 • ((1 / 2 : ℝ) • (b -ᵥ a)) + g 1 • ((c -ᵥ a) - (1 / 2 : ℝ) • (b -ᵥ a)) := by
          module
      _ = 0 := by simpa [Fin.sum_univ_two, hcm] using hg
  let idx1 : {i : Fin 3 // i ≠ 0} := ⟨1, by decide⟩
  let idx2 : {i : Fin 3 // i ≠ 0} := ⟨2, by decide⟩
  let f : {i : Fin 3 // i ≠ 0} → ℝ := fun j ↦ if j = idx1 then (1 / 2 : ℝ) * (g 0 - g 1) else g 1
  have hf : ∑ j : {i : Fin 3 // i ≠ 0}, f j • (![a, b, c] j -ᵥ a) = 0 := by
    have huniv : (Finset.univ : Finset {i : Fin 3 // i ≠ 0}) = {idx1, idx2} := by
      ext ⟨j, hj⟩; fin_cases j <;> simp [idx1, idx2] at hj ⊢
    rw [huniv, Finset.sum_pair (by decide)]; simpa [f, idx1, idx2] using hlin
  have h1 : (1 / 2 : ℝ) * (g 0 - g 1) = 0 := by simpa [f, idx1] using hli f hf idx1
  have h2 : g 1 = 0 := by simpa [f, idx1, idx2] using hli f hf idx2
  have h0 : g 0 = 0 := by linarith
  fin_cases i
  · exact h0
  · exact h2

private lemma exists_basis_extend_two [FiniteDimensional ℝ V] {b₀ b₁ : V}
    (hli : LinearIndependent ℝ ![b₀, b₁]) :
    ∃ (r : ℕ) (e : Basis (Fin (2 + r)) ℝ V),
      e ⟨0, by omega⟩ = b₀ ∧ e ⟨1, by omega⟩ = b₁ := by
  let S : Submodule ℝ V := Submodule.span ℝ (Set.range ![b₀, b₁])
  let bS : Basis (Fin 2) ℝ S := Module.Basis.span hli
  rcases Submodule.exists_isCompl S with ⟨W, hW⟩
  let r : ℕ := Module.finrank ℝ W
  let bW : Basis (Fin r) ℝ W := Module.finBasis ℝ W
  let bSW : Basis (Fin 2 ⊕ Fin r) ℝ V := (bS.prod bW).map (Submodule.prodEquivOfIsCompl S W hW)
  refine ⟨r, bSW.reindex finSumFinEquiv, ?_, ?_⟩
  · have h0 : finSumFinEquiv (Sum.inl (0 : Fin 2)) = (⟨0, by omega⟩ : Fin (2 + r)) := by
      ext; simp
    rw [← h0, Basis.reindex_apply, finSumFinEquiv.symm_apply_apply]
    dsimp only [bSW, bS]
    rw [Module.Basis.map_apply, Module.Basis.prod_apply]
    simp only [Sum.elim_inl, Function.comp_apply, LinearMap.inl_apply,
      Submodule.coe_prodEquivOfIsCompl', ZeroMemClass.coe_zero, add_zero]
    exact congrArg Subtype.val (Module.Basis.span_apply hli 0)
  · have h1 : finSumFinEquiv (Sum.inl (1 : Fin 2)) = (⟨1, by omega⟩ : Fin (2 + r)) := by
      ext; simp
    rw [← h1, Basis.reindex_apply, finSumFinEquiv.symm_apply_apply]
    dsimp only [bSW, bS]
    rw [Module.Basis.map_apply, Module.Basis.prod_apply]
    simp only [Sum.elim_inl, Function.comp_apply, LinearMap.inl_apply,
      Submodule.coe_prodEquivOfIsCompl', ZeroMemClass.coe_zero, add_zero]
    exact congrArg Subtype.val (Module.Basis.span_apply hli 1)

private lemma basis_repr_split_two {d : ℕ} (hd : 2 ≤ d) (e : Basis (Fin d) ℝ V) (v : V) :
    v = e.repr v ⟨0, by omega⟩ • e ⟨0, by omega⟩ +
      e.repr v ⟨1, by omega⟩ • e ⟨1, by omega⟩ +
      ∑ k : Fin d, (if (2 : ℕ) ≤ (k : ℕ) then e.repr v k else 0) • e k := by
  conv_lhs => rw [← e.sum_repr v]
  have hsum := Finset.add_sum_erase (Finset.univ : Finset (Fin d))
    (fun k ↦ e.repr v k • e k) (Finset.mem_univ ⟨0, by omega⟩)
  have hmem1 : (⟨1, by omega⟩ : Fin d) ∈ Finset.univ.erase ⟨0, by omega⟩ :=
    Finset.mem_erase.mpr ⟨by simp [Fin.ext_iff], Finset.mem_univ _⟩
  have hsum2 := Finset.add_sum_erase (Finset.univ.erase ⟨0, by omega⟩)
    (fun k ↦ e.repr v k • e k) hmem1
  have htail : (∑ k : Fin d, (if (2 : ℕ) ≤ (k : ℕ) then e.repr v k else 0) • e k) =
      ∑ k ∈ (Finset.univ.erase ⟨0, by omega⟩).erase ⟨1, by omega⟩, e.repr v k • e k := by
    have h1 := Finset.add_sum_erase (Finset.univ : Finset (Fin d))
      (fun k : Fin d ↦ (if (2 : ℕ) ≤ (k : ℕ) then e.repr v k else 0) • e k)
      (Finset.mem_univ ⟨0, by omega⟩)
    have h2 := Finset.add_sum_erase (Finset.univ.erase ⟨0, by omega⟩)
      (fun k : Fin d ↦ (if (2 : ℕ) ≤ (k : ℕ) then e.repr v k else 0) • e k) hmem1
    simp only [show ¬ ((2 : ℕ) ≤ ((⟨0, by omega⟩ : Fin d) : ℕ)) by simp, ite_false, zero_smul,
      zero_add, show ¬ ((2 : ℕ) ≤ ((⟨1, by omega⟩ : Fin d) : ℕ)) by simp] at h1 h2
    rw [← h1, ← h2]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_erase, Finset.mem_erase] at hk
    have hk0 : (k : ℕ) ≠ 0 := fun h0 ↦ hk.2.1 (Fin.ext h0)
    have hk1 : (k : ℕ) ≠ 1 := fun h1' ↦ hk.1 (Fin.ext h1')
    simp [show (2 : ℕ) ≤ (k : ℕ) by omega]
  rw [← hsum, ← hsum2, htail, add_assoc]

private lemma vsub_midpoint_basis_iff_mem_triangle {a b c : P}
    (h : AffineIndependent ℝ ![a, b, c]) {d : ℕ} (hd : 2 ≤ d)
    (e : Basis (Fin d) ℝ V)
    (he0 : e ⟨0, by omega⟩ = (1 / 2 : ℝ) • (b -ᵥ a))
    (he1 : e ⟨1, by omega⟩ = c -ᵥ midpoint ℝ a b)
    (x : P) :
    x ∈ (⟨![a, b, c], h⟩ : Affine.Triangle ℝ P).closedInterior ↔
      |e.repr (x -ᵥ midpoint ℝ a b) ⟨0, by omega⟩| +
        e.repr (x -ᵥ midpoint ℝ a b) ⟨1, by omega⟩ ≤ 1 ∧
      0 ≤ e.repr (x -ᵥ midpoint ℝ a b) ⟨1, by omega⟩ ∧
      ∀ k : Fin d, 2 ≤ (k : ℕ) → e.repr (x -ᵥ midpoint ℝ a b) k = 0 := by
  let m₀ := midpoint ℝ a b
  let b₀ : V := (1 / 2 : ℝ) • (b -ᵥ a)
  let b₁ : V := c -ᵥ m₀
  have ha : a -ᵥ m₀ = -b₀ := by
    rw [left_vsub_midpoint, invOf_eq_inv, ← neg_vsub_eq_vsub_rev b a, smul_neg, ← one_div]
  have hb : b -ᵥ m₀ = b₀ := by rw [right_vsub_midpoint, invOf_eq_inv, ← one_div]
  have hc : c -ᵥ m₀ = b₁ := rfl
  constructor
  · rintro ⟨w, hw_sum, hw_mem, rfl⟩
    have hvsub : (Finset.univ.affineCombination ℝ ![a, b, c] w) -ᵥ m₀ =
        (w 1 - w 0) • e ⟨0, by omega⟩ + w 2 • e ⟨1, by omega⟩ := by
      rw [Finset.affineCombination_eq_weightedVSubOfPoint_vadd_of_sum_eq_one _ w ![a, b, c]
        hw_sum m₀, vadd_vsub, Finset.weightedVSubOfPoint_apply, Fin.sum_univ_three]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.tail_cons, Matrix.head_cons]
      rw [ha, hb, hc, he0, he1]; module
    rw [hvsub, map_add, map_smul, map_smul, Basis.repr_self, Basis.repr_self]
    have hw_sum' : w 0 + w 1 + w 2 = 1 := by simpa [Fin.sum_univ_three] using hw_sum
    have h01 : (⟨0, by omega⟩ : Fin d) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
    refine ⟨?_, ?_, fun k hk ↦ ?_⟩
    · simp only [Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Finsupp.single_eq_same, Finsupp.single_eq_of_ne h01, Finsupp.single_eq_of_ne h01.symm,
        mul_one, mul_zero, add_zero, zero_add]
      have habs : |w 1 - w 0| ≤ w 0 + w 1 :=
        abs_le.mpr ⟨by linarith [(hw_mem 0).1, (hw_mem 1).1],
          by linarith [(hw_mem 0).1, (hw_mem 1).1]⟩
      linarith
    · simp only [Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Finsupp.single_eq_same, Finsupp.single_eq_of_ne h01.symm, mul_one, mul_zero, zero_add]
      exact (hw_mem 2).1
    · have hk0 : (⟨0, by omega⟩ : Fin d) ≠ k := fun heq ↦
        absurd (congrArg Fin.val heq) (by change 0 ≠ (k : ℕ); omega)
      have hk1 : (⟨1, by omega⟩ : Fin d) ≠ k := fun heq ↦
        absurd (congrArg Fin.val heq) (by change 1 ≠ (k : ℕ); omega)
      simp [hk0, hk1]
  · rintro ⟨habs, hy1, htail⟩
    let y₀ := e.repr (x -ᵥ m₀) ⟨0, by omega⟩
    let y₁ := e.repr (x -ᵥ m₀) ⟨1, by omega⟩
    let w : Fin 3 → ℝ := ![(1 - y₁ - y₀) / 2, (1 - y₁ + y₀) / 2, y₁]
    have hy0_bounds := abs_le.mp (by linarith : |y₀| ≤ 1 - y₁)
    refine ⟨w, by rw [Fin.sum_univ_three]; dsimp [w]; ring, fun i ↦ ?_, ?_⟩
    · fin_cases i <;> exact ⟨by dsimp [w]; linarith, by dsimp [w]; linarith⟩
    · apply eq_of_vsub_eq_zero
      rw [← vsub_sub_vsub_cancel_right _ _ m₀,
        Finset.affineCombination_eq_weightedVSubOfPoint_vadd_of_sum_eq_one _ w ![a, b, c]
          (by rw [Fin.sum_univ_three]; dsimp [w]; ring) m₀,
        vadd_vsub, Finset.weightedVSubOfPoint_apply, Fin.sum_univ_three]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.tail_cons, Matrix.head_cons, w]
      rw [ha, hb, hc]; dsimp only [b₀, b₁]; rw [← he0, ← he1]
      have hrepr : x -ᵥ m₀ = y₀ • e ⟨0, by omega⟩ + y₁ • e ⟨1, by omega⟩ := by
        conv_lhs => rw [basis_repr_split_two hd e (x -ᵥ m₀)]
        have h0 : (∑ k : Fin d, (if (2 : ℕ) ≤ (k : ℕ) then e.repr (x -ᵥ m₀) k else 0) • e k) =
            0 := Finset.sum_eq_zero fun k _ ↦ by
          split_ifs with hk
          · rw [show e.repr (x -ᵥ m₀) k = 0 from htail k hk, zero_smul]
          · rw [zero_smul]
        rw [h0, add_zero]
      rw [hrepr]; module

private lemma exists_radius_subset_open_of_isCompact {K U : Set P}
    (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ r : ℝ, 0 < r ∧ ∀ x : P, (∃ z ∈ K, dist x z < r) → x ∈ U := by
  classical
  choose r hr_pos hr_sub using fun z (hz : z ∈ K) ↦ Metric.isOpen_iff.mp hU z (hKU hz)
  let Vcov : P → Set P := fun z ↦ if hz : z ∈ K then Metric.ball z (r z hz / 2) else Set.univ
  have hVcov : ∀ z ∈ K, Vcov z ∈ 𝓝 z := fun z hz ↦ by
    dsimp [Vcov]; simp only [hz, ↓reduceDIte]; exact Metric.ball_mem_nhds z (half_pos (hr_pos z hz))
  rcases hK.elim_nhds_subcover Vcov hVcov with ⟨t, htK, hsub⟩
  by_cases ht : t.Nonempty
  · refine ⟨t.inf' ht (fun z ↦ if hz : z ∈ K then r z hz / 2 else 1),
      (Finset.lt_inf'_iff _).mpr fun z hz ↦ by
        simp only [htK z hz, ↓reduceDIte]; exact half_pos (hr_pos z (htK z hz)),
      fun x ⟨z, hzK, hdist⟩ ↦ ?_⟩
    rcases mem_iUnion₂.mp (hsub hzK) with ⟨z', hz't, hz'_ball⟩
    have hz'K : z' ∈ K := htK z' hz't
    dsimp [Vcov] at hz'_ball; simp only [hz'K, ↓reduceDIte] at hz'_ball
    have hinf := Finset.inf'_le (fun w ↦ if hw : w ∈ K then r w hw / 2 else 1) hz't
    simp only [hz'K, ↓reduceDIte] at hinf
    exact hr_sub z' hz'K <| (dist_triangle x z z').trans_lt <|
      (add_lt_add hdist hz'_ball).trans_le (by linarith)
  · rw [Finset.not_nonempty_iff_eq_empty] at ht; subst ht
    exact ⟨1, zero_lt_one, fun x ⟨z, hzK, _⟩ ↦ absurd (by simpa using hsub hzK) False.elim⟩

private lemma exists_delta_octahedronGauge_ball_subset {a b c : P}
    (h : AffineIndependent ℝ ![a, b, c]) {d : ℕ} (hd : 2 ≤ d)
    (e : Basis (Fin d) ℝ V)
    (he0 : e ⟨0, by omega⟩ = (1 / 2 : ℝ) • (b -ᵥ a))
    (he1 : e ⟨1, by omega⟩ = c -ᵥ midpoint ℝ a b)
    {U : Set P} (hU : IsOpen U)
    (hTU : (⟨![a, b, c], h⟩ : Affine.Triangle ℝ P).closedInterior ⊆ U) :
    ∃ δ₁₀ δ₂₀ : ℝ, 0 < δ₁₀ ∧ 0 < δ₂₀ ∧
      ∀ δ₁ δ₂ : ℝ, 0 < δ₁ → δ₁ ≤ δ₁₀ → 0 < δ₂ → δ₂ ≤ δ₂₀ →
        ∀ x : P, octahedronGauge e hd δ₁ δ₂ (x -ᵥ midpoint ℝ a b) ≤ 1 → x ∈ U := by
  let m₀ := midpoint ℝ a b
  let T : Affine.Triangle ℝ P := ⟨![a, b, c], h⟩
  rcases exists_radius_subset_open_of_isCompact T.isCompact_closedInterior hU hTU with
    ⟨r, hr_pos, hr_sub⟩
  let C₁ : ℝ := ‖e ⟨0, by omega⟩‖ + ‖e ⟨1, by omega⟩‖ + 1
  let C₂ : ℝ := (∑ k : Fin d, ‖e k‖) + 1
  have hC₁ : 0 < C₁ := by positivity
  have hC₂ : 0 < C₂ := by positivity
  refine ⟨min 1 (r / (3 * C₁)), r / (3 * C₂), lt_min zero_lt_one (by positivity), by positivity,
    fun δ₁ δ₂ hδ₁ hδ₁_le hδ₂ hδ₂_le x hx ↦ ?_⟩
  have hδ₁_one : δ₁ ≤ 1 := hδ₁_le.trans (min_le_left _ _)
  let y := e.repr (x -ᵥ m₀)
  let y₀ := y ⟨0, by omega⟩
  let y₁ := y ⟨1, by omega⟩
  have hsum_tail_nn : 0 ≤ δ₂⁻¹ * ∑ k : Fin d, if (2 : ℕ) ≤ (k : ℕ) then |y k| else 0 :=
    mul_nonneg (inv_nonneg.mpr hδ₂.le) (Finset.sum_nonneg fun k _ ↦ by split_ifs <;> positivity)
  have hmax_nn : 0 ≤ max (y₁ / (1 + δ₁)) (-y₁ / δ₁) := by
    by_cases hy : 0 ≤ y₁
    · exact le_max_of_le_left (div_nonneg hy (by positivity))
    · exact le_max_of_le_right (div_nonneg (neg_nonneg.mpr (le_of_not_ge hy)) hδ₁.le)
  have htail_le : ∑ k : Fin d, (if (2 : ℕ) ≤ (k : ℕ) then |y k| else 0) ≤ δ₂ := by
    have h1 : δ₂⁻¹ * ∑ k : Fin d, (if (2 : ℕ) ≤ (k : ℕ) then |y k| else 0) ≤ 1 := by
      rw [octahedronGauge_def] at hx; linarith [abs_nonneg y₀]
    rwa [inv_mul_eq_div, div_le_one hδ₂] at h1
  have h0max_le : |y₀| + max (y₁ / (1 + δ₁)) (-y₁ / δ₁) ≤ 1 := by
    rw [octahedronGauge_def] at hx; linarith
  have htail_norm :
      ‖∑ k : Fin d, (if (2 : ℕ) ≤ (k : ℕ) then y k else 0) • e k‖ ≤ δ₂ * ∑ k : Fin d, ‖e k‖ := by
    calc ‖∑ k : Fin d, (if (2 : ℕ) ≤ (k : ℕ) then y k else 0) • e k‖
        ≤ ∑ k : Fin d, ‖(if (2 : ℕ) ≤ (k : ℕ) then y k else 0) • e k‖ := norm_sum_le _ _
      _ = ∑ k : Fin d, (if (2 : ℕ) ≤ (k : ℕ) then |y k| else 0) * ‖e k‖ :=
          Finset.sum_congr rfl fun k _ ↦ by rw [norm_smul, Real.norm_eq_abs]; split_ifs <;> simp
      _ ≤ ∑ k : Fin d, δ₂ * ‖e k‖ :=
          Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_right
            ((Finset.single_le_sum (fun j _ ↦ by split_ifs <;> positivity)
              (Finset.mem_univ k)).trans htail_le) (norm_nonneg _)
      _ = δ₂ * ∑ k : Fin d, ‖e k‖ := by rw [← Finset.mul_sum]
  have hx_decomp : x -ᵥ m₀ = y₀ • e ⟨0, by omega⟩ + y₁ • e ⟨1, by omega⟩ +
      ∑ k : Fin d, (if (2 : ℕ) ≤ (k : ℕ) then y k else 0) • e k :=
    basis_repr_split_two hd e (x -ᵥ m₀)
  let y₀' : ℝ := if 0 ≤ y₁ then y₀ / (1 + δ₁) else y₀
  let y₁' : ℝ := if 0 ≤ y₁ then y₁ / (1 + δ₁) else 0
  let z : P := (y₀' • e ⟨0, by omega⟩ + y₁' • e ⟨1, by omega⟩) +ᵥ m₀
  have hz_coords : e.repr (z -ᵥ m₀) ⟨0, by omega⟩ = y₀' ∧
      e.repr (z -ᵥ m₀) ⟨1, by omega⟩ = y₁' ∧
      ∀ k : Fin d, 2 ≤ (k : ℕ) → e.repr (z -ᵥ m₀) k = 0 := by
    rw [vadd_vsub, map_add, map_smul, map_smul, Basis.repr_self, Basis.repr_self]
    refine ⟨?_, ?_, fun k hk ↦ ?_⟩
    · simp
    · simp
    · have hk0 : (⟨0, by omega⟩ : Fin d) ≠ k := fun heq ↦ by
        have hval : (0 : ℕ) = (k : ℕ) := congrArg Fin.val heq; omega
      have hk1 : (⟨1, by omega⟩ : Fin d) ≠ k := fun heq ↦ by
        have hval : (1 : ℕ) = (k : ℕ) := congrArg Fin.val heq; omega
      simp [hk0, hk1]
  have hz_mem : z ∈ T.closedInterior := by
    rw [vsub_midpoint_basis_iff_mem_triangle h hd e he0 he1, hz_coords.1, hz_coords.2.1]
    refine ⟨?_, ?_, hz_coords.2.2⟩
    · by_cases hy : 0 ≤ y₁
      · dsimp [y₀', y₁']
        simp only [hy, ↓reduceIte, abs_div, abs_of_pos (by positivity : 0 < 1 + δ₁)]
        rw [← add_div, div_le_one (by positivity)]
        have hpos : |y₀| + y₁ / (1 + δ₁) ≤ 1 := by
          linarith [h0max_le, le_max_left (y₁ / (1 + δ₁)) (-y₁ / δ₁)]
        have hmul : (|y₀| + y₁ / (1 + δ₁)) * (1 + δ₁) ≤ 1 * (1 + δ₁) :=
          mul_le_mul_of_nonneg_right hpos (by positivity)
        have heq : (|y₀| + y₁ / (1 + δ₁)) * (1 + δ₁) = |y₀| * (1 + δ₁) + y₁ := by
          field_simp
        have hle0 : |y₀| ≤ |y₀| * (1 + δ₁) := by nlinarith [abs_nonneg y₀]
        linarith
      · dsimp [y₀', y₁']
        simp only [hy, ↓reduceIte, add_zero]
        exact h0max_le.trans' (by linarith [hmax_nn])
    · by_cases hy : 0 ≤ y₁
      · dsimp [y₁']; simp only [hy, ↓reduceIte]; exact div_nonneg hy (by positivity)
      · dsimp [y₁']; simp only [hy, ↓reduceIte, le_rfl]
  have hdist_xz : dist x z < r := by
    rw [dist_eq_norm_vsub V x z, ← vsub_sub_vsub_cancel_right x z m₀, vadd_vsub, hx_decomp]
    have hdiff_y₀ : |y₀ - y₀'| ≤ δ₁ := by
      by_cases hy : 0 ≤ y₁
      · dsimp [y₀']; simp only [hy, ↓reduceIte]
        have heq : y₀ - y₀ / (1 + δ₁) = (δ₁ / (1 + δ₁)) * y₀ := by field_simp; ring
        rw [heq, abs_mul, abs_of_pos (div_pos hδ₁ (by positivity))]
        have hy₀_le : |y₀| ≤ 1 := by linarith [hmax_nn]
        have hdiv : δ₁ / (1 + δ₁) ≤ δ₁ := div_le_self hδ₁.le (by linarith)
        have hdiv_nn : 0 ≤ δ₁ / (1 + δ₁) := by positivity
        nlinarith
      · dsimp [y₀']; simp only [hy, ↓reduceIte, sub_self, abs_zero]; exact hδ₁.le
    have hdiff_y₁ : |y₁ - y₁'| ≤ δ₁ := by
      by_cases hy : 0 ≤ y₁
      · dsimp [y₁']; simp only [hy, ↓reduceIte]
        have heq : y₁ - y₁ / (1 + δ₁) = (δ₁ / (1 + δ₁)) * y₁ := by field_simp; ring
        rw [heq, abs_mul, abs_of_pos (div_pos hδ₁ (by positivity)), abs_of_nonneg hy]
        have hy₁_le : y₁ ≤ 1 + δ₁ := by
          have : y₁ / (1 + δ₁) ≤ 1 := by
            linarith [h0max_le, abs_nonneg y₀, le_max_left (y₁ / (1 + δ₁)) (-y₁ / δ₁)]
          rwa [div_le_one (by positivity)] at this
        calc (δ₁ / (1 + δ₁)) * y₁ ≤ (δ₁ / (1 + δ₁)) * (1 + δ₁) := by gcongr
          _ = δ₁ := by field_simp
      · dsimp [y₁']; simp only [hy, ↓reduceIte, sub_zero]
        have h1 : -y₁ / δ₁ ≤ 1 := by
          linarith [h0max_le, abs_nonneg y₀, le_max_right (y₁ / (1 + δ₁)) (-y₁ / δ₁)]
        rw [div_le_one hδ₁] at h1
        rw [abs_of_neg (lt_of_not_ge hy)]
        exact h1
    have heq_sub :
        (y₀ • e ⟨0, by omega⟩ + y₁ • e ⟨1, by omega⟩ +
          ∑ k : Fin d, (if (2 : ℕ) ≤ (k : ℕ) then y k else 0) • e k) -
        (y₀' • e ⟨0, by omega⟩ + y₁' • e ⟨1, by omega⟩) =
        (y₀ - y₀') • e ⟨0, by omega⟩ + (y₁ - y₁') • e ⟨1, by omega⟩ +
          ∑ k : Fin d, (if (2 : ℕ) ≤ (k : ℕ) then y k else 0) • e k := by
      module
    rw [heq_sub]
    have htri :
        ‖(y₀ - y₀') • e ⟨0, by omega⟩ + (y₁ - y₁') • e ⟨1, by omega⟩ +
          ∑ k : Fin d, (if (2 : ℕ) ≤ (k : ℕ) then y k else 0) • e k‖ ≤
        δ₁ * C₁ + δ₂ * C₂ := by
      calc ‖(y₀ - y₀') • e ⟨0, by omega⟩ + (y₁ - y₁') • e ⟨1, by omega⟩ +
              ∑ k : Fin d, (if (2 : ℕ) ≤ (k : ℕ) then y k else 0) • e k‖
          ≤ ‖(y₀ - y₀') • e ⟨0, by omega⟩ + (y₁ - y₁') • e ⟨1, by omega⟩‖ +
              ‖∑ k : Fin d, (if (2 : ℕ) ≤ (k : ℕ) then y k else 0) • e k‖ :=
            norm_add_le _ _
        _ ≤ (‖(y₀ - y₀') • e ⟨0, by omega⟩‖ + ‖(y₁ - y₁') • e ⟨1, by omega⟩‖) +
              δ₂ * ∑ k : Fin d, ‖e k‖ :=
            add_le_add (norm_add_le _ _) htail_norm
        _ = |y₀ - y₀'| * ‖e ⟨0, by omega⟩‖ + |y₁ - y₁'| * ‖e ⟨1, by omega⟩‖ +
              δ₂ * ∑ k : Fin d, ‖e k‖ := by
            rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
        _ ≤ δ₁ * ‖e ⟨0, by omega⟩‖ + δ₁ * ‖e ⟨1, by omega⟩‖ + δ₂ * ∑ k : Fin d, ‖e k‖ := by
            gcongr
        _ ≤ δ₁ * C₁ + δ₂ * C₂ := by
            dsimp [C₁, C₂]
            nlinarith [hδ₁.le, hδ₂.le]
    have h1 : δ₁ * C₁ ≤ r / 3 := by
      have : δ₁ ≤ r / (3 * C₁) := hδ₁_le.trans (min_le_right _ _)
      calc δ₁ * C₁ ≤ (r / (3 * C₁)) * C₁ := by gcongr
        _ = r / 3 := by field_simp
    have h2 : δ₂ * C₂ ≤ r / 3 := by
      calc δ₂ * C₂ ≤ (r / (3 * C₂)) * C₂ := by gcongr
        _ = r / 3 := by field_simp
    linarith
  exact hr_sub x ⟨z, hz_mem, hdist_xz⟩

private lemma exists_delta_one_le_on_affineSegment_of_endpoint
    {a b c p₀ q : P} (h : AffineIndependent ℝ ![a, b, c]) {d : ℕ} (hd : 2 ≤ d)
    (e : Basis (Fin d) ℝ V)
    (he0 : e ⟨0, by omega⟩ = (1 / 2 : ℝ) • (b -ᵥ a))
    (he1 : e ⟨1, by omega⟩ = c -ᵥ midpoint ℝ a b)
    (s₀ : ℝ) (hs₀ : s₀ = -1 ∨ s₀ = 1)
    (hp₀ : p₀ -ᵥ midpoint ℝ a b = s₀ • e ⟨0, by omega⟩)
    (hdisj : ∀ s ∈ Ioc (0 : ℝ) 1,
      AffineMap.lineMap p₀ q s ∉ (⟨![a, b, c], h⟩ : Affine.Triangle ℝ P).closedInterior) :
    ∃ δ₁₀ δ₂₀ : ℝ, 0 < δ₁₀ ∧ 0 < δ₂₀ ∧
      ∀ δ₁ δ₂ : ℝ, 0 < δ₁ → δ₁ ≤ δ₁₀ → 0 < δ₂ → δ₂ ≤ δ₂₀ →
        ∀ x ∈ affineSegment ℝ p₀ q, 1 ≤ octahedronGauge e hd δ₁ δ₂ (x -ᵥ midpoint ℝ a b) := by
  let m₀ := midpoint ℝ a b
  let T : Affine.Triangle ℝ P := ⟨![a, b, c], h⟩
  let u : V := q -ᵥ p₀
  let uy := e.repr u
  let u₀ := uy ⟨0, by omega⟩
  let u₁ := uy ⟨1, by omega⟩
  let S_tail : ℝ := ∑ k : Fin d, if (2 : ℕ) ≤ (k : ℕ) then |uy k| else 0
  have hS_tail_nn : 0 ≤ S_tail := Finset.sum_nonneg fun k _ ↦ by split_ifs <;> positivity
  have hnot_cone : ¬ (S_tail = 0 ∧ 0 ≤ u₁ ∧ u₁ ≤ -s₀ * u₀) := by
    rintro ⟨hSt0, hu₁_nn, hu₁_le⟩
    let M : ℝ := |u₀| + |u₁| + 1
    have hM : 0 < M := by positivity
    let ε : ℝ := min 1 (1 / M)
    have hε_mem : ε ∈ Ioc (0 : ℝ) 1 := ⟨lt_min zero_lt_one (by positivity), min_le_left _ _⟩
    have hε_le : ε * |u₀| ≤ 1 := by
      have : ε ≤ 1 / M := min_le_right _ _
      calc ε * |u₀| ≤ (1 / M) * |u₀| := by gcongr
        _ ≤ (1 / M) * M := by gcongr; dsimp [M]; linarith [abs_nonneg u₁]
        _ = 1 := by field_simp
    have hlin_mem : AffineMap.lineMap p₀ q ε ∈ T.closedInterior := by
      rw [vsub_midpoint_basis_iff_mem_triangle h hd e he0 he1]
      have hv : AffineMap.lineMap p₀ q ε -ᵥ m₀ = (p₀ -ᵥ m₀) + ε • u := by
        rw [← vsub_add_vsub_cancel (AffineMap.lineMap p₀ q ε) p₀ m₀,
          AffineMap.lineMap_vsub_left, add_comm]
      rw [hv, hp₀, map_add, map_smul, map_smul, Basis.repr_self]
      have h01 : (⟨0, by omega⟩ : Fin d) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
      have hs₀_abs : |s₀ + ε * u₀| = 1 - ε * (-s₀ * u₀) := by
        rcases hs₀ with rfl | rfl
        · have heq : -1 + ε * u₀ = -(1 - ε * (-(-1) * u₀)) := by ring
          rw [heq, abs_neg, abs_of_nonneg]
          have h1 : ε * u₀ ≤ ε * |u₀| := mul_le_mul_of_nonneg_left (le_abs_self u₀) hε_mem.1.le
          linarith
        · have heq : 1 + ε * u₀ = 1 - ε * (-1 * u₀) := by ring
          rw [heq, abs_of_nonneg]
          have h1 : ε * (-u₀) ≤ ε * |u₀| := mul_le_mul_of_nonneg_left (neg_le_abs u₀) hε_mem.1.le
          linarith
      refine ⟨?_, ?_, fun k hk ↦ ?_⟩
      · simp only [Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          Finsupp.single_eq_same, Finsupp.single_eq_of_ne h01.symm, mul_one, mul_zero, zero_add]
        rw [hs₀_abs]
        have : ε * u₁ ≤ ε * (-s₀ * u₀) := mul_le_mul_of_nonneg_left hu₁_le hε_mem.1.le
        linarith
      · simp only [Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          Finsupp.single_apply, Fin.mk.injEq, zero_ne_one, ↓reduceIte, mul_zero, zero_add]
        exact mul_nonneg hε_mem.1.le hu₁_nn
      · have hk0 : (⟨0, by omega⟩ : Fin d) ≠ k := fun heq ↦ by
          have hval : (0 : ℕ) = (k : ℕ) := congrArg Fin.val heq; omega
        simp only [Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          Finsupp.single_eq_of_ne hk0.symm, mul_zero, zero_add]
        have hterm : |uy k| = 0 := by
          have hle := Finset.single_le_sum
            (f := fun j : Fin d ↦ if (2 : ℕ) ≤ (j : ℕ) then |uy j| else 0)
            (fun j _ ↦ by split_ifs <;> positivity) (Finset.mem_univ k)
          have h0 : (if (2 : ℕ) ≤ (k : ℕ) then |uy k| else 0) ≤ 0 := hle.trans_eq hSt0
          simp only [hk, ite_true] at h0
          exact le_antisymm h0 (abs_nonneg _)
        rw [abs_eq_zero.mp hterm, mul_zero]
    exact hdisj ε hε_mem hlin_mem
  have hgoal : ∃ δ₁₀ δ₂₀ : ℝ, 0 < δ₁₀ ∧ 0 < δ₂₀ ∧
      ∀ δ₁ δ₂ : ℝ, 0 < δ₁ → δ₁ ≤ δ₁₀ → 0 < δ₂ → δ₂ ≤ δ₂₀ →
        -s₀ * u₀ ≤ max (u₁ / (1 + δ₁)) (-u₁ / δ₁) + δ₂⁻¹ * S_tail := by
    by_cases hS : 0 < S_tail
    · refine ⟨1, S_tail / (|u₀| + 1), zero_lt_one, by positivity,
        fun δ₁ δ₂ hδ₁ _ hδ₂ hδ₂_le ↦ ?_⟩
      have hmax_nn : 0 ≤ max (u₁ / (1 + δ₁)) (-u₁ / δ₁) := by
        by_cases hu : 0 ≤ u₁
        · exact le_max_of_le_left (div_nonneg hu (by positivity))
        · exact le_max_of_le_right (div_nonneg (neg_nonneg.mpr (le_of_not_ge hu)) hδ₁.le)
      have hdiv : |u₀| + 1 ≤ δ₂⁻¹ * S_tail := by
        rw [inv_mul_eq_div, le_div_iff₀ hδ₂]
        have : δ₂ * (|u₀| + 1) ≤ (S_tail / (|u₀| + 1)) * (|u₀| + 1) := by gcongr
        have heq : (S_tail / (|u₀| + 1)) * (|u₀| + 1) = S_tail := by field_simp
        linarith
      have hsu : -s₀ * u₀ ≤ |u₀| := by
        rcases hs₀ with rfl | rfl
        · simpa using le_abs_self u₀
        · simpa using neg_le_abs u₀
      linarith
    · have hS0 : S_tail = 0 := le_antisymm (le_of_not_gt hS) hS_tail_nn
      by_cases hu₁ : u₁ < 0
      · have hneg_u₁ : 0 < -u₁ := neg_pos.mpr hu₁
        refine ⟨(-u₁) / (|u₀| + 1), 1, by positivity, zero_lt_one,
          fun δ₁ δ₂ hδ₁ hδ₁_le hδ₂ _ ↦ ?_⟩
        have hdiv : |u₀| + 1 ≤ -u₁ / δ₁ := by
          rw [le_div_iff₀ hδ₁]
          have : δ₁ * (|u₀| + 1) ≤ ((-u₁) / (|u₀| + 1)) * (|u₀| + 1) := by gcongr
          have heq : ((-u₁) / (|u₀| + 1)) * (|u₀| + 1) = -u₁ := by field_simp
          linarith
        have hsu : -s₀ * u₀ ≤ |u₀| := by
          rcases hs₀ with rfl | rfl <;> simp [le_abs_self, neg_le_abs]
        have htail_nn : 0 ≤ δ₂⁻¹ * S_tail := mul_nonneg (inv_nonneg.mpr hδ₂.le) hS_tail_nn
        linarith [le_max_right (u₁ / (1 + δ₁)) (-u₁ / δ₁)]
      · have hu₁_nn : 0 ≤ u₁ := le_of_not_gt hu₁
        have hu₁_gt : -s₀ * u₀ < u₁ := by
          by_contra hle
          exact hnot_cone ⟨hS0, hu₁_nn, not_lt.mp hle⟩
        by_cases hneg : -s₀ * u₀ ≤ 0
        · refine ⟨1, 1, zero_lt_one, zero_lt_one, fun δ₁ δ₂ hδ₁ _ hδ₂ _ ↦ ?_⟩
          have h1 : 0 ≤ u₁ / (1 + δ₁) := div_nonneg hu₁_nn (by positivity)
          have h2 : 0 ≤ δ₂⁻¹ * S_tail := mul_nonneg (inv_nonneg.mpr hδ₂.le) hS_tail_nn
          linarith [le_max_left (u₁ / (1 + δ₁)) (-u₁ / δ₁)]
        · have hpos : 0 < -s₀ * u₀ := lt_of_not_ge hneg
          refine ⟨(u₁ - (-s₀ * u₀)) / (-s₀ * u₀), 1, by positivity, zero_lt_one,
            fun δ₁ δ₂ hδ₁ hδ₁_le hδ₂ _ ↦ ?_⟩
          have hdiv : -s₀ * u₀ ≤ u₁ / (1 + δ₁) := by
            rw [le_div_iff₀ (by positivity)]
            have : (-s₀ * u₀) * δ₁ ≤ (-s₀ * u₀) * ((u₁ - (-s₀ * u₀)) / (-s₀ * u₀)) := by gcongr
            have hs0_ne : s₀ ≠ 0 := by rcases hs₀ with rfl | rfl <;> norm_num
            have hu0_ne : u₀ ≠ 0 := fun h0 ↦ by apply hpos.ne'; simp [h0]
            have heq : (-s₀ * u₀) * ((u₁ - (-s₀ * u₀)) / (-s₀ * u₀)) = u₁ - (-s₀ * u₀) := by
              field_simp [hs0_ne, hu0_ne]
            linarith
          have h2 : 0 ≤ δ₂⁻¹ * S_tail := mul_nonneg (inv_nonneg.mpr hδ₂.le) hS_tail_nn
          linarith [le_max_left (u₁ / (1 + δ₁)) (-u₁ / δ₁)]
  rcases hgoal with ⟨δ₁₀, δ₂₀, hδ₁₀, hδ₂₀, hbound⟩
  refine ⟨δ₁₀, δ₂₀, hδ₁₀, hδ₂₀, fun δ₁ δ₂ hδ₁ hδ₁_le hδ₂ hδ₂_le x hx ↦ ?_⟩
  rcases hx with ⟨s, hs, rfl⟩
  have hlin_v : AffineMap.lineMap p₀ q s -ᵥ m₀ = s₀ • e ⟨0, by omega⟩ + s • u := by
    rw [← vsub_add_vsub_cancel (AffineMap.lineMap p₀ q s) p₀ m₀,
      AffineMap.lineMap_vsub_left, add_comm, hp₀]
  have hcoord0 : e.repr (AffineMap.lineMap p₀ q s -ᵥ m₀) ⟨0, by omega⟩ = s₀ + s * u₀ := by
    rw [hlin_v, map_add, map_smul, map_smul, Basis.repr_self]
    simp [u₀, uy]
  have hcoord1 : e.repr (AffineMap.lineMap p₀ q s -ᵥ m₀) ⟨1, by omega⟩ = s * u₁ := by
    rw [hlin_v, map_add, map_smul, map_smul, Basis.repr_self]
    simp [u₁, uy]
  have hcoordk : ∀ k : Fin d, 2 ≤ (k : ℕ) →
      e.repr (AffineMap.lineMap p₀ q s -ᵥ m₀) k = s * uy k := fun k hk ↦ by
    have hk0 : (⟨0, by omega⟩ : Fin d) ≠ k := fun heq ↦ by
      have hval : (0 : ℕ) = (k : ℕ) := congrArg Fin.val heq; omega
    rw [hlin_v, map_add, map_smul, map_smul, Basis.repr_self]
    simp [hk0, uy]
  have hs0 : 0 ≤ s := hs.1
  have habs0 : 1 + s * (s₀ * u₀) ≤ |s₀ + s * u₀| := by
    rcases hs₀ with rfl | rfl
    · have : 1 + s * (-1 * u₀) = -(-1 + s * u₀) := by ring
      rw [this]; exact neg_le_abs _
    · have : 1 + s * (1 * u₀) = 1 + s * u₀ := by ring
      rw [this]; exact le_abs_self _
  have hmax_eq : max (s * u₁ / (1 + δ₁)) (-(s * u₁) / δ₁) =
      s * max (u₁ / (1 + δ₁)) (-u₁ / δ₁) := by
    rw [mul_max_of_nonneg _ _ hs0, mul_div_assoc, neg_mul_eq_mul_neg, mul_div_assoc]
  have hsum_eq :
      (∑ k : Fin d, if (2 : ℕ) ≤ (k : ℕ) then |e.repr (AffineMap.lineMap p₀ q s -ᵥ m₀) k| else 0) =
      s * S_tail := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    split_ifs with hk
    · rw [hcoordk k hk, abs_mul, abs_of_nonneg hs0]
    · simp
  rw [octahedronGauge_def]
  rw [hcoord0, hcoord1, hmax_eq, hsum_eq]
  have hc := hbound δ₁ δ₂ hδ₁ hδ₁_le hδ₂ hδ₂_le
  have hc' : 0 ≤ s * (s₀ * u₀ + max (u₁ / (1 + δ₁)) (-u₁ / δ₁) + δ₂⁻¹ * S_tail) :=
    mul_nonneg hs0 (by linarith)
  linarith

end BasisAndTriangle

section Reparametrization

variable {V P : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [MetricSpace P]
  [NormedAddTorsor V P]

private noncomputable def deltaShift (idx : ℝ) (t : ℝ) : ℝ :=
  t + max 0 (min 1 (t - idx))

private lemma deltaShift_strictMono (idx : ℝ) : StrictMono (deltaShift idx) := by
  intro a b hab
  dsimp [deltaShift]
  have h1 : min 1 (a - idx) ≤ min 1 (b - idx) := min_le_min le_rfl (sub_le_sub_right hab.le idx)
  have h2 : max 0 (min 1 (a - idx)) ≤ max 0 (min 1 (b - idx)) := max_le_max le_rfl h1
  linarith

private lemma continuous_deltaShift (idx : ℝ) : Continuous (deltaShift idx) :=
  continuous_id.add
    (continuous_const.max (continuous_const.min (continuous_id.sub continuous_const)))

private noncomputable def deltaReparam (n idx : ℕ) (t : ℝ) : ℝ :=
  let k : ℤ := ⌊t / (n : ℝ)⌋
  ((n + 1 : ℝ) * (k : ℝ)) + deltaShift (idx : ℝ) (t - (n : ℝ) * (k : ℝ))

private lemma deltaReparam_add_nat (n idx : ℕ) (hn : 0 < n) (t : ℝ) :
    deltaReparam n idx (t + (n : ℝ)) = deltaReparam n idx t + ((n + 1 : ℕ) : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hdiv : (t + (n : ℝ)) / (n : ℝ) = t / (n : ℝ) + 1 := by
    rw [add_div, div_self hn_pos.ne']
  dsimp [deltaReparam]
  rw [hdiv, Int.floor_add_one]
  push_cast
  have heq : t + (n : ℝ) - (n : ℝ) * ((⌊t / (n : ℝ)⌋ : ℝ) + 1) =
      t - (n : ℝ) * (⌊t / (n : ℝ)⌋ : ℝ) := by ring
  rw [heq]
  ring

private lemma deltaReparam_eq_on_Icc (n idx : ℕ) (hn : 0 < n) (hidx : idx < n) (k : ℤ)
    {t : ℝ} (ht : t ∈ Icc ((k : ℝ) * (n : ℝ)) (((k : ℝ) + 1) * (n : ℝ))) :
    deltaReparam n idx t =
      ((n + 1 : ℝ) * (k : ℝ)) + deltaShift (idx : ℝ) (t - (n : ℝ) * (k : ℝ)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  rcases eq_or_lt_of_le ht.2 with rfl | hlt
  · have hdiv : ((k : ℝ) + 1) * (n : ℝ) / (n : ℝ) = ((k + 1 : ℤ) : ℝ) := by
      push_cast; field_simp
    dsimp [deltaReparam]
    rw [hdiv, Int.floor_intCast]
    push_cast
    have h0 : deltaShift (idx : ℝ) 0 = 0 := by
      dsimp [deltaShift]
      have : min 1 (0 - (idx : ℝ)) ≤ 0 :=
        (min_le_right _ _).trans (sub_nonpos.mpr (Nat.cast_nonneg idx))
      rw [max_eq_left this, add_zero]
    have hn_val :
        deltaShift (idx : ℝ) ((k + 1 : ℝ) * (n : ℝ) - (n : ℝ) * (k : ℝ)) = (n : ℝ) + 1 := by
      have heq : (k + 1 : ℝ) * (n : ℝ) - (n : ℝ) * (k : ℝ) = (n : ℝ) := by ring
      rw [heq]
      dsimp [deltaShift]
      have hidx1 : (idx : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hidx
      rw [min_eq_left (by linarith), max_eq_right zero_le_one]
    have hsub : ((k : ℝ) + 1) * (n : ℝ) - (n : ℝ) * ((k : ℝ) + 1) = 0 := by ring
    rw [hsub, h0, hn_val]
    ring
  · have hge : (k : ℝ) ≤ t / (n : ℝ) := (le_div_iff₀ hn_pos).mpr ht.1
    have hlt' : t / (n : ℝ) < (k : ℝ) + 1 := (div_lt_iff₀ hn_pos).mpr hlt
    have hfl : ⌊t / (n : ℝ)⌋ = k := Int.floor_eq_iff.mpr ⟨hge, hlt'⟩
    dsimp [deltaReparam]
    rw [hfl]

private lemma continuous_deltaReparam (n idx : ℕ) (hn : 0 < n) (hidx : idx < n) :
    Continuous (deltaReparam n idx) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  rw [continuous_iff_continuousAt]
  intro t₀
  let k : ℤ := ⌊t₀ / (n : ℝ)⌋
  have hlo : (k : ℝ) * (n : ℝ) ≤ t₀ := (le_div_iff₀ hn_pos).mp (Int.floor_le (t₀ / (n : ℝ)))
  have hhi : t₀ < ((k : ℝ) + 1) * (n : ℝ) :=
    (div_lt_iff₀ hn_pos).mp (Int.lt_floor_add_one (t₀ / (n : ℝ)))
  rcases eq_or_lt_of_le hlo with h_eq | hgt
  · let f_left : ℝ → ℝ := fun t ↦
      ((n + 1 : ℝ) * ((k - 1 : ℤ) : ℝ)) + deltaShift (idx : ℝ) (t - (n : ℝ) * ((k - 1 : ℤ) : ℝ))
    let f_right : ℝ → ℝ := fun t ↦
      ((n + 1 : ℝ) * (k : ℝ)) + deltaShift (idx : ℝ) (t - (n : ℝ) * (k : ℝ))
    have hcl : ContinuousAt f_left t₀ :=
      (continuous_const.add ((continuous_deltaShift _).comp
        (continuous_id.sub continuous_const))).continuousAt
    have hcr : ContinuousAt f_right t₀ :=
      (continuous_const.add ((continuous_deltaShift _).comp
        (continuous_id.sub continuous_const))).continuousAt
    have heq_l : deltaReparam n idx =ᶠ[𝓝[≤] t₀] f_left := by
      have h_lo_lt : (((k - 1 : ℤ) : ℝ) * (n : ℝ)) < t₀ := by
        rw [← h_eq]; push_cast; nlinarith
      have hmem : Ioo (((k - 1 : ℤ) : ℝ) * (n : ℝ)) (t₀ + 1) ∩ Iic t₀ ∈ 𝓝[≤] t₀ :=
        inter_mem (mem_nhdsWithin_of_mem_nhds (isOpen_Ioo.mem_nhds ⟨h_lo_lt, by linarith⟩))
          self_mem_nhdsWithin
      filter_upwards [hmem] with t ht
      have hk1 : (((k - 1 : ℤ) : ℝ) + 1) * (n : ℝ) = (k : ℝ) * (n : ℝ) := by push_cast; ring
      have ht' : t ∈ Icc (((k - 1 : ℤ) : ℝ) * (n : ℝ)) ((((k - 1 : ℤ) : ℝ) + 1) * (n : ℝ)) :=
        ⟨ht.1.1.le, by rw [hk1, h_eq]; exact ht.2⟩
      exact deltaReparam_eq_on_Icc n idx hn hidx (k - 1) ht'
    have heq_r : deltaReparam n idx =ᶠ[𝓝[≥] t₀] f_right := by
      have h_lt_hi : t₀ < ((k : ℝ) + 1) * (n : ℝ) := by rw [← h_eq]; linarith
      have hmem : Ioo (t₀ - 1) (((k : ℝ) + 1) * (n : ℝ)) ∩ Ici t₀ ∈ 𝓝[≥] t₀ :=
        inter_mem (mem_nhdsWithin_of_mem_nhds (isOpen_Ioo.mem_nhds ⟨by linarith, h_lt_hi⟩))
          self_mem_nhdsWithin
      filter_upwards [hmem] with t ht
      have ht_lo : t₀ ≤ t := Set.mem_Ici.mp ht.2
      exact deltaReparam_eq_on_Icc n idx hn hidx k ⟨by linarith [ht_lo, h_eq], ht.1.2.le⟩
    have hval_l : f_left t₀ = deltaReparam n idx t₀ := by
      have ht' : t₀ ∈ Icc (((k - 1 : ℤ) : ℝ) * (n : ℝ)) ((((k - 1 : ℤ) : ℝ) + 1) * (n : ℝ)) := by
        rw [← h_eq]; push_cast; constructor <;> linarith
      exact (deltaReparam_eq_on_Icc n idx hn hidx (k - 1) ht').symm
    have hval_r : f_right t₀ = deltaReparam n idx t₀ := by
      have ht' : t₀ ∈ Icc ((k : ℝ) * (n : ℝ)) (((k : ℝ) + 1) * (n : ℝ)) := by
        rw [← h_eq]; exact ⟨le_rfl, by linarith⟩
      exact (deltaReparam_eq_on_Icc n idx hn hidx k ht').symm
    have hctl : ContinuousWithinAt (deltaReparam n idx) (Iic t₀) t₀ :=
      hcl.continuousWithinAt.congr_of_eventuallyEq heq_l hval_l.symm
    have hctr : ContinuousWithinAt (deltaReparam n idx) (Ici t₀) t₀ :=
      hcr.continuousWithinAt.congr_of_eventuallyEq heq_r hval_r.symm
    exact continuousAt_iff_continuous_left_right.mpr ⟨hctl, hctr⟩
  · let f : ℝ → ℝ := fun t ↦
      ((n + 1 : ℝ) * (k : ℝ)) + deltaShift (idx : ℝ) (t - (n : ℝ) * (k : ℝ))
    have hc : ContinuousAt f t₀ :=
      (continuous_const.add ((continuous_deltaShift _).comp
        (continuous_id.sub continuous_const))).continuousAt
    have heq : deltaReparam n idx =ᶠ[𝓝 t₀] f := by
      have hmem : Ioo ((k : ℝ) * (n : ℝ)) (((k : ℝ) + 1) * (n : ℝ)) ∈ 𝓝 t₀ :=
        isOpen_Ioo.mem_nhds ⟨hgt, hhi⟩
      filter_upwards [hmem] with t ht
      exact deltaReparam_eq_on_Icc n idx hn hidx k ⟨ht.1.le, ht.2.le⟩
    exact hc.congr heq.symm

private lemma deltaReparam_strictMono (n idx : ℕ) (hn : 0 < n) (hidx : idx < n) :
    StrictMono (deltaReparam n idx) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hpiece : ∀ (k : ℤ) {a b : ℝ},
      a ∈ Icc ((k : ℝ) * (n : ℝ)) (((k : ℝ) + 1) * (n : ℝ)) →
      b ∈ Icc ((k : ℝ) * (n : ℝ)) (((k : ℝ) + 1) * (n : ℝ)) →
      a < b → deltaReparam n idx a < deltaReparam n idx b := by
    intro k a b ha hb hab
    rw [deltaReparam_eq_on_Icc n idx hn hidx k ha, deltaReparam_eq_on_Icc n idx hn hidx k hb]
    have hlt := deltaShift_strictMono (idx : ℝ)
      (by linarith : a - (n : ℝ) * (k : ℝ) < b - (n : ℝ) * (k : ℝ))
    linarith
  have hstep_int : ∀ (k₁ k₂ : ℤ), k₁ < k₂ →
      deltaReparam n idx ((k₁ : ℝ) * (n : ℝ)) < deltaReparam n idx ((k₂ : ℝ) * (n : ℝ)) := by
    intro k₁ k₂ hk
    have hval : ∀ k : ℤ,
        deltaReparam n idx ((k : ℝ) * (n : ℝ)) = (n + 1 : ℝ) * (k : ℝ) := fun k ↦ by
      have hk_mem : (k : ℝ) * (n : ℝ) ∈ Icc ((k : ℝ) * (n : ℝ)) (((k : ℝ) + 1) * (n : ℝ)) :=
        ⟨le_rfl, by linarith⟩
      rw [deltaReparam_eq_on_Icc n idx hn hidx k hk_mem]
      have hsub : (k : ℝ) * (n : ℝ) - (n : ℝ) * (k : ℝ) = 0 := by ring
      have h0 : deltaShift (idx : ℝ) 0 = 0 := by
        dsimp [deltaShift]
        rw [max_eq_left ((min_le_right _ _).trans (sub_nonpos.mpr (Nat.cast_nonneg idx))), add_zero]
      rw [hsub, h0, add_zero]
    rw [hval k₁, hval k₂]
    have : (k₁ : ℝ) < (k₂ : ℝ) := Int.cast_lt.mpr hk
    nlinarith
  intro a b hab
  let k₁ : ℤ := ⌊a / (n : ℝ)⌋
  let k₂ : ℤ := ⌊b / (n : ℝ)⌋
  have hk₁_lo : (k₁ : ℝ) * (n : ℝ) ≤ a := (le_div_iff₀ hn_pos).mp (Int.floor_le _)
  have hk₁_hi : a ≤ ((k₁ : ℝ) + 1) * (n : ℝ) :=
    ((div_lt_iff₀ hn_pos).mp (Int.lt_floor_add_one _)).le
  have hk₂_lo : (k₂ : ℝ) * (n : ℝ) ≤ b := (le_div_iff₀ hn_pos).mp (Int.floor_le _)
  have hk₂_hi : b ≤ ((k₂ : ℝ) + 1) * (n : ℝ) :=
    ((div_lt_iff₀ hn_pos).mp (Int.lt_floor_add_one _)).le
  have hk_le : k₁ ≤ k₂ := Int.floor_mono (div_le_div_of_nonneg_right hab.le hn_pos.le)
  rcases eq_or_lt_of_le hk_le with hk_eq | hk_lt
  · rw [hk_eq] at hk₁_lo hk₁_hi
    exact hpiece k₂ ⟨hk₁_lo, hk₁_hi⟩ ⟨hk₂_lo, hk₂_hi⟩ hab
  · have h1 : deltaReparam n idx a < deltaReparam n idx (((k₁ : ℝ) + 1) * (n : ℝ)) := by
      have ha_lt : a < ((k₁ : ℝ) + 1) * (n : ℝ) := (div_lt_iff₀ hn_pos).mp (Int.lt_floor_add_one _)
      exact hpiece k₁ ⟨hk₁_lo, hk₁_hi⟩ ⟨by linarith, le_rfl⟩ ha_lt
    have h2 :
        deltaReparam n idx ((k₁ + 1 : ℤ) * (n : ℝ)) ≤
          deltaReparam n idx ((k₂ : ℝ) * (n : ℝ)) := by
      rcases eq_or_lt_of_le (Int.add_one_le_iff.mpr hk_lt) with h | h
      · rw [h]
      · exact (hstep_int (k₁ + 1) k₂ h).le
    have h3 : deltaReparam n idx ((k₂ : ℝ) * (n : ℝ)) ≤ deltaReparam n idx b := by
      rcases eq_or_lt_of_le hk₂_lo with heq | hb_gt
      · rw [← heq]
      · exact (hpiece k₂ ⟨le_rfl, by linarith⟩ ⟨hk₂_lo, hk₂_hi⟩ hb_gt).le
    have h1' : deltaReparam n idx a < deltaReparam n idx ((k₁ + 1 : ℤ) * (n : ℝ)) := by
      push_cast; exact h1
    exact lt_of_lt_of_le h1' (h2.trans h3)

end Reparametrization

section Realization

variable {V P : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [MetricSpace P]
  [NormedAddTorsor V P]

private lemma zmod_finEquiv_symm_nat (n j : ℕ) [NeZero n] (hj : j < n) :
    (ZMod.finEquiv n).symm (j : ZMod n) = ⟨j, hj⟩ := by
  rcases n with _ | n
  · exact absurd rfl (NeZero.ne 0)
  · exact Fin.ext (ZMod.val_natCast_of_lt hj)

private lemma polygon_boundaryParam_add_nat_mul {n : ℕ} [NeZero n]
    (poly : Polygon P n) (m : ℤ) (s : ℝ) :
    poly.boundaryParam (s + (m : ℝ) * (n : ℝ)) = poly.boundaryParam s := by
  have h1 : ∀ u : ℝ, poly.boundaryParam (u + (n : ℝ)) = poly.boundaryParam u := fun u ↦ by
    let k : ℤ := ⌊u⌋
    have hu : u ∈ Icc (k : ℝ) ((k : ℝ) + 1) := ⟨Int.floor_le u, (Int.lt_floor_add_one u).le⟩
    have hun : u + (n : ℝ) ∈ Icc ((k + n : ℤ) : ℝ) (((k + n : ℤ) : ℝ) + 1) := by
      push_cast; constructor <;> linarith [hu.1, hu.2]
    rw [Polygon.boundaryParam_eq_edgePath poly (k + n) hun,
      Polygon.boundaryParam_eq_edgePath poly k hu]
    have hsub : u + (n : ℝ) - ((k + n : ℤ) : ℝ) = u - (k : ℝ) := by push_cast; ring
    have hz : (ZMod.finEquiv n).symm ((k + n : ℤ) : ZMod n) =
        (ZMod.finEquiv n).symm (k : ZMod n) := by simp
    rw [hsub, hz]
  have h_neg : ∀ u : ℝ, poly.boundaryParam (u - (n : ℝ)) = poly.boundaryParam u := fun u ↦
    (h1 (u - (n : ℝ))).symm.trans (by rw [sub_add_cancel])
  induction m using Int.induction_on with
  | zero => simp
  | succ m ih =>
    simp only [Int.cast_add, Int.cast_one, Int.cast_natCast]
    rw [show s + ((m : ℝ) + 1) * (n : ℝ) = (s + ((m : ℤ) : ℝ) * (n : ℝ)) + (n : ℝ) by
      push_cast; ring, h1, ih]
  | pred m ih =>
    simp only [Int.cast_sub, Int.cast_one, Int.cast_neg, Int.cast_natCast]
    rw [show s + (-(m : ℝ) - 1) * (n : ℝ) = (s + ((-↑m : ℤ) : ℝ) * (n : ℝ)) - (n : ℝ) by
      push_cast; ring, h_neg, ih]

private lemma finRotate_eq_succ {n : ℕ} (k : Fin n) (hk : (k : ℕ) + 1 < n) :
    finRotate n k = ⟨(k : ℕ) + 1, hk⟩ := by
  rcases n with _ | m
  · exact Fin.elim0 k
  · rw [finRotate_apply]; apply Fin.ext; simp [Fin.val_add, Nat.mod_eq_of_lt hk]

private lemma finRotate_eq_zero {n : ℕ} [NeZero n] (k : Fin n) (hk : (k : ℕ) + 1 = n) :
    finRotate n k = 0 := by
  rcases n with _ | m
  · exact absurd rfl (NeZero.ne 0)
  · rw [finRotate_apply]; apply Fin.ext
    rcases eq_or_ne m 0 with rfl | hm
    · exact congrArg Fin.val (Fin.eq_zero _)
    · have h1 : 1 < m + 1 := by omega
      simp [Fin.val_add, Nat.mod_eq_of_lt h1, hk]

private lemma mapsBoundaryOriented_octahedronPush [FiniteDimensional ℝ V]
    {p : SimplePolygon ℝ P} (idx : Fin p.numVertices) {c : P}
    (hΔ : p.toPolygon.IsDeltaMove ℝ idx c)
    {d : ℕ} (hd : 2 ≤ d) (e : Basis (Fin d) ℝ V)
    (he0 : e ⟨0, by omega⟩ = (1 / 2 : ℝ) •
      (p.toPolygon.vertices (finRotate p.numVertices idx) -ᵥ p.toPolygon.vertices idx))
    (he1 : e ⟨1, by omega⟩ = c -ᵥ midpoint ℝ
      (p.toPolygon.vertices idx) (p.toPolygon.vertices (finRotate p.numVertices idx)))
    {δ₁ δ₂ : ℝ} (hδ₁ : 0 < δ₁) (hδ₂ : 0 < δ₂)
    (hfix : ∀ k : Fin p.numVertices, k ≠ idx →
      ∀ x ∈ p.toPolygon.edgeSet ℝ k,
        1 ≤ octahedronGauge e hd δ₁ δ₂ (x -ᵥ midpoint ℝ
          (p.toPolygon.vertices idx) (p.toPolygon.vertices (finRotate p.numVertices idx)))) :
    let m₀ := midpoint ℝ (p.toPolygon.vertices idx)
      (p.toPolygon.vertices (finRotate p.numVertices idx))
    let f : P → P := fun x ↦
      (octahedronPushJointPL e hd hδ₁ hδ₂ (0 : V)).toAmbientIsotopy.final (x -ᵥ m₀) +ᵥ m₀
    MapsBoundaryOriented f p (p.deltaMove idx c hΔ) := by
  have := p.neZero
  have := (p.deltaMove idx c hΔ).neZero
  let n := p.numVertices
  let a := p.toPolygon.vertices idx
  let b := p.toPolygon.vertices (finRotate n idx)
  let m₀ := midpoint ℝ a b
  let f : P → P := fun x ↦
    (octahedronPushJointPL e hd hδ₁ hδ₂ (0 : V)).toAmbientIsotopy.final (x -ᵥ m₀) +ᵥ m₀
  have hn_pos : 0 < n := Nat.pos_of_ne_zero p.neZero.out
  rw [mapsBoundaryOriented_iff]
  refine ⟨deltaReparam n idx, continuous_deltaReparam n idx hn_pos idx.isLt,
    deltaReparam_strictMono n idx hn_pos idx.isLt, fun t ↦ ?_, fun t ↦ ?_⟩
  · change deltaReparam n idx (t + (n : ℝ)) =
      deltaReparam n idx t + ((p.deltaMove idx c hΔ).numVertices : ℝ)
    exact deltaReparam_add_nat n idx hn_pos t
  · let q : Polygon P (n + 1) := (p.deltaMove idx c hΔ).toPolygon
    have hq_eq : q = p.toPolygon.insertVertex idx c := SimplePolygon.deltaMove_toPolygon p idx c hΔ
    let k : ℤ := ⌊t / (n : ℝ)⌋
    let t₀ : ℝ := t - (n : ℝ) * (k : ℝ)
    have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
    have ht₀_lo : 0 ≤ t₀ := by
      have := (le_div_iff₀ hnR).mp (Int.floor_le (t / (n : ℝ))); dsimp [t₀]; linarith
    have ht₀_hi : t₀ < (n : ℝ) := by
      have := (div_lt_iff₀ hnR).mp (Int.lt_floor_add_one (t / (n : ℝ))); dsimp [t₀]; linarith
    have ht_eq : t = t₀ + (k : ℤ) * (n : ℝ) := by dsimp [t₀]; ring
    have hreparam_val : deltaReparam n idx t =
        deltaShift (idx : ℝ) t₀ + (k : ℝ) * ((n + 1 : ℕ) : ℝ) := by
      dsimp [deltaReparam, t₀, k]; push_cast; ring
    change f (p.toPolygon.boundaryParam t) = q.boundaryParam (deltaReparam n idx t)
    rw [hreparam_val, polygon_boundaryParam_add_nat_mul q k (deltaShift (idx : ℝ) t₀)]
    conv_lhs => rw [ht_eq, polygon_boundaryParam_add_nat_mul p.toPolygon k t₀]
    let j : ℕ := ⌊t₀⌋.toNat
    have hj_lt : j < n := by
      have hj0 : 0 ≤ ⌊t₀⌋ := Int.floor_nonneg.mpr ht₀_lo
      have hj_lt_n : ⌊t₀⌋ < (n : ℤ) := Int.floor_lt.mpr (by exact_mod_cast ht₀_hi)
      omega
    let jFin : Fin n := ⟨j, hj_lt⟩
    have hj_cast : ((j : ℤ) : ℝ) = (⌊t₀⌋ : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg (Int.floor_nonneg.mpr ht₀_lo)
    have ht₀_icc : t₀ ∈ Icc ((j : ℤ) : ℝ) (((j : ℤ) : ℝ) + 1) := by
      rw [hj_cast]; exact ⟨Int.floor_le t₀, (Int.lt_floor_add_one t₀).le⟩
    have hr_mem : t₀ - (j : ℝ) ∈ Icc (0 : ℝ) 1 := by
      have h1 : (j : ℝ) ≤ t₀ := by exact_mod_cast ht₀_icc.1
      have h2 : t₀ ≤ (j : ℝ) + 1 := by exact_mod_cast ht₀_icc.2
      exact ⟨by linarith, by linarith⟩
    have hp_eq :
        p.toPolygon.boundaryParam t₀ = Polygon.edgePath ℝ p.toPolygon jFin (t₀ - (j : ℝ)) := by
      rw [Polygon.boundaryParam_eq_edgePath p.toPolygon (j : ℤ) ht₀_icc]
      have hz : (ZMod.finEquiv n).symm ((j : ℤ) : ZMod n) = jFin := by
        simpa using zmod_finEquiv_symm_nat n j hj_lt
      rw [hz]; rfl
    have heval_f : ∀ x : P, f x =
        (max (1 - octahedronGauge e hd δ₁ δ₂ (x -ᵥ m₀)) 0 • e ⟨1, by omega⟩) +ᵥ x := fun x ↦ by
      dsimp [f]
      rw [TauCeti.AmbientIsotopy.final_apply, ← PLAmbientIsotopy.coe_apply,
        octahedronPushJointPL_apply, octahedronPushFun_def]
      rw [Set.Icc.coe_one, sub_zero, add_comm (x -ᵥ m₀), add_vadd, vsub_vadd]
    have hq_edge : ∀ (k' : Fin (n + 1)) (s : ℝ),
        Polygon.edgePath ℝ q k' s =
          AffineMap.lineMap (q.vertices k') (q.vertices (finRotate (n + 1) k')) s := fun _ _ ↦ rfl
    have hqv : ∀ m : Fin (n + 1),
        q.vertices m = if h : (m : ℕ) ≤ (idx : ℕ) then p.toPolygon.vertices ⟨m, by omega⟩
          else if (m : ℕ) = (idx : ℕ) + 1 then c
          else p.toPolygon.vertices ⟨m - 1, by omega⟩ := fun m ↦ by
      change ((p.deltaMove idx c hΔ).toPolygon).vertices m = _
      rw [SimplePolygon.deltaMove_toPolygon, Polygon.insertVertex_apply]
    have hq_zmod : ∀ (k' : ℕ) (hk' : k' < n + 1),
        (ZMod.finEquiv (n + 1)).symm ((k' : ℤ) : ZMod (n + 1)) = ⟨k', hk'⟩ := fun k' hk' ↦ by
      rw [Int.cast_natCast]; exact zmod_finEquiv_symm_nat (n + 1) k' hk'
    by_cases hj_idx : jFin = idx
    · have hj_val : j = (idx : ℕ) := congrArg Fin.val hj_idx
      have hj_coe : (j : ℝ) = (idx : ℝ) := by exact_mod_cast hj_val
      have hseg : p.toPolygon.boundaryParam t₀ = AffineMap.lineMap a b (t₀ - (j : ℝ)) := by
        rw [hp_eq, hj_idx]; rfl
      set r := t₀ - (j : ℝ)
      have hv_line : AffineMap.lineMap a b r -ᵥ m₀ = (2 * r - 1) • e ⟨0, by omega⟩ := by
        have hba : b -ᵥ a = (2 : ℝ) • e ⟨0, by omega⟩ := by
          dsimp [a, b, n]; rw [he0, smul_smul]; norm_num
        rw [← vsub_add_vsub_cancel (AffineMap.lineMap a b r) a m₀,
          AffineMap.lineMap_vsub_left, left_vsub_midpoint, invOf_eq_inv,
          ← neg_vsub_eq_vsub_rev b a, smul_neg, ← one_div]
        dsimp [a, b, n] at hba ⊢; rw [← he0, hba]; module
      have hgauge : octahedronGauge e hd δ₁ δ₂ (AffineMap.lineMap a b r -ᵥ m₀) = |2 * r - 1| := by
        have hsum0 : (∑ k : Fin d, if (2 : ℕ) ≤ (k : ℕ) then
            |((2 * r - 1) • Finsupp.single (⟨0, by omega⟩ : Fin d) (1 : ℝ)) k| else 0) = 0 :=
          Finset.sum_eq_zero fun k _ ↦ by
            split_ifs with hk
            · have hk0 : (⟨0, by omega⟩ : Fin d) ≠ k := fun heq ↦
                absurd (congrArg Fin.val heq) (by change 0 ≠ (k : ℕ); omega)
              rw [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, Finsupp.single_eq_of_ne hk0.symm,
                mul_zero, abs_zero]
            · rfl
        have h01 : (⟨0, by omega⟩ : Fin d) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
        have h_at0 :
            ((2 * r - 1) • Finsupp.single (⟨0, by omega⟩ : Fin d) (1 : ℝ)) ⟨0, by omega⟩ =
              2 * r - 1 := by
          rw [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, Finsupp.single_eq_same, mul_one]
        have h_at1 :
            ((2 * r - 1) • Finsupp.single (⟨0, by omega⟩ : Fin d) (1 : ℝ)) ⟨1, by omega⟩ = 0 := by
          rw [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, Finsupp.single_eq_of_ne h01.symm,
            mul_zero]
        rw [octahedronGauge_def, hv_line, map_smul, Basis.repr_self, h_at0, h_at1, hsum0,
          zero_div, neg_zero, zero_div, max_self, mul_zero, add_zero, add_zero]
      have hshift_val : deltaShift (idx : ℝ) t₀ = (j : ℝ) + 2 * r := by
        dsimp [deltaShift]
        rw [← hj_coe, min_eq_right hr_mem.2, max_eq_right hr_mem.1]; dsimp [r]; ring
      rw [hseg]
      change f (AffineMap.lineMap a b r) = _
      rw [heval_f, hgauge, hshift_val]
      have he1' : e ⟨1, by omega⟩ = c -ᵥ m₀ := he1
      rw [he1']
      by_cases hr_half : r ≤ 1 / 2
      · have h1_sub : max (1 - |2 * r - 1|) 0 = 2 * r := by
          rw [abs_of_nonpos (by linarith), max_eq_left (by linarith [hr_mem.1])]; ring
        have hq_mem : (j : ℝ) + 2 * r ∈ Icc ((idx : ℤ) : ℝ) (((idx : ℤ) : ℝ) + 1) := by
          push_cast; rw [hj_coe]; exact ⟨by linarith [hr_mem.1], by linarith⟩
        rw [Polygon.boundaryParam_eq_edgePath q (idx : ℤ) hq_mem, hq_zmod idx (by omega), hq_edge]
        have hv1 : q.vertices ⟨idx, by omega⟩ = a := by rw [hqv]; simp [a]
        have hrot : finRotate (n + 1) ⟨idx, by omega⟩ = ⟨(idx : ℕ) + 1, by omega⟩ :=
          finRotate_eq_succ ⟨idx, by omega⟩ (by change (idx : ℕ) + 1 < n + 1; omega)
        have hv2 : q.vertices (finRotate _ ⟨idx, by omega⟩) = c := by rw [hrot, hqv]; simp
        rw [hv1, hv2, h1_sub,
          show (j : ℝ) + 2 * r - ((idx : ℤ) : ℝ) = 2 * r by push_cast; rw [← hj_coe]; ring]
        apply eq_of_vsub_eq_zero
        rw [← vsub_sub_vsub_cancel_right _ _ m₀, vadd_vsub_assoc,
          ← vsub_add_vsub_cancel (AffineMap.lineMap a b r) a m₀,
          ← vsub_add_vsub_cancel (AffineMap.lineMap a c (2 * r)) a m₀,
          AffineMap.lineMap_vsub_left, AffineMap.lineMap_vsub_left]
        have hca : c -ᵥ a = (c -ᵥ m₀) + (1 / 2 : ℝ) • (b -ᵥ a) := by
          rw [← vsub_add_vsub_cancel c m₀ a, midpoint_vsub_left, invOf_eq_inv, one_div]
        have hm0a : a -ᵥ m₀ = -((1 / 2 : ℝ) • (b -ᵥ a)) := by
          rw [left_vsub_midpoint, invOf_eq_inv, ← neg_vsub_eq_vsub_rev b a, smul_neg, one_div]
        rw [hca]; module
      · have hr_gt : 1 / 2 < r := lt_of_not_ge hr_half
        have h1_sub : max (1 - |2 * r - 1|) 0 = 2 * (1 - r) := by
          rw [abs_of_nonneg (by linarith), max_eq_left (by linarith [hr_mem.2])]; ring
        have hq_mem : (j : ℝ) + 2 * r ∈
            Icc (((idx : ℕ) + 1 : ℤ) : ℝ) ((((idx : ℕ) + 1 : ℤ) : ℝ) + 1) := by
          push_cast; rw [hj_coe]; exact ⟨by linarith, by linarith [hr_mem.2]⟩
        rw [Polygon.boundaryParam_eq_edgePath q ((idx : ℕ) + 1 : ℤ) hq_mem,
          show (((idx : ℕ) + 1 : ℤ) : ZMod (n + 1)) =
            ((((idx : ℕ) + 1 : ℕ) : ℤ) : ZMod (n + 1)) by push_cast; rfl,
          hq_zmod ((idx : ℕ) + 1) (by omega), hq_edge]
        have hv1 : q.vertices ⟨(idx : ℕ) + 1, by omega⟩ = c := by rw [hqv]; simp
        have hv2 : q.vertices (finRotate _ ⟨(idx : ℕ) + 1, by omega⟩) = b := by
          by_cases hlast : (idx : ℕ) + 1 = n
          · have hrot : finRotate (n + 1) ⟨(idx : ℕ) + 1, by omega⟩ = 0 :=
              finRotate_eq_zero ⟨(idx : ℕ) + 1, by omega⟩
                (by change ((idx : ℕ) + 1) + 1 = n + 1; omega)
            have hrot_p : finRotate n idx = 0 := finRotate_eq_zero idx hlast
            rw [hrot, hqv]; simp only [Fin.coe_ofNat_eq_mod, Nat.zero_mod, Nat.zero_le, ↓reduceDIte]
            dsimp [b]; rw [hrot_p]
          · have hrot : finRotate (n + 1) ⟨(idx : ℕ) + 1, by omega⟩ =
                ⟨(idx : ℕ) + 2, by omega⟩ :=
              finRotate_eq_succ ⟨(idx : ℕ) + 1, by omega⟩
                (by change ((idx : ℕ) + 1) + 1 < n + 1; omega)
            have hrot_p : finRotate n idx = ⟨(idx : ℕ) + 1, by omega⟩ :=
              finRotate_eq_succ idx (by omega)
            rw [hrot, hqv]
            simp only [show ¬ (idx : ℕ) + 2 ≤ (idx : ℕ) by omega, ↓reduceDIte,
              show ¬ (idx : ℕ) + 2 = (idx : ℕ) + 1 by omega, ↓reduceIte]
            dsimp [b]; rw [hrot_p]
        rw [hv1, hv2, h1_sub,
          show (j : ℝ) + 2 * r - (((idx : ℕ) + 1 : ℤ) : ℝ) = 2 * r - 1 by
            push_cast; rw [← hj_coe]; ring]
        apply eq_of_vsub_eq_zero
        rw [← vsub_sub_vsub_cancel_right _ _ m₀, vadd_vsub_assoc,
          ← vsub_add_vsub_cancel (AffineMap.lineMap a b r) b m₀,
          ← vsub_add_vsub_cancel (AffineMap.lineMap c b (2 * r - 1)) b m₀,
          AffineMap.lineMap_vsub_right, AffineMap.lineMap_vsub_right]
        have hba : a -ᵥ b = -(2 : ℝ) • ((1 / 2 : ℝ) • (b -ᵥ a)) := by
          rw [← neg_vsub_eq_vsub_rev b a]; module
        have hcb : c -ᵥ b = (c -ᵥ m₀) - (1 / 2 : ℝ) • (b -ᵥ a) := by
          rw [← vsub_add_vsub_cancel c m₀ b, midpoint_vsub_right, invOf_eq_inv,
            ← neg_vsub_eq_vsub_rev b a, one_div]; module
        rw [hba, hcb]; module
    · have hge1 : 1 ≤ octahedronGauge e hd δ₁ δ₂ (p.toPolygon.boundaryParam t₀ -ᵥ m₀) :=
        hfix jFin hj_idx _ (by rw [hp_eq]; exact mem_image_of_mem _ hr_mem)
      change f (p.toPolygon.boundaryParam t₀) = _
      rw [heval_f, max_eq_right (by linarith), zero_smul, zero_vadd]
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hj_idx) with hj_lt_idx | hj_gt_idx
      · have hj_lt' : j < (idx : ℕ) := hj_lt_idx
        have hshift_val : deltaShift (idx : ℝ) t₀ = t₀ := by
          dsimp [deltaShift]
          have hle : t₀ - (idx : ℝ) ≤ 0 := by
            have : (j : ℝ) + 1 ≤ (idx : ℝ) := by exact_mod_cast hj_lt'
            linarith [hr_mem.2]
          rw [max_eq_left ((min_le_right _ _).trans hle), add_zero]
        rw [hshift_val, hp_eq, Polygon.boundaryParam_eq_edgePath q (j : ℤ) ht₀_icc,
          hq_zmod j (by omega), hq_edge]
        have hv1 : q.vertices ⟨j, by omega⟩ = p.toPolygon.vertices jFin := by
          rw [hqv]; dsimp only [Fin.val_mk]; split_ifs <;> first | omega | rfl
        have hv2 : q.vertices (finRotate _ ⟨j, by omega⟩) =
            p.toPolygon.vertices (finRotate n jFin) := by
          have hrot_q :=
            finRotate_eq_succ (n := n + 1) ⟨j, by omega⟩ (by change j + 1 < n + 1; omega)
          have hrot_p := finRotate_eq_succ jFin (by change j + 1 < n; omega)
          rw [hrot_q, hrot_p, hqv]; dsimp only [Fin.val_mk]; split_ifs <;> first | omega | rfl
        rw [hv1, hv2]; rfl
      · have hj_gt' : (idx : ℕ) < j := hj_gt_idx
        have hshift_val : deltaShift (idx : ℝ) t₀ = t₀ + 1 := by
          dsimp [deltaShift]
          have hge : 1 ≤ t₀ - (idx : ℝ) := by
            have : (idx : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast hj_gt'
            linarith [hr_mem.1]
          rw [min_eq_left hge, max_eq_right zero_le_one]
        rw [hshift_val, hp_eq]
        have hq_mem : t₀ + 1 ∈ Icc (((j + 1 : ℕ) : ℤ) : ℝ) ((((j + 1 : ℕ) : ℤ) : ℝ) + 1) := by
          push_cast; constructor <;> linarith [hr_mem.1, hr_mem.2]
        rw [Polygon.boundaryParam_eq_edgePath q ((j + 1 : ℕ) : ℤ) hq_mem,
          hq_zmod (j + 1) (by omega), hq_edge]
        have hv1 : q.vertices ⟨j + 1, by omega⟩ = p.toPolygon.vertices jFin := by
          rw [hqv]; dsimp only [Fin.val_mk]; split_ifs <;> first | omega | rfl
        have hv2 : q.vertices (finRotate _ ⟨j + 1, by omega⟩) =
            p.toPolygon.vertices (finRotate n jFin) := by
          by_cases hlast : j + 1 = n
          · have hrot_q := finRotate_eq_zero (n := n + 1) ⟨j + 1, by omega⟩
              (by change (j + 1) + 1 = n + 1; omega)
            have hrot_p := finRotate_eq_zero jFin hlast
            rw [hrot_q, hrot_p, hqv]; dsimp only [Fin.val_zero]; split_ifs <;> first | omega | rfl
          · have hrot_q := finRotate_eq_succ (n := n + 1) ⟨j + 1, by omega⟩
              (by change (j + 1) + 1 < n + 1; omega)
            have hrot_p := finRotate_eq_succ jFin (by change j + 1 < n; omega)
            rw [hrot_q, hrot_p, hqv]; dsimp only [Fin.val_mk]; split_ifs <;> first | omega | rfl
        rw [hv1, hv2, show t₀ + 1 - (((j + 1 : ℕ) : ℤ) : ℝ) = t₀ - (j : ℝ) by push_cast; ring]
        rfl

/-- Realization of a single `IsDeltaExpansion` by both a compactly supported jointly PL ambient
isotopy and a slicewise PL ambient isotopy with identical final homeomorphisms, supported inside
any open neighborhood `U` of the Δ-triangle and fixing `K.support \ (a, b)` at all times. -/
theorem IsDeltaExpansion.exists_joint_and_slice_plAmbientIsotopy [FiniteDimensional ℝ V]
    {m : ℕ} {K J : PolygonalLink ℝ P m} (h : IsDeltaExpansion K J) :
    ∃ (i₀ : Fin m) (idx : Fin (K.component i₀).numVertices) (p₀ : P)
      (hΔ : (K.component i₀).toPolygon.IsDeltaMove ℝ idx p₀),
      J.component i₀ = (K.component i₀).deltaMove idx p₀ hΔ ∧
      (∀ j ≠ i₀, J.component j = K.component j) ∧
      ∀ U : Set P, IsOpen U → hΔ.triangle.closedInterior ⊆ U →
        ∃ (o : P) (Φ_pl : PLAmbientIsotopy V) (Φ_sl : SlicePLAmbientIsotopy V),
          (∀ x : P, Φ_pl.toAmbientIsotopy.final (x -ᵥ o) +ᵥ o =
            Φ_sl.toAmbientIsotopy.final (x -ᵥ o) +ᵥ o) ∧
          (∀ t : I, ∀ x ∉ U,
            Φ_pl.toAmbientIsotopy.toContinuousMap (t, x -ᵥ o) +ᵥ o = x ∧
            Φ_sl.toAmbientIsotopy.toContinuousMap (t, x -ᵥ o) +ᵥ o = x) ∧
          (∀ t : I, ∀ x ∈ K.support \
            (AffineMap.lineMap ((K.component i₀).toPolygon.vertices idx)
              ((K.component i₀).toPolygon.vertices
                (finRotate (K.component i₀).numVertices idx)) '' Ioo (0 : ℝ) 1),
            Φ_pl.toAmbientIsotopy.toContinuousMap (t, x -ᵥ o) +ᵥ o = x ∧
            Φ_sl.toAmbientIsotopy.toContinuousMap (t, x -ᵥ o) +ᵥ o = x) ∧
          (∀ j ≠ i₀, ∀ t : I, ∀ x ∈ (K.component j).toPolygon.boundary ℝ,
            Φ_pl.toAmbientIsotopy.toContinuousMap (t, x -ᵥ o) +ᵥ o = x ∧
            Φ_sl.toAmbientIsotopy.toContinuousMap (t, x -ᵥ o) +ᵥ o = x) ∧
          MapsBoundaryOriented (fun x ↦ Φ_pl.toAmbientIsotopy.final (x -ᵥ o) +ᵥ o)
            (K.component i₀) (J.component i₀) := by
  rcases h with ⟨i₀, idx, p₀, hΔ, hdisj, hi₀, hother⟩
  refine ⟨i₀, idx, p₀, hΔ, hi₀, hother, fun U hU hTU ↦ ?_⟩
  let poly := (K.component i₀).toPolygon
  let n := (K.component i₀).numVertices
  let a := poly.vertices idx
  let b := poly.vertices (finRotate n idx)
  let m₀ := midpoint ℝ a b
  let T : Affine.Triangle ℝ P := ⟨![a, b, p₀], hΔ.affineIndependent⟩
  have hT_eq : hΔ.triangle = T := Affine.Simplex.ext (congrFun hΔ.triangle_points)
  rw [hT_eq] at hdisj hTU
  rcases exists_basis_extend_two (linearIndependent_half_diff_midpoint hΔ.affineIndependent) with
    ⟨r, e, he0, he1⟩
  let hd : 2 ≤ 2 + r := by omega
  have hab_ne : a ≠ b := (K.component i₀).isSimple.hasNondegenerateEdges idx
  have hmid_ne_a : m₀ ≠ a := fun heq ↦ hab_ne <| by
    have h0 : a -ᵥ m₀ = (⅟2 : ℝ) • (a -ᵥ b) := left_vsub_midpoint a b
    rw [heq, vsub_self, eq_comm, smul_eq_zero] at h0
    exact vsub_eq_zero_iff_eq.mp (h0.resolve_left (by norm_num))
  have hmid_ne_b : m₀ ≠ b := fun heq ↦ hab_ne <| by
    have h0 : b -ᵥ m₀ = (⅟2 : ℝ) • (b -ᵥ a) := right_vsub_midpoint a b
    rw [heq, vsub_self, eq_comm, smul_eq_zero] at h0
    exact (vsub_eq_zero_iff_eq.mp (h0.resolve_left (by norm_num))).symm
  have hmid_mem_T : m₀ ∈ T.closedInterior := by
    refine ⟨![(1 / 2 : ℝ), 1 / 2, 0], by rw [Fin.sum_univ_three]; norm_num, fun i ↦ by
        fin_cases i <;> constructor <;> norm_num, ?_⟩
    apply eq_of_vsub_eq_zero
    rw [← vsub_sub_vsub_cancel_right _ _ m₀,
      Finset.affineCombination_eq_weightedVSubOfPoint_vadd_of_sum_eq_one _ _ _
        (by rw [Fin.sum_univ_three]; norm_num) m₀,
      vadd_vsub, Finset.weightedVSubOfPoint_apply, Fin.sum_univ_three]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons, zero_smul, add_zero]
    rw [show T.points 0 = a from rfl, show T.points 1 = b from rfl,
      left_vsub_midpoint, right_vsub_midpoint, vsub_self, sub_zero, ← neg_vsub_eq_vsub_rev b a]
    module
  let otherEdges : Set P :=
    (⋃ j : Fin m, ⋃ (_ : j ≠ i₀), ((K.component j).toPolygon.boundary ℝ)) ∪
    (⋃ k : Fin n, ⋃ (_ : k ≠ idx ∧ k ≠ finRotate n idx ∧ finRotate n k ≠ idx),
      poly.edgeSet ℝ k)
  have hother_closed : IsClosed otherEdges := by
    refine IsClosed.union
      (isClosed_iUnion_of_finite fun j ↦ isClosed_iUnion_of_finite fun _ ↦
        (K.component j).toPolygon.isCompact_boundary.isClosed)
      (isClosed_iUnion_of_finite fun k ↦ isClosed_iUnion_of_finite fun _ ↦ ?_)
    exact (isCompact_Icc.image (AffineMap.lineMap (poly.vertices k)
      (poly.vertices (finRotate n k)) : ℝ →ᵃ[ℝ] P).continuous_of_finiteDimensional).isClosed
  have hother_disj : Disjoint T.closedInterior otherEdges := by
    rw [disjoint_union_right]
    refine ⟨disjoint_iUnion₂_right.mpr fun j hj ↦ hdisj j hj,
      disjoint_iUnion₂_right.mpr fun k hk ↦ Set.disjoint_left.mpr fun x hxT hxk ↦ ?_⟩
    rcases hΔ.edgeSet_inter_subset hk.1 ⟨hxk, hxT⟩ with rfl | hxb
    · have hx_idx : poly.vertices idx ∈ poly.edgeSet ℝ idx :=
        ⟨0, ⟨le_rfl, zero_le_one⟩, AffineMap.lineMap_apply_zero _ _⟩
      rcases (K.component i₀).isSimple.eq_vertex_of_mem_edgeSet hk.1 hxk hx_idx with
        ⟨hrot, _⟩ | ⟨hrot, hv⟩
      · exact hk.2.2 hrot.symm
      · rw [hrot] at hv; exact hab_ne hv
    · rw [Set.mem_singleton_iff.mp hxb] at hxk
      have hx_idx : poly.vertices (finRotate n idx) ∈ poly.edgeSet ℝ idx :=
        ⟨1, ⟨zero_le_one, le_rfl⟩, AffineMap.lineMap_apply_one _ _⟩
      rcases (K.component i₀).isSimple.eq_vertex_of_mem_edgeSet hk.1 hxk hx_idx with
        ⟨_, hv⟩ | ⟨hrot, _⟩
      · exact hab_ne hv.symm
      · exact hk.2.1 hrot
  rcases exists_delta_octahedronGauge_ball_subset hΔ.affineIndependent hd e he0 he1
      (hU.inter hother_closed.isOpen_compl) (subset_inter hTU (disjoint_left.mp hother_disj)) with
    ⟨δ₁U, δ₂U, hδ₁U, hδ₂U, hball_U⟩
  have hmid_not_edge : ∀ k : Fin n, k ≠ idx → a ∈ poly.edgeSet ℝ k → b ∈ poly.edgeSet ℝ k →
      False := fun k hk_ne ⟨s₁, hs₁, h₁⟩ ⟨s₂, hs₂, h₂⟩ ↦ by
    have hm_mem : m₀ ∈ poly.edgeSet ℝ k := by
      refine ⟨(s₁ + s₂) / 2, ⟨by linarith [hs₁.1, hs₂.1], by linarith [hs₁.2, hs₂.2]⟩, ?_⟩
      change AffineMap.lineMap (poly.vertices k) (poly.vertices (finRotate n k))
        ((s₁ + s₂) / 2) = m₀
      rw [show (s₁ + s₂) / 2 = midpoint ℝ s₁ s₂ from by
          rw [midpoint_eq_smul_add, invOf_eq_inv, ← one_div]; ring,
        AffineMap.map_midpoint, h₁, h₂]
    rcases hΔ.edgeSet_inter_subset hk_ne ⟨hm_mem, hmid_mem_T⟩ with hma | hmb
    · exact hmid_ne_a hma
    · exact hmid_ne_b (Set.mem_singleton_iff.mp hmb)
  have hadj_a : ∀ k : Fin n, finRotate n k = idx →
      ∃ δ₁k δ₂k : ℝ, 0 < δ₁k ∧ 0 < δ₂k ∧
        ∀ δ₁ δ₂ : ℝ, 0 < δ₁ → δ₁ ≤ δ₁k → 0 < δ₂ → δ₂ ≤ δ₂k →
          ∀ x ∈ poly.edgeSet ℝ k, 1 ≤ octahedronGauge e hd δ₁ δ₂ (x -ᵥ m₀) := fun k hk ↦ by
    have hk_ne : k ≠ idx := fun heq ↦
      hab_ne <| congrArg poly.vertices (hk.symm.trans (congrArg (finRotate n) heq))
    have hdisj_seg :
        ∀ s ∈ Ioc (0 : ℝ) 1, AffineMap.lineMap a (poly.vertices k) s ∉ T.closedInterior := by
      intro s hs hmemT
      have hmem_k : AffineMap.lineMap a (poly.vertices k) s ∈ poly.edgeSet ℝ k := by
        refine ⟨1 - s, ⟨by linarith [hs.2], by linarith [hs.1]⟩, ?_⟩
        change AffineMap.lineMap (poly.vertices k) (poly.vertices (finRotate n k)) (1 - s) = _
        rw [hk]; exact AffineMap.lineMap_apply_one_sub (poly.vertices k) a s
      have hne_a : AffineMap.lineMap a (poly.vertices k) s ≠ a := fun heq ↦ by
        have hv : s • (poly.vertices k -ᵥ a) = 0 := by
          rw [← AffineMap.lineMap_vsub_left a (poly.vertices k) s, heq, vsub_self]
        rcases smul_eq_zero.mp hv with hs0 | hpk
        · linarith [hs.1]
        · have hnd := (K.component i₀).isSimple.hasNondegenerateEdges k
          rw [hk] at hnd; exact hnd (vsub_eq_zero_iff_eq.mp hpk)
      rcases hΔ.edgeSet_inter_subset hk_ne ⟨hmem_k, hmemT⟩ with heq_a | heq_b
      · exact hne_a heq_a
      · have hmem_k_b : b ∈ poly.edgeSet ℝ k := by
          rw [Set.mem_singleton_iff.mp heq_b] at hmem_k; exact hmem_k
        have hmem_a_k : a ∈ poly.edgeSet ℝ k := ⟨1, ⟨zero_le_one, le_rfl⟩, by
          change AffineMap.lineMap (poly.vertices k) (poly.vertices (finRotate n k)) 1 = a
          rw [AffineMap.lineMap_apply_one, hk]⟩
        exact hmid_not_edge k hk_ne hmem_a_k hmem_k_b
    have hp₀_a : a -ᵥ m₀ = (-1 : ℝ) • e ⟨0, by omega⟩ := by
      rw [he0, left_vsub_midpoint, invOf_eq_inv, ← neg_vsub_eq_vsub_rev b a, one_div]; module
    rcases exists_delta_one_le_on_affineSegment_of_endpoint hΔ.affineIndependent hd e he0 he1
        (-1) (Or.inl rfl) hp₀_a hdisj_seg with ⟨δ₁k, δ₂k, hδ₁k, hδ₂k, hbd⟩
    refine ⟨δ₁k, δ₂k, hδ₁k, hδ₂k, fun δ₁ δ₂ hδ₁ hδ₁_le hδ₂ hδ₂_le x ⟨s, hs, hx⟩ ↦
      hbd δ₁ δ₂ hδ₁ hδ₁_le hδ₂ hδ₂_le x ⟨1 - s, ⟨by linarith [hs.2], by linarith [hs.1]⟩, ?_⟩⟩
    rw [← hx]; change AffineMap.lineMap a (poly.vertices k) (1 - s) =
      AffineMap.lineMap (poly.vertices k) (poly.vertices (finRotate n k)) s
    rw [hk]; exact AffineMap.lineMap_apply_one_sub a (poly.vertices k) s
  have hadj_b : ∀ k : Fin n, k = finRotate n idx →
      ∃ δ₁k δ₂k : ℝ, 0 < δ₁k ∧ 0 < δ₂k ∧
        ∀ δ₁ δ₂ : ℝ, 0 < δ₁ → δ₁ ≤ δ₁k → 0 < δ₂ → δ₂ ≤ δ₂k →
          ∀ x ∈ poly.edgeSet ℝ k, 1 ≤ octahedronGauge e hd δ₁ δ₂ (x -ᵥ m₀) := fun k hk ↦ by
    have hk_ne : k ≠ idx := fun heq ↦ hab_ne <| congrArg poly.vertices (heq.symm.trans hk)
    have hdisj_seg : ∀ s ∈ Ioc (0 : ℝ) 1,
        AffineMap.lineMap b (poly.vertices (finRotate n k)) s ∉ T.closedInterior := by
      intro s hs hmemT
      have hmem_k : AffineMap.lineMap b (poly.vertices (finRotate n k)) s ∈ poly.edgeSet ℝ k :=
        ⟨s, ⟨hs.1.le, hs.2⟩, by dsimp [b]; rw [← hk]⟩
      have hne_b : AffineMap.lineMap b (poly.vertices (finRotate n k)) s ≠ b := fun heq ↦ by
        have hv : s • (poly.vertices (finRotate n k) -ᵥ b) = 0 := by
          rw [← AffineMap.lineMap_vsub_left b (poly.vertices (finRotate n k)) s, heq, vsub_self]
        rcases smul_eq_zero.mp hv with hs0 | hpk
        · linarith [hs.1]
        · have hnd := (K.component i₀).isSimple.hasNondegenerateEdges k
          dsimp [b] at hpk; rw [← hk] at hpk; exact hnd (vsub_eq_zero_iff_eq.mp hpk).symm
      rcases hΔ.edgeSet_inter_subset hk_ne ⟨hmem_k, hmemT⟩ with heq_a | heq_b
      · have hmem_b_k : b ∈ poly.edgeSet ℝ k := ⟨0, ⟨le_rfl, zero_le_one⟩, by
          change AffineMap.lineMap (poly.vertices k) (poly.vertices (finRotate n k)) 0 = b
          rw [AffineMap.lineMap_apply_zero, hk]⟩
        exact hmid_not_edge k hk_ne (by rw [heq_a] at hmem_k; exact hmem_k) hmem_b_k
      · exact hne_b (Set.mem_singleton_iff.mp heq_b)
    have hp₀_b : b -ᵥ m₀ = (1 : ℝ) • e ⟨0, by omega⟩ := by
      rw [he0, right_vsub_midpoint, invOf_eq_inv, one_div]; module
    rcases exists_delta_one_le_on_affineSegment_of_endpoint hΔ.affineIndependent hd e he0 he1
        1 (Or.inr rfl) hp₀_b hdisj_seg with ⟨δ₁k, δ₂k, hδ₁k, hδ₂k, hbd⟩
    exact ⟨δ₁k, δ₂k, hδ₁k, hδ₂k, fun δ₁ δ₂ hδ₁ hδ₁_le hδ₂ hδ₂_le x ⟨s, hs, hx⟩ ↦
      hbd δ₁ δ₂ hδ₁ hδ₁_le hδ₂ hδ₂_le x ⟨s, hs, by rw [← hx]; dsimp [b]; rw [← hk]⟩⟩
  choose δ₁a δ₂a hδ₁a_pos hδ₂a_pos hδa_bd using fun k : Fin n ↦
    fun hk : finRotate n k = idx ↦ hadj_a k hk
  choose δ₁b δ₂b hδ₁b_pos hδ₂b_pos hδb_bd using fun k : Fin n ↦
    fun hk : k = finRotate n idx ↦ hadj_b k hk
  let δ₁ : ℝ := min δ₁U
    (min (Finset.univ.inf' Finset.univ_nonempty fun k : Fin n ↦
        if hk : finRotate n k = idx then δ₁a k hk else 1)
      (Finset.univ.inf' Finset.univ_nonempty fun k : Fin n ↦
        if hk : k = finRotate n idx then δ₁b k hk else 1))
  let δ₂ : ℝ := min δ₂U
    (min (Finset.univ.inf' Finset.univ_nonempty fun k : Fin n ↦
        if hk : finRotate n k = idx then δ₂a k hk else 1)
      (Finset.univ.inf' Finset.univ_nonempty fun k : Fin n ↦
        if hk : k = finRotate n idx then δ₂b k hk else 1))
  have hδ₁_pos : 0 < δ₁ := lt_min hδ₁U <| lt_min
    ((Finset.lt_inf'_iff _).mpr fun k _ ↦ by split_ifs with hk; exacts [hδ₁a_pos k hk, zero_lt_one])
    ((Finset.lt_inf'_iff _).mpr fun k _ ↦ by split_ifs with hk; exacts [hδ₁b_pos k hk, zero_lt_one])
  have hδ₂_pos : 0 < δ₂ := lt_min hδ₂U <| lt_min
    ((Finset.lt_inf'_iff _).mpr fun k _ ↦ by split_ifs with hk; exacts [hδ₂a_pos k hk, zero_lt_one])
    ((Finset.lt_inf'_iff _).mpr fun k _ ↦ by split_ifs with hk; exacts [hδ₂b_pos k hk, zero_lt_one])
  have hfix_other_edges : ∀ k : Fin n, k ≠ idx → ∀ x ∈ poly.edgeSet ℝ k,
      1 ≤ octahedronGauge e hd δ₁ δ₂ (x -ᵥ m₀) := fun k hk x hx ↦ by
    by_cases hka : finRotate n k = idx
    · have hinf1 := Finset.inf'_le (f := fun j : Fin n ↦
        if hj : finRotate n j = idx then δ₁a j hj else 1) (Finset.mem_univ k)
      have hinf2 := Finset.inf'_le (f := fun j : Fin n ↦
        if hj : finRotate n j = idx then δ₂a j hj else 1) (Finset.mem_univ k)
      simp only [hka, ↓reduceDIte] at hinf1 hinf2
      exact hδa_bd k hka δ₁ δ₂ hδ₁_pos (((min_le_right _ _).trans (min_le_left _ _)).trans hinf1)
        hδ₂_pos (((min_le_right _ _).trans (min_le_left _ _)).trans hinf2) x hx
    · by_cases hkb : k = finRotate n idx
      · subst hkb
        have hinf1 := Finset.inf'_le (f := fun j : Fin n ↦
          if hj : j = finRotate n idx then δ₁b j hj else 1) (Finset.mem_univ (finRotate n idx))
        have hinf2 := Finset.inf'_le (f := fun j : Fin n ↦
          if hj : j = finRotate n idx then δ₂b j hj else 1) (Finset.mem_univ (finRotate n idx))
        simp only [↓reduceDIte] at hinf1 hinf2
        exact hδb_bd (finRotate n idx) rfl δ₁ δ₂ hδ₁_pos
          (((min_le_right _ _).trans (min_le_right _ _)).trans hinf1) hδ₂_pos
          (((min_le_right _ _).trans (min_le_right _ _)).trans hinf2) x hx
      · by_contra hlt
        exact (hball_U δ₁ δ₂ hδ₁_pos (min_le_left _ _) hδ₂_pos (min_le_left _ _) x
          (le_of_not_ge hlt)).2 (Or.inr (mem_iUnion₂.mpr ⟨k, ⟨hk, hkb, hka⟩, hx⟩))
  have hgauge_ab : ∀ x ∈ ({a, b} : Set P), octahedronGauge e hd δ₁ δ₂ (x -ᵥ m₀) = 1 := fun x hx ↦ by
    obtain ⟨s₀, hs₀, hxv⟩ : ∃ s₀ : ℝ, (s₀ = -1 ∨ s₀ = 1) ∧ x -ᵥ m₀ = s₀ • e ⟨0, by omega⟩ := by
      rcases hx with rfl | rfl
      · exact ⟨-1, Or.inl rfl, by
          rw [he0, left_vsub_midpoint, invOf_eq_inv, ← neg_vsub_eq_vsub_rev b a, one_div]; module⟩
      · exact ⟨1, Or.inr rfl, by
          rw [he0, right_vsub_midpoint, invOf_eq_inv, one_div]; module⟩
    have hsum0 : (∑ k : Fin (2 + r), if (2 : ℕ) ≤ (k : ℕ) then
        |(s₀ • Finsupp.single (⟨0, by omega⟩ : Fin (2 + r)) (1 : ℝ)) k| else 0) = 0 :=
      Finset.sum_eq_zero fun k _ ↦ by
        split_ifs with hk
        · have hk0 : (⟨0, by omega⟩ : Fin (2 + r)) ≠ k := fun heq ↦
            absurd (congrArg Fin.val heq) (by change 0 ≠ (k : ℕ); omega)
          rw [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, Finsupp.single_eq_of_ne hk0.symm,
            mul_zero, abs_zero]
        · rfl
    have h01 : (⟨0, by omega⟩ : Fin (2 + r)) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
    have h_at0 :
        (s₀ • Finsupp.single (⟨0, by omega⟩ : Fin (2 + r)) (1 : ℝ)) ⟨0, by omega⟩ = s₀ := by
      rw [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, Finsupp.single_eq_same, mul_one]
    have h_at1 : (s₀ • Finsupp.single (⟨0, by omega⟩ : Fin (2 + r)) (1 : ℝ)) ⟨1, by omega⟩ = 0 := by
      rw [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, Finsupp.single_eq_of_ne h01.symm, mul_zero]
    rw [octahedronGauge_def, hxv, map_smul, Basis.repr_self, h_at0, h_at1, hsum0,
      zero_div, neg_zero, zero_div, max_self, mul_zero, add_zero, add_zero]
    rcases hs₀ with rfl | rfl <;> norm_num
  let Φ_pl := octahedronPushJointPL e hd hδ₁_pos hδ₂_pos (0 : V)
  let Φ_sl := octahedronPushSlicePL e hd hδ₁_pos hδ₂_pos (0 : V)
  have hfix_other_comp : ∀ j ≠ i₀, ∀ x ∈ (K.component j).toPolygon.boundary ℝ,
      1 ≤ octahedronGauge e hd δ₁ δ₂ (x -ᵥ m₀) := fun j hj x hxj ↦ by
    by_contra hlt
    exact (hball_U δ₁ δ₂ hδ₁_pos (min_le_left _ _) hδ₂_pos (min_le_left _ _) x
      (le_of_not_ge hlt)).2 (Or.inl (mem_iUnion₂.mpr ⟨j, hj, hxj⟩))
  refine ⟨m₀, Φ_pl, Φ_sl, fun x ↦ ?_, fun t x hxU ↦ ?_, fun t x hx ↦ ?_, fun j hj t x hxj ↦ ?_, ?_⟩
  · rw [octahedronPushJointPL_final_eq e hd hδ₁_pos hδ₂_pos (0 : V) (x -ᵥ m₀)]
  · have hge1 : 1 ≤ octahedronGauge e hd δ₁ δ₂ ((x -ᵥ m₀) - (0 : V)) := by
      rw [sub_zero]; by_contra hlt
      exact hxU (hball_U δ₁ δ₂ hδ₁_pos (min_le_left _ _) hδ₂_pos (min_le_left _ _) x
        (le_of_not_ge hlt)).1
    exact ⟨by rw [octahedronPushJointPL_apply_of_one_le e hd hδ₁_pos hδ₂_pos 0 t hge1, vsub_vadd],
      by rw [octahedronPushSlicePL_apply_of_one_le e hd hδ₁_pos hδ₂_pos 0 t hge1, vsub_vadd]⟩
  · have hge1 : 1 ≤ octahedronGauge e hd δ₁ δ₂ ((x -ᵥ m₀) - (0 : V)) := by
      rw [sub_zero]
      rcases (K.mem_support_iff).mp hx.1 with ⟨j, hxj⟩
      by_cases hj : j = i₀
      · subst hj; rcases mem_iUnion.mp hxj with ⟨k, hxk⟩
        by_cases hk : k = idx
        · rw [hk] at hxk; rcases hxk with ⟨s, hs, rfl⟩
          have hs_bd : s = 0 ∨ s = 1 := by
            by_contra hnot; push Not at hnot
            exact hx.2 ⟨s, ⟨lt_of_le_of_ne hs.1 (Ne.symm hnot.1),
              lt_of_le_of_ne hs.2 hnot.2⟩, rfl⟩
          rcases hs_bd with rfl | rfl
          · rw [AffineMap.lineMap_apply_zero, hgauge_ab a (Or.inl rfl)]
          · rw [AffineMap.lineMap_apply_one, hgauge_ab b (Or.inr rfl)]
        · exact hfix_other_edges k hk x hxk
      · exact hfix_other_comp j hj x hxj
    exact ⟨by rw [octahedronPushJointPL_apply_of_one_le e hd hδ₁_pos hδ₂_pos 0 t hge1, vsub_vadd],
      by rw [octahedronPushSlicePL_apply_of_one_le e hd hδ₁_pos hδ₂_pos 0 t hge1, vsub_vadd]⟩
  · have hge1 : 1 ≤ octahedronGauge e hd δ₁ δ₂ ((x -ᵥ m₀) - (0 : V)) := by
      simpa [sub_zero] using hfix_other_comp j hj x hxj
    exact ⟨by rw [octahedronPushJointPL_apply_of_one_le e hd hδ₁_pos hδ₂_pos 0 t hge1, vsub_vadd],
      by rw [octahedronPushSlicePL_apply_of_one_le e hd hδ₁_pos hδ₂_pos 0 t hge1, vsub_vadd]⟩
  · rw [hi₀]
    exact mapsBoundaryOriented_octahedronPush idx hΔ hd e he0 he1 hδ₁_pos hδ₂_pos hfix_other_edges

/-- Realization of a single `IsDeltaExpansion` by a compactly supported jointly PL ambient isotopy
supported inside any open neighborhood of the Δ-triangle and fixing `K.support \ (a, b)` at all
times. -/
theorem IsDeltaExpansion.exists_plAmbientIsotopy [FiniteDimensional ℝ V]
    {m : ℕ} {K J : PolygonalLink ℝ P m} (h : IsDeltaExpansion K J) :
    ∃ (i₀ : Fin m) (idx : Fin (K.component i₀).numVertices) (p₀ : P)
      (hΔ : (K.component i₀).toPolygon.IsDeltaMove ℝ idx p₀),
      J.component i₀ = (K.component i₀).deltaMove idx p₀ hΔ ∧
      (∀ j ≠ i₀, J.component j = K.component j) ∧
      ∀ U : Set P, IsOpen U → hΔ.triangle.closedInterior ⊆ U →
        ∃ (o : P) (Φ : PLAmbientIsotopy V),
          (∀ t : I, ∀ x ∉ U, Φ.toAmbientIsotopy.toContinuousMap (t, x -ᵥ o) +ᵥ o = x) ∧
          (∀ t : I, ∀ x ∈ K.support \
            (AffineMap.lineMap ((K.component i₀).toPolygon.vertices idx)
              ((K.component i₀).toPolygon.vertices
                (finRotate (K.component i₀).numVertices idx)) '' Ioo (0 : ℝ) 1),
            Φ.toAmbientIsotopy.toContinuousMap (t, x -ᵥ o) +ᵥ o = x) ∧
          (∀ j ≠ i₀, ∀ t : I, ∀ x ∈ (K.component j).toPolygon.boundary ℝ,
            Φ.toAmbientIsotopy.toContinuousMap (t, x -ᵥ o) +ᵥ o = x) ∧
          MapsBoundaryOriented (fun x ↦ Φ.toAmbientIsotopy.final (x -ᵥ o) +ᵥ o)
            (K.component i₀) (J.component i₀) := by
  rcases IsDeltaExpansion.exists_joint_and_slice_plAmbientIsotopy h with
    ⟨i₀, idx, p₀, hΔ, hi₀, hother, hU⟩
  refine ⟨i₀, idx, p₀, hΔ, hi₀, hother, fun U hUopen hTU ↦ ?_⟩
  rcases hU U hUopen hTU with ⟨o, Φ_pl, _, _, hsupp, hfix, hother_fix, hmap⟩
  exact ⟨o, Φ_pl, fun t x hx ↦ (hsupp t x hx).1, fun t x hx ↦ (hfix t x hx).1,
    fun j hj t x hx ↦ (hother_fix j hj t x hx).1, hmap⟩

/-- Realization of a single `IsDeltaExpansion` by a compactly supported slicewise PL ambient
isotopy supported inside any open neighborhood of the Δ-triangle and fixing `K.support \ (a, b)`
at all times. -/
theorem IsDeltaExpansion.exists_slicePLAmbientIsotopy [FiniteDimensional ℝ V]
    {m : ℕ} {K J : PolygonalLink ℝ P m} (h : IsDeltaExpansion K J) :
    ∃ (i₀ : Fin m) (idx : Fin (K.component i₀).numVertices) (p₀ : P)
      (hΔ : (K.component i₀).toPolygon.IsDeltaMove ℝ idx p₀),
      J.component i₀ = (K.component i₀).deltaMove idx p₀ hΔ ∧
      (∀ j ≠ i₀, J.component j = K.component j) ∧
      ∀ U : Set P, IsOpen U → hΔ.triangle.closedInterior ⊆ U →
        ∃ (o : P) (Φ : SlicePLAmbientIsotopy V),
          (∀ t : I, ∀ x ∉ U, Φ.toAmbientIsotopy.toContinuousMap (t, x -ᵥ o) +ᵥ o = x) ∧
          (∀ t : I, ∀ x ∈ K.support \
            (AffineMap.lineMap ((K.component i₀).toPolygon.vertices idx)
              ((K.component i₀).toPolygon.vertices
                (finRotate (K.component i₀).numVertices idx)) '' Ioo (0 : ℝ) 1),
            Φ.toAmbientIsotopy.toContinuousMap (t, x -ᵥ o) +ᵥ o = x) ∧
          (∀ j ≠ i₀, ∀ t : I, ∀ x ∈ (K.component j).toPolygon.boundary ℝ,
            Φ.toAmbientIsotopy.toContinuousMap (t, x -ᵥ o) +ᵥ o = x) ∧
          MapsBoundaryOriented (fun x ↦ Φ.toAmbientIsotopy.final (x -ᵥ o) +ᵥ o)
            (K.component i₀) (J.component i₀) := by
  rcases IsDeltaExpansion.exists_joint_and_slice_plAmbientIsotopy h with
    ⟨i₀, idx, p₀, hΔ, hi₀, hother, hU⟩
  refine ⟨i₀, idx, p₀, hΔ, hi₀, hother, fun U hUopen hTU ↦ ?_⟩
  rcases hU U hUopen hTU with ⟨o, Φ_pl, Φ_sl, hfin, hsupp, hfix, hother_fix, hmap⟩
  refine ⟨o, Φ_sl, fun t x hx ↦ (hsupp t x hx).2, fun t x hx ↦ (hfix t x hx).2,
    fun j hj t x hx ↦ (hother_fix j hj t x hx).2, ?_⟩
  simp only [TauCeti.AmbientIsotopy.final_apply] at hfin hmap ⊢
  rwa [show (fun x ↦ Φ_sl.toAmbientIsotopy.toContinuousMap (1, x -ᵥ o) +ᵥ o) =
    (fun x ↦ Φ_pl.toAmbientIsotopy.toContinuousMap (1, x -ᵥ o) +ᵥ o) from
    funext fun x ↦ (hfin x).symm]

/-- A single `IsDeltaExpansion` implies `PLAmbientIsotopic`. -/
theorem IsDeltaExpansion.plAmbientIsotopic [FiniteDimensional ℝ V]
    {m : ℕ} {K J : PolygonalLink ℝ P m} (h : IsDeltaExpansion K J) :
    PLAmbientIsotopic K J := by
  rcases IsDeltaExpansion.exists_plAmbientIsotopy h with ⟨i₀, idx, p₀, hΔ, _, hother, hU⟩
  rcases hU Set.univ isOpen_univ (subset_univ _) with ⟨o, Φ, _, _, hother_fix, hmap⟩
  rw [plAmbientIsotopic_iff]
  refine ⟨o, Φ, fun j ↦ ?_⟩
  by_cases hj : j = i₀
  · subst hj; exact hmap
  · rw [hother j hj]
    exact (MapsBoundaryOriented.refl (K.component j)).of_eqOn fun x hx ↦ by
      rw [TauCeti.AmbientIsotopy.final_apply]; exact (hother_fix j hj 1 x hx).symm

/-- A single `IsDeltaExpansion` implies `SlicePLAmbientIsotopic`. -/
theorem IsDeltaExpansion.slicePLAmbientIsotopic [FiniteDimensional ℝ V]
    {m : ℕ} {K J : PolygonalLink ℝ P m} (h : IsDeltaExpansion K J) :
    SlicePLAmbientIsotopic K J := by
  rcases IsDeltaExpansion.exists_slicePLAmbientIsotopy h with ⟨i₀, idx, p₀, hΔ, _, hother, hU⟩
  rcases hU Set.univ isOpen_univ (subset_univ _) with ⟨o, Φ, _, _, hother_fix, hmap⟩
  rw [slicePLAmbientIsotopic_iff]
  refine ⟨o, Φ, fun j ↦ ?_⟩
  by_cases hj : j = i₀
  · subst hj; exact hmap
  · rw [hother j hj]
    exact (MapsBoundaryOriented.refl (K.component j)).of_eqOn fun x hx ↦ by
      rw [TauCeti.AmbientIsotopy.final_apply]; exact (hother_fix j hj 1 x hx).symm

end Realization

section EquivalenceRealization

variable {V P : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [MetricSpace P]
  [NormedAddTorsor V P]

private lemma deltaEquiv_realize {m : ℕ} (R : PolygonalLink ℝ P m → PolygonalLink ℝ P m → Prop)
    (heqv : Equivalence R)
    (hstep : ∀ {A B : PolygonalLink ℝ P m}, IsDeltaExpansion A B → R A B)
    (hrot : ∀ (A : PolygonalLink ℝ P m) (i₀ : Fin m), R A (A.rotateComponent i₀))
    {K J : PolygonalLink ℝ P m} (h : DeltaEquiv K J) : R K J := by
  suffices hmain : ∀ {A B : PolygonalLink ℝ P m},
      Relation.EqvGen (fun X Y : PolygonalLink ℝ P m ↦
        IsDeltaExpansion X Y ∨ IsDeltaContraction X Y ∨
          ∃ i₀ : Fin m, Y = X.rotateComponent i₀) A B → R A B from hmain h
  intro A B h'
  induction h' with
  | rel _ _ hrel =>
    rcases hrel with h | h | ⟨i₀, rfl⟩
    · exact hstep h
    · exact heqv.symm (hstep (isDeltaContraction_iff.mp h))
    · exact hrot _ i₀
  | refl _ => exact heqv.refl _
  | symm _ _ _ ih => exact heqv.symm ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact heqv.trans ih₁ ih₂

/-- Every component-preserving `Δ`-equivalence is realized by a compactly supported jointly
piecewise-linear ambient isotopy. -/
theorem DeltaEquiv.exists_plAmbientIsotopy [FiniteDimensional ℝ V]
    {m : ℕ} {K J : PolygonalLink ℝ P m} (h : DeltaEquiv K J) :
    PLAmbientIsotopic K J := by
  have heqv := PLAmbientIsotopic.equivalence (V := V) (P := P) m
  refine deltaEquiv_realize _ heqv IsDeltaExpansion.plAmbientIsotopic (fun A i₀ ↦ ?_) h
  rcases (plAmbientIsotopic_iff A A).mp (heqv.refl A) with ⟨o, Φ, hmap⟩
  rw [plAmbientIsotopic_iff]; refine ⟨o, Φ, fun j ↦ ?_⟩
  by_cases hj : j = i₀
  · subst hj; rw [PolygonalLink.component_rotateComponent_self]
    exact (hmap j).trans (MapsBoundaryOriented.rotate_right _)
  · rw [PolygonalLink.component_rotateComponent_of_ne _ hj]; exact hmap j

/-- Every component-preserving `Δ`-equivalence is realized by a compactly supported slicewise
piecewise-linear ambient isotopy. -/
theorem DeltaEquiv.exists_slicePLAmbientIsotopy [FiniteDimensional ℝ V]
    {m : ℕ} {K J : PolygonalLink ℝ P m} (h : DeltaEquiv K J) :
    SlicePLAmbientIsotopic K J := by
  have heqv := SlicePLAmbientIsotopic.equivalence (V := V) (P := P) m
  refine deltaEquiv_realize _ heqv IsDeltaExpansion.slicePLAmbientIsotopic (fun A i₀ ↦ ?_) h
  rcases (slicePLAmbientIsotopic_iff A A).mp (heqv.refl A) with ⟨o, Φ, hmap⟩
  rw [slicePLAmbientIsotopic_iff]; refine ⟨o, Φ, fun j ↦ ?_⟩
  by_cases hj : j = i₀
  · subst hj; rw [PolygonalLink.component_rotateComponent_self]
    exact (hmap j).trans (MapsBoundaryOriented.rotate_right _)
  · rw [PolygonalLink.component_rotateComponent_of_ne _ hj]; exact hmap j

/-- Every polygonal link equivalence is realized by a compactly supported jointly piecewise-linear
ambient isotopy up to component permutation. -/
theorem LinkEquiv.exists_plAmbientIsotopy [FiniteDimensional ℝ V]
    {m : ℕ} {K J : PolygonalLink ℝ P m} (h : LinkEquiv K J) :
    PLAmbientIsotopicUnordered K J := by
  rcases linkEquiv_iff_exists_permuteComponents_deltaEquiv.mp h with ⟨e, hΔ⟩
  rcases (plAmbientIsotopic_iff _ _).mp hΔ.exists_plAmbientIsotopy with ⟨o, Φ, hmap⟩
  rw [plAmbientIsotopicUnordered_iff]; refine ⟨e.symm, o, Φ, fun i ↦ ?_⟩
  simpa [PolygonalLink.component_permuteComponents] using hmap i

end EquivalenceRealization

end PaperLib.KnotTheory
