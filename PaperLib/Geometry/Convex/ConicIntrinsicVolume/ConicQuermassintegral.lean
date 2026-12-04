/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Convex.ConicIntrinsicVolume.Basic
public import PaperLib.MeasureTheory.Geometric.GrassmannianMeasure

import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Conic Quermassintegrals and Subspace Crofton Identities

This module defines the conic quermassintegrals $U_k(C)$ (`ProperCone.conicQuermassintegral`) of
a closed convex cone $C$ in a finite-dimensional real inner product space $E$ following Grünbaum's
Grassmann-angle convention and establishes their core invariance, bound, and Crofton properties
under standard Lean axioms:

1. **Linear-subspace predicate**: `ProperCone.IsLinearSubspace C` (`∃ L : Submodule ℝ E,
   C = ProperCone.ofSubmodule L`), equivalent to closure under negation (`∀ x ∈ C, -x ∈ C`).
2. **Conic quermassintegrals**: for $C$ not a linear subspace and $k \le \dim E$,
   $U_k(C) := \frac{1}{2}\,\mathbb{P}[C \cap W_{\dim E - k} \neq \{0\}]$ where
   $W_{\dim E - k}$ is distributed according to the $O(\dim E)$-invariant Haar probability measure
   on the Grassmannian (`MeasureTheory.grassmannianMeasure`), and $U_k(C) := 0$ for $k > \dim E$;
   for a $j$-dimensional linear subspace $L$, $U_k(L) := 1$ if $k < j$ with $j - k$ odd and
   $0$ otherwise.
3. **Core properties**: bounds $0 \le U_k(C) \le 1$, vanishing for $k \ge \dim E$ on
   non-subspaces (and $k \ge \dim L$ on subspaces), exact agreement with the conic Crofton sum
   $\sum_{m \ge 0} \upsilon_{k + 2m + 1}(C)$ on all linear subspaces, and full linear isometric
   invariance.
4. **Concrete evaluations**: exact values for `⊥`, `⊤`, `ProperCone.planarRay`, and
   `ProperCone.planarHalfspace`.

## Main definitions

- `ProperCone.IsLinearSubspace`: predicate expressing that `C : ProperCone ℝ E` equals
  `ProperCone.ofSubmodule L` for some linear subspace `L : Submodule ℝ E`.
- `ProperCone.conicQuermassintegral`: the `k`-th conic quermassintegral $U_k(C)$.

## Main results

- `ProperCone.isLinearSubspace_iff_neg_mem`: a proper cone is a linear subspace iff it is closed
  under negation.
- `ProperCone.conicQuermassintegral_eq_half_grassmannianMeasure`: direct Grassmannian measure
  formula on `EuclideanSpace ℝ (Fin d)`.
- `ProperCone.conicQuermassintegral_ofSubmodule`, `ProperCone.conicQuermassintegral_bot`,
  `ProperCone.conicQuermassintegral_top`: exact evaluation on linear subspaces, `⊥`, and `⊤`.
- `ProperCone.conicQuermassintegral_ofSubmodule_eq_sum_conicIntrinsicVolume`: conic Crofton sum
  $\sum_{m=0}^{\dim E} \upsilon_{k + 2m + 1}(L)$ on linear subspaces.
- `ProperCone.conicQuermassintegral_nonneg`, `ProperCone.conicQuermassintegral_le_one`,
  `ProperCone.conicQuermassintegral_eq_zero_of_le`: basic bounds and vanishing above dimension.
- `ProperCone.conicQuermassintegral_map_linearIsometryEquiv`,
  `ProperCone.conicQuermassintegral_comap_linearIsometryEquiv`: invariance under linear isometric
  equivalences.
- `ProperCone.conicQuermassintegral_planarRay`,
  `ProperCone.conicQuermassintegral_planarHalfspace`: exact evaluations on `ProperCone.planarRay`
  and `ProperCone.planarHalfspace`.

## References

- B. Grünbaum, *Grassmann angles of convex polytopes*, Acta Mathematica **121** (1968),
  293–302, doi:10.1007/bf02391916.
- D. Amelunxen, M. Lotz, M. B. McCoy, and J. A. Tropp, *Living on the edge: phase transitions in
  convex programs with random data*, Information and Inference **3** (2014), no. 3, 224–294,
  doi:10.1093/imaiai/iau005.
- M. B. McCoy and J. A. Tropp, *From Steiner formulas for cones to concentration of intrinsic
  volumes*, Discrete & Computational Geometry **51** (2014), no. 4, 926–963,
  doi:10.1007/s00454-014-9595-4.
- R. Schneider, *Convex Bodies: The Brunn–Minkowski Theory*, 2nd expanded edition, Cambridge
  University Press, Cambridge, 2014, doi:10.1017/CBO9781139003858.
- L. A. Santaló, *Integral Geometry and Geometric Probability*, 2nd edition, Cambridge University
  Press, Cambridge, 2004, doi:10.1017/CBO9780511617331.

## Tags

convex cone, conic quermassintegral, Grassmann angle, Grassmannian measure, Crofton formula
-/

public section

open MeasureTheory ProbabilityTheory Set

namespace ProperCone

section LinearSubspacePred

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Predicate expressing that a proper cone `C : ProperCone ℝ E` is a linear subspace of `E`. -/
@[expose] def IsLinearSubspace (C : ProperCone ℝ E) : Prop :=
  ∃ L : Submodule ℝ E, C = ofSubmodule L

/-- Unfolding identity for `ProperCone.IsLinearSubspace`. -/
theorem isLinearSubspace_def (C : ProperCone ℝ E) :
    C.IsLinearSubspace = ∃ L : Submodule ℝ E, C = ofSubmodule L := rfl

/-- Every `ofSubmodule L` satisfies `IsLinearSubspace`. -/
@[simp]
theorem isLinearSubspace_ofSubmodule (L : Submodule ℝ E) : (ofSubmodule L).IsLinearSubspace :=
  ⟨L, rfl⟩

/-- `⊥ : ProperCone ℝ E` is a linear subspace. -/
@[simp]
theorem isLinearSubspace_bot : (⊥ : ProperCone ℝ E).IsLinearSubspace :=
  ⟨⊥, by ext x; rfl⟩

/-- `⊤ : ProperCone ℝ E` is a linear subspace. -/
@[simp]
theorem isLinearSubspace_top : (⊤ : ProperCone ℝ E).IsLinearSubspace :=
  ⟨⊤, by ext x; rfl⟩

/-- A closed convex cone `C : ProperCone ℝ E` is a linear subspace if and only if it is closed
under negation (`∀ x ∈ C, -x ∈ C`). -/
theorem isLinearSubspace_iff_neg_mem (C : ProperCone ℝ E) :
    C.IsLinearSubspace ↔ ∀ x ∈ C, -x ∈ C := by
  refine ⟨fun ⟨L, hL⟩ x hx ↦ ?_, fun hneg ↦ ?_⟩
  · subst hL; exact L.neg_mem hx
  · refine ⟨{
      carrier := (C : Set E)
      zero_mem' := C.zero_mem
      add_mem' := fun hx hy ↦ C.add_mem hx hy
      smul_mem' := fun r x hx ↦ by
        rcases le_total 0 r with hr | hr
        · exact C.smul_mem hx hr
        · have hneg_r : 0 ≤ -r := neg_nonneg.mpr hr
          rw [← neg_neg (r • x), ← neg_smul]
          exact hneg _ (C.smul_mem hx hneg_r)
    }, by ext x; rfl⟩

end LinearSubspacePred

section QuermassDefAndMeasurability

private lemma mem_map_linearIsometryEquiv_iff' {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (C : ProperCone ℝ E) (e : E ≃ₗᵢ[ℝ] F) (y : F) :
    y ∈ C.map (e : E →L[ℝ] F) ↔ e.symm y ∈ C := by
  have hcl : IsClosed (e '' (C : Set E)) :=
    e.toHomeomorph.isClosedEmbedding.isClosed_iff_image_isClosed.mp C.isClosed
  have himg : (C.toPointedCone.map ((e : E →L[ℝ] F) : E →ₗ[ℝ] F) : Set F) = e '' (C : Set E) := rfl
  rw [mem_map, PointedCone.mem_closure, himg, hcl.closure_eq]
  exact ⟨fun ⟨x, hx, hxw⟩ ↦ by simpa [← hxw] using hx,
    fun hy ↦ ⟨e.symm y, hy, e.apply_symm_apply y⟩⟩

private lemma isLinearSubspace_map_linearIsometryEquiv {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    (C : ProperCone ℝ E) (e : E ≃ₗᵢ[ℝ] F) :
    (C.map (e : E →L[ℝ] F)).IsLinearSubspace ↔ C.IsLinearSubspace := by
  rw [isLinearSubspace_iff_neg_mem, isLinearSubspace_iff_neg_mem]
  refine ⟨fun h x hx ↦ ?_, fun h y hy ↦ ?_⟩
  · have hmem : e x ∈ C.map (e : E →L[ℝ] F) := by
      rw [mem_map_linearIsometryEquiv_iff', e.symm_apply_apply]; exact hx
    have hneg := h (e x) hmem
    rw [mem_map_linearIsometryEquiv_iff', map_neg, e.symm_apply_apply] at hneg
    exact hneg
  · rw [mem_map_linearIsometryEquiv_iff'] at hy
    rw [mem_map_linearIsometryEquiv_iff', map_neg]
    exact h _ hy

private lemma isClosed_grassmannian_hits_cone {d m : ℕ}
    (C : ProperCone ℝ (EuclideanSpace ℝ (Fin d))) :
    IsClosed {P : MeasureTheory.projectionGrassmannian (EuclideanSpace ℝ (Fin d)) m |
      ∃ x ∈ C, x ≠ 0 ∧ x ∈ LinearMap.range P.1.toLinearMap} := by
  let S : Set (EuclideanSpace ℝ (Fin d)) := (C : Set _) ∩ Metric.sphere 0 1
  have _ : CompactSpace S :=
    isCompact_iff_compactSpace.mp ((isCompact_sphere _ 1).inter_left C.isClosed)
  let F : Set (MeasureTheory.projectionGrassmannian (EuclideanSpace ℝ (Fin d)) m × S) :=
    {q | q.1.1 q.2.1 = q.2.1}
  have hF_closed : IsClosed F :=
    isClosed_eq ((continuous_subtype_val.comp continuous_fst).clm_apply
      (continuous_subtype_val.comp continuous_snd)) (continuous_subtype_val.comp continuous_snd)
  have heq : {P : MeasureTheory.projectionGrassmannian (EuclideanSpace ℝ (Fin d)) m |
      ∃ x ∈ C, x ≠ 0 ∧ x ∈ LinearMap.range P.1.toLinearMap} = Prod.fst '' F := by
    ext P
    have hrange_iff : ∀ x : EuclideanSpace ℝ (Fin d),
        x ∈ LinearMap.range P.1.toLinearMap ↔ P.1 x = x := fun x ↦ by
      have hsp := MeasureTheory.starProjection_range_eq_self_of_mem_projectionGrassmannian P.2
      have h := (LinearMap.range P.1.toLinearMap).starProjection_eq_self_iff (v := x)
      rw [hsp] at h
      exact h.symm
    refine ⟨fun ⟨x, hxC, hx0, hx_rng⟩ ↦ ?_, fun ⟨⟨P', y⟩, hyF, hP⟩ ↦ ?_⟩
    · refine ⟨(P, ⟨‖x‖⁻¹ • x, C.smul_mem hxC (inv_nonneg.mpr (norm_nonneg x)), ?_⟩), ?_, rfl⟩
      · simp [norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx0)]
      · change P.1 (‖x‖⁻¹ • x) = ‖x‖⁻¹ • x
        rw [map_smul, (hrange_iff x).mp hx_rng]
    · subst hP
      refine ⟨y.1, y.2.1, ?_, (hrange_iff y.1).mpr hyF⟩
      intro hy0
      have hnorm := Metric.mem_sphere.mp y.2.2
      rw [hy0, dist_zero_right, norm_zero] at hnorm
      norm_num at hnorm
  rw [heq]
  exact isClosedMap_fst_of_compactSpace F hF_closed

private lemma orthConjProj_preimage_hits_cone {d m : ℕ}
    (C : ProperCone ℝ (EuclideanSpace ℝ (Fin d)))
    (Q : Matrix.orthogonalGroup (Fin d) ℝ) :
    let U := MeasureTheory.orthToLinearIsometryEquiv Q
    (MeasureTheory.orthConjProj Q⁻¹ :
        MeasureTheory.projectionGrassmannian (EuclideanSpace ℝ (Fin d)) m →
        MeasureTheory.projectionGrassmannian (EuclideanSpace ℝ (Fin d)) m) ⁻¹'
      {P | ∃ x ∈ C, x ≠ 0 ∧ x ∈ LinearMap.range P.1.toLinearMap} =
    {P | ∃ y ∈ C.map (U : _ →L[ℝ] _), y ≠ 0 ∧ y ∈ LinearMap.range P.1.toLinearMap} := by
  intro U
  ext P
  have hQinv : MeasureTheory.orthToLinearIsometryEquiv Q⁻¹ = U.symm := by
    rw [MeasureTheory.orthToLinearIsometryEquiv_def, map_inv]
    rfl
  simp only [Set.mem_preimage, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨x, hxC, hx0, hxr⟩
    refine ⟨U x, ?_, fun h0 ↦ hx0 (U.injective (by simpa using h0)), ?_⟩
    · rw [mem_map_linearIsometryEquiv_iff', U.symm_apply_apply]; exact hxC
    · rw [MeasureTheory.range_orthConjProj, hQinv] at hxr
      obtain ⟨z, hz, hzx⟩ := Submodule.mem_map.mp hxr
      change U.symm z = x at hzx
      rwa [← hzx, U.apply_symm_apply]
  · rintro ⟨y, hyC, hy0, hyr⟩
    rw [mem_map_linearIsometryEquiv_iff'] at hyC
    refine ⟨U.symm y, hyC, fun h0 ↦ hy0 (U.symm.injective (by simpa using h0)), ?_⟩
    rw [MeasureTheory.range_orthConjProj, hQinv]
    exact Submodule.mem_map_of_mem hyr

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The `k`-th **conic quermassintegral** $U_k(C)$ of a proper cone `C : ProperCone ℝ E`:
if `C` is a `j`-dimensional linear subspace, $U_k(C) = 1$ when $k < j$ with $j - k$ odd and $0$
otherwise; otherwise $U_k(C) = \frac{1}{2}\,\mathbb{P}[C \cap W_{\dim E - k} \neq \{0\}]$ for
$k \le \dim E$ and $0$ for $k > \dim E$, where $W_{\dim E - k}$ is distributed according to the
Haar probability measure `MeasureTheory.grassmannianMeasure`. -/
@[expose] noncomputable def conicQuermassintegral (C : ProperCone ℝ E) (k : ℕ) : ℝ :=
  let _ := Classical.propDecidable
  if C.IsLinearSubspace then
    if k < Module.finrank ℝ (Submodule.span ℝ (C : Set E)) ∧
        Odd (Module.finrank ℝ (Submodule.span ℝ (C : Set E)) - k) then 1 else 0
  else if _ : k ≤ Module.finrank ℝ E then
    (1 / 2 : ℝ) *
      (MeasureTheory.grassmannianMeasure (Module.finrank ℝ E)
          (Module.finrank ℝ E - k) (Nat.sub_le (Module.finrank ℝ E) k)).real
        {P | ∃ x ∈ C.map ((stdOrthonormalBasis ℝ E).repr :
            E →L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ E))),
          x ≠ 0 ∧ x ∈ LinearMap.range P.1.toLinearMap}
  else 0

/-- Definitional unfolding of `ProperCone.conicQuermassintegral`. -/
theorem conicQuermassintegral_def (C : ProperCone ℝ E) (k : ℕ) :
    C.conicQuermassintegral k =
      let _ := Classical.propDecidable
      if C.IsLinearSubspace then
        if k < Module.finrank ℝ (Submodule.span ℝ (C : Set E)) ∧
            Odd (Module.finrank ℝ (Submodule.span ℝ (C : Set E)) - k) then 1 else 0
      else if _ : k ≤ Module.finrank ℝ E then
        (1 / 2 : ℝ) *
          (MeasureTheory.grassmannianMeasure (Module.finrank ℝ E)
              (Module.finrank ℝ E - k) (Nat.sub_le (Module.finrank ℝ E) k)).real
            {P | ∃ x ∈ C.map ((stdOrthonormalBasis ℝ E).repr :
                E →L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ E))),
              x ≠ 0 ∧ x ∈ LinearMap.range P.1.toLinearMap}
      else 0 := rfl

end QuermassDefAndMeasurability

section Properties

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- On a linear subspace `L : Submodule ℝ E`, `U_k(ofSubmodule L) = 1` when `k < dim L` with
`dim L - k` odd, and `0` otherwise. -/
@[simp]
theorem conicQuermassintegral_ofSubmodule (L : Submodule ℝ E) (k : ℕ) :
    (ofSubmodule L).conicQuermassintegral k =
      if k < Module.finrank ℝ L ∧ Odd (Module.finrank ℝ L - k) then 1 else 0 := by
  classical
  rw [conicQuermassintegral_def, ite_eq_left (isLinearSubspace_ofSubmodule L)]
  have hspan : Submodule.span ℝ ((ofSubmodule L : ProperCone ℝ E) : Set E) = L := by
    rw [coe_ofSubmodule, Submodule.span_eq]
  have hfr :
      Module.finrank ℝ ↥(Submodule.span ℝ ((ofSubmodule L : ProperCone ℝ E) : Set E)) =
        Module.finrank ℝ L :=
    (LinearEquiv.ofEq _ _ hspan).finrank_eq
  simp only [hfr]

/-- Conic quermassintegrals of the zero cone `⊥` vanish identically. -/
@[simp]
theorem conicQuermassintegral_bot (k : ℕ) :
    (⊥ : ProperCone ℝ E).conicQuermassintegral k = 0 := by
  have hbot : (⊥ : ProperCone ℝ E) = ofSubmodule ⊥ := by ext x; rfl
  rw [hbot, conicQuermassintegral_ofSubmodule, finrank_bot]
  simp

/-- Conic quermassintegrals of the whole space `⊤`: `1` if `k < dim E` with `dim E - k` odd, and
`0` otherwise. -/
@[simp]
theorem conicQuermassintegral_top (k : ℕ) :
    (⊤ : ProperCone ℝ E).conicQuermassintegral k =
      if k < Module.finrank ℝ E ∧ Odd (Module.finrank ℝ E - k) then 1 else 0 := by
  have htop : (⊤ : ProperCone ℝ E) = ofSubmodule ⊤ := by ext x; rfl
  rw [htop, conicQuermassintegral_ofSubmodule, finrank_top]

/-- Conic Crofton formula on linear subspaces: for every `L : Submodule ℝ E` and `k : ℕ`,
`(ofSubmodule L).conicQuermassintegral k` equals the odd-step sum of conic intrinsic volumes
`∑ m ∈ Finset.range (Module.finrank ℝ E + 1), (ofSubmodule L).conicIntrinsicVolume (k + 2 * m + 1)`.
-/
theorem conicQuermassintegral_ofSubmodule_eq_sum_conicIntrinsicVolume
    [MeasurableSpace E] [BorelSpace E] (L : Submodule ℝ E) (k : ℕ) :
    (ofSubmodule L).conicQuermassintegral k =
      ∑ m ∈ Finset.range (Module.finrank ℝ E + 1),
        (ofSubmodule L).conicIntrinsicVolume (k + 2 * m + 1) := by
  rw [conicQuermassintegral_ofSubmodule]
  have hj_le : Module.finrank ℝ L ≤ Module.finrank ℝ E := Submodule.finrank_le L
  simp only [conicIntrinsicVolume_ofSubmodule]
  by_cases hcond : k < Module.finrank ℝ L ∧ Odd (Module.finrank ℝ L - k)
  · rcases hcond with ⟨hkj, m, hm⟩
    have hm_lt : m ∈ Finset.range (Module.finrank ℝ E + 1) := by
      rw [Finset.mem_range]; omega
    have hkeq : k + 2 * m + 1 = Module.finrank ℝ L := by omega
    rw [ite_eq_left ⟨hkj, m, hm⟩, Finset.sum_eq_single m]
    · simp [hkeq]
    · intro i _ hi
      exact ite_eq_right (by omega)
    · exact fun h ↦ absurd hm_lt h
  · rw [ite_eq_right hcond]
    symm
    refine Finset.sum_eq_zero fun i _ ↦ ite_eq_right ?_
    intro heq
    exact hcond ⟨by omega, ⟨i, by omega⟩⟩

private lemma grassmannian_hits_cone_congr {m n k : ℕ} (hmn : m = n)
    (C : ProperCone ℝ (EuclideanSpace ℝ (Fin m)))
    (φ : EuclideanSpace ℝ (Fin m) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)) :
    (MeasureTheory.grassmannianMeasure n (n - k) (Nat.sub_le n k)).real
        {P | ∃ y ∈ C.map (φ :
            EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin n)),
          y ≠ 0 ∧ y ∈ LinearMap.range P.1.toLinearMap} =
      (MeasureTheory.grassmannianMeasure m (m - k) (Nat.sub_le m k)).real
        {P | ∃ x ∈ C, x ≠ 0 ∧ x ∈ LinearMap.range P.1.toLinearMap} := by
  subst hmn
  obtain ⟨Q, hQ⟩ := MeasureTheory.orthToLinearIsometryEquiv_surjective m φ
  have hpre := orthConjProj_preimage_hits_cone (m := m - k) C Q
  dsimp only at hpre
  rw [hQ] at hpre
  have hmeas_set :
      MeasurableSet
        {P : MeasureTheory.projectionGrassmannian (EuclideanSpace ℝ (Fin m)) (m - k) |
          ∃ x ∈ C, x ≠ 0 ∧ x ∈ LinearMap.range P.1.toLinearMap} :=
    (isClosed_grassmannian_hits_cone C).measurableSet
  have hmp := MeasureTheory.measurePreserving_orthConjProj m (m - k) (Nat.sub_le m k) Q⁻¹
  rw [← hpre]
  exact hmp.measureReal_preimage hmeas_set.nullMeasurableSet

/-- On `EuclideanSpace ℝ (Fin d)`, the conic quermassintegral of any non-subspace proper cone
for `k ≤ d` is `(1/2) * (grassmannianMeasure d (d - k)).real {P | ∃ x ∈ C, x ≠ 0 ∧ x ∈ range P}`.
-/
theorem conicQuermassintegral_eq_half_grassmannianMeasure {d : ℕ}
    {C : ProperCone ℝ (EuclideanSpace ℝ (Fin d))} (hC : ¬ C.IsLinearSubspace)
    {k : ℕ} (hk : k ≤ d) :
    C.conicQuermassintegral k = (1 / 2 : ℝ) *
      (MeasureTheory.grassmannianMeasure d (d - k) (Nat.sub_le d k)).real
        {P | ∃ x ∈ C, x ≠ 0 ∧ x ∈ LinearMap.range P.1.toLinearMap} := by
  classical
  have hle : k ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) := by
    rwa [finrank_euclideanSpace_fin]
  rw [conicQuermassintegral_def, ite_eq_right hC, dite_eq_left hle]
  congr 1
  exact grassmannian_hits_cone_congr finrank_euclideanSpace_fin.symm C
    (stdOrthonormalBasis ℝ (EuclideanSpace ℝ (Fin d))).repr

/-- Every conic quermassintegral is nonnegative. -/
theorem conicQuermassintegral_nonneg (C : ProperCone ℝ E) (k : ℕ) :
    0 ≤ C.conicQuermassintegral k := by
  classical
  rw [conicQuermassintegral_def]
  by_cases hC : C.IsLinearSubspace
  · rw [ite_eq_left hC]
    split_ifs <;> positivity
  · rw [ite_eq_right hC]
    by_cases hk : k ≤ Module.finrank ℝ E
    · rw [dite_eq_left hk]
      exact mul_nonneg (by positivity) measureReal_nonneg
    · rw [dite_eq_right hk]

/-- Every conic quermassintegral is at most `1`. -/
theorem conicQuermassintegral_le_one (C : ProperCone ℝ E) (k : ℕ) :
    C.conicQuermassintegral k ≤ 1 := by
  classical
  rw [conicQuermassintegral_def]
  by_cases hC : C.IsLinearSubspace
  · rw [ite_eq_left hC]
    split_ifs <;> norm_num
  · rw [ite_eq_right hC]
    by_cases hk : k ≤ Module.finrank ℝ E
    · rw [dite_eq_left hk]
      exact (mul_le_mul_of_nonneg_left measureReal_le_one (by positivity)).trans (by norm_num)
    · rw [dite_eq_right hk]
      exact zero_le_one

/-- For a cone `C` that is not a linear subspace and `k ≥ Module.finrank ℝ E`,
`C.conicQuermassintegral k = 0`. -/
theorem conicQuermassintegral_eq_zero_of_le (C : ProperCone ℝ E) (hC : ¬ C.IsLinearSubspace)
    {k : ℕ} (hk : Module.finrank ℝ E ≤ k) :
    C.conicQuermassintegral k = 0 := by
  classical
  rw [conicQuermassintegral_def, ite_eq_right hC]
  by_cases hle : k ≤ Module.finrank ℝ E
  · rw [dite_eq_left hle]
    have hempty :
        {P : MeasureTheory.projectionGrassmannian
            (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) (Module.finrank ℝ E - k) |
          ∃ x ∈ C.map ((stdOrthonormalBasis ℝ E).repr :
              E →L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ E))),
            x ≠ 0 ∧ x ∈ LinearMap.range P.1.toLinearMap} = ∅ := by
      ext P
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
      intro x _ hx0 hxr
      have hdim0 : Module.finrank ℝ (LinearMap.range P.1.toLinearMap) = 0 :=
        (MeasureTheory.finrank_range_of_mem_projectionGrassmannian P.2).trans (by omega)
      have hr0 : LinearMap.range P.1.toLinearMap = ⊥ :=
        Submodule.finrank_eq_zero.mp hdim0
      rw [hr0, Submodule.mem_bot] at hxr
      exact hx0 hxr
    rw [hempty, measureReal_empty, mul_zero]
  · rw [dite_eq_right hle]

/-- Pushing a proper cone forward along a linear isometric equivalence preserves conic
quermassintegrals. -/
theorem conicQuermassintegral_map_linearIsometryEquiv {F : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    (C : ProperCone ℝ E) (e : E ≃ₗᵢ[ℝ] F) (k : ℕ) :
    (C.map (e : E →L[ℝ] F)).conicQuermassintegral k = C.conicQuermassintegral k := by
  classical
  have hdim : Module.finrank ℝ F = Module.finrank ℝ E := e.toLinearEquiv.finrank_eq.symm
  by_cases hC : C.IsLinearSubspace
  · obtain ⟨L, rfl⟩ := hC
    have hmap : (ofSubmodule L).map (e : E →L[ℝ] F) = ofSubmodule (L.map e.toLinearMap) := by
      ext y
      rw [mem_map_linearIsometryEquiv_iff', mem_ofSubmodule_iff, mem_ofSubmodule_iff]
      exact ⟨fun hy ↦ ⟨e.symm y, hy, by simp⟩, fun ⟨x, hx, hxy⟩ ↦ by simpa [← hxy] using hx⟩
    rw [hmap, conicQuermassintegral_ofSubmodule, conicQuermassintegral_ofSubmodule,
      e.toLinearEquiv.finrank_map_eq]
  · have hCe : ¬ (C.map (e : E →L[ℝ] F)).IsLinearSubspace := by
      rwa [isLinearSubspace_map_linearIsometryEquiv]
    rw [conicQuermassintegral_def, conicQuermassintegral_def, ite_eq_right hCe, ite_eq_right hC]
    by_cases h1 : k ≤ Module.finrank ℝ F
    · have h2 : k ≤ Module.finrank ℝ E := hdim ▸ h1
      rw [dite_eq_left h1, dite_eq_left h2]
      let eE : E ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) :=
        (stdOrthonormalBasis ℝ E).repr
      let eF : F ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ F)) :=
        (stdOrthonormalBasis ℝ F).repr
      let φ : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) ≃ₗᵢ[ℝ]
          EuclideanSpace ℝ (Fin (Module.finrank ℝ F)) :=
        eE.symm.trans (e.trans eF)
      have hmap_eq : (C.map (e : E →L[ℝ] F)).map (eF :
            F →L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ F))) =
          (C.map (eE : E →L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))).map
            (φ : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) →L[ℝ]
              EuclideanSpace ℝ (Fin (Module.finrank ℝ F))) := by
        ext y
        rw [mem_map_linearIsometryEquiv_iff', mem_map_linearIsometryEquiv_iff',
          mem_map_linearIsometryEquiv_iff', mem_map_linearIsometryEquiv_iff']
        simp [φ]
      congr 1
      rw [hmap_eq]
      exact grassmannian_hits_cone_congr hdim.symm
        (C.map (eE : E →L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))) φ
    · have h2 : ¬ k ≤ Module.finrank ℝ E := hdim ▸ h1
      rw [dite_eq_right h1, dite_eq_right h2]

/-- Pulling a proper cone back along a linear isometric equivalence preserves conic
quermassintegrals. -/
theorem conicQuermassintegral_comap_linearIsometryEquiv {F : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    (C : ProperCone ℝ F) (e : E ≃ₗᵢ[ℝ] F) (k : ℕ) :
    (C.comap (e : E →L[ℝ] F)).conicQuermassintegral k = C.conicQuermassintegral k := by
  have hmap : C.comap (e : E →L[ℝ] F) = C.map (e.symm : F →L[ℝ] E) := by
    ext x
    rw [mem_map_linearIsometryEquiv_iff', e.symm_symm, mem_comap]
    rfl
  rw [hmap]
  exact conicQuermassintegral_map_linearIsometryEquiv C e.symm k

private lemma not_isLinearSubspace_planarRay : ¬ planarRay.IsLinearSubspace := by
  rw [isLinearSubspace_iff_neg_mem]
  intro h
  have hneg := h !₂[1, 0] (by simp)
  rw [mem_planarRay_iff] at hneg
  norm_num at hneg

private lemma not_isLinearSubspace_planarHalfspace : ¬ planarHalfspace.IsLinearSubspace := by
  rw [isLinearSubspace_iff_neg_mem]
  intro h
  have hneg := h !₂[1, 0] (by simp)
  rw [mem_planarHalfspace_iff] at hneg
  norm_num at hneg

private lemma grassmannian_hits_cone_two_zero_eq_univ
    {C : ProperCone ℝ (EuclideanSpace ℝ (Fin 2))} (hx : (!₂[(1 : ℝ), 0]) ∈ C) :
    {P : MeasureTheory.projectionGrassmannian (EuclideanSpace ℝ (Fin 2)) (2 - 0) |
      ∃ x ∈ C, x ≠ 0 ∧ x ∈ LinearMap.range P.1.toLinearMap} = Set.univ := by
  refine Set.eq_univ_of_forall fun P ↦ ⟨!₂[1, 0], hx, by simp, ?_⟩
  have htop : LinearMap.range P.1.toLinearMap = ⊤ :=
    Submodule.eq_top_of_finrank_eq
      ((MeasureTheory.finrank_range_of_mem_projectionGrassmannian P.2).trans
        finrank_euclideanSpace_fin.symm)
  rw [htop]
  trivial

private lemma grassmannian_hits_planarRay_one_eq_zero :
    (MeasureTheory.grassmannianMeasure 2 1 (by decide)).real
        {P | ∃ x ∈ planarRay, x ≠ 0 ∧ x ∈ LinearMap.range P.1.toLinearMap} = 0 := by
  let S : Set (MeasureTheory.projectionGrassmannian (EuclideanSpace ℝ (Fin 2)) 1) :=
    {P | ∃ x ∈ planarRay, x ≠ 0 ∧ x ∈ LinearMap.range P.1.toLinearMap}
  let T : Set (MeasureTheory.projectionGrassmannian (EuclideanSpace ℝ (Fin 2)) 1) :=
    {P | (!₂[(1 : ℝ), 0] : EuclideanSpace ℝ (Fin 2)) ∈ LinearMap.range P.1.toLinearMap}
  have hST : S ⊆ T := by
    rintro P ⟨x, hxR, hx0, hx_rng⟩
    rw [mem_planarRay_iff] at hxR
    have hx0_ne : x.ofLp 0 ≠ 0 := fun h0 ↦ hx0 <| by
      ext i
      fin_cases i <;> [exact h0; exact hxR.2]
    have hunit : (x.ofLp 0)⁻¹ • x = !₂[1, 0] := by
      ext i
      fin_cases i
      · simp [inv_mul_cancel₀ hx0_ne]
      · simp [hxR.2]
    change (!₂[(1 : ℝ), 0] : EuclideanSpace ℝ (Fin 2)) ∈ LinearMap.range P.1.toLinearMap
    rw [← hunit]
    exact (LinearMap.range P.1.toLinearMap).smul_mem _ hx_rng
  have hT_eq : T = {P | P.1 !₂[1, 0] = !₂[1, 0]} := by
    ext P
    have hsp := MeasureTheory.starProjection_range_eq_self_of_mem_projectionGrassmannian P.2
    have h := (LinearMap.range P.1.toLinearMap).starProjection_eq_self_iff (v := !₂[(1 : ℝ), 0])
    rw [hsp] at h
    exact h.symm
  have hT_meas : MeasurableSet T := by
    rw [hT_eq]
    exact (isClosed_eq (continuous_subtype_val.clm_apply continuous_const)
      continuous_const).measurableSet
  have hT_null : MeasureTheory.grassmannianMeasure 2 1 (by decide) T = 0 := by
    rw [← MeasureTheory.map_rangeProjOrStd_stdGaussianMatrixMeasure_eq_grassmannianMeasure 2 1
        (by decide),
      Measure.map_apply (MeasureTheory.measurable_rangeProjOrStd 2 1 (by decide)) hT_meas]
    have hsub_ae : MeasureTheory.rangeProjOrStd 2 1 (by decide) ⁻¹' T ≤ᵐ[
        MeasureTheory.stdGaussianMatrixMeasure 2 1]
        {G : Matrix (Fin 2) (Fin 1) ℝ | G 1 0 = 0} := by
      filter_upwards [MeasureTheory.ae_finrank_range_stdGaussianMatrixMeasure 2 1 (by decide)]
        with G hG hGT
      rw [mem_preimage] at hGT
      change !₂[(1 : ℝ), 0] ∈ LinearMap.range
        (MeasureTheory.rangeProjOrStd 2 1 (by decide) G).1.toLinearMap at hGT
      rw [MeasureTheory.coe_rangeProjOrStd_of_finrank_eq (by decide) hG,
        Submodule.range_starProjection] at hGT
      obtain ⟨u, hu⟩ := hGT
      have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 0) hu
      have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 1) hu
      have hu0 : u 0 ≠ 0 := fun hz ↦ by
        simp [hz, Matrix.mulVec, dotProduct] at h0
      have h1' : G 1 0 * u 0 = 0 := by
        simpa [Matrix.mulVec, dotProduct] using h1
      exact (mul_eq_zero.mp h1').resolve_right hu0
    refine measure_mono_null_ae hsub_ae ?_
    have hM_meas : Measurable (fun f : Fin 2 × Fin 1 → ℝ ↦ Matrix.of fun i j ↦ f (i, j)) :=
      Matrix.measurable_iff.mpr fun i j ↦ measurable_pi_apply (i, j)
    change (MeasureTheory.stdGaussianMatrixMeasure 2 1)
      ((fun G : Matrix (Fin 2) (Fin 1) ℝ ↦ G 1 0) ⁻¹' {(0 : ℝ)}) = 0
    rw [MeasureTheory.stdGaussianMatrixMeasure_def, Measure.map_apply hM_meas
      ((measurableSet_singleton (0 : ℝ)).preimage (Matrix.measurable_apply (i := 1) (j := 0)))]
    have hpre : (fun f : Fin 2 × Fin 1 → ℝ ↦ Matrix.of fun i j ↦ f (i, j)) ⁻¹'
        ((fun G : Matrix (Fin 2) (Fin 1) ℝ ↦ G 1 0) ⁻¹' {(0 : ℝ)}) =
        (fun f : Fin 2 × Fin 1 → ℝ ↦ f (1, 0)) ⁻¹' {(0 : ℝ)} := by
      ext f
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Matrix.of_apply]
    rw [hpre, (MeasureTheory.measurePreserving_eval
      (fun _ : Fin 2 × Fin 1 ↦ ProbabilityTheory.gaussianReal 0 1) (1, 0)).measure_preimage
      (measurableSet_singleton (0 : ℝ)).nullMeasurableSet]
    have _ := ProbabilityTheory.nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
    exact measure_singleton 0
  have hS_zero : MeasureTheory.grassmannianMeasure 2 1 (by decide) S = 0 :=
    measure_mono_null hST hT_null
  rw [measureReal_def]
  exact congrArg ENNReal.toReal hS_zero

/-- Exact evaluation: the conic quermassintegrals of `ProperCone.planarRay` are `1 / 2` at `k = 0`
and `0` for `k ≥ 1`. -/
theorem conicQuermassintegral_planarRay (k : ℕ) :
    planarRay.conicQuermassintegral k = if k = 0 then 1 / 2 else 0 := by
  rcases k with _ | _ | k
  · rw [ite_eq_left rfl, conicQuermassintegral_eq_half_grassmannianMeasure
      not_isLinearSubspace_planarRay (by decide),
      grassmannian_hits_cone_two_zero_eq_univ (by simp), probReal_univ, mul_one]
  · rw [ite_eq_right (by omega), conicQuermassintegral_eq_half_grassmannianMeasure
      not_isLinearSubspace_planarRay (by decide), grassmannian_hits_planarRay_one_eq_zero,
      mul_zero]
  · rw [ite_eq_right (by omega)]
    exact conicQuermassintegral_eq_zero_of_le planarRay not_isLinearSubspace_planarRay (by simp)

/-- Exact evaluation: the conic quermassintegrals of `ProperCone.planarHalfspace` are `1 / 2` for
`k ≤ 1` and `0` for `k ≥ 2`. -/
theorem conicQuermassintegral_planarHalfspace (k : ℕ) :
    planarHalfspace.conicQuermassintegral k = if k ≤ 1 then 1 / 2 else 0 := by
  rcases k with _ | _ | k
  · rw [ite_eq_left (by omega), conicQuermassintegral_eq_half_grassmannianMeasure
      not_isLinearSubspace_planarHalfspace (by decide),
      grassmannian_hits_cone_two_zero_eq_univ (by simp), probReal_univ, mul_one]
  · rw [ite_eq_left (by omega), conicQuermassintegral_eq_half_grassmannianMeasure
      not_isLinearSubspace_planarHalfspace (by decide)]
    have huniv :
        {P : MeasureTheory.projectionGrassmannian (EuclideanSpace ℝ (Fin 2)) (2 - 1) |
          ∃ x ∈ planarHalfspace, x ≠ 0 ∧ x ∈ LinearMap.range P.1.toLinearMap} = Set.univ := by
      refine Set.eq_univ_of_forall fun P ↦ ?_
      have hnt : Nontrivial (LinearMap.range P.1.toLinearMap) := by
        rw [← Module.finrank_pos_iff (R := ℝ),
          MeasureTheory.finrank_range_of_mem_projectionGrassmannian P.2]
        omega
      obtain ⟨⟨v, hv_rng⟩, hv0⟩ := exists_ne (0 : LinearMap.range P.1.toLinearMap)
      have hv_ne : v ≠ 0 := fun h ↦ hv0 (Subtype.ext h)
      rcases le_total 0 (v.ofLp 0) with hpos | hneg
      · exact ⟨v, mem_planarHalfspace_iff.mpr hpos, hv_ne, hv_rng⟩
      · exact ⟨-v, mem_planarHalfspace_iff.mpr (neg_nonneg.mpr hneg),
          neg_ne_zero.mpr hv_ne, (LinearMap.range P.1.toLinearMap).neg_mem hv_rng⟩
    rw [huniv, probReal_univ, mul_one]
  · rw [ite_eq_right (by omega)]
    exact conicQuermassintegral_eq_zero_of_le planarHalfspace not_isLinearSubspace_planarHalfspace
      (by simp)

end Properties

end ProperCone

end
