/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Convex.IntrinsicCore
public import PaperLib.Analysis.Convex.StepLinear

import Mathlib.Analysis.Convex.Cone.Extension
import Mathlib.Analysis.Convex.Gauge
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Projection

/-!
# Topology-Free Algebraic Separation and Step-Linear Halfspaces

This module proves topology-free separation theorems over arbitrary real vector spaces `E` under
standard Lean axioms and connects step-linear functions (`PaperLib.StepAffine.IsStepLinear`) to
asymmetric conical halfspaces:

1. **Algebraic Hahn--Banach separation via intrinsic core
   (`Convex.exists_linearMap_sep_of_intrinsicCore_nonempty`)**: two disjoint nonempty convex sets
   `Q` and `M` with `(Set.intrinsicCore Q).Nonempty` and `M ⊆ affineSpan ℝ Q` are separated by a
   linear functional `φ : E →ₗ[ℝ] ℝ` that is strictly greater on `Set.intrinsicCore Q` than on `M`.
2. **Aliprantis--Border cone-subspace separation
   (`ConvexCone.exists_linearMap_pos_zero_of_intrinsicCore_nonempty_disjoint`)**: a convex cone
   `Q` with nonempty intrinsic core and a disjoint subspace `M ⊆ Submodule.span ℝ (Q : Set E)` are
   separated by a nonzero linear functional `φ : E →ₗ[ℝ] ℝ` positive on `Set.intrinsicCore Q`,
   nonnegative on `Q`, and vanishing on `M`.
3. **Kakutani--Tukey / Stone separation by asymmetric conical halfspaces
   (`ConvexCone.exists_isAsymmetric_isHalfspace_sep`)**: disjoint convex cones `K₁, K₂` with `K₁`
   asymmetric are separated if and only if there exists an asymmetric conical halfspace `H`
   containing `K₁` and disjoint from `K₂`.
4. **Step-linear positivity cones (`Convex.IsStepLinear.posCone`)**: the strict positivity set
   `{y : E | 0 < u y}` of a step-linear function `u` is an asymmetric conical halfspace
   (`Convex.IsStepLinear.isAsymmetric_and_isHalfspace_posCone`).

## Main declarations

* `Convex.exists_linearMap_sep_of_intrinsicCore_nonempty`,
  `ConvexCone.exists_linearMap_pos_zero_of_intrinsicCore_nonempty_disjoint`,
  `ConvexCone.exists_isAsymmetric_isHalfspace_sep`.
* `Convex.IsStepLinear.posCone`, `Convex.IsStepLinear.coe_posCone`,
  `Convex.IsStepLinear.mem_posCone_iff`,
  `Convex.IsStepLinear.isAsymmetric_and_isHalfspace_posCone`.
* `ConvexCone.exists_halfspace_finsuppPosOrthant_sep_neg`,
  `Convex.isAsymmetric_and_isHalfspace_finsuppCoord`.
-/

public section

open Set
open scoped Pointwise

/-! ### 1. Algebraic Hahn--Banach Separation via Intrinsic Core -/

section HahnBanachIntrinsicCore

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- **Algebraic Hahn--Banach separation via intrinsic core**: if `Q, M : Set E` are disjoint
nonempty convex sets with `(Set.intrinsicCore Q).Nonempty` and `M ⊆ affineSpan ℝ Q`, then there
exists a linear functional `φ : E →ₗ[ℝ] ℝ` such that `φ m ≤ φ q` for all `q ∈ Q`, `m ∈ M` and
`φ m < φ q` for all `q ∈ Set.intrinsicCore Q`, `m ∈ M`. -/
theorem Convex.exists_linearMap_sep_of_intrinsicCore_nonempty {Q M : Set E}
    (hQ : Convex ℝ Q) (hM : Convex ℝ M) (hdisj : Disjoint Q M)
    (hQ_icr : (Set.intrinsicCore Q).Nonempty) (hM_ne : M.Nonempty)
    (hMQ : M ⊆ (affineSpan ℝ Q : Set E)) :
    ∃ φ : E →ₗ[ℝ] ℝ,
      (∀ q ∈ Q, ∀ m ∈ M, φ m ≤ φ q) ∧
      (∀ q ∈ Set.intrinsicCore Q, ∀ m ∈ M, φ m < φ q) := by
  obtain ⟨q₀, hq₀⟩ := hQ_icr
  obtain ⟨m₀, hm₀⟩ := hM_ne
  have hq₀Q : q₀ ∈ Q := Set.intrinsicCore_subset hq₀
  let V : Submodule ℝ E := (affineSpan ℝ Q).direction
  let U : Set V := {v : V | ∃ q ∈ Q, ∃ m ∈ M, (v : E) = (q - q₀) - (m - m₀)}
  have h0U : (0 : V) ∈ U := ⟨q₀, hq₀Q, m₀, hm₀, by simp⟩
  have hU_conv : Convex ℝ U := by
    refine convex_iff_forall_pos.mpr fun v₁ hv₁ v₂ hv₂ a b ha hb hab ↦ ?_
    rcases hv₁ with ⟨q₁, hq₁, m₁, hm₁, hv₁eq⟩
    rcases hv₂ with ⟨q₂, hq₂, m₂, hm₂, hv₂eq⟩
    refine ⟨a • q₁ + b • q₂, convex_iff_forall_pos.mp hQ hq₁ hq₂ ha hb hab,
      a • m₁ + b • m₂, convex_iff_forall_pos.mp hM hm₁ hm₂ ha hb hab, ?_⟩
    simp only [Submodule.coe_add, Submodule.coe_smul_of_tower, hv₁eq, hv₂eq]
    have hsm : (a • (q₁ - q₀ - (m₁ - m₀)) + b • (q₂ - q₀ - (m₂ - m₀))) =
        (a • q₁ + b • q₂ - (a + b) • q₀) - (a • m₁ + b • m₂ - (a + b) • m₀) := by module
    rw [hsm, hab, one_smul, one_smul]
  have hU_abs : Absorbent ℝ U := by
    intro v
    obtain ⟨δ, hδ_pos, hδ⟩ := (Set.mem_intrinsicCore_iff_dir.mp hq₀).2 (v : E) v.2
    refine Absorbs.of_norm ⟨2 / δ, fun c hc ↦ singleton_subset_iff.mpr ?_⟩
    have hc_pos : 0 < |c| := (div_pos two_pos hδ_pos).trans_le hc
    have hc_ne : c ≠ 0 := abs_pos.mp hc_pos
    have hcinv_lt : |c⁻¹| < δ := by
      rw [abs_inv, inv_lt_comm₀ hc_pos hδ_pos]
      have h1 : 1 / δ < 2 / δ := div_lt_div_of_pos_right one_lt_two hδ_pos
      simpa [one_div] using h1.trans_le hc
    have hq_mem : q₀ + c⁻¹ • (v : E) ∈ Q := hδ c⁻¹ (abs_lt.mp hcinv_lt)
    have hcv_mem : c⁻¹ • v ∈ U :=
      ⟨q₀ + c⁻¹ • (v : E), hq_mem, m₀, hm₀, by simp⟩
    exact Set.mem_smul_set.mpr ⟨c⁻¹ • v, hcv_mem, by simp [smul_smul, hc_ne]⟩
  have hw₀_dir : m₀ - q₀ ∈ V := by
    simpa [vsub_eq_sub] using
      AffineSubspace.vsub_mem_direction (hMQ hm₀) (subset_affineSpan ℝ Q hq₀Q)
  let v₀ : V := ⟨m₀ - q₀, hw₀_dir⟩
  have hv₀_notMem : v₀ ∉ U := by
    rintro ⟨q, hq, m, hm, hv⟩
    have hqm : q = m := by
      have hv' : m₀ - q₀ = (q - q₀) - (m - m₀) := hv
      have hsub : q - m = 0 := by
        calc
          q - m = ((q - q₀) - (m - m₀)) - (m₀ - q₀) := by module
          _ = (m₀ - q₀) - (m₀ - q₀) := by rw [← hv']
          _ = 0 := sub_self _
      exact sub_eq_zero.mp hsub
    exact Set.disjoint_left.mp hdisj hq (hqm ▸ hm)
  have hv₀_ne : v₀ ≠ 0 := fun h0 ↦ hv₀_notMem (h0 ▸ h0U)
  let p : V →ₗ.[ℝ] ℝ := LinearPMap.mkSpanSingleton' v₀ (1 : ℝ) fun c hc ↦ by
    simp [(smul_eq_zero.mp hc).resolve_right hv₀_ne]
  have hp_le : ∀ x : p.domain, p x ≤ gauge U x := by
    rintro ⟨x, hx⟩
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hx
    rw [LinearPMap.mkSpanSingleton'_apply]
    simp only [smul_eq_mul, mul_one]
    rcases le_or_gt r 0 with hr | hr
    · exact hr.trans (gauge_nonneg _)
    · rw [gauge_smul_of_nonneg hr.le, smul_eq_mul]
      simpa using mul_le_mul_of_nonneg_left
        (one_le_gauge_of_notMem (hU_conv.starConvex h0U) (hU_abs v₀) hv₀_notMem) hr.le
  obtain ⟨ψ, hψ_ext, hψ_le⟩ :=
    exists_extension_of_le_sublinear p (gauge U)
      (fun _ hc x ↦ by simpa [smul_eq_mul] using gauge_smul_of_nonneg hc.le x)
      (gauge_add_le hU_conv hU_abs) hp_le
  have hψ_v₀ : ψ v₀ = 1 := by
    have hv₀_dom : v₀ ∈ p.domain := Submodule.mem_span_singleton_self v₀
    calc
      ψ v₀ = ψ (⟨v₀, hv₀_dom⟩ : p.domain) := rfl
      _ = p ⟨v₀, hv₀_dom⟩ := hψ_ext ⟨v₀, hv₀_dom⟩
      _ = 1 := by dsimp [p]; exact LinearPMap.mkSpanSingleton'_apply_self v₀ (1 : ℝ) _ _
  let f : V →ₗ[ℝ] ℝ := -ψ
  have hf_v₀ : f v₀ = -1 := by simp [f, hψ_v₀]
  have hf_le : ∀ q ∈ Q, ∀ m ∈ M,
      ∀ hqmV : q - m ∈ V, 0 ≤ f ⟨q - m, hqmV⟩ := by
    intro q hq m hm hqmV
    have hu_dir : (q - q₀) - (m - m₀) ∈ V := by
      have hqV : q - q₀ ∈ V := by
        simpa [vsub_eq_sub] using
          AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ Q hq) (subset_affineSpan ℝ Q hq₀Q)
      have hmV : m - m₀ ∈ V := by
        simpa [vsub_eq_sub] using AffineSubspace.vsub_mem_direction (hMQ hm) (hMQ hm₀)
      exact V.sub_mem hqV hmV
    let u : V := ⟨(q - q₀) - (m - m₀), hu_dir⟩
    have huU : u ∈ U := ⟨q, hq, m, hm, rfl⟩
    have hψ_u : ψ u ≤ 1 := (hψ_le u).trans (gauge_le_one_of_mem huU)
    have hsum_eq : u = ⟨q - m, hqmV⟩ + v₀ := by
      ext
      simp only [Submodule.coe_add, u, v₀]
      module
    have hle0 : ψ ⟨q - m, hqmV⟩ ≤ 0 := by
      have := hψ_u
      rw [hsum_eq, map_add, hψ_v₀] at this
      linarith
    simpa [f] using hle0
  obtain ⟨W, hVW⟩ := V.exists_isCompl
  let φ : E →ₗ[ℝ] ℝ := LinearMap.ofIsCompl hVW f 0
  refine ⟨φ, fun q hq m hm ↦ ?_, fun q hq m hm ↦ ?_⟩
  · have hqmV : q - m ∈ V := by
      simpa [vsub_eq_sub] using
        AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ Q hq) (hMQ hm)
    have hφ_qm : φ (q - m) = f ⟨q - m, hqmV⟩ := LinearMap.ofIsCompl_apply_left hVW ⟨q - m, hqmV⟩
    have hnonneg := hf_le q hq m hm hqmV
    rw [← hφ_qm, map_sub] at hnonneg
    linarith
  · have hqQ : q ∈ Q := Set.intrinsicCore_subset hq
    have hqmV : q - m ∈ V := by
      simpa [vsub_eq_sub] using
        AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ Q hqQ) (hMQ hm)
    obtain ⟨δ, hδ_pos, hδ⟩ := (Set.mem_intrinsicCore_iff_dir.mp hq).2 (v₀ : E) v₀.2
    have hq'_mem : q + (δ / 2) • (v₀ : E) ∈ Q :=
      hδ (δ / 2) ⟨by linarith, by linarith⟩
    have hq'mV : q + (δ / 2) • (v₀ : E) - m ∈ V := by
      rw [show q + (δ / 2) • (v₀ : E) - m = (q - m) + (δ / 2) • (v₀ : E) by module]
      exact V.add_mem hqmV (V.smul_mem (δ / 2) v₀.2)
    have hsub_nonneg := hf_le (q + (δ / 2) • (v₀ : E)) hq'_mem m hm hq'mV
    have hveq : (⟨q + (δ / 2) • (v₀ : E) - m, hq'mV⟩ : V) =
        ⟨q - m, hqmV⟩ + (δ / 2) • v₀ := by
      ext
      simp only [Submodule.coe_add, Submodule.coe_smul_of_tower]
      module
    rw [hveq, map_add, map_smul, hf_v₀, smul_eq_mul] at hsub_nonneg
    have hφ_qm : φ (q - m) = f ⟨q - m, hqmV⟩ := LinearMap.ofIsCompl_apply_left hVW ⟨q - m, hqmV⟩
    rw [← hφ_qm, map_sub] at hsub_nonneg
    linarith

/-- **Aliprantis--Border separation**: if `Q : ConvexCone ℝ E` has nonempty intrinsic core and
`M : Submodule ℝ E` satisfies `(M : Set E) ⊆ Submodule.span ℝ (Q : Set E)` and
`Disjoint (Q : Set E) M`, then there exists a nonzero linear functional `φ : E →ₗ[ℝ] ℝ` that is
nonnegative on `Q`, strictly positive on `Set.intrinsicCore (Q : Set E)`, and vanishes on `M`. -/
theorem ConvexCone.exists_linearMap_pos_zero_of_intrinsicCore_nonempty_disjoint
    {Q : ConvexCone ℝ E} (hQ_icr : (Set.intrinsicCore (Q : Set E)).Nonempty)
    {M : Submodule ℝ E} (hMQ : (M : Set E) ⊆ Submodule.span ℝ (Q : Set E))
    (hdisj : Disjoint (Q : Set E) M) :
    ∃ φ : E →ₗ[ℝ] ℝ, φ ≠ 0 ∧ (∀ q ∈ Q, 0 ≤ φ q) ∧
      (∀ q ∈ Set.intrinsicCore (Q : Set E), 0 < φ q) ∧ (∀ m ∈ M, φ m = 0) := by
  obtain ⟨q₀, hq₀⟩ := hQ_icr
  have hQne : (Q : Set E).Nonempty := ⟨q₀, Set.intrinsicCore_subset hq₀⟩
  have hMQ_aff : (M : Set E) ⊆ (affineSpan ℝ (Q : Set E) : Set E) := by
    rw [ConvexCone.affineSpan_coe_eq_span_coe hQne]
    exact hMQ
  obtain ⟨φ, hle, hlt⟩ := Convex.exists_linearMap_sep_of_intrinsicCore_nonempty
    Q.convex M.convex hdisj ⟨q₀, hq₀⟩ ⟨0, M.zero_mem⟩ hMQ_aff
  refine ⟨φ, ?_, fun q hq ↦ ?_, fun q hq ↦ ?_, fun m hm ↦ ?_⟩
  · intro h0
    have hpos := hlt q₀ hq₀ 0 M.zero_mem
    simp [h0] at hpos
  · simpa using hle q hq 0 M.zero_mem
  · simpa using hlt q hq 0 M.zero_mem
  · by_contra hm0
    let t : ℝ := (φ q₀ + 1) / φ m
    have htm : t • m ∈ (M : Set E) := M.smul_mem t hm
    have hlt_t := hlt q₀ hq₀ (t • m) htm
    rw [map_smul, smul_eq_mul] at hlt_t
    dsimp [t] at hlt_t
    rw [div_mul_cancel₀ _ hm0] at hlt_t
    linarith

end HahnBanachIntrinsicCore

/-! ### 2. Kakutani--Tukey / Stone Cone Separation by Asymmetric Conical Halfspaces -/

section ConeHalfspaceSeparation

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Smallest convex cone containing `H` and the ray `{t • v | t > 0}`. -/
private def addRayCone (H : ConvexCone ℝ E) (v : E) : ConvexCone ℝ E where
  carrier := {z : E | z ∈ H ∨ (∃ t : ℝ, 0 < t ∧ z = t • v) ∨
    (∃ h ∈ H, ∃ t : ℝ, 0 < t ∧ z = h + t • v)}
  smul_mem' c hc z hz := by
    rcases hz with hzH | ⟨t, ht, rfl⟩ | ⟨h, hh, t, ht, rfl⟩
    · exact Or.inl (H.smul_mem hc hzH)
    · exact Or.inr (Or.inl ⟨c * t, mul_pos hc ht, by rw [smul_smul]⟩)
    · exact Or.inr (Or.inr ⟨c • h, H.smul_mem hc hh, c * t, mul_pos hc ht,
        by rw [smul_add, smul_smul]⟩)
  add_mem' x hx y hy := by
    rcases hx with hxH | ⟨tx, htx, rfl⟩ | ⟨hx, hhx, tx, htx, rfl⟩ <;>
    rcases hy with hyH | ⟨ty, hty, rfl⟩ | ⟨hy, hhy, ty, hty, rfl⟩
    · exact Or.inl (H.add_mem hxH hyH)
    · exact Or.inr (Or.inr ⟨x, hxH, ty, hty, rfl⟩)
    · exact Or.inr (Or.inr ⟨x + hy, H.add_mem hxH hhy, ty, hty, by module⟩)
    · exact Or.inr (Or.inr ⟨y, hyH, tx, htx, by module⟩)
    · exact Or.inr (Or.inl ⟨tx + ty, add_pos htx hty, by rw [add_smul]⟩)
    · exact Or.inr (Or.inr ⟨hy, hhy, tx + ty, add_pos htx hty, by rw [add_smul]; module⟩)
    · exact Or.inr (Or.inr ⟨hx + y, H.add_mem hhx hyH, tx, htx, by module⟩)
    · exact Or.inr (Or.inr ⟨hx, hhx, tx + ty, add_pos htx hty, by rw [add_smul]; module⟩)
    · exact Or.inr (Or.inr ⟨hx + hy, H.add_mem hhx hhy, tx + ty, add_pos htx hty,
        by rw [add_smul]; module⟩)

private lemma mem_addRayCone_self (H : ConvexCone ℝ E) (v : E) : v ∈ addRayCone H v :=
  Or.inr (Or.inl ⟨1, one_pos, (one_smul ℝ v).symm⟩)

private lemma le_addRayCone (H : ConvexCone ℝ E) (v : E) : H ≤ addRayCone H v :=
  fun _ hx ↦ Or.inl hx

private lemma not_isAsymmetric_addRayCone_imp {H : ConvexCone ℝ E} (hH : H.IsAsymmetric)
    {v : E} (hnot : ¬ (addRayCone H v).IsAsymmetric) : v = 0 ∨ -v ∈ H := by
  rw [ConvexCone.isAsymmetric_iff] at hnot
  push Not at hnot
  obtain ⟨z, hz, hnz⟩ := hnot
  have hmem_neg_of_pos_smul_add :
      ∀ {h : E} {t : ℝ}, h ∈ H → 0 < t → h + t • v = 0 → -v ∈ H := by
    intro h t hh ht hsum
    have hveq : -v = t⁻¹ • h := by
      have htne : t ≠ 0 := ht.ne'
      have h1 : t • (-v) = h := by
        rw [smul_neg, eq_neg_of_add_eq_zero_right hsum, neg_neg]
      calc
        -v = t⁻¹ • (t • (-v)) := by rw [smul_smul, inv_mul_cancel₀ htne, one_smul]
        _ = t⁻¹ • h := by rw [h1]
    rw [hveq]
    exact H.smul_mem (inv_pos.mpr ht) hh
  rcases hz with hzH | ⟨tx, htx, rfl⟩ | ⟨hx, hhx, tx, htx, rfl⟩ <;>
  rcases hnz with hnzH | ⟨ty, hty, hny⟩ | ⟨hy, hhy, ty, hty, hny⟩
  · exact False.elim (ConvexCone.isAsymmetric_iff.mp hH z hzH hnzH)
  · have hsum : z + ty • v = 0 := by rw [← hny, add_neg_cancel]
    exact Or.inr (hmem_neg_of_pos_smul_add hzH hty hsum)
  · have hsum : (z + hy) + ty • v = 0 := by
      calc
        (z + hy) + ty • v = z + (hy + ty • v) := by module
        _ = z + (-z) := by rw [← hny]
        _ = 0 := add_neg_cancel z
    exact Or.inr (hmem_neg_of_pos_smul_add (H.add_mem hzH hhy) hty hsum)
  · have hveq : -v = tx⁻¹ • (-((tx • v))) := by
      rw [smul_neg, smul_smul, inv_mul_cancel₀ htx.ne', one_smul]
    rw [hveq]
    exact Or.inr (H.smul_mem (inv_pos.mpr htx) hnzH)
  · have hsum : (tx + ty) • v = 0 := by
      calc
        (tx + ty) • v = tx • v + ty • v := add_smul tx ty v
        _ = tx • v + (-(tx • v)) := by rw [← hny]
        _ = 0 := add_neg_cancel _
    exact Or.inl ((smul_eq_zero.mp hsum).resolve_left (add_pos htx hty).ne')
  · have hsum : hy + (tx + ty) • v = 0 := by
      calc
        hy + (tx + ty) • v = tx • v + (hy + ty • v) := by rw [add_smul]; module
        _ = tx • v + (-(tx • v)) := by rw [← hny]
        _ = 0 := add_neg_cancel _
    exact Or.inr (hmem_neg_of_pos_smul_add hhy (add_pos htx hty) hsum)
  · have hsum : (hx + (-(hx + tx • v))) + tx • v = 0 := by module
    exact Or.inr (hmem_neg_of_pos_smul_add (H.add_mem hhx hnzH) htx hsum)
  · have hsum : hx + (tx + ty) • v = 0 := by
      calc
        hx + (tx + ty) • v = (hx + tx • v) + ty • v := by rw [add_smul]; module
        _ = (hx + tx • v) + (-(hx + tx • v)) := by rw [← hny]
        _ = 0 := add_neg_cancel _
    exact Or.inr (hmem_neg_of_pos_smul_add hhx (add_pos htx hty) hsum)
  · have hsum : (hx + hy) + (tx + ty) • v = 0 := by
      calc
        (hx + hy) + (tx + ty) • v = (hx + tx • v) + (hy + ty • v) := by rw [add_smul]; module
        _ = (hx + tx • v) + (-(hx + tx • v)) := by rw [← hny]
        _ = 0 := add_neg_cancel _
    exact Or.inr (hmem_neg_of_pos_smul_add (H.add_mem hhx hhy) (add_pos htx hty) hsum)

private lemma not_disjoint_addRayCone_imp {H K₂ : ConvexCone ℝ E}
    (hdisj : Disjoint (H : Set E) K₂) {v : E}
    (hnot : ¬ Disjoint (addRayCone H v : Set E) K₂) :
    v ∈ (K₂ : Set E) ∨ v ∈ (K₂ : Set E) - (H : Set E) := by
  rw [Set.not_disjoint_iff] at hnot
  obtain ⟨k, hk_ray, hk₂⟩ := hnot
  rcases hk_ray with hkH | ⟨t, ht, rfl⟩ | ⟨h, hh, t, ht, rfl⟩
  · exact False.elim (Set.disjoint_left.mp hdisj hkH hk₂)
  · refine Or.inl ?_
    simpa [smul_smul, inv_mul_cancel₀ ht.ne'] using K₂.smul_mem (inv_pos.mpr ht) hk₂
  · refine Or.inr ⟨t⁻¹ • (h + t • v), K₂.smul_mem (inv_pos.mpr ht) hk₂,
      t⁻¹ • h, H.smul_mem (inv_pos.mpr ht) hh, ?_⟩
    rw [smul_add, smul_smul, inv_mul_cancel₀ ht.ne', one_smul]
    module

/-- **Kakutani--Tukey / Stone separation of convex cones by asymmetric conical halfspaces**:
given convex cones `K₁, K₂ : ConvexCone ℝ E` with `K₁` asymmetric, `Disjoint (K₁ : Set E) K₂` holds
if and only if there exists an asymmetric conical halfspace `H : ConvexCone ℝ E` with
`(K₁ : Set E) ⊆ H` and `(K₂ : Set E) ⊆ (H : Set E)ᶜ`. -/
theorem ConvexCone.exists_isAsymmetric_isHalfspace_sep {K₁ K₂ : ConvexCone ℝ E}
    (hK₁ : K₁.IsAsymmetric) :
    Disjoint (K₁ : Set E) K₂ ↔
      ∃ H : ConvexCone ℝ E,
        H.IsAsymmetric ∧ PaperLib.StepAffine.IsHalfspace H ∧
          (K₁ : Set E) ⊆ H ∧ (K₂ : Set E) ⊆ (H : Set E)ᶜ := by
  refine ⟨fun hdisj ↦ ?_, fun ⟨_, _, _, hKH, hK₂c⟩ ↦
    Set.disjoint_left.mpr fun x hx₁ hx₂ ↦ hK₂c hx₂ (hKH hx₁)⟩
  let S : Set (ConvexCone ℝ E) :=
    {C : ConvexCone ℝ E | K₁ ≤ C ∧ C.IsAsymmetric ∧ Disjoint (C : Set E) K₂}
  have hK₁S : K₁ ∈ S := ⟨le_rfl, hK₁, hdisj⟩
  have hchains : ∀ c ⊆ S, IsChain (· ≤ ·) c → ∀ y ∈ c, ∃ ub ∈ S, ∀ z ∈ c, z ≤ ub := by
    intro c hcS hchain y hy
    let U : ConvexCone ℝ E :=
      { carrier := ⋃ C ∈ c, (C : Set E)
        smul_mem' := fun r hr x hx ↦ by
          rcases Set.mem_iUnion₂.mp hx with ⟨C, hCc, hxC⟩
          exact Set.mem_iUnion₂.mpr ⟨C, hCc, C.smul_mem hr hxC⟩
        add_mem' := fun x hx y' hy' ↦ by
          rcases Set.mem_iUnion₂.mp hx with ⟨C₁, hC₁, hxC₁⟩
          rcases Set.mem_iUnion₂.mp hy' with ⟨C₂, hC₂, hyC₂⟩
          rcases hchain.total hC₁ hC₂ with hle | hle
          · exact Set.mem_iUnion₂.mpr ⟨C₂, hC₂, C₂.add_mem (hle hxC₁) hyC₂⟩
          · exact Set.mem_iUnion₂.mpr ⟨C₁, hC₁, C₁.add_mem hxC₁ (hle hyC₂)⟩ }
    have hKU : K₁ ≤ U := fun x hx ↦
      Set.mem_iUnion₂.mpr ⟨y, hy, (hcS hy).1 hx⟩
    have hUasym : U.IsAsymmetric := by
      rw [ConvexCone.isAsymmetric_iff]
      intro x hx hnx
      rcases Set.mem_iUnion₂.mp hx with ⟨C₁, hC₁, hxC₁⟩
      rcases Set.mem_iUnion₂.mp hnx with ⟨C₂, hC₂, hnxC₂⟩
      rcases hchain.total hC₁ hC₂ with hle | hle
      · exact ConvexCone.isAsymmetric_iff.mp (hcS hC₂).2.1 x (hle hxC₁) hnxC₂
      · exact ConvexCone.isAsymmetric_iff.mp (hcS hC₁).2.1 x hxC₁ (hle hnxC₂)
    have hUdisj : Disjoint (U : Set E) K₂ := by
      rw [Set.disjoint_left]
      intro x hxU hxK₂
      rcases Set.mem_iUnion₂.mp hxU with ⟨C, hCc, hxC⟩
      exact Set.disjoint_left.mp (hcS hCc).2.2 hxC hxK₂
    exact ⟨U, ⟨hKU, hUasym, hUdisj⟩, fun C hCc x hxC ↦ Set.mem_iUnion₂.mpr ⟨C, hCc, hxC⟩⟩
  obtain ⟨H, hK₁H, hHS, hHmax⟩ := zorn_le_nonempty₀ S hchains K₁ hK₁S
  rcases hHS with ⟨_, hHasym, hHdisj⟩
  have hv_mem : ∀ v ∉ H,
      v = 0 ∨ -v ∈ H ∨ v ∈ (K₂ : Set E) ∨ v ∈ (K₂ : Set E) - (H : Set E) := by
    intro v hvH
    by_contra hnot
    push Not at hnot
    rcases hnot with ⟨hv0, hnvH, hvK₂, hvDiff⟩
    have hAsym' : (addRayCone H v).IsAsymmetric := by
      by_contra hn
      rcases not_isAsymmetric_addRayCone_imp hHasym hn with h0 | hnH
      · exact hv0 h0
      · exact hnvH hnH
    have hDisj' : Disjoint (addRayCone H v : Set E) K₂ := by
      by_contra hn
      rcases not_disjoint_addRayCone_imp hHdisj hn with hK₂ | hDiff
      · exact hvK₂ hK₂
      · exact hvDiff hDiff
    have hS' : addRayCone H v ∈ S := ⟨hK₁H.trans (le_addRayCone H v), hAsym', hDisj'⟩
    have hEq : addRayCone H v ≤ H := hHmax hS' (le_addRayCone H v)
    exact hvH (hEq (mem_addRayCone_self H v))
  refine ⟨H, hHasym, ?_, hK₁H, hHdisj.subset_compl_left⟩
  rw [PaperLib.StepAffine.isHalfspace_iff]
  refine convex_iff_forall_pos.mpr fun x hx y hy a b ha hb _ hsum ↦ ?_
  have hx0 : x ≠ 0 := by
    rintro rfl
    rw [smul_zero, zero_add] at hsum
    have hyH := H.smul_mem (inv_pos.mpr hb) hsum
    rw [smul_smul, inv_mul_cancel₀ hb.ne', one_smul] at hyH
    exact hy hyH
  have hnx : -x ∉ H := by
    intro hmem
    have hyH : y ∈ H := by
      have h1 : b • y = (a • x + b • y) + a • (-x) := by module
      have h2 := H.smul_mem (inv_pos.mpr hb) (h1.symm ▸ H.add_mem hsum (H.smul_mem ha hmem))
      rwa [smul_smul, inv_mul_cancel₀ hb.ne', one_smul] at h2
    exact hy hyH
  have hy0 : y ≠ 0 := by
    rintro rfl
    rw [smul_zero, add_zero] at hsum
    have hxH := H.smul_mem (inv_pos.mpr ha) hsum
    rw [smul_smul, inv_mul_cancel₀ ha.ne', one_smul] at hxH
    exact hx hxH
  have hny : -y ∉ H := by
    intro hmem
    have hxH : x ∈ H := by
      have h1 : a • x = (a • x + b • y) + b • (-y) := by module
      have h2 := H.smul_mem (inv_pos.mpr ha) (h1.symm ▸ H.add_mem hsum (H.smul_mem hb hmem))
      rwa [smul_smul, inv_mul_cancel₀ ha.ne', one_smul] at h2
    exact hx hxH
  have hxM : x ∈ (K₂ : Set E) ∨ x ∈ (K₂ : Set E) - (H : Set E) := by
    rcases hv_mem x hx with rfl | hmem | hK₂ | hDiff
    · exact absurd rfl hx0
    · exact absurd hmem hnx
    · exact Or.inl hK₂
    · exact Or.inr hDiff
  have hyM : y ∈ (K₂ : Set E) ∨ y ∈ (K₂ : Set E) - (H : Set E) := by
    rcases hv_mem y hy with rfl | hmem | hK₂ | hDiff
    · exact absurd rfl hy0
    · exact absurd hmem hny
    · exact Or.inl hK₂
    · exact Or.inr hDiff
  rcases hxM with hxK₂ | ⟨kx, hkx, hxH, hhxH, hx_eq⟩ <;>
  rcases hyM with hyK₂ | ⟨ky, hky, hyH, hhyH, hy_eq⟩
  · exact Set.disjoint_left.mp hHdisj hsum
      (K₂.add_mem (K₂.smul_mem ha hxK₂) (K₂.smul_mem hb hyK₂))
  · have h_in_K₂ : a • x + b • ky ∈ K₂ := K₂.add_mem (K₂.smul_mem ha hxK₂) (K₂.smul_mem hb hky)
    have h_in_H : a • x + b • ky ∈ H := by
      have heq : a • x + b • ky = (a • x + b • y) + b • hyH := by
        rw [← hy_eq]; module
      rw [heq]
      exact H.add_mem hsum (H.smul_mem hb hhyH)
    exact Set.disjoint_left.mp hHdisj h_in_H h_in_K₂
  · have h_in_K₂ : a • kx + b • y ∈ K₂ := K₂.add_mem (K₂.smul_mem ha hkx) (K₂.smul_mem hb hyK₂)
    have h_in_H : a • kx + b • y ∈ H := by
      have heq : a • kx + b • y = (a • x + b • y) + a • hxH := by
        rw [← hx_eq]; module
      rw [heq]
      exact H.add_mem hsum (H.smul_mem ha hhxH)
    exact Set.disjoint_left.mp hHdisj h_in_H h_in_K₂
  · have h_in_K₂ : a • kx + b • ky ∈ K₂ := K₂.add_mem (K₂.smul_mem ha hkx) (K₂.smul_mem hb hky)
    have h_in_H : a • kx + b • ky ∈ H := by
      have heq : a • kx + b • ky = (a • x + b • y) + (a • hxH + b • hyH) := by
        rw [← hx_eq, ← hy_eq]; module
      rw [heq]
      exact H.add_mem hsum (H.add_mem (H.smul_mem ha hhxH) (H.smul_mem hb hhyH))
    exact Set.disjoint_left.mp hHdisj h_in_H h_in_K₂

end ConeHalfspaceSeparation

/-! ### 3. Step-Linear Functions and Associated Conical Halfspaces -/

section StepLinearHalfspace

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

namespace Convex

/-- The strict positivity cone `{y : E | 0 < u y}` of a step-linear function `u : E → ℝ`. -/
def IsStepLinear.posCone {u : E → ℝ} (hu : PaperLib.StepAffine.IsStepLinear u) :
    ConvexCone ℝ E where
  carrier := {y : E | 0 < u y}
  smul_mem' c hc y hy := by
    change 0 < u (c • y)
    rw [IsStepLinear.map_smul hu c y]
    exact mul_pos hc hy
  add_mem' x hx y hy := IsStepLinear.add_pos hu hx hy

/-- Carrier equality for `Convex.IsStepLinear.posCone`. -/
@[simp, norm_cast]
theorem IsStepLinear.coe_posCone {u : E → ℝ} (hu : PaperLib.StepAffine.IsStepLinear u) :
    (IsStepLinear.posCone hu : Set E) = {y : E | 0 < u y} := by rfl

/-- Membership characterization for `Convex.IsStepLinear.posCone`. -/
@[simp, grind =]
theorem IsStepLinear.mem_posCone_iff {u : E → ℝ} (hu : PaperLib.StepAffine.IsStepLinear u)
    {y : E} : y ∈ IsStepLinear.posCone hu ↔ 0 < u y := by rfl

/-- The strict positivity cone `{y : E | 0 < u y}` of any step-linear function `u : E → ℝ` is an
asymmetric conical halfspace. -/
theorem IsStepLinear.isAsymmetric_and_isHalfspace_posCone {u : E → ℝ}
    (hu : PaperLib.StepAffine.IsStepLinear u) :
    (IsStepLinear.posCone hu).IsAsymmetric ∧
      PaperLib.StepAffine.IsHalfspace (IsStepLinear.posCone hu) := by
  refine ⟨ConvexCone.isAsymmetric_iff.mpr fun x hx hnx ↦ ?_,
    PaperLib.StepAffine.isHalfspace_iff.mpr
      (convex_iff_forall_pos.mpr fun x hx y hy a b ha hb _ ↦ ?_)⟩
  · rw [IsStepLinear.mem_posCone_iff] at hx hnx
    rw [IsStepLinear.map_neg hu] at hnx
    linarith
  · rw [Set.mem_compl_iff, SetLike.mem_coe, IsStepLinear.mem_posCone_iff] at hx hy ⊢
    push Not at hx hy ⊢
    rcases lt_or_eq_of_le hx with hx_lt | hx_eq <;> rcases lt_or_eq_of_le hy with hy_lt | hy_eq
    · have hpos : 0 < u (-(a • x + b • y)) := by
        rw [show -(a • x + b • y) = a • (-x) + b • (-y) by module]
        refine IsStepLinear.add_pos hu ?_ ?_
        · rw [IsStepLinear.map_smul hu, IsStepLinear.map_neg hu]
          exact mul_pos ha (neg_pos.mpr hx_lt)
        · rw [IsStepLinear.map_smul hu, IsStepLinear.map_neg hu]
          exact mul_pos hb (neg_pos.mpr hy_lt)
      rw [IsStepLinear.map_neg hu] at hpos
      linarith
    · rw [IsStepLinear.add_of_eq_zero hu (by rw [IsStepLinear.map_smul hu, hy_eq, mul_zero]),
        IsStepLinear.map_smul hu]
      exact mul_nonpos_of_nonneg_of_nonpos ha.le hx_lt.le
    · rw [add_comm,
        IsStepLinear.add_of_eq_zero hu (by rw [IsStepLinear.map_smul hu, hx_eq, mul_zero]),
        IsStepLinear.map_smul hu]
      exact mul_nonpos_of_nonneg_of_nonpos hb.le hy_lt.le
    · rw [IsStepLinear.add_of_eq_zero hu (by rw [IsStepLinear.map_smul hu, hy_eq, mul_zero]),
        IsStepLinear.map_smul hu, hx_eq, mul_zero]

end Convex

end StepLinearHalfspace

/-! ### 4. Concrete Infinite-Dimensional Witnesses -/

section Witnesses

/-- On the infinite-dimensional real vector space `ℕ →₀ ℝ`, the positive orthant cone
`ConvexCone.finsuppPosOrthant` is separated from its negative `-ConvexCone.finsuppPosOrthant` by
an asymmetric conical halfspace. -/
theorem ConvexCone.exists_halfspace_finsuppPosOrthant_sep_neg :
    ∃ H : ConvexCone ℝ (ℕ →₀ ℝ), H.IsAsymmetric ∧ PaperLib.StepAffine.IsHalfspace H ∧
      (ConvexCone.finsuppPosOrthant : Set (ℕ →₀ ℝ)) ⊆ H ∧
      (ConvexCone.finsuppPosOrthant.neg : Set (ℕ →₀ ℝ)) ⊆ (H : Set (ℕ →₀ ℝ))ᶜ := by
  have hdisj : Disjoint (ConvexCone.finsuppPosOrthant : Set (ℕ →₀ ℝ))
      ConvexCone.finsuppPosOrthant.neg := by
    rw [← ConvexCone.isAsymmetric_def]
    exact ConvexCone.isAsymmetric_finsuppPosOrthant.1
  exact (ConvexCone.exists_isAsymmetric_isHalfspace_sep
    ConvexCone.isAsymmetric_finsuppPosOrthant.1).mp hdisj

/-- On `ℕ →₀ ℝ`, the positivity cone of the coordinate-cortege step-linear function is an
asymmetric conical halfspace. -/
theorem Convex.isAsymmetric_and_isHalfspace_finsuppCoord :
    let u := LinearMap.stepLinearFun (Set.range LinearMap.finsuppCoord)
      (fun φ ψ ↦ ∃ i j : ℕ, LinearMap.finsuppCoord i = φ ∧ LinearMap.finsuppCoord j = ψ ∧
        i ≤ j)
    ∃ hu : PaperLib.StepAffine.IsStepLinear u,
      (Convex.IsStepLinear.posCone hu).IsAsymmetric ∧
        PaperLib.StepAffine.IsHalfspace (Convex.IsStepLinear.posCone hu) :=
  ⟨Convex.isStepLinear_iff_exists_isCortege.mpr ⟨Set.range LinearMap.finsuppCoord, _,
    LinearMap.isCortege_finsuppCoord, rfl⟩,
    Convex.IsStepLinear.isAsymmetric_and_isHalfspace_posCone _⟩

end Witnesses
