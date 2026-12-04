/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicTopology.SimplicialComplex.EdgewiseSubdivision
public import PaperLib.AlgebraicTopology.SimplicialComplex.GeometricSimplicialComplex
public import Mathlib.Topology.Homeomorph.Lemmas

import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas

/-!
# Barycentric Subdivision and the Simplicial Approximation Theorem

Geometric barycentric subdivision of simplicial complexes `Geometry.SimplicialComplex ℝ E` in
a real normed space `E`, mesh contraction under iterated barycentric and dyadic edgewise
subdivisions, the star and open-star conditions, construction of simplicial approximations with
straight-line homotopies, and the Simplicial Approximation Theorem for finite complexes.

All results are proved under standard Lean axioms.
-/

public section

open Finset Set Topology

namespace Geometry.SimplicialComplex

section BarycentricSubdivision

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The barycentric vertex (centroid) of a finite subset `σ` of `E`. -/
@[expose] noncomputable def barycentricVertex (σ : Finset E) : E :=
  σ.centroid ℝ id

@[simp] theorem barycentricVertex_def (σ : Finset E) :
    barycentricVertex σ = σ.centroid ℝ id := rfl

theorem barycentricVertex_mem_openSimplex {K : SimplicialComplex ℝ E} {σ : Finset E}
    (hσ : σ ∈ K.faces) : barycentricVertex σ ∈ openSimplex σ :=
  centroid_mem_openSimplex hσ

theorem barycentricVertex_injOn (K : SimplicialComplex ℝ E) :
    Set.InjOn barycentricVertex K.faces := fun _ hσ₁ _ hσ₂ h ↦
  eq_of_mem_intrinsicInterior hσ₁ hσ₂ (centroid_mem_openSimplex hσ₁)
    (by rw [← barycentricVertex_def, h, barycentricVertex_def]; exact centroid_mem_openSimplex hσ₂)

private lemma centroid_eq_inv_card_smul_sum {s : Finset E} (hs : s.Nonempty) :
    s.centroid ℝ id = (s.card : ℝ)⁻¹ • ∑ v ∈ s, v := by
  rw [Finset.centroid_def, Finset.affineCombination_eq_linear_combination s id _
    (Finset.sum_centroidWeights_eq_one_of_nonempty ℝ s hs)]
  simp_rw [Finset.centroidWeights_apply, id_eq]
  rw [← Finset.smul_sum]

private lemma affineIndependent_univ_eq_zero {ι : Type*} [Fintype ι] {p : ι → E}
    (hp : AffineIndependent ℝ p) (w : ι → ℝ)
    (hsum : ∑ i : ι, w i = 0) (hcomb : ∑ i : ι, w i • p i = 0) (i : ι) : w i = 0 :=
  (affineIndependent_iff.mp hp) Finset.univ w hsum hcomb i (Finset.mem_univ i)

private lemma exists_max_of_chain {K : SimplicialComplex ℝ E} {C : Finset K.faces}
    (hC : C.Nonempty) (hchain : ∀ σ₁ ∈ C, ∀ σ₂ ∈ C, σ₁.1 ⊆ σ₂.1 ∨ σ₂.1 ⊆ σ₁.1) :
    ∃ σmax ∈ C, ∀ σ ∈ C, σ.1 ⊆ σmax.1 := by
  classical
  induction C using Finset.induction_on with
  | empty => exact absurd hC Finset.not_nonempty_empty
  | @insert a s ha ih =>
    rcases s.eq_empty_or_nonempty with rfl | hs
    · exact ⟨a, Finset.mem_singleton_self a, fun σ hσ ↦ by rw [Finset.mem_singleton.mp hσ]⟩
    · obtain ⟨m, hm, hmax⟩ := ih hs fun σ₁ h₁ σ₂ h₂ ↦
        hchain σ₁ (Finset.mem_insert_of_mem h₁) σ₂ (Finset.mem_insert_of_mem h₂)
      rcases hchain a (Finset.mem_insert_self a s) m (Finset.mem_insert_of_mem hm) with
        ham | hma
      · refine ⟨m, Finset.mem_insert_of_mem hm, fun σ hσ ↦ ?_⟩
        rcases Finset.mem_insert.mp hσ with rfl | hσs
        · exact ham
        · exact hmax σ hσs
      · refine ⟨a, Finset.mem_insert_self a s, fun σ hσ ↦ ?_⟩
        rcases Finset.mem_insert.mp hσ with rfl | hσs
        · exact Finset.Subset.rfl
        · exact (hmax σ hσs).trans hma

private noncomputable def chainWeights {K : SimplicialComplex ℝ E} (C : Finset K.faces)
    (a : K.faces → ℝ) (v : E) : ℝ := by
  classical
  exact ∑ σ ∈ C, a σ * if v ∈ σ.1 then (σ.1.card : ℝ)⁻¹ else 0

private lemma sum_chainWeights {K : SimplicialComplex ℝ E} {C : Finset K.faces}
    {σmax : Finset E} (hsub : ∀ σ ∈ C, σ.1 ⊆ σmax) (a : K.faces → ℝ) :
    ∑ v ∈ σmax, chainWeights C a v = ∑ σ ∈ C, a σ := by
  classical
  simp only [chainWeights]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ hσ ↦ ?_
  rw [← Finset.mul_sum]
  have h1 : (∑ v ∈ σmax, if v ∈ σ.1 then (σ.1.card : ℝ)⁻¹ else (0 : ℝ)) = 1 := by
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter,
      Finset.inter_eq_right.mpr (hsub σ hσ), Finset.sum_const, nsmul_eq_mul]
    have hpos : (σ.1.card : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Finset.card_pos.mpr (K.nonempty_of_mem_faces σ.2)).ne'
    exact mul_inv_cancel₀ hpos
  rw [h1, mul_one]

private lemma sum_chainWeights_smul {K : SimplicialComplex ℝ E} {C : Finset K.faces}
    {σmax : Finset E} (hsub : ∀ σ ∈ C, σ.1 ⊆ σmax) (a : K.faces → ℝ) :
    ∑ v ∈ σmax, chainWeights C a v • v = ∑ σ ∈ C, a σ • barycentricVertex σ.1 := by
  classical
  simp only [chainWeights]
  simp_rw [Finset.sum_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ hσ ↦ ?_
  have hterm : ∀ v ∈ σmax,
      (a σ * if v ∈ σ.1 then (σ.1.card : ℝ)⁻¹ else (0 : ℝ)) • v =
        if v ∈ σ.1 then (a σ * (σ.1.card : ℝ)⁻¹) • v else 0 := fun v _ ↦ by
    split_ifs <;> simp
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
    Finset.inter_eq_right.mpr (hsub σ hσ), ← Finset.smul_sum, barycentricVertex_def,
    centroid_eq_inv_card_smul_sum (K.nonempty_of_mem_faces σ.2), smul_smul]

private lemma exists_exposed_vertex {K : SimplicialComplex ℝ E} {C : Finset K.faces}
    (hchain : ∀ σ₁ ∈ C, ∀ σ₂ ∈ C, σ₁.1 ⊆ σ₂.1 ∨ σ₂.1 ⊆ σ₁.1)
    {σmax : K.faces} (_hσmax : σmax ∈ C) (hmax : ∀ σ ∈ C, σ.1 ⊆ σmax.1) :
    ∃ v₀ ∈ σmax.1, ∀ σ ∈ C, v₀ ∈ σ.1 → σ = σmax := by
  classical
  rcases (C.erase σmax).eq_empty_or_nonempty with hemp | hne
  · obtain ⟨v₀, hv₀⟩ := K.nonempty_of_mem_faces σmax.2
    refine ⟨v₀, hv₀, fun σ hσ _ ↦ ?_⟩
    by_contra hne_σ
    exact Finset.notMem_empty σ (hemp ▸ Finset.mem_erase.mpr ⟨hne_σ, hσ⟩)
  · obtain ⟨τ₁, hτ₁, hτ₁_max⟩ := exists_max_of_chain hne fun σ₁ h₁ σ₂ h₂ ↦
      hchain σ₁ (Finset.mem_of_mem_erase h₁) σ₂ (Finset.mem_of_mem_erase h₂)
    have hssub : τ₁.1 ⊂ σmax.1 := Finset.ssubset_iff_subset_ne.mpr
      ⟨hmax τ₁ (Finset.mem_of_mem_erase hτ₁),
        fun h ↦ Finset.ne_of_mem_erase hτ₁ (Subtype.ext h)⟩
    obtain ⟨v₀, hv₀_mem, hv₀_not⟩ := Finset.exists_of_ssubset hssub
    refine ⟨v₀, hv₀_mem, fun σ hσ hv₀σ ↦ ?_⟩
    by_contra hne_σ
    exact hv₀_not (hτ₁_max σ (Finset.mem_erase.mpr ⟨hne_σ, hσ⟩) hv₀σ)

private lemma barycentric_chain_affineIndependent {K : SimplicialComplex ℝ E}
    {C : Finset K.faces} (hchain : ∀ σ₁ ∈ C, ∀ σ₂ ∈ C, σ₁.1 ⊆ σ₂.1 ∨ σ₂.1 ⊆ σ₁.1) :
    AffineIndependent ℝ (fun σ : C ↦ barycentricVertex σ.1.1) := by
  classical
  rw [affineIndependent_iff]
  intro s w hw_sum hw_comb
  let a : K.faces → ℝ := fun σ ↦ if h : σ ∈ C then (if ⟨σ, h⟩ ∈ s then w ⟨σ, h⟩ else 0) else 0
  have ha_eq : ∀ σ ∈ s, a σ.1 = w σ := fun σ hσ ↦ by simp [a, σ.2, hσ]
  let C' : Finset K.faces := C.filter (fun σ ↦ a σ ≠ 0)
  have hC'sub : C' ⊆ C := Finset.filter_subset _ C
  rcases C'.eq_empty_or_nonempty with hemp | hne
  · intro σ hσ
    by_contra hne_w
    have hmem : σ.1 ∈ C' := Finset.mem_filter.mpr ⟨σ.2, (ha_eq σ hσ).symm ▸ hne_w⟩
    exact Finset.notMem_empty σ.1 (hemp ▸ hmem)
  · exfalso
    have hchain' : ∀ σ₁ ∈ C', ∀ σ₂ ∈ C', σ₁.1 ⊆ σ₂.1 ∨ σ₂.1 ⊆ σ₁.1 :=
      fun σ₁ h₁ σ₂ h₂ ↦ hchain σ₁ (hC'sub h₁) σ₂ (hC'sub h₂)
    obtain ⟨σmax, hσmax, hmax⟩ := exists_max_of_chain hne hchain'
    have hsum_C : ∑ σ ∈ C, a σ = ∑ σ ∈ s, w σ := by
      rw [← Finset.sum_coe_sort C a]
      rw [← Finset.sum_subset (Finset.subset_univ s) (fun σ _ hnot ↦ by simp [a, σ.2, hnot])]
      exact Finset.sum_congr rfl fun σ hσ ↦ ha_eq σ hσ
    have hcomb_C : ∑ σ ∈ C, a σ • barycentricVertex σ.1 =
      ∑ σ ∈ s, w σ • barycentricVertex σ.1.1 := by
      rw [← Finset.sum_coe_sort C (fun σ ↦ a σ • barycentricVertex σ.1)]
      rw [← Finset.sum_subset (Finset.subset_univ s) (fun σ _ hnot ↦ by simp [a, σ.2, hnot])]
      exact Finset.sum_congr rfl fun σ hσ ↦ by rw [ha_eq σ hσ]
    have hsum_a : ∑ σ ∈ C', a σ = 0 := by
      have h1 : ∑ σ ∈ C', a σ = ∑ σ ∈ C, a σ :=
        Finset.sum_subset hC'sub fun σ hσ hnot ↦ by
          by_contra hne0
          exact hnot (Finset.mem_filter.mpr ⟨hσ, hne0⟩)
      exact h1.trans (hsum_C.trans hw_sum)
    have hcomb_a : ∑ σ ∈ C', a σ • barycentricVertex σ.1 = 0 := by
      have h1 : ∑ σ ∈ C', a σ • barycentricVertex σ.1 = ∑ σ ∈ C, a σ • barycentricVertex σ.1 :=
        Finset.sum_subset hC'sub fun σ hσ hnot ↦ by
          have ha0 : a σ = 0 := by
            by_contra hne0
            exact hnot (Finset.mem_filter.mpr ⟨hσ, hne0⟩)
          rw [ha0, zero_smul]
      exact h1.trans (hcomb_C.trans hw_comb)
    have hcw_zero : ∀ v ∈ σmax.1, chainWeights C' a v = 0 := fun v hv ↦
      affineIndependent_univ_eq_zero (K.indep σmax.2) (fun u : σmax.1 ↦ chainWeights C' a u.1)
        (by
          rw [Finset.sum_coe_sort σmax.1 (chainWeights C' a)]
          exact (sum_chainWeights hmax a).trans hsum_a)
        (by
          rw [Finset.sum_coe_sort σmax.1 (fun u ↦ chainWeights C' a u • u)]
          exact (sum_chainWeights_smul hmax a).trans hcomb_a)
        ⟨v, hv⟩
    obtain ⟨v₀, hv₀, hexp⟩ := exists_exposed_vertex hchain' hσmax hmax
    have hval : chainWeights C' a v₀ = a σmax * (σmax.1.card : ℝ)⁻¹ := by
      dsimp only [chainWeights]
      rw [Finset.sum_eq_single σmax]
      · simp [hv₀]
      · intro σ hσ hne_σ
        have hnot : v₀ ∉ σ.1 := fun hmem ↦ hne_σ (hexp σ hσ hmem)
        simp [hnot]
      · exact fun h ↦ (h hσmax).elim
    rw [hcw_zero v₀ hv₀] at hval
    have ha_max_ne : a σmax ≠ 0 := (Finset.mem_filter.mp hσmax).2
    have hcard_ne : (σmax.1.card : ℝ)⁻¹ ≠ 0 :=
      inv_ne_zero (Nat.cast_ne_zero.mpr (Finset.card_pos.mpr
        (K.nonempty_of_mem_faces σmax.2)).ne')
    exact mul_ne_zero ha_max_ne hcard_ne hval.symm

private lemma smul_sum_chain_mem_openSimplex {K : SimplicialComplex ℝ E}
    {C : Finset K.faces} (hC : C.Nonempty)
    (hchain : ∀ σ₁ ∈ C, ∀ σ₂ ∈ C, σ₁.1 ⊆ σ₂.1 ∨ σ₂.1 ⊆ σ₁.1)
    {a : K.faces → ℝ} (ha : ∀ σ ∈ C, 0 < a σ) :
    ∃ σmax ∈ C, (∀ σ ∈ C, σ.1 ⊆ σmax.1) ∧
      (∑ σ ∈ C, a σ)⁻¹ • (∑ σ ∈ C, a σ • barycentricVertex σ.1) ∈ openSimplex σmax.1 := by
  classical
  obtain ⟨σmax, hσmax, hmax⟩ := exists_max_of_chain hC hchain
  set S : ℝ := ∑ σ ∈ C, a σ
  have hS_pos : 0 < S :=
    lt_of_lt_of_le (ha σmax hσmax) (Finset.single_le_sum (fun ρ hρ ↦ (ha ρ hρ).le) hσmax)
  have hsum_w : ∑ v : σmax.1, S⁻¹ * chainWeights C a v.1 = 1 := by
    rw [← Finset.mul_sum, Finset.sum_coe_sort σmax.1 (chainWeights C a),
      sum_chainWeights hmax a, inv_mul_cancel₀ hS_pos.ne']
  refine ⟨σmax, hσmax, hmax, (mem_openSimplex_iff σmax.2).mpr
    ⟨fun v ↦ S⁻¹ * chainWeights C a v.1, fun v ↦ ?_, hsum_w, ?_⟩⟩
  · have hcw_ge : a σmax * (σmax.1.card : ℝ)⁻¹ ≤ chainWeights C a v.1 := by
      dsimp only [chainWeights]
      have hle := Finset.single_le_sum (s := C) (f := fun τ ↦ a τ *
        if v.1 ∈ τ.1 then (τ.1.card : ℝ)⁻¹ else 0)
        (fun τ hτ ↦ mul_nonneg (ha τ hτ).le (by split_ifs <;> positivity)) hσmax
      simpa [v.2] using hle
    have hcard_pos : (0 : ℝ) < (σmax.1.card : ℝ)⁻¹ :=
      inv_pos.mpr (Nat.cast_pos.mpr (Finset.card_pos.mpr (K.nonempty_of_mem_faces σmax.2)))
    exact mul_pos (inv_pos.mpr hS_pos)
      (lt_of_lt_of_le (mul_pos (ha σmax hσmax) hcard_pos) hcw_ge)
  · rw [Finset.affineCombination_eq_linear_combination Finset.univ ((↑) : σmax.1 → E) _ hsum_w]
    simp_rw [mul_smul, ← Finset.smul_sum]
    rw [Finset.sum_coe_sort σmax.1 (fun v ↦ chainWeights C a v • v),
      sum_chainWeights_smul hmax a]

private lemma coeff_max_le_of_chainWeights_eq {K : SimplicialComplex ℝ E}
    {C₁ C₂ : Finset K.faces} (hc₁ : ∀ σ₁ ∈ C₁, ∀ σ₂ ∈ C₁, σ₁.1 ⊆ σ₂.1 ∨ σ₂.1 ⊆ σ₁.1)
    {σmax : K.faces} (hσ₁ : σmax ∈ C₁) (hmax₁ : ∀ τ ∈ C₁, τ.1 ⊆ σmax.1)
    (hσ₂ : σmax ∈ C₂) {a₁ a₂ : K.faces → ℝ} (ha₂ : ∀ τ ∈ C₂, 0 < a₂ τ)
    (hcw : ∀ v ∈ σmax.1, chainWeights C₁ a₁ v = chainWeights C₂ a₂ v) :
    a₂ σmax ≤ a₁ σmax := by
  classical
  have hcard_inv_pos : (0 : ℝ) < (σmax.1.card : ℝ)⁻¹ :=
    inv_pos.mpr (Nat.cast_pos.mpr (Finset.card_pos.mpr (K.nonempty_of_mem_faces σmax.2)))
  refine le_of_mul_le_mul_right ?_ hcard_inv_pos
  obtain ⟨v₁, hv₁, hexp₁⟩ := exists_exposed_vertex hc₁ hσ₁ hmax₁
  have h1 : chainWeights C₁ a₁ v₁ = a₁ σmax * (σmax.1.card : ℝ)⁻¹ := by
    dsimp only [chainWeights]
    rw [Finset.sum_eq_single σmax]
    · simp [hv₁]
    · intro τ hτ hne_τ
      have hnot : v₁ ∉ τ.1 := fun hmem ↦ hne_τ (hexp₁ τ hτ hmem)
      simp [hnot]
    · exact fun h ↦ (h hσ₁).elim
  have h2 : a₂ σmax * (σmax.1.card : ℝ)⁻¹ ≤ chainWeights C₂ a₂ v₁ := by
    dsimp only [chainWeights]
    have hle := Finset.single_le_sum (s := C₂) (f := fun τ ↦ a₂ τ *
      if v₁ ∈ τ.1 then (τ.1.card : ℝ)⁻¹ else 0)
      (fun τ hτ ↦ mul_nonneg (ha₂ τ hτ).le (by split_ifs <;> positivity)) hσ₂
    simpa [hv₁] using hle
  linarith [hcw v₁ hv₁]

private lemma barycentric_chain_support_eq {K : SimplicialComplex ℝ E} :
    ∀ (n : ℕ) {C₁ C₂ : Finset K.faces}, C₁.card + C₂.card ≤ n →
      (∀ σ₁ ∈ C₁, ∀ σ₂ ∈ C₁, σ₁.1 ⊆ σ₂.1 ∨ σ₂.1 ⊆ σ₁.1) →
      (∀ σ₁ ∈ C₂, ∀ σ₂ ∈ C₂, σ₁.1 ⊆ σ₂.1 ∨ σ₂.1 ⊆ σ₁.1) →
      ∀ (a₁ a₂ : K.faces → ℝ), (∀ σ ∈ C₁, 0 < a₁ σ) → (∀ σ ∈ C₂, 0 < a₂ σ) →
      ∑ σ ∈ C₁, a₁ σ = ∑ σ ∈ C₂, a₂ σ →
      ∑ σ ∈ C₁, a₁ σ • barycentricVertex σ.1 = ∑ σ ∈ C₂, a₂ σ • barycentricVertex σ.1 →
      C₁ = C₂ := by
  classical
  intro n
  induction n with
  | zero =>
    intro C₁ C₂ hcard _ _ _ _ _ _ _ _
    obtain rfl : C₁ = ∅ := Finset.card_eq_zero.mp (by omega)
    obtain rfl : C₂ = ∅ := Finset.card_eq_zero.mp (by omega)
    rfl
  | succ n ih =>
    intro C₁ C₂ hcard hc₁ hc₂ a₁ a₂ ha₁ ha₂ hsum hcomb
    rcases C₁.eq_empty_or_nonempty with rfl | hne₁
    · rcases C₂.eq_empty_or_nonempty with rfl | ⟨τ, hτ⟩
      · rfl
      · exfalso
        have hle : a₂ τ ≤ ∑ ρ ∈ C₂, a₂ ρ :=
          Finset.single_le_sum (fun ρ hρ ↦ (ha₂ ρ hρ).le) hτ
        linarith [ha₂ τ hτ, show ∑ ρ ∈ C₂, a₂ ρ = 0 by simpa using hsum.symm]
    · rcases C₂.eq_empty_or_nonempty with rfl | hne₂
      · obtain ⟨τ, hτ⟩ := hne₁
        exfalso
        have hle : a₁ τ ≤ ∑ ρ ∈ C₁, a₁ ρ :=
          Finset.single_le_sum (fun ρ hρ ↦ (ha₁ ρ hρ).le) hτ
        linarith [ha₁ τ hτ, show ∑ ρ ∈ C₁, a₁ ρ = 0 by simpa using hsum]
      · obtain ⟨σ₁, hσ₁, hmax₁, hy₁⟩ := smul_sum_chain_mem_openSimplex hne₁ hc₁ ha₁
        obtain ⟨σ₂, hσ₂, hmax₂, hy₂⟩ := smul_sum_chain_mem_openSimplex hne₂ hc₂ ha₂
        have hσeq : σ₁ = σ₂ := Subtype.ext (eq_of_mem_intrinsicInterior σ₁.2 σ₂.2 hy₁
          (hsum ▸ hcomb ▸ hy₂))
        subst hσeq
        have hcw_eq : ∀ v ∈ σ₁.1, chainWeights C₁ a₁ v = chainWeights C₂ a₂ v := fun v hv ↦
          sub_eq_zero.mp (affineIndependent_univ_eq_zero (K.indep σ₁.2)
            (fun u : σ₁.1 ↦ chainWeights C₁ a₁ u.1 - chainWeights C₂ a₂ u.1)
            (by
              simp only [Finset.sum_sub_distrib, Finset.sum_coe_sort]
              rw [sum_chainWeights hmax₁ a₁, sum_chainWeights hmax₂ a₂, hsum, sub_self])
            (by
              simp only [sub_smul, Finset.sum_sub_distrib]
              rw [Finset.sum_coe_sort σ₁.1 (fun u ↦ chainWeights C₁ a₁ u • u),
                Finset.sum_coe_sort σ₁.1 (fun u ↦ chainWeights C₂ a₂ u • u),
                sum_chainWeights_smul hmax₁ a₁, sum_chainWeights_smul hmax₂ a₂, hcomb, sub_self])
            ⟨v, hv⟩)
        have ha_eq_max : a₁ σ₁ = a₂ σ₁ := le_antisymm
          (coeff_max_le_of_chainWeights_eq hc₂ hσ₂ hmax₂ hσ₁ ha₁
            (fun v hv ↦ (hcw_eq v hv).symm))
          (coeff_max_le_of_chainWeights_eq hc₁ hσ₁ hmax₁ hσ₂ ha₂ hcw_eq)
        have hcard_erase : (C₁.erase σ₁).card + (C₂.erase σ₁).card ≤ n := by
          rw [Finset.card_erase_of_mem hσ₁, Finset.card_erase_of_mem hσ₂]
          omega
        have hsum_erase : ∑ τ ∈ C₁.erase σ₁, a₁ τ = ∑ τ ∈ C₂.erase σ₁, a₂ τ := by
          have h1 := Finset.add_sum_erase C₁ a₁ hσ₁
          have h2 := Finset.add_sum_erase C₂ a₂ hσ₂
          linarith
        have hcomb_erase :
            ∑ τ ∈ C₁.erase σ₁, a₁ τ • barycentricVertex τ.1 =
              ∑ τ ∈ C₂.erase σ₁, a₂ τ • barycentricVertex τ.1 := by
          have h1 := Finset.add_sum_erase C₁ (fun τ ↦ a₁ τ • barycentricVertex τ.1) hσ₁
          have h2 := Finset.add_sum_erase C₂ (fun τ ↦ a₂ τ • barycentricVertex τ.1) hσ₂
          rw [ha_eq_max] at h1
          exact add_left_cancel (h1.trans (hcomb.trans h2.symm))
        have herase := ih hcard_erase
          (fun τ₁ h₁ τ₂ h₂ ↦ hc₁ τ₁ (Finset.mem_of_mem_erase h₁) τ₂ (Finset.mem_of_mem_erase h₂))
          (fun τ₁ h₁ τ₂ h₂ ↦ hc₂ τ₁ (Finset.mem_of_mem_erase h₁) τ₂ (Finset.mem_of_mem_erase h₂))
          a₁ a₂ (fun τ hτ ↦ ha₁ τ (Finset.mem_of_mem_erase hτ))
          (fun τ hτ ↦ ha₂ τ (Finset.mem_of_mem_erase hτ)) hsum_erase hcomb_erase
        rw [← Finset.insert_erase hσ₁, ← Finset.insert_erase hσ₂, herase]

private lemma barycentricSubdivision_inter_subset [DecidableEq E] {K : SimplicialComplex ℝ E}
    {τ₁ τ₂ : Finset E}
    (hτ₁ : ∃ C : Finset K.faces, C.Nonempty ∧
      (∀ σ₁ ∈ C, ∀ σ₂ ∈ C, σ₁.1 ⊆ σ₂.1 ∨ σ₂.1 ⊆ σ₁.1) ∧
      C.map ⟨fun σ : K.faces ↦ barycentricVertex σ.1,
        fun _ _ h ↦ Subtype.ext (K.barycentricVertex_injOn (Subtype.property _)
          (Subtype.property _) h)⟩ = τ₁)
    (hτ₂ : ∃ C : Finset K.faces, C.Nonempty ∧
      (∀ σ₁ ∈ C, ∀ σ₂ ∈ C, σ₁.1 ⊆ σ₂.1 ∨ σ₂.1 ⊆ σ₁.1) ∧
      C.map ⟨fun σ : K.faces ↦ barycentricVertex σ.1,
        fun _ _ h ↦ Subtype.ext (K.barycentricVertex_injOn (Subtype.property _)
          (Subtype.property _) h)⟩ = τ₂) :
    convexHull ℝ (τ₁ : Set E) ∩ convexHull ℝ (τ₂ : Set E) ⊆
      convexHull ℝ ((τ₁ ∩ τ₂ : Finset E) : Set E) := by
  classical
  rintro x ⟨hx₁, hx₂⟩
  obtain ⟨C₁, _, hc₁, rfl⟩ := hτ₁
  obtain ⟨C₂, _, hc₂, rfl⟩ := hτ₂
  simp only [Finset.map_eq_image] at hx₁ hx₂ ⊢
  obtain ⟨w₁, hw₁₀, hw₁₁, hwx₁⟩ := Finset.mem_convexHull'.mp hx₁
  obtain ⟨w₂, hw₂₀, hw₂₁, hwx₂⟩ := Finset.mem_convexHull'.mp hx₂
  let a₁ : K.faces → ℝ := fun σ ↦ w₁ (barycentricVertex σ.1)
  let a₂ : K.faces → ℝ := fun σ ↦ w₂ (barycentricVertex σ.1)
  let C₁' : Finset K.faces := C₁.filter (fun σ ↦ a₁ σ ≠ 0)
  let C₂' : Finset K.faces := C₂.filter (fun σ ↦ a₂ σ ≠ 0)
  have hinj : ∀ σ₁ ∈ C₁, ∀ σ₂ ∈ C₁, barycentricVertex σ₁.1 = barycentricVertex σ₂.1 → σ₁ = σ₂ :=
    fun σ₁ _ σ₂ _ h ↦ Subtype.ext (K.barycentricVertex_injOn σ₁.2 σ₂.2 h)
  have hinj₂ : ∀ σ₁ ∈ C₂, ∀ σ₂ ∈ C₂, barycentricVertex σ₁.1 = barycentricVertex σ₂.1 → σ₁ = σ₂ :=
    fun σ₁ _ σ₂ _ h ↦ Subtype.ext (K.barycentricVertex_injOn σ₁.2 σ₂.2 h)
  have hsum₁ : ∑ σ ∈ C₁', a₁ σ = 1 := by
    rw [Finset.sum_filter_of_ne (fun σ _ hne ↦ hne), ← Finset.sum_image hinj]
    exact hw₁₁
  have hsum₂ : ∑ σ ∈ C₂', a₂ σ = 1 := by
    rw [Finset.sum_filter_of_ne (fun σ _ hne ↦ hne), ← Finset.sum_image hinj₂]
    exact hw₂₁
  have hcomb₁ : ∑ σ ∈ C₁', a₁ σ • barycentricVertex σ.1 = x := by
    rw [Finset.sum_filter_of_ne (p := fun σ ↦ a₁ σ ≠ 0)
      (fun σ _ hsmul h0 ↦ hsmul (by rw [h0, zero_smul]))]
    exact (Finset.sum_image (f := fun y ↦ w₁ y • y) hinj).symm.trans hwx₁
  have hcomb₂ : ∑ σ ∈ C₂', a₂ σ • barycentricVertex σ.1 = x := by
    rw [Finset.sum_filter_of_ne (p := fun σ ↦ a₂ σ ≠ 0)
      (fun σ _ hsmul h0 ↦ hsmul (by rw [h0, zero_smul]))]
    exact (Finset.sum_image (f := fun y ↦ w₂ y • y) hinj₂).symm.trans hwx₂
  have hCeq : C₁' = C₂' := barycentric_chain_support_eq (C₁'.card + C₂'.card) le_rfl
    (fun σ₁ h₁ σ₂ h₂ ↦ hc₁ σ₁ (Finset.filter_subset _ C₁ h₁) σ₂ (Finset.filter_subset _ C₁ h₂))
    (fun σ₁ h₁ σ₂ h₂ ↦ hc₂ σ₁ (Finset.filter_subset _ C₂ h₁) σ₂ (Finset.filter_subset _ C₂ h₂))
    a₁ a₂
    (fun σ hσ ↦ lt_of_le_of_ne (hw₁₀ _ (Finset.mem_image_of_mem _ (Finset.filter_subset _ C₁ hσ)))
      (Finset.mem_filter.mp hσ).2.symm)
    (fun σ hσ ↦ lt_of_le_of_ne (hw₂₀ _ (Finset.mem_image_of_mem _ (Finset.filter_subset _ C₂ hσ)))
      (Finset.mem_filter.mp hσ).2.symm)
    (hsum₁.trans hsum₂.symm) (hcomb₁.trans hcomb₂.symm)
  let τ' : Finset E := C₁'.image (fun σ ↦ barycentricVertex σ.1)
  have hτ'_sub : τ' ⊆ C₁.image (fun σ ↦ barycentricVertex σ.1) ∩
      C₂.image (fun σ ↦ barycentricVertex σ.1) := by
    intro y hy
    obtain ⟨σ, hσ₁', rfl⟩ := Finset.mem_image.mp hy
    have hσ₂' : σ ∈ C₂' := hCeq ▸ hσ₁'
    exact Finset.mem_inter.mpr
      ⟨Finset.mem_image_of_mem _ (Finset.filter_subset _ C₁ hσ₁'),
       Finset.mem_image_of_mem _ (Finset.filter_subset _ C₂ hσ₂')⟩
  have hinj' : ∀ σ₁ ∈ C₁', ∀ σ₂ ∈ C₁', barycentricVertex σ₁.1 = barycentricVertex σ₂.1 → σ₁ = σ₂ :=
    fun σ₁ h₁ σ₂ h₂ ↦ hinj σ₁ (Finset.filter_subset _ C₁ h₁) σ₂ (Finset.filter_subset _ C₁ h₂)
  refine convexHull_mono (Finset.coe_subset.mpr hτ'_sub) (Finset.mem_convexHull'.mpr
    ⟨w₁, fun y hy ↦ ?_, ?_, ?_⟩)
  · obtain ⟨σ, hσ, rfl⟩ := Finset.mem_image.mp hy
    exact hw₁₀ _ (Finset.mem_image_of_mem _ (Finset.filter_subset _ C₁ hσ))
  · rw [Finset.sum_image hinj']
    exact hsum₁
  · exact (Finset.sum_image (f := fun y ↦ w₁ y • y) hinj').trans hcomb₁

/-- The barycentric subdivision of a geometric simplicial complex `K : SimplicialComplex ℝ E`.
Its simplices are the sets of centroids of nonempty chains of faces of `K`. -/
@[expose] noncomputable def barycentricSubdivision (K : SimplicialComplex ℝ E) :
    SimplicialComplex ℝ E where
  faces := {τ : Finset E | ∃ C : Finset K.faces, C.Nonempty ∧
    (∀ σ₁ ∈ C, ∀ σ₂ ∈ C, σ₁.1 ⊆ σ₂.1 ∨ σ₂.1 ⊆ σ₁.1) ∧
    C.map ⟨fun σ : K.faces ↦ barycentricVertex σ.1,
      fun _ _ h ↦ Subtype.ext (K.barycentricVertex_injOn (Subtype.property _)
        (Subtype.property _) h)⟩ = τ}
  isRelLowerSet_faces := by
    classical
    let emb : K.faces ↪ E := ⟨fun σ : K.faces ↦ barycentricVertex σ.1,
      fun _ _ h ↦ Subtype.ext (K.barycentricVertex_injOn (Subtype.property _)
        (Subtype.property _) h)⟩
    rintro τ ⟨C, hC, hchain, rfl⟩
    refine ⟨Finset.Nonempty.map (f := emb) hC, fun τ' hsub hne ↦ ?_⟩
    let C' : Finset K.faces := C.filter (fun σ ↦ emb σ ∈ τ')
    refine ⟨C', ?_, fun σ₁ h₁ σ₂ h₂ ↦
      hchain σ₁ (Finset.filter_subset _ C h₁) σ₂ (Finset.filter_subset _ C h₂), ?_⟩
    · obtain ⟨y, hy⟩ := hne
      obtain ⟨σ, hσ, rfl⟩ := Finset.mem_map.mp (hsub hy)
      exact ⟨σ, Finset.mem_filter.mpr ⟨hσ, hy⟩⟩
    · ext y
      simp only [Finset.mem_map, Finset.mem_filter, C']
      exact ⟨fun ⟨σ, ⟨_, hyτ'⟩, hy⟩ ↦ hy ▸ hyτ', fun hyτ' ↦
        let ⟨σ, hσ, hy⟩ := Finset.mem_map.mp (hsub hyτ')
        ⟨σ, ⟨hσ, hy.symm ▸ hyτ'⟩, hy⟩⟩
  indep := by
    classical
    rintro τ ⟨C, _, hchain, rfl⟩
    have hind := barycentric_chain_affineIndependent hchain
    let emb : K.faces ↪ E := ⟨fun σ : K.faces ↦ barycentricVertex σ.1,
      fun _ _ h ↦ Subtype.ext (K.barycentricVertex_injOn (Subtype.property _)
        (Subtype.property _) h)⟩
    let φ : ↥(C.map emb) ↪ C :=
      ⟨fun y ↦ ⟨Classical.choose (Finset.mem_map.mp y.2),
        (Classical.choose_spec (Finset.mem_map.mp y.2)).1⟩,
       fun y₁ y₂ h ↦ Subtype.ext
         ((Classical.choose_spec (Finset.mem_map.mp y₁.2)).2.symm.trans
           ((congrArg (fun σ : C ↦ barycentricVertex σ.1.1) h).trans
             (Classical.choose_spec (Finset.mem_map.mp y₂.2)).2))⟩
    have hind' := hind.comp_embedding φ
    convert hind' using 1
    ext y
    exact (Classical.choose_spec (Finset.mem_map.mp y.2)).2.symm
  inter_subset_convexHull := by
    classical
    intro τ₁ τ₂ hτ₁ hτ₂
    simpa only [Finset.coe_inter] using barycentricSubdivision_inter_subset hτ₁ hτ₂

theorem barycentricSubdivision_def [DecidableEq E] (K : SimplicialComplex ℝ E) :
    K.barycentricSubdivision.faces = {τ : Finset E | ∃ C : Finset K.faces, C.Nonempty ∧
      (∀ σ₁ ∈ C, ∀ σ₂ ∈ C, σ₁.1 ⊆ σ₂.1 ∨ σ₂.1 ⊆ σ₁.1) ∧
      C.image (fun σ ↦ σ.1.centroid ℝ id) = τ} := by
  ext τ
  change (∃ C : Finset K.faces, C.Nonempty ∧
    (∀ σ₁ ∈ C, ∀ σ₂ ∈ C, σ₁.1 ⊆ σ₂.1 ∨ σ₂.1 ⊆ σ₁.1) ∧
    C.map ⟨fun σ : K.faces ↦ barycentricVertex σ.1,
      fun _ _ h ↦ Subtype.ext (K.barycentricVertex_injOn (Subtype.property _)
        (Subtype.property _) h)⟩ = τ) ↔ _
  simp only [barycentricVertex_def, Finset.map_eq_image]
  rfl

@[simp] theorem mem_barycentricSubdivision_iff [DecidableEq E] {K : SimplicialComplex ℝ E}
    {τ : Finset E} :
    τ ∈ K.barycentricSubdivision.faces ↔ ∃ C : Finset K.faces, C.Nonempty ∧
      (∀ σ₁ ∈ C, ∀ σ₂ ∈ C, σ₁.1 ⊆ σ₂.1 ∨ σ₂.1 ⊆ σ₁.1) ∧
      C.image (fun σ ↦ σ.1.centroid ℝ id) = τ := by
  rw [barycentricSubdivision_def]; rfl

private lemma sum_range_ite_sub (f : ℕ → ℝ) (j k : ℕ) (hjk : j < k) (hk : f k = 0) :
    ∑ m ∈ Finset.range k, (if j ≤ m then f m - f (m + 1) else 0) = f j := by
  induction k generalizing f with
  | zero => omega
  | succ k ih =>
    rw [Finset.sum_range_succ]
    rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hjk) with rfl | hlt
    · have hzero : ∀ m ∈ Finset.range j, (if j ≤ m then f m - f (m + 1) else 0) = 0 :=
        fun m hm ↦ ite_eq_right_iff.mpr fun h ↦ absurd h (not_le_of_gt (Finset.mem_range.mp hm))
      rw [Finset.sum_eq_zero hzero, zero_add, ite_eq_left_iff.mpr (fun h ↦ absurd le_rfl h), hk,
        sub_zero]
    · have h1 : ∑ m ∈ Finset.range k, (if j ≤ m then f m - f (m + 1) else 0) = f j - f k := by
        simpa [sub_sub_sub_cancel_right] using ih (fun m ↦ f m - f k) hlt (sub_self (f k))
      rw [h1, ite_eq_left_iff.mpr (fun h ↦ absurd hlt.le h), hk]
      ring

private lemma sum_fin_sub_smul_Iic {M : Type*} [AddCommGroup M] [Module ℝ M]
    (k : ℕ) (fext : ℕ → ℝ) (hfext_k : fext k = 0) (g : Fin k → M) :
    ∑ i : Fin k, (fext i.1 - fext (i.1 + 1)) • (∑ j ∈ Finset.Iic i, g j) =
      ∑ j : Fin k, fext j.1 • g j := by
  have hIic : ∀ i : Fin k,
      (fext i.1 - fext (i.1 + 1)) • (∑ j ∈ Finset.Iic i, g j) =
        ∑ j : Fin k, if j ≤ i then (fext i.1 - fext (i.1 + 1)) • g j else 0 := fun i ↦ by
    rw [Finset.smul_sum, ← Finset.sum_filter]
    congr 1
    ext j
    simp
  simp_rw [hIic]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hite : ∀ i : Fin k,
      (if j ≤ i then (fext i.1 - fext (i.1 + 1)) • g j else 0) =
        (if j ≤ i then fext i.1 - fext (i.1 + 1) else 0) • g j := fun i ↦ by
    split_ifs <;> simp
  rw [Finset.sum_congr rfl (fun i _ ↦ hite i), ← Finset.sum_smul]
  congr 1
  have hle_iff : ∀ i : Fin k, (j ≤ i) ↔ (j.1 ≤ i.1) := fun _ ↦ Fin.le_def
  simp_rw [hle_iff]
  rw [Fin.sum_univ_eq_sum_range (fun m ↦ if j.1 ≤ m then fext m - fext (m + 1) else 0)]
  exact sum_range_ite_sub fext j.1 k j.2 hfext_k

theorem barycentricSubdivision_space_eq (K : SimplicialComplex ℝ E) :
    (K.barycentricSubdivision).space = K.space := by
  classical
  apply Set.Subset.antisymm
  · intro x hx
    obtain ⟨τ, ⟨C, hC, hchain, rfl⟩, hxτ⟩ := (K.barycentricSubdivision).mem_space_iff.mp hx
    obtain ⟨σmax, _, hmax⟩ := exists_max_of_chain hC hchain
    refine convexHull_subset_space σmax.2 (convexHull_min (fun y hy ↦ ?_)
      (convex_convexHull ℝ (σmax.1 : Set E)) hxτ)
    obtain ⟨σ, hσ, rfl⟩ := Finset.mem_map.mp hy
    exact convexHull_mono (Finset.coe_subset.mpr (hmax σ hσ))
      (Finset.centroid_mem_convexHull σ.1 (K.nonempty_of_mem_faces σ.2))
  · intro x hx
    obtain ⟨σ, hσ, hxσ⟩ := (K.mem_space_iff_exists_openSimplex x).mp hx
    obtain ⟨w, hw₀, hw₁, hwx⟩ := (mem_openSimplex_iff hσ).mp hxσ
    set k : ℕ := σ.card
    have hk_pos : 0 < k := Finset.card_pos.mpr (K.nonempty_of_mem_faces hσ)
    let e₀ : Fin k ≃ σ := (Fintype.equivFinOfCardEq (Fintype.card_coe σ)).symm
    let p : Equiv.Perm (Fin k) := Tuple.sort (fun i : Fin k ↦ OrderDual.toDual (w (e₀ i)))
    let e : Fin k ≃ σ := p.trans e₀
    have he_anti : Antitone (fun i : Fin k ↦ w (e i)) :=
      fun _ _ hab ↦ Tuple.monotone_sort (fun i : Fin k ↦ OrderDual.toDual (w (e₀ i))) hab
    let τfin : Fin k → Finset σ := fun i ↦ (Finset.Iic i).image e
    let τ : Fin k → Finset E := fun i ↦ (τfin i).image Subtype.val
    have hτ_sub : ∀ i : Fin k, τ i ⊆ σ := fun i y hy ↦ by
      obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hy
      exact v.2
    have hτ_ne : ∀ i : Fin k, (τ i).Nonempty := fun i ↦
      ⟨(e i).1, Finset.mem_image_of_mem Subtype.val
        (Finset.mem_image_of_mem e (Finset.mem_Iic.mpr le_rfl))⟩
    have hτ_face : ∀ i : Fin k, τ i ∈ K.faces :=
      fun i ↦ K.down_closed hσ (hτ_sub i) (hτ_ne i)
    let F : Fin k → K.faces := fun i ↦ ⟨τ i, hτ_face i⟩
    let C : Finset K.faces := Finset.univ.image F
    have hC_ne : C.Nonempty := ⟨F ⟨0, hk_pos⟩, Finset.mem_image_of_mem F (Finset.mem_univ _)⟩
    have hC_chain : ∀ σ₁ ∈ C, ∀ σ₂ ∈ C, σ₁.1 ⊆ σ₂.1 ∨ σ₂.1 ⊆ σ₁.1 := by
      intro σ₁ h₁ σ₂ h₂
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h₁
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp h₂
      have hmono : Monotone τ := fun a b hab ↦
        Finset.image_subset_image (Finset.image_subset_image (Finset.Iic_subset_Iic.mpr hab))
      rcases le_total i j with hij | hji
      · exact Or.inl (hmono hij)
      · exact Or.inr (hmono hji)
    have hτ_card : ∀ i : Fin k, (τ i).card = i.1 + 1 := fun i ↦ by
      rw [Finset.card_image_of_injective _ Subtype.val_injective,
        Finset.card_image_of_injective _ e.injective, Fin.card_Iic]
    let fext : ℕ → ℝ := fun m ↦ if hm : m < k then w (e ⟨m, hm⟩) else 0
    have hfext_eq : ∀ i : Fin k, fext i.1 = w (e i) := fun i ↦ by simp [fext, i.2]
    have hfext_k : fext k = 0 := by simp [fext]
    let α : Fin k → ℝ := fun i ↦ ((i.1 + 1 : ℕ) : ℝ) * (fext i.1 - fext (i.1 + 1))
    have hα_nonneg : ∀ i : Fin k, 0 ≤ α i := fun i ↦ by
      refine mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr ?_)
      rw [hfext_eq i]
      by_cases hi : i.1 + 1 < k
      · simp only [fext, hi, ↓reduceDIte]
        exact he_anti (Fin.mk_le_mk.mpr (Nat.le_succ i.1))
      · simp only [fext, hi, ↓reduceDIte]
        exact (hw₀ (e i)).le
    have hα_sum : ∑ i : Fin k, α i = 1 := by
      have h1 : ∀ i : Fin k, α i = (fext i.1 - fext (i.1 + 1)) • ∑ _j ∈ Finset.Iic i, (1 : ℝ) := by
        intro i
        rw [Finset.sum_const, Fin.card_Iic, nsmul_eq_mul, mul_one, smul_eq_mul, mul_comm]
      simp_rw [h1]
      rw [sum_fin_sub_smul_Iic k fext hfext_k (fun _ : Fin k ↦ (1 : ℝ))]
      simp_rw [hfext_eq, smul_eq_mul, mul_one]
      exact (Fintype.sum_equiv e (fun j ↦ w (e j)) w fun _ ↦ rfl).trans hw₁
    have hα_comb : ∑ i : Fin k, α i • barycentricVertex (τ i) = x := by
      have h1 : ∀ i : Fin k,
          α i • barycentricVertex (τ i) =
            (fext i.1 - fext (i.1 + 1)) • ∑ j ∈ Finset.Iic i, (e j : E) := fun i ↦ by
        rw [barycentricVertex_def, centroid_eq_inv_card_smul_sum (hτ_ne i), hτ_card i]
        have hpos : ((i.1 + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero i.1)
        have hsum_τ : ∑ y ∈ τ i, y = ∑ j ∈ Finset.Iic i, (e j : E) := by
          rw [Finset.sum_image (fun _ _ _ _ h ↦ Subtype.ext h),
            Finset.sum_image (fun _ _ _ _ h ↦ e.injective h)]
        dsimp only [α]
        rw [hsum_τ, smul_smul]
        congr 1
        field_simp [hpos]
      simp_rw [h1]
      rw [sum_fin_sub_smul_Iic k fext hfext_k (fun j : Fin k ↦ (e j : E))]
      simp_rw [hfext_eq]
      rw [← hwx, Finset.affineCombination_eq_linear_combination _ _ _ hw₁]
      exact Fintype.sum_equiv e (fun j ↦ w (e j) • (e j : E)) (fun v ↦ w v • (v : E))
        fun _ ↦ rfl
    refine convexHull_subset_space (K := K.barycentricSubdivision) ⟨C, hC_ne, hC_chain, rfl⟩ ?_
    let wC : E → ℝ := fun y ↦ ∑ i : Fin k, if barycentricVertex (τ i) = y then α i else 0
    refine Finset.mem_convexHull'.mpr ⟨wC, fun y _ ↦ Finset.sum_nonneg fun i _ ↦ ?_, ?_, ?_⟩
    · split_ifs
      · exact hα_nonneg i
      · exact le_rfl
    · rw [Finset.sum_comm]
      refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans hα_sum
      rw [Finset.sum_eq_single (barycentricVertex (τ i))]
      · simp
      · intro y _ hne
        exact ite_eq_right_iff.mpr fun h ↦ (hne h.symm).elim
      · intro hnot
        exact (hnot (Finset.mem_map_of_mem _ (Finset.mem_image_of_mem F (Finset.mem_univ i)))).elim
    · simp only [wC, Finset.sum_smul]
      rw [Finset.sum_comm]
      refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans hα_comb
      rw [Finset.sum_eq_single (barycentricVertex (τ i))]
      · simp
      · intro y _ hne
        rw [ite_eq_right_iff.mpr fun h ↦ (hne h.symm).elim, zero_smul]
      · intro hnot
        exact (hnot (Finset.mem_map_of_mem _ (Finset.mem_image_of_mem F (Finset.mem_univ i)))).elim

theorem barycentricSubdivision_faces_finite {K : SimplicialComplex ℝ E} (hK : K.faces.Finite) :
    (K.barycentricSubdivision).faces.Finite := by
  have : Finite K.faces := hK.to_subtype
  let emb : K.faces ↪ E := ⟨fun σ : K.faces ↦ barycentricVertex σ.1,
    fun _ _ h ↦ Subtype.ext (K.barycentricVertex_injOn (Subtype.property _)
      (Subtype.property _) h)⟩
  refine (Set.finite_range (fun C : Finset K.faces ↦ C.map emb)).subset ?_
  rintro τ ⟨C, _, _, rfl⟩
  exact Set.mem_range_self C

theorem barycentricSubdivision_card_le {K : SimplicialComplex ℝ E} {d : ℕ}
    (hd : ∀ σ ∈ K.faces, σ.card ≤ d + 1) :
    ∀ τ ∈ (K.barycentricSubdivision).faces, τ.card ≤ d + 1 := by
  rintro τ ⟨C, hC, hchain, rfl⟩
  rw [Finset.card_map]
  obtain ⟨σmax, hσmax, hmax⟩ := exists_max_of_chain hC hchain
  have hcard_le : C.card ≤ (Finset.Icc 1 σmax.1.card).card := by
    refine Finset.card_le_card_of_injOn (fun σ : K.faces ↦ σ.1.card) ?_ ?_
    · intro σ hσ
      exact Finset.mem_Icc.mpr ⟨Finset.card_pos.mpr (K.nonempty_of_mem_faces σ.2),
        Finset.card_le_card (hmax σ hσ)⟩
    · intro σ₁ h₁ σ₂ h₂ hcard_eq
      rcases hchain σ₁ h₁ σ₂ h₂ with hsub | hsub
      · exact Subtype.ext (Finset.eq_of_subset_of_card_le hsub hcard_eq.ge)
      · exact Subtype.ext (Finset.eq_of_subset_of_card_le hsub hcard_eq.le).symm
  rw [Nat.card_Icc, Nat.add_sub_cancel] at hcard_le
  exact hcard_le.trans (hd σmax.1 σmax.2)

/-- The `n`-th iterated barycentric subdivision of `K`. -/
@[expose] noncomputable def iterBarycentricSubdivision (K : SimplicialComplex ℝ E) :
    ℕ → SimplicialComplex ℝ E
  | 0 => K
  | n + 1 => (iterBarycentricSubdivision K n).barycentricSubdivision

@[simp] theorem iterBarycentricSubdivision_zero (K : SimplicialComplex ℝ E) :
    K.iterBarycentricSubdivision 0 = K := rfl

@[simp] theorem iterBarycentricSubdivision_succ (K : SimplicialComplex ℝ E) (n : ℕ) :
    K.iterBarycentricSubdivision (n + 1) =
      (K.iterBarycentricSubdivision n).barycentricSubdivision := rfl

theorem iterBarycentricSubdivision_space_eq (K : SimplicialComplex ℝ E) (n : ℕ) :
    (K.iterBarycentricSubdivision n).space = K.space := by
  induction n with
  | zero => rfl
  | succ n ih => rw [iterBarycentricSubdivision_succ, barycentricSubdivision_space_eq, ih]

theorem iterBarycentricSubdivision_faces_finite {K : SimplicialComplex ℝ E}
    (hK : K.faces.Finite) (n : ℕ) : (K.iterBarycentricSubdivision n).faces.Finite := by
  induction n with
  | zero => exact hK
  | succ n ih => exact barycentricSubdivision_faces_finite ih

theorem iterBarycentricSubdivision_card_le {K : SimplicialComplex ℝ E} {d : ℕ}
    (hd : ∀ σ ∈ K.faces, σ.card ≤ d + 1) (n : ℕ) :
    ∀ τ ∈ (K.iterBarycentricSubdivision n).faces, τ.card ≤ d + 1 := by
  induction n with
  | zero => exact hd
  | succ n ih => exact barycentricSubdivision_card_le ih

/-- Canonical homeomorphism `(K.iterBarycentricSubdivision n).space ≃ₜ K.space`. -/
@[expose] noncomputable def iterBarycentricSubdivisionHomeomorph
    (K : SimplicialComplex ℝ E) (n : ℕ) :
    (K.iterBarycentricSubdivision n).space ≃ₜ K.space :=
  Homeomorph.setCongr (K.iterBarycentricSubdivision_space_eq n)

@[simp] theorem coe_iterBarycentricSubdivisionHomeomorph
    (K : SimplicialComplex ℝ E) (n : ℕ) (x : (K.iterBarycentricSubdivision n).space) :
    ((K.iterBarycentricSubdivisionHomeomorph n x : K.space) : E) = (x : E) := rfl

@[simp] theorem coe_iterBarycentricSubdivisionHomeomorph_symm
    (K : SimplicialComplex ℝ E) (n : ℕ) (x : K.space) :
    (((K.iterBarycentricSubdivisionHomeomorph n).symm x :
      (K.iterBarycentricSubdivision n).space) : E) = (x : E) := rfl

end BarycentricSubdivision

section MeshContraction

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem dist_centroid_le_of_subset {σ₀ σ₁ : Finset E} (hσ₀ : σ₀.Nonempty) (hσ₀₁ : σ₀ ⊆ σ₁)
    {d : ℕ} (hcard : σ₁.card ≤ d + 1) {δ : ℝ} (hdist : ∀ u ∈ σ₁, ∀ v ∈ σ₁, dist u v ≤ δ) :
    dist (σ₀.centroid ℝ id) (σ₁.centroid ℝ id) ≤ (d : ℝ) / (d + 1) * δ := by
  classical
  have ⟨u₀, hu₀⟩ := hσ₀
  have hδ : 0 ≤ δ := dist_nonneg.trans (hdist u₀ (hσ₀₁ hu₀) u₀ (hσ₀₁ hu₀))
  have hσ₁ : σ₁.Nonempty := Finset.Nonempty.mono hσ₀₁ hσ₀
  set k : ℕ := σ₀.card
  set m : ℕ := σ₁.card
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (Finset.card_pos.mpr hσ₀)
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (Finset.card_pos.mpr hσ₁)
  have hkm_pos : (0 : ℝ) < (k : ℝ) * (m : ℝ) := mul_pos hk_pos hm_pos
  have hcard_sdiff : ((σ₁ \ σ₀).card : ℝ) = (m : ℝ) - (k : ℝ) := by
    have h1 : (σ₁ \ σ₀).card + σ₀.card = σ₁.card := Finset.card_sdiff_add_card_eq_card hσ₀₁
    have h2 : ((σ₁ \ σ₀).card : ℝ) + (k : ℝ) = (m : ℝ) := by exact_mod_cast h1
    linarith
  have hdiff_eq :
      σ₀.centroid ℝ id - σ₁.centroid ℝ id =
        ((k : ℝ) * (m : ℝ))⁻¹ • ∑ u ∈ σ₀, ∑ v ∈ σ₁ \ σ₀, (u - v) := by
    rw [centroid_eq_inv_card_smul_sum hσ₀, centroid_eq_inv_card_smul_sum hσ₁]
    have hsum_pair :
        ∑ u ∈ σ₀, ∑ v ∈ σ₁ \ σ₀, (u - v) =
          ((σ₁ \ σ₀).card : ℝ) • (∑ u ∈ σ₀, u) - (k : ℝ) • (∑ v ∈ σ₁ \ σ₀, v) := by
      have hinner : ∀ u : E, ∑ v ∈ σ₁ \ σ₀, (u - v) =
          ((σ₁ \ σ₀).card : ℝ) • u - ∑ v ∈ σ₁ \ σ₀, v := fun u ↦ by
        rw [Finset.sum_sub_distrib, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ]
      rw [Finset.sum_congr rfl (fun u _ ↦ hinner u), Finset.sum_sub_distrib, ← Finset.smul_sum,
        Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ]
    have hsum_split : ∑ v ∈ σ₁, v = ∑ v ∈ σ₀, v + ∑ v ∈ σ₁ \ σ₀, v :=
      (Finset.sum_sdiff hσ₀₁).symm.trans (add_comm _ _)
    rw [hsum_pair, hcard_sdiff, hsum_split]
    set U : E := ∑ u ∈ σ₀, u
    set V : E := ∑ v ∈ σ₁ \ σ₀, v
    change (k : ℝ)⁻¹ • U - (m : ℝ)⁻¹ • (U + V) =
      ((k : ℝ) * (m : ℝ))⁻¹ • (((m : ℝ) - (k : ℝ)) • U - (k : ℝ) • V)
    have hU : ((k : ℝ) * (m : ℝ))⁻¹ • ((m : ℝ) • U - (k : ℝ) • U) =
        (k : ℝ)⁻¹ • U - (m : ℝ)⁻¹ • U := by
      rw [smul_sub, smul_smul, smul_smul, ← sub_smul, ← sub_smul]
      congr 1
      field_simp [hk_pos.ne', hm_pos.ne']
    have hV : ((k : ℝ) * (m : ℝ))⁻¹ • ((k : ℝ) • V) = (m : ℝ)⁻¹ • V := by
      rw [smul_smul]
      congr 1
      field_simp [hk_pos.ne', hm_pos.ne']
    rw [sub_smul, smul_sub, hU, hV, smul_add]
    module
  rw [dist_eq_norm, hdiff_eq, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hkm_pos.le)]
  have hnorm_sum :
      ‖∑ u ∈ σ₀, ∑ v ∈ σ₁ \ σ₀, (u - v)‖ ≤ (k : ℝ) * ((m : ℝ) - (k : ℝ)) * δ := by
    calc ‖∑ u ∈ σ₀, ∑ v ∈ σ₁ \ σ₀, (u - v)‖
        ≤ ∑ u ∈ σ₀, ‖∑ v ∈ σ₁ \ σ₀, (u - v)‖ := norm_sum_le _ _
      _ ≤ ∑ u ∈ σ₀, ∑ v ∈ σ₁ \ σ₀, ‖u - v‖ :=
          Finset.sum_le_sum fun _ _ ↦ norm_sum_le _ _
      _ ≤ ∑ _u ∈ σ₀, ∑ _v ∈ σ₁ \ σ₀, δ :=
          Finset.sum_le_sum fun u hu ↦ Finset.sum_le_sum fun v hv ↦ by
            rw [← dist_eq_norm]
            exact hdist u (hσ₀₁ hu) v (Finset.sdiff_subset hv)
      _ = (k : ℝ) * ((m : ℝ) - (k : ℝ)) * δ := by
          simp [k, hcard_sdiff, mul_assoc]
  have hratio : ((k : ℝ) * (m : ℝ))⁻¹ * ((k : ℝ) * ((m : ℝ) - (k : ℝ))) ≤ (d : ℝ) / (d + 1) := by
    have hk_ge : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast Finset.card_pos.mpr hσ₀
    have hm_le : (m : ℝ) ≤ (d : ℝ) + 1 := by exact_mod_cast hcard
    have hd1_pos : (0 : ℝ) < (d : ℝ) + 1 := by positivity
    rw [le_div_iff₀ hd1_pos]
    have hmul : (m : ℝ) ≤ (k : ℝ) * ((d : ℝ) + 1) := by nlinarith
    have h2 : ((k : ℝ) * (m : ℝ))⁻¹ * ((k : ℝ) * ((m : ℝ) - (k : ℝ))) * ((d : ℝ) + 1) =
        ((m : ℝ) - (k : ℝ)) * ((d : ℝ) + 1) / (m : ℝ) := by
      field_simp [hk_pos.ne', hm_pos.ne']
    rw [h2, div_le_iff₀ hm_pos]
    nlinarith
  calc ((k : ℝ) * (m : ℝ))⁻¹ * ‖∑ u ∈ σ₀, ∑ v ∈ σ₁ \ σ₀, (u - v)‖
      ≤ ((k : ℝ) * (m : ℝ))⁻¹ * ((k : ℝ) * ((m : ℝ) - (k : ℝ)) * δ) :=
        mul_le_mul_of_nonneg_left hnorm_sum (inv_nonneg.mpr hkm_pos.le)
    _ = ((k : ℝ) * (m : ℝ))⁻¹ * ((k : ℝ) * ((m : ℝ) - (k : ℝ))) * δ := by ring
    _ ≤ (d : ℝ) / (d + 1) * δ := mul_le_mul_of_nonneg_right hratio hδ

theorem barycentricSubdivision_mesh_le {K : SimplicialComplex ℝ E} (hK : K.faces.Finite)
    {d : ℕ} (hd : ∀ σ ∈ K.faces, σ.card ≤ d + 1) :
    (K.barycentricSubdivision).mesh ≤ (d : ℝ) / (d + 1) * K.mesh := by
  rw [mesh_def]
  refine Real.sSup_le ?_ (mul_nonneg (by positivity) K.mesh_nonneg)
  rintro r ⟨τ, ⟨C, _, hchain, rfl⟩, x, hx, y, hy, rfl⟩
  obtain ⟨σ₁, _, rfl⟩ := Finset.mem_map.mp hx
  obtain ⟨σ₂, _, rfl⟩ := Finset.mem_map.mp hy
  rcases hchain σ₁ ‹_› σ₂ ‹_› with hsub | hsub
  · exact dist_centroid_le_of_subset (K.nonempty_of_mem_faces σ₁.2) hsub
      (hd σ₂.1 σ₂.2) (fun u hu v hv ↦ dist_le_mesh hK σ₂.2 hu hv)
  · rw [dist_comm]
    exact dist_centroid_le_of_subset (K.nonempty_of_mem_faces σ₂.2) hsub
      (hd σ₁.1 σ₁.2) (fun u hu v hv ↦ dist_le_mesh hK σ₁.2 hu hv)

theorem iterBarycentricSubdivision_mesh_le {K : SimplicialComplex ℝ E} (hK : K.faces.Finite)
    {d : ℕ} (hd : ∀ σ ∈ K.faces, σ.card ≤ d + 1) (n : ℕ) :
    (K.iterBarycentricSubdivision n).mesh ≤ ((d : ℝ) / (d + 1)) ^ n * K.mesh := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iterBarycentricSubdivision_succ]
    calc ((K.iterBarycentricSubdivision n).barycentricSubdivision).mesh
        ≤ (d : ℝ) / (d + 1) * (K.iterBarycentricSubdivision n).mesh :=
          barycentricSubdivision_mesh_le (iterBarycentricSubdivision_faces_finite hK n)
            (iterBarycentricSubdivision_card_le hd n)
      _ ≤ (d : ℝ) / (d + 1) * (((d : ℝ) / (d + 1)) ^ n * K.mesh) :=
          mul_le_mul_of_nonneg_left ih (by positivity)
      _ = ((d : ℝ) / (d + 1)) ^ (n + 1) * K.mesh := by ring

theorem exists_iterBarycentricSubdivision_mesh_lt {K : SimplicialComplex ℝ E}
    (hK : K.faces.Finite) {ε : ℝ} (hε : 0 < ε) :
    ∃ n : ℕ, (K.iterBarycentricSubdivision n).mesh < ε := by
  rcases eq_or_lt_of_le K.mesh_nonneg with h0 | hpos
  · exact ⟨0, by simpa [← h0] using hε⟩
  · let d : ℕ := hK.toFinset.sup Finset.card
    have hd : ∀ σ ∈ K.faces, σ.card ≤ d + 1 := fun σ hσ ↦
      (Finset.le_sup (hK.mem_toFinset.mpr hσ)).trans (Nat.le_succ d)
    have hr_lt : (d : ℝ) / ((d : ℝ) + 1) < 1 := by
      rw [div_lt_one (by positivity)]
      linarith
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (div_pos hε hpos) hr_lt
    refine ⟨n, (iterBarycentricSubdivision_mesh_le hK hd n).trans_lt ?_⟩
    exact (lt_div_iff₀ hpos).mp hn

end MeshContraction

section StarConditionsAndApproximation

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem openStar_subset_closedStar (K : SimplicialComplex ℝ E) (σ : Finset E) :
    K.openStar σ ⊆ (K.closedStar σ).space := fun _ hx ↦ by
  obtain ⟨τ, hτ, hστ, hxτ⟩ := mem_openStar_iff.mp hx
  exact convexHull_subset_space (K := K.closedStar σ) ⟨hτ, τ, hτ, hστ, Finset.Subset.rfl⟩
    (openSimplex_subset_convexHull τ hxτ)

/-- A continuous map `f : C(K.space, L.space)` satisfies the open-star condition if the image
of the open star of every vertex of `K` is contained in the open star of some vertex of `L`. -/
@[expose] def SatisfiesOpenStarCondition {K : SimplicialComplex ℝ E}
    {L : SimplicialComplex ℝ F} (f : C(K.space, L.space)) : Prop :=
  ∀ v ∈ K.vertices, ∃ w ∈ L.vertices,
    f '' {x : K.space | (x : E) ∈ K.openStar {v}} ⊆
      {y : L.space | (y : F) ∈ L.openStar {w}}

theorem satisfiesOpenStarCondition_def {K : SimplicialComplex ℝ E}
    {L : SimplicialComplex ℝ F} (f : C(K.space, L.space)) :
    SatisfiesOpenStarCondition f ↔ ∀ v ∈ K.vertices, ∃ w ∈ L.vertices,
      f '' {x : K.space | (x : E) ∈ K.openStar {v}} ⊆
        {y : L.space | (y : F) ∈ L.openStar {w}} :=
  Iff.rfl

/-- A continuous map `f : C(K.space, L.space)` satisfies the star condition if the image of the
closed star of every vertex of `K` is contained in the open star of some vertex of `L`. -/
@[expose] def SatisfiesStarCondition {K : SimplicialComplex ℝ E}
    {L : SimplicialComplex ℝ F} (f : C(K.space, L.space)) : Prop :=
  ∀ v ∈ K.vertices, ∃ w ∈ L.vertices,
    f '' {x : K.space | (x : E) ∈ (K.closedStar {v}).space} ⊆
      {y : L.space | (y : F) ∈ L.openStar {w}}

theorem satisfiesStarCondition_def {K : SimplicialComplex ℝ E}
    {L : SimplicialComplex ℝ F} (f : C(K.space, L.space)) :
    SatisfiesStarCondition f ↔ ∀ v ∈ K.vertices, ∃ w ∈ L.vertices,
      f '' {x : K.space | (x : E) ∈ (K.closedStar {v}).space} ⊆
        {y : L.space | (y : F) ∈ L.openStar {w}} :=
  Iff.rfl

theorem SatisfiesStarCondition.toOpenStarCondition {K : SimplicialComplex ℝ E}
    {L : SimplicialComplex ℝ F} {f : C(K.space, L.space)} (hf : SatisfiesStarCondition f) :
    SatisfiesOpenStarCondition f := fun v hv ↦ by
  obtain ⟨w, hw, hsub⟩ := hf v hv
  exact ⟨w, hw,
    (Set.image_mono (f := f) fun _ hx ↦ K.openStar_subset_closedStar {v} hx).trans hsub⟩

/-- A map `g : E → F` is a simplicial approximation to `f : C(K.space, L.space)` if for every
vertex `v ∈ K.vertices`, `g v ∈ L.vertices` and `f` maps the closed star of `v` into the open
star of `g v`. -/
@[expose] def IsSimplicialApproximation {K : SimplicialComplex ℝ E}
    {L : SimplicialComplex ℝ F} (f : C(K.space, L.space)) (g : E → F) : Prop :=
  ∀ v ∈ K.vertices, g v ∈ L.vertices ∧
    f '' {x : K.space | (x : E) ∈ (K.closedStar {v}).space} ⊆
      {y : L.space | (y : F) ∈ L.openStar {g v}}

theorem isSimplicialApproximation_def {K : SimplicialComplex ℝ E}
    {L : SimplicialComplex ℝ F} (f : C(K.space, L.space)) (g : E → F) :
    IsSimplicialApproximation f g ↔ ∀ v ∈ K.vertices, g v ∈ L.vertices ∧
      f '' {x : K.space | (x : E) ∈ (K.closedStar {v}).space} ⊆
        {y : L.space | (y : F) ∈ L.openStar {g v}} :=
  Iff.rfl

/-- Any simplicial approximation `g` induces a `GeometricSimplicialMap K L`. -/
@[expose] def IsSimplicialApproximation.toGeometricSimplicialMap [DecidableEq F]
    {K : SimplicialComplex ℝ E} {L : SimplicialComplex ℝ F}
    {f : C(K.space, L.space)} {g : E → F} (h : IsSimplicialApproximation f g) :
    GeometricSimplicialMap K L where
  toFun := g
  map_face' σ hσ := by
    have hx₀ : σ.centroid ℝ id ∈ openSimplex σ := centroid_mem_openSimplex hσ
    let x : K.space := ⟨σ.centroid ℝ id, convexHull_subset_space hσ
      (openSimplex_subset_convexHull σ hx₀)⟩
    have hsub : σ.image g ⊆ (L.locationMap (f x)).1 := by
      intro y hy
      obtain ⟨v, hvσ, rfl⟩ := Finset.mem_image.mp hy
      have hv_vert : v ∈ K.vertices :=
        K.down_closed hσ (Finset.singleton_subset_iff.mpr hvσ) (Finset.singleton_nonempty v)
      have hx_star : (x : E) ∈ (K.closedStar {v}).space :=
        convexHull_subset_space (K := K.closedStar {v})
          ⟨hσ, σ, hσ, Finset.singleton_subset_iff.mpr hvσ, Finset.Subset.rfl⟩
          (openSimplex_subset_convexHull σ hx₀)
      have hfx : (f x : F) ∈ L.openStar {g v} :=
        (h v hv_vert).2 (Set.mem_image_of_mem f hx_star)
      exact openStar_singleton_mem_iff.mp hfx
    exact L.down_closed (L.locationMap (f x)).2 hsub
      ((K.nonempty_of_mem_faces hσ).image g)

@[simp] theorem IsSimplicialApproximation.coe_toGeometricSimplicialMap [DecidableEq F]
    {K : SimplicialComplex ℝ E} {L : SimplicialComplex ℝ F}
    {f : C(K.space, L.space)} {g : E → F} (h : IsSimplicialApproximation f g) :
    (h.toGeometricSimplicialMap : E → F) = g := rfl

/-- Straight-line homotopy between the realization of a simplicial approximation `g` and `f`. -/
@[expose] noncomputable def IsSimplicialApproximation.homotopy [DecidableEq F]
    {K : SimplicialComplex ℝ E} {L : SimplicialComplex ℝ F}
    {f : C(K.space, L.space)} {g : E → F} (h : IsSimplicialApproximation f g)
    (hK : K.faces.Finite) :
    ((h.toGeometricSimplicialMap).toContinuousMap hK).Homotopy f where
  toFun p := ⟨(1 - (p.1 : ℝ)) • ((h.toGeometricSimplicialMap).toContinuousMap hK p.2 : F) +
      (p.1 : ℝ) • (f p.2 : F), by
    let σ := (K.locationMap p.2).1
    have hσ : σ ∈ K.faces := (K.locationMap p.2).2
    have hx : (p.2 : E) ∈ convexHull ℝ (σ : Set E) :=
      openSimplex_subset_convexHull σ (K.mem_openSimplex_locationMap p.2)
    have hg_hull : ((h.toGeometricSimplicialMap).toContinuousMap hK p.2 : F) ∈
        convexHull ℝ ((σ.image h.toGeometricSimplicialMap : Finset F) : Set F) :=
      (h.toGeometricSimplicialMap).toContinuousMap_convexHull hK hσ hx
    have hsub : σ.image h.toGeometricSimplicialMap ⊆ (L.locationMap (f p.2)).1 := by
      intro y hy
      obtain ⟨v, hvσ, rfl⟩ := Finset.mem_image.mp hy
      have hv_vert : v ∈ K.vertices :=
        K.down_closed hσ (Finset.singleton_subset_iff.mpr hvσ) (Finset.singleton_nonempty v)
      have hx_star : (p.2 : E) ∈ (K.closedStar {v}).space :=
        convexHull_subset_space (K := K.closedStar {v})
          ⟨hσ, σ, hσ, Finset.singleton_subset_iff.mpr hvσ, Finset.Subset.rfl⟩ hx
      have hfx : (f p.2 : F) ∈ L.openStar {g v} :=
        (h v hv_vert).2 (Set.mem_image_of_mem f hx_star)
      exact openStar_singleton_mem_iff.mp hfx
    have hg_mem : ((h.toGeometricSimplicialMap).toContinuousMap hK p.2 : F) ∈
        convexHull ℝ ((L.locationMap (f p.2)).1 : Set F) :=
      convexHull_mono (Finset.coe_subset.mpr hsub) hg_hull
    have hf_mem : (f p.2 : F) ∈ convexHull ℝ ((L.locationMap (f p.2)).1 : Set F) :=
      openSimplex_subset_convexHull _ (L.mem_openSimplex_locationMap (f p.2))
    have hmem := (convex_convexHull ℝ _).add_smul_sub_mem hg_mem hf_mem p.1.2
    refine convexHull_subset_space (L.locationMap (f p.2)).2 ?_
    convert hmem using 1
    simp only [sub_smul, one_smul, smul_sub]
    abel⟩
  continuous_toFun := by
    rw [continuous_induced_rng]
    have ht : Continuous (fun p : unitInterval × K.space ↦ (p.1 : ℝ)) :=
      continuous_subtype_val.comp continuous_fst
    exact ((continuous_const.sub ht).smul (continuous_subtype_val.comp
      (((h.toGeometricSimplicialMap).toContinuousMap hK).continuous.comp continuous_snd))).add
      (ht.smul (continuous_subtype_val.comp (f.continuous.comp continuous_snd)))
  map_zero_left x := by ext; simp
  map_one_left x := by ext; simp

@[simp] theorem IsSimplicialApproximation.homotopy_apply [DecidableEq F]
    {K : SimplicialComplex ℝ E} {L : SimplicialComplex ℝ F}
    {f : C(K.space, L.space)} {g : E → F} (h : IsSimplicialApproximation f g)
    (hK : K.faces.Finite) (t : unitInterval) (x : K.space) :
    (h.homotopy hK (t, x) : F) =
      (1 - (t : ℝ)) • ((h.toGeometricSimplicialMap).toContinuousMap hK x : F) +
        (t : ℝ) • (f x : F) := rfl

theorem IsSimplicialApproximation.homotopic [DecidableEq F]
    {K : SimplicialComplex ℝ E} {L : SimplicialComplex ℝ F}
    {f : C(K.space, L.space)} {g : E → F} (h : IsSimplicialApproximation f g)
    (hK : K.faces.Finite) :
    ((h.toGeometricSimplicialMap).toContinuousMap hK).Homotopic f :=
  ⟨h.homotopy hK⟩

theorem exists_simplicialApproximation_of_starCondition [DecidableEq F]
    {K : SimplicialComplex ℝ E} {L : SimplicialComplex ℝ F} (hK : K.faces.Finite)
    {f : C(K.space, L.space)} (hf : SatisfiesStarCondition f) :
    ∃ g : GeometricSimplicialMap K L,
      IsSimplicialApproximation f g ∧ (g.toContinuousMap hK).Homotopic f := by
  classical
  let gFun : E → F := fun v ↦ if hv : v ∈ K.vertices then Classical.choose (hf v hv) else 0
  have hg : IsSimplicialApproximation f gFun := fun v hv ↦ by
    simpa [gFun, hv] using Classical.choose_spec (hf v hv)
  exact ⟨hg.toGeometricSimplicialMap, hg, hg.homotopic hK⟩

theorem closedStar_diam_le_two_mul_mesh {K : SimplicialComplex ℝ E} (hK : K.faces.Finite)
    {v : E} (_hv : v ∈ K.vertices) {x₁ x₂ : E}
    (hx₁ : x₁ ∈ (K.closedStar {v}).space) (hx₂ : x₂ ∈ (K.closedStar {v}).space) :
    dist x₁ x₂ ≤ 2 * K.mesh := by
  obtain ⟨τ₁, ⟨_, ρ₁, hρ₁, hv₁, hτ₁ρ₁⟩, hx₁τ⟩ := (K.closedStar {v}).mem_space_iff.mp hx₁
  obtain ⟨τ₂, ⟨_, ρ₂, hρ₂, hv₂, hτ₂ρ₂⟩, hx₂τ⟩ := (K.closedStar {v}).mem_space_iff.mp hx₂
  have hball₁ : convexHull ℝ (ρ₁ : Set E) ⊆ Metric.closedBall v K.mesh :=
    convexHull_min (fun u hu ↦ Metric.mem_closedBall.mpr
      (dist_le_mesh hK hρ₁ hu (Finset.singleton_subset_iff.mp hv₁)))
      (convex_closedBall v K.mesh)
  have hball₂ : convexHull ℝ (ρ₂ : Set E) ⊆ Metric.closedBall v K.mesh :=
    convexHull_min (fun u hu ↦ Metric.mem_closedBall.mpr
      (dist_le_mesh hK hρ₂ hu (Finset.singleton_subset_iff.mp hv₂)))
      (convex_closedBall v K.mesh)
  have hd₁ : dist x₁ v ≤ K.mesh :=
    Metric.mem_closedBall.mp (hball₁ (convexHull_mono (Finset.coe_subset.mpr hτ₁ρ₁) hx₁τ))
  have hd₂ : dist x₂ v ≤ K.mesh :=
    Metric.mem_closedBall.mp (hball₂ (convexHull_mono (Finset.coe_subset.mpr hτ₂ρ₂) hx₂τ))
  linarith [dist_triangle_right x₁ x₂ v]

/-- **Simplicial Approximation Theorem**: For any continuous map `f : C(K.space, L.space)`
between finite geometric simplicial complexes, after sufficiently many barycentric subdivisions
of `K`, `f` composed with the subdivision homeomorphism satisfies the star condition. -/
theorem simplicial_approximation_theorem {K : SimplicialComplex ℝ E} (hK : K.faces.Finite)
    {L : SimplicialComplex ℝ F} (hL : L.faces.Finite) (f : C(K.space, L.space)) :
    ∃ n : ℕ, SatisfiesStarCondition
      (f.comp (K.iterBarycentricSubdivisionHomeomorph n :
        C((K.iterBarycentricSubdivision n).space, K.space))) := by
  have : CompactSpace K.space := compactSpace_space hK
  let U : L.vertices → Set L.space := fun w ↦ {y : L.space | (y : F) ∈ L.openStar {w.1}}
  have hU_open : ∀ w : L.vertices, IsOpen (U w) :=
    fun w ↦ isOpen_openStar_space hL {w.1}
  have hU_cover : ⋃ w : L.vertices, U w = Set.univ := by
    ext y
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    obtain ⟨τ, hτ, hyτ⟩ := (L.mem_space_iff_exists_openSimplex y.1).mp y.2
    obtain ⟨w, hwτ⟩ := L.nonempty_of_mem_faces hτ
    have hw : w ∈ L.vertices :=
      L.down_closed hτ (Finset.singleton_subset_iff.mpr hwτ) (Finset.singleton_nonempty w)
    exact ⟨⟨w, hw⟩, openSimplex_subset_openStar hτ (Finset.singleton_subset_iff.mpr hwτ) hyτ⟩
  let V : L.vertices → Set K.space := fun w ↦ f ⁻¹' U w
  have hV_open : ∀ w : L.vertices, IsOpen (V w) := fun w ↦ (hU_open w).preimage f.continuous
  have hV_cover : ⋃ w : L.vertices, V w = Set.univ := by
    rw [← Set.preimage_iUnion, hU_cover, Set.preimage_univ]
  obtain ⟨ε, hε, hleb⟩ := CompactSpace.lebesgue_number_lemma V hV_open hV_cover
  obtain ⟨n, hn⟩ := exists_iterBarycentricSubdivision_mesh_lt hK (show 0 < ε / 2 by positivity)
  refine ⟨n, fun v hv ↦ ?_⟩
  let Kₙ := K.iterBarycentricSubdivision n
  have hKₙ : Kₙ.faces.Finite := iterBarycentricSubdivision_faces_finite hK n
  let h := K.iterBarycentricSubdivisionHomeomorph n
  let S₀ : Set Kₙ.space := {x : Kₙ.space | (x : E) ∈ (Kₙ.closedStar {v}).space}
  let S : Set K.space := h '' S₀
  have hv_mem : v ∈ (Kₙ.closedStar {v}).space :=
    convexHull_subset_space (K := Kₙ.closedStar {v})
      ⟨hv, {v}, hv, Finset.Subset.rfl, Finset.Subset.rfl⟩
      (Finset.mem_convexHull'.mpr ⟨fun _ ↦ 1, fun _ _ ↦ zero_le_one, by simp, by simp⟩)
  have hS_ne : S.Nonempty :=
    ⟨h ⟨v, Kₙ.vertices_subset_space hv⟩, Set.mem_image_of_mem h hv_mem⟩
  have hS_diam : Metric.diam S ≤ ε := by
    refine Metric.diam_le_of_forall_dist_le hε.le ?_
    rintro _ ⟨x₁, hx₁, rfl⟩ _ ⟨x₂, hx₂, rfl⟩
    have hdist_eq : dist (h x₁) (h x₂) = dist (x₁ : E) (x₂ : E) := rfl
    rw [hdist_eq]
    exact (closedStar_diam_le_two_mul_mesh hKₙ hv hx₁ hx₂).trans (by linarith)
  obtain ⟨w, hwS⟩ := hleb S hS_ne hS_diam
  refine ⟨w.1, w.2, ?_⟩
  rintro y ⟨x, hx, rfl⟩
  exact hwS (Set.mem_image_of_mem h hx)

/-- Existence of a geometric simplicial approximation after iterated barycentric subdivision,
homotopic to `f` composed with the subdivision homeomorphism. -/
theorem exists_barycentric_simplicial_approximation [DecidableEq F]
    {K : SimplicialComplex ℝ E} (hK : K.faces.Finite)
    {L : SimplicialComplex ℝ F} (hL : L.faces.Finite) (f : C(K.space, L.space)) :
    ∃ (n : ℕ) (g : GeometricSimplicialMap (K.iterBarycentricSubdivision n) L),
      IsSimplicialApproximation
        (f.comp (K.iterBarycentricSubdivisionHomeomorph n :
          C((K.iterBarycentricSubdivision n).space, K.space))) g ∧
      (g.toContinuousMap (iterBarycentricSubdivision_faces_finite hK n)).Homotopic
        (f.comp (K.iterBarycentricSubdivisionHomeomorph n :
          C((K.iterBarycentricSubdivision n).space, K.space))) := by
  obtain ⟨n, hn⟩ := simplicial_approximation_theorem hK hL f
  obtain ⟨g, hg, hhom⟩ :=
    exists_simplicialApproximation_of_starCondition
      (iterBarycentricSubdivision_faces_finite hK n) hn
  exact ⟨n, g, hg, hhom⟩

end StarConditionsAndApproximation

section EdgewiseMeshVanishing

/-- For any dimension `d : ℕ`, diameter bound `δ : ℝ`, and tolerance `ε > 0`, the dyadic
edgewise subdivision bound `((d + 1) / 2) / 2 ^ n * δ` is strictly less than `ε` for all
sufficiently large `n`. -/
theorem exists_edgewiseSubdivision_pow_two_bound_lt (d : ℕ) (δ : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ n : ℕ, (((d + 1) / 2 : ℕ) : ℝ) / (2 : ℝ) ^ n * δ < ε := by
  set c : ℝ := (((d + 1) / 2 : ℕ) : ℝ) * δ
  rcases le_or_gt c 0 with hc | hc
  · refine ⟨0, ?_⟩
    have h0 : (((d + 1) / 2 : ℕ) : ℝ) / (2 : ℝ) ^ 0 * δ = c := by simp [c]
    linarith
  · obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (div_pos hε hc) (by norm_num : (1 / 2 : ℝ) < 1)
    refine ⟨n, ?_⟩
    have heq : (((d + 1) / 2 : ℕ) : ℝ) / (2 : ℝ) ^ n * δ = (1 / 2 : ℝ) ^ n * c := by
      simp only [c, one_div, inv_pow]
      ring
    rw [heq]
    exact (lt_div_iff₀ hc).mp hn

/-- Iterated dyadic edgewise subdivision shrinks the Euclidean diameter of all subdivided
simplices below any given `ε > 0`. -/
theorem exists_edgewiseSubdivision_pow_two_edge_norm_lt {ι E : Type*} [LinearOrder ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (K : PreAbstractSimplicialComplex ι)
    (d : ℕ) (σ : Finset ι) (hcard : σ.card ≤ d + 1) (v : ι → E) {δ : ℝ}
    (hδ_nonneg : 0 ≤ δ) (hδ : ∀ a ∈ σ, ∀ b ∈ σ, ‖v a - v b‖ ≤ δ) {ε : ℝ} (hε : 0 < ε) :
    ∃ n : ℕ, ∀ {ρ : Finset (K.EdgewiseVertex (2 ^ n))},
      ρ ∈ K.edgewiseSubdivision (2 ^ n) →
      ∀ {u w : K.EdgewiseVertex (2 ^ n)}, u ∈ ρ → w ∈ ρ →
      (∀ x ∈ ρ, ∀ l : Fin (2 ^ n), x.1 l ∈ σ) →
      ‖PreAbstractSimplicialComplex.edgewiseAffineVertex v u.1 -
        PreAbstractSimplicialComplex.edgewiseAffineVertex v w.1‖ < ε := by
  obtain ⟨n, hn⟩ := exists_edgewiseSubdivision_pow_two_bound_lt d δ hε
  exact ⟨n, fun {ρ} hρ {u w} hu hw hσ ↦
    (PreAbstractSimplicialComplex.edgewiseSubdivision_pow_two_edge_norm_le
      hρ hu hw hσ hcard v hδ_nonneg hδ).trans_lt hn⟩

end EdgewiseMeshVanishing

end Geometry.SimplicialComplex
