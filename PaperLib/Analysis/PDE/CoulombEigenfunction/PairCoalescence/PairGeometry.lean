/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PDE.CoulombEigenfunction.AnalyticStructure
public import PaperLib.Analysis.PDE.CoulombEigenfunction.PairCoalescence.KSLift

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.MeasureTheory.Measure.OpenPos

/-!
# Pair-Coalescence Domain Connectedness, Isotropic Coordinates, and Uniqueness

This module establishes the geometric and analytic-uniqueness infrastructure for pair coalescence
in `Config N`:

1. **Path-connectedness of Coulomb domains**: `isPathConnected_regularSet`,
   `isPathConnected_pairRegularSet`, and `isPathConnected_pairDiagonalSet` (removing finitely many
   codimension-$3$ affine subspaces does not disconnect $\mathbb{R}^{3N}$ or the pair diagonal).
2. **Isotropic pair coordinates and uniqueness**: `pairIsoEquiv hjk` maps `Config N` isometrically
   onto `ℝ^{3 + 3(N-1)}` with first block $(\sqrt{2})^{-1}(x_j - x_k)$, transforming the weak
   Coulomb PDE to $-\Delta u + ((\sqrt{2})^{-1}/\|z\| + W)u = 0$. The 1D analytic identity
   theorem gives `pairRepresentation_unique` on any connected open set meeting
   `pairCoincidenceSet j k`.
-/

@[expose] public section
noncomputable section

namespace CoulombEigenfunction

open Filter InnerProductSpace MeasureTheory Metric Set TauCeti TopologicalSpace Topology
open scoped RealInnerProductSpace

/-! ### Section 1: Path-Connectedness of Regular and Pair-Diagonal Domains -/

section DomainConnectedness

lemma isPathConnected_avoid_affine_range {n : ℕ} {ι : Type*} [Finite ι]
    (A : ι → EuclideanSpace ℝ (Fin n) →ᵃ[ℝ] EuclideanSpace ℝ (Fin 3))
    (hrank : ∀ i : ι, 2 ≤ Module.finrank ℝ (LinearMap.range (A i).linear)) :
    IsPathConnected {x : EuclideanSpace ℝ (Fin n) | ∀ i : ι, A i x ≠ 0} := by
  let U : Set (EuclideanSpace ℝ (Fin n)) := {x | ∀ i : ι, A i x ≠ 0}
  have : Fintype ι := Fintype.ofFinite ι
  have hbad_null : ∀ x : EuclideanSpace ℝ (Fin n),
      volume (⋃ i : ι, (fun v ↦ x + v) ''
        (Submodule.comap (A i).linear (Submodule.span ℝ {A i x}) :
          Set (EuclideanSpace ℝ (Fin n)))) = 0 := fun x ↦ by
    refine measure_iUnion_null fun i ↦ ?_
    let W : Submodule ℝ (EuclideanSpace ℝ (Fin n)) :=
      Submodule.comap (A i).linear (Submodule.span ℝ {A i x})
    have hW_ne : W ≠ ⊤ := by
      intro htop
      have hsub : LinearMap.range (A i).linear ≤ Submodule.span ℝ {A i x} := by
        rintro _ ⟨v, rfl⟩
        exact show v ∈ W from htop ▸ Submodule.mem_top
      have hfin : Module.finrank ℝ (LinearMap.range (A i).linear) ≤ 1 := by
        refine (Submodule.finrank_mono hsub).trans ?_
        by_cases h0 : A i x = 0
        · rw [h0, Submodule.span_zero_singleton, finrank_bot]
          norm_num
        · exact (finrank_span_singleton h0).le
      have h2 := hrank i
      omega
    have hW0 : volume (W : Set (EuclideanSpace ℝ (Fin n))) = 0 :=
      Measure.addHaar_submodule volume W hW_ne
    have htrans : (fun v : EuclideanSpace ℝ (Fin n) ↦ x + v) '' (W : Set _) =
        (fun v ↦ (-x) + v) ⁻¹' (W : Set _) := by
      ext z
      simp only [mem_image, SetLike.mem_coe, mem_preimage]
      exact ⟨fun ⟨v, hv, hvz⟩ ↦ by simpa [← hvz] using hv,
        fun hz ↦ ⟨z - x, by simpa [sub_eq_neg_add] using hz, by abel⟩⟩
    rw [htrans, measure_preimage_add]
    exact hW0
  have hne : U.Nonempty := by
    let bad0 : Set (EuclideanSpace ℝ (Fin n)) := ⋃ i : ι, {x | A i x = 0}
    have hnull0 : volume bad0 = 0 := by
      refine measure_iUnion_null fun i ↦ ?_
      let K := LinearMap.ker (A i).linear
      have hK_ne : K ≠ ⊤ := by
        intro htop
        have hrg : LinearMap.range (A i).linear = ⊥ :=
          LinearMap.range_eq_bot.mpr (LinearMap.ker_eq_top.mp htop)
        have h2 := hrank i
        rw [hrg, finrank_bot] at h2
        omega
      have hK0 : volume (K : Set (EuclideanSpace ℝ (Fin n))) = 0 :=
        Measure.addHaar_submodule volume K hK_ne
      by_cases hex : ∃ x₀, A i x₀ = 0
      · rcases hex with ⟨x₀, hx₀⟩
        have hset : {x | A i x = 0} = (fun v ↦ (-x₀) + v) ⁻¹' (K : Set _) := by
          ext x
          simp only [mem_ofPred_eq, mem_preimage, SetLike.mem_coe, LinearMap.mem_ker, K]
          have hlin : A i x = A i x₀ + (A i).linear (x - x₀) := by
            have heq : x = (x - x₀) +ᵥ x₀ := by simp
            conv_lhs => rw [heq, AffineMap.map_vadd, vadd_eq_add, add_comm]
          rw [hlin, hx₀, zero_add, add_comm (-x₀) x, ← sub_eq_add_neg]
        rw [hset, measure_preimage_add]
        exact hK0
      · push Not at hex
        have hem : {x | A i x = 0} = ∅ := eq_empty_of_forall_notMem fun x hx ↦ hex x hx
        rw [hem, measure_empty]
    have hcomp : bad0ᶜ.Nonempty := by
      by_contra hem
      rw [not_nonempty_iff_eq_empty, compl_empty_iff] at hem
      have hpos : 0 < volume (univ : Set (EuclideanSpace ℝ (Fin n))) :=
        isOpen_univ.measure_pos volume univ_nonempty
      rw [← hem, hnull0] at hpos
      exact lt_irrefl _ hpos
    rcases hcomp with ⟨x, hx⟩
    refine ⟨x, fun i h0 ↦ hx (mem_iUnion.mpr ⟨i, h0⟩)⟩
  rcases hne with ⟨x₀, hx₀⟩
  refine ⟨x₀, hx₀, fun {y} hy ↦ ?_⟩
  let Sx : Set (EuclideanSpace ℝ (Fin n)) := ⋃ i : ι, (fun v ↦ x₀ + v) ''
    (Submodule.comap (A i).linear (Submodule.span ℝ {A i x₀}) : Set (EuclideanSpace ℝ (Fin n)))
  let Sy : Set (EuclideanSpace ℝ (Fin n)) := ⋃ i : ι, (fun v ↦ y + v) ''
    (Submodule.comap (A i).linear (Submodule.span ℝ {A i y}) : Set (EuclideanSpace ℝ (Fin n)))
  have hS_null : volume (Sx ∪ Sy) = 0 := measure_union_null (hbad_null x₀) (hbad_null y)
  have hcomp : (Sx ∪ Sy)ᶜ.Nonempty := by
    by_contra hem
    rw [not_nonempty_iff_eq_empty, compl_empty_iff] at hem
    have hpos : 0 < volume (univ : Set (EuclideanSpace ℝ (Fin n))) :=
      isOpen_univ.measure_pos volume univ_nonempty
    rw [← hem, hS_null] at hpos
    exact lt_irrefl _ hpos
  rcases hcomp with ⟨z, hz⟩
  have hseg : ∀ {a : EuclideanSpace ℝ (Fin n)}, a ∈ U →
      (∀ i : ι, z ∉ (fun v ↦ a + v) ''
        (Submodule.comap (A i).linear (Submodule.span ℝ {A i a}) :
          Set (EuclideanSpace ℝ (Fin n)))) →
      JoinedIn U a z := fun {a} ha hza ↦ by
    refine ⟨⟨⟨fun t ↦ (1 - (t : ℝ)) • a + (t : ℝ) • z, by fun_prop⟩, by simp, by simp⟩,
      fun t i h0 ↦ ?_⟩
    change A i ((1 - (t : ℝ)) • a + (t : ℝ) • z) = 0 at h0
    by_cases ht : (t : ℝ) = 0
    · simp only [ht, sub_zero, one_smul, zero_smul, add_zero] at h0
      exact ha i h0
    · have hlin : A i ((1 - (t : ℝ)) • a + (t : ℝ) • z) =
          A i a + (t : ℝ) • (A i).linear (z - a) := by
        have heq : (1 - (t : ℝ)) • a + (t : ℝ) • z = ((t : ℝ) • (z - a)) +ᵥ a := by
          simp only [vadd_eq_add, smul_sub, sub_smul, one_smul]; module
        rw [heq, AffineMap.map_vadd, map_smul, add_comm, vadd_eq_add]
      rw [hlin, add_eq_zero_iff_eq_neg] at h0
      have hmem : (A i).linear (z - a) ∈ Submodule.span ℝ {A i a} := by
        have hinv : (A i).linear (z - a) = (-(t : ℝ)⁻¹) • A i a := by
          have := congrArg ((-(t : ℝ)⁻¹) • ·) h0
          simpa [smul_neg, smul_smul, inv_mul_cancel₀ ht, neg_smul] using this.symm
        rw [hinv]
        exact Submodule.smul_mem _ _ (Submodule.subset_span (mem_singleton _))
      exact hza i ⟨z - a, hmem, by abel_nf⟩
  have hzx : z ∉ Sx := fun h ↦ hz (Or.inl h)
  have hzy : z ∉ Sy := fun h ↦ hz (Or.inr h)
  have hp1 : JoinedIn U x₀ z := hseg hx₀ fun i hi ↦ hzx (mem_iUnion.mpr ⟨i, hi⟩)
  have hp2 : JoinedIn U y z := hseg hy fun i hi ↦ hzy (mem_iUnion.mpr ⟨i, hi⟩)
  exact hp1.trans hp2.symm

lemma finrank_range_eval {N : ℕ} (i : Fin N) :
    2 ≤ Module.finrank ℝ (LinearMap.range
      (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin 3)) i).toLinearMap) := by
  have hsur : LinearMap.range
      (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin 3)) i).toLinearMap = ⊤ := by
    rw [LinearMap.range_eq_top]
    intro v
    refine ⟨WithLp.toLp 2 (fun j ↦ if j = i then v else 0), ?_⟩
    simp
  rw [hsur, finrank_top, finrank_euclideanSpace_fin]
  norm_num

lemma finrank_range_sub {N : ℕ} {a b : Fin N} (hab : a ≠ b) :
    2 ≤ Module.finrank ℝ (LinearMap.range
      ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin 3)) a -
        PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin 3)) b).toLinearMap)) := by
  have hsur : LinearMap.range
      ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin 3)) a -
        PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin 3)) b).toLinearMap) = ⊤ := by
    rw [LinearMap.range_eq_top]
    intro v
    refine ⟨WithLp.toLp 2 (fun j ↦ if j = a then v else 0), ?_⟩
    simp [hab.symm]
  rw [hsur, finrank_top, finrank_euclideanSpace_fin]
  norm_num

/-- `regularSet N R` is path-connected for all `N, M`. -/
theorem isPathConnected_regularSet (N : ℕ) {M : ℕ}
    (R : Fin M → EuclideanSpace ℝ (Fin 3)) : IsPathConnected (regularSet N R) := by
  let e : Config N ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (3 * N)) := configEquivEuclidean N
  let ι := (Fin N × Fin M) ⊕ {p : Fin N × Fin N // p.1 < p.2}
  let L : ι → Config N →ᵃ[ℝ] EuclideanSpace ℝ (Fin 3) := fun s ↦ match s with
    | Sum.inl (i, l) =>
        (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin 3)) i).toAffineMap -
          AffineMap.const ℝ (Config N) (R l)
    | Sum.inr ⟨(a, b), _⟩ =>
        (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin 3)) a -
          PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin 3)) b).toAffineMap
  let A : ι → EuclideanSpace ℝ (Fin (3 * N)) →ᵃ[ℝ] EuclideanSpace ℝ (Fin 3) :=
    fun s ↦ (L s).comp e.symm.toAffineEquiv.toAffineMap
  have hrank : ∀ s : ι, 2 ≤ Module.finrank ℝ (LinearMap.range (A s).linear) := fun s ↦ by
    have hrg : LinearMap.range (A s).linear = LinearMap.range (L s).linear := by
      ext v
      simp only [LinearMap.mem_range, A, AffineMap.comp_linear, LinearMap.comp_apply]
      exact ⟨fun ⟨y, hy⟩ ↦ ⟨e.symm y, hy⟩,
        fun ⟨x, hx⟩ ↦ ⟨e x, by change (L s).linear (e.symm (e x)) = v; rwa [e.symm_apply_apply]⟩⟩
    rw [hrg]
    rcases s with ⟨i, l⟩ | ⟨⟨a, b⟩, hab⟩
    · have hlin : (L (Sum.inl (i, l))).linear =
          (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin 3)) i).toLinearMap := by
        ext x; simp [L]
      rw [hlin]
      exact finrank_range_eval i
    · exact finrank_range_sub hab.ne
  have hpc := isPathConnected_avoid_affine_range A hrank
  have himg : e.symm '' {y : EuclideanSpace ℝ (Fin (3 * N)) | ∀ s : ι, A s y ≠ 0} =
      regularSet N R := by
    ext x
    simp only [mem_image, mem_ofPred_eq, mem_regularSet]
    constructor
    · rintro ⟨y, hy, rfl⟩
      refine ⟨fun i l h ↦ hy (Sum.inl (i, l)) ?_, fun a b hab h ↦ ?_⟩
      · simp [A, L, h]
      · rcases lt_or_gt_of_ne hab with hlt | hgt
        · exact hy (Sum.inr ⟨(a, b), hlt⟩) (by simp [A, L, h])
        · exact hy (Sum.inr ⟨(b, a), hgt⟩) (by simp [A, L, h.symm])
    · intro hx
      refine ⟨e x, fun s h0 ↦ ?_, e.symm_apply_apply x⟩
      rcases s with ⟨i, l⟩ | ⟨⟨a, b⟩, hab⟩
      · exact hx.1 i l (sub_eq_zero.mp (by simpa [A, L] using h0))
      · exact hx.2 a b hab.ne (sub_eq_zero.mp (by simpa [A, L] using h0))
  rw [← himg]
  exact hpc.image e.symm.continuous

/-- `regularSet N R` is preconnected for all `N, M`. -/
theorem isPreconnected_regularSet (N : ℕ) {M : ℕ}
    (R : Fin M → EuclideanSpace ℝ (Fin 3)) : IsPreconnected (regularSet N R) :=
  (IsPathConnected.isConnected (isPathConnected_regularSet N R)).isPreconnected

/-- `pairRegularSet R j k` is path-connected for all `N, M, j, k`. -/
theorem isPathConnected_pairRegularSet {N M : ℕ}
    (R : Fin M → EuclideanSpace ℝ (Fin 3)) (j k : Fin N) :
    IsPathConnected (pairRegularSet R j k) := by
  let e : Config N ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (3 * N)) := configEquivEuclidean N
  let ι := (Fin N × Fin M) ⊕ {p : Fin N × Fin N // p.1 < p.2 ∧ ({p.1, p.2} : Set (Fin N)) ≠ {j, k}}
  let L : ι → Config N →ᵃ[ℝ] EuclideanSpace ℝ (Fin 3) := fun s ↦ match s with
    | Sum.inl (i, l) =>
        (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin 3)) i).toAffineMap -
          AffineMap.const ℝ (Config N) (R l)
    | Sum.inr ⟨(a, b), _⟩ =>
        (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin 3)) a -
          PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin 3)) b).toAffineMap
  let A : ι → EuclideanSpace ℝ (Fin (3 * N)) →ᵃ[ℝ] EuclideanSpace ℝ (Fin 3) :=
    fun s ↦ (L s).comp e.symm.toAffineEquiv.toAffineMap
  have hrank : ∀ s : ι, 2 ≤ Module.finrank ℝ (LinearMap.range (A s).linear) := fun s ↦ by
    have hrg : LinearMap.range (A s).linear = LinearMap.range (L s).linear := by
      ext v
      simp only [LinearMap.mem_range, A, AffineMap.comp_linear, LinearMap.comp_apply]
      exact ⟨fun ⟨y, hy⟩ ↦ ⟨e.symm y, hy⟩,
        fun ⟨x, hx⟩ ↦ ⟨e x, by change (L s).linear (e.symm (e x)) = v; rwa [e.symm_apply_apply]⟩⟩
    rw [hrg]
    rcases s with ⟨i, l⟩ | ⟨⟨a, b⟩, hab, _⟩
    · have hlin : (L (Sum.inl (i, l))).linear =
          (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin 3)) i).toLinearMap := by
        ext x; simp [L]
      rw [hlin]
      exact finrank_range_eval i
    · exact finrank_range_sub hab.ne
  have hpc := isPathConnected_avoid_affine_range A hrank
  have himg : e.symm '' {y : EuclideanSpace ℝ (Fin (3 * N)) | ∀ s : ι, A s y ≠ 0} =
      pairRegularSet R j k := by
    ext x
    simp only [mem_image, mem_ofPred_eq, mem_pairRegularSet]
    constructor
    · rintro ⟨y, hy, rfl⟩
      refine ⟨fun i l h ↦ hy (Sum.inl (i, l)) ?_, fun a b hab hset h ↦ ?_⟩
      · simp [A, L, h]
      · rcases lt_or_gt_of_ne hab with hlt | hgt
        · exact hy (Sum.inr ⟨(a, b), hlt, hset⟩) (by simp [A, L, h])
        · exact hy (Sum.inr ⟨(b, a), hgt, by rwa [Set.pair_comm]⟩)
            (by simp [A, L, h.symm])
    · intro hx
      refine ⟨e x, fun s h0 ↦ ?_, e.symm_apply_apply x⟩
      rcases s with ⟨i, l⟩ | ⟨⟨a, b⟩, hab, hset⟩
      · exact hx.1 i l (sub_eq_zero.mp (by simpa [A, L] using h0))
      · exact hx.2 a b hab.ne hset (sub_eq_zero.mp (by simpa [A, L] using h0))
  rw [← himg]
  exact hpc.image e.symm.continuous

/-- `pairRegularSet R j k` is preconnected for all `N, M, j, k`. -/
theorem isPreconnected_pairRegularSet {N M : ℕ}
    (R : Fin M → EuclideanSpace ℝ (Fin 3)) (j k : Fin N) :
    IsPreconnected (pairRegularSet R j k) :=
  (IsPathConnected.isConnected (isPathConnected_pairRegularSet R j k)).isPreconnected

/-- Equivalence between `Fin (N - 2)` and indices in `Fin N` distinct from `j` and `k`. -/
noncomputable def otherPairEquiv {N : ℕ} {j k : Fin N} (hjk : j ≠ k) :
    Fin (N - 2) ≃ {i : Fin N // i ≠ j ∧ i ≠ k} := by
  refine (Fintype.equivFinOfCardEq ?_).symm
  have hcard : ({j, k} : Finset (Fin N)).card = 2 := Finset.card_pair hjk
  have heq : (Finset.univ.filter fun i : Fin N ↦ i ≠ j ∧ i ≠ k) =
      Finset.univ \ {j, k} := by
    ext i; simp [not_or]
  rw [Fintype.card_subtype, heq, Finset.card_sdiff_of_subset (Finset.subset_univ _),
    Finset.card_univ, Fintype.card_fin, hcard]

/-- `pairDiagonalSet R j k` is path-connected whenever `j ≠ k`. -/
theorem isPathConnected_pairDiagonalSet {N M : ℕ}
    (R : Fin M → EuclideanSpace ℝ (Fin 3)) {j k : Fin N} (hjk : j ≠ k) :
    IsPathConnected (pairDiagonalSet R j k) := by
  have hN2 : 2 ≤ N := by
    have : 1 < Fintype.card (Fin N) := Fintype.one_lt_card_iff.mpr ⟨j, k, hjk⟩
    simp only [Fintype.card_fin] at this; omega
  have hN1 : 1 ≤ N - 1 := by omega
  let e_oth := otherPairEquiv hjk
  let diagEmb : Config (N - 1) →ₗ[ℝ] Config N :=
    { toFun := fun y ↦ WithLp.toLp 2 fun i : Fin N ↦
        if hi : i = j ∨ i = k then y ⟨0, hN1⟩
        else y ⟨1 + (e_oth.symm ⟨i, not_or.mp hi⟩).1, by
          have := (e_oth.symm ⟨i, not_or.mp hi⟩).isLt; omega⟩
      map_add' := fun y₁ y₂ ↦ by ext i a; by_cases hi : i = j ∨ i = k <;> simp [hi]
      map_smul' := fun c y ↦ by ext i a; by_cases hi : i = j ∨ i = k <;> simp [hi] }
  have hdiag_mem : ∀ y : Config (N - 1), diagEmb y j = diagEmb y k := fun y ↦ by
    ext a; simp [diagEmb]
  let e_red := (configEquivEuclidean (N - 1)).symm
  let ι := (Fin N × Fin M) ⊕ {p : Fin N × Fin N // p.1 < p.2 ∧ ({p.1, p.2} : Set (Fin N)) ≠ {j, k}}
  let L : ι → Config (N - 1) →ᵃ[ℝ] EuclideanSpace ℝ (Fin 3) := fun s ↦ match s with
    | Sum.inl (i, l) =>
        ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin 3)) i).toLinearMap.comp
          diagEmb).toAffineMap - AffineMap.const ℝ (Config (N - 1)) (R l)
    | Sum.inr ⟨(a, b), _⟩ =>
        (((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin 3)) a -
          PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin 3)) b).toLinearMap).comp
            diagEmb).toAffineMap
  let A : ι → EuclideanSpace ℝ (Fin (3 * (N - 1))) →ᵃ[ℝ] EuclideanSpace ℝ (Fin 3) :=
    fun s ↦ (L s).comp e_red.toAffineEquiv.toAffineMap
  have hrank : ∀ s : ι, 2 ≤ Module.finrank ℝ (LinearMap.range (A s).linear) := fun s ↦ by
    have hrg : LinearMap.range (A s).linear = LinearMap.range (L s).linear := by
      ext v
      simp only [LinearMap.mem_range, A, AffineMap.comp_linear, LinearMap.comp_apply]
      exact ⟨fun ⟨y, hy⟩ ↦ ⟨e_red y, hy⟩,
        fun ⟨x, hx⟩ ↦ ⟨e_red.symm x, by
          change (L s).linear (e_red (e_red.symm x)) = v; rwa [e_red.apply_symm_apply]⟩⟩
    rw [hrg]
    have hsur : LinearMap.range (L s).linear = ⊤ := by
      rw [LinearMap.range_eq_top]
      intro v
      rcases s with ⟨i, l⟩ | ⟨⟨a, b⟩, hab, hset⟩
      · refine ⟨WithLp.toLp 2 (fun _ ↦ v), ?_⟩
        change diagEmb (WithLp.toLp 2 fun _ ↦ v) i - 0 = v
        simp only [sub_zero, diagEmb, LinearMap.coe_mk, AddHom.coe_mk]
        by_cases hi : i = j ∨ i = k <;> simp [hi]
      · have hnot : ¬ (a ∈ ({j, k} : Set (Fin N)) ∧ b ∈ ({j, k} : Set (Fin N))) := by
          intro ⟨ha, hb⟩
          apply hset
          ext t
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb ⊢
          rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
          · exact absurd rfl hab.ne
          · tauto
          · tauto
          · exact absurd rfl hab.ne
        by_cases ha : a = j ∨ a = k
        · have hb : b ≠ j ∧ b ≠ k := by
            simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hnot
            tauto
          let idx : Fin (N - 1) := ⟨1 + (e_oth.symm ⟨b, hb⟩).1, by
            have := (e_oth.symm ⟨b, hb⟩).isLt; omega⟩
          let w : Config (N - 1) := WithLp.toLp 2 (fun m ↦ if m = idx then -v else 0)
          refine ⟨w, ?_⟩
          have h0_ne : (⟨0, hN1⟩ : Fin (N - 1)) ≠ idx :=
            Fin.ne_of_val_ne (by dsimp [idx]; omega)
          change diagEmb w a - diagEmb w b = v
          have hwa : diagEmb w a = 0 := by
            simp only [diagEmb, LinearMap.coe_mk, AddHom.coe_mk, ha, ↓reduceDIte, w]
            exact ite_eq_right_iff.mpr fun h ↦ absurd h h0_ne
          have hwb : diagEmb w b = -v := by
            simp only [diagEmb, LinearMap.coe_mk, AddHom.coe_mk, not_or.mpr hb, ↓reduceDIte, w]
            exact ite_eq_left_iff.mpr fun h ↦ absurd (Fin.ext (by simp [idx])) h
          rw [hwa, hwb, zero_sub, neg_neg]
        · have ha' : a ≠ j ∧ a ≠ k := not_or.mp ha
          let idxa : Fin (N - 1) := ⟨1 + (e_oth.symm ⟨a, ha'⟩).1, by
            have := (e_oth.symm ⟨a, ha'⟩).isLt; omega⟩
          let w : Config (N - 1) := WithLp.toLp 2 (fun m ↦ if m = idxa then v else 0)
          refine ⟨w, ?_⟩
          have h0_ne : (⟨0, hN1⟩ : Fin (N - 1)) ≠ idxa :=
            Fin.ne_of_val_ne (by dsimp [idxa]; omega)
          change diagEmb w a - diagEmb w b = v
          have hwa : diagEmb w a = v := by
            simp only [diagEmb, LinearMap.coe_mk, AddHom.coe_mk, ha, ↓reduceDIte, w]
            exact ite_eq_left_iff.mpr fun h ↦ absurd (Fin.ext (by simp [idxa])) h
          have hwb : diagEmb w b = 0 := by
            by_cases hb : b = j ∨ b = k
            · simp only [diagEmb, LinearMap.coe_mk, AddHom.coe_mk, hb, ↓reduceDIte, w]
              exact ite_eq_right_iff.mpr fun h ↦ absurd h h0_ne
            · have hne : idxa ≠ ⟨1 + (e_oth.symm ⟨b, not_or.mp hb⟩).1, by
                  have := (e_oth.symm ⟨b, not_or.mp hb⟩).isLt; omega⟩ := by
                intro heq
                have hval : (e_oth.symm ⟨a, ha'⟩).1 =
                    (e_oth.symm ⟨b, not_or.mp hb⟩).1 := by
                  have := congrArg Fin.val heq
                  simpa [idxa] using this
                have heq_sub : (⟨a, ha'⟩ : {i : Fin N // i ≠ j ∧ i ≠ k}) =
                    ⟨b, not_or.mp hb⟩ := e_oth.symm.injective (Fin.ext hval)
                exact hab.ne (congrArg Subtype.val heq_sub)
              simp only [diagEmb, LinearMap.coe_mk, AddHom.coe_mk, hb, ↓reduceDIte, w]
              exact ite_eq_right_iff.mpr fun h ↦ absurd h hne.symm
          rw [hwa, hwb, sub_zero]
    rw [hsur, finrank_top, finrank_euclideanSpace_fin]
    norm_num
  have hpc := isPathConnected_avoid_affine_range A hrank
  have himg : (fun z ↦ diagEmb (e_red z)) ''
      {y : EuclideanSpace ℝ (Fin (3 * (N - 1))) | ∀ s : ι, A s y ≠ 0} = pairDiagonalSet R j k := by
    ext x
    simp only [mem_image, mem_ofPred_eq, mem_pairDiagonalSet, mem_pairRegularSet]
    constructor
    · rintro ⟨y, hy, rfl⟩
      refine ⟨⟨fun i l h ↦ hy (Sum.inl (i, l)) ?_, fun a b hab hset h ↦ ?_⟩, hdiag_mem _⟩
      · simp [A, L, h]
      · rcases lt_or_gt_of_ne hab with hlt | hgt
        · exact hy (Sum.inr ⟨(a, b), hlt, hset⟩) (by simp [A, L, h])
        · exact hy (Sum.inr ⟨(b, a), hgt, by rwa [Set.pair_comm]⟩)
            (by simp [A, L, h.symm])
    · rintro ⟨⟨hx1, hx2⟩, hjk_eq⟩
      let y0 : Config (N - 1) := WithLp.toLp 2 fun m : Fin (N - 1) ↦
        if hm : m.1 = 0 then x j
        else x (e_oth ⟨m.1 - 1, by omega⟩).1
      have hdiag_y0 : diagEmb y0 = x := by
        ext i c
        dsimp only [diagEmb]
        by_cases hi : i = j ∨ i = k
        · rcases hi with rfl | rfl <;> simp [y0, hjk_eq]
        · have hi' : i ≠ j ∧ i ≠ k := not_or.mp hi
          simp only [LinearMap.coe_mk, AddHom.coe_mk, hi, ↓reduceDIte, y0]
          have hne0 : (1 + (e_oth.symm ⟨i, hi'⟩).1) ≠ 0 := by omega
          simp only [hne0, ↓reduceDIte]
          have hfin : (⟨1 + (e_oth.symm ⟨i, hi'⟩).1 - 1, by omega⟩ : Fin (N - 2)) =
              e_oth.symm ⟨i, hi'⟩ := Fin.ext (by simp)
          rw [hfin, Equiv.apply_symm_apply]
      refine ⟨e_red.symm y0, fun s h0 ↦ ?_, by simp [hdiag_y0]⟩
      rcases s with ⟨i, l⟩ | ⟨⟨a, b⟩, hab, hset⟩
      · exact hx1 i l (sub_eq_zero.mp (by simpa [A, L, hdiag_y0] using h0))
      · exact hx2 a b hab.ne hset (sub_eq_zero.mp (by simpa [A, L, hdiag_y0] using h0))
  rw [← himg]
  have hcont : Continuous (fun z ↦ diagEmb (e_red z)) :=
    (LinearMap.continuous_of_finiteDimensional diagEmb).comp e_red.continuous
  exact hpc.image hcont

/-- `pairDiagonalSet R j k` is preconnected whenever `j ≠ k`. -/
theorem isPreconnected_pairDiagonalSet {N M : ℕ}
    (R : Fin M → EuclideanSpace ℝ (Fin 3)) {j k : Fin N} (hjk : j ≠ k) :
    IsPreconnected (pairDiagonalSet R j k) :=
  (IsPathConnected.isConnected (isPathConnected_pairDiagonalSet R hjk)).isPreconnected

end DomainConnectedness

/-! ### Section 2: Isotropic Pair Coordinates and Uniqueness of Analytic Representations -/

section IsotropicCoordinates

lemma proj3_add {d : ℕ} (x y : EuclideanSpace ℝ (Fin (3 + d))) :
    proj3 (x + y) = proj3 x + proj3 y := by
  ext i; simp [proj3_apply]

lemma projY_add {d : ℕ} (x y : EuclideanSpace ℝ (Fin (3 + d))) :
    projY (x + y) = projY x + projY y := by
  ext m; simp [projY_apply]

lemma proj3_smul {d : ℕ} (r : ℝ) (x : EuclideanSpace ℝ (Fin (3 + d))) :
    proj3 (r • x) = r • proj3 x := by
  ext i; simp [proj3_apply]

lemma projY_smul {d : ℕ} (r : ℝ) (x : EuclideanSpace ℝ (Fin (3 + d))) :
    projY (r • x) = r • projY x := by
  ext m; simp [projY_apply]

/-- Orthogonal pair-coalescence linear isometry `Config N ≃ₗᵢ[ℝ] ℝ^{3 + 3(N-1)}` sending
`x` to `((√2)⁻¹ • (x j - x k), (√2)⁻¹ • (x j + x k), (x_i)_{i ≠ j, k})`. -/
def pairIsoEquiv {N : ℕ} {j k : Fin N} (hjk : j ≠ k) :
    Config N ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (3 + 3 * (N - 1))) :=
  have hN2 : 2 ≤ N := by
    have : 1 < Fintype.card (Fin N) := Fintype.one_lt_card_iff.mpr ⟨j, k, hjk⟩
    simp only [Fintype.card_fin] at this; omega
  have hN1 : 1 ≤ N - 1 := by omega
  let e_oth := otherPairEquiv hjk
  let fwd : Config N →ₗ[ℝ] EuclideanSpace ℝ (Fin (3 + 3 * (N - 1))) :=
    { toFun := fun x ↦ pair3d ((Real.sqrt 2)⁻¹ • (x j - x k)) (configEquivEuclidean (N - 1)
        (WithLp.toLp 2 fun m : Fin (N - 1) ↦
          if hm : m.1 = 0 then (Real.sqrt 2)⁻¹ • (x j + x k)
          else x (e_oth ⟨m.1 - 1, by omega⟩).1))
      map_add' := fun x₁ x₂ ↦ by
        rw [← pair3d_proj (pair3d _ _ + pair3d _ _)]
        congr 1
        · ext c; simp [proj3_add, smul_add, add_sub_add_comm]
        · rw [projY_add, projY_pair3d, projY_pair3d, ← map_add]
          congr 1; ext m c
          simp only [WithLp.ofLp_add, Pi.add_apply]
          by_cases hm : m.1 = 0
          · simp [hm, smul_add]; ring
          · simp [hm]
      map_smul' := fun r x ↦ by
        change pair3d _ _ = r • pair3d _ _
        rw [← pair3d_proj (r • pair3d _ _), proj3_smul, proj3_pair3d, projY_smul, projY_pair3d,
          ← map_smul]
        congr 1
        · ext c; simp [smul_sub, smul_comm r]
        · congr 1; ext m c
          simp only [WithLp.ofLp_smul, Pi.smul_apply]
          by_cases hm : m.1 = 0
          · simp [hm, smul_add]; ring
          · simp [hm] }
  let inv : EuclideanSpace ℝ (Fin (3 + 3 * (N - 1))) →ₗ[ℝ] Config N :=
    { toFun := fun y ↦
        let r : EuclideanSpace ℝ (Fin 3) := proj3 y
        let z : Config (N - 1) := (configEquivEuclidean (N - 1)).symm (projY y)
        WithLp.toLp 2 fun i : Fin N ↦
          if hi : i = j then (Real.sqrt 2)⁻¹ • (z ⟨0, hN1⟩ + r)
          else if hik : i = k then (Real.sqrt 2)⁻¹ • (z ⟨0, hN1⟩ - r)
          else z ⟨1 + (e_oth.symm ⟨i, hi, hik⟩).1, by
            have := (e_oth.symm ⟨i, hi, hik⟩).isLt; omega⟩
      map_add' := fun y₁ y₂ ↦ by
        ext i c
        simp only [WithLp.ofLp_add, Pi.add_apply, proj3_add, projY_add, map_add]
        by_cases hij : i = j
        · simp [hij, smul_add]; ring
        · by_cases hik : i = k
          · simp [hik, hjk.symm]; ring
          · simp [hij, hik]
      map_smul' := fun c y ↦ by
        ext i a
        simp only [RingHom.id_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
          proj3_smul, projY_smul, map_smul]
        by_cases hij : i = j
        · simp [hij, smul_add]; ring
        · by_cases hik : i = k
          · simp [hik, hjk.symm, smul_sub]; ring
          · simp [hij, hik] }
  { toLinearMap := fwd
    invFun := inv
    left_inv := fun x ↦ by
      ext i c
      have hsq2 : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = (2 : ℝ)⁻¹ := by
        rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]
      dsimp only [fwd, inv, LinearMap.coe_mk, AddHom.coe_mk]
      rw [proj3_pair3d, projY_pair3d, LinearIsometryEquiv.symm_apply_apply]
      by_cases hij : i = j
      · rw [hij]
        simp only [↓reduceDIte, WithLp.ofLp_smul, WithLp.ofLp_add, WithLp.ofLp_sub,
          Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul]
        calc (Real.sqrt 2)⁻¹ * ((Real.sqrt 2)⁻¹ * (x j c + x k c) +
                (Real.sqrt 2)⁻¹ * (x j c - x k c))
            = ((Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹) * (2 * x j c) := by ring
          _ = x j c := by rw [hsq2]; ring
      · by_cases hik : i = k
        · rw [hik]
          have hkj : k ≠ j := hjk.symm
          simp only [hkj, ↓reduceDIte]
          change (Real.sqrt 2)⁻¹ * ((Real.sqrt 2)⁻¹ * (x j c + x k c) -
              (Real.sqrt 2)⁻¹ * (x j c - x k c)) = x k c
          calc (Real.sqrt 2)⁻¹ * ((Real.sqrt 2)⁻¹ * (x j c + x k c) -
                  (Real.sqrt 2)⁻¹ * (x j c - x k c))
              = ((Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹) * (2 * x k c) := by ring
            _ = x k c := by rw [hsq2]; ring
        · simp only [hij, hik, ↓reduceDIte, Nat.add_eq_zero_iff, one_ne_zero, false_and]
          have heq : (⟨1 + (e_oth.symm ⟨i, hij, hik⟩).1 - 1, by omega⟩ : Fin (N - 2)) =
              e_oth.symm ⟨i, hij, hik⟩ := Fin.ext (by simp)
          rw [heq, Equiv.apply_symm_apply]
    right_inv := fun y ↦ by
      have hsq2 : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = (2 : ℝ)⁻¹ := by
        rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]
      change fwd (inv y) = y
      rw [← pair3d_proj (fwd (inv y))]
      conv_rhs => rw [← pair3d_proj y]
      congr 1
      · dsimp only [fwd, inv, LinearMap.coe_mk, AddHom.coe_mk]
        rw [proj3_pair3d]
        ext c
        simp only [↓reduceDIte, hjk.symm, WithLp.ofLp_smul, WithLp.ofLp_sub, WithLp.ofLp_add,
          Pi.smul_apply, Pi.sub_apply, Pi.add_apply, smul_eq_mul]
        calc (Real.sqrt 2)⁻¹ * ((Real.sqrt 2)⁻¹ *
                (((configEquivEuclidean (N - 1)).symm (projY y)) ⟨0, hN1⟩ c + proj3 y c) -
              (Real.sqrt 2)⁻¹ *
                (((configEquivEuclidean (N - 1)).symm (projY y)) ⟨0, hN1⟩ c - proj3 y c))
            = ((Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹) * (2 * proj3 y c) := by ring
          _ = proj3 y c := by rw [hsq2]; ring
      · dsimp only [fwd, inv, LinearMap.coe_mk, AddHom.coe_mk]
        rw [projY_pair3d]
        refine (LinearIsometryEquiv.eq_symm_apply (configEquivEuclidean (N - 1))).mp ?_
        ext m c
        dsimp only
        by_cases hm : m.1 = 0
        · have hm0 : m = ⟨0, hN1⟩ := Fin.ext hm
          subst hm0
          simp only [↓reduceDIte, hjk.symm, WithLp.ofLp_smul, WithLp.ofLp_add,
            WithLp.ofLp_sub, Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul]
          calc (Real.sqrt 2)⁻¹ * ((Real.sqrt 2)⁻¹ *
                  (((configEquivEuclidean (N - 1)).symm (projY y)) ⟨0, hN1⟩ c + proj3 y c) +
                (Real.sqrt 2)⁻¹ *
                  (((configEquivEuclidean (N - 1)).symm (projY y)) ⟨0, hN1⟩ c - proj3 y c))
              = ((Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹) *
                  (2 * ((configEquivEuclidean (N - 1)).symm (projY y)) ⟨0, hN1⟩ c) := by ring
            _ = ((configEquivEuclidean (N - 1)).symm (projY y)) ⟨0, hN1⟩ c := by rw [hsq2]; ring
        · have hoth := (e_oth ⟨m.1 - 1, by omega⟩).2
          simp only [hm, ↓reduceDIte, hoth.1, hoth.2]
          have hsym : e_oth.symm ⟨(e_oth ⟨m.1 - 1, by omega⟩).1, hoth⟩ =
              ⟨m.1 - 1, by omega⟩ := e_oth.symm_apply_apply _
          have hidx : (⟨1 + (e_oth.symm ⟨(e_oth ⟨m.1 - 1, by omega⟩).1, hoth⟩).1, by
              have := (e_oth.symm ⟨(e_oth ⟨m.1 - 1, by omega⟩).1, hoth⟩).isLt; omega⟩ :
              Fin (N - 1)) = m := by
            apply Fin.ext; simp only; rw [hsym]; dsimp only; omega
          rw [hidx]
    norm_map' := fun x ↦ by
      have hsq2 : ((Real.sqrt 2)⁻¹) ^ 2 = (2 : ℝ)⁻¹ := by
        rw [inv_pow, Real.sq_sqrt (by norm_num)]
      change ‖fwd x‖ = ‖x‖
      rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)]
      dsimp only [fwd, LinearMap.coe_mk, AddHom.coe_mk]
      rw [norm_pair3d_sq, (configEquivEuclidean (N - 1)).norm_map,
        PiLp.norm_sq_eq_of_L2 (fun _ : Fin (N - 1) ↦ EuclideanSpace ℝ (Fin 3))]
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (⟨0, hN1⟩ : Fin (N - 1)))]
      have h0_eq : ‖(WithLp.toLp 2 fun m : Fin (N - 1) ↦
            if hm : m.1 = 0 then (Real.sqrt 2)⁻¹ • (x j + x k)
            else x (e_oth ⟨m.1 - 1, by omega⟩).1) ⟨0, hN1⟩‖ ^ 2 =
          ‖(Real.sqrt 2)⁻¹ • (x j + x k)‖ ^ 2 := by simp
      have hsucc : ∑ m ∈ Finset.univ.erase (⟨0, hN1⟩ : Fin (N - 1)),
            ‖(WithLp.toLp 2 fun m : Fin (N - 1) ↦
              if hm : m.1 = 0 then (Real.sqrt 2)⁻¹ • (x j + x k)
              else x (e_oth ⟨m.1 - 1, by omega⟩).1) m‖ ^ 2 =
          ∑ m : Fin (N - 2), ‖x (e_oth m).1‖ ^ 2 := by
        symm
        refine Finset.sum_bij (fun (m : Fin (N - 2)) _ ↦ (⟨m.1 + 1, by omega⟩ : Fin (N - 1)))
          (fun m _ ↦ Finset.mem_erase.mpr ⟨Fin.ne_of_val_ne (by simp), Finset.mem_univ _⟩)
          (fun m₁ _ m₂ _ h ↦ Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
          (fun b hb ↦ by
            have hb0 : b.1 ≠ 0 := fun h0 ↦ (Finset.mem_erase.mp hb).1 (Fin.ext h0)
            exact ⟨⟨b.1 - 1, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩)
          (fun m _ ↦ by
            have hm0 : (⟨m.1 + 1, by omega⟩ : Fin (N - 1)).1 ≠ 0 := by simp
            simp only [hm0, ↓reduceDIte]
            exact congrArg (fun idx : Fin (N - 2) ↦ ‖x (e_oth idx).1‖ ^ 2)
              (Fin.ext rfl))
      have hpair_sq : ‖(Real.sqrt 2)⁻¹ • (x j - x k)‖ ^ 2 +
          ‖(Real.sqrt 2)⁻¹ • (x j + x k)‖ ^ 2 = ‖x j‖ ^ 2 + ‖x k‖ ^ 2 := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg (by positivity), mul_pow, mul_pow, hsq2]
        have hpar := parallelogram_law_with_norm ℝ (x j) (x k)
        linarith
      have hsum_oth : ∑ m : Fin (N - 2), ‖x (e_oth m).1‖ ^ 2 =
          ∑ i ∈ (Finset.univ \ ({j, k} : Finset (Fin N))), ‖x i‖ ^ 2 := by
        conv_rhs => rw [← Finset.sum_coe_sort]
        refine Fintype.sum_equiv
          (e_oth.trans (Equiv.subtypeEquivRight fun i ↦ by simp [not_or])) _ _ fun _ ↦ rfl
      have hsum_N : ‖x j‖ ^ 2 + ‖x k‖ ^ 2 +
          ∑ i ∈ (Finset.univ \ ({j, k} : Finset (Fin N))), ‖x i‖ ^ 2 = ‖x‖ ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin 3)) x,
          ← Finset.sum_sdiff (Finset.subset_univ ({j, k} : Finset _)), Finset.sum_pair hjk]
        ring
      rw [h0_eq, hsucc, hsum_oth]
      linarith [hpair_sq, hsum_N] }

@[simp] theorem proj3_pairIsoEquiv {N : ℕ} {j k : Fin N} (hjk : j ≠ k) (x : Config N) :
    proj3 (pairIsoEquiv hjk x) = (Real.sqrt 2)⁻¹ • (x j - x k) := by
  change proj3 (pair3d ((Real.sqrt 2)⁻¹ • (x j - x k)) _) = _
  rw [proj3_pair3d]

theorem norm_proj3_pairIsoEquiv {N : ℕ} {j k : Fin N} (hjk : j ≠ k) (x : Config N) :
    ‖proj3 (pairIsoEquiv hjk x)‖ = (Real.sqrt 2)⁻¹ * ‖x j - x k‖ := by
  rw [proj3_pairIsoEquiv, norm_smul, Real.norm_of_nonneg (by positivity)]

theorem pairIsoEquiv_mem_pairDiagonalSet_iff {N M : ℕ}
    (R : Fin M → EuclideanSpace ℝ (Fin 3)) {j k : Fin N} (hjk : j ≠ k) (x : Config N) :
    x ∈ pairDiagonalSet R j k ↔
      proj3 (pairIsoEquiv hjk x) = 0 ∧ x ∈ pairRegularSet R j k := by
  rw [mem_pairDiagonalSet, proj3_pairIsoEquiv, smul_eq_zero,
    inv_eq_zero, Real.sqrt_eq_zero (by norm_num)]
  simp [sub_eq_zero, and_comm]

theorem measurePreserving_pairIsoEquiv {N : ℕ} {j k : Fin N} (hjk : j ≠ k) :
    MeasurePreserving (pairIsoEquiv hjk) volume volume :=
  (pairIsoEquiv hjk).measurePreserving

/-- Orthogonal projection of `x : Config N` onto `pairCoincidenceSet j k`, replacing both
`x j` and `x k` by their midpoint `(1 / 2) • (x j + x k)`. -/
def pairDiagProj {N : ℕ} (j k : Fin N) (x : Config N) : Config N :=
  let mid : EuclideanSpace ℝ (Fin 3) := (1 / 2 : ℝ) • (x j + x k)
  updateParticle (updateParticle x j mid) k mid

lemma pairDiagProj_mem {N : ℕ} (j k : Fin N) (x : Config N) :
    pairDiagProj j k x ∈ pairCoincidenceSet j k := by
  rw [mem_pairCoincidenceSet]
  by_cases hjk : j = k
  · subst hjk; rfl
  · simp [pairDiagProj, updateParticle_of_ne _ hjk]

lemma pairDiagProj_eq_self {N : ℕ} {j k : Fin N} {x : Config N}
    (hx : x ∈ pairCoincidenceSet j k) : pairDiagProj j k x = x := by
  rw [mem_pairCoincidenceSet] at hx
  ext i c
  dsimp only [pairDiagProj]
  by_cases hik : i = k
  · subst hik; simp [hx]; ring
  · rw [updateParticle_of_ne _ hik]
    by_cases hij : i = j
    · subst hij; simp [hx]; ring
    · rw [updateParticle_of_ne _ hij]

lemma dist_pairDiagProj_le {N : ℕ} {j k : Fin N} (hjk : j ≠ k) {x₀ : Config N}
    (hx₀ : x₀ ∈ pairCoincidenceSet j k) (x : Config N) :
    dist (pairDiagProj j k x) x₀ ≤ dist x x₀ := by
  rw [mem_pairCoincidenceSet] at hx₀
  rw [dist_eq_norm, dist_eq_norm, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
    PiLp.norm_sq_eq_of_L2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin 3)) (pairDiagProj j k x - x₀),
    PiLp.norm_sq_eq_of_L2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin 3)) (x - x₀),
    ← Finset.sum_sdiff (Finset.subset_univ ({j, k} : Finset (Fin N))),
    ← Finset.sum_sdiff (Finset.subset_univ ({j, k} : Finset (Fin N))),
    Finset.sum_pair hjk, Finset.sum_pair hjk]
  have hoth : ∑ i ∈ (Finset.univ \ ({j, k} : Finset (Fin N))),
      ‖(pairDiagProj j k x - x₀) i‖ ^ 2 =
      ∑ i ∈ (Finset.univ \ ({j, k} : Finset (Fin N))), ‖(x - x₀) i‖ ^ 2 := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi' : i ∉ ({j, k} : Finset (Fin N)) := (Finset.mem_sdiff.mp hi).2
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi'
    change ‖pairDiagProj j k x i - x₀ i‖ ^ 2 = ‖x i - x₀ i‖ ^ 2
    simp [pairDiagProj, updateParticle_of_ne _ hi'.1, updateParticle_of_ne _ hi'.2]
  have hjk_le : ‖(pairDiagProj j k x - x₀) j‖ ^ 2 + ‖(pairDiagProj j k x - x₀) k‖ ^ 2 ≤
      ‖(x - x₀) j‖ ^ 2 + ‖(x - x₀) k‖ ^ 2 := by
    have hj_eq : (pairDiagProj j k x - x₀) j = (1 / 2 : ℝ) • ((x j - x₀ j) + (x k - x₀ k)) := by
      change pairDiagProj j k x j - x₀ j = _
      simp only [pairDiagProj, updateParticle_of_ne _ hjk, updateParticle_self]
      rw [← hx₀]; ext c; simp; ring
    have hk_eq : (pairDiagProj j k x - x₀) k = (1 / 2 : ℝ) • ((x j - x₀ j) + (x k - x₀ k)) := by
      change pairDiagProj j k x k - x₀ k = _
      simp only [pairDiagProj, updateParticle_self]
      rw [← hx₀]; ext c; simp; ring
    change _ ≤ ‖x j - x₀ j‖ ^ 2 + ‖x k - x₀ k‖ ^ 2
    rw [hj_eq, hk_eq, norm_smul, Real.norm_of_nonneg (by positivity), mul_pow]
    have hpar := parallelogram_law_with_norm ℝ (x j - x₀ j) (x k - x₀ k)
    linarith [sq_nonneg ‖(x j - x₀ j) - (x k - x₀ k)‖]
  linarith

/-- **Uniqueness of real-analytic pair representations**: if two real-analytic representations
`ξ₁ + ‖x j - x k‖ η₁` and `ξ₂ + ‖x j - x k‖ η₂` agree a.e. on an open connected set `Ω` meeting
`pairCoincidenceSet j k`, then `ξ₁ = ξ₂` and `η₁ = η₂` everywhere on `Ω`. -/
theorem pairRepresentation_unique {N : ℕ} {j k : Fin N} (hjk : j ≠ k)
    {Ω : Set (Config N)} (hΩ : IsOpen Ω) (hΩ_conn : IsPreconnected Ω)
    (hΩ_diag : (Ω ∩ pairCoincidenceSet j k).Nonempty)
    {ξ₁ η₁ ξ₂ η₂ : Config N → ℂ}
    (hξ₁ : AnalyticOnNhd ℝ ξ₁ Ω) (hη₁ : AnalyticOnNhd ℝ η₁ Ω)
    (hξ₂ : AnalyticOnNhd ℝ ξ₂ Ω) (hη₂ : AnalyticOnNhd ℝ η₂ Ω)
    (heq_ae : (fun x ↦ ξ₁ x + (‖x j - x k‖ : ℂ) * η₁ x) =ᵐ[volume.restrict Ω]
      fun x ↦ ξ₂ x + (‖x j - x k‖ : ℂ) * η₂ x) :
    EqOn ξ₁ ξ₂ Ω ∧ EqOn η₁ η₂ Ω := by
  have hcont_1 : ContinuousOn (fun x ↦ ξ₁ x + (‖x j - x k‖ : ℂ) * η₁ x) Ω := by
    have hnorm : Continuous (fun x : Config N ↦ (‖x j - x k‖ : ℂ)) :=
      Complex.continuous_ofReal.comp
        ((PiLp.continuous_apply 2 _ j).sub (PiLp.continuous_apply 2 _ k)).norm
    exact hξ₁.continuousOn.add (hnorm.continuousOn.mul hη₁.continuousOn)
  have hcont_2 : ContinuousOn (fun x ↦ ξ₂ x + (‖x j - x k‖ : ℂ) * η₂ x) Ω := by
    have hnorm : Continuous (fun x : Config N ↦ (‖x j - x k‖ : ℂ)) :=
      Complex.continuous_ofReal.comp
        ((PiLp.continuous_apply 2 _ j).sub (PiLp.continuous_apply 2 _ k)).norm
    exact hξ₂.continuousOn.add (hnorm.continuousOn.mul hη₂.continuousOn)
  have heq_pt : EqOn (fun x ↦ ξ₁ x + (‖x j - x k‖ : ℂ) * η₁ x)
      (fun x ↦ ξ₂ x + (‖x j - x k‖ : ℂ) * η₂ x) Ω :=
    Measure.eqOn_open_of_ae_eq heq_ae hΩ hcont_1 hcont_2
  rcases hΩ_diag with ⟨x₀, hx₀_Ω, hx₀_diag⟩
  obtain ⟨r₀, hr₀, hball⟩ := Metric.isOpen_iff.mp hΩ x₀ hx₀_Ω
  have heq_ball : ∀ x ∈ ball x₀ (r₀ / 4), ξ₁ x = ξ₂ x ∧ η₁ x = η₂ x := by
    have hdiff : ∀ x ∈ ball x₀ (r₀ / 4) \ pairCoincidenceSet j k,
        ξ₁ x = ξ₂ x ∧ η₁ x = η₂ x := fun x ⟨hx_ball, hx_ne⟩ ↦ by
      rw [mem_pairCoincidenceSet] at hx_ne
      let x_diag : Config N := pairDiagProj j k x
      let u : EuclideanSpace ℝ (Fin 3) := x j - x k
      let d_vec : Config N := updateParticle (updateParticle 0 j u) k (-u)
      have hu_ne : u ≠ 0 := sub_ne_zero.mpr hx_ne
      have hd_j : d_vec j = u := by simp [d_vec, updateParticle_of_ne _ hjk]
      have hd_k : d_vec k = -u := by simp [d_vec]
      have hx_eq : x_diag + (1 / 2 : ℝ) • d_vec = x := by
        ext i c
        by_cases hik : i = k
        · subst hik
          simp only [x_diag, pairDiagProj, d_vec, WithLp.ofLp_add, WithLp.ofLp_smul,
            WithLp.ofLp_sub, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
            updateParticle_self, WithLp.ofLp_neg, Pi.neg_apply, u]
          ring
        · by_cases hij : i = j
          · subst hij
            simp only [x_diag, pairDiagProj, d_vec, WithLp.ofLp_add, WithLp.ofLp_smul,
              WithLp.ofLp_sub, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
              updateParticle_of_ne _ hik, updateParticle_self, u]
            ring
          · simp [x_diag, pairDiagProj, d_vec, updateParticle_of_ne _ hik,
              updateParticle_of_ne _ hij]
      have hdiag_dist : dist x_diag x₀ < r₀ / 4 :=
        (dist_pairDiagProj_le hjk hx₀_diag x).trans_lt (mem_ball.mp hx_ball)
      have hd_norm : ‖d_vec‖ < r₀ / 2 := by
        have hsq : ‖d_vec‖ ^ 2 = 2 * ‖u‖ ^ 2 := by
          rw [PiLp.norm_sq_eq_of_L2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin 3)) d_vec,
            ← Finset.sum_sdiff (Finset.subset_univ ({j, k} : Finset (Fin N))),
            Finset.sum_pair hjk]
          have hoth : ∑ i ∈ (Finset.univ \ ({j, k} : Finset (Fin N))), ‖d_vec i‖ ^ 2 = 0 :=
            Finset.sum_eq_zero fun i hi ↦ by
              have hi' : i ∉ ({j, k} : Finset (Fin N)) := (Finset.mem_sdiff.mp hi).2
              simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi'
              simp [d_vec, updateParticle_of_ne _ hi'.1, updateParticle_of_ne _ hi'.2]
          rw [hd_j, hd_k, norm_neg, hoth]; ring
        have hu_le : ‖u‖ ≤ 2 * dist x x₀ := by
          have hj_le : ‖x j - x₀ j‖ ≤ dist x x₀ := by
            rw [dist_eq_norm]; exact PiLp.norm_apply_le (x - x₀) j
          have hk_le : ‖x k - x₀ k‖ ≤ dist x x₀ := by
            rw [dist_eq_norm]; exact PiLp.norm_apply_le (x - x₀) k
          have hux : u = (x j - x₀ j) - (x k - x₀ k) := by
            have := (mem_pairCoincidenceSet j k x₀).mp hx₀_diag
            ext c; simp [u, this]
          rw [hux]
          exact (norm_sub_le _ _).trans (by linarith)
        have hu_lt : ‖u‖ < r₀ / 2 := hu_le.trans_lt (by linarith [mem_ball.mp hx_ball])
        have hd_le_sq : ‖d_vec‖ ^ 2 ≤ (2 * ‖u‖) ^ 2 := by linarith [sq_nonneg ‖u‖]
        have hd_le : ‖d_vec‖ ≤ 2 * ‖u‖ := by
          nlinarith [norm_nonneg d_vec, norm_nonneg u]
        have hu_le' : ‖u‖ ≤ ‖x j - x₀ j‖ + ‖x k - x₀ k‖ := by
          have hux : u = (x j - x₀ j) - (x k - x₀ k) := by
            have := (mem_pairCoincidenceSet j k x₀).mp hx₀_diag
            ext c; simp [u, this]
          rw [hux]; exact norm_sub_le _ _
        have hsum_sq : (‖x j - x₀ j‖ + ‖x k - x₀ k‖) ^ 2 ≤ 2 * dist x x₀ ^ 2 := by
          have h1 : ‖x j - x₀ j‖ ^ 2 + ‖x k - x₀ k‖ ^ 2 ≤ dist x x₀ ^ 2 := by
            rw [dist_eq_norm, PiLp.norm_sq_eq_of_L2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin 3))
                (x - x₀),
              ← Finset.sum_sdiff (Finset.subset_univ ({j, k} : Finset (Fin N))),
              Finset.sum_pair hjk]
            exact le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
          nlinarith [sq_nonneg (‖x j - x₀ j‖ - ‖x k - x₀ k‖)]
        have h2u_sq : ‖d_vec‖ ^ 2 ≤ 4 * dist x x₀ ^ 2 := by
          have : ‖u‖ ^ 2 ≤ 2 * dist x x₀ ^ 2 :=
            (pow_le_pow_left₀ (norm_nonneg u) hu_le' 2).trans hsum_sq
          linarith
        nlinarith [norm_nonneg d_vec, dist_nonneg (x := x) (y := x₀), mem_ball.mp hx_ball]
      have hline_in : ∀ t ∈ Ioo (-1 : ℝ) 1, x_diag + t • d_vec ∈ Ω := fun t ht ↦ by
        refine hball ?_
        rw [mem_ball]
        have hdt : dist (x_diag + t • d_vec) x₀ ≤ dist x_diag x₀ + |t| * ‖d_vec‖ := by
          calc dist (x_diag + t • d_vec) x₀
              ≤ dist (x_diag + t • d_vec) x_diag + dist x_diag x₀ := dist_triangle _ _ _
            _ = |t| * ‖d_vec‖ + dist x_diag x₀ := by
                rw [add_comm x_diag (t • d_vec), dist_add_self_left, norm_smul, Real.norm_eq_abs]
            _ = dist x_diag x₀ + |t| * ‖d_vec‖ := add_comm _ _
        have ht1 : |t| ≤ 1 := abs_le.mpr ⟨ht.1.le, ht.2.le⟩
        nlinarith [norm_nonneg d_vec]
      let Lline : ℝ → Config N := fun t ↦ x_diag + t • d_vec
      have hL_an : AnalyticOnNhd ℝ Lline (Ioo (-1 : ℝ) 1) := fun t _ ↦
        analyticAt_const.add (analyticAt_id.smul analyticAt_const)
      let f : ℝ → ℂ := fun t ↦ ξ₁ (Lline t) - ξ₂ (Lline t)
      let g : ℝ → ℂ := fun t ↦ η₁ (Lline t) - η₂ (Lline t)
      have hf_an : AnalyticOnNhd ℝ f (Ioo (-1 : ℝ) 1) := fun t ht ↦
        ((hξ₁ (Lline t) (hline_in t ht)).comp (hL_an t ht)).sub
          ((hξ₂ (Lline t) (hline_in t ht)).comp (hL_an t ht))
      have hg_an : AnalyticOnNhd ℝ g (Ioo (-1 : ℝ) 1) := fun t ht ↦
        ((hη₁ (Lline t) (hline_in t ht)).comp (hL_an t ht)).sub
          ((hη₂ (Lline t) (hline_in t ht)).comp (hL_an t ht))
      have hpos_eq : ∀ t ∈ Ioo (0 : ℝ) 1, f t + ((2 * ‖u‖ * t : ℝ) : ℂ) * g t = 0 := fun t ht ↦ by
        have hmem := hline_in t ⟨by linarith [ht.1], ht.2⟩
        have hpt := heq_pt hmem
        have hnorm_t : ‖Lline t j - Lline t k‖ = 2 * ‖u‖ * t := by
          have hdiff_jk : Lline t j - Lline t k = (2 * t) • u := by
            have hdiag_jk := (mem_pairCoincidenceSet j k x_diag).mp (pairDiagProj_mem j k x)
            simp only [Lline, WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply,
              hd_j, hd_k]
            ext c
            simp [hdiag_jk]
            ring
          rw [hdiff_jk, norm_smul, Real.norm_of_nonneg (by linarith [ht.1])]
          ring
        have hsub : ξ₁ (Lline t) - ξ₂ (Lline t) +
            (‖Lline t j - Lline t k‖ : ℂ) * (η₁ (Lline t) - η₂ (Lline t)) = 0 := by
          linear_combination hpt
        rw [hnorm_t] at hsub
        simpa only [f, g] using hsub
      have hneg_eq : ∀ t ∈ Ioo (-1 : ℝ) 0, f t - ((2 * ‖u‖ * t : ℝ) : ℂ) * g t = 0 := fun t ht ↦ by
        have hmem := hline_in t ⟨ht.1, by linarith [ht.2]⟩
        have hpt := heq_pt hmem
        have hnorm_t : ‖Lline t j - Lline t k‖ = -(2 * ‖u‖ * t) := by
          have hdiff_jk : Lline t j - Lline t k = (2 * t) • u := by
            have hdiag_jk := (mem_pairCoincidenceSet j k x_diag).mp (pairDiagProj_mem j k x)
            simp only [Lline, WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply,
              hd_j, hd_k]
            ext c
            simp [hdiag_jk]
            ring
          rw [hdiff_jk, norm_smul, Real.norm_of_nonpos (by linarith [ht.2])]
          ring
        dsimp only [f, g]
        have hsub : ξ₁ (Lline t) - ξ₂ (Lline t) +
            (‖Lline t j - Lline t k‖ : ℂ) * (η₁ (Lline t) - η₂ (Lline t)) = 0 := by
          linear_combination hpt
        rw [hnorm_t, Complex.ofReal_neg] at hsub
        linear_combination hsub
      let Fpos : ℝ → ℂ := fun t ↦ f t + ((2 * ‖u‖ * t : ℝ) : ℂ) * g t
      let Fneg : ℝ → ℂ := fun t ↦ f t - ((2 * ‖u‖ * t : ℝ) : ℂ) * g t
      have hFpos_an : AnalyticOnNhd ℝ Fpos (Ioo (-1 : ℝ) 1) :=
        hf_an.add (((Complex.ofRealCLM.analyticOnNhd univ).comp
          (analyticOnNhd_const.mul analyticOnNhd_id) fun _ _ ↦ mem_univ _).mul hg_an)
      have hFneg_an : AnalyticOnNhd ℝ Fneg (Ioo (-1 : ℝ) 1) :=
        hf_an.sub (((Complex.ofRealCLM.analyticOnNhd univ).comp
          (analyticOnNhd_const.mul analyticOnNhd_id) fun _ _ ↦ mem_univ _).mul hg_an)
      have hFpos_zero : EqOn Fpos 0 (Ioo (-1 : ℝ) 1) :=
        hFpos_an.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const isPreconnected_Ioo
          (by norm_num : (1 / 2 : ℝ) ∈ Ioo (-1) 1)
          (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds (by norm_num : (1 / 2 : ℝ) ∈ Ioo 0 1))
            hpos_eq)
      have hFneg_zero : EqOn Fneg 0 (Ioo (-1 : ℝ) 1) :=
        hFneg_an.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const isPreconnected_Ioo
          (by norm_num : (-1 / 2 : ℝ) ∈ Ioo (-1) 1)
          (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds (by norm_num : (-1 / 2 : ℝ) ∈ Ioo (-1) 0))
            hneg_eq)
      have hp12 : Fpos (1 / 2) = 0 := hFpos_zero (by norm_num)
      have hn12 : Fneg (1 / 2) = 0 := hFneg_zero (by norm_num)
      have hf12 : f (1 / 2) = 0 := by linear_combination (hp12 + hn12) / 2
      have hg12_mul : ((‖u‖ : ℝ) : ℂ) * g (1 / 2) = 0 := by
        have hsub : (2 : ℂ) * (((2 * ‖u‖ * (1 / 2 : ℝ) : ℝ) : ℂ) * g (1 / 2)) = 0 := by
          linear_combination hp12 - hn12
        have hmul : ((‖u‖ : ℝ) : ℂ) * g (1 / 2) = 0 := by
          have : (2 : ℂ) ≠ 0 := two_ne_zero
          have h2 : (((2 * ‖u‖ * (1 / 2 : ℝ) : ℝ) : ℂ) * g (1 / 2)) = 0 :=
            (mul_eq_zero.mp hsub).resolve_left this
          simpa [show (2 * ‖u‖ * (1 / 2 : ℝ) : ℝ) = ‖u‖ by ring] using h2
        exact hmul
      have hg12 : g (1 / 2) = 0 := by
        have huc : (‖u‖ : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hu_ne)
        exact (mul_eq_zero.mp hg12_mul).resolve_left huc
      have hL12 : Lline (1 / 2) = x := hx_eq
      dsimp only [f, g] at hf12 hg12
      rw [hL12] at hf12 hg12
      exact ⟨sub_eq_zero.mp hf12, sub_eq_zero.mp hg12⟩
    have hξ_ae : ξ₁ =ᵐ[volume.restrict (ball x₀ (r₀ / 4))] ξ₂ := by
      have h0 : volume (pairCoincidenceSet j k) = 0 := volume_pairCoincidenceSet hjk
      have hae :
          ∀ᵐ x ∂volume.restrict (ball x₀ (r₀ / 4)), x ∉ pairCoincidenceSet j k :=
        ae_restrict_of_ae (ae_iff.mpr
          (by simpa only [Classical.not_not, Set.ofPred_mem_eq] using h0))
      filter_upwards [ae_restrict_mem measurableSet_ball, hae] with x hxb hxn
      exact (hdiff x ⟨hxb, hxn⟩).1
    have hη_ae : η₁ =ᵐ[volume.restrict (ball x₀ (r₀ / 4))] η₂ := by
      have h0 : volume (pairCoincidenceSet j k) = 0 := volume_pairCoincidenceSet hjk
      have hae : ∀ᵐ x ∂volume.restrict (ball x₀ (r₀ / 4)), x ∉ pairCoincidenceSet j k :=
        ae_restrict_of_ae (ae_iff.mpr
          (by simpa only [Classical.not_not, Set.ofPred_mem_eq] using h0))
      filter_upwards [ae_restrict_mem measurableSet_ball, hae] with x hxb hxn
      exact (hdiff x ⟨hxb, hxn⟩).2
    have hξ_eq := Measure.eqOn_open_of_ae_eq hξ_ae isOpen_ball
      (hξ₁.continuousOn.mono ((ball_subset_ball (by linarith)).trans hball))
      (hξ₂.continuousOn.mono ((ball_subset_ball (by linarith)).trans hball))
    have hη_eq := Measure.eqOn_open_of_ae_eq hη_ae isOpen_ball
      (hη₁.continuousOn.mono ((ball_subset_ball (by linarith)).trans hball))
      (hη₂.continuousOn.mono ((ball_subset_ball (by linarith)).trans hball))
    exact fun x hx ↦ ⟨hξ_eq hx, hη_eq hx⟩
  have hξ_ev : ξ₁ =ᶠ[𝓝 x₀] ξ₂ :=
    Filter.eventuallyEq_iff_exists_mem.mpr
      ⟨ball x₀ (r₀ / 4), isOpen_ball.mem_nhds (mem_ball_self (by positivity)),
        fun x hx ↦ (heq_ball x hx).1⟩
  have hη_ev : η₁ =ᶠ[𝓝 x₀] η₂ :=
    Filter.eventuallyEq_iff_exists_mem.mpr
      ⟨ball x₀ (r₀ / 4), isOpen_ball.mem_nhds (mem_ball_self (by positivity)),
        fun x hx ↦ (heq_ball x hx).2⟩
  exact ⟨hξ₁.eqOn_of_preconnected_of_eventuallyEq hξ₂ hΩ_conn hx₀_Ω hξ_ev,
    hη₁.eqOn_of_preconnected_of_eventuallyEq hη₂ hΩ_conn hx₀_Ω hη_ev⟩

/-- Real-valued version of `pairRepresentation_unique`. -/
theorem pairRepresentation_unique_real {N : ℕ} {j k : Fin N} (hjk : j ≠ k)
    {Ω : Set (Config N)} (hΩ : IsOpen Ω) (hΩ_conn : IsPreconnected Ω)
    (hΩ_diag : (Ω ∩ pairCoincidenceSet j k).Nonempty)
    {ξ₁ η₁ ξ₂ η₂ : Config N → ℝ}
    (hξ₁ : AnalyticOnNhd ℝ ξ₁ Ω) (hη₁ : AnalyticOnNhd ℝ η₁ Ω)
    (hξ₂ : AnalyticOnNhd ℝ ξ₂ Ω) (hη₂ : AnalyticOnNhd ℝ η₂ Ω)
    (heq_ae : (fun x ↦ ξ₁ x + ‖x j - x k‖ * η₁ x) =ᵐ[volume.restrict Ω]
      fun x ↦ ξ₂ x + ‖x j - x k‖ * η₂ x) :
    EqOn ξ₁ ξ₂ Ω ∧ EqOn η₁ η₂ Ω := by
  have hC : ∀ {f : Config N → ℝ}, AnalyticOnNhd ℝ f Ω →
      AnalyticOnNhd ℝ (fun x ↦ (f x : ℂ)) Ω := fun hf x hx ↦
    (Complex.ofRealCLM.analyticAt _).comp (hf x hx)
  have h := pairRepresentation_unique hjk hΩ hΩ_conn hΩ_diag
    (hC hξ₁) (hC hη₁) (hC hξ₂) (hC hη₂)
    (heq_ae.mono fun x hx ↦ by
      dsimp only at hx ⊢
      have hx' := congrArg (Complex.ofReal) hx
      simpa [Complex.ofReal_add, Complex.ofReal_mul] using hx')
  exact ⟨fun x hx ↦ Complex.ofReal_injective (h.1 hx),
    fun x hx ↦ Complex.ofReal_injective (h.2 hx)⟩

end IsotropicCoordinates

end CoulombEigenfunction

