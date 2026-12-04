/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.Automorphic.RankinSelberg.SmoothPeterssonPairing

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.RestrictedProduct.TopologicalSpace

/-!
# Smooth Simultaneous Spherical Eigenvectors

Under standard Lean axioms, building on
`PaperLib.NumberTheory.Automorphic.RankinSelberg.SmoothPeterssonPairing`, this module
constructs nonzero
finite-adelically smooth cusp forms belonging simultaneously to every unramified spherical Hecke
eigenspace outside any prescribed finite set of finite places:

1. **Smooth simultaneous spherical eigenvectors**:
   `AutomorphicForm.exists_smooth_simultaneous_spherical`.

## Main declarations

- `AutomorphicForm.exists_smooth_simultaneous_spherical`.

## Source clarifications

None.
-/

public noncomputable section

open AutomorphicForm

open Complex Filter Function IsDedekindDomain MeasureTheory Matrix NumberField Set
open TauCeti TauCeti.GlobalNumberFields ValuativeRel
open scoped BigOperators ComplexConjugate ComplexOrder ENNReal InnerProductSpace Matrix
open scoped MatrixGroups NNReal NumberField nonZeroDivisors Pointwise RestrictedProduct Topology
open scoped WithZero

namespace PaperLib

namespace AutomorphicForm.RankinSelberg

attribute [local instance] Classical.propDecidable

section SmoothSpherical

private def hyperspecialAwaySSV {F : Type*} [Field F] [NumberField F] (n : ℕ)
    (T : Finset (HeightOneSpectrum (𝓞 F))) :
    Subgroup (GL (Fin n) (AdeleRing (𝓞 F) F)) where
  carrier :=
    { k | k.val.map Prod.fst = 1 ∧ (k⁻¹).val.map Prod.fst = 1 ∧
      (∀ v ∈ T, adicComponentGL n v k = 1) ∧
      (∀ v ∉ T, adicComponentGL n v k ∈ localHyperspecialSubgroup F n v) }
  one_mem' := by
    refine ⟨?_, ?_, fun v _ ↦ map_one _, fun v _ ↦ ?_⟩
    · ext i j
      by_cases hij : i = j
      · subst hij
        simp
      · simp [Matrix.one_apply_ne hij]
    · rw [inv_one]
      ext i j
      by_cases hij : i = j
      · subst hij
        simp
      · simp [Matrix.one_apply_ne hij]
    · rw [map_one]
      exact Subgroup.one_mem _
  mul_mem' := by
    rintro a b ⟨ha1, ha1i, haT, haN⟩ ⟨hb1, hb1i, hbT, hbN⟩
    have hmap_fst : ∀ A B : Matrix (Fin n) (Fin n) (AdeleRing (𝓞 F) F),
        (A * B).map Prod.fst = A.map Prod.fst * B.map Prod.fst := by
      intro A B
      let proj : AdeleRing (𝓞 F) F →+* InfiniteAdeleRing F := RingHom.fst _ _
      change (A * B).map proj = A.map proj * B.map proj
      ext i j
      simp [Matrix.mul_apply]
    refine ⟨by rw [Units.val_mul, hmap_fst, ha1, hb1, mul_one],
      by rw [_root_.mul_inv_rev, Units.val_mul, hmap_fst, hb1i, ha1i, mul_one],
      fun v hv ↦ by rw [map_mul, haT v hv, hbT v hv, mul_one],
      fun v hv ↦ ?_⟩
    rw [map_mul]
    exact Subgroup.mul_mem _ (haN v hv) (hbN v hv)
  inv_mem' := by
    rintro a ⟨ha1, ha1i, haT, haN⟩
    refine ⟨ha1i, ha1, fun v hv ↦ by rw [map_inv, haT v hv, inv_one], fun v hv ↦ ?_⟩
    rw [map_inv]
    exact Subgroup.inv_mem _ (haN v hv)

private lemma exists_hyperspecialAwaySSV_subset_nhds_one {F : Type*} [Field F] [NumberField F]
    (n : ℕ) {U : Set (GL (Fin n) (AdeleRing (𝓞 F) F))} (hU : U ∈ 𝓝 1) :
    ∃ T : Finset (HeightOneSpectrum (𝓞 F)),
      (hyperspecialAwaySSV n T : Set (GL (Fin n) (AdeleRing (𝓞 F) F))) ⊆ U := by
  classical
  let emb : GL (Fin n) (AdeleRing (𝓞 F) F) →
      Matrix (Fin n) (Fin n) (AdeleRing (𝓞 F) F) ×
        Matrix (Fin n) (Fin n) (AdeleRing (𝓞 F) F) :=
    fun g ↦ (g.val, (g⁻¹).val)
  have hemb : Topology.IsInducing emb := by
    let hhomeo := (Homeomorph.refl (Matrix (Fin n) (Fin n) (AdeleRing (𝓞 F) F))).prodCongr
      (MulOpposite.opHomeomorph (M := Matrix (Fin n) (Fin n) (AdeleRing (𝓞 F) F))).symm
    have hcomp : emb = hhomeo ∘ Units.embedProduct _ := rfl
    rw [hcomp]
    exact hhomeo.isInducing.comp Units.isInducing_embedProduct
  rw [hemb.nhds_eq_comap, mem_comap] at hU
  obtain ⟨V, hV, hVU⟩ := hU
  rw [nhds_prod_eq, mem_prod_iff] at hV
  obtain ⟨V₁, hV₁, V₂, hV₂, hVprod⟩ := hV
  let flatToMat : (∀ v : HeightOneSpectrum (𝓞 F),
      Matrix (Fin n) (Fin n) (v.adicCompletionIntegers F)) →
      Matrix (Fin n) (Fin n) (AdeleRing (𝓞 F) F) :=
    fun M i j ↦ ((1 : Matrix (Fin n) (Fin n) (InfiniteAdeleRing F)) i j,
      RestrictedProduct.structureMap _ _ _ fun v ↦ M v i j)
  have hcont_flat : Continuous flatToMat := by
    refine continuous_pi fun i ↦ continuous_pi fun j ↦ Continuous.prodMk continuous_const ?_
    refine RestrictedProduct.isEmbedding_structureMap.continuous.comp ?_
    exact continuous_pi fun v ↦
      (continuous_apply j).comp ((continuous_apply i).comp (continuous_apply v))
  let F_one : ∀ v : HeightOneSpectrum (𝓞 F),
      Matrix (Fin n) (Fin n) (v.adicCompletionIntegers F) := fun _ ↦ 1
  have hF_one : flatToMat F_one = 1 := by
    refine Matrix.ext fun i j ↦ Prod.ext ?_ (FiniteAdeleRing.ext F fun v ↦ ?_)
    · by_cases hij : i = j
      · subst hij
        dsimp only [flatToMat]
        rw [Matrix.one_apply_eq, Matrix.one_apply_eq]
        rfl
      · dsimp only [flatToMat]
        rw [Matrix.one_apply_ne hij, Matrix.one_apply_ne hij]
        rfl
    · change ((1 : Matrix (Fin n) (Fin n) (v.adicCompletionIntegers F)) i j : v.adicCompletion F) =
        ((1 : Matrix (Fin n) (Fin n) (AdeleRing (𝓞 F) F)) i j).2 v
      by_cases hij : i = j
      · subst hij
        rw [Matrix.one_apply_eq, Matrix.one_apply_eq]
        rfl
      · rw [Matrix.one_apply_ne hij, Matrix.one_apply_ne hij]
        rfl
  have hflat_nhds : flatToMat ⁻¹' (V₁ ∩ V₂) ∈ 𝓝 F_one :=
    hcont_flat.continuousAt (hF_one ▸ Filter.inter_mem hV₁ hV₂)
  rw [nhds_pi, Filter.mem_pi'] at hflat_nhds
  obtain ⟨T, U_T, hU_T, hT_sub⟩ := hflat_nhds
  refine ⟨T, fun k hk ↦ ?_⟩
  rcases hk with ⟨hk_fst, hki_fst, hk_T, hk_notT⟩
  have hmem_int : ∀ (g₀ : GL (Fin n) (AdeleRing (𝓞 F) F)),
      g₀.val.map Prod.fst = 1 →
      (∀ v ∈ T, adicComponentGL n v g₀ = 1) →
      (∀ v ∉ T, adicComponentGL n v g₀ ∈ localHyperspecialSubgroup F n v) →
      g₀.val ∈ V₁ ∩ V₂ := by
    intro g₀ hg_fst hg_T hg_notT
    have hg_notT' : ∀ v ∉ T, ∃ M : GL (Fin n) (v.adicCompletionIntegers F),
        Matrix.GeneralLinearGroup.map (v.adicCompletionIntegers F).subtype M =
          adicComponentGL n v g₀ := by
      intro v hv
      have hm := hg_notT v hv
      rwa [localHyperspecialSubgroup_def] at hm
    choose M_notT hM_notT using hg_notT'
    let M_g : ∀ v : HeightOneSpectrum (𝓞 F),
        Matrix (Fin n) (Fin n) (v.adicCompletionIntegers F) :=
      fun v ↦ if hv : v ∈ T then 1 else (M_notT v hv).val
    have hMg_mem : M_g ∈ Set.pi T U_T := by
      intro v hv
      have hvT : v ∈ T := Finset.mem_coe.mp hv
      have hMg_v : M_g v = F_one v := dite_eq_left_iff.mpr fun h ↦ absurd hvT h
      rw [hMg_v]
      exact mem_of_mem_nhds (hU_T v)
    have hMg_eq : flatToMat M_g = g₀.val := by
      refine Matrix.ext fun i j ↦ Prod.ext ?_ (FiniteAdeleRing.ext F fun v ↦ ?_)
      · have h1 := congrFun (congrFun hg_fst i) j
        rw [Matrix.map_apply] at h1
        exact h1.symm
      · change (M_g v i j : v.adicCompletion F) = (adicComponentGL n v g₀).val i j
        by_cases hv : v ∈ T
        · simp only [M_g, hv, ↓reduceDIte]
          rw [hg_T v hv, Units.val_one]
          by_cases hij : i = j
          · subst hij
            rw [Matrix.one_apply_eq, Matrix.one_apply_eq]
            rfl
          · rw [Matrix.one_apply_ne hij, Matrix.one_apply_ne hij]
            rfl
        · simp only [M_g, hv, ↓reduceDIte]
          rw [← hM_notT v hv]
          rfl
    rw [← hMg_eq]
    exact hT_sub hMg_mem
  have hk_in : k.val ∈ V₁ ∩ V₂ := hmem_int k hk_fst hk_T hk_notT
  have hki_notT : ∀ v ∉ T, adicComponentGL n v k⁻¹ ∈ localHyperspecialSubgroup F n v := by
    intro v hv
    rw [map_inv]
    exact Subgroup.inv_mem _ (hk_notT v hv)
  have hki_in : (k⁻¹).val ∈ V₁ ∩ V₂ := hmem_int k⁻¹ hki_fst
    (fun v hv ↦ by rw [map_inv, hk_T v hv, inv_one]) hki_notT
  exact hVU (hVprod ⟨hk_in.1, hki_in.2⟩)

private lemma fixed_by_hyperspecialAwaySSV_of_outside {F : Type*} [Field F] [NumberField F]
    {n : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (π : ContRepresentation ℂ (GL (Fin n) (AdeleRing (𝓞 F) F)) H)
    (hsc : ∀ x : H, Continuous (fun g : GL (Fin n) (AdeleRing (𝓞 F) F) ↦ π g x))
    (S : Finset (HeightOneSpectrum (𝓞 F))) {x₀ : H}
    (hx₀ : ∀ v ∉ S, ∀ k ∈ localHyperspecialSubgroup F n v,
      π (glOfAdicCompletion F n v k) x₀ = x₀)
    {g₀ : GL (Fin n) (AdeleRing (𝓞 F) F)} (hg₀ : g₀ ∈ hyperspecialAwaySSV n S) :
    π g₀ x₀ = x₀ := by
  classical
  suffices hdist : ∀ ε : ℝ, 0 < ε → ‖π g₀ x₀ - x₀‖ ≤ ε by
    have h0 : ‖π g₀ x₀ - x₀‖ = 0 :=
      le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ by simpa using hdist ε hε) (norm_nonneg _)
    exact sub_eq_zero.mp (norm_eq_zero.mp h0)
  intro ε hε
  have hnhds : {g : GL (Fin n) (AdeleRing (𝓞 F) F) | ‖π g x₀ - x₀‖ < ε} ∈ 𝓝 1 := by
    have hc : Continuous (fun g : GL (Fin n) (AdeleRing (𝓞 F) F) ↦ ‖π g x₀ - x₀‖) :=
      continuous_norm.comp ((hsc x₀).sub continuous_const)
    have h1 : ‖π 1 x₀ - x₀‖ < ε := by
      rw [map_one]
      change ‖x₀ - x₀‖ < ε
      rwa [sub_self, norm_zero]
    exact hc.continuousAt.preimage_mem_nhds (Iio_mem_nhds h1)
  obtain ⟨T, hT_sub⟩ := exists_hyperspecialAwaySSV_subset_nhds_one n hnhds
  have hpeel : ∀ (D : Finset (HeightOneSpectrum (𝓞 F))), Disjoint D S →
      ∃ p : GL (Fin n) (AdeleRing (𝓞 F) F),
        π p x₀ = x₀ ∧ p.val.map Prod.fst = 1 ∧ (p⁻¹).val.map Prod.fst = 1 ∧
        (∀ v ∈ D, adicComponentGL n v p = adicComponentGL n v g₀) ∧
        (∀ v ∉ D, adicComponentGL n v p = 1) := by
    intro D
    induction D using Finset.induction_on with
    | empty =>
      intro _
      refine ⟨1, ?_, ?_, ?_, fun v hv ↦ (Finset.notMem_empty v hv).elim,
        fun _ _ ↦ map_one _⟩
      · rw [map_one]
        rfl
      · ext i j
        by_cases hij : i = j
        · subst hij
          simp
        · simp [Matrix.one_apply_ne hij]
      · rw [inv_one]
        ext i j
        by_cases hij : i = j
        · subst hij
          simp
        · simp [Matrix.one_apply_ne hij]
    | insert v₁ D₀ hv₁D ih =>
      intro hdisj
      have hv₁S : v₁ ∉ S := Finset.disjoint_left.mp hdisj (Finset.mem_insert_self v₁ D₀)
      obtain ⟨p₀, hp₀_x, hp₀_1, hp₀_1i, hp₀_D, hp₀_notD⟩ :=
        ih (Finset.disjoint_of_subset_left (Finset.subset_insert v₁ D₀) hdisj)
      let kv₁ := adicComponentGL n v₁ g₀
      have hkv₁ : kv₁ ∈ localHyperspecialSubgroup F n v₁ := hg₀.2.2.2 v₁ hv₁S
      let q₁ := glOfAdicCompletion F n v₁ kv₁
      have hmap_fst : ∀ A B : Matrix (Fin n) (Fin n) (AdeleRing (𝓞 F) F),
          (A * B).map Prod.fst = A.map Prod.fst * B.map Prod.fst := by
        intro A B
        let proj : AdeleRing (𝓞 F) F →+* InfiniteAdeleRing F := RingHom.fst _ _
        change (A * B).map proj = A.map proj * B.map proj
        ext i j
        simp [Matrix.mul_apply]
      have hq₁_1 : q₁.val.map Prod.fst = 1 := (glOfAdicCompletion_def F n v₁ kv₁).1
      have hq₁_1i : (q₁⁻¹).val.map Prod.fst = 1 := by
        rw [← map_inv]
        exact (glOfAdicCompletion_def F n v₁ kv₁⁻¹).1
      refine ⟨q₁ * p₀, ?_, ?_, ?_, fun v hv ↦ ?_, fun v hv ↦ ?_⟩
      · rw [map_mul, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, hp₀_x]
        exact hx₀ v₁ hv₁S kv₁ hkv₁
      · rw [Units.val_mul, hmap_fst, hq₁_1, hp₀_1, mul_one]
      · rw [_root_.mul_inv_rev, Units.val_mul, hmap_fst, hp₀_1i, hq₁_1i, mul_one]
      · rw [map_mul]
        rcases Finset.mem_insert.mp hv with rfl | hvD₀
        · rw [hp₀_notD v hv₁D, mul_one]
          exact Units.ext (glOfAdicCompletion_def F n v kv₁).2
        · have hvv₁ : v ≠ v₁ := fun h ↦ hv₁D (h ▸ hvD₀)
          have hq1 : adicComponentGL n v q₁ = 1 :=
            Units.ext (glOfAdicCompletion_val_snd_of_ne F n hvv₁ kv₁)
          rw [hq1, one_mul, hp₀_D v hvD₀]
      · rw [Finset.mem_insert, not_or] at hv
        have hq1 : adicComponentGL n v q₁ = 1 :=
          Units.ext (glOfAdicCompletion_val_snd_of_ne F n hv.1 kv₁)
        rw [map_mul, hq1, hp₀_notD v hv.2, one_mul]
  obtain ⟨p, hp_x, hp_1, hp_1i, hp_D, hp_notD⟩ := hpeel (T \ S) Finset.sdiff_disjoint
  let g₁ := g₀ * p⁻¹
  have hg₁_mem : g₁ ∈ hyperspecialAwaySSV n T := by
    have hmap_fst : ∀ A B : Matrix (Fin n) (Fin n) (AdeleRing (𝓞 F) F),
        (A * B).map Prod.fst = A.map Prod.fst * B.map Prod.fst := by
      intro A B
      let proj : AdeleRing (𝓞 F) F →+* InfiniteAdeleRing F := RingHom.fst _ _
      change (A * B).map proj = A.map proj * B.map proj
      ext i j
      simp [Matrix.mul_apply]
    refine ⟨by rw [Units.val_mul, hmap_fst, hg₀.1, hp_1i, mul_one],
      by rw [_root_.mul_inv_rev, inv_inv, Units.val_mul, hmap_fst, hp_1, hg₀.2.1, mul_one],
      fun v hvT ↦ ?_, fun v hvT ↦ ?_⟩
    · rw [map_mul, map_inv]
      by_cases hvS : v ∈ S
      · have hnotD : v ∉ T \ S := fun h ↦ (Finset.mem_sdiff.mp h).2 hvS
        rw [hg₀.2.2.1 v hvS, hp_notD v hnotD, inv_one, one_mul]
      · rw [hp_D v (Finset.mem_sdiff.mpr ⟨hvT, hvS⟩), mul_inv_cancel]
    · have hnotD : v ∉ T \ S := fun h ↦ hvT (Finset.mem_sdiff.mp h).1
      rw [map_mul, map_inv, hp_notD v hnotD, inv_one, mul_one]
      by_cases hvS : v ∈ S
      · rw [hg₀.2.2.1 v hvS]
        exact Subgroup.one_mem _
      · exact hg₀.2.2.2 v hvS
  have hg₀_eq : π g₀ x₀ = π g₁ x₀ := by
    have hmul : g₁ * p = g₀ := by
      dsimp only [g₁]
      group
    rw [← hmul, map_mul, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, hp_x]
  rw [hg₀_eq]
  exact le_of_lt (hT_sub hg₁_mem)

private def intTupleToAdelicMat {F : Type*} [Field F] [NumberField F] {n : ℕ}
    (M : ∀ v : HeightOneSpectrum (𝓞 F), Matrix (Fin n) (Fin n) (v.adicCompletionIntegers F)) :
    Matrix (Fin n) (Fin n) (AdeleRing (𝓞 F) F) :=
  fun i j ↦ ((1 : Matrix (Fin n) (Fin n) (InfiniteAdeleRing F)) i j,
    RestrictedProduct.structureMap _ _ _ fun v ↦ M v i j)

private lemma intTupleToAdelicMat_mul {F : Type*} [Field F] [NumberField F] {n : ℕ}
    (M N : ∀ v : HeightOneSpectrum (𝓞 F), Matrix (Fin n) (Fin n) (v.adicCompletionIntegers F)) :
    intTupleToAdelicMat M * intTupleToAdelicMat N = intTupleToAdelicMat (fun v ↦ M v * N v) := by
  refine Matrix.ext fun i j ↦ Prod.ext ?_ (FiniteAdeleRing.ext F fun v ↦ ?_)
  · let proj : AdeleRing (𝓞 F) F →+* InfiniteAdeleRing F := RingHom.fst _ _
    have hm : proj ((intTupleToAdelicMat M * intTupleToAdelicMat N) i j) =
        ((intTupleToAdelicMat M).map proj * (intTupleToAdelicMat N).map proj) i j := by
      simp [Matrix.mul_apply]
    have h1M : (intTupleToAdelicMat M).map proj = 1 := Matrix.ext fun a b ↦ rfl
    have h1N : (intTupleToAdelicMat N).map proj = 1 := Matrix.ext fun a b ↦ rfl
    change proj ((intTupleToAdelicMat M * intTupleToAdelicMat N) i j) = _
    rw [hm, h1M, h1N, Matrix.mul_one]
    rfl
  · let ev : AdeleRing (𝓞 F) F →+* v.adicCompletion F :=
      (RestrictedProduct.evalRingHom _ v).comp (RingHom.snd _ _)
    have hevM : ∀ a b, ev (intTupleToAdelicMat M a b) = (M v a b : v.adicCompletion F) :=
      fun _ _ ↦ rfl
    have hevN : ∀ a b, ev (intTupleToAdelicMat N a b) = (N v a b : v.adicCompletion F) :=
      fun _ _ ↦ rfl
    change ev ((intTupleToAdelicMat M * intTupleToAdelicMat N) i j) =
      (((M v * N v) i j : v.adicCompletionIntegers F) : v.adicCompletion F)
    simp only [Matrix.mul_apply, map_sum, map_mul, hevM, hevN]
    push_cast
    rfl

private lemma intTupleToAdelicMat_one {F : Type*} [Field F] [NumberField F] {n : ℕ} :
    intTupleToAdelicMat (fun v : HeightOneSpectrum (𝓞 F) ↦
      (1 : Matrix (Fin n) (Fin n) (v.adicCompletionIntegers F))) = 1 := by
  refine Matrix.ext fun i j ↦ Prod.ext ?_ (FiniteAdeleRing.ext F fun v ↦ ?_)
  · by_cases hij : i = j
    · subst hij
      simp [intTupleToAdelicMat]
    · simp [intTupleToAdelicMat, Matrix.one_apply_ne hij]
  · change ((1 : Matrix (Fin n) (Fin n) (v.adicCompletionIntegers F)) i j : v.adicCompletion F) =
      ((1 : Matrix (Fin n) (Fin n) (AdeleRing (𝓞 F) F)) i j).2 v
    by_cases hij : i = j
    · subst hij
      simp
    · simp [Matrix.one_apply_ne hij]

private def truncAdelicGL {F : Type*} [Field F] [NumberField F] {n : ℕ}
    (S : Finset (HeightOneSpectrum (𝓞 F)))
    {k : GL (Fin n) (FiniteAdeleRing (𝓞 F) F)} (hk : k ∈ integralFinGL F n) :
    GL (Fin n) (AdeleRing (𝓞 F) F) :=
  let hk_m := mem_integralFinGL_iff.mp hk
  let M_k : ∀ v : HeightOneSpectrum (𝓞 F), Matrix (Fin n) (Fin n) (v.adicCompletionIntegers F) :=
    fun v ↦ if v ∈ S then Matrix.of fun i j ↦
      ⟨k.val i j v, FiniteAdeleRing.mem_integralAdeles.mp (hk_m.1 i j) v⟩ else 1
  let Mi_k : ∀ v : HeightOneSpectrum (𝓞 F), Matrix (Fin n) (Fin n) (v.adicCompletionIntegers F) :=
    fun v ↦ if v ∈ S then Matrix.of fun i j ↦
      ⟨(k⁻¹).val i j v, FiniteAdeleRing.mem_integralAdeles.mp (hk_m.2 i j) v⟩ else 1
  { val := intTupleToAdelicMat M_k
    inv := intTupleToAdelicMat Mi_k
    val_inv := by
      have hmul1 : ∀ v, M_k v * Mi_k v = 1 := by
        intro v
        by_cases hv : v ∈ S
        · refine Matrix.ext fun i j ↦ Subtype.ext ?_
          have h1 := congrFun (congrFun (Units.mul_inv k) i) j
          let ev : FiniteAdeleRing (𝓞 F) F →+* v.adicCompletion F :=
            RestrictedProduct.evalRingHom _ v
          have hev := congrArg ev h1
          simp only [Matrix.mul_apply, map_sum, map_mul] at hev
          let sub : v.adicCompletionIntegers F →+* v.adicCompletion F :=
            (v.adicCompletionIntegers F).subtype
          change sub ((M_k v * Mi_k v) i j) = sub ((1 : Matrix _ _ _) i j)
          simp only [M_k, Mi_k, hv, ↓reduceIte, Matrix.mul_apply, Matrix.of_apply,
            map_sum, map_mul]
          change (∑ x : Fin n, ev (k.val i x) * ev ((k⁻¹).val x j)) =
            sub ((1 : Matrix _ _ _) i j)
          rw [hev]
          by_cases hij : i = j
          · subst hij
            simp
          · simp [Matrix.one_apply_ne hij]
        · simp [M_k, Mi_k, hv]
      rw [intTupleToAdelicMat_mul, funext hmul1, intTupleToAdelicMat_one]
    inv_val := by
      have hmul2 : ∀ v, Mi_k v * M_k v = 1 := by
        intro v
        by_cases hv : v ∈ S
        · refine Matrix.ext fun i j ↦ Subtype.ext ?_
          have h1 := congrFun (congrFun (Units.inv_mul k) i) j
          let ev : FiniteAdeleRing (𝓞 F) F →+* v.adicCompletion F :=
            RestrictedProduct.evalRingHom _ v
          have hev := congrArg ev h1
          simp only [Matrix.mul_apply, map_sum, map_mul] at hev
          let sub : v.adicCompletionIntegers F →+* v.adicCompletion F :=
            (v.adicCompletionIntegers F).subtype
          change sub ((Mi_k v * M_k v) i j) = sub ((1 : Matrix _ _ _) i j)
          simp only [M_k, Mi_k, hv, ↓reduceIte, Matrix.mul_apply, Matrix.of_apply,
            map_sum, map_mul]
          change (∑ x : Fin n, ev ((k⁻¹).val i x) * ev (k.val x j)) =
            sub ((1 : Matrix _ _ _) i j)
          rw [hev]
          by_cases hij : i = j
          · subst hij
            simp
          · simp [Matrix.one_apply_ne hij]
        · simp [M_k, Mi_k, hv]
      rw [intTupleToAdelicMat_mul, funext hmul2, intTupleToAdelicMat_one] }

private lemma truncAdelicGL_props {F : Type*} [Field F] [NumberField F] {n : ℕ}
    (S : Finset (HeightOneSpectrum (𝓞 F)))
    {k : GL (Fin n) (FiniteAdeleRing (𝓞 F) F)} (hk : k ∈ integralFinGL F n) :
    (∀ w ∉ S, adicComponentGL n w (truncAdelicGL S hk) = 1) ∧
      ((truncAdelicGL S hk)⁻¹ * glOfFiniteAdele F n k) ∈ hyperspecialAwaySSV n S := by
  have hk_m := mem_integralFinGL_iff.mp hk
  have hcomp_S : ∀ v ∈ S, adicComponentGL n v (truncAdelicGL S hk) =
      adicComponentGL n v (glOfFiniteAdele F n k) := by
    intro v hv
    apply Units.ext
    refine Matrix.ext fun i j ↦ ?_
    change (((if v ∈ S then Matrix.of fun a b ↦
      (⟨k.val a b v, FiniteAdeleRing.mem_integralAdeles.mp (hk_m.1 a b) v⟩ :
        v.adicCompletionIntegers F) else 1) i j : v.adicCompletionIntegers F) :
      v.adicCompletion F) = ((glOfFiniteAdele F n k).val i j).2 v
    simp only [hv, ↓reduceIte, Matrix.of_apply]
    rw [glOfFiniteAdele_def, MonoidHom.comp_apply, MonoidHom.inr_apply,
      MulEquiv.coe_toMonoidHom, glProdEquiv_val_apply]
  have hcomp_notS : ∀ w ∉ S, adicComponentGL n w (truncAdelicGL S hk) = 1 := by
    intro w hw
    apply Units.ext
    refine Matrix.ext fun i j ↦ ?_
    change (((if w ∈ S then Matrix.of fun a b ↦
      (⟨k.val a b w, FiniteAdeleRing.mem_integralAdeles.mp (hk_m.1 a b) w⟩ :
        w.adicCompletionIntegers F) else 1) i j : w.adicCompletionIntegers F) :
      w.adicCompletion F) = (1 : Matrix (Fin n) (Fin n) (w.adicCompletion F)) i j
    simp only [hw, ↓reduceIte]
    by_cases hij : i = j
    · subst hij
      simp
    · simp [Matrix.one_apply_ne hij]
  refine ⟨hcomp_notS, ?_⟩
  have hmap_fst : ∀ A B : Matrix (Fin n) (Fin n) (AdeleRing (𝓞 F) F),
      (A * B).map Prod.fst = A.map Prod.fst * B.map Prod.fst := by
    intro A B
    let proj : AdeleRing (𝓞 F) F →+* InfiniteAdeleRing F := RingHom.fst _ _
    change (A * B).map proj = A.map proj * B.map proj
    ext i j
    simp [Matrix.mul_apply]
  have htr_1 : (truncAdelicGL S hk).val.map Prod.fst = 1 := Matrix.ext fun _ _ ↦ rfl
  have htr_1i : ((truncAdelicGL S hk)⁻¹).val.map Prod.fst = 1 := Matrix.ext fun _ _ ↦ rfl
  have hkf_1 : (glOfFiniteAdele F n k).val.map Prod.fst = 1 := by
    refine Matrix.ext fun i j ↦ ?_
    rw [Matrix.map_apply, glOfFiniteAdele_def, MonoidHom.comp_apply, MonoidHom.inr_apply,
      MulEquiv.coe_toMonoidHom, glProdEquiv_val_apply]
    rfl
  have hkf_1i : ((glOfFiniteAdele F n k)⁻¹).val.map Prod.fst = 1 := by
    rw [← map_inv]
    refine Matrix.ext fun i j ↦ ?_
    rw [Matrix.map_apply, glOfFiniteAdele_def, MonoidHom.comp_apply, MonoidHom.inr_apply,
      MulEquiv.coe_toMonoidHom, glProdEquiv_val_apply]
    rfl
  refine ⟨by rw [Units.val_mul, hmap_fst, htr_1i, hkf_1, mul_one],
    by rw [_root_.mul_inv_rev, inv_inv, Units.val_mul, hmap_fst, hkf_1i, htr_1, mul_one],
    fun v hv ↦ by rw [map_mul, map_inv, hcomp_S v hv, inv_mul_cancel],
    fun v hv ↦ ?_⟩
  rw [map_mul, map_inv, hcomp_notS v hv, inv_one, one_mul, localHyperspecialSubgroup_def]
  let Mv : GL (Fin n) (v.adicCompletionIntegers F) :=
    { val := Matrix.of fun i j ↦ ⟨k.val i j v, FiniteAdeleRing.mem_integralAdeles.mp (hk_m.1 i j) v⟩
      inv := Matrix.of fun i j ↦
        ⟨(k⁻¹).val i j v, FiniteAdeleRing.mem_integralAdeles.mp (hk_m.2 i j) v⟩
      val_inv := by
        refine Matrix.ext fun i j ↦ Subtype.ext ?_
        have h1 := congrFun (congrFun (Units.mul_inv k) i) j
        let ev : FiniteAdeleRing (𝓞 F) F →+* v.adicCompletion F :=
          RestrictedProduct.evalRingHom _ v
        have hev := congrArg ev h1
        simp only [Matrix.mul_apply, map_sum, map_mul] at hev
        let sub : v.adicCompletionIntegers F →+* v.adicCompletion F :=
          (v.adicCompletionIntegers F).subtype
        let A : Matrix (Fin n) (Fin n) (v.adicCompletionIntegers F) :=
          Matrix.of fun a b ↦ ⟨k.val a b v, FiniteAdeleRing.mem_integralAdeles.mp (hk_m.1 a b) v⟩
        let B : Matrix (Fin n) (Fin n) (v.adicCompletionIntegers F) :=
          Matrix.of fun a b ↦
            ⟨(k⁻¹).val a b v, FiniteAdeleRing.mem_integralAdeles.mp (hk_m.2 a b) v⟩
        change sub ((A * B) i j) = sub ((1 : Matrix _ _ _) i j)
        simp only [A, B, Matrix.mul_apply, Matrix.of_apply, map_sum, map_mul]
        change (∑ x : Fin n, ev (k.val i x) * ev ((k⁻¹).val x j)) =
          sub ((1 : Matrix _ _ _) i j)
        rw [hev]
        by_cases hij : i = j
        · subst hij
          simp
        · simp [Matrix.one_apply_ne hij]
      inv_val := by
        refine Matrix.ext fun i j ↦ Subtype.ext ?_
        have h1 := congrFun (congrFun (Units.inv_mul k) i) j
        let ev : FiniteAdeleRing (𝓞 F) F →+* v.adicCompletion F :=
          RestrictedProduct.evalRingHom _ v
        have hev := congrArg ev h1
        simp only [Matrix.mul_apply, map_sum, map_mul] at hev
        let sub : v.adicCompletionIntegers F →+* v.adicCompletion F :=
          (v.adicCompletionIntegers F).subtype
        let A : Matrix (Fin n) (Fin n) (v.adicCompletionIntegers F) :=
          Matrix.of fun a b ↦ ⟨k.val a b v, FiniteAdeleRing.mem_integralAdeles.mp (hk_m.1 a b) v⟩
        let B : Matrix (Fin n) (Fin n) (v.adicCompletionIntegers F) :=
          Matrix.of fun a b ↦
            ⟨(k⁻¹).val a b v, FiniteAdeleRing.mem_integralAdeles.mp (hk_m.2 a b) v⟩
        change sub ((B * A) i j) = sub ((1 : Matrix _ _ _) i j)
        simp only [A, B, Matrix.mul_apply, Matrix.of_apply, map_sum, map_mul]
        change (∑ x : Fin n, ev ((k⁻¹).val i x) * ev (k.val x j)) =
          sub ((1 : Matrix _ _ _) i j)
        rw [hev]
        by_cases hij : i = j
        · subst hij
          simp
        · simp [Matrix.one_apply_ne hij] }
  refine ⟨Mv, Units.ext (Matrix.ext fun i j ↦ ?_)⟩
  change k.val i j v = ((glOfFiniteAdele F n k).val i j).2 v
  rw [glOfFiniteAdele_def, MonoidHom.comp_apply, MonoidHom.inr_apply,
    MulEquiv.coe_toMonoidHom, glProdEquiv_val_apply]

private lemma comm_glOfAdic_of_adicComponent_one {F : Type*} [Field F] [NumberField F] {n : ℕ}
    {w : HeightOneSpectrum (𝓞 F)} {g₂ : GL (Fin n) (AdeleRing (𝓞 F) F)}
    (hg₂_fst : g₂.val.map Prod.fst = 1) (hg₂_w : adicComponentGL n w g₂ = 1)
    (g₁ : GL (Fin n) (w.adicCompletion F)) :
    glOfAdicCompletion F n w g₁ * g₂ = g₂ * glOfAdicCompletion F n w g₁ := by
  apply Units.ext
  refine Matrix.ext fun i j ↦ Prod.ext ?_ (FiniteAdeleRing.ext F fun u ↦ ?_)
  · let proj : AdeleRing (𝓞 F) F →+* InfiniteAdeleRing F := RingHom.fst _ _
    have hm : ∀ A B : Matrix (Fin n) (Fin n) (AdeleRing (𝓞 F) F),
        proj ((A * B) i j) = (A.map proj * B.map proj) i j := by
      intro A B
      simp [Matrix.mul_apply]
    have hg₁_fst : (glOfAdicCompletion F n w g₁).val.map proj = 1 :=
      (glOfAdicCompletion_def F n w g₁).1
    have hg₂_fst' : g₂.val.map proj = 1 := hg₂_fst
    change proj ((glOfAdicCompletion F n w g₁ * g₂).val i j) =
      proj ((g₂ * glOfAdicCompletion F n w g₁).val i j)
    rw [Units.val_mul, Units.val_mul, hm, hm, hg₁_fst, hg₂_fst']
  · let proj_u : AdeleRing (𝓞 F) F →+* u.adicCompletion F :=
      (RestrictedProduct.evalRingHom _ u).comp (RingHom.snd _ _)
    have hm : ∀ A B : Matrix (Fin n) (Fin n) (AdeleRing (𝓞 F) F),
        proj_u ((A * B) i j) = (A.map proj_u * B.map proj_u) i j := by
      intro A B
      simp [Matrix.mul_apply]
    change proj_u ((glOfAdicCompletion F n w g₁ * g₂).val i j) =
      proj_u ((g₂ * glOfAdicCompletion F n w g₁).val i j)
    rw [Units.val_mul, Units.val_mul, hm, hm]
    by_cases huw : u = w
    · subst huw
      have hw1 : g₂.val.map proj_u = 1 := congrArg Units.val hg₂_w
      rw [hw1, Matrix.mul_one, Matrix.one_mul]
    · have hg₁_u : (glOfAdicCompletion F n w g₁).val.map proj_u = 1 :=
        glOfAdicCompletion_val_snd_of_ne F n huw g₁
      rw [hg₁_u, Matrix.one_mul, Matrix.mul_one]

private lemma exists_congruence_depth_for_trunc_nhds {F : Type*} [Field F] [NumberField F] {n : ℕ}
    (S : Finset (HeightOneSpectrum (𝓞 F)))
    {U : Set (GL (Fin n) (AdeleRing (𝓞 F) F))} (hU : U ∈ 𝓝 1) :
    ∃ m : ℕ, ∀ (k : GL (Fin n) (FiniteAdeleRing (𝓞 F) F))
      (hk : k ∈ congruenceFinGL F n S m),
      truncAdelicGL S (mem_congruenceFinGL_iff.mp hk).1 ∈ U := by
  let emb : GL (Fin n) (AdeleRing (𝓞 F) F) →
      Matrix (Fin n) (Fin n) (AdeleRing (𝓞 F) F) ×
        Matrix (Fin n) (Fin n) (AdeleRing (𝓞 F) F) :=
    fun g ↦ (g.val, (g⁻¹).val)
  have hemb : Topology.IsInducing emb := by
    let hhomeo := (Homeomorph.refl (Matrix (Fin n) (Fin n) (AdeleRing (𝓞 F) F))).prodCongr
      (MulOpposite.opHomeomorph (M := Matrix (Fin n) (Fin n) (AdeleRing (𝓞 F) F))).symm
    have hcomp : emb = hhomeo ∘ Units.embedProduct _ := rfl
    rw [hcomp]
    exact hhomeo.isInducing.comp Units.isInducing_embedProduct
  rw [hemb.nhds_eq_comap, mem_comap] at hU
  obtain ⟨V, hV, hVU⟩ := hU
  rw [nhds_prod_eq, mem_prod_iff] at hV
  obtain ⟨V₁, hV₁, V₂, hV₂, hVprod⟩ := hV
  let suppSMat : (∀ v : S, Matrix (Fin n) (Fin n) (v.1.adicCompletionIntegers F)) →
      Matrix (Fin n) (Fin n) (AdeleRing (𝓞 F) F) :=
    fun M ↦ intTupleToAdelicMat (fun v ↦ if hv : v ∈ S then M (⟨v, hv⟩ : S) else 1)
  have hcont_supp : Continuous suppSMat := by
    refine continuous_pi fun i ↦ continuous_pi fun j ↦ Continuous.prodMk continuous_const ?_
    refine RestrictedProduct.isEmbedding_structureMap.continuous.comp (continuous_pi fun v ↦ ?_)
    by_cases hv : v ∈ S
    · simp only [hv, ↓reduceDIte]
      exact (continuous_apply j).comp ((continuous_apply i).comp (continuous_apply (⟨v, hv⟩ : S)))
    · simp only [hv, ↓reduceDIte]
      exact continuous_const
  let oneS : ∀ v : S, Matrix (Fin n) (Fin n) (v.1.adicCompletionIntegers F) := fun _ ↦ 1
  have honeS : suppSMat oneS = 1 := by
    have heq : (fun v : HeightOneSpectrum (𝓞 F) ↦
        if hv : v ∈ S then oneS (⟨v, hv⟩ : S)
        else (1 : Matrix (Fin n) (Fin n) (v.adicCompletionIntegers F))) =
        fun (v : HeightOneSpectrum (𝓞 F)) ↦
          (1 : Matrix (Fin n) (Fin n) (v.adicCompletionIntegers F)) := by
      funext v
      split_ifs
      · rfl
      · rfl
    dsimp only [suppSMat]
    rw [heq, intTupleToAdelicMat_one]
  have hnhds_S : suppSMat ⁻¹' (V₁ ∩ V₂) ∈ 𝓝 oneS :=
    hcont_supp.continuousAt (honeS ▸ Filter.inter_mem hV₁ hV₂)
  rw [nhds_pi, Filter.mem_pi'] at hnhds_S
  obtain ⟨t_S, U_S, hU_S, hS_sub⟩ := hnhds_S
  have hex_v : ∀ v : S, ∃ m_v : ℕ, ∀ M : Matrix (Fin n) (Fin n) (v.1.adicCompletionIntegers F),
      (∀ i j : Fin n, Valued.v ((M i j : v.1.adicCompletion F) -
        (1 : Matrix (Fin n) (Fin n) (v.1.adicCompletion F)) i j) ≤ WithZero.exp (-(m_v : ℤ))) →
      M ∈ U_S v := by
    intro v
    let U_v : Set (Fin n → Fin n → v.1.adicCompletionIntegers F) := U_S v
    have hUv : U_v ∈ 𝓝 (fun i : Fin n ↦
        (1 : Matrix (Fin n) (Fin n) (v.1.adicCompletionIntegers F)) i) := hU_S v
    rw [nhds_pi, Filter.mem_pi'] at hUv
    obtain ⟨_, W_i, hW_i, hWi_sub⟩ := hUv
    have hex_row : ∀ i : Fin n, ∃ m_i : ℕ, ∀ row : Fin n → v.1.adicCompletionIntegers F,
        (∀ j : Fin n, Valued.v ((row j : v.1.adicCompletion F) -
          (1 : Matrix (Fin n) (Fin n) (v.1.adicCompletion F)) i j) ≤ WithZero.exp (-(m_i : ℤ))) →
        row ∈ W_i i := by
      intro i
      have hWi : W_i i ∈ 𝓝 ((1 : Matrix (Fin n) (Fin n) (v.1.adicCompletionIntegers F)) i) := hW_i i
      rw [nhds_pi, Filter.mem_pi'] at hWi
      obtain ⟨_, Z_j, hZ_j, hZj_sub⟩ := hWi
      have hex_j : ∀ j : Fin n, ∃ m_j : ℕ, ∀ x : v.1.adicCompletionIntegers F,
          Valued.v ((x : v.1.adicCompletion F) -
            (1 : Matrix (Fin n) (Fin n) (v.1.adicCompletion F)) i j) ≤
              WithZero.exp (-(m_j : ℤ)) →
          x ∈ Z_j j := by
        intro j
        have hZj := hZ_j j
        rw [mem_nhds_subtype] at hZj
        obtain ⟨O_j, hOj_nhds, hOj_sub⟩ := hZj
        rw [Valued.mem_nhds] at hOj_nhds
        obtain ⟨γ, hγ_sub⟩ := hOj_nhds
        let γ_emb : ℤᵐ⁰ˣ := Units.map MonoidWithZeroHom.ValueGroup₀.embedding.toMonoidHom γ
        obtain ⟨g_m, hg_m⟩ := WithZero.ne_zero_iff_exists.mp γ_emb.ne_zero
        let z₀ : ℤ := Multiplicative.toAdd g_m
        let m_j : ℕ := (-z₀ + 1).toNat
        have hlt_exp : WithZero.exp (-(m_j : ℤ)) < (γ_emb : ℤᵐ⁰) := by
          rw [← hg_m]
          change WithZero.exp (-(m_j : ℤ)) < WithZero.exp z₀
          rw [WithZero.exp_lt_exp]
          dsimp only [m_j]
          omega
        refine ⟨m_j, fun x hx ↦ hOj_sub (hγ_sub ?_)⟩
        have h1_eq : (((1 : Matrix (Fin n) (Fin n) (v.1.adicCompletionIntegers F)) i j :
            v.1.adicCompletionIntegers F) : v.1.adicCompletion F) =
            (1 : Matrix (Fin n) (Fin n) (v.1.adicCompletion F)) i j := by
          by_cases hij : i = j
          · subst hij
            simp
          · simp [Matrix.one_apply_ne hij]
        change Valued.v.restrict ((x : v.1.adicCompletion F) - _) < γ.1
        rw [Valuation.restrict_lt_iff_lt_embedding, h1_eq]
        exact hx.trans_lt hlt_exp
      choose m_j hm_j using hex_j
      let m_i : ℕ := Finset.univ.sup m_j
      refine ⟨m_i, fun row hrow ↦ hZj_sub fun j _ ↦ hm_j j (row j) ?_⟩
      refine (hrow j).trans ?_
      rw [WithZero.exp_le_exp]
      have hle : m_j j ≤ m_i := Finset.le_sup (Finset.mem_univ j)
      omega
    choose m_i hm_i using hex_row
    let m_v : ℕ := Finset.univ.sup m_i
    refine ⟨m_v, fun M hM ↦ hWi_sub fun i _ ↦ hm_i i (M i) fun j ↦ (hM i j).trans ?_⟩
    rw [WithZero.exp_le_exp]
    have hle : m_i i ≤ m_v := Finset.le_sup (Finset.mem_univ i)
    omega
  choose m_v hm_v using hex_v
  let m : ℕ := Finset.univ.sup m_v
  refine ⟨m, fun k hk ↦ ?_⟩
  have hkm := mem_congruenceFinGL_iff.mp hk
  have hk_int_m := mem_integralFinGL_iff.mp hkm.1
  have hk_inv_m := mem_congruenceFinGL_iff.mp ((congruenceFinGL F n S m).inv_mem hk)
  let M_S : ∀ v : S, Matrix (Fin n) (Fin n) (v.1.adicCompletionIntegers F) :=
    fun v ↦ Matrix.of fun i j ↦
      ⟨k.val i j v.1, FiniteAdeleRing.mem_integralAdeles.mp (hk_int_m.1 i j) v.1⟩
  let Mi_S : ∀ v : S, Matrix (Fin n) (Fin n) (v.1.adicCompletionIntegers F) :=
    fun v ↦ Matrix.of fun i j ↦
      ⟨(k⁻¹).val i j v.1, FiniteAdeleRing.mem_integralAdeles.mp (hk_int_m.2 i j) v.1⟩
  have hMS_mem : M_S ∈ Set.pi t_S U_S := by
    intro v _
    refine hm_v v (M_S v) fun i j ↦ (hkm.2 v.1 v.2 i j).trans ?_
    rw [WithZero.exp_le_exp]
    have hle : m_v v ≤ m := Finset.le_sup (Finset.mem_univ v)
    omega
  have hMiS_mem : Mi_S ∈ Set.pi t_S U_S := by
    intro v _
    refine hm_v v (Mi_S v) fun i j ↦ (hk_inv_m.2 v.1 v.2 i j).trans ?_
    rw [WithZero.exp_le_exp]
    have hle : m_v v ≤ m := Finset.le_sup (Finset.mem_univ v)
    omega
  have hval_eq : (truncAdelicGL S hkm.1).val = suppSMat M_S := by
    dsimp only [truncAdelicGL, suppSMat]
    congr 1
  have hinv_eq : ((truncAdelicGL S hkm.1)⁻¹).val = suppSMat Mi_S := by
    change (truncAdelicGL S hkm.1).inv = suppSMat Mi_S
    dsimp only [truncAdelicGL, suppSMat]
    congr 1
  refine hVU (hVprod ⟨?_, ?_⟩)
  · dsimp only [emb]
    rw [hval_eq]
    exact (hS_sub hMS_mem).1
  · dsimp only [emb]
    rw [hinv_eq]
    exact (hS_sub hMiS_mem).2

private lemma isClosed_sphericalEigenspace_ssv {F : Type*} [Field F] [NumberField F]
    (n : ℕ) (v : HeightOneSpectrum (𝓞 F))
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (π : ContRepresentation ℂ (GL (Fin n) (AdeleRing (𝓞 F) F)) H) (αv : Fin n → ℂˣ) :
    IsClosed (sphericalEigenspace n v π αv : Set H) := by
  rw [← isSeqClosed_iff_isClosed]
  intro seq x hmem hlim
  have hx_inv : ∀ k₀ ∈ localHyperspecialSubgroup F n v,
      π (glOfAdicCompletion F n v k₀) x = x := by
    intro k₀ hk₀
    have ht : Tendsto (fun m ↦ π (glOfAdicCompletion F n v k₀) (seq m)) atTop
        (𝓝 (π (glOfAdicCompletion F n v k₀) x)) :=
      ((π (glOfAdicCompletion F n v k₀)).continuous.tendsto x).comp hlim
    have heq : (fun m ↦ π (glOfAdicCompletion F n v k₀) (seq m)) = seq :=
      funext fun m ↦ (mem_sphericalEigenspace_iff.mp (hmem m)).choose k₀ hk₀
    rw [heq] at ht
    exact tendsto_nhds_unique ht hlim
  refine mem_sphericalEigenspace_iff.mpr ⟨hx_inv, fun ϖ hϖ k hfin ↦ ?_⟩
  let ftype := @Fintype.ofFinite _ hfin
  choose u_rep hu_rep using fun q : localHyperspecialSubgroup F n v ⧸
      sphericalDoubleCosetStab F n v ϖ (k.1 + 1) ↦ Quotient.exists_rep q
  let T_op : H →L[ℂ] H :=
    (@Finset.univ _ ftype).sum fun q ↦
      π (glOfAdicCompletion F n v ((u_rep q).1 * fundamentalCoweightDiag (n := n) ϖ (k.1 + 1)))
  have hT_eq : ∀ (z : H) (hz : ∀ k₀ ∈ localHyperspecialSubgroup F n v,
      π (glOfAdicCompletion F n v k₀) z = z),
      (@Finset.univ _ ftype).sum
        (sphericalCosetTerm π (glOfAdicCompletion F n v) z hz ϖ (k.1 + 1)) = T_op z := by
    intro z hz
    rw [sum_apply]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    conv_lhs => rw [← hu_rep q, sphericalCosetTerm_mk]
  set eig : ℂ := ((Ideal.absNorm v.asIdeal : ℂ) ^
    ((((k.1 + 1 : ℕ) : ℝ) * ((n - (k.1 + 1) : ℕ) : ℝ) / 2 : ℝ) : ℂ)) *
    MvPolynomial.aeval (fun j : Fin n ↦ (αv j : ℂ)) (MvPolynomial.esymm (Fin n) ℂ (k.1 + 1))
  have hseq_eq : ∀ m, T_op (seq m) = eig • seq m := by
    intro m
    obtain ⟨hm_inv, hm_eig⟩ := mem_sphericalEigenspace_iff.mp (hmem m)
    rw [← hT_eq (seq m) hm_inv]
    exact hm_eig ϖ hϖ k hfin
  have ht1 : Tendsto (fun m ↦ T_op (seq m)) atTop (𝓝 (T_op x)) :=
    (T_op.continuous.tendsto x).comp hlim
  have ht2 : Tendsto (fun m ↦ eig • seq m) atTop (𝓝 (eig • x)) :=
    hlim.const_smul eig
  rw [hT_eq x hx_inv]
  exact tendsto_nhds_unique ht1 (ht2.congr fun m ↦ (hseq_eq m).symm)

/-- **Existence of a Nonzero Smooth Simultaneous Spherical Vector**: for any unitary cuspidal
automorphic representation $(\omega, \pi)$ of $\mathrm{GL}_n(\mathbb{A}_F)$ and any finite set $S$
of finite places outside which $\pi$ has unramified Satake parameters $\alpha_v$, there exist a
congruence depth $m \ge 0$, an admissible archimedean bump $\psi$, and a nonzero vector
$y_0 \in H_{\mathrm{fin}}$ fixed by $K_f(S, m)$ such that $y_0$ lies in `sphericalEigenspace` at all
$v \notin S$ and $F_{\psi, K_f(S, m)}(y_0) \neq 0$. -/
theorem exists_smooth_simultaneous_spherical {F : Type*} [Field F] [NumberField F] {n : ℕ}
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {ω : HeckeCharacter F} {π : ContRepresentation ℂ (GL (Fin n) (AdeleRing (𝓞 F) F)) H}
    (hπ : IsUnitaryCuspidalAutomorphicRep ω π)
    (S : Finset (HeightOneSpectrum (𝓞 F)))
    (α : HeightOneSpectrum (𝓞 F) → Fin n → ℂˣ)
    (hα : ∀ v ∉ S, HasUnramifiedSatakeParameter π v (α v)) :
    ∃ (m : ℕ) (ψ : ArchMixedMat F n → ℂ) (y₀ : finSmoothSubmodule π),
      IsAdmissibleArchBump ψ ∧
      y₀ ≠ 0 ∧
      (∀ k ∈ congruenceFinGL F n S m, π (glOfFiniteAdele F n k) y₀.1 = y₀.1) ∧
      (∀ v ∉ S, y₀.1 ∈ sphericalEigenspace n v π (α v)) ∧
      smoothCuspForm ω π ψ (congruenceFinGL F n S m) y₀.1 ≠ 0 := by
  have hπ_copy := hπ
  rcases hπ_copy with ⟨_, _, hunit, hsc, hirr, _, _, ⟨S₀, hS₀⟩⟩
  have hu := (ContRepresentation.isUnitary_iff_mem_unitary π).mpr hunit
  obtain ⟨x₀, hx₀_ne, hx₀_sph⟩ := exists_simultaneous_spherical_eigenvector π hunit hsc hirr
    hS₀ S α hα
  have hx₀_pos : 0 < ‖x₀‖ := norm_pos_iff.mpr hx₀_ne
  have hx₀_out : ∀ v ∉ S, ∀ k ∈ localHyperspecialSubgroup F n v,
      π (glOfAdicCompletion F n v k) x₀ = x₀ :=
    fun v hv ↦ (mem_sphericalEigenspace_iff.mp (hx₀_sph v hv)).choose
  have hnhds_x₀ :
      {g : GL (Fin n) (AdeleRing (𝓞 F) F) | ‖π g x₀ - x₀‖ < ‖x₀‖ / 2} ∈ 𝓝 1 := by
    have hc : Continuous (fun g : GL (Fin n) (AdeleRing (𝓞 F) F) ↦ ‖π g x₀ - x₀‖) :=
      continuous_norm.comp ((hsc x₀).sub continuous_const)
    have h1 : ‖π 1 x₀ - x₀‖ < ‖x₀‖ / 2 := by
      rw [map_one]
      change ‖x₀ - x₀‖ < ‖x₀‖ / 2
      rw [sub_self, norm_zero]
      linarith
    exact hc.continuousAt.preimage_mem_nhds (Iio_mem_nhds h1)
  obtain ⟨m, hm_trunc⟩ := exists_congruence_depth_for_trunc_nhds S hnhds_x₀
  let G_fin := GL (Fin n) (FiniteAdeleRing (𝓞 F) F)
  let _ : MeasurableSpace G_fin := borel G_fin
  have _ : BorelSpace G_fin := ⟨rfl⟩
  have _ : SecondCountableTopology G_fin := secondCountableTopology_finiteAdeleGL F n
  let Kf := congruenceFinGL F n S m
  have hKf : IsOpenCompactSubgroup Kf := isOpenCompactSubgroup_congruenceFinGL F n S m
  let νK := openCompactProbMeasure Kf
  have _ : IsProbabilityMeasure νK := ⟨openCompactProbMeasure_univ_eq_one hKf⟩
  have hae_Kf : ∀ᵐ kf ∂νK, kf ∈ Kf := by
    rw [ae_iff]
    exact openCompactProbMeasure_compl_eq_zero hKf
  have hc_orb : Continuous (fun kf : G_fin ↦ π (glOfFiniteAdele F n kf) x₀) :=
    (hsc x₀).comp (continuous_glOfFiniteAdele F n)
  have hint_orb : Integrable (fun kf : G_fin ↦ π (glOfFiniteAdele F n kf) x₀) νK :=
    Integrable.mono' (integrable_const ‖x₀‖) hc_orb.aestronglyMeasurable
      (Filter.Eventually.of_forall fun kf ↦ (hu.norm_map _ x₀).le)
  let y_vec : H := ∫ kf : G_fin, π (glOfFiniteAdele F n kf) x₀ ∂νK
  have hy_fix : ∀ k ∈ Kf, π (glOfFiniteAdele F n k) y_vec = y_vec := by
    intro k hk
    dsimp only [y_vec]
    rw [← (π (glOfFiniteAdele F n k)).integral_comp_comm hint_orb]
    have hcomp : ∀ kf : G_fin,
        π (glOfFiniteAdele F n k) (π (glOfFiniteAdele F n kf) x₀) =
          π (glOfFiniteAdele F n (k * kf)) x₀ := fun kf ↦ by
      rw [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.mul_def, ← map_mul, ← map_mul]
    have hm_l : Measurable (k * · : G_fin → G_fin) :=
      (continuous_const.mul continuous_id).measurable
    simp_rw [hcomp]
    rw [← integral_map hm_l.aemeasurable hc_orb.aestronglyMeasurable,
      map_mul_left_mem_openCompactProbMeasure hKf hk]
  have hk_act_eq : ∀ (k : G_fin) (hk : k ∈ Kf),
      π (glOfFiniteAdele F n k) x₀ =
        π (truncAdelicGL S (mem_congruenceFinGL_iff.mp hk).1) x₀ := by
    intro k hk
    have hk_i := (mem_congruenceFinGL_iff.mp hk).1
    obtain ⟨_, haway⟩ := truncAdelicGL_props S hk_i
    have hfac : glOfFiniteAdele F n k =
        truncAdelicGL S hk_i * ((truncAdelicGL S hk_i)⁻¹ * glOfFiniteAdele F n k) := by group
    rw [hfac, map_mul, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
      fixed_by_hyperspecialAwaySSV_of_outside π hsc S hx₀_out haway]
  have hy_ne : y_vec ≠ 0 := by
    let l_x₀ : H →L[ℂ] ℂ := InnerProductSpace.toDualMap ℂ H x₀
    have hre_k : ∀ k ∈ Kf,
        ‖x₀‖ ^ 2 / 2 ≤ Complex.reCLM (l_x₀ (π (glOfFiniteAdele F n k) x₀)) := by
      intro k hk
      have hk_i := (mem_congruenceFinGL_iff.mp hk).1
      dsimp only [l_x₀]
      rw [InnerProductSpace.toDualMap_apply_apply, hk_act_eq k hk]
      have hdist : ‖π (truncAdelicGL S hk_i) x₀ - x₀‖ ≤ ‖x₀‖ / 2 := le_of_lt (hm_trunc k hk)
      have hsq : ‖π (truncAdelicGL S hk_i) x₀ - x₀‖ ^ 2 ≤ (‖x₀‖ / 2) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hdist 2
      have hn1 : ‖π (truncAdelicGL S hk_i) x₀‖ = ‖x₀‖ := hu.norm_map _ x₀
      let _ : InnerProductSpace ℝ H := InnerProductSpace.complexToReal
      have hexp : ‖π (truncAdelicGL S hk_i) x₀ - x₀‖ ^ 2 =
          ‖π (truncAdelicGL S hk_i) x₀‖ ^ 2 -
            2 * RCLike.re ⟪π (truncAdelicGL S hk_i) x₀, x₀⟫_ℂ + ‖x₀‖ ^ 2 := by
        rw [InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ),
          InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ),
          InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ)]
        exact @real_inner_sub_sub_self H _ _ (π (truncAdelicGL S hk_i) x₀) x₀
      have hdiv : (‖x₀‖ / 2) ^ 2 = ‖x₀‖ ^ 2 / 4 := by ring
      rw [hexp, hn1, hdiv] at hsq
      have hre_symm : Complex.reCLM ⟪x₀, π (truncAdelicGL S hk_i) x₀⟫_ℂ =
          RCLike.re ⟪π (truncAdelicGL S hk_i) x₀, x₀⟫_ℂ := by
        rw [Complex.reCLM_apply, ← inner_conj_symm]
        exact (RCLike.conj_re (K := ℂ) _).symm
      rw [hre_symm]
      have hsq_nn : 0 ≤ ‖x₀‖ ^ 2 := sq_nonneg ‖x₀‖
      linarith only [hsq, hsq_nn]
    have hy_re : ‖x₀‖ ^ 2 / 2 ≤ Complex.reCLM (l_x₀ y_vec) := by
      dsimp only [y_vec]
      rw [← l_x₀.integral_comp_comm hint_orb,
        ← Complex.reCLM.integral_comp_comm (l_x₀.integrable_comp hint_orb)]
      calc ‖x₀‖ ^ 2 / 2
          = ∫ _ : G_fin, (‖x₀‖ ^ 2 / 2) ∂νK := by
              rw [integral_const, Measure.real, openCompactProbMeasure_univ_eq_one hKf,
                ENNReal.toReal_one, one_smul]
        _ ≤ ∫ kf : G_fin, Complex.reCLM (l_x₀ (π (glOfFiniteAdele F n kf) x₀)) ∂νK :=
              integral_mono_ae (integrable_const _)
                (Complex.reCLM.integrable_comp (l_x₀.integrable_comp hint_orb))
                (hae_Kf.mono hre_k)
    intro hy0
    rw [hy0, map_zero, map_zero] at hy_re
    have hx₀_sq : 0 < ‖x₀‖ ^ 2 := pow_pos hx₀_pos 2
    linarith only [hy_re, hx₀_sq]
  have hy_sph : ∀ w ∉ S, y_vec ∈ sphericalEigenspace n w π (α w) := by
    intro w hw
    let Ew := sphericalEigenspace n w π (α w)
    have hEw_cl : IsClosed (Ew : Set H) := isClosed_sphericalEigenspace_ssv n w π (α w)
    have _ : Ew.HasOrthogonalProjection :=
      @Submodule.HasOrthogonalProjection.ofCompleteSpace _ _ _ _ _ Ew
        (completeSpace_coe_iff_isComplete.mpr hEw_cl.isComplete)
    have hk_Ew : ∀ k ∈ Kf, π (glOfFiniteAdele F n k) x₀ ∈ Ew := by
      intro k hk
      have hk_i := (mem_congruenceFinGL_iff.mp hk).1
      rw [hk_act_eq k hk]
      let g₂ := truncAdelicGL S hk_i
      have hg₂_fst : g₂.val.map Prod.fst = 1 := Matrix.ext fun _ _ ↦ rfl
      have hg₂_w : adicComponentGL n w g₂ = 1 := (truncAdelicGL_props S hk_i).1 w hw
      obtain ⟨hx_w_inv, hx_w_eig⟩ := mem_sphericalEigenspace_iff.mp (hx₀_sph w hw)
      have hg₂x_inv : ∀ kw ∈ localHyperspecialSubgroup F n w,
          π (glOfAdicCompletion F n w kw) (π g₂ x₀) = π g₂ x₀ := by
        intro kw hkw
        rw [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.mul_def, ← map_mul,
          comm_glOfAdic_of_adicComponent_one hg₂_fst hg₂_w kw, map_mul,
          ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, hx_w_inv kw hkw]
      refine mem_sphericalEigenspace_iff.mpr ⟨hg₂x_inv, fun ϖ hϖ r hfin ↦ ?_⟩
      have hterm : ∀ q : localHyperspecialSubgroup F n w ⧸
          sphericalDoubleCosetStab F n w ϖ (r.1 + 1),
          sphericalCosetTerm π (glOfAdicCompletion F n w) (π g₂ x₀) hg₂x_inv ϖ (r.1 + 1) q =
            π g₂ (sphericalCosetTerm π (glOfAdicCompletion F n w) x₀ hx_w_inv ϖ (r.1 + 1) q) := by
        intro q
        refine Quotient.inductionOn q fun u ↦ ?_
        simp only [sphericalCosetTerm_mk, ← ContinuousLinearMap.comp_apply,
          ← ContinuousLinearMap.mul_def, ← map_mul]
        rw [comm_glOfAdic_of_adicComponent_one hg₂_fst hg₂_w]
      rw [Finset.sum_congr rfl fun q _ ↦ hterm q, ← map_sum (π g₂), hx_w_eig ϖ hϖ r hfin,
        ContinuousLinearMap.map_smul]
    change y_vec ∈ Ew
    rw [← Ew.orthogonal_orthogonal]
    intro z hz
    have hlin : ⟪z, y_vec⟫_ℂ =
        ∫ kf : G_fin, ⟪z, π (glOfFiniteAdele F n kf) x₀⟫_ℂ ∂νK := by
      dsimp only [y_vec]
      exact ((InnerProductSpace.toDualMap ℂ H z).integral_comp_comm hint_orb).symm
    rw [hlin]
    refine integral_eq_zero_of_ae (hae_Kf.mono fun kf hkf ↦ ?_)
    dsimp only [Pi.zero_apply]
    rw [← inner_conj_symm, hz _ (hk_Ew kf hkf), map_zero]
  have hy_pos : 0 < ‖y_vec‖ := norm_pos_iff.mpr hy_ne
  let I_mat : ArchMixedMat F n := archInfToMixedMat (1 : GL (Fin n) (InfiniteAdeleRing F))
  let Φ : ArchMixedMat F n → ℝ :=
    fun A ↦ RCLike.re ⟪y_vec, π (glOfInfiniteAdele F n (archMixedToInfGL A)) y_vec⟫_ℂ
  have hΦ_contOn : ContinuousOn Φ (archGLLocus F n) :=
    (Complex.continuous_re.comp (continuous_const.inner
      ((hsc y_vec).comp (continuous_glOfInfiniteAdele F n)))).comp_continuousOn
      continuousOn_archMixedToInfGL
  have hΦ_one : Φ I_mat = ‖y_vec‖ ^ 2 := by
    dsimp only [Φ, I_mat]
    rw [archMixedToInfGL_archInfToMixedMat, map_one, map_one, one_apply_eq_self,
      InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ)]
  let U_pos : Set (ArchMixedMat F n) :=
    archGLLocus F n ∩ {A : ArchMixedMat F n | ‖y_vec‖ ^ 2 / 2 < Φ A}
  have hU_open : IsOpen U_pos :=
    hΦ_contOn.isOpen_inter_preimage (isOpen_archGLLocus F n)
      (isOpen_lt continuous_const continuous_id)
  have hI_mem : I_mat ∈ U_pos := by
    refine ⟨archInfToMixedMat_mem_locus 1, ?_⟩
    change ‖y_vec‖ ^ 2 / 2 < Φ I_mat
    rw [hΦ_one]
    have hy_sq : 0 < ‖y_vec‖ ^ 2 := pow_pos hy_pos 2
    linarith only [hy_sq]
  obtain ⟨f, hf_tsupp, hf_supp, hf_cd, hf_range, hf_one⟩ :=
    exists_contDiff_tsupport_subset (n := (⊤ : ℕ∞)) (hU_open.mem_nhds hI_mem)
  let ψ : ArchMixedMat F n → ℂ := fun A ↦ Complex.ofRealCLM (f A)
  have hψ_tsupp_sub : tsupport ψ ⊆ tsupport f :=
    closure_mono fun A hA h0 ↦ hA (by simp [ψ, h0])
  have hψ : IsAdmissibleArchBump ψ :=
    isAdmissibleArchBump_iff.mpr
      ⟨Complex.ofRealCLM.contDiff.comp hf_cd,
        hf_supp.comp_left (map_zero _),
        fun A hA ↦ mem_archGLLocus_iff.mp ((hψ_tsupp_sub.trans hf_tsupp) hA).1⟩
  have hT_ne : archCompactSmoothOp π ψ Kf y_vec ≠ 0 := by
    let μinf : Measure (ArchMixedMat F n) := Measure.addHaar
    have _ : SecondCountableTopology (ArchMixedMat F n) := by
      have _ : SecondCountableTopology ℂ :=
        Complex.equivRealProdCLM.toHomeomorph.secondCountableTopology
      have _ : Countable {w : InfinitePlace F // w.IsReal} :=
        @Finite.to_countable _ (Finite.of_fintype _)
      have _ : Countable {w : InfinitePlace F // w.IsComplex} :=
        @Finite.to_countable _ (Finite.of_fintype _)
      have _ : SecondCountableTopology ({w : InfinitePlace F // w.IsReal} → ℝ) := inferInstance
      have _ : SecondCountableTopology ({w : InfinitePlace F // w.IsComplex} → ℂ) := inferInstance
      have _ : SecondCountableTopology (mixedEmbedding.mixedSpace F) := inferInstance
      have _ : SecondCountableTopology (Fin n → mixedEmbedding.mixedSpace F) := inferInstance
      infer_instance
    have hT_eq := (archCompactSmoothOp_inner_and_fixed hπ hψ hKf).2.2 y_vec hy_fix
    let g_fn : ArchMixedMat F n → H :=
      fun A ↦ ψ A • π (glOfInfiniteAdele F n (archMixedToInfGL A)) y_vec
    have hg_cont : Continuous g_fn := by
      rw [continuous_iff_continuousAt]
      intro A₀
      by_cases hA₀ : A₀ ∈ archGLLocus F n
      · exact ((Complex.ofRealCLM.continuous.comp hf_cd.continuous).continuousOn.smul
          (((hsc y_vec).comp (continuous_glOfInfiniteAdele F n)).comp_continuousOn
            continuousOn_archMixedToInfGL)).continuousAt
          ((isOpen_archGLLocus F n).mem_nhds hA₀)
      · have hnot : A₀ ∉ tsupport ψ :=
          fun h ↦ hA₀ ((hψ_tsupp_sub.trans hf_tsupp) h).1
        have hnhds : (tsupport ψ)ᶜ ∈ 𝓝 A₀ := (isClosed_tsupport ψ).isOpen_compl.mem_nhds hnot
        refine (continuousAt_const (y := (0 : H))).congr
          (Filter.mem_of_superset hnhds fun A hA ↦ ?_)
        change (0 : H) = g_fn A
        dsimp only [g_fn]
        rw [image_eq_zero_of_notMem_tsupport hA, zero_smul]
    have hg_int : Integrable g_fn μinf :=
      hg_cont.integrable_of_hasCompactSupport
        (HasCompactSupport.of_support_subset_isCompact (hf_supp.comp_left (map_zero _)) fun A hA ↦
          subset_tsupport ψ fun h0 ↦ hA (by simp [g_fn, h0]))
    let l_y : H →L[ℂ] ℂ := InnerProductSpace.toDualMap ℂ H y_vec
    have hre_T : RCLike.re ⟪y_vec, archCompactSmoothOp π ψ Kf y_vec⟫_ℂ =
        ∫ A, f A * Φ A ∂μinf := by
      change Complex.reCLM (l_y (archCompactSmoothOp π ψ Kf y_vec)) = _
      rw [hT_eq, ← l_y.integral_comp_comm hg_int,
        ← Complex.reCLM.integral_comp_comm (l_y.integrable_comp hg_int)]
      refine integral_congr_ae (Filter.Eventually.of_forall fun A ↦ ?_)
      dsimp only [l_y, g_fn, ψ, Φ]
      rw [InnerProductSpace.toDualMap_apply_apply, inner_smul_right, Complex.ofRealCLM_apply,
        Complex.reCLM_apply, Complex.re_ofReal_mul]
      rfl
    have hfΦ_nn : ∀ A : ArchMixedMat F n, 0 ≤ f A * Φ A := by
      intro A
      by_cases hA : A ∈ tsupport f
      · have hf_nn : 0 ≤ f A := (hf_range ⟨A, rfl⟩).1
        have hΦ_pos : 0 < Φ A :=
          (div_pos (pow_pos hy_pos 2) two_pos).trans (hf_tsupp hA).2
        exact mul_nonneg hf_nn hΦ_pos.le
      · rw [image_eq_zero_of_notMem_tsupport hA, zero_mul]
    have hfΦ_int : Integrable (fun A ↦ f A * Φ A) μinf := by
      have heq_l : (fun A ↦ f A * Φ A) = fun A ↦ Complex.reCLM (l_y (g_fn A)) := by
        funext A
        dsimp only [l_y, g_fn, ψ, Φ]
        rw [InnerProductSpace.toDualMap_apply_apply, inner_smul_right, Complex.ofRealCLM_apply,
          Complex.reCLM_apply, Complex.re_ofReal_mul]
        rfl
      rw [heq_l]
      exact Complex.reCLM.integrable_comp (l_y.integrable_comp hg_int)
    let V_half : Set (ArchMixedMat F n) := U_pos ∩ {A | (1 / 2 : ℝ) < f A}
    have hV_open : IsOpen V_half :=
      hU_open.inter (isOpen_lt continuous_const hf_cd.continuous)
    have hV_ne : V_half.Nonempty := by
      refine ⟨I_mat, hI_mem, ?_⟩
      change (1 / 2 : ℝ) < f I_mat
      rw [hf_one]
      norm_num
    have hV_cpt : IsCompact (closure V_half) :=
      IsCompact.of_isClosed_subset hf_supp isClosed_closure
        (closure_minimal (fun A hA ↦ by
          have hfA : (1 / 2 : ℝ) < f A := hA.2
          exact subset_tsupport f (ne_of_gt (lt_trans (by norm_num) hfA)))
          (isClosed_tsupport f))
    have hV_fin : μinf V_half ≠ ⊤ :=
      (measure_mono subset_closure |>.trans_lt hV_cpt.measure_lt_top).ne
    have hμV_pos : 0 < μinf.real V_half :=
      ENNReal.toReal_pos (hV_open.measure_pos μinf hV_ne).ne' hV_fin
    have hpos_int : 0 < ∫ A, f A * Φ A ∂μinf := by
      calc 0 < μinf.real V_half * (‖y_vec‖ ^ 2 / 4) :=
            mul_pos hμV_pos (div_pos (pow_pos hy_pos 2) (by norm_num))
        _ = ∫ _ in V_half, (‖y_vec‖ ^ 2 / 4) ∂μinf := by
            rw [setIntegral_const, smul_eq_mul]
        _ ≤ ∫ A in V_half, f A * Φ A ∂μinf := by
            refine setIntegral_mono_on
              (integrableOn_const hV_fin)
              hfΦ_int.integrableOn hV_open.measurableSet fun A hA ↦ ?_
            have h1 : (1 / 2 : ℝ) ≤ f A := le_of_lt hA.2
            have h2 : ‖y_vec‖ ^ 2 / 2 ≤ Φ A := le_of_lt hA.1.2
            calc ‖y_vec‖ ^ 2 / 4
                = (1 / 2 : ℝ) * (‖y_vec‖ ^ 2 / 2) := by ring
              _ ≤ f A * Φ A := mul_le_mul h1 h2 (by positivity) (by linarith only [h1])
        _ ≤ ∫ A, f A * Φ A ∂μinf :=
            setIntegral_le_integral hfΦ_int (Filter.Eventually.of_forall hfΦ_nn)
    intro hT0
    rw [hT0, inner_zero_right, map_zero] at hre_T
    linarith only [hpos_int, hre_T]
  let y₀ : finSmoothSubmodule π := ⟨y_vec, mem_finSmoothSubmodule_iff.mpr ⟨Kf, hKf, hy_fix⟩⟩
  have hy₀_ne : y₀ ≠ 0 := fun h0 ↦ hy_ne (congrArg Subtype.val h0)
  exact ⟨m, ψ, y₀, hψ, hy₀_ne, hy_fix, hy_sph,
    smoothCuspForm_ne_zero_of_smoothOp_ne_zero hπ hψ hKf hT_ne⟩

end SmoothSpherical

end AutomorphicForm.RankinSelberg

end PaperLib
