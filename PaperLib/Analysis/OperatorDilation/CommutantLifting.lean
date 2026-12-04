/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.OperatorDilation.SchafferLift

import PaperLib.Analysis.InnerProductSpace.DouglasFactorization
import Mathlib.Analysis.Normed.Operator.Extend

/-!
# The Sz.-Nagy–Foias Commutant Lifting Theorem

This module proves the Sz.-Nagy–Foias / Douglas–Muhly–Pearcy commutant lifting theorem on
complex Hilbert spaces via iterative one-step Parrott–Douglas extensions along the nested
minimal-lift filtration:

1. **Minimal commutant lifting**: `OperatorDilation.szNagyFoias_commutant_lifting_minimal`
   constructs a norm-preserving lift `Y : K₁ →L[ℂ] K₂` with `V₂ ∘L Y = Y ∘L V₁`, `‖Y‖ = ‖X‖`, and
   `Y† ∘L i₂ = i₁ ∘L X†` for minimal isometric lifts `(V₁, i₁)` and `(V₂, i₂)`.
2. **General commutant lifting and necessity**: `OperatorDilation.szNagyFoias_commutant_lifting`
   extends the theorem to arbitrary isometric lifts via orthogonal projection onto
   `minimalSubspace`, and `OperatorDilation.commute_of_exists_commutant_lift` proves the converse.
3. **Concrete witnesses on `EuclideanSpace ℂ (Fin 2)`**:
   `OperatorDilation.commutant_lifting_euclideanSpace_fin_two_witness` and
   `OperatorDilation.not_exists_commutant_lift_of_not_commute_fin_two`.

## Main declarations

* `OperatorDilation.szNagyFoias_commutant_lifting_minimal`,
  `OperatorDilation.szNagyFoias_commutant_lifting`,
  `OperatorDilation.commute_of_exists_commutant_lift`.
* `OperatorDilation.commutant_lifting_euclideanSpace_fin_two_witness`,
  `OperatorDilation.not_exists_commutant_lift_of_not_commute_fin_two`.
-/

@[expose] public section

open Filter Topology ContinuousLinearMap
open scoped InnerProductSpace InnerProduct lp

namespace OperatorDilation

section Helpers

private lemma clm_inner_map_map {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] {T : E →L[ℂ] F} (hT : Isometry T) (x y : E) :
    ⟪T x, T y⟫_ℂ = ⟪x, y⟫_ℂ :=
  (⟨T.toLinearMap, hT.norm_map_of_map_zero (map_zero T)⟩ : E →ₗᵢ[ℂ] F).inner_map_map x y

private lemma isometry_adjoint_comp_self {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [CompleteSpace F] {T : E →L[ℂ] F} (hT : Isometry T) : T.adjoint ∘L T = 1 := by
  ext x
  refine ext_inner_right ℂ fun y ↦ ?_
  rw [comp_apply, adjoint_inner_left, clm_inner_map_map hT, one_apply_eq_self]

private lemma isometry_adjoint_apply_apply {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [CompleteSpace F] {T : E →L[ℂ] F} (hT : Isometry T) (x : E) : T.adjoint (T x) = x :=
  DFunLike.congr_fun (isometry_adjoint_comp_self hT) x

private lemma one_sub_adjoint_comp_self_nonneg {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [CompleteSpace F] {R : E →L[ℂ] F} (hR : ‖R‖ ≤ 1) : 0 ≤ 1 - R.adjoint ∘L R := by
  rw [nonneg_iff_isPositive, isPositive_def']
  refine ⟨isPositive_one.isSelfAdjoint.sub (isPositive_adjoint_comp_self R).isSelfAdjoint,
    fun x ↦ ?_⟩
  rw [reApplyInnerSelf_apply]
  simp only [sub_apply, one_apply_eq_self, comp_apply, inner_sub_left, map_sub,
    adjoint_inner_left, ← @InnerProductSpace.norm_sq_eq_re_inner ℂ E,
    ← @InnerProductSpace.norm_sq_eq_re_inner ℂ F]
  have hx : ‖R x‖ ≤ ‖x‖ := (R.le_of_opNorm_le hR x).trans_eq (one_mul _)
  nlinarith [norm_nonneg (R x), norm_nonneg x]

private lemma norm_posSqrt_one_sub_adjoint_comp_self_sq {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [CompleteSpace F] {R : E →L[ℂ] F} (hR : ‖R‖ ≤ 1) (x : E) :
    ‖(1 - R.adjoint ∘L R).posSqrt x‖ ^ 2 = ‖x‖ ^ 2 - ‖R x‖ ^ 2 := by
  rw [norm_posSqrt_apply_sq (one_sub_adjoint_comp_self_nonneg hR)]
  simp only [sub_apply, one_apply_eq_self, comp_apply, inner_sub_left, map_sub,
    adjoint_inner_left, ← @InnerProductSpace.norm_sq_eq_re_inner ℂ E,
    ← @InnerProductSpace.norm_sq_eq_re_inner ℂ F]

private lemma isometry_decomp_id {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [CompleteSpace F] (ι : E →L[ℂ] F) (hι : Isometry ι) :
    ι ∘L ι.adjoint +
      (LinearMap.range ι.toLinearMap)ᗮ.subtypeL ∘L
        (LinearMap.range ι.toLinearMap)ᗮ.subtypeL.adjoint = 1 := by
  let Q := (LinearMap.range ι.toLinearMap)ᗮ
  have : CompleteSpace Q := (Submodule.isClosed_orthogonal _).completeSpace_coe
  ext u
  have hmem : u - ι (ι.adjoint u) ∈ Q := by
    rw [Submodule.mem_orthogonal]
    rintro _ ⟨z, rfl⟩
    change ⟪ι z, u - ι (ι.adjoint u)⟫_ℂ = 0
    rw [inner_sub_right, ← adjoint_inner_right, clm_inner_map_map hι, sub_self]
  have hq : Q.subtypeL.adjoint u = ⟨u - ι (ι.adjoint u), hmem⟩ := by
    refine ext_inner_left ℂ fun v ↦ ?_
    rw [adjoint_inner_right, Submodule.subtypeL_apply]
    have hv : ⟪(v : F), ι (ι.adjoint u)⟫_ℂ = 0 :=
      inner_eq_zero_symm.mp ((Submodule.mem_orthogonal _ (v : F)).mp v.2 _ ⟨ι.adjoint u, rfl⟩)
    change ⟪(v : F), u⟫_ℂ = ⟪(v : F), u - ι (ι.adjoint u)⟫_ℂ
    rw [inner_sub_right, hv, sub_zero]
  change ι (ι.adjoint u) + Q.subtypeL (Q.subtypeL.adjoint u) = u
  simp [hq]

private lemma isometry_orth_norm_sq {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [CompleteSpace F] (ι : E →L[ℂ] F) (hι : Isometry ι) (u : F) :
    ‖u‖ ^ 2 =
      ‖ι.adjoint u‖ ^ 2 + ‖(LinearMap.range ι.toLinearMap)ᗮ.subtypeL.adjoint u‖ ^ 2 := by
  let Q := (LinearMap.range ι.toLinearMap)ᗮ
  have : CompleteSpace Q := (Submodule.isClosed_orthogonal _).completeSpace_coe
  have hsplit : u = ι (ι.adjoint u) + Q.subtypeL (Q.subtypeL.adjoint u) :=
    (DFunLike.congr_fun (isometry_decomp_id ι hι) u).symm
  have horth : ⟪ι (ι.adjoint u), Q.subtypeL (Q.subtypeL.adjoint u)⟫_ℂ = 0 := by
    rw [Submodule.subtypeL_apply]
    exact (Submodule.mem_orthogonal _ _).mp (Q.subtypeL.adjoint u).2 _ ⟨ι.adjoint u, rfl⟩
  have hpyth := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero
    (ι (ι.adjoint u)) (Q.subtypeL (Q.subtypeL.adjoint u)) horth
  rw [← hsplit, hι.norm_map_of_map_zero (map_zero ι), Submodule.subtypeL_apply,
    Submodule.norm_coe] at hpyth
  simpa only [sq] using hpyth

private lemma isometry_orth_add_norm_sq {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    (ι : E →L[ℂ] F) (hι : Isometry ι) (a : E)
    (b : (LinearMap.range ι.toLinearMap)ᗮ) :
    ‖ι a + (LinearMap.range ι.toLinearMap)ᗮ.subtypeL b‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 := by
  have horth : ⟪ι a, (LinearMap.range ι.toLinearMap)ᗮ.subtypeL b⟫_ℂ = 0 := by
    rw [Submodule.subtypeL_apply]
    exact (Submodule.mem_orthogonal _ _).mp b.2 _ ⟨a, rfl⟩
  have hpyth := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero
    (ι a) ((LinearMap.range ι.toLinearMap)ᗮ.subtypeL b) horth
  rw [hι.norm_map_of_map_zero (map_zero ι), Submodule.subtypeL_apply, Submodule.norm_coe] at hpyth
  change ‖ι a + (b : F)‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2
  simpa only [sq] using hpyth

end Helpers

/-! ### Sz.-Nagy–Foias / Douglas–Muhly–Pearcy Commutant Lifting Theorem -/

section CommutantLifting

section Filtration

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

private noncomputable def liftFiltration (V : K →L[ℂ] K) (i : H →L[ℂ] K) (n : ℕ) :
    Submodule ℂ K :=
  (⨆ k ≤ n, LinearMap.range (((V ^ k) ∘L i).toLinearMap)).topologicalClosure

private instance completeSpace_liftFiltration (V : K →L[ℂ] K) (i : H →L[ℂ] K) (n : ℕ) :
    CompleteSpace (liftFiltration V i n) :=
  (Submodule.isClosed_topologicalClosure _).completeSpace_coe

omit [CompleteSpace H] [CompleteSpace K] in
private lemma liftFiltration_mono (V : K →L[ℂ] K) (i : H →L[ℂ] K) {m n : ℕ} (hmn : m ≤ n) :
    liftFiltration V i m ≤ liftFiltration V i n :=
  Submodule.topologicalClosure_mono <|
    iSup_le fun k ↦ iSup_le fun hk ↦
      le_iSup_of_le k (le_iSup_of_le (hk.trans hmn) le_rfl)

private noncomputable def liftInclusion (V : K →L[ℂ] K) (i : H →L[ℂ] K) {m n : ℕ} (hmn : m ≤ n) :
    liftFiltration V i m →L[ℂ] liftFiltration V i n :=
  LinearMap.mkContinuous (Submodule.inclusion (liftFiltration_mono V i hmn)) 1 fun _ ↦ by simp

omit [CompleteSpace H] [CompleteSpace K] in
@[simp]
private lemma coe_liftInclusion_apply (V : K →L[ℂ] K) (i : H →L[ℂ] K) {m n : ℕ} (hmn : m ≤ n)
    (z : liftFiltration V i m) :
    ((liftInclusion V i hmn z : liftFiltration V i n) : K) = (z : K) := rfl

omit [CompleteSpace H] [CompleteSpace K] in
private lemma isometry_liftInclusion (V : K →L[ℂ] K) (i : H →L[ℂ] K) {m n : ℕ} (hmn : m ≤ n) :
    Isometry (liftInclusion V i hmn) :=
  AddMonoidHomClass.isometry_of_norm _ fun _ ↦ rfl

private noncomputable def liftStepEmbed (V : K →L[ℂ] K) (i : H →L[ℂ] K) (n : ℕ) :
    liftFiltration V i n →L[ℂ] liftFiltration V i (n + 1) :=
  liftInclusion V i (Nat.le_succ n)

omit [CompleteSpace H] [CompleteSpace K] in
@[simp]
private lemma coe_liftStepEmbed_apply (V : K →L[ℂ] K) (i : H →L[ℂ] K) (n : ℕ)
    (z : liftFiltration V i n) :
    ((liftStepEmbed V i n z : liftFiltration V i (n + 1)) : K) = (z : K) := rfl

omit [CompleteSpace H] [CompleteSpace K] in
private lemma isometry_liftStepEmbed (V : K →L[ℂ] K) (i : H →L[ℂ] K) (n : ℕ) :
    Isometry (liftStepEmbed V i n) :=
  isometry_liftInclusion V i (Nat.le_succ n)

private noncomputable def liftGenEmbed (V : K →L[ℂ] K) (i : H →L[ℂ] K) (n : ℕ) :
    H →L[ℂ] liftFiltration V i n :=
  ((V ^ n) ∘L i).codRestrict (liftFiltration V i n) fun x ↦
    Submodule.le_topologicalClosure _
      (Submodule.mem_iSup_of_mem n (Submodule.mem_iSup_of_mem le_rfl ⟨x, rfl⟩))

omit [CompleteSpace H] [CompleteSpace K] in
@[simp]
private lemma coe_liftGenEmbed_apply (V : K →L[ℂ] K) (i : H →L[ℂ] K) (n : ℕ) (x : H) :
    ((liftGenEmbed V i n x : liftFiltration V i n) : K) = (V ^ n) (i x) := rfl

private lemma liftGenEmbed_zero_unitary {T : H →L[ℂ] H} {V : K →L[ℂ] K} {i : H →L[ℂ] K}
    (h : IsIsometricLift T V i) :
    (liftGenEmbed V i 0).adjoint ∘L liftGenEmbed V i 0 = 1 ∧
      liftGenEmbed V i 0 ∘L (liftGenEmbed V i 0).adjoint = 1 := by
  have hiso : Isometry (liftGenEmbed V i 0) :=
    AddMonoidHomClass.isometry_of_norm _ fun x ↦ by
      simpa using h.2.1.norm_map_of_map_zero (map_zero i) x
  have h1 : (liftGenEmbed V i 0).adjoint ∘L liftGenEmbed V i 0 = 1 :=
    isometry_adjoint_comp_self hiso
  refine ⟨h1, ?_⟩
  have hdense : DenseRange (liftGenEmbed V i 0) := by
    rw [denseRange_iff_closure_range]
    ext z
    simp only [Set.mem_univ, iff_true]
    have hz : (z : K) ∈ (LinearMap.range i.toLinearMap).topologicalClosure := by
      have hle : liftFiltration V i 0 ≤ (LinearMap.range i.toLinearMap).topologicalClosure := by
        refine Submodule.topologicalClosure_mono (iSup₂_le fun k hk ↦ ?_)
        obtain rfl : k = 0 := Nat.eq_zero_of_le_zero hk
        rintro _ ⟨x, rfl⟩
        exact ⟨x, by simp⟩
      exact hle z.2
    rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe, Metric.mem_closure_iff] at hz
    rw [Metric.mem_closure_iff]
    intro ε hε
    rcases hz ε hε with ⟨_, ⟨x, rfl⟩, hdist⟩
    refine ⟨liftGenEmbed V i 0 x, ⟨x, rfl⟩, ?_⟩
    simpa [Subtype.dist_eq, dist_eq_norm] using hdist
  refine ContinuousLinearMap.ext fun z ↦ ?_
  refine hdense.induction_on z (isClosed_eq
    (liftGenEmbed V i 0 ∘L (liftGenEmbed V i 0).adjoint).continuous continuous_id) fun x ↦ ?_
  simp only [comp_apply, one_apply_eq_self]
  rw [isometry_adjoint_apply_apply hiso x]

omit [CompleteSpace H] [CompleteSpace K] in
private lemma mapsTo_liftFiltration_succ (V : K →L[ℂ] K) (i : H →L[ℂ] K) (n : ℕ) :
    ∀ z ∈ liftFiltration V i n, V z ∈ liftFiltration V i (n + 1) := by
  let S : Submodule ℂ K := ⨆ k ≤ n, LinearMap.range (((V ^ k) ∘L i).toLinearMap)
  let T' : Submodule ℂ K := ⨆ k ≤ n + 1, LinearMap.range (((V ^ k) ∘L i).toLinearMap)
  have hS : S ≤ T'.topologicalClosure.comap V.toLinearMap := by
    refine iSup₂_le fun k hk ↦ ?_
    rintro _ ⟨x, rfl⟩
    change ((V * (V ^ k)) ∘L i) x ∈ T'.topologicalClosure
    rw [← pow_succ']
    exact Submodule.le_topologicalClosure _
      (Submodule.mem_iSup_of_mem (k + 1)
        (Submodule.mem_iSup_of_mem (Nat.add_le_add_right hk 1) ⟨x, rfl⟩))
  have hclosed :
      IsClosed ((T'.topologicalClosure.comap V.toLinearMap : Submodule ℂ K) : Set K) := by
    change IsClosed (V ⁻¹' (T'.topologicalClosure : Set K))
    exact (Submodule.isClosed_topologicalClosure T').preimage V.continuous
  exact fun z hz ↦ Submodule.topologicalClosure_minimal S hS hclosed hz

private noncomputable def liftStepShift (V : K →L[ℂ] K) (i : H →L[ℂ] K) (n : ℕ) :
    liftFiltration V i n →L[ℂ] liftFiltration V i (n + 1) :=
  (V ∘L (liftFiltration V i n).subtypeL).codRestrict (liftFiltration V i (n + 1)) fun z ↦
    mapsTo_liftFiltration_succ V i n z z.2

omit [CompleteSpace H] [CompleteSpace K] in
@[simp]
private lemma coe_liftStepShift_apply (V : K →L[ℂ] K) (i : H →L[ℂ] K) (n : ℕ)
    (z : liftFiltration V i n) :
    ((liftStepShift V i n z : liftFiltration V i (n + 1)) : K) = V (z : K) := rfl

private lemma isometry_liftStepShift {T : H →L[ℂ] H} {V : K →L[ℂ] K} {i : H →L[ℂ] K}
    (h : IsIsometricLift T V i) (n : ℕ) : Isometry (liftStepShift V i n) :=
  AddMonoidHomClass.isometry_of_norm _ fun z ↦ h.1.norm_map_of_map_zero (map_zero V) (z : K)

private lemma adjoint_mapsTo_liftFiltration_pred {T : H →L[ℂ] H} {V : K →L[ℂ] K} {i : H →L[ℂ] K}
    (h : IsIsometricLift T V i) (n : ℕ) :
    ∀ w ∈ liftFiltration V i (n + 1), V.adjoint w ∈ liftFiltration V i n := by
  let S : Submodule ℂ K := ⨆ k ≤ n + 1, LinearMap.range (((V ^ k) ∘L i).toLinearMap)
  let T' : Submodule ℂ K := ⨆ k ≤ n, LinearMap.range (((V ^ k) ∘L i).toLinearMap)
  have hS : S ≤ T'.topologicalClosure.comap V.adjoint.toLinearMap := by
    refine iSup₂_le fun k hk ↦ ?_
    rintro _ ⟨x, rfl⟩
    change V.adjoint ((V ^ k) (i x)) ∈ T'.topologicalClosure
    cases k with
    | zero =>
      rw [pow_zero, one_apply_eq_self, h.adjoint_embed_apply]
      exact Submodule.le_topologicalClosure _
        (Submodule.mem_iSup_of_mem 0
          (Submodule.mem_iSup_of_mem (Nat.zero_le n) ⟨T.adjoint x, by simp⟩))
    | succ m =>
      rw [pow_succ', ContinuousLinearMap.mul_def, comp_apply,
        isometry_adjoint_apply_apply h.1]
      exact Submodule.le_topologicalClosure _
        (Submodule.mem_iSup_of_mem m
          (Submodule.mem_iSup_of_mem (Nat.le_of_succ_le_succ hk) ⟨x, rfl⟩))
  have hclosed :
      IsClosed ((T'.topologicalClosure.comap V.adjoint.toLinearMap : Submodule ℂ K) : Set K) := by
    change IsClosed (V.adjoint ⁻¹' (T'.topologicalClosure : Set K))
    exact (Submodule.isClosed_topologicalClosure T').preimage V.adjoint.continuous
  exact fun w hw ↦ Submodule.topologicalClosure_minimal S hS hclosed hw

private lemma coe_adjoint_liftStepShift_apply {T : H →L[ℂ] H} {V : K →L[ℂ] K} {i : H →L[ℂ] K}
    (h : IsIsometricLift T V i) (n : ℕ) (w : liftFiltration V i (n + 1)) :
    (((liftStepShift V i n).adjoint w : liftFiltration V i n) : K) = V.adjoint (w : K) := by
  let v : liftFiltration V i n :=
    ⟨V.adjoint (w : K), adjoint_mapsTo_liftFiltration_pred h n w w.2⟩
  suffices (liftStepShift V i n).adjoint w = v from congrArg Subtype.val this
  refine ext_inner_left ℂ fun z ↦ ?_
  rw [adjoint_inner_right]
  change ⟪((liftStepShift V i n z : liftFiltration V i (n + 1)) : K), (w : K)⟫_ℂ =
    ⟪(z : K), (v : K)⟫_ℂ
  rw [coe_liftStepShift_apply]
  dsimp only [v]
  exact (adjoint_inner_right V (z : K) (w : K)).symm

private lemma adjoint_liftStepEmbed_comp_liftStepShift_zero {T : H →L[ℂ] H} {V : K →L[ℂ] K}
    {i : H →L[ℂ] K} (h : IsIsometricLift T V i) :
    (liftStepEmbed V i 0).adjoint ∘L liftStepShift V i 0 =
      liftGenEmbed V i 0 ∘L T ∘L (liftGenEmbed V i 0).adjoint := by
  have hunit := liftGenEmbed_zero_unitary h
  suffices ((liftStepEmbed V i 0).adjoint ∘L liftStepShift V i 0) ∘L liftGenEmbed V i 0 =
      liftGenEmbed V i 0 ∘L T by
    calc (liftStepEmbed V i 0).adjoint ∘L liftStepShift V i 0
        = ((liftStepEmbed V i 0).adjoint ∘L liftStepShift V i 0) ∘L
            (liftGenEmbed V i 0 ∘L (liftGenEmbed V i 0).adjoint) := by
          rw [hunit.2]; ext w; simp
      _ = (((liftStepEmbed V i 0).adjoint ∘L liftStepShift V i 0) ∘L liftGenEmbed V i 0) ∘L
            (liftGenEmbed V i 0).adjoint := by ext w; rfl
      _ = (liftGenEmbed V i 0 ∘L T) ∘L (liftGenEmbed V i 0).adjoint := by rw [this]
      _ = liftGenEmbed V i 0 ∘L T ∘L (liftGenEmbed V i 0).adjoint := by ext w; rfl
  refine ContinuousLinearMap.ext fun x ↦ ?_
  refine ext_inner_left ℂ fun z ↦ ?_
  have hzz : z = liftGenEmbed V i 0 ((liftGenEmbed V i 0).adjoint z) := by
    have h1 := DFunLike.congr_fun hunit.2 z
    simpa only [comp_apply, one_apply_eq_self] using h1.symm
  rw [hzz, comp_apply, comp_apply, adjoint_inner_right]
  change ⟪((liftStepEmbed V i 0 (liftGenEmbed V i 0 ((liftGenEmbed V i 0).adjoint z)) :
        liftFiltration V i 1) : K),
      ((liftStepShift V i 0 (liftGenEmbed V i 0 x) : liftFiltration V i 1) : K)⟫_ℂ =
    ⟪((liftGenEmbed V i 0 ((liftGenEmbed V i 0).adjoint z) : liftFiltration V i 0) : K),
      ((liftGenEmbed V i 0 (T x) : liftFiltration V i 0) : K)⟫_ℂ
  rw [coe_liftStepShift_apply, coe_liftStepEmbed_apply,
    coe_liftGenEmbed_apply, coe_liftGenEmbed_apply, coe_liftGenEmbed_apply, pow_zero,
    one_apply_eq_self, one_apply_eq_self, one_apply_eq_self]
  exact (adjoint_inner_left V _ _).symm.trans
    ((congrArg (⟪·, i x⟫_ℂ) (h.adjoint_embed_apply _)).trans
      ((clm_inner_map_map h.2.1 _ _).trans
        ((adjoint_inner_left T _ _).trans (clm_inner_map_map h.2.1 _ _).symm)))

private lemma adjoint_liftStepEmbed_comp_liftStepShift_succ {T : H →L[ℂ] H} {V : K →L[ℂ] K}
    {i : H →L[ℂ] K} (h : IsIsometricLift T V i) (m : ℕ) :
    (liftStepEmbed V i (m + 1)).adjoint ∘L liftStepShift V i (m + 1) =
      liftStepShift V i m ∘L (liftStepEmbed V i m).adjoint := by
  have hadj : (liftStepShift V i (m + 1)).adjoint ∘L liftStepEmbed V i (m + 1) =
      liftStepEmbed V i m ∘L (liftStepShift V i m).adjoint := by
    refine ContinuousLinearMap.ext fun z ↦ ?_
    apply Subtype.ext
    rw [comp_apply, coe_adjoint_liftStepShift_apply h, comp_apply]
    change V.adjoint (z : K) = (((liftStepShift V i m).adjoint z : liftFiltration V i m) : K)
    rw [coe_adjoint_liftStepShift_apply h]
  have hadj' := congrArg ContinuousLinearMap.adjoint hadj
  simpa only [adjoint_comp, adjoint_adjoint] using hadj'

private noncomputable def liftStepOrth (V : K →L[ℂ] K) (i : H →L[ℂ] K) (n : ℕ) :
    Submodule ℂ (liftFiltration V i (n + 1)) :=
  (LinearMap.range ((liftStepEmbed V i n).toLinearMap))ᗮ

private instance completeSpace_liftStepOrth (V : K →L[ℂ] K) (i : H →L[ℂ] K) (n : ℕ) :
    CompleteSpace (liftStepOrth V i n) :=
  (Submodule.isClosed_orthogonal _).completeSpace_coe

private noncomputable def liftStepOrthEmbed (V : K →L[ℂ] K) (i : H →L[ℂ] K) (n : ℕ) :
    liftStepOrth V i n →L[ℂ] liftFiltration V i (n + 1) :=
  (liftStepOrth V i n).subtypeL

end Filtration

variable {H₁ H₂ K₁ K₂ : Type*}
  [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
  [NormedAddCommGroup K₁] [InnerProductSpace ℂ K₁] [CompleteSpace K₁]
  [NormedAddCommGroup K₂] [InnerProductSpace ℂ K₂] [CompleteSpace K₂]

section InductiveStep

private structure LiftStepData (T₁ : H₁ →L[ℂ] H₁) (T₂ : H₂ →L[ℂ] H₂)
    (V₁ : K₁ →L[ℂ] K₁) (i₁ : H₁ →L[ℂ] K₁) (V₂ : K₂ →L[ℂ] K₂) (i₂ : H₂ →L[ℂ] K₂) (n : ℕ) where
  op : liftFiltration V₁ i₁ n →L[ℂ] liftFiltration V₂ i₂ n
  norm_le : ‖op‖ ≤ 1
  intertwine_compression :
    ((liftStepEmbed V₂ i₂ n).adjoint ∘L liftStepShift V₂ i₂ n) ∘L op =
      op ∘L ((liftStepEmbed V₁ i₁ n).adjoint ∘L liftStepShift V₁ i₁ n)

private noncomputable def liftStepZero
    {T₁ : H₁ →L[ℂ] H₁} {T₂ : H₂ →L[ℂ] H₂} {X : H₁ →L[ℂ] H₂}
    (hX : T₂ ∘L X = X ∘L T₁) (hX_norm : ‖X‖ ≤ 1)
    {V₁ : K₁ →L[ℂ] K₁} {i₁ : H₁ →L[ℂ] K₁} (hV₁ : IsIsometricLift T₁ V₁ i₁)
    {V₂ : K₂ →L[ℂ] K₂} {i₂ : H₂ →L[ℂ] K₂} (hV₂ : IsIsometricLift T₂ V₂ i₂) :
    LiftStepData T₁ T₂ V₁ i₁ V₂ i₂ 0 where
  op := liftGenEmbed V₂ i₂ 0 ∘L X ∘L (liftGenEmbed V₁ i₁ 0).adjoint
  norm_le := by
    have he₁ : ‖(liftGenEmbed V₁ i₁ 0).adjoint‖ ≤ 1 := by
      rw [adjoint.norm_map]
      exact (liftGenEmbed V₁ i₁ 0).opNorm_le_bound zero_le_one fun x ↦ by
        rw [one_mul]
        exact le_of_eq (by simpa using hV₁.2.1.norm_map_of_map_zero (map_zero i₁) x)
    have he₂ : ‖liftGenEmbed V₂ i₂ 0‖ ≤ 1 :=
      (liftGenEmbed V₂ i₂ 0).opNorm_le_bound zero_le_one fun x ↦ by
        rw [one_mul]
        exact le_of_eq (by simpa using hV₂.2.1.norm_map_of_map_zero (map_zero i₂) x)
    calc ‖liftGenEmbed V₂ i₂ 0 ∘L X ∘L (liftGenEmbed V₁ i₁ 0).adjoint‖
        ≤ ‖liftGenEmbed V₂ i₂ 0‖ * (‖X‖ * ‖(liftGenEmbed V₁ i₁ 0).adjoint‖) :=
          (opNorm_comp_le _ _).trans
            (mul_le_mul_of_nonneg_left (opNorm_comp_le _ _) (norm_nonneg _))
      _ ≤ 1 * (1 * 1) := by gcongr
      _ = 1 := by norm_num
  intertwine_compression := by
    rw [adjoint_liftStepEmbed_comp_liftStepShift_zero hV₂,
      adjoint_liftStepEmbed_comp_liftStepShift_zero hV₁]
    have hu₁ := (liftGenEmbed_zero_unitary hV₁).1
    have hu₂ := (liftGenEmbed_zero_unitary hV₂).1
    refine ContinuousLinearMap.ext fun z ↦ ?_
    simp only [comp_apply]
    rw [show (liftGenEmbed V₂ i₂ 0).adjoint (liftGenEmbed V₂ i₂ 0 _) = _ from
          DFunLike.congr_fun hu₂ _,
        show (liftGenEmbed V₁ i₁ 0).adjoint (liftGenEmbed V₁ i₁ 0 _) = _ from
          DFunLike.congr_fun hu₁ _]
    exact congrArg (liftGenEmbed V₂ i₂ 0)
      (DFunLike.congr_fun hX ((liftGenEmbed V₁ i₁ 0).adjoint z))

private structure LiftStepSuccResult (T₁ : H₁ →L[ℂ] H₁) (T₂ : H₂ →L[ℂ] H₂)
    (V₁ : K₁ →L[ℂ] K₁) (i₁ : H₁ →L[ℂ] K₁) (V₂ : K₂ →L[ℂ] K₂) (i₂ : H₂ →L[ℂ] K₂) (n : ℕ)
    (prev : LiftStepData T₁ T₂ V₁ i₁ V₂ i₂ n) where
  next : LiftStepData T₁ T₂ V₁ i₁ V₂ i₂ (n + 1)
  adjoint_embed : next.op.adjoint ∘L liftStepEmbed V₂ i₂ n =
    liftStepEmbed V₁ i₁ n ∘L prev.op.adjoint
  intertwine_shift : next.op ∘L liftStepShift V₁ i₁ n = liftStepShift V₂ i₂ n ∘L prev.op

private noncomputable def liftStepSucc
    {T₁ : H₁ →L[ℂ] H₁} {T₂ : H₂ →L[ℂ] H₂}
    {V₁ : K₁ →L[ℂ] K₁} {i₁ : H₁ →L[ℂ] K₁} (hV₁ : IsIsometricLift T₁ V₁ i₁)
    {V₂ : K₂ →L[ℂ] K₂} {i₂ : H₂ →L[ℂ] K₂} (hV₂ : IsIsometricLift T₂ V₂ i₂)
    (n : ℕ) (prev : LiftStepData T₁ T₂ V₁ i₁ V₂ i₂ n) :
    LiftStepSuccResult T₁ T₂ V₁ i₁ V₂ i₂ n prev := by
  let ι₁ := liftStepEmbed V₁ i₁ n
  let ι₂ := liftStepEmbed V₂ i₂ n
  let q₂ := liftStepOrthEmbed V₂ i₂ n
  let W₁ := liftStepShift V₁ i₁ n
  let W₂ := liftStepShift V₂ i₂ n
  let Y := prev.op
  let Yι : liftFiltration V₁ i₁ (n + 1) →L[ℂ] liftFiltration V₂ i₂ n := Y ∘L ι₁.adjoint
  have hι₁_norm : ‖ι₁.adjoint‖ ≤ 1 := by
    rw [adjoint.norm_map]
    exact ι₁.opNorm_le_bound zero_le_one fun x ↦ by
      rw [one_mul]
      exact le_of_eq ((isometry_liftStepEmbed V₁ i₁ n).norm_map_of_map_zero (map_zero ι₁) x)
  have hYι_norm : ‖Yι‖ ≤ 1 :=
    (opNorm_comp_le Y ι₁.adjoint).trans <|
      (mul_le_mul prev.norm_le hι₁_norm (norm_nonneg _) zero_le_one).trans_eq (mul_one 1)
  let Δ₁ : liftFiltration V₁ i₁ (n + 1) →L[ℂ] liftFiltration V₁ i₁ (n + 1) :=
    (1 - Yι.adjoint ∘L Yι).posSqrt
  let A₂ : liftFiltration V₁ i₁ n →L[ℂ] liftStepOrth V₂ i₂ n := q₂.adjoint ∘L W₂ ∘L Y
  let B₁ : liftFiltration V₁ i₁ n →L[ℂ] liftFiltration V₁ i₁ (n + 1) := Δ₁ ∘L W₁
  have hmaj : ∀ z₁ : liftFiltration V₁ i₁ n, ‖A₂ z₁‖ ≤ 1 * ‖B₁ z₁‖ := by
    intro z₁
    rw [one_mul]
    refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    have hW₂_orth := isometry_orth_norm_sq ι₂ (isometry_liftStepEmbed V₂ i₂ n) (W₂ (Y z₁))
    have hW₂_iso : ‖W₂ (Y z₁)‖ ^ 2 = ‖Y z₁‖ ^ 2 := by
      rw [(isometry_liftStepShift hV₂ n).norm_map_of_map_zero (map_zero W₂)]
    have hW₁_iso : ‖W₁ z₁‖ ^ 2 = ‖z₁‖ ^ 2 := by
      rw [(isometry_liftStepShift hV₁ n).norm_map_of_map_zero (map_zero W₁)]
    have hcomm_z : ι₂.adjoint (W₂ (Y z₁)) = Y (ι₁.adjoint (W₁ z₁)) :=
      DFunLike.congr_fun prev.intertwine_compression z₁
    have hY_z₁ : ‖Y z₁‖ ^ 2 ≤ ‖z₁‖ ^ 2 := by
      have h1 : ‖Y z₁‖ ≤ 1 * ‖z₁‖ :=
        (Y.le_opNorm z₁).trans (mul_le_mul_of_nonneg_right prev.norm_le (norm_nonneg z₁))
      rw [one_mul] at h1
      exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr h1
    change ‖q₂.adjoint (W₂ (Y z₁))‖ ^ 2 ≤ ‖Δ₁ (W₁ z₁)‖ ^ 2
    rw [norm_posSqrt_one_sub_adjoint_comp_self_sq hYι_norm (W₁ z₁), hW₁_iso]
    change ‖(LinearMap.range ι₂.toLinearMap)ᗮ.subtypeL.adjoint (W₂ (Y z₁))‖ ^ 2 ≤
      ‖z₁‖ ^ 2 - ‖Y (ι₁.adjoint (W₁ z₁))‖ ^ 2
    rw [← hcomm_z]
    linarith
  let hdoug := Classical.choose_spec
    ((ContinuousLinearMap.forall_norm_le_iff_exists_comp_eq A₂ B₁ zero_le_one).mp hmaj)
  let Γ : liftFiltration V₁ i₁ (n + 1) →L[ℂ] liftStepOrth V₂ i₂ n :=
    Classical.choose
      ((ContinuousLinearMap.forall_norm_le_iff_exists_comp_eq A₂ B₁ zero_le_one).mp hmaj)
  have hΓ_comp : Γ ∘L (Δ₁ ∘L W₁) = q₂.adjoint ∘L W₂ ∘L Y := hdoug.1
  have hΓ_norm : ‖Γ‖ ≤ 1 := hdoug.2
  let Ynext : liftFiltration V₁ i₁ (n + 1) →L[ℂ] liftFiltration V₂ i₂ (n + 1) :=
    ι₂ ∘L Yι + q₂ ∘L Γ ∘L Δ₁
  have hYnext_norm : ‖Ynext‖ ≤ 1 := by
    refine opNorm_le_bound _ zero_le_one fun u ↦ ?_
    rw [one_mul]
    refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    have hpyth := isometry_orth_add_norm_sq ι₂ (isometry_liftStepEmbed V₂ i₂ n)
      (Yι u) (Γ (Δ₁ u))
    have hΓ_sq : ‖Γ (Δ₁ u)‖ ^ 2 ≤ ‖(1 - Yι.adjoint ∘L Yι).posSqrt u‖ ^ 2 := by
      have h1 : ‖Γ (Δ₁ u)‖ ≤ 1 * ‖Δ₁ u‖ :=
        (Γ.le_opNorm (Δ₁ u)).trans (mul_le_mul_of_nonneg_right hΓ_norm (norm_nonneg _))
      rw [one_mul] at h1
      exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr h1
    have hΔ_sq := norm_posSqrt_one_sub_adjoint_comp_self_sq hYι_norm u
    have hΓ_bound : ‖Γ (Δ₁ u)‖ ^ 2 ≤ ‖u‖ ^ 2 - ‖Yι u‖ ^ 2 := hΓ_sq.trans_eq hΔ_sq
    change ‖ι₂ (Yι u) + (LinearMap.range ι₂.toLinearMap)ᗮ.subtypeL (Γ (Δ₁ u))‖ ^ 2 ≤ ‖u‖ ^ 2
    rw [hpyth]
    calc ‖Yι u‖ ^ 2 + ‖Γ (Δ₁ u)‖ ^ 2
        ≤ ‖Yι u‖ ^ 2 + (‖u‖ ^ 2 - ‖Yι u‖ ^ 2) := add_le_add_right hΓ_bound _
      _ = ‖u‖ ^ 2 := add_sub_cancel _ _
  have hadj_embed_left : ι₂.adjoint ∘L Ynext = Y ∘L ι₁.adjoint := by
    refine ContinuousLinearMap.ext fun u ↦ ?_
    have horth : ι₂.adjoint (q₂ (Γ (Δ₁ u))) = 0 := by
      refine ext_inner_left ℂ fun v ↦ ?_
      rw [adjoint_inner_right, inner_zero_right]
      exact (Submodule.mem_orthogonal _ _).mp (Γ (Δ₁ u)).2 _ ⟨v, rfl⟩
    simp only [Ynext, add_apply, comp_apply, map_add, horth, add_zero, Yι]
    exact isometry_adjoint_apply_apply (isometry_liftStepEmbed V₂ i₂ n) (Y (ι₁.adjoint u))
  have hadj_embed : Ynext.adjoint ∘L ι₂ = ι₁ ∘L Y.adjoint := by
    have h1 := congrArg ContinuousLinearMap.adjoint hadj_embed_left
    simpa only [adjoint_comp, adjoint_adjoint] using h1
  have hintertwine_shift : Ynext ∘L W₁ = W₂ ∘L Y := by
    refine ContinuousLinearMap.ext fun z₁ ↦ ?_
    have h1 : Ynext (W₁ z₁) = ι₂ (Y (ι₁.adjoint (W₁ z₁))) + q₂ (q₂.adjoint (W₂ (Y z₁))) := by
      have hΓz : Γ (Δ₁ (W₁ z₁)) = q₂.adjoint (W₂ (Y z₁)) := by
        simpa [comp_apply] using DFunLike.congr_fun hΓ_comp z₁
      simp [Ynext, Yι, hΓz]
    have h2 : W₂ (Y z₁) = ι₂ (ι₂.adjoint (W₂ (Y z₁))) + q₂ (q₂.adjoint (W₂ (Y z₁))) :=
      (DFunLike.congr_fun (isometry_decomp_id ι₂ (isometry_liftStepEmbed V₂ i₂ n))
        (W₂ (Y z₁))).symm
    have hcomm_z : ι₂.adjoint (W₂ (Y z₁)) = Y (ι₁.adjoint (W₁ z₁)) :=
      DFunLike.congr_fun prev.intertwine_compression z₁
    rw [comp_apply, comp_apply, h1, ← hcomm_z, ← h2]
  have hintertwine_comp :
      ((liftStepEmbed V₂ i₂ (n + 1)).adjoint ∘L liftStepShift V₂ i₂ (n + 1)) ∘L Ynext =
        Ynext ∘L ((liftStepEmbed V₁ i₁ (n + 1)).adjoint ∘L liftStepShift V₁ i₁ (n + 1)) := by
    rw [adjoint_liftStepEmbed_comp_liftStepShift_succ hV₂ n,
      adjoint_liftStepEmbed_comp_liftStepShift_succ hV₁ n]
    refine ContinuousLinearMap.ext fun u ↦ ?_
    have h1 := DFunLike.congr_fun hadj_embed_left u
    have h2 := DFunLike.congr_fun hintertwine_shift ((liftStepEmbed V₁ i₁ n).adjoint u)
    simp only [comp_apply] at h1 h2 ⊢
    rw [h1, h2]
  exact ⟨⟨Ynext, hYnext_norm, hintertwine_comp⟩, hadj_embed, hintertwine_shift⟩

private noncomputable def liftStepSeq
    {T₁ : H₁ →L[ℂ] H₁} {T₂ : H₂ →L[ℂ] H₂} {X : H₁ →L[ℂ] H₂}
    (hX : T₂ ∘L X = X ∘L T₁) (hX_norm : ‖X‖ ≤ 1)
    {V₁ : K₁ →L[ℂ] K₁} {i₁ : H₁ →L[ℂ] K₁} (hV₁ : IsIsometricLift T₁ V₁ i₁)
    {V₂ : K₂ →L[ℂ] K₂} {i₂ : H₂ →L[ℂ] K₂} (hV₂ : IsIsometricLift T₂ V₂ i₂) :
    ∀ n : ℕ, LiftStepData T₁ T₂ V₁ i₁ V₂ i₂ n
  | 0 => liftStepZero hX hX_norm hV₁ hV₂
  | n + 1 => (liftStepSucc hV₁ hV₂ n (liftStepSeq hX hX_norm hV₁ hV₂ n)).next

private lemma liftStepSeq_coherent
    {T₁ : H₁ →L[ℂ] H₁} {T₂ : H₂ →L[ℂ] H₂} {X : H₁ →L[ℂ] H₂}
    (hX : T₂ ∘L X = X ∘L T₁) (hX_norm : ‖X‖ ≤ 1)
    {V₁ : K₁ →L[ℂ] K₁} {i₁ : H₁ →L[ℂ] K₁} (hV₁ : IsIsometricLift T₁ V₁ i₁)
    {V₂ : K₂ →L[ℂ] K₂} {i₂ : H₂ →L[ℂ] K₂} (hV₂ : IsIsometricLift T₂ V₂ i₂)
    {m n : ℕ} (hmn : m ≤ n) :
    (liftStepSeq hX hX_norm hV₁ hV₂ n).op.adjoint ∘L liftInclusion V₂ i₂ hmn =
      liftInclusion V₁ i₁ hmn ∘L (liftStepSeq hX hX_norm hV₁ hV₂ m).op.adjoint := by
  induction hmn with
  | refl =>
    have hid₁ : liftInclusion V₁ i₁ (le_refl m) = 1 :=
      ContinuousLinearMap.ext fun _ ↦ Subtype.ext rfl
    have hid₂ : liftInclusion V₂ i₂ (le_refl m) = 1 :=
      ContinuousLinearMap.ext fun _ ↦ Subtype.ext rfl
    rw [hid₁, hid₂]
    ext w
    simp
  | @step k hmk ih =>
    refine ContinuousLinearMap.ext fun z ↦ ?_
    apply Subtype.ext
    have hadj := DFunLike.congr_fun
      (liftStepSucc hV₁ hV₂ k (liftStepSeq hX hX_norm hV₁ hV₂ k)).adjoint_embed
      (liftInclusion V₂ i₂ hmk z)
    have hih := congrArg Subtype.val (DFunLike.congr_fun ih z)
    have hadj_val := congrArg Subtype.val hadj
    simp only [liftStepSeq, comp_apply, coe_liftStepEmbed_apply, coe_liftInclusion_apply]
      at hadj_val hih ⊢
    exact hadj_val.trans hih

private lemma szNagyFoias_commutant_lifting_minimal_contraction
    {T₁ : H₁ →L[ℂ] H₁} {T₂ : H₂ →L[ℂ] H₂}
    {X : H₁ →L[ℂ] H₂} (hX : T₂ ∘L X = X ∘L T₁) (hX_norm : ‖X‖ ≤ 1)
    {V₁ : K₁ →L[ℂ] K₁} {i₁ : H₁ →L[ℂ] K₁} (hV₁ : IsMinimalIsometricLift T₁ V₁ i₁)
    {V₂ : K₂ →L[ℂ] K₂} {i₂ : H₂ →L[ℂ] K₂} (hV₂ : IsMinimalIsometricLift T₂ V₂ i₂) :
    ∃ Y : K₁ →L[ℂ] K₂, V₂ ∘L Y = Y ∘L V₁ ∧ ‖Y‖ ≤ 1 ∧ Y.adjoint ∘L i₂ = i₁ ∘L X.adjoint := by
  let Yseq := liftStepSeq hX hX_norm hV₁.1 hV₂.1
  let e₂ : (ℕ →₀ H₂) →ₗ[ℂ] K₂ := Finsupp.lsum ℂ fun m : ℕ ↦ ((V₂ ^ m) ∘L i₂).toLinearMap
  let f : (ℕ →₀ H₂) →ₗ[ℂ] K₁ :=
    Finsupp.lsum ℂ fun m : ℕ ↦
      ((liftFiltration V₁ i₁ m).subtypeL ∘L (Yseq m).op.adjoint ∘L
        liftGenEmbed V₂ i₂ m).toLinearMap
  have hrange₂ : LinearMap.range e₂ = ⨆ m : ℕ, LinearMap.range (((V₂ ^ m) ∘L i₂).toLinearMap) := by
    refine le_antisymm ?_ ?_
    · rintro _ ⟨α, rfl⟩
      rw [Finsupp.lsum_apply, Finsupp.sum]
      exact Submodule.sum_mem _ fun m _ ↦ Submodule.mem_iSup_of_mem m ⟨α m, rfl⟩
    · refine iSup_le fun m ↦ ?_
      rintro _ ⟨x, rfl⟩
      exact ⟨Finsupp.single m x, by simp [e₂]⟩
  have hdense₂ : DenseRange e₂ := by
    have hset₂ : Set.range e₂ = (LinearMap.range e₂ : Set K₂) := rfl
    rw [denseRange_iff_closure_range, hset₂, ← Submodule.topologicalClosure_coe,
      hrange₂, hV₂.2, Submodule.top_coe]
  have hbound : ∀ α : ℕ →₀ H₂, ‖f α‖ ≤ 1 * ‖e₂ α‖ := by
    intro α
    rw [one_mul]
    let N : ℕ := α.support.sup id
    have hmemN : ∀ m ∈ α.support, m ≤ N := fun m hm ↦ Finset.le_sup (f := id) hm
    let uN : liftFiltration V₂ i₂ N :=
      ∑ m ∈ α.support.attach,
        liftInclusion V₂ i₂ (hmemN m.1 m.2) (liftGenEmbed V₂ i₂ m.1 (α m.1))
    have huN_val : (uN : K₂) = e₂ α := by
      have hterm : ∀ m ∈ α.support.attach,
          ((liftInclusion V₂ i₂ (hmemN m.1 m.2) (liftGenEmbed V₂ i₂ m.1 (α m.1)) :
            liftFiltration V₂ i₂ N) : K₂) = ((V₂ ^ m.1) ∘L i₂) (α m.1) :=
        fun m _ ↦ coe_liftGenEmbed_apply V₂ i₂ m.1 (α m.1)
      rw [Submodule.coe_sum, Finset.sum_congr rfl hterm,
        Finset.sum_attach α.support (fun m ↦ ((V₂ ^ m) ∘L i₂) (α m))]
      rfl
    have hfN_val : f α = (((Yseq N).op.adjoint uN : liftFiltration V₁ i₁ N) : K₁) := by
      have hterm : ∀ m ∈ α.support.attach,
          (((Yseq N).op.adjoint (liftInclusion V₂ i₂ (hmemN m.1 m.2)
            (liftGenEmbed V₂ i₂ m.1 (α m.1))) : liftFiltration V₁ i₁ N) : K₁) =
          (((Yseq m.1).op.adjoint (liftGenEmbed V₂ i₂ m.1 (α m.1)) :
            liftFiltration V₁ i₁ m.1) : K₁) := by
        intro m _
        have hcoh := DFunLike.congr_fun
          (liftStepSeq_coherent hX hX_norm hV₁.1 hV₂.1 (hmemN m.1 m.2))
          (liftGenEmbed V₂ i₂ m.1 (α m.1))
        have hcoh_val := congrArg Subtype.val hcoh
        simp only [comp_apply, coe_liftInclusion_apply] at hcoh_val
        dsimp only [Yseq]
        exact hcoh_val
      rw [map_sum, Submodule.coe_sum, Finset.sum_congr rfl hterm,
        Finset.sum_attach α.support (fun m ↦
          (((Yseq m).op.adjoint (liftGenEmbed V₂ i₂ m (α m)) : liftFiltration V₁ i₁ m) : K₁))]
      rfl
    rw [hfN_val, ← huN_val]
    change ‖(Yseq N).op.adjoint uN‖ ≤ ‖uN‖
    refine ((Yseq N).op.adjoint.le_opNorm uN).trans ?_
    rw [adjoint.norm_map]
    exact mul_le_of_le_one_left (norm_nonneg uN) (Yseq N).norm_le
  let Z : K₂ →L[ℂ] K₁ := f.extendOfNorm e₂
  have hZe : ∀ α : ℕ →₀ H₂, Z (e₂ α) = f α := f.extendOfNorm_eq hdense₂ ⟨1, hbound⟩
  have hZ_norm : ‖Z‖ ≤ 1 := by
    refine opNorm_le_bound _ zero_le_one fun w ↦ ?_
    rw [one_mul]
    refine hdense₂.induction_on w (isClosed_le Z.continuous.norm continuous_norm) fun α ↦ ?_
    rw [hZe α]
    simpa only [one_mul] using hbound α
  have hZ_i₂ : Z ∘L i₂ = i₁ ∘L X.adjoint := by
    refine ContinuousLinearMap.ext fun x ↦ ?_
    have h0 := hZe (Finsupp.single 0 x)
    have he0 : e₂ (Finsupp.single 0 x) = i₂ x := by simp [e₂]
    have hu₂ : (liftGenEmbed V₂ i₂ 0).adjoint (liftGenEmbed V₂ i₂ 0 x) = x :=
      DFunLike.congr_fun (liftGenEmbed_zero_unitary hV₂.1).1 x
    rw [comp_apply, ← he0, h0]
    simp only [f, Finsupp.lsum_apply, Finsupp.sum_single_index, map_zero,
      ContinuousLinearMap.coe_coe, comp_apply, Submodule.subtypeL_apply, Yseq, liftStepSeq,
      liftStepZero, adjoint_comp, adjoint_adjoint, hu₂]
    rfl
  have hZ_adj : Z ∘L V₂.adjoint = V₁.adjoint ∘L Z := by
    have hXadj : X.adjoint ∘L T₂.adjoint = T₁.adjoint ∘L X.adjoint := by
      simpa only [adjoint_comp] using congrArg ContinuousLinearMap.adjoint hX
    refine ContinuousLinearMap.ext fun w ↦ ?_
    refine hdense₂.induction_on w
      (isClosed_eq (Z ∘L V₂.adjoint).continuous (V₁.adjoint ∘L Z).continuous) fun α ↦ ?_
    simp only [comp_apply, e₂, Finsupp.lsum_apply, Finsupp.sum, map_sum,
      ContinuousLinearMap.coe_coe]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hZm : Z ((V₂ ^ m) (i₂ (α m))) =
        (((Yseq m).op.adjoint (liftGenEmbed V₂ i₂ m (α m)) : liftFiltration V₁ i₁ m) : K₁) := by
      have hm := hZe (Finsupp.single m (α m))
      simp only [e₂, f, Finsupp.lsum_apply, Finsupp.sum_single_index, map_zero,
        ContinuousLinearMap.coe_coe, comp_apply, Submodule.subtypeL_apply] at hm
      exact hm
    cases m with
    | zero =>
      simp only [pow_zero, one_apply_eq_self]
      rw [hV₂.1.adjoint_embed_apply]
      change (Z ∘L i₂) (T₂.adjoint (α 0)) = V₁.adjoint ((Z ∘L i₂) (α 0))
      rw [hZ_i₂, comp_apply, comp_apply, hV₁.1.adjoint_embed_apply]
      exact congrArg i₁ (DFunLike.congr_fun hXadj (α 0))
    | succ k =>
      have hV₂_succ : V₂.adjoint ((V₂ ^ (k + 1)) (i₂ (α (k + 1)))) = (V₂ ^ k) (i₂ (α (k + 1))) := by
        rw [pow_succ', ContinuousLinearMap.mul_def, comp_apply,
          isometry_adjoint_apply_apply hV₂.1.1]
      have hZk : Z ((V₂ ^ k) (i₂ (α (k + 1)))) =
          (((Yseq k).op.adjoint (liftGenEmbed V₂ i₂ k (α (k + 1))) :
            liftFiltration V₁ i₁ k) : K₁) := by
        have hk := hZe (Finsupp.single k (α (k + 1)))
        simp only [e₂, f, Finsupp.lsum_apply, Finsupp.sum_single_index, map_zero,
          ContinuousLinearMap.coe_coe, comp_apply, Submodule.subtypeL_apply] at hk
        exact hk
      rw [hV₂_succ, hZk, hZm]
      have hW₂_gen : (liftStepShift V₂ i₂ k).adjoint (liftGenEmbed V₂ i₂ (k + 1) (α (k + 1))) =
          liftGenEmbed V₂ i₂ k (α (k + 1)) := by
        apply Subtype.ext
        rw [coe_adjoint_liftStepShift_apply hV₂.1, coe_liftGenEmbed_apply,
          coe_liftGenEmbed_apply, pow_succ', ContinuousLinearMap.mul_def, comp_apply,
          isometry_adjoint_apply_apply hV₂.1.1]
      have hshift_adj : (liftStepShift V₁ i₁ k).adjoint ∘L (Yseq (k + 1)).op.adjoint =
          (Yseq k).op.adjoint ∘L (liftStepShift V₂ i₂ k).adjoint := by
        have h1 := congrArg ContinuousLinearMap.adjoint
          (liftStepSucc hV₁.1 hV₂.1 k (liftStepSeq hX hX_norm hV₁.1 hV₂.1 k)).intertwine_shift
        simpa only [adjoint_comp, Yseq, liftStepSeq] using h1
      have hstep := DFunLike.congr_fun hshift_adj (liftGenEmbed V₂ i₂ (k + 1) (α (k + 1)))
      rw [comp_apply, comp_apply, hW₂_gen] at hstep
      have hcoe := congrArg Subtype.val hstep
      rw [coe_adjoint_liftStepShift_apply hV₁.1] at hcoe
      exact hcoe.symm
  refine ⟨Z.adjoint, ?_, ?_, ?_⟩
  · have h1 := congrArg ContinuousLinearMap.adjoint hZ_adj
    simpa only [adjoint_comp, adjoint_adjoint] using h1
  · rwa [adjoint.norm_map]
  · rwa [adjoint_adjoint]

end InductiveStep

/-- **Sz.-Nagy–Foias commutant lifting theorem (minimal case).** Given contractions `T₁, T₂`,
an intertwiner `X` with `T₂ ∘L X = X ∘L T₁`, and minimal isometric lifts `(V₁, i₁)` of `T₁` and
`(V₂, i₂)` of `T₂`, there exists `Y : K₁ →L[ℂ] K₂` lifting `X` such that `V₂ ∘L Y = Y ∘L V₁`,
`‖Y‖ = ‖X‖`, and `Y† ∘L i₂ = i₁ ∘L X†`. -/
theorem szNagyFoias_commutant_lifting_minimal
    {T₁ : H₁ →L[ℂ] H₁} (hT₁ : ‖T₁‖ ≤ 1)
    {T₂ : H₂ →L[ℂ] H₂} (hT₂ : ‖T₂‖ ≤ 1)
    {X : H₁ →L[ℂ] H₂} (hX : T₂ ∘L X = X ∘L T₁)
    {V₁ : K₁ →L[ℂ] K₁} {i₁ : H₁ →L[ℂ] K₁} (hV₁ : IsMinimalIsometricLift T₁ V₁ i₁)
    {V₂ : K₂ →L[ℂ] K₂} {i₂ : H₂ →L[ℂ] K₂} (hV₂ : IsMinimalIsometricLift T₂ V₂ i₂) :
    ∃ Y : K₁ →L[ℂ] K₂, V₂ ∘L Y = Y ∘L V₁ ∧ ‖Y‖ = ‖X‖ ∧ Y.adjoint ∘L i₂ = i₁ ∘L X.adjoint := by
  have _ := hT₁
  have _ := hT₂
  by_cases hX0 : X = 0
  · subst hX0
    exact ⟨0, by simp, by simp, by simp⟩
  · have hpos : 0 < ‖X‖ := norm_pos_iff.mpr hX0
    let c : ℂ := ((‖X‖⁻¹ : ℝ) : ℂ)
    let X₀ : H₁ →L[ℂ] H₂ := c • X
    have hc_norm : ‖c‖ = ‖X‖⁻¹ := by simp [c]
    have hX₀_norm : ‖X₀‖ ≤ 1 := by rw [norm_smul, hc_norm, inv_mul_cancel₀ hpos.ne']
    have hX₀_comm : T₂ ∘L X₀ = X₀ ∘L T₁ := by ext x; simp [X₀, hX]
    obtain ⟨Y₀, hY₀_V, hY₀_norm, hY₀_i⟩ :=
      szNagyFoias_commutant_lifting_minimal_contraction hX₀_comm hX₀_norm hV₁ hV₂
    let Y : K₁ →L[ℂ] K₂ := ((‖X‖ : ℝ) : ℂ) • Y₀
    have hY_adj_i : Y.adjoint ∘L i₂ = i₁ ∘L X.adjoint := by
      refine ContinuousLinearMap.ext fun x ↦ ?_
      have h1 : Y₀.adjoint (i₂ x) = i₁ (X₀.adjoint x) := DFunLike.congr_fun hY₀_i x
      have hX₀_adj : X₀.adjoint = ((‖X‖⁻¹ : ℝ) : ℂ) • X.adjoint := by
        refine ContinuousLinearMap.ext fun v ↦ ext_inner_left ℂ fun w ↦ ?_
        dsimp only [X₀, c]
        rw [adjoint_inner_right, smul_apply, smul_apply, inner_smul_left, inner_smul_right,
          adjoint_inner_right, Complex.conj_ofReal]
      have hY_adj : Y.adjoint = ((‖X‖ : ℝ) : ℂ) • Y₀.adjoint := by
        refine ContinuousLinearMap.ext fun v ↦ ext_inner_left ℂ fun w ↦ ?_
        dsimp only [Y]
        rw [adjoint_inner_right, smul_apply, smul_apply, inner_smul_left, inner_smul_right,
          adjoint_inner_right, Complex.conj_ofReal]
      rw [comp_apply, hY_adj, smul_apply, h1, hX₀_adj, smul_apply, map_smul,
        smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hpos.ne', Complex.ofReal_one, one_smul]
      rfl
    have hY_norm : ‖Y‖ = ‖X‖ := by
      refine le_antisymm ?_ ?_
      · rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg X)]
        exact mul_le_of_le_one_right (norm_nonneg X) hY₀_norm
      · have hX_eq : X.adjoint = i₁.adjoint ∘L Y.adjoint ∘L i₂ := by
          rw [hY_adj_i, ← comp_assoc, hV₁.1.embed_adjoint_comp_embed]
          ext x
          simp
        rw [← adjoint.norm_map X, hX_eq]
        have hi₁_adj : ‖i₁.adjoint‖ ≤ 1 := by
          rw [adjoint.norm_map]
          exact i₁.opNorm_le_bound zero_le_one fun x ↦ by
            rw [one_mul]
            exact le_of_eq (hV₁.1.2.1.norm_map_of_map_zero (map_zero i₁) x)
        have hi₂ : ‖i₂‖ ≤ 1 := i₂.opNorm_le_bound zero_le_one fun x ↦ by
          rw [one_mul]
          exact le_of_eq (hV₂.1.2.1.norm_map_of_map_zero (map_zero i₂) x)
        have hY_adj_le : ‖Y.adjoint‖ ≤ ‖Y‖ := by rw [adjoint.norm_map]
        calc ‖i₁.adjoint ∘L Y.adjoint ∘L i₂‖
            ≤ ‖i₁.adjoint‖ * (‖Y.adjoint‖ * ‖i₂‖) :=
              (opNorm_comp_le _ _).trans
                (mul_le_mul_of_nonneg_left (opNorm_comp_le _ _) (norm_nonneg _))
          _ ≤ 1 * (‖Y‖ * 1) := by gcongr
          _ = ‖Y‖ := by ring
    exact ⟨Y, by ext z; simp [Y, DFunLike.congr_fun hY₀_V z], hY_norm, hY_adj_i⟩

/-- **Sz.-Nagy–Foias commutant lifting theorem.** Given contractions `T₁, T₂`, an intertwiner
`X` with `T₂ ∘L X = X ∘L T₁`, and arbitrary isometric lifts `(V₁, i₁)` of `T₁` and `(V₂, i₂)`
of `T₂`, there exists `Y : K₁ →L[ℂ] K₂` lifting `X` such that `V₂ ∘L Y = Y ∘L V₁`,
`‖Y‖ = ‖X‖`, and `Y† ∘L i₂ = i₁ ∘L X†`. -/
theorem szNagyFoias_commutant_lifting
    {T₁ : H₁ →L[ℂ] H₁} (hT₁ : ‖T₁‖ ≤ 1)
    {T₂ : H₂ →L[ℂ] H₂} (hT₂ : ‖T₂‖ ≤ 1)
    {X : H₁ →L[ℂ] H₂} (hX : T₂ ∘L X = X ∘L T₁)
    {V₁ : K₁ →L[ℂ] K₁} {i₁ : H₁ →L[ℂ] K₁} (hV₁ : IsIsometricLift T₁ V₁ i₁)
    {V₂ : K₂ →L[ℂ] K₂} {i₂ : H₂ →L[ℂ] K₂} (hV₂ : IsIsometricLift T₂ V₂ i₂) :
    ∃ Y : K₁ →L[ℂ] K₂, V₂ ∘L Y = Y ∘L V₁ ∧ ‖Y‖ = ‖X‖ ∧ Y.adjoint ∘L i₂ = i₁ ∘L X.adjoint := by
  let M₁ := minimalSubspace V₁ i₁
  let M₂ := minimalSubspace V₂ i₂
  have : CompleteSpace M₁ := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  have : CompleteSpace M₂ := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  obtain ⟨Y₀, hY₀_V, hY₀_norm, hY₀_i⟩ := szNagyFoias_commutant_lifting_minimal hT₁ hT₂ hX
    (isMinimalIsometricLift_minimalLift hV₁) (isMinimalIsometricLift_minimalLift hV₂)
  let P₁ : K₁ →L[ℂ] M₁ := M₁.orthogonalProjectionOnto
  let P₂ : K₂ →L[ℂ] M₂ := M₂.orthogonalProjectionOnto
  let j₁ : M₁ →L[ℂ] K₁ := M₁.subtypeL
  let j₂ : M₂ →L[ℂ] K₂ := M₂.subtypeL
  have hj₁_adj : j₁.adjoint = P₁ := M₁.adjoint_subtypeL
  have hj₂_adj : j₂.adjoint = P₂ := M₂.adjoint_subtypeL
  have hP₁_V₁ : P₁ ∘L V₁ = minimalLiftOp V₁ i₁ ∘L P₁ := by
    refine ContinuousLinearMap.ext fun z ↦ ?_
    refine ext_inner_right ℂ fun w ↦ ?_
    let w' : M₁ := ⟨V₁.adjoint (w : K₁), hV₁.adjoint_mapsTo_minimalSubspace w w.2⟩
    have horth1 := Submodule.sub_starProjection_mem_orthogonal (V₁ z) w w.2
    have horth2 := Submodule.sub_starProjection_mem_orthogonal z w' w'.2
    rw [inner_sub_right, sub_eq_zero] at horth1 horth2
    rw [comp_apply, comp_apply]
    change ⟪(P₁ (V₁ z) : K₁), (w : K₁)⟫_ℂ = ⟪(minimalLiftOp V₁ i₁ (P₁ z) : K₁), (w : K₁)⟫_ℂ
    rw [coe_minimalLiftOp_apply, Submodule.coe_orthogonalProjectionOnto_apply,
      Submodule.coe_orthogonalProjectionOnto_apply, ← inner_conj_symm _ (w : K₁), ← horth1,
      inner_conj_symm, ← adjoint_inner_right, ← adjoint_inner_right,
      show V₁.adjoint (w : K₁) = (w' : K₁) from rfl, ← inner_conj_symm _ (w' : K₁),
      horth2, inner_conj_symm]
  have hP₂_i₂ : P₂ ∘L i₂ = minimalLiftEmbed V₂ i₂ := by
    refine ContinuousLinearMap.ext fun x ↦ ?_
    apply Subtype.ext
    rw [comp_apply, Submodule.coe_orthogonalProjectionOnto_apply,
      Submodule.starProjection_eq_self_iff.mpr (embed_apply_mem_minimalSubspace V₂ i₂ x),
      coe_minimalLiftEmbed_apply]
  let Y : K₁ →L[ℂ] K₂ := j₂ ∘L Y₀ ∘L P₁
  have hY_V : V₂ ∘L Y = Y ∘L V₁ := by
    refine ContinuousLinearMap.ext fun z ↦ ?_
    have h1 := DFunLike.congr_fun hY₀_V (P₁ z)
    have h2 := DFunLike.congr_fun hP₁_V₁ z
    simp only [comp_apply] at h1 h2
    simp only [Y, comp_apply, j₂, Submodule.subtypeL_apply, ← coe_minimalLiftOp_apply V₂ i₂]
    rw [h1, h2]
  have hY_i : Y.adjoint ∘L i₂ = i₁ ∘L X.adjoint := by
    refine ContinuousLinearMap.ext fun x ↦ ?_
    have hadj : Y.adjoint = j₁ ∘L Y₀.adjoint ∘L P₂ := by
      simp only [Y, adjoint_comp, ← hj₁_adj, adjoint_adjoint, hj₂_adj]
      ext w
      rfl
    have h1 := DFunLike.congr_fun hP₂_i₂ x
    have h2 := DFunLike.congr_fun hY₀_i x
    simp only [comp_apply] at h1 h2 ⊢
    rw [hadj, comp_apply, comp_apply, h1, h2]
    rfl
  have hY_norm : ‖Y‖ = ‖X‖ := by
    refine le_antisymm ?_ ?_
    · have hj₂ : ‖j₂‖ ≤ 1 := j₂.opNorm_le_bound zero_le_one fun w ↦ by simp [j₂]
      have hP₁ : ‖P₁‖ ≤ 1 := P₁.opNorm_le_bound zero_le_one fun z ↦ by
        rw [one_mul]; exact M₁.norm_starProjection_apply_le z
      calc ‖j₂ ∘L Y₀ ∘L P₁‖
          ≤ ‖j₂‖ * (‖Y₀‖ * ‖P₁‖) :=
            (opNorm_comp_le _ _).trans
              (mul_le_mul_of_nonneg_left (opNorm_comp_le _ _) (norm_nonneg _))
        _ ≤ 1 * (‖X‖ * 1) := by rw [hY₀_norm]; gcongr
        _ = ‖X‖ := by ring
    · have hX_eq : X.adjoint = i₁.adjoint ∘L Y.adjoint ∘L i₂ := by
        rw [hY_i, ← comp_assoc, hV₁.embed_adjoint_comp_embed]
        ext x
        simp
      rw [← adjoint.norm_map X, hX_eq]
      have hi₁_adj : ‖i₁.adjoint‖ ≤ 1 := by
        rw [adjoint.norm_map]
        exact i₁.opNorm_le_bound zero_le_one fun x ↦ by
          rw [one_mul]
          exact le_of_eq (hV₁.2.1.norm_map_of_map_zero (map_zero i₁) x)
      have hi₂ : ‖i₂‖ ≤ 1 := i₂.opNorm_le_bound zero_le_one fun x ↦ by
        rw [one_mul]
        exact le_of_eq (hV₂.2.1.norm_map_of_map_zero (map_zero i₂) x)
      have hY_adj_le : ‖Y.adjoint‖ ≤ ‖Y‖ := by rw [adjoint.norm_map]
      calc ‖i₁.adjoint ∘L Y.adjoint ∘L i₂‖
          ≤ ‖i₁.adjoint‖ * (‖Y.adjoint‖ * ‖i₂‖) :=
            (opNorm_comp_le _ _).trans
              (mul_le_mul_of_nonneg_left (opNorm_comp_le _ _) (norm_nonneg _))
        _ ≤ 1 * (‖Y‖ * 1) := by gcongr
        _ = ‖Y‖ := by ring
  exact ⟨Y, hY_V, hY_norm, hY_i⟩

/-- **Necessity of intertwining.** If `(V₁, i₁)` and `(V₂, i₂)` are isometric lifts of `T₁` and
`T₂` and `Y` satisfies `V₂ ∘L Y = Y ∘L V₁` and `Y† ∘L i₂ = i₁ ∘L X†`, then `T₂ ∘L X = X ∘L T₁`. -/
theorem commute_of_exists_commutant_lift
    {T₁ : H₁ →L[ℂ] H₁} {T₂ : H₂ →L[ℂ] H₂} {X : H₁ →L[ℂ] H₂}
    {V₁ : K₁ →L[ℂ] K₁} {i₁ : H₁ →L[ℂ] K₁} (hV₁ : IsIsometricLift T₁ V₁ i₁)
    {V₂ : K₂ →L[ℂ] K₂} {i₂ : H₂ →L[ℂ] K₂} (hV₂ : IsIsometricLift T₂ V₂ i₂)
    {Y : K₁ →L[ℂ] K₂} (hYV : V₂ ∘L Y = Y ∘L V₁) (hYi : Y.adjoint ∘L i₂ = i₁ ∘L X.adjoint) :
    T₂ ∘L X = X ∘L T₁ := by
  have hY_adj_V : Y.adjoint ∘L V₂.adjoint = V₁.adjoint ∘L Y.adjoint := by
    have h1 := congrArg ContinuousLinearMap.adjoint hYV
    simpa only [adjoint_comp] using h1
  have hadj : i₁ ∘L (T₂ ∘L X).adjoint = i₁ ∘L (X ∘L T₁).adjoint := by
    ext x
    have h1 := DFunLike.congr_fun hYi (T₂.adjoint x)
    have h2 := DFunLike.congr_fun hV₂.adjoint_comp_embed x
    have h3 := DFunLike.congr_fun hY_adj_V (i₂ x)
    have h4 := DFunLike.congr_fun hYi x
    have h5 := DFunLike.congr_fun hV₁.adjoint_comp_embed (X.adjoint x)
    simp only [adjoint_comp, comp_apply] at h1 h2 h3 h4 h5 ⊢
    rw [← h1, ← h2, h3, h4, h5]
  have hadj' : (T₂ ∘L X).adjoint = (X ∘L T₁).adjoint := by
    ext x
    have h1 := congrArg i₁.adjoint (DFunLike.congr_fun hadj x)
    have hid := DFunLike.congr_fun hV₁.embed_adjoint_comp_embed
    simpa only [comp_apply, one_apply_eq_self] using
      (hid ((T₂ ∘L X).adjoint x)).symm.trans (h1.trans (hid ((X ∘L T₁).adjoint x)))
  simpa only [adjoint_adjoint] using congrArg ContinuousLinearMap.adjoint hadj'

end CommutantLifting

/-! ### Concrete Positive and Sharpness Witnesses on `EuclideanSpace ℂ (Fin 2)` -/

section Witnesses

/-- Concrete positive witness on `EuclideanSpace ℂ (Fin 2)` for the Sz.-Nagy–Foias commutant
lifting theorem with nonzero intertwiner `X = (2 : ℂ) • 1` and strict contraction
`T = (1 / 2) • 1`. -/
theorem commutant_lifting_euclideanSpace_fin_two_witness :
    let T : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
      (1 / 2 : ℂ) • (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))
    let X : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
      (2 : ℂ) • (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))
    ∃ (K : Type) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K) (_ : CompleteSpace K)
      (V : K →L[ℂ] K) (i : EuclideanSpace ℂ (Fin 2) →L[ℂ] K) (Y : K →L[ℂ] K),
      IsMinimalIsometricLift T V i ∧
        V ∘L Y = Y ∘L V ∧ ‖Y‖ = ‖X‖ ∧ Y.adjoint ∘L i = i ∘L X.adjoint := by
  intro T X
  have hT : ‖T‖ ≤ 1 := opNorm_le_bound _ zero_le_one fun x ↦ by
    simp only [T, smul_apply, one_apply_eq_self, norm_smul, Complex.norm_div, norm_one,
      Complex.norm_ofNat, one_mul]
    linarith [norm_nonneg x]
  obtain ⟨Y, hYV, hYnorm, hYi⟩ := szNagyFoias_commutant_lifting_minimal hT hT
    (by ext x; simp [T])
    (isMinimalIsometricLift_schafferIsometricLift T hT)
    (isMinimalIsometricLift_schafferIsometricLift T hT)
  exact ⟨_, inferInstance, inferInstance, inferInstance,
    schafferIsometricLift T hT, schafferEmbed T, Y,
    isMinimalIsometricLift_schafferIsometricLift T hT, hYV, hYnorm, hYi⟩

/-- Concrete sharpness witness on `EuclideanSpace ℂ (Fin 2)` showing that when
`T₂ ∘L X ≠ X ∘L T₁`, no isometric-lift intertwiner `Y` with `V₂ ∘L Y = Y ∘L V₁` and
`Y† ∘L i₂ = i₁ ∘L X†` exists. -/
theorem not_exists_commutant_lift_of_not_commute_fin_two :
    let T₁ : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
      (1 / 2 : ℂ) • (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))
    let T₂ : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) := 0
    let X : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) := 1
    ¬ ∃ (K₁ K₂ : Type) (_ : NormedAddCommGroup K₁) (_ : InnerProductSpace ℂ K₁)
      (_ : CompleteSpace K₁) (_ : NormedAddCommGroup K₂) (_ : InnerProductSpace ℂ K₂)
      (_ : CompleteSpace K₂) (V₁ : K₁ →L[ℂ] K₁) (i₁ : EuclideanSpace ℂ (Fin 2) →L[ℂ] K₁)
      (V₂ : K₂ →L[ℂ] K₂) (i₂ : EuclideanSpace ℂ (Fin 2) →L[ℂ] K₂) (Y : K₁ →L[ℂ] K₂),
      IsIsometricLift T₁ V₁ i₁ ∧ IsIsometricLift T₂ V₂ i₂ ∧
        V₂ ∘L Y = Y ∘L V₁ ∧ Y.adjoint ∘L i₂ = i₁ ∘L X.adjoint := by
  intro T₁ T₂ X ⟨K₁, K₂, _, _, _, _, _, _, V₁, i₁, V₂, i₂, Y, hV₁, hV₂, hYV, hYi⟩
  have hcomm := commute_of_exists_commutant_lift hV₁ hV₂ hYV hYi
  have heval := DFunLike.congr_fun hcomm (EuclideanSpace.single (0 : Fin 2) (1 : ℂ))
  simp only [T₁, T₂, X, comp_apply, zero_apply, one_apply_eq_self, smul_apply] at heval
  have hcoord : (0 : ℂ) = ((1 / 2 : ℂ) • EuclideanSpace.single (0 : Fin 2) (1 : ℂ)) 0 :=
    congrArg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v 0) heval
  rw [PiLp.smul_apply, smul_eq_mul, PiLp.single_apply] at hcoord
  simp at hcoord

end Witnesses

end OperatorDilation
