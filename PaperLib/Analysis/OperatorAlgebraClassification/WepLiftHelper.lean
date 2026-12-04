/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.OperatorAlgebraClassification.FreeGroupWep
public import PaperLib.Analysis.OperatorAlgebraClassification.NuclearIntertwining.Nuclear
public import PaperLib.Analysis.OperatorAlgebraClassification.QuantumCorrelations
public import PaperLib.Analysis.OperatorAlgebraClassification.WepSubspaceExtension
public import PaperLib.Analysis.VonNeumannAlgebra.CyclicSeparating

import PaperLib.Analysis.OperatorSpace.CompletelyPositive
import PaperLib.Analysis.OperatorSpace.KadisonSchwarz
import Mathlib.Analysis.Normed.Operator.Extend
import TauCeti.Analysis.CStarAlgebra.CStarMatrix
import TauCeti.Analysis.StarAlgebra.CauchySchwarz
import TauCeti.Analysis.VonNeumannAlgebra.Adjoin

/-!
# Ultralimit–Riesz Microstate Lifting and WOT-Compactness Helpers for Lance's WEP

This module provides ultralimit–Riesz lifting from matricial microstates, WOT-ultralimit
compactness of ucp maps into a von Neumann algebra, and multiplicative-domain rigidity on
`FullFreeGroupCStar`.

## Main declarations

* `CStarAlgebra.exists_ucp_from_tracial_microstates`: direct ultralimit–Riesz lifting of any
  sequence of contractions in a Connes-embeddable cyclic tracial von Neumann algebra via Halmos
  dilation and finite-dimensional Arveson extension.
* `CStarAlgebra.exists_wot_ultralimit_ucp`: WOT-ultralimit compactness of ucp maps into a von
  Neumann algebra.
* `CStarAlgebra.ucp_eq_on_fullFreeGroupCStar_of_eq_on_gens`: multiplicative-domain rigidity on
  `FullFreeGroupCStar`.
-/

public section

noncomputable section

open scoped CStarAlgebra ComplexOrder InnerProductSpace NNReal ENNReal
open Filter Topology

namespace CStarAlgebra

/-! ### Section 3: Direct Ultralimit–Riesz Lift from Matricial Microstates -/

section MicrostateLift

private lemma matrixTracialL2NormSq_nonneg {k : ℕ} (Z : CStarMatrix (Fin k) (Fin k) ℂ) :
    0 ≤ VonNeumannAlgebra.matrixTracialL2NormSq Z := by
  have hnn : (0 : ℂ) ≤ CStarMatrix.normalizedTrace k (star Z * Z) :=
    (CStarMatrix.normalizedTrace k).map_nonneg (star_mul_self_nonneg Z)
  exact (Complex.nonneg_iff.mp hnn).1

private lemma norm_normalizedTrace_star_mul_le {k : ℕ}
    (A B : CStarMatrix (Fin k) (Fin k) ℂ) :
    ‖CStarMatrix.normalizedTrace k (star A * B)‖ ≤
      Real.sqrt (VonNeumannAlgebra.matrixTracialL2NormSq A) *
        Real.sqrt (VonNeumannAlgebra.matrixTracialL2NormSq B) := by
  have hpos : ∀ X : CStarMatrix (Fin k) (Fin k) ℂ,
      (0 : ℂ) ≤ (CStarMatrix.normalizedTrace k).toLinearMap (star X * X) :=
    fun X ↦ (CStarMatrix.normalizedTrace k).map_nonneg (star_mul_self_nonneg X)
  have hcs := LinearMap.norm_map_star_mul_sq_le (CStarMatrix.normalizedTrace k).toLinearMap hpos A B
  have hnorm_eq (X : CStarMatrix (Fin k) (Fin k) ℂ) :
      ‖CStarMatrix.normalizedTrace k (star X * X)‖ =
        VonNeumannAlgebra.matrixTracialL2NormSq X := by
    have hnn := hpos X
    exact (Complex.re_eq_norm.mpr hnn).symm
  change ‖CStarMatrix.normalizedTrace k (star A * B)‖ ^ 2 ≤
    ‖CStarMatrix.normalizedTrace k (star A * A)‖ *
      ‖CStarMatrix.normalizedTrace k (star B * B)‖ at hcs
  rw [hnorm_eq A, hnorm_eq B] at hcs
  have hA := matrixTracialL2NormSq_nonneg A
  have hB := matrixTracialL2NormSq_nonneg B
  have hsq : (Real.sqrt (VonNeumannAlgebra.matrixTracialL2NormSq A) *
      Real.sqrt (VonNeumannAlgebra.matrixTracialL2NormSq B)) ^ 2 =
      VonNeumannAlgebra.matrixTracialL2NormSq A * VonNeumannAlgebra.matrixTracialL2NormSq B := by
    rw [mul_pow, Real.sq_sqrt hA, Real.sq_sqrt hB]
  have hrhs_nn : 0 ≤ Real.sqrt (VonNeumannAlgebra.matrixTracialL2NormSq A) *
      Real.sqrt (VonNeumannAlgebra.matrixTracialL2NormSq B) :=
    mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  nlinarith [norm_nonneg (CStarMatrix.normalizedTrace k (star A * B)), hrhs_nn, hcs, hsq]

private lemma matrixTracialL2NormSq_neg {k : ℕ} (X : CStarMatrix (Fin k) (Fin k) ℂ) :
    VonNeumannAlgebra.matrixTracialL2NormSq (-X) = VonNeumannAlgebra.matrixTracialL2NormSq X := by
  simp [VonNeumannAlgebra.matrixTracialL2NormSq_apply]

private lemma matrixTracialL2NormSq_sub_comm {k : ℕ} (X Y : CStarMatrix (Fin k) (Fin k) ℂ) :
    VonNeumannAlgebra.matrixTracialL2NormSq (X - Y) =
      VonNeumannAlgebra.matrixTracialL2NormSq (Y - X) := by
  rw [← neg_sub Y X, matrixTracialL2NormSq_neg]

private lemma matrixTracialL2_mul_left_le {k : ℕ}
    (B A : CStarMatrix (Fin k) (Fin k) ℂ) :
    Real.sqrt (VonNeumannAlgebra.matrixTracialL2NormSq (B * A)) ≤
      ‖B‖ * Real.sqrt (VonNeumannAlgebra.matrixTracialL2NormSq A) := by
  have hB_le : star B * B ≤ ((‖B‖ ^ 2 : ℝ) : ℂ) • (1 : CStarMatrix (Fin k) (Fin k) ℂ) := by
    have h1 := (star_mul_self_nonneg B).isSelfAdjoint.le_algebraMap_norm_self
    rw [CStarRing.norm_star_mul_self, ← sq, Algebra.algebraMap_eq_smul_one] at h1
    simpa only [Complex.coe_smul] using h1
  have hdiff : 0 ≤ star A * ((((‖B‖ ^ 2 : ℝ) : ℂ) • (1 : CStarMatrix (Fin k) (Fin k) ℂ)) -
      star B * B) * A := by
    have hsub : 0 ≤ (((‖B‖ ^ 2 : ℝ) : ℂ) • (1 : CStarMatrix (Fin k) (Fin k) ℂ)) - star B * B :=
      sub_nonneg.mpr hB_le
    obtain ⟨R, hR⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hsub
    rw [hR]
    have hfac : star A * (star R * R) * A = star (R * A) * (R * A) := by
      simp [star_mul, mul_assoc]
    rw [hfac]
    exact star_mul_self_nonneg (R * A)
  have htr_nn : (0 : ℂ) ≤ CStarMatrix.normalizedTrace k
      (star A * ((((‖B‖ ^ 2 : ℝ) : ℂ) • 1) - star B * B) * A) :=
    (CStarMatrix.normalizedTrace k).map_nonneg hdiff
  have hexp : star A * ((((‖B‖ ^ 2 : ℝ) : ℂ) • (1 : CStarMatrix (Fin k) (Fin k) ℂ)) -
      star B * B) * A =
      (((‖B‖ ^ 2 : ℝ) : ℂ) • (star A * A)) - star (B * A) * (B * A) := by
    simp only [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, mul_one, star_mul, mul_assoc]
  rw [hexp, map_sub, map_smul] at htr_nn
  have hre := (Complex.nonneg_iff.mp htr_nn).1
  simp only [Complex.sub_re, smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, sub_nonneg] at hre
  have hsq : (Real.sqrt (VonNeumannAlgebra.matrixTracialL2NormSq (B * A))) ^ 2 ≤
      (‖B‖ * Real.sqrt (VonNeumannAlgebra.matrixTracialL2NormSq A)) ^ 2 := by
    rw [Real.sq_sqrt (matrixTracialL2NormSq_nonneg (B * A)), mul_pow,
      Real.sq_sqrt (matrixTracialL2NormSq_nonneg A)]
    exact hre
  have hrhs_nn : 0 ≤ ‖B‖ * Real.sqrt (VonNeumannAlgebra.matrixTracialL2NormSq A) :=
    mul_nonneg (norm_nonneg B) (Real.sqrt_nonneg _)
  nlinarith [Real.sqrt_nonneg (VonNeumannAlgebra.matrixTracialL2NormSq (B * A)), hrhs_nn]

private lemma matrixTracialL2_le_norm {k : ℕ} (hk : 1 ≤ k)
    (A : CStarMatrix (Fin k) (Fin k) ℂ) :
    Real.sqrt (VonNeumannAlgebra.matrixTracialL2NormSq A) ≤ ‖A‖ := by
  have _ : NeZero k := ⟨by omega⟩
  have h1 := matrixTracialL2_mul_left_le A 1
  rw [mul_one] at h1
  have htr1 : VonNeumannAlgebra.matrixTracialL2NormSq (1 : CStarMatrix (Fin k) (Fin k) ℂ) = 1 := by
    rw [VonNeumannAlgebra.matrixTracialL2NormSq_apply, star_one, mul_one,
      (CStarMatrix.isTracialState_and_isFaithful_normalizedTrace k).1.map_one, Complex.one_re]
  simpa [htr1] using h1

private lemma norm_normalizedTrace_triple_le {k : ℕ}
    (A B C : CStarMatrix (Fin k) (Fin k) ℂ) :
    ‖CStarMatrix.normalizedTrace k (star A * B * C)‖ ≤
      ‖B‖ * Real.sqrt (VonNeumannAlgebra.matrixTracialL2NormSq A) *
        Real.sqrt (VonNeumannAlgebra.matrixTracialL2NormSq C) := by
  rw [mul_assoc]
  calc ‖CStarMatrix.normalizedTrace k (star A * (B * C))‖
      ≤ Real.sqrt (VonNeumannAlgebra.matrixTracialL2NormSq A) *
          Real.sqrt (VonNeumannAlgebra.matrixTracialL2NormSq (B * C)) :=
        norm_normalizedTrace_star_mul_le A (B * C)
    _ ≤ Real.sqrt (VonNeumannAlgebra.matrixTracialL2NormSq A) *
          (‖B‖ * Real.sqrt (VonNeumannAlgebra.matrixTracialL2NormSq C)) :=
        mul_le_mul_of_nonneg_left (matrixTracialL2_mul_left_le B C) (Real.sqrt_nonneg _)
    _ = ‖B‖ * Real.sqrt (VonNeumannAlgebra.matrixTracialL2NormSq A) *
          Real.sqrt (VonNeumannAlgebra.matrixTracialL2NormSq C) := by ring

private lemma norm_normalizedTrace_le_l2 {k : ℕ} (hk : 1 ≤ k)
    (A : CStarMatrix (Fin k) (Fin k) ℂ) :
    ‖CStarMatrix.normalizedTrace k A‖ ≤
      Real.sqrt (VonNeumannAlgebra.matrixTracialL2NormSq A) := by
  have _ : NeZero k := ⟨by omega⟩
  have h1 := norm_normalizedTrace_star_mul_le (1 : CStarMatrix (Fin k) (Fin k) ℂ) A
  have htr1 : VonNeumannAlgebra.matrixTracialL2NormSq (1 : CStarMatrix (Fin k) (Fin k) ℂ) = 1 := by
    rw [VonNeumannAlgebra.matrixTracialL2NormSq_apply, star_one, mul_one,
      (CStarMatrix.isTracialState_and_isFaithful_normalizedTrace k).1.map_one, Complex.one_re]
  simpa [star_one, one_mul, htr1] using h1

private lemma norm_normalizedTrace_mul_right_le {k : ℕ} (hk : 1 ≤ k)
    (A B : CStarMatrix (Fin k) (Fin k) ℂ) :
    Real.sqrt (VonNeumannAlgebra.matrixTracialL2NormSq (A * B)) ≤
      ‖B‖ * Real.sqrt (VonNeumannAlgebra.matrixTracialL2NormSq A) := by
  have _ : NeZero k := ⟨by omega⟩
  have htr := (CStarMatrix.isTracialState_and_isFaithful_normalizedTrace k).1
  have hsq_eq : VonNeumannAlgebra.matrixTracialL2NormSq (A * B) =
      VonNeumannAlgebra.matrixTracialL2NormSq (star B * star A) := by
    simp only [VonNeumannAlgebra.matrixTracialL2NormSq_apply, star_mul, star_star]
    apply congrArg Complex.re
    calc CStarMatrix.normalizedTrace k (star B * star A * (A * B))
        = CStarMatrix.normalizedTrace k (star B * (star A * A * B)) := by
            simp only [mul_assoc]
      _ = CStarMatrix.normalizedTrace k ((star A * A * B) * star B) :=
            htr.map_mul_comm (star B) (star A * A * B)
      _ = CStarMatrix.normalizedTrace k (star A * (A * B * star B)) := by
            simp only [mul_assoc]
      _ = CStarMatrix.normalizedTrace k ((A * B * star B) * star A) :=
            htr.map_mul_comm (star A) (A * B * star B)
      _ = CStarMatrix.normalizedTrace k (A * B * (star B * star A)) := by
            simp only [mul_assoc]
  have hstar_eq : VonNeumannAlgebra.matrixTracialL2NormSq (star A) =
      VonNeumannAlgebra.matrixTracialL2NormSq A := by
    simp only [VonNeumannAlgebra.matrixTracialL2NormSq_apply, star_star]
    exact congrArg Complex.re (htr.map_mul_comm A (star A))
  rw [hsq_eq, ← hstar_eq]
  simpa [norm_star] using matrixTracialL2_mul_left_le (star B) (star A)

private lemma ultrafilter_exists_limit_complex {ι : Type*} (𝒰 : Ultrafilter ι) (f : ι → ℂ)
    {R : ℝ} (hbd : ∀ᶠ i in (𝒰 : Filter ι), ‖f i‖ ≤ R) :
    Tendsto f (𝒰 : Filter ι) (nhds (limUnder (𝒰 : Filter ι) f)) := by
  have hmem : f ⁻¹' Metric.closedBall (0 : ℂ) R ∈ (𝒰 : Filter ι) := by
    filter_upwards [hbd] with i hi
    simpa [Metric.mem_closedBall, dist_zero_right] using hi
  have hcomp : IsCompact (Metric.closedBall (0 : ℂ) R) := isCompact_closedBall (0 : ℂ) R
  obtain ⟨z, _, hz⟩ := hcomp.ultrafilter_le_nhds (𝒰.map f) (Filter.le_principal_iff.mpr hmem)
  have ht : Tendsto f (𝒰 : Filter ι) (nhds z) := hz
  rwa [ht.limUnder_eq]

private lemma isClosed_complex_nonneg : IsClosed {z : ℂ | (0 : ℂ) ≤ z} := by
  have hset : {z : ℂ | (0 : ℂ) ≤ z} = {z : ℂ | 0 ≤ z.re} ∩ {z : ℂ | z.im = 0} := by
    ext z; simp [Complex.nonneg_iff, eq_comm]
  rw [hset]
  exact (isClosed_le continuous_const Complex.continuous_re).inter
    (isClosed_eq Complex.continuous_im continuous_const)

private lemma tendsto_finset_sum_complex {ι α : Type*} {l : Filter ι} {s : Finset α}
    {f : α → ι → ℂ} {a : α → ℂ} (hf : ∀ x ∈ s, Tendsto (f x) l (nhds (a x))) :
    Tendsto (fun i ↦ ∑ x ∈ s, f x i) l (nhds (∑ x ∈ s, a x)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | insert x s hx ih =>
    have hfx : Tendsto (f x) l (nhds (a x)) := hf x (Finset.mem_insert_self x s)
    have hfs : Tendsto (fun i ↦ ∑ y ∈ s, f y i) l (nhds (∑ y ∈ s, a y)) :=
      ih fun y hy ↦ hf y (Finset.mem_insert_of_mem hy)
    have hadd := hfx.add hfs
    simpa only [Finset.sum_insert hx] using hadd

private lemma coe_finset_sum_vna {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (N : VonNeumannAlgebra H) {α : Type*} (s : Finset α) (g : α → N) :
    (∑ x ∈ s, g x : N).1 = ∑ x ∈ s, (g x).1 :=
  map_sum N.toStarSubalgebra.subtype g s

private structure MicroIdx (α : Type*) where
  fst : Finset α
  snd : {ε : ℝ // 0 < ε}

private instance (α : Type*) : Preorder (MicroIdx α) where
  le i₁ i₂ := i₁.1 ⊆ i₂.1 ∧ i₂.2.1 ≤ i₁.2.1
  le_refl _ := ⟨Finset.Subset.rfl, le_rfl⟩
  le_trans _ _ _ h₁ h₂ := ⟨h₁.1.trans h₂.1, h₂.2.trans h₁.2⟩

private instance (α : Type*) : Nonempty (MicroIdx α) :=
  ⟨⟨∅, ⟨1, zero_lt_one⟩⟩⟩

private instance (α : Type*) : IsDirected (MicroIdx α) (· ≤ ·) := by
  classical
  exact ⟨fun i₁ i₂ ↦ ⟨⟨i₁.1 ∪ i₂.1, ⟨min i₁.2.1 i₂.2.1, lt_min i₁.2.2 i₂.2.2⟩⟩,
    ⟨Finset.subset_union_left, min_le_left _ _⟩,
    ⟨Finset.subset_union_right, min_le_right _ _⟩⟩⟩

/-- Local spectral partial order on `FullFreeGroupCStar`. -/
local instance : PartialOrder FullFreeGroupCStar :=
  CStarAlgebra.spectralOrder FullFreeGroupCStar

/-- Local spectral `StarOrderedRing` structure on `FullFreeGroupCStar`. -/
local instance : StarOrderedRing FullFreeGroupCStar :=
  CStarAlgebra.spectralOrderedRing FullFreeGroupCStar

private lemma microstate_tr_prod_tendsto
    {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (N : VonNeumannAlgebra K) (Ω : K) (τ : N →ₚ[ℂ] ℂ)
    (hτ_vec : ∀ a : N, τ a = ⟪Ω, a.1 Ω⟫_ℂ)
    (k : MicroIdx N → ℕ) (φ : (i : MicroIdx N) → N →ₗ[ℂ] CStarMatrix (Fin (k i)) (Fin (k i)) ℂ)
    (hk : ∀ i, 1 ≤ k i)
    (hφnorm : ∀ i, ∀ a ∈ i.1, ‖φ i a‖ ≤ ‖a‖ + i.2.1)
    (hφmul : ∀ i, ∀ a ∈ i.1, ∀ b ∈ i.1,
      Real.sqrt (VonNeumannAlgebra.matrixTracialL2NormSq (φ i (a * b) - φ i a * φ i b)) < i.2.1)
    (hφstar : ∀ i, ∀ a ∈ i.1,
      Real.sqrt (VonNeumannAlgebra.matrixTracialL2NormSq (φ i (star a) - star (φ i a))) < i.2.1)
    (hφtr : ∀ i, ∀ a ∈ i.1, ‖CStarMatrix.normalizedTrace (k i) (φ i a) - τ a‖ < i.2.1)
    (a b : N) :
    Tendsto (fun i : MicroIdx N ↦ CStarMatrix.normalizedTrace (k i) (star (φ i a) * φ i b))
      atTop (nhds ⟪a.1 Ω, b.1 Ω⟫_ℂ) := by
  classical
  have hmicro_ev (F₀ : Finset N) {ε : ℝ} (hε : 0 < ε) :
      ∀ᶠ i : MicroIdx N in atTop, F₀ ⊆ i.1 ∧ i.2.1 ≤ ε :=
    Filter.eventually_atTop.mpr ⟨⟨F₀, ⟨ε, hε⟩⟩, fun _ hi ↦ hi⟩
  rw [Metric.tendsto_nhds]
  intro ε hε
  let M : ℝ := max 1 (‖a‖ + 1) + max 1 (‖b‖ + 1)
  have hM_pos : 0 < M := by positivity
  let δ : ℝ := min 1 (ε / (3 * (M + 1)))
  have hδ : 0 < δ := lt_min zero_lt_one (by positivity)
  filter_upwards [hmicro_ev {a, star a, b, star a * b} hδ] with i hi
  have haF : a ∈ i.1 := hi.1 (by simp)
  have hsaF : star a ∈ i.1 := hi.1 (by simp)
  have hbF : b ∈ i.1 := hi.1 (by simp)
  have hsabF : star a * b ∈ i.1 := hi.1 (by simp)
  have hiδ : i.2.1 ≤ δ := hi.2
  have hδ1 : i.2.1 ≤ 1 := hiδ.trans (min_le_left _ _)
  have hnb : ‖φ i b‖ ≤ ‖b‖ + 1 := (hφnorm i b hbF).trans (by linarith)
  have htarget : τ (star a * b) = ⟪a.1 Ω, b.1 Ω⟫_ℂ := by
    rw [hτ_vec]
    change ⟪Ω, (star a.1) (b.1 Ω)⟫_ℂ = ⟪a.1 Ω, b.1 Ω⟫_ℂ
    rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
  rw [dist_eq_norm, ← htarget]
  have hsplit : CStarMatrix.normalizedTrace (k i) (star (φ i a) * φ i b) - τ (star a * b) =
      CStarMatrix.normalizedTrace (k i) ((star (φ i a) - φ i (star a)) * φ i b) +
      CStarMatrix.normalizedTrace (k i) (φ i (star a) * φ i b - φ i (star a * b)) +
      (CStarMatrix.normalizedTrace (k i) (φ i (star a * b)) - τ (star a * b)) := by
    rw [← map_add, ← add_sub_assoc, ← map_add]
    congr 2; noncomm_ring
  rw [hsplit]
  have ht1 : ‖CStarMatrix.normalizedTrace (k i) ((star (φ i a) - φ i (star a)) * φ i b)‖ ≤
      ‖φ i b‖ * i.2.1 := by
    have h1 := norm_normalizedTrace_le_l2 (hk i) ((star (φ i a) - φ i (star a)) * φ i b)
    have h2 := norm_normalizedTrace_mul_right_le (hk i) (star (φ i a) - φ i (star a)) (φ i b)
    have h3 := hφstar i a haF
    rw [matrixTracialL2NormSq_sub_comm] at h3
    exact h1.trans (h2.trans (mul_le_mul_of_nonneg_left h3.le (norm_nonneg _)))
  have ht2 : ‖CStarMatrix.normalizedTrace (k i) (φ i (star a) * φ i b - φ i (star a * b))‖ ≤
      i.2.1 := by
    have h1 := norm_normalizedTrace_le_l2 (hk i) (φ i (star a) * φ i b - φ i (star a * b))
    rw [matrixTracialL2NormSq_sub_comm] at h1
    exact h1.trans (hφmul i (star a) hsaF b hbF).le
  have ht3 : ‖CStarMatrix.normalizedTrace (k i) (φ i (star a * b)) - τ (star a * b)‖ < i.2.1 :=
    hφtr i (star a * b) hsabF
  have hnb_M : ‖φ i b‖ ≤ M := by
    have h1 : ‖b‖ + 1 ≤ max 1 (‖b‖ + 1) := le_max_right _ _
    have h2 : (0 : ℝ) ≤ max 1 (‖a‖ + 1) := by positivity
    linarith
  have hδ_ε : i.2.1 * (M + 2) ≤ ε * ((M + 2) / (3 * (M + 1))) := by
    have hle : i.2.1 ≤ ε / (3 * (M + 1)) := hiδ.trans (min_le_right _ _)
    have := mul_le_mul_of_nonneg_right hle (by positivity : (0 : ℝ) ≤ M + 2)
    linarith [show ε / (3 * (M + 1)) * (M + 2) = ε * ((M + 2) / (3 * (M + 1))) by ring]
  have hfrac : (M + 2) / (3 * (M + 1)) < 1 := by
    rw [div_lt_one (by positivity)]
    linarith
  calc ‖CStarMatrix.normalizedTrace (k i) ((star (φ i a) - φ i (star a)) * φ i b) +
          CStarMatrix.normalizedTrace (k i) (φ i (star a) * φ i b - φ i (star a * b)) +
          (CStarMatrix.normalizedTrace (k i) (φ i (star a * b)) - τ (star a * b))‖
      ≤ ‖CStarMatrix.normalizedTrace (k i) ((star (φ i a) - φ i (star a)) * φ i b)‖ +
        ‖CStarMatrix.normalizedTrace (k i) (φ i (star a) * φ i b - φ i (star a * b))‖ +
        ‖CStarMatrix.normalizedTrace (k i) (φ i (star a * b)) - τ (star a * b)‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ < ‖φ i b‖ * i.2.1 + i.2.1 + i.2.1 := by linarith
    _ ≤ M * i.2.1 + i.2.1 + i.2.1 := by nlinarith [i.2.2]
    _ = i.2.1 * (M + 2) := by ring
    _ ≤ ε * ((M + 2) / (3 * (M + 1))) := hδ_ε
    _ < ε * 1 := mul_lt_mul_of_pos_left hfrac hε
    _ = ε := mul_one ε

private lemma microstate_commute_rightMul_tendsto
    {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (N : VonNeumannAlgebra K)
    (k : MicroIdx N → ℕ) (φ : (i : MicroIdx N) → N →ₗ[ℂ] CStarMatrix (Fin (k i)) (Fin (k i)) ℂ)
    (hk : ∀ i, 1 ≤ k i)
    (hφnorm : ∀ i, ∀ a ∈ i.1, ‖φ i a‖ ≤ ‖a‖ + i.2.1)
    (hφmul : ∀ i, ∀ a ∈ i.1, ∀ b ∈ i.1,
      Real.sqrt (VonNeumannAlgebra.matrixTracialL2NormSq (φ i (a * b) - φ i a * φ i b)) < i.2.1)
    (hφstar : ∀ i, ∀ a ∈ i.1,
      Real.sqrt (VonNeumannAlgebra.matrixTracialL2NormSq (φ i (star a) - star (φ i a))) < i.2.1)
    (A : (i : MicroIdx N) → CStarMatrix (Fin (k i)) (Fin (k i)) ℂ)
    {C : ℝ} (hC_nn : 0 ≤ C) (hA_norm : ∀ i, ‖A i‖ ≤ C) (a b c : N) :
    Tendsto (fun i : MicroIdx N ↦
      CStarMatrix.normalizedTrace (k i) (star (φ i a) * A i * φ i (b * c)) -
      CStarMatrix.normalizedTrace (k i) (star (φ i (a * star c)) * A i * φ i b))
      atTop (nhds 0) := by
  classical
  have hmicro_ev (F₀ : Finset N) {ε : ℝ} (hε : 0 < ε) :
      ∀ᶠ i : MicroIdx N in atTop, F₀ ⊆ i.1 ∧ i.2.1 ≤ ε :=
    Filter.eventually_atTop.mpr ⟨⟨F₀, ⟨ε, hε⟩⟩, fun _ hi ↦ hi⟩
  rw [Metric.tendsto_nhds]
  intro ε hε
  let M : ℝ := max 1 (C + 1) * (max 1 (‖a‖ + 1) + max 1 (‖b‖ + 1) + max 1 (‖c‖ + 1) + 1)
  let δ : ℝ := min 1 (ε / (4 * (M * (‖a‖ + ‖b‖ + ‖c‖ + 2) + 1)))
  have hδ : 0 < δ := lt_min zero_lt_one (by positivity)
  filter_upwards [hmicro_ev {a, b, c, star c, b * c, a * star c} hδ] with i hi
  have haF : a ∈ i.1 := hi.1 (by simp)
  have hbF : b ∈ i.1 := hi.1 (by simp)
  have hcF : c ∈ i.1 := hi.1 (by simp)
  have hscF : star c ∈ i.1 := hi.1 (by simp)
  have hδ1 : i.2.1 ≤ 1 := hi.2.trans (min_le_left _ _)
  have hna : ‖φ i a‖ ≤ ‖a‖ + 1 := (hφnorm i a haF).trans (by linarith)
  have hnb : ‖φ i b‖ ≤ ‖b‖ + 1 := (hφnorm i b hbF).trans (by linarith)
  have _ : NeZero (k i) := ⟨by have := hk i; omega⟩
  have htr_i := (CStarMatrix.isTracialState_and_isFaithful_normalizedTrace (k i)).1
  have hcyc_tr : CStarMatrix.normalizedTrace (k i) (star (φ i a) * A i * (φ i b * φ i c)) =
      CStarMatrix.normalizedTrace (k i) (star (φ i a * star (φ i c)) * A i * φ i b) := by
    have h1 := htr_i.map_mul_comm (star (φ i a) * A i * φ i b) (φ i c)
    simpa [star_mul, star_star, mul_assoc] using h1
  have hsplit : CStarMatrix.normalizedTrace (k i) (star (φ i a) * A i * φ i (b * c)) -
      CStarMatrix.normalizedTrace (k i) (star (φ i (a * star c)) * A i * φ i b) =
      CStarMatrix.normalizedTrace (k i) (star (φ i a) * A i * (φ i (b * c) - φ i b * φ i c)) +
      CStarMatrix.normalizedTrace (k i)
        (star (φ i a * (star (φ i c) - φ i (star c))) * A i * φ i b) +
      CStarMatrix.normalizedTrace (k i)
        (star (φ i a * φ i (star c) - φ i (a * star c)) * A i * φ i b) := by
    have h1 : CStarMatrix.normalizedTrace (k i) (star (φ i a) * A i * φ i (b * c)) -
        CStarMatrix.normalizedTrace (k i) (star (φ i a) * A i * (φ i b * φ i c)) =
        CStarMatrix.normalizedTrace (k i) (star (φ i a) * A i * (φ i (b * c) - φ i b * φ i c)) := by
      rw [← map_sub]; congr 1; noncomm_ring
    have h2 : CStarMatrix.normalizedTrace (k i) (star (φ i a * star (φ i c)) * A i * φ i b) -
        CStarMatrix.normalizedTrace (k i) (star (φ i (a * star c)) * A i * φ i b) =
        CStarMatrix.normalizedTrace (k i)
          (star (φ i a * (star (φ i c) - φ i (star c))) * A i * φ i b) +
        CStarMatrix.normalizedTrace (k i)
          (star (φ i a * φ i (star c) - φ i (a * star c)) * A i * φ i b) := by
      rw [← map_sub, ← map_add]; congr 1
      simp only [star_sub, star_mul, star_star]; noncomm_ring
    calc CStarMatrix.normalizedTrace (k i) (star (φ i a) * A i * φ i (b * c)) -
            CStarMatrix.normalizedTrace (k i) (star (φ i (a * star c)) * A i * φ i b)
        = (CStarMatrix.normalizedTrace (k i) (star (φ i a) * A i * φ i (b * c)) -
            CStarMatrix.normalizedTrace (k i) (star (φ i a) * A i * (φ i b * φ i c))) +
          (CStarMatrix.normalizedTrace (k i) (star (φ i a * star (φ i c)) * A i * φ i b) -
            CStarMatrix.normalizedTrace (k i) (star (φ i (a * star c)) * A i * φ i b)) := by
            rw [hcyc_tr]; ring
      _ = _ := by rw [h1, h2]; ring
  rw [dist_zero_right, hsplit]
  have hA_l2 : Real.sqrt (VonNeumannAlgebra.matrixTracialL2NormSq (φ i a)) ≤ ‖a‖ + 1 :=
    (matrixTracialL2_le_norm (hk i) (φ i a)).trans hna
  have hB_l2 : Real.sqrt (VonNeumannAlgebra.matrixTracialL2NormSq (φ i b)) ≤ ‖b‖ + 1 :=
    (matrixTracialL2_le_norm (hk i) (φ i b)).trans hnb
  have ht1 : ‖CStarMatrix.normalizedTrace (k i)
      (star (φ i a) * A i * (φ i (b * c) - φ i b * φ i c))‖ ≤ C * (‖a‖ + 1) * i.2.1 := by
    calc ‖CStarMatrix.normalizedTrace (k i)
          (star (φ i a) * A i * (φ i (b * c) - φ i b * φ i c))‖
        ≤ ‖A i‖ * Real.sqrt (VonNeumannAlgebra.matrixTracialL2NormSq (φ i a)) *
          Real.sqrt (VonNeumannAlgebra.matrixTracialL2NormSq (φ i (b * c) - φ i b * φ i c)) :=
          norm_normalizedTrace_triple_le _ _ _
      _ ≤ C * (‖a‖ + 1) * i.2.1 := by
          have h12 : ‖A i‖ * Real.sqrt (VonNeumannAlgebra.matrixTracialL2NormSq (φ i a)) ≤
              C * (‖a‖ + 1) := mul_le_mul (hA_norm i) hA_l2 (Real.sqrt_nonneg _) hC_nn
          exact mul_le_mul h12 (hφmul i b hbF c hcF).le (Real.sqrt_nonneg _)
            (mul_nonneg hC_nn (by positivity))
  have ht2 : ‖CStarMatrix.normalizedTrace (k i)
      (star (φ i a * (star (φ i c) - φ i (star c))) * A i * φ i b)‖ ≤
      C * ((‖a‖ + 1) * i.2.1) * (‖b‖ + 1) := by
    have hl2_prod : Real.sqrt (VonNeumannAlgebra.matrixTracialL2NormSq
        (φ i a * (star (φ i c) - φ i (star c)))) ≤ (‖a‖ + 1) * i.2.1 := by
      calc Real.sqrt (VonNeumannAlgebra.matrixTracialL2NormSq
            (φ i a * (star (φ i c) - φ i (star c))))
          ≤ ‖φ i a‖ * Real.sqrt (VonNeumannAlgebra.matrixTracialL2NormSq
              (star (φ i c) - φ i (star c))) := matrixTracialL2_mul_left_le _ _
        _ ≤ (‖a‖ + 1) * i.2.1 := by
            rw [matrixTracialL2NormSq_sub_comm]
            exact mul_le_mul hna (hφstar i c hcF).le (Real.sqrt_nonneg _) (by positivity)
    calc ‖CStarMatrix.normalizedTrace (k i)
          (star (φ i a * (star (φ i c) - φ i (star c))) * A i * φ i b)‖
        ≤ ‖A i‖ * Real.sqrt (VonNeumannAlgebra.matrixTracialL2NormSq
            (φ i a * (star (φ i c) - φ i (star c)))) *
          Real.sqrt (VonNeumannAlgebra.matrixTracialL2NormSq (φ i b)) :=
          norm_normalizedTrace_triple_le _ _ _
      _ ≤ C * ((‖a‖ + 1) * i.2.1) * (‖b‖ + 1) := by
          have h12 : ‖A i‖ * Real.sqrt (VonNeumannAlgebra.matrixTracialL2NormSq
              (φ i a * (star (φ i c) - φ i (star c)))) ≤ C * ((‖a‖ + 1) * i.2.1) :=
            mul_le_mul (hA_norm i) hl2_prod (Real.sqrt_nonneg _) hC_nn
          exact mul_le_mul h12 hB_l2 (Real.sqrt_nonneg _)
            (mul_nonneg hC_nn (mul_nonneg (by positivity) i.2.2.le))
  have ht3 : ‖CStarMatrix.normalizedTrace (k i)
      (star (φ i a * φ i (star c) - φ i (a * star c)) * A i * φ i b)‖ ≤
      C * i.2.1 * (‖b‖ + 1) := by
    calc ‖CStarMatrix.normalizedTrace (k i)
          (star (φ i a * φ i (star c) - φ i (a * star c)) * A i * φ i b)‖
        ≤ ‖A i‖ * Real.sqrt (VonNeumannAlgebra.matrixTracialL2NormSq
            (φ i a * φ i (star c) - φ i (a * star c))) *
          Real.sqrt (VonNeumannAlgebra.matrixTracialL2NormSq (φ i b)) :=
          norm_normalizedTrace_triple_le _ _ _
      _ ≤ C * i.2.1 * (‖b‖ + 1) := by
          rw [matrixTracialL2NormSq_sub_comm]
          have h12 : ‖A i‖ * Real.sqrt (VonNeumannAlgebra.matrixTracialL2NormSq
              (φ i (a * star c) - φ i a * φ i (star c))) ≤ C * i.2.1 :=
            mul_le_mul (hA_norm i) (hφmul i a haF (star c) hscF).le (Real.sqrt_nonneg _) hC_nn
          exact mul_le_mul h12 hB_l2 (Real.sqrt_nonneg _) (mul_nonneg hC_nn i.2.2.le)
  have hM_ge : C * (‖a‖ + 1) + C * (‖a‖ + 1) * (‖b‖ + 1) + C * (‖b‖ + 1) ≤
      3 * (M * (‖a‖ + ‖b‖ + ‖c‖ + 2) + 1) := by
    have hTM : C + 1 ≤ max 1 (C + 1) := le_max_right _ _
    have haM : ‖a‖ + 1 ≤ max 1 (‖a‖ + 1) := le_max_right _ _
    have hbM : ‖b‖ + 1 ≤ max 1 (‖b‖ + 1) := le_max_right _ _
    have hcM : (0 : ℝ) ≤ max 1 (‖c‖ + 1) := by positivity
    have hM1 : C * (‖a‖ + 1) ≤ M := by
      have : C ≤ max 1 (C + 1) := by linarith
      have : ‖a‖ + 1 ≤ max 1 (‖a‖ + 1) + max 1 (‖b‖ + 1) + max 1 (‖c‖ + 1) + 1 := by
        have : (0 : ℝ) ≤ max 1 (‖b‖ + 1) := by positivity
        linarith
      exact mul_le_mul ‹_› ‹_› (by positivity) (by positivity)
    have hM2 : C * (‖b‖ + 1) ≤ M := by
      have : C ≤ max 1 (C + 1) := by linarith
      have : ‖b‖ + 1 ≤ max 1 (‖a‖ + 1) + max 1 (‖b‖ + 1) + max 1 (‖c‖ + 1) + 1 := by
        have : (0 : ℝ) ≤ max 1 (‖a‖ + 1) := by positivity
        linarith
      exact mul_le_mul ‹_› ‹_› (by positivity) (by positivity)
    have hM_nonneg : 0 ≤ M := by positivity
    nlinarith [norm_nonneg a, norm_nonneg b, norm_nonneg c, hC_nn]
  have hbound : ‖CStarMatrix.normalizedTrace (k i)
      (star (φ i a) * A i * (φ i (b * c) - φ i b * φ i c))‖ +
      ‖CStarMatrix.normalizedTrace (k i)
        (star (φ i a * (star (φ i c) - φ i (star c))) * A i * φ i b)‖ +
      ‖CStarMatrix.normalizedTrace (k i)
        (star (φ i a * φ i (star c) - φ i (a * star c)) * A i * φ i b)‖ ≤
      (3 * (M * (‖a‖ + ‖b‖ + ‖c‖ + 2) + 1)) * i.2.1 := by
    have : C * (‖a‖ + 1) * i.2.1 + C * ((‖a‖ + 1) * i.2.1) * (‖b‖ + 1) + C * i.2.1 * (‖b‖ + 1) =
        (C * (‖a‖ + 1) + C * (‖a‖ + 1) * (‖b‖ + 1) + C * (‖b‖ + 1)) * i.2.1 := by ring
    nlinarith [ht1, ht2, ht3, hM_ge, i.2.2]
  have hδ_le : i.2.1 ≤ ε / (4 * (M * (‖a‖ + ‖b‖ + ‖c‖ + 2) + 1)) :=
    hi.2.trans (min_le_right _ _)
  have hposD : 0 < M * (‖a‖ + ‖b‖ + ‖c‖ + 2) + 1 := by positivity
  calc _ ≤ ‖CStarMatrix.normalizedTrace (k i)
            (star (φ i a) * A i * (φ i (b * c) - φ i b * φ i c))‖ +
          ‖CStarMatrix.normalizedTrace (k i)
            (star (φ i a * (star (φ i c) - φ i (star c))) * A i * φ i b)‖ +
          ‖CStarMatrix.normalizedTrace (k i)
            (star (φ i a * φ i (star c) - φ i (a * star c)) * A i * φ i b)‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ (3 * (M * (‖a‖ + ‖b‖ + ‖c‖ + 2) + 1)) * i.2.1 := hbound
    _ ≤ (3 * (M * (‖a‖ + ‖b‖ + ‖c‖ + 2) + 1)) *
        (ε / (4 * (M * (‖a‖ + ‖b‖ + ‖c‖ + 2) + 1))) :=
        mul_le_mul_of_nonneg_left hδ_le (by positivity)
    _ = (3 / 4) * ε := by field_simp
    _ < ε := by linarith

/-- **Direct ultralimit–Riesz lift from matricial microstates**: given a faithful representation
`π : FullFreeGroupCStar → B(H)`, a cyclic tracial von Neumann algebra `(N, Ω, τ)` that is
Connes-embeddable, and any sequence of contractions `x : ℕ → N`, there exists a ucp map
`Ψ : B(H) →CP N` mapping `π(freeGroupGen j)` to `x j` for every `j : ℕ`. -/
theorem exists_ucp_from_tracial_microstates
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (π : FullFreeGroupCStar →⋆ₐ[ℂ] (H →L[ℂ] H)) (hπ : Function.Injective π)
    {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (N : VonNeumannAlgebra K) (Ω : K) (hΩ_cyc : N.IsCyclicVector Ω)
    (τ : N →ₚ[ℂ] ℂ) (hτ_vec : ∀ a : N, τ a = ⟪Ω, a.1 Ω⟫_ℂ)
    (hEmbed : N.IsConnesEmbeddable τ) (x : ℕ → N) (hx_norm : ∀ j : ℕ, ‖x j‖ ≤ 1) :
    ∃ Ψ : (H →L[ℂ] H) →CP N, Ψ 1 = 1 ∧
      ∀ j : ℕ, Ψ (π (freeGroupGen j : FullFreeGroupCStar)) = x j := by
  classical
  let I := MicroIdx N
  let 𝒰 : Ultrafilter I := Ultrafilter.of (atTop : Filter I)
  have h𝒰_le : (𝒰 : Filter I) ≤ atTop := Ultrafilter.of_le _
  have hmicro (i : I) := hEmbed.2.2 i.1 i.2.1 i.2.2
  choose k φ hk hφ1 hφnorm hφmul hφstar hφtr using hmicro
  let Xmat (i : I) (j : ℕ) : CStarMatrix (Fin (k i)) (Fin (k i)) ℂ :=
    (((max (1 : ℝ) ‖φ i (x j)‖)⁻¹ : ℝ) : ℂ) • φ i (x j)
  have hXmat_norm (i : I) (j : ℕ) : ‖Xmat i j‖ ≤ 1 := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have hpos : (0 : ℝ) < max 1 ‖φ i (x j)‖ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    rw [inv_mul_le_iff₀ hpos, mul_one]
    exact le_max_right _ _
  have hXmat_diff (i : I) (j : ℕ) (hj : x j ∈ i.1) : ‖Xmat i j - φ i (x j)‖ ≤ i.2.1 := by
    have hbd : ‖φ i (x j)‖ ≤ 1 + i.2.1 := (hφnorm i (x j) hj).trans (by linarith [hx_norm j])
    by_cases hle : ‖φ i (x j)‖ ≤ 1
    · have hmax : max (1 : ℝ) ‖φ i (x j)‖ = 1 := max_eq_left hle
      simp [Xmat, hmax, i.2.2.le]
    · push Not at hle
      have hmax : max (1 : ℝ) ‖φ i (x j)‖ = ‖φ i (x j)‖ := max_eq_right hle.le
      have hsub : Xmat i j - φ i (x j) = ((((‖φ i (x j)‖⁻¹ - 1 : ℝ) : ℂ))) • φ i (x j) := by
        simp [Xmat, hmax, sub_smul]
      rw [hsub, norm_smul, Complex.norm_real, Real.norm_eq_abs]
      have hneg : ‖φ i (x j)‖⁻¹ - 1 ≤ 0 := by
        have := inv_le_one_of_one_le₀ hle.le
        linarith
      rw [abs_of_nonpos hneg, neg_sub, sub_mul, one_mul,
        inv_mul_cancel₀ (by linarith : ‖φ i (x j)‖ ≠ 0)]
      linarith
  have hdil (i : I) (j : ℕ) := exists_halmos_unitary_dilation (Xmat i j) (hXmat_norm i j)
  choose Umat hUmat using hdil
  have hucp (i : I) : ∃ Θ : (H →L[ℂ] H) →CP CStarMatrix (Fin (k i + k i)) (Fin (k i + k i)) ℂ,
      Θ 1 = 1 ∧ ∀ a : FullFreeGroupCStar, Θ (π a) = liftFreeGroupCStar (Umat i) a := by
    let liftCP : FullFreeGroupCStar →CP CStarMatrix (Fin (k i + k i)) (Fin (k i + k i)) ℂ :=
      CompletelyPositiveMap.ofNonUnitalStarAlgHom
        (liftFreeGroupCStar (Umat i)).toNonUnitalStarAlgHom
    have h1 : liftCP 1 = 1 := map_one (liftFreeGroupCStar (Umat i))
    have hk2 : 1 ≤ k i + k i := by have := hk i; omega
    exact exists_ucp_extension_cstarMatrix_of_injective hπ hk2 liftCP h1
  choose Θ hΘ1 hΘπ using hucp
  let Θc (i : I) : (H →L[ℂ] H) →CP CStarMatrix (Fin (k i)) (Fin (k i)) ℂ :=
    (CStarMatrix.compressLeftCP (k i) (k i)).comp (Θ i)
  have hΘc1 (i : I) : Θc i 1 = 1 := by
    ext r s
    change (Θ i 1) (Fin.castAdd (k i) r) (Fin.castAdd (k i) s) = _
    rw [hΘ1 i]
    simp [CStarMatrix.one_apply, Fin.castAdd_inj]
  have hΘc_norm (i : I) (T : H →L[ℂ] H) : ‖Θc i T‖ ≤ ‖T‖ := by
    have hcontr : (Θc i).IsContractive := by
      rw [CompletelyPositiveMap.isContractive_iff_map_one_le_one, hΘc1 i]
    exact hcontr T
  have hΘc_gen (i : I) (j : ℕ) : Θc i (π (freeGroupGen j : FullFreeGroupCStar)) = Xmat i j := by
    ext r s
    change (Θ i (π (freeGroupGen j : FullFreeGroupCStar)))
      (Fin.castAdd (k i) r) (Fin.castAdd (k i) s) = Xmat i j r s
    rw [hΘπ i, liftFreeGroupCStar_gen, hUmat i j r s]
  have hmicro_ev (F₀ : Finset N) {ε : ℝ} (hε : 0 < ε) :
      ∀ᶠ i : I in atTop, F₀ ⊆ i.1 ∧ i.2.1 ≤ ε :=
    Filter.eventually_atTop.mpr ⟨⟨F₀, ⟨ε, hε⟩⟩, fun _ hi ↦ hi⟩
  have htr_prod_tendsto (a b : N) :
      Tendsto (fun i : I ↦ CStarMatrix.normalizedTrace (k i) (star (φ i a) * φ i b))
        atTop (nhds ⟪a.1 Ω, b.1 Ω⟫_ℂ) :=
    microstate_tr_prod_tendsto N Ω τ hτ_vec k φ hk hφnorm hφmul hφstar hφtr a b
  have hl2_tendsto (a : N) :
      Tendsto (fun i : I ↦ Real.sqrt (VonNeumannAlgebra.matrixTracialL2NormSq (φ i a)))
        atTop (nhds ‖a.1 Ω‖) := by
    have hre : Tendsto (fun i : I ↦ VonNeumannAlgebra.matrixTracialL2NormSq (φ i a))
        atTop (nhds (‖a.1 Ω‖ ^ 2)) := by
      have h1 : Tendsto (fun i : I ↦
          (CStarMatrix.normalizedTrace (k i) (star (φ i a) * φ i a)).re)
          atTop (nhds (⟪a.1 Ω, a.1 Ω⟫_ℂ).re) :=
        (Complex.continuous_re.tendsto _).comp (htr_prod_tendsto a a)
      have hinner : (⟪a.1 Ω, a.1 Ω⟫_ℂ).re = ‖a.1 Ω‖ ^ 2 := by
        rw [inner_self_eq_norm_sq_to_K]
        change ((‖a.1 Ω‖ : ℂ) ^ 2).re = ‖a.1 Ω‖ ^ 2
        rw [← Complex.ofReal_pow, Complex.ofReal_re]
      rw [hinner] at h1
      exact h1
    have hsqrt : Tendsto (fun i : I ↦
        Real.sqrt (VonNeumannAlgebra.matrixTracialL2NormSq (φ i a)))
        atTop (nhds (Real.sqrt (‖a.1 Ω‖ ^ 2))) :=
      (Real.continuous_sqrt.tendsto _).comp hre
    rwa [Real.sqrt_sq (norm_nonneg (a.1 Ω))] at hsqrt
  let fForm (T : H →L[ℂ] H) (a b : N) (i : I) : ℂ :=
    CStarMatrix.normalizedTrace (k i) (star (φ i a) * Θc i T * φ i b)
  have hfForm_tendsto (T : H →L[ℂ] H) (a b : N) :
      Tendsto (fForm T a b) (𝒰 : Filter I) (nhds (limUnder (𝒰 : Filter I) (fForm T a b))) := by
    refine ultrafilter_exists_limit_complex 𝒰 (fForm T a b) (R := ‖T‖ * (‖a‖ + 1) * (‖b‖ + 1)) ?_
    refine h𝒰_le ?_
    filter_upwards [hmicro_ev {a, b} zero_lt_one] with i hi
    have haF : a ∈ i.1 := hi.1 (by simp)
    have hbF : b ∈ i.1 := hi.1 (by simp)
    have hna : ‖φ i a‖ ≤ ‖a‖ + 1 := (hφnorm i a haF).trans (by linarith [hi.2])
    have hnb : ‖φ i b‖ ≤ ‖b‖ + 1 := (hφnorm i b hbF).trans (by linarith [hi.2])
    calc ‖fForm T a b i‖
        ≤ ‖Θc i T‖ * Real.sqrt (VonNeumannAlgebra.matrixTracialL2NormSq (φ i a)) *
            Real.sqrt (VonNeumannAlgebra.matrixTracialL2NormSq (φ i b)) :=
          norm_normalizedTrace_triple_le (φ i a) (Θc i T) (φ i b)
      _ ≤ ‖T‖ * ‖φ i a‖ * ‖φ i b‖ := by
          have h12 : ‖Θc i T‖ * Real.sqrt (VonNeumannAlgebra.matrixTracialL2NormSq (φ i a)) ≤
              ‖T‖ * ‖φ i a‖ := mul_le_mul (hΘc_norm i T) (matrixTracialL2_le_norm (hk i) (φ i a))
            (Real.sqrt_nonneg _) (norm_nonneg T)
          exact mul_le_mul h12 (matrixTracialL2_le_norm (hk i) (φ i b))
            (Real.sqrt_nonneg _) (by positivity)
      _ ≤ ‖T‖ * (‖a‖ + 1) * (‖b‖ + 1) := by
          have h12 : ‖T‖ * ‖φ i a‖ ≤ ‖T‖ * (‖a‖ + 1) :=
            mul_le_mul_of_nonneg_left hna (norm_nonneg T)
          exact mul_le_mul h12 hnb (norm_nonneg _) (by positivity)
  let L (T : H →L[ℂ] H) (a b : N) : ℂ := limUnder (𝒰 : Filter I) (fForm T a b)
  have hL_bound (T : H →L[ℂ] H) (a b : N) : ‖L T a b‖ ≤ ‖T‖ * ‖a.1 Ω‖ * ‖b.1 Ω‖ := by
    have hL_norm : Tendsto (fun i ↦ ‖fForm T a b i‖) (𝒰 : Filter I) (nhds ‖L T a b‖) :=
      (continuous_norm.tendsto _).comp (hfForm_tendsto T a b)
    have hR_lim : Tendsto (fun i ↦ ‖T‖ *
        Real.sqrt (VonNeumannAlgebra.matrixTracialL2NormSq (φ i a)) *
        Real.sqrt (VonNeumannAlgebra.matrixTracialL2NormSq (φ i b))) (𝒰 : Filter I)
        (nhds (‖T‖ * ‖a.1 Ω‖ * ‖b.1 Ω‖)) :=
      ((tendsto_const_nhds.mul ((hl2_tendsto a).mono_left h𝒰_le)).mul
        ((hl2_tendsto b).mono_left h𝒰_le))
    refine le_of_tendsto_of_tendsto hL_norm hR_lim (Eventually.of_forall fun i ↦ ?_)
    calc ‖fForm T a b i‖
        ≤ ‖Θc i T‖ * Real.sqrt (VonNeumannAlgebra.matrixTracialL2NormSq (φ i a)) *
            Real.sqrt (VonNeumannAlgebra.matrixTracialL2NormSq (φ i b)) :=
          norm_normalizedTrace_triple_le (φ i a) (Θc i T) (φ i b)
      _ ≤ ‖T‖ * Real.sqrt (VonNeumannAlgebra.matrixTracialL2NormSq (φ i a)) *
            Real.sqrt (VonNeumannAlgebra.matrixTracialL2NormSq (φ i b)) := by
          gcongr; exact hΘc_norm i T
  have hL_add_left (T : H →L[ℂ] H) (a₁ a₂ b : N) : L T (a₁ + a₂) b = L T a₁ b + L T a₂ b := by
    have heq : fForm T (a₁ + a₂) b = fun i ↦ fForm T a₁ b i + fForm T a₂ b i := by
      ext i; simp only [fForm, map_add, star_add, add_mul]
    have h1 : Tendsto (fun i ↦ fForm T a₁ b i + fForm T a₂ b i) (𝒰 : Filter I)
        (nhds (L T (a₁ + a₂) b)) := by rw [← heq]; exact hfForm_tendsto T (a₁ + a₂) b
    exact tendsto_nhds_unique h1 ((hfForm_tendsto T a₁ b).add (hfForm_tendsto T a₂ b))
  have hL_smul_left (T : H →L[ℂ] H) (c : ℂ) (a b : N) :
      L T (c • a) b = starRingEnd ℂ c * L T a b := by
    have heq : fForm T (c • a) b = fun i ↦ starRingEnd ℂ c * fForm T a b i := by
      ext i
      simp only [fForm, map_smul, star_smul, smul_mul_assoc, smul_eq_mul, starRingEnd_apply]
    have h1 : Tendsto (fun i ↦ starRingEnd ℂ c * fForm T a b i) (𝒰 : Filter I)
        (nhds (L T (c • a) b)) := by rw [← heq]; exact hfForm_tendsto T (c • a) b
    exact tendsto_nhds_unique h1 (tendsto_const_nhds.mul (hfForm_tendsto T a b))
  have hL_add_right (T : H →L[ℂ] H) (a b₁ b₂ : N) : L T a (b₁ + b₂) = L T a b₁ + L T a b₂ := by
    have heq : fForm T a (b₁ + b₂) = fun i ↦ fForm T a b₁ i + fForm T a b₂ i := by
      ext i; simp only [fForm, map_add, mul_add]
    have h1 : Tendsto (fun i ↦ fForm T a b₁ i + fForm T a b₂ i) (𝒰 : Filter I)
        (nhds (L T a (b₁ + b₂))) := by rw [← heq]; exact hfForm_tendsto T a (b₁ + b₂)
    exact tendsto_nhds_unique h1 ((hfForm_tendsto T a b₁).add (hfForm_tendsto T a b₂))
  have hL_smul_right (T : H →L[ℂ] H) (c : ℂ) (a b : N) : L T a (c • b) = c * L T a b := by
    have heq : fForm T a (c • b) = fun i ↦ c * fForm T a b i := by
      ext i; simp only [fForm, map_smul, mul_smul_comm, smul_eq_mul]
    have h1 : Tendsto (fun i ↦ c * fForm T a b i) (𝒰 : Filter I) (nhds (L T a (c • b))) := by
      rw [← heq]; exact hfForm_tendsto T a (c • b)
    exact tendsto_nhds_unique h1 (tendsto_const_nhds.mul (hfForm_tendsto T a b))
  have hL_add_op (T₁ T₂ : H →L[ℂ] H) (a b : N) : L (T₁ + T₂) a b = L T₁ a b + L T₂ a b := by
    have heq : fForm (T₁ + T₂) a b = fun i ↦ fForm T₁ a b i + fForm T₂ a b i := by
      ext i; simp only [fForm, map_add, mul_add, add_mul]
    have h1 : Tendsto (fun i ↦ fForm T₁ a b i + fForm T₂ a b i) (𝒰 : Filter I)
        (nhds (L (T₁ + T₂) a b)) := by rw [← heq]; exact hfForm_tendsto (T₁ + T₂) a b
    exact tendsto_nhds_unique h1 ((hfForm_tendsto T₁ a b).add (hfForm_tendsto T₂ a b))
  have hL_smul_op (c : ℂ) (T : H →L[ℂ] H) (a b : N) : L (c • T) a b = c * L T a b := by
    have heq : fForm (c • T) a b = fun i ↦ c * fForm T a b i := by
      ext i; simp only [fForm, map_smul, mul_smul_comm, smul_mul_assoc, smul_eq_mul]
    have h1 : Tendsto (fun i ↦ c * fForm T a b i) (𝒰 : Filter I) (nhds (L (c • T) a b)) := by
      rw [← heq]; exact hfForm_tendsto (c • T) a b
    exact tendsto_nhds_unique h1 (tendsto_const_nhds.mul (hfForm_tendsto T a b))
  let evΩ : N →ₗ[ℂ] K :=
    { toFun := fun a ↦ a.1 Ω
      map_add' := fun a b ↦ by simp
      map_smul' := fun c a ↦ by simp }
  have hevΩ_dense : DenseRange evΩ := by
    rw [denseRange_iff_closure_range]
    have hset : Set.range evΩ = (fun x : K →L[ℂ] K ↦ x Ω) '' (N : Set (K →L[ℂ] K)) := by
      ext w
      exact ⟨fun ⟨a, ha⟩ ↦ ⟨a.1, a.2, ha⟩, fun ⟨a, ha, hw⟩ ↦ ⟨⟨a, ha⟩, hw⟩⟩
    rw [hset, ← VonNeumannAlgebra.coe_cyclicSubspace,
      VonNeumannAlgebra.isCyclicVector_iff.mp hΩ_cyc]
    rfl
  let gForm (T : H →L[ℂ] H) (b : N) : N →ₗ[ℂ] ℂ :=
    { toFun := fun a ↦ starRingEnd ℂ (L T a b)
      map_add' := fun a₁ a₂ ↦ by rw [hL_add_left, map_add]
      map_smul' := fun c a ↦ by simp [hL_smul_left] }
  let rieszVec (T : H →L[ℂ] H) (b : N) : K :=
    (InnerProductSpace.toDual ℂ K).symm ((gForm T b).extendOfNorm evΩ)
  have hriesz_inner (T : H →L[ℂ] H) (a b : N) : ⟪a.1 Ω, rieszVec T b⟫_ℂ = L T a b := by
    have hg_bd : ∃ C, ∀ a : N, ‖gForm T b a‖ ≤ C * ‖evΩ a‖ :=
      ⟨‖T‖ * ‖b.1 Ω‖, fun a ↦ by
        change ‖starRingEnd ℂ (L T a b)‖ ≤ ‖T‖ * ‖b.1 Ω‖ * ‖a.1 Ω‖
        rw [RCLike.norm_conj]
        calc ‖L T a b‖ ≤ ‖T‖ * ‖a.1 Ω‖ * ‖b.1 Ω‖ := hL_bound T a b
          _ = ‖T‖ * ‖b.1 Ω‖ * ‖a.1 Ω‖ := by ring⟩
    have h1 : ⟪rieszVec T b, evΩ a⟫_ℂ = ((gForm T b).extendOfNorm evΩ) (evΩ a) :=
      InnerProductSpace.toDual_symm_apply (𝕜 := ℂ) (E := K)
        (y := (gForm T b).extendOfNorm evΩ) (x := evΩ a)
    rw [LinearMap.extendOfNorm_eq hevΩ_dense hg_bd a] at h1
    calc ⟪a.1 Ω, rieszVec T b⟫_ℂ
        = starRingEnd ℂ ⟪rieszVec T b, evΩ a⟫_ℂ := (inner_conj_symm _ _).symm
      _ = starRingEnd ℂ (starRingEnd ℂ (L T a b)) := by rw [h1]; rfl
      _ = L T a b := by simp
  have hriesz_norm (T : H →L[ℂ] H) (b : N) : ‖rieszVec T b‖ ≤ ‖T‖ * ‖evΩ b‖ := by
    have hg_bd : ∀ a : N, ‖gForm T b a‖ ≤ (‖T‖ * ‖b.1 Ω‖) * ‖evΩ a‖ := fun a ↦ by
      change ‖starRingEnd ℂ (L T a b)‖ ≤ ‖T‖ * ‖b.1 Ω‖ * ‖a.1 Ω‖
      rw [RCLike.norm_conj]
      calc ‖L T a b‖ ≤ ‖T‖ * ‖a.1 Ω‖ * ‖b.1 Ω‖ := hL_bound T a b
        _ = ‖T‖ * ‖b.1 Ω‖ * ‖a.1 Ω‖ := by ring
    change ‖(InnerProductSpace.toDual ℂ K).symm ((gForm T b).extendOfNorm evΩ)‖ ≤ ‖T‖ * ‖b.1 Ω‖
    rw [LinearIsometryEquiv.norm_map]
    exact LinearMap.opNorm_extendOfNorm_le hevΩ_dense (by positivity) hg_bd
  have hdense_inner_eq (u v : K) (h : ∀ a : N, ⟪a.1 Ω, u⟫_ℂ = ⟪a.1 Ω, v⟫_ℂ) : u = v := by
    refine ext_inner_left ℂ fun w ↦ ?_
    have hcl : ∀ z ∈ closure (Set.range evΩ), ⟪z, u⟫_ℂ = ⟪z, v⟫_ℂ :=
      closure_minimal (by rintro _ ⟨a, rfl⟩; exact h a)
        (isClosed_eq (Continuous.inner continuous_id continuous_const)
          (Continuous.inner continuous_id continuous_const))
    exact hcl w (by rw [hevΩ_dense.closure_eq]; trivial)
  let rieszLin (T : H →L[ℂ] H) : N →ₗ[ℂ] K :=
    { toFun := rieszVec T
      map_add' := fun b₁ b₂ ↦ hdense_inner_eq _ _ fun a ↦ by
        rw [inner_add_right, hriesz_inner, hriesz_inner, hriesz_inner, hL_add_right]
      map_smul' := fun c b ↦ hdense_inner_eq _ _ fun a ↦ by
        simp only [RingHom.id_apply, inner_smul_right, hriesz_inner, hL_smul_right] }
  let Ψ_op (T : H →L[ℂ] H) : K →L[ℂ] K := (rieszLin T).extendOfNorm evΩ
  have hΨ_op_inner (T : H →L[ℂ] H) (a b : N) : ⟪a.1 Ω, Ψ_op T (b.1 Ω)⟫_ℂ = L T a b := by
    have h1 := LinearMap.extendOfNorm_eq (f := rieszLin T) hevΩ_dense ⟨‖T‖, hriesz_norm T⟩ b
    change ⟪a.1 Ω, (rieszLin T).extendOfNorm evΩ (evΩ b)⟫_ℂ = L T a b
    rw [h1]
    exact hriesz_inner T a b
  have hΨ_op_eq_of_inner (S₁ S₂ : K →L[ℂ] K)
      (h : ∀ a b : N, ⟪a.1 Ω, S₁ (b.1 Ω)⟫_ℂ = ⟪a.1 Ω, S₂ (b.1 Ω)⟫_ℂ) : S₁ = S₂ := by
    ext v
    have hv_eq : ∀ z ∈ closure (Set.range evΩ), S₁ z = S₂ z :=
      closure_minimal (by rintro _ ⟨b, rfl⟩; exact hdense_inner_eq _ _ (fun a ↦ h a b))
        (isClosed_eq S₁.continuous S₂.continuous)
    exact hv_eq v (by rw [hevΩ_dense.closure_eq]; trivial)
  have hΨ_op_mem (T : H →L[ℂ] H) : Ψ_op T ∈ N := by
    refine VonNeumannAlgebra.mem_of_commute_rightMul N Ω hΩ_cyc
      (fun a b ↦ by rw [← hτ_vec, ← hτ_vec]; exact hEmbed.1.map_mul_comm a b) (Ψ_op T) ?_
    intro a b c
    rw [hΨ_op_inner, hΨ_op_inner]
    have hdiff_zero := microstate_commute_rightMul_tendsto N k φ hk hφnorm hφmul hφstar
      (fun i ↦ Θc i T) (norm_nonneg T) (fun i ↦ hΘc_norm i T) a b c
    have hdiff_u := hdiff_zero.mono_left h𝒰_le
    have hdiff_lim := (hfForm_tendsto T a (b * c)).sub (hfForm_tendsto T (a * star c) b)
    exact sub_eq_zero.mp (tendsto_nhds_unique hdiff_lim hdiff_u)
  let Ψ : (H →L[ℂ] H) →CP N :=
    { toLinearMap :=
        { toFun := fun T ↦ ⟨Ψ_op T, hΨ_op_mem T⟩
          map_add' := fun T₁ T₂ ↦ Subtype.ext <| hΨ_op_eq_of_inner _ _ fun a b ↦ by
            change ⟪a.1 Ω, Ψ_op (T₁ + T₂) (b.1 Ω)⟫_ℂ = ⟪a.1 Ω, (Ψ_op T₁ + Ψ_op T₂) (b.1 Ω)⟫_ℂ
            rw [add_apply, inner_add_right, hΨ_op_inner, hΨ_op_inner, hΨ_op_inner, hL_add_op]
          map_smul' := fun c T ↦ Subtype.ext <| hΨ_op_eq_of_inner _ _ fun a b ↦ by
            change ⟪a.1 Ω, Ψ_op (c • T) (b.1 Ω)⟫_ℂ = ⟪a.1 Ω, (c • Ψ_op T) (b.1 Ω)⟫_ℂ
            rw [smul_apply, inner_smul_right, hΨ_op_inner, hΨ_op_inner, hL_smul_op] }
      map_cstarMatrix_nonneg' := fun m M hM ↦ by
        rw [CStarMatrix.nonneg_iff_forall_sum_nonneg]
        intro y
        let S_op : N := ∑ p : Fin m, ∑ q : Fin m,
          star (y p) * ⟨Ψ_op (M p q), hΨ_op_mem (M p q)⟩ * y q
        change (0 : K →L[ℂ] K) ≤ S_op.1
        refine VonNeumannAlgebra.nonneg_of_forall_inner_nonneg fun v ↦ ?_
        have hdense_nn : ∀ b : N, (0 : ℂ) ≤ ⟪b.1 Ω, S_op.1 (b.1 Ω)⟫_ℂ := by
          intro b
          have hval : ⟪b.1 Ω, S_op.1 (b.1 Ω)⟫_ℂ =
              ∑ p : Fin m, ∑ q : Fin m, L (M p q) (y p * b) (y q * b) := by
            have hS : S_op.1 = ∑ p : Fin m, ∑ q : Fin m,
                (star (y p) * ⟨Ψ_op (M p q), hΨ_op_mem (M p q)⟩ * y q : N).1 := by
              rw [coe_finset_sum_vna]
              exact Finset.sum_congr rfl fun p _ ↦ coe_finset_sum_vna N _ _
            rw [hS, FunLike.coe_sum, Finset.sum_apply, inner_sum]
            refine Finset.sum_congr rfl fun p _ ↦ ?_
            rw [FunLike.coe_sum, Finset.sum_apply, inner_sum]
            refine Finset.sum_congr rfl fun q _ ↦ ?_
            change ⟪b.1 Ω, (star (y p).1) (Ψ_op (M p q) ((y q * b).1 Ω))⟫_ℂ = _
            rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
            exact hΨ_op_inner (M p q) (y p * b) (y q * b)
          rw [hval]
          have hlim : Tendsto (fun i : I ↦
              ∑ p : Fin m, ∑ q : Fin m, fForm (M p q) (y p * b) (y q * b) i)
              (𝒰 : Filter I)
              (nhds (∑ p : Fin m, ∑ q : Fin m, L (M p q) (y p * b) (y q * b))) :=
            tendsto_finset_sum_complex fun p _ ↦
              tendsto_finset_sum_complex fun q _ ↦ hfForm_tendsto (M p q) (y p * b) (y q * b)
          have hnonneg_i (i : I) : (0 : ℂ) ≤
              ∑ p : Fin m, ∑ q : Fin m, fForm (M p q) (y p * b) (y q * b) i := by
            have hcp_i := (Θc i).map_cstarMatrix_nonneg' m M hM
            have hmat_nn : 0 ≤ ∑ p : Fin m, ∑ q : Fin m,
                star (φ i (y p * b)) * Θc i (M p q) * φ i (y q * b) :=
              (CStarMatrix.nonneg_iff_forall_sum_nonneg.mp hcp_i) (fun p ↦ φ i (y p * b))
            have htr_nn := (CStarMatrix.normalizedTrace (k i)).map_nonneg hmat_nn
            simpa only [fForm, map_sum] using htr_nn
          exact isClosed_complex_nonneg.mem_of_tendsto hlim (Eventually.of_forall hnonneg_i)
        have hcl : ∀ z ∈ closure (Set.range evΩ), (0 : ℂ) ≤ ⟪z, S_op.1 z⟫_ℂ :=
          closure_minimal (by rintro _ ⟨b, rfl⟩; exact hdense_nn b)
            (isClosed_complex_nonneg.preimage (Continuous.inner continuous_id S_op.1.continuous))
        exact hcl v (by rw [hevΩ_dense.closure_eq]; trivial) }
  refine ⟨Ψ, ?_, fun j ↦ ?_⟩
  · refine Subtype.ext <| hΨ_op_eq_of_inner _ _ fun a b ↦ ?_
    change ⟪a.1 Ω, Ψ_op 1 (b.1 Ω)⟫_ℂ = ⟪a.1 Ω, b.1 Ω⟫_ℂ
    rw [hΨ_op_inner]
    have hlim : Tendsto (fForm 1 a b) (𝒰 : Filter I) (nhds ⟪a.1 Ω, b.1 Ω⟫_ℂ) := by
      have heq : fForm 1 a b =
          fun i ↦ CStarMatrix.normalizedTrace (k i) (star (φ i a) * φ i b) := by
        ext i; simp only [fForm, hΘc1 i, mul_one]
      rw [heq]
      exact (htr_prod_tendsto a b).mono_left h𝒰_le
    exact tendsto_nhds_unique (hfForm_tendsto 1 a b) hlim
  · refine Subtype.ext <| hΨ_op_eq_of_inner _ _ fun a b ↦ ?_
    change ⟪a.1 Ω, Ψ_op (π (freeGroupGen j : FullFreeGroupCStar)) (b.1 Ω)⟫_ℂ =
      ⟪a.1 Ω, (x j).1 (b.1 Ω)⟫_ℂ
    rw [hΨ_op_inner]
    have hlim : Tendsto (fForm (π (freeGroupGen j : FullFreeGroupCStar)) a b)
        atTop (nhds ⟪a.1 Ω, (x j).1 (b.1 Ω)⟫_ℂ) := by
      have hxb : Tendsto (fun i : I ↦ CStarMatrix.normalizedTrace (k i)
          (star (φ i a) * φ i (x j * b))) atTop (nhds ⟪a.1 Ω, (x j).1 (b.1 Ω)⟫_ℂ) :=
        htr_prod_tendsto a (x j * b)
      have hdiff : Tendsto (fun i : I ↦ fForm (π (freeGroupGen j : FullFreeGroupCStar)) a b i -
          CStarMatrix.normalizedTrace (k i) (star (φ i a) * φ i (x j * b))) atTop (nhds 0) := by
        rw [Metric.tendsto_nhds]
        intro ε hε
        let M : ℝ := (‖a‖ + 1) * (‖b‖ + 2) + 1
        let δ : ℝ := min 1 (ε / (3 * M))
        have hδ : 0 < δ := lt_min zero_lt_one (by positivity)
        filter_upwards [hmicro_ev {a, b, x j, x j * b} hδ] with i hi
        have haF : a ∈ i.1 := hi.1 (by simp)
        have hbF : b ∈ i.1 := hi.1 (by simp)
        have hxjF : x j ∈ i.1 := hi.1 (by simp)
        have hδ1 : i.2.1 ≤ 1 := hi.2.trans (min_le_left _ _)
        have hna : ‖φ i a‖ ≤ ‖a‖ + 1 := (hφnorm i a haF).trans (by linarith)
        have hnb : ‖φ i b‖ ≤ ‖b‖ + 1 := (hφnorm i b hbF).trans (by linarith)
        have hA_l2 : Real.sqrt (VonNeumannAlgebra.matrixTracialL2NormSq (φ i a)) ≤ ‖a‖ + 1 :=
          (matrixTracialL2_le_norm (hk i) (φ i a)).trans hna
        have hB_l2 : Real.sqrt (VonNeumannAlgebra.matrixTracialL2NormSq (φ i b)) ≤ ‖b‖ + 1 :=
          (matrixTracialL2_le_norm (hk i) (φ i b)).trans hnb
        have hsplit : fForm (π (freeGroupGen j : FullFreeGroupCStar)) a b i -
            CStarMatrix.normalizedTrace (k i) (star (φ i a) * φ i (x j * b)) =
            CStarMatrix.normalizedTrace (k i) (star (φ i a) * (Xmat i j - φ i (x j)) * φ i b) +
            CStarMatrix.normalizedTrace (k i)
              (star (φ i a) * (1 : CStarMatrix (Fin (k i)) (Fin (k i)) ℂ) *
                (φ i (x j) * φ i b - φ i (x j * b))) := by
          simp only [fForm, hΘc_gen i j, mul_one, ← map_sub, ← map_add]
          congr 1; noncomm_ring
        rw [dist_zero_right, hsplit]
        have ht1 : ‖CStarMatrix.normalizedTrace (k i)
            (star (φ i a) * (Xmat i j - φ i (x j)) * φ i b)‖ ≤
            i.2.1 * (‖a‖ + 1) * (‖b‖ + 1) := by
          calc ‖CStarMatrix.normalizedTrace (k i)
                (star (φ i a) * (Xmat i j - φ i (x j)) * φ i b)‖
              ≤ ‖Xmat i j - φ i (x j)‖ *
                  Real.sqrt (VonNeumannAlgebra.matrixTracialL2NormSq (φ i a)) *
                  Real.sqrt (VonNeumannAlgebra.matrixTracialL2NormSq (φ i b)) :=
                norm_normalizedTrace_triple_le _ _ _
            _ ≤ i.2.1 * (‖a‖ + 1) * (‖b‖ + 1) := by
                have h12 : ‖Xmat i j - φ i (x j)‖ *
                    Real.sqrt (VonNeumannAlgebra.matrixTracialL2NormSq (φ i a)) ≤
                    i.2.1 * (‖a‖ + 1) :=
                  mul_le_mul (hXmat_diff i j hxjF) hA_l2 (Real.sqrt_nonneg _) i.2.2.le
                exact mul_le_mul h12 hB_l2 (Real.sqrt_nonneg _)
                  (mul_nonneg i.2.2.le (by positivity))
        have ht2 : ‖CStarMatrix.normalizedTrace (k i)
            (star (φ i a) * (1 : CStarMatrix (Fin (k i)) (Fin (k i)) ℂ) *
              (φ i (x j) * φ i b - φ i (x j * b)))‖ ≤ (‖a‖ + 1) * i.2.1 := by
          have h1norm : ‖(1 : CStarMatrix (Fin (k i)) (Fin (k i)) ℂ)‖ ≤ 1 := by
            have hsq : ‖(1 : CStarMatrix (Fin (k i)) (Fin (k i)) ℂ)‖ *
                ‖(1 : CStarMatrix (Fin (k i)) (Fin (k i)) ℂ)‖ =
                ‖(1 : CStarMatrix (Fin (k i)) (Fin (k i)) ℂ)‖ := by
              rw [← CStarRing.norm_star_mul_self, star_one, mul_one]
            nlinarith [norm_nonneg (1 : CStarMatrix (Fin (k i)) (Fin (k i)) ℂ)]
          calc ‖CStarMatrix.normalizedTrace (k i)
                (star (φ i a) * (1 : CStarMatrix (Fin (k i)) (Fin (k i)) ℂ) *
                  (φ i (x j) * φ i b - φ i (x j * b)))‖
              ≤ ‖(1 : CStarMatrix (Fin (k i)) (Fin (k i)) ℂ)‖ *
                  Real.sqrt (VonNeumannAlgebra.matrixTracialL2NormSq (φ i a)) *
                  Real.sqrt (VonNeumannAlgebra.matrixTracialL2NormSq
                    (φ i (x j) * φ i b - φ i (x j * b))) :=
                norm_normalizedTrace_triple_le _ _ _
            _ ≤ 1 * (‖a‖ + 1) * i.2.1 := by
                rw [matrixTracialL2NormSq_sub_comm]
                have h12 : ‖(1 : CStarMatrix (Fin (k i)) (Fin (k i)) ℂ)‖ *
                    Real.sqrt (VonNeumannAlgebra.matrixTracialL2NormSq (φ i a)) ≤ 1 * (‖a‖ + 1) :=
                  mul_le_mul h1norm hA_l2 (Real.sqrt_nonneg _) zero_le_one
                exact mul_le_mul h12 (hφmul i (x j) hxjF b hbF).le
                  (Real.sqrt_nonneg _) (by positivity)
            _ = (‖a‖ + 1) * i.2.1 := by ring
        have hδ_le : i.2.1 ≤ ε / (3 * M) := hi.2.trans (min_le_right _ _)
        have hM_pos : 0 < M := by positivity
        calc ‖CStarMatrix.normalizedTrace (k i) (star (φ i a) * (Xmat i j - φ i (x j)) * φ i b) +
              CStarMatrix.normalizedTrace (k i)
                (star (φ i a) * (1 : CStarMatrix (Fin (k i)) (Fin (k i)) ℂ) *
                  (φ i (x j) * φ i b - φ i (x j * b)))‖
            ≤ i.2.1 * (‖a‖ + 1) * (‖b‖ + 1) + (‖a‖ + 1) * i.2.1 :=
              (norm_add_le _ _).trans (add_le_add ht1 ht2)
          _ ≤ M * i.2.1 := by
              have : i.2.1 * (‖a‖ + 1) * (‖b‖ + 1) + (‖a‖ + 1) * i.2.1 =
                  ((‖a‖ + 1) * (‖b‖ + 2)) * i.2.1 := by ring
              nlinarith [i.2.2]
          _ ≤ M * (ε / (3 * M)) := mul_le_mul_of_nonneg_left hδ_le hM_pos.le
          _ = ε / 3 := by field_simp
          _ < ε := by linarith
      have hsum := hdiff.add hxb
      simpa only [sub_add_cancel, zero_add] using hsum
    exact tendsto_nhds_unique (hfForm_tendsto _ a b) (hlim.mono_left h𝒰_le)

end MicrostateLift

/-! ### Section 4: WOT-Ultralimit of UCP Maps and Multiplicative Domain -/

section WotUltralimitAndMultDomain

/-- **WOT-ultralimit compactness of ucp maps into a von Neumann algebra**: every family of ucp
maps `Φ : ι → A →CP N` converges pointwise in the weak operator topology along any ultrafilter `𝒰`
to a ucp map `Ψ : A →CP N`. -/
theorem exists_wot_ultralimit_ucp
    {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (N : VonNeumannAlgebra H) {ι : Type*} (𝒰 : Ultrafilter ι)
    (Φ : ι → A →CP N) (hΦ1 : ∀ i, Φ i 1 = 1) :
    ∃ Ψ : A →CP N, Ψ 1 = 1 ∧
      ∀ (a : A) (u v : H), Tendsto (fun i ↦ ⟪u, (Φ i a : H →L[ℂ] H) v⟫_ℂ)
        (𝒰 : Filter ι) (nhds ⟪u, (Ψ a : H →L[ℂ] H) v⟫_ℂ) := by
  have hΦ_norm (i : ι) (a : A) : ‖(Φ i a : H →L[ℂ] H)‖ ≤ ‖a‖ := by
    have hcontr : (Φ i).IsContractive := by
      rw [CompletelyPositiveMap.isContractive_iff_map_one_le_one, hΦ1 i]
    exact hcontr a
  let fForm (a : A) (u v : H) (i : ι) : ℂ := ⟪u, (Φ i a : H →L[ℂ] H) v⟫_ℂ
  have hfForm_tendsto (a : A) (u v : H) :
      Tendsto (fForm a u v) (𝒰 : Filter ι) (nhds (limUnder (𝒰 : Filter ι) (fForm a u v))) := by
    refine ultrafilter_exists_limit_complex 𝒰 (fForm a u v) (R := ‖a‖ * ‖u‖ * ‖v‖)
      (Eventually.of_forall fun i ↦ ?_)
    calc ‖⟪u, (Φ i a : H →L[ℂ] H) v⟫_ℂ‖
        ≤ ‖u‖ * ‖(Φ i a : H →L[ℂ] H) v‖ := norm_inner_le_norm u _
      _ ≤ ‖u‖ * (‖(Φ i a : H →L[ℂ] H)‖ * ‖v‖) :=
          mul_le_mul_of_nonneg_left ((Φ i a : H →L[ℂ] H).le_opNorm v) (norm_nonneg u)
      _ ≤ ‖u‖ * (‖a‖ * ‖v‖) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (hΦ_norm i a) (norm_nonneg v)) (norm_nonneg u)
      _ = ‖a‖ * ‖u‖ * ‖v‖ := by ring
  let L (a : A) (u v : H) : ℂ := limUnder (𝒰 : Filter ι) (fForm a u v)
  have hL_bound (a : A) (u v : H) : ‖L a u v‖ ≤ ‖a‖ * ‖u‖ * ‖v‖ := by
    have hnorm := (continuous_norm.tendsto _).comp (hfForm_tendsto a u v)
    refine le_of_tendsto hnorm (Eventually.of_forall fun i ↦ ?_)
    calc ‖⟪u, (Φ i a : H →L[ℂ] H) v⟫_ℂ‖
        ≤ ‖u‖ * ‖(Φ i a : H →L[ℂ] H) v‖ := norm_inner_le_norm u _
      _ ≤ ‖u‖ * (‖(Φ i a : H →L[ℂ] H)‖ * ‖v‖) :=
          mul_le_mul_of_nonneg_left ((Φ i a : H →L[ℂ] H).le_opNorm v) (norm_nonneg u)
      _ ≤ ‖u‖ * (‖a‖ * ‖v‖) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (hΦ_norm i a) (norm_nonneg v)) (norm_nonneg u)
      _ = ‖a‖ * ‖u‖ * ‖v‖ := by ring
  have hL_add_left (a : A) (u₁ u₂ v : H) : L a (u₁ + u₂) v = L a u₁ v + L a u₂ v := by
    have heq : fForm a (u₁ + u₂) v = fun i ↦ fForm a u₁ v i + fForm a u₂ v i := by
      ext i; exact inner_add_left u₁ u₂ _
    have h1 : Tendsto (fun i ↦ fForm a u₁ v i + fForm a u₂ v i) (𝒰 : Filter ι)
        (nhds (L a (u₁ + u₂) v)) := by
      rw [← heq]; exact hfForm_tendsto a (u₁ + u₂) v
    exact tendsto_nhds_unique h1 ((hfForm_tendsto a u₁ v).add (hfForm_tendsto a u₂ v))
  have hL_smul_left (a : A) (c : ℂ) (u v : H) : L a (c • u) v = starRingEnd ℂ c * L a u v := by
    have heq : fForm a (c • u) v = fun i ↦ starRingEnd ℂ c * fForm a u v i := by
      ext i; exact inner_smul_left u _ c
    have h1 : Tendsto (fun i ↦ starRingEnd ℂ c * fForm a u v i) (𝒰 : Filter ι)
        (nhds (L a (c • u) v)) := by
      rw [← heq]; exact hfForm_tendsto a (c • u) v
    exact tendsto_nhds_unique h1 (tendsto_const_nhds.mul (hfForm_tendsto a u v))
  have hL_add_right (a : A) (u v₁ v₂ : H) : L a u (v₁ + v₂) = L a u v₁ + L a u v₂ := by
    have heq : fForm a u (v₁ + v₂) = fun i ↦ fForm a u v₁ i + fForm a u v₂ i := by
      ext i; simp only [fForm, map_add, inner_add_right]
    have h1 : Tendsto (fun i ↦ fForm a u v₁ i + fForm a u v₂ i) (𝒰 : Filter ι)
        (nhds (L a u (v₁ + v₂))) := by
      rw [← heq]; exact hfForm_tendsto a u (v₁ + v₂)
    exact tendsto_nhds_unique h1 ((hfForm_tendsto a u v₁).add (hfForm_tendsto a u v₂))
  have hL_smul_right (a : A) (c : ℂ) (u v : H) : L a u (c • v) = c * L a u v := by
    have heq : fForm a u (c • v) = fun i ↦ c * fForm a u v i := by
      ext i; simp only [fForm, map_smul, inner_smul_right]
    have h1 : Tendsto (fun i ↦ c * fForm a u v i) (𝒰 : Filter ι) (nhds (L a u (c • v))) := by
      rw [← heq]; exact hfForm_tendsto a u (c • v)
    exact tendsto_nhds_unique h1 (tendsto_const_nhds.mul (hfForm_tendsto a u v))
  have hL_add_op (a₁ a₂ : A) (u v : H) : L (a₁ + a₂) u v = L a₁ u v + L a₂ u v := by
    have heq : fForm (a₁ + a₂) u v = fun i ↦ fForm a₁ u v i + fForm a₂ u v i := by
      ext i
      change ⟪u, ((Φ i) (a₁ + a₂) : H →L[ℂ] H) v⟫_ℂ = _
      rw [map_add]
      change ⟪u, ((Φ i a₁ : H →L[ℂ] H) + (Φ i a₂ : H →L[ℂ] H)) v⟫_ℂ = _
      rw [add_apply, inner_add_right]
    have h1 : Tendsto (fun i ↦ fForm a₁ u v i + fForm a₂ u v i) (𝒰 : Filter ι)
        (nhds (L (a₁ + a₂) u v)) := by
      rw [← heq]; exact hfForm_tendsto (a₁ + a₂) u v
    exact tendsto_nhds_unique h1 ((hfForm_tendsto a₁ u v).add (hfForm_tendsto a₂ u v))
  have hL_smul_op (c : ℂ) (a : A) (u v : H) : L (c • a) u v = c * L a u v := by
    have heq : fForm (c • a) u v = fun i ↦ c * fForm a u v i := by
      ext i
      change ⟪u, ((Φ i) (c • a) : H →L[ℂ] H) v⟫_ℂ = _
      rw [map_smul]
      change ⟪u, (c • (Φ i a : H →L[ℂ] H)) v⟫_ℂ = _
      rw [smul_apply, inner_smul_right]
    have h1 : Tendsto (fun i ↦ c * fForm a u v i) (𝒰 : Filter ι) (nhds (L (c • a) u v)) := by
      rw [← heq]; exact hfForm_tendsto (c • a) u v
    exact tendsto_nhds_unique h1 (tendsto_const_nhds.mul (hfForm_tendsto a u v))
  let rieszFun (a : A) (v : H) : H →L[ℂ] ℂ :=
    LinearMap.mkContinuous
      { toFun := fun u ↦ starRingEnd ℂ (L a u v)
        map_add' := fun u₁ u₂ ↦ by rw [hL_add_left, map_add]
        map_smul' := fun c u ↦ by simp [hL_smul_left] }
      (‖a‖ * ‖v‖) fun u ↦ by
        change ‖starRingEnd ℂ (L a u v)‖ ≤ ‖a‖ * ‖v‖ * ‖u‖
        rw [RCLike.norm_conj]
        calc ‖L a u v‖ ≤ ‖a‖ * ‖u‖ * ‖v‖ := hL_bound a u v
          _ = ‖a‖ * ‖v‖ * ‖u‖ := by ring
  let rieszVec (a : A) (v : H) : H := (InnerProductSpace.toDual ℂ H).symm (rieszFun a v)
  have hriesz_inner (a : A) (u v : H) : ⟪u, rieszVec a v⟫_ℂ = L a u v := by
    have h1 : ⟪rieszVec a v, u⟫_ℂ = starRingEnd ℂ (L a u v) := by
      simp [rieszVec, rieszFun]
    calc ⟪u, rieszVec a v⟫_ℂ = starRingEnd ℂ ⟪rieszVec a v, u⟫_ℂ := (inner_conj_symm _ _).symm
      _ = L a u v := by rw [h1]; simp
  let Ψ_op (a : A) : H →L[ℂ] H :=
    LinearMap.mkContinuous
      { toFun := rieszVec a
        map_add' := fun v₁ v₂ ↦ ext_inner_left ℂ fun u ↦ by
          rw [inner_add_right, hriesz_inner, hriesz_inner, hriesz_inner, hL_add_right]
        map_smul' := fun c v ↦ ext_inner_left ℂ fun u ↦ by
          simp only [RingHom.id_apply, inner_smul_right, hriesz_inner, hL_smul_right] }
      ‖a‖ fun v ↦ by
        change ‖(InnerProductSpace.toDual ℂ H).symm (rieszFun a v)‖ ≤ ‖a‖ * ‖v‖
        rw [LinearIsometryEquiv.norm_map]
        exact LinearMap.mkContinuous_norm_le _ (by positivity) _
  have hΨ_op_inner (a : A) (u v : H) : ⟪u, Ψ_op a v⟫_ℂ = L a u v := hriesz_inner a u v
  have hΨ_op_mem (a : A) : Ψ_op a ∈ N := by
    rw [← N.commutant_commutant, VonNeumannAlgebra.mem_commutant_iff]
    intro x' hx'
    ext v
    refine ext_inner_left ℂ fun u ↦ ?_
    change ⟪u, x' (Ψ_op a v)⟫_ℂ = ⟪u, Ψ_op a (x' v)⟫_ℂ
    rw [← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint,
      hΨ_op_inner, hΨ_op_inner]
    have heq : fForm a ((star x') u) v = fForm a u (x' v) := by
      ext i
      simp only [fForm]
      have hcomm := VonNeumannAlgebra.mem_commutant_iff.mp hx' (Φ i a).1 (Φ i a).2
      calc ⟪(star x') u, (Φ i a).1 v⟫_ℂ
          = ⟪u, x' ((Φ i a).1 v)⟫_ℂ := by
              rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]
        _ = ⟪u, (Φ i a).1 (x' v)⟫_ℂ := by
              rw [show x' ((Φ i a).1 v) = (Φ i a).1 (x' v) from
                congrArg (fun T : H →L[ℂ] H ↦ T v) hcomm.symm]
    have h1 : Tendsto (fForm a u (x' v)) (𝒰 : Filter ι) (nhds (L a ((star x') u) v)) := by
      rw [← heq]; exact hfForm_tendsto a ((star x') u) v
    exact tendsto_nhds_unique h1 (hfForm_tendsto a u (x' v))
  let Ψ : A →CP N :=
    { toLinearMap :=
        { toFun := fun a ↦ ⟨Ψ_op a, hΨ_op_mem a⟩
          map_add' := fun a₁ a₂ ↦ Subtype.ext <| by
            ext v; refine ext_inner_left ℂ fun u ↦ ?_
            change ⟪u, Ψ_op (a₁ + a₂) v⟫_ℂ = ⟪u, (Ψ_op a₁ + Ψ_op a₂) v⟫_ℂ
            rw [add_apply, inner_add_right, hΨ_op_inner, hΨ_op_inner, hΨ_op_inner, hL_add_op]
          map_smul' := fun c a ↦ Subtype.ext <| by
            ext v; refine ext_inner_left ℂ fun u ↦ ?_
            change ⟪u, Ψ_op (c • a) v⟫_ℂ = ⟪u, (c • Ψ_op a) v⟫_ℂ
            rw [smul_apply, inner_smul_right, hΨ_op_inner, hΨ_op_inner, hL_smul_op] }
      map_cstarMatrix_nonneg' := fun m M hM ↦ by
        rw [CStarMatrix.nonneg_iff_forall_sum_nonneg]
        intro y
        let S_op : N := ∑ p : Fin m, ∑ q : Fin m,
          star (y p) * ⟨Ψ_op (M p q), hΨ_op_mem (M p q)⟩ * y q
        change (0 : H →L[ℂ] H) ≤ S_op.1
        refine VonNeumannAlgebra.nonneg_of_forall_inner_nonneg fun v ↦ ?_
        have hval : ⟪v, S_op.1 v⟫_ℂ =
            ∑ p : Fin m, ∑ q : Fin m, L (M p q) ((y p).1 v) ((y q).1 v) := by
          have hS : S_op.1 = ∑ p : Fin m, ∑ q : Fin m,
              (star (y p) * ⟨Ψ_op (M p q), hΨ_op_mem (M p q)⟩ * y q : N).1 := by
            rw [coe_finset_sum_vna]
            exact Finset.sum_congr rfl fun p _ ↦ coe_finset_sum_vna N _ _
          rw [hS, FunLike.coe_sum, Finset.sum_apply, inner_sum]
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          rw [FunLike.coe_sum, Finset.sum_apply, inner_sum]
          refine Finset.sum_congr rfl fun q _ ↦ ?_
          change ⟪v, (star (y p).1) (Ψ_op (M p q) ((y q).1 v))⟫_ℂ = _
          rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
          exact hΨ_op_inner (M p q) ((y p).1 v) ((y q).1 v)
        rw [hval]
        have hlim : Tendsto (fun i : ι ↦
            ∑ p : Fin m, ∑ q : Fin m, fForm (M p q) ((y p).1 v) ((y q).1 v) i)
            (𝒰 : Filter ι)
            (nhds (∑ p : Fin m, ∑ q : Fin m, L (M p q) ((y p).1 v) ((y q).1 v))) :=
          tendsto_finset_sum_complex fun p _ ↦
            tendsto_finset_sum_complex fun q _ ↦ hfForm_tendsto (M p q) ((y p).1 v) ((y q).1 v)
        have hnonneg_i (i : ι) : (0 : ℂ) ≤
            ∑ p : Fin m, ∑ q : Fin m, fForm (M p q) ((y p).1 v) ((y q).1 v) i := by
          have hcp_i := (Φ i).map_cstarMatrix_nonneg' m M hM
          let S_i : N := ∑ p : Fin m, ∑ q : Fin m, star (y p) * Φ i (M p q) * y q
          have hop_nn : (0 : H →L[ℂ] H) ≤ S_i.1 :=
            (CStarMatrix.nonneg_iff_forall_sum_nonneg.mp hcp_i) y
          have hinner_nn := VonNeumannAlgebra.inner_nonneg_of_nonneg hop_nn v
          have hrew : ⟪v, S_i.1 v⟫_ℂ =
              ∑ p : Fin m, ∑ q : Fin m, fForm (M p q) ((y p).1 v) ((y q).1 v) i := by
            have hS : S_i.1 = ∑ p : Fin m, ∑ q : Fin m,
                (star (y p) * Φ i (M p q) * y q : N).1 := by
              rw [coe_finset_sum_vna]
              exact Finset.sum_congr rfl fun p _ ↦ coe_finset_sum_vna N _ _
            rw [hS, FunLike.coe_sum, Finset.sum_apply, inner_sum]
            refine Finset.sum_congr rfl fun p _ ↦ ?_
            rw [FunLike.coe_sum, Finset.sum_apply, inner_sum]
            refine Finset.sum_congr rfl fun q _ ↦ ?_
            change ⟪v, (star (y p).1) ((Φ i (M p q)).1 ((y q).1 v))⟫_ℂ = _
            rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
          rwa [← hrew]
        exact isClosed_complex_nonneg.mem_of_tendsto hlim (Eventually.of_forall hnonneg_i) }
  refine ⟨Ψ, ?_, fun a u v ↦ ?_⟩
  · refine Subtype.ext <| by
      ext v; refine ext_inner_left ℂ fun u ↦ ?_
      change ⟪u, Ψ_op 1 v⟫_ℂ = ⟪u, v⟫_ℂ
      rw [hΨ_op_inner]
      have heq : fForm 1 u v = fun _ ↦ ⟪u, v⟫_ℂ := by
        ext i; simp [fForm, hΦ1 i]
      exact tendsto_nhds_unique (hfForm_tendsto 1 u v) (by rw [heq]; exact tendsto_const_nhds)
  · change Tendsto (fForm a u v) (𝒰 : Filter ι) (nhds ⟪u, Ψ_op a v⟫_ℂ)
    rw [hΨ_op_inner]
    exact hfForm_tendsto a u v

private lemma ucp_mult_domain_left {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (Φ : (H →L[ℂ] H) →CP (H →L[ℂ] H)) (hΦ1 : Φ 1 = 1)
    {u : H →L[ℂ] H} (hu : Φ (star u * u) = star (Φ u) * Φ u) (y : H →L[ℂ] H) :
    Φ (star u * y) = star (Φ u) * Φ y := by
  have hstar (z : H →L[ℂ] H) : Φ (star z) = star (Φ z) :=
    LinearMap.map_star_of_cstarMatrix_fin_two Φ.toLinearMap
      (fun M hM ↦ Φ.map_cstarMatrix_nonneg' 2 M hM) z
  let D (a b : H →L[ℂ] H) : H →L[ℂ] H := Φ (star a * b) - star (Φ a) * Φ b
  have hD_nn (a : H →L[ℂ] H) : 0 ≤ D a a :=
    sub_nonneg.mpr (CompletelyPositiveMap.star_map_mul_map_le Φ hΦ1 a)
  have hD_uu : D u u = 0 := sub_eq_zero.mpr hu
  have hD_symm : D y u = star (D u y) := by
    simp only [D, star_sub, star_mul, star_star, ← hstar]
  refine sub_eq_zero.mp (VonNeumannAlgebra.eq_zero_of_forall_inner_self_eq_zero fun v ↦ ?_)
  by_contra hne
  let z : ℂ := ⟪v, D u y v⟫_ℂ
  let r : ℝ := (⟪v, D y y v⟫_ℂ).re
  have hz_ne : z ≠ 0 := hne
  have hnorm_pos : 0 < ‖z‖ ^ 2 := by positivity
  let t : ℝ := -((|r| + 1) / (‖z‖ ^ 2))
  let c : ℂ := (t : ℂ) * z
  have hpos := VonNeumannAlgebra.inner_nonneg_of_nonneg (hD_nn (c • u + y)) v
  have hre_nn : 0 ≤ (⟪v, D (c • u + y) (c • u + y) v⟫_ℂ).re := (Complex.nonneg_iff.mp hpos).1
  have hexp : D (c • u + y) (c • u + y) =
      (starRingEnd ℂ c * c) • D u u + (starRingEnd ℂ c) • D u y + c • D y u + D y y := by
    have hL : Φ (star (c • u + y) * (c • u + y)) =
        (starRingEnd ℂ c * c) • Φ (star u * u) + (starRingEnd ℂ c) • Φ (star u * y) +
          c • Φ (star y * u) + Φ (star y * y) := by
      have hmul : star (c • u + y) * (c • u + y) =
          (starRingEnd ℂ c * c) • (star u * u) + (starRingEnd ℂ c) • (star u * y) +
            c • (star y * u) + star y * y := by
        simp only [star_add, star_smul, add_mul, mul_add, smul_mul_assoc, mul_smul_comm,
          smul_add, smul_smul, starRingEnd_apply]
        rw [mul_comm c (star c)]
        abel
      rw [hmul, map_add, map_add, map_add, map_smul, map_smul, map_smul]
    have hR : star (Φ (c • u + y)) * Φ (c • u + y) =
        (starRingEnd ℂ c * c) • (star (Φ u) * Φ u) + (starRingEnd ℂ c) • (star (Φ u) * Φ y) +
          c • (star (Φ y) * Φ u) + star (Φ y) * Φ y := by
      rw [map_add, map_smul]
      simp only [star_add, star_smul, add_mul, mul_add, smul_mul_assoc, mul_smul_comm,
        smul_add, smul_smul, starRingEnd_apply]
      rw [mul_comm c (star c)]
      abel
    simp only [D, hL, hR, smul_sub]
    abel
  have hinner_exp : ⟪v, D (c • u + y) (c • u + y) v⟫_ℂ =
      starRingEnd ℂ c * z + c * starRingEnd ℂ z + ⟪v, D y y v⟫_ℂ := by
    rw [hexp, hD_uu, smul_zero, zero_add]
    simp only [add_apply, smul_apply, inner_add_right, inner_smul_right]
    have hconj : ⟪v, D y u v⟫_ℂ = starRingEnd ℂ z := by
      rw [hD_symm, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right,
        inner_conj_symm]
    rw [hconj]
  have hcalc : (starRingEnd ℂ c * z + c * starRingEnd ℂ z + ⟪v, D y y v⟫_ℂ).re =
      -2 * (|r| + 1) + r := by
    have hz_mul : z * starRingEnd ℂ z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have hcz : starRingEnd ℂ c * z = ((t * ‖z‖ ^ 2 : ℝ) : ℂ) := by
      dsimp only [c]
      rw [map_mul, Complex.conj_ofReal, mul_assoc, mul_comm (starRingEnd ℂ z) z, hz_mul,
        Complex.ofReal_mul]
    have hcz2 : c * starRingEnd ℂ z = ((t * ‖z‖ ^ 2 : ℝ) : ℂ) := by
      dsimp only [c]
      rw [mul_assoc, hz_mul, Complex.ofReal_mul]
    rw [hcz, hcz2]
    simp only [Complex.add_re, Complex.ofReal_re, r]
    have hcancel : t * ‖z‖ ^ 2 = -(|r| + 1) := by
      dsimp only [t]
      rw [neg_mul, div_mul_cancel₀ _ hnorm_pos.ne']
    linarith
  rw [hinner_exp, hcalc] at hre_nn
  linarith [le_abs_self r, abs_nonneg r]

/-- **Multiplicative domain on $C^*(\mathbb{F}_\infty)$**: if a ucp map `Φ : B(H) →CP N` fixes
every unitary generator `π(freeGroupGen n)` of a representation `π : FullFreeGroupCStar → B(H)`,
then `Φ(π(a)) = π(a)` for all `a : FullFreeGroupCStar`. -/
theorem ucp_eq_on_fullFreeGroupCStar_of_eq_on_gens
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (π : FullFreeGroupCStar →⋆ₐ[ℂ] (H →L[ℂ] H))
    (N : VonNeumannAlgebra H)
    (Φ : (H →L[ℂ] H) →CP N) (hΦ1 : Φ 1 = 1)
    (hgens : ∀ n : ℕ, (Φ (π (freeGroupGen n : FullFreeGroupCStar)) : H →L[ℂ] H) =
      π (freeGroupGen n : FullFreeGroupCStar)) :
    ∀ a : FullFreeGroupCStar, (Φ (π a) : H →L[ℂ] H) = π a := by
  let Φ₀ : (H →L[ℂ] H) →CP (H →L[ℂ] H) :=
    (CompletelyPositiveMap.ofNonUnitalStarAlgHom
      N.toStarSubalgebra.subtype.toNonUnitalStarAlgHom).comp Φ
  have hΦ₀_apply (T : H →L[ℂ] H) : Φ₀ T = (Φ T : H →L[ℂ] H) := rfl
  have hΦ₀1 : Φ₀ 1 = 1 := by rw [hΦ₀_apply, hΦ1]; rfl
  have hΦ₀_star (T : H →L[ℂ] H) : Φ₀ (star T) = star (Φ₀ T) :=
    LinearMap.map_star_of_cstarMatrix_fin_two Φ₀.toLinearMap
      (fun M hM ↦ Φ₀.map_cstarMatrix_nonneg' 2 M hM) T
  let S : StarSubalgebra ℂ FullFreeGroupCStar :=
    { carrier := {a : FullFreeGroupCStar |
        Φ₀ (π a) = π a ∧
        (∀ y : H →L[ℂ] H, Φ₀ (π a * y) = π a * Φ₀ y) ∧
        (∀ y : H →L[ℂ] H, Φ₀ (π (star a) * y) = π (star a) * Φ₀ y)}
      mul_mem' := fun {a b} ha hb ↦ by
        refine ⟨?_, fun y ↦ ?_, fun y ↦ ?_⟩
        · rw [map_mul π, ha.2.1 (π b), hb.1]
        · rw [map_mul π, mul_assoc, ha.2.1 (π b * y), hb.2.1 y, mul_assoc]
        · rw [star_mul, map_mul π, mul_assoc, hb.2.2 (π (star a) * y), ha.2.2 y, mul_assoc]
      one_mem' := ⟨by rw [map_one, hΦ₀1], fun y ↦ by rw [map_one, one_mul, one_mul],
        fun y ↦ by rw [star_one, map_one, one_mul, one_mul]⟩
      add_mem' := fun {a b} ha hb ↦ by
        refine ⟨?_, fun y ↦ ?_, fun y ↦ ?_⟩
        · rw [map_add, map_add, ha.1, hb.1]
        · rw [map_add, add_mul, map_add, ha.2.1 y, hb.2.1 y, add_mul]
        · rw [star_add, map_add, add_mul, map_add, ha.2.2 y, hb.2.2 y, add_mul]
      zero_mem' := ⟨by rw [map_zero, map_zero],
        fun y ↦ by rw [map_zero, zero_mul, map_zero, zero_mul],
        fun y ↦ by rw [star_zero, map_zero, zero_mul, map_zero, zero_mul]⟩
      algebraMap_mem' := fun c ↦ by
        have hπc : π (algebraMap ℂ FullFreeGroupCStar c) = c • (1 : H →L[ℂ] H) := by
          rw [Algebra.algebraMap_eq_smul_one, map_smul, map_one]
        have hπsc : π (star (algebraMap ℂ FullFreeGroupCStar c)) =
            (starRingEnd ℂ c) • (1 : H →L[ℂ] H) := by
          rw [map_star, hπc, star_smul, star_one]; rfl
        refine ⟨by rw [hπc, map_smul, hΦ₀1],
          fun y ↦ by rw [hπc, smul_mul_assoc, one_mul, map_smul, smul_mul_assoc, one_mul],
          fun y ↦ by rw [hπsc, smul_mul_assoc, one_mul, map_smul, smul_mul_assoc, one_mul]⟩
      star_mem' := fun {a} ha ↦ by
        refine ⟨?_, ha.2.2, fun y ↦ by rw [star_star]; exact ha.2.1 y⟩
        rw [map_star, hΦ₀_star, ha.1] }
  have hgen_mem (n : ℕ) : (freeGroupGen n : FullFreeGroupCStar) ∈ S := by
    let u : H →L[ℂ] H := π (freeGroupGen n : FullFreeGroupCStar)
    have hu_fix : Φ₀ u = u := hgens n
    have hu_unit := Unitary.mem_iff.mp (freeGroupGen n).2
    have hu_mul1 : star u * u = 1 := by
      change star (π (freeGroupGen n : FullFreeGroupCStar)) *
        π (freeGroupGen n : FullFreeGroupCStar) = 1
      rw [← map_star, ← map_mul, hu_unit.1, map_one]
    have hu_mul2 : u * star u = 1 := by
      change π (freeGroupGen n : FullFreeGroupCStar) *
        star (π (freeGroupGen n : FullFreeGroupCStar)) = 1
      rw [← map_star, ← map_mul, hu_unit.2, map_one]
    have hleft_star : ∀ y, Φ₀ (star u * y) = star u * Φ₀ y := fun y ↦ by
      have h1 := ucp_mult_domain_left Φ₀ hΦ₀1 (u := u)
        (by rw [hu_mul1, hΦ₀1, hu_fix, hu_mul1]) y
      rwa [hu_fix] at h1
    have hleft : ∀ y, Φ₀ (u * y) = u * Φ₀ y := fun y ↦ by
      have h1 := ucp_mult_domain_left Φ₀ hΦ₀1 (u := star u)
        (by rw [star_star, hu_mul2, hΦ₀1, hΦ₀_star, hu_fix, star_star, hu_mul2]) y
      simpa [star_star, hΦ₀_star, hu_fix] using h1
    exact ⟨hu_fix, hleft, fun y ↦ by rw [map_star]; exact hleft_star y⟩
  have hadj_le : StarAlgebra.adjoin ℂ
      (Set.range fun n : ℕ ↦ (freeGroupGen n : FullFreeGroupCStar)) ≤ S :=
    StarAlgebra.adjoin_le (S := S) (by rintro _ ⟨n, rfl⟩; exact hgen_mem n)
  have heq_on : Set.EqOn (fun a ↦ Φ₀ (π a)) π
      (StarAlgebra.adjoin ℂ (Set.range fun n : ℕ ↦ (freeGroupGen n : FullFreeGroupCStar)) :
        Set FullFreeGroupCStar) := fun a ha ↦ (hadj_le ha).1
  intro a
  exact congrFun (Continuous.ext_on dense_adjoin_freeGroupGen
    (Φ₀.continuous.comp (map_continuous π)) (map_continuous π) heq_on) a

end WotUltralimitAndMultDomain

end CStarAlgebra

