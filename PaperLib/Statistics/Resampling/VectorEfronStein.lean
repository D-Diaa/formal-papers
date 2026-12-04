/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.InformationTheory.Hamming
public import Mathlib.MeasureTheory.SpecificCodomains.WithLp
public import TauCeti.Probability.Distributions.Uniform.Finite

import PaperLib.Statistics.Resampling.Jackknife
import TauCeti.MeasureTheory.Constructions.Pi

/-!
# Vector Efron–Stein Inequality and Block Resampling

Formalizes the vector-valued Efron–Stein inequality in finite-dimensional real inner-product spaces
(single-coordinate replacement, symmetric independent-copy, and Euclidean-space forms), disjoint
block-partition product measure isomorphisms, the block-resampling vector Efron–Stein inequality,
contiguous uniform coordinate blocks, and equality vs. strict-inequality sharpness witnesses under
standard Lean axioms.

## Main definitions

- `PaperLib.ProbabilityTheory.blockUpdate`: block coordinate replacement `x[B ↦ y]` on
  `Fin n → β`.
- `PaperLib.ProbabilityTheory.blockPartitionMeasurableEquiv`: measurable product isomorphism
  `(Fin n → β) ≃ᵐ ∀ m : Fin M, (B m → β)` induced by a disjoint partition covering `Fin n`.
- `PaperLib.ProbabilityTheory.uniformBlocks`: contiguous uniform block partition of `Fin n` into
  `⌈(n : ℝ) / k⌉₊` blocks of cardinality at most `k`.
- `PaperLib.ProbabilityTheory.boolLinearVecStat`,
  `PaperLib.ProbabilityTheory.boolInteractionVecStat`: additive and bilinear vector statistics on
  `Fin 2 → Bool` into `EuclideanSpace ℝ (Fin 2)`.

## Main results

- `PaperLib.ProbabilityTheory.integrable_norm_sub_update_sq_prod`,
  `PaperLib.ProbabilityTheory.integral_norm_sub_integral_sq_pi_le`,
  `PaperLib.ProbabilityTheory.vector_efronStein_pi`: vector Efron–Stein inequality in a
  finite-dimensional real inner-product space over `Measure.pi μ`.
- `PaperLib.ProbabilityTheory.integrable_norm_sub_update_copy_sq_prod`,
  `PaperLib.ProbabilityTheory.integral_norm_sub_update_copy_sq_eq`,
  `PaperLib.ProbabilityTheory.integral_norm_sub_integral_sq_pi_le_copy`,
  `PaperLib.ProbabilityTheory.vector_efronStein_pi_copy`: symmetric independent-copy replacement
  identities and vector Efron–Stein inequality on `(Measure.pi μ).prod (Measure.pi μ)`.
- `PaperLib.ProbabilityTheory.integral_norm_sub_integral_sq_pi_le_euclideanSpace`,
  `PaperLib.ProbabilityTheory.vector_efronStein_pi_euclideanSpace`,
  `PaperLib.ProbabilityTheory.integral_norm_sub_integral_sq_pi_le_copy_euclideanSpace`:
  specializations to `EuclideanSpace ℝ (Fin d)`.
- `PaperLib.ProbabilityTheory.hammingDist_blockUpdate_le_card`,
  `PaperLib.ProbabilityTheory.measurable_blockUpdate`,
  `PaperLib.ProbabilityTheory.measurePreserving_blockPartitionMeasurableEquiv`,
  `PaperLib.ProbabilityTheory.integrable_norm_sub_blockUpdate_sq_prod`,
  `PaperLib.ProbabilityTheory.integral_norm_sub_integral_sq_le_blockUpdate`: Hamming bound,
  measurability, measure-preserving block product isomorphism, and block-resampling vector
  Efron–Stein inequality.
- `PaperLib.ProbabilityTheory.nat_add_sub_one_div_eq_ceil_div`,
  `PaperLib.ProbabilityTheory.pairwise_disjoint_uniformBlocks`,
  `PaperLib.ProbabilityTheory.biUnion_uniformBlocks`,
  `PaperLib.ProbabilityTheory.card_uniformBlocks_le`,
  `PaperLib.ProbabilityTheory.nonempty_uniformBlocks`: partition and cardinality properties of
  `uniformBlocks`.
- `PaperLib.ProbabilityTheory.integral_norm_sub_integral_sq_boolLinearVecStat_eq`,
  `PaperLib.ProbabilityTheory.integral_norm_sub_integral_sq_boolInteractionVecStat_lt`:
  non-vacuous equality and strict-inequality sharpness witnesses on `Fin 2 → Bool`.

## References

- B. Efron and C. Stein, *The Jackknife Estimate of Variance*, Annals of Statistics 9 (1981),
  586–596, doi:10.1214/aos/1176345462.
- J. M. Steele, *An Efron-Stein Inequality for Nonsymmetric Statistics*, Annals of Statistics 14
  (1986), 753–758, doi:10.1214/aos/1176349952.
- S. Boucheron, G. Lugosi, and P. Massart, *Concentration Inequalities: A Nonasymptotic Theory of
  Independence*, Oxford University Press, 2013, doi:10.1093/acprof:oso/9780199535255.001.0001,
  ISBN 978-0-19-953525-5.

## Tags

Efron-Stein inequality, concentration inequality, vector-valued statistics, block resampling,
product measure
-/

public section

open Filter MeasureTheory Finset ProbabilityTheory
open scoped ENNReal NNReal ProbabilityTheory RealInnerProductSpace

namespace PaperLib.ProbabilityTheory

/-! ### Vector Efron–Stein inequality on finite product probability spaces -/

section VectorEfronStein

private lemma integral_comp_measurePreserving {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁]
    [MeasurableSpace Ω₂] {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂} {φ : Ω₁ → Ω₂}
    (hφ : MeasurePreserving φ μ₁ μ₂) {g : Ω₂ → ℝ} (hg : AEStronglyMeasurable g μ₂) :
    ∫ x, g (φ x) ∂μ₁ = ∫ y, g y ∂μ₂ := by
  rw [← hφ.map_eq, integral_map hφ.aemeasurable (hφ.map_eq.symm ▸ hg)]

private lemma measurable_inner_const {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] (v : E) : Measurable (fun u : E ↦ ⟪v, u⟫) :=
  (innerSL ℝ v).continuous.measurable

private lemma memLp_inner_const {Ω E : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (v : E) {f : Ω → E} (hL : MemLp f 2 ν) :
    MemLp (fun x ↦ ⟪v, f x⟫) 2 ν :=
  (innerSL ℝ v).comp_memLp' hL

private lemma parseval_norm_sub_sq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {d : ℕ} (b : OrthonormalBasis (Fin d) ℝ E) (u v : E) :
    ‖u - v‖ ^ 2 = ∑ k, (⟪b k, u⟫ - ⟪b k, v⟫) ^ 2 := by
  rw [← b.sum_sq_inner_right]
  exact sum_congr rfl fun k _ ↦ by rw [inner_sub_right]

private lemma measurePreserving_prod_eval {ι : Type*} [Fintype ι] {α : ι → Type*}
    [∀ i, MeasurableSpace (α i)] (μ : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (μ i)]
    (i : ι) :
    MeasurePreserving (Prod.map (id : (∀ j, α j) → ∀ j, α j) (Function.eval i))
      ((Measure.pi μ).prod (Measure.pi μ)) ((Measure.pi μ).prod (μ i)) :=
  (MeasurePreserving.id (Measure.pi μ)).prod (measurePreserving_eval μ i)

variable {ι : Type*} [Fintype ι] {α : ι → Type*} [∀ i, MeasurableSpace (α i)]
  (μ : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (μ i)]
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- For `f ∈ L²(Measure.pi μ; E)` into a finite-dimensional real inner-product space `E`, the
paired squared-norm replacement difference `(x, y) ↦ ‖f x - f (Function.update x i y)‖ ^ 2` is
integrable on `(Measure.pi μ).prod (μ i)`. -/
theorem integrable_norm_sub_update_sq_prod [DecidableEq ι] {f : (∀ i, α i) → E}
    (hL : MemLp f 2 (Measure.pi μ)) (i : ι) :
    Integrable (fun p : (∀ j, α j) × α i ↦ ‖f p.1 - f (Function.update p.1 i p.2)‖ ^ 2)
      ((Measure.pi μ).prod (μ i)) := by
  let b := stdOrthonormalBasis ℝ E
  have hparseval : (fun p : (∀ j, α j) × α i ↦ ‖f p.1 - f (Function.update p.1 i p.2)‖ ^ 2) =
      fun p ↦ ∑ k, (⟪b k, f p.1⟫ - ⟪b k, f (Function.update p.1 i p.2)⟫) ^ 2 := by
    ext p
    exact parseval_norm_sub_sq b _ _
  rw [hparseval]
  exact integrable_finsetSum univ fun k _ ↦
    integrable_sq_sub_update_prod μ (memLp_inner_const (b k) hL) i

/-- Integrability of the independent-copy replacement squared norm
`(x, x') ↦ ‖f x - f (Function.update x i (x' i))‖ ^ 2` on `(Measure.pi μ).prod (Measure.pi μ)`. -/
theorem integrable_norm_sub_update_copy_sq_prod [DecidableEq ι] {f : (∀ i, α i) → E}
    (hL : MemLp f 2 (Measure.pi μ)) (i : ι) :
    Integrable (fun q : (∀ j, α j) × (∀ j, α j) ↦
        ‖f q.1 - f (Function.update q.1 i (q.2 i))‖ ^ 2)
      ((Measure.pi μ).prod (Measure.pi μ)) :=
  (measurePreserving_prod_eval μ i).integrable_comp_of_integrable
    (integrable_norm_sub_update_sq_prod μ hL i)

/-- Expected squared norm under independent-copy coordinate replacement equals expected squared
norm under single-coordinate replacement. -/
theorem integral_norm_sub_update_copy_sq_eq [DecidableEq ι] {f : (∀ i, α i) → E}
    (hL : MemLp f 2 (Measure.pi μ)) (i : ι) :
    ∫ q : (∀ j, α j) × (∀ j, α j),
        ‖f q.1 - f (Function.update q.1 i (q.2 i))‖ ^ 2 ∂((Measure.pi μ).prod (Measure.pi μ)) =
      ∫ p : (∀ j, α j) × α i,
        ‖f p.1 - f (Function.update p.1 i p.2)‖ ^ 2 ∂((Measure.pi μ).prod (μ i)) :=
  integral_comp_measurePreserving (measurePreserving_prod_eval μ i)
    (g := fun p : (∀ j, α j) × α i ↦ ‖f p.1 - f (Function.update p.1 i p.2)‖ ^ 2)
    (integrable_norm_sub_update_sq_prod μ hL i).1

section BorelVectorEfronStein
variable [MeasurableSpace E] [BorelSpace E]

/-- **Vector Efron–Stein inequality** (`integral_norm_sub_integral_sq_pi_le`): for a measurable
square-integrable map `f : (∀ i, α i) → E` into a finite-dimensional real inner-product space `E`
under a product probability measure `Measure.pi μ`, the expected squared norm around the Bochner
mean is at most half the sum of expected squared coordinate-replacement norm differences. -/
theorem integral_norm_sub_integral_sq_pi_le [DecidableEq ι] {f : (∀ i, α i) → E}
    (hf : Measurable f) (hL : MemLp f 2 (Measure.pi μ)) :
    ∫ x, ‖f x - ∫ y, f y ∂Measure.pi μ‖ ^ 2 ∂Measure.pi μ ≤
      (2 : ℝ)⁻¹ * ∑ i : ι, ∫ p : (∀ j, α j) × α i,
        ‖f p.1 - f (Function.update p.1 i p.2)‖ ^ 2 ∂((Measure.pi μ).prod (μ i)) := by
  let b := stdOrthonormalBasis ℝ E
  let fk : Fin (Module.finrank ℝ E) → (∀ i, α i) → ℝ := fun k x ↦ ⟪b k, f x⟫
  have hfk_meas : ∀ k, Measurable (fk k) := fun k ↦ (measurable_inner_const (b k)).comp hf
  have hfk_Lp : ∀ k, MemLp (fk k) 2 (Measure.pi μ) := fun k ↦ memLp_inner_const (b k) hL
  have hf_int : Integrable f (Measure.pi μ) := hL.integrable one_le_two
  have hmean_k : ∀ k, ∫ y, fk k y ∂Measure.pi μ = ⟪b k, ∫ y, f y ∂Measure.pi μ⟫ := fun k ↦
    integral_inner hf_int (b k)
  -- Step 1: Decompose the LHS centered squared norm into the sum of coordinate variances.
  have hlhs_pt : (fun x ↦ ‖f x - ∫ y, f y ∂Measure.pi μ‖ ^ 2) =
      fun x ↦ ∑ k, (fk k x - ∫ y, fk k y ∂Measure.pi μ) ^ 2 := by
    ext x
    rw [parseval_norm_sub_sq b]
    exact sum_congr rfl fun k _ ↦ by rw [hmean_k k]
  have hlhs_int : ∀ k, Integrable (fun x ↦ (fk k x - ∫ y, fk k y ∂Measure.pi μ) ^ 2)
      (Measure.pi μ) := fun k ↦ ((hfk_Lp k).sub (memLp_const _)).integrable_sq
  have hlhs : ∫ x, ‖f x - ∫ y, f y ∂Measure.pi μ‖ ^ 2 ∂Measure.pi μ =
      ∑ k, Var[fk k; Measure.pi μ] := by
    rw [hlhs_pt, integral_finsetSum univ fun k _ ↦ hlhs_int k]
    exact sum_congr rfl fun k _ ↦ (variance_eq_integral (hfk_meas k).aemeasurable).symm
  -- Step 2: Apply the scalar Efron–Stein inequality to each coordinate projection `fk k`.
  have hcoord_es : ∀ k, Var[fk k; Measure.pi μ] ≤
      (2 : ℝ)⁻¹ * ∑ i : ι, ∫ p : (∀ j, α j) × α i,
        (fk k p.1 - fk k (Function.update p.1 i p.2)) ^ 2 ∂((Measure.pi μ).prod (μ i)) := fun k ↦ by
    refine (variance_pi_le_sum_integral_variance_update μ (hfk_meas k) (hfk_Lp k)).trans_eq ?_
    simp_rw [integral_variance_update_eq_half_integral_sq_sub μ (hfk_Lp k), ← mul_sum]
    have hprod_eq : ∀ i : ι, ∫ x, ∫ y, (fk k x - fk k (Function.update x i y)) ^ 2 ∂μ i
        ∂Measure.pi μ = ∫ p : (∀ j, α j) × α i,
          (fk k p.1 - fk k (Function.update p.1 i p.2)) ^ 2 ∂((Measure.pi μ).prod (μ i)) :=
      fun i ↦ (integral_prod _ (integrable_sq_sub_update_prod μ (hfk_Lp k) i)).symm
    simp_rw [hprod_eq]
    ring
  -- Step 3: Recombine the coordinate sums via Parseval's identity on the RHS.
  have hrhs : ∑ k, ((2 : ℝ)⁻¹ * ∑ i : ι, ∫ p : (∀ j, α j) × α i,
        (fk k p.1 - fk k (Function.update p.1 i p.2)) ^ 2 ∂((Measure.pi μ).prod (μ i))) =
      (2 : ℝ)⁻¹ * ∑ i : ι, ∫ p : (∀ j, α j) × α i,
        ‖f p.1 - f (Function.update p.1 i p.2)‖ ^ 2 ∂((Measure.pi μ).prod (μ i)) := by
    rw [← mul_sum, sum_comm]
    congr 1
    refine sum_congr rfl fun i _ ↦ ?_
    rw [← integral_finsetSum univ fun k _ ↦ integrable_sq_sub_update_prod μ (hfk_Lp k) i]
    refine integral_congr_ae (Eventually.of_forall fun p ↦ ?_)
    exact (parseval_norm_sub_sq b _ _).symm
  rw [hlhs, ← hrhs]
  exact sum_le_sum fun k _ ↦ hcoord_es k

/-- **Vector Efron–Stein inequality** (`vector_efronStein_pi`), stated without requiring a
`[DecidableEq ι]` typeclass on the index set `ι` by using `Classical.decEq ι` on the coordinate
updates. -/
theorem vector_efronStein_pi {f : (∀ i, α i) → E} (hf : Measurable f)
    (hL : MemLp f 2 (Measure.pi μ)) :
    ∫ x, ‖f x - ∫ y, f y ∂Measure.pi μ‖ ^ 2 ∂Measure.pi μ ≤
      (2 : ℝ)⁻¹ * ∑ i : ι, ∫ p : (∀ j, α j) × α i,
        ‖f p.1 - f (@Function.update ι α (Classical.decEq ι) p.1 i p.2)‖ ^ 2
          ∂((Measure.pi μ).prod (μ i)) := by
  let _ : DecidableEq ι := Classical.decEq ι
  exact integral_norm_sub_integral_sq_pi_le μ hf hL

/-- **Symmetric independent-copy Vector Efron–Stein inequality**: replacing coordinate `i` of `x`
with `x' i` from an independent copy `x' ∼ Measure.pi μ`. -/
theorem integral_norm_sub_integral_sq_pi_le_copy [DecidableEq ι] {f : (∀ i, α i) → E}
    (hf : Measurable f) (hL : MemLp f 2 (Measure.pi μ)) :
    ∫ x, ‖f x - ∫ y, f y ∂Measure.pi μ‖ ^ 2 ∂Measure.pi μ ≤
      (2 : ℝ)⁻¹ * ∑ i : ι, ∫ q : (∀ j, α j) × (∀ j, α j),
        ‖f q.1 - f (Function.update q.1 i (q.2 i))‖ ^ 2 ∂((Measure.pi μ).prod (Measure.pi μ)) := by
  simp_rw [integral_norm_sub_update_copy_sq_eq μ hL]
  exact integral_norm_sub_integral_sq_pi_le μ hf hL

/-- **Symmetric independent-copy Vector Efron–Stein inequality** (`vector_efronStein_pi_copy`),
stated without requiring a `[DecidableEq ι]` typeclass on `ι`. -/
theorem vector_efronStein_pi_copy {f : (∀ i, α i) → E} (hf : Measurable f)
    (hL : MemLp f 2 (Measure.pi μ)) :
    ∫ x, ‖f x - ∫ y, f y ∂Measure.pi μ‖ ^ 2 ∂Measure.pi μ ≤
      (2 : ℝ)⁻¹ * ∑ i : ι, ∫ q : (∀ j, α j) × (∀ j, α j),
        ‖f q.1 - f (@Function.update ι α (Classical.decEq ι) q.1 i (q.2 i))‖ ^ 2
          ∂((Measure.pi μ).prod (Measure.pi μ)) := by
  let _ : DecidableEq ι := Classical.decEq ι
  exact integral_norm_sub_integral_sq_pi_le_copy μ hf hL

end BorelVectorEfronStein

/-- Specialization of the vector Efron–Stein inequality to `EuclideanSpace ℝ (Fin d)`. -/
theorem integral_norm_sub_integral_sq_pi_le_euclideanSpace [DecidableEq ι] {d : ℕ}
    {f : (∀ i, α i) → EuclideanSpace ℝ (Fin d)} (hf : Measurable f)
    (hL : MemLp f 2 (Measure.pi μ)) :
    ∫ x, ‖f x - ∫ y, f y ∂Measure.pi μ‖ ^ 2 ∂Measure.pi μ ≤
      (2 : ℝ)⁻¹ * ∑ i : ι, ∫ p : (∀ j, α j) × α i,
        ‖f p.1 - f (Function.update p.1 i p.2)‖ ^ 2 ∂((Measure.pi μ).prod (μ i)) :=
  integral_norm_sub_integral_sq_pi_le μ hf hL

/-- Specialization of `vector_efronStein_pi` (without `[DecidableEq ι]`) to
`EuclideanSpace ℝ (Fin d)`. -/
theorem vector_efronStein_pi_euclideanSpace {d : ℕ}
    {f : (∀ i, α i) → EuclideanSpace ℝ (Fin d)} (hf : Measurable f)
    (hL : MemLp f 2 (Measure.pi μ)) :
    ∫ x, ‖f x - ∫ y, f y ∂Measure.pi μ‖ ^ 2 ∂Measure.pi μ ≤
      (2 : ℝ)⁻¹ * ∑ i : ι, ∫ p : (∀ j, α j) × α i,
        ‖f p.1 - f (@Function.update ι α (Classical.decEq ι) p.1 i p.2)‖ ^ 2
          ∂((Measure.pi μ).prod (μ i)) :=
  vector_efronStein_pi μ hf hL

/-- Specialization of the independent-copy vector Efron–Stein inequality to
`EuclideanSpace ℝ (Fin d)`. -/
theorem integral_norm_sub_integral_sq_pi_le_copy_euclideanSpace [DecidableEq ι] {d : ℕ}
    {f : (∀ i, α i) → EuclideanSpace ℝ (Fin d)} (hf : Measurable f)
    (hL : MemLp f 2 (Measure.pi μ)) :
    ∫ x, ‖f x - ∫ y, f y ∂Measure.pi μ‖ ^ 2 ∂Measure.pi μ ≤
      (2 : ℝ)⁻¹ * ∑ i : ι, ∫ q : (∀ j, α j) × (∀ j, α j),
        ‖f q.1 - f (Function.update q.1 i (q.2 i))‖ ^ 2 ∂((Measure.pi μ).prod (Measure.pi μ)) :=
  integral_norm_sub_integral_sq_pi_le_copy μ hf hL

end VectorEfronStein

/-! ### Disjoint-block partitions, block coordinate replacement, and block Efron–Stein -/

section BlockResampling

section BlockUpdateDefs
variable {n : ℕ} {β : Type*}

/-- Block coordinate replacement `x[B ↦ y]` on `Fin n → β`: replaces coordinates `j ∈ B` with
`y ⟨j, hj⟩` and leaves coordinates `j ∉ B` equal to `x j`. -/
@[expose] def blockUpdate (B : Finset (Fin n)) (x : Fin n → β) (y : B → β) (j : Fin n) : β :=
  if hj : j ∈ B then y ⟨j, hj⟩ else x j

/-- Definitional equality for `blockUpdate`. -/
theorem blockUpdate_def (B : Finset (Fin n)) (x : Fin n → β) (y : B → β) :
    blockUpdate B x y = fun j ↦ if hj : j ∈ B then y ⟨j, hj⟩ else x j := rfl

/-- Pointwise evaluation of `blockUpdate`. -/
theorem blockUpdate_apply (B : Finset (Fin n)) (x : Fin n → β) (y : B → β) (j : Fin n) :
    blockUpdate B x y j = if hj : j ∈ B then y ⟨j, hj⟩ else x j := rfl

@[simp] theorem blockUpdate_of_mem {B : Finset (Fin n)} (x : Fin n → β) (y : B → β) {j : Fin n}
    (hj : j ∈ B) : blockUpdate B x y j = y ⟨j, hj⟩ :=
  dite_eq_left hj

@[simp] theorem blockUpdate_of_notMem {B : Finset (Fin n)} (x : Fin n → β) (y : B → β) {j : Fin n}
    (hj : j ∉ B) : blockUpdate B x y j = x j :=
  dite_eq_right hj

@[simp, grind =] theorem blockUpdate_empty (x : Fin n → β) (y : (∅ : Finset (Fin n)) → β) :
    blockUpdate ∅ x y = x := by
  ext j; simp

@[simp, grind =] theorem blockUpdate_restrict (B : Finset (Fin n)) (x : Fin n → β) :
    blockUpdate B x (B.restrict x) = x := by
  ext j; by_cases hj : j ∈ B <;> simp [hj]

@[simp, grind =] theorem restrict_blockUpdate (B : Finset (Fin n)) (x : Fin n → β) (y : B → β) :
    B.restrict (blockUpdate B x y) = y := by
  ext ⟨j, hj⟩; simp [hj]

/-- Replacing coordinates on a block `B : Finset (Fin n)` changes at most `B.card` coordinates in
Hamming distance. -/
theorem hammingDist_blockUpdate_le_card [DecidableEq β] (B : Finset (Fin n)) (x : Fin n → β)
    (y : B → β) : hammingDist x (blockUpdate B x y) ≤ B.card := by
  classical
  refine card_le_card fun j hj ↦ ?_
  rw [mem_filter] at hj
  by_contra hjB
  exact hj.2 (by rw [blockUpdate_of_notMem x y hjB])

/-- Block coordinate replacement `(x, y) ↦ blockUpdate B x y` is jointly measurable with respect to
the product `σ`-algebra. -/
@[fun_prop] theorem measurable_blockUpdate [MeasurableSpace β] (B : Finset (Fin n)) :
    Measurable (fun p : (Fin n → β) × (B → β) ↦ blockUpdate B p.1 p.2) := by
  refine Measurable.of_eval fun j ↦ ?_
  by_cases hj : j ∈ B
  · simp_rw [blockUpdate_of_mem _ _ hj]
    exact (measurable_pi_apply (⟨j, hj⟩ : B)).comp measurable_snd
  · simp_rw [blockUpdate_of_notMem _ _ hj]
    exact (measurable_pi_apply j).comp measurable_fst

end BlockUpdateDefs

section BlockPartition

variable {n M : ℕ} {β : Type*}

private lemma existsUnique_mem_block (B : Fin M → Finset (Fin n))
    (hdisj : Pairwise fun m₁ m₂ ↦ Disjoint (B m₁) (B m₂)) (hcov : univ.biUnion B = univ)
    (j : Fin n) : ∃! m : Fin M, j ∈ B m := by
  have hj : j ∈ univ.biUnion B := by rw [hcov]; exact mem_univ j
  obtain ⟨m, _, hjm⟩ := mem_biUnion.mp hj
  refine ⟨m, hjm, fun m' hjm' ↦ ?_⟩
  by_contra hne
  exact Finset.disjoint_left.mp (hdisj (Ne.symm hne)) hjm hjm'

/-- Measurable isomorphism `(Fin n → β) ≃ᵐ ∀ m : Fin M, (B m → β)` induced by a pairwise disjoint
partition `B : Fin M → Finset (Fin n)` covering `Finset.univ`. -/
noncomputable def blockPartitionMeasurableEquiv [MeasurableSpace β] (B : Fin M → Finset (Fin n))
    (hdisj : Pairwise fun m₁ m₂ ↦ Disjoint (B m₁) (B m₂)) (hcov : univ.biUnion B = univ) :
    (Fin n → β) ≃ᵐ ∀ m : Fin M, (B m → β) where
  toFun x m i := x i.1
  invFun z j :=
    let hm := existsUnique_mem_block B hdisj hcov j
    z hm.choose ⟨j, hm.choose_spec.1⟩
  left_inv x := by ext j; rfl
  right_inv z := by
    ext m ⟨j, hj⟩
    dsimp only
    have hm_eq : (existsUnique_mem_block B hdisj hcov j).choose = m :=
      ((existsUnique_mem_block B hdisj hcov j).choose_spec.2 m hj).symm
    cases hm_eq
    rfl
  measurable_toFun :=
    Measurable.of_eval fun m ↦ Measurable.of_eval fun i ↦ measurable_pi_apply i.1
  measurable_invFun :=
    Measurable.of_eval fun j ↦
      let hm := existsUnique_mem_block B hdisj hcov j
      (measurable_pi_apply (⟨j, hm.choose_spec.1⟩ : B hm.choose)).comp
        (measurable_pi_apply hm.choose)

@[simp] theorem blockPartitionMeasurableEquiv_apply [MeasurableSpace β]
    (B : Fin M → Finset (Fin n)) (hdisj : Pairwise fun m₁ m₂ ↦ Disjoint (B m₁) (B m₂))
    (hcov : univ.biUnion B = univ) (x : Fin n → β) (m : Fin M) (i : B m) :
    blockPartitionMeasurableEquiv B hdisj hcov x m i = x i.1 := by rfl

/-- Inverse evaluation of `blockPartitionMeasurableEquiv` on an index `j ∈ B m`. -/
theorem blockPartitionMeasurableEquiv_symm_apply_of_mem [MeasurableSpace β]
    (B : Fin M → Finset (Fin n)) (hdisj : Pairwise fun m₁ m₂ ↦ Disjoint (B m₁) (B m₂))
    (hcov : univ.biUnion B = univ) (z : ∀ m : Fin M, (B m → β)) {m : Fin M} {j : Fin n}
    (hj : j ∈ B m) : (blockPartitionMeasurableEquiv B hdisj hcov).symm z j = z m ⟨j, hj⟩ := by
  let e := blockPartitionMeasurableEquiv (β := β) B hdisj hcov
  have h1 := blockPartitionMeasurableEquiv_apply B hdisj hcov (e.symm z) m ⟨j, hj⟩
  rw [e.apply_symm_apply] at h1
  exact h1.symm

/-- `blockPartitionMeasurableEquiv` is measure-preserving from the homogeneous product measure
`Measure.pi (fun _ : Fin n ↦ ν)` to the block product measure
`Measure.pi (fun m : Fin M ↦ Measure.pi (fun _ : B m ↦ ν))`. -/
theorem measurePreserving_blockPartitionMeasurableEquiv [MeasurableSpace β] (ν : Measure β)
    [SigmaFinite ν] (B : Fin M → Finset (Fin n))
    (hdisj : Pairwise fun m₁ m₂ ↦ Disjoint (B m₁) (B m₂)) (hcov : univ.biUnion B = univ) :
    MeasurePreserving (blockPartitionMeasurableEquiv (β := β) B hdisj hcov)
      (Measure.pi fun _ : Fin n ↦ ν)
      (Measure.pi fun m : Fin M ↦ Measure.pi fun _ : B m ↦ ν) := by
  let σ : ((m : Fin M) × B m) ≃ Fin n :=
    Equiv.ofBijective (fun p ↦ p.2.1)
      ⟨fun ⟨m₁, j₁, hj₁⟩ ⟨m₂, j₂, hj₂⟩ h ↦ by
        dsimp only at h
        subst h
        have hm : m₁ = m₂ := by
          by_contra hne
          exact Finset.disjoint_left.mp (hdisj hne) hj₁ hj₂
        subst hm
        rfl,
       fun j ↦
        let hm := existsUnique_mem_block B hdisj hcov j
        ⟨⟨hm.choose, ⟨j, hm.choose_spec.1⟩⟩, rfl⟩⟩
  have mp₁ : MeasurePreserving
      (MeasurableEquiv.piCongrLeft (fun _ : Fin n ↦ β) σ).symm
      (Measure.pi fun _ : Fin n ↦ ν)
      (Measure.pi fun _ : (m : Fin M) × B m ↦ ν) :=
    (measurePreserving_piCongrLeft (fun _ : Fin n ↦ ν) σ).symm _
  have mp₂ : MeasurePreserving (MeasurableEquiv.piCurry fun (m : Fin M) (_ : B m) ↦ β)
      (Measure.pi fun _ : (m : Fin M) × B m ↦ ν)
      (Measure.pi fun m : Fin M ↦ Measure.pi fun _ : B m ↦ ν) :=
    TauCeti.measurePreserving_piCurry fun (m : Fin M) (_ : B m) ↦ ν
  have hfun : (MeasurableEquiv.piCurry fun (m : Fin M) (_ : B m) ↦ β) ∘
      (MeasurableEquiv.piCongrLeft (fun _ : Fin n ↦ β) σ).symm =
      ⇑(blockPartitionMeasurableEquiv (β := β) B hdisj hcov) := by
    ext x m i
    rw [blockPartitionMeasurableEquiv_apply]
    exact Equiv.piCongrLeft_symm_apply (fun _ : Fin n ↦ β) σ x ⟨m, i⟩
  simpa only [hfun] using mp₂.comp mp₁

private lemma blockPartitionMeasurableEquiv_symm_update [MeasurableSpace β]
    (B : Fin M → Finset (Fin n)) (hdisj : Pairwise fun m₁ m₂ ↦ Disjoint (B m₁) (B m₂))
    (hcov : univ.biUnion B = univ) (x : Fin n → β) (m : Fin M) (y : B m → β) :
    (blockPartitionMeasurableEquiv (β := β) B hdisj hcov).symm
        (Function.update (blockPartitionMeasurableEquiv (β := β) B hdisj hcov x) m y) =
      blockUpdate (B m) x y := by
  let e := blockPartitionMeasurableEquiv (β := β) B hdisj hcov
  apply e.injective
  rw [e.apply_symm_apply]
  ext l ⟨j, hj⟩
  rw [blockPartitionMeasurableEquiv_apply]
  rcases eq_or_ne l m with rfl | hlm
  · simp [hj]
  · have hj_not : j ∉ B m := Finset.disjoint_left.mp (hdisj hlm) hj
    rw [Function.update_of_ne hlm, blockUpdate_of_notMem x y hj_not,
      blockPartitionMeasurableEquiv_apply]

private lemma measurePreserving_blockPartition_prod [MeasurableSpace β] (ν : Measure β)
    [IsProbabilityMeasure ν] (B : Fin M → Finset (Fin n))
    (hdisj : Pairwise fun m₁ m₂ ↦ Disjoint (B m₁) (B m₂)) (hcov : univ.biUnion B = univ)
    (m : Fin M) :
    MeasurePreserving
      (Prod.map (blockPartitionMeasurableEquiv (β := β) B hdisj hcov) (id : (B m → β) → B m → β))
      ((Measure.pi fun _ : Fin n ↦ ν).prod (Measure.pi fun _ : B m ↦ ν))
      ((Measure.pi fun l : Fin M ↦ Measure.pi fun _ : B l ↦ ν).prod
        (Measure.pi fun _ : B m ↦ ν)) :=
  (measurePreserving_blockPartitionMeasurableEquiv ν B hdisj hcov).prod (MeasurePreserving.id _)

private lemma norm_sub_blockPartition_update_sq [MeasurableSpace β]
    (B : Fin M → Finset (Fin n)) (hdisj : Pairwise fun m₁ m₂ ↦ Disjoint (B m₁) (B m₂))
    (hcov : univ.biUnion B = univ) {E : Type*} [NormedAddCommGroup E]
    (f : (Fin n → β) → E) (m : Fin M) (p : (Fin n → β) × (B m → β)) :
    ‖f ((blockPartitionMeasurableEquiv (β := β) B hdisj hcov).symm
          (blockPartitionMeasurableEquiv (β := β) B hdisj hcov p.1)) -
        f ((blockPartitionMeasurableEquiv (β := β) B hdisj hcov).symm
          (Function.update (blockPartitionMeasurableEquiv (β := β) B hdisj hcov p.1) m p.2))‖ ^ 2 =
      ‖f p.1 - f (blockUpdate (B m) p.1 p.2)‖ ^ 2 := by
  let e := blockPartitionMeasurableEquiv (β := β) B hdisj hcov
  rw [e.symm_apply_apply, blockPartitionMeasurableEquiv_symm_update B hdisj hcov p.1 m p.2]

/-- Integrability of `(x, y) ↦ ‖f x - f (blockUpdate (B m) x y)‖ ^ 2` under
`(Measure.pi (fun _ : Fin n ↦ ν)).prod (Measure.pi (fun _ : B m ↦ ν))` for any partition `B` and
`f ∈ L²`. -/
theorem integrable_norm_sub_blockUpdate_sq_prod [MeasurableSpace β] (ν : Measure β)
    [IsProbabilityMeasure ν] (B : Fin M → Finset (Fin n))
    (hdisj : Pairwise fun m₁ m₂ ↦ Disjoint (B m₁) (B m₂)) (hcov : univ.biUnion B = univ)
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {f : (Fin n → β) → E} (hL : MemLp f 2 (Measure.pi fun _ : Fin n ↦ ν)) (m : Fin M) :
    Integrable (fun p : (Fin n → β) × (B m → β) ↦ ‖f p.1 - f (blockUpdate (B m) p.1 p.2)‖ ^ 2)
      ((Measure.pi fun _ : Fin n ↦ ν).prod (Measure.pi fun _ : B m ↦ ν)) := by
  let e := blockPartitionMeasurableEquiv (β := β) B hdisj hcov
  have mpe := measurePreserving_blockPartitionMeasurableEquiv ν B hdisj hcov
  have hg_Lp : MemLp (fun z ↦ f (e.symm z)) 2
      (Measure.pi fun l : Fin M ↦ Measure.pi fun _ : B l ↦ ν) :=
    hL.comp_measurePreserving (mpe.symm e)
  have hg_prod := integrable_norm_sub_update_sq_prod
    (fun l : Fin M ↦ Measure.pi fun _ : B l ↦ ν) hg_Lp m
  have hcomp :=
    (measurePreserving_blockPartition_prod ν B hdisj hcov m).integrable_comp_of_integrable hg_prod
  exact hcomp.congr (Eventually.of_forall fun p ↦
    norm_sub_blockPartition_update_sq B hdisj hcov f m p)

/-- **Block-Resampling Vector Efron–Stein Inequality**: for a disjoint block partition `B` covering
`Fin n` and measurable `f ∈ L²(Measure.pi (fun _ : Fin n ↦ ν); E)`, the expected squared norm
around the mean is bounded by half the sum over blocks `m` of expected squared block-replacement
norm differences. -/
theorem integral_norm_sub_integral_sq_le_blockUpdate [MeasurableSpace β] (ν : Measure β)
    [IsProbabilityMeasure ν] (B : Fin M → Finset (Fin n))
    (hdisj : Pairwise fun m₁ m₂ ↦ Disjoint (B m₁) (B m₂)) (hcov : univ.biUnion B = univ)
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {f : (Fin n → β) → E} (hf : Measurable f)
    (hL : MemLp f 2 (Measure.pi fun _ : Fin n ↦ ν)) :
    ∫ x, ‖f x - ∫ y, f y ∂Measure.pi (fun _ : Fin n ↦ ν)‖ ^ 2
        ∂Measure.pi (fun _ : Fin n ↦ ν) ≤
      (2 : ℝ)⁻¹ * ∑ m : Fin M, ∫ p : (Fin n → β) × (B m → β),
        ‖f p.1 - f (blockUpdate (B m) p.1 p.2)‖ ^ 2
          ∂((Measure.pi fun _ : Fin n ↦ ν).prod (Measure.pi fun _ : B m ↦ ν)) := by
  set P := Measure.pi (fun _ : Fin n ↦ ν)
  let Q := Measure.pi (fun l : Fin M ↦ Measure.pi fun _ : B l ↦ ν)
  let e := blockPartitionMeasurableEquiv (β := β) B hdisj hcov
  have mpe : MeasurePreserving e P Q :=
    measurePreserving_blockPartitionMeasurableEquiv ν B hdisj hcov
  let g : (∀ l : Fin M, (B l → β)) → E := fun z ↦ f (e.symm z)
  have hg_meas : Measurable g := hf.comp e.symm.measurable
  have hg_Lp : MemLp g 2 Q := hL.comp_measurePreserving (mpe.symm e)
  -- Step 1: Transport the LHS centered variance along the block-partition isomorphism `e`.
  have hmean : ∫ z, g z ∂Q = ∫ y, f y ∂P :=
    (mpe.symm e).integral_comp e.symm.measurableEmbedding f
  have hlhs : ∫ x, ‖f x - ∫ y, f y ∂P‖ ^ 2 ∂P = ∫ z, ‖g z - ∫ w, g w ∂Q‖ ^ 2 ∂Q := by
    rw [hmean]
    exact (mpe.symm e).integral_comp e.symm.measurableEmbedding
      (fun x ↦ ‖f x - ∫ y, f y ∂P‖ ^ 2) |>.symm
  -- Step 2: Identify each block-replacement integral on `P × ν^{⊗ B_m}` with `Q × ν^{⊗ B_m}`.
  have hrhs : ∀ m : Fin M,
      ∫ p : (Fin n → β) × (B m → β), ‖f p.1 - f (blockUpdate (B m) p.1 p.2)‖ ^ 2
          ∂(P.prod (Measure.pi fun _ : B m ↦ ν)) =
        ∫ q : (∀ l : Fin M, (B l → β)) × (B m → β),
          ‖g q.1 - g (Function.update q.1 m q.2)‖ ^ 2
            ∂(Q.prod (Measure.pi fun _ : B m ↦ ν)) := fun m ↦ by
    have hg_prod := integrable_norm_sub_update_sq_prod
      (fun l : Fin M ↦ Measure.pi fun _ : B l ↦ ν) hg_Lp m
    rw [← integral_comp_measurePreserving (measurePreserving_blockPartition_prod ν B hdisj hcov m)
      (g := fun q : (∀ l : Fin M, (B l → β)) × (B m → β) ↦
        ‖g q.1 - g (Function.update q.1 m q.2)‖ ^ 2) hg_prod.1]
    refine integral_congr_ae (Eventually.of_forall fun p ↦ ?_)
    exact (norm_sub_blockPartition_update_sq B hdisj hcov f m p).symm
  -- Step 3: Apply the coordinatewise vector Efron–Stein inequality to `g` over `Q`.
  rw [hlhs]
  simp_rw [hrhs]
  exact integral_norm_sub_integral_sq_pi_le (fun l : Fin M ↦ Measure.pi fun _ : B l ↦ ν)
    hg_meas hg_Lp

end BlockPartition

section UniformBlocks

/-- Contiguous uniform block partition of `Fin n` with target block size `k`: block `m` consists of
all indices `j : Fin n` with `j.val / k = m.val`. -/
def uniformBlocks (n k : ℕ) (m : Fin ((n + k - 1) / k)) : Finset (Fin n) :=
  univ.filter fun j : Fin n ↦ j.val / k = m.val

/-- Definitional equality for `uniformBlocks`. -/
theorem uniformBlocks_def (n k : ℕ) (m : Fin ((n + k - 1) / k)) :
    uniformBlocks n k m = univ.filter fun j : Fin n ↦ j.val / k = m.val := by rfl

@[simp] theorem mem_uniformBlocks_iff {n k : ℕ} {m : Fin ((n + k - 1) / k)} {j : Fin n} :
    j ∈ uniformBlocks n k m ↔ j.val / k = m.val := by
  simp [uniformBlocks]

/-- For `0 < k`, the uniform block count `(n + k - 1) / k` equals `⌈(n : ℝ) / k⌉₊`. -/
theorem nat_add_sub_one_div_eq_ceil_div (n : ℕ) {k : ℕ} (hk : 0 < k) :
    (n + k - 1) / k = Nat.ceil ((n : ℝ) / k) := by
  have hkR : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  apply le_antisymm
  · rw [Nat.div_le_iff_le_mul_add_pred hk, mul_comm]
    have hceil : (n : ℝ) / k ≤ Nat.ceil ((n : ℝ) / k) := Nat.le_ceil _
    have hn : (n : ℝ) ≤ (Nat.ceil ((n : ℝ) / k) : ℝ) * k := (div_le_iff₀ hkR).mp hceil
    have hn_nat : n ≤ Nat.ceil ((n : ℝ) / k) * k := by exact_mod_cast hn
    omega
  · rw [Nat.ceil_le, div_le_iff₀ hkR]
    have hdiv : n ≤ ((n + k - 1) / k) * k := by
      have hmod := Nat.div_add_mod (n + k - 1) k
      have hlt := Nat.mod_lt (n + k - 1) hk
      rw [mul_comm] at hmod
      omega
    exact_mod_cast hdiv

/-- The contiguous blocks `uniformBlocks n k` are pairwise disjoint for every `n, k : ℕ`. -/
theorem pairwise_disjoint_uniformBlocks (n k : ℕ) :
    Pairwise fun m₁ m₂ : Fin ((n + k - 1) / k) ↦
      Disjoint (uniformBlocks n k m₁) (uniformBlocks n k m₂) := by
  intro m₁ m₂ hne
  rw [Finset.disjoint_left]
  intro j hj₁ hj₂
  rw [mem_uniformBlocks_iff] at hj₁ hj₂
  exact hne (Fin.ext (hj₁.symm.trans hj₂))

/-- For `0 < k`, the contiguous blocks `uniformBlocks n k` cover `Finset.univ : Finset (Fin n)`. -/
theorem biUnion_uniformBlocks (n : ℕ) {k : ℕ} (hk : 0 < k) :
    univ.biUnion (uniformBlocks n k) = univ := by
  ext j
  simp only [mem_biUnion, mem_univ, mem_uniformBlocks_iff, true_and, iff_true]
  have hj_lt : j.val / k < (n + k - 1) / k := by
    have heq : n + k - 1 = (n - 1) + k := by have := j.isLt; omega
    rw [heq, Nat.add_div_right _ hk]
    exact Nat.lt_succ_of_le (Nat.div_le_div_right (Nat.le_sub_one_of_lt j.isLt))
  exact ⟨⟨j.val / k, hj_lt⟩, rfl⟩

/-- For `0 < k`, every block `uniformBlocks n k m` has cardinality at most `k`. -/
theorem card_uniformBlocks_le (n : ℕ) {k : ℕ} (hk : 0 < k) (m : Fin ((n + k - 1) / k)) :
    (uniformBlocks n k m).card ≤ k := by
  have hmaps : ∀ j ∈ uniformBlocks n k m, (⟨j.val % k, Nat.mod_lt j.val hk⟩ : Fin k) ∈ univ :=
    fun _ _ ↦ mem_univ _
  have hinj : Set.InjOn (fun j : Fin n ↦ (⟨j.val % k, Nat.mod_lt j.val hk⟩ : Fin k))
      (uniformBlocks n k m) := by
    intro j₁ hj₁ j₂ hj₂ heq
    rw [mem_coe, mem_uniformBlocks_iff] at hj₁ hj₂
    have hmod : j₁.val % k = j₂.val % k := Fin.mk.inj heq
    apply Fin.ext
    rw [← Nat.div_add_mod j₁.val k, ← Nat.div_add_mod j₂.val k, hj₁, hj₂, hmod]
  exact (Finset.card_le_card_of_injOn _ hmaps hinj).trans_eq (by simp)

/-- For `0 < n` and `0 < k`, every block `uniformBlocks n k m` is nonempty. -/
theorem nonempty_uniformBlocks {n k : ℕ} (hn : 0 < n) (hk : 0 < k)
    (m : Fin ((n + k - 1) / k)) : (uniformBlocks n k m).Nonempty := by
  have hm_lt : m.val < (n - 1) / k + 1 := by
    have heq : n + k - 1 = (n - 1) + k := by omega
    have hdiv : (n + k - 1) / k = (n - 1) / k + 1 := by
      rw [heq, Nat.add_div_right _ hk]
    omega
  have hmk_lt : m.val * k < n := by
    have hm_le : m.val ≤ (n - 1) / k := Nat.lt_succ_iff.mp hm_lt
    have hmul : m.val * k ≤ ((n - 1) / k) * k := Nat.mul_le_mul_right k hm_le
    have hle : ((n - 1) / k) * k ≤ n - 1 := Nat.div_mul_le_self (n - 1) k
    omega
  refine ⟨⟨m.val * k, hmk_lt⟩, ?_⟩
  rw [mem_uniformBlocks_iff]
  exact Nat.mul_div_left m.val hk

end UniformBlocks

end BlockResampling

/-! ### Equality and strict-inequality sharpness witnesses on `Fin 2 → Bool` -/

section SharpnessWitnesses

/-- Additive two-coordinate vector statistic `x ↦ (s(x 0) + s(x 1), s(x 0) - s(x 1))` from
`Fin 2 → Bool` into `EuclideanSpace ℝ (Fin 2)`, attaining exact equality in the vector Efron–Stein
inequality. -/
noncomputable def boolLinearVecStat (x : Fin 2 → Bool) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![(if x 0 then (1 : ℝ) else 0) + (if x 1 then 1 else 0),
    (if x 0 then 1 else 0) - (if x 1 then 1 else 0)]

/-- Definitional equality for `boolLinearVecStat`. -/
theorem boolLinearVecStat_def (x : Fin 2 → Bool) :
    boolLinearVecStat x =
      WithLp.toLp 2 ![(if x 0 then (1 : ℝ) else 0) + (if x 1 then 1 else 0),
        (if x 0 then 1 else 0) - (if x 1 then 1 else 0)] := by rfl

@[simp] theorem boolLinearVecStat_apply (x : Fin 2 → Bool) (k : Fin 2) :
    boolLinearVecStat x k =
      ![(if x 0 then (1 : ℝ) else 0) + (if x 1 then 1 else 0),
        (if x 0 then 1 else 0) - (if x 1 then 1 else 0)] k := by
  simp [boolLinearVecStat]

/-- Bilinear interaction vector statistic `x ↦ (s(x 0) * s(x 1), (1 - s(x 0)) * (1 - s(x 1)))` from
`Fin 2 → Bool` into `EuclideanSpace ℝ (Fin 2)`, exhibiting strict inequality in the vector
Efron–Stein bound (`3 / 8 < 1 / 2`). -/
noncomputable def boolInteractionVecStat (x : Fin 2 → Bool) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![(if x 0 then (1 : ℝ) else 0) * (if x 1 then 1 else 0),
    (1 - (if x 0 then 1 else 0)) * (1 - (if x 1 then 1 else 0))]

/-- Definitional equality for `boolInteractionVecStat`. -/
theorem boolInteractionVecStat_def (x : Fin 2 → Bool) :
    boolInteractionVecStat x =
      WithLp.toLp 2 ![(if x 0 then (1 : ℝ) else 0) * (if x 1 then 1 else 0),
        (1 - (if x 0 then 1 else 0)) * (1 - (if x 1 then 1 else 0))] := by rfl

@[simp] theorem boolInteractionVecStat_apply (x : Fin 2 → Bool) (k : Fin 2) :
    boolInteractionVecStat x k =
      ![(if x 0 then (1 : ℝ) else 0) * (if x 1 then 1 else 0),
        (1 - (if x 0 then 1 else 0)) * (1 - (if x 1 then 1 else 0))] k := by
  simp [boolInteractionVecStat]

private noncomputable abbrev boolUnif : Measure Bool :=
  Measure.uniformOfFinset (univ : Finset Bool)

private lemma boolUnif_real_singleton (b : Bool) : boolUnif.real {b} = 1 / 2 := by
  rw [measureReal_def, Measure.uniformOfFinset_apply_singleton]
  simp

private lemma boolPiTwo_real_singleton (x : Fin 2 → Bool) :
    (Measure.pi fun _ : Fin 2 ↦ boolUnif).real {x} = 1 / 4 := by
  rw [measureReal_def, Measure.pi_singleton, Fin.prod_univ_two,
    Measure.uniformOfFinset_apply_singleton, Measure.uniformOfFinset_apply_singleton]
  norm_num

private lemma boolPiTwo_prod_real_singleton (p : (Fin 2 → Bool) × Bool) :
    ((Measure.pi fun _ : Fin 2 ↦ boolUnif).prod boolUnif).real {p} = 1 / 8 := by
  rw [measureReal_def, ← Set.singleton_prod_singleton, Measure.prod_prod, ENNReal.toReal_mul,
    ← measureReal_def, ← measureReal_def, boolPiTwo_real_singleton, boolUnif_real_singleton]
  norm_num

private lemma integral_boolPiTwo_vec {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (g : (Fin 2 → Bool) → E) :
    ∫ x, g x ∂Measure.pi (fun _ : Fin 2 ↦ boolUnif) =
      (1 / 4 : ℝ) • ∑ x : Fin 2 → Bool, g x := by
  rw [integral_fintype (f := g) Integrable.of_finite]
  simp_rw [boolPiTwo_real_singleton, ← smul_sum]

private lemma integral_boolPiTwo_real (g : (Fin 2 → Bool) → ℝ) :
    ∫ x, g x ∂Measure.pi (fun _ : Fin 2 ↦ boolUnif) =
      (1 / 4 : ℝ) * ∑ x : Fin 2 → Bool, g x := by
  rw [integral_boolPiTwo_vec, smul_eq_mul]

private lemma integral_boolPiTwo_prod_real (g : (Fin 2 → Bool) × Bool → ℝ) :
    ∫ p, g p ∂((Measure.pi fun _ : Fin 2 ↦ boolUnif).prod boolUnif) =
      (1 / 8 : ℝ) * ∑ x : Fin 2 → Bool, ∑ y : Bool, g (x, y) := by
  rw [integral_fintype (f := g) Integrable.of_finite]
  simp_rw [boolPiTwo_prod_real_singleton, smul_eq_mul, ← mul_sum]
  rw [← Fintype.sum_prod_type']

private lemma sum_fin2_bool {M : Type*} [AddCommMonoid M] (g : (Fin 2 → Bool) → M) :
    ∑ x : Fin 2 → Bool, g x =
      g ![false, false] + g ![false, true] + g ![true, false] + g ![true, true] := by
  rw [← Equiv.sum_comp (piFinTwoEquiv fun _ : Fin 2 ↦ Bool).symm g, Fintype.sum_prod_type,
    Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool]
  have hPair : ∀ b₀ b₁ : Bool, (piFinTwoEquiv fun _ : Fin 2 ↦ Bool).symm (b₀, b₁) = ![b₀, b₁] := by
    intro b₀ b₁; ext j; fin_cases j <;> rfl
  simp only [hPair]
  abel

private lemma norm_sq_euclideanFin2 (u : EuclideanSpace ℝ (Fin 2)) :
    ‖u‖ ^ 2 = (u 0) ^ 2 + (u 1) ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (sum_nonneg fun _ _ ↦ sq_nonneg _), Fin.sum_univ_two]
  simp only [Real.norm_eq_abs, sq_abs]

/-- **Equality witness** for the vector Efron–Stein inequality: `boolLinearVecStat` has positive
centered dispersion `1` under `Measure.pi (fun _ : Fin 2 ↦ Measure.uniformOfFinset univ)` and
attains exact equality `LHS = 1 = RHS`. -/
theorem integral_norm_sub_integral_sq_boolLinearVecStat_eq :
    let ν : Measure Bool := Measure.uniformOfFinset univ
    let P := Measure.pi (fun _ : Fin 2 ↦ ν)
    Measurable boolLinearVecStat ∧ MemLp boolLinearVecStat 2 P ∧
      ∫ x, ‖boolLinearVecStat x - ∫ y, boolLinearVecStat y ∂P‖ ^ 2 ∂P = 1 ∧
      (2 : ℝ)⁻¹ * ∑ i : Fin 2, ∫ p : (Fin 2 → Bool) × Bool,
        ‖boolLinearVecStat p.1 - boolLinearVecStat (Function.update p.1 i p.2)‖ ^ 2
          ∂(P.prod ν) = 1 := by
  refine ⟨measurable_of_finite _, MemLp.of_discrete, ?_, ?_⟩
  · have hmean : ∀ k : Fin 2,
        (∫ y, boolLinearVecStat y ∂Measure.pi (fun _ : Fin 2 ↦ boolUnif)) k =
          if k = 0 then 1 else 0 := fun k ↦ by
      rw [integral_boolPiTwo_vec, sum_fin2_bool]
      fin_cases k
      · simp [boolLinearVecStat_apply]; norm_num
      · simp [boolLinearVecStat_apply]
    rw [integral_boolPiTwo_real, sum_fin2_bool]
    simp only [norm_sq_euclideanFin2, PiLp.sub_apply, hmean, ↓reduceIte,
      show (1 : Fin 2) ≠ 0 by decide, boolLinearVecStat_apply]
    norm_num
  · rw [Fin.sum_univ_two, integral_boolPiTwo_prod_real, integral_boolPiTwo_prod_real]
    simp only [sum_fin2_bool, Fintype.sum_bool, norm_sq_euclideanFin2, PiLp.sub_apply,
      boolLinearVecStat_apply, Function.update_self,
      Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0),
      Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1)]
    norm_num

/-- **Strict-inequality witness** for the vector Efron–Stein inequality: `boolInteractionVecStat`
has centered dispersion `3 / 8` and Efron–Stein upper bound `1 / 2`, so `LHS = 3 / 8 < 1 / 2 = RHS`.
-/
theorem integral_norm_sub_integral_sq_boolInteractionVecStat_lt :
    let ν : Measure Bool := Measure.uniformOfFinset univ
    let P := Measure.pi (fun _ : Fin 2 ↦ ν)
    Measurable boolInteractionVecStat ∧ MemLp boolInteractionVecStat 2 P ∧
      ∫ x, ‖boolInteractionVecStat x - ∫ y, boolInteractionVecStat y ∂P‖ ^ 2 ∂P = 3 / 8 ∧
      (2 : ℝ)⁻¹ * ∑ i : Fin 2, ∫ p : (Fin 2 → Bool) × Bool,
        ‖boolInteractionVecStat p.1 - boolInteractionVecStat (Function.update p.1 i p.2)‖ ^ 2
          ∂(P.prod ν) = 1 / 2 ∧
      ∫ x, ‖boolInteractionVecStat x - ∫ y, boolInteractionVecStat y ∂P‖ ^ 2 ∂P <
        (2 : ℝ)⁻¹ * ∑ i : Fin 2, ∫ p : (Fin 2 → Bool) × Bool,
          ‖boolInteractionVecStat p.1 - boolInteractionVecStat (Function.update p.1 i p.2)‖ ^ 2
            ∂(P.prod ν) := by
  have hlhs : ∫ x, ‖boolInteractionVecStat x -
        ∫ y, boolInteractionVecStat y ∂Measure.pi (fun _ : Fin 2 ↦ boolUnif)‖ ^ 2
      ∂Measure.pi (fun _ : Fin 2 ↦ boolUnif) = 3 / 8 := by
    have hmean : ∀ k : Fin 2,
        (∫ y, boolInteractionVecStat y ∂Measure.pi (fun _ : Fin 2 ↦ boolUnif)) k = 1 / 4 :=
      fun k ↦ by
        rw [integral_boolPiTwo_vec, sum_fin2_bool]
        fin_cases k <;> simp [boolInteractionVecStat_apply]
    rw [integral_boolPiTwo_real, sum_fin2_bool]
    simp only [norm_sq_euclideanFin2, PiLp.sub_apply, hmean, boolInteractionVecStat_apply]
    norm_num
  have hrhs : (2 : ℝ)⁻¹ * ∑ i : Fin 2, ∫ p : (Fin 2 → Bool) × Bool,
        ‖boolInteractionVecStat p.1 - boolInteractionVecStat (Function.update p.1 i p.2)‖ ^ 2
          ∂((Measure.pi fun _ : Fin 2 ↦ boolUnif).prod boolUnif) = 1 / 2 := by
    rw [Fin.sum_univ_two, integral_boolPiTwo_prod_real, integral_boolPiTwo_prod_real]
    simp only [sum_fin2_bool, Fintype.sum_bool, norm_sq_euclideanFin2, PiLp.sub_apply,
      boolInteractionVecStat_apply, Function.update_self,
      Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0),
      Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1)]
    norm_num
  refine ⟨measurable_of_finite _, MemLp.of_discrete, hlhs, hrhs, ?_⟩
  rw [hlhs, hrhs]
  norm_num

end SharpnessWitnesses

end PaperLib.ProbabilityTheory
