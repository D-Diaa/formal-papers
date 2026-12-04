module

public import PaperLib.Probability.ParabolicSPDE.ShigaWalk

/-!
# Exact Discrete Test Martingale and Orthogonality Identities

This module defines the discrete test-function martingale `shigaDiscMart` associated with the
Euler–semigroup scheme `shigaDiscU` and establishes:

1. One-step (`shigaDiscU_pairing_succ`) and telescoped (`shigaDiscU_pairing_eq`) exact Duhamel
   pairing identities against any smooth compactly supported test function `φ`.
2. Exact discrete martingale property (`integral_mul_shigaDiscMart_sub`), exact discrete
   quadratic-variation identity (`integral_mul_shigaDiscMart_sq_sub`), and exact discrete
   cross-variation identities against `shigaWalkBeta` and `shigaWalkW`
   (`integral_mul_shigaDiscMart_mul_walkBeta_sub`, `integral_mul_shigaDiscMart_mul_walkW_sub`).
-/

@[expose] public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Real Set Topology TauCeti
open scoped ENNReal Laplacian NNReal Topology

namespace ProbabilityTheory.Shiga

section DiscreteMartingale

/-- First-channel discrete martingale coefficient `A^{(n),φ}_{j,k}(ω)`. -/
def shigaDiscA (γ : ℝ) (u₀ : ℝ → ℝ)
    (b : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume : Measure ℝ)))
    (h : ℕ → ℝ → ℝ) (M_h : ℝ) (n : ℕ) (φ : ℝ → ℝ) (j k : ℕ) (ω : ShigaCoin) : ℝ :=
  ∫ y : ℝ, shigaSigma γ (n + 1 : ℝ) (shigaDiscU γ u₀ b h M_h n j ω y) *
    shigaBasisClamp b n k y * shigaHeatFlow (shigaStepSize b M_h n) φ y

/-- Second-channel discrete martingale coefficient `B^{(n),φ}_{j,k}(ω)`. -/
def shigaDiscB (γ : ℝ) (u₀ : ℝ → ℝ)
    (b : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume : Measure ℝ)))
    (h : ℕ → ℝ → ℝ) (M_h : ℝ) (n : ℕ) (φ : ℝ → ℝ) (j k : ℕ) (ω : ShigaCoin) : ℝ :=
  ∫ y : ℝ, shigaDiscU γ u₀ b h M_h n j ω y * h k y *
    shigaHeatFlow (shigaStepSize b M_h n) φ y

/-- Single-step discrete test martingale increment `Δ M^{(n),φ}_j(ω)`. -/
def shigaDiscMartStep (γ : ℝ) (u₀ : ℝ → ℝ)
    (b : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume : Measure ℝ)))
    (h : ℕ → ℝ → ℝ) (M_h : ℝ) (n : ℕ) (φ : ℝ → ℝ) (j : ℕ) (ω : ShigaCoin) : ℝ :=
  √(shigaStepSize b M_h n) *
    (∑ k ∈ range (n + 1), shigaDiscA γ u₀ b h M_h n φ j k ω * shigaXi j k ω +
     ∑ k ∈ range (n + 1), shigaDiscB γ u₀ b h M_h n φ j k ω * shigaEta j k ω)

/-- Cumulative discrete test martingale `M^{(n),φ}_m(ω) = ∑_{j < m} Δ M^{(n),φ}_j(ω)`. -/
def shigaDiscMart (γ : ℝ) (u₀ : ℝ → ℝ)
    (b : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume : Measure ℝ)))
    (h : ℕ → ℝ → ℝ) (M_h : ℝ) (n : ℕ) (φ : ℝ → ℝ) (m : ℕ) (ω : ShigaCoin) : ℝ :=
  ∑ j ∈ range m, shigaDiscMartStep γ u₀ b h M_h n φ j ω

@[simp] lemma shigaDiscMart_zero (γ : ℝ) (u₀ : ℝ → ℝ)
    (b : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume : Measure ℝ)))
    (h : ℕ → ℝ → ℝ) (M_h : ℝ) (n : ℕ) (φ : ℝ → ℝ) (ω : ShigaCoin) :
    shigaDiscMart γ u₀ b h M_h n φ 0 ω = 0 := by
  simp [shigaDiscMart]

@[simp] lemma shigaDiscMart_succ (γ : ℝ) (u₀ : ℝ → ℝ)
    (b : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume : Measure ℝ)))
    (h : ℕ → ℝ → ℝ) (M_h : ℝ) (n : ℕ) (φ : ℝ → ℝ) (m : ℕ) (ω : ShigaCoin) :
    shigaDiscMart γ u₀ b h M_h n φ (m + 1) ω =
      shigaDiscMart γ u₀ b h M_h n φ m ω + shigaDiscMartStep γ u₀ b h M_h n φ m ω :=
  Finset.sum_range_succ _ m

lemma factorsThroughSet_shigaDiscA (γ : ℝ) (u₀ : ℝ → ℝ)
    (b : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume : Measure ℝ)))
    (h : ℕ → ℝ → ℝ) (M_h : ℝ) (n : ℕ) (φ : ℝ → ℝ) {j m : ℕ} (hjm : j ≤ m) (k : ℕ) :
    FactorsThroughSet (shigaPastSet m) (shigaDiscA γ u₀ b h M_h n φ j k) :=
  factorsThroughSet_comp_shigaDiscU γ u₀ b h M_h n hjm
    (fun f ↦ ∫ y : ℝ, shigaSigma γ (n + 1 : ℝ) (f y) *
      shigaBasisClamp b n k y * shigaHeatFlow (shigaStepSize b M_h n) φ y)

lemma factorsThroughSet_shigaDiscB (γ : ℝ) (u₀ : ℝ → ℝ)
    (b : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume : Measure ℝ)))
    (h : ℕ → ℝ → ℝ) (M_h : ℝ) (n : ℕ) (φ : ℝ → ℝ) {j m : ℕ} (hjm : j ≤ m) (k : ℕ) :
    FactorsThroughSet (shigaPastSet m) (shigaDiscB γ u₀ b h M_h n φ j k) :=
  factorsThroughSet_comp_shigaDiscU γ u₀ b h M_h n hjm
    (fun f ↦ ∫ y : ℝ, f y * h k y * shigaHeatFlow (shigaStepSize b M_h n) φ y)

lemma factorsThroughSet_shigaDiscMartStep (γ : ℝ) (u₀ : ℝ → ℝ)
    (b : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume : Measure ℝ)))
    (h : ℕ → ℝ → ℝ) (M_h : ℝ) (n : ℕ) (φ : ℝ → ℝ) {j m : ℕ} (hjm : j < m) :
    FactorsThroughSet (shigaPastSet m) (shigaDiscMartStep γ u₀ b h M_h n φ j) := by
  have heq : shigaDiscMartStep γ u₀ b h M_h n φ j = fun ω ↦
      √(shigaStepSize b M_h n) *
        (∑ k ∈ range (n + 1), shigaDiscA γ u₀ b h M_h n φ j k ω * shigaXi j k ω +
         ∑ k ∈ range (n + 1), shigaDiscB γ u₀ b h M_h n φ j k ω * shigaEta j k ω) := rfl
  rw [heq]
  refine FactorsThroughSet.const_mul _ (FactorsThroughSet.add ?_ ?_)
  · refine FactorsThroughSet.finset_sum _ fun k _ ↦ ?_
    exact (factorsThroughSet_shigaDiscA γ u₀ b h M_h n φ hjm.le k).mul
      (FactorsThroughSet.eval_rademacher (mem_shigaPastSet.2 hjm))
  · refine FactorsThroughSet.finset_sum _ fun k _ ↦ ?_
    exact (factorsThroughSet_shigaDiscB γ u₀ b h M_h n φ hjm.le k).mul
      (FactorsThroughSet.eval_rademacher (mem_shigaPastSet.2 hjm))

lemma factorsThroughSet_shigaDiscMart (γ : ℝ) (u₀ : ℝ → ℝ)
    (b : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume : Measure ℝ)))
    (h : ℕ → ℝ → ℝ) (M_h : ℝ) (n : ℕ) (φ : ℝ → ℝ) (m : ℕ) :
    FactorsThroughSet (shigaPastSet m) (shigaDiscMart γ u₀ b h M_h n φ m) := by
  have heq : shigaDiscMart γ u₀ b h M_h n φ m = fun ω ↦
      ∑ j ∈ range m, shigaDiscMartStep γ u₀ b h M_h n φ j ω := rfl
  rw [heq]
  exact FactorsThroughSet.finset_sum _ fun j hj ↦
    factorsThroughSet_shigaDiscMartStep γ u₀ b h M_h n φ (Finset.mem_range.1 hj)

/-- Uniform boundedness of `shigaDiscA` at fixed `n, j, k`. -/
lemma exists_abs_le_shigaDiscA (γ : ℝ) (u₀ : ℝ → ℝ)
    (b : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume : Measure ℝ)))
    (h : ℕ → ℝ → ℝ) (M_h : ℝ) (n : ℕ) (φ : ℝ → ℝ) (j k : ℕ) :
    ∃ C : ℝ, ∀ ω, |shigaDiscA γ u₀ b h M_h n φ j k ω| ≤ C :=
  exists_abs_le_comp_shigaDiscU γ u₀ b h M_h n j
    (fun f ↦ ∫ y : ℝ, shigaSigma γ (n + 1 : ℝ) (f y) *
      shigaBasisClamp b n k y * shigaHeatFlow (shigaStepSize b M_h n) φ y)

/-- Uniform boundedness of `shigaDiscB` at fixed `n, j, k`. -/
lemma exists_abs_le_shigaDiscB (γ : ℝ) (u₀ : ℝ → ℝ)
    (b : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume : Measure ℝ)))
    (h : ℕ → ℝ → ℝ) (M_h : ℝ) (n : ℕ) (φ : ℝ → ℝ) (j k : ℕ) :
    ∃ C : ℝ, ∀ ω, |shigaDiscB γ u₀ b h M_h n φ j k ω| ≤ C :=
  exists_abs_le_comp_shigaDiscU γ u₀ b h M_h n j
    (fun f ↦ ∫ y : ℝ, f y * h k y * shigaHeatFlow (shigaStepSize b M_h n) φ y)

/-- Uniform boundedness of `shigaDiscMartStep` at fixed `n, j`. -/
lemma exists_abs_le_shigaDiscMartStep (γ : ℝ) (u₀ : ℝ → ℝ)
    (b : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume : Measure ℝ)))
    (h : ℕ → ℝ → ℝ) (M_h : ℝ) (n : ℕ) (φ : ℝ → ℝ) (j : ℕ) :
    ∃ C : ℝ, ∀ ω, |shigaDiscMartStep γ u₀ b h M_h n φ j ω| ≤ C := by
  choose CA hCA using exists_abs_le_shigaDiscA γ u₀ b h M_h n φ j
  choose CB hCB using exists_abs_le_shigaDiscB γ u₀ b h M_h n φ j
  refine ⟨√(shigaStepSize b M_h n) *
    (∑ k ∈ range (n + 1), CA k + ∑ k ∈ range (n + 1), CB k), fun ω ↦ ?_⟩
  unfold shigaDiscMartStep
  rw [abs_mul, abs_of_nonneg (sqrt_nonneg _)]
  refine mul_le_mul_of_nonneg_left ?_ (sqrt_nonneg _)
  calc |∑ k ∈ range (n + 1), shigaDiscA γ u₀ b h M_h n φ j k ω * shigaXi j k ω +
          ∑ k ∈ range (n + 1), shigaDiscB γ u₀ b h M_h n φ j k ω * shigaEta j k ω|
      ≤ |∑ k ∈ range (n + 1), shigaDiscA γ u₀ b h M_h n φ j k ω * shigaXi j k ω| +
        |∑ k ∈ range (n + 1), shigaDiscB γ u₀ b h M_h n φ j k ω * shigaEta j k ω| := abs_add_le _ _
    _ ≤ (∑ k ∈ range (n + 1), |shigaDiscA γ u₀ b h M_h n φ j k ω * shigaXi j k ω|) +
        (∑ k ∈ range (n + 1), |shigaDiscB γ u₀ b h M_h n φ j k ω * shigaEta j k ω|) :=
        add_le_add (Finset.abs_sum_le_sum_abs _ _) (Finset.abs_sum_le_sum_abs _ _)
    _ ≤ ∑ k ∈ range (n + 1), CA k + ∑ k ∈ range (n + 1), CB k := by
        refine add_le_add (Finset.sum_le_sum fun k _ ↦ ?_) (Finset.sum_le_sum fun k _ ↦ ?_)
        · rw [abs_mul, abs_shigaXi, mul_one]; exact hCA k ω
        · rw [abs_mul, abs_shigaEta, mul_one]; exact hCB k ω

/-- Uniform boundedness of `shigaDiscMart` at fixed `n, m`. -/
lemma exists_abs_le_shigaDiscMart (γ : ℝ) (u₀ : ℝ → ℝ)
    (b : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume : Measure ℝ)))
    (h : ℕ → ℝ → ℝ) (M_h : ℝ) (n : ℕ) (φ : ℝ → ℝ) (m : ℕ) :
    ∃ C : ℝ, ∀ ω, |shigaDiscMart γ u₀ b h M_h n φ m ω| ≤ C := by
  choose C hC using exists_abs_le_shigaDiscMartStep γ u₀ b h M_h n φ
  refine ⟨∑ j ∈ range m, C j, fun ω ↦ ?_⟩
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ hC j ω)

private lemma integrable_of_bounded_meas {f : ShigaCoin → ℝ}
    (hf : Measurable f) {C : ℝ} (hC : ∀ ω, |f ω| ≤ C) :
    Integrable f shigaCoinMeasure :=
  (integrable_const C).mono' hf.aestronglyMeasurable (.of_forall fun ω ↦ by
    simpa [Real.norm_eq_abs] using hC ω)

private lemma integrable_exp_neg_abs : Integrable (fun y : ℝ ↦ exp (-|y|)) volume := by
  simpa only [neg_mul, one_mul] using integrable_exp_neg_mul_abs (a := (1 : ℝ)) zero_lt_one

private lemma sum_Ico_sub_eq (f : ℕ → ℝ) :
    ∀ {m₁ m₂ : ℕ}, m₁ ≤ m₂ → ∑ j ∈ Finset.Ico m₁ m₂, (f (j + 1) - f j) = f m₂ - f m₁ := by
  intro m₁ m₂ hm
  induction m₂ with
  | zero =>
    have h0 : m₁ = 0 := Nat.eq_zero_of_le_zero hm
    subst h0; simp
  | succ m₂ ih =>
    rcases eq_or_lt_of_le hm with rfl | hlt
    · simp
    · have hle : m₁ ≤ m₂ := Nat.lt_succ_iff.1 hlt
      rw [Finset.sum_Ico_succ_top hle, ih hle]
      ring

/-- One-step exact test-function pairing identity for `shigaDiscU`. -/
lemma shigaDiscU_pairing_succ {γ : ℝ} {u₀ : ℝ → ℝ}
    (hu₀_cont : Continuous u₀) (hu₀_nn : ∀ x, 0 ≤ u₀ x)
    (b : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume : Measure ℝ)))
    {h : ℕ → ℝ → ℝ} {M_h : ℝ} (hh_meas : ∀ k, Measurable (h k))
    (hh_bdd : ∀ k y, |h k y| ≤ √(max M_h 0))
    {φ : ℝ → ℝ} (hφ_cont : Continuous φ) (hφ_supp : HasCompactSupport φ)
    (n j : ℕ) (ω : ShigaCoin) :
    ∫ x : ℝ, shigaDiscU γ u₀ b h M_h n (j + 1) ω x * φ x =
      (∫ y : ℝ, shigaDiscU γ u₀ b h M_h n j ω y *
        shigaHeatFlow (shigaStepSize b M_h n) φ y) +
      shigaDiscMartStep γ u₀ b h M_h n φ j ω := by
  set δ : ℝ := shigaStepSize b M_h n
  have hδpos : 0 < δ := shigaStepSize_pos b M_h n
  have hδle1 : δ ≤ 1 := shigaStepSize_le_one b M_h n
  obtain ⟨M₀, hM₀0, hM₀⟩ := exists_bound_shigaInitCutoff hu₀_cont n
  have hU_nn : ∀ y, 0 ≤ shigaDiscU γ u₀ b h M_h n j ω y :=
    shigaDiscU_nonneg hu₀_nn b hh_bdd n j ω
  have hU_le : ∀ y, shigaDiscU γ u₀ b h M_h n j ω y ≤ (3 / 2 : ℝ) ^ j * M₀ :=
    fun y ↦ shigaDiscU_le_pow hu₀_nn b hh_bdd n (fun x ↦ (le_abs_self _).trans (hM₀ x)) j ω y
  have hU_cont : Continuous (shigaDiscU γ u₀ b h M_h n j ω) :=
    continuous_shigaDiscU hu₀_cont hu₀_nn b hh_meas hh_bdd n j ω
  have hpre_meas : Measurable (shigaPreStep γ b h M_h n j (shigaDiscU γ u₀ b h M_h n j) ω) :=
    hU_cont.measurable.add
      (measurable_shigaNoiseTerm_space b hh_meas M_h n j hU_cont.measurable)
  have hpre_bdd : ∀ y, |shigaPreStep γ b h M_h n j (shigaDiscU γ u₀ b h M_h n j) ω y| ≤
      ((3 / 2 : ℝ) * ((3 / 2 : ℝ) ^ j * M₀)) * exp (0 * |y|) := fun y ↦ by
    have hnn := shigaPreStep_nonneg (γ := γ) b hh_bdd n j (hU_nn y)
    have hle := shigaPreStep_le (γ := γ) b hh_bdd n j (hU_nn y)
    rw [abs_of_nonneg hnn, zero_mul, exp_zero, mul_one]
    exact hle.trans (mul_le_mul_of_nonneg_left (hU_le y) (by norm_num))
  have hsymm : ∫ x : ℝ, shigaDiscU γ u₀ b h M_h n (j + 1) ω x * φ x =
      ∫ y : ℝ, shigaPreStep γ b h M_h n j (shigaDiscU γ u₀ b h M_h n j) ω y *
        shigaHeatFlow δ φ y := by
    simp_rw [shigaDiscU_succ]
    exact shigaHeatFlow_symm hδpos.le hpre_meas.aestronglyMeasurable le_rfl (by positivity)
      hpre_bdd hφ_cont hφ_supp
  rw [hsymm]
  obtain ⟨Cφ, hCφ0, hCφ⟩ :=
    exists_abs_shigaHeatFlow_le_exp_neg_of_hasCompactSupport hφ_cont hφ_supp
  have hPφ_cont : Continuous (shigaHeatFlow δ φ) := by
    obtain ⟨Mφ, hMφ⟩ := hφ_cont.bounded_above_of_compact_support hφ_supp
    exact continuous_shigaHeatFlow_space_of_bounded hδpos hφ_cont.aestronglyMeasurable
      (fun y ↦ by simpa [Real.norm_eq_abs] using hMφ y)
  have hPφ_bd : ∀ y, |shigaHeatFlow δ φ y| ≤ Cφ * exp (-|y|) :=
    fun y ↦ hCφ δ ⟨hδpos.le, hδle1⟩ y
  have hU_int : Integrable (fun y ↦ shigaDiscU γ u₀ b h M_h n j ω y * shigaHeatFlow δ φ y) := by
    refine (integrable_exp_neg_abs.const_mul (((3 / 2 : ℝ) ^ j * M₀) * Cφ)).mono'
      (hU_cont.mul hPφ_cont).aestronglyMeasurable (.of_forall fun y ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hU_nn y)]
    calc shigaDiscU γ u₀ b h M_h n j ω y * |shigaHeatFlow δ φ y|
        ≤ ((3 / 2 : ℝ) ^ j * M₀) * (Cφ * exp (-|y|)) :=
          mul_le_mul (hU_le y) (hPφ_bd y) (abs_nonneg _) (by positivity)
      _ = ((3 / 2 : ℝ) ^ j * M₀) * Cφ * exp (-|y|) := by ring
  have hA_int : ∀ k, Integrable (fun y ↦
      shigaSigma γ (n + 1 : ℝ) (shigaDiscU γ u₀ b h M_h n j ω y) *
        shigaBasisClamp b n k y * shigaHeatFlow δ φ y) := fun k ↦ by
    have hm : Measurable (fun y ↦
        shigaSigma γ (n + 1 : ℝ) (shigaDiscU γ u₀ b h M_h n j ω y) *
          shigaBasisClamp b n k y * shigaHeatFlow δ φ y) :=
      (((measurable_shigaSigma γ _).comp hU_cont.measurable).mul
        (measurable_shigaBasisClamp b n k)).mul hPφ_cont.measurable
    refine (integrable_exp_neg_abs.const_mul
        ((n + 1 : ℝ) * ((3 / 2 : ℝ) ^ j * M₀) * shigaBasisBound b n k * Cφ)).mono'
      hm.aestronglyMeasurable (.of_forall fun y ↦ ?_)
    have hsig_nn : 0 ≤ shigaSigma γ (n + 1 : ℝ) (shigaDiscU γ u₀ b h M_h n j ω y) :=
      shigaSigma_nonneg (by positivity)
    have hsig_le : shigaSigma γ (n + 1 : ℝ) (shigaDiscU γ u₀ b h M_h n j ω y) ≤
        (n + 1 : ℝ) * ((3 / 2 : ℝ) ^ j * M₀) :=
      (shigaSigma_le_mul (hU_nn y)).trans
        (mul_le_mul_of_nonneg_left (hU_le y) (by positivity))
    have hB0 : 0 ≤ shigaBasisBound b n k := by linarith [shigaBasisBound_ge_one b n k]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hsig_nn]
    calc shigaSigma γ (n + 1 : ℝ) (shigaDiscU γ u₀ b h M_h n j ω y) *
          |shigaBasisClamp b n k y| * |shigaHeatFlow δ φ y|
        ≤ ((n + 1 : ℝ) * ((3 / 2 : ℝ) ^ j * M₀)) * shigaBasisBound b n k *
          (Cφ * exp (-|y|)) := by
          refine mul_le_mul (mul_le_mul hsig_le (abs_shigaBasisClamp_le b n k y)
            (abs_nonneg _) (by positivity)) (hPφ_bd y) (abs_nonneg _) (by positivity)
      _ = (n + 1 : ℝ) * ((3 / 2 : ℝ) ^ j * M₀) * shigaBasisBound b n k * Cφ * exp (-|y|) := by
          ring
  have hB_int : ∀ k, Integrable (fun y ↦
      shigaDiscU γ u₀ b h M_h n j ω y * h k y * shigaHeatFlow δ φ y) := fun k ↦ by
    have hm : Measurable (fun y ↦
        shigaDiscU γ u₀ b h M_h n j ω y * h k y * shigaHeatFlow δ φ y) :=
      (hU_cont.measurable.mul (hh_meas k)).mul hPφ_cont.measurable
    refine (integrable_exp_neg_abs.const_mul
        (((3 / 2 : ℝ) ^ j * M₀) * √(max M_h 0) * Cφ)).mono'
      hm.aestronglyMeasurable (.of_forall fun y ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (hU_nn y)]
    calc shigaDiscU γ u₀ b h M_h n j ω y * |h k y| * |shigaHeatFlow δ φ y|
        ≤ ((3 / 2 : ℝ) ^ j * M₀) * √(max M_h 0) * (Cφ * exp (-|y|)) :=
          mul_le_mul (mul_le_mul (hU_le y) (hh_bdd k y) (abs_nonneg _) (by positivity))
            (hPφ_bd y) (abs_nonneg _) (by positivity)
      _ = ((3 / 2 : ℝ) ^ j * M₀) * √(max M_h 0) * Cφ * exp (-|y|) := by ring
  have hsumA_int : Integrable (fun y ↦ ∑ k ∈ range (n + 1),
      (shigaSigma γ (n + 1 : ℝ) (shigaDiscU γ u₀ b h M_h n j ω y) *
        shigaBasisClamp b n k y * shigaHeatFlow δ φ y) * shigaXi j k ω) :=
    integrable_finsetSum _ fun k _ ↦ (hA_int k).mul_const _
  have hsumB_int : Integrable (fun y ↦ ∑ k ∈ range (n + 1),
      (shigaDiscU γ u₀ b h M_h n j ω y * h k y * shigaHeatFlow δ φ y) * shigaEta j k ω) :=
    integrable_finsetSum _ fun k _ ↦ (hB_int k).mul_const _
  have hsumAB_int : Integrable (fun y ↦
      √δ * ((∑ k ∈ range (n + 1),
          (shigaSigma γ (n + 1 : ℝ) (shigaDiscU γ u₀ b h M_h n j ω y) *
            shigaBasisClamp b n k y * shigaHeatFlow δ φ y) * shigaXi j k ω) +
        (∑ k ∈ range (n + 1),
          (shigaDiscU γ u₀ b h M_h n j ω y * h k y * shigaHeatFlow δ φ y) *
            shigaEta j k ω))) :=
    (hsumA_int.add hsumB_int).const_mul _
  have hexpand : ∀ y, shigaPreStep γ b h M_h n j (shigaDiscU γ u₀ b h M_h n j) ω y *
        shigaHeatFlow δ φ y =
      shigaDiscU γ u₀ b h M_h n j ω y * shigaHeatFlow δ φ y +
      √δ * ((∑ k ∈ range (n + 1),
          (shigaSigma γ (n + 1 : ℝ) (shigaDiscU γ u₀ b h M_h n j ω y) *
            shigaBasisClamp b n k y * shigaHeatFlow δ φ y) * shigaXi j k ω) +
        (∑ k ∈ range (n + 1),
          (shigaDiscU γ u₀ b h M_h n j ω y * h k y * shigaHeatFlow δ φ y) *
            shigaEta j k ω)) := fun y ↦ by
    change (shigaDiscU γ u₀ b h M_h n j ω y + √δ *
      (∑ k ∈ range (n + 1),
        shigaSigma γ (n + 1 : ℝ) (shigaDiscU γ u₀ b h M_h n j ω y) *
          shigaBasisClamp b n k y * shigaXi j k ω +
       ∑ k ∈ range (n + 1),
        shigaDiscU γ u₀ b h M_h n j ω y * h k y * shigaEta j k ω)) * shigaHeatFlow δ φ y = _
    rw [add_mul, mul_assoc, add_mul, Finset.sum_mul, Finset.sum_mul]
    congr 2; congr 1
    · refine Finset.sum_congr rfl fun k _ ↦ by ring
    · refine Finset.sum_congr rfl fun k _ ↦ by ring
  simp_rw [hexpand]
  rw [integral_add hU_int hsumAB_int, integral_const_mul, integral_add hsumA_int hsumB_int,
    integral_finsetSum _ (fun k _ ↦ (hA_int k).mul_const _),
    integral_finsetSum _ (fun k _ ↦ (hB_int k).mul_const _)]
  simp_rw [integral_mul_const]
  rfl

/-- Exact telescoped discrete Duhamel pairing identity for `shigaDiscU`. -/
lemma shigaDiscU_pairing_eq {γ : ℝ} {u₀ : ℝ → ℝ}
    (hu₀_cont : Continuous u₀) (hu₀_nn : ∀ x, 0 ≤ u₀ x)
    (b : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume : Measure ℝ)))
    {h : ℕ → ℝ → ℝ} {M_h : ℝ} (hh_meas : ∀ k, Measurable (h k))
    (hh_bdd : ∀ k y, |h k y| ≤ √(max M_h 0))
    {φ : ℝ → ℝ} (hφ_cont : ContDiff ℝ (⊤ : ℕ∞) φ) (hφ_supp : HasCompactSupport φ)
    (n m : ℕ) (ω : ShigaCoin) :
    (∫ x : ℝ, shigaDiscU γ u₀ b h M_h n m ω x * φ x) -
      (∫ x : ℝ, shigaInitCutoff u₀ n x * φ x) -
      ∑ j ∈ range m, shigaStepSize b M_h n *
        (∫ y : ℝ, shigaDiscU γ u₀ b h M_h n j ω y * deriv (deriv φ) y) =
      shigaDiscMart γ u₀ b h M_h n φ m ω +
      ∑ j ∈ range m, ∫ y : ℝ, shigaDiscU γ u₀ b h M_h n j ω y *
        (shigaHeatFlow (shigaStepSize b M_h n) φ y - φ y -
          shigaStepSize b M_h n * deriv (deriv φ) y) := by
  set δ : ℝ := shigaStepSize b M_h n
  have hδpos : 0 < δ := shigaStepSize_pos b M_h n
  have hδle1 : δ ≤ 1 := shigaStepSize_le_one b M_h n
  have hφ_c : Continuous φ := hφ_cont.continuous
  have hφ2 : ContDiff ℝ 2 φ := hφ_cont.of_le (by simp)
  have hφ''_eq : deriv (deriv φ) = Δ φ := funext fun x ↦ (laplacian_eq_deriv_deriv hφ2 x).symm
  have hφ''_c : Continuous (deriv (deriv φ)) := hφ''_eq ▸ hφ2.continuous_laplacian
  have hφ''_supp : HasCompactSupport (deriv (deriv φ)) := hφ''_eq ▸ hφ_supp.laplacian
  obtain ⟨M₀, hM₀0, hM₀⟩ := exists_bound_shigaInitCutoff hu₀_cont n
  obtain ⟨Cφ, hCφ0, hCφ⟩ :=
    exists_abs_shigaHeatFlow_le_exp_neg_of_hasCompactSupport hφ_c hφ_supp
  have hPφ_cont : Continuous (shigaHeatFlow δ φ) := by
    obtain ⟨Mφ, hMφ⟩ := hφ_c.bounded_above_of_compact_support hφ_supp
    exact continuous_shigaHeatFlow_space_of_bounded hδpos hφ_c.aestronglyMeasurable
      (fun y ↦ by simpa [Real.norm_eq_abs] using hMφ y)
  induction m with
  | zero => simp
  | succ m ih =>
    have hU_nn : ∀ y, 0 ≤ shigaDiscU γ u₀ b h M_h n m ω y :=
      shigaDiscU_nonneg hu₀_nn b hh_bdd n m ω
    have hU_le : ∀ y, shigaDiscU γ u₀ b h M_h n m ω y ≤ (3 / 2 : ℝ) ^ m * M₀ :=
      fun y ↦ shigaDiscU_le_pow hu₀_nn b hh_bdd n (fun x ↦ (le_abs_self _).trans (hM₀ x)) m ω y
    have hU_cont : Continuous (shigaDiscU γ u₀ b h M_h n m ω) :=
      continuous_shigaDiscU hu₀_cont hu₀_nn b hh_meas hh_bdd n m ω
    have hUφ_int : Integrable (fun y ↦ shigaDiscU γ u₀ b h M_h n m ω y * φ y) :=
      (hU_cont.mul hφ_c).integrable_of_hasCompactSupport hφ_supp.mul_left
    have hUφ''_int : Integrable (fun y ↦ shigaDiscU γ u₀ b h M_h n m ω y * deriv (deriv φ) y) :=
      (hU_cont.mul hφ''_c).integrable_of_hasCompactSupport hφ''_supp.mul_left
    have hUPφ_int : Integrable (fun y ↦ shigaDiscU γ u₀ b h M_h n m ω y * shigaHeatFlow δ φ y) := by
      refine (integrable_exp_neg_abs.const_mul (((3 / 2 : ℝ) ^ m * M₀) * Cφ)).mono'
        (hU_cont.mul hPφ_cont).aestronglyMeasurable (.of_forall fun y ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hU_nn y)]
      calc shigaDiscU γ u₀ b h M_h n m ω y * |shigaHeatFlow δ φ y|
          ≤ ((3 / 2 : ℝ) ^ m * M₀) * (Cφ * exp (-|y|)) :=
            mul_le_mul (hU_le y) (hCφ δ ⟨hδpos.le, hδle1⟩ y) (abs_nonneg _) (by positivity)
        _ = ((3 / 2 : ℝ) ^ m * M₀) * Cφ * exp (-|y|) := by ring
    have hdiff_int : Integrable (fun y ↦
        shigaDiscU γ u₀ b h M_h n m ω y * shigaHeatFlow δ φ y -
        shigaDiscU γ u₀ b h M_h n m ω y * φ y) := hUPφ_int.sub hUφ_int
    have hrem : ∫ y : ℝ, shigaDiscU γ u₀ b h M_h n m ω y *
          (shigaHeatFlow δ φ y - φ y - δ * deriv (deriv φ) y) =
        (∫ y : ℝ, shigaDiscU γ u₀ b h M_h n m ω y * shigaHeatFlow δ φ y) -
        (∫ y : ℝ, shigaDiscU γ u₀ b h M_h n m ω y * φ y) -
        δ * ∫ y : ℝ, shigaDiscU γ u₀ b h M_h n m ω y * deriv (deriv φ) y := by
      have hrew : (fun y ↦ shigaDiscU γ u₀ b h M_h n m ω y *
            (shigaHeatFlow δ φ y - φ y - δ * deriv (deriv φ) y)) =
          fun y ↦ (shigaDiscU γ u₀ b h M_h n m ω y * shigaHeatFlow δ φ y -
            shigaDiscU γ u₀ b h M_h n m ω y * φ y) -
            δ * (shigaDiscU γ u₀ b h M_h n m ω y * deriv (deriv φ) y) := by
        ext y; ring
      rw [hrew, integral_sub hdiff_int (hUφ''_int.const_mul δ),
        integral_sub hUPφ_int hUφ_int, integral_const_mul]
    have hstep := shigaDiscU_pairing_succ (γ := γ) hu₀_cont hu₀_nn b hh_meas hh_bdd
      hφ_c hφ_supp n m ω
    rw [Finset.sum_range_succ, Finset.sum_range_succ, shigaDiscMart_succ, hstep, hrem]
    linarith

/-- Exact centering of a single discrete martingale step against any past-measurable bounded `F`. -/
lemma integral_mul_shigaDiscMartStep_eq_zero (γ : ℝ) (u₀ : ℝ → ℝ)
    (b : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume : Measure ℝ)))
    (h : ℕ → ℝ → ℝ) (M_h : ℝ) (n : ℕ) (φ : ℝ → ℝ) (j : ℕ)
    {F : ShigaCoin → ℝ} (hF : FactorsThroughSet (shigaPastSet j) F)
    {CF : ℝ} (hCF : ∀ ω, |F ω| ≤ CF) :
    ∫ ω, F ω * shigaDiscMartStep γ u₀ b h M_h n φ j ω ∂shigaCoinMeasure = 0 := by
  set δ : ℝ := shigaStepSize b M_h n
  have hCF0 : 0 ≤ CF := (abs_nonneg _).trans (hCF (fun _ ↦ false))
  have hA_int : ∀ k, Integrable (fun ω ↦
      (F ω * shigaDiscA γ u₀ b h M_h n φ j k ω) * shigaXi j k ω) shigaCoinMeasure := fun k ↦ by
    obtain ⟨CA, hCA⟩ := exists_abs_le_shigaDiscA γ u₀ b h M_h n φ j k
    refine integrable_of_bounded_meas
      ((hF.measurable.mul (factorsThroughSet_shigaDiscA γ u₀ b h M_h n φ le_rfl k).measurable).mul
        (measurable_shigaXi j k)) (C := CF * CA) fun ω ↦ ?_
    rw [abs_mul, abs_mul, abs_shigaXi, mul_one]
    exact mul_le_mul (hCF ω) (hCA ω) (abs_nonneg _) hCF0
  have hB_int : ∀ k, Integrable (fun ω ↦
      (F ω * shigaDiscB γ u₀ b h M_h n φ j k ω) * shigaEta j k ω) shigaCoinMeasure := fun k ↦ by
    obtain ⟨CB, hCB⟩ := exists_abs_le_shigaDiscB γ u₀ b h M_h n φ j k
    refine integrable_of_bounded_meas
      ((hF.measurable.mul (factorsThroughSet_shigaDiscB γ u₀ b h M_h n φ le_rfl k).measurable).mul
        (measurable_shigaEta j k)) (C := CF * CB) fun ω ↦ ?_
    rw [abs_mul, abs_mul, abs_shigaEta, mul_one]
    exact mul_le_mul (hCF ω) (hCB ω) (abs_nonneg _) hCF0
  have hrew : (fun ω ↦ F ω * shigaDiscMartStep γ u₀ b h M_h n φ j ω) = fun ω ↦
      √δ * ((∑ k ∈ range (n + 1), (F ω * shigaDiscA γ u₀ b h M_h n φ j k ω) * shigaXi j k ω) +
        (∑ k ∈ range (n + 1), (F ω * shigaDiscB γ u₀ b h M_h n φ j k ω) * shigaEta j k ω)) := by
    ext ω
    unfold shigaDiscMartStep
    rw [← mul_assoc, mul_comm (F ω) (√δ), mul_assoc, mul_add, Finset.mul_sum, Finset.mul_sum]
    congr 1; congr 1
    · refine Finset.sum_congr rfl fun k _ ↦ by ring
    · refine Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hrew, integral_const_mul,
    integral_add (integrable_finsetSum _ fun k _ ↦ hA_int k)
      (integrable_finsetSum _ fun k _ ↦ hB_int k),
    integral_finsetSum _ fun k _ ↦ hA_int k, integral_finsetSum _ fun k _ ↦ hB_int k]
  have h0A : ∀ k ∈ range (n + 1),
      ∫ ω, (F ω * shigaDiscA γ u₀ b h M_h n φ j k ω) * shigaXi j k ω ∂shigaCoinMeasure = 0 :=
    fun k _ ↦ FactorsThroughSet.integral_mul_rademacher_eq_zero
      (p := (j, k, false)) (by simp)
      (hF.mul (factorsThroughSet_shigaDiscA γ u₀ b h M_h n φ le_rfl k))
  have h0B : ∀ k ∈ range (n + 1),
      ∫ ω, (F ω * shigaDiscB γ u₀ b h M_h n φ j k ω) * shigaEta j k ω ∂shigaCoinMeasure = 0 :=
    fun k _ ↦ FactorsThroughSet.integral_mul_rademacher_eq_zero
      (p := (j, k, true)) (by simp)
      (hF.mul (factorsThroughSet_shigaDiscB γ u₀ b h M_h n φ le_rfl k))
  rw [Finset.sum_eq_zero h0A, Finset.sum_eq_zero h0B, add_zero, mul_zero]

/-- Exact discrete martingale property: `E[F · (M_{m₂} - M_{m₁})] = 0` for `m₁ ≤ m₂` and
bounded `F` factoring through `shigaPastSet m₁`. -/
theorem integral_mul_shigaDiscMart_sub (γ : ℝ) (u₀ : ℝ → ℝ)
    (b : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume : Measure ℝ)))
    (h : ℕ → ℝ → ℝ) (M_h : ℝ) (n : ℕ) (φ : ℝ → ℝ) {m₁ m₂ : ℕ} (hm : m₁ ≤ m₂)
    {F : ShigaCoin → ℝ} (hF : FactorsThroughSet (shigaPastSet m₁) F)
    {CF : ℝ} (hCF : ∀ ω, |F ω| ≤ CF) :
    ∫ ω, F ω * (shigaDiscMart γ u₀ b h M_h n φ m₂ ω -
      shigaDiscMart γ u₀ b h M_h n φ m₁ ω) ∂shigaCoinMeasure = 0 := by
  have hsub : ∀ ω, shigaDiscMart γ u₀ b h M_h n φ m₂ ω -
      shigaDiscMart γ u₀ b h M_h n φ m₁ ω =
      ∑ j ∈ Finset.Ico m₁ m₂, shigaDiscMartStep γ u₀ b h M_h n φ j ω := fun ω ↦ by
    unfold shigaDiscMart
    rw [← Finset.sum_range_add_sum_Ico _ hm, add_sub_cancel_left]
  simp_rw [hsub, Finset.mul_sum]
  have hint : ∀ j ∈ Finset.Ico m₁ m₂, Integrable (fun ω ↦
      F ω * shigaDiscMartStep γ u₀ b h M_h n φ j ω) shigaCoinMeasure := fun j _ ↦ by
    obtain ⟨C, hC⟩ := exists_abs_le_shigaDiscMartStep γ u₀ b h M_h n φ j
    have hCF0 : 0 ≤ CF := (abs_nonneg _).trans (hCF (fun _ ↦ false))
    refine integrable_of_bounded_meas
      (hF.measurable.mul
        (factorsThroughSet_shigaDiscMartStep γ u₀ b h M_h n φ (Nat.lt_succ_self j)).measurable)
      (C := CF * C) fun ω ↦ ?_
    rw [abs_mul]; exact mul_le_mul (hCF ω) (hC ω) (abs_nonneg _) hCF0
  rw [integral_finsetSum _ hint]
  refine Finset.sum_eq_zero fun j hj ↦ ?_
  exact integral_mul_shigaDiscMartStep_eq_zero γ u₀ b h M_h n φ j
    (hF.mono (shigaPastSet_mono (Finset.mem_Ico.1 hj).1)) hCF

private lemma integral_mul_shigaDiscMartStep_sq (γ : ℝ) (u₀ : ℝ → ℝ)
    (b : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume : Measure ℝ)))
    (h : ℕ → ℝ → ℝ) (M_h : ℝ) (n : ℕ) (φ : ℝ → ℝ) (j : ℕ)
    {F : ShigaCoin → ℝ} (hF : FactorsThroughSet (shigaPastSet j) F)
    {CF : ℝ} (hCF : ∀ ω, |F ω| ≤ CF) :
    ∫ ω, F ω * (shigaDiscMartStep γ u₀ b h M_h n φ j ω) ^ 2 ∂shigaCoinMeasure =
      shigaStepSize b M_h n *
        ∫ ω, F ω * (∑ k ∈ range (n + 1), (shigaDiscA γ u₀ b h M_h n φ j k ω) ^ 2 +
          ∑ k ∈ range (n + 1), (shigaDiscB γ u₀ b h M_h n φ j k ω) ^ 2) ∂shigaCoinMeasure := by
  set δ : ℝ := shigaStepSize b M_h n
  have hδpos : 0 < δ := shigaStepSize_pos b M_h n
  have hCF0 : 0 ≤ CF := (abs_nonneg _).trans (hCF (fun _ ↦ false))
  let A := shigaDiscA γ u₀ b h M_h n φ j
  let B := shigaDiscB γ u₀ b h M_h n φ j
  have hFA : ∀ k, FactorsThroughSet (shigaPastSet j) (A k) :=
    factorsThroughSet_shigaDiscA γ u₀ b h M_h n φ le_rfl
  have hFB : ∀ k, FactorsThroughSet (shigaPastSet j) (B k) :=
    factorsThroughSet_shigaDiscB γ u₀ b h M_h n φ le_rfl
  choose CA hCA using exists_abs_le_shigaDiscA γ u₀ b h M_h n φ j
  choose CB hCB using exists_abs_le_shigaDiscB γ u₀ b h M_h n φ j
  have hAA_int : ∀ k₁ k₂, Integrable (fun ω ↦
      (F ω * (A k₁ ω * A k₂ ω)) * (shigaXi j k₁ ω * shigaXi j k₂ ω)) shigaCoinMeasure :=
    fun k₁ k₂ ↦ by
      have hCA1 : 0 ≤ CA k₁ := (abs_nonneg _).trans (hCA k₁ (fun _ ↦ false))
      refine integrable_of_bounded_meas
        ((hF.measurable.mul ((hFA k₁).measurable.mul (hFA k₂).measurable)).mul
          ((measurable_shigaXi j k₁).mul (measurable_shigaXi j k₂)))
        (C := CF * (CA k₁ * CA k₂)) fun ω ↦ ?_
      rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_shigaXi, abs_shigaXi, mul_one, mul_one]
      exact mul_le_mul (hCF ω) (mul_le_mul (hCA k₁ ω) (hCA k₂ ω) (abs_nonneg _) hCA1)
        (by positivity) hCF0
  have hBB_int : ∀ k₁ k₂, Integrable (fun ω ↦
      (F ω * (B k₁ ω * B k₂ ω)) * (shigaEta j k₁ ω * shigaEta j k₂ ω)) shigaCoinMeasure :=
    fun k₁ k₂ ↦ by
      have hCB1 : 0 ≤ CB k₁ := (abs_nonneg _).trans (hCB k₁ (fun _ ↦ false))
      refine integrable_of_bounded_meas
        ((hF.measurable.mul ((hFB k₁).measurable.mul (hFB k₂).measurable)).mul
          ((measurable_shigaEta j k₁).mul (measurable_shigaEta j k₂)))
        (C := CF * (CB k₁ * CB k₂)) fun ω ↦ ?_
      rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_shigaEta, abs_shigaEta, mul_one, mul_one]
      exact mul_le_mul (hCF ω) (mul_le_mul (hCB k₁ ω) (hCB k₂ ω) (abs_nonneg _) hCB1)
        (by positivity) hCF0
  have hAB_int : ∀ k₁ k₂, Integrable (fun ω ↦
      (F ω * (A k₁ ω * B k₂ ω)) * (shigaXi j k₁ ω * shigaEta j k₂ ω)) shigaCoinMeasure :=
    fun k₁ k₂ ↦ by
      have hCA1 : 0 ≤ CA k₁ := (abs_nonneg _).trans (hCA k₁ (fun _ ↦ false))
      refine integrable_of_bounded_meas
        ((hF.measurable.mul ((hFA k₁).measurable.mul (hFB k₂).measurable)).mul
          ((measurable_shigaXi j k₁).mul (measurable_shigaEta j k₂)))
        (C := CF * (CA k₁ * CB k₂)) fun ω ↦ ?_
      rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_shigaXi, abs_shigaEta, mul_one, mul_one]
      exact mul_le_mul (hCF ω) (mul_le_mul (hCA k₁ ω) (hCB k₂ ω) (abs_nonneg _) hCA1)
        (by positivity) hCF0
  have hexp : ∀ ω, F ω * (shigaDiscMartStep γ u₀ b h M_h n φ j ω) ^ 2 =
      δ * ((∑ k₁ ∈ range (n + 1), ∑ k₂ ∈ range (n + 1),
          (F ω * (A k₁ ω * A k₂ ω)) * (shigaXi j k₁ ω * shigaXi j k₂ ω)) +
        (∑ k₁ ∈ range (n + 1), ∑ k₂ ∈ range (n + 1),
          (F ω * (B k₁ ω * B k₂ ω)) * (shigaEta j k₁ ω * shigaEta j k₂ ω)) +
        2 * ∑ k₁ ∈ range (n + 1), ∑ k₂ ∈ range (n + 1),
          (F ω * (A k₁ ω * B k₂ ω)) * (shigaXi j k₁ ω * shigaEta j k₂ ω)) := fun ω ↦ by
    unfold shigaDiscMartStep
    rw [mul_pow, sq_sqrt hδpos.le, ← mul_assoc, mul_comm (F ω) δ, mul_assoc]
    congr 1
    set SA : ℝ := ∑ k ∈ range (n + 1), A k ω * shigaXi j k ω
    set SB : ℝ := ∑ k ∈ range (n + 1), B k ω * shigaEta j k ω
    have hsq : F ω * (SA + SB) ^ 2 = F ω * SA ^ 2 + F ω * SB ^ 2 + 2 * (F ω * (SA * SB)) := by
      ring
    rw [hsq]
    have hSA2 : F ω * SA ^ 2 = ∑ k₁ ∈ range (n + 1), ∑ k₂ ∈ range (n + 1),
        (F ω * (A k₁ ω * A k₂ ω)) * (shigaXi j k₁ ω * shigaXi j k₂ ω) := by
      rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k₁ _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k₂ _ ↦ by ring
    have hSB2 : F ω * SB ^ 2 = ∑ k₁ ∈ range (n + 1), ∑ k₂ ∈ range (n + 1),
        (F ω * (B k₁ ω * B k₂ ω)) * (shigaEta j k₁ ω * shigaEta j k₂ ω) := by
      rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k₁ _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k₂ _ ↦ by ring
    have hSAB : F ω * (SA * SB) = ∑ k₁ ∈ range (n + 1), ∑ k₂ ∈ range (n + 1),
        (F ω * (A k₁ ω * B k₂ ω)) * (shigaXi j k₁ ω * shigaEta j k₂ ω) := by
      rw [Finset.sum_mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k₁ _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k₂ _ ↦ by ring
    rw [hSA2, hSB2, hSAB]
  have hI1 : Integrable (fun ω ↦ ∑ k₁ ∈ range (n + 1), ∑ k₂ ∈ range (n + 1),
      (F ω * (A k₁ ω * A k₂ ω)) * (shigaXi j k₁ ω * shigaXi j k₂ ω)) shigaCoinMeasure :=
    integrable_finsetSum _ fun k₁ _ ↦ integrable_finsetSum _ fun k₂ _ ↦ hAA_int k₁ k₂
  have hI2 : Integrable (fun ω ↦ ∑ k₁ ∈ range (n + 1), ∑ k₂ ∈ range (n + 1),
      (F ω * (B k₁ ω * B k₂ ω)) * (shigaEta j k₁ ω * shigaEta j k₂ ω)) shigaCoinMeasure :=
    integrable_finsetSum _ fun k₁ _ ↦ integrable_finsetSum _ fun k₂ _ ↦ hBB_int k₁ k₂
  have hI3 : Integrable (fun ω ↦ ∑ k₁ ∈ range (n + 1), ∑ k₂ ∈ range (n + 1),
      (F ω * (A k₁ ω * B k₂ ω)) * (shigaXi j k₁ ω * shigaEta j k₂ ω)) shigaCoinMeasure :=
    integrable_finsetSum _ fun k₁ _ ↦ integrable_finsetSum _ fun k₂ _ ↦ hAB_int k₁ k₂
  have hI12 : Integrable (fun ω ↦
      (∑ k₁ ∈ range (n + 1), ∑ k₂ ∈ range (n + 1),
        (F ω * (A k₁ ω * A k₂ ω)) * (shigaXi j k₁ ω * shigaXi j k₂ ω)) +
      (∑ k₁ ∈ range (n + 1), ∑ k₂ ∈ range (n + 1),
        (F ω * (B k₁ ω * B k₂ ω)) * (shigaEta j k₁ ω * shigaEta j k₂ ω))) shigaCoinMeasure :=
    hI1.add hI2
  simp_rw [hexp]
  rw [integral_const_mul]
  congr 1
  rw [integral_add hI12 (hI3.const_mul 2), integral_add hI1 hI2, integral_const_mul]
  have hval1 : ∫ ω, (∑ k₁ ∈ range (n + 1), ∑ k₂ ∈ range (n + 1),
        (F ω * (A k₁ ω * A k₂ ω)) * (shigaXi j k₁ ω * shigaXi j k₂ ω)) ∂shigaCoinMeasure =
      ∑ k ∈ range (n + 1), ∫ ω, F ω * (A k ω) ^ 2 ∂shigaCoinMeasure := by
    rw [integral_finsetSum _ fun k₁ _ ↦ integrable_finsetSum _ fun k₂ _ ↦ hAA_int k₁ k₂]
    refine Finset.sum_congr rfl fun k₁ hk₁ ↦ ?_
    rw [integral_finsetSum _ fun k₂ _ ↦ hAA_int k₁ k₂]
    have hdiag : ∀ k₂ ∈ range (n + 1),
        ∫ ω, (F ω * (A k₁ ω * A k₂ ω)) * (shigaXi j k₁ ω * shigaXi j k₂ ω) ∂shigaCoinMeasure =
          if k₁ = k₂ then ∫ ω, F ω * (A k₁ ω) ^ 2 ∂shigaCoinMeasure else 0 := fun k₂ _ ↦ by
      have h := (hF.mul ((hFA k₁).mul (hFA k₂))).integral_mul_rademacher_mul
        (p₁ := (j, k₁, false)) (p₂ := (j, k₂, false)) (by simp)
      by_cases hkeq : k₁ = k₂
      · subst hkeq; simp only [↓reduceIte, sq] at h ⊢; exact h
      · have hpne : (j, k₁, false) ≠ (j, k₂, false) :=
          fun he ↦ hkeq (Prod.mk.inj (Prod.mk.inj he).2).1
        simp only [hkeq, hpne, ↓reduceIte] at h ⊢; exact h
    rw [Finset.sum_congr rfl hdiag, Finset.sum_ite_eq]; simp [hk₁]
  have hval2 : ∫ ω, (∑ k₁ ∈ range (n + 1), ∑ k₂ ∈ range (n + 1),
        (F ω * (B k₁ ω * B k₂ ω)) * (shigaEta j k₁ ω * shigaEta j k₂ ω)) ∂shigaCoinMeasure =
      ∑ k ∈ range (n + 1), ∫ ω, F ω * (B k ω) ^ 2 ∂shigaCoinMeasure := by
    rw [integral_finsetSum _ fun k₁ _ ↦ integrable_finsetSum _ fun k₂ _ ↦ hBB_int k₁ k₂]
    refine Finset.sum_congr rfl fun k₁ hk₁ ↦ ?_
    rw [integral_finsetSum _ fun k₂ _ ↦ hBB_int k₁ k₂]
    have hdiag : ∀ k₂ ∈ range (n + 1),
        ∫ ω, (F ω * (B k₁ ω * B k₂ ω)) * (shigaEta j k₁ ω * shigaEta j k₂ ω) ∂shigaCoinMeasure =
          if k₁ = k₂ then ∫ ω, F ω * (B k₁ ω) ^ 2 ∂shigaCoinMeasure else 0 := fun k₂ _ ↦ by
      have h := (hF.mul ((hFB k₁).mul (hFB k₂))).integral_mul_rademacher_mul
        (p₁ := (j, k₁, true)) (p₂ := (j, k₂, true)) (by simp)
      by_cases hkeq : k₁ = k₂
      · subst hkeq; simp only [↓reduceIte, sq] at h ⊢; exact h
      · have hpne : (j, k₁, true) ≠ (j, k₂, true) :=
          fun he ↦ hkeq (Prod.mk.inj (Prod.mk.inj he).2).1
        simp only [hkeq, hpne, ↓reduceIte] at h ⊢; exact h
    rw [Finset.sum_congr rfl hdiag, Finset.sum_ite_eq]; simp [hk₁]
  have hval3 : ∫ ω, (∑ k₁ ∈ range (n + 1), ∑ k₂ ∈ range (n + 1),
        (F ω * (A k₁ ω * B k₂ ω)) * (shigaXi j k₁ ω * shigaEta j k₂ ω)) ∂shigaCoinMeasure = 0 := by
    rw [integral_finsetSum _ fun k₁ _ ↦ integrable_finsetSum _ fun k₂ _ ↦ hAB_int k₁ k₂]
    refine Finset.sum_eq_zero fun k₁ _ ↦ ?_
    rw [integral_finsetSum _ fun k₂ _ ↦ hAB_int k₁ k₂]
    refine Finset.sum_eq_zero fun k₂ _ ↦ ?_
    have h := (hF.mul ((hFA k₁).mul (hFB k₂))).integral_mul_rademacher_mul
      (p₁ := (j, k₁, false)) (p₂ := (j, k₂, true)) (by simp)
    have hpne : (j, k₁, false) ≠ (j, k₂, true) := by simp
    simp only [hpne, ↓reduceIte] at h
    exact h
  have hAsq_int : ∀ k, Integrable (fun ω ↦ F ω * (A k ω) ^ 2) shigaCoinMeasure := fun k ↦ by
    refine integrable_of_bounded_meas (hF.measurable.mul ((hFA k).measurable.pow_const 2))
      (C := CF * (CA k) ^ 2) fun ω ↦ ?_
    rw [abs_mul, abs_pow]
    exact mul_le_mul (hCF ω) (pow_le_pow_left₀ (abs_nonneg _) (hCA k ω) 2) (by positivity) hCF0
  have hBsq_int : ∀ k, Integrable (fun ω ↦ F ω * (B k ω) ^ 2) shigaCoinMeasure := fun k ↦ by
    refine integrable_of_bounded_meas (hF.measurable.mul ((hFB k).measurable.pow_const 2))
      (C := CF * (CB k) ^ 2) fun ω ↦ ?_
    rw [abs_mul, abs_pow]
    exact mul_le_mul (hCF ω) (pow_le_pow_left₀ (abs_nonneg _) (hCB k ω) 2) (by positivity) hCF0
  rw [hval1, hval2, hval3, mul_zero, add_zero, ← integral_finsetSum _ fun k _ ↦ hAsq_int k,
    ← integral_finsetSum _ fun k _ ↦ hBsq_int k,
    ← integral_add (integrable_finsetSum _ fun k _ ↦ hAsq_int k)
      (integrable_finsetSum _ fun k _ ↦ hBsq_int k)]
  refine integral_congr_ae (.of_forall fun ω ↦ ?_)
  dsimp only
  rw [mul_add, Finset.mul_sum, Finset.mul_sum]

/-- Exact discrete quadratic-variation identity for `shigaDiscMart`. -/
theorem integral_mul_shigaDiscMart_sq_sub (γ : ℝ) (u₀ : ℝ → ℝ)
    (b : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume : Measure ℝ)))
    (h : ℕ → ℝ → ℝ) (M_h : ℝ) (n : ℕ) (φ : ℝ → ℝ) {m₁ m₂ : ℕ} (hm : m₁ ≤ m₂)
    {F : ShigaCoin → ℝ} (hF : FactorsThroughSet (shigaPastSet m₁) F)
    {CF : ℝ} (hCF : ∀ ω, |F ω| ≤ CF) :
    ∫ ω, F ω * ((shigaDiscMart γ u₀ b h M_h n φ m₂ ω) ^ 2 -
      (shigaDiscMart γ u₀ b h M_h n φ m₁ ω) ^ 2) ∂shigaCoinMeasure =
      ∑ j ∈ Finset.Ico m₁ m₂, shigaStepSize b M_h n *
        ∫ ω, F ω * (∑ k ∈ range (n + 1), (shigaDiscA γ u₀ b h M_h n φ j k ω) ^ 2 +
          ∑ k ∈ range (n + 1), (shigaDiscB γ u₀ b h M_h n φ j k ω) ^ 2) ∂shigaCoinMeasure := by
  have hCF0 : 0 ≤ CF := (abs_nonneg _).trans (hCF (fun _ ↦ false))
  have hstep : ∀ j, m₁ ≤ j →
      ∫ ω, F ω * ((shigaDiscMart γ u₀ b h M_h n φ (j + 1) ω) ^ 2 -
        (shigaDiscMart γ u₀ b h M_h n φ j ω) ^ 2) ∂shigaCoinMeasure =
      shigaStepSize b M_h n *
        ∫ ω, F ω * (∑ k ∈ range (n + 1), (shigaDiscA γ u₀ b h M_h n φ j k ω) ^ 2 +
          ∑ k ∈ range (n + 1), (shigaDiscB γ u₀ b h M_h n φ j k ω) ^ 2) ∂shigaCoinMeasure := by
    intro j hmj
    obtain ⟨CM, hCM⟩ := exists_abs_le_shigaDiscMart γ u₀ b h M_h n φ j
    obtain ⟨CS, hCS⟩ := exists_abs_le_shigaDiscMartStep γ u₀ b h M_h n φ j
    have hCM0 : 0 ≤ CM := (abs_nonneg _).trans (hCM (fun _ ↦ false))
    have hCS0 : 0 ≤ CS := (abs_nonneg _).trans (hCS (fun _ ↦ false))
    have hF_j : FactorsThroughSet (shigaPastSet j) F := hF.mono (shigaPastSet_mono hmj)
    have hFM_j : FactorsThroughSet (shigaPastSet j)
        (fun ω ↦ 2 * (F ω * shigaDiscMart γ u₀ b h M_h n φ j ω)) :=
      (hF_j.mul (factorsThroughSet_shigaDiscMart γ u₀ b h M_h n φ j)).const_mul 2
    have hFM_bd : ∀ ω, |2 * (F ω * shigaDiscMart γ u₀ b h M_h n φ j ω)| ≤ 2 * (CF * CM) :=
      fun ω ↦ by
        rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), abs_mul]
        exact mul_le_mul_of_nonneg_left (mul_le_mul (hCF ω) (hCM ω) (abs_nonneg _) hCF0)
          (by norm_num)
    have hrew : (fun ω ↦ F ω * ((shigaDiscMart γ u₀ b h M_h n φ (j + 1) ω) ^ 2 -
          (shigaDiscMart γ u₀ b h M_h n φ j ω) ^ 2)) =
        fun ω ↦ (2 * (F ω * shigaDiscMart γ u₀ b h M_h n φ j ω)) *
          shigaDiscMartStep γ u₀ b h M_h n φ j ω +
          F ω * (shigaDiscMartStep γ u₀ b h M_h n φ j ω) ^ 2 := by
      ext ω; rw [shigaDiscMart_succ]; ring
    have hint1 : Integrable (fun ω ↦ (2 * (F ω * shigaDiscMart γ u₀ b h M_h n φ j ω)) *
        shigaDiscMartStep γ u₀ b h M_h n φ j ω) shigaCoinMeasure := by
      refine integrable_of_bounded_meas
        (hFM_j.measurable.mul
          (factorsThroughSet_shigaDiscMartStep γ u₀ b h M_h n φ (Nat.lt_succ_self j)).measurable)
        (C := (2 * (CF * CM)) * CS) fun ω ↦ ?_
      rw [abs_mul]; exact mul_le_mul (hFM_bd ω) (hCS ω) (abs_nonneg _) (by positivity)
    have hint2 : Integrable (fun ω ↦ F ω * (shigaDiscMartStep γ u₀ b h M_h n φ j ω) ^ 2)
        shigaCoinMeasure := by
      refine integrable_of_bounded_meas
        (hF.measurable.mul
          ((factorsThroughSet_shigaDiscMartStep γ u₀ b h M_h n φ
            (Nat.lt_succ_self j)).measurable.pow_const 2))
        (C := CF * CS ^ 2) fun ω ↦ ?_
      rw [abs_mul, abs_pow]
      exact mul_le_mul (hCF ω) (pow_le_pow_left₀ (abs_nonneg _) (hCS ω) 2) (by positivity) hCF0
    rw [hrew, integral_add hint1 hint2,
      integral_mul_shigaDiscMartStep_eq_zero γ u₀ b h M_h n φ j hFM_j hFM_bd, zero_add]
    exact integral_mul_shigaDiscMartStep_sq γ u₀ b h M_h n φ j hF_j hCF
  have htele : ∀ ω, F ω * ((shigaDiscMart γ u₀ b h M_h n φ m₂ ω) ^ 2 -
        (shigaDiscMart γ u₀ b h M_h n φ m₁ ω) ^ 2) =
      ∑ j ∈ Finset.Ico m₁ m₂, F ω * ((shigaDiscMart γ u₀ b h M_h n φ (j + 1) ω) ^ 2 -
        (shigaDiscMart γ u₀ b h M_h n φ j ω) ^ 2) := fun ω ↦ by
    rw [← Finset.mul_sum, sum_Ico_sub_eq (fun j ↦ (shigaDiscMart γ u₀ b h M_h n φ j ω) ^ 2) hm]
  simp_rw [htele]
  have hint_step : ∀ j ∈ Finset.Ico m₁ m₂, Integrable (fun ω ↦
      F ω * ((shigaDiscMart γ u₀ b h M_h n φ (j + 1) ω) ^ 2 -
        (shigaDiscMart γ u₀ b h M_h n φ j ω) ^ 2)) shigaCoinMeasure := fun j _ ↦ by
    obtain ⟨C1, hC1⟩ := exists_abs_le_shigaDiscMart γ u₀ b h M_h n φ (j + 1)
    obtain ⟨C2, hC2⟩ := exists_abs_le_shigaDiscMart γ u₀ b h M_h n φ j
    refine integrable_of_bounded_meas
      (hF.measurable.mul
        (((factorsThroughSet_shigaDiscMart γ u₀ b h M_h n φ (j + 1)).measurable.pow_const 2).sub
          ((factorsThroughSet_shigaDiscMart γ u₀ b h M_h n φ j).measurable.pow_const 2)))
      (C := CF * (C1 ^ 2 + C2 ^ 2)) fun ω ↦ ?_
    rw [abs_mul]
    refine mul_le_mul (hCF ω) ?_ (abs_nonneg _) hCF0
    calc |(shigaDiscMart γ u₀ b h M_h n φ (j + 1) ω) ^ 2 -
            (shigaDiscMart γ u₀ b h M_h n φ j ω) ^ 2|
        ≤ |(shigaDiscMart γ u₀ b h M_h n φ (j + 1) ω) ^ 2| +
          |(shigaDiscMart γ u₀ b h M_h n φ j ω) ^ 2| := abs_sub _ _
      _ = |shigaDiscMart γ u₀ b h M_h n φ (j + 1) ω| ^ 2 +
          |shigaDiscMart γ u₀ b h M_h n φ j ω| ^ 2 := by rw [abs_pow, abs_pow]
      _ ≤ C1 ^ 2 + C2 ^ 2 := add_le_add (pow_le_pow_left₀ (abs_nonneg _) (hC1 ω) 2)
          (pow_le_pow_left₀ (abs_nonneg _) (hC2 ω) 2)
  rw [integral_finsetSum _ hint_step]
  exact Finset.sum_congr rfl fun j hj ↦ hstep j (Finset.mem_Ico.1 hj).1

private lemma integral_mul_shigaDiscMart_mul_walk_sub_aux (γ : ℝ) (u₀ : ℝ → ℝ)
    (b : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume : Measure ℝ)))
    (h : ℕ → ℝ → ℝ) (M_h : ℝ) (n : ℕ) (φ : ℝ → ℝ) (k : ℕ) (channel : Bool)
    {m₁ m₂ : ℕ} (hm : m₁ ≤ m₂)
    {F : ShigaCoin → ℝ} (hF : FactorsThroughSet (shigaPastSet m₁) F)
    {CF : ℝ} (hCF : ∀ ω, |F ω| ≤ CF) :
    let Wg : ℕ → ShigaCoin → ℝ := fun m ω ↦
      √(shigaStepSize b M_h n) * ∑ j ∈ range m, rademacherVal (ω (j, k, channel))
    ∫ ω, F ω * (shigaDiscMart γ u₀ b h M_h n φ m₂ ω * Wg m₂ ω -
      shigaDiscMart γ u₀ b h M_h n φ m₁ ω * Wg m₁ ω) ∂shigaCoinMeasure =
      if k < n + 1 then
        ∑ j ∈ Finset.Ico m₁ m₂, shigaStepSize b M_h n *
          ∫ ω, F ω * (if channel then shigaDiscB γ u₀ b h M_h n φ j k ω
            else shigaDiscA γ u₀ b h M_h n φ j k ω) ∂shigaCoinMeasure
      else 0 := by
  intro Wg
  set δ : ℝ := shigaStepSize b M_h n
  have hδpos : 0 < δ := shigaStepSize_pos b M_h n
  have hCF0 : 0 ≤ CF := (abs_nonneg _).trans (hCF (fun _ ↦ false))
  have hWg_fac : ∀ m, FactorsThroughSet (shigaPastSet m) (Wg m) := fun m ↦
    FactorsThroughSet.const_mul _ (FactorsThroughSet.finset_sum _ fun j hj ↦
      FactorsThroughSet.eval_rademacher (mem_shigaPastSet.2 (Finset.mem_range.1 hj)))
  have hWg_bd : ∀ m ω, |Wg m ω| ≤ √δ * (m : ℝ) := fun m ω ↦ by
    dsimp only [Wg]
    rw [abs_mul, abs_of_nonneg (sqrt_nonneg _)]
    refine mul_le_mul_of_nonneg_left ?_ (sqrt_nonneg _)
    calc |∑ j ∈ range m, rademacherVal (ω (j, k, channel))|
        ≤ ∑ j ∈ range m, |rademacherVal (ω (j, k, channel))| := Finset.abs_sum_le_sum_abs _ _
      _ = (m : ℝ) := by simp [abs_rademacherVal]
  have hWg_succ : ∀ j ω, Wg (j + 1) ω = Wg j ω + √δ * rademacherVal (ω (j, k, channel)) :=
    fun j ω ↦ by dsimp only [Wg]; rw [Finset.sum_range_succ, mul_add]
  have hrad_meas : ∀ j, Measurable (fun ω : ShigaCoin ↦ rademacherVal (ω (j, k, channel))) :=
    fun j ↦ measurable_rademacherVal.comp (measurable_pi_apply _)
  have hstep : ∀ j, m₁ ≤ j →
      ∫ ω, F ω * (shigaDiscMart γ u₀ b h M_h n φ (j + 1) ω * Wg (j + 1) ω -
        shigaDiscMart γ u₀ b h M_h n φ j ω * Wg j ω) ∂shigaCoinMeasure =
      if k < n + 1 then
        δ * ∫ ω, F ω * (if channel then shigaDiscB γ u₀ b h M_h n φ j k ω
          else shigaDiscA γ u₀ b h M_h n φ j k ω) ∂shigaCoinMeasure
      else 0 := by
    intro j hmj
    have hF_j : FactorsThroughSet (shigaPastSet j) F := hF.mono (shigaPastSet_mono hmj)
    have hM_j := factorsThroughSet_shigaDiscMart γ u₀ b h M_h n φ j
    obtain ⟨CM, hCM⟩ := exists_abs_le_shigaDiscMart γ u₀ b h M_h n φ j
    obtain ⟨CS, hCS⟩ := exists_abs_le_shigaDiscMartStep γ u₀ b h M_h n φ j
    have hCM0 : 0 ≤ CM := (abs_nonneg _).trans (hCM (fun _ ↦ false))
    have hCS0 : 0 ≤ CS := (abs_nonneg _).trans (hCS (fun _ ↦ false))
    set CW : ℝ := √δ * (j : ℝ)
    have hrew : (fun ω ↦ F ω * (shigaDiscMart γ u₀ b h M_h n φ (j + 1) ω * Wg (j + 1) ω -
          shigaDiscMart γ u₀ b h M_h n φ j ω * Wg j ω)) =
        fun ω ↦ ((√δ * (F ω * shigaDiscMart γ u₀ b h M_h n φ j ω)) *
            rademacherVal (ω (j, k, channel)) +
          (F ω * Wg j ω) * shigaDiscMartStep γ u₀ b h M_h n φ j ω) +
          F ω * (shigaDiscMartStep γ u₀ b h M_h n φ j ω *
            (√δ * rademacherVal (ω (j, k, channel)))) := by
      ext ω; rw [shigaDiscMart_succ, hWg_succ]; ring
    have hint1 : Integrable (fun ω ↦
        (√δ * (F ω * shigaDiscMart γ u₀ b h M_h n φ j ω)) *
          rademacherVal (ω (j, k, channel))) shigaCoinMeasure := by
      refine integrable_of_bounded_meas
        (((hF_j.mul hM_j).const_mul (√δ)).measurable.mul (hrad_meas j))
        (C := √δ * (CF * CM)) fun ω ↦ ?_
      rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (sqrt_nonneg _), abs_rademacherVal, mul_one]
      exact mul_le_mul_of_nonneg_left (mul_le_mul (hCF ω) (hCM ω) (abs_nonneg _) hCF0)
        (sqrt_nonneg _)
    have hint2 : Integrable (fun ω ↦
        (F ω * Wg j ω) * shigaDiscMartStep γ u₀ b h M_h n φ j ω) shigaCoinMeasure := by
      refine integrable_of_bounded_meas
        ((hF_j.mul (hWg_fac j)).measurable.mul
          (factorsThroughSet_shigaDiscMartStep γ u₀ b h M_h n φ (Nat.lt_succ_self j)).measurable)
        (C := (CF * CW) * CS) fun ω ↦ ?_
      rw [abs_mul, abs_mul]
      exact mul_le_mul (mul_le_mul (hCF ω) (hWg_bd j ω) (abs_nonneg _) hCF0) (hCS ω)
        (abs_nonneg _) (by positivity)
    have hint12 : Integrable (fun ω ↦
        (√δ * (F ω * shigaDiscMart γ u₀ b h M_h n φ j ω)) *
          rademacherVal (ω (j, k, channel)) +
        (F ω * Wg j ω) * shigaDiscMartStep γ u₀ b h M_h n φ j ω) shigaCoinMeasure :=
      hint1.add hint2
    have hint3 : Integrable (fun ω ↦
        F ω * (shigaDiscMartStep γ u₀ b h M_h n φ j ω *
          (√δ * rademacherVal (ω (j, k, channel))))) shigaCoinMeasure := by
      refine integrable_of_bounded_meas
        (hF_j.measurable.mul
          ((factorsThroughSet_shigaDiscMartStep γ u₀ b h M_h n φ
              (Nat.lt_succ_self j)).measurable.mul
            (measurable_const.mul (hrad_meas j))))
        (C := CF * (CS * √δ)) fun ω ↦ ?_
      rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (sqrt_nonneg _), abs_rademacherVal, mul_one]
      exact mul_le_mul (hCF ω) (mul_le_mul_of_nonneg_right (hCS ω) (sqrt_nonneg _))
        (by positivity) hCF0
    rw [hrew, integral_add hint12 hint3, integral_add hint1 hint2]
    have hz1 : ∫ ω, (√δ * (F ω * shigaDiscMart γ u₀ b h M_h n φ j ω)) *
        rademacherVal (ω (j, k, channel)) ∂shigaCoinMeasure = 0 :=
      ((hF_j.mul hM_j).const_mul (√δ)).integral_mul_rademacher_eq_zero
        (p := (j, k, channel)) (by simp)
    have hz2 : ∫ ω, (F ω * Wg j ω) * shigaDiscMartStep γ u₀ b h M_h n φ j ω
        ∂shigaCoinMeasure = 0 :=
      integral_mul_shigaDiscMartStep_eq_zero γ u₀ b h M_h n φ j (hF_j.mul (hWg_fac j))
        (CF := CF * CW) fun ω ↦ by
          rw [abs_mul]; exact mul_le_mul (hCF ω) (hWg_bd j ω) (abs_nonneg _) hCF0
    rw [hz1, hz2, add_zero, zero_add]
    choose CA hCA using exists_abs_le_shigaDiscA γ u₀ b h M_h n φ j
    choose CB hCB using exists_abs_le_shigaDiscB γ u₀ b h M_h n φ j
    have hA_int : ∀ l, Integrable (fun ω ↦
        (F ω * shigaDiscA γ u₀ b h M_h n φ j l ω) *
          (shigaXi j l ω * rademacherVal (ω (j, k, channel)))) shigaCoinMeasure := fun l ↦ by
      refine integrable_of_bounded_meas
        ((hF_j.measurable.mul
          (factorsThroughSet_shigaDiscA γ u₀ b h M_h n φ le_rfl l).measurable).mul
          ((measurable_shigaXi j l).mul (hrad_meas j)))
        (C := CF * CA l) fun ω ↦ ?_
      rw [abs_mul, abs_mul, abs_mul, abs_shigaXi, abs_rademacherVal, mul_one, mul_one]
      exact mul_le_mul (hCF ω) (hCA l ω) (abs_nonneg _) hCF0
    have hB_int : ∀ l, Integrable (fun ω ↦
        (F ω * shigaDiscB γ u₀ b h M_h n φ j l ω) *
          (shigaEta j l ω * rademacherVal (ω (j, k, channel)))) shigaCoinMeasure := fun l ↦ by
      refine integrable_of_bounded_meas
        ((hF_j.measurable.mul
          (factorsThroughSet_shigaDiscB γ u₀ b h M_h n φ le_rfl l).measurable).mul
          ((measurable_shigaEta j l).mul (hrad_meas j)))
        (C := CF * CB l) fun ω ↦ ?_
      rw [abs_mul, abs_mul, abs_mul, abs_shigaEta, abs_rademacherVal, mul_one, mul_one]
      exact mul_le_mul (hCF ω) (hCB l ω) (abs_nonneg _) hCF0
    have hexp3 : ∀ ω, F ω * (shigaDiscMartStep γ u₀ b h M_h n φ j ω *
          (√δ * rademacherVal (ω (j, k, channel)))) =
        δ * ((∑ l ∈ range (n + 1), (F ω * shigaDiscA γ u₀ b h M_h n φ j l ω) *
            (shigaXi j l ω * rademacherVal (ω (j, k, channel)))) +
          (∑ l ∈ range (n + 1), (F ω * shigaDiscB γ u₀ b h M_h n φ j l ω) *
            (shigaEta j l ω * rademacherVal (ω (j, k, channel))))) := fun ω ↦ by
      unfold shigaDiscMartStep
      have hsq : √δ * √δ = δ := Real.mul_self_sqrt hδpos.le
      set SA : ℝ := ∑ l ∈ range (n + 1), shigaDiscA γ u₀ b h M_h n φ j l ω * shigaXi j l ω
      set SB : ℝ := ∑ l ∈ range (n + 1), shigaDiscB γ u₀ b h M_h n φ j l ω * shigaEta j l ω
      set r : ℝ := rademacherVal (ω (j, k, channel))
      calc F ω * ((√δ * (SA + SB)) * (√δ * r))
          = (√δ * √δ) * (F ω * SA * r + F ω * SB * r) := by ring
        _ = δ * ((∑ l ∈ range (n + 1), (F ω * shigaDiscA γ u₀ b h M_h n φ j l ω) *
              (shigaXi j l ω * r)) +
            (∑ l ∈ range (n + 1), (F ω * shigaDiscB γ u₀ b h M_h n φ j l ω) *
              (shigaEta j l ω * r))) := by
            rw [hsq]; congr 1; congr 1
            · rw [Finset.mul_sum, Finset.sum_mul]
              exact Finset.sum_congr rfl fun l _ ↦ by ring
            · rw [Finset.mul_sum, Finset.sum_mul]
              exact Finset.sum_congr rfl fun l _ ↦ by ring
    simp_rw [hexp3]
    rw [integral_const_mul,
      integral_add (integrable_finsetSum _ fun l _ ↦ hA_int l)
        (integrable_finsetSum _ fun l _ ↦ hB_int l),
      integral_finsetSum _ fun l _ ↦ hA_int l, integral_finsetSum _ fun l _ ↦ hB_int l]
    cases channel
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hB0 : ∑ l ∈ range (n + 1), ∫ ω, (F ω * shigaDiscB γ u₀ b h M_h n φ j l ω) *
          (shigaEta j l ω * rademacherVal (ω (j, k, false))) ∂shigaCoinMeasure = 0 := by
        refine Finset.sum_eq_zero fun l _ ↦ ?_
        have h := (hF_j.mul
          (factorsThroughSet_shigaDiscB γ u₀ b h M_h n φ le_rfl l)).integral_mul_rademacher_mul
          (p₁ := (j, l, true)) (p₂ := (j, k, false)) (by simp)
        have hpne : (j, l, true) ≠ (j, k, false) := by simp
        simp only [hpne, ↓reduceIte] at h
        exact h
      have hA_diag : ∀ l ∈ range (n + 1),
          ∫ ω, (F ω * shigaDiscA γ u₀ b h M_h n φ j l ω) *
            (shigaXi j l ω * rademacherVal (ω (j, k, false))) ∂shigaCoinMeasure =
          if l = k then ∫ ω, F ω * shigaDiscA γ u₀ b h M_h n φ j k ω ∂shigaCoinMeasure else 0 :=
        fun l _ ↦ by
          have h := (hF_j.mul
            (factorsThroughSet_shigaDiscA γ u₀ b h M_h n φ le_rfl l)).integral_mul_rademacher_mul
            (p₁ := (j, l, false)) (p₂ := (j, k, false)) (by simp)
          by_cases hlk : l = k
          · subst hlk; simp only [↓reduceIte] at h ⊢; exact h
          · have hpne : (j, l, false) ≠ (j, k, false) :=
              fun he ↦ hlk (Prod.mk.inj (Prod.mk.inj he).2).1
            simp only [hlk, hpne, ↓reduceIte] at h ⊢; exact h
      rw [hB0, add_zero, Finset.sum_congr rfl hA_diag, Finset.sum_ite_eq']
      by_cases hk : k < n + 1 <;> simp [hk]
    · simp only [↓reduceIte]
      have hA0 : ∑ l ∈ range (n + 1), ∫ ω, (F ω * shigaDiscA γ u₀ b h M_h n φ j l ω) *
          (shigaXi j l ω * rademacherVal (ω (j, k, true))) ∂shigaCoinMeasure = 0 := by
        refine Finset.sum_eq_zero fun l _ ↦ ?_
        have h := (hF_j.mul
          (factorsThroughSet_shigaDiscA γ u₀ b h M_h n φ le_rfl l)).integral_mul_rademacher_mul
          (p₁ := (j, l, false)) (p₂ := (j, k, true)) (by simp)
        have hpne : (j, l, false) ≠ (j, k, true) := by simp
        simp only [hpne, ↓reduceIte] at h
        exact h
      have hB_diag : ∀ l ∈ range (n + 1),
          ∫ ω, (F ω * shigaDiscB γ u₀ b h M_h n φ j l ω) *
            (shigaEta j l ω * rademacherVal (ω (j, k, true))) ∂shigaCoinMeasure =
          if l = k then ∫ ω, F ω * shigaDiscB γ u₀ b h M_h n φ j k ω ∂shigaCoinMeasure else 0 :=
        fun l _ ↦ by
          have h := (hF_j.mul
            (factorsThroughSet_shigaDiscB γ u₀ b h M_h n φ le_rfl l)).integral_mul_rademacher_mul
            (p₁ := (j, l, true)) (p₂ := (j, k, true)) (by simp)
          by_cases hlk : l = k
          · subst hlk; simp only [↓reduceIte] at h ⊢; exact h
          · have hpne : (j, l, true) ≠ (j, k, true) :=
              fun he ↦ hlk (Prod.mk.inj (Prod.mk.inj he).2).1
            simp only [hlk, hpne, ↓reduceIte] at h ⊢; exact h
      rw [hA0, zero_add, Finset.sum_congr rfl hB_diag, Finset.sum_ite_eq']
      by_cases hk : k < n + 1 <;> simp [hk]
  have htele : ∀ ω, F ω * (shigaDiscMart γ u₀ b h M_h n φ m₂ ω * Wg m₂ ω -
        shigaDiscMart γ u₀ b h M_h n φ m₁ ω * Wg m₁ ω) =
      ∑ j ∈ Finset.Ico m₁ m₂, F ω * (shigaDiscMart γ u₀ b h M_h n φ (j + 1) ω * Wg (j + 1) ω -
        shigaDiscMart γ u₀ b h M_h n φ j ω * Wg j ω) := fun ω ↦ by
    rw [← Finset.mul_sum,
      sum_Ico_sub_eq (fun j ↦ shigaDiscMart γ u₀ b h M_h n φ j ω * Wg j ω) hm]
  simp_rw [htele]
  have hint_step : ∀ j ∈ Finset.Ico m₁ m₂, Integrable (fun ω ↦
      F ω * (shigaDiscMart γ u₀ b h M_h n φ (j + 1) ω * Wg (j + 1) ω -
        shigaDiscMart γ u₀ b h M_h n φ j ω * Wg j ω)) shigaCoinMeasure := fun j _ ↦ by
    obtain ⟨C1, hC1⟩ := exists_abs_le_shigaDiscMart γ u₀ b h M_h n φ (j + 1)
    obtain ⟨C2, hC2⟩ := exists_abs_le_shigaDiscMart γ u₀ b h M_h n φ j
    have hC10 : 0 ≤ C1 := (abs_nonneg _).trans (hC1 (fun _ ↦ false))
    have hC20 : 0 ≤ C2 := (abs_nonneg _).trans (hC2 (fun _ ↦ false))
    refine integrable_of_bounded_meas
      (hF.measurable.mul
        (((factorsThroughSet_shigaDiscMart γ u₀ b h M_h n φ (j + 1)).measurable.mul
          (hWg_fac (j + 1)).measurable).sub
          ((factorsThroughSet_shigaDiscMart γ u₀ b h M_h n φ j).measurable.mul
            (hWg_fac j).measurable)))
      (C := CF * (C1 * (√δ * ((j + 1 : ℕ) : ℝ)) + C2 * (√δ * (j : ℝ)))) fun ω ↦ ?_
    rw [abs_mul]
    refine mul_le_mul (hCF ω) ?_ (abs_nonneg _) hCF0
    calc |shigaDiscMart γ u₀ b h M_h n φ (j + 1) ω * Wg (j + 1) ω -
            shigaDiscMart γ u₀ b h M_h n φ j ω * Wg j ω|
        ≤ |shigaDiscMart γ u₀ b h M_h n φ (j + 1) ω * Wg (j + 1) ω| +
          |shigaDiscMart γ u₀ b h M_h n φ j ω * Wg j ω| := abs_sub _ _
      _ = |shigaDiscMart γ u₀ b h M_h n φ (j + 1) ω| * |Wg (j + 1) ω| +
          |shigaDiscMart γ u₀ b h M_h n φ j ω| * |Wg j ω| :=
          congrArg₂ (· + ·) (abs_mul _ _) (abs_mul _ _)
      _ ≤ C1 * (√δ * ((j + 1 : ℕ) : ℝ)) + C2 * (√δ * (j : ℝ)) := add_le_add
          (mul_le_mul (hC1 ω) (hWg_bd (j + 1) ω) (abs_nonneg _) hC10)
          (mul_le_mul (hC2 ω) (hWg_bd j ω) (abs_nonneg _) hC20)
  rw [integral_finsetSum _ hint_step]
  by_cases hk : k < n + 1
  · simp only [hk, ↓reduceIte]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    simpa only [hk, ↓reduceIte] using hstep j (Finset.mem_Ico.1 hj).1
  · simp only [hk, ↓reduceIte]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    simpa only [hk, ↓reduceIte] using hstep j (Finset.mem_Ico.1 hj).1

/-- Exact discrete cross-variation identity between `shigaDiscMart` and `shigaWalkBeta` on grid
nodes `m₁ * δ_n ≤ m₂ * δ_n`. -/
theorem integral_mul_shigaDiscMart_mul_walkBeta_sub (γ : ℝ) (u₀ : ℝ → ℝ)
    (b : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume : Measure ℝ)))
    (h : ℕ → ℝ → ℝ) (M_h : ℝ) (n : ℕ) (φ : ℝ → ℝ) (k : ℕ) {m₁ m₂ : ℕ} (hm : m₁ ≤ m₂)
    {F : ShigaCoin → ℝ} (hF : FactorsThroughSet (shigaPastSet m₁) F)
    {CF : ℝ} (hCF : ∀ ω, |F ω| ≤ CF) :
    ∫ ω, F ω * (shigaDiscMart γ u₀ b h M_h n φ m₂ ω *
        shigaWalkBeta b M_h n k (shigaGridTime b M_h n m₂) ω -
      shigaDiscMart γ u₀ b h M_h n φ m₁ ω *
        shigaWalkBeta b M_h n k (shigaGridTime b M_h n m₁) ω) ∂shigaCoinMeasure =
      if k < n + 1 then
        ∑ j ∈ Finset.Ico m₁ m₂, shigaStepSize b M_h n *
          ∫ ω, F ω * shigaDiscA γ u₀ b h M_h n φ j k ω ∂shigaCoinMeasure
      else 0 := by
  simpa only [shigaWalkBeta_grid, shigaXi_def, Bool.false_eq_true, ↓reduceIte] using
    integral_mul_shigaDiscMart_mul_walk_sub_aux γ u₀ b h M_h n φ k false hm hF hCF

/-- Exact discrete cross-variation identity between `shigaDiscMart` and `shigaWalkW` on grid
nodes `m₁ * δ_n ≤ m₂ * δ_n`. -/
theorem integral_mul_shigaDiscMart_mul_walkW_sub (γ : ℝ) (u₀ : ℝ → ℝ)
    (b : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume : Measure ℝ)))
    (h : ℕ → ℝ → ℝ) (M_h : ℝ) (n : ℕ) (φ : ℝ → ℝ) (k : ℕ) {m₁ m₂ : ℕ} (hm : m₁ ≤ m₂)
    {F : ShigaCoin → ℝ} (hF : FactorsThroughSet (shigaPastSet m₁) F)
    {CF : ℝ} (hCF : ∀ ω, |F ω| ≤ CF) :
    ∫ ω, F ω * (shigaDiscMart γ u₀ b h M_h n φ m₂ ω *
        shigaWalkW b M_h n k (shigaGridTime b M_h n m₂) ω -
      shigaDiscMart γ u₀ b h M_h n φ m₁ ω *
        shigaWalkW b M_h n k (shigaGridTime b M_h n m₁) ω) ∂shigaCoinMeasure =
      if k < n + 1 then
        ∑ j ∈ Finset.Ico m₁ m₂, shigaStepSize b M_h n *
          ∫ ω, F ω * shigaDiscB γ u₀ b h M_h n φ j k ω ∂shigaCoinMeasure
      else 0 := by
  simpa only [shigaWalkW_grid, shigaEta_def, ↓reduceIte] using
    integral_mul_shigaDiscMart_mul_walk_sub_aux γ u₀ b h M_h n φ k true hm hF hCF

end DiscreteMartingale

end ProbabilityTheory.Shiga
