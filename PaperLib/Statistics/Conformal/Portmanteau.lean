module

public import PaperLib.Statistics.Conformal.Basic
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.Independence.Basic

import Mathlib.MeasureTheory.Measure.FiniteMeasurePi
import Mathlib.MeasureTheory.Measure.FiniteMeasureProd

/-!
# Strict Conformal Plausibility, Product Weak Convergence, and Rank Portmanteau

This module develops strict conformal plausibility contours, independent product weak convergence
along filters, and the exact topological frontier and Portmanteau convergence of rank tail-count
acceptance sets on `Fin m → ℝ`:

1. **Strict conformal plausibility contours
   (`PaperLib.ProbabilityTheory.strictConformalPlausibility`,
   `PaperLib.ProbabilityTheory.strictConformalRegion`)**: strict upper tail-count p-values, unit
   upper bounds, domination by tie-inclusive `conformalPlausibility`, strictly increasing score
   invariance, and membership equivalence with `rankTailGtSet`.
2. **Product weak convergence for independent random vectors**: binary and finite-product weak
   convergence (`PaperLib.MeasureTheory.TendstoInDistribution.prodMk_of_indepFun`,
   `PaperLib.MeasureTheory.TendstoInDistribution.pi_of_iIndepFun`) via
   `ProbabilityMeasure.continuous_prod` and `ProbabilityMeasure.continuous_pi`.
3. **Topological frontier of rank tail-count sets and Portmanteau convergence**: openness of
   `PaperLib.ProbabilityTheory.rankTailGtSet`, closedness of
   `PaperLib.ProbabilityTheory.rankTailGeSet`, exact interior
   (`PaperLib.ProbabilityTheory.interior_rankTailGeSet_eq`), exact closure
   (`PaperLib.ProbabilityTheory.closure_rankTailGtSet_eq`), tie-hyperplane inclusion of frontiers
   (`PaperLib.ProbabilityTheory.frontier_rankTailGeSet_subset`,
   `PaperLib.ProbabilityTheory.frontier_rankTailGtSet_subset`), and Portmanteau convergence under
   tie-free weak limits (`PaperLib.ProbabilityTheory.tendsto_measureReal_rankTailGeSet`,
   `PaperLib.ProbabilityTheory.tendsto_measureReal_rankTailGtSet`).

## Main declarations

- `PaperLib.ProbabilityTheory.strictConformalPlausibility`,
  `PaperLib.ProbabilityTheory.strictConformalRegion`,
  `PaperLib.ProbabilityTheory.mem_strictConformalRegion_iff`,
  `PaperLib.ProbabilityTheory.strictConformalRegion_subset_conformalRegion`.
- `PaperLib.MeasureTheory.TendstoInDistribution.prodMk_of_indepFun`,
  `PaperLib.MeasureTheory.TendstoInDistribution.prodMk_of_indepFun_prod`,
  `PaperLib.MeasureTheory.TendstoInDistribution.pi_of_iIndepFun`,
  `PaperLib.MeasureTheory.TendstoInDistribution.pi_of_iIndepFun_pi`.
- `PaperLib.ProbabilityTheory.rankTailGeSet`, `PaperLib.ProbabilityTheory.rankTailGtSet`,
  `PaperLib.ProbabilityTheory.isOpen_rankTailGtSet`,
  `PaperLib.ProbabilityTheory.isClosed_rankTailGeSet`,
  `PaperLib.ProbabilityTheory.interior_rankTailGeSet_eq`,
  `PaperLib.ProbabilityTheory.closure_rankTailGtSet_eq`,
  `PaperLib.ProbabilityTheory.frontier_rankTailGeSet_subset`,
  `PaperLib.ProbabilityTheory.frontier_rankTailGtSet_subset`,
  `PaperLib.ProbabilityTheory.tendsto_measureReal_rankTailGeSet`,
  `PaperLib.ProbabilityTheory.tendsto_measureReal_rankTailGtSet`,
  `PaperLib.ProbabilityTheory.measureReal_rankTailGeSet_eq_rankTailGtSet`.
-/

public section

open Filter Finset MeasureTheory PaperLib.Statistics.Conformal ProbabilityTheory Set Topology
open scoped ENNReal NNReal ProbabilityTheory

namespace PaperLib.ProbabilityTheory

/-! ### Strict Conformal Plausibility and Prediction Regions -/

section StrictConformal

variable {α : Type*} {n : ℕ}

/-- Strict conformal plausibility contour (p-value) counting strictly larger leave-one-out
scores than that of candidate `yNew : α` given calibration sample `y : Fin n → α`. -/
noncomputable def strictConformalPlausibility {α : Type*} (Δ : Multiset α → α → ℝ) {n : ℕ}
    (y : Fin n → α) (yNew : α) : ℝ :=
  ((n + 1 : ℕ) : ℝ)⁻¹ *
    ∑ i : Fin (n + 1), if conformalScore Δ (Fin.snoc y yNew) (Fin.last n) <
      conformalScore Δ (Fin.snoc y yNew) i then (1 : ℝ) else 0

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.strictConformalPlausibility`. -/
lemma strictConformalPlausibility_def (Δ : Multiset α → α → ℝ) (y : Fin n → α) (yNew : α) :
    strictConformalPlausibility Δ y yNew =
      ((n + 1 : ℕ) : ℝ)⁻¹ *
        ∑ i : Fin (n + 1), if conformalScore Δ (Fin.snoc y yNew) (Fin.last n) <
          conformalScore Δ (Fin.snoc y yNew) i then (1 : ℝ) else 0 := by
  rfl

/-- Nonnegativity of `PaperLib.ProbabilityTheory.strictConformalPlausibility`. -/
theorem strictConformalPlausibility_nonneg (Δ : Multiset α → α → ℝ) (y : Fin n → α)
    (yNew : α) : 0 ≤ strictConformalPlausibility Δ y yNew := by
  rw [strictConformalPlausibility_def]
  refine mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (Finset.sum_nonneg fun i _ ↦ ?_)
  split_ifs <;> norm_num

/-- Strict conformal plausibility is always bounded above by `n / (n + 1)`. -/
theorem strictConformalPlausibility_le_div (Δ : Multiset α → α → ℝ) (y : Fin n → α)
    (yNew : α) :
    strictConformalPlausibility Δ y yNew ≤ (n : ℝ) / ((n + 1 : ℕ) : ℝ) := by
  rw [strictConformalPlausibility_def]
  have h_erase :
      (∑ i : Fin (n + 1), if conformalScore Δ (Fin.snoc y yNew) (Fin.last n) <
        conformalScore Δ (Fin.snoc y yNew) i then (1 : ℝ) else 0) =
      ∑ i ∈ Finset.univ.erase (Fin.last n),
        if conformalScore Δ (Fin.snoc y yNew) (Fin.last n) <
          conformalScore Δ (Fin.snoc y yNew) i then (1 : ℝ) else 0 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (Fin.last n))]
    simp
  have h_sum :
      (∑ i ∈ Finset.univ.erase (Fin.last n),
        if conformalScore Δ (Fin.snoc y yNew) (Fin.last n) <
          conformalScore Δ (Fin.snoc y yNew) i then (1 : ℝ) else 0) ≤ (n : ℝ) := by
    calc (∑ i ∈ Finset.univ.erase (Fin.last n),
          if conformalScore Δ (Fin.snoc y yNew) (Fin.last n) <
            conformalScore Δ (Fin.snoc y yNew) i then (1 : ℝ) else 0)
        ≤ ∑ _i ∈ Finset.univ.erase (Fin.last n), (1 : ℝ) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          split_ifs <;> norm_num
      _ = (n : ℝ) := by simp
  rw [h_erase, div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left h_sum (inv_nonneg.mpr (Nat.cast_nonneg _))

/-- Strict conformal plausibility is always strictly less than `1`. -/
theorem strictConformalPlausibility_lt_one (Δ : Multiset α → α → ℝ) (y : Fin n → α)
    (yNew : α) : strictConformalPlausibility Δ y yNew < 1 := by
  refine lt_of_le_of_lt (strictConformalPlausibility_le_div Δ y yNew) ?_
  have h_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos n)
  rw [div_lt_one h_pos]
  norm_num

/-- Strict conformal plausibility is dominated by tie-inclusive `conformalPlausibility`. -/
theorem strictConformalPlausibility_le_conformalPlausibility (Δ : Multiset α → α → ℝ)
    (y : Fin n → α) (yNew : α) :
    strictConformalPlausibility Δ y yNew ≤ conformalPlausibility Δ y yNew := by
  rw [strictConformalPlausibility_def, conformalPlausibility_def]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_)
    (inv_nonneg.mpr (Nat.cast_nonneg _))
  split_ifs with h₁ h₂
  · exact le_rfl
  · exact absurd h₁.le h₂
  · norm_num
  · exact le_rfl

/-- Strictly increasing post-composition of the nonconformity score leaves
`PaperLib.ProbabilityTheory.strictConformalPlausibility` invariant. -/
theorem strictConformalPlausibility_comp_strictMono {f : ℝ → ℝ} (hf : StrictMono f)
    (Δ : Multiset α → α → ℝ) (y : Fin n → α) (yNew : α) :
    strictConformalPlausibility (fun s a ↦ f (Δ s a)) y yNew =
      strictConformalPlausibility Δ y yNew := by
  rw [strictConformalPlausibility_def, strictConformalPlausibility_def]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [conformalScore_def, hf.lt_iff_lt]

/-- Strict conformal prediction set `{yNew | αLevel < strictConformalPlausibility Δ y yNew}` at
calibration size `n` and nominal miscoverage level `αLevel`. -/
def strictConformalRegion {α : Type*} (Δ : Multiset α → α → ℝ) (n : ℕ) (αLevel : ℝ)
    (y : Fin n → α) : Set α :=
  {yNew | αLevel < strictConformalPlausibility Δ y yNew}

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.strictConformalRegion`. -/
lemma strictConformalRegion_def (Δ : Multiset α → α → ℝ) (n : ℕ) (αLevel : ℝ) (y : Fin n → α) :
    strictConformalRegion Δ n αLevel y =
      {yNew | αLevel < strictConformalPlausibility Δ y yNew} := by
  rfl

/-- Membership characterization for `PaperLib.ProbabilityTheory.strictConformalRegion`. -/
@[simp, grind =]
lemma mem_strictConformalRegion_iff (Δ : Multiset α → α → ℝ) (n : ℕ) (αLevel : ℝ)
    (y : Fin n → α) (yNew : α) :
    yNew ∈ strictConformalRegion Δ n αLevel y ↔
      αLevel < strictConformalPlausibility Δ y yNew := by
  rfl

/-- Any strict conformal prediction region is contained in the corresponding tie-inclusive
conformal prediction region for every `αLevel : ℝ`. -/
theorem strictConformalRegion_subset_conformalRegion (Δ : Multiset α → α → ℝ) (n : ℕ)
    (αLevel : ℝ) (y : Fin n → α) :
    strictConformalRegion Δ n αLevel y ⊆ conformalRegion Δ n αLevel y := by
  intro yNew hy
  rw [mem_strictConformalRegion_iff] at hy
  rw [mem_conformalRegion_iff]
  exact lt_of_lt_of_le hy (strictConformalPlausibility_le_conformalPlausibility Δ y yNew)

end StrictConformal

end PaperLib.ProbabilityTheory

/-! ### Joint Weak Convergence of Independent Random Vectors -/

namespace PaperLib.MeasureTheory

section ProductWeakConvergence

/-- **Binary independent weak convergence**: if `X r` and `Y r` are independent under `μ r`,
`X r` converges in distribution to `Z₁`, `Y r` converges in distribution to `Z₂`, and `W₁, W₂`
are independent under `ν` with the same marginal laws as `Z₁, Z₂`, then `(X r, Y r)` converges in
distribution to `(W₁, W₂)` along `l`. -/
theorem TendstoInDistribution.prodMk_of_indepFun
    {ι E₁ E₂ Ω₁ Ω₂ Ω' : Type*} {Ω : ι → Type*} {m : ∀ i, MeasurableSpace (Ω i)}
    {μ : (i : ι) → Measure (Ω i)} [∀ i, IsProbabilityMeasure (μ i)]
    {m₁ : MeasurableSpace Ω₁} {μ₁ : Measure Ω₁} [IsProbabilityMeasure μ₁]
    {m₂ : MeasurableSpace Ω₂} {μ₂ : Measure Ω₂} [IsProbabilityMeasure μ₂]
    {m' : MeasurableSpace Ω'} {ν : Measure Ω'} [IsProbabilityMeasure ν]
    [TopologicalSpace E₁] [SecondCountableTopology E₁] [TopologicalSpace.PseudoMetrizableSpace E₁]
    [MeasurableSpace E₁] [OpensMeasurableSpace E₁]
    [TopologicalSpace E₂] [SecondCountableTopology E₂] [TopologicalSpace.PseudoMetrizableSpace E₂]
    [MeasurableSpace E₂] [OpensMeasurableSpace E₂]
    {X : (i : ι) → Ω i → E₁} {Y : (i : ι) → Ω i → E₂} {l : Filter ι}
    {Z₁ : Ω₁ → E₁} {Z₂ : Ω₂ → E₂} {W₁ : Ω' → E₁} {W₂ : Ω' → E₂}
    (h_indep : ∀ i, IndepFun (X i) (Y i) (μ i))
    (hX : TendstoInDistribution X l Z₁ μ μ₁)
    (hY : TendstoInDistribution Y l Z₂ μ μ₂)
    (hW_indep : IndepFun W₁ W₂ ν)
    (hW₁ : IdentDistrib W₁ Z₁ ν μ₁) (hW₂ : IdentDistrib W₂ Z₂ ν μ₂) :
    TendstoInDistribution (fun i ω ↦ (X i ω, Y i ω)) l (fun ω ↦ (W₁ ω, W₂ ω)) μ ν := by
  rw [tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ
    (fun i ↦ (hX.forall_aemeasurable i).prodMk (hY.forall_aemeasurable i))
    (hW₁.aemeasurable_fst.prodMk hW₂.aemeasurable_fst)]
  intro f
  have h_prod :=
    (ProbabilityMeasure.continuous_prod.tendsto _).comp (hX.tendsto.prodMk_nhds hY.tendsto)
  have hf := (ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℝ).mp h_prod f
  have h_lim :
      (∫ ω, f ω ∂(((μ₁.map Z₁).prod (μ₂.map Z₂)))) = ∫ ω, f (W₁ ω, W₂ ω) ∂ν := by
    rw [← hW₁.map_eq, ← hW₂.map_eq,
      ← hW_indep.map_prod_eq_prod_map_map hW₁.aemeasurable_fst hW₂.aemeasurable_fst,
      integral_map (hW₁.aemeasurable_fst.prodMk hW₂.aemeasurable_fst)
        f.continuous.aestronglyMeasurable]
  have hf' : Tendsto
      (fun i ↦ ∫ ω, f ω ∂(((μ i).map (X i)).prod ((μ i).map (Y i))))
      l (𝓝 (∫ ω, f ω ∂(((μ₁.map Z₁).prod (μ₂.map Z₂))))) := hf
  rw [h_lim] at hf'
  refine hf'.congr fun i ↦ ?_
  rw [← (h_indep i).map_prod_eq_prod_map_map
      (hX.forall_aemeasurable i) (hY.forall_aemeasurable i),
    integral_map ((hX.forall_aemeasurable i).prodMk (hY.forall_aemeasurable i))
      f.continuous.aestronglyMeasurable]

/-- **Binary independent weak convergence against product measure**: if `X r` and `Y r` are
independent under `μ r` and converge in distribution to `Z₁` and `Z₂`, then `(X r, Y r)` converges
in distribution to `(Z₁, Z₂)` on `(Ω₁ × Ω₂, μ₁.prod μ₂)`. -/
theorem TendstoInDistribution.prodMk_of_indepFun_prod
    {ι E₁ E₂ Ω₁ Ω₂ : Type*} {Ω : ι → Type*} {m : ∀ i, MeasurableSpace (Ω i)}
    {μ : (i : ι) → Measure (Ω i)} [∀ i, IsProbabilityMeasure (μ i)]
    {m₁ : MeasurableSpace Ω₁} {μ₁ : Measure Ω₁} [IsProbabilityMeasure μ₁]
    {m₂ : MeasurableSpace Ω₂} {μ₂ : Measure Ω₂} [IsProbabilityMeasure μ₂]
    [TopologicalSpace E₁] [SecondCountableTopology E₁] [TopologicalSpace.PseudoMetrizableSpace E₁]
    [MeasurableSpace E₁] [OpensMeasurableSpace E₁]
    [TopologicalSpace E₂] [SecondCountableTopology E₂] [TopologicalSpace.PseudoMetrizableSpace E₂]
    [MeasurableSpace E₂] [OpensMeasurableSpace E₂]
    {X : (i : ι) → Ω i → E₁} {Y : (i : ι) → Ω i → E₂} {l : Filter ι}
    {Z₁ : Ω₁ → E₁} {Z₂ : Ω₂ → E₂}
    (h_indep : ∀ i, IndepFun (X i) (Y i) (μ i))
    (hX : TendstoInDistribution X l Z₁ μ μ₁)
    (hY : TendstoInDistribution Y l Z₂ μ μ₂) :
    TendstoInDistribution (fun i ω ↦ (X i ω, Y i ω)) l
      (fun p : Ω₁ × Ω₂ ↦ (Z₁ p.fst, Z₂ p.snd)) μ (μ₁.prod μ₂) := by
  have h_fst : MeasurePreserving Prod.fst (μ₁.prod μ₂) μ₁ := measurePreserving_fst
  have h_snd : MeasurePreserving Prod.snd (μ₁.prod μ₂) μ₂ := measurePreserving_snd
  let Z₁' : Ω₁ → E₁ := hX.aemeasurable_limit.mk Z₁
  let Z₂' : Ω₂ → E₂ := hY.aemeasurable_limit.mk Z₂
  have hZ₁'_meas : Measurable Z₁' := hX.aemeasurable_limit.measurable_mk
  have hZ₂'_meas : Measurable Z₂' := hY.aemeasurable_limit.measurable_mk
  have hZ₁'_ae : Z₁ =ᵐ[μ₁] Z₁' := hX.aemeasurable_limit.ae_eq_mk
  have hZ₂'_ae : Z₂ =ᵐ[μ₂] Z₂' := hY.aemeasurable_limit.ae_eq_mk
  have hZ₁_comp_ae : (fun p : Ω₁ × Ω₂ ↦ Z₁ p.fst) =ᵐ[μ₁.prod μ₂] (fun p ↦ Z₁' p.fst) :=
    h_fst.quasiMeasurePreserving.ae_eq_comp hZ₁'_ae
  have hZ₂_comp_ae : (fun p : Ω₁ × Ω₂ ↦ Z₂ p.snd) =ᵐ[μ₁.prod μ₂] (fun p ↦ Z₂' p.snd) :=
    h_snd.quasiMeasurePreserving.ae_eq_comp hZ₂'_ae
  have hZ₁_comp : AEMeasurable (fun p : Ω₁ × Ω₂ ↦ Z₁ p.fst) (μ₁.prod μ₂) :=
    (hZ₁'_meas.comp measurable_fst).aemeasurable.congr hZ₁_comp_ae.symm
  have hZ₂_comp : AEMeasurable (fun p : Ω₁ × Ω₂ ↦ Z₂ p.snd) (μ₁.prod μ₂) :=
    (hZ₂'_meas.comp measurable_snd).aemeasurable.congr hZ₂_comp_ae.symm
  have h_map₁ : (μ₁.prod μ₂).map (fun p : Ω₁ × Ω₂ ↦ Z₁ p.fst) = μ₁.map Z₁ := by
    rw [Measure.map_congr hZ₁_comp_ae]
    change (μ₁.prod μ₂).map (Z₁' ∘ Prod.fst) = μ₁.map Z₁
    rw [← Measure.map_map hZ₁'_meas measurable_fst, h_fst.map_eq, Measure.map_congr hZ₁'_ae]
  have h_map₂ : (μ₁.prod μ₂).map (fun p : Ω₁ × Ω₂ ↦ Z₂ p.snd) = μ₂.map Z₂ := by
    rw [Measure.map_congr hZ₂_comp_ae]
    change (μ₁.prod μ₂).map (Z₂' ∘ Prod.snd) = μ₂.map Z₂
    rw [← Measure.map_map hZ₂'_meas measurable_snd, h_snd.map_eq, Measure.map_congr hZ₂'_ae]
  refine TendstoInDistribution.prodMk_of_indepFun h_indep hX hY ?_
    ⟨hZ₁_comp, hX.aemeasurable_limit, h_map₁⟩ ⟨hZ₂_comp, hY.aemeasurable_limit, h_map₂⟩
  rw [indepFun_iff_map_prod_eq_prod_map_map hZ₁_comp hZ₂_comp, h_map₁, h_map₂]
  have h_prod_ae :
      (fun p : Ω₁ × Ω₂ ↦ (Z₁ p.fst, Z₂ p.snd)) =ᵐ[μ₁.prod μ₂] Prod.map Z₁' Z₂' := by
    filter_upwards [hZ₁_comp_ae, hZ₂_comp_ae] with p hp₁ hp₂
    exact Prod.ext hp₁ hp₂
  rw [Measure.map_congr h_prod_ae, ← Measure.map_prod_map _ _ hZ₁'_meas hZ₂'_meas,
    Measure.map_congr hZ₁'_ae, Measure.map_congr hZ₂'_ae]

/-- **Finite-product independent weak convergence**: if for each `i`, the coordinates
`j ↦ X i j` are mutually independent under `μ i`, and each coordinate `X i j` converges in
distribution to `Z j` (matching marginals of a mutually independent tuple `W` under `ν`), then
the joint random vector `ω ↦ (j ↦ X i j ω)` converges in distribution to `W`. -/
theorem TendstoInDistribution.pi_of_iIndepFun
    {ι κ Ω' : Type*} {E : κ → Type*} {Ω : ι → Type*} {Ω₀ : κ → Type*}
    [Finite κ] {m : ∀ i, MeasurableSpace (Ω i)}
    {μ : (i : ι) → Measure (Ω i)} [∀ i, IsProbabilityMeasure (μ i)]
    {m₀ : ∀ j, MeasurableSpace (Ω₀ j)} {μ₀ : ∀ j, Measure (Ω₀ j)}
    [∀ j, IsProbabilityMeasure (μ₀ j)]
    {m' : MeasurableSpace Ω'} {ν : Measure Ω'} [IsProbabilityMeasure ν]
    [∀ j, TopologicalSpace (E j)] [∀ j, SecondCountableTopology (E j)]
    [∀ j, TopologicalSpace.PseudoMetrizableSpace (E j)] [∀ j, MeasurableSpace (E j)]
    [∀ j, OpensMeasurableSpace (E j)]
    {X : (i : ι) → (j : κ) → Ω i → E j} {l : Filter ι}
    {Z : (j : κ) → Ω₀ j → E j} {W : Ω' → Π j, E j}
    (h_indep : ∀ i, iIndepFun (fun j ω ↦ X i j ω) (μ i))
    (hX : ∀ j, TendstoInDistribution (fun i ↦ X i j) l (Z j) μ (μ₀ j))
    (hW_indep : iIndepFun (fun j ω ↦ W ω j) ν)
    (hW_ident : ∀ j, IdentDistrib (fun ω ↦ W ω j) (Z j) ν (μ₀ j)) :
    TendstoInDistribution (fun i ω j ↦ X i j ω) l W μ ν := by
  cases nonempty_fintype κ
  have hX_meas : ∀ i, AEMeasurable (fun ω j ↦ X i j ω) (μ i) :=
    fun i ↦ AEMeasurable.of_eval fun j ↦ (hX j).forall_aemeasurable i
  have hW_meas : AEMeasurable W ν :=
    AEMeasurable.of_eval fun j ↦ (hW_ident j).aemeasurable_fst
  rw [tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ hX_meas hW_meas]
  intro f
  have h_prob :=
    (ProbabilityMeasure.continuous_pi.tendsto _).comp
      (tendsto_pi_nhds.mpr fun j ↦ (hX j).tendsto)
  have hf := (ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℝ).mp h_prob f
  have hf' : Tendsto
      (fun i ↦ ∫ ω, f ω ∂Measure.pi (fun j ↦ (μ i).map (X i j)))
      l (𝓝 (∫ ω, f ω ∂Measure.pi (fun j ↦ (μ₀ j).map (Z j)))) := hf
  have h_lim :
      (∫ ω, f ω ∂Measure.pi (fun j ↦ (μ₀ j).map (Z j))) = ∫ ω, f (W ω) ∂ν := by
    have h_meas_eq : Measure.pi (fun j ↦ (μ₀ j).map (Z j)) = ν.map W := by
      rw [hW_indep.map_fun_eq_pi_map (fun j ↦ (hW_ident j).aemeasurable_fst)]
      congr 1
      funext j
      exact (hW_ident j).map_eq.symm
    rw [h_meas_eq, integral_map hW_meas f.continuous.aestronglyMeasurable]
  rw [h_lim] at hf'
  refine hf'.congr fun i ↦ ?_
  rw [← (h_indep i).map_fun_eq_pi_map (fun j ↦ (hX j).forall_aemeasurable i),
    integral_map (hX_meas i) f.continuous.aestronglyMeasurable]

/-- **Finite-product independent weak convergence against product measure**: if `X i j` are
mutually independent across `j : κ` under `μ i` and converge in distribution to `Z j` under
`μ₀ j`, then `ω ↦ (j ↦ X i j ω)` converges in distribution to `(z ↦ (j ↦ Z j (z j)))` on
`Measure.pi μ₀`. -/
theorem TendstoInDistribution.pi_of_iIndepFun_pi
    {ι κ : Type*} {E : κ → Type*} {Ω : ι → Type*} {Ω₀ : κ → Type*}
    [Fintype κ] {m : ∀ i, MeasurableSpace (Ω i)}
    {μ : (i : ι) → Measure (Ω i)} [∀ i, IsProbabilityMeasure (μ i)]
    {m₀ : ∀ j, MeasurableSpace (Ω₀ j)} {μ₀ : ∀ j, Measure (Ω₀ j)}
    [∀ j, IsProbabilityMeasure (μ₀ j)]
    [∀ j, TopologicalSpace (E j)] [∀ j, SecondCountableTopology (E j)]
    [∀ j, TopologicalSpace.PseudoMetrizableSpace (E j)] [∀ j, MeasurableSpace (E j)]
    [∀ j, OpensMeasurableSpace (E j)]
    {X : (i : ι) → (j : κ) → Ω i → E j} {l : Filter ι}
    {Z : (j : κ) → Ω₀ j → E j}
    (h_indep : ∀ i, iIndepFun (fun j ω ↦ X i j ω) (μ i))
    (hX : ∀ j, TendstoInDistribution (fun i ↦ X i j) l (Z j) μ (μ₀ j)) :
    TendstoInDistribution (fun i ω j ↦ X i j ω) l
      (fun (z : Π j, Ω₀ j) j ↦ Z j (z j)) μ (Measure.pi μ₀) := by
  have h_eval : ∀ j : κ, MeasurePreserving (Function.eval j) (Measure.pi μ₀) (μ₀ j) :=
    fun j ↦ measurePreserving_eval μ₀ j
  let Z' : (j : κ) → Ω₀ j → E j := fun j ↦ (hX j).aemeasurable_limit.mk (Z j)
  have hZ'_meas : ∀ j : κ, Measurable (Z' j) := fun j ↦ (hX j).aemeasurable_limit.measurable_mk
  have hZ'_ae : ∀ j : κ, Z j =ᵐ[μ₀ j] Z' j := fun j ↦ (hX j).aemeasurable_limit.ae_eq_mk
  have hZ_comp_ae : ∀ j : κ,
      (fun z : Π j, Ω₀ j ↦ Z j (z j)) =ᵐ[Measure.pi μ₀] (fun z ↦ Z' j (z j)) :=
    fun j ↦ (h_eval j).quasiMeasurePreserving.ae_eq_comp (hZ'_ae j)
  have hZ_comp : ∀ j : κ, AEMeasurable (fun z : Π j, Ω₀ j ↦ Z j (z j)) (Measure.pi μ₀) :=
    fun j ↦ ((hZ'_meas j).comp (measurable_pi_apply j)).aemeasurable.congr (hZ_comp_ae j).symm
  have h_map : ∀ j : κ,
      (Measure.pi μ₀).map (fun z : Π j, Ω₀ j ↦ Z j (z j)) = (μ₀ j).map (Z j) := by
    intro j
    rw [Measure.map_congr (hZ_comp_ae j)]
    change (Measure.pi μ₀).map (Z' j ∘ Function.eval j) = (μ₀ j).map (Z j)
    rw [← Measure.map_map (hZ'_meas j) (measurable_pi_apply j),
      (h_eval j).map_eq, Measure.map_congr (hZ'_ae j)]
  refine TendstoInDistribution.pi_of_iIndepFun h_indep hX ?_
    fun j ↦ ⟨hZ_comp j, (hX j).aemeasurable_limit, h_map j⟩
  rw [iIndepFun_iff_map_fun_eq_pi_map hZ_comp]
  simp_rw [h_map]
  exact Measure.pi_map_pi fun j ↦ (hX j).aemeasurable_limit

end ProductWeakConvergence

end PaperLib.MeasureTheory

/-! ### Rank Tail-Count Sets and Portmanteau Convergence -/

namespace PaperLib.ProbabilityTheory

section RankPortmanteau

/-- Tie-inclusive upper rank tail-count acceptance set
`{s : Fin m → ℝ | k ≤ ((Finset.univ.filter fun i ↦ s j ≤ s i).card : ℤ)}`. -/
def rankTailGeSet (m : ℕ) (j : Fin m) (k : ℤ) : Set (Fin m → ℝ) :=
  {s | k ≤ ((Finset.univ.filter fun i ↦ s j ≤ s i).card : ℤ)}

/-- Strict upper rank tail-count acceptance set
`{s : Fin m → ℝ | k - 1 ≤ ((Finset.univ.filter fun i ↦ s j < s i).card : ℤ)}`. -/
def rankTailGtSet (m : ℕ) (j : Fin m) (k : ℤ) : Set (Fin m → ℝ) :=
  {s | k - 1 ≤ ((Finset.univ.filter fun i ↦ s j < s i).card : ℤ)}

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.rankTailGeSet`. -/
lemma rankTailGeSet_def (m : ℕ) (j : Fin m) (k : ℤ) :
    rankTailGeSet m j k =
      {s | k ≤ ((Finset.univ.filter fun i ↦ s j ≤ s i).card : ℤ)} := by
  rfl

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.rankTailGtSet`. -/
lemma rankTailGtSet_def (m : ℕ) (j : Fin m) (k : ℤ) :
    rankTailGtSet m j k =
      {s | k - 1 ≤ ((Finset.univ.filter fun i ↦ s j < s i).card : ℤ)} := by
  rfl

/-- Membership characterization for `PaperLib.ProbabilityTheory.rankTailGeSet`. -/
@[simp, grind =]
lemma mem_rankTailGeSet_iff {m : ℕ} {j : Fin m} {k : ℤ} {s : Fin m → ℝ} :
    s ∈ rankTailGeSet m j k ↔
      k ≤ ((Finset.univ.filter fun i ↦ s j ≤ s i).card : ℤ) := by
  rfl

/-- Membership characterization for `PaperLib.ProbabilityTheory.rankTailGtSet`. -/
@[simp, grind =]
lemma mem_rankTailGtSet_iff {m : ℕ} {j : Fin m} {k : ℤ} {s : Fin m → ℝ} :
    s ∈ rankTailGtSet m j k ↔
      k - 1 ≤ ((Finset.univ.filter fun i ↦ s j < s i).card : ℤ) := by
  rfl

private lemma fin_snoc_castSucc_last {α : Type*} {n : ℕ} (z : Fin (n + 1) → α) :
    Fin.snoc (z ∘ Fin.castSucc) (z (Fin.last n)) = z := by
  ext i
  refine Fin.lastCases ?_ ?_ i
  · simp
  · intro j
    simp

/-- Characterization of `conformalRegion` membership in terms of `rankTailGeSet`. -/
lemma mem_conformalRegion_iff_mem_rankTailGeSet {α : Type*} (Δ : Multiset α → α → ℝ)
    (n : ℕ) (αLevel : ℝ) (z : Fin (n + 1) → α) :
    z (Fin.last n) ∈ conformalRegion Δ n αLevel (z ∘ Fin.castSucc) ↔
      (fun i ↦ conformalScore Δ z i) ∈
        rankTailGeSet (n + 1) (Fin.last n) (⌊((n + 1 : ℕ) : ℝ) * αLevel⌋ + 1) := by
  rw [mem_conformalRegion_iff, conformalPlausibility_def,
    fin_snoc_castSucc_last, mem_rankTailGeSet_iff]
  have h_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos n)
  rw [inv_mul_eq_div, lt_div_iff₀' h_pos]
  have h_sum_eq : (∑ i : Fin (n + 1),
      if conformalScore Δ z (Fin.last n) ≤ conformalScore Δ z i then (1 : ℝ) else 0) =
      (((Finset.univ.filter fun i ↦
        conformalScore Δ z (Fin.last n) ≤ conformalScore Δ z i).card : ℤ) : ℝ) := by
    simp [Finset.sum_boole]
  rw [h_sum_eq, ← Int.floor_lt]
  omega

/-- Characterization of `strictConformalRegion` membership in terms of `rankTailGtSet`. -/
lemma mem_strictConformalRegion_iff_mem_rankTailGtSet {α : Type*} (Δ : Multiset α → α → ℝ)
    (n : ℕ) (αLevel : ℝ) (z : Fin (n + 1) → α) :
    z (Fin.last n) ∈ strictConformalRegion Δ n αLevel (z ∘ Fin.castSucc) ↔
      (fun i ↦ conformalScore Δ z i) ∈
        rankTailGtSet (n + 1) (Fin.last n) (⌊((n + 1 : ℕ) : ℝ) * αLevel⌋ + 2) := by
  rw [mem_strictConformalRegion_iff, strictConformalPlausibility_def,
    fin_snoc_castSucc_last, mem_rankTailGtSet_iff]
  have h_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos n)
  rw [inv_mul_eq_div, lt_div_iff₀' h_pos]
  have h_sum_eq : (∑ i : Fin (n + 1),
      if conformalScore Δ z (Fin.last n) < conformalScore Δ z i then (1 : ℝ) else 0) =
      (((Finset.univ.filter fun i ↦
        conformalScore Δ z (Fin.last n) < conformalScore Δ z i).card : ℤ) : ℝ) := by
    simp [Finset.sum_boole]
  rw [h_sum_eq, ← Int.floor_lt]
  omega

/-- Preimage of `rankTailGeSet` under the leave-one-out conformal score map coincides with the
conformal coverage event. -/
lemma conformalRegion_preimage_eq_score_preimage {Ω α : Type*} (Δ : Multiset α → α → ℝ)
    (n : ℕ) (αLevel : ℝ) (Y : Ω → Fin (n + 1) → α) :
    {ω | Y ω (Fin.last n) ∈ conformalRegion Δ n αLevel (Y ω ∘ Fin.castSucc)} =
      (fun ω i ↦ conformalScore Δ (Y ω) i) ⁻¹'
        rankTailGeSet (n + 1) (Fin.last n) (⌊((n + 1 : ℕ) : ℝ) * αLevel⌋ + 1) :=
  Set.ext fun ω ↦ mem_conformalRegion_iff_mem_rankTailGeSet Δ n αLevel (Y ω)

private lemma isOpen_setOf_le_card_filter_lt {m : ℕ} (f g : Fin m → (Fin m → ℝ) → ℝ)
    (hf : ∀ i, Continuous (f i)) (hg : ∀ i, Continuous (g i)) (c : ℤ) :
    IsOpen {s : Fin m → ℝ | c ≤ ((Finset.univ.filter fun i ↦ f i s < g i s).card : ℤ)} := by
  by_cases hc : c ≤ 0
  · have h_univ :
        {s : Fin m → ℝ | c ≤ ((Finset.univ.filter fun i ↦ f i s < g i s).card : ℤ)} =
          Set.univ := by
      ext s
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      exact hc.trans (Int.natCast_nonneg _)
    rw [h_univ]
    exact isOpen_univ
  · let r : ℕ := c.toNat
    have hr : (r : ℤ) = c := Int.toNat_of_nonneg (by omega)
    have h_eq :
        {s : Fin m → ℝ | c ≤ ((Finset.univ.filter fun i ↦ f i s < g i s).card : ℤ)} =
        ⋃ I ∈ (Finset.univ : Finset (Fin m)).powersetCard r,
          ⋂ i ∈ I, {s : Fin m → ℝ | f i s < g i s} := by
      ext s
      simp only [Set.mem_ofPred_eq, ← hr, Int.ofNat_le, Set.mem_iUnion, Finset.mem_powersetCard,
        Finset.subset_univ, true_and, Set.mem_iInter, exists_prop]
      constructor
      · intro h_card
        obtain ⟨I, hI_sub, hI_card⟩ := Finset.exists_subset_card_eq h_card
        exact ⟨I, hI_card, fun i hi ↦ (Finset.mem_filter.mp (hI_sub hi)).2⟩
      · rintro ⟨I, hI_card, hI_mem⟩
        have hI_sub : I ⊆ Finset.univ.filter fun i ↦ f i s < g i s :=
          fun i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ i, hI_mem i hi⟩
        exact hI_card ▸ Finset.card_le_card hI_sub
    rw [h_eq]
    refine isOpen_biUnion fun I _ ↦
      isOpen_biInter_finset fun i _ ↦ isOpen_lt (hf i) (hg i)

/-- Every strict upper rank tail-count set `PaperLib.ProbabilityTheory.rankTailGtSet m j k` is open
in `Fin m → ℝ`. -/
theorem isOpen_rankTailGtSet (m : ℕ) (j : Fin m) (k : ℤ) :
    IsOpen (rankTailGtSet m j k) :=
  isOpen_setOf_le_card_filter_lt (fun _ s ↦ s j) (fun i s ↦ s i)
    (fun _ ↦ continuous_apply j) (fun i ↦ continuous_apply i) (k - 1)

/-- Every tie-inclusive upper rank tail-count set `PaperLib.ProbabilityTheory.rankTailGeSet m j k`
is closed in `Fin m → ℝ`. -/
theorem isClosed_rankTailGeSet (m : ℕ) (j : Fin m) (k : ℤ) :
    IsClosed (rankTailGeSet m j k) := by
  rw [← isOpen_compl_iff]
  have h_compl : (rankTailGeSet m j k)ᶜ =
      {s : Fin m → ℝ |
        (m : ℤ) - k + 1 ≤ ((Finset.univ.filter fun i ↦ s i < s j).card : ℤ)} := by
    ext s
    simp only [Set.mem_compl_iff, mem_rankTailGeSet_iff, Set.mem_ofPred_eq]
    have h_disj : Disjoint (Finset.univ.filter fun i ↦ s j ≤ s i)
        (Finset.univ.filter fun i ↦ s i < s j) :=
      Finset.disjoint_filter.mpr fun _ _ h₁ h₂ ↦ not_lt_of_ge h₁ h₂
    have h_union : (Finset.univ.filter fun i ↦ s j ≤ s i) ∪
        (Finset.univ.filter fun i ↦ s i < s j) = Finset.univ := by
      ext i
      simp [le_or_gt]
    have h_sum : (Finset.univ.filter fun i ↦ s j ≤ s i).card +
        (Finset.univ.filter fun i ↦ s i < s j).card = m := by
      rw [← Finset.card_union_of_disjoint h_disj, h_union, Finset.card_fin]
    omega
  rw [h_compl]
  exact isOpen_setOf_le_card_filter_lt (fun i s ↦ s i) (fun _ s ↦ s j)
    (fun i ↦ continuous_apply i) (fun _ ↦ continuous_apply j) ((m : ℤ) - k + 1)

/-- Every strict upper rank tail-count set is contained in the corresponding tie-inclusive upper
rank tail-count set: `rankTailGtSet m j k ⊆ rankTailGeSet m j k`. -/
theorem rankTailGtSet_subset_rankTailGeSet (m : ℕ) (j : Fin m) (k : ℤ) :
    rankTailGtSet m j k ⊆ rankTailGeSet m j k := by
  intro s hs
  rw [mem_rankTailGtSet_iff] at hs
  rw [mem_rankTailGeSet_iff]
  have hj_not : j ∉ Finset.univ.filter fun i ↦ s j < s i := by simp
  have h_sub : insert j (Finset.univ.filter fun i ↦ s j < s i) ⊆
      Finset.univ.filter fun i ↦ s j ≤ s i := by
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl | hi
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2.le⟩
  have h_card : (Finset.univ.filter fun i ↦ s j < s i).card + 1 ≤
      (Finset.univ.filter fun i ↦ s j ≤ s i).card := by
    rw [← Finset.card_insert_of_notMem hj_not]
    exact Finset.card_le_card h_sub
  omega

private lemma exists_pos_lt_gap {m : ℕ} (s : Fin m → ℝ) (j : Fin m) {ε : ℝ}
    (hε : 0 < ε) (h_gt : Bool) :
    ∃ δ : ℝ, 0 < δ ∧ δ < ε ∧
      (h_gt = true → ∀ i : Fin m, s j < s i → s j + δ < s i) ∧
      (h_gt = false → ∀ i : Fin m, s i < s j → s i < s j - δ) := by
  let p : Fin m → Prop := fun i ↦ if h_gt then s j < s i else s i < s j
  let gap : Fin m → ℝ := fun i ↦ if h_gt then (s i - s j) / 2 else (s j - s i) / 2
  have hp_pos : ∀ i, p i → 0 < gap i := by
    intro i hi
    cases h_gt <;> simp only [p, gap, Bool.false_eq_true, ↓reduceIte] at hi ⊢ <;>
      exact half_pos (sub_pos.mpr hi)
  let I : Finset (Fin m) := Finset.univ.filter p
  by_cases hI : I.Nonempty
  · let M : ℝ := (I.image gap).min' (Finset.image_nonempty.mpr hI)
    have hM_pos : 0 < M := by
      have h_mem := Finset.min'_mem (I.image gap) (Finset.image_nonempty.mpr hI)
      obtain ⟨i, hi, hi_eq⟩ := Finset.mem_image.mp h_mem
      dsimp only [M]
      rw [← hi_eq]
      exact hp_pos i (Finset.mem_filter.mp hi).2
    refine ⟨min (ε / 2) M, lt_min (half_pos hε) hM_pos,
      (min_le_left _ _).trans_lt (half_lt_self hε), ?_, ?_⟩
    · rintro rfl i hi
      have hM_le : M ≤ gap i :=
        Finset.min'_le _ _
          (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩))
      have hδ_le : min (ε / 2) M ≤ (s i - s j) / 2 := (min_le_right _ _).trans hM_le
      linarith
    · rintro rfl i hi
      have hM_le : M ≤ gap i :=
        Finset.min'_le _ _
          (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩))
      have hδ_le : min (ε / 2) M ≤ (s j - s i) / 2 := (min_le_right _ _).trans hM_le
      linarith
  · rw [Finset.not_nonempty_iff_eq_empty] at hI
    refine ⟨ε / 2, half_pos hε, half_lt_self hε, ?_, ?_⟩
    · rintro rfl i hi
      have hi_mem : i ∈ I := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
      rw [hI] at hi_mem
      exact absurd hi_mem (Finset.notMem_empty i)
    · rintro rfl i hi
      have hi_mem : i ∈ I := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
      rw [hI] at hi_mem
      exact absurd hi_mem (Finset.notMem_empty i)

private lemma dist_update_lt_of_abs_lt {m : ℕ} (s : Fin m → ℝ) (j : Fin m) {v ε : ℝ}
    (hv : |v - s j| < ε) : dist (Function.update s j v) s < ε := by
  rw [dist_pi_lt_iff (lt_of_le_of_lt (abs_nonneg _) hv)]
  intro i
  by_cases hij : i = j
  · subst hij
    simpa [Real.dist_eq] using hv
  · simp [hij, lt_of_le_of_lt (abs_nonneg _) hv]

/-- Exact topological interior of `PaperLib.ProbabilityTheory.rankTailGeSet m j k`:
`interior (rankTailGeSet m j k) = rankTailGtSet m j k`. -/
@[simp]
theorem interior_rankTailGeSet_eq (m : ℕ) (j : Fin m) (k : ℤ) :
    interior (rankTailGeSet m j k) = rankTailGtSet m j k := by
  refine Set.Subset.antisymm ?_
    (interior_maximal (rankTailGtSet_subset_rankTailGeSet m j k) (isOpen_rankTailGtSet m j k))
  intro s hs
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hs
  obtain ⟨ε, hε, hball⟩ := hs
  obtain ⟨δ, hδ_pos, hδ_lt, _⟩ := exists_pos_lt_gap s j hε true
  let s' : Fin m → ℝ := Function.update s j (s j + δ)
  have hs'_dist : dist s' s < ε := by
    refine dist_update_lt_of_abs_lt s j ?_
    simpa [abs_of_pos hδ_pos] using hδ_lt
  have hs'_mem : s' ∈ rankTailGeSet m j k := hball hs'_dist
  rw [mem_rankTailGeSet_iff] at hs'_mem
  rw [mem_rankTailGtSet_iff]
  have h_sub : (Finset.univ.filter fun i ↦ s' j ≤ s' i) ⊆
      insert j (Finset.univ.filter fun i ↦ s j < s i) := by
    intro i hi
    have hi_le : s' j ≤ s' i := (Finset.mem_filter.mp hi).2
    by_cases hij : i = j
    · subst hij
      exact Finset.mem_insert_self _ _
    · refine Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ i, ?_⟩)
      have hs'j : s' j = s j + δ := Function.update_self j _ s
      have hs'i : s' i = s i := Function.update_of_ne hij _ s
      linarith
  have hj_not : j ∉ Finset.univ.filter fun i ↦ s j < s i := by simp
  have h_card : (Finset.univ.filter fun i ↦ s' j ≤ s' i).card ≤
      (Finset.univ.filter fun i ↦ s j < s i).card + 1 := by
    calc (Finset.univ.filter fun i ↦ s' j ≤ s' i).card
        ≤ (insert j (Finset.univ.filter fun i ↦ s j < s i)).card :=
          Finset.card_le_card h_sub
      _ = (Finset.univ.filter fun i ↦ s j < s i).card + 1 :=
          Finset.card_insert_of_notMem hj_not
  omega

/-- Exact topological closure of `PaperLib.ProbabilityTheory.rankTailGtSet m j k`:
`closure (rankTailGtSet m j k) = rankTailGeSet m j k`. -/
@[simp]
theorem closure_rankTailGtSet_eq (m : ℕ) (j : Fin m) (k : ℤ) :
    closure (rankTailGtSet m j k) = rankTailGeSet m j k := by
  refine Set.Subset.antisymm
    (closure_minimal (rankTailGtSet_subset_rankTailGeSet m j k) (isClosed_rankTailGeSet m j k)) ?_
  intro s hs
  rw [mem_rankTailGeSet_iff] at hs
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨δ, hδ_pos, hδ_lt, _⟩ := exists_pos_lt_gap s j hε false
  let s' : Fin m → ℝ := Function.update s j (s j - δ)
  refine ⟨s', ?_, ?_⟩
  · rw [mem_rankTailGtSet_iff]
    have h_sub : (Finset.univ.filter fun i ↦ s j ≤ s i).erase j ⊆
        Finset.univ.filter fun i ↦ s' j < s' i := by
      intro i hi
      obtain ⟨hij, hi_le⟩ := Finset.mem_erase.mp hi
      have hsi : s j ≤ s i := (Finset.mem_filter.mp hi_le).2
      have hs'j : s' j = s j - δ := Function.update_self j _ s
      have hs'i : s' i = s i := Function.update_of_ne hij _ s
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, by linarith⟩
    have hj_mem : j ∈ Finset.univ.filter fun i ↦ s j ≤ s i :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ j, le_rfl⟩
    have h_card : (Finset.univ.filter fun i ↦ s j ≤ s i).card - 1 ≤
        (Finset.univ.filter fun i ↦ s' j < s' i).card := by
      rw [← Finset.card_erase_of_mem hj_mem]
      exact Finset.card_le_card h_sub
    have h_pos_card : 1 ≤ (Finset.univ.filter fun i ↦ s j ≤ s i).card :=
      Finset.card_pos.mpr ⟨j, hj_mem⟩
    omega
  · rw [dist_comm]
    refine dist_update_lt_of_abs_lt s j ?_
    have habs : |(s j - δ) - s j| = δ := by
      rw [show (s j - δ) - s j = -δ by ring, abs_neg, abs_of_pos hδ_pos]
    rwa [habs]

/-- Exact formula for the topological frontier of
`PaperLib.ProbabilityTheory.rankTailGeSet m j k`. -/
theorem frontier_rankTailGeSet_eq (m : ℕ) (j : Fin m) (k : ℤ) :
    frontier (rankTailGeSet m j k) = rankTailGeSet m j k \ rankTailGtSet m j k := by
  rw [frontier, (isClosed_rankTailGeSet m j k).closure_eq, interior_rankTailGeSet_eq]

/-- Exact formula for the topological frontier of
`PaperLib.ProbabilityTheory.rankTailGtSet m j k`. -/
theorem frontier_rankTailGtSet_eq (m : ℕ) (j : Fin m) (k : ℤ) :
    frontier (rankTailGtSet m j k) = rankTailGeSet m j k \ rankTailGtSet m j k := by
  rw [frontier, closure_rankTailGtSet_eq, (isOpen_rankTailGtSet m j k).interior_eq]

/-- The difference `rankTailGeSet m j k \ rankTailGtSet m j k` is contained in the union of tie
hyperplanes `⋃ i ∈ Finset.univ.erase j, {s | s i = s j}`. -/
theorem rankTailGeSet_sdiff_rankTailGtSet_subset (m : ℕ) (j : Fin m) (k : ℤ) :
    rankTailGeSet m j k \ rankTailGtSet m j k ⊆
      ⋃ i ∈ Finset.univ.erase j, {s : Fin m → ℝ | s i = s j} := by
  intro s ⟨hs_ge, hs_ngt⟩
  rw [mem_rankTailGeSet_iff] at hs_ge
  rw [mem_rankTailGtSet_iff, not_le] at hs_ngt
  have h_lt_sub : (Finset.univ.filter fun i ↦ s j < s i) ⊆
      (Finset.univ.filter fun i ↦ s j ≤ s i).erase j := by
    intro i hi
    obtain ⟨_, hlt⟩ := Finset.mem_filter.mp hi
    exact Finset.mem_erase.mpr
      ⟨fun h ↦ hlt.ne (congrArg s h.symm), Finset.mem_filter.mpr ⟨Finset.mem_univ i, hlt.le⟩⟩
  have hj_mem : j ∈ Finset.univ.filter fun i ↦ s j ≤ s i :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ j, le_rfl⟩
  have h_ssub : (Finset.univ.filter fun i ↦ s j < s i) ⊂
      (Finset.univ.filter fun i ↦ s j ≤ s i).erase j := by
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨h_lt_sub, fun h_eq ↦ ?_⟩
    have h_card_erase : ((Finset.univ.filter fun i ↦ s j ≤ s i).erase j).card =
        (Finset.univ.filter fun i ↦ s j ≤ s i).card - 1 :=
      Finset.card_erase_of_mem hj_mem
    have h_card_eq : (Finset.univ.filter fun i ↦ s j < s i).card =
        (Finset.univ.filter fun i ↦ s j ≤ s i).card - 1 := by
      rw [h_eq, h_card_erase]
    have h_pos_card : 1 ≤ (Finset.univ.filter fun i ↦ s j ≤ s i).card :=
      Finset.card_pos.mpr ⟨j, hj_mem⟩
    omega
  obtain ⟨i, hi_erase, hi_nlt⟩ := Finset.exists_of_ssubset h_ssub
  obtain ⟨hij, hi_le⟩ := Finset.mem_erase.mp hi_erase
  have hs_le : s j ≤ s i := (Finset.mem_filter.mp hi_le).2
  have hs_nlt : ¬ (s j < s i) := fun h ↦ hi_nlt (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩)
  exact Set.mem_biUnion (Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩)
    (le_antisymm (not_lt.mp hs_nlt) hs_le)

/-- The topological frontier of `PaperLib.ProbabilityTheory.rankTailGeSet m j k` is contained in
the union of tie hyperplanes `⋃ i ∈ Finset.univ.erase j, {s | s i = s j}`. -/
theorem frontier_rankTailGeSet_subset (m : ℕ) (j : Fin m) (k : ℤ) :
    frontier (rankTailGeSet m j k) ⊆
      ⋃ i ∈ Finset.univ.erase j, {s : Fin m → ℝ | s i = s j} := by
  rw [frontier_rankTailGeSet_eq]
  exact rankTailGeSet_sdiff_rankTailGtSet_subset m j k

/-- The topological frontier of `PaperLib.ProbabilityTheory.rankTailGtSet m j k` is contained in
the union of tie hyperplanes `⋃ i ∈ Finset.univ.erase j, {s | s i = s j}`. -/
theorem frontier_rankTailGtSet_subset (m : ℕ) (j : Fin m) (k : ℤ) :
    frontier (rankTailGtSet m j k) ⊆
      ⋃ i ∈ Finset.univ.erase j, {s : Fin m → ℝ | s i = s j} := by
  rw [frontier_rankTailGtSet_eq]
  exact rankTailGeSet_sdiff_rankTailGtSet_subset m j k

private lemma measure_frontier_rankTail_eq_zero {m : ℕ} (j : Fin m)
    {μ : Measure (Fin m → ℝ)} (h_no_ties : ∀ i ∈ Finset.univ.erase j, μ {s | s i = s j} = 0)
    {F : Set (Fin m → ℝ)}
    (hF : F ⊆ ⋃ i ∈ Finset.univ.erase j, {s : Fin m → ℝ | s i = s j}) :
    μ F = 0 := by
  refine measure_mono_null hF ?_
  change μ (⋃ i ∈ ((Finset.univ.erase j : Finset (Fin m)) : Set (Fin m)),
    {s : Fin m → ℝ | s i = s j}) = 0
  exact (measure_biUnion_null_iff (Finset.countable_toSet _)).mpr h_no_ties

private lemma tendsto_measureReal_of_null_frontier {E ι : Type*} {l : Filter ι}
    [MeasurableSpace E] [TopologicalSpace E] [OpensMeasurableSpace E] [HasOuterApproxClosed E]
    {μ : ProbabilityMeasure E} {μs : ι → ProbabilityMeasure E}
    (h_lim : Tendsto μs l (𝓝 μ)) {A : Set E}
    (h_null : (μ : Measure E) (frontier A) = 0) :
    Tendsto (fun r ↦ (μs r : Measure E).real A) l (𝓝 ((μ : Measure E).real A)) := by
  have h_enn : Tendsto (fun r ↦ (μs r : Measure E) A) l (𝓝 ((μ : Measure E) A)) :=
    ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' h_lim h_null
  exact (ENNReal.tendsto_toReal (measure_ne_top (μ : Measure E) A)).comp h_enn

/-- **Portmanteau convergence for tie-inclusive rank tail-count sets**: if `μs` converges weakly
to `μ` on `Fin m → ℝ` and `μ` assigns measure zero to every tie hyperplane `{s | s i = s j}`
(`i ≠ j`), then `(μs r).real (rankTailGeSet m j k)` converges to `μ.real (rankTailGeSet m j k)`.
-/
theorem tendsto_measureReal_rankTailGeSet {m : ℕ} (j : Fin m) (k : ℤ)
    {ι : Type*} {l : Filter ι} {μ : ProbabilityMeasure (Fin m → ℝ)}
    {μs : ι → ProbabilityMeasure (Fin m → ℝ)} (h_lim : Tendsto μs l (𝓝 μ))
    (h_no_ties : ∀ i ∈ Finset.univ.erase j, (μ : Measure (Fin m → ℝ)) {s | s i = s j} = 0) :
    Tendsto (fun r ↦ (μs r : Measure (Fin m → ℝ)).real (rankTailGeSet m j k)) l
      (𝓝 ((μ : Measure (Fin m → ℝ)).real (rankTailGeSet m j k))) :=
  tendsto_measureReal_of_null_frontier h_lim
    (measure_frontier_rankTail_eq_zero j h_no_ties (frontier_rankTailGeSet_subset m j k))

/-- **Portmanteau convergence for strict rank tail-count sets**: if `μs` converges weakly to
`μ` on `Fin m → ℝ` and `μ` assigns measure zero to every tie hyperplane `{s | s i = s j}`
(`i ≠ j`), then `(μs r).real (rankTailGtSet m j k)` converges to `μ.real (rankTailGtSet m j k)`.
-/
theorem tendsto_measureReal_rankTailGtSet {m : ℕ} (j : Fin m) (k : ℤ)
    {ι : Type*} {l : Filter ι} {μ : ProbabilityMeasure (Fin m → ℝ)}
    {μs : ι → ProbabilityMeasure (Fin m → ℝ)} (h_lim : Tendsto μs l (𝓝 μ))
    (h_no_ties : ∀ i ∈ Finset.univ.erase j, (μ : Measure (Fin m → ℝ)) {s | s i = s j} = 0) :
    Tendsto (fun r ↦ (μs r : Measure (Fin m → ℝ)).real (rankTailGtSet m j k)) l
      (𝓝 ((μ : Measure (Fin m → ℝ)).real (rankTailGtSet m j k))) :=
  tendsto_measureReal_of_null_frontier h_lim
    (measure_frontier_rankTail_eq_zero j h_no_ties (frontier_rankTailGtSet_subset m j k))

/-- Under a tie-free limit measure `μ` on `Fin m → ℝ`, the tie-inclusive and strict rank
tail-count sets have identical probability: `μ.real (rankTailGeSet m j k) =
μ.real (rankTailGtSet m j k)`. -/
theorem measureReal_rankTailGeSet_eq_rankTailGtSet {m : ℕ} (j : Fin m) (k : ℤ)
    {μ : Measure (Fin m → ℝ)}
    (h_no_ties : ∀ i ∈ Finset.univ.erase j, μ {s | s i = s j} = 0) :
    μ.real (rankTailGeSet m j k) = μ.real (rankTailGtSet m j k) := by
  have h_null : μ (rankTailGeSet m j k \ rankTailGtSet m j k) = 0 :=
    measure_frontier_rankTail_eq_zero j h_no_ties (rankTailGeSet_sdiff_rankTailGtSet_subset m j k)
  exact measureReal_congr (EventuallySubset.antisymm
    (ae_subset.mpr h_null) (rankTailGtSet_subset_rankTailGeSet m j k).eventuallySubset)

end RankPortmanteau

end PaperLib.ProbabilityTheory
