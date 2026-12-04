module

public import PaperLib.Probability.RandomMatrixUniversality.EdgeStability
public import PaperLib.Probability.RandomMatrixUniversality.GaussianResolvent

import Mathlib.Data.Nat.Factorial.DoubleFactorial
import TauCeti.MeasureTheory.Integral.Pi
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Truncated Generalized Gaussian Model and Product-Measure Transfer Bounds

standard Lean axioms Gaussian coordinate models and measure-transfer utilities for the
generalized Wigner edge
Lindeberg comparison:

1. **Product-measure coordinate update identities** (`map_update_prod_pi_eq`,
   `integral_pi_update_eq`, `integral_pi_update_update_eq`) for 1-coordinate and 2-coordinate
   Lindeberg steps.
2. **Generalized Gaussian coordinate laws** (`fullGaussCoord`, `truncGaussCoord`,
   `truncBlockGaussCoord`) matching `gaussianProfileMatrix s` under `gaussianMatrixMeasure N`.
3. **Symmetry, even-moment tail bounds, and truncated moments**: odd moments vanish identically
   under `smallCond (gaussianReal 0 v) τ`, 24th-moment Markov gives polynomial tails `O(N^{-3})`
   (diagonal), `O(N^{-4})` (`τ = N^{-1/3}`), and `O(N^{-6})` (off-diagonal), yielding uniform
   variance/fourth-moment bounds and `O(N^{-5/3 - min ε 1 / 4})` off-diagonal variance matching.
4. **Ensemble constructors & untruncation**: every hybrid coordinate swap `hybridCoord` satisfies
   `EdgeEnsembleHyp` with uniform constants, adding bounded block-supported matrices preserves
   `EdgeEnsembleHyp` (`edgeEnsembleHypBlockShift`), and untruncating `truncBlockGaussCoord` to
   `fullGaussCoord` incurs total-variation error `O(N^{-2})`.
-/

noncomputable section

open Complex Finset Filter MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped BigOperators ENNReal Matrix.Norms.L2Operator Nat NNReal Topology

namespace ProbabilityTheory

public section

/-! ### Section 1: Product-Measure Single- and Two-Coordinate Update Identities -/

/-- Replacing coordinate `p` in `Measure.pi μ` by an independent draw from `ν` yields
`Measure.pi (Function.update μ p ν)`. -/
theorem map_update_prod_pi_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → Type*} [∀ i, MeasurableSpace (α i)]
    (μ : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (μ i)]
    (p : ι) (ν : Measure (α p)) [IsProbabilityMeasure ν] :
    ((Measure.pi μ).prod ν).map (fun w ↦ Function.update w.1 p w.2) =
      Measure.pi (Function.update μ p ν) := by
  have hmeas_upd : Measurable (fun w : (∀ i, α i) × α p ↦ Function.update w.1 p w.2) :=
    measurable_pi_iff.mpr fun i ↦ by
      by_cases hi : i = p
      · subst hi; simp only [Function.update_self]; exact measurable_snd
      · simp only [Function.update_of_ne hi]; exact (measurable_pi_apply i).comp measurable_fst
  have hprob_upd : ∀ i, IsProbabilityMeasure (Function.update μ p ν i) := fun i ↦ by
    by_cases hi : i = p
    · subst hi; simpa using ‹IsProbabilityMeasure ν›
    · simp only [Function.update_of_ne hi]; infer_instance
  have hsf : ∀ i, SigmaFinite (Function.update μ p ν i) := fun i ↦
    @IsFiniteMeasure.toSigmaFinite _ _ _
      ⟨by rw [(hprob_upd i).measure_univ]; exact ENNReal.one_lt_top⟩
  symm
  refine @Measure.pi_eq _ _ _ _ (Function.update μ p ν) hsf _ fun s hs ↦ ?_
  rw [Measure.map_apply hmeas_upd (MeasurableSet.univ_pi hs)]
  let s' : ∀ i, Set (α i) := Function.update s p Set.univ
  have hs' : ∀ i, MeasurableSet (s' i) := fun i ↦ by
    by_cases hi : i = p
    · subst hi; simp [s']
    · simp [s', hi, hs i]
  have hpre : (fun w : (∀ i, α i) × α p ↦ Function.update w.1 p w.2) ⁻¹' Set.univ.pi s =
      (Set.univ.pi s') ×ˢ (s p) := by
    ext ⟨x, y⟩
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left, Set.mem_prod]
    constructor
    · intro h
      refine ⟨fun i ↦ ?_, by simpa using h p⟩
      by_cases hi : i = p
      · subst hi; simp [s']
      · simpa [s', hi] using h i
    · rintro ⟨hx, hy⟩ i
      by_cases hi : i = p
      · subst hi; simpa using hy
      · simpa [s', hi] using hx i
  rw [hpre, Measure.prod_prod, Measure.pi_pi]
  have hprod : (∏ i : ι, μ i (s' i)) * ν (s p) = ∏ i : ι, Function.update μ p ν i (s i) := by
    rw [← Finset.mul_prod_erase Finset.univ (fun i ↦ μ i (s' i)) (Finset.mem_univ p),
      ← Finset.mul_prod_erase Finset.univ (fun i ↦ Function.update μ p ν i (s i))
        (Finset.mem_univ p)]
    simp only [s', Function.update_self, measure_univ, one_mul]
    rw [mul_comm]
    congr 1
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    have hne : i ≠ p := (Finset.mem_erase.mp hi).1
    simp [hne]
  exact hprod

/-- Fubini identity for a single-coordinate replacement `Measure.pi (Function.update μ p ν)`. -/
theorem integral_pi_update_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → Type*} [∀ i, MeasurableSpace (α i)]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μ : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (μ i)]
    (p : ι) (ν : Measure (α p)) [IsProbabilityMeasure ν]
    {f : (∀ i, α i) → E} (hf : Integrable f (Measure.pi (Function.update μ p ν))) :
    ∫ g, f g ∂(Measure.pi (Function.update μ p ν)) =
      ∫ g, (∫ x, f (Function.update g p x) ∂ν) ∂(Measure.pi μ) := by
  have hmeas_upd : Measurable (fun w : (∀ i, α i) × α p ↦ Function.update w.1 p w.2) :=
    measurable_pi_iff.mpr fun i ↦ by
      by_cases hi : i = p
      · subst hi; simp only [Function.update_self]; exact measurable_snd
      · simp only [Function.update_of_ne hi]; exact (measurable_pi_apply i).comp measurable_fst
  have hmp : MeasurePreserving (fun w : (∀ i, α i) × α p ↦ Function.update w.1 p w.2)
      ((Measure.pi μ).prod ν) (Measure.pi (Function.update μ p ν)) :=
    ⟨hmeas_upd, map_update_prod_pi_eq μ p ν⟩
  have hcomp : Integrable (fun w : (∀ i, α i) × α p ↦ f (Function.update w.1 p w.2))
      ((Measure.pi μ).prod ν) := hmp.integrable_comp_of_integrable hf
  rw [← map_update_prod_pi_eq μ p ν, integral_map hmeas_upd.aemeasurable
    (by rw [map_update_prod_pi_eq]; exact hf.aestronglyMeasurable), integral_prod _ hcomp]

/-- Replacing two distinct coordinates `p ≠ q` in `Measure.pi μ` by independent draws from
`ν₁ × ν₂` yields `Measure.pi (Function.update (Function.update μ p ν₁) q ν₂)`. -/
theorem map_update_update_prod_pi_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → Type*} [∀ i, MeasurableSpace (α i)]
    (μ : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (μ i)]
    {p q : ι} (hpq : p ≠ q)
    (ν₁ : Measure (α p)) [IsProbabilityMeasure ν₁]
    (ν₂ : Measure (α q)) [IsProbabilityMeasure ν₂] :
    ((Measure.pi μ).prod (ν₁.prod ν₂)).map
        (fun w ↦ Function.update (Function.update w.1 p w.2.1) q w.2.2) =
      Measure.pi (Function.update (Function.update μ p ν₁) q ν₂) := by
  have hmeas_upd : Measurable (fun w : (∀ i, α i) × α p × α q ↦
      Function.update (Function.update w.1 p w.2.1) q w.2.2) :=
    measurable_pi_iff.mpr fun i ↦ by
      by_cases hq : i = q
      · subst hq; simp only [Function.update_self]; exact measurable_snd.comp measurable_snd
      · simp only [Function.update_of_ne hq]
        by_cases hp : i = p
        · subst hp; simp only [Function.update_self]; exact measurable_fst.comp measurable_snd
        · simp only [Function.update_of_ne hp]; exact (measurable_pi_apply i).comp measurable_fst
  let μ' : ∀ i, Measure (α i) := Function.update (Function.update μ p ν₁) q ν₂
  have hprob_μ' : ∀ i, IsProbabilityMeasure (μ' i) := fun i ↦ by
    dsimp only [μ']
    by_cases hq : i = q
    · subst hq; simpa using ‹IsProbabilityMeasure ν₂›
    · simp only [Function.update_of_ne hq]
      by_cases hp : i = p
      · subst hp; simpa using ‹IsProbabilityMeasure ν₁›
      · simp only [Function.update_of_ne hp]; infer_instance
  have hsf : ∀ i, SigmaFinite (μ' i) := fun i ↦
    @IsFiniteMeasure.toSigmaFinite _ _ _
      ⟨by rw [(hprob_μ' i).measure_univ]; exact ENNReal.one_lt_top⟩
  symm
  refine @Measure.pi_eq _ _ _ _ μ' hsf _ fun s hs ↦ ?_
  rw [Measure.map_apply hmeas_upd (MeasurableSet.univ_pi hs)]
  let s' : ∀ i, Set (α i) := Function.update (Function.update s p Set.univ) q Set.univ
  have hpre : (fun w : (∀ i, α i) × α p × α q ↦
        Function.update (Function.update w.1 p w.2.1) q w.2.2) ⁻¹' Set.univ.pi s =
      (Set.univ.pi s') ×ˢ ((s p) ×ˢ (s q)) := by
    ext ⟨x, y₁, y₂⟩
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left, Set.mem_prod]
    constructor
    · intro h
      refine ⟨fun i ↦ ?_, ?_, by simpa using h q⟩
      · by_cases hq : i = q
        · subst hq; simp [s']
        · by_cases hp : i = p
          · subst hp; simp [s', hq]
          · simpa [s', hq, hp] using h i
      · simpa [Function.update_of_ne hpq] using h p
    · rintro ⟨hx, hy₁, hy₂⟩ i
      by_cases hq : i = q
      · subst hq; simpa using hy₂
      · by_cases hp : i = p
        · subst hp; simpa [hq] using hy₁
        · simpa [s', hq, hp] using hx i
  rw [hpre, Measure.prod_prod, Measure.prod_prod, Measure.pi_pi]
  have h1 : ∏ i : ι, μ i (s' i) =
      ∏ i ∈ (Finset.univ.erase q).erase p, μ i (s i) := by
    rw [← Finset.mul_prod_erase Finset.univ (fun i ↦ μ i (s' i)) (Finset.mem_univ q),
      ← Finset.mul_prod_erase (Finset.univ.erase q) (fun i ↦ μ i (s' i))
        (Finset.mem_erase.mpr ⟨hpq, Finset.mem_univ p⟩)]
    simp only [s', Function.update_self, Function.update_of_ne hpq, measure_univ, one_mul]
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    have hip : i ≠ p := (Finset.mem_erase.mp hi).1
    have hiq : i ≠ q := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
    simp [hip, hiq]
  have h2 : ∏ i : ι, μ' i (s i) =
      ν₂ (s q) * (ν₁ (s p) * ∏ i ∈ (Finset.univ.erase q).erase p, μ i (s i)) := by
    rw [← Finset.mul_prod_erase Finset.univ (fun i ↦ μ' i (s i)) (Finset.mem_univ q),
      ← Finset.mul_prod_erase (Finset.univ.erase q) (fun i ↦ μ' i (s i))
        (Finset.mem_erase.mpr ⟨hpq, Finset.mem_univ p⟩)]
    simp only [μ', Function.update_self, Function.update_of_ne hpq]
    congr 2
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    have hip : i ≠ p := (Finset.mem_erase.mp hi).1
    have hiq : i ≠ q := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
    simp [hip, hiq]
  rw [h1, h2]; ring

/-- Fubini identity for a simultaneous two-coordinate replacement (`p ≠ q`). -/
theorem integral_pi_update_update_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → Type*} [∀ i, MeasurableSpace (α i)]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μ : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (μ i)]
    {p q : ι} (hpq : p ≠ q)
    (ν₁ : Measure (α p)) [IsProbabilityMeasure ν₁]
    (ν₂ : Measure (α q)) [IsProbabilityMeasure ν₂]
    {f : (∀ i, α i) → E}
    (hf : Integrable f (Measure.pi (Function.update (Function.update μ p ν₁) q ν₂))) :
    ∫ g, f g ∂(Measure.pi (Function.update (Function.update μ p ν₁) q ν₂)) =
      ∫ g, (∫ w : α p × α q, f (Function.update (Function.update g p w.1) q w.2)
        ∂(ν₁.prod ν₂)) ∂(Measure.pi μ) := by
  have hmeas_upd : Measurable (fun w : (∀ i, α i) × α p × α q ↦
      Function.update (Function.update w.1 p w.2.1) q w.2.2) :=
    measurable_pi_iff.mpr fun i ↦ by
      by_cases hq : i = q
      · subst hq; simp only [Function.update_self]; exact measurable_snd.comp measurable_snd
      · simp only [Function.update_of_ne hq]
        by_cases hp : i = p
        · subst hp; simp only [Function.update_self]; exact measurable_fst.comp measurable_snd
        · simp only [Function.update_of_ne hp]; exact (measurable_pi_apply i).comp measurable_fst
  have hmp : MeasurePreserving
      (fun w : (∀ i, α i) × α p × α q ↦ Function.update (Function.update w.1 p w.2.1) q w.2.2)
      ((Measure.pi μ).prod (ν₁.prod ν₂))
      (Measure.pi (Function.update (Function.update μ p ν₁) q ν₂)) :=
    ⟨hmeas_upd, map_update_update_prod_pi_eq μ hpq ν₁ ν₂⟩
  have hcomp : Integrable
      (fun w : (∀ i, α i) × α p × α q ↦ f (Function.update (Function.update w.1 p w.2.1) q w.2.2))
      ((Measure.pi μ).prod (ν₁.prod ν₂)) := hmp.integrable_comp_of_integrable hf
  rw [← map_update_update_prod_pi_eq μ hpq ν₁ ν₂, integral_map hmeas_upd.aemeasurable
    (by rw [map_update_update_prod_pi_eq μ hpq ν₁ ν₂]; exact hf.aestronglyMeasurable),
    integral_prod _ hcomp]

/-! ### Section 2: Generalized Gaussian Coordinate Laws -/

/-- Nonnegative real coordinate variance associated with a matrix variance profile `s`:
`s i i` on the diagonal and `s i j / 2` off the diagonal. -/
def profileCoordVar {N : ℕ} (s : Fin N → Fin N → ℝ) (p : Fin N × Fin N) : ℝ≥0 :=
  Real.toNNReal (if p.1 = p.2 then s p.1 p.1 else s p.1 p.2 / 2)

/-- Diagonal evaluation of `profileCoordVar`. -/
@[simp] theorem profileCoordVar_diag {N : ℕ} (s : Fin N → Fin N → ℝ) (i : Fin N) :
    profileCoordVar s (i, i) = Real.toNNReal (s i i) := by
  simp [profileCoordVar]

/-- Off-diagonal evaluation of `profileCoordVar`. -/
@[simp] theorem profileCoordVar_offDiag {N : ℕ} (s : Fin N → Fin N → ℝ) {i j : Fin N}
    (hij : i ≠ j) : profileCoordVar s (i, j) = Real.toNNReal (s i j / 2) := by
  simp [profileCoordVar, hij]

/-- Coercion of `profileCoordVar s p` to `ℝ` when `s` is entrywise nonnegative. -/
theorem coe_profileCoordVar {N : ℕ} {s : Fin N → Fin N → ℝ} (hnn : ∀ i j, 0 ≤ s i j)
    (p : Fin N × Fin N) :
    (profileCoordVar s p : ℝ) = if p.1 = p.2 then s p.1 p.1 else s p.1 p.2 / 2 := by
  unfold profileCoordVar
  split_ifs with h
  · exact Real.coe_toNNReal _ (hnn p.1 p.1)
  · exact Real.coe_toNNReal _ (by linarith [hnn p.1 p.2])

/-- Upper bound `(profileCoordVar s p : ℝ) ≤ c / N` when `0 ≤ s i j ≤ c / N`. -/
theorem coe_profileCoordVar_le {N : ℕ} {s : Fin N → Fin N → ℝ} {c : ℝ}
    (hnn : ∀ i j, 0 ≤ s i j) (hle : ∀ i j, s i j ≤ c / (N : ℝ)) (p : Fin N × Fin N) :
    (profileCoordVar s p : ℝ) ≤ c / (N : ℝ) := by
  rw [coe_profileCoordVar hnn]
  split_ifs with h
  · exact hle p.1 p.1
  · linarith [hnn p.1 p.2, hle p.1 p.2]

/-- Untruncated centered Gaussian coordinate law `N(0, profileCoordVar s p)`. -/
def fullGaussCoord {N : ℕ} (s : Fin N → Fin N → ℝ) (p : Fin N × Fin N) : Measure ℝ :=
  gaussianReal 0 (profileCoordVar s p)

/-- Definitional expansion of `fullGaussCoord`. -/
theorem fullGaussCoord_def {N : ℕ} (s : Fin N → Fin N → ℝ) (p : Fin N × Fin N) :
    fullGaussCoord s p = gaussianReal 0 (profileCoordVar s p) := by rfl

/-- Each `fullGaussCoord s p` is a probability measure. -/
theorem isProbabilityMeasure_fullGaussCoord {N : ℕ} (s : Fin N → Fin N → ℝ) (p : Fin N × Fin N) :
    IsProbabilityMeasure (fullGaussCoord s p) := by
  rw [fullGaussCoord_def]; infer_instance

/-- Block-zeroed truncated Gaussian coordinate law: `dirac 0` on `blockCoords T`, and
`smallCond (fullGaussCoord s p) (stage2Cutoff N ε p)` outside `blockCoords T`. -/
def truncGaussCoord {N : ℕ} (s : Fin N → Fin N → ℝ) (ε : ℝ) (T : Finset (Fin N × Fin N))
    (p : Fin N × Fin N) : Measure ℝ :=
  if p ∈ blockCoords T then Measure.dirac 0
  else smallCond (fullGaussCoord s p) (stage2Cutoff N ε p)

/-- Definitional expansion of `truncGaussCoord`. -/
theorem truncGaussCoord_def {N : ℕ} (s : Fin N → Fin N → ℝ) (ε : ℝ) (T : Finset (Fin N × Fin N))
    (p : Fin N × Fin N) :
    truncGaussCoord s ε T p =
      if p ∈ blockCoords T then Measure.dirac 0
      else smallCond (fullGaussCoord s p) (stage2Cutoff N ε p) := by rfl

/-- Each `truncGaussCoord s ε T p` is a probability measure. -/
theorem isProbabilityMeasure_truncGaussCoord {N : ℕ} (s : Fin N → Fin N → ℝ) (ε : ℝ)
    (T : Finset (Fin N × Fin N)) (p : Fin N × Fin N) :
    IsProbabilityMeasure (truncGaussCoord s ε T p) := by
  rw [truncGaussCoord_def]
  split_ifs
  · infer_instance
  · exact @isProbabilityMeasure_smallCond _ (isProbabilityMeasure_fullGaussCoord s p) _

/-- Coordinatewise cutoff used to truncate all Gaussian entries (at `N^{-1/3}` on `blockCoords T`
and at `stage2Cutoff N ε p` outside `blockCoords T`). -/
def blockGaussCutoff (N : ℕ) (ε : ℝ) (T : Finset (Fin N × Fin N)) (p : Fin N × Fin N) : ℝ :=
  if p ∈ blockCoords T then (N : ℝ) ^ (-(1 : ℝ) / 3) else stage2Cutoff N ε p

/-- Definitional expansion of `blockGaussCutoff`. -/
theorem blockGaussCutoff_def (N : ℕ) (ε : ℝ) (T : Finset (Fin N × Fin N)) (p : Fin N × Fin N) :
    blockGaussCutoff N ε T p =
      if p ∈ blockCoords T then (N : ℝ) ^ (-(1 : ℝ) / 3) else stage2Cutoff N ε p := by rfl

/-- Full truncated Gaussian coordinate law `smallCond (fullGaussCoord s p) (blockGaussCutoff ...)`,
agreeing with `truncGaussCoord` outside `blockCoords T` and truncated at `N^{-1/3}` inside
`blockCoords T`. -/
def truncBlockGaussCoord {N : ℕ} (s : Fin N → Fin N → ℝ) (ε : ℝ) (T : Finset (Fin N × Fin N))
    (p : Fin N × Fin N) : Measure ℝ :=
  smallCond (fullGaussCoord s p) (blockGaussCutoff N ε T p)

/-- Definitional expansion of `truncBlockGaussCoord`. -/
theorem truncBlockGaussCoord_def {N : ℕ} (s : Fin N → Fin N → ℝ) (ε : ℝ)
    (T : Finset (Fin N × Fin N)) (p : Fin N × Fin N) :
    truncBlockGaussCoord s ε T p =
      smallCond (fullGaussCoord s p) (blockGaussCutoff N ε T p) := by rfl

/-- Each `truncBlockGaussCoord s ε T p` is a probability measure. -/
theorem isProbabilityMeasure_truncBlockGaussCoord {N : ℕ} (s : Fin N → Fin N → ℝ) (ε : ℝ)
    (T : Finset (Fin N × Fin N)) (p : Fin N × Fin N) :
    IsProbabilityMeasure (truncBlockGaussCoord s ε T p) :=
  @isProbabilityMeasure_smallCond _ (isProbabilityMeasure_fullGaussCoord s p) _

/-- Hybrid coordinate family taking `ν₂` on `S` and `ν₁` outside `S`. -/
def hybridCoord {N : ℕ} (ν₁ ν₂ : Fin N × Fin N → Measure ℝ) (S : Finset (Fin N × Fin N))
    (p : Fin N × Fin N) : Measure ℝ :=
  if p ∈ S then ν₂ p else ν₁ p

/-- Definitional expansion of `hybridCoord`. -/
theorem hybridCoord_def {N : ℕ} (ν₁ ν₂ : Fin N × Fin N → Measure ℝ) (S : Finset (Fin N × Fin N))
    (p : Fin N × Fin N) : hybridCoord ν₁ ν₂ S p = if p ∈ S then ν₂ p else ν₁ p := by rfl

/-- Each `hybridCoord ν₁ ν₂ S p` is a probability measure whenever `ν₁, ν₂` are. -/
theorem isProbabilityMeasure_hybridCoord {N : ℕ} {ν₁ ν₂ : Fin N × Fin N → Measure ℝ}
    (h₁ : ∀ p, IsProbabilityMeasure (ν₁ p)) (h₂ : ∀ p, IsProbabilityMeasure (ν₂ p))
    (S : Finset (Fin N × Fin N)) (p : Fin N × Fin N) :
    IsProbabilityMeasure (hybridCoord ν₁ ν₂ S p) := by
  rw [hybridCoord_def]; split_ifs
  · exact h₂ p
  · exact h₁ p

/-- Pushforward equivalence identifying `(Measure.pi (fullGaussCoord s)).map hermOfCoord` with
`(gaussianMatrixMeasure N).map (gaussianProfileMatrix s)` for any symmetric nonnegative profile
`s`. -/
theorem map_hermOfCoord_fullGaussCoord_eq {N : ℕ} {s : Fin N → Fin N → ℝ}
    (hsym : ∀ i j, s i j = s j i) (hnn : ∀ i j, 0 ≤ s i j) :
    (Measure.pi (fullGaussCoord s)).map hermOfCoord =
      (gaussianMatrixMeasure N).map (gaussianProfileMatrix s) := by
  let scale : (Fin N × Fin N → ℝ) → (Fin N × Fin N → ℝ) :=
    fun g p ↦ Real.sqrt (profileCoordVar s p : ℝ) * g p
  have hmeas_scale : Measurable scale :=
    measurable_pi_iff.mpr fun p ↦ measurable_const.mul (measurable_pi_apply p)
  have hmeas_herm : Measurable (hermOfCoord (N := N)) := measurable_hermOfCoord N
  have hsf : ∀ p, SigmaFinite (fullGaussCoord s p) := fun p ↦
    @IsFiniteMeasure.toSigmaFinite _ _ _
      ⟨by rw [(isProbabilityMeasure_fullGaussCoord s p).measure_univ]; exact ENNReal.one_lt_top⟩
  have hmap_pi : (gaussianMatrixMeasure N).map scale = Measure.pi (fullGaussCoord s) := by
    symm
    refine @Measure.pi_eq _ _ _ _ (fullGaussCoord s) hsf _ fun A hA ↦ ?_
    rw [Measure.map_apply hmeas_scale (MeasurableSet.univ_pi hA)]
    have hpre : scale ⁻¹' Set.univ.pi A =
        Set.univ.pi fun p ↦ (fun x : ℝ ↦ Real.sqrt (profileCoordVar s p : ℝ) * x) ⁻¹' A p := by
      ext g; simp [scale]
    rw [hpre, gaussianMatrixMeasure_def, Measure.pi_pi]
    refine Finset.prod_congr rfl fun p _ ↦ ?_
    have h1d : (gaussianReal 0 1).map (fun x : ℝ ↦ Real.sqrt (profileCoordVar s p : ℝ) * x) =
        fullGaussCoord s p := by
      rw [gaussianReal_map_const_mul, mul_zero, fullGaussCoord_def]
      congr 1
      ext
      simp only [mul_one, NNReal.coe_mk, Real.sq_sqrt (NNReal.coe_nonneg _)]
    have hm : Measurable (fun x : ℝ ↦ Real.sqrt (profileCoordVar s p : ℝ) * x) :=
      measurable_const.mul measurable_id
    rw [← h1d, Measure.map_apply hm (hA p)]
  have hcomp : hermOfCoord ∘ scale = gaussianProfileMatrix s := by
    funext g
    ext i j
    simp only [Function.comp_apply, hermOfCoord_def, scale]
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · have hne : i ≠ j := hlt.ne
      have hne' : j ≠ i := hlt.ne'
      rw [ite_eq_left hlt, gaussianProfileMatrix_apply_of_lt s g hlt]
      simp only [coe_profileCoordVar hnn, hne, hne', ite_false, hsym j i]
      apply Complex.ext <;> simp
    · rw [ite_eq_right (lt_irrefl i), ite_eq_left rfl, gaussianProfileMatrix_apply_self]
      simp only [coe_profileCoordVar hnn, ite_true]
      apply Complex.ext <;> simp
    · have hnot : ¬ i < j := not_lt.mpr hgt.le
      have hne : i ≠ j := hgt.ne'
      have hne' : j ≠ i := hgt.ne
      rw [ite_eq_right hnot, ite_eq_right hne, gaussianProfileMatrix_apply_of_gt s g hgt]
      simp only [coe_profileCoordVar hnn, hne, hne', ite_false, hsym i j]
      apply Complex.ext <;> simp
  rw [← hmap_pi, Measure.map_map hmeas_herm hmeas_scale, hcomp]

/-! ### Section 3: Symmetry, Moments, and Tail Bounds for Truncated Gaussians -/

/-- Every odd moment of `smallCond (gaussianReal 0 v) τ` vanishes identically by reflection
symmetry `x ↦ -x` whenever `0 ≤ τ` and `tailProb (gaussianReal 0 v) τ < 1`. -/
theorem integral_odd_smallCond_gaussianReal (v : ℝ≥0) {τ : ℝ} (hτ : 0 ≤ τ)
    (hp : tailProb (gaussianReal 0 v) τ < 1) (n : ℕ) :
    ∫ x : ℝ, x ^ (2 * n + 1) ∂(smallCond (gaussianReal 0 v) τ) = 0 := by
  let S : Set ℝ := {x : ℝ | |x| ≤ τ}
  have hmeas_S : MeasurableSet S :=
    measurableSet_le continuous_abs.measurable measurable_const
  have hrest : (gaussianReal 0 v).restrict S =
      ENNReal.ofReal (1 - tailProb (gaussianReal 0 v) τ) • smallCond (gaussianReal 0 v) τ := by
    have h1 := congrArg (fun m : Measure ℝ ↦ m.restrict S)
      (measure_eq_convex_smallCond_largeCond (gaussianReal 0 v) τ)
    rw [Measure.restrict_add, Measure.restrict_smul, Measure.restrict_smul] at h1
    have hs_eq : (smallCond (gaussianReal 0 v) τ).restrict S = smallCond (gaussianReal 0 v) τ :=
      Measure.restrict_eq_self_of_ae_mem (ae_abs_le_smallCond hτ)
    have hl_eq : ENNReal.ofReal (tailProb (gaussianReal 0 v) τ) •
        (largeCond (gaussianReal 0 v) τ).restrict S = 0 := by
      by_cases hp0 : 0 < tailProb (gaussianReal 0 v) τ
      · have hzero : (largeCond (gaussianReal 0 v) τ).restrict S = 0 := by
          rw [Measure.restrict_eq_zero]
          have hlt := ae_lt_abs_largeCond hp0
          rw [ae_iff] at hlt
          exact measure_mono_null (fun x hx ↦ not_lt.mpr hx) hlt
        rw [hzero, smul_zero]
      · have h0 : tailProb (gaussianReal 0 v) τ = 0 :=
          le_antisymm (not_lt.mp hp0) (tailProb_mem_Icc _ _).1
        rw [h0, ENNReal.ofReal_zero, zero_smul]
    rw [hs_eq, hl_eq, add_zero] at h1
    exact h1
  have hsc_eq : smallCond (gaussianReal 0 v) τ =
      (ENNReal.ofReal (1 - tailProb (gaussianReal 0 v) τ))⁻¹ • (gaussianReal 0 v).restrict S := by
    rw [hrest, smul_smul,
      ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr (sub_pos.mpr hp)).ne' ENNReal.ofReal_ne_top,
      one_smul]
  have hneg_map : (smallCond (gaussianReal 0 v) τ).map (fun x : ℝ ↦ -x) =
      smallCond (gaussianReal 0 v) τ := by
    rw [hsc_eq, Measure.map_smul]
    · congr 1
      have hsym_set : (fun x : ℝ ↦ -x) ⁻¹' S = S := by ext x; simp [S]
      calc Measure.map (fun x : ℝ ↦ -x) ((gaussianReal 0 v).restrict S)
          = Measure.map (fun x : ℝ ↦ -x)
              ((gaussianReal 0 v).restrict ((fun x : ℝ ↦ -x) ⁻¹' S)) := by rw [hsym_set]
        _ = (Measure.map (fun x : ℝ ↦ -x) (gaussianReal 0 v)).restrict S :=
              (Measure.restrict_map measurable_neg hmeas_S).symm
        _ = (gaussianReal 0 v).restrict S := by rw [gaussianReal_map_neg, neg_zero]
    · exact measurable_neg.aemeasurable
  have hneg_eq : ∫ x : ℝ, (-x) ^ (2 * n + 1) ∂(smallCond (gaussianReal 0 v) τ) =
      ∫ x : ℝ, x ^ (2 * n + 1) ∂(smallCond (gaussianReal 0 v) τ) := by
    have h1 := integral_map measurable_neg.aemeasurable
      (f := fun x : ℝ ↦ x ^ (2 * n + 1)) (continuous_pow _).measurable.aestronglyMeasurable
      (μ := smallCond (gaussianReal 0 v) τ)
    rw [hneg_map] at h1
    exact h1.symm
  have hodd : ∫ x : ℝ, (-x) ^ (2 * n + 1) ∂(smallCond (gaussianReal 0 v) τ) =
      -(∫ x : ℝ, x ^ (2 * n + 1) ∂(smallCond (gaussianReal 0 v) τ)) := by
    simp_rw [Odd.neg_pow ⟨n, rfl⟩, integral_neg]
  linarith

/-- Mean zero of `smallCond (gaussianReal 0 v) τ` when `0 ≤ τ` and `tailProb < 1`. -/
theorem integral_smallCond_gaussianReal_eq_zero (v : ℝ≥0) {τ : ℝ} (hτ : 0 ≤ τ)
    (hp : tailProb (gaussianReal 0 v) τ < 1) :
    ∫ x : ℝ, x ∂(smallCond (gaussianReal 0 v) τ) = 0 := by
  simpa using integral_odd_smallCond_gaussianReal v hτ hp 0

/-- Even-moment Markov tail bound for `gaussianReal 0 v`:
`tailProb (gaussianReal 0 v) τ ≤ v^k * (2k - 1)‼ / τ^(2k)`. -/
theorem tailProb_gaussianReal_le_pow (v : ℝ≥0) {τ : ℝ} (hτ : 0 < τ) (k : ℕ) :
    tailProb (gaussianReal 0 v) τ ≤
      (v : ℝ) ^ k * ((2 * k - 1 : ℕ)‼ : ℝ) / τ ^ (2 * k) := by
  have hint : Integrable (fun x : ℝ ↦ x ^ (2 * k)) (gaussianReal 0 v) := by
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp
    · have hmem := memLp_id_gaussianReal' (μ := (0 : ℝ)) (v := v)
        ((2 * k : ℕ) : ℝ≥0∞) (ENNReal.natCast_ne_top _)
      simpa [pow_mul, sq_abs] using hmem.integrable_norm_pow (by omega)
  have hmom : ∫ x : ℝ, x ^ (2 * k) ∂(gaussianReal 0 v) =
      (v : ℝ) ^ k * ((2 * k - 1 : ℕ)‼ : ℝ) := by
    simpa using integral_sub_pow_two_mul_gaussianReal 0 v k
  have hpow_pos : 0 < τ ^ (2 * k) := pow_pos hτ (2 * k)
  have hmeas : MeasurableSet {x : ℝ | τ < |x|} :=
    measurableSet_lt measurable_const continuous_abs.measurable
  have hind : ∀ x : ℝ, τ ^ (2 * k) * {y : ℝ | τ < |y|}.indicator (1 : ℝ → ℝ) x ≤
      x ^ (2 * k) := fun x ↦ by
    by_cases hx : τ < |x|
    · rw [Set.indicator_of_mem hx, Pi.one_apply, mul_one]
      have hsq : |x| ^ (2 * k) = x ^ (2 * k) := by simp [pow_mul]
      rw [← hsq]
      exact pow_le_pow_left₀ hτ.le hx.le (2 * k)
    · rw [Set.indicator_of_notMem hx, mul_zero]
      exact Even.pow_nonneg (even_two_mul k) x
  have hint_ind : Integrable
      (fun x : ℝ ↦ τ ^ (2 * k) * {y : ℝ | τ < |y|}.indicator (1 : ℝ → ℝ) x)
      (gaussianReal 0 v) :=
    ((integrable_const (1 : ℝ)).indicator hmeas).const_mul _
  have hle := integral_mono hint_ind hint hind
  rw [integral_const_mul, integral_indicator_one hmeas, ← tailProb_def] at hle
  rw [le_div_iff₀ hpow_pos, mul_comm]
  linarith [hle, hmom]

/-- Explicit 24th-moment constant `(23 : ℕ)‼` as a real number. -/
def gaussTailConst : ℝ := ((2 * 12 - 1 : ℕ)‼ : ℝ)

/-- Positivity of `gaussTailConst`. -/
theorem gaussTailConst_pos : 0 < gaussTailConst := by
  unfold gaussTailConst
  exact Nat.cast_pos.mpr (Nat.doubleFactorial_pos _)

/-- Tail probability bounds for `fullGaussCoord s p` using the 24th Gaussian moment:
- `τ = N^{-1/3}` gives `≤ gaussTailConst * c ^ 12 * N^{-4}`;
- diagonal `stage2Cutoff` gives `≤ gaussTailConst * c ^ 12 * N^{-3}`;
- off-diagonal `stage2Cutoff` gives `≤ gaussTailConst * c ^ 12 * N^{-6}`. -/
theorem tailProb_fullGaussCoord_le {N : ℕ} (hN : 0 < N) {s : Fin N → Fin N → ℝ} {c ε : ℝ}
    (hc : 0 < c) (hε : 0 < ε) (hnn : ∀ i j, 0 ≤ s i j) (hle : ∀ i j, s i j ≤ c / (N : ℝ))
    (p : Fin N × Fin N) :
    tailProb (fullGaussCoord s p) ((N : ℝ) ^ (-(1 : ℝ) / 3)) ≤
        gaussTailConst * c ^ 12 * (N : ℝ) ^ (-4 : ℝ) ∧
      tailProb (fullGaussCoord s p) (stage2Cutoff N ε p) ≤
        gaussTailConst * c ^ 12 *
          (if p.1 = p.2 then (N : ℝ) ^ (-3 : ℝ) else (N : ℝ) ^ (-6 : ℝ)) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hN1 : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr hN
  have hv_le : (profileCoordVar s p : ℝ) ≤ c / (N : ℝ) := coe_profileCoordVar_le hnn hle p
  have hstep (α β : ℝ) (hβ : 24 * α - 12 ≤ β) :
      tailProb (fullGaussCoord s p) ((N : ℝ) ^ (-α)) ≤
        gaussTailConst * c ^ 12 * (N : ℝ) ^ β := by
    have hτ : 0 < (N : ℝ) ^ (-α) := Real.rpow_pos_of_pos hNpos (-α)
    have h1 := tailProb_gaussianReal_le_pow (profileCoordVar s p) hτ 12
    have hv12 : (profileCoordVar s p : ℝ) ^ 12 ≤ c ^ 12 * (N : ℝ) ^ (-12 : ℝ) := by
      calc (profileCoordVar s p : ℝ) ^ 12 ≤ (c / (N : ℝ)) ^ 12 :=
            pow_le_pow_left₀ (NNReal.coe_nonneg _) hv_le 12
        _ = c ^ 12 * ((N : ℝ) ^ (12 : ℕ))⁻¹ := by rw [div_pow, div_eq_mul_inv]
        _ = c ^ 12 * (N : ℝ) ^ (-12 : ℝ) := by
            rw [← Real.rpow_natCast (N : ℝ) 12, ← Real.rpow_neg hNpos.le]; norm_num
    have hden : ((N : ℝ) ^ (-α)) ^ (2 * 12) = (N : ℝ) ^ (-24 * α) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hNpos.le]; congr 1; push_cast; ring
    rw [fullGaussCoord_def]
    calc tailProb (gaussianReal 0 (profileCoordVar s p)) ((N : ℝ) ^ (-α))
        ≤ (profileCoordVar s p : ℝ) ^ 12 * gaussTailConst / ((N : ℝ) ^ (-α)) ^ (2 * 12) := h1
      _ ≤ (c ^ 12 * (N : ℝ) ^ (-12 : ℝ)) * gaussTailConst / (N : ℝ) ^ (-24 * α) := by
          rw [hden]
          exact div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_right hv12 gaussTailConst_pos.le)
            (Real.rpow_pos_of_pos hNpos _).le
      _ = gaussTailConst * c ^ 12 * ((N : ℝ) ^ (-12 : ℝ) * (N : ℝ) ^ (24 * α)) := by
          rw [div_eq_mul_inv, ← Real.rpow_neg hNpos.le, show -(-24 * α) = 24 * α by ring]; ring
      _ = gaussTailConst * c ^ 12 * (N : ℝ) ^ (24 * α - 12) := by
          rw [← Real.rpow_add hNpos]; congr 2; ring
      _ ≤ gaussTailConst * c ^ 12 * (N : ℝ) ^ β :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hN1 hβ)
            (mul_nonneg gaussTailConst_pos.le (pow_nonneg hc.le 12))
  have hδ_le : stage2Delta ε ≤ 1 / 64 := by
    rw [stage2Delta_def]; linarith [min_le_right ε 1]
  have hδ_pos : 0 < stage2Delta ε := by
    rw [stage2Delta_def]; exact div_pos (lt_min hε zero_lt_one) (by norm_num)
  refine ⟨?_, ?_⟩
  · simpa only [neg_div] using hstep (1 / 3) (-4) (by norm_num)
  · rw [stage2Cutoff_def]
    split_ifs with hp
    · exact hstep (stage2DiagExp ε) (-3) (by rw [stage2DiagExp_def]; linarith)
    · exact hstep (stage2OffExp ε) (-6) (by rw [stage2OffExp_def]; linarith)

/-- Under the threshold `4 * gaussTailConst * (c + 1) ^ 13 ≤ N ^ 2`, both the `N^{-1/3}` and
`stage2Cutoff` tail probabilities of `fullGaussCoord s p` are at most `1 / 2`. -/
theorem tailProb_fullGaussCoord_le_half {N : ℕ} (hN : 0 < N) {s : Fin N → Fin N → ℝ} {c ε : ℝ}
    (hc : 0 < c) (hε : 0 < ε) (hnn : ∀ i j, 0 ≤ s i j) (hle : ∀ i j, s i j ≤ c / (N : ℝ))
    (hNlarge : 4 * gaussTailConst * (c + 1) ^ 13 ≤ (N : ℝ) ^ (2 : ℝ)) (p : Fin N × Fin N) :
    tailProb (fullGaussCoord s p) ((N : ℝ) ^ (-(1 : ℝ) / 3)) ≤ 1 / 2 ∧
      tailProb (fullGaussCoord s p) (stage2Cutoff N ε p) ≤ 1 / 2 := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hN1 : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr hN
  have hgt : 0 < gaussTailConst := gaussTailConst_pos
  have hc12 : c ^ 12 ≤ (c + 1) ^ 13 := by
    have h1 : c ^ 12 ≤ (c + 1) ^ 12 := pow_le_pow_left₀ hc.le (by linarith) 12
    have h2 : (c + 1) ^ 12 ≤ (c + 1) ^ 13 := by
      rw [pow_succ]; nlinarith [pow_nonneg (show 0 ≤ c + 1 by linarith) 12]
    exact h1.trans h2
  have hN3_pos : (0 : ℝ) < (N : ℝ) ^ (3 : ℝ) := Real.rpow_pos_of_pos hNpos 3
  have hN3 : (N : ℝ) ^ (2 : ℝ) ≤ (N : ℝ) ^ (3 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
  have hmul : gaussTailConst * (c + 1) ^ 13 * (N : ℝ) ^ (-3 : ℝ) ≤ 1 / 2 := by
    rw [Real.rpow_neg hNpos.le, ← div_eq_mul_inv, div_le_iff₀ hN3_pos]
    linarith
  have ⟨ht1, ht2⟩ := tailProb_fullGaussCoord_le hN hc hε hnn hle p
  refine ⟨?_, ?_⟩
  · have h43 : (N : ℝ) ^ (-4 : ℝ) ≤ (N : ℝ) ^ (-3 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
    exact ht1.trans ((mul_le_mul (mul_le_mul_of_nonneg_left hc12 hgt.le) h43
      (by positivity) (by positivity)).trans hmul)
  · have hpow : (if p.1 = p.2 then (N : ℝ) ^ (-3 : ℝ) else (N : ℝ) ^ (-6 : ℝ)) ≤
        (N : ℝ) ^ (-3 : ℝ) := by
      split_ifs
      · exact le_rfl
      · exact Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
    exact ht2.trans ((mul_le_mul (mul_le_mul_of_nonneg_left hc12 hgt.le) hpow
      (by split_ifs <;> positivity) (by positivity)).trans hmul)

/-- Moment and variance-matching bounds for `smallCond (fullGaussCoord s p) (stage2Cutoff N ε p)`
when `4 * gaussTailConst * (c + 1) ^ 13 ≤ N ^ 2`: second moment `≤ 2 c / N`, fourth moment
`≤ 6 c ^ 2 / N ^ 2`, and off-diagonal variance defect `≤ N^{-5/3 - min ε 1 / 4}`. -/
theorem moments_smallCond_fullGaussCoord {N : ℕ} (hN : 0 < N) {s : Fin N → Fin N → ℝ} {c ε : ℝ}
    (hc : 0 < c) (hε : 0 < ε) (hnn : ∀ i j, 0 ≤ s i j) (hle : ∀ i j, s i j ≤ c / (N : ℝ))
    (hNlarge : 4 * gaussTailConst * (c + 1) ^ 13 ≤ (N : ℝ) ^ (2 : ℝ))
    (p : Fin N × Fin N) :
    ∫ x : ℝ, x ^ 2 ∂(smallCond (fullGaussCoord s p) (stage2Cutoff N ε p)) ≤ 2 * c / (N : ℝ) ∧
      ∫ x : ℝ, x ^ 4 ∂(smallCond (fullGaussCoord s p) (stage2Cutoff N ε p)) ≤
        6 * c ^ 2 / (N : ℝ) ^ 2 ∧
      (p.1 ≠ p.2 →
        |∫ x : ℝ, x ^ 2 ∂(smallCond (fullGaussCoord s p) (stage2Cutoff N ε p)) - s p.1 p.2 / 2| ≤
          (N : ℝ) ^ (-(5 : ℝ) / 3 - min ε 1 / 4)) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hN1 : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr hN
  have hgt : 0 < gaussTailConst := gaussTailConst_pos
  have hc12 : c ^ 12 ≤ (c + 1) ^ 13 := by
    have h1 : c ^ 12 ≤ (c + 1) ^ 12 := pow_le_pow_left₀ hc.le (by linarith) 12
    have h2 : (c + 1) ^ 12 ≤ (c + 1) ^ 13 := by
      rw [pow_succ]; nlinarith [pow_nonneg (show 0 ≤ c + 1 by linarith) 12]
    exact h1.trans h2
  have hc13 : c ^ 12 * c ≤ (c + 1) ^ 13 := by
    rw [← pow_succ]; exact pow_le_pow_left₀ hc.le (by linarith) 13
  have hv_le : (profileCoordVar s p : ℝ) ≤ c / (N : ℝ) := coe_profileCoordVar_le hnn hle p
  have htp_raw := (tailProb_fullGaussCoord_le hN hc hε hnn hle p).2
  have htp_half : tailProb (fullGaussCoord s p) (stage2Cutoff N ε p) ≤ 1 / 2 :=
    (tailProb_fullGaussCoord_le_half hN hc hε hnn hle hNlarge p).2
  have hint2 : Integrable (fun x : ℝ ↦ x ^ 2) (fullGaussCoord s p) := by
    rw [fullGaussCoord_def]
    have hmem := memLp_id_gaussianReal' (μ := (0 : ℝ)) (v := profileCoordVar s p) 2 (by simp)
    simpa [Real.norm_eq_abs, sq_abs] using hmem.integrable_norm_pow (by norm_num)
  have hint4 : Integrable (fun x : ℝ ↦ x ^ 4) (fullGaussCoord s p) := by
    rw [fullGaussCoord_def]
    have hmem := memLp_id_gaussianReal' (μ := (0 : ℝ)) (v := profileCoordVar s p) 4 (by simp)
    simpa [Real.norm_eq_abs, show ∀ x : ℝ, |x| ^ 4 = x ^ 4 from fun x ↦ by
      rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, sq_abs, ← pow_mul]] using
      hmem.integrable_norm_pow (by norm_num)
  have hmom2 : ∫ x : ℝ, x ^ 2 ∂(fullGaussCoord s p) = (profileCoordVar s p : ℝ) := by
    rw [fullGaussCoord_def, integral_sq_gaussianReal]; ring
  have hmom4 : ∫ x : ℝ, x ^ 4 ∂(fullGaussCoord s p) = 3 * (profileCoordVar s p : ℝ) ^ 2 := by
    rw [fullGaussCoord_def]; simpa using integral_sub_pow_four_gaussianReal 0 (profileCoordVar s p)
  refine ⟨?_, ?_, fun hpne ↦ ?_⟩
  · have h := (integral_nonneg_smallCond_le htp_half (fun x ↦ sq_nonneg x) hint2).2
    rw [hmom2] at h
    exact h.trans (by linarith [mul_le_mul_of_nonneg_left hv_le (by norm_num : (0 : ℝ) ≤ 2),
      show 2 * (c / (N : ℝ)) = 2 * c / (N : ℝ) by ring])
  · have h := (integral_nonneg_smallCond_le htp_half (fun x ↦ by positivity) hint4).2
    rw [hmom4] at h
    have hsq : (profileCoordVar s p : ℝ) ^ 2 ≤ c ^ 2 / (N : ℝ) ^ 2 := by
      rw [← div_pow]; exact pow_le_pow_left₀ (NNReal.coe_nonneg _) hv_le 2
    calc ∫ x : ℝ, x ^ 4 ∂(smallCond (fullGaussCoord s p) (stage2Cutoff N ε p))
        ≤ 2 * (3 * (profileCoordVar s p : ℝ) ^ 2) := h
      _ ≤ 2 * (3 * (c ^ 2 / (N : ℝ) ^ 2)) := by linarith
      _ = 6 * c ^ 2 / (N : ℝ) ^ 2 := by ring
  · have hτ : 0 < stage2Cutoff N ε p := by
      rw [stage2Cutoff_def, ite_eq_right hpne]; exact Real.rpow_pos_of_pos hNpos _
    have hint24 : Integrable (fun x : ℝ ↦ |x| ^ (24 : ℝ)) (fullGaussCoord s p) := by
      rw [fullGaussCoord_def]
      have hmem := memLp_id_gaussianReal' (μ := (0 : ℝ)) (v := profileCoordVar s p) 24 (by simp)
      simpa [Real.rpow_natCast] using hmem.integrable_norm_pow (by norm_num)
    have hdiff := @abs_integral_sq_smallCond_sub_le (fullGaussCoord s p)
      (isProbabilityMeasure_fullGaussCoord s p) (stage2Cutoff N ε p) 24 hτ (by norm_num) htp_half
      hint2 hint24
    have hm2_eq : ∫ x : ℝ, x ^ 2 ∂(fullGaussCoord s p) = s p.1 p.2 / 2 := by
      rw [hmom2, coe_profileCoordVar hnn, ite_eq_right hpne]
    rw [hm2_eq] at hdiff
    have hmom24 : ∫ x : ℝ, |x| ^ (24 : ℝ) ∂(fullGaussCoord s p) ≤
        gaussTailConst * c ^ 12 * (N : ℝ) ^ (-12 : ℝ) := by
      have heq : ∫ x : ℝ, |x| ^ (24 : ℝ) ∂(fullGaussCoord s p) =
          ∫ x : ℝ, x ^ (2 * 12) ∂(fullGaussCoord s p) := by
        refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
        dsimp only
        rw [show (24 : ℝ) = ((2 * 12 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, pow_mul, sq_abs,
          ← pow_mul]
      rw [heq, fullGaussCoord_def]
      have h1 := integral_sub_pow_two_mul_gaussianReal 0 (profileCoordVar s p) 12
      simp only [sub_zero] at h1
      rw [h1]
      have hv12 : (profileCoordVar s p : ℝ) ^ 12 ≤ c ^ 12 * (N : ℝ) ^ (-12 : ℝ) := by
        calc (profileCoordVar s p : ℝ) ^ 12 ≤ (c / (N : ℝ)) ^ 12 :=
              pow_le_pow_left₀ (NNReal.coe_nonneg _) hv_le 12
          _ = c ^ 12 * ((N : ℝ) ^ (12 : ℕ))⁻¹ := by rw [div_pow, div_eq_mul_inv]
          _ = c ^ 12 * (N : ℝ) ^ (-12 : ℝ) := by
              rw [← Real.rpow_natCast (N : ℝ) 12, ← Real.rpow_neg hNpos.le]; norm_num
      exact (mul_le_mul_of_nonneg_right hv12 hgt.le).trans_eq (by unfold gaussTailConst; ring)
    have hδ_le : stage2Delta ε ≤ 1 / 64 := by
      rw [stage2Delta_def]; linarith [min_le_right ε 1]
    have hterm1 : (∫ x : ℝ, |x| ^ (24 : ℝ) ∂(fullGaussCoord s p)) /
        stage2Cutoff N ε p ^ ((24 : ℝ) - 2) ≤
        gaussTailConst * (c + 1) ^ 13 * (N : ℝ) ^ (-6 : ℝ) := by
      rw [stage2Cutoff_def, ite_eq_right hpne, ← Real.rpow_mul hNpos.le]
      calc _ ≤ (gaussTailConst * c ^ 12 * (N : ℝ) ^ (-12 : ℝ)) /
              (N : ℝ) ^ (-stage2OffExp ε * ((24 : ℝ) - 2)) :=
            div_le_div_of_nonneg_right hmom24 (Real.rpow_pos_of_pos hNpos _).le
        _ = gaussTailConst * c ^ 12 *
              (N : ℝ) ^ (-12 + stage2OffExp ε * 22) := by
            rw [div_eq_mul_inv, ← Real.rpow_neg hNpos.le, mul_assoc, ← Real.rpow_add hNpos]
            congr 2; ring
        _ ≤ gaussTailConst * (c + 1) ^ 13 * (N : ℝ) ^ (-6 : ℝ) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hc12 hgt.le)
              (Real.rpow_le_rpow_of_exponent_le hN1 (by rw [stage2OffExp_def]; linarith))
              (Real.rpow_nonneg hNpos.le _) (by positivity)
    have hterm2 : tailProb (fullGaussCoord s p) (stage2Cutoff N ε p) * (s p.1 p.2 / 2) ≤
        gaussTailConst * (c + 1) ^ 13 * (N : ℝ) ^ (-6 : ℝ) := by
      rw [ite_eq_right hpne] at htp_raw
      have hs_le : s p.1 p.2 / 2 ≤ c / (N : ℝ) := by linarith [hnn p.1 p.2, hle p.1 p.2]
      have hN6 : (N : ℝ) ^ (-6 : ℝ) * (N : ℝ) ^ (-1 : ℝ) ≤ (N : ℝ) ^ (-6 : ℝ) := by
        rw [← Real.rpow_add hNpos]
        exact Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
      calc tailProb (fullGaussCoord s p) (stage2Cutoff N ε p) * (s p.1 p.2 / 2)
          ≤ (gaussTailConst * c ^ 12 * (N : ℝ) ^ (-6 : ℝ)) * (c / (N : ℝ)) :=
            mul_le_mul htp_raw hs_le (by linarith [hnn p.1 p.2]) (by positivity)
        _ = (gaussTailConst * (c ^ 12 * c)) * ((N : ℝ) ^ (-6 : ℝ) * (N : ℝ) ^ (-1 : ℝ)) := by
            rw [Real.rpow_neg_one, div_eq_mul_inv]; ring
        _ ≤ (gaussTailConst * (c + 1) ^ 13) * (N : ℝ) ^ (-6 : ℝ) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hc13 hgt.le) hN6
              (by positivity) (by positivity)
    have hpow_fin : (N : ℝ) ^ (2 : ℝ) * (N : ℝ) ^ (-6 : ℝ) ≤
        (N : ℝ) ^ (-(5 : ℝ) / 3 - min ε 1 / 4) := by
      rw [← Real.rpow_add hNpos]
      exact Real.rpow_le_rpow_of_exponent_le hN1 (by linarith [min_le_right ε 1])
    calc |∫ x : ℝ, x ^ 2 ∂(smallCond (fullGaussCoord s p) (stage2Cutoff N ε p)) - s p.1 p.2 / 2|
        ≤ 2 * (gaussTailConst * (c + 1) ^ 13 * (N : ℝ) ^ (-6 : ℝ) +
            gaussTailConst * (c + 1) ^ 13 * (N : ℝ) ^ (-6 : ℝ)) :=
          hdiff.trans (mul_le_mul_of_nonneg_left (add_le_add hterm1 hterm2) (by norm_num))
      _ = (4 * gaussTailConst * (c + 1) ^ 13) * (N : ℝ) ^ (-6 : ℝ) := by ring
      _ ≤ (N : ℝ) ^ (2 : ℝ) * (N : ℝ) ^ (-6 : ℝ) :=
          mul_le_mul_of_nonneg_right hNlarge (Real.rpow_nonneg hNpos.le _)
      _ ≤ (N : ℝ) ^ (-(5 : ℝ) / 3 - min ε 1 / 4) := hpow_fin

/-! ### Section 4: Hybrid and Block-Shifted `EdgeEnsembleHyp` Constructors -/

/-- Every hybrid coordinate-swap ensemble `hybridCoord E.ν (truncGaussCoord s' ε E.T) S`
between `E.ν` and the truncated Gaussian profile `s'` (agreeing with `E.s` off-diagonal) satisfies
`EdgeEnsembleHyp` with uniform constants independent of `S`. -/
def edgeEnsembleHypHybrid {N : ℕ} {c₁ c₂ c₃ ε C_B C_M C_v C_4 c' : ℝ}
    (E : EdgeEnsembleHyp N c₁ c₂ c₃ ε C_B C_M C_v C_4)
    {s' : Fin N → Fin N → ℝ} (hc' : 0 < c')
    (hs'_nn : ∀ i j, 0 ≤ s' i j) (hs'_le : ∀ i j, s' i j ≤ c' / (N : ℝ))
    (hs'_off : ∀ i j, i ≠ j → s' i j = E.s i j)
    (hNlarge : 4 * gaussTailConst * (c' + 1) ^ 13 ≤ (N : ℝ) ^ (2 : ℝ))
    (S : Finset (Fin N × Fin N)) :
    EdgeEnsembleHyp N c₁ c₂ c₃ ε C_B C_M (max C_v (2 * c' + 1)) (max C_4 (6 * c' ^ 2 + 1)) where
  hN := E.hN
  hc₁ := E.hc₁
  hc₁₂ := E.hc₁₂
  hc₃ := E.hc₃
  hε := E.hε
  hC_B := E.hC_B
  hC_M := E.hC_M
  hC_v := lt_of_lt_of_le E.hC_v (le_max_left _ _)
  hC_4 := lt_of_lt_of_le E.hC_4 (le_max_left _ _)
  T := E.T
  hT := E.hT
  s := E.s
  hs_symm := E.hs_symm
  hs_nonneg := E.hs_nonneg
  hs_le := E.hs_le
  hs_ge := E.hs_ge
  hs_row := E.hs_row
  B := E.B
  hB_herm := E.hB_herm
  hB_supp := E.hB_supp
  hB_op := E.hB_op
  hB_frob := E.hB_frob
  hB_diag := E.hB_diag
  M₂ := E.M₂
  hM₂_herm := E.hM₂_herm
  hM₂_supp := E.hM₂_supp
  hM₂_diag := E.hM₂_diag
  hM₂_row := E.hM₂_row
  hM₂_op := E.hM₂_op
  ν := hybridCoord E.ν (truncGaussCoord s' ε E.T) S
  hν_prob := isProbabilityMeasure_hybridCoord E.hν_prob
    (isProbabilityMeasure_truncGaussCoord s' ε E.T) S
  hν_zero := fun p ↦ by
    rw [hybridCoord_def]
    split_ifs with hpS
    · rw [truncGaussCoord_def]
      split_ifs with hpB
      · simp
      · have hτ_nn : 0 ≤ stage2Cutoff N ε p := by
          rw [stage2Cutoff_def]; split_ifs <;> exact Real.rpow_nonneg (Nat.cast_nonneg N) _
        have htp := (tailProb_fullGaussCoord_le_half E.hN hc' E.hε hs'_nn hs'_le hNlarge p).2
        rw [fullGaussCoord_def] at htp ⊢
        exact integral_smallCond_gaussianReal_eq_zero _ hτ_nn (by linarith)
    · exact E.hν_zero p
  hν_block := fun p hpB ↦ by
    rw [hybridCoord_def]
    split_ifs with hpS
    · rw [truncGaussCoord_def, ite_eq_left hpB]; simp
    · exact E.hν_block p hpB
  hν_bdd := fun p hpB ↦ by
    rw [hybridCoord_def]
    split_ifs with hpS
    · rw [truncGaussCoord_def, ite_eq_right hpB]
      have hτ_nn : 0 ≤ stage2Cutoff N ε p := by
        rw [stage2Cutoff_def]; split_ifs <;> exact Real.rpow_nonneg (Nat.cast_nonneg N) _
      filter_upwards [ae_abs_le_smallCond hτ_nn] with x hx
      linarith
    · exact E.hν_bdd p hpB
  hν_var := fun p ↦ by
    have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr E.hN
    rw [hybridCoord_def]
    split_ifs with hpS
    · rw [truncGaussCoord_def]
      split_ifs with hpB
      · simp only [integral_dirac, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
        exact div_nonneg (le_trans E.hC_v.le (le_max_left _ _)) hNpos.le
      · have h1 := (moments_smallCond_fullGaussCoord E.hN hc' E.hε hs'_nn hs'_le hNlarge p).1
        exact h1.trans (div_le_div_of_nonneg_right
          ((by linarith : 2 * c' ≤ 2 * c' + 1).trans (le_max_right _ _)) hNpos.le)
    · exact (E.hν_var p).trans (div_le_div_of_nonneg_right (le_max_left _ _) hNpos.le)
  hν_fourth := fun p ↦ by
    have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr E.hN
    rw [hybridCoord_def]
    split_ifs with hpS
    · rw [truncGaussCoord_def]
      split_ifs with hpB
      · simp only [integral_dirac, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
        exact div_nonneg (le_trans E.hC_4.le (le_max_left _ _)) (sq_nonneg _)
      · have h1 := (moments_smallCond_fullGaussCoord E.hN hc' E.hε hs'_nn hs'_le hNlarge p).2.1
        exact h1.trans (div_le_div_of_nonneg_right
          ((by linarith : 6 * c' ^ 2 ≤ 6 * c' ^ 2 + 1).trans (le_max_right _ _)) (sq_nonneg _))
    · exact (E.hν_fourth p).trans (div_le_div_of_nonneg_right (le_max_left _ _) (sq_nonneg _))
  hν_match := fun p hpB hpne ↦ by
    have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr E.hN
    rw [hybridCoord_def]
    split_ifs with hpS
    · rw [truncGaussCoord_def, ite_eq_right hpB, ← hs'_off p.1 p.2 hpne]
      have h1 := (moments_smallCond_fullGaussCoord E.hN hc' E.hε hs'_nn hs'_le hNlarge p).2.2 hpne
      have h1le : (1 : ℝ) ≤ max C_v (2 * c' + 1) :=
        (by linarith : (1 : ℝ) ≤ 2 * c' + 1).trans (le_max_right _ _)
      exact h1.trans (by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right h1le
          (Real.rpow_nonneg hNpos.le (-(5 : ℝ) / 3 - min ε 1 / 4)))
    · exact (E.hν_match p hpB hpne).trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
        (Real.rpow_nonneg hNpos.le _))

/-- Field projections for `edgeEnsembleHypHybrid`. -/
@[simp]
theorem edgeEnsembleHypHybrid_T {N : ℕ} {c₁ c₂ c₃ ε C_B C_M C_v C_4 c' : ℝ}
    (E : EdgeEnsembleHyp N c₁ c₂ c₃ ε C_B C_M C_v C_4) {s' : Fin N → Fin N → ℝ} (hc' : 0 < c')
    (hs'_nn : ∀ i j, 0 ≤ s' i j) (hs'_le : ∀ i j, s' i j ≤ c' / (N : ℝ))
    (hs'_off : ∀ i j, i ≠ j → s' i j = E.s i j)
    (hNlarge : 4 * gaussTailConst * (c' + 1) ^ 13 ≤ (N : ℝ) ^ (2 : ℝ))
    (S : Finset (Fin N × Fin N)) :
    (edgeEnsembleHypHybrid E hc' hs'_nn hs'_le hs'_off hNlarge S).T = E.T := by rfl

/-- Variance-profile projection for `edgeEnsembleHypHybrid`. -/
@[simp]
theorem edgeEnsembleHypHybrid_s {N : ℕ} {c₁ c₂ c₃ ε C_B C_M C_v C_4 c' : ℝ}
    (E : EdgeEnsembleHyp N c₁ c₂ c₃ ε C_B C_M C_v C_4) {s' : Fin N → Fin N → ℝ} (hc' : 0 < c')
    (hs'_nn : ∀ i j, 0 ≤ s' i j) (hs'_le : ∀ i j, s' i j ≤ c' / (N : ℝ))
    (hs'_off : ∀ i j, i ≠ j → s' i j = E.s i j)
    (hNlarge : 4 * gaussTailConst * (c' + 1) ^ 13 ≤ (N : ℝ) ^ (2 : ℝ))
    (S : Finset (Fin N × Fin N)) :
    (edgeEnsembleHypHybrid E hc' hs'_nn hs'_le hs'_off hNlarge S).s = E.s := by rfl

/-- Block-matrix projection for `edgeEnsembleHypHybrid`. -/
@[simp]
theorem edgeEnsembleHypHybrid_B {N : ℕ} {c₁ c₂ c₃ ε C_B C_M C_v C_4 c' : ℝ}
    (E : EdgeEnsembleHyp N c₁ c₂ c₃ ε C_B C_M C_v C_4) {s' : Fin N → Fin N → ℝ} (hc' : 0 < c')
    (hs'_nn : ∀ i j, 0 ≤ s' i j) (hs'_le : ∀ i j, s' i j ≤ c' / (N : ℝ))
    (hs'_off : ∀ i j, i ≠ j → s' i j = E.s i j)
    (hNlarge : 4 * gaussTailConst * (c' + 1) ^ 13 ≤ (N : ℝ) ^ (2 : ℝ))
    (S : Finset (Fin N × Fin N)) :
    (edgeEnsembleHypHybrid E hc' hs'_nn hs'_le hs'_off hNlarge S).B = E.B := by rfl

/-- Conditional-mean projection for `edgeEnsembleHypHybrid`. -/
@[simp]
theorem edgeEnsembleHypHybrid_M₂ {N : ℕ} {c₁ c₂ c₃ ε C_B C_M C_v C_4 c' : ℝ}
    (E : EdgeEnsembleHyp N c₁ c₂ c₃ ε C_B C_M C_v C_4) {s' : Fin N → Fin N → ℝ} (hc' : 0 < c')
    (hs'_nn : ∀ i j, 0 ≤ s' i j) (hs'_le : ∀ i j, s' i j ≤ c' / (N : ℝ))
    (hs'_off : ∀ i j, i ≠ j → s' i j = E.s i j)
    (hNlarge : 4 * gaussTailConst * (c' + 1) ^ 13 ≤ (N : ℝ) ^ (2 : ℝ))
    (S : Finset (Fin N × Fin N)) :
    (edgeEnsembleHypHybrid E hc' hs'_nn hs'_le hs'_off hNlarge S).M₂ = E.M₂ := by rfl

/-- Coordinate-law projection for `edgeEnsembleHypHybrid`. -/
@[simp]
theorem edgeEnsembleHypHybrid_ν {N : ℕ} {c₁ c₂ c₃ ε C_B C_M C_v C_4 c' : ℝ}
    (E : EdgeEnsembleHyp N c₁ c₂ c₃ ε C_B C_M C_v C_4) {s' : Fin N → Fin N → ℝ} (hc' : 0 < c')
    (hs'_nn : ∀ i j, 0 ≤ s' i j) (hs'_le : ∀ i j, s' i j ≤ c' / (N : ℝ))
    (hs'_off : ∀ i j, i ≠ j → s' i j = E.s i j)
    (hNlarge : 4 * gaussTailConst * (c' + 1) ^ 13 ≤ (N : ℝ) ^ (2 : ℝ))
    (S : Finset (Fin N × Fin N)) :
    (edgeEnsembleHypHybrid E hc' hs'_nn hs'_le hs'_off hNlarge S).ν =
      hybridCoord E.ν (truncGaussCoord s' ε E.T) S := by rfl

/-- Random-matrix evaluation for `edgeEnsembleHypHybrid`. -/
theorem edgeEnsembleHypHybrid_mat {N : ℕ} {c₁ c₂ c₃ ε C_B C_M C_v C_4 c' : ℝ}
    (E : EdgeEnsembleHyp N c₁ c₂ c₃ ε C_B C_M C_v C_4) {s' : Fin N → Fin N → ℝ} (hc' : 0 < c')
    (hs'_nn : ∀ i j, 0 ≤ s' i j) (hs'_le : ∀ i j, s' i j ≤ c' / (N : ℝ))
    (hs'_off : ∀ i j, i ≠ j → s' i j = E.s i j)
    (hNlarge : 4 * gaussTailConst * (c' + 1) ^ 13 ≤ (N : ℝ) ^ (2 : ℝ))
    (S : Finset (Fin N × Fin N)) (g : Fin N × Fin N → ℝ) :
    (edgeEnsembleHypHybrid E hc' hs'_nn hs'_le hs'_off hNlarge S).mat g = E.mat g := by
  simp only [EdgeEnsembleHyp.mat_def, edgeEnsembleHypHybrid_B, edgeEnsembleHypHybrid_M₂]

/-- Adding any deterministic Hermitian matrix `B_add` supported inside `blockCoords E.T` with
entrywise bound `‖B_add i j‖ ≤ 2 * N^{-1/3}` to `E.B` preserves `EdgeEnsembleHyp` with enlarged
block constant `2 * C_B + 56`. -/
def edgeEnsembleHypBlockShift {N : ℕ} {c₁ c₂ c₃ ε C_B C_M C_v C_4 : ℝ}
    (E : EdgeEnsembleHyp N c₁ c₂ c₃ ε C_B C_M C_v C_4)
    {B_add : Matrix (Fin N) (Fin N) ℂ} (hBa_herm : B_add.IsHermitian)
    (hBa_supp : ∀ i j, (i, j) ∉ blockCoords E.T → B_add i j = 0)
    (hBa_entry : ∀ i j, ‖B_add i j‖ ≤ 2 * (N : ℝ) ^ (-(1 : ℝ) / 3)) :
    EdgeEnsembleHyp N c₁ c₂ c₃ ε (2 * C_B + 56) C_M C_v C_4 where
  hN := E.hN
  hc₁ := E.hc₁
  hc₁₂ := E.hc₁₂
  hc₃ := E.hc₃
  hε := E.hε
  hC_B := by linarith [E.hC_B]
  hC_M := E.hC_M
  hC_v := E.hC_v
  hC_4 := E.hC_4
  T := E.T
  hT := E.hT
  s := E.s
  hs_symm := E.hs_symm
  hs_nonneg := E.hs_nonneg
  hs_le := E.hs_le
  hs_ge := E.hs_ge
  hs_row := E.hs_row
  B := E.B + B_add
  hB_herm := E.hB_herm.add hBa_herm
  hB_supp := fun i j hij ↦ by simp [E.hB_supp i j hij, hBa_supp i j hij]
  hB_op := by
    have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr E.hN
    have hN1 : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr E.hN
    have hrow : ∀ i : Fin N, ∑ j : Fin N, ‖B_add i j‖ ≤ 6 * (N : ℝ) ^ (-(1 : ℝ) / 3) := fun i ↦ by
      have hsub : ∑ j : Fin N, ‖B_add i j‖ = ∑ j ∈ comp E.T i, ‖B_add i j‖ := by
        symm
        refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ ?_
        have hnot2 : ¬ twoStepAdj E.T i j := fun h ↦
          hj (by rw [comp_def]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ j, h⟩)
        have hnotB : (i, j) ∉ blockCoords E.T := fun h ↦ hnot2 (twoStepAdj_of_mem_blockCoords h)
        rw [hBa_supp i j hnotB, norm_zero]
      rw [hsub]
      have hcard : ((comp E.T i).card : ℝ) ≤ 3 := by
        exact_mod_cast card_comp_le_three_of_goodGraph E.hT i
      calc ∑ j ∈ comp E.T i, ‖B_add i j‖
          ≤ ∑ _j ∈ comp E.T i, (2 * (N : ℝ) ^ (-(1 : ℝ) / 3)) :=
            Finset.sum_le_sum fun j _ ↦ hBa_entry i j
        _ = ((comp E.T i).card : ℝ) * (2 * (N : ℝ) ^ (-(1 : ℝ) / 3)) := by simp
        _ ≤ 3 * (2 * (N : ℝ) ^ (-(1 : ℝ) / 3)) :=
            mul_le_mul_of_nonneg_right hcard (by positivity)
        _ = 6 * (N : ℝ) ^ (-(1 : ℝ) / 3) := by ring
    have hBa_op : ‖B_add‖ ≤ 6 * (N : ℝ) ^ (-(1 : ℝ) / 3) :=
      l2_opNorm_le_of_isHermitian_rowSum hBa_herm (by positivity) hrow
    have hexp : -(1 : ℝ) / 3 ≤ -stage1OffExp ε := by
      rw [stage1OffExp_def]
      have h0 : 0 ≤ min ε 1 := le_min E.hε.le zero_le_one
      have h1 : min ε 1 ≤ 1 := min_le_right ε 1
      have hdiv : min ε 1 / (4 * (4 + min ε 1)) ≤ 1 / 16 := by
        rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
      linarith
    have hrpow : (N : ℝ) ^ (-(1 : ℝ) / 3) ≤ (N : ℝ) ^ (-stage1OffExp ε) :=
      Real.rpow_le_rpow_of_exponent_le hN1 hexp
    calc ‖E.B + B_add‖ ≤ ‖E.B‖ + ‖B_add‖ := norm_add_le _ _
      _ ≤ C_B * (N : ℝ) ^ (-stage1OffExp ε) + 6 * (N : ℝ) ^ (-stage1OffExp ε) :=
          add_le_add E.hB_op (hBa_op.trans (mul_le_mul_of_nonneg_left hrpow (by norm_num)))
      _ ≤ (2 * C_B + 56) * (N : ℝ) ^ (-stage1OffExp ε) := by
          have := Real.rpow_nonneg hNpos.le (-stage1OffExp ε)
          nlinarith [E.hC_B]
  hB_frob := by
    have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr E.hN
    have hN1 : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr E.hN
    have hsq_split : ∑ i : Fin N, ∑ j : Fin N, ‖(E.B + B_add) i j‖ ^ 2 ≤
        2 * (∑ i : Fin N, ∑ j : Fin N, ‖E.B i j‖ ^ 2) +
          2 * (∑ i : Fin N, ∑ j : Fin N, ‖B_add i j‖ ^ 2) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      have htri : ‖(E.B + B_add) i j‖ ≤ ‖E.B i j‖ + ‖B_add i j‖ := norm_add_le _ _
      have hsq : (‖E.B i j‖ + ‖B_add i j‖) ^ 2 ≤ 2 * ‖E.B i j‖ ^ 2 + 2 * ‖B_add i j‖ ^ 2 := by
        nlinarith [sq_nonneg (‖E.B i j‖ - ‖B_add i j‖)]
      exact (pow_le_pow_left₀ (norm_nonneg _) htri 2).trans hsq
    have hBa_frob : (∑ i : Fin N, ∑ j : Fin N, ‖B_add i j‖ ^ 2) / (N : ℝ) ≤
        28 * (N : ℝ) ^ (-(2 : ℝ) / 3 - min ε 1 / 24) := by
      have hsum_eq : ∑ i : Fin N, ∑ j : Fin N, ‖B_add i j‖ ^ 2 =
          ∑ p ∈ blockCoords E.T, ‖B_add p.1 p.2‖ ^ 2 := by
        rw [← Fintype.sum_prod_type']
        symm
        refine Finset.sum_subset (Finset.subset_univ _) fun p _ hp ↦ ?_
        rw [hBa_supp p.1 p.2 hp, norm_zero, zero_pow two_ne_zero]
      rw [hsum_eq]
      have hcard : ((blockCoords E.T).card : ℝ) ≤
          7 * (N : ℝ) ^ ((2 : ℝ) / 3 - min ε 1 / 8) := by
        have hG' := (goodGraph_def N ε E.T).mp E.hT
        have hnat := card_blockCoords_le_of_goodGraph E.hT
        have hcast : ((blockCoords E.T).card : ℝ) ≤
            6 * ((E.T.filter fun p : Fin N × Fin N ↦ p.1 ≠ p.2).card : ℝ) +
              ((E.T.filter fun p : Fin N × Fin N ↦ p.1 = p.2).card : ℝ) := by
          exact_mod_cast hnat
        have hdiag : ((E.T.filter fun p : Fin N × Fin N ↦ p.1 = p.2).card : ℝ) ≤
            (N : ℝ) ^ ((2 : ℝ) / 3 - min ε 1 / 8) :=
          hG'.2.2.2.2.trans (Real.rpow_le_rpow_of_exponent_le hN1
            (by linarith [min_le_right ε 1]))
        linarith [hG'.2.2.2.1]
      have hterm (p : Fin N × Fin N) : ‖B_add p.1 p.2‖ ^ 2 ≤ 4 * (N : ℝ) ^ (-(2 : ℝ) / 3) := by
        calc ‖B_add p.1 p.2‖ ^ 2 ≤ (2 * (N : ℝ) ^ (-(1 : ℝ) / 3)) ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg _) (hBa_entry p.1 p.2) 2
          _ = 4 * ((N : ℝ) ^ (-(1 : ℝ) / 3)) ^ (2 : ℕ) := by ring
          _ = 4 * (N : ℝ) ^ (-(2 : ℝ) / 3) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul hNpos.le]; congr 2; push_cast; ring
      have hsum_le : ∑ p ∈ blockCoords E.T, ‖B_add p.1 p.2‖ ^ 2 ≤
          28 * (N : ℝ) ^ (-min ε 1 / 8) := by
        calc ∑ p ∈ blockCoords E.T, ‖B_add p.1 p.2‖ ^ 2
            ≤ ∑ _p ∈ blockCoords E.T, (4 * (N : ℝ) ^ (-(2 : ℝ) / 3)) :=
              Finset.sum_le_sum fun p _ ↦ hterm p
          _ = ((blockCoords E.T).card : ℝ) * (4 * (N : ℝ) ^ (-(2 : ℝ) / 3)) := by simp
          _ ≤ (7 * (N : ℝ) ^ ((2 : ℝ) / 3 - min ε 1 / 8)) * (4 * (N : ℝ) ^ (-(2 : ℝ) / 3)) :=
              mul_le_mul_of_nonneg_right hcard (by positivity)
          _ = 28 * ((N : ℝ) ^ ((2 : ℝ) / 3 - min ε 1 / 8) * (N : ℝ) ^ (-(2 : ℝ) / 3)) := by ring
          _ = 28 * (N : ℝ) ^ (-min ε 1 / 8) := by
              rw [← Real.rpow_add hNpos]; congr 2; ring
      calc (∑ p ∈ blockCoords E.T, ‖B_add p.1 p.2‖ ^ 2) / (N : ℝ)
          ≤ 28 * (N : ℝ) ^ (-min ε 1 / 8) / (N : ℝ) :=
            div_le_div_of_nonneg_right hsum_le hNpos.le
        _ = 28 * ((N : ℝ) ^ (-min ε 1 / 8) * (N : ℝ) ^ (-1 : ℝ)) := by
            rw [Real.rpow_neg_one, div_eq_mul_inv]; ring
        _ = 28 * (N : ℝ) ^ (-1 - min ε 1 / 8) := by rw [← Real.rpow_add hNpos]; congr 2; ring
        _ ≤ 28 * (N : ℝ) ^ (-(2 : ℝ) / 3 - min ε 1 / 24) :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hN1
              (by linarith [le_min E.hε.le zero_le_one])) (by norm_num)
    have hdiv : (∑ i : Fin N, ∑ j : Fin N, ‖(E.B + B_add) i j‖ ^ 2) / (N : ℝ) ≤
        2 * ((∑ i : Fin N, ∑ j : Fin N, ‖E.B i j‖ ^ 2) / (N : ℝ)) +
          2 * ((∑ i : Fin N, ∑ j : Fin N, ‖B_add i j‖ ^ 2) / (N : ℝ)) := by
      have := div_le_div_of_nonneg_right hsq_split hNpos.le
      linarith [show (2 * ∑ i : Fin N, ∑ j : Fin N, ‖E.B i j‖ ^ 2 +
          2 * ∑ i : Fin N, ∑ j : Fin N, ‖B_add i j‖ ^ 2) / (N : ℝ) =
        2 * ((∑ i : Fin N, ∑ j : Fin N, ‖E.B i j‖ ^ 2) / (N : ℝ)) +
          2 * ((∑ i : Fin N, ∑ j : Fin N, ‖B_add i j‖ ^ 2) / (N : ℝ)) by ring]
    linarith [E.hB_frob, hBa_frob]
  hB_diag := by
    have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr E.hN
    have hN1 : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr E.hN
    have htri : ∑ i : Fin N, ‖(E.B + B_add) i i‖ ≤
        (∑ i : Fin N, ‖E.B i i‖) + (∑ i : Fin N, ‖B_add i i‖) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun i _ ↦ norm_add_le _ _
    have hBa_diag : (∑ i : Fin N, ‖B_add i i‖) / (N : ℝ) ≤
        28 * (N : ℝ) ^ (-(2 : ℝ) / 3 - min ε 1 / 24) := by
      have hsum_eq : ∑ i : Fin N, ‖B_add i i‖ = ∑ i ∈ blockVerts E.T, ‖B_add i i‖ := by
        symm
        refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ ?_
        rw [hBa_supp i i (notMem_blockCoords_of_notMem_blockVerts hi), norm_zero]
      rw [hsum_eq]
      have hcard := card_blockVerts_le E.hN E.hε E.hT
      have hsum_le : ∑ i ∈ blockVerts E.T, ‖B_add i i‖ ≤
          28 * (N : ℝ) ^ ((1 : ℝ) / 3 - min ε 1 / 8) := by
        calc ∑ i ∈ blockVerts E.T, ‖B_add i i‖
            ≤ ∑ _i ∈ blockVerts E.T, (2 * (N : ℝ) ^ (-(1 : ℝ) / 3)) :=
              Finset.sum_le_sum fun i _ ↦ hBa_entry i i
          _ = ((blockVerts E.T).card : ℝ) * (2 * (N : ℝ) ^ (-(1 : ℝ) / 3)) := by simp
          _ ≤ (14 * (N : ℝ) ^ ((2 : ℝ) / 3 - min ε 1 / 8)) * (2 * (N : ℝ) ^ (-(1 : ℝ) / 3)) :=
              mul_le_mul_of_nonneg_right hcard (by positivity)
          _ = 28 * ((N : ℝ) ^ ((2 : ℝ) / 3 - min ε 1 / 8) * (N : ℝ) ^ (-(1 : ℝ) / 3)) := by ring
          _ = 28 * (N : ℝ) ^ ((1 : ℝ) / 3 - min ε 1 / 8) := by
              rw [← Real.rpow_add hNpos]; congr 2; ring
      calc (∑ i ∈ blockVerts E.T, ‖B_add i i‖) / (N : ℝ)
          ≤ 28 * (N : ℝ) ^ ((1 : ℝ) / 3 - min ε 1 / 8) / (N : ℝ) :=
            div_le_div_of_nonneg_right hsum_le hNpos.le
        _ = 28 * ((N : ℝ) ^ ((1 : ℝ) / 3 - min ε 1 / 8) * (N : ℝ) ^ (-1 : ℝ)) := by
            rw [Real.rpow_neg_one, div_eq_mul_inv]; ring
        _ = 28 * (N : ℝ) ^ (-(2 : ℝ) / 3 - min ε 1 / 8) := by
            rw [← Real.rpow_add hNpos]; congr 2; ring
        _ ≤ 28 * (N : ℝ) ^ (-(2 : ℝ) / 3 - min ε 1 / 24) :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hN1
              (by linarith [le_min E.hε.le zero_le_one])) (by norm_num)
    have hdiv : (∑ i : Fin N, ‖(E.B + B_add) i i‖) / (N : ℝ) ≤
        (∑ i : Fin N, ‖E.B i i‖) / (N : ℝ) + (∑ i : Fin N, ‖B_add i i‖) / (N : ℝ) := by
      rw [← add_div]; exact div_le_div_of_nonneg_right htri hNpos.le
    have hrpow_nn : 0 ≤ (N : ℝ) ^ (-(2 : ℝ) / 3 - min ε 1 / 24) := Real.rpow_nonneg hNpos.le _
    nlinarith [E.hB_diag, hBa_diag, E.hC_B]
  M₂ := E.M₂
  hM₂_herm := E.hM₂_herm
  hM₂_supp := E.hM₂_supp
  hM₂_diag := E.hM₂_diag
  hM₂_row := E.hM₂_row
  hM₂_op := E.hM₂_op
  ν := E.ν
  hν_prob := E.hν_prob
  hν_zero := E.hν_zero
  hν_block := E.hν_block
  hν_bdd := E.hν_bdd
  hν_var := E.hν_var
  hν_fourth := E.hν_fourth
  hν_match := E.hν_match

/-- Support-graph projection for `edgeEnsembleHypBlockShift`. -/
@[simp]
theorem edgeEnsembleHypBlockShift_T {N : ℕ} {c₁ c₂ c₃ ε C_B C_M C_v C_4 : ℝ}
    (E : EdgeEnsembleHyp N c₁ c₂ c₃ ε C_B C_M C_v C_4)
    {B_add : Matrix (Fin N) (Fin N) ℂ} (hBa_herm : B_add.IsHermitian)
    (hBa_supp : ∀ i j, (i, j) ∉ blockCoords E.T → B_add i j = 0)
    (hBa_entry : ∀ i j, ‖B_add i j‖ ≤ 2 * (N : ℝ) ^ (-(1 : ℝ) / 3)) :
    (edgeEnsembleHypBlockShift E hBa_herm hBa_supp hBa_entry).T = E.T := by rfl

/-- Block-matrix projection for `edgeEnsembleHypBlockShift`. -/
@[simp]
theorem edgeEnsembleHypBlockShift_B {N : ℕ} {c₁ c₂ c₃ ε C_B C_M C_v C_4 : ℝ}
    (E : EdgeEnsembleHyp N c₁ c₂ c₃ ε C_B C_M C_v C_4)
    {B_add : Matrix (Fin N) (Fin N) ℂ} (hBa_herm : B_add.IsHermitian)
    (hBa_supp : ∀ i j, (i, j) ∉ blockCoords E.T → B_add i j = 0)
    (hBa_entry : ∀ i j, ‖B_add i j‖ ≤ 2 * (N : ℝ) ^ (-(1 : ℝ) / 3)) :
    (edgeEnsembleHypBlockShift E hBa_herm hBa_supp hBa_entry).B = E.B + B_add := by rfl

/-- Conditional-mean projection for `edgeEnsembleHypBlockShift`. -/
@[simp]
theorem edgeEnsembleHypBlockShift_M₂ {N : ℕ} {c₁ c₂ c₃ ε C_B C_M C_v C_4 : ℝ}
    (E : EdgeEnsembleHyp N c₁ c₂ c₃ ε C_B C_M C_v C_4)
    {B_add : Matrix (Fin N) (Fin N) ℂ} (hBa_herm : B_add.IsHermitian)
    (hBa_supp : ∀ i j, (i, j) ∉ blockCoords E.T → B_add i j = 0)
    (hBa_entry : ∀ i j, ‖B_add i j‖ ≤ 2 * (N : ℝ) ^ (-(1 : ℝ) / 3)) :
    (edgeEnsembleHypBlockShift E hBa_herm hBa_supp hBa_entry).M₂ = E.M₂ := by rfl

/-- Coordinate-law projection for `edgeEnsembleHypBlockShift`. -/
@[simp]
theorem edgeEnsembleHypBlockShift_ν {N : ℕ} {c₁ c₂ c₃ ε C_B C_M C_v C_4 : ℝ}
    (E : EdgeEnsembleHyp N c₁ c₂ c₃ ε C_B C_M C_v C_4)
    {B_add : Matrix (Fin N) (Fin N) ℂ} (hBa_herm : B_add.IsHermitian)
    (hBa_supp : ∀ i j, (i, j) ∉ blockCoords E.T → B_add i j = 0)
    (hBa_entry : ∀ i j, ‖B_add i j‖ ≤ 2 * (N : ℝ) ^ (-(1 : ℝ) / 3)) :
    (edgeEnsembleHypBlockShift E hBa_herm hBa_supp hBa_entry).ν = E.ν := by rfl

/-- Random-matrix evaluation for `edgeEnsembleHypBlockShift`. -/
theorem edgeEnsembleHypBlockShift_mat {N : ℕ} {c₁ c₂ c₃ ε C_B C_M C_v C_4 : ℝ}
    (E : EdgeEnsembleHyp N c₁ c₂ c₃ ε C_B C_M C_v C_4)
    {B_add : Matrix (Fin N) (Fin N) ℂ} (hBa_herm : B_add.IsHermitian)
    (hBa_supp : ∀ i j, (i, j) ∉ blockCoords E.T → B_add i j = 0)
    (hBa_entry : ∀ i j, ‖B_add i j‖ ≤ 2 * (N : ℝ) ^ (-(1 : ℝ) / 3))
    (g : Fin N × Fin N → ℝ) :
    (edgeEnsembleHypBlockShift E hBa_herm hBa_supp hBa_entry).mat g =
      hermOfCoord g + (E.B + B_add + E.M₂) := by
  simp only [EdgeEnsembleHyp.mat_def, edgeEnsembleHypBlockShift_B, edgeEnsembleHypBlockShift_M₂]

/-! ### Section 5: Total-Variation Untruncation Bounds for Product Measures -/

/-- One-dimensional total-variation truncation bound for any probability measure `μ` and bounded
measurable function `|f| ≤ 1`: `|∫ f ∂μ - ∫ f ∂(smallCond μ τ)| ≤ 2 * tailProb μ τ`. -/
theorem abs_integral_smallCond_sub_le_two_mul_tailProb (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (τ : ℝ) {f : ℝ → ℝ} (hf_meas : Measurable f) (hf_bdd : ∀ x, |f x| ≤ 1) :
    |∫ x, f x ∂μ - ∫ x, f x ∂(smallCond μ τ)| ≤ 2 * tailProb μ τ := by
  have hp_mem := tailProb_mem_Icc μ τ
  have hprob_s : IsProbabilityMeasure (smallCond μ τ) := isProbabilityMeasure_smallCond μ τ
  have hprob_l : IsProbabilityMeasure (largeCond μ τ) := isProbabilityMeasure_largeCond μ τ
  have hfin_s : IsFiniteMeasure (smallCond μ τ) :=
    ⟨by rw [hprob_s.measure_univ]; exact ENNReal.one_lt_top⟩
  have hfin_l : IsFiniteMeasure (largeCond μ τ) :=
    ⟨by rw [hprob_l.measure_univ]; exact ENNReal.one_lt_top⟩
  have hint_s : Integrable f (smallCond μ τ) :=
    @Integrable.of_bound _ _ _ _ _ hfin_s _ hf_meas.aestronglyMeasurable 1
      (ae_of_all _ fun x ↦ by simpa [Real.norm_eq_abs] using hf_bdd x)
  have hint_l : Integrable f (largeCond μ τ) :=
    @Integrable.of_bound _ _ _ _ _ hfin_l _ hf_meas.aestronglyMeasurable 1
      (ae_of_all _ fun x ↦ by simpa [Real.norm_eq_abs] using hf_bdd x)
  have hconv : ∫ x, f x ∂μ =
      (1 - tailProb μ τ) * (∫ x, f x ∂(smallCond μ τ)) +
        tailProb μ τ * (∫ x, f x ∂(largeCond μ τ)) := by
    conv_lhs => rw [measure_eq_convex_smallCond_largeCond μ τ]
    rw [integral_add_measure (hint_s.smul_measure ENNReal.ofReal_ne_top)
      (hint_l.smul_measure ENNReal.ofReal_ne_top),
      integral_smul_measure, integral_smul_measure,
      ENNReal.toReal_ofReal (sub_nonneg.mpr hp_mem.2), ENNReal.toReal_ofReal hp_mem.1,
      smul_eq_mul, smul_eq_mul]
  have hdiff : ∫ x, f x ∂μ - ∫ x, f x ∂(smallCond μ τ) =
      tailProb μ τ * (∫ x, f x ∂(largeCond μ τ) - ∫ x, f x ∂(smallCond μ τ)) := by
    rw [hconv]; ring
  have h1 : |∫ x, f x ∂(largeCond μ τ)| ≤ 1 := by
    calc |∫ x, f x ∂(largeCond μ τ)| ≤ ∫ x, |f x| ∂(largeCond μ τ) := abs_integral_le_integral_abs
      _ ≤ ∫ _x, (1 : ℝ) ∂(largeCond μ τ) :=
          integral_mono hint_l.abs (@integrable_const _ _ _ _ _ hfin_l 1) hf_bdd
      _ = 1 := by rw [integral_const, measureReal_def, hprob_l.measure_univ]; simp
  have h2 : |∫ x, f x ∂(smallCond μ τ)| ≤ 1 := by
    calc |∫ x, f x ∂(smallCond μ τ)| ≤ ∫ x, |f x| ∂(smallCond μ τ) := abs_integral_le_integral_abs
      _ ≤ ∫ _x, (1 : ℝ) ∂(smallCond μ τ) :=
          integral_mono hint_s.abs (@integrable_const _ _ _ _ _ hfin_s 1) hf_bdd
      _ = 1 := by rw [integral_const, measureReal_def, hprob_s.measure_univ]; simp
  rw [hdiff, abs_mul, abs_of_nonneg hp_mem.1]
  have hsub : |∫ x, f x ∂(largeCond μ τ) - ∫ x, f x ∂(smallCond μ τ)| ≤ 2 :=
    (abs_sub _ _).trans (by linarith)
  linarith [mul_le_mul_of_nonneg_left hsub hp_mem.1]

/-- Finite-product total-variation untruncation bound: replacing every coordinate `μ i` by
`smallCond (μ i) (τ i)` shifts the expectation of any measurable `f` with `|f| ≤ 1` by at most
`2 * ∑ i, tailProb (μ i) (τ i)`. -/
theorem abs_integral_pi_smallCond_sub_le {ι : Type*} [Fintype ι]
    (μ : ι → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)] (τ : ι → ℝ)
    {f : (ι → ℝ) → ℝ} (hf_meas : Measurable f) (hf_bdd : ∀ g, |f g| ≤ 1) :
    |∫ g, f g ∂(Measure.pi μ) -
        ∫ g, f g ∂(Measure.pi fun i ↦ smallCond (μ i) (τ i))| ≤
      2 * ∑ i : ι, tailProb (μ i) (τ i) := by
  classical
  let ν : Finset ι → ι → Measure ℝ := fun S i ↦ if i ∈ S then smallCond (μ i) (τ i) else μ i
  have hprob_ν (S : Finset ι) (i : ι) : IsProbabilityMeasure (ν S i) := by
    dsimp only [ν]; split_ifs
    · exact isProbabilityMeasure_smallCond (μ i) (τ i)
    · infer_instance
  have hstep : ∀ S : Finset ι,
      |∫ g, f g ∂(Measure.pi μ) - ∫ g, f g ∂(Measure.pi (ν S))| ≤
        2 * ∑ i ∈ S, tailProb (μ i) (τ i) := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      have heq : ν ∅ = μ := by funext i; simp [ν]
      rw [heq, sub_self, abs_zero, Finset.sum_empty, mul_zero]
    | insert a S ha ih =>
      have hupd1 : ν (insert a S) = Function.update (ν S) a (smallCond (μ a) (τ a)) := by
        funext i
        by_cases hi : i = a
        · subst hi; simp [ν]
        · simp [ν, hi]
      have hupd0 : ν S = Function.update (ν S) a (μ a) := by
        funext i
        by_cases hi : i = a
        · subst hi; simp [ν, ha]
        · simp [ν, hi]
      have hprob_piS : IsProbabilityMeasure (Measure.pi (ν S)) :=
        @Measure.pi.instIsProbabilityMeasure _ _ _ _ (ν S) (hprob_ν S)
      have hfin_piS : IsFiniteMeasure (Measure.pi (ν S)) :=
        ⟨by rw [hprob_piS.measure_univ]; exact ENNReal.one_lt_top⟩
      have hprob_piI : IsProbabilityMeasure (Measure.pi (ν (insert a S))) :=
        @Measure.pi.instIsProbabilityMeasure _ _ _ _ (ν (insert a S)) (hprob_ν (insert a S))
      have hfin_piI : IsFiniteMeasure (Measure.pi (ν (insert a S))) :=
        ⟨by rw [hprob_piI.measure_univ]; exact ENNReal.one_lt_top⟩
      have hint_S : Integrable f (Measure.pi (ν S)) :=
        @Integrable.of_bound _ _ _ _ _ hfin_piS _ hf_meas.aestronglyMeasurable 1
          (ae_of_all _ fun g ↦ by simpa [Real.norm_eq_abs] using hf_bdd g)
      have hint_I : Integrable f (Measure.pi (ν (insert a S))) :=
        @Integrable.of_bound _ _ _ _ _ hfin_piI _ hf_meas.aestronglyMeasurable 1
          (ae_of_all _ fun g ↦ by simpa [Real.norm_eq_abs] using hf_bdd g)
      have hI_eq : ∫ g, f g ∂(Measure.pi (ν (insert a S))) =
          ∫ g, (∫ x, f (Function.update g a x) ∂(smallCond (μ a) (τ a))) ∂(Measure.pi (ν S)) := by
        rw [hupd1]
        exact @integral_pi_update_eq _ _ _ _ _ _ _ _ (ν S) (hprob_ν S) a (smallCond (μ a) (τ a))
          (isProbabilityMeasure_smallCond (μ a) (τ a)) f (hupd1 ▸ hint_I)
      have hS_eq : ∫ g, f g ∂(Measure.pi (ν S)) =
          ∫ g, (∫ x, f (Function.update g a x) ∂(μ a)) ∂(Measure.pi (ν S)) := by
        conv_lhs => rw [hupd0]
        exact @integral_pi_update_eq _ _ _ _ _ _ _ _ (ν S) (hprob_ν S) a (μ a)
          inferInstance f (hupd0 ▸ hint_S)
      have hmeas_upd : Measurable (fun w : (ι → ℝ) × ℝ ↦ Function.update w.1 a w.2) :=
        measurable_pi_iff.mpr fun i ↦ by
          by_cases hi : i = a
          · subst hi; simp only [Function.update_self]; exact measurable_snd
          · simp only [Function.update_of_ne hi]; exact (measurable_pi_apply i).comp measurable_fst
      have hint_F1 : Integrable (fun g ↦ ∫ x, f (Function.update g a x) ∂(μ a))
          (Measure.pi (ν S)) := by
        have hcomp : Integrable (fun w : (ι → ℝ) × ℝ ↦ f (Function.update w.1 a w.2))
            ((Measure.pi (ν S)).prod (μ a)) := by
          have hfin_p : IsFiniteMeasure ((Measure.pi (ν S)).prod (μ a)) :=
            @Measure.prod.instIsFiniteMeasure _ _ _ _ (Measure.pi (ν S)) (μ a)
              hfin_piS inferInstance
          exact @Integrable.of_bound _ _ _ _ _ hfin_p _
            (hf_meas.comp hmeas_upd).aestronglyMeasurable 1
            (ae_of_all _ fun w ↦ by simpa [Real.norm_eq_abs] using hf_bdd _)
        exact hcomp.integral_prod_left
      have hint_F2 : Integrable (fun g ↦ ∫ x, f (Function.update g a x) ∂(smallCond (μ a) (τ a)))
          (Measure.pi (ν S)) := by
        have hprob_sc : IsProbabilityMeasure (smallCond (μ a) (τ a)) :=
          isProbabilityMeasure_smallCond (μ a) (τ a)
        have hfin_sc : IsFiniteMeasure (smallCond (μ a) (τ a)) :=
          ⟨by rw [hprob_sc.measure_univ]; exact ENNReal.one_lt_top⟩
        have hcomp : Integrable (fun w : (ι → ℝ) × ℝ ↦ f (Function.update w.1 a w.2))
            ((Measure.pi (ν S)).prod (smallCond (μ a) (τ a))) := by
          have hfin_p : IsFiniteMeasure ((Measure.pi (ν S)).prod (smallCond (μ a) (τ a))) :=
            @Measure.prod.instIsFiniteMeasure _ _ _ _ (Measure.pi (ν S)) (smallCond (μ a) (τ a))
              hfin_piS hfin_sc
          exact @Integrable.of_bound _ _ _ _ _ hfin_p _
            (hf_meas.comp hmeas_upd).aestronglyMeasurable 1
            (ae_of_all _ fun w ↦ by simpa [Real.norm_eq_abs] using hf_bdd _)
        exact hcomp.integral_prod_left
      have h1step : |∫ g, f g ∂(Measure.pi (ν S)) - ∫ g, f g ∂(Measure.pi (ν (insert a S)))| ≤
          2 * tailProb (μ a) (τ a) := by
        rw [hS_eq, hI_eq, ← integral_sub hint_F1 hint_F2]
        calc |∫ g, ((∫ x, f (Function.update g a x) ∂(μ a)) -
                ∫ x, f (Function.update g a x) ∂(smallCond (μ a) (τ a))) ∂(Measure.pi (ν S))|
            ≤ ∫ g, |(∫ x, f (Function.update g a x) ∂(μ a)) -
                ∫ x, f (Function.update g a x) ∂(smallCond (μ a) (τ a))| ∂(Measure.pi (ν S)) :=
              abs_integral_le_integral_abs
          _ ≤ ∫ _g, (2 * tailProb (μ a) (τ a)) ∂(Measure.pi (ν S)) := by
              refine integral_mono (hint_F1.sub hint_F2).abs
                (@integrable_const _ _ _ _ _ hfin_piS _) fun g ↦ ?_
              have hmg : Measurable (fun x : ℝ ↦ f (Function.update g a x)) :=
                hf_meas.comp (measurable_pi_iff.mpr fun i ↦ by
                  by_cases hi : i = a
                  · subst hi; simp only [Function.update_self]; exact measurable_id
                  · simp only [Function.update_of_ne hi]; exact measurable_const)
              exact abs_integral_smallCond_sub_le_two_mul_tailProb (μ a) (τ a) hmg
                (fun x ↦ hf_bdd _)
          _ = 2 * tailProb (μ a) (τ a) := by
              rw [integral_const, measureReal_def, hprob_piS.measure_univ]; simp
      rw [Finset.sum_insert ha, mul_add]
      have htri := abs_sub_le (∫ g, f g ∂(Measure.pi μ)) (∫ g, f g ∂(Measure.pi (ν S)))
        (∫ g, f g ∂(Measure.pi (ν (insert a S))))
      linarith
  have huniv : ν Finset.univ = fun i ↦ smallCond (μ i) (τ i) := by funext i; simp [ν]
  simpa [huniv] using hstep Finset.univ

/-- Untruncation error between `Measure.pi (fullGaussCoord s')` and
`Measure.pi (truncBlockGaussCoord s' ε T)` for any bounded measurable `|f| ≤ 1`:
`≤ 6 * gaussTailConst * c' ^ 12 * N^{-2}`. -/
theorem abs_integral_fullGaussCoord_sub_truncBlockGaussCoord_le {N : ℕ} (hN : 0 < N)
    {s' : Fin N → Fin N → ℝ} {c' ε : ℝ} (hc' : 0 < c') (hε : 0 < ε)
    (hnn : ∀ i j, 0 ≤ s' i j) (hle : ∀ i j, s' i j ≤ c' / (N : ℝ))
    (T : Finset (Fin N × Fin N)) {f : (Fin N × Fin N → ℝ) → ℝ}
    (hf_meas : Measurable f) (hf_bdd : ∀ g, |f g| ≤ 1) :
    |∫ g, f g ∂(Measure.pi (fullGaussCoord s')) -
        ∫ g, f g ∂(Measure.pi (truncBlockGaussCoord s' ε T))| ≤
      6 * gaussTailConst * c' ^ 12 * (N : ℝ) ^ (-2 : ℝ) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hN1 : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr hN
  have hgt : 0 < gaussTailConst := gaussTailConst_pos
  have hbase := @abs_integral_pi_smallCond_sub_le (Fin N × Fin N) _ (fullGaussCoord s')
    (isProbabilityMeasure_fullGaussCoord s') (blockGaussCutoff N ε T) f hf_meas hf_bdd
  have hsum : ∑ p : Fin N × Fin N, tailProb (fullGaussCoord s' p) (blockGaussCutoff N ε T p) ≤
      3 * gaussTailConst * c' ^ 12 * (N : ℝ) ^ (-2 : ℝ) := by
    have hpt (p : Fin N × Fin N) :
        tailProb (fullGaussCoord s' p) (blockGaussCutoff N ε T p) ≤
          gaussTailConst * c' ^ 12 *
            ((N : ℝ) ^ (-4 : ℝ) + if p.1 = p.2 then (N : ℝ) ^ (-3 : ℝ) else 0) := by
      have ⟨h1, h2⟩ := tailProb_fullGaussCoord_le hN hc' hε hnn hle p
      rw [blockGaussCutoff_def]
      by_cases hpB : p ∈ blockCoords T <;> by_cases hdiag : p.1 = p.2
      · rw [ite_eq_left hpB, ite_eq_left hdiag]
        have hnn3 : 0 ≤ (N : ℝ) ^ (-3 : ℝ) := Real.rpow_nonneg hNpos.le _
        exact h1.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
      · rw [ite_eq_left hpB, ite_eq_right hdiag, add_zero]
        exact h1
      · rw [ite_eq_right hpB, ite_eq_left hdiag]
        rw [ite_eq_left hdiag] at h2
        have hnn4 : 0 ≤ (N : ℝ) ^ (-4 : ℝ) := Real.rpow_nonneg hNpos.le _
        exact h2.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
      · rw [ite_eq_right hpB, ite_eq_right hdiag, add_zero]
        rw [ite_eq_right hdiag] at h2
        have h64 : (N : ℝ) ^ (-6 : ℝ) ≤ (N : ℝ) ^ (-4 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
        exact h2.trans (mul_le_mul_of_nonneg_left h64 (by positivity))
    calc ∑ p : Fin N × Fin N, tailProb (fullGaussCoord s' p) (blockGaussCutoff N ε T p)
        ≤ ∑ p : Fin N × Fin N, gaussTailConst * c' ^ 12 *
            ((N : ℝ) ^ (-4 : ℝ) + if p.1 = p.2 then (N : ℝ) ^ (-3 : ℝ) else 0) :=
          Finset.sum_le_sum fun p _ ↦ hpt p
      _ = gaussTailConst * c' ^ 12 *
            ((∑ _p : Fin N × Fin N, (N : ℝ) ^ (-4 : ℝ)) +
              ∑ p : Fin N × Fin N, if p.1 = p.2 then (N : ℝ) ^ (-3 : ℝ) else 0) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib]
      _ = gaussTailConst * c' ^ 12 *
            (((N : ℝ) ^ (2 : ℝ) * (N : ℝ) ^ (-4 : ℝ)) +
              ((N : ℝ) ^ (1 : ℝ) * (N : ℝ) ^ (-3 : ℝ))) := by
          have hs1 : ∑ _p : Fin N × Fin N, (N : ℝ) ^ (-4 : ℝ) =
              (N : ℝ) ^ (2 : ℝ) * (N : ℝ) ^ (-4 : ℝ) := by
            simp [Fintype.card_prod, Fintype.card_fin, sq]
          have hs2 : ∑ p : Fin N × Fin N, (if p.1 = p.2 then (N : ℝ) ^ (-3 : ℝ) else 0) =
              (N : ℝ) ^ (1 : ℝ) * (N : ℝ) ^ (-3 : ℝ) := by
            rw [Fintype.sum_prod_type]
            simp [Finset.sum_ite_eq, Real.rpow_one]
          rw [hs1, hs2]
      _ = gaussTailConst * c' ^ 12 * (2 * (N : ℝ) ^ (-2 : ℝ)) := by
          rw [← Real.rpow_add hNpos, ← Real.rpow_add hNpos]
          congr 1
          rw [show (2 : ℝ) + -4 = -2 by norm_num, show (1 : ℝ) + -3 = -2 by norm_num]
          ring
      _ ≤ 3 * gaussTailConst * c' ^ 12 * (N : ℝ) ^ (-2 : ℝ) := by
          have : 0 ≤ gaussTailConst * c' ^ 12 * (N : ℝ) ^ (-2 : ℝ) := by positivity
          linarith
  exact hbase.trans (by linarith)

end

end ProbabilityTheory

