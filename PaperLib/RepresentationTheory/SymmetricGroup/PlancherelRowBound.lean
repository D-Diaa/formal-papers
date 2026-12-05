module

public import PaperLib.RepresentationTheory.Symmetric.Plancherel
public import PaperLib.RepresentationTheory.SymmetricGroup.Kronecker
public import Mathlib.Probability.Distributions.Geometric

import PaperLib.Combinatorics.Enumerative.WeightedPartitionAnalytic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.NumberTheory.ZetaValues
import TauCeti.Combinatorics.Young.LongestSubsequence
import TauCeti.RepresentationTheory.Symmetric.Specht.SumOfSquares

/-!
# Plancherel Row-Length Upper Tail, Geometric Burke LPP, and Restricted-Row Kronecker Lower Bound

This module proves the Vershik–Kerov–Logan–Shepp / Hammersley upper tail bound for the number of
rows (and first row length) of a Plancherel-random Young diagram, the elementary Hardy–Ramanujan
upper bound $p(n) \le \exp(3\sqrt{n})$, and the restricted-row Stanley lower bound on Kronecker
coefficients.

1. **Discrete geometric Burke stationarity**: the involution
   $(i, j, w) \mapsto (w + (i - j)_+, w + (j - i)_+, \min(i, j))$ preserves
   $\mathrm{Geom}(1 - a) \otimes \mathrm{Geom}(1 - b) \otimes \mathrm{Geom}(1 - a b)$, yielding a
   Chebyshev upper tail bound for geometric LPP on an $M \times M$ grid.
2. **Permutation LIS coupling**: coupling a uniform $\sigma \in \mathfrak{S}_n$ into an $M \times M$
   i.i.d. $\mathrm{Geom}(1 - q)$ grid ($M = n^3$, $q = (1 + \eta) n / M^2$) with Schensted's theorem
   and RSK pushforward gives $\mu_{\mathrm{Pl}}(\mathrm{colLen}_0 > (2 + \varepsilon)\sqrt{n})
   \to 0$.
3. **Hardy–Ramanujan & Stanley lower bound**: Euler's product at $q = \exp(-1/\sqrt{n})$ gives
   $p(n) \le \exp(3\sqrt{n})$, and character orthogonality yields the restricted-row Stanley lower
   bound on $g_{\lambda, \mu, \nu}$.

## Main declarations

- `YoungDiagram.geomFailureMeasure`, `YoungDiagram.geomLPP`, `YoungDiagram.geomGridLPP`,
  `YoungDiagram.geomLPP_upper_tail_bound`.
- `YoungDiagram.tendsto_plancherelWeight_colLen_gt_zero`,
  `YoungDiagram.tendsto_plancherelWeight_rowLen_gt_zero`,
  `YoungDiagram.eventually_sum_plancherelWeight_colLen_le`.
- `Nat.Partition.card_le_exp_three_mul_sqrt`.
- `SymmetricGroup.sum_spechtKroneckerCoeff_mul_standardCount_eq_factorial_sq`,
  `SymmetricGroup.sum_spechtKroneckerCoeff_restricted_ge`,
  `SymmetricGroup.exists_spechtKroneckerCoeff_restricted_ge`.
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped BigOperators Nat Topology ENNReal NNReal Function

namespace YoungDiagram

/-! ### Part 1: Discrete Geometric Distribution and Burke Stationarity -/

section GeometricMeasure

private lemma mul_lt_one_of_nonneg_of_lt_one {a b : ℝ}
    (ha0 : 0 ≤ a) (ha1 : a < 1) (hb1 : b < 1) : a * b < 1 :=
  (mul_le_mul_of_nonneg_left hb1.le ha0).trans_lt (by simpa using ha1)

/-- Failure-parameter geometric probability measure on `ℕ` assigning mass `(1 - r) * r ^ k` to
`{k}` for `r ∈ [0, 1)`, via `ProbabilityTheory.geometricMeasure` at success probability `1 - r`. -/
noncomputable def geomFailureMeasure (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1) : Measure ℕ :=
  geometricMeasure ⟨1 - r, by constructor <;> linarith⟩

/-- Definitional unfolding of `YoungDiagram.geomFailureMeasure`. -/
theorem geomFailureMeasure_def (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1) :
    geomFailureMeasure r hr0 hr1 = geometricMeasure ⟨1 - r, by constructor <;> linarith⟩ := (rfl)

private lemma geomFailureMeasure_param_ne_zero {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    (⟨1 - r, by constructor <;> linarith⟩ : unitInterval) ≠ 0 := fun h ↦ by
  have : (1 - r : ℝ) = 0 := congrArg Subtype.val h; linarith

/-- `YoungDiagram.geomFailureMeasure` is a probability measure on `ℕ`. -/
instance instIsProbabilityMeasureGeomFailureMeasure {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    IsProbabilityMeasure (geomFailureMeasure r hr0 hr1) :=
  inferInstanceAs (IsProbabilityMeasure (geometricMeasure ⟨1 - r, by constructor <;> linarith⟩))

/-- The mass of `{k}` under `geomFailureMeasure r` is `ENNReal.ofReal (r ^ k * (1 - r))`. -/
@[simp, grind =]
theorem geomFailureMeasure_singleton {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (k : ℕ) :
    geomFailureMeasure r hr0 hr1 {k} = ENNReal.ofReal (r ^ k * (1 - r)) := by
  rw [geomFailureMeasure_def, geometricMeasure_singleton (geomFailureMeasure_param_ne_zero hr0 hr1)]
  congr 1; ring

private lemma memLp_natCast_geomFailureMeasure {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    MemLp (fun k : ℕ ↦ (k : ℝ)) 2 (geomFailureMeasure r hr0 hr1) := by
  rw [memLp_two_iff_integrable_sq Measurable.of_discrete.aestronglyMeasurable,
    geomFailureMeasure_def,
    integrable_geometricMeasure_iff (geomFailureMeasure_param_ne_zero hr0 hr1)]
  have hnorm : ‖r‖ < 1 := by rwa [Real.norm_of_nonneg hr0]
  refine ((hasSum_sq_mul_geometric_of_norm_lt_one hnorm).summable.mul_left (1 - r)).congr fun k ↦ ?_
  change (1 - r) * ((k : ℝ) ^ 2 * r ^ k) = (1 - (1 - r)) ^ k * (1 - r) * ‖(k : ℝ) ^ 2‖
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (k : ℝ))]; ring

private lemma integral_natCast_geomFailureMeasure {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    ∫ k : ℕ, (k : ℝ) ∂geomFailureMeasure r hr0 hr1 = r / (1 - r) := by
  rw [geomFailureMeasure_def,
    integral_geometricMeasure (E := ℝ) (geomFailureMeasure_param_ne_zero hr0 hr1)]
  change ∑' k : ℕ, ((1 - (1 - r)) ^ k * (1 - r)) • (k : ℝ) = r / (1 - r)
  simp_rw [smul_eq_mul]
  rw [show ∑' k : ℕ, ((1 - (1 - r)) ^ k * (1 - r)) * (k : ℝ) =
      (1 - r) * ∑' k : ℕ, (k : ℝ) * r ^ k by rw [← tsum_mul_left]; exact tsum_congr fun _ ↦ by ring,
    tsum_coe_mul_geometric_of_norm_lt_one (by rwa [Real.norm_of_nonneg hr0])]
  have : 1 - r ≠ 0 := by linarith
  field_simp

private lemma variance_natCast_geomFailureMeasure {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    variance (fun k : ℕ ↦ (k : ℝ)) (geomFailureMeasure r hr0 hr1) = r / (1 - r) ^ 2 := by
  rw [variance_eq_sub (memLp_natCast_geomFailureMeasure hr0 hr1)]
  have h1r : 1 - r ≠ 0 := by linarith
  have hsq : ∫ k : ℕ, ((k : ℝ) ^ 2) ∂geomFailureMeasure r hr0 hr1 = r * (1 + r) / (1 - r) ^ 2 := by
    rw [geomFailureMeasure_def,
      integral_geometricMeasure (E := ℝ) (geomFailureMeasure_param_ne_zero hr0 hr1)]
    change ∑' k : ℕ, ((1 - (1 - r)) ^ k * (1 - r)) • (k : ℝ) ^ 2 = r * (1 + r) / (1 - r) ^ 2
    simp_rw [smul_eq_mul]
    rw [show ∑' k : ℕ, ((1 - (1 - r)) ^ k * (1 - r)) * (k : ℝ) ^ 2 =
        (1 - r) * ∑' k : ℕ, (k : ℝ) ^ 2 * r ^ k by
          rw [← tsum_mul_left]; exact tsum_congr fun _ ↦ by ring,
      tsum_sq_mul_geometric_of_norm_lt_one (by rwa [Real.norm_of_nonneg hr0])]; field_simp
  change (∫ k : ℕ, (k : ℝ) ^ 2 ∂geomFailureMeasure r hr0 hr1) -
      (∫ k : ℕ, (k : ℝ) ∂geomFailureMeasure r hr0 hr1) ^ 2 = r / (1 - r) ^ 2
  rw [hsq, integral_natCast_geomFailureMeasure hr0 hr1]; field_simp; ring

private lemma geom_sum_tail_bound {ι : Type*} [Fintype ι] {r δ : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r < 1) (hδ : 0 < δ) :
    (Measure.pi fun _ : ι ↦ geomFailureMeasure r hr0 hr1)
      {v : ι → ℕ | δ ≤ |(∑ i : ι, (v i : ℝ)) - (Fintype.card ι : ℝ) * (r / (1 - r))|} ≤
      ENNReal.ofReal ((Fintype.card ι : ℝ) * (r / (1 - r) ^ 2) / δ ^ 2) := by
  let μ : Measure (ι → ℕ) := Measure.pi fun _ : ι ↦ geomFailureMeasure r hr0 hr1
  let X : (ι → ℕ) → ℝ := fun v ↦ ∑ i : ι, (v i : ℝ)
  have hmem : ∀ i : ι, MemLp (fun v : ι → ℕ ↦ (v i : ℝ)) 2 μ := fun i ↦
    (memLp_natCast_geomFailureMeasure hr0 hr1).comp_measurePreserving
      (measurePreserving_eval (fun _ : ι ↦ geomFailureMeasure r hr0 hr1) i)
  have hmean : ∫ v, X v ∂μ = (Fintype.card ι : ℝ) * (r / (1 - r)) := by
    dsimp only [X]; rw [integral_finsetSum _ fun i _ ↦ (hmem i).integrable one_le_two]
    have heach : ∀ i : ι, ∫ v, (v i : ℝ) ∂μ = r / (1 - r) := fun i ↦ by
      have hmp := measurePreserving_eval (fun _ : ι ↦ geomFailureMeasure r hr0 hr1) i
      rw [← integral_natCast_geomFailureMeasure hr0 hr1, ← hmp.map_eq]
      exact (integral_map hmp.measurable.aemeasurable
        Measurable.of_discrete.aestronglyMeasurable).symm
    simp_rw [heach]; simp [sum_const, nsmul_eq_mul]
  have hvar : variance X μ = (Fintype.card ι : ℝ) * (r / (1 - r) ^ 2) := by
    have hv := variance_sum_pi (μ := fun _ : ι ↦ geomFailureMeasure r hr0 hr1)
      (X := fun (_ : ι) (k : ℕ) ↦ (k : ℝ)) (fun _ ↦ memLp_natCast_geomFailureMeasure hr0 hr1)
    rw [show X = ∑ i : ι, fun v : ι → ℕ ↦ (v i : ℝ) by ext v; simp [X]]
    simpa [μ, variance_natCast_geomFailureMeasure hr0 hr1, sum_const, nsmul_eq_mul] using hv
  rw [show {v : ι → ℕ | δ ≤ |(∑ i : ι, (v i : ℝ)) - (Fintype.card ι : ℝ) * (r / (1 - r))|} =
    {v : ι → ℕ | δ ≤ |X v - μ[X]|} by ext v; simp only [Set.mem_ofPred_eq, hmean]; rfl]
  exact (meas_ge_le_variance_div_sq (memLp_finsetSum Finset.univ fun i _ ↦ hmem i) hδ).trans_eq
    (by rw [hvar])
end GeometricMeasure

/-! ### Discrete Burke Cell, Row, and Grid Stationarity -/

section DiscreteBurke

private def discBurkeCell (x : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ :=
  (x.2.2 + (x.1 - x.2.1), x.2.2 + (x.2.1 - x.1), min x.1 x.2.1)

private lemma discBurkeCell_involutive : Function.Involutive discBurkeCell := fun ⟨_, _, _⟩ ↦ by
  dsimp only [discBurkeCell]; ext <;> dsimp only <;> omega

private lemma discBurkeCell_weight_eq {a b : ℝ} (x : ℕ × ℕ × ℕ) :
    a ^ (discBurkeCell x).1 * b ^ (discBurkeCell x).2.1 * (a * b) ^ (discBurkeCell x).2.2 =
      a ^ x.1 * b ^ x.2.1 * (a * b) ^ x.2.2 := by
  rcases x with ⟨i, j, w⟩; dsimp only [discBurkeCell]; rw [mul_pow, mul_pow]
  have h1 : (w + (i - j)) + min i j = i + w := by omega
  have h2 : (w + (j - i)) + min i j = j + w := by omega
  calc a ^ (w + (i - j)) * b ^ (w + (j - i)) * (a ^ min i j * b ^ min i j)
      = (a ^ (w + (i - j)) * a ^ min i j) * (b ^ (w + (j - i)) * b ^ min i j) := by ring
    _ = a ^ (i + w) * b ^ (j + w) := by rw [← pow_add, ← pow_add, h1, h2]
    _ = a ^ i * b ^ j * (a ^ w * b ^ w) := by rw [pow_add, pow_add]; ring

private lemma measurePreserving_discBurkeCell {a b : ℝ}
    (ha0 : 0 ≤ a) (ha1 : a < 1) (hb0 : 0 ≤ b) (hb1 : b < 1) :
    MeasurePreserving discBurkeCell
      ((geomFailureMeasure a ha0 ha1).prod ((geomFailureMeasure b hb0 hb1).prod
        (geomFailureMeasure (a * b) (mul_nonneg ha0 hb0)
          (mul_lt_one_of_nonneg_of_lt_one ha0 ha1 hb1))))
      ((geomFailureMeasure a ha0 ha1).prod ((geomFailureMeasure b hb0 hb1).prod
        (geomFailureMeasure (a * b) (mul_nonneg ha0 hb0)
          (mul_lt_one_of_nonneg_of_lt_one ha0 ha1 hb1)))) := by
  have hab0 : 0 ≤ a * b := mul_nonneg ha0 hb0
  have hab1 : a * b < 1 := mul_lt_one_of_nonneg_of_lt_one ha0 ha1 hb1
  let μ := (geomFailureMeasure a ha0 ha1).prod
    ((geomFailureMeasure b hb0 hb1).prod (geomFailureMeasure (a * b) hab0 hab1))
  have hsing : ∀ x : ℕ × ℕ × ℕ,
      μ {x} = ENNReal.ofReal ((a ^ x.1 * b ^ x.2.1 * (a * b) ^ x.2.2) *
        ((1 - a) * (1 - b) * (1 - a * b))) := fun ⟨i, j, w⟩ ↦ by
    have hprod : ({(i, j, w)} : Set (ℕ × ℕ × ℕ)) = {i} ×ˢ ({j} ×ˢ {w}) := by
      ext ⟨_, _, _⟩; simp [Prod.ext_iff]
    rw [hprod, Measure.prod_prod, Measure.prod_prod, geomFailureMeasure_singleton ha0 ha1 i,
      geomFailureMeasure_singleton hb0 hb1 j, geomFailureMeasure_singleton hab0 hab1 w,
      ← ENNReal.ofReal_mul (mul_nonneg (pow_nonneg hb0 j) (by linarith)),
      ← ENNReal.ofReal_mul (mul_nonneg (pow_nonneg ha0 i) (by linarith))]; congr 1; ring
  have hpre : ∀ x : ℕ × ℕ × ℕ, discBurkeCell ⁻¹' {x} = {discBurkeCell x} := fun x ↦ by
    ext y; simp only [Set.mem_preimage, Set.mem_singleton_iff]
    exact ⟨fun h ↦ by rw [← h, discBurkeCell_involutive],
      fun h ↦ by rw [h, discBurkeCell_involutive]⟩
  refine ⟨Measurable.of_discrete, Measure.ext_of_singleton fun x ↦ ?_⟩
  rw [Measure.map_apply Measurable.of_discrete (measurableSet_singleton x), hpre,
    hsing (discBurkeCell x), hsing x, discBurkeCell_weight_eq]

private lemma measurePreserving_regroup2x2_nat {α β γ δ : Type*}
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ] [MeasurableSpace δ]
    (μ₁ : Measure α) (μ₂ : Measure β) (μ₃ : Measure γ) (μ₄ : Measure δ)
    [SFinite μ₁] [SFinite μ₂] [SFinite μ₃] [SFinite μ₄] :
    MeasurePreserving (fun x : (α × β) × (γ × δ) ↦ ((x.1.1, x.2.1), (x.1.2, x.2.2)))
      ((μ₁.prod μ₂).prod (μ₃.prod μ₄)) ((μ₁.prod μ₃).prod (μ₂.prod μ₄)) :=
  (measurePreserving_prodAssoc μ₁ μ₃ (μ₂.prod μ₄)).symm.comp <|
    ((MeasurePreserving.id μ₁).prod ((measurePreserving_prodAssoc μ₃ μ₂ μ₄).comp
      (((Measure.measurePreserving_swap (μ := μ₂) (ν := μ₃)).prod (MeasurePreserving.id μ₄)).comp
        (measurePreserving_prodAssoc μ₂ μ₃ μ₄).symm))).comp
      (measurePreserving_prodAssoc μ₁ μ₂ (μ₃.prod μ₄))

private lemma measurePreserving_swap_triple_nat {α β γ : Type*}
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    (μ₁ : Measure α) (μ₂ : Measure β) (μ₃ : Measure γ) [SFinite μ₁] [SFinite μ₂] [SFinite μ₃] :
    MeasurePreserving (fun x : α × β × γ ↦ (x.2.1, x.1, x.2.2))
      (μ₁.prod (μ₂.prod μ₃)) (μ₂.prod (μ₁.prod μ₃)) :=
  (measurePreserving_prodAssoc μ₂ μ₁ μ₃).comp
    (((Measure.measurePreserving_swap (μ := μ₁) (ν := μ₂)).prod (MeasurePreserving.id μ₃)).comp
      (measurePreserving_prodAssoc μ₁ μ₂ μ₃).symm)

private def discBurkeRow : ∀ m : ℕ, (Fin m → ℕ) × ℕ × (Fin m → ℕ) → (Fin m → ℕ) × ℕ × (Fin m → ℕ)
  | 0, x => x
  | m + 1, (I, j, w) =>
      let c := discBurkeCell (I 0, j, w 0); let r := discBurkeRow m (Fin.tail I, c.2.1, Fin.tail w)
      (Fin.cons c.1 r.1, r.2.1, Fin.cons c.2.2 r.2.2)

private def discBurkeGrid (m : ℕ) : ∀ n : ℕ,
    (Fin m → ℕ) × (Fin n → ℕ) × (Fin n → Fin m → ℕ) →
      (Fin m → ℕ) × (Fin n → ℕ) × (Fin n → Fin m → ℕ)
  | 0, x => x
  | n + 1, (I, J, W) =>
      let r := discBurkeRow m (I, J 0, W 0)
      let g := discBurkeGrid m n (r.1, Fin.tail J, Fin.tail W)
      (g.1, Fin.cons r.2.1 g.2.1, Fin.cons r.2.2 g.2.2)

private lemma piFinSuccAbove_symm_eq_cons {α : Type*} [MeasurableSpace α] {n : ℕ}
    (x : α) (f : Fin n → α) :
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ α) 0).symm (x, f) = Fin.cons x f := by
  ext c; cases c using Fin.cases <;> rfl

private lemma measurePreserving_discBurkeRow {a b : ℝ}
    (ha0 : 0 ≤ a) (ha1 : a < 1) (hb0 : 0 ≤ b) (hb1 : b < 1) (m : ℕ) :
    let μ₁ := geomFailureMeasure a ha0 ha1; let μ₂ := geomFailureMeasure b hb0 hb1
    let μ₃ := geomFailureMeasure (a * b) (mul_nonneg ha0 hb0)
      (mul_lt_one_of_nonneg_of_lt_one ha0 ha1 hb1)
    MeasurePreserving (discBurkeRow m)
      ((Measure.pi fun _ : Fin m ↦ μ₁).prod (μ₂.prod (Measure.pi fun _ : Fin m ↦ μ₃)))
      ((Measure.pi fun _ : Fin m ↦ μ₁).prod (μ₂.prod (Measure.pi fun _ : Fin m ↦ μ₃))) := by
  intro μ₁ μ₂ μ₃; induction m with
  | zero => exact MeasurePreserving.id _
  | succ m ih =>
      let μI := Measure.pi fun _ : Fin m ↦ μ₁; let μW := Measure.pi fun _ : Fin m ↦ μ₃
      let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℕ) 0
      have heI : MeasurePreserving e (Measure.pi fun _ : Fin (m + 1) ↦ μ₁) (μ₁.prod μI) :=
        measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ μ₁) 0
      have heW : MeasurePreserving e (Measure.pi fun _ : Fin (m + 1) ↦ μ₃) (μ₃.prod μW) :=
        measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ μ₃) 0
      have h1 := heI.prod ((MeasurePreserving.id μ₂).prod heW)
      have h2 := (measurePreserving_regroup2x2_nat μ₁ μI (μ₂.prod μ₃) μW).comp
        ((MeasurePreserving.id (μ₁.prod μI)).prod (measurePreserving_prodAssoc μ₂ μ₃ μW).symm)
      have h3 := (measurePreserving_discBurkeCell ha0 ha1 hb0 hb1).prod
        (MeasurePreserving.id (μI.prod μW))
      have h4 := ((MeasurePreserving.id (μ₁.prod μ₃)).prod
          (measurePreserving_swap_triple_nat μ₂ μI μW)).comp <|
        (measurePreserving_prodAssoc (μ₁.prod μ₃) μ₂ (μI.prod μW)).comp <|
        (((measurePreserving_prodAssoc μ₁ μ₃ μ₂).symm).prod
          (MeasurePreserving.id (μI.prod μW))).comp <|
        (((MeasurePreserving.id μ₁).prod
          (Measure.measurePreserving_swap (μ := μ₂) (ν := μ₃))).prod
          (MeasurePreserving.id (μI.prod μW)))
      have h6 := ((MeasurePreserving.id (μ₁.prod μI)).prod
        (measurePreserving_swap_triple_nat μ₃ μ₂ μW)).comp
        (measurePreserving_regroup2x2_nat μ₁ μ₃ μI (μ₂.prod μW))
      have h7 := (heI.symm e).prod ((MeasurePreserving.id μ₂).prod (heW.symm e))
      convert h7.comp (h6.comp (((MeasurePreserving.id (μ₁.prod μ₃)).prod ih).comp
        (h4.comp (h3.comp (h2.comp h1))))) using 1
      funext ⟨I, j, W⟩; dsimp only [discBurkeRow, Function.comp_apply, Prod.map_apply, id_eq]
      rw [show e I = (I 0, Fin.tail I) from rfl, show e W = (W 0, Fin.tail W) from rfl,
        show MeasurableEquiv.prodAssoc.symm (j, (W 0, Fin.tail W)) =
          ((j, W 0), Fin.tail W) from rfl]
      rcases hcell : discBurkeCell (I 0, j, W 0) with ⟨i', j', w'⟩
      dsimp only [Prod.map_apply, Prod.swap, id_eq]
      rw [show MeasurableEquiv.prodAssoc.symm (i', (w', j')) = ((i', w'), j') from rfl,
        show MeasurableEquiv.prodAssoc (((i', w'), j'), (Fin.tail I, Fin.tail W)) =
          ((i', w'), (j', (Fin.tail I, Fin.tail W))) from rfl]
      rcases hrow : discBurkeRow m (Fin.tail I, j', Fin.tail W) with ⟨I'', j'', W''⟩
      dsimp only [Prod.map_apply, id_eq]
      rw [piFinSuccAbove_symm_eq_cons, piFinSuccAbove_symm_eq_cons]; simp only [hrow]

private lemma measurePreserving_discBurkeGrid {a b : ℝ}
    (ha0 : 0 ≤ a) (ha1 : a < 1) (hb0 : 0 ≤ b) (hb1 : b < 1) (m n : ℕ) :
    let μI := Measure.pi fun _ : Fin m ↦ geomFailureMeasure a ha0 ha1
    let μ₂ := geomFailureMeasure b hb0 hb1
    let μR := Measure.pi fun _ : Fin m ↦
      geomFailureMeasure (a * b) (mul_nonneg ha0 hb0) (mul_lt_one_of_nonneg_of_lt_one ha0 ha1 hb1)
    MeasurePreserving (discBurkeGrid m n)
      (μI.prod ((Measure.pi fun _ : Fin n ↦ μ₂).prod (Measure.pi fun _ : Fin n ↦ μR)))
      (μI.prod ((Measure.pi fun _ : Fin n ↦ μ₂).prod (Measure.pi fun _ : Fin n ↦ μR))) := by
  intro μI μ₂ μR; induction n with
  | zero => exact MeasurePreserving.id _
  | succ n ih =>
      let μJ := Measure.pi fun _ : Fin n ↦ μ₂; let μW := Measure.pi fun _ : Fin n ↦ μR
      let eJ := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℕ) 0
      let eW := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ Fin m → ℕ) 0
      have heJ : MeasurePreserving eJ (Measure.pi fun _ : Fin (n + 1) ↦ μ₂) (μ₂.prod μJ) :=
        measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ μ₂) 0
      have heW : MeasurePreserving eW (Measure.pi fun _ : Fin (n + 1) ↦ μR) (μR.prod μW) :=
        measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ μR) 0
      have h1 := (MeasurePreserving.id μI).prod (heJ.prod heW)
      have h2 := (measurePreserving_prodAssoc μI (μ₂.prod μR) (μJ.prod μW)).symm.comp
        ((MeasurePreserving.id μI).prod (measurePreserving_regroup2x2_nat μ₂ μJ μR μW))
      have h3 := (measurePreserving_discBurkeRow ha0 ha1 hb0 hb1 m).prod
        (MeasurePreserving.id (μJ.prod μW))
      have h4 := (measurePreserving_prodAssoc (μ₂.prod μR) μI (μJ.prod μW)).comp
        ((Measure.measurePreserving_swap (μ := μI) (ν := μ₂.prod μR)).prod
          (MeasurePreserving.id (μJ.prod μW)))
      have h6 :=
        ((MeasurePreserving.id μI).prod (measurePreserving_regroup2x2_nat μ₂ μR μJ μW)).comp
          (measurePreserving_swap_triple_nat (μ₂.prod μR) μI (μJ.prod μW))
      have h7 := (MeasurePreserving.id μI).prod ((heJ.symm eJ).prod (heW.symm eW))
      convert h7.comp (h6.comp (((MeasurePreserving.id (μ₂.prod μR)).prod ih).comp
        (h4.comp (h3.comp (h2.comp h1))))) using 1
      funext ⟨I, J, W⟩; dsimp only [discBurkeGrid, Function.comp_apply, Prod.map_apply, id_eq]
      rw [show eJ J = (J 0, Fin.tail J) from rfl, show eW W = (W 0, Fin.tail W) from rfl,
        show MeasurableEquiv.prodAssoc.symm (I, ((J 0, W 0), (Fin.tail J, Fin.tail W))) =
          ((I, (J 0, W 0)), (Fin.tail J, Fin.tail W)) from rfl]
      rcases hrow : discBurkeRow m (I, J 0, W 0) with ⟨I', j', W'⟩
      simp only [hrow, Prod.map_apply, Prod.swap, id_eq]
      rw [show MeasurableEquiv.prodAssoc (((j', W'), I'), (Fin.tail J, Fin.tail W)) =
        ((j', W'), (I', (Fin.tail J, Fin.tail W))) from rfl]
      rcases hgrid : discBurkeGrid m n (I', Fin.tail J, Fin.tail W) with ⟨I'', J'', W''⟩
      dsimp only [Prod.map_apply, id_eq]
      rw [piFinSuccAbove_symm_eq_cons, piFinSuccAbove_symm_eq_cons]; simp only [hgrid]

private def geomStatLPP (I J : ℕ → ℕ) (W : ℕ → ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, 0 => 0
  | m + 1, 0 => geomStatLPP I J W m 0 + I m
  | 0, n + 1 => geomStatLPP I J W 0 n + J n
  | m + 1, n + 1 => max (geomStatLPP I J W m (n + 1)) (geomStatLPP I J W (m + 1) n) + W m n

/-- Zero-boundary discrete bulk LPP on `ℕ` weights `W : ℕ → ℕ → ℕ` (where `geomLPP W m n` is the
maximum weight of a weakly increasing lattice path in `{0, ..., m - 1} × {0, ..., n - 1}`). -/
def geomLPP (W : ℕ → ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | _, 0 => 0
  | m + 1, n + 1 => max (geomLPP W m (n + 1)) (geomLPP W (m + 1) n) + W m n

@[simp] theorem geomLPP_zero_left (W : ℕ → ℕ → ℕ) (n : ℕ) : geomLPP W 0 n = 0 := by simp [geomLPP]

@[simp] theorem geomLPP_zero_right (W : ℕ → ℕ → ℕ) (m : ℕ) : geomLPP W m 0 = 0 := by
  cases m <;> simp [geomLPP]

private def extendFinNat {k : ℕ} (v : Fin k → ℕ) (i : ℕ) : ℕ :=
  if h : i < k then v ⟨i, h⟩ else 0

private def extendGrid {m n : ℕ} (W : Fin n → Fin m → ℕ) (c r : ℕ) : ℕ :=
  if hc : c < m then if hr : r < n then W ⟨r, hr⟩ ⟨c, hc⟩ else 0 else 0

/-- Bulk last-passage percolation time of a finite `n × m` natural-number weight matrix `W`. -/
def geomGridLPP {m n : ℕ} (W : Fin n → Fin m → ℕ) : ℕ :=
  geomLPP (fun c r ↦ if hc : c < m then if hr : r < n then W ⟨r, hr⟩ ⟨c, hc⟩ else 0 else 0) m n

@[simp] theorem geomGridLPP_zero_left {n : ℕ} (W : Fin n → Fin 0 → ℕ) : geomGridLPP W = 0 := by
  simp [geomGridLPP]

@[simp] theorem geomGridLPP_zero_right {m : ℕ} (W : Fin 0 → Fin m → ℕ) : geomGridLPP W = 0 := by
  simp [geomGridLPP]

private lemma geomLPP_le_geomStatLPP (I J : ℕ → ℕ) (W : ℕ → ℕ → ℕ) :
    ∀ m n : ℕ, geomLPP W m n ≤ geomStatLPP I J W m n
  | 0, _ => by simp
  | m + 1, 0 => by simp
  | m + 1, n + 1 => by
      simp only [geomLPP, geomStatLPP]
      exact Nat.add_le_add_right (max_le_max (geomLPP_le_geomStatLPP I J W m (n + 1))
        (geomLPP_le_geomStatLPP I J W (m + 1) n)) _

private lemma geomStatLPP_zero_right (I J : ℕ → ℕ) (W : ℕ → ℕ → ℕ) (m : ℕ) :
    geomStatLPP I J W m 0 = ∑ c ∈ range m, I c := by
  induction m with | zero => simp [geomStatLPP] | succ m ih => rw [geomStatLPP, ih, sum_range_succ]

private lemma geomStatLPP_zero_left (I J : ℕ → ℕ) (W : ℕ → ℕ → ℕ) (n : ℕ) :
    geomStatLPP I J W 0 n = ∑ r ∈ range n, J r := by
  induction n with | zero => simp [geomStatLPP] | succ n ih => rw [geomStatLPP, ih, sum_range_succ]

private lemma geomStatLPP_congr {I₁ I₂ J₁ J₂ : ℕ → ℕ} {W₁ W₂ : ℕ → ℕ → ℕ} {m n : ℕ}
    (hI : ∀ c < m, I₁ c = I₂ c) (hJ : ∀ r < n, J₁ r = J₂ r)
    (hW : ∀ c < m, ∀ r < n, W₁ c r = W₂ c r) :
    geomStatLPP I₁ J₁ W₁ m n = geomStatLPP I₂ J₂ W₂ m n := by
  induction m generalizing n with
  | zero =>
      rw [geomStatLPP_zero_left, geomStatLPP_zero_left]
      exact sum_congr rfl fun r hr ↦ hJ r (mem_range.mp hr)
  | succ m ihm =>
      induction n with
      | zero =>
          rw [geomStatLPP_zero_right, geomStatLPP_zero_right]
          exact sum_congr rfl fun c hc ↦ hI c (mem_range.mp hc)
      | succ n ihn =>
          rw [geomStatLPP, geomStatLPP,
            ihm (fun c hc ↦ hI c (by omega)) hJ (fun c hc r hr ↦ hW c (by omega) r hr),
            ihn (fun r hr ↦ hJ r (by omega)) (fun c hc r hr ↦ hW c hc r (by omega)),
            hW m (by omega) n (by omega)]

private lemma disc_rowTop_shift {m : ℕ} (I : Fin (m + 1) → ℕ) (j : ℕ) (w : Fin (m + 1) → ℕ)
    {c : ℕ} (hc : c ≤ m) :
    geomStatLPP (extendFinNat I) (fun _ ↦ j) (fun col _ ↦ extendFinNat w col) (c + 1) 1 =
      I 0 + geomStatLPP (extendFinNat (Fin.tail I)) (fun _ ↦ w 0 + (j - I 0))
        (fun col _ ↦ extendFinNat (Fin.tail w) col) c 1 := by
  induction c with
  | zero =>
      simp only [geomStatLPP, geomStatLPP_zero_right, geomStatLPP_zero_left, range_one,
        sum_singleton, extendFinNat, Nat.zero_lt_succ, ↓reduceDIte, Fin.mk_zero, zero_add]; omega
  | succ c ih =>
      have htail : ∀ (v : Fin (m + 1) → ℕ) (k : ℕ),
          extendFinNat (Fin.tail v) k = extendFinNat v (k + 1) := fun v k ↦ by
        dsimp only [extendFinNat]; by_cases h : k < m
        · simp [h, show k + 1 < m + 1 by omega, Fin.tail]
        · simp [h, show ¬ k + 1 < m + 1 by omega]
      have hbot : geomStatLPP (extendFinNat I) (fun _ ↦ j) (fun col _ ↦ extendFinNat w col)
            (c + 2) 0 =
          I 0 + geomStatLPP (extendFinNat (Fin.tail I)) (fun _ ↦ w 0 + (j - I 0))
            (fun col _ ↦ extendFinNat (Fin.tail w) col) (c + 1) 0 := by
        rw [geomStatLPP_zero_right, geomStatLPP_zero_right, sum_range_succ',
          show extendFinNat I 0 = I 0 by simp [extendFinNat], add_comm]
        exact congrArg (I 0 + ·) (sum_congr rfl fun k _ ↦ (htail I k).symm)
      have hstep : ∀ (I' J' : ℕ → ℕ) (W' : ℕ → ℕ → ℕ) (a : ℕ),
          geomStatLPP I' J' W' (a + 1) 1 =
            max (geomStatLPP I' J' W' a 1) (geomStatLPP I' J' W' (a + 1) 0) + W' a 0 :=
        fun I' J' W' a ↦ by simpa only [zero_add] using geomStatLPP.eq_4 I' J' W' a 0
      conv_lhs => rw [hstep _ _ _ (c + 1)]
      conv_rhs => rw [hstep _ _ _ c]
      rw [ih (by omega), hbot, htail w c]; omega

private lemma discBurkeRow_fst_add_eq (m : ℕ) (I : Fin m → ℕ) (j : ℕ) (w : Fin m → ℕ) (c : Fin m) :
    geomStatLPP (extendFinNat I) (fun _ ↦ j) (fun col _ ↦ extendFinNat w col) c.val 1 +
        (discBurkeRow m (I, j, w)).1 c =
      geomStatLPP (extendFinNat I) (fun _ ↦ j) (fun col _ ↦ extendFinNat w col) (c.val + 1) 1 := by
  induction m generalizing j with
  | zero => exact Fin.elim0 c
  | succ m ih =>
      refine Fin.cases ?_ (fun c' ↦ ?_) c
      · simp only [discBurkeRow, discBurkeCell, Fin.cons_zero, Fin.val_zero, zero_add, geomStatLPP,
          geomStatLPP_zero_right, geomStatLPP_zero_left, range_one, sum_singleton,
          extendFinNat, Nat.zero_lt_succ, ↓reduceDIte, Fin.mk_zero]; omega
      · simp only [discBurkeRow, discBurkeCell, Fin.cons_succ, Fin.val_succ]
        have hih := ih (Fin.tail I) (w 0 + (j - I 0)) (Fin.tail w) c'
        rw [disc_rowTop_shift I j w (by omega : c'.val ≤ m),
          disc_rowTop_shift I j w (by omega : c'.val + 1 ≤ m)]; omega

private lemma disc_statLPP_shift_row {m n : ℕ} (I : Fin m → ℕ) (J : Fin (n + 1) → ℕ)
    (W : Fin (n + 1) → Fin m → ℕ) :
    ∀ r ≤ n, ∀ c ≤ m,
      geomStatLPP (extendFinNat I) (extendFinNat J) (extendGrid W) c (r + 1) =
        J 0 + geomStatLPP (extendFinNat (discBurkeRow m (I, J 0, W 0)).1)
          (extendFinNat (Fin.tail J)) (extendGrid (Fin.tail W)) c r := by
  intro r hr; induction r with
  | zero =>
      intro c hc; rw [geomStatLPP_zero_right]
      have hcongr : ∀ c' ≤ m, geomStatLPP (extendFinNat I) (extendFinNat J) (extendGrid W) c' 1 =
          geomStatLPP (extendFinNat I) (fun _ ↦ J 0) (fun col _ ↦ extendFinNat (W 0) col) c' 1 :=
        fun c' hc' ↦ geomStatLPP_congr (fun _ _ ↦ rfl)
          (fun r hr ↦ by rw [show r = 0 by omega]; exact dite_eq_left (Nat.zero_lt_succ n))
          (fun col hcol r hr ↦ by
            rw [show r = 0 by omega]; simp [extendGrid, extendFinNat, show col < m by omega])
      rw [hcongr c hc]; induction c with
      | zero => simp [geomStatLPP_zero_left, extendFinNat]
      | succ c ihc =>
          rw [sum_range_succ, ← add_assoc, ← ihc (by omega)]
          have hcm : c < m := by omega
          rw [show extendFinNat (discBurkeRow m (I, J 0, W 0)).1 c =
            (discBurkeRow m (I, J 0, W 0)).1 ⟨c, hcm⟩ by simp only [extendFinNat, hcm, ↓reduceDIte]]
          exact (discBurkeRow_fst_add_eq m I (J 0) (W 0) ⟨c, hcm⟩).symm
  | succ r ihr =>
      intro c hc; induction c with
      | zero =>
          conv_lhs => rw [geomStatLPP]
          conv_rhs => rw [geomStatLPP]
          rw [ihr (by omega) 0 (Nat.zero_le m), show extendFinNat (Fin.tail J) r =
            extendFinNat J (r + 1) by
            simp [extendFinNat, show r < n by omega, show r + 1 < n + 1 by omega, Fin.tail]]; omega
      | succ c ihc =>
          conv_lhs => rw [geomStatLPP]
          conv_rhs => rw [geomStatLPP]
          rw [ihc (by omega), ihr (by omega) (c + 1) hc, show extendGrid W c (r + 1) =
            extendGrid (Fin.tail W) c r by
            simp [extendGrid, show c < m by omega, show r < n by omega,
              show r + 1 < n + 1 by omega, Fin.tail]]; omega

private lemma geomStatLPP_eq_sum_J_add_sum_discBurkeGrid (m n : ℕ)
    (I : Fin m → ℕ) (J : Fin n → ℕ) (W : Fin n → Fin m → ℕ) :
    geomStatLPP (extendFinNat I) (extendFinNat J) (extendGrid W) m n =
      (∑ r : Fin n, J r) + ∑ c : Fin m, (discBurkeGrid m n (I, J, W)).1 c := by
  induction n generalizing I with
  | zero =>
      simp only [discBurkeGrid, univ_eq_empty, sum_empty, zero_add, geomStatLPP_zero_right,
        ← Fin.sum_univ_eq_sum_range]
      exact sum_congr rfl fun c _ ↦ by simp [extendFinNat, c.isLt]
  | succ n ih =>
      rw [disc_statLPP_shift_row I J W n le_rfl m le_rfl,
        ih (discBurkeRow m (I, J 0, W 0)).1 (Fin.tail J) (Fin.tail W), Fin.sum_univ_succ]
      simp only [discBurkeGrid, Fin.tail]; omega

/-- **Chebyshev upper tail bound for geometric LPP on an `M × M` grid**:
for `0 < q < 1` and `δ > 0`, letting `r = √q`, the bulk LPP on an `M × M` grid of i.i.d.
`Geom(1 - q)` weights satisfies
`P(geomGridLPP W ≥ 2 M r / (1 - r) + δ) ≤ 8 M r / ((1 - r)^2 δ^2)`. -/
theorem geomLPP_upper_tail_bound {M : ℕ} {q δ : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hδ : 0 < δ) :
    (Measure.pi fun _ : Fin M ↦ Measure.pi fun _ : Fin M ↦ geomFailureMeasure q hq0.le hq1)
      {W : Fin M → Fin M → ℕ |
        2 * (M : ℝ) * (Real.sqrt q / (1 - Real.sqrt q)) + δ ≤ (geomGridLPP W : ℝ)} ≤
      ENNReal.ofReal (8 * (M : ℝ) * (Real.sqrt q / (1 - Real.sqrt q) ^ 2) / δ ^ 2) := by
  set r := Real.sqrt q with hr_def; have hr0 : 0 ≤ r := Real.sqrt_nonneg q
  have hr1 : r < 1 := by rw [hr_def, Real.sqrt_lt' one_pos]; simpa using hq1
  have hgeom_eq : geomFailureMeasure (r * r) (mul_nonneg hr0 hr0)
      (mul_lt_one_of_nonneg_of_lt_one hr0 hr1 hr1) = geomFailureMeasure q hq0.le hq1 := by
    rw [geomFailureMeasure_def, geomFailureMeasure_def]
    exact congrArg geometricMeasure
      (Subtype.ext (by change 1 - r * r = 1 - q; rw [Real.mul_self_sqrt hq0.le]))
  let μI := Measure.pi fun _ : Fin M ↦ geomFailureMeasure r hr0 hr1
  let μW : Measure (Fin M → Fin M → ℕ) :=
    Measure.pi fun _ : Fin M ↦ Measure.pi fun _ : Fin M ↦ geomFailureMeasure q hq0.le hq1
  let μ := μI.prod (μI.prod (Measure.pi fun _ : Fin M ↦ Measure.pi fun _ : Fin M ↦
    geomFailureMeasure (r * r) (mul_nonneg hr0 hr0) (mul_lt_one_of_nonneg_of_lt_one hr0 hr1 hr1)))
  have hmpW : MeasurePreserving
      (fun x : (Fin M → ℕ) × (Fin M → ℕ) × (Fin M → Fin M → ℕ) ↦ x.2.2) μ μW := by
    dsimp only [μ, μW]; rw [← hgeom_eq]; exact measurePreserving_snd.comp measurePreserving_snd
  let E : Set (Fin M → Fin M → ℕ) :=
    {W | 2 * (M : ℝ) * (r / (1 - r)) + δ ≤ (geomGridLPP W : ℝ)}
  let A : Set (Fin M → ℕ) :=
    {v | δ / 2 ≤ |(∑ i : Fin M, (v i : ℝ)) - (M : ℝ) * (r / (1 - r))|}
  have hsub : (fun x : (Fin M → ℕ) × (Fin M → ℕ) × (Fin M → Fin M → ℕ) ↦ x.2.2) ⁻¹' E ⊆
      ((fun x ↦ x.2.1) ⁻¹' A) ∪ ((fun x ↦ (discBurkeGrid M M x).1) ⁻¹' A) := fun ⟨I, J, W⟩ hx ↦ by
    simp only [Set.mem_preimage, E, Set.mem_ofPred_eq] at hx
    have hle : (geomGridLPP W : ℝ) ≤
        (geomStatLPP (extendFinNat I) (extendFinNat J) (extendGrid W) M M : ℝ) :=
      Nat.cast_le.mpr (geomLPP_le_geomStatLPP _ _ _ M M)
    have heq : (geomStatLPP (extendFinNat I) (extendFinNat J) (extendGrid W) M M : ℝ) =
        (∑ i : Fin M, (J i : ℝ)) + ∑ i : Fin M, ((discBurkeGrid M M (I, J, W)).1 i : ℝ) := by
      exact_mod_cast geomStatLPP_eq_sum_J_add_sum_discBurkeGrid M M I J W
    by_contra hnot
    simp only [Set.mem_union, Set.mem_preimage, A, Set.mem_ofPred_eq, not_or, not_le] at hnot
    linarith [(abs_lt.mp hnot.1).2, (abs_lt.mp hnot.2).2]
  have hmpJ : MeasurePreserving (fun x ↦ x.2.1) μ μI :=
    measurePreserving_fst.comp measurePreserving_snd
  have hmpI : MeasurePreserving (fun x ↦ (discBurkeGrid M M x).1) μ μI :=
    measurePreserving_fst.comp (measurePreserving_discBurkeGrid hr0 hr1 hr0 hr1 M M)
  have htail := geom_sum_tail_bound (ι := Fin M) hr0 hr1 (half_pos hδ)
  rw [Fintype.card_fin] at htail
  change μW E ≤ _
  rw [← hmpW.map_eq, Measure.map_apply hmpW.measurable MeasurableSet.of_discrete]
  refine ((measure_mono hsub).trans (measure_union_le _ _)).trans ?_
  rw [← Measure.map_apply hmpJ.measurable MeasurableSet.of_discrete, hmpJ.map_eq,
    ← Measure.map_apply hmpI.measurable MeasurableSet.of_discrete, hmpI.map_eq]
  refine (add_le_add htail htail).trans_eq ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring

end DiscreteBurke

/-! ### Part 2: Permutation LIS Coupling and Plancherel Row-Length Upper Tail -/

section LISCoupling

private lemma geomLPP_mono {W : ℕ → ℕ → ℕ} {m₁ m₂ n₁ n₂ : ℕ}
    (hm : m₁ ≤ m₂) (hn : n₁ ≤ n₂) : geomLPP W m₁ n₁ ≤ geomLPP W m₂ n₂ := by
  have hcol : ∀ a b, geomLPP W a b ≤ geomLPP W (a + 1) b := fun a b ↦ by
    cases b with
    | zero => simp
    | succ b => rw [geomLPP]; exact (le_max_left _ _).trans (Nat.le_add_right _ _)
  have hrow : ∀ a b, geomLPP W a b ≤ geomLPP W a (b + 1) := fun a b ↦ by
    cases a with
    | zero => simp
    | succ a => rw [geomLPP]; exact (le_max_right _ _).trans (Nat.le_add_right _ _)
  have h1 : ∀ d, geomLPP W m₁ n₁ ≤ geomLPP W (m₁ + d) n₁ := fun d ↦ by
    induction d with | zero => simp | succ d ih => exact ih.trans (hcol _ _)
  have h2 : ∀ d, geomLPP W m₂ n₁ ≤ geomLPP W m₂ (n₁ + d) := fun d ↦ by
    induction d with | zero => simp | succ d ih => exact ih.trans (hrow _ _)
  obtain ⟨dm, rfl⟩ := Nat.exists_eq_add_of_le hm; obtain ⟨dn, rfl⟩ := Nat.exists_eq_add_of_le hn
  exact (h1 dm).trans (h2 dn)

private lemma geomGridLPP_ge_of_strictMono_chain {M k : ℕ} (W : Fin M → Fin M → ℕ)
    (r c : Fin k → Fin M) (hr : StrictMono r) (hc : StrictMono c)
    (hW : ∀ i : Fin k, 1 ≤ W (r i) (c i)) : k ≤ geomGridLPP W := by
  have hchain : ∀ j : Fin k,
      j.val + 1 ≤ geomLPP (extendGrid W) ((c j).val + 1) ((r j).val + 1) := by
    intro ⟨j, hj⟩; induction j with
    | zero =>
        rw [geomLPP]
        have hcell : 1 ≤ extendGrid W (c ⟨0, hj⟩).val (r ⟨0, hj⟩).val := by
          simp only [extendGrid, (c ⟨0, hj⟩).isLt, (r ⟨0, hj⟩).isLt, ↓reduceDIte]; exact hW ⟨0, hj⟩
        exact hcell.trans (Nat.le_add_left _ _)
    | succ j ih =>
        have hj' : j < k := Nat.lt_of_succ_lt hj; have hprev := ih hj'
        have hlt_c : (c ⟨j, hj'⟩).val < (c ⟨j + 1, hj⟩).val :=
          hc (Fin.mk_lt_mk.mpr (Nat.lt_succ_self j))
        have hlt_r : (r ⟨j, hj'⟩).val < (r ⟨j + 1, hj⟩).val :=
          hr (Fin.mk_lt_mk.mpr (Nat.lt_succ_self j))
        have hmono : geomLPP (extendGrid W) ((c ⟨j, hj'⟩).val + 1) ((r ⟨j, hj'⟩).val + 1) ≤
            max (geomLPP (extendGrid W) (c ⟨j + 1, hj⟩).val ((r ⟨j + 1, hj⟩).val + 1))
              (geomLPP (extendGrid W) ((c ⟨j + 1, hj⟩).val + 1) (r ⟨j + 1, hj⟩).val) :=
          (geomLPP_mono hlt_c (by omega)).trans (le_max_left _ _)
        have hcell : 1 ≤ extendGrid W (c ⟨j + 1, hj⟩).val (r ⟨j + 1, hj⟩).val := by
          simp only [extendGrid, (c ⟨j + 1, hj⟩).isLt, (r ⟨j + 1, hj⟩).isLt, ↓reduceDIte]
          exact hW ⟨j + 1, hj⟩
        rw [geomLPP]; dsimp only at hprev ⊢; omega
  cases k with
  | zero => exact Nat.zero_le _
  | succ k =>
      have h1 : k + 1 ≤ geomLPP (extendGrid W) ((c (Fin.last k)).val + 1)
          ((r (Fin.last k)).val + 1) := by simpa only [Fin.val_last] using hchain (Fin.last k)
      exact h1.trans (geomLPP_mono (c (Fin.last k)).isLt (r (Fin.last k)).isLt)

private lemma exists_strictMono_of_le_rskShape_rowLen_zero {n k : ℕ}
    (σ : Equiv.Perm (Fin n)) (hk : k ≤ (rskShape n σ).1.rowLen 0) :
    ∃ f : Fin k ↪o Fin n, StrictMono (fun i ↦ σ (f i)) := by
  rw [show (rskShape n σ).1.rowLen 0 =
      ((TauCeti.robinsonSchensted (List.ofFn σ)).1.headD []).length by
    rw [rskShape_val, ← YoungDiagram.getD_rowLens, Equiv.Perm.rowLens_ofPartition_rsk_apply]
    cases (TauCeti.robinsonSchensted (List.ofFn σ)).1 <;> rfl] at hk
  obtain ⟨s, hs, hsort, hslen⟩ :=
    (TauCeti.exists_sortedLT_sublist_length_iff_le_length_headD_robinsonSchensted_fst
      (List.ofFn σ) (List.nodup_ofFn.mpr σ.injective) k).mpr hk
  obtain ⟨e, he⟩ := List.sublist_iff_exists_fin_orderEmbedding_get_eq.mp hs
  let f : Fin k ↪o Fin n := (Fin.castOrderIso hslen.symm).toOrderEmbedding.trans
    (e.trans (Fin.castOrderIso (List.length_ofFn (f := σ))).toOrderEmbedding)
  refine ⟨f, fun i j hij ↦ ?_⟩
  have hget : ∀ a : Fin k, s.get ((Fin.castOrderIso hslen.symm) a) = σ (f a) := fun a ↦ by
    rw [he ((Fin.castOrderIso hslen.symm) a), List.get_eq_getElem, List.getElem_ofFn]; rfl
  change σ (f i) < σ (f j); rw [← hget i, ← hget j]
  exact hsort.strictMono_get ((Fin.castOrderIso hslen.symm).strictMono hij)

private def IsGoodGrid (M n : ℕ) (W : Fin M → Fin M → ℕ) : Prop :=
  (∀ r : Fin M, ∑ c : Fin M, W r c ≤ 1) ∧ (∀ c : Fin M, ∑ r : Fin M, W r c ≤ 1) ∧
  n ≤ ∑ r : Fin M, ∑ c : Fin M, W r c

private lemma isGoodGrid_occupiedRows_card_ge {M n : ℕ} {W : Fin M → Fin M → ℕ}
    (h : IsGoodGrid M n W) :
    n ≤ (Finset.univ.filter fun r : Fin M ↦ ∑ c : Fin M, W r c = 1).card :=
  h.2.2.trans_eq <| by
    rw [card_eq_sum_ones, sum_filter]
    refine sum_congr rfl fun r _ ↦ ?_; have := h.1 r; split_ifs with h1; · exact h1
    · omega

private noncomputable def goodRowEmb {M n : ℕ} (W : Fin M → Fin M → ℕ) (h : IsGoodGrid M n W) :
    Fin n ↪o Fin M :=
  (Fin.castLEOrderEmb (isGoodGrid_occupiedRows_card_ge h)).trans
    ((Finset.univ.filter fun r : Fin M ↦ ∑ c : Fin M, W r c = 1).orderEmbOfFin rfl)

private lemma goodGrid_row_existsUnique_one {M n : ℕ} (W : Fin M → Fin M → ℕ)
    (h : IsGoodGrid M n W) (i : Fin n) : ∃! c : Fin M, W (goodRowEmb W h i) c = 1 := by
  have hsum1 : ∑ c : Fin M, W (goodRowEmb W h i) c = 1 :=
    (mem_filter.mp ((Finset.univ.filter fun r : Fin M ↦ ∑ c : Fin M, W r c = 1).orderEmbOfFin_mem
      rfl _)).2
  have hex : ∃ c : Fin M, W (goodRowEmb W h i) c ≠ 0 := by
    by_contra hall; push Not at hall
    have := sum_eq_zero (s := Finset.univ) fun c _ ↦ hall c; omega
  obtain ⟨c, hc⟩ := hex
  have hc1 : W (goodRowEmb W h i) c = 1 := by
    have := (single_le_sum (fun _ _ ↦ Nat.zero_le _) (mem_univ c)).trans (h.1 (goodRowEmb W h i))
    omega
  refine ⟨c, hc1, fun c' hc' ↦ ?_⟩; by_contra hne
  have h2 := sum_le_sum_of_subset (f := fun x ↦ W (goodRowEmb W h i) x)
    (subset_univ ({c, c'} : Finset (Fin M)))
  rw [sum_pair (Ne.symm hne)] at h2; omega

private noncomputable def goodColOf {M n : ℕ} (W : Fin M → Fin M → ℕ) (h : IsGoodGrid M n W)
    (i : Fin n) : Fin M := (goodGrid_row_existsUnique_one W h i).choose

private lemma goodColOf_entry_eq_one {M n : ℕ} (W : Fin M → Fin M → ℕ) (h : IsGoodGrid M n W)
    (i : Fin n) : W (goodRowEmb W h i) (goodColOf W h i) = 1 :=
  (goodGrid_row_existsUnique_one W h i).choose_spec.1

private lemma goodColOf_injective {M n : ℕ} (W : Fin M → Fin M → ℕ) (h : IsGoodGrid M n W) :
    Function.Injective (goodColOf W h) := fun i j hij ↦ by
  by_contra hne; have hi := goodColOf_entry_eq_one W h i
  have hj : W (goodRowEmb W h j) (goodColOf W h i) = 1 := hij ▸ goodColOf_entry_eq_one W h j
  have h2 := sum_le_sum_of_subset (f := fun r ↦ W r (goodColOf W h i))
    (subset_univ ({goodRowEmb W h i, goodRowEmb W h j} : Finset (Fin M)))
  rw [sum_pair (fun heq ↦ hne ((goodRowEmb W h).injective heq))] at h2
  have := h.2.1 (goodColOf W h i); omega

private noncomputable def goodCols {M n : ℕ} (W : Fin M → Fin M → ℕ) (h : IsGoodGrid M n W) :
    Finset (Fin M) := Finset.univ.image (goodColOf W h)

private lemma goodCols_card {M n : ℕ} (W : Fin M → Fin M → ℕ) (h : IsGoodGrid M n W) :
    (goodCols W h).card = n := by
  rw [goodCols, card_image_of_injective _ (goodColOf_injective W h), card_univ, Fintype.card_fin]

private noncomputable def extractPerm {M n : ℕ} (W : Fin M → Fin M → ℕ) (h : IsGoodGrid M n W) :
    Equiv.Perm (Fin n) :=
  let colIso : Fin n ≃o goodCols W h := (goodCols W h).orderIsoOfFin (goodCols_card W h)
  Equiv.ofBijective (fun i ↦ colIso.symm ⟨goodColOf W h i, mem_image_of_mem _ (mem_univ i)⟩)
    (Finite.injective_iff_bijective.mp fun _ _ hij ↦
      goodColOf_injective W h (congrArg Subtype.val (colIso.symm.injective hij)))

private lemma goodColOf_eq_orderIso {M n : ℕ} (W : Fin M → Fin M → ℕ) (h : IsGoodGrid M n W)
    (i : Fin n) :
    (((goodCols W h).orderIsoOfFin (goodCols_card W h)) (extractPerm W h i)).val =
      goodColOf W h i :=
  congrArg Subtype.val (((goodCols W h).orderIsoOfFin (goodCols_card W h)).apply_symm_apply
    ⟨goodColOf W h i, mem_image_of_mem _ (mem_univ i)⟩)

private lemma rskShape_rowLen_zero_extractPerm_le_geomGridLPP {M n : ℕ}
    (W : Fin M → Fin M → ℕ) (h : IsGoodGrid M n W) :
    (rskShape n (extractPerm W h)).1.rowLen 0 ≤ geomGridLPP W := by
  obtain ⟨f, hf⟩ := exists_strictMono_of_le_rskShape_rowLen_zero (extractPerm W h) le_rfl
  refine geomGridLPP_ge_of_strictMono_chain W
    (fun i ↦ goodRowEmb W h (f i)) (fun i ↦ goodColOf W h (f i))
    ((goodRowEmb W h).strictMono.comp f.strictMono) (fun i j hij ↦ ?_)
    (fun i ↦ by rw [goodColOf_entry_eq_one W h (f i)])
  change goodColOf W h (f i) < goodColOf W h (f j)
  rw [← goodColOf_eq_orderIso W h (f i), ← goodColOf_eq_orderIso W h (f j)]
  exact ((goodCols W h).orderIsoOfFin (goodCols_card W h)).strictMono (hf hij)

private lemma isGoodGrid_comp_colPerm {M n : ℕ} {W : Fin M → Fin M → ℕ}
    (h : IsGoodGrid M n W) (τ : Equiv.Perm (Fin M)) :
    IsGoodGrid M n (fun r c ↦ W r (τ c)) :=
  ⟨fun r ↦ by rw [Equiv.sum_comp τ]; exact h.1 r, fun c ↦ h.2.1 (τ c),
    h.2.2.trans_eq (sum_congr rfl fun _ _ ↦ (Equiv.sum_comp τ _).symm)⟩

private lemma orderEmbOfFin_eq_of_eq {M : ℕ} {S₁ S₂ : Finset (Fin M)} (h : S₁ = S₂)
    (k : ℕ) (hk₁ : k < S₁.card) (hk₂ : k < S₂.card) :
    S₁.orderEmbOfFin rfl ⟨k, hk₁⟩ = S₂.orderEmbOfFin rfl ⟨k, hk₂⟩ := by subst h; rfl

private lemma colPerm_on_goodCols_shift {M n : ℕ} {S : Finset (Fin M)} (hS : S.card = n)
    (ρ : Equiv.Perm (Fin n)) (W : Fin M → Fin M → ℕ) (h : IsGoodGrid M n W)
    (hcolS : goodCols W h = S) :
    let π := Equiv.Perm.ofSubtype
      (((S.orderIsoOfFin hS).toEquiv.symm.trans ρ⁻¹).trans (S.orderIsoOfFin hS).toEquiv)
    goodCols (fun r c ↦ W r (π c)) (isGoodGrid_comp_colPerm h π) = S ∧
      extractPerm (fun r c ↦ W r (π c)) (isGoodGrid_comp_colPerm h π) = ρ * extractPerm W h := by
  intro π; set W' : Fin M → Fin M → ℕ := fun r c ↦ W r (π c); set h' := isGoodGrid_comp_colPerm h π
  let colIso : Fin n ≃o S := S.orderIsoOfFin hS
  have hrow_eq : ∀ i : Fin n, goodRowEmb W' h' i = goodRowEmb W h i := fun i ↦
    orderEmbOfFin_eq_of_eq
      (by ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, W', Equiv.sum_comp π])
      i.val _ _
  have hcolOf' : ∀ i : Fin n, goodColOf W' h' i = π.symm (goodColOf W h i) := fun i ↦ by
    have h1 : W (goodRowEmb W h i) (π (goodColOf W' h' i)) = 1 := by
      have := goodColOf_entry_eq_one W' h' i; rwa [hrow_eq i] at this
    exact π.injective (((goodGrid_row_existsUnique_one W h i).choose_spec.2 _ h1).trans
      (π.apply_symm_apply _).symm)
  have hord_eq : ∀ (U : Fin M → Fin M → ℕ) (hU : IsGoodGrid M n U) (hUS : goodCols U hU = S)
      (k : Fin n), (((goodCols U hU).orderIsoOfFin (goodCols_card U hU)) k).val = (colIso k).val :=
    fun U hU hUS k ↦
      (congrFun (orderEmbOfFin_unique (s := goodCols U hU) (h := goodCols_card U hU)
        (f := fun j : Fin n ↦ (colIso j).val)
        (fun j ↦ by rw [hUS]; exact (colIso j).2) (fun _ _ hab ↦ colIso.strictMono hab)) k).symm
  have hπ_symm_col : ∀ i : Fin n,
      π.symm (goodColOf W h i) = (colIso (ρ (extractPerm W h i))).val := fun i ↦ by
    rw [(goodColOf_eq_orderIso W h i).symm.trans (hord_eq W h hcolS (extractPerm W h i))]
    refine π.injective ?_; rw [π.apply_symm_apply]; set k : Fin n := ρ (extractPerm W h i)
    have hsub := Equiv.Perm.ofSubtype_apply_of_mem
      ((colIso.toEquiv.symm.trans ρ⁻¹).trans colIso.toEquiv) (colIso k).2
    have hmk : (⟨(colIso k).val, (colIso k).2⟩ : {x // x ∈ S}) = colIso k := Subtype.eta _ _
    have hsimp : (((colIso.toEquiv.symm.trans ρ⁻¹).trans colIso.toEquiv)
        ⟨(colIso k).val, (colIso k).2⟩).val = (colIso (extractPerm W h i)).val := by
      rw [hmk]; simp only [Equiv.trans_apply, RelIso.coe_fn_toEquiv]; simp [k]
    exact (hsub.trans hsimp).symm
  have hcols' : goodCols W' h' = S := by
    ext c; simp only [goodCols, Finset.mem_image, Finset.mem_univ, true_and]
    refine ⟨fun ⟨i, hi⟩ ↦ hi ▸ (hcolOf' i ▸ hπ_symm_col i ▸ (colIso _).2), fun hc ↦
      ⟨(extractPerm W h).symm (ρ.symm (colIso.symm ⟨c, hc⟩)), by rw [hcolOf', hπ_symm_col]; simp⟩⟩
  refine ⟨hcols', Equiv.ext fun i ↦ colIso.injective (Subtype.ext ?_)⟩
  simp only [Equiv.Perm.mul_apply]
  rw [← hord_eq W' h' hcols' (extractPerm W' h' i), goodColOf_eq_orderIso W' h' i,
    hcolOf' i, hπ_symm_col i]

private lemma measurePreserving_pi_comp_equiv {ι : Type*} [Fintype ι] {α : Type*}
    [MeasurableSpace α] (ν : Measure α) [IsProbabilityMeasure ν] (e : Equiv.Perm ι) :
    MeasurePreserving (fun (v : ι → α) (i : ι) ↦ v (e i))
      (Measure.pi fun _ : ι ↦ ν) (Measure.pi fun _ : ι ↦ ν) := by
  rw [show (fun (v : ι → α) (i : ι) ↦ v (e i)) =
      ⇑(MeasurableEquiv.piCongrLeft (fun _ : ι ↦ α) e.symm) by
    funext v i
    have h1 := MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : ι ↦ α) e.symm v (e i)
    rw [e.symm_apply_apply] at h1; exact h1.symm]
  exact measurePreserving_piCongrLeft (fun _ : ι ↦ ν) e.symm

private lemma goodCols_congr {M n : ℕ} {W₁ W₂ : Fin M → Fin M → ℕ} (heq : W₁ = W₂)
    (h₁ : IsGoodGrid M n W₁) (h₂ : IsGoodGrid M n W₂) :
    goodCols W₁ h₁ = goodCols W₂ h₂ ∧ extractPerm W₁ h₁ = extractPerm W₂ h₂ := by
  subst heq; exact ⟨rfl, rfl⟩

private lemma geom_good_extractPerm_eq_const {M n : ℕ} {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1)
    (σ₁ σ₂ : Equiv.Perm (Fin n)) :
    let μW : Measure (Fin M → Fin M → ℕ) :=
      Measure.pi fun _ : Fin M ↦ Measure.pi fun _ : Fin M ↦ geomFailureMeasure q hq0 hq1
    μW {W | ∃ h : IsGoodGrid M n W, extractPerm W h = σ₁} =
      μW {W | ∃ h : IsGoodGrid M n W, extractPerm W h = σ₂} := by
  intro μW; classical
  let τ : Equiv.Perm (Fin n) := σ₂ * σ₁⁻¹
  have hmp_col : ∀ π : Equiv.Perm (Fin M),
      MeasurePreserving (fun (W : Fin M → Fin M → ℕ) (r c : Fin M) ↦ W r (π c)) μW μW := fun π ↦ by
    have hrow := measurePreserving_pi_comp_equiv (geomFailureMeasure q hq0 hq1) π
    refine ⟨Measurable.of_discrete, (Measure.pi_eq fun t ht ↦ ?_).symm⟩
    rw [Measure.map_apply Measurable.of_discrete (MeasurableSet.univ_pi ht),
      show (fun (W : Fin M → Fin M → ℕ) (r c : Fin M) ↦ W r (π c)) ⁻¹' univ.pi t =
        univ.pi fun r : Fin M ↦ (fun (v : Fin M → ℕ) (c : Fin M) ↦ v (π c)) ⁻¹' (t r) by
          ext W; simp [Set.mem_pi], Measure.pi_pi]
    exact prod_congr rfl fun r _ ↦ by rw [← Measure.map_apply hrow.measurable (ht r), hrow.map_eq]
  let E (σ : Equiv.Perm (Fin n)) (S : {S : Finset (Fin M) // S.card = n}) :
      Set (Fin M → Fin M → ℕ) :=
    {W | ∃ h : IsGoodGrid M n W, goodCols W h = S.1 ∧ extractPerm W h = σ}
  have hunion : ∀ σ, {W | ∃ h : IsGoodGrid M n W, extractPerm W h = σ} =
      ⋃ S : {S : Finset (Fin M) // S.card = n}, E σ S := fun σ ↦ by
    ext W; simp only [Set.mem_iUnion, Set.mem_ofPred_eq, E]
    exact ⟨fun ⟨h, hσ⟩ ↦ ⟨⟨goodCols W h, goodCols_card W h⟩, h, rfl, hσ⟩,
      fun ⟨_, h, _, hσ⟩ ↦ ⟨h, hσ⟩⟩
  have hdisj : ∀ σ, Pairwise (Disjoint on E σ) := fun σ _ _ hne ↦ by
    rw [Function.onFun, Set.disjoint_left]; rintro W ⟨_, hS₁, _⟩ ⟨_, hS₂, _⟩
    exact hne (Subtype.ext (hS₁.symm.trans hS₂))
  rw [hunion σ₁, hunion σ₂, measure_iUnion (hdisj σ₁) (fun _ ↦ MeasurableSet.of_discrete),
    measure_iUnion (hdisj σ₂) (fun _ ↦ MeasurableSet.of_discrete)]
  refine tsum_congr fun S ↦ ?_
  let π := Equiv.Perm.ofSubtype
    (((S.1.orderIsoOfFin S.2).toEquiv.symm.trans τ⁻¹).trans (S.1.orderIsoOfFin S.2).toEquiv)
  have hπ_symm : π.symm = Equiv.Perm.ofSubtype
      (((S.1.orderIsoOfFin S.2).toEquiv.symm.trans (τ⁻¹)⁻¹).trans
        (S.1.orderIsoOfFin S.2).toEquiv) := by
    change π⁻¹ = _; dsimp only [π]; rw [← map_inv Equiv.Perm.ofSubtype]; congr 1
  have hpre : (fun (W : Fin M → Fin M → ℕ) (r c : Fin M) ↦ W r (π.symm c)) ⁻¹' E σ₁ S =
      E σ₂ S := by
    ext W; simp only [Set.mem_preimage, E, Set.mem_ofPred_eq]; constructor
    · rintro ⟨h', hS', hσ'⟩
      have hWeq : (fun r c ↦ W r (π.symm (π c))) = W := by ext r c; simp
      have hW : IsGoodGrid M n W := hWeq ▸ isGoodGrid_comp_colPerm h' π
      have hres := colPerm_on_goodCols_shift S.2 τ (fun r c ↦ W r (π.symm c)) h' hS'
      have hcg := goodCols_congr hWeq (isGoodGrid_comp_colPerm h' π) hW
      exact ⟨hW, hcg.1.symm.trans hres.1, by rw [← hcg.2, hres.2, hσ']; simp [τ]⟩
    · rintro ⟨hW, hSW, hσW⟩
      have hres := colPerm_on_goodCols_shift S.2 τ⁻¹ W hW hSW
      dsimp only at hres; rw [← hπ_symm] at hres
      exact ⟨isGoodGrid_comp_colPerm hW π.symm, hres.1, by rw [hres.2, hσW]; simp [τ]⟩
  rw [← hpre, ← Measure.map_apply (hmp_col π.symm).measurable MeasurableSet.of_discrete,
    (hmp_col π.symm).map_eq]

private lemma plancherel_rowLen_gt_le_geomLPP_add_bad {M n : ℕ} {q t : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q < 1) :
    let μW : Measure (Fin M → Fin M → ℕ) :=
      Measure.pi fun _ : Fin M ↦ Measure.pi fun _ : Fin M ↦ geomFailureMeasure q hq0 hq1
    ENNReal.ofReal (∑ μ : SizedYoungDiagram n,
        if t < (μ.1.rowLen 0 : ℝ) then plancherelWeight μ.1 else 0) ≤
      μW {W | ¬ IsGoodGrid M n W} + μW {W | t < (geomGridLPP W : ℝ)} := by
  intro μW; classical
  set S : Finset (Equiv.Perm (Fin n)) :=
    Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦ t < ((rskShape n σ).1.rowLen 0 : ℝ)
  have hpl : (∑ μ : SizedYoungDiagram n,
        if t < (μ.1.rowLen 0 : ℝ) then plancherelWeight μ.1 else 0) = (S.card : ℝ) / (n ! : ℝ) := by
    have hrsk := rsk_expectation_eq_plancherel n
      (fun μ : SizedYoungDiagram n ↦ if t < (μ.1.rowLen 0 : ℝ) then (1 : ℝ) else 0)
    rw [Fintype.card_perm, Fintype.card_fin] at hrsk
    rw [show (∑ μ : SizedYoungDiagram n,
          if t < (μ.1.rowLen 0 : ℝ) then plancherelWeight μ.1 else 0) =
        ∑ μ : SizedYoungDiagram n, plancherelWeight μ.1 *
          if t < (μ.1.rowLen 0 : ℝ) then (1 : ℝ) else 0 from
          sum_congr rfl fun _ _ ↦ by split_ifs <;> ring,
      ← hrsk, ← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  rw [hpl]
  let fiber (σ : Equiv.Perm (Fin n)) : Set (Fin M → Fin M → ℕ) :=
    {W | ∃ h : IsGoodGrid M n W, extractPerm W h = σ}
  have hfiber_eq : ∀ σ, μW (fiber σ) = μW (fiber 1) := fun σ ↦
    geom_good_extractPerm_eq_const hq0 hq1 σ 1
  have hdisj : Pairwise (Disjoint on fiber) := fun _ _ hne ↦ by
    rw [Function.onFun, Set.disjoint_left]; rintro W ⟨_, rfl⟩ ⟨_, h₂⟩; exact hne h₂
  have hgood_meas : μW {W | IsGoodGrid M n W} = (n ! : ℝ≥0∞) * μW (fiber 1) := by
    rw [show {W | IsGoodGrid M n W} = ⋃ σ, fiber σ by ext W; simp [fiber],
      measure_iUnion hdisj (fun _ ↦ MeasurableSet.of_discrete), tsum_fintype]
    simp_rw [hfiber_eq, sum_const, card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
  have hS_meas : μW {W | ∃ h : IsGoodGrid M n W, extractPerm W h ∈ S} =
      (S.card : ℝ≥0∞) * μW (fiber 1) := by
    rw [show {W | ∃ h : IsGoodGrid M n W, extractPerm W h ∈ S} = ⋃ σ ∈ S, fiber σ by
          ext W; simp [fiber],
      measure_biUnion_finset (fun _ _ _ _ hne ↦ hdisj hne) (fun _ _ ↦ MeasurableSet.of_discrete)]
    simp_rw [hfiber_eq, sum_const, nsmul_eq_mul]
  have hsub : {W | ∃ h : IsGoodGrid M n W, extractPerm W h ∈ S} ⊆
      {W | t < (geomGridLPP W : ℝ)} := fun W ⟨h, hσ⟩ ↦
    lt_of_lt_of_le (mem_filter.mp hσ).2
      (Nat.cast_le.mpr (rskShape_rowLen_zero_extractPerm_le_geomGridLPP W h))
  have htot : μW {W | ¬ IsGoodGrid M n W} + μW {W | IsGoodGrid M n W} = 1 := by
    change μW ({W | IsGoodGrid M n W})ᶜ + μW {W | IsGoodGrid M n W} = 1
    rw [measure_compl MeasurableSet.of_discrete (measure_ne_top _ _), measure_univ]
    exact tsub_add_cancel_of_le (prob_le_one (μ := μW))
  have hratio_le : ENNReal.ofReal ((S.card : ℝ) / (n ! : ℝ)) ≤ 1 := by
    rw [ENNReal.ofReal_le_one, div_le_one (Nat.cast_pos.mpr (Nat.factorial_pos n))]
    have hle : S.card ≤ Fintype.card (Equiv.Perm (Fin n)) := card_le_univ S
    rw [Fintype.card_perm, Fintype.card_fin] at hle; exact_mod_cast hle
  have hmul_good : ENNReal.ofReal ((S.card : ℝ) / (n ! : ℝ)) * μW {W | IsGoodGrid M n W} =
      μW {W | ∃ h : IsGoodGrid M n W, extractPerm W h ∈ S} := by
    rw [hgood_meas, hS_meas, ← mul_assoc]; congr 1
    rw [ENNReal.ofReal_div_of_pos (Nat.cast_pos.mpr (Nat.factorial_pos n)),
      ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]
    exact ENNReal.div_mul_cancel (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))
      (ENNReal.natCast_ne_top _)
  calc ENNReal.ofReal ((S.card : ℝ) / (n ! : ℝ))
      = ENNReal.ofReal ((S.card : ℝ) / (n ! : ℝ)) * μW {W | ¬ IsGoodGrid M n W} +
          ENNReal.ofReal ((S.card : ℝ) / (n ! : ℝ)) * μW {W | IsGoodGrid M n W} := by
          rw [← mul_add, htot, mul_one]
    _ ≤ μW {W | ¬ IsGoodGrid M n W} + μW {W | t < (geomGridLPP W : ℝ)} := by
          rw [hmul_good]
          exact add_le_add ((mul_le_mul_left hratio_le _).trans_eq (one_mul _)) (measure_mono hsub)

private lemma geom_row_sum_ge_two_le {M : ℕ} {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    (Measure.pi fun _ : Fin M ↦ geomFailureMeasure q hq0 hq1)
      {v : Fin M → ℕ | 2 ≤ ∑ i : Fin M, v i} ≤
      ENNReal.ofReal ((M : ℝ) * q ^ 2 + (M : ℝ) ^ 2 * q ^ 2) := by
  let μ := Measure.pi fun _ : Fin M ↦ geomFailureMeasure q hq0 hq1
  have hsingle : ∀ v : Fin M → ℕ, μ {v} =
      ENNReal.ofReal (q ^ (∑ i : Fin M, v i) * (1 - q) ^ M) := fun v ↦ by
    have hset : ({v} : Set (Fin M → ℕ)) = Set.univ.pi fun i ↦ {v i} := by
      ext u; simp [funext_iff]
    rw [hset, Measure.pi_pi]
    simp_rw [geomFailureMeasure_singleton hq0 hq1]
    rw [← ENNReal.ofReal_prod_of_nonneg (fun i _ ↦ mul_nonneg (pow_nonneg hq0 _) (by linarith)),
      prod_mul_distrib, prod_pow_eq_pow_sum, prod_const, card_univ, Fintype.card_fin]
  have h0 : μ {0} = ENNReal.ofReal ((1 - q) ^ M) := by simpa [Pi.zero_apply] using hsingle 0
  let e1 (i : Fin M) : Fin M → ℕ := fun j ↦ if j = i then 1 else 0
  have he1_sum : ∀ i : Fin M, ∑ j : Fin M, e1 i j = 1 := fun i ↦ by simp [e1]
  have he1_inj : Function.Injective e1 := fun i j hij ↦ by
    have := congrFun hij i; simp only [e1, ↓reduceIte] at this; by_contra hne; simp [hne] at this
  have hdisj : Disjoint ({0} : Set (Fin M → ℕ)) (⋃ i : Fin M, {e1 i}) := by
    rw [Set.disjoint_singleton_left, Set.mem_iUnion]
    rintro ⟨i, hi⟩; have := congrFun hi i; simp [e1] at this
  have hsub : {v : Fin M → ℕ | 2 ≤ ∑ i : Fin M, v i} ⊆ ({0} ∪ ⋃ i : Fin M, {e1 i})ᶜ := fun v hv ↦ by
    simp only [Set.mem_ofPred_eq] at hv
    simp only [Set.mem_compl_iff, Set.mem_union, Set.mem_singleton_iff, Set.mem_iUnion, not_or,
      not_exists]
    exact ⟨fun h ↦ by simp [h] at hv, fun i h ↦ by rw [h, he1_sum i] at hv; omega⟩
  have hunion : μ ({0} ∪ ⋃ i : Fin M, {e1 i}) =
      ENNReal.ofReal ((1 - q) ^ M + (M : ℝ) * q * (1 - q) ^ M) := by
    rw [measure_union hdisj MeasurableSet.of_discrete, h0,
      measure_iUnion (fun i j hne ↦ Set.disjoint_singleton.mpr fun h ↦ hne (he1_inj h))
        (fun _ ↦ MeasurableSet.of_discrete), tsum_fintype]
    simp_rw [hsingle, he1_sum, pow_one, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg M)]
    rw [← ENNReal.ofReal_add (pow_nonneg (by linarith) M) (by positivity)]; congr 1; ring
  have hineq : 1 - ((1 - q) ^ M + (M : ℝ) * q * (1 - q) ^ M) ≤
      (M : ℝ) * q ^ 2 + (M : ℝ) ^ 2 * q ^ 2 := by
    have hbern : 1 - (M : ℝ) * q ≤ (1 - q) ^ M := by
      simpa [sub_eq_add_neg, mul_neg] using one_add_mul_le_pow (show (-2 : ℝ) ≤ -q by linarith) M
    have hMq0 : 0 ≤ (M : ℝ) * q := mul_nonneg (Nat.cast_nonneg M) hq0
    have h1 := mul_le_mul_of_nonneg_right hbern (show 0 ≤ 1 + (M : ℝ) * q by linarith)
    nlinarith [sq_nonneg ((M : ℝ) * q), mul_nonneg (Nat.cast_nonneg M) (sq_nonneg q)]
  refine (measure_mono hsub).trans ?_
  rw [measure_compl MeasurableSet.of_discrete (measure_ne_top _ _), measure_univ, hunion,
    ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (by positivity)]
  exact ENNReal.ofReal_le_ofReal hineq

private lemma geom_not_isGoodGrid_le {M n : ℕ} {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hmean : (n : ℝ) < (M : ℝ) ^ 2 * (q / (1 - q))) :
    let μW : Measure (Fin M → Fin M → ℕ) :=
      Measure.pi fun _ : Fin M ↦ Measure.pi fun _ : Fin M ↦ geomFailureMeasure q hq0 hq1
    μW {W | ¬ IsGoodGrid M n W} ≤
      ENNReal.ofReal (2 * (M : ℝ) * ((M : ℝ) * q ^ 2 + (M : ℝ) ^ 2 * q ^ 2) +
        (M : ℝ) ^ 2 * (q / (1 - q) ^ 2) / ((M : ℝ) ^ 2 * (q / (1 - q)) - (n : ℝ)) ^ 2) := by
  intro μW
  have hsub : {W : Fin M → Fin M → ℕ | ¬ IsGoodGrid M n W} ⊆
      (⋃ r : Fin M, {W | 2 ≤ ∑ c : Fin M, W r c}) ∪
        ((⋃ c : Fin M, {W | 2 ≤ ∑ r : Fin M, W r c}) ∪ {W | ∑ r, ∑ c, W r c < n}) := fun W hW ↦ by
    simp only [Set.mem_ofPred_eq, IsGoodGrid, not_and_or, not_forall, not_le] at hW
    rcases hW with ⟨r, hr⟩ | ⟨c, hc⟩ | hlt
    · exact Or.inl (Set.mem_iUnion.mpr ⟨r, Nat.succ_le_of_lt hr⟩)
    · exact Or.inr (Or.inl (Set.mem_iUnion.mpr ⟨c, Nat.succ_le_of_lt hc⟩))
    · exact Or.inr (Or.inr hlt)
  let uncurry : (Fin M → Fin M → ℕ) → (Fin M × Fin M → ℕ) := fun W p ↦ W p.1 p.2
  let curry : (Fin M × Fin M → ℕ) → (Fin M → Fin M → ℕ) := fun f r c ↦ f (r, c)
  let μF : Measure (Fin M × Fin M → ℕ) :=
    Measure.pi fun _ : Fin M × Fin M ↦ geomFailureMeasure q hq0 hq1
  have huncurry : MeasurePreserving uncurry μW μF := ⟨Measurable.of_discrete,
    (Measure.pi_eq fun t ht ↦ by
      rw [Measure.map_apply Measurable.of_discrete (MeasurableSet.univ_pi ht),
        show uncurry ⁻¹' univ.pi t = univ.pi fun r ↦ univ.pi fun c ↦ t (r, c) by
          ext W; simp [uncurry, Set.mem_pi], Measure.pi_pi]
      simp_rw [Measure.pi_pi]; rw [Fintype.prod_prod_type]).symm⟩
  have hcurry : MeasurePreserving curry μF μW := ⟨Measurable.of_discrete, by
    rw [← huncurry.map_eq, Measure.map_map Measurable.of_discrete Measurable.of_discrete]
    exact Measure.map_id⟩
  have hrows : μW (⋃ r : Fin M, {W | 2 ≤ ∑ c : Fin M, W r c}) ≤
      ENNReal.ofReal ((M : ℝ) * ((M : ℝ) * q ^ 2 + (M : ℝ) ^ 2 * q ^ 2)) :=
    (measure_iUnion_le _).trans <| by
      rw [tsum_fintype]
      refine (sum_le_sum (g := fun _ ↦ ENNReal.ofReal ((M : ℝ) * q ^ 2 + (M : ℝ) ^ 2 * q ^ 2))
        fun r _ ↦ ?_).trans_eq ?_
      · have hmp := measurePreserving_eval
          (fun _ : Fin M ↦ Measure.pi fun _ : Fin M ↦ geomFailureMeasure q hq0 hq1) r
        change μW ((fun W : Fin M → Fin M → ℕ ↦ W r) ⁻¹' {v : Fin M → ℕ | 2 ≤ ∑ c : Fin M, v c}) ≤ _
        rw [← Measure.map_apply hmp.measurable MeasurableSet.of_discrete, hmp.map_eq]
        exact geom_row_sum_ge_two_le hq0 hq1
      · rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
          ENNReal.ofReal_mul (Nat.cast_nonneg M), ENNReal.ofReal_natCast]
  have hcols : μW (⋃ c : Fin M, {W | 2 ≤ ∑ r : Fin M, W r c}) ≤
      ENNReal.ofReal ((M : ℝ) * ((M : ℝ) * q ^ 2 + (M : ℝ) ^ 2 * q ^ 2)) := by
    have hmp : MeasurePreserving (fun (W : Fin M → Fin M → ℕ) (c r : Fin M) ↦ W r c) μW μW :=
      hcurry.comp ((measurePreserving_pi_comp_equiv (geomFailureMeasure q hq0 hq1)
        (Equiv.prodComm (Fin M) (Fin M))).comp huncurry)
    rw [show (⋃ c : Fin M, {W : Fin M → Fin M → ℕ | 2 ≤ ∑ r : Fin M, W r c}) =
        (fun (W : Fin M → Fin M → ℕ) (c r : Fin M) ↦ W r c) ⁻¹'
          ⋃ r : Fin M, {W | 2 ≤ ∑ c : Fin M, W r c} by ext W; simp,
      ← Measure.map_apply hmp.measurable MeasurableSet.of_discrete, hmp.map_eq]; exact hrows
  have htot_bd : μW {W | ∑ r : Fin M, ∑ c : Fin M, W r c < n} ≤
      ENNReal.ofReal ((M : ℝ) ^ 2 * (q / (1 - q) ^ 2) /
        ((M : ℝ) ^ 2 * (q / (1 - q)) - (n : ℝ)) ^ 2) := by
    set δ := (M : ℝ) ^ 2 * (q / (1 - q)) - (n : ℝ)
    have htail := geom_sum_tail_bound (ι := Fin M × Fin M) hq0 hq1 (sub_pos.mpr hmean)
    rw [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, ← sq] at htail
    have hsubT : {W : Fin M → Fin M → ℕ | ∑ r : Fin M, ∑ c : Fin M, W r c < n} ⊆
        uncurry ⁻¹' {v | δ ≤ |(∑ p : Fin M × Fin M, (v p : ℝ)) - (M : ℝ) ^ 2 * (q / (1 - q))|} :=
      fun W hW ↦ by
        simp only [Set.mem_preimage, Set.mem_ofPred_eq, uncurry]
        have hsum : (∑ p : Fin M × Fin M, (W p.1 p.2 : ℝ)) =
            ((∑ r : Fin M, ∑ c : Fin M, W r c : ℕ) : ℝ) := by
          rw [Fintype.sum_prod_type]; push_cast; rfl
        have hlt : ((∑ r : Fin M, ∑ c : Fin M, W r c : ℕ) : ℝ) < (n : ℝ) := Nat.cast_lt.mpr hW
        rw [hsum, abs_of_neg (by linarith)]; linarith
    exact (measure_mono hsubT).trans <| by
      rw [← Measure.map_apply huncurry.measurable MeasurableSet.of_discrete, huncurry.map_eq]
      exact htail
  refine ((measure_mono hsub).trans ((measure_union_le _ _).trans
    (add_le_add_right (measure_union_le _ _) _))).trans ?_
  refine (add_le_add hrows (add_le_add hcols htot_bd)).trans_eq ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring

private lemma plancherel_rowLen_gt_le_const_div_sqrt_aux {ε η nR MR q r : ℝ}
    (hε : 0 < ε) (hη0 : 0 < η) (hη1 : η ≤ 1 / 2) (hηε : η ≤ ε / 4)
    (hn1 : 1 ≤ nR) (hMR : MR = nR ^ 3) (hq_eq : q = (1 + η) / nR ^ 5)
    (hq_half : q ≤ 1 / 2) (hr_eq : r = Real.sqrt (1 + η) * Real.sqrt nR / MR)
    (hr_half : r ≤ 1 / 2) (hr_eps : 4 * Real.sqrt (1 + η) * r ≤ ε / 4) :
    2 * MR * (r / (1 - r)) + (ε / 2) * Real.sqrt nR ≤ (2 + ε) * Real.sqrt nR ∧
    nR < MR ^ 2 * (q / (1 - q)) ∧
    2 * MR * (MR * q ^ 2 + MR ^ 2 * q ^ 2) +
      MR ^ 2 * (q / (1 - q) ^ 2) / (MR ^ 2 * (q / (1 - q)) - nR) ^ 2 +
      8 * MR * (r / (1 - r) ^ 2) / ((ε / 2) * Real.sqrt nR) ^ 2 ≤
      (16 + 8 / η ^ 2 + 256 / ε ^ 2) / Real.sqrt nR := by
  have hn_pos : 0 < nR := by linarith
  have hsn_pos : 0 < Real.sqrt nR := Real.sqrt_pos.mpr hn_pos
  have hM_pos : 0 < MR := by rw [hMR]; positivity
  have hq0 : 0 < q := by rw [hq_eq]; positivity
  have hr0 : 0 ≤ r := by rw [hr_eq]; positivity
  have hMr : MR * r = Real.sqrt (1 + η) * Real.sqrt nR := by rw [hr_eq]; field_simp
  have hM2q : MR ^ 2 * q = (1 + η) * nR := by rw [hq_eq, hMR]; field_simp
  have hmean_lpp : 2 * MR * (r / (1 - r)) + (ε / 2) * Real.sqrt nR ≤ (2 + ε) * Real.sqrt nR := by
    have hsqrt_le : Real.sqrt (1 + η) ≤ 1 + η / 2 := by
      rw [Real.sqrt_le_left (by positivity)]; nlinarith
    have h1r_inv : 1 / (1 - r) ≤ 1 + 2 * r := by rw [div_le_iff₀ (by linarith)]; nlinarith
    have hterm : 2 * MR * (r / (1 - r)) ≤ 2 * Real.sqrt (1 + η) * Real.sqrt nR * (1 + 2 * r) := by
      calc 2 * MR * (r / (1 - r)) = 2 * (MR * r) * (1 / (1 - r)) := by ring
        _ = 2 * Real.sqrt (1 + η) * Real.sqrt nR * (1 / (1 - r)) := by rw [hMr]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left h1r_inv (by positivity)
    have hcoeff : 2 * Real.sqrt (1 + η) + 4 * Real.sqrt (1 + η) * r + ε / 2 ≤ 2 + ε := by linarith
    have hexpand : 2 * Real.sqrt (1 + η) * Real.sqrt nR * (1 + 2 * r) + (ε / 2) * Real.sqrt nR =
        (2 * Real.sqrt (1 + η) + 4 * Real.sqrt (1 + η) * r + ε / 2) * Real.sqrt nR := by ring
    exact (by linarith [hterm, hexpand] :
      2 * MR * (r / (1 - r)) + (ε / 2) * Real.sqrt nR ≤
        (2 * Real.sqrt (1 + η) + 4 * Real.sqrt (1 + η) * r + ε / 2) * Real.sqrt nR).trans
      (mul_le_mul_of_nonneg_right hcoeff hsn_pos.le)
  have hmean_sum : nR < MR ^ 2 * (q / (1 - q)) := by
    rw [← mul_div_assoc, hM2q, lt_div_iff₀ (by linarith)]; nlinarith
  have hn_inv : 1 / nR ≤ 1 / Real.sqrt nR :=
    one_div_le_one_div_of_le hsn_pos (by rw [Real.sqrt_le_left hn_pos.le]; nlinarith)
  have hterm1 : 2 * MR * (MR * q ^ 2 + MR ^ 2 * q ^ 2) ≤ 16 / Real.sqrt nR := by
    have hM1 : 1 ≤ MR := by rw [hMR]; exact one_le_pow₀ hn1
    have hMle : MR ≤ MR ^ 2 := by nlinarith
    have h1 : 2 * MR * (MR * q ^ 2 + MR ^ 2 * q ^ 2) ≤ 4 * MR ^ 3 * q ^ 2 := by
      have : 0 ≤ 2 * MR * q ^ 2 * (MR ^ 2 - MR) := mul_nonneg (by positivity) (sub_nonneg.mpr hMle)
      linarith
    have h2 : 4 * MR ^ 3 * q ^ 2 = 4 * (1 + η) ^ 2 / nR := by rw [hq_eq, hMR]; field_simp
    calc 2 * MR * (MR * q ^ 2 + MR ^ 2 * q ^ 2) ≤ 4 * (1 + η) ^ 2 / nR := h2 ▸ h1
      _ ≤ 16 / nR := div_le_div_of_nonneg_right (by nlinarith) hn_pos.le
      _ = 16 * (1 / nR) := by ring
      _ ≤ 16 * (1 / Real.sqrt nR) := mul_le_mul_of_nonneg_left hn_inv (by norm_num)
      _ = 16 / Real.sqrt nR := by ring
  have hterm2 : MR ^ 2 * (q / (1 - q) ^ 2) / (MR ^ 2 * (q / (1 - q)) - nR) ^ 2 ≤
      (8 / η ^ 2) / Real.sqrt nR := by
    have hq_div : q ≤ q / (1 - q) := by rw [le_div_iff₀ (by linarith)]; nlinarith
    have hge1 : (1 + η) * nR ≤ MR ^ 2 * (q / (1 - q)) :=
      hM2q ▸ mul_le_mul_of_nonneg_left hq_div (sq_nonneg _)
    have hden_ge : η * nR ≤ MR ^ 2 * (q / (1 - q)) - nR := by linarith
    have hnum_le : MR ^ 2 * (q / (1 - q) ^ 2) ≤ 8 * nR := by
      rw [← mul_div_assoc, hM2q, div_le_iff₀ (pow_pos (by linarith : 0 < 1 - q) 2)]
      nlinarith [sq_nonneg (1 - q - 1 / 2)]
    calc MR ^ 2 * (q / (1 - q) ^ 2) / (MR ^ 2 * (q / (1 - q)) - nR) ^ 2
        ≤ (8 * nR) / (η * nR) ^ 2 := div_le_div₀ (by positivity) hnum_le (by positivity)
            (pow_le_pow_left₀ (by positivity) hden_ge 2)
      _ = (8 / η ^ 2) * (1 / nR) := by field_simp
      _ ≤ (8 / η ^ 2) * (1 / Real.sqrt nR) := mul_le_mul_of_nonneg_left hn_inv (by positivity)
      _ = (8 / η ^ 2) / Real.sqrt nR := by ring
  have hterm3 : 8 * MR * (r / (1 - r) ^ 2) / ((ε / 2) * Real.sqrt nR) ^ 2 ≤
      (256 / ε ^ 2) / Real.sqrt nR := by
    have hsqrt2 : Real.sqrt (1 + η) ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; linarith
    have hnum : 8 * MR * (r / (1 - r) ^ 2) ≤ 64 * Real.sqrt nR := by
      rw [show 8 * MR * (r / (1 - r) ^ 2) = 8 * (MR * r) / (1 - r) ^ 2 by ring,
        hMr, div_le_iff₀ (pow_pos (by linarith : 0 < 1 - r) 2)]
      nlinarith [sq_nonneg (1 - r - 1 / 2)]
    calc 8 * MR * (r / (1 - r) ^ 2) / ((ε / 2) * Real.sqrt nR) ^ 2
        ≤ (64 * Real.sqrt nR) / ((ε / 2) * Real.sqrt nR) ^ 2 :=
          div_le_div_of_nonneg_right hnum (by positivity)
      _ = (256 / ε ^ 2) / Real.sqrt nR := by field_simp; ring
  refine ⟨hmean_lpp, hmean_sum, ?_⟩
  have hC : (16 + 8 / η ^ 2 + 256 / ε ^ 2) / Real.sqrt nR =
      16 / Real.sqrt nR + (8 / η ^ 2) / Real.sqrt nR + (256 / ε ^ 2) / Real.sqrt nR := by ring
  linarith

/-- **Vershik–Kerov–Logan–Shepp / Hammersley upper tail bound for the first row**:
for every `ε > 0`, the Plancherel probability that `μ.rowLen 0 > (2 + ε) * √n` tends to `0` as
`n → ∞`. -/
theorem tendsto_plancherelWeight_rowLen_gt_zero {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦ ∑ μ : SizedYoungDiagram n,
        if (2 + ε) * Real.sqrt n < (μ.1.rowLen 0 : ℝ) then plancherelWeight μ.1 else 0)
      atTop (𝓝 0) := by
  set η : ℝ := min (ε / 4) (1 / 2); have hη0 : 0 < η := lt_min (by positivity) (by norm_num)
  have hnonneg : ∀ n : ℕ, 0 ≤ ∑ μ : SizedYoungDiagram n,
      if (2 + ε) * Real.sqrt n < (μ.1.rowLen 0 : ℝ) then plancherelWeight μ.1 else 0 := fun n ↦
    sum_nonneg fun μ _ ↦ by split_ifs; exacts [plancherelWeight_nonneg μ.1, le_rfl]
  set C : ℝ := 16 + 8 / η ^ 2 + 256 / ε ^ 2
  have hC_tendsto : Tendsto (fun n : ℕ ↦ C / Real.sqrt n) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp
      (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)).const_mul C
  refine squeeze_zero' (Eventually.of_forall hnonneg) ?_ hC_tendsto
  have ht1 : Tendsto (fun n : ℕ ↦ (1 + η) / (n : ℝ) ^ 5) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp
      ((tendsto_pow_atTop (by norm_num : 5 ≠ 0)).comp
        tendsto_natCast_atTop_atTop)).const_mul (1 + η)
  have ht2 : Tendsto (fun n : ℕ ↦ Real.sqrt ((1 + η) / (n : ℝ) ^ 5)) atTop (𝓝 0) := by
    simpa only [Real.sqrt_zero, Function.comp_def] using (Real.continuous_sqrt.tendsto 0).comp ht1
  have ht3 : Tendsto (fun n : ℕ ↦
      4 * Real.sqrt (1 + η) * Real.sqrt ((1 + η) / (n : ℝ) ^ 5)) atTop (𝓝 0) := by
    simpa only [mul_zero] using ht2.const_mul (4 * Real.sqrt (1 + η))
  filter_upwards [eventually_ge_atTop 1, (tendsto_order.mp ht1).2 (1 / 2) (by norm_num),
    (tendsto_order.mp ht2).2 (1 / 2) (by norm_num),
    (tendsto_order.mp ht3).2 (ε / 4) (by positivity)] with n hn1 hq_half hr_half hr_eps
  set M : ℕ := n ^ 3; have hM_cast : (M : ℝ) = (n : ℝ) ^ 3 := by simp [M]
  set q : ℝ := (1 + η) / (n : ℝ) ^ 5
  have hq0 : 0 < q := by dsimp only [q]; positivity
  have hq1 : q < 1 := by linarith
  have hr_eq : Real.sqrt q = Real.sqrt (1 + η) * Real.sqrt n / (M : ℝ) := by
    rw [show q = (1 + η) * (n : ℝ) / (M : ℝ) ^ 2 by
      dsimp only [q]; rw [hM_cast]; field_simp [show (n : ℝ) ≠ 0 by positivity],
      Real.sqrt_div (by positivity), Real.sqrt_mul (by positivity),
      Real.sqrt_sq (Nat.cast_nonneg M)]
  obtain ⟨hmean_lpp, hmean_sum, hbd⟩ := plancherel_rowLen_gt_le_const_div_sqrt_aux hε hη0
    (min_le_right _ _) (min_le_left _ _) (Nat.one_le_cast.mpr hn1) hM_cast rfl hq_half.le hr_eq
    hr_half.le hr_eps.le
  have hcomb := (plancherel_rowLen_gt_le_geomLPP_add_bad (M := M) (n := n)
    (t := (2 + ε) * Real.sqrt n) hq0.le hq1).trans
    ((add_le_add (geom_not_isGoodGrid_le (M := M) (n := n) hq0.le hq1 hmean_sum)
      ((measure_mono fun _ hW ↦ (hmean_lpp.trans_lt hW).le).trans
        (geomLPP_upper_tail_bound (M := M) hq0 hq1 (by positivity)))).trans_eq
      (ENNReal.ofReal_add (by positivity) (by positivity)).symm)
  exact ((ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hcomb).trans hbd

/-- **Vershik–Kerov–Logan–Shepp / Hammersley upper tail bound for the number of rows**:
for every `ε > 0`, the Plancherel probability that `μ.colLen 0 > (2 + ε) * √n` tends to `0` as
`n → ∞`. -/
theorem tendsto_plancherelWeight_colLen_gt_zero {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦ ∑ μ : SizedYoungDiagram n,
        if (2 + ε) * Real.sqrt n < (μ.1.colLen 0 : ℝ) then plancherelWeight μ.1 else 0)
      atTop (𝓝 0) := by
  refine (tendsto_plancherelWeight_rowLen_gt_zero hε).congr fun n ↦ ?_
  let e : SizedYoungDiagram n ≃ SizedYoungDiagram n :=
    { toFun := fun μ ↦ ⟨μ.1.transpose, (card_transpose μ.1).trans μ.2⟩
      invFun := fun μ ↦ ⟨μ.1.transpose, (card_transpose μ.1).trans μ.2⟩
      left_inv := fun μ ↦ Subtype.ext (transpose_transpose μ.1)
      right_inv := fun μ ↦ Subtype.ext (transpose_transpose μ.1) }
  exact (Fintype.sum_equiv e _ _ fun μ ↦ by
    simp only [e, Equiv.coe_fn_mk, rowLen_transpose, plancherelWeight_transpose]).symm

/-- **Plancherel concentration on diagrams with `≤ (2 + ε) √n` rows**. -/
theorem eventually_sum_plancherelWeight_colLen_le {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, (3 / 4 : ℝ) ≤
      ∑ μ : SizedYoungDiagram n,
        if (μ.1.colLen 0 : ℝ) ≤ (2 + ε) * Real.sqrt n then plancherelWeight μ.1 else 0 := by
  filter_upwards [(tendsto_order.mp (tendsto_plancherelWeight_colLen_gt_zero hε)).2
    (1 / 4) (by norm_num)] with n hn
  have hsplit : (∑ μ : SizedYoungDiagram n,
        if (μ.1.colLen 0 : ℝ) ≤ (2 + ε) * Real.sqrt n then plancherelWeight μ.1 else 0) +
      (∑ μ : SizedYoungDiagram n,
        if (2 + ε) * Real.sqrt n < (μ.1.colLen 0 : ℝ) then plancherelWeight μ.1 else 0) = 1 := by
    rw [← sum_add_distrib, ← sum_plancherelWeight_sized n]; refine sum_congr rfl fun μ _ ↦ ?_
    by_cases h : (μ.1.colLen 0 : ℝ) ≤ (2 + ε) * Real.sqrt n
    · rw [ite_eq_left h, ite_eq_right (not_lt.mpr h), add_zero]
    · rw [ite_eq_right h, ite_eq_left (lt_of_not_ge h), zero_add]
  linarith
end LISCoupling
end YoungDiagram

/-! ### Part 3: Elementary Hardy–Ramanujan Partition Upper Bound -/
namespace Nat.Partition
/-- **Elementary Hardy–Ramanujan upper bound**: `Fintype.card n.Partition ≤ exp(3 √n)`. -/
theorem card_le_exp_three_mul_sqrt (n : ℕ) :
    (Fintype.card n.Partition : ℝ) ≤ Real.exp (3 * Real.sqrt n) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [Fintype.card_unique]
  set s : ℝ := Real.sqrt n; have hs_pos : 0 < s := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
  have hs_sq : s ^ 2 = (n : ℝ) := Real.sq_sqrt (Nat.cast_nonneg n)
  set x : ℝ := 1 / s; have hx_pos : 0 < x := one_div_pos.mpr hs_pos
  set q : ℝ := Real.exp (-x); have hq_pos : 0 < q := Real.exp_pos _
  have hq_lt1 : q < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hx_pos)
  have hq_abs : |q| < 1 := by rwa [abs_of_pos hq_pos]
  have hsumm : Summable (fun m : ℕ ↦ (Fintype.card m.Partition : ℝ) * q ^ m) := by
    simpa only [Combinatorics.weightedPartitionCount_const_one] using
      Combinatorics.summable_real_weightedPartitionCount_mul_pow
        Combinatorics.hasPolyWeightGrowth_const_one hq_abs
  have hle_tsum : (Fintype.card n.Partition : ℝ) * q ^ n ≤ ∏' k : ℕ, (1 - q ^ (k + 1))⁻¹ := by
    rw [← Combinatorics.tsum_real_card_partition_eq_tprod hq_abs]
    exact hsumm.le_tsum n (fun _ _ ↦ by positivity)
  have hfin_prod : ∀ F : Finset ℕ,
      ∏ k ∈ F, (1 - q ^ (k + 1))⁻¹ ≤ Real.exp (Real.pi ^ 2 / (6 * x)) := fun F ↦ by
    have hlog_eq : ∏ k ∈ F, (1 - q ^ (k + 1))⁻¹ =
        Real.exp (∑ k ∈ F, (-Real.log (1 - q ^ (k + 1)))) := by
      rw [Real.exp_sum]; exact prod_congr rfl fun k _ ↦ by
        rw [Real.exp_neg, Real.exp_log (sub_pos.mpr (pow_lt_one₀ hq_pos.le hq_lt1
          (Nat.succ_ne_zero k)))]
    rw [hlog_eq]; apply Real.exp_le_exp.mpr
    have hsum_F : HasSum (fun j : ℕ ↦ ∑ k ∈ F, (q ^ (k + 1)) ^ (j + 1) / ((j + 1 : ℕ) : ℝ))
        (∑ k ∈ F, (-Real.log (1 - q ^ (k + 1)))) := hasSum_sum fun k _ ↦ by
      have hqk : |q ^ (k + 1)| < 1 := by
        rw [abs_of_pos (pow_pos hq_pos _)]; exact pow_lt_one₀ hq_pos.le hq_lt1 (Nat.succ_ne_zero k)
      simpa only [Nat.cast_add, Nat.cast_one] using Real.hasSum_pow_div_log_of_abs_lt_one hqk
    have hdom : ∀ j : ℕ, ∑ k ∈ F, (q ^ (k + 1)) ^ (j + 1) / ((j + 1 : ℕ) : ℝ) ≤
          (1 / x) * (1 / ((j + 1 : ℕ) : ℝ) ^ 2) := fun j ↦ by
      rw [← sum_div]
      have hqj1 : q ^ (j + 1) < 1 := pow_lt_one₀ hq_pos.le hq_lt1 (Nat.succ_ne_zero j)
      have hgeom : ∑ k ∈ F, (q ^ (k + 1)) ^ (j + 1) ≤ q ^ (j + 1) / (1 - q ^ (j + 1)) := by
        have hsum_g : HasSum (fun k : ℕ ↦ (q ^ (j + 1)) ^ (k + 1))
            (q ^ (j + 1) / (1 - q ^ (j + 1))) := by
          have h1 := (hasSum_geometric_of_lt_one (pow_nonneg hq_pos.le _) hqj1).mul_left
            (q ^ (j + 1))
          rw [show (fun k : ℕ ↦ q ^ (j + 1) * (q ^ (j + 1)) ^ k) = fun k ↦ (q ^ (j + 1)) ^ (k + 1)
            from funext fun k ↦ by rw [pow_succ _ k, mul_comm], ← div_eq_mul_inv] at h1; exact h1
        rw [show ∑ k ∈ F, (q ^ (k + 1)) ^ (j + 1) = ∑ k ∈ F, (q ^ (j + 1)) ^ (k + 1) from
          sum_congr rfl fun _ _ ↦ by rw [← pow_mul, ← pow_mul, mul_comm]]
        exact sum_le_hasSum F (fun _ _ ↦ by positivity) hsum_g
      have hq_exp : q ^ (j + 1) / (1 - q ^ (j + 1)) ≤ 1 / (((j + 1 : ℕ) : ℝ) * x) := by
        have hle_exp := Real.add_one_le_exp (((j + 1 : ℕ) : ℝ) * x)
        have he_pos : 0 < Real.exp (((j + 1 : ℕ) : ℝ) * x) := Real.exp_pos _
        rw [div_le_div_iff₀ (sub_pos.mpr hqj1) (by positivity), one_mul,
          show q ^ (j + 1) = Real.exp (-(((j + 1 : ℕ) : ℝ) * x)) by
            dsimp only [q]; rw [← Real.exp_nat_mul]; congr 1; ring, Real.exp_neg,
          ← mul_le_mul_iff_right₀ he_pos, mul_sub, mul_one, ← mul_assoc,
          mul_inv_cancel₀ he_pos.ne', one_mul]; linarith
      calc (∑ k ∈ F, (q ^ (k + 1)) ^ (j + 1)) / ((j + 1 : ℕ) : ℝ)
          ≤ (1 / (((j + 1 : ℕ) : ℝ) * x)) / ((j + 1 : ℕ) : ℝ) :=
            div_le_div_of_nonneg_right (hgeom.trans hq_exp) (by positivity)
        _ = (1 / x) * (1 / ((j + 1 : ℕ) : ℝ) ^ 2) := by field_simp
    have hzeta : HasSum (fun j : ℕ ↦ (1 / x) * (1 / ((j + 1 : ℕ) : ℝ) ^ 2))
        (Real.pi ^ 2 / (6 * x)) := by
      have h0 : HasSum (fun j : ℕ ↦ (1 : ℝ) / ((j + 1 : ℕ) : ℝ) ^ 2) (Real.pi ^ 2 / 6) := by
        simpa [sum_range_one] using (hasSum_nat_add_iff' 1).mpr hasSum_zeta_two
      convert h0.mul_left (1 / x) using 1; ring
    exact hasSum_le hdom hsum_F hzeta
  have htprod_le : ∏' k : ℕ, (1 - q ^ (k + 1))⁻¹ ≤ Real.exp (Real.pi ^ 2 / (6 * x)) :=
    tprod_le_of_prod_le' (Real.one_le_exp (by positivity)) hfin_prod
  have hqn_eq : (q ^ n)⁻¹ = Real.exp s := by
    dsimp only [q, x]; rw [← Real.exp_nat_mul, ← Real.exp_neg]; congr 1
    have : (n : ℝ) * (1 / s) = s := by rw [← hs_sq]; field_simp [hs_pos.ne']
    linarith
  have hpi_bd : 1 + Real.pi ^ 2 / 6 ≤ 3 := by nlinarith [Real.pi_lt_d2, Real.pi_pos]
  calc (Fintype.card n.Partition : ℝ)
      = ((Fintype.card n.Partition : ℝ) * q ^ n) * (q ^ n)⁻¹ := by
          rw [mul_assoc, mul_inv_cancel₀ (pow_pos hq_pos n).ne', mul_one]
    _ ≤ Real.exp (Real.pi ^ 2 / (6 * x)) * Real.exp s := by
          rw [← hqn_eq]; exact mul_le_mul_of_nonneg_right (hle_tsum.trans htprod_le) (by positivity)
    _ = Real.exp ((1 + Real.pi ^ 2 / 6) * s) := by
          rw [← Real.exp_add]; congr 1; dsimp only [x]; field_simp [hs_pos.ne']; ring
    _ ≤ Real.exp (3 * s) := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hpi_bd hs_pos.le)

end Nat.Partition

/-! ### Part 4: Restricted-Row Stanley Lower Bound on Kronecker Coefficients -/

namespace SymmetricGroup
open TauCeti

private lemma sum_spechtKroneckerCoeff_mul_standardCount {n : ℕ} (lam μ : n.Partition) :
    ∑ ν : n.Partition,
      spechtKroneckerCoeff lam μ ν * standardCount (YoungDiagram.ofPartition ν) =
    standardCount (YoungDiagram.ofPartition lam) *
      standardCount (YoungDiagram.ofPartition μ) := by
  have hchar := spechtChar_mul_spechtChar_eq_sum_spechtKroneckerCoeff lam μ 1
  simp only [spechtChar_one] at hchar
  have hdim : ∀ κ : n.Partition,
      Module.finrank ℚ (spechtModule (R := ℚ) κ) = standardCount (YoungDiagram.ofPartition κ) :=
    fun κ ↦ finrank_spechtModule κ
  simp_rw [hdim] at hchar; exact_mod_cast hchar.symm

/-- **Weighted triple-sum Kronecker identity**:
$\sum_{\lambda, \mu, \nu \vdash n} g_{\lambda, \mu, \nu}\, f^\lambda f^\mu f^\nu = (n!)^2$. -/
theorem sum_spechtKroneckerCoeff_mul_standardCount_eq_factorial_sq (n : ℕ) :
    ∑ lam : n.Partition, ∑ μ : n.Partition, ∑ ν : n.Partition,
      spechtKroneckerCoeff lam μ ν *
        standardCount (YoungDiagram.ofPartition lam) *
        standardCount (YoungDiagram.ofPartition μ) *
        standardCount (YoungDiagram.ofPartition ν) = (n !) ^ 2 := by
  have hstep : ∀ lam μ : n.Partition,
      (∑ ν : n.Partition,
        spechtKroneckerCoeff lam μ ν * standardCount (YoungDiagram.ofPartition lam) *
          standardCount (YoungDiagram.ofPartition μ) * standardCount (YoungDiagram.ofPartition ν)) =
      standardCount (YoungDiagram.ofPartition lam) ^ 2 *
        standardCount (YoungDiagram.ofPartition μ) ^ 2 := fun lam μ ↦ by
    calc _ = (standardCount (YoungDiagram.ofPartition lam) *
            standardCount (YoungDiagram.ofPartition μ)) *
          ∑ ν : n.Partition,
            spechtKroneckerCoeff lam μ ν * standardCount (YoungDiagram.ofPartition ν) := by
          rw [mul_sum]; exact sum_congr rfl fun _ _ ↦ by ring
      _ = _ := by rw [sum_spechtKroneckerCoeff_mul_standardCount lam μ]; ring
  simp_rw [hstep, ← mul_sum, ← sum_mul, sum_sq_standardCount n, sq]

/-- **Restricted-row tail-subtraction lower bound**:
letting $p = \sum_{\lambda \vdash n,\, \ell(\lambda) \le k} (f^\lambda)^2 / n!$ be the Plancherel
mass on partitions with at most $k$ parts, we have
$\sum_{\ell(\lambda), \ell(\mu), \ell(\nu) \le k} g_{\lambda, \mu, \nu} f^\lambda f^\mu f^\nu
\ge (n!)^2 (p^2 + p - 1)$. -/
theorem sum_spechtKroneckerCoeff_restricted_ge (n k : ℕ) :
    let p : ℝ := ∑ lam : n.Partition,
      if lam.parts.card ≤ k then
        (standardCount (YoungDiagram.ofPartition lam) : ℝ) ^ 2 / (n ! : ℝ)
      else 0
    ((n ! : ℝ) ^ 2) * (p ^ 2 + p - 1) ≤
      ∑ lam : n.Partition, ∑ μ : n.Partition, ∑ ν : n.Partition,
        if lam.parts.card ≤ k ∧ μ.parts.card ≤ k ∧ ν.parts.card ≤ k then
          (spechtKroneckerCoeff lam μ ν : ℝ) *
            (standardCount (YoungDiagram.ofPartition lam) : ℝ) *
            (standardCount (YoungDiagram.ofPartition μ) : ℝ) *
            (standardCount (YoungDiagram.ofPartition ν) : ℝ)
        else 0 := by
  intro p; let f : n.Partition → ℝ := fun lam ↦ (standardCount (YoungDiagram.ofPartition lam) : ℝ)
  have hf_sum : ∑ lam : n.Partition, f lam ^ 2 = (n ! : ℝ) := by
    dsimp only [f]; exact_mod_cast sum_sq_standardCount n
  have hinner : ∀ lam μ : n.Partition,
      ∑ ν : n.Partition, (spechtKroneckerCoeff lam μ ν : ℝ) * f ν = f lam * f μ := fun lam μ ↦ by
    dsimp only [f]; exact_mod_cast sum_spechtKroneckerCoeff_mul_standardCount lam μ
  let A : Finset n.Partition := Finset.univ.filter fun lam : n.Partition ↦ lam.parts.card ≤ k
  have hp_eq : p * (n ! : ℝ) = ∑ lam ∈ A, f lam ^ 2 := by
    dsimp only [p, A, f]; rw [sum_filter, sum_mul]
    refine sum_congr rfl fun lam _ ↦ ?_; split_ifs
    · exact div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))
    · exact zero_mul _
  have hAc_eq : (1 - p) * (n ! : ℝ) = ∑ lam ∈ Aᶜ, f lam ^ 2 := by
    linarith [hp_eq, (sum_add_sum_compl A (fun lam ↦ f lam ^ 2)).trans hf_sum]
  have hAA_all : ∑ lam ∈ A, ∑ μ ∈ A, ∑ ν : n.Partition,
      (spechtKroneckerCoeff lam μ ν : ℝ) * f lam * f μ * f ν = p ^ 2 * (n ! : ℝ) ^ 2 := by
    have h1 : ∀ lam μ : n.Partition, ∑ ν : n.Partition,
        (spechtKroneckerCoeff lam μ ν : ℝ) * f lam * f μ * f ν = f lam ^ 2 * f μ ^ 2 :=
      fun lam μ ↦ by
        calc _ = (f lam * f μ) * ∑ ν : n.Partition, (spechtKroneckerCoeff lam μ ν : ℝ) * f ν := by
              rw [mul_sum]; exact sum_congr rfl fun _ _ ↦ by ring
          _ = _ := by rw [hinner lam μ]; ring
    simp_rw [h1, ← mul_sum, ← sum_mul, ← hp_eq]; ring
  have hAA_compl : ∑ lam ∈ A, ∑ μ ∈ A, ∑ ν ∈ Aᶜ,
      (spechtKroneckerCoeff lam μ ν : ℝ) * f lam * f μ * f ν ≤ (1 - p) * (n ! : ℝ) ^ 2 := by
    have hnn : ∀ lam μ ν, 0 ≤ (spechtKroneckerCoeff lam μ ν : ℝ) * f lam * f μ * f ν :=
      fun _ _ _ ↦ by dsimp only [f]; positivity
    refine ((sum_le_univ_sum_of_nonneg fun lam ↦ sum_nonneg fun μ _ ↦
        sum_nonneg fun ν _ ↦ hnn lam μ ν).trans (sum_le_sum fun lam _ ↦
        sum_le_univ_sum_of_nonneg fun μ ↦ sum_nonneg fun ν _ ↦ hnn lam μ ν)).trans_eq ?_
    calc ∑ lam : n.Partition, ∑ μ : n.Partition, ∑ ν ∈ Aᶜ,
          (spechtKroneckerCoeff lam μ ν : ℝ) * f lam * f μ * f ν
        = ∑ ν ∈ Aᶜ, ∑ lam : n.Partition, ∑ μ : n.Partition,
            (spechtKroneckerCoeff lam μ ν : ℝ) * f lam * f μ * f ν := by
          rw [sum_congr rfl fun _ _ ↦ sum_comm, sum_comm]
      _ = ∑ ν ∈ Aᶜ, ∑ lam : n.Partition, (f ν * f lam) *
            ∑ μ : n.Partition, (spechtKroneckerCoeff ν lam μ : ℝ) * f μ :=
          sum_congr rfl fun ν _ ↦ sum_congr rfl fun lam _ ↦ by
            rw [mul_sum]; exact sum_congr rfl fun μ _ ↦ by
              rw [spechtKroneckerCoeff_rotate_right lam μ ν]; ring
      _ = ∑ ν ∈ Aᶜ, ∑ lam : n.Partition, f ν ^ 2 * f lam ^ 2 :=
          sum_congr rfl fun ν _ ↦ sum_congr rfl fun lam _ ↦ by rw [hinner ν lam]; ring
      _ = (1 - p) * (n ! : ℝ) ^ 2 := by simp_rw [← mul_sum, ← sum_mul, ← hAc_eq, hf_sum]; ring
  have hsplit : (∑ lam ∈ A, ∑ μ ∈ A, ∑ ν ∈ A,
        (spechtKroneckerCoeff lam μ ν : ℝ) * f lam * f μ * f ν) +
      (∑ lam ∈ A, ∑ μ ∈ A, ∑ ν ∈ Aᶜ,
        (spechtKroneckerCoeff lam μ ν : ℝ) * f lam * f μ * f ν) = p ^ 2 * (n ! : ℝ) ^ 2 := by
    rw [← hAA_all, ← sum_add_distrib]
    exact sum_congr rfl fun _ _ ↦ by
      rw [← sum_add_distrib]; exact sum_congr rfl fun _ _ ↦ sum_add_sum_compl A _
  have hAAA_eq : (∑ lam : n.Partition, ∑ μ : n.Partition, ∑ ν : n.Partition,
        if lam.parts.card ≤ k ∧ μ.parts.card ≤ k ∧ ν.parts.card ≤ k then
          (spechtKroneckerCoeff lam μ ν : ℝ) * f lam * f μ * f ν
        else 0) =
      ∑ lam ∈ A, ∑ μ ∈ A, ∑ ν ∈ A, (spechtKroneckerCoeff lam μ ν : ℝ) * f lam * f μ * f ν := by
    simp only [A, sum_filter]; refine sum_congr rfl fun lam _ ↦ ?_
    by_cases h1 : lam.parts.card ≤ k
    · rw [ite_eq_left h1]; refine sum_congr rfl fun μ _ ↦ ?_
      by_cases h2 : μ.parts.card ≤ k
      · rw [ite_eq_left h2]; refine sum_congr rfl fun ν _ ↦ ?_
        by_cases h3 : ν.parts.card ≤ k <;> simp [h1, h2, h3]
      · rw [ite_eq_right h2]; exact sum_eq_zero fun _ _ ↦ by simp [h2]
    · rw [ite_eq_right h1]; exact sum_eq_zero fun _ _ ↦ sum_eq_zero fun _ _ ↦ by simp [h1]
  change ((n ! : ℝ) ^ 2) * (p ^ 2 + p - 1) ≤ _; rw [hAAA_eq]; linarith

/-- **Restricted-row Stanley lower bound on Kronecker coefficients**:
whenever the Plancherel mass on partitions of `n` with at most `k` parts is at least `3 / 4`,
there exist partitions `lam, μ, ν : n.Partition`, each with at most `k` parts, satisfying
`(5 / 16 : ℝ) * Real.sqrt (n !) / (Fintype.card n.Partition : ℝ) ^ 3 ≤
  (spechtKroneckerCoeff lam μ ν : ℝ)`. -/
theorem exists_spechtKroneckerCoeff_restricted_ge {n k : ℕ}
    (hp : (3 / 4 : ℝ) ≤ ∑ lam : n.Partition,
      if lam.parts.card ≤ k then
        (standardCount (YoungDiagram.ofPartition lam) : ℝ) ^ 2 / (n ! : ℝ)
      else 0) :
    ∃ lam μ ν : n.Partition,
      lam.parts.card ≤ k ∧ μ.parts.card ≤ k ∧ ν.parts.card ≤ k ∧
      (5 / 16 : ℝ) * Real.sqrt (n !) / (Fintype.card n.Partition : ℝ) ^ 3 ≤
        (spechtKroneckerCoeff lam μ ν : ℝ) := by
  set p : ℝ := ∑ lam : n.Partition,
    if lam.parts.card ≤ k then
      (standardCount (YoungDiagram.ofPartition lam) : ℝ) ^ 2 / (n ! : ℝ)
    else 0
  have hsum_ge : (5 / 16 : ℝ) * (n ! : ℝ) ^ 2 ≤
      ∑ lam : n.Partition, ∑ μ : n.Partition, ∑ ν : n.Partition,
        if lam.parts.card ≤ k ∧ μ.parts.card ≤ k ∧ ν.parts.card ≤ k then
          (spechtKroneckerCoeff lam μ ν : ℝ) *
            (standardCount (YoungDiagram.ofPartition lam) : ℝ) *
            (standardCount (YoungDiagram.ofPartition μ) : ℝ) *
            (standardCount (YoungDiagram.ofPartition ν) : ℝ)
        else 0 :=
    (show (5 / 16 : ℝ) * (n ! : ℝ) ^ 2 ≤ ((n ! : ℝ) ^ 2) * (p ^ 2 + p - 1) by
      have : (5 / 16 : ℝ) ≤ p ^ 2 + p - 1 := by nlinarith
      nlinarith [sq_nonneg (n ! : ℝ)]).trans (sum_spechtKroneckerCoeff_restricted_ge n k)
  have hf_le : ∀ lam : n.Partition,
      (standardCount (YoungDiagram.ofPartition lam) : ℝ) ≤ Real.sqrt (n !) := fun lam ↦ by
    rw [Real.le_sqrt (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
    have hsq : standardCount (YoungDiagram.ofPartition lam) ^ 2 ≤ n ! := by
      simpa only [YoungDiagram.card_ofPartition] using
        standardCount_sq_le_factorial (YoungDiagram.ofPartition lam)
    exact_mod_cast hsq
  have hfac_pos : (0 : ℝ) < (n ! : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  have hsfac_pos : (0 : ℝ) < Real.sqrt (n !) := Real.sqrt_pos.mpr hfac_pos
  have hcard_pos : (0 : ℝ) < (Fintype.card n.Partition : ℝ) :=
    @Nat.cast_pos ℝ _ _ _ |>.mpr (@Fintype.card_pos _ _ ⟨Nat.Partition.indiscrete n⟩)
  by_contra hnot; push Not at hnot
  let B : ℝ := ((5 / 16 : ℝ) * Real.sqrt (n !) / (Fintype.card n.Partition : ℝ) ^ 3) *
    (Real.sqrt (n !) ^ 3)
  let term : n.Partition × n.Partition × n.Partition → ℝ := fun t ↦
    if t.1.parts.card ≤ k ∧ t.2.1.parts.card ≤ k ∧ t.2.2.parts.card ≤ k then
      (spechtKroneckerCoeff t.1 t.2.1 t.2.2 : ℝ) *
        (standardCount (YoungDiagram.ofPartition t.1) : ℝ) *
        (standardCount (YoungDiagram.ofPartition t.2.1) : ℝ) *
        (standardCount (YoungDiagram.ofPartition t.2.2) : ℝ)
    else 0
  have hterm_lt : ∀ t, term t < B := fun ⟨lam, μ, ν⟩ ↦ by
    dsimp only [term, B]; split_ifs with hcond
    · have hg := hnot lam μ ν hcond.1 hcond.2.1 hcond.2.2
      have hprod_le : (standardCount (YoungDiagram.ofPartition lam) : ℝ) *
            ((standardCount (YoungDiagram.ofPartition μ) : ℝ) *
            (standardCount (YoungDiagram.ofPartition ν) : ℝ)) ≤ Real.sqrt (n !) ^ 3 :=
        (mul_le_mul (hf_le lam) (mul_le_mul (hf_le μ) (hf_le ν) (Nat.cast_nonneg _) hsfac_pos.le)
          (by positivity) hsfac_pos.le).trans_eq (by ring)
      have h1 : (spechtKroneckerCoeff lam μ ν : ℝ) *
          (standardCount (YoungDiagram.ofPartition lam) : ℝ) *
          (standardCount (YoungDiagram.ofPartition μ) : ℝ) *
          (standardCount (YoungDiagram.ofPartition ν) : ℝ) ≤
          (spechtKroneckerCoeff lam μ ν : ℝ) * Real.sqrt (n !) ^ 3 := by
        rw [mul_assoc, mul_assoc]; exact mul_le_mul_of_nonneg_left hprod_le (Nat.cast_nonneg _)
      exact h1.trans_lt (mul_lt_mul_of_pos_right hg (by positivity))
    · positivity
  have hsum_eq : ∑ t, term t = ∑ lam : n.Partition, ∑ μ : n.Partition, ∑ ν : n.Partition,
      term (lam, μ, ν) := by
    rw [Fintype.sum_prod_type]; exact sum_congr rfl fun _ _ ↦ Fintype.sum_prod_type _
  have hstrict : ∑ t, term t < (Fintype.card n.Partition : ℝ) ^ 3 * B := by
    have h := sum_lt_sum_of_nonempty
      (⟨⟨Nat.Partition.indiscrete n, Nat.Partition.indiscrete n, Nat.Partition.indiscrete n⟩,
        mem_univ _⟩ : (Finset.univ : Finset (n.Partition × n.Partition × n.Partition)).Nonempty)
      fun t _ ↦ hterm_lt t
    simp only [sum_const, card_univ, Fintype.card_prod, nsmul_eq_mul, Nat.cast_mul] at h
    exact h.trans_eq (by ring)
  have hrhs_eq : (Fintype.card n.Partition : ℝ) ^ 3 * B = (5 / 16 : ℝ) * (n ! : ℝ) ^ 2 := by
    have h4 : Real.sqrt (n !) ^ 4 = (n ! : ℝ) ^ 2 := by
      calc Real.sqrt (n !) ^ 4 = (Real.sqrt (n !) ^ 2) ^ 2 := by ring
        _ = (n ! : ℝ) ^ 2 := by rw [Real.sq_sqrt hfac_pos.le]
    have hne0 : (Fintype.card n.Partition : ℝ) ^ 3 ≠ 0 := (pow_pos hcard_pos 3).ne'
    dsimp only [B]; field_simp; exact h4
  linarith [hsum_ge, hsum_eq, hstrict, hrhs_eq]

end SymmetricGroup
