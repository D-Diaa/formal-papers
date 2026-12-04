module

public import PaperLib.Probability.StochasticProcess.KolmogorovContinuity.Basic
public import PaperLib.Probability.StochasticProcess.Modification
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Measure.Tight
public import Mathlib.Probability.Distributions.Gaussian.Real

import PaperLib.Probability.StochasticProcess.KolmogorovContinuity.Brownian
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import TauCeti.MeasureTheory.Measure.Tight.ContinuousMap
import TauCeti.Topology.MetricSpace.Holder

/-!
# Multivariate Kolmogorov–Chentsov Continuity and Tightness on Euclidean Spaces

This module develops the multivariate (`d`-dimensional) Kolmogorov–Chentsov Hölder continuity and
path-space tightness theory on `EuclideanSpace ℝ (Fin d)` without separability assumptions on the
target complete metric space `E`.

Using a nested active-cell dyadic skeleton adapted to arbitrary bounded subsets
`S : Set (EuclideanSpace ℝ (Fin d))`, we bound all dyadic increments via parent-child and
nearest-neighbor representative pairs of complexity `O(2 ^ (n * d))`, establishing:

1. **Bounded-subset Hölder modifications**: every almost-everywhere Kolmogorov process on a
   bounded subset `S ⊆ EuclideanSpace ℝ (Fin d)` with `d < q` admits an everywhere continuous,
   globally `γ`-Hölder modification for all `0 < γ < (q - d) / p`, unique up to
   `P`-indistinguishability among almost-surely continuous modifications.
2. **Global continuous and locally Hölder modifications**: patching modifications across closed
   balls `Metric.closedBall 0 K` (`1 ≤ K`) yields globally continuous, locally `γ`-Hölder
   modifications on `EuclideanSpace ℝ (Fin d)`.
3. **Uniform Kolmogorov–Chentsov tightness in `C(T, E)`**: uniform `p`-th increment moment bounds
   with `d < q` together with pointwise marginal tightness yield tightness of sets of measures on
   `C(T, E)`.
4. **Examples and critical-exponent counterexample**: an explicit non-constant Gaussian random
   linear field on `EuclideanSpace ℝ (Fin 2)` satisfying `IsKolmogorovProcess` with `q = 4 > 2`,
   and a random step process on `EuclideanSpace ℝ (Fin 1)` satisfying `IsKolmogorovProcess` at the
   critical exponent `q = 1 = d` yet admitting no almost-surely continuous modification.

## Main declarations

* `ProbabilityTheory.IsAEKolmogorovProcess.exists_holderModification_euclideanSet`,
  `ProbabilityTheory.IsAEKolmogorovProcess.holderModificationEuclideanSet`,
  `ProbabilityTheory.IsAEKolmogorovProcess.holderModificationEuclideanSet_def`,
  `ProbabilityTheory.IsAEKolmogorovProcess.isModification_holderModificationEuclideanSet`,
  `ProbabilityTheory.IsAEKolmogorovProcess.continuous_holderModificationEuclideanSet`,
  `ProbabilityTheory.IsAEKolmogorovProcess.memHolder_holderModificationEuclideanSet`,
  `ProbabilityTheory.IsAEKolmogorovProcess.indistinguishable_holderModificationEuclideanSet`:
  multivariate Kolmogorov–Chentsov Hölder modification on bounded subsets of
  `EuclideanSpace ℝ (Fin d)` and its canonical API.
* `ProbabilityTheory.exists_locallyHolder_modification_euclidean`,
  `ProbabilityTheory.IsAEKolmogorovProcess.exists_locallyHolder_modification_euclidean`:
  global continuous and locally `γ`-Hölder modifications on `EuclideanSpace ℝ (Fin d)`.
* `ProbabilityTheory.isTightMeasureSet_continuousMap_of_isBounded_kolmogorov`,
  `ProbabilityTheory.isTightMeasureSet_continuousMap_of_uniform_kolmogorov`: uniform
  Kolmogorov–Chentsov tightness criteria for families of measures on `C(T, E)`.
* `ProbabilityTheory.exists_nontrivial_isKolmogorovProcess_euclidean_fin_two`,
  `ProbabilityTheory.exists_isKolmogorovProcess_euclidean_threshold_not_continuous`: a nontrivial
  Gaussian random linear field example (`d = 2`, `q = 4`) and a critical-exponent (`q = d = 1`)
  discontinuity counterexample.
-/

public section

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal NNReal Real Topology

namespace ProbabilityTheory

/-! ### Private Euclidean dyadic cells and nested active-grid skeleton -/

section ActiveDyadicGrid

private lemma dist_euclidean_le_of_coord_le {d : ℕ} (x y : EuclideanSpace ℝ (Fin d)) {B : ℝ}
    (hB : 0 ≤ B) (hcoord : ∀ i : Fin d, dist (x i) (y i) ≤ B) :
    dist x y ≤ √(d : ℝ) * B := by
  rw [PiLp.dist_eq_of_L2, ← Real.sqrt_sq hB, ← Real.sqrt_mul (Nat.cast_nonneg d)]
  refine Real.sqrt_le_sqrt ?_
  calc ∑ i : Fin d, dist (x i) (y i) ^ 2
      ≤ ∑ _i : Fin d, B ^ 2 :=
        Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ dist_nonneg (hcoord i) 2
    _ = (d : ℝ) * B ^ 2 := by simp

private lemma coord_dist_le_euclidean {d : ℕ} (x y : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    dist (x i) (y i) ≤ dist x y := by
  simpa [dist_eq_norm] using PiLp.norm_apply_le (x - y) i

private def dyadicCell {d : ℕ} (R : ℝ) (n : ℕ) (α : Fin d → Fin (2 ^ n)) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ i : Fin d,
    -R + (α i : ℝ) * (2 * R * (2⁻¹ : ℝ) ^ n) ≤ x i ∧
      x i < -R + ((α i : ℝ) + 1) * (2 * R * (2⁻¹ : ℝ) ^ n)}

private lemma dist_le_of_mem_dyadicCell {d : ℕ} {R : ℝ} (hR : 0 < R) {n : ℕ}
    {α : Fin d → Fin (2 ^ n)} {x y : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ dyadicCell R n α) (hy : y ∈ dyadicCell R n α) :
    dist x y ≤ 2 * R * √(d : ℝ) * (2⁻¹ : ℝ) ^ n := by
  have hw : 0 ≤ 2 * R * (2⁻¹ : ℝ) ^ n := by positivity
  have hle := dist_euclidean_le_of_coord_le x y hw fun i ↦ by
    rw [Real.dist_eq, abs_le]
    exact ⟨by linarith [(hx i).1, (hy i).2], by linarith [(hx i).2, (hy i).1]⟩
  linarith

private lemma dyadicCell_eq_of_mem {d : ℕ} {R : ℝ} (hR : 0 < R) {n : ℕ}
    {α α' : Fin d → Fin (2 ^ n)} {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ dyadicCell R n α) (hx' : x ∈ dyadicCell R n α') : α = α' := by
  funext i
  have hw : 0 < 2 * R * (2⁻¹ : ℝ) ^ n := by positivity
  have h1 : (α i : ℝ) * (2 * R * (2⁻¹ : ℝ) ^ n) < ((α' i : ℝ) + 1) * (2 * R * (2⁻¹ : ℝ) ^ n) := by
    linarith [(hx i).1, (hx' i).2]
  have h2 : (α' i : ℝ) * (2 * R * (2⁻¹ : ℝ) ^ n) < ((α i : ℝ) + 1) * (2 * R * (2⁻¹ : ℝ) ^ n) := by
    linarith [(hx' i).1, (hx i).2]
  have ha1 : ((α i).1 : ℝ) < ((α' i).1 : ℝ) + 1 := lt_of_mul_lt_mul_right h1 hw.le
  have ha2 : ((α' i).1 : ℝ) < ((α i).1 : ℝ) + 1 := lt_of_mul_lt_mul_right h2 hw.le
  have hn1 : (α i).1 < (α' i).1 + 1 := by exact_mod_cast ha1
  have hn2 : (α' i).1 < (α i).1 + 1 := by exact_mod_cast ha2
  exact Fin.ext (by omega)

private def dyadicParent {d n : ℕ} (β : Fin d → Fin (2 ^ (n + 1))) : Fin d → Fin (2 ^ n) :=
  fun i ↦ ⟨(β i).1 / 2, Nat.div_lt_of_lt_mul (by rw [← pow_succ']; exact (β i).2)⟩

private lemma dyadicCell_succ_subset {d : ℕ} {R : ℝ} (hR : 0 < R) {n : ℕ}
    (β : Fin d → Fin (2 ^ (n + 1))) :
    dyadicCell R (n + 1) β ⊆ dyadicCell R n (dyadicParent β) := by
  intro x hx i
  have hw : 0 < 2 * R * (2⁻¹ : ℝ) ^ (n + 1) := by positivity
  have hw_eq : 2 * R * (2⁻¹ : ℝ) ^ n = 2 * (2 * R * (2⁻¹ : ℝ) ^ (n + 1)) := by
    rw [pow_succ]; ring
  have hdiv_le : (2 * ((β i).1 / 2) : ℕ) ≤ (β i).1 := Nat.mul_div_le (β i).1 2
  have hdiv_gt : (β i).1 + 1 ≤ 2 * ((β i).1 / 2 + 1) := by omega
  have hr1 : 2 * (((dyadicParent β i).1 : ℝ)) ≤ ((β i).1 : ℝ) := by exact_mod_cast hdiv_le
  have hr2 : ((β i).1 : ℝ) + 1 ≤ 2 * (((dyadicParent β i).1 : ℝ) + 1) := by exact_mod_cast hdiv_gt
  constructor
  · rw [hw_eq]; nlinarith [(hx i).1]
  · rw [hw_eq]; nlinarith [(hx i).2]

private noncomputable def cellIdx {d : ℕ} {R : ℝ} (hR : 0 < R) (n : ℕ)
    (x : EuclideanSpace ℝ (Fin d)) (hx : ∀ i : Fin d, -R ≤ x i ∧ x i < R) :
    Fin d → Fin (2 ^ n) :=
  fun i ↦
    let u := (x i + R) / (2 * R) * (2 ^ n : ℝ)
    ⟨⌊u⌋₊, by
      have hu_nonneg : 0 ≤ u := by
        have h1 : 0 ≤ x i + R := by linarith [(hx i).1]
        positivity
      have hu_lt : u < ((2 ^ n : ℕ) : ℝ) := by
        have hdiv : (x i + R) / (2 * R) < 1 :=
          (div_lt_one (by positivity)).mpr (by linarith [(hx i).2])
        calc (x i + R) / (2 * R) * (2 ^ n : ℝ)
            < 1 * (2 ^ n : ℝ) := mul_lt_mul_of_pos_right hdiv (by positivity)
          _ = ((2 ^ n : ℕ) : ℝ) := by push_cast; ring
      exact (Nat.floor_lt hu_nonneg).mpr hu_lt⟩

private lemma mem_dyadicCell_cellIdx {d : ℕ} {R : ℝ} (hR : 0 < R) (n : ℕ)
    (x : EuclideanSpace ℝ (Fin d)) (hx : ∀ i : Fin d, -R ≤ x i ∧ x i < R) :
    x ∈ dyadicCell R n (cellIdx hR n x hx) := by
  intro i
  set u := (x i + R) / (2 * R) * (2 ^ n : ℝ)
  have hu_nonneg : 0 ≤ u := by
    have h1 : 0 ≤ x i + R := by linarith [(hx i).1]
    positivity
  have hfloor_le : ((⌊u⌋₊ : ℕ) : ℝ) ≤ u := Nat.floor_le hu_nonneg
  have hlt_floor : u < ((⌊u⌋₊ : ℕ) : ℝ) + 1 := Nat.lt_floor_add_one u
  have hw : 0 < 2 * R * (2⁻¹ : ℝ) ^ n := by positivity
  have huw : u * (2 * R * (2⁻¹ : ℝ) ^ n) = x i + R := by
    dsimp [u]
    have hpow : (2 ^ n : ℝ) * (2⁻¹ : ℝ) ^ n = 1 := by rw [← mul_pow]; norm_num
    calc (x i + R) / (2 * R) * (2 ^ n : ℝ) * (2 * R * (2⁻¹ : ℝ) ^ n)
        = (x i + R) / (2 * R) * (2 * R) * ((2 ^ n : ℝ) * (2⁻¹ : ℝ) ^ n) := by ring
      _ = x i + R := by rw [div_mul_cancel₀ _ (by positivity), hpow, mul_one]
  change -R + ((⌊u⌋₊ : ℕ) : ℝ) * (2 * R * (2⁻¹ : ℝ) ^ n) ≤ x i ∧
    x i < -R + (((⌊u⌋₊ : ℕ) : ℝ) + 1) * (2 * R * (2⁻¹ : ℝ) ^ n)
  exact ⟨by nlinarith [mul_le_mul_of_nonneg_right hfloor_le hw.le],
    by nlinarith [mul_lt_mul_of_pos_right hlt_floor hw]⟩

private lemma dyadicParent_cellIdx_succ {d : ℕ} {R : ℝ} (hR : 0 < R) (n : ℕ)
    (x : EuclideanSpace ℝ (Fin d)) (hx : ∀ i : Fin d, -R ≤ x i ∧ x i < R) :
    dyadicParent (cellIdx hR (n + 1) x hx) = cellIdx hR n x hx :=
  dyadicCell_eq_of_mem hR
    (dyadicCell_succ_subset hR _ (mem_dyadicCell_cellIdx hR (n + 1) x hx))
    (mem_dyadicCell_cellIdx hR n x hx)

private lemma coord_diff_le_one_of_dist_le {d : ℕ} {R : ℝ} (hR : 0 < R) {n : ℕ}
    {α α' : Fin d → Fin (2 ^ n)} {x y : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ dyadicCell R n α) (hy : y ∈ dyadicCell R n α')
    (hxy : dist x y ≤ 2 * R * (2⁻¹ : ℝ) ^ n) (i : Fin d) :
    |((α i).1 : ℤ) - ((α' i).1 : ℤ)| ≤ 1 := by
  have hw : 0 < 2 * R * (2⁻¹ : ℝ) ^ n := by positivity
  have hci : |x i - y i| ≤ 2 * R * (2⁻¹ : ℝ) ^ n := by
    rw [← Real.dist_eq]; exact (coord_dist_le_euclidean x y i).trans hxy
  rw [abs_le] at hci ⊢
  have h1 : ((α i : ℝ) - (α' i : ℝ) - 1) * (2 * R * (2⁻¹ : ℝ) ^ n) <
      1 * (2 * R * (2⁻¹ : ℝ) ^ n) := by linarith [(hx i).1, (hy i).2, hci.2]
  have h2 : ((α' i : ℝ) - (α i : ℝ) - 1) * (2 * R * (2⁻¹ : ℝ) ^ n) <
      1 * (2 * R * (2⁻¹ : ℝ) ^ n) := by linarith [(hy i).1, (hx i).2, hci.1]
  have hr1 : ((α i).1 : ℝ) - ((α' i).1 : ℝ) < 2 := by
    linarith [lt_of_mul_lt_mul_right h1 hw.le]
  have hr2 : ((α' i).1 : ℝ) - ((α i).1 : ℝ) < 2 := by
    linarith [lt_of_mul_lt_mul_right h2 hw.le]
  have hz1 : ((α i).1 : ℤ) - ((α' i).1 : ℤ) < 2 := by exact_mod_cast hr1
  have hz2 : ((α' i).1 : ℤ) - ((α i).1 : ℤ) < 2 := by exact_mod_cast hr2
  omega

private lemma dist_le_of_mem_dyadicCell_neighbor {d : ℕ} {R : ℝ} (hR : 0 < R) {n : ℕ}
    {α α' : Fin d → Fin (2 ^ n)} {x y : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ dyadicCell R n α) (hy : y ∈ dyadicCell R n α')
    (hnb : ∀ i : Fin d, |((α i).1 : ℤ) - ((α' i).1 : ℤ)| ≤ 1) :
    dist x y ≤ 4 * R * √(d : ℝ) * (2⁻¹ : ℝ) ^ n := by
  have hw : 0 ≤ 4 * R * (2⁻¹ : ℝ) ^ n := by positivity
  have hle := dist_euclidean_le_of_coord_le x y hw fun i ↦ by
    have hz := abs_le.mp (hnb i)
    have hr1 : -1 ≤ ((α i).1 : ℝ) - ((α' i).1 : ℝ) := by exact_mod_cast hz.1
    have hr2 : ((α i).1 : ℝ) - ((α' i).1 : ℝ) ≤ 1 := by exact_mod_cast hz.2
    have hw0 : 0 ≤ 2 * R * (2⁻¹ : ℝ) ^ n := by positivity
    rw [Real.dist_eq, abs_le]
    exact ⟨by nlinarith [(hx i).1, (hy i).2], by nlinarith [(hx i).2, (hy i).1]⟩
  linarith

private def ActiveGrid {d : ℕ} (S : Set (EuclideanSpace ℝ (Fin d))) (R : ℝ) (n : ℕ) :
    Set (Fin d → Fin (2 ^ n)) :=
  {α | ∃ s : S, s.1 ∈ dyadicCell R n α}

private lemma dyadicParent_mem_activeGrid {d : ℕ} {S : Set (EuclideanSpace ℝ (Fin d))}
    {R : ℝ} (hR : 0 < R) {n : ℕ} {β : Fin d → Fin (2 ^ (n + 1))}
    (hβ : β ∈ ActiveGrid S R (n + 1)) : dyadicParent β ∈ ActiveGrid S R n :=
  let ⟨s, hs⟩ := hβ; ⟨s, dyadicCell_succ_subset hR β hs⟩

private noncomputable def activeRep {d : ℕ} (S : Set (EuclideanSpace ℝ (Fin d)))
    {R : ℝ} (hR : 0 < R) :
    ∀ (n : ℕ) (α : Fin d → Fin (2 ^ n)), α ∈ ActiveGrid S R n → S
  | 0, _, hα => hα.choose
  | n + 1, β, hβ => by
      classical
      let p := activeRep S hR n (dyadicParent β) (dyadicParent_mem_activeGrid hR hβ)
      exact if p.1 ∈ dyadicCell R (n + 1) β then p else hβ.choose

private lemma activeRep_mem_dyadicCell {d : ℕ} {S : Set (EuclideanSpace ℝ (Fin d))}
    {R : ℝ} (hR : 0 < R) (n : ℕ) (α : Fin d → Fin (2 ^ n)) (hα : α ∈ ActiveGrid S R n) :
    (activeRep S hR n α hα).1 ∈ dyadicCell R n α := by
  induction n with
  | zero => exact hα.choose_spec
  | succ n _ =>
    dsimp [activeRep]
    split_ifs with hp
    · exact hp
    · exact hα.choose_spec

private noncomputable def pointRep {d : ℕ} {S : Set (EuclideanSpace ℝ (Fin d))}
    {R : ℝ} (hR : 0 < R) (hSR : ∀ s : S, ∀ i : Fin d, -R ≤ s.1 i ∧ s.1 i < R)
    (s : S) (n : ℕ) : S :=
  activeRep S hR n (cellIdx hR n s.1 (hSR s)) ⟨s, mem_dyadicCell_cellIdx hR n s.1 (hSR s)⟩

private lemma dist_pointRep_le {d : ℕ} {S : Set (EuclideanSpace ℝ (Fin d))}
    {R : ℝ} (hR : 0 < R) (hSR : ∀ s : S, ∀ i : Fin d, -R ≤ s.1 i ∧ s.1 i < R)
    (s : S) (n : ℕ) :
    dist (pointRep hR hSR s n) s ≤ 2 * R * √(d : ℝ) * (2⁻¹ : ℝ) ^ n :=
  dist_le_of_mem_dyadicCell hR
    (activeRep_mem_dyadicCell hR n _ _) (mem_dyadicCell_cellIdx hR n s.1 (hSR s))

private lemma tendsto_pointRep {d : ℕ} {S : Set (EuclideanSpace ℝ (Fin d))}
    {R : ℝ} (hR : 0 < R) (hSR : ∀ s : S, ∀ i : Fin d, -R ≤ s.1 i ∧ s.1 i < R) (s : S) :
    Tendsto (pointRep hR hSR s) atTop (𝓝 s) := by
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero (fun _ ↦ dist_nonneg) (dist_pointRep_le hR hSR s) ?_
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 2⁻¹)
    (by norm_num : (2⁻¹ : ℝ) < 1)).const_mul (2 * R * √(d : ℝ))

private lemma pointRep_activeRep_eq {d : ℕ} {S : Set (EuclideanSpace ℝ (Fin d))}
    {R : ℝ} (hR : 0 < R) (hSR : ∀ s : S, ∀ i : Fin d, -R ≤ s.1 i ∧ s.1 i < R)
    {m M : ℕ} (hmM : m ≤ M) (α : Fin d → Fin (2 ^ m)) (hα : α ∈ ActiveGrid S R m) :
    pointRep hR hSR (activeRep S hR m α hα) M = activeRep S hR m α hα := by
  set u := activeRep S hR m α hα
  induction M, hmM using Nat.le_induction with
  | base =>
    have hcell : cellIdx hR m u.1 (hSR u) = α :=
      dyadicCell_eq_of_mem hR (mem_dyadicCell_cellIdx hR m u.1 (hSR u))
        (activeRep_mem_dyadicCell hR m α hα)
    dsimp [pointRep]
    congr 1
  | succ k hmk ih =>
    set β := cellIdx hR (k + 1) u.1 (hSR u)
    have hpar : dyadicParent β = cellIdx hR k u.1 (hSR u) :=
      dyadicParent_cellIdx_succ hR k u.1 (hSR u)
    have hp_eq : activeRep S hR k (dyadicParent β)
        (dyadicParent_mem_activeGrid hR ⟨u, mem_dyadicCell_cellIdx hR (k + 1) u.1 (hSR u)⟩) =
        u := by
      have hcongr : ∀ (γ : Fin d → Fin (2 ^ k)) (hγ : γ ∈ ActiveGrid S R k),
          γ = cellIdx hR k u.1 (hSR u) → activeRep S hR k γ hγ = pointRep hR hSR u k := by
        rintro _ hγ rfl; rfl
      exact (hcongr _ _ hpar).trans ih
    change activeRep S hR (k + 1) β ⟨u, mem_dyadicCell_cellIdx hR (k + 1) u.1 (hSR u)⟩ = u
    dsimp [activeRep]
    rw [hp_eq, ite_eq_left (mem_dyadicCell_cellIdx hR (k + 1) u.1 (hSR u))]

private noncomputable def activeGridLevelSet {d : ℕ} (S : Set (EuclideanSpace ℝ (Fin d)))
    {R : ℝ} (hR : 0 < R) (n : ℕ) : Set S :=
  ⋃ (α : Fin d → Fin (2 ^ n)) (hα : α ∈ ActiveGrid S R n), {activeRep S hR n α hα}

private noncomputable def activeGridSet {d : ℕ} (S : Set (EuclideanSpace ℝ (Fin d)))
    {R : ℝ} (hR : 0 < R) : Set S :=
  ⋃ n : ℕ, activeGridLevelSet S hR n

private lemma finite_activeGridLevelSet {d : ℕ} (S : Set (EuclideanSpace ℝ (Fin d)))
    {R : ℝ} (hR : 0 < R) (n : ℕ) : (activeGridLevelSet S hR n).Finite :=
  Set.finite_iUnion fun _ ↦ Set.finite_iUnion fun _ ↦ Set.finite_singleton _

private lemma pointRep_mem_activeGridSet {d : ℕ} {S : Set (EuclideanSpace ℝ (Fin d))}
    {R : ℝ} (hR : 0 < R) (hSR : ∀ s : S, ∀ i : Fin d, -R ≤ s.1 i ∧ s.1 i < R)
    (s : S) (n : ℕ) : pointRep hR hSR s n ∈ activeGridSet S hR :=
  Set.mem_iUnion.mpr ⟨n, Set.mem_iUnion.mpr ⟨_, Set.mem_iUnion.mpr ⟨_, rfl⟩⟩⟩

private lemma dense_activeGridSet {d : ℕ} {S : Set (EuclideanSpace ℝ (Fin d))}
    {R : ℝ} (hR : 0 < R) (hSR : ∀ s : S, ∀ i : Fin d, -R ≤ s.1 i ∧ s.1 i < R) :
    Dense (activeGridSet S hR) := by
  rw [dense_iff_closure_eq]
  refine Set.eq_univ_of_forall fun s ↦ mem_closure_of_tendsto (tendsto_pointRep hR hSR s) ?_
  exact Filter.Eventually.of_forall (pointRep_mem_activeGridSet hR hSR s)

/-! ### Private deterministic dyadic chaining and probabilistic tail bounds -/

private def levelGoodProp {d : ℕ} {E : Type*} [PseudoMetricSpace E]
    (S : Set (EuclideanSpace ℝ (Fin d))) {R : ℝ} (hR : 0 < R) (γ : ℝ) (f : S → E) (n : ℕ) :
    Prop :=
  (∀ (β : Fin d → Fin (2 ^ (n + 1))) (hβ : β ∈ ActiveGrid S R (n + 1)),
    dist (f (activeRep S hR (n + 1) β hβ))
      (f (activeRep S hR n (dyadicParent β) (dyadicParent_mem_activeGrid hR hβ))) ≤
      (2⁻¹ : ℝ) ^ ((n : ℝ) * γ)) ∧
  (∀ (α α' : Fin d → Fin (2 ^ n)) (hα : α ∈ ActiveGrid S R n) (hα' : α' ∈ ActiveGrid S R n),
    (∀ i : Fin d, |((α i).1 : ℤ) - ((α' i).1 : ℤ)| ≤ 1) →
      dist (f (activeRep S hR n α hα)) (f (activeRep S hR n α' hα')) ≤
        (2⁻¹ : ℝ) ^ ((n : ℝ) * γ))

private lemma dist_pointRep_add_le {d : ℕ} {E : Type*} [PseudoMetricSpace E]
    {S : Set (EuclideanSpace ℝ (Fin d))} {R γ : ℝ} (hR : 0 < R) (hγ : 0 < γ)
    (hSR : ∀ s : S, ∀ i : Fin d, -R ≤ s.1 i ∧ s.1 i < R) {f : S → E} {n₀ : ℕ}
    (hgood : ∀ n, n₀ ≤ n → levelGoodProp S hR γ f n) (s : S) {N : ℕ} (hN : n₀ ≤ N) (K : ℕ) :
    dist (f (pointRep hR hSR s N)) (f (pointRep hR hSR s (N + K))) ≤
      (1 - (2⁻¹ : ℝ) ^ γ)⁻¹ * (2⁻¹ : ℝ) ^ ((N : ℝ) * γ) := by
  set r : ℝ := (2⁻¹ : ℝ) ^ γ
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) hγ
  have hsub_pos : 0 < 1 - r := sub_pos.mpr hr1
  have hstep (m : ℕ) (hm : n₀ ≤ m) :
      dist (f (pointRep hR hSR s m)) (f (pointRep hR hSR s (m + 1))) ≤
        (2⁻¹ : ℝ) ^ ((m : ℝ) * γ) := by
    set β := cellIdx hR (m + 1) s.1 (hSR s)
    have hβ : β ∈ ActiveGrid S R (m + 1) := ⟨s, mem_dyadicCell_cellIdx hR (m + 1) s.1 (hSR s)⟩
    have hpar_eq : activeRep S hR m (dyadicParent β) (dyadicParent_mem_activeGrid hR hβ) =
        pointRep hR hSR s m := by
      have hcongr : ∀ (α : Fin d → Fin (2 ^ m)) (hα : α ∈ ActiveGrid S R m),
          α = cellIdx hR m s.1 (hSR s) → activeRep S hR m α hα = pointRep hR hSR s m := by
        rintro _ hα rfl; rfl
      exact hcongr _ _ (dyadicParent_cellIdx_succ hR m s.1 (hSR s))
    rw [← hpar_eq, dist_comm]
    exact (hgood m hm).1 β hβ
  have hsum : dist (f (pointRep hR hSR s N)) (f (pointRep hR hSR s (N + K))) ≤
      (2⁻¹ : ℝ) ^ ((N : ℝ) * γ) * ∑ j ∈ Finset.range K, r ^ j := by
    induction K with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, mul_add]
      have hpow_eq : (2⁻¹ : ℝ) ^ ((N : ℝ) * γ) * r ^ k = (2⁻¹ : ℝ) ^ (((N + k : ℕ) : ℝ) * γ) := by
        dsimp [r]
        rw [← Real.rpow_natCast ((2⁻¹ : ℝ) ^ γ) k, ← Real.rpow_mul (by norm_num),
          ← Real.rpow_add (by norm_num)]
        congr 1; push_cast; ring
      exact (dist_triangle _ (f (pointRep hR hSR s (N + k))) _).trans
        (add_le_add ih (hpow_eq ▸ hstep (N + k) (by omega)))
  refine hsum.trans ?_
  rw [geom_sum_eq hr1.ne, mul_comm ((1 - r)⁻¹)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [div_eq_mul_inv]
  have hle1 : r ^ K - 1 ≤ 0 := sub_nonpos.mpr (pow_le_one₀ hr0 hr1.le)
  have hneg : (r ^ K - 1) * (r - 1)⁻¹ = (1 - r ^ K) * (1 - r)⁻¹ := by
    rw [show r - 1 = -(1 - r) by ring, inv_neg, mul_neg, neg_mul_eq_neg_mul, neg_sub]
  rw [hneg]
  exact mul_le_of_le_one_left (inv_nonneg.mpr hsub_pos.le) (by linarith [pow_nonneg hr0 K])

private lemma exists_nat_two_inv_pow_bounds {δ : ℝ} {n₀ : ℕ}
    (hδ : 0 < δ) (hhi : δ ≤ (2⁻¹ : ℝ) ^ n₀) :
    ∃ N : ℕ, n₀ ≤ N ∧ (2⁻¹ : ℝ) ^ (N + 1) < δ ∧ δ ≤ (2⁻¹ : ℝ) ^ N := by
  classical
  have hex : ∃ n : ℕ, (2⁻¹ : ℝ) ^ n < δ := exists_pow_lt_of_lt_one hδ (by norm_num)
  let M := Nat.find hex
  have hM_lt : (2⁻¹ : ℝ) ^ M < δ := Nat.find_spec hex
  have hM_gt : n₀ < M := by
    by_contra hle
    have hpow : (2⁻¹ : ℝ) ^ n₀ ≤ (2⁻¹ : ℝ) ^ M :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (not_lt.mp hle)
    linarith
  refine ⟨M - 1, by omega, by simpa [Nat.sub_add_cancel (by omega : 1 ≤ M)] using hM_lt, ?_⟩
  by_contra hlt
  exact Nat.find_min hex (by omega : M - 1 < M) (not_le.mp hlt)

private lemma dist_le_of_tail_and_neighbor {d : ℕ} {E : Type*} [PseudoMetricSpace E]
    {S : Set (EuclideanSpace ℝ (Fin d))} {A : Set S} {R γ : ℝ}
    (hR : 0 < R) (hγ : 0 < γ) (hSR : ∀ s : S, ∀ i : Fin d, -R ≤ s.1 i ∧ s.1 i < R)
    {f : S → E} {n₀ : ℕ} (hgood : ∀ n, n₀ ≤ n → levelGoodProp S hR γ f n)
    (htail : ∀ u ∈ A, ∀ N, n₀ ≤ N →
      dist (f (pointRep hR hSR u N)) (f u) ≤
        (1 - (2⁻¹ : ℝ) ^ γ)⁻¹ * (2⁻¹ : ℝ) ^ ((N : ℝ) * γ))
    {u v : S} (hu : u ∈ A) (hv : v ∈ A) (huv : dist u v ≤ 2 * R * (2⁻¹ : ℝ) ^ n₀) :
    dist (f u) (f v) ≤
      (2 * (1 - (2⁻¹ : ℝ) ^ γ)⁻¹ + 1) * R ^ (-γ) * dist u v ^ γ := by
  have hr1 : (2⁻¹ : ℝ) ^ γ < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) hγ
  by_cases hd0 : dist u v = 0
  · rw [dist_eq_zero.mp hd0, dist_self, dist_self, Real.zero_rpow hγ.ne', mul_zero]
  · have hd_pos : 0 < dist u v := lt_of_le_of_ne dist_nonneg (Ne.symm hd0)
    have hδ_pos : 0 < dist u v / (2 * R) := div_pos hd_pos (by positivity)
    have hδ_le : dist u v / (2 * R) ≤ (2⁻¹ : ℝ) ^ n₀ :=
      (div_le_iff₀' (by positivity : 0 < 2 * R)).mpr huv
    obtain ⟨N, hN_ge, hN_lt, hN_le⟩ := exists_nat_two_inv_pow_bounds hδ_pos hδ_le
    have hdist_N : dist u.1 v.1 ≤ 2 * R * (2⁻¹ : ℝ) ^ N :=
      (div_le_iff₀' (by positivity : 0 < 2 * R)).mp hN_le
    have hnb_N : dist (f (pointRep hR hSR u N)) (f (pointRep hR hSR v N)) ≤
        (2⁻¹ : ℝ) ^ ((N : ℝ) * γ) :=
      (hgood N hN_ge).2 _ _ _ _ (coord_diff_le_one_of_dist_le hR
        (mem_dyadicCell_cellIdx hR N u.1 (hSR u))
        (mem_dyadicCell_cellIdx hR N v.1 (hSR v)) hdist_N)
    have htri : dist (f u) (f v) ≤
        (2 * (1 - (2⁻¹ : ℝ) ^ γ)⁻¹ + 1) * (2⁻¹ : ℝ) ^ ((N : ℝ) * γ) := by
      have htu := dist_comm (f (pointRep hR hSR u N)) (f u) ▸ htail u hu N hN_ge
      have htv := htail v hv N hN_ge
      linarith [dist_triangle4 (f u) (f (pointRep hR hSR u N)) (f (pointRep hR hSR v N)) (f v)]
    have hscale : (2⁻¹ : ℝ) ^ N ≤ dist u v / R := by
      have h1 : (2⁻¹ : ℝ) * (2⁻¹ : ℝ) ^ N < dist u v / (2 * R) := by
        simpa [pow_succ'] using hN_lt
      linarith [show dist u v / (2 * R) * 2 = dist u v / R by ring]
    have hrpow : (2⁻¹ : ℝ) ^ ((N : ℝ) * γ) ≤ R ^ (-γ) * dist u v ^ γ := by
      rw [Real.rpow_mul (by norm_num), Real.rpow_natCast]
      calc ((2⁻¹ : ℝ) ^ N) ^ γ
          ≤ (dist u v / R) ^ γ := Real.rpow_le_rpow (by positivity) hscale hγ.le
        _ = R ^ (-γ) * dist u v ^ γ := by
            rw [div_eq_mul_inv, Real.mul_rpow dist_nonneg (inv_nonneg.mpr hR.le),
              Real.inv_rpow hR.le, ← Real.rpow_neg hR.le, mul_comm]
    calc dist (f u) (f v)
        ≤ (2 * (1 - (2⁻¹ : ℝ) ^ γ)⁻¹ + 1) * (2⁻¹ : ℝ) ^ ((N : ℝ) * γ) := htri
      _ ≤ (2 * (1 - (2⁻¹ : ℝ) ^ γ)⁻¹ + 1) * (R ^ (-γ) * dist u v ^ γ) :=
          mul_le_mul_of_nonneg_left hrpow (by
            have : 0 < 1 - (2⁻¹ : ℝ) ^ γ := sub_pos.mpr hr1; positivity)
      _ = (2 * (1 - (2⁻¹ : ℝ) ^ γ)⁻¹ + 1) * R ^ (-γ) * dist u v ^ γ := by ring

private lemma memHolderOn_activeGridSet_of_levelGood {d : ℕ} {E : Type*} [PseudoMetricSpace E]
    {S : Set (EuclideanSpace ℝ (Fin d))} {R : ℝ} {γ : ℝ≥0}
    (hR : 0 < R) (hγ : 0 < (γ : ℝ)) (hSR : ∀ s : S, ∀ i : Fin d, -R ≤ s.1 i ∧ s.1 i < R)
    {f : S → E} {n₀ : ℕ} (hgood : ∀ n, n₀ ≤ n → levelGoodProp S hR γ f n) :
    MemHolderOn γ f (activeGridSet S hR) := by
  classical
  have htail : ∀ u ∈ activeGridSet S hR, ∀ N, n₀ ≤ N →
      dist (f (pointRep hR hSR u N)) (f u) ≤
        (1 - (2⁻¹ : ℝ) ^ (γ : ℝ))⁻¹ * (2⁻¹ : ℝ) ^ ((N : ℝ) * (γ : ℝ)) := by
    rintro u hu N hN
    obtain ⟨m, hm⟩ := Set.mem_iUnion.mp hu
    obtain ⟨α, hm⟩ := Set.mem_iUnion.mp hm
    obtain ⟨hα, rfl⟩ := Set.mem_iUnion.mp hm
    have heq := pointRep_activeRep_eq hR hSR (le_max_right N m) α hα
    have hadd : max N m = N + (max N m - N) := (Nat.add_sub_of_le (le_max_left N m)).symm
    calc dist (f (pointRep hR hSR (activeRep S hR m α hα) N)) (f (activeRep S hR m α hα))
        = dist (f (pointRep hR hSR (activeRep S hR m α hα) N))
            (f (pointRep hR hSR (activeRep S hR m α hα) (N + (max N m - N)))) := by
          rw [← hadd, heq]
      _ ≤ (1 - (2⁻¹ : ℝ) ^ (γ : ℝ))⁻¹ * (2⁻¹ : ℝ) ^ ((N : ℝ) * (γ : ℝ)) :=
          dist_pointRep_add_le hR hγ hSR hgood _ hN (max N m - N)
  set K₀ : ℝ := (2 * (1 - (2⁻¹ : ℝ) ^ (γ : ℝ))⁻¹ + 1) * R ^ (-(γ : ℝ))
  let F₀ := (finite_activeGridLevelSet S hR n₀).toFinset
  let B₀ : ℝ≥0 := (F₀ ×ˢ F₀).sup fun p ↦ nndist (f p.1) (f p.2)
  set D₀ : ℝ := 2 * (1 - (2⁻¹ : ℝ) ^ (γ : ℝ))⁻¹ * (2⁻¹ : ℝ) ^ ((n₀ : ℝ) * (γ : ℝ)) + (B₀ : ℝ)
  have hδ : 0 < 2 * R * (2⁻¹ : ℝ) ^ n₀ := by positivity
  refine ⟨_, HolderOnWith.of_dist_lt_of_dist_le (δ := (2 * R * (2⁻¹ : ℝ) ^ n₀).toNNReal)
    (K := K₀.toNNReal) (D := D₀.toNNReal) (Real.toNNReal_pos.mpr hδ)
    (fun u hu v hv huv ↦ ?_) (fun u hu v hv ↦ ?_)⟩
  · rw [Real.coe_toNNReal _ hδ.le] at huv
    have hle := dist_le_of_tail_and_neighbor hR hγ hSR hgood htail hu hv huv.le
    exact hle.trans (mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal K₀) (by positivity))
  · have hu0 : pointRep hR hSR u n₀ ∈ F₀ :=
      (Set.Finite.mem_toFinset _).mpr
        (Set.mem_iUnion.mpr ⟨_, Set.mem_iUnion.mpr ⟨_, rfl⟩⟩)
    have hv0 : pointRep hR hSR v n₀ ∈ F₀ :=
      (Set.Finite.mem_toFinset _).mpr
        (Set.mem_iUnion.mpr ⟨_, Set.mem_iUnion.mpr ⟨_, rfl⟩⟩)
    have hmem_prod : (pointRep hR hSR u n₀, pointRep hR hSR v n₀) ∈ F₀ ×ˢ F₀ :=
      Finset.mem_product.mpr ⟨hu0, hv0⟩
    have hsup_nn : nndist (f (pointRep hR hSR u n₀)) (f (pointRep hR hSR v n₀)) ≤ B₀ :=
      Finset.le_sup (f := fun p : S × S ↦ nndist (f p.1) (f p.2)) hmem_prod
    have hsup : dist (f (pointRep hR hSR u n₀)) (f (pointRep hR hSR v n₀)) ≤ (B₀ : ℝ) := by
      exact_mod_cast hsup_nn
    have htu := dist_comm (f (pointRep hR hSR u n₀)) (f u) ▸ htail u hu n₀ le_rfl
    have htv := htail v hv n₀ le_rfl
    have htot : dist (f u) (f v) ≤ D₀ := by
      dsimp [D₀]
      linarith [dist_triangle4 (f u) (f (pointRep hR hSR u n₀)) (f (pointRep hR hSR v n₀)) (f v)]
    exact htot.trans (Real.le_coe_toNNReal D₀)

private lemma dist_le_of_continuous_of_levelGood {d : ℕ} {E : Type*} [PseudoMetricSpace E]
    {S : Set (EuclideanSpace ℝ (Fin d))} {R γ : ℝ}
    (hR : 0 < R) (hγ : 0 < γ) (hSR : ∀ s : S, ∀ i : Fin d, -R ≤ s.1 i ∧ s.1 i < R)
    {f : S → E} (hf : Continuous f) {n₀ : ℕ}
    (hgood : ∀ n, n₀ ≤ n → levelGoodProp S hR γ f n)
    {u v : S} (huv : dist u v ≤ 2 * R * (2⁻¹ : ℝ) ^ n₀) :
    dist (f u) (f v) ≤ (2 * (1 - (2⁻¹ : ℝ) ^ γ)⁻¹ + 1) * R ^ (-γ) * dist u v ^ γ := by
  refine dist_le_of_tail_and_neighbor hR hγ hSR hgood (A := Set.univ) (fun s _ N hN ↦ ?_)
    trivial trivial huv
  have hlim : Tendsto (fun K : ℕ ↦ dist (f (pointRep hR hSR s N)) (f (pointRep hR hSR s (K + N))))
      atTop (𝓝 (dist (f (pointRep hR hSR s N)) (f s))) :=
    Filter.Tendsto.dist tendsto_const_nhds
      ((hf.tendsto s).comp ((tendsto_pointRep hR hSR s).comp (tendsto_add_atTop_nat N)))
  exact le_of_tendsto' hlim fun K ↦ by
    simpa only [Nat.add_comm] using dist_pointRep_add_le hR hγ hSR hgood s hN K

private lemma measure_pair_ge_le {Ω E : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [PseudoMetricSpace E] {d : ℕ} {S : Set (EuclideanSpace ℝ (Fin d))}
    {R p q γ : ℝ} {M : ℝ≥0} {X : S → Ω → E}
    (hR : 0 < R) (hp : 0 < p) (hq : 0 ≤ q)
    (hmeas : ∀ s t : S, AEMeasurable (fun ω ↦ edist (X s ω) (X t ω)) P)
    (hkol : ∀ s t : S, ∫⁻ ω, edist (X s ω) (X t ω) ^ p ∂P ≤ (M : ℝ≥0∞) * edist s t ^ q)
    {u v : S} {n : ℕ} (huv : dist u v ≤ 4 * R * √(d : ℝ) * (2⁻¹ : ℝ) ^ n) :
    P {ω | (2⁻¹ : ℝ) ^ ((n : ℝ) * γ) ≤ dist (X u ω) (X v ω)} ≤
      ((M : ℝ≥0∞) * ENNReal.ofReal (4 * R * √(d : ℝ)) ^ q) *
        ENNReal.ofReal ((2⁻¹ : ℝ) ^ ((n : ℝ) * (q - p * γ))) := by
  have hε_pos : 0 < (2⁻¹ : ℝ) ^ ((n : ℝ) * γ) := by positivity
  set ε : ℝ≥0∞ := ENNReal.ofReal ((2⁻¹ : ℝ) ^ ((n : ℝ) * γ))
  have hεp_ne_zero : ε ^ p ≠ 0 :=
    (ENNReal.rpow_pos (ENNReal.ofReal_pos.mpr hε_pos) ENNReal.ofReal_ne_top).ne'
  have hεp_ne_top : ε ^ p ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg hp.le ENNReal.ofReal_ne_top
  have hset : {ω | (2⁻¹ : ℝ) ^ ((n : ℝ) * γ) ≤ dist (X u ω) (X v ω)} ⊆
      {ω | ε ^ p ≤ edist (X u ω) (X v ω) ^ p} := fun ω hω ↦
    ENNReal.rpow_le_rpow (edist_dist (X u ω) (X v ω) ▸ ENNReal.ofReal_le_ofReal hω) hp.le
  have h2nq : ENNReal.ofReal ((2⁻¹ : ℝ) ^ n) ^ q =
      ENNReal.ofReal ((2⁻¹ : ℝ) ^ ((n : ℝ) * q)) := by
    rw [ENNReal.ofReal_rpow_of_pos (by positivity), ← Real.rpow_natCast (2⁻¹ : ℝ) n,
      ← Real.rpow_mul (by norm_num)]
  have hed_uv : edist u v ^ q ≤
      ENNReal.ofReal (4 * R * √(d : ℝ)) ^ q * ENNReal.ofReal ((2⁻¹ : ℝ) ^ ((n : ℝ) * q)) := by
    have h1 : edist u v ≤ ENNReal.ofReal (4 * R * √(d : ℝ) * (2⁻¹ : ℝ) ^ n) :=
      edist_dist u v ▸ ENNReal.ofReal_le_ofReal huv
    refine (ENNReal.rpow_le_rpow h1 hq).trans_eq ?_
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.mul_rpow_of_nonneg _ _ hq, h2nq]
  have hεp_inv : (ε ^ p)⁻¹ = ENNReal.ofReal ((2⁻¹ : ℝ) ^ (-(n : ℝ) * p * γ)) := by
    rw [ENNReal.ofReal_rpow_of_pos hε_pos, ← ENNReal.ofReal_inv_of_pos (by positivity),
      ← Real.rpow_mul (by norm_num), ← Real.rpow_neg (by norm_num),
      show -((n : ℝ) * γ * p) = -(n : ℝ) * p * γ by ring]
  have hbound : (M : ℝ≥0∞) * edist u v ^ q ≤
      (M : ℝ≥0∞) * (ENNReal.ofReal (4 * R * √(d : ℝ)) ^ q *
        ENNReal.ofReal ((2⁻¹ : ℝ) ^ ((n : ℝ) * q))) := by gcongr
  refine ((measure_mono hset).trans
    (meas_ge_le_lintegral_div ((hmeas u v).pow_const p) hεp_ne_zero hεp_ne_top)).trans ?_
  refine ((ENNReal.div_le_div_right (hkol u v) (ε ^ p)).trans
    (ENNReal.div_le_div_right hbound (ε ^ p))).trans_eq ?_
  rw [div_eq_mul_inv, hεp_inv, mul_assoc, mul_assoc, ← ENNReal.ofReal_mul (by positivity),
    ← Real.rpow_add (by norm_num),
    show (n : ℝ) * q + -(n : ℝ) * p * γ = (n : ℝ) * (q - p * γ) by ring]
  ring

private lemma measure_not_levelGood_le {Ω E : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [PseudoMetricSpace E] {d : ℕ} {S : Set (EuclideanSpace ℝ (Fin d))}
    {R p q γ : ℝ} {M : ℝ≥0} {X : S → Ω → E}
    (hR : 0 < R) (hp : 0 < p) (hq : 0 ≤ q)
    (hmeas : ∀ s t : S, AEMeasurable (fun ω ↦ edist (X s ω) (X t ω)) P)
    (hkol : ∀ s t : S, ∫⁻ ω, edist (X s ω) (X t ω) ^ p ∂P ≤ (M : ℝ≥0∞) * edist s t ^ q)
    (n : ℕ) :
    P {ω | ¬ levelGoodProp S hR γ (X · ω) n} ≤
      (((2 ^ d + 3 ^ d : ℕ) : ℝ≥0∞) * (M : ℝ≥0∞) * ENNReal.ofReal (4 * R * √(d : ℝ)) ^ q) *
        ENNReal.ofReal ((2⁻¹ : ℝ) ^ (q - (d : ℝ) - p * γ)) ^ n := by
  classical
  set B₀ : ℝ≥0∞ := (M : ℝ≥0∞) * ENNReal.ofReal (4 * R * √(d : ℝ)) ^ q
  set b_n : ℝ≥0∞ := B₀ * ENNReal.ofReal ((2⁻¹ : ℝ) ^ ((n : ℝ) * (q - p * γ)))
  let E_pc : (Fin d → Fin (2 ^ (n + 1))) → Set Ω := fun β ↦
    if hβ : β ∈ ActiveGrid S R (n + 1) then
      {ω | (2⁻¹ : ℝ) ^ ((n : ℝ) * γ) ≤
        dist (X (activeRep S hR (n + 1) β hβ) ω)
          (X (activeRep S hR n (dyadicParent β) (dyadicParent_mem_activeGrid hR hβ)) ω)}
    else ∅
  let E_nb : ((Fin d → Fin (2 ^ n)) × (Fin d → Fin 3)) → Set Ω := fun p ↦
    if h : ∃ (α' : Fin d → Fin (2 ^ n)),
        (∀ i : Fin d, ((α' i).1 : ℤ) = ((p.1 i).1 : ℤ) + ((p.2 i).1 : ℤ) - 1) ∧
          p.1 ∈ ActiveGrid S R n ∧ α' ∈ ActiveGrid S R n then
      {ω | (2⁻¹ : ℝ) ^ ((n : ℝ) * γ) ≤
        dist (X (activeRep S hR n p.1 h.choose_spec.2.1) ω)
          (X (activeRep S hR n h.choose h.choose_spec.2.2) ω)}
    else ∅
  have hsub : {ω | ¬ levelGoodProp S hR γ (X · ω) n} ⊆ (⋃ β, E_pc β) ∪ (⋃ p, E_nb p) := by
    intro ω hω
    dsimp only [Set.mem_ofPred_eq, levelGoodProp] at hω
    rw [not_and_or] at hω
    rcases hω with hpc | hnb
    · push Not at hpc
      obtain ⟨β, hβ, hlt⟩ := hpc
      refine Or.inl (Set.mem_iUnion.mpr ⟨β, ?_⟩)
      dsimp only [E_pc]
      split_ifs
      exact hlt.le
    · push Not at hnb
      obtain ⟨α, α', hα, hα', hdiff, hlt⟩ := hnb
      let δ : Fin d → Fin 3 := fun i ↦
        ⟨Int.toNat (((α' i).1 : ℤ) - ((α i).1 : ℤ) + 1), by
          have := abs_le.mp (hdiff i); omega⟩
      have hδ : ∀ i : Fin d, ((α' i).1 : ℤ) = ((α i).1 : ℤ) + ((δ i).1 : ℤ) - 1 := fun i ↦ by
        have := abs_le.mp (hdiff i); dsimp [δ]; omega
      have hex : ∃ (α'' : Fin d → Fin (2 ^ n)),
          (∀ i : Fin d, ((α'' i).1 : ℤ) = ((α i).1 : ℤ) + ((δ i).1 : ℤ) - 1) ∧
            α ∈ ActiveGrid S R n ∧ α'' ∈ ActiveGrid S R n := ⟨α', hδ, hα, hα'⟩
      have hchoose_eq : hex.choose = α' := by
        funext i; apply Fin.ext
        have h1 := hex.choose_spec.1 i; have h2 := hδ i; omega
      refine Or.inr (Set.mem_iUnion.mpr ⟨(α, δ), ?_⟩)
      dsimp only [E_nb]
      split_ifs
      have hcongr : ∀ (α'' : Fin d → Fin (2 ^ n)) (hα'' : α'' ∈ ActiveGrid S R n),
          α'' = α' → activeRep S hR n α'' hα'' = activeRep S hR n α' hα' := by
        rintro _ _ rfl; rfl
      rw [hcongr _ _ hchoose_eq]; exact hlt.le
  have hpc_le (β : Fin d → Fin (2 ^ (n + 1))) : P (E_pc β) ≤ b_n := by
    dsimp [E_pc]
    split_ifs with hβ
    · refine measure_pair_ge_le hR hp hq hmeas hkol ?_
      have hmem1 := dyadicCell_succ_subset hR β (activeRep_mem_dyadicCell hR (n + 1) β hβ)
      have hmem2 := activeRep_mem_dyadicCell hR n (dyadicParent β)
        (dyadicParent_mem_activeGrid hR hβ)
      have hd := dist_le_of_mem_dyadicCell hR hmem1 hmem2
      have hnonneg : 0 ≤ R * √(d : ℝ) * (2⁻¹ : ℝ) ^ n := by positivity
      rw [Subtype.dist_eq]
      linarith
    · simp
  have hnb_le (p : (Fin d → Fin (2 ^ n)) × (Fin d → Fin 3)) : P (E_nb p) ≤ b_n := by
    dsimp [E_nb]
    split_ifs with hex
    · refine measure_pair_ge_le hR hp hq hmeas hkol ?_
      rw [Subtype.dist_eq]
      refine dist_le_of_mem_dyadicCell_neighbor hR
        (activeRep_mem_dyadicCell hR n p.1 hex.choose_spec.2.1)
        (activeRep_mem_dyadicCell hR n hex.choose hex.choose_spec.2.2) fun i ↦ ?_
      have hi := hex.choose_spec.1 i
      have hfin := (p.2 i).2
      rw [abs_le]; omega
    · simp
  have hcard_pc : Fintype.card (Fin d → Fin (2 ^ (n + 1))) = 2 ^ d * (2 ^ d) ^ n := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, pow_succ', mul_pow, pow_right_comm]
  have hcard_nb :
      Fintype.card ((Fin d → Fin (2 ^ n)) × (Fin d → Fin 3)) = 3 ^ d * (2 ^ d) ^ n := by
    rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fun, Fintype.card_fin,
      Fintype.card_fin, Fintype.card_fin, mul_comm, pow_right_comm]
  have hunion : P {ω | ¬ levelGoodProp S hR γ (X · ω) n} ≤
      (((2 ^ d + 3 ^ d) * (2 ^ d) ^ n : ℕ) : ℝ≥0∞) * b_n := by
    calc P {ω | ¬ levelGoodProp S hR γ (X · ω) n}
        ≤ P ((⋃ β, E_pc β) ∪ (⋃ p, E_nb p)) := measure_mono hsub
      _ ≤ P (⋃ β, E_pc β) + P (⋃ p, E_nb p) := measure_union_le _ _
      _ ≤ (∑ β, P (E_pc β)) + (∑ p, P (E_nb p)) :=
          add_le_add (measure_iUnion_fintype_le P E_pc) (measure_iUnion_fintype_le P E_nb)
      _ ≤ (Fintype.card (Fin d → Fin (2 ^ (n + 1))) : ℝ≥0∞) * b_n +
            (Fintype.card ((Fin d → Fin (2 ^ n)) × (Fin d → Fin 3)) : ℝ≥0∞) * b_n := by
          gcongr
          · simpa using Finset.sum_le_card_nsmul Finset.univ (fun β ↦ P (E_pc β)) b_n
              fun β _ ↦ hpc_le β
          · simpa using Finset.sum_le_card_nsmul Finset.univ (fun p ↦ P (E_nb p)) b_n
              fun p _ ↦ hnb_le p
      _ = (((2 ^ d + 3 ^ d) * (2 ^ d) ^ n : ℕ) : ℝ≥0∞) * b_n := by
          rw [hcard_pc, hcard_nb]; push_cast; ring
  refine hunion.trans_eq ?_
  have h2dn : (((2 ^ d) ^ n : ℕ) : ℝ≥0∞) = ENNReal.ofReal ((2⁻¹ : ℝ) ^ (-(n : ℝ) * (d : ℝ))) := by
    have hreal : (((2 ^ d) ^ n : ℕ) : ℝ) = (2⁻¹ : ℝ) ^ (-(n : ℝ) * (d : ℝ)) := by
      have h1 : (((2 ^ d) ^ n : ℕ) : ℝ) = ((2 : ℝ) ^ (n * d : ℕ)) := by
        rw [← pow_mul, mul_comm d n]; norm_cast
      have hexp : -(((n * d : ℕ) : ℝ)) = -(n : ℝ) * (d : ℝ) := by push_cast; ring
      rw [h1, ← Real.rpow_natCast (2 : ℝ) (n * d), ← inv_inv (2 : ℝ),
        Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num), hexp, inv_inv]
    rw [← ENNReal.ofReal_natCast, hreal]
  have hpow_r : ENNReal.ofReal ((2⁻¹ : ℝ) ^ (-(n : ℝ) * (d : ℝ))) *
      ENNReal.ofReal ((2⁻¹ : ℝ) ^ ((n : ℝ) * (q - p * γ))) =
      ENNReal.ofReal ((2⁻¹ : ℝ) ^ (q - (d : ℝ) - p * γ)) ^ n := by
    have hmul : (2⁻¹ : ℝ) ^ (-(n : ℝ) * (d : ℝ)) * (2⁻¹ : ℝ) ^ ((n : ℝ) * (q - p * γ)) =
        ((2⁻¹ : ℝ) ^ (q - (d : ℝ) - p * γ)) ^ n := by
      rw [← Real.rpow_add (by norm_num), ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      congr 1; ring
    rw [← ENNReal.ofReal_mul (by positivity), hmul, ENNReal.ofReal_pow (by positivity)]
  dsimp [b_n, B₀]
  rw [Nat.cast_mul, h2dn]
  calc (((2 ^ d + 3 ^ d : ℕ) : ℝ≥0∞) * ENNReal.ofReal ((2⁻¹ : ℝ) ^ (-(n : ℝ) * (d : ℝ)))) *
        ((M : ℝ≥0∞) * ENNReal.ofReal (4 * R * √(d : ℝ)) ^ q *
          ENNReal.ofReal ((2⁻¹ : ℝ) ^ ((n : ℝ) * (q - p * γ))))
      = (((2 ^ d + 3 ^ d : ℕ) : ℝ≥0∞) * (M : ℝ≥0∞) * ENNReal.ofReal (4 * R * √(d : ℝ)) ^ q) *
          (ENNReal.ofReal ((2⁻¹ : ℝ) ^ (-(n : ℝ) * (d : ℝ))) *
            ENNReal.ofReal ((2⁻¹ : ℝ) ^ ((n : ℝ) * (q - p * γ)))) := by ring
    _ = (((2 ^ d + 3 ^ d : ℕ) : ℝ≥0∞) * (M : ℝ≥0∞) * ENNReal.ofReal (4 * R * √(d : ℝ)) ^ q) *
          ENNReal.ofReal ((2⁻¹ : ℝ) ^ (q - (d : ℝ) - p * γ)) ^ n := by rw [hpow_r]

private lemma exists_enclosing_radius {d : ℕ} {S : Set (EuclideanSpace ℝ (Fin d))}
    (hS : Bornology.IsBounded S) :
    ∃ R : ℝ, 0 < R ∧ ∀ s : S, ∀ i : Fin d, -R ≤ s.1 i ∧ s.1 i < R := by
  obtain ⟨R₀, hR₀⟩ := hS.subset_closedBall (0 : EuclideanSpace ℝ (Fin d))
  refine ⟨max R₀ 0 + 1, by positivity, fun s i ↦ ?_⟩
  have hnorm : |s.1 i| ≤ R₀ := by
    have hs : ‖s.1‖ ≤ R₀ := by simpa using hR₀ s.2
    exact (Real.norm_eq_abs (s.1 i) ▸ PiLp.norm_apply_le s.1 i).trans hs
  rw [abs_le] at hnorm
  have hle : R₀ ≤ max R₀ 0 := le_max_left R₀ 0
  exact ⟨by linarith, by linarith⟩

end ActiveDyadicGrid

/-! ### Multivariate Kolmogorov–Chentsov modification on bounded subsets -/

section BoundedEuclideanSetModification

variable {Ω E : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  [MetricSpace E] {d : ℕ} {S : Set (EuclideanSpace ℝ (Fin d))}
  {p q : ℝ} {M : ℝ≥0} {X : S → Ω → E}

private noncomputable def kolmogorovEuclideanExp (d : ℕ) (p q : ℝ) (m : ℕ) : ℝ≥0 :=
  ((q - (d : ℝ)) / p * ((m : ℝ) + 1) / ((m : ℝ) + 2)).toNNReal

private lemma kolmogorovEuclideanExp_pos {d : ℕ} {p q : ℝ}
    (hp : 0 < p) (hq : (d : ℝ) < q) (m : ℕ) :
    0 < kolmogorovEuclideanExp d p q m := by
  have : 0 < q - (d : ℝ) := sub_pos.mpr hq
  exact Real.toNNReal_pos.mpr (by positivity)

private lemma coe_kolmogorovEuclideanExp_lt {d : ℕ} {p q : ℝ}
    (hp : 0 < p) (hq : (d : ℝ) < q) (m : ℕ) :
    (kolmogorovEuclideanExp d p q m : ℝ) < (q - (d : ℝ)) / p := by
  have h1 : 0 < (q - (d : ℝ)) / p := div_pos (sub_pos.mpr hq) hp
  rw [kolmogorovEuclideanExp, Real.coe_toNNReal _ (by positivity)]
  have hm : ((m : ℝ) + 1) / ((m : ℝ) + 2) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  linarith [mul_lt_mul_of_pos_left hm h1,
    show (q - (d : ℝ)) / p * ((m : ℝ) + 1) / ((m : ℝ) + 2) =
      (q - (d : ℝ)) / p * (((m : ℝ) + 1) / ((m : ℝ) + 2)) by ring]

private lemma exists_le_kolmogorovEuclideanExp {d : ℕ} {p q : ℝ}
    (hp : 0 < p) (hq : (d : ℝ) < q) {γ : ℝ≥0} (hγ : (γ : ℝ) < (q - (d : ℝ)) / p) :
    ∃ m : ℕ, γ ≤ kolmogorovEuclideanExp d p q m := by
  have hgap : 0 < (q - (d : ℝ)) / p - (γ : ℝ) := sub_pos.mpr hγ
  obtain ⟨m, hm⟩ := exists_nat_gt (((q - (d : ℝ)) / p) / ((q - (d : ℝ)) / p - (γ : ℝ)))
  refine ⟨m, ?_⟩
  have : 0 < q - (d : ℝ) := sub_pos.mpr hq
  rw [← NNReal.coe_le_coe, kolmogorovEuclideanExp, Real.coe_toNNReal _ (by positivity),
    le_div_iff₀ (by positivity : (0 : ℝ) < (m : ℝ) + 2)]
  nlinarith [(div_lt_iff₀ hgap).mp hm, γ.coe_nonneg]

private lemma ae_forall_memHolderOn_activeGridSet
    {R : ℝ} (hR : 0 < R) (hSR : ∀ s : S, ∀ i : Fin d, -R ≤ s.1 i ∧ s.1 i < R)
    (hX : IsAEKolmogorovProcess X P p q M) (hq : (d : ℝ) < q) :
    ∀ᵐ ω ∂P, ∀ m : ℕ,
      MemHolderOn (kolmogorovEuclideanExp d p q m) (X · ω) (activeGridSet S hR) := by
  rw [ae_all_iff]
  intro m
  set γm := kolmogorovEuclideanExp d p q m
  have hγ_pos : 0 < (γm : ℝ) :=
    NNReal.coe_pos.mpr (kolmogorovEuclideanExp_pos hX.p_pos hq m)
  have hγ_lt : (γm : ℝ) < (q - (d : ℝ)) / p := coe_kolmogorovEuclideanExp_lt hX.p_pos hq m
  have hexp_pos : 0 < q - (d : ℝ) - p * (γm : ℝ) := by
    linarith [(lt_div_iff₀ hX.p_pos).mp hγ_lt]
  set r : ℝ≥0∞ := ENNReal.ofReal ((2⁻¹ : ℝ) ^ (q - (d : ℝ) - p * (γm : ℝ)))
  have hr_lt_one : r < 1 := by
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr
      (Real.rpow_lt_one (by norm_num) (by norm_num) hexp_pos)
  set A : ℝ≥0∞ :=
    ((2 ^ d + 3 ^ d : ℕ) : ℝ≥0∞) * (M : ℝ≥0∞) * ENNReal.ofReal (4 * R * √(d : ℝ)) ^ q
  have hA_ne_top : A ≠ ∞ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) ENNReal.coe_ne_top)
      (ENNReal.rpow_ne_top_of_nonneg hX.q_pos.le ENNReal.ofReal_ne_top)
  have htsum : (∑' n : ℕ, P {ω | ¬ levelGoodProp S hR γm (X · ω) n}) ≠ ∞ := by
    refine ne_top_of_le_ne_top ?_
      (tsum_le_tsum (fun n ↦
        measure_not_levelGood_le hR hX.p_pos hX.q_pos.le
          (fun _ _ ↦ hX.aemeasurable_edist) hX.kolmogorovCondition n))
    rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
    exact ENNReal.mul_ne_top hA_ne_top
      (ENNReal.inv_ne_top.mpr (tsub_pos_iff_lt.mpr hr_lt_one).ne')
  filter_upwards [ae_eventually_notMem htsum] with ω hω
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.mp hω
  exact memHolderOn_activeGridSet_of_levelGood hR hγ_pos hSR
    fun n hn ↦ Classical.not_not.mp (hn₀ n hn)

variable [CompleteSpace E] [Nonempty E]

/-- **Multivariate Kolmogorov–Chentsov Hölder Modification Theorem on Bounded Euclidean Sets**:
every process `X : S → Ω → E` indexed by a bounded subset `S : Set (EuclideanSpace ℝ (Fin d))`
with values in a complete nonempty metric space `E` satisfying `IsAEKolmogorovProcess X P p q M`
with `(d : ℝ) < q` admits a `P`-modification `Y` whose sample paths are everywhere continuous and
globally `γ`-Hölder continuous on `S` for all `0 < γ < (q - d) / p`, unique up to
`Indistinguishable P` among modifications with `P`-almost-surely continuous sample paths. -/
theorem IsAEKolmogorovProcess.exists_holderModification_euclideanSet
    (hS : Bornology.IsBounded S) (hX : IsAEKolmogorovProcess X P p q M) (hq : (d : ℝ) < q) :
    ∃ Y : S → Ω → E, IsModification P X Y ∧ (∀ ω, Continuous (Y · ω)) ∧
      (∀ (ω : Ω) (γ : ℝ≥0), 0 < (γ : ℝ) → (γ : ℝ) < (q - (d : ℝ)) / p → MemHolder γ (Y · ω)) ∧
      (∀ Z : S → Ω → E, IsModification P X Z →
        (∀ᵐ ω ∂P, Continuous (Z · ω)) → Z ≡ᵐ[P] Y) := by
  classical
  have : BoundedSpace S := boundedSpace_val_set_iff.mpr hS
  obtain ⟨R, hR, hSR⟩ := exists_enclosing_radius hS
  let D := activeGridSet S hR
  have hD_dense : Dense D := dense_activeGridSet hR hSR
  have hi := isUniformInducing_val D
  have hd := hD_dense.denseRange_val
  let Good : Ω → Prop := fun ω ↦
    ∀ m : ℕ, MemHolderOn (kolmogorovEuclideanExp d p q m) (X · ω) D
  let x₀ : E := Classical.arbitrary E
  let Y : S → Ω → E := fun t ω ↦
    if Good ω then (hi.isDenseInducing hd).extend (D.domRestrict (X · ω)) t else x₀
  have hY_hold (ω : Ω) (γ : ℝ≥0) (hγ₀ : 0 < (γ : ℝ)) (hγ : (γ : ℝ) < (q - (d : ℝ)) / p) :
      MemHolder γ (Y · ω) := by
    by_cases hgood : Good ω
    · obtain ⟨m, hm⟩ := exists_le_kolmogorovEuclideanExp hX.p_pos hq hγ
      obtain ⟨C, hC⟩ := hgood m
      have hm_pos : 0 < kolmogorovEuclideanExp d p q m := (NNReal.coe_pos.mp hγ₀).trans_le hm
      obtain ⟨g, hg_hold, hg_eq⟩ := hC.extend_of_dense hD_dense
      have hu := hC.holderWith.uniformContinuous hm_pos
      set ext_fn := (hi.isDenseInducing hd).extend (D.domRestrict (X · ω))
      have hext_eq : EqOn ext_fn (X · ω) D :=
        fun s hs ↦ uniformly_extend_of_ind hi hd hu ⟨s, hs⟩
      have hg_ext : ext_fn = g := Continuous.ext_on hD_dense
        (uniformContinuous_uniformly_extend hi hd hu).continuous (hg_hold.continuous hm_pos)
        (hext_eq.trans hg_eq)
      have hpath : (Y · ω) = g := funext fun t ↦ by
        change (if Good ω then ext_fn t else x₀) = g t
        rw [ite_eq_left hgood, hg_ext]
      rw [hpath]
      exact hg_hold.memHolder.of_le hm
    · have hpath : (Y · ω) = fun _ ↦ x₀ := funext fun t ↦ by
        dsimp only [Y]; rw [ite_eq_right hgood]
      rw [hpath]; exact memHolder_const'
  have hY_cont (ω : Ω) : Continuous (Y · ω) := by
    have hpos := kolmogorovEuclideanExp_pos hX.p_pos hq 0
    obtain ⟨_, hC⟩ := hY_hold ω (kolmogorovEuclideanExp d p q 0)
      (NNReal.coe_pos.mpr hpos) (coe_kolmogorovEuclideanExp_lt hX.p_pos hq 0)
    exact hC.continuous hpos
  have hY_mod : IsModification P X Y := isModification_iff.mpr fun t ↦ by
    have hseq_tendsto := tendsto_pointRep hR hSR t
    have hseq_mem := pointRep_mem_activeGridSet hR hSR t
    obtain ⟨ns, hns_mono, hns_ae⟩ :=
      ((isContinuousInMeasureAt_iff_tendstoInMeasure.mp (hX.isContinuousInMeasureAt t)).comp
        hseq_tendsto).exists_seq_tendsto_ae
    filter_upwards [ae_forall_memHolderOn_activeGridSet hR hSR hX hq, hns_ae] with ω hgood hω_lim
    obtain ⟨C, hC⟩ := hgood 0
    have hu := hC.holderWith.uniformContinuous (kolmogorovEuclideanExp_pos hX.p_pos hq 0)
    have hext_eq (k : ℕ) : Y (pointRep hR hSR t (ns k)) ω = X (pointRep hR hSR t (ns k)) ω := by
      dsimp only [Y, D]
      rw [ite_eq_left hgood]
      exact uniformly_extend_of_ind hi hd hu ⟨pointRep hR hSR t (ns k), hseq_mem (ns k)⟩
    exact tendsto_nhds_unique hω_lim ((((hY_cont ω).tendsto t).comp
      (hseq_tendsto.comp hns_mono.tendsto_atTop)).congr hext_eq)
  exact ⟨Y, hY_mod, hY_cont, hY_hold, fun _ hZ hZc ↦
    (hZ.symm.trans hY_mod).indistinguishable_of_continuous hZc (.of_forall hY_cont)⟩

/-- Canonical Hölder-continuous modification on a bounded subset
`S : Set (EuclideanSpace ℝ (Fin d))` associated with `hX : IsAEKolmogorovProcess X P p q M` for
`(d : ℝ) < q`. -/
noncomputable def IsAEKolmogorovProcess.holderModificationEuclideanSet
    (hS : Bornology.IsBounded S) (hX : IsAEKolmogorovProcess X P p q M) (hq : (d : ℝ) < q) :
    S → Ω → E :=
  (hX.exists_holderModification_euclideanSet hS hq).choose

/-- Unfolded definition of `IsAEKolmogorovProcess.holderModificationEuclideanSet`. -/
theorem IsAEKolmogorovProcess.holderModificationEuclideanSet_def
    (hS : Bornology.IsBounded S) (hX : IsAEKolmogorovProcess X P p q M) (hq : (d : ℝ) < q) :
    hX.holderModificationEuclideanSet hS hq =
      (hX.exists_holderModification_euclideanSet hS hq).choose := by
  rfl

/-- `hX.holderModificationEuclideanSet hS hq` is a `P`-modification of `X` on `S`. -/
theorem IsAEKolmogorovProcess.isModification_holderModificationEuclideanSet
    (hS : Bornology.IsBounded S) (hX : IsAEKolmogorovProcess X P p q M) (hq : (d : ℝ) < q) :
    IsModification P X (hX.holderModificationEuclideanSet hS hq) := by
  exact (hX.exists_holderModification_euclideanSet hS hq).choose_spec.1

/-- Every sample path of `hX.holderModificationEuclideanSet hS hq` is continuous on `S`. -/
theorem IsAEKolmogorovProcess.continuous_holderModificationEuclideanSet
    (hS : Bornology.IsBounded S) (hX : IsAEKolmogorovProcess X P p q M) (hq : (d : ℝ) < q)
    (ω : Ω) :
    Continuous (hX.holderModificationEuclideanSet hS hq · ω) := by
  exact (hX.exists_holderModification_euclideanSet hS hq).choose_spec.2.1 ω

/-- Every sample path of `hX.holderModificationEuclideanSet hS hq` is globally `γ`-Hölder on `S`
for every `γ` satisfying `0 < (γ : ℝ)` and `(γ : ℝ) < (q - d) / p`. -/
theorem IsAEKolmogorovProcess.memHolder_holderModificationEuclideanSet
    (hS : Bornology.IsBounded S) (hX : IsAEKolmogorovProcess X P p q M) (hq : (d : ℝ) < q)
    (ω : Ω) {γ : ℝ≥0} (hγ₀ : 0 < (γ : ℝ)) (hγ : (γ : ℝ) < (q - (d : ℝ)) / p) :
    MemHolder γ (hX.holderModificationEuclideanSet hS hq · ω) := by
  exact (hX.exists_holderModification_euclideanSet hS hq).choose_spec.2.2.1 ω γ hγ₀ hγ

/-- Uniqueness of continuous modifications on `S` up to `Indistinguishable P`. -/
theorem IsAEKolmogorovProcess.indistinguishable_holderModificationEuclideanSet
    (hS : Bornology.IsBounded S) (hX : IsAEKolmogorovProcess X P p q M) (hq : (d : ℝ) < q)
    {Y : S → Ω → E} (hY_mod : IsModification P X Y) (hY_cont : ∀ᵐ ω ∂P, Continuous (Y · ω)) :
    Y ≡ᵐ[P] hX.holderModificationEuclideanSet hS hq := by
  exact (hX.exists_holderModification_euclideanSet hS hq).choose_spec.2.2.2 Y hY_mod hY_cont

end BoundedEuclideanSetModification

/-! ### Global continuous and locally Hölder modification on `EuclideanSpace ℝ (Fin d)` -/

section GlobalEuclideanModification

variable {Ω E : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  [MetricSpace E] [CompleteSpace E] [Nonempty E]

/-- **Global Continuous and Locally Hölder Modification Theorem on `EuclideanSpace ℝ (Fin d)`**:
if `X : EuclideanSpace ℝ (Fin d) → Ω → E` satisfies the almost-everywhere Kolmogorov condition on
every closed ball `Metric.closedBall 0 K` (`K : ℕ`, `1 ≤ K`) with exponents `p > 0`,
`(d : ℝ) < q`, and ball constant `M_K : ℝ≥0`, then `X` admits a `P`-modification `Y` whose sample
paths are everywhere continuous and locally `γ`-Hölder on `EuclideanSpace ℝ (Fin d)` for all
`0 < γ < (q - d) / p`, unique up to `Indistinguishable P` among modifications with `P`-almost
surely continuous sample paths. -/
theorem exists_locallyHolder_modification_euclidean
    {d : ℕ} {p q : ℝ} {X : EuclideanSpace ℝ (Fin d) → Ω → E} (hq : (d : ℝ) < q)
    (hX : ∀ K : ℕ, 1 ≤ K → ∃ M_K : ℝ≥0,
      IsAEKolmogorovProcess
        (fun x : Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (K : ℝ) ↦ X x) P p q M_K) :
    ∃ Y : EuclideanSpace ℝ (Fin d) → Ω → E,
      IsModification P X Y ∧ (∀ ω, Continuous (Y · ω)) ∧
      (∀ (ω : Ω) (γ : ℝ≥0), 0 < (γ : ℝ) → (γ : ℝ) < (q - (d : ℝ)) / p →
        MemHolderLocally γ (Y · ω)) ∧
      (∀ Z : EuclideanSpace ℝ (Fin d) → Ω → E, IsModification P X Z →
        (∀ᵐ ω ∂P, Continuous (Z · ω)) → Z ≡ᵐ[P] Y) := by
  classical
  let B (k : ℕ) : Set (EuclideanSpace ℝ (Fin d)) :=
    Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) ((k + 1 : ℕ) : ℝ)
  have hstage (k : ℕ) : ∃ Yk : B k → Ω → E,
      IsModification P (fun x : B k ↦ X x) Yk ∧ (∀ ω, Continuous (Yk · ω)) ∧
      (∀ (ω : Ω) (γ : ℝ≥0), 0 < (γ : ℝ) → (γ : ℝ) < (q - (d : ℝ)) / p →
        MemHolder γ (Yk · ω)) := by
    obtain ⟨M_k, hXk⟩ := hX (k + 1) (Nat.succ_le_succ (Nat.zero_le k))
    exact ⟨hXk.holderModificationEuclideanSet Metric.isBounded_closedBall hq,
      hXk.isModification_holderModificationEuclideanSet Metric.isBounded_closedBall hq,
      hXk.continuous_holderModificationEuclideanSet Metric.isBounded_closedBall hq,
      fun ω γ hγ₀ hγ ↦
        hXk.memHolder_holderModificationEuclideanSet Metric.isBounded_closedBall hq ω hγ₀ hγ⟩
  choose Yk hYk_mod hYk_cont hYk_hold using hstage
  have hsub_ball {k m : ℕ} (hkm : k ≤ m) : B k ⊆ B m :=
    Metric.closedBall_subset_closedBall (by exact_mod_cast Nat.add_le_add_right hkm 1)
  let Coh : Ω → Prop := fun ω ↦ ∀ k m : ℕ, ∀ hkm : k ≤ m,
    ∀ (x : EuclideanSpace ℝ (Fin d)) (hx : x ∈ B k),
      Yk k ⟨x, hx⟩ ω = Yk m ⟨x, hsub_ball hkm hx⟩ ω
  have hcompat_all : ∀ᵐ ω ∂P, Coh ω :=
    ae_all_iff.mpr fun k ↦ ae_all_iff.mpr fun m ↦ ae_all_iff.mpr fun hkm ↦ by
      let incl : B k → B m := fun x ↦ ⟨x.1, hsub_ball hkm x.2⟩
      have hincl_cont : Continuous incl := Continuous.subtype_mk continuous_subtype_val _
      have hmod_km := (hYk_mod k).symm.trans ((hYk_mod m).reindex incl)
      filter_upwards [hmod_km.indistinguishable_of_continuous (.of_forall (hYk_cont k))
        (.of_forall fun ω ↦ (hYk_cont m ω).comp hincl_cont)] with ω hω x hx
      exact hω ⟨x, hx⟩
  have hmem_ceil (x : EuclideanSpace ℝ (Fin d)) : x ∈ B ⌈‖x‖⌉₊ := by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (Nat.le_ceil ‖x‖).trans (by norm_cast; omega)
  let x₀ : E := Classical.arbitrary E
  let Y : EuclideanSpace ℝ (Fin d) → Ω → E := fun x ω ↦
    if Coh ω then Yk ⌈‖x‖⌉₊ ⟨x, hmem_ceil x⟩ ω else x₀
  have hY_eq_stage (ω : Ω) (hω : Coh ω) (N : ℕ) (x : B N) :
      Y x.1 ω = Yk N x ω := by
    dsimp only [Y]; rw [ite_eq_left hω]
    rcases le_total ⌈‖x.1‖⌉₊ N with hle | hge
    · exact hω ⌈‖x.1‖⌉₊ N hle x.1 (hmem_ceil x.1)
    · exact (hω N ⌈‖x.1‖⌉₊ hge x.1 x.2).symm
  have hY_loc (ω : Ω) (γ : ℝ≥0) (hγ₀ : 0 < (γ : ℝ)) (hγ : (γ : ℝ) < (q - (d : ℝ)) / p) :
      MemHolderLocally γ (Y · ω) := by
    by_cases hω : Coh ω
    · rw [memHolderLocally_iff]
      intro x
      set N : ℕ := ⌈‖x‖⌉₊
      have hx_lt : ‖x‖ < ((N + 1 : ℕ) : ℝ) :=
        (Nat.le_ceil ‖x‖).trans_lt (by norm_cast; omega)
      have hU_nhds : Metric.ball (0 : EuclideanSpace ℝ (Fin d)) ((N + 1 : ℕ) : ℝ) ∈ 𝓝 x :=
        Metric.isOpen_ball.mem_nhds (by simpa using hx_lt)
      obtain ⟨C, hC⟩ := hYk_hold N ω γ hγ₀ hγ
      refine ⟨Metric.ball 0 ((N + 1 : ℕ) : ℝ), hU_nhds, C, fun u hu v hv ↦ ?_⟩
      have huB : u ∈ B N := Metric.ball_subset_closedBall hu
      have hvB : v ∈ B N := Metric.ball_subset_closedBall hv
      change edist (Y u ω) (Y v ω) ≤ (C : ℝ≥0∞) * edist u v ^ (γ : ℝ)
      rw [hY_eq_stage ω hω N ⟨u, huB⟩, hY_eq_stage ω hω N ⟨v, hvB⟩]
      exact hC ⟨u, huB⟩ ⟨v, hvB⟩
    · have hconst : (Y · ω) = fun _ ↦ x₀ := funext fun x ↦ by
        dsimp only [Y]; rw [ite_eq_right hω]
      rw [hconst, memHolderLocally_iff]
      exact fun x ↦ ⟨Set.univ, Filter.univ_mem, 0, (HolderWith.const (C := 0)).holderOnWith _⟩
  obtain ⟨_, hX₁⟩ := hX 1 le_rfl
  have hY_cont (ω : Ω) : Continuous (Y · ω) := by
    have hpos := kolmogorovEuclideanExp_pos hX₁.p_pos hq 0
    exact (hY_loc ω (kolmogorovEuclideanExp d p q 0) (NNReal.coe_pos.mpr hpos)
      (coe_kolmogorovEuclideanExp_lt hX₁.p_pos hq 0)).continuous hpos
  have hY_mod : IsModification P X Y := isModification_iff.mpr fun x ↦ by
    filter_upwards [hYk_mod ⌈‖x‖⌉₊ ⟨x, hmem_ceil x⟩, hcompat_all] with ω hω_mod hω_coh
    dsimp only [Y]; rwa [ite_eq_left hω_coh]
  exact ⟨Y, hY_mod, hY_cont, hY_loc, fun _ hZ hZc ↦
    (hZ.symm.trans hY_mod).indistinguishable_of_continuous hZc (.of_forall hY_cont)⟩

/-- Direct specialization of `exists_locallyHolder_modification_euclidean` when
`X : EuclideanSpace ℝ (Fin d) → Ω → E` satisfies `IsAEKolmogorovProcess X P p q M` globally on
`EuclideanSpace ℝ (Fin d)` with `(d : ℝ) < q`. -/
theorem IsAEKolmogorovProcess.exists_locallyHolder_modification_euclidean
    {d : ℕ} {p q : ℝ} {M : ℝ≥0} {X : EuclideanSpace ℝ (Fin d) → Ω → E}
    (hX : IsAEKolmogorovProcess X P p q M) (hq : (d : ℝ) < q) :
    ∃ Y : EuclideanSpace ℝ (Fin d) → Ω → E,
      IsModification P X Y ∧ (∀ ω, Continuous (Y · ω)) ∧
      (∀ (ω : Ω) (γ : ℝ≥0), 0 < (γ : ℝ) → (γ : ℝ) < (q - (d : ℝ)) / p →
        MemHolderLocally γ (Y · ω)) ∧
      (∀ Z : EuclideanSpace ℝ (Fin d) → Ω → E, IsModification P X Z →
        (∀ᵐ ω ∂P, Continuous (Z · ω)) → Z ≡ᵐ[P] Y) := by
  exact ProbabilityTheory.exists_locallyHolder_modification_euclidean hq
    fun K _ ↦ ⟨M, hX.restrict (Metric.closedBall 0 (K : ℝ))⟩

end GlobalEuclideanModification

/-! ### Uniform Kolmogorov–Chentsov tightness in `C(T, E)` -/

section ContinuousMapTightness

/-- **Uniform Kolmogorov–Chentsov Tightness on Bounded Euclidean Domains**: let
`T : Set (EuclideanSpace ℝ (Fin d))` be bounded, `D ⊆ T` be dense, and `E` be a complete
pseudometric Borel space. Any family `S : Set (Measure C(T, E))` whose evaluation marginals along
`D` are tight and whose `p`-th increment moments satisfy a uniform Kolmogorov bound with `0 < p`
and `(d : ℝ) < q` is tight in `Measure C(T, E)`. -/
theorem isTightMeasureSet_continuousMap_of_isBounded_kolmogorov
    {d : ℕ} {T : Set (EuclideanSpace ℝ (Fin d))} {D : Set T}
    {E : Type*} [PseudoMetricSpace E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
    [MeasurableSpace C(T, E)] [OpensMeasurableSpace C(T, E)]
    {S : Set (Measure C(T, E))} {p q : ℝ} {M : ℝ≥0}
    (hT : Bornology.IsBounded T) (hD : Dense D) (hp : 0 < p) (hq : (d : ℝ) < q)
    (h_eval : ∀ t ∈ D,
      IsTightMeasureSet ((fun μ : Measure C(T, E) ↦ μ.map fun γ ↦ γ t) '' S))
    (h_kol : ∀ μ ∈ S, ∀ s t : T,
      ∫⁻ γ : C(T, E), edist (γ s) (γ t) ^ p ∂μ ≤ (M : ℝ≥0∞) * edist s t ^ q) :
    IsTightMeasureSet S := by
  refine TauCeti.isTightMeasureSet_of_map_eval_of_continuity_modulus hD h_eval ?_
  intro η hη ε hε
  obtain ⟨R, hR, hTR⟩ := exists_enclosing_radius hT
  set γ₀ := kolmogorovEuclideanExp d p q 0
  have hγ_pos : 0 < (γ₀ : ℝ) := NNReal.coe_pos.mpr (kolmogorovEuclideanExp_pos hp hq 0)
  have hγ_lt : (γ₀ : ℝ) < (q - (d : ℝ)) / p := coe_kolmogorovEuclideanExp_lt hp hq 0
  have hexp_pos : 0 < q - (d : ℝ) - p * (γ₀ : ℝ) := by linarith [(lt_div_iff₀ hp).mp hγ_lt]
  have hq_nonneg : 0 ≤ q := (Nat.cast_nonneg d).trans hq.le
  set r : ℝ≥0∞ := ENNReal.ofReal ((2⁻¹ : ℝ) ^ (q - (d : ℝ) - p * (γ₀ : ℝ)))
  have hr_lt_one : r < 1 := by
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr
      (Real.rpow_lt_one (by norm_num) (by norm_num) hexp_pos)
  set A : ℝ≥0∞ :=
    ((2 ^ d + 3 ^ d : ℕ) : ℝ≥0∞) * (M : ℝ≥0∞) * ENNReal.ofReal (4 * R * √(d : ℝ)) ^ q
  have hA_ne_top : A ≠ ∞ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) ENNReal.coe_ne_top)
      (ENNReal.rpow_ne_top_of_nonneg hq_nonneg ENNReal.ofReal_ne_top)
  set C₁ : ℝ≥0∞ := A * (1 - r)⁻¹
  have hC₁_ne_top : C₁ ≠ ∞ :=
    ENNReal.mul_ne_top hA_ne_top (ENNReal.inv_ne_top.mpr (tsub_pos_iff_lt.mpr hr_lt_one).ne')
  have hlim_tail : Tendsto (fun n₀ : ℕ ↦ C₁ * r ^ n₀) atTop (𝓝 0) := by
    simpa [mul_zero] using ENNReal.Tendsto.const_mul
      (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hr_lt_one) (Or.inr hC₁_ne_top)
  obtain ⟨n₀, hn₀⟩ := (hlim_tail.eventually (Iio_mem_nhds hε)).exists
  have hr1 : (2⁻¹ : ℝ) ^ (γ₀ : ℝ) < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) hγ_pos
  set K : ℝ := (2 * (1 - (2⁻¹ : ℝ) ^ (γ₀ : ℝ))⁻¹ + 1) * R ^ (-(γ₀ : ℝ))
  have hK_pos : 0 < K := by
    have : 0 < 1 - (2⁻¹ : ℝ) ^ (γ₀ : ℝ) := sub_pos.mpr hr1
    positivity
  set δ : ℝ := min (2 * R * (2⁻¹ : ℝ) ^ n₀) ((η / (K + 1)) ^ ((γ₀ : ℝ)⁻¹))
  have hδ_pos : 0 < δ := lt_min (by positivity) (by positivity)
  refine ⟨δ, hδ_pos, fun μ hμ ↦ ?_⟩
  have hmeas_eval (s t : T) : AEMeasurable (fun g : C(T, E) ↦ edist (g s) (g t)) μ :=
    (continuous_edist.comp
      ((continuous_eval_const s).prodMk (continuous_eval_const t))).measurable.aemeasurable
  have hbad_sub : {g : C(T, E) | ∃ s t : T, dist s t < δ ∧ η ≤ dist (g s) (g t)} ⊆
      ⋃ k : ℕ, {g : C(T, E) | ¬ levelGoodProp T hR γ₀ (fun u ↦ g u) (n₀ + k)} := by
    rintro g ⟨s, t, hst_lt, hη_le⟩
    by_contra hgood_all
    simp only [Set.mem_iUnion, mem_ofPred_eq, not_exists, Classical.not_not] at hgood_all
    have hgood : ∀ n, n₀ ≤ n → levelGoodProp T hR γ₀ (fun u ↦ g u) n := fun n hn ↦ by
      simpa [Nat.add_sub_of_le hn] using hgood_all (n - n₀)
    have hst_R : dist s t ≤ 2 * R * (2⁻¹ : ℝ) ^ n₀ := hst_lt.le.trans (min_le_left _ _)
    have hle : dist (g s) (g t) ≤ K * dist s t ^ (γ₀ : ℝ) :=
      dist_le_of_continuous_of_levelGood hR hγ_pos hTR g.continuous hgood hst_R
    have hst_η : dist s t < (η / (K + 1)) ^ ((γ₀ : ℝ)⁻¹) :=
      hst_lt.trans_le (min_le_right _ _)
    have hrpow_lt : dist s t ^ (γ₀ : ℝ) ≤ η / (K + 1) := by
      calc dist s t ^ (γ₀ : ℝ)
          ≤ ((η / (K + 1)) ^ ((γ₀ : ℝ)⁻¹)) ^ (γ₀ : ℝ) :=
            Real.rpow_le_rpow dist_nonneg hst_η.le hγ_pos.le
        _ = η / (K + 1) := by
            rw [← Real.rpow_mul (by positivity), inv_mul_cancel₀ hγ_pos.ne', Real.rpow_one]
    have hK_lt : K * dist s t ^ (γ₀ : ℝ) < η := by
      calc K * dist s t ^ (γ₀ : ℝ)
          ≤ K * (η / (K + 1)) := mul_le_mul_of_nonneg_left hrpow_lt hK_pos.le
        _ < (K + 1) * (η / (K + 1)) :=
            mul_lt_mul_of_pos_right (by linarith) (div_pos hη (by positivity))
        _ = η := mul_div_cancel₀ η (by positivity)
    linarith
  calc μ {g : C(T, E) | ∃ s t : T, dist s t < δ ∧ η ≤ dist (g s) (g t)}
      ≤ μ (⋃ k : ℕ, {g : C(T, E) | ¬ levelGoodProp T hR γ₀ (fun u ↦ g u) (n₀ + k)}) :=
        measure_mono hbad_sub
    _ ≤ ∑' k : ℕ, μ {g : C(T, E) | ¬ levelGoodProp T hR γ₀ (fun u ↦ g u) (n₀ + k)} :=
        measure_iUnion_le _
    _ ≤ ∑' k : ℕ, A * r ^ (n₀ + k) :=
        tsum_le_tsum fun k ↦
          measure_not_levelGood_le hR hp hq_nonneg hmeas_eval (h_kol μ hμ) (n₀ + k)
    _ = C₁ * r ^ n₀ := by
        have hgeom : (∑' k : ℕ, A * r ^ (n₀ + k)) = A * r ^ n₀ * ∑' k : ℕ, r ^ k := by
          rw [← ENNReal.tsum_mul_left]; congr 1 with k; rw [pow_add]; ring
        rw [hgeom, ENNReal.tsum_geometric]; dsimp [C₁]; ring
    _ ≤ ε := hn₀.le

/-- **Uniform Kolmogorov–Chentsov Tightness in `C(T, E)` for Compact Euclidean Domains**: let
`T : Set (EuclideanSpace ℝ (Fin d))` be compact (`[CompactSpace T]`) and `E` be a complete
pseudometric Borel space. Any family `S : Set (Measure C(T, E))` with tight pointwise evaluation
marginals and uniform `p`-th increment moments of order `(d : ℝ) < q` is tight in
`Measure C(T, E)`. -/
theorem isTightMeasureSet_continuousMap_of_uniform_kolmogorov
    {d : ℕ} {T : Set (EuclideanSpace ℝ (Fin d))} [CompactSpace T]
    {E : Type*} [PseudoMetricSpace E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
    [MeasurableSpace C(T, E)] [OpensMeasurableSpace C(T, E)]
    {S : Set (Measure C(T, E))} {p q : ℝ} {M : ℝ≥0}
    (hp : 0 < p) (hq : (d : ℝ) < q)
    (h_eval : ∀ t : T,
      IsTightMeasureSet ((fun μ : Measure C(T, E) ↦ μ.map fun γ ↦ γ t) '' S))
    (h_kol : ∀ μ ∈ S, ∀ s t : T,
      ∫⁻ γ : C(T, E), edist (γ s) (γ t) ^ p ∂μ ≤ (M : ℝ≥0∞) * edist s t ^ q) :
    IsTightMeasureSet S := by
  exact isTightMeasureSet_continuousMap_of_isBounded_kolmogorov
    (isCompact_iff_compactSpace.mpr inferInstance).isBounded dense_univ hp hq
    (fun t _ ↦ h_eval t) h_kol

end ContinuousMapTightness

/-! ### Concrete non-vacuity and critical-exponent sharpness witnesses -/

section SharpnessAndWitnesses

/-- **Positive Multivariate Witness (`d = 2`, `q = 4 > 2`)**: the Gaussian random linear field
`X x ω = ω * (x 0 + x 1)` on `EuclideanSpace ℝ (Fin 2)` under `gaussianReal 0 1` satisfies
`IsKolmogorovProcess X (gaussianReal 0 1) 4 4 12`, has everywhere continuous sample paths, and
takes genuinely non-constant values across `EuclideanSpace ℝ (Fin 2)`. -/
theorem exists_nontrivial_isKolmogorovProcess_euclidean_fin_two :
    ∃ X : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ,
      IsKolmogorovProcess X (gaussianReal 0 1) 4 4 12 ∧
      (∀ ω, Continuous (X · ω)) ∧
      X (WithLp.toLp 2 fun _ ↦ 1) 1 ≠ X 0 1 := by
  let X : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ := fun x ω ↦ ω * (x 0 + x 1)
  refine ⟨X, ?_, fun ω ↦ by fun_prop, ?_⟩
  · refine IsKolmogorovProcess.mk_of_secondCountableTopology (fun x ↦ by fun_prop)
      (fun x y ↦ ?_) (by norm_num) (by norm_num)
    have hcs : |(x 0 - y 0) + (x 1 - y 1)| ^ 4 ≤ 4 * dist x y ^ 4 := by
      have hdist2 : dist x y ^ 2 = (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 := by
        rw [PiLp.dist_eq_of_L2, Real.sq_sqrt (by positivity), Fin.sum_univ_two,
          Real.dist_eq, Real.dist_eq, sq_abs, sq_abs]
      have hsq : ((x 0 - y 0) + (x 1 - y 1)) ^ 2 ≤ 2 * dist x y ^ 2 := by
        rw [hdist2]
        nlinarith [sq_nonneg ((x 0 - y 0) - (x 1 - y 1))]
      have habs : |(x 0 - y 0) + (x 1 - y 1)| ^ 2 = ((x 0 - y 0) + (x 1 - y 1)) ^ 2 := sq_abs _
      calc |(x 0 - y 0) + (x 1 - y 1)| ^ 4
          = (|(x 0 - y 0) + (x 1 - y 1)| ^ 2) ^ 2 := by ring
        _ ≤ (2 * dist x y ^ 2) ^ 2 := by
            rw [habs]; exact pow_le_pow_left₀ (sq_nonneg _) hsq 2
        _ = 4 * dist x y ^ 4 := by ring
    have hint : Integrable (fun ω : ℝ ↦ |ω| ^ (4 : ℝ)) (gaussianReal 0 1) :=
      integrable_abs_rpow_gaussianReal 1 (by norm_num)
    have hmom : ∫⁻ ω : ℝ, ENNReal.ofReal (|ω| ^ (4 : ℝ)) ∂gaussianReal 0 1 = 3 := by
      rw [← ofReal_integral_eq_lintegral_ofReal hint
        (.of_forall fun _ ↦ Real.rpow_nonneg (abs_nonneg _) 4),
        ← stdGaussianAbsMoment_def, stdGaussianAbsMoment_four]
      norm_num
    have hpt (ω : ℝ) : edist (X x ω) (X y ω) ^ (4 : ℝ) ≤
        ENNReal.ofReal (|ω| ^ (4 : ℝ)) * ((4 : ℝ≥0∞) * edist x y ^ (4 : ℝ)) := by
      have hsub : X x ω - X y ω = ω * ((x 0 - y 0) + (x 1 - y 1)) := by dsimp [X]; ring
      have hr4 :
          |(x 0 - y 0) + (x 1 - y 1)| ^ (4 : ℝ) = |(x 0 - y 0) + (x 1 - y 1)| ^ (4 : ℕ) := by
        rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      have hd4 : ENNReal.ofReal (dist x y ^ (4 : ℕ)) = edist x y ^ (4 : ℝ) := by
        rw [ENNReal.ofReal_pow dist_nonneg, ← edist_dist,
          show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast]
      rw [edist_dist, Real.dist_eq, hsub, abs_mul,
        ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
        Real.mul_rpow (abs_nonneg ω) (abs_nonneg _), hr4, ENNReal.ofReal_mul (by positivity)]
      gcongr
      calc ENNReal.ofReal (|(x 0 - y 0) + (x 1 - y 1)| ^ 4)
          ≤ ENNReal.ofReal (4 * dist x y ^ 4) := ENNReal.ofReal_le_ofReal hcs
        _ = (4 : ℝ≥0∞) * edist x y ^ (4 : ℝ) := by
            rw [ENNReal.ofReal_mul (by norm_num), show ENNReal.ofReal 4 = (4 : ℝ≥0∞) by norm_num,
              hd4]
    calc ∫⁻ ω, edist (X x ω) (X y ω) ^ (4 : ℝ) ∂gaussianReal 0 1
        ≤ ∫⁻ ω, ENNReal.ofReal (|ω| ^ (4 : ℝ)) * ((4 : ℝ≥0∞) * edist x y ^ (4 : ℝ))
            ∂gaussianReal 0 1 := lintegral_mono hpt
      _ = (∫⁻ ω, ENNReal.ofReal (|ω| ^ (4 : ℝ)) ∂gaussianReal 0 1) *
            ((4 : ℝ≥0∞) * edist x y ^ (4 : ℝ)) := lintegral_mul_const _ (by fun_prop)
      _ = ((12 : ℝ≥0) : ℝ≥0∞) * edist x y ^ (4 : ℝ) := by
          rw [hmom, ← mul_assoc]; norm_num
  · dsimp [X]
    norm_num

/-- **Critical-Exponent Sharpness Witness (`q = d = 1` Fails)**: on the compact ball
`S = Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1`, there exist a probability measure `P` on
`ℝ` and a process `X : S → ℝ → ℝ` satisfying `IsKolmogorovProcess X P p 1 1` for every `0 < p`
(at the critical threshold `q = 1 = (1 : ℕ)`), yet `X` admits no `P`-modification with
`P`-almost-surely continuous sample paths. -/
theorem exists_isKolmogorovProcess_euclidean_threshold_not_continuous :
    let S := Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1
    ∃ (P : Measure ℝ) (X : S → ℝ → ℝ), IsProbabilityMeasure P ∧
      (∀ p : ℝ, 0 < p → IsKolmogorovProcess X P p 1 1) ∧
      ¬ ∃ Y : S → ℝ → ℝ, IsModification P X Y ∧ ∀ᵐ ω ∂P, Continuous (Y · ω) := by
  classical
  dsimp only
  set S := Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1
  let P : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1)
  have hP_prob : IsProbabilityMeasure P := ⟨by
    rw [Measure.restrict_apply_univ, Real.volume_Icc]; norm_num⟩
  let X : S → ℝ → ℝ := fun s ω ↦ if ω ≤ s.1 0 then 1 else 0
  refine ⟨P, X, hP_prob, fun p hp ↦ ?_, ?_⟩
  · refine IsKolmogorovProcess.mk_of_secondCountableTopology
      (fun s ↦ Measurable.ite measurableSet_Iic measurable_const measurable_const)
      (fun s t ↦ ?_) hp zero_lt_one
    have hsymm {u v : S} (huv : u.1 0 ≤ v.1 0) :
        ∫⁻ ω, edist (X u ω) (X v ω) ^ p ∂P ≤ (1 : ℝ≥0) * edist u v ^ (1 : ℝ) := by
      have hfn (ω : ℝ) : edist (X u ω) (X v ω) ^ p =
          (Ioc (u.1 0) (v.1 0)).indicator (fun _ ↦ (1 : ℝ≥0∞)) ω := by
        by_cases h1 : ω ≤ u.1 0
        · have h2 : ω ≤ v.1 0 := h1.trans huv
          have hnot : ω ∉ Ioc (u.1 0) (v.1 0) := fun h ↦ h.1.not_ge h1
          dsimp only [X]
          rw [ite_eq_left h1, ite_eq_left h2, edist_self, ENNReal.zero_rpow_of_pos hp,
            Set.indicator_of_notMem hnot]
        · by_cases h2 : ω ≤ v.1 0
          · have hmem : ω ∈ Ioc (u.1 0) (v.1 0) := ⟨not_le.mp h1, h2⟩
            dsimp only [X]
            rw [ite_eq_right h1, ite_eq_left h2, edist_dist, Real.dist_eq,
              Set.indicator_of_mem hmem]
            norm_num
          · have hnot : ω ∉ Ioc (u.1 0) (v.1 0) := fun h ↦ h2 h.2
            dsimp only [X]
            rw [ite_eq_right h1, ite_eq_right h2, edist_self, ENNReal.zero_rpow_of_pos hp,
              Set.indicator_of_notMem hnot]
      have hdist : dist u v = v.1 0 - u.1 0 := by
        rw [Subtype.dist_eq, PiLp.dist_eq_of_L2, Fin.sum_univ_one, Real.dist_eq, sq_abs,
          Real.sqrt_sq_eq_abs, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr huv)]
      calc ∫⁻ ω, edist (X u ω) (X v ω) ^ p ∂P
          = ∫⁻ ω, (Ioc (u.1 0) (v.1 0)).indicator (fun _ ↦ (1 : ℝ≥0∞)) ω ∂P :=
            lintegral_congr hfn
        _ = P (Ioc (u.1 0) (v.1 0)) := lintegral_indicator_one measurableSet_Ioc
        _ ≤ volume (Ioc (u.1 0) (v.1 0)) := Measure.restrict_apply_le _ _
        _ = ENNReal.ofReal (v.1 0 - u.1 0) := Real.volume_Ioc
        _ = (1 : ℝ≥0) * edist u v ^ (1 : ℝ) := by
            rw [ENNReal.coe_one, one_mul, ENNReal.rpow_one, edist_dist, hdist]
    rcases le_total (s.1 0) (t.1 0) with hst | hts
    · exact hsymm hst
    · simpa [edist_comm] using hsymm hts
  · rintro ⟨Y, hY_mod, hY_cont⟩
    let pt (r : ℝ) (hr : r ∈ Icc (0 : ℝ) 1) : S :=
      ⟨WithLp.toLp 2 fun _ ↦ r, by
        rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq, Fin.sum_univ_one,
          Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs, abs_of_nonneg hr.1]
        exact hr.2⟩
    let clamp (q : ℚ) : ℝ := max 0 (min 1 (q : ℝ))
    have hclamp_mem (q : ℚ) : clamp q ∈ Icc (0 : ℝ) 1 :=
      ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
    have hae_rat : ∀ᵐ ω ∂P, ∀ q : ℚ, Y (pt (clamp q) (hclamp_mem q)) ω =
        X (pt (clamp q) (hclamp_mem q)) ω :=
      ae_all_iff.mpr fun q ↦ (hY_mod (pt (clamp q) (hclamp_mem q))).symm
    have h0_mem : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
    have h1_mem : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
    let G : Set ℝ := {ω | Continuous (Y · ω) ∧
      Y (pt 0 h0_mem) ω = X (pt 0 h0_mem) ω ∧
      Y (pt 1 h1_mem) ω = X (pt 1 h1_mem) ω ∧
      (∀ q : ℚ, Y (pt (clamp q) (hclamp_mem q)) ω = X (pt (clamp q) (hclamp_mem q)) ω)}
    have hae_G : ∀ᵐ ω ∂P, ω ∈ G := by
      filter_upwards [hY_cont, (hY_mod (pt 0 h0_mem)).symm, (hY_mod (pt 1 h1_mem)).symm, hae_rat]
        with ω h1 h2 h3 h4
      exact ⟨h1, h2, h3, h4⟩
    have hIoo_pos : P (Ioo (0 : ℝ) 1) ≠ 0 := by
      rw [Measure.restrict_apply measurableSet_Ioo, inter_eq_left.mpr Ioo_subset_Icc_self,
        Real.volume_Ioo]
      norm_num
    have hne : (Ioo (0 : ℝ) 1 ∩ G).Nonempty := by
      refine MeasureTheory.nonempty_of_measure_ne_zero (μ := P) fun hzero ↦ hIoo_pos ?_
      have hcov : Ioo (0 : ℝ) 1 ⊆ (Ioo (0 : ℝ) 1 ∩ G) ∪ Gᶜ := fun x hx ↦
        if hxG : x ∈ G then Or.inl ⟨hx, hxG⟩ else Or.inr hxG
      have hGc : P Gᶜ = 0 := mem_ae_iff.mp hae_G
      exact le_antisymm ((measure_mono hcov).trans
        ((measure_union_le _ _).trans (by rw [hzero, hGc, add_zero]))) zero_le
    obtain ⟨ω, hω_Ioo, hω_cont, hω0, hω1, hωq⟩ := hne
    let clampReal (r : ℝ) : S :=
      pt (max 0 (min 1 r)) ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
    let g : ℝ → ℝ := fun r ↦ Y (clampReal r) ω
    have hg_cont : Continuous g := by
      refine hω_cont.comp (Continuous.subtype_mk ?_ _)
      exact (PiLp.continuous_toLp 2 _).comp
        (continuous_pi fun _ ↦ continuous_const.max (continuous_const.min continuous_id))
    have hg_val (r : ℝ) : g r = 0 ∨ g r = 1 := by
      have hclosed : IsClosed (g ⁻¹' ({0, 1} : Set ℝ)) :=
        (isClosed_singleton.union isClosed_singleton).preimage hg_cont
      have hsub : Set.range ((↑) : ℚ → ℝ) ⊆ g ⁻¹' ({0, 1} : Set ℝ) := by
        rintro _ ⟨q, rfl⟩
        change Y (pt (clamp q) (hclamp_mem q)) ω ∈ ({0, 1} : Set ℝ)
        rw [hωq q]; dsimp [X]; split_ifs <;> simp
      have hmem := (hclosed.closure_subset_iff.mpr hsub)
        ((Rat.denseRange_cast (𝕜 := ℝ)).closure_eq ▸ Set.mem_univ r)
      simpa using hmem
    have hg0 : g 0 = 0 := by
      have hpt0 : clampReal 0 = pt 0 h0_mem := Subtype.ext (by ext i; simp [clampReal, pt])
      change Y (clampReal 0) ω = 0
      rw [hpt0, hω0]; dsimp [X, pt]; rw [ite_eq_right (not_le.mpr hω_Ioo.1)]
    have hg1 : g 1 = 1 := by
      have hpt1 : clampReal 1 = pt 1 h1_mem := Subtype.ext (by ext i; simp [clampReal, pt])
      change Y (clampReal 1) ω = 1
      rw [hpt1, hω1]; dsimp [X, pt]; rw [ite_eq_left hω_Ioo.2.le]
    have hivt : (1 / 2 : ℝ) ∈ g '' Icc (0 : ℝ) 1 :=
      intermediate_value_Icc zero_le_one hg_cont.continuousOn (by rw [hg0, hg1]; norm_num)
    obtain ⟨t, _, hgt⟩ := hivt
    rcases hg_val t with ht0 | ht1 <;> linarith

end SharpnessAndWitnesses

end ProbabilityTheory
