module

public import Mathlib.Analysis.Convex.DoublyStochasticMatrix
public import TauCeti.Probability.Distributions.Uniform.Basic
public import TauCeti.Probability.Distributions.Weibull.Basic

import Mathlib.Analysis.Convex.Birkhoff

/-!
# Finite Bipartite Assignment Matchings and Independent Power-Law Ensembles

This module develops the combinatorial, linear-programming relaxation, and probabilistic
foundations of the random assignment problem on finite complete bipartite graphs:

1. **Finite bipartite matchings and minimum assignment cost**: the total matching weight
   `ProbabilityTheory.matchingCost` of a permutation $\sigma \in \mathfrak{S}_\iota$ on a finite
   index type $\iota$ and the minimum perfect-matching cost `ProbabilityTheory.minAssignmentCost`,
   together with finite-infimum representations, optimality characterizations, monotonicity,
   positive homogeneity, global $L^1$-Lipschitz and product-topology continuity, measurability of
   random minimum matchings, and closed-form evaluations on empty, singleton, and two-element index
   types.
2. **Birkhoff–von Neumann polytope relaxation and weak LP duality**: equality between
   `ProbabilityTheory.minAssignmentCost` and the linear-programming infimum of
   $\sum_{i,j} w(i,j) M_{i,j}$ over the Birkhoff polytope `doublyStochastic ℝ ι` of doubly
   stochastic matrices, together with dual vertex-potential lower bounds
   $\sum_i u(i) + \sum_j v(j) \le M(w)$ whenever $u(i) + v(j) \le w(i,j)$.
3. **Independent nonnegative assignment ensembles and power-law lower tails**: the i.i.d.
   nonnegative array predicate `ProbabilityTheory.IsIIDNonnegAssignment` on arbitrary index types,
   its canonical product-measure realization `ProbabilityTheory.canonicalIIDMeasure` and
   coordinate projections `ProbabilityTheory.canonicalIIDEntry`, distributional invariance of
   rescaled minimum assignment costs across sample spaces, and the small-edge power-law lower-tail
   condition `ProbabilityTheory.HasPowerLawLowerTail` ($\mu((-\infty, x]) / x^d \to 1$ as
   $x \to 0^+$), verified for `TauCeti.Probability.weibullMeasure d 1`,
   `ProbabilityTheory.expMeasure 1`, and `TauCeti.Probability.uniformMeasure 0 1`.

## Main declarations

- `ProbabilityTheory.matchingCost`, `ProbabilityTheory.minAssignmentCost`: permutation matching
  cost and minimum perfect-matching cost over `[Fintype ι]`.
- `ProbabilityTheory.minAssignmentCost_le_sum_of_mem_doublyStochastic`,
  `ProbabilityTheory.exists_mem_doublyStochastic_sum_eq_minAssignmentCost`,
  `ProbabilityTheory.minAssignmentCost_eq_sInf_doublyStochastic`,
  `ProbabilityTheory.sum_add_sum_le_minAssignmentCost`: Birkhoff polytope relaxation and weak
  linear-programming duality.
- `ProbabilityTheory.IsIIDNonnegAssignment`, `ProbabilityTheory.canonicalIIDMeasure`,
  `ProbabilityTheory.canonicalIIDEntry`, `ProbabilityTheory.map_canonicalIID_eq`,
  `ProbabilityTheory.measure_rescaledMinAssignmentCost_eq_canonical`: i.i.d. nonnegative assignment
  ensembles and canonical product-space transfer.
- `ProbabilityTheory.HasPowerLawLowerTail`,
  `ProbabilityTheory.hasPowerLawLowerTail_weibullMeasure`,
  `ProbabilityTheory.hasPowerLawLowerTail_expMeasure_one`,
  `ProbabilityTheory.hasPowerLawLowerTail_uniformMeasure_zero_one`: small-edge power-law lower
  tails and standard Weibull, exponential, and uniform realizations.
-/

@[expose] public section

namespace ProbabilityTheory

/-! ### Finite bipartite matchings and minimum assignment cost -/

section FiniteAssignmentMatching

open MeasureTheory

/-- Total weight $\sum_{i \in \iota} w(i, \sigma(i))$ of the perfect matching associated with a
bijection $\sigma \in \mathfrak{S}_\iota$ on a finite index type $\iota$ under edge-weight array
$w : \iota \to \iota \to \mathbb{R}$. -/
def matchingCost {ι : Type*} [Fintype ι] (w : ι → ι → ℝ) (σ : Equiv.Perm ι) : ℝ :=
  ∑ i : ι, w i (σ i)

/-- Evaluation formula for `matchingCost w σ`. -/
@[simp, grind =]
lemma matchingCost_apply {ι : Type*} [Fintype ι] (w : ι → ι → ℝ) (σ : Equiv.Perm ι) :
    matchingCost w σ = ∑ i : ι, w i (σ i) := rfl

/-- Function-level definition of `matchingCost w`. -/
lemma matchingCost_def {ι : Type*} [Fintype ι] (w : ι → ι → ℝ) :
    matchingCost w = fun σ ↦ ∑ i : ι, w i (σ i) := rfl

/-- Matching cost of the identity permutation equals the diagonal sum $\sum_i w(i, i)$. -/
lemma matchingCost_refl {ι : Type*} [Fintype ι] (w : ι → ι → ℝ) :
    matchingCost w (Equiv.refl ι) = ∑ i : ι, w i i := by
  simp

/-- Matching cost of the zero edge-weight array is zero. -/
lemma matchingCost_zero {ι : Type*} [Fintype ι] (σ : Equiv.Perm ι) :
    matchingCost (0 : ι → ι → ℝ) σ = 0 := by
  simp

/-- Additivity of `matchingCost` in the edge-weight array. -/
lemma matchingCost_add {ι : Type*} [Fintype ι] (w₁ w₂ : ι → ι → ℝ) (σ : Equiv.Perm ι) :
    matchingCost (w₁ + w₂) σ = matchingCost w₁ σ + matchingCost w₂ σ := by
  simp [Finset.sum_add_distrib]

/-- Homogeneity of `matchingCost` under scalar multiplication. -/
lemma matchingCost_smul {ι : Type*} [Fintype ι] (c : ℝ) (w : ι → ι → ℝ) (σ : Equiv.Perm ι) :
    matchingCost (c • w) σ = c * matchingCost w σ := by
  simp [Finset.mul_sum]

/-- Pointwise monotonicity of `matchingCost` in the edge-weight array. -/
lemma matchingCost_mono {ι : Type*} [Fintype ι] {w₁ w₂ : ι → ι → ℝ}
    (h : ∀ i j, w₁ i j ≤ w₂ i j) (σ : Equiv.Perm ι) :
    matchingCost w₁ σ ≤ matchingCost w₂ σ :=
  Finset.sum_le_sum fun i _ ↦ h i (σ i)

/-- Minimum perfect-matching cost $\min_{\sigma \in \mathfrak{S}_\iota} \sum_{i \in \iota}
w(i, \sigma(i))$ on a finite index type $\iota$, defined as the infimum `sInf` of `matchingCost w`
over the nonempty finite symmetric group `Equiv.Perm ι` ($0$ when $\iota$ is empty). -/
noncomputable def minAssignmentCost {ι : Type*} [Fintype ι] (w : ι → ι → ℝ) : ℝ :=
  sInf (Set.range (matchingCost w))

/-- Evaluation formula for `minAssignmentCost w` as the infimum of `matchingCost w`. -/
@[simp, grind =]
lemma minAssignmentCost_apply {ι : Type*} [Fintype ι] (w : ι → ι → ℝ) :
    minAssignmentCost w = sInf (Set.range (matchingCost w)) := rfl

/-- Function-level definition of `minAssignmentCost`. -/
lemma minAssignmentCost_def {ι : Type*} [Fintype ι] :
    minAssignmentCost (ι := ι) = fun w ↦ sInf (Set.range (matchingCost w)) := rfl

/-- Representation of `minAssignmentCost w` as a nonempty finite infimum `Finset.inf'`. -/
lemma minAssignmentCost_eq_inf' {ι : Type*} [Fintype ι] [DecidableEq ι] (w : ι → ι → ℝ) :
    minAssignmentCost w = Finset.univ.inf' Finset.univ_nonempty (matchingCost w) := by
  rw [minAssignmentCost_apply, Finset.inf'_eq_csInf_image, Finset.coe_univ, Set.image_univ]

/-- Every permutation matching has cost at least `minAssignmentCost w`. -/
theorem minAssignmentCost_le_matchingCost {ι : Type*} [Fintype ι]
    (w : ι → ι → ℝ) (σ : Equiv.Perm ι) :
    minAssignmentCost w ≤ matchingCost w σ := by
  classical
  rw [minAssignmentCost_eq_inf']
  exact Finset.inf'_le (matchingCost w) (Finset.mem_univ σ)

/-- Universal lower-bound characterization of `minAssignmentCost w`. -/
theorem le_minAssignmentCost_iff {ι : Type*} [Fintype ι] {c : ℝ} {w : ι → ι → ℝ} :
    c ≤ minAssignmentCost w ↔ ∀ σ : Equiv.Perm ι, c ≤ matchingCost w σ := by
  classical
  rw [minAssignmentCost_eq_inf', Finset.le_inf'_iff]
  simp

/-- Existence of an optimal perfect matching attaining `minAssignmentCost w`. -/
theorem exists_matchingCost_eq_minAssignmentCost {ι : Type*} [Fintype ι] (w : ι → ι → ℝ) :
    ∃ σ : Equiv.Perm ι, matchingCost w σ = minAssignmentCost w := by
  classical
  obtain ⟨σ, _, hσ⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (matchingCost w)
  exact ⟨σ, by rw [minAssignmentCost_eq_inf', hσ]⟩

/-- Upper bound on `minAssignmentCost w` by the identity matching $\sum_i w(i, i)$. -/
theorem minAssignmentCost_le_sum_diag {ι : Type*} [Fintype ι] (w : ι → ι → ℝ) :
    minAssignmentCost w ≤ ∑ i : ι, w i i := by
  simpa using minAssignmentCost_le_matchingCost w (Equiv.refl ι)

/-- Minimum assignment cost of the zero edge-weight array is zero. -/
lemma minAssignmentCost_zero {ι : Type*} [Fintype ι] :
    minAssignmentCost (0 : ι → ι → ℝ) = 0 :=
  le_antisymm (by simpa using minAssignmentCost_le_sum_diag (0 : ι → ι → ℝ))
    (le_minAssignmentCost_iff.mpr fun _ ↦ by simp)

/-- Minimum assignment cost on an empty index type is zero. -/
lemma minAssignmentCost_isEmpty {ι : Type*} [Fintype ι] [IsEmpty ι] (w : ι → ι → ℝ) :
    minAssignmentCost w = 0 :=
  le_antisymm (by simpa using minAssignmentCost_le_sum_diag w)
    (le_minAssignmentCost_iff.mpr fun _ ↦ by simp)

/-- Nonnegativity of `minAssignmentCost w` when all edge weights are nonnegative. -/
theorem minAssignmentCost_nonneg {ι : Type*} [Fintype ι] {w : ι → ι → ℝ}
    (hw : ∀ i j, 0 ≤ w i j) : 0 ≤ minAssignmentCost w :=
  le_minAssignmentCost_iff.mpr fun σ ↦ Finset.sum_nonneg fun i _ ↦ hw i (σ i)

/-- Pointwise monotonicity of `minAssignmentCost` with respect to the edge-weight array. -/
theorem minAssignmentCost_mono {ι : Type*} [Fintype ι] {w₁ w₂ : ι → ι → ℝ}
    (h : ∀ i j, w₁ i j ≤ w₂ i j) : minAssignmentCost w₁ ≤ minAssignmentCost w₂ :=
  le_minAssignmentCost_iff.mpr fun σ ↦
    (minAssignmentCost_le_matchingCost w₁ σ).trans (matchingCost_mono h σ)

/-- Positive homogeneity of `minAssignmentCost` under nonnegative scalar multiplication. -/
theorem minAssignmentCost_smul_of_nonneg {ι : Type*} [Fintype ι] {c : ℝ} (hc : 0 ≤ c)
    (w : ι → ι → ℝ) :
    minAssignmentCost (c • w) = c * minAssignmentCost w := by
  obtain ⟨σ₀, hσ₀⟩ := exists_matchingCost_eq_minAssignmentCost w
  apply le_antisymm
  · calc minAssignmentCost (c • w) ≤ matchingCost (c • w) σ₀ :=
          minAssignmentCost_le_matchingCost (c • w) σ₀
      _ = c * matchingCost w σ₀ := matchingCost_smul c w σ₀
      _ = c * minAssignmentCost w := by rw [hσ₀]
  · rw [le_minAssignmentCost_iff]
    intro σ
    rw [matchingCost_smul]
    exact mul_le_mul_of_nonneg_left (minAssignmentCost_le_matchingCost w σ) hc

/-- Global $L^1$-Lipschitz continuity of `minAssignmentCost` in the edge-weight array. -/
theorem abs_minAssignmentCost_sub_le {ι : Type*} [Fintype ι] (w₁ w₂ : ι → ι → ℝ) :
    |minAssignmentCost w₁ - minAssignmentCost w₂| ≤ ∑ i : ι, ∑ j : ι, |w₁ i j - w₂ i j| := by
  have hbound : ∀ u v : ι → ι → ℝ,
      minAssignmentCost u ≤ minAssignmentCost v + ∑ i : ι, ∑ j : ι, |u i j - v i j| := by
    intro u v
    obtain ⟨σ, hσ⟩ := exists_matchingCost_eq_minAssignmentCost v
    calc minAssignmentCost u ≤ matchingCost u σ := minAssignmentCost_le_matchingCost u σ
      _ = matchingCost v σ + ∑ i : ι, (u i (σ i) - v i (σ i)) := by
          simp [matchingCost_apply]
      _ ≤ minAssignmentCost v + ∑ i : ι, |u i (σ i) - v i (σ i)| := by
          rw [hσ]
          gcongr with i
          exact le_abs_self _
      _ ≤ minAssignmentCost v + ∑ i : ι, ∑ j : ι, |u i j - v i j| := by
          gcongr with i
          exact Finset.single_le_sum (fun j _ ↦ abs_nonneg (u i j - v i j)) (Finset.mem_univ (σ i))
  rw [abs_sub_le_iff]
  refine ⟨sub_le_iff_le_add'.mpr (hbound w₁ w₂), ?_⟩
  have h21 := hbound w₂ w₁
  have hsymm : (∑ i : ι, ∑ j : ι, |w₂ i j - w₁ i j|) = ∑ i : ι, ∑ j : ι, |w₁ i j - w₂ i j| :=
    Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ abs_sub_comm _ _
  linarith

/-- Closed-form evaluation of `minAssignmentCost` on a singleton index type: the unique perfect
matching has cost `w default default`. -/
theorem minAssignmentCost_unique {ι : Type*} [Fintype ι] [Unique ι] (w : ι → ι → ℝ) :
    minAssignmentCost w = w default default :=
  le_antisymm (by simpa [Finset.univ_unique] using minAssignmentCost_le_sum_diag w)
    (le_minAssignmentCost_iff.mpr fun σ ↦ by
      simp [Finset.univ_unique, Subsingleton.elim (σ default) default])

/-- Closed-form evaluation of `minAssignmentCost` on `Fin 1`: $M(w) = w(0, 0)$. -/
theorem minAssignmentCost_fin_one (w : Fin 1 → Fin 1 → ℝ) :
    minAssignmentCost w = w 0 0 :=
  minAssignmentCost_unique w

/-- Explicit formula for `minAssignmentCost` on any two-element index type $\iota = \{i_0, i_1\}$
with $i_0 \neq i_1$: minimum of the diagonal sum $w(i_0, i_0) + w(i_1, i_1)$ and the transposed
sum $w(i_0, i_1) + w(i_1, i_0)$. -/
theorem minAssignmentCost_pair {ι : Type*} [Fintype ι] {i₀ i₁ : ι} (hne : i₀ ≠ i₁)
    (hmem : ∀ i : ι, i = i₀ ∨ i = i₁) (w : ι → ι → ℝ) :
    minAssignmentCost w = min (w i₀ i₀ + w i₁ i₁) (w i₀ i₁ + w i₁ i₀) := by
  classical
  have huniv : (Finset.univ : Finset ι) = {i₀, i₁} := by
    ext i
    simp [hmem i]
  have hcost : ∀ σ : Equiv.Perm ι, matchingCost w σ = w i₀ (σ i₀) + w i₁ (σ i₁) := fun σ ↦ by
    rw [matchingCost_apply, huniv, Finset.sum_pair hne]
  apply le_antisymm
  · refine le_min ?_ ?_
    · exact (minAssignmentCost_le_matchingCost w (Equiv.refl ι)).trans_eq (hcost (Equiv.refl ι))
    · refine (minAssignmentCost_le_matchingCost w (Equiv.swap i₀ i₁)).trans_eq ?_
      rw [hcost, Equiv.swap_apply_left, Equiv.swap_apply_right]
  · rw [le_minAssignmentCost_iff]
    intro σ
    rw [hcost σ]
    have hσne : σ i₀ ≠ σ i₁ := σ.injective.ne hne
    rcases hmem (σ i₀) with h0 | h0 <;> rcases hmem (σ i₁) with h1 | h1
    · exact absurd (h0.trans h1.symm) hσne
    · rw [h0, h1]; exact min_le_left _ _
    · rw [h0, h1]; exact min_le_right _ _
    · exact absurd (h0.trans h1.symm) hσne

/-- Explicit formula for the $2 \times 2$ minimum assignment cost: minimum of the diagonal sum
$w(0, 0) + w(1, 1)$ and the anti-diagonal sum $w(0, 1) + w(1, 0)$. -/
theorem minAssignmentCost_fin_two (w : Fin 2 → Fin 2 → ℝ) :
    minAssignmentCost w = min (w 0 0 + w 1 1) (w 0 1 + w 1 0) := by
  apply le_antisymm
  · refine le_min ?_ ?_
    · simpa [Fin.sum_univ_two] using minAssignmentCost_le_matchingCost w (Equiv.refl (Fin 2))
    · simpa [Fin.sum_univ_two] using minAssignmentCost_le_matchingCost w (Equiv.swap 0 1)
  · rw [le_minAssignmentCost_iff]
    intro σ
    simp only [matchingCost_apply, Fin.sum_univ_two]
    have hne : σ 0 ≠ σ 1 := σ.injective.ne (by decide)
    rcases Fin.exists_fin_two.mp ⟨σ 0, rfl⟩ with h0 | h0 <;>
      rcases Fin.exists_fin_two.mp ⟨σ 1, rfl⟩ with h1 | h1
    · exact absurd (h0.trans h1.symm) hne
    · rw [h0, h1]; exact min_le_left _ _
    · rw [h0, h1]; exact min_le_right _ _
    · exact absurd (h0.trans h1.symm) hne

/-- Continuity of the minimum assignment cost functional `minAssignmentCost` with respect to the
product topology on `ι → ι → ℝ`. -/
@[fun_prop]
theorem continuous_minAssignmentCost {ι : Type*} [Fintype ι] :
    Continuous (minAssignmentCost (ι := ι)) := by
  classical
  rw [show minAssignmentCost (ι := ι) = fun w ↦ minAssignmentCost w from rfl]
  simp_rw [minAssignmentCost_eq_inf']
  exact Continuous.finset_inf'_apply Finset.univ_nonempty fun σ _ ↦
    continuous_finsetSum Finset.univ fun i _ ↦ (continuous_apply (σ i)).comp (continuous_apply i)

/-- Continuity of `x ↦ minAssignmentCost (fun i j ↦ f i j x)` whenever each coordinate function
`f i j : X → ℝ` is continuous. -/
@[fun_prop]
theorem continuous_minAssignmentCost_comp {X ι : Type*} [TopologicalSpace X] [Fintype ι]
    {f : ι → ι → X → ℝ} (hf : ∀ i j, Continuous (f i j)) :
    Continuous (fun x ↦ minAssignmentCost (fun i j ↦ f i j x)) :=
  continuous_minAssignmentCost.comp (continuous_pi fun i ↦ continuous_pi fun j ↦ hf i j)

/-- Measurability of the random minimum matching cost $\omega \mapsto
\min_{\sigma \in \mathfrak{S}_\iota} \sum_{i \in \iota} X_{i, \sigma(i)}(\omega)$ whenever each
edge weight $X_{i, j}$ is measurable. -/
theorem measurable_minAssignmentCost {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {X : ι → ι → Ω → ℝ} (hX : ∀ i j, Measurable (X i j)) :
    Measurable (fun ω ↦ minAssignmentCost (fun i j ↦ X i j ω)) := by
  classical
  refine measurable_of_Iic fun c ↦ ?_
  have hset : (fun ω ↦ minAssignmentCost (fun i j ↦ X i j ω)) ⁻¹' Set.Iic c =
      ⋃ σ : Equiv.Perm ι, (fun ω ↦ matchingCost (fun i j ↦ X i j ω) σ) ⁻¹' Set.Iic c := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_Iic, minAssignmentCost_eq_inf', Finset.inf'_le_iff,
      Finset.mem_univ, true_and, Set.mem_iUnion]
  rw [hset]
  exact MeasurableSet.iUnion fun σ ↦
    (Finset.measurable_sum Finset.univ fun i _ ↦ hX i (σ i)) measurableSet_Iic

/-- Almost-everywhere measurability of the random minimum matching cost $\omega \mapsto
\min_{\sigma \in \mathfrak{S}_\iota} \sum_{i \in \iota} X_{i, \sigma(i)}(\omega)$ with respect to a
measure $P$ whenever each edge weight $X_{i, j}$ is $P$-almost-everywhere measurable. -/
theorem aemeasurable_minAssignmentCost {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {P : Measure Ω} {X : ι → ι → Ω → ℝ} (hX : ∀ i j, AEMeasurable (X i j) P) :
    AEMeasurable (fun ω ↦ minAssignmentCost (fun i j ↦ X i j ω)) P := by
  let Y : ι → ι → Ω → ℝ := fun i j ↦ (hX i j).mk (X i j)
  have hYm : ∀ i j, Measurable (Y i j) := fun i j ↦ (hX i j).measurable_mk
  have hae : ∀ᵐ ω ∂P, ∀ i j, X i j ω = Y i j ω :=
    ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun j ↦ (hX i j).ae_eq_mk
  refine (measurable_minAssignmentCost hYm).aemeasurable.congr ?_
  filter_upwards [hae] with ω hω
  rw [show (fun i j ↦ Y i j ω) = (fun i j ↦ X i j ω) from funext fun i ↦ funext fun j ↦
    (hω i j).symm]

end FiniteAssignmentMatching

/-! ### Birkhoff–von Neumann polytope relaxation and weak LP duality -/

section BirkhoffRelaxation

private lemma sum_mul_permMatrix_eq_matchingCost {ι : Type*} [Fintype ι] [DecidableEq ι]
    (w : ι → ι → ℝ) (σ : Equiv.Perm ι) :
    (∑ i : ι, ∑ j : ι, w i j * σ.permMatrix ℝ i j) = matchingCost w σ := by
  simp [PEquiv.toMatrix_apply, Equiv.toPEquiv_apply]

/-- Every doubly stochastic matrix $M \in \mathrm{doublyStochastic}(\mathbb{R}, \iota)$ has
expected edge weight $\sum_{i, j} w(i, j) M_{i, j}$ at least `minAssignmentCost w`. -/
theorem minAssignmentCost_le_sum_of_mem_doublyStochastic {ι : Type*} [Fintype ι] [DecidableEq ι]
    (w : ι → ι → ℝ) {M : Matrix ι ι ℝ} (hM : M ∈ doublyStochastic ℝ ι) :
    minAssignmentCost w ≤ ∑ i : ι, ∑ j : ι, w i j * M i j := by
  obtain ⟨c, hc0, hc1, rfl⟩ := exists_eq_sum_perm_of_mem_doublyStochastic hM
  calc minAssignmentCost w
      = (∑ σ : Equiv.Perm ι, c σ) * minAssignmentCost w := by rw [hc1, one_mul]
    _ = ∑ σ : Equiv.Perm ι, c σ * minAssignmentCost w := Finset.sum_mul _ _ _
    _ ≤ ∑ σ : Equiv.Perm ι, c σ * matchingCost w σ :=
        Finset.sum_le_sum fun σ _ ↦
          mul_le_mul_of_nonneg_left (minAssignmentCost_le_matchingCost w σ) (hc0 σ)
    _ = ∑ σ : Equiv.Perm ι, c σ * ∑ i : ι, ∑ j : ι, w i j * σ.permMatrix ℝ i j := by
        simp_rw [sum_mul_permMatrix_eq_matchingCost]
    _ = ∑ i : ι, ∑ j : ι, w i j * (∑ σ : Equiv.Perm ι, c σ • σ.permMatrix ℝ) i j := by
        simp_rw [Finset.mul_sum, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun σ _ ↦ by ring

/-- Existence of a doubly stochastic matrix attaining `minAssignmentCost w`. -/
theorem exists_mem_doublyStochastic_sum_eq_minAssignmentCost {ι : Type*} [Fintype ι]
    [DecidableEq ι] (w : ι → ι → ℝ) :
    ∃ M ∈ doublyStochastic ℝ ι, (∑ i : ι, ∑ j : ι, w i j * M i j) = minAssignmentCost w := by
  obtain ⟨σ, hσ⟩ := exists_matchingCost_eq_minAssignmentCost w
  exact ⟨σ.permMatrix ℝ, permMatrix_mem_doublyStochastic,
    (sum_mul_permMatrix_eq_matchingCost w σ).trans hσ⟩

/-- **Birkhoff–von Neumann LP relaxation**: `minAssignmentCost w` equals the infimum of the linear
functional $M \mapsto \sum_{i, j} w(i, j) M_{i, j}$ over the Birkhoff polytope
`doublyStochastic ℝ ι`. -/
theorem minAssignmentCost_eq_sInf_doublyStochastic {ι : Type*} [Fintype ι] [DecidableEq ι]
    (w : ι → ι → ℝ) :
    minAssignmentCost w =
      sInf ((fun M : Matrix ι ι ℝ ↦ ∑ i : ι, ∑ j : ι, w i j * M i j) ''
        doublyStochastic ℝ ι) := by
  obtain ⟨M₀, hM₀, hsum₀⟩ := exists_mem_doublyStochastic_sum_eq_minAssignmentCost w
  have hne : ((fun M : Matrix ι ι ℝ ↦ ∑ i : ι, ∑ j : ι, w i j * M i j) ''
      doublyStochastic ℝ ι).Nonempty := ⟨_, ⟨M₀, hM₀, rfl⟩⟩
  have hbdd : BddBelow ((fun M : Matrix ι ι ℝ ↦ ∑ i : ι, ∑ j : ι, w i j * M i j) ''
      doublyStochastic ℝ ι) := by
    refine ⟨minAssignmentCost w, ?_⟩
    rintro _ ⟨M, hM, rfl⟩
    exact minAssignmentCost_le_sum_of_mem_doublyStochastic w hM
  apply le_antisymm
  · exact le_csInf hne (by
      rintro _ ⟨M, hM, rfl⟩
      exact minAssignmentCost_le_sum_of_mem_doublyStochastic w hM)
  · exact (csInf_le hbdd ⟨M₀, hM₀, rfl⟩).trans_eq hsum₀

/-- **Weak linear-programming duality** for bipartite assignment: if dual vertex potentials
$u, v : \iota \to \mathbb{R}$ satisfy $u(i) + v(j) \le w(i, j)$ for all $i, j \in \iota$, then
$\sum_{i \in \iota} u(i) + \sum_{j \in \iota} v(j) \le \mathrm{minAssignmentCost}(w)$. -/
theorem sum_add_sum_le_minAssignmentCost {ι : Type*} [Fintype ι] {w : ι → ι → ℝ} {u v : ι → ℝ}
    (huv : ∀ i j, u i + v j ≤ w i j) :
    ∑ i : ι, u i + ∑ j : ι, v j ≤ minAssignmentCost w := by
  rw [le_minAssignmentCost_iff]
  intro σ
  calc ∑ i : ι, u i + ∑ j : ι, v j
      = ∑ i : ι, u i + ∑ i : ι, v (σ i) := by rw [Equiv.sum_comp σ v]
    _ = ∑ i : ι, (u i + v (σ i)) := Finset.sum_add_distrib.symm
    _ ≤ ∑ i : ι, w i (σ i) := Finset.sum_le_sum fun i _ ↦ huv i (σ i)

end BirkhoffRelaxation

/-! ### Independent nonnegative ensembles and power-law lower tails -/

section IIDAssignmentAndPowerLaw

universe u

open Filter MeasureTheory Real Set Topology

/-- Specification that a random array $X : \iota \to \iota \to \Omega \to \mathbb{R}$ indexed by a
type $\iota$ on a measurable space $(\Omega, P)$ consists of independent identically distributed
nonnegative random variables with common probability law $\mu$ supported on $[0, \infty)$. -/
def IsIIDNonnegAssignment {Ω ι : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : ι → ι → Ω → ℝ) (μ : Measure ℝ) : Prop :=
  IsProbabilityMeasure P ∧ IsProbabilityMeasure μ ∧ μ (Iio 0) = 0 ∧
    iIndepFun (fun (ij : ι × ι) ω ↦ X ij.1 ij.2 ω) P ∧
    ∀ i j : ι, HasLaw (X i j) μ P

/-- Unfolding equivalence for `IsIIDNonnegAssignment`. -/
@[simp, grind =]
lemma isIIDNonnegAssignment_iff {Ω ι : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : ι → ι → Ω → ℝ) (μ : Measure ℝ) :
    IsIIDNonnegAssignment P X μ ↔
      IsProbabilityMeasure P ∧ IsProbabilityMeasure μ ∧ μ (Iio 0) = 0 ∧
        iIndepFun (fun (ij : ι × ι) ω ↦ X ij.1 ij.2 ω) P ∧
        ∀ i j : ι, HasLaw (X i j) μ P := Iff.rfl

/-- Under `IsIIDNonnegAssignment P X μ`, the sample-space measure `P` is a probability measure. -/
lemma IsIIDNonnegAssignment.isProbabilityMeasure_space {Ω ι : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : ι → ι → Ω → ℝ} {μ : Measure ℝ}
    (h : IsIIDNonnegAssignment P X μ) : IsProbabilityMeasure P := h.1

/-- Under `IsIIDNonnegAssignment P X μ`, the marginal law `μ` is a probability measure. -/
lemma IsIIDNonnegAssignment.isProbabilityMeasure_law {Ω ι : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : ι → ι → Ω → ℝ} {μ : Measure ℝ}
    (h : IsIIDNonnegAssignment P X μ) : IsProbabilityMeasure μ := h.2.1

/-- Under `IsIIDNonnegAssignment P X μ`, the marginal law `μ` assigns zero mass to `(-∞, 0)`. -/
lemma IsIIDNonnegAssignment.measure_Iio_zero {Ω ι : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : ι → ι → Ω → ℝ} {μ : Measure ℝ}
    (h : IsIIDNonnegAssignment P X μ) : μ (Iio 0) = 0 := h.2.2.1

/-- Mutual independence of the entries of `X` under `IsIIDNonnegAssignment P X μ`. -/
lemma IsIIDNonnegAssignment.iIndepFun {Ω ι : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : ι → ι → Ω → ℝ} {μ : Measure ℝ}
    (h : IsIIDNonnegAssignment P X μ) :
    ProbabilityTheory.iIndepFun (fun (ij : ι × ι) ω ↦ X ij.1 ij.2 ω) P := h.2.2.2.1

/-- Each entry `X i j` has law `μ` under `IsIIDNonnegAssignment P X μ`. -/
lemma IsIIDNonnegAssignment.hasLaw {Ω ι : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : ι → ι → Ω → ℝ} {μ : Measure ℝ}
    (h : IsIIDNonnegAssignment P X μ) (i j : ι) : HasLaw (X i j) μ P := h.2.2.2.2 i j

/-- Each entry `X i j` is `P`-almost everywhere nonnegative under `IsIIDNonnegAssignment P X μ`. -/
lemma IsIIDNonnegAssignment.ae_nonneg {Ω ι : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : ι → ι → Ω → ℝ} {μ : Measure ℝ}
    (h : IsIIDNonnegAssignment P X μ) (i j : ι) : ∀ᵐ ω ∂P, 0 ≤ X i j ω := by
  have h0 : P {ω | X i j ω < 0} = 0 := by
    rw [(h.hasLaw i j).measure_eq measurableSet_Iio]
    exact h.measure_Iio_zero
  rw [ae_iff]
  simpa only [not_le] using h0

/-- Canonical product measure $\mu^{\otimes (\iota \times \iota)}$ on the coordinate space
$(\iota \times \iota) \to \mathbb{R}$ for a finite index type $\iota$. -/
noncomputable def canonicalIIDMeasure (ι : Type*) [Fintype ι] (μ : Measure ℝ) :
    Measure (ι × ι → ℝ) :=
  Measure.pi fun _ : ι × ι ↦ μ

/-- Definition of `canonicalIIDMeasure ι μ` as the product measure `Measure.pi`. -/
@[simp, grind =]
lemma canonicalIIDMeasure_apply_def (ι : Type*) [Fintype ι] (μ : Measure ℝ) :
    canonicalIIDMeasure ι μ = Measure.pi fun _ : ι × ι ↦ μ := rfl

/-- Function-level definition of `canonicalIIDMeasure ι`. -/
lemma canonicalIIDMeasure_def (ι : Type*) [Fintype ι] :
    canonicalIIDMeasure ι = fun μ ↦ Measure.pi fun _ : ι × ι ↦ μ := rfl

/-- The canonical product measure `canonicalIIDMeasure ι μ` is a probability measure whenever `μ`
is a probability measure. -/
instance isProbabilityMeasure_canonicalIIDMeasure (ι : Type*) [Fintype ι] (μ : Measure ℝ)
    [IsProbabilityMeasure μ] : IsProbabilityMeasure (canonicalIIDMeasure ι μ) := by
  rw [canonicalIIDMeasure_apply_def]
  infer_instance

/-- Coordinate projection entry $X_{i, j}(\omega) = \omega(i, j)$ on the canonical product space
$(\iota \times \iota) \to \mathbb{R}$. -/
def canonicalIIDEntry (ι : Type*) (i j : ι) (ω : ι × ι → ℝ) : ℝ :=
  ω (i, j)

/-- Coordinate evaluation formula for `canonicalIIDEntry`. -/
@[simp, grind =]
lemma canonicalIIDEntry_apply (ι : Type*) (i j : ι) (ω : ι × ι → ℝ) :
    canonicalIIDEntry ι i j ω = ω (i, j) := rfl

/-- Function-level definition of `canonicalIIDEntry ι`. -/
lemma canonicalIIDEntry_def (ι : Type*) :
    canonicalIIDEntry ι = fun i j ω ↦ ω (i, j) := rfl

/-- Canonical product-space realization of `IsIIDNonnegAssignment` for every Borel probability
measure $\mu$ on $\mathbb{R}$ supported on $[0, \infty)$ and every finite index type $\iota$. -/
theorem isIIDNonnegAssignment_canonical (ι : Type*) [Fintype ι] (μ : Measure ℝ)
    [IsProbabilityMeasure μ] (hμ₀ : μ (Iio 0) = 0) :
    IsIIDNonnegAssignment (canonicalIIDMeasure ι μ) (canonicalIIDEntry ι) μ := by
  classical
  refine ⟨inferInstance, inferInstance, hμ₀, ?_, ?_⟩
  · rw [canonicalIIDMeasure_apply_def]
    simpa [canonicalIIDEntry_apply] using
      (iIndepFun_pi (μ := fun _ : ι × ι ↦ μ)
        (X := fun _ : ι × ι ↦ (id : ℝ → ℝ)) (fun _ ↦ aemeasurable_id))
  · intro i j
    rw [canonicalIIDMeasure_apply_def]
    exact (measurePreserving_eval (fun _ : ι × ι ↦ μ) (i, j)).hasLaw

/-- Any i.i.d. nonnegative assignment array $X : \iota \to \iota \to \Omega \to \mathbb{R}$ on a
finite index type $\iota$ and arbitrary measurable space $(\Omega, P)$ pushes $P$ forward to
`canonicalIIDMeasure ι μ` on the coordinate space $(\iota \times \iota) \to \mathbb{R}$. -/
theorem map_canonicalIID_eq {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {P : Measure Ω} {X : ι → ι → Ω → ℝ} {μ : Measure ℝ}
    (hX : IsIIDNonnegAssignment P X μ) :
    P.map (fun ω (ij : ι × ι) ↦ X ij.1 ij.2 ω) = canonicalIIDMeasure ι μ := by
  classical
  have := hX.isProbabilityMeasure_space
  have hm : ∀ ij : ι × ι, AEMeasurable (fun ω ↦ X ij.1 ij.2 ω) P :=
    fun ij ↦ (hX.hasLaw ij.1 ij.2).aemeasurable
  rw [hX.iIndepFun.map_fun_eq_pi_map hm, canonicalIIDMeasure_apply_def]
  congr 1
  funext ij
  exact (hX.hasLaw ij.1 ij.2).map_eq

/-- Exact equality between tail deviation probabilities of the rescaled minimum assignment cost on
an arbitrary measurable space $(\Omega, P)$ and on the canonical product space
`canonicalIIDMeasure ι μ` for any finite index type $\iota$ and real parameters $s, L, \varepsilon$.
-/
theorem measure_rescaledMinAssignmentCost_eq_canonical {Ω ι : Type*} [MeasurableSpace Ω]
    [Fintype ι] {P : Measure Ω} {X : ι → ι → Ω → ℝ} {μ : Measure ℝ}
    (hX : IsIIDNonnegAssignment P X μ) (s L ε : ℝ) :
    P {ω | ε ≤ |minAssignmentCost (fun i j ↦ X i j ω) / s - L|} =
      canonicalIIDMeasure ι μ
        {w | ε ≤ |minAssignmentCost (fun i j ↦ canonicalIIDEntry ι i j w) / s - L|} := by
  let Φ : Ω → (ι × ι → ℝ) := fun ω ij ↦ X ij.1 ij.2 ω
  have hΦ : AEMeasurable Φ P :=
    aemeasurable_pi_iff.mpr fun ij ↦ (hX.hasLaw ij.1 ij.2).aemeasurable
  let S : Set (ι × ι → ℝ) :=
    {w | ε ≤ |minAssignmentCost (fun i j ↦ canonicalIIDEntry ι i j w) / s - L|}
  have hSm : MeasurableSet S := by
    have hm_min : Measurable fun w : ι × ι → ℝ ↦
        minAssignmentCost (fun i j ↦ canonicalIIDEntry ι i j w) :=
      measurable_minAssignmentCost fun i j ↦ measurable_pi_apply (i, j)
    exact (continuous_abs.measurable.comp ((hm_min.div_const s).sub_const L)) measurableSet_Ici
  rw [← map_canonicalIID_eq hX, Measure.map_apply_of_aemeasurable hΦ hSm]
  rfl

/-- Positive witness: on any probability space $(\Omega, P)$ and any index type $\iota$, the
constant array $Y_{i, j} \equiv 1$ satisfies `IsIIDNonnegAssignment` with Dirac point-mass law
$\delta_1$. -/
theorem isIIDNonnegAssignment_const_one {Ω ι : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] :
    IsIIDNonnegAssignment P (fun (_ _ : ι) (_ : Ω) ↦ (1 : ℝ)) (Measure.dirac 1) := by
  refine ⟨inferInstance, inferInstance, ?_, ?_,
    fun _ _ ↦ hasLaw_dirac_of_ae_eq Filter.EventuallyEq.rfl⟩
  · simp [Measure.dirac_apply' _ measurableSet_Iio]
  · rw [iIndepFun_iff_iIndep, iIndep_iff]
    intro s f hf
    have hbot : ∀ ij ∈ s, f ij = ∅ ∨ f ij = univ := fun ij hij ↦ by
      have hm := hf ij hij
      rw [MeasurableSpace.comap_const] at hm
      exact MeasurableSpace.measurableSet_bot_iff.mp hm
    by_cases hmem : ∃ ij ∈ s, f ij = ∅
    · rcases hmem with ⟨ij, hij, hfe⟩
      have h1 : (⋂ k ∈ s, f k) = ∅ :=
        subset_empty_iff.mp ((biInter_subset_of_mem hij).trans hfe.subset)
      rw [h1, measure_empty, eq_comm, Finset.prod_eq_zero hij (by rw [hfe, measure_empty])]
    · have hall : ∀ ij ∈ s, f ij = univ := fun ij hij ↦
        (hbot ij hij).resolve_left fun hfe ↦ hmem ⟨ij, hij, hfe⟩
      have h1 : (⋂ k ∈ s, f k) = univ := eq_univ_of_forall fun ω ↦ by
        simp only [mem_iInter]
        intro ij hij
        rw [hall ij hij]
        trivial
      rw [h1, measure_univ, Finset.prod_eq_one fun ij hij ↦ by rw [hall ij hij, measure_univ]]

/-- Negative witness: a constant $-1$ array fails `IsIIDNonnegAssignment` on any nonempty index
type $\iota$. -/
theorem not_isIIDNonnegAssignment_neg_const {Ω ι : Type*} [MeasurableSpace Ω] [Nonempty ι]
    (P : Measure Ω) (μ : Measure ℝ) :
    ¬ IsIIDNonnegAssignment P (fun (_ _ : ι) (_ : Ω) ↦ (-1 : ℝ)) μ := fun h ↦ by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have := h.isProbabilityMeasure_space
  have hfalse : ∀ᵐ _ : Ω ∂P, False := (h.ae_nonneg i₀ i₀).mono fun _ ↦ by norm_num
  rw [ae_iff] at hfalse
  simp at hfalse

/-- Predicate that a real Borel probability measure $\mu$ is supported on $[0, \infty)$ and
exhibits a power-law lower tail $\mu((-\infty, x]) \sim x^d$ as $x \to 0^+$ with pseudo-dimension
exponent $d > 0$. -/
def HasPowerLawLowerTail (μ : Measure ℝ) (d : ℝ) : Prop :=
  0 < d ∧ IsProbabilityMeasure μ ∧ μ (Iio 0) = 0 ∧
    Tendsto (fun x : ℝ ↦ μ.real (Iic x) / x ^ d) (𝓝[>] 0) (𝓝 1)

/-- Unfolding equivalence for `HasPowerLawLowerTail`. -/
@[simp, grind =]
lemma hasPowerLawLowerTail_iff (μ : Measure ℝ) (d : ℝ) :
    HasPowerLawLowerTail μ d ↔
      0 < d ∧ IsProbabilityMeasure μ ∧ μ (Iio 0) = 0 ∧
        Tendsto (fun x : ℝ ↦ μ.real (Iic x) / x ^ d) (𝓝[>] 0) (𝓝 1) := Iff.rfl

/-- Positivity of the power-law exponent `d` under `HasPowerLawLowerTail μ d`. -/
lemma HasPowerLawLowerTail.pos {μ : Measure ℝ} {d : ℝ} (h : HasPowerLawLowerTail μ d) :
    0 < d := h.1

/-- Under `HasPowerLawLowerTail μ d`, `μ` is a probability measure. -/
lemma HasPowerLawLowerTail.isProbabilityMeasure {μ : Measure ℝ} {d : ℝ}
    (h : HasPowerLawLowerTail μ d) : MeasureTheory.IsProbabilityMeasure μ := h.2.1

/-- Under `HasPowerLawLowerTail μ d`, `μ` assigns zero mass to `(-∞, 0)`. -/
lemma HasPowerLawLowerTail.measure_Iio_zero {μ : Measure ℝ} {d : ℝ}
    (h : HasPowerLawLowerTail μ d) : μ (Iio 0) = 0 := h.2.2.1

/-- Small-edge lower-tail limit `μ.real (Iic x) / x ^ d → 1` as `x → 0⁺`. -/
lemma HasPowerLawLowerTail.tendsto_Iic_div_rpow {μ : Measure ℝ} {d : ℝ}
    (h : HasPowerLawLowerTail μ d) :
    Tendsto (fun x : ℝ ↦ μ.real (Iic x) / x ^ d) (𝓝[>] 0) (𝓝 1) := h.2.2.2

/-- For every pseudo-dimension $d > 0$, the unit-scale Weibull law
`TauCeti.Probability.weibullMeasure d 1` satisfies `HasPowerLawLowerTail` with exponent $d$. -/
theorem hasPowerLawLowerTail_weibullMeasure {d : ℝ} (hd : 0 < d) :
    HasPowerLawLowerTail (TauCeti.Probability.weibullMeasure d 1) d := by
  have hprob : IsProbabilityMeasure (TauCeti.Probability.weibullMeasure d 1) :=
    TauCeti.Probability.isProbabilityMeasure_weibullMeasure hd one_pos
  have hIio : TauCeti.Probability.weibullMeasure d 1 (Iio 0) = 0 :=
    measure_mono_null Iio_subset_Iic_self (TauCeti.Probability.weibullMeasure_Iic_zero d 1)
  refine ⟨hd, hprob, hIio, ?_⟩
  have hderiv : HasDerivAt (fun u : ℝ ↦ 1 - exp (-u)) 1 0 := by
    simpa using ((hasDerivAt_neg (0 : ℝ)).exp.const_sub 1)
  have hslope : Tendsto (fun u : ℝ ↦ (1 - exp (-u)) / u) (𝓝[>] 0) (𝓝 1) := by
    simpa [div_eq_inv_mul] using hderiv.tendsto_slope_zero_right
  have hrpow : Tendsto (fun x : ℝ ↦ x ^ d) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hc : ContinuousAt (fun x : ℝ ↦ x ^ d) 0 := (continuous_rpow_const hd.le).continuousAt
      simpa [zero_rpow hd.ne'] using hc.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with x hx
      exact rpow_pos_of_pos hx d
  refine (hslope.comp hrpow).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
  rw [Function.comp_apply, ← cdf_eq_real, TauCeti.Probability.cdf_weibullMeasure_eq hd one_pos x,
    ite_eq_right (not_le.mpr hx), div_one]

/-- The unit-rate exponential distribution `expMeasure 1` satisfies `HasPowerLawLowerTail` with
exponent $1$. -/
theorem hasPowerLawLowerTail_expMeasure_one :
    HasPowerLawLowerTail (expMeasure 1) 1 := by
  simpa using hasPowerLawLowerTail_weibullMeasure one_pos

/-- The standard uniform distribution `TauCeti.Probability.uniformMeasure 0 1` on $(0, 1]$
satisfies `HasPowerLawLowerTail` with exponent $1$. -/
theorem hasPowerLawLowerTail_uniformMeasure_zero_one :
    HasPowerLawLowerTail (TauCeti.Probability.uniformMeasure 0 1) 1 := by
  have hIio : TauCeti.Probability.uniformMeasure 0 1 (Iio 0) = 0 := by
    rw [TauCeti.Probability.uniformMeasure_Iio zero_lt_one zero_le_one]
    simp
  refine ⟨one_pos, inferInstance, hIio, ?_⟩
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with x hx
  rw [← cdf_eq_real, TauCeti.Probability.cdf_uniformMeasure zero_lt_one x,
    ite_eq_right (not_le.mpr hx.1), ite_eq_right (not_le.mpr hx.2), sub_zero, sub_zero, div_one,
    rpow_one, div_self hx.1.ne']

/-- Joint non-vacuity witness: for every finite nontrivial index type $\iota$ and every
pseudo-dimension $d > 0$, there exists a nontrivial measurable space $(\Omega, P)$ carrying an
i.i.d. nonnegative assignment array $X : \iota \to \iota \to \Omega \to \mathbb{R}$ with distinct
indices whose common law $\mu$ satisfies `HasPowerLawLowerTail μ d` and whose random minimum
assignment cost is almost surely nonnegative. -/
theorem exists_nontrivial_isIIDNonnegAssignment_hasPowerLawLowerTail
    (ι : Type u) [Fintype ι] [Nontrivial ι] {d : ℝ} (hd : 0 < d) :
    ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (_ : Nontrivial Ω)
      (P : Measure Ω) (X : ι → ι → Ω → ℝ) (μ : Measure ℝ),
      (∃ i₁ i₂ : ι, i₁ ≠ i₂) ∧ HasPowerLawLowerTail μ d ∧ IsIIDNonnegAssignment P X μ ∧
        ∀ᵐ ω ∂P, 0 ≤ minAssignmentCost (fun i j ↦ X i j ω) := by
  have hlaw : HasPowerLawLowerTail (TauCeti.Probability.weibullMeasure d 1) d :=
    hasPowerLawLowerTail_weibullMeasure hd
  have hprob : IsProbabilityMeasure (TauCeti.Probability.weibullMeasure d 1) :=
    hlaw.isProbabilityMeasure
  have hiid : IsIIDNonnegAssignment
      (canonicalIIDMeasure ι (TauCeti.Probability.weibullMeasure d 1))
      (canonicalIIDEntry ι) (TauCeti.Probability.weibullMeasure d 1) :=
    isIIDNonnegAssignment_canonical ι (TauCeti.Probability.weibullMeasure d 1)
      hlaw.measure_Iio_zero
  have hae : ∀ᵐ ω ∂canonicalIIDMeasure ι (TauCeti.Probability.weibullMeasure d 1),
      0 ≤ minAssignmentCost (fun i j ↦ canonicalIIDEntry ι i j ω) :=
    (ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun j ↦ hiid.ae_nonneg i j).mono
      fun _ hω ↦ minAssignmentCost_nonneg hω
  exact ⟨ι × ι → ℝ, inferInstance, Function.nontrivial,
    canonicalIIDMeasure ι (TauCeti.Probability.weibullMeasure d 1),
    canonicalIIDEntry ι, TauCeti.Probability.weibullMeasure d 1,
    exists_pair_ne ι, hlaw, hiid, hae⟩

/-- Negative witness: the Dirac point mass $\delta_1$ at $1$ fails `HasPowerLawLowerTail` for
every exponent $d \in \mathbb{R}$. -/
theorem not_hasPowerLawLowerTail_dirac_one (d : ℝ) :
    ¬ HasPowerLawLowerTail (Measure.dirac 1) d := by
  intro h
  have h0 : Tendsto (fun _ : ℝ ↦ (0 : ℝ)) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    refine h.tendsto_Iic_div_rpow.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with x hx
    have hnot : (1 : ℝ) ∉ Iic x := not_le.mpr hx.2
    simp [Measure.real, Measure.dirac_apply' _ measurableSet_Iic, Set.indicator_of_notMem hnot]
  have heq : (0 : ℝ) = 1 := tendsto_nhds_unique tendsto_const_nhds h0
  norm_num at heq

end IIDAssignmentAndPowerLaw

end ProbabilityTheory
