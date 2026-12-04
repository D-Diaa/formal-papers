module

public import PaperLib.MeasureTheory.Integral.OrderSimplex
public import PaperLib.Probability.Distributions.StochasticDomination
public import PaperLib.Statistics.Dependence.Correlation
public import TauCeti.Data.Fin.Tuple.OrderStatistic
public import TauCeti.Probability.Distributions.Uniform.Basic
public import Mathlib.Probability.Distributions.Geometric
public import TauCeti.Probability.Distributions.Exponential.Basic

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Probability.Distributions.Geometric.Basic

/-!
# Association of Order Statistics and Parametric Stochastic Domination

This module develops two complementary positivity tools in probability and statistics:

1. **Association of order statistics (Esary–Proschan–Walkup, 1967):** the coordinatewise sorting
   map `orderStatTuple` is monotone, preserves positive association of random vectors, and in
   particular implies that the vector of order statistics of independent random variables is
   positively associated. We also extend the covariance inequality for associated random vectors
   from square-integrable to arbitrary integrable monotone functions with integrable product via
   truncation and dominated convergence.
2. **Uniform distribution on the order simplex:** we define `MeasureTheory.orderSimplexUniform`,
   show directly via permutation symmetry of Lebesgue measure that it is the pushforward law of
   the order statistics of i.i.d. uniform random variables on `(a, b]`, and deduce that it is
   positively associated.
3. **Parametric stochastic domination:** we prove first-order stochastic domination for the
   geometric and exponential families with respect to their success/rate parameters.

All results are proved under standard Lean axioms.
-/

open MeasureTheory Filter
open scoped ENNReal Topology

public section

namespace ProbabilityTheory

/-! ### Monotonicity and Association of Order Statistics -/

/-- The coordinatewise sorting map sending a tuple `x : Fin d → α` to its nondecreasing vector of
order statistics `k ↦ TauCeti.orderStatistic k x`. -/
def orderStatTuple {d : ℕ} {α : Type*} [LinearOrder α] (x : Fin d → α) : Fin d → α :=
  fun k ↦ TauCeti.orderStatistic k x

/-- Unfolding lemma for `orderStatTuple`. -/
theorem orderStatTuple_def {d : ℕ} {α : Type*} [LinearOrder α] (x : Fin d → α) :
    orderStatTuple x = fun k ↦ TauCeti.orderStatistic k x := by
  unfold orderStatTuple
  rfl

/-- Evaluation of `orderStatTuple` at coordinate `k`. -/
@[simp]
theorem orderStatTuple_apply {d : ℕ} {α : Type*} [LinearOrder α] (x : Fin d → α) (k : Fin d) :
    orderStatTuple x k = TauCeti.orderStatistic k x := by
  unfold orderStatTuple
  rfl

/-- The sorted tuple `orderStatTuple x` is nondecreasing. -/
theorem monotone_orderStatTuple {d : ℕ} {α : Type*} [LinearOrder α] (x : Fin d → α) :
    Monotone (orderStatTuple x) := by
  intro i j hij
  simp only [orderStatTuple_apply, TauCeti.orderStatistic_def]
  exact Tuple.monotone_sort x hij

/-- `orderStatTuple` is invariant under permuting the input coordinates. -/
theorem orderStatTuple_comp_perm {d : ℕ} {α : Type*} [LinearOrder α] (x : Fin d → α)
    (σ : Equiv.Perm (Fin d)) : orderStatTuple (x ∘ σ) = orderStatTuple x := by
  ext k
  exact TauCeti.orderStatistic_comp_perm k x σ

/-- `orderStatTuple` fixes any tuple that is already nondecreasing. -/
theorem orderStatTuple_of_monotone {d : ℕ} {α : Type*} [LinearOrder α] {x : Fin d → α}
    (hx : Monotone x) : orderStatTuple x = x := by
  ext k
  rw [orderStatTuple_apply, TauCeti.orderStatistic_def]
  have hx1 : Monotone (x ∘ ⇑(1 : Equiv.Perm (Fin d))) := fun _ _ h ↦ hx h
  exact congrFun (Tuple.unique_monotone (Tuple.monotone_sort x) hx1) k

/-- The sorting map `orderStatTuple` is monotone for the coordinatewise order on `Fin d → α`. -/
theorem orderStatTuple_monotone {d : ℕ} {α : Type*} [LinearOrder α] :
    Monotone (orderStatTuple : (Fin d → α) → (Fin d → α)) := by
  intro x y hxy k
  simp only [orderStatTuple_apply]
  rw [TauCeti.orderStatistic_le_iff]
  have hy : (k : ℕ) < (Finset.univ.filter fun i : Fin d ↦ y i ≤ TauCeti.orderStatistic k y).card :=
    (TauCeti.orderStatistic_le_iff k y (TauCeti.orderStatistic k y)).mp le_rfl
  refine hy.trans_le (Finset.card_le_card ?_)
  intro i hi
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
  exact (hxy i).trans hi

/-- `orderStatTuple` is measurable for any Borel linear order. -/
theorem measurable_orderStatTuple {d : ℕ} {α : Type*} [LinearOrder α] [TopologicalSpace α]
    [OrderTopology α] [SecondCountableTopology α] [MeasurableSpace α] [BorelSpace α] :
    Measurable (orderStatTuple : (Fin d → α) → (Fin d → α)) :=
  measurable_pi_iff.mpr fun k ↦ TauCeti.measurable_orderStatistic k

/-- If a random vector `Z : Ω → Fin d → α` is positively associated, then its order-statistic
vector `orderStatTuple ∘ Z` is also positively associated. -/
theorem IsAssociated.orderStatTuple {Ω α : Type*} [MeasurableSpace Ω] [LinearOrder α]
    [TopologicalSpace α] [OrderTopology α] [SecondCountableTopology α]
    [MeasurableSpace α] [BorelSpace α] {d : ℕ} {Z : Ω → Fin d → α} {μ : Measure Ω}
    (hZ : IsAssociated Z μ) :
    IsAssociated (orderStatTuple ∘ Z) μ :=
  hZ.comp_monotone orderStatTuple_monotone measurable_orderStatTuple

/-- **Esary–Proschan–Walkup (1967), Section 5:** the order-statistic vector of independent random
variables under a product probability measure is positively associated. -/
theorem isAssociated_orderStatTuple_pi {d : ℕ} {α : Type*} [LinearOrder α]
    [TopologicalSpace α] [OrderTopology α] [SecondCountableTopology α]
    [MeasurableSpace α] [BorelSpace α] (μ : Fin d → Measure α)
    [∀ i, IsProbabilityMeasure (μ i)] :
    IsAssociated (orderStatTuple : (Fin d → α) → (Fin d → α)) (Measure.pi μ) :=
  (isAssociated_id_pi_of_linearOrder μ).orderStatTuple

/-! ### Integrable Covariance Inequality for Associated Random Vectors -/

private def clampReal (n : ℕ) (x : ℝ) : ℝ := max (-(n : ℝ)) (min (n : ℝ) x)

private lemma monotone_clampReal (n : ℕ) : Monotone (clampReal n) := by
  intro x y hxy
  exact max_le_max_left _ (min_le_min_left _ hxy)

private lemma continuous_clampReal (n : ℕ) : Continuous (clampReal n) :=
  continuous_const.max (continuous_const.min continuous_id)

private lemma abs_clampReal_le_nat (n : ℕ) (x : ℝ) : |clampReal n x| ≤ (n : ℝ) := by
  rw [abs_le]
  refine ⟨le_max_left _ _, max_le ?_ (min_le_left _ _)⟩
  linarith [Nat.cast_nonneg (α := ℝ) n]

private lemma abs_clampReal_le_abs (n : ℕ) (x : ℝ) : |clampReal n x| ≤ |x| := by
  rw [abs_le]
  refine ⟨le_max_iff.mpr (Or.inr (le_min ?_ (neg_abs_le x))),
    max_le ?_ ((min_le_right _ _).trans (le_abs_self x))⟩
  · linarith [Nat.cast_nonneg (α := ℝ) n, abs_nonneg x]
  · linarith [Nat.cast_nonneg (α := ℝ) n, abs_nonneg x]

private lemma tendsto_clampReal (x : ℝ) :
    Tendsto (fun n : ℕ ↦ clampReal n x) atTop (𝓝 x) := by
  refine tendsto_atTop_of_eventually_const (i₀ := Nat.ceil |x|) fun n hn ↦ ?_
  have hle : |x| ≤ (n : ℝ) := (Nat.le_ceil |x|).trans (Nat.cast_le.mpr hn)
  have hbounds := abs_le.mp hle
  simp only [clampReal, min_eq_right hbounds.2, max_eq_right hbounds.1]

/-- **Integrable correlation inequality for associated random vectors:** if `Z` is associated
under a probability measure `μ`, then for any measurable monotone `f, g : α → ℝ` such that
`f ∘ Z`, `g ∘ Z`, and `(f ∘ Z) * (g ∘ Z)` are integrable, the expectation of the product is at
least the product of the expectations. -/
theorem IsAssociated.integral_mul_ge_mul_integral {Ω α : Type*} [MeasurableSpace Ω]
    [Preorder α] [MeasurableSpace α] {Z : Ω → α} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hZ : IsAssociated Z μ) {f g : α → ℝ} (hf : Monotone f) (hg : Monotone g)
    (hfm : Measurable f) (hgm : Measurable g)
    (hf_int : Integrable (f ∘ Z) μ) (hg_int : Integrable (g ∘ Z) μ)
    (hfg_int : Integrable (fun ω ↦ f (Z ω) * g (Z ω)) μ) :
    (∫ ω, f (Z ω) ∂μ) * (∫ ω, g (Z ω) ∂μ) ≤ ∫ ω, f (Z ω) * g (Z ω) ∂μ := by
  let fn : ℕ → α → ℝ := fun n x ↦ clampReal n (f x)
  let gn : ℕ → α → ℝ := fun n x ↦ clampReal n (g x)
  have hfn_aesm : ∀ n, AEStronglyMeasurable (fun ω ↦ fn n (Z ω)) μ := fun n ↦
    (continuous_clampReal n).comp_aestronglyMeasurable hf_int.aestronglyMeasurable
  have hgn_aesm : ∀ n, AEStronglyMeasurable (fun ω ↦ gn n (Z ω)) μ := fun n ↦
    (continuous_clampReal n).comp_aestronglyMeasurable hg_int.aestronglyMeasurable
  have hle_n : ∀ n : ℕ,
      (∫ ω, fn n (Z ω) ∂μ) * (∫ ω, gn n (Z ω) ∂μ) ≤ ∫ ω, fn n (Z ω) * gn n (Z ω) ∂μ := by
    intro n
    have hfn_mem : MemLp (fn n ∘ Z) 2 μ :=
      MemLp.of_bound (hfn_aesm n) (n : ℝ)
        (Filter.Eventually.of_forall fun ω ↦ by
          simpa [Real.norm_eq_abs] using abs_clampReal_le_nat n (f (Z ω)))
    have hgn_mem : MemLp (gn n ∘ Z) 2 μ :=
      MemLp.of_bound (hgn_aesm n) (n : ℝ)
        (Filter.Eventually.of_forall fun ω ↦ by
          simpa [Real.norm_eq_abs] using abs_clampReal_le_nat n (g (Z ω)))
    have hcov : 0 ≤ cov[fn n ∘ Z, gn n ∘ Z; μ] :=
      hZ.covariance_comp_nonneg ((monotone_clampReal n).comp hf)
        ((monotone_clampReal n).comp hg)
        ((continuous_clampReal n).measurable.comp hfm)
        ((continuous_clampReal n).measurable.comp hgm) hfn_mem hgn_mem
    rw [covariance_eq_sub hfn_mem hgn_mem] at hcov
    exact sub_nonneg.mp hcov
  have hf_lim : Tendsto (fun n ↦ ∫ ω, fn n (Z ω) ∂μ) atTop (𝓝 (∫ ω, f (Z ω) ∂μ)) :=
    tendsto_integral_of_dominated_convergence (fun ω ↦ ‖f (Z ω)‖) hfn_aesm hf_int.norm
      (fun n ↦ Filter.Eventually.of_forall fun ω ↦ by
        simpa [Real.norm_eq_abs] using abs_clampReal_le_abs n (f (Z ω)))
      (Filter.Eventually.of_forall fun ω ↦ tendsto_clampReal (f (Z ω)))
  have hg_lim : Tendsto (fun n ↦ ∫ ω, gn n (Z ω) ∂μ) atTop (𝓝 (∫ ω, g (Z ω) ∂μ)) :=
    tendsto_integral_of_dominated_convergence (fun ω ↦ ‖g (Z ω)‖) hgn_aesm hg_int.norm
      (fun n ↦ Filter.Eventually.of_forall fun ω ↦ by
        simpa [Real.norm_eq_abs] using abs_clampReal_le_abs n (g (Z ω)))
      (Filter.Eventually.of_forall fun ω ↦ tendsto_clampReal (g (Z ω)))
  have hfg_lim : Tendsto (fun n ↦ ∫ ω, fn n (Z ω) * gn n (Z ω) ∂μ) atTop
      (𝓝 (∫ ω, f (Z ω) * g (Z ω) ∂μ)) :=
    tendsto_integral_of_dominated_convergence (fun ω ↦ ‖f (Z ω) * g (Z ω)‖)
      (fun n ↦ (hfn_aesm n).mul (hgn_aesm n)) hfg_int.norm
      (fun n ↦ Filter.Eventually.of_forall fun ω ↦ by
        simp only [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (abs_clampReal_le_abs n (f (Z ω)))
          (abs_clampReal_le_abs n (g (Z ω))) (abs_nonneg _) (abs_nonneg _))
      (Filter.Eventually.of_forall fun ω ↦
        (tendsto_clampReal (f (Z ω))).mul (tendsto_clampReal (g (Z ω))))
  exact le_of_tendsto_of_tendsto (hf_lim.mul hg_lim) hfg_lim
    (Filter.Eventually.of_forall hle_n)

end ProbabilityTheory

/-! ### Uniform Probability Measure on the Order Simplex -/

namespace MeasureTheory

/-- The normalized Lebesgue measure on the `N`-dimensional order simplex
`orderSimplex N a b = {m : Fin N → ℝ | Monotone m ∧ ∀ i, m i ∈ [a, b]}`. -/
noncomputable def orderSimplexUniform (N : ℕ) (a b : ℝ) : Measure (Fin N → ℝ) :=
  (volume (orderSimplex N a b))⁻¹ • volume.restrict (orderSimplex N a b)

/-- Unfolding lemma for `orderSimplexUniform`. -/
theorem orderSimplexUniform_def (N : ℕ) (a b : ℝ) :
    orderSimplexUniform N a b =
      (volume (orderSimplex N a b))⁻¹ • volume.restrict (orderSimplex N a b) := by
  rw [orderSimplexUniform]

/-- Evaluation of `orderSimplexUniform` on an arbitrary set. -/
@[simp]
theorem orderSimplexUniform_apply (N : ℕ) (a b : ℝ) (s : Set (Fin N → ℝ)) :
    orderSimplexUniform N a b s =
      (volume (orderSimplex N a b))⁻¹ * volume (s ∩ orderSimplex N a b) := by
  rw [orderSimplexUniform_def, smul_apply, smul_eq_mul,
    Measure.restrict_apply' (measurableSet_orderSimplex N a b)]

/-- For `a < b`, `orderSimplexUniform N a b` is a probability measure. -/
theorem isProbabilityMeasure_orderSimplexUniform {N : ℕ} {a b : ℝ} (hab : a < b) :
    IsProbabilityMeasure (orderSimplexUniform N a b) := by
  constructor
  rw [orderSimplexUniform_apply, Set.univ_inter, volume_orderSimplex N hab.le]
  have hpos : 0 < (b - a) ^ N / (N.factorial : ℝ) :=
    div_pos (pow_pos (sub_pos.mpr hab) N) (Nat.cast_pos.mpr (Nat.factorial_pos N))
  exact ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hpos).ne' ENNReal.ofReal_ne_top

/-- Expectation with respect to `orderSimplexUniform N a b` is the normalized set integral
over `orderSimplex N a b`. -/
theorem integral_orderSimplexUniform {N : ℕ} {a b : ℝ} (f : (Fin N → ℝ) → ℝ) :
    ∫ m, f m ∂orderSimplexUniform N a b =
      (volume.real (orderSimplex N a b))⁻¹ * ∫ m in orderSimplex N a b, f m := by
  rw [orderSimplexUniform_def, integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul,
    measureReal_def]

private lemma volume_eq_coord_null {N : ℕ} {i j : Fin N} (hij : i ≠ j) :
    volume ({x : Fin N → ℝ | x i = x j} : Set (Fin N → ℝ)) = 0 := by
  classical
  let L : (Fin N → ℝ) →ₗ[ℝ] ℝ :=
    LinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℝ) i -
      LinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℝ) j
  have hker_ne : LinearMap.ker L ≠ ⊤ := by
    intro htop
    have hmem : Pi.single i (1 : ℝ) ∈ LinearMap.ker L := htop.symm ▸ Submodule.mem_top
    have hval : L (Pi.single i (1 : ℝ)) = 0 := hmem
    simp [L, Pi.single_eq_same, Pi.single_eq_of_ne hij.symm] at hval
  have hset : ({x : Fin N → ℝ | x i = x j} : Set (Fin N → ℝ)) = (LinearMap.ker L : Set _) := by
    ext x
    simp [L, sub_eq_zero]
  rw [hset]
  exact Measure.addHaar_submodule volume (LinearMap.ker L) hker_ne

private lemma pi_uniformMeasure_eq_smul (N : ℕ) (a b : ℝ) :
    (Measure.pi fun _ : Fin N ↦ TauCeti.Probability.uniformMeasure a b) =
      (ENNReal.ofReal (b - a))⁻¹ ^ N •
        volume.restrict (Set.univ.pi fun _ : Fin N ↦ Set.Ioc a b) := by
  refine Measure.pi_eq fun s _ ↦ ?_
  have hIoc : MeasurableSet (Set.univ.pi fun _ : Fin N ↦ Set.Ioc a b) :=
    MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioc
  rw [smul_apply, smul_eq_mul, Measure.restrict_apply' hIoc,
    ← Set.pi_inter_distrib, volume_pi_pi]
  simp only [TauCeti.Probability.uniformMeasure_apply, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin]

private lemma pi_Ioc_ae_eq_pi_Icc (N : ℕ) (a b : ℝ) :
    (Set.univ.pi fun _ : Fin N ↦ Set.Ioc a b) =ᵐ[volume]
      (Set.univ.pi fun _ : Fin N ↦ Set.Icc a b) := by
  have hae : ∀ᵐ x ∂(volume : Measure (Fin N → ℝ)), ∀ k : Fin N, x k ≠ a := by
    rw [ae_all_iff]
    intro k
    have hqmp := Measure.quasiMeasurePreserving_eval (fun _ : Fin N ↦ (volume : Measure ℝ)) k
    have hpre : (volume : Measure (Fin N → ℝ)) ((Function.eval k) ⁻¹' {a}) = 0 :=
      hqmp.preimage_null Real.volume_singleton
    rw [ae_iff]
    simpa [Set.preimage] using hpre
  filter_upwards [hae] with x hx
  simp only [Set.mem_univ_pi, Set.mem_Ioc, Set.mem_Icc]
  exact ⟨fun h k ↦ ⟨(h k).1.le, (h k).2⟩,
    fun h k ↦ ⟨lt_of_le_of_ne (h k).1 (hx k).symm, (h k).2⟩⟩

private lemma measurableSet_monotone_comp_perm {N : ℕ} (σ : Equiv.Perm (Fin N)) :
    MeasurableSet ({x : Fin N → ℝ | Monotone (x ∘ σ)} : Set (Fin N → ℝ)) := by
  have hset : ({x : Fin N → ℝ | Monotone (x ∘ σ)} : Set (Fin N → ℝ)) =
      ⋂ (i : Fin N) (j : Fin N) (_ : i ≤ j), {x : Fin N → ℝ | x (σ i) ≤ x (σ j)} := by
    ext x
    simp [Monotone]
  rw [hset]
  refine MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun _ ↦ ?_
  exact measurableSet_le (measurable_pi_apply (σ i)) (measurable_pi_apply (σ j))

/-- The pushforward of the `N`-fold product of `uniformMeasure a b` under `orderStatTuple` is
`orderSimplexUniform N a b`. -/
theorem map_orderStatTuple_pi_uniformMeasure {N : ℕ} {a b : ℝ} (hab : a < b) :
    (Measure.pi fun _ : Fin N ↦ TauCeti.Probability.uniformMeasure a b).map
        (ProbabilityTheory.orderStatTuple : (Fin N → ℝ) → (Fin N → ℝ)) =
      orderSimplexUniform N a b := by
  ext S hS
  rw [Measure.map_apply ProbabilityTheory.measurable_orderStatTuple hS,
    pi_uniformMeasure_eq_smul, smul_apply, smul_eq_mul,
    Measure.restrict_apply' (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioc),
    orderSimplexUniform_apply]
  have hIoc_Icc : volume (ProbabilityTheory.orderStatTuple ⁻¹' S ∩
        Set.univ.pi fun _ : Fin N ↦ Set.Ioc a b) =
      volume (ProbabilityTheory.orderStatTuple ⁻¹' S ∩
        Set.univ.pi fun _ : Fin N ↦ Set.Icc a b) := by
    refine measure_congr ?_
    filter_upwards [pi_Ioc_ae_eq_pi_Icc N a b] with x hx
    change (x ∈ ProbabilityTheory.orderStatTuple ⁻¹' S ∩
        Set.univ.pi fun _ : Fin N ↦ Set.Ioc a b) ↔
      (x ∈ ProbabilityTheory.orderStatTuple ⁻¹' S ∩
        Set.univ.pi fun _ : Fin N ↦ Set.Icc a b)
    have hmem : (x ∈ Set.univ.pi fun _ : Fin N ↦ Set.Ioc a b) ↔
        (x ∈ Set.univ.pi fun _ : Fin N ↦ Set.Icc a b) := hx
    simp only [Set.mem_inter_iff, hmem]
  rw [hIoc_Icc]
  let B : Set (Fin N → ℝ) := Set.univ.pi fun _ : Fin N ↦ Set.Icc a b
  let A : Set (Fin N → ℝ) := ProbabilityTheory.orderStatTuple ⁻¹' S ∩ B
  let C : Equiv.Perm (Fin N) → Set (Fin N → ℝ) := fun σ ↦ {x : Fin N → ℝ | Monotone (x ∘ σ)}
  have hcover : A = ⋃ σ : Equiv.Perm (Fin N), A ∩ C σ := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_inter_iff]
    constructor
    · intro hx
      exact ⟨Tuple.sort x, hx, Tuple.monotone_sort x⟩
    · rintro ⟨_, hx, _⟩
      exact hx
  have hdisj : Pairwise (Function.onFun (AEDisjoint (volume : Measure (Fin N → ℝ)))
      fun σ ↦ A ∩ C σ) := by
    intro σ₁ σ₂ hne
    change volume ((A ∩ C σ₁) ∩ (A ∩ C σ₂)) = 0
    have hsub : (A ∩ C σ₁) ∩ (A ∩ C σ₂) ⊆
        ⋃ p : {p : Fin N × Fin N // p.1 ≠ p.2}, {x : Fin N → ℝ | x p.1.1 = x p.1.2} := by
      intro x hx
      have hm1 : Monotone (x ∘ σ₁) := hx.1.2
      have hm2 : Monotone (x ∘ σ₂) := hx.2.2
      have heq : x ∘ σ₁ = x ∘ σ₂ := by
        rw [← ProbabilityTheory.orderStatTuple_of_monotone hm1,
          ProbabilityTheory.orderStatTuple_comp_perm,
          ← ProbabilityTheory.orderStatTuple_comp_perm x σ₂,
          ProbabilityTheory.orderStatTuple_of_monotone hm2]
      have hne_k : ∃ k : Fin N, σ₁ k ≠ σ₂ k := by
        by_contra h
        push Not at h
        exact hne (Equiv.ext h)
      rcases hne_k with ⟨k, hk⟩
      exact Set.mem_iUnion.mpr ⟨⟨(σ₁ k, σ₂ k), hk⟩, congrFun heq k⟩
    refine measure_mono_null hsub ?_
    exact measure_iUnion_null fun p ↦ volume_eq_coord_null p.2
  have hmeas_piece : ∀ σ : Equiv.Perm (Fin N), MeasurableSet (A ∩ C σ) := fun σ ↦
    ((hS.preimage ProbabilityTheory.measurable_orderStatTuple).inter
      (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc)).inter (measurableSet_monotone_comp_perm σ)
  have hsum : volume A = ∑ σ : Equiv.Perm (Fin N), volume (A ∩ C σ) := by
    nth_rw 1 [hcover]
    rw [measure_iUnion₀ hdisj fun σ ↦ (hmeas_piece σ).nullMeasurableSet, tsum_fintype]
  have hpiece : ∀ σ : Equiv.Perm (Fin N),
      volume (A ∩ C σ) = volume (S ∩ orderSimplex N a b) := by
    intro σ
    have hmp : MeasurePreserving (fun x : Fin N → ℝ ↦ x ∘ σ) volume volume :=
      (volume_measurePreserving_piCongrLeft (fun _ : Fin N ↦ ℝ) σ).symm
    have hpre : (fun x : Fin N → ℝ ↦ x ∘ σ) ⁻¹' (S ∩ orderSimplex N a b) = A ∩ C σ := by
      ext x
      simp only [Set.mem_preimage, Set.mem_inter_iff, mem_orderSimplex, A, B, C,
        Set.mem_univ_pi]
      constructor
      · rintro ⟨hxS, hm, hIcc⟩
        have hsort : ProbabilityTheory.orderStatTuple x = x ∘ σ := by
          rw [← ProbabilityTheory.orderStatTuple_comp_perm x σ,
            ProbabilityTheory.orderStatTuple_of_monotone hm]
        refine ⟨⟨?_, fun k ↦ ?_⟩, hm⟩
        · simpa [hsort] using hxS
        · simpa using hIcc (σ.symm k)
      · rintro ⟨⟨hxS, hIcc⟩, hm⟩
        have hsort : ProbabilityTheory.orderStatTuple x = x ∘ σ := by
          rw [← ProbabilityTheory.orderStatTuple_comp_perm x σ,
            ProbabilityTheory.orderStatTuple_of_monotone hm]
        exact ⟨by simpa [hsort] using hxS, hm, fun k ↦ hIcc (σ k)⟩
    rw [← hpre,
      hmp.measure_preimage (hS.inter (measurableSet_orderSimplex N a b)).nullMeasurableSet]
  change (ENNReal.ofReal (b - a))⁻¹ ^ N * volume A =
    (volume (orderSimplex N a b))⁻¹ * volume (S ∩ orderSimplex N a b)
  rw [hsum]
  simp only [hpiece, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    nsmul_eq_mul, ← mul_assoc]
  congr 1
  have hvol_pos : 0 < (b - a) ^ N / (N.factorial : ℝ) :=
    div_pos (pow_pos (sub_pos.mpr hab) N) (Nat.cast_pos.mpr (Nat.factorial_pos N))
  rw [volume_orderSimplex N hab.le, ← ENNReal.ofReal_inv_of_pos hvol_pos,
    ← ENNReal.ofReal_inv_of_pos (sub_pos.mpr hab),
    ← ENNReal.ofReal_pow (inv_nonneg.mpr (sub_pos.mpr hab).le),
    ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (pow_nonneg (inv_nonneg.mpr (sub_pos.mpr hab).le) N)]
  congr 1
  rw [inv_div, div_eq_inv_mul, inv_pow]

end MeasureTheory

/-! ### Association of the Order Simplex and Parametric Stochastic Domination -/

namespace ProbabilityTheory

/-- The uniform probability measure on the order simplex `orderSimplex N a b` (`a < b`) is
positively associated. -/
theorem isAssociated_orderSimplexUniform {N : ℕ} {a b : ℝ} (hab : a < b) :
    IsAssociated (id : (Fin N → ℝ) → (Fin N → ℝ)) (MeasureTheory.orderSimplexUniform N a b) := by
  have : IsProbabilityMeasure (TauCeti.Probability.uniformMeasure a b) :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure hab
  have h1 := isAssociated_orderStatTuple_pi (fun _ : Fin N ↦ TauCeti.Probability.uniformMeasure a b)
  have hm : AEMeasurable (orderStatTuple : (Fin N → ℝ) → (Fin N → ℝ))
      (Measure.pi fun _ : Fin N ↦ TauCeti.Probability.uniformMeasure a b) :=
    measurable_orderStatTuple.aemeasurable
  rw [← MeasureTheory.map_orderStatTuple_pi_uniformMeasure hab]
  exact (isAssociated_map_iff hm).mp h1

/-- **Monotonicity of the geometric family in the success probability:** if `0 < p₂ ≤ p₁`, then
`geometricMeasure p₂` stochastically dominates `geometricMeasure p₁`. -/
theorem stochasticallyDominates_geometricMeasure {p₁ p₂ : unitInterval}
    (hp₁ : p₁ ≠ 0) (hp₂ : p₂ ≠ 0) (hle : p₂ ≤ p₁) :
    StochasticallyDominates (geometricMeasure p₂) (geometricMeasure p₁) id id := by
  refine StochasticallyDominates.of_measure_ge_real fun n ↦ ?_
  change (geometricMeasure p₁).real {k : ℕ | n ≤ k} ≤ (geometricMeasure p₂).real {k : ℕ | n ≤ k}
  rw [TauCeti.Probability.geometricMeasure_real_Ici hp₁ n,
    TauCeti.Probability.geometricMeasure_real_Ici hp₂ n]
  have h1 : 0 ≤ 1 - (p₁ : ℝ) := sub_nonneg.mpr p₁.2.2
  have h2 : 1 - (p₁ : ℝ) ≤ 1 - (p₂ : ℝ) := sub_le_sub_left (Subtype.coe_le_coe.mpr hle) 1
  exact pow_le_pow_left₀ h1 h2 n

/-- **Monotonicity of the exponential family in the rate parameter:** if `0 < r₂ ≤ r₁`, then
`expMeasure r₂` stochastically dominates `expMeasure r₁`. -/
theorem stochasticallyDominates_expMeasure {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (hle : r₂ ≤ r₁) :
    StochasticallyDominates (expMeasure r₂) (expMeasure r₁) id id := by
  rw [stochasticallyDominates_iff]
  intro x
  have hIci : ∀ r : ℝ, expMeasure r {y : ℝ | x ≤ y} = expMeasure r (Set.Ioi x) := fun r ↦ by
    have hsub : ({y : ℝ | x ≤ y} : Set ℝ) ⊆ Set.Ioi x ∪ {x} := fun y hy ↦ by
      rcases lt_or_eq_of_le (Set.mem_ofPred_eq.mp hy) with hlt | heq
      · exact Or.inl hlt
      · exact Or.inr heq.symm
    have h0 : expMeasure r {x} = 0 := measure_singleton x
    refine le_antisymm ?_ (measure_mono fun y hy ↦ le_of_lt hy)
    exact (measure_mono hsub).trans ((measure_union_le _ _).trans_eq (by simp [h0]))
  change expMeasure r₁ {y : ℝ | x ≤ y} ≤ expMeasure r₂ {y : ℝ | x ≤ y}
  rw [hIci r₁, hIci r₂, TauCeti.Probability.measure_Ioi_expMeasure hr₁ x,
    TauCeti.Probability.measure_Ioi_expMeasure hr₂ x]
  split_ifs with hx
  · exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
      (neg_le_neg (mul_le_mul_of_nonneg_right hle hx)))
  · exact le_rfl

/-! ### Non-Degenerate Concrete Witnesses -/

/-- Non-degenerate witness that the uniform measure on the 2-dimensional order simplex over
`[0, 1]` is a positively associated probability measure. -/
theorem witness_isAssociated_orderSimplexUniform :
    ∃ (N : ℕ) (a b : ℝ), 2 ≤ N ∧ a < b ∧
      IsProbabilityMeasure (MeasureTheory.orderSimplexUniform N a b) ∧
      IsAssociated (id : (Fin N → ℝ) → (Fin N → ℝ))
        (MeasureTheory.orderSimplexUniform N a b) :=
  ⟨2, 0, 1, le_rfl, zero_lt_one,
    MeasureTheory.isProbabilityMeasure_orderSimplexUniform zero_lt_one,
    isAssociated_orderSimplexUniform zero_lt_one⟩

/-- Non-degenerate witness of strict parameter ordering for geometric stochastic domination. -/
theorem witness_stochasticallyDominates_geometricMeasure :
    ∃ (p₁ p₂ : unitInterval), p₁ ≠ 0 ∧ p₂ ≠ 0 ∧ p₂ < p₁ ∧
      StochasticallyDominates (geometricMeasure p₂) (geometricMeasure p₁) id id := by
  let p₁ : unitInterval := ⟨(1 / 2 : ℝ), by norm_num, by norm_num⟩
  let p₂ : unitInterval := ⟨(1 / 4 : ℝ), by norm_num, by norm_num⟩
  have hp₁ : p₁ ≠ 0 := by intro h; have := congrArg Subtype.val h; norm_num [p₁] at this
  have hp₂ : p₂ ≠ 0 := by intro h; have := congrArg Subtype.val h; norm_num [p₂] at this
  have hlt : p₂ < p₁ := Subtype.coe_lt_coe.mp (by norm_num [p₁, p₂] : (p₂ : ℝ) < (p₁ : ℝ))
  exact ⟨p₁, p₂, hp₁, hp₂, hlt,
    stochasticallyDominates_geometricMeasure hp₁ hp₂ hlt.le⟩

/-- Non-degenerate witness of strict rate ordering for exponential stochastic domination. -/
theorem witness_stochasticallyDominates_expMeasure :
    ∃ (r₁ r₂ : ℝ), 0 < r₂ ∧ r₂ < r₁ ∧
      StochasticallyDominates (expMeasure r₂) (expMeasure r₁) id id :=
  ⟨2, 1, zero_lt_one, one_lt_two,
    stochasticallyDominates_expMeasure (by norm_num) zero_lt_one (by norm_num)⟩

end ProbabilityTheory
