module

public import PaperLib.Probability.MarkovChain.StochasticStability.YoungTree
public import TauCeti.Probability.Kernel.Matrix.Basic
public import TauCeti.Probability.Process.MarkovChain

import Mathlib.Data.List.Destutter
import TauCeti.Probability.MarkovChain.ClosedClass
import TauCeti.Probability.MarkovChain.FiniteEntrance
import TauCeti.Probability.MarkovChain.Reachability

/-!
# Basins of Attraction, Radii, and Ellison's Radius--Coradius Criterion

This module formalizes Ellison's (2000) localized radius--coradius criterion for stochastic
stability of regular perturbations of finite-state Markov chains.

Given a finite row-stochastic transition matrix $P : \mathrm{Matrix}\,S\,S\,\mathbb{R}$, we
construct its canonical Markov kernel `PaperLib.ProbabilityTheory.markovKernel` via
`Matrix.rowStochastic.toKernel` and define the **basin of attraction** $\mathcal{D}(\Omega)$
(`PaperLib.ProbabilityTheory.markovBasinOfAttraction`) of a subset $\Omega \subseteq S$ directly
in terms of the canonical `TauCeti` Markov chain path law `TauCeti.Probability.markovChainLaw`.
For every recurrent class $\Omega$, we prove that $x \in \mathcal{D}(\Omega)$ if and only if
$\Omega$ is the unique recurrent class positively reachable from $x$.

From $\mathcal{D}(\Omega)$, we define the **radius** $R(\Omega) = c(\Omega, S \setminus
\mathcal{D}(\Omega))$ (`PaperLib.ProbabilityTheory.RegularPerturbation.radius`), the consecutive
recurrent-class sequence `PaperLib.ProbabilityTheory.pathRecurrentClasses`, the intermediate radius
sum `PaperLib.ProbabilityTheory.RegularPerturbation.intermediateRadiusSum`, the **modified path
cost** `PaperLib.ProbabilityTheory.RegularPerturbation.modifiedPathCost`, and the **modified
cost** $c^*(x, \Omega)$ (`PaperLib.ProbabilityTheory.RegularPerturbation.modifiedCost`). Loop
elimination on the consecutive recurrent-class sequence and class-level tree surgery yield
$\gamma(\Omega) + R(\Omega) \le \gamma(\Omega') + c^*(x, \Omega)$ for every $\Omega' \neq \Omega$
and $x \in \Omega'$, from which Ellison's radius--coradius theorem and its direct-cost corollary
follow immediately.

## Main declarations (in `namespace PaperLib.ProbabilityTheory`)

* `toRowStochasticMatrix`, `markovKernel`, `markovBasinOfAttraction`,
  `markovBasinOfAttraction_closed`, `mem_markovBasinOfAttraction_iff_unique_recurrentClass`,
  `mem_markovBasinOfAttraction_iff_forall_posReaches_exists_mem`, `subset_markovBasinOfAttraction`,
  `disjoint_markovBasinOfAttraction_of_ne`, `markovBasinOfAttraction_eq_univ_iff`.
* `RegularPerturbation.radius`, `RegularPerturbation.radius_le_transCost_of_ne`,
  `RegularPerturbation.radius_pos`, `RegularPerturbation.radius_ne_top_of_exists_ne`,
  `RegularPerturbation.radius_eq_top_iff`.
* `stateRecurrentClass`, `pathRecurrentClasses`, `RegularPerturbation.intermediateRadiusSum`,
  `RegularPerturbation.intermediateRadiusSum_le_pathCost`, `RegularPerturbation.modifiedPathCost`,
  `RegularPerturbation.modifiedCost`, `RegularPerturbation.modifiedCost_le_of_walk`,
  `RegularPerturbation.modifiedCost_le_of_isSimplePath`,
  `RegularPerturbation.modifiedCost_le_transCost`,
  `RegularPerturbation.exists_walk_eq_modifiedCost`.
* `RegularPerturbation.stochasticPotential_add_radius_le`,
  `RegularPerturbation.limitDist_eq_zero_of_modifiedCost_lt_radius`,
  `RegularPerturbation.isStochasticallyStable_of_modifiedCost_eq_radius`,
  `RegularPerturbation.ellison_modified_cost`,
  `RegularPerturbation.limitDist_eq_zero_of_transCost_lt_radius`,
  `RegularPerturbation.isStochasticallyStable_of_transCost_eq_radius`,
  `RegularPerturbation.isStochasticallyStable_of_transCost_le_radius`,
  `RegularPerturbation.ellison_direct_cost`.
* `finTwoRegularPerturbation_markovBasinOfAttraction_zero`, `finTwoRegularPerturbation_radius_zero`.

## References

* G. Ellison, *Basins of Attraction, Long-Run Stochastic Stability, and the Speed of Step-by-Step
  Evolution*, Review of Economic Studies 67 (2000), 17–45, doi:10.1111/1467-937x.00119.
* H. P. Young, *The Evolution of Conventions*, Econometrica 61 (1993), 57–84,
  doi:10.2307/2951778.
* M. I. Freidlin and A. D. Wentzell, *Random Perturbations of Dynamical Systems*, Springer, 1984,
  doi:10.1007/978-1-4684-0176-9.
* E. Olivieri and M. E. Vares, *Large Deviations and Metastability*, Cambridge University Press,
  2005, doi:10.1017/cbo9780511543272.
* J. R. Norris, *Markov Chains*, Cambridge University Press, 1997,
  doi:10.1017/cbo9780511810633.
* D. A. Levin, Y. Peres, and E. L. Wilmer, *Markov Chains and Mixing Times*, AMS, 2008,
  doi:10.1090/mbk/058.
-/

public section

open scoped BigOperators ENNReal NNReal Matrix Topology
open Filter Finset MeasureTheory ProbabilityTheory TauCeti.Probability

namespace PaperLib.ProbabilityTheory

/-! ### 1. Markov kernel bridge and basin of attraction -/

section BasinOfAttraction

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- Canonical element of `Matrix.rowStochastic ℝ≥0 S` associated with a real row-stochastic
matrix $P : \mathrm{Matrix}\,S\,S\,\mathbb{R}$. -/
noncomputable def toRowStochasticMatrix (P : Matrix S S ℝ) (hP : IsStochasticMatrix P) :
    Matrix.rowStochastic ℝ≥0 S :=
  ⟨Matrix.of fun x y ↦ Real.toNNReal (P x y), by
    rw [Matrix.mem_rowStochastic_iff_sum]; refine ⟨fun _ _ ↦ zero_le, fun x ↦ ?_⟩
    apply NNReal.coe_injective; push_cast
    simp_rw [Matrix.of_apply, Real.coe_toNNReal _ (hP.nonneg x _)]; exact hP.row_sum x⟩

lemma toRowStochasticMatrix_val_apply (P : Matrix S S ℝ) (hP : IsStochasticMatrix P) (x y : S) :
    (toRowStochasticMatrix P hP).val x y = Real.toNNReal (P x y) := by rfl

/-- Canonical Markov transition kernel on $(S, \top)$ induced by a finite real row-stochastic
matrix $P$. -/
noncomputable def markovKernel (P : Matrix S S ℝ) (hP : IsStochasticMatrix P) : @Kernel S S ⊤ ⊤ :=
  let _ : MeasurableSpace S := ⊤; have _ : MeasurableSingletonClass S := ⟨fun _ ↦ trivial⟩
  Matrix.rowStochastic.toKernel (toRowStochasticMatrix P hP)

/-- `markovKernel P hP` is a Markov kernel on $(S, \top)$. -/
instance instIsMarkovKernel_markovKernel (P : Matrix S S ℝ) (hP : IsStochasticMatrix P) :
    @IsMarkovKernel S S ⊤ ⊤ (markovKernel P hP) := by
  let _ : MeasurableSpace S := ⊤; have _ : MeasurableSingletonClass S := ⟨fun _ ↦ trivial⟩
  exact inferInstanceAs
    (IsMarkovKernel (Matrix.rowStochastic.toKernel (toRowStochasticMatrix P hP)))

/-- The **basin of attraction** $\mathcal{D}(\Omega)$ of a finite subset $\Omega \subseteq S$
under a finite row-stochastic matrix $P$: the set of initial states from which the canonical
Markov chain with transition matrix $P$ hits $\Omega$ at some finite time with probability $1$. -/
def markovBasinOfAttraction (P : Matrix S S ℝ) (hP : IsStochasticMatrix P) (Ω : Finset S) : Set S :=
  let _ : MeasurableSpace S := ⊤
  {x : S | markovChainLaw (Measure.dirac x) (markovKernel P hP) {w : ℕ → S | ∃ T : ℕ, w T ∈ Ω} = 1}

lemma markovBasinOfAttraction_def (P : Matrix S S ℝ) (hP : IsStochasticMatrix P) (Ω : Finset S) :
    markovBasinOfAttraction P hP Ω = (let _ : MeasurableSpace S := ⊤; {x : S |
      markovChainLaw (Measure.dirac x) (markovKernel P hP) {w : ℕ → S | ∃ T : ℕ, w T ∈ Ω} = 1}) :=
  by rfl

@[grind =]
lemma mem_markovBasinOfAttraction_iff (P : Matrix S S ℝ) (hP : IsStochasticMatrix P) (Ω : Finset S)
    (x : S) :
    x ∈ markovBasinOfAttraction P hP Ω ↔ (let _ : MeasurableSpace S := ⊤;
      markovChainLaw (Measure.dirac x) (markovKernel P hP) {w : ℕ → S | ∃ T : ℕ, w T ∈ Ω} = 1) := by
  rfl

section MeasurableBridge

variable [MeasurableSpace S] [MeasurableSingletonClass S]

private lemma toKernel_apply_singleton_eq_ofReal (P : Matrix S S ℝ) (hP : IsStochasticMatrix P)
    (x y : S) :
    Matrix.rowStochastic.toKernel (toRowStochasticMatrix P hP) x {y} =
      ENNReal.ofReal (P x y) := by
  rw [Matrix.rowStochastic.toKernel_apply_singleton, toRowStochasticMatrix_val_apply,
    ENNReal.ofReal]

private lemma toKernel_apply_singleton_pos_iff (P : Matrix S S ℝ) (hP : IsStochasticMatrix P)
    (x y : S) :
    0 < Matrix.rowStochastic.toKernel (toRowStochasticMatrix P hP) x {y} ↔ 0 < P x y := by
  rw [toKernel_apply_singleton_eq_ofReal, ENNReal.ofReal_pos]

/-- Kernel reachability for `Matrix.rowStochastic.toKernel (toRowStochasticMatrix P hP)` coincides
with positive-probability matrix reachability `PosReaches P`. -/
theorem toKernel_reaches_iff_posReaches (P : Matrix S S ℝ) (hP : IsStochasticMatrix P) (x y : S) :
    (Matrix.rowStochastic.toKernel (toRowStochasticMatrix P hP)).Reaches x y ↔
      PosReaches P x y := by
  set κ := Matrix.rowStochastic.toKernel (toRowStochasticMatrix P hP)
  constructor
  · intro hreach; rw [Kernel.reaches_def] at hreach; obtain ⟨n, hn⟩ := hreach
    induction n generalizing x with
    | zero =>
      have hxy : x = y := Classical.byContradiction fun hne ↦ by
        rw [show (κ ^ 0 : Kernel S S) = Kernel.id from rfl, Kernel.id_apply,
          Measure.dirac_apply' _ (measurableSet_singleton y),
          Set.indicator_of_notMem (by simpa using hne)] at hn; exact lt_irrefl 0 hn
      exact hxy ▸ PosReaches.refl P x
    | succ n ih =>
      have hpow : (κ ^ (n + 1)) x {y} = ∑ w : S, κ x {w} * (κ ^ n) w {y} := by
        rw [← Kernel.coe_toMatrix_apply, Kernel.toMatrix_pow, pow_succ', Matrix.mul_apply,
          ENNReal.ofNNReal_finsetSum]
        exact Finset.sum_congr rfl fun w _ ↦ by
          rw [ENNReal.coe_mul, Kernel.coe_toMatrix_apply, ← Kernel.toMatrix_pow,
            Kernel.coe_toMatrix_apply]
      rw [hpow] at hn
      obtain ⟨w, hw⟩ : ∃ w : S, 0 < κ x {w} * (κ ^ n) w {y} := by
        by_contra hall; push Not at hall
        exact hn.ne' (Finset.sum_eq_zero fun w _ ↦ nonpos_iff_eq_zero.mp (hall w))
      exact (PosReaches.single ((toKernel_apply_singleton_pos_iff P hP x w).mp
        (pos_iff_ne_zero.mpr (left_ne_zero_of_mul hw.ne')))).trans
        (ih w (pos_iff_ne_zero.mpr (right_ne_zero_of_mul hw.ne')))
  · intro hxy; rw [posReaches_def] at hxy; induction hxy with
    | refl => exact Kernel.Reaches.refl x
    | tail _ hstep ih =>
      exact ih.trans
        (Kernel.reaches_of_pos ((toKernel_apply_singleton_pos_iff P hP _ _).mpr hstep))

/-- Path-law characterization of the basin of attraction for any measurable structure with
measurable singletons: starting from $x$, the Markov chain enters a recurrent class $\Omega$ in
finite time with probability $1$ if and only if $\Omega$ is the unique recurrent class positively
reachable from $x$. -/
theorem markovChainLaw_exists_mem_eq_one_iff (P : Matrix S S ℝ) (hP : IsStochasticMatrix P)
    (Ω : RecurrentClass P) (x : S) :
    markovChainLaw (Measure.dirac x)
        (Matrix.rowStochastic.toKernel (toRowStochasticMatrix P hP))
        {w : ℕ → S | ∃ T : ℕ, w T ∈ Ω.1} = 1 ↔
      ∀ Ω' : RecurrentClass P, (∃ y ∈ Ω'.1, PosReaches P x y) → Ω' = Ω := by
  set κ := Matrix.rowStochastic.toKernel (toRowStochasticMatrix P hP)
  set μ := markovChainLaw (Measure.dirac x) κ
  set E : Set (ℕ → S) := {w : ℕ → S | ∃ T : ℕ, w T ∈ Ω.1}
  have hE_meas : MeasurableSet E := by
    rw [show E = ⋃ T : ℕ, (fun w : ℕ → S ↦ w T) ⁻¹' (Ω.1 : Set S) by ext w; simp [E]]
    exact MeasurableSet.iUnion fun T ↦
      (Set.toFinite (Ω.1 : Set S)).measurableSet.preimage (measurable_pi_apply T)
  constructor
  · intro hμE Ω' ⟨y, hyΩ', hxy⟩; by_contra hne
    obtain ⟨n, hn⟩ :=
      (Kernel.reaches_def x y).mp ((toKernel_reaches_iff_posReaches P hP x y).mpr hxy)
    have hae_ne : ∀ᵐ w ∂μ, w n ≠ y := by
      filter_upwards [ae_iff.mpr ((prob_compl_eq_zero_iff hE_meas).mpr hμE),
        κ.ae_forall_reaches (Measure.dirac x)] with w ⟨T, hT⟩ hwr hwn
      rcases le_total T n with hTn | hnT
      · exact Finset.disjoint_left.mp (recurrentClass_disjoint_of_ne hne) hyΩ'
          (Ω.2.mem_of_posReaches hT ((toKernel_reaches_iff_posReaches P hP _ _).mp
            (hwn ▸ hwr T n hTn)))
      · exact Finset.disjoint_left.mp (recurrentClass_disjoint_of_ne hne)
          (Ω'.2.mem_of_posReaches hyΩ' ((toKernel_reaches_iff_posReaches P hP _ _).mp
            (hwn ▸ hwr n T hnT))) hT
    have hzero : μ ((fun w : ℕ → S ↦ w n) ⁻¹' {y}) = 0 := by
      rw [show (fun w : ℕ → S ↦ w n) ⁻¹' {y} = {w : ℕ → S | ¬ w n ≠ y} by ext w; simp]
      exact ae_iff.mp hae_ne
    have hpos : 0 < μ ((fun w : ℕ → S ↦ w n) ⁻¹' {y}) := by
      rw [← Measure.map_apply (measurable_pi_apply n) (measurableSet_singleton y),
        Measure.markovChainLaw_map_eval, Measure.dirac_bind (Kernel.measurable _)]; exact hn
    exact hpos.ne' hzero
  · intro huniq; set R : Set S := {y : S | PosReaches P x y}
    have hR_meas : MeasurableSet R := (Set.toFinite R).measurableSet
    have hR_closed : κ.IsClosedSet R := Kernel.isClosedSet_iff_forall_reaches_mem.mpr fun _ hu _
      huv ↦ hu.trans ((toKernel_reaches_iff_posReaches P hP _ _).mp huv)
    have _ : IsMarkovKernel (κ.subtype hR_meas) :=
      (Kernel.isMarkovKernel_subtype_iff_isClosedSet hR_meas).mpr hR_closed
    set A : Set R := Subtype.val ⁻¹' (Ω.1 : Set S)
    have hA_meas : MeasurableSet A := (Set.toFinite A).measurableSet
    have hreach_A : ∀ u : R, ∃ n : ℕ, 0 < ((κ.subtype hR_meas) ^ n) u A := fun u ↦ by
      obtain ⟨Ωraw, hΩraw, z, hz_mem, huz⟩ := exists_recurrentClass_reaches P u.1
      have hzΩ : z ∈ Ω.1 := (congrArg Subtype.val
        (huniq ⟨Ωraw, hΩraw⟩ ⟨z, hz_mem, u.2.trans huz⟩)) ▸ hz_mem
      obtain ⟨n, hn⟩ := (Kernel.reaches_def u (⟨z, u.2.trans huz⟩ : R)).mp
        ((Kernel.reaches_subtype_iff hR_meas hR_closed u _).mpr
          ((toKernel_reaches_iff_posReaches P hP u.1 z).mpr huz))
      exact ⟨n, hn.trans_le (measure_mono (Set.singleton_subset_iff.mpr hzΩ))⟩
    let xR : R := ⟨x, PosReaches.refl P x⟩
    have hmap : (markovChainLaw (Measure.dirac xR) (κ.subtype hR_meas)).map
        (fun (ω : ℕ → R) n ↦ (ω n).val) = μ := by
      rw [Kernel.markovChainLaw_map_subtype κ hR_meas (Measure.dirac xR),
        Measure.map_dirac' measurable_subtype_coe]
    have hi : Measurable (fun (ω : ℕ → R) n ↦ (ω n).val) :=
      measurable_pi_iff.mpr fun n ↦ measurable_subtype_coe.comp (measurable_pi_apply n)
    refine (prob_compl_eq_zero_iff hE_meas).mp (ae_iff.mp ?_)
    rw [← hmap]; refine (ae_map_iff hi.aemeasurable hE_meas).mpr ?_
    filter_upwards [(κ.subtype hR_meas).ae_hittingAfter_ne_top_of_finite hA_meas hreach_A
      (Measure.dirac xR)] with ω hω
    simpa only [E, Set.mem_ofPred_eq, ne_eq, hittingAfter_eq_top_iff, zero_le, forall_const,
      not_forall, not_not, A, Set.mem_preimage, Finset.mem_coe] using hω

end MeasurableBridge

/-- **Combinatorial characterization of the basin of attraction**: a state $x$ lies in
$\mathcal{D}(\Omega)$ if and only if $\Omega$ is the unique recurrent class positively reachable
from $x$. -/
theorem mem_markovBasinOfAttraction_iff_unique_recurrentClass (P : Matrix S S ℝ)
    (hP : IsStochasticMatrix P) (Ω : RecurrentClass P) (x : S) :
    x ∈ markovBasinOfAttraction P hP Ω.1 ↔
      ∀ Ω' : RecurrentClass P, (∃ y ∈ Ω'.1, PosReaches P x y) → Ω' = Ω := by
  let _ : MeasurableSpace S := ⊤; have _ : MeasurableSingletonClass S := ⟨fun _ ↦ trivial⟩
  exact markovChainLaw_exists_mem_eq_one_iff P hP Ω x

/-- Equivalent reachability characterization of the basin of attraction: $x \in
\mathcal{D}(\Omega)$ if and only if every state positively reachable from $x$ can positively
reach $\Omega$. -/
theorem mem_markovBasinOfAttraction_iff_forall_posReaches_exists_mem (P : Matrix S S ℝ)
    (hP : IsStochasticMatrix P) (Ω : RecurrentClass P) (x : S) :
    x ∈ markovBasinOfAttraction P hP Ω.1 ↔
      ∀ y : S, PosReaches P x y → ∃ z ∈ Ω.1, PosReaches P y z := by
  rw [mem_markovBasinOfAttraction_iff_unique_recurrentClass]
  refine ⟨fun huniq y hxy ↦ ?_, fun hall Ω' ⟨y, hyΩ', hxy⟩ ↦ ?_⟩
  · obtain ⟨Ωraw, hΩraw, z, hz, hyz⟩ := exists_recurrentClass_reaches P y
    exact ⟨z, (congrArg Subtype.val (huniq ⟨Ωraw, hΩraw⟩ ⟨z, hz, hxy.trans hyz⟩)) ▸ hz, hyz⟩
  · obtain ⟨z, hzΩ, hyz⟩ := hall y hxy
    exact eq_of_mem_recurrentClass (Ω'.2.mem_of_posReaches hyΩ' hyz) hzΩ

/-- Every recurrent class is contained in its own basin of attraction. -/
theorem subset_markovBasinOfAttraction (P : Matrix S S ℝ) (hP : IsStochasticMatrix P)
    (Ω : RecurrentClass P) : (Ω.1 : Set S) ⊆ markovBasinOfAttraction P hP Ω.1 := fun x hx ↦
  (mem_markovBasinOfAttraction_iff_unique_recurrentClass P hP Ω x).mpr fun _ ⟨_, hyΩ', hxy⟩ ↦
    eq_of_mem_recurrentClass hyΩ' (Ω.2.mem_of_posReaches hx hxy)

/-- Every other recurrent class is disjoint from the basin of attraction of $\Omega$. -/
theorem disjoint_markovBasinOfAttraction_of_ne (P : Matrix S S ℝ) (hP : IsStochasticMatrix P)
    {Ω Ω' : RecurrentClass P} (hne : Ω' ≠ Ω) :
    Disjoint (Ω'.1 : Set S) (markovBasinOfAttraction P hP Ω.1) :=
  Set.disjoint_left.mpr fun x hxΩ' hxD ↦ hne
    (((mem_markovBasinOfAttraction_iff_unique_recurrentClass P hP Ω x).mp hxD) Ω'
      ⟨x, hxΩ', PosReaches.refl P x⟩)

/-- The basin of attraction of a recurrent class is closed under positive-probability
reachability. -/
theorem markovBasinOfAttraction_closed (P : Matrix S S ℝ) (hP : IsStochasticMatrix P)
    (Ω : RecurrentClass P) {x y : S} (hx : x ∈ markovBasinOfAttraction P hP Ω.1)
    (hxy : PosReaches P x y) : y ∈ markovBasinOfAttraction P hP Ω.1 :=
  (mem_markovBasinOfAttraction_iff_unique_recurrentClass P hP Ω y).mpr fun Ω' ⟨z, hz, hyz⟩ ↦
    (mem_markovBasinOfAttraction_iff_unique_recurrentClass P hP Ω x).mp hx Ω' ⟨z, hz, hxy.trans hyz⟩

/-- The basin of attraction of $\Omega$ equals the entire state space if and only if $\Omega$ is
the unique recurrent class of $P$. -/
theorem markovBasinOfAttraction_eq_univ_iff (P : Matrix S S ℝ) (hP : IsStochasticMatrix P)
    (Ω : RecurrentClass P) :
    markovBasinOfAttraction P hP Ω.1 = Set.univ ↔ ∀ Ω' : RecurrentClass P, Ω' = Ω := by
  refine ⟨fun huniv Ω' ↦ ?_, fun hall ↦ by
    ext x; simp only [Set.mem_univ, iff_true, mem_markovBasinOfAttraction_iff_unique_recurrentClass]
    exact fun Ω' _ ↦ hall Ω'⟩
  obtain ⟨y, hy⟩ := Ω'.2.nonempty
  exact ((mem_markovBasinOfAttraction_iff_unique_recurrentClass P hP Ω y).mp
    (huniv.symm ▸ Set.mem_univ y)) Ω' ⟨y, hy, PosReaches.refl P y⟩

end BasinOfAttraction

/-! ### 2. Radius, consecutive recurrent-class sequence, and modified path cost -/

section Radius

variable {S : Type*} [Fintype S] [DecidableEq S] {P : Matrix S S ℝ}

/-- The **radius** $R(\Omega) = c(\Omega, S \setminus \mathcal{D}(\Omega))$ of a recurrent class
$\Omega$: minimum transition resistance to leave the basin of attraction $\mathcal{D}(\Omega)$
starting from $\Omega$ (equal to $\infty$ when $\mathcal{D}(\Omega) = S$). -/
noncomputable def RegularPerturbation.radius (rp : RegularPerturbation P)
    (Ω : RecurrentClass P) : ℝ≥0∞ :=
  transCost rp.cost (Ω.1 : Set S) (markovBasinOfAttraction P rp.isStochasticMatrix_base Ω.1)ᶜ

lemma RegularPerturbation.radius_def (rp : RegularPerturbation P) (Ω : RecurrentClass P) :
    rp.radius Ω = transCost rp.cost (Ω.1 : Set S)
      (markovBasinOfAttraction P rp.isStochasticMatrix_base Ω.1)ᶜ := by rfl

/-- Leaving $\Omega$ to any distinct recurrent class $\Omega' \ne \Omega$ costs at least the
radius $R(\Omega)$. -/
theorem RegularPerturbation.radius_le_transCost_of_ne (rp : RegularPerturbation P)
    {Ω Ω' : RecurrentClass P} (hne : Ω' ≠ Ω) :
    rp.radius Ω ≤ transCost rp.cost (Ω.1 : Set S) (Ω'.1 : Set S) :=
  transCost_le_of_subset rp.cost (Set.Subset.refl _)
    (disjoint_markovBasinOfAttraction_of_ne P rp.isStochasticMatrix_base hne).subset_compl_right

/-- Every recurrent class has strictly positive radius $R(\Omega) > 0$. -/
theorem RegularPerturbation.radius_pos (rp : RegularPerturbation P) (Ω : RecurrentClass P) :
    0 < rp.radius Ω :=
  transCost_pos_of_disjoint_recurrentClass rp Ω.2 (Set.disjoint_left.mpr fun _ hx hxc ↦
    hxc (subset_markovBasinOfAttraction P rp.isStochasticMatrix_base Ω hx))

/-- If there exists a distinct recurrent class $\Omega' \ne \Omega$, then $R(\Omega) < \infty$. -/
theorem RegularPerturbation.radius_ne_top_of_exists_ne (rp : RegularPerturbation P)
    {Ω Ω' : RecurrentClass P} (hne : Ω' ≠ Ω) : rp.radius Ω ≠ ⊤ :=
  ne_top_of_le_ne_top (transCost_ne_top_of_nonempty rp Ω.2.nonempty Ω'.2.nonempty)
    (rp.radius_le_transCost_of_ne hne)

/-- The radius $R(\Omega)$ equals $\infty$ if and only if $\Omega$ is the unique recurrent class
of $P$. -/
theorem RegularPerturbation.radius_eq_top_iff (rp : RegularPerturbation P)
    (Ω : RecurrentClass P) : rp.radius Ω = ⊤ ↔ ∀ Ω' : RecurrentClass P, Ω' = Ω := by
  refine ⟨fun htop Ω' ↦ Classical.byContradiction (rp.radius_ne_top_of_exists_ne · htop),
    fun hall ↦ ?_⟩
  rw [RegularPerturbation.radius_def,
    (markovBasinOfAttraction_eq_univ_iff P rp.isStochasticMatrix_base Ω).mpr hall,
    Set.compl_univ, transCost_def]
  have : IsEmpty {p : List S // IsSimplePath (Ω.1 : Set S) ∅ p} := ⟨fun p ↦ p.2.getLast_mem⟩
  exact iInf_of_empty _

end Radius

section PathRecurrentClasses

variable {S : Type*} {P : Matrix S S ℝ}

/-- Map each state $x \in S$ to `some Ω` if $x$ lies in the unique recurrent class `Ω`, and `none`
if $x$ is transient. -/
noncomputable def stateRecurrentClass (P : Matrix S S ℝ) (x : S) : Option (RecurrentClass P) := by
  classical exact if h : IsRecurrentState P x then some h.exists.choose else none

lemma stateRecurrentClass_eq_some_of_mem {Ω : RecurrentClass P} {x : S} (hx : x ∈ Ω.1) :
    stateRecurrentClass P x = some Ω := by
  classical have hrec : IsRecurrentState P x := isRecurrentState_of_mem hx
  unfold stateRecurrentClass; rw [dite_eq_left hrec]
  exact congrArg some (eq_of_mem_recurrentClass hrec.exists.choose_spec hx)

lemma stateRecurrentClass_eq_none_of_not_recurrent {x : S} (hx : ¬ IsRecurrentState P x) :
    stateRecurrentClass P x = none := by
  classical unfold stateRecurrentClass; exact dite_eq_right hx

lemma mem_of_stateRecurrentClass_eq_some {x : S} {Ω : RecurrentClass P}
    (h : stateRecurrentClass P x = some Ω) : x ∈ Ω.1 := by
  classical unfold stateRecurrentClass at h; split_ifs at h with hrec
  cases h; exact hrec.exists.choose_spec

private noncomputable def destutterNe {α : Type*} (l : List α) : List α := by
  classical exact l.destutter (· ≠ ·)

private lemma destutterNe_cons_eq {α : Type*} {x y : α} (xs : List α) (h : x = y) :
    destutterNe (x :: y :: xs) = destutterNe (y :: xs) := by
  classical subst h; simp [destutterNe, List.destutter_cons_cons, ← List.destutter_cons']

private lemma destutterNe_cons_ne {α : Type*} {x y : α} (xs : List α) (h : x ≠ y) :
    destutterNe (x :: y :: xs) = x :: destutterNe (y :: xs) := by
  classical simp [destutterNe, List.destutter_cons_cons, h, ← List.destutter_cons']

private lemma destutterNe_ne_nil {α : Type*} {l : List α} (hl : l ≠ []) : destutterNe l ≠ [] := by
  classical exact fun h ↦ hl ((List.destutter_eq_nil (R := (· ≠ ·))).mp h)

private lemma isChain_destutterNe {α : Type*} (l : List α) : (destutterNe l).IsChain (· ≠ ·) := by
  classical exact List.isChain_destutter (· ≠ ·) l

private lemma destutterNe_sublist {α : Type*} (l : List α) : List.Sublist (destutterNe l) l := by
  classical exact List.destutter_sublist (· ≠ ·) l

private lemma head_congr {α : Type*} {l₁ l₂ : List α} (h₁ : l₁ ≠ []) (h₂ : l₂ ≠ [])
    (h : l₁ = l₂) : l₁.head h₁ = l₂.head h₂ := by subst h; rfl

private lemma getLast_congr {α : Type*} {l₁ l₂ : List α} (h₁ : l₁ ≠ []) (h₂ : l₂ ≠ [])
    (h : l₁ = l₂) : l₁.getLast h₁ = l₂.getLast h₂ := by subst h; rfl

private lemma head_destutterNe {α : Type*} :
    ∀ (l : List α) (hl : l ≠ []), (destutterNe l).head (destutterNe_ne_nil hl) = l.head hl
  | [], hl => absurd rfl hl
  | [_], _ => by classical simp [destutterNe]
  | a :: b :: r, _ => by
    classical by_cases hab : a = b
    · exact (head_congr _ _ (destutterNe_cons_eq r hab)).trans
        ((head_destutterNe (b :: r) (by simp)).trans (by simp [hab]))
    · exact (head_congr _ (List.cons_ne_nil a _) (destutterNe_cons_ne r hab)).trans rfl

private lemma getLast_destutterNe {α : Type*} :
    ∀ (l : List α) (hl : l ≠ []), (destutterNe l).getLast (destutterNe_ne_nil hl) = l.getLast hl
  | [], hl => absurd rfl hl
  | [_], _ => by classical simp [destutterNe]
  | a :: b :: r, _ => by
    classical by_cases hab : a = b
    · exact (getLast_congr _ _ (destutterNe_cons_eq r hab)).trans
        ((getLast_destutterNe (b :: r) (by simp)).trans (by simp))
    · simp only [destutterNe_cons_ne r hab,
        List.getLast_cons (destutterNe_ne_nil (List.cons_ne_nil b r))]
      exact (getLast_destutterNe (b :: r) (List.cons_ne_nil b r)).trans
        (List.getLast_cons (List.cons_ne_nil b r)).symm

/-- Consecutive recurrent-class sequence of a path `p : List S`, collapsing consecutive repeats
while retaining non-consecutive revisits. -/
noncomputable def pathRecurrentClasses (P : Matrix S S ℝ) (p : List S) :
    List (RecurrentClass P) := by
  classical exact (p.filterMap (stateRecurrentClass P)).destutter (· ≠ ·)

lemma pathRecurrentClasses_def (P : Matrix S S ℝ) (p : List S) :
    pathRecurrentClasses P p = by
      classical exact (p.filterMap (stateRecurrentClass P)).destutter (· ≠ ·) := by rfl

private lemma pathRecurrentClasses_eq_destutterNe (P : Matrix S S ℝ) (p : List S) :
    pathRecurrentClasses P p = destutterNe (p.filterMap (stateRecurrentClass P)) := by
  unfold pathRecurrentClasses destutterNe; congr!

private lemma pathRecurrentClasses_length_le_filterMap (P : Matrix S S ℝ) (p : List S) :
    (pathRecurrentClasses P p).length ≤ (p.filterMap (stateRecurrentClass P)).length :=
  (pathRecurrentClasses_eq_destutterNe P p ▸ destutterNe_sublist _).length_le

lemma isChain_ne_pathRecurrentClasses (P : Matrix S S ℝ) (p : List S) :
    (pathRecurrentClasses P p).IsChain (· ≠ ·) :=
  pathRecurrentClasses_eq_destutterNe P p ▸ isChain_destutterNe _

lemma pathRecurrentClasses_nil (P : Matrix S S ℝ) : pathRecurrentClasses P [] = [] := by
  classical simp [pathRecurrentClasses]

private lemma filterMap_head_eq_of_some {α β : Type*} (f : α → Option β) :
    ∀ {l : List α} (hl : l ≠ []) {b : β}, f (l.head hl) = some b →
      ∃ hne : l.filterMap f ≠ [], (l.filterMap f).head hne = b
  | [], hl, _, _ => absurd rfl hl
  | _ :: _, _, _, hb => by simp only [List.head_cons] at hb; exact ⟨by simp [hb], by simp [hb]⟩

private lemma filterMap_getLast_eq_of_some {α β : Type*} (f : α → Option β) {l : List α}
    (hl : l ≠ []) {b : β} (hb : f (l.getLast hl) = some b) :
    ∃ hne : l.filterMap f ≠ [], (l.filterMap f).getLast hne = b := by
  obtain ⟨l', a, rfl⟩ : ∃ l' a, l = l' ++ [a] :=
    ⟨l.dropLast, l.getLast hl, (List.dropLast_append_getLast hl).symm⟩
  have hfm : (l' ++ [a]).filterMap f = l'.filterMap f ++ [b] := by
    simp only [List.getLast_concat] at hb; simp [List.filterMap_append, hb]
  exact ⟨by simp [hfm], by simp [hfm]⟩

/-- If a path starts in $\Omega'$, its consecutive recurrent-class sequence begins with
$\Omega'$. -/
lemma pathRecurrentClasses_head_of_head_mem {p : List S} (hp : p ≠ []) {Ω' : RecurrentClass P}
    (hhead : p.head hp ∈ Ω'.1) :
    ∃ hne : pathRecurrentClasses P p ≠ [], (pathRecurrentClasses P p).head hne = Ω' := by
  obtain ⟨h1, h2⟩ := filterMap_head_eq_of_some (stateRecurrentClass P) hp
    (stateRecurrentClass_eq_some_of_mem hhead)
  rw [pathRecurrentClasses_eq_destutterNe]
  exact ⟨destutterNe_ne_nil h1, (head_destutterNe _ h1).trans h2⟩

/-- If a path ends in $\Omega$, its consecutive recurrent-class sequence ends with $\Omega$. -/
lemma pathRecurrentClasses_getLast_of_getLast_mem {p : List S} (hp : p ≠ []) {Ω : RecurrentClass P}
    (hlast : p.getLast hp ∈ Ω.1) :
    ∃ hne : pathRecurrentClasses P p ≠ [], (pathRecurrentClasses P p).getLast hne = Ω := by
  obtain ⟨h1, h2⟩ := filterMap_getLast_eq_of_some (stateRecurrentClass P) hp
    (stateRecurrentClass_eq_some_of_mem hlast)
  rw [pathRecurrentClasses_eq_destutterNe]
  exact ⟨destutterNe_ne_nil h1, (getLast_destutterNe _ h1).trans h2⟩

end PathRecurrentClasses

section ModifiedCost

variable {S : Type*} [Fintype S] [DecidableEq S] {P : Matrix S S ℝ}

/-- Sum of radii of the strictly intermediate entries of a list of recurrent classes. -/
noncomputable def RegularPerturbation.classListRadiusSum (rp : RegularPerturbation P)
    (L : List (RecurrentClass P)) : ℝ≥0∞ := (L.tail.dropLast.map rp.radius).sum

/-- Sum of radii of the strictly intermediate consecutive recurrent classes visited along `p`. -/
noncomputable def RegularPerturbation.intermediateRadiusSum (rp : RegularPerturbation P)
    (p : List S) : ℝ≥0∞ := rp.classListRadiusSum (pathRecurrentClasses P p)

lemma RegularPerturbation.intermediateRadiusSum_def (rp : RegularPerturbation P) (p : List S) :
    rp.intermediateRadiusSum p =
      ((pathRecurrentClasses P p).tail.dropLast.map rp.radius).sum := by rfl

/-- Sum of consecutive class-to-class transition costs along $(\Omega_1, \dots, \Omega_r)$. -/
noncomputable def RegularPerturbation.classListTransCost (rp : RegularPerturbation P) :
    List (RecurrentClass P) → ℝ≥0∞
  | [] | [_] => 0
  | Ω₁ :: Ω₂ :: rest =>
    transCost rp.cost (Ω₁.1 : Set S) (Ω₂.1 : Set S) + rp.classListTransCost (Ω₂ :: rest)

private lemma classListDropLastRadiusSum_le_classListTransCost (rp : RegularPerturbation P) :
    ∀ (L : List (RecurrentClass P)), L.IsChain (· ≠ ·) →
      (L.dropLast.map rp.radius).sum ≤ rp.classListTransCost L
  | [], _ | [_], _ => by simp [RegularPerturbation.classListTransCost]
  | A :: B :: rest, hch => by
    have ⟨hAB, htail⟩ := List.isChain_cons_cons.mp hch
    rw [List.dropLast_cons_of_ne_nil (List.cons_ne_nil B rest), List.map_cons, List.sum_cons,
      RegularPerturbation.classListTransCost]
    exact add_le_add (rp.radius_le_transCost_of_ne hAB.symm)
      (classListDropLastRadiusSum_le_classListTransCost rp (B :: rest) htail)

private lemma classListRadiusSum_le_classListTransCost (rp : RegularPerturbation P) :
    ∀ (L : List (RecurrentClass P)), L.IsChain (· ≠ ·) →
      rp.classListRadiusSum L ≤ rp.classListTransCost L
  | [], _ | [_], _ => by simp [RegularPerturbation.classListRadiusSum]
  | _ :: B :: rest, hch => by
    rw [RegularPerturbation.classListRadiusSum, List.tail_cons,
      RegularPerturbation.classListTransCost]
    exact (classListDropLastRadiusSum_le_classListTransCost rp (B :: rest)
      (List.isChain_cons_cons.mp hch).2).trans le_add_self

private lemma filterMap_sublist_cons_split {α β : Type*} (f : α → Option β) :
    ∀ {l : List α} {b : β} {L : List β}, List.Sublist (b :: L) (l.filterMap f) →
      ∃ p₁ u p₂, l = p₁ ++ u :: p₂ ∧ f u = some b ∧ List.Sublist L (p₂.filterMap f)
  | [], _, _, h => by simp at h
  | a :: as, b, L, h => by
    cases hfa : f a with
    | none =>
      rw [List.filterMap_cons_none hfa] at h
      obtain ⟨p₁, u, p₂, rfl, hu, hp₂⟩ := filterMap_sublist_cons_split f h
      exact ⟨a :: p₁, u, p₂, rfl, hu, hp₂⟩
    | some y =>
      rw [List.filterMap_cons_some hfa] at h; cases h with
      | cons _ h' =>
        obtain ⟨p₁, u, p₂, rfl, hu, hp₂⟩ := filterMap_sublist_cons_split f h'
        exact ⟨a :: p₁, u, p₂, rfl, hu, hp₂⟩
      | cons_cons _ h' => exact ⟨[], a, as, rfl, hfa, h'⟩

omit [Fintype S] [DecidableEq S] in
private lemma pathCost_le_append_cons (c : S → S → ℝ≥0∞) :
    ∀ (p₁ : List S) (u : S) (p₂ : List S), pathCost c (u :: p₂) ≤ pathCost c (p₁ ++ u :: p₂)
  | [], _, _ => le_rfl
  | _ :: _, _, _ => by rw [pathCost_append_cons]; exact le_add_self

omit [DecidableEq S] in
private lemma classListTransCost_sublist_le_pathCost (rp : RegularPerturbation P) :
    ∀ (L : List (RecurrentClass P)) (p : List S),
      List.Sublist L (p.filterMap (stateRecurrentClass P)) →
      rp.classListTransCost L ≤ pathCost rp.cost p
  | [], _, _ | [_], _, _ => by simp [RegularPerturbation.classListTransCost]
  | Ω₁ :: Ω₂ :: rest, p, hsub => by
    obtain ⟨p₁, u, tail, rfl, hu, htail⟩ :=
      filterMap_sublist_cons_split (stateRecurrentClass P) hsub
    obtain ⟨p₂, v, p₃, rfl, hv, hp₃⟩ :=
      filterMap_sublist_cons_split (stateRecurrentClass P) htail
    have hwalk_le : transCost rp.cost (Ω₁.1 : Set S) (Ω₂.1 : Set S) ≤
        pathCost rp.cost ((u :: p₂) ++ [v]) := transCost_le_of_walk rp.cost (by simp)
      (by simpa using mem_of_stateRecurrentClass_eq_some hu)
      (by simpa using mem_of_stateRecurrentClass_eq_some hv)
    have hsub_y : List.Sublist (Ω₂ :: rest) ((v :: p₃).filterMap (stateRecurrentClass P)) := by
      rw [List.filterMap_cons_some hv]; exact .cons_cons Ω₂ hp₃
    rw [RegularPerturbation.classListTransCost]
    refine (add_le_add hwalk_le
      (classListTransCost_sublist_le_pathCost rp (Ω₂ :: rest) (v :: p₃) hsub_y)).trans ?_
    rw [← pathCost_append_cons rp.cost (u :: p₂) v p₃]
    exact pathCost_le_append_cons rp.cost p₁ u (p₂ ++ v :: p₃)

omit [DecidableEq S] in
/-- Consecutive class-to-class transition costs along `pathRecurrentClasses P p` never exceed
`pathCost rp.cost p`. -/
theorem RegularPerturbation.classListTransCost_pathRecurrentClasses_le (rp : RegularPerturbation P)
    (p : List S) : rp.classListTransCost (pathRecurrentClasses P p) ≤ pathCost rp.cost p :=
  classListTransCost_sublist_le_pathCost rp (pathRecurrentClasses P p) p
    (pathRecurrentClasses_eq_destutterNe P p ▸ destutterNe_sublist _)

/-- **Nonnegativity / dominance bound for modified path costs**:
`rp.intermediateRadiusSum p ≤ pathCost rp.cost p` for every path `p`. -/
theorem RegularPerturbation.intermediateRadiusSum_le_pathCost (rp : RegularPerturbation P)
    (p : List S) : rp.intermediateRadiusSum p ≤ pathCost rp.cost p :=
  (classListRadiusSum_le_classListTransCost rp (pathRecurrentClasses P p)
    (isChain_ne_pathRecurrentClasses P p)).trans (rp.classListTransCost_pathRecurrentClasses_le p)

/-- The **modified path cost** $c^*(p) = c(p) - \sum_{j=2}^{r-1} R(\Omega_{i_j})$ of `p`. -/
noncomputable def RegularPerturbation.modifiedPathCost (rp : RegularPerturbation P)
    (p : List S) : ℝ≥0∞ := pathCost rp.cost p - rp.intermediateRadiusSum p

lemma RegularPerturbation.modifiedPathCost_def (rp : RegularPerturbation P) (p : List S) :
    rp.modifiedPathCost p = pathCost rp.cost p - rp.intermediateRadiusSum p := by rfl

lemma RegularPerturbation.modifiedPathCost_add_intermediateRadiusSum (rp : RegularPerturbation P)
    (p : List S) : rp.modifiedPathCost p + rp.intermediateRadiusSum p = pathCost rp.cost p :=
  tsub_add_cancel_of_le (rp.intermediateRadiusSum_le_pathCost p)

lemma RegularPerturbation.modifiedPathCost_le_pathCost (rp : RegularPerturbation P) (p : List S) :
    rp.modifiedPathCost p ≤ pathCost rp.cost p := tsub_le_self

/-- The **modified cost** $c^*(x, \Omega)$: infimum of `rp.modifiedPathCost p` over all finite
walks $p$ starting at $x$ and ending in $\Omega$. -/
noncomputable def RegularPerturbation.modifiedCost (rp : RegularPerturbation P) (x : S)
    (Ω : RecurrentClass P) : ℝ≥0∞ :=
  ⨅ p : {p : List S // ∃ hne : p ≠ [], p.head hne = x ∧ p.getLast hne ∈ Ω.1},
    rp.modifiedPathCost p.1

lemma RegularPerturbation.modifiedCost_def (rp : RegularPerturbation P) (x : S)
    (Ω : RecurrentClass P) :
    rp.modifiedCost x Ω = ⨅ p : {p : List S // ∃ hne : p ≠ [], p.head hne = x ∧
      p.getLast hne ∈ Ω.1}, rp.modifiedPathCost p.1 := by rfl

lemma RegularPerturbation.modifiedCost_le_of_walk (rp : RegularPerturbation P) {x : S}
    {Ω : RecurrentClass P} {p : List S} (hp : p ≠ []) (hhead : p.head hp = x)
    (hlast : p.getLast hp ∈ Ω.1) : rp.modifiedCost x Ω ≤ rp.modifiedPathCost p :=
  iInf_le (fun q : {q : List S // ∃ hne : q ≠ [], q.head hne = x ∧ q.getLast hne ∈ Ω.1} ↦
    rp.modifiedPathCost q.1) ⟨p, hp, hhead, hlast⟩

lemma RegularPerturbation.modifiedCost_le_of_isSimplePath (rp : RegularPerturbation P) {x : S}
    {Ω : RecurrentClass P} {p : List S} (hp : IsSimplePath {x} (Ω.1 : Set S) p) :
    rp.modifiedCost x Ω ≤ rp.modifiedPathCost p :=
  rp.modifiedCost_le_of_walk hp.ne_nil hp.head_mem hp.getLast_mem

/-- **Dominance of modified cost by direct transition cost**: $c^*(x, \Omega) \le c(x, \Omega)$. -/
theorem RegularPerturbation.modifiedCost_le_transCost (rp : RegularPerturbation P) (x : S)
    (Ω : RecurrentClass P) : rp.modifiedCost x Ω ≤ transCost rp.cost {x} (Ω.1 : Set S) :=
  (transCost_def rp.cost {x} Ω.1).symm ▸ le_iInf fun p ↦
    (rp.modifiedCost_le_of_isSimplePath p.2).trans (rp.modifiedPathCost_le_pathCost p.1)

lemma RegularPerturbation.modifiedCost_ne_top (rp : RegularPerturbation P) (x : S)
    (Ω : RecurrentClass P) : rp.modifiedCost x Ω ≠ ⊤ :=
  ne_top_of_le_ne_top (transCost_ne_top_of_nonempty rp (Set.singleton_nonempty x) Ω.2.nonempty)
    (rp.modifiedCost_le_transCost x Ω)

end ModifiedCost

/-! ### 3. Loop elimination, tree surgery, and Ellison's radius--coradius criterion -/

section ListLoopHelpers

variable {S : Type*} {P : Matrix S S ℝ}

private lemma exists_append_of_not_nodup {α : Type*} :
    ∀ {L : List α}, ¬ L.Nodup → ∃ A L₁ L₂ L₃, L = L₁ ++ A :: L₂ ++ A :: L₃
  | [], h => (h List.nodup_nil).elim
  | X :: xs, h => by
    classical rw [List.nodup_cons, not_and] at h
    by_cases hm : X ∈ xs
    · obtain ⟨L₂, L₃, rfl⟩ := List.mem_iff_append.mp hm; exact ⟨X, [], L₂, L₃, rfl⟩
    · obtain ⟨A, L₁, L₂, L₃, rfl⟩ := exists_append_of_not_nodup (h hm)
      exact ⟨A, X :: L₁, L₂, L₃, by simp⟩

private lemma isChain_ne_loop_mid {L₁ L₂ L₃ : List (RecurrentClass P)} {A : RecurrentClass P}
    (hch : (L₁ ++ A :: L₂ ++ A :: L₃).IsChain (· ≠ ·)) : (A :: L₂ ++ [A]).IsChain (· ≠ ·) :=
  (List.isChain_append.mp (List.isChain_append.mp (by simpa using hch :
    (L₁ ++ ((A :: L₂ ++ [A]) ++ L₃)).IsChain (· ≠ ·))).2.1).1

end ListLoopHelpers

section EllisonCriterion

variable {S : Type*} [Fintype S] [DecidableEq S] {P : Matrix S S ℝ}

private lemma sum_ne_top_of_forall : ∀ {l : List ℝ≥0∞}, (∀ r ∈ l, r ≠ ⊤) → l.sum ≠ ⊤
  | [], _ => by simp
  | a :: l, h => by
    rw [List.sum_cons]
    exact ENNReal.add_ne_top.mpr ⟨h a List.mem_cons_self,
      sum_ne_top_of_forall fun r hr ↦ h r (List.mem_cons_of_mem _ hr)⟩

private lemma classListRadiusSum_ne_top_of_exists_ne (rp : RegularPerturbation P)
    {Ω₁ Ω₂ : RecurrentClass P} (hne : Ω₁ ≠ Ω₂) (L : List (RecurrentClass P)) :
    rp.classListRadiusSum L ≠ ⊤ := sum_ne_top_of_forall fun r hr ↦ by
  obtain ⟨C, _, rfl⟩ := List.mem_map.mp hr
  exact if hC : C = Ω₁ then rp.radius_ne_top_of_exists_ne (hC ▸ hne.symm)
    else rp.radius_ne_top_of_exists_ne (Ne.symm hC)

private lemma loop_radius_diff_le (rp : RegularPerturbation P) (L₁ L₂ L₃ : List (RecurrentClass P))
    (A : RecurrentClass P) :
    rp.classListRadiusSum (L₁ ++ A :: L₂ ++ A :: L₃) ≤
      rp.classListRadiusSum (L₁ ++ A :: L₃) + ((A :: L₂).map rp.radius).sum := by
  unfold RegularPerturbation.classListRadiusSum
  cases L₁ with
  | nil => cases L₃ with
    | nil => simp
    | cons D ds =>
      simp only [List.nil_append, List.cons_append, List.tail_cons, ne_eq, reduceCtorEq,
        not_false_eq_true, List.dropLast_append_of_ne_nil, List.dropLast_cons_cons,
        List.map_append, List.map_cons, List.map_dropLast, List.sum_append, List.sum_cons]
      exact le_of_eq (by ac_rfl)
  | cons B bs => cases L₃ with
    | nil =>
      rw [show (B :: bs ++ A :: L₂ ++ [A]).tail = (bs ++ A :: L₂) ++ [A] by simp,
        List.dropLast_concat, show (B :: bs ++ [A]).tail = bs ++ [A] by simp,
        List.dropLast_concat]
      simp
    | cons D ds =>
      rw [show (B :: bs ++ A :: L₂ ++ A :: D :: ds).tail = (bs ++ A :: L₂ ++ [A]) ++ (D :: ds)
          by simp, List.dropLast_append_of_ne_nil (List.cons_ne_nil D ds),
        show (B :: bs ++ A :: D :: ds).tail = (bs ++ [A]) ++ (D :: ds) by simp,
        List.dropLast_append_of_ne_nil (List.cons_ne_nil D ds)]
      simp only [List.append_assoc, List.cons_append, List.nil_append, List.map_append,
        List.map_cons, List.map_dropLast, List.sum_append, List.sum_cons]
      exact le_of_eq (by ac_rfl)

section DestutterHelpers

private lemma destutterNe_append_of_ne {α : Type*} :
    ∀ (l₁ l₂ : List α), (∀ (h₁ : l₁ ≠ []) (h₂ : l₂ ≠ []), l₁.getLast h₁ ≠ l₂.head h₂) →
      destutterNe (l₁ ++ l₂) = destutterNe l₁ ++ destutterNe l₂
  | [], _, _ | [_], [], _ => by classical simp [destutterNe]
  | [x], y :: ys, h => by
    rw [List.singleton_append, destutterNe_cons_ne ys (by simpa using h (by simp) (by simp))]
    classical simp [destutterNe]
  | x :: z :: zs, l₂, h => by
    by_cases hxz : x = z
    · rw [List.cons_append, List.cons_append, destutterNe_cons_eq (zs ++ l₂) hxz,
        destutterNe_cons_eq zs hxz]
      exact destutterNe_append_of_ne (z :: zs) l₂ fun _ h₂ ↦ h (by simp) h₂
    · rw [List.cons_append, List.cons_append, destutterNe_cons_ne (zs ++ l₂) hxz,
        destutterNe_cons_ne zs hxz, List.cons_append]
      exact congrArg (x :: ·) (destutterNe_append_of_ne (z :: zs) l₂ fun _ h₂ ↦ h (by simp) h₂)

private lemma destutterNe_eq_of_forall_eq {α : Type*} (a : α) :
    ∀ (l₂ l₃ : List α), (∀ b ∈ l₂, b = a) → destutterNe (a :: (l₂ ++ l₃)) = destutterNe (a :: l₃)
  | [], _, _ => rfl
  | b :: bs, l₃, hall => by
    obtain rfl : b = a := hall b List.mem_cons_self
    rw [List.cons_append, destutterNe_cons_eq (bs ++ l₃) rfl]
    exact destutterNe_eq_of_forall_eq b bs l₃ fun c hc ↦ hall c (List.mem_cons_of_mem _ hc)

private lemma destutterNe_append_length_le {α : Type*} :
    ∀ (l₁ l₂ : List α), (destutterNe l₁).length ≤ (destutterNe (l₁ ++ l₂)).length
  | [], _ => Nat.zero_le _
  | [x], _ => by
    classical simp only [destutterNe, List.destutter_singleton, List.length_singleton]
    exact List.length_pos_of_ne_nil (destutterNe_ne_nil (by simp))
  | x :: y :: r, l₂ => by
    by_cases hxy : x = y
    · rw [destutterNe_cons_eq r hxy, List.cons_append, List.cons_append,
        destutterNe_cons_eq (r ++ l₂) hxy]; exact destutterNe_append_length_le (y :: r) l₂
    · rw [destutterNe_cons_ne r hxy, List.cons_append, List.cons_append,
        destutterNe_cons_ne (r ++ l₂) hxy, List.length_cons, List.length_cons]
      exact Nat.succ_le_succ (destutterNe_append_length_le (y :: r) l₂)

private lemma forall_eq_of_length_destutterNe_cons_eq_one {α : Type*} (x : α) :
    ∀ l : List α, (destutterNe (x :: l)).length = 1 → ∀ b ∈ l, b = x
  | [], _ => by simp
  | z :: zs, h => by
    by_cases hxz : x = z
    · rw [destutterNe_cons_eq zs hxz, ← hxz] at h
      exact fun b hb ↦ (List.mem_cons.mp hb).elim (· ▸ hxz.symm)
        (forall_eq_of_length_destutterNe_cons_eq_one x zs h b)
    · rw [destutterNe_cons_ne zs hxz, List.length_cons] at h
      have := List.length_pos_of_ne_nil (destutterNe_ne_nil (List.cons_ne_nil z zs)); omega

private lemma destutterNe_append_eq_of_length_eq {α : Type*} :
    ∀ (l₁ l₂ l₃ : List α),
      (destutterNe (l₁ ++ l₂)).length = (destutterNe l₁).length →
      destutterNe (l₁ ++ l₂ ++ l₃) = destutterNe (l₁ ++ l₃)
  | [], l₂, l₃, h => by
    classical simp only [destutterNe, List.nil_append, List.destutter_nil, List.length_nil,
      List.length_eq_zero_iff, List.destutter_eq_nil] at h; subst h; rfl
  | [x], l₂, l₃, h => by
    rw [List.singleton_append] at h; rw [List.append_assoc, List.singleton_append]
    exact destutterNe_eq_of_forall_eq x l₂ l₃
      (forall_eq_of_length_destutterNe_cons_eq_one x l₂ (by simpa [destutterNe] using h))
  | x :: y :: r, l₂, l₃, h => by
    by_cases hxy : x = y
    · rw [destutterNe_cons_eq r hxy, List.cons_append, List.cons_append,
        destutterNe_cons_eq (r ++ l₂) hxy] at h
      simp only [List.append_assoc, List.cons_append]
      rw [destutterNe_cons_eq (r ++ (l₂ ++ l₃)) hxy, destutterNe_cons_eq (r ++ l₃) hxy]
      simpa [List.append_assoc] using destutterNe_append_eq_of_length_eq (y :: r) l₂ l₃ h
    · rw [destutterNe_cons_ne r hxy, List.cons_append, List.cons_append,
        destutterNe_cons_ne (r ++ l₂) hxy, List.length_cons, List.length_cons] at h
      simp only [List.append_assoc, List.cons_append]
      rw [destutterNe_cons_ne (r ++ (l₂ ++ l₃)) hxy, destutterNe_cons_ne (r ++ l₃) hxy]
      exact congrArg (x :: ·) (by simpa [List.append_assoc] using
        destutterNe_append_eq_of_length_eq (y :: r) l₂ l₃ (Nat.succ.inj h))

private lemma first_mem_split {α : Type*} :
    ∀ {l : List α} {a : α}, a ∈ l → ∃ l₁ l₂, l = l₁ ++ a :: l₂ ∧ a ∉ l₁
  | [], _, ha => by cases ha
  | x :: xs, a, ha => by
    classical by_cases hxa : x = a
    · subst hxa; exact ⟨[], xs, rfl, by simp⟩
    · obtain ⟨l₁, l₂, rfl, hl₁⟩ :=
        first_mem_split ((List.mem_cons.mp ha).resolve_left (Ne.symm hxa))
      exact ⟨x :: l₁, l₂, rfl, by simp [Ne.symm hxa, hl₁]⟩

private lemma sublist_cons_of_sublist_append_notMem {α : Type*} :
    ∀ {a : α} {t l₁ l₂ : List α},
      List.Sublist (a :: t) (l₁ ++ a :: l₂) → a ∉ l₁ → List.Sublist t l₂
  | _, _, [], _, h, _ => by
    cases h with | cons _ h' => exact List.sublist_of_cons_sublist h' | cons_cons _ h' => exact h'
  | a, t, x :: xs, l₂, h, hnot => by
    have hxa : x ≠ a := fun hx ↦ hnot (hx ▸ List.mem_cons_self)
    cases h with
    | cons _ h' =>
      exact sublist_cons_of_sublist_append_notMem h' fun hx ↦ hnot (List.mem_cons_of_mem _ hx)
    | cons_cons _ _ => exact absurd rfl hxa

private lemma mem_destutterNe {α : Type*} {a : α} : ∀ {l : List α}, a ∈ l → a ∈ destutterNe l
  | [], ha => by cases ha
  | [_], ha => by classical simpa [destutterNe] using ha
  | x :: y :: xs, ha => by
    classical by_cases hxy : x = y
    · rw [destutterNe_cons_eq xs hxy]
      exact (List.mem_cons.mp ha).elim (fun h ↦ mem_destutterNe (h ▸ hxy ▸ List.mem_cons_self))
        mem_destutterNe
    · rw [destutterNe_cons_ne xs hxy]
      exact (List.mem_cons.mp ha).elim (· ▸ List.mem_cons_self)
        fun h ↦ List.mem_cons_of_mem _ (mem_destutterNe h)

private lemma not_nodup_destutterNe_split {α : Type*} {F : List α} (h : ¬ (destutterNe F).Nodup) :
    ∃ A F₁ F₂ F₃, F = F₁ ++ A :: F₂ ++ A :: F₃ ∧ A ∉ F₁ ∧ A ∉ F₃ ∧ (∃ B ∈ F₂, B ≠ A) := by
  obtain ⟨A, L₁, L₂, L₃, hLeq⟩ := exists_append_of_not_nodup h
  have hch : (L₁ ++ A :: L₂ ++ A :: L₃).IsChain (· ≠ ·) := hLeq ▸ isChain_destutterNe F
  rcases L₂ with _ | ⟨B, hs⟩; · simp at hch
  have hBne : B ≠ A := (List.isChain_cons_cons.mp (List.isChain_append.mp (by
    simpa using hch : (L₁ ++ A :: B :: (hs ++ A :: L₃)).IsChain (· ≠ ·))).2.1).1.symm
  have hs1 : List.Sublist [A, B, A] (L₁ ++ A :: (B :: hs) ++ A :: L₃) := by simp [List.append_assoc]
  have hsub3 : List.Sublist [A, B, A] F := hs1.trans (hLeq ▸ destutterNe_sublist F)
  obtain ⟨F₁, R, hFR, hAF₁⟩ := first_mem_split (a := A) (hsub3.mem (by simp))
  have hR_sub : List.Sublist [B, A] R := sublist_cons_of_sublist_append_notMem (hFR ▸ hsub3) hAF₁
  obtain ⟨F₃r, F₂r, hRrev, hAF₃r⟩ :=
    first_mem_split (a := A) (List.mem_reverse.mpr (hR_sub.mem (by simp)))
  have hR_eq : R = F₂r.reverse ++ A :: F₃r.reverse := by
    simpa [List.reverse_append] using congrArg List.reverse hRrev
  have hB_in : B ∈ F₂r.reverse := by
    have hrev_sub : List.Sublist [A, B] (F₃r ++ A :: F₂r) := hRrev ▸ by simpa using hR_sub.reverse
    exact List.mem_reverse.mpr
      ((sublist_cons_of_sublist_append_notMem hrev_sub hAF₃r).mem (by simp))
  exact ⟨A, F₁, F₂r.reverse, F₃r.reverse, by simp [hFR, hR_eq], hAF₁, by simpa using hAF₃r,
    B, hB_in, hBne⟩

end DestutterHelpers

private lemma filterMap_eq_append_cons {α β : Type*} (f : α → Option β) :
    ∀ (p : List α) (F₁ : List β) (b : β) (F₂ : List β),
      p.filterMap f = F₁ ++ b :: F₂ →
      ∃ p₁ u p₂, p = p₁ ++ u :: p₂ ∧ p₁.filterMap f = F₁ ∧ f u = some b ∧ p₂.filterMap f = F₂
  | [], _, _, _, h => by simp at h
  | a :: as, F₁, b, F₂, h => by
    cases hfa : f a with
    | none =>
      rw [List.filterMap_cons_none hfa] at h
      obtain ⟨p₁, u, p₂, rfl, h1, hu, h2⟩ := filterMap_eq_append_cons f as F₁ b F₂ h
      exact ⟨a :: p₁, u, p₂, rfl, by rw [List.filterMap_cons_none hfa, h1], hu, h2⟩
    | some y =>
      rw [List.filterMap_cons_some hfa] at h; cases F₁ with
      | nil =>
        simp only [List.nil_append, List.cons.injEq] at h
        exact ⟨[], a, as, rfl, rfl, h.1 ▸ hfa, h.2⟩
      | cons c F₁' =>
        simp only [List.cons_append, List.cons.injEq] at h
        obtain ⟨p₁, u, p₂, rfl, h1, hu, h2⟩ := filterMap_eq_append_cons f as F₁' b F₂ h.2
        exact ⟨a :: p₁, u, p₂, rfl, by rw [List.filterMap_cons_some hfa, h.1, h1], hu, h2⟩

omit [DecidableEq S] in
private lemma exists_zero_cost_list_in_recurrentClass (rp : RegularPerturbation P)
    {A : RecurrentClass P} {u v : S} (hu : u ∈ A.1) (hv : v ∈ A.1) :
    ∃ q : List S, ∃ hq : q ≠ [], q.head hq = u ∧ q.getLast hq = v ∧
      (∀ w ∈ q, stateRecurrentClass P w = some A) ∧ pathCost rp.cost q = 0 := by
  obtain ⟨q, hq, hhead, hlast, hch⟩ := (posReaches_iff_exists_list P u v).mp (A.2.posReaches hu hv)
  have hin : ∀ (l : List S) (hl : l ≠ []), l.head hl ∈ A.1 →
      l.IsChain (fun a b ↦ 0 < P a b) → ∀ w ∈ l, w ∈ A.1 := fun l ↦ by
    induction l with
    | nil => exact fun hl ↦ absurd rfl hl
    | cons a r ih =>
      intro _ ha hlc w hw; rcases List.mem_cons.mp hw with rfl | hwr
      · exact ha
      · cases r with | nil => cases hwr | cons b bs =>
        exact ih (by simp) (A.2.mem_of_pos ha (List.isChain_cons_cons.mp hlc).1)
          (List.isChain_cons_cons.mp hlc).2 w hwr
  exact ⟨q, hq, hhead, hlast,
    fun w hw ↦ stateRecurrentClass_eq_some_of_mem (hin q hq (hhead ▸ hu) hch w hw),
    (pathCost_eq_zero_iff rp.cost q).mpr
      (hch.imp fun a b hab ↦ (rp.cost_eq_zero_iff_base_pos a b).mpr hab)⟩

private lemma head_append_cons_eq {α : Type*} (l₁ l₂ : List α) (u : α)
    (h : l₁ ++ u :: l₂ ≠ []) :
    (l₁ ++ u :: l₂).head h = if hn : l₁ = [] then u else l₁.head hn := by cases l₁ <;> simp

private lemma getLast_append_cons_eq {α : Type*} (l₁ l₂ : List α) (u : α)
    (h : l₁ ++ u :: l₂ ≠ []) :
    (l₁ ++ u :: l₂).getLast h = if hn : l₂ = [] then u else l₂.getLast hn := by
  cases l₂ with | nil => simp | cons d ds => simp [List.getLast_append_of_ne_nil]

private lemma walk_class_loop_elimination (rp : RegularPerturbation P) {x : S}
    {Ω : RecurrentClass P} :
    ∀ (n : ℕ) (p : List S) (hp : p ≠ []),
      (pathRecurrentClasses P p).length ≤ n → p.head hp = x → p.getLast hp ∈ Ω.1 →
      ∃ (q : List S) (hq : q ≠ []), q.head hq = x ∧ q.getLast hq ∈ Ω.1 ∧
        (pathRecurrentClasses P q).Nodup ∧ rp.modifiedPathCost q ≤ rp.modifiedPathCost p := by
  classical intro n; induction n with
  | zero => exact fun p hp hlen hhead hlast ↦ ⟨p, hp, hhead, hlast,
      List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hlen) ▸ List.nodup_nil, le_rfl⟩
  | succ n ih =>
    intro p hp hlen hhead hlast
    by_cases hnodup : (pathRecurrentClasses P p).Nodup
    · exact ⟨p, hp, hhead, hlast, hnodup, le_rfl⟩
    · rw [pathRecurrentClasses_eq_destutterNe] at hnodup
      obtain ⟨A, F₁, F₂, F₃, hFeq, hAF₁, hAF₃, B, hBF₂, hBA⟩ := not_nodup_destutterNe_split hnodup
      obtain ⟨p₁, u, p_tail, rfl, hp₁_fm, hu_fm, hptail_fm⟩ := filterMap_eq_append_cons
        (stateRecurrentClass P) p F₁ A (F₂ ++ A :: F₃) (by simpa [List.append_assoc] using hFeq)
      obtain ⟨p₂, v, p₃, rfl, hp₂_fm, hv_fm, hp₃_fm⟩ :=
        filterMap_eq_append_cons (stateRecurrentClass P) p_tail F₂ A F₃ hptail_fm
      obtain ⟨q, hq, hq_head, hq_last, hq_fm, hq_cost⟩ := exists_zero_cost_list_in_recurrentClass
        rp (mem_of_stateRecurrentClass_eq_some hu_fm) (mem_of_stateRecurrentClass_eq_some hv_fm)
      obtain ⟨q₀, qt, hqt⟩ := List.exists_cons_of_ne_nil hq
      rw [show q₀ = u by simpa [hqt] using hq_head] at hqt
      obtain ⟨qi, hqi⟩ : ∃ qi, q = qi ++ [v] :=
        ⟨q.dropLast, hq_last ▸ (List.dropLast_append_getLast hq).symm⟩
      let p' : List S := p₁ ++ q ++ p₃; have hp'_ne : p' ≠ [] := by simp [p', hq]
      have hp'_head : p'.head hp'_ne = x := by
        rw [head_congr hp'_ne (by simp) (show p' = p₁ ++ u :: (qt ++ p₃) by simp [p', hqt]),
          head_append_cons_eq, ← head_append_cons_eq p₁ (p₂ ++ v :: p₃) u hp]; exact hhead
      have hp'_last : p'.getLast hp'_ne ∈ Ω.1 := by
        have hpeq : p₁ ++ u :: (p₂ ++ v :: p₃) = (p₁ ++ u :: p₂) ++ v :: p₃ := by simp
        rw [getLast_congr hp'_ne (by simp) (show p' = (p₁ ++ qi) ++ v :: p₃ by simp [p', hqi]),
          getLast_append_cons_eq, ← getLast_append_cons_eq (p₁ ++ u :: p₂) p₃ v (hpeq ▸ hp),
          ← getLast_congr hp _ hpeq]; exact hlast
      obtain ⟨m₀, M_mid, hMm⟩ := List.exists_cons_of_ne_nil
        (destutterNe_ne_nil (by simp) : destutterNe (A :: F₂ ++ [A]) ≠ [])
      have hm₀ : m₀ = A :=
        (head_congr (destutterNe_ne_nil (by simp)) (List.cons_ne_nil m₀ M_mid) hMm).symm.trans
          (by simpa using head_destutterNe (A :: F₂ ++ [A]) (by simp))
      rw [hm₀] at hMm
      have hB_in_M : B ∈ A :: M_mid := hMm ▸ mem_destutterNe (by simp [hBF₂])
      have hmid_ne : M_mid ≠ [] := fun hn ↦ hBA (by simpa [hn] using hB_in_M)
      have hM_last : M_mid.getLast hmid_ne = A :=
        ((List.getLast_cons hmid_ne).symm.trans
          (getLast_congr (destutterNe_ne_nil (by simp)) (List.cons_ne_nil A M_mid) hMm).symm).trans
          (by simpa using getLast_destutterNe (A :: F₂ ++ [A]) (by simp))
      let L₂ := M_mid.dropLast
      have hM_split : M_mid = L₂ ++ [A] := hM_last ▸ (List.dropLast_append_getLast hmid_ne).symm
      have hL₂_ne : L₂ ≠ [] := fun hn ↦ hBA (by simpa [hM_split, hn] using hB_in_M)
      have hM_eq : destutterNe (A :: F₂ ++ [A]) = A :: L₂ ++ [A] := by
        simpa [List.cons_append] using hMm.trans (congrArg (A :: ·) hM_split)
      have hd₁ : ∀ M (hM : M ≠ []), M.head hM = A →
          destutterNe (F₁ ++ M) = destutterNe F₁ ++ destutterNe M := fun M _ hMh ↦
        destutterNe_append_of_ne F₁ M fun h₁ _ hm ↦ hAF₁ ((hm.trans hMh) ▸ List.getLast_mem h₁)
      have hd₃ : ∀ M (hM : M ≠ []), M.getLast hM = A →
          destutterNe (M ++ F₃) = destutterNe M ++ destutterNe F₃ := fun M _ hMl ↦
        destutterNe_append_of_ne M F₃ fun _ h₃ hm ↦ hAF₃ ((hMl.symm.trans hm) ▸ List.head_mem h₃)
      let L₁ := destutterNe F₁; let L₃ := destutterNe F₃
      have hL_eq : pathRecurrentClasses P (p₁ ++ u :: (p₂ ++ v :: p₃)) =
          L₁ ++ A :: L₂ ++ A :: L₃ := by
        have hfm : (p₁ ++ u :: (p₂ ++ v :: p₃)).filterMap (stateRecurrentClass P) =
            F₁ ++ ((A :: F₂ ++ [A]) ++ F₃) := by
          simp [List.filterMap_append, hp₁_fm, hu_fm, hp₂_fm, hv_fm, hp₃_fm]
        rw [pathRecurrentClasses_eq_destutterNe, hfm, hd₁ ((A :: F₂ ++ [A]) ++ F₃) (by simp)
          (by simp), hd₃ (A :: F₂ ++ [A]) (by simp) (by simp), hM_eq]
        simp only [L₁, L₃, List.append_assoc, List.cons_append, List.nil_append]
      have hL'_eq : pathRecurrentClasses P p' = L₁ ++ A :: L₃ := by
        have hq_all : ∀ b ∈ q.filterMap (stateRecurrentClass P), b = A := fun b hb ↦ by
          obtain ⟨w, hw, hwb⟩ := List.mem_filterMap.mp hb
          exact Option.some.inj (hwb.symm.trans (hq_fm w hw))
        have hq_fm_ne : q.filterMap (stateRecurrentClass P) ≠ [] := by
          obtain ⟨w, _, rfl⟩ := List.exists_cons_of_ne_nil hq; simp [hq_fm w List.mem_cons_self]
        obtain ⟨qf₀, qfs, hqf⟩ := List.exists_cons_of_ne_nil hq_fm_ne
        rw [hq_all qf₀ (hqf ▸ List.mem_cons_self)] at hqf
        rw [pathRecurrentClasses_eq_destutterNe,
          show p'.filterMap (stateRecurrentClass P) = F₁ ++ ((A :: qfs) ++ F₃) by
            simp [p', List.filterMap_append, hp₁_fm, hp₃_fm, hqf],
          hd₁ ((A :: qfs) ++ F₃) (by simp) (by simp), List.cons_append,
          destutterNe_eq_of_forall_eq A qfs F₃
            (fun b hb ↦ hq_all b (hqf ▸ List.mem_cons_of_mem _ hb)),
          show A :: F₃ = [A] ++ F₃ from rfl, hd₃ [A] (by simp) (by simp)]
        simp [L₁, L₃, destutterNe]
      have hp'_len : (pathRecurrentClasses P p').length ≤ n := by
        rw [hL'_eq]; have hlenL := hL_eq ▸ hlen; have := List.length_pos_of_ne_nil hL₂_ne
        simp only [List.length_append, List.length_cons] at hlenL ⊢; omega
      have hp_split_cost : pathCost rp.cost (p₁ ++ u :: (p₂ ++ v :: p₃)) =
          pathCost rp.cost p' + pathCost rp.cost (u :: (p₂ ++ [v])) := by
        have hp'1 : pathCost rp.cost (p₁ ++ q) = pathCost rp.cost (p₁ ++ [u]) := by
          rw [hqt, pathCost_append_cons, ← hqt, hq_cost, add_zero]
        have hp'2 : pathCost rp.cost p' =
            pathCost rp.cost (p₁ ++ q) + pathCost rp.cost (v :: p₃) := by
          rw [show p' = (p₁ ++ qi) ++ v :: p₃ by simp [p', hqi], pathCost_append_cons,
            show p₁ ++ qi ++ [v] = p₁ ++ q by simp [hqi]]
        rw [show p₁ ++ u :: (p₂ ++ v :: p₃) = (p₁ ++ u :: p₂) ++ v :: p₃ by simp,
          pathCost_append_cons, show (p₁ ++ u :: p₂) ++ [v] = p₁ ++ u :: (p₂ ++ [v]) by simp,
          pathCost_append_cons, hp'2, hp'1]; ac_rfl
      have hmid_ch : (A :: L₂ ++ [A]).IsChain (· ≠ ·) :=
        isChain_ne_loop_mid (hL_eq ▸ isChain_ne_pathRecurrentClasses P _)
      have hmid_rad : ((A :: L₂).map rp.radius).sum ≤ pathCost rp.cost (u :: (p₂ ++ [v])) := by
        have h1 := classListDropLastRadiusSum_le_classListTransCost rp (A :: L₂ ++ [A]) hmid_ch
        rw [List.dropLast_concat] at h1
        have hmc : pathRecurrentClasses P (u :: (p₂ ++ [v])) = A :: L₂ ++ [A] := by
          rw [pathRecurrentClasses_eq_destutterNe, show (u :: (p₂ ++ [v])).filterMap
            (stateRecurrentClass P) = A :: F₂ ++ [A] by
              simp [List.filterMap_cons_some hu_fm, List.filterMap_append, hp₂_fm, hv_fm]]
          exact hM_eq
        exact h1.trans (hmc ▸ rp.classListTransCost_pathRecurrentClasses_le _)
      have hrad_diff : rp.intermediateRadiusSum (p₁ ++ u :: (p₂ ++ v :: p₃)) ≤
          rp.intermediateRadiusSum p' + ((A :: L₂).map rp.radius).sum := by
        rw [RegularPerturbation.intermediateRadiusSum_def,
          RegularPerturbation.intermediateRadiusSum_def, hL'_eq, hL_eq]
        exact loop_radius_diff_le rp L₁ L₂ L₃ A
      obtain ⟨B₀, _, hL₂⟩ := List.exists_cons_of_ne_nil hL₂_ne
      have hCne' : A ≠ B₀ := (List.isChain_cons_cons.mp (hL₂ ▸ hmid_ch)).1
      have hstep : rp.modifiedPathCost p' ≤ rp.modifiedPathCost (p₁ ++ u :: (p₂ ++ v :: p₃)) :=
        (ENNReal.add_le_add_iff_right (classListRadiusSum_ne_top_of_exists_ne rp hCne' _)).mp
          (calc rp.modifiedPathCost p' + rp.intermediateRadiusSum (p₁ ++ u :: (p₂ ++ v :: p₃))
              ≤ rp.modifiedPathCost p' + (rp.intermediateRadiusSum p' +
                  ((A :: L₂).map rp.radius).sum) := add_le_add le_rfl hrad_diff
            _ = pathCost rp.cost p' + ((A :: L₂).map rp.radius).sum := by
                rw [← add_assoc, rp.modifiedPathCost_add_intermediateRadiusSum p']
            _ ≤ pathCost rp.cost p' + pathCost rp.cost (u :: (p₂ ++ [v])) :=
                add_le_add le_rfl hmid_rad
            _ = _ := hp_split_cost.symm.trans
                (rp.modifiedPathCost_add_intermediateRadiusSum _).symm)
      obtain ⟨q_out, hq_out, hqh, hql, hqn, hqm⟩ := ih p' hp'_ne hp'_len hp'_head hp'_last
      exact ⟨q_out, hq_out, hqh, hql, hqn, hqm.trans hstep⟩

omit [DecidableEq S] in
private lemma nodup_recurrentClass_length_le {L : List (RecurrentClass P)} (h : L.Nodup) :
    L.length ≤ Fintype.card S := by
  have hinj : Function.Injective (fun C : RecurrentClass P ↦ C.2.nonempty.choose) :=
    fun C₁ C₂ (hEq : C₁.2.nonempty.choose = C₂.2.nonempty.choose) ↦
      eq_of_mem_recurrentClass C₁.2.nonempty.choose_spec (hEq ▸ C₂.2.nonempty.choose_spec)
  simpa using (h.map hinj).length_le_card

private lemma walk_length_reduction (rp : RegularPerturbation P) {x : S} {Ω : RecurrentClass P} :
    ∀ (n : ℕ) (q : List S) (hq : q ≠ []),
      q.length ≤ n → (pathRecurrentClasses P q).Nodup → q.head hq = x → q.getLast hq ∈ Ω.1 →
      ∃ (q' : List S) (hq' : q' ≠ []), q'.head hq' = x ∧ q'.getLast hq' ∈ Ω.1 ∧
        (pathRecurrentClasses P q').Nodup ∧ q'.length ≤ (Fintype.card S + 1) * Fintype.card S ∧
        rp.modifiedPathCost q' ≤ rp.modifiedPathCost q := by
  classical intro n; induction n with
  | zero => exact fun q hq hlen _ _ _ ↦
      absurd (List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hlen)) hq
  | succ n ih =>
    intro q hq hlen hnodup hhead hlast
    by_cases hbound : q.length ≤ (Fintype.card S + 1) * Fintype.card S
    · exact ⟨q, hq, hhead, hlast, hnodup, hbound, le_rfl⟩
    · have hgt : (Fintype.card S + 1) * Fintype.card S < q.length := Nat.lt_of_not_ge hbound
      let prefLen : Fin q.length → ℕ := fun k ↦ (pathRecurrentClasses P (q.take (k.1 + 1))).length
      have hpref_le : ∀ k : Fin q.length, prefLen k < Fintype.card S + 1 := fun k ↦ by
        have hfm : q.filterMap (stateRecurrentClass P) = (q.take (k.1 + 1)).filterMap
            (stateRecurrentClass P) ++ (q.drop (k.1 + 1)).filterMap (stateRecurrentClass P) := by
          conv_lhs => rw [← List.take_append_drop (k.1 + 1) q, List.filterMap_append]
        have hle := hfm ▸ destutterNe_append_length_le
          ((q.take (k.1 + 1)).filterMap (stateRecurrentClass P))
          ((q.drop (k.1 + 1)).filterMap (stateRecurrentClass P))
        exact Nat.lt_succ_of_le ((by simpa only [prefLen, pathRecurrentClasses_eq_destutterNe]
          using hle : prefLen k ≤ (pathRecurrentClasses P q).length).trans
            (nodup_recurrentClass_length_le hnodup))
      obtain ⟨i, j, hne_ij, heq_tag⟩ := Fintype.exists_ne_map_eq_of_card_lt
        (fun k : Fin q.length ↦ ((⟨prefLen k, hpref_le k⟩ : Fin (Fintype.card S + 1)), q[k.1]))
        (by simpa [Fintype.card_prod, Fintype.card_fin] using hgt)
      obtain ⟨i', j', hlt_ij, hpref_eq, hval_eq⟩ :
          ∃ i' j' : Fin q.length, i'.1 < j'.1 ∧ prefLen i' = prefLen j' ∧ q[i'.1] = q[j'.1] := by
        rcases Nat.lt_or_gt_of_ne (fun h ↦ hne_ij (Fin.ext h)) with h1 | h2
        · exact ⟨i, j, h1, congrArg (Fin.val ∘ Prod.fst) heq_tag, congrArg Prod.snd heq_tag⟩
        · exact ⟨j, i, h2, (congrArg (Fin.val ∘ Prod.fst) heq_tag).symm,
            (congrArg Prod.snd heq_tag).symm⟩
      let a := q.take i'.1; let b := (q.drop (i'.1 + 1)).take (j'.1 - i'.1 - 1)
      let c := q.drop (j'.1 + 1); let u := q[i'.1]
      have htake_succ : q.take (i'.1 + 1) = a ++ [u] := List.take_succ_eq_append_getElem i'.isLt
      have hdrop_split : q.drop (i'.1 + 1) = (b ++ [u]) ++ c := by
        have hlen_rem : j'.1 - i'.1 - 1 < (q.drop (i'.1 + 1)).length := by simp; omega
        have hget : (q.drop (i'.1 + 1))[j'.1 - i'.1 - 1]'hlen_rem = u := by
          rw [List.getElem_drop]
          simp [show i'.1 + 1 + (j'.1 - i'.1 - 1) = j'.1 by omega, u, hval_eq]
        rw [← List.take_append_drop (j'.1 - i'.1 - 1 + 1) (q.drop (i'.1 + 1)),
          List.take_succ_eq_append_getElem hlen_rem, hget, List.drop_drop,
          show i'.1 + 1 + (j'.1 - i'.1 - 1 + 1) = j'.1 + 1 by omega]
      have hq_decomp : q = a ++ u :: (b ++ u :: c) := by
        have h1 := (List.take_append_drop (i'.1 + 1) q).symm; rw [htake_succ, hdrop_split] at h1
        simpa using h1
      let q' : List S := a ++ u :: c; have hq'_ne : q' ≠ [] := by simp [q']
      have hq'_head : q'.head hq'_ne = x := by
        rw [head_append_cons_eq a c u hq'_ne,
          ← head_append_cons_eq a (b ++ u :: c) u (hq_decomp ▸ hq)]
        simpa [← hq_decomp] using hhead
      have hq'_last : q'.getLast hq'_ne ∈ Ω.1 := by
        have hq2 : q = (a ++ u :: b) ++ u :: c := by simpa using hq_decomp
        exact ((getLast_append_cons_eq a c u hq'_ne).trans
          (getLast_append_cons_eq (a ++ u :: b) c u (hq2 ▸ hq)).symm) ▸
            (by simpa [← hq2] using hlast)
      have hq'_classes : pathRecurrentClasses P q' = pathRecurrentClasses P q := by
        have hq_take_j : q.take (j'.1 + 1) = (a ++ [u]) ++ (b ++ [u]) := by
          have hlen_bu : (b ++ [u]).length = j'.1 - i'.1 := by simp [b]; omega
          rw [show j'.1 + 1 = (i'.1 + 1) + (j'.1 - i'.1) by omega, List.take_add, htake_succ,
            hdrop_split, ← hlen_bu, List.take_left]
        have hlen_eq : (destutterNe ((a ++ [u]).filterMap (stateRecurrentClass P) ++
            (b ++ [u]).filterMap (stateRecurrentClass P))).length =
            (destutterNe ((a ++ [u]).filterMap (stateRecurrentClass P))).length := by
          rw [← List.filterMap_append, ← hq_take_j, ← htake_succ,
            ← pathRecurrentClasses_eq_destutterNe, ← pathRecurrentClasses_eq_destutterNe]
          exact hpref_eq.symm
        rw [pathRecurrentClasses_eq_destutterNe, pathRecurrentClasses_eq_destutterNe,
          show q.filterMap (stateRecurrentClass P) =
            (a ++ [u]).filterMap (stateRecurrentClass P) ++
              (b ++ [u]).filterMap (stateRecurrentClass P) ++ c.filterMap (stateRecurrentClass P)
            by rw [show q = ((a ++ [u]) ++ (b ++ [u])) ++ c by simpa using hq_decomp,
              List.filterMap_append, List.filterMap_append],
          show q'.filterMap (stateRecurrentClass P) =
            (a ++ [u]).filterMap (stateRecurrentClass P) ++ c.filterMap (stateRecurrentClass P) by
              rw [show q' = (a ++ [u]) ++ c by simp [q'], List.filterMap_append]]
        exact (destutterNe_append_eq_of_length_eq _ _ _ hlen_eq).symm
      have hq'_len : q'.length ≤ n := by
        have h1 := congrArg List.length hq_decomp; simp [List.length_append] at h1
        have h2 : q'.length = a.length + c.length + 1 := by simp [q', List.length_append]; omega
        omega
      have hq'_cost : rp.modifiedPathCost q' ≤ rp.modifiedPathCost q := by
        have hcost_q : pathCost rp.cost q = pathCost rp.cost (a ++ [u]) +
            pathCost rp.cost (u :: (b ++ [u])) + pathCost rp.cost (u :: c) := by
          conv_lhs => rw [show q = (a ++ u :: b) ++ u :: c by simpa using hq_decomp,
            pathCost_append_cons, show (a ++ u :: b) ++ [u] = a ++ u :: (b ++ [u]) by simp,
            pathCost_append_cons]
        have hpc : pathCost rp.cost q' ≤ pathCost rp.cost q := by
          rw [show pathCost rp.cost q' = pathCost rp.cost (a ++ [u]) + pathCost rp.cost (u :: c)
            from pathCost_append_cons rp.cost a u c, hcost_q, add_assoc (pathCost rp.cost _)]
          exact add_le_add le_rfl le_add_self
        rw [RegularPerturbation.modifiedPathCost_def, RegularPerturbation.modifiedPathCost_def,
          show rp.intermediateRadiusSum q' = rp.intermediateRadiusSum q by
            simp [RegularPerturbation.intermediateRadiusSum_def, hq'_classes]]
        exact tsub_le_tsub_right hpc _
      obtain ⟨q_out, hq_out, hqh, hql, hqn, hqb, hqm⟩ :=
        ih q' hq'_ne hq'_len (hq'_classes ▸ hnodup) hq'_head hq'_last
      exact ⟨q_out, hq_out, hqh, hql, hqn, hqb, hqm.trans hq'_cost⟩

omit [Fintype S] [DecidableEq S] in
private lemma nodup_pathRecurrentClasses_of_length_le_two (p : List S) (hp : p.length ≤ 2) :
    (pathRecurrentClasses P p).Nodup := by
  have hch := isChain_ne_pathRecurrentClasses P p
  have hlen : (pathRecurrentClasses P p).length ≤ 2 :=
    (pathRecurrentClasses_length_le_filterMap P p).trans ((List.length_filterMap_le _ _).trans hp)
  rcases hL : pathRecurrentClasses P p with _ | ⟨a, _ | ⟨b, _ | ⟨c, cs⟩⟩⟩ <;>
    [simp; simp; simpa using (List.isChain_cons_cons.mp (hL ▸ hch)).1; simp [hL] at hlen]

/-- On a finite state space, `rp.modifiedCost x Ω` is finite and attained by some walk from $x$ to
$\Omega$ whose consecutive recurrent-class sequence is duplicate-free (`Nodup`). -/
theorem RegularPerturbation.exists_walk_eq_modifiedCost (rp : RegularPerturbation P)
    (x : S) (Ω : RecurrentClass P) :
    ∃ (p : List S) (hne : p ≠ []), p.head hne = x ∧ p.getLast hne ∈ Ω.1 ∧
      (pathRecurrentClasses P p).Nodup ∧ rp.modifiedPathCost p = rp.modifiedCost x Ω := by
  classical
  let bound : ℕ := (Fintype.card S + 1) * Fintype.card S
  let Bounded := {p : List S // (∃ hne : p ≠ [], p.head hne = x ∧ p.getLast hne ∈ Ω.1) ∧
    (pathRecurrentClasses P p).Nodup ∧ p.length ≤ bound}
  have hencode_inj : Function.Injective (fun p : Bounded ↦ fun i : Fin bound ↦ p.1[i.1]?) :=
    fun ⟨p₁, _, _, hp₁⟩ ⟨p₂, _, _, hp₂⟩ heq ↦ Subtype.ext (List.ext_getElem? fun i ↦
      if hi : i < bound then congrFun heq ⟨i, hi⟩ else by
        rw [List.getElem?_eq_none (hp₁.trans (by omega)),
          List.getElem?_eq_none (hp₂.trans (by omega))])
  have := Finite.of_injective _ hencode_inj; cases nonempty_fintype Bounded
  obtain ⟨y, hy⟩ := Ω.2.nonempty
  have hne : Bounded := by
    by_cases hxΩ : x ∈ Ω.1
    · exact ⟨[x], ⟨by simp, rfl, hxΩ⟩, nodup_pathRecurrentClasses_of_length_le_two [x] (by simp),
        by simp only [List.length_singleton, bound]; nlinarith [Fintype.card_pos_iff.mpr ⟨y⟩]⟩
    · have hcard2 : 2 ≤ Fintype.card S := Fintype.one_lt_card_iff.mpr ⟨x, y, fun h ↦ hxΩ (h ▸ hy)⟩
      exact ⟨[x, y], ⟨by simp, rfl, hy⟩,
        nodup_pathRecurrentClasses_of_length_le_two [x, y] (by simp),
        by simp only [List.length_cons, List.length_nil, bound]; nlinarith⟩
  obtain ⟨⟨p, ⟨hp_ne, hp_head, hp_last⟩, hp_nodup, _⟩, _, hmin⟩ := exists_min_image
    (univ : Finset Bounded) (fun q : Bounded ↦ rp.modifiedPathCost q.1) ⟨hne, mem_univ hne⟩
  have hle : rp.modifiedPathCost p ≤ rp.modifiedCost x Ω := by
    rw [RegularPerturbation.modifiedCost_def]; refine le_iInf fun ⟨w, hw_ne, hw_head, hw_last⟩ ↦ ?_
    obtain ⟨q, hq_ne, hq_head, hq_last, hq_nodup, hq_cost⟩ := walk_class_loop_elimination rp
      (pathRecurrentClasses P w).length w hw_ne le_rfl hw_head hw_last
    obtain ⟨q', hq'_ne, hq'_head, hq'_last, hq'_nodup, hq'_len, hq'_cost⟩ :=
      walk_length_reduction rp q.length q hq_ne le_rfl hq_nodup hq_head hq_last
    exact (hmin ⟨q', ⟨hq'_ne, hq'_head, hq'_last⟩, hq'_nodup, hq'_len⟩ (mem_univ _)).trans
      (hq'_cost.trans hq_cost)
  exact ⟨p, hp_ne, hp_head, hp_last, hp_nodup,
    le_antisymm hle (rp.modifiedCost_le_of_walk hp_ne hp_head hp_last)⟩

private lemma classTree_surgery (rp : RegularPerturbation P) {Ω Ω' : RecurrentClass P}
    (hne : Ω' ≠ Ω) {L : List (RecurrentClass P)} (hL : L ≠ []) (hnodup : L.Nodup)
    (hhead : L.head hL = Ω') (hlast : L.getLast hL = Ω) :
    rp.stochasticPotential Ω + rp.radius Ω + rp.classListRadiusSum L ≤
      rp.stochasticPotential Ω' + rp.classListTransCost L := by
  classical
  obtain ⟨f, hf_arb, hf_min⟩ := rp.exists_classTree_eq_stochasticPotential Ω'
  have hL_pos : 0 < L.length := List.length_pos_of_ne_nil hL
  have hget_last : L[L.length - 1]'(by omega) = Ω := by rw [← List.getLast_eq_getElem hL, hlast]
  have hidx_lt : ∀ C ∈ L, C ≠ Ω → L.idxOf C + 1 < L.length := fun C hC hCne ↦ by
    have hlt := List.idxOf_lt_length_of_mem hC; by_contra hge
    exact hCne (by rw [← List.getElem_idxOf hlt, ← hget_last]; congr 1; omega)
  let g : RecurrentClass P → RecurrentClass P := fun C ↦
    if hCΩ : C = Ω then Ω else if hC : C ∈ L then L[L.idxOf C + 1]'(hidx_lt C hC hCΩ) else f C
  have hg_Ω : g Ω = Ω := by simp [g]
  have hg_mem_idx : ∀ k (hk : k + 1 < L.length), g L[k] = L[k + 1] := fun k hk ↦ by
    have hne_Ω : L[k] ≠ Ω := fun hEq ↦ by
      have hinj := (List.nodup_iff_injective_getElem.mp hnodup)
        (a₁ := ⟨k, by omega⟩) (a₂ := ⟨L.length - 1, by omega⟩) (hEq.trans hget_last.symm)
      have : k = L.length - 1 := congrArg Fin.val hinj; omega
    simp [g, hne_Ω, List.Nodup.idxOf_getElem hnodup k (by omega)]
  have hg_L_reach : ∀ d k (hk : k < L.length), L.length - 1 - k ≤ d → ∃ m, g^[m] L[k] = Ω := by
    intro d; induction d with
    | zero =>
      intro k _ _; obtain rfl : k = L.length - 1 := (by omega); exact ⟨0, by simp [hget_last]⟩
    | succ d ih =>
      intro k hk _; by_cases hk1 : k + 1 < L.length
      · obtain ⟨m, hm⟩ := ih (k + 1) hk1 (by omega)
        exact ⟨m + 1, by rw [Function.iterate_succ_apply, hg_mem_idx k hk1, hm]⟩
      · obtain rfl : k = L.length - 1 := (by omega); exact ⟨0, by simp [hget_last]⟩
  have hg_reach : ∀ C : RecurrentClass P, ∃ m : ℕ, g^[m] C = Ω := fun C ↦ by
    obtain ⟨k, hk⟩ := ((Matrix.isInArborescence_iff Ω' f).mp hf_arb).2 C
    induction k generalizing C with
    | zero =>
      obtain ⟨j, hj, hEq⟩ := List.getElem_of_mem ((show C = Ω' from hk) ▸ hhead ▸ List.head_mem hL)
      exact hEq ▸ hg_L_reach (L.length - 1 - j) j hj le_rfl
    | succ k ih =>
      by_cases hCL : C ∈ L
      · obtain ⟨j, hj, hEq⟩ := List.getElem_of_mem hCL
        exact hEq ▸ hg_L_reach (L.length - 1 - j) j hj le_rfl
      · have hCne : C ≠ Ω := fun hEq ↦ hCL (hEq ▸ hlast ▸ List.getLast_mem hL)
        obtain ⟨m, hm⟩ := ih (f C) (by simpa [Function.iterate_succ_apply] using hk)
        exact ⟨m + 1, by
          rw [Function.iterate_succ_apply, show g C = f C by simp [g, hCne, hCL], hm]⟩
  let S_L : Finset (RecurrentClass P) := L.toFinset
  have hΩ_mem : Ω ∈ S_L := List.mem_toFinset.mpr (hlast ▸ List.getLast_mem hL)
  have hΩ'_mem : Ω' ∈ S_L := List.mem_toFinset.mpr (hhead ▸ List.head_mem hL)
  let outS := (univ.erase Ω) \ (S_L.erase Ω)
  have hcompl_eq : outS = (univ.erase Ω') \ (S_L.erase Ω') := by
    ext C; simp only [outS, Finset.mem_sdiff, mem_erase, mem_univ, and_true]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨fun h ↦ h2 ⟨h1, h ▸ hΩ'_mem⟩, fun ⟨_, h⟩ ↦ h2 ⟨h1, h⟩⟩,
      fun ⟨h1, h2⟩ ↦ ⟨fun h ↦ h2 ⟨h1, h ▸ hΩ_mem⟩, fun ⟨_, h⟩ ↦ h2 ⟨h1, h⟩⟩⟩
  have hout_eq : ∑ C ∈ outS, transCost rp.cost (C.1 : Set S) ((g C).1 : Set S) =
      ∑ C ∈ outS, transCost rp.cost (C.1 : Set S) ((f C).1 : Set S) := sum_congr rfl fun C hC ↦ by
    obtain ⟨hCe, hnot⟩ := Finset.mem_sdiff.mp hC; have hCne := ne_of_mem_erase hCe
    have hCL : C ∉ L := fun h ↦ hnot (mem_erase.mpr ⟨hCne, List.mem_toFinset.mpr h⟩)
    simp [g, hCne, hCL]
  have hSL_g : ∑ C ∈ S_L.erase Ω, transCost rp.cost (C.1 : Set S) ((g C).1 : Set S) =
      rp.classListTransCost L := by
    have hdl_toFinset : L.dropLast.toFinset = S_L.erase Ω := by
      ext C; simp only [List.mem_toFinset, mem_erase, S_L]
      have hLsplit : L = L.dropLast ++ [Ω] := hlast ▸ (List.dropLast_append_getLast hL).symm
      exact ⟨fun hC ↦ ⟨fun hEq ↦ (List.nodup_append.mp (hLsplit ▸ hnodup)).2.2 C hC Ω
          List.mem_cons_self hEq, (List.dropLast_sublist L).mem hC⟩,
        fun ⟨hCne, hCL⟩ ↦ (by rw [hLsplit, List.mem_append, List.mem_singleton] at hCL; exact hCL
          : C ∈ L.dropLast ∨ C = Ω).resolve_right hCne⟩
    rw [← hdl_toFinset, List.sum_toFinset _ (hnodup.sublist (List.dropLast_sublist L))]
    have hmap_sum : ∀ M : List (RecurrentClass P), (∀ k (hk : k + 1 < M.length), g M[k] = M[k + 1])
        → (M.dropLast.map fun C ↦ transCost rp.cost (C.1 : Set S) ((g C).1 : Set S)).sum =
          rp.classListTransCost M := fun M ↦ by
      induction M with
      | nil => exact fun _ ↦ by simp [RegularPerturbation.classListTransCost]
      | cons A rest ihM =>
        intro hM_sub; cases rest with
        | nil => simp [RegularPerturbation.classListTransCost]
        | cons B bs =>
          rw [List.dropLast_cons_of_ne_nil (List.cons_ne_nil B bs), List.map_cons, List.sum_cons,
            (by simpa using hM_sub 0 (by simp) : g A = B),
            ihM (fun k hk ↦ hM_sub (k + 1) (by simp at hk ⊢; omega)),
            RegularPerturbation.classListTransCost]
    exact hmap_sum L hg_mem_idx
  have hSL_f : rp.radius Ω + rp.classListRadiusSum L ≤
      ∑ C ∈ S_L.erase Ω', transCost rp.cost (C.1 : Set S) ((f C).1 : Set S) := by
    obtain ⟨X, xs, hLeq⟩ := List.exists_cons_of_ne_nil hL
    rw [show X = Ω' by simpa [hLeq] using hhead] at hLeq
    have hxs_ne : xs ≠ [] := fun hn ↦ hne (by simpa [hLeq, hn] using hlast)
    have hxs_last : xs.getLast hxs_ne = Ω := by simpa [hLeq, List.getLast_cons hxs_ne] using hlast
    have htail_toFinset : xs.toFinset = S_L.erase Ω' := by
      ext C; have hXnot := (List.nodup_cons.mp (hLeq ▸ hnodup)).1
      simp only [List.mem_toFinset, mem_erase, S_L, hLeq, List.mem_cons]
      exact ⟨fun hC ↦ ⟨fun hEq ↦ hXnot (hEq ▸ hC), Or.inr hC⟩, fun ⟨hne', h⟩ ↦ h.resolve_left hne'⟩
    have hrad_eq : rp.radius Ω + rp.classListRadiusSum L = (xs.map rp.radius).sum := by
      have hsplit : xs = xs.dropLast ++ [Ω] :=
        hxs_last ▸ (List.dropLast_append_getLast hxs_ne).symm
      rw [RegularPerturbation.classListRadiusSum, hLeq, List.tail_cons]
      conv_rhs => rw [hsplit, List.map_append, List.sum_append,
        List.map_singleton, List.sum_singleton]
      exact add_comm _ _
    rw [hrad_eq, ← List.sum_toFinset _ (List.nodup_cons.mp (hLeq ▸ hnodup)).2, htail_toFinset]
    exact sum_le_sum fun C hC ↦
      rp.radius_le_transCost_of_ne (hf_arb.ne_self_of_ne (ne_of_mem_erase hC))
  calc rp.stochasticPotential Ω + rp.radius Ω + rp.classListRadiusSum L
      ≤ rp.classTreeCost Ω g + rp.radius Ω + rp.classListRadiusSum L := by
        gcongr
        exact rp.stochasticPotential_le ((Matrix.isInArborescence_iff Ω g).mpr ⟨hg_Ω, hg_reach⟩)
    _ = (∑ C ∈ outS, transCost rp.cost (C.1 : Set S) ((f C).1 : Set S) +
          rp.classListTransCost L) + (rp.radius Ω + rp.classListRadiusSum L) := by
        rw [rp.classTreeCost_eq_sum Ω g, ← sum_sdiff (erase_subset_erase Ω (subset_univ S_L)),
          hout_eq, hSL_g, add_assoc]
    _ ≤ (∑ C ∈ outS, transCost rp.cost (C.1 : Set S) ((f C).1 : Set S) +
          rp.classListTransCost L) + ∑ C ∈ S_L.erase Ω', transCost rp.cost (C.1 : Set S)
          ((f C).1 : Set S) := add_le_add le_rfl hSL_f
    _ = rp.stochasticPotential Ω' + rp.classListTransCost L := by
        rw [← hf_min, rp.classTreeCost_eq_sum Ω' f,
          ← sum_sdiff (erase_subset_erase Ω' (subset_univ S_L)), ← hcompl_eq]; ac_rfl

/-- **Ellison's tree-surgery inequality**: for distinct recurrent classes $\Omega' \ne \Omega$ and
every $x \in \Omega'$, $\gamma(\Omega) + R(\Omega) \le \gamma(\Omega') + c^*(x, \Omega)$. -/
theorem RegularPerturbation.stochasticPotential_add_radius_le (rp : RegularPerturbation P)
    {Ω Ω' : RecurrentClass P} (hne : Ω' ≠ Ω) {x : S} (hx : x ∈ Ω'.1) :
    rp.stochasticPotential Ω + rp.radius Ω ≤ rp.stochasticPotential Ω' + rp.modifiedCost x Ω := by
  obtain ⟨p, hp, hp_head, hp_last, hL_nodup, hp_min⟩ := rp.exists_walk_eq_modifiedCost x Ω
  rw [← hp_min]; set L := pathRecurrentClasses P p
  obtain ⟨hL_ne, hL_head⟩ := pathRecurrentClasses_head_of_head_mem hp (hp_head.symm ▸ hx)
  obtain ⟨_, hL_last⟩ := pathRecurrentClasses_getLast_of_getLast_mem hp hp_last
  have hpath_ge : rp.classListTransCost L ≤ rp.modifiedPathCost p + rp.classListRadiusSum L := by
    rw [show rp.classListRadiusSum L = rp.intermediateRadiusSum p from rfl,
      rp.modifiedPathCost_add_intermediateRadiusSum p]
    exact rp.classListTransCost_pathRecurrentClasses_le p
  refine (ENNReal.add_le_add_iff_right (classListRadiusSum_ne_top_of_exists_ne rp hne L)).mp ?_
  calc (rp.stochasticPotential Ω + rp.radius Ω) + rp.classListRadiusSum L
      = rp.stochasticPotential Ω + rp.radius Ω + rp.classListRadiusSum L := by ac_rfl
    _ ≤ rp.stochasticPotential Ω' + rp.classListTransCost L :=
        classTree_surgery rp hne hL_ne hL_nodup hL_head hL_last
    _ ≤ rp.stochasticPotential Ω' + (rp.modifiedPathCost p + rp.classListRadiusSum L) :=
        add_le_add le_rfl hpath_ge
    _ = _ := by ac_rfl

/-- **Ellison's modified-cost strict exclusion**: if $x \notin \Omega$ and
$c^*(x, \Omega) < R(\Omega)$, then $x$ has limiting stationary probability $0$. -/
theorem RegularPerturbation.limitDist_eq_zero_of_modifiedCost_lt_radius [Nonempty S]
    (rp : RegularPerturbation P) (Ω : RecurrentClass P) {x : S} (hx : x ∉ Ω.1)
    (hlt : rp.modifiedCost x Ω < rp.radius Ω) : rp.limitDist x = 0 := by
  by_cases hrec : IsRecurrentState P x
  · obtain ⟨Ω', hxΩ'⟩ := hrec.exists; have hne : Ω' ≠ Ω := fun hEq ↦ hx (hEq ▸ hxΩ')
    have hγ_lt : rp.stochasticPotential Ω < rp.stochasticPotential Ω' :=
      (ENNReal.add_lt_add_iff_right (rp.radius_ne_top_of_exists_ne hne)).mp
        (lt_of_le_of_lt (rp.stochasticPotential_add_radius_le hne hxΩ')
          (ENNReal.add_lt_add_left (rp.stochasticPotential_ne_top Ω') hlt))
    have hnot : ¬ rp.IsStochasticallyStable x := by
      rw [rp.isStochasticallyStable_of_mem_recurrentClass_iff_min_stochasticPotential Ω' hxΩ']
      push Not; exact ⟨Ω, hγ_lt⟩
    rw [rp.isStochasticallyStable_iff] at hnot
    exact le_antisymm (not_lt.mp hnot) (rp.isProbDist_limitDist.nonneg x)
  · exact rp.limitDist_eq_zero_of_not_isRecurrentState hrec

/-- **Ellison's modified-cost boundary criterion**: if $x \notin \Omega$,
$c^*(x, \Omega) = R(\Omega)$, and $x$ is stochastically stable, then $\Omega$ is a stochastically
stable set. -/
theorem RegularPerturbation.isStochasticallyStable_of_modifiedCost_eq_radius [Nonempty S]
    (rp : RegularPerturbation P) (Ω : RecurrentClass P) {x : S} (hx : x ∉ Ω.1)
    (heq : rp.modifiedCost x Ω = rp.radius Ω) (hstab : rp.IsStochasticallyStable x) :
    rp.IsStochasticallyStableSet (Ω.1 : Set S) := by
  obtain ⟨Ω', hxΩ'⟩ := (rp.isRecurrentState_of_isStochasticallyStable hstab).exists
  have hne : Ω' ≠ Ω := fun hEq ↦ hx (hEq ▸ hxΩ')
  have hle : rp.stochasticPotential Ω ≤ rp.stochasticPotential Ω' :=
    (ENNReal.add_le_add_iff_right (rp.radius_ne_top_of_exists_ne hne)).mp
      (heq ▸ rp.stochasticPotential_add_radius_le hne hxΩ')
  have hmin' :=
    (rp.isStochasticallyStable_of_mem_recurrentClass_iff_min_stochasticPotential Ω' hxΩ').mp hstab
  exact (rp.isStochasticallyStableSet_recurrentClass_iff_min_stochasticPotential Ω).mpr
    fun Ω'' ↦ hle.trans (hmin' Ω'')

/-- **Ellison's Radius--Coradius Criterion (2000, Theorem 3)**. -/
theorem RegularPerturbation.ellison_modified_cost [Nonempty S] (rp : RegularPerturbation P)
    (Ω : RecurrentClass P) {x : S} (hx : x ∉ Ω.1) :
    (rp.modifiedCost x Ω < rp.radius Ω → rp.limitDist x = 0) ∧
      (rp.modifiedCost x Ω = rp.radius Ω → rp.IsStochasticallyStable x →
        rp.IsStochasticallyStableSet (Ω.1 : Set S) ∧ 0 < ∑ y ∈ Ω.1, rp.limitDist y) := by
  refine ⟨rp.limitDist_eq_zero_of_modifiedCost_lt_radius Ω hx, fun heq hstab ↦ ?_⟩
  have hset := rp.isStochasticallyStable_of_modifiedCost_eq_radius Ω hx heq hstab
  exact ⟨hset, (rp.sum_limitDist_recurrentClass_pos_iff Ω).mpr
    ((rp.isStochasticallyStableSet_recurrentClass_iff_min_stochasticPotential Ω).mp hset)⟩

/-- **Direct-cost strict exclusion**: if $x \notin \Omega$ and $c(x, \Omega) < R(\Omega)$, then
$\mu^*(x) = 0$. -/
theorem RegularPerturbation.limitDist_eq_zero_of_transCost_lt_radius [Nonempty S]
    (rp : RegularPerturbation P) (Ω : RecurrentClass P) {x : S} (hx : x ∉ Ω.1)
    (hlt : transCost rp.cost {x} (Ω.1 : Set S) < rp.radius Ω) : rp.limitDist x = 0 :=
  rp.limitDist_eq_zero_of_modifiedCost_lt_radius Ω hx
    ((rp.modifiedCost_le_transCost x Ω).trans_lt hlt)

/-- **Direct-cost boundary criterion**: if $x \notin \Omega$, $c(x, \Omega) = R(\Omega)$, and $x$
is stochastically stable, then $\Omega$ is a stochastically stable set. -/
theorem RegularPerturbation.isStochasticallyStable_of_transCost_eq_radius [Nonempty S]
    (rp : RegularPerturbation P) (Ω : RecurrentClass P) {x : S} (hx : x ∉ Ω.1)
    (heq : transCost rp.cost {x} (Ω.1 : Set S) = rp.radius Ω)
    (hstab : rp.IsStochasticallyStable x) : rp.IsStochasticallyStableSet (Ω.1 : Set S) := by
  rcases (heq ▸ rp.modifiedCost_le_transCost x Ω).lt_or_eq with hlt | hmeq
  · have h0 := rp.limitDist_eq_zero_of_modifiedCost_lt_radius Ω hx hlt
    rw [rp.isStochasticallyStable_iff, h0] at hstab; exact (lt_irrefl 0 hstab).elim
  · exact rp.isStochasticallyStable_of_modifiedCost_eq_radius Ω hx hmeq hstab

/-- **Combined direct-cost criterion**: if $x \notin \Omega$, $c(x, \Omega) \le R(\Omega)$, and
$x$ is stochastically stable, then $\Omega$ is a stochastically stable set. -/
theorem RegularPerturbation.isStochasticallyStable_of_transCost_le_radius [Nonempty S]
    (rp : RegularPerturbation P) (Ω : RecurrentClass P) {x : S} (hx : x ∉ Ω.1)
    (hle : transCost rp.cost {x} (Ω.1 : Set S) ≤ rp.radius Ω)
    (hstab : rp.IsStochasticallyStable x) : rp.IsStochasticallyStableSet (Ω.1 : Set S) := by
  rcases hle.lt_or_eq with hlt | heq
  · have h0 := rp.limitDist_eq_zero_of_transCost_lt_radius Ω hx hlt
    rw [rp.isStochasticallyStable_iff, h0] at hstab; exact (lt_irrefl 0 hstab).elim
  · exact rp.isStochasticallyStable_of_transCost_eq_radius Ω hx heq hstab

/-- **Direct-cost Radius--Coradius Corollary**. -/
theorem RegularPerturbation.ellison_direct_cost [Nonempty S] (rp : RegularPerturbation P)
    (Ω : RecurrentClass P) {x : S} (hx : x ∉ Ω.1) :
    (transCost rp.cost {x} (Ω.1 : Set S) < rp.radius Ω → rp.limitDist x = 0) ∧
      (transCost rp.cost {x} (Ω.1 : Set S) = rp.radius Ω → rp.IsStochasticallyStable x →
        rp.IsStochasticallyStableSet (Ω.1 : Set S) ∧ 0 < ∑ y ∈ Ω.1, rp.limitDist y) := by
  refine ⟨rp.limitDist_eq_zero_of_transCost_lt_radius Ω hx, fun heq hstab ↦ ?_⟩
  have hset := rp.isStochasticallyStable_of_transCost_eq_radius Ω hx heq hstab
  exact ⟨hset, (rp.sum_limitDist_recurrentClass_pos_iff Ω).mpr
    ((rp.isStochasticallyStableSet_recurrentClass_iff_min_stochasticPotential Ω).mp hset)⟩

end EllisonCriterion

/-! ### 4. Concrete Ellison witness on `Fin 2` -/

section Witnesses

private lemma posReaches_one_iff_eq {i j : Fin 2} :
    PosReaches (1 : Matrix (Fin 2) (Fin 2) ℝ) i j ↔ i = j := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ PosReaches.refl _ _⟩
  rw [posReaches_def] at h; induction h with
  | refl => rfl
  | @tail _ _ _ hstep ih => subst ih; by_contra hne; simp [hne] at hstep

/-- In `finTwoRegularPerturbation`, the basin of attraction of `{0}` is `{0}`. -/
theorem finTwoRegularPerturbation_markovBasinOfAttraction_zero :
    markovBasinOfAttraction (1 : Matrix (Fin 2) (Fin 2) ℝ)
      finTwoRegularPerturbation.isStochasticMatrix_base {0} = {0} := by
  let Ω₀ : RecurrentClass (1 : Matrix (Fin 2) (Fin 2) ℝ) :=
    ⟨{0}, isRecurrentClass_one_singleton_fin_two 0⟩
  let Ω₁ : RecurrentClass (1 : Matrix (Fin 2) (Fin 2) ℝ) :=
    ⟨{1}, isRecurrentClass_one_singleton_fin_two 1⟩
  ext x; rw [mem_markovBasinOfAttraction_iff_unique_recurrentClass _ _ Ω₀ x, Set.mem_singleton_iff]
  fin_cases x
  · refine ⟨fun _ ↦ rfl, fun _ Ω' ⟨y, hyΩ', h0y⟩ ↦ ?_⟩
    have hy0 : (0 : Fin 2) = y := posReaches_one_iff_eq.mp h0y
    exact eq_of_mem_recurrentClass (hy0 ▸ hyΩ') (mem_singleton_self 0)
  · refine ⟨fun hall ↦ ?_, fun h ↦ absurd h (by decide)⟩
    have hset : ({1} : Finset (Fin 2)) = {0} :=
      congrArg Subtype.val (hall Ω₁ ⟨1, mem_singleton_self 1, PosReaches.refl _ 1⟩)
    simp at hset

private lemma finTwoCost_transCost_of_ne {i j : Fin 2} (hne : i ≠ j) :
    transCost finTwoRegularPerturbation.cost ({i} : Set (Fin 2)) ({j} : Set (Fin 2)) =
      finTwoRegularPerturbation.cost i j := by
  refine le_antisymm (transCost_le_cost_of_mem finTwoRegularPerturbation.cost rfl rfl) ?_
  rw [transCost_def]; refine le_iInf fun ⟨p, hp⟩ ↦ ?_
  rcases p with _ | ⟨a, _ | ⟨b, bs⟩⟩
  · exact absurd rfl hp.ne_nil
  · exact absurd (hp.head_mem ▸ hp.getLast_mem) hne
  · have ha : a = i := hp.head_mem
    have hb : b = j := by
      have : i ≠ b := fun hEq ↦ (List.nodup_cons.mp hp.nodup).1 (ha ▸ hEq ▸ List.mem_cons_self)
      fin_cases i <;> fin_cases j <;> fin_cases b <;> simp_all
    change finTwoRegularPerturbation.cost i j ≤
      pathCost finTwoRegularPerturbation.cost (a :: b :: bs)
    rw [ha, hb, pathCost_cons_cons]; exact le_self_add

/-- In `finTwoRegularPerturbation`, the radius of the recurrent class `{0}` is `2`. -/
theorem finTwoRegularPerturbation_radius_zero :
    finTwoRegularPerturbation.radius ⟨{0}, isRecurrentClass_one_singleton_fin_two 0⟩ = 2 := by
  rw [RegularPerturbation.radius_def, finTwoRegularPerturbation_markovBasinOfAttraction_zero]
  have hcompl : ({0} : Set (Fin 2))ᶜ = {1} := by ext x; fin_cases x <;> simp
  rw [hcompl, coe_singleton, finTwoCost_transCost_of_ne (by decide)]
  simp [finTwoCost_apply]

/-- Concrete witness of Ellison's direct-cost criterion on `Fin 2`. -/
private theorem finTwoRegularPerturbation_ellison_witness :
    let Ω₀ : RecurrentClass (1 : Matrix (Fin 2) (Fin 2) ℝ) :=
      ⟨{0}, isRecurrentClass_one_singleton_fin_two 0⟩
    transCost finTwoRegularPerturbation.cost {1} (Ω₀.1 : Set (Fin 2)) <
        finTwoRegularPerturbation.radius Ω₀ ∧ finTwoRegularPerturbation.limitDist 1 = 0 := by
  intro Ω₀
  have hlt : transCost finTwoRegularPerturbation.cost {1} (Ω₀.1 : Set (Fin 2)) <
      finTwoRegularPerturbation.radius Ω₀ := by
    rw [finTwoRegularPerturbation_radius_zero, show (Ω₀.1 : Set (Fin 2)) = {0} from
      coe_singleton 0, finTwoCost_transCost_of_ne (by decide)]
    simp [finTwoCost_apply]
  exact ⟨hlt, (finTwoRegularPerturbation.ellison_direct_cost Ω₀ (by decide)).1 hlt⟩

end Witnesses
end PaperLib.ProbabilityTheory
