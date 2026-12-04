module

public import PaperLib.Probability.Coupling.MonotoneCoupling
public import PaperLib.Probability.Coupling.StronglyRayleigh.Conditioning

import PaperLib.Analysis.Complex.HalfPlaneStability.JumpSystem

/-!
# Conditional Stochastic Dominance, Exchange Couplings, and the Stochastic Covering Property

For a $k$-homogeneous Strongly Rayleigh distribution $\mu$ on `Finset ι`, conditioning on the
inclusion of a coordinate $i \in S$ stochastically lowers the remaining coordinates relative to
conditioning on $i \notin S$ (and relative to the unconditional marginal on
$\iota \setminus \{i\}$). Combining conditional stochastic dominance (`IsStochasticallyDominated`)
with Strassen's monotone coupling theorem on finite preorders
(`exists_transportMatrix_monotone_iff_isStochasticallyDominated`) yields:

1. **Brändén's M-convex basis exchange**
   (`IsStronglyRayleigh.exists_exchange_of_isHomogeneousDist`): between any $S, T \in
   \mathrm{supp}(\mu)$ with $i \in S \setminus T$, some $j \in T \setminus S$ satisfies
   $(S \setminus \{i\}) \cup \{j\} \in \mathrm{supp}(\mu)$.
2. **Conditional stochastic dominance & monotone negative correlation**
   (`IsStronglyRayleigh.condIn_le_condOut_upperSet`,
   `IsStronglyRayleigh.isStochasticallyDominated_condIn_condOut`,
   `IsStronglyRayleigh.covariance_mem_monotone_nonpos`,
   `IsStronglyRayleigh.isStochasticallyDominated_condIn_restrictNe`,
   `IsStronglyRayleigh.isStochasticallyDominated_restrictNe_condOut`).
3. **Conditional-to-conditional basis-exchange coupling, single-bit exchange coupling, and the
   Stochastic Covering Property** (`IsStronglyRayleigh.exists_covering_coupling_condIn_condOut`,
   `IsStronglyRayleigh.exists_exchange_coupling`,
   `IsStronglyRayleigh.exists_stochasticCovering_coupling`,
   `IsStronglyRayleigh.exists_stochasticCovering_coupling_full`,
   `IsStronglyRayleigh.exists_covering_coupling_condSet_insert`).
4. **Non-vacuity and homogeneity-sharpness witnesses** (`exchange_coupling_witness_finTwo`,
   `bernoulliHalfFinOnePMF`, `not_exists_exchange_coupling_bernoulliHalfFinOnePMF`).

## Main declarations

* **M-convex basis exchange**:
  `PaperLib.ProbabilityTheory.IsStronglyRayleigh.exists_exchange_of_isHomogeneousDist`.
* **Conditional stochastic dominance**:
  `PaperLib.ProbabilityTheory.IsStronglyRayleigh.condIn_le_condOut_upperSet`,
  `PaperLib.ProbabilityTheory.IsStronglyRayleigh.isStochasticallyDominated_condIn_condOut`,
  `PaperLib.ProbabilityTheory.IsStronglyRayleigh.sum_condIn_le_sum_condOut_of_monotone`,
  `PaperLib.ProbabilityTheory.IsStronglyRayleigh.covariance_mem_monotone_nonpos`,
  `PaperLib.ProbabilityTheory.IsStronglyRayleigh.isStochasticallyDominated_condIn_restrictNe`,
  `PaperLib.ProbabilityTheory.IsStronglyRayleigh.isStochasticallyDominated_restrictNe_condOut`.
* **Stochastic covering & exchange couplings**:
  `PaperLib.ProbabilityTheory.IsStronglyRayleigh.exists_covering_coupling_condIn_condOut`,
  `PaperLib.ProbabilityTheory.IsStronglyRayleigh.exists_exchange_coupling`,
  `PaperLib.ProbabilityTheory.IsStronglyRayleigh.exists_stochasticCovering_coupling`,
  `PaperLib.ProbabilityTheory.IsStronglyRayleigh.exists_stochasticCovering_coupling_full`,
  `PaperLib.ProbabilityTheory.IsStronglyRayleigh.exists_covering_coupling_condSet_insert`.
* **Witnesses**: `PaperLib.ProbabilityTheory.exchange_coupling_witness_finTwo`,
  `PaperLib.ProbabilityTheory.bernoulliHalfFinOnePMF`,
  `PaperLib.ProbabilityTheory.isStronglyRayleigh_bernoulliHalfFinOnePMF`,
  `PaperLib.ProbabilityTheory.not_exists_exchange_coupling_bernoulliHalfFinOnePMF`.

## References

* J. Borcea, P. Brändén, and T. M. Liggett, *Negative dependence and the geometry of polynomials*,
  J. Amer. Math. Soc. **22** (2009), no. 2, 521–567.
  DOI: `10.1090/s0894-0347-08-00618-8`.
* P. Brändén, *Polynomials with the half-plane property and matroid theory*,
  Adv. Math. **216** (2007), no. 1, 302–320.
  DOI: `10.1016/j.aim.2007.05.011`.
* V. Strassen, *The existence of probability measures with given marginals*,
  Ann. Math. Statist. **36** (1965), no. 2, 423–439.
  DOI: `10.1214/aoms/1177700153`.
* R. Lyons and Y. Peres, *Probability on Trees and Networks*,
  Cambridge University Press, 2016.
  DOI: `10.1017/9781316672815`.
* M. Shaked and J. G. Shanthikumar, *Stochastic Orders*,
  Springer, New York, 2007.
  DOI: `10.1007/978-0-387-34675-5`.
-/

public section

open MeasureTheory ProbabilityTheory Set TauCeti MvPolynomial
open scoped BigOperators ENNReal

namespace PaperLib.ProbabilityTheory

/-! ### Brändén's M-Convex Basis Exchange for Homogeneous Strongly Rayleigh Laws -/

section BasisExchange

/-- **Brändén's M-convex basis exchange for $k$-homogeneous Strongly Rayleigh distributions.**
If $\mu$ is $k$-homogeneous and Strongly Rayleigh on `Finset ι`, $S, T \in \mathrm{supp}(\mu)$, and
$i \in S \setminus T$, then there exists $j \in T \setminus S$ such that
$\mu(\{j\} \cup (S \setminus \{i\})) \ne 0$. -/
theorem IsStronglyRayleigh.exists_exchange_of_isHomogeneousDist {ι : Type*} [Fintype ι]
    [DecidableEq ι] {μ : PMF (Finset ι)} {k : ℕ} (hμ : IsStronglyRayleigh μ)
    (hdeg : IsHomogeneousDist μ k) {S T : Finset ι} (hS : μ S ≠ 0) (hT : μ T ≠ 0)
    {i : ι} (hiS : i ∈ S) (hiT : i ∉ T) :
    ∃ j ∈ T, j ∉ S ∧ μ (insert j (S.erase i)) ≠ 0 := by
  let α : ι →₀ ℕ := Finsupp.indicator S (fun _ _ ↦ 1)
  let β : ι →₀ ℕ := Finsupp.indicator T (fun _ _ ↦ 1)
  have hα : α ∈ (generatingPoly μ).support := (indicator_mem_support_generatingPoly_iff μ S).mpr hS
  have hβ : β ∈ (generatingPoly μ).support := (indicator_mem_support_generatingPoly_iff μ T).mpr hT
  have hi : β i < α i := by
    simp [α, β, Finsupp.indicator_of_mem hiS, Finsupp.indicator_of_notMem hiT]
  obtain ⟨j, hj, hmem⟩ := hμ.isHalfPlaneStable.exchange_of_isHomogeneous
    (isHomogeneous_generatingPoly_of_isHomogeneousDist hdeg) hα hβ hi
  have hjT : j ∈ T := by
    by_contra hjnot
    simp [β, Finsupp.indicator_of_notMem hjnot] at hj
  have hjS : j ∉ S := by
    intro hjin
    simp [α, β, Finsupp.indicator_of_mem hjin, Finsupp.indicator_of_mem hjT] at hj
  have hji : j ≠ i := fun heq ↦ hjS (heq ▸ hiS)
  have hind : α - Finsupp.single i 1 + Finsupp.single j 1 =
      Finsupp.indicator (insert j (S.erase i)) (fun _ _ ↦ 1) := by
    ext x
    by_cases hxi : x = i
    · subst hxi
      have hnot : x ∉ insert j (S.erase x) := by simp [hji.symm]
      simp [α, Finsupp.indicator_of_mem hiS, Finsupp.indicator_of_notMem hnot, hji.symm]
    · by_cases hxj : x = j
      · subst hxj
        have hin : x ∈ insert x (S.erase i) := Finset.mem_insert_self x _
        simp [α, Finsupp.indicator_of_notMem hjS, Finsupp.indicator_of_mem hin, hxi]
      · by_cases hxS : x ∈ S
        · have hin : x ∈ insert j (S.erase i) :=
            Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hxi, hxS⟩)
          simp [α, Finsupp.indicator_of_mem hxS, Finsupp.indicator_of_mem hin, hxi, hxj]
        · have hnot : x ∉ insert j (S.erase i) := by simp [hxj, hxS]
          simp [α, Finsupp.indicator_of_notMem hxS, Finsupp.indicator_of_notMem hnot, hxi, hxj]
  rw [hind, indicator_mem_support_generatingPoly_iff] at hmem
  exact ⟨j, hjT, hjS, hmem⟩

end BasisExchange

/-! ### Conditional Stochastic Dominance via Law of Total Covariance and Homogeneity -/

section ConditionalDominance

private noncomputable def expectPMF {α : Type*} [Fintype α] (ν : PMF α) (f : α → ℝ) : ℝ :=
  ∑ x : α, (ν x).toReal * f x

private lemma toReal_toMeasure_eq_expectPMF_indicator {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (ν : PMF α) (A : Set α) :
    (ν.toMeasure A).toReal = expectPMF ν (A.indicator 1) := by
  rw [PMF.toMeasure_apply_fintype,
    ENNReal.toReal_sum fun x _ ↦ by
      by_cases hx : x ∈ A
      · simpa [hx] using ν.apply_ne_top x
      · simp [hx]]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  by_cases hx : x ∈ A <;> simp [hx]

private noncomputable def coordCov {ι : Type*} [Fintype ι] [DecidableEq ι] (μ : PMF (Finset ι))
    (r : ι) (f : Finset ι → ℝ) : ℝ :=
  (∑ S : Finset ι with r ∈ S, (μ S).toReal * f S) - coordMarginal μ r * expectPMF μ f

private lemma coordCov_const {ι : Type*} [Fintype ι] [DecidableEq ι] (μ : PMF (Finset ι))
    (r : ι) (c : ℝ) : coordCov μ r (fun _ ↦ c) = 0 := by
  simp only [coordCov, expectPMF, ← Finset.sum_mul, ← coordMarginal_def, μ.sum_toReal_eq_one,
    one_mul]
  ring

private lemma expectPMF_eq_condIn_add_condOut {ι : Type*} [Fintype ι] [DecidableEq ι]
    (μ : PMF (Finset ι)) {r : ι} (hr0 : 0 < coordMarginal μ r) (hr1 : coordMarginal μ r < 1)
    (f : Finset ι → ℝ) :
    expectPMF μ f =
      coordMarginal μ r * expectPMF (condIn μ r hr0) (fun T ↦ f (insert r (liftNeFinset r T))) +
        (1 - coordMarginal μ r) * expectPMF (condOut μ r hr1) (fun T ↦ f (liftNeFinset r T)) := by
  have h1 : 0 < 1 - coordMarginal μ r := sub_pos.mpr hr1
  simp only [expectPMF, Finset.mul_sum]
  rw [sum_finset_eq_add_liftNeFinset r]
  congr 1
  · refine Finset.sum_congr rfl fun T _ ↦ ?_
    rw [toReal_condIn_apply, ← mul_assoc, mul_div_cancel₀ _ hr0.ne']
  · refine Finset.sum_congr rfl fun T _ ↦ ?_
    rw [toReal_condOut_apply, ← mul_assoc, mul_div_cancel₀ _ h1.ne']

private lemma sum_mem_mul_eq_marginal_mul_condIn {ι : Type*} [Fintype ι] [DecidableEq ι]
    (μ : PMF (Finset ι)) {r : ι} (hr0 : 0 < coordMarginal μ r) (f : Finset ι → ℝ) :
    (∑ S : Finset ι with r ∈ S, (μ S).toReal * f S) =
      coordMarginal μ r * expectPMF (condIn μ r hr0) (fun T ↦ f (insert r (liftNeFinset r T))) := by
  rw [sum_filter_mem_eq_sum_insert_liftNeFinset, expectPMF, Finset.mul_sum]
  refine Finset.sum_congr rfl fun T _ ↦ ?_
  rw [toReal_condIn_apply, ← mul_assoc, mul_div_cancel₀ _ hr0.ne']

private lemma coordCov_eq_condIn_sub_condOut {ι : Type*} [Fintype ι] [DecidableEq ι]
    (μ : PMF (Finset ι)) {r : ι} (hr0 : 0 < coordMarginal μ r) (hr1 : coordMarginal μ r < 1)
    (f : Finset ι → ℝ) :
    coordCov μ r f =
      coordMarginal μ r * (1 - coordMarginal μ r) *
        (expectPMF (condIn μ r hr0) (fun T ↦ f (insert r (liftNeFinset r T))) -
          expectPMF (condOut μ r hr1) (fun T ↦ f (liftNeFinset r T))) := by
  rw [coordCov, sum_mem_mul_eq_marginal_mul_condIn μ hr0 f,
    expectPMF_eq_condIn_add_condOut μ hr0 hr1 f]
  ring

private lemma sum_coordCov_eq_zero_of_isHomogeneousDist {ι : Type*} [Fintype ι] [DecidableEq ι]
    {μ : PMF (Finset ι)} {k : ℕ} (hdeg : IsHomogeneousDist μ k) (f : Finset ι → ℝ) :
    ∑ r : ι, coordCov μ r f = 0 := by
  rw [isHomogeneousDist_iff] at hdeg
  simp only [coordCov, Finset.sum_sub_distrib, ← Finset.sum_mul,
    sum_marginal_eq_of_isHomogeneousDist (isHomogeneousDist_iff.mpr hdeg)]
  simp_rw [Finset.sum_filter]
  rw [Finset.sum_comm]
  have hterm : ∀ S : Finset ι,
      (∑ r : ι, if r ∈ S then (μ S).toReal * f S else 0) =
        (k : ℝ) * ((μ S).toReal * f S) := fun S ↦ by
    by_cases hS : μ S = 0
    · simp [hS]
    · rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_const,
        nsmul_eq_mul, hdeg S hS]
  simp_rw [hterm, ← Finset.mul_sum]
  exact sub_self _

private lemma law_of_total_coordCov {ι : Type*} [Fintype ι] [DecidableEq ι] (μ : PMF (Finset ι))
    {i r : ι} (hir : i ≠ r) (hr0 : 0 < coordMarginal μ r) (hr1 : coordMarginal μ r < 1)
    (f : Finset ι → ℝ) :
    let i' : {x : ι // x ≠ r} := ⟨i, hir⟩
    coordCov μ i f =
      coordMarginal μ r * coordCov (condIn μ r hr0) i' (fun T ↦ f (insert r (liftNeFinset r T))) +
        (1 - coordMarginal μ r) * coordCov (condOut μ r hr1) i' (fun T ↦ f (liftNeFinset r T)) +
        (coordMarginal (condIn μ r hr0) i' - coordMarginal (condOut μ r hr1) i') *
          coordCov μ r f := by
  intro i'
  set f₁ : Finset {x : ι // x ≠ r} → ℝ := fun T ↦ f (insert r (liftNeFinset r T))
  set f₀ : Finset {x : ι // x ≠ r} → ℝ := fun T ↦ f (liftNeFinset r T)
  have h1 : 0 < 1 - coordMarginal μ r := sub_pos.mpr hr1
  have hjoint : (∑ S : Finset ι with i ∈ S, (μ S).toReal * f S) =
      coordMarginal μ r * (∑ T with i' ∈ T, (condIn μ r hr0 T).toReal * f₁ T) +
        (1 - coordMarginal μ r) * (∑ T with i' ∈ T, (condOut μ r hr1 T).toReal * f₀ T) := by
    rw [Finset.sum_filter, sum_finset_eq_add_liftNeFinset r, Finset.mul_sum, Finset.mul_sum]
    congr 1
    · rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun T _ ↦ ?_
      have hmem : i ∈ insert r (liftNeFinset r T) ↔ i' ∈ T := by simp [i', hir]
      by_cases hiT : i' ∈ T
      · rw [ite_eq_left (hmem.mpr hiT), ite_eq_left hiT, toReal_condIn_apply, ← mul_assoc,
          mul_div_cancel₀ _ hr0.ne']
      · rw [ite_eq_right (mt hmem.mp hiT), ite_eq_right hiT]
    · rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun T _ ↦ ?_
      have hmem : i ∈ liftNeFinset r T ↔ i' ∈ T := by simp [i', hir]
      by_cases hiT : i' ∈ T
      · rw [ite_eq_left (hmem.mpr hiT), ite_eq_left hiT, toReal_condOut_apply, ← mul_assoc,
          mul_div_cancel₀ _ h1.ne']
      · rw [ite_eq_right (mt hmem.mp hiT), ite_eq_right hiT]
  have hmi := marginal_eq_condIn_add_condOut μ hr0 hr1 i'
  have hexp := expectPMF_eq_condIn_add_condOut μ hr0 hr1 f
  have hcov_r := coordCov_eq_condIn_sub_condOut μ hr0 hr1 f
  rw [hcov_r]
  dsimp only [coordCov]
  rw [hjoint, hmi, hexp]
  ring

private lemma coordCov_eq_condOut_of_marginal_eq_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (μ : PMF (Finset ι)) {i r : ι} (hir : i ≠ r) (hm0 : coordMarginal μ r = 0)
    (hr1 : coordMarginal μ r < 1) (f : Finset ι → ℝ) :
    coordCov μ i f =
      coordCov (condOut μ r hr1) ⟨i, hir⟩ (fun T ↦ f (liftNeFinset r T)) := by
  let i' : {x : ι // x ≠ r} := ⟨i, hir⟩
  have hzero : ∀ T : Finset {x : ι // x ≠ r}, (μ (insert r (liftNeFinset r T))).toReal = 0 :=
    fun T ↦ by rw [(marginal_eq_zero_iff μ r).mp hm0 _ (Finset.mem_insert_self r _)]; simp
  have hsum1 : (∑ S : Finset ι with i ∈ S, (μ S).toReal * f S) =
      ∑ T : Finset {x : ι // x ≠ r} with i' ∈ T,
        (condOut μ r hr1 T).toReal * f (liftNeFinset r T) := by
    have hv : (∑ T : Finset {x : ι // x ≠ r},
        if i ∈ insert r (liftNeFinset r T)
          then (μ (insert r (liftNeFinset r T))).toReal * f (insert r (liftNeFinset r T))
          else 0) = 0 := Finset.sum_eq_zero fun T _ ↦ by simp [hzero T]
    rw [Finset.sum_filter, sum_finset_eq_add_liftNeFinset r, hv, zero_add, Finset.sum_filter]
    refine Finset.sum_congr rfl fun T _ ↦ ?_
    have hmem : i ∈ liftNeFinset r T ↔ i' ∈ T := by simp [i', hir]
    by_cases hiT : i' ∈ T <;> simp [hmem, hiT, hm0]
  have hmarg : coordMarginal μ i = coordMarginal (condOut μ r hr1) i' := by
    have hv : (∑ T : Finset {x : ι // x ≠ r},
        if i ∈ insert r (liftNeFinset r T)
          then (μ (insert r (liftNeFinset r T))).toReal else 0) = 0 :=
      Finset.sum_eq_zero fun T _ ↦ by simp [hzero T]
    rw [coordMarginal_def, coordMarginal_def, Finset.sum_filter,
      sum_finset_eq_add_liftNeFinset r, hv, zero_add, Finset.sum_filter]
    refine Finset.sum_congr rfl fun T _ ↦ ?_
    have hmem : i ∈ liftNeFinset r T ↔ i' ∈ T := by simp [i', hir]
    by_cases hiT : i' ∈ T <;> simp [hmem, hiT, hm0]
  have hexp : expectPMF μ f = expectPMF (condOut μ r hr1) (fun T ↦ f (liftNeFinset r T)) := by
    have hv : (∑ T : Finset {x : ι // x ≠ r},
        (μ (insert r (liftNeFinset r T))).toReal * f (insert r (liftNeFinset r T))) = 0 :=
      Finset.sum_eq_zero fun T _ ↦ by simp [hzero T]
    rw [expectPMF, sum_finset_eq_add_liftNeFinset r, hv, zero_add, expectPMF]
    exact Finset.sum_congr rfl fun T _ ↦ by simp [hm0]
  rw [coordCov, coordCov, hsum1, hmarg, hexp]

private lemma coordCov_eq_condIn_of_marginal_eq_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    (μ : PMF (Finset ι)) {i r : ι} (hir : i ≠ r) (hm1 : coordMarginal μ r = 1)
    (hr0 : 0 < coordMarginal μ r) (f : Finset ι → ℝ) :
    coordCov μ i f =
      coordCov (condIn μ r hr0) ⟨i, hir⟩ (fun T ↦ f (insert r (liftNeFinset r T))) := by
  let i' : {x : ι // x ≠ r} := ⟨i, hir⟩
  have hzero : ∀ T : Finset {x : ι // x ≠ r}, (μ (liftNeFinset r T)).toReal = 0 :=
    fun T ↦ by rw [(marginal_eq_one_iff μ r).mp hm1 _ (notMem_liftNeFinset_self r T)]; simp
  have hsum1 : (∑ S : Finset ι with i ∈ S, (μ S).toReal * f S) =
      ∑ T : Finset {x : ι // x ≠ r} with i' ∈ T,
        (condIn μ r hr0 T).toReal * f (insert r (liftNeFinset r T)) := by
    have hv : (∑ T : Finset {x : ι // x ≠ r},
        if i ∈ liftNeFinset r T then (μ (liftNeFinset r T)).toReal * f (liftNeFinset r T)
        else 0) = 0 := Finset.sum_eq_zero fun T _ ↦ by simp [hzero T]
    rw [Finset.sum_filter, sum_finset_eq_add_liftNeFinset r, hv, add_zero, Finset.sum_filter]
    refine Finset.sum_congr rfl fun T _ ↦ ?_
    have hmem : i ∈ insert r (liftNeFinset r T) ↔ i' ∈ T := by simp [i', hir]
    by_cases hiT : i' ∈ T <;> simp [hmem, hiT, hm1]
  have hmarg : coordMarginal μ i = coordMarginal (condIn μ r hr0) i' := by
    have hv : (∑ T : Finset {x : ι // x ≠ r},
        if i ∈ liftNeFinset r T then (μ (liftNeFinset r T)).toReal else 0) = 0 :=
      Finset.sum_eq_zero fun T _ ↦ by simp [hzero T]
    rw [coordMarginal_def, coordMarginal_def, Finset.sum_filter,
      sum_finset_eq_add_liftNeFinset r, hv, add_zero, Finset.sum_filter]
    refine Finset.sum_congr rfl fun T _ ↦ ?_
    have hmem : i ∈ insert r (liftNeFinset r T) ↔ i' ∈ T := by simp [i', hir]
    by_cases hiT : i' ∈ T <;> simp [hmem, hiT, hm1]
  have hexp : expectPMF μ f =
      expectPMF (condIn μ r hr0) (fun T ↦ f (insert r (liftNeFinset r T))) := by
    have hv : (∑ T : Finset {x : ι // x ≠ r},
        (μ (liftNeFinset r T)).toReal * f (liftNeFinset r T)) = 0 :=
      Finset.sum_eq_zero fun T _ ↦ by simp [hzero T]
    rw [expectPMF, sum_finset_eq_add_liftNeFinset r, hv, add_zero, expectPMF]
    exact Finset.sum_congr rfl fun T _ ↦ by simp [hm1]
  rw [coordCov, coordCov, hsum1, hmarg, hexp]

private lemma sliceOut_eq_subtype {ι : Type*} [DecidableEq ι] {i r : ι} (hir : i ≠ r)
    (T : Finset {x : ι // x ≠ r}) :
    (liftNeFinset r (liftNeFinset ⟨i, hir⟩ (T.subtype fun y ↦ y ≠ ⟨i, hir⟩))).subtype
        (fun j ↦ j ≠ i) =
      (liftNeFinset r T).subtype (fun j ↦ j ≠ i) := by
  ext ⟨x, hxi⟩
  simp only [Finset.mem_subtype, mem_liftNeFinset]
  refine ⟨fun ⟨hxr, _, hxT⟩ ↦ ⟨hxr, hxT⟩, fun ⟨hxr, hxT⟩ ↦ ⟨hxr, ?_, hxT⟩⟩
  exact fun h ↦ hxi (congrArg Subtype.val h)

private lemma sliceIn_eq_subtype {ι : Type*} [DecidableEq ι] {i r : ι} (hir : i ≠ r)
    (T : Finset {x : ι // x ≠ r}) :
    (insert r (liftNeFinset r (liftNeFinset ⟨i, hir⟩ (T.subtype fun y ↦ y ≠ ⟨i, hir⟩)))).subtype
        (fun j ↦ j ≠ i) =
      (insert r (liftNeFinset r T)).subtype (fun j ↦ j ≠ i) := by
  ext ⟨x, hxi⟩
  simp only [Finset.mem_subtype, Finset.mem_insert, mem_liftNeFinset]
  constructor
  · rintro (rfl | ⟨hxr, _, hxT⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨hxr, hxT⟩
  · rintro (rfl | ⟨hxr, hxT⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨hxr, fun h ↦ hxi (congrArg Subtype.val h), hxT⟩

private lemma card_subtype_ne {α : Type*} [Fintype α] [DecidableEq α] (a : α) :
    Fintype.card {x : α // x ≠ a} = Fintype.card α - 1 := by
  have hc1 : Fintype.card {x : α // x = a} = 1 :=
    Fintype.card_eq_one_iff.mpr ⟨⟨a, rfl⟩, fun ⟨_, hx⟩ ↦ Subtype.ext hx⟩
  rw [Fintype.card_subtype_compl, hc1]

private theorem coordCov_upperSet_nonpos_aux :
    ∀ (n : ℕ) {ι : Type*} [Fintype ι] [DecidableEq ι] {μ : PMF (Finset ι)} {k : ℕ},
      Fintype.card ι = n → IsStronglyRayleigh μ → IsHomogeneousDist μ k →
      ∀ (i : ι) {A : Set (Finset {j : ι // j ≠ i})}, IsUpperSet A →
        coordCov μ i (fun S ↦ A.indicator 1 (S.subtype fun j ↦ j ≠ i)) ≤ 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro ι _ _ μ k hcard hμ hdeg i A hA
    set f : Finset ι → ℝ := fun S ↦ A.indicator 1 (S.subtype fun j ↦ j ≠ i) with hf_def
    by_contra hpos_cov
    push Not at hpos_cov
    have hn_lt : ¬ (n ≤ 1) := fun hle ↦ by
      have hempty : IsEmpty {j : ι // j ≠ i} := ⟨fun ⟨j, hji⟩ ↦ by
        have h2 : 2 ≤ Fintype.card ι := Fintype.one_lt_card_iff.mpr ⟨j, i, hji⟩
        omega⟩
      have hf_const : f = fun _ ↦ A.indicator 1 ∅ := by
        funext S; simp only [hf_def]
        exact congrArg (A.indicator 1) (Finset.eq_empty_of_isEmpty (S.subtype fun j ↦ j ≠ i))
      rw [hf_const, coordCov_const] at hpos_cov
      exact lt_irrefl 0 hpos_cov
    have hcard_compl : Fintype.card {j : ι // j ≠ i} = n - 1 := by
      rw [card_subtype_ne, hcard]
    by_cases hn2 : n = 2
    · have hcard1 : Fintype.card {j : ι // j ≠ i} = 1 := by omega
      obtain ⟨r₀, hr₀_uniq⟩ := Fintype.card_eq_one_iff.mp hcard1
      have hT_eq : ∀ T : Finset {j : ι // j ≠ i},
          r₀ ∈ T ∧ T = {r₀} ∨ r₀ ∉ T ∧ T = ∅ := fun T ↦ by
        by_cases hx : r₀ ∈ T
        · exact Or.inl ⟨hx, by ext y; rw [hr₀_uniq y]; simp [hx]⟩
        · exact Or.inr ⟨hx, by ext y; rw [hr₀_uniq y]; simp [hx]⟩
      by_cases h0A : (∅ : Finset {j : ι // j ≠ i}) ∈ A
      · have hall : ∀ T, T ∈ A := fun T ↦ hA (Finset.empty_subset T) h0A
        have hf1 : f = fun _ ↦ 1 := funext fun S ↦ by
          simp only [hf_def, Set.indicator_of_mem (hall _), Pi.one_apply]
        rw [hf1, coordCov_const] at hpos_cov
        exact lt_irrefl 0 hpos_cov
      · by_cases hrA : ({r₀} : Finset {j : ι // j ≠ i}) ∈ A
        · have hf_mem : ∀ S : Finset ι, f S = if r₀.1 ∈ S then 1 else 0 := fun S ↦ by
            simp only [hf_def]
            rcases hT_eq (S.subtype fun j ↦ j ≠ i) with ⟨hin, heq⟩ | ⟨hnot, heq⟩
            · have hrS : r₀.1 ∈ S := Finset.mem_subtype.mp hin
              rw [heq, ite_eq_left hrS, Set.indicator_of_mem hrA, Pi.one_apply]
            · have hrS : r₀.1 ∉ S := fun h ↦ hnot (Finset.mem_subtype.mpr h)
              rw [heq, ite_eq_right hrS, Set.indicator_of_notMem h0A]
          have hcov_pair : coordCov μ i f =
              eventProb μ {i, r₀.1} ∅ - coordMarginal μ i * coordMarginal μ r₀.1 := by
            simp only [coordCov, expectPMF, hf_mem]
            have h1 : (∑ S : Finset ι with i ∈ S,
                (μ S).toReal * (if r₀.1 ∈ S then (1 : ℝ) else 0)) = eventProb μ {i, r₀.1} ∅ := by
              rw [Finset.sum_filter, eventProb_def, Finset.sum_filter]
              refine Finset.sum_congr rfl fun S _ ↦ ?_
              by_cases hiS : i ∈ S <;> by_cases hrS : r₀.1 ∈ S <;>
                simp [hiS, hrS, Finset.insert_subset_iff]
            have h2 : (∑ S : Finset ι, (μ S).toReal * (if r₀.1 ∈ S then (1 : ℝ) else 0)) =
                coordMarginal μ r₀.1 := by
              rw [coordMarginal_def, Finset.sum_filter]
              exact Finset.sum_congr rfl fun S _ ↦ by by_cases hrS : r₀.1 ∈ S <;> simp [hrS]
            rw [h1, h2]
          linarith [hμ.eventProb_pair_le_mul_marginal r₀.2.symm]
        · have hnone : ∀ T, T ∉ A := fun T hTA ↦ by
            rcases hT_eq T with ⟨_, rfl⟩ | ⟨_, rfl⟩
            · exact hrA hTA
            · exact h0A hTA
          have hf0 : f = fun _ ↦ 0 := funext fun S ↦ by
            simp only [hf_def, Set.indicator_of_notMem (hnone _)]
          rw [hf0, coordCov_const] at hpos_cov
          exact lt_irrefl 0 hpos_cov
    · have hn3 : 3 ≤ n := by omega
      have hcard_sub : ∀ r : {j : ι // j ≠ i}, Fintype.card {x : ι // x ≠ r.1} < n := fun r ↦ by
        rw [card_subtype_ne, hcard]; omega
      have hbound : ∀ r : {j : ι // j ≠ i}, coordCov μ i f ≤ -coordCov μ r.1 f := fun r ↦ by
        let i' : {x : ι // x ≠ r.1} := ⟨i, r.2.symm⟩
        let A₀ : Set (Finset {y : {x : ι // x ≠ r.1} // y ≠ i'}) :=
          {U | (liftNeFinset r.1 (liftNeFinset i' U)).subtype (fun j ↦ j ≠ i) ∈ A}
        let A₁ : Set (Finset {y : {x : ι // x ≠ r.1} // y ≠ i'}) :=
          {U | (insert r.1 (liftNeFinset r.1 (liftNeFinset i' U))).subtype (fun j ↦ j ≠ i) ∈ A}
        have hA₀ : IsUpperSet A₀ := fun U₁ U₂ hU h1 ↦ hA (fun x hx ↦ by
          rw [Finset.mem_subtype] at hx ⊢
          exact liftNeFinset_subset_iff.mpr (liftNeFinset_subset_iff.mpr hU) hx) h1
        have hA₁ : IsUpperSet A₁ := fun U₁ U₂ hU h1 ↦ hA (fun x hx ↦ by
          rw [Finset.mem_subtype] at hx ⊢
          exact Finset.insert_subset_insert r.1
            (liftNeFinset_subset_iff.mpr (liftNeFinset_subset_iff.mpr hU)) hx) h1
        have hf₀_eq : (fun T : Finset {x : ι // x ≠ r.1} ↦ f (liftNeFinset r.1 T)) =
            fun T ↦ A₀.indicator 1 (T.subtype fun y ↦ y ≠ i') := by
          funext T; simp only [hf_def]
          by_cases hmem : ((liftNeFinset r.1 T).subtype fun j ↦ j ≠ i) ∈ A
          · have hmem' : T.subtype (fun y ↦ y ≠ i') ∈ A₀ := by
              change _ ∈ A; rwa [sliceOut_eq_subtype r.2.symm T]
            simp only [Set.indicator_of_mem hmem, Set.indicator_of_mem hmem', Pi.one_apply]
          · have hmem' : T.subtype (fun y ↦ y ≠ i') ∉ A₀ := by
              change _ ∉ A; rwa [sliceOut_eq_subtype r.2.symm T]
            rw [Set.indicator_of_notMem hmem, Set.indicator_of_notMem hmem']
        have hf₁_eq : (fun T : Finset {x : ι // x ≠ r.1} ↦ f (insert r.1 (liftNeFinset r.1 T))) =
            fun T ↦ A₁.indicator 1 (T.subtype fun y ↦ y ≠ i') := by
          funext T; simp only [hf_def]
          by_cases hmem : ((insert r.1 (liftNeFinset r.1 T)).subtype fun j ↦ j ≠ i) ∈ A
          · have hmem' : T.subtype (fun y ↦ y ≠ i') ∈ A₁ := by
              change _ ∈ A; rwa [sliceIn_eq_subtype r.2.symm T]
            simp only [Set.indicator_of_mem hmem, Set.indicator_of_mem hmem', Pi.one_apply]
          · have hmem' : T.subtype (fun y ↦ y ≠ i') ∉ A₁ := by
              change _ ∉ A; rwa [sliceIn_eq_subtype r.2.symm T]
            rw [Set.indicator_of_notMem hmem, Set.indicator_of_notMem hmem']
        rcases eq_or_lt_of_le (marginal_nonneg μ r.1) with hmr0 | hmr_pos
        · have hr_lt1 : coordMarginal μ r.1 < 1 := by linarith
          have hcov0 := coordCov_eq_condOut_of_marginal_eq_zero μ r.2.symm hmr0.symm hr_lt1 f
          rw [hf₀_eq] at hcov0
          have hih0 := ih _ (hcard_sub r) rfl (hμ.condOut r.1 hr_lt1) (hdeg.condOut r.1 hr_lt1)
            i' hA₀
          linarith
        · rcases eq_or_lt_of_le (marginal_le_one μ r.1) with hmr1 | hmr_lt1
          · have hcov1 := coordCov_eq_condIn_of_marginal_eq_one μ r.2.symm hmr1 hmr_pos f
            rw [hf₁_eq] at hcov1
            have hih1 := ih _ (hcard_sub r) rfl (hμ.condIn r.1 hmr_pos) (hdeg.condIn r.1 hmr_pos)
              i' hA₁
            linarith
          · have htot := law_of_total_coordCov μ r.2.symm hmr_pos hmr_lt1 f
            dsimp only at htot
            rw [hf₁_eq, hf₀_eq] at htot
            have hih1 := ih _ (hcard_sub r) rfl (hμ.condIn r.1 hmr_pos) (hdeg.condIn r.1 hmr_pos)
              i' hA₁
            have hih0 := ih _ (hcard_sub r) rfl (hμ.condOut r.1 hmr_lt1) (hdeg.condOut r.1 hmr_lt1)
              i' hA₀
            have h1mr : 0 < 1 - coordMarginal μ r.1 := sub_pos.mpr hmr_lt1
            have hp_le := hμ.marginal_condIn_le_marginal_condOut r.1 hmr_pos hmr_lt1 i'
            have hp_ge0 := marginal_nonneg (condIn μ r.1 hmr_pos) i'
            have hp_le1 := marginal_le_one (condOut μ r.1 hmr_lt1) i'
            have hstep1 : coordCov μ i f ≤
                (coordMarginal (condOut μ r.1 hmr_lt1) i' -
                  coordMarginal (condIn μ r.1 hmr_pos) i') *
                  (-coordCov μ r.1 f) := by nlinarith
            have hneg_pos : 0 ≤ -coordCov μ r.1 f := by
              by_contra hneg; push Not at hneg
              have : (coordMarginal (condOut μ r.1 hmr_lt1) i' -
                  coordMarginal (condIn μ r.1 hmr_pos) i') *
                  (-coordCov μ r.1 f) ≤ 0 :=
                mul_nonpos_of_nonneg_of_nonpos (by linarith) hneg.le
              linarith
            nlinarith [h1mr]
      have hsum_le : (Fintype.card {j : ι // j ≠ i} : ℝ) * coordCov μ i f ≤
          -(∑ r : {j : ι // j ≠ i}, coordCov μ r.1 f) := by
        have hle := Finset.sum_le_sum (s := Finset.univ) fun (r : {j : ι // j ≠ i}) _ ↦ hbound r
        rwa [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Finset.sum_neg_distrib] at hle
      have hsum_hom := sum_coordCov_eq_zero_of_isHomogeneousDist hdeg f
      rw [← Finset.add_sum_erase Finset.univ (fun s ↦ coordCov μ s f) (Finset.mem_univ i)]
        at hsum_hom
      have hsub_sum : (∑ r : {j : ι // j ≠ i}, coordCov μ r.1 f) =
          ∑ s ∈ Finset.univ.erase i, coordCov μ s f :=
        (Finset.sum_subtype (Finset.univ.erase i) (by simp) (fun s ↦ coordCov μ s f)).symm
      rw [← hsub_sum] at hsum_hom
      have hcard2 : (2 : ℝ) ≤ (Fintype.card {j : ι // j ≠ i} : ℝ) := by
        rw [hcard_compl]; exact_mod_cast (by omega : 2 ≤ n - 1)
      nlinarith

/-- **Conditional upper-set dominance for $k$-homogeneous Strongly Rayleigh distributions.**
For any $k$-homogeneous Strongly Rayleigh distribution $\mu$ on `Finset ι`, any coordinate `i` with
`0 < coordMarginal μ i < 1`, and any upper set `A : Set (Finset {j : ι // j ≠ i})`, conditioning on
`i ∈ S` assigns no greater probability to `A` than conditioning on `i ∉ S`. -/
theorem IsStronglyRayleigh.condIn_le_condOut_upperSet {ι : Type*} [Fintype ι] [DecidableEq ι]
    {μ : PMF (Finset ι)} {k : ℕ} (hμ : IsStronglyRayleigh μ) (hdeg : IsHomogeneousDist μ k)
    (i : ι) (hpos : 0 < coordMarginal μ i) (hlt : coordMarginal μ i < 1)
    {A : Set (Finset {j : ι // j ≠ i})} (hA : IsUpperSet A) :
    (PaperLib.ProbabilityTheory.condIn μ i hpos).toMeasure A ≤
      (PaperLib.ProbabilityTheory.condOut μ i hlt).toMeasure A := by
  have hcov := coordCov_upperSet_nonpos_aux (Fintype.card ι) rfl hμ hdeg i hA
  rw [coordCov_eq_condIn_sub_condOut μ hpos hlt] at hcov
  have hprod_pos : 0 < coordMarginal μ i * (1 - coordMarginal μ i) := mul_pos hpos (sub_pos.mpr hlt)
  have hsub_nonpos :
      expectPMF (PaperLib.ProbabilityTheory.condIn μ i hpos)
          (fun T ↦ A.indicator 1 ((insert i (liftNeFinset i T)).subtype fun j ↦ j ≠ i)) -
        expectPMF (PaperLib.ProbabilityTheory.condOut μ i hlt)
          (fun T ↦ A.indicator 1 ((liftNeFinset i T).subtype fun j ↦ j ≠ i)) ≤ 0 :=
    nonpos_of_mul_nonpos_right hcov hprod_pos
  simp only [subtype_insert_liftNeFinset, subtype_liftNeFinset] at hsub_nonpos
  have hreal : ((PaperLib.ProbabilityTheory.condIn μ i hpos).toMeasure A).toReal ≤
      ((PaperLib.ProbabilityTheory.condOut μ i hlt).toMeasure A).toReal := by
    rw [toReal_toMeasure_eq_expectPMF_indicator, toReal_toMeasure_eq_expectPMF_indicator]
    linarith
  exact (ENNReal.toReal_le_toReal (measure_ne_top _ A) (measure_ne_top _ A)).mp hreal

/-- **Conditional stochastic dominance (`condIn ≤_st condOut`).** For any $k$-homogeneous Strongly
Rayleigh distribution $\mu$ on `Finset ι` and coordinate `i` with `0 < coordMarginal μ i < 1`,
`(condIn μ i hpos).toMeasure` is stochastically dominated by `(condOut μ i hlt).toMeasure`. -/
theorem IsStronglyRayleigh.isStochasticallyDominated_condIn_condOut {ι : Type*} [Fintype ι]
    [DecidableEq ι] {μ : PMF (Finset ι)} {k : ℕ} (hμ : IsStronglyRayleigh μ)
    (hdeg : IsHomogeneousDist μ k) (i : ι) (hpos : 0 < coordMarginal μ i)
    (hlt : coordMarginal μ i < 1) :
    IsStochasticallyDominated
      (PaperLib.ProbabilityTheory.condIn μ i hpos).toMeasure
      (PaperLib.ProbabilityTheory.condOut μ i hlt).toMeasure :=
  isStochasticallyDominated_iff.mpr
    ⟨by simp, fun _ _ hUp ↦ hμ.condIn_le_condOut_upperSet hdeg i hpos hlt hUp⟩

/-- Expectation monotonicity between `condIn` and `condOut` for any monotone observable
`F : Finset {j : ι // j ≠ i} → ℝ`. -/
theorem IsStronglyRayleigh.sum_condIn_le_sum_condOut_of_monotone {ι : Type*} [Fintype ι]
    [DecidableEq ι] {μ : PMF (Finset ι)} {k : ℕ} (hμ : IsStronglyRayleigh μ)
    (hdeg : IsHomogeneousDist μ k) (i : ι) (hpos : 0 < coordMarginal μ i)
    (hlt : coordMarginal μ i < 1) {F : Finset {j : ι // j ≠ i} → ℝ} (hF : Monotone F) :
    (∑ T, (PaperLib.ProbabilityTheory.condIn μ i hpos T).toReal * F T) ≤
      ∑ T, (PaperLib.ProbabilityTheory.condOut μ i hlt T).toReal * F T := by
  have hint := (hμ.isStochasticallyDominated_condIn_condOut hdeg i hpos
    hlt).sum_measureReal_singleton_mul_le_of_monotone hF
  have hreal : ∀ (ν : PMF (Finset {j : ι // j ≠ i})) (T : Finset {j : ι // j ≠ i}),
      ν.toMeasure.real {T} = (ν T).toReal := fun ν T ↦ by
    rw [measureReal_def, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton T)]
  simpa only [hreal] using hint

/-- **Single-bit negative correlation with monotone observables.** For any $k$-homogeneous Strongly
Rayleigh distribution $\mu$ on `Finset ι`, any coordinate `i : ι`, and any monotone function
`F : Finset {j : ι // j ≠ i} → ℝ`, $\mathrm{Cov}_\mu(\mathbf{1}_{i \in S}, F(S \setminus \{i\}))
\le 0$. -/
theorem IsStronglyRayleigh.covariance_mem_monotone_nonpos {ι : Type*} [Fintype ι] [DecidableEq ι]
    {μ : PMF (Finset ι)} {k : ℕ} (hμ : IsStronglyRayleigh μ) (hdeg : IsHomogeneousDist μ k)
    (i : ι) {F : Finset {j : ι // j ≠ i} → ℝ} (hF : Monotone F) :
    (∑ S : Finset ι, (μ S).toReal *
      ((if i ∈ S then (1 : ℝ) else 0) - coordMarginal μ i) *
      (F (S.subtype fun j ↦ j ≠ i) -
        ∑ T : Finset ι, (μ T).toReal * F (T.subtype fun j ↦ j ≠ i))) ≤ 0 := by
  let g : Finset ι → ℝ := fun S ↦ F (S.subtype fun j ↦ j ≠ i)
  have hid : (∑ S : Finset ι, (μ S).toReal *
      ((if i ∈ S then (1 : ℝ) else 0) - coordMarginal μ i) * (g S - expectPMF μ g)) =
      coordCov μ i g := by
    have h1 : (∑ S : Finset ι, (μ S).toReal * (if i ∈ S then (1 : ℝ) else 0) * g S) =
        ∑ S : Finset ι with i ∈ S, (μ S).toReal * g S := by
      rw [Finset.sum_filter]
      exact Finset.sum_congr rfl fun S _ ↦ by by_cases hiS : i ∈ S <;> simp [hiS]
    have h2 : (∑ S : Finset ι, (μ S).toReal * (if i ∈ S then (1 : ℝ) else 0)) =
        coordMarginal μ i := by
      rw [coordMarginal_def, Finset.sum_filter]
      exact Finset.sum_congr rfl fun S _ ↦ by by_cases hiS : i ∈ S <;> simp [hiS]
    have hexp : ∀ S : Finset ι,
        (μ S).toReal * ((if i ∈ S then (1 : ℝ) else 0) - coordMarginal μ i) *
            (g S - expectPMF μ g) =
          (μ S).toReal * (if i ∈ S then (1 : ℝ) else 0) * g S -
            (μ S).toReal * (if i ∈ S then (1 : ℝ) else 0) * expectPMF μ g -
            coordMarginal μ i * ((μ S).toReal * g S) +
            (μ S).toReal * (coordMarginal μ i * expectPMF μ g) := fun _ ↦ by ring
    simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
      ← Finset.mul_sum, h1, h2, μ.sum_toReal_eq_one]
    dsimp only [coordCov, expectPMF]
    ring
  change (∑ S : Finset ι, (μ S).toReal *
    ((if i ∈ S then (1 : ℝ) else 0) - coordMarginal μ i) * (g S - expectPMF μ g)) ≤ 0
  rw [hid]
  rcases eq_or_lt_of_le (marginal_nonneg μ i) with hm0 | hpos
  · rw [coordCov, ← hm0, zero_mul, sub_zero]
    exact le_of_eq (Finset.sum_eq_zero fun S hS ↦ by
      rw [(marginal_eq_zero_iff μ i).mp hm0.symm S (Finset.mem_filter.mp hS).2]; simp)
  · rcases eq_or_lt_of_le (marginal_le_one μ i) with hm1 | hlt
    · rw [coordCov, hm1, one_mul, sub_le_iff_le_add, zero_add]
      rw [expectPMF, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun S : Finset ι ↦ i ∈ S)]
      have h0 : (∑ S : Finset ι with i ∉ S, (μ S).toReal * g S) = 0 :=
        Finset.sum_eq_zero fun S hS ↦ by
          rw [(marginal_eq_one_iff μ i).mp hm1 S (Finset.mem_filter.mp hS).2]; simp
      rw [h0, add_zero]
    · rw [coordCov_eq_condIn_sub_condOut μ hpos hlt]
      simp only [g, expectPMF, subtype_insert_liftNeFinset, subtype_liftNeFinset]
      exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hpos.le (sub_pos.mpr hlt).le)
        (sub_nonpos.mpr (hμ.sum_condIn_le_sum_condOut_of_monotone hdeg i hpos hlt hF))

/-- **Conditional-versus-unconditional stochastic dominance (`condIn ≤_st restrictNePMF`).**
For any $k$-homogeneous Strongly Rayleigh distribution $\mu$ and `0 < coordMarginal μ i`,
`(condIn μ i hi).toMeasure` is stochastically dominated by `(restrictNePMF μ i).toMeasure`. -/
theorem IsStronglyRayleigh.isStochasticallyDominated_condIn_restrictNe {ι : Type*} [Fintype ι]
    [DecidableEq ι] {μ : PMF (Finset ι)} {k : ℕ} (hμ : IsStronglyRayleigh μ)
    (hdeg : IsHomogeneousDist μ k) (i : ι) (hi : 0 < coordMarginal μ i) :
    IsStochasticallyDominated
      (PaperLib.ProbabilityTheory.condIn μ i hi).toMeasure
      (restrictNePMF μ i).toMeasure := by
  rcases eq_or_lt_of_le (marginal_le_one μ i) with hm1 | hlt
  · rw [restrictNePMF_eq_condIn_of_marginal_eq_one hi hm1]
    exact IsStochasticallyDominated.refl _
  · refine isStochasticallyDominated_iff.mpr ⟨by simp, fun U _ hUp ↦ ?_⟩
    have hle := hμ.condIn_le_condOut_upperSet hdeg i hi hlt hUp
    have hle_real : ((PaperLib.ProbabilityTheory.condIn μ i hi).toMeasure U).toReal ≤
        ((PaperLib.ProbabilityTheory.condOut μ i hlt).toMeasure U).toReal :=
      (ENNReal.toReal_le_toReal (measure_ne_top _ U) (measure_ne_top _ U)).mpr hle
    have hconv : ((restrictNePMF μ i).toMeasure U).toReal =
        coordMarginal μ i * ((PaperLib.ProbabilityTheory.condIn μ i hi).toMeasure U).toReal +
          (1 - coordMarginal μ i) *
            ((PaperLib.ProbabilityTheory.condOut μ i hlt).toMeasure U).toReal := by
      simp only [toReal_toMeasure_eq_expectPMF_indicator, expectPMF,
        toReal_restrictNePMF_eq_condIn_add_condOut μ hi hlt, add_mul, Finset.sum_add_distrib,
        Finset.mul_sum, mul_assoc]
    have h1 : 0 ≤ 1 - coordMarginal μ i := (sub_pos.mpr hlt).le
    exact (ENNReal.toReal_le_toReal (measure_ne_top _ U) (measure_ne_top _ U)).mp
      (by nlinarith [h1])

/-- **Unconditional-versus-conditional stochastic dominance (`restrictNePMF ≤_st condOut`).**
For any $k$-homogeneous Strongly Rayleigh distribution $\mu$ and `coordMarginal μ i < 1`,
`(restrictNePMF μ i).toMeasure` is stochastically dominated by `(condOut μ i hi).toMeasure`. -/
theorem IsStronglyRayleigh.isStochasticallyDominated_restrictNe_condOut {ι : Type*} [Fintype ι]
    [DecidableEq ι] {μ : PMF (Finset ι)} {k : ℕ} (hμ : IsStronglyRayleigh μ)
    (hdeg : IsHomogeneousDist μ k) (i : ι) (hi : coordMarginal μ i < 1) :
    IsStochasticallyDominated
      (restrictNePMF μ i).toMeasure
      (PaperLib.ProbabilityTheory.condOut μ i hi).toMeasure := by
  rcases eq_or_lt_of_le (marginal_nonneg μ i) with hm0 | hpos
  · rw [restrictNePMF_eq_condOut_of_marginal_eq_zero hi hm0.symm]
    exact IsStochasticallyDominated.refl _
  · refine isStochasticallyDominated_iff.mpr ⟨by simp, fun U _ hUp ↦ ?_⟩
    have hle := hμ.condIn_le_condOut_upperSet hdeg i hpos hi hUp
    have hle_real : ((PaperLib.ProbabilityTheory.condIn μ i hpos).toMeasure U).toReal ≤
        ((PaperLib.ProbabilityTheory.condOut μ i hi).toMeasure U).toReal :=
      (ENNReal.toReal_le_toReal (measure_ne_top _ U) (measure_ne_top _ U)).mpr hle
    have hconv : ((restrictNePMF μ i).toMeasure U).toReal =
        coordMarginal μ i * ((PaperLib.ProbabilityTheory.condIn μ i hpos).toMeasure U).toReal +
          (1 - coordMarginal μ i) *
            ((PaperLib.ProbabilityTheory.condOut μ i hi).toMeasure U).toReal := by
      simp only [toReal_toMeasure_eq_expectPMF_indicator, expectPMF,
        toReal_restrictNePMF_eq_condIn_add_condOut μ hpos hi, add_mul, Finset.sum_add_distrib,
        Finset.mul_sum, mul_assoc]
    exact (ENNReal.toReal_le_toReal (measure_ne_top _ U) (measure_ne_top _ U)).mp (by nlinarith)

end ConditionalDominance

/-! ### Stochastic Covering Couplings and Single-Bit Exchange Coupling -/

section Couplings

private lemma pos_of_isHomogeneousDist_of_marginal_pos {ι : Type*} [Fintype ι] [DecidableEq ι]
    {μ : PMF (Finset ι)} {k : ℕ} (hdeg : IsHomogeneousDist μ k) {i : ι}
    (hi : 0 < coordMarginal μ i) : 1 ≤ k := by
  have hpos : 0 < eventProb μ {i} ∅ := by rwa [eventProb_singleton_empty]
  simpa using card_le_of_isHomogeneousDist_of_eventProb_pos hdeg hpos

private lemma pmf_eq_of_toReal_eq {α : Type*} {ν₁ ν₂ : PMF α}
    (h : ∀ y : α, (ν₁ y).toReal = (ν₂ y).toReal) : ν₁ = ν₂ := by
  ext y
  rw [← ENNReal.ofReal_toReal (ν₁.apply_ne_top y), ← ENNReal.ofReal_toReal (ν₂.apply_ne_top y), h y]

private lemma convex_pmf_sum_eq_one {α : Type*} [Fintype α] (ν₁ ν₂ : PMF α) {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (∑ x : α, ENNReal.ofReal (p * (ν₁ x).toReal + (1 - p) * (ν₂ x).toReal)) = 1 := by
  have hnn : ∀ x : α, 0 ≤ p * (ν₁ x).toReal + (1 - p) * (ν₂ x).toReal := fun x ↦
    add_nonneg (mul_nonneg hp0 ENNReal.toReal_nonneg)
      (mul_nonneg (sub_nonneg.mpr hp1) ENNReal.toReal_nonneg)
  rw [← ENNReal.ofReal_sum_of_nonneg fun x _ ↦ hnn x]
  simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, ν₁.sum_toReal_eq_one, ν₂.sum_toReal_eq_one,
    mul_one, add_sub_cancel, ENNReal.ofReal_one]

private lemma toReal_map_convex_pmf {α β : Type*} [Fintype α] (ν₁ ν₂ : PMF α) {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (g : α → β) (y : β) :
    (((PMF.ofFintype (fun x ↦ ENNReal.ofReal (p * (ν₁ x).toReal + (1 - p) * (ν₂ x).toReal))
      (convex_pmf_sum_eq_one ν₁ ν₂ hp0 hp1)).map g) y).toReal =
      p * ((ν₁.map g) y).toReal + (1 - p) * ((ν₂.map g) y).toReal := by
  classical
  have hconv : ∀ ν : PMF α,
      ((ν.map g) y).toReal = ∑ x : α, if y = g x then (ν x).toReal else 0 := fun ν ↦ by
    rw [PMF.map_apply, tsum_fintype,
      ENNReal.toReal_sum fun x _ ↦ by split_ifs; exacts [ν.apply_ne_top x, ENNReal.zero_ne_top]]
    exact Finset.sum_congr rfl fun x _ ↦ by by_cases hy : y = g x <;> simp [hy]
  rw [hconv, hconv ν₁, hconv ν₂, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  by_cases hy : y = g x
  · rw [ite_eq_left hy, ite_eq_left hy, ite_eq_left hy, PMF.ofFintype_apply,
      ENNReal.toReal_ofReal (add_nonneg (mul_nonneg hp0 ENNReal.toReal_nonneg)
        (mul_nonneg (sub_nonneg.mpr hp1) ENNReal.toReal_nonneg))]
  · rw [ite_eq_right hy, ite_eq_right hy, ite_eq_right hy]; ring

/-- **Conditional-to-conditional single-element covering coupling.** For any $k$-homogeneous
Strongly Rayleigh distribution $\mu$ on `Finset ι` and coordinate `i` with
`0 < coordMarginal μ i < 1`, there exists a coupling `π` of `condIn μ i hpos` and `condOut μ i hlt`
such that every `(S, T)` in the support of `π` satisfies `T = insert j S` for some `j ∉ S`. -/
theorem IsStronglyRayleigh.exists_covering_coupling_condIn_condOut {ι : Type*} [Fintype ι]
    [DecidableEq ι] {μ : PMF (Finset ι)} {k : ℕ} (hμ : IsStronglyRayleigh μ)
    (hdeg : IsHomogeneousDist μ k) (i : ι) (hpos : 0 < coordMarginal μ i)
    (hlt : coordMarginal μ i < 1) :
    ∃ π : PMF (Finset {j : ι // j ≠ i} × Finset {j : ι // j ≠ i}),
      π.map Prod.fst = PaperLib.ProbabilityTheory.condIn μ i hpos ∧
      π.map Prod.snd = PaperLib.ProbabilityTheory.condOut μ i hlt ∧
      ∀ q, π q ≠ 0 → ∃ j ∉ q.1, q.2 = insert j q.1 := by
  obtain ⟨A, hA⟩ := (exists_transportMatrix_monotone_iff_isStochasticallyDominated
    (PaperLib.ProbabilityTheory.condIn μ i hpos) (PaperLib.ProbabilityTheory.condOut μ i hlt)).mpr
      (hμ.isStochasticallyDominated_condIn_condOut hdeg i hpos hlt)
  have hk1 : 1 ≤ k := pos_of_isHomogeneousDist_of_marginal_pos hdeg hpos
  refine ⟨A.toPMF, A.map_fst_toPMF, A.map_snd_toPMF, ?_⟩
  rintro ⟨S, T⟩ hne
  rw [A.toPMF_apply] at hne
  have hsub : S ⊆ T := hA S T hne
  have hS_ne : PaperLib.ProbabilityTheory.condIn μ i hpos S ≠ 0 := fun h0 ↦
    hne (le_antisymm (h0 ▸ A.apply_le_row S T) zero_le)
  have hT_ne : PaperLib.ProbabilityTheory.condOut μ i hlt T ≠ 0 := fun h0 ↦
    hne (le_antisymm (h0 ▸ A.apply_le_col S T) zero_le)
  have hScard : S.card = k - 1 := (isHomogeneousDist_iff.mp (hdeg.condIn i hpos)) S hS_ne
  have hTcard : T.card = k := (isHomogeneousDist_iff.mp (hdeg.condOut i hlt)) T hT_ne
  have hsdiff_card : (T \ S).card = 1 := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, hTcard, hScard]; omega
  obtain ⟨j, hj_eq⟩ := Finset.card_eq_one.mp hsdiff_card
  have hj_mem : j ∈ T \ S := hj_eq ▸ Finset.mem_singleton_self j
  refine ⟨j, (Finset.mem_sdiff.mp hj_mem).2, ?_⟩
  rw [← Finset.sdiff_union_of_subset hsub, hj_eq, Finset.singleton_union]

/-- **Single-bit exchange coupling on `PMF (Finset ι × ι)`.** For any $k$-homogeneous Strongly
Rayleigh distribution $\mu$ on `Finset ι` and coordinate `i` with `0 < coordMarginal μ i`, there
exists `τ : PMF (Finset ι × ι)` whose first marginal is `condInFull μ i hi`, whose pushforward
under `(S, j) ↦ insert j S` is `μ`, and which is supported on pairs `(S, j)` with `j ∉ S`. -/
theorem IsStronglyRayleigh.exists_exchange_coupling {ι : Type*} [Fintype ι] [DecidableEq ι]
    {μ : PMF (Finset ι)} {k : ℕ} (hμ : IsStronglyRayleigh μ) (hdeg : IsHomogeneousDist μ k)
    (i : ι) (hi : 0 < coordMarginal μ i) :
    ∃ τ : PMF (Finset ι × ι),
      τ.map Prod.fst = condInFull μ i hi ∧
      τ.map (fun p ↦ insert p.2 p.1) = μ ∧
      ∀ p, τ p ≠ 0 → p.2 ∉ p.1 := by
  rcases eq_or_lt_of_le (marginal_le_one μ i) with hm1 | hlt
  · let τ : PMF (Finset ι × ι) := (condInFull μ i hi).map fun S ↦ (S, i)
    refine ⟨τ, ?_, ?_, ?_⟩
    · dsimp only [τ]
      rw [PMF.map_comp]
      exact PMF.map_id _
    · apply pmf_eq_of_toReal_eq; intro U
      dsimp only [τ]
      rw [PMF.map_comp]
      change (((condInFull μ i hi).map (fun x ↦ insert i x)) U).toReal = (μ U).toReal
      rw [PMF.map_apply, tsum_fintype,
        ENNReal.toReal_sum fun S _ ↦ by
          split_ifs; exacts [(condInFull μ i hi).apply_ne_top S, ENNReal.zero_ne_top]]
      by_cases hiU : i ∈ U
      · rw [Finset.sum_eq_single (U.erase i)]
        · rw [ite_eq_left (Finset.insert_erase hiU).symm, toReal_condInFull_apply,
            ite_eq_left (Finset.notMem_erase i U), Finset.insert_erase hiU, hm1, div_one]
        · intro S _ hne
          by_cases hiS : i ∈ S
          · have h0 : condInFull μ i hi S = 0 := by
              by_contra hne0; exact notMem_of_condInFull_ne_zero hne0 hiS
            simp [h0]
          · simp [show U ≠ insert i S from fun hUS ↦ hne (by rw [hUS, Finset.erase_insert hiS])]
        · simp
      · rw [Finset.sum_eq_zero fun S _ ↦ by
            simp [show U ≠ insert i S from fun hUS ↦ hiU (hUS ▸ Finset.mem_insert_self i S)],
          (marginal_eq_one_iff μ i).mp hm1 U hiU, ENNReal.toReal_zero]
    · rintro ⟨S, x⟩ hne
      have hmem : (S, x) ∈ τ.support := (PMF.mem_support_iff _ _).mpr hne
      dsimp only [τ] at hmem
      rw [PMF.support_map] at hmem
      obtain ⟨S', hS', heq⟩ := hmem
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
      exact notMem_of_condInFull_ne_zero ((PMF.mem_support_iff _ _).mp hS')
  · obtain ⟨π, hπ1, hπ2, hπ_cov⟩ :=
      hμ.exists_covering_coupling_condIn_condOut hdeg i hi hlt
    classical
    let pick : Finset {j : ι // j ≠ i} × Finset {j : ι // j ≠ i} → ι := fun q ↦
      if h : ∃ j ∉ q.1, q.2 = insert j q.1 then (Classical.choose h).1 else i
    let τ₁ : PMF (Finset ι × ι) := (condInFull μ i hi).map fun S ↦ (S, i)
    let τ₀ : PMF (Finset ι × ι) := π.map fun q ↦ (liftNeFinset i q.1, pick q)
    let p : ℝ := coordMarginal μ i
    let τ : PMF (Finset ι × ι) :=
      PMF.ofFintype (fun x ↦ ENNReal.ofReal (p * (τ₁ x).toReal + (1 - p) * (τ₀ x).toReal))
        (convex_pmf_sum_eq_one τ₁ τ₀ hi.le hlt.le)
    have hτ_toReal : ∀ x, (τ x).toReal = p * (τ₁ x).toReal + (1 - p) * (τ₀ x).toReal := fun x ↦ by
      dsimp only [τ]
      rw [PMF.ofFintype_apply, ENNReal.toReal_ofReal
        (add_nonneg (mul_nonneg hi.le ENNReal.toReal_nonneg)
          (mul_nonneg (sub_pos.mpr hlt).le ENNReal.toReal_nonneg))]
    refine ⟨τ, ?_, ?_, ?_⟩
    · apply pmf_eq_of_toReal_eq; intro S
      have h1 : τ₁.map Prod.fst = condInFull μ i hi := by
        dsimp only [τ₁]; rw [PMF.map_comp]; exact PMF.map_id _
      have h0 : τ₀.map Prod.fst = condInFull μ i hi := by
        dsimp only [τ₀]
        have hcomp : (Prod.fst ∘ fun q : Finset {j : ι // j ≠ i} × Finset {j : ι // j ≠ i} ↦
            (liftNeFinset i q.1, pick q)) = liftNeFinset i ∘ Prod.fst := rfl
        rw [PMF.map_comp, hcomp, ← PMF.map_comp, hπ1, condInFull_def]
      rw [toReal_map_convex_pmf τ₁ τ₀ hi.le hlt.le Prod.fst S, h1, h0]; ring
    · apply pmf_eq_of_toReal_eq; intro U
      let ins : Finset ι × ι → Finset ι := fun x ↦ insert x.2 x.1
      rw [toReal_map_convex_pmf τ₁ τ₀ hi.le hlt.le ins U]
      have h1_apply : ((τ₁.map ins) U).toReal =
          if i ∈ U then (μ U).toReal / p else 0 := by
        dsimp only [τ₁, ins]
        rw [PMF.map_comp]
        change (((condInFull μ i hi).map (fun x ↦ insert i x)) U).toReal = _
        rw [PMF.map_apply, tsum_fintype,
          ENNReal.toReal_sum fun S _ ↦ by
            split_ifs; exacts [(condInFull μ i hi).apply_ne_top S, ENNReal.zero_ne_top]]
        by_cases hiU : i ∈ U
        · rw [ite_eq_left hiU, Finset.sum_eq_single (U.erase i)]
          · rw [ite_eq_left (Finset.insert_erase hiU).symm, toReal_condInFull_apply,
              ite_eq_left (Finset.notMem_erase i U), Finset.insert_erase hiU]
          · intro S _ hne
            by_cases hiS : i ∈ S
            · have h0 : condInFull μ i hi S = 0 := by
                by_contra hne0; exact notMem_of_condInFull_ne_zero hne0 hiS
              simp [h0]
            · simp [show U ≠ insert i S from fun hUS ↦ hne (by rw [hUS, Finset.erase_insert hiS])]
          · simp
        · rw [ite_eq_right hiU]
          exact Finset.sum_eq_zero fun S _ ↦ by
            simp [show U ≠ insert i S from fun hUS ↦ hiU (hUS ▸ Finset.mem_insert_self i S)]
      have h0_eq : τ₀.map ins = condOutFull μ i hlt := by
        dsimp only [τ₀, ins]
        rw [PMF.map_comp, condOutFull_def, ← hπ2, PMF.map_comp]
        ext V
        rw [PMF.map_apply, PMF.map_apply]
        refine tsum_congr fun q ↦ ?_
        by_cases hq : π q = 0
        · simp [hq]
        · have hex := hπ_cov q hq
          let j₀ := Classical.choose hex
          have hj₀ : q.2 = insert j₀ q.1 := (Classical.choose_spec hex).2
          have hpick : pick q = j₀.1 := dite_eq_left_of_eq_true (eq_true hex)
          have hins_eq : insert (pick q) (liftNeFinset i q.1) = liftNeFinset i q.2 := by
            rw [hpick, hj₀, liftNeFinset_insert]
          simp [Function.comp_apply, hins_eq]
      rw [h1_apply, h0_eq, toReal_condOutFull_apply]
      by_cases hiU : i ∈ U
      · have hnot : ¬ (i ∉ U) := not_not.mpr hiU
        rw [ite_eq_left hiU, ite_eq_right hnot, mul_zero, add_zero, mul_div_cancel₀ _ hi.ne']
      · rw [ite_eq_right hiU, ite_eq_left hiU, mul_zero, zero_add]
        exact mul_div_cancel₀ _ (sub_pos.mpr hlt).ne'
    · rintro ⟨S, x⟩ hne
      have hpos_x : 0 < (τ (S, x)).toReal :=
        ENNReal.toReal_pos hne (τ.apply_ne_top (S, x))
      rw [hτ_toReal] at hpos_x
      by_cases h1 : (τ₁ (S, x)).toReal ≠ 0
      · have hτ1_ne : τ₁ (S, x) ≠ 0 := fun h0 ↦ h1 (by simp [h0])
        have hmem : (S, x) ∈ τ₁.support := (PMF.mem_support_iff _ _).mpr hτ1_ne
        dsimp only [τ₁] at hmem
        rw [PMF.support_map] at hmem
        obtain ⟨S', hS', heq⟩ := hmem
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
        exact notMem_of_condInFull_ne_zero ((PMF.mem_support_iff _ _).mp hS')
      · push Not at h1
        have h0 : (τ₀ (S, x)).toReal ≠ 0 := fun h00 ↦ by
          rw [h1, h00, mul_zero, mul_zero, add_zero] at hpos_x
          exact lt_irrefl 0 hpos_x
        have hτ0_ne : τ₀ (S, x) ≠ 0 := fun hz ↦ h0 (by simp [hz])
        have hmem : (S, x) ∈ τ₀.support := (PMF.mem_support_iff _ _).mpr hτ0_ne
        dsimp only [τ₀] at hmem
        rw [PMF.support_map] at hmem
        obtain ⟨q, hq, heq⟩ := hmem
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
        have hex := hπ_cov q ((PMF.mem_support_iff _ _).mp hq)
        have hpick : pick q = (Classical.choose hex).1 := dite_eq_left_of_eq_true (eq_true hex)
        rw [hpick]
        intro hmem_lift
        obtain ⟨_, hj_in⟩ := mem_liftNeFinset.mp hmem_lift
        exact (Classical.choose_spec hex).1 hj_in

/-- **Stochastic Covering Property on `Finset ι` (`condInFull` vs `μ.map (·.erase i)`).**
For any $k$-homogeneous Strongly Rayleigh distribution $\mu$ on `Finset ι` and coordinate `i` with
`0 < coordMarginal μ i`, there exists a coupling `π` of `condInFull μ i hi` and `μ.map (·.erase i)`
supported on pairs `(U, V)` with `U ⊆ V` and `V.card ≤ U.card + 1`. -/
theorem IsStronglyRayleigh.exists_stochasticCovering_coupling_full {ι : Type*} [Fintype ι]
    [DecidableEq ι] {μ : PMF (Finset ι)} {k : ℕ} (hμ : IsStronglyRayleigh μ)
    (hdeg : IsHomogeneousDist μ k) (i : ι) (hi : 0 < coordMarginal μ i) :
    ∃ π : PMF (Finset ι × Finset ι),
      π.map Prod.fst = condInFull μ i hi ∧
      π.map Prod.snd = μ.map (fun S ↦ S.erase i) ∧
      ∀ q, π q ≠ 0 → q.1 ⊆ q.2 ∧ q.2.card ≤ q.1.card + 1 := by
  obtain ⟨τ, hτ1, hτ2, _⟩ := hμ.exists_exchange_coupling hdeg i hi
  let φ : Finset ι × ι → Finset ι × Finset ι := fun p ↦ (p.1, (insert p.2 p.1).erase i)
  refine ⟨τ.map φ, ?_, ?_, ?_⟩
  · rw [PMF.map_comp]; exact hτ1
  · have hcomp : (Prod.snd ∘ φ) = (fun S : Finset ι ↦ S.erase i) ∘ (fun p ↦ insert p.2 p.1) := rfl
    rw [PMF.map_comp, hcomp, ← PMF.map_comp, hτ2]
  · rintro ⟨U, V⟩ hne
    have hmem : (U, V) ∈ (τ.map φ).support := (PMF.mem_support_iff _ _).mpr hne
    rw [PMF.support_map] at hmem
    obtain ⟨⟨S, x⟩, hp, heq⟩ := hmem
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
    have hp_ne : τ (S, x) ≠ 0 := (PMF.mem_support_iff _ _).mp hp
    have hiS : i ∉ S := notMem_of_condInFull_ne_zero (by
      rw [← hτ1]; intro h0
      rw [PMF.map_fst_apply_fintype, Finset.sum_eq_zero_iff] at h0
      exact hp_ne (h0 x (Finset.mem_univ x)))
    by_cases hxi : x = i
    · subst hxi
      rw [Finset.erase_insert hiS]
      exact ⟨Finset.Subset.refl S, Nat.le_succ S.card⟩
    · have hi_ins : i ∉ insert x S := by simp [Ne.symm hxi, hiS]
      rw [Finset.erase_eq_of_notMem hi_ins]
      exact ⟨Finset.subset_insert x S, Finset.card_insert_le x S⟩

/-- **Stochastic Covering Property on `{j : ι // j ≠ i}` (`condIn` vs `restrictNePMF`).**
For any $k$-homogeneous Strongly Rayleigh distribution $\mu$ on `Finset ι` and coordinate `i` with
`0 < coordMarginal μ i`, there exists a coupling `π` of `condIn μ i hi` and `restrictNePMF μ i`
supported on pairs `(U, V)` with `U ⊆ V` and `V.card ≤ U.card + 1`. -/
theorem IsStronglyRayleigh.exists_stochasticCovering_coupling {ι : Type*} [Fintype ι]
    [DecidableEq ι] {μ : PMF (Finset ι)} {k : ℕ} (hμ : IsStronglyRayleigh μ)
    (hdeg : IsHomogeneousDist μ k) (i : ι) (hi : 0 < coordMarginal μ i) :
    ∃ π : PMF (Finset {j : ι // j ≠ i} × Finset {j : ι // j ≠ i}),
      π.map Prod.fst = PaperLib.ProbabilityTheory.condIn μ i hi ∧
      π.map Prod.snd = restrictNePMF μ i ∧
      ∀ q, π q ≠ 0 → q.1 ⊆ q.2 ∧ q.2.card ≤ q.1.card + 1 := by
  obtain ⟨π₀, hπ1, hπ2, hπ_cov⟩ := hμ.exists_stochasticCovering_coupling_full hdeg i hi
  let sub : Finset ι → Finset {j : ι // j ≠ i} := fun S ↦ S.subtype fun j ↦ j ≠ i
  refine ⟨π₀.map (Prod.map sub sub), ?_, ?_, ?_⟩
  · have hcomp : Prod.fst ∘ Prod.map sub sub = sub ∘ Prod.fst := rfl
    rw [PMF.map_comp, hcomp, ← PMF.map_comp, hπ1, map_subtype_condInFull]
  · have hcomp : Prod.snd ∘ Prod.map sub sub = sub ∘ Prod.snd := rfl
    rw [PMF.map_comp, hcomp, ← PMF.map_comp, hπ2, PMF.map_comp, restrictNePMF_def]
    congr 1; funext S; ext ⟨x, hx⟩; simp [sub, Finset.mem_subtype, hx]
  · rintro ⟨U, V⟩ hne
    have hmem : (U, V) ∈ (π₀.map (Prod.map sub sub)).support := (PMF.mem_support_iff _ _).mpr hne
    rw [PMF.support_map] at hmem
    obtain ⟨⟨S, T⟩, hp, heq⟩ := hmem
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
    have hp_ne : π₀ (S, T) ≠ 0 := (PMF.mem_support_iff _ _).mp hp
    obtain ⟨hST, hcard⟩ := hπ_cov (S, T) hp_ne
    have hiS : i ∉ S := notMem_of_condInFull_ne_zero (by
      rw [← hπ1]; intro h0
      rw [PMF.map_fst_apply_fintype, Finset.sum_eq_zero_iff] at h0
      exact hp_ne (h0 T (Finset.mem_univ T)))
    have hiT : i ∉ T := by
      have hmemT : T ∈ (μ.map (fun W ↦ W.erase i)).support := by
        rw [← hπ2, PMF.mem_support_iff, PMF.map_snd_apply_fintype]
        intro hsum
        rw [Finset.sum_eq_zero_iff] at hsum
        exact hp_ne (hsum S (Finset.mem_univ S))
      rw [PMF.support_map] at hmemT
      obtain ⟨W, _, rfl⟩ := hmemT
      exact Finset.notMem_erase i W
    have hcS : (sub S).card = S.card := by
      rw [← card_liftNeFinset i (sub S), liftNeFinset_subtype_of_notMem hiS]
    have hcT : (sub T).card = T.card := by
      rw [← card_liftNeFinset i (sub T), liftNeFinset_subtype_of_notMem hiT]
    exact ⟨fun x hx ↦ Finset.mem_subtype.mpr (hST (Finset.mem_subtype.mp hx)),
      by rw [hcS, hcT]; exact hcard⟩

/-- **General single-bit conditioning covering coupling (`condSet` form).**
Given disjoint subsets $A, B \subseteq \iota$ and $i \notin A \cup B$ such that both
`eventProb μ (insert i A) B > 0` and `eventProb μ A (insert i B) > 0`, there exists a coupling `π`
of `condSet μ (insert i A) B hpos₁` and `condSet μ A (insert i B) hpos₀` such that every `(S, T)`
in the support of `π` differs by adding a single element. -/
theorem IsStronglyRayleigh.exists_covering_coupling_condSet_insert {ι : Type*} [Fintype ι]
    [DecidableEq ι] {μ : PMF (Finset ι)} {k : ℕ} (hμ : IsStronglyRayleigh μ)
    (hdeg : IsHomogeneousDist μ k) {A B : Finset ι} {i : ι} (hiA : i ∉ A) (hiB : i ∉ B)
    (hpos₁ : 0 < eventProb μ (insert i A) B) (hpos₀ : 0 < eventProb μ A (insert i B)) :
    let eSwap : {j : ι // j ∉ A ∪ insert i B} ≃ {j : ι // j ∉ insert i A ∪ B} :=
      Equiv.subtypeEquivRight fun x ↦ by simp
    ∃ π : PMF (Finset {j : ι // j ∉ insert i A ∪ B} × Finset {j : ι // j ∉ A ∪ insert i B}),
      π.map Prod.fst = PaperLib.ProbabilityTheory.condSet μ (insert i A) B hpos₁ ∧
      π.map Prod.snd = PaperLib.ProbabilityTheory.condSet μ A (insert i B) hpos₀ ∧
      ∀ q, π q ≠ 0 → ∃ j ∉ q.1, Finset.map eSwap.toEmbedding q.2 = insert j q.1 := by
  intro eSwap
  have hposAB : 0 < eventProb μ A B := lt_of_lt_of_le hpos₁ <| by
    rw [eventProb_def, eventProb_def]
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (fun S hS ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ S,
        (Finset.subset_insert i A).trans (Finset.mem_filter.mp hS).2.1,
        (Finset.mem_filter.mp hS).2.2⟩)
      fun _ _ _ ↦ ENNReal.toReal_nonneg
  have hAB : Disjoint A B := by
    by_contra hnot; linarith [eventProb_eq_zero_of_not_disjoint μ hnot]
  let ν := PaperLib.ProbabilityTheory.condSet μ A B hposAB
  let i' : {j : ι // j ∉ A ∪ B} := ⟨i, by simp [hiA, hiB]⟩
  have hmarg_in : coordMarginal ν i' = eventProb μ (insert i A) B / eventProb μ A B := by
    rw [coordMarginal_def]
    simp_rw [ν, toReal_condSet_apply, div_eq_mul_inv]
    rw [← Finset.sum_mul]
    congr 1
    let s1 := Finset.univ.filter fun T : Finset {j : ι // j ∉ A ∪ B} ↦ i' ∈ T
    let s2 := Finset.univ.filter fun S : Finset ι ↦ insert i A ⊆ S ∧ Disjoint B S
    rw [← Finset.sum_coe_sort s1, eventProb_def, ← Finset.sum_coe_sort s2]
    let e : s1 ≃ s2 :=
      { toFun := fun T ↦ ⟨A ∪ liftComplFinset (A ∪ B) T.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          Finset.insert_subset (Finset.mem_union_right _ (mem_liftComplFinset.mpr
            ⟨i'.2, (Finset.mem_filter.mp T.2).2⟩)) Finset.subset_union_left,
          Finset.disjoint_union_right.mpr ⟨hAB.symm,
            (disjoint_liftComplFinset (A ∪ B) T.1).mono_left Finset.subset_union_right⟩⟩⟩
        invFun := fun S ↦ ⟨(S.1 \ A).subtype fun j ↦ j ∉ A ∪ B,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_subtype.mpr
            (Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp S.2).2.1 (Finset.mem_insert_self i A),
              hiA⟩)⟩⟩
        left_inv := fun ⟨T, _⟩ ↦ Subtype.ext <| by
          have hval := (condSetEquiv hAB).symm_apply_apply T
          simpa only [coe_condSetEquiv_apply, condSetEquiv_symm_apply] using hval
        right_inv := fun ⟨S, hS⟩ ↦ Subtype.ext <| by
          have hval := congrArg Subtype.val <| (condSetEquiv hAB).apply_symm_apply
            ⟨S, (Finset.subset_insert i A).trans (Finset.mem_filter.mp hS).2.1,
              (Finset.mem_filter.mp hS).2.2⟩
          simpa only [coe_condSetEquiv_apply, condSetEquiv_symm_apply] using hval }
    rw [← e.sum_comp]; rfl
  have hmarg_out : 1 - coordMarginal ν i' = eventProb μ A (insert i B) / eventProb μ A B := by
    rw [← sum_notMem_eq_one_sub_marginal]
    simp_rw [ν, toReal_condSet_apply, div_eq_mul_inv]
    rw [← Finset.sum_mul]
    congr 1
    let s1 := Finset.univ.filter fun T : Finset {j : ι // j ∉ A ∪ B} ↦ i' ∉ T
    let s2 := Finset.univ.filter fun S : Finset ι ↦ A ⊆ S ∧ Disjoint (insert i B) S
    rw [← Finset.sum_coe_sort s1, eventProb_def, ← Finset.sum_coe_sort s2]
    let e : s1 ≃ s2 :=
      { toFun := fun T ↦ ⟨A ∪ liftComplFinset (A ∪ B) T.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          Finset.subset_union_left, Finset.disjoint_insert_left.mpr
            ⟨fun hi_mem ↦ (Finset.mem_union.mp hi_mem).elim hiA fun hiL ↦
              (Finset.mem_filter.mp T.2).2 (mem_liftComplFinset.mp hiL).2,
             Finset.disjoint_union_right.mpr ⟨hAB.symm,
               (disjoint_liftComplFinset (A ∪ B) T.1).mono_left Finset.subset_union_right⟩⟩⟩⟩
        invFun := fun S ↦ ⟨(S.1 \ A).subtype fun j ↦ j ∉ A ∪ B,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun hiT ↦
            (Finset.disjoint_insert_left.mp (Finset.mem_filter.mp S.2).2.2).1
              (Finset.mem_sdiff.mp (Finset.mem_subtype.mp hiT)).1⟩⟩
        left_inv := fun ⟨T, _⟩ ↦ Subtype.ext <| by
          have hval := (condSetEquiv hAB).symm_apply_apply T
          simpa only [coe_condSetEquiv_apply, condSetEquiv_symm_apply] using hval
        right_inv := fun ⟨S, hS⟩ ↦ Subtype.ext <| by
          have hval := congrArg Subtype.val <| (condSetEquiv hAB).apply_symm_apply
            ⟨S, (Finset.mem_filter.mp hS).2.1,
              (Finset.disjoint_insert_left.mp (Finset.mem_filter.mp hS).2.2).2⟩
          simpa only [coe_condSetEquiv_apply, condSetEquiv_symm_apply] using hval }
    rw [← e.sum_comp]; rfl
  have hi'_pos : 0 < coordMarginal ν i' := by rw [hmarg_in]; exact div_pos hpos₁ hposAB
  have hi'_lt : coordMarginal ν i' < 1 := sub_pos.mp (by rw [hmarg_out]; exact div_pos hpos₀ hposAB)
  obtain ⟨π₀, hπ1, hπ2, hπ_cov⟩ :=
    (hμ.condSet A B hposAB).exists_covering_coupling_condIn_condOut
      (hdeg.condSet A B hposAB) i' hi'_pos hi'_lt
  let eIn : {x : {j : ι // j ∉ A ∪ B} // x ≠ i'} ≃ {j : ι // j ∉ insert i A ∪ B} :=
    { toFun := fun x ↦ ⟨x.1.1, fun hmem ↦ by
        rcases Finset.mem_union.mp hmem with hIA | hB
        · rcases Finset.mem_insert.mp hIA with hxi | hA
          · exact x.2 (Subtype.ext hxi)
          · exact x.1.2 (Finset.mem_union_left B hA)
        · exact x.1.2 (Finset.mem_union_right A hB)⟩
      invFun := fun j ↦ ⟨⟨j.1, fun hmem ↦ j.2 <| by
        rcases Finset.mem_union.mp hmem with hA | hB
        · exact Finset.mem_union_left _ (Finset.mem_insert_of_mem hA)
        · exact Finset.mem_union_right _ hB⟩, fun h ↦ j.2 <| by
        have hv : j.1 = i := congrArg Subtype.val h
        exact Finset.mem_union_left _ (Finset.mem_insert.mpr (Or.inl hv))⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  let eOut : {x : {j : ι // j ∉ A ∪ B} // x ≠ i'} ≃ {j : ι // j ∉ A ∪ insert i B} :=
    eIn.trans eSwap.symm
  have hcondIn_eq :
      (PaperLib.ProbabilityTheory.condIn ν i' hi'_pos).map (Finset.map eIn.toEmbedding) =
        PaperLib.ProbabilityTheory.condSet μ (insert i A) B hpos₁ := by
    ext U
    rw [PMF.map_apply, tsum_eq_single (Finset.map eIn.symm.toEmbedding U)]
    · have hmap : Finset.map eIn.toEmbedding (Finset.map eIn.symm.toEmbedding U) = U := by
        ext x; simp
      rw [ite_eq_left hmap.symm, condIn_apply, toReal_condSet_apply, hmarg_in, condSet_apply]
      have hset : A ∪ liftComplFinset (A ∪ B)
          (insert i' (liftNeFinset i' (Finset.map eIn.symm.toEmbedding U))) =
          insert i A ∪ liftComplFinset (insert i A ∪ B) U := by
        ext x; by_cases hxi : x = i
        · rw [hxi]
          have hinL : i ∈ A ∪ liftComplFinset (A ∪ B)
              (insert i' (liftNeFinset i' (Finset.map eIn.symm.toEmbedding U))) :=
            Finset.mem_union_right _ (mem_liftComplFinset.mpr ⟨i'.2, Finset.mem_insert_self i' _⟩)
          have hinR : i ∈ insert i A ∪ liftComplFinset (insert i A ∪ B) U :=
            Finset.mem_union_left _ (Finset.mem_insert_self i A)
          exact iff_of_true hinL hinR
        · constructor
          · intro hx
            rcases Finset.mem_union.mp hx with hxA | hxL
            · exact Finset.mem_union_left _ (Finset.mem_insert_of_mem hxA)
            · obtain ⟨_, hxI⟩ := mem_liftComplFinset.mp hxL
              rcases Finset.mem_insert.mp hxI with h_eq | hxN
              · exact absurd (congrArg Subtype.val h_eq) hxi
              · obtain ⟨_, hxM⟩ := mem_liftNeFinset.mp hxN
                obtain ⟨u, huU, hu_eq⟩ := Finset.mem_map.mp hxM
                have hux : u.1 = x := congrArg (fun z ↦ z.1.1) hu_eq
                have hxIAB : x ∉ insert i A ∪ B := hux ▸ u.2
                refine Finset.mem_union_right _ (mem_liftComplFinset.mpr ⟨hxIAB, ?_⟩)
                rwa [show (⟨x, hxIAB⟩ : {j : ι // j ∉ insert i A ∪ B}) = u from
                  Subtype.ext hux.symm]
          · intro hx
            rcases Finset.mem_union.mp hx with hxIA | hxL
            · exact Finset.mem_union_left _ ((Finset.mem_insert.mp hxIA).resolve_left hxi)
            · obtain ⟨hxIAB, hxU⟩ := mem_liftComplFinset.mp hxL
              have hxAB : x ∉ A ∪ B := fun h ↦ hxIAB <| by
                rcases Finset.mem_union.mp h with hA | hB
                · exact Finset.mem_union_left _ (Finset.mem_insert_of_mem hA)
                · exact Finset.mem_union_right _ hB
              have hne : (⟨x, hxAB⟩ : {j : ι // j ∉ A ∪ B}) ≠ i' :=
                fun h ↦ hxi (congrArg Subtype.val h)
              exact Finset.mem_union_right _ (mem_liftComplFinset.mpr ⟨hxAB,
                Finset.mem_insert_of_mem (mem_liftNeFinset.mpr ⟨hne,
                  Finset.mem_map.mpr ⟨⟨x, hxIAB⟩, hxU, rfl⟩⟩)⟩)
      rw [hset, div_div_div_cancel_right₀ hposAB.ne']
    · intro V hne
      simp [show U ≠ Finset.map eIn.toEmbedding V from fun hUV ↦ hne (by ext x; rw [hUV]; simp)]
  have hcondOut_eq :
      (PaperLib.ProbabilityTheory.condOut ν i' hi'_lt).map (Finset.map eOut.toEmbedding) =
        PaperLib.ProbabilityTheory.condSet μ A (insert i B) hpos₀ := by
    ext U
    rw [PMF.map_apply, tsum_eq_single (Finset.map eOut.symm.toEmbedding U)]
    · have hmap : Finset.map eOut.toEmbedding (Finset.map eOut.symm.toEmbedding U) = U := by
        ext x; simp
      rw [ite_eq_left hmap.symm, condOut_apply, toReal_condSet_apply, hmarg_out, condSet_apply]
      have hset : A ∪ liftComplFinset (A ∪ B)
          (liftNeFinset i' (Finset.map eOut.symm.toEmbedding U)) =
          A ∪ liftComplFinset (A ∪ insert i B) U := by
        ext x; by_cases hxi : x = i
        · rw [hxi]
          have hnotL : i ∉ A ∪ liftComplFinset (A ∪ B)
              (liftNeFinset i' (Finset.map eOut.symm.toEmbedding U)) := fun h ↦ by
            rcases Finset.mem_union.mp h with hxA | hxL
            · exact hiA hxA
            · obtain ⟨hne, _⟩ := mem_liftNeFinset.mp (mem_liftComplFinset.mp hxL).2
              exact hne rfl
          have hnotR : i ∉ A ∪ liftComplFinset (A ∪ insert i B) U := fun h ↦ by
            rcases Finset.mem_union.mp h with hxA | hxR
            · exact hiA hxA
            · exact (mem_liftComplFinset.mp hxR).1
                (Finset.mem_union_right A (Finset.mem_insert_self i B))
          exact iff_of_false hnotL hnotR
        · constructor
          · intro hx
            rcases Finset.mem_union.mp hx with hxA | hxL
            · exact Finset.mem_union_left _ hxA
            · obtain ⟨_, hxM⟩ := mem_liftNeFinset.mp (mem_liftComplFinset.mp hxL).2
              obtain ⟨u, huU, hu_eq⟩ := Finset.mem_map.mp hxM
              have hux : u.1 = x := congrArg (fun z ↦ z.1.1) hu_eq
              have hxAIB : x ∉ A ∪ insert i B := hux ▸ u.2
              refine Finset.mem_union_right _ (mem_liftComplFinset.mpr ⟨hxAIB, ?_⟩)
              rwa [show (⟨x, hxAIB⟩ : {j : ι // j ∉ A ∪ insert i B}) = u from
                Subtype.ext hux.symm]
          · intro hx
            rcases Finset.mem_union.mp hx with hxA | hxL
            · exact Finset.mem_union_left _ hxA
            · obtain ⟨hxAIB, hxU⟩ := mem_liftComplFinset.mp hxL
              have hxAB : x ∉ A ∪ B := fun h ↦ hxAIB <| by
                rcases Finset.mem_union.mp h with hA | hB
                · exact Finset.mem_union_left _ hA
                · exact Finset.mem_union_right _ (Finset.mem_insert_of_mem hB)
              have hne : (⟨x, hxAB⟩ : {j : ι // j ∉ A ∪ B}) ≠ i' :=
                fun h ↦ hxi (congrArg Subtype.val h)
              exact Finset.mem_union_right _ (mem_liftComplFinset.mpr ⟨hxAB,
                mem_liftNeFinset.mpr ⟨hne, Finset.mem_map.mpr ⟨⟨x, hxAIB⟩, hxU, rfl⟩⟩⟩)
      rw [hset, div_div_div_cancel_right₀ hposAB.ne']
    · intro V hne
      simp [show U ≠ Finset.map eOut.toEmbedding V from fun hUV ↦ hne (by ext x; rw [hUV]; simp)]
  let Φ := Prod.map (Finset.map eIn.toEmbedding) (Finset.map eOut.toEmbedding)
  refine ⟨π₀.map Φ, ?_, ?_, ?_⟩
  · have hcomp : Prod.fst ∘ Φ = Finset.map eIn.toEmbedding ∘ Prod.fst := rfl
    rw [PMF.map_comp, hcomp, ← PMF.map_comp, hπ1, hcondIn_eq]
  · have hcomp : Prod.snd ∘ Φ = Finset.map eOut.toEmbedding ∘ Prod.snd := rfl
    rw [PMF.map_comp, hcomp, ← PMF.map_comp, hπ2, hcondOut_eq]
  · rintro ⟨U, V⟩ hne
    have hmem : (U, V) ∈ (π₀.map Φ).support := (PMF.mem_support_iff _ _).mpr hne
    rw [PMF.support_map] at hmem
    obtain ⟨⟨S, T⟩, hp, heq⟩ := hmem
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
    obtain ⟨j, hjS, hT_eq⟩ := hπ_cov (S, T) ((PMF.mem_support_iff _ _).mp hp)
    dsimp only at hjS hT_eq ⊢
    subst hT_eq
    refine ⟨eIn j, by simpa using hjS, ?_⟩
    have hswap_in : ∀ z, eSwap (eOut z) = eIn z := fun z ↦ eSwap.apply_symm_apply (eIn z)
    ext x
    simp only [Finset.mem_map, Equiv.coe_toEmbedding, Finset.mem_insert]
    constructor
    · rintro ⟨y, ⟨z, hz, rfl⟩, rfl⟩
      rw [hswap_in z]
      rcases hz with rfl | hzS
      · exact Or.inl rfl
      · exact Or.inr ⟨z, hzS, rfl⟩
    · rintro (rfl | ⟨z, hzS, rfl⟩)
      · exact ⟨eOut j, ⟨j, Or.inl rfl, rfl⟩, hswap_in j⟩
      · exact ⟨eOut z, ⟨z, Or.inr hzS, rfl⟩, hswap_in z⟩

end Couplings

/-! ### Non-Vacuity and Homogeneity-Sharpness Witnesses -/

section Witnesses

/-- Concrete non-vacuity witness on `Fin 2`: `unifSingletonFinTwoPMF` satisfies
`0 < coordMarginal 0 < 1` and therefore inhabits both `isStochasticallyDominated_condIn_condOut` and
`exists_exchange_coupling`. -/
theorem exchange_coupling_witness_finTwo :
    ∃ hpos : 0 < coordMarginal unifSingletonFinTwoPMF 0,
      ∃ hlt : coordMarginal unifSingletonFinTwoPMF 0 < 1,
        IsStochasticallyDominated
          (condIn unifSingletonFinTwoPMF 0 hpos).toMeasure
          (condOut unifSingletonFinTwoPMF 0 hlt).toMeasure ∧
        ∃ τ : PMF (Finset (Fin 2) × Fin 2),
          τ.map Prod.fst = condInFull unifSingletonFinTwoPMF 0 hpos ∧
          τ.map (fun p ↦ insert p.2 p.1) = unifSingletonFinTwoPMF ∧
          ∀ p, τ p ≠ 0 → p.2 ∉ p.1 := by
  have hm0 : coordMarginal unifSingletonFinTwoPMF 0 = 2⁻¹ := by
    rw [coordMarginal_def, Finset.sum_filter, Finset.sum_eq_single ({0} : Finset (Fin 2))]
    · simp
    · intro S _ hne
      by_cases hS1 : S = {1}
      · subst hS1; simp
      · simp [hne, hS1]
    · simp
  have hpos : 0 < coordMarginal unifSingletonFinTwoPMF 0 := by rw [hm0]; norm_num
  have hlt : coordMarginal unifSingletonFinTwoPMF 0 < 1 := by rw [hm0]; norm_num
  exact ⟨hpos, hlt,
    isStronglyRayleigh_unifSingletonFinTwoPMF.isStochasticallyDominated_condIn_condOut
      isHomogeneousDist_unifSingletonFinTwoPMF 0 hpos hlt,
    isStronglyRayleigh_unifSingletonFinTwoPMF.exists_exchange_coupling
      isHomogeneousDist_unifSingletonFinTwoPMF 0 hpos⟩

/-- Total mass identity for the fair Bernoulli subset law on `Fin 1`. -/
theorem bernoulliHalfFinOne_sum : (∑ _S : Finset (Fin 1), (2⁻¹ : ℝ≥0∞)) = 1 := by
  have hcard : Fintype.card (Finset (Fin 1)) = 2 := by simp
  rw [Finset.sum_const, Finset.card_univ, hcard, two_nsmul, ENNReal.inv_two_add_inv_two]

/-- Fair Bernoulli subset distribution on `Fin 1`, placing mass `1/2` on `∅` and `1/2` on `{0}`. -/
noncomputable def bernoulliHalfFinOnePMF : PMF (Finset (Fin 1)) :=
  PMF.ofFintype (fun _ ↦ 2⁻¹) bernoulliHalfFinOne_sum

theorem bernoulliHalfFinOnePMF_def :
    bernoulliHalfFinOnePMF = PMF.ofFintype (fun _ : Finset (Fin 1) ↦ 2⁻¹) bernoulliHalfFinOne_sum :=
  by rfl

@[simp, grind =] theorem bernoulliHalfFinOnePMF_apply (S : Finset (Fin 1)) :
    bernoulliHalfFinOnePMF S = 2⁻¹ := by
  rw [bernoulliHalfFinOnePMF_def, PMF.ofFintype_apply]

/-- `bernoulliHalfFinOnePMF` is Strongly Rayleigh (`f(z) = 1/2 + 1/2 z_0` has positive imaginary
part on `ℍ`), though not homogeneous. -/
theorem isStronglyRayleigh_bernoulliHalfFinOnePMF :
    IsStronglyRayleigh bernoulliHalfFinOnePMF := by
  rw [isStronglyRayleigh_iff, isHalfPlaneStable_iff_forall]
  intro z hz
  rw [eval_generatingPoly, Finset.sum_eq_add (∅ : Finset (Fin 1)) {0}]
  · intro h0
    have him := congrArg Complex.im h0
    simp only [bernoulliHalfFinOnePMF_apply, Finset.prod_empty, mul_one, Finset.prod_singleton,
      Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
      zero_add, Complex.zero_im] at him
    have hhalf : (0 : ℝ) < (2⁻¹ : ℝ≥0∞).toReal := by norm_num
    exact (mul_pos hhalf (hz 0)).ne' him
  · decide
  · intro S _ hne
    exfalso
    by_cases h0 : (0 : Fin 1) ∈ S
    · exact hne.2 (by ext x; fin_cases x; simpa using h0)
    · exact hne.1 (by ext x; fin_cases x; simpa using h0)
  · simp
  · simp

/-- **Sharpness of `IsHomogeneousDist` in `exists_exchange_coupling`.** Although
`bernoulliHalfFinOnePMF` is Strongly Rayleigh with `0 < coordMarginal bernoulliHalfFinOnePMF 0`, no
distribution `τ : PMF (Finset (Fin 1) × Fin 1)` can satisfy
`τ.map (fun p ↦ insert p.2 p.1) = bernoulliHalfFinOnePMF`, because `insert p.2 p.1` is always
nonempty whereas `bernoulliHalfFinOnePMF ∅ = 2⁻¹ ≠ 0`. -/
theorem not_exists_exchange_coupling_bernoulliHalfFinOnePMF :
    0 < coordMarginal bernoulliHalfFinOnePMF 0 ∧
      ¬ ∃ τ : PMF (Finset (Fin 1) × Fin 1),
          τ.map (fun p ↦ insert p.2 p.1) = bernoulliHalfFinOnePMF := by
  refine ⟨?_, ?_⟩
  · rw [coordMarginal_def, Finset.sum_eq_single ({0} : Finset (Fin 1))]
    · simp
    · intro S hS hne
      exfalso
      have h0 : (0 : Fin 1) ∈ S := (Finset.mem_filter.mp hS).2
      exact hne (by ext x; fin_cases x; simpa using h0)
    · simp
  · rintro ⟨τ, hτ⟩
    have h0 := congrArg (fun ν : PMF (Finset (Fin 1)) ↦ ν ∅) hτ
    rw [PMF.map_apply, bernoulliHalfFinOnePMF_apply] at h0
    have hzero : (∑' p : Finset (Fin 1) × Fin 1,
        @ite ℝ≥0∞ ((∅ : Finset (Fin 1)) = insert p.2 p.1) (Classical.propDecidable _)
          (τ p) 0) = 0 :=
      tsum_eq_zero_iff.mpr fun p ↦ ite_eq_right fun hemp ↦ by
        have hp := Finset.mem_insert_self p.2 p.1
        rw [← hemp] at hp
        exact Finset.notMem_empty p.2 hp
    rw [hzero] at h0
    exact absurd h0.symm (by simp)

end Witnesses

end PaperLib.ProbabilityTheory
