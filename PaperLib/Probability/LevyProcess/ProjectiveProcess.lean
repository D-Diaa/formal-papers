module

public import PaperLib.Probability.LevyProcess.ProcessExponent
public import PaperLib.Probability.StochasticProcess.ProjectiveLimit.Extension

import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.Probability.Independence.CharacteristicFunction
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Converse Lévy–Khintchine Theorem via Kolmogorov Projective Extension

Constructs for every unit-ball Lévy triplet `τ : BallLevyTriplet d` the canonical path-space
probability measure `ProbabilityTheory.levyTripletProcessMeasure τ` on
`ℝ≥0 → EuclideanSpace ℝ (Fin d)` via Kolmogorov's projective extension theorem
(`MeasureTheory.projectiveLimitExtension`) applied to finite-dimensional cumulative-sum marginals of
`levyKhintchineSemigroup τ.toLevyTriplet`, and proves the converse direction of the
Lévy–Khintchine representation theorem: the coordinate process is a Lévy process in probability
whose characteristic exponent equals `τ.charExponent` (Sato, *Lévy Processes and Infinitely
Divisible Distributions*, Cambridge Univ. Press, 1999, Theorems 7.10 & 8.1).

## Main declarations

* `ProbabilityTheory.levyTripletProcessMeasure`,
  `ProbabilityTheory.instIsProbabilityMeasureLevyTripletProcessMeasure`.
* `ProbabilityTheory.map_sub_levyTripletProcessMeasure`,
  `ProbabilityTheory.map_zero_levyTripletProcessMeasure`,
  `ProbabilityTheory.map_eval_levyTripletProcessMeasure`,
  `ProbabilityTheory.hasIndepIncrements_levyTripletProcessMeasure`.
* `ProbabilityTheory.isLevyProcessInProb_levyTripletProcess`,
  `ProbabilityTheory.levyCharExponent_levyTripletProcess`.
* `ProbabilityTheory.isLevyProcessInProb_stdGaussianProcess`,
  `ProbabilityTheory.isLevyProcessInProb_poissonProcess`.
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal Matrix NNReal RealInnerProductSpace Topology ComplexConjugate

namespace ProbabilityTheory

private abbrev Euc (d : ℕ) := EuclideanSpace ℝ (Fin d)

private lemma charFun_map_eq_integral_inner {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {P : Measure Ω} {Y : Ω → Euc d} (hY : Measurable Y) (z : Euc d) :
    charFun (Measure.map Y P) z = ∫ ω, Complex.exp (Complex.I * (⟪z, Y ω⟫ : ℂ)) ∂P := by
  rw [charFun_apply, integral_map hY.aemeasurable (by fun_prop)]
  exact integral_congr_ae (ae_of_all _ fun ω ↦ by dsimp only; rw [real_inner_comm, mul_comm])

/-! ### Finite-dimensional cumulative-sum marginals and projective consistency -/

private def finsetTime (I : Finset ℝ≥0) (j : Fin I.card) : ℝ≥0 :=
  I.orderEmbOfFin rfl j

private def finsetPrevTime (I : Finset ℝ≥0) (j : Fin I.card) : ℝ≥0 :=
  if h : j.1 = 0 then 0 else finsetTime I ⟨j.1 - 1, by omega⟩

private def finsetTimeStep (I : Finset ℝ≥0) (j : Fin I.card) : ℝ≥0 :=
  finsetTime I j - finsetPrevTime I j

private lemma finsetPrevTime_le_finsetTime (I : Finset ℝ≥0) (j : Fin I.card) :
    finsetPrevTime I j ≤ finsetTime I j := by
  by_cases hj : j.1 = 0
  · simp [finsetPrevTime, hj]
  · simp only [finsetPrevTime, hj, ↓reduceDIte]
    exact (I.orderEmbOfFin rfl).monotone (Fin.mk_le_mk.mpr (by omega))

private lemma finsetTime_le_finsetPrevTime_of_lt {I : Finset ℝ≥0} {j₁ j₂ : Fin I.card}
    (h : j₁ < j₂) : finsetTime I j₁ ≤ finsetPrevTime I j₂ := by
  have hj₂ : j₂.1 ≠ 0 := by omega
  simp only [finsetPrevTime, hj₂, ↓reduceDIte]
  exact (I.orderEmbOfFin rfl).monotone (Fin.mk_le_mk.mpr (by omega))

private def finsetCumSumCLM (d : ℕ) (I : Finset ℝ≥0) :
    (Fin I.card → Euc d) →L[ℝ] (I → Euc d) where
  toFun v i := ∑ j ∈ Finset.univ.filter (fun j : Fin I.card ↦ finsetTime I j ≤ i.1), v j
  map_add' u v := by ext i k; simp [Finset.sum_add_distrib]
  map_smul' c v := by ext i k; simp [Finset.smul_sum]
  cont := by fun_prop

private lemma setIntegral_Ioi_charExponent_sum_indicator_Ioc {d : ℕ} {ι : Type*} [Fintype ι]
    (τ : BallLevyTriplet d) (a b : ι → ℝ) (hab : ∀ i, 0 ≤ a i ∧ a i ≤ b i)
    (hdisj : Pairwise (Disjoint on fun i ↦ Set.Ioc (a i) (b i))) (v : ι → Euc d) :
    ∫ r in Set.Ioi (0 : ℝ),
      τ.charExponent (∑ i : ι, (Set.Ioc (a i) (b i)).indicator (fun _ ↦ v i) r) =
      ∑ i : ι, ((b i - a i : ℝ) : ℂ) * τ.charExponent (v i) := by
  classical
  have hpiece : ∀ r : ℝ,
      τ.charExponent (∑ i : ι, (Set.Ioc (a i) (b i)).indicator (fun _ ↦ v i) r) =
        ∑ i : ι, (Set.Ioc (a i) (b i)).indicator (fun _ ↦ τ.charExponent (v i)) r := fun r ↦ by
    by_cases hex : ∃ i : ι, r ∈ Set.Ioc (a i) (b i)
    · obtain ⟨i₀, hi₀⟩ := hex
      rw [Finset.sum_eq_single i₀, Finset.sum_eq_single i₀]
      · simp [hi₀]
      · intro i _ hii₀
        simp [show r ∉ Set.Ioc (a i) (b i) from fun hi ↦ Set.disjoint_left.mp (hdisj hii₀) hi hi₀]
      · intro h; exact False.elim (h (Finset.mem_univ i₀))
      · intro i _ hii₀
        simp [show r ∉ Set.Ioc (a i) (b i) from fun hi ↦ Set.disjoint_left.mp (hdisj hii₀) hi hi₀]
      · intro h; exact False.elim (h (Finset.mem_univ i₀))
    · push Not at hex
      rw [Finset.sum_eq_zero fun i _ ↦ by simp [hex i],
        Finset.sum_eq_zero fun i _ ↦ by simp [hex i], BallLevyTriplet.charExponent_zero]
  simp_rw [hpiece]
  have hint : ∀ i : ι,
      IntegrableOn (fun r ↦ (Set.Ioc (a i) (b i)).indicator (fun _ ↦ τ.charExponent (v i)) r)
        (Set.Ioi 0) := fun i ↦
    ((integrable_indicator_iff measurableSet_Ioc).mpr
      (integrableOn_const (hs := measure_Ioc_lt_top.ne))).integrableOn
  have hint_s : ∀ s : Finset ι,
      IntegrableOn (fun r ↦ ∑ i ∈ s, (Set.Ioc (a i) (b i)).indicator
        (fun _ ↦ τ.charExponent (v i)) r) (Set.Ioi 0) := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih => simp_rw [Finset.sum_insert hi]; exact (hint i).add ih
  have hsum_int : ∀ s : Finset ι,
      (∫ r in Set.Ioi (0 : ℝ), ∑ i ∈ s, (Set.Ioc (a i) (b i)).indicator
        (fun _ ↦ τ.charExponent (v i)) r) =
        ∑ i ∈ s, ∫ r in Set.Ioi (0 : ℝ), (Set.Ioc (a i) (b i)).indicator
          (fun _ ↦ τ.charExponent (v i)) r := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih =>
      simp_rw [Finset.sum_insert hi]
      rw [integral_add (hint i) (hint_s s), ih]
  rw [hsum_int Finset.univ]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [setIntegral_indicator measurableSet_Ioc,
    Set.inter_eq_right.mpr (Set.Ioc_subset_Ioi_self.trans (Set.Ioi_subset_Ioi (hab i).1)),
    setIntegral_const, Real.volume_real_Ioc_of_le (hab i).2, Complex.real_smul]

private def stepIndicatorVec (d : ℕ) (I : Finset ℝ≥0) (z : I → Euc d) (r : ℝ) : Euc d :=
  ∑ i ∈ Finset.univ.filter (fun i : I ↦ r ≤ (i.1 : ℝ)), z i

private def dualCoords {d : ℕ} {ι : Type*} [DecidableEq ι]
    (L : StrongDual ℝ (ι → Euc d)) (i : ι) : Euc d :=
  (InnerProductSpace.toDual ℝ (Euc d)).symm
    (L.comp (ContinuousLinearMap.single ℝ (fun _ : ι ↦ Euc d) i))

private lemma dual_apply_eq_sum_inner {d : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (L : StrongDual ℝ (ι → Euc d)) (f : ι → Euc d) :
    L f = ∑ i : ι, ⟪dualCoords L i, f i⟫ := by
  have h1 := ContinuousLinearMap.sum_comp_single ℝ (fun _ : ι ↦ Euc d) L f
  rw [← h1]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [dualCoords, InnerProductSpace.toDual_symm_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.single_apply]

private lemma charFunDual_pi_finsetCumSum {d : ℕ} (τ : BallLevyTriplet d)
    (I : Finset ℝ≥0) (L : StrongDual ℝ (I → Euc d)) :
    charFunDual ((Measure.pi fun j : Fin I.card ↦
      levyKhintchineSemigroup τ.toLevyTriplet (finsetTimeStep I j)).map
      (finsetCumSumCLM d I)) L =
      Complex.exp (- ∫ r in Set.Ioi (0 : ℝ),
        τ.charExponent (stepIndicatorVec d I (dualCoords L) r)) := by
  rw [charFunDual_map (finsetCumSumCLM d I) L, charFunDual_pi]
  let w : Fin I.card → Euc d := fun j ↦
    ∑ i ∈ Finset.univ.filter (fun i : I ↦ finsetTime I j ≤ i.1), dualCoords L i
  have hcomp : ∀ j : Fin I.card,
      (L.comp (finsetCumSumCLM d I)).comp
        (ContinuousLinearMap.single ℝ (fun _ : Fin I.card ↦ Euc d) j) =
      (InnerProductSpace.toDual ℝ (Euc d)) (w j) := fun j ↦ by
    ext u
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.single_apply,
      ContinuousLinearMap.comp_apply, dual_apply_eq_sum_inner L]
    have hcs : ∀ i : I, finsetCumSumCLM d I (Pi.single j u) i =
        if finsetTime I j ≤ i.1 then u else 0 := fun i ↦ by
      simp only [finsetCumSumCLM, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk]
      by_cases hij : finsetTime I j ≤ i.1
      · rw [ite_eq_left hij, Finset.sum_eq_single j]
        · simp
        · intro b _ hbj; simp [Pi.single_eq_of_ne hbj]
        · intro hj; exact False.elim (hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩))
      · rw [ite_eq_right hij]
        refine Finset.sum_eq_zero fun b hb ↦ ?_
        rw [Pi.single_eq_of_ne]
        intro h; exact hij (h ▸ (Finset.mem_filter.mp hb).2)
    simp_rw [hcs]
    have hite : ∀ i : I,
        ⟪dualCoords L i, if finsetTime I j ≤ i.1 then u else 0⟫ =
          if finsetTime I j ≤ i.1 then ⟪dualCoords L i, u⟫ else 0 := fun i ↦ by
      split_ifs <;> simp
    rw [Finset.sum_congr rfl fun i _ ↦ hite i, ← Finset.sum_filter, ← sum_inner]
    rfl
  have hprod : (∏ j : Fin I.card,
      charFunDual (levyKhintchineSemigroup τ.toLevyTriplet (finsetTimeStep I j))
        ((L.comp (finsetCumSumCLM d I)).comp
          (ContinuousLinearMap.single ℝ (fun _ : Fin I.card ↦ Euc d) j))) =
      Complex.exp (- ∑ j : Fin I.card,
        ((finsetTimeStep I j : ℝ) : ℂ) * τ.charExponent (w j)) := by
    have hterm : ∀ j : Fin I.card,
        charFunDual (levyKhintchineSemigroup τ.toLevyTriplet (finsetTimeStep I j))
          ((L.comp (finsetCumSumCLM d I)).comp
            (ContinuousLinearMap.single ℝ (fun _ : Fin I.card ↦ Euc d) j)) =
        Complex.exp (-(((finsetTimeStep I j : ℝ) : ℂ) * τ.charExponent (w j))) := fun j ↦ by
      rw [hcomp j, ← charFun_toDual_symm_eq_charFunDual,
        LinearIsometryEquiv.symm_apply_apply, charFun_levyKhintchineSemigroup,
        BallLevyTriplet.levyKhintchineExponent_toLevyTriplet, mul_neg]
    rw [Finset.prod_congr rfl fun j _ ↦ hterm j, ← Complex.exp_sum, ← Finset.sum_neg_distrib]
  rw [hprod]
  congr 2
  let J : Fin I.card → Set ℝ := fun j ↦
    Set.Ioc (finsetPrevTime I j : ℝ) (finsetTime I j : ℝ)
  have hJ_disj : Pairwise (Disjoint on J) := fun j₁ j₂ hne ↦ by
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact Set.Ioc_disjoint_Ioc_of_le (NNReal.coe_le_coe.mpr
        (finsetTime_le_finsetPrevTime_of_lt hlt))
    · exact (Set.Ioc_disjoint_Ioc_of_le (NNReal.coe_le_coe.mpr
        (finsetTime_le_finsetPrevTime_of_lt hlt))).symm
  have hvec : ∀ r ∈ Set.Ioi (0 : ℝ),
      stepIndicatorVec d I (dualCoords L) r =
        ∑ j : Fin I.card, (J j).indicator (fun _ ↦ w j) r := fun r hr ↦ by
    by_cases hex : ∃ j : Fin I.card, r ∈ J j
    · obtain ⟨j₀, hj₀⟩ := hex
      rw [Finset.sum_eq_single j₀]
      · rw [Set.indicator_of_mem hj₀]
        refine Finset.sum_congr (Finset.ext fun i ↦ ?_) fun _ _ ↦ rfl
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        let idx : I → Fin I.card := fun i ↦ (I.orderIsoOfFin rfl).symm i
        have hidx_val : ∀ i : I, finsetTime I (idx i) = i.1 := fun i ↦
          congrArg Subtype.val ((I.orderIsoOfFin rfl).apply_symm_apply i)
        constructor
        · intro hri; by_contra hnot
          have hlt : idx i < j₀ := not_le.mp (fun hle ↦ hnot (by
            rw [← hidx_val i]; exact (I.orderEmbOfFin rfl).monotone hle))
          have hle_prev : (i.1 : ℝ) ≤ (finsetPrevTime I j₀ : ℝ) := by
            rw [← hidx_val i]; exact NNReal.coe_le_coe.mpr (finsetTime_le_finsetPrevTime_of_lt hlt)
          linarith [hj₀.1]
        · intro hji; exact hj₀.2.trans (NNReal.coe_le_coe.mpr hji)
      · intro j _ hjj₀
        simp [show r ∉ J j from fun hj ↦ Set.disjoint_left.mp (hJ_disj hjj₀) hj hj₀]
      · intro h; exact False.elim (h (Finset.mem_univ j₀))
    · push Not at hex
      rw [Finset.sum_eq_zero fun j _ ↦ by simp [hex j]]
      have hfilter : Finset.univ.filter (fun i : I ↦ r ≤ (i.1 : ℝ)) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro i _ hri
        have h_ex : ∃ m : ℕ, ∃ hm : m < I.card, r ≤ (finsetTime I ⟨m, hm⟩ : ℝ) := by
          let j : Fin I.card := (I.orderIsoOfFin rfl).symm i
          have hj_eq : finsetTime I j = i.1 :=
            congrArg Subtype.val ((I.orderIsoOfFin rfl).apply_symm_apply i)
          exact ⟨j.1, j.2, hj_eq ▸ hri⟩
        classical
        let m₀ : ℕ := Nat.find h_ex
        obtain ⟨hm₀, hrm₀⟩ := Nat.find_spec h_ex
        let j₀ : Fin I.card := ⟨m₀, hm₀⟩
        have hprev : (finsetPrevTime I j₀ : ℝ) < r := by
          by_cases hm_zero : m₀ = 0
          · simp [finsetPrevTime, j₀, hm_zero, hr.out]
          · simp only [finsetPrevTime, j₀, hm_zero, ↓reduceDIte]
            by_contra hle; push Not at hle
            have hm_pred : m₀.pred < I.card := Nat.lt_trans (Nat.pred_lt hm_zero) hm₀
            exact Nat.find_min h_ex (Nat.pred_lt hm_zero) ⟨hm_pred, hle⟩
        exact hex j₀ ⟨hprev, hrm₀⟩
      rw [stepIndicatorVec, hfilter, Finset.sum_empty]
  rw [setIntegral_congr_fun measurableSet_Ioi (fun r hr ↦ congrArg τ.charExponent (hvec r hr))]
  dsimp only [J]
  rw [setIntegral_Ioi_charExponent_sum_indicator_Ioc τ (fun j ↦ (finsetPrevTime I j : ℝ))
    (fun j ↦ (finsetTime I j : ℝ))
    (fun j ↦ ⟨NNReal.coe_nonneg _, NNReal.coe_le_coe.mpr (finsetPrevTime_le_finsetTime I j)⟩)
    hJ_disj w]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← NNReal.coe_sub (finsetPrevTime_le_finsetTime I j)]
  rfl

private lemma isProjectiveMeasureFamily_pi_finsetCumSum {d : ℕ} (τ : BallLevyTriplet d) :
    IsProjectiveMeasureFamily (α := fun _ : ℝ≥0 ↦ Euc d) fun I : Finset ℝ≥0 ↦
      (Measure.pi fun j : Fin I.card ↦
        levyKhintchineSemigroup τ.toLevyTriplet (finsetTimeStep I j)).map
        (finsetCumSumCLM d I) := by
  classical
  intro I J hJI
  let restrictCLM : (I → Euc d) →L[ℝ] (J → Euc d) :=
    ContinuousLinearMap.pi fun j : J ↦ ContinuousLinearMap.proj ⟨j.1, hJI j.2⟩
  change _ = ((Measure.pi fun j : Fin I.card ↦
    levyKhintchineSemigroup τ.toLevyTriplet (finsetTimeStep I j)).map
    (finsetCumSumCLM d I)).map restrictCLM
  refine (Measure.ext_of_charFunDual (funext fun L ↦ ?_)).symm
  rw [charFunDual_map restrictCLM L, charFunDual_pi_finsetCumSum τ I,
    charFunDual_pi_finsetCumSum τ J]
  congr 2
  refine setIntegral_congr_fun measurableSet_Ioi fun r _ ↦ ?_
  congr 1
  dsimp only [stepIndicatorVec]
  have hz_eq : ∀ i : I,
      dualCoords (L.comp restrictCLM) i =
        if hi : i.1 ∈ J then dualCoords L ⟨i.1, hi⟩ else 0 := fun i ↦ by
    apply (InnerProductSpace.toDual ℝ (Euc d)).injective
    ext u
    rw [dualCoords,
      LinearIsometryEquiv.apply_symm_apply (InnerProductSpace.toDual ℝ (Euc d))]
    change L (restrictCLM (Pi.single i u)) =
      ((InnerProductSpace.toDual ℝ (Euc d))
        (if hi : i.1 ∈ J then dualCoords L ⟨i.1, hi⟩ else 0)) u
    by_cases hi : i.1 ∈ J
    · rw [dite_eq_left hi, dualCoords,
        LinearIsometryEquiv.apply_symm_apply (InnerProductSpace.toDual ℝ (Euc d))]
      change L (restrictCLM (Pi.single i u)) = L (Pi.single ⟨i.1, hi⟩ u)
      congr 1; ext j
      simp only [restrictCLM, ContinuousLinearMap.pi_apply, ContinuousLinearMap.proj_apply]
      by_cases hj : j = ⟨i.1, hi⟩
      · subst hj; simp
      · have hne : (⟨j.1, hJI j.2⟩ : I) ≠ i := fun h ↦
          hj (Subtype.ext (Subtype.mk.inj h))
        simp [Pi.single_eq_of_ne hne, Pi.single_eq_of_ne hj]
    · rw [dite_eq_right hi, map_zero, zero_apply]
      have hzero : restrictCLM (Pi.single i u) = 0 := by
        ext j
        have hne : (⟨j.1, hJI j.2⟩ : I) ≠ i := fun h ↦
          hi (by rw [← congrArg Subtype.val h]; exact j.2)
        simp [restrictCLM, Pi.single_eq_of_ne hne]
      rw [hzero, map_zero]
  simp_rw [hz_eq]
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ.filter fun i : I ↦ r ≤ (i.1 : ℝ))
    (fun i : I ↦ i.1 ∈ J)]
  have hzero_sum : (∑ x ∈ (Finset.univ.filter fun i : I ↦ r ≤ (i.1 : ℝ)).filter
      (fun i : I ↦ ¬ i.1 ∈ J),
      if hi : x.1 ∈ J then dualCoords L ⟨x.1, hi⟩ else 0) = 0 :=
    Finset.sum_eq_zero fun x hx ↦ dite_eq_right (Finset.mem_filter.mp hx).2
  rw [hzero_sum, add_zero]
  refine Finset.sum_bij (fun i hi ↦ ⟨i.1, (Finset.mem_filter.mp hi).2⟩)
    (fun i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).2⟩)
    (fun _ _ _ _ h ↦ Subtype.ext (Subtype.mk.inj h))
    (fun j hj ↦ ⟨⟨j.1, hJI j.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (Finset.mem_filter.mp hj).2⟩, j.2⟩, rfl⟩)
    (fun i hi ↦ dite_eq_left (Finset.mem_filter.mp hi).2)

/-! ### Path-space probability measure and converse Lévy–Khintchine theorem -/

/-- Canonical probability measure on `ℝ≥0 → EuclideanSpace ℝ (Fin d)` associated with a unit-ball
Lévy triplet `τ : BallLevyTriplet d`, constructed via Kolmogorov's projective extension theorem
(`MeasureTheory.projectiveLimitExtension`) from `levyKhintchineSemigroup τ.toLevyTriplet`. -/
def levyTripletProcessMeasure {d : ℕ} (τ : BallLevyTriplet d) :
    Measure (ℝ≥0 → EuclideanSpace ℝ (Fin d)) :=
  MeasureTheory.projectiveLimitExtension (α := fun _ : ℝ≥0 ↦ EuclideanSpace ℝ (Fin d))
    (fun I : Finset ℝ≥0 ↦ (Measure.pi fun j : Fin I.card ↦
      levyKhintchineSemigroup τ.toLevyTriplet (finsetTimeStep I j)).map
      (finsetCumSumCLM d I))
    (isProjectiveMeasureFamily_pi_finsetCumSum τ)

/-- `levyTripletProcessMeasure τ` is a probability measure on `ℝ≥0 → EuclideanSpace ℝ (Fin d)`. -/
instance instIsProbabilityMeasureLevyTripletProcessMeasure {d : ℕ} (τ : BallLevyTriplet d) :
    IsProbabilityMeasure (levyTripletProcessMeasure τ) :=
  MeasureTheory.instIsProbabilityMeasureProjectiveLimit
    (α := fun _ : ℝ≥0 ↦ EuclideanSpace ℝ (Fin d)) _
    (isProjectiveMeasureFamily_pi_finsetCumSum τ)

private lemma map_restrict_levyTripletProcessMeasure {d : ℕ} (τ : BallLevyTriplet d)
    (I : Finset ℝ≥0) :
    (levyTripletProcessMeasure τ).map I.restrict =
      (Measure.pi fun j : Fin I.card ↦
        levyKhintchineSemigroup τ.toLevyTriplet (finsetTimeStep I j)).map
        (finsetCumSumCLM d I) :=
  MeasureTheory.map_restrict_projectiveLimit
    (α := fun _ : ℝ≥0 ↦ EuclideanSpace ℝ (Fin d)) _
    (isProjectiveMeasureFamily_pi_finsetCumSum τ) I

private def coordDual {d : ℕ} (I : Finset ℝ≥0) (z : I → EuclideanSpace ℝ (Fin d)) :
    StrongDual ℝ (I → EuclideanSpace ℝ (Fin d)) :=
  ∑ i : I, (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) (z i)).comp
    (ContinuousLinearMap.proj i)

private lemma charFunDual_map_restrict_coordDual {d : ℕ}
    (τ : BallLevyTriplet d) (I : Finset ℝ≥0) (z : I → EuclideanSpace ℝ (Fin d)) :
    charFunDual ((levyTripletProcessMeasure τ).map I.restrict) (coordDual I z) =
      Complex.exp (- ∫ r in Set.Ioi (0 : ℝ), τ.charExponent (stepIndicatorVec d I z r)) := by
  have hcomp : dualCoords (coordDual I z) = z := by
    ext i k
    have hinj : (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)))
        (dualCoords (coordDual I z) i) =
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))) (z i) := by
      ext u
      rw [dualCoords,
        LinearIsometryEquiv.apply_symm_apply
          (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))),
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.single_apply, coordDual,
        FunLike.coe_sum, Finset.sum_apply, Finset.sum_eq_single i]
      · simp
      · intro i' _ hii'; simp [Pi.single_eq_of_ne hii']
      · intro hi; exact False.elim (hi (Finset.mem_univ i))
    exact congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v k)
      ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).injective hinj)
  rw [map_restrict_levyTripletProcessMeasure, charFunDual_pi_finsetCumSum, hcomp]

private lemma sum_image_filter {n : ℕ} {M : Type*} [AddCommMonoid M]
    (u : Fin (n + 1) → ℝ≥0) (f : Fin n → Fin (n + 1)) (g : Fin n → M) :
    let I : Finset ℝ≥0 := Finset.univ.image u
    (∑ x : I, ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ u (f i) = x.1), g i) =
      ∑ i : Fin n, g i := by
  intro I
  simp_rw [Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_eq_single ⟨u (f i), Finset.mem_image_of_mem u (Finset.mem_univ _)⟩]
  · simp
  · intro x _ hx; rw [ite_eq_right (fun h ↦ absurd (Subtype.ext h.symm) hx)]
  · intro h; exact False.elim (h (Finset.mem_univ _))

private lemma integral_cexp_inner_sub_levyTripletProcessMeasure {d : ℕ} (τ : BallLevyTriplet d)
    {n : ℕ} (u : Fin (n + 1) → ℝ≥0) (hu : Monotone u)
    (v : Fin n → EuclideanSpace ℝ (Fin d)) :
    ∫ ω : ℝ≥0 → EuclideanSpace ℝ (Fin d),
      Complex.exp ((∑ i : Fin n, ⟪v i, ω (u i.succ) - ω (u i.castSucc)⟫ : ℝ) * Complex.I)
      ∂(levyTripletProcessMeasure τ) =
      ∏ i : Fin n, Complex.exp (-(((u i.succ - u i.castSucc : ℝ≥0) : ℝ) : ℂ) *
        τ.charExponent (v i)) := by
  let I : Finset ℝ≥0 := Finset.univ.image u
  let z : I → EuclideanSpace ℝ (Fin d) := fun x ↦
    (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ u i.succ = x.1), v i) -
      (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ u i.castSucc = x.1), v i)
  have hsum_eq : ∀ ω : ℝ≥0 → EuclideanSpace ℝ (Fin d),
      (∑ x : I, ⟪z x, ω x.1⟫) = ∑ i : Fin n, ⟪v i, ω (u i.succ) - ω (u i.castSucc)⟫ := fun ω ↦ by
    have hsub : ∀ x : I, ⟪z x, ω x.1⟫ =
        (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ u i.succ = x.1), ⟪v i, ω (u i.succ)⟫) -
          (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ u i.castSucc = x.1),
            ⟪v i, ω (u i.castSucc)⟫) := fun x ↦ by
      rw [inner_sub_left, sum_inner, sum_inner]
      congr 1 <;> refine Finset.sum_congr rfl fun i hi ↦ by rw [(Finset.mem_filter.mp hi).2]
    rw [Finset.sum_congr rfl fun x _ ↦ hsub x, Finset.sum_sub_distrib, sum_image_filter u Fin.succ,
      sum_image_filter u Fin.castSucc, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ (inner_sub_right _ _ _).symm
  have hcd := charFunDual_map_restrict_coordDual τ I z
  have hcd_lhs : charFunDual ((levyTripletProcessMeasure τ).map I.restrict) (coordDual I z) =
      ∫ ω : ℝ≥0 → EuclideanSpace ℝ (Fin d),
        Complex.exp ((∑ i : Fin n, ⟪v i, ω (u i.succ) - ω (u i.castSucc)⟫ : ℝ) * Complex.I)
        ∂(levyTripletProcessMeasure τ) := by
    rw [charFunDual_apply, integral_map (Finset.measurable_restrict I).aemeasurable (by fun_prop)]
    refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
    have hsum : coordDual I z (I.restrict ω) = ∑ x : I, ⟪z x, ω x.1⟫ := by
      rw [coordDual, FunLike.coe_sum, Finset.sum_apply]; rfl
    simp only [hsum, hsum_eq ω]
  let J : Fin n → Set ℝ := fun i ↦ Set.Ioc (u i.castSucc : ℝ) (u i.succ : ℝ)
  have hJ_disj : Pairwise (Disjoint on J) := fun i j hij ↦ by
    rcases lt_or_gt_of_ne hij with hlt | hlt
    · exact Set.Ioc_disjoint_Ioc_of_le (NNReal.coe_le_coe.mpr
        (hu (Fin.succ_le_castSucc_iff.mpr hlt)))
    · exact (Set.Ioc_disjoint_Ioc_of_le (NNReal.coe_le_coe.mpr
        (hu (Fin.succ_le_castSucc_iff.mpr hlt)))).symm
  have hvec : ∀ r : ℝ,
      stepIndicatorVec d I z r = ∑ i : Fin n, (J i).indicator (fun _ ↦ v i) r := fun r ↦ by
    dsimp only [stepIndicatorVec, z]
    rw [Finset.sum_filter]
    have hite_sub : ∀ x : I,
        (if r ≤ (x.1 : ℝ) then
          (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ u i.succ = x.1), v i) -
            (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ u i.castSucc = x.1), v i) else 0) =
        (if r ≤ (x.1 : ℝ) then ∑ i : Fin n, if u i.succ = x.1 then v i else 0 else 0) -
          (if r ≤ (x.1 : ℝ) then
            ∑ i : Fin n, if u i.castSucc = x.1 then v i else 0 else 0) :=
      fun x ↦ by split_ifs <;> simp [Finset.sum_filter]
    rw [Finset.sum_congr rfl fun x _ ↦ hite_sub x, Finset.sum_sub_distrib]
    have hswap : ∀ f : Fin n → Fin (n + 1),
        (∑ x : I, if r ≤ (x.1 : ℝ) then
          ∑ i : Fin n, if u (f i) = x.1 then v i else 0 else 0) =
          ∑ i : Fin n, if r ≤ (u (f i) : ℝ) then v i else 0 := fun f ↦ by
      have hsplit : ∀ x : I, (if r ≤ (x.1 : ℝ) then
          ∑ i : Fin n, if u (f i) = x.1 then v i else 0 else 0) =
          ∑ i : Fin n, if r ≤ (x.1 : ℝ) then
            if u (f i) = x.1 then v i else 0 else 0 := fun x ↦ by split_ifs <;> simp
      simp_rw [hsplit]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have h1 : ∀ x : I, (if r ≤ (x.1 : ℝ) then if u (f i) = x.1 then v i else 0 else 0) =
          if x = ⟨u (f i), Finset.mem_image_of_mem u (Finset.mem_univ _)⟩ then
            (if r ≤ (u (f i) : ℝ) then v i else 0) else 0 := fun x ↦ by
        by_cases hx : x = ⟨u (f i), Finset.mem_image_of_mem u (Finset.mem_univ _)⟩
        · subst hx; simp
        · have hne : u (f i) ≠ x.1 := fun h ↦ hx (Subtype.ext h.symm)
          simp [hx, hne]
      simp [h1]
    rw [hswap Fin.succ, hswap Fin.castSucc, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hle : (u i.castSucc : ℝ) ≤ (u i.succ : ℝ) :=
      NNReal.coe_le_coe.mpr (hu i.castSucc_le_succ)
    by_cases h1' : r ≤ (u i.succ : ℝ)
    · by_cases h2' : r ≤ (u i.castSucc : ℝ)
      · simp [h1', h2', show r ∉ J i from fun h ↦ not_lt.mpr h2' h.1]
      · simp [h1', h2', show r ∈ J i from ⟨lt_of_not_ge h2', h1'⟩]
    · have h2' : ¬ r ≤ (u i.castSucc : ℝ) := fun h ↦ h1' (h.trans hle)
      simp [h1', h2', show r ∉ J i from fun h ↦ h1' h.2]
  rw [← hcd_lhs, hcd, setIntegral_congr_fun measurableSet_Ioi
    (fun r _ ↦ congrArg τ.charExponent (hvec r))]
  dsimp only [J]
  rw [setIntegral_Ioi_charExponent_sum_indicator_Ioc τ (fun i ↦ (u i.castSucc : ℝ))
    (fun i ↦ (u i.succ : ℝ))
    (fun i ↦ ⟨NNReal.coe_nonneg _, NNReal.coe_le_coe.mpr (hu i.castSucc_le_succ)⟩)
    hJ_disj v, ← Finset.sum_neg_distrib, Complex.exp_sum]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [NNReal.coe_sub (hu i.castSucc_le_succ), neg_mul]

/-- Increment distribution of `levyTripletProcessMeasure τ` over `s ≤ t`. -/
theorem map_sub_levyTripletProcessMeasure {d : ℕ} (τ : BallLevyTriplet d)
    {s t : ℝ≥0} (hst : s ≤ t) :
    (levyTripletProcessMeasure τ).map (fun ω : ℝ≥0 → EuclideanSpace ℝ (Fin d) ↦ ω t - ω s) =
      levyKhintchineSemigroup τ.toLevyTriplet (t - s) := by
  refine Measure.ext_of_charFun (funext fun z ↦ ?_)
  let u : Fin 2 → ℝ≥0 := ![s, t]
  have hu : Monotone u := fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all [u]
  have hint := integral_cexp_inner_sub_levyTripletProcessMeasure τ u hu (fun _ ↦ z)
  have hm : Measurable (fun ω : ℝ≥0 → EuclideanSpace ℝ (Fin d) ↦ ω t - ω s) :=
    (measurable_pi_apply t).sub (measurable_pi_apply s)
  rw [charFun_apply, integral_map hm.aemeasurable (by fun_prop),
    charFun_levyKhintchineSemigroup, BallLevyTriplet.levyKhintchineExponent_toLevyTriplet]
  have hlhs : (∫ a : ℝ≥0 → EuclideanSpace ℝ (Fin d),
      Complex.exp ((⟪a t - a s, z⟫ : ℝ) * Complex.I) ∂(levyTripletProcessMeasure τ)) =
      ∫ ω : ℝ≥0 → EuclideanSpace ℝ (Fin d), Complex.exp ((∑ i : Fin 1,
        ⟪(fun _ : Fin 1 ↦ z) i, ω (u i.succ) - ω (u i.castSucc)⟫ : ℝ) * Complex.I)
        ∂(levyTripletProcessMeasure τ) :=
    integral_congr_ae (ae_of_all _ fun ω ↦ by simp [u, real_inner_comm])
  rw [hlhs, hint]
  simp [u, neg_mul, mul_neg]

/-- Time-$0$ marginal of `levyTripletProcessMeasure τ` equals `Measure.dirac 0`. -/
@[simp]
theorem map_zero_levyTripletProcessMeasure {d : ℕ} (τ : BallLevyTriplet d) :
    (levyTripletProcessMeasure τ).map
      (fun ω : ℝ≥0 → EuclideanSpace ℝ (Fin d) ↦ ω 0) = Measure.dirac 0 := by
  refine Measure.ext_of_charFun (funext fun z ↦ ?_)
  let I : Finset ℝ≥0 := {0}
  have hcd := charFunDual_map_restrict_coordDual τ I (fun _ ↦ z)
  have hcd_lhs : charFunDual ((levyTripletProcessMeasure τ).map I.restrict)
      (coordDual I (fun _ ↦ z)) =
      charFun ((levyTripletProcessMeasure τ).map
        (fun ω : ℝ≥0 → EuclideanSpace ℝ (Fin d) ↦ ω 0)) z := by
    rw [charFunDual_apply, charFun_apply,
      integral_map (Finset.measurable_restrict I).aemeasurable (by fun_prop),
      integral_map (measurable_pi_apply 0).aemeasurable (by fun_prop)]
    refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
    have hsum : coordDual I (fun _ ↦ z) (I.restrict ω) = ⟪ω 0, z⟫ := by
      rw [coordDual, FunLike.coe_sum, Finset.sum_apply,
        Finset.sum_eq_single ⟨0, Finset.mem_singleton_self 0⟩]
      · simp [real_inner_comm]
      · intro i _ hi; exact False.elim (hi (Subtype.ext (Finset.mem_singleton.mp i.2)))
      · intro h; exact False.elim (h (Finset.mem_univ _))
    simp only [hsum]
  have hstep : ∀ s ∈ Set.Ioi (0 : ℝ),
      τ.charExponent (stepIndicatorVec d I (fun _ ↦ z) s) = 0 := fun s hs ↦ by
    have hfilter : Finset.univ.filter (fun i : I ↦ s ≤ (i.1 : ℝ)) = ∅ := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
        not_le]
      rw [Finset.mem_singleton.mp i.2]; exact hs.out
    rw [stepIndicatorVec, hfilter, Finset.sum_empty, BallLevyTriplet.charExponent_zero]
  rw [← hcd_lhs, hcd, setIntegral_congr_fun measurableSet_Ioi hstep, integral_zero, neg_zero,
    Complex.exp_zero, charFun_dirac]
  simp

/-- Time-$r$ marginal of `levyTripletProcessMeasure τ` equals
`levyKhintchineSemigroup τ.toLevyTriplet r`. -/
theorem map_eval_levyTripletProcessMeasure {d : ℕ} (τ : BallLevyTriplet d) (r : ℝ≥0) :
    (levyTripletProcessMeasure τ).map (fun ω : ℝ≥0 → EuclideanSpace ℝ (Fin d) ↦ ω r) =
      levyKhintchineSemigroup τ.toLevyTriplet r := by
  have hae0 : ∀ᵐ ω : ℝ≥0 → EuclideanSpace ℝ (Fin d) ∂(levyTripletProcessMeasure τ),
      ω 0 = 0 := by
    rw [ae_iff]
    change (levyTripletProcessMeasure τ)
      ((fun ω : ℝ≥0 → EuclideanSpace ℝ (Fin d) ↦ ω 0) ⁻¹' ({0}ᶜ)) = 0
    rw [← Measure.map_apply (measurable_pi_apply 0) isClosed_singleton.measurableSet.compl,
      map_zero_levyTripletProcessMeasure τ]
    simp
  have hae_sub :
      (fun ω : ℝ≥0 → EuclideanSpace ℝ (Fin d) ↦ ω r - ω 0) =ᵐ[levyTripletProcessMeasure τ]
        fun ω ↦ ω r := by
    filter_upwards [hae0] with ω hω; simp [hω]
  have h0r : (0 : ℝ≥0) ≤ r := bot_le
  rw [← Measure.map_congr hae_sub, map_sub_levyTripletProcessMeasure τ h0r, tsub_zero]

/-- Independent increments of the coordinate process under `levyTripletProcessMeasure τ`. -/
theorem hasIndepIncrements_levyTripletProcessMeasure {d : ℕ} (τ : BallLevyTriplet d) :
    HasIndepIncrements (fun (t : ℝ≥0) (ω : ℝ≥0 → EuclideanSpace ℝ (Fin d)) ↦ ω t)
      (levyTripletProcessMeasure τ) := by
  have hP : IsProbabilityMeasure (levyTripletProcessMeasure τ) := inferInstance
  intro n u hu
  let Y : Fin n → (ℝ≥0 → EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d) :=
    fun i ω ↦ ω (u i.succ) - ω (u i.castSucc)
  have hY_meas : ∀ i : Fin n, AEMeasurable (Y i) (levyTripletProcessMeasure τ) := fun i ↦
    ((measurable_pi_apply (u i.succ)).sub (measurable_pi_apply (u i.castSucc))).aemeasurable
  rw [iIndepFun_iff_charFunDual_pi hY_meas]
  intro L
  let v : Fin n → EuclideanSpace ℝ (Fin d) := dualCoords L
  have hmY : Measurable (fun ω : ℝ≥0 → EuclideanSpace ℝ (Fin d) ↦
      fun i : Fin n ↦ ω (u i.succ) - ω (u i.castSucc)) :=
    Measurable.of_eval fun i ↦ (measurable_pi_apply _).sub (measurable_pi_apply _)
  rw [charFunDual_apply, integral_map hmY.aemeasurable (by fun_prop)]
  have hcongr : (fun ω : ℝ≥0 → EuclideanSpace ℝ (Fin d) ↦
      Complex.exp ((L fun i : Fin n ↦ ω (u i.succ) - ω (u i.castSucc) : ℝ) * Complex.I)) =
      fun ω ↦ Complex.exp ((∑ i : Fin n, ⟪v i, ω (u i.succ) - ω (u i.castSucc)⟫ : ℝ) *
        Complex.I) := by
    ext ω; rw [dual_apply_eq_sum_inner L]
  rw [hcongr, integral_cexp_inner_sub_levyTripletProcessMeasure τ u hu v]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hv : (InnerProductSpace.toDual ℝ (Euc d)) (v i) =
      L.comp (ContinuousLinearMap.single ℝ (fun _ : Fin n ↦ Euc d) i) :=
    (InnerProductSpace.toDual ℝ (Euc d)).apply_symm_apply _
  have hchar_i : charFunDual ((levyTripletProcessMeasure τ).map
      (fun ω : ℝ≥0 → EuclideanSpace ℝ (Fin d) ↦ ω (u i.succ) - ω (u i.castSucc)))
      (L.comp (ContinuousLinearMap.single ℝ (fun _ : Fin n ↦ Euc d) i)) =
      Complex.exp (-(((u i.succ - u i.castSucc : ℝ≥0) : ℝ) : ℂ) *
        τ.charExponent (v i)) := by
    rw [← hv, ← charFun_toDual_symm_eq_charFunDual, LinearIsometryEquiv.symm_apply_apply,
      map_sub_levyTripletProcessMeasure τ (hu i.castSucc_le_succ),
      charFun_levyKhintchineSemigroup, BallLevyTriplet.levyKhintchineExponent_toLevyTriplet,
      mul_neg, neg_mul]
  exact hchar_i.symm

/-- **Lévy–Khintchine Representation Theorem (converse direction)**: for every
`τ : BallLevyTriplet d`, the coordinate process
`fun (t : ℝ) (ω : ℝ≥0 → EuclideanSpace ℝ (Fin d)) ↦ ω (Real.toNNReal t)` under
`levyTripletProcessMeasure τ` is a Lévy process in probability. -/
theorem isLevyProcessInProb_levyTripletProcess {d : ℕ} (τ : BallLevyTriplet d) :
    IsLevyProcessInProb (levyTripletProcessMeasure τ)
      (fun (t : ℝ) (ω : ℝ≥0 → EuclideanSpace ℝ (Fin d)) ↦ ω (Real.toNNReal t)) := by
  let P := levyTripletProcessMeasure τ
  let X : ℝ → (ℝ≥0 → EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d) :=
    fun t ω ↦ ω (Real.toNNReal t)
  have hP : IsProbabilityMeasure P := inferInstance
  refine ⟨hP, fun t _ ↦ measurable_pi_apply (Real.toNNReal t), ?_, ?_, ?_, ?_⟩
  · have hpre : {ω : ℝ≥0 → EuclideanSpace ℝ (Fin d) | ¬ X 0 ω = 0} =
        (fun ω : ℝ≥0 → EuclideanSpace ℝ (Fin d) ↦ ω 0) ⁻¹' ({0}ᶜ) := by ext ω; simp [X]
    rw [ae_iff, hpre,
      ← Measure.map_apply (measurable_pi_apply 0) isClosed_singleton.measurableSet.compl,
      map_zero_levyTripletProcessMeasure τ]
    simp
  · simpa [X, Real.toNNReal_coe] using hasIndepIncrements_levyTripletProcessMeasure τ
  · intro s t hs hst
    let s₀ : ℝ≥0 := Real.toNNReal s; let t₀ : ℝ≥0 := Real.toNNReal t
    have hst₀ : s₀ ≤ t₀ := Real.toNNReal_le_toNNReal hst
    have hsub₀ : Real.toNNReal (t - s) = t₀ - s₀ := NNReal.eq <| by
      rw [Real.coe_toNNReal _ (sub_nonneg.mpr hst), NNReal.coe_sub hst₀,
        Real.coe_toNNReal s hs, Real.coe_toNNReal t (hs.trans hst)]
    change P.map (fun ω ↦ ω t₀ - ω s₀) = P.map (fun ω ↦ ω (Real.toNNReal (t - s)))
    rw [hsub₀, map_sub_levyTripletProcessMeasure τ hst₀, map_eval_levyTripletProcessMeasure τ]
  · intro t ht ε hε
    have hcont0 : Tendsto (fun r : ℝ≥0 ↦ levyKhintchineSemigroup τ.toLevyTriplet r
        {x : EuclideanSpace ℝ (Fin d) | ε < ‖x‖}) (𝓝 (0 : ℝ≥0)) (𝓝 0) := by
      rw [tendsto_iff_seq_tendsto]
      intro r hr
      let μseq : ℕ → ProbabilityMeasure (EuclideanSpace ℝ (Fin d)) := fun n ↦
        ⟨levyKhintchineSemigroup τ.toLevyTriplet (r n), inferInstance⟩
      let μ₀ : ProbabilityMeasure (EuclideanSpace ℝ (Fin d)) := ⟨Measure.dirac 0, inferInstance⟩
      have hchar : ∀ u : EuclideanSpace ℝ (Fin d),
          Tendsto (fun n ↦ charFun (μseq n) u) atTop (𝓝 (charFun μ₀ u)) := fun u ↦ by
        dsimp only [μseq, μ₀]
        simp_rw [ProbabilityMeasure.coe_mk, charFun_levyKhintchineSemigroup,
          BallLevyTriplet.levyKhintchineExponent_toLevyTriplet, charFun_dirac,
          inner_zero_left, Complex.ofReal_zero, zero_mul, Complex.exp_zero]
        have hr' : Tendsto (fun n ↦ (((r n : ℝ) : ℂ))) atTop (𝓝 0) :=
          (Complex.continuous_ofReal.comp NNReal.continuous_coe).continuousAt.tendsto.comp hr
        have hexp :=
          Complex.continuous_exp.continuousAt.tendsto.comp (hr'.mul_const (-τ.charExponent u))
        simpa [Function.comp_def] using hexp
      have hF : IsClosed {x : EuclideanSpace ℝ (Fin d) | ε ≤ ‖x‖} :=
        isClosed_le continuous_const continuous_norm
      have hlimsup := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto
        (ProbabilityMeasure.tendsto_of_tendsto_charFun hchar) hF
      have hdirac0 : (μ₀ : Measure (EuclideanSpace ℝ (Fin d)))
          {x : EuclideanSpace ℝ (Fin d) | ε ≤ ‖x‖} = 0 := by
        change (Measure.dirac (0 : EuclideanSpace ℝ (Fin d)))
          {x : EuclideanSpace ℝ (Fin d) | ε ≤ ‖x‖} = 0
        rw [Measure.dirac_apply' _ hF.measurableSet]; simp [not_le.mpr hε]
      rw [hdirac0] at hlimsup
      refine tendsto_of_le_liminf_of_limsup_le (le_liminf_of_le (by isBoundedDefault)
        (.of_forall fun _ ↦ zero_le)) ?_
      exact (limsup_le_limsup (.of_forall fun n ↦ measure_mono fun x hx ↦
        (hx : ε < ‖x‖).le) (by isBoundedDefault) (by isBoundedDefault)).trans hlimsup
    have hdist_tend : Tendsto (fun s : ℝ ↦ nndist (Real.toNNReal s) (Real.toNNReal t))
        (𝓝 t) (𝓝 0) :=
      nndist_self (Real.toNNReal t) ▸
        (continuous_real_toNNReal.nndist continuous_const).continuousAt.tendsto
    have heq_meas : ∀ s : ℝ,
        P {ω | ε < ‖X s ω - X t ω‖} =
          levyKhintchineSemigroup τ.toLevyTriplet
            (nndist (Real.toNNReal s) (Real.toNNReal t))
            {x : EuclideanSpace ℝ (Fin d) | ε < ‖x‖} := fun s ↦ by
      have hopen : MeasurableSet {x : EuclideanSpace ℝ (Fin d) | ε < ‖x‖} :=
        (isOpen_lt continuous_const continuous_norm).measurableSet
      let a : ℝ≥0 := min (Real.toNNReal s) (Real.toNNReal t)
      let b : ℝ≥0 := max (Real.toNNReal s) (Real.toNNReal t)
      have hab : a ≤ b := min_le_max
      have hnd : nndist (Real.toNNReal s) (Real.toNNReal t) = b - a := NNReal.eq <| by
        rcases le_total (Real.toNNReal s) (Real.toNNReal t) with h | h
        · have ha : a = Real.toNNReal s := min_eq_left h
          have hb : b = Real.toNNReal t := max_eq_right h
          rw [ha, hb, coe_nndist, NNReal.dist_eq, NNReal.coe_sub h,
            abs_of_nonpos (sub_nonpos.mpr (NNReal.coe_le_coe.mpr h)), neg_sub]
        · have ha : a = Real.toNNReal t := min_eq_right h
          have hb : b = Real.toNNReal s := max_eq_left h
          rw [ha, hb, coe_nndist, NNReal.dist_eq, NNReal.coe_sub h,
            abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr h))]
      have hset : {ω : ℝ≥0 → EuclideanSpace ℝ (Fin d) | ε < ‖X s ω - X t ω‖} =
          (fun ω : ℝ≥0 → EuclideanSpace ℝ (Fin d) ↦ ω b - ω a) ⁻¹'
            {x : EuclideanSpace ℝ (Fin d) | ε < ‖x‖} := by
        ext ω
        rcases le_total (Real.toNNReal s) (Real.toNNReal t) with h | h
        · have ha : a = Real.toNNReal s := min_eq_left h
          have hb : b = Real.toNNReal t := max_eq_right h
          simp [X, ha, hb, norm_sub_rev]
        · have ha : a = Real.toNNReal t := min_eq_right h
          have hb : b = Real.toNNReal s := max_eq_left h
          simp [X, ha, hb]
      let f : (ℝ≥0 → EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d) := fun ω ↦ ω b - ω a
      have hf : Measurable f := (measurable_pi_apply b).sub (measurable_pi_apply a)
      rw [hset, ← Measure.map_apply hf hopen, hnd, map_sub_levyTripletProcessMeasure τ hab]
    exact ((hcont0.comp hdist_tend).mono_left nhdsWithin_le_nhds).congr fun s ↦
      (heq_meas s).symm

/-- The coordinate process under `levyTripletProcessMeasure τ` has characteristic exponent
`τ.charExponent`. -/
@[simp, grind =]
theorem levyCharExponent_levyTripletProcess {d : ℕ} (τ : BallLevyTriplet d) :
    levyCharExponent (levyTripletProcessMeasure τ)
      (fun (t : ℝ) (ω : ℝ≥0 → EuclideanSpace ℝ (Fin d)) ↦ ω (Real.toNNReal t)) =
    τ.charExponent := by
  refine (isLevyProcessInProb_levyTripletProcess τ).levyCharExponent_eq_of_charFun
    fun t ht z ↦ ?_
  rw [← charFun_map_eq_integral_inner (measurable_pi_apply (Real.toNNReal t)) z,
    map_eval_levyTripletProcessMeasure τ, charFun_levyKhintchineSemigroup,
    BallLevyTriplet.levyKhintchineExponent_toLevyTriplet, Real.coe_toNNReal t ht, mul_neg,
    neg_mul]

/-! ### Concrete Gaussian and Poisson path-space process witnesses -/

/-- Canonical $d$-dimensional Brownian/Gaussian Lévy process in probability with characteristic
exponent $z \mapsto \frac{1}{2}\|z\|^2$. -/
theorem isLevyProcessInProb_stdGaussianProcess (d : ℕ) :
    let P := levyTripletProcessMeasure (BallLevyTriplet.stdGaussian d)
    let X : ℝ → (ℝ≥0 → EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d) :=
      fun t ω ↦ ω (Real.toNNReal t)
    IsLevyProcessInProb P X ∧
      ∀ z, levyCharExponent P X z = (((1 / 2 : ℝ) * ‖z‖ ^ 2 : ℝ) : ℂ) :=
  ⟨isLevyProcessInProb_levyTripletProcess _, fun z ↦ by
    rw [levyCharExponent_levyTripletProcess, BallLevyTriplet.charExponent_stdGaussian]⟩

/-- Canonical $d$-dimensional (`d ≥ 1`) unit-rate Poisson Lévy process in probability with
characteristic exponent $z \mapsto 1 - e^{i z_0}$. -/
theorem isLevyProcessInProb_poissonProcess (d : ℕ) [NeZero d] :
    let P := levyTripletProcessMeasure (BallLevyTriplet.poisson d)
    let X : ℝ → (ℝ≥0 → EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d) :=
      fun t ω ↦ ω (Real.toNNReal t)
    IsLevyProcessInProb P X ∧
      ∀ z, levyCharExponent P X z = 1 - Complex.exp (Complex.I * (z ⟨0, NeZero.pos d⟩ : ℂ)) :=
  ⟨isLevyProcessInProb_levyTripletProcess _, fun z ↦ by
    rw [levyCharExponent_levyTripletProcess, BallLevyTriplet.charExponent_poisson]⟩

end ProbabilityTheory

end
end
