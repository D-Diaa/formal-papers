module

public import PaperLib.InformationTheory.Entropy.Shannon
public import PaperLib.InformationTheory.Renyi.ChernoffInformation
public import PaperLib.InformationTheory.Renyi.ChernoffTiltedMinimax
public import PaperLib.Probability.LargeDeviations.Sanov
public import PaperLib.Probability.ProbabilityMassFunction.Basic

import PaperLib.InformationTheory.KullbackLeibler.JointConvexity
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Multi-Hypothesis Second-Minimum KL Divergence and Empirical-Type Convergence

Order-statistic Kullback–Leibler divergences `firstMinKLDiv` and `secondMinKLDiv` relative to a
finite family of full-support distributions $Q : X \to \mathrm{PMF}(Y)$, continuity on the simplex,
Wu et al. (2024) Lemma 4 minimax identity
$\inf_{P \in \mathrm{PMF}(Y)} D_2(P; Q) = \min_{x \ne x'} C(Q_x \Vert Q_{x'})$, convergence of the
empirical-type and narrowed-grid infima to the minimum Chernoff information with $o((m+1)^{-1/2})$
rate bound, and a non-vacuous three-hypothesis witness.

## Main declarations

* `InformationTheory.firstMinKLDiv`, `InformationTheory.firstMinKLDiv_def`,
  `InformationTheory.secondMinKLDiv`, `InformationTheory.secondMinKLDiv_def`,
  `InformationTheory.firstMinKLDiv_le_secondMinKLDiv`,
  `InformationTheory.discreteKLDiv_of_ne_le_secondMinKLDiv`.
* `InformationTheory.continuousOn_secondMinKLDiv`,
  `InformationTheory.iInf_secondMinKLDiv_eq_min_pmfChernoffInfo`.
* `InformationTheory.tendsto_iInf_secondMinKLDiv_empiricalTypes`,
  `InformationTheory.eventually_abs_iInf_secondMinKLDiv_sub_le_mul_inv_sqrt`,
  `InformationTheory.tendsto_iInf_secondMinKLDiv_narrowed_empiricalTypes`.
* `InformationTheory.exists_fin_three_secondMinKLDiv_witness`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set TauCeti.Probability Topology
open scoped BigOperators ENNReal NNReal

namespace InformationTheory

/-! ### Multi-hypothesis second-minimum KL divergence and empirical-type convergence -/

section MultiHypothesis

variable {X Y : Type*}

/-- **First minimum Kullback–Leibler divergence** $D_1(P; Q) = \min_{x \in X} D_{\mathrm{KL}}(P
\Vert Q_x)$ of a `PMF Y` relative to a family $Q : X \to \mathrm{PMF}(Y)$ on a nonempty finite
hypothesis space $X$. -/
noncomputable def firstMinKLDiv [Fintype X] [Nonempty X] [Fintype Y]
    (Q : X → PMF Y) (P : PMF Y) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty fun x : X ↦ discreteKLDiv P.toProbDist (Q x).toProbDist

/-- Definitional unfolding of `firstMinKLDiv`. -/
theorem firstMinKLDiv_def [Fintype X] [Nonempty X] [Fintype Y]
    (Q : X → PMF Y) (P : PMF Y) :
    firstMinKLDiv Q P =
      Finset.univ.inf' Finset.univ_nonempty
        fun x : X ↦ discreteKLDiv P.toProbDist (Q x).toProbDist := by
  unfold firstMinKLDiv; rfl

private lemma offDiag_univ_nonempty [Fintype X] [Nontrivial X] :
    (Finset.univ : Finset X).offDiag.Nonempty := by
  obtain ⟨x₁, x₂, hne⟩ := exists_pair_ne X
  exact ⟨(x₁, x₂), Finset.mem_offDiag.2 ⟨Finset.mem_univ _, Finset.mem_univ _, hne⟩⟩

/-- **Second minimum Kullback–Leibler divergence**
$D_2(P; Q) = \min_{x \ne x'} \max(D_{\mathrm{KL}}(P \Vert Q_x), D_{\mathrm{KL}}(P \Vert Q_{x'}))$
across pairs of distinct hypotheses $x \ne x'$ in $X$. -/
noncomputable def secondMinKLDiv [Fintype X] [Nontrivial X] [Fintype Y]
    (Q : X → PMF Y) (P : PMF Y) : ℝ :=
  let _ := Classical.decEq X
  Finset.univ.offDiag.inf'
    ((exists_pair_ne X).elim fun x₁ ⟨x₂, hne⟩ ↦
      ⟨(x₁, x₂), Finset.mem_offDiag.2 ⟨Finset.mem_univ _, Finset.mem_univ _, hne⟩⟩)
    fun p : X × X ↦
      max (discreteKLDiv P.toProbDist (Q p.1).toProbDist)
        (discreteKLDiv P.toProbDist (Q p.2).toProbDist)

/-- Definitional unfolding of `secondMinKLDiv`. -/
theorem secondMinKLDiv_def [Fintype X] [Nontrivial X] [Fintype Y]
    (Q : X → PMF Y) (P : PMF Y) :
    secondMinKLDiv Q P =
      let _ := Classical.decEq X
      Finset.univ.offDiag.inf'
        ((exists_pair_ne X).elim fun x₁ ⟨x₂, hne⟩ ↦
          ⟨(x₁, x₂), Finset.mem_offDiag.2 ⟨Finset.mem_univ _, Finset.mem_univ _, hne⟩⟩)
        fun p : X × X ↦
          max (discreteKLDiv P.toProbDist (Q p.1).toProbDist)
            (discreteKLDiv P.toProbDist (Q p.2).toProbDist) := by
  unfold secondMinKLDiv; rfl

/-- Monotonicity between first and second minimum KL divergences: $D_1(P; Q) \le D_2(P; Q)$. -/
lemma firstMinKLDiv_le_secondMinKLDiv [Fintype X] [Nontrivial X] [Fintype Y]
    (Q : X → PMF Y) (P : PMF Y) :
    firstMinKLDiv Q P ≤ secondMinKLDiv Q P := by
  classical
  rw [firstMinKLDiv_def, secondMinKLDiv_def]
  refine Finset.le_inf' offDiag_univ_nonempty _ fun p _ ↦ ?_
  exact (Finset.inf'_le (f := fun x : X ↦ discreteKLDiv P.toProbDist (Q x).toProbDist)
    (Finset.mem_univ p.1)).trans (le_max_left _ _)

/-- Characterization of `secondMinKLDiv Q P` relative to any minimizer `x₁` of
`x ↦ discreteKLDiv P.toProbDist (Q x).toProbDist`: every other `x ≠ x₁` has divergence at least
`secondMinKLDiv Q P`, and some `x₂ ≠ x₁` attains equality. -/
lemma discreteKLDiv_of_ne_le_secondMinKLDiv [Fintype X] [Nontrivial X] [Fintype Y]
    (Q : X → PMF Y) (P : PMF Y) {x₁ : X}
    (hx₁ : ∀ x : X,
      discreteKLDiv P.toProbDist (Q x₁).toProbDist ≤ discreteKLDiv P.toProbDist (Q x).toProbDist) :
    (∀ x : X, x ≠ x₁ →
      secondMinKLDiv Q P ≤ discreteKLDiv P.toProbDist (Q x).toProbDist) ∧
    (∃ x₂ : X, x₂ ≠ x₁ ∧
      secondMinKLDiv Q P = discreteKLDiv P.toProbDist (Q x₂).toProbDist) := by
  classical
  have hs_ne : (Finset.univ.erase x₁).Nonempty := by
    obtain ⟨x', hx'⟩ := exists_ne x₁
    exact ⟨x', Finset.mem_erase.2 ⟨hx', Finset.mem_univ x'⟩⟩
  obtain ⟨x₂, hx₂_mem, hx₂_min⟩ :=
    Finset.exists_min_image (Finset.univ.erase x₁)
      (fun x : X ↦ discreteKLDiv P.toProbDist (Q x).toProbDist) hs_ne
  have hx₂_ne : x₂ ≠ x₁ := (Finset.mem_erase.1 hx₂_mem).1
  have hsec_eq : secondMinKLDiv Q P = discreteKLDiv P.toProbDist (Q x₂).toProbDist := by
    refine le_antisymm ?_ ?_
    · rw [secondMinKLDiv_def]
      refine (Finset.inf'_le (b := (x₁, x₂)) _ (by simp [hx₂_ne.symm])).trans_eq ?_
      exact max_eq_right (hx₁ x₂)
    · rw [secondMinKLDiv_def]
      refine Finset.le_inf' offDiag_univ_nonempty _ fun p hp ↦ ?_
      rw [Finset.mem_offDiag] at hp
      rcases eq_or_ne p.1 x₁ with rfl | h1
      · exact (hx₂_min p.2 (Finset.mem_erase.2 ⟨hp.2.2.symm, Finset.mem_univ _⟩)).trans
          (le_max_right _ _)
      · exact (hx₂_min p.1 (Finset.mem_erase.2 ⟨h1, Finset.mem_univ _⟩)).trans
          (le_max_left _ _)
  refine ⟨fun x hx ↦ hsec_eq ▸ hx₂_min x (Finset.mem_erase.2 ⟨hx, Finset.mem_univ x⟩),
    x₂, hx₂_ne, hsec_eq⟩

private noncomputable def klSimplex [Fintype Y] (q : PMF Y) (p : Y → ℝ) : ℝ :=
  ∑ y : Y, (p y * Real.log (p y) - p y * Real.log (q y).toReal)

private lemma continuous_klSimplex [Fintype Y] (q : PMF Y) : Continuous (klSimplex q) := by
  classical
  unfold klSimplex
  have hcont_s : ∀ s : Finset Y,
      Continuous (fun p : Y → ℝ ↦
        ∑ y ∈ s, (p y * Real.log (p y) - p y * Real.log (q y).toReal)) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using continuous_const
    | @insert y s hys ih =>
      simp_rw [Finset.sum_insert hys]
      exact ((Real.continuous_mul_log.comp (continuous_apply y)).sub
        ((continuous_apply y).mul continuous_const)).add ih
  exact hcont_s Finset.univ

private lemma discreteKLDiv_eq_klSimplex [Fintype Y] {q : PMF Y} (hq : ∀ y, 0 < q y)
    (P : PMF Y) : discreteKLDiv P.toProbDist q.toProbDist = klSimplex q P.toProbDist := by
  rw [discreteKLDiv_eq_sum, klSimplex]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [PMF.toProbDist_apply, PMF.toProbDist_apply]
  rcases eq_or_ne (P y).toReal 0 with hp0 | hp0
  · simp [hp0]
  · have hq0 : (q y).toReal ≠ 0 := (ENNReal.toReal_pos (hq y).ne' (q.apply_ne_top y)).ne'
    rw [Real.log_div hp0 hq0]
    ring

private noncomputable def secondMinKLDivVec [Fintype X] [Nontrivial X] [Fintype Y]
    (Q : X → PMF Y) (p : Y → ℝ) : ℝ :=
  let _ := Classical.decEq X
  Finset.univ.offDiag.inf' offDiag_univ_nonempty fun pair : X × X ↦
    max (klSimplex (Q pair.1) p) (klSimplex (Q pair.2) p)

private lemma continuous_secondMinKLDivVec [Fintype X] [Nontrivial X] [Fintype Y]
    (Q : X → PMF Y) : Continuous (secondMinKLDivVec Q) := by
  classical
  unfold secondMinKLDivVec
  refine Continuous.finset_inf'_apply offDiag_univ_nonempty fun pair _ ↦ ?_
  exact (continuous_klSimplex (Q pair.1)).max (continuous_klSimplex (Q pair.2))

private lemma secondMinKLDivVec_eq [Fintype X] [Nontrivial X] [Fintype Y]
    (Q : X → PMF Y) (hQ : ∀ x y, 0 < Q x y) (P : PMF Y) :
    secondMinKLDivVec Q P.toProbDist = secondMinKLDiv Q P := by
  classical
  rw [secondMinKLDivVec, secondMinKLDiv_def]
  refine congrArg (Finset.univ.offDiag.inf' _) (funext fun pair ↦ ?_)
  rw [discreteKLDiv_eq_klSimplex (hQ pair.1), discreteKLDiv_eq_klSimplex (hQ pair.2)]

/-- Continuity of `secondMinKLDiv Q` over real probability vectors on the standard simplex
of `Y`. -/
theorem continuousOn_secondMinKLDiv [Fintype X] [Nontrivial X] [Fintype Y]
    (Q : X → PMF Y) (hQ : ∀ x y, 0 < Q x y) :
    let _ := Classical.propDecidable
    ContinuousOn
      (fun p : Y → ℝ ↦
        if hp : IsProbDist p then secondMinKLDiv Q hp.toPMF else 0)
      {p : Y → ℝ | IsProbDist p} := by
  refine (continuous_secondMinKLDivVec Q).continuousOn.congr fun p (hp : IsProbDist p) ↦ ?_
  rw [dite_eq_left hp, ← secondMinKLDivVec_eq Q hQ hp.toPMF, hp.toProbDist_toPMF]

/-- **Wu–et–al. (2024) Lemma 4 (multi-hypothesis minimax Chernoff identity)**:
$\inf_{P \in \mathrm{PMF}(Y)} D_2(P; Q) = \min_{x \ne x'} C(Q_x \Vert Q_{x'})$. -/
theorem iInf_secondMinKLDiv_eq_min_pmfChernoffInfo [Fintype X] [Nontrivial X] [Fintype Y]
    (Q : X → PMF Y) (hQ : ∀ x y, 0 < Q x y) :
    (⨅ P : PMF Y, secondMinKLDiv Q P) =
      let _ := Classical.decEq X
      Finset.univ.offDiag.inf'
        ((exists_pair_ne X).elim fun x₁ ⟨x₂, hne⟩ ↦
          ⟨(x₁, x₂), Finset.mem_offDiag.2 ⟨Finset.mem_univ _, Finset.mem_univ _, hne⟩⟩)
        fun pair : X × X ↦ pmfChernoffInfo (Q pair.1) (Q pair.2) := by
  classical
  have _ : Nonempty Y := (Q (Classical.arbitrary X)).support_nonempty.nonempty
  have hbdd_P : BddBelow (Set.range fun P : PMF Y ↦ secondMinKLDiv Q P) :=
    ⟨0, by
      rintro _ ⟨P, rfl⟩
      exact (firstMinKLDiv_le_secondMinKLDiv Q P).trans' <|
        Finset.le_inf' Finset.univ_nonempty _ fun x _ ↦
          discreteKLDiv_nonneg P.toProbDist_nonneg (Q x).toProbDist_nonneg
            P.sum_toReal_eq_one (Q x).sum_toReal_eq_one fun y hy ↦
              False.elim ((ENNReal.toReal_pos (hQ x y).ne' ((Q x).apply_ne_top y)).ne' hy)⟩
  have hbdd_pair : ∀ pair : X × X,
      BddBelow (Set.range fun P : PMF Y ↦
        max (discreteKLDiv P.toProbDist (Q pair.1).toProbDist)
          (discreteKLDiv P.toProbDist (Q pair.2).toProbDist)) := fun pair ↦
    ⟨0, by
      rintro _ ⟨P, rfl⟩
      exact le_max_of_le_left <|
        discreteKLDiv_nonneg P.toProbDist_nonneg (Q pair.1).toProbDist_nonneg
          P.sum_toReal_eq_one (Q pair.1).sum_toReal_eq_one fun y hy ↦
            False.elim ((ENNReal.toReal_pos (hQ pair.1 y).ne' ((Q pair.1).apply_ne_top y)).ne' hy)⟩
  refine le_antisymm ?_ ?_
  · refine Finset.le_inf' offDiag_univ_nonempty _ fun pair _ ↦ ?_
    rw [pmfChernoffInfo_eq_sInf_max_discreteKLDiv (hQ pair.1) (hQ pair.2)]
    refine le_ciInf fun P ↦ ?_
    refine (ciInf_le hbdd_P P).trans ?_
    rw [secondMinKLDiv_def]
    exact Finset.inf'_le _ (by assumption)
  · refine le_ciInf fun P ↦ ?_
    rw [secondMinKLDiv_def]
    obtain ⟨pair, hpair, hmin⟩ := Finset.exists_mem_eq_inf' offDiag_univ_nonempty
      (fun pair : X × X ↦
        max (discreteKLDiv P.toProbDist (Q pair.1).toProbDist)
          (discreteKLDiv P.toProbDist (Q pair.2).toProbDist))
    rw [hmin]
    refine (Finset.inf'_le _ hpair).trans ?_
    rw [pmfChernoffInfo_eq_sInf_max_discreteKLDiv (hQ pair.1) (hQ pair.2)]
    exact ciInf_le (hbdd_pair pair) P

private lemma isCompact_simplex_set (Y : Type*) [Fintype Y] :
    IsCompact {p : Y → ℝ | IsProbDist p} := by
  have heq : {p : Y → ℝ | IsProbDist p} =
      Set.range (fun t : Convexity.StdSimplex ℝ Y ↦ (t.weights : Y → ℝ)) := by
    ext p; exact isProbDist_iff_mem_stdSimplex
  rw [heq]
  exact isCompact_range (Convexity.StdSimplex.isEmbedding_toFun_comp_weights ℝ Y).continuous

private lemma simplex_set_nonempty (Y : Type*) [Fintype Y] [Nonempty Y] :
    ({p : Y → ℝ | IsProbDist p}).Nonempty := by
  classical
  obtain ⟨y₀⟩ := ‹Nonempty Y›
  exact ⟨fun y ↦ if y = y₀ then (1 : ℝ) else 0, isProbDist_ite_eq y₀⟩

private lemma bddBelow_secondMinKLDiv [Fintype X] [Nontrivial X] [Fintype Y]
    (Q : X → PMF Y) (hQ : ∀ x y, 0 < Q x y) :
    BddBelow (Set.range fun P : PMF Y ↦ secondMinKLDiv Q P) :=
  ⟨0, by
    rintro _ ⟨P, rfl⟩
    exact (firstMinKLDiv_le_secondMinKLDiv Q P).trans' <|
      Finset.le_inf' Finset.univ_nonempty _ fun x _ ↦
        discreteKLDiv_nonneg P.toProbDist_nonneg (Q x).toProbDist_nonneg
          P.sum_toReal_eq_one (Q x).sum_toReal_eq_one fun y hy ↦
            False.elim ((ENNReal.toReal_pos (hQ x y).ne' ((Q x).apply_ne_top y)).ne' hy)⟩

private lemma bddBelow_secondMinKLDiv_image [Fintype X] [Nontrivial X] [Fintype Y]
    [MeasurableSpace Y] [MeasurableSingletonClass Y] (Q : X → PMF Y) (hQ : ∀ x y, 0 < Q x y)
    (S : Set (ProbabilityMeasure Y)) :
    BddBelow ((fun P : ProbabilityMeasure Y ↦ secondMinKLDiv Q (P : Measure Y).toPMF) '' S) :=
  (bddBelow_secondMinKLDiv Q hQ).mono <| by
    rintro _ ⟨P, _, rfl⟩
    exact ⟨(P : Measure Y).toPMF, rfl⟩

private lemma exists_min_secondMinKLDiv_pmf [Fintype X] [Nontrivial X] [Fintype Y]
    (Q : X → PMF Y) (hQ : ∀ x y, 0 < Q x y) :
    ∃ Pstar : PMF Y,
      secondMinKLDiv Q Pstar =
        let _ := Classical.decEq X
        Finset.univ.offDiag.inf' offDiag_univ_nonempty
          fun pair : X × X ↦ pmfChernoffInfo (Q pair.1) (Q pair.2) := by
  classical
  have _ : Nonempty Y := (Q (Classical.arbitrary X)).support_nonempty.nonempty
  let S : Set (Y → ℝ) := {p : Y → ℝ | IsProbDist p}
  have hS_comp : IsCompact S := isCompact_simplex_set Y
  have hS_ne : S.Nonempty := simplex_set_nonempty Y
  obtain ⟨pstar, hpstar_mem, hpstar_min⟩ :=
    hS_comp.exists_isMinOn hS_ne (continuous_secondMinKLDivVec Q).continuousOn
  let Pstar : PMF Y := (hpstar_mem : IsProbDist pstar).toPMF
  refine ⟨Pstar, ?_⟩
  rw [← iInf_secondMinKLDiv_eq_min_pmfChernoffInfo Q hQ]
  refine le_antisymm ?_ (ciInf_le (bddBelow_secondMinKLDiv Q hQ) Pstar)
  refine le_ciInf fun P ↦ ?_
  rw [← secondMinKLDivVec_eq Q hQ Pstar, ← secondMinKLDivVec_eq Q hQ P,
    show Pstar.toProbDist = pstar from (hpstar_mem : IsProbDist pstar).toProbDist_toPMF]
  exact hpstar_min P.isProbDist_toProbDist

/-- Convergence of the empirical-type minimum second-KL divergence to the minimum Chernoff
information:
$C_m = \inf_{P_m \in \mathcal{P}_{m+1}(Y)} D_2(P_m; Q) \to \min_{x \ne x'} C(Q_x \Vert Q_{x'})$. -/
theorem tendsto_iInf_secondMinKLDiv_empiricalTypes [Fintype X] [Nontrivial X] [Fintype Y]
    [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (Q : X → PMF Y) (hQ : ∀ x y, 0 < Q x y) :
    let C : ℝ := let _ := Classical.decEq X; Finset.univ.offDiag.inf'
      ((exists_pair_ne X).elim fun x₁ ⟨x₂, hne⟩ ↦
        ⟨(x₁, x₂), Finset.mem_offDiag.2 ⟨Finset.mem_univ _, Finset.mem_univ _, hne⟩⟩)
      fun pair : X × X ↦ pmfChernoffInfo (Q pair.1) (Q pair.2)
    Tendsto
      (fun m : ℕ ↦
        sInf ((fun P : ProbabilityMeasure Y ↦ secondMinKLDiv Q (P : Measure Y).toPMF) ''
          empiricalTypes Y m))
      atTop (𝓝 C) := by
  classical
  intro C
  have _ : Nonempty Y := (Q (Classical.arbitrary X)).support_nonempty.nonempty
  have hC_eq : C = ⨅ P : PMF Y, secondMinKLDiv Q P :=
    (iInf_secondMinKLDiv_eq_min_pmfChernoffInfo Q hQ).symm
  obtain ⟨Pstar, hPstar_val⟩ := exists_min_secondMinKLDiv_pmf Q hQ
  choose Pseq hPseq_mem _ hPseq_l1 using fun m : ℕ ↦
    exists_empiricalTypes_absolutelyContinuous_l1_le Pstar.toMeasure.toProbabilityMeasure m
  have hlim_coord : ∀ y : Y,
      Tendsto (fun m : ℕ ↦ ((Pseq m : Measure Y).toPMF).toProbDist y) atTop
        (𝓝 (Pstar.toProbDist y)) := fun y ↦ by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (g := fun m : ℕ ↦ (Fintype.card Y : ℝ) * (1 / (m + 1 : ℝ)))
      (fun _ ↦ norm_nonneg _) (fun m ↦ ?_) ?_
    · rw [Real.norm_eq_abs, PMF.toProbDist_apply, Measure.toPMF_apply, PMF.toProbDist_apply,
        ← Measure.real_def,
        show (Pstar y).toReal =
          (Pstar.toMeasure.toProbabilityMeasure : Measure Y).real {y} by
            simp [Measure.real, Pstar.toMeasure_apply_singleton y (measurableSet_singleton y)]]
      exact (Finset.single_le_sum (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ y)).trans
        ((hPseq_l1 m).trans_eq (by ring))
    · rw [← mul_zero (Fintype.card Y : ℝ)]
      exact tendsto_const_nhds.mul tendsto_one_div_add_atTop_nhds_zero_nat
  have hlim_seq : Tendsto (fun m : ℕ ↦ secondMinKLDiv Q (Pseq m : Measure Y).toPMF) atTop
      (𝓝 C) := by
    have hC_Pstar : C = secondMinKLDiv Q Pstar := by dsimp only [C]; exact hPstar_val.symm
    rw [hC_Pstar, ← secondMinKLDivVec_eq Q hQ Pstar]
    simp_rw [← secondMinKLDivVec_eq Q hQ]
    exact ((continuous_secondMinKLDivVec Q).tendsto Pstar.toProbDist).comp
      (tendsto_pi_nhds.2 hlim_coord)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim_seq ?_ ?_
  · intro m
    have hfin_m : (empiricalTypes Y m).Nonempty := empiricalTypes_nonempty m
    refine le_csInf (hfin_m.image _) ?_
    rintro _ ⟨P, _, rfl⟩
    exact hC_eq ▸ ciInf_le (bddBelow_secondMinKLDiv Q hQ) _
  · intro m
    exact csInf_le (bddBelow_secondMinKLDiv_image Q hQ _) ⟨Pseq m, hPseq_mem m, rfl⟩

private lemma negMulLog_subadditive {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.negMulLog (a + b) ≤ Real.negMulLog a + Real.negMulLog b := by
  rcases ha.eq_or_lt with rfl | ha_pos
  · simp
  rcases hb.eq_or_lt with rfl | hb_pos
  · simp
  have ha_le : a ≤ a + b := le_add_of_nonneg_right hb_pos.le
  have hb_le : b ≤ a + b := le_add_of_nonneg_left ha_pos.le
  simp only [Real.negMulLog]
  nlinarith [Real.log_le_log ha_pos ha_le, Real.log_le_log hb_pos hb_le]

private lemma strictMonoOn_negMulLog_Icc_exp_neg_one :
    StrictMonoOn Real.negMulLog (Set.Icc (0 : ℝ) (Real.exp (-1))) := by
  intro x hx y hy hxy
  have h1 : ∀ t ∈ Set.Ioo (0 : ℝ) (Real.exp (-1)),
      0 < deriv Real.negMulLog t := fun t ht ↦ by
    have hd : HasDerivAt Real.negMulLog (-(Real.log t + 1)) t :=
      (Real.hasDerivAt_mul_log ht.1.ne').neg.congr_of_eventuallyEq
        (Eventually.of_forall fun x ↦ by simp only [Real.negMulLog, Pi.neg_apply, neg_mul])
    rw [hd.deriv]
    have hlt : Real.log t < -1 := by
      rw [← Real.log_exp (-1)]
      exact Real.log_lt_log ht.1 ht.2
    linarith
  refine strictMonoOn_of_deriv_pos (convex_Icc 0 (Real.exp (-1)))
    Real.continuous_negMulLog.continuousOn ?_ hx hy hxy
  intro t ht
  rw [interior_Icc] at ht
  exact h1 t ht

private lemma negMulLog_diff_le {u v δ : ℝ} (hu₀ : 0 ≤ u) (hv₀ : 0 ≤ v)
    (hu₁ : u ≤ 1) (hv₁ : v ≤ 1) (hδ₀ : 0 < δ) (hδ₁ : δ ≤ Real.exp (-1))
    (huv : u - v ≤ δ) (hvu : v ≤ u) :
    |Real.negMulLog u - Real.negMulLog v| ≤ Real.negMulLog δ := by
  have h1 : Real.negMulLog u - Real.negMulLog v ≤ Real.negMulLog (u - v) := by
    have hsub := negMulLog_subadditive hv₀ (sub_nonneg.2 hvu)
    rw [add_sub_cancel] at hsub
    linarith
  have h2 : Real.negMulLog (u - v) ≤ Real.negMulLog δ :=
    strictMonoOn_negMulLog_Icc_exp_neg_one.monotoneOn
      ⟨sub_nonneg.2 hvu, huv.trans hδ₁⟩ ⟨hδ₀.le, hδ₁⟩ huv
  have h3 : Real.negMulLog v - Real.negMulLog u ≤ Real.negMulLog δ := by
    have hexp_le1 : Real.exp (-1) ≤ 1 := Real.exp_le_one_iff.2 (by norm_num)
    by_cases hdiff0 : u - v = 0
    · have heq : u = v := by linarith
      subst heq
      rw [sub_self]
      exact Real.negMulLog_nonneg hδ₀.le (hδ₁.trans hexp_le1)
    · have hdec_ge : ∀ a b : ℝ, Real.exp (-1) ≤ a → a ≤ b → b ≤ 1 →
          Real.negMulLog a - Real.negMulLog b ≤ b - a := by
        intro a b ha hab hb
        have hderiv_le : ∀ t ∈ Set.Ioo a b, -1 ≤ deriv Real.negMulLog t := fun t ht ↦ by
          have ha_pos : 0 < a := (Real.exp_pos (-1)).trans_le ha
          have ht_pos : 0 < t := ha_pos.trans ht.1
          have ht_le1 : t ≤ 1 := ht.2.le.trans hb
          have hd : HasDerivAt Real.negMulLog (-(Real.log t + 1)) t :=
            (Real.hasDerivAt_mul_log ht_pos.ne').neg.congr_of_eventuallyEq
              (Eventually.of_forall fun x ↦ by simp only [Real.negMulLog, Pi.neg_apply, neg_mul])
          rw [hd.deriv]
          have hlog_le0 : Real.log t ≤ 0 := Real.log_nonpos ht_pos.le ht_le1
          linarith
        rcases eq_or_lt_of_le hab with rfl | hlt
        · simp
        · have hmvt := exists_hasDerivAt_eq_slope Real.negMulLog (deriv Real.negMulLog) hlt
            Real.continuous_negMulLog.continuousOn fun t ht ↦ by
              have ht_pos : 0 < t := ((Real.exp_pos (-1)).trans_le ha).trans ht.1
              have hd : HasDerivAt Real.negMulLog (-(Real.log t + 1)) t :=
                (Real.hasDerivAt_mul_log ht_pos.ne').neg.congr_of_eventuallyEq
                  (Eventually.of_forall fun x ↦ by
                    simp only [Real.negMulLog, Pi.neg_apply, neg_mul])
              exact hd.differentiableAt.hasDerivAt
          obtain ⟨c, hc_mem, hc_eq⟩ := hmvt
          have hc_ge := hderiv_le c hc_mem
          have hba : 0 < b - a := sub_pos.2 hlt
          rw [eq_div_iff hba.ne'] at hc_eq
          nlinarith
      have hδ_le_negMulLog : δ ≤ Real.negMulLog δ := by
        have hlog : Real.log δ ≤ -1 := by
          rw [← Real.log_exp (-1)]
          exact Real.log_le_log hδ₀ hδ₁
        simp only [Real.negMulLog]
        nlinarith
      rcases le_total v (Real.exp (-1)) with hv_le | hv_ge
      · rcases le_total u (Real.exp (-1)) with hu_le | hu_ge
        · have hmono := strictMonoOn_negMulLog_Icc_exp_neg_one.monotoneOn
            ⟨hv₀, hv_le⟩ ⟨hu₀, hu_le⟩ hvu
          exact (sub_nonpos.2 hmono).trans (Real.negMulLog_nonneg hδ₀.le (hδ₁.trans hexp_le1))
        · have hmono := strictMonoOn_negMulLog_Icc_exp_neg_one.monotoneOn
            ⟨hv₀, hv_le⟩ ⟨(Real.exp_pos (-1)).le, le_rfl⟩ hv_le
          have hdiff := hdec_ge (Real.exp (-1)) u le_rfl hu_ge hu₁
          linarith
      · exact (hdec_ge v u hv_ge hvu hu₁).trans (huv.trans hδ_le_negMulLog)
  exact abs_le.2 ⟨by linarith, by linarith⟩

private lemma mul_log_diff_abs_le {u v : ℝ} (hu₀ : 0 ≤ u) (hv₀ : 0 ≤ v)
    (hu₁ : u ≤ 1) (hv₁ : v ≤ 1) {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ ≤ Real.exp (-1))
    (huv : |u - v| ≤ δ) :
    |u * Real.log u - v * Real.log v| ≤ -δ * Real.log δ := by
  have hswap : |u * Real.log u - v * Real.log v| = |Real.negMulLog u - Real.negMulLog v| := by
    simp only [Real.negMulLog]
    rw [← abs_neg]
    congr 1; ring
  rw [hswap, show -δ * Real.log δ = Real.negMulLog δ from rfl]
  rcases le_total v u with hvu | huv'
  · exact negMulLog_diff_le hu₀ hv₀ hu₁ hv₁ hδ₀ hδ₁
      ((abs_of_nonneg (sub_nonneg.2 hvu)) ▸ huv) hvu
  · rw [abs_sub_comm]
    exact negMulLog_diff_le hv₀ hu₀ hv₁ hu₁ hδ₀ hδ₁
      ((abs_of_nonneg (sub_nonneg.2 huv')) ▸ (abs_sub_comm u v ▸ huv)) huv'

private lemma abs_discreteKLDiv_sub_le [Fintype Y] {p r q : PMF Y} (hq : ∀ y, 0 < q y)
    {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ ≤ Real.exp (-1))
    (hl1 : ∑ y : Y, |(p y).toReal - (r y).toReal| ≤ δ) :
    |discreteKLDiv p.toProbDist q.toProbDist - discreteKLDiv r.toProbDist q.toProbDist| ≤
      (Fintype.card Y : ℝ) * (-δ * Real.log δ) +
        δ * (∑ y : Y, |Real.log (q y).toReal|) := by
  rw [discreteKLDiv_eq_klSimplex hq, discreteKLDiv_eq_klSimplex hq, klSimplex, klSimplex,
    ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hterm : ∀ y : Y,
      |((p.toProbDist y * Real.log (p.toProbDist y) -
            p.toProbDist y * Real.log (q y).toReal) -
          (r.toProbDist y * Real.log (r.toProbDist y) -
            r.toProbDist y * Real.log (q y).toReal))| ≤
        (-δ * Real.log δ) + δ * |Real.log (q y).toReal| := fun y ↦ by
    have hpy_le1 : (p y).toReal ≤ 1 := ENNReal.toReal_mono ENNReal.one_ne_top (p.coe_le_one y)
    have hry_le1 : (r y).toReal ≤ 1 := ENNReal.toReal_mono ENNReal.one_ne_top (r.coe_le_one y)
    have hy_diff : |(p y).toReal - (r y).toReal| ≤ δ :=
      (Finset.single_le_sum (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ y)).trans hl1
    have h1 := mul_log_diff_abs_le ENNReal.toReal_nonneg ENNReal.toReal_nonneg hpy_le1 hry_le1
      hδ₀ hδ₁ hy_diff
    have h2 : |((p.toProbDist y - r.toProbDist y) * Real.log (q y).toReal)| ≤
        δ * |Real.log (q y).toReal| := by
      rw [abs_mul, PMF.toProbDist_apply, PMF.toProbDist_apply]
      exact mul_le_mul_of_nonneg_right hy_diff (abs_nonneg _)
    calc
      |((p.toProbDist y * Real.log (p.toProbDist y) -
            p.toProbDist y * Real.log (q y).toReal) -
          (r.toProbDist y * Real.log (r.toProbDist y) -
            r.toProbDist y * Real.log (q y).toReal))|
          = |(p.toProbDist y * Real.log (p.toProbDist y) -
              r.toProbDist y * Real.log (r.toProbDist y)) -
              (p.toProbDist y - r.toProbDist y) * Real.log (q y).toReal| := by
              congr 1; ring
      _ ≤ |p.toProbDist y * Real.log (p.toProbDist y) -
            r.toProbDist y * Real.log (r.toProbDist y)| +
          |(p.toProbDist y - r.toProbDist y) * Real.log (q y).toReal| := abs_sub _ _
      _ ≤ (-δ * Real.log δ) + δ * |Real.log (q y).toReal| := by
          simp only [PMF.toProbDist_apply]
          exact add_le_add h1 h2
  calc
    ∑ y : Y, |((p.toProbDist y * Real.log (p.toProbDist y) -
          p.toProbDist y * Real.log (q y).toReal) -
        (r.toProbDist y * Real.log (r.toProbDist y) -
          r.toProbDist y * Real.log (q y).toReal))|
        ≤ ∑ y : Y, ((-δ * Real.log δ) + δ * |Real.log (q y).toReal|) :=
            Finset.sum_le_sum fun y _ ↦ hterm y
    _ = (Fintype.card Y : ℝ) * (-δ * Real.log δ) + δ * (∑ y : Y, |Real.log (q y).toReal|) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
          ← Finset.mul_sum]

private lemma tendsto_sqrt_mul_modulus [Fintype Y] :
    Tendsto
      (fun m : ℕ ↦
        Real.sqrt ((m : ℝ) + 1) *
          (-((Fintype.card Y : ℝ) / ((m : ℝ) + 1)) *
            Real.log ((Fintype.card Y : ℝ) / ((m : ℝ) + 1))))
      atTop (𝓝 0) := by
  have h1 : ∀ c : ℝ, 0 < c →
      Tendsto (fun t : ℝ ↦ Real.sqrt t * (-(c / t) * Real.log (c / t))) atTop (𝓝 0) := by
    intro c hc
    have hlog_sqrt : Tendsto (fun x : ℝ ↦ Real.log x / x) atTop (𝓝 0) := by
      simpa using Real.tendsto_pow_log_div_mul_add_atTop (1 : ℝ) 0 1 one_ne_zero
    have hlog_lim : Tendsto (fun t : ℝ ↦ Real.log t / t ^ (1 / 2 : ℝ)) atTop (𝓝 0) := by
      have heq_s : ∀ᶠ t : ℝ in atTop,
          Real.log t / t ^ (1 / 2 : ℝ) = 2 * (Real.log (Real.sqrt t) / Real.sqrt t) := by
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
        rw [Real.sqrt_eq_rpow]
        nth_rw 1 [show t = (t ^ (1 / 2 : ℝ)) ^ 2 by
          rw [← Real.rpow_natCast, ← Real.rpow_mul ht.le]; norm_num]
        rw [Real.log_pow, Nat.cast_ofNat]
        ring
      have hlim_s : Tendsto (fun t : ℝ ↦ 2 * (Real.log (Real.sqrt t) / Real.sqrt t))
          atTop (𝓝 (2 * 0)) :=
        tendsto_const_nhds.mul (hlog_sqrt.comp Real.tendsto_sqrt_atTop)
      rw [mul_zero] at hlim_s
      exact hlim_s.congr' (heq_s.mono fun _ h ↦ h.symm)
    have hinv_lim : Tendsto (fun t : ℝ ↦ c * Real.log c / t ^ (1 / 2 : ℝ)) atTop (𝓝 0) := by
      simpa using tendsto_const_nhds.div_atTop
        (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2))
    have heq : ∀ᶠ t : ℝ in atTop,
        Real.sqrt t * (-(c / t) * Real.log (c / t)) =
          c * (Real.log t / t ^ (1 / 2 : ℝ)) - c * Real.log c / t ^ (1 / 2 : ℝ) := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      rw [Real.sqrt_eq_rpow, Real.log_div hc.ne' ht.ne']
      have hpow : t ^ (1 / 2 : ℝ) * t ^ (1 / 2 : ℝ) = t := by
        rw [← Real.rpow_add ht]; norm_num
      have hpow_ne : t ^ (1 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos ht _).ne'
      calc
        t ^ (1 / 2 : ℝ) * (-(c / t) * (Real.log c - Real.log t))
            = t ^ (1 / 2 : ℝ) * (-(c / (t ^ (1 / 2 : ℝ) * t ^ (1 / 2 : ℝ))) *
                (Real.log c - Real.log t)) := by rw [hpow]
        _ = c * (Real.log t / t ^ (1 / 2 : ℝ)) - c * Real.log c / t ^ (1 / 2 : ℝ) := by
              field_simp [hpow_ne]; ring
    have hsub : Tendsto
        (fun t : ℝ ↦ c * (Real.log t / t ^ (1 / 2 : ℝ)) - c * Real.log c / t ^ (1 / 2 : ℝ))
        atTop (𝓝 0) := by
      simpa only [mul_zero, sub_zero] using (hlog_lim.const_mul c).sub hinv_lim
    exact hsub.congr' (heq.mono fun _ h ↦ h.symm)
  by_cases hY : Fintype.card Y = 0
  · simp [hY]
  · have hc_pos : (0 : ℝ) < Fintype.card Y := Nat.cast_pos.2 (Nat.pos_of_ne_zero hY)
    exact (h1 (Fintype.card Y : ℝ) hc_pos).comp
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)

private lemma tendsto_sqrt_mul_klModulus [Fintype Y] (M : ℝ) :
    let δ : ℕ → ℝ := fun m ↦ (Fintype.card Y : ℝ) / ((m : ℝ) + 1)
    Tendsto (fun m : ℕ ↦
      Real.sqrt ((m : ℝ) + 1) *
        ((Fintype.card Y : ℝ) * (-δ m * Real.log (δ m)) + δ m * M)) atTop (𝓝 0) := by
  intro δ
  have hterm1 : Tendsto (fun m : ℕ ↦
      (Fintype.card Y : ℝ) *
        (Real.sqrt ((m : ℝ) + 1) * (-δ m * Real.log (δ m)))) atTop (𝓝 0) := by
    simpa [mul_zero] using tendsto_const_nhds.mul (tendsto_sqrt_mul_modulus (Y := Y))
  have hterm2 : Tendsto (fun m : ℕ ↦
      (Fintype.card Y : ℝ) * M * (Real.sqrt ((m : ℝ) + 1) / ((m : ℝ) + 1))) atTop (𝓝 0) := by
    have hsq_div : Tendsto (fun m : ℕ ↦ Real.sqrt ((m : ℝ) + 1) / ((m : ℝ) + 1))
        atTop (𝓝 0) := by
      have h1 : ∀ m : ℕ, Real.sqrt ((m : ℝ) + 1) / ((m : ℝ) + 1) =
          (Real.sqrt ((m : ℝ) + 1))⁻¹ := fun m ↦ by
        have hp : (0 : ℝ) < (m : ℝ) + 1 := by positivity
        have hs : Real.sqrt ((m : ℝ) + 1) ≠ 0 := (Real.sqrt_pos.2 hp).ne'
        calc
          Real.sqrt ((m : ℝ) + 1) / ((m : ℝ) + 1)
              = Real.sqrt ((m : ℝ) + 1) /
                  (Real.sqrt ((m : ℝ) + 1) * Real.sqrt ((m : ℝ) + 1)) := by
                rw [Real.mul_self_sqrt hp.le]
          _ = (Real.sqrt ((m : ℝ) + 1))⁻¹ := by
                rw [div_mul_cancel_left₀ hs]
      simp_rw [h1]
      exact tendsto_inv_atTop_zero.comp
        (Real.tendsto_sqrt_atTop.comp
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
    simpa [mul_zero] using tendsto_const_nhds.mul hsq_div
  have hsum := hterm1.add hterm2
  rw [add_zero] at hsum
  refine hsum.congr' (Eventually.of_forall fun m ↦ ?_)
  dsimp only [δ]
  ring

/-- Quantitative empirical-type convergence rate: for every `c > 0`, eventually
$|C_m - C| \le c (m + 1)^{-1/2}$ because the $\ell^1$-quantization error on $\mathcal{P}_{m+1}(Y)$
induces only an $O((\log m)/m)$ error in `secondMinKLDiv Q`. -/
theorem eventually_abs_iInf_secondMinKLDiv_sub_le_mul_inv_sqrt
    [Fintype X] [Nontrivial X] [Fintype Y]
    [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (Q : X → PMF Y) (hQ : ∀ x y, 0 < Q x y) {c : ℝ} (hc : 0 < c) :
    let C : ℝ := let _ := Classical.decEq X; Finset.univ.offDiag.inf'
      ((exists_pair_ne X).elim fun x₁ ⟨x₂, hne⟩ ↦
        ⟨(x₁, x₂), Finset.mem_offDiag.2 ⟨Finset.mem_univ _, Finset.mem_univ _, hne⟩⟩)
      fun pair : X × X ↦ pmfChernoffInfo (Q pair.1) (Q pair.2)
    ∀ᶠ m : ℕ in atTop,
      |sInf ((fun P : ProbabilityMeasure Y ↦ secondMinKLDiv Q (P : Measure Y).toPMF) ''
          empiricalTypes Y m) - C| ≤
        c * (Real.sqrt ((m : ℝ) + 1))⁻¹ := by
  classical
  intro C
  have _ : Nonempty Y := (Q (Classical.arbitrary X)).support_nonempty.nonempty
  have hC_eq : C = ⨅ P : PMF Y, secondMinKLDiv Q P :=
    (iInf_secondMinKLDiv_eq_min_pmfChernoffInfo Q hQ).symm
  obtain ⟨Pstar, hPstar_val⟩ := exists_min_secondMinKLDiv_pmf Q hQ
  choose Pseq hPseq_mem _ hPseq_l1 using fun m : ℕ ↦
    exists_empiricalTypes_absolutelyContinuous_l1_le Pstar.toMeasure.toProbabilityMeasure m
  let Pm : ℕ → PMF Y := fun m ↦ (Pseq m : Measure Y).toPMF
  have hPm_l1 : ∀ m : ℕ,
      ∑ y : Y, |((Pm m) y).toReal - (Pstar y).toReal| ≤
        (Fintype.card Y : ℝ) / ((m : ℝ) + 1) := fun m ↦ by
    refine (Finset.sum_congr rfl fun y _ ↦ ?_).trans_le (hPseq_l1 m)
    rw [Measure.real, Measure.real, Measure.toPMF_apply]
    congr 1
    simp [Pstar.toMeasure_apply_singleton y (measurableSet_singleton y)]
  let δ : ℕ → ℝ := fun m ↦ (Fintype.card Y : ℝ) / ((m : ℝ) + 1)
  have hδ_pos : ∀ m : ℕ, 0 < δ m := fun m ↦ by
    have hcard : 0 < Fintype.card Y := Fintype.card_pos
    positivity
  have hδ_lim : Tendsto δ atTop (𝓝 0) := by
    simpa only [δ, div_eq_mul_inv, one_mul, mul_zero] using
      (tendsto_const_nhds (x := (Fintype.card Y : ℝ))).mul
        tendsto_one_div_add_atTop_nhds_zero_nat
  have hev_exp : ∀ᶠ m : ℕ in atTop, δ m ≤ Real.exp (-1) :=
    hδ_lim.eventually (ge_mem_nhds (Real.exp_pos (-1)))
  let M₀ : ℝ := ∑ x : X, ∑ y : Y, |Real.log (Q x y).toReal|
  have hev_err : ∀ᶠ m : ℕ in atTop,
      Real.sqrt ((m : ℝ) + 1) *
        ((Fintype.card Y : ℝ) * (-δ m * Real.log (δ m)) + δ m * M₀) ≤ c :=
    (tendsto_sqrt_mul_klModulus (Y := Y) M₀).eventually (ge_mem_nhds hc)
  obtain ⟨pair₀, hpair₀_mem, hpair₀_min⟩ :=
    Finset.exists_mem_eq_inf' offDiag_univ_nonempty fun pair : X × X ↦
      max (discreteKLDiv Pstar.toProbDist (Q pair.1).toProbDist)
        (discreteKLDiv Pstar.toProbDist (Q pair.2).toProbDist)
  have hsec_Pstar : secondMinKLDiv Q Pstar =
      max (discreteKLDiv Pstar.toProbDist (Q pair₀.1).toProbDist)
        (discreteKLDiv Pstar.toProbDist (Q pair₀.2).toProbDist) := by
    rw [secondMinKLDiv_def, hpair₀_min]
  filter_upwards [hev_exp, hev_err] with m hm_exp hm_err
  have hkl_le : ∀ x : X,
      discreteKLDiv (Pm m).toProbDist (Q x).toProbDist ≤
        discreteKLDiv Pstar.toProbDist (Q x).toProbDist +
          ((Fintype.card Y : ℝ) * (-δ m * Real.log (δ m)) + δ m * M₀) := fun x ↦ by
    have hdiff := abs_discreteKLDiv_sub_le (p := Pm m) (r := Pstar) (q := Q x)
      (hQ x) (hδ_pos m) hm_exp (hPm_l1 m)
    have hsum_x : ∑ y : Y, |Real.log (Q x y).toReal| ≤ M₀ :=
      Finset.single_le_sum (f := fun x' : X ↦ ∑ y : Y, |Real.log (Q x' y).toReal|)
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ x)
    have hmul_le : δ m * ∑ y : Y, |Real.log (Q x y).toReal| ≤ δ m * M₀ :=
      mul_le_mul_of_nonneg_left hsum_x (hδ_pos m).le
    have := (le_abs_self _).trans hdiff
    linarith
  have hsec_Pm : secondMinKLDiv Q (Pm m) ≤
      C + ((Fintype.card Y : ℝ) * (-δ m * Real.log (δ m)) + δ m * M₀) := by
    have hC_Pstar : C = secondMinKLDiv Q Pstar := by dsimp only [C]; exact hPstar_val.symm
    rw [hC_Pstar, hsec_Pstar, secondMinKLDiv_def]
    refine (Finset.inf'_le _ hpair₀_mem).trans ?_
    have hl := le_max_left (discreteKLDiv Pstar.toProbDist (Q pair₀.1).toProbDist)
      (discreteKLDiv Pstar.toProbDist (Q pair₀.2).toProbDist)
    have hr := le_max_right (discreteKLDiv Pstar.toProbDist (Q pair₀.1).toProbDist)
      (discreteKLDiv Pstar.toProbDist (Q pair₀.2).toProbDist)
    exact max_le (by linarith [hkl_le pair₀.1, hl]) (by linarith [hkl_le pair₀.2, hr])
  have hC_le_inf :
      C ≤ sInf ((fun P : ProbabilityMeasure Y ↦ secondMinKLDiv Q (P : Measure Y).toPMF) ''
        empiricalTypes Y m) := by
    have hfin_m : (empiricalTypes Y m).Nonempty := empiricalTypes_nonempty m
    refine le_csInf (hfin_m.image _) ?_
    rintro _ ⟨P, _, rfl⟩
    exact hC_eq ▸ ciInf_le (bddBelow_secondMinKLDiv Q hQ) _
  have hinf_le_Pm :
      sInf ((fun P : ProbabilityMeasure Y ↦ secondMinKLDiv Q (P : Measure Y).toPMF) ''
          empiricalTypes Y m) ≤
        secondMinKLDiv Q (Pm m) :=
    csInf_le (bddBelow_secondMinKLDiv_image Q hQ _) ⟨Pseq m, hPseq_mem m, rfl⟩
  have herr_div : (Fintype.card Y : ℝ) * (-δ m * Real.log (δ m)) + δ m * M₀ ≤
      c * (Real.sqrt ((m : ℝ) + 1))⁻¹ := by
    have hsq_pos : 0 < Real.sqrt ((m : ℝ) + 1) := Real.sqrt_pos.2 (by positivity)
    rw [mul_comm] at hm_err
    exact ((le_div_iff₀ hsq_pos).2 hm_err).trans_eq (div_eq_mul_inv _ _)
  rw [abs_of_nonneg (sub_nonneg.2 hC_le_inf)]
  linarith

/-- Convergence of the narrowed empirical-type minimum second-KL divergence
$\widetilde{C}_m = \inf\{D_2(P_m; Q) \mid P_m \in \mathcal{P}_{m+1}(Y),\;
D_1(P_m; Q) \le C_m - (m+1)^{-1/2}\}$
to the minimum Chernoff information $C = \min_{x \ne x'} C(Q_x \Vert Q_{x'})$. -/
theorem tendsto_iInf_secondMinKLDiv_narrowed_empiricalTypes [Fintype X] [Nontrivial X] [Fintype Y]
    [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (Q : X → PMF Y) (hQ : ∀ x y, 0 < Q x y) (hQ_inj : Function.Injective Q) :
    let C : ℝ := let _ := Classical.decEq X; Finset.univ.offDiag.inf'
      ((exists_pair_ne X).elim fun x₁ ⟨x₂, hne⟩ ↦
        ⟨(x₁, x₂), Finset.mem_offDiag.2 ⟨Finset.mem_univ _, Finset.mem_univ _, hne⟩⟩)
      fun pair : X × X ↦ pmfChernoffInfo (Q pair.1) (Q pair.2)
    let Cseq : ℕ → ℝ := fun m ↦
      sInf ((fun P : ProbabilityMeasure Y ↦ secondMinKLDiv Q (P : Measure Y).toPMF) ''
        empiricalTypes Y m)
    let tildeSet : ℕ → Set (ProbabilityMeasure Y) := fun m ↦
      {P ∈ empiricalTypes Y m |
        firstMinKLDiv Q (P : Measure Y).toPMF ≤ Cseq m - (Real.sqrt (m + 1 : ℝ))⁻¹}
    Tendsto
      (fun m : ℕ ↦
        sInf ((fun P : ProbabilityMeasure Y ↦ secondMinKLDiv Q (P : Measure Y).toPMF) ''
          tildeSet m))
      atTop (𝓝 C) := by
  classical
  intro C Cseq tildeSet
  have _ : Nonempty Y := (Q (Classical.arbitrary X)).support_nonempty.nonempty
  obtain ⟨pair₀, hpair₀_mem, hpair₀_min⟩ :=
    Finset.exists_mem_eq_inf' offDiag_univ_nonempty
      (fun pair : X × X ↦ pmfChernoffInfo (Q pair.1) (Q pair.2))
  set x₁ : X := pair₀.1
  set x₂ : X := pair₀.2
  have hx₁₂ : x₁ ≠ x₂ := (Finset.mem_offDiag.1 hpair₀_mem).2.2
  have hQ₁₂_ne : Q x₁ ≠ Q x₂ := fun h ↦ hx₁₂ (hQ_inj h)
  have hC_val : C = pmfChernoffInfo (Q x₁) (Q x₂) := hpair₀_min
  have hC_pos : 0 < C := hC_val ▸ pmfChernoffInfo_pos_of_ne (hQ x₁) (hQ x₂) hQ₁₂_ne
  obtain ⟨Pstar, _, hPstar_kl1, hPstar_kl2⟩ :=
    exists_chernoffInfo_tilted_eq (hQ x₁) (hQ x₂) hQ₁₂_ne
  rw [← hC_val] at hPstar_kl1 hPstar_kl2
  let tSeq : ℕ → ℝ := fun m ↦ min 1 (3 / (C * Real.sqrt ((m : ℝ) + 1)))
  have ht_mem : ∀ m : ℕ, 0 ≤ tSeq m ∧ tSeq m ≤ 1 := fun m ↦
    ⟨le_min zero_le_one (by positivity), min_le_left _ _⟩
  let aSeq : ℕ → ℝ≥0 := fun m ↦ ⟨1 - tSeq m, sub_nonneg.2 (ht_mem m).2⟩
  let bSeq : ℕ → ℝ≥0 := fun m ↦ ⟨tSeq m, (ht_mem m).1⟩
  have hab : ∀ m, aSeq m + bSeq m = 1 := fun m ↦ Subtype.ext (sub_add_cancel 1 (tSeq m))
  let Rseq : ℕ → PMF Y := fun m ↦ Pstar.mix (hab m) (Q x₁)
  have hR_toReal : ∀ (m : ℕ) (y : Y),
      (Rseq m).toProbDist y =
        (1 - tSeq m) * Pstar.toProbDist y + tSeq m * (Q x₁).toProbDist y := fun m y ↦ by
    dsimp only [Rseq]
    rw [PMF.toProbDist_apply, PMF.mix_apply (hab m) Pstar (Q x₁) y,
      ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.coe_ne_top (Pstar.apply_ne_top y))
        (ENNReal.mul_ne_top ENNReal.coe_ne_top ((Q x₁).apply_ne_top y)),
      ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.coe_toReal, ENNReal.coe_toReal]
    rfl
  have hR_conv : ∀ m : ℕ,
      discreteKLDiv (Rseq m).toProbDist (Q x₁).toProbDist ≤ (1 - tSeq m) * C := fun m ↦ by
    have hkl := klDiv_smul_add_smul_le_add (hab := hab m)
      (μ₁ := Pstar.toMeasure) (μ₂ := (Q x₁).toMeasure)
      (ν₁ := (Q x₁).toMeasure) (ν₂ := (Q x₁).toMeasure)
    rw [← PMF.toMeasure_mix (hab m) Pstar (Q x₁), ← add_smul,
      show aSeq m + bSeq m = 1 from hab m, one_smul, klDiv_self, mul_zero, add_zero] at hkl
    have hkl_ne_top : klDiv Pstar.toMeasure (Q x₁).toMeasure ≠ ∞ := by
      refine klDiv_ne_top (Measure.AbsolutelyContinuous.mk fun s _ hqs ↦ ?_)
        Integrable.of_finite
      have hemp : s = ∅ := by
        ext y
        simp only [Set.mem_empty_iff_false, iff_false]
        intro hys
        have := (measure_mono (Set.singleton_subset_iff.2 hys)).trans_eq hqs
        rw [nonpos_iff_eq_zero,
          (Q x₁).toMeasure_apply_singleton y (measurableSet_singleton y)] at this
        exact (hQ x₁ y).ne' this
      simp [hemp]
    have hR_ne_top : klDiv (Rseq m).toMeasure (Q x₁).toMeasure ≠ ∞ := by
      refine klDiv_ne_top (Measure.AbsolutelyContinuous.mk fun s _ hqs ↦ ?_)
        Integrable.of_finite
      have hemp : s = ∅ := by
        ext y
        simp only [Set.mem_empty_iff_false, iff_false]
        intro hys
        have := (measure_mono (Set.singleton_subset_iff.2 hys)).trans_eq hqs
        rw [nonpos_iff_eq_zero,
          (Q x₁).toMeasure_apply_singleton y (measurableSet_singleton y)] at this
        exact (hQ x₁ y).ne' this
      simp [hemp]
    have htr := (ENNReal.toReal_le_toReal hR_ne_top
      (ENNReal.mul_ne_top ENNReal.coe_ne_top hkl_ne_top)).2 hkl
    rw [ENNReal.toReal_mul, ENNReal.coe_toReal,
      ← discreteKLDiv_toProbDist_eq_toReal_klDiv (hQ x₁),
      ← discreteKLDiv_toProbDist_eq_toReal_klDiv (hQ x₁)] at htr
    change discreteKLDiv (Rseq m).toProbDist (Q x₁).toProbDist ≤
      (1 - tSeq m) * discreteKLDiv Pstar.toProbDist (Q x₁).toProbDist at htr
    rwa [hPstar_kl1] at htr
  choose Pseq hPseq_mem _ hPseq_l1 using fun m : ℕ ↦
    exists_empiricalTypes_absolutelyContinuous_l1_le (Rseq m).toMeasure.toProbabilityMeasure m
  let Pm : ℕ → PMF Y := fun m ↦ (Pseq m : Measure Y).toPMF
  have hPm_l1 : ∀ m : ℕ,
      ∑ y : Y, |((Pm m) y).toReal - ((Rseq m) y).toReal| ≤
        (Fintype.card Y : ℝ) / ((m : ℝ) + 1) := fun m ↦ by
    refine (Finset.sum_congr rfl fun y _ ↦ ?_).trans_le (hPseq_l1 m)
    rw [Measure.real, Measure.real, Measure.toPMF_apply]
    congr 1
    simp [(Rseq m).toMeasure_apply_singleton y (measurableSet_singleton y)]
  have ht_lim : Tendsto tSeq atTop (𝓝 0) := by
    have hq : Tendsto (fun m : ℕ ↦ 3 / (C * Real.sqrt ((m : ℝ) + 1))) atTop (𝓝 0) := by
      have hsq : Tendsto (fun m : ℕ ↦ Real.sqrt ((m : ℝ) + 1)) atTop atTop :=
        Real.tendsto_sqrt_atTop.comp
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      exact tendsto_const_nhds.div_atTop (hsq.const_mul_atTop hC_pos)
    simpa [tSeq, min_eq_right zero_le_one] using (tendsto_const_nhds (x := (1 : ℝ))).min hq
  have hR_lim : ∀ y : Y, Tendsto (fun m : ℕ ↦ (Rseq m).toProbDist y) atTop
      (𝓝 (Pstar.toProbDist y)) := fun y ↦ by
    simp_rw [hR_toReal]
    have h1 : Tendsto (fun m : ℕ ↦ (1 - tSeq m) * Pstar.toProbDist y +
        tSeq m * (Q x₁).toProbDist y) atTop
        (𝓝 ((1 - 0) * Pstar.toProbDist y + 0 * (Q x₁).toProbDist y)) :=
      ((tendsto_const_nhds.sub ht_lim).mul_const _).add (ht_lim.mul_const _)
    simpa using h1
  have hPm_lim : ∀ y : Y, Tendsto (fun m : ℕ ↦ (Pm m).toProbDist y) atTop
      (𝓝 (Pstar.toProbDist y)) := fun y ↦ by
    have hdiff : Tendsto (fun m : ℕ ↦ (Pm m).toProbDist y - (Rseq m).toProbDist y) atTop (𝓝 0) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero (g := fun m : ℕ ↦ (Fintype.card Y : ℝ) / ((m : ℝ) + 1))
        (fun _ ↦ norm_nonneg _) (fun m ↦ ?_) ?_
      · simpa only [sub_zero, Real.norm_eq_abs, PMF.toProbDist_apply] using
          (Finset.single_le_sum (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ y)).trans (hPm_l1 m)
      · simpa only [div_eq_mul_inv, one_mul, mul_zero] using
          (tendsto_const_nhds (x := (Fintype.card Y : ℝ))).mul
            tendsto_one_div_add_atTop_nhds_zero_nat
    simpa using hdiff.add (hR_lim y)
  have hPm_kl2 : Tendsto (fun m : ℕ ↦ secondMinKLDiv Q (Pm m)) atTop (𝓝 C) := by
    have hPstar_sec : secondMinKLDiv Q Pstar ≤ C := by
      rw [secondMinKLDiv_def]
      refine (Finset.inf'_le _ hpair₀_mem).trans_eq ?_
      rw [hPstar_kl1, hPstar_kl2, max_self]
    have hPstar_ge : C ≤ secondMinKLDiv Q Pstar := by
      have hC_eq_inf : C = ⨅ P : PMF Y, secondMinKLDiv Q P := by
        dsimp only [C]
        exact (iInf_secondMinKLDiv_eq_min_pmfChernoffInfo Q hQ).symm
      rw [hC_eq_inf]
      exact ciInf_le (bddBelow_secondMinKLDiv Q hQ) Pstar
    rw [← le_antisymm hPstar_sec hPstar_ge, ← secondMinKLDivVec_eq Q hQ Pstar]
    simp_rw [← secondMinKLDivVec_eq Q hQ]
    exact ((continuous_secondMinKLDivVec Q).tendsto Pstar.toProbDist).comp
      (tendsto_pi_nhds.2 hPm_lim)
  have hev_mem : ∀ᶠ m : ℕ in atTop, Pseq m ∈ tildeSet m := by
    let δ : ℕ → ℝ := fun m ↦ (Fintype.card Y : ℝ) / ((m : ℝ) + 1)
    have hδ_pos : ∀ m : ℕ, 0 < δ m := fun m ↦ by
      have hcard : 0 < Fintype.card Y := Fintype.card_pos
      positivity
    have hδ_lim : Tendsto δ atTop (𝓝 0) := by
      simpa only [δ, div_eq_mul_inv, one_mul, mul_zero] using
        (tendsto_const_nhds (x := (Fintype.card Y : ℝ))).mul
          tendsto_one_div_add_atTop_nhds_zero_nat
    have hev_exp : ∀ᶠ m : ℕ in atTop, δ m ≤ Real.exp (-1) :=
      hδ_lim.eventually (ge_mem_nhds (Real.exp_pos (-1)))
    have hev_t : ∀ᶠ m : ℕ in atTop, 3 / (C * Real.sqrt ((m : ℝ) + 1)) ≤ 1 := by
      have hsq : Tendsto (fun m : ℕ ↦ 3 / (C * Real.sqrt ((m : ℝ) + 1))) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          ((Real.tendsto_sqrt_atTop.comp
            (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)).const_mul_atTop hC_pos)
      exact hsq.eventually (ge_mem_nhds zero_lt_one)
    have hev_err : ∀ᶠ m : ℕ in atTop,
        Real.sqrt ((m : ℝ) + 1) *
          ((Fintype.card Y : ℝ) * (-δ m * Real.log (δ m)) +
            δ m * (∑ y : Y, |Real.log (Q x₁ y).toReal|)) ≤ 1 :=
      (tendsto_sqrt_mul_klModulus (Y := Y)
        (∑ y : Y, |Real.log (Q x₁ y).toReal|)).eventually (ge_mem_nhds zero_lt_one)
    filter_upwards [hev_exp, hev_t, hev_err] with m hm_exp hm_t hm_err
    refine ⟨hPseq_mem m, ?_⟩
    have hC_le_Cseq : C ≤ Cseq m := by
      have hne_m : (empiricalTypes Y m).Nonempty := empiricalTypes_nonempty m
      have hC_eq_inf : C = ⨅ P : PMF Y, secondMinKLDiv Q P := by
        dsimp only [C]
        exact (iInf_secondMinKLDiv_eq_min_pmfChernoffInfo Q hQ).symm
      dsimp only [Cseq]
      refine le_csInf (hne_m.image _) ?_
      rintro _ ⟨P, _, rfl⟩
      exact hC_eq_inf ▸ ciInf_le (bddBelow_secondMinKLDiv Q hQ) _
    have hdiff := abs_discreteKLDiv_sub_le (p := Pm m) (r := Rseq m) (q := Q x₁)
      (hQ x₁) (hδ_pos m) hm_exp (hPm_l1 m)
    have hkl_Pm_le : discreteKLDiv (Pm m).toProbDist (Q x₁).toProbDist ≤
        discreteKLDiv (Rseq m).toProbDist (Q x₁).toProbDist +
          ((Fintype.card Y : ℝ) * (-δ m * Real.log (δ m)) +
            δ m * (∑ y : Y, |Real.log (Q x₁ y).toReal|)) :=
      sub_le_iff_le_add'.1 ((le_abs_self (discreteKLDiv (Pm m).toProbDist (Q x₁).toProbDist -
        discreteKLDiv (Rseq m).toProbDist (Q x₁).toProbDist)).trans hdiff)
    have hsq_pos : 0 < Real.sqrt ((m : ℝ) + 1) := Real.sqrt_pos.2 (by positivity)
    have hR_bound : discreteKLDiv (Rseq m).toProbDist (Q x₁).toProbDist ≤
        C - 3 * (Real.sqrt ((m : ℝ) + 1))⁻¹ := by
      have ht_eq : tSeq m = 3 / (C * Real.sqrt ((m : ℝ) + 1)) := min_eq_right hm_t
      refine (hR_conv m).trans_eq ?_
      rw [ht_eq]
      field_simp [hC_pos.ne', hsq_pos.ne']
    have herr_div : (Fintype.card Y : ℝ) * (-δ m * Real.log (δ m)) +
        δ m * (∑ y : Y, |Real.log (Q x₁ y).toReal|) ≤ (Real.sqrt ((m : ℝ) + 1))⁻¹ :=
      ((le_div_iff₀ hsq_pos).2 (by simpa [mul_comm] using hm_err)).trans_eq (one_div _)
    have hfirst_le : firstMinKLDiv Q (Pm m) ≤
        discreteKLDiv (Pm m).toProbDist (Q x₁).toProbDist :=
      Finset.inf'_le (f := fun x : X ↦ discreteKLDiv (Pm m).toProbDist (Q x).toProbDist)
        (Finset.mem_univ x₁)
    have hx_nn : 0 ≤ (Real.sqrt ((m : ℝ) + 1))⁻¹ := by positivity
    change firstMinKLDiv Q (Pm m) ≤ Cseq m - (Real.sqrt (m + 1 : ℝ))⁻¹
    linarith
  have hCseq_le :
      Tendsto
        (fun m : ℕ ↦
          sInf ((fun P : ProbabilityMeasure Y ↦ secondMinKLDiv Q (P : Measure Y).toPMF) ''
            tildeSet m))
        atTop (𝓝 C) := by
    have hlower : ∀ m : ℕ,
        Pseq m ∈ tildeSet m →
        C ≤ sInf ((fun P : ProbabilityMeasure Y ↦ secondMinKLDiv Q (P : Measure Y).toPMF) ''
          tildeSet m) := fun m hm_mem ↦ by
      have hC_eq_inf : C = ⨅ P : PMF Y, secondMinKLDiv Q P := by
        dsimp only [C]
        exact (iInf_secondMinKLDiv_eq_min_pmfChernoffInfo Q hQ).symm
      refine le_csInf (Set.Nonempty.image _ ⟨Pseq m, hm_mem⟩) ?_
      rintro _ ⟨P, _, rfl⟩
      exact hC_eq_inf ▸ ciInf_le (bddBelow_secondMinKLDiv Q hQ) _
    have hupper : ∀ m : ℕ,
        Pseq m ∈ tildeSet m →
        sInf ((fun P : ProbabilityMeasure Y ↦ secondMinKLDiv Q (P : Measure Y).toPMF) ''
            tildeSet m) ≤
          secondMinKLDiv Q (Pm m) := fun m hm_mem ↦
      csInf_le (bddBelow_secondMinKLDiv_image Q hQ _) ⟨Pseq m, hm_mem, rfl⟩
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hPm_kl2
      (hev_mem.mono hlower) (hev_mem.mono hupper)
  exact hCseq_le

end MultiHypothesis

/-! ### Non-vacuity witness -/

section Witness

private noncomputable def boolBernoulliPMF' (a : ℝ≥0) (ha : a ≤ 1) : PMF Bool :=
  PMF.ofFintype (fun b : Bool ↦ if b then (a : ℝ≥0∞) else ((1 - a : ℝ≥0) : ℝ≥0∞)) (by
    rw [Fintype.sum_bool]
    simp only [↓reduceIte, Bool.false_eq_true, ← ENNReal.coe_add, add_tsub_cancel_of_le ha,
      ENNReal.coe_one])

private lemma boolBernoulliPMF'_toReal_true {a : ℝ≥0} (ha : a ≤ 1) :
    (boolBernoulliPMF' a ha true).toReal = a := by
  simp [boolBernoulliPMF']

private lemma boolBernoulliPMF'_pos {a : ℝ≥0} (ha0 : 0 < a) (ha1 : a < 1) (b : Bool) :
    0 < boolBernoulliPMF' a ha1.le b := by
  cases b
  · simp [boolBernoulliPMF', ha1]
  · simp [boolBernoulliPMF', ha0]

/-- Concrete three-hypothesis witness on `Fin 3 → PMF Bool` exhibiting strictly positive
minimax Chernoff rate `0 < ⨅ P, secondMinKLDiv Q P = min_{x ≠ x'} C(Q_x ‖ Q_{x'})`. -/
theorem exists_fin_three_secondMinKLDiv_witness :
    ∃ Q : Fin 3 → PMF Bool,
      (∀ x y, 0 < Q x y) ∧ Function.Injective Q ∧
      0 < ⨅ P : PMF Bool, secondMinKLDiv Q P ∧
      (⨅ P : PMF Bool, secondMinKLDiv Q P) =
        let _ := Classical.decEq (Fin 3)
        Finset.univ.offDiag.inf'
          ((exists_pair_ne (Fin 3)).elim fun x₁ ⟨x₂, hne⟩ ↦
            ⟨(x₁, x₂), Finset.mem_offDiag.2 ⟨Finset.mem_univ _, Finset.mem_univ _, hne⟩⟩)
          fun pair : Fin 3 × Fin 3 ↦ pmfChernoffInfo (Q pair.1) (Q pair.2) := by
  have h15 : (1 / 5 : ℝ≥0) ≤ 1 := by exact_mod_cast (by norm_num : (1 / 5 : ℝ) ≤ 1)
  have h12 : (1 / 2 : ℝ≥0) ≤ 1 := by exact_mod_cast (by norm_num : (1 / 2 : ℝ) ≤ 1)
  have h45 : (4 / 5 : ℝ≥0) ≤ 1 := by exact_mod_cast (by norm_num : (4 / 5 : ℝ) ≤ 1)
  let Q : Fin 3 → PMF Bool := fun i ↦ match i with
    | 0 => boolBernoulliPMF' (1 / 5) h15
    | 1 => boolBernoulliPMF' (1 / 2) h12
    | 2 => boolBernoulliPMF' (4 / 5) h45
  have hQ_pos : ∀ x y, 0 < Q x y := fun x y ↦ by
    fin_cases x
    · exact boolBernoulliPMF'_pos (by norm_num) (by norm_num) y
    · exact boolBernoulliPMF'_pos (by norm_num) (by norm_num) y
    · exact boolBernoulliPMF'_pos (by norm_num) (by norm_num) y
  have hQ_inj : Function.Injective Q := fun x₁ x₂ hx ↦ by
    have ht := congrArg (fun r : PMF Bool ↦ (r true).toReal) hx
    fin_cases x₁ <;> fin_cases x₂ <;>
      simp [Q, boolBernoulliPMF'_toReal_true] at ht ⊢
    all_goals norm_num at ht
  have hid := iInf_secondMinKLDiv_eq_min_pmfChernoffInfo Q hQ_pos
  have hpos : 0 < ⨅ P : PMF Bool, secondMinKLDiv Q P := by
    rw [hid]
    classical
    obtain ⟨pair, hpair, hmin⟩ := Finset.exists_mem_eq_inf' offDiag_univ_nonempty
      (fun pair : Fin 3 × Fin 3 ↦ pmfChernoffInfo (Q pair.1) (Q pair.2))
    rw [hmin]
    exact pmfChernoffInfo_pos_of_ne (hQ_pos pair.1) (hQ_pos pair.2)
      fun h ↦ (Finset.mem_offDiag.1 hpair).2.2 (hQ_inj h)
  exact ⟨Q, hQ_pos, hQ_inj, hpos, hid⟩

end Witness

end InformationTheory
