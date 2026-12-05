module

public import PaperLib.Probability.Control.SemiMarkov.Kernel

import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Countable-State Semi-Markov Decision Processes and Controlled Ionescu--Tulcea Trajectories

This module completes the projective uniqueness and sample-path strict jump-epoch monotonicity
theory of countable-state semi-Markov trajectory laws, and develops the transition kernels,
controlled Kitaev trajectory spaces, pre-decision histories, deterministic history-dependent and
stationary policies, and Ionescu--Tulcea trajectory measures of countable-state semi-Markov
decision processes (SMDPs).

## Main declarations

* `PaperLib.ProbabilityTheory.IsSemiMarkovKernel.eq_trajLaw_of_cond`,
  `PaperLib.ProbabilityTheory.IsSemiMarkovKernel.trajLaw_sojourn_eq_zero`,
  `PaperLib.ProbabilityTheory.IsSemiMarkovKernel.ae_trajLaw_sojourn_pos`,
  `PaperLib.ProbabilityTheory.IsSemiMarkovKernel.ae_trajLaw_strictMono_jumpEpoch`,
  `PaperLib.ProbabilityTheory.IsSemiMarkovKernel.ae_trajLaw_continuousState_jumpEpoch_eq`:
  projective uniqueness and almost-sure strict jump-epoch monotonicity of `trajLaw`.
* `PaperLib.ProbabilityTheory.smdpRow`, `PaperLib.ProbabilityTheory.IsSMDPKernel`,
  `PaperLib.ProbabilityTheory.IsRegularSMDPKernel`,
  `PaperLib.ProbabilityTheory.smdpSurvivalIntegral`,
  `PaperLib.ProbabilityTheory.smdpLaplace`: SMDP row kernels, uniform positive-sojourn regularity,
  survival Laplace integrals, and Laplace--Stieltjes transition weights.
* `PaperLib.ProbabilityTheory.SMDPPair`, `PaperLib.ProbabilityTheory.SMDPCoord`,
  `PaperLib.ProbabilityTheory.SMDPPath`, `PaperLib.ProbabilityTheory.SMDPHist`,
  `PaperLib.ProbabilityTheory.smdpHistLastState`, `PaperLib.ProbabilityTheory.smdpState`,
  `PaperLib.ProbabilityTheory.smdpAction`, `PaperLib.ProbabilityTheory.smdpSojourn`,
  `PaperLib.ProbabilityTheory.smdpJumpEpoch`, `PaperLib.ProbabilityTheory.smdpHistory`,
  `PaperLib.ProbabilityTheory.smdpContinuousState`,
  `PaperLib.ProbabilityTheory.smdpContinuousAction`, `PaperLib.ProbabilityTheory.smdpShift`:
  controlled Kitaev trajectory space, pre-decision histories, coordinate and continuous-time
  observables, and the one-step trajectory shift.
* `PaperLib.ProbabilityTheory.IsSMDPPolicy`, `PaperLib.ProbabilityTheory.IsSMDPStationary`,
  `PaperLib.ProbabilityTheory.smdpStationaryPolicy`,
  `PaperLib.ProbabilityTheory.IsSMDPKernel.smdpTrajKernelFamily`,
  `PaperLib.ProbabilityTheory.IsSMDPKernel.smdpTrajLaw`: deterministic history-dependent and
  stationary policies and their Ionescu--Tulcea trajectory laws.

## References

* M. L. Puterman, *Markov Decision Processes*, Wiley (1994), DOI `10.1002/9780470316887`.
* N. Limnios and G. Oprişan, *Semi-Markov Processes and Reliability*, Birkhäuser Boston (2001),
  DOI `10.1007/978-1-4612-0161-8`.
* Y. Huang and X. Guo, *Finite horizon semi-Markov decision processes with application to
  maintenance systems*, European Journal of Operational Research (2011), zbMATH `1237.90249`.
-/

public section

noncomputable section

open Filter Function MeasureTheory Preorder Set _root_.ProbabilityTheory
open scoped ENNReal NNReal _root_.ProbabilityTheory Topology

namespace PaperLib.ProbabilityTheory

universe u

private lemma compMeasure_dirac {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (κ : Kernel X Y) (x : X) : κ ∘ₘ Measure.dirac x = κ x := by
  ext s hs
  rw [Measure.bind_apply hs (Kernel.measurable _).aemeasurable,
    lintegral_dirac' _ (Kernel.measurable_coe _ hs)]

/-! ### 1. Projective uniqueness and sample-path regularity of semi-Markov trajectory laws -/

section SemiMarkovUniquenessAndPaths

section SamplePathStrictMono

variable {S : Type*} [MeasurableSpace S] [DiscreteMeasurableSpace S]

namespace IsSemiMarkovKernel

variable {Q : ℝ≥0 → S → S → ℝ}

/-- Every positive-index sojourn time `T_{n+1}` has probability `0` of vanishing under
`hQ.trajLaw i`. -/
theorem trajLaw_sojourn_eq_zero (hQ : IsSemiMarkovKernel Q) (i : S) (n : ℕ) :
    hQ.trajLaw i {ω | semiMarkovSojourn (n + 1) ω = 0} = 0 := by
  have hproj : Measurable (fun ω : SemiMarkovPath S ↦ (semiMarkovHistory n ω, ω (n + 1))) :=
    (measurable_semiMarkovHistory n).prodMk (measurable_pi_apply (n + 1))
  have hset : {ω : SemiMarkovPath S | semiMarkovSojourn (n + 1) ω = 0} =
      (fun ω ↦ (semiMarkovHistory n ω, ω (n + 1))) ⁻¹'
        (Set.univ ×ˢ (({0} : Set ℝ≥0) ×ˢ (Set.univ : Set S))) := by ext ω; simp
  rw [hset, ← Measure.map_apply hproj
      (MeasurableSet.univ.prod ((measurableSet_singleton (0 : ℝ≥0)).prod MeasurableSet.univ)),
    hQ.map_history_succ_trajLaw,
    Measure.compProd_apply_prod MeasurableSet.univ
      ((measurableSet_singleton (0 : ℝ≥0)).prod MeasurableSet.univ)]
  simp [hQ.trajKernelFamily_apply]

/-- Under `hQ.trajLaw i`, all sojourn times `T_{n+1}` (`n : ℕ`) are almost surely strictly
positive. -/
theorem ae_trajLaw_sojourn_pos (hQ : IsSemiMarkovKernel Q) (i : S) :
    ∀ᵐ ω ∂(hQ.trajLaw i), ∀ n : ℕ, 0 < semiMarkovSojourn (n + 1) ω := by
  rw [ae_all_iff]
  intro n
  rw [ae_iff]
  have hset : {ω : SemiMarkovPath S | ¬ 0 < semiMarkovSojourn (n + 1) ω} =
      {ω | semiMarkovSojourn (n + 1) ω = 0} := by ext ω; simp [pos_iff_ne_zero]
  rw [hset]
  exact hQ.trajLaw_sojourn_eq_zero i n

/-- Under `hQ.trajLaw i`, the sequence of jump epochs `n ↦ S_n(ω)` is almost surely strictly
increasing. -/
theorem ae_trajLaw_strictMono_jumpEpoch (hQ : IsSemiMarkovKernel Q) (i : S) :
    ∀ᵐ ω ∂(hQ.trajLaw i), StrictMono fun n : ℕ ↦ semiMarkovJumpEpoch n ω := by
  filter_upwards [hQ.ae_trajLaw_sojourn_pos i] with ω hpos
  refine strictMono_nat_of_lt_succ fun n ↦ ?_
  rw [semiMarkovJumpEpoch_succ]
  exact lt_add_of_pos_right _ (hpos n)

/-- Under `hQ.trajLaw i`, at every jump epoch `S_n(ω)` the continuous-time process `X(S_n(ω))(ω)`
almost surely equals the embedded state `X_n(ω)`. -/
theorem ae_trajLaw_continuousState_jumpEpoch_eq (hQ : IsSemiMarkovKernel Q) (i : S) :
    ∀ᵐ ω ∂(hQ.trajLaw i), ∀ n : ℕ,
      semiMarkovContinuousState ω (semiMarkovJumpEpoch n ω) = semiMarkovState n ω := by
  filter_upwards [hQ.ae_trajLaw_strictMono_jumpEpoch i] with ω hstrict n
  exact semiMarkovContinuousState_eq_of_mem_Ico ω ⟨le_rfl, hstrict (Nat.lt_succ_self n)⟩

/-- Embedded Markov chain cylinder transition law: under `hQ.trajLaw i`, the joint probability of
`H_n ∈ A` and `X_{n+1} = j` integrates `hQ.limitProb j` against the history marginal. -/
theorem trajLaw_history_inter_state_eq (hQ : IsSemiMarkovKernel Q) (i : S) (n : ℕ)
    {A : Set (SemiMarkovHist S n)} (hA : MeasurableSet A) (j : S) :
    hQ.trajLaw i {ω | semiMarkovHistory n ω ∈ A ∧ semiMarkovState (n + 1) ω = j} =
      ∫⁻ h in A, ENNReal.ofReal (hQ.limitProb j (semiMarkovHistLastState h))
        ∂((hQ.trajLaw i).map (semiMarkovHistory n)) := by
  have hproj : Measurable (fun ω : SemiMarkovPath S ↦ (semiMarkovHistory n ω, ω (n + 1))) :=
    (measurable_semiMarkovHistory n).prodMk (measurable_pi_apply (n + 1))
  have hset : {ω : SemiMarkovPath S | semiMarkovHistory n ω ∈ A ∧ semiMarkovState (n + 1) ω = j} =
      (fun ω ↦ (semiMarkovHistory n ω, ω (n + 1))) ⁻¹' (A ×ˢ (Set.univ ×ˢ {j})) := by ext ω; simp
  rw [hset,
    ← Measure.map_apply hproj (hA.prod (MeasurableSet.univ.prod (measurableSet_singleton j))),
    hQ.map_history_succ_trajLaw,
    Measure.compProd_apply_prod hA (MeasurableSet.univ.prod (measurableSet_singleton j))]
  refine setLIntegral_congr_fun hA fun h _ ↦ ?_
  rw [hQ.trajKernelFamily_apply, hQ.stepKernel_prod_singleton _ j MeasurableSet.univ,
    hQ.sojournMeasure_univ]

end IsSemiMarkovKernel

end SamplePathStrictMono

section ProjectiveUniquenessPiSystem

variable {S : Type*} [MeasurableSpace S]

private lemma isPiSystem_hist_prod_Iic_singleton (n : ℕ) :
    IsPiSystem {D : Set (SemiMarkovHist S n × (ℝ≥0 × S)) |
      D = ∅ ∨ ∃ (A : Set (SemiMarkovHist S n)) (t : ℝ≥0) (j : S),
        MeasurableSet A ∧ D = A ×ˢ (Set.Iic t ×ˢ {j})} := by
  rintro D₁ (rfl | ⟨A₁, t₁, j₁, hA₁, rfl⟩) D₂ (rfl | ⟨A₂, t₂, j₂, hA₂, rfl⟩) _
  · exact Or.inl (Set.empty_inter _)
  · exact Or.inl (Set.empty_inter _)
  · exact Or.inl (Set.inter_empty _)
  · by_cases hj : j₁ = j₂
    · subst hj
      refine Or.inr ⟨A₁ ∩ A₂, min t₁ t₂, j₁, hA₁.inter hA₂, ?_⟩
      ext ⟨h, t, j⟩; simp [and_assoc, and_left_comm, and_comm]
    · refine Or.inl ?_
      ext ⟨h, t, j⟩
      simp only [Set.mem_inter_iff, Set.mem_prod, Set.mem_singleton_iff, Set.mem_empty_iff_false,
        iff_false, not_and]
      rintro ⟨_, _, hj₁⟩ _ _ hj₂
      exact hj (hj₁.symm.trans hj₂)

end ProjectiveUniquenessPiSystem

section ProjectiveUniqueness

variable {S : Type*} [Countable S] [MeasurableSpace S] [DiscreteMeasurableSpace S]

private lemma generateFrom_hist_prod_Iic_singleton (n : ℕ) :
    (inferInstance : MeasurableSpace (SemiMarkovHist S n × (ℝ≥0 × S))) =
      MeasurableSpace.generateFrom
        {D : Set (SemiMarkovHist S n × (ℝ≥0 × S)) |
          D = ∅ ∨ ∃ (A : Set (SemiMarkovHist S n)) (t : ℝ≥0) (j : S),
            MeasurableSet A ∧ D = A ×ˢ (Set.Iic t ×ˢ {j})} := by
  let C : Set (Set (SemiMarkovHist S n × (ℝ≥0 × S))) :=
    {D | D = ∅ ∨ ∃ (A : Set (SemiMarkovHist S n)) (t : ℝ≥0) (j : S),
      MeasurableSet A ∧ D = A ×ˢ (Set.Iic t ×ˢ {j})}
  apply le_antisymm
  · refine sup_le ?_ ?_
    · rw [MeasurableSpace.comap_le_iff_le_map]
      intro A hA
      have huniv : Prod.fst ⁻¹' A =
          ⋃ (k : ℕ) (j : S), A ×ˢ (Set.Iic (k : ℝ≥0) ×ˢ ({j} : Set S)) := by
        ext ⟨h, t, j⟩
        simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_prod, Set.mem_Iic,
          Set.mem_singleton_iff]
        exact ⟨fun hh ↦ let ⟨k, hk⟩ := exists_nat_ge t; ⟨k, j, hh, hk, rfl⟩,
          fun ⟨_, _, hh, _, _⟩ ↦ hh⟩
      change MeasurableSet[MeasurableSpace.generateFrom C] (Prod.fst ⁻¹' A)
      rw [huniv]
      exact MeasurableSet.iUnion fun k ↦ MeasurableSet.iUnion fun j ↦
        MeasurableSpace.measurableSet_generateFrom (Or.inr ⟨A, k, j, hA, rfl⟩)
    · rw [MeasurableSpace.comap_le_iff_le_map]
      refine sup_le ?_ ?_
      · have hborel : (NNReal.measurableSpace : MeasurableSpace ℝ≥0) = borel ℝ≥0 :=
          BorelSpace.measurable_eq
        rw [hborel, borel_eq_generateFrom_Iic ℝ≥0, MeasurableSpace.comap_generateFrom]
        refine MeasurableSpace.generateFrom_le ?_
        rintro _ ⟨_, ⟨t, rfl⟩, rfl⟩
        change MeasurableSet[MeasurableSpace.generateFrom C] ((Prod.fst ∘ Prod.snd) ⁻¹' Set.Iic t)
        have hpre : ((Prod.fst ∘ Prod.snd) ⁻¹' Set.Iic t :
            Set (SemiMarkovHist S n × (ℝ≥0 × S))) =
            ⋃ j : S, Set.univ ×ˢ (Set.Iic t ×ˢ ({j} : Set S)) := by ext ⟨h, s, j⟩; simp
        rw [hpre]
        exact MeasurableSet.iUnion fun j ↦
          MeasurableSpace.measurableSet_generateFrom (Or.inr ⟨Set.univ, t, j, .univ, rfl⟩)
      · rw [MeasurableSpace.comap_le_iff_le_map]
        intro B _
        change MeasurableSet[MeasurableSpace.generateFrom C] ((Prod.snd ∘ Prod.snd) ⁻¹' B)
        have hpre : ((Prod.snd ∘ Prod.snd) ⁻¹' B :
            Set (SemiMarkovHist S n × (ℝ≥0 × S))) =
            ⋃ (j : B) (k : ℕ), Set.univ ×ˢ (Set.Iic (k : ℝ≥0) ×ˢ ({(j : S)} : Set S)) := by
          ext ⟨h, s, j⟩
          simp only [Function.comp_apply, Set.mem_preimage, Set.mem_iUnion, Set.mem_prod,
            Set.mem_univ, Set.mem_Iic, Set.mem_singleton_iff, true_and, Subtype.exists]
          exact ⟨fun hj ↦ let ⟨k, hk⟩ := exists_nat_ge s; ⟨j, hj, k, hk, rfl⟩,
            fun ⟨_j', hj', _, _, hjj'⟩ ↦ hjj' ▸ hj'⟩
        rw [hpre]
        exact MeasurableSet.iUnion fun j ↦ MeasurableSet.iUnion fun k ↦
          MeasurableSpace.measurableSet_generateFrom (Or.inr ⟨Set.univ, k, j.1, .univ, rfl⟩)
  · refine MeasurableSpace.generateFrom_le ?_
    rintro D (rfl | ⟨A, t, j, hA, rfl⟩)
    · exact MeasurableSet.empty
    · exact hA.prod (measurableSet_Iic.prod (measurableSet_singleton j))

namespace IsSemiMarkovKernel

/-- **Projective uniqueness of `trajLaw`**: on a countable discrete state space `S`, `hQ.trajLaw i`
is the unique probability measure `μ` on `SemiMarkovPath S` satisfying `μ(T_0 = 0, X_0 = i) = 1`
and the one-step semi-Markov cylinder transition identity for every step `n`. -/
theorem eq_trajLaw_of_cond {Q : ℝ≥0 → S → S → ℝ} (hQ : IsSemiMarkovKernel Q) (i : S)
    (μ : Measure (SemiMarkovPath S)) [IsProbabilityMeasure μ]
    (h0 : μ {ω | semiMarkovSojourn 0 ω = 0 ∧ semiMarkovState 0 ω = i} = 1)
    (hstep : ∀ (n : ℕ) {A : Set (SemiMarkovHist S n)}, MeasurableSet A →
      ∀ (t : ℝ≥0) (j : S),
        μ {ω | semiMarkovHistory n ω ∈ A ∧
          semiMarkovSojourn (n + 1) ω ≤ t ∧ semiMarkovState (n + 1) ω = j} =
        ∫⁻ h in A, ENNReal.ofReal (Q t j (semiMarkovHistLastState h))
          ∂(μ.map (semiMarkovHistory n))) :
    μ = hQ.trajLaw i := by
  let e₀ := MeasurableEquiv.piUnique (fun k : Finset.Iic 0 ↦ SemiMarkovCoord S k.1)
  let x₀ : SemiMarkovHist S 0 := e₀.symm i
  have htraj_eq : hQ.trajLaw i = Kernel.trajFun hQ.trajKernelFamily 0 x₀ := by
    rw [hQ.trajLaw_def, Kernel.trajMeasure]
    change (Kernel.traj hQ.trajKernelFamily 0) ∘ₘ ((Measure.dirac i).map e₀.symm) = _
    rw [Measure.map_dirac' e₀.symm.measurable, compMeasure_dirac]
    rfl
  have hmarginals : ∀ n : ℕ,
      μ.map (Preorder.frestrictLe n) = (hQ.trajLaw i).map (Preorder.frestrictLe n) := by
    intro n
    induction n with
    | zero =>
      have hstate : μ.map (semiMarkovState 0) = Measure.dirac i := by
        ext B hB
        rw [Measure.map_apply (measurable_semiMarkovState 0) hB, Measure.dirac_apply' i hB]
        have hi : μ (semiMarkovState 0 ⁻¹' {i}) = 1 := by
          have hset0 : semiMarkovState (S := S) 0 ⁻¹' {i} =
              {ω | semiMarkovSojourn 0 ω = 0 ∧ semiMarkovState 0 ω = i} := by ext; simp
          rw [hset0]; exact h0
        have hic : μ (semiMarkovState 0 ⁻¹' {i})ᶜ = 0 :=
          (prob_compl_eq_zero_iff ((measurable_semiMarkovState 0) (measurableSet_singleton i))).mpr
            hi
        by_cases hm : i ∈ B
        · rw [Set.indicator_of_mem hm, Pi.one_apply]
          exact le_antisymm prob_le_one
            (hi ▸ measure_mono (Set.preimage_mono (Set.singleton_subset_iff.mpr hm)))
        · rw [Set.indicator_of_notMem hm]
          refine measure_mono_null (fun ω hω ↦ ?_) hic
          change semiMarkovState 0 ω ≠ i
          intro hωi; exact hm (hωi ▸ hω)
      have hf0 : (Preorder.frestrictLe (π := SemiMarkovCoord S) 0) =
          e₀.symm ∘ semiMarkovState 0 := by
        ext ω ⟨k, hk⟩
        obtain rfl : k = 0 := Nat.eq_zero_of_le_zero (Finset.mem_Iic.mp hk)
        rfl
      rw [hf0, ← Measure.map_map e₀.symm.measurable (measurable_semiMarkovState 0),
        ← Measure.map_map e₀.symm.measurable (measurable_semiMarkovState 0),
        hstate, hQ.map_semiMarkovState_zero_trajLaw]
    | succ n ih =>
      have hfun_hist : semiMarkovHistory (S := S) n = Preorder.frestrictLe n :=
        funext (semiMarkovHistory_def n)
      have ih_hist : μ.map (semiMarkovHistory n) = (hQ.trajLaw i).map (semiMarkovHistory n) := by
        rw [hfun_hist]; exact ih
      let hproj : SemiMarkovPath S → SemiMarkovHist S n × (ℝ≥0 × S) :=
        fun ω ↦ (semiMarkovHistory n ω, ω (n + 1))
      have hm_proj : Measurable hproj :=
        (measurable_semiMarkovHistory n).prodMk (measurable_pi_apply (n + 1))
      have hjoint : μ.map hproj = (hQ.trajLaw i).map hproj := by
        refine ext_of_generate_finite _ (generateFrom_hist_prod_Iic_singleton n)
          (isPiSystem_hist_prod_Iic_singleton n) ?_ ?_
        · rintro D (rfl | ⟨A, t, j, hA, rfl⟩)
          · simp
          · have hD : MeasurableSet (A ×ˢ (Set.Iic t ×ˢ ({j} : Set S))) :=
              hA.prod (measurableSet_Iic.prod (measurableSet_singleton j))
            rw [Measure.map_apply hm_proj hD, Measure.map_apply hm_proj hD]
            have hpre : hproj ⁻¹' (A ×ˢ (Set.Iic t ×ˢ {j})) =
                {ω | semiMarkovHistory n ω ∈ A ∧
                  semiMarkovSojourn (n + 1) ω ≤ t ∧ semiMarkovState (n + 1) ω = j} := by
              ext ω; simp [hproj]
            rw [hpre, hstep n hA t j, ih_hist,
              hQ.trajLaw_history_inter_sojourn_le_state_eq i n hA t j]
        · rw [Measure.map_apply hm_proj .univ, Measure.map_apply hm_proj .univ]; simp
      let glue : SemiMarkovHist S n × (ℝ≥0 × S) → SemiMarkovHist S (n + 1) :=
        fun p ↦ IicProdIoc n (n + 1) (p.1, MeasurableEquiv.piSingleton n p.2)
      have hm_glue : Measurable glue :=
        measurable_IicProdIoc.comp
          (measurable_fst.prodMk ((MeasurableEquiv.piSingleton n).measurable.comp measurable_snd))
      have hcomp : Preorder.frestrictLe (π := SemiMarkovCoord S) (n + 1) = glue ∘ hproj := by
        ext ω ⟨k, hk⟩
        simp only [Function.comp_apply, Preorder.frestrictLe_apply, glue, hproj, IicProdIoc_def]
        by_cases hkn : k ≤ n
        · simp [hkn, semiMarkovHistory_apply]
        · have hk_eq : k = n + 1 := by have := Finset.mem_Iic.mp hk; omega
          subst hk_eq; simp [MeasurableEquiv.piSingleton]
      rw [hcomp, ← Measure.map_map hm_glue hm_proj, ← Measure.map_map hm_glue hm_proj, hjoint]
  rw [htraj_eq]
  refine (MeasureTheory.isProjectiveLimit_nat_iff
      (Kernel.isProjectiveMeasureFamily_partialTraj hQ.trajKernelFamily x₀) μ |>.mpr
      fun n ↦ ?_).unique
    (Kernel.isProjectiveLimit_trajFun hQ.trajKernelFamily 0 x₀)
  rw [hmarginals n, htraj_eq]
  exact (Kernel.isProjectiveLimit_trajFun hQ.trajKernelFamily 0 x₀) (Finset.Iic n)

end IsSemiMarkovKernel

end ProjectiveUniqueness

section FiniteStateRegularity

variable {S : Type*}

/-- Every semi-Markov kernel on a finite state space automatically satisfies uniform
positive-sojourn regularity. -/
theorem IsSemiMarkovKernel.isRegularSemiMarkovKernel_of_finite [Finite S]
    {Q : ℝ≥0 → S → S → ℝ} (hQ : IsSemiMarkovKernel Q) :
    IsRegularSemiMarkovKernel Q := by
  classical
  let _ : Fintype S := Fintype.ofFinite S
  have hrc : ∀ i : S, ∃ δ : ℝ≥0, 0 < δ ∧ ∑' j : S, Q δ j i ≤ 1 - (1 / 2 : ℝ) := fun i ↦ by
    have htend : Tendsto (fun s : ℝ≥0 ↦ ∑' j : S, Q s j i) (𝓝 0) (𝓝 0) := by
      have h0 : (0 : ℝ) = ∑' _ : S, (0 : ℝ) := by simp
      rw [h0]
      refine tendsto_tsum_of_dominated_convergence (hQ.summable 1 i) (fun j ↦ ?_) ?_
      · have hw := hQ.right_continuous j i 0
        have huniv : Set.Ici (0 : ℝ≥0) = Set.univ := by ext; simp
        rw [huniv, continuousWithinAt_univ] at hw
        simpa [hQ.zero j i] using hw.tendsto
      · filter_upwards [Iio_mem_nhds (zero_lt_one : (0 : ℝ≥0) < 1)] with s hs j
        rw [Real.norm_of_nonneg (hQ.nonneg s j i)]
        exact hQ.mono j i (Set.mem_Iio.mp hs).le
    obtain ⟨r, hr, hball⟩ :=
      Metric.eventually_nhds_iff.mp (Metric.tendsto_nhds.mp htend (1 / 2) (by norm_num))
    let δ : ℝ≥0 := ⟨r / 2, (half_pos hr).le⟩
    have hδ_pos : 0 < δ := NNReal.coe_pos.mpr (half_pos hr)
    have hδ_dist : dist δ 0 < r := by
      rw [NNReal.dist_eq, NNReal.coe_zero, sub_zero, abs_of_nonneg δ.coe_nonneg]
      change r / 2 < r; linarith
    have hlt : dist (∑' j : S, Q δ j i) 0 < 1 / 2 := hball hδ_dist
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (tsum_nonneg fun j ↦ hQ.nonneg δ j i)] at hlt
    exact ⟨δ, hδ_pos, by linarith⟩
  choose δ hδ_pos hδ_le using hrc
  by_cases hne : (Finset.univ : Finset S).Nonempty
  · rw [isRegularSemiMarkovKernel_iff]
    refine ⟨Finset.univ.inf' hne δ, (Finset.lt_inf'_iff hne).mpr fun i _ ↦ hδ_pos i,
      1 / 2, by norm_num, fun i ↦ ?_⟩
    exact (hQ.monotone_tsum i (Finset.inf'_le δ (Finset.mem_univ i))).trans (hδ_le i)
  · rw [isRegularSemiMarkovKernel_iff]
    exact ⟨1, zero_lt_one, 1 / 2, by norm_num, fun i ↦ (hne ⟨i, Finset.mem_univ i⟩).elim⟩

end FiniteStateRegularity

end SemiMarkovUniquenessAndPaths

/-! ### 2. SMDP row kernels, uniform regularity, survival integrals, and Laplace weights -/

section SMDPRowAndLaplace

section RowDefs

variable {S α : Type*}

/-- State-action row `(t, j, _) ↦ Q t j i a` of an SMDP transition kernel `Q`, viewed as a
semi-Markov transition kernel on `S` whose starting-state parameter is constant. -/
def smdpRow (Q : ℝ≥0 → S → S → α → ℝ) (i : S) (a : α) : ℝ≥0 → S → S → ℝ :=
  fun t j _ ↦ Q t j i a

theorem smdpRow_def (Q : ℝ≥0 → S → S → α → ℝ) (i : S) (a : α) :
    smdpRow Q i a = fun t j _ ↦ Q t j i a := by rfl

@[grind =] theorem smdpRow_apply (Q : ℝ≥0 → S → S → α → ℝ) (i : S) (a : α)
    (t : ℝ≥0) (j k : S) : smdpRow Q i a t j k = Q t j i a := by rfl

/-- Predicate stating that `Q : ℝ≥0 → S → S → α → ℝ` defines a valid semi-Markov transition row
`smdpRow Q i a` at every state `i : S` and admissible action `a ∈ adm i`. -/
def IsSMDPKernel (adm : S → Set α) (Q : ℝ≥0 → S → S → α → ℝ) : Prop :=
  ∀ i, ∀ a ∈ adm i, IsSemiMarkovKernel (smdpRow Q i a)

theorem isSMDPKernel_def (adm : S → Set α) (Q : ℝ≥0 → S → S → α → ℝ) :
    IsSMDPKernel adm Q = ∀ i, ∀ a ∈ adm i, IsSemiMarkovKernel (smdpRow Q i a) := by rfl

@[grind =] theorem isSMDPKernel_iff (adm : S → Set α) (Q : ℝ≥0 → S → S → α → ℝ) :
    IsSMDPKernel adm Q ↔ ∀ i, ∀ a ∈ adm i, IsSemiMarkovKernel (smdpRow Q i a) := by
  exact Iff.rfl

/-- Extract the semi-Markov row kernel `IsSemiMarkovKernel (smdpRow Q i a)` at an admissible pair
`a ∈ adm i`. -/
theorem IsSMDPKernel.row {adm : S → Set α} {Q : ℝ≥0 → S → S → α → ℝ}
    (hQ : IsSMDPKernel adm Q) (i : S) {a : α} (ha : a ∈ adm i) :
    IsSemiMarkovKernel (smdpRow Q i a) := hQ i a ha

/-- Explicit axiom-by-axiom characterization of `IsSMDPKernel adm Q`. -/
theorem isSMDPKernel_iff_explicit (adm : S → Set α) (Q : ℝ≥0 → S → S → α → ℝ) :
    IsSMDPKernel adm Q ↔
      ∀ i, ∀ a ∈ adm i,
        (∀ t j, 0 ≤ Q t j i a) ∧ (∀ t, ∑' j, Q t j i a ≤ 1) ∧
          (∀ j, Monotone (fun t ↦ Q t j i a)) ∧
          (∀ j t, ContinuousWithinAt (fun s : ℝ≥0 ↦ Q s j i a) (Set.Ici t) t) ∧
          (∀ j, Q 0 j i a = 0) ∧
          (∃ P : S → ℝ,
            (∀ j, Tendsto (fun t : ℝ≥0 ↦ Q t j i a) atTop (𝓝 (P j))) ∧
              Summable P ∧ ∑' j, P j = 1) := by
  refine ⟨fun hQ i a ha ↦ ?_, fun h i a ha ↦ ?_⟩
  · have hrow := (isSemiMarkovKernel_iff _).mp (hQ i a ha)
    exact ⟨fun t j ↦ hrow.1 t j i, fun t ↦ hrow.2.1 t i, fun j ↦ hrow.2.2.1 j i,
      fun j t ↦ hrow.2.2.2.1 j i t, fun j ↦ hrow.2.2.2.2.1 j i, hrow.2.2.2.2.2 i⟩
  · obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h i a ha
    exact (isSemiMarkovKernel_iff _).mpr
      ⟨fun t j _ ↦ h1 t j, fun t _ ↦ h2 t, fun j _ ↦ h3 j, fun j _ t ↦ h4 j t,
        fun j _ ↦ h5 j, fun _ ↦ h6⟩

/-- Uniform positive-sojourn regularity of an SMDP transition kernel across all admissible
state-action pairs `(i, a)` (`a ∈ adm i`). -/
def IsRegularSMDPKernel (adm : S → Set α) (Q : ℝ≥0 → S → S → α → ℝ) : Prop :=
  ∃ δ : ℝ≥0, 0 < δ ∧ ∃ ε : ℝ, 0 < ε ∧ ∀ i, ∀ a ∈ adm i, ∑' j : S, Q δ j i a ≤ 1 - ε

theorem isRegularSMDPKernel_def (adm : S → Set α) (Q : ℝ≥0 → S → S → α → ℝ) :
    IsRegularSMDPKernel adm Q =
      (∃ δ : ℝ≥0, 0 < δ ∧ ∃ ε : ℝ, 0 < ε ∧ ∀ i, ∀ a ∈ adm i, ∑' j : S, Q δ j i a ≤ 1 - ε) := by
  rfl

@[grind =] theorem isRegularSMDPKernel_iff (adm : S → Set α) (Q : ℝ≥0 → S → S → α → ℝ) :
    IsRegularSMDPKernel adm Q ↔
      ∃ δ : ℝ≥0, 0 < δ ∧ ∃ ε : ℝ, 0 < ε ∧ ∀ i, ∀ a ∈ adm i, ∑' j : S, Q δ j i a ≤ 1 - ε := by
  exact Iff.rfl

/-- Every SMDP kernel on a finite state space with finite admissible action sets automatically
satisfies `IsRegularSMDPKernel`. -/
theorem IsSMDPKernel.isRegularSMDPKernel_of_finite [Finite S] {adm : S → Set α}
    {Q : ℝ≥0 → S → S → α → ℝ} (hQ : IsSMDPKernel adm Q) (hadm : ∀ i, (adm i).Finite) :
    IsRegularSMDPKernel adm Q := by
  classical
  have hfin : Finite (Σ i : S, adm i) := by
    let _ : Fintype S := Fintype.ofFinite S
    have _ : ∀ i : S, Finite (adm i) := fun i ↦ (hadm i).to_subtype
    infer_instance
  let _ : Fintype (Σ i : S, adm i) := Fintype.ofFinite _
  have hpair : ∀ ia : (Σ i : S, adm i),
      ∃ δ : ℝ≥0, 0 < δ ∧ ∃ ε : ℝ, 0 < ε ∧ ∑' j : S, Q δ j ia.1 ia.2.1 ≤ 1 - ε := fun ia ↦ by
    obtain ⟨δ, hδ, ε, hε, hle⟩ :=
      (isRegularSemiMarkovKernel_iff _).mp (hQ.row ia.1 ia.2.2).isRegularSemiMarkovKernel_of_finite
    exact ⟨δ, hδ, ε, hε, hle ia.1⟩
  choose δ hδ ε hε hle using hpair
  by_cases hne : (Finset.univ : Finset (Σ i : S, adm i)).Nonempty
  · refine ⟨Finset.univ.inf' hne δ, (Finset.lt_inf'_iff hne).mpr fun ia _ ↦ hδ ia,
      Finset.univ.inf' hne ε, (Finset.lt_inf'_iff hne).mpr fun ia _ ↦ hε ia,
      fun i a ha ↦ ?_⟩
    let ia : Σ i : S, adm i := ⟨i, a, ha⟩
    have hmono : ∑' j : S, Q (Finset.univ.inf' hne δ) j i a ≤ ∑' j : S, Q (δ ia) j i a :=
      (hQ i a ha).monotone_tsum i (Finset.inf'_le δ (Finset.mem_univ ia))
    linarith [hle ia, Finset.inf'_le ε (Finset.mem_univ ia)]
  · exact ⟨1, zero_lt_one, 1 / 2, by norm_num, fun i a ha ↦
      (hne ⟨⟨i, a, ha⟩, Finset.mem_univ _⟩).elim⟩

/-- Expected discounted sojourn survival integral
`τ_β(i, a) = ∫_{t > 0} e^{-β t} (1 - ∑_j Q(t, j | i, a)) dt`. -/
def smdpSurvivalIntegral (Q : ℝ≥0 → S → S → α → ℝ) (β : ℝ) (i : S) (a : α) : ℝ :=
  semiMarkovSurvivalIntegral (smdpRow Q i a) β i

theorem smdpSurvivalIntegral_def (Q : ℝ≥0 → S → S → α → ℝ) (β : ℝ) (i : S) (a : α) :
    smdpSurvivalIntegral Q β i a = semiMarkovSurvivalIntegral (smdpRow Q i a) β i := by rfl

/-- Explicit integral formula over `(0, ∞)` for `smdpSurvivalIntegral`. -/
theorem smdpSurvivalIntegral_eq_integral_Ioi (Q : ℝ≥0 → S → S → α → ℝ) (β : ℝ) (i : S) (a : α) :
    smdpSurvivalIntegral Q β i a =
      ∫ t in Set.Ioi (0 : ℝ), Real.exp (-β * t) * (1 - ∑' j : S, Q t.toNNReal j i a) := by
  rw [smdpSurvivalIntegral_def, semiMarkovSurvivalIntegral_def]; rfl

/-- Explicit integral formula over `[0, ∞)` for `smdpSurvivalIntegral`. -/
theorem smdpSurvivalIntegral_eq_integral_Ici (Q : ℝ≥0 → S → S → α → ℝ) (β : ℝ) (i : S) (a : α) :
    smdpSurvivalIntegral Q β i a =
      ∫ t in Set.Ici (0 : ℝ), Real.exp (-β * t) * (1 - ∑' j : S, Q t.toNNReal j i a) := by
  rw [smdpSurvivalIntegral_def, semiMarkovSurvivalIntegral_eq_integral_Ici]; rfl

/-- Nonnegativity of `smdpSurvivalIntegral Q β i a` for every admissible action `a ∈ adm i`. -/
theorem smdpSurvivalIntegral_nonneg {adm : S → Set α} {Q : ℝ≥0 → S → S → α → ℝ}
    (hQ : IsSMDPKernel adm Q) (β : ℝ) (i : S) {a : α} (ha : a ∈ adm i) :
    0 ≤ smdpSurvivalIntegral Q β i a := by
  rw [smdpSurvivalIntegral_eq_integral_Ioi]
  exact setIntegral_nonneg measurableSet_Ioi fun t _ ↦
    mul_nonneg (Real.exp_pos _).le (sub_nonneg.mpr ((hQ i a ha).tsum_le_one t.toNNReal i))

/-- Upper bound `smdpSurvivalIntegral Q β i a ≤ 1 / β` for `0 < β` and `a ∈ adm i`. -/
theorem smdpSurvivalIntegral_le_one_div {adm : S → Set α} {Q : ℝ≥0 → S → S → α → ℝ}
    (hQ : IsSMDPKernel adm Q) {β : ℝ} (hβ : 0 < β) (i : S) {a : α} (ha : a ∈ adm i) :
    smdpSurvivalIntegral Q β i a ≤ 1 / β := by
  rw [smdpSurvivalIntegral_def, semiMarkovSurvivalIntegral_def]
  have hint := integrableOn_semiMarkovSurvival (hQ i a ha) hβ i
  have hexp : IntegrableOn (fun t : ℝ ↦ Real.exp (-β * t)) (Set.Ioi 0) volume :=
    integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hβ) 0
  refine (setIntegral_mono_on hint hexp measurableSet_Ioi fun t _ ↦
    mul_le_of_le_one_right (Real.exp_pos _).le
      (sub_le_self 1 (tsum_nonneg fun j ↦ (hQ i a ha).nonneg t.toNNReal j i))).trans_eq ?_
  rw [integral_exp_mul_Ioi (neg_lt_zero.mpr hβ) 0]
  simp only [mul_zero, Real.exp_zero]; ring

/-- Laplace--Stieltjes transition weight `q_β(j | i, a) = ∫_{[0, ∞)} e^{-β t} dQ(t, j | i, a)`
of an SMDP kernel for an admissible action `a ∈ adm i`. -/
def smdpLaplace {adm : S → Set α} {Q : ℝ≥0 → S → S → α → ℝ}
    (hQ : IsSMDPKernel adm Q) (β : ℝ) (j i : S) {a : α} (ha : a ∈ adm i) : ℝ :=
  semiMarkovLaplace (hQ.row i ha) β j i

theorem smdpLaplace_def {adm : S → Set α} {Q : ℝ≥0 → S → S → α → ℝ}
    (hQ : IsSMDPKernel adm Q) (β : ℝ) (j i : S) {a : α} (ha : a ∈ adm i) :
    smdpLaplace hQ β j i ha = semiMarkovLaplace (hQ.row i ha) β j i := by rfl

/-- Explicit Bochner integral representation of `smdpLaplace` against the transition sojourn
measure `(hQ.row i ha).sojournMeasure j i`. -/
theorem smdpLaplace_eq_integral {adm : S → Set α} {Q : ℝ≥0 → S → S → α → ℝ}
    (hQ : IsSMDPKernel adm Q) (β : ℝ) (j i : S) {a : α} (ha : a ∈ adm i) :
    smdpLaplace hQ β j i ha =
      ∫ t : ℝ≥0, Real.exp (-β * (t : ℝ)) ∂((hQ.row i ha).sojournMeasure j i) := by
  rw [smdpLaplace_def, semiMarkovLaplace_def]

/-- Lower Lebesgue integral representation of `ENNReal.ofReal (smdpLaplace hQ β j i ha)` for
`0 ≤ β`. -/
theorem lintegral_sojournMeasure_exp_eq_ofReal_smdpLaplace {adm : S → Set α}
    {Q : ℝ≥0 → S → S → α → ℝ} (hQ : IsSMDPKernel adm Q) {β : ℝ} (hβ : 0 ≤ β)
    (j i : S) {a : α} (ha : a ∈ adm i) :
    ∫⁻ t : ℝ≥0, ENNReal.ofReal (Real.exp (-β * (t : ℝ)))
        ∂((hQ.row i ha).sojournMeasure j i) =
      ENNReal.ofReal (smdpLaplace hQ β j i ha) := by
  have hint : Integrable (fun t : ℝ≥0 ↦ Real.exp (-β * (t : ℝ)))
      ((hQ.row i ha).sojournMeasure j i) := by
    refine Integrable.of_bound (by fun_prop) 1 (Eventually.of_forall fun t ↦ ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hβ) t.coe_nonneg
  rw [smdpLaplace_eq_integral,
    ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)]

/-- Nonnegativity of `smdpLaplace`. -/
theorem smdpLaplace_nonneg {adm : S → Set α} {Q : ℝ≥0 → S → S → α → ℝ}
    (hQ : IsSMDPKernel adm Q) (β : ℝ) (j i : S) {a : α} (ha : a ∈ adm i) :
    0 ≤ smdpLaplace hQ β j i ha :=
  semiMarkovLaplace_nonneg (hQ.row i ha) β j i

@[simp, grind =] theorem smdpLaplace_zero {adm : S → Set α} {Q : ℝ≥0 → S → S → α → ℝ}
    (hQ : IsSMDPKernel adm Q) (j i : S) {a : α} (ha : a ∈ adm i) :
    smdpLaplace hQ 0 j i ha = (hQ.row i ha).limitProb j i := by
  rw [smdpLaplace_def, semiMarkovLaplace_zero]

/-- For `0 ≤ β`, `smdpLaplace hQ β j i ha` is bounded above by `(hQ.row i ha).limitProb j i`. -/
theorem smdpLaplace_le_limitProb {adm : S → Set α} {Q : ℝ≥0 → S → S → α → ℝ}
    (hQ : IsSMDPKernel adm Q) {β : ℝ} (hβ : 0 ≤ β) (j i : S) {a : α} (ha : a ∈ adm i) :
    smdpLaplace hQ β j i ha ≤ (hQ.row i ha).limitProb j i :=
  semiMarkovLaplace_le_limitProb (hQ.row i ha) hβ j i

/-- Summability of `j ↦ smdpLaplace hQ β j i ha` for `0 ≤ β`. -/
theorem summable_smdpLaplace {adm : S → Set α} {Q : ℝ≥0 → S → S → α → ℝ}
    (hQ : IsSMDPKernel adm Q) {β : ℝ} (hβ : 0 ≤ β) (i : S) {a : α} (ha : a ∈ adm i) :
    Summable (fun j ↦ smdpLaplace hQ β j i ha) :=
  summable_semiMarkovLaplace (hQ i a ha) hβ i

/-- Sub-stochasticity `∑' j, smdpLaplace hQ β j i ha ≤ 1` for `0 ≤ β`. -/
theorem tsum_smdpLaplace_le_one {adm : S → Set α} {Q : ℝ≥0 → S → S → α → ℝ}
    (hQ : IsSMDPKernel adm Q) {β : ℝ} (hβ : 0 ≤ β) (i : S) {a : α} (ha : a ∈ adm i) :
    ∑' j, smdpLaplace hQ β j i ha ≤ 1 :=
  tsum_semiMarkovLaplace_le_one (hQ i a ha) hβ i

end RowDefs

section DiscreteRowIdentities

variable {S α : Type*} [MeasurableSpace S] [DiscreteMeasurableSpace S]

/-- **SMDP Laplace--survival identity**: for `0 < β` and `a ∈ adm i`,
`smdpSurvivalIntegral Q β i a = (1 - ∑' j, smdpLaplace hQ β j i ha) / β`. -/
theorem smdpSurvivalIntegral_eq_one_sub_tsum_div {adm : S → Set α} {Q : ℝ≥0 → S → S → α → ℝ}
    (hQ : IsSMDPKernel adm Q) {β : ℝ} (hβ : 0 < β) (i : S) {a : α} (ha : a ∈ adm i) :
    smdpSurvivalIntegral Q β i a = (1 - ∑' j, smdpLaplace hQ β j i ha) / β := by
  rw [smdpSurvivalIntegral_def, semiMarkovSurvivalIntegral_eq_one_sub_tsum_div (hQ i a ha) hβ i]
  rfl

/-- **Uniform SMDP Laplace contraction**: if `∑' j, Q δ j i a ≤ 1 - ε` at `(i, a)`, then for every
`0 < β`, `∑' j, smdpLaplace hQ β j i ha ≤ 1 - ε + ε * e^{-β δ}`. -/
theorem tsum_smdpLaplace_le_contraction {adm : S → Set α} {Q : ℝ≥0 → S → S → α → ℝ}
    (hQ : IsSMDPKernel adm Q) {δ : ℝ≥0} {ε : ℝ}
    (hreg : ∀ i, ∀ a ∈ adm i, ∑' j : S, Q δ j i a ≤ 1 - ε)
    {β : ℝ} (hβ : 0 < β) (i : S) {a : α} (ha : a ∈ adm i) :
    ∑' j, smdpLaplace hQ β j i ha ≤ 1 - ε + ε * Real.exp (-β * (δ : ℝ)) :=
  tsum_semiMarkovLaplace_le_contraction (hQ i a ha) (fun _ ↦ hreg i a ha) hβ i

end DiscreteRowIdentities

end SMDPRowAndLaplace

/-! ### 3. Controlled Kitaev trajectory space, pre-decision histories, and observables -/

section ControlledTrajectorySpace

/-- Admissible state-action pair `(state, action)` with `action ∈ adm state`. -/
@[ext]
structure SMDPPair {S α : Type u} (adm : S → Set α) : Type u where
  /-- Current state. -/
  state : S
  /-- Admissible action chosen at `state`. -/
  action : α
  /-- Admissibility proof `action ∈ adm state`. -/
  mem_adm : action ∈ adm state

/-- Canonical measurable-space structure on `SMDPPair adm` induced by `(state, action)`. -/
instance instMeasurableSpaceSMDPPair {S α : Type u}
    [MeasurableSpace S] [MeasurableSpace α] (adm : S → Set α) :
    MeasurableSpace (SMDPPair adm) :=
  MeasurableSpace.comap (fun p : SMDPPair adm ↦ (p.state, p.action)) inferInstance

@[fun_prop] theorem measurable_smdpPair_state {S α : Type u}
    [MeasurableSpace S] [MeasurableSpace α] {adm : S → Set α} :
    Measurable (SMDPPair.state : SMDPPair adm → S) :=
  measurable_fst.comp (comap_measurable _)

@[fun_prop] theorem measurable_smdpPair_action {S α : Type u}
    [MeasurableSpace S] [MeasurableSpace α] {adm : S → Set α} :
    Measurable (SMDPPair.action : SMDPPair adm → α) :=
  measurable_snd.comp (comap_measurable _)

theorem measurable_smdpPair_mk {S α : Type u} [MeasurableSpace S] [MeasurableSpace α]
    {adm : S → Set α} {Ω : Type*} [MeasurableSpace Ω] {s : Ω → S} {a : Ω → α}
    (hs : Measurable s) (ha : Measurable a) (hmem : ∀ ω, a ω ∈ adm (s ω)) :
    Measurable (fun ω ↦ SMDPPair.mk (adm := adm) (s ω) (a ω) (hmem ω)) := by
  intro t ht
  obtain ⟨u, hu, rfl⟩ := ht
  exact (hs.prodMk ha) hu

/-- Measurable singletons on `SMDPPair adm` whenever `S` and `α` have measurable singletons. -/
instance instMeasurableSingletonClassSMDPPair {S α : Type u}
    [MeasurableSpace S] [MeasurableSingletonClass S]
    [MeasurableSpace α] [MeasurableSingletonClass α] (adm : S → Set α) :
    MeasurableSingletonClass (SMDPPair adm) where
  measurableSet_singleton p := by
    have hpre : ({p} : Set (SMDPPair adm)) =
        (fun q : SMDPPair adm ↦ (q.state, q.action)) ⁻¹' {(p.state, p.action)} := by
      ext q; simp [SMDPPair.ext_iff]
    rw [hpre]
    exact ⟨{(p.state, p.action)}, measurableSet_singleton _, rfl⟩

/-- When `S` is countable and both `S` and `α` carry discrete measurable structures, the
admissible state-action graph `SMDPPair adm` carries the discrete measurable structure. -/
instance instDiscreteMeasurableSpaceSMDPPair {S α : Type u} [Countable S]
    [MeasurableSpace S] [DiscreteMeasurableSpace S]
    [MeasurableSpace α] [DiscreteMeasurableSpace α] (adm : S → Set α) :
    DiscreteMeasurableSpace (SMDPPair adm) where
  forall_measurableSet U := by
    let toProd : SMDPPair adm → S × α := fun p ↦ (p.state, p.action)
    have hinj : Function.Injective toProd := fun p q h ↦ by
      cases p; cases q; simp only [toProd, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h; rfl
    let E : Set (S × α) := toProd '' U
    have hE_eq : E = ⋃ i : S, ({i} : Set S) ×ˢ {a : α | (i, a) ∈ E} := by
      ext ⟨i', a'⟩
      simp only [Set.mem_iUnion, Set.mem_prod, Set.mem_singleton_iff, Set.mem_ofPred_eq]
      exact ⟨fun h ↦ ⟨i', rfl, h⟩, fun ⟨_i, hi, h⟩ ↦ hi ▸ h⟩
    have hE_meas : MeasurableSet E := by
      rw [hE_eq]
      exact MeasurableSet.iUnion fun i ↦
        (measurableSet_singleton i).prod MeasurableSet.of_discrete
    exact ⟨E, hE_meas, Set.preimage_image_eq U hinj⟩

/-- Coordinate spaces for the controlled Kitaev pathway space: `SMDPPair adm` at step `0`, and
`ℝ≥0 × SMDPPair adm` at positive steps `n + 1`. -/
@[expose, reducible] def SMDPCoord {S α : Type u} (adm : S → Set α) : ℕ → Type u
  | 0 => SMDPPair adm
  | _ + 1 => ℝ≥0 × SMDPPair adm

/-- Canonical measurable-space structure on `SMDPCoord adm n`. -/
@[reducible] instance instMeasurableSpaceSMDPCoord {S α : Type u}
    [MeasurableSpace S] [MeasurableSpace α] (adm : S → Set α) :
    ∀ n : ℕ, MeasurableSpace (SMDPCoord adm n)
  | 0 => inferInstanceAs (MeasurableSpace (SMDPPair adm))
  | _ + 1 => inferInstanceAs (MeasurableSpace (ℝ≥0 × SMDPPair adm))

/-- Measurable singletons on `SMDPCoord adm n` when `S` and `α` have measurable singletons. -/
instance instMeasurableSingletonClassSMDPCoord {S α : Type u}
    [MeasurableSpace S] [MeasurableSingletonClass S]
    [MeasurableSpace α] [MeasurableSingletonClass α] (adm : S → Set α) :
    ∀ n : ℕ, MeasurableSingletonClass (SMDPCoord adm n)
  | 0 => inferInstanceAs (MeasurableSingletonClass (SMDPPair adm))
  | _ + 1 => inferInstanceAs (MeasurableSingletonClass (ℝ≥0 × SMDPPair adm))

/-- Infinite controlled Kitaev sample path `((X_0, A_0), (T_1, X_1, A_1), ...)`. -/
abbrev SMDPPath {S α : Type u} (adm : S → Set α) : Type u :=
  ∀ n : ℕ, SMDPCoord adm n

/-- Pre-decision history space `H_n^c`: `S` at `n = 0`, and
`(∀ k : Finset.Iic m, SMDPCoord adm k) × (ℝ≥0 × S)` at `n = m + 1`. -/
@[expose, reducible] def SMDPHist {S α : Type u} (adm : S → Set α) : ℕ → Type u
  | 0 => S
  | n + 1 => (∀ k : Finset.Iic n, SMDPCoord adm k) × (ℝ≥0 × S)

/-- Canonical measurable-space structure on `SMDPHist adm n`. -/
@[reducible] instance instMeasurableSpaceSMDPHist {S α : Type u}
    [MeasurableSpace S] [MeasurableSpace α] (adm : S → Set α) :
    ∀ n : ℕ, MeasurableSpace (SMDPHist adm n)
  | 0 => ‹MeasurableSpace S›
  | n + 1 => inferInstanceAs
      (MeasurableSpace ((∀ k : Finset.Iic n, SMDPCoord adm k) × (ℝ≥0 × S)))

section ControlledObservables

variable {S α : Type u} {adm : S → Set α}

/-- Terminal state `i_n` of a pre-decision history `h : SMDPHist adm n`. -/
@[expose] def smdpHistLastState : {n : ℕ} → SMDPHist adm n → S
  | 0, i₀ => i₀
  | _ + 1, h => h.2.2

@[simp, grind =] theorem smdpHistLastState_zero (i₀ : SMDPHist adm 0) :
    smdpHistLastState (adm := adm) (n := 0) i₀ = i₀ := by rfl

@[simp, grind =] theorem smdpHistLastState_succ (n : ℕ) (h : SMDPHist adm (n + 1)) :
    smdpHistLastState h = h.2.2 := by rfl

/-- Embedded state `X_n(ω)` at the `n`-th jump epoch of a controlled SMDP trajectory. -/
@[expose] def smdpState : ℕ → SMDPPath adm → S
  | 0, ω => (ω 0).state
  | n + 1, ω => (ω (n + 1)).2.state

@[simp, grind =] theorem smdpState_zero (ω : SMDPPath adm) :
    smdpState 0 ω = (ω 0).state := by rfl

@[simp, grind =] theorem smdpState_succ (n : ℕ) (ω : SMDPPath adm) :
    smdpState (n + 1) ω = (ω (n + 1)).2.state := by rfl

/-- Control action `A_n(ω)` chosen at the `n`-th jump epoch of a controlled SMDP trajectory. -/
@[expose] def smdpAction : ℕ → SMDPPath adm → α
  | 0, ω => (ω 0).action
  | n + 1, ω => (ω (n + 1)).2.action

@[simp, grind =] theorem smdpAction_zero (ω : SMDPPath adm) :
    smdpAction 0 ω = (ω 0).action := by rfl

@[simp, grind =] theorem smdpAction_succ (n : ℕ) (ω : SMDPPath adm) :
    smdpAction (n + 1) ω = (ω (n + 1)).2.action := by rfl

/-- Every coordinate action `A_n(ω)` on `SMDPPath adm` is admissible at `X_n(ω)`. -/
theorem smdpAction_mem_adm (n : ℕ) (ω : SMDPPath adm) :
    smdpAction n ω ∈ adm (smdpState n ω) := by
  cases n with
  | zero => exact (ω 0).mem_adm
  | succ m => exact (ω (m + 1)).2.mem_adm

/-- Sojourn duration `T_n(ω)` (`0` at `n = 0`, and `(ω (n + 1)).1` at `n + 1`). -/
@[expose] def smdpSojourn : ℕ → SMDPPath adm → ℝ≥0
  | 0, _ => 0
  | n + 1, ω => (ω (n + 1)).1

@[simp, grind =] theorem smdpSojourn_zero (ω : SMDPPath adm) : smdpSojourn 0 ω = 0 := by rfl

@[simp, grind =] theorem smdpSojourn_succ (n : ℕ) (ω : SMDPPath adm) :
    smdpSojourn (n + 1) ω = (ω (n + 1)).1 := by rfl

/-- Cumulative jump epoch `S_n(ω) = ∑_{k=0}^n T_k(ω)` on a controlled SMDP trajectory. -/
def smdpJumpEpoch (n : ℕ) (ω : SMDPPath adm) : ℝ≥0 :=
  ∑ k ∈ Finset.range (n + 1), smdpSojourn k ω

theorem smdpJumpEpoch_def (n : ℕ) (ω : SMDPPath adm) :
    smdpJumpEpoch n ω = ∑ k ∈ Finset.range (n + 1), smdpSojourn k ω := by rfl

@[simp, grind =] theorem smdpJumpEpoch_zero (ω : SMDPPath adm) :
    smdpJumpEpoch 0 ω = 0 := by simp [smdpJumpEpoch_def]

theorem smdpJumpEpoch_succ (n : ℕ) (ω : SMDPPath adm) :
    smdpJumpEpoch (n + 1) ω = smdpJumpEpoch n ω + smdpSojourn (n + 1) ω := by
  rw [smdpJumpEpoch_def, Finset.sum_range_succ, ← smdpJumpEpoch_def]

@[simp, grind =] theorem smdpJumpEpoch_one (ω : SMDPPath adm) :
    smdpJumpEpoch 1 ω = smdpSojourn 1 ω := by
  rw [smdpJumpEpoch_succ, smdpJumpEpoch_zero, zero_add]

theorem monotone_smdpJumpEpoch (ω : SMDPPath adm) :
    Monotone (fun n : ℕ ↦ smdpJumpEpoch n ω) :=
  monotone_nat_of_le_succ fun n ↦ by rw [smdpJumpEpoch_succ]; exact le_self_add

/-- At most one controlled jump interval `[S_n(ω), S_{n+1}(ω))` contains a given time `t`. -/
theorem eq_of_mem_Ico_smdpJumpEpoch {ω : SMDPPath adm} {t : ℝ≥0} {m n : ℕ}
    (hm : t ∈ Set.Ico (smdpJumpEpoch m ω) (smdpJumpEpoch (m + 1) ω))
    (hn : t ∈ Set.Ico (smdpJumpEpoch n ω) (smdpJumpEpoch (n + 1) ω)) : m = n := by
  rcases lt_trichotomy m n with hlt | rfl | hgt
  · exact ((lt_of_lt_of_le hm.2
      ((monotone_smdpJumpEpoch ω (Nat.succ_le_of_lt hlt)).trans hn.1)).false).elim
  · rfl
  · exact ((lt_of_lt_of_le hn.2
      ((monotone_smdpJumpEpoch ω (Nat.succ_le_of_lt hgt)).trans hm.1)).false).elim

/-- Pre-decision history observable `H_n(ω) : SMDPHist adm n` extracted from `ω : SMDPPath adm`. -/
@[expose] def smdpHistory : (n : ℕ) → SMDPPath adm → SMDPHist adm n
  | 0, ω => (ω 0).state
  | n + 1, ω => (Preorder.frestrictLe n ω, ((ω (n + 1)).1, (ω (n + 1)).2.state))

@[simp, grind =] theorem smdpHistory_zero (ω : SMDPPath adm) :
    smdpHistory 0 ω = (ω 0).state := by rfl

@[simp, grind =] theorem smdpHistory_succ (n : ℕ) (ω : SMDPPath adm) :
    smdpHistory (n + 1) ω =
      (Preorder.frestrictLe n ω, ((ω (n + 1)).1, (ω (n + 1)).2.state)) := by rfl

@[simp, grind =] theorem smdpHistLastState_history (n : ℕ) (ω : SMDPPath adm) :
    smdpHistLastState (smdpHistory n ω) = smdpState n ω := by cases n <;> rfl

/-- Continuous-time controlled state `X(t)(ω)`, equal to `X_n(ω)` when `t ∈ [S_n(ω), S_{n+1}(ω))`
and defaulting to `X_0(ω)` otherwise. -/
def smdpContinuousState (ω : SMDPPath adm) (t : ℝ≥0) : S :=
  have := Classical.propDecidable
    (∃ n : ℕ, smdpJumpEpoch n ω ≤ t ∧ t < smdpJumpEpoch (n + 1) ω)
  if h : ∃ n : ℕ, smdpJumpEpoch n ω ≤ t ∧ t < smdpJumpEpoch (n + 1) ω then
    smdpState h.choose ω
  else
    smdpState 0 ω

theorem smdpContinuousState_def (ω : SMDPPath adm) (t : ℝ≥0) :
    smdpContinuousState ω t =
      (have := Classical.propDecidable
        (∃ n : ℕ, smdpJumpEpoch n ω ≤ t ∧ t < smdpJumpEpoch (n + 1) ω)
      if h : ∃ n : ℕ, smdpJumpEpoch n ω ≤ t ∧ t < smdpJumpEpoch (n + 1) ω then
        smdpState h.choose ω
      else smdpState 0 ω) := by rfl

theorem smdpContinuousState_eq_of_mem_Ico (ω : SMDPPath adm) {n : ℕ} {t : ℝ≥0}
    (ht : t ∈ Set.Ico (smdpJumpEpoch n ω) (smdpJumpEpoch (n + 1) ω)) :
    smdpContinuousState ω t = smdpState n ω := by
  classical
  have hex : ∃ k : ℕ, smdpJumpEpoch k ω ≤ t ∧ t < smdpJumpEpoch (k + 1) ω := ⟨n, ht.1, ht.2⟩
  rw [smdpContinuousState_def, dite_eq_left hex,
    eq_of_mem_Ico_smdpJumpEpoch ⟨hex.choose_spec.1, hex.choose_spec.2⟩ ht]

theorem smdpContinuousState_eq_of_not_exists (ω : SMDPPath adm) {t : ℝ≥0}
    (ht : ¬ ∃ n : ℕ, smdpJumpEpoch n ω ≤ t ∧ t < smdpJumpEpoch (n + 1) ω) :
    smdpContinuousState ω t = smdpState 0 ω := by
  classical
  rw [smdpContinuousState_def, dite_eq_right ht]

/-- Continuous-time control action `A(t)(ω)`, equal to `A_n(ω)` when `t ∈ [S_n(ω), S_{n+1}(ω))`
and defaulting to `A_0(ω)` otherwise. -/
def smdpContinuousAction (ω : SMDPPath adm) (t : ℝ≥0) : α :=
  have := Classical.propDecidable
    (∃ n : ℕ, smdpJumpEpoch n ω ≤ t ∧ t < smdpJumpEpoch (n + 1) ω)
  if h : ∃ n : ℕ, smdpJumpEpoch n ω ≤ t ∧ t < smdpJumpEpoch (n + 1) ω then
    smdpAction h.choose ω
  else
    smdpAction 0 ω

theorem smdpContinuousAction_def (ω : SMDPPath adm) (t : ℝ≥0) :
    smdpContinuousAction ω t =
      (have := Classical.propDecidable
        (∃ n : ℕ, smdpJumpEpoch n ω ≤ t ∧ t < smdpJumpEpoch (n + 1) ω)
      if h : ∃ n : ℕ, smdpJumpEpoch n ω ≤ t ∧ t < smdpJumpEpoch (n + 1) ω then
        smdpAction h.choose ω
      else smdpAction 0 ω) := by rfl

theorem smdpContinuousAction_eq_of_mem_Ico (ω : SMDPPath adm) {n : ℕ} {t : ℝ≥0}
    (ht : t ∈ Set.Ico (smdpJumpEpoch n ω) (smdpJumpEpoch (n + 1) ω)) :
    smdpContinuousAction ω t = smdpAction n ω := by
  classical
  have hex : ∃ k : ℕ, smdpJumpEpoch k ω ≤ t ∧ t < smdpJumpEpoch (k + 1) ω := ⟨n, ht.1, ht.2⟩
  rw [smdpContinuousAction_def, dite_eq_left hex,
    eq_of_mem_Ico_smdpJumpEpoch ⟨hex.choose_spec.1, hex.choose_spec.2⟩ ht]

theorem smdpContinuousAction_eq_of_not_exists (ω : SMDPPath adm) {t : ℝ≥0}
    (ht : ¬ ∃ n : ℕ, smdpJumpEpoch n ω ≤ t ∧ t < smdpJumpEpoch (n + 1) ω) :
    smdpContinuousAction ω t = smdpAction 0 ω := by
  classical
  rw [smdpContinuousAction_def, dite_eq_right ht]

/-- At every time `t`, `A(t)(ω) ∈ adm (X(t)(ω))`. -/
theorem smdpContinuousAction_mem_adm (ω : SMDPPath adm) (t : ℝ≥0) :
    smdpContinuousAction ω t ∈ adm (smdpContinuousState ω t) := by
  classical
  by_cases hex : ∃ n : ℕ, smdpJumpEpoch n ω ≤ t ∧ t < smdpJumpEpoch (n + 1) ω
  · rw [smdpContinuousState_def, smdpContinuousAction_def, dite_eq_left hex, dite_eq_left hex]
    exact smdpAction_mem_adm hex.choose ω
  · rw [smdpContinuousState_eq_of_not_exists ω hex, smdpContinuousAction_eq_of_not_exists ω hex]
    exact smdpAction_mem_adm 0 ω

/-- One-step trajectory shift `θ(i_0, a_0, t_1, i_1, a_1, ...) = (i_1, a_1, t_2, i_2, a_2, ...)`
on `SMDPPath adm`. -/
@[expose] def smdpShift (ω : SMDPPath adm) : SMDPPath adm
  | 0 => (ω 1).2
  | n + 1 => ω (n + 2)

@[simp, grind =] theorem smdpShift_zero (ω : SMDPPath adm) : smdpShift ω 0 = (ω 1).2 := by rfl

@[simp, grind =] theorem smdpShift_succ (n : ℕ) (ω : SMDPPath adm) :
    smdpShift ω (n + 1) = ω (n + 2) := by rfl

@[simp, grind =] theorem smdpState_shift (n : ℕ) (ω : SMDPPath adm) :
    smdpState n (smdpShift ω) = smdpState (n + 1) ω := by cases n <;> rfl

@[simp, grind =] theorem smdpAction_shift (n : ℕ) (ω : SMDPPath adm) :
    smdpAction n (smdpShift ω) = smdpAction (n + 1) ω := by cases n <;> rfl

@[grind =] theorem smdpSojourn_succ_shift (n : ℕ) (ω : SMDPPath adm) :
    smdpSojourn (n + 1) (smdpShift ω) = smdpSojourn (n + 2) ω := by rfl

/-- Additive shift relation `S_{n+1}(ω) = T_1(ω) + S_n(θ(ω))` for controlled jump epochs. -/
theorem smdpJumpEpoch_succ_eq_sojourn_one_add_shift (n : ℕ) (ω : SMDPPath adm) :
    smdpJumpEpoch (n + 1) ω = smdpSojourn 1 ω + smdpJumpEpoch n (smdpShift ω) := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [smdpJumpEpoch_succ (m + 1) ω, ih, smdpJumpEpoch_succ m (smdpShift ω),
      smdpSojourn_succ_shift, add_assoc]

end ControlledObservables

section ControlledMeasurability

variable {S α : Type u} [MeasurableSpace S] [MeasurableSpace α] {adm : S → Set α}

@[fun_prop] theorem measurable_smdpHistLastState {n : ℕ} :
    Measurable (smdpHistLastState (adm := adm) (n := n)) := by
  cases n with
  | zero => exact measurable_id
  | succ _ => exact measurable_snd.comp measurable_snd

@[fun_prop] theorem measurable_smdpState (n : ℕ) :
    Measurable (smdpState (adm := adm) n) := by
  cases n with
  | zero => exact measurable_smdpPair_state.comp (measurable_pi_apply 0)
  | succ m =>
    exact measurable_smdpPair_state.comp (measurable_snd.comp (measurable_pi_apply (m + 1)))

@[fun_prop] theorem measurable_smdpAction (n : ℕ) :
    Measurable (smdpAction (adm := adm) n) := by
  cases n with
  | zero => exact measurable_smdpPair_action.comp (measurable_pi_apply 0)
  | succ m =>
    exact measurable_smdpPair_action.comp (measurable_snd.comp (measurable_pi_apply (m + 1)))

@[fun_prop] theorem measurable_smdpSojourn (n : ℕ) :
    Measurable (smdpSojourn (adm := adm) n) := by
  cases n with
  | zero => exact measurable_const
  | succ m => exact measurable_fst.comp (measurable_pi_apply (m + 1))

@[fun_prop] theorem measurable_smdpJumpEpoch (n : ℕ) :
    Measurable (smdpJumpEpoch (adm := adm) n) :=
  Finset.measurable_sum _ fun k _ ↦ measurable_smdpSojourn k

@[fun_prop] theorem measurable_smdpHistory (n : ℕ) :
    Measurable (smdpHistory (adm := adm) n) := by
  cases n with
  | zero => exact measurable_smdpState 0
  | succ m =>
    exact (measurable_frestrictLe m).prodMk
      ((measurable_smdpSojourn (m + 1)).prodMk (measurable_smdpState (m + 1)))

@[fun_prop] theorem measurable_smdpShift :
    Measurable (smdpShift (adm := adm)) := by
  rw [measurable_pi_iff]
  rintro (_ | m)
  · exact measurable_snd.comp (measurable_pi_apply 1)
  · exact measurable_pi_apply (m + 2)

private lemma measurable_smdpEpochSelect {β : Type*} [MeasurableSpace β]
    {F : SMDPPath adm → ℝ≥0 → β} {step : ℕ → SMDPPath adm → β}
    (hstep : ∀ n, Measurable (step n))
    (hIco : ∀ (ω : SMDPPath adm) {n : ℕ} {t : ℝ≥0},
      t ∈ Set.Ico (smdpJumpEpoch n ω) (smdpJumpEpoch (n + 1) ω) → F ω t = step n ω)
    (hnot : ∀ (ω : SMDPPath adm) {t : ℝ≥0},
      (¬ ∃ n : ℕ, smdpJumpEpoch n ω ≤ t ∧ t < smdpJumpEpoch (n + 1) ω) → F ω t = step 0 ω) :
    Measurable (fun p : SMDPPath adm × ℝ≥0 ↦ F p.1 p.2) := by
  let E : ℕ → Set (SMDPPath adm × ℝ≥0) := fun n ↦
    {p | smdpJumpEpoch n p.1 ≤ p.2 ∧ p.2 < smdpJumpEpoch (n + 1) p.1}
  have hE : ∀ n : ℕ, MeasurableSet (E n) := fun n ↦
    (measurableSet_le ((measurable_smdpJumpEpoch n).comp measurable_fst) measurable_snd).inter
      (measurableSet_lt measurable_snd ((measurable_smdpJumpEpoch (n + 1)).comp measurable_fst))
  intro B hB
  have hpre : (fun p : SMDPPath adm × ℝ≥0 ↦ F p.1 p.2) ⁻¹' B =
      (⋃ n : ℕ, E n ∩ {p | step n p.1 ∈ B}) ∪
        ((⋃ n : ℕ, E n)ᶜ ∩ {p | step 0 p.1 ∈ B}) := by
    ext ⟨ω, t⟩
    simp only [Set.mem_preimage, Set.mem_union, Set.mem_iUnion, Set.mem_inter_iff,
      Set.mem_ofPred_eq, Set.mem_compl_iff, not_exists]
    by_cases hex : ∃ n : ℕ, (ω, t) ∈ E n
    · rcases hex with ⟨n, hn⟩
      rw [hIco ω ⟨hn.1, hn.2⟩]
      refine ⟨fun hst ↦ Or.inl ⟨n, hn, hst⟩, fun h ↦ h.elim ?_ fun ⟨hno, _⟩ ↦ (hno n hn).elim⟩
      rintro ⟨m, hm, hst⟩
      rwa [← eq_of_mem_Ico_smdpJumpEpoch ⟨hm.1, hm.2⟩ ⟨hn.1, hn.2⟩]
    · rw [hnot ω hex]
      exact ⟨fun hst ↦ Or.inr ⟨fun n hn ↦ hex ⟨n, hn⟩, hst⟩,
        fun h ↦ h.elim (fun ⟨m, hm, _⟩ ↦ (hex ⟨m, hm⟩).elim) And.right⟩
  rw [hpre]
  exact (MeasurableSet.iUnion fun n ↦ (hE n).inter (((hstep n).comp measurable_fst) hB)).union
    ((MeasurableSet.iUnion hE).compl.inter (((hstep 0).comp measurable_fst) hB))

/-- Joint measurability of `(ω, t) ↦ smdpContinuousState ω t` on `SMDPPath adm × ℝ≥0`. -/
@[fun_prop] theorem measurable_smdpContinuousState :
    Measurable (fun p : SMDPPath adm × ℝ≥0 ↦ smdpContinuousState p.1 p.2) :=
  measurable_smdpEpochSelect measurable_smdpState
    (fun ω _ _ ht ↦ smdpContinuousState_eq_of_mem_Ico ω ht)
    (fun ω _ ht ↦ smdpContinuousState_eq_of_not_exists ω ht)

/-- Joint measurability of `(ω, t) ↦ smdpContinuousAction ω t` on `SMDPPath adm × ℝ≥0`. -/
@[fun_prop] theorem measurable_smdpContinuousAction :
    Measurable (fun p : SMDPPath adm × ℝ≥0 ↦ smdpContinuousAction p.1 p.2) :=
  measurable_smdpEpochSelect measurable_smdpAction
    (fun ω _ _ ht ↦ smdpContinuousAction_eq_of_mem_Ico ω ht)
    (fun ω _ ht ↦ smdpContinuousAction_eq_of_not_exists ω ht)

end ControlledMeasurability

end ControlledTrajectorySpace

/-! ### 4. History-dependent policies, stationary policies, and Ionescu--Tulcea law -/

section PoliciesAndTulcea

section PolicyPredicates

variable {S α : Type u}

/-- Canonical embedding of a state selector `f : S → α` as a history-dependent decision rule
`f_n(h_n) = f(i_n)`. -/
def smdpStationaryPolicy (adm : S → Set α) (f : S → α) : ∀ n : ℕ, SMDPHist adm n → α :=
  fun _ h ↦ f (smdpHistLastState h)

theorem smdpStationaryPolicy_def (adm : S → Set α) (f : S → α) :
    smdpStationaryPolicy adm f = fun _ h ↦ f (smdpHistLastState h) := by rfl

@[grind =] theorem smdpStationaryPolicy_apply (adm : S → Set α) (f : S → α)
    (n : ℕ) (h : SMDPHist adm n) :
    smdpStationaryPolicy adm f n h = f (smdpHistLastState h) := by rfl

variable [MeasurableSpace S] [MeasurableSpace α]

/-- Deterministic history-dependent policy predicate: each `π n : SMDPHist adm n → α` is measurable
and selects an admissible action `π n h ∈ adm (smdpHistLastState h)`. -/
def IsSMDPPolicy (adm : S → Set α) (π : ∀ n : ℕ, SMDPHist adm n → α) : Prop :=
  (∀ n, Measurable (π n)) ∧ ∀ n h, π n h ∈ adm (smdpHistLastState h)

theorem isSMDPPolicy_def (adm : S → Set α) (π : ∀ n : ℕ, SMDPHist adm n → α) :
    IsSMDPPolicy adm π =
      ((∀ n, Measurable (π n)) ∧ ∀ n h, π n h ∈ adm (smdpHistLastState h)) := by rfl

@[grind =] theorem isSMDPPolicy_iff (adm : S → Set α) (π : ∀ n : ℕ, SMDPHist adm n → α) :
    IsSMDPPolicy adm π ↔ (∀ n, Measurable (π n)) ∧ ∀ n h, π n h ∈ adm (smdpHistLastState h) := by
  exact Iff.rfl

/-- Measurability of the `n`-th decision rule of `hπ : IsSMDPPolicy adm π`. -/
theorem IsSMDPPolicy.measurable {adm : S → Set α} {π : ∀ n : ℕ, SMDPHist adm n → α}
    (hπ : IsSMDPPolicy adm π) (n : ℕ) : Measurable (π n) := hπ.1 n

/-- Action admissibility `π n h ∈ adm (smdpHistLastState h)` of `hπ : IsSMDPPolicy adm π`. -/
theorem IsSMDPPolicy.mem_adm {adm : S → Set α} {π : ∀ n : ℕ, SMDPHist adm n → α}
    (hπ : IsSMDPPolicy adm π) (n : ℕ) (h : SMDPHist adm n) :
    π n h ∈ adm (smdpHistLastState h) := hπ.2 n h

/-- Deterministic stationary selector predicate: `f : S → α` is measurable and satisfies
`f i ∈ adm i` for every state `i : S`. -/
def IsSMDPStationary (adm : S → Set α) (f : S → α) : Prop :=
  Measurable f ∧ ∀ i, f i ∈ adm i

theorem isSMDPStationary_def (adm : S → Set α) (f : S → α) :
    IsSMDPStationary adm f = (Measurable f ∧ ∀ i, f i ∈ adm i) := by rfl

@[grind =] theorem isSMDPStationary_iff (adm : S → Set α) (f : S → α) :
    IsSMDPStationary adm f ↔ Measurable f ∧ ∀ i, f i ∈ adm i := by exact Iff.rfl

/-- Measurability of a stationary selector `hf : IsSMDPStationary adm f`. -/
theorem IsSMDPStationary.measurable {adm : S → Set α} {f : S → α}
    (hf : IsSMDPStationary adm f) : Measurable f := hf.1

/-- Admissibility `f i ∈ adm i` of a stationary selector `hf : IsSMDPStationary adm f`. -/
theorem IsSMDPStationary.mem_adm {adm : S → Set α} {f : S → α}
    (hf : IsSMDPStationary adm f) (i : S) : f i ∈ adm i := hf.2 i

/-- Every stationary selector `IsSMDPStationary adm f` induces a valid history-dependent policy
`smdpStationaryPolicy adm f`. -/
theorem IsSMDPStationary.isSMDPPolicy {adm : S → Set α} {f : S → α}
    (hf : IsSMDPStationary adm f) :
    IsSMDPPolicy adm (smdpStationaryPolicy adm f) :=
  ⟨fun _ ↦ hf.measurable.comp measurable_smdpHistLastState,
    fun _ h ↦ hf.mem_adm (smdpHistLastState h)⟩

/-- On a discrete measurable state space `S`, any admissible selector `∀ i, f i ∈ adm i`
satisfies `IsSMDPStationary adm f`. -/
theorem IsSMDPStationary.of_discrete [DiscreteMeasurableSpace S] {adm : S → Set α} {f : S → α}
    (hf : ∀ i, f i ∈ adm i) :
    IsSMDPStationary adm f :=
  ⟨Measurable.of_discrete, hf⟩

end PolicyPredicates

section PrefixLastPair

/-- Last admissible state-action pair `(X_n, A_n)` recorded in a finite controlled trajectory
prefix through step `n`. -/
@[expose] def smdpPrefixLastPair {S α : Type u} {adm : S → Set α} :
    {n : ℕ} → (∀ k : Finset.Iic n, SMDPCoord adm k) → SMDPPair adm
  | 0, p => p ⟨0, Finset.mem_Iic.mpr le_rfl⟩
  | m + 1, p => (p ⟨m + 1, Finset.mem_Iic.mpr le_rfl⟩).2

@[simp, grind =] theorem smdpPrefixLastPair_zero {S α : Type u} {adm : S → Set α}
    (p : ∀ k : Finset.Iic 0, SMDPCoord adm k) :
    smdpPrefixLastPair p = p ⟨0, Finset.mem_Iic.mpr le_rfl⟩ := by rfl

@[simp, grind =] theorem smdpPrefixLastPair_succ {S α : Type u} {adm : S → Set α} (m : ℕ)
    (p : ∀ k : Finset.Iic (m + 1), SMDPCoord adm k) :
    smdpPrefixLastPair p = (p ⟨m + 1, Finset.mem_Iic.mpr le_rfl⟩).2 := by rfl

@[fun_prop] theorem measurable_smdpPrefixLastPair {S α : Type u}
    [MeasurableSpace S] [MeasurableSpace α] {adm : S → Set α} {n : ℕ} :
    Measurable (smdpPrefixLastPair (adm := adm) (n := n)) := by
  cases n with
  | zero => exact measurable_pi_apply _
  | succ _ => exact measurable_snd.comp (measurable_pi_apply _)

end PrefixLastPair

section ControlledTulcea

variable {S α : Type u} [Countable S] [MeasurableSpace S] [DiscreteMeasurableSpace S]
  [MeasurableSpace α] [DiscreteMeasurableSpace α]

namespace IsSMDPKernel

variable {adm : S → Set α} {Q : ℝ≥0 → S → S → α → ℝ}

/-- One-step Markov transition kernel `SMDPPair adm ↝ ℝ≥0 × S` sending `(i, a)` to
`(hQ.row i ha).stepKernel i`. -/
def pairStepKernel (hQ : IsSMDPKernel adm Q) : Kernel (SMDPPair adm) (ℝ≥0 × S) where
  toFun ia := (hQ.row ia.state ia.mem_adm).stepKernel ia.state
  measurable' := Measurable.of_discrete

theorem pairStepKernel_def (hQ : IsSMDPKernel adm Q) (ia : SMDPPair adm) :
    hQ.pairStepKernel ia = (hQ.row ia.state ia.mem_adm).stepKernel ia.state := by rfl

/-- `hQ.pairStepKernel` is a Markov kernel. -/
instance instIsMarkovKernelPairStepKernel (hQ : IsSMDPKernel adm Q) :
    IsMarkovKernel hQ.pairStepKernel :=
  ⟨fun ia ↦ by rw [pairStepKernel_def]; infer_instance⟩

/-- Transition kernel family feeding `Kernel.trajMeasure` for a policy `π`, pushing the one-step
semi-Markov transition law at `(X_n, A_n)` forward by attaching `π (n + 1)`. -/
def smdpTrajKernelFamily (hQ : IsSMDPKernel adm Q) {π : ∀ n : ℕ, SMDPHist adm n → α}
    (hπ : IsSMDPPolicy adm π) (n : ℕ) :
    Kernel (∀ k : Finset.Iic n, SMDPCoord adm k) (SMDPCoord adm (n + 1)) :=
  (Kernel.id ×ₖ (hQ.pairStepKernel.comap smdpPrefixLastPair measurable_smdpPrefixLastPair)).map
    (fun h : SMDPHist adm (n + 1) ↦ (h.2.1, ⟨h.2.2, π (n + 1) h, hπ.mem_adm (n + 1) h⟩))

theorem smdpTrajKernelFamily_def (hQ : IsSMDPKernel adm Q) {π : ∀ n : ℕ, SMDPHist adm n → α}
    (hπ : IsSMDPPolicy adm π) (n : ℕ) :
    hQ.smdpTrajKernelFamily hπ n =
      (Kernel.id ×ₖ
        (hQ.pairStepKernel.comap smdpPrefixLastPair measurable_smdpPrefixLastPair)).map
        (fun h : SMDPHist adm (n + 1) ↦
          (h.2.1, ⟨h.2.2, π (n + 1) h, hπ.mem_adm (n + 1) h⟩)) := by rfl

/-- Each `hQ.smdpTrajKernelFamily hπ n` is a Markov kernel. -/
instance instIsMarkovKernelSMDPTrajKernelFamily (hQ : IsSMDPKernel adm Q)
    {π : ∀ n : ℕ, SMDPHist adm n → α} (hπ : IsSMDPPolicy adm π) (n : ℕ) :
    IsMarkovKernel (hQ.smdpTrajKernelFamily hπ n) := by
  have hm_att : Measurable (fun h : SMDPHist adm (n + 1) ↦
      (h.2.1, (⟨h.2.2, π (n + 1) h, hπ.mem_adm (n + 1) h⟩ : SMDPPair adm))) :=
    (measurable_fst.comp measurable_snd).prodMk
      (measurable_smdpPair_mk (measurable_snd.comp measurable_snd) (hπ.measurable (n + 1))
        fun h ↦ hπ.mem_adm (n + 1) h)
  exact Kernel.IsMarkovKernel.map _ hm_att

/-- Explicit pushforward formula for `hQ.smdpTrajKernelFamily hπ n p`. -/
theorem smdpTrajKernelFamily_apply (hQ : IsSMDPKernel adm Q) {π : ∀ n : ℕ, SMDPHist adm n → α}
    (hπ : IsSMDPPolicy adm π) (n : ℕ) (p : ∀ k : Finset.Iic n, SMDPCoord adm k) :
    hQ.smdpTrajKernelFamily hπ n p =
      ((hQ.row (smdpPrefixLastPair p).state (smdpPrefixLastPair p).mem_adm).stepKernel
          (smdpPrefixLastPair p).state).map
        (fun tj : ℝ≥0 × S ↦
          (tj.1, ⟨tj.2, π (n + 1) (p, tj), hπ.mem_adm (n + 1) (p, tj)⟩)) := by
  let att : SMDPHist adm (n + 1) → SMDPCoord adm (n + 1) :=
    fun h ↦ (h.2.1, ⟨h.2.2, π (n + 1) h, hπ.mem_adm (n + 1) h⟩)
  have hm_att : Measurable att :=
    (measurable_fst.comp measurable_snd).prodMk
      (measurable_smdpPair_mk (measurable_snd.comp measurable_snd) (hπ.measurable (n + 1))
        fun h ↦ hπ.mem_adm (n + 1) h)
  have hm_sec : Measurable (fun tj : ℝ≥0 × S ↦ att (p, tj)) :=
    hm_att.comp (measurable_const.prodMk measurable_id)
  rw [smdpTrajKernelFamily_def, Kernel.map_apply _ hm_att, Kernel.prod_apply, Kernel.id_apply,
    Kernel.comap_apply, pairStepKernel_def]
  ext s hs
  rw [Measure.map_apply hm_att hs, Measure.map_apply hm_sec hs,
    Measure.prod_apply (hm_att hs), lintegral_dirac]
  rfl

/-- Policy Ionescu--Tulcea trajectory measure `ℙ_i^π` on `SMDPPath adm` starting from
`(i, π 0 i)`. -/
def smdpTrajLaw (hQ : IsSMDPKernel adm Q) {π : ∀ n : ℕ, SMDPHist adm n → α}
    (hπ : IsSMDPPolicy adm π) (i : S) : Measure (SMDPPath adm) :=
  Kernel.trajMeasure (Measure.dirac ⟨i, π 0 i, hπ.mem_adm 0 i⟩) (hQ.smdpTrajKernelFamily hπ)

theorem smdpTrajLaw_def (hQ : IsSMDPKernel adm Q) {π : ∀ n : ℕ, SMDPHist adm n → α}
    (hπ : IsSMDPPolicy adm π) (i : S) :
    hQ.smdpTrajLaw hπ i =
      Kernel.trajMeasure (Measure.dirac ⟨i, π 0 i, hπ.mem_adm 0 i⟩)
        (hQ.smdpTrajKernelFamily hπ) := by
  rfl

/-- `hQ.smdpTrajLaw hπ i` is a probability measure on `SMDPPath adm`. -/
instance instIsProbabilityMeasureSMDPTrajLaw (hQ : IsSMDPKernel adm Q)
    {π : ∀ n : ℕ, SMDPHist adm n → α} (hπ : IsSMDPPolicy adm π) (i : S) :
    IsProbabilityMeasure (hQ.smdpTrajLaw hπ i) := by
  rw [smdpTrajLaw_def]; infer_instance

/-- Policy congruence for `smdpTrajLaw` when two policies are equal. -/
theorem smdpTrajLaw_congr_policy (hQ : IsSMDPKernel adm Q)
    {π₁ π₂ : ∀ n : ℕ, SMDPHist adm n → α} (h : π₁ = π₂)
    (hπ₁ : IsSMDPPolicy adm π₁) (hπ₂ : IsSMDPPolicy adm π₂) (i : S) :
    hQ.smdpTrajLaw hπ₁ i = hQ.smdpTrajLaw hπ₂ i := by subst h; rfl

/-- Representation of `hQ.smdpTrajLaw hπ i` as `Kernel.traj _ 0` applied to `(i, π 0 i)`. -/
theorem smdpTrajLaw_eq_traj_zero (hQ : IsSMDPKernel adm Q) {π : ∀ n : ℕ, SMDPHist adm n → α}
    (hπ : IsSMDPPolicy adm π) (i : S) :
    hQ.smdpTrajLaw hπ i =
      Kernel.traj (hQ.smdpTrajKernelFamily hπ) 0
        ((MeasurableEquiv.piUnique (fun k : Finset.Iic 0 ↦ SMDPCoord adm k.1)).symm
          ⟨i, π 0 i, hπ.mem_adm 0 i⟩) := by
  let e₀ := MeasurableEquiv.piUnique (fun k : Finset.Iic 0 ↦ SMDPCoord adm k.1)
  rw [smdpTrajLaw_def, Kernel.trajMeasure]
  change (Kernel.traj (hQ.smdpTrajKernelFamily hπ) 0) ∘ₘ
      ((Measure.dirac ⟨i, π 0 i, hπ.mem_adm 0 i⟩).map e₀.symm) = _
  rw [Measure.map_dirac' e₀.symm.measurable, compMeasure_dirac]

/-- Under `hQ.smdpTrajLaw hπ i`, the time-`0` pair `ω 0` has law `δ_{(i, π 0 i)}`. -/
theorem map_zero_smdpTrajLaw (hQ : IsSMDPKernel adm Q)
    {π : ∀ n : ℕ, SMDPHist adm n → α} (hπ : IsSMDPPolicy adm π) (i : S) :
    (hQ.smdpTrajLaw hπ i).map (fun ω ↦ ω 0) = Measure.dirac ⟨i, π 0 i, hπ.mem_adm 0 i⟩ := by
  let e₀ := MeasurableEquiv.piUnique (fun k : Finset.Iic 0 ↦ SMDPCoord adm k.1)
  have hhist : (hQ.smdpTrajLaw hπ i).map (Preorder.frestrictLe 0) =
      (Measure.dirac (⟨i, π 0 i, hπ.mem_adm 0 i⟩ : SMDPPair adm)).map e₀.symm := by
    rw [smdpTrajLaw_def, Kernel.trajMeasure, Measure.map_comp _ _ (measurable_frestrictLe 0),
      Kernel.traj_map_frestrictLe, Kernel.partialTraj_self, Measure.id_comp]
  have hcomp : (fun ω : SMDPPath adm ↦ ω 0) =
      (fun p : ∀ k : Finset.Iic 0, SMDPCoord adm k ↦ p ⟨0, Finset.mem_Iic.mpr le_rfl⟩) ∘
        Preorder.frestrictLe 0 := by rfl
  rw [hcomp, ← Measure.map_map (measurable_pi_apply _) (measurable_frestrictLe 0), hhist,
    Measure.map_map (measurable_pi_apply _) e₀.symm.measurable,
    Measure.map_dirac' ((measurable_pi_apply _).comp e₀.symm.measurable)]
  rfl

/-- Under `hQ.smdpTrajLaw hπ i`, the initial state `smdpState 0` has law `Measure.dirac i`. -/
@[simp, grind =] theorem map_smdpState_zero_smdpTrajLaw (hQ : IsSMDPKernel adm Q)
    {π : ∀ n : ℕ, SMDPHist adm n → α} (hπ : IsSMDPPolicy adm π) (i : S) :
    (hQ.smdpTrajLaw hπ i).map (smdpState 0) = Measure.dirac i := by
  have hcomp : smdpState (adm := adm) 0 = SMDPPair.state ∘ (fun ω : SMDPPath adm ↦ ω 0) := by rfl
  rw [hcomp,
    ← Measure.map_map (g := SMDPPair.state) (f := fun ω : SMDPPath adm ↦ ω 0)
      measurable_smdpPair_state (measurable_pi_apply 0),
    hQ.map_zero_smdpTrajLaw hπ i, Measure.map_dirac' measurable_smdpPair_state]

/-- Under `hQ.smdpTrajLaw hπ i`, the initial action `smdpAction 0` has law
`Measure.dirac (π 0 i)`. -/
@[simp, grind =] theorem map_smdpAction_zero_smdpTrajLaw (hQ : IsSMDPKernel adm Q)
    {π : ∀ n : ℕ, SMDPHist adm n → α} (hπ : IsSMDPPolicy adm π) (i : S) :
    (hQ.smdpTrajLaw hπ i).map (smdpAction 0) = Measure.dirac (π 0 i) := by
  have hcomp : smdpAction (adm := adm) 0 = SMDPPair.action ∘ (fun ω : SMDPPath adm ↦ ω 0) := by rfl
  rw [hcomp,
    ← Measure.map_map (g := SMDPPair.action) (f := fun ω : SMDPPath adm ↦ ω 0)
      measurable_smdpPair_action (measurable_pi_apply 0),
    hQ.map_zero_smdpTrajLaw hπ i, Measure.map_dirac' measurable_smdpPair_action]

/-- Initial condition of `hQ.smdpTrajLaw hπ i`: `T_0 = 0`, `X_0 = i`, and `A_0 = π 0 i` with
probability `1`. -/
theorem smdpTrajLaw_initial (hQ : IsSMDPKernel adm Q) {π : ∀ n : ℕ, SMDPHist adm n → α}
    (hπ : IsSMDPPolicy adm π) (i : S) :
    hQ.smdpTrajLaw hπ i
      {ω | smdpSojourn 0 ω = 0 ∧ smdpState 0 ω = i ∧ smdpAction 0 ω = π 0 i} = 1 := by
  let ia₀ : SMDPPair adm := ⟨i, π 0 i, hπ.mem_adm 0 i⟩
  have hset : {ω : SMDPPath adm |
        smdpSojourn 0 ω = 0 ∧ smdpState 0 ω = i ∧ smdpAction 0 ω = π 0 i} =
      (fun ω : SMDPPath adm ↦ ω 0) ⁻¹' {ia₀} := by
    ext ω; simp [ia₀, SMDPPair.ext_iff]
  rw [hset, ← Measure.map_apply (measurable_pi_apply 0) (measurableSet_singleton ia₀),
    hQ.map_zero_smdpTrajLaw hπ i, Measure.dirac_apply' ia₀ (measurableSet_singleton ia₀),
    Set.indicator_of_mem (Set.mem_singleton ia₀), Pi.one_apply]

/-- Almost-sure initial state and action `(X_0, A_0) = (i, π 0 i)` under `hQ.smdpTrajLaw hπ i`. -/
theorem ae_smdpTrajLaw_initial (hQ : IsSMDPKernel adm Q) {π : ∀ n : ℕ, SMDPHist adm n → α}
    (hπ : IsSMDPPolicy adm π) (i : S) :
    ∀ᵐ ω ∂(hQ.smdpTrajLaw hπ i), smdpState 0 ω = i ∧ smdpAction 0 ω = π 0 i := by
  have hm : MeasurableSet {ω : SMDPPath adm | smdpState 0 ω = i ∧ smdpAction 0 ω = π 0 i} :=
    ((measurable_smdpState 0) (measurableSet_singleton i)).inter
      ((measurable_smdpAction 0) (measurableSet_singleton (π 0 i)))
  rw [ae_iff]
  change hQ.smdpTrajLaw hπ i {ω | smdpState 0 ω = i ∧ smdpAction 0 ω = π 0 i}ᶜ = 0
  rw [prob_compl_eq_zero_iff hm]
  simpa using hQ.smdpTrajLaw_initial hπ i

/-- Prefix-step composition-product law under `hQ.smdpTrajLaw hπ i`. -/
theorem map_frestrictLe_succ_smdpTrajLaw (hQ : IsSMDPKernel adm Q)
    {π : ∀ n : ℕ, SMDPHist adm n → α} (hπ : IsSMDPPolicy adm π) (i : S) (n : ℕ) :
    (hQ.smdpTrajLaw hπ i).map (fun ω ↦ (Preorder.frestrictLe n ω, ω (n + 1))) =
      (hQ.smdpTrajLaw hπ i).map (Preorder.frestrictLe n) ⊗ₘ hQ.smdpTrajKernelFamily hπ n := by
  rw [smdpTrajLaw_def]
  exact Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure.symm

end IsSMDPKernel

end ControlledTulcea

end PoliciesAndTulcea

end PaperLib.ProbabilityTheory
