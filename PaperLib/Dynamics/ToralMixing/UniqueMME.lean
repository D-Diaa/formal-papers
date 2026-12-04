module

public import PaperLib.Dynamics.ToralMixing.ToralEntropy
public import TauCeti.Dynamics.CatMap

import PaperLib.Dynamics.ToralMixing.KatznelsonDiophantine
import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Dynamics.Ergodic.Function
import Mathlib.MeasureTheory.Function.AEEqOfLIntegral
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.MeasureTheory.Measure.MeasuredSets
import Mathlib.Topology.MetricSpace.Thickening
import TauCeti.MeasureTheory.MeasurableSpace.Finpartition

/-!
# Unique Measure of Maximal Entropy and Strict Metric Entropy Drop on the Two-Torus

This module builds on `PaperLib.Dynamics.ToralMixing.ToralEntropy` to prove uniqueness of the
measure of maximal entropy (MME) for positive $\mathrm{SL}_2(\mathbb{Z})$ toral automorphisms in
standard Lean axioms, deduce strict metric entropy drop for volume-preserving positive-cone
Anosov
diffeomorphisms with an over-expanding fixed point, and provide concrete positive and negative
non-vacuity witnesses via Arnold's cat map:

1. **Uniqueness of the measure of maximal entropy**
   (`Dynamics.eq_volume_of_kolmogorovSinaiEntropy_eq_matrixEndomorphism`): Haar measure `volume`
   is the unique invariant Borel probability measure of maximal entropy $\log \rho(A_0)$ for
   `UnitAddTorus.matrixEndomorphism A₀`, proved under standard Lean axioms via two-sided
   Bowen-ball packing,
   planar hyperplane-arrangement cell counting, and randomly translated grid partitions.
2. **Strict metric entropy drop** (`Dynamics.kolmogorovSinaiEntropy_lt_of_overexpanding_fixedPt`):
   any volume-preserving positive-cone Anosov diffeomorphism in the homology class of $A_0$ with
   an over-expanding fixed point satisfies $h_{\mathrm{vol}}(T) < \log \rho(A_0)$.
3. **Arnold's cat map witnesses** (`Dynamics.kolmogorovSinaiEntropy_catMap_volume`,
   `Dynamics.kolmogorovSinaiEntropy_catMap_dirac_zero`): exact maximal Haar metric entropy
   $\log((3 + \sqrt{5}) / 2)$ and non-vacuity via the zero-entropy fixed-point Dirac measure.

## Main declarations

- `Dynamics.eq_volume_of_kolmogorovSinaiEntropy_eq_matrixEndomorphism`.
- `Dynamics.kolmogorovSinaiEntropy_lt_of_overexpanding_fixedPt`.
- `Dynamics.kolmogorovSinaiEntropy_catMap_volume`,
  `Dynamics.kolmogorovSinaiEntropy_catMap_dirac_zero`.
-/

@[expose] public section

namespace Dynamics

open ENNReal ExpGrowth Filter Function Matrix MeasureTheory Metric Set Topology
open scoped Uniformity symmDiff

private def πU : (Fin 2 → ℝ) → UnitAddTorus (Fin 2) := fun x i ↦ (x i : UnitAddCircle)

private lemma lintegral_finset_sum_fun {α ι : Type*} [MeasurableSpace α]
    (μ : Measure α) (s : Finset ι) (f : ι → α → ℝ≥0∞) (hf : ∀ i ∈ s, Measurable (f i)) :
    ∫⁻ x, ∑ i ∈ s, f i x ∂μ = ∑ i ∈ s, ∫⁻ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [lintegral_add_left (hf a (Finset.mem_insert_self a s)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

/-! ### 1. Ergodicity Reduction, Two-Sided Generators, and Unique MME -/

section UniqueMME

private lemma eq_of_absolutelyContinuous_of_ergodic_automorphism
    {g : GL (Fin 2) ℤ} {ν : Measure (UnitAddTorus (Fin 2))} [IsProbabilityMeasure ν]
    (hν : MeasurePreserving (UnitAddTorus.matrixAutomorphism g) ν ν)
    (herg : Ergodic (UnitAddTorus.matrixAutomorphism g)
      (volume : Measure (UnitAddTorus (Fin 2))))
    (hac : ν ≪ (volume : Measure (UnitAddTorus (Fin 2)))) :
    ν = (volume : Measure (UnitAddTorus (Fin 2))) := by
  let S := UnitAddTorus.matrixAutomorphism g
  let m : Measure (UnitAddTorus (Fin 2)) := volume
  have : IsProbabilityMeasure m := UnitAddTorus.isProbabilityMeasure_volume
  have hm_mp : MeasurePreserving S m m := UnitAddTorus.measurePreserving_matrixAutomorphism g
  let f : UnitAddTorus (Fin 2) → ℝ≥0∞ := ν.rnDeriv m
  have hf_meas : Measurable f := Measure.measurable_rnDeriv ν m
  have hwd : m.withDensity f = ν := Measure.withDensity_rnDeriv_eq ν m hac
  have hlint_eq : ∀ E : Set (UnitAddTorus (Fin 2)), MeasurableSet E →
      ∫⁻ x in E, (f ∘ S) x ∂m = ∫⁻ x in E, f x ∂m := fun E hE ↦ by
    let B : Set (UnitAddTorus (Fin 2)) := S.symm ⁻¹' E
    have hB_meas : MeasurableSet B := S.symm.continuous.measurable hE
    have hpre : S ⁻¹' B = E := by ext x; simp [B]
    have h1 : ∫⁻ x in E, (f ∘ S) x ∂m = ∫⁻ y in B, f y ∂m := by
      rw [← hpre]
      exact hm_mp.setLIntegral_comp_preimage_emb S.toHomeomorph.measurableEmbedding f B
    have h2 : ∫⁻ y in B, f y ∂m = ν B := by
      rw [← withDensity_apply f hB_meas, hwd]
    have h3 : ν B = ν E := by
      rw [← hpre]; exact (hν.measure_preimage hB_meas.nullMeasurableSet).symm
    have h4 : ν E = ∫⁻ x in E, f x ∂m := by rw [← hwd, withDensity_apply f hE]
    exact h1.trans (h2.trans (h3.trans h4))
  have hae_inv : f ∘ S =ᵐ[m] f :=
    ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite (hf_meas.comp S.continuous.measurable)
      hf_meas fun E hE _ ↦ hlint_eq E hE
  obtain ⟨c, hc⟩ := herg.ae_eq_const_of_ae_eq_comp_ae hf_meas.aestronglyMeasurable hae_inv
  have hc1 : c = 1 := by
    have h1 : ∫⁻ x, f x ∂m = 1 := by
      rw [← setLIntegral_univ, ← withDensity_apply f MeasurableSet.univ, hwd, measure_univ]
    have h2 : ∫⁻ x, f x ∂m = c := by
      calc ∫⁻ x, f x ∂m = ∫⁻ _x, c ∂m := lintegral_congr_ae hc
        _ = c := by rw [lintegral_const, measure_univ, mul_one]
    exact h2.symm.trans h1
  rw [hc1] at hc
  rw [← hwd]
  calc m.withDensity f = m.withDensity (fun _ ↦ (1 : ℝ≥0∞)) := withDensity_congr_ae hc
    _ = m := withDensity_one


private lemma twoSided_generator_entropy_eq
    {A₀ : Matrix (Fin 2) (Fin 2) ℤ} (hdet : A₀.det = 1)
    {δ₀ C_d Λ₀ : ℝ} (hΛ₀_gt : 1 < Λ₀)
    (hbowen : ∀ (n : ℕ) (z y : UnitAddTorus (Fin 2)),
      (∀ j < 2 * n + 1,
        unitAddTorusDist (((UnitAddTorus.matrixAutomorphism (gl2OfDetOne hdet))^[j])
          (((UnitAddTorus.matrixAutomorphism (gl2OfDetOne hdet)).symm^[n]) y))
          (((UnitAddTorus.matrixAutomorphism (gl2OfDetOne hdet))^[j])
            (((UnitAddTorus.matrixAutomorphism (gl2OfDetOne hdet)).symm^[n]) z)) < δ₀) →
      unitAddTorusDist y z ≤ C_d * Λ₀⁻¹ ^ n)
    {N : ℕ} (hN_pos : 0 < N) (h2N_lt : (2 : ℝ) / N < δ₀) (w : UnitAddTorus (Fin 2))
    {ν : Measure (UnitAddTorus (Fin 2))} [IsProbabilityMeasure ν]
    (hν : MeasurePreserving (UnitAddTorus.matrixEndomorphism A₀) ν ν) :
    MeasureTheory.kolmogorovSinaiEntropy (UnitAddTorus.matrixEndomorphism A₀) ν =
      ENNReal.ofReal (MeasureTheory.dynamicalPartitionEntropy
        (UnitAddTorus.matrixEndomorphism A₀) ν (shiftedGridPartition N hN_pos w)) := by
  classical
  let S := UnitAddTorus.matrixAutomorphism (gl2OfDetOne hdet)
  have hS_coe : (S : UnitAddTorus (Fin 2) → UnitAddTorus (Fin 2)) =
      UnitAddTorus.matrixEndomorphism A₀ := UnitAddTorus.matrixAutomorphism_def _
  let P := shiftedGridPartition N hN_pos w
  obtain ⟨hP_meas, -, hP_diam⟩ := shiftedGridPartition_props N hN_pos w
  let Q (n : ℕ) : Finpartition (Set.univ : Set (UnitAddTorus (Fin 2))) :=
    (P.dynamicalRefinement S (2 * n + 1)).preimage (S.symm^[n])
  have hQ_m (n : ℕ) : ∀ C ∈ (Q n).parts, MeasurableSet C := fun _ ↦
    Finpartition.measurableSet_of_mem_preimage
      (fun _ ↦ P.measurableSet_of_mem_dynamicalRefinement hP_meas S.continuous.measurable _)
      (S.symm.continuous.measurable.iterate n)
  have hνS : MeasurePreserving S ν ν := by rwa [← hS_coe] at hν
  have hS_symm_mp : MeasurePreserving S.symm ν ν :=
    ⟨S.symm.continuous.measurable, (hνS.symm S.toHomeomorph.toMeasurableEquiv).map_eq⟩
  have hcomm_symm (k : ℕ) (z : UnitAddTorus (Fin 2)) :
      (S.symm^[k]) (S z) = S ((S.symm^[k]) z) := by
    induction k generalizing z with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih,
        S.symm_apply_apply, S.apply_symm_apply]
  have hQ_anti : Antitone Q := antitone_nat_of_succ_le fun n ↦ by
    refine (Finpartition.preimage_mono (show P.dynamicalRefinement S (2 * (n + 1) + 1) ≤
        (P.dynamicalRefinement S (2 * n + 1)).preimage S by
      rw [show 2 * (n + 1) + 1 = 1 + ((2 * n + 1) + 1) by omega,
        Finpartition.dynamicalRefinement_add, Function.iterate_one,
        Finpartition.dynamicalRefinement_add]
      exact inf_le_right.trans (Finpartition.preimage_mono inf_le_left _)) _).trans_eq ?_
    rw [← Finpartition.preimage_comp]; congr 1; funext z
    change S ((S.symm^[n + 1]) z) = (S.symm^[n]) z
    rw [Function.iterate_succ_apply', S.apply_symm_apply]
  have hQ_ent (n : ℕ) : MeasureTheory.dynamicalPartitionEntropy S ν (Q n) =
      MeasureTheory.dynamicalPartitionEntropy S ν P := by
    have hsemi : Function.Semiconj (S.symm^[n]) S S := hcomm_symm n
    have h1 := hνS.dynamicalPartitionEntropy_semiconj (hS_symm_mp.iterate n) hsemi
      (Q := P.dynamicalRefinement S (2 * n + 1))
      (fun _ ↦ P.measurableSet_of_mem_dynamicalRefinement hP_meas S.continuous.measurable
        (2 * n + 1))
    have h2 := hνS.dynamicalPartitionEntropy_dynamicalRefinement hP_meas (by omega : 1 ≤ 2 * n + 1)
    exact h1.symm.trans h2
  let mGen (n : ℕ) := MeasurableSpace.generateFrom ((Q n).parts : Set (Set (UnitAddTorus (Fin 2))))
  have hm_mono : Monotone mGen := fun _ _ hle ↦ MeasurableSpace.generateFrom_le fun A hA ↦
    @Finpartition.measurableSet_of_mem_of_le _ (mGen _) Set.univ (Q _) (Q _)
      (fun _ hB ↦ MeasurableSpace.measurableSet_generateFrom hB) (hQ_anti hle) A hA
  let 𝒞 : Set (Set (UnitAddTorus (Fin 2))) := ⋃ n : ℕ, {A | MeasurableSet[mGen n] A}
  have hop {op : Set (UnitAddTorus (Fin 2)) → Set (UnitAddTorus (Fin 2)) → _}
      (h : ∀ n s t, MeasurableSet[mGen n] s → MeasurableSet[mGen n] t →
        MeasurableSet[mGen n] (op s t)) ⦃s t⦄ (hs : s ∈ 𝒞) (ht : t ∈ 𝒞) : op s t ∈ 𝒞 :=
    let ⟨n₁, hs₁⟩ := Set.mem_iUnion.mp hs; let ⟨n₂, ht₂⟩ := Set.mem_iUnion.mp ht
    Set.mem_iUnion.mpr ⟨max n₁ n₂,
      h _ _ _ (hm_mono (le_max_left _ _) s hs₁) (hm_mono (le_max_right _ _) t ht₂)⟩
  have h𝒞_ring : IsSetRing 𝒞 := ⟨Set.mem_iUnion.mpr ⟨0, @MeasurableSet.empty _ (mGen 0)⟩,
    hop fun n _ _ ↦ @MeasurableSet.union _ (mGen n) _ _,
    hop fun n _ _ ↦ @MeasurableSet.diff _ (mGen n) _ _⟩
  have hQ_diam : ∀ (n : ℕ) (C : Set (UnitAddTorus (Fin 2))), C ∈ (Q n).parts →
      ∀ y ∈ C, ∀ z ∈ C, unitAddTorusDist y z ≤ C_d * Λ₀⁻¹ ^ n := fun n C hC y hy z hz ↦ by
    obtain ⟨-, D, hD, rfl⟩ := Finpartition.mem_parts_preimage_iff.mp hC
    refine hbowen n z y fun j hj ↦ ?_
    have hle_j : P.dynamicalRefinement S (2 * n + 1) ≤ P.preimage (S^[j]) := by
      rw [show 2 * n + 1 = j + ((2 * n - j) + 1) by omega, Finpartition.dynamicalRefinement_add]
      exact inf_le_right.trans (Finpartition.preimage_mono
        (by rw [Finpartition.dynamicalRefinement_succ]; exact inf_le_left) _)
    obtain ⟨A', hA', hDA'⟩ := hle_j hD
    obtain ⟨-, A, hA, rfl⟩ := Finpartition.mem_parts_preimage_iff.mp hA'
    exact (hP_diam A hA _ (hDA' hy) _ (hDA' hz)).trans_lt h2N_lt
  have hmX_𝒞 : (inferInstance : MeasurableSpace (UnitAddTorus (Fin 2))) =
      MeasurableSpace.generateFrom 𝒞 := by
    refine le_antisymm ?_ (MeasurableSpace.generateFrom_le fun A hA ↦
      let ⟨n, hAn⟩ := Set.mem_iUnion.mp hA; (MeasurableSpace.generateFrom_le (hQ_m n)) A hAn)
    rw [BorelSpace.measurable_eq (α := UnitAddTorus (Fin 2)), borel]
    refine MeasurableSpace.generateFrom_le fun U hU ↦ ?_
    have hU_eq : U = ⋃ n : ℕ, ⋃ C ∈ (Q n).parts.filter (· ⊆ U), C := by
      ext z; simp only [Set.mem_iUnion, Finset.mem_filter, exists_prop]
      refine ⟨fun hzU ↦ ?_, fun ⟨n, C, ⟨_, hCU⟩, hzC⟩ ↦ hCU hzC⟩
      obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp
        (hU.preimage (euclideanTorusHomeomorphUnitAddTorus 2).continuous)
        ((euclideanTorusHomeomorphUnitAddTorus 2).symm z) (by simpa using hzU)
      obtain ⟨n, hn⟩ := (Filter.tendsto_atTop.mp (tendsto_pow_atTop_atTop_of_one_lt hΛ₀_gt)
        (C_d / r + 1)).exists
      have hsup : (⋃ C ∈ (Q n).parts, C) = Set.univ := by
        simpa [Finset.sup_id_set_eq_sUnion] using (Q n).sup_parts
      obtain ⟨C, hCQ, hzC⟩ := Set.mem_iUnion₂.mp (hsup.symm ▸ Set.mem_univ z)
      refine ⟨n, C, ⟨hCQ, fun y hyC ↦ ?_⟩, hzC⟩
      have hd_lt : unitAddTorusDist y z < r := by
        have hΛpos : 0 < Λ₀ := by linarith
        have hlt1 : C_d / r < Λ₀ ^ n := by linarith
        have hlt2 : C_d * Λ₀⁻¹ ^ n < r := by
          rw [inv_pow, ← div_eq_mul_inv, div_lt_iff₀ (pow_pos hΛpos n)]
          have hmul := (div_lt_iff₀ hr_pos).mp hlt1
          linarith
        exact (hQ_diam n C hCQ y hyC z hzC).trans_lt hlt2
      simpa using hr_sub (Metric.mem_ball.mpr hd_lt)
    rw [hU_eq]
    refine MeasurableSet.iUnion fun n ↦
      MeasurableSet.biUnion (Finset.countable_toSet _) fun C hC ↦ ?_
    exact MeasurableSpace.measurableSet_generateFrom (Set.mem_iUnion.mpr ⟨n,
      MeasurableSpace.measurableSet_generateFrom (Finset.mem_filter.mp hC).1⟩)
  rw [← hS_coe]
  refine le_antisymm ?_ (le_iSup₂
    (f := fun (P₁ : Finpartition (Set.univ : Set (UnitAddTorus (Fin 2))))
    (_ : ∀ A ∈ P₁.parts, MeasurableSet A) ↦
      ENNReal.ofReal (MeasureTheory.dynamicalPartitionEntropy S ν P₁)) P hP_meas)
  rw [MeasureTheory.kolmogorovSinaiEntropy_def]
  refine iSup₂_le fun R hR ↦ ENNReal.ofReal_le_ofReal (le_of_forall_pos_lt_add fun ε hε ↦ ?_)
  have huniv_ne : (Set.univ : Set (UnitAddTorus (Fin 2))) ≠ ⊥ := fun h ↦
    one_ne_zero ((measure_univ (μ := ν)).symm.trans (by rw [h, Set.bot_eq_empty, measure_empty]))
  have hcard_pos : 0 < (R.parts.card : ℝ) := Nat.cast_pos.mpr (R.parts_nonempty huniv_ne).card_pos
  let ε' := ε / (R.parts.card : ℝ); have hε' : 0 < ε' := div_pos hε hcard_pos
  obtain ⟨δ₁, hδ₁, hη⟩ := Metric.continuousAt_iff.mp
    (Real.continuous_negMulLog.continuousAt (x := 0)) (ε' / 3) (by positivity)
  let δ := min (ε' / 3) δ₁; have hδ : 0 < δ := lt_min (by positivity) hδ₁
  have hex (B : R.parts) : ∃ n A, MeasurableSet[mGen n] A ∧ ν (B.1 ∆ A) < ENNReal.ofReal δ := by
    obtain ⟨A, hA𝒞, hlt⟩ := exists_measure_symmDiff_lt_of_generateFrom_isSetRing (μ := ν) h𝒞_ring
      ⟨{Set.univ}, Set.countable_singleton _, Set.singleton_subset_iff.mpr
        (Set.mem_iUnion.mpr ⟨0, @MeasurableSet.univ _ (mGen 0)⟩), by simp⟩
      hmX_𝒞 (hR B.1 B.2) (ENNReal.ofReal_pos.mpr hδ)
    obtain ⟨n, hAn⟩ := Set.mem_iUnion.mp hA𝒞; exact ⟨n, A, hAn, by rwa [symmDiff_comm]⟩
  choose nB AB hAB_m hAB_lt using hex; let n : ℕ := Finset.univ.sup nB
  have hlt_each (B : R.parts) :
      MeasureTheory.condPartitionEntropy ν (Finpartition.bipartition B.1) (Q n) < ε' := by
    have hcond_le := (MeasureTheory.condPartitionEntropy_mono_right
      (fun _ hE ↦ by
        rw [Finpartition.parts_bipartition, Finset.mem_erase, Finset.mem_insert,
          Finset.mem_singleton] at hE
        rcases hE.2 with rfl | rfl <;> [exact hR B.1 B.2; exact (hR B.1 B.2).compl])
      (hQ_m n)
      ((hQ_anti (Finset.le_sup (Finset.mem_univ B))).trans
        (le_bipartition_of_measurable_generateFrom (hAB_m B)))).trans
      (condPartitionEntropy_bipartition_le (μ := ν) (hR B.1 B.2)
        ((MeasurableSpace.generateFrom_le (hQ_m (nB B))) (AB B) (hAB_m B)))
    have hreal_lt : ν.real (B.1 ∆ AB B) < δ := ENNReal.toReal_lt_of_lt_ofReal (hAB_lt B)
    have hη_b {D : Set (UnitAddTorus (Fin 2))} (hD : D ⊆ B.1 ∆ AB B) :
        Real.negMulLog (ν.real D) < ε' / 3 := by
      have hd := hη (x := ν.real D) (by
        rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
        exact ((measureReal_mono hD).trans_lt hreal_lt).trans_le (min_le_right _ _))
      rw [Real.dist_eq, Real.negMulLog_zero, sub_zero] at hd; exact (le_abs_self _).trans_lt hd
    linarith [hη_b (D := AB B \ B.1) fun _ hx ↦ Or.inr hx,
      hη_b (D := B.1 \ AB B) fun _ hx ↦ Or.inl hx, hreal_lt.trans_le (min_le_left (ε' / 3) δ₁)]
  have hcond_lt : MeasureTheory.condPartitionEntropy ν R (Q n) < ε := by
    refine (condPartitionEntropy_le_sum_bipartition hR (hQ_m n)).trans_lt ?_
    rw [← Finset.sum_coe_sort R.parts]
    let _ : Nonempty R.parts := Finset.Nonempty.coe_sort (R.parts_nonempty huniv_ne)
    refine (Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun B _ ↦ hlt_each B).trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul,
      mul_div_cancel₀ _ hcard_pos.ne']
  linarith [hνS.dynamicalPartitionEntropy_le_add (hQ_m n) hR, hQ_ent n]


private lemma atom_hits_bowenBall_bound
    {A₀ : Matrix (Fin 2) (Fin 2) ℤ} (hdet : A₀.det = 1) (hpos : ∀ i j, 0 < A₀ i j)
    {N : ℕ} (hN_pos : 0 < N) {δ₀ C₀ : ℝ} (hδ₀_pos : 0 < δ₀) (hδ₀_le : δ₀ ≤ 1 / 8)
    (hC₀_pos : 0 < C₀)
    (hbowen : ∀ (n : ℕ) (z y : UnitAddTorus (Fin 2)) (ε : ℝ), 0 < ε → ε ≤ δ₀ →
      (∀ j < 2 * n + 1,
        unitAddTorusDist (((UnitAddTorus.matrixAutomorphism (gl2OfDetOne hdet))^[j])
          (((UnitAddTorus.matrixAutomorphism (gl2OfDetOne hdet)).symm^[n]) y))
          (((UnitAddTorus.matrixAutomorphism (gl2OfDetOne hdet))^[j])
            (((UnitAddTorus.matrixAutomorphism (gl2OfDetOne hdet)).symm^[n]) z)) < ε) →
      ∃ (x_z x_y : Fin 2 → ℝ),
        (fun i ↦ (x_z i : UnitAddCircle)) = z ∧ (fun i ↦ (x_y i : UnitAddCircle)) = y ∧
        ∀ k : Fin (2 * n + 1),
          ‖WithLp.toLp 2 ((A₀.map (Int.cast : ℤ → ℝ) ^ (k : ℕ)) *ᵥ
            (((unimodularInvMatrix A₀).map (Int.cast : ℤ → ℝ) ^ n) *ᵥ (x_y - x_z)))‖ ≤
            C₀ * ε *
              ((perronEigenvalue2x2 (A₀.map (Int.cast : ℤ → ℝ)))⁻¹ ^ (2 * n - (k : ℕ)) +
                (perronEigenvalue2x2 (A₀.map (Int.cast : ℤ → ℝ)))⁻¹ ^ (k : ℕ)))
    {ε : ℝ} (hε_pos : 0 < ε) (hε_le : ε ≤ δ₀) (hC₀ε_lt : 2 * C₀ * ε < 1 / (2 * (N : ℝ))) :
    ∃ K₀ : ℝ, 0 < K₀ ∧ ∀ (n : ℕ) (z : UnitAddTorus (Fin 2)),
      let S := UnitAddTorus.matrixAutomorphism (gl2OfDetOne hdet)
      let D : Set (UnitAddTorus (Fin 2)) :=
        {y | ∀ j < 2 * n + 1, unitAddTorusDist ((S^[j]) ((S.symm^[n]) y))
          ((S^[j]) ((S.symm^[n]) z)) < ε}
      ∃ G : UnitAddTorus (Fin 2) → ℝ≥0∞, Measurable G ∧
        (∀ w, (@Finset.filter _ (fun E ↦ (E ∩ D).Nonempty) (Classical.decPred _)
            (((shiftedGridPartition N hN_pos w).dynamicalRefinement S (2 * n + 1)).preimage
              (S.symm^[n])).parts).card ≤ G w) ∧
        ∫⁻ w : UnitAddTorus (Fin 2), G w ∂volume ≤ ENNReal.ofReal K₀ := by
  classical
  let M₀ : Matrix (Fin 2) (Fin 2) ℝ := A₀.map (Int.cast : ℤ → ℝ)
  let M₀i : Matrix (Fin 2) (Fin 2) ℝ := (unimodularInvMatrix A₀).map (Int.cast : ℤ → ℝ)
  set Λ₀ : ℝ := perronEigenvalue2x2 M₀
  have hΛ₀_gt : 1 < Λ₀ := (sl2_positive_eigenbasis_full hdet hpos).1
  have hΛ₀_pos : 0 < Λ₀ := by linarith
  have hN_rpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN_pos
  have hsqrt_inv_lt : Real.sqrt Λ₀⁻¹ < 1 := by
    rw [Real.sqrt_lt' one_pos]; norm_num; exact inv_lt_one_of_one_lt₀ hΛ₀_gt
  have hden_pos : 0 < 1 - Real.sqrt Λ₀⁻¹ := sub_pos.mpr hsqrt_inv_lt
  let S₀ : ℝ := 1 + 4 * Real.sqrt (2 * (N : ℝ) * C₀ * ε) * (2 / (1 - Real.sqrt Λ₀⁻¹))
  let K₀ : ℝ := S₀ ^ 2
  have hS₀_pos : 0 < S₀ := by positivity
  refine ⟨K₀, by positivity, fun n z ↦ ?_⟩
  let g := gl2OfDetOne hdet
  let S := UnitAddTorus.matrixAutomorphism g
  let D : Set (UnitAddTorus (Fin 2)) :=
    {y | ∀ j < 2 * n + 1, unitAddTorusDist ((S^[j]) ((S.symm^[n]) y))
      ((S^[j]) ((S.symm^[n]) z)) < ε}
  obtain ⟨x_z, hx_z⟩ := TauCeti.UnitAddTorus.surjective_coe (d := Fin 2) z
  let rk : Fin (2 * n + 1) → ℝ := fun k ↦ C₀ * ε * (Λ₀⁻¹ ^ (2 * n - (k : ℕ)) + Λ₀⁻¹ ^ (k : ℕ))
  let cki : Fin (2 * n + 1) × Fin 2 → ℝ := fun ki ↦
    ((M₀ ^ (ki.1 : ℕ)) *ᵥ ((M₀i ^ n) *ᵥ x_z)) ki.2
  let badSet : Fin (2 * n + 1) × Fin 2 → Set (UnitAddTorus (Fin 2)) := fun ki ↦
    {w : UnitAddTorus (Fin 2) |
      ∃ y : ℝ, |y - cki ki| ≤ rk ki.1 ∧
        ∃ m : ℤ, ((y : UnitAddCircle) - w ki.2) = (((m : ℝ) / N : ℝ) : UnitAddCircle)}
  have hbad_props : ∀ ki, MeasurableSet (badSet ki) ∧
      (volume (badSet ki)).toReal ≤ 2 * (N : ℝ) * rk ki.1 := fun ki ↦
    volume_shift_hits_grid_le N hN_pos ki.2 (cki ki) (rk ki.1) (by dsimp only [rk]; positivity)
  let Lset : UnitAddTorus (Fin 2) → Finset (Fin (2 * n + 1) × Fin 2) := fun w ↦
    Finset.univ.filter fun ki ↦ w ∈ badSet ki
  have hf_le_sq : ∀ w : UnitAddTorus (Fin 2),
      (@Finset.filter _ (fun E ↦ (E ∩ D).Nonempty) (Classical.decPred _)
        (((shiftedGridPartition N hN_pos w).dynamicalRefinement S (2 * n + 1)).preimage
          (S.symm^[n])).parts).card ≤ ((Lset w).card + 1) ^ 2 := fun w ↦ by
    let P := shiftedGridPartition N hN_pos w
    let Q := (P.dynamicalRefinement S (2 * n + 1)).preimage (S.symm^[n])
    let filt := @Finset.filter _ (fun E ↦ (E ∩ D).Nonempty) (Classical.decPred _) Q.parts
    let L := (Lset w).card
    let eL : Fin L ≃ Lset w := (Fintype.equivFinOfCardEq (Fintype.card_coe (Lset w))).symm
    have hrk_lt : ∀ k : Fin (2 * n + 1), rk k < 1 / (2 * (N : ℝ)) := fun k ↦ by
      have h1 : Λ₀⁻¹ ^ (2 * n - (k : ℕ)) ≤ 1 :=
        pow_le_one₀ (by positivity) (inv_lt_one_of_one_lt₀ hΛ₀_gt).le
      have h2 : Λ₀⁻¹ ^ (k : ℕ) ≤ 1 :=
        pow_le_one₀ (by positivity) (inv_lt_one_of_one_lt₀ hΛ₀_gt).le
      have h3 : rk k ≤ 2 * C₀ * ε := by
        dsimp only [rk]
        have hsum : Λ₀⁻¹ ^ (2 * n - (k : ℕ)) + Λ₀⁻¹ ^ (k : ℕ) ≤ 2 := by linarith
        nlinarith [mul_nonneg hC₀_pos.le hε_pos.le]
      exact h3.trans_lt hC₀ε_lt
    let rw_real : Fin 2 → ℝ := fun i ↦ (AddCircle.equivIco (1 : ℝ) 0 (w i)).1
    have hrw_π : ∀ i : Fin 2, (rw_real i : UnitAddCircle) = w i := fun i ↦
      AddCircle.coe_equivIco (p := (1 : ℝ)) (a := 0)
    let baseInt : Fin (2 * n + 1) × Fin 2 → ℤ := fun ki ↦
      ⌊(N : ℝ) * (cki ki - rk ki.1 - rw_real ki.2)⌋
    let vec_of : Fin (2 * n + 1) × Fin 2 → (Fin 2 → ℝ) := fun ki j ↦
      (M₀ ^ (ki.1 : ℕ) * M₀i ^ n) ki.2 j
    let thr_of : Fin (2 * n + 1) × Fin 2 → ℝ := fun ki ↦
      ((baseInt ki + 1 : ℤ) : ℝ) / (N : ℝ) + rw_real ki.2 - cki ki
    have hlift_D : ∀ y ∈ D, ∃ d_y : Fin 2 → ℝ, πU (x_z + d_y) = y ∧
        ∀ ki : Fin (2 * n + 1) × Fin 2, |vec_of ki ⬝ᵥ d_y| ≤ rk ki.1 := fun y hyD ↦ by
      obtain ⟨xz', xy', hxz', hxy', hbd⟩ := hbowen n z y ε hε_pos hε_le hyD
      let d_y : Fin 2 → ℝ := xy' - xz'
      refine ⟨d_y, ?_, fun ki ↦ ?_⟩
      · have hsum : πU (x_z + d_y) = πU x_z + (πU xy' - πU xz') := by
          ext i; simp only [πU, d_y, Pi.add_apply, Pi.sub_apply, QuotientAddGroup.mk_add,
            QuotientAddGroup.mk_sub]
        have hx1 : πU x_z = z := hx_z
        have hx2 : πU xz' = z := hxz'
        have hx3 : πU xy' = y := hxy'
        rw [hsum, hx1, hx2, hx3]; abel
      · have hvec : vec_of ki ⬝ᵥ d_y = ((M₀ ^ (ki.1 : ℕ)) *ᵥ ((M₀i ^ n) *ᵥ d_y)) ki.2 := by
          rw [Matrix.mulVec_mulVec]; rfl
        rw [hvec]
        set v := (M₀ ^ (ki.1 : ℕ)) *ᵥ ((M₀i ^ n) *ᵥ d_y)
        have hsq : (v ki.2) ^ 2 ≤ ‖WithLp.toLp 2 v‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
          rcases ki with ⟨k, i⟩; dsimp only; fin_cases i
          · simp only [Fin.zero_eta, Real.norm_eq_abs, sq_abs]; nlinarith [sq_nonneg (v 1)]
          · simp only [Fin.mk_one, Real.norm_eq_abs, sq_abs]; nlinarith [sq_nonneg (v 0)]
        have habs : |v ki.2| ≤ ‖WithLp.toLp 2 v‖ := by
          nlinarith [sq_abs (v ki.2), abs_nonneg (v ki.2), norm_nonneg (WithLp.toLp 2 v)]
        exact habs.trans (hbd ki.1)
    let sigOf : (Fin 2 → ℝ) → (Fin L → Bool) := fun d_y r ↦
      decide (thr_of (eL r).1 ≤ vec_of (eL r).1 ⬝ᵥ d_y)
    have hsame_cell : ∀ {y₁ y₂ : UnitAddTorus (Fin 2)} {d₁ d₂ : Fin 2 → ℝ},
        πU (x_z + d₁) = y₁ → πU (x_z + d₂) = y₂ →
        (∀ ki, |vec_of ki ⬝ᵥ d₁| ≤ rk ki.1) → (∀ ki, |vec_of ki ⬝ᵥ d₂| ≤ rk ki.1) →
        sigOf d₁ = sigOf d₂ →
        ∀ E₁ ∈ Q.parts, ∀ E₂ ∈ Q.parts, y₁ ∈ E₁ → y₂ ∈ E₂ → E₁ = E₂ := by
      intro y₁ y₂ d₁ d₂ hπ1 hπ2 hbd1 hbd2 hsig E₁ hE₁ E₂ hE₂ hy1 hy2
      have hcoord_eq : ∀ (ki : Fin (2 * n + 1) × Fin 2),
          ⌊(N : ℝ) * (AddCircle.equivIco (1 : ℝ) 0
              (((S^[(ki.1 : ℕ)]) ((S.symm^[n]) y₁) - w) ki.2)).1⌋₊ =
            ⌊(N : ℝ) * (AddCircle.equivIco (1 : ℝ) 0
              (((S^[(ki.1 : ℕ)]) ((S.symm^[n]) y₂) - w) ki.2)).1⌋₊ := fun ki ↦ by
        let t₁ : ℝ := cki ki + vec_of ki ⬝ᵥ d₁
        let t₂ : ℝ := cki ki + vec_of ki ⬝ᵥ d₂
        have ht_coe : ∀ (y : UnitAddTorus (Fin 2)) (d : Fin 2 → ℝ), πU (x_z + d) = y →
            ((S^[(ki.1 : ℕ)]) ((S.symm^[n]) y) - w) ki.2 =
              (((cki ki + vec_of ki ⬝ᵥ d) - rw_real ki.2 : ℝ) : UnitAddCircle) := fun y d hπ ↦ by
          rw [← hπ]
          change (((S^[(ki.1 : ℕ)])
            ((S.symm^[n]) (fun i ↦ ((x_z + d) i : UnitAddCircle)))) - w) ki.2 = _
          rw [matrixAutomorphism_symm_iter_coe (g := g), matrixAutomorphism_iter_coe (g := g)]
          simp only [Pi.sub_apply, ← hrw_π ki.2, ← QuotientAddGroup.mk_sub]
          congr 1
          have hlin : ((M₀ ^ (ki.1 : ℕ)) *ᵥ ((M₀i ^ n) *ᵥ (x_z + d))) ki.2 =
              cki ki + vec_of ki ⬝ᵥ d := by
            rw [Matrix.mulVec_add, Matrix.mulVec_add, Pi.add_apply]
            have hv : ((M₀ ^ (ki.1 : ℕ)) *ᵥ ((M₀i ^ n) *ᵥ d)) ki.2 = vec_of ki ⬝ᵥ d := by
              rw [Matrix.mulVec_mulVec]; rfl
            rw [hv]
          exact congrArg (· - rw_real ki.2) hlin
        have hfl_eq : ⌊(N : ℝ) * (t₁ - rw_real ki.2)⌋ = ⌊(N : ℝ) * (t₂ - rw_real ki.2)⌋ := by
          have hb := hbd1 ki; have hb2 := hbd2 ki; have hrk := hrk_lt ki.1
          have hrng : ∀ t, |t - cki ki| ≤ rk ki.1 →
              baseInt ki ≤ ⌊(N : ℝ) * (t - rw_real ki.2)⌋ ∧
              ⌊(N : ℝ) * (t - rw_real ki.2)⌋ ≤ baseInt ki + 1 := fun t ht ↦ by
            have hlow : (baseInt ki : ℝ) ≤ (N : ℝ) * (t - rw_real ki.2) := by
              have h1 := Int.floor_le ((N : ℝ) * (cki ki - rk ki.1 - rw_real ki.2))
              nlinarith [(abs_le.mp ht).1]
            have hhi : (N : ℝ) * (t - rw_real ki.2) < ((baseInt ki + 2 : ℤ) : ℝ) := by
              have h1 := Int.lt_floor_add_one ((N : ℝ) * (cki ki - rk ki.1 - rw_real ki.2))
              have h4 := mul_lt_mul_of_pos_left hrk hN_rpos
              rw [show (N : ℝ) * (1 / (2 * (N : ℝ))) = 1 / 2 by field_simp [hN_rpos.ne']] at h4
              push_cast; nlinarith [(abs_le.mp ht).2]
            exact ⟨Int.le_floor.mpr hlow, by have := Int.floor_lt.mpr hhi; omega⟩
          have hf1_rng := hrng t₁ (by simpa [t₁] using hb)
          have hf2_rng := hrng t₂ (by simpa [t₂] using hb2)
          by_cases hbad : w ∈ badSet ki
          · have hmemL : ki ∈ Lset w := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbad⟩
            let r : Fin L := eL.symm ⟨ki, hmemL⟩
            have her : (eL r).1 = ki := congrArg Subtype.val (eL.apply_symm_apply ⟨ki, hmemL⟩)
            have hbit := congrFun hsig r; simp only [sigOf, her] at hbit
            have hiff : ∀ t d, t = cki ki + vec_of ki ⬝ᵥ d →
                (thr_of ki ≤ vec_of ki ⬝ᵥ d ↔ ((baseInt ki + 1 : ℤ) : ℝ) ≤
                  (N : ℝ) * (t - rw_real ki.2)) := fun t d ht ↦ by
              rw [ht]; dsimp only [thr_of]
              constructor <;> intro h
              · have := mul_le_mul_of_nonneg_left h hN_rpos.le
                have hcan := mul_div_cancel₀ ((baseInt ki + 1 : ℤ) : ℝ) hN_rpos.ne'
                nlinarith
              · have hmul : ((baseInt ki + 1 : ℤ) : ℝ) ≤
                    (cki ki + vec_of ki ⬝ᵥ d - rw_real ki.2) * (N : ℝ) := by linarith
                have := (div_le_iff₀ hN_rpos).mpr hmul
                linarith
            by_cases hc1 : thr_of ki ≤ vec_of ki ⬝ᵥ d₁
            · have hc2 : thr_of ki ≤ vec_of ki ⬝ᵥ d₂ := by
                rw [decide_eq_true hc1] at hbit; exact of_decide_eq_true hbit.symm
              have := Int.le_floor.mpr ((hiff t₁ d₁ rfl).mp hc1)
              have := Int.le_floor.mpr ((hiff t₂ d₂ rfl).mp hc2); omega
            · have hc2 : ¬ thr_of ki ≤ vec_of ki ⬝ᵥ d₂ := by
                rw [decide_eq_false hc1] at hbit; exact of_decide_eq_false hbit.symm
              have := Int.floor_lt.mpr (not_le.mp (mt (hiff t₁ d₁ rfl).mpr hc1))
              have := Int.floor_lt.mpr (not_le.mp (mt (hiff t₂ d₂ rfl).mpr hc2)); omega
          · have hno_cross : ∀ t, |t - cki ki| ≤ rk ki.1 →
                (N : ℝ) * (t - rw_real ki.2) < ((baseInt ki + 1 : ℤ) : ℝ) := fun t ht ↦ by
              by_contra hge; push Not at hge
              let y₀ : ℝ := ((baseInt ki + 1 : ℤ) : ℝ) / (N : ℝ) + rw_real ki.2
              have h1 : cki ki - rk ki.1 ≤ y₀ := by
                have := Int.lt_floor_add_one ((N : ℝ) * (cki ki - rk ki.1 - rw_real ki.2))
                have h2 : (cki ki - rk ki.1 - rw_real ki.2) * (N : ℝ) <
                    ((baseInt ki + 1 : ℤ) : ℝ) := by push_cast; linarith
                have h3 := (lt_div_iff₀ hN_rpos).mpr h2; dsimp only [y₀]; linarith
              have h2 : y₀ ≤ t := by
                have h3 := (div_le_iff₀ hN_rpos).mpr
                  (by linarith : ((baseInt ki + 1 : ℤ) : ℝ) ≤ (t - rw_real ki.2) * (N : ℝ))
                dsimp only [y₀]; linarith
              exact hbad ⟨y₀, abs_le.mpr ⟨by linarith, by linarith [(abs_le.mp ht).2]⟩,
                baseInt ki + 1, by dsimp only [y₀]; rw [QuotientAddGroup.mk_add, hrw_π ki.2,
                  add_sub_cancel_right]⟩
            have := Int.floor_lt.mpr (hno_cross t₁ (by simpa [t₁] using hb))
            have := Int.floor_lt.mpr (hno_cross t₂ (by simpa [t₂] using hb2)); omega
        rw [ht_coe y₁ d₁ hπ1, ht_coe y₂ d₂ hπ2]
        have hfl_mod : ∀ u : ℝ,
            ⌊(N : ℝ) * (AddCircle.equivIco (1 : ℝ) 0 (u : UnitAddCircle)).1⌋₊ =
              (⌊(N : ℝ) * u⌋ % (N : ℤ)).toNat := fun u ↦ by
          have heq : (AddCircle.equivIco (1 : ℝ) 0 (u : UnitAddCircle)).1 = Int.fract u := by
            simp [AddCircle.coe_equivIco_mk_apply]
          rw [heq]
          have hNu : (N : ℝ) * Int.fract u = (N : ℝ) * u - (((N : ℤ) * ⌊u⌋ : ℤ) : ℝ) := by
            rw [Int.fract]; push_cast; ring
          have hfl : (⌊(N : ℝ) * Int.fract u⌋ : ℤ) = ⌊(N : ℝ) * u⌋ - (N : ℤ) * ⌊u⌋ := by
            rw [hNu, Int.floor_sub_intCast]
          have hnn : 0 ≤ (N : ℝ) * Int.fract u := mul_nonneg hN_rpos.le (Int.fract_nonneg u)
          have hlt : (N : ℝ) * Int.fract u < ((N : ℤ) : ℝ) := by
            simpa using mul_lt_of_lt_one_right hN_rpos (Int.fract_lt_one u)
          have hfl_nn : 0 ≤ ⌊(N : ℝ) * Int.fract u⌋ := Int.floor_nonneg.mpr hnn
          have hfl_lt : ⌊(N : ℝ) * Int.fract u⌋ < (N : ℤ) := Int.floor_lt.mpr hlt
          have hmod : ⌊(N : ℝ) * u⌋ % (N : ℤ) = ⌊(N : ℝ) * Int.fract u⌋ := by
            rw [show ⌊(N : ℝ) * u⌋ = ⌊(N : ℝ) * Int.fract u⌋ + (N : ℤ) * ⌊u⌋ by omega,
              Int.add_mul_emod_self_left, Int.emod_eq_of_lt hfl_nn hfl_lt]
          rw [hmod]
          have hnat : (⌊(N : ℝ) * (Int.fract u)⌋₊ : ℤ) = ⌊(N : ℝ) * Int.fract u⌋ :=
            Int.natCast_floor_eq_floor hnn
          omega
        rw [hfl_mod, hfl_mod, hfl_eq]
      obtain ⟨-, D₁, hD₁, rfl⟩ := Finpartition.mem_parts_preimage_iff.mp hE₁
      obtain ⟨-, D₂, hD₂, rfl⟩ := Finpartition.mem_parts_preimage_iff.mp hE₂
      suffices hDeq : D₁ = D₂ by rw [hDeq]
      have hall_k : ∀ k < 2 * n + 1, ∃ A ∈ P.parts,
          (S^[k]) ((S.symm^[n]) y₁) ∈ A ∧ (S^[k]) ((S.symm^[n]) y₂) ∈ A := fun k hk ↦ by
        have hsup : (⋃ A ∈ P.parts, A) = Set.univ := by
          simpa [Finset.sup_id_set_eq_sUnion] using P.sup_parts
        obtain ⟨A, hAP, hy1A⟩ := Set.mem_iUnion₂.mp (hsup.symm ▸ Set.mem_univ _)
        obtain ⟨i, j, hAeq⟩ := (shiftedGridPartition_props N hN_pos w).2.1 A hAP
        refine ⟨A, hAP, hy1A, ?_⟩; rw [hAeq] at hy1A ⊢
        have hc : ∀ (idx : Fin 2) (a : Fin N),
            (AddCircle.equivIco (1 : ℝ) 0 (((S^[k]) ((S.symm^[n]) y₁) - w) idx)).1 ∈
              Ico ((a : ℝ) / N) (((a : ℕ) + 1 : ℝ) / N) →
            (AddCircle.equivIco (1 : ℝ) 0 (((S^[k]) ((S.symm^[n]) y₂) - w) idx)).1 ∈
              Ico ((a : ℝ) / N) (((a : ℕ) + 1 : ℝ) / N) := fun idx a ha ↦ by
          have hnn1 : 0 ≤ (N : ℝ) * (AddCircle.equivIco (1 : ℝ) 0
              (((S^[k]) ((S.symm^[n]) y₁) - w) idx)).1 :=
            mul_nonneg hN_rpos.le (by simpa using (AddCircle.equivIco (1 : ℝ) 0 _).2.1)
          have hnn2 : 0 ≤ (N : ℝ) * (AddCircle.equivIco (1 : ℝ) 0
              (((S^[k]) ((S.symm^[n]) y₂) - w) idx)).1 :=
            mul_nonneg hN_rpos.le (by simpa using (AddCircle.equivIco (1 : ℝ) 0 _).2.1)
          have hfl1 : ⌊(N : ℝ) * (AddCircle.equivIco (1 : ℝ) 0
              (((S^[k]) ((S.symm^[n]) y₁) - w) idx)).1⌋₊ = a.1 :=
            (Nat.floor_eq_iff hnn1).mpr ⟨by linarith [(div_le_iff₀ hN_rpos).mp ha.1],
              by linarith [(lt_div_iff₀ hN_rpos).mp ha.2]⟩
          have hfl2 : ⌊(N : ℝ) * (AddCircle.equivIco (1 : ℝ) 0
              (((S^[k]) ((S.symm^[n]) y₂) - w) idx)).1⌋₊ = a.1 :=
            (hcoord_eq (⟨k, hk⟩, idx)).symm.trans hfl1
          have h1 := Nat.floor_le hnn2
          have h2 := Nat.lt_floor_add_one ((N : ℝ) * (AddCircle.equivIco (1 : ℝ) 0
              (((S^[k]) ((S.symm^[n]) y₂) - w) idx)).1)
          rw [hfl2] at h1 h2
          exact ⟨(div_le_iff₀ hN_rpos).mpr (by linarith), (lt_div_iff₀ hN_rpos).mpr (by linarith)⟩
        exact ⟨hc 0 i hy1A.1, hc 1 j hy1A.2⟩
      have heq_dyn : ∀ (m : ℕ) {B₁ B₂ : Set (UnitAddTorus (Fin 2))},
          B₁ ∈ (P.dynamicalRefinement S m).parts → B₂ ∈ (P.dynamicalRefinement S m).parts →
          ∀ {u₁ u₂ : UnitAddTorus (Fin 2)}, u₁ ∈ B₁ → u₂ ∈ B₂ →
          (∀ k < m, ∃ A ∈ P.parts, (S^[k]) u₁ ∈ A ∧ (S^[k]) u₂ ∈ A) → B₁ = B₂ := fun m ↦ by
        induction m with
        | zero =>
          intro B₁ B₂ hB₁ hB₂ _ _ _ _ _
          exact (Finset.mem_singleton.mp (Finpartition.parts_top_subset Set.univ hB₁)).trans
            (Finset.mem_singleton.mp (Finpartition.parts_top_subset Set.univ hB₂)).symm
        | succ m ih =>
          intro B₁ B₂ hB₁ hB₂ u₁ u₂ hu₁ hu₂ hall
          rw [Finpartition.dynamicalRefinement_succ] at hB₁ hB₂
          obtain ⟨-, A₁, hA₁, C₁, -, hC₁, rfl⟩ := by
            simpa [Finpartition.parts_inf, Set.bot_eq_empty, and_assoc] using hB₁
          obtain ⟨-, A₂, hA₂, C₂, -, hC₂, rfl⟩ := by
            simpa [Finpartition.parts_inf, Set.bot_eq_empty, and_assoc] using hB₂
          obtain ⟨A, hAP, hu1A, hu2A⟩ := hall 0 (Nat.zero_lt_succ m)
          have hA1_eq : A₁ = A := by_contra fun hne ↦
            Set.disjoint_left.mp (P.disjoint hA₁ hAP hne) hu₁.1 hu1A
          have hA2_eq : A₂ = A := by_contra fun hne ↦
            Set.disjoint_left.mp (P.disjoint hA₂ hAP hne) hu₂.1 hu2A
          have hE_eq : C₁ = C₂ := ih hC₁ hC₂ hu₁.2 hu₂.2 fun k hk ↦ by
            obtain ⟨Ak, hAk, h1, h2⟩ := hall (k + 1) (Nat.succ_lt_succ hk)
            rw [Function.iterate_succ_apply] at h1 h2; exact ⟨Ak, hAk, h1, h2⟩
          rw [hA1_eq, hA2_eq, hE_eq]
      exact heq_dyn (2 * n + 1) hD₁ hD₂ hy1 hy2 hall_k
    choose yE hyE_E hyE_D using fun E : filt ↦ (Finset.mem_filter.mp E.2).2
    choose dE hdE_π hdE_bd using fun E : filt ↦ hlift_D (yE E) (hyE_D E)
    let code : Set (UnitAddTorus (Fin 2)) → (Fin L → Bool) := fun E ↦
      if hE : E ∈ filt then sigOf (dE ⟨E, hE⟩) else fun _ ↦ false
    have hcode_inj : Set.InjOn code (filt : Set (Set (UnitAddTorus (Fin 2)))) := by
      intro E₁ h₁ E₂ h₂ hEq; have h1f : E₁ ∈ filt := h₁; have h2f : E₂ ∈ filt := h₂
      simp only [code, h1f, h2f, ↓reduceDIte] at hEq
      exact hsame_cell (hdE_π ⟨E₁, h1f⟩) (hdE_π ⟨E₂, h2f⟩) (hdE_bd ⟨E₁, h1f⟩)
        (hdE_bd ⟨E₂, h2f⟩) hEq E₁ (Finset.mem_filter.mp h1f).1 E₂ (Finset.mem_filter.mp h2f).1
        (hyE_E ⟨E₁, h1f⟩) (hyE_E ⟨E₂, h2f⟩)
    rw [show (@Finset.filter _ (fun E ↦ (E ∩ D).Nonempty) (Classical.decPred _) Q.parts).card =
        filt.card from rfl, ← Finset.card_image_of_injOn hcode_inj]
    refine card_signPattern_2d_le L (fun r ↦ vec_of (eL r).1) (fun r ↦ thr_of (eL r).1)
      (filt.image code) fun σ hσ ↦ ?_
    obtain ⟨E, hEf, rfl⟩ := Finset.mem_image.mp hσ
    exact ⟨dE ⟨E, hEf⟩, by simp [code, hEf, sigOf]⟩
  have hsum_sqrt : ∑ ki : Fin (2 * n + 1) × Fin 2, Real.sqrt (2 * (N : ℝ) * rk ki.1) ≤
      4 * Real.sqrt (2 * (N : ℝ) * C₀ * ε) * (2 / (1 - Real.sqrt Λ₀⁻¹)) := by
    rw [Fintype.sum_prod_type, Finset.sum_comm, Fin.sum_univ_two, ← two_mul]
    have hgeom : ∀ m : ℕ, ∑ k ∈ Finset.range m, (Real.sqrt Λ₀⁻¹) ^ k ≤
        1 / (1 - Real.sqrt Λ₀⁻¹) := fun m ↦ by
      rw [geom_sum_eq hsqrt_inv_lt.ne, show ((Real.sqrt Λ₀⁻¹) ^ m - 1) / (Real.sqrt Λ₀⁻¹ - 1) =
        (1 - (Real.sqrt Λ₀⁻¹) ^ m) / (1 - Real.sqrt Λ₀⁻¹) by
          rw [← neg_div_neg_eq]; congr 1 <;> ring]
      exact div_le_div_of_nonneg_right (by linarith [pow_nonneg (Real.sqrt_nonneg Λ₀⁻¹) m])
        hden_pos.le
    have hterm : ∀ k : Fin (2 * n + 1), Real.sqrt (2 * (N : ℝ) * rk k) ≤
        Real.sqrt (2 * (N : ℝ) * C₀ * ε) *
          ((Real.sqrt Λ₀⁻¹) ^ (2 * n - (k : ℕ)) + (Real.sqrt Λ₀⁻¹) ^ (k : ℕ)) := fun k ↦ by
      dsimp only [rk]
      rw [show 2 * (N : ℝ) * (C₀ * ε * (Λ₀⁻¹ ^ (2 * n - (k : ℕ)) + Λ₀⁻¹ ^ (k : ℕ))) =
        (2 * (N : ℝ) * C₀ * ε) * (Λ₀⁻¹ ^ (2 * n - (k : ℕ)) + Λ₀⁻¹ ^ (k : ℕ)) by ring,
        Real.sqrt_mul (by positivity)]
      refine mul_le_mul_of_nonneg_left (Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩)
        (Real.sqrt_nonneg _)
      have hsq_pow : ∀ m : ℕ, ((Real.sqrt Λ₀⁻¹) ^ m) ^ 2 = Λ₀⁻¹ ^ m := fun m ↦ by
        rw [← pow_mul, mul_comm m 2, pow_mul, Real.sq_sqrt (by positivity)]
      rw [add_sq, hsq_pow, hsq_pow]
      linarith [mul_nonneg (pow_nonneg (Real.sqrt_nonneg Λ₀⁻¹) (2 * n - (k : ℕ)))
        (pow_nonneg (Real.sqrt_nonneg Λ₀⁻¹) (k : ℕ))]
    have hs1 : ∑ k : Fin (2 * n + 1), (Real.sqrt Λ₀⁻¹) ^ (k : ℕ) ≤ 1 / (1 - Real.sqrt Λ₀⁻¹) := by
      rw [Fin.sum_univ_eq_sum_range (fun j ↦ (Real.sqrt Λ₀⁻¹) ^ j) (2 * n + 1)]; exact hgeom _
    have hs2 : ∑ k : Fin (2 * n + 1), (Real.sqrt Λ₀⁻¹) ^ (2 * n - (k : ℕ)) ≤
        1 / (1 - Real.sqrt Λ₀⁻¹) := by
      rw [show ∑ k : Fin (2 * n + 1), (Real.sqrt Λ₀⁻¹) ^ (2 * n - (k : ℕ)) =
          ∑ k : Fin (2 * n + 1), (Real.sqrt Λ₀⁻¹) ^ (k : ℕ) from
        Fintype.sum_equiv Fin.revPerm _ _ fun k ↦ by simp [Fin.val_rev]]
      exact hs1
    calc 2 * ∑ k : Fin (2 * n + 1), Real.sqrt (2 * (N : ℝ) * rk k)
        ≤ 2 * ∑ k : Fin (2 * n + 1), Real.sqrt (2 * (N : ℝ) * C₀ * ε) *
            ((Real.sqrt Λ₀⁻¹) ^ (2 * n - (k : ℕ)) + (Real.sqrt Λ₀⁻¹) ^ (k : ℕ)) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ hterm k) zero_le_two
      _ = 2 * Real.sqrt (2 * (N : ℝ) * C₀ * ε) *
            (∑ k : Fin (2 * n + 1), (Real.sqrt Λ₀⁻¹) ^ (2 * n - (k : ℕ)) +
              ∑ k : Fin (2 * n + 1), (Real.sqrt Λ₀⁻¹) ^ (k : ℕ)) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib]; ring
      _ ≤ 2 * Real.sqrt (2 * (N : ℝ) * C₀ * ε) *
            (1 / (1 - Real.sqrt Λ₀⁻¹) + 1 / (1 - Real.sqrt Λ₀⁻¹)) :=
          mul_le_mul_of_nonneg_left (add_le_add hs2 hs1) (by positivity)
      _ ≤ 4 * Real.sqrt (2 * (N : ℝ) * C₀ * ε) * (2 / (1 - Real.sqrt Λ₀⁻¹)) := by
          rw [show 1 / (1 - Real.sqrt Λ₀⁻¹) + 1 / (1 - Real.sqrt Λ₀⁻¹) =
            2 / (1 - Real.sqrt Λ₀⁻¹) by ring]
          nlinarith [Real.sqrt_nonneg (2 * (N : ℝ) * C₀ * ε), div_nonneg zero_le_two hden_pos.le]
  let G1 : UnitAddTorus (Fin 2) → ℝ≥0∞ := fun w ↦
    ∑ ki : Fin (2 * n + 1) × Fin 2, (badSet ki).indicator (fun _ ↦ (1 : ℝ≥0∞)) w
  let G2 : UnitAddTorus (Fin 2) → ℝ≥0∞ := fun w ↦
    ∑ ki : Fin (2 * n + 1) × Fin 2, ∑ lj : Fin (2 * n + 1) × Fin 2,
      (badSet ki ∩ badSet lj).indicator (fun _ ↦ (1 : ℝ≥0∞)) w
  let G : UnitAddTorus (Fin 2) → ℝ≥0∞ := fun w ↦ 1 + 2 * G1 w + G2 w
  have hmeas1 : Measurable G1 :=
    Finset.measurable_sum _ fun ki _ ↦ measurable_const.indicator (hbad_props ki).1
  have hmeas2 : Measurable G2 :=
    Finset.measurable_sum _ fun ki _ ↦ Finset.measurable_sum _ fun lj _ ↦
      measurable_const.indicator ((hbad_props ki).1.inter (hbad_props lj).1)
  have hmeasG : Measurable G := (measurable_const.add (measurable_const.mul hmeas1)).add hmeas2
  refine ⟨G, hmeasG, fun w ↦ ?_, ?_⟩
  · refine ((Nat.cast_le (α := ℝ≥0∞)).mpr (hf_le_sq w)).trans_eq ?_
    have hsum_L : ((Lset w).card : ℝ≥0∞) = G1 w := by
      dsimp only [Lset, G1]; rw [Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun ki _ ↦ ?_; by_cases h : w ∈ badSet ki <;> simp [h]
    have hsq_ind : G1 w ^ 2 = G2 w := by
      dsimp only [G1, G2]; rw [sq, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun ki _ ↦ Finset.sum_congr rfl fun lj _ ↦ ?_
      by_cases h1 : w ∈ badSet ki <;> by_cases h2 : w ∈ badSet lj <;> simp [h1, h2]
    dsimp only [G]; rw [Nat.cast_pow, Nat.cast_add, Nat.cast_one, hsum_L, ← hsq_ind]; ring
  · have : IsProbabilityMeasure (volume : Measure (UnitAddTorus (Fin 2))) :=
      UnitAddTorus.isProbabilityMeasure_volume
    have hG_int : ∫⁻ w, G w ∂volume =
        1 + 2 * (∑ ki, volume (badSet ki)) + ∑ ki, ∑ lj, volume (badSet ki ∩ badSet lj) := by
      have hint1 : ∫⁻ w, G1 w ∂volume = ∑ ki, volume (badSet ki) := by
        dsimp only [G1]
        rw [lintegral_finset_sum_fun _ _ _ fun ki _ ↦ measurable_const.indicator (hbad_props ki).1]
        exact Finset.sum_congr rfl fun ki _ ↦ lintegral_indicator_one (hbad_props ki).1
      have hint2 : ∫⁻ w, G2 w ∂volume = ∑ ki, ∑ lj, volume (badSet ki ∩ badSet lj) := by
        dsimp only [G2]
        rw [lintegral_finset_sum_fun _ _ _ fun ki _ ↦ Finset.measurable_sum _ fun lj _ ↦
          measurable_const.indicator ((hbad_props ki).1.inter (hbad_props lj).1)]
        refine Finset.sum_congr rfl fun ki _ ↦ ?_
        rw [lintegral_finset_sum_fun _ _ _ fun lj _ ↦
          measurable_const.indicator ((hbad_props ki).1.inter (hbad_props lj).1)]
        exact Finset.sum_congr rfl fun lj _ ↦
          lintegral_indicator_one ((hbad_props ki).1.inter (hbad_props lj).1)
      have h12 : ∫⁻ w, (1 + 2 * G1 w + G2 w) ∂volume =
          ∫⁻ w, (1 + 2 * G1 w) ∂volume + ∫⁻ w, G2 w ∂volume :=
        lintegral_add_left (measurable_const.add (measurable_const.mul hmeas1)) G2
      have h1 : ∫⁻ w, (1 + 2 * G1 w) ∂volume =
          (∫⁻ _w, (1 : ℝ≥0∞) ∂volume) + ∫⁻ w, 2 * G1 w ∂volume :=
        lintegral_add_left measurable_const _
      change ∫⁻ w, (1 + 2 * G1 w + G2 w) ∂volume = _
      rw [h12, h1, lintegral_const, measure_univ, mul_one, lintegral_const_mul _ hmeas1, hint1,
        hint2]
    rw [hG_int]
    set T := ∑ ki : Fin (2 * n + 1) × Fin 2, Real.sqrt (2 * (N : ℝ) * rk ki.1)
    have h1_le : ∑ ki, volume (badSet ki) ≤ ENNReal.ofReal T := by
      rw [ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ Real.sqrt_nonneg _]
      refine Finset.sum_le_sum fun ki _ ↦ ?_
      have hvol1 : (volume (badSet ki)).toReal ≤ 1 :=
        (ENNReal.toReal_mono ENNReal.one_ne_top
          ((measure_mono (Set.subset_univ _)).trans_eq measure_univ)).trans_eq ENNReal.toReal_one
      have hsq : (volume (badSet ki)).toReal ^ 2 ≤ 2 * (N : ℝ) * rk ki.1 := by
        rw [sq]; exact (mul_le_of_le_one_left ENNReal.toReal_nonneg hvol1).trans (hbad_props ki).2
      rw [← ENNReal.ofReal_toReal (measure_ne_top _ _)]
      exact ENNReal.ofReal_le_ofReal (Real.le_sqrt_of_sq_le hsq)
    have h2_le : ∑ ki, ∑ lj, volume (badSet ki ∩ badSet lj) ≤ ENNReal.ofReal (T ^ 2) := by
      rw [sq, Finset.sum_mul_sum, ENNReal.ofReal_sum_of_nonneg fun _ _ ↦
        Finset.sum_nonneg fun _ _ ↦ mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)]
      refine Finset.sum_le_sum fun ki _ ↦ ?_
      rw [ENNReal.ofReal_sum_of_nonneg fun _ _ ↦
        mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)]
      refine Finset.sum_le_sum fun lj _ ↦ ?_
      have h1 : (volume (badSet ki ∩ badSet lj)).toReal ≤ 2 * (N : ℝ) * rk ki.1 :=
        (ENNReal.toReal_mono (measure_ne_top _ _)
          (measure_mono Set.inter_subset_left)).trans (hbad_props ki).2
      have h2 : (volume (badSet ki ∩ badSet lj)).toReal ≤ 2 * (N : ℝ) * rk lj.1 :=
        (ENNReal.toReal_mono (measure_ne_top _ _)
          (measure_mono Set.inter_subset_right)).trans (hbad_props lj).2
      have hsq : (volume (badSet ki ∩ badSet lj)).toReal ^ 2 ≤
          (2 * (N : ℝ) * rk ki.1) * (2 * (N : ℝ) * rk lj.1) := by
        rw [sq]; exact mul_le_mul h1 h2 ENNReal.toReal_nonneg (by dsimp only [rk]; positivity)
      rw [← ENNReal.ofReal_toReal (measure_ne_top _ _),
        ← Real.sqrt_mul (by dsimp only [rk]; positivity)]
      exact ENNReal.ofReal_le_ofReal (Real.le_sqrt_of_sq_le hsq)
    have hT_nn : 0 ≤ T := Finset.sum_nonneg fun _ _ ↦ Real.sqrt_nonneg _
    calc 1 + 2 * (∑ ki, volume (badSet ki)) + ∑ ki, ∑ lj, volume (badSet ki ∩ badSet lj)
        ≤ ENNReal.ofReal 1 + ENNReal.ofReal 2 * ENNReal.ofReal T + ENNReal.ofReal (T ^ 2) := by
          rw [ENNReal.ofReal_one, ENNReal.ofReal_ofNat]
          exact add_le_add (add_le_add_right (mul_le_mul_right h1_le 2) 1) h2_le
      _ = ENNReal.ofReal ((1 + T) ^ 2) := by
          rw [← ENNReal.ofReal_mul zero_le_two, ← ENNReal.ofReal_add zero_le_one (by positivity),
            ← ENNReal.ofReal_add (by positivity) (sq_nonneg T)]; congr 1; ring
      _ ≤ ENNReal.ofReal K₀ :=
          ENNReal.ofReal_le_ofReal (by dsimp only [K₀, S₀]; nlinarith [hT_nn, hS₀_pos])

/-- **Uniqueness of the measure of maximal entropy (MME) for positive $\mathrm{SL}_2(\mathbb{Z})$
toral automorphisms**: Haar measure `volume` is the unique invariant Borel probability measure on
`UnitAddTorus (Fin 2)` whose Kolmogorov–Sinai metric entropy under
`UnitAddTorus.matrixEndomorphism A₀` equals `log (perronEigenvalue2x2 A₀)`. -/
theorem eq_volume_of_kolmogorovSinaiEntropy_eq_matrixEndomorphism
    {A₀ : Matrix (Fin 2) (Fin 2) ℤ} (hdet : A₀.det = 1) (hpos : ∀ i j, 0 < A₀ i j)
    {ν : Measure (UnitAddTorus (Fin 2))} [IsProbabilityMeasure ν]
    (hν : MeasurePreserving (UnitAddTorus.matrixEndomorphism A₀) ν ν)
    (hent : MeasureTheory.kolmogorovSinaiEntropy (UnitAddTorus.matrixEndomorphism A₀) ν =
      ENNReal.ofReal (Real.log (perronEigenvalue2x2 (A₀.map (Int.cast : ℤ → ℝ))))) :
    ν = (volume : Measure (UnitAddTorus (Fin 2))) := by
  classical
  let g := gl2OfDetOne hdet
  let S := UnitAddTorus.matrixAutomorphism g
  have hS_coe : (S : UnitAddTorus (Fin 2) → UnitAddTorus (Fin 2)) =
      UnitAddTorus.matrixEndomorphism A₀ := UnitAddTorus.matrixAutomorphism_def _
  set Λ₀ : ℝ := perronEigenvalue2x2 (A₀.map (Int.cast : ℤ → ℝ))
  have hΛ₀_gt : 1 < Λ₀ := (sl2_positive_eigenbasis_full hdet hpos).1
  have hΛ₀_pos : 0 < Λ₀ := by linarith
  have hlogΛ₀_pos : 0 < Real.log Λ₀ := Real.log_pos hΛ₀_gt
  have : IsProbabilityMeasure (volume : Measure (UnitAddTorus (Fin 2))) :=
    UnitAddTorus.isProbabilityMeasure_volume
  have herg : Ergodic S (volume : Measure (UnitAddTorus (Fin 2))) := by
    rw [hS_coe]
    refine (UnitAddTorus.ergodic_matrixEndomorphism_iff_no_periodic_dual
      (by rw [hdet]; decide)).mpr fun k hk m hm hper ↦ ?_
    have hdet_t : A₀ᵀ.det = 1 := by rw [Matrix.det_transpose, hdet]
    obtain ⟨hΛt_gt, vu, vs, αu, αs, -, -, hdecomp, -, hα_pow, -⟩ :=
      sl2_positive_eigenbasis_full hdet_t (fun i j ↦ hpos j i)
    let kR : Fin 2 → ℝ := fun i ↦ (k i : ℝ)
    have hkR_ne : kR ≠ 0 := fun h0 ↦ hk (funext fun i ↦ by
      have hi : (k i : ℝ) = 0 := congrFun h0 i
      exact Int.cast_eq_zero.mp hi)
    have hperR : ((A₀ᵀ.map (Int.cast : ℤ → ℝ)) ^ m) *ᵥ kR = kR := by
      ext i
      have h2 := congrArg (Int.cast : ℤ → ℝ) (congrFun hper i)
      have hpow_map : ∀ l : ℕ, (A₀ᵀ ^ l).map (Int.cast : ℤ → ℝ) =
          (A₀ᵀ.map (Int.cast : ℤ → ℝ)) ^ l := fun l ↦ by
        induction l with
        | zero => ext a b; fin_cases a <;> fin_cases b <;> simp
        | succ l ihl =>
          change (A₀ᵀ ^ l * A₀ᵀ).map (Int.castRingHom ℝ) = _
          rw [Matrix.map_mul, pow_succ, ← ihl]; rfl
      have h2' : ((A₀ᵀ ^ m).map (Int.cast : ℤ → ℝ) *ᵥ kR) i = kR i := by
        simpa only [kR, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Int.cast_add, Int.cast_mul,
          Matrix.map_apply] using h2
      rwa [hpow_map m] at h2'
    have hu_eq : perronEigenvalue2x2 (A₀ᵀ.map (Int.cast : ℤ → ℝ)) ^ m * αu kR = αu kR := by
      rw [← (hα_pow m kR).1, hperR]
    have hs_eq : (perronEigenvalue2x2 (A₀ᵀ.map (Int.cast : ℤ → ℝ)))⁻¹ ^ m * αs kR = αs kR := by
      rw [← (hα_pow m kR).2, hperR]
    have hpow_gt1 : 1 < perronEigenvalue2x2 (A₀ᵀ.map (Int.cast : ℤ → ℝ)) ^ m :=
      one_lt_pow₀ hΛt_gt hm.ne'
    have hpow_lt1 : (perronEigenvalue2x2 (A₀ᵀ.map (Int.cast : ℤ → ℝ)))⁻¹ ^ m < 1 :=
      pow_lt_one₀ (by positivity) (inv_lt_one_of_one_lt₀ hΛt_gt) hm.ne'
    exact hkR_ne (by
      rw [hdecomp kR, show αu kR = 0 by nlinarith, show αs kR = 0 by nlinarith]; simp)
  have hνS : MeasurePreserving S ν ν := by rwa [← hS_coe] at hν
  apply eq_of_absolutelyContinuous_of_ergodic_automorphism hνS herg
  by_contra hnot_ac; rw [Measure.AbsolutelyContinuous] at hnot_ac; push Not at hnot_ac
  obtain ⟨F₀, hF₀_vol, hF₀_ν⟩ := hnot_ac
  let α : ℝ := ν.real F₀
  have hα_pos : 0 < α := ENNReal.toReal_pos hF₀_ν (measure_ne_top ν F₀)
  obtain ⟨δ₀, C₀, hδ₀_pos, hδ₀_le8, hC₀_pos, hbowen_full⟩ := twoSided_bowen_diam_le hdet hpos
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (2 / δ₀)
  let N : ℕ := max N₀ 1; have hN_pos : 0 < N := by omega
  have hN_rpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN_pos
  have h2N_lt_δ₀ : (2 : ℝ) / N < δ₀ := by
    have h1 : 2 / δ₀ < N := hN₀.trans_le (by exact_mod_cast le_max_left N₀ 1)
    rwa [div_lt_iff₀ hδ₀_pos, mul_comm, ← div_lt_iff₀ hN_rpos] at h1
  let ε : ℝ := min δ₀ (1 / (8 * C₀ * (N : ℝ)))
  have hε_pos : 0 < ε := lt_min hδ₀_pos (by positivity)
  have hε_le_δ₀ : ε ≤ δ₀ := min_le_left _ _
  have hC₀ε_lt : 2 * C₀ * ε < 1 / (2 * (N : ℝ)) := by
    calc 2 * C₀ * ε ≤ 2 * C₀ * (1 / (8 * C₀ * (N : ℝ))) :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
      _ = 1 / (4 * (N : ℝ)) := by field_simp [hC₀_pos.ne', hN_rpos.ne']; ring
      _ < 1 / (2 * (N : ℝ)) := div_lt_div_of_pos_left one_pos (by positivity) (by linarith)
  obtain ⟨cPack, hcPack_pos, hpack_low⟩ := exists_volume_bowenBall_ge_matrixEndomorphism
    hdet hpos 0 (half_pos hε_pos)
  obtain ⟨K₀, hK₀_pos, hK₀_maj⟩ := atom_hits_bowenBall_bound hdet hpos hN_pos hδ₀_pos hδ₀_le8
    hC₀_pos hbowen_full hε_pos hε_le_δ₀ hC₀ε_lt
  let Mconst : ℝ := 3 * K₀ * cPack⁻¹
  have hMconst_pos : 0 < Mconst := by positivity
  let ρ : ℝ := min (1 / 2) (Real.exp (-(2 / α) * (Real.log Mconst + Real.log 2 + 2)))
  have hρ_pos : 0 < ρ := lt_min (by norm_num) (Real.exp_pos _)
  have hρ_lt1 : ρ < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have hlogρ_neg : Real.log ρ < 0 := Real.log_neg hρ_pos hρ_lt1
  have hlogρ_small : (α / 2) * Real.log ρ + Real.log Mconst + Real.log 2 < -1 := by
    have h1 : Real.log ρ ≤ -(2 / α) * (Real.log Mconst + Real.log 2 + 2) := by
      have h2 := Real.log_le_log hρ_pos (min_le_right _ _); rwa [Real.log_exp] at h2
    have h4 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ α / 2)
    have h5 : (α / 2) * (-(2 / α) * (Real.log Mconst + Real.log 2 + 2)) =
        -(Real.log Mconst + Real.log 2 + 2) := by field_simp [hα_pos.ne']
    linarith
  obtain ⟨U, hF₀U, hU_open, hU_vol⟩ :=
    F₀.exists_isOpen_lt_of_lt (μ := (volume : Measure (UnitAddTorus (Fin 2)))) (ENNReal.ofReal ρ)
      (by rw [hF₀_vol]; exact ENNReal.ofReal_pos.mpr hρ_pos)
  obtain ⟨K, hKU, hK_comp, hK_diff⟩ :=
    hU_open.measurableSet.exists_isCompact_sdiff_lt (measure_ne_top ν U)
      (ENNReal.ofReal_pos.mpr (half_pos hα_pos)).ne'
  have hK_ν_ge : α / 2 ≤ ν.real K := by
    have h1 : ENNReal.ofReal α ≤ ν K + ν (U \ K) := by
      have hα_eq : ENNReal.ofReal α = ν F₀ := ENNReal.ofReal_toReal (measure_ne_top ν F₀)
      rw [hα_eq]
      exact (measure_mono hF₀U).trans ((by rw [Set.union_sdiff_cancel hKU] : ν U = _).trans_le
        (measure_union_le _ _))
    have h2 := ENNReal.toReal_mono
      (ENNReal.add_ne_top.mpr ⟨measure_ne_top ν K, measure_ne_top ν _⟩) h1
    rw [ENNReal.toReal_ofReal hα_pos.le, ENNReal.toReal_add (measure_ne_top ν K)
      (measure_ne_top ν _)] at h2
    have h3 : ν.real (U \ K) < α / 2 := ENNReal.toReal_lt_of_lt_ofReal hK_diff
    change α ≤ ν.real K + ν.real (U \ K) at h2; linarith
  let eU := euclideanTorusHomeomorphUnitAddTorus 2
  obtain ⟨δU, hδU_pos, hδU_sub⟩ :=
    (hK_comp.image eU.symm.continuous).exists_thickening_subset_open
      (hU_open.preimage eU.continuous) (by rintro _ ⟨z, hz, rfl⟩; simpa using hKU hz)
  have hdiam_raw : ∀ (m : ℕ) (z y : UnitAddTorus (Fin 2)) (r : ℝ), 0 < r → r ≤ δ₀ →
      (∀ j < 2 * m + 1, unitAddTorusDist ((S^[j]) ((S.symm^[m]) y))
        ((S^[j]) ((S.symm^[m]) z)) < r) →
      unitAddTorusDist y z ≤ 2 * C₀ * r * Λ₀⁻¹ ^ m := fun m z y r hr hr_le hcl ↦ by
    obtain ⟨x_z, x_y, hx_z, hx_y, hbd⟩ := hbowen_full m z y r hr hr_le hcl
    have hkn := hbd ⟨m, by omega⟩
    have hM_mul_Mi :
        A₀.map (Int.cast : ℤ → ℝ) * (unimodularInvMatrix A₀).map (Int.cast : ℤ → ℝ) = 1 := by
      have h1 : A₀ * unimodularInvMatrix A₀ = 1 :=
        mul_unimodularInvMatrix_of_abs_det_eq_one (abs_det_eq_one_of_det_eq_one hdet)
      change A₀.map (Int.castRingHom ℝ) * (unimodularInvMatrix A₀).map (Int.castRingHom ℝ) = 1
      rw [← Matrix.map_mul, h1]; exact Matrix.map_one _ (map_zero _) (map_one _)
    have hpow_cancel : ∀ l : ℕ, (A₀.map (Int.cast : ℤ → ℝ) ^ l) *
        ((unimodularInvMatrix A₀).map (Int.cast : ℤ → ℝ) ^ l) = 1 := fun l ↦ by
      induction l with
      | zero => simp
      | succ l ih =>
        rw [pow_succ', pow_succ, Matrix.mul_assoc, ← Matrix.mul_assoc (A₀.map _ ^ l), ih,
          Matrix.one_mul, hM_mul_Mi]
    rw [Matrix.mulVec_mulVec, hpow_cancel m, Matrix.one_mulVec, show 2 * m - m = m by omega] at hkn
    rw [← hx_y, ← hx_z]
    exact ((unitAddTorusDist_coe_le_norm (WithLp.toLp 2 x_y) (WithLp.toLp 2 x_z)).trans
      hkn).trans_eq
      (by ring)
  obtain ⟨n₁, hn₁⟩ := (Filter.tendsto_atTop.mp (tendsto_pow_atTop_atTop_of_one_lt hΛ₀_gt)
    (max (4 * C₀ * ε / δU + 1) (cPack / ρ + 1))).exists
  let n : ℕ := max n₁ 1
  have hΛn_ge : max (4 * C₀ * ε / δU + 1) (cPack / ρ + 1) ≤ Λ₀ ^ n :=
    hn₁.trans (pow_le_pow_right₀ hΛ₀_gt.le (le_max_left _ _))
  have hdiam_lt : 2 * C₀ * ε * Λ₀⁻¹ ^ n < δU / 2 := by
    have h1 : 4 * C₀ * ε / δU < Λ₀ ^ n := lt_of_lt_of_le
      (by linarith [le_max_left (4 * C₀ * ε / δU + 1) (cPack / ρ + 1)]) hΛn_ge
    have h2 : 4 * C₀ * ε < Λ₀ ^ n * δU := (div_lt_iff₀ hδU_pos).mp h1
    rw [inv_pow]
    calc 2 * C₀ * ε * (Λ₀ ^ n)⁻¹ = (4 * C₀ * ε) / (2 * Λ₀ ^ n) := by ring
      _ < (Λ₀ ^ n * δU) / (2 * Λ₀ ^ n) := div_lt_div_of_pos_right h2 (by positivity)
      _ = δU / 2 := by field_simp [(pow_pos hΛ₀_pos n).ne']
  let F := toralAuto (abs_det_eq_one_of_det_eq_one hdet)
  have hsemF : ∀ k : ℕ, ∀ x : EuclideanTorus 2, (S^[k]) (eU x) = eU ((⇑F)^[k] x) := fun k ↦ by
    induction k with
    | zero => intro x; rfl
    | succ k ih =>
      intro x; rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, hS_coe]
      exact (semiconj_euclideanTorusHomeomorphUnitAddTorus_toralAuto
        (abs_det_eq_one_of_det_eq_one hdet) _).symm
  have h_bdda : BddAbove (Finset.card '' {s : Finset (EuclideanTorus 2) |
      IsMetricSeparated (⇑F) Set.univ (2 * n + 1) ε (s : Set (EuclideanTorus 2))}) :=
    ⟨Nat.floor (cPack⁻¹ * Λ₀ ^ (2 * n + 1)), fun _ ⟨s, hs, hcard⟩ ↦ hcard ▸ Nat.le_floor
      (sep_card_le_of_bowen_lower hdet hcPack_pos (2 * n + 1) (hpack_low (2 * n + 1)) hΛ₀_pos hs)⟩
  have hs_mem : sSup (Finset.card '' {s : Finset (EuclideanTorus 2) |
      IsMetricSeparated (⇑F) Set.univ (2 * n + 1) ε (s : Set (EuclideanTorus 2))}) ∈
      Finset.card '' {s : Finset (EuclideanTorus 2) |
        IsMetricSeparated (⇑F) Set.univ (2 * n + 1) ε (s : Set (EuclideanTorus 2))} :=
    Nat.sSup_mem ⟨0, ∅, by simp [isMetricSeparated_iff], Finset.card_empty⟩ h_bdda
  obtain ⟨s₀, hs₀_sep, hs₀_max⟩ := hs_mem
  have hs₀_span : IsMetricSpanning (⇑F) Set.univ (2 * n + 1) ε (s₀ : Set (EuclideanTorus 2)) :=
    fun y _ ↦ by
      by_contra! hfar
      have hy_not : y ∉ s₀ := fun hys ↦ by
        have hnot := hfar y hys; rw [mem_bowenBall_iff] at hnot; push Not at hnot
        obtain ⟨_, _, hge⟩ := hnot; rw [dist_self] at hge; exact hge.not_gt hε_pos
      have hins : IsMetricSeparated (⇑F) Set.univ (2 * n + 1) ε
          ((insert y s₀ : Finset (EuclideanTorus 2)) : Set (EuclideanTorus 2)) := by
        rw [Finset.coe_insert]; refine ⟨Set.subset_univ _, fun a ha b hb hab ↦ ?_⟩
        rcases Set.mem_insert_iff.mp ha with rfl | has <;>
          rcases Set.mem_insert_iff.mp hb with rfl | hbs
        · exact absurd rfl hab
        · have hnot := hfar b hbs; rw [mem_bowenBall_iff] at hnot; push Not at hnot; exact hnot
        · have hnot := hfar a has; rw [mem_bowenBall_iff] at hnot; push Not at hnot
          obtain ⟨j, hj, hge⟩ := hnot; exact ⟨j, hj, by rwa [dist_comm]⟩
        · exact hs₀_sep.2 has hbs hab
      have hle_sup := le_csSup h_bdda ⟨insert y s₀, hins, rfl⟩
      rw [← hs₀_max, Finset.card_insert_of_notMem hy_not] at hle_sup; omega
  let mapZ : EuclideanTorus 2 → UnitAddTorus (Fin 2) := fun x ↦ (S^[n]) (eU x)
  have hmapZ_inj : Function.Injective mapZ := (S.injective.iterate n).comp eU.injective
  let Z : Finset (UnitAddTorus (Fin 2)) := s₀.image mapZ
  let Dball : UnitAddTorus (Fin 2) → Set (UnitAddTorus (Fin 2)) := fun z ↦
    {y | ∀ j < 2 * n + 1, unitAddTorusDist ((S^[j]) ((S.symm^[n]) y))
      ((S^[j]) ((S.symm^[n]) z)) < ε}
  let Dhalf : UnitAddTorus (Fin 2) → Set (UnitAddTorus (Fin 2)) := fun z ↦
    {y | ∀ j < 2 * n + 1, unitAddTorusDist ((S^[j]) ((S.symm^[n]) y))
      ((S^[j]) ((S.symm^[n]) z)) < ε / 2}
  have hZ_cover : ∀ y : UnitAddTorus (Fin 2), ∃ z ∈ Z, y ∈ Dball z := fun y ↦ by
    obtain ⟨x, hx, hxy⟩ := hs₀_span (eU.symm ((S.symm^[n]) y)) (Set.mem_univ _)
    refine ⟨mapZ x, Finset.mem_image_of_mem mapZ hx, fun j hj ↦ ?_⟩
    dsimp only [mapZ]
    rw [continuousAddEquiv_symm_iterate_cancel S n, unitAddTorusDist_def, hsemF j x,
      eU.symm_apply_apply,
      show eU.symm ((S^[j]) ((S.symm^[n]) y)) = ((⇑F)^[j]) (eU.symm ((S.symm^[n]) y)) from
        eU.injective (by rw [eU.apply_symm_apply, ← hsemF j, eU.apply_symm_apply])]
    exact hxy j hj
  have hZ_card : (Z.card : ℝ) ≤ cPack⁻¹ * Λ₀ ^ (2 * n + 1) := by
    rw [Finset.card_image_of_injective _ hmapZ_inj]
    exact sep_card_le_of_bowen_lower hdet hcPack_pos (2 * n + 1) (hpack_low (2 * n + 1))
      hΛ₀_pos hs₀_sep
  let ZK : Finset (UnitAddTorus (Fin 2)) := Z.filter fun z ↦ (Dball z ∩ K).Nonempty
  have hZK_card : (ZK.card : ℝ) ≤ ρ * cPack⁻¹ * Λ₀ ^ (2 * n + 1) := by
    have hdisj : (ZK : Set (UnitAddTorus (Fin 2))).PairwiseDisjoint Dhalf := by
      intro z₁ hz₁ z₂ hz₂ hne; change Disjoint (Dhalf z₁) (Dhalf z₂); rw [Set.disjoint_left]
      intro y hy1 hy2
      obtain ⟨x₁, hx₁, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hz₁).1
      obtain ⟨x₂, hx₂, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hz₂).1
      obtain ⟨j, hj, hge⟩ := hs₀_sep.2 hx₁ hx₂ fun h ↦ hne (congrArg mapZ h)
      have h1 := hy1 j hj; have h2 := hy2 j hj; dsimp only [mapZ] at h1 h2
      rw [continuousAddEquiv_symm_iterate_cancel S n, hsemF j x₁, unitAddTorusDist_def,
        eU.symm_apply_apply] at h1
      rw [continuousAddEquiv_symm_iterate_cancel S n, hsemF j x₂, unitAddTorusDist_def,
        eU.symm_apply_apply] at h2
      linarith [dist_triangle_left ((⇑F)^[j] x₁) ((⇑F)^[j] x₂) (eU.symm ((S^[j]) ((S.symm^[n]) y)))]
    have hDhalf_sub_U : ∀ z ∈ ZK, Dhalf z ⊆ U := fun z hz y hy ↦ by
      obtain ⟨u, huD, huK⟩ := (Finset.mem_filter.mp hz).2
      have h1 := (hdiam_raw n z y ε hε_pos hε_le_δ₀ fun j hj ↦
        (hy j hj).trans (half_lt_self hε_pos)).trans_lt hdiam_lt
      have h2 := (hdiam_raw n z u ε hε_pos hε_le_δ₀ huD).trans_lt hdiam_lt
      have h3 : unitAddTorusDist y u < δU :=
        (unitAddTorusDist_triangle y z u).trans_lt (by rw [unitAddTorusDist_symm z u]; linarith)
      have hmem := hδU_sub (Metric.mem_thickening_iff.mpr
        ⟨eU.symm u, Set.mem_image_of_mem _ huK, h3⟩)
      simpa [eU] using hmem
    have hDhalf_meas : ∀ z ∈ ZK, MeasurableSet (Dhalf z) := fun z _ ↦
      (measurableSet_unitAddTorusBowenBall S.continuous (2 * n + 1) _ (ε / 2)).preimage
        (S.symm.continuous.measurable.iterate n)
    have hDhalf_vol : ∀ z ∈ ZK, cPack * Λ₀⁻¹ ^ (2 * n + 1) ≤ volume.real (Dhalf z) := fun z _ ↦ by
      have hmp : MeasurePreserving (S.symm^[n]) (volume : Measure (UnitAddTorus (Fin 2)))
          (volume : Measure (UnitAddTorus (Fin 2))) :=
        (UnitAddTorus.measurePreserving_matrixAutomorphism_symm g).iterate n
      have hmeas_b : MeasurableSet (unitAddTorusBowenBall S (2 * n + 1) ((S.symm^[n]) z) (ε / 2)) :=
        measurableSet_unitAddTorusBowenBall S.continuous (2 * n + 1) _ (ε / 2)
      change cPack * Λ₀⁻¹ ^ (2 * n + 1) ≤ (volume ((S.symm^[n]) ⁻¹'
        unitAddTorusBowenBall S (2 * n + 1) ((S.symm^[n]) z) (ε / 2))).toReal
      rw [hmp.measure_preimage hmeas_b.nullMeasurableSet]
      let q := (S.symm^[n]) z
      have hhom : ∀ k : ℕ, ∀ a b : UnitAddTorus (Fin 2), (S^[k]) (a + b) = (S^[k]) a + (S^[k]) b :=
        fun k ↦ by
          clear hDhalf_meas hDhalf_sub_U hdisj hZ_card hZ_cover hs₀_span hs₀_max hs₀_sep h_bdda
            hdiam_lt hΛn_ge
          induction k with
          | zero => intro a b; rfl
          | succ k ih =>
            intro a b; rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
              Function.iterate_succ_apply', ih, map_add]
      have hz0 : ∀ k : ℕ, (S^[k]) 0 = 0 := fun k ↦ by
        have h := hhom k 0 0; rw [add_zero] at h
        exact add_right_cancel (h.symm.trans (zero_add _).symm)
      have hpre : ((q + ·) ⁻¹' unitAddTorusBowenBall S (2 * n + 1) q (ε / 2)) =
          unitAddTorusBowenBall S (2 * n + 1) 0 (ε / 2) := by
        ext v; simp only [mem_preimage, mem_unitAddTorusBowenBall_iff]
        refine forall_congr' fun k ↦ imp_congr_right fun _ ↦ ?_
        rw [hhom k q v, hz0 k, unitAddTorusDist_def, unitAddTorusDist_def,
          eU_symm_add, eU_symm_zero]
        have hd : dist (eU.symm ((S^[k]) q) + eU.symm ((S^[k]) v)) (eU.symm ((S^[k]) q)) =
            dist (eU.symm ((S^[k]) v)) 0 := by
          rw [dist_eq_norm, dist_eq_norm, _root_.add_sub_cancel_left, sub_zero]
        change dist (eU.symm ((S^[k]) q) + eU.symm ((S^[k]) v)) (eU.symm ((S^[k]) q)) < ε / 2 ↔ _
        rw [hd]
      have hvol_eq : volume (unitAddTorusBowenBall S (2 * n + 1) q (ε / 2)) =
          volume (unitAddTorusBowenBall S (2 * n + 1) 0 (ε / 2)) := by
        rw [← hpre]
        exact ((measurePreserving_add_left_unitAddTorus q).measure_preimage
          (measurableSet_unitAddTorusBowenBall S.continuous (2 * n + 1) q
            (ε / 2)).nullMeasurableSet).symm
      change cPack * Λ₀⁻¹ ^ (2 * n + 1) ≤
        (volume (unitAddTorusBowenBall S (2 * n + 1) q (ε / 2))).toReal
      rw [hvol_eq, hS_coe]
      exact hpack_low (2 * n + 1)
    have hsum_le : ∑ z ∈ ZK, volume.real (Dhalf z) ≤ ρ := by
      rw [← measureReal_biUnion_finset hdisj hDhalf_meas]
      have hle := ENNReal.toReal_mono ENNReal.ofReal_ne_top
        ((measure_mono (Set.iUnion₂_subset hDhalf_sub_U)).trans hU_vol.le)
      rwa [ENNReal.toReal_ofReal hρ_pos.le] at hle
    have hmul : (ZK.card : ℝ) * (cPack * Λ₀⁻¹ ^ (2 * n + 1)) ≤ ρ :=
      (by simp : (ZK.card : ℝ) * _ = ∑ _z ∈ ZK, _).trans_le
        ((Finset.sum_le_sum hDhalf_vol).trans hsum_le)
    have h2 := mul_le_mul_of_nonneg_right hmul
      (mul_nonneg (inv_nonneg.mpr hcPack_pos.le) (pow_nonneg hΛ₀_pos.le (2 * n + 1)))
    have hcan : cPack * Λ₀⁻¹ ^ (2 * n + 1) * (cPack⁻¹ * Λ₀ ^ (2 * n + 1)) = 1 := by
      rw [inv_pow]; field_simp [hcPack_pos.ne', (pow_pos hΛ₀_pos (2 * n + 1)).ne']
    nlinarith
  -- Step 6: Markov's inequality on the measurable majorants `Gz z`!
  choose Gz hGz_meas hGz_ge hGz_int using fun z ↦ hK₀_maj n z
  let A_K : ℝ := Mconst * ρ * Λ₀ ^ (2 * n + 1)
  let A_all : ℝ := Mconst * Λ₀ ^ (2 * n + 1)
  have hAK_pos : 0 < A_K := by positivity
  have hAall_pos : 0 < A_all := by positivity
  let H : UnitAddTorus (Fin 2) → ℝ≥0∞ := fun w ↦
    ENNReal.ofReal A_K⁻¹ * (∑ z ∈ ZK, Gz z w) + ENNReal.ofReal A_all⁻¹ * (∑ z ∈ Z, Gz z w)
  have hH_meas : Measurable H :=
    (measurable_const.mul (Finset.measurable_sum _ fun z _ ↦ hGz_meas z)).add
      (measurable_const.mul (Finset.measurable_sum _ fun z _ ↦ hGz_meas z))
  have hH_int : ∫⁻ w, H w ∂volume ≤ ENNReal.ofReal (2 / 3) := by
    have hadd : ∫⁻ w, H w ∂volume =
        (∫⁻ w, ENNReal.ofReal A_K⁻¹ * (∑ z ∈ ZK, Gz z w) ∂volume) +
          ∫⁻ w, ENNReal.ofReal A_all⁻¹ * (∑ z ∈ Z, Gz z w) ∂volume :=
      lintegral_add_left (measurable_const.mul (Finset.measurable_sum _ fun z _ ↦ hGz_meas z)) _
    rw [hadd,
      lintegral_const_mul _ (Finset.measurable_sum _ fun z _ ↦ hGz_meas z),
      lintegral_const_mul _ (Finset.measurable_sum _ fun z _ ↦ hGz_meas z),
      lintegral_finset_sum_fun _ _ _ fun z _ ↦ hGz_meas z,
      lintegral_finset_sum_fun _ _ _ fun z _ ↦ hGz_meas z]
    have h1 : ∑ z ∈ ZK, ∫⁻ w, Gz z w ∂volume ≤
        ENNReal.ofReal (K₀ * (ρ * cPack⁻¹ * Λ₀ ^ (2 * n + 1))) := by
      calc ∑ z ∈ ZK, ∫⁻ w, Gz z w ∂volume
          ≤ ∑ _z ∈ ZK, ENNReal.ofReal K₀ := Finset.sum_le_sum fun z _ ↦ hGz_int z
        _ = ENNReal.ofReal ((ZK.card : ℝ) * K₀) := by
            rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
              ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
        _ ≤ ENNReal.ofReal (K₀ * (ρ * cPack⁻¹ * Λ₀ ^ (2 * n + 1))) :=
            ENNReal.ofReal_le_ofReal (by nlinarith [hK₀_pos])
    have h2 : ∑ z ∈ Z, ∫⁻ w, Gz z w ∂volume ≤
        ENNReal.ofReal (K₀ * (cPack⁻¹ * Λ₀ ^ (2 * n + 1))) := by
      calc ∑ z ∈ Z, ∫⁻ w, Gz z w ∂volume
          ≤ ∑ _z ∈ Z, ENNReal.ofReal K₀ := Finset.sum_le_sum fun z _ ↦ hGz_int z
        _ = ENNReal.ofReal ((Z.card : ℝ) * K₀) := by
            rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
              ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
        _ ≤ ENNReal.ofReal (K₀ * (cPack⁻¹ * Λ₀ ^ (2 * n + 1))) :=
            ENNReal.ofReal_le_ofReal (by nlinarith [hK₀_pos])
    calc ENNReal.ofReal A_K⁻¹ * (∑ z ∈ ZK, ∫⁻ w, Gz z w ∂volume) +
            ENNReal.ofReal A_all⁻¹ * (∑ z ∈ Z, ∫⁻ w, Gz z w ∂volume)
        ≤ ENNReal.ofReal A_K⁻¹ * ENNReal.ofReal (K₀ * (ρ * cPack⁻¹ * Λ₀ ^ (2 * n + 1))) +
            ENNReal.ofReal A_all⁻¹ * ENNReal.ofReal (K₀ * (cPack⁻¹ * Λ₀ ^ (2 * n + 1))) :=
          add_le_add (mul_le_mul_right h1 _) (mul_le_mul_right h2 _)
      _ = ENNReal.ofReal (2 / 3) := by
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1; dsimp only [A_K, A_all, Mconst]
          field_simp [hK₀_pos.ne', hcPack_pos.ne', hρ_pos.ne', (pow_pos hΛ₀_pos (2 * n + 1)).ne']
          ring
  have hex_w : ∃ w : UnitAddTorus (Fin 2), H w < 1 := by
    by_contra hall; push Not at hall
    have h1 : (1 : ℝ≥0∞) ≤ ∫⁻ w, H w ∂volume := by
      calc (1 : ℝ≥0∞) = ∫⁻ _w, (1 : ℝ≥0∞) ∂volume := by rw [lintegral_const, measure_univ, mul_one]
        _ ≤ ∫⁻ w, H w ∂volume := lintegral_mono hall
    have h2 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (2 / 3) := h1.trans hH_int
    rw [← ENNReal.ofReal_one] at h2
    linarith [ENNReal.ofReal_le_ofReal_iff (by norm_num : (0 : ℝ) ≤ 2 / 3) |>.mp h2]
  obtain ⟨w, hw⟩ := hex_w
  -- Step 7: Extract atom-cardinality bounds for `Q(w)` and apply Jensen's inequality!
  let Pw := shiftedGridPartition N hN_pos w
  let Qw := (Pw.dynamicalRefinement S (2 * n + 1)).preimage (S.symm^[n])
  have hPw_meas := (shiftedGridPartition_props N hN_pos w).1
  have hQw_meas : ∀ E ∈ Qw.parts, MeasurableSet E := fun _ ↦
    Finpartition.measurableSet_of_mem_preimage
      (fun _ ↦ Pw.measurableSet_of_mem_dynamicalRefinement hPw_meas S.continuous.measurable _)
      (S.symm.continuous.measurable.iterate n)
  let Gw : Finset (Set (UnitAddTorus (Fin 2))) := Qw.parts.filter fun E ↦ (E ∩ K).Nonempty
  have hGw_card : (Gw.card : ℝ) ≤ A_K := by
    have hsub : Gw ⊆ ZK.biUnion fun z ↦
        @Finset.filter _ (fun E ↦ (E ∩ Dball z).Nonempty) (Classical.decPred _) Qw.parts := by
      intro E hE
      obtain ⟨hEQ, y, hyE, hyK⟩ := Finset.mem_filter.mp hE
      obtain ⟨z, hzZ, hyD⟩ := hZ_cover y
      exact Finset.mem_biUnion.mpr ⟨z, Finset.mem_filter.mpr ⟨hzZ, y, hyD, hyK⟩,
        Finset.mem_filter.mpr ⟨hEQ, y, hyE, hyD⟩⟩
    have hnat := (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    have henn : (Gw.card : ℝ≥0∞) ≤ ∑ z ∈ ZK, Gz z w :=
      ((Nat.cast_le (α := ℝ≥0∞)).mpr hnat).trans
        (by rw [Nat.cast_sum]; exact Finset.sum_le_sum fun z _ ↦ hGz_ge z w)
    have hlt1 : ENNReal.ofReal A_K⁻¹ * (Gw.card : ℝ≥0∞) < 1 :=
      (mul_le_mul_right henn _).trans_lt (lt_of_le_of_lt le_self_add hw)
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (inv_nonneg.mpr hAK_pos.le),
      ← ENNReal.ofReal_one] at hlt1
    have hreal := (ENNReal.ofReal_lt_ofReal_iff one_pos).mp hlt1
    have := mul_lt_mul_of_pos_left hreal hAK_pos
    rw [← mul_assoc, mul_inv_cancel₀ hAK_pos.ne', one_mul, mul_one] at this
    exact this.le
  have hQw_card : (Qw.parts.card : ℝ) ≤ A_all := by
    have hsub : Qw.parts ⊆ Z.biUnion fun z ↦
        @Finset.filter _ (fun E ↦ (E ∩ Dball z).Nonempty) (Classical.decPred _) Qw.parts := by
      intro E hE
      obtain ⟨y, hyE⟩ := Set.nonempty_iff_ne_empty.mpr (Set.bot_eq_empty ▸ Qw.ne_bot hE)
      obtain ⟨z, hzZ, hyD⟩ := hZ_cover y
      exact Finset.mem_biUnion.mpr ⟨z, hzZ,
        Finset.mem_filter.mpr ⟨hE, y, hyE, hyD⟩⟩
    have hnat := (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    have henn : (Qw.parts.card : ℝ≥0∞) ≤ ∑ z ∈ Z, Gz z w :=
      ((Nat.cast_le (α := ℝ≥0∞)).mpr hnat).trans
        (by rw [Nat.cast_sum]; exact Finset.sum_le_sum fun z _ ↦ hGz_ge z w)
    have hlt1 : ENNReal.ofReal A_all⁻¹ * (Qw.parts.card : ℝ≥0∞) < 1 :=
      (mul_le_mul_right henn _).trans_lt (lt_of_le_of_lt le_add_self hw)
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (inv_nonneg.mpr hAall_pos.le),
      ← ENNReal.ofReal_one] at hlt1
    have hreal := (ENNReal.ofReal_lt_ofReal_iff one_pos).mp hlt1
    have := mul_lt_mul_of_pos_left hreal hAall_pos
    rw [← mul_assoc, mul_inv_cancel₀ hAall_pos.ne', one_mul, mul_one] at this
    exact this.le
  -- Lower bound on `partitionEntropy ν Qw`:
  have hQw_ent_ge : ((2 * n + 1 : ℕ) : ℝ) * Real.log Λ₀ ≤
      MeasureTheory.partitionEntropy ν Qw := by
    have hgen := twoSided_generator_entropy_eq hdet (C_d := 2 * C₀ * δ₀) hΛ₀_gt
      (fun m z y hcl ↦ hdiam_raw m z y δ₀ hδ₀_pos le_rfl hcl) hN_pos h2N_lt_δ₀ w hν
    rw [hent] at hgen
    have hdyn_eq : MeasureTheory.dynamicalPartitionEntropy S ν Pw = Real.log Λ₀ := by
      have hnn : 0 ≤ MeasureTheory.dynamicalPartitionEntropy S ν Pw :=
        MeasureTheory.dynamicalPartitionEntropy_nonneg _ _
      have := congrArg ENNReal.toReal hgen
      rw [← hS_coe] at this
      rw [ENNReal.toReal_ofReal hlogΛ₀_pos.le, ENNReal.toReal_ofReal hnn] at this
      exact this.symm
    have hle_div : MeasureTheory.dynamicalPartitionEntropy S ν Pw ≤
        MeasureTheory.partitionEntropy ν (Pw.dynamicalRefinement S (2 * n + 1)) /
          ((2 * n + 1 : ℕ) : ℝ) := by
      rw [MeasureTheory.dynamicalPartitionEntropy_def]
      refine csInf_le ⟨0, by
        rintro _ ⟨m, -, rfl⟩
        exact div_nonneg (MeasureTheory.partitionEntropy_nonneg _) (Nat.cast_nonneg _)⟩
        ⟨2 * n + 1, Set.mem_Ici.mpr (by omega), rfl⟩
    have hS_symm_mp : MeasurePreserving S.symm ν ν :=
      ⟨S.symm.continuous.measurable, (hνS.symm S.toHomeomorph.toMeasurableEquiv).map_eq⟩
    have hpre_eq : MeasureTheory.partitionEntropy ν Qw =
        MeasureTheory.partitionEntropy ν (Pw.dynamicalRefinement S (2 * n + 1)) :=
      (hS_symm_mp.iterate n).partitionEntropy_preimage
        (fun _ ↦ Pw.measurableSet_of_mem_dynamicalRefinement hPw_meas S.continuous.measurable _)
    rw [hpre_eq, ← hdyn_eq]
    exact (le_div_iff₀ (by positivity : (0 : ℝ) < (2 * n + 1 : ℕ))).mp hle_div |>
      fun h ↦ by linarith
  -- Lower bound on `p = ∑ E ∈ Gw, ν.real E ≥ α / 2`:
  let p : ℝ := ∑ E ∈ Gw, ν.real E
  have hp_ge : α / 2 ≤ p := by
    have hK_sub : K ⊆ ⋃ E ∈ Gw, E := fun y hyK ↦ by
      have hsup : (⋃ E ∈ Qw.parts, E) = Set.univ := by
        simpa [Finset.sup_id_set_eq_sUnion] using Qw.sup_parts
      obtain ⟨E, hEQ, hyE⟩ := Set.mem_iUnion₂.mp (hsup.symm ▸ Set.mem_univ y)
      exact Set.mem_iUnion₂.mpr ⟨E, Finset.mem_filter.mpr ⟨hEQ, y, hyE, hyK⟩, hyE⟩
    have hunion : ν.real (⋃ E ∈ Gw, E) = p :=
      measureReal_biUnion_finset
        (fun _ h₁ _ h₂ hne ↦ Qw.disjoint (Finset.mem_filter.mp h₁).1
          (Finset.mem_filter.mp h₂).1 hne)
        (fun E hE ↦ hQw_meas E (Finset.mem_filter.mp hE).1)
    exact hK_ν_ge.trans ((measureReal_mono hK_sub (measure_ne_top _ _)).trans_eq hunion)
  have hGw_ne : 1 ≤ Gw.card := by
    by_contra h0; push Not at h0
    have hemp : Gw = ∅ := Finset.card_eq_zero.mp (by omega)
    have hp0 : p = 0 := by simp [p, hemp]
    linarith
  have hlog_AK : Real.log (Gw.card : ℝ) ≤
      Real.log Mconst + Real.log ρ + ((2 * n + 1 : ℕ) : ℝ) * Real.log Λ₀ := by
    calc Real.log (Gw.card : ℝ) ≤ Real.log A_K :=
          Real.log_le_log (Nat.cast_pos.mpr hGw_ne) hGw_card
      _ = Real.log Mconst + Real.log ρ + ((2 * n + 1 : ℕ) : ℝ) * Real.log Λ₀ := by
          dsimp only [A_K]
          rw [Real.log_mul (by positivity) (by positivity),
            Real.log_mul hMconst_pos.ne' hρ_pos.ne', Real.log_pow]
  by_cases hGc : 1 ≤ (Qw.parts \ Gw).card
  · have hj := jensen_split_partitionEntropy (ν := ν) hQw_meas Gw
      (Finset.filter_subset _ Qw.parts) hGw_ne hGc
    have hlog_All : Real.log ((Qw.parts \ Gw).card : ℝ) ≤
        Real.log Mconst + ((2 * n + 1 : ℕ) : ℝ) * Real.log Λ₀ := by
      have hle : ((Qw.parts \ Gw).card : ℝ) ≤ A_all :=
        (Nat.cast_le.mpr (Finset.card_le_card Finset.sdiff_subset)).trans hQw_card
      calc Real.log ((Qw.parts \ Gw).card : ℝ) ≤ Real.log A_all :=
            Real.log_le_log (Nat.cast_pos.mpr hGc) hle
        _ = Real.log Mconst + ((2 * n + 1 : ℕ) : ℝ) * Real.log Λ₀ := by
            dsimp only [A_all]; rw [Real.log_mul hMconst_pos.ne' (by positivity), Real.log_pow]
    have hp_le1 : p ≤ 1 := by
      have hunion : ν.real (⋃ E ∈ Gw, E) = p :=
        measureReal_biUnion_finset
          (fun _ h₁ _ h₂ hne ↦ Qw.disjoint (Finset.mem_filter.mp h₁).1
            (Finset.mem_filter.mp h₂).1 hne)
          (fun E hE ↦ hQw_meas E (Finset.mem_filter.mp hE).1)
      rw [← hunion]; exact (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
    have hp_nn : 0 ≤ p := by linarith
    have h1mp_nn : 0 ≤ 1 - p := by linarith
    have hup : MeasureTheory.partitionEntropy ν Qw ≤
        ((2 * n + 1 : ℕ) : ℝ) * Real.log Λ₀ + p * Real.log ρ + Real.log Mconst + Real.log 2 := by
      have hA := mul_le_mul_of_nonneg_left hlog_AK hp_nn
      have hB := mul_le_mul_of_nonneg_left hlog_All h1mp_nn
      linarith
    have hplog : p * Real.log ρ ≤ (α / 2) * Real.log ρ :=
      mul_le_mul_of_nonpos_right hp_ge hlogρ_neg.le
    linarith
  · push Not at hGc
    have hsdiff_emp : Qw.parts \ Gw = ∅ := Finset.card_eq_zero.mp (by omega)
    have hGw_eq : Gw = Qw.parts := le_antisymm (Finset.filter_subset _ _)
      (Finset.sdiff_eq_empty_iff_subset.mp hsdiff_emp)
    have hup : MeasureTheory.partitionEntropy ν Qw ≤ Real.log (Gw.card : ℝ) := by
      rw [hGw_eq]; exact MeasureTheory.partitionEntropy_le_log_card hQw_meas
    have h1 : Real.log ρ ≤ (α / 2) * Real.log ρ := by
      have hα_le1 : α ≤ 1 := (measureReal_mono (Set.subset_univ F₀)).trans_eq probReal_univ
      have hα2 : α / 2 ≤ 1 := by linarith
      simpa only [one_mul] using mul_le_mul_of_nonpos_right hα2 hlogρ_neg.le
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
    linarith [hQw_ent_ge, hup, hlog_AK, h1, hlogρ_small, hlog2_pos]

end UniqueMME

/-! ### 4. Strict Metric Entropy Drop for Over-Expanding Positive-Cone Anosov Maps -/

section StrictEntropyDrop

/-- **Strict metric entropy drop for volume-preserving positive-cone Anosov diffeomorphisms with an
over-expanding fixed point**: if `F` satisfies `HasPositiveDetOneJacobian F A₀ M` for a positive
matrix `A₀ ∈ SL₂(ℤ)` and has a fixed point `pLift` modulo $\mathbb{Z}^2$ whose Jacobian has Perron
eigenvalue strictly exceeding that of `A₀`, then any volume-preserving torus map induced by `F`
satisfies `kolmogorovSinaiEntropy T volume < ENNReal.ofReal (Real.log (perronEigenvalue2x2 A₀))`. -/
theorem kolmogorovSinaiEntropy_lt_of_overexpanding_fixedPt
    {F : EuclideanSpace ℝ (Fin 2) ≃ₜ EuclideanSpace ℝ (Fin 2)}
    {A₀ : Matrix (Fin 2) (Fin 2) ℤ} {M : Matrix (Fin 2) (Fin 2) ℝ}
    (hPos : HasPositiveDetOneJacobian F A₀ M)
    (hA₀_det : A₀.det = 1) (hA₀_pos : ∀ i j, 0 < A₀ i j)
    (hmp : MeasurePreserving (unitAddTorusHomeomorphOfLift F hPos.1 hPos.2.1)
      (volume : Measure (UnitAddTorus (Fin 2))) (volume : Measure (UnitAddTorus (Fin 2))))
    (pLift : EuclideanSpace ℝ (Fin 2)) (k₀ : Fin 2 → ℤ)
    (hfix : F pLift = pLift + euclideanIntCastHom 2 k₀)
    (hover : perronEigenvalue2x2 (A₀.map (Int.cast : ℤ → ℝ)) <
      perronEigenvalue2x2 (jacobianMatrix2 F pLift)) :
    MeasureTheory.kolmogorovSinaiEntropy (unitAddTorusHomeomorphOfLift F hPos.1 hPos.2.1)
        (volume : Measure (UnitAddTorus (Fin 2))) <
      ENNReal.ofReal (Real.log (perronEigenvalue2x2 (A₀.map (Int.cast : ℤ → ℝ)))) := by
  have hle := kolmogorovSinaiEntropy_unitAddTorusHomeomorphOfLift_le hPos hA₀_det hA₀_pos hmp
  refine hle.lt_of_ne fun heq ↦ ?_
  have : IsProbabilityMeasure (volume : Measure (UnitAddTorus (Fin 2))) :=
    UnitAddTorus.isProbabilityMeasure_volume
  obtain ⟨h, hconj⟩ :=
    exists_topologicalConjugacy_matrixEndomorphism_of_hasPositiveDetOneJacobian hPos
  let ν : Measure (UnitAddTorus (Fin 2)) :=
    (volume : Measure (UnitAddTorus (Fin 2))).map h
  have : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff h.continuous.aemeasurable).mpr inferInstance
  have hh_mp_ν : MeasurePreserving h (volume : Measure (UnitAddTorus (Fin 2))) ν :=
    ⟨h.continuous.measurable, rfl⟩
  have hS_mp_ν : MeasurePreserving (UnitAddTorus.matrixEndomorphism A₀) ν ν := by
    refine ⟨UnitAddTorus.continuous_matrixEndomorphism A₀ |>.measurable, ?_⟩
    dsimp only [ν]
    rw [Measure.map_map (UnitAddTorus.continuous_matrixEndomorphism A₀).measurable
      h.continuous.measurable]
    have hcomp : UnitAddTorus.matrixEndomorphism A₀ ∘ h =
        h ∘ unitAddTorusHomeomorphOfLift F hPos.1 hPos.2.1 := funext fun z ↦ (hconj z).symm
    rw [hcomp, ← Measure.map_map h.continuous.measurable
      (unitAddTorusHomeomorphOfLift F hPos.1 hPos.2.1).continuous.measurable, hmp.map_eq]
  have hent_ν : MeasureTheory.kolmogorovSinaiEntropy (UnitAddTorus.matrixEndomorphism A₀) ν =
      ENNReal.ofReal (Real.log (perronEigenvalue2x2 (A₀.map (Int.cast : ℤ → ℝ)))) := by
    rw [← hmp.kolmogorovSinaiEntropy_congr_equiv hS_mp_ν (e := h.toMeasurableEquiv)
      hh_mp_ν hconj]
    exact heq
  have hν_eq_vol : ν = (volume : Measure (UnitAddTorus (Fin 2))) :=
    eq_volume_of_kolmogorovSinaiEntropy_eq_matrixEndomorphism hA₀_det hA₀_pos hS_mp_ν hent_ν
  have hh_mp_vol : MeasurePreserving h (volume : Measure (UnitAddTorus (Fin 2)))
      (volume : Measure (UnitAddTorus (Fin 2))) := hν_eq_vol ▸ hh_mp_ν
  have hJ_pos : ∀ i j, 0 < jacobianMatrix2 F pLift i j := fun i j ↦
    (hPos.2.2.2.2.1 i j).trans_le ((hPos.2.2.2.2.2.2.2.2.2 pLift).2 i j)
  exact not_measurePreserving_conjugacy_of_overexpanding_fixedPt hPos.1 hPos.2.1
    (hPos.2.2.1.of_le one_le_two) pLift k₀ hfix hJ_pos hA₀_det hA₀_pos hover h hconj hh_mp_vol

end StrictEntropyDrop

/-! ### 5. Concrete Non-Vacuity Witnesses via Arnold's Cat Map -/

section Witnesses

/-- **Positive non-vacuity witness**: Arnold's cat map `UnitAddTorus.matrixEndomorphism catMap` has
exact Kolmogorov–Sinai metric entropy `log ((3 + √5) / 2)` with respect to Haar measure `volume`. -/
theorem kolmogorovSinaiEntropy_catMap_volume :
    MeasureTheory.kolmogorovSinaiEntropy (UnitAddTorus.matrixEndomorphism TauCeti.catMap)
        (volume : Measure (UnitAddTorus (Fin 2))) =
      ENNReal.ofReal (Real.log ((3 + Real.sqrt 5) / 2)) := by
  have hdet : TauCeti.catMap.det = 1 := TauCeti.det_catMap
  have hpos : ∀ i j, 0 < TauCeti.catMap i j := by
    intro i j; rw [TauCeti.catMap_def]; fin_cases i <;> fin_cases j <;> decide
  rw [kolmogorovSinaiEntropy_matrixEndomorphism_volume hdet hpos, perronEigenvalue2x2_catMap]

/-- **Dirac zero-entropy witness**: the fixed-point measure `Measure.dirac 0` is invariant under
`UnitAddTorus.matrixEndomorphism catMap`, differs from `volume`, and has Kolmogorov–Sinai metric
entropy `0 ≠ log ((3 + √5) / 2)`, witnessing non-vacuity of the maximal-entropy hypothesis in
`eq_volume_of_kolmogorovSinaiEntropy_eq_matrixEndomorphism`. -/
theorem kolmogorovSinaiEntropy_catMap_dirac_zero :
    MeasurePreserving (UnitAddTorus.matrixEndomorphism TauCeti.catMap)
      (Measure.dirac (0 : UnitAddTorus (Fin 2))) (Measure.dirac (0 : UnitAddTorus (Fin 2))) ∧
    MeasureTheory.kolmogorovSinaiEntropy (UnitAddTorus.matrixEndomorphism TauCeti.catMap)
      (Measure.dirac (0 : UnitAddTorus (Fin 2))) = 0 ∧
    (0 : ℝ≥0∞) ≠ ENNReal.ofReal (Real.log ((3 + Real.sqrt 5) / 2)) := by
  have hmeas := (UnitAddTorus.continuous_matrixEndomorphism TauCeti.catMap).measurable
  have hmp : MeasurePreserving (UnitAddTorus.matrixEndomorphism TauCeti.catMap)
      (Measure.dirac (0 : UnitAddTorus (Fin 2))) (Measure.dirac (0 : UnitAddTorus (Fin 2))) :=
    ⟨hmeas, by rw [Measure.map_dirac' hmeas, map_zero]⟩
  refine ⟨hmp, ?_, ?_⟩
  · rw [MeasureTheory.kolmogorovSinaiEntropy_def]
    refine le_antisymm (iSup₂_le fun P hP ↦ ?_) (bot_le)
    have hpart0 : ∀ Q : Finpartition (Set.univ : Set (UnitAddTorus (Fin 2))),
        (∀ A ∈ Q.parts, MeasurableSet A) →
        MeasureTheory.partitionEntropy (Measure.dirac (0 : UnitAddTorus (Fin 2))) Q = 0 :=
      fun Q hQ ↦ by
        rw [MeasureTheory.partitionEntropy_def]
        refine Finset.sum_eq_zero fun A hA ↦ ?_
        rw [Measure.real, Measure.dirac_apply' _ (hQ A hA)]
        by_cases h0 : (0 : UnitAddTorus (Fin 2)) ∈ A <;> simp [h0]
    have hdyn0 : MeasureTheory.dynamicalPartitionEntropy
        (UnitAddTorus.matrixEndomorphism TauCeti.catMap)
        (Measure.dirac (0 : UnitAddTorus (Fin 2))) P ≤ 0 :=
      (hmp.dynamicalPartitionEntropy_le_partitionEntropy hP).trans_eq (hpart0 P hP)
    exact ENNReal.ofReal_eq_zero.mpr hdyn0 |> le_of_eq
  · intro h0
    have hgt : 1 < (3 + Real.sqrt 5) / 2 := by
      have : (2 : ℝ) < Real.sqrt 5 := by
        rw [show (2 : ℝ) = Real.sqrt (2 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
        exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
      linarith
    exact (ENNReal.ofReal_pos.mpr (Real.log_pos hgt)).ne h0

end Witnesses

end Dynamics
