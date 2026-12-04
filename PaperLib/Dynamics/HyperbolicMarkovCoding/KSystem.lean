module

public import PaperLib.Dynamics.HyperbolicMarkovCoding.PartitionConditioning

/-!
# Rohlin–Sinai K-System Theorem and Natural-Extension K-Mixing Lifting

This module proves the Rohlin–Sinai K-subalgebra criterion for Kolmogorov mixing
(`MeasureTheory.IsKMixing.of_kSubalgebra`) and its corollary lifting Rohlin exactness of a factor
system to K-mixing of any bilateral natural extension
(`MeasureTheory.IsExact.isKMixing_of_naturalExtension`).

## Main declarations
- `MeasureTheory.IsKMixing.of_kSubalgebra`: if `(X, μ, e)` is an invertible probability-preserving
  measurable equivalence admitting a sub-$\sigma$-algebra `m₀ ≤ mX` such that `m₀.comap e ≤ m₀`,
  `mX = ⨆ n, m₀.comap (e.symm^[n])`, and `⨅ n, m₀.comap (e^[n])` is $\mu$-trivial, then `e` is
  K-mixing for `μ`.
- `MeasureTheory.IsExact.isKMixing_of_naturalExtension`: if `(Y, ν, S)` is exact and
  `(X, μ, e)` semiconjugates to `(Y, ν, S)` via `π` generating `mX = ⨆ n, (mY.comap π).comap
  (e.symm^[n])`, then `e` is K-mixing for `μ`.
-/

@[expose] public section

open Filter Finset Function Set
open scoped ENNReal InnerProductSpace symmDiff Topology

namespace MeasureTheory

section ShiftedFutureHelper

private lemma shiftedFutureSigma_le_iSup_comap {X : Type*} (T : X → X)
    {P : Finpartition (Set.univ : Set X)} (m : ℕ) :
    shiftedFutureSigma T (MeasurableSpace.generateFrom (P.parts : Set (Set X))) m ≤
      ⨆ L : ℕ,
        (MeasurableSpace.generateFrom ((P.dynamicalRefinement T L).parts : Set (Set X))).comap
          (T^[m]) := by
  refine iSup_le fun k ↦ ?_
  have hle : P.dynamicalRefinement T (k + 1) ≤ P.preimage (T^[k]) :=
    Finpartition.dynamicalRefinement_le_preimage_iterate P T (Nat.lt_succ_self k)
  have hgen : (MeasurableSpace.generateFrom (P.parts : Set (Set X))).comap (T^[k]) ≤
      MeasurableSpace.generateFrom ((P.dynamicalRefinement T (k + 1)).parts : Set (Set X)) := by
    refine MeasurableSpace.comap_le_iff_le_map.mpr (MeasurableSpace.generateFrom_le fun C hC ↦ ?_)
    rw [MeasurableSpace.map_def]
    by_cases hne : T^[k] ⁻¹' C = ∅
    · rw [hne]
      exact @MeasurableSet.empty _
        (MeasurableSpace.generateFrom ((P.dynamicalRefinement T (k + 1)).parts : Set (Set X)))
    · exact (generateFrom_parts_le_of_le hle) _
        (@MeasurableSpace.measurableSet_generateFrom _ _ _
          (Finpartition.mem_parts_preimage_iff.mpr ⟨hne, C, hC, rfl⟩))
  rw [show m + k = k + m by omega, Function.iterate_add T k m, ← MeasurableSpace.comap_comp]
  exact le_iSup_of_le (k + 1) (MeasurableSpace.comap_mono hgen)

end ShiftedFutureHelper

section KSystemAndNaturalExtension

variable {X : Type*} [mX : MeasurableSpace X] {μ : Measure X}

private lemma partitionTailSigma_preimage_mem {e : X ≃ᵐ X}
    {P : Finpartition (Set.univ : Set X)} (r : ℕ) {t : Set X}
    (ht : MeasurableSet[partitionTailSigma (⇑e) P] t) :
    MeasurableSet[partitionTailSigma (⇑e) P] ((⇑e)^[r] ⁻¹' t) ∧
      MeasurableSet[partitionTailSigma (⇑e) P] ((⇑e.symm)^[r] ⁻¹' t) := by
  let T : X → X := (⇑e)
  simp only [MeasurableSpace.measurableSet_iInf] at ht ⊢
  refine ⟨fun m ↦ ?_, fun m ↦ ?_⟩
  · have hle : (shiftedFutureSigma T (MeasurableSpace.generateFrom (P.parts : Set (Set X)))
        m).comap (T^[r]) ≤
        shiftedFutureSigma T (MeasurableSpace.generateFrom (P.parts : Set (Set X))) m := by
      rw [shiftedFutureSigma_def, MeasurableSpace.comap_iSup]
      refine iSup_le fun k ↦ ?_
      rw [MeasurableSpace.comap_comp]
      have hcomp : T^[m + k] ∘ T^[r] = T^[m + (k + r)] := by
        ext x; simp only [Function.comp_apply, ← Function.iterate_add_apply]; congr 1; omega
      rw [hcomp]
      exact le_iSup (fun j ↦ (MeasurableSpace.generateFrom (P.parts : Set (Set X))).comap
        (T^[m + j])) (k + r)
    exact hle _ ⟨t, ht m, rfl⟩
  · have hle : (shiftedFutureSigma T (MeasurableSpace.generateFrom (P.parts : Set (Set X)))
        (m + r)).comap ((⇑e.symm)^[r]) ≤
        shiftedFutureSigma T (MeasurableSpace.generateFrom (P.parts : Set (Set X))) m := by
      rw [shiftedFutureSigma_def, MeasurableSpace.comap_iSup]
      refine iSup_le fun k ↦ ?_
      rw [MeasurableSpace.comap_comp]
      have hcomp : T^[m + r + k] ∘ (⇑e.symm)^[r] = T^[m + k] := by
        ext x; simp only [Function.comp_apply]
        rw [show m + r + k = (m + k) + r by omega, Function.iterate_add_apply T (m + k) r]
        have hid : ∀ n (y : X), (⇑e)^[n] ((⇑e.symm)^[n] y) = y := fun n y ↦ by
          induction n generalizing y with
          | zero => rfl
          | succ j ih => rw [Function.iterate_succ_apply, Function.iterate_succ_apply',
              e.apply_symm_apply, ih]
        rw [hid r x]
      rw [hcomp]
      exact le_iSup (fun j ↦ (MeasurableSpace.generateFrom (P.parts : Set (Set X))).comap
        (T^[m + j])) k
    exact hle _ ⟨t, ht (m + r), rfl⟩

private lemma dynamicalPartitionEntropy_le_condPartitionEntropy_preimage [IsProbabilityMeasure μ]
    {T : X → X} (hT : MeasurePreserving T μ μ) {P : Finpartition (Set.univ : Set X)}
    (hP : ∀ C ∈ P.parts, MeasurableSet C) (L : ℕ) :
    dynamicalPartitionEntropy T μ P ≤
      condPartitionEntropy μ P ((P.dynamicalRefinement T L).preimage T) := by
  let a (n : ℕ) : ℝ := partitionEntropy μ (P.dynamicalRefinement T n)
  let d (n : ℕ) : ℝ := condPartitionEntropy μ P ((P.dynamicalRefinement T n).preimage T)
  have ha_succ (n : ℕ) : a (n + 1) = a n + d n := by
    dsimp only [a, d]
    rw [Finpartition.dynamicalRefinement_succ_left P T n,
      partitionEntropy_inf_eq_add_condPartitionEntropy,
      hT.partitionEntropy_preimage (fun _ ↦ Finpartition.measurableSet_of_mem_dynamicalRefinement
        hP hT.measurable n)]
  have hd_anti : Antitone d := antitone_nat_of_succ_le fun n ↦ condPartitionEntropy_mono_right hP
    (fun _ ↦ Finpartition.measurableSet_of_mem_preimage
      (fun _ ↦ Finpartition.measurableSet_of_mem_dynamicalRefinement hP hT.measurable (n + 1))
      hT.measurable)
    (Finpartition.preimage_mono (Finpartition.dynamicalRefinement_antitone P T (Nat.le_succ n)) T)
  have ha_bd (N : ℕ) (hN : L ≤ N) : a N ≤ a L + ((N - L : ℕ) : ℝ) * d L := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hN
    clear hN; rw [Nat.add_sub_cancel_left]
    induction k with
    | zero => simp
    | succ j ih =>
      rw [← add_assoc, ha_succ (L + j), Nat.cast_add, Nat.cast_one, add_mul, one_mul]
      have hj : d (L + j) ≤ d L := hd_anti (Nat.le_add_right L j)
      linarith
  have ht_rhs : Tendsto (fun N : ℕ ↦ a L / (N : ℝ) + ((N - L : ℕ) : ℝ) / (N : ℝ) * d L)
      atTop (𝓝 (0 + 1 * d L)) := by
    have hr : Tendsto (fun N : ℕ ↦ ((N - L : ℕ) : ℝ) / (N : ℝ)) atTop (𝓝 1) := by
      have h1 : Tendsto (fun N : ℕ ↦ 1 - (L : ℝ) / (N : ℝ)) atTop (𝓝 (1 - 0)) :=
        tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
      rw [sub_zero] at h1
      refine h1.congr' ((eventually_ge_atTop (max L 1)).mono fun N hN ↦ ?_)
      dsimp only
      rw [Nat.cast_sub (le_trans (le_max_left _ _) hN), sub_div,
        div_self (Nat.cast_ne_zero.mpr (by have := le_trans (le_max_right L 1) hN; omega))]
    exact (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop).add (hr.mul_const (d L))
  rw [zero_add, one_mul] at ht_rhs
  refine le_of_tendsto_of_tendsto (hT.tendsto_partitionEntropy_div hP) ht_rhs
    ((eventually_ge_atTop (max L 1)).mono fun N hN ↦ ?_)
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.mpr (by have := le_trans (le_max_right L 1) hN; omega)
  calc a N / (N : ℝ)
      ≤ (a L + ((N - L : ℕ) : ℝ) * d L) / (N : ℝ) :=
        div_le_div_of_nonneg_right (ha_bd N (le_trans (le_max_left _ _) hN)) hN0.le
    _ = a L / (N : ℝ) + ((N - L : ℕ) : ℝ) / (N : ℝ) * d L := by ring

private lemma dynamicalPartitionEntropy_mul_le_condPartitionEntropy [IsProbabilityMeasure μ]
    {e : X ≃ᵐ X} (he : MeasurePreserving (⇑e) μ μ) {P : Finpartition (Set.univ : Set X)}
    (hP : ∀ C ∈ P.parts, MeasurableSet C) {s : Set X}
    (hs : MeasurableSet[partitionTailSigma (⇑e) P] s) (n M k : ℕ) :
    (n : ℝ) * dynamicalPartitionEntropy (⇑e) μ P ≤
      condPartitionEntropy μ (P.dynamicalRefinement (⇑e) n)
        (((Finpartition.bipartition s).dynamicalRefinement (⇑e) M).preimage ((⇑e.symm)^[k])) := by
  classical
  let T : X → X := (⇑e); let β := Finpartition.bipartition s
  have hs_m : MeasurableSet s := partitionTailSigma_le hP he.measurable s hs
  have hβ : ∀ C ∈ β.parts, MeasurableSet C := fun _ ↦
    Finpartition.measurableSet_of_mem_bipartition hs_m
  have he_symm : MeasurePreserving (⇑e.symm) μ μ := he.symm e
  let F_0 (L : ℕ) : MeasurableSpace X :=
    MeasurableSpace.generateFrom (((P.dynamicalRefinement T L).parts : Set (Set X)))
  have hF0_mono : Monotone F_0 := fun _ _ hmn ↦
    generateFrom_parts_le_of_le (Finpartition.dynamicalRefinement_antitone P T hmn)
  have hF0_le (L : ℕ) : F_0 L ≤ mX := MeasurableSpace.generateFrom_le fun _ ↦
    Finpartition.measurableSet_of_mem_dynamicalRefinement hP he.measurable L
  induction n generalizing k with
  | zero =>
    simp only [Nat.cast_zero, zero_mul, Finpartition.dynamicalRefinement_zero]
    exact condPartitionEntropy_nonneg (fun C hC ↦ by
      have hsub := Finpartition.parts_top_subset Set.univ hC
      simp only [Finset.mem_singleton] at hsub; subst hsub; exact .univ)
      (fun _ hC ↦ Finpartition.measurableSet_of_mem_preimage
        (fun _ ↦ Finpartition.measurableSet_of_mem_dynamicalRefinement hβ he.measurable M)
        (he_symm.iterate k).measurable hC)
  | succ m ih =>
    rw [Finpartition.dynamicalRefinement_succ_left P T m, condPartitionEntropy_inf_left,
      Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    have hterm1 : (m : ℝ) * dynamicalPartitionEntropy T μ P ≤
        condPartitionEntropy μ ((P.dynamicalRefinement T m).preimage T)
          ((β.dynamicalRefinement T M).preimage ((⇑e.symm)^[k])) := by
      have heq_pre : ((β.dynamicalRefinement T M).preimage ((⇑e.symm)^[k])) =
          ((β.dynamicalRefinement T M).preimage ((⇑e.symm)^[k + 1])).preimage T := by
        rw [← Finpartition.preimage_comp]
        congr 1; ext x; simp only [Function.comp_apply, Function.iterate_succ_apply]
        exact congrArg ((⇑e.symm)^[k]) (e.symm_apply_apply x).symm
      rw [heq_pre, he.condPartitionEntropy_preimage
        (fun _ ↦ Finpartition.measurableSet_of_mem_dynamicalRefinement hP he.measurable m)
        (fun _ ↦ Finpartition.measurableSet_of_mem_preimage
          (fun _ ↦ Finpartition.measurableSet_of_mem_dynamicalRefinement hβ he.measurable M)
          (he_symm.iterate (k + 1)).measurable)]
      exact ih (k + 1)
    have hterm2 : dynamicalPartitionEntropy T μ P ≤
        condPartitionEntropy μ P (((P.dynamicalRefinement T m).preimage T) ⊓
          ((β.dynamicalRefinement T M).preimage ((⇑e.symm)^[k]))) := by
      rw [inf_comm]
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      have hP_gen1 (L : ℕ) : (F_0 L).comap T ≤
          MeasurableSpace.generateFrom (((P.dynamicalRefinement T L).preimage T).parts :
            Set (Set X)) := by
        refine MeasurableSpace.comap_le_iff_le_map.mpr
          (MeasurableSpace.generateFrom_le fun C hC ↦ ?_)
        rw [MeasurableSpace.map_def]
        by_cases hne : T ⁻¹' C = ∅
        · rw [hne]; exact @MeasurableSet.empty _ (MeasurableSpace.generateFrom _)
        · exact @MeasurableSpace.measurableSet_generateFrom _ _ _
            (Finpartition.mem_parts_preimage_iff.mpr ⟨hne, C, hC, rfl⟩)
      have h_approx_ref : ∀ j : ℕ, j ≤ M → ∀ η > 0, ∃ L ≥ m,
          condPartitionEntropy μ ((β.dynamicalRefinement T j).preimage ((⇑e.symm)^[k]))
            ((P.dynamicalRefinement T L).preimage T) < η := by
        intro j hj η hη
        induction j generalizing η with
        | zero =>
          refine ⟨m, le_rfl, ?_⟩
          rw [Finpartition.dynamicalRefinement_zero, Finpartition.preimage_top,
            condPartitionEntropy_def, top_inf_eq, sub_self]
          exact hη
        | succ j ihj =>
          obtain ⟨L₂, hL₂m, hL₂⟩ := ihj (Nat.le_of_succ_le hj) (η / 2) (half_pos hη)
          have hs_jk : MeasurableSet[partitionTailSigma T P] ((T^[j] ∘ (⇑e.symm)^[k]) ⁻¹' s) := by
            rw [Set.preimage_comp]
            exact (partitionTailSigma_preimage_mem k (partitionTailSigma_preimage_mem j hs).1).2
          have hs_1 : MeasurableSet[⨆ L : ℕ, (F_0 L).comap T]
              ((T^[j] ∘ (⇑e.symm)^[k]) ⁻¹' s) := by
            have h1 := shiftedFutureSigma_le_iSup_comap (P := P) T 1
            simp only [Function.iterate_one] at h1
            rw [partitionTailSigma_def, MeasurableSpace.measurableSet_iInf] at hs_jk
            exact h1 _ (hs_jk 1)
          obtain ⟨L₁, hL₁⟩ := @condPartitionEntropy_bipartition_lt_of_measurableSet_iSup X mX μ
            inferInstance (fun L ↦ (F_0 L).comap T)
            (fun a b hab ↦ MeasurableSpace.comap_mono (hF0_mono hab))
            (fun L ↦ ((MeasurableSpace.comap_mono (hF0_le L)).trans he.measurable.comap_le))
            (fun L ↦ (P.dynamicalRefinement T L).preimage T)
            (fun L _ ↦ Finpartition.measurableSet_of_mem_preimage
              (fun _ ↦ Finpartition.measurableSet_of_mem_dynamicalRefinement hP he.measurable L)
              he.measurable)
            hP_gen1 ((T^[j] ∘ (⇑e.symm)^[k]) ⁻¹' s) hs_1 (η / 2) (half_pos hη)
          let L := max L₁ L₂
          refine ⟨L, le_trans hL₂m (le_max_right _ _), ?_⟩
          rw [Finpartition.dynamicalRefinement_add _ _ j 1, Finpartition.dynamicalRefinement_one,
            Finpartition.preimage_inf, ← Finpartition.preimage_comp,
            Finpartition.preimage_bipartition, inf_comm]
          have hpart_m1 : ∀ C ∈ (Finpartition.bipartition
              ((T^[j] ∘ (⇑e.symm)^[k]) ⁻¹' s)).parts, MeasurableSet C := fun _ ↦
            Finpartition.measurableSet_of_mem_bipartition
              ((he.measurable.iterate j).comp (he_symm.iterate k).measurable hs_m)
          have hpart_m2 : ∀ C ∈ ((β.dynamicalRefinement T j).preimage ((⇑e.symm)^[k])).parts,
              MeasurableSet C := fun _ ↦ Finpartition.measurableSet_of_mem_preimage
            (fun _ ↦ Finpartition.measurableSet_of_mem_dynamicalRefinement hβ he.measurable j)
            (he_symm.iterate k).measurable
          have hPL_m : ∀ C ∈ ((P.dynamicalRefinement T L).preimage T).parts, MeasurableSet C :=
            fun _ ↦ Finpartition.measurableSet_of_mem_preimage
              (fun _ ↦ Finpartition.measurableSet_of_mem_dynamicalRefinement hP he.measurable L)
              he.measurable
          have h_le1 := (condPartitionEntropy_mono_right hpart_m1 hPL_m (Finpartition.preimage_mono
            (Finpartition.dynamicalRefinement_antitone P T (le_max_left _ _)) T)).trans_lt hL₁
          have h_le2 := (condPartitionEntropy_mono_right hpart_m2 hPL_m (Finpartition.preimage_mono
            (Finpartition.dynamicalRefinement_antitone P T (le_max_right _ _)) T)).trans_lt hL₂
          linarith [condPartitionEntropy_inf_le_add (μ := μ) hpart_m1 hpart_m2 hPL_m]
      obtain ⟨L, hLm, hRL⟩ := h_approx_ref M le_rfl ε hε
      have hR_m : ∀ C ∈ ((β.dynamicalRefinement T M).preimage ((⇑e.symm)^[k])).parts,
          MeasurableSet C := fun _ ↦ Finpartition.measurableSet_of_mem_preimage
        (fun _ ↦ Finpartition.measurableSet_of_mem_dynamicalRefinement hβ he.measurable M)
        (he_symm.iterate k).measurable
      have hSm_m : ∀ C ∈ ((P.dynamicalRefinement T m).preimage T).parts, MeasurableSet C :=
        fun _ ↦ Finpartition.measurableSet_of_mem_preimage
          (fun _ ↦ Finpartition.measurableSet_of_mem_dynamicalRefinement hP he.measurable m)
          he.measurable
      have hPL_m : ∀ C ∈ ((P.dynamicalRefinement T L).preimage T).parts, MeasurableSet C :=
        fun _ ↦ Finpartition.measurableSet_of_mem_preimage
          (fun _ ↦ Finpartition.measurableSet_of_mem_dynamicalRefinement hP he.measurable L)
          he.measurable
      have h_comb := condPartitionEntropy_le_add_of_le (μ := μ) hP hR_m hSm_m hPL_m
        (Finpartition.preimage_mono (Finpartition.dynamicalRefinement_antitone P T hLm) T)
      linarith [dynamicalPartitionEntropy_le_condPartitionEntropy_preimage he hP L]
    linarith

private lemma dynamicalPartitionEntropy_bipartition_eq_zero_of_mem_partitionTailSigma
    [IsProbabilityMeasure μ] {e : X ≃ᵐ X} (he : MeasurePreserving (⇑e) μ μ)
    {P : Finpartition (Set.univ : Set X)} (hP : ∀ C ∈ P.parts, MeasurableSet C)
    {s : Set X} (hs : MeasurableSet[partitionTailSigma (⇑e) P] s) :
    dynamicalPartitionEntropy (⇑e) μ (Finpartition.bipartition s) = 0 := by
  classical
  let T : X → X := (⇑e); let β := Finpartition.bipartition s
  have hs_m : MeasurableSet s := partitionTailSigma_le hP he.measurable s hs
  have hβ : ∀ C ∈ β.parts, MeasurableSet C := fun _ ↦
    Finpartition.measurableSet_of_mem_bipartition hs_m
  let F_0 (L : ℕ) : MeasurableSpace X :=
    MeasurableSpace.generateFrom (((P.dynamicalRefinement T L).parts : Set (Set X)))
  have hF0_mono : Monotone F_0 := fun _ _ hmn ↦
    generateFrom_parts_le_of_le (Finpartition.dynamicalRefinement_antitone P T hmn)
  have hF0_le (L : ℕ) : F_0 L ≤ mX := MeasurableSpace.generateFrom_le fun _ ↦
    Finpartition.measurableSet_of_mem_dynamicalRefinement hP he.measurable L
  have hP_upper : dynamicalPartitionEntropy T μ (P ⊓ β) ≤ dynamicalPartitionEntropy T μ P := by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hs0 : MeasurableSet[⨆ L : ℕ, F_0 L] s := by
      have hle0 := shiftedFutureSigma_le_iSup_comap (P := P) T 0
      simp only [Function.iterate_zero, MeasurableSpace.comap_id] at hle0
      rw [partitionTailSigma_def, MeasurableSpace.measurableSet_iInf] at hs
      exact hle0 s (hs 0)
    obtain ⟨L, hL⟩ := @condPartitionEntropy_bipartition_lt_of_measurableSet_iSup X mX μ
      inferInstance F_0 hF0_mono hF0_le (fun L ↦ P.dynamicalRefinement T L)
      (fun L _ ↦ Finpartition.measurableSet_of_mem_dynamicalRefinement hP he.measurable L)
      (fun _ ↦ le_rfl) s hs0 ε hε
    let L' := max L 1
    have hL' : condPartitionEntropy μ β (P.dynamicalRefinement T L') < ε :=
      (condPartitionEntropy_mono_right hβ
        (fun _ ↦ Finpartition.measurableSet_of_mem_dynamicalRefinement hP he.measurable L')
        (Finpartition.dynamicalRefinement_antitone P T (le_max_left L 1))).trans_lt hL
    have h_inf_le : condPartitionEntropy μ (P ⊓ β) (P.dynamicalRefinement T L') < ε := by
      have h1 := condPartitionEntropy_inf_le_add (μ := μ) hP hβ
        (fun _ ↦ Finpartition.measurableSet_of_mem_dynamicalRefinement hP he.measurable L')
      have h2 : condPartitionEntropy μ P (P.dynamicalRefinement T L') = 0 :=
        condPartitionEntropy_eq_zero_of_le μ
          ((Finpartition.dynamicalRefinement_antitone P T (le_max_right L 1)).trans_eq
            (P.dynamicalRefinement_one T))
      linarith
    have h3 := he.dynamicalPartitionEntropy_le_add
      (fun _ ↦ Finpartition.measurableSet_of_mem_dynamicalRefinement hP he.measurable L')
      (fun _ ↦ Finpartition.measurableSet_of_mem_inf hP hβ)
    rw [he.dynamicalPartitionEntropy_dynamicalRefinement hP (le_max_right L 1)] at h3
    linarith
  have hM_ineq (M : ℕ) :
      partitionEntropy μ (β.dynamicalRefinement T M) +
          (M : ℝ) * dynamicalPartitionEntropy T μ P ≤
        partitionEntropy μ ((P ⊓ β).dynamicalRefinement T M) := by
    have hsplit : (P ⊓ β).dynamicalRefinement T M =
        P.dynamicalRefinement T M ⊓ β.dynamicalRefinement T M := by
      induction M with
      | zero => simp
      | succ j ih =>
        rw [Finpartition.dynamicalRefinement_succ, Finpartition.dynamicalRefinement_succ,
          Finpartition.dynamicalRefinement_succ, ih, Finpartition.preimage_inf]
        ac_rfl
    rw [hsplit, partitionEntropy_inf_eq_add_condPartitionEntropy]
    have h0 := dynamicalPartitionEntropy_mul_le_condPartitionEntropy he hP hs M M 0
    simp only [Function.iterate_zero, Finpartition.preimage_id] at h0
    linarith
  have ht_lhs : Tendsto (fun M : ℕ ↦
        partitionEntropy μ (β.dynamicalRefinement T M) / (M : ℝ) +
          dynamicalPartitionEntropy T μ P)
      atTop (𝓝 (dynamicalPartitionEntropy T μ β + dynamicalPartitionEntropy T μ P)) :=
    (he.tendsto_partitionEntropy_div hβ).add_const _
  have hsum_ineq : dynamicalPartitionEntropy T μ β + dynamicalPartitionEntropy T μ P ≤
      dynamicalPartitionEntropy T μ (P ⊓ β) := by
    refine le_of_tendsto_of_tendsto ht_lhs
      (he.tendsto_partitionEntropy_div (fun _ ↦ Finpartition.measurableSet_of_mem_inf hP hβ))
      ((eventually_ge_atTop 1).mono fun M hM ↦ ?_)
    have hM0 : (0 : ℝ) < M := Nat.cast_pos.mpr hM
    calc partitionEntropy μ (β.dynamicalRefinement T M) / (M : ℝ) +
          dynamicalPartitionEntropy T μ P
        = (partitionEntropy μ (β.dynamicalRefinement T M) +
            (M : ℝ) * dynamicalPartitionEntropy T μ P) / (M : ℝ) := by
          rw [add_div, mul_div_cancel_left₀ _ hM0.ne']
      _ ≤ partitionEntropy μ ((P ⊓ β).dynamicalRefinement T M) / (M : ℝ) :=
          div_le_div_of_nonneg_right (hM_ineq M) hM0.le
  linarith [dynamicalPartitionEntropy_nonneg (μ := μ) T β]

private lemma condPartitionEntropy_dynamicalRefinement_le [IsProbabilityMeasure μ]
    {T : X → X} (hT : MeasurePreserving T μ μ) {α β : Finpartition (Set.univ : Set X)}
    (hα : ∀ C ∈ α.parts, MeasurableSet C) (hβ : ∀ D ∈ β.parts, MeasurableSet D) (M : ℕ) :
    condPartitionEntropy μ (α.dynamicalRefinement T M) (β.dynamicalRefinement T M) ≤
      (M : ℝ) * condPartitionEntropy μ α β := by
  induction M with
  | zero =>
    simp only [Nat.cast_zero, zero_mul, Finpartition.dynamicalRefinement_zero,
      condPartitionEntropy_def, top_inf_eq, sub_self, le_refl]
  | succ m ih =>
    rw [Finpartition.dynamicalRefinement_add _ _ m 1, Finpartition.dynamicalRefinement_one,
      Finpartition.dynamicalRefinement_add _ _ m 1, Finpartition.dynamicalRefinement_one,
      Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    have h1m : ∀ C ∈ (α.preimage (T^[m])).parts, MeasurableSet C := fun _ ↦
      Finpartition.measurableSet_of_mem_preimage hα (hT.iterate m).measurable
    have h2m : ∀ C ∈ (α.dynamicalRefinement T m).parts, MeasurableSet C := fun _ ↦
      Finpartition.measurableSet_of_mem_dynamicalRefinement hα hT.measurable m
    have hbm : ∀ D ∈ (β.dynamicalRefinement T m ⊓ β.preimage (T^[m])).parts, MeasurableSet D :=
      fun _ ↦ Finpartition.measurableSet_of_mem_inf
        (fun _ ↦ Finpartition.measurableSet_of_mem_dynamicalRefinement hβ hT.measurable m)
        (fun _ ↦ Finpartition.measurableSet_of_mem_preimage hβ (hT.iterate m).measurable)
    have ha := condPartitionEntropy_inf_le_add (μ := μ) h2m h1m hbm
    have hb1 : condPartitionEntropy μ (α.preimage (T^[m]))
        (β.dynamicalRefinement T m ⊓ β.preimage (T^[m])) ≤ condPartitionEntropy μ α β :=
      (condPartitionEntropy_mono_right h1m hbm inf_le_right).trans_eq
        ((hT.iterate m).condPartitionEntropy_preimage hα hβ)
    have hb2 : condPartitionEntropy μ (α.dynamicalRefinement T m)
        (β.dynamicalRefinement T m ⊓ β.preimage (T^[m])) ≤
        condPartitionEntropy μ (α.dynamicalRefinement T m) (β.dynamicalRefinement T m) :=
      condPartitionEntropy_mono_right h2m hbm inf_le_left
    linarith

end KSystemAndNaturalExtension

section KSubalgebra

variable {X : Type*}

private lemma kSubalgebra_bipartition_dynamicalRefinement_ge {m₀ : MeasurableSpace X}
    [mX : MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ] {e : X ≃ᵐ X}
    (he : MeasurePreserving (⇑e) μ μ) (hm₀ : m₀ ≤ mX) (hm₀_step : m₀.comap (⇑e) ≤ m₀)
    {r K₀ K : ℕ} (hKr : r + 1 ≤ K) (hKK₀ : K₀ + r + 1 ≤ K) {A₀ : Set X}
    (hA₀ : MeasurableSet[m₀.comap ((⇑e.symm)^[r])] A₀) (hA₀_m : MeasurableSet A₀)
    {ε η δ : ℝ} (hε : 0 < ε) (hη : 0 < η) (hδ_eq : δ = ε * η / 16)
    (huc : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1, dist x y < η →
      dist x.negMulLog y.negMulLog < ε / 4)
    (hK₀ : ∀ m ≥ K₀, ∀ ⦃B : Set X⦄, MeasurableSet[m₀.comap ((⇑e)^[m])] B →
      |μ.real (A₀ ∩ B) * μ.real Set.univ - μ.real A₀ * μ.real B| < δ)
    (M : ℕ) :
    (M : ℝ) * (partitionEntropy μ (Finpartition.bipartition A₀) - ε) ≤
      partitionEntropy μ ((Finpartition.bipartition A₀).dynamicalRefinement ((⇑e)^[K]) M) := by
  let α₀ := Finpartition.bipartition A₀
  have hα₀ : ∀ C ∈ α₀.parts, MeasurableSet C := fun _ ↦
    Finpartition.measurableSet_of_mem_bipartition hA₀_m
  let T_K : X → X := (⇑e)^[K]
  have hTK : MeasurePreserving T_K μ μ := he.iterate K
  let F_sub (n : ℕ) : MeasurableSpace X := m₀.comap ((⇑e)^[n])
  have hF_anti : Antitone F_sub := antitone_nat_of_succ_le fun n ↦ by
    dsimp only [F_sub]
    rw [Function.iterate_succ', ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono hm₀_step
  have hFm (n : ℕ) : F_sub n ≤ mX := (MeasurableSpace.comap_mono hm₀).trans
    (he.measurable.iterate n).comap_le
  induction M with
  | zero => simp
  | succ m ih =>
    rw [Finpartition.dynamicalRefinement_succ_left α₀ T_K m,
      partitionEntropy_inf_eq_add_condPartitionEntropy,
      hTK.partitionEntropy_preimage (fun _ ↦
        Finpartition.measurableSet_of_mem_dynamicalRefinement hα₀ hTK.measurable m),
      Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    have hRm : ∀ E ∈ ((α₀.dynamicalRefinement T_K m).preimage T_K).parts,
        MeasurableSet[F_sub K₀] E := by
      have hRm_gen : ∀ n : ℕ, ∀ E ∈ ((α₀.dynamicalRefinement T_K n).preimage T_K).parts,
          MeasurableSet[F_sub K₀] E := fun n ↦ by
        induction n with
        | zero =>
          intro E hE
          rw [Finpartition.dynamicalRefinement_zero, Finpartition.preimage_top] at hE
          have hsub := Finpartition.parts_top_subset Set.univ hE
          simp only [Finset.mem_singleton] at hsub; subst hsub
          exact @MeasurableSet.univ _ (F_sub K₀)
        | succ j ihj =>
          intro E hE
          rw [Finpartition.dynamicalRefinement_add _ _ j 1, Finpartition.dynamicalRefinement_one,
            Finpartition.preimage_inf, ← Finpartition.preimage_comp, Finpartition.parts_inf] at hE
          obtain ⟨⟨E₁, E₂⟩, hE₁₂, rfl⟩ := Finset.mem_image.mp (Finset.mem_of_mem_erase hE)
          rw [Finset.mem_product] at hE₁₂
          refine MeasurableSet.inter (ihj E₁ hE₁₂.1) ?_
          have hE₂ := hE₁₂.2
          rw [Finpartition.parts_preimage, Finset.mem_erase, Finset.mem_image] at hE₂
          obtain ⟨C, hC, rfl⟩ := hE₂.2
          have hC_r : MeasurableSet[m₀.comap ((⇑e.symm)^[r])] C := by
            have hsub : α₀.parts ⊆ {A₀, A₀ᶜ} := by
              rw [Finpartition.parts_bipartition A₀, Set.bot_eq_empty]
              exact Finset.erase_subset _ _
            rcases Finset.mem_insert.mp (hsub hC) with rfl | hmem
            · exact hA₀
            · rw [Finset.mem_singleton.mp hmem]; exact hA₀.compl
          have h_le : (m₀.comap ((⇑e.symm)^[r])).comap (T_K^[j] ∘ T_K) ≤ F_sub K₀ := by
            rw [MeasurableSpace.comap_comp]
            have hfn : (⇑e.symm)^[r] ∘ (T_K^[j] ∘ T_K) = (⇑e)^[(j + 1) * K - r] := by
              ext x; simp only [Function.comp_apply, T_K, ← Function.iterate_mul,
                ← Function.iterate_add_apply]
              have hle_rk : r ≤ (j + 1) * K := calc
                r ≤ r + 1 := Nat.le_add_right r 1
                _ ≤ K := hKr
                _ = 1 * K := (one_mul K).symm
                _ ≤ (j + 1) * K := Nat.mul_le_mul_right K (Nat.succ_pos j)
              have h_split : K * j + K = r + ((j + 1) * K - r) := by
                have : K * j + K = (j + 1) * K := by ring
                omega
              rw [h_split, Function.iterate_add_apply]
              have hid : ∀ n (y : X), (⇑e.symm)^[n] ((⇑e)^[n] y) = y := fun n y ↦ by
                induction n generalizing y with
                | zero => rfl
                | succ t iht =>
                  rw [Function.iterate_succ_apply, Function.iterate_succ_apply',
                    e.symm_apply_apply, iht]
              rw [hid r]
            rw [hfn]
            refine hF_anti ?_
            have hK_bd : K₀ + r ≤ K := le_trans (Nat.le_add_right _ 1) hKK₀
            have h_jk : K ≤ (j + 1) * K := Nat.le_mul_of_pos_left K (Nat.succ_pos j)
            omega
          exact h_le _ ⟨C, hC_r, rfl⟩
      exact hRm_gen m
    have hge := condPartitionEntropy_ge_sub_of_uniform_mixing hα₀ hRm (hFm K₀)
      (fun C hC E hE ↦ by
        have hbd := hK₀ K₀ le_rfl hE
        have hsubC : α₀.parts ⊆ {A₀, A₀ᶜ} := by
          rw [Finpartition.parts_bipartition A₀, Set.bot_eq_empty]
          exact Finset.erase_subset _ _
        rcases Finset.mem_insert.mp (hsubC hC) with rfl | hmem
        · simpa only [probReal_univ, mul_one] using hbd.le
        · rw [Finset.mem_singleton.mp hmem]
          have hEm := hFm K₀ E hE
          have h1 : μ.real (A₀ᶜ ∩ E) = μ.real E - μ.real (A₀ ∩ E) := by
            have hdisj : Disjoint (A₀ ∩ E) (A₀ᶜ ∩ E) :=
              disjoint_compl_right.mono Set.inter_subset_left Set.inter_subset_left
            have hunion : A₀ ∩ E ∪ A₀ᶜ ∩ E = E := by ext x; simp; tauto
            have hsum := measureReal_union (μ := μ)
              (h₁ := measure_ne_top μ (A₀ ∩ E)) (h₂ := measure_ne_top μ (A₀ᶜ ∩ E))
              hdisj (hA₀_m.compl.inter hEm)
            rw [hunion] at hsum; linarith
          have h2 : μ.real A₀ᶜ = 1 - μ.real A₀ := by
            rw [measureReal_compl hA₀_m, probReal_univ]
          rw [h1, h2]
          have heq : μ.real E - μ.real (A₀ ∩ E) - (1 - μ.real A₀) * μ.real E =
              -(μ.real (A₀ ∩ E) - μ.real A₀ * μ.real E) := by ring
          rw [heq, abs_neg]
          simpa only [probReal_univ, mul_one] using hbd.le)
      (ε := ε / 4) (by positivity) hη (fun x hx y hy hxy ↦ by
        simpa only [Real.dist_eq] using
          huc x hx y hy (by simpa only [Real.dist_eq] using hxy))
    have hcard : (α₀.parts.card : ℝ) ≤ 2 := by
      have hsub : α₀.parts ⊆ {A₀, A₀ᶜ} := by
        rw [Finpartition.parts_bipartition A₀, Set.bot_eq_empty]
        exact Finset.erase_subset _ _
      exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_le_two)
    have hloss : (α₀.parts.card : ℝ) * (ε / 4 + 2 * δ / η) < ε := by
      have : ε / 4 + 2 * δ / η = 3 * ε / 8 := by rw [hδ_eq]; field_simp [hη.ne']; ring
      rw [this]; nlinarith
    linarith

private lemma kSubalgebra_generator_indep {m₀ : MeasurableSpace X} [mX : MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {e : X ≃ᵐ X} (he : MeasurePreserving (⇑e) μ μ)
    (hm₀ : m₀ ≤ mX) (hm₀_step : m₀.comap (⇑e) ≤ m₀)
    (hm₀_gen : mX = ⨆ n : ℕ, m₀.comap ((⇑e.symm)^[n]))
    (hm₀_triv : ∀ ⦃s : Set X⦄, MeasurableSet[⨅ n : ℕ, m₀.comap ((⇑e)^[n])] s →
      μ s = 0 ∨ μ sᶜ = 0)
    {s : Set X} (hs_m : MeasurableSet s)
    (hβ_zero : dynamicalPartitionEntropy (⇑e) μ (Finpartition.bipartition s) = 0)
    (r : ℕ) {A₀ : Set X} (hA₀ : MeasurableSet[m₀.comap ((⇑e.symm)^[r])] A₀) :
    μ.real (A₀ ∩ s) = μ.real A₀ * μ.real s := by
  let β := Finpartition.bipartition s
  have hβ : ∀ C ∈ β.parts, MeasurableSet C := fun _ ↦
    Finpartition.measurableSet_of_mem_bipartition hs_m
  have hA₀_m : MeasurableSet A₀ := (le_iSup (fun n : ℕ ↦ m₀.comap ((⇑e.symm)^[n])) r).trans_eq
    hm₀_gen.symm A₀ hA₀
  let α₀ := Finpartition.bipartition A₀
  have hα₀ : ∀ C ∈ α₀.parts, MeasurableSet C := fun _ ↦
    Finpartition.measurableSet_of_mem_bipartition hA₀_m
  suffices hent : condPartitionEntropy μ α₀ β = partitionEntropy μ α₀ from
    measureReal_inter_eq_mul_of_condPartitionEntropy_eq hA₀_m hs_m hent
  refine le_antisymm (condPartitionEntropy_le_partitionEntropy hα₀ hβ) ?_
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have huc_cont := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).uniformContinuousOn_of_continuous
    Real.continuous_negMulLog.continuousOn
  rw [Metric.uniformContinuousOn_iff] at huc_cont
  obtain ⟨η, hη, huc⟩ := huc_cont (ε / 4) (by positivity)
  let δ := ε * η / 16
  let F_sub (n : ℕ) : MeasurableSpace X := m₀.comap ((⇑e)^[n])
  have hF_anti : Antitone F_sub := antitone_nat_of_succ_le fun n ↦ by
    dsimp only [F_sub]
    rw [Function.iterate_succ', ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono hm₀_step
  have hFm (n : ℕ) : F_sub n ≤ mX := (MeasurableSpace.comap_mono hm₀).trans
    (he.measurable.iterate n).comap_le
  obtain ⟨K₀, hK₀⟩ := uniform_mixing_of_antitone_trivial hF_anti hFm hm₀_triv hA₀_m
    (by positivity : 0 < δ)
  let K := max (r + 1) (K₀ + r + 1)
  have hK_ge : 1 ≤ K := le_trans (Nat.le_add_left 1 r) (le_max_left _ _)
  let T_K : X → X := (⇑e)^[K]
  have hTK : MeasurePreserving T_K μ μ := he.iterate K
  have hM_bound (M : ℕ) (hM : 1 ≤ M) :
      (M : ℝ) * (partitionEntropy μ α₀ - ε) ≤
        (M : ℝ) * condPartitionEntropy μ α₀ β +
          partitionEntropy μ (β.dynamicalRefinement (⇑e) (M * K)) := by
    let A_M := α₀.dynamicalRefinement T_K M
    let B_M := β.dynamicalRefinement T_K M
    have hBM_ge : β.dynamicalRefinement (⇑e) (M * K) ≤ B_M := by
      dsimp only [B_M]
      clear hM; induction M with
      | zero => simp
      | succ m ih =>
        rw [Nat.succ_mul, Finpartition.dynamicalRefinement_add,
          Finpartition.dynamicalRefinement_add _ _ m 1, Finpartition.dynamicalRefinement_one]
        refine le_inf (le_trans inf_le_left ih) ?_
        have h_step : β.dynamicalRefinement (⇑e) K ≤ β :=
          (Finpartition.dynamicalRefinement_antitone β (⇑e) hK_ge).trans_eq
            (β.dynamicalRefinement_one (⇑e))
        calc ((β.dynamicalRefinement (⇑e) (m * K) ⊓
                (β.dynamicalRefinement (⇑e) K).preimage ((⇑e)^[m * K])))
            ≤ (β.dynamicalRefinement (⇑e) K).preimage ((⇑e)^[m * K]) := inf_le_right
          _ ≤ β.preimage ((⇑e)^[m * K]) := Finpartition.preimage_mono h_step _
          _ = β.preimage (T_K^[m]) := by
              congr 1; ext x; dsimp [T_K]; rw [← Function.iterate_mul, Nat.mul_comm]
    have hAM_m : ∀ C ∈ A_M.parts, MeasurableSet C := fun _ ↦
      Finpartition.measurableSet_of_mem_dynamicalRefinement hα₀ hTK.measurable M
    have hBM_m : ∀ D ∈ B_M.parts, MeasurableSet D := fun _ ↦
      Finpartition.measurableSet_of_mem_dynamicalRefinement hβ hTK.measurable M
    have hAM_ent : (M : ℝ) * (partitionEntropy μ α₀ - ε) ≤ partitionEntropy μ A_M :=
      kSubalgebra_bipartition_dynamicalRefinement_ge he hm₀ hm₀_step
        (le_max_left _ _) (le_max_right _ _) hA₀ hA₀_m hε hη rfl huc hK₀ M
    have hsubadd : condPartitionEntropy μ A_M B_M ≤ (M : ℝ) * condPartitionEntropy μ α₀ β :=
      condPartitionEntropy_dynamicalRefinement_le hTK hα₀ hβ M
    have hAM_le : partitionEntropy μ A_M ≤
        partitionEntropy μ B_M + condPartitionEntropy μ A_M B_M :=
      (partitionEntropy_anti (μ := μ)
        (fun _ ↦ Finpartition.measurableSet_of_mem_inf hAM_m hBM_m)
        inf_le_left).trans_eq (partitionEntropy_inf_eq_add_condPartitionEntropy μ A_M B_M)
    have hBM_ent : partitionEntropy μ B_M ≤
        partitionEntropy μ (β.dynamicalRefinement (⇑e) (M * K)) :=
      partitionEntropy_anti (μ := μ)
        (fun _ ↦ Finpartition.measurableSet_of_mem_dynamicalRefinement hβ he.measurable (M * K))
        hBM_ge
    linarith
  have ht_rhs : Tendsto (fun M : ℕ ↦ condPartitionEntropy μ α₀ β +
        (K : ℝ) * (partitionEntropy μ (β.dynamicalRefinement (⇑e) (M * K)) / ((M * K : ℕ) : ℝ)))
      atTop (𝓝 (condPartitionEntropy μ α₀ β + (K : ℝ) * 0)) := by
    have hmul : Tendsto (fun M : ℕ ↦ M * K) atTop atTop :=
      tendsto_atTop.mpr fun b ↦ eventually_atTop.mpr ⟨b, fun M hM ↦ by nlinarith⟩
    have hdiv := (he.tendsto_partitionEntropy_div hβ).comp hmul
    rw [hβ_zero] at hdiv
    exact tendsto_const_nhds.add (hdiv.const_mul (K : ℝ))
  rw [mul_zero, add_zero] at ht_rhs
  suffices hle_sub : partitionEntropy μ α₀ - ε ≤ condPartitionEntropy μ α₀ β from
    sub_le_iff_le_add.mp hle_sub
  exact le_of_tendsto_of_tendsto tendsto_const_nhds ht_rhs
    ((eventually_ge_atTop 1).mono fun M hM ↦ by
      have hM0 : (0 : ℝ) < M := Nat.cast_pos.mpr hM
      have hK0 : (0 : ℝ) < K := Nat.cast_pos.mpr hK_ge
      have hb := hM_bound M hM
      have hdiv : partitionEntropy μ α₀ - ε ≤ condPartitionEntropy μ α₀ β +
          partitionEntropy μ (β.dynamicalRefinement (⇑e) (M * K)) / (M : ℝ) := by
        rw [← mul_le_mul_iff_right₀ hM0]
        calc (M : ℝ) * (partitionEntropy μ α₀ - ε)
            ≤ (M : ℝ) * condPartitionEntropy μ α₀ β +
                partitionEntropy μ (β.dynamicalRefinement (⇑e) (M * K)) := hb
          _ = (M : ℝ) * (condPartitionEntropy μ α₀ β +
                partitionEntropy μ (β.dynamicalRefinement (⇑e) (M * K)) / (M : ℝ)) := by
              field_simp [hM0.ne']
      have hrew : partitionEntropy μ (β.dynamicalRefinement (⇑e) (M * K)) / (M : ℝ) =
          (K : ℝ) *
            (partitionEntropy μ (β.dynamicalRefinement (⇑e) (M * K)) /
              ((M * K : ℕ) : ℝ)) := by
        push_cast; field_simp [hM0.ne', hK0.ne']
      rw [hrew] at hdiv; exact hdiv)

/-- **Rohlin–Sinai K-system theorem**: on a probability space `(X, μ)` equipped with an invertible
measure-preserving measurable equivalence `e : X ≃ᵐ X`, if `m₀ ≤ mX` is a sub-$\sigma$-algebra
satisfying `m₀.comap e ≤ m₀`, `mX = ⨆ n, m₀.comap (e.symm^[n])`, and `⨅ n, m₀.comap (e^[n])`
is $\mu$-trivial, then `e` is K-mixing for `μ`. -/
theorem IsKMixing.of_kSubalgebra {m₀ : MeasurableSpace X} [mX : MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {e : X ≃ᵐ X} (he : MeasurePreserving (⇑e) μ μ)
    (hm₀ : m₀ ≤ mX) (hm₀_step : m₀.comap (⇑e) ≤ m₀)
    (hm₀_gen : mX = ⨆ n : ℕ, m₀.comap ((⇑e.symm)^[n]))
    (hm₀_triv : ∀ ⦃s : Set X⦄, MeasurableSet[⨅ n : ℕ, m₀.comap ((⇑e)^[n])] s →
      μ s = 0 ∨ μ sᶜ = 0) :
    IsKMixing (⇑e) μ := by
  refine ⟨inferInstance, he, fun P hP s hs ↦ ?_⟩
  have hs_m : MeasurableSet s := partitionTailSigma_le hP he.measurable s hs
  have hβ_zero : dynamicalPartitionEntropy (⇑e) μ (Finpartition.bipartition s) = 0 :=
    dynamicalPartitionEntropy_bipartition_eq_zero_of_mem_partitionTailSigma he hP hs
  have hpi : IsPiSystem (⋃ n : ℕ, {A : Set X | MeasurableSet[m₀.comap ((⇑e.symm)^[n])] A}) := by
    have hm_mono : Monotone (fun n : ℕ ↦ m₀.comap ((⇑e.symm)^[n])) :=
      monotone_nat_of_le_succ fun n ↦ by
      rw [Function.iterate_succ', ← MeasurableSpace.comap_comp]
      refine MeasurableSpace.comap_mono ?_
      have h2 := MeasurableSpace.comap_mono (g := ⇑e.symm) hm₀_step
      have hcomp : (⇑e) ∘ (⇑e.symm) = id := funext e.apply_symm_apply
      rw [MeasurableSpace.comap_comp, hcomp, MeasurableSpace.comap_id] at h2
      exact h2
    rintro A₁ ⟨_, ⟨n₁, rfl⟩, hA₁⟩ A₂ ⟨_, ⟨n₂, rfl⟩, hA₂⟩ _
    exact Set.mem_iUnion.mpr ⟨max n₁ n₂,
      (hm_mono (le_max_left n₁ n₂) A₁ hA₁).inter (hm_mono (le_max_right n₁ n₂) A₂ hA₂)⟩
  have hgen_eq : mX = MeasurableSpace.generateFrom
      (⋃ n : ℕ, {A : Set X | MeasurableSet[m₀.comap ((⇑e.symm)^[n])] A}) := by
    conv_lhs => rw [hm₀_gen]
    refine le_antisymm (iSup_le fun n A hA ↦ ?_) (MeasurableSpace.generateFrom_le fun A hA ↦ ?_)
    · exact @MeasurableSpace.measurableSet_generateFrom _ _ _ (Set.mem_iUnion.mpr ⟨n, hA⟩)
    · obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hA
      exact le_iSup (fun k : ℕ ↦ m₀.comap ((⇑e.symm)^[k])) n A hn
  have h_all : ∀ A : Set X, MeasurableSet A → μ (A ∩ s) = μ A * μ s := by
    let Cfam : Set (Set X) := ⋃ n : ℕ, {A : Set X | MeasurableSet[m₀.comap ((⇑e.symm)^[n])] A}
    have hμ_eq : μ.restrict s = (μ s) • μ := by
      refine ext_of_generate_finite Cfam hgen_eq hpi ?_ ?_
      · rintro A ⟨_, ⟨r, rfl⟩, hAr⟩
        have hAm : MeasurableSet A := (le_iSup (fun n : ℕ ↦ m₀.comap ((⇑e.symm)^[n])) r).trans_eq
          hm₀_gen.symm A hAr
        rw [Measure.restrict_apply hAm, smul_apply, smul_eq_mul, mul_comm]
        have hr := kSubalgebra_generator_indep he hm₀ hm₀_step hm₀_gen hm₀_triv hs_m hβ_zero r hAr
        have h1 : μ (A ∩ s) = ENNReal.ofReal (μ.real (A ∩ s)) :=
          (ENNReal.ofReal_toReal (measure_ne_top μ _)).symm
        have h2 : μ A = ENNReal.ofReal (μ.real A) :=
          (ENNReal.ofReal_toReal (measure_ne_top μ _)).symm
        have h3 : μ s = ENNReal.ofReal (μ.real s) :=
          (ENNReal.ofReal_toReal (measure_ne_top μ _)).symm
        rw [h1, h2, h3, hr, ENNReal.ofReal_mul measureReal_nonneg]
      · simp [Measure.restrict_apply .univ, smul_apply, smul_eq_mul, mul_comm]
    intro A hA
    have hev := congrArg (fun m : Measure X ↦ m A) hμ_eq
    simpa only [Measure.restrict_apply hA, smul_apply, smul_eq_mul, mul_comm (μ s)] using hev
  have hself := h_all s hs_m
  rw [Set.inter_self] at hself
  have h01 : μ.real s = 0 ∨ μ.real s = 1 := by
    have hr : μ.real s = μ.real s * μ.real s := by
      simpa only [Measure.real, ENNReal.toReal_mul] using congrArg ENNReal.toReal hself
    rcases eq_or_ne (μ.real s) 0 with h0 | h0
    · exact Or.inl h0
    · exact Or.inr (mul_left_cancel₀ h0 (by linarith))
  rcases h01 with h0 | h1
  · exact Or.inl ((measureReal_eq_zero_iff (measure_ne_top μ s)).mp h0)
  · refine Or.inr ((measureReal_eq_zero_iff (measure_ne_top μ sᶜ)).mp ?_)
    rw [measureReal_compl hs_m, probReal_univ, h1, sub_self]

end KSubalgebra

section NaturalExtension

variable {X : Type*} [mX : MeasurableSpace X] {μ : Measure X}

/-- **Rohlin–Sinai natural-extension lifting**: if a measure-preserving factor `(Y, ν, S)` is
Rohlin exact and `(X, μ, e)` is an invertible probability-preserving system semiconjugating to
`(Y, ν, S)` via `π` such that backward shifts generate the $\sigma$-algebra on `X` (`mX = ⨆ n,
(mY.comap π).comap (e.symm^[n])`), then `e` is K-mixing for `μ`. -/
theorem IsExact.isKMixing_of_naturalExtension {Y : Type*} [mY : MeasurableSpace Y]
    {ν : Measure Y} {S : Y → Y} (hS : IsExact S ν)
    [IsProbabilityMeasure μ] {e : X ≃ᵐ X} (he : MeasurePreserving (⇑e) μ μ)
    {π : X → Y} (hπ : MeasurePreserving π μ ν) (hconj : Function.Semiconj π (⇑e) S)
    (hgen : mX = ⨆ n : ℕ, (mY.comap π).comap ((⇑e.symm)^[n])) :
    IsKMixing (⇑e) μ := by
  have : IsProbabilityMeasure ν :=
    ⟨by rw [← hπ.measure_preimage MeasurableSet.univ.nullMeasurableSet, Set.preimage_univ,
        measure_univ]⟩
  have hm₀ : mY.comap π ≤ mX := hπ.measurable.comap_le
  have hm₀_step : (mY.comap π).comap (⇑e) ≤ mY.comap π := by
    rw [MeasurableSpace.comap_comp, hconj.comp_eq, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono hS.measurePreserving.measurable.comap_le
  have hm₀_triv : ∀ ⦃s : Set X⦄, MeasurableSet[⨅ n : ℕ, (mY.comap π).comap ((⇑e)^[n])] s →
      μ s = 0 ∨ μ sᶜ = 0 := by
    intro s hs
    have hs_m : MeasurableSet s :=
      ((iInf_le (fun n : ℕ ↦ (mY.comap π).comap ((⇑e)^[n])) 0).trans
        ((MeasurableSpace.comap_mono hm₀).trans (he.measurable.iterate 0).comap_le)) s hs
    obtain ⟨s₁, hs₁, hs_eq⟩ : ∃ s₁ : Set Y, MeasurableSet s₁ ∧ π ⁻¹' s₁ = s := by
      have h0 := MeasurableSpace.measurableSet_iInf.mp hs 0
      rw [Function.iterate_zero, MeasurableSpace.comap_id,
        MeasurableSpace.measurableSet_comap] at h0
      exact h0
    have hprod0 : μ.real s * μ.real sᶜ = 0 := by
      refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_)
        (mul_nonneg measureReal_nonneg measureReal_nonneg)
      obtain ⟨N, hN⟩ := hS.tendsto_uniform hs₁ hε
      have hN' : MeasurableSet[mY.comap (S^[N] ∘ π)] s := by
        have hcomp : π ∘ (⇑e)^[N] = S^[N] ∘ π := (hconj.iterate_right N).comp_eq
        have heq : (mY.comap π).comap ((⇑e)^[N]) = mY.comap (S^[N] ∘ π) := by
          rw [MeasurableSpace.comap_comp, hcomp]
        rw [← heq]
        exact MeasurableSpace.measurableSet_iInf.mp hs N
      obtain ⟨B₁, hB₁, hB₁_eq⟩ := MeasurableSpace.measurableSet_comap.mp hN'
      have hB₁_pre : π ⁻¹' (S^[N] ⁻¹' B₁) = s := by simpa [Set.preimage_comp] using hB₁_eq
      have hbd := hN N le_rfl hB₁
      rw [probReal_univ, mul_one] at hbd
      have h_s1 : ν.real s₁ = μ.real s := by
        rw [← hs_eq]; simp only [Measure.real, hπ.measure_preimage hs₁.nullMeasurableSet]
      have h_B1 : ν.real B₁ = μ.real s := by
        rw [← (hS.measurePreserving.iterate N).measureReal_preimage hB₁.nullMeasurableSet,
          ← hB₁_pre]
        simp only [Measure.real, hπ.measure_preimage
          ((hS.measurePreserving.iterate N).measurable hB₁).nullMeasurableSet]
      have h_inter : ν.real (s₁ ∩ S^[N] ⁻¹' B₁) = μ.real s := by
        have hpre : π ⁻¹' (s₁ ∩ S^[N] ⁻¹' B₁) = s := by
          rw [Set.preimage_inter, hs_eq, hB₁_pre, Set.inter_self]
        rw [← hpre]
        simp only [Measure.real, hπ.measure_preimage
          (hs₁.inter ((hS.measurePreserving.iterate N).measurable hB₁)).nullMeasurableSet]
      rw [h_inter, h_s1, h_B1] at hbd
      have hcompl : μ.real s - μ.real s * μ.real s = μ.real s * μ.real sᶜ := by
        rw [measureReal_compl hs_m, probReal_univ]; ring
      rw [hcompl, abs_of_nonneg (mul_nonneg measureReal_nonneg measureReal_nonneg)] at hbd
      linarith
    rcases mul_eq_zero.mp hprod0 with hs0 | hsc0
    · exact Or.inl ((measureReal_eq_zero_iff (measure_ne_top μ s)).mp hs0)
    · exact Or.inr ((measureReal_eq_zero_iff (measure_ne_top μ sᶜ)).mp hsc0)
  exact IsKMixing.of_kSubalgebra he hm₀ hm₀_step hgen hm₀_triv

end NaturalExtension

end MeasureTheory
