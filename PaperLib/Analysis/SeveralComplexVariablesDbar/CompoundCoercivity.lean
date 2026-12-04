module

public import PaperLib.Analysis.SeveralComplexVariablesDbar.CompoundBridge
public import PaperLib.Analysis.SeveralComplexVariablesDbar.CompoundWeights

import PaperLib.Analysis.SeveralComplexVariablesDbar.CompoundTwisted
import PaperLib.Analysis.SeveralComplexVariablesDbar.SmoothExhaustion
import PaperLib.Analysis.SeveralComplexVariablesDbar.WeakCompactness

/-!
# Compound-Matrix Weighted `L²` Distributional `∂̄`-Solvability

Under standard Lean axioms, weak `L²` existence for the compound-matrix weighted `∂̄`-equation on
arbitrary
pseudoconvex domains `D ⊆ EuclideanSpace ℂ (Fin n)`, first for smooth `(q + 1)`-compound
positive plurisubharmonic weights (via the `k → ∞` weak `L²_loc` limit of the fixed-threshold
three-weight solutions in `CompoundTwisted`), and then for general admissible continuous
plurisubharmonic weights (via exhaustion `D_k ↑ D`, `ρ_k → ρ` and the Egorov weak lower
semicontinuity theorem in `WeakCompactness`).

## Main declarations

* `Complex.exists_weak_dbar_solution_smooth_compound_l2`: distributional `∂̄`-solution on
  `U = piEquiv n '' D` for a smooth `(q + 1)`-compound positive plurisubharmonic weight `ρ`,
  with weighted `L²(ρ)` energy at most `2 * ∫_D weightedCurvatureQuad ρ v * e^{-ρ}`.
* `Complex.exists_weak_dbar_solution_admissible_compound_l2`: distributional `∂̄`-solution on
  `U = piEquiv n '' D` for an admissible continuous plurisubharmonic weight `ρ` with majorant `B`,
  with weighted `L²(ρ)` energy at most `2 * ∫_D B`.
-/

@[expose] public section

open ComplexConjugate Filter Finset MeasureTheory Metric Set TauCeti TopologicalSpace
open scoped ComplexOrder ContDiff ENNReal Matrix NNReal Topology

namespace Complex

private abbrev FormIdxC (n k : ℕ) :=
  {I : Finset (Fin n) // I ∈ powersetCard k (Finset.univ : Finset (Fin n))}

private lemma locallyIntegrableOn_liftDolbeaultForm {n q : ℕ}
    {D : Set (EuclideanSpace ℂ (Fin n))} (hD : IsOpen D)
    {v : DolbeaultForm n (q + 1)} (hv : IsClosedDolbeaultFormOn D v)
    {I : Finset (Fin n)} (hI : I ∈ powersetCard (q + 1) (Finset.univ : Finset (Fin n))) :
    LocallyIntegrableOn (liftDolbeaultForm v I) (piEquiv n '' D) (piMeasure n) := by
  let U : Set (Fin n → ℂ) := piEquiv n '' D
  have hU : IsOpen U := (piEquiv n).toHomeomorph.isOpenMap D hD
  have hmap : MapsTo (piEquiv n).symm U D := by
    rintro z ⟨w, hw, rfl⟩; simpa using hw
  have hcard : I.card = q + 1 := (Finset.mem_powersetCard.1 hI).2
  have heq : liftDolbeaultForm v I = fun z ↦ v (I.orderEmbOfFin hcard) ((piEquiv n).symm z) :=
    funext fun z ↦ liftDolbeaultForm_apply_of_card v hcard z
  rw [heq]
  have hc : ContinuousOn (fun z ↦ v (I.orderEmbOfFin hcard) ((piEquiv n).symm z)) U :=
    (hv.1 (I.orderEmbOfFin hcard)).continuousOn.comp (piEquiv n).symm.continuous.continuousOn hmap
  exact hc.locallyIntegrableOn hU.measurableSet

private lemma isClosedDolbeaultFormOn_mono {n q : ℕ}
    {D₁ D₂ : Set (EuclideanSpace ℂ (Fin n))} (hsub : D₁ ⊆ D₂)
    {v : DolbeaultForm n q} (hv : IsClosedDolbeaultFormOn D₂ v) :
    IsClosedDolbeaultFormOn D₁ v :=
  ⟨fun I ↦ (hv.1 I).mono hsub, fun I z hz ↦ hv.2 I z (hsub hz)⟩

/-- **Smooth compound-matrix weighted `L²` weak `∂̄`-solvability** on a pseudoconvex domain `D`:
given a smooth `(q + 1)`-compound positive plurisubharmonic weight `ρ` and a `C¹` `∂̄`-closed
`(0, q + 1)`-form `v` with finite inverse-curvature weighted energy `I₀`, there exists a
distributional `∂̄`-solution `u` on `U = piEquiv n '' D` with weighted `L²(ρ)` energy at most
`2 * I₀`. -/
theorem exists_weak_dbar_solution_smooth_compound_l2 {n q : ℕ}
    {D : Set (EuclideanSpace ℂ (Fin n))} (hD : IsPseudoconvex D)
    {ρ : EuclideanSpace ℂ (Fin n) → ℝ} (hρ : IsSmoothCompoundPosWeightOn (q + 1) D ρ)
    {v : DolbeaultForm n (q + 1)} (hv : IsClosedDolbeaultFormOn D v)
    (hv_int : IntegrableOn (fun z ↦ weightedCurvatureQuad ρ v z * Real.exp (-ρ z)) D volume) :
    let U : Set (Fin n → ℂ) := piEquiv n '' D
    let ρt : (Fin n → ℂ) → ℝ := ρ ∘ (piEquiv n).symm
    ∃ u : Finset (Fin n) → (Fin n → ℂ) → ℂ,
      HasWeakDelBarFormOn (piMeasure n) U q u (liftDolbeaultForm v) ∧
      IntegrableOn (fun z ↦
          (∑ K ∈ powersetCard q (Finset.univ : Finset (Fin n)), ‖u K z‖ ^ 2) *
            Real.exp (-ρt z)) U (piMeasure n) ∧
      ∫ z in U, (∑ K ∈ powersetCard q (Finset.univ : Finset (Fin n)), ‖u K z‖ ^ 2) *
          Real.exp (-ρt z) ∂(piMeasure n) ≤
        2 * ∫ z in D, weightedCurvatureQuad ρ v z * Real.exp (-ρ z) := by
  classical
  intro U ρt
  let μ := piMeasure n
  have hD_open : IsOpen D := hD.1
  have hU : IsOpen U := (piEquiv n).toHomeomorph.isOpenMap D hD_open
  have hmap_symm : MapsTo (piEquiv n).symm U D := by
    rintro z ⟨w, hw, rfl⟩; simpa using hw
  obtain ⟨Ψ, hΨ_sm, _, hΨ_levi, hΨ_cpt⟩ :=
    exists_smooth_strictly_psh_exhaustion_of_isPseudoconvex hD
  let Ψt : (Fin n → ℂ) → ℝ := Ψ ∘ (piEquiv n).symm
  have hΨt_cont : ContinuousOn Ψt U :=
    hΨ_sm.continuousOn.comp (piEquiv n).symm.continuous.continuousOn hmap_symm
  have hρt_cont : ContinuousOn ρt U :=
    hρ.1.continuousOn.comp (piEquiv n).symm.continuous.continuousOn hmap_symm
  have hsol (k : ℕ) := exists_weak_dbar_solution_three_weight hD_open hΨ_sm hΨ_levi hΨ_cpt
    hρ hv hv_int k
  choose φ_seq u_seq hφ_cont hφ_ge hφ_eq hu_weak hu_int hu_est using hsol
  let I₀ : ℝ := ∫ z in D, weightedCurvatureQuad ρ v z * Real.exp (-ρ z)
  have hI₀_nn : 0 ≤ I₀ := setIntegral_nonneg hD_open.measurableSet fun z hz ↦
    mul_nonneg (weightedCurvatureQuad_nonneg (hρ.2.2 z hz) v) (Real.exp_nonneg _)
  obtain ⟨K, hK_mono, hK_cpt, hK_sub, _, hK_union, hK_cov⟩ :=
    exists_compact_exhaustion_open hU
  -- Uniform `L²(K m)` bounds for `u_seq k` once `k ≥ N m`.
  have hN_ex (m : ℕ) : ∃ N : ℕ, ∀ z ∈ K m, Ψt z ≤ (N : ℝ) := by
    obtain ⟨C, hC⟩ := (hK_cpt m).exists_bound_of_continuousOn (hΨt_cont.mono (hK_sub m))
    refine ⟨Nat.ceil (max C 0), fun z hz ↦ ?_⟩
    have h1 : Ψt z ≤ max C 0 :=
      (le_abs_self (Ψt z)).trans ((Real.norm_eq_abs _ ▸ hC z hz).trans (le_max_left _ _))
    exact h1.trans (Nat.le_ceil _)
  choose N hN using hN_ex
  have hMρ_ex (m : ℕ) : ∃ M : ℝ, ∀ z ∈ K m, ρt z ≤ M := by
    obtain ⟨C, hC⟩ := (hK_cpt m).exists_bound_of_continuousOn (hρt_cont.mono (hK_sub m))
    exact ⟨C, fun z hz ↦ (le_abs_self (ρt z)).trans (Real.norm_eq_abs _ ▸ hC z hz)⟩
  choose Mρ hMρ using hMρ_ex
  have hu_bdd (m : ℕ) (k : ℕ) (hk : N m ≤ k) (a : FormIdxC n q) :
      MemLp (u_seq k a.1) 2 (μ.restrict (K m)) ∧
        ∫ z in K m, ‖u_seq k a.1 z‖ ^ 2 ∂μ ≤ Real.exp (Mρ m) * (2 * I₀) := by
    have hK_meas : MeasurableSet (K m) := (hK_cpt m).isClosed.measurableSet
    have hφ_on (z : Fin n → ℂ) (hz : z ∈ K m) : φ_seq k z = ρt z :=
      hφ_eq k z (hK_sub m hz) ((hN m z hz).trans (Nat.cast_le.2 hk))
    have hmeas : AEStronglyMeasurable (u_seq k a.1) (μ.restrict (K m)) :=
      ((hu_weak k).1 a.1 a.2).integrableOn_compact_subset (hK_sub m) (hK_cpt m)
        |>.aestronglyMeasurable
    have hint_w : IntegrableOn (fun z ↦ ‖u_seq k a.1 z‖ ^ 2 * Real.exp (-φ_seq k z)) (K m) μ :=
      (hu_int k a.1 a.2).mono_set (hK_sub m)
    have hsq_int : IntegrableOn (fun z ↦ ‖u_seq k a.1 z‖ ^ 2) (K m) μ := by
      refine (hint_w.const_mul (Real.exp (Mρ m))).mono' (hmeas.norm.pow 2) ?_
      refine (ae_restrict_iff' hK_meas).2 (.of_forall fun z hz ↦ ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _), hφ_on z hz]
      have hexp : 1 ≤ Real.exp (Mρ m) * Real.exp (-ρt z) := by
        rw [← Real.exp_add]; exact Real.one_le_exp (by linarith [hMρ m z hz])
      have h1 := mul_le_mul_of_nonneg_left hexp (sq_nonneg ‖u_seq k a.1 z‖)
      linarith
    have hmem : MemLp (u_seq k a.1) 2 (μ.restrict (K m)) :=
      (memLp_two_iff_integrable_sq_norm hmeas).2 hsq_int
    refine ⟨hmem, ?_⟩
    have hle1 : ∫ z in K m, ‖u_seq k a.1 z‖ ^ 2 ∂μ ≤
        Real.exp (Mρ m) * ∫ z in K m, ‖u_seq k a.1 z‖ ^ 2 * Real.exp (-φ_seq k z) ∂μ := by
      rw [← integral_const_mul]
      refine setIntegral_mono_on hsq_int (hint_w.const_mul _) hK_meas fun z hz ↦ ?_
      rw [hφ_on z hz]
      have hexp : 1 ≤ Real.exp (Mρ m) * Real.exp (-ρt z) := by
        rw [← Real.exp_add]; exact Real.one_le_exp (by linarith [hMρ m z hz])
      have h1 := mul_le_mul_of_nonneg_left hexp (sq_nonneg ‖u_seq k a.1 z‖)
      linarith
    have hle2 : ∫ z in K m, ‖u_seq k a.1 z‖ ^ 2 * Real.exp (-φ_seq k z) ∂μ ≤
        ∫ z in U, ‖u_seq k a.1 z‖ ^ 2 * Real.exp (-φ_seq k z) ∂μ :=
      setIntegral_mono_set (hu_int k a.1 a.2)
        (.of_forall fun z ↦ mul_nonneg (sq_nonneg _) (Real.exp_nonneg _))
        (Eventually.of_forall (hK_sub m))
    have hle3 : ∫ z in U, ‖u_seq k a.1 z‖ ^ 2 * Real.exp (-φ_seq k z) ∂μ ≤ 2 * I₀ :=
      (Finset.single_le_sum (fun J _ ↦ setIntegral_nonneg hU.measurableSet fun _ _ ↦
        mul_nonneg (sq_nonneg _) (Real.exp_nonneg _)) a.2).trans (hu_est k)
    exact hle1.trans (mul_le_mul_of_nonneg_left (hle2.trans hle3) (Real.exp_nonneg _))
  obtain ⟨u_lim, σ, hσ_mono, hu_loc, hu_mem, hweak_K, hweak_cpt⟩ :=
    exists_weak_l2_loc_subseq (μ := μ) hU hK_mono hK_cpt hK_sub hK_union hK_cov
      (u := fun k (a : FormIdxC n q) ↦ u_seq k a.1) (M := fun m ↦ Real.exp (Mρ m) * (2 * I₀))
      (N := N) hu_bdd
  let u : Finset (Fin n) → (Fin n → ℂ) → ℂ :=
    fun J ↦ if h : J ∈ powersetCard q (Finset.univ : Finset (Fin n)) then u_lim ⟨J, h⟩ else 0
  have hu_weak_lim : HasWeakDelBarFormOn μ U q u (liftDolbeaultForm v) := by
    refine hasWeakDelBarFormOn_of_weak_tendsto (U_seq := fun _ ↦ U) (fun _ ↦ hU) monotone_const
      (iUnion_const U) (fun k ↦ hu_weak (σ k)) (fun J hJ ↦ by
        simp only [u, hJ, ↓reduceDIte]; exact hu_loc ⟨J, hJ⟩)
      (fun I hI ↦ locallyIntegrableOn_liftDolbeaultForm hD_open hv hI)
      (fun J hJ ψ hψ hψc hψs ↦ by
        simp only [u, hJ, ↓reduceDIte]
        exact hweak_cpt ⟨J, hJ⟩ ψ hψ hψc hψs)
  have hKm_est (m : ℕ) :
      ∑ a : FormIdxC n q, ∫ z in K m, ‖u_lim a z‖ ^ 2 * Real.exp (-ρt z) ∂μ ≤ 2 * I₀ := by
    refine sum_integral_norm_sq_exp_neg_le_of_weak_tendsto_weight (hK_cpt m)
      (hρt_cont.mono (hK_sub m)) (ρ_seq := fun _ ↦ ρt)
      (Eventually.of_forall fun _ ↦ hρt_cont.mono (hK_sub m)) (fun _ _ ↦ tendsto_const_nhds)
      (hu_mem m) (Filter.eventually_atTop.2 ⟨N m, fun k hk a ↦
        (hu_bdd m (σ k) (hk.trans (hσ_mono.id_le k)) a).1⟩)
      (hweak_K m) (by positivity) ?_
    refine Filter.eventually_atTop.2 ⟨N m, fun k hk ↦ ?_⟩
    have hσk : N m ≤ σ k := hk.trans (hσ_mono.id_le k)
    have hK_meas : MeasurableSet (K m) := (hK_cpt m).isClosed.measurableSet
    calc ∑ a : FormIdxC n q, ∫ z in K m, ‖u_seq (σ k) a.1 z‖ ^ 2 * Real.exp (-ρt z) ∂μ
        = ∑ a : FormIdxC n q,
            ∫ z in K m, ‖u_seq (σ k) a.1 z‖ ^ 2 * Real.exp (-φ_seq (σ k) z) ∂μ := by
          refine Finset.sum_congr rfl fun a _ ↦ setIntegral_congr_fun hK_meas fun z hz ↦ ?_
          rw [hφ_eq (σ k) z (hK_sub m hz) ((hN m z hz).trans (Nat.cast_le.2 hσk))]
      _ ≤ ∑ a : FormIdxC n q,
            ∫ z in U, ‖u_seq (σ k) a.1 z‖ ^ 2 * Real.exp (-φ_seq (σ k) z) ∂μ :=
          Finset.sum_le_sum fun a _ ↦ setIntegral_mono_set (hu_int (σ k) a.1 a.2)
            (.of_forall fun z ↦ mul_nonneg (sq_nonneg _) (Real.exp_nonneg _))
            (Eventually.of_forall (hK_sub m))
      _ = ∑ J ∈ powersetCard q (Finset.univ : Finset (Fin n)),
            ∫ z in U, ‖u_seq (σ k) J z‖ ^ 2 * Real.exp (-φ_seq (σ k) z) ∂μ :=
          Finset.sum_attach (powersetCard q (Finset.univ : Finset (Fin n)))
            (fun J ↦ ∫ z in U, ‖u_seq (σ k) J z‖ ^ 2 * Real.exp (-φ_seq (σ k) z) ∂μ)
      _ ≤ 2 * I₀ := hu_est (σ k)
  obtain ⟨hint_lim, hest_lim⟩ :=
    integrableOn_and_integral_sum_norm_sq_exp_neg_le_of_compact_exhaustion hU hK_mono hK_cpt
      hK_sub hK_union hρt_cont hu_mem (by positivity) hKm_est
  have hsum_eq (z : Fin n → ℂ) :
      (∑ K₀ ∈ powersetCard q (Finset.univ : Finset (Fin n)), ‖u K₀ z‖ ^ 2) * Real.exp (-ρt z) =
        (∑ a : FormIdxC n q, ‖u_lim a z‖ ^ 2) * Real.exp (-ρt z) := by
    congr 1
    rw [← Finset.sum_attach (powersetCard q (Finset.univ : Finset (Fin n)))]
    exact Finset.sum_congr rfl fun a _ ↦ by simp only [u, a.2, ↓reduceDIte]
  refine ⟨u, hu_weak_lim, ?_, ?_⟩
  · exact hint_lim.congr (.of_forall fun z ↦ (hsum_eq z).symm)
  · rw [setIntegral_congr_fun hU.measurableSet fun z _ ↦ hsum_eq z]
    exact hest_lim

/-- **Admissible-weight compound-matrix weighted `L²` weak `∂̄`-solvability** on a pseudoconvex
domain `D`: given an admissible continuous plurisubharmonic weight `ρ` with integrable majorant
`B` and a `C¹` `∂̄`-closed `(0, q + 1)`-form `v`, there exists a distributional `∂̄`-solution `u`
on `U = piEquiv n '' D` with weighted `L²(ρ)` energy at most `2 * ∫_D B`. -/
theorem exists_weak_dbar_solution_admissible_compound_l2 {n q : ℕ}
    {D : Set (EuclideanSpace ℂ (Fin n))} (hD : IsPseudoconvex D)
    {ρ : EuclideanSpace ℂ (Fin n) → ℝ} {v : DolbeaultForm n (q + 1)}
    {B : EuclideanSpace ℂ (Fin n) → ℝ}
    (hadm : IsAdmissibleHormanderWeightOn (q + 1) D ρ v B)
    (hv : IsClosedDolbeaultFormOn D v) :
    let U : Set (Fin n → ℂ) := piEquiv n '' D
    let ρt : (Fin n → ℂ) → ℝ := ρ ∘ (piEquiv n).symm
    ∃ u : Finset (Fin n) → (Fin n → ℂ) → ℂ,
      HasWeakDelBarFormOn (piMeasure n) U q u (liftDolbeaultForm v) ∧
      IntegrableOn (fun z ↦
          (∑ K ∈ powersetCard q (Finset.univ : Finset (Fin n)), ‖u K z‖ ^ 2) *
            Real.exp (-ρt z)) U (piMeasure n) ∧
      ∫ z in U, (∑ K ∈ powersetCard q (Finset.univ : Finset (Fin n)), ‖u K z‖ ^ 2) *
          Real.exp (-ρt z) ∂(piMeasure n) ≤
        2 * ∫ z in D, B z := by
  classical
  intro U ρt
  let μ := piMeasure n
  have hD_open : IsOpen D := hD.1
  have hU : IsOpen U := (piEquiv n).toHomeomorph.isOpenMap D hD_open
  have hmap_symm : MapsTo (piEquiv n).symm U D := by
    rintro z ⟨w, hw, rfl⟩; simpa using hw
  obtain ⟨hρ_cont, _, hB_int, hB_nn, D_seq, ρ_seq, hD_seq, hD_mono, hD_union,
    hρ_seq, hρ_lim, hρ_bdd, hquad_le⟩ := hadm
  let U_seq : ℕ → Set (Fin n → ℂ) := fun k ↦ piEquiv n '' D_seq k
  let ρt_seq : ℕ → (Fin n → ℂ) → ℝ := fun k ↦ ρ_seq k ∘ (piEquiv n).symm
  have hU_seq_open (k : ℕ) : IsOpen (U_seq k) :=
    (piEquiv n).toHomeomorph.isOpenMap (D_seq k) (hD_seq k).1.1
  have hU_seq_mono : Monotone U_seq := fun _ _ hle ↦ image_mono (hD_mono hle)
  have hU_seq_union : (⋃ k, U_seq k) = U := by
    rw [← image_iUnion, hD_union]
  have hρt_cont : ContinuousOn ρt U :=
    hρ_cont.comp (piEquiv n).symm.continuous.continuousOn hmap_symm
  let IB : ℝ := ∫ z in D, B z
  have hIB_nn : 0 ≤ IB := setIntegral_nonneg hD_open.measurableSet hB_nn
  -- Solve on each approximating pseudoconvex domain `D_seq k` with smooth weight `ρ_seq k`.
  have hsol_k (k : ℕ) :
      ∃ uk : Finset (Fin n) → (Fin n → ℂ) → ℂ,
        HasWeakDelBarFormOn μ (U_seq k) q uk (liftDolbeaultForm v) ∧
        IntegrableOn (fun z ↦
            (∑ K ∈ powersetCard q (Finset.univ : Finset (Fin n)), ‖uk K z‖ ^ 2) *
              Real.exp (-ρt_seq k z)) (U_seq k) μ ∧
        ∫ z in U_seq k, (∑ K ∈ powersetCard q (Finset.univ : Finset (Fin n)), ‖uk K z‖ ^ 2) *
            Real.exp (-ρt_seq k z) ∂μ ≤ 2 * IB := by
    have hv_k : IsClosedDolbeaultFormOn (D_seq k) v := isClosedDolbeaultFormOn_mono (hD_seq k).2 hv
    have hDk_open : IsOpen (D_seq k) := (hD_seq k).1.1
    have hq_cont : ContinuousOn (fun z ↦ weightedCurvatureQuad (ρ_seq k) v z *
        Real.exp (-ρ_seq k z)) (D_seq k) :=
      (continuousOn_weightedCurvatureQuad hDk_open (hρ_seq k).1 (hρ_seq k).2.2
        (fun I ↦ (hv_k.1 I).continuousOn)).mul
        (Real.continuous_exp.comp_continuousOn (hρ_seq k).1.continuousOn.neg)
    have hq_int : IntegrableOn (fun z ↦ weightedCurvatureQuad (ρ_seq k) v z *
        Real.exp (-ρ_seq k z)) (D_seq k) volume := by
      refine (hB_int.mono_set (hD_seq k).2).mono'
        (hq_cont.aestronglyMeasurable hDk_open.measurableSet)
        ((ae_restrict_iff' hDk_open.measurableSet).2 (.of_forall fun z hz ↦ ?_))
      rw [Real.norm_of_nonneg (mul_nonneg (weightedCurvatureQuad_nonneg ((hρ_seq k).2.2 z hz) v)
        (Real.exp_nonneg _))]
      exact hquad_le k z hz
    obtain ⟨uk, huk_weak, huk_int, huk_est⟩ :=
      exists_weak_dbar_solution_smooth_compound_l2 (hD_seq k).1 (hρ_seq k) hv_k hq_int
    have hI_le : ∫ z in D_seq k, weightedCurvatureQuad (ρ_seq k) v z * Real.exp (-ρ_seq k z) ≤ IB :=
      calc ∫ z in D_seq k, weightedCurvatureQuad (ρ_seq k) v z * Real.exp (-ρ_seq k z)
          ≤ ∫ z in D_seq k, B z := setIntegral_mono_on hq_int (hB_int.mono_set (hD_seq k).2)
            hDk_open.measurableSet fun z hz ↦ hquad_le k z hz
        _ ≤ ∫ z in D, B z := setIntegral_mono_set hB_int
            ((ae_restrict_iff' hD_open.measurableSet).2 (.of_forall hB_nn))
            (Eventually.of_forall (hD_seq k).2)
    exact ⟨uk, huk_weak, huk_int, huk_est.trans (by linarith)⟩
  choose u_seq hu_weak hu_int hu_est using hsol_k
  obtain ⟨K, hK_mono, hK_cpt, hK_sub, _, hK_union, hK_cov⟩ :=
    exists_compact_exhaustion_open hU
  -- For each compact `K m ⊆ U`, eventually `K m ⊆ U_seq k` and `ρt_seq k ≤ Mρ m` on `K m`.
  have hcover_ex (m : ℕ) :
      ∃ (Nm : ℕ) (Mm : ℝ), ∀ k ≥ Nm, K m ⊆ U_seq k ∧ ∀ z ∈ K m, ρt_seq k z ≤ Mm := by
    let KD : Set (EuclideanSpace ℂ (Fin n)) := (piEquiv n).symm '' K m
    have hKD_cpt : IsCompact KD := (hK_cpt m).image (piEquiv n).symm.continuous
    have hKD_sub : KD ⊆ D := by
      rintro w ⟨z, hz, rfl⟩; exact hmap_symm (hK_sub m hz)
    have hcov_U : K m ⊆ ⋃ k, U_seq k := hU_seq_union.symm ▸ hK_sub m
    obtain ⟨s, hs⟩ := (hK_cpt m).elim_finite_subcover U_seq hU_seq_open hcov_U
    let N₁ : ℕ := s.sup id
    have hsub₁ : K m ⊆ U_seq N₁ := hs.trans <| iUnion₂_subset fun i hi ↦
      hU_seq_mono (Finset.le_sup (f := id) hi)
    obtain ⟨Mm, hMm_ev⟩ := hρ_bdd KD hKD_sub hKD_cpt
    obtain ⟨N₂, hN₂⟩ := Filter.eventually_atTop.1 hMm_ev
    refine ⟨max N₁ N₂, Mm, fun k hk ↦ ⟨hsub₁.trans (hU_seq_mono (le_of_max_le_left hk)),
      fun z hz ↦ hN₂ k (le_of_max_le_right hk) ((piEquiv n).symm z) ⟨z, hz, rfl⟩⟩⟩
  choose N Mρ hNM using hcover_ex
  have hu_bdd (m : ℕ) (k : ℕ) (hk : N m ≤ k) (a : FormIdxC n q) :
      MemLp (u_seq k a.1) 2 (μ.restrict (K m)) ∧
        ∫ z in K m, ‖u_seq k a.1 z‖ ^ 2 ∂μ ≤ Real.exp (Mρ m) * (2 * IB) := by
    have hK_meas : MeasurableSet (K m) := (hK_cpt m).isClosed.measurableSet
    have ⟨hK_Uk, hρ_le⟩ := hNM m k hk
    have hmeas : AEStronglyMeasurable (u_seq k a.1) (μ.restrict (K m)) :=
      ((hu_weak k).1 a.1 a.2).integrableOn_compact_subset hK_Uk (hK_cpt m)
        |>.aestronglyMeasurable
    have hsum_int : IntegrableOn (fun z ↦
        (∑ J ∈ powersetCard q (Finset.univ : Finset (Fin n)), ‖u_seq k J z‖ ^ 2) *
          Real.exp (-ρt_seq k z)) (K m) μ := (hu_int k).mono_set hK_Uk
    have hsq_int : IntegrableOn (fun z ↦ ‖u_seq k a.1 z‖ ^ 2) (K m) μ := by
      refine (hsum_int.const_mul (Real.exp (Mρ m))).mono' (hmeas.norm.pow 2) ?_
      refine (ae_restrict_iff' hK_meas).2 (.of_forall fun z hz ↦ ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      have hexp : 1 ≤ Real.exp (Mρ m) * Real.exp (-ρt_seq k z) := by
        rw [← Real.exp_add]; exact Real.one_le_exp (by linarith [hρ_le z hz])
      have hterm : ‖u_seq k a.1 z‖ ^ 2 ≤
          ∑ J ∈ powersetCard q (Finset.univ : Finset (Fin n)), ‖u_seq k J z‖ ^ 2 :=
        Finset.single_le_sum (f := fun J ↦ ‖u_seq k J z‖ ^ 2) (fun _ _ ↦ sq_nonneg _) a.2
      calc ‖u_seq k a.1 z‖ ^ 2
          = ‖u_seq k a.1 z‖ ^ 2 * 1 := (mul_one _).symm
        _ ≤ ‖u_seq k a.1 z‖ ^ 2 * (Real.exp (Mρ m) * Real.exp (-ρt_seq k z)) :=
            mul_le_mul_of_nonneg_left hexp (sq_nonneg _)
        _ = Real.exp (Mρ m) * (‖u_seq k a.1 z‖ ^ 2 * Real.exp (-ρt_seq k z)) := by ring
        _ ≤ Real.exp (Mρ m) *
              ((∑ J ∈ powersetCard q (Finset.univ : Finset (Fin n)), ‖u_seq k J z‖ ^ 2) *
                Real.exp (-ρt_seq k z)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hterm (Real.exp_nonneg _))
              (Real.exp_nonneg _)
    refine ⟨(memLp_two_iff_integrable_sq_norm hmeas).2 hsq_int, ?_⟩
    have hle1 : ∫ z in K m, ‖u_seq k a.1 z‖ ^ 2 ∂μ ≤
        Real.exp (Mρ m) * ∫ z in K m,
          (∑ J ∈ powersetCard q (Finset.univ : Finset (Fin n)), ‖u_seq k J z‖ ^ 2) *
            Real.exp (-ρt_seq k z) ∂μ := by
      rw [← integral_const_mul]
      refine setIntegral_mono_on hsq_int (hsum_int.const_mul _) hK_meas fun z hz ↦ ?_
      have hexp : 1 ≤ Real.exp (Mρ m) * Real.exp (-ρt_seq k z) := by
        rw [← Real.exp_add]; exact Real.one_le_exp (by linarith [hρ_le z hz])
      have hterm : ‖u_seq k a.1 z‖ ^ 2 ≤
          ∑ J ∈ powersetCard q (Finset.univ : Finset (Fin n)), ‖u_seq k J z‖ ^ 2 :=
        Finset.single_le_sum (f := fun J ↦ ‖u_seq k J z‖ ^ 2) (fun _ _ ↦ sq_nonneg _) a.2
      calc ‖u_seq k a.1 z‖ ^ 2
          = ‖u_seq k a.1 z‖ ^ 2 * 1 := (mul_one _).symm
        _ ≤ ‖u_seq k a.1 z‖ ^ 2 * (Real.exp (Mρ m) * Real.exp (-ρt_seq k z)) :=
            mul_le_mul_of_nonneg_left hexp (sq_nonneg _)
        _ = Real.exp (Mρ m) * (‖u_seq k a.1 z‖ ^ 2 * Real.exp (-ρt_seq k z)) := by ring
        _ ≤ Real.exp (Mρ m) *
              ((∑ J ∈ powersetCard q (Finset.univ : Finset (Fin n)), ‖u_seq k J z‖ ^ 2) *
                Real.exp (-ρt_seq k z)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hterm (Real.exp_nonneg _))
              (Real.exp_nonneg _)
    have hle2 : ∫ z in K m,
          (∑ J ∈ powersetCard q (Finset.univ : Finset (Fin n)), ‖u_seq k J z‖ ^ 2) *
            Real.exp (-ρt_seq k z) ∂μ ≤ 2 * IB :=
      (setIntegral_mono_set (hu_int k)
        (.of_forall fun z ↦
          mul_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Real.exp_nonneg _))
        (Eventually.of_forall hK_Uk)).trans (hu_est k)
    exact hle1.trans (mul_le_mul_of_nonneg_left hle2 (Real.exp_nonneg _))
  obtain ⟨u_lim, σ, hσ_mono, hu_loc, hu_mem, hweak_K, hweak_cpt⟩ :=
    exists_weak_l2_loc_subseq (μ := μ) hU hK_mono hK_cpt hK_sub hK_union hK_cov
      (u := fun k (a : FormIdxC n q) ↦ u_seq k a.1) (M := fun m ↦ Real.exp (Mρ m) * (2 * IB))
      (N := N) hu_bdd
  let u : Finset (Fin n) → (Fin n → ℂ) → ℂ :=
    fun J ↦ if h : J ∈ powersetCard q (Finset.univ : Finset (Fin n)) then u_lim ⟨J, h⟩ else 0
  have hU_sub_union : (⋃ k, U_seq (σ k)) = U := by
    refine subset_antisymm (iUnion_subset fun k ↦ hU_seq_union ▸ subset_iUnion U_seq (σ k)) ?_
    rw [← hU_seq_union]
    exact iUnion_subset fun k ↦
      (hU_seq_mono (hσ_mono.id_le k)).trans (subset_iUnion (fun j ↦ U_seq (σ j)) k)
  have hu_weak_lim : HasWeakDelBarFormOn μ U q u (liftDolbeaultForm v) := by
    refine hasWeakDelBarFormOn_of_weak_tendsto (U_seq := fun k ↦ U_seq (σ k))
      (fun k ↦ hU_seq_open (σ k)) (hU_seq_mono.comp hσ_mono.monotone) hU_sub_union
      (fun k ↦ hu_weak (σ k)) (fun J hJ ↦ by
        simp only [u, hJ, ↓reduceDIte]; exact hu_loc ⟨J, hJ⟩)
      (fun I hI ↦ locallyIntegrableOn_liftDolbeaultForm hD_open hv hI)
      (fun J hJ ψ hψ hψc hψs ↦ by
        simp only [u, hJ, ↓reduceDIte]
        exact hweak_cpt ⟨J, hJ⟩ ψ hψ hψc hψs)
  -- Egorov weak lower semicontinuity on each compact `K m` along `ρt_seq (σ k) → ρt`.
  have hKm_est (m : ℕ) :
      ∑ a : FormIdxC n q, ∫ z in K m, ‖u_lim a z‖ ^ 2 * Real.exp (-ρt z) ∂μ ≤ 2 * IB := by
    refine sum_integral_norm_sq_exp_neg_le_of_weak_tendsto_weight (hK_cpt m)
      (hρt_cont.mono (hK_sub m)) (ρ_seq := fun k ↦ ρt_seq (σ k)) ?_
      (fun z hz ↦ (hρ_lim ((piEquiv n).symm z) (hmap_symm (hK_sub m hz))).comp
        hσ_mono.tendsto_atTop)
      (hu_mem m) (Filter.eventually_atTop.2 ⟨N m, fun k hk a ↦
        (hu_bdd m (σ k) (hk.trans (hσ_mono.id_le k)) a).1⟩)
      (hweak_K m) (by positivity) ?_
    · refine Filter.eventually_atTop.2 ⟨N m, fun k hk ↦ ?_⟩
      have hK_Uk : K m ⊆ U_seq (σ k) := (hNM m (σ k) (hk.trans (hσ_mono.id_le k))).1
      have hmap_k : MapsTo (piEquiv n).symm (U_seq (σ k)) (D_seq (σ k)) := by
        rintro z ⟨w, hw, rfl⟩; simpa using hw
      exact ((hρ_seq (σ k)).1.continuousOn.comp
        (piEquiv n).symm.continuous.continuousOn hmap_k).mono hK_Uk
    · refine Filter.eventually_atTop.2 ⟨N m, fun k hk ↦ ?_⟩
      have hσk : N m ≤ σ k := hk.trans (hσ_mono.id_le k)
      have hK_Uk : K m ⊆ U_seq (σ k) := (hNM m (σ k) hσk).1
      have hK_meas : MeasurableSet (K m) := (hK_cpt m).isClosed.measurableSet
      have hρk_cont : ContinuousOn (ρt_seq (σ k)) (K m) := by
        have hmap_k : MapsTo (piEquiv n).symm (U_seq (σ k)) (D_seq (σ k)) := by
          rintro z ⟨w, hw, rfl⟩; simpa using hw
        exact ((hρ_seq (σ k)).1.continuousOn.comp
          (piEquiv n).symm.continuous.continuousOn hmap_k).mono hK_Uk
      have hint_a (a : FormIdxC n q) :
          IntegrableOn (fun z ↦ ‖u_seq (σ k) a.1 z‖ ^ 2 * Real.exp (-ρt_seq (σ k) z)) (K m) μ := by
        have hmem := (hu_bdd m (σ k) hσk a).1
        have hsq := (memLp_two_iff_integrable_sq_norm hmem.aestronglyMeasurable).1 hmem
        have hexp_c : ContinuousOn (fun z ↦ Real.exp (-ρt_seq (σ k) z)) (K m) :=
          Real.continuous_exp.comp_continuousOn hρk_cont.neg
        obtain ⟨Ce, hCe⟩ := (hK_cpt m).exists_bound_of_continuousOn hexp_c
        refine (hsq.const_mul (max Ce 0)).mono'
          ((hmem.aestronglyMeasurable.norm.pow 2).mul
            (hexp_c.aestronglyMeasurable hK_meas)) ?_
        refine (ae_restrict_iff' hK_meas).2 (.of_forall fun z hz ↦ ?_)
        rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (Real.exp_nonneg _)), mul_comm]
        exact mul_le_mul_of_nonneg_right
          ((Real.norm_of_nonneg (Real.exp_nonneg _) ▸ hCe z hz).trans (le_max_left _ _))
          (sq_nonneg _)
      calc ∑ a : FormIdxC n q, ∫ z in K m, ‖u_seq (σ k) a.1 z‖ ^ 2 * Real.exp (-ρt_seq (σ k) z) ∂μ
          = ∫ z in K m, ∑ a : FormIdxC n q,
              ‖u_seq (σ k) a.1 z‖ ^ 2 * Real.exp (-ρt_seq (σ k) z) ∂μ :=
            (integral_finsetSum Finset.univ fun a _ ↦ hint_a a).symm
        _ = ∫ z in K m, (∑ J ∈ powersetCard q (Finset.univ : Finset (Fin n)),
              ‖u_seq (σ k) J z‖ ^ 2) * Real.exp (-ρt_seq (σ k) z) ∂μ := by
            refine setIntegral_congr_fun hK_meas fun z _ ↦ ?_
            rw [← Finset.sum_mul, Finset.sum_coe_sort
              (powersetCard q (Finset.univ : Finset (Fin n)))
              (fun J ↦ ‖u_seq (σ k) J z‖ ^ 2)]
        _ ≤ ∫ z in U_seq (σ k), (∑ J ∈ powersetCard q (Finset.univ : Finset (Fin n)),
              ‖u_seq (σ k) J z‖ ^ 2) * Real.exp (-ρt_seq (σ k) z) ∂μ :=
            setIntegral_mono_set (hu_int (σ k))
              (.of_forall fun z ↦ mul_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
                (Real.exp_nonneg _))
              (Eventually.of_forall hK_Uk)
        _ ≤ 2 * IB := hu_est (σ k)
  obtain ⟨hint_lim, hest_lim⟩ :=
    integrableOn_and_integral_sum_norm_sq_exp_neg_le_of_compact_exhaustion hU hK_mono hK_cpt
      hK_sub hK_union hρt_cont hu_mem (by positivity) hKm_est
  have hsum_eq (z : Fin n → ℂ) :
      (∑ K₀ ∈ powersetCard q (Finset.univ : Finset (Fin n)), ‖u K₀ z‖ ^ 2) * Real.exp (-ρt z) =
        (∑ a : FormIdxC n q, ‖u_lim a z‖ ^ 2) * Real.exp (-ρt z) := by
    congr 1
    rw [← Finset.sum_attach (powersetCard q (Finset.univ : Finset (Fin n)))]
    exact Finset.sum_congr rfl fun a _ ↦ by simp only [u, a.2, ↓reduceDIte]
  refine ⟨u, hu_weak_lim, ?_, ?_⟩
  · exact hint_lim.congr (.of_forall fun z ↦ (hsum_eq z).symm)
  · rw [setIntegral_congr_fun hU.measurableSet fun z _ ↦ hsum_eq z]
    exact hest_lim

end Complex
