module

public import PaperLib.Probability.MarkovProcess.DirichletSPDEFoundation.MildMomentFactorization
public import PaperLib.Probability.MarkovProcess.PathLawFamily
public import PaperLib.Probability.MarkovProcess.WeightedErgodicity

import PaperLib.Probability.MarkovProcess.DirichletSPDEFoundation.DirichletHeatSemigroup
import PaperLib.Probability.MarkovProcess.DirichletSPDEFoundation.SingularMildKernel
import PaperLib.Probability.StochasticPartialDifferentialEquation.ConvolutionCompactness
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap

/-!
# Mild Semigroup Tightness and Markov Semigroup Construction

This module establishes uniform tightness of finite-horizon path laws for Burgers-type weak mild
solutions via spectral moment-factorization estimates and compact factorization operators, and
constructs the Markov transition semigroup induced by a Markov path-law family (and unique weak
mild solution laws).

## Main results

- `PaperLib.ProbabilityTheory.tight_pathLawOn_of_uniform_mildMoment`: uniform tightness of
  finite-horizon path laws for families of Burgers weak mild solutions under uniform linear-growth
  bounds on drifts and diffusions.
- `PaperLib.ProbabilityTheory.pathLawSemigroup`: transition kernel family associated with a
  path-law family `P_law : S → Measure C(ℝ≥0, S)`.
- `PaperLib.ProbabilityTheory.isMarkovSemigroup_of_marginalChapmanKolmogorov`: Markov semigroup
  property from probability, initial-value, measurability, and marginal Chapman-Kolmogorov axioms.
- `PaperLib.ProbabilityTheory.isMarkovSemigroup_of_uniqueMarginalFlow`: Markov semigroup
  constructed from a `IsMarkovPathLawFamily`.
- `PaperLib.ProbabilityTheory.isMarkovSemigroup_of_burgersWeakMildSolution_uniqueLaw`: Markov
  semigroup induced by a measurable family of Burgers weak mild solutions with unique path laws
  and shifted conditional laws.

## References

- G. Da Prato and J. Zabczyk, *Stochastic Equations in Infinite Dimensions*, 2nd ed., Cambridge
  University Press, 2014, Chapters 7 and 9, DOI `10.1017/CBO9781107295513`.
- M. Hairer and J. C. Mattingly, "Ergodicity of the 2D Navier-Stokes equations with degenerate
  stochastic forcing", *Annals of Mathematics* 164(3), 993-1032 (2006),
  DOI `10.4007/annals.2006.164.993`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped BigOperators ENNReal NNReal Topology

namespace PaperLib.ProbabilityTheory

universe u v

section UniformTightness

private lemma continuousOn_factorizationOp_to_continuousMap {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (b : HilbertBasis ℕ ℝ H) {ev : ℕ → ℝ}
    (hev : ∀ k, 0 ≤ ev k) (htend : Tendsto ev atTop atTop) {p η T : ℝ} (hp : 1 < p)
    (hη0 : 1 / p < η) (hη1 : η ≤ 1) (hT : 0 < T) {f : ℝ → H}
    (hf_m : AEStronglyMeasurable f (volume.restrict (Ioo 0 T)))
    (hf_lp : IntegrableOn (fun s ↦ ‖f s‖ ^ p) (Ioo 0 T) volume) :
    Continuous (fun t : Icc (0 : ℝ) T ↦ factorizationOp b ev hev η 0 f t.1) :=
  continuousOn_iff_continuous_domRestrict.mp
    (continuousOn_factorizationOp b hev htend hp hη0 hη1 hT le_rfl hf_m hf_lp)

private lemma continuousOn_burgersConvOp_to_continuousMap {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (b : HilbertBasis ℕ ℝ H) {ev : ℕ → ℝ}
    (hev : ∀ k, 0 ≤ ev k) (htend : Tendsto ev atTop atTop) {ϑ p T : ℝ} (hϑ : ϑ ∈ Ioo (0 : ℝ) 1)
    (hp : 1 / (1 - ϑ) < p) (hT : 0 < T) {f : ℝ → H}
    (hf_m : AEStronglyMeasurable f (volume.restrict (Ioo 0 T)))
    (hf_lp : IntegrableOn (fun s ↦ ‖f s‖ ^ p) (Ioo 0 T) volume) :
    Continuous (fun t : Icc (0 : ℝ) T ↦ burgersConvOp b ev hev ϑ 0 f t.1) :=
  continuousOn_iff_continuous_domRestrict.mp
    (continuousOn_burgersConvOp b hev htend hϑ hp hT le_rfl hf_m hf_lp)

private lemma measurable_pathMap_of_hilbertBasis {Ω H : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [MeasurableSpace H] [BorelSpace H]
    (b : HilbertBasis ℕ ℝ H) {ℱ : Filtration ℝ≥0 mΩ} {X : ℝ≥0 → Ω → H}
    (hX_adapt : StronglyAdapted ℱ X) (hX_cont : ∀ ω, Continuous (fun t : ℝ≥0 ↦ X t ω)) :
    Measurable (fun ω ↦ (⟨fun t ↦ X t ω, hX_cont ω⟩ : C(ℝ≥0, H))) := by
  have _ : SecondCountableTopology H := secondCountableTopology_of_hilbertBasis b
  refine (ContinuousMap.measurable_iff_eval_of_dense (D := (univ : Set ℝ≥0)) dense_univ).mpr ?_
  intro t _
  exact ((hX_adapt t).mono (ℱ.le t)).measurable

/-- **Uniform tightness of finite-horizon path laws for Burgers weak mild solutions**:
for any family of `IsBurgersWeakMildSolution`s `(X m)` on filtered spaces `(Ω m, ℱ m, P m)`
sharing a spectral embedding `hemb` and initial state `x₀` under uniform linear-growth bounds
`M_g` on drifts and basis-symmetric diffusions, the finite-horizon path laws `pathLawOn T (P m)
(X m)` are uniformly tight on `C(Icc 0 T, H)`. -/
theorem tight_pathLawOn_of_uniform_mildMoment {H : Type u} {H₀ : Type u}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [MeasurableSpace H] [BorelSpace H] [NormedAddCommGroup H₀] [NormedSpace ℝ H₀]
    {b : HilbertBasis ℕ ℝ H} {ev : ℕ → ℝ} {c η₀ M₀ : ℝ} {ι : H₀ →L[ℝ] H} {e₀ : ℕ → H₀}
    (hemb : IsSpectralEmbedding b ev c η₀ ι e₀ M₀)
    {ϑ M_g T : ℝ} (hϑ : ϑ ∈ Ioo (0 : ℝ) 1) (hM : 0 < M_g) (hT : 0 < T)
    {κ : Type*} {Ω : κ → Type v} {mΩ : ∀ m, MeasurableSpace (Ω m)}
    {ℱ : ∀ m, @Filtration (Ω m) ℝ≥0 _ (mΩ m)} {P : ∀ m, @Measure (Ω m) (mΩ m)}
    {β : ∀ m, ℕ → ℝ≥0 → Ω m → ℝ}
    {bDrift FDrift : κ → ℝ → H → H} {σ : κ → ℝ → H → (H₀ →L[ℝ] H)} (x₀ : H)
    {X : ∀ m, ℝ≥0 → Ω m → H}
    (hb_meas : ∀ m, Measurable (Function.uncurry (bDrift m)))
    (hF_meas : ∀ m, Measurable (Function.uncurry (FDrift m)))
    (hσ_meas : ∀ m (j : ℕ), Measurable (fun q : ℝ × H ↦ σ m q.1 q.2 (e₀ j)))
    (hb_lg : ∀ m, HasLinearGrowth M_g (bDrift m))
    (hF_lg : ∀ m, HasLinearGrowth M_g (FDrift m))
    (hσ_lg : ∀ m, HasLinearGrowth M_g (σ m))
    (hσ_symm : ∀ m, ∀ t > 0, ∀ x : H, IsSymmetricOnBasis b e₀ (σ m t x))
    (hX_sol : ∀ m, @IsBurgersWeakMildSolution (Ω m) H H₀ (mΩ m) _ _ _ _ _
      (ℱ m) (P m) (β m) b ev (isSpectralEmbedding_iff.mp hemb).1.nonneg_at
      e₀ ϑ (bDrift m) (FDrift m) (σ m) x₀ (X m))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ K : Set C(Icc (0 : ℝ) T, H), IsCompact K ∧
      ∀ m : κ, 1 - ε ≤ (@pathLawOn H _ (Ω m) (mΩ m) T (P m) (X m)
        (isBurgersWeakMildSolution_iff.mp (hX_sol m)).2.2.1).real K := by
  have hgap := (isSpectralEmbedding_iff.mp hemb).1
  have hev := hgap.nonneg_at
  have htend := hgap.tendsto_atTop
  let p : ℝ := max (2 / η₀) (1 / (1 - ϑ)) + 1
  have hp : max (2 / η₀) (1 / (1 - ϑ)) < p := by dsimp [p]; linarith
  have hp_burg : 1 / (1 - ϑ) < p := lt_of_le_of_lt (le_max_right _ _) hp
  have hp1 : 1 < p :=
    ((one_lt_div (sub_pos.mpr hϑ.2)).mpr (by linarith [hϑ.1])).trans hp_burg
  obtain ⟨C_mom, hC_mom, η, hη_mem, hfac⟩ :=
    mildSolution_moment_factorization_of_isSpectralEmbedding hemb hϑ hM hT hp
  have hη_le1 : η ≤ 1 :=
    hη_mem.2.le.trans (by linarith [(hasSpectralSummabilityGap_iff _ _ _ |>.mp hgap).2.2.1])
  let R : ℝ := 3 * C_mom * (1 + ‖x₀‖ ^ p) / ε
  have hR_pos : 0 < R := by positivity
  let K₁ : Set C(Icc (0 : ℝ) T, H) := closure {γ : C(Icc (0 : ℝ) T, H) | ∃ f : ℝ → H,
    AEStronglyMeasurable f (volume.restrict (Ioo 0 T)) ∧
    IntegrableOn (fun s ↦ ‖f s‖ ^ p) (Ioo 0 T) volume ∧
    ∫ s in Ioo (0 : ℝ) T, ‖f s‖ ^ p ≤ R ∧
    ∀ t : Icc (0 : ℝ) T, γ t = factorizationOp b ev hev 1 0 f t.1}
  let K₂ : Set C(Icc (0 : ℝ) T, H) := closure {γ : C(Icc (0 : ℝ) T, H) | ∃ f : ℝ → H,
    AEStronglyMeasurable f (volume.restrict (Ioo 0 T)) ∧
    IntegrableOn (fun s ↦ ‖f s‖ ^ p) (Ioo 0 T) volume ∧
    ∫ s in Ioo (0 : ℝ) T, ‖f s‖ ^ p ≤ R ∧
    ∀ t : Icc (0 : ℝ) T, γ t = factorizationOp b ev hev η 0 f t.1}
  let K₃ : Set C(Icc (0 : ℝ) T, H) := closure {γ : C(Icc (0 : ℝ) T, H) | ∃ f : ℝ → H,
    AEStronglyMeasurable f (volume.restrict (Ioo 0 T)) ∧
    IntegrableOn (fun s ↦ ‖f s‖ ^ p) (Ioo 0 T) volume ∧
    ∫ s in Ioo (0 : ℝ) T, ‖f s‖ ^ p ≤ R ∧
    ∀ t : Icc (0 : ℝ) T, γ t = burgersConvOp b ev hev ϑ 0 f t.1}
  have hK₁ : IsCompact K₁ := isCompact_closure_image_factorizationOp b hev htend
    hp1 (by rw [one_div]; exact inv_lt_one_of_one_lt₀ hp1) le_rfl hT le_rfl hR_pos
  have hK₂ : IsCompact K₂ := isCompact_closure_image_factorizationOp b hev htend
    hp1 hη_mem.1 hη_le1 hT le_rfl hR_pos
  have hK₃ : IsCompact K₃ :=
    isCompact_closure_image_burgersConvOp b hev htend hϑ hp_burg hT le_rfl hR_pos
  let γ₀ : C(Icc (0 : ℝ) T, H) :=
    ⟨fun t ↦ b.spectralSemigroupOp ev hev t.1 x₀,
      ((continuous_spectralSemigroupOp_joint b ev hev).comp
        (continuous_subtype_val.prodMk continuous_const))⟩
  let Φ : C(Icc (0 : ℝ) T, H) × C(Icc (0 : ℝ) T, H) × C(Icc (0 : ℝ) T, H) →
      C(Icc (0 : ℝ) T, H) :=
    fun q ↦ γ₀ + q.1 + (Real.sin (η * Real.pi) / Real.pi) • q.2.1 + q.2.2
  have hΦ_cont : Continuous Φ := by fun_prop
  refine ⟨Φ '' (K₁ ×ˢ K₂ ×ˢ K₃), (hK₁.prod (hK₂.prod hK₃)).image hΦ_cont, fun m ↦ ?_⟩
  let _ := mΩ m
  have hsol_m := hX_sol m
  have hiff := isBurgersWeakMildSolution_iff.mp hsol_m
  have _ : IsProbabilityMeasure (P m) := hiff.1.isProbabilityMeasure
  have hK_meas : MeasurableSet (Φ '' (K₁ ×ˢ K₂ ×ˢ K₃)) :=
    ((hK₁.prod (hK₂.prod hK₃)).image hΦ_cont).isClosed.measurableSet
  let f_path : Ω m → C(Icc (0 : ℝ) T, H) := fun ω ↦
    pathRestrict T ⟨fun t ↦ X m t ω, hiff.2.2.1 ω⟩
  have hf_path_meas : Measurable f_path :=
    (measurable_pathRestrict T).comp
      (measurable_pathMap_of_hilbertBasis b hiff.2.1 hiff.2.2.1)
  have hlaw_eq : pathLawOn T (P m) (X m) hiff.2.2.1 = (P m).map f_path := by
    rw [pathLawOn_def, pathLaw_def,
      Measure.map_map (measurable_pathRestrict T)
        (measurable_pathMap_of_hilbertBasis b hiff.2.1 hiff.2.2.1)]
    rfl
  obtain ⟨_, Y, hIb_int, hIF_int, hIY_int, hIb_le, hIF_le, hIY_le, hae_ω⟩ :=
    hfac (hb_meas m) (hF_meas m) (hσ_meas m) (hb_lg m) (hF_lg m) (hσ_lg m) (hσ_symm m) hsol_m
  have hmarkov : ∀ {g : Ω m → ℝ}, (0 ≤ᵐ[P m] g) → Integrable g (P m) →
      ∫ ω, g ω ∂(P m) ≤ C_mom * (1 + ‖x₀‖ ^ p) →
      (P m).real {ω | R < g ω} ≤ ε / 3 := fun {g} hg0 hg_int hg_le ↦ by
    have h1 := mul_meas_ge_le_integral_of_nonneg hg0 hg_int R
    have h2 : (P m).real {ω | R < g ω} ≤ (P m).real {ω | R ≤ g ω} :=
      measureReal_mono fun _ hx ↦ le_of_lt (mem_ofPred_eq ▸ hx)
    have h3 : (P m).real {ω | R ≤ g ω} ≤ C_mom * (1 + ‖x₀‖ ^ p) / R :=
      (le_div_iff₀' hR_pos).mpr (h1.trans hg_le)
    have hR_val : C_mom * (1 + ‖x₀‖ ^ p) / R = ε / 3 := by
      dsimp [R]; field_simp [hC_mom.ne', hε.ne']
    exact (h2.trans h3).trans_eq hR_val
  let E₁ : Set (Ω m) := {ω | R < ∫ s in Ioo (0 : ℝ) T, ‖bDrift m s (X m s.toNNReal ω)‖ ^ p}
  let E₂ : Set (Ω m) := {ω | R < ∫ s in Ioo (0 : ℝ) T, ‖Y s.toNNReal ω‖ ^ p}
  let E₃ : Set (Ω m) := {ω | R < ∫ s in Ioo (0 : ℝ) T, ‖FDrift m s (X m s.toNNReal ω)‖ ^ p}
  let N : Set (Ω m) := {ω | ¬ (AEStronglyMeasurable (fun s ↦ bDrift m s (X m s.toNNReal ω))
        (volume.restrict (Ioo 0 T)) ∧
      IntegrableOn (fun s ↦ ‖bDrift m s (X m s.toNNReal ω)‖ ^ p) (Ioo 0 T) volume ∧
      AEStronglyMeasurable (fun s ↦ FDrift m s (X m s.toNNReal ω))
        (volume.restrict (Ioo 0 T)) ∧
      IntegrableOn (fun s ↦ ‖FDrift m s (X m s.toNNReal ω)‖ ^ p) (Ioo 0 T) volume ∧
      AEStronglyMeasurable (fun s ↦ Y s.toNNReal ω) (volume.restrict (Ioo 0 T)) ∧
      IntegrableOn (fun s ↦ ‖Y s.toNNReal ω‖ ^ p) (Ioo 0 T) volume ∧
      ∀ t ∈ Icc (0 : ℝ) T, X m t.toNNReal ω = b.spectralSemigroupOp ev hev t x₀ +
        factorizationOp b ev hev 1 0 (fun s ↦ bDrift m s (X m s.toNNReal ω)) t +
        (Real.sin (η * Real.pi) / Real.pi) •
          factorizationOp b ev hev η 0 (fun s ↦ Y s.toNNReal ω) t +
        burgersConvOp b ev hev ϑ 0 (fun s ↦ FDrift m s (X m s.toNNReal ω)) t)}
  have hN_zero : (P m).real N = 0 := by
    rw [Measure.real_def, ae_iff.mp hae_ω, ENNReal.toReal_zero]
  have hE₁_le : (P m).real E₁ ≤ ε / 3 := hmarkov
    (Eventually.of_forall fun ω ↦ setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ by positivity)
    hIb_int hIb_le
  have hE₂_le : (P m).real E₂ ≤ ε / 3 := hmarkov
    (Eventually.of_forall fun ω ↦ setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ by positivity)
    hIY_int hIY_le
  have hE₃_le : (P m).real E₃ ≤ ε / 3 := hmarkov
    (Eventually.of_forall fun ω ↦ setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ by positivity)
    hIF_int hIF_le
  have hsub : f_path ⁻¹' (Φ '' (K₁ ×ˢ K₂ ×ˢ K₃))ᶜ ⊆ E₁ ∪ E₂ ∪ E₃ ∪ N := by
    intro ω hω
    by_contra hnot
    simp only [mem_union, not_or] at hnot
    rcases hnot with ⟨⟨⟨h1, h2⟩, h3⟩, hNω⟩
    simp only [not_not, mem_ofPred_eq, E₁, E₂, E₃, N] at h1 h2 h3 hNω
    have h1_le : ∫ s in Ioo (0 : ℝ) T, ‖bDrift m s (X m s.toNNReal ω)‖ ^ p ≤ R := not_lt.mp h1
    have h2_le : ∫ s in Ioo (0 : ℝ) T, ‖Y s.toNNReal ω‖ ^ p ≤ R := not_lt.mp h2
    have h3_le : ∫ s in Ioo (0 : ℝ) T, ‖FDrift m s (X m s.toNNReal ω)‖ ^ p ≤ R := not_lt.mp h3
    rcases hNω with ⟨hb_sm, hb_lp, hF_sm, hF_lp, hY_sm, hY_lp, heq_X⟩
    let γ₁ : C(Icc (0 : ℝ) T, H) :=
      ⟨fun t ↦ factorizationOp b ev hev 1 0 (fun s ↦ bDrift m s (X m s.toNNReal ω)) t.1,
        continuousOn_factorizationOp_to_continuousMap b hev htend hp1
          (by rw [one_div]; exact inv_lt_one_of_one_lt₀ hp1) le_rfl hT hb_sm hb_lp⟩
    let γ₂ : C(Icc (0 : ℝ) T, H) :=
      ⟨fun t ↦ factorizationOp b ev hev η 0 (fun s ↦ Y s.toNNReal ω) t.1,
        continuousOn_factorizationOp_to_continuousMap b hev htend hp1
          hη_mem.1 hη_le1 hT hY_sm hY_lp⟩
    let γ₃ : C(Icc (0 : ℝ) T, H) :=
      ⟨fun t ↦ burgersConvOp b ev hev ϑ 0 (fun s ↦ FDrift m s (X m s.toNNReal ω)) t.1,
        continuousOn_burgersConvOp_to_continuousMap b hev htend hϑ hp_burg hT hF_sm hF_lp⟩
    have hγ₁ : γ₁ ∈ K₁ := subset_closure ⟨_, hb_sm, hb_lp, h1_le, fun _ ↦ rfl⟩
    have hγ₂ : γ₂ ∈ K₂ := subset_closure ⟨_, hY_sm, hY_lp, h2_le, fun _ ↦ rfl⟩
    have hγ₃ : γ₃ ∈ K₃ := subset_closure ⟨_, hF_sm, hF_lp, h3_le, fun _ ↦ rfl⟩
    have hpath_eq : f_path ω = Φ (γ₁, γ₂, γ₃) := by
      ext t
      have ht_eq := heq_X t.1 t.2
      change (pathRestrict T ⟨fun s ↦ X m s ω, hiff.2.2.1 ω⟩) t = _
      rw [pathRestrict_apply]
      exact ht_eq
    exact hω (hpath_eq ▸ mem_image_of_mem Φ ⟨hγ₁, hγ₂, hγ₃⟩)
  have hcompl_le : (P m).real (f_path ⁻¹' (Φ '' (K₁ ×ˢ K₂ ×ˢ K₃))ᶜ) ≤ ε :=
    (measureReal_mono hsub).trans
      ((measureReal_union_le _ _).trans
        ((add_le_add ((measureReal_union_le _ _).trans
          (add_le_add (measureReal_union_le _ _) le_rfl)) le_rfl).trans
          (by linarith)))
  rw [hlaw_eq, Measure.real_def, Measure.map_apply hf_path_meas hK_meas]
  have hprob_set : (P m) (f_path ⁻¹' (Φ '' (K₁ ×ˢ K₂ ×ˢ K₃))) =
      1 - (P m) (f_path ⁻¹' (Φ '' (K₁ ×ˢ K₂ ×ˢ K₃))ᶜ) := by
    have h1 := prob_compl_eq_one_sub (μ := P m) (hf_path_meas hK_meas).compl
    rwa [compl_compl, ← preimage_compl] at h1
  have hle1 : (P m) (f_path ⁻¹' (Φ '' (K₁ ×ˢ K₂ ×ˢ K₃))ᶜ) ≤ 1 := prob_le_one
  rw [hprob_set, ENNReal.toReal_sub_of_le hle1 ENNReal.one_ne_top, ENNReal.toReal_one]
  change 1 - ε ≤ 1 - (P m).real (f_path ⁻¹' (Φ '' (K₁ ×ˢ K₂ ×ˢ K₃))ᶜ)
  linarith

end UniformTightness

section MarkovSemigroupConstruction

/-- **Transition kernel family induced by a path-law family**: for `t ≥ 0` and measurable evaluation
pushforward `x ↦ (P_law x).map (fun γ ↦ γ t.toNNReal)`, evaluates the time-`t` marginal kernel;
for `t < 0` (or non-measurable pushforward), returns `Kernel.id`. -/
@[expose] def pathLawSemigroup {S : Type*} [TopologicalSpace S] [MeasurableSpace S]
    (P_law : S → Measure C(ℝ≥0, S)) (t : ℝ) : Kernel S S :=
  @dite (Kernel S S)
    (0 ≤ t ∧ Measurable (fun x ↦ (P_law x).map (fun γ : C(ℝ≥0, S) ↦ γ t.toNNReal)))
    (Classical.propDecidable _)
    (fun h ↦ ⟨fun x ↦ (P_law x).map (fun γ ↦ γ t.toNNReal), h.2⟩)
    (fun _ ↦ Kernel.id)

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.pathLawSemigroup`. -/
theorem pathLawSemigroup_def {S : Type*} [TopologicalSpace S] [MeasurableSpace S]
    (P_law : S → Measure C(ℝ≥0, S)) (t : ℝ) :
    pathLawSemigroup P_law t =
      @dite (Kernel S S)
        (0 ≤ t ∧ Measurable (fun x ↦ (P_law x).map (fun γ : C(ℝ≥0, S) ↦ γ t.toNNReal)))
        (Classical.propDecidable _)
        (fun h ↦ ⟨fun x ↦ (P_law x).map (fun γ ↦ γ t.toNNReal), h.2⟩)
        (fun _ ↦ Kernel.id) := rfl

/-- Pointwise marginal evaluation of `PaperLib.ProbabilityTheory.pathLawSemigroup` for `t ≥ 0`
on a Borel state space when `P_law` is measurable. -/
theorem pathLawSemigroup_apply {S : Type*} [TopologicalSpace S] [MeasurableSpace S] [BorelSpace S]
    {P_law : S → Measure C(ℝ≥0, S)} (hP_meas : Measurable P_law) {t : ℝ} (ht : 0 ≤ t) (x : S) :
    pathLawSemigroup P_law t x = (P_law x).map (fun γ : C(ℝ≥0, S) ↦ γ t.toNNReal) := by
  have hm : Measurable (fun x ↦ (P_law x).map (fun γ : C(ℝ≥0, S) ↦ γ t.toNNReal)) :=
    (Measure.measurable_map _
      (continuous_eval_const (F := C(ℝ≥0, S)) t.toNNReal).measurable).comp hP_meas
  rw [pathLawSemigroup_def, dite_eq_left ⟨ht, hm⟩]; rfl

/-- Evaluation of `PaperLib.ProbabilityTheory.pathLawSemigroup` at `NNReal` times. -/
@[simp, grind =]
theorem pathLawSemigroup_apply_nnreal {S : Type*} [TopologicalSpace S] [MeasurableSpace S]
    [BorelSpace S] {P_law : S → Measure C(ℝ≥0, S)} (hP_meas : Measurable P_law) (t : ℝ≥0)
    (x : S) :
    pathLawSemigroup P_law (t : ℝ) x = (P_law x).map (fun γ : C(ℝ≥0, S) ↦ γ t) := by
  rw [pathLawSemigroup_apply hP_meas t.coe_nonneg x, Real.toNNReal_coe]

/-- For negative times `t < 0`, `PaperLib.ProbabilityTheory.pathLawSemigroup` reduces to
`Kernel.id`. -/
theorem pathLawSemigroup_of_lt_zero {S : Type*} [TopologicalSpace S] [MeasurableSpace S]
    (P_law : S → Measure C(ℝ≥0, S)) {t : ℝ} (ht : t < 0) :
    pathLawSemigroup P_law t = Kernel.id := by
  rw [pathLawSemigroup_def, dite_eq_right (fun h ↦ ht.not_ge h.1)]

private lemma isProbabilityMeasure_map_eval {S : Type*} [TopologicalSpace S] [MeasurableSpace S]
    [BorelSpace S] {μ : Measure C(ℝ≥0, S)} [IsProbabilityMeasure μ] (t : ℝ≥0) :
    IsProbabilityMeasure (μ.map (fun γ : C(ℝ≥0, S) ↦ γ t)) :=
  ⟨by rw [Measure.map_apply (continuous_eval_const (F := C(ℝ≥0, S)) t).measurable
    MeasurableSet.univ, preimage_univ, measure_univ]⟩

/-- **Markov semigroup from marginal Chapman-Kolmogorov flow**: given a measurable family of
probability measures `P_law : S → Measure C(ℝ≥0, S)` concentrated on paths starting at `x` and
satisfying one-step marginal Chapman-Kolmogorov disintegration at all `s, t : ℝ≥0`, the induced
kernel family `pathLawSemigroup P_law` is an `IsMarkovSemigroup`. -/
theorem isMarkovSemigroup_of_marginalChapmanKolmogorov {S : Type*}
    [TopologicalSpace S] [MeasurableSpace S] [BorelSpace S]
    {P_law : S → Measure C(ℝ≥0, S)}
    (hprob : ∀ x : S, IsProbabilityMeasure (P_law x))
    (hzero : ∀ x : S, ∀ᵐ γ ∂P_law x, γ 0 = x)
    (hmeas : Measurable P_law)
    (hck : ∀ (s t : ℝ≥0) (x : S) (A : Set S), MeasurableSet A →
      (P_law x).map (fun γ ↦ γ (s + t)) A =
        ∫⁻ γ, (P_law (γ s)).map (fun γ' ↦ γ' t) A ∂P_law x) :
    IsMarkovSemigroup (pathLawSemigroup P_law) := by
  rw [isMarkovSemigroup_iff]
  refine ⟨fun t ht ↦ ⟨fun x ↦ ?_⟩, ?_, fun s hs t ht ↦ ?_⟩
  · rw [pathLawSemigroup_apply hmeas ht x]
    have _ := hprob x
    exact isProbabilityMeasure_map_eval t.toNNReal
  · ext x A hA
    rw [pathLawSemigroup_apply hmeas le_rfl x, Real.toNNReal_zero, Kernel.id_apply]
    have hmap : (P_law x).map (fun γ : C(ℝ≥0, S) ↦ γ 0) =
        (P_law x).map (fun _ : C(ℝ≥0, S) ↦ x) :=
      Measure.map_congr (hzero x)
    have _ := hprob x
    rw [hmap, Measure.map_const, measure_univ, one_smul]
  · ext x A hA
    rw [pathLawSemigroup_apply hmeas (add_nonneg hs ht) x,
      Real.toNNReal_add hs ht, Kernel.comp_apply,
      Measure.bind_apply hA (pathLawSemigroup P_law t).measurable.aemeasurable]
    have hmeas_eval : Measurable (fun γ : C(ℝ≥0, S) ↦ γ s.toNNReal) :=
      (continuous_eval_const (F := C(ℝ≥0, S)) s.toNNReal).measurable
    have hmeas_fn : Measurable (fun y : S ↦ pathLawSemigroup P_law t y A) :=
      Kernel.measurable_coe (pathLawSemigroup P_law t) hA
    rw [pathLawSemigroup_apply hmeas hs x,
      lintegral_map hmeas_fn hmeas_eval]
    refine (hck s.toNNReal t.toNNReal x A hA).trans ?_
    refine lintegral_congr_ae (Eventually.of_forall fun γ ↦ ?_)
    dsimp only
    rw [pathLawSemigroup_apply hmeas ht (γ s.toNNReal)]

/-- **Markov semigroup from a `IsMarkovPathLawFamily`**: any `IsMarkovPathLawFamily P_law` on a
Borel topological state space `S` induces a continuous-time Markov transition semigroup
`pathLawSemigroup P_law` whose marginal at time `t : ℝ≥0` equals `(P_law x).map (· t)`. -/
theorem isMarkovSemigroup_of_uniqueMarginalFlow {S : Type*}
    [TopologicalSpace S] [MeasurableSpace S] [BorelSpace S]
    {P_law : S → Measure C(ℝ≥0, S)} (hP : IsMarkovPathLawFamily P_law) :
    IsMarkovSemigroup (pathLawSemigroup P_law) ∧
      ∀ (t : ℝ≥0) (x : S), pathLawSemigroup P_law (t : ℝ) x = (P_law x).map (fun γ ↦ γ t) := by
  refine ⟨isMarkovSemigroup_of_marginalChapmanKolmogorov hP.isProbabilityMeasure
    hP.ae_eval_zero_eq hP.measurable fun s t x A hA ↦ ?_,
    fun t x ↦ pathLawSemigroup_apply_nnreal hP.measurable t x⟩
  have _ := hP.isProbabilityMeasure x
  let G : C(ℝ≥0, S) → ℝ := fun _ ↦ 1
  let H_fn : C(ℝ≥0, S) → ℝ := fun γ ↦ A.indicator (fun _ ↦ (1 : ℝ)) (γ t)
  have hG_m : Measurable G := measurable_const
  have hH_m : Measurable H_fn :=
    (measurable_const.indicator hA).comp (continuous_eval_const (F := C(ℝ≥0, S)) t).measurable
  have hH_bd : ∀ γ, |H_fn γ| ≤ 1 := fun γ ↦ by
    dsimp [H_fn]; by_cases h : γ t ∈ A <;> simp [h]
  have hmark := hP.markov_integral (M₁ := 1) (M₂ := 1) s x hG_m hH_m (fun _ ↦ by norm_num) hH_bd
  simp only [G, one_mul] at hmark
  have hLHS : ∫ γ, H_fn (pathShift s γ) ∂P_law x =
      ((P_law x).map (fun γ ↦ γ (s + t)) A).toReal := by
    have heq : (fun γ : C(ℝ≥0, S) ↦ H_fn (pathShift s γ)) =
        fun γ ↦ A.indicator (fun _ ↦ (1 : ℝ)) (γ (t + s)) := by
      ext γ; simp [H_fn, pathShift_apply]
    have hme := (continuous_eval_const (F := C(ℝ≥0, S)) (s + t)).measurable
    rw [heq, add_comm t s]
    rw [Measure.map_apply hme hA]
    exact integral_indicator_one (μ := P_law x) (hme hA)
  have hRHS : ∫ γ, (∫ γ', H_fn γ' ∂P_law (γ s)) ∂P_law x =
      (∫⁻ γ, (P_law (γ s)).map (fun γ' ↦ γ' t) A ∂P_law x).toReal := by
    have hinner : ∀ y : S, ∫ γ', H_fn γ' ∂P_law y =
        ((P_law y).map (fun γ' ↦ γ' t) A).toReal := fun y ↦ by
      have _ := hP.isProbabilityMeasure y
      have hmt := (continuous_eval_const (F := C(ℝ≥0, S)) t).measurable
      rw [Measure.map_apply hmt hA]
      exact integral_indicator_one (μ := P_law y) (hmt hA)
    have hmeas_enn : Measurable (fun γ : C(ℝ≥0, S) ↦ (P_law (γ s)).map (fun γ' ↦ γ' t) A) :=
      (Measure.measurable_coe hA).comp
        (((Measure.measurable_map _
          (continuous_eval_const (F := C(ℝ≥0, S)) t).measurable).comp hP.measurable).comp
          (continuous_eval_const (F := C(ℝ≥0, S)) s).measurable)
    have hle1 : ∀ᵐ γ ∂P_law x, (P_law (γ s)).map (fun γ' ↦ γ' t) A ≤ 1 :=
      Eventually.of_forall fun γ ↦ by
        have _ := hP.isProbabilityMeasure (γ s)
        have _ : IsProbabilityMeasure ((P_law (γ s)).map (fun γ' : C(ℝ≥0, S) ↦ γ' t)) :=
          isProbabilityMeasure_map_eval t
        exact prob_le_one
    have hlt_top : ∀ᵐ γ ∂P_law x, (P_law (γ s)).map (fun γ' ↦ γ' t) A < ⊤ :=
      hle1.mono fun γ h ↦ lt_of_le_of_lt h ENNReal.one_lt_top
    simp_rw [hinner]
    rw [integral_toReal hmeas_enn.aemeasurable hlt_top]
  have htoReal_eq : ((P_law x).map (fun γ ↦ γ (s + t)) A).toReal =
      (∫⁻ γ, (P_law (γ s)).map (fun γ' ↦ γ' t) A ∂P_law x).toReal :=
    hLHS.symm.trans (hmark.trans hRHS)
  have hlhs_nt : (P_law x).map (fun γ ↦ γ (s + t)) A ≠ ⊤ := measure_ne_top _ _
  have hrhs_nt : (∫⁻ γ, (P_law (γ s)).map (fun γ' ↦ γ' t) A ∂P_law x) ≠ ⊤ := by
    have hle : ∫⁻ γ, (P_law (γ s)).map (fun γ' ↦ γ' t) A ∂P_law x ≤
        ∫⁻ _ : C(ℝ≥0, S), 1 ∂P_law x :=
      lintegral_mono fun γ ↦ by
        have _ := hP.isProbabilityMeasure (γ s)
        have _ : IsProbabilityMeasure ((P_law (γ s)).map (fun γ' : C(ℝ≥0, S) ↦ γ' t)) :=
          isProbabilityMeasure_map_eval t
        exact prob_le_one
    exact ne_top_of_le_ne_top (by simp) hle
  exact (ENNReal.toReal_eq_toReal_iff' hlhs_nt hrhs_nt).mp htoReal_eq

/-- **Markov semigroup induced by Burgers weak mild solutions with unique path laws**: given a
measurable family of Burgers weak mild solutions `(X x₀)` indexed by `x₀ : H` satisfying path-law
uniqueness and deterministic-time shifted conditional disintegration, the induced path-law family
is Markov, `pathLawSemigroup P_law` is an `IsMarkovSemigroup`, and any solution `X'` starting at
`x₀` has time-`t` marginal `(P').map (X' t) = pathLawSemigroup P_law (t : ℝ) x₀`. -/
theorem isMarkovSemigroup_of_burgersWeakMildSolution_uniqueLaw
    {H : Type u} {H₀ : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [MeasurableSpace H] [BorelSpace H] [NormedAddCommGroup H₀] [NormedSpace ℝ H₀]
    {b : HilbertBasis ℕ ℝ H} {ev : ℕ → ℝ} (hev : ∀ k, 0 ≤ ev k) (e₀ : ℕ → H₀) {ϑ : ℝ}
    {bDrift FDrift : ℝ → H → H} {σ : ℝ → H → (H₀ →L[ℝ] H)}
    {Ω : H → Type v} {mΩ : ∀ x₀, MeasurableSpace (Ω x₀)}
    {ℱ : ∀ x₀, @Filtration (Ω x₀) ℝ≥0 _ (mΩ x₀)} {P : ∀ x₀, @Measure (Ω x₀) (mΩ x₀)}
    {β : ∀ x₀, ℕ → ℝ≥0 → Ω x₀ → ℝ} {X : ∀ x₀, ℝ≥0 → Ω x₀ → H}
    (hsol : ∀ x₀ : H, @IsBurgersWeakMildSolution (Ω x₀) H H₀ (mΩ x₀) _ _ _ _ _
      (ℱ x₀) (P x₀) (β x₀) b ev hev e₀ ϑ bDrift FDrift σ x₀ (X x₀))
    (hP_meas : Measurable (fun x₀ : H ↦
      @pathLaw H _ (Ω x₀) (mΩ x₀) (P x₀) (X x₀) (isBurgersWeakMildSolution_iff.mp (hsol x₀)).2.2.1))
    (huniq : ∀ {x₀ : H} {Ω' : Type v} {mΩ' : MeasurableSpace Ω'}
      {ℱ' : @Filtration Ω' ℝ≥0 _ mΩ'} {P' : @Measure Ω' mΩ'} {β' : ℕ → ℝ≥0 → Ω' → ℝ}
      {X' : ℝ≥0 → Ω' → H}
      (hX' : @IsBurgersWeakMildSolution Ω' H H₀ mΩ' _ _ _ _ _
        ℱ' P' β' b ev hev e₀ ϑ bDrift FDrift σ x₀ X'),
      @HasSamePathLaw H _ Ω' (Ω x₀) mΩ' (mΩ x₀) P' X' (isBurgersWeakMildSolution_iff.mp hX').2.2.1
        (P x₀) (X x₀) (isBurgersWeakMildSolution_iff.mp (hsol x₀)).2.2.1)
    (h_cond : ∀ (s : ℝ≥0) (x₀ : H), ∃ (Q : Ω x₀ → @Measure (Ω x₀) (mΩ x₀))
      (ℱ' : Ω x₀ → @Filtration (Ω x₀) ℝ≥0 _ (mΩ x₀)) (β' : Ω x₀ → ℕ → ℝ≥0 → Ω x₀ → ℝ),
      (∀ᵐ ω ∂(P x₀), @IsBurgersWeakMildSolution (Ω x₀) H H₀ (mΩ x₀) _ _ _ _ _
        (ℱ' ω) (Q ω) (β' ω) b ev hev e₀ ϑ bDrift FDrift σ
        (X x₀ s ω) (fun t ω' ↦ X x₀ (t + s) ω')) ∧
      (∀ (G_pre H_post : Ω x₀ → ℝ) (M₁ M₂ : ℝ),
        StronglyMeasurable[ℱ x₀ s] G_pre → @Measurable (Ω x₀) ℝ (mΩ x₀) _ H_post →
        (∀ ω, |G_pre ω| ≤ M₁) → (∀ ω', |H_post ω'| ≤ M₂) →
        @MeasureTheory.integral (Ω x₀) ℝ _ _ (mΩ x₀) (P x₀) (fun ω ↦ G_pre ω * H_post ω) =
          @MeasureTheory.integral (Ω x₀) ℝ _ _ (mΩ x₀) (P x₀)
            (fun ω ↦ G_pre ω * @MeasureTheory.integral (Ω x₀) ℝ _ _ (mΩ x₀) (Q ω) H_post))) :
    let P_law : H → Measure C(ℝ≥0, H) := fun x₀ ↦
      @pathLaw H _ (Ω x₀) (mΩ x₀) (P x₀) (X x₀) (isBurgersWeakMildSolution_iff.mp (hsol x₀)).2.2.1
    IsMarkovPathLawFamily P_law ∧
      IsMarkovSemigroup (pathLawSemigroup P_law) ∧
      (∀ {x₀ : H} {Ω' : Type v} {mΩ' : MeasurableSpace Ω'}
        {ℱ' : @Filtration Ω' ℝ≥0 _ mΩ'} {P' : @Measure Ω' mΩ'} {β' : ℕ → ℝ≥0 → Ω' → ℝ}
        {X' : ℝ≥0 → Ω' → H},
        @IsBurgersWeakMildSolution Ω' H H₀ mΩ' _ _ _ _ _
          ℱ' P' β' b ev hev e₀ ϑ bDrift FDrift σ x₀ X' →
        ∀ t : ℝ≥0, (@Measure.map Ω' H mΩ' _ (fun ω ↦ X' t ω) P') =
          pathLawSemigroup P_law (t : ℝ) x₀) := by
  have _ : SecondCountableTopology H := secondCountableTopology_of_hilbertBasis b
  let P_law : H → Measure C(ℝ≥0, H) := fun x₀ ↦
    @pathLaw H _ (Ω x₀) (mΩ x₀) (P x₀) (X x₀) (isBurgersWeakMildSolution_iff.mp (hsol x₀)).2.2.1
  let pathOf : ∀ (x₀ : H), Ω x₀ → C(ℝ≥0, H) := fun x₀ ω ↦
    ⟨fun t ↦ X x₀ t ω, (isBurgersWeakMildSolution_iff.mp (hsol x₀)).2.2.1 ω⟩
  have hpath_meas : ∀ x₀, @Measurable (Ω x₀) C(ℝ≥0, H) (mΩ x₀) _ (pathOf x₀) := fun x₀ ↦ by
    let _ := mΩ x₀
    exact measurable_pathMap_of_hilbertBasis b
      (isBurgersWeakMildSolution_iff.mp (hsol x₀)).2.1
      (isBurgersWeakMildSolution_iff.mp (hsol x₀)).2.2.1
  have hprob : ∀ x₀ : H, IsProbabilityMeasure (P_law x₀) := fun x₀ ↦ by
    let _ := mΩ x₀
    have _ := (isBurgersWeakMildSolution_iff.mp (hsol x₀)).1.isProbabilityMeasure
    dsimp [P_law]; rw [pathLaw_def]
    exact ⟨by
      rw [Measure.map_apply (hpath_meas x₀) MeasurableSet.univ, preimage_univ, measure_univ]⟩
  have hzero : ∀ x₀ : H, ∀ᵐ γ ∂P_law x₀, γ 0 = x₀ := fun x₀ ↦ by
    let _ := mΩ x₀
    obtain ⟨hβ, _, _, I, hI, h_eq⟩ := isBurgersWeakMildSolution_iff.mp (hsol x₀)
    have hI0 : ∀ ω, I 0 ω = 0 := (isMildStochasticConv_iff.mp hI).2.2.1
    have hX0 : ∀ᵐ ω ∂(P x₀), X x₀ 0 ω = x₀ := (h_eq 0).mono fun ω hω ↦ by
      have hsg0 : b.spectralSemigroupOp ev hev (0 : ℝ) x₀ = x₀ := by
        apply b.repr.injective; ext k; rw [b.repr_spectralSemigroupOp]; simp
      have hbg0 : burgersConvOp b ev hev ϑ 0 (fun s ↦ FDrift s (X x₀ s.toNNReal ω)) 0 = 0 := by
        rw [burgersConvOp_apply]; simp
      rw [hω, NNReal.coe_zero, hsg0, Ioo_self, setIntegral_empty, add_zero, hbg0, add_zero,
        hI0 ω, add_zero]
    dsimp [P_law]; rw [pathLaw_def, ae_map_iff (hpath_meas x₀).aemeasurable
      (isClosed_eq (continuous_eval_const (F := C(ℝ≥0, H)) (0 : ℝ≥0))
        continuous_const).measurableSet]
    exact hX0
  have hmark : ∀ (s : ℝ≥0) (x₀ : H) (G H_fn : C(ℝ≥0, H) → ℝ) (M₁ M₂ : ℝ),
      Measurable G → Measurable H_fn → (∀ γ, |G γ| ≤ M₁) → (∀ γ, |H_fn γ| ≤ M₂) →
      ∫ γ, G (pathStop s γ) * H_fn (pathShift s γ) ∂P_law x₀ =
        ∫ γ, G (pathStop s γ) * (∫ γ', H_fn γ' ∂P_law (γ s)) ∂P_law x₀ := by
    intro s x₀ G H_fn M₁ M₂ hG hH hG_bd hH_bd
    let _ := mΩ x₀
    obtain ⟨Q, ℱ', β', hQ_sol, hQ_dis⟩ := h_cond s x₀
    have _ := (isBurgersWeakMildSolution_iff.mp (hsol x₀)).1.isProbabilityMeasure
    let G_pre : Ω x₀ → ℝ := fun ω ↦ G (pathStop s (pathOf x₀ ω))
    let H_post : Ω x₀ → ℝ := fun ω' ↦ H_fn (pathShift s (pathOf x₀ ω'))
    have hstop_m : Measurable[ℱ x₀ s] (fun ω ↦ pathStop s (pathOf x₀ ω)) := by
      refine (@ContinuousMap.measurable_iff_eval_of_dense ℝ≥0 H _ _ _ _ _ _ _ _ _ (ℱ x₀ s)
        (D := univ) _ dense_univ).mpr fun t _ ↦ ?_
      change Measurable[ℱ x₀ s] (fun ω ↦ X x₀ (min t s) ω)
      exact (((isBurgersWeakMildSolution_iff.mp (hsol x₀)).2.1 (min t s)).mono
        ((ℱ x₀).mono (min_le_right t s))).measurable
    have hG_pre_sm : StronglyMeasurable[ℱ x₀ s] G_pre :=
      hG.stronglyMeasurable.comp_measurable hstop_m
    have hH_post_m : Measurable H_post :=
      hH.comp ((measurable_pathShift s).comp (hpath_meas x₀))
    have hP_eq_map : P_law x₀ = (P x₀).map (pathOf x₀) := pathLaw_def _ _ _
    have hm_lhs : AEStronglyMeasurable
        (fun γ : C(ℝ≥0, H) ↦ G (pathStop s γ) * H_fn (pathShift s γ))
        ((P x₀).map (pathOf x₀)) :=
      ((hG.comp (measurable_pathStop s)).mul
        (hH.comp (measurable_pathShift s))).stronglyMeasurable.aestronglyMeasurable
    have hLHS : ∫ γ, G (pathStop s γ) * H_fn (pathShift s γ) ∂P_law x₀ =
        ∫ ω, G_pre ω * H_post ω ∂(P x₀) := by
      rw [hP_eq_map]
      exact integral_map (hpath_meas x₀).aemeasurable hm_lhs
    have hinner : ∀ᵐ ω ∂(P x₀),
        ∫ ω', H_post ω' ∂(Q ω) = ∫ γ', H_fn γ' ∂P_law ((pathOf x₀ ω) s) := by
      filter_upwards [hQ_sol] with ω hω
      have hsame := hasSamePathLaw_iff.mp (huniq hω)
      have hlaw_shift : pathLaw (Q ω) (fun t ω' ↦ X x₀ (t + s) ω')
          (isBurgersWeakMildSolution_iff.mp hω).2.2.1 =
          (Q ω).map (fun ω' ↦ pathShift s (pathOf x₀ ω')) := by
        rw [pathLaw_def]; congr 1
      have _ := (isBurgersWeakMildSolution_iff.mp hω).1.isProbabilityMeasure
      have heq_m : (Q ω).map (fun ω' ↦ pathShift s (pathOf x₀ ω')) =
          P_law ((pathOf x₀ ω) s) :=
        hlaw_shift.symm.trans hsame
      have hmeas_sh : Measurable (fun ω' ↦ pathShift s (pathOf x₀ ω')) :=
        (measurable_pathShift s).comp (hpath_meas x₀)
      change ∫ ω', H_fn (pathShift s (pathOf x₀ ω')) ∂(Q ω) = _
      rw [← heq_m, integral_map hmeas_sh.aemeasurable hH.stronglyMeasurable.aestronglyMeasurable]
    have hRHS_ω : ∫ ω, G_pre ω * (∫ ω', H_post ω' ∂(Q ω)) ∂(P x₀) =
        ∫ ω, G_pre ω * (∫ γ', H_fn γ' ∂P_law ((pathOf x₀ ω) s)) ∂(P x₀) :=
      integral_congr_ae (hinner.mono fun ω hω ↦ by dsimp only; rw [hω])
    have hmeas_int_y : Measurable (fun y : H ↦ ∫ γ', H_fn γ' ∂P_law y) := by
      let κ_law : Kernel H C(ℝ≥0, H) := ⟨P_law, hP_meas⟩
      have _ : IsMarkovKernel κ_law := ⟨fun y ↦ hprob y⟩
      exact (hH.stronglyMeasurable.comp_measurable measurable_snd
        |>.integral_kernel_prod_right' (κ := κ_law)).measurable
    have hm_rhs : AEStronglyMeasurable
        (fun γ : C(ℝ≥0, H) ↦ G (pathStop s γ) * ∫ γ', H_fn γ' ∂P_law (γ s))
        ((P x₀).map (pathOf x₀)) :=
      ((hG.comp (measurable_pathStop s)).mul
        (hmeas_int_y.comp (continuous_eval_const
          (F := C(ℝ≥0, H)) s).measurable)).stronglyMeasurable.aestronglyMeasurable
    have hRHS : ∫ ω, G_pre ω * (∫ γ', H_fn γ' ∂P_law ((pathOf x₀ ω) s)) ∂(P x₀) =
        ∫ γ, G (pathStop s γ) * (∫ γ', H_fn γ' ∂P_law (γ s)) ∂P_law x₀ := by
      rw [hP_eq_map]
      exact (integral_map (hpath_meas x₀).aemeasurable hm_rhs).symm
    exact hLHS.trans ((hQ_dis G_pre H_post M₁ M₂ hG_pre_sm hH_post_m
      (fun ω ↦ hG_bd _) (fun ω' ↦ hH_bd _)).trans (hRHS_ω.trans hRHS))
  have hPL : IsMarkovPathLawFamily P_law := IsMarkovPathLawFamily.mk hprob hzero hP_meas hmark
  obtain ⟨hSG, hm_eq⟩ := isMarkovSemigroup_of_uniqueMarginalFlow hPL
  refine ⟨hPL, hSG, fun {x₀ Ω' mΩ' ℱ' P' β' X'} hX' t ↦ ?_⟩
  let _ := mΩ'
  have hsame := hasSamePathLaw_iff.mp (huniq hX')
  have hX'_cont := (isBurgersWeakMildSolution_iff.mp hX').2.2.1
  let pathOf' : Ω' → C(ℝ≥0, H) := fun ω ↦ ⟨fun r ↦ X' r ω, hX'_cont ω⟩
  have hpath'_meas : Measurable pathOf' :=
    measurable_pathMap_of_hilbertBasis b (isBurgersWeakMildSolution_iff.mp hX').2.1 hX'_cont
  change (@Measure.map Ω' H mΩ' _ (fun ω ↦ X' t ω) P') = pathLawSemigroup P_law (t : ℝ) x₀
  rw [hm_eq t x₀]; dsimp only [P_law]
  rw [← hsame, pathLaw_def,
    Measure.map_map (continuous_eval_const (F := C(ℝ≥0, H)) t).measurable hpath'_meas]
  rfl

end MarkovSemigroupConstruction

section Witness

private theorem witness_mildSemigroupTightness_l2 :
    ∃ (P_law : Bool → Measure C(ℝ≥0, Bool)),
      IsMarkovSemigroup (pathLawSemigroup P_law) ∧ P_law false ≠ P_law true := by
  let P_law : Bool → Measure C(ℝ≥0, Bool) := fun b ↦ Measure.dirac (ContinuousMap.const ℝ≥0 b)
  have hconst_c : Continuous (ContinuousMap.const ℝ≥0 : Bool → C(ℝ≥0, Bool)) :=
    ContinuousMap.continuous_const'
  refine ⟨P_law, isMarkovSemigroup_of_marginalChapmanKolmogorov
    (fun b ↦ Measure.dirac.isProbabilityMeasure)
    (fun b ↦ by
      rw [ae_dirac_iff
        (isClosed_eq (continuous_eval_const (F := C(ℝ≥0, Bool)) (0 : ℝ≥0))
          continuous_const).measurableSet]
      rfl)
    (Measure.measurable_dirac.comp hconst_c.measurable)
    fun s t x A hA ↦ ?_, fun h ↦ ?_⟩
  · have hm_st : Measurable (fun γ : C(ℝ≥0, Bool) ↦ γ (s + t)) :=
      (continuous_eval_const (F := C(ℝ≥0, Bool)) (s + t)).measurable
    have hm_t : Measurable (fun γ : C(ℝ≥0, Bool) ↦ γ t) :=
      (continuous_eval_const (F := C(ℝ≥0, Bool)) t).measurable
    have hm_fn : Measurable (fun γ : C(ℝ≥0, Bool) ↦ (P_law (γ s)).map (fun γ' ↦ γ' t) A) :=
      (Measure.measurable_coe hA).comp
        (((Measure.measurable_map _ hm_t).comp (Measure.measurable_dirac.comp
          hconst_c.measurable)).comp (continuous_eval_const (F := C(ℝ≥0, Bool)) s).measurable)
    dsimp only [P_law]
    rw [Measure.map_apply hm_st hA, lintegral_dirac' _ hm_fn,
      Measure.map_apply hm_t hA, Measure.dirac_apply' _ (hm_st hA),
      Measure.dirac_apply' _ (hm_t hA)]
    rfl
  · have hfalse := congr_arg (fun μ : Measure C(ℝ≥0, Bool) ↦
        μ {γ : C(ℝ≥0, Bool) | γ 0 = false}) h
    have hset : MeasurableSet {γ : C(ℝ≥0, Bool) | γ 0 = false} :=
      (isClosed_eq (continuous_eval_const (F := C(ℝ≥0, Bool)) (0 : ℝ≥0))
        continuous_const).measurableSet
    simp [P_law, Measure.dirac_apply' _ hset] at hfalse

end Witness

end PaperLib.ProbabilityTheory

end

