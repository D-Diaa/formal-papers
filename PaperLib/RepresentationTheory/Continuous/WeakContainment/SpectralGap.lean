module

public import PaperLib.RepresentationTheory.Continuous.WeakContainment.Basic
public import TauCeti.RepresentationTheory.Continuous.LeftRegular.Basic
public import TauCeti.RepresentationTheory.Continuous.SpectralGap

import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.Topology.UrysohnsLemma
import TauCeti.Analysis.CStarAlgebra.Action.Convolution.Multiplier

/-!
# Operator-Norm Weak Containment, Trivial Spectral Gap, and Fell-Closed Ideals

This module establishes $C_c(G, \mathbb{C})$ operator-norm weak containment on locally compact
groups, compact almost invariant vectors and Fell's single-index extraction for families weakly
containing the trivial representation, exact trivial weak-containment equivalences on discrete and
locally compact groups, spectral gap from the trivial representation with bridges to
`ContRepresentation.HasSpectralGap`, discrete series and tempered representations, and Fell-closed
ideals in the unitary dual.

## Main declarations

* `ContRepresentation.WeaklyContainedOpNorm`,
  `ContRepresentation.WeaklyContainedInFamily.weaklyContainedOpNorm`: $C_c(G, \mathbb{C})$
  operator-norm weak containment formulated via universal upper bounds without `sSup ∅` clamping,
  together with Fell's operator-norm dominance theorem on Haar-measured locally compact groups.
* `ContRepresentation.HasCompactAlmostInvariantVectors`,
  `ContRepresentation.IsUnitary.exists_almostInvariant_of_weaklyContainedInFamily_trivial`,
  `ContRepresentation.IsUnitary.weaklyContained_trivial_iff_hasAlmostInvariantVectors`,
  `ContRepresentation.IsUnitary.exists_compact_almostInvariant_of_weaklyContainedInFamily_trivial`,
  `ContRepresentation.IsUnitary.weaklyContained_trivial_iff_hasCompactAlmostInvariantVectors`:
  compact almost invariant vectors, single-index extraction from families weakly containing the
  trivial representation, and exact trivial weak-containment characterizations on discrete monoids
  and locally compact groups.
* `ContRepresentation.HasSpectralGapFromTrivial`, `ContRepresentation.IsDiscreteSeries`,
  `ContRepresentation.IsTempered`, `ContRepresentation.IsFellClosed`,
  `ContRepresentation.SupportSubset`, `ContRepresentation.IsWeaklyContainedInSupport`,
  `ContRepresentation.IsClosedIdeal`, `ContRepresentation.IsClosedIdeal.mem_support_hilbertTensor`:
  spectral gap from the trivial representation, discrete series and tempered representations, and
  tensor support permanence for Fell-closed ideals in $\widehat{G}$.
-/

public section

open Filter MeasureTheory Set Topology
open scoped CompactlySupported ENNReal InnerProductSpace Pointwise

namespace ContRepresentation

/-! ### $C_c(G, \mathbb{C})$ operator-norm weak containment -/

section WeakContainmentOpNorm

variable {G H : Type*} [Group G] [TopologicalSpace G] [MeasurableSpace G] [OpensMeasurableSpace G]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- **$C_c(G, \mathbb{C})$ operator-norm weak containment** (`WeaklyContainedOpNorm`), formulated
via universal upper bounds `∀ C ≥ 0, (∀ i, ‖ρ_i(f)‖ ≤ C) → ‖π(f)‖ ≤ C` without `sSup ∅` clamping. -/
def WeaklyContainedOpNorm (μ : Measure G) [IsFiniteMeasureOnCompacts μ]
    (π : ContRepresentation ℂ G H) {ι : Type*} {F : ι → Type*}
    [∀ i, NormedAddCommGroup (F i)] [∀ i, InnerProductSpace ℂ (F i)] [∀ i, CompleteSpace (F i)]
    (ρ : ∀ i, ContRepresentation ℂ G (F i))
    (hπ : π.IsUnitary) (hcπ : π.IsStronglyContinuous)
    (hρ : ∀ i, (ρ i).IsUnitary) (hcρ : ∀ i, (ρ i).IsStronglyContinuous) : Prop :=
  ∀ (f : C_c(G, ℂ)) (C : ℝ), 0 ≤ C →
    (∀ i, ‖integratedOp (hρ i) (hcρ i) μ f‖ ≤ C) → ‖integratedOp hπ hcπ μ f‖ ≤ C

lemma weaklyContainedOpNorm_def (μ : Measure G) [IsFiniteMeasureOnCompacts μ]
    (π : ContRepresentation ℂ G H) {ι : Type*} {F : ι → Type*}
    [∀ i, NormedAddCommGroup (F i)] [∀ i, InnerProductSpace ℂ (F i)] [∀ i, CompleteSpace (F i)]
    (ρ : ∀ i, ContRepresentation ℂ G (F i))
    (hπ : π.IsUnitary) (hcπ : π.IsStronglyContinuous)
    (hρ : ∀ i, (ρ i).IsUnitary) (hcρ : ∀ i, (ρ i).IsStronglyContinuous) :
    WeaklyContainedOpNorm μ π ρ hπ hcπ hρ hcρ = ∀ (f : C_c(G, ℂ)) (C : ℝ), 0 ≤ C →
      (∀ i, ‖integratedOp (hρ i) (hcρ i) μ f‖ ≤ C) → ‖integratedOp hπ hcπ μ f‖ ≤ C := by rfl

@[simp, grind =]
theorem weaklyContainedOpNorm_iff (μ : Measure G) [IsFiniteMeasureOnCompacts μ]
    (π : ContRepresentation ℂ G H) {ι : Type*} {F : ι → Type*}
    [∀ i, NormedAddCommGroup (F i)] [∀ i, InnerProductSpace ℂ (F i)] [∀ i, CompleteSpace (F i)]
    (ρ : ∀ i, ContRepresentation ℂ G (F i))
    (hπ : π.IsUnitary) (hcπ : π.IsStronglyContinuous)
    (hρ : ∀ i, (ρ i).IsUnitary) (hcρ : ∀ i, (ρ i).IsStronglyContinuous) :
    WeaklyContainedOpNorm μ π ρ hπ hcπ hρ hcρ ↔ ∀ (f : C_c(G, ℂ)) (C : ℝ), 0 ≤ C →
      (∀ i, ‖integratedOp (hρ i) (hcρ i) μ f‖ ≤ C) → ‖integratedOp hπ hcπ μ f‖ ≤ C := Iff.rfl

private lemma integrable_mul_inner_orbit {X : Type*} (μ : Measure G) [μ.IsHaarMeasure]
    [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
    {σ : ContRepresentation ℂ G X} (hσ : σ.IsUnitary) (hcσ : σ.IsStronglyContinuous)
    (φ : C_c(G, ℂ)) (w : X) :
    Integrable (fun g ↦ φ g * ⟪w, σ g w⟫_ℂ) μ ∧
      ⟪w, integratedOp hσ hcσ μ φ w⟫_ℂ = ∫ g, φ g * ⟪w, σ g w⟫_ℂ ∂μ := by
  have hint : Integrable (fun g ↦ φ g • σ g w) μ := by
    simpa using (σ.toScalarCovariantRep hσ hcσ).integrable_integrand μ φ w
  refine ⟨by simpa [innerSL_apply_apply, inner_smul_right] using (innerSL ℂ w).integrable_comp hint,
    ?_⟩
  rw [integratedOp_apply, ← innerSL_apply_apply ℂ w, ((innerSL ℂ w).integral_comp_comm hint).symm]
  exact integral_congr_ae (.of_forall fun _ ↦ by simp only [innerSL_apply_apply, inner_smul_right])

private lemma integrable_and_integral_finset_sum {α ι : Type*} [MeasurableSpace α]
    (μ : Measure α) (s : Finset ι) (f : ι → α → ℂ) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun g ↦ ∑ i ∈ s, f i g) μ ∧
      (∫ g, (∑ i ∈ s, f i g) ∂μ) = ∑ i ∈ s, ∫ g, f i g ∂μ := by
  classical
  revert hf; refine Finset.induction_on s (fun _ ↦ by simp) fun i t hit ih hf ↦ ?_
  obtain ⟨h_int, h_eq⟩ := ih (fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))
  have hi : Integrable (f i) μ := hf i (Finset.mem_insert_self i t)
  simp_rw [Finset.sum_insert hit]; exact ⟨hi.add h_int, by rw [integral_add hi h_int, h_eq]⟩

/-- **Fell's Operator-Norm Dominance Theorem**: on any locally compact group $G$ equipped with a
left Haar measure $\mu$, Gram-matrix weak containment implies $C_c(G, \mathbb{C})$ operator-norm
weak containment. -/
theorem WeaklyContainedInFamily.weaklyContainedOpNorm [IsTopologicalGroup G]
    [LocallyCompactSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure]
    {π : ContRepresentation ℂ G H} {ι : Type*} {F : ι → Type*}
    [∀ i, NormedAddCommGroup (F i)] [∀ i, InnerProductSpace ℂ (F i)] [∀ i, CompleteSpace (F i)]
    {ρ : ∀ i, ContRepresentation ℂ G (F i)}
    (hπ : π.IsUnitary) (hcπ : π.IsStronglyContinuous)
    (hρ : ∀ i, (ρ i).IsUnitary) (hcρ : ∀ i, (ρ i).IsStronglyContinuous)
    (hwc : π.WeaklyContainedInFamily ρ) : WeaklyContainedOpNorm μ π ρ hπ hcπ hρ hcρ := by
  intro f C hC hbound
  refine ContinuousLinearMap.opNorm_le_bound _ hC fun u ↦ ?_
  let A := TauCeti.CStarAction.trivial (G := G) (A := ℂ)
  generalize hφ_eq : A.convolution μ (A.twistedInvolution f) f = φ
  let T : H →L[ℂ] H := integratedOp hπ hcπ μ f
  have hT_sq : ⟪u, integratedOp hπ hcπ μ φ u⟫_ℂ = ((‖T u‖ : ℂ) ^ 2) := by
    rw [← hφ_eq, integratedOp_convolution, integratedOp_twistedInvolution, mul_apply_eq_comp,
      ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right,
      inner_self_eq_norm_sq_to_K]; rfl
  have hS_le : ∀ i (w : F i), ‖⟪w, integratedOp (hρ i) (hcρ i) μ φ w⟫_ℂ‖ ≤ C ^ 2 * ‖w‖ ^ 2 :=
    fun i w ↦ by
      let Si : F i →L[ℂ] F i := integratedOp (hρ i) (hcρ i) μ f
      have hSi_sq : ⟪w, integratedOp (hρ i) (hcρ i) μ φ w⟫_ℂ = ((‖Si w‖ : ℂ) ^ 2) := by
        rw [← hφ_eq, integratedOp_convolution, integratedOp_twistedInvolution, mul_apply_eq_comp,
          ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right,
          inner_self_eq_norm_sq_to_K]; rfl
      rw [hSi_sq, norm_pow, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)]
      have hle : ‖Si w‖ ≤ C * ‖w‖ :=
        (Si.le_opNorm w).trans (mul_le_mul_of_nonneg_right (hbound i) (norm_nonneg w))
      nlinarith [norm_nonneg (Si w), norm_nonneg w]
  have hφ_int : Integrable (fun g ↦ ‖φ g‖) μ :=
    (map_continuous φ).norm.integrable_of_hasCompactSupport φ.hasCompactSupport.norm
  suffices hsq : ‖T u‖ ^ 2 ≤ (C * ‖u‖) ^ 2 from
    (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC (norm_nonneg _))).mp hsq
  refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
  let Iφ : ℝ := ∫ g, ‖φ g‖ ∂μ
  have hIφ_nonneg : 0 ≤ Iφ := integral_nonneg fun _ ↦ norm_nonneg _
  let δ : ℝ := ε / (2 * (Iφ + C ^ 2 + 1))
  have hδ : 0 < δ := by positivity
  obtain ⟨m, idx, v, hv⟩ := (weaklyContainedInFamily_iff _ _).mp hwc 1 (fun _ ↦ u)
    (insert 1 (tsupport φ)) (φ.hasCompactSupport.insert 1) δ hδ
  have hv1 : ∑ k : Fin m, ‖v k 0‖ ^ 2 ≤ ‖u‖ ^ 2 + δ := by
    have hre := (RCLike.abs_re_le_norm _).trans_lt (hv 0 0 1 (Set.mem_insert 1 _))
    rw [map_one, one_apply_eq_self, map_sub, map_sum, inner_self_eq_norm_sq] at hre
    simp_rw [map_one, one_apply_eq_self, inner_self_eq_norm_sq] at hre
    linarith [(abs_lt.mp hre).1]
  have hint_diff : ‖⟪u, integratedOp hπ hcπ μ φ u⟫_ℂ -
      ∑ k : Fin m, ⟪v k 0, integratedOp (hρ (idx k)) (hcρ (idx k)) μ φ (v k 0)⟫_ℂ‖ ≤ Iφ * δ := by
    obtain ⟨hu_int, hu_eq⟩ := integrable_mul_inner_orbit μ hπ hcπ φ u
    obtain ⟨hsum_tot_int, hsum_int_eq⟩ := integrable_and_integral_finset_sum μ Finset.univ
      (fun k : Fin m ↦ fun g ↦ φ g * ⟪v k 0, ρ (idx k) g (v k 0)⟫_ℂ)
      (fun k _ ↦ (integrable_mul_inner_orbit μ (hρ (idx k)) (hcρ (idx k)) φ (v k 0)).1)
    rw [hu_eq]
    have hsum_eq : (∑ k : Fin m, ⟪v k 0, integratedOp (hρ (idx k)) (hcρ (idx k)) μ φ (v k 0)⟫_ℂ) =
        ∫ g, ∑ k : Fin m, φ g * ⟪v k 0, ρ (idx k) g (v k 0)⟫_ℂ ∂μ := by
      rw [hsum_int_eq]
      exact Finset.sum_congr rfl fun k _ ↦
        (integrable_mul_inner_orbit μ (hρ (idx k)) (hcρ (idx k)) φ (v k 0)).2
    rw [hsum_eq, ← integral_sub hu_int hsum_tot_int]
    refine (norm_integral_le_of_norm_le (hφ_int.mul_const δ) (.of_forall fun g ↦ ?_)).trans_eq
      (integral_mul_const δ _)
    rw [← Finset.mul_sum, ← mul_sub, norm_mul]
    by_cases hg : g ∈ tsupport φ
    · have hgv := hv 0 0 g (Set.mem_insert_of_mem 1 hg)
      have hstar : ‖⟪u, π g u⟫_ℂ - ∑ k : Fin m, ⟪v k 0, ρ (idx k) g (v k 0)⟫_ℂ‖ =
          ‖⟪π g u, u⟫_ℂ - ∑ k : Fin m, ⟪ρ (idx k) g (v k 0), v k 0⟫_ℂ‖ := by
        rw [← RCLike.norm_conj (⟪π g u, u⟫_ℂ - _), map_sub, inner_conj_symm, map_sum]
        simp_rw [inner_conj_symm]
      rw [hstar]; exact mul_le_mul_of_nonneg_left hgv.le (norm_nonneg _)
    · simp [image_eq_zero_of_notMem_tsupport hg]
  have hsum_bound :
      ‖∑ k : Fin m, ⟪v k 0, integratedOp (hρ (idx k)) (hcρ (idx k)) μ φ (v k 0)⟫_ℂ‖ ≤
        C ^ 2 * (‖u‖ ^ 2 + δ) :=
    ((norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ hS_le (idx k) (v k 0))).trans <| by
      rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left hv1 (sq_nonneg C)
  have hT_norm : ‖T u‖ ^ 2 = ‖⟪u, integratedOp hπ hcπ μ φ u⟫_ℂ‖ := by
    rw [hT_sq, norm_pow, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)]
  have hd_pos : 0 < Iφ + C ^ 2 + 1 := by positivity
  have hlt : (Iφ + C ^ 2) * δ < ε := by
    have h1 := mul_lt_mul_of_pos_right (lt_add_one (Iφ + C ^ 2)) hδ
    have h2 : (Iφ + C ^ 2 + 1) * δ = ε / 2 := by dsimp [δ]; field_simp [hd_pos.ne']
    linarith
  have htr : ‖⟪u, integratedOp hπ hcπ μ φ u⟫_ℂ‖ ≤
      ‖⟪u, integratedOp hπ hcπ μ φ u⟫_ℂ -
        ∑ k : Fin m, ⟪v k 0, integratedOp (hρ (idx k)) (hcρ (idx k)) μ φ (v k 0)⟫_ℂ‖ +
      ‖∑ k : Fin m, ⟪v k 0, integratedOp (hρ (idx k)) (hcρ (idx k)) μ φ (v k 0)⟫_ℂ‖ := by
    simpa only [sub_add_cancel] using norm_add_le
      (⟪u, integratedOp hπ hcπ μ φ u⟫_ℂ -
        ∑ k : Fin m, ⟪v k 0, integratedOp (hρ (idx k)) (hcρ (idx k)) μ φ (v k 0)⟫_ℂ)
      (∑ k : Fin m, ⟪v k 0, integratedOp (hρ (idx k)) (hcρ (idx k)) μ φ (v k 0)⟫_ℂ)
  linarith [show (C * ‖u‖) ^ 2 + (Iφ + C ^ 2) * δ = Iφ * δ + C ^ 2 * (‖u‖ ^ 2 + δ) by ring]

/-- Negative `[Nontrivial]` witness for `WeaklyContainedOpNorm`: on any compact group `G` equipped
with a left Haar measure `μ`, if a strongly continuous unitary representation `ρ` on `F` has no
nonzero invariant vectors (`ρ.invariants = ⊥`, e.g. `zmodTwoSignRep` on `ℂ`), then the scalar
trivial representation is not operator-norm weakly contained in `ρ`. -/
theorem not_weaklyContainedOpNorm_trivial_of_invariants_eq_bot [IsTopologicalGroup G]
    [CompactSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure]
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    {ρ : ContRepresentation ℂ G F} (hρ : ρ.IsUnitary) (hcρ : ρ.IsStronglyContinuous)
    (hinv : ρ.invariants = ⊥) :
    ¬ WeaklyContainedOpNorm μ (ContRepresentation.trivial ℂ G ℂ) (fun _ : PUnit.{1} ↦ ρ)
      isUnitary_trivial isStronglyContinuous_trivial (fun _ ↦ hρ) (fun _ ↦ hcρ) := by
  have : IsFiniteMeasure μ := ⟨isCompact_univ.measure_lt_top⟩
  intro hop
  let f : C_c(G, ℂ) := ⟨⟨fun _ ↦ 1, continuous_const⟩, HasCompactSupport.of_compactSpace _⟩
  let A := TauCeti.CStarAction.trivial (G := G) (A := ℂ)
  have htr_f : ∀ g : G, A.translate g f = f := fun g ↦ by ext s; simp [A, f]
  have hρ0 : ‖integratedOp hρ hcρ μ f‖ ≤ 0 := by
    refine ContinuousLinearMap.opNorm_le_bound _ le_rfl fun v ↦ ?_
    have hmem : integratedOp hρ hcρ μ f v ∈ ρ.invariants := fun g ↦ by
      have htr := (ρ.toScalarCovariantRep hρ hcρ).integratedOperator_translate μ g f
      rw [htr_f g] at htr
      exact (congrArg (fun T ↦ T v) htr).symm
    rw [hinv, Submodule.mem_bot] at hmem
    simp [hmem]
  have htriv_le := hop f 0 le_rfl fun _ ↦ hρ0
  have huniv_pos : 0 < μ.real Set.univ := by
    rw [Measure.real_def]
    exact ENNReal.toReal_pos (NeZero.ne (μ Set.univ)) (measure_ne_top μ Set.univ)
  have htriv_norm : ‖integratedOp (isUnitary_trivial (𝕜 := ℂ) (G := G) (V := ℂ))
      isStronglyContinuous_trivial μ f (1 : ℂ)‖ = μ.real Set.univ := by
    rw [integratedOp_trivial, smul_apply, ContinuousLinearMap.id_apply]
    simp [f, integral_const, Real.norm_of_nonneg huniv_pos.le]
  have hle0 := (integratedOp (isUnitary_trivial (𝕜 := ℂ) (G := G) (V := ℂ))
    isStronglyContinuous_trivial μ f).le_opNorm 1
  rw [htriv_norm, norm_one, mul_one] at hle0
  linarith

end WeakContainmentOpNorm

/-! ### Compact almost invariant vectors and trivial weak containment -/

section TrivialWeakContainment

variable {𝕜 G E : Type*} [RCLike 𝕜] [Monoid G] [TopologicalSpace G]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

/-- Single-vector diagonal characterization of `(trivial 𝕜 G 𝕜).WeaklyContainedInFamily ρ`. -/
theorem weaklyContainedInFamily_trivial_iff {ι : Type*} {F : ι → Type*}
    [∀ i, NormedAddCommGroup (F i)] [∀ i, InnerProductSpace 𝕜 (F i)]
    (ρ : ∀ i, ContRepresentation 𝕜 G (F i)) :
    (ContRepresentation.trivial 𝕜 G 𝕜).WeaklyContainedInFamily ρ ↔
      ∀ (K : Set G), IsCompact K → ∀ ε : ℝ, 0 < ε →
        ∃ (m : ℕ) (idx : Fin m → ι) (w : ∀ k : Fin m, F (idx k)),
          ∀ g ∈ K, ‖(1 : 𝕜) - ∑ k : Fin m, ⟪ρ (idx k) g (w k), w k⟫_𝕜‖ < ε := by
  rw [weaklyContainedInFamily_iff]; constructor
  · intro h K hK ε hε
    obtain ⟨m, idx, v, hv⟩ := h 1 (fun _ ↦ (1 : 𝕜)) K hK ε hε
    refine ⟨m, idx, fun k ↦ v k 0, fun g hg ↦ ?_⟩
    have h11 : ⟪(ContRepresentation.trivial 𝕜 G 𝕜) g (1 : 𝕜), (1 : 𝕜)⟫_𝕜 = 1 := by
      simp [inner_self_eq_norm_sq_to_K]
    simpa [h11] using hv 0 0 g hg
  · intro h n u K hK ε hε
    let B : ℝ := (∑ a : Fin n, ‖u a‖) ^ 2 + 1
    have hB : 0 < B := by positivity
    obtain ⟨m, idx, w, hw⟩ := h K hK (ε / B) (div_pos hε hB)
    refine ⟨m, idx, fun k a ↦ u a • w k, fun a b g hg ↦ ?_⟩
    have htriv : ⟪(ContRepresentation.trivial 𝕜 G 𝕜) g (u a), u b⟫_𝕜 =
        (starRingEnd 𝕜 (u a) * u b) * (1 : 𝕜) := by
      have h11 : ⟪(1 : 𝕜), (1 : 𝕜)⟫_𝕜 = 1 := by simp [inner_self_eq_norm_sq_to_K]
      calc ⟪(ContRepresentation.trivial 𝕜 G 𝕜) g (u a), u b⟫_𝕜
          = ⟪u a • (1 : 𝕜), u b • (1 : 𝕜)⟫_𝕜 := by simp
        _ = (starRingEnd 𝕜 (u a) * u b) * (1 : 𝕜) := by
          rw [inner_smul_left, inner_smul_right, h11, mul_assoc]
    have hterm : ∀ k : Fin m, ⟪ρ (idx k) g (u a • w k), u b • w k⟫_𝕜 =
        (starRingEnd 𝕜 (u a) * u b) * ⟪ρ (idx k) g (w k), w k⟫_𝕜 := fun k ↦ by
      rw [map_smul, inner_smul_left, inner_smul_right, mul_assoc]
    simp_rw [htriv, hterm, ← Finset.mul_sum, ← mul_sub, norm_mul, RCLike.norm_conj]
    have ha := Finset.single_le_sum (f := fun c : Fin n ↦ ‖u c‖)
      (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ a)
    have hb := Finset.single_le_sum (f := fun c : Fin n ↦ ‖u c‖)
      (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ b)
    have hab : ‖u a‖ * ‖u b‖ ≤ B := by
      have hm := mul_le_mul ha hb (norm_nonneg _) (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
      nlinarith
    exact ((mul_le_mul_of_nonneg_right hab (norm_nonneg _)).trans_lt
      (mul_lt_mul_of_pos_left (hw g hg) hB)).trans_eq (mul_div_cancel₀ ε hB.ne')

/-- **Compact almost invariant vectors**: for every compact subset `K ⊆ G` and `ε > 0`, there
exists a unit vector moved by less than `ε` uniformly on `K`. -/
def HasCompactAlmostInvariantVectors (ρ : ContRepresentation 𝕜 G E) : Prop :=
  ∀ K : Set G, IsCompact K → ∀ ε : ℝ, 0 < ε → ∃ v : E, ‖v‖ = 1 ∧ ∀ g ∈ K, ‖ρ g v - v‖ < ε

lemma hasCompactAlmostInvariantVectors_def (ρ : ContRepresentation 𝕜 G E) :
    ρ.HasCompactAlmostInvariantVectors =
      ∀ K : Set G, IsCompact K → ∀ ε : ℝ, 0 < ε →
        ∃ v : E, ‖v‖ = 1 ∧ ∀ g ∈ K, ‖ρ g v - v‖ < ε := by rfl

@[simp, grind =]
theorem hasCompactAlmostInvariantVectors_iff (ρ : ContRepresentation 𝕜 G E) :
    ρ.HasCompactAlmostInvariantVectors ↔
      ∀ K : Set G, IsCompact K → ∀ ε : ℝ, 0 < ε →
        ∃ v : E, ‖v‖ = 1 ∧ ∀ g ∈ K, ‖ρ g v - v‖ < ε := Iff.rfl

/-- Compact almost invariant vectors imply `HasAlmostInvariantVectors`. -/
theorem HasCompactAlmostInvariantVectors.hasAlmostInvariantVectors
    {ρ : ContRepresentation 𝕜 G E} (h : ρ.HasCompactAlmostInvariantVectors) :
    ρ.HasAlmostInvariantVectors :=
  (hasAlmostInvariantVectors_def ρ).mpr fun F ε hε ↦ h F (Finset.finite_toSet F).isCompact ε hε

/-- On a discrete monoid, `HasCompactAlmostInvariantVectors` is equivalent to
`HasAlmostInvariantVectors`. -/
theorem hasCompactAlmostInvariantVectors_iff_hasAlmostInvariantVectors [DiscreteTopology G]
    (ρ : ContRepresentation 𝕜 G E) :
    ρ.HasCompactAlmostInvariantVectors ↔ ρ.HasAlmostInvariantVectors := by
  refine ⟨HasCompactAlmostInvariantVectors.hasAlmostInvariantVectors, fun h K hK ε hε ↦ ?_⟩
  have hfin : K.Finite := hK.finite_of_discrete
  obtain ⟨v, hv1, hvK⟩ := (hasAlmostInvariantVectors_def ρ).mp h hfin.toFinset ε hε
  exact ⟨v, hv1, fun g hg ↦ hvK g (hfin.mem_toFinset.mpr hg)⟩

/-- Any representation admitting compact almost invariant vectors weakly contains the scalar
trivial representation. -/
theorem HasCompactAlmostInvariantVectors.weaklyContained_trivial
    {ρ : ContRepresentation 𝕜 G E} (h : ρ.HasCompactAlmostInvariantVectors) :
    (ContRepresentation.trivial 𝕜 G 𝕜).WeaklyContained ρ := by
  rw [weaklyContained_def, weaklyContainedInFamily_trivial_iff]
  intro K hK ε hε
  obtain ⟨v, hv1, hvK⟩ := h K hK ε hε
  refine ⟨1, fun _ ↦ PUnit.unit, fun _ ↦ v, fun g hg ↦ ?_⟩
  have hvv : ⟪v, v⟫_𝕜 = 1 := by simp [inner_self_eq_norm_sq_to_K, hv1]
  have hdiff : (1 : 𝕜) - ∑ _k : Fin 1, ⟪ρ g v, v⟫_𝕜 = ⟪v - ρ g v, v⟫_𝕜 := by
    rw [Finset.univ_unique, Finset.sum_singleton, inner_sub_left, hvv]
  rw [hdiff]
  exact ((norm_inner_le_norm _ _).trans_eq (by rw [hv1, mul_one, norm_sub_rev])).trans_lt (hvK g hg)

/-- Unconditional single-index extraction on finite sets: if the scalar trivial representation is
weakly contained in a unitary family `ρ`, then for every finite set `F ⊆ G` and `ε > 0`, some
single member `ρ i` admits a unit `(F, ε)`-almost invariant vector. -/
theorem IsUnitary.exists_almostInvariant_of_weaklyContainedInFamily_trivial
    {ι : Type*} {F_sp : ι → Type*}
    [∀ i, NormedAddCommGroup (F_sp i)] [∀ i, InnerProductSpace 𝕜 (F_sp i)]
    {ρ : ∀ i, ContRepresentation 𝕜 G (F_sp i)} (hρ : ∀ i, (ρ i).IsUnitary)
    (hwc : (ContRepresentation.trivial 𝕜 G 𝕜).WeaklyContainedInFamily ρ)
    (F : Finset G) {ε : ℝ} (hε : 0 < ε) :
    ∃ (i : ι) (v : F_sp i), ‖v‖ = 1 ∧ ∀ g ∈ F, ‖ρ i g v - v‖ < ε := by
  classical
  let K : Set G := ↑(insert (1 : G) F)
  have hK : IsCompact K := (Finset.finite_toSet (insert (1 : G) F)).isCompact
  let δ : ℝ := min (1 / 2) (ε ^ 2 / (8 * ((F.card : ℝ) + 1)))
  obtain ⟨m, idx, w, hw⟩ := (weaklyContainedInFamily_trivial_iff ρ).mp hwc K hK δ (by positivity)
  have hw1_re : |1 - ∑ k : Fin m, ‖w k‖ ^ 2| < δ := by
    have h1 := (RCLike.abs_re_le_norm _).trans_lt (hw 1 (by simp [K]))
    rw [map_sub, RCLike.one_re, map_sum] at h1; simpa [inner_self_eq_norm_sq] using h1
  have hsum_gt : 1 / 2 < ∑ k : Fin m, ‖w k‖ ^ 2 := by
    linarith [min_le_left (1 / 2) (ε ^ 2 / (8 * ((F.card : ℝ) + 1))), (abs_lt.mp hw1_re).2]
  have hsum_lt : ∑ k : Fin m, ‖w k‖ ^ 2 < 1 + δ := by linarith [(abs_lt.mp hw1_re).1]
  have hg_disp : ∀ g ∈ F, ∑ k : Fin m, ‖ρ (idx k) g (w k) - w k‖ ^ 2 ≤ 4 * δ := fun g hg ↦ by
    have hgre := (RCLike.abs_re_le_norm _).trans_lt
      (hw g (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hg)))
    rw [map_sub, RCLike.one_re, map_sum] at hgre
    have hsq_id : ∀ k : Fin m, ‖ρ (idx k) g (w k) - w k‖ ^ 2 =
        2 * ‖w k‖ ^ 2 - 2 * RCLike.re ⟪ρ (idx k) g (w k), w k⟫_𝕜 := fun k ↦ by
      have hns := norm_sub_sq (𝕜 := 𝕜) (ρ (idx k) g (w k)) (w k)
      rw [(hρ (idx k)).norm_map] at hns; linarith
    have hsum_eq : ∑ k : Fin m, ‖ρ (idx k) g (w k) - w k‖ ^ 2 =
        2 * (∑ k : Fin m, ‖w k‖ ^ 2) - 2 * (∑ k : Fin m, RCLike.re ⟪ρ (idx k) g (w k), w k⟫_𝕜) := by
      simp_rw [hsq_id, Finset.sum_sub_distrib, ← Finset.mul_sum]
    linarith [(abs_lt.mp hgre).2]
  have htot_lt : ∑ k : Fin m, (∑ g ∈ F, ‖ρ (idx k) g (w k) - w k‖ ^ 2) <
      ∑ k : Fin m, ε ^ 2 * ‖w k‖ ^ 2 := by
    rw [Finset.sum_comm, ← Finset.mul_sum]
    have h1 : ∑ g ∈ F, ∑ k : Fin m, ‖ρ (idx k) g (w k) - w k‖ ^ 2 ≤ (F.card : ℝ) * (4 * δ) := by
      simpa using Finset.sum_le_sum hg_disp
    have hδ2 : δ ≤ ε ^ 2 / (8 * ((F.card : ℝ) + 1)) := min_le_right _ _
    have hfc : 0 < (F.card : ℝ) + 1 := by positivity
    have h2 : (F.card : ℝ) * (4 * δ) < ε ^ 2 * (1 / 2) := by
      have hδ4 : 4 * δ ≤ 4 * (ε ^ 2 / (8 * ((F.card : ℝ) + 1))) := by linarith
      have hpos_r : 0 < 4 * (ε ^ 2 / (8 * ((F.card : ℝ) + 1))) := by positivity
      calc (F.card : ℝ) * (4 * δ)
          ≤ (F.card : ℝ) * (4 * (ε ^ 2 / (8 * ((F.card : ℝ) + 1)))) :=
            mul_le_mul_of_nonneg_left hδ4 (Nat.cast_nonneg _)
        _ < ((F.card : ℝ) + 1) * (4 * (ε ^ 2 / (8 * ((F.card : ℝ) + 1)))) :=
            mul_lt_mul_of_pos_right (lt_add_one _) hpos_r
        _ = ε ^ 2 * (1 / 2) := by field_simp [hfc.ne']; ring
    linarith [mul_lt_mul_of_pos_left hsum_gt (sq_pos_of_pos hε)]
  have hex : ∃ k : Fin m, ∑ g ∈ F, ‖ρ (idx k) g (w k) - w k‖ ^ 2 < ε ^ 2 * ‖w k‖ ^ 2 := by
    by_contra! hge; exact not_le_of_gt htot_lt (Finset.sum_le_sum fun k _ ↦ hge k)
  obtain ⟨k, hk⟩ := hex
  have hwk_ne : w k ≠ 0 := by
    intro h0
    simp only [h0, map_zero, sub_zero, norm_zero, zero_pow two_ne_zero, mul_zero,
      Finset.sum_const_zero] at hk
    exact lt_irrefl 0 hk
  refine ⟨idx k, ((‖w k‖ : 𝕜)⁻¹) • w k, norm_smul_inv_norm hwk_ne, fun g hg ↦ ?_⟩
  have hs := Finset.single_le_sum (f := fun g' ↦ ‖ρ (idx k) g' (w k) - w k‖ ^ 2)
    (fun _ _ ↦ sq_nonneg _) hg
  have hlt_norm : ‖ρ (idx k) g (w k) - w k‖ < ‖w k‖ * ε :=
    (sq_lt_sq₀ (norm_nonneg _) (by positivity)).mp
      (by linarith [show (‖w k‖ * ε) ^ 2 = ε ^ 2 * ‖w k‖ ^ 2 by ring])
  have hpos_wk : 0 < ‖w k‖ := norm_pos_iff.mpr hwk_ne
  rw [map_smul, ← smul_sub, norm_smul, norm_inv, RCLike.norm_ofReal, abs_norm,
    inv_mul_lt_iff₀ hpos_wk]
  exact hlt_norm

/-- Any unitary representation weakly containing the scalar trivial representation has
almost invariant vectors on finite sets. -/
theorem IsUnitary.hasAlmostInvariantVectors_of_weaklyContained_trivial
    {ρ : ContRepresentation 𝕜 G E} (hρ : ρ.IsUnitary)
    (hwc : (ContRepresentation.trivial 𝕜 G 𝕜).WeaklyContained ρ) :
    ρ.HasAlmostInvariantVectors :=
  (hasAlmostInvariantVectors_def ρ).mpr fun F ε hε ↦ by
    obtain ⟨_, v, hv1, hvF⟩ := IsUnitary.exists_almostInvariant_of_weaklyContainedInFamily_trivial
      (fun _ : PUnit.{1} ↦ hρ) ((weaklyContained_def _ _).mp hwc) F hε
    exact ⟨v, hv1, hvF⟩

/-- **Exact Trivial Weak Containment on Discrete Monoids**: `(trivial 𝕜 G 𝕜).WeaklyContained ρ`
holds if and only if `ρ.HasAlmostInvariantVectors`. -/
theorem IsUnitary.weaklyContained_trivial_iff_hasAlmostInvariantVectors [DiscreteTopology G]
    {ρ : ContRepresentation 𝕜 G E} (hρ : ρ.IsUnitary) :
    (ContRepresentation.trivial 𝕜 G 𝕜).WeaklyContained ρ ↔ ρ.HasAlmostInvariantVectors :=
  ⟨hρ.hasAlmostInvariantVectors_of_weaklyContained_trivial, fun h ↦
    ((hasCompactAlmostInvariantVectors_iff_hasAlmostInvariantVectors ρ).mpr
      h).weaklyContained_trivial⟩

end TrivialWeakContainment

section LocallyCompactTrivialWeakContainment

private lemma approx_sum_norm_integratedOp_sq {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [μ.IsHaarMeasure]
    {ι : Type*} {F : ι → Type*}
    [∀ i, NormedAddCommGroup (F i)] [∀ i, InnerProductSpace ℂ (F i)] [∀ i, CompleteSpace (F i)]
    {ρ : ∀ i, ContRepresentation ℂ G (F i)}
    (hρ : ∀ i, (ρ i).IsUnitary) (hcρ : ∀ i, (ρ i).IsStronglyContinuous)
    (ψ : C_c(G, ℂ)) {m : ℕ} (idx : Fin m → ι) (v : ∀ k : Fin m, F (idx k)) {δ : ℝ}
    (hv : ∀ g ∈ tsupport ((TauCeti.CStarAction.trivial (G := G) (A := ℂ)).convolution μ
      ((TauCeti.CStarAction.trivial (G := G) (A := ℂ)).twistedInvolution ψ) ψ),
      ‖(1 : ℂ) - ∑ k : Fin m, ⟪ρ (idx k) g (v k), v k⟫_ℂ‖ ≤ δ) :
    |‖integratedOp (isUnitary_trivial (𝕜 := ℂ) (G := G) (V := ℂ)) isStronglyContinuous_trivial μ
        ψ (1 : ℂ)‖ ^ 2 -
      ∑ k : Fin m, ‖integratedOp (hρ (idx k)) (hcρ (idx k)) μ ψ (v k)‖ ^ 2| ≤
      (∫ g, ‖((TauCeti.CStarAction.trivial (G := G) (A := ℂ)).convolution μ
        ((TauCeti.CStarAction.trivial (G := G) (A := ℂ)).twistedInvolution ψ) ψ) g‖ ∂μ) * δ := by
  let A := TauCeti.CStarAction.trivial (G := G) (A := ℂ)
  generalize hθ_eq : A.convolution μ (A.twistedInvolution ψ) ψ = θ
  rw [hθ_eq] at hv
  have htriv_sq :
      RCLike.re ⟪(1 : ℂ),
          integratedOp isUnitary_trivial isStronglyContinuous_trivial μ θ (1 : ℂ)⟫_ℂ =
        ‖integratedOp (isUnitary_trivial (𝕜 := ℂ) (G := G) (V := ℂ)) isStronglyContinuous_trivial μ
          ψ (1 : ℂ)‖ ^ 2 := by
    rw [← hθ_eq, integratedOp_convolution, integratedOp_twistedInvolution, mul_apply_eq_comp,
      ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right,
      inner_self_eq_norm_sq]
  have hρ_sq : ∀ k : Fin m,
      RCLike.re ⟪v k, integratedOp (hρ (idx k)) (hcρ (idx k)) μ θ (v k)⟫_ℂ =
        ‖integratedOp (hρ (idx k)) (hcρ (idx k)) μ ψ (v k)‖ ^ 2 := fun k ↦ by
    rw [← hθ_eq, integratedOp_convolution, integratedOp_twistedInvolution, mul_apply_eq_comp,
      ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right,
      inner_self_eq_norm_sq]
  rw [← htriv_sq, ← Finset.sum_congr rfl fun k _ ↦ hρ_sq k, ← map_sum, ← map_sub]
  refine (RCLike.abs_re_le_norm _).trans ?_
  have hθ_int : Integrable (fun g ↦ ‖θ g‖) μ :=
    (map_continuous θ).norm.integrable_of_hasCompactSupport θ.hasCompactSupport.norm
  obtain ⟨h1_int, h1_eq⟩ := integrable_mul_inner_orbit μ isUnitary_trivial
    isStronglyContinuous_trivial θ (1 : ℂ)
  obtain ⟨hsum_tot_int, hsum_int_eq⟩ := integrable_and_integral_finset_sum μ Finset.univ
    (fun k : Fin m ↦ fun g ↦ θ g * ⟪v k, ρ (idx k) g (v k)⟫_ℂ)
    (fun k _ ↦ (integrable_mul_inner_orbit μ (hρ (idx k)) (hcρ (idx k)) θ (v k)).1)
  rw [h1_eq]
  have hsum_eq : (∑ k : Fin m, ⟪v k, integratedOp (hρ (idx k)) (hcρ (idx k)) μ θ (v k)⟫_ℂ) =
      ∫ g, ∑ k : Fin m, θ g * ⟪v k, ρ (idx k) g (v k)⟫_ℂ ∂μ := by
    rw [hsum_int_eq]
    exact Finset.sum_congr rfl fun k _ ↦
      (integrable_mul_inner_orbit μ (hρ (idx k)) (hcρ (idx k)) θ (v k)).2
  rw [hsum_eq, ← integral_sub h1_int hsum_tot_int]
  refine (norm_integral_le_of_norm_le (hθ_int.mul_const δ) (.of_forall fun g ↦ ?_)).trans_eq
    (integral_mul_const δ _)
  rw [← Finset.mul_sum, ← mul_sub, norm_mul]
  by_cases hg : g ∈ tsupport θ
  · have hstar : ‖⟪(1 : ℂ), (ContRepresentation.trivial ℂ G ℂ) g (1 : ℂ)⟫_ℂ -
        ∑ k : Fin m, ⟪v k, ρ (idx k) g (v k)⟫_ℂ‖ =
        ‖(1 : ℂ) - ∑ k : Fin m, ⟪ρ (idx k) g (v k), v k⟫_ℂ‖ := by
      have h11 : ⟪(1 : ℂ), (ContRepresentation.trivial ℂ G ℂ) g (1 : ℂ)⟫_ℂ = 1 := by
        simp [inner_self_eq_norm_sq_to_K]
      rw [h11, ← RCLike.norm_conj ((1 : ℂ) - _), map_sub, map_one, map_sum]
      simp_rw [inner_conj_symm]
    rw [hstar]; exact mul_le_mul_of_nonneg_left (hv g hg) (norm_nonneg _)
  · simp [image_eq_zero_of_notMem_tsupport hg]

/-- **Fell's Single-Index Extraction on Locally Compact Groups**: if the scalar trivial
representation is weakly contained in a strongly continuous unitary family `ρ` on a locally compact
topological group `G`, then for every compact set `K ⊆ G` and `ε > 0`, some single member `ρ i`
admits a unit `(K, ε)`-almost invariant vector. -/
theorem IsUnitary.exists_compact_almostInvariant_of_weaklyContainedInFamily_trivial
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
    {ι : Type*} {F : ι → Type*}
    [∀ i, NormedAddCommGroup (F i)] [∀ i, InnerProductSpace ℂ (F i)] [∀ i, CompleteSpace (F i)]
    {ρ : ∀ i, ContRepresentation ℂ G (F i)}
    (hρ : ∀ i, (ρ i).IsUnitary) (hcρ : ∀ i, (ρ i).IsStronglyContinuous)
    (hwc : (ContRepresentation.trivial ℂ G ℂ).WeaklyContainedInFamily ρ)
    {K : Set G} (hK : IsCompact K) {ε : ℝ} (hε : 0 < ε) :
    ∃ (i : ι) (v : F i), ‖v‖ = 1 ∧ ∀ g ∈ K, ‖ρ i g v - v‖ < ε := by
  classical
  let _ : MeasurableSpace G := borel G
  have : BorelSpace G := ⟨rfl⟩
  let K₀ : TopologicalSpace.PositiveCompacts G := Classical.arbitrary _
  let μ : Measure G := Measure.haarMeasure K₀
  obtain ⟨b, hb1_eq, hb_comp, -, hb_Icc⟩ :=
    exists_continuousMap_one_of_isCompact_subset_isOpen
      (K := ({1} : Set G)) (V := Set.univ) isCompact_singleton isOpen_univ (Set.subset_univ _)
  have hb_int : Integrable b μ := b.continuous.integrable_of_hasCompactSupport hb_comp
  have hc_pos : 0 < ∫ g, b g ∂μ := by
    rw [integral_pos_iff_support_of_nonneg (fun x ↦ (hb_Icc x).1) hb_int]
    have hopen : IsOpen (b ⁻¹' Set.Ioi (1 / 2 : ℝ)) := isOpen_Ioi.preimage b.continuous
    have hmem1 : (1 : G) ∈ b ⁻¹' Set.Ioi (1 / 2 : ℝ) := by
      have h1 : b 1 = 1 := hb1_eq (Set.mem_singleton 1)
      simp [h1]; norm_num
    have hsub : b ⁻¹' Set.Ioi (1 / 2 : ℝ) ⊆ Function.support b := fun x hx ↦
      Function.mem_support.mpr (by have hx' : (1 / 2 : ℝ) < b x := hx; linarith)
    exact (hopen.measure_pos μ ⟨1, hmem1⟩).trans_le (measure_mono hsub)
  let c₀ : ℝ := ∫ g, b g ∂μ
  let φ : C_c(G, ℂ) :=
    ⟨⟨fun g ↦ Complex.ofRealCLM (c₀⁻¹ * b g),
      Complex.ofRealCLM.continuous.comp (continuous_const.mul b.continuous)⟩,
      HasCompactSupport.of_support_subset_isCompact hb_comp fun x hx ↦
        subset_tsupport b fun hbx ↦ hx (by simp [hbx])⟩
  have hφ_int_eq : ∫ g, (φ g : ℂ) ∂μ = 1 := by
    have hcomm := Complex.ofRealCLM.integral_comp_comm (hb_int.const_mul c₀⁻¹)
    change ∫ g, Complex.ofRealCLM (c₀⁻¹ * b g) ∂μ = 1
    rw [hcomm, integral_const_mul, inv_mul_cancel₀ hc_pos.ne']; rfl
  let A := TauCeti.CStarAction.trivial (G := G) (A := ℂ)
  let φc : TauCeti.CStarAction.ConvolutionAlgebra A μ := .toConv φ
  let ε₁ : ℝ := min 1 ε
  have hε₁ : 0 < ε₁ := by positivity
  have hcont_tr := TauCeti.CStarAction.ConvolutionAlgebra.continuous_translateLIE (μ := μ) φc
  have hev : ∀ᶠ u in 𝓝 (1 : G),
      ‖TauCeti.CStarAction.ConvolutionAlgebra.translateLIE u φc - φc‖ < ε₁ / 12 := by
    filter_upwards [Metric.tendsto_nhds.mp (hcont_tr.continuousAt (x := 1))
      (ε₁ / 12) (by positivity)] with u hu
    simpa [dist_eq_norm] using hu
  obtain ⟨V, hV_sub, hV_open, h1V⟩ := mem_nhds_iff.mp hev
  have hV_int : (interior V).Nonempty := by rw [hV_open.interior_eq]; exact ⟨1, h1V⟩
  obtain ⟨t, hKt⟩ := compact_covered_by_mul_left_translates hK hV_int
  let F₀ : Finset G := t.image Inv.inv
  have hK_cov : ∀ g ∈ K, ∃ g₀ ∈ F₀, g₀⁻¹ * g ∈ V := fun g hg ↦ by
    have hmem := hKt hg; simp only [Set.mem_iUnion, Set.mem_preimage] at hmem
    obtain ⟨x, hxt, hxg⟩ := hmem
    exact ⟨x⁻¹, Finset.mem_image_of_mem _ hxt, by simpa using hxg⟩
  let φg : G → C_c(G, ℂ) := fun g₀ ↦ A.translate g₀ φ - φ
  let θ₀ : C_c(G, ℂ) := A.convolution μ (A.twistedInvolution φ) φ
  let θg : G → C_c(G, ℂ) := fun g₀ ↦ A.convolution μ (A.twistedInvolution (φg g₀)) (φg g₀)
  let K_big : Set G := insert 1 (tsupport θ₀ ∪ ⋃ g₀ ∈ F₀, tsupport (θg g₀))
  have hK_big : IsCompact K_big :=
    (θ₀.hasCompactSupport.union
      ((Finset.finite_toSet F₀).isCompact_biUnion fun g₀ _ ↦ (θg g₀).hasCompactSupport)).insert 1
  let I₀ : ℝ := ∫ g, ‖θ₀ g‖ ∂μ
  let Ig : ℝ := ∑ g₀ ∈ F₀, ∫ g, ‖(θg g₀) g‖ ∂μ
  have hI₀_nn : 0 ≤ I₀ := integral_nonneg fun _ ↦ norm_nonneg _
  have hIg_nn : 0 ≤ Ig := Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ norm_nonneg _
  let δ : ℝ := min (1 / (4 * (I₀ + 1))) ((ε₁ ^ 2) / (64 * (Ig + 1)))
  have hδ : 0 < δ := by positivity
  obtain ⟨m, idx, v, hv⟩ := (weaklyContainedInFamily_trivial_iff ρ).mp hwc K_big hK_big δ hδ
  let w : ∀ k : Fin m, F (idx k) := fun k ↦ integratedOp (hρ (idx k)) (hcρ (idx k)) μ φ (v k)
  have hv_sum_lt : ∑ k : Fin m, ‖v k‖ ^ 2 < 2 := by
    have h1 := (RCLike.abs_re_le_norm _).trans_lt (hv 1 (Set.mem_insert 1 _))
    rw [map_sub, RCLike.one_re, map_sum] at h1
    simp_rw [map_one, one_apply_eq_self, inner_self_eq_norm_sq] at h1
    have hδ_lt1 : δ < 1 := (min_le_left _ _).trans_lt <|
      (div_le_div_of_nonneg_left zero_le_one (by norm_num : (0 : ℝ) < 4) (by linarith)).trans_lt
        (by norm_num)
    linarith [(abs_lt.mp h1).1]
  have hw_sum_gt : 1 / 2 < ∑ k : Fin m, ‖w k‖ ^ 2 := by
    have htriv1 : ‖integratedOp (isUnitary_trivial (𝕜 := ℂ) (G := G) (V := ℂ))
        isStronglyContinuous_trivial μ φ (1 : ℂ)‖ = 1 := by
      rw [integratedOp_trivial, smul_apply, ContinuousLinearMap.id_apply, hφ_int_eq, one_smul,
        norm_one]
    have hap : |1 - ∑ k : Fin m, ‖w k‖ ^ 2| ≤ I₀ * δ := by
      have h0 := approx_sum_norm_integratedOp_sq μ hρ hcρ φ idx v fun g hg ↦
        (hv g (Set.mem_insert_of_mem 1 (Set.mem_union_left _ hg))).le
      rw [htriv1, one_pow] at h0; exact h0
    have hpos : 0 < I₀ + 1 := by positivity
    have hI₀δ : I₀ * δ < 1 / 2 := by
      have hd1 : δ ≤ 1 / (4 * (I₀ + 1)) := min_le_left _ _
      calc I₀ * δ ≤ I₀ * (1 / (4 * (I₀ + 1))) := mul_le_mul_of_nonneg_left hd1 hI₀_nn
        _ < (I₀ + 1) * (1 / (4 * (I₀ + 1))) :=
            mul_lt_mul_of_pos_right (lt_add_one I₀) (by positivity)
        _ = 1 / 4 := by field_simp [hpos.ne']
        _ < 1 / 2 := by norm_num
    linarith [(abs_le.mp hap).2]
  have hdisp_g₀ : ∀ g₀ ∈ F₀,
      ∑ k : Fin m, ‖ρ (idx k) g₀ (w k) - w k‖ ^ 2 ≤ (∫ g, ‖(θg g₀) g‖ ∂μ) * δ := fun g₀ hg₀ ↦ by
    have htriv0 : ‖integratedOp (isUnitary_trivial (𝕜 := ℂ) (G := G) (V := ℂ))
        isStronglyContinuous_trivial μ (φg g₀) (1 : ℂ)‖ = 0 := by
      have htr := ((ContRepresentation.trivial ℂ G ℂ).toScalarCovariantRep
        isUnitary_trivial isStronglyContinuous_trivial).integratedOperator_translate μ g₀ φ
      have hsub : integratedOp (isUnitary_trivial (𝕜 := ℂ) (G := G) (V := ℂ))
          isStronglyContinuous_trivial μ (φg g₀) (1 : ℂ) = 0 := by
        dsimp only [φg]; rw [integratedOp_def, map_sub, sub_apply, htr, mul_apply_eq_comp]; simp
      rw [hsub, norm_zero]
    have hw_eq : ∀ k : Fin m, integratedOp (hρ (idx k)) (hcρ (idx k)) μ (φg g₀) (v k) =
        ρ (idx k) g₀ (w k) - w k := fun k ↦ by
      have htr := ((ρ (idx k)).toScalarCovariantRep (hρ (idx k))
        (hcρ (idx k))).integratedOperator_translate μ g₀ φ
      dsimp only [φg, w]
      rw [integratedOp_def, map_sub, sub_apply, htr, mul_apply_eq_comp, toScalarCovariantRep_group]
    have hap : |0 - ∑ k : Fin m, ‖ρ (idx k) g₀ (w k) - w k‖ ^ 2| ≤ (∫ g, ‖(θg g₀) g‖ ∂μ) * δ := by
      have h0 := approx_sum_norm_integratedOp_sq μ hρ hcρ (φg g₀) idx v fun g hg ↦
        (hv g (Set.mem_insert_of_mem 1 (Set.mem_union_right _ (Set.mem_biUnion hg₀ hg)))).le
      rw [htriv0, zero_pow two_ne_zero] at h0; simp_rw [hw_eq] at h0; exact h0
    linarith [(abs_le.mp hap).1]
  have htot_lt : ∑ k : Fin m, ((∑ g₀ ∈ F₀, ‖ρ (idx k) g₀ (w k) - w k‖ ^ 2) +
      (ε₁ ^ 2 / 36) * ‖v k‖ ^ 2) < ∑ k : Fin m, (ε₁ ^ 2 / 4) * ‖w k‖ ^ 2 := by
    rw [Finset.sum_add_distrib, Finset.sum_comm, ← Finset.mul_sum, ← Finset.mul_sum]
    have h1 : ∑ x ∈ F₀, ∑ y : Fin m, ‖ρ (idx y) x (w y) - w y‖ ^ 2 ≤ Ig * δ :=
      (Finset.sum_le_sum hdisp_g₀).trans_eq (Finset.sum_mul _ _ _).symm
    have hpos : 0 < Ig + 1 := by positivity
    have h2 : Ig * δ < ε₁ ^ 2 / 64 := by
      have hd2 : δ ≤ (ε₁ ^ 2) / (64 * (Ig + 1)) := min_le_right _ _
      calc Ig * δ ≤ Ig * ((ε₁ ^ 2) / (64 * (Ig + 1))) := mul_le_mul_of_nonneg_left hd2 hIg_nn
        _ < (Ig + 1) * ((ε₁ ^ 2) / (64 * (Ig + 1))) :=
            mul_lt_mul_of_pos_right (lt_add_one Ig) (by positivity)
        _ = ε₁ ^ 2 / 64 := by field_simp [hpos.ne']
    have h3 : (ε₁ ^ 2 / 36) * (∑ k : Fin m, ‖v k‖ ^ 2) < ε₁ ^ 2 / 18 := by
      nlinarith [show 0 < ε₁ ^ 2 / 36 by positivity]
    have h4 : ε₁ ^ 2 / 8 < (ε₁ ^ 2 / 4) * (∑ k : Fin m, ‖w k‖ ^ 2) := by
      nlinarith [show 0 < ε₁ ^ 2 / 4 by positivity]
    linarith [sq_pos_of_pos hε₁]
  have hex : ∃ k : Fin m, (∑ g₀ ∈ F₀, ‖ρ (idx k) g₀ (w k) - w k‖ ^ 2) +
      (ε₁ ^ 2 / 36) * ‖v k‖ ^ 2 < (ε₁ ^ 2 / 4) * ‖w k‖ ^ 2 := by
    by_contra! hge; exact not_le_of_gt htot_lt (Finset.sum_le_sum fun k _ ↦ hge k)
  obtain ⟨k, hk⟩ := hex
  have hnn2 : 0 ≤ (ε₁ ^ 2 / 36) * ‖v k‖ ^ 2 := by positivity
  have hwk_ne : w k ≠ 0 := by
    intro h0
    simp only [h0, map_zero, sub_zero, norm_zero, zero_pow two_ne_zero, mul_zero,
      Finset.sum_const_zero, zero_add] at hk
    exact not_lt_of_ge hnn2 hk
  have hpos_wk : 0 < ‖w k‖ := norm_pos_iff.mpr hwk_ne
  refine ⟨idx k, (‖w k‖⁻¹ : ℂ) • w k, norm_smul_inv_norm hwk_ne, fun g hg ↦ ?_⟩
  obtain ⟨g₀, hg₀F, huV⟩ := hK_cov g hg
  let u : G := g₀⁻¹ * g
  have hgu : g = g₀ * u := by simp [u]
  have hu_disp : ‖ρ (idx k) u (w k) - w k‖ < (ε₁ / 2) * ‖w k‖ := by
    have hvk_le : ‖v k‖ ≤ 3 * ‖w k‖ := by
      have hsq' : ‖v k‖ ^ 2 ≤ (3 * ‖w k‖) ^ 2 := by
        nlinarith [show 0 < ε₁ ^ 2 / 36 by positivity,
          Finset.sum_nonneg (s := F₀) fun g₀ _ ↦ sq_nonneg ‖ρ (idx k) g₀ (w k) - w k‖]
      exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq'
    have hu_eq : ρ (idx k) u (w k) - w k =
        integratedOp (hρ (idx k)) (hcρ (idx k)) μ (A.translate u φ - φ) (v k) := by
      have htr := ((ρ (idx k)).toScalarCovariantRep (hρ (idx k))
        (hcρ (idx k))).integratedOperator_translate μ u φ
      dsimp only [w]
      rw [integratedOp_def, map_sub, sub_apply, htr, mul_apply_eq_comp, toScalarCovariantRep_group]
    have hL1_lt : ∫ s, ‖(A.translate u φ - φ) s‖ ∂μ < ε₁ / 12 := by
      simpa [TauCeti.CStarAction.ConvolutionAlgebra.norm_eq_integral_norm, φc, u] using hV_sub huV
    have h1 : ‖ρ (idx k) u (w k) - w k‖ ≤ (ε₁ / 12) * (3 * ‖w k‖) := by
      rw [hu_eq]
      exact ((ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right (norm_integratedOp_le (hρ (idx k)) (hcρ (idx k)) μ _)
          (norm_nonneg _))).trans (mul_le_mul hL1_lt.le hvk_le (norm_nonneg _) (by positivity))
    linarith [mul_lt_mul_of_pos_right (show ε₁ / 4 < ε₁ / 2 by linarith) hpos_wk]
  have hg₀_disp : ‖ρ (idx k) g₀ (w k) - w k‖ < (ε₁ / 2) * ‖w k‖ := by
    have hs := Finset.single_le_sum (f := fun g' ↦ ‖ρ (idx k) g' (w k) - w k‖ ^ 2)
      (fun _ _ ↦ sq_nonneg _) hg₀F
    exact (sq_lt_sq₀ (norm_nonneg _) (by positivity)).mp (by nlinarith)
  have hdecomp : ρ (idx k) g (w k) - w k =
      ρ (idx k) g₀ (ρ (idx k) u (w k) - w k) + (ρ (idx k) g₀ (w k) - w k) := by
    rw [hgu, map_mul, mul_apply_eq_comp, map_sub]; abel
  have htot_disp : ‖ρ (idx k) g (w k) - w k‖ < ‖w k‖ * ε := by
    have htr : ‖ρ (idx k) g (w k) - w k‖ ≤
        ‖ρ (idx k) u (w k) - w k‖ + ‖ρ (idx k) g₀ (w k) - w k‖ := by
      calc ‖ρ (idx k) g (w k) - w k‖
          = ‖ρ (idx k) g₀ (ρ (idx k) u (w k) - w k) + (ρ (idx k) g₀ (w k) - w k)‖ := by
            rw [hdecomp]
        _ ≤ ‖ρ (idx k) g₀ (ρ (idx k) u (w k) - w k)‖ + ‖ρ (idx k) g₀ (w k) - w k‖ := norm_add_le _ _
        _ = ‖ρ (idx k) u (w k) - w k‖ + ‖ρ (idx k) g₀ (w k) - w k‖ := by
            rw [(hρ (idx k)).norm_map]
    have hε₁_le : ε₁ ≤ ε := min_le_right _ _
    linarith [mul_le_mul_of_nonneg_right hε₁_le hpos_wk.le]
  rw [map_smul, ← smul_sub, norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hpos_wk.le,
    inv_mul_lt_iff₀ hpos_wk]
  exact htot_disp

/-- **Exact Trivial Weak Containment on Locally Compact Groups**:
`(trivial ℂ G ℂ).WeaklyContained ρ` holds if and only if `ρ.HasCompactAlmostInvariantVectors`. -/
theorem IsUnitary.weaklyContained_trivial_iff_hasCompactAlmostInvariantVectors
    {G H : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {ρ : ContRepresentation ℂ G H} (hρ : ρ.IsUnitary) (hcρ : ρ.IsStronglyContinuous) :
    (ContRepresentation.trivial ℂ G ℂ).WeaklyContained ρ ↔ ρ.HasCompactAlmostInvariantVectors := by
  refine ⟨fun hwc K hK ε hε ↦ ?_, HasCompactAlmostInvariantVectors.weaklyContained_trivial⟩
  obtain ⟨_, v, hv1, hvK⟩ :=
    IsUnitary.exists_compact_almostInvariant_of_weaklyContainedInFamily_trivial
      (fun _ : PUnit.{1} ↦ hρ) (fun _ : PUnit.{1} ↦ hcρ) ((weaklyContained_def _ _).mp hwc) hK hε
  exact ⟨v, hv1, hvK⟩

end LocallyCompactTrivialWeakContainment

/-! ### Spectral gap from the trivial representation, tempered dual, and Fell-closed ideals -/

section SpectralGapAndTempered

/-- **Spectral gap from the trivial representation** ($1 \not\prec \pi$): the scalar trivial
representation `ContRepresentation.trivial ℂ G ℂ` is not weakly contained in `π`. -/
def HasSpectralGapFromTrivial {G H : Type*} [Group G] [TopologicalSpace G]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] (π : ContRepresentation ℂ G H) : Prop :=
  ¬ (ContRepresentation.trivial ℂ G ℂ).WeaklyContained π

lemma hasSpectralGapFromTrivial_def {G H : Type*} [Group G] [TopologicalSpace G]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] (π : ContRepresentation ℂ G H) :
    π.HasSpectralGapFromTrivial = ¬ (ContRepresentation.trivial ℂ G ℂ).WeaklyContained π := by rfl

@[simp, grind =]
theorem hasSpectralGapFromTrivial_iff {G H : Type*} [Group G] [TopologicalSpace G]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] (π : ContRepresentation ℂ G H) :
    π.HasSpectralGapFromTrivial ↔ ¬ (ContRepresentation.trivial ℂ G ℂ).WeaklyContained π := Iff.rfl

/-- Unconditional implication: if a unitary representation `π` has no finite-set almost invariant
vectors, then `π.HasSpectralGapFromTrivial`. -/
theorem IsUnitary.hasSpectralGapFromTrivial_of_not_hasAlmostInvariantVectors
    {G H : Type*} [Group G] [TopologicalSpace G] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {π : ContRepresentation ℂ G H} (hπ : π.IsUnitary) (h : ¬ π.HasAlmostInvariantVectors) :
    π.HasSpectralGapFromTrivial :=
  fun hwc ↦ h (hπ.hasAlmostInvariantVectors_of_weaklyContained_trivial hwc)

/-- On discrete groups, `HasSpectralGapFromTrivial` is equivalent to `¬ HasAlmostInvariantVectors`
for unitary representations. -/
theorem IsUnitary.hasSpectralGapFromTrivial_iff_not_hasAlmostInvariantVectors
    {G H : Type*} [Group G] [TopologicalSpace G] [DiscreteTopology G]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {π : ContRepresentation ℂ G H} (hπ : π.IsUnitary) :
    π.HasSpectralGapFromTrivial ↔ ¬ π.HasAlmostInvariantVectors :=
  not_congr hπ.weaklyContained_trivial_iff_hasAlmostInvariantVectors

/-- On locally compact groups, `HasSpectralGapFromTrivial` is equivalent to
`¬ HasCompactAlmostInvariantVectors` for strongly continuous unitary representations. -/
theorem IsUnitary.hasSpectralGapFromTrivial_iff_not_hasCompactAlmostInvariantVectors
    {G H : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {π : ContRepresentation ℂ G H} (hπ : π.IsUnitary) (hcπ : π.IsStronglyContinuous) :
    π.HasSpectralGapFromTrivial ↔ ¬ π.HasCompactAlmostInvariantVectors :=
  not_congr (hπ.weaklyContained_trivial_iff_hasCompactAlmostInvariantVectors hcπ)

/-- Bridge to `ContRepresentation.HasSpectralGap`: if `π.HasSpectralGap`, then
`hπ.invariantsOrthogonal` satisfies `HasSpectralGapFromTrivial`. -/
theorem IsUnitary.hasSpectralGapFromTrivial_invariantsOrthogonal_of_hasSpectralGap
    {G H : Type*} [Group G] [TopologicalSpace G] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {π : ContRepresentation ℂ G H} (hπ : π.IsUnitary) (hgap : π.HasSpectralGap) :
    hπ.invariantsOrthogonal.HasSpectralGapFromTrivial :=
  (isUnitary_invariantsOrthogonal hπ).hasSpectralGapFromTrivial_of_not_hasAlmostInvariantVectors
    ((hasSpectralGap_iff_not_hasAlmostInvariantVectors π hπ).mp hgap)

/-- On discrete groups, `ContRepresentation.HasSpectralGap` is equivalent to
`hπ.invariantsOrthogonal.HasSpectralGapFromTrivial`. -/
theorem IsUnitary.hasSpectralGap_iff_hasSpectralGapFromTrivial_invariantsOrthogonal
    {G H : Type*} [Group G] [TopologicalSpace G] [DiscreteTopology G]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {π : ContRepresentation ℂ G H} (hπ : π.IsUnitary) :
    π.HasSpectralGap ↔ hπ.invariantsOrthogonal.HasSpectralGapFromTrivial := by
  rw [hasSpectralGap_iff_not_hasAlmostInvariantVectors π hπ,
    (isUnitary_invariantsOrthogonal hπ).hasSpectralGapFromTrivial_iff_not_hasAlmostInvariantVectors]

/-- Negative `[Nontrivial]` witness: `trivial ℂ G ℂ` never has spectral gap from itself. -/
theorem not_hasSpectralGapFromTrivial_trivial {G : Type*} [Group G] [TopologicalSpace G] :
    ¬ (ContRepresentation.trivial ℂ G ℂ).HasSpectralGapFromTrivial :=
  not_not.mpr (WeaklyContained.refl _)

/-- The sign representation `zmodTwoSignRep` on $\mathbb{C}$ has trivial invariant subspace. -/
@[simp, grind =]
theorem invariants_zmodTwoSignRep : zmodTwoSignRep.invariants = ⊥ := by
  refine le_antisymm (fun z hz ↦ ?_) bot_le
  have h1 := hz (Multiplicative.ofAdd (1 : ZMod 2))
  simp only [zmodTwoSignRep_apply, zmodTwoSign_ofAdd_one, neg_one_mul] at h1
  have htwo : (2 : ℂ) * z = 0 := by linear_combination -h1
  rw [Submodule.mem_bot]
  exact (mul_eq_zero.mp htwo).resolve_left two_ne_zero

/-- Positive `[Nontrivial]` witness: on `Multiplicative (ZMod 2)`, `zmodTwoSignRep` has spectral
gap from the trivial representation under any topology. -/
theorem hasSpectralGapFromTrivial_zmodTwoSignRep
    {τ : TopologicalSpace (Multiplicative (ZMod 2))} :
    @HasSpectralGapFromTrivial (Multiplicative (ZMod 2)) ℂ _ τ _ _ zmodTwoSignRep := by
  let _ : TopologicalSpace (Multiplicative (ZMod 2)) := τ
  refine isUnitary_zmodTwoSignRep.hasSpectralGapFromTrivial_of_not_hasAlmostInvariantVectors ?_
  intro haiv
  obtain ⟨v, hv1, hvF⟩ := (hasAlmostInvariantVectors_def zmodTwoSignRep).mp haiv
    {Multiplicative.ofAdd (1 : ZMod 2)} 1 zero_lt_one
  have h1 := hvF (Multiplicative.ofAdd (1 : ZMod 2)) (Finset.mem_singleton_self _)
  simp only [zmodTwoSignRep_apply, zmodTwoSign_ofAdd_one, neg_one_mul] at h1
  have hnorm : ‖-v - v‖ = 2 := by rw [show -v - v = (-2 : ℂ) • v by ring, norm_smul, hv1]; norm_num
  linarith

/-- On `Multiplicative (ZMod 2)`, `zmodTwoSignRep.hilbertTensor zmodTwoSignRep` fixes `1 ⊗ 1` and
therefore fails `HasSpectralGapFromTrivial`. -/
theorem not_hasSpectralGapFromTrivial_zmodTwoSignRep_hilbertTensor
    {τ : TopologicalSpace (Multiplicative (ZMod 2))} :
    ¬ @HasSpectralGapFromTrivial (Multiplicative (ZMod 2)) (HilbertTensor ℂ ℂ ℂ) _ τ _ _
      (zmodTwoSignRep.hilbertTensor zmodTwoSignRep) := by
  let _ : TopologicalSpace (Multiplicative (ZMod 2)) := τ
  rw [hasSpectralGapFromTrivial_iff, not_not]
  refine HasCompactAlmostInvariantVectors.weaklyContained_trivial fun K _ ε hε ↦ ?_
  refine ⟨HilbertTensor.tmul ℂ (1 : ℂ) (1 : ℂ), by simp, fun g _ ↦ ?_⟩
  have hsq : zmodTwoSign g * zmodTwoSign g = 1 := by
    rw [zmodTwoSign_def]; split_ifs <;> norm_num
  have hfix : (zmodTwoSignRep.hilbertTensor zmodTwoSignRep) g
      (HilbertTensor.tmul ℂ (1 : ℂ) (1 : ℂ)) = HilbertTensor.tmul ℂ (1 : ℂ) (1 : ℂ) := by
    rw [hilbertTensor_tmul, zmodTwoSignRep_apply, mul_one,
      show zmodTwoSign g = zmodTwoSign g • (1 : ℂ) by simp,
      HilbertTensor.smul_tmul, smul_smul, hsq, one_smul]
  rw [hfix, sub_self, norm_zero]; exact hε

/-- **Discrete series representation**: an irreducible unitary representation `π` that embeds
isometrically and $G$-equivariantly into `μ.leftRegular ℂ ℂ 2`. -/
def IsDiscreteSeries {G H : Type*} [Group G] [MeasurableSpace G] [MeasurableMul G]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] (μ : Measure G) [μ.IsMulLeftInvariant]
    (π : ContRepresentation ℂ G H) : Prop :=
  π.IsIrreducibleUnitary ∧
    ∃ U : H →ₗᵢ[ℂ] Lp ℂ 2 μ, ∀ (g : G) (v : H), U (π g v) = μ.leftRegular ℂ ℂ 2 g (U v)

lemma isDiscreteSeries_def {G H : Type*} [Group G] [MeasurableSpace G] [MeasurableMul G]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] (μ : Measure G) [μ.IsMulLeftInvariant]
    (π : ContRepresentation ℂ G H) :
    π.IsDiscreteSeries μ = (π.IsIrreducibleUnitary ∧
      ∃ U : H →ₗᵢ[ℂ] Lp ℂ 2 μ, ∀ (g : G) (v : H), U (π g v) = μ.leftRegular ℂ ℂ 2 g (U v)) := by
  rfl

@[simp, grind =]
theorem isDiscreteSeries_iff {G H : Type*} [Group G] [MeasurableSpace G] [MeasurableMul G]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] (μ : Measure G) [μ.IsMulLeftInvariant]
    (π : ContRepresentation ℂ G H) :
    π.IsDiscreteSeries μ ↔ π.IsIrreducibleUnitary ∧
      ∃ U : H →ₗᵢ[ℂ] Lp ℂ 2 μ, ∀ (g : G) (v : H), U (π g v) = μ.leftRegular ℂ ℂ 2 g (U v) :=
  Iff.rfl

/-- **Tempered representation**: a continuous representation weakly contained in
`μ.leftRegular ℂ ℂ 2`. -/
def IsTempered {G H : Type*} [Group G] [TopologicalSpace G] [MeasurableSpace G] [MeasurableMul G]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] (μ : Measure G) [μ.IsMulLeftInvariant]
    (π : ContRepresentation ℂ G H) : Prop :=
  π.WeaklyContained (μ.leftRegular ℂ ℂ 2)

lemma isTempered_def {G H : Type*} [Group G] [TopologicalSpace G] [MeasurableSpace G]
    [MeasurableMul G] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (μ : Measure G) [μ.IsMulLeftInvariant] (π : ContRepresentation ℂ G H) :
    π.IsTempered μ = π.WeaklyContained (μ.leftRegular ℂ ℂ 2) := by rfl

@[simp, grind =]
theorem isTempered_iff {G H : Type*} [Group G] [TopologicalSpace G] [MeasurableSpace G]
    [MeasurableMul G] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (μ : Measure G) [μ.IsMulLeftInvariant] (π : ContRepresentation ℂ G H) :
    π.IsTempered μ ↔ π.WeaklyContained (μ.leftRegular ℂ ℂ 2) := Iff.rfl

/-- Every discrete series representation is tempered. -/
theorem IsDiscreteSeries.isTempered {G H : Type*} [Group G] [TopologicalSpace G]
    [MeasurableSpace G] [MeasurableMul G] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {μ : Measure G} [μ.IsMulLeftInvariant] {π : ContRepresentation ℂ G H}
    (h : π.IsDiscreteSeries μ) : π.IsTempered μ :=
  let ⟨_, U, hU⟩ := h; WeaklyContained.of_isometry_intertwining U hU

/-- Negative `[Nontrivial]` witness: on infinite `Multiplicative ℤ` with counting measure, the
scalar trivial representation is not in the discrete series. -/
theorem not_isDiscreteSeries_trivial_int {m : MeasurableSpace (Multiplicative ℤ)}
    [@MeasurableMul (Multiplicative ℤ) m _] :
    ¬ @IsDiscreteSeries (Multiplicative ℤ) ℂ _ m _ _ _ (@Measure.count _ m) _
      (ContRepresentation.trivial ℂ (Multiplicative ℤ) ℂ) := by
  let _ : MeasurableSpace (Multiplicative ℤ) := m
  rintro ⟨_, U, hU⟩
  have hinv : U 1 ∈ ((Measure.count : Measure (Multiplicative ℤ)).leftRegular ℂ ℂ 2).invariants :=
    fun g ↦ by simpa using (hU g 1).symm
  rw [Measure.invariants_count_leftRegular (by norm_num)] at hinv
  have h0 : U 1 = 0 := hinv
  have hn : ‖U (1 : ℂ)‖ = 1 := by rw [U.norm_map, norm_one]
  rw [h0, norm_zero] at hn; exact zero_ne_one hn

/-- Positive `[Nontrivial]` witness: on any group with a probability left-invariant measure
(`μ Set.univ = 1`), the scalar trivial representation is in the discrete series. -/
theorem isDiscreteSeries_trivial_of_measure_univ_eq_one {G : Type*} [Group G]
    [MeasurableSpace G] [MeasurableMul G] (μ : Measure G) [μ.IsMulLeftInvariant]
    (hμ : μ Set.univ = 1) : (ContRepresentation.trivial ℂ G ℂ).IsDiscreteSeries μ := by
  refine ⟨isIrreducibleUnitary_trivial_complex G, ?_⟩
  have htop : μ Set.univ ≠ ⊤ := by rw [hμ]; exact ENNReal.one_ne_top
  let u₀ : Lp ℂ 2 μ := indicatorConstLp 2 MeasurableSet.univ htop (1 : ℂ)
  have hu₀_norm : ‖u₀‖ = 1 := by
    rw [norm_indicatorConstLp (by norm_num) (by norm_num)]; simp [Measure.real, hμ]
  let U : ℂ →ₗᵢ[ℂ] Lp ℂ 2 μ :=
    { toLinearMap := LinearMap.toSpanSingleton ℂ (Lp ℂ 2 μ) u₀
      norm_map' := fun z ↦ by simp [norm_smul, hu₀_norm] }
  refine ⟨U, fun g z ↦ ?_⟩
  have hfix : μ.leftRegular ℂ ℂ 2 g u₀ = u₀ := by
    refine Lp.ext ?_
    have hc : (u₀ : G → ℂ) =ᵐ[μ] Set.univ.indicator (fun _ ↦ (1 : ℂ)) := indicatorConstLp_coeFn
    filter_upwards [μ.coeFn_leftRegular (𝕜 := ℂ) 2 g u₀, hc,
      (measurePreserving_mul_left μ g⁻¹).quasiMeasurePreserving.ae_eq_comp hc] with x hx₁ hx₂ hx₃
    rw [hx₁]; dsimp only [Function.comp_apply] at hx₃; rw [hx₃, hx₂]; simp
  simp [U, map_smul, hfix]

end SpectralGapAndTempered

section FellClosedIdeals

universe u

/-- **Fell-closed subset of the unitary dual** $\widehat{G}$: contains every strongly continuous
irreducible unitary representation weakly contained in an indexed family of members of `S`. -/
def IsFellClosed {G : Type u} [Group G] [TopologicalSpace G]
    (S : ∀ {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H],
      ContRepresentation ℂ G H → Prop) : Prop :=
  ∀ {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (π : ContRepresentation ℂ G H), π.IsIrreducibleUnitary → π.IsStronglyContinuous →
    ∀ {ι : Type u} {F : ι → Type u} [∀ i, NormedAddCommGroup (F i)]
      [∀ i, InnerProductSpace ℂ (F i)] [∀ i, CompleteSpace (F i)]
      (ρ : ∀ i, ContRepresentation ℂ G (F i)),
      (∀ i, (ρ i).IsIrreducibleUnitary ∧ (ρ i).IsStronglyContinuous ∧ S (ρ i)) →
      π.WeaklyContainedInFamily ρ → S π

lemma isFellClosed_def {G : Type u} [Group G] [TopologicalSpace G]
    (S : ∀ {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H],
      ContRepresentation ℂ G H → Prop) :
    IsFellClosed S = ∀ {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
      [CompleteSpace H] (π : ContRepresentation ℂ G H),
      π.IsIrreducibleUnitary → π.IsStronglyContinuous →
      ∀ {ι : Type u} {F : ι → Type u} [∀ i, NormedAddCommGroup (F i)]
        [∀ i, InnerProductSpace ℂ (F i)] [∀ i, CompleteSpace (F i)]
        (ρ : ∀ i, ContRepresentation ℂ G (F i)),
        (∀ i, (ρ i).IsIrreducibleUnitary ∧ (ρ i).IsStronglyContinuous ∧ S (ρ i)) →
        π.WeaklyContainedInFamily ρ → S π := by rfl

@[grind =]
theorem isFellClosed_iff {G : Type u} [Group G] [TopologicalSpace G]
    (S : ∀ {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H],
      ContRepresentation ℂ G H → Prop) :
    IsFellClosed S ↔ ∀ {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
      [CompleteSpace H] (π : ContRepresentation ℂ G H),
      π.IsIrreducibleUnitary → π.IsStronglyContinuous →
      ∀ {ι : Type u} {F : ι → Type u} [∀ i, NormedAddCommGroup (F i)]
        [∀ i, InnerProductSpace ℂ (F i)] [∀ i, CompleteSpace (F i)]
        (ρ : ∀ i, ContRepresentation ℂ G (F i)),
        (∀ i, (ρ i).IsIrreducibleUnitary ∧ (ρ i).IsStronglyContinuous ∧ S (ρ i)) →
        π.WeaklyContainedInFamily ρ → S π := Iff.rfl

/-- Positive `[Nontrivial]` witness: the tempered dual `IsTempered μ` is unconditionally
Fell-closed. -/
theorem isFellClosed_isTempered {G : Type u} [Group G] [TopologicalSpace G]
    [MeasurableSpace G] [MeasurableMul G] (μ : Measure G) [μ.IsMulLeftInvariant] :
    IsFellClosed (G := G) (fun {_} [_] [_] [_] π ↦ π.IsTempered μ) := by
  intro H _ _ _ π _ _ ι F _ _ _ ρ hS hwc
  rw [isTempered_iff, weaklyContained_def]
  exact WeaklyContainedInFamily.trans hwc fun i ↦ by
    simpa only [isTempered_iff, weaklyContained_def] using (hS i).2.2

/-- **Irreducible support inclusion** ($\mathrm{supp}(\pi) \subseteq S$). -/
def SupportSubset {G : Type u} [Group G] [TopologicalSpace G]
    (S : ∀ {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H],
      ContRepresentation ℂ G H → Prop)
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (π : ContRepresentation ℂ G E) : Prop :=
  ∀ {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (σ : ContRepresentation ℂ G H),
    σ.IsIrreducibleUnitary → σ.IsStronglyContinuous → σ.WeaklyContained π → S σ

lemma supportSubset_def {G : Type u} [Group G] [TopologicalSpace G]
    (S : ∀ {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H],
      ContRepresentation ℂ G H → Prop)
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (π : ContRepresentation ℂ G E) :
    SupportSubset S π = ∀ {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
      [CompleteSpace H] (σ : ContRepresentation ℂ G H),
      σ.IsIrreducibleUnitary → σ.IsStronglyContinuous → σ.WeaklyContained π → S σ := by rfl

@[simp, grind =]
theorem supportSubset_iff {G : Type u} [Group G] [TopologicalSpace G]
    (S : ∀ {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H],
      ContRepresentation ℂ G H → Prop)
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (π : ContRepresentation ℂ G E) :
    SupportSubset S π ↔ ∀ {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
      [CompleteSpace H] (σ : ContRepresentation ℂ G H),
      σ.IsIrreducibleUnitary → σ.IsStronglyContinuous → σ.WeaklyContained π → S σ := Iff.rfl

/-- A representation `π` is **weakly equivalent to its irreducible support** when an indexed family
of strongly continuous irreducible unitary representations weakly contained in `π` weakly contains
`π`. -/
def IsWeaklyContainedInSupport {G : Type u} [Group G] [TopologicalSpace G]
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (π : ContRepresentation ℂ G E) : Prop :=
  ∃ (ι : Type u) (F : ι → Type u) (_ : ∀ i, NormedAddCommGroup (F i))
    (_ : ∀ i, InnerProductSpace ℂ (F i)) (_ : ∀ i, CompleteSpace (F i))
    (ρ : ∀ i, ContRepresentation ℂ G (F i)),
    (∀ i, (ρ i).IsIrreducibleUnitary ∧ (ρ i).IsStronglyContinuous ∧ (ρ i).WeaklyContained π) ∧
      π.WeaklyContainedInFamily ρ

lemma isWeaklyContainedInSupport_def {G : Type u} [Group G] [TopologicalSpace G]
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (π : ContRepresentation ℂ G E) :
    π.IsWeaklyContainedInSupport =
      ∃ (ι : Type u) (F : ι → Type u) (_ : ∀ i, NormedAddCommGroup (F i))
        (_ : ∀ i, InnerProductSpace ℂ (F i)) (_ : ∀ i, CompleteSpace (F i))
        (ρ : ∀ i, ContRepresentation ℂ G (F i)),
        (∀ i, (ρ i).IsIrreducibleUnitary ∧ (ρ i).IsStronglyContinuous ∧ (ρ i).WeaklyContained π) ∧
          π.WeaklyContainedInFamily ρ := by rfl

@[simp, grind =]
theorem isWeaklyContainedInSupport_iff {G : Type u} [Group G] [TopologicalSpace G]
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (π : ContRepresentation ℂ G E) :
    π.IsWeaklyContainedInSupport ↔
      ∃ (ι : Type u) (F : ι → Type u) (_ : ∀ i, NormedAddCommGroup (F i))
        (_ : ∀ i, InnerProductSpace ℂ (F i)) (_ : ∀ i, CompleteSpace (F i))
        (ρ : ∀ i, ContRepresentation ℂ G (F i)),
        (∀ i, (ρ i).IsIrreducibleUnitary ∧ (ρ i).IsStronglyContinuous ∧ (ρ i).WeaklyContained π) ∧
          π.WeaklyContainedInFamily ρ := Iff.rfl

/-- **Fell-closed ideal** in the unitary dual $\widehat{G}$. -/
def IsClosedIdeal {G : Type u} [Group G] [TopologicalSpace G]
    (S : ∀ {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H],
      ContRepresentation ℂ G H → Prop) : Prop :=
  IsFellClosed S ∧
    ∀ {H₁ H₂ : Type u} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
      [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
      (π : ContRepresentation ℂ G H₁) (ρ : ContRepresentation ℂ G H₂),
      π.IsIrreducibleUnitary → π.IsStronglyContinuous → S π →
      ρ.IsIrreducibleUnitary → ρ.IsStronglyContinuous → SupportSubset S (π.hilbertTensor ρ)

lemma isClosedIdeal_def {G : Type u} [Group G] [TopologicalSpace G]
    (S : ∀ {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H],
      ContRepresentation ℂ G H → Prop) :
    IsClosedIdeal S = (IsFellClosed S ∧
      ∀ {H₁ H₂ : Type u} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
        [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
        (π : ContRepresentation ℂ G H₁) (ρ : ContRepresentation ℂ G H₂),
        π.IsIrreducibleUnitary → π.IsStronglyContinuous → S π →
        ρ.IsIrreducibleUnitary → ρ.IsStronglyContinuous →
        SupportSubset S (π.hilbertTensor ρ)) := by rfl

@[grind =]
theorem isClosedIdeal_iff {G : Type u} [Group G] [TopologicalSpace G]
    (S : ∀ {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H],
      ContRepresentation ℂ G H → Prop) :
    IsClosedIdeal S ↔ IsFellClosed S ∧
      ∀ {H₁ H₂ : Type u} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
        [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
        (π : ContRepresentation ℂ G H₁) (ρ : ContRepresentation ℂ G H₂),
        π.IsIrreducibleUnitary → π.IsStronglyContinuous → S π →
        ρ.IsIrreducibleUnitary → ρ.IsStronglyContinuous →
        SupportSubset S (π.hilbertTensor ρ) := Iff.rfl

/-- **Support of Tensor in a Closed Ideal**: if `S` is a Fell-closed ideal in $\widehat{G}$ and
unitary representations admit weak containment in their irreducible supports, then
`SupportSubset S π` implies `SupportSubset S (π.hilbertTensor ρ)` for every unitary `ρ`. -/
theorem IsClosedIdeal.mem_support_hilbertTensor {G : Type u} [Group G] [TopologicalSpace G]
    {S : ∀ {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H],
      ContRepresentation ℂ G H → Prop}
    (hS : IsClosedIdeal S)
    (hsupp_all : ∀ {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      (τ : ContRepresentation ℂ G H),
      τ.IsUnitary → τ.IsStronglyContinuous → τ.IsWeaklyContainedInSupport)
    {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [InnerProductSpace ℂ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℂ E₂]
    {π : ContRepresentation ℂ G E₁} {ρ : ContRepresentation ℂ G E₂}
    (hπ : π.IsUnitary) (hρ : ρ.IsUnitary)
    (hπ_supp : π.IsWeaklyContainedInSupport) (hρ_supp : ρ.IsWeaklyContainedInSupport)
    (hπS : SupportSubset S π) : SupportSubset S (π.hilbertTensor ρ) := by
  intro H _ _ _ σ hσ_irr hcσ hσ_wc
  obtain ⟨ι, F₁, _, _, _, π', hπ'_irr, hπ'_wc⟩ := hπ_supp
  obtain ⟨κ, F₂, _, _, _, ρ', hρ'_irr, hρ'_wc⟩ := hρ_supp
  have hprod_wc := WeaklyContainedInFamily.hilbertTensor hπ hρ hπ'_wc hρ'_wc
  have hpair_supp : ∀ p : ι × κ, ((π' p.1).hilbertTensor (ρ' p.2)).IsWeaklyContainedInSupport :=
    fun p ↦ hsupp_all _ ((hπ'_irr p.1).1.2.1.hilbertTensor (hρ'_irr p.2).1.2.1)
      (IsStronglyContinuous.hilbertTensor (hπ'_irr p.1).1.2.1 (hρ'_irr p.2).1.2.1
        (hπ'_irr p.1).2.1 (hρ'_irr p.2).2.1)
  choose γ Hγ iN iI iC τ hτ_irr hτ_wc using hpair_supp
  have htot_wc : σ.WeaklyContainedInFamily (fun q : Σ p : ι × κ, γ p ↦ τ q.1 q.2) :=
    WeaklyContainedInFamily.trans ((weaklyContained_def _ _).mp hσ_wc) fun _ ↦
      WeaklyContainedInFamily.trans hprod_wc fun p ↦
        WeaklyContainedInFamily.mono (fun r : γ p ↦ (⟨p, r⟩ : Σ p' : ι × κ, γ p')) (hτ_wc p)
  refine hS.1 σ hσ_irr hcσ (fun q : Σ p : ι × κ, γ p ↦ τ q.1 q.2) (fun q ↦ ?_) htot_wc
  refine ⟨(hτ_irr q.1 q.2).1, (hτ_irr q.1 q.2).2.1, ?_⟩
  have hπ'S := hπS (π' q.1.1) (hπ'_irr q.1.1).1 (hπ'_irr q.1.1).2.1 (hπ'_irr q.1.1).2.2
  exact hS.2 (π' q.1.1) (ρ' q.1.2) (hπ'_irr q.1.1).1 (hπ'_irr q.1.1).2.1 hπ'S
    (hρ'_irr q.1.2).1 (hρ'_irr q.1.2).2.1 (τ q.1 q.2)
    (hτ_irr q.1 q.2).1 (hτ_irr q.1 q.2).2.1 (hτ_irr q.1 q.2).2.2

end FellClosedIdeals

end ContRepresentation
