/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.LipschitzMaxwellRegularity.DomainGeometry.BoundaryChart
public import PaperLib.Analysis.PDE.Homogenization.HConvergence
public import PaperLib.Probability.InteractingParticleSystem.ActivatedRandomWalk.LatticeShift

import PaperLib.Analysis.EllipticBoundarySystems.DomainRegularity
import PaperLib.Analysis.PDE.Homogenization.ErgodicMeshAveraging
import PaperLib.Analysis.PDE.Homogenization.OneDimHomogenization
import PaperLib.Analysis.PDE.Homogenization.StochasticHomogenization
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import TauCeti.Analysis.Sobolev.W1p.MeasurePreserving
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Function.Lp.Translation
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Ergodic $\mathbb{Z}^d$-Actions and Stochastic Homogenization of Difference Operators

Ergodic $\mathbb{Z}^d$-actions and their $L^1$ and lattice-shift characterizations, sharpness of
ergodicity for deterministic homogenization limits, the stochastic difference homogenization theorem
of Piatnitski and Remy (*SIAM J. Math. Anal.* 33(1), 53--83, 2001, Theorem 2.17), and
two-dimensional isotropy under ninety-degree lattice rotational equivariance.

## Main declarations

* `IsZdAction`, `isZdAction_def`, `isZdAction_iff`, `IsErgodicZdAction`, `isErgodicZdAction_def`,
  `isErgodicZdAction_iff`, `isErgodicZdAction_iff_ae_const_L1`.
* `isErgodicZdAction_latticeShift`, `isErgodicZdAction_infinitePi`,
  `not_exists_deterministic_hLimit_of_nonErgodic_bool`.
* `IsNearestNeighborCoercive`, `isNearestNeighborCoercive_def`, `isNearestNeighborCoercive_iff`,
  `piatnitski_remy_stochastic_difference_homogenization`, `rot90Z`, `rot90Z_def`, `rot90Z_apply`,
  `rot90Z_symm_apply`, `rot90R`, `rot90R_def`, `rot90R_apply`, `rot90R_symm_apply`,
  `isotropic_homogenization_of_rot90_equivariant`.

## References

* S. M. Kozlov, *Averaging of difference schemes*, Math. USSR-Sb. 57(2), 351--369, 1987.
* A. Piatnitski and E. Remy, *Homogenization of elliptic difference operators*, SIAM J. Math.
  Anal. 33(1), 53--83, 2001.
-/

public section
namespace EllipticHomogenization
noncomputable section

open Filter Function MeasureTheory PaperLib.EllipticHomogenization ProbabilityTheory Set TauCeti
  TopologicalSpace
open scoped Distributions ENNReal InnerProductSpace Matrix RealInnerProductSpace Topology

attribute [local instance] TauCeti.W1p0.instNormedAddCommGroup TauCeti.W1p0.instInnerProductSpace

section ErgodicZdAction

/-- A measurable $\mathbb{Z}^d$-action on a measurable space $(\Omega, \mathcal{F})$. -/
def IsZdAction {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] (T : (Fin d → ℤ) → Ω → Ω) : Prop :=
  (∀ k, Measurable (T k)) ∧ (∀ ω, T 0 ω = ω) ∧ ∀ x y ω, T (x + y) ω = T x (T y ω)

lemma isZdAction_def {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] (T : (Fin d → ℤ) → Ω → Ω) :
    IsZdAction T =
      ((∀ k, Measurable (T k)) ∧ (∀ ω, T 0 ω = ω) ∧ ∀ x y ω, T (x + y) ω = T x (T y ω)) := by
  rfl

@[simp, grind =] lemma isZdAction_iff {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {T : (Fin d → ℤ) → Ω → Ω} :
    IsZdAction T ↔
      (∀ k, Measurable (T k)) ∧ (∀ ω, T 0 ω = ω) ∧ ∀ x y ω, T (x + y) ω = T x (T y ω) := by
  exact Iff.rfl

/-- An ergodic $\mathbb{Z}^d$-action on a probability space $(\Omega, \mu)$. -/
def IsErgodicZdAction {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] (T : (Fin d → ℤ) → Ω → Ω)
    (μ : Measure Ω) : Prop :=
  IsProbabilityMeasure μ ∧ IsZdAction T ∧ (∀ k, MeasurePreserving (T k) μ μ) ∧
    ∀ s : Set Ω, MeasurableSet s → (∀ k, T k ⁻¹' s =ᵐ[μ] s) → μ s = 0 ∨ μ sᶜ = 0

lemma isErgodicZdAction_def {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (T : (Fin d → ℤ) → Ω → Ω) (μ : Measure Ω) :
    IsErgodicZdAction T μ =
      (IsProbabilityMeasure μ ∧ IsZdAction T ∧ (∀ k, MeasurePreserving (T k) μ μ) ∧
        ∀ s : Set Ω, MeasurableSet s → (∀ k, T k ⁻¹' s =ᵐ[μ] s) → μ s = 0 ∨ μ sᶜ = 0) := by
  rfl

@[simp, grind =] lemma isErgodicZdAction_iff {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {T : (Fin d → ℤ) → Ω → Ω} {μ : Measure Ω} :
    IsErgodicZdAction T μ ↔
      IsProbabilityMeasure μ ∧ IsZdAction T ∧ (∀ k, MeasurePreserving (T k) μ μ) ∧
        ∀ s : Set Ω, MeasurableSet s → (∀ k, T k ⁻¹' s =ᵐ[μ] s) → μ s = 0 ∨ μ sᶜ = 0 := by
  exact Iff.rfl

/-- **$L^1$ characterization of ergodic $\mathbb{Z}^d$-actions**: a measure-preserving
measurable $\mathbb{Z}^d$-action on a probability space is ergodic iff every almost-everywhere
$T$-invariant $L^1$ function is almost everywhere constant. -/
theorem isErgodicZdAction_iff_ae_const_L1 {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {T : (Fin d → ℤ) → Ω → Ω} {μ : Measure Ω} [hμ : IsProbabilityMeasure μ]
    (hact : IsZdAction T) (hmp : ∀ k, MeasurePreserving (T k) μ μ) :
    IsErgodicZdAction T μ ↔
      ∀ f : Ω → ℝ, Integrable f μ → (∀ k, (fun ω ↦ f (T k ω)) =ᵐ[μ] f) →
        ∃ K : ℝ, f =ᵐ[μ] fun _ ↦ K := by
  constructor
  · intro hErg f hf hinv
    have hwse := (PaperLib.MeasureTheory.isErgodicAddAction_iff_isWideSenseErgodicAddAction
      (fun k ↦ (hmp k).quasiMeasurePreserving)).mp (isErgodicAddAction_of_zdAction hErg.2.2.2)
    have harc_mem : MemLp (fun ω ↦ Real.arctan (f ω)) 2 μ :=
      MemLp.of_bound (Real.continuous_arctan.comp_aestronglyMeasurable hf.aestronglyMeasurable)
        (Real.pi / 2) (Eventually.of_forall fun ω ↦ by
          rw [Real.norm_eq_abs, abs_le]
          exact ⟨(Real.neg_pi_div_two_lt_arctan _).le, (Real.arctan_lt_pi_div_two _).le⟩)
    have harc_inv : ∀ k, (fun ω ↦ Real.arctan (f (T k ω))) =ᵐ[μ] fun ω ↦ Real.arctan (f ω) :=
      fun k ↦ (hinv k).mono fun ω hω ↦ congr_arg Real.arctan hω
    obtain ⟨c, hc⟩ := PaperLib.MeasureTheory.isWideSenseErgodicAddAction_iff.mp hwse harc_mem
      harc_inv
    obtain ⟨ω₀, hω₀⟩ := hc.exists
    refine ⟨f ω₀, hc.mono fun ω hω ↦ Real.arctan_injective (hω.trans hω₀.symm)⟩
  · intro hL1
    refine ⟨hμ, hact, hmp, fun s hs hinv ↦ ?_⟩
    let f : Ω → ℝ := s.indicator fun _ ↦ (1 : ℝ)
    have hf_int : Integrable f μ := (integrable_indicator_iff hs).mpr integrableOn_const
    have hf_inv : ∀ k, (fun ω ↦ f (T k ω)) =ᵐ[μ] f := fun k ↦ by
      filter_upwards [hinv k] with ω hω
      have hiff : T k ω ∈ s ↔ ω ∈ s := hω
      by_cases h1 : ω ∈ s
      · simp [f, h1, hiff.mpr h1]
      · simp [f, h1, mt hiff.mp h1]
    obtain ⟨K, hK⟩ := hL1 f hf_int hf_inv
    by_cases hK0 : K = 0
    · left
      have hae_not : ∀ᵐ ω ∂μ, ω ∉ s := hK.mono fun ω hω hm ↦ by
        have h1 : f ω = 1 := Set.indicator_of_mem hm _
        rw [h1, hK0] at hω
        exact one_ne_zero hω
      simpa using ae_iff.mp hae_not
    · right
      have hae_in : ∀ᵐ ω ∂μ, ω ∈ s := hK.mono fun ω hω ↦ by
        by_contra hm
        have h0 : f ω = 0 := Set.indicator_of_notMem hm _
        rw [h0] at hω
        exact hK0 hω.symm
      simpa [Set.compl_def] using ae_iff.mp hae_in

/-- Every ergodic lattice-shift measure on $\alpha^{\mathbb{Z}^d}$ defines an ergodic
$\mathbb{Z}^d$-action under `ProbabilityTheory.latticeShift`. -/
theorem isErgodicZdAction_latticeShift {d : ℕ} {α : Type*} [MeasurableSpace α]
    {ν : Measure ((Fin d → ℤ) → α)} (hν : IsErgodicLatticeShift d ν) :
    IsErgodicZdAction (fun k (ω : (Fin d → ℤ) → α) ↦ latticeShift k ω) ν := by
  refine ⟨hν.isProbabilityMeasure, ⟨measurable_latticeShift, latticeShift_zero,
    fun x y ω ↦ latticeShift_add x y ω⟩, (isLatticeShiftInvariant_iff _).mp
      hν.isLatticeShiftInvariant, fun s hs hinv ↦ ?_⟩
  let s' : Set ((Fin d → ℤ) → α) := ⋂ k : Fin d → ℤ, latticeShift k ⁻¹' s
  have hs' : MeasurableSet s' := MeasurableSet.iInter fun k ↦ measurable_latticeShift k hs
  have hs'_inv : ∀ h : Fin d → ℤ, latticeShift h ⁻¹' s' = s' := fun h ↦ by
    ext ω
    simp only [s', Set.mem_preimage, Set.mem_iInter, latticeShift_latticeShift]
    exact ⟨fun H m ↦ by simpa [sub_add_cancel] using H (m - h), fun H k ↦ H (k + h)⟩
  have hae : s' =ᵐ[ν] s := by
    have hall : ∀ᵐ ω ∂ν, ∀ k : Fin d → ℤ, (latticeShift k ω ∈ s) ↔ (ω ∈ s) :=
      ae_all_iff.mpr hinv
    filter_upwards [hall] with ω hω
    exact ⟨fun h ↦ (hω 0).mp (Set.mem_iInter.mp h 0),
      fun h ↦ Set.mem_iInter.mpr fun k ↦ (hω k).mpr h⟩
  have hmeas_eq : ν s = ν s' := measure_congr hae.symm
  rcases hν.measure_eq_zero_or_one hs' hs'_inv with h0 | h1
  · exact Or.inl (hmeas_eq.trans h0)
  · right
    have : IsProbabilityMeasure ν := hν.isProbabilityMeasure
    exact (prob_compl_eq_zero_iff hs).mpr (hmeas_eq.trans h1)

/-- For $d \ge 1$ and any probability law $\rho$, the spatial shift `latticeShift` is an ergodic
$\mathbb{Z}^d$-action on $\beta^{\mathbb{Z}^d}$ under `Measure.infinitePi (fun _ ↦ ρ)`. -/
theorem isErgodicZdAction_infinitePi {d : ℕ} [NeZero d] {β : Type*} [MeasurableSpace β]
    (ρ : Measure β) [IsProbabilityMeasure ρ] :
    IsErgodicZdAction (fun k (ω : (Fin d → ℤ) → β) ↦ latticeShift k ω)
      (Measure.infinitePi fun _ : Fin d → ℤ ↦ ρ) := by
  refine isErgodicZdAction_latticeShift ⟨inferInstance,
    measurePreserving_latticeShift_infinitePi ρ, fun s hs hinv ↦ ?_⟩
  let ν : Measure ((Fin d → ℤ) → Unit) := Measure.dirac fun _ ↦ ()
  have hν : IsErgodicLatticeShift d ν := isErgodicLatticeShift_dirac_const d ()
  let E : Set (((Fin d → ℤ) → Unit) × ((Fin d → ℤ) → β)) := Set.univ ×ˢ s
  have hE_meas : MeasurableSet E := MeasurableSet.univ.prod hs
  have hE_inv : ∀ h : Fin d → ℤ, prodLatticeShift h ⁻¹' E = E := fun h ↦ by
    ext ⟨a, b⟩
    simp only [E, Set.mem_preimage, prodLatticeShift_apply, Set.mem_prod, Set.mem_univ, true_and]
    exact Set.ext_iff.mp (hinv h) b
  have h01 := prod_infinitePi_ergodic_zero_one hν ρ hE_meas hE_inv
  have hprod : (ν.prod (Measure.infinitePi fun _ : Fin d → ℤ ↦ ρ)) E =
      Measure.infinitePi (fun _ : Fin d → ℤ ↦ ρ) s := by
    rw [Measure.prod_prod, show ν Set.univ = 1 by simp [ν], one_mul]
  simpa [hprod] using h01

private lemma bool_uniform_ae_eq {P : Bool → Prop}
    (h : ∀ᵐ ω ∂((1 / 2 : ℝ≥0∞) • Measure.dirac false + (1 / 2 : ℝ≥0∞) • Measure.dirac true), P ω) :
    P false ∧ P true := by
  let μ : Measure Bool := (1 / 2 : ℝ≥0∞) • Measure.dirac false + (1 / 2 : ℝ≥0∞) • Measure.dirac true
  have hnull : μ {ω | ¬ P ω} = 0 := ae_iff.mp h
  have hpt : ∀ b : Bool, P b := fun b ↦ by
    by_contra hb
    have hle : (1 / 2 : ℝ≥0∞) ≤ μ {ω | ¬ P ω} := by
      have hsub : ({b} : Set Bool) ⊆ {ω | ¬ P ω} := by simpa using hb
      refine le_trans ?_ (measure_mono hsub)
      cases b <;> simp [μ]
    rw [hnull] at hle
    norm_num at hle
  exact ⟨hpt false, hpt true⟩

/-- **Sharpness of ergodicity**: dropping ergodicity allows measurable, measure-preserving,
symmetric, uniformly bounded and coercive random lattice operators without any almost-sure
deterministic uniformly elliptic homogenized matrix. -/
theorem not_exists_deterministic_hLimit_of_nonErgodic_bool :
    let Ω := Bool
    let μ : Measure Ω :=
      (1 / 2 : ℝ≥0∞) • Measure.dirac false + (1 / 2 : ℝ≥0∞) • Measure.dirac true
    let T : (Fin 1 → ℤ) → Ω → Ω := fun _ ω ↦ ω
    let Q : Set (EuclideanSpace ℝ (Fin 1)) := Metric.ball 0 1
    let Λ := nearestNeighborStencil 1
    let A_st : Ω → Matrix Λ Λ ℝ := fun ω ↦
      if ω then (1 : Matrix Λ Λ ℝ) else (1 / 2 : ℝ) • (1 : Matrix Λ Λ ℝ)
    IsProbabilityMeasure μ ∧ IsZdAction T ∧ (∀ k, MeasurePreserving (T k) μ μ) ∧
      IsSymmetricStencil Λ ∧ ContainsCoordBasis Λ ∧
      (∀ i j : Λ, Measurable fun ω ↦ A_st ω i j) ∧ (∀ ω, (A_st ω).IsSymm) ∧
      (∀ ω i j, |A_st ω i j| ≤ 1) ∧
      (∀ ω (η : Λ → ℝ), (1 / 2 : ℝ) * ∑ r : Fin 1,
          (η ⟨Pi.single r 1, (containsCoordBasis_nearestNeighborStencil 1 r).1⟩ ^ 2 +
           η ⟨Pi.single r (-1), (containsCoordBasis_nearestNeighborStencil 1 r).2⟩ ^ 2) ≤
        ∑ i : Λ, ∑ j : Λ, A_st ω i j * η j * η i) ∧
      ¬ IsErgodicZdAction T μ ∧
      ¬ ∃ (A₀ : Matrix (Fin 1) (Fin 1) ℝ) (lam Lam : ℝ),
        TauCeti.PDE.UniformlyEllipticOn Q (fun _ ↦ A₀) lam Lam ∧
        ∀ᵐ ω ∂μ, IsHomogenizedMatrix Q Metric.isOpen_ball Λ (fun k ↦ A_st (T k ω)) A₀ := by
  classical
  intro Ω μ T Q Λ A_st
  have hμ_prob : IsProbabilityMeasure μ := ⟨by
    simp only [μ, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      measure_univ, mul_one, ENNReal.add_halves]⟩
  have hact : IsZdAction T := ⟨fun _ ↦ measurable_id, fun _ ↦ rfl, fun _ _ _ ↦ rfl⟩
  have hmp : ∀ k, MeasurePreserving (T k) μ μ := fun _ ↦ MeasurePreserving.id μ
  have hmeas : ∀ i j : Λ, Measurable fun ω ↦ A_st ω i j := fun _ _ ↦ Measurable.of_discrete
  have hsymm : ∀ ω, (A_st ω).IsSymm := fun ω ↦ by
    cases ω <;> ext i j <;> simp [A_st, Matrix.transpose_apply, Matrix.one_apply, eq_comm]
  have hbd : ∀ ω i j, |A_st ω i j| ≤ 1 := fun ω i j ↦ by
    cases ω <;> simp only [A_st, Bool.false_eq_true, ↓reduceIte, Matrix.smul_apply,
      Matrix.one_apply, smul_eq_mul] <;> split_ifs <;> norm_num
  have hcoerc : ∀ ω (η : Λ → ℝ), (1 / 2 : ℝ) * ∑ r : Fin 1,
      (η ⟨Pi.single r 1, (containsCoordBasis_nearestNeighborStencil 1 r).1⟩ ^ 2 +
       η ⟨Pi.single r (-1), (containsCoordBasis_nearestNeighborStencil 1 r).2⟩ ^ 2) ≤
      ∑ i : Λ, ∑ j : Λ, A_st ω i j * η j * η i := fun ω η ↦ by
    let ePos : Λ := ⟨Pi.single 0 1, (containsCoordBasis_nearestNeighborStencil 1 0).1⟩
    let eNeg : Λ := ⟨Pi.single 0 (-1), (containsCoordBasis_nearestNeighborStencil 1 0).2⟩
    have hne : ePos ≠ eNeg := fun h ↦ by
      have := congr_fun (congr_arg Subtype.val h) 0
      norm_num [ePos, eNeg] at this
    have huniv : (Finset.univ : Finset Λ) = {ePos, eNeg} := by
      ext i
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      rcases mem_nearestNeighborStencil.mp i.2 with ⟨r, hr | hr⟩ <;>
        rw [Subsingleton.elim r 0] at hr
      · exact Or.inl (Subtype.ext hr)
      · exact Or.inr (Subtype.ext hr)
    rw [Fintype.sum_unique, huniv, Finset.sum_pair hne]
    cases ω <;> simp [A_st, Finset.sum_pair hne, ePos, eNeg] <;>
      nlinarith [sq_nonneg (η ePos), sq_nonneg (η eNeg)]
  have hnot_erg : ¬ IsErgodicZdAction T μ := by
    intro hErg
    have h01 := hErg.2.2.2 {true} (measurableSet_singleton true)
      fun _ ↦ Eventually.of_forall fun _ ↦ Iff.rfl
    rcases h01 with h0 | h1
    · have ht : μ {true} = 1 / 2 := by simp [μ]
      rw [h0] at ht
      have ht' := congr_arg ENNReal.toReal ht
      norm_num at ht'
    · have hc : μ ({true}ᶜ) = 1 / 2 := by
        rw [show ({true}ᶜ : Set Bool) = {false} by ext b; cases b <;> simp]
        simp [μ]
      rw [h1] at hc
      have hc' := congr_arg ENNReal.toReal hc
      norm_num at hc'
  refine ⟨hμ_prob, hact, hmp, isSymmetricStencil_nearestNeighborStencil 1,
    containsCoordBasis_nearestNeighborStencil 1, hmeas, hsymm, hbd, hcoerc, hnot_erg, ?_⟩
  rintro ⟨A₀, lam, Lam, hEll₀, hae⟩
  obtain ⟨hF, hT⟩ := bool_uniform_ae_eq hae
  have h1 := discreteHConvergesOn_const_dim_one (α := 1) one_pos
  have h2 := discreteHConvergesOn_const_dim_one (α := 2) two_pos
  have hcoerc_gen : ∀ (ω : Ω) ⦃ε : ℝ⦄ (hε : 0 < ε), ε ≤ 1 → ∀ v : (Fin 1 → ℤ) → ℝ,
      IsSupportedOnGrid Q ε v →
      ((1 / 2 : ℝ) / (1 + ∑ i : Λ, ((∑ r : Fin 1, (i.1 r).natAbs : ℕ) : ℝ) ^ 2)) *
        discreteH10NormSq Q Λ Metric.isBounded_ball ε hε v ≤
        ε ^ 1 * ∑ k ∈ discreteClosureFinset Q Λ Metric.isBounded_ball hε,
          ∑ i : Λ, ∑ j : Λ, A_st ω i j * latticeDiffOp ε j.1 v k * latticeDiffOp ε i.1 v k :=
    fun ω ε hε _ v hv ↦ by
      simpa only [pow_one] using (discreteEnergy_coercive_of_nearestNeighbor Metric.isBounded_ball
        (isSymmetricStencil_nearestNeighborStencil 1) (containsCoordBasis_nearestNeighborStencil 1)
        hε (by norm_num : (0 : ℝ) < 1 / 2) (fun _ ↦ hcoerc ω)).2 v hv
  have hM_pos : 0 < (1 / 2 : ℝ) / (1 + ∑ i : Λ, ((∑ r : Fin 1, (i.1 r).natAbs : ℕ) : ℝ) ^ 2) :=
    div_pos (by norm_num)
      (add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
  have hA₀_1 : (1 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) = A₀ := by
    refine DiscreteHConvergesOn.eq_of_const h1
      (by simpa [T, A_st] using isHomogenizedMatrix_iff.mp hF) one_pos Subset.rfl
      ⟨0, Metric.mem_ball_self one_pos⟩ (isSymmetricStencil_nearestNeighborStencil 1)
      (containsCoordBasis_nearestNeighborStencil 1) hM_pos (hcoerc_gen false)
      (TauCeti.PDE.uniformlyEllipticOn_const_smul_one_self Q one_pos) hEll₀
  have hA₀_2 : (2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) = A₀ := by
    have h2' : DiscreteHConvergesOn Q Metric.isOpen_ball Λ (fun _ _ ↦ (1 : Matrix Λ Λ ℝ))
        (fun _ ↦ (2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) := by
      simpa only [div_self (two_ne_zero (α := ℝ)), one_smul] using h2
    refine DiscreteHConvergesOn.eq_of_const h2'
      (by simpa [T, A_st] using isHomogenizedMatrix_iff.mp hT) one_pos Subset.rfl
      ⟨0, Metric.mem_ball_self one_pos⟩ (isSymmetricStencil_nearestNeighborStencil 1)
      (containsCoordBasis_nearestNeighborStencil 1) hM_pos (hcoerc_gen true)
      (TauCeti.PDE.uniformlyEllipticOn_const_smul_one_self Q two_pos) hEll₀
  have h00 := congr_arg (fun M : Matrix (Fin 1) (Fin 1) ℝ ↦ M 0 0) (hA₀_1.trans hA₀_2.symm)
  norm_num at h00

end ErgodicZdAction

section StochasticHomogenization

/-- Nearest-neighbor quadratic coercivity predicate with constant $c_2$ on a finite stencil
$\Lambda \subseteq \mathbb{Z}^d$ containing the signed coordinate basis: for every $\eta : \Lambda
\to \mathbb{R}$, $c_2 \sum_{r=0}^{d-1} (\eta(e_r)^2 + \eta(-e_r)^2) \le \sum_{i, j \in \Lambda}
A_{ij} \eta_j \eta_i$. -/
def IsNearestNeighborCoercive {d : ℕ} (Λ : Finset (Fin d → ℤ)) (hΛ_basis : ContainsCoordBasis Λ)
    (c₂ : ℝ) (A : Matrix Λ Λ ℝ) : Prop :=
  ∀ η : Λ → ℝ,
    c₂ * ∑ r : Fin d,
      (η ⟨Pi.single r 1, (hΛ_basis r).1⟩ ^ 2 + η ⟨Pi.single r (-1), (hΛ_basis r).2⟩ ^ 2) ≤
    ∑ i : Λ, ∑ j : Λ, A i j * η j * η i

lemma isNearestNeighborCoercive_def {d : ℕ} (Λ : Finset (Fin d → ℤ))
    (hΛ_basis : ContainsCoordBasis Λ) (c₂ : ℝ) (A : Matrix Λ Λ ℝ) :
    IsNearestNeighborCoercive Λ hΛ_basis c₂ A =
      (∀ η : Λ → ℝ,
        c₂ * ∑ r : Fin d,
          (η ⟨Pi.single r 1, (hΛ_basis r).1⟩ ^ 2 + η ⟨Pi.single r (-1), (hΛ_basis r).2⟩ ^ 2) ≤
        ∑ i : Λ, ∑ j : Λ, A i j * η j * η i) := by
  rfl

@[simp, grind =] lemma isNearestNeighborCoercive_iff {d : ℕ} {Λ : Finset (Fin d → ℤ)}
    {hΛ_basis : ContainsCoordBasis Λ} {c₂ : ℝ} {A : Matrix Λ Λ ℝ} :
    IsNearestNeighborCoercive Λ hΛ_basis c₂ A ↔
      ∀ η : Λ → ℝ,
        c₂ * ∑ r : Fin d,
          (η ⟨Pi.single r 1, (hΛ_basis r).1⟩ ^ 2 + η ⟨Pi.single r (-1), (hΛ_basis r).2⟩ ^ 2) ≤
        ∑ i : Λ, ∑ j : Λ, A i j * η j * η i := by
  exact Iff.rfl

/-- **Piatnitski--Remy stochastic difference homogenization theorem** (*SIAM J. Math. Anal.*
33(1), 53--83, 2001, Theorem 2.17): for an ergodic $\mathbb{Z}^d$-action $T$ on a probability space
$(\Omega, \mu)$, a nonempty bounded Lipschitz domain $Q \subseteq \mathbb{R}^d$, a symmetric
finite stencil $\Lambda \subseteq \mathbb{Z}^d$ containing the signed coordinate basis, and a
measurable symmetric random conductivity matrix $\mathcal{A} : \Omega \to \mathbb{R}^{\Lambda \times
\Lambda}$ satisfying $\mu$-almost sure uniform entry bounds and nearest-neighbor coercivity, there
exists a deterministic symmetric uniformly elliptic matrix $A^0 \in \mathbb{R}^{d \times d}$ such
that $\mu$-almost surely $k \mapsto \mathcal{A}(T_k \omega)$ discretely $H$-converges on $Q$ to
$A^0$. -/
theorem piatnitski_remy_stochastic_difference_homogenization
    {d : ℕ} [NeZero d] {Ω : Type*} [MeasurableSpace Ω]
    {T : (Fin d → ℤ) → Ω → Ω} {μ : Measure Ω} (hErg : IsErgodicZdAction T μ)
    {Q : Set (EuclideanSpace ℝ (Fin d))} (_hQ_ne : Q.Nonempty)
    (hQ_lip : IsBoundedLipschitzDomain Q)
    {Λ : Finset (Fin d → ℤ)} (hΛ_symm : IsSymmetricStencil Λ)
    (hΛ_basis : ContainsCoordBasis Λ)
    {A_st : Ω → Matrix Λ Λ ℝ} (hA_meas : ∀ i j : Λ, Measurable fun ω ↦ A_st ω i j)
    (hA_symm : ∀ ω, (A_st ω).IsSymm)
    {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hA_bound : ∀ᵐ ω ∂μ, ∀ i j : Λ, |A_st ω i j| ≤ c₁)
    (hA_coerc : ∀ᵐ ω ∂μ, IsNearestNeighborCoercive Λ hΛ_basis c₂ (A_st ω)) :
    ∃ (A₀ : Matrix (Fin d) (Fin d) ℝ) (lam Lam : ℝ),
      A₀.IsSymm ∧ 0 < lam ∧ lam ≤ Lam ∧
        TauCeti.PDE.UniformlyEllipticOn Q (fun _ ↦ A₀) lam Lam ∧
        ∀ᵐ ω ∂μ, IsHomogenizedMatrix Q hQ_lip.isOpen Λ (fun k ↦ A_st (T k ω)) A₀ := by
  have : IsProbabilityMeasure μ := hErg.1
  exact exists_homogenized_matrix_of_ergodic_zdAction hErg.2.1.1 hErg.2.1.2.1 hErg.2.1.2.2
    hErg.2.2.1 hErg.2.2.2 hQ_lip hΛ_symm hΛ_basis hA_meas hA_symm hc₁ hc₂ hA_bound
    (hA_coerc.mono fun _ h ↦ isNearestNeighborCoercive_iff.mp h)

/-- Ninety-degree counterclockwise rotation automorphism of $\mathbb{Z}^2$: $(k_0, k_1) \mapsto
(-k_1, k_0)$. -/
def rot90Z : (Fin 2 → ℤ) ≃+ (Fin 2 → ℤ) where
  toFun k := ![-k 1, k 0]
  invFun k := ![k 1, -k 0]
  left_inv k := by ext r; fin_cases r <;> simp
  right_inv k := by ext r; fin_cases r <;> simp
  map_add' x y := by ext r; fin_cases r <;> simp; ring

lemma rot90Z_def (k : Fin 2 → ℤ) : rot90Z k = ![-k 1, k 0] := by rfl

@[simp, grind =] lemma rot90Z_apply (k : Fin 2 → ℤ) : rot90Z k = ![-k 1, k 0] := by rfl

@[simp, grind =] lemma rot90Z_symm_apply (k : Fin 2 → ℤ) : rot90Z.symm k = ![k 1, -k 0] := by rfl

/-- Ninety-degree counterclockwise linear isometry on $\mathbb{R}^2$: $(x_0, x_1) \mapsto
(-x_1, x_0)$. -/
def rot90R : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun x := WithLp.toLp 2 ![-x 1, x 0]
  invFun x := WithLp.toLp 2 ![x 1, -x 0]
  left_inv x := by ext r; fin_cases r <;> simp
  right_inv x := by ext r; fin_cases r <;> simp
  map_add' x y := by ext r; fin_cases r <;> simp; ring
  map_smul' c x := by ext r; fin_cases r <;> simp
  norm_map' x := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
      EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
    simp [Real.norm_eq_abs, sq_abs]; ring

lemma rot90R_def (x : EuclideanSpace ℝ (Fin 2)) :
    rot90R x = WithLp.toLp 2 ![-x 1, x 0] := by rfl

@[simp, grind =] lemma rot90R_apply (x : EuclideanSpace ℝ (Fin 2)) :
    rot90R x = WithLp.toLp 2 ![-x 1, x 0] := by rfl

@[simp, grind =] lemma rot90R_symm_apply (x : EuclideanSpace ℝ (Fin 2)) :
    rot90R.symm x = WithLp.toLp 2 ![x 1, -x 0] := by rfl

private lemma rot90R_gridPoint (ε : ℝ) (k : Fin 2 → ℤ) :
    rot90R (gridPoint ε k) = gridPoint ε (rot90Z k) := by
  ext r; fin_cases r <;> simp [gridPoint_apply]

private lemma ae_meshIndex_rot90R {ε : ℝ} (hε : 0 < ε) :
    ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin 2))),
      meshIndex ε (rot90R x) = rot90Z (meshIndex ε x) := by
  let N : Set (EuclideanSpace ℝ (Fin 2)) :=
    ⋃ m : ℤ, {x | ⟪x, EuclideanSpace.single (1 : Fin 2) 1⟫_ℝ = ε * ((m : ℝ) - 1 / 2)}
  have hN : volume N = 0 := measure_iUnion_null fun m ↦
    Measure.addHaar_setOf_inner_eq volume (by
      intro h0
      have := congr_fun (congr_arg WithLp.ofLp h0) 1
      simp [EuclideanSpace.single] at this) _
  rw [ae_iff]
  refine measure_mono_null (fun x hx ↦ ?_) hN
  rw [Set.mem_ofPred_eq] at hx
  by_contra hxN
  apply hx
  ext r
  fin_cases r
  · simp only [meshIndex_apply, rot90R_apply, rot90Z_apply]
    have hnot : ∀ m : ℤ, x 1 / ε + 1 / 2 ≠ (m : ℝ) := fun m hm ↦ by
      apply hxN
      refine Set.mem_iUnion.mpr ⟨m, ?_⟩
      simp only [Set.mem_ofPred_eq, EuclideanSpace.inner_single_right, conj_trivial, one_mul]
      field_simp [hε.ne'] at hm ⊢
      linarith
    have hlt_floor : (⌊x 1 / ε + 1 / 2⌋ : ℝ) < x 1 / ε + 1 / 2 :=
      lt_of_le_of_ne (Int.floor_le _) fun heq ↦ hnot ⌊x 1 / ε + 1 / 2⌋ heq.symm
    have hneg_add : (-x 1) / ε + 1 / 2 = -(x 1 / ε + 1 / 2) + 1 := by
      field_simp [hε.ne']; ring
    change ⌊(-x 1) / ε + 1 / 2⌋ = -⌊x 1 / ε + 1 / 2⌋
    rw [hneg_add, Int.floor_add_one]
    have hfloor_neg : ⌊-(x 1 / ε + 1 / 2)⌋ = -⌊x 1 / ε + 1 / 2⌋ - 1 := by
      apply Int.floor_eq_iff.mpr
      push_cast
      constructor <;> linarith [Int.lt_floor_add_one (x 1 / ε + 1 / 2)]
    omega
  · simp [meshIndex_apply]

private lemma ae_meshIndex_rot90R_symm {ε : ℝ} (hε : 0 < ε) :
    ∀ᵐ y ∂(volume : Measure (EuclideanSpace ℝ (Fin 2))),
      meshIndex ε (rot90R.symm y) = rot90Z.symm (meshIndex ε y) := by
  filter_upwards [(rot90R.symm.measurePreserving).quasiMeasurePreserving.ae
    (ae_meshIndex_rot90R hε)] with y hy
  have h1 : rot90Z (meshIndex ε (rot90R.symm y)) = meshIndex ε y := by
    calc rot90Z (meshIndex ε (rot90R.symm y))
        = meshIndex ε (rot90R (rot90R.symm y)) := hy.symm
      _ = meshIndex ε y := by rw [rot90R.apply_symm_apply]
  exact (rot90Z.symm_apply_apply _).symm.trans (congr_arg rot90Z.symm h1)

private lemma memLp_meshExtend_ball2 {R ε : ℝ} (hε : 0 < ε) (g : (Fin 2 → ℤ) → ℝ) :
    MemLp (meshExtend ε g) 2 (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R)) := by
  let Q := Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R
  let B : ℤ := ⌈(|R| + ε) / ε⌉
  have hfin : Set.Finite (Set.univ.pi fun _ : Fin 2 ↦ Set.Icc (-B) B) :=
    Set.Finite.pi fun _ ↦ Set.finite_Icc (-B) B
  have : IsFiniteMeasure (volume.restrict Q) :=
    ⟨by
      rw [Measure.restrict_apply_univ]
      exact (Metric.isBounded_ball (x := (0 : EuclideanSpace ℝ (Fin 2))) (r := R)).measure_lt_top⟩
  refine MemLp.of_bound (measurable_meshExtend ε g).aestronglyMeasurable
    (∑ k ∈ hfin.toFinset, |g k|)
    (ae_restrict_of_forall_mem Metric.isOpen_ball.measurableSet fun x hx ↦ ?_)
  have hx_norm : ‖x‖ < R := by simpa [Q, Metric.mem_ball, dist_zero_right] using hx
  have hB_ge : (|R| + ε) / ε ≤ (B : ℝ) := Int.le_ceil _
  have hm : meshIndex ε x ∈ hfin.toFinset := hfin.mem_toFinset.mpr fun r _ ↦ by
    have hxr : |x r| ≤ |R| :=
      ((Real.norm_eq_abs _).symm.trans_le (PiLp.norm_apply_le x r)).trans
        (hx_norm.le.trans (le_abs_self R))
    have hup : (meshIndex ε x r : ℝ) ≤ B := (Int.floor_le _).trans <| le_trans (by
      rw [show x r / ε + 1 / 2 = (x r + ε / 2) / ε by field_simp [hε.ne']]
      exact div_le_div_of_nonneg_right (by linarith [(abs_le.mp hxr).2]) hε.le) hB_ge
    have hlow : -(B : ℝ) ≤ (meshIndex ε x r : ℝ) := le_trans (by
      calc -(B : ℝ) ≤ -(|R| + ε) / ε := (neg_le_neg hB_ge).trans_eq (neg_div _ _).symm
        _ ≤ (x r - ε / 2) / ε := div_le_div_of_nonneg_right (by linarith [(abs_le.mp hxr).1]) hε.le
        _ = x r / ε + 1 / 2 - 1 := by field_simp [hε.ne']; ring) (Int.sub_one_lt_floor _).le
    exact ⟨by exact_mod_cast hlow, by exact_mod_cast hup⟩
  rw [Real.norm_eq_abs, meshExtend_def]
  exact Finset.single_le_sum (fun k _ ↦ abs_nonneg (g k)) hm

private lemma discreteL2NormSq_le_sixteen_mul_setIntegral_ball2 {R ε : ℝ} (hε : 0 < ε) (hεR : ε < R)
    (g : (Fin 2 → ℤ) → ℝ) :
    discreteL2NormSq (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R) Metric.isBounded_ball ε hε g ≤
      16 * ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R, (meshExtend ε g x) ^ 2 := by
  let Q := Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R
  let S := discreteGridFinset Q Metric.isBounded_ball hε
  let lo (m : ℤ) : ℝ :=
    if 0 < m then ε * m - ε / 2 else if m < 0 then ε * m + ε / 4 else 0
  let hi (m : ℤ) : ℝ :=
    if 0 < m then ε * m - ε / 4 else if m < 0 then ε * m + ε / 2 else ε / 4
  let qCell (k : Fin 2 → ℤ) : Set (EuclideanSpace ℝ (Fin 2)) :=
    {x | ∀ r : Fin 2, lo (k r) ≤ x r ∧ x r < hi (k r)}
  have hmeas_q : ∀ k, MeasurableSet (qCell k) := fun k ↦ by
    have heq : qCell k = ⋂ r : Fin 2, (fun x : EuclideanSpace ℝ (Fin 2) ↦ x r) ⁻¹'
        Set.Ico (lo (k r)) (hi (k r)) := by
      ext x; simp [qCell]
    rw [heq]
    exact MeasurableSet.iInter fun r ↦
      (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) r).measurable measurableSet_Ico
  have hsub_cell : ∀ k, qCell k ⊆ gridCell ε k := fun k x hx ↦ by
    rw [mem_gridCell]; intro r; have hxr := hx r; dsimp only [lo, hi] at hxr
    split_ifs at hxr with hp hn
    · constructor <;> linarith [hxr.1, hxr.2]
    · constructor <;> linarith [hxr.1, hxr.2]
    · have hk0 : k r = 0 := by omega
      rw [hk0]; simp only [Int.cast_zero, mul_zero]; constructor <;> linarith [hxr.1, hxr.2]
  have hvol_q : ∀ k, volume (qCell k) = ENNReal.ofReal (ε ^ 2 / 16) := fun k ↦ by
    have hpre : (@WithLp.toLp 2 (Fin 2 → ℝ)) ⁻¹' qCell k =
        Set.univ.pi fun r : Fin 2 ↦ Set.Ico (lo (k r)) (hi (k r)) := by
      ext y; simp [qCell]
    rw [← (PiLp.volume_preserving_toLp (Fin 2)).measure_preimage (hmeas_q k).nullMeasurableSet,
      hpre, Real.volume_pi_Ico]
    have hlen : ∀ m : ℤ, hi m - lo m = ε / 4 := fun m ↦ by
      dsimp only [lo, hi]; split_ifs <;> ring
    simp only [Fin.prod_univ_two, hlen, ← ENNReal.ofReal_mul (by positivity : 0 ≤ ε / 4)]
    congr 1; ring
  have hsub_Q : ∀ k ∈ S, qCell k ⊆ Q := fun k hk x hx ↦ by
    have hgp_norm : (ε * (k 0 : ℝ)) ^ 2 + (ε * (k 1 : ℝ)) ^ 2 < R ^ 2 := by
      have hkm : ‖gridPoint ε k‖ < R := by
        simpa [Q, Metric.mem_ball, dist_zero_right] using
          mem_discreteGrid.mp (mem_discreteGridFinset.mp hk)
      have hb : ‖gridPoint ε k‖ ^ 2 < R ^ 2 :=
        (sq_lt_sq₀ (norm_nonneg _) (hε.trans hεR).le).mpr hkm
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at hb
      simpa only [gridPoint_apply, Real.norm_eq_abs, sq_abs] using hb
    have hcoord : ∀ r : Fin 2, (k r = 0 → |x r| ≤ ε / 4) ∧
        (k r ≠ 0 → |x r| ≤ |ε * (k r : ℝ)| - ε / 4 ∧ 0 ≤ |ε * (k r : ℝ)| - ε / 4 ∧
          ε ≤ |ε * (k r : ℝ)|) := fun r ↦ by
      have hxr := hx r; dsimp only [lo, hi] at hxr
      refine ⟨fun hk0 ↦ ?_, fun hk0 ↦ ?_⟩
      · simp only [hk0, lt_self_iff_false, ↓reduceIte] at hxr
        rw [abs_le]; constructor <;> linarith [hxr.1, hxr.2]
      · rcases lt_trichotomy (k r) 0 with hlt | heq0 | hgt
        · have hk1 : (k r : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hlt
          simp only [not_lt.mpr hlt.le, ↓reduceIte, hlt] at hxr
          have hneg : ε * (k r : ℝ) < 0 := by nlinarith
          rw [abs_of_neg hneg, abs_le]
          refine ⟨⟨by nlinarith, by nlinarith⟩, by nlinarith, by nlinarith⟩
        · exact absurd heq0 hk0
        · have hk1 : (1 : ℝ) ≤ (k r : ℝ) := by exact_mod_cast hgt
          simp only [hgt, ↓reduceIte] at hxr
          have hpos : 0 < ε * (k r : ℝ) := by nlinarith
          rw [abs_of_pos hpos, abs_le]
          refine ⟨⟨by nlinarith, by nlinarith⟩, by nlinarith, by nlinarith⟩
    have hx_sq_lt : (x 0) ^ 2 + (x 1) ^ 2 < R ^ 2 := by
      have hx_eq : ∀ r : Fin 2, (x r) ^ 2 = |x r| ^ 2 := fun r ↦ (sq_abs (x r)).symm
      rw [hx_eq 0, hx_eq 1]
      by_cases h0 : k 0 = 0 <;> by_cases h1 : k 1 = 0
      · have a0 := (hcoord 0).1 h0; have a1 := (hcoord 1).1 h1
        have hs0 := pow_le_pow_left₀ (abs_nonneg _) a0 2
        have hs1 := pow_le_pow_left₀ (abs_nonneg _) a1 2
        have hεR_sq : ε ^ 2 < R ^ 2 := (sq_lt_sq₀ hε.le (hε.trans hεR).le).mpr hεR
        nlinarith
      · have a0 := (hcoord 0).1 h0; obtain ⟨a1, b1, c1⟩ := (hcoord 1).2 h1
        have hs0 := pow_le_pow_left₀ (abs_nonneg _) a0 2
        have hs1 := pow_le_pow_left₀ (abs_nonneg _) a1 2
        nlinarith [sq_abs (ε * (k 0 : ℝ)), sq_abs (ε * (k 1 : ℝ)), sq_nonneg (ε * (k 0 : ℝ))]
      · obtain ⟨a0, b0, c0⟩ := (hcoord 0).2 h0; have a1 := (hcoord 1).1 h1
        have hs0 := pow_le_pow_left₀ (abs_nonneg _) a0 2
        have hs1 := pow_le_pow_left₀ (abs_nonneg _) a1 2
        nlinarith [sq_abs (ε * (k 0 : ℝ)), sq_abs (ε * (k 1 : ℝ)), sq_nonneg (ε * (k 1 : ℝ))]
      · obtain ⟨a0, b0, _⟩ := (hcoord 0).2 h0; obtain ⟨a1, b1, _⟩ := (hcoord 1).2 h1
        have hs0 := pow_le_pow_left₀ (abs_nonneg _) (a0.trans (sub_le_self _ (by positivity))) 2
        have hs1 := pow_le_pow_left₀ (abs_nonneg _) (a1.trans (sub_le_self _ (by positivity))) 2
        nlinarith [sq_abs (ε * (k 0 : ℝ)), sq_abs (ε * (k 1 : ℝ))]
    rw [Metric.mem_ball, dist_zero_right]
    rw [← sq_lt_sq₀ (norm_nonneg _) (hε.trans hεR).le, EuclideanSpace.norm_sq_eq,
      Fin.sum_univ_two]
    simpa [Real.norm_eq_abs, sq_abs] using hx_sq_lt
  have hint_Q : IntegrableOn (fun x ↦ (meshExtend ε g x) ^ 2) Q volume :=
    (memLp_two_iff_integrable_sq (measurable_meshExtend ε g).aestronglyMeasurable).mp
      (memLp_meshExtend_ball2 hε g)
  have hsum_int : ∑ k ∈ S, (ε ^ 2 / 16) * (g k) ^ 2 ≤ ∫ x in Q, (meshExtend ε g x) ^ 2 := by
    calc ∑ k ∈ S, (ε ^ 2 / 16) * (g k) ^ 2
        = ∑ k ∈ S, ∫ x in qCell k, (meshExtend ε g x) ^ 2 := Finset.sum_congr rfl fun k _ ↦ by
          rw [setIntegral_congr_fun (hmeas_q k) fun x hx ↦ by
              rw [meshExtend_def, (mem_gridCell_iff_meshIndex_eq hε x k).mp (hsub_cell k hx)],
            setIntegral_const, smul_eq_mul, Measure.real, hvol_q k,
            ENNReal.toReal_ofReal (by positivity), mul_comm]
      _ = ∫ x in ⋃ k ∈ S, qCell k, (meshExtend ε g x) ^ 2 :=
          (integral_biUnion_finset S (fun k _ ↦ hmeas_q k) (fun k₁ _ k₂ _ hne ↦
            (pairwiseDisjoint_gridCell hε hne).mono (hsub_cell k₁) (hsub_cell k₂))
            fun k hk ↦ hint_Q.mono_set (hsub_Q k hk)).symm
      _ ≤ ∫ x in Q, (meshExtend ε g x) ^ 2 :=
          setIntegral_mono_set hint_Q (Eventually.of_forall fun _ ↦ sq_nonneg _)
            (Eventually.of_forall (Set.iUnion₂_subset hsub_Q))
  rw [discreteL2NormSq_def]
  linarith [Finset.mul_sum S (fun k ↦ (g k) ^ 2) (ε ^ 2 / 16)]

private def r90Mat : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![0, -1], ![1, 0]]

private lemma r90Mat_mulVec (v : EuclideanSpace ℝ (Fin 2)) :
    r90Mat *ᵥ v.ofLp = (rot90R v).ofLp := by
  ext r; fin_cases r <;> simp [r90Mat, Matrix.mulVec, dotProduct]

private lemma r90Mat_quad (A₀ : Matrix (Fin 2) (Fin 2) ℝ) (v w : EuclideanSpace ℝ (Fin 2)) :
    v.ofLp ⬝ᵥ ((r90Matᵀ * A₀ * r90Mat) *ᵥ w.ofLp) =
      (rot90R v).ofLp ⬝ᵥ (A₀ *ᵥ (rot90R w).ofLp) := by
  rw [← r90Mat_mulVec v, ← r90Mat_mulVec w, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]

private lemma rot90Z_cube_eq (z : Fin 2 → ℤ) :
    rot90Z (rot90Z (rot90Z z)) = rot90Z.symm z := by
  ext r; fin_cases r <;> simp

private lemma memLp_meshExtend_latticeDiffOp_ball2_bound {R : ℝ} (hR : 0 < R)
    {Λ : Finset (Fin 2 → ℤ)} (hΛ_symm : IsSymmetricStencil Λ)
    (hΛ_basis : ContainsCoordBasis Λ) {B' : (Fin 2 → ℤ) → Matrix Λ Λ ℝ} {c₂ : ℝ}
    (hc₂ : 0 < c₂)
    (hcoerc : ∀ k (η : Λ → ℝ), c₂ * ∑ r : Fin 2,
      (η ⟨Pi.single r 1, (hΛ_basis r).1⟩ ^ 2 + η ⟨Pi.single r (-1), (hΛ_basis r).2⟩ ^ 2) ≤
      ∑ i : Λ, ∑ j : Λ, B' k i j * η j * η i)
    {f : Lp ℝ 2 (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R))}
    {f_rot u_rot : ℝ → (Fin 2 → ℤ) → ℝ}
    (hf_conv : Tendsto (fun ε ↦ eLpNorm (fun x ↦ meshExtend ε (f_rot ε) x - f x) 2
      (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R))) (𝓝[>] 0) (𝓝 0))
    (hu_ev : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      IsSupportedOnGrid (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R) ε (u_rot ε) ∧
        ∀ k ∈ discreteGrid (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R) ε,
          discreteDivOp ε Λ B' (u_rot ε) k = f_rot ε k)
    (r : Fin 2) :
    ∃ M₀ : ℝ, 0 ≤ M₀ ∧ ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ (_hε : 0 < ε),
      eLpNorm (meshExtend ε (latticeDiffOp ε (Pi.single r 1) (u_rot ε))) 2 volume ≤
        ENNReal.ofReal M₀ := by
  let Q := Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R
  let M_st : ℝ := 1 + ∑ i : Λ, ((∑ s : Fin 2, (i.1 s).natAbs : ℕ) : ℝ) ^ 2
  let c₂' : ℝ := c₂ / M_st
  have hc₂' : 0 < c₂' := div_pos hc₂
    (add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
  let C_disc : ℝ := (2 * R + 1) / c₂'
  have hC_disc_nn : 0 ≤ C_disc := by positivity
  let M₀ : ℝ := 4 * C_disc * (1 + ‖f‖)
  have hM₀_nn : 0 ≤ M₀ := by positivity
  refine ⟨M₀, hM₀_nn, ?_⟩
  filter_upwards [Ioo_mem_nhdsGT (lt_min hR one_pos), hu_ev,
    ENNReal.tendsto_nhds_zero.mp hf_conv 1 one_pos] with ε ⟨hε0, hε_min⟩ ⟨hu_s, hu_e⟩ hf1
  intro _
  have hεR : ε < R := hε_min.trans_le (min_le_left _ _)
  have hε1 : ε ≤ 1 := (hε_min.trans_le (min_le_right _ _)).le
  have hB'_coerc : ∀ v : (Fin 2 → ℤ) → ℝ, IsSupportedOnGrid Q ε v →
      c₂' * discreteH10NormSq Q Λ Metric.isBounded_ball ε hε0 v ≤
        ε ^ 2 * ∑ k ∈ discreteClosureFinset Q Λ Metric.isBounded_ball hε0,
          ∑ i : Λ, ∑ j : Λ, B' k i j * latticeDiffOp ε j.1 v k * latticeDiffOp ε i.1 v k :=
    fun v hv ↦ (discreteEnergy_coercive_of_nearestNeighbor Metric.isBounded_ball hΛ_symm
      hΛ_basis hε0 hc₂ hcoerc).2 v hv
  let H := discreteH10NormSq Q Λ Metric.isBounded_ball ε hε0 (u_rot ε)
  have hH_nn : 0 ≤ H := mul_nonneg (pow_nonneg hε0.le 2)
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hf_le : (eLpNorm (meshExtend ε (f_rot ε)) 2 (volume.restrict Q)).toReal ≤ 1 + ‖f‖ := by
    have hadd : eLpNorm (meshExtend ε (f_rot ε)) 2 (volume.restrict Q) ≤
        ENNReal.ofReal (1 + ‖f‖) := by
      rw [show meshExtend ε (f_rot ε) = (fun x ↦ meshExtend ε (f_rot ε) x - f x) + f by
        ext x; simp]
      refine (eLpNorm_add_le one_le_two).trans ?_
      rw [ENNReal.ofReal_add zero_le_one (norm_nonneg f), ENNReal.ofReal_one,
        ← ENNReal.ofReal_toReal (Lp.memLp f).eLpNorm_lt_top.ne, ← Lp.norm_def]
      exact add_le_add hf1 le_rfl
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hadd).trans_eq
      (ENNReal.toReal_ofReal (by positivity))
  have hF_le : discreteL2NormSq Q Metric.isBounded_ball ε hε0 (f_rot ε) ≤
      16 * (1 + ‖f‖) ^ 2 := by
    have h1 := discreteL2NormSq_le_sixteen_mul_setIntegral_ball2 hε0 hεR (f_rot ε)
    have h2 : ∫ x in Q, (meshExtend ε (f_rot ε) x) ^ 2 =
        (eLpNorm (meshExtend ε (f_rot ε)) 2 (volume.restrict Q)).toReal ^ 2 := by
      have hm := memLp_meshExtend_ball2 (R := R) hε0 (f_rot ε)
      rw [← Lp.norm_toLp _ hm, ← Lp.integral_norm_sq_eq_norm_sq]
      exact integral_congr_ae (hm.coeFn_toLp.mono fun x hx ↦ by
        simp [hx, Real.norm_eq_abs, sq_abs])
    rw [h2] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ ENNReal.toReal_nonneg hf_le 2) (by norm_num))
  have hH_le : H ≤ M₀ ^ 2 := by
    have hcancel : H ≤ C_disc ^ 2 * discreteL2NormSq Q Metric.isBounded_ball ε hε0 (f_rot ε) := by
      by_cases hH0 : H = 0
      · rw [hH0]; exact mul_nonneg (sq_nonneg _)
          (mul_nonneg (pow_nonneg hε0.le 2) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
      have hH_pos : 0 < H := lt_of_le_of_ne hH_nn (Ne.symm hH0)
      have hpair : c₂' * H ≤ ε ^ 2 * ∑ k ∈ discreteGridFinset Q Metric.isBounded_ball hε0,
          f_rot ε k * u_rot ε k := (hB'_coerc (u_rot ε) hu_s).trans <| by
        rw [← sum_discreteDivOp_mul_eq hΛ_symm Metric.isBounded_ball hε0 B' (u_rot ε) hu_s]
        exact le_of_eq (congr_arg (ε ^ 2 * ·) (Finset.sum_congr rfl fun k hk ↦ by
          rw [hu_e k (mem_discreteGridFinset.mp hk)]))
      have hcs : (ε ^ 2 * ∑ k ∈ discreteGridFinset Q Metric.isBounded_ball hε0,
            f_rot ε k * u_rot ε k) ^ 2 ≤
          discreteL2NormSq Q Metric.isBounded_ball ε hε0 (f_rot ε) *
            discreteL2NormSq Q Metric.isBounded_ball ε hε0 (u_rot ε) := by
        rw [discreteL2NormSq_def, discreteL2NormSq_def, mul_pow]
        exact (mul_le_mul_of_nonneg_left (Finset.sum_mul_sq_le_sq_mul_sq _ (f_rot ε) (u_rot ε))
          (sq_nonneg _)).trans_eq (by ring)
      have hpoin := discreteL2NormSq_le_mul_discreteH10NormSq hR Subset.rfl Metric.isBounded_ball
        hΛ_symm hΛ_basis hε0 hε1 hu_s
      have hsq := (pow_le_pow_left₀ (mul_nonneg hc₂'.le hH_nn) hpair 2).trans <| hcs.trans <|
        mul_le_mul_of_nonneg_left hpoin
          (mul_nonneg (pow_nonneg hε0.le 2) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
      have hfin : c₂' ^ 2 * H ≤ (2 * R + 1) ^ 2 *
          discreteL2NormSq Q Metric.isBounded_ball ε hε0 (f_rot ε) :=
        le_of_mul_le_mul_right (by linarith [show c₂' ^ 2 * H * H = (c₂' * H) ^ 2 by ring]) hH_pos
      dsimp only [C_disc]; rw [div_pow, div_mul_eq_mul_div]
      exact (le_div_iff₀ (pow_pos hc₂' 2)).mpr (by linarith)
    refine hcancel.trans ?_
    calc C_disc ^ 2 * discreteL2NormSq Q Metric.isBounded_ball ε hε0 (f_rot ε)
        ≤ C_disc ^ 2 * (16 * (1 + ‖f‖) ^ 2) := mul_le_mul_of_nonneg_left hF_le (sq_nonneg _)
      _ = M₀ ^ 2 := by dsimp [M₀]; ring
  let T := discreteClosureFinset Q Λ Metric.isBounded_ball hε0
  let w := latticeDiffOp ε (Pi.single r 1) (u_rot ε)
  have hwT : ∀ k ∉ T, w k = 0 := fun k hk ↦ by
    have hk_cl : k ∉ discreteClosure Q Λ ε := fun hc ↦ hk (mem_discreteClosureFinset.mpr hc)
    have hk_g : k ∉ discreteGrid Q ε := fun h ↦ hk_cl (Or.inl h)
    have hneg_mem : -(Pi.single r (1 : ℤ)) ∈ Λ := hΛ_symm _ (hΛ_basis r).1
    simp only [w, latticeDiffOp_def, hu_s k hk_g, hu_s (k + Pi.single r 1) fun h ↦
      hk_cl (Or.inr ⟨⟨k + Pi.single r 1, h, -(Pi.single r 1), hneg_mem, by simp⟩, hk_g⟩),
      sub_self, zero_div]
  have hmem : MemLp (meshExtend ε w) 2 volume := by
    refine (memLp_two_iff_integrable_sq (measurable_meshExtend ε w).aestronglyMeasurable).mpr ?_
    have hind : (fun x ↦ (meshExtend ε w x) ^ 2) =
        fun x ↦ ∑ k ∈ T, (gridCell ε k).indicator (fun _ ↦ (w k) ^ 2) x := by
      ext x; by_cases hm : meshIndex ε x ∈ T
      · rw [Finset.sum_eq_single (meshIndex ε x),
          Set.indicator_of_mem ((mem_gridCell_iff_meshIndex_eq hε0 x _).mpr rfl), meshExtend_def]
        · exact fun k _ hkm ↦ Set.indicator_of_notMem (f := fun _ ↦ (w k) ^ 2) fun hxk ↦
            hkm ((mem_gridCell_iff_meshIndex_eq hε0 x k).mp hxk).symm
        · exact fun hnot ↦ absurd hm hnot
      · rw [meshExtend_def, hwT _ hm, zero_pow two_ne_zero, Finset.sum_eq_zero]
        exact fun k hk ↦ Set.indicator_of_notMem (f := fun _ ↦ (w k) ^ 2) fun hxk ↦
          hm (((mem_gridCell_iff_meshIndex_eq hε0 x k).mp hxk) ▸ hk)
    rw [hind]; refine integrable_finsetSum T fun k _ ↦ ?_
    have hgm : MeasurableSet (gridCell ε k) := by
      rw [show gridCell ε k = ⋂ s : Fin 2, (fun x : EuclideanSpace ℝ (Fin 2) ↦ x s) ⁻¹'
          Set.Ico (ε * (k s : ℝ) - ε / 2) (ε * (k s : ℝ) + ε / 2) by ext x; simp [mem_gridCell]]
      exact MeasurableSet.iInter fun s ↦
        (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) s).measurable measurableSet_Ico
    exact (integrable_indicator_iff hgm).mpr
      (integrableOn_const (hs := by rw [volume_gridCell hε0 k]; exact ENNReal.ofReal_ne_top))
  have hnorm_sq : (eLpNorm (meshExtend ε w) 2 volume).toReal ^ 2 = ∫ x, (meshExtend ε w x) ^ 2 := by
    rw [← Lp.norm_toLp (meshExtend ε w) hmem, ← Lp.integral_norm_sq_eq_norm_sq]
    exact integral_congr_ae (hmem.coeFn_toLp.mono fun x hx ↦ by simp [hx, Real.norm_eq_abs, sq_abs])
  have hsum_le : ∫ x, (meshExtend ε w x) ^ 2 ≤ H := by
    have hint_sq : ∫ x, (meshExtend ε w x) ^ 2 = ε ^ 2 * ∑ k ∈ T, (w k) ^ 2 := by
      simpa only [sq] using integral_meshExtend_mul hε0 (v := w) hwT
    rw [hint_sq]
    dsimp only [H, w]
    rw [discreteH10NormSq_def]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ ?_) (pow_nonneg hε0.le 2)
    exact Finset.single_le_sum
      (f := fun i : Λ ↦ (latticeDiffOp ε i.1 (u_rot ε) k) ^ 2) (fun _ _ ↦ sq_nonneg _)
      (Finset.mem_univ (⟨Pi.single r 1, (hΛ_basis r).1⟩ : Λ))
  rw [← ENNReal.ofReal_toReal hmem.eLpNorm_lt_top.ne]
  exact ENNReal.ofReal_le_ofReal (by
    rw [← Real.sqrt_sq ENNReal.toReal_nonneg, hnorm_sq]
    exact (Real.sqrt_le_sqrt (hsum_le.trans hH_le)).trans_eq (Real.sqrt_sq hM₀_nn))

private lemma tendsto_meshExtend_shift_diff_e0 {Q : Set (EuclideanSpace ℝ (Fin 2))}
    (hQ_open : IsOpen Q) {w_fam : ℝ → (Fin 2 → ℤ) → ℝ} {M₀ : ℝ}
    (hw_bd : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ (_ : 0 < ε), eLpNorm (meshExtend ε (w_fam ε)) 2 volume ≤
      ENNReal.ofReal M₀)
    {g : EuclideanSpace ℝ (Fin 2) → ℝ} (hg : MemLp g 2 (volume.restrict Q)) :
    Tendsto (fun ε ↦
      (∫ x in Q, meshExtend ε (fun k ↦ w_fam ε (k - Pi.single 0 1)) x * g x) -
      (∫ x in Q, meshExtend ε (w_fam ε) x * g x)) (𝓝[>] 0) (𝓝 0) := by
  let toE0 (ε : ℝ) : EuclideanSpace ℝ (Fin 2) := ε • EuclideanSpace.single 0 1
  have hshift_eq : ∀ {ε : ℝ}, 0 < ε → ∀ (w : (Fin 2 → ℤ) → ℝ) (x : EuclideanSpace ℝ (Fin 2)),
      meshExtend ε (fun k ↦ w (k - Pi.single 0 1)) x = meshExtend ε w (x - toE0 ε) :=
    fun {ε} hε w x ↦ by
      have hm : meshIndex ε (x - toE0 ε) = meshIndex ε x - Pi.single 0 1 := by
        ext r; fin_cases r
        · change ⌊(x - toE0 ε) 0 / ε + 1 / 2⌋ = meshIndex ε x 0 - (1 : ℤ)
          have hx0 : (x - toE0 ε) 0 = x 0 - ε := by
            dsimp only [toE0]; simp
          rw [hx0, meshIndex_apply]
          rw [show (x 0 - ε) / ε + 1 / 2 = (x 0 / ε + 1 / 2) + ((-1 : ℤ) : ℝ) by
            field_simp [hε.ne']; ring, Int.floor_add_intCast]
          ring
        · change ⌊(x - toE0 ε) 1 / ε + 1 / 2⌋ = meshIndex ε x 1 - (0 : ℤ)
          have hx1 : (x - toE0 ε) 1 = x 1 := by
            dsimp only [toE0]; simp
          rw [hx1, meshIndex_apply, sub_zero]
      simp only [meshExtend_def, hm]
  let g_ext : EuclideanSpace ℝ (Fin 2) → ℝ := Q.indicator g
  have hg_ext : MemLp g_ext 2 volume :=
    (memLp_indicator_iff_restrict hQ_open.measurableSet.nullMeasurableSet).mpr hg
  have htrans_norm : Tendsto (fun ε ↦
      (eLpNorm (fun y ↦ g_ext (y + toE0 ε) - g_ext y) 2 volume).toReal * max M₀ 0)
      (𝓝[>] 0) (𝓝 0) := by
    have htoE0 : Tendsto toE0 (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have hc : Continuous toE0 := continuous_id.smul continuous_const
      simpa [toE0] using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    have htr := (hg_ext.tendsto_eLpNorm_comp_add_sub one_le_two ENNReal.ofNat_ne_top).comp htoE0
    simpa using ((ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp
      htr).mul_const (max M₀ 0)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ htrans_norm
  filter_upwards [self_mem_nhdsWithin, hw_bd] with ε (hε : 0 < ε) hbd
  have hmem_w : MemLp (meshExtend ε (w_fam ε)) 2 volume :=
    memLp_iff.mpr (lt_of_le_of_lt (hbd hε) ENNReal.ofReal_lt_top)
  have hw_norm_le : ‖hmem_w.toLp (meshExtend ε (w_fam ε))‖ ≤ max M₀ 0 := by
    rw [Lp.norm_toLp _ hmem_w]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top ((hbd hε).trans (ENNReal.ofReal_le_ofReal
      (le_max_left M₀ 0)))).trans_eq (ENNReal.toReal_ofReal (le_max_right M₀ 0))
  have hg_shift : MemLp (fun y ↦ g_ext (y + toE0 ε)) 2 volume :=
    hg_ext.comp_measurePreserving (measurePreserving_add_right volume (toE0 ε))
  have hg_diff : MemLp (fun y ↦ g_ext (y + toE0 ε) - g_ext y) 2 volume := hg_shift.sub hg_ext
  have hi1 : ∫ x in Q, meshExtend ε (fun k ↦ w_fam ε (k - Pi.single 0 1)) x * g x =
      ∫ y, meshExtend ε (w_fam ε) y * g_ext (y + toE0 ε) := by
    simp_rw [hshift_eq hε (w_fam ε)]
    rw [← integral_indicator hQ_open.measurableSet,
      ← integral_sub_right_eq_self (fun y ↦ meshExtend ε (w_fam ε) y * g_ext (y + toE0 ε))
        (toE0 ε)]
    congr 1; ext x; by_cases hx : x ∈ Q <;> simp [g_ext, hx]
  have hi2 : ∫ x in Q, meshExtend ε (w_fam ε) x * g x =
      ∫ y, meshExtend ε (w_fam ε) y * g_ext y := by
    rw [← integral_indicator hQ_open.measurableSet]
    congr 1; ext x; by_cases hx : x ∈ Q <;> simp [g_ext, hx]
  have hint1 : Integrable (fun y ↦ meshExtend ε (w_fam ε) y * g_ext (y + toE0 ε)) volume :=
    hmem_w.integrable_mul hg_shift
  have hint2 : Integrable (fun y ↦ meshExtend ε (w_fam ε) y * g_ext y) volume :=
    hmem_w.integrable_mul hg_ext
  rw [sub_zero, Real.norm_eq_abs, hi1, hi2, ← integral_sub hint1 hint2]
  have hsub_eq : ∫ y, meshExtend ε (w_fam ε) y * g_ext (y + toE0 ε) -
      meshExtend ε (w_fam ε) y * g_ext y =
      ⟪hmem_w.toLp (meshExtend ε (w_fam ε)), hg_diff.toLp _⟫_ℝ := by
    rw [L2.inner_def]
    exact integral_congr_ae ((hmem_w.coeFn_toLp.and hg_diff.coeFn_toLp).mono fun y ⟨hy1, hy2⟩ ↦ by
      dsimp only; rw [RCLike.inner_apply, conj_trivial, hy1, hy2]; ring)
  rw [hsub_eq]
  refine (abs_real_inner_le_norm _ _).trans ?_
  rw [Lp.norm_toLp _ hg_diff]
  exact (mul_le_mul_of_nonneg_right hw_norm_le ENNReal.toReal_nonneg).trans_eq (mul_comm _ _)

private lemma r90Mat_conj_mulVec_zero (A₀ : Matrix (Fin 2) (Fin 2) ℝ) (w : Fin 2 → ℝ) :
    ((r90Matᵀ * A₀ * r90Mat) *ᵥ w) 0 = (A₀ *ᵥ (r90Mat *ᵥ w)) 1 := by
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  simp [r90Mat, Matrix.mulVec, dotProduct]

private lemma r90Mat_conj_mulVec_one (A₀ : Matrix (Fin 2) (Fin 2) ℝ) (w : Fin 2 → ℝ) :
    ((r90Matᵀ * A₀ * r90Mat) *ᵥ w) 1 = -(A₀ *ᵥ (r90Mat *ᵥ w)) 0 := by
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  simp [r90Mat, Matrix.mulVec, dotProduct]

private lemma r90Mat_conj_00 (A₀ : Matrix (Fin 2) (Fin 2) ℝ) :
    (r90Matᵀ * A₀ * r90Mat) 0 0 = A₀ 1 1 := by
  simp [r90Mat, Matrix.mul_apply, Fin.sum_univ_two]

private lemma r90Mat_conj_01 (A₀ : Matrix (Fin 2) (Fin 2) ℝ) :
    (r90Matᵀ * A₀ * r90Mat) 0 1 = -A₀ 1 0 := by
  simp [r90Mat, Matrix.mul_apply, Fin.sum_univ_two]

private lemma rot90R_ball_symm_preimage (R : ℝ) :
    (⟨Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R, Metric.isOpen_ball⟩ :
      Opens (EuclideanSpace ℝ (Fin 2))).1 =
      rot90R.toAffineIsometryEquiv.symm ⁻¹'
        (⟨Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R, Metric.isOpen_ball⟩ :
          Opens (EuclideanSpace ℝ (Fin 2))).1 := by
  ext x
  simp only [Set.mem_preimage, Metric.mem_ball, dist_zero_right]
  rw [show rot90R.toAffineIsometryEquiv.symm x = rot90R.symm x from rfl, rot90R.symm.norm_map]

private lemma rot90R_ball_fwd_preimage (R : ℝ) :
    (⟨Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R, Metric.isOpen_ball⟩ :
      Opens (EuclideanSpace ℝ (Fin 2))).1 =
      rot90R.toAffineIsometryEquiv ⁻¹'
        (⟨Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R, Metric.isOpen_ball⟩ :
          Opens (EuclideanSpace ℝ (Fin 2))).1 := by
  ext x
  simp only [Set.mem_preimage, Metric.mem_ball, dist_zero_right]
  rw [show rot90R.toAffineIsometryEquiv x = rot90R x from rfl, rot90R.norm_map]

private def rot90EMeasEquiv : EuclideanSpace ℝ (Fin 2) ≃ᵐ EuclideanSpace ℝ (Fin 2) :=
  rot90R.symm.toHomeomorph.toMeasurableEquiv

private lemma rot90EMeasEquiv_apply (y : EuclideanSpace ℝ (Fin 2)) :
    rot90EMeasEquiv y = rot90R.symm y := rfl

private lemma rot90EMeasEquiv_mp_ball (R : ℝ) :
    MeasurePreserving rot90EMeasEquiv
      (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R))
      (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R)) := by
  have hmp := rot90R.symm.measurePreserving.restrict_preimage
    (s := Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R) Metric.isOpen_ball.measurableSet
  have hpre : Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R =
      rot90R.symm ⁻¹' Metric.ball 0 R := rot90R_ball_symm_preimage R
  rw [← hpre] at hmp
  exact hmp

private def rot90StencilEquiv {Λ : Finset (Fin 2 → ℤ)} (hΛ_rot : ∀ z ∈ Λ, rot90Z z ∈ Λ) :
    Λ ≃ Λ where
  toFun i := ⟨rot90Z i.1, hΛ_rot i.1 i.2⟩
  invFun i := ⟨rot90Z.symm i.1, by
    rw [← rot90Z_cube_eq i.1]
    exact hΛ_rot _ (hΛ_rot _ (hΛ_rot _ i.2))⟩
  left_inv i := Subtype.ext (rot90Z.symm_apply_apply i.1)
  right_inv i := Subtype.ext (rot90Z.apply_symm_apply i.1)

private lemma rot90_div_eq {Λ : Finset (Fin 2 → ℤ)} (hΛ_rot : ∀ z ∈ Λ, rot90Z z ∈ Λ)
    {B B' : (Fin 2 → ℤ) → Matrix Λ Λ ℝ}
    (hBB' : ∀ k (i j : Λ), B' (rot90Z k) ⟨rot90Z i.1, hΛ_rot i.1 i.2⟩
      ⟨rot90Z j.1, hΛ_rot j.1 j.2⟩ = B k i j)
    (ε : ℝ) (v : (Fin 2 → ℤ) → ℝ) (k : Fin 2 → ℤ) :
    discreteDivOp ε Λ B' (fun m ↦ v (rot90Z.symm m)) (rot90Z k) = discreteDivOp ε Λ B v k := by
  let σ := rot90StencilEquiv hΛ_rot
  have hσ : ∀ i : Λ, (σ i).1 = rot90Z i.1 := fun _ ↦ rfl
  have hBB'_σ : ∀ y (i j : Λ), B' (rot90Z y) (σ i) (σ j) = B y i j := fun y i j ↦ hBB' y i j
  rw [discreteDivOp_def, discreteDivOp_def]
  refine (Equiv.sum_comp σ _).symm.trans (Finset.sum_congr rfl fun i _ ↦ ?_)
  rw [latticeDiffOp_def, latticeDiffOp_def]
  have hs : ∀ y : Fin 2 → ℤ,
      (∑ j' : Λ, B' (rot90Z y) (σ i) j' *
        latticeDiffOp ε j'.1 (fun m ↦ v (rot90Z.symm m)) (rot90Z y)) =
      ∑ j : Λ, B y i j * latticeDiffOp ε j.1 v y := fun y ↦ by
    refine (Equiv.sum_comp σ _).symm.trans (Finset.sum_congr rfl fun j _ ↦ ?_)
    rw [hBB'_σ y i j, hσ j, latticeDiffOp_def, latticeDiffOp_def,
      show rot90Z y + rot90Z j.1 = rot90Z (y + j.1) from (map_add rot90Z y j.1).symm,
      rot90Z.symm_apply_apply, rot90Z.symm_apply_apply]
  have harg1 : rot90Z k + -(σ i).1 = rot90Z (k + -i.1) := by rw [hσ i, map_add, map_neg]
  rw [harg1, hs (k + -i.1), hs k]

private lemma rot90_flux_eq {Λ : Finset (Fin 2 → ℤ)} (hΛ_rot : ∀ z ∈ Λ, rot90Z z ∈ Λ)
    {B B' : (Fin 2 → ℤ) → Matrix Λ Λ ℝ}
    (hBB' : ∀ k (i j : Λ), B' (rot90Z k) ⟨rot90Z i.1, hΛ_rot i.1 i.2⟩
      ⟨rot90Z j.1, hΛ_rot j.1 j.2⟩ = B k i j)
    (ε : ℝ) (v : (Fin 2 → ℤ) → ℝ) (k : Fin 2 → ℤ) :
    discreteFluxVec ε Λ B v k 0 =
      discreteFluxVec ε Λ B' (fun m ↦ v (rot90Z.symm m)) (rot90Z k) 1 ∧
    discreteFluxVec ε Λ B v k 1 =
      -discreteFluxVec ε Λ B' (fun m ↦ v (rot90Z.symm m)) (rot90Z k) 0 := by
  let σ := rot90StencilEquiv hΛ_rot
  have hσ : ∀ i : Λ, (σ i).1 = rot90Z i.1 := fun _ ↦ rfl
  have hBB'_σ : ∀ y (i j : Λ), B' (rot90Z y) (σ i) (σ j) = B y i j := fun y i j ↦ hBB' y i j
  have hsum : ∀ r' : Fin 2,
      discreteFluxVec ε Λ B' (fun m ↦ v (rot90Z.symm m)) (rot90Z k) r' =
      ∑ i : Λ, ∑ j : Λ, ((rot90Z i.1) r' : ℝ) * B k i j * latticeDiffOp ε j.1 v k :=
    fun r' ↦ by
      rw [discreteFluxVec_apply]
      refine (Equiv.sum_comp σ _).symm.trans (Finset.sum_congr rfl fun i _ ↦ ?_)
      refine (Equiv.sum_comp σ _).symm.trans (Finset.sum_congr rfl fun j _ ↦ ?_)
      rw [hσ i, hσ j, hBB'_σ k i j, latticeDiffOp_def, latticeDiffOp_def,
        show rot90Z k + rot90Z j.1 = rot90Z (k + j.1) from (map_add rot90Z k j.1).symm,
        rot90Z.symm_apply_apply, rot90Z.symm_apply_apply]
  constructor
  · rw [discreteFluxVec_apply, hsum 1]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [rot90Z_apply]
  · rw [discreteFluxVec_apply, hsum 0, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ by simp [rot90Z_apply, ← Finset.sum_neg_distrib]

private lemma rot90_weakSol_ball {R : ℝ} (A₀ : Matrix (Fin 2) (Fin 2) ℝ)
    {f : Lp ℝ 2 (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R))}
    {f_tilde_mem : MemLp (fun y ↦ (f : EuclideanSpace ℝ (Fin 2) → ℝ) (rot90R.symm y)) 2
      (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R))}
    (u₀ : W1p0 volume ⟨Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R, Metric.isOpen_ball⟩ 2)
    (hu₀ : TauCeti.PDE.IsWeakSolutionDirichlet (fun _ ↦ r90Matᵀ * A₀ * r90Mat) 0 0 f u₀) :
    let ΩQ : Opens (EuclideanSpace ℝ (Fin 2)) := ⟨Metric.ball 0 R, Metric.isOpen_ball⟩
    let u_tilde_raw : W1p volume ΩQ 2 := W1p.compAffineIsometryEquivL
      rot90R.toAffineIsometryEquiv.symm (rot90R_ball_symm_preimage R) (u₀ : W1p volume ΩQ 2)
    let u_tilde : W1p0 volume ΩQ 2 :=
      ⟨u_tilde_raw, W1p.compAffineIsometryEquivL_mem_w1p0Submodule _
        (rot90R_ball_symm_preimage R) u₀.2⟩
    TauCeti.PDE.IsWeakSolutionDirichlet (fun _ ↦ A₀) 0 0
      (f_tilde_mem.toLp (fun y ↦ f (rot90R.symm y))) u_tilde := by
  intro ΩQ u_tilde_raw u_tilde
  rw [TauCeti.PDE.isWeakSolutionDirichlet_iff] at hu₀ ⊢
  intro v
  let rot90A := rot90R.toAffineIsometryEquiv
  let w_raw : W1p volume ΩQ 2 :=
    W1p.compAffineIsometryEquivL rot90A (rot90R_ball_fwd_preimage R) (v : W1p volume ΩQ 2)
  let w : W1p0 volume ΩQ 2 :=
    ⟨w_raw, W1p.compAffineIsometryEquivL_mem_w1p0Submodule _ (rot90R_ball_fwd_preimage R) v.2⟩
  have hv_eq : (v : W1p volume ΩQ 2) = W1p.compAffineIsometryEquivL rot90A.symm
      (rot90R_ball_symm_preimage R) w_raw :=
    (W1p.compAffineIsometryEquivL_symm_compAffineIsometryEquivL rot90A
      (rot90R_ball_fwd_preimage R) (rot90R_ball_symm_preimage R) (v : W1p volume ΩQ 2)).symm
  have hgrad_u : W1p.gradient u_tilde_raw =ᵐ[volume.restrict ΩQ]
      fun y ↦ rot90R (W1p.gradient (u₀ : W1p volume ΩQ 2) (rot90R.symm y)) :=
    W1p.gradient_compAffineIsometryEquivL_ae rot90A.symm (rot90R_ball_symm_preimage R)
      (u₀ : W1p volume ΩQ 2)
  have hgrad_v : W1p.gradient (v : W1p volume ΩQ 2) =ᵐ[volume.restrict ΩQ]
      fun y ↦ rot90R (W1p.gradient w_raw (rot90R.symm y)) := by
    rw [hv_eq]
    exact W1p.gradient_compAffineIsometryEquivL_ae rot90A.symm (rot90R_ball_symm_preimage R) w_raw
  have hval_v : W1p.value (v : W1p volume ΩQ 2) =ᵐ[volume.restrict ΩQ]
      fun y ↦ W1p.value w_raw (rot90R.symm y) := by
    rw [hv_eq]
    exact W1p.value_compAffineIsometryEquivL_ae rot90A.symm (rot90R_ball_symm_preimage R) w_raw
  have he_mp := rot90EMeasEquiv_mp_ball R
  have hlhs : TauCeti.PDE.energyFormH1 (fun _ ↦ A₀) 0 0 u_tilde_raw (v : W1p volume ΩQ 2) =
      TauCeti.PDE.energyFormH1 (fun _ ↦ r90Matᵀ * A₀ * r90Mat) 0 0
        (u₀ : W1p volume ΩQ 2) w_raw := by
    rw [TauCeti.PDE.energyFormH1_zero_zero_eq_setIntegral,
      TauCeti.PDE.energyFormH1_zero_zero_eq_setIntegral]
    have hae_e : (fun y ↦ TauCeti.PDE.matrixBilinearForm A₀
        (W1p.gradient (v : W1p volume ΩQ 2) y) (W1p.gradient u_tilde_raw y)) =ᵐ[volume.restrict ΩQ]
        fun y ↦ TauCeti.PDE.matrixBilinearForm (r90Matᵀ * A₀ * r90Mat)
          (W1p.gradient w_raw (rot90EMeasEquiv y))
          (W1p.gradient (u₀ : W1p volume ΩQ 2) (rot90EMeasEquiv y)) := by
      filter_upwards [hgrad_v, hgrad_u] with y hy_v hy_u
      rw [rot90EMeasEquiv_apply, hy_v, hy_u, TauCeti.PDE.matrixBilinearForm_apply,
        TauCeti.PDE.matrixBilinearForm_apply]
      exact (r90Mat_quad A₀ _ _).symm
    exact (integral_congr_ae hae_e).trans (he_mp.integral_comp' (fun x ↦
      TauCeti.PDE.matrixBilinearForm (r90Matᵀ * A₀ * r90Mat)
        (W1p.gradient w_raw x) (W1p.gradient (u₀ : W1p volume ΩQ 2) x)))
  have hrhs : ∫ y in ΩQ, f_tilde_mem.toLp (fun y ↦ f (rot90R.symm y)) y *
      W1p.value (v : W1p volume ΩQ 2) y = ∫ x in ΩQ, f x * W1p.value w_raw x := by
    have hae_r : (fun y ↦ f_tilde_mem.toLp (fun y ↦ f (rot90R.symm y)) y *
          W1p.value (v : W1p volume ΩQ 2) y) =ᵐ[volume.restrict ΩQ]
        fun y ↦ f (rot90EMeasEquiv y) * W1p.value w_raw (rot90EMeasEquiv y) := by
      filter_upwards [f_tilde_mem.coeFn_toLp, hval_v] with y hy1 hy2
      rw [rot90EMeasEquiv_apply, hy1, hy2]
    exact (integral_congr_ae hae_r).trans (he_mp.integral_comp' (fun x ↦ f x * W1p.value w_raw x))
  exact hlhs.trans ((hu₀ w).trans hrhs.symm)

private lemma rot90_grad_tendsto {R : ℝ} (hR : 0 < R)
    {Λ : Finset (Fin 2 → ℤ)} (hΛ_symm : IsSymmetricStencil Λ)
    (hΛ_basis : ContainsCoordBasis Λ) {B' : (Fin 2 → ℤ) → Matrix Λ Λ ℝ} {c₂ : ℝ} (hc₂ : 0 < c₂)
    (hB'_coerc : ∀ k (η : Λ → ℝ), c₂ * ∑ r : Fin 2,
      (η ⟨Pi.single r 1, (hΛ_basis r).1⟩ ^ 2 + η ⟨Pi.single r (-1), (hΛ_basis r).2⟩ ^ 2) ≤
      ∑ i : Λ, ∑ j : Λ, B' k i j * η j * η i)
    {f_tilde : Lp ℝ 2 (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R))}
    {f_rot u_fam u_rot : ℝ → (Fin 2 → ℤ) → ℝ}
    (hu_rot_def : ∀ ε m, u_rot ε m = u_fam ε (rot90Z.symm m))
    (hf_rot_conv : Tendsto (fun ε ↦ eLpNorm (fun x ↦ meshExtend ε (f_rot ε) x - f_tilde x) 2
      (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R))) (𝓝[>] 0) (𝓝 0))
    (hu_rot_ev : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      IsSupportedOnGrid (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R) ε (u_rot ε) ∧
        ∀ k ∈ discreteGrid (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R) ε,
          discreteDivOp ε Λ B' (u_rot ε) k = f_rot ε k)
    (u₀ : W1p0 volume ⟨Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R, Metric.isOpen_ball⟩ 2)
    (hgrad_u_ae :
      W1p.gradient (W1p.compAffineIsometryEquivL rot90R.toAffineIsometryEquiv.symm
        (rot90R_ball_symm_preimage R) (u₀ : W1p volume
          ⟨Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R, Metric.isOpen_ball⟩ 2))
      =ᵐ[volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R)]
      fun y ↦ rot90R (W1p.gradient (u₀ : W1p volume
        ⟨Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R, Metric.isOpen_ball⟩ 2) (rot90R.symm y)))
    (hgrad_rot : ∀ r g, MemLp g 2 (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R)) →
      Tendsto (fun ε ↦ ∫ x in Metric.ball 0 R,
        meshExtend ε (latticeDiffOp ε (Pi.single r 1) (u_rot ε)) x * g x) (𝓝[>] 0)
        (𝓝 (∫ x in Metric.ball 0 R,
          W1p.gradient (W1p.compAffineIsometryEquivL rot90R.toAffineIsometryEquiv.symm
            (rot90R_ball_symm_preimage R) (u₀ : W1p volume
              ⟨Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R, Metric.isOpen_ball⟩ 2)) x r * g x)))
    (r : Fin 2) {g : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hg_rot : MemLp (fun y ↦ g (rot90R.symm y)) 2
      (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R))) :
    Tendsto (fun ε ↦ ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R,
        meshExtend ε (latticeDiffOp ε (Pi.single r 1) (u_fam ε)) x * g x) (𝓝[>] 0)
      (𝓝 (∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R,
        W1p.gradient (u₀ : W1p volume
          ⟨Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R, Metric.isOpen_ball⟩ 2) x r * g x)) := by
  let Q : Set (EuclideanSpace ℝ (Fin 2)) := Metric.ball 0 R
  let ΩQ : Opens (EuclideanSpace ℝ (Fin 2)) := ⟨Q, Metric.isOpen_ball⟩
  let u_tilde_raw : W1p volume ΩQ 2 := W1p.compAffineIsometryEquivL
    rot90R.toAffineIsometryEquiv.symm (rot90R_ball_symm_preimage R) (u₀ : W1p volume ΩQ 2)
  let g_rot : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ g (rot90R.symm y)
  have he_mp := rot90EMeasEquiv_mp_ball R
  obtain rfl | rfl : r = 0 ∨ r = 1 := by fin_cases r <;> simp
  · have hlim_rhs : ∫ y in Q, W1p.gradient u_tilde_raw y 1 * g_rot y =
        ∫ x in Metric.ball 0 R, W1p.gradient (u₀ : W1p volume ΩQ 2) x 0 * g x := by
      have hae : (fun y ↦ W1p.gradient u_tilde_raw y 1 * g_rot y) =ᵐ[volume.restrict Q]
          fun y ↦ W1p.gradient (u₀ : W1p volume ΩQ 2) (rot90EMeasEquiv y) 0 *
            g (rot90EMeasEquiv y) :=
        hgrad_u_ae.mono fun y hy ↦ by
          dsimp only [g_rot]; rw [rot90EMeasEquiv_apply, hy]; dsimp only; rw [rot90R_apply]; rfl
      exact (integral_congr_ae hae).trans
        (he_mp.integral_comp' (fun x ↦ W1p.gradient (u₀ : W1p volume ΩQ 2) x 0 * g x))
    rw [← hlim_rhs]
    refine (hgrad_rot 1 g_rot hg_rot).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    have hae : (fun y ↦ meshExtend ε (latticeDiffOp ε (Pi.single 1 1) (u_rot ε)) y * g_rot y)
        =ᵐ[volume.restrict Q] fun y ↦ meshExtend ε (latticeDiffOp ε (Pi.single 0 1) (u_fam ε))
          (rot90EMeasEquiv y) * g (rot90EMeasEquiv y) :=
      (ae_restrict_of_ae (ae_meshIndex_rot90R_symm hε)).mono fun y hy ↦ by
        dsimp only [g_rot]
        rw [rot90EMeasEquiv_apply, meshExtend_def, meshExtend_def, hy, latticeDiffOp_def,
          latticeDiffOp_def, hu_rot_def, hu_rot_def]
        rw [show rot90Z.symm (meshIndex ε y + Pi.single 1 1) =
            rot90Z.symm (meshIndex ε y) + Pi.single 0 1 by
          ext s; fin_cases s <;> simp [rot90Z_symm_apply]]
    exact (integral_congr_ae hae).trans (he_mp.integral_comp'
      (fun x ↦ meshExtend ε (latticeDiffOp ε (Pi.single 0 1) (u_fam ε)) x * g x))
  · obtain ⟨M₀, _, hbd₀⟩ := memLp_meshExtend_latticeDiffOp_ball2_bound hR hΛ_symm hΛ_basis hc₂
      hB'_coerc hf_rot_conv hu_rot_ev 0
    have hdiff0 := tendsto_meshExtend_shift_diff_e0 Metric.isOpen_ball hbd₀ hg_rot
    have hcomb := (hdiff0.add (hgrad_rot 0 g_rot hg_rot)).neg
    have hlim_rhs : -(0 + ∫ y in Q, W1p.gradient u_tilde_raw y 0 * g_rot y) =
        ∫ x in Metric.ball 0 R, W1p.gradient (u₀ : W1p volume ΩQ 2) x 1 * g x := by
      have hae : (fun y ↦ -(W1p.gradient u_tilde_raw y 0 * g_rot y)) =ᵐ[volume.restrict Q]
          fun y ↦ W1p.gradient (u₀ : W1p volume ΩQ 2) (rot90EMeasEquiv y) 1 *
            g (rot90EMeasEquiv y) :=
        hgrad_u_ae.mono fun y hy ↦ by
          dsimp only [g_rot]; rw [rot90EMeasEquiv_apply, hy]; dsimp only
          rw [rot90R_apply]; simp [neg_mul]
      rw [zero_add, ← integral_neg]
      exact (integral_congr_ae hae).trans
        (he_mp.integral_comp' (fun x ↦ W1p.gradient (u₀ : W1p volume ΩQ 2) x 1 * g x))
    rw [← hlim_rhs]
    refine hcomb.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    have hpt : ∀ m : Fin 2 → ℤ, latticeDiffOp ε (Pi.single 1 1) (u_fam ε) (rot90Z.symm m) =
        -latticeDiffOp ε (Pi.single 0 1) (u_rot ε) (m - Pi.single 0 1) := fun m ↦ by
      simp only [latticeDiffOp_def, hu_rot_def]
      have h1 : rot90Z.symm (m - Pi.single 0 1 + Pi.single 0 1) = rot90Z.symm m := by
        simp [sub_add_cancel]
      have h2 : rot90Z.symm (m - Pi.single 0 1) = rot90Z.symm m + Pi.single 1 1 := by
        ext s; fin_cases s <;> simp [rot90Z_symm_apply]; ring
      rw [h1, h2]; ring
    have hae : (fun y ↦ -(meshExtend ε (fun k ↦ latticeDiffOp ε (Pi.single 0 1) (u_rot ε)
          (k - Pi.single 0 1)) y * g_rot y)) =ᵐ[volume.restrict Q]
        fun y ↦ meshExtend ε (latticeDiffOp ε (Pi.single 1 1) (u_fam ε)) (rot90EMeasEquiv y) *
          g (rot90EMeasEquiv y) :=
      (ae_restrict_of_ae (ae_meshIndex_rot90R_symm hε)).mono fun y hy ↦ by
        dsimp only [g_rot]
        rw [rot90EMeasEquiv_apply, meshExtend_def, meshExtend_def, hy, hpt (meshIndex ε y)]
        simp [neg_mul]
    calc -((∫ x in Q, meshExtend ε (fun k ↦ latticeDiffOp ε (Pi.single 0 1) (u_rot ε)
            (k - Pi.single 0 1)) x * g_rot x) -
          (∫ x in Q, meshExtend ε (latticeDiffOp ε (Pi.single 0 1) (u_rot ε)) x * g_rot x) +
          (∫ x in Q, meshExtend ε (latticeDiffOp ε (Pi.single 0 1) (u_rot ε)) x * g_rot x))
        = -(∫ x in Q, meshExtend ε (fun k ↦ latticeDiffOp ε (Pi.single 0 1) (u_rot ε)
            (k - Pi.single 0 1)) x * g_rot x) := by ring
      _ = ∫ y in Q, -(meshExtend ε (fun k ↦ latticeDiffOp ε (Pi.single 0 1) (u_rot ε)
            (k - Pi.single 0 1)) y * g_rot y) := (integral_neg _).symm
      _ = ∫ y in Q, meshExtend ε (latticeDiffOp ε (Pi.single 1 1) (u_fam ε)) (rot90EMeasEquiv y) *
            g (rot90EMeasEquiv y) := integral_congr_ae hae
      _ = ∫ x in Q, meshExtend ε (latticeDiffOp ε (Pi.single 1 1) (u_fam ε)) x * g x :=
          he_mp.integral_comp'
            (fun x ↦ meshExtend ε (latticeDiffOp ε (Pi.single 1 1) (u_fam ε)) x * g x)

private lemma rot90_flux_tendsto {R : ℝ} {Λ : Finset (Fin 2 → ℤ)}
    (hΛ_rot : ∀ z ∈ Λ, rot90Z z ∈ Λ) {B B' : (Fin 2 → ℤ) → Matrix Λ Λ ℝ}
    (hBB' : ∀ k (i j : Λ), B' (rot90Z k) ⟨rot90Z i.1, hΛ_rot i.1 i.2⟩
      ⟨rot90Z j.1, hΛ_rot j.1 j.2⟩ = B k i j)
    {A₀ : Matrix (Fin 2) (Fin 2) ℝ} {u_fam u_rot : ℝ → (Fin 2 → ℤ) → ℝ}
    (hu_rot_def : ∀ ε m, u_rot ε m = u_fam ε (rot90Z.symm m))
    (u₀ : W1p0 volume ⟨Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R, Metric.isOpen_ball⟩ 2)
    (hgrad_u_ae :
      W1p.gradient (W1p.compAffineIsometryEquivL rot90R.toAffineIsometryEquiv.symm
        (rot90R_ball_symm_preimage R) (u₀ : W1p volume
          ⟨Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R, Metric.isOpen_ball⟩ 2))
      =ᵐ[volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R)]
      fun y ↦ rot90R (W1p.gradient (u₀ : W1p volume
        ⟨Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R, Metric.isOpen_ball⟩ 2) (rot90R.symm y)))
    (hflux_rot : ∀ r g, MemLp g 2 (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R)) →
      Tendsto (fun ε ↦ ∫ x in Metric.ball 0 R,
        meshExtend ε (fun k ↦ discreteFluxVec ε Λ B' (u_rot ε) k r) x * g x) (𝓝[>] 0)
        (𝓝 (∫ x in Metric.ball 0 R,
          (A₀ *ᵥ W1p.gradient (W1p.compAffineIsometryEquivL rot90R.toAffineIsometryEquiv.symm
            (rot90R_ball_symm_preimage R) (u₀ : W1p volume
              ⟨Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R, Metric.isOpen_ball⟩ 2)) x) r * g x)))
    (r : Fin 2) {g : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hg_rot : MemLp (fun y ↦ g (rot90R.symm y)) 2
      (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R))) :
    Tendsto (fun ε ↦ ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R,
        meshExtend ε (fun k ↦ discreteFluxVec ε Λ B (u_fam ε) k r) x * g x) (𝓝[>] 0)
      (𝓝 (∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R,
        ((r90Matᵀ * A₀ * r90Mat) *ᵥ W1p.gradient (u₀ : W1p volume
          ⟨Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R, Metric.isOpen_ball⟩ 2) x) r * g x)) := by
  let Q : Set (EuclideanSpace ℝ (Fin 2)) := Metric.ball 0 R
  let ΩQ : Opens (EuclideanSpace ℝ (Fin 2)) := ⟨Q, Metric.isOpen_ball⟩
  let u_tilde_raw : W1p volume ΩQ 2 := W1p.compAffineIsometryEquivL
    rot90R.toAffineIsometryEquiv.symm (rot90R_ball_symm_preimage R) (u₀ : W1p volume ΩQ 2)
  let g_rot : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ g (rot90R.symm y)
  have he_mp := rot90EMeasEquiv_mp_ball R
  have hae_fl : ∀ x : EuclideanSpace ℝ (Fin 2),
      ((r90Matᵀ * A₀ * r90Mat) *ᵥ (W1p.gradient (u₀ : W1p volume ΩQ 2) x).ofLp) 0 =
        (A₀ *ᵥ (rot90R (W1p.gradient (u₀ : W1p volume ΩQ 2) x)).ofLp) 1 ∧
      ((r90Matᵀ * A₀ * r90Mat) *ᵥ (W1p.gradient (u₀ : W1p volume ΩQ 2) x).ofLp) 1 =
        -(A₀ *ᵥ (rot90R (W1p.gradient (u₀ : W1p volume ΩQ 2) x)).ofLp) 0 := fun x ↦ by
    rw [← r90Mat_mulVec]
    exact ⟨r90Mat_conj_mulVec_zero A₀ _, r90Mat_conj_mulVec_one A₀ _⟩
  obtain rfl | rfl : r = 0 ∨ r = 1 := by fin_cases r <;> simp
  · have hlim_rhs : ∫ y in Q, (A₀ *ᵥ W1p.gradient u_tilde_raw y) 1 * g_rot y =
        ∫ x in Metric.ball 0 R, ((r90Matᵀ * A₀ * r90Mat) *ᵥ
          W1p.gradient (u₀ : W1p volume ΩQ 2) x) 0 * g x := by
      have hae : (fun y ↦ (A₀ *ᵥ W1p.gradient u_tilde_raw y) 1 * g_rot y) =ᵐ[volume.restrict Q]
          fun y ↦ ((r90Matᵀ * A₀ * r90Mat) *ᵥ
            W1p.gradient (u₀ : W1p volume ΩQ 2) (rot90EMeasEquiv y)) 0 * g (rot90EMeasEquiv y) :=
        hgrad_u_ae.mono fun y hy ↦ by
          dsimp only [g_rot]; rw [rot90EMeasEquiv_apply, hy, (hae_fl (rot90R.symm y)).1]
      exact (integral_congr_ae hae).trans (he_mp.integral_comp'
        (fun x ↦ ((r90Matᵀ * A₀ * r90Mat) *ᵥ W1p.gradient (u₀ : W1p volume ΩQ 2) x) 0 * g x))
    rw [← hlim_rhs]
    refine (hflux_rot 1 g_rot hg_rot).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    have hae : (fun y ↦ meshExtend ε (fun k ↦ discreteFluxVec ε Λ B' (u_rot ε) k 1) y * g_rot y)
        =ᵐ[volume.restrict Q]
        fun y ↦ meshExtend ε (fun k ↦ discreteFluxVec ε Λ B (u_fam ε) k 0) (rot90EMeasEquiv y) *
          g (rot90EMeasEquiv y) :=
      (ae_restrict_of_ae (ae_meshIndex_rot90R_symm hε)).mono fun y hy ↦ by
        dsimp only [g_rot]
        rw [rot90EMeasEquiv_apply, meshExtend_def, meshExtend_def, hy]
        have hu_fn : u_rot ε = fun m ↦ u_fam ε (rot90Z.symm m) := funext (hu_rot_def ε)
        have hfl := (rot90_flux_eq hΛ_rot hBB' ε (u_fam ε) (rot90Z.symm (meshIndex ε y))).1
        rw [rot90Z.apply_symm_apply, ← hu_fn] at hfl
        rw [← hfl]
    exact (integral_congr_ae hae).trans (he_mp.integral_comp'
      (fun x ↦ meshExtend ε (fun k ↦ discreteFluxVec ε Λ B (u_fam ε) k 0) x * g x))
  · have hlim_rhs : -(∫ y in Q, (A₀ *ᵥ W1p.gradient u_tilde_raw y) 0 * g_rot y) =
        ∫ x in Metric.ball 0 R, ((r90Matᵀ * A₀ * r90Mat) *ᵥ
          W1p.gradient (u₀ : W1p volume ΩQ 2) x) 1 * g x := by
      have hae : (fun y ↦ -((A₀ *ᵥ W1p.gradient u_tilde_raw y) 0 * g_rot y)) =ᵐ[volume.restrict Q]
          fun y ↦ ((r90Matᵀ * A₀ * r90Mat) *ᵥ
            W1p.gradient (u₀ : W1p volume ΩQ 2) (rot90EMeasEquiv y)) 1 * g (rot90EMeasEquiv y) :=
        hgrad_u_ae.mono fun y hy ↦ by
          dsimp only [g_rot]; rw [rot90EMeasEquiv_apply, hy, (hae_fl (rot90R.symm y)).2]
          simp [neg_mul]
      rw [← integral_neg]
      exact (integral_congr_ae hae).trans (he_mp.integral_comp'
        (fun x ↦ ((r90Matᵀ * A₀ * r90Mat) *ᵥ W1p.gradient (u₀ : W1p volume ΩQ 2) x) 1 * g x))
    rw [← hlim_rhs]
    refine (hflux_rot 0 g_rot hg_rot).neg.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    have hae : (fun y ↦ -(meshExtend ε (fun k ↦ discreteFluxVec ε Λ B' (u_rot ε) k 0) y *
          g_rot y)) =ᵐ[volume.restrict Q]
        fun y ↦ meshExtend ε (fun k ↦ discreteFluxVec ε Λ B (u_fam ε) k 1) (rot90EMeasEquiv y) *
          g (rot90EMeasEquiv y) :=
      (ae_restrict_of_ae (ae_meshIndex_rot90R_symm hε)).mono fun y hy ↦ by
        dsimp only [g_rot]
        rw [rot90EMeasEquiv_apply, meshExtend_def, meshExtend_def, hy]
        have hu_fn : u_rot ε = fun m ↦ u_fam ε (rot90Z.symm m) := funext (hu_rot_def ε)
        have hfl := (rot90_flux_eq hΛ_rot hBB' ε (u_fam ε) (rot90Z.symm (meshIndex ε y))).2
        rw [rot90Z.apply_symm_apply, ← hu_fn] at hfl
        rw [hfl]
        simp [neg_mul]
    exact (integral_neg _).symm.trans ((integral_congr_ae hae).trans (he_mp.integral_comp'
      (fun x ↦ meshExtend ε (fun k ↦ discreteFluxVec ε Λ B (u_fam ε) k 1) x * g x)))

private lemma rot90_discreteHConvergesOn {R : ℝ} (hR : 0 < R)
    {Λ : Finset (Fin 2 → ℤ)} (hΛ_symm : IsSymmetricStencil Λ)
    (hΛ_basis : ContainsCoordBasis Λ) (hΛ_rot : ∀ z ∈ Λ, rot90Z z ∈ Λ)
    {B B' : (Fin 2 → ℤ) → Matrix Λ Λ ℝ}
    (hBB' : ∀ k (i j : Λ), B' (rot90Z k) ⟨rot90Z i.1, hΛ_rot i.1 i.2⟩
      ⟨rot90Z j.1, hΛ_rot j.1 j.2⟩ = B k i j)
    {c₂ : ℝ} (hc₂ : 0 < c₂)
    (hB'_coerc : ∀ k (η : Λ → ℝ), c₂ * ∑ r : Fin 2,
      (η ⟨Pi.single r 1, (hΛ_basis r).1⟩ ^ 2 + η ⟨Pi.single r (-1), (hΛ_basis r).2⟩ ^ 2) ≤
      ∑ i : Λ, ∑ j : Λ, B' k i j * η j * η i)
    {A₀ : Matrix (Fin 2) (Fin 2) ℝ}
    (hH' : IsHomogenizedMatrix (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R) Metric.isOpen_ball
      Λ B' A₀) :
    IsHomogenizedMatrix (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R) Metric.isOpen_ball
      Λ B (r90Matᵀ * A₀ * r90Mat) := by
  classical
  let Q : Set (EuclideanSpace ℝ (Fin 2)) := Metric.ball 0 R
  let ΩQ : Opens (EuclideanSpace ℝ (Fin 2)) := ⟨Q, Metric.isOpen_ball⟩
  have hQ_bwd : Q = rot90R.symm ⁻¹' Q := rot90R_ball_symm_preimage R
  have hme_symm : MeasurableEmbedding rot90R.symm := rot90R.symm.toHomeomorph.measurableEmbedding
  have he_mp := rot90EMeasEquiv_mp_ball R
  rw [isHomogenizedMatrix_iff, discreteHConvergesOn_iff] at hH' ⊢
  intro f f_fam hf_conv u_fam hu_ev u₀ hu₀
  let f_rot : ℝ → (Fin 2 → ℤ) → ℝ := fun ε m ↦ f_fam ε (rot90Z.symm m)
  let u_rot : ℝ → (Fin 2 → ℤ) → ℝ := fun ε m ↦ u_fam ε (rot90Z.symm m)
  let f_tilde_fun : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ f (rot90R.symm y)
  have hf_tilde_mem : MemLp f_tilde_fun 2 (volume.restrict Q) := by
    change MemLp ((f : EuclideanSpace ℝ (Fin 2) → ℝ) ∘ rot90R.symm) 2 (volume.restrict Q)
    rw [hQ_bwd, rot90R.symm.measurePreserving.memLp_comp_restrict_preimage_iff hme_symm]
    exact Lp.memLp f
  have hf_rot_conv : Tendsto (fun ε ↦ eLpNorm (fun x ↦ meshExtend ε (f_rot ε) x -
      hf_tilde_mem.toLp f_tilde_fun x) 2 (volume.restrict Q)) (𝓝[>] 0) (𝓝 0) := by
    refine hf_conv.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    have hleft : eLpNorm (fun x ↦ meshExtend ε (f_rot ε) x -
        hf_tilde_mem.toLp f_tilde_fun x) 2 (volume.restrict Q) =
        eLpNorm ((fun x ↦ meshExtend ε (f_fam ε) x - f x) ∘ rot90R.symm) 2
          (volume.restrict Q) := by
      refine eLpNorm_congr_ae ?_
      filter_upwards [ae_restrict_of_ae (ae_meshIndex_rot90R_symm hε),
        hf_tilde_mem.coeFn_toLp] with y hy1 hy2
      dsimp only [Function.comp_def]
      rw [meshExtend_def, meshExtend_def, hy1, hy2]
    rw [hleft, hQ_bwd, rot90R.symm.measurePreserving.eLpNorm_comp_restrict_preimage hme_symm]
  have hu_rot_ev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), IsSupportedOnGrid Q ε (u_rot ε) ∧
      ∀ m ∈ discreteGrid Q ε, discreteDivOp ε Λ B' (u_rot ε) m = f_rot ε m := by
    filter_upwards [self_mem_nhdsWithin, hu_ev] with ε (hε : 0 < ε) ⟨hus, hue⟩
    refine ⟨fun m hm ↦ hus _ ?_, fun m hm ↦ ?_⟩
    · intro hmem; apply hm
      have hgp : gridPoint ε m = rot90R (gridPoint ε (rot90Z.symm m)) := by
        rw [rot90R_gridPoint, rot90Z.apply_symm_apply]
      rw [mem_discreteGrid, Metric.mem_ball, dist_zero_right] at hmem ⊢
      rw [hgp, rot90R.norm_map]; exact hmem
    · have hk_mem : rot90Z.symm m ∈ discreteGrid Q ε := by
        have hgp : gridPoint ε (rot90Z.symm m) = rot90R.symm (gridPoint ε m) := by
          apply rot90R.injective
          rw [rot90R_gridPoint, rot90Z.apply_symm_apply, rot90R.apply_symm_apply]
        rw [mem_discreteGrid, Metric.mem_ball, dist_zero_right] at hm ⊢
        rw [hgp, rot90R.symm.norm_map]; exact hm
      calc discreteDivOp ε Λ B' (u_rot ε) m
          = discreteDivOp ε Λ B' (fun n ↦ u_fam ε (rot90Z.symm n))
              (rot90Z (rot90Z.symm m)) := by rw [rot90Z.apply_symm_apply]
        _ = discreteDivOp ε Λ B (u_fam ε) (rot90Z.symm m) :=
            rot90_div_eq hΛ_rot hBB' ε (u_fam ε) (rot90Z.symm m)
        _ = f_rot ε m := hue _ hk_mem
  let u_tilde_raw : W1p volume ΩQ 2 := W1p.compAffineIsometryEquivL
    rot90R.toAffineIsometryEquiv.symm (rot90R_ball_symm_preimage R) (u₀ : W1p volume ΩQ 2)
  let u_tilde : W1p0 volume ΩQ 2 :=
    ⟨u_tilde_raw, W1p.compAffineIsometryEquivL_mem_w1p0Submodule _
      (rot90R_ball_symm_preimage R) u₀.2⟩
  have hu_tilde_sol := rot90_weakSol_ball A₀ (f_tilde_mem := hf_tilde_mem) u₀ hu₀
  obtain ⟨hval_rot, hgrad_rot, hflux_rot⟩ :=
    hH' (hf_tilde_mem.toLp f_tilde_fun) f_rot hf_rot_conv u_rot hu_rot_ev u_tilde hu_tilde_sol
  have hval_u_ae : W1p.value u_tilde_raw =ᵐ[volume.restrict Q]
      fun y ↦ W1p.value (u₀ : W1p volume ΩQ 2) (rot90R.symm y) :=
    W1p.value_compAffineIsometryEquivL_ae rot90R.toAffineIsometryEquiv.symm
      (rot90R_ball_symm_preimage R) (u₀ : W1p volume ΩQ 2)
  have hgrad_u_ae : W1p.gradient u_tilde_raw =ᵐ[volume.restrict Q]
      fun y ↦ rot90R (W1p.gradient (u₀ : W1p volume ΩQ 2) (rot90R.symm y)) :=
    W1p.gradient_compAffineIsometryEquivL_ae rot90R.toAffineIsometryEquiv.symm
      (rot90R_ball_symm_preimage R) (u₀ : W1p volume ΩQ 2)
  have hg_rot_mem : ∀ {g : EuclideanSpace ℝ (Fin 2) → ℝ}, MemLp g 2 (volume.restrict Q) →
      MemLp (fun y ↦ g (rot90R.symm y)) 2 (volume.restrict Q) := fun {g} hg ↦ by
    change MemLp (g ∘ rot90R.symm) 2 (volume.restrict Q)
    rw [hQ_bwd, rot90R.symm.measurePreserving.memLp_comp_restrict_preimage_iff hme_symm]
    exact hg
  refine ⟨fun g hg ↦ ?_, fun r g hg ↦ ?_, fun r g hg ↦ ?_⟩
  · let g_rot : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ g (rot90R.symm y)
    have hlim_rhs : ∫ y in Q, W1p.value u_tilde_raw y * g_rot y =
        ∫ x in Q, W1p.value (u₀ : W1p volume ΩQ 2) x * g x := by
      have hae : (fun y ↦ W1p.value u_tilde_raw y * g_rot y) =ᵐ[volume.restrict Q]
          fun y ↦ W1p.value (u₀ : W1p volume ΩQ 2) (rot90EMeasEquiv y) * g (rot90EMeasEquiv y) :=
        hval_u_ae.mono fun y hy ↦ by dsimp only [g_rot]; rw [rot90EMeasEquiv_apply, hy]
      exact (integral_congr_ae hae).trans
        (he_mp.integral_comp' (fun x ↦ W1p.value (u₀ : W1p volume ΩQ 2) x * g x))
    rw [← hlim_rhs]
    refine (hval_rot g_rot (hg_rot_mem hg)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    have hae : (fun y ↦ meshExtend ε (u_rot ε) y * g_rot y) =ᵐ[volume.restrict Q]
        fun y ↦ meshExtend ε (u_fam ε) (rot90EMeasEquiv y) * g (rot90EMeasEquiv y) :=
      (ae_restrict_of_ae (ae_meshIndex_rot90R_symm hε)).mono fun y hy ↦ by
        dsimp only [g_rot, u_rot]; rw [rot90EMeasEquiv_apply, meshExtend_def, meshExtend_def, hy]
    exact (integral_congr_ae hae).trans
      (he_mp.integral_comp' (fun x ↦ meshExtend ε (u_fam ε) x * g x))
  · exact rot90_grad_tendsto hR hΛ_symm hΛ_basis hc₂ hB'_coerc (fun _ _ ↦ rfl) hf_rot_conv
      hu_rot_ev u₀ hgrad_u_ae hgrad_rot r (hg_rot_mem hg)
  · exact rot90_flux_tendsto hΛ_rot hBB' (fun _ _ ↦ rfl) u₀ hgrad_u_ae hflux_rot r
      (hg_rot_mem hg)

/-- **Two-dimensional isotropy under ninety-degree lattice rotational equivariance**: on any open
Euclidean disk $B(0, R) \subseteq \mathbb{R}^2$, if the hypotheses of
`piatnitski_remy_stochastic_difference_homogenization` hold together with a measure-preserving map
$\tau : \Omega \to \Omega$ intertwining $T_k$ and $\mathcal{A}$ with ninety-degree lattice
rotation `rot90Z`, then the homogenized matrix is a positive scalar multiple $a_0 I_2$. -/
theorem isotropic_homogenization_of_rot90_equivariant
    {Ω : Type*} [MeasurableSpace Ω] {T : (Fin 2 → ℤ) → Ω → Ω} {μ : Measure Ω}
    (hErg : IsErgodicZdAction T μ) {R : ℝ} (hR : 0 < R)
    {Λ : Finset (Fin 2 → ℤ)} (hΛ_symm : IsSymmetricStencil Λ)
    (hΛ_basis : ContainsCoordBasis Λ) (hΛ_rot : ∀ z ∈ Λ, rot90Z z ∈ Λ)
    {A_st : Ω → Matrix Λ Λ ℝ} (hA_meas : ∀ i j : Λ, Measurable fun ω ↦ A_st ω i j)
    (hA_symm : ∀ ω, (A_st ω).IsSymm)
    {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hA_bound : ∀ᵐ ω ∂μ, ∀ i j : Λ, |A_st ω i j| ≤ c₁)
    (hA_coerc : ∀ᵐ ω ∂μ, ∀ η : Λ → ℝ,
      c₂ * ∑ r : Fin 2,
        (η ⟨Pi.single r 1, (hΛ_basis r).1⟩ ^ 2 + η ⟨Pi.single r (-1), (hΛ_basis r).2⟩ ^ 2) ≤
      ∑ i : Λ, ∑ j : Λ, A_st ω i j * η j * η i)
    {τ : Ω → Ω} (hτ_mp : MeasurePreserving τ μ μ)
    (hτ_act : ∀ k ω, τ (T k ω) = T (rot90Z k) (τ ω))
    (hτ_A : ∀ ω (i j : Λ),
      A_st (τ ω) ⟨rot90Z i.1, hΛ_rot i.1 i.2⟩ ⟨rot90Z j.1, hΛ_rot j.1 j.2⟩ = A_st ω i j) :
    ∃ a₀ : ℝ, 0 < a₀ ∧
      ∀ᵐ ω ∂μ, IsHomogenizedMatrix (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R)
        Metric.isOpen_ball Λ (fun k ↦ A_st (T k ω)) (a₀ • (1 : Matrix (Fin 2) (Fin 2) ℝ)) := by
  let Q : Set (EuclideanSpace ℝ (Fin 2)) := Metric.ball 0 R
  have hQ_ne : Q.Nonempty := ⟨0, Metric.mem_ball_self hR⟩
  have hQ_lip : IsBoundedLipschitzDomain Q :=
    (TauCeti.PDE.isBoundedCkHolderDomain_ball (by norm_num : 2 ≤ 2) le_rfl le_rfl zero_le_one hR
      0).isBoundedLipschitzDomain
  obtain ⟨A₀, lam, Lam, hA₀_symm, hlam, hle, hEll, hae_hom⟩ :=
    piatnitski_remy_stochastic_difference_homogenization hErg hQ_ne hQ_lip hΛ_symm hΛ_basis
      hA_meas hA_symm hc₁ hc₂ hA_bound (hA_coerc.mono fun _ h ↦ isNearestNeighborCoercive_iff.mpr h)
  have hae_hom_tau :
      ∀ᵐ ω ∂μ, IsHomogenizedMatrix Q Metric.isOpen_ball Λ (fun k ↦ A_st (T k (τ ω))) A₀ :=
    hτ_mp.quasiMeasurePreserving.ae hae_hom
  have hae_coerc_all : ∀ᵐ ω ∂μ, ∀ k (η : Λ → ℝ), c₂ * ∑ r : Fin 2,
      (η ⟨Pi.single r 1, (hΛ_basis r).1⟩ ^ 2 + η ⟨Pi.single r (-1), (hΛ_basis r).2⟩ ^ 2) ≤
      ∑ i : Λ, ∑ j : Λ, A_st (T k ω) i j * η j * η i :=
    ae_all_iff.mpr fun k ↦ (hErg.2.2.1 k).quasiMeasurePreserving.ae hA_coerc
  have hae_coerc_tau : ∀ᵐ ω ∂μ, ∀ k (η : Λ → ℝ), c₂ * ∑ r : Fin 2,
      (η ⟨Pi.single r 1, (hΛ_basis r).1⟩ ^ 2 + η ⟨Pi.single r (-1), (hΛ_basis r).2⟩ ^ 2) ≤
      ∑ i : Λ, ∑ j : Λ, A_st (T k (τ ω)) i j * η j * η i :=
    hτ_mp.quasiMeasurePreserving.ae hae_coerc_all
  have : IsProbabilityMeasure μ := hErg.1
  obtain ⟨ω₀, hω_hom, hω_tau, hω_coerc, hω_tau_coerc⟩ :=
    (hae_hom.and (hae_hom_tau.and (hae_coerc_all.and hae_coerc_tau))).exists
  have hBB' : ∀ k (i j : Λ), A_st (T (rot90Z k) (τ ω₀)) ⟨rot90Z i.1, hΛ_rot i.1 i.2⟩
      ⟨rot90Z j.1, hΛ_rot j.1 j.2⟩ = A_st (T k ω₀) i j := fun k i j ↦ by
    rw [← hτ_act k ω₀, hτ_A]
  have hH_rot := rot90_discreteHConvergesOn hR hΛ_symm hΛ_basis hΛ_rot hBB' hc₂ hω_tau_coerc
    hω_tau
  have hEll_rot : TauCeti.PDE.UniformlyEllipticOn Q (fun _ ↦ r90Matᵀ * A₀ * r90Mat) lam Lam := by
    rw [TauCeti.PDE.uniformlyEllipticOn_iff]
    refine ⟨hlam, hle, fun _ hx ↦ ⟨fun ξ ↦ ?_, fun η ξ ↦ ?_⟩⟩
    · have h1 := hEll.lower_bound hx (rot90R ξ)
      rw [Matrix.toQuadraticForm'_apply, rot90R.norm_map] at h1
      rw [Matrix.toQuadraticForm'_apply, r90Mat_quad]
      exact h1
    · have h1 := hEll.upper_bound hx (rot90R η) (rot90R ξ)
      rw [rot90R.norm_map, rot90R.norm_map] at h1
      rw [r90Mat_quad]
      exact h1
  let M_st : ℝ := 1 + ∑ i : Λ, ((∑ r : Fin 2, (i.1 r).natAbs : ℕ) : ℝ) ^ 2
  let c₂' : ℝ := c₂ / M_st
  have hc₂' : 0 < c₂' := div_pos hc₂
    (add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
  have hω_coerc_full : ∀ ⦃ε : ℝ⦄ (hε : 0 < ε), ε ≤ 1 → ∀ v : (Fin 2 → ℤ) → ℝ,
      IsSupportedOnGrid Q ε v →
      c₂' * discreteH10NormSq Q Λ Metric.isBounded_ball ε hε v ≤
        ε ^ 2 * ∑ k ∈ discreteClosureFinset Q Λ Metric.isBounded_ball hε,
          ∑ i : Λ, ∑ j : Λ, A_st (T k ω₀) i j * latticeDiffOp ε j.1 v k *
            latticeDiffOp ε i.1 v k := fun ε hε _ v hv ↦
    (discreteEnergy_coercive_of_nearestNeighbor Metric.isBounded_ball hΛ_symm hΛ_basis hε hc₂
      hω_coerc).2 v hv
  have hA₀_eq : A₀ = r90Matᵀ * A₀ * r90Mat :=
    DiscreteHConvergesOn.eq_of_const (isHomogenizedMatrix_iff.mp hω_hom)
      (isHomogenizedMatrix_iff.mp hH_rot) hR Subset.rfl hQ_ne hΛ_symm hΛ_basis hc₂'
      hω_coerc_full hEll hEll_rot
  have h00_11 : A₀ 0 0 = A₀ 1 1 := by
    have h := congr_fun (congr_fun hA₀_eq 0) 0
    rwa [r90Mat_conj_00] at h
  have h01_neg : A₀ 0 1 = -A₀ 1 0 := by
    have h := congr_fun (congr_fun hA₀_eq 0) 1
    rwa [r90Mat_conj_01] at h
  have hsym01 : A₀ 1 0 = A₀ 0 1 := congr_fun (congr_fun hA₀_symm 0) 1
  have h01_zero : A₀ 0 1 = 0 := by linarith
  have h10_zero : A₀ 1 0 = 0 := by linarith
  have hA₀_scalar : A₀ = A₀ 0 0 • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext r s; fin_cases r <;> fin_cases s <;> simp [h00_11, h01_zero, h10_zero]
  have ha₀_pos : 0 < A₀ 0 0 := by
    have h1 := hEll.lower_bound (Metric.mem_ball_self hR) (EuclideanSpace.single 0 1)
    rw [Matrix.toQuadraticForm'_apply] at h1
    have hl : (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)).ofLp ⬝ᵥ
        (A₀ *ᵥ (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)).ofLp) = A₀ 0 0 := by
      simp [EuclideanSpace.single, dotProduct, Matrix.mulVec]
    have hn : ‖(EuclideanSpace.single (0 : Fin 2) (1 : ℝ))‖ = 1 := by simp
    rw [hl, hn, one_pow, mul_one] at h1
    exact hlam.trans_le h1
  refine ⟨A₀ 0 0, ha₀_pos, ?_⟩
  simpa [← hA₀_scalar] using hae_hom

end StochasticHomogenization

end
end EllipticHomogenization
